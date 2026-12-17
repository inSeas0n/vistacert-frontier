#define VISTACERT_CORE_EXPORTS
#include "vistacert_core.h"

#if defined(__AVX512F__)
#include <immintrin.h>
#endif
#ifdef _MSC_VER
#include <intrin.h>
#endif

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <numeric>
#include <vector>

static_assert(sizeof(VistaFacetAccum) == 40, "VistaFacetAccum must be exactly 40 bytes");

namespace {

constexpr uint32_t kKoalaBearP = VISTACERT_KOALABEAR_P;          // 2130706433 = 0x7F000001
constexpr uint32_t kKoalaBearNegInv = 0x7EFFFFFFU;               // (-P)^(-1) mod 2^32
constexpr uint64_t kKoalaBearRModP = (1ULL << 32) % kKoalaBearP; // 2^32 mod P

inline uint64_t pow_mod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1ULL;
    base %= mod;
    while (exp > 0ULL) {
        if (exp & 1ULL) {
            res = (res * base) % mod;
        }
        base = (base * base) % mod;
        exp >>= 1ULL;
    }
    return res;
}

/**
 * Exact 128-bit signed integer helper (portable across MSVC x64 via _mul128/_umul128).
 * Used for exact rational cross-multiplication in VA4/VA5 parity verification.
 */
struct I128 {
    uint64_t lo;
    int64_t hi;
};

inline I128 i128_from_i64(int64_t v) {
    return I128{static_cast<uint64_t>(v), v < 0 ? -1LL : 0LL};
}

inline I128 i128_neg(I128 a) {
    uint64_t lo = ~a.lo + 1ULL;
    int64_t hi = ~a.hi + (lo == 0ULL ? 1LL : 0LL);
    return I128{lo, hi};
}

inline I128 i128_add(I128 a, I128 b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t carry = (lo < a.lo) ? 1ULL : 0ULL;
    int64_t hi = a.hi + b.hi + static_cast<int64_t>(carry);
    return I128{lo, hi};
}

inline I128 i128_sub(I128 a, I128 b) {
    return i128_add(a, i128_neg(b));
}

inline I128 i128_mul_i64(int64_t a, int64_t b) {
#ifdef _MSC_VER
    int64_t hi = 0;
    int64_t lo_s = _mul128(a, b, &hi);
    return I128{static_cast<uint64_t>(lo_s), hi};
#else
    __int128 prod = static_cast<__int128>(a) * static_cast<__int128>(b);
    return I128{static_cast<uint64_t>(prod), static_cast<int64_t>(prod >> 64)};
#endif
}

inline I128 i128_mul(I128 a, I128 b) {
    bool neg = false;
    if (a.hi < 0) {
        a = i128_neg(a);
        neg = !neg;
    }
    if (b.hi < 0) {
        b = i128_neg(b);
        neg = !neg;
    }
#ifdef _MSC_VER
    uint64_t hi_ll = 0;
    uint64_t lo = _umul128(a.lo, b.lo, &hi_ll);
    uint64_t hi = hi_ll + a.lo * static_cast<uint64_t>(b.hi) + static_cast<uint64_t>(a.hi) * b.lo;
    I128 res{lo, static_cast<int64_t>(hi)};
#else
    unsigned __int128 ua = (static_cast<unsigned __int128>(static_cast<uint64_t>(a.hi)) << 64) | a.lo;
    unsigned __int128 ub = (static_cast<unsigned __int128>(static_cast<uint64_t>(b.hi)) << 64) | b.lo;
    unsigned __int128 p = ua * ub;
    I128 res{static_cast<uint64_t>(p), static_cast<int64_t>(p >> 64)};
#endif
    return neg ? i128_neg(res) : res;
}

inline bool i128_eq(I128 a, I128 b) {
    return a.hi == b.hi && a.lo == b.lo;
}

inline bool i128_le(I128 a, I128 b) {
    if (a.hi != b.hi) {
        return a.hi < b.hi;
    }
    return a.lo <= b.lo;
}

struct RatI128 {
    I128 num;
    I128 den; // strictly positive
};

inline RatI128 rat_from_i64(int64_t n, int64_t d) {
    int64_t g = std::gcd(n < 0 ? -n : n, d);
    if (g > 1) {
        n /= g;
        d /= g;
    }
    return RatI128{i128_from_i64(n), i128_from_i64(d)};
}

inline RatI128 rat_add(RatI128 a, RatI128 b) {
    return RatI128{
        i128_add(i128_mul(a.num, b.den), i128_mul(b.num, a.den)),
        i128_mul(a.den, b.den)
    };
}

inline RatI128 rat_sub(RatI128 a, RatI128 b) {
    return RatI128{
        i128_sub(i128_mul(a.num, b.den), i128_mul(b.num, a.den)),
        i128_mul(a.den, b.den)
    };
}

inline RatI128 rat_mul(RatI128 a, RatI128 b) {
    return RatI128{i128_mul(a.num, b.num), i128_mul(a.den, b.den)};
}

inline bool rat_eq(RatI128 a, RatI128 b) {
    return i128_eq(i128_mul(a.num, b.den), i128_mul(b.num, a.den));
}

inline bool rat_le(RatI128 a, RatI128 b) {
    return i128_le(i128_mul(a.num, b.den), i128_mul(b.num, a.den));
}

#if defined(__AVX512F__)
inline int64_t hsum_epi64_avx512(__m512i v) {
    alignas(64) int64_t lanes[8];
    _mm512_store_si512(reinterpret_cast<__m512i*>(lanes), v);
    return lanes[0] + lanes[1] + lanes[2] + lanes[3] +
           lanes[4] + lanes[5] + lanes[6] + lanes[7];
}

/**
 * Pure AVX-512F 8-lane Montgomery multiply mod KoalaBear P (2^31 - 2^24 + 1).
 * Preconditions: each 64-bit lane of a and b lies in [0, P - 1].
 * Postcondition: each 64-bit lane of result equals (a * b * 2^{-32}) mod P in [0, P - 1].
 */
inline __m512i koalabear_mont_mul_8x64_avx512(
    __m512i a,
    __m512i b,
    __m512i p_vec,
    __m512i neg_inv_vec
) {
    __m512i t = _mm512_mul_epu32(a, b);
    __m512i m = _mm512_mul_epu32(t, neg_inv_vec);
    __m512i mp = _mm512_mul_epu32(m, p_vec);
    __m512i u = _mm512_srli_epi64(_mm512_add_epi64(t, mp), 32);
    __mmask8 ge = _mm512_cmpge_epu64_mask(u, p_vec);
    return _mm512_mask_sub_epi64(u, ge, u, p_vec);
}
#endif

constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

} // namespace

extern "C" {

VISTA_API uint32_t vista_abi_version(void) {
    return VISTACERT_ABI_VERSION;
}

VISTA_API size_t vista_sizeof_facet_accum(void) {
    return sizeof(VistaFacetAccum);
}

VISTA_API uint32_t vista_koalabear_prime(void) {
    return kKoalaBearP;
}

VISTA_API int64_t vista_dot_i32_avx512(
    const int32_t* w,
    const int32_t* x,
    int32_t d
) {
    if (!w || !x || d <= 0) {
        return 0;
    }
    int32_t i = 0;
    int64_t total = 0;
#if defined(__AVX512F__)
    __m512i acc_even = _mm512_setzero_si512();
    __m512i acc_odd = _mm512_setzero_si512();
    for (; i + 16 <= d; i += 16) {
        __m512i vw = _mm512_loadu_si512(reinterpret_cast<const void*>(w + i));
        __m512i vx = _mm512_loadu_si512(reinterpret_cast<const void*>(x + i));
        // Exact 64-bit signed products on even 32-bit lanes
        __m512i p_even = _mm512_mul_epi32(vw, vx);
        acc_even = _mm512_add_epi64(acc_even, p_even);
        // Exact 64-bit signed products on odd 32-bit lanes
        __m512i vw_odd = _mm512_srli_epi64(vw, 32);
        __m512i vx_odd = _mm512_srli_epi64(vx, 32);
        __m512i p_odd = _mm512_mul_epi32(vw_odd, vx_odd);
        acc_odd = _mm512_add_epi64(acc_odd, p_odd);
    }
    total = hsum_epi64_avx512(_mm512_add_epi64(acc_even, acc_odd));
#endif
    for (; i < d; ++i) {
        total += static_cast<int64_t>(w[i]) * static_cast<int64_t>(x[i]);
    }
    return total;
}

VISTA_API int32_t vista_rpf_verify_buckets_avx512(
    const int32_t* vectors,
    const int32_t* normals,
    const int64_t* taus,
    const uint8_t* expected_right,
    int32_t n_checks,
    int32_t d,
    int64_t* out_dots,
    int32_t* out_fail_count
) {
    if (n_checks < 0 || d < 0) {
        if (out_fail_count) *out_fail_count = -1;
        return 0;
    }
    if (n_checks == 0) {
        if (out_fail_count) *out_fail_count = 0;
        return 1;
    }
    if (!vectors || !normals || !taus || !expected_right) {
        if (out_fail_count) *out_fail_count = n_checks;
        return 0;
    }
    int32_t fails = 0;
    for (int32_t i = 0; i < n_checks; ++i) {
        const int32_t* vec = vectors + static_cast<size_t>(i) * static_cast<size_t>(d);
        const int32_t* norm = normals + static_cast<size_t>(i) * static_cast<size_t>(d);
        int64_t dot = vista_dot_i32_avx512(norm, vec, d);
        if (out_dots) {
            out_dots[i] = dot;
        }
        bool goes_right = (dot >= taus[i]);
        bool exp_right = (expected_right[i] != 0);
        if (goes_right != exp_right) {
            ++fails;
        }
    }
    if (out_fail_count) {
        *out_fail_count = fails;
    }
    return (fails == 0) ? 1 : 0;
}

VISTA_API int32_t vista_rpf_verify_single_plane_avx512(
    const int32_t* vectors,
    int32_t n_vectors,
    int32_t d,
    const int32_t* normal,
    int64_t tau,
    const uint8_t* expected_right,
    int64_t* out_dots,
    int32_t* out_fail_count
) {
    if (n_vectors < 0 || d < 0) {
        if (out_fail_count) *out_fail_count = -1;
        return 0;
    }
    if (n_vectors == 0) {
        if (out_fail_count) *out_fail_count = 0;
        return 1;
    }
    if (!vectors || !normal || !expected_right) {
        if (out_fail_count) *out_fail_count = n_vectors;
        return 0;
    }
    int32_t fails = 0;
    for (int32_t i = 0; i < n_vectors; ++i) {
        const int32_t* vec = vectors + static_cast<size_t>(i) * static_cast<size_t>(d);
        int64_t dot = vista_dot_i32_avx512(normal, vec, d);
        if (out_dots) {
            out_dots[i] = dot;
        }
        bool goes_right = (dot >= tau);
        bool exp_right = (expected_right[i] != 0);
        if (goes_right != exp_right) {
            ++fails;
        }
    }
    if (out_fail_count) {
        *out_fail_count = fails;
    }
    return (fails == 0) ? 1 : 0;
}

VISTA_API int32_t vista_folded_pca_verify_avx512(
    const int32_t* P,
    int32_t k,
    int32_t d,
    const int32_t* u,
    const int32_t* x,
    int64_t tau,
    int64_t* out_folded_normal,
    int64_t* out_proj_x,
    int64_t* out_folded_dot,
    int64_t* out_pca_dot,
    uint8_t* out_goes_right
) {
    if (k < 0 || d < 0 || (k > 0 && (!u || (d > 0 && !P))) || (d > 0 && !x)) {
        return 0;
    }
    std::vector<int64_t> folded(static_cast<size_t>(d), 0);
    std::vector<int64_t> proj(static_cast<size_t>(k), 0);

    // P x via AVX-512F row dot products, and accumulate P^T u
    for (int32_t r = 0; r < k; ++r) {
        const int32_t* row = P + static_cast<size_t>(r) * static_cast<size_t>(d);
        proj[static_cast<size_t>(r)] = vista_dot_i32_avx512(row, x, d);
        int64_t ur = static_cast<int64_t>(u[r]);
        for (int32_t c = 0; c < d; ++c) {
            folded[static_cast<size_t>(c)] += ur * static_cast<int64_t>(row[c]);
        }
    }

    int64_t folded_dot = 0;
    for (int32_t c = 0; c < d; ++c) {
        folded_dot += folded[static_cast<size_t>(c)] * static_cast<int64_t>(x[c]);
    }
    int64_t pca_dot = 0;
    for (int32_t r = 0; r < k; ++r) {
        pca_dot += static_cast<int64_t>(u[r]) * proj[static_cast<size_t>(r)];
    }

    if (out_folded_normal) {
        for (int32_t c = 0; c < d; ++c) {
            out_folded_normal[c] = folded[static_cast<size_t>(c)];
        }
    }
    if (out_proj_x) {
        for (int32_t r = 0; r < k; ++r) {
            out_proj_x[r] = proj[static_cast<size_t>(r)];
        }
    }
    if (out_folded_dot) *out_folded_dot = folded_dot;
    if (out_pca_dot) *out_pca_dot = pca_dot;
    bool gr_folded = (folded_dot >= tau);
    bool gr_pca = (pca_dot >= tau);
    if (out_goes_right) *out_goes_right = gr_folded ? 1U : 0U;
    return (folded_dot == pca_dot && gr_folded == gr_pca) ? 1 : 0;
}

VISTA_API uint32_t vista_koalabear_grand_product_avx512(
    uint32_t alpha,
    const uint32_t* hashes,
    const uint8_t* active,
    int32_t n_slots
) {
    if (n_slots <= 0 || !hashes) {
        return 1U;
    }
    const uint32_t a_mod = alpha % kKoalaBearP;

    int32_t i = 0;
    uint64_t prod = 1ULL;
#if defined(__AVX512F__)
    const __m512i p32 = _mm512_set1_epi32(static_cast<int32_t>(kKoalaBearP));
    const __m512i a32 = _mm512_set1_epi32(static_cast<int32_t>(a_mod));
    const __m512i ones32 = _mm512_set1_epi32(1);
    const __m512i p64 = _mm512_set1_epi64(static_cast<int64_t>(kKoalaBearP));
    const __m512i neg_inv64 = _mm512_set1_epi64(static_cast<int64_t>(kKoalaBearNegInv));
    const __m512i mask_lo32 = _mm512_set1_epi64(0xFFFFFFFFLL);

    __m512i acc_even = _mm512_set1_epi64(1);
    __m512i acc_odd = _mm512_set1_epi64(1);

    uint64_t n_vec_iters = 0;
    for (; i + 16 <= n_slots; i += 16) {
        __m512i h = _mm512_loadu_si512(reinterpret_cast<const void*>(hashes + i));
        // Reduce any uint32 hash to [0, P - 1] (since UINT32_MAX < 3*P, 2 conditional subs suffice)
        __mmask16 ge1 = _mm512_cmpge_epu32_mask(h, p32);
        h = _mm512_mask_sub_epi32(h, ge1, h, p32);
        __mmask16 ge2 = _mm512_cmpge_epu32_mask(h, p32);
        h = _mm512_mask_sub_epi32(h, ge2, h, p32);

        // Compute factor = (a_mod + h) mod P in [0, P - 1]
        __m512i sum = _mm512_add_epi32(h, a32);
        __mmask16 ge_s = _mm512_cmpge_epu32_mask(sum, p32);
        __m512i factors = _mm512_mask_sub_epi32(sum, ge_s, sum, p32);

        // Mask inactive padding slots to 1 (VA2 padding-1 invariance)
        if (active) {
            __m128i act8 = _mm_loadu_si128(reinterpret_cast<const __m128i*>(active + i));
            __m512i act32 = _mm512_cvtepu8_epi32(act8);
            __mmask16 act_mask = _mm512_cmpneq_epu32_mask(act32, _mm512_setzero_si512());
            factors = _mm512_mask_blend_epi32(act_mask, ones32, factors);
        }

        __m512i f_even = _mm512_and_si512(factors, mask_lo32);
        __m512i f_odd = _mm512_srli_epi64(factors, 32);

        acc_even = koalabear_mont_mul_8x64_avx512(acc_even, f_even, p64, neg_inv64);
        acc_odd = koalabear_mont_mul_8x64_avx512(acc_odd, f_odd, p64, neg_inv64);
        ++n_vec_iters;
    }

    if (n_vec_iters > 0ULL) {
        alignas(64) uint64_t ev[8];
        alignas(64) uint64_t od[8];
        _mm512_store_si512(reinterpret_cast<__m512i*>(ev), acc_even);
        _mm512_store_si512(reinterpret_cast<__m512i*>(od), acc_odd);
        for (int lane = 0; lane < 8; ++lane) {
            prod = (prod * ev[lane]) % kKoalaBearP;
            prod = (prod * od[lane]) % kKoalaBearP;
        }
        // Compensate for 16 * n_vec_iters Montgomery R^{-1} factors
        uint64_t r_fix = pow_mod_u64(kKoalaBearRModP, 16ULL * n_vec_iters, kKoalaBearP);
        prod = (prod * r_fix) % kKoalaBearP;
    }
#endif

    // Scalar tail (< 16 slots)
    for (; i < n_slots; ++i) {
        if (!active || active[i] != 0) {
            uint64_t f = (static_cast<uint64_t>(a_mod) + (static_cast<uint64_t>(hashes[i]) % kKoalaBearP)) % kKoalaBearP;
            prod = (prod * f) % kKoalaBearP;
        }
    }
    return static_cast<uint32_t>(prod);
}

VISTA_API int64_t vista_sq_l2_i32_avx512(
    const int32_t* q,
    const int32_t* x,
    int32_t d
) {
    if (!q || !x || d <= 0) {
        return 0;
    }
    int32_t i = 0;
    int64_t total = 0;
#if defined(__AVX512F__)
    __m512i acc0 = _mm512_setzero_si512();
    __m512i acc1 = _mm512_setzero_si512();
    for (; i + 16 <= d; i += 16) {
        // First 8 elements -> exact 64-bit signed diff -> abs -> uint32*uint32 -> uint64 square
        __m256i q0_32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(q + i));
        __m256i x0_32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(x + i));
        __m512i d0 = _mm512_sub_epi64(_mm512_cvtepi32_epi64(q0_32), _mm512_cvtepi32_epi64(x0_32));
        __m512i ad0 = _mm512_abs_epi64(d0);
        acc0 = _mm512_add_epi64(acc0, _mm512_mul_epu32(ad0, ad0));

        // Next 8 elements
        __m256i q1_32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(q + i + 8));
        __m256i x1_32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(x + i + 8));
        __m512i d1 = _mm512_sub_epi64(_mm512_cvtepi32_epi64(q1_32), _mm512_cvtepi32_epi64(x1_32));
        __m512i ad1 = _mm512_abs_epi64(d1);
        acc1 = _mm512_add_epi64(acc1, _mm512_mul_epu32(ad1, ad1));
    }
    total = hsum_epi64_avx512(_mm512_add_epi64(acc0, acc1));
#endif
    for (; i < d; ++i) {
        int64_t diff = static_cast<int64_t>(q[i]) - static_cast<int64_t>(x[i]);
        total += diff * diff;
    }
    return total;
}

VISTA_API int32_t vista_verify_topk_l2_avx512(
    const int32_t* query,
    int32_t d,
    const int32_t* returned_vecs,
    int32_t k,
    const int32_t* unselected_vecs,
    int32_t n_unselected,
    int64_t* out_ret_dists,
    int64_t* out_unsel_dists
) {
    if (d < 0 || k < 0 || n_unselected < 0) {
        return 0;
    }
    if (d > 0 && !query) {
        return 0;
    }
    if (k > 0 && d > 0 && !returned_vecs) {
        return 0;
    }
    if (n_unselected > 0 && d > 0 && !unselected_vecs) {
        return 0;
    }

    int32_t ok = 1;
    int64_t prev_d = 0;
    int64_t last_ret_d = 0;

    for (int32_t i = 0; i < k; ++i) {
        const int32_t* rv = returned_vecs + static_cast<size_t>(i) * static_cast<size_t>(d);
        int64_t dist = vista_sq_l2_i32_avx512(query, rv, d);
        if (out_ret_dists) {
            out_ret_dists[i] = dist;
        }
        if (i > 0 && prev_d > dist) {
            ok = 0;
        }
        prev_d = dist;
        last_ret_d = dist;
    }

    for (int32_t j = 0; j < n_unselected; ++j) {
        const int32_t* uv = unselected_vecs + static_cast<size_t>(j) * static_cast<size_t>(d);
        int64_t dist = vista_sq_l2_i32_avx512(query, uv, d);
        if (out_unsel_dists) {
            out_unsel_dists[j] = dist;
        }
        if (k > 0 && last_ret_d > dist) {
            ok = 0;
        }
    }
    return ok;
}

VISTA_API int32_t vista_facet_init_40b(
    VistaFacetAccum* acc,
    double score,
    double value,
    double v_min,
    double v_max
) {
    if (!acc) return 0;
    if (!std::isfinite(score) || !std::isfinite(value) ||
        !std::isfinite(v_min) || !std::isfinite(v_max)) {
        return 0;
    }
    if (v_min > v_max || value < v_min || value > v_max) {
        return 0;
    }
    acc->m = score;
    acc->W = 1.0;
    acc->S = value;
    acc->v_min = v_min;
    acc->v_max = v_max;
    return 1;
}

VISTA_API int32_t vista_facet_merge_40b(
    const VistaFacetAccum* a,
    const VistaFacetAccum* b,
    VistaFacetAccum* out
) {
    if (!a || !b || !out) return 0;
    if (!std::isfinite(a->m) || !std::isfinite(a->W) || !std::isfinite(a->S) ||
        !std::isfinite(a->v_min) || !std::isfinite(a->v_max) ||
        !std::isfinite(b->m) || !std::isfinite(b->W) || !std::isfinite(b->S) ||
        !std::isfinite(b->v_min) || !std::isfinite(b->v_max)) {
        return 0;
    }
    if (!(a->W > 0.0) || !(b->W > 0.0) || a->v_min > a->v_max || b->v_min > b->v_max) {
        return 0;
    }
    const double m_new = (a->m >= b->m) ? a->m : b->m;
    // Shift exponents are <= 0, so scale factors lie strictly in (0, 1] (overflow-free).
    const double scale_a = std::exp(a->m - m_new);
    const double scale_b = std::exp(b->m - m_new);
    const double W_new = scale_a * a->W + scale_b * b->W;
    const double S_new = scale_a * a->S + scale_b * b->S;
    if (!std::isfinite(W_new) || !std::isfinite(S_new) || !(W_new > 0.0)) {
        return 0;
    }
    out->m = m_new;
    out->W = W_new;
    out->S = S_new;
    out->v_min = (a->v_min <= b->v_min) ? a->v_min : b->v_min;
    out->v_max = (a->v_max >= b->v_max) ? a->v_max : b->v_max;
    return 1;
}

VISTA_API int32_t vista_facet_insert_delete_40b(
    VistaFacetAccum* acc,
    double score,
    double value,
    int32_t is_delete
) {
    if (!acc) return 0;
    if (!std::isfinite(acc->m) || !std::isfinite(acc->W) || !std::isfinite(acc->S) ||
        !std::isfinite(acc->v_min) || !std::isfinite(acc->v_max) ||
        !std::isfinite(score) || !std::isfinite(value)) {
        return 0;
    }
    if (!(acc->W > 0.0) || acc->v_min > acc->v_max ||
        value < acc->v_min || value > acc->v_max) {
        return 0;
    }

    if (is_delete == 0) {
        // O(1) insert
        if (score <= acc->m) {
            const double dw = std::exp(score - acc->m);
            const double new_W = acc->W + dw;
            const double new_S = acc->S + dw * value;
            if (!std::isfinite(new_W) || !std::isfinite(new_S) || !(new_W > 0.0)) {
                return 0;
            }
            acc->W = new_W;
            acc->S = new_S;
        } else {
            const double scale = std::exp(acc->m - score);
            const double new_W = acc->W * scale + 1.0;
            const double new_S = acc->S * scale + value;
            if (!std::isfinite(new_W) || !std::isfinite(new_S) || !(new_W > 0.0)) {
                return 0;
            }
            acc->m = score;
            acc->W = new_W;
            acc->S = new_S;
        }
        return 1;
    } else {
        // O(1) ordinary non-anchor delete: requires score <= acc->m and remaining W > 0
        if (score > acc->m) {
            return 0;
        }
        const double dw = std::exp(score - acc->m);
        const double new_W = acc->W - dw;
        const double new_S = acc->S - dw * value;
        if (!std::isfinite(new_W) || !std::isfinite(new_S) || !(new_W > 0.0)) {
            return 0;
        }
        acc->W = new_W;
        acc->S = new_S;
        return 1;
    }
}

VISTA_API int32_t vista_facet_check_budget_40b(
    const VistaFacetAccum* obs,
    double w_omit,
    double eps,
    double* out_err_bound
) {
    if (!obs) return 0;
    if (!std::isfinite(obs->m) || !std::isfinite(obs->W) || !std::isfinite(obs->S) ||
        !std::isfinite(obs->v_min) || !std::isfinite(obs->v_max) ||
        !std::isfinite(w_omit) || !std::isfinite(eps)) {
        return 0;
    }
    if (!(obs->W > 0.0) || w_omit < 0.0 || eps < 0.0 || obs->v_min > obs->v_max) {
        return 0;
    }
    const double lo_bound = obs->W * obs->v_min;
    const double hi_bound = obs->W * obs->v_max;
    const double tol = 1e-12 * (1.0 + std::fabs(lo_bound) + std::fabs(hi_bound));
    if (obs->S < lo_bound - tol || obs->S > hi_bound + tol) {
        return 0;
    }
    const double w_total = obs->W + w_omit;
    if (!(w_total > 0.0) || !std::isfinite(w_total)) {
        return 0;
    }
    const double err_bound = (w_omit / w_total) * (obs->v_max - obs->v_min);
    if (out_err_bound) {
        *out_err_bound = err_bound;
    }
    if (!std::isfinite(err_bound)) {
        return 0;
    }
    return (err_bound <= eps) ? 1 : 0;
}

VISTA_API int32_t vista_check_softmax_merge_exact_q(
    int64_t w1_n, int64_t w1_d,
    int64_t s1_n, int64_t s1_d,
    int64_t w2_n, int64_t w2_d,
    int64_t s2_n, int64_t s2_d,
    int64_t sc1_n, int64_t sc1_d,
    int64_t sc2_n, int64_t sc2_d,
    int64_t wexp_n, int64_t wexp_d,
    int64_t sexp_n, int64_t sexp_d
) {
    if (w1_d <= 0 || s1_d <= 0 || w2_d <= 0 || s2_d <= 0 ||
        sc1_d <= 0 || sc2_d <= 0 || wexp_d <= 0 || sexp_d <= 0) {
        return 0;
    }
    if (w1_n <= 0 || w2_n <= 0 || sc1_n <= 0 || sc2_n <= 0) {
        return 0;
    }
    RatI128 w1 = rat_from_i64(w1_n, w1_d);
    RatI128 s1 = rat_from_i64(s1_n, s1_d);
    RatI128 w2 = rat_from_i64(w2_n, w2_d);
    RatI128 s2 = rat_from_i64(s2_n, s2_d);
    RatI128 sc1 = rat_from_i64(sc1_n, sc1_d);
    RatI128 sc2 = rat_from_i64(sc2_n, sc2_d);
    RatI128 wexp = rat_from_i64(wexp_n, wexp_d);
    RatI128 sexp = rat_from_i64(sexp_n, sexp_d);

    RatI128 wm = rat_add(rat_mul(sc1, w1), rat_mul(sc2, w2));
    RatI128 sm = rat_add(rat_mul(sc1, s1), rat_mul(sc2, s2));
    return (rat_eq(wm, wexp) && rat_eq(sm, sexp)) ? 1 : 0;
}

VISTA_API int32_t vista_check_facet_budget_exact_q(
    int64_t w_obs_n, int64_t w_obs_d,
    int64_t s_obs_n, int64_t s_obs_d,
    int64_t w_omit_n, int64_t w_omit_d,
    int64_t s_omit_n, int64_t s_omit_d,
    int64_t v_min_n, int64_t v_min_d,
    int64_t v_max_n, int64_t v_max_d,
    int64_t eps_n, int64_t eps_d
) {
    if (w_obs_d <= 0 || s_obs_d <= 0 || w_omit_d <= 0 || s_omit_d <= 0 ||
        v_min_d <= 0 || v_max_d <= 0 || eps_d <= 0) {
        return 0;
    }
    if (w_obs_n <= 0 || w_omit_n < 0 || eps_n < 0) {
        return 0;
    }
    RatI128 w_obs = rat_from_i64(w_obs_n, w_obs_d);
    RatI128 s_obs = rat_from_i64(s_obs_n, s_obs_d);
    RatI128 w_omit = rat_from_i64(w_omit_n, w_omit_d);
    RatI128 s_omit = rat_from_i64(s_omit_n, s_omit_d);
    RatI128 v_min = rat_from_i64(v_min_n, v_min_d);
    RatI128 v_max = rat_from_i64(v_max_n, v_max_d);
    RatI128 eps = rat_from_i64(eps_n, eps_d);

    if (!rat_le(v_min, v_max)) return 0;
    if (!rat_le(rat_mul(w_obs, v_min), s_obs)) return 0;
    if (!rat_le(s_obs, rat_mul(w_obs, v_max))) return 0;
    if (!rat_le(rat_mul(w_omit, v_min), s_omit)) return 0;
    if (!rat_le(s_omit, rat_mul(w_omit, v_max))) return 0;

    // Cross-multiplied exact check: w_omit * (v_max - v_min) <= eps * (w_obs + w_omit)
    RatI128 lhs = rat_mul(w_omit, rat_sub(v_max, v_min));
    RatI128 rhs = rat_mul(eps, rat_add(w_obs, w_omit));
    return rat_le(lhs, rhs) ? 1 : 0;
}

VISTA_API void vista_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
) {
    if (!out_hex) return;
    uint32_t h[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };

    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    size_t padded_len = len + 1 + 8;
    size_t rem = padded_len % 64;
    if (rem != 0) {
        padded_len += (64 - rem);
    }
    std::vector<uint8_t> buf(padded_len, 0U);
    if (data && len > 0) {
        std::memcpy(buf.data(), data, len);
    }
    buf[len] = 0x80U;
    for (int i = 0; i < 8; ++i) {
        buf[padded_len - 8 + static_cast<size_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56 - 8 * i)) & 0xFFULL);
    }

    uint32_t w[64];
    for (size_t off = 0; off < padded_len; off += 64) {
        for (int i = 0; i < 16; ++i) {
            const size_t o = off + static_cast<size_t>(i) * 4;
            w[i] = (static_cast<uint32_t>(buf[o]) << 24) |
                   (static_cast<uint32_t>(buf[o + 1]) << 16) |
                   (static_cast<uint32_t>(buf[o + 2]) << 8) |
                   static_cast<uint32_t>(buf[o + 3]);
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
        uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = hh + S1 + ch + kSha256K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            hh = g;
            g = f;
            f = e;
            e = d + temp1;
            d = c;
            c = b;
            b = a;
            a = temp1 + temp2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d;
        h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }

    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            out_hex[i * 8 + j] = kHex[(h[i] >> (28 - 4 * j)) & 0xFU];
        }
    }
    out_hex[64] = '\0';
}

} // extern "C"
