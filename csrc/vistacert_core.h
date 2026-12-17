#ifndef VISTACERT_CORE_H
#define VISTACERT_CORE_H

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
#  ifdef VISTACERT_CORE_EXPORTS
#    define VISTA_API __declspec(dllexport)
#  else
#    define VISTA_API __declspec(dllimport)
#  endif
#else
#  define VISTA_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

#define VISTACERT_ABI_VERSION 1U
#define VISTACERT_KOALABEAR_P 2130706433U

/**
 * Overflow-safe mergeable 40-byte online max-shifted softmax facet accumulator.
 * Layout: five IEEE-754 binary64 fields (5 * 8 = 40 bytes exact).
 */
typedef struct VistaFacetAccum {
    double m;
    double W;
    double S;
    double v_min;
    double v_max;
} VistaFacetAccum;

#ifdef __cplusplus
static_assert(sizeof(VistaFacetAccum) == 40, "VistaFacetAccum must be exactly 40 bytes");
#endif

/** Metadata & ABI inspection */
VISTA_API uint32_t vista_abi_version(void);
VISTA_API size_t vista_sizeof_facet_accum(void);
VISTA_API uint32_t vista_koalabear_prime(void);

/** VA1a: 16-lane AVX-512F exact 64-bit signed integer dot product */
VISTA_API int64_t vista_dot_i32_avx512(
    const int32_t* w,
    const int32_t* x,
    int32_t d
);

/**
 * VA1a: Batch RPF bucket hyperplane verification using 16-lane AVX-512F.
 * Checks n_checks pairs (vectors[i*d..], normals[i*d..], taus[i], expected_right[i]).
 * Returns 1 if all checks pass, 0 otherwise.
 */
VISTA_API int32_t vista_rpf_verify_buckets_avx512(
    const int32_t* vectors,
    const int32_t* normals,
    const int64_t* taus,
    const uint8_t* expected_right,
    int32_t n_checks,
    int32_t d,
    int64_t* out_dots,
    int32_t* out_fail_count
);

/**
 * VA1a: Batch verification of n_vectors against a single shared hyperplane (normal, tau).
 * Returns 1 if all vectors match expected_right, 0 otherwise.
 */
VISTA_API int32_t vista_rpf_verify_single_plane_avx512(
    const int32_t* vectors,
    int32_t n_vectors,
    int32_t d,
    const int32_t* normal,
    int64_t tau,
    const uint8_t* expected_right,
    int64_t* out_dots,
    int32_t* out_fail_count
);

/**
 * VA1b: Folded-PCA adjoint verifier: checks (P^T u) . x == u . (P x) and split equivalence.
 * P is row-major k x d, u has length k, x has length d.
 * Returns 1 if adjoint identity and split direction match identically, 0 otherwise.
 */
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
);

/**
 * VA2: 16-lane AVX-512F KoalaBear (P = 2130706433) grand-product accumulator
 * with padding-1 masking (active[i] == 0 contributes factor 1).
 * If active == NULL, all slots are treated as active.
 */
VISTA_API uint32_t vista_koalabear_grand_product_avx512(
    uint32_t alpha,
    const uint32_t* hashes,
    const uint8_t* active,
    int32_t n_slots
);

/** VA3: AVX-512F exact 64-bit squared-L2 distance between two int32 vectors */
VISTA_API int64_t vista_sq_l2_i32_avx512(
    const int32_t* q,
    const int32_t* x,
    int32_t d
);

/**
 * VA3: AVX-512F exact squared-L2 top-k sorted dominance verifier.
 * Checks returned distances are sorted non-decreasing and d[k-1] <= d_u for every unselected vec.
 * Returns 1 if valid, 0 otherwise.
 */
VISTA_API int32_t vista_verify_topk_l2_avx512(
    const int32_t* query,
    int32_t d,
    const int32_t* returned_vecs,
    int32_t k,
    const int32_t* unselected_vecs,
    int32_t n_unselected,
    int64_t* out_ret_dists,
    int64_t* out_unsel_dists
);

/** VA4: Initialize a 40-byte VistaFacetAccum from a single item. Returns 1 on success. */
VISTA_API int32_t vista_facet_init_40b(
    VistaFacetAccum* acc,
    double score,
    double value,
    double v_min,
    double v_max
);

/** VA4b: Overflow-safe max-shifted 40-byte shard merge. Returns 1 on success, 0 fail-closed. */
VISTA_API int32_t vista_facet_merge_40b(
    const VistaFacetAccum* a,
    const VistaFacetAccum* b,
    VistaFacetAccum* out
);

/**
 * VA4c: O(1) incremental insert (is_delete == 0) or ordinary non-anchor delete (is_delete != 0).
 * Returns 1 on success, 0 fail-closed.
 */
VISTA_API int32_t vista_facet_insert_delete_40b(
    VistaFacetAccum* acc,
    double score,
    double value,
    int32_t is_delete
);

/**
 * VA5: Evaluate omitted-mass error envelope (w_omit / (W + w_omit)) * (v_max - v_min) <= eps.
 * Returns 1 if certified within eps, 0 if repair required or invalid input.
 */
VISTA_API int32_t vista_facet_check_budget_40b(
    const VistaFacetAccum* obs,
    double w_omit,
    double eps,
    double* out_err_bound
);

/**
 * Exact integer-rational VA4 rescaled merge checker (bit-exact mirror of Lean RatQ).
 * Checks (sc1*w1 + sc2*w2 == w_exp) and (sc1*s1 + sc2*s2 == s_exp) with positive denominators.
 * Returns 1 if valid, 0 otherwise.
 */
VISTA_API int32_t vista_check_softmax_merge_exact_q(
    int64_t w1_n, int64_t w1_d,
    int64_t s1_n, int64_t s1_d,
    int64_t w2_n, int64_t w2_d,
    int64_t s2_n, int64_t s2_d,
    int64_t sc1_n, int64_t sc1_d,
    int64_t sc2_n, int64_t sc2_d,
    int64_t wexp_n, int64_t wexp_d,
    int64_t sexp_n, int64_t sexp_d
);

/**
 * Exact integer-rational VA5 per-facet error-budget checker (bit-exact mirror of Lean RatQ).
 * Verifies w_obs > 0, w_omit >= 0, v_min <= v_max, value bounds on s_obs/s_omit,
 * eps >= 0, and (w_omit / (w_obs + w_omit)) * (v_max - v_min) <= eps via exact cross-multiplication.
 * Returns 1 if certified within eps, 0 otherwise.
 */
VISTA_API int32_t vista_check_facet_budget_exact_q(
    int64_t w_obs_n, int64_t w_obs_d,
    int64_t s_obs_n, int64_t s_obs_d,
    int64_t w_omit_n, int64_t w_omit_d,
    int64_t s_omit_n, int64_t s_omit_d,
    int64_t v_min_n, int64_t v_min_d,
    int64_t v_max_n, int64_t v_max_d,
    int64_t eps_n, int64_t eps_d
);

/** Canonical standalone zero-dependency SHA-256 digest (64 lowercase hex chars + NUL). */
VISTA_API void vista_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char out_hex[65]
);

#ifdef __cplusplus
}
#endif

#endif /* VISTACERT_CORE_H */
