import VISTACert

/-!
# EmitGoldenVectors
Executable Pure-Init Lean 4.37.0 golden-vector oracle emitting `artifacts/golden_vectors.json`
and `artifacts/golden_vectors.json.sha256` directly from verified VISTACert definitions.
Run via: `lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
-/

namespace EmitGolden

open VISTACert

/-! ### Pure-Init SHA-256 over UTF-8 ByteArray -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexChar (n : UInt32) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u32ToHex (x : UInt32) : String :=
  Id.run do
    let mut cs : List Char := []
    for i in [0:8] do
      let shift : UInt32 := UInt32.ofNat ((7 - i) * 4)
      cs := cs ++ [hexChar ((x >>> shift) &&& 0xf)]
    return String.ofList cs

private def sha256Hex (msg : ByteArray) : String :=
  Id.run do
    let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
    let mut padded : ByteArray := msg.push 0x80
    while (padded.size % 64) ≠ 56 do
      padded := padded.push 0x00
    for i in [0:8] do
      let shift : UInt64 := UInt64.ofNat ((7 - i) * 8)
      padded := padded.push (UInt8.ofNat (((bitLen >>> shift) &&& 0xff).toNat))
    let mut h0 : UInt32 := 0x6a09e667
    let mut h1 : UInt32 := 0xbb67ae85
    let mut h2 : UInt32 := 0x3c6ef372
    let mut h3 : UInt32 := 0xa54ff53a
    let mut h4 : UInt32 := 0x510e527f
    let mut h5 : UInt32 := 0x9b05688c
    let mut h6 : UInt32 := 0x1f83d9ab
    let mut h7 : UInt32 := 0x5be0cd19
    let nBlocks := padded.size / 64
    for blk in [0:nBlocks] do
      let base := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for i in [0:16] do
        let o := base + i * 4
        let b0 := (padded.get! o).toUInt32
        let b1 := (padded.get! (o + 1)).toUInt32
        let b2 := (padded.get! (o + 2)).toUInt32
        let b3 := (padded.get! (o + 3)).toUInt32
        w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
      for i in [16:64] do
        let w15 := w[i - 15]!
        let w2 := w[i - 2]!
        let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
        let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
        w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
      let mut a := h0
      let mut b := h1
      let mut c := h2
      let mut d := h3
      let mut e := h4
      let mut f := h5
      let mut g := h6
      let mut hh := h7
      for i in [0:64] do
        let S1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := hh + S1 + ch + sha256K[i]! + w[i]!
        let S0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := S0 + maj
        hh := g
        g := f
        f := e
        e := d + temp1
        d := c
        c := b
        b := a
        a := temp1 + temp2
      h0 := h0 + a
      h1 := h1 + b
      h2 := h2 + c
      h3 := h3 + d
      h4 := h4 + e
      h5 := h5 + f
      h6 := h6 + g
      h7 := h7 + hh
    return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
           u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Formatters -/

private def jBool (b : Bool) : String := if b then "true" else "false"
private def jInt (z : Int) : String := toString z
private def jNat (n : Nat) : String := toString n
private def jStr (s : String) : String := "\"" ++ s ++ "\""
private def jList (xs : List String) : String := "[" ++ String.intercalate ", " xs ++ "]"
private def jIntList (xs : List Int) : String := jList (xs.map jInt)
private def jNatList (xs : List Nat) : String := jList (xs.map jNat)
private def jMat (m : List (List Int)) : String := jList (m.map jIntList)
private def jRat (q : RatQ) : String :=
  "{\"num\": " ++ jInt q.num ++ ", \"den\": " ++ jNat q.den ++ "}"

private def jSlot (s : Bool × Nat) : String :=
  "{\"active\": " ++ jBool s.1 ++ ", \"hash\": " ++ jNat s.2 ++ "}"

private def jBuckets (bs : List (List (Bool × Nat))) : String :=
  jList (bs.map (fun b => jList (b.map jSlot)))

private def mkVA1a (cid : String) (w x : List Int) (tau : Int) (expRight : Bool) : String :=
  let dp := dotInt w x
  let gr := goesRight ⟨w, tau⟩ x
  let ok := checkHyperplaneSplit w x tau expRight
  "    {\"id\": " ++ jStr cid ++
  ", \"normal\": " ++ jIntList w ++
  ", \"x\": " ++ jIntList x ++
  ", \"tau\": " ++ jInt tau ++
  ", \"expected_right\": " ++ jBool expRight ++
  ", \"dot_product\": " ++ jInt dp ++
  ", \"goes_right\": " ++ jBool gr ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

private def mkVA1b (cid : String) (d : Nat) (P : List (List Int)) (u x : List Int) (tau : Int) : String :=
  let folded := matTransposeVecMul P u d
  let proj := matVecMul P x
  let fd := dotInt folded x
  let pd := dotInt u proj
  let gr := goesRight ⟨folded, tau⟩ x
  let ok := checkFoldedPcaSplit P u x tau d
  "    {\"id\": " ++ jStr cid ++
  ", \"d\": " ++ jNat d ++
  ", \"P\": " ++ jMat P ++
  ", \"u\": " ++ jIntList u ++
  ", \"x\": " ++ jIntList x ++
  ", \"tau\": " ++ jInt tau ++
  ", \"folded_normal\": " ++ jIntList folded ++
  ", \"projected_x\": " ++ jIntList proj ++
  ", \"folded_dot\": " ++ jInt fd ++
  ", \"pca_dot\": " ++ jInt pd ++
  ", \"goes_right\": " ++ jBool gr ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

private def mkVA2 (cid : String) (alpha : Nat) (raw : List Nat)
    (buckets : List (List (Bool × Nat))) : String :=
  let aFp := Fp.ofNat alpha
  let rawProd := grandProduct aFp (raw.map Fp.ofNat)
  let idxProd := indexProduct aFp (buckets.map (fun b => b.map (fun s => ⟨s.1, Fp.ofNat s.2⟩)))
  let ok := checkMultisetConservation alpha raw buckets
  "    {\"id\": " ++ jStr cid ++
  ", \"prime\": " ++ jNat koalaBearP ++
  ", \"alpha\": " ++ jNat alpha ++
  ", \"raw_hashes\": " ++ jNatList raw ++
  ", \"buckets\": " ++ jBuckets buckets ++
  ", \"raw_grand_product\": " ++ jNat rawProd.val ++
  ", \"index_grand_product\": " ++ jNat idxProd.val ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

private def mkVA3 (cid : String) (q : List Int)
    (retVecs unsVecs : List (List Int)) : String :=
  let retD := sqL2Distances q retVecs
  let unsD := sqL2Distances q unsVecs
  let ok := checkTopKL2Dominance q retVecs unsVecs
  "    {\"id\": " ++ jStr cid ++
  ", \"query\": " ++ jIntList q ++
  ", \"returned_vecs\": " ++ jMat retVecs ++
  ", \"unselected_vecs\": " ++ jMat unsVecs ++
  ", \"returned_sq_l2\": " ++ jIntList retD ++
  ", \"unselected_sq_l2\": " ++ jIntList unsD ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

private def mkVA4 (cid : String) (w1 s1 w2 s2 sc1 sc2 wExp sExp : RatQ) : String :=
  let wMerged := RatQ.add (RatQ.mul sc1 w1) (RatQ.mul sc2 w2)
  let sMerged := RatQ.add (RatQ.mul sc1 s1) (RatQ.mul sc2 s2)
  let ok := checkSoftmaxRescaledMerge w1 s1 w2 s2 sc1 sc2 wExp sExp
  "    {\"id\": " ++ jStr cid ++
  ", \"w1\": " ++ jRat w1 ++ ", \"s1\": " ++ jRat s1 ++
  ", \"w2\": " ++ jRat w2 ++ ", \"s2\": " ++ jRat s2 ++
  ", \"scale1\": " ++ jRat sc1 ++ ", \"scale2\": " ++ jRat sc2 ++
  ", \"expected_w\": " ++ jRat wExp ++ ", \"expected_s\": " ++ jRat sExp ++
  ", \"merged_w\": " ++ jRat wMerged ++ ", \"merged_s\": " ++ jRat sMerged ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

private def mkVA5 (cid : String) (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
    (hwObs : (0 : Int) < wObs.num) (hwOmit : (0 : Int) ≤ wOmit.num) : String :=
  let wTrue := RatQ.add wObs wOmit
  let hwTrue : (0 : Int) < wTrue.num := RatQ.add_pos_nonneg_num hwObs hwOmit
  let yObs := RatQ.divPos sObs wObs hwObs
  let yTrue := RatQ.divPos (RatQ.add sObs sOmit) wTrue hwTrue
  let trueErr := RatQ.abs (RatQ.sub yTrue yObs)
  let errBound := RatQ.mul (RatQ.divPos wOmit wTrue hwTrue) (RatQ.sub vMax vMin)
  let ok := checkFacetErrorBudget wObs sObs wOmit sOmit vMin vMax eps
  "    {\"id\": " ++ jStr cid ++
  ", \"w_obs\": " ++ jRat wObs ++ ", \"s_obs\": " ++ jRat sObs ++
  ", \"w_omit\": " ++ jRat wOmit ++ ", \"s_omit\": " ++ jRat sOmit ++
  ", \"v_min\": " ++ jRat vMin ++ ", \"v_max\": " ++ jRat vMax ++
  ", \"eps\": " ++ jRat eps ++
  ", \"y_obs\": " ++ jRat yObs ++ ", \"y_true\": " ++ jRat yTrue ++
  ", \"true_err\": " ++ jRat trueErr ++ ", \"err_bound\": " ++ jRat errBound ++
  ", \"check_pass\": " ++ jBool ok ++ "}"

def buildGoldenJson : String :=
  let p16 : List (List Int) :=
    [ [1, -1, 2, 0, 1, 0, -2, 1, 0, 1, 1, -1, 2, 0, -1, 1],
      [0, 2, -1, 1, 0, 1, 1, -1, 2, 0, -1, 1, 0, 2, 1, -1] ]
  let x16 : List Int := [2, 1, 0, -1, 3, 2, 1, 0, -2, 1, 2, 1, 0, -1, 2, 3]
  let va1a : List String := [
    mkVA1a "va1a_right_basic" [2, -1, 2, 1] [3, 1, 1, 0] 2 true,
    mkVA1a "va1a_left_basic" [2, -1, 2, 1] [0, 2, 1, 0] 2 false,
    mkVA1a "va1a_boundary_eq_right" [1, 1, 0, 0] [1, 1, 5, -3] 2 true,
    mkVA1a "va1a_neg_wrong_side_atk04" [2, -1, 2, 1] [0, 2, 1, 0] 2 true
  ]
  let va1b : List String := [
    mkVA1b "va1b_pca_2x4_right" 4 witnessP witnessU witnessX0 witnessTau,
    mkVA1b "va1b_pca_2x4_left" 4 witnessP witnessU witnessX1 witnessTau,
    mkVA1b "va1b_pca_2x16_avx512" 16 p16 [3, -2] x16 4
  ]
  let va2 : List String := [
    mkVA2 "va2_perm_2bucket_padded" 17 [3, 7, 11]
      [[(true, 7), (false, 999)], [(true, 3), (true, 11)]],
    mkVA2 "va2_perm_4bucket_16slots" 987654321
      [101, 202, 303, 404, 505, 606, 707, 808, 909, 1010]
      [ [(true, 505), (true, 101), (false, 0), (false, 77777)],
        [(true, 909), (true, 303), (true, 707), (false, 12345)],
        [(true, 202), (true, 808), (false, 555), (false, 666)],
        [(true, 1010), (true, 404), (true, 606), (false, 888)] ],
    mkVA2 "va2_neg_bug1a_omission" 17 [3, 7, 11]
      [[(true, 7), (false, 999)], [(true, 3), (false, 11)]],
    mkVA2 "va2_neg_bug1b_duplication" 17 [3, 7, 11]
      [[(true, 7), (true, 3)], [(true, 3), (false, 0)]],
    mkVA2 "va2_large_koalabear_wrap" 2130706400 [2130706430, 1000000007, 123456789, 42]
      [[(true, 42), (true, 2130706430)], [(true, 123456789), (false, 2130706432), (true, 1000000007)]]
  ]
  let q16 : List Int := [1, 0, 2, -1, 1, 2, 0, -1, 1, 1, 0, 2, -1, 0, 1, 2]
  let va3 : List String := [
    mkVA3 "va3_topk_l2_4d_valid" witnessQ witnessRetVecs witnessUnselVecs,
    mkVA3 "va3_topk_l2_16d_valid" q16
      [ [1, 0, 2, -1, 1, 2, 0, -1, 1, 1, 0, 2, -1, 0, 1, 2],
        [2, 0, 2, -1, 1, 2, 0, -1, 1, 1, 0, 2, -1, 0, 1, 2] ]
      [ [3, 1, 2, -1, 1, 2, 0, -1, 1, 1, 0, 2, -1, 0, 1, 2],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ],
    mkVA3 "va3_neg_bug2_dropped_closer" [0, 0]
      [[3, 0]] [[2, 0], [4, 0]],
    mkVA3 "va3_neg_unsorted_topk" [0, 0]
      [[3, 0], [2, 0]] [[4, 0]]
  ]
  let va4 : List String := [
    mkVA4 "va4_rescaled_merge_valid"
      (RatQ.ofInt 2) (RatQ.ofInt 8) (RatQ.ofInt 4) (RatQ.ofInt 16)
      ⟨1, 4, by decide⟩ RatQ.one ⟨9, 2, by decide⟩ (RatQ.ofInt 18),
    mkVA4 "va4_bug3_rescaled_exact_501_101"
      RatQ.one RatQ.one RatQ.one (RatQ.ofInt 5)
      ⟨1, 100, by decide⟩ RatQ.one ⟨101, 100, by decide⟩ ⟨501, 100, by decide⟩,
    mkVA4 "va4_neg_bug3_naive_unrescaled"
      RatQ.one RatQ.one RatQ.one (RatQ.ofInt 5)
      ⟨1, 100, by decide⟩ RatQ.one (RatQ.ofInt 2) (RatQ.ofInt 6)
  ]
  let va4cOk := checkInsertDeleteExact (RatQ.ofInt 5) (RatQ.ofInt 17) ⟨3, 4, by decide⟩ ⟨7, 2, by decide⟩
  let va4cStr :=
    "    {\"id\": \"va4c_insert_delete_exact\", \"w\": {\"num\": 5, \"den\": 1}, " ++
    "\"s\": {\"num\": 17, \"den\": 1}, \"dw\": {\"num\": 3, \"den\": 4}, " ++
    "\"v\": {\"num\": 7, \"den\": 2}, \"check_pass\": " ++ jBool va4cOk ++ "}"
  let va5 : List String := [
    mkVA5 "va5_certified_within_eps"
      (RatQ.ofInt 19) (RatQ.ofInt 57) RatQ.one (RatQ.ofInt 5)
      RatQ.one (RatQ.ofInt 5) ⟨1, 4, by decide⟩ (by decide) (by decide),
    mkVA5 "va5_zero_omit_exact"
      (RatQ.ofInt 10) (RatQ.ofInt 33) RatQ.zero RatQ.zero
      RatQ.one (RatQ.ofInt 5) ⟨1, 100, by decide⟩ (by decide) (by decide),
    mkVA5 "va5_neg_bug4_truncation_exceeds_eps"
      RatQ.one RatQ.one RatQ.one (RatQ.ofInt 5)
      RatQ.one (RatQ.ofInt 5) ⟨1, 4, by decide⟩ (by decide) (by decide),
    mkVA5 "va5_boundary_tight_exact"
      (RatQ.ofInt 15) (RatQ.ofInt 15) RatQ.one (RatQ.ofInt 5)
      RatQ.one (RatQ.ofInt 5) ⟨1, 4, by decide⟩ (by decide) (by decide)
  ]
  "{\n" ++
  "  \"schema\": \"vistacert.golden_vectors.v1\",\n" ++
  "  \"lean_version\": \"4.37.0\",\n" ++
  "  \"koalabear_prime\": " ++ jNat koalaBearP ++ ",\n" ++
  "  \"va1a_splits\": [\n" ++ String.intercalate ",\n" va1a ++ "\n  ],\n" ++
  "  \"va1b_folded_pca\": [\n" ++ String.intercalate ",\n" va1b ++ "\n  ],\n" ++
  "  \"va2_multiset\": [\n" ++ String.intercalate ",\n" va2 ++ "\n  ],\n" ++
  "  \"va3_topk\": [\n" ++ String.intercalate ",\n" va3 ++ "\n  ],\n" ++
  "  \"va4_softmax_monoid\": [\n" ++ String.intercalate ",\n" va4 ++ "\n  ],\n" ++
  "  \"va4c_insert_delete\": [\n" ++ va4cStr ++ "\n  ],\n" ++
  "  \"va5_facet_bounds\": [\n" ++ String.intercalate ",\n" va5 ++ "\n  ]\n" ++
  "}\n"

end EmitGolden

def main : IO Unit := do
  let cwd ← IO.currentDir
  let inLeanDir ← (cwd / "lakefile.toml").pathExists
  let artifactsDir := if inLeanDir then cwd / ".." / "artifacts" else cwd / "artifacts"
  IO.FS.createDirAll artifactsDir
  let jsonPath := artifactsDir / "golden_vectors.json"
  let shaPath := artifactsDir / "golden_vectors.json.sha256"
  let payload := EmitGolden.buildGoldenJson
  IO.FS.writeFile jsonPath payload
  let digest := EmitGolden.sha256Hex payload.toUTF8
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println s!"VISTACert EmitGoldenVectors OK: {jsonPath} sha256={digest}"
