import VISTACert

/-!
# The Theorems of VISTACert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `List`, `Prop`).
- Each theorem `example` restates all 28 curated headline theorems across every core paper
  theorem family (`KoalaBear F_P`, `VA1a`–`VA1b`, `VA2`, `VA3`, `VA4a`–`VA4c`, `VA5`,
  concrete refutations `BUG1a`–`BUG5` & `ATK-03`, and executable certificate soundness bridges)
  with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Quot.sound}` (`7` zero-axiom, `18` `[propext]`-only,
  `3` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
  `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open VISTACert

namespace VISTACert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : koalaBearP = 2130706433 := rfl

example (n : Nat) : (Fp.ofNat n).val = n % koalaBearP := rfl
example : Fp.zero.val = 0 ∧ Fp.one.val = 1 := ⟨rfl, rfl⟩
example (a b : Fp) : (Fp.add a b).val = (a.val + b.val) % koalaBearP := rfl
example (a b : Fp) : (Fp.mul a b).val = (a.val * b.val) % koalaBearP := rfl
example (active : Bool) (alpha h : Fp) :
    Fp.slotFactor active alpha h = (if active then Fp.add alpha h else Fp.one) := rfl

example (z : Int) : RatQ.ofInt z = ⟨z, 1, Nat.zero_lt_one⟩ := rfl
example (a b : RatQ) : RatQ.eqv a b = (a.num * (b.den : Int) = b.num * (a.den : Int)) := rfl
example (a b : RatQ) : RatQ.le a b = (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := rfl
example (a b : RatQ) : RatQ.lt a b = (a.num * (b.den : Int) < b.num * (a.den : Int)) := rfl
example (a b : RatQ) :
    RatQ.add a b =
      ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
        Nat.mul_pos a.den_pos b.den_pos⟩ := rfl
example (a : RatQ) : RatQ.neg a = ⟨-a.num, a.den, a.den_pos⟩ := rfl
example (a b : RatQ) : RatQ.sub a b = RatQ.add a (RatQ.neg b) := rfl
example (a b : RatQ) :
    RatQ.mul a b = ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ := rfl
example (a : RatQ) : RatQ.abs a = ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩ := rfl
example (a b : RatQ) (hb : (0 : Int) < b.num) :
    RatQ.divPos a b hb =
      ⟨a.num * (b.den : Int), a.den * b.num.toNat,
        Nat.mul_pos a.den_pos (RatQ.toNat_pos_of_pos hb)⟩ := rfl

example (y : List Int) : dotInt [] y = 0 := rfl
example (a b : Int) (as bs : List Int) :
    dotInt (a :: as) (b :: bs) = a * b + dotInt as bs := rfl
example (c : Int) (v : List Int) : vecScale c v = v.map (fun a => c * a) := rfl
example (a b : Int) (as bs : List Int) :
    vecAdd (a :: as) (b :: bs) = (a + b) :: vecAdd as bs := rfl
example (P : List (List Int)) (x : List Int) :
    matVecMul P x = P.map (fun row => dotInt row x) := rfl
example (u : List Int) (d : Nat) :
    matTransposeVecMul [] u d = List.replicate d 0 := rfl
example (row : List Int) (rows : List (List Int)) (ui : Int) (rest : List Int) (d : Nat) :
    matTransposeVecMul (row :: rows) (ui :: rest) d =
      vecAdd (vecScale ui row) (matTransposeVecMul rows rest d) := rfl
example (y : List Int) : sqL2Int [] y = 0 := rfl
example (a b : Int) (as bs : List Int) :
    sqL2Int (a :: as) (b :: bs) = (a - b) * (a - b) + sqL2Int as bs := rfl

example (h : Hyperplane) (x : List Int) :
    goesRight h x = decide (h.threshold ≤ dotInt h.normal x) := rfl
example (h : Hyperplane) (x : List Int) :
    goesLeft h x = decide (dotInt h.normal x < h.threshold) := rfl

example (alpha : Fp) : grandProduct alpha [] = Fp.one := rfl
example (alpha h : Fp) (hs : List Fp) :
    grandProduct alpha (h :: hs) = Fp.mul (Fp.add alpha h) (grandProduct alpha hs) := rfl
example (alpha : Fp) : bucketProduct alpha [] = Fp.one := rfl
example (alpha : Fp) (s : BucketSlot) (ss : List BucketSlot) :
    bucketProduct alpha (s :: ss) =
      Fp.mul (Fp.slotFactor s.active alpha s.recordHash) (bucketProduct alpha ss) := rfl
example : activeHashes [] = [] := rfl
example (s : BucketSlot) (ss : List BucketSlot) :
    activeHashes (s :: ss) =
      (if s.active then s.recordHash :: activeHashes ss else activeHashes ss) := rfl
example (alpha : Fp) : indexProduct alpha [] = Fp.one := rfl
example (alpha : Fp) (b : List BucketSlot) (bs : List (List BucketSlot)) :
    indexProduct alpha (b :: bs) = Fp.mul (bucketProduct alpha b) (indexProduct alpha bs) := rfl
example : indexActiveHashes [] = [] := rfl
example (b : List BucketSlot) (bs : List (List BucketSlot)) :
    indexActiveHashes (b :: bs) = activeHashes b ++ indexActiveHashes bs := rfl

example : isSortedAsc [] = True := rfl
example (a : Int) : isSortedAsc [a] = True := rfl
example (a b : Int) (rest : List Int) :
    isSortedAsc (a :: b :: rest) = (a ≤ b ∧ isSortedAsc (b :: rest)) := rfl
example (a b : Int) (rest : List Int) :
    isSortedAscBool (a :: b :: rest) = (decide (a ≤ b) && isSortedAscBool (b :: rest)) := rfl
example : lastInt [] = 0 := rfl
example (x : Int) : lastInt [x] = x := rfl
example (a x : Int) (rest : List Int) : lastInt (a :: x :: rest) = lastInt (x :: rest) := rfl
example (q : List Int) (vecs : List (List Int)) :
    sqL2Distances q vecs = vecs.map (fun v => sqL2Int q v) := rfl
example (q : List Int) (vecs : List (List Int)) :
    negIpDistances q vecs = vecs.map (fun v => -dotInt q v) := rfl

example (st : FacetStateQ) :
    st.valid =
      ((0 : Int) < st.w.num ∧
        RatQ.le st.vMin st.vMax ∧
        RatQ.le (RatQ.mul st.w st.vMin) st.s ∧
        RatQ.le st.s (RatQ.mul st.w st.vMax)) := rfl
example (st : FacetStateQ) (hw : (0 : Int) < st.w.num) :
    FacetStateQ.estimate st hw = RatQ.divPos st.s st.w hw := rfl
example (sigma : RatQ) (st : FacetStateQ) :
    FacetStateQ.rescale sigma st =
      { st with w := RatQ.mul sigma st.w, s := RatQ.mul sigma st.s } := rfl
example (a b : FacetStateQ) (scaleA scaleB : RatQ) :
    FacetStateQ.mergeScaled a b scaleA scaleB =
      { anchor := max a.anchor b.anchor
        w      := RatQ.add (RatQ.mul scaleA a.w) (RatQ.mul scaleB b.w)
        s      := RatQ.add (RatQ.mul scaleA a.s) (RatQ.mul scaleB b.s)
        vMin   := if RatQ.le a.vMin b.vMin then a.vMin else b.vMin
        vMax   := if RatQ.le b.vMax a.vMax then a.vMax else b.vMax } := rfl
example (st : FacetStateQ) (dw v : RatQ) :
    FacetStateQ.insertItem st dw v =
      { st with w := RatQ.add st.w dw, s := RatQ.add st.s (RatQ.mul dw v) } := rfl
example (st : FacetStateQ) (dw v : RatQ) :
    FacetStateQ.deleteItem st dw v =
      { st with w := RatQ.sub st.w dw, s := RatQ.sub st.s (RatQ.mul dw v) } := rfl

example (q : List Int) (returnedVecs unselectedVecs : List (List Int)) :
    checkTopKL2Dominance q returnedVecs unselectedVecs =
      (!(sqL2Distances q returnedVecs).isEmpty &&
        isSortedAscBool (sqL2Distances q returnedVecs) &&
        (sqL2Distances q unselectedVecs).all
          (fun d => decide (lastInt (sqL2Distances q returnedVecs) ≤ d))) := rfl

example (wObs sObs wOmit sOmit vMin vMax eps : RatQ) :
    checkFacetErrorBudget wObs sObs wOmit sOmit vMin vMax eps =
      (if hwObs : (0 : Int) < wObs.num then
        if hwOmit : (0 : Int) ≤ wOmit.num then
          let wTrue := RatQ.add wObs wOmit
          let hwTrue : (0 : Int) < wTrue.num := RatQ.add_pos_nonneg_num hwObs hwOmit
          let bound := RatQ.mul (RatQ.divPos wOmit wTrue hwTrue) (RatQ.sub vMax vMin)
          decide (RatQ.le vMin vMax) &&
          decide (RatQ.le (RatQ.mul wObs vMin) sObs) &&
          decide (RatQ.le sObs (RatQ.mul wObs vMax)) &&
          decide (RatQ.le (RatQ.mul wOmit vMin) sOmit) &&
          decide (RatQ.le sOmit (RatQ.mul wOmit vMax)) &&
          decide (RatQ.le bound eps)
        else false
      else false) := rfl

/-! ## Module 1: KoalaBear Prime Field Core -/

example : koalaBearP = 2 ^ 31 - 2 ^ 24 + 1 :=
  koalaBearP_formula

/-! ## Theorem Family VA1a & VA1b: Hyperplane Partition & Folded-PCA Adjoint Equivalence -/

example (h : Hyperplane) (x : List Int) :
    goesRight h x = true ∨ goesLeft h x = true :=
  va1a_hyperplane_exhaustive h x

example (h : Hyperplane) (x : List Int) :
    ¬ (goesRight h x = true ∧ goesLeft h x = true) :=
  va1a_hyperplane_exclusive h x

example (P : List (List Int)) (u x : List Int) (d : Nat)
    (hRows : ∀ r ∈ P, r.length = d) (hx : x.length = d) :
    dotInt (matTransposeVecMul P u d) x = dotInt u (matVecMul P x) :=
  va1b_folded_pca_adjoint P u x d hRows hx

example (P : List (List Int)) (u x : List Int) (tau : Int) (d : Nat)
    (hRows : ∀ r ∈ P, r.length = d) (hx : x.length = d) :
    goesRight ⟨matTransposeVecMul P u d, tau⟩ x = goesRight ⟨u, tau⟩ (matVecMul P x) :=
  va1b_folded_pca_split_equiv P u x tau d hRows hx

/-! ## Theorem Family VA2: KoalaBear Multiset Conservation, Padding-1 Invariance & BUG1/ATK-03 -/

example (alpha : Fp) {l₁ l₂ : List Fp} (hp : ListPerm l₁ l₂) :
    grandProduct alpha l₁ = grandProduct alpha l₂ :=
  va2_grandProduct_perm alpha hp

example (alpha : Fp) (slots : List BucketSlot) :
    bucketProduct alpha slots = grandProduct alpha (activeHashes slots) :=
  va2_bucketProduct_padding_invariant alpha slots

example (alpha : Fp) (rawHashes : List Fp) (buckets : List (List BucketSlot))
    (hPerm : ListPerm rawHashes (indexActiveHashes buckets)) :
    grandProduct alpha rawHashes = indexProduct alpha buckets :=
  va2_multiset_conservation alpha rawHashes buckets hPerm

example :
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 11] ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7] :=
  bug1a_omission_refuted

example :
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 11] ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 3] :=
  bug1b_duplication_refuted

example :
    Fp.mul (grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7]) (Fp.ofNat 2) ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7] :=
  atk03_nonunit_padding_refuted

/-! ## Theorem Family VA3: Exact Routed Squared-L2 / IP Top-k Dominance & BUG2 Refutation -/

example (q : List Int) (returnedVecs unselectedVecs : List (List Int))
    (hne : returnedVecs ≠ [])
    (hSorted : isSortedAsc (sqL2Distances q returnedVecs))
    (hCutoff : ∀ u ∈ unselectedVecs, lastInt (sqL2Distances q returnedVecs) ≤ sqL2Int q u) :
    ∀ r ∈ returnedVecs, ∀ u ∈ unselectedVecs, sqL2Int q r ≤ sqL2Int q u :=
  va3_sqL2_topk_dominance q returnedVecs unselectedVecs hne hSorted hCutoff

example (q : List Int) (returnedVecs unselectedVecs : List (List Int))
    (hne : returnedVecs ≠ [])
    (hSorted : isSortedAsc (negIpDistances q returnedVecs))
    (hCutoff : ∀ u ∈ unselectedVecs, lastInt (negIpDistances q returnedVecs) ≤ -dotInt q u) :
    ∀ r ∈ returnedVecs, ∀ u ∈ unselectedVecs, dotInt q u ≤ dotInt q r :=
  va3_ip_topk_dominance q returnedVecs unselectedVecs hne hSorted hCutoff

example : ¬ (∀ u ∈ ([4, 12] : List Int), (9 : Int) ≤ u) :=
  bug2_dropped_closer_neighbor_refuted

/-! ## Theorem Family VA4a–VA4c: Overflow-Safe Online Softmax Monoid & O(1) Maintenance -/

example (sigma : RatQ) (st : FacetStateQ)
    (hSig : (0 : Int) < sigma.num) (hw : (0 : Int) < st.w.num) :
    RatQ.eqv (FacetStateQ.estimate (FacetStateQ.rescale sigma st) (RatQ.mul_pos_num hSig hw))
             (FacetStateQ.estimate st hw) :=
  FacetStateQ.va4a_scale_invariance sigma st hSig hw

example (sigma : RatQ) (st : FacetStateQ)
    (hSig : (0 : Int) < sigma.num) (hv : st.valid) :
    (FacetStateQ.rescale sigma st).valid :=
  FacetStateQ.va4a_rescale_preserves_valid sigma st hSig hv

example (mA mB : Int) :
    mA - max mA mB ≤ 0 ∧ mB - max mA mB ≤ 0 :=
  FacetStateQ.va4b_shift_exponents_nonpos mA mB

example (a b : FacetStateQ) (sA sB : RatQ) :
    (FacetStateQ.mergeScaled a b sA sB).anchor = (FacetStateQ.mergeScaled b a sB sA).anchor ∧
    RatQ.eqv (FacetStateQ.mergeScaled a b sA sB).w (FacetStateQ.mergeScaled b a sB sA).w ∧
    RatQ.eqv (FacetStateQ.mergeScaled a b sA sB).s (FacetStateQ.mergeScaled b a sB sA).s :=
  FacetStateQ.va4b_merge_comm a b sA sB

example (a b c : FacetStateQ)
    (sAB_a sAB_b sABC_ab sABC_c sBC_b sBC_c sABC_a sABC_bc : RatQ)
    (hCocycleA : RatQ.eqv (RatQ.mul sABC_ab sAB_a) sABC_a)
    (hCocycleB : RatQ.eqv (RatQ.mul sABC_ab sAB_b) (RatQ.mul sABC_bc sBC_b))
    (hCocycleC : RatQ.eqv sABC_c (RatQ.mul sABC_bc sBC_c)) :
    let lhs := FacetStateQ.mergeScaled (FacetStateQ.mergeScaled a b sAB_a sAB_b) c sABC_ab sABC_c
    let rhs := FacetStateQ.mergeScaled a (FacetStateQ.mergeScaled b c sBC_b sBC_c) sABC_a sABC_bc
    lhs.anchor = rhs.anchor ∧ RatQ.eqv lhs.w rhs.w ∧ RatQ.eqv lhs.s rhs.s :=
  FacetStateQ.va4b_merge_assoc a b c sAB_a sAB_b sABC_ab sABC_c sBC_b sBC_c sABC_a sABC_bc
    hCocycleA hCocycleB hCocycleC

example (st : FacetStateQ) (dw v : RatQ) :
    let st' := FacetStateQ.deleteItem (FacetStateQ.insertItem st dw v) dw v
    st'.anchor = st.anchor ∧ RatQ.eqv st'.w st.w ∧ RatQ.eqv st'.s st.s :=
  FacetStateQ.va4c_insert_delete_exact st dw v

/-! ## Theorem Family VA5: Exact Omitted-Mass Error Envelope, Repair Gate & BUG3–BUG5 -/

example (wObs sObs wOmit sOmit vMin vMax : RatQ)
    (hwObs : (0 : Int) < wObs.num)
    (hwOmit : (0 : Int) ≤ wOmit.num)
    (hObsLo : RatQ.le (RatQ.mul wObs vMin) sObs)
    (hObsHi : RatQ.le sObs (RatQ.mul wObs vMax))
    (hOmitLo : RatQ.le (RatQ.mul wOmit vMin) sOmit)
    (hOmitHi : RatQ.le sOmit (RatQ.mul wOmit vMax)) :
    let wTrue := RatQ.add wObs wOmit
    let hwTrue : (0 : Int) < wTrue.num := RatQ.add_pos_nonneg_num hwObs hwOmit
    let yObs := RatQ.divPos sObs wObs hwObs
    let yTrue := RatQ.divPos (RatQ.add sObs sOmit) wTrue hwTrue
    let omegaOmit := RatQ.divPos wOmit wTrue hwTrue
    let valRange := RatQ.sub vMax vMin
    RatQ.le (RatQ.abs (RatQ.sub yTrue yObs)) (RatQ.mul omegaOmit valRange) :=
  va5_omitted_mass_error_bound wObs sObs wOmit sOmit vMin vMax
    hwObs hwOmit hObsLo hObsHi hOmitLo hOmitHi

example (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
    (hwObs : (0 : Int) < wObs.num)
    (hwOmit : (0 : Int) ≤ wOmit.num)
    (hObsLo : RatQ.le (RatQ.mul wObs vMin) sObs)
    (hObsHi : RatQ.le sObs (RatQ.mul wObs vMax))
    (hOmitLo : RatQ.le (RatQ.mul wOmit vMin) sOmit)
    (hOmitHi : RatQ.le sOmit (RatQ.mul wOmit vMax))
    (hBudget : RatQ.le
      (RatQ.mul (RatQ.divPos wOmit (RatQ.add wObs wOmit) (RatQ.add_pos_nonneg_num hwObs hwOmit))
        (RatQ.sub vMax vMin)) eps) :
    let wTrue := RatQ.add wObs wOmit
    let hwTrue : (0 : Int) < wTrue.num := RatQ.add_pos_nonneg_num hwObs hwOmit
    RatQ.le (RatQ.abs (RatQ.sub (RatQ.divPos (RatQ.add sObs sOmit) wTrue hwTrue)
                                (RatQ.divPos sObs wObs hwObs))) eps :=
  va5_repair_gate_sound wObs sObs wOmit sOmit vMin vMax eps
    hwObs hwOmit hObsLo hObsHi hOmitLo hOmitHi hBudget

example (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
    (hwObs : (0 : Int) < wObs.num)
    (hwOmit : (0 : Int) ≤ wOmit.num)
    (hObsLo : RatQ.le (RatQ.mul wObs vMin) sObs)
    (hObsHi : RatQ.le sObs (RatQ.mul wObs vMax))
    (hOmitLo : RatQ.le (RatQ.mul wOmit vMin) sOmit)
    (hOmitHi : RatQ.le sOmit (RatQ.mul wOmit vMax))
    (hExceed : ¬ RatQ.le
      (RatQ.abs (RatQ.sub (RatQ.divPos (RatQ.add sObs sOmit) (RatQ.add wObs wOmit)
                            (RatQ.add_pos_nonneg_num hwObs hwOmit))
                          (RatQ.divPos sObs wObs hwObs))) eps) :
    ¬ RatQ.le
      (RatQ.mul (RatQ.divPos wOmit (RatQ.add wObs wOmit) (RatQ.add_pos_nonneg_num hwObs hwOmit))
        (RatQ.sub vMax vMin)) eps :=
  va5_repair_gate_must_reject wObs sObs wOmit sOmit vMin vMax eps
    hwObs hwOmit hObsLo hObsHi hOmitLo hOmitHi hExceed

example :
    let avgNaive : RatQ := ⟨3, 1, by decide⟩
    let avgTrue  : RatQ := ⟨501, 101, by decide⟩
    let thresh   : RatQ := ⟨196, 100, by decide⟩
    ¬ RatQ.eqv avgNaive avgTrue ∧ RatQ.lt thresh (RatQ.abs (RatQ.sub avgTrue avgNaive)) :=
  bug3_unrescaled_merge_refuted

example :
    let trueErr : RatQ := ⟨2, 1, by decide⟩
    let eps     : RatQ := ⟨1, 4, by decide⟩
    ¬ RatQ.le trueErr eps :=
  bug4_truncation_exceeds_eps_refuted

example :
    let wObs : RatQ := RatQ.one
    let wOmitFake : RatQ := ⟨1, 20, by decide⟩
    let wTrueFake := RatQ.add wObs wOmitFake
    let rangeG : RatQ := RatQ.ofInt 4
    let fakeBound := RatQ.mul (RatQ.divPos wOmitFake wTrueFake (by decide)) rangeG
    let eps : RatQ := ⟨1, 4, by decide⟩
    let trueErr : RatQ := RatQ.ofInt 2
    RatQ.le fakeBound eps ∧ ¬ RatQ.le trueErr eps :=
  bug5_forged_w_omit_refuted

/-! ## Module 5: Executable Certificate Checker Soundness Bridges -/

example (q : List Int) (returnedVecs unselectedVecs : List (List Int))
    (h : checkTopKL2Dominance q returnedVecs unselectedVecs = true) :
    ∀ r ∈ returnedVecs, ∀ u ∈ unselectedVecs, sqL2Int q r ≤ sqL2Int q u :=
  checkTopKL2Dominance_sound q returnedVecs unselectedVecs h

example (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
    (h : checkFacetErrorBudget wObs sObs wOmit sOmit vMin vMax eps = true) :
    ∃ (hwObs : (0 : Int) < wObs.num) (hwTrue : (0 : Int) < (RatQ.add wObs wOmit).num),
      RatQ.le (RatQ.abs (RatQ.sub (RatQ.divPos (RatQ.add sObs sOmit) (RatQ.add wObs wOmit) hwTrue)
                                  (RatQ.divPos sObs wObs hwObs))) eps :=
  checkFacetErrorBudget_sound wObs sObs wOmit sOmit vMin vMax eps h

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Quot.sound}`, `0 Classical.choice`, `0 sorryAx`) -/

/-- info: 'VISTACert.koalaBearP_formula' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.koalaBearP_formula

/-- info: 'VISTACert.va1a_hyperplane_exhaustive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va1a_hyperplane_exhaustive

/-- info: 'VISTACert.va1a_hyperplane_exclusive' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va1a_hyperplane_exclusive

/-- info: 'VISTACert.va1b_folded_pca_adjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va1b_folded_pca_adjoint

/-- info: 'VISTACert.va1b_folded_pca_split_equiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va1b_folded_pca_split_equiv

/-- info: 'VISTACert.va2_grandProduct_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va2_grandProduct_perm

/-- info: 'VISTACert.va2_bucketProduct_padding_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va2_bucketProduct_padding_invariant

/-- info: 'VISTACert.va2_multiset_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va2_multiset_conservation

/-- info: 'VISTACert.bug1a_omission_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug1a_omission_refuted

/-- info: 'VISTACert.bug1b_duplication_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug1b_duplication_refuted

/-- info: 'VISTACert.atk03_nonunit_padding_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.atk03_nonunit_padding_refuted

/-- info: 'VISTACert.va3_sqL2_topk_dominance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va3_sqL2_topk_dominance

/-- info: 'VISTACert.va3_ip_topk_dominance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va3_ip_topk_dominance

/-- info: 'VISTACert.bug2_dropped_closer_neighbor_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug2_dropped_closer_neighbor_refuted

/-- info: 'VISTACert.FacetStateQ.va4a_scale_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4a_scale_invariance

/-- info: 'VISTACert.FacetStateQ.va4a_rescale_preserves_valid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4a_rescale_preserves_valid

/-- info: 'VISTACert.FacetStateQ.va4b_shift_exponents_nonpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4b_shift_exponents_nonpos

/-- info: 'VISTACert.FacetStateQ.va4b_merge_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4b_merge_comm

/-- info: 'VISTACert.FacetStateQ.va4b_merge_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4b_merge_assoc

/-- info: 'VISTACert.FacetStateQ.va4c_insert_delete_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.FacetStateQ.va4c_insert_delete_exact

/-- info: 'VISTACert.va5_omitted_mass_error_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va5_omitted_mass_error_bound

/-- info: 'VISTACert.va5_repair_gate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va5_repair_gate_sound

/-- info: 'VISTACert.va5_repair_gate_must_reject' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.va5_repair_gate_must_reject

/-- info: 'VISTACert.bug3_unrescaled_merge_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug3_unrescaled_merge_refuted

/-- info: 'VISTACert.bug4_truncation_exceeds_eps_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug4_truncation_exceeds_eps_refuted

/-- info: 'VISTACert.bug5_forged_w_omit_refuted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.bug5_forged_w_omit_refuted

/-- info: 'VISTACert.checkTopKL2Dominance_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.checkTopKL2Dominance_sound

/-- info: 'VISTACert.checkFacetErrorBudget_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms VISTACert.checkFacetErrorBudget_sound

end VISTACert.Challenge
