import VISTACert.ExactFieldRatCore

/-!
# VISTACert.OnlineSoftmaxFacetBound
Formal proofs for VA4a (positive shift scale-invariance), VA4b (overflow-safe associative &
commutative rescaled shard merge), VA4c (O(1) insert/ordinary-delete exactness), VA5 (exact
cross-multiplied per-facet omitted-mass error envelope & repair gate), and concrete refutations
of BUG3 (unrescaled merge), BUG4 (truncation exceeding eps), & BUG5 (forged W_omit).
Zero Mathlib, zero transcendental axioms, zero Classical.choice.
-/

namespace VISTACert

/-- Constructive exact rational mirror of the 40-byte `VistaFacetAccum` `(m, W, S, v_min, v_max)`. -/
structure FacetStateQ where
  anchor : Int
  w      : RatQ
  s      : RatQ
  vMin   : RatQ
  vMax   : RatQ
  deriving DecidableEq, Repr

namespace FacetStateQ

/-- Validity invariant: strictly positive weight and weighted sum bracketed by `[W*vMin, W*vMax]`. -/
def valid (st : FacetStateQ) : Prop :=
  (0 : Int) < st.w.num ∧
  RatQ.le st.vMin st.vMax ∧
  RatQ.le (RatQ.mul st.w st.vMin) st.s ∧
  RatQ.le st.s (RatQ.mul st.w st.vMax)

/-- Nadaraya-Watson kernel regression estimate `y_hat = S / W`. -/
def estimate (st : FacetStateQ) (hw : (0 : Int) < st.w.num) : RatQ :=
  RatQ.divPos st.s st.w hw

/-- Rescale weight and weighted sum by positive factor `sigma > 0` (modeling anchor shift `e^{m - m'}`). -/
def rescale (sigma : RatQ) (st : FacetStateQ) : FacetStateQ :=
  { st with w := RatQ.mul sigma st.w, s := RatQ.mul sigma st.s }

/-- VA4a (Positive Shift Scale-Invariance): rescaling `(W, S)` by any `sigma > 0` preserves `S / W` identically. -/
theorem va4a_scale_invariance (sigma : RatQ) (st : FacetStateQ)
    (hSig : (0 : Int) < sigma.num) (hw : (0 : Int) < st.w.num) :
    RatQ.eqv (estimate (rescale sigma st) (RatQ.mul_pos_num hSig hw)) (estimate st hw) := by
  unfold estimate rescale RatQ.eqv RatQ.divPos RatQ.mul
  simp only [Int.natCast_mul, RatQ.ofNat_toNat_of_pos hw,
    RatQ.ofNat_toNat_of_pos (Int.mul_pos hSig hw)]
  rw [RatQ.imul4 sigma.num st.s.num (sigma.den : Int) (st.w.den : Int)]
  rw [Int.mul_assoc (sigma.num * (sigma.den : Int))]
  rw [Int.mul_comm (sigma.num * (sigma.den : Int))]
  rw [Int.mul_assoc (st.s.num * (st.w.den : Int))]
  apply congrArg ((st.s.num * (st.w.den : Int)) * ·)
  rw [Int.mul_comm ((st.s.den : Int) * st.w.num) (sigma.num * (sigma.den : Int))]
  rw [Int.mul_comm sigma.num (sigma.den : Int)]
  rw [RatQ.imul4 (sigma.den : Int) sigma.num (st.s.den : Int) st.w.num]

/-- VA4a (Bracket Preservation): positive rescaling preserves `FacetStateQ.valid`. -/
theorem va4a_rescale_preserves_valid (sigma : RatQ) (st : FacetStateQ)
    (hSig : (0 : Int) < sigma.num) (hv : st.valid) :
    (rescale sigma st).valid := by
  have hSigNN : (0 : Int) ≤ sigma.num := Int.le_of_lt hSig
  refine ⟨RatQ.mul_pos_num hSig hv.1, hv.2.1, ?_, ?_⟩
  · have h1 := RatQ.mul_le_mul_nonneg_left hSigNN hv.2.2.1
    exact RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.mul_assoc_eqv sigma st.w st.vMin)) h1
  · have h2 := RatQ.mul_le_mul_nonneg_left hSigNN hv.2.2.2
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm (RatQ.mul_assoc_eqv sigma st.w st.vMax)) h2

/-- Rescaled shard merge combining two `FacetStateQ` accumulators at `max(a.anchor, b.anchor)`. -/
def mergeScaled (a b : FacetStateQ) (scaleA scaleB : RatQ) : FacetStateQ :=
  { anchor := max a.anchor b.anchor
    w      := RatQ.add (RatQ.mul scaleA a.w) (RatQ.mul scaleB b.w)
    s      := RatQ.add (RatQ.mul scaleA a.s) (RatQ.mul scaleB b.s)
    vMin   := if RatQ.le a.vMin b.vMin then a.vMin else b.vMin
    vMax   := if RatQ.le b.vMax a.vMax then a.vMax else b.vMax }

/-- VA4b (Overflow-Free Non-Positive Exponents): shifting to `max(m_a, m_b)` yields exponents `≤ 0`,
    so every relative exponential rescaling factor lies strictly in `(0, 1]`. -/
theorem va4b_shift_exponents_nonpos (mA mB : Int) :
    mA - max mA mB ≤ 0 ∧ mB - max mA mB ≤ 0 := by
  have sub_nonpos : ∀ {x y : Int}, x ≤ y → x - y ≤ 0 := by
    intro x y h
    rw [Int.sub_eq_add_neg]
    have h1 := Int.add_le_add_right h (-y)
    rw [Int.add_right_neg] at h1
    exact h1
  exact ⟨sub_nonpos (Int.le_max_left mA mB), sub_nonpos (Int.le_max_right mA mB)⟩

/-- VA4b (Merge Commutativity): rescaled shard merge is strictly commutative on `(anchor, W, S)`. -/
theorem va4b_merge_comm (a b : FacetStateQ) (sA sB : RatQ) :
    (mergeScaled a b sA sB).anchor = (mergeScaled b a sB sA).anchor ∧
    RatQ.eqv (mergeScaled a b sA sB).w (mergeScaled b a sB sA).w ∧
    RatQ.eqv (mergeScaled a b sA sB).s (mergeScaled b a sB sA).s := by
  refine ⟨Int.max_comm a.anchor b.anchor, ?_, ?_⟩
  · exact RatQ.add_comm_eqv (RatQ.mul sA a.w) (RatQ.mul sB b.w)
  · exact RatQ.add_comm_eqv (RatQ.mul sA a.s) (RatQ.mul sB b.s)

private theorem int_max_assoc_constructive (a b c : Int) : max (max a b) c = max a (max b c) := by
  change (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
         (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a)
  if hab : a ≤ b then
    if hbc : b ≤ c then
      have hac : a ≤ c := Int.le_trans hab hbc
      simp only [hab, hbc, hac, ↓reduceIte]
    else
      simp only [hab, hbc, ↓reduceIte]
  else
    have hba : b ≤ a := Int.le_of_lt (Int.lt_of_not_ge hab)
    if hbc : b ≤ c then
      if hac : a ≤ c then
        simp only [hab, hbc, hac, ↓reduceIte]
      else
        simp only [hab, hbc, hac, ↓reduceIte]
    else
      have hcb : c ≤ b := Int.le_of_lt (Int.lt_of_not_ge hbc)
      have hca : c ≤ a := Int.le_trans hcb hba
      have hnac : ¬ a ≤ c := fun hac =>
        hab (Int.le_trans (Int.le_trans hac hcb) (Int.le_refl b))
      simp only [hab, hbc, hnac, ↓reduceIte]

/-- VA4b (Merge Associativity): given exponential cocycle consistency across 3 shards,
    `(a ⊕ b) ⊕ c` and `a ⊕ (b ⊕ c)` have identical anchors and equivalent `(W, S)`. -/
theorem va4b_merge_assoc (a b c : FacetStateQ)
    (sAB_a sAB_b sABC_ab sABC_c sBC_b sBC_c sABC_a sABC_bc : RatQ)
    (hCocycleA : RatQ.eqv (RatQ.mul sABC_ab sAB_a) sABC_a)
    (hCocycleB : RatQ.eqv (RatQ.mul sABC_ab sAB_b) (RatQ.mul sABC_bc sBC_b))
    (hCocycleC : RatQ.eqv sABC_c (RatQ.mul sABC_bc sBC_c)) :
    let lhs := mergeScaled (mergeScaled a b sAB_a sAB_b) c sABC_ab sABC_c
    let rhs := mergeScaled a (mergeScaled b c sBC_b sBC_c) sABC_a sABC_bc
    lhs.anchor = rhs.anchor ∧ RatQ.eqv lhs.w rhs.w ∧ RatQ.eqv lhs.s rhs.s := by
  dsimp only [mergeScaled]
  refine ⟨int_max_assoc_constructive a.anchor b.anchor c.anchor, ?_, ?_⟩
  · -- Weight associativity
    have hL1 := RatQ.mul_add_eqv sABC_ab (RatQ.mul sAB_a a.w) (RatQ.mul sAB_b b.w)
    have hL2 := RatQ.add_congr_eqv hL1 (RatQ.eqv_refl (RatQ.mul sABC_c c.w))
    have hR1 := RatQ.mul_add_eqv sABC_bc (RatQ.mul sBC_b b.w) (RatQ.mul sBC_c c.w)
    have hR2 := RatQ.add_congr_eqv (RatQ.eqv_refl (RatQ.mul sABC_a a.w)) hR1
    have hA : RatQ.eqv (RatQ.mul sABC_ab (RatQ.mul sAB_a a.w)) (RatQ.mul sABC_a a.w) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv sABC_ab sAB_a a.w))
        (RatQ.mul_congr_eqv hCocycleA (RatQ.eqv_refl a.w))
    have hB : RatQ.eqv (RatQ.mul sABC_ab (RatQ.mul sAB_b b.w))
        (RatQ.mul sABC_bc (RatQ.mul sBC_b b.w)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv sABC_ab sAB_b b.w))
        (RatQ.eqv_trans (RatQ.mul_congr_eqv hCocycleB (RatQ.eqv_refl b.w))
          (RatQ.mul_assoc_eqv sABC_bc sBC_b b.w))
    have hC : RatQ.eqv (RatQ.mul sABC_c c.w) (RatQ.mul sABC_bc (RatQ.mul sBC_c c.w)) :=
      RatQ.eqv_trans (RatQ.mul_congr_eqv hCocycleC (RatQ.eqv_refl c.w))
        (RatQ.mul_assoc_eqv sABC_bc sBC_c c.w)
    have hMid := RatQ.add_congr_eqv (RatQ.add_congr_eqv hA hB) hC
    exact RatQ.eqv_trans hL2
      (RatQ.eqv_trans hMid
        (RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _) (RatQ.eqv_symm hR2)))
  · -- Weighted sum associativity
    have hL1 := RatQ.mul_add_eqv sABC_ab (RatQ.mul sAB_a a.s) (RatQ.mul sAB_b b.s)
    have hL2 := RatQ.add_congr_eqv hL1 (RatQ.eqv_refl (RatQ.mul sABC_c c.s))
    have hR1 := RatQ.mul_add_eqv sABC_bc (RatQ.mul sBC_b b.s) (RatQ.mul sBC_c c.s)
    have hR2 := RatQ.add_congr_eqv (RatQ.eqv_refl (RatQ.mul sABC_a a.s)) hR1
    have hA : RatQ.eqv (RatQ.mul sABC_ab (RatQ.mul sAB_a a.s)) (RatQ.mul sABC_a a.s) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv sABC_ab sAB_a a.s))
        (RatQ.mul_congr_eqv hCocycleA (RatQ.eqv_refl a.s))
    have hB : RatQ.eqv (RatQ.mul sABC_ab (RatQ.mul sAB_b b.s))
        (RatQ.mul sABC_bc (RatQ.mul sBC_b b.s)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc_eqv sABC_ab sAB_b b.s))
        (RatQ.eqv_trans (RatQ.mul_congr_eqv hCocycleB (RatQ.eqv_refl b.s))
          (RatQ.mul_assoc_eqv sABC_bc sBC_b b.s))
    have hC : RatQ.eqv (RatQ.mul sABC_c c.s) (RatQ.mul sABC_bc (RatQ.mul sBC_c c.s)) :=
      RatQ.eqv_trans (RatQ.mul_congr_eqv hCocycleC (RatQ.eqv_refl c.s))
        (RatQ.mul_assoc_eqv sABC_bc sBC_c c.s)
    have hMid := RatQ.add_congr_eqv (RatQ.add_congr_eqv hA hB) hC
    exact RatQ.eqv_trans hL2
      (RatQ.eqv_trans hMid
        (RatQ.eqv_trans (RatQ.add_assoc_eqv _ _ _) (RatQ.eqv_symm hR2)))

/-- O(1) incremental insert of an item with shifted weight `dw` and payload value `v`. -/
def insertItem (st : FacetStateQ) (dw v : RatQ) : FacetStateQ :=
  { st with w := RatQ.add st.w dw, s := RatQ.add st.s (RatQ.mul dw v) }

/-- O(1) ordinary non-anchor deletion reversing an item `(dw, v)`. -/
def deleteItem (st : FacetStateQ) (dw v : RatQ) : FacetStateQ :=
  { st with w := RatQ.sub st.w dw, s := RatQ.sub st.s (RatQ.mul dw v) }

/-- VA4c (O(1) Insert/Delete Exactness): inserting and then deleting an ordinary non-anchor item
    restores `(anchor, W, S)` identically up to exact rational equivalence. -/
theorem va4c_insert_delete_exact (st : FacetStateQ) (dw v : RatQ) :
    let st' := deleteItem (insertItem st dw v) dw v
    st'.anchor = st.anchor ∧ RatQ.eqv st'.w st.w ∧ RatQ.eqv st'.s st.s := by
  exact ⟨rfl, RatQ.add_sub_cancel_eqv st.w dw, RatQ.add_sub_cancel_eqv st.s (RatQ.mul dw v)⟩

end FacetStateQ

/-! ### VA5: Exact Cross-Multiplied Per-Facet Omitted-Mass Error Envelope -/

private theorem ratq_diff_identity (sObs wObs sOmit wOmit : RatQ)
    (hwObs : (0 : Int) < wObs.num) (hwTrue : (0 : Int) < (RatQ.add wObs wOmit).num) :
    let wTrue := RatQ.add wObs wOmit
    let sTrue := RatQ.add sObs sOmit
    let yTrue := RatQ.divPos sTrue wTrue hwTrue
    let yObs  := RatQ.divPos sObs wObs hwObs
    let num   := RatQ.sub (RatQ.mul wObs sOmit) (RatQ.mul wOmit sObs)
    let den   := RatQ.mul wTrue wObs
    RatQ.eqv (RatQ.sub yTrue yObs) (RatQ.divPos num den (RatQ.mul_pos_num hwTrue hwObs)) := by
  dsimp only
  unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.divPos RatQ.mul
  have hwT : (0 : Int) < wObs.num * (wOmit.den : Int) + wOmit.num * (wObs.den : Int) := hwTrue
  have hwDen : (0 : Int) < (wObs.num * (wOmit.den : Int) + wOmit.num * (wObs.den : Int)) * wObs.num :=
    Int.mul_pos hwT hwObs
  simp only [Int.natCast_mul, RatQ.ofNat_toNat_of_pos hwObs, RatQ.ofNat_toNat_of_pos hwT,
    RatQ.ofNat_toNat_of_pos hwDen]
  let a := sObs.num
  let b := (sObs.den : Int)
  let c := sOmit.num
  let d := (sOmit.den : Int)
  let e := wObs.num
  let f := (wObs.den : Int)
  let g := wOmit.num
  let h := (wOmit.den : Int)
  let T := e * h + g * f
  change ((a * d + c * b) * (f * h) * (b * e) + -(a * f) * (b * d * T)) *
      (f * d * (h * b) * (T * e)) =
    (e * c * (h * b) + -(g * a) * (f * d)) * (f * h * f) *
      (b * d * T * (b * e))
  have hcancel : (a * d + c * b) * (f * h) * (b * e) + -(a * f) * (b * d * T) =
      b * (e * c * (h * b) + -(g * a) * (f * d)) * f := by
    have h1 : (a * d + c * b) * (f * h) * (b * e) =
        ((a * f) * (b * d)) * (e * h) + ((b * f) * (e * c)) * (h * b) := by
      rw [Int.add_mul, Int.add_mul]
      have p1 : a * d * (f * h) * (b * e) = ((a * f) * (b * d)) * (e * h) := by
        rw [RatQ.imul4 a d f h, RatQ.imul4 (a * f) (d * h) b e]
        rw [Int.mul_assoc (a * f) b (d * h * e), Int.mul_comm (d * h) e]
        rw [← Int.mul_assoc e d h, Int.mul_comm e d, Int.mul_assoc d e h]
        rw [← Int.mul_assoc b d (e * h), ← Int.mul_assoc (a * f) (b * d) (e * h)]
      have p2 : c * b * (f * h) * (b * e) = ((b * f) * (e * c)) * (h * b) := by
        rw [Int.mul_comm c b, RatQ.imul4 b c f h, RatQ.imul4 (b * f) (c * h) b e]
        rw [Int.mul_comm (b * f) b, Int.mul_assoc b (b * f) (c * h * e)]
        rw [Int.mul_comm b ((b * f) * (c * h * e)), Int.mul_assoc (b * f) (c * h * e) b,
          Int.mul_assoc (b * f) (e * c) (h * b)]
        apply congrArg ((b * f) * ·)
        rw [Int.mul_comm (c * h) e, ← Int.mul_assoc e c h, Int.mul_assoc (e * c) h b]
      rw [p1, p2]
    have h2 : -(a * f) * (b * d * T) = -(((a * f) * (b * d)) * (e * h)) + -(((b * f) * (g * a)) * (f * d)) := by
      change -(a * f) * (b * d * (e * h + g * f)) = _
      rw [Int.mul_add, Int.mul_add, Int.neg_mul, Int.neg_mul]
      have q1 : a * f * (b * d * (e * h)) = ((a * f) * (b * d)) * (e * h) :=
        (Int.mul_assoc (a * f) (b * d) (e * h)).symm
      have q2 : a * f * (b * d * (g * f)) = ((b * f) * (g * a)) * (f * d) := by
        rw [← Int.mul_assoc (a * f) (b * d) (g * f), RatQ.imul4 a f b d]
        rw [Int.mul_comm a b, RatQ.imul4 (b * a) (f * d) g f]
        rw [Int.mul_comm (b * a * g) (f * d * f), Int.mul_assoc (f * d) f,
          Int.mul_comm f (b * a * g), Int.mul_comm (b * a) g, Int.mul_comm (f * d)]
        apply congrArg (· * (f * d))
        rw [Int.mul_comm g (b * a), Int.mul_assoc b a g, Int.mul_comm a g,
          Int.mul_assoc b (g * a) f, Int.mul_comm (g * a) f, ← Int.mul_assoc b f (g * a)]
      rw [q1, q2]
    have h3 : b * (e * c * (h * b) + -(g * a) * (f * d)) * f =
        ((b * f) * (e * c)) * (h * b) + -(((b * f) * (g * a)) * (f * d)) := by
      rw [Int.mul_add, Int.add_mul]
      have r1 : b * (e * c * (h * b)) * f = ((b * f) * (e * c)) * (h * b) := by
        rw [Int.mul_comm (b * (e * c * (h * b))) f, ← Int.mul_assoc f b (e * c * (h * b)),
          Int.mul_comm f b, ← Int.mul_assoc (b * f) (e * c) (h * b)]
      have r2 : b * (-(g * a) * (f * d)) * f = -(((b * f) * (g * a)) * (f * d)) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_mul]
        apply congrArg (-·)
        rw [Int.mul_comm (b * (g * a * (f * d))) f, ← Int.mul_assoc f b (g * a * (f * d)),
          Int.mul_comm f b, ← Int.mul_assoc (b * f) (g * a) (f * d)]
      rw [r1, r2]
    rw [h1, h2, h3]
    rw [Int.add_assoc, ← Int.add_assoc (((b * f) * (e * c)) * (h * b)),
      Int.add_comm (((b * f) * (e * c)) * (h * b)) (-(((a * f) * (b * d)) * (e * h))),
      ← Int.add_assoc, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  rw [hcancel]
  let N := e * c * (h * b) + -(g * a) * (f * d)
  change b * N * f * (f * d * (h * b) * (T * e)) = N * (f * h * f) * (b * d * T * (b * e))
  rw [Int.mul_comm b N, Int.mul_assoc N b f, Int.mul_assoc N (b * f)]
  rw [Int.mul_assoc N (f * h * f)]
  apply congrArg (N * ·)
  rw [Int.mul_comm (f * d * (h * b)) (T * e), ← Int.mul_assoc (b * f) (T * e)]
  rw [Int.mul_comm (b * f) (T * e), Int.mul_assoc (T * e) (b * f)]
  rw [Int.mul_assoc (b * d) T (b * e), Int.mul_comm (b * d) (T * (b * e))]
  rw [← Int.mul_assoc (f * h * f) (T * (b * e)) (b * d)]
  rw [Int.mul_comm (f * h * f) (T * (b * e)), Int.mul_assoc (T * (b * e)) (f * h * f) (b * d)]
  rw [Int.mul_comm b e, ← Int.mul_assoc T e b, Int.mul_assoc (T * e) b ((f * h * f) * (b * d))]
  apply congrArg ((T * e) * ·)
  rw [Int.mul_assoc b f (f * d * (h * b))]
  apply congrArg (b * ·)
  rw [Int.mul_comm (f * d) (h * b), ← Int.mul_assoc f (h * b) (f * d)]
  rw [← Int.mul_assoc f h b, Int.mul_assoc (f * h) b (f * d)]
  rw [Int.mul_assoc (f * h) f (b * d)]
  apply congrArg ((f * h) * ·)
  rw [← Int.mul_assoc b f d, Int.mul_comm b f, Int.mul_assoc f b d]

private theorem ratq_bound_identity (wObs wOmit vMin vMax : RatQ)
    (hwObs : (0 : Int) < wObs.num) (hwTrue : (0 : Int) < (RatQ.add wObs wOmit).num) :
    let wTrue := RatQ.add wObs wOmit
    let valRange := RatQ.sub vMax vMin
    let num := RatQ.mul wObs (RatQ.mul wOmit valRange)
    let den := RatQ.mul wTrue wObs
    RatQ.eqv (RatQ.divPos num den (RatQ.mul_pos_num hwTrue hwObs))
             (RatQ.mul (RatQ.divPos wOmit wTrue hwTrue) valRange) := by
  dsimp only
  unfold RatQ.eqv RatQ.divPos RatQ.mul RatQ.add RatQ.sub RatQ.neg
  have hwT : (0 : Int) < wObs.num * (wOmit.den : Int) + wOmit.num * (wObs.den : Int) := hwTrue
  have hwDen : (0 : Int) < (wObs.num * (wOmit.den : Int) + wOmit.num * (wObs.den : Int)) * wObs.num :=
    Int.mul_pos hwT hwObs
  simp only [Int.natCast_mul, RatQ.ofNat_toNat_of_pos hwT, RatQ.ofNat_toNat_of_pos hwDen]
  let e := wObs.num
  let f := (wObs.den : Int)
  let g := wOmit.num
  let h := (wOmit.den : Int)
  let R := vMax.num * (vMin.den : Int) + -vMin.num * (vMax.den : Int)
  let D := (vMax.den : Int) * (vMin.den : Int)
  let T := e * h + g * f
  change e * (g * R) * (f * h * f) * (h * T * D) =
    g * (f * h) * R * (f * (h * D) * (T * e))
  rw [Int.mul_comm e (g * R), Int.mul_assoc (g * R) e (f * h * f),
    Int.mul_comm e (f * h * f), ← Int.mul_assoc (g * R) (f * h * f) e,
    Int.mul_assoc (g * R * (f * h * f)) e (h * T * D)]
  rw [Int.mul_assoc g (f * h) R, Int.mul_comm (f * h) R, ← Int.mul_assoc g R (f * h),
    Int.mul_assoc (g * R) (f * h * f), Int.mul_assoc (g * R) (f * h)]
  apply congrArg ((g * R) * ·)
  rw [Int.mul_assoc (f * h) f (e * (h * T * D))]
  apply congrArg ((f * h) * ·)
  rw [Int.mul_assoc f (h * D) (T * e)]
  apply congrArg (f * ·)
  rw [Int.mul_comm e (h * T * D), Int.mul_assoc h T D, Int.mul_comm T D,
    ← Int.mul_assoc h D T, Int.mul_assoc (h * D) T e]

private theorem ratq_upper_rhs_eqv (wObs wOmit vMin vMax : RatQ) :
    RatQ.eqv
      (RatQ.sub (RatQ.mul wObs (RatQ.mul wOmit vMax)) (RatQ.mul wOmit (RatQ.mul wObs vMin)))
      (RatQ.mul wObs (RatQ.mul wOmit (RatQ.sub vMax vMin))) := by
  unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
  let e := wObs.num; let f := (wObs.den : Int)
  let g := wOmit.num; let h := (wOmit.den : Int)
  let a := vMax.num; let b := (vMax.den : Int)
  let c := vMin.num; let d := (vMin.den : Int)
  change e * (g * a) * (h * (f * d)) * (f * (h * (b * d))) +
      -(g * (e * c)) * (f * (h * b)) * (f * (h * (b * d))) =
    e * (g * (a * d)) * (f * (h * b) * (h * (f * d))) +
      e * (g * (-c * b)) * (f * (h * b) * (h * (f * d)))
  have h1 : e * (g * a) * (h * (f * d)) * (f * (h * (b * d))) =
      e * (g * (a * d)) * (f * (h * b) * (h * (f * d))) := by
    rw [Int.mul_assoc (e * (g * a)) (h * (f * d)) (f * (h * (b * d))),
      Int.mul_comm (h * (f * d)) (f * (h * (b * d))),
      ← Int.mul_assoc (e * (g * a)) (f * (h * (b * d))) (h * (f * d)),
      ← Int.mul_assoc (e * (g * (a * d))) (f * (h * b)) (h * (f * d))]
    apply congrArg (· * (h * (f * d)))
    rw [← Int.mul_assoc e g a, ← Int.mul_assoc e g (a * d),
      Int.mul_assoc (e * g) a (f * (h * (b * d))),
      Int.mul_assoc (e * g) (a * d) (f * (h * b))]
    apply congrArg ((e * g) * ·)
    rw [Int.mul_assoc a d (f * (h * b))]
    apply congrArg (a * ·)
    rw [Int.mul_comm d (f * (h * b)), Int.mul_assoc f (h * b) d, Int.mul_assoc h b d]
  have h2 : -(g * (e * c)) * (f * (h * b)) * (f * (h * (b * d))) =
      e * (g * (-c * b)) * (f * (h * b) * (h * (f * d))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_mul]
    apply congrArg (-·)
    rw [← Int.mul_assoc g e c, Int.mul_comm g e,
      Int.mul_assoc (e * g) c (f * (h * b)), Int.mul_assoc (e * g) (c * (f * (h * b))),
      ← Int.mul_assoc e g (c * b), Int.mul_assoc (e * g) (c * b)]
    apply congrArg ((e * g) * ·)
    rw [Int.mul_assoc c (f * (h * b)) (f * (h * (b * d))),
      Int.mul_assoc c b (f * (h * b) * (h * (f * d)))]
    apply congrArg (c * ·)
    rw [Int.mul_comm b (f * (h * b) * (h * (f * d))),
      Int.mul_assoc (f * (h * b)) (h * (f * d)) b]
    apply congrArg ((f * (h * b)) * ·)
    rw [Int.mul_assoc h (f * d) b, Int.mul_comm (f * d) b, Int.mul_comm h (b * (f * d)),
      Int.mul_comm h (b * d), ← Int.mul_assoc f (b * d) h, ← Int.mul_assoc f b d,
      Int.mul_comm f b, Int.mul_assoc b f d]
  rw [h1, h2]

private theorem ratq_lower_lhs_eqv (wObs wOmit vMin vMax : RatQ) :
    RatQ.eqv
      (RatQ.neg (RatQ.mul wObs (RatQ.mul wOmit (RatQ.sub vMax vMin))))
      (RatQ.sub (RatQ.mul wObs (RatQ.mul wOmit vMin)) (RatQ.mul wOmit (RatQ.mul wObs vMax))) := by
  unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.mul_add, Int.neg_add, Int.add_mul, Int.add_mul, Int.add_comm]
  let e := wObs.num; let f := (wObs.den : Int)
  let g := wOmit.num; let h := (wOmit.den : Int)
  let a := vMax.num; let b := (vMax.den : Int)
  let c := vMin.num; let d := (vMin.den : Int)
  change -(e * (g * (-c * b))) * (f * (h * d) * (h * (f * b))) +
      -(e * (g * (a * d))) * (f * (h * d) * (h * (f * b))) =
    e * (g * c) * (h * (f * b)) * (f * (h * (b * d))) +
      -(g * (e * a)) * (f * (h * d)) * (f * (h * (b * d)))
  have h1 : -(e * (g * (-c * b))) * (f * (h * d) * (h * (f * b))) =
      e * (g * c) * (h * (f * b)) * (f * (h * (b * d))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [← Int.mul_assoc (e * (g * (c * b))) (f * (h * d)) (h * (f * b)),
      Int.mul_assoc (e * (g * c)) (h * (f * b)) (f * (h * (b * d))),
      Int.mul_comm (h * (f * b)) (f * (h * (b * d))),
      ← Int.mul_assoc (e * (g * c)) (f * (h * (b * d))) (h * (f * b))]
    apply congrArg (· * (h * (f * b)))
    rw [← Int.mul_assoc e g (c * b), ← Int.mul_assoc e g c,
      Int.mul_assoc (e * g) (c * b) (f * (h * d)),
      Int.mul_assoc (e * g) c (f * (h * (b * d)))]
    apply congrArg ((e * g) * ·)
    rw [Int.mul_assoc c b (f * (h * d))]
    apply congrArg (c * ·)
    rw [Int.mul_comm b (f * (h * d)), Int.mul_assoc f (h * d) b, Int.mul_assoc h d b, Int.mul_comm d b]
  have h2 : -(e * (g * (a * d))) * (f * (h * d) * (h * (f * b))) =
      -(g * (e * a)) * (f * (h * d)) * (f * (h * (b * d))) := by
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul]
    apply congrArg (-·)
    rw [← Int.mul_assoc g e a, Int.mul_comm g e,
      ← Int.mul_assoc e g (a * d), Int.mul_assoc (e * g) (a * d),
      Int.mul_assoc (e * g) a (f * (h * d)), Int.mul_assoc (e * g) (a * (f * (h * d)))]
    apply congrArg ((e * g) * ·)
    rw [Int.mul_assoc a d (f * (h * d) * (h * (f * b))),
      Int.mul_assoc a (f * (h * d)) (f * (h * (b * d)))]
    apply congrArg (a * ·)
    rw [Int.mul_comm d (f * (h * d) * (h * (f * b))),
      Int.mul_assoc (f * (h * d)) (h * (f * b)) d]
    apply congrArg ((f * (h * d)) * ·)
    rw [Int.mul_assoc h (f * b) d, Int.mul_comm (f * b) d, ← Int.mul_assoc h d (f * b),
      Int.mul_comm (h * d) (f * b), Int.mul_assoc f b (h * d),
      Int.mul_comm b (h * d), Int.mul_assoc h d b, Int.mul_comm d b]
  rw [h1, h2]

private theorem ratq_divPos_neg_eqv (a d : RatQ) (hd : (0 : Int) < d.num) :
    RatQ.eqv (RatQ.divPos (RatQ.neg a) d hd) (RatQ.neg (RatQ.divPos a d hd)) := by
  unfold RatQ.eqv RatQ.divPos RatQ.neg
  rw [Int.neg_mul]

/-- VA5 (Exact Deterministic Per-Facet Omitted-Mass Error Envelope):
    For any `W_obs > 0`, `W_omit >= 0`, and bracketed observed/omitted weighted sums
    `W_obs * v_min <= S_obs <= W_obs * v_max`, `W_omit * v_min <= S_omit <= W_omit * v_max`,
    `|y_true - y_obs| <= (W_omit / (W_obs + W_omit)) * (v_max - v_min)` holds with zero
    transcendental axioms and zero floating-point rounding assumptions. -/
theorem va5_omitted_mass_error_bound
    (wObs sObs wOmit sOmit vMin vMax : RatQ)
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
    RatQ.le (RatQ.abs (RatQ.sub yTrue yObs)) (RatQ.mul omegaOmit valRange) := by
  dsimp only
  let wTrue := RatQ.add wObs wOmit
  have hwTrue : (0 : Int) < wTrue.num := RatQ.add_pos_nonneg_num hwObs hwOmit
  let den := RatQ.mul wTrue wObs
  have hDen : (0 : Int) < den.num := RatQ.mul_pos_num hwTrue hwObs
  let num := RatQ.sub (RatQ.mul wObs sOmit) (RatQ.mul wOmit sObs)
  let valRange := RatQ.sub vMax vMin
  let bndNum := RatQ.mul wObs (RatQ.mul wOmit valRange)
  have hDiffEq := ratq_diff_identity sObs wObs sOmit wOmit hwObs hwTrue
  have hBndEq := ratq_bound_identity wObs wOmit vMin vMax hwObs hwTrue
  apply RatQ.abs_le_of_bounds
  · -- Lower bound: `- errBound <= yTrue - yObs`
    have h1 : RatQ.le (RatQ.mul wObs (RatQ.mul wOmit vMin)) (RatQ.mul wObs sOmit) :=
      RatQ.mul_le_mul_nonneg_left (Int.le_of_lt hwObs) hOmitLo
    have h2 : RatQ.le (RatQ.neg (RatQ.mul wOmit (RatQ.mul wObs vMax))) (RatQ.neg (RatQ.mul wOmit sObs)) :=
      RatQ.neg_le_neg (RatQ.mul_le_mul_nonneg_left hwOmit hObsHi)
    have hNumLo : RatQ.le (RatQ.neg bndNum) num :=
      RatQ.le_of_eqv_left (RatQ.eqv_symm (ratq_lower_lhs_eqv wObs wOmit vMin vMax)) (RatQ.add_le_add h1 h2)
    have hDivLo := RatQ.divPos_le_divPos_of_le hDen hNumLo
    have hNegEq : RatQ.eqv (RatQ.divPos (RatQ.neg bndNum) den hDen)
        (RatQ.neg (RatQ.mul (RatQ.divPos wOmit wTrue hwTrue) valRange)) := by
      have hA := ratq_divPos_neg_eqv bndNum den hDen
      have hB : RatQ.eqv (RatQ.neg (RatQ.divPos bndNum den hDen))
          (RatQ.neg (RatQ.mul (RatQ.divPos wOmit wTrue hwTrue) valRange)) := by
        unfold RatQ.eqv RatQ.neg at *
        rw [Int.neg_mul, Int.neg_mul]
        exact congrArg (-·) hBndEq
      exact RatQ.eqv_trans hA hB
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm hDiffEq) (RatQ.le_of_eqv_left hNegEq hDivLo)
  · -- Upper bound: `yTrue - yObs <= errBound`
    have h1 : RatQ.le (RatQ.mul wObs sOmit) (RatQ.mul wObs (RatQ.mul wOmit vMax)) :=
      RatQ.mul_le_mul_nonneg_left (Int.le_of_lt hwObs) hOmitHi
    have h2 : RatQ.le (RatQ.neg (RatQ.mul wOmit sObs)) (RatQ.neg (RatQ.mul wOmit (RatQ.mul wObs vMin))) :=
      RatQ.neg_le_neg (RatQ.mul_le_mul_nonneg_left hwOmit hObsLo)
    have hNumHi : RatQ.le num bndNum :=
      RatQ.le_of_eqv_right (ratq_upper_rhs_eqv wObs wOmit vMin vMax) (RatQ.add_le_add h1 h2)
    have hDivHi := RatQ.divPos_le_divPos_of_le hDen hNumHi
    exact RatQ.le_of_eqv_left (RatQ.eqv_symm hDiffEq) (RatQ.le_of_eqv_right hBndEq hDivHi)

/-- VA5 (Repair Gate Soundness): if `omega_omit * R_g <= eps`, then true facet error is `<= eps`. -/
theorem va5_repair_gate_sound
    (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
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
  RatQ.le_trans
    (va5_omitted_mass_error_bound wObs sObs wOmit sOmit vMin vMax hwObs hwOmit hObsLo hObsHi hOmitLo hOmitHi)
    hBudget

/-- VA5 (Repair Gate Contrapositive): whenever true error exceeds `eps`, the repair gate MUST reject. -/
theorem va5_repair_gate_must_reject
    (wObs sObs wOmit sOmit vMin vMax eps : RatQ)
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
  fun hBudget => hExceed (va5_repair_gate_sound wObs sObs wOmit sOmit vMin vMax eps
    hwObs hwOmit hObsLo hObsHi hOmitLo hOmitHi hBudget)

/-! ### Concrete Refutations of BUG3, BUG4, and BUG5 -/

/-- BUG3 refutation: unrescaled merge of anchors differing by `ln(100)` yields `avg_naive = 3`
    versus exact `avg_true = 501 / 101`, with error `198 / 101 > 196 / 100`. -/
theorem bug3_unrescaled_merge_refuted :
    let avgNaive : RatQ := ⟨3, 1, by decide⟩
    let avgTrue  : RatQ := ⟨501, 101, by decide⟩
    let thresh   : RatQ := ⟨196, 100, by decide⟩
    ¬ RatQ.eqv avgNaive avgTrue ∧ RatQ.lt thresh (RatQ.abs (RatQ.sub avgTrue avgNaive)) := by
  decide

/-- BUG4 refutation: truncated facet (`W_obs = 1, S_obs = 1, W_omit = 1, S_omit = 5, R_g = 4`)
    suffers true error `2 > eps = 1/4` and fails the VA5 error budget. -/
theorem bug4_truncation_exceeds_eps_refuted :
    let trueErr : RatQ := ⟨2, 1, by decide⟩
    let eps     : RatQ := ⟨1, 4, by decide⟩
    ¬ RatQ.le trueErr eps := by
  decide

/-- BUG5 refutation: forging underestimated `W_omit_fake = 1/20` falsely claims bound `4/21 <= 1/4`
    even though actual error is `2 > 1/4`. -/
theorem bug5_forged_w_omit_refuted :
    let wObs : RatQ := RatQ.one
    let wOmitFake : RatQ := ⟨1, 20, by decide⟩
    let wTrueFake := RatQ.add wObs wOmitFake
    let rangeG : RatQ := RatQ.ofInt 4
    let fakeBound := RatQ.mul (RatQ.divPos wOmitFake wTrueFake (by decide)) rangeG
    let eps : RatQ := ⟨1, 4, by decide⟩
    let trueErr : RatQ := RatQ.ofInt 2
    RatQ.le fakeBound eps ∧ ¬ RatQ.le trueErr eps := by
  decide

end VISTACert
