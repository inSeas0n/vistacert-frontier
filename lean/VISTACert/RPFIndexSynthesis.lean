import VISTACert.ExactFieldRatCore

/-!
# VISTACert.RPFIndexSynthesis
Formal proofs for VA1a (exclusive/exhaustive hyperplane split), VA1b (folded-PCA adjoint
equivalence), VA2 (KoalaBear prime-field order-independent multiset record conservation
with padding-1 invariance), and concrete refutations of BUG1a (omission) & BUG1b (duplication).
-/

namespace VISTACert

/-- Quantized hyperplane `(normal, threshold)` defining a binary RPF partition. -/
structure Hyperplane where
  normal    : List Int
  threshold : Int
  deriving DecidableEq, Repr

/-- Vector `x` routes to the right child iff `w · x >= threshold`. -/
def goesRight (h : Hyperplane) (x : List Int) : Bool :=
  decide (h.threshold ≤ dotInt h.normal x)

/-- Vector `x` routes to the left child iff `w · x < threshold`. -/
def goesLeft (h : Hyperplane) (x : List Int) : Bool :=
  decide (dotInt h.normal x < h.threshold)

theorem va1a_goesRight_iff (h : Hyperplane) (x : List Int) :
    goesRight h x = true ↔ h.threshold ≤ dotInt h.normal x :=
  decide_eq_true_iff

theorem va1a_goesLeft_iff (h : Hyperplane) (x : List Int) :
    goesLeft h x = true ↔ dotInt h.normal x < h.threshold :=
  decide_eq_true_iff

/-- VA1a (Exhaustiveness): every quantized vector routes either right or left. -/
theorem va1a_hyperplane_exhaustive (h : Hyperplane) (x : List Int) :
    goesRight h x = true ∨ goesLeft h x = true := by
  if hge : h.threshold ≤ dotInt h.normal x then
    exact Or.inl ((va1a_goesRight_iff h x).mpr hge)
  else
    exact Or.inr ((va1a_goesLeft_iff h x).mpr (Int.lt_of_not_ge hge))

/-- VA1a (Exclusivity): no quantized vector routes both right and left. -/
theorem va1a_hyperplane_exclusive (h : Hyperplane) (x : List Int) :
    ¬ (goesRight h x = true ∧ goesLeft h x = true) := by
  intro ⟨hr, hl⟩
  have hge : h.threshold ≤ dotInt h.normal x := (va1a_goesRight_iff h x).mp hr
  have hlt : dotInt h.normal x < h.threshold := (va1a_goesLeft_iff h x).mp hl
  exact Int.not_le.mpr hlt hge

theorem va1a_goesLeft_eq_not_goesRight (h : Hyperplane) (x : List Int) :
    goesLeft h x = !(goesRight h x) := by
  cases hr : goesRight h x with
  | true =>
    cases hl : goesLeft h x with
    | true => exact False.elim (va1a_hyperplane_exclusive h x ⟨hr, hl⟩)
    | false => rfl
  | false =>
    cases va1a_hyperplane_exhaustive h x with
    | inl htr => rw [hr] at htr; cases htr
    | inr htl => exact htl

/-- Check whether vector `x` matches a single split bit (`true` = right, `false` = left). -/
def satisfiesSplit (h : Hyperplane) (bit : Bool) (x : List Int) : Bool :=
  goesRight h x == bit

/-- Check whether vector `x` satisfies every hyperplane constraint along an RPF root-to-leaf path. -/
def satisfiesPath (path : List (Hyperplane × Bool)) (x : List Int) : Bool :=
  path.all (fun p => satisfiesSplit p.1 p.2 x)

theorem satisfiesPath_cons (h : Hyperplane) (b : Bool) (rest : List (Hyperplane × Bool))
    (x : List Int) :
    satisfiesPath ((h, b) :: rest) x = (satisfiesSplit h b x && satisfiesPath rest x) := rfl

/-! ### VA1b: Folded-PCA Adjoint Dot-Product & Routing Equivalence -/

/-- VA1b (Adjoint Identity): `(P^T u) · x = u · (P x)` identically for every `P ∈ Z^{k×d}`. -/
theorem va1b_folded_pca_adjoint (P : List (List Int)) (u x : List Int) (d : Nat)
    (hRows : ∀ r ∈ P, r.length = d) (hx : x.length = d) :
    dotInt (matTransposeVecMul P u d) x = dotInt u (matVecMul P x) := by
  induction P generalizing u with
  | nil =>
    simp only [matTransposeVecMul, matVecMul, List.map_nil, dotInt_nil_right, dotInt_replicate_zero]
  | cons row rows ih =>
    cases u with
    | nil =>
      simp only [matTransposeVecMul, matVecMul, List.map_cons, dotInt_nil_left, dotInt_replicate_zero]
    | cons ui us =>
      have hrow : row.length = d := hRows row (List.mem_cons_self ..)
      have hrows : ∀ r ∈ rows, r.length = d := fun r hr => hRows r (List.mem_cons_of_mem _ hr)
      have hsc_len : (vecScale ui row).length = d := by rw [vecScale_length, hrow]
      have htail_len : (matTransposeVecMul rows us d).length = d :=
        matTransposeVecMul_length rows us d hrows
      unfold matTransposeVecMul matVecMul
      rw [List.map_cons, dotInt]
      rw [dotInt_vecAdd_left (vecScale ui row) (matTransposeVecMul rows us d) x
        (hsc_len.trans htail_len.symm) (hsc_len.trans hx.symm)]
      rw [dotInt_vecScale_left, ih us hrows]
      rfl

/-- VA1b (Routing Equivalence): folding PCA map `P` into hyperplane `u ↦ P^T u` preserves split decisions. -/
theorem va1b_folded_pca_split_equiv (P : List (List Int)) (u x : List Int) (tau : Int) (d : Nat)
    (hRows : ∀ r ∈ P, r.length = d) (hx : x.length = d) :
    goesRight ⟨matTransposeVecMul P u d, tau⟩ x = goesRight ⟨u, tau⟩ (matVecMul P x) := by
  unfold goesRight
  rw [va1b_folded_pca_adjoint P u x d hRows hx]

/-! ### VA2: Order-Independent Prime-Field Multiset Conservation & Padding-1 Invariance -/

/-- Constructive inductive list permutation relation (zero Mathlib). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem ListPerm.refl {α : Type} : ∀ (l : List α), ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (ListPerm.refl xs)

/-- KoalaBear grand product `∏_{h ∈ hashes} (alpha + h) mod P`. -/
def grandProduct (alpha : Fp) : List Fp → Fp
  | [] => Fp.one
  | h :: hs => Fp.mul (Fp.add alpha h) (grandProduct alpha hs)

theorem grandProduct_nil (alpha : Fp) : grandProduct alpha [] = Fp.one := rfl

theorem grandProduct_cons (alpha h : Fp) (hs : List Fp) :
    grandProduct alpha (h :: hs) = Fp.mul (Fp.add alpha h) (grandProduct alpha hs) := rfl

theorem grandProduct_append (alpha : Fp) (l₁ l₂ : List Fp) :
    grandProduct alpha (l₁ ++ l₂) = Fp.mul (grandProduct alpha l₁) (grandProduct alpha l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, grandProduct_nil, Fp.one_mul]
  | cons h hs ih =>
    simp only [List.cons_append, grandProduct_cons, ih, Fp.mul_assoc]

/-- VA2 (Permutation Invariance): KoalaBear grand product is strictly order-independent. -/
theorem va2_grandProduct_perm (alpha : Fp) {l₁ l₂ : List Fp} (hp : ListPerm l₁ l₂) :
    grandProduct alpha l₁ = grandProduct alpha l₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    simp only [grandProduct_cons, ih]
  | swap x y l =>
    simp only [grandProduct_cons]
    exact Fp.mul_left_comm (Fp.add alpha y) (Fp.add alpha x) (grandProduct alpha l)
  | trans _ _ ih₁ ih₂ =>
    exact ih₁.trans ih₂

/-- Fixed-capacity bucket slot carrying an `active` mask and record hash in `F_P`. -/
structure BucketSlot where
  active     : Bool
  recordHash : Fp
  deriving DecidableEq, Repr

/-- Bucket grand product multiplying inactive padding slots by `1 ∈ F_P`. -/
def bucketProduct (alpha : Fp) : List BucketSlot → Fp
  | [] => Fp.one
  | s :: ss => Fp.mul (Fp.slotFactor s.active alpha s.recordHash) (bucketProduct alpha ss)

/-- Active record hashes contained in a bucket. -/
def activeHashes : List BucketSlot → List Fp
  | [] => []
  | s :: ss => if s.active then s.recordHash :: activeHashes ss else activeHashes ss

/-- VA2 (Padding-1 Invariance): inactive slots contribute factor `1` and leave the grand product invariant. -/
theorem va2_bucketProduct_padding_invariant (alpha : Fp) (slots : List BucketSlot) :
    bucketProduct alpha slots = grandProduct alpha (activeHashes slots) := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | mk act rh =>
      cases act with
      | true =>
        change Fp.mul (Fp.add alpha rh) (bucketProduct alpha ss) =
          Fp.mul (Fp.add alpha rh) (grandProduct alpha (activeHashes ss))
        rw [ih]
      | false =>
        change Fp.mul Fp.one (bucketProduct alpha ss) = grandProduct alpha (activeHashes ss)
        rw [Fp.one_mul, ih]

/-- Grand product across all fixed-capacity buckets of an RPF tree. -/
def indexProduct (alpha : Fp) : List (List BucketSlot) → Fp
  | [] => Fp.one
  | b :: bs => Fp.mul (bucketProduct alpha b) (indexProduct alpha bs)

/-- Flattened active record hashes across all buckets of an RPF tree. -/
def indexActiveHashes : List (List BucketSlot) → List Fp
  | [] => []
  | b :: bs => activeHashes b ++ indexActiveHashes bs

theorem va2_indexProduct_eq_activeGrandProduct (alpha : Fp) (buckets : List (List BucketSlot)) :
    indexProduct alpha buckets = grandProduct alpha (indexActiveHashes buckets) := by
  induction buckets with
  | nil => rfl
  | cons b bs ih =>
    simp only [indexProduct, indexActiveHashes, grandProduct_append,
      va2_bucketProduct_padding_invariant, ih]

/-- VA2 (Multiset Conservation): any permutation of raw records across fixed-capacity padded buckets
    preserves the KoalaBear prime-field grand-product commitment identically for every challenge `alpha`. -/
theorem va2_multiset_conservation (alpha : Fp) (rawHashes : List Fp)
    (buckets : List (List BucketSlot))
    (hPerm : ListPerm rawHashes (indexActiveHashes buckets)) :
    grandProduct alpha rawHashes = indexProduct alpha buckets := by
  rw [va2_indexProduct_eq_activeGrandProduct]
  exact va2_grandProduct_perm alpha hPerm

/-! ### Concrete Refutations of BUG1a (Omission) & BUG1b (Duplication/Substitution) -/

/-- BUG1a refutation: silently omitting `h2 = 11` breaks the KoalaBear grand product mod `P`. -/
theorem bug1a_omission_refuted :
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 11] ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7] := by decide

/-- BUG1b refutation: duplicating `h0 = 3` in place of `h2 = 11` breaks the grand product mod `P`. -/
theorem bug1b_duplication_refuted :
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 11] ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7, Fp.ofNat 3] := by decide

/-- ATK-03 refutation: non-unit padding factor `2` breaks bucket commitment invariance. -/
theorem atk03_nonunit_padding_refuted :
    Fp.mul (grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7]) (Fp.ofNat 2) ≠
    grandProduct (Fp.ofNat 17) [Fp.ofNat 3, Fp.ofNat 7] := by decide

end VISTACert
