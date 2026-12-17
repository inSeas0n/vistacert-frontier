import VISTACert.RPFIndexSynthesis

/-!
# VISTACert.QueryRoutingTopK
Formal proofs for VA3 (bucket path verification, exact integer squared-L2 / inner-product
sorted top-k dominance) and refutation of BUG2 (silently dropped closer neighbor).
-/

namespace VISTACert

/-- Ascending sortedness predicate on exact integer distances. -/
def isSortedAsc : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ isSortedAsc (b :: rest)

/-- Executable boolean checker for ascending sortedness. -/
def isSortedAscBool : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSortedAscBool (b :: rest)

theorem isSortedAscBool_eq_true_iff (ds : List Int) :
    isSortedAscBool ds = true ↔ isSortedAsc ds := by
  induction ds with
  | nil => simp [isSortedAscBool, isSortedAsc]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isSortedAscBool, isSortedAsc]
    | cons b tail =>
      simp only [isSortedAscBool, isSortedAsc, Bool.and_eq_true, decide_eq_true_eq, ih]

/-- Last element of a non-empty list with a default fallback. -/
def lastInt : List Int → Int
  | [] => 0
  | [x] => x
  | _ :: x :: rest => lastInt (x :: rest)

/-- In a sorted ascending list, the head is `≤` every element in the list. -/
theorem sorted_head_le_mem {a : Int} {rest : List Int} (hs : isSortedAsc (a :: rest)) :
    ∀ x ∈ a :: rest, a ≤ x := by
  induction rest generalizing a with
  | nil =>
    intro x hx
    cases hx with
    | head => exact Int.le_refl a
    | tail _ h => cases h
  | cons b tail ih =>
    intro x hx
    have hab : a ≤ b := hs.1
    have hbt : isSortedAsc (b :: tail) := hs.2
    cases hx with
    | head => exact Int.le_refl a
    | tail _ hmem => exact Int.le_trans hab (ih hbt x hmem)

/-- In any non-empty sorted ascending list, every element is `≤` the last element. -/
theorem va3_sorted_le_last (ds : List Int) (hne : ds ≠ []) (hs : isSortedAsc ds) :
    ∀ d ∈ ds, d ≤ lastInt ds := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro d hd
      cases hd with
      | head => exact Int.le_refl a
      | tail _ h => cases h
    | cons b tail =>
      intro d hd
      have hne' : b :: tail ≠ [] := List.cons_ne_nil b tail
      have htail := ih hne' hs.2
      have hb_le_last : b ≤ lastInt (b :: tail) := htail b (List.mem_cons_self ..)
      cases hd with
      | head => exact Int.le_trans hs.1 hb_le_last
      | tail _ hmem => exact htail d hmem

/-- VA3 (Exact Top-k Dominance): if returned distances are sorted ascending with cutoff `d_last`
    and every unselected routed candidate has distance `≥ d_last`, then every returned neighbor
    dominates every unselected candidate in the routed buckets. -/
theorem va3_topk_dominance (returned unselected : List Int)
    (hne : returned ≠ [])
    (hSorted : isSortedAsc returned)
    (hCutoff : ∀ u ∈ unselected, lastInt returned ≤ u) :
    ∀ r ∈ returned, ∀ u ∈ unselected, r ≤ u := by
  intro r hr u hu
  exact Int.le_trans (va3_sorted_le_last returned hne hSorted r hr) (hCutoff u hu)

/-- Exact squared-L2 distance vector mapping for query `q`. -/
def sqL2Distances (q : List Int) (vecs : List (List Int)) : List Int :=
  vecs.map (fun v => sqL2Int q v)

/-- Negated inner-product scores `- (q · v)` so smaller means higher similarity. -/
def negIpDistances (q : List Int) (vecs : List (List Int)) : List Int :=
  vecs.map (fun v => -dotInt q v)

/-- VA3 (Squared-L2 Top-k Dominance on Routed Vectors): lifts distance dominance to raw quantized vectors. -/
theorem va3_sqL2_topk_dominance (q : List Int) (returnedVecs unselectedVecs : List (List Int))
    (hne : returnedVecs ≠ [])
    (hSorted : isSortedAsc (sqL2Distances q returnedVecs))
    (hCutoff : ∀ u ∈ unselectedVecs, lastInt (sqL2Distances q returnedVecs) ≤ sqL2Int q u) :
    ∀ r ∈ returnedVecs, ∀ u ∈ unselectedVecs, sqL2Int q r ≤ sqL2Int q u := by
  have hneDist : sqL2Distances q returnedVecs ≠ [] := by
    cases returnedVecs with
    | nil => exact absurd rfl hne
    | cons _ _ => exact List.cons_ne_nil _ _
  have hCutDist : ∀ d ∈ sqL2Distances q unselectedVecs, lastInt (sqL2Distances q returnedVecs) ≤ d := by
    intro d hd
    cases List.mem_map.mp hd with
    | intro u hu =>
      rw [← hu.2]
      exact hCutoff u hu.1
  have hDom := va3_topk_dominance (sqL2Distances q returnedVecs) (sqL2Distances q unselectedVecs)
    hneDist hSorted hCutDist
  intro r hr u hu
  exact hDom (sqL2Int q r) (List.mem_map_of_mem hr) (sqL2Int q u) (List.mem_map_of_mem hu)

/-- VA3 (Inner-Product Top-k Dominance): every returned vector has inner product `≥` every unselected vector. -/
theorem va3_ip_topk_dominance (q : List Int) (returnedVecs unselectedVecs : List (List Int))
    (hne : returnedVecs ≠ [])
    (hSorted : isSortedAsc (negIpDistances q returnedVecs))
    (hCutoff : ∀ u ∈ unselectedVecs, lastInt (negIpDistances q returnedVecs) ≤ -dotInt q u) :
    ∀ r ∈ returnedVecs, ∀ u ∈ unselectedVecs, dotInt q u ≤ dotInt q r := by
  have hneDist : negIpDistances q returnedVecs ≠ [] := by
    cases returnedVecs with
    | nil => exact absurd rfl hne
    | cons _ _ => exact List.cons_ne_nil _ _
  have hCutDist : ∀ d ∈ negIpDistances q unselectedVecs, lastInt (negIpDistances q returnedVecs) ≤ d := by
    intro d hd
    cases List.mem_map.mp hd with
    | intro u hu =>
      rw [← hu.2]
      exact hCutoff u hu.1
  have hDom := va3_topk_dominance (negIpDistances q returnedVecs) (negIpDistances q unselectedVecs)
    hneDist hSorted hCutDist
  intro r hr u hu
  have hneg : -dotInt q r ≤ -dotInt q u :=
    hDom (-dotInt q r) (List.mem_map_of_mem hr) (-dotInt q u) (List.mem_map_of_mem hu)
  have hpos := Int.neg_le_neg hneg
  rw [Int.neg_neg, Int.neg_neg] at hpos
  exact hpos

/-- Combined query routing + bucket membership check: query and all routed records satisfy the bucket path. -/
def checkBucketRoutingPath (path : List (Hyperplane × Bool)) (q : List Int)
    (routedVecs : List (List Int)) : Bool :=
  satisfiesPath path q && routedVecs.all (fun v => satisfiesPath path v)

/-- BUG2 refutation: true nearest neighbor `d_unselected = 4` violates cutoff `d_ret = 9`. -/
theorem bug2_dropped_closer_neighbor_refuted :
    ¬ (∀ u ∈ ([4, 12] : List Int), (9 : Int) ≤ u) := by
  intro h
  have h4 : (9 : Int) ≤ 4 := h 4 (List.mem_cons_self ..)
  exact absurd h4 (by decide)

/-- Unsorted top-k list `[9, 4]` fails `isSortedAsc`. -/
theorem unsorted_topk_refuted : ¬ isSortedAsc [9, 4] := by
  intro h
  exact absurd h.1 (by decide)

end VISTACert
