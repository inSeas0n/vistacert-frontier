import VISTACert

-- Negative Control 07 (BUG3): MUST fail kernel elaboration (rc = 1).
-- Claiming naive unrescaled anchor merge average (3) equals exact rescaled ratio (501/101).
theorem neg_07_unrescaled_merge_exact :
    VISTACert.RatQ.eqv (VISTACert.RatQ.ofInt 3) ⟨501, 101, by decide⟩ := by
  decide
