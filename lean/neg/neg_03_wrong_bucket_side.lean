import VISTACert

-- Negative Control 03 (ATK-04): MUST fail kernel elaboration (rc = 1).
-- Claiming vector witnessX1 (dot = 0 < tau = 2) routes to the right child.
theorem neg_03_wrong_bucket_side :
    VISTACert.goesRight ⟨[2, -1, 2, 1], 2⟩ [0, 2, 1, 0] = true := by
  decide
