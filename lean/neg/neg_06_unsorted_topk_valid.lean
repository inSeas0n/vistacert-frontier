import VISTACert

-- Negative Control 06 (ATK-07): MUST fail kernel elaboration (rc = 1).
-- Claiming unsorted top-k distances [9, 4] satisfy ascending sortedness.
theorem neg_06_unsorted_topk_valid :
    VISTACert.isSortedAscBool [9, 4] = true := by
  decide
