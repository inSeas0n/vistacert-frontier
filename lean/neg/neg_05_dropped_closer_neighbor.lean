import VISTACert

-- Negative Control 05 (BUG2): MUST fail kernel elaboration (rc = 1).
-- Claiming returned distance d_ret = 9 dominates unselected closer neighbor d_unselected = 4.
theorem neg_05_dropped_closer_neighbor :
    VISTACert.checkTopKL2Dominance [0, 0] [[3, 0]] [[2, 0], [4, 0]] = true := by
  decide
