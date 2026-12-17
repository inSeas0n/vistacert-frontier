import VISTACert

-- Negative Control 08 (ATK-11): MUST fail kernel elaboration (rc = 1).
-- Claiming VA5 error-budget checker accepts negative omitted weight W_omit = -1 < 0.
theorem neg_08_negative_weight_bound :
    VISTACert.checkFacetErrorBudget
      (VISTACert.RatQ.ofInt 5) (VISTACert.RatQ.ofInt 15)
      (VISTACert.RatQ.ofInt (-1)) (VISTACert.RatQ.ofInt (-3))
      (VISTACert.RatQ.ofInt 1) (VISTACert.RatQ.ofInt 5)
      ⟨1, 4, by decide⟩ = true := by
  decide
