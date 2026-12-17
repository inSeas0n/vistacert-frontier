import VISTACert

-- Negative Control 09 (BUG4): MUST fail kernel elaboration (rc = 1).
-- Claiming truncated facet error 2.0 satisfies budget eps = 1/4.
theorem neg_09_truncation_within_eps :
    VISTACert.checkFacetErrorBudget
      VISTACert.RatQ.one VISTACert.RatQ.one
      VISTACert.RatQ.one (VISTACert.RatQ.ofInt 5)
      VISTACert.RatQ.one (VISTACert.RatQ.ofInt 5)
      ⟨1, 4, by decide⟩ = true := by
  decide
