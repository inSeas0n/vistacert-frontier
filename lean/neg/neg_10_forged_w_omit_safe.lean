import VISTACert

-- Negative Control 10 (BUG5): MUST fail kernel elaboration (rc = 1).
-- Claiming forged underestimated W_omit_fake = 1/20 bounds actual facet error 2.0.
theorem neg_10_forged_w_omit_safe :
    let wObs := VISTACert.RatQ.one
    let wOmitFake : VISTACert.RatQ := ⟨1, 20, by decide⟩
    let wTrueFake := VISTACert.RatQ.add wObs wOmitFake
    let fakeBound := VISTACert.RatQ.mul
      (VISTACert.RatQ.divPos wOmitFake wTrueFake (by decide))
      (VISTACert.RatQ.ofInt 4)
    let actualErr := VISTACert.RatQ.ofInt 2
    VISTACert.RatQ.le actualErr fakeBound := by
  decide
