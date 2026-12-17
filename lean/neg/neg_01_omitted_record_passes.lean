import VISTACert

-- Negative Control 01 (BUG1a): MUST fail kernel elaboration (rc = 1).
-- Claiming omitting record h2 = 11 preserves the KoalaBear grand product mod P.
theorem neg_01_omitted_record_passes :
    VISTACert.grandProduct (VISTACert.Fp.ofNat 17)
      [VISTACert.Fp.ofNat 3, VISTACert.Fp.ofNat 7, VISTACert.Fp.ofNat 11] =
    VISTACert.grandProduct (VISTACert.Fp.ofNat 17)
      [VISTACert.Fp.ofNat 3, VISTACert.Fp.ofNat 7] := by
  decide
