import VISTACert

-- Negative Control 02 (BUG1b): MUST fail kernel elaboration (rc = 1).
-- Claiming duplicating h0 = 3 in place of h2 = 11 preserves the KoalaBear grand product.
theorem neg_02_duplicated_record_passes :
    VISTACert.grandProduct (VISTACert.Fp.ofNat 17)
      [VISTACert.Fp.ofNat 3, VISTACert.Fp.ofNat 7, VISTACert.Fp.ofNat 11] =
    VISTACert.grandProduct (VISTACert.Fp.ofNat 17)
      [VISTACert.Fp.ofNat 3, VISTACert.Fp.ofNat 7, VISTACert.Fp.ofNat 3] := by
  decide
