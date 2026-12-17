import VISTACert

-- Negative Control 04 (ATK-05): MUST fail kernel elaboration (rc = 1).
-- Claiming a corrupted folded-PCA normal matches exact PCA dot product u · (P x).
theorem neg_04_pca_adjoint_mismatch :
    VISTACert.dotInt [2, -1, 2, 0] VISTACert.witnessX2 =
    VISTACert.dotInt VISTACert.witnessU (VISTACert.matVecMul VISTACert.witnessP VISTACert.witnessX2) := by
  decide
