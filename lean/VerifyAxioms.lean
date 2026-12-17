import VISTACert

/-!
# VerifyAxioms
Mechanically prints the exact axiom set of every public theorem in the 5-module VISTACert tower.
Expected: zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`.
-/

-- Module 1: ExactFieldRatCore
#print axioms VISTACert.koalaBearP_pos
#print axioms VISTACert.koalaBearP_gt_one
#print axioms VISTACert.koalaBearP_formula
#print axioms VISTACert.Fp.ext
#print axioms VISTACert.Fp.ofNat_val
#print axioms VISTACert.Fp.add_comm
#print axioms VISTACert.Fp.add_assoc
#print axioms VISTACert.Fp.add_zero
#print axioms VISTACert.Fp.mul_comm
#print axioms VISTACert.Fp.mul_assoc
#print axioms VISTACert.Fp.mul_one
#print axioms VISTACert.Fp.one_mul
#print axioms VISTACert.Fp.mul_left_comm
#print axioms VISTACert.Fp.mul_slotFactor_inactive
#print axioms VISTACert.RatQ.eqv_refl
#print axioms VISTACert.RatQ.eqv_symm
#print axioms VISTACert.RatQ.eqv_trans
#print axioms VISTACert.RatQ.le_refl
#print axioms VISTACert.RatQ.le_trans
#print axioms VISTACert.RatQ.add_comm_eqv
#print axioms VISTACert.RatQ.add_sub_cancel_eqv
#print axioms VISTACert.RatQ.abs_le_of_bounds
#print axioms VISTACert.RatQ.mul_comm_eqv
#print axioms VISTACert.RatQ.mul_assoc_eqv
#print axioms VISTACert.RatQ.add_assoc_eqv
#print axioms VISTACert.RatQ.add_congr_eqv
#print axioms VISTACert.RatQ.mul_congr_eqv
#print axioms VISTACert.RatQ.mul_add_eqv
#print axioms VISTACert.RatQ.add_le_add
#print axioms VISTACert.RatQ.neg_le_neg
#print axioms VISTACert.RatQ.mul_le_mul_nonneg_left
#print axioms VISTACert.RatQ.divPos_le_divPos_of_le
#print axioms VISTACert.dotInt_comm
#print axioms VISTACert.dotInt_vecScale_left
#print axioms VISTACert.dotInt_vecAdd_left
#print axioms VISTACert.matTransposeVecMul_length
#print axioms VISTACert.sqL2Int_nonneg
#print axioms VISTACert.sqL2Int_self
#print axioms VISTACert.sqL2Int_comm

-- Module 2: RPFIndexSynthesis
#print axioms VISTACert.va1a_goesRight_iff
#print axioms VISTACert.va1a_goesLeft_iff
#print axioms VISTACert.va1a_hyperplane_exhaustive
#print axioms VISTACert.va1a_hyperplane_exclusive
#print axioms VISTACert.va1a_goesLeft_eq_not_goesRight
#print axioms VISTACert.va1b_folded_pca_adjoint
#print axioms VISTACert.va1b_folded_pca_split_equiv
#print axioms VISTACert.grandProduct_append
#print axioms VISTACert.va2_grandProduct_perm
#print axioms VISTACert.va2_bucketProduct_padding_invariant
#print axioms VISTACert.va2_indexProduct_eq_activeGrandProduct
#print axioms VISTACert.va2_multiset_conservation
#print axioms VISTACert.bug1a_omission_refuted
#print axioms VISTACert.bug1b_duplication_refuted
#print axioms VISTACert.atk03_nonunit_padding_refuted

-- Module 3: QueryRoutingTopK
#print axioms VISTACert.isSortedAscBool_eq_true_iff
#print axioms VISTACert.sorted_head_le_mem
#print axioms VISTACert.va3_sorted_le_last
#print axioms VISTACert.va3_topk_dominance
#print axioms VISTACert.va3_sqL2_topk_dominance
#print axioms VISTACert.va3_ip_topk_dominance
#print axioms VISTACert.bug2_dropped_closer_neighbor_refuted
#print axioms VISTACert.unsorted_topk_refuted

-- Module 4: OnlineSoftmaxFacetBound
#print axioms VISTACert.FacetStateQ.va4a_scale_invariance
#print axioms VISTACert.FacetStateQ.va4a_rescale_preserves_valid
#print axioms VISTACert.FacetStateQ.va4b_shift_exponents_nonpos
#print axioms VISTACert.FacetStateQ.va4b_merge_comm
#print axioms VISTACert.FacetStateQ.va4b_merge_assoc
#print axioms VISTACert.FacetStateQ.va4c_insert_delete_exact
#print axioms VISTACert.va5_omitted_mass_error_bound
#print axioms VISTACert.va5_repair_gate_sound
#print axioms VISTACert.va5_repair_gate_must_reject
#print axioms VISTACert.bug3_unrescaled_merge_refuted
#print axioms VISTACert.bug4_truncation_exceeds_eps_refuted
#print axioms VISTACert.bug5_forged_w_omit_refuted

-- Module 5: InhabitationAndRefinement
#print axioms VISTACert.witness_rpf_pca_inhabited
#print axioms VISTACert.witness_multiset_perm
#print axioms VISTACert.witness_multiset_conservation_inhabited
#print axioms VISTACert.witness_topk_dominance_inhabited
#print axioms VISTACert.witness_facet_merge_inhabited
#print axioms VISTACert.witness_facet_insert_delete_inhabited
#print axioms VISTACert.witness_facet_valid_and_certified
#print axioms VISTACert.checkHyperplaneSplit_sound
#print axioms VISTACert.checkFoldedPcaSplit_always_true
#print axioms VISTACert.checkMultisetConservation_sound
#print axioms VISTACert.checkTopKL2Dominance_sound
#print axioms VISTACert.checkFacetErrorBudget_sound
