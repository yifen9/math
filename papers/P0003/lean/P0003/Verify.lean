import P0003.Operator
import P0003.Hierarchy
import P0003.WidthThree
import P0003.Bezout
import P0003.Instance
import P0003.Deletion
import P0003.Collapse
import P0003.Stabilisation
import P0003.ThresholdThree

#print axioms P0003.thm_fixpoint
#print axioms P0003.prop_operator
#print axioms P0003.prop_monotone
#print axioms P0003.cor_exact
#print axioms P0003.operator_reaches
#print axioms P0003.cor_exact_operator
#print axioms P0003.operator_downwardClosed
#print axioms P0003.twoCycle_two_le
#print axioms P0003.tableHolds_congr
#print axioms P0003.native_unsat
#print axioms P0003.native_layer
#print axioms P0003.prop_balance
#print axioms P0003.prop_collapse
#print axioms P0003.lem_not_ext
#print axioms P0003.thm_main
#print axioms P0003.roundHierarchyWithCollapse_iff
#print axioms P0003.thm_main_const
#print axioms P0003.prop_ranges
#print axioms P0003.rounds_unbounded
#print axioms P0003.prop_width_three
#print axioms P0003.bezout_mulVec
#print axioms P0003.localHoms_cnfInstance
#print axioms P0003.zExtendable_iff
#print axioms P0003.conghaileOperator_eq
#print axioms P0003.conghaileFixpoint_eq
#print axioms P0003.conghaileOperator_iterate_eq
#print axioms P0003.exists_deletion_terminal
#print axioms P0003.deletion_greatestFixpoint
#print axioms P0003.rounds_sandwich
#print axioms P0003.rounds_sandwich_strict
#print axioms P0003.operator_eq_integerFilter
#print axioms P0003.integerExtendable_restrict
#print axioms P0003.maximalRounds_eq_rounds
#print axioms P0003.integerExtendable_zero_and_not_zExtendable
#print axioms P0003.length_edgeConstraints_eq
#print axioms P0003.pull_bijective
#print axioms P0003.moment_pullSystem
#print axioms P0003.not_normalized_of_moment
#print axioms P0003.not_integerExtendable_pinScope
#print axioms P0003.rejectsWithin_one_andFormula
#print axioms P0003.thm_main_const_of_four_le
#print axioms P0003.closure_maximalIntegerFilter
#print axioms P0003.exists_iterate_stable
#print axioms P0003.forces_layer_succ
#print axioms P0003.iterate_anti
#print axioms P0003.iterate_mono
#print axioms P0003.rounds_sub_iterate_rounds
#print axioms P0003.localHom_eq_partialSolutions
#print axioms P0003.consistencyClosure_eq_b0046
#print axioms P0003.integerFilter_eq_b0046
#print axioms P0003.cohomologicallyConsistent_iff_b0046
#print axioms P0003.vanishes_iff_b0046
#print axioms P0003.rounds_eq_b0046
#print axioms P0003.operator_eq_b0046
#print axioms P0003.restrict_eq_b0046
#print axioms P0003.marginal_eq_b0046
#print axioms P0003.compatible_iff_b0046
#print axioms P0003.supported_iff_b0046
#print axioms P0003.integerExtendable_iff_b0046
#print axioms P0003.stable_of_filter_step
#print axioms P0003.thm_stabilise
#print axioms P0003.exists_rejectsWithin_iff
#print axioms P0003.rejectsInExactly_le
#print axioms P0003.greatestFixpoint_eq_iterate
#print axioms P0003.conghaileOperator_iterate_stable
#print axioms P0003.maximalRounds_stable
#print axioms P0003.sum_choose_le
#print axioms P0003.cor_stabilise
#print axioms P0003.cor_bounds_instances
#print axioms P0003.localHom_eq_b0053
#print axioms P0003.consistencyClosure_eq_b0053
#print axioms P0003.integerFilter_eq_b0053
#print axioms P0003.integerExtendable_iff_b0053
#print axioms P0003.vanishes_iff_b0053
#print axioms P0003.rounds_eq_b0053
#print axioms P0003.operator_eq_b0053
#print axioms P0003.unsatisfiable_iff_b0053
#print axioms P0003.widthAtMost_iff_b0053
#print axioms P0003.occurrencesAtMost_iff_b0053
#print axioms P0003.extend_eq_b0053
#print axioms P0003.boundedDefinitions_iff_b0053
#print axioms P0003.pullback_eq_b0053
#print axioms P0003.forces_iff_b0053
#print axioms P0003.compatible_iff_b0053
#print axioms P0003.supported_iff_b0053
#print axioms P0003.normalized_iff_b0053
#print axioms P0003.moment_eq_b0053
#print axioms P0003.robust_toCycleUnion_iff
#print axioms P0003.exists_robust_cycleUnion
#print axioms P0003.roundHierarchyWidthThree_iff
#print axioms P0003.thm_hierarchy
#print axioms P0003.cor_hierarchy_conghaile
#print axioms P0003.cor_linear_three
#print axioms P0003.localHom_downwardClosed
#print axioms P0003.iterate_downwardClosed
#print axioms P0003.prop_monotone_operator
#print axioms P0003.ranges_of_hierarchy
