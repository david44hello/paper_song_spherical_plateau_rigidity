-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau

@[expose] public section

/-!
# Axiom Audit (`SphericalPlateau`)

Prints the axioms of all 17 main results in `SphericalPlateau.Paper`, the concrete non-vacuous
witness check in `SphericalPlateau.Witnesses`, and all key unconditional pure-Mathlib engines
across Parts I–IV.
-/

-- Concrete non-vacuous witnesses
#print axioms SphericalPlateau.Witnesses.witnesses_nontrivial

-- All 17 main theorems and corollaries
#print axioms SphericalPlateau.Paper.thm_unique
#print axioms SphericalPlateau.Paper.thm_extrinsic
#print axioms SphericalPlateau.Paper.thm_stab
#print axioms SphericalPlateau.Paper.thm_classification
#print axioms SphericalPlateau.Paper.thm_rigid
#print axioms SphericalPlateau.Paper.thm_limits
#print axioms SphericalPlateau.Paper.thm_energy
#print axioms SphericalPlateau.Paper.thm_entropy
#print axioms SphericalPlateau.Paper.cor_answer
#print axioms SphericalPlateau.Paper.thm_below
#print axioms SphericalPlateau.Paper.thm_stable
#print axioms SphericalPlateau.Paper.thm_bilip
#print axioms SphericalPlateau.Paper.thm_every
#print axioms SphericalPlateau.Paper.cor_ck_dist
#print axioms SphericalPlateau.Paper.cor_cm_dist
#print axioms SphericalPlateau.Paper.thm_products
#print axioms SphericalPlateau.Paper.thm_surfaces

-- Part I unconditional engines
#print axioms SphericalPlateau.PartICore.ck_measure_laplacian_formula
#print axioms SphericalPlateau.PartICore.ck_measure_laplacian_neg
#print axioms SphericalPlateau.PartICore.ck_measure_vanishes_on_interior
#print axioms SphericalPlateau.PartICore.ck_algebra_tangent_convex
#print axioms SphericalPlateau.PartICore.ck_algebra_trace_deriv_bound
#print axioms SphericalPlateau.PartICore.ck_algebra_log_deriv_pos
#print axioms SphericalPlateau.PartICore.ck_algebra_t_strictMono
#print axioms SphericalPlateau.PartICore.ck_algebra_boundary_bound
#print axioms SphericalPlateau.PartICore.ck_algebra_dim3_gap
#print axioms SphericalPlateau.PartICore.ck_algebra_dim4_tendsto_zero
#print axioms SphericalPlateau.PartICore.good_set_markov_le
#print axioms SphericalPlateau.PartICore.ck_extrinsic_centerless_rigidity
#print axioms SphericalPlateau.PartICore.ck_equal_scaling_identity
#print axioms SphericalPlateau.PartICore.ck_equal_jacobian_bound
#print axioms SphericalPlateau.PartICore.ck_equal_almost_ode_bound
#print axioms SphericalPlateau.PartICore.ck_cut_lipschitz_bound
#print axioms SphericalPlateau.PartICore.cauchy_schwarz_vanish
#print axioms SphericalPlateau.PartICore.good_set_4tau_triangle
#print axioms SphericalPlateau.PartICore.exists_good_pivot
#print axioms SphericalPlateau.PartICore.ck_unique_isometry_limit
#print axioms SphericalPlateau.PartICore.ck_extrinsic_linear_span_isometry

-- Part II unconditional engines
#print axioms SphericalPlateau.PartIICore.cm_square_pointwise_identity
#print axioms SphericalPlateau.PartIICore.cm_square_integral_identity
#print axioms SphericalPlateau.PartIICore.cm_energy_lower_bound
#print axioms SphericalPlateau.PartIICore.cm_dist_sup_diff_le
#print axioms SphericalPlateau.PartIICore.cm_dist_arccos_sup_tendsto
#print axioms SphericalPlateau.PartIICore.cm_rigid_conformal_trace_le
#print axioms SphericalPlateau.PartIICore.cm_rigid_area_lower_of_tau_limit
#print axioms SphericalPlateau.PartIICore.cm_limits_kuratowski_isometry
#print axioms SphericalPlateau.PartIICore.cm_limits_bcg_l2_triangle

-- Part III unconditional engines
#print axioms SphericalPlateau.PartIIICore.cn_class_closed_algebraic
#print axioms SphericalPlateau.PartIIICore.cn_comass_fourier_bound
#print axioms SphericalPlateau.PartIIICore.cn_comass_spectral_gap
#print axioms SphericalPlateau.PartIIICore.cn_comass_interval_variance_pos
#print axioms SphericalPlateau.PartIIICore.cn_comass_interval_variance_uniform
#print axioms SphericalPlateau.PartIIICore.cn_comass_J_contraction
#print axioms SphericalPlateau.PartIIICore.cn_leaves_x_lipschitz
#print axioms SphericalPlateau.PartIIICore.cn_leaves_poisson_mobius
#print axioms SphericalPlateau.PartIIICore.cn_calibrated_ae_eq
#print axioms SphericalPlateau.PartIIICore.cn_topology_multiplicity_one
#print axioms SphericalPlateau.PartIIICore.cn_classification_orthogonal_dist

-- Part IV unconditional engines (Words, Shortcuts-Breed-Words, Descent)
#print axioms SphericalPlateau.PartIVWords.cj_words_injective
#print axioms SphericalPlateau.PartIVWords.cj_words_not_summable
#print axioms SphericalPlateau.PartIVWords.cj_words
#print axioms SphericalPlateau.PartIVWords.cj_gap_step1_containment
#print axioms SphericalPlateau.PartIVWords.cj_gap_step2_busemann
#print axioms SphericalPlateau.PartIVWords.cj_gap_step3_overlap
#print axioms SphericalPlateau.PartIVWords.greedyExtract_pairwise
#print axioms SphericalPlateau.PartIVWords.greedyExtract_covers
#print axioms SphericalPlateau.PartIVWords.cj_gap_exists_strict_exponent
#print axioms SphericalPlateau.PartIVWords.cj_gap_b_of_a
#print axioms SphericalPlateau.PartIVWords.cj_gap_c_contradiction
#print axioms SphericalPlateau.PartIVWords.cj_gap_c_coset_tsum_le
#print axioms SphericalPlateau.PartIVWords.cj_descend_lift_lower
#print axioms SphericalPlateau.PartIVWords.cj_descend_quotient
#print axioms SphericalPlateau.PartIVWords.thm_below_uniform_of_dense

-- Part IV unconditional engines (Analysis, GP Metric, Angles, Products, Surfaces)
#print axioms SphericalPlateau.PartIVAnalysis.cj_pairs_borel_cantelli
#print axioms SphericalPlateau.PartIVAnalysis.cj_conclusion_tv_step
#print axioms SphericalPlateau.PartIVAnalysis.cj_jacobian_bound
#print axioms SphericalPlateau.PartIVAnalysis.cj_jacobian_singular_values
#print axioms SphericalPlateau.PartIVAnalysis.cor_answer_disjoint_union_metric
#print axioms SphericalPlateau.PartIVAnalysis.cj_angles_of_upper_and_supp
#print axioms SphericalPlateau.PartIVAnalysis.thm_products_cauchy_schwarz
#print axioms SphericalPlateau.PartIVAnalysis.thm_products_ball_crossing
#print axioms SphericalPlateau.PartIVAnalysis.thm_products_pair_counting
#print axioms SphericalPlateau.PartIVAnalysis.thm_products_shortcut_strict
#print axioms SphericalPlateau.PartIVAnalysis.thm_products_excision_area_tendsto
#print axioms SphericalPlateau.PartIVAnalysis.thm_surfaces_conformal_l2
#print axioms SphericalPlateau.PartIVAnalysis.thm_surfaces_collar_systole
#print axioms SphericalPlateau.PartIVAnalysis.cj_rem_h_surface_jacobian_le_eighth
