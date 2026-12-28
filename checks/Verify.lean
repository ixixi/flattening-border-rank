module
import Lean
import all FlatteningBorderRank
import all FlatteningBorderRank.Algebra.GapNodes
import all FlatteningBorderRank.Basic
import all FlatteningBorderRank.Evaluation
import all FlatteningBorderRank.Algebra.GapCertificate
import all FlatteningBorderRank.Algebra.GapSmall
import all FlatteningBorderRank.Assembly
import all FlatteningBorderRank.Pivot
import all FlatteningBorderRank.Representation
import all FlatteningBorderRank.Support
import all FlatteningBorderRank.Targets
import all FlatteningBorderRank.Algebra.Components
import all FlatteningBorderRank.Algebra.GapChebyshev
import all FlatteningBorderRank.Algebra.RealExample
import all FlatteningBorderRank.Exceptions
import all FlatteningBorderRank.Lower
import all FlatteningBorderRank.Panel
import all FlatteningBorderRank.WExample
import all FlatteningBorderRank.Algebra.GapOdd
import all FlatteningBorderRank.Algebra.RealInterpolation
import all FlatteningBorderRank.Algebra.RealNonattainment
import all FlatteningBorderRank.Alternating
import all FlatteningBorderRank.Interpolation.Grid
import all FlatteningBorderRank.Upstream
import all FlatteningBorderRank.Algebra.RealLines
import all FlatteningBorderRank.Algebra.RealTail
import all FlatteningBorderRank.Examples
import all FlatteningBorderRank.Interpolation.Count
import all FlatteningBorderRank.Interpolation.Extraction
import all FlatteningBorderRank.Algebra.Expansion
import all FlatteningBorderRank.Algebra.RealLimits
import all FlatteningBorderRank.Algebra.RealRotation
import all FlatteningBorderRank.Interpolation.Combine
import all FlatteningBorderRank.Interpolation.Lifting
import all FlatteningBorderRank.Algebra.RealSupport
import all FlatteningBorderRank.Algebra.RealTruncation
import all FlatteningBorderRank.Interpolation.Formulas
import all FlatteningBorderRank.Algebra.Conjugation
import all FlatteningBorderRank.Algebra.RealMinimizers
import all FlatteningBorderRank.Algebra.RealOptimal
import all FlatteningBorderRank.Algebra.RealRelative
import all FlatteningBorderRank.Algebra.RealTorus
import all FlatteningBorderRank.Interpolation.Ordinary
import all FlatteningBorderRank.Algebra.GapBasic
import all FlatteningBorderRank.Algebra.RealConcentration
import all FlatteningBorderRank.Algebra.RealHalf
import all FlatteningBorderRank.Interpolation.Bounds
import all FlatteningBorderRank.Algebra.GapSample
import all FlatteningBorderRank.Algebra.GapWeights
import all FlatteningBorderRank.Algebra.RealCases
import all FlatteningBorderRank.Main
import all FlatteningBorderRank.Algebra.BinaryForm
import all FlatteningBorderRank.Algebra.GapCenter
import all FlatteningBorderRank.Algebra.GapUpper
import all FlatteningBorderRank.Binary
import all FlatteningBorderRank.Algebra.Bombieri
import all FlatteningBorderRank.Algebra.GapMatch
import all FlatteningBorderRank.Approximation
import all FlatteningBorderRank.Comparison
import all FlatteningBorderRank.Algebra.GapEstimate
import all FlatteningBorderRank.Algebra.GapProfile
import all FlatteningBorderRank.Algebra.GapLimit
import all FlatteningBorderRank.Algebra.GapBudget
import all FlatteningBorderRank.Algebra.GapRatios
import all FlatteningBorderRank.Algebra.GapValues
import all SimApprox.Basic
import all SimApprox.Hilbert
import all SimApprox.Obstruction
import all SimApprox.Distance
import all SimApprox.Cut.AxisMap
import all SimApprox.Cut.Projection
import all SimApprox.Cut.Local
import all SimApprox.Core.Minors
import all SimApprox.Cut.Contraction
import all SimApprox.Core.Real
import all SimApprox.Endpoints
import all SimApprox.Main

open FlatteningBorderRank

-- The imports above expose proof bodies as well as statement types.
local macro "audit " n:ident : command =>
  `(#check $n
    #print $n
    #print axioms $n)

example : H 2 = 16 := by decide
example : H 3 = 4374 := by decide
example : J 2 = 8 := by decide
example : J 3 = 1458 := by decide
example : K 2 = 4 := by decide
example : K 3 = 486 := by decide
example : K 4 = 81920 := by decide
example : binaryK 2 = 4 := by decide
example : binaryK 3 = 48 := by decide
example : binaryK 4 = 640 := by decide

-- Coordinates, cuts, the Schmidt criterion and the two Bell pairs.
audit SimApprox.FullIdx
audit SimApprox.Coord
audit SimApprox.Arr
audit SimApprox.flat
audit SimApprox.sqF
audit SimApprox.AllCuts
audit SimApprox.Cutwise
audit SimApprox.FieldClaim
audit SimApprox.schmidt_rank_min
audit SimApprox.tensor_schmidt_iff
audit SimApprox.bellPairs
audit SimApprox.bellPairs_prefix_ranks
audit SimApprox.bellPairs_cross

-- Closure, local projections, compression and the two-sided pivot.
audit SimApprox.rankSet_closed
audit SimApprox.jointError_attained
audit SimApprox.jointError_sq_le
audit SimApprox.mapAxes
audit SimApprox.flat_mapAxes
audit SimApprox.rank_flat_mapAxes
audit SimApprox.AllCuts.mapAxes
audit SimApprox.exists_column_projection
audit SimApprox.local_axis_map
audit SimApprox.project_axes_contractive
audit SimApprox.project_axes
audit SimApprox.exists_nonsingular_minor
audit SimApprox.rank_le_iff_minors
audit SimApprox.exists_axis_weights
audit SimApprox.exists_pivot_rows
audit SimApprox.exists_separating_axes
audit SimApprox.productContract
audit SimApprox.exists_weighted_contraction

-- Input to the approximation corollary.
audit SimApprox.main_real_complex
audit SimApprox.sqF_nonneg
audit SimApprox.sqF_eq_zero
audit SimApprox.rank_field_map

-- FlatteningBorderRank.Algebra.GapNodes
audit RealExample.nodeDen
audit RealExample.nodeDen_perm
audit RealExample.node_injective
audit RealExample.nodeDen_ne_zero
audit RealExample.nodeSet
audit RealExample.nodeSet_strict
audit RealExample.nodeSet_closed
audit RealExample.nodeSet_nonempty
audit RealExample.nodeSet_min
audit RealExample.optNodes
audit RealExample.V
audit RealExample.optNodes_mem
audit RealExample.optNodes_center
audit RealExample.optNodes_den
audit RealExample.optNodes_sq
audit RealExample.V_pos
audit RealExample.nodeSet_sort
audit RealExample.V_le
audit RealExample.nodeBasis_exact
audit RealExample.nodeBasis_top
audit RealExample.nodeMoment_lt
audit RealExample.nodeDiff
audit RealExample.nodeDiff_top
audit RealExample.nodeDiff_insert
audit RealExample.nodeDiff_next
audit RealExample.nodeMoment_k
audit RealExample.nodeMoment_succ
audit RealExample.node_log
audit RealExample.nodeSet_convex
audit RealExample.optNodes_unique
audit RealExample.optNodes_perm
audit RealExample.optNodes_symm

-- FlatteningBorderRank.Basic
audit RankLE
audit BorderRankLE
audit RankLE.border
audit H
audit J
audit J_one
audit H_one

-- FlatteningBorderRank.Evaluation
audit Probe
audit mix
audit pt
audit evalAt
audit evalAt_pt
audit coeff
audit evalAt_mix
audit evalAt_expand
audit sample
audit rank_sample
audit evalAt_pivot
audit sample_pivot

-- FlatteningBorderRank.Algebra.GapCertificate
audit RealExample.nodeDen_deriv
audit RealExample.nodeDen_scale
audit RealExample.nodeSlope
audit RealExample.node_log_support
audit RealExample.nodeSlope_sum
audit RealExample.nodeSlope_optimal
audit RealExample.nodeSlope_scale
audit RealExample.nodal_erase_pair
audit RealExample.nodal_erase_deriv
audit RealExample.nodal_erase_deriv_self
audit RealExample.nodeSlope_poly

-- FlatteningBorderRank.Algebra.GapSmall
audit RealExample.nodeDen_full
audit RealExample.nodes_two_mem
audit RealExample.V_two
audit RealExample.optNodes_two
audit RealExample.nodes_three_mem
audit RealExample.V_three
audit RealExample.optNodes_three
audit RealExample.nodes_four_mem
audit RealExample.V_four
audit RealExample.optNodes_four

-- FlatteningBorderRank.Assembly
audit rank_of_separated
audit rank_of_weighted
audit rank_contract_head

-- FlatteningBorderRank.Pivot
audit contract_except_few
audit slice
audit minor
audit minor_swap
audit exists_minor
audit contract_slice
audit shrink_pivot
audit Pivot
audit exists_pivot

-- FlatteningBorderRank.Representation
audit commute_affine
audit Presentation

-- FlatteningBorderRank.Support
audit H_mono
audit RankLE.mono
audit BorderRankLE.mono
audit RankLE.mapAxes
audit BorderRankLE.mapAxes
audit factor_matrix
audit compress
audit rank_one_of_allCuts
audit allCuts_complexify

-- FlatteningBorderRank.Targets
audit ComplexBorderTarget
audit ComplexifiedRealTarget
audit OrdinaryTarget

-- FlatteningBorderRank.Algebra.Components
audit sumProjections
audit imageDrops
audit mixed_vanish
audit commutingEval
audit SpectralData
audit spectralData

-- FlatteningBorderRank.Algebra.GapChebyshev
audit RealExample.chebX
audit RealExample.chebScale
audit RealExample.chebNodes
audit RealExample.chebScale_pos
audit RealExample.chebScale_pow
audit RealExample.chebX_anti
audit RealExample.chebX_rev
audit RealExample.chebX_sum
audit RealExample.chebX_sq
audit RealExample.chebX_T
audit RealExample.chebX_endpoint
audit RealExample.chebX_inner
audit RealExample.chebX_U
audit RealExample.chebH
audit RealExample.chebH_eval
audit RealExample.chebH_nodal
audit RealExample.chebH_deriv
audit RealExample.chebH_deriv_endpoint
audit RealExample.chebH_deriv_inner
audit RealExample.chebNodes_den
audit RealExample.chebNodes_abs_den
audit RealExample.chebNodes_mem

-- FlatteningBorderRank.Algebra.RealExample
audit RealExample.format
audit RealExample.v
audit RealExample.T
audit RealExample.complex_rank
audit RealExample.allCuts
audit RealExample.contract
audit RealExample.scalar
audit RealExample.contract_T
audit RealExample.sqF_head
audit RealExample.contract_bound
audit RealExample.annihilator
audit RealExample.annihilating_contract
audit RealExample.contract_sub
audit RealExample.separation
audit RealExample.not_border

-- FlatteningBorderRank.Exceptions
audit isolate_commutator
audit independent_pairs
audit separate_axes
audit commute_span
audit affine_generators

-- FlatteningBorderRank.Lower
audit Cube.relation
audit Cube.format
audit Cube.Param
audit Cube.chart
audit Cube.Factors
audit Cube.full
audit Cube.normalize
audit Cube.substitute
audit Cube.relation_full
audit Cube.relation_rank
audit Cube.eval_continuous
audit Cube.continuous_obstruction
audit Cube.relation_border
audit Cube.allCuts
audit Cube.lower
audit Cube.lower_complex
audit Cube.universal_bound
audit Cube.exceeds
audit Cube.three
audit Cube.four

-- FlatteningBorderRank.Panel
audit Pivot.G
audit Pivot.base
audit Pivot.P_nonempty
audit Pivot.panel
audit Pivot.rows
audit Pivot.cols
audit Pivot.panel_sample
audit Pivot.panel_pivot
audit Pivot.F
audit Pivot.F_base
audit Pivot.panel_congr
audit Pivot.F_congr
audit Pivot.F_split
audit Pivot.F_union
audit Pivot.readout
audit Pivot.readout_eval
audit Pivot.F_space

-- FlatteningBorderRank.WExample
audit RankLE.allCuts
audit BorderRankLE.allCuts
audit WExample.format
audit WExample.weight
audit WExample.shifted
audit WExample.W
audit WExample.shifted_cons
audit WExample.lower
audit WExample.upper
audit WExample.ordinary
audit WExample.path
audit WExample.path_rank
audit WExample.path_zero
audit WExample.border
audit WExample.allCuts
audit WExample.not_border_one

-- FlatteningBorderRank.Algebra.GapOdd
audit RealExample.chebMu
audit RealExample.chebMu_endpoint
audit RealExample.chebMu_nonneg
audit RealExample.chebB
audit RealExample.chebB_degree
audit RealExample.chebB_eq
audit RealExample.chebB_eval
audit RealExample.chebB_deriv
audit RealExample.chebX_slope
audit RealExample.chebNodes_sq
audit RealExample.optNodes_odd
audit RealExample.V_odd
audit RealExample.optNodes_weight_odd

-- FlatteningBorderRank.Algebra.RealInterpolation
audit RealExample.node
audit RealExample.node_inj
audit RealExample.basisPoly
audit RealExample.basisPoly_degree
audit RealExample.interpolate_power
audit RealExample.zeros
audit RealExample.zeros_le
audit RealExample.zeros_eq
audit RealExample.product_pow
audit RealExample.product_v
audit RealExample.re_sum
audit RealExample.re_times_real
audit RealExample.real_rank
audit RealExample.sampleWeight
audit RealExample.moment
audit RealExample.target
audit RealExample.moment_exact
audit RealExample.polynomial_decay
audit RealExample.moment_limit
audit RealExample.target_last
audit RealExample.tail
audit RealExample.defect
audit RealExample.recovery
audit RealExample.recovery_rank
audit RealExample.T_entry
audit RealExample.recovery_limit
audit RealExample.defect_error
audit RealExample.recovery_error_limit
audit RealExample.separation_sharp
audit RealExample.best_border_approximation
audit RealExample.border_separation

-- FlatteningBorderRank.Algebra.RealNonattainment
audit RealExample.sqF_T
audit RealExample.perp
audit RealExample.contraction_identity
audit RealExample.factor_annihilates_error
audit RealExample.column
audit RealExample.column_annihilates
audit RealExample.strict_separation

-- FlatteningBorderRank.Alternating
audit Cube.Slot
audit Cube.skew
audit Cube.skew_rank
audit Cube.koszul
audit Cube.rank_add
audit Cube.koszul_rank
audit Cube.koszul_continuous
audit Cube.koszul_det
audit Cube.alternating
audit Cube.alternating_orientation
audit Cube.koszul_entries
audit Cube.alternating_action
audit Cube.alternating_det
audit Cube.alternating_lower

-- FlatteningBorderRank.Interpolation.Grid
audit count
audit Low
audit pad
audit pad_injective
audit lowFinite
audit lowFintype
audit card_low
audit values
audit expandDual
audit values_span
audit Grid
audit grid_exists

-- FlatteningBorderRank.Upstream
audit Pivot.site
audit Pivot.site_apply
audit Pivot.site_commute
audit Pivot.F_product
audit Pivot.readout_congr
audit Pivot.separate_readout
audit Pivot.presentation
audit exists_presentation

-- FlatteningBorderRank.Algebra.RealLines
audit RealExample.dir
audit RealExample.dir_scalar
audit RealExample.dir_perp_norm
audit RealExample.unit_direction
audit RealExample.excess
audit RealExample.excess_smul
audit RealExample.excess_pair
audit RealExample.unique_line
audit RealExample.reorder
audit RealExample.reorder_sub
audit RealExample.reorder_sqF
audit RealExample.reorder_T
audit RealExample.reorder_decomp
audit RealExample.reorder_rank
audit RealExample.reorder_border

-- FlatteningBorderRank.Algebra.RealTail
audit RealExample.binTail
audit RealExample.binTail_zero
audit RealExample.binTail_vanish
audit RealExample.binTail_diff
audit RealExample.binTail_strict
audit RealExample.binTail_step
audit RealExample.rank_contract
audit RealExample.rank_kill
audit RealExample.perp_normSq
audit RealExample.error_split
audit RealExample.lower
audit RealExample.border_lower
audit RealExample.border_exact
audit RealExample.strict_lower

-- FlatteningBorderRank.Examples
audit WExample.border_iff
audit RealExample.border_iff
audit RealExample.rank_iff
audit RealExample.error_glb
audit RealExample.error_minimum
audit RealExample.error_attained_iff

-- FlatteningBorderRank.Interpolation.Count
audit count_double
audit count_growth
audit count_superadd
audit budget
audit budget_zero
audit budget_pos
audit budget_add
audit budget_sum
audit pair_cost
audit K
audit binaryK
audit K_one
audit binaryK_one
audit K_mono
audit binaryK_mono
audit mul_K
audit K_le_J
audit binaryK_le_K

-- FlatteningBorderRank.Interpolation.Extraction
audit Multi
audit Jet
audit Jet.expand
audit line
audit line_monomial
audit Grid.extract
audit scaled_monomial
audit Grid.coefficient_limit
audit Jet.weight
audit Jet.limit

-- FlatteningBorderRank.Algebra.Expansion
audit Square
audit Ops
audit extendFunctional
audit extendFunctional_apply
audit action
audit action_smul
audit Presentation.generators
audit Presentation.spectral
audit Presentation.affine
audit Presentation.product
audit Presentation.affine_eval
audit Presentation.product_eval
audit Presentation.functional
audit Presentation.functional_action
audit Presentation.jet
audit Presentation.expansion

-- FlatteningBorderRank.Algebra.RealLimits
audit RealExample.circle_coe_cont
audit RealExample.dir_cont
audit RealExample.perp_dir_cont
audit RealExample.Nearest
audit RealExample.Nearest.reorder
audit RealExample.border_of_limit
audit RealExample.border_contract
audit RealExample.Nearest.line
audit RealExample.Nearest.unique
audit RealExample.exact_sequence
audit RealExample.limiting_decomposition
audit RealExample.limit_kills
audit RealExample.weightedSum
audit RealExample.bounded_weight_gap
audit RealExample.weights_escape

-- FlatteningBorderRank.Algebra.RealRotation
audit RealExample.frame
audit RealExample.weight
audit RealExample.rot
audit RealExample.trunc
audit RealExample.rot_sub
audit RealExample.frame_conj
audit RealExample.frame_orth
audit RealExample.rot_inv
audit RealExample.rot_conj_inv
audit RealExample.rot_inj
audit RealExample.rot_trunc
audit RealExample.rot_sqF
audit RealExample.frame_v
audit RealExample.rot_T

-- FlatteningBorderRank.Interpolation.Combine
audit RankLE.add
audit rank_orbits

-- FlatteningBorderRank.Interpolation.Lifting
audit translate_quadratic
audit realLift
audit LiftRule
audit complexRule
audit realRule_exists
audit LiftRule.product_congr
audit shiftedBasis
audit interpolate_jet
audit LiftRule.extract
audit Jet.factor
audit Jet.ordinary

-- FlatteningBorderRank.Algebra.RealSupport
audit RealExample.frame_cont
audit RealExample.rot_sign
audit RealExample.trunc_sign
audit RealExample.slot_assignment
audit RealExample.killed_coordinate
audit RealExample.limit_support
audit RealExample.Nearest.support

-- FlatteningBorderRank.Algebra.RealTruncation
audit RealExample.pascal_sum
audit RealExample.weight_cons
audit RealExample.sum_weight
audit RealExample.normSq_phase
audit RealExample.phase_pair
audit RealExample.trunc_error
audit RealExample.realNode
audit RealExample.lagCoeff
audit RealExample.lagCoeff_exact
audit RealExample.lagWeight
audit RealExample.lag_limit
audit RealExample.curve
audit RealExample.rot_curve
audit RealExample.truncSample
audit RealExample.truncSample_rank
audit RealExample.truncSample_limit
audit RealExample.border_trunc
audit RealExample.symmetric_trunc

-- FlatteningBorderRank.Interpolation.Formulas
audit SpectralData.total_eq
audit SpectralData.size_le
audit SpectralData.card_le
audit Presentation.constantTerm
audit Presentation.linearTerm
audit Presentation.line_product
audit Presentation.approx
audit Presentation.approx_tendsto
audit Presentation.approx_error

-- FlatteningBorderRank.Algebra.Conjugation
audit conj_smul_poly
audit Jet.pair
audit Presentation.conj_product
audit Presentation.action_conj
audit Presentation.conj_eigenspace
audit Presentation.joint
audit Presentation.conj_dimension_le
audit Presentation.conj_dimension
audit Presentation.conjugation

-- FlatteningBorderRank.Algebra.RealMinimizers
audit RealExample.trunc_split
audit RealExample.admissible
audit RealExample.nearest_iff
audit RealExample.reorder_rot
audit RealExample.reorder_trunc
audit RealExample.rot_contract
audit RealExample.contract_trunc
audit RealExample.trunc_kills
audit RealExample.trunc_eq_iff
audit RealExample.Symmetric
audit RealExample.symmetric_iff

-- FlatteningBorderRank.Algebra.RealOptimal
audit RealExample.complex_border_iff
audit RealExample.complex_rank_iff
audit RealExample.exists_phase
audit RealExample.best_closure
audit RealExample.optimal_minimum
audit RealExample.sharp
audit RealExample.optimal_glb
audit RealExample.optimal_attained_iff

-- FlatteningBorderRank.Algebra.RealRelative
audit RealExample.relTail
audit RealExample.relSqErr
audit RealExample.weight_mass
audit RealExample.weight_tail
audit RealExample.relative_identity
audit RealExample.relative_pos
audit RealExample.relative_nonneg
audit RealExample.relative_lower
audit RealExample.relative_sharp
audit RealExample.relative_glb
audit RealExample.relative_minimum
audit RealExample.relative_root
audit RealExample.relative_root_glb
audit RealExample.Feasible
audit RealExample.leastTerms
audit RealExample.feasible_sqrt
audit RealExample.leastTerms_spec
audit RealExample.leastTerms_le_iff
audit RealExample.feasible_iff
audit RealExample.leastTerms_next

-- FlatteningBorderRank.Algebra.RealTorus
audit RealExample.circle_pow_surjective
audit RealExample.phase_iff
audit RealExample.admissible_iff
audit RealExample.lineRoot
audit RealExample.lineRoot_sq
audit RealExample.lineTrunc
audit RealExample.lineTrunc_sq
audit RealExample.trunc_continuous
audit RealExample.lineTrunc_continuous
audit RealExample.lineTrunc_nearest
audit RealExample.lineTrunc_injective
audit RealExample.completeLines
audit RealExample.completeLines_prod
audit RealExample.completeLines_unique
audit RealExample.completeLines_continuous
audit RealExample.minimizerTorus
audit RealExample.circle_power_card
audit RealExample.symmetric_nearest_card
audit RealExample.torus
audit RealExample.trunc_angle_eq
audit RealExample.Nearest.signed_powers

-- FlatteningBorderRank.Interpolation.Ordinary
audit Presentation.evaluate
audit Presentation.evaluation_sum
audit Presentation.ordinary_rank
audit Presentation.complement_size
audit Presentation.ordinaryComplex
audit Presentation.real_node
audit Presentation.real_pair
audit Presentation.ordinaryReal

-- FlatteningBorderRank.Algebra.GapBasic
audit RealExample.gapError
audit RealExample.gap
audit RealExample.symGap
audit RealExample.gapScale
audit RealExample.gapScale_pos
audit RealExample.gapScale_pow
audit RealExample.gapScale_tendsto
audit RealExample.gapScale_sq
audit RealExample.gapError_relative
audit RealExample.gap_min_aux
audit RealExample.gap_min
audit RealExample.symGap_min
audit RealExample.gap_attained
audit RealExample.gap_le_symGap
audit RealExample.gap_pos
audit RealExample.gapWord
audit RealExample.gapCoord
audit RealExample.gapPhase
audit RealExample.gapPhase_pair
audit RealExample.gapPhase_two
audit RealExample.gapPhase_abs_le
audit RealExample.gapWord_weight
audit RealExample.gapWordEquiv
audit RealExample.gap_sum_choose
audit RealExample.gapCoord_square
audit RealExample.gapError_expansion

-- FlatteningBorderRank.Algebra.RealConcentration
audit RealExample.mass_sum
audit RealExample.variance_sum
audit RealExample.tail_mass_sum
audit RealExample.chebyshev_upper
audit RealExample.chebyshev_lower
audit RealExample.leastTerms_bounds
audit RealExample.leastTerms_asymptotic

-- FlatteningBorderRank.Algebra.RealHalf
audit RealExample.binTail_reflect
audit RealExample.binTail_decreasing
audit RealExample.half_iff
audit RealExample.half_lower

-- FlatteningBorderRank.Interpolation.Bounds
audit Presentation.cost
audit Presentation.binaryCost
audit Presentation.approx_rank
audit Presentation.border
audit Presentation.ordinaryCost

-- FlatteningBorderRank.Algebra.GapSample
audit RealExample.scaledWeight
audit RealExample.sampleRest
audit RealExample.scaledWeight_split
audit RealExample.samplePower
audit RealExample.sampleValue
audit RealExample.sampleCoord
audit RealExample.sampleValue_low
audit RealExample.sample_direction
audit RealExample.samplePower_cap
audit RealExample.sampleStep
audit RealExample.sampleStep_pos
audit RealExample.sampleStep_tendsto
audit RealExample.scaledWeight_square
audit RealExample.scaledWeight_cap
audit RealExample.sampleValue_high

-- FlatteningBorderRank.Algebra.GapWeights
audit RealExample.along
audit RealExample.across
audit RealExample.dir_unit
audit RealExample.along_across_sq
audit RealExample.across_self
audit RealExample.weighted_rank_bound
audit RealExample.weighted_kill
audit RealExample.weighted_reorder
audit RealExample.first_across_sq
audit RealExample.across_sq_le
audit RealExample.first_isolate
audit RealExample.isolate_bound
audit RealExample.weight_isolated
audit RealExample.gapError_upper
audit RealExample.weighted_gapError_pos
audit RealExample.individual_weight_lower
audit RealExample.all_weights_escape

-- FlatteningBorderRank.Algebra.RealCases
audit RealExample.layer
audit RealExample.layer_sqF
audit RealExample.rot_one
audit RealExample.weight_le
audit RealExample.four_state
audit RealExample.four_best
audit RealExample.realSecant
audit RealExample.realSecant_formula
audit RealExample.realSecant_limit
audit RealExample.realSecant_rank
audit RealExample.Rounded
audit RealExample.tail100_certificate
audit RealExample.rounded_table
audit RealExample.hundred_terms

-- FlatteningBorderRank.Main
audit J_mono
audit J_pos
audit two_mul_J_le_H
audit J_le_H
audit rank_one_or_presentation
audit K_pos
audit K_le_H
audit border_complex
audit border_complexified
audit ordinary_complex
audit ordinary_real
audit complex_H
audit real_H
audit complexBorderTarget_proved
audit complexifiedRealTarget_proved
audit ordinaryTarget_complex
audit ordinaryTarget_real

-- FlatteningBorderRank.Algebra.BinaryForm
audit RealExample.binaryEval
audit RealExample.binaryCoeff
audit RealExample.bombieriDist
audit RealExample.Symmetric.rotate
audit RealExample.Symmetric.sub
audit RealExample.Symmetric.eq_of_weight
audit RealExample.Symmetric.coeff
audit RealExample.binaryCoeff_unique
audit RealExample.bombieriDist_eq
audit RealExample.binaryEval_expand
audit RealExample.binaryEval_T
audit RealExample.framePoint
audit RealExample.binaryEval_frame
audit RealExample.framePoint_all
audit RealExample.framePoint_root

-- FlatteningBorderRank.Algebra.GapCenter
audit RealExample.row_frame
audit RealExample.row_frame_bound
audit RealExample.mixedMoment
audit RealExample.gapCoord_weighted
audit RealExample.GapChart
audit RealExample.chart_of_frame
audit RealExample.chart_exists

-- FlatteningBorderRank.Algebra.GapUpper
audit RealExample.sampleValue_quadratic
audit RealExample.sampleValue_excess
audit RealExample.sample_phase
audit RealExample.sample_phase_values
audit RealExample.samplePower_limit
audit RealExample.symGap_upper_nodes
audit RealExample.symGap_upper

-- FlatteningBorderRank.Binary
audit Pivot.site_sum
audit Pivot.commute_identity
audit Pivot.site_binary_commute
audit Pivot.binary_presentation
audit binary_reduction
audit binaryK_pos
audit binaryK_exponential
audit binary_complex
audit binary_real
audit bound_values

-- FlatteningBorderRank.Algebra.Bombieri
audit RealExample.binaryChart
audit RealExample.rootLocus
audit RealExample.binaryChart_eval
audit RealExample.binaryChart_coeff
audit RealExample.binaryChart_factor
audit RealExample.binaryChart_support
audit RealExample.rootLocus_factor
audit RealExample.rootLocus_split
audit RealExample.rootLocus_trunc
audit RealExample.symmetric_nearest_iff
audit RealExample.rootLocus_lower
audit RealExample.rootLocus_nearest
audit RealExample.bombieriDist_level
audit RealExample.bombieri_nearest_iff
audit RealExample.bombieri_nearest_card
audit RealExample.bombieri_minimum
audit RealExample.bombieri_root_order

-- FlatteningBorderRank.Algebra.GapMatch
audit RealExample.Matches
audit RealExample.Matches.shift
audit RealExample.Matches.isolate
audit RealExample.pair_assignment
audit RealExample.Matches.difference
audit RealExample.Matches.nodes

-- FlatteningBorderRank.Approximation
audit ApproximationClaim
audit simultaneous_product_bounds

-- FlatteningBorderRank.Comparison
audit calaBound
audit K_comparison
audit comparison_values
audit Cube.witness
audit Cube.comparison_lower

-- FlatteningBorderRank.Algebra.GapEstimate
audit RealExample.gapEstimate
audit RealExample.GapChart.lower_coord
audit RealExample.GapChart.upper_coord
audit RealExample.GapChart.cross
audit RealExample.GapChart.estimate
audit RealExample.GapChart.estimate_le
audit RealExample.gapEstimate_zero
audit RealExample.gapPhase_cont
audit RealExample.mixedMoment_cont
audit RealExample.gapEstimate_cont

-- FlatteningBorderRank.Algebra.GapProfile
audit RealExample.GapConvergence
audit RealExample.GapConvergence.estimate
audit RealExample.GapConvergence.center
audit RealExample.GapConvergence.ratio
audit RealExample.GapConvergence.discrepancies
audit RealExample.GapConvergence.matches
audit RealExample.gap_chart_limit
audit RealExample.gap_profile

-- FlatteningBorderRank.Algebra.GapLimit
audit RealExample.gap_lower
audit RealExample.gap_scaled_limits
audit RealExample.gap_limit
audit RealExample.symGap_limit

-- FlatteningBorderRank.Algebra.GapBudget
audit RealExample.gap_continuous_aux
audit RealExample.gap_continuous
audit RealExample.symGap_continuous
audit RealExample.gap_antitone
audit RealExample.symGap_antitone
audit RealExample.leastCap
audit RealExample.leastCap_spec
audit RealExample.leastCap_exact
audit RealExample.leastCap_tendsto
audit RealExample.leastCap_limit
audit RealExample.gap_leastCap
audit RealExample.gap_halving
audit RealExample.gap_halving_four
audit RealExample.gap_three_two

-- FlatteningBorderRank.Algebra.GapRatios
audit RealExample.symGap_ratio
audit RealExample.gap_ratio_scaled
audit RealExample.gap_ratio_profile
audit RealExample.gap_weight_ratios
audit RealExample.gap_weight_ratios_odd

-- FlatteningBorderRank.Algebra.GapValues
audit RealExample.gap_halving_values

-- Output for comparing the audit list with the compiled source declarations.
-- Recover source locations from the elaborated modules. Structure
-- constructors and projections are generated from the structure command.
open Lean in
run_cmd
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`FlatteningBorderRank).isPrefixOf m then
      IO.println s!"MODULE\t{m}"
      for c in data.constants do
        let some r ← findDeclarationRangesCore? c.name | continue
        if env.isProjectionFn c.name then continue
        if let .ctorInfo _ := c then continue
        let p := r.selectionRange.pos
        IO.println s!"DECL\t{m}\t{p.line}\t{p.column}\t{privateToUserName c.name}\t{c.name}"
