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
import all FlatteningBorderRank.Interpolation.Directions
import all FlatteningBorderRank.SiteSplit
import all FlatteningBorderRank.Refinement
import all FlatteningBorderRank.Algebra.JacobiBasic
import all FlatteningBorderRank.Algebra.GapExtrema
import all FlatteningBorderRank.Algebra.JacobiDefs
import all FlatteningBorderRank.Algebra.GapBalance
import all FlatteningBorderRank.Algebra.JacobiCoefficients
import all FlatteningBorderRank.Algebra.JacobiOperator
import all FlatteningBorderRank.Algebra.GapJacobi
import all FlatteningBorderRank.Algebra.JacobiExpansion
import all FlatteningBorderRank.Algebra.JacobiPrimitive
import all FlatteningBorderRank.Algebra.JacobiOrder
import all FlatteningBorderRank.Algebra.JacobiStructure
import all FlatteningBorderRank.Algebra.GapEvenExamples
import all FlatteningBorderRank.Algebra.JacobiIntegral
import all FlatteningBorderRank.Algebra.JacobiBalance
import all FlatteningBorderRank.Algebra.JacobiEstimate
import all FlatteningBorderRank.Algebra.JacobiLimit
import all FlatteningBorderRank.Algebra.GapEven
import all FlatteningBorderRank.Algebra.GapEvenTable
import all FlatteningBorderRank.Algebra.GapEvenValues
import all FlatteningBorderRank.Algebra.GapRate
import all FlatteningBorderRank.Algebra.GapCongruence
import all FlatteningBorderRank.Algebra.GapStability
import all FlatteningBorderRank.Algebra.GapFeasible
import all FlatteningBorderRank.Algebra.GapResidual
import all FlatteningBorderRank.Algebra.GapEstimateRate
import all FlatteningBorderRank.Algebra.GapTwoSided
import all FlatteningBorderRank.Algebra.CapAction
import all FlatteningBorderRank.Algebra.CapAligned
import all FlatteningBorderRank.Algebra.CapAnalytic
import all FlatteningBorderRank.Algebra.CapAveraging
import all FlatteningBorderRank.Algebra.CapBaseExpansion
import all FlatteningBorderRank.Algebra.CapBranch
import all FlatteningBorderRank.Algebra.CapBranchData
import all FlatteningBorderRank.Algebra.CapBridge
import all FlatteningBorderRank.Algebra.CapCentering
import all FlatteningBorderRank.Algebra.CapChart
import all FlatteningBorderRank.Algebra.CapClassification
import all FlatteningBorderRank.Algebra.CapCoefficients
import all FlatteningBorderRank.Algebra.CapComparison
import all FlatteningBorderRank.Algebra.CapConvex
import all FlatteningBorderRank.Algebra.CapCritical
import all FlatteningBorderRank.Algebra.CapDefs
import all FlatteningBorderRank.Algebra.CapDifferential
import all FlatteningBorderRank.Algebra.CapDilation
import all FlatteningBorderRank.Algebra.CapElementary
import all FlatteningBorderRank.Algebra.CapErrorDeriv
import all FlatteningBorderRank.Algebra.CapEvenSeries
import all FlatteningBorderRank.Algebra.CapExamples
import all FlatteningBorderRank.Algebra.CapExpansion
import all FlatteningBorderRank.Algebra.CapFrame
import all FlatteningBorderRank.Algebra.CapGlobal
import all FlatteningBorderRank.Algebra.CapImplicit
import all FlatteningBorderRank.Algebra.CapLayer
import all FlatteningBorderRank.Algebra.CapMain
import all FlatteningBorderRank.Algebra.CapMoments
import all FlatteningBorderRank.Algebra.CapMotion
import all FlatteningBorderRank.Algebra.CapMultipliers
import all FlatteningBorderRank.Algebra.CapParity
import all FlatteningBorderRank.Algebra.CapPenalty
import all FlatteningBorderRank.Algebra.CapPermutations
import all FlatteningBorderRank.Algebra.CapPhase
import all FlatteningBorderRank.Algebra.CapQuadratic
import all FlatteningBorderRank.Algebra.CapRaw
import all FlatteningBorderRank.Algebra.CapReduced
import all FlatteningBorderRank.Algebra.CapReference
import all FlatteningBorderRank.Algebra.CapReflection
import all FlatteningBorderRank.Algebra.CapRegular
import all FlatteningBorderRank.Algebra.CapRepair
import all FlatteningBorderRank.Algebra.CapSecond
import all FlatteningBorderRank.Algebra.CapStabilizer
import all FlatteningBorderRank.Algebra.CapStationary
import all FlatteningBorderRank.Algebra.CapSupport
import all FlatteningBorderRank.Algebra.CapSymmetry
import all FlatteningBorderRank.Algebra.CapSequence
import all FlatteningBorderRank.Algebra.CapTorus
import all FlatteningBorderRank.Algebra.CapUniform
import all FlatteningBorderRank.Algebra.CapVariance
import all FlatteningBorderRank.Algebra.NodeExtremal
import all FlatteningBorderRank.LocalLower
import all FlatteningBorderRank.Algebra.CapSmall
import all FlatteningBorderRank.CutCounting
import all FlatteningBorderRank.CutComparison
import all FlatteningBorderRank.Algebra.CapAngles
import all FlatteningBorderRank.Algebra.CapPair
import all FlatteningBorderRank.Algebra.CapPairSlope
import all FlatteningBorderRank.Algebra.CapPairExact
import all FlatteningBorderRank.CutAttainment
import all FlatteningBorderRank.CutDetails
import all FlatteningBorderRank.Algebra.CapPairAngle
import all FlatteningBorderRank.Algebra.CapPairMatrix
import all FlatteningBorderRank.Algebra.CapPairRigid
import all FlatteningBorderRank.Algebra.CapPairSigns
import all FlatteningBorderRank.Algebra.CapPairStable
import all FlatteningBorderRank.Algebra.CapPairUnique
import all FlatteningBorderRank.Algebra.CapPairModel
import all FlatteningBorderRank.SiteBranches
import all FlatteningBorderRank.HalfOrder
import all FlatteningBorderRank.Interpolation.Reduced
import all FlatteningBorderRank.HalfRank
import all FlatteningBorderRank.HalfApproximation
import all FlatteningBorderRank.Algebra.CapManyUnique
import all FlatteningBorderRank.Algebra.CapMovingNodes
import all FlatteningBorderRank.Algebra.CapMovingPowers
import all FlatteningBorderRank.Algebra.CapIdentification
import all FlatteningBorderRank.Algebra.BinaryHarmonic
import all FlatteningBorderRank.Algebra.PronyLocal
import all FlatteningBorderRank.Algebra.TripleCost
import all FlatteningBorderRank.Algebra.TripleCos
import all FlatteningBorderRank.Algebra.TripleLines
import all FlatteningBorderRank.PathPolar
import all FlatteningBorderRank.QubitDiagonal
import all FlatteningBorderRank.Unequal
import all FlatteningBorderRank.Algebra.TripleAngles
import all FlatteningBorderRank.Algebra.TripleCut
import all FlatteningBorderRank.Algebra.TripleWitness
import all FlatteningBorderRank.Algebra.TripleDecompose
import all FlatteningBorderRank.PathPacket
import all FlatteningBorderRank.Algebra.TripleMean
import all FlatteningBorderRank.Algebra.TripleSlot
import all FlatteningBorderRank.Algebra.PronyChart
import all FlatteningBorderRank.PathChains
import all FlatteningBorderRank.Algebra.TripleGram
import all FlatteningBorderRank.Algebra.TripleMLimit
import all FlatteningBorderRank.Algebra.TriplePhase
import all FlatteningBorderRank.Algebra.PronyFactors
import all FlatteningBorderRank.PathPieces
import all FlatteningBorderRank.Algebra.TriplePenalty
import all FlatteningBorderRank.Algebra.TripleProjection
import all FlatteningBorderRank.Algebra.PronyDimension
import all FlatteningBorderRank.PathShift
import all FlatteningBorderRank.PathTriangle
import all FlatteningBorderRank.Algebra.TripleBreak
import all FlatteningBorderRank.Algebra.TripleTrial
import all FlatteningBorderRank.PathCount
import all FlatteningBorderRank.PathFlag
import all FlatteningBorderRank.Algebra.TripleSymLinear
import all FlatteningBorderRank.Algebra.TripleSpread
import all FlatteningBorderRank.PathBounds
import all FlatteningBorderRank.PathSplit
import all FlatteningBorderRank.Algebra.TripleSymLimit
import all FlatteningBorderRank.Algebra.TripleLinear
import all FlatteningBorderRank.PathCompare
import all FlatteningBorderRank.PathMatrix
import all FlatteningBorderRank.Algebra.TripleOrder
import all FlatteningBorderRank.Algebra.TripleRange
import all FlatteningBorderRank.PathExact
import all FlatteningBorderRank.PathLimit
import all FlatteningBorderRank.PathRoot
import all FlatteningBorderRank.Algebra.TripleSteiner
import all FlatteningBorderRank.PathEnds
import all FlatteningBorderRank.PathReal
import all FlatteningBorderRank.Algebra.TripleLine
import all FlatteningBorderRank.PathPivot
import all FlatteningBorderRank.Algebra.TriplePeak
import all FlatteningBorderRank.PathRanks
import all FlatteningBorderRank.Algebra.TripleShort
import all FlatteningBorderRank.PathApproximation
import all FlatteningBorderRank.Algebra.TripleCritical
import all FlatteningBorderRank.Algebra.TripleFrontier
import all FlatteningBorderRank.Algebra.TripleSublinear
import all FlatteningBorderRank.Algebra.TripleDecimal
import all FlatteningBorderRank.Algebra.CapZero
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
audit SimApprox.blockMap
audit SimApprox.mapAxes_one
audit SimApprox.mapAxes_mul
audit SimApprox.rank_singleton_blockMap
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

-- FlatteningBorderRank.Support
audit compress_supports

-- FlatteningBorderRank.Interpolation.Ordinary
audit Presentation.ordinaryComplexAt
audit Presentation.ordinaryRealAt

-- FlatteningBorderRank.Approximation
audit SharpApproximationClaim
audit sharp_simultaneous_product_bounds
audit support_projection
audit project_approximant
audit SupportedApproximationClaim
audit supported_simultaneous_product_bounds

-- FlatteningBorderRank.Comparison
audit sharpK_improvement
audit sharpK_comparison
audit sharpK_growth
audit sharpK_values
audit improvement_values

-- FlatteningBorderRank.Interpolation.Directions
audit directions_exist_normalized
audit directions_exist
audit count_symm
audit count_variable_double
audit count_mono_right
audit budget_succ
audit direction_le_count
audit budget_superadd
audit budget_sum_le
audit count_convex
audit count_opposite
audit direction_pair_cost

-- FlatteningBorderRank.SiteSplit
audit BorderRankLE.add
audit SiteSystem
audit SiteSystem.value
audit SiteSystem.separating_form
audit SiteSystem.changeSite
audit SiteSystem.change_value
audit SiteSystem.split
audit SiteSystem.scalar_rank
audit SiteSystem.commuting
audit SiteSystem.eliminate
audit SiteSystem.ordinaryAt
audit SiteSystem.ordinaryRealAt
audit SiteSystem.ordinaryComplexAt
audit SiteSystem.borderAt
audit SiteSystem.ordinary
audit SiteSystem.border
audit Pivot.siteSystem

-- FlatteningBorderRank.Refinement
audit localK
audit sharpK
audit localK_one
audit sharpK_one
audit localK_mono
audit localK_mono_left
audit localK_pos
audit localK_exponential
audit localK_binary
audit localK_le_sharpK
audit binaryK_le_sharpK
audit singleton_le_dim
audit singleton_complexify
audit sharp_reduction
audit localK_cost
audit local_ordinary_bound
audit local_ordinary
audit local_complex
audit local_real
audit sharp_complex
audit sharp_real
audit orderK
audit orderK_mono_sites
audit orderK_cost
audit orderK_pos
audit orderK_le
audit orderK_lt
audit orderK_large
audit order_complex
audit order_real
audit support_rank

-- FlatteningBorderRank.Algebra.JacobiBasic
audit RealExample.jacCoeff
audit RealExample.jacP
audit RealExample.jacF
audit RealExample.jacH
audit RealExample.jacP_coeff
audit RealExample.jacP_natDegree
audit RealExample.jacP_monic
audit RealExample.jacF_natDegree
audit RealExample.jacF_monic
audit RealExample.jacH_monic
audit RealExample.jacH_natDegree
audit RealExample.jacD_coeff
audit RealExample.jacP_deriv
audit RealExample.jacW
audit RealExample.jacF_deriv

-- FlatteningBorderRank.Algebra.GapExtrema
audit RealExample.primitive_extremum
audit RealExample.primitive_separator
audit RealExample.primitive_alternation
audit RealExample.monic_eq_nodal
audit RealExample.nodeDen_sign

-- FlatteningBorderRank.Algebra.JacobiDefs
audit RealExample.jacFreq
audit RealExample.jacRatio
audit RealExample.jacC
audit RealExample.jacFreq_pos
audit RealExample.jacFreq_strict
audit RealExample.jacC_top
audit RealExample.jacParam
audit RealExample.jacU
audit RealExample.jacT
audit RealExample.jacPrimitive
audit RealExample.jacI
audit RealExample.jacA

-- FlatteningBorderRank.Algebra.GapBalance
audit RealExample.nodal_coeff_pair
audit RealExample.nodal_coeff_first
audit RealExample.nodal_coeff_second
audit RealExample.nodal_center_of_even
audit RealExample.balanceB
audit RealExample.balanceB_degree
audit RealExample.balanceB_deriv
audit RealExample.balanceMu
audit RealExample.balanceMu_pos
audit RealExample.balanceMu_slope
audit RealExample.balance_optimal

-- FlatteningBorderRank.Algebra.JacobiCoefficients
audit RealExample.jacFreq_sq_strict
audit RealExample.jacRatio_pos
audit RealExample.jacRatio_top
audit RealExample.jacRatio_le_one
audit RealExample.jacRatio_anti
audit RealExample.jacC_rec
audit RealExample.jacC_zero
audit RealExample.jacC_nonneg
audit RealExample.jacC_continuous
audit RealExample.jacC_diff_rec
audit RealExample.jacC_mul_mono
audit RealExample.jacC_lt
audit RealExample.jacC_diff_anti
audit RealExample.jacC_diff_strict
audit RealExample.jacC_anti

-- FlatteningBorderRank.Algebra.JacobiOperator
audit RealExample.jacOp
audit RealExample.jacOp_F
audit RealExample.jacOp_sub
audit RealExample.jacOp_C_mul
audit RealExample.jacOp_sum
audit RealExample.jacPD_coeff
audit RealExample.jacOp_unique
audit RealExample.jacU_deriv
audit RealExample.jacT_deriv
audit RealExample.jacU_eqn
audit RealExample.jacOp_U
audit RealExample.jacT_partial
audit RealExample.jacU_deriv_sum

-- FlatteningBorderRank.Algebra.GapJacobi
audit RealExample.jacF_subcoeff
audit RealExample.jacH_moment
audit RealExample.jacH_inner
audit RealExample.jacH_endpoint
audit RealExample.jacScale
audit RealExample.jacScale_pos
audit RealExample.jacScale_pow
audit RealExample.jacNodes_abs_den

-- FlatteningBorderRank.Algebra.JacobiExpansion
audit RealExample.jacC_residual
audit RealExample.jacTriangle_sum
audit RealExample.jacOp_expansion
audit RealExample.jacU_natDegree
audit RealExample.jacU_leadingCoeff
audit RealExample.jacF_expand
audit RealExample.jacF_eval
audit RealExample.jacF_even
audit RealExample.jacF_one

-- FlatteningBorderRank.Algebra.JacobiPrimitive
audit RealExample.jacFreq_sq_gt
audit RealExample.jacFreq_sq_ne
audit RealExample.jacPrimitive_deriv
audit RealExample.jacPrimitive_one
audit RealExample.jacPrimitive_neg_one
audit RealExample.jacI_one
audit RealExample.jacI_scalar
audit RealExample.jacI_half_poly
audit RealExample.jacIntegralScale
audit RealExample.jacIntegralScale_pos
audit RealExample.jacI_half_neg_one
audit RealExample.jacI_half_neg_one_pos
audit RealExample.jacI_half
audit RealExample.chebX_inner_strict
audit RealExample.jacI_half_sign

-- FlatteningBorderRank.Algebra.JacobiOrder
audit RealExample.jacParam_nonneg
audit RealExample.jacParam_strict
audit RealExample.jacF_one_pos
audit RealExample.jacU_partial
audit RealExample.jacU_partial_nonneg
audit RealExample.jacU_weighted_pos
audit RealExample.jacF_antitone
audit RealExample.jacH_strict
audit RealExample.jacH_mono

-- FlatteningBorderRank.Algebra.JacobiStructure
audit RealExample.jacP_unique
audit RealExample.jacP_reflect
audit RealExample.jacCoeff_poly
audit RealExample.jacC_poly
audit RealExample.jacF_half
audit RealExample.jacC_pos
audit RealExample.jacC_next

-- FlatteningBorderRank.Algebra.GapEvenExamples
audit RealExample.V_le_cheb
audit RealExample.optNodes_weight_two
audit RealExample.jacI_four
audit RealExample.jacI_six
audit RealExample.jacI_four_zero
audit RealExample.jacI_six_zero

-- FlatteningBorderRank.Algebra.JacobiIntegral
audit RealExample.jacI_deriv
audit RealExample.jacI_interval
audit RealExample.jacI_integral
audit RealExample.jacI_continuous
audit RealExample.jacI_zero_neg
audit RealExample.jacI_strict
audit RealExample.jacI_bounds

-- FlatteningBorderRank.Algebra.JacobiBalance
audit RealExample.jacA_spec
audit RealExample.jacA_mem
audit RealExample.jacI_neg_one
audit RealExample.jacA_param_pos
audit RealExample.jacF_pos
audit RealExample.jacA_unique
audit RealExample.jacA_balance
audit RealExample.jacA_scalar
audit RealExample.jacScalar_strict
audit RealExample.jacI_sign

-- FlatteningBorderRank.Algebra.JacobiEstimate
audit RealExample.jacWeight
audit RealExample.jacWeightSum
audit RealExample.jacTail
audit RealExample.jacTerm
audit RealExample.jacWeight_zero
audit RealExample.jacWeight_pos
audit RealExample.jacTail_pos
audit RealExample.jacWeight_partial
audit RealExample.jacWeight_telescoping
audit RealExample.jacWeightSum_eq
audit RealExample.jacWeightSum_le
audit RealExample.jacTerm_sum
audit RealExample.jacTerm_lower
audit RealExample.jacTerm_upper
audit RealExample.jacTerm_weighted_upper
audit RealExample.jacTerm_bound
audit RealExample.jacTerm_first
audit RealExample.jacTail_squeeze

-- FlatteningBorderRank.Algebra.JacobiLimit
audit RealExample.jacFreq_tendsto
audit RealExample.jacOdd_sum
audit RealExample.jacOdd_limit
audit RealExample.jacWeightSum_limit
audit RealExample.jacTail_limit
audit RealExample.jacTail_error_limit
audit RealExample.jacTail_ratio_limit
audit RealExample.jacParam_asymptotic
audit RealExample.jacParam_limit
audit RealExample.jacA_limit
audit RealExample.jacA_asymptotic

-- FlatteningBorderRank.Algebra.GapEven
audit RealExample.jacH_alternation
audit RealExample.optNodes_even
audit RealExample.V_even
audit RealExample.jacScale_pow_scalar
audit RealExample.optNodes_weight_even
audit RealExample.V_eq_cheb_iff
audit RealExample.V_lt_cheb
audit RealExample.jacA_four
audit RealExample.jacScale_four
audit RealExample.jacA_six
audit RealExample.gap_weight_ratios_even

-- FlatteningBorderRank.Algebra.GapEvenTable
audit RealExample.jacA_bracket
audit RealExample.jacA_bracket_four
audit RealExample.jacA_bracket_six
audit RealExample.jacA_bracket_eight
audit RealExample.jacA_bracket_ten
audit RealExample.jacA_bracket_twenty
audit RealExample.jacRounded
audit RealExample.jacA_values

-- FlatteningBorderRank.Algebra.GapEvenValues
audit RealExample.jacMass
audit RealExample.jacMass_pos
audit RealExample.jacMass_anti
audit RealExample.jacMoment
audit RealExample.jacMoment_mono
audit RealExample.jacValueTest
audit RealExample.jacValueTest_mono
audit RealExample.jacV_round
audit RealExample.V_four_rounded
audit RealExample.V_six_rounded
audit RealExample.V_eight_rounded
audit RealExample.V_ten_rounded
audit RealExample.V_twenty_rounded

-- FlatteningBorderRank.Algebra.GapRate
audit RealExample.sampleValue_fourth
audit RealExample.samplePower_fourth
audit RealExample.samplePower_limit_of_ratio
audit RealExample.samplePower_limit_path
audit RealExample.scaledWeight_cap_quadratic
audit RealExample.gap_upper_rate

-- FlatteningBorderRank.Algebra.GapCongruence
audit RealExample.GapCongr
audit RealExample.GapCongr.refl
audit RealExample.GapCongr.const
audit RealExample.GapCongr.small
audit RealExample.GapCongr.bound
audit RealExample.GapCongr.congr
audit RealExample.GapCongr.symm
audit RealExample.GapCongr.trans
audit RealExample.GapCongr.add
audit RealExample.GapCongr.sub
audit RealExample.GapCongr.mul
audit RealExample.GapCongr.cancel
audit RealExample.GapCongr.sum
audit RealExample.GapCongr.prod

-- FlatteningBorderRank.Algebra.GapStability
audit RealExample.MomentCongr
audit RealExample.MomentCongr.shift
audit RealExample.MomentCongr.isolate
audit RealExample.MomentCongr.difference
audit RealExample.MomentCongr.centered

-- FlatteningBorderRank.Algebra.GapFeasible
audit RealExample.MomentCongr.denominator
audit RealExample.MomentCongr.feasible

-- FlatteningBorderRank.Algebra.GapResidual
audit RealExample.gapResidual
audit RealExample.gapResidual_sq
audit RealExample.GapConvergence.weight_bound
audit RealExample.GapConvergence.row_sum
audit RealExample.GapConvergence.low_layers

-- FlatteningBorderRank.Algebra.GapEstimateRate
audit RealExample.GapConvergence.higher_phase
audit RealExample.GapConvergence.compare_estimate
audit RealExample.GapConvergence.fourth_order

-- FlatteningBorderRank.Algebra.GapTwoSided
audit RealExample.gap_lower_rate
audit RealExample.gap_two_sided_rate
audit RealExample.gap_scaled_rate

-- FlatteningBorderRank.Algebra.CapAction
audit RealExample.capRotate
audit RealExample.CapMinimum
audit RealExample.capRotate_continuous
audit RealExample.capRotate_inverse
audit RealExample.capRotate_one
audit RealExample.capRotate_mul
audit RealExample.capRotate_weighted
audit RealExample.capRotate_target
audit RealExample.CapMinimum.rotate
audit RealExample.capRotate_reorder
audit RealExample.capRotate_sign
audit RealExample.capRotate_trunc
audit RealExample.capRotate_cancel
audit RealExample.symmWeighted

-- FlatteningBorderRank.Algebra.CapAligned
audit RealExample.CapAligned
audit RealExample.capCommonFrame
audit RealExample.capComparison

-- FlatteningBorderRank.Algebra.CapAnalytic
audit RealExample.capBasis_coeff
audit RealExample.capPhase_analytic
audit RealExample.capLow_analytic
audit RealExample.capWeight_analytic
audit RealExample.capHigh_analytic
audit RealExample.capL_analytic
audit RealExample.capG_analytic

-- FlatteningBorderRank.Algebra.CapAveraging
audit RealExample.GapCongr.powers
audit RealExample.GapCongr.quadratic
audit RealExample.capProduct
audit RealExample.capAverageMoment
audit RealExample.capAverageLength

-- FlatteningBorderRank.Algebra.CapBaseExpansion
audit RealExample.capHigh_top_second
audit RealExample.capHigh_base_top
audit RealExample.capHigh_base_first
audit RealExample.capHigh_base_later
audit RealExample.capG_second
audit RealExample.capLayer_second
audit RealExample.capFixed
audit RealExample.capL_second

-- FlatteningBorderRank.Algebra.CapBranch
audit RealExample.capLift_continuous
audit RealExample.CapLocal.value
audit RealExample.capBranch

-- FlatteningBorderRank.Algebra.CapBranchData
audit RealExample.CapBranch

-- FlatteningBorderRank.Algebra.CapBridge
audit RealExample.capHit_iff
audit RealExample.CapBranch.injective
audit RealExample.CapBranch.upper
audit RealExample.CapBranch.compare

-- FlatteningBorderRank.Algebra.CapCentering
audit RealExample.capRecenter
audit RealExample.capRay
audit RealExample.capRay_coe
audit RealExample.capRay_zero
audit RealExample.capRay_continuous
audit RealExample.capOrient
audit RealExample.capOrient_phase
audit RealExample.capOrient_rotation
audit RealExample.capAligned_of_slopes

-- FlatteningBorderRank.Algebra.CapChart
audit RealExample.capCollect
audit RealExample.capChart_cost
audit RealExample.capForward
audit RealExample.capPhase_root
audit RealExample.CapAligned.inverse
audit RealExample.capPhase_tendsto

-- FlatteningBorderRank.Algebra.CapClassification
audit RealExample.CapBranch.model_uniform
audit RealExample.capModel_uniform
audit RealExample.capClassification

-- FlatteningBorderRank.Algebra.CapCoefficients
audit RealExample.capMass
audit RealExample.capWeightedSquares
audit RealExample.capB
audit RealExample.capLinear
audit RealExample.capCubic
audit RealExample.CapBranch.mass
audit RealExample.CapBranch.spread
audit RealExample.CapBranch.correction

-- FlatteningBorderRank.Algebra.CapComparison
audit RealExample.GapCongr.timesScale
audit RealExample.capCoordinates
audit RealExample.capLowCongr
audit RealExample.capScoreCongr
audit RealExample.capSavings
audit RealExample.capEqual

-- FlatteningBorderRank.Algebra.CapConvex
audit RealExample.CapOpt.curv_add
audit RealExample.CapOpt.two_scale_curvature
audit RealExample.CapOpt.two_scale_strict

-- FlatteningBorderRank.Algebra.CapCritical
audit RealExample.capLag_support
audit RealExample.capRegularity

-- FlatteningBorderRank.Algebra.CapDefs
audit RealExample.CapVars
audit RealExample.capCenter
audit RealExample.capFlip
audit RealExample.capRev
audit RealExample.capPhase
audit RealExample.capLow
audit RealExample.capWeight
audit RealExample.capRest
audit RealExample.capHigh
audit RealExample.capQ
audit RealExample.capL
audit RealExample.capG

-- FlatteningBorderRank.Algebra.CapDifferential
audit RealExample.CapOpt.rightInverse
audit RealExample.CapOpt.dual_dim
audit RealExample.CapOpt.partial_analytic
audit RealExample.CapOpt.curv
audit RealExample.CapOpt.curv_smul
audit RealExample.CapOpt.curv_cont
audit RealExample.CapOpt.line_deriv
audit RealExample.CapOpt.deriv_line
audit RealExample.CapOpt.deriv_line_zero
audit RealExample.CapOpt.curv_line
audit RealExample.CapOpt.mean_value
audit RealExample.CapOpt.support

-- FlatteningBorderRank.Algebra.CapDilation
audit RealExample.CapChange
audit RealExample.CapChange.refl
audit RealExample.CapChange.add
audit RealExample.CapChange.mul
audit RealExample.CapChange.pow
audit RealExample.CapChange.finSum
audit RealExample.CapChange.congr
audit RealExample.capInjective
audit RealExample.capBasis_limit
audit RealExample.capDilationNumerator
audit RealExample.capNumerator
audit RealExample.capDilationChange
audit RealExample.capDilation
audit RealExample.capDilationMoments

-- FlatteningBorderRank.Algebra.CapElementary
audit RealExample.capElementary
audit RealExample.capElementary_insert
audit RealExample.capElementary_four
audit RealExample.capE_elementary
audit RealExample.capE_small

-- FlatteningBorderRank.Algebra.CapErrorDeriv
audit RealExample.capL_eps
audit RealExample.capG_eps
audit RealExample.CapBranch.eps_deriv
audit RealExample.CapBranch.quadratic_cost

-- FlatteningBorderRank.Algebra.CapEvenSeries
audit RealExample.CapOpt.even_series

-- FlatteningBorderRank.Algebra.CapExamples
audit RealExample.capFourth_small
audit RealExample.capFive
audit RealExample.capB_examples

-- FlatteningBorderRank.Algebra.CapExpansion
audit RealExample.CapSecond.congr
audit RealExample.CapBranch.lag_fixed
audit RealExample.CapBranch.lag_motion
audit RealExample.CapBranch.capL_branch
audit RealExample.CapBranch.initial_value
audit RealExample.CapBranch.first_slope
audit RealExample.CapBranch.second_slope
audit RealExample.CapBranch.expansion

-- FlatteningBorderRank.Algebra.CapFrame
audit RealExample.capFrame
audit RealExample.capDirection
audit RealExample.capConstruct

-- FlatteningBorderRank.Algebra.CapGlobal
audit RealExample.CapBranch.global_minimum
audit RealExample.CapBranch.aligned
audit RealExample.CapBranch.common
audit RealExample.CapBranch.minimum_value
audit RealExample.CapBranch.ordered
audit RealExample.CapBranch.saturation

-- FlatteningBorderRank.Algebra.CapImplicit
audit RealExample.CapOpt.Regular
audit RealExample.CapOpt.Regular.solve
audit RealExample.CapOpt.Regular.minimum

-- FlatteningBorderRank.Algebra.CapLayer
audit RealExample.capMoments
audit RealExample.capWeight_unique
audit RealExample.capWeight_split
audit RealExample.capHigh_factor
audit RealExample.capWeight_zero
audit RealExample.capHigh_zero
audit RealExample.capLow_top
audit RealExample.capG_zero_eps
audit RealExample.capL_zero_eps
audit RealExample.capL_zero
audit RealExample.capG_zero

-- FlatteningBorderRank.Algebra.CapMain
audit RealExample.capActive_count
audit RealExample.gap_profiles
audit RealExample.gap_saturation
audit RealExample.gap_analytic
audit RealExample.gap_sixth
audit RealExample.gap_three_two_sixth

-- FlatteningBorderRank.Algebra.CapMoments
audit RealExample.nodeDiff_four
audit RealExample.capFourthSum
audit RealExample.capE
audit RealExample.capMoment_four
audit RealExample.capBasis_second
audit RealExample.capLow_base
audit RealExample.capWeight_base
audit RealExample.capWeight_second

-- FlatteningBorderRank.Algebra.CapMotion
audit RealExample.capTendsto_sq
audit RealExample.capSecond_motion
audit RealExample.CapBranch.tendsto_X
audit RealExample.CapBranch.tendsto_DS
audit RealExample.CapBranch.displacement
audit RealExample.CapBranch.phase_deriv
audit RealExample.CapBranch.gradient_limit

-- FlatteningBorderRank.Algebra.CapMultipliers
audit RealExample.capActive
audit RealExample.capActiveDecidable
audit RealExample.capActive_succ
audit RealExample.capActive_rev
audit RealExample.capActive_iff
audit RealExample.chebMu_pos
audit RealExample.nodeSlope_kernel
audit RealExample.capSlope_injective
audit RealExample.capSlope_certificate
audit RealExample.capMultipliers

-- FlatteningBorderRank.Algebra.CapParity
audit RealExample.CapBranch.weights_even
audit RealExample.CapBranch.weights_analytic
audit RealExample.CapBranch.reflected
audit RealExample.CapBranch.odd_moments

-- FlatteningBorderRank.Algebra.CapPenalty
audit RealExample.capShiftCongr
audit RealExample.capPairCongr
audit RealExample.capSlotCongr
audit RealExample.capMean
audit RealExample.capMean_tendsto
audit RealExample.capMean_zero
audit RealExample.capMean_congr

-- FlatteningBorderRank.Algebra.CapPermutations
audit RealExample.CapEquivalent
audit RealExample.CapEquivalent.sum
audit RealExample.CapEquivalent.bound
audit RealExample.CapEquivalent.symm
audit RealExample.CapEquivalent.trans
audit RealExample.capEquivalent_sign
audit RealExample.CapModel
audit RealExample.CapModel.representations
audit RealExample.CapModel.tensors
audit RealExample.CapModel.unique
audit RealExample.CapModel.classification
audit RealExample.capRotate_smul
audit RealExample.CapBranch.reference_change
audit RealExample.CapBranch.stabilizer_uniform
audit RealExample.CapBranch.model_of_aligned

-- FlatteningBorderRank.Algebra.CapPhase
audit RealExample.capCenter_sum
audit RealExample.capCenter_eq
audit RealExample.capCenter_inj
audit RealExample.capCenter_den
audit RealExample.capCenter_sq
audit RealExample.capL_center
audit RealExample.capG_center
audit RealExample.capPhase_top
audit RealExample.capPhase_next
audit RealExample.capPhase_two
audit RealExample.capPhase_eq
audit RealExample.capPhase_neg

-- FlatteningBorderRank.Algebra.CapQuadratic
audit RealExample.cap_injective_nhds
audit RealExample.capQ_analytic
audit RealExample.capQ_grad
audit RealExample.capQ_nonneg
audit RealExample.capQ_pos

-- FlatteningBorderRank.Algebra.CapRaw
audit RealExample.CapSlopes
audit RealExample.CapSlopes.coord
audit RealExample.CapSlopes.length
audit RealExample.CapSlopes.ratio
audit RealExample.capRawChart
audit RealExample.capRawLimit
audit RealExample.capOptimalLimit

-- FlatteningBorderRank.Algebra.CapReduced
audit RealExample.CapRow
audit RealExample.capFirst
audit RealExample.capReduce
audit RealExample.capLift
audit RealExample.capRows
audit RealExample.capLift_row
audit RealExample.capLift_zero
audit RealExample.capLift_two
audit RealExample.capLift_restrict
audit RealExample.capLift_pair
audit RealExample.capReduce_zero
audit RealExample.capRows_nonneg
audit RealExample.capRows_analytic
audit RealExample.cap_lag_eq
audit RealExample.capLift_gradient

-- FlatteningBorderRank.Algebra.CapReference
audit RealExample.capSigned
audit RealExample.capReference
audit RealExample.capSigned_abs
audit RealExample.CapAligned.signs
audit RealExample.CapAligned.reference
audit RealExample.capPhase_unit
audit RealExample.capPhase_prod
audit RealExample.CapBranch.reference
audit RealExample.CapBranch.decompositions
audit RealExample.CapBranch.orbit
audit RealExample.CapAligned.reference_coord
audit RealExample.CapBranch.reference_limit

-- FlatteningBorderRank.Algebra.CapReflection
audit RealExample.capQ_flip
audit RealExample.capRows_flip
audit RealExample.capRows_rev
audit RealExample.capCost
audit RealExample.CapLocal
audit RealExample.CapLocal.limit
audit RealExample.CapLocal.injective
audit RealExample.CapLocal.centered
audit RealExample.CapLocal.transport
audit RealExample.CapLocal.parity
audit RealExample.CapLocal.activity

-- FlatteningBorderRank.Algebra.CapRegular
audit RealExample.capCenter_rev
audit RealExample.capRev_inj
audit RealExample.capLow_flip
audit RealExample.capWeight_flip
audit RealExample.capWeight_rev
audit RealExample.capHigh_continuous
audit RealExample.capHigh_flip
audit RealExample.capHigh_rev
audit RealExample.capL_flip
audit RealExample.capG_flip
audit RealExample.capL_rev
audit RealExample.capG_rev

-- FlatteningBorderRank.Algebra.CapRepair
audit RealExample.capInterpolant
audit RealExample.capAllowance
audit RealExample.capRepair

-- FlatteningBorderRank.Algebra.CapSecond
audit RealExample.CapSecond
audit RealExample.CapSecond.lim
audit RealExample.CapSecond.const
audit RealExample.CapSecond.add
audit RealExample.CapSecond.sub
audit RealExample.CapSecond.mul
audit RealExample.CapSecond.div_const
audit RealExample.CapSecond.pow
audit RealExample.CapSecond.sum
audit RealExample.CapSecond.sq_mul
audit RealExample.CapSecond.square
audit RealExample.CapSecond.high

-- FlatteningBorderRank.Algebra.CapStabilizer
audit RealExample.capPowerAway
audit RealExample.capPower_stabilizer
audit RealExample.capRotate_trunc_stabilizer
audit RealExample.capRotate_stable
audit RealExample.CapBranch.stabilizer

-- FlatteningBorderRank.Algebra.CapStationary
audit RealExample.CapOpt.lag
audit RealExample.CapOpt.lag_analytic
audit RealExample.CapOpt.lag_gradient
audit RealExample.CapOpt.lag_variation
audit RealExample.CapOpt.split_zero
audit RealExample.CapOpt.eval_zero
audit RealExample.CapOpt.equations
audit RealExample.CapOpt.equations_analytic
audit RealExample.CapOpt.eq_curv
audit RealExample.CapOpt.equations_kernel

-- FlatteningBorderRank.Algebra.CapSupport
audit RealExample.capG_base
audit RealExample.capRows_base
audit RealExample.capStrict_line
audit RealExample.capG_support
audit RealExample.capG_grad_node
audit RealExample.capRows_independent

-- FlatteningBorderRank.Algebra.CapSymmetry
audit RealExample.capRotContinuous
audit RealExample.capLimitTrunc
audit RealExample.capProfile
audit RealExample.capProfile_subseq
audit RealExample.capAligned_eventually
audit RealExample.gap_eq_symGap

-- FlatteningBorderRank.Algebra.CapTorus
audit RealExample.capOrbit_eq_iff
audit RealExample.capOrbit_symmetric_iff
audit RealExample.capLift_squares
audit RealExample.capOrbitTorus
audit RealExample.capOrbit_card
audit RealExample.capOrbit_classification
audit RealExample.capSigned_orbit

-- FlatteningBorderRank.Algebra.CapUniform
audit RealExample.capChange_exists
audit RealExample.capChange_inv
audit RealExample.capChange_phase
audit RealExample.capChange_pair
audit RealExample.capChange_coord
audit RealExample.capChange_error
audit RealExample.capChange_bound
audit RealExample.capChange_le
audit RealExample.gap_amplitude
audit RealExample.CapMinimum.change
audit RealExample.CapAligned.change
audit RealExample.CapBranch.aligned_uniform
audit RealExample.CapBranch.saturation_uniform
audit RealExample.CapBranch.minimum_uniform

-- FlatteningBorderRank.Algebra.CapVariance
audit RealExample.capLayer
audit RealExample.capAverage
audit RealExample.capSpread
audit RealExample.capLayer_mem
audit RealExample.capLayer_pos
audit RealExample.capLayer_le
audit RealExample.capAverage_const
audit RealExample.capAverage_smul
audit RealExample.capSpread_sq
audit RealExample.capSpread_bound
audit RealExample.capSpread_decomposition
audit RealExample.capLayer_center
audit RealExample.capAverage_tendsto
audit RealExample.capSpread_tendsto
audit RealExample.capSpread_congr

-- FlatteningBorderRank.Algebra.NodeExtremal
audit RealExample.leastNodeDerivative
audit RealExample.leastNodeDerivative_ge
audit RealExample.leastNodeDerivative_collision
audit RealExample.node_ball_rigidity
audit RealExample.optNodes_tight
audit RealExample.leastNodeDerivative_bound
audit RealExample.leastNodeDerivative_max

-- FlatteningBorderRank.LocalLower
audit LocalLower.format
audit LocalLower.Param
audit LocalLower.Factors
audit LocalLower.chart
audit LocalLower.full
audit LocalLower.normalize
audit LocalLower.relation_full
audit LocalLower.relation_rank
audit LocalLower.continuous_eval
audit LocalLower.relation_border
audit LocalLower.obstruction
audit LocalLower.nonzero_on_grid
audit LocalLower.supported
audit LocalLower.allCuts
audit LocalLower.singleton
audit LocalLower.lower
audit LocalLower.odd_lower
audit LocalLower.five_qubits
audit LocalLower.rank_cover
audit LocalLower.weight
audit LocalLower.ball
audit LocalLower.card_layer
audit LocalLower.card_ball
audit LocalLower.cubic_cuts
audit LocalLower.card_cubic
audit LocalLower.binary
audit LocalLower.quadratic
audit LocalLower.universal_bound
audit LocalLower.he_exponents

-- FlatteningBorderRank.Algebra.CapSmall
audit RealExample.capAtom
audit RealExample.capCorr
audit RealExample.capCorr_target
audit RealExample.capCorr_atom
audit RealExample.capCorr_sub
audit RealExample.capAtom_error
audit RealExample.capCorr_witness
audit RealExample.capCorr_bound
audit RealExample.gap_weight_lower
audit RealExample.gap_small_saturation

-- FlatteningBorderRank.CutCounting
audit LocalLower.RowChoice
audit LocalLower.spanning_rows
audit LocalLower.prefixSet
audit LocalLower.PrefixRanks
audit LocalLower.PrefixBounds
audit LocalLower.prefixCap
audit LocalLower.prefixCap_eq
audit LocalLower.prefixCap_iff
audit LocalLower.prefixCap_ends
audit LocalLower.prefixCap_step
audit LocalLower.residual
audit LocalLower.residual_rank
audit LocalLower.residual_step
audit LocalLower.suffixSize
audit LocalLower.suffix_step
audit LocalLower.rowCost
audit LocalLower.profileCost
audit LocalLower.rowCost_bound
audit LocalLower.profile_bound
audit LocalLower.residual_charts
audit LocalLower.profile_relation
audit LocalLower.profile_count
audit LocalLower.prefix_budget
audit LocalLower.prefix_relation
audit LocalLower.prefix_profile_count
audit LocalLower.prefix_count
audit LocalLower.counting_limit
audit LocalLower.uniform_count
audit LocalLower.eight_qubit_count

-- FlatteningBorderRank.CutComparison
audit LocalLower.fullCount
audit LocalLower.cubicCount
audit LocalLower.full_iff
audit LocalLower.cubic_iff
audit LocalLower.full_witness
audit LocalLower.full_max
audit LocalLower.full_mono
audit LocalLower.cubic_mono
audit LocalLower.dyadic_ratio
audit LocalLower.dyadic_crossover
audit LocalLower.qubit_values
audit LocalLower.crossover

-- FlatteningBorderRank.Algebra.CapAngles
audit RealExample.capCos_mean
audit RealExample.capCos_arg
audit RealExample.capCos_branch
audit RealExample.capCos_bound
audit RealExample.capCos_signed

-- FlatteningBorderRank.Algebra.CapPair
audit RealExample.pairPhase
audit RealExample.pairCost
audit RealExample.pairError
audit RealExample.pairLower
audit RealExample.pairReach_witness
audit RealExample.pairReach
audit RealExample.pairUpper
audit RealExample.pairMinimum
audit RealExample.gap_pair_symmetry

-- FlatteningBorderRank.Algebra.CapPairSlope
audit RealExample.pairSin
audit RealExample.pairHalf
audit RealExample.pairSlope
audit RealExample.pairStrict
audit RealExample.pairAngle_stationary
audit RealExample.pairWeight_stationary

-- FlatteningBorderRank.Algebra.CapPairExact
audit RealExample.pairCost_swap
audit RealExample.pairCost_equal
audit RealExample.pairWeight_max
audit RealExample.gap_pair_saturation
audit RealExample.pairGap
audit RealExample.pairGap_eq
audit RealExample.gap_pair_exact

-- FlatteningBorderRank.CutAttainment
audit LocalLower.maximal_minor
audit LocalLower.minor_condition
audit LocalLower.supported_maxima
audit LocalLower.split_weight
audit LocalLower.cubic_matching
audit LocalLower.complement_words
audit LocalLower.layer_selection
audit LocalLower.one_or_zero
audit LocalLower.cubicProfile
audit LocalLower.choose_two_room
audit LocalLower.profile_lower
audit LocalLower.profile_upper
audit LocalLower.balanced_profile
audit LocalLower.balanced_values
audit LocalLower.cubic_exact

audit Pivot.Q_nonempty
audit Pivot.sizes

audit Jet.combine_weights

-- FlatteningBorderRank.Algebra.CapPairAngle
audit RealExample.pairTangent
audit RealExample.pairRatio_antitone
audit RealExample.pairRoot_unique
audit RealExample.pairGap_upper
audit RealExample.pairGap_root
audit RealExample.gap_pair_angle

-- FlatteningBorderRank.Algebra.CapPairMatrix
audit RealExample.pairGap_matrix
audit RealExample.gap_pair_matrix

-- FlatteningBorderRank.Algebra.CapPairRigid
audit RealExample.capCos_mean_eq
audit RealExample.capCos_rigid
audit RealExample.pairSharp

-- FlatteningBorderRank.Algebra.CapPairSigns
audit RealExample.pairNormalize
audit RealExample.pairReverse
audit RealExample.pairOrient
audit RealExample.pairAligned

-- FlatteningBorderRank.Algebra.CapPairStable
audit RealExample.pairMoment
audit RealExample.pairMoment_factor
audit RealExample.pairMoment_weighted
audit RealExample.pairMoment_rotate
audit RealExample.pairStable

-- FlatteningBorderRank.Algebra.CapPairUnique
audit RealExample.pairTest
audit RealExample.pairTest_value
audit RealExample.pairTest_zero
audit RealExample.pairTest_detect
audit RealExample.pairTest_lines
audit RealExample.pairTest_weights
audit RealExample.pairUnique
audit RealExample.pairRotate_unique

-- FlatteningBorderRank.Algebra.CapPairModel
audit RealExample.pairPhase_ne
audit RealExample.pairFrame
audit RealExample.pairFrame_exists
audit RealExample.pairModel
audit RealExample.gap_pair_model
audit RealExample.gap_pair_classification
audit RealExample.gap_pair_representations
audit RealExample.gap_pair_unique

-- FlatteningBorderRank.Interpolation.Combine
audit rank_orbits_by

-- FlatteningBorderRank.Interpolation.Ordinary
audit Presentation.ordinaryComplexBy
audit Presentation.ordinaryRealBy

-- FlatteningBorderRank.CutCounting
audit LocalLower.eight_qubit_profile

-- FlatteningBorderRank.SiteBranches
audit SiteSystem.split_sharp
audit SiteSystem.split_two
audit SiteSystem.split_three
audit SiteSystem.split_dim

-- FlatteningBorderRank.HalfOrder
audit count_half
audit halfOrderK
audit halfOrderK_double
audit halfOrderK_pos
audit halfOrderK_cost
audit orderK_le_half
audit support_le_halfOrderK

-- FlatteningBorderRank.Interpolation.Reduced
audit large_pair_directions
audit pair_directions
audit pair_directions_scaled
audit scaled_budget_superadd

-- FlatteningBorderRank.HalfRank
audit Charge
audit Charge.full
audit Charge.directions
audit Charge.scaled
audit InterpolateBy
audit SiteSystem.Fits
audit SiteSystem.fits_full
audit SiteSystem.fits_step
audit SiteSystem.fits_scaled
audit SiteSystem.fits_half
audit half_order_by
audit half_order_complex
audit half_order_real

-- FlatteningBorderRank.HalfApproximation
audit HalfApproximationClaim
audit half_simultaneous_product_bounds

-- FlatteningBorderRank.Algebra.CapManyUnique
audit RealExample.manyTest_value
audit RealExample.manyTest_pick
audit RealExample.manyTest_cover
audit RealExample.manyTest_matching
audit RealExample.manyTest_lines
audit RealExample.manyTest_weights
audit RealExample.manyUnique

-- FlatteningBorderRank.Algebra.CapMovingNodes
audit RealExample.capNodeMap
audit RealExample.capNodeMap_zero
audit RealExample.capNodeMap_analytic
audit RealExample.capNodeMap_deriv
audit RealExample.capMovingNodes
audit RealExample.capNodeWeight
audit RealExample.capNodeWeight_self
audit RealExample.capNodeWeight_cont
audit RealExample.capNodeMap_swap
audit RealExample.capNodeMap_moment

-- FlatteningBorderRank.Algebra.CapMovingPowers
audit RealExample.capRay_square
audit RealExample.capPowWeight
audit RealExample.capPowWeight_entry
audit RealExample.capNodeMap_parameter
audit RealExample.capMovingPowers
audit RealExample.capMovingFactors

-- FlatteningBorderRank.Algebra.CapIdentification
audit RealExample.capMinimum_slopes
audit RealExample.capMinimum_many
audit RealExample.capMinimum_unique

-- FlatteningBorderRank.Algebra.BinaryHarmonic
audit RealExample.BinaryHarmonic
audit RealExample.harmonic_entry
audit RealExample.harmonic_T
audit RealExample.binaryHarmonic_iff

-- FlatteningBorderRank.Algebra.PronyLocal
audit RealExample.PronyData
audit RealExample.pronyMap
audit RealExample.pronyMap_analytic
audit RealExample.pronyMap_test
audit RealExample.pronyMap_kernel
audit RealExample.pronyMap_inverse

-- FlatteningBorderRank.Algebra.TripleCost
audit RealExample.tripleCost
audit RealExample.tripleMin
audit RealExample.tripleSymMin
audit RealExample.tripleCorr
audit RealExample.tripleCost_norm
audit RealExample.tripleNorm
audit RealExample.tripleCost_gap
audit RealExample.tripleMin_le
audit RealExample.tripleSymMin_le
audit RealExample.tripleMin_exists
audit RealExample.tripleSymMin_exists

-- FlatteningBorderRank.Algebra.TripleCos
audit RealExample.tripleCos

-- FlatteningBorderRank.Algebra.TripleLines
audit RealExample.tripleSeparate
audit RealExample.tripleAvoid
audit RealExample.triplePowerLines
audit RealExample.capDistinct_powers
audit RealExample.tripleShared_line

-- FlatteningBorderRank.PathPolar
audit Paths.sign
audit Paths.diff
audit Paths.diff_insert
audit Paths.diff_power
audit Paths.diff_pow_prod
audit Paths.diff_swap

-- FlatteningBorderRank.QubitDiagonal
audit LocalLower.diagonal
audit LocalLower.diagonal_rank
audit LocalLower.qubit_diagonal
audit LocalLower.diagonal_universal

-- FlatteningBorderRank.Unequal
audit Unequal.Param
audit Unequal.Factors
audit Unequal.chart
audit Unequal.full
audit Unequal.normalize
audit Unequal.relation_full
audit Unequal.relation_rank
audit Unequal.relation_border
audit Unequal.obstruction

-- FlatteningBorderRank.Algebra.TripleAngles
audit RealExample.tripleG
audit RealExample.tripleG_deriv
audit RealExample.tripleG_two
audit RealExample.tripleF
audit RealExample.tripleF_stationary
audit RealExample.tripleF_boundary
audit RealExample.tripleF_diagonal

-- FlatteningBorderRank.Algebra.TripleCut
audit RealExample.tripleDot
audit RealExample.tripleDot_comm
audit RealExample.tripleDot_self
audit RealExample.tripleDot_le
audit RealExample.tripleTest
audit RealExample.tripleCut
audit RealExample.tripleDot_sep

-- FlatteningBorderRank.Algebra.TripleWitness
audit RealExample.tripleExp
audit RealExample.tripleRay
audit RealExample.tripleRay_phase
audit RealExample.tripleRay_dot
audit RealExample.tripleTrial
audit RealExample.tripleCos_lower
audit RealExample.tripleMin_finite

-- FlatteningBorderRank.Algebra.TripleDecompose
audit RealExample.capPower_signs
audit RealExample.tripleShared_power
audit RealExample.tripleOutside
audit RealExample.tripleDecompose

-- FlatteningBorderRank.PathPacket
audit Paths.affine
audit Paths.affine_coeff
audit Paths.rays
audit Paths.rays_coeff
audit Paths.Choices
audit Paths.coeffFn
audit Paths.coeffFn_insert

-- FlatteningBorderRank.Algebra.TripleMean
audit RealExample.tripleR
audit RealExample.tripleM
audit RealExample.tripleM_min
audit RealExample.tripleM_one
audit RealExample.tripleM_diag
audit RealExample.tripleM_mono
audit RealExample.tripleM_numeric

-- FlatteningBorderRank.Algebra.TripleSlot
audit RealExample.tripleDot_union
audit RealExample.tripleSingleton
audit RealExample.tripleSlot

-- FlatteningBorderRank.Algebra.PronyChart
audit RealExample.PronyParam
audit RealExample.pronyTail
audit RealExample.pronyInsert
audit RealExample.pronyInsert_analytic
audit RealExample.pronyTail_analytic
audit RealExample.pronyInsert_eq
audit RealExample.pronyTail_eq
audit RealExample.pronySum
audit RealExample.pronySum_eq
audit RealExample.pronyMap_equiv
audit RealExample.pronyChart

-- FlatteningBorderRank.PathChains
audit Paths.Lowers
audit Paths.Chains
audit Paths.Chains.step
audit Paths.Lowers.chains_aux
audit Paths.Lowers.chains

-- FlatteningBorderRank.Algebra.TripleGram
audit RealExample.tripleGram
audit RealExample.tripleAlong
audit RealExample.tripleGram_lower
audit RealExample.tripleGram_signed
audit RealExample.tripleNorm_signed

-- FlatteningBorderRank.Algebra.TripleMLimit
audit RealExample.tripleBeta
audit RealExample.tripleInfinity
audit RealExample.tripleBeta_cube
audit RealExample.tripleInfinity_bound
audit RealExample.tripleQuartic
audit RealExample.tripleMean_error
audit RealExample.tripleM_close
audit RealExample.tripleM_limit

-- FlatteningBorderRank.Algebra.TriplePhase
audit RealExample.tripleSlope
audit RealExample.triplePhase_one
audit RealExample.triplePhase

-- FlatteningBorderRank.Algebra.PronyFactors
audit RealExample.PronyRep
audit RealExample.pronyRep
audit RealExample.pronyRep_cont
audit RealExample.pronyLocal
audit RealExample.pronyLocal_rep
audit RealExample.pronySlope
audit RealExample.pronySlope_left
audit RealExample.pronySlope_right
audit RealExample.pronyBack
audit RealExample.pronyBack_rep
audit RealExample.pronyRay_pos
audit RealExample.pronyBack_cont
audit RealExample.pronyLand

-- FlatteningBorderRank.PathPieces
audit Paths.Prices
audit Paths.Packet
audit Paths.Product
audit Paths.Appendable
audit Paths.packet_append
audit Paths.product_append
audit Paths.Pieces
audit Paths.Pieces.congr
audit Paths.Pieces.sum
audit Paths.Pieces.sum_const
audit Paths.Pieces.lift

-- FlatteningBorderRank.Algebra.TriplePenalty
audit RealExample.tripleTriangle
audit RealExample.tripleAtom
audit RealExample.tripleWeight_le
audit RealExample.tripleRestore
audit RealExample.triplePenalty
audit RealExample.tripleSymMin_finite

-- FlatteningBorderRank.Algebra.TripleProjection
audit RealExample.tripleVector
audit RealExample.tripleAngle
audit RealExample.tripleProj_formula
audit RealExample.tripleCauchy
audit RealExample.tripleProjection

-- FlatteningBorderRank.Algebra.PronyDimension
audit RealExample.capMinimum_dimension

-- FlatteningBorderRank.PathShift
audit Paths.Pieces.shift_left
audit Paths.Pieces.shift_right

-- FlatteningBorderRank.PathTriangle
audit Paths.Cross
audit Paths.word
audit Paths.group
audit Paths.Chains.pieces
audit Paths.polar
audit Paths.polar_eq
audit Paths.word_powerset
audit Paths.total
audit Paths.triangular

-- FlatteningBorderRank.Algebra.TripleBreak
audit RealExample.tripleGap_diff
audit RealExample.gap_three_break
audit RealExample.tripleCorr_eq
audit RealExample.tripleSymmetric_cost
audit RealExample.tripleAsymmetric
audit RealExample.gap_three_asymmetric
audit RealExample.tripleThreshold
audit RealExample.tripleThreshold_min

-- FlatteningBorderRank.Algebra.TripleTrial
audit RealExample.tripleFeasible
audit RealExample.tripleV
audit RealExample.tripleS
audit RealExample.tripleH
audit RealExample.tripleS_le
audit RealExample.triplePhase_sum
audit RealExample.tripleExtract

-- FlatteningBorderRank.PathCount
audit Paths.paths
audit Paths.paths_eq
audit Paths.paths_succ
audit Paths.paths_ge
audit Paths.paths_mono
audit Paths.paths_add
audit Paths.FitsSplit
audit Paths.paths_split
audit Paths.FitsSplit.mul
audit Paths.total_paths
audit Paths.liftPrice
audit Paths.weighted
audit Paths.total_lift_le
audit Paths.weighted_le
audit Paths.weighted_bound
audit Paths.weighted_small
audit Paths.weighted_split
audit Paths.price_growth
audit Paths.real_cost

-- FlatteningBorderRank.PathFlag
audit Paths.Stable
audit Paths.Away
audit Paths.LocalAt
audit Paths.maximal_space
audit Paths.LocalAt.singular_add
audit Paths.cyclic
audit Paths.site_drop
audit Paths.family_drop
audit Paths.flag_exists
audit Paths.local_triangular

-- FlatteningBorderRank.Algebra.TripleSymLinear
audit RealExample.tripleSym_mass
audit RealExample.tripleSym_floor
audit RealExample.tripleSym_trial
audit RealExample.tripleSym_upper
audit RealExample.tripleSymLinear

-- FlatteningBorderRank.Algebra.TripleSpread
audit RealExample.tripleScalar
audit RealExample.tripleKernel
audit RealExample.tripleSpread
audit RealExample.tripleSpread_limit
audit RealExample.tripleFactor
audit RealExample.tripleFactor_prod
audit RealExample.tripleFactor_dot
audit RealExample.tripleFactor_scalar
audit RealExample.tripleSpread_le

-- FlatteningBorderRank.PathBounds
audit pathK
audit pathOrderK

-- FlatteningBorderRank.PathSplit
audit Paths.Cross.mono
audit Paths.word_step
audit Paths.block
audit Paths.proj_comm
audit Paths.Respects
audit Paths.block_cross
audit Paths.block_word
audit Paths.block_diag
audit Paths.blocks
audit Paths.fitting_split

-- FlatteningBorderRank.Algebra.TripleSymLimit
audit RealExample.tripleRounded
audit RealExample.tripleGauss
audit RealExample.tripleSym_range
audit RealExample.tripleSym_limit_limsup
audit RealExample.tripleSym_limit_edge
audit RealExample.tripleSym_limit

-- FlatteningBorderRank.Algebra.TripleLinear
audit RealExample.tripleH_le
audit RealExample.tripleH_bound
audit RealExample.tripleLower
audit RealExample.tripleLower_eventually
audit RealExample.tripleLinear

-- FlatteningBorderRank.PathCompare
audit pathK_formula
audit pathK_binary
audit pathK_ratio
audit pathOrderK_ratio
audit path_ratio_step
audit path_count_improves
audit path_binary_improves
audit pathK_compare
audit pathOrderK_compare
audit pathOrderK_two
audit pathOrderK_direct
audit pathOrderK_small
audit pathK_direct
audit pathK_values
audit pathK_32

-- FlatteningBorderRank.PathMatrix
audit Paths.matrix_induction
audit Paths.packet_matrix
audit Paths.complex_matrix
audit Paths.weighted_matrix

-- FlatteningBorderRank.Algebra.TripleOrder
audit RealExample.tripleTranslate
audit RealExample.tripleMove
audit RealExample.tripleOrder
audit RealExample.tripleChord
audit RealExample.tripleS_chord

-- FlatteningBorderRank.Algebra.TripleRange
audit RealExample.tripleMin_uniform
audit RealExample.tripleStrict
audit RealExample.tripleRange
audit RealExample.tripleThreshold_bound

-- FlatteningBorderRank.PathExact
audit Paths.Via
audit Paths.Samples
audit Paths.Samples.pieces
audit Paths.direction
audit Paths.direction_exact
audit Paths.direction_real
audit Paths.coeffFn_directions
audit Paths.Pieces.exact
audit Paths.exactDirections
audit Paths.coeffFn_exact
audit Paths.Pieces.real_samples

-- FlatteningBorderRank.PathLimit
audit Paths.rays_limit
audit Paths.rays_pieces
audit Paths.Pieces.limit

-- FlatteningBorderRank.PathRoot
audit Paths.Away.poly
audit Paths.Away.correct
audit Paths.singular_factor
audit Paths.complex_structure

-- FlatteningBorderRank.Algebra.TripleSteiner
audit RealExample.tripleS_center
audit RealExample.tripleSteiner_side
audit RealExample.tripleSteiner_point
audit RealExample.tripleS_steiner

-- FlatteningBorderRank.PathEnds
audit Paths.rank_product
audit Paths.rank_one_end
audit Paths.read
audit Paths.Pieces.rank
audit Paths.Pieces.border

-- FlatteningBorderRank.PathReal
audit Paths.complexModule
audit Paths.Pieces.realify
audit Paths.word_same
audit Paths.real_from_complex
audit Paths.real_matrix

-- FlatteningBorderRank.Algebra.TripleLine
audit RealExample.tripleSin
audit RealExample.tripleSinc
audit RealExample.tripleLine
audit RealExample.tripleLine_dist
audit RealExample.tripleS_line
audit RealExample.tripleS_short
audit RealExample.tripleS_long

-- FlatteningBorderRank.PathPivot
audit Pivot.path_ends
audit path_reduction

-- FlatteningBorderRank.Algebra.TriplePeak
audit RealExample.tripleRatio
audit RealExample.tripleCritical
audit RealExample.triplePeak
audit RealExample.tripleCritical_test
audit RealExample.tripleCritical_pos
audit RealExample.tripleRatio_bound
audit RealExample.tripleEquilateral
audit RealExample.tripleCritical_attained

-- FlatteningBorderRank.PathRanks
audit pathAtK
audit pathAtK_le
audit pathAtK_cost
audit pathOrderK_cost
audit path_ordinary
audit path_border
audit path_complex
audit path_real

-- FlatteningBorderRank.Algebra.TripleShort
audit RealExample.tripleShort_core
audit RealExample.tripleShort_cross
audit RealExample.tripleShort_far
audit RealExample.tripleS_small
audit RealExample.tripleShort

-- FlatteningBorderRank.PathApproximation
audit PathApproximationClaim
audit path_simultaneous_product_bounds

-- FlatteningBorderRank.Algebra.TripleCritical
audit RealExample.tripleWide
audit RealExample.tripleLong
audit RealExample.tripleCritical_bound
audit RealExample.tripleH_lt_iff
audit RealExample.tripleH_eq_iff

-- FlatteningBorderRank.Algebra.TripleFrontier
audit RealExample.gap_three_uniform
audit RealExample.tripleSym_asymptotic

-- FlatteningBorderRank.Algebra.TripleSublinear
audit RealExample.tripleTriangle_cos
audit RealExample.tripleEnvelope
audit RealExample.tripleEnvelope_max
audit RealExample.tripleNear
audit RealExample.tripleSublinear

-- FlatteningBorderRank.Algebra.TripleDecimal
audit RealExample.tripleSample
audit RealExample.tripleTangent
audit RealExample.tripleDecimal

-- FlatteningBorderRank.Algebra.CapZero
audit RealExample.zeroCap_weights
audit RealExample.zeroCap_tensor
audit RealExample.zeroCap_gap
audit RealExample.zeroCap_minimum
audit RealExample.zeroCap_values

-- Further lower bounds from FlatteningBorderRank.CutComparison
audit LocalLower.cubic_vs_diagonal
audit LocalLower.full_vs_diagonal
audit LocalLower.cubic_vs_both
audit LocalLower.crossover_values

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
