import MathPapers.Combinatorics.CauchyDavenport
import MathPapers.Combinatorics.RestrictedSums
import MathPapers.Combinatorics.DistinctSums
import MathPapers.Combinatorics.ErdosHeilbronn
import MathPapers.Combinatorics.GeneralRestrictedSums
import MathPapers.Combinatorics.FixedCardinalitySums
import MathPapers.Combinatorics.ProductRestrictedSums
import MathPapers.Combinatorics.GreedySharpness
import MathPapers.Combinatorics.ProductSharpness
import MathPapers.Combinatorics.VectorSpaceSums
import MathPapers.Combinatorics.DigitInitialSegments
import Lean.Util.CollectAxioms

/-!
Build-time audit of the elaborated proof, separate from the mathematical library.
Reuse Lean's axiom collector's visited set to follow proof and type dependencies,
including opaque theorems. No declaration in this file is used as a proof oracle.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let required := `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero
  for modName in env.header.moduleNames do
    if modName.toString.startsWith "Mathlib.Combinatorics.Additive." then
      throwError "Unexpected additive-combinatorics import: {modName}"
  let fullBinaryRoots := #[
    `MathPapers.Combinatorics.AlonErdosHeilbronn.erdos_heilbronn,
    `MathPapers.Combinatorics.AlonErdosHeilbronn.theorem_4_3]
  let saturatedRoots := #[`MathPapers.Combinatorics.AlonErdosHeilbronn.saturated_eq_univ] ++
    fullBinaryRoots
  let binaryRoots := #[`MathPapers.Combinatorics.AlonErdosHeilbronn.bound_of_small_card] ++
    saturatedRoots
  let fullFixedRoots := #[
    `MathPapers.Combinatorics.AlonFixed.fixed_cardinality_bound,
    `MathPapers.Combinatorics.AlonFixed.theorem_4_6,
    `MathPapers.Combinatorics.AlonFixed.fixed_cardinality_bound_nat,
    `MathPapers.Combinatorics.AlonFixed.saturated_eq_univ]
  let fixedRoots := #[`MathPapers.Combinatorics.AlonFixed.bound_of_le_card] ++ fullFixedRoots
  let progressionRoot := `MathPapers.Combinatorics.AlonProductSharp.progression_exact
  let criticalProductRoot := `MathPapers.Combinatorics.AlonProductSharp.critical_pair
  let allProductSizesRoot := `MathPapers.Combinatorics.AlonProductSharp.exists_extremal_pair
  let productRangeRoot := `MathPapers.Combinatorics.AlonProductSharp.proposition_4_7_sharp_iff
  let degenerateRoot := `MathPapers.Combinatorics.AlonProductSharp.endpoint_step_degenerates
  let missingSumRoot := `MathPapers.Combinatorics.AlonProductSharp.missing_inverse_sum
  let smallPrimeRoot := `MathPapers.Combinatorics.AlonProductSharp.small_prime_critical
  let singletonRoot := `MathPapers.Combinatorics.AlonProductSharp.singleton_minimum
  let productAttainmentRoots := #[progressionRoot, criticalProductRoot, allProductSizesRoot, productRangeRoot]
  let productElementaryRoots := #[degenerateRoot, missingSumRoot, smallPrimeRoot, singletonRoot]
  let fullProductRoots := #[
    `MathPapers.Combinatorics.AlonProduct.product_restricted_sum_bound,
    `MathPapers.Combinatorics.AlonProduct.proposition_4_7] ++ productAttainmentRoots
  let productSaturatedRoots := #[`MathPapers.Combinatorics.AlonProduct.saturated_eq_univ] ++
    fullProductRoots
  let productRoots := #[`MathPapers.Combinatorics.AlonProduct.polynomial_bound,
    `MathPapers.Combinatorics.AlonProduct.bound_of_small_cards] ++ productSaturatedRoots
  let productCoefficientRoots := #[`MathPapers.Combinatorics.AlonProduct.productRestriction_coeff]
  let sharpRoots := #[`MathPapers.Combinatorics.AlonSharp.initial_exact,
    `MathPapers.Combinatorics.AlonSharp.theorem_4_5_sharp,
    `MathPapers.Combinatorics.AlonSharp.unsaturated_interval,
    `MathPapers.Combinatorics.AlonSharp.saturated_univ]
  let upperRoot := `MathPapers.Combinatorics.AlonSharp.initial_upper_bound
  let emptyRoot := `MathPapers.Combinatorics.AlonSharp.infeasible_empty
  let greedyRoots := #[
    `MathPapers.Combinatorics.AlonGeneral.greedy_sum_bound,
    `MathPapers.Combinatorics.AlonGeneral.theorem_4_5] ++ fixedRoots ++ sharpRoots
  let generalSaturatedRoots := #[
    `MathPapers.Combinatorics.AlonGeneral.saturated_eq_univ_of_profile,
    `MathPapers.Combinatorics.AlonGeneral.bound_of_profile] ++ greedyRoots
  let generalRoots := #[`MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile] ++
    generalSaturatedRoots
  let distinctRoots := #[
    `MathPapers.Combinatorics.AlonDistinct.distinct_sum_card_lower_bound,
    `MathPapers.Combinatorics.AlonDistinct.proposition_4_2] ++ binaryRoots ++ generalRoots
  let coefficientRoots := #[
    `MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_identity,
    `MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_formula]
  let restrictedRoots := #[
    `MathPapers.Combinatorics.AlonRestricted.restricted_sum_card_lower_bound,
    `MathPapers.Combinatorics.AlonRestricted.theorem_4_1] ++ distinctRoots ++ productRoots
  let signedIndexRoot := `MathPapers.Combinatorics.AlonHopfStiefel.condition_iff_integer_indices
  let betaRoot := `MathPapers.Combinatorics.AlonHopfStiefel.beta_isLeast_positive
  let hopfCoeffRoot := `MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff_ne_zero
  let hopfFieldRoot := `MathPapers.Combinatorics.AlonHopfStiefel.field_sum_bound
  let fieldModelRoot := `MathPapers.Combinatorics.AlonVector.finite_field_model
  let finiteVectorRoot := `MathPapers.Combinatorics.AlonVector.finite_dimensional_bound
  let arbitraryVectorRoot := `MathPapers.Combinatorics.AlonVector.vector_space_sum_bound
  let vectorPaperRoot := `MathPapers.Combinatorics.AlonVector.theorem_5_1
  let digitNoCarry := `MathPapers.Combinatorics.AlonDigit.no_carry_iff
  let digitUpper := `MathPapers.Combinatorics.AlonDigit.sum_subset_initial
  let digitLower := `MathPapers.Combinatorics.AlonDigit.initial_subset_sum
  let digitExact := `MathPapers.Combinatorics.AlonDigit.initial_add_initial
  let digitCapacity := `MathPapers.Combinatorics.AlonDigit.beta_le_capacity
  let digitSizes := `MathPapers.Combinatorics.AlonDigit.initial_attainment
  let digitFeasible := `MathPapers.Combinatorics.AlonDigit.feasible_iff
  let digitAll := `MathPapers.Combinatorics.AlonDigit.sharp_for_all_sizes
  let digitEmbed := `MathPapers.Combinatorics.AlonDigit.embedded_attainment
  let digitMinimum := `MathPapers.Combinatorics.AlonDigit.minimum_for_inputs
  let digitArithmeticRoots := #[digitNoCarry, digitUpper, digitLower, digitExact, digitCapacity,
    digitSizes, digitFeasible, digitAll, digitEmbed]
  let spanRoots := #[arbitraryVectorRoot, vectorPaperRoot, digitMinimum]
  let finiteVectorRoots := #[finiteVectorRoot] ++ spanRoots
  let vectorPolynomialRoots := #[hopfFieldRoot] ++ finiteVectorRoots
  let vectorElementaryRoots := #[signedIndexRoot, betaRoot, hopfCoeffRoot, fieldModelRoot]
  let forbiddenFragments := #["cauchy_davenport", "restricted_sum", "sumset", "erdos_heilbronn"]
  for root in #[`MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial,
      `MathPapers.Combinatorics.cauchy_davenport] ++ restrictedRoots ++ coefficientRoots ++
        productCoefficientRoots ++ #[upperRoot, emptyRoot] ++ productElementaryRoots ++
        vectorPolynomialRoots ++ vectorElementaryRoots ++ digitArithmeticRoots do
    let (_, result) := ((CollectAxioms.collect root).run env).run {}
    let independent := root == upperRoot || root == emptyRoot
    unless digitArithmeticRoots.contains root || vectorElementaryRoots.contains root || independent || productElementaryRoots.contains root || coefficientRoots.contains root || productCoefficientRoots.contains root ||
        result.visited.contains required do
      throwError "{root} does not depend on the Combinatorial Nullstellensatz"
    for dep in result.visited.toList do
      unless dep.toString.startsWith "MathPapers." do
        for fragment in forbiddenFragments do
          if (dep.toString.splitOn fragment).length > 1 then
            throwError "Forbidden existing sumset theorem in proof dependency: {dep}"
      if vectorPolynomialRoots.contains root || vectorElementaryRoots.contains root || digitArithmeticRoots.contains root then
        if dep == `MathPapers.Combinatorics.Alon.cauchy_davenport_polynomial ||
            dep == `MathPapers.Combinatorics.cauchy_davenport ||
            dep == `MathPapers.Combinatorics.Alon.dense_sumset_eq_univ ||
            #["AlonRestricted", "AlonDistinct", "AlonGeneral", "AlonErdosHeilbronn", "AlonFixed",
              "AlonProduct", "AlonProductSharp", "AlonSharp"].any (fun ns =>
                dep.toString.startsWith ("MathPapers.Combinatorics." ++ ns ++ ".")) then
          throwError "Theorem 5.1 uses an earlier local sumset bound: {dep}"
      if restrictedRoots.contains root &&
          (dep.toString.startsWith "MathPapers.Combinatorics.Alon." ||
           dep.toString.startsWith "MathPapers.Combinatorics.cauchy_davenport") then
        throwError "Theorem 4.1 must not use the earlier Cauchy-Davenport proof: {dep}"
      if productRoots.contains root || productCoefficientRoots.contains root then
        for forbiddenPrefix in #["MathPapers.Combinatorics.AlonDistinct.",
            "MathPapers.Combinatorics.AlonErdosHeilbronn.",
            "MathPapers.Combinatorics.AlonGeneral.", "MathPapers.Combinatorics.AlonFixed."] do
          if dep.toString.startsWith forbiddenPrefix then
            throwError "Proposition 4.7 must use Theorem 4.1 directly, not another local sumset bound: {dep}"
    if independent && result.visited.contains required then
      throwError "Sharpness upper and empty bounds must be independent of the polynomial lower bound"
    if independent || sharpRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonSharp.sorted_profile,
          `MathPapers.Combinatorics.AlonGeneral.le_greedySizes] do
        unless result.visited.contains helper do
          throwError "Sharpness proof omits descending rearrangement: {helper}"
    if root == upperRoot || sharpRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonSharp.lift_sum_bounds,
          `MathPapers.Combinatorics.AlonSharp.sums_subset_interval] do
        unless result.visited.contains helper do
          throwError "Sharpness proof omits the integer interval: {helper}"
    if sharpRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonGeneral.theorem_4_5,
          `MathPapers.Combinatorics.AlonSharp.card_initial, upperRoot] do
        unless result.visited.contains helper do
          throwError "Sharpness proof omits a matching cardinality bound: {helper}"
    if restrictedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonRestricted.exists_covering_list,
          `MathPapers.Combinatorics.AlonRestricted.shiftedProduct_top_coeff,
          `MathPapers.Combinatorics.AlonRestricted.restricted_product_eval_zero] do
        unless result.visited.contains helper do
          throwError "Restricted-sum proof does not reach its polynomial helper: {helper}"
    if distinctRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonRestricted.theorem_4_1,
          `MathPapers.Combinatorics.AlonVandermonde.vandermonde_coeff_formula,
          `MathPapers.Combinatorics.AlonVandermonde.vandermondePolynomial_eval_ne_zero] do
        unless result.visited.contains helper do
          throwError "Proposition 4.2 does not reach its required helper: {helper}"
    if coefficientRoots.contains root || distinctRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonVandermonde.scaled_monomial_coeff,
          `MathPapers.Combinatorics.AlonVandermonde.falling_factorial_det] do
        unless result.visited.contains helper do
          throwError "Vandermonde coefficient proof does not reach its required helper: {helper}"
    if binaryRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonDistinct.proposition_4_2,
          `MathPapers.Combinatorics.AlonErdosHeilbronn.two_set_bound,
          `MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_erase_right] do
        unless result.visited.contains helper do
          throwError "Theorem 4.3 does not reach its required binary reduction: {helper}"
    if saturatedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonErdosHeilbronn.exists_saturating_subset,
          `MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_mono,
          `MathPapers.Combinatorics.AlonErdosHeilbronn.bound_of_small_card] do
        unless result.visited.contains helper do
          throwError "Theorem 4.3 does not reach its saturation helper: {helper}"
    if fullBinaryRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonErdosHeilbronn.saturated_eq_univ,
          `MathPapers.Combinatorics.AlonErdosHeilbronn.restrictedPairSums_self_of_card_le_one] do
        unless result.visited.contains helper do
          throwError "Theorem 4.3 does not reach its boundary helper: {helper}"
    if generalRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonDistinct.proposition_4_2,
          `MathPapers.Combinatorics.AlonGeneral.exists_subfamily_card,
          `MathPapers.Combinatorics.AlonGeneral.distinctSums_mono] do
        unless result.visited.contains helper do
          throwError "Theorem 4.5 does not reach its family reduction helper: {helper}"
    if generalSaturatedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonGeneral.exists_decrement,
          `MathPapers.Combinatorics.AlonGeneral.exists_profile_sum,
          `MathPapers.Combinatorics.AlonGeneral.staircase_sum_le,
          `MathPapers.Combinatorics.AlonGeneral.bound_of_small_profile] do
        unless result.visited.contains helper do
          throwError "Theorem 4.5 does not reach its profile shrinking helper: {helper}"
    if greedyRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonGeneral.greedySizes_succ,
          `MathPapers.Combinatorics.AlonGeneral.greedySizes_strictAnti,
          `MathPapers.Combinatorics.AlonGeneral.greedySizes_pos,
          `MathPapers.Combinatorics.AlonGeneral.greedySizes_le] do
        unless result.visited.contains helper do
          throwError "Theorem 4.5 does not reach its greedy profile helper: {helper}"
    if fixedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonGeneral.theorem_4_5,
          `MathPapers.Combinatorics.AlonFixed.greedySizes_const,
          `MathPapers.Combinatorics.AlonFixed.greedySizes_const_last_pos,
          `MathPapers.Combinatorics.AlonFixed.sum_greedySizes_const,
          `MathPapers.Combinatorics.AlonFixed.adjacent_choose_sum,
          `MathPapers.Combinatorics.AlonFixed.greedy_bound_identity,
          `MathPapers.Combinatorics.AlonFixed.distinctSumsOfCard_zero] do
        unless result.visited.contains helper do
          throwError "Theorem 4.6 does not reach its constant-family specialization: {helper}"
    if fullFixedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonFixed.distinctSumsOfCard_eq_empty_of_card_lt,
          `MathPapers.Combinatorics.AlonFixed.mem_distinctSumsOfCard_iff_subset,
          `MathPapers.Combinatorics.AlonFixed.bound_nonpos_of_card_lt] do
        unless result.visited.contains helper do
          throwError "Theorem 4.6 does not reach its selection-size boundary helper: {helper}"
    if productRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonRestricted.theorem_4_1,
          `MathPapers.Combinatorics.AlonProduct.productRestriction_totalDegree,
          `MathPapers.Combinatorics.AlonProduct.productRestriction_coeff_ne_zero,
          `MathPapers.Combinatorics.AlonProduct.binomial_ne_zero] do
        unless result.visited.contains helper do
          throwError "Proposition 4.7 does not reach its restriction-polynomial helper: {helper}"
    if productRoots.contains root || productCoefficientRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonProduct.productRestriction_coeff,
          `MathPapers.Combinatorics.AlonProduct.linearSum_power_degree_le,
          `MathPapers.Combinatorics.AlonVandermonde.linearSum_pow_coeff,
          `MvPolynomial.coeff_mul_X, `MvPolynomial.coeff_eq_zero_of_totalDegree_lt] do
        unless result.visited.contains helper do
          throwError "Proposition 4.7 does not reach its coefficient extraction helper: {helper}"
    if productSaturatedRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonProduct.exists_saturating_right_subset,
          `MathPapers.Combinatorics.AlonProduct.productRestrictedSums_mono,
          `MathPapers.Combinatorics.AlonProduct.bound_of_small_cards] do
        unless result.visited.contains helper do
          throwError "Proposition 4.7 does not reach its saturation helper: {helper}"
    if fullProductRoots.contains root then
      for helper in #[`MathPapers.Combinatorics.AlonProduct.bound_of_small_side,
          `MathPapers.Combinatorics.AlonProduct.right_card_sub_one_le,
          `MathPapers.Combinatorics.AlonProduct.saturated_eq_univ] do
        unless result.visited.contains helper do
          throwError "Proposition 4.7 does not reach its small-side boundary helper: {helper}"
    if productElementaryRoots.contains root && result.visited.contains required then
      throwError "Elementary product-sharpness argument depends on the polynomial lower bound"
    for (applies, reason, helpers) in #[
        (productAttainmentRoots.contains root, "local polynomial lower bound",
          #[`MathPapers.Combinatorics.AlonProduct.proposition_4_7,
            `MathPapers.Combinatorics.AlonProductSharp.card_progression]),
        (root == progressionRoot, "progression endpoint exclusion",
          #[`MathPapers.Combinatorics.AlonProductSharp.progression_subset]),
        (root == criticalProductRoot, "critical reflected complement",
          #[missingSumRoot, `MathPapers.Combinatorics.AlonProductSharp.card_reflectedRight,
            `MathPapers.Combinatorics.AlonProductSharp.two_inverse_pair]),
        (root == allProductSizesRoot || root == productRangeRoot, "all three size ranges",
          #[progressionRoot, criticalProductRoot, `MathPapers.Combinatorics.AlonProductSharp.endpoint_step,
            `MathPapers.Combinatorics.AlonProduct.saturated_eq_univ]),
        (root == productRangeRoot, "necessity of size exceptions",
          #[smallPrimeRoot, singletonRoot, `MathPapers.Combinatorics.AlonProductSharp.singleton_minimum_right]),
        (root == smallPrimeRoot, "two finite field checks",
          #[`MathPapers.Combinatorics.AlonProductSharp.critical_two_all_sums,
            `MathPapers.Combinatorics.AlonProductSharp.critical_three_all_sums]),
        (root == singletonRoot, "singleton bound and witness",
          #[`MathPapers.Combinatorics.AlonProduct.right_card_sub_one_le,
            `MathPapers.Combinatorics.AlonProductSharp.card_progression]),
        (root == degenerateRoot, "nonzero endpoint coefficients",
          #[`MathPapers.Combinatorics.AlonProductSharp.cast_ne_zero]),
        (root == missingSumRoot, "reflected inverse obstruction",
          #[`MathPapers.Combinatorics.AlonProductSharp.reflectedRight,
            `MathPapers.Combinatorics.AlonProduct.mem_productRestrictedSums])] do
      if applies then
        for helper in helpers do
          unless result.visited.contains helper do
            throwError "Product sharpness omits {reason}: {helper}"
    if vectorElementaryRoots.contains root && result.visited.contains required then
      throwError "Elementary Hopf-Stiefel lemma unexpectedly uses the Nullstellensatz"
    for (applies, reason, helpers) in #[
        (root == signedIndexRoot, "integer endpoints",
          #[`MathPapers.Combinatorics.AlonHopfStiefel.condition_iff_eq_eight, `Nat.choose_eq_zero_of_lt]),
        (root == betaRoot, "least positive degree",
          #[`MathPapers.Combinatorics.AlonHopfStiefel.max_le_beta,
            `MathPapers.Combinatorics.AlonHopfStiefel.beta_spec,
            `MathPapers.Combinatorics.AlonHopfStiefel.beta_le_of_condition]),
        (root == hopfCoeffRoot || vectorPolynomialRoots.contains root, "binomial coefficient in characteristic p",
          #[`MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff,
            `MathPapers.Combinatorics.Alon.sumPolynomial_top_coeff, `Nat.choose_symm, `CharP.cast_eq_zero_iff]),
        (vectorPolynomialRoots.contains root, "grid contradiction",
          #[`MathPapers.Combinatorics.AlonHopfStiefel.witness_of_lt_beta,
            `MathPapers.Combinatorics.AlonHopfStiefel.grid_top_coeff_ne_zero,
            `MathPapers.Combinatorics.Alon.sumPolynomial_totalDegree_le,
            `MathPapers.Combinatorics.Alon.sumPolynomial_eval_zero]),
        (root == fieldModelRoot || finiteVectorRoots.contains root, "finite field identification",
          #[`GaloisField.finrank, `LinearEquiv.ofFinrankEq, `Module.finrank_zero_iff]),
        (finiteVectorRoots.contains root, "transport into the field",
          #[fieldModelRoot, hopfFieldRoot, `MathPapers.Combinatorics.AlonVector.transport_bound]),
        (spanRoots.contains root, "finite span reduction",
          #[finiteVectorRoot, `FiniteDimensional.span_finset, `MathPapers.Combinatorics.AlonVector.lift_finset])] do
      if applies then
        for helper in helpers do
          unless result.visited.contains helper do
            throwError "Theorem 5.1 omits {reason}: {helper}"
    if digitArithmeticRoots.contains root &&
        (result.visited.contains required || result.visited.contains arbitraryVectorRoot ||
          result.visited.contains hopfFieldRoot || result.visited.contains finiteVectorRoot) then
      throwError "Digit construction unexpectedly uses a polynomial sumset bound"
    for (applies, reason, helpers) in #[
        (root == digitNoCarry, "both directions of Lucas's criterion",
          #[`MathPapers.Combinatorics.AlonDigit.strip_no_carry, `MathPapers.Combinatorics.AlonDigit.append_no_carry, `Choose.choose_modEq_choose_mod_mul_choose_div_nat]),
        (root == digitUpper, "upper inclusion via a bounded no-carry split",
          #[`MathPapers.Combinatorics.AlonDigit.split_value_add, `MathPapers.Combinatorics.AlonDigit.append_no_carry, `MathPapers.Combinatorics.AlonDigit.condition_of_beta_le, `MathPapers.Combinatorics.AlonDigit.condition_succ,
            `MathPapers.Combinatorics.AlonDigit.digits_value, `MathPapers.Combinatorics.AlonDigit.value_digits]),
        (root == digitLower, "summands for every target index",
          #[`MathPapers.Combinatorics.AlonHopfStiefel.witness_of_lt_beta, `MathPapers.Combinatorics.AlonDigit.digits_add_of_no_carry, `MathPapers.Combinatorics.AlonDigit.strip_no_carry]),
        (root == digitExact, "both set inclusions", #[`MathPapers.Combinatorics.AlonDigit.sum_subset_initial, `MathPapers.Combinatorics.AlonDigit.initial_subset_sum]),
        (root == digitCapacity, "next digit capacity obstruction",
          #[`MathPapers.Combinatorics.AlonDigit.digits_apply, `MathPapers.Combinatorics.AlonDigit.digits_add_of_no_carry, `MathPapers.Combinatorics.AlonHopfStiefel.witness_of_lt_beta]),
        (#[digitSizes, digitFeasible, digitAll, digitEmbed].contains root, "exact cardinalities and target segment",
          #[`MathPapers.Combinatorics.AlonDigit.card_initial, `MathPapers.Combinatorics.AlonDigit.beta_le_capacity, `MathPapers.Combinatorics.AlonDigit.initial_add_initial]),
        (root == digitAll, "feasible dimension", #[`MathPapers.Combinatorics.AlonDigit.feasible_iff]),
        (root == digitMinimum, "attainment in the original ambient space",
          #[`MathPapers.Combinatorics.AlonDigit.coordinates_for_inputs, `MathPapers.Combinatorics.AlonDigit.embedded_attainment, `MathPapers.Combinatorics.AlonDigit.minimum_in_space, arbitraryVectorRoot])] do
      if applies then
        for helper in helpers do
          unless result.visited.contains helper do
            throwError "Digit sharpness omits {reason}: {helper}"
    logInfo m!"ALON_DEPENDENCY_OK {root}: {result.visited.toList.length} declarations; required route dependencies reached; no existing sumset theorem or additive-combinatorics module."
