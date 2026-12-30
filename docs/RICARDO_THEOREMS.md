# Ricardian theorem inventory

This inventory lists the 198 audited research theorem declarations in release candidate v0.2.0.

The numbering is a documentation index, not a count of independent mathematical discoveries.

## ComparativeAdvantage.Ricardian

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian.lean)

| Index | Declaration |
|---:|---|
| 001 | `comparativeAdvantage_equiv` |
| 002 | `reciprocalComparativeAdvantage` |
| 003 | `existsMutuallyBeneficialTermsOfTrade` |
| 004 | `comparativeAdvantage_of_exists_termsOfTrade` |
| 005 | `comparativeAdvantage_iff_exists_termsOfTrade` |
| 006 | `countryLevelGainsFromExchange` |
| 007 | `noMutuallyBeneficialTermsOfTrade_of_equalOpportunityCosts` |

## ComparativeAdvantage.Ricardian.ExchangeGains

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/ExchangeGains.lean)

| Index | Declaration |
|---:|---|
| 008 | `termsOfTrade_of_countryLevelGainsFromExchange` |
| 009 | `termsOfTrade_iff_countryLevelGainsFromExchange` |
| 010 | `comparativeAdvantage_iff_exists_countryLevelGainsFromExchange` |

## ComparativeAdvantage.Ricardian.BoundaryConditions

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/BoundaryConditions.lean)

| Index | Declaration |
|---:|---|
| 011 | `strictImportGainA_iff` |
| 012 | `strictImportGainB_iff` |
| 013 | `weakImportGainA_iff` |
| 014 | `weakImportGainB_iff` |
| 015 | `strictImportGainA_iff_minimal` |
| 016 | `weakImportGainA_iff_minimal` |
| 017 | `weakMutualImportGains_iff` |
| 018 | `weakComparativeAdvantage_iff_exists_gains` |
| 019 | `weakMutualImportGains_iff_eq_of_equalCosts` |
| 020 | `noWeakMutualImportGains_of_reverseCosts` |
| 021 | `importIndifferenceA_iff` |
| 022 | `importIndifferenceB_iff` |
| 023 | `lowerEndpoint_importGains` |
| 024 | `upperEndpoint_importGains` |
| 025 | `strictMutualImportGains_priceSet` |
| 026 | `weakMutualImportGains_priceSet` |
| 027 | `strictImportLossA_iff` |
| 028 | `strictImportLossB_iff` |

## ComparativeAdvantage.Ricardian.Production

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/Production.lean)

| Index | Declaration |
|---:|---|
| 029 | `origin_mem_productionPossibilitySet` |
| 030 | `productionPossibilitySet_nonempty` |
| 031 | `specializeX_mem_productionPossibilitySet` |
| 032 | `specializeY_mem_productionPossibilitySet` |
| 033 | `productionX_le_capacity` |
| 034 | `productionY_le_capacity` |
| 035 | `productionPossibilitySet_mono_labor` |
| 036 | `productionPossibilitySet_zero_labor` |
| 037 | `productionPossibilitySet_freeDisposal` |
| 038 | `productionPossibilitySet_convex` |
| 039 | `productionPossibilitySet_isClosed` |
| 040 | `productionPossibilitySet_isBounded` |
| 041 | `productionPossibilitySet_isCompact` |
| 042 | `fullLabor_iff_frontierEquation` |
| 043 | `frontier_outputTradeoff` |
| 044 | `frontier_secantSlope` |
| 045 | `productionEfficient_iff_fullLabor` |
| 046 | `comparativeAdvantage_iff_frontierSlopes` |

## ComparativeAdvantage.Ricardian.TradeAllocation

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/TradeAllocation.lean)

| Index | Declaration |
|---:|---|
| 047 | `postTradeConsumption_components` |
| 048 | `netImports_recovered` |
| 049 | `postTradeConsumption_zero_trade` |
| 050 | `bilateralTradeBalanced_iff_neg` |
| 051 | `aggregateConsumption_eq_production` |
| 052 | `bilateralTradeBalanced_of_conservation` |
| 053 | `bilateralTradeBalanced_iff_conservation` |
| 054 | `individualGoods_conserved` |
| 055 | `autarky_feasibleTradeAllocation` |
| 056 | `exists_feasibleTradeAllocation` |
| 057 | `feasibleTradeAllocation_conservation` |
| 058 | `feasibleTradeAllocation_consumptionBounds` |
| 059 | `netImports_lowerBounds` |
| 060 | `netImports_upperBounds` |
| 061 | `feasibleTradeAllocation_iff_tradeBounds` |
| 062 | `consumptionAllocation_iff_implementable` |
| 063 | `specializedProduction_feasible` |
| 064 | `interiorTradeQuantity_pos` |
| 065 | `interiorTradeQuantity_lt_A_capacity` |
| 066 | `interiorTradeQuantity_lt_B_capacity` |
| 067 | `specializedTrade_feasible` |
| 068 | `specializedTrade_positiveConsumption` |
| 069 | `ricardianTradeVector_valueBalanced` |
| 070 | `comparativeAdvantage_exists_specializedTrade` |
| 071 | `specializedTrade_laborRequirementA` |
| 072 | `specializedTrade_laborRequirementB` |
| 073 | `specializedTrade_excessLaborA_iff` |
| 074 | `specializedTrade_excessLaborB_iff` |
| 075 | `specializedTrade_outsideDomesticA_iff` |
| 076 | `specializedTrade_outsideDomesticB_iff` |
| 077 | `mutuallyBeneficialTerms_iff_outsideDomestic` |
| 078 | `comparativeAdvantage_exists_consumptionExpansion` |

## ComparativeAdvantage.Ricardian.PricesAndWages

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/PricesAndWages.lean)

| Index | Declaration |
|---:|---|
| 079 | `specializationWageA_pos` |
| 080 | `specializationWageB_pos` |
| 081 | `unitLaborCost_pos` |
| 082 | `specializationWageA_unitCost` |
| 083 | `specializationWageB_unitCost` |
| 084 | `specializationWageA_unique` |
| 085 | `specializationWageB_unique` |
| 086 | `specializationWage_ratio` |
| 087 | `specializationProfitA_zero` |
| 088 | `specializationProfitB_zero` |
| 089 | `alternativeProfitA_neg_iff` |
| 090 | `alternativeProfitB_neg_iff` |
| 091 | `alternativeProfitA_nonpos_iff` |
| 092 | `alternativeProfitB_nonpos_iff` |
| 093 | `mutuallyBeneficialTerms_iff_strictSupport` |
| 094 | `weakMutualImportGains_iff_weakSupport` |
| 095 | `productionValue_decompositionA` |
| 096 | `productionValue_decompositionB` |
| 097 | `productionValue_le_laborIncomeA` |
| 098 | `productionValue_le_laborIncomeB` |
| 099 | `specializedProductionA_maximizes` |
| 100 | `specializedProductionB_maximizes` |
| 101 | `specializedProductionA_unique` |
| 102 | `specializedProductionB_unique` |
| 103 | `specializationRelativeWage_pos` |
| 104 | `relativeWage_lower_iff` |
| 105 | `relativeWage_upper_iff` |
| 106 | `mutuallyBeneficialTerms_iff_relativeWage` |
| 107 | `weakMutualImportGains_iff_relativeWage` |
| 108 | `comparativeAdvantage_iff_exists_relativeWage` |
| 109 | `mutuallyBeneficialTerms_uniqueProduction` |
| 110 | `comparativeAdvantage_exists_integratedSpecialization` |

## ComparativeAdvantage.Ricardian.Welfare

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/Welfare.lean)

| Index | Declaration |
|---:|---|
| 111 | `bundleWeakDominance_refl` |
| 112 | `bundleWeakDominance_trans` |
| 113 | `bundleWeakDominance_antisymm` |
| 114 | `bundleStrictDominance_irrefl` |
| 115 | `bundleStrictDominance_iff_weak_ne` |
| 116 | `bundleStrictDominance_trans` |
| 117 | `nonnegativeBundle_of_weakDominance` |
| 118 | `strictPreference_of_bundleDominance` |
| 119 | `partialProductionA_labor` |
| 120 | `partialProductionB_labor` |
| 121 | `partialTrade_consumptionA` |
| 122 | `partialTrade_consumptionB` |
| 123 | `partialTrade_strictDominanceA` |
| 124 | `partialTrade_strictDominanceB` |
| 125 | `exists_partialTradeQuantity` |
| 126 | `comparativeAdvantage_exists_partialTradeImprovement` |
| 127 | `consumptionBudget_mono` |
| 128 | `productionValue_add` |
| 129 | `domesticProduction_subset_budgetA` |
| 130 | `domesticProduction_subset_budgetB` |
| 131 | `valueBalancedTrade_preservesValue` |
| 132 | `balancedTransfer_preservesIncome` |
| 133 | `individualBudgets_imply_aggregateBudget` |
| 134 | `conservation_exists_balancedTransfer` |
| 135 | `consumerOptimal_no_strictImprovement` |
| 136 | `strictlyPreferred_exceedsBudget` |
| 137 | `consumerOptimal_of_smallerBudget` |
| 138 | `productionMaximizers_bound_aggregateValue` |
| 139 | `physicalConservation_implies_valueConservation` |
| 140 | `consumerOptima_no_jointStrictImprovement` |
| 141 | `exactExpenditure_transfer_unique` |
| 142 | `optimizedTrade_weakParetoEfficient` |

## ComparativeAdvantage.Ricardian.Compensation

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/Compensation.lean)

| Index | Declaration |
|---:|---|
| 143 | `finiteBundleValue_add` |
| 144 | `finiteBundleValue_nonnegative` |
| 145 | `finiteBundleValue_mono` |
| 146 | `finiteBundleValue_aggregate` |
| 147 | `countryTotals_sum` |
| 148 | `domesticBalance_implies_globalBalance` |
| 149 | `domesticBalance_preserves_countryIncome` |
| 150 | `domesticBalance_preserves_worldIncome` |
| 151 | `finiteIncomeSurplus_nonnegative` |
| 152 | `equalSurplusTransfer_balanced` |
| 153 | `equalSurplusTransfer_income` |
| 154 | `aggregateCoverage_iff_balancedCompensation` |
| 155 | `strictAggregateSurplus_exists_compensation` |
| 156 | `finiteConsumptionBudget_mono` |
| 157 | `finiteUtilityMaximizer_reference` |
| 158 | `smallOpenEconomy_exists_welfareCompensation` |
| 159 | `productionMaximizer_covers_reference` |
| 160 | `specializedIncome_covers_referenceA` |
| 161 | `specializedIncome_covers_referenceB` |
| 162 | `productionMaximizer_implies_incomeCoverage` |
| 163 | `productionIncomeCoverage_aggregate` |
| 164 | `productionIncomeCoverage_exists_compensation` |
| 165 | `productionMaximizer_exists_compensation` |
| 166 | `mutuallyBeneficialTerms_covers_bothReferences` |

## ComparativeAdvantage.Ricardian.FiniteEconomy

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/FiniteEconomy.lean)

| Index | Declaration |
|---:|---|
| 167 | `finiteProduction_origin` |
| 168 | `finiteProduction_nonempty` |
| 169 | `finiteProduction_mono_labor` |
| 170 | `finiteProduction_freeDisposal` |
| 171 | `finiteProduction_goodCapacity` |
| 172 | `finiteSpecializedProduction_feasible` |
| 173 | `finiteSpecializedProduction_fullLabor` |
| 174 | `finiteProduction_zeroLabor` |

## ComparativeAdvantage.Ricardian.InternationalCosts

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/InternationalCosts.lean)

| Index | Declaration |
|---:|---|
| 175 | `internationalUnitLaborCost_pos` |
| 176 | `internationalUnitProfit_neg_iff` |
| 177 | `internationalCostAdvantage_iff_relativeWageUpper` |
| 178 | `internationalCostAdvantage_iff_relativeWageLower` |
| 179 | `pairwiseComparativeAdvantage_iff_wageInterval` |
| 180 | `pairwiseCostAdvantage_iff_relativeWageSupport` |
| 181 | `equalOpportunityCosts_no_pairwiseCostAdvantage` |
| 182 | `pairwiseComparativeAdvantage_iff_exists_positiveWages` |

## ComparativeAdvantage.Ricardian.ProductionOptimization

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/ProductionOptimization.lean)

| Index | Declaration |
|---:|---|
| 183 | `finiteLaborReturn_pos` |
| 184 | `finiteLaborReturn_le_iff` |
| 185 | `finiteProductionValue_le_laborReturn` |
| 186 | `finiteSpecializedProduction_value` |
| 187 | `finiteSpecializedProduction_maximizes` |
| 188 | `exists_maximalFiniteLaborReturn` |
| 189 | `exists_finiteProductionValueMaximizer` |
| 190 | `exists_countryProductionValueMaximizers` |

## ComparativeAdvantage.Ricardian.TwoCountryReduction

[Lean source](../ComparativeAdvantage/ComparativeAdvantage/Ricardian/TwoCountryReduction.lean)

| Index | Declaration |
|---:|---|
| 191 | `embeddedRicardian_coefficients` |
| 192 | `embeddedRicardian_endowments` |
| 193 | `pairFiniteBundle_roundtrip` |
| 194 | `finiteLaborRequirement_pair` |
| 195 | `finiteProductionPossibilitySet_pair_iff` |
| 196 | `finiteBundleValue_pair` |
| 197 | `finiteSpecializedProduction_pair` |
| 198 | `finiteProductionValueMaximizer_pair_iff` |
