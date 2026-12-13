/-
Copyright (c) 2026 Bj2020wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bj2020wang
-/
import Econlib
import EconlibExamples.Equilibrium.SFCAccounting
import Mathlib

/-!
# SFC accounting — non-vacuity witnesses

Compile-time semantic witnesses for `EconlibExamples.Equilibrium.SFCAccounting`.
Each block catches a specific failure mode: wrong aggregation weights, a wrong
asset/liability sign split, or a vacuous `ClearsMarket` predicate.
-/

noncomputable section

namespace EconlibTest.Equilibrium.SFCAccounting

open Econlib.Equilibrium
open EconlibExamples.Equilibrium.SFCAccounting
  (sectorAverage assetPart liabilityPart balanceSheet flowRow)

/-- The aggregation functional is unital: the constant `1` aggregates to `1`.
A counting sum would give `2`; this catches a weight mismatch. -/
theorem sectorAverage_mass_one : sectorAverage.aggregate (fun _ => 1) = 1 := by
  norm_num [sectorAverage]

/-- The aggregation functional is homogeneous on constants: `2` aggregates to `2`. -/
theorem sectorAverage_mass_two : sectorAverage.aggregate (fun _ => 2) = 2 := by
  norm_num [sectorAverage]

/-- Positive positions land entirely on the asset side. -/
theorem assetPart_five : assetPart 5 = 5 := by
  norm_num [assetPart]

/-- Positive positions contribute nothing to the liability side. -/
theorem liabilityPart_five : liabilityPart 5 = 0 := by
  norm_num [liabilityPart]

/-- Negative positions contribute nothing to the asset side. -/
theorem assetPart_neg_five : assetPart (-5) = 0 := by
  norm_num [assetPart]

/-- Negative positions land entirely on the liability side. -/
theorem liabilityPart_neg_five : liabilityPart (-5) = 5 := by
  norm_num [liabilityPart]

/-- Instrument 0: aggregate demand is `(5 + 0) / 2 = 5 / 2`. -/
theorem instrument_zero_demand :
    aggregateDemand sectorAverage (fun s => assetPart (balanceSheet s 0)) = 5 / 2 := by
  simp [aggregateDemand, sectorAverage, balanceSheet, assetPart]

/-- Instrument 0: aggregate supply is `(0 + 5) / 2 = 5 / 2`, matching demand. -/
theorem instrument_zero_supply :
    aggregateSupply sectorAverage (fun s => liabilityPart (balanceSheet s 0)) = 5 / 2 := by
  simp [aggregateSupply, sectorAverage, balanceSheet, liabilityPart]

/-- Instrument 1: aggregate demand is `(0 + 2) / 2 = 1`. -/
theorem instrument_one_demand :
    aggregateDemand sectorAverage (fun s => assetPart (balanceSheet s 1)) = 1 := by
  simp [aggregateDemand, sectorAverage, balanceSheet, assetPart]

/-- Instrument 1: aggregate supply is `(2 + 0) / 2 = 1`, matching demand. -/
theorem instrument_one_supply :
    aggregateSupply sectorAverage (fun s => liabilityPart (balanceSheet s 1)) = 1 := by
  simp [aggregateSupply, sectorAverage, balanceSheet, liabilityPart]

/-- The transaction row `[3, -3]` has aggregate demand `3 / 2`. -/
theorem flow_demand :
    aggregateDemand sectorAverage (fun s => assetPart (flowRow s)) = 3 / 2 := by
  simp [aggregateDemand, sectorAverage, flowRow, assetPart]

/-- The transaction row `[3, -3]` has aggregate supply `3 / 2`, matching demand. -/
theorem flow_supply :
    aggregateSupply sectorAverage (fun s => liabilityPart (flowRow s)) = 3 / 2 := by
  simp [aggregateSupply, sectorAverage, flowRow, liabilityPart]

/-- A nonzero-sum row: `3 - 2 = 1`. -/
def nonzeroRow : Fin 2 → ℝ := ![3, -2]

/-- The nonzero-sum row has total `1`. -/
theorem nonzeroRow_sum : ∑ s : Fin 2, nonzeroRow s = 1 := by
  norm_num [nonzeroRow, Fin.sum_univ_two]

/-- **The zero-sum hypothesis is necessary.** For a row whose entries sum to `1`,
the asset and liability aggregates differ (`3 / 2` vs `1`), so it does not clear.
This rules out a `ClearsMarket` predicate that is true by construction. -/
theorem nonzeroRow_not_clears :
    ¬ ClearsMarket sectorAverage
      (fun s => assetPart (nonzeroRow s))
      (fun s => liabilityPart (nonzeroRow s)) := by
  norm_num [ClearsMarket, aggregateDemand, aggregateSupply, sectorAverage,
    nonzeroRow, assetPart, liabilityPart]

end EconlibTest.Equilibrium.SFCAccounting

