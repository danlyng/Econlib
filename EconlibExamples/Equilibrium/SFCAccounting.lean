/-
Copyright (c) 2026 Bj2020wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bj2020wang
-/
import Econlib
import Mathlib

/-!
# SFC accounting as market clearing

A stock-flow consistent (SFC) model records every sector's net position in every instrument.
In a closed economy each instrument's balance-sheet column sums to zero, and each transaction
flow's row sums to zero. This example shows that such a zero-sum row or column is a market that
clears in Econlib's sense.

The construction is deliberately elementary:

* split each net position `x` into its positive part `max x 0` (asset side) and negative part
  `max (-x) 0` (liability side);
* aggregate with the uniform `AggregateFunctional` over two sectors;
* a zero sum makes aggregate demand equal aggregate supply, i.e. `ClearsMarket`.

The example complements the accounting recast of clearing in
`EconlibExamples.Equilibrium.MarkovStationary`.

## Main definitions and theorems

* `sectorAverage` — the uniform average aggregation functional on two sectors.
* `assetPart`, `liabilityPart` — positive and negative parts of a net position.
* `clears_of_sum_zero` — any zero-sum row/column clears as a market.
* `balanceSheet`, `instrument_clears` — a two-sector, two-instrument balance sheet.
* `flowRow`, `flow_clears` — a transaction-matrix row also clears.
-/

noncomputable section

namespace EconlibExamples.Equilibrium.SFCAccounting

open Econlib.Equilibrium

/-- Uniform average aggregation over two sectors. -/
def sectorAverage : AggregateFunctional (Fin 2) where
  aggregate f := (f 0 + f 1) / 2
  positive f hf := by
    have h0 := hf 0
    have h1 := hf 1
    linarith
  aggregate_add f g := by
    dsimp only
    ring
  aggregate_smul c f := by
    dsimp only
    ring
  aggregate_one := by
    norm_num

/-- Positive part of a net position: the asset side. -/
def assetPart (x : ℝ) : ℝ := max x 0

/-- Negative part of a net position: the liability side. -/
def liabilityPart (x : ℝ) : ℝ := max (-x) 0

/-- Every net position is the difference of its asset and liability parts. -/
lemma assetPart_sub_liabilityPart (x : ℝ) :
    assetPart x - liabilityPart x = x := by
  unfold assetPart liabilityPart
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

/-- A zero net position sum gives equal aggregate assets and liabilities. -/
lemma sum_asset_eq_sum_liability (x : Fin 2 → ℝ) (hx : ∑ s, x s = 0) :
    ∑ s, assetPart (x s) = ∑ s, liabilityPart (x s) := by
  have h : ∑ s, assetPart (x s) - ∑ s, liabilityPart (x s) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [assetPart_sub_liabilityPart, hx]
  linarith

/-- **A zero-sum row or column is a clearing market.** Splitting net positions into assets
and liabilities and aggregating with the uniform functional yields `ClearsMarket`. -/
theorem clears_of_sum_zero (x : Fin 2 → ℝ) (hx : ∑ s, x s = 0) :
    ClearsMarket sectorAverage
      (fun s => assetPart (x s))
      (fun s => liabilityPart (x s)) := by
  unfold ClearsMarket
  simp only [aggregateDemand, aggregateSupply, sectorAverage]
  have h := sum_asset_eq_sum_liability x hx
  have h' : assetPart (x 0) + assetPart (x 1)
      = liabilityPart (x 0) + liabilityPart (x 1) := by
    simpa [Fin.sum_univ_two] using h
  rw [h']

/-- Two sectors, two instruments. Sector 0 holds `[5, -2]`, sector 1 holds `[-5, 2]`. -/
def balanceSheet : Fin 2 → Fin 2 → ℝ :=
  ![![5, -2], ![-5, 2]]

/-- Each instrument is in zero net supply. -/
theorem balanceSheet_zero (i : Fin 2) :
    ∑ s : Fin 2, balanceSheet s i = 0 := by
  fin_cases i <;> simp [balanceSheet, Fin.sum_univ_two]

/-- Each instrument's balance-sheet column clears as a market. -/
theorem instrument_clears (i : Fin 2) :
    ClearsMarket sectorAverage
      (fun s => assetPart (balanceSheet s i))
      (fun s => liabilityPart (balanceSheet s i)) :=
  clears_of_sum_zero (fun s => balanceSheet s i) (balanceSheet_zero i)

/-- A transaction-matrix row: `[3, -3]`. -/
def flowRow : Fin 2 → ℝ := ![3, -3]

/-- The transaction row sums to zero. -/
theorem flowRow_zero : ∑ s : Fin 2, flowRow s = 0 := by
  simp [flowRow, Fin.sum_univ_two]

/-- A transaction-matrix row also clears as a market. -/
theorem flow_clears :
    ClearsMarket sectorAverage
      (fun s => assetPart (flowRow s))
      (fun s => liabilityPart (flowRow s)) :=
  clears_of_sum_zero flowRow flowRow_zero

/-- Non-vacuity check: instrument 0 has aggregate demand `5 / 2`. -/
example : aggregateDemand sectorAverage
    (fun s => assetPart (balanceSheet s 0)) = 5 / 2 := by
  simp [aggregateDemand, sectorAverage, balanceSheet, assetPart]

end EconlibExamples.Equilibrium.SFCAccounting

