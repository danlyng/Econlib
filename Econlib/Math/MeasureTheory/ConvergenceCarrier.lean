/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Almost-everywhere convergence on a measurable carrier

This file gives a carrier form of subsequence convergence for nonnegative functions. If a sequence
of measurable integrable functions is nonnegative almost everywhere and its integrals tend to
zero, then some subsequence converges pointwise to zero on a measurable set of full measure.

## Main statements

* `exists_measurable_carrier_tendsto_zero`: constructs a measurable full-measure subset of the
  measure's support on which a subsequence converges pointwise to zero.

## Tags

measure theory, convergence, subsequence
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

/-- Vanishing nonnegative integrals give a common measurable carrier on which a subsequence
converges pointwise to zero. -/
theorem exists_measurable_carrier_tendsto_zero
    {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) {f : ℕ → E → ℝ}
    (hf : ∀ k, Measurable (f k)) (hint : ∀ k, Integrable (f k) μ)
    (hnonneg : ∀ k, 0 ≤ᵐ[μ] f k)
    (hlim : Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0)) :
    ∃ (r : ℕ → ℕ) (S : Set E), StrictMono r ∧ MeasurableSet S ∧
      S ⊆ μ.support ∧ S ∈ ae μ ∧
      ∀ x ∈ S, Tendsto (fun k => f (r k) x) atTop (𝓝 0) := by
  have hnorm : ∀ k, ∫ x, ‖f k x‖ ∂μ = ∫ x, f k x ∂μ := by
    intro k
    apply integral_congr_ae
    filter_upwards [hnonneg k] with x hx
    exact Real.norm_of_nonneg hx
  have hLp : Tendsto (fun k => eLpNorm (f k - (fun _ => 0)) 1 μ) atTop (𝓝 0) := by
    have heq : ∀ k,
        eLpNorm (f k - (fun _ => 0)) 1 μ = ENNReal.ofReal (∫ x, f k x ∂μ) := by
      intro k
      simp only [sub_zero, Pi.sub_apply, eLpNorm_one_eq_lintegral_enorm]
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hint k), hnorm k]
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    simpa only [heq, Function.comp_def, ENNReal.ofReal_zero] using h
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ENNReal) ≠ 0)
    (fun k => (hf k).aestronglyMeasurable) aestronglyMeasurable_const hLp
  obtain ⟨r, hr, hae⟩ := hm.exists_seq_tendsto_ae
  let S := μ.support ∩ {x | Tendsto (fun k => f (r k) x) atTop (𝓝 0)}
  refine ⟨r, S, hr, ?_, inter_subset_left, ?_, fun x hx => hx.2⟩
  · exact μ.isClosed_support.measurableSet.inter
      (measurableSet_tendsto_fun (fun k => hf (r k)) measurable_const)
  · filter_upwards [μ.support_mem_ae, hae] with x hx hconv
    exact ⟨hx, hconv⟩

end MeasureTheory
