/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.Math.MeasureTheory.ConvergenceCarrier
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier.Perturbation
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier.Prices
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Vanishing price slack on a posterior carrier

For a continuously differentiable sender payoff, quadratic perturbations admit convex majorizing
prices whose normalized slack vanishes on a Borel set carrying the posterior-mean distribution of
an auxiliary-optimal experiment.

## Main statements

* `exists_auxiliary_minimizer_price_carrier`: an auxiliary-optimal experiment has a Borel posterior
  carrier on which the normalized slack of prices for vanishing quadratic perturbations converges
  to zero.

## Tags

persuasion, information design, moment constraints, convex prices, posterior carrier
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier

open Econlib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
variable {n : ℕ}

/-- An auxiliary-optimal experiment has a Borel posterior carrier on which the normalized slack of
convex prices for vanishing quadratic perturbations converges to zero. -/
theorem exists_auxiliary_minimizer_price_carrier (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    ∃ pi, IsAuxiliaryMinimizer s v pi ∧
      ∃ ε : ℕ → ℝ, ∃ p : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, ConvexOn ℝ univ (p k) ∧ Continuous (p k) ∧
        ∀ x ∈ s.X, v x - ε k * ‖x‖ ^ 2 ≤ p k x) ∧
      MeasurableSet S ∧ S ⊆ s.X ∧ S ⊆ (pi.toMeasure.map Prod.fst).support ∧
      S ∈ ae (pi.toMeasure.map Prod.fst) ∧
      ∀ x ∈ S, Tendsto (fun k => (p k x - (v x - ε k * ‖x‖ ^ 2)) / ε k)
        atTop (𝓝 0) := by
  classical
  obtain ⟨pi, hpi, ε, z, hεpos, hεlim, hz, hzlim, hmoment, hgap⟩ :=
    exists_auxiliary_minimizer_penalized s hv.continuous
  have hprice : ∀ k, ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ univ p ∧ Continuous p ∧
      (∀ x ∈ s.X, v x - ε k * ‖x‖ ^ 2 ≤ p x) ∧
      (∫ ω, p (s.m ω) ∂s.prior.toMeasure) <
        momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2) + (ε k) ^ 2 := by
    intro k
    exact exists_approximate_convex_price_of_contDiff s
      (hv.sub (contDiff_const.mul (contDiff_norm_sq ℝ))) (sq_pos_of_pos (hεpos k))
  choose p hpconv hpcont hpmajor hpvalue using hprice
  let μ := pi.toMeasure.map Prod.fst
  let f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x => (p k x - (v x - ε k * ‖x‖ ^ 2)) / ε k
  have hfcont : ∀ k, Continuous (f k) := fun k =>
    ((hpcont k).sub (hv.continuous.sub (continuous_const.mul
      (continuous_norm.pow 2)))).div_const _
  have hμX : s.X ∈ ae μ := by
    apply (mem_ae_map_iff measurable_fst.aemeasurable s.X_compact.isClosed.measurableSet).mpr
    exact hpi.1.ae_fst_mem_X
  have hfi : ∀ k, Integrable (f k) μ := by
    intro k
    apply (integrable_map_measure (hfcont k).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr
    exact Boundary.integrable_v_fst_of_continuous s pi hpi.1.fst_supportsOn (hfcont k)
  have hfnn : ∀ k, 0 ≤ᵐ[μ] f k := by
    intro k
    filter_upwards [hμX] with x hx
    exact div_nonneg (sub_nonneg.mpr (hpmajor k x hx)) (hεpos k).le
  have hfint : ∀ k, ∫ x, f k x ∂μ =
      ((∫ q, p k q.1 ∂pi.toMeasure) -
        ∫ q, (v q.1 - ε k * ‖q.1‖ ^ 2) ∂pi.toMeasure) / ε k := by
    intro k
    rw [integral_map measurable_fst.aemeasurable (hfcont k).aestronglyMeasurable]
    change (∫ q, (p k q.1 - (v q.1 - ε k * ‖q.1‖ ^ 2)) / ε k ∂pi.toMeasure) = _
    have hpert : Integrable (fun q => v q.1 - ε k * ‖q.1‖ ^ 2) pi.toMeasure :=
      Boundary.integrable_v_fst_of_continuous s pi hpi.1.fst_supportsOn
        (hv.continuous.sub ((continuous_const (y := ε k)).mul (continuous_norm.pow 2)))
    rw [integral_div, integral_sub
      (Boundary.integrable_v_fst_of_continuous s pi hpi.1.fst_supportsOn (hpcont k))
      hpert]
  have hfbound : ∀ k, ∫ x, f k x ∂μ ≤
      (momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2) -
        (∫ q, (v q.1 - ε k * ‖q.1‖ ^ 2) ∂pi.toMeasure)) / ε k + ε k := by
    intro k
    rw [hfint k]
    -- Convexity compares posterior prices with their prior-state cost.
    have hjensen : (∫ q, p k q.1 ∂pi.toMeasure) ≤
        ∫ ω, p k (s.m ω) ∂s.prior.toMeasure := by
      exact integral_convex_price_le_prior s hpi.1 (hpcont k)
        ((hpconv k).subset (subset_univ _) s.X_convex)
    have hbound := hjensen.trans (hpvalue k).le
    calc
      _ ≤ (momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2) + (ε k) ^ 2 -
          (∫ q, (v q.1 - ε k * ‖q.1‖ ^ 2) ∂pi.toMeasure)) / ε k :=
        div_le_div_of_nonneg_right (sub_le_sub_right hbound _) (hεpos k).le
      _ = _ := by field_simp; ring
  have hflim : Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun k => integral_nonneg_of_ae (hfnn k)) hfbound
      (by simpa using hgap.add hεlim)
  obtain ⟨r, hr, hrmono, hrmeas, hrsupp, hrae, hrconv⟩ :=
    exists_measurable_carrier_tendsto_zero μ (fun k => (hfcont k).measurable) hfi hfnn hflim
  refine ⟨pi, hpi, ε ∘ r, fun k => p (r k), hr ∩ s.X,
    fun k => hεpos (r k), hεlim.comp hrmono.tendsto_atTop,
    fun k => ⟨hpconv (r k), hpcont (r k), hpmajor (r k)⟩,
    hrmeas.inter s.X_compact.isClosed.measurableSet, inter_subset_right,
    fun x hx => hrsupp hx.1, inter_mem hrae hμX, fun x hx => hrconv x hx.1⟩

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier
