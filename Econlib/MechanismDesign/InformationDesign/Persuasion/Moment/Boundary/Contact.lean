/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.Math.Analysis.Convex.ChordDerivative
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.Posterior
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.JointPosteriorBridge

/-!
# Contact with an attained convex persuasion price

At a contact point, the sender's differentiable payoff supplies a supporting plane to its convex
majorant, including when that point lies on the boundary of the moment domain. Bayes plausibility
and equality of primal and dual values force posterior means to lie in the contact set almost
surely.

## Main statements

* `tangent_le_of_contact`: The payoff tangent at a contact point supports the convex price.
* `tangent_intercept_eq_of_fderiv_eq`: Contact points with equal derivatives have equal tangent
  intercepts.
* `price_posteriorMoment_le_integral`: A posterior mean's price is at most its expected state price.
* `ae_posteriorMoment_contact`: Attained primal-dual equality places posterior means in the contact
  set almost surely.

## Tags

persuasion, convex price, contact set, supporting plane, boundary
-/

@[expose] public section

open MeasureTheory Set

open scoped Topology BoundedContinuousFunction

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary

section SupportingPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable minorant's tangent at a contact point supports the convex majorant throughout
its domain, even when the contact point is on the domain boundary. -/
theorem tangent_le_of_contact {X : Set E} {v p : E → ℝ}
    (hpconv : ConvexOn ℝ X p) {x : E} (hv : DifferentiableAt ℝ v x)
    (hpmajor : ∀ z ∈ X, v z ≤ p z) (hx : x ∈ X) (hcontact : p x = v x)
    {y : E} (hy : y ∈ X) : v x + (fderiv ℝ v x) (y - x) ≤ p y := by
  have hchord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      v (x + t • (y - x)) ≤ (1 - t) * v x + t * p y := by
    have hsegment : x + t • (y - x) = (1 - t) • x + t • y := by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hmem : x + t • (y - x) ∈ X := by
      rw [hsegment]
      exact hpconv.1 hx hy (by linarith [ht.2]) ht.1 (by ring)
    apply (hpmajor _ hmem).trans
    rw [hsegment, ← hcontact]
    exact hpconv.2 hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hderiv := fderiv_apply_le_sub_of_chord_le hv hchord
  linarith

/-- Contact points with the same tangent slope also have the same tangent intercept. -/
theorem tangent_intercept_eq_of_fderiv_eq {X : Set E} {v p : E → ℝ}
    (hpconv : ConvexOn ℝ X p) (hpmajor : ∀ z ∈ X, v z ≤ p z)
    {x y : E} (hvx : DifferentiableAt ℝ v x) (hvy : DifferentiableAt ℝ v y)
    (hx : x ∈ X) (hy : y ∈ X) (hcontact_x : p x = v x) (hcontact_y : p y = v y)
    (hgradient : fderiv ℝ v x = fderiv ℝ v y) :
    v x - (fderiv ℝ v x) x = v y - (fderiv ℝ v y) y := by
  have hxy := tangent_le_of_contact hpconv hvx hpmajor hx hcontact_x hy
  have hyx := tangent_le_of_contact hpconv hvy hpmajor hy hcontact_y hx
  rw [hcontact_y, map_sub, hgradient] at hxy
  rw [hcontact_x, map_sub] at hyx
  rw [hgradient]
  linarith

end SupportingPlane

section PosteriorContact

open Econlib.Probability

open Econlib.MechanismDesign.InformationDesign.Persuasion.Duality

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
variable {n : ℕ}

omit [T2Space Ω] [SecondCountableTopology Ω] in
/-- A convex continuous price at a posterior mean is bounded above by the posterior's expected
state price. Both integrands are integrable on the compact state space. -/
theorem price_posteriorMoment_le_integral (s : MomentSetup Ω n)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : ContinuousOn p s.X)
    (hpconv : ConvexOn ℝ s.X p) (μ : ProbDist Ω) :
    p (s.posteriorMoment μ) ≤ ∫ ω, p (s.m ω) ∂μ.toMeasure := by
  have hp_state : Continuous (fun ω => p (s.m ω)) :=
    hp.comp_continuous s.m_continuous s.m_mem_X
  have hp_integrable : Integrable (p ∘ s.m) μ.toMeasure :=
    hp_state.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact hpconv.map_integral_le hp s.X_compact.isClosed
    (Filter.Eventually.of_forall s.m_mem_X) (s.m_integrable μ) hp_integrable

/-- Under an attained primal-dual equality, almost every posterior mean is a point where the sender
payoff meets the convex price. -/
theorem ae_posteriorMoment_contact (s : MomentSetup Ω n)
    {v p : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v s.X)
    (hp : ContinuousOn p s.X) (hpconv : ConvexOn ℝ s.X p)
    (hpmajor : ∀ x ∈ s.X, v x ≤ p x) {τ : ProbDist (ProbDist Ω)}
    (hτ : IsBayesPlausible s.prior τ)
    (hdual : (∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure) =
      ∫ ω, p (s.m ω) ∂s.prior.toMeasure) :
    ∀ᵐ μ ∂τ.toMeasure, p (s.posteriorMoment μ) = v (s.posteriorMoment μ) := by
  have hp_state : Continuous (fun ω => p (s.m ω)) :=
    hp.comp_continuous s.m_continuous s.m_mem_X
  let statePrice : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hp_state⟩
  have hprice_mean : Continuous (fun μ : ProbDist Ω => p (s.posteriorMoment μ)) :=
    hp.comp_continuous s.continuous_posteriorMoment s.posteriorMoment_mem_X
  have hvalue_mean : Continuous (fun μ : ProbDist Ω => v (s.posteriorMoment μ)) :=
    hv.comp_continuous s.continuous_posteriorMoment s.posteriorMoment_mem_X
  have hprice_integrable : Integrable (fun μ => p (s.posteriorMoment μ)) τ.toMeasure :=
    hprice_mean.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hvalue_integrable : Integrable (fun μ => v (s.posteriorMoment μ)) τ.toMeasure :=
    hvalue_mean.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hstate_integrable :
      Integrable (fun μ : ProbDist Ω => ∫ ω, p (s.m ω) ∂μ.toMeasure) τ.toMeasure := by
    have hstate_cont : Continuous (fun μ : ProbDist Ω => ∫ ω, p (s.m ω) ∂μ.toMeasure) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction statePrice
    exact hstate_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbayes : (∫ μ, ∫ ω, p (s.m ω) ∂μ.toMeasure ∂τ.toMeasure) =
      ∫ ω, p (s.m ω) ∂s.prior.toMeasure := hτ statePrice
  have hjensen : (∫ μ, p (s.posteriorMoment μ) ∂τ.toMeasure) ≤
      ∫ ω, p (s.m ω) ∂s.prior.toMeasure := by
    rw [← hbayes]
    exact integral_mono hprice_integrable hstate_integrable
      (price_posteriorMoment_le_integral s hp hpconv)
  have hgap_nonneg : ∀ μ : ProbDist Ω, 0 ≤ p (s.posteriorMoment μ) - v (s.posteriorMoment μ) :=
    fun μ => sub_nonneg.mpr (hpmajor _ (s.posteriorMoment_mem_X μ))
  have hgap_integrable :
      Integrable (fun μ => p (s.posteriorMoment μ) - v (s.posteriorMoment μ)) τ.toMeasure :=
    hprice_integrable.sub hvalue_integrable
  have hgap_integral :
      (∫ μ, p (s.posteriorMoment μ) - v (s.posteriorMoment μ) ∂τ.toMeasure) = 0 := by
    apply le_antisymm
    · rw [integral_sub hprice_integrable hvalue_integrable, hdual]
      exact sub_nonpos.mpr hjensen
    · exact integral_nonneg hgap_nonneg
  have hgap_zero := (integral_eq_zero_iff_of_nonneg hgap_nonneg hgap_integrable).mp hgap_integral
  filter_upwards [hgap_zero] with μ hμ
  exact sub_eq_zero.mp hμ

end PosteriorContact

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary
