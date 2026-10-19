/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.Existence
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.Posterior
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.JointPosteriorBridge

/-!
# Auxiliary optimal posterior experiments

Continuous payoffs have the same expected value under a posterior experiment and its associated
martingale joint law. On compact state and moment domains, a primary-optimal posterior experiment
minimizing the expected squared norm of posterior means exists.

## Main statements

* `integral_v_fst_jointFromBayesian_of_continuous`: The forward bridge preserves continuous payoffs.
* `integral_composedValue_bayesianFromJoint_of_continuous`: Disintegration preserves continuous
  payoffs.
* `isAuxiliaryMinimizer_jointFromBayesian_of_posterior_minimal`: An auxiliary-optimal posterior
  experiment induces an auxiliary-optimal joint law.
* `exists_auxiliary_posterior`: Existence of an auxiliary-optimal posterior experiment.

## Tags

persuasion, posterior experiment, compactness, auxiliary optimization
-/

@[expose] public section

open MeasureTheory Set

open scoped BoundedContinuousFunction

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary

open Econlib.Probability

open Econlib.MechanismDesign.InformationDesign.Persuasion.Duality

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
variable {n : ℕ}

/-- A continuous payoff of posterior moments is integrable under every posterior experiment. -/
lemma integrable_composedValue_of_continuous (s : MomentSetup Ω n)
    (τ : ProbDist (ProbDist Ω))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    Integrable (fun μ => v (s.posteriorMoment μ)) τ.toMeasure := by
  obtain ⟨g, hg⟩ := s.exists_boundedContinuous_eqOn_X hv
  refine Integrable.of_bound (hv.comp s.continuous_posteriorMoment).aestronglyMeasurable
    ‖g‖ (Filter.Eventually.of_forall fun μ => ?_)
  rw [← hg (s.posteriorMoment_mem_X μ)]
  exact g.norm_coe_le_norm _

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
/-- A continuous payoff is integrable under any joint law concentrated on the moment domain. -/
lemma integrable_v_fst_of_continuous (s : MomentSetup Ω n)
    (pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω))
    (hsupport : pi.toMeasure (Prod.fst ⁻¹' s.X) = 1)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    Integrable (fun p => v p.1) pi.toMeasure := by
  obtain ⟨g, hg⟩ := s.exists_boundedContinuous_eqOn_X hv
  refine Integrable.of_bound (hv.comp continuous_fst).aestronglyMeasurable ‖g‖ ?_
  have h_fst_mem_X : ∀ᵐ p ∂pi.toMeasure, p.1 ∈ s.X := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff
      (s.X_compact.isClosed.measurableSet.preimage measurable_fst)).mpr hsupport
  filter_upwards [h_fst_mem_X] with p hp
  rw [← hg hp]
  exact g.norm_coe_le_norm _

/-- The joint law associated with a posterior experiment preserves every continuous payoff. -/
lemma integral_v_fst_jointFromBayesian_of_continuous (s : MomentSetup Ω n)
    (τ : ProbDist (ProbDist Ω))
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∫ p, v p.1 ∂(jointFromBayesian s τ).toMeasure =
      ∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure := by
  obtain ⟨g, hg⟩ := s.exists_boundedContinuous_eqOn_X hv
  have h_fst_mem_X : ∀ᵐ p ∂(jointFromBayesian s τ).toMeasure, p.1 ∈ s.X := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff
      (s.X_compact.isClosed.measurableSet.preimage measurable_fst)).mpr
        (jointFromBayesian_fst_supportsOn s τ)
  calc
    _ = ∫ p, g p.1 ∂(jointFromBayesian s τ).toMeasure :=
      integral_congr_ae (h_fst_mem_X.mono fun p hp => (hg hp).symm)
    _ = ∫ μ, g (s.posteriorMoment μ) ∂τ.toMeasure :=
      integral_v_fst_jointFromBayesian s τ g.continuous.measurable
        ⟨‖g‖, g.norm_coe_le_norm⟩
    _ = _ := integral_congr_ae
      (Filter.Eventually.of_forall fun μ => hg (s.posteriorMoment_mem_X μ))

/-- Disintegrating a feasible joint law preserves every continuous payoff. -/
lemma integral_composedValue_bayesianFromJoint_of_continuous [Inhabited Ω]
    (s : MomentSetup Ω n)
    {pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)} (hpi : IsFeasibleJoint s pi)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∫ μ, v (s.posteriorMoment μ) ∂(bayesianFromJoint s pi).toMeasure =
      ∫ p, v p.1 ∂pi.toMeasure := by
  obtain ⟨g, hg⟩ := s.exists_boundedContinuous_eqOn_X hv
  have h_fst_mem_X := hpi.ae_fst_mem_X
  calc
    _ = ∫ μ, g (s.posteriorMoment μ) ∂(bayesianFromJoint s pi).toMeasure :=
      integral_congr_ae
        (Filter.Eventually.of_forall fun μ => (hg (s.posteriorMoment_mem_X μ)).symm)
    _ = ∫ p, g p.1 ∂pi.toMeasure :=
      integral_composedValue_bayesianFromJoint s hpi g.continuous.measurable
        ⟨‖g‖, g.norm_coe_le_norm⟩
    _ = _ := integral_congr_ae (h_fst_mem_X.mono fun p hp => hg hp)

/-- An auxiliary-optimal posterior experiment induces an auxiliary-optimal martingale joint law. -/
theorem isAuxiliaryMinimizer_jointFromBayesian_of_posterior_minimal (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (τ : ProbDist (ProbDist Ω)) (hτ : IsBayesPlausible s.prior τ)
    (hprimary : (∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure) = momentPrimal s v)
    (hmin : ∀ σ : ProbDist (ProbDist Ω), IsBayesPlausible s.prior σ →
      (∫ μ, v (s.posteriorMoment μ) ∂σ.toMeasure) =
        (∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure) →
      (∫ μ, ‖s.posteriorMoment μ‖ ^ 2 ∂τ.toMeasure) ≤
        (∫ μ, ‖s.posteriorMoment μ‖ ^ 2 ∂σ.toMeasure)) :
    IsAuxiliaryMinimizer s v (jointFromBayesian s τ) := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure s.prior.toMeasure
  letI : Inhabited Ω := Classical.inhabited_of_nonempty inferInstance
  refine ⟨isFeasibleJoint_jointFromBayesian s hτ,
    (integral_v_fst_jointFromBayesian_of_continuous s τ hv).trans hprimary, ?_⟩
  intro pi hpi hvalue
  rw [integral_v_fst_jointFromBayesian_of_continuous s τ (continuous_norm.pow 2),
    ← integral_composedValue_bayesianFromJoint_of_continuous s hpi (continuous_norm.pow 2)]
  apply hmin (bayesianFromJoint s pi) (isBayesPlausible_bayesianFromJoint s hpi)
  rw [integral_composedValue_bayesianFromJoint_of_continuous s hpi hv, hprimary, hvalue]

/-- Among primary-optimal posterior experiments, one minimizes the expected squared norm of
posterior means. -/
theorem exists_auxiliary_posterior (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∃ τ : ProbDist (ProbDist Ω), IsBayesPlausible s.prior τ ∧
      (∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure) = momentPrimal s v ∧
      ∀ σ : ProbDist (ProbDist Ω), IsBayesPlausible s.prior σ →
        (∫ μ, v (s.posteriorMoment μ) ∂σ.toMeasure) =
          (∫ μ, v (s.posteriorMoment μ) ∂τ.toMeasure) →
        (∫ μ, ‖s.posteriorMoment μ‖ ^ 2 ∂τ.toMeasure) ≤
          (∫ μ, ‖s.posteriorMoment μ‖ ^ 2 ∂σ.toMeasure) := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure s.prior.toMeasure
  letI : Inhabited Ω := Classical.inhabited_of_nonempty inferInstance
  obtain ⟨pi, hpi, hprimary, hmin⟩ := exists_auxiliary_minimizer s hv
  refine ⟨bayesianFromJoint s pi, isBayesPlausible_bayesianFromJoint s hpi, ?_, ?_⟩
  · exact (integral_composedValue_bayesianFromJoint_of_continuous s hpi hv).trans hprimary
  · intro σ hσ hvalue
    rw [integral_composedValue_bayesianFromJoint_of_continuous s hpi
      (continuous_norm.pow 2),
      ← integral_v_fst_jointFromBayesian_of_continuous s σ (continuous_norm.pow 2)]
    apply hmin (jointFromBayesian s σ) (isFeasibleJoint_jointFromBayesian s hσ)
    rw [integral_v_fst_jointFromBayesian_of_continuous s σ hv, hvalue,
      integral_composedValue_bayesianFromJoint_of_continuous s hpi hv, hprimary]

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary
