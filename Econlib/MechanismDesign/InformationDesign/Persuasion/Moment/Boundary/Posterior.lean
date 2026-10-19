/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Duality.Perturbation
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.CompositionLipschitz

/-!
# Continuity of posterior moments

Posterior moments vary continuously with beliefs on the compact state space.

## Main statements

* `MomentSetup.continuous_posteriorMoment`: Posterior moments vary continuously with beliefs.

## Tags

persuasion, posterior, moment, continuity
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped BoundedContinuousFunction

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment

open Econlib.Probability

open Econlib.MechanismDesign.InformationDesign.Persuasion.Duality

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
variable {n : ℕ}

omit [T2Space Ω] [SecondCountableTopology Ω] in
/-- The vector of posterior moments varies continuously with the posterior distribution. -/
lemma MomentSetup.continuous_posteriorMoment (s : MomentSetup Ω n) :
    Continuous s.posteriorMoment := by
  rw [show s.posteriorMoment = (WithLp.toLp 2) ∘
      (fun μ : ProbDist Ω => fun i => (s.posteriorMoment μ).ofLp i) from rfl]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  let f : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun ω => (s.m ω).ofLp i,
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp s.m_continuous)⟩
  have h_eq : (fun μ : ProbDist Ω => (s.posteriorMoment μ).ofLp i) =
      (fun μ : ProbDist Ω => ∫ ω, f ω ∂μ.toMeasure) := by
    funext μ
    exact s.posteriorMoment_ofLp μ i
  rw [h_eq]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment
