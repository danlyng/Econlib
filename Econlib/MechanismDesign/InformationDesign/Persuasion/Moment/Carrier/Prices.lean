/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.Contact
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.JointBridge
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Econlib.Math.Analysis.Convex.LipschitzSandwich
import Econlib.MechanismDesign.InformationDesign.Persuasion.Duality.Discretization.NoDualityGap
import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.ConvexRoof
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Convex prices on compact moment domains

This file relates the joint and posterior formulations of moment persuasion and constructs convex
price functions that majorize a sender payoff on the feasible moment domain. Under a Lipschitz
condition, their prior expectations can approach the optimal persuasion value arbitrarily closely.

## Main statements

* `momentPrimal_eq_concaveClosure_of_continuous`: joint and posterior formulations have equal value
  for continuous payoffs.
* `exists_approximate_convex_price`: a Lipschitz payoff on the moment domain has arbitrarily
  accurate convex majorants.
* `integral_convex_price_le_prior`: a feasible experiment has no greater expected convex price than
  the prior state distribution.
* `exists_approximate_convex_price_of_contDiff`: a continuously differentiable payoff admits
  arbitrarily accurate continuous convex prices.

## Tags

persuasion, information design, moment constraints, convexity, prices
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal BoundedContinuousFunction

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier

open Econlib.Probability
open Econlib.MechanismDesign.InformationDesign.Persuasion.Duality

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
variable {n : ℕ}

/-- Joint and posterior formulations have the same value for every continuous sender payoff. -/
lemma momentPrimal_eq_concaveClosure_of_continuous (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    momentPrimal s v = concaveClosure (s.composedValue v) s.prior := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure s.prior.toMeasure
  letI : Inhabited Ω := Classical.inhabited_of_nonempty inferInstance
  have hvalues :
      {y : ℝ | ∃ pi ∈ feasibleJoint s, y = ∫ p, v p.1 ∂pi.toMeasure} =
        {y : ℝ | ∃ τ ∈ feasiblePrimal s.prior,
          y = primalValue (s.composedValue v) τ} := by
    ext y
    constructor
    · rintro ⟨pi, hpi, rfl⟩
      refine ⟨bayesianFromJoint s pi, isBayesPlausible_bayesianFromJoint s hpi, ?_⟩
      exact (Boundary.integral_composedValue_bayesianFromJoint_of_continuous s hpi hv).symm
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨jointFromBayesian s τ, isFeasibleJoint_jointFromBayesian s hτ, ?_⟩
      exact (Boundary.integral_v_fst_jointFromBayesian_of_continuous s τ hv).symm
  exact congrArg sSup hvalues

/-- Convex continuous prices majorizing a payoff that is Lipschitz on the compact moment domain
approach its optimal persuasion value arbitrarily closely. -/
theorem exists_approximate_convex_price (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    {L : NNReal} (hv_lip : LipschitzOnWith L v s.X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ univ p ∧ LipschitzWith L p ∧
      (∀ x ∈ s.X, v x ≤ p x) ∧
      (∫ ω, p (s.m ω) ∂s.prior.toMeasure) < momentPrimal s v + δ := by
  have hV_cont : Continuous (s.composedValue v) := hv.comp s.continuous_posteriorMoment
  obtain ⟨M, hM⟩ := (s.X_compact.image hv).isBounded.exists_norm_le
  have hV_bdd : ∃ M, ∀ μ : ProbDist Ω, |s.composedValue v μ| ≤ M := by
    refine ⟨M, fun μ => ?_⟩
    exact hM _ (mem_image_of_mem v (s.posteriorMoment_mem_X μ))
  have hdual : momentPrimal s v = dualValue (s.composedValue v) s.prior :=
    (momentPrimal_eq_concaveClosure_of_continuous s hv).trans
      (noDualityGap hV_bdd hV_cont.upperSemicontinuous s.prior)
  have hD_ne : {y : ℝ | ∃ p ∈ feasibleDual (s.composedValue v),
      y = dualObjective s.prior p}.Nonempty := by
    refine ⟨M, fun _ => M, ⟨⟨0, LipschitzWith.const M⟩, ?_⟩, ?_⟩
    · intro μ
      simpa [ProbDist.expect] using (abs_le.mp (show |v (s.posteriorMoment μ)| ≤ M from
        hM _ (mem_image_of_mem v (s.posteriorMoment_mem_X μ)))).2
    · simp [dualObjective, ProbDist.expect]
  obtain ⟨z, ⟨q, hq, rfl⟩, hq_value⟩ := exists_lt_of_csInf_lt hD_ne
    (show dualValue (s.composedValue v) s.prior < momentPrimal s v + δ by rw [← hdual]; linarith)
  obtain ⟨K, hq_lip⟩ := hq.lipschitz
  have hq_int (μ : ProbDist Ω) : Integrable q μ.toMeasure :=
    hq_lip.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hroof_ge : ∀ x ∈ s.X, v x ≤ convexRoof s q x := by
    intro x hx
    obtain ⟨μ, hμ⟩ := s.feasible x hx
    have hne : {z : ℝ | ∃ ν : ProbDist Ω,
        s.posteriorMoment ν = x ∧ z = ProbDist.expect ν q}.Nonempty :=
      ⟨ProbDist.expect μ q, μ, hμ, rfl⟩
    apply le_csInf hne
    rintro z ⟨ν, hν, rfl⟩
    simpa [MomentSetup.composedValue, hν] using hq.majorizes ν
  have hroof_bdd : BddBelow (convexRoof s q '' s.X) := by
    refine ⟨-M, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have hbound : |v x| ≤ M := hM _ (mem_image_of_mem v hx)
    exact (abs_le.mp hbound).1.trans (hroof_ge x hx)
  obtain ⟨p, hp_convex, hp_lip, hp_ge, hp_le⟩ :=
    exists_convex_lipschitz_sandwich (s.X_interior.mono interior_subset) hv_lip
      (convexRoof_convexOn s hq_lip) hroof_ge hroof_bdd
  refine ⟨p, hp_convex, hp_lip, hp_ge, lt_of_le_of_lt ?_ hq_value⟩
  have hp_int : Integrable (fun ω => p (s.m ω)) s.prior.toMeasure :=
    (hp_lip.continuous.comp s.m_continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  apply integral_mono hp_int (hq_int s.prior)
  intro ω
  exact (hp_le _ (s.m_mem_X ω)).trans (convexRoof_le_lifted_p s hq_lip.continuous ω)

/-- A feasible experiment has lower expected convex price than the prior state distribution. -/
lemma integral_convex_price_le_prior (s : MomentSetup Ω n)
    {pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)} (hpi : pi ∈ feasibleJoint s)
    {p : EuclideanSpace ℝ (Fin n) → ℝ} (hp : Continuous p)
    (hpconv : ConvexOn ℝ s.X p) :
    (∫ z, p z.1 ∂pi.toMeasure) ≤ ∫ ω, p (s.m ω) ∂s.prior.toMeasure := by
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure s.prior.toMeasure
  letI : Inhabited Ω := Classical.inhabited_of_nonempty inferInstance
  let τ := bayesianFromJoint s pi
  have hτ : IsBayesPlausible s.prior τ := isBayesPlausible_bayesianFromJoint s hpi
  let statePrice : Ω →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hp.comp s.m_continuous⟩
  have hmean_int : Integrable (fun μ => p (s.posteriorMoment μ)) τ.toMeasure :=
    Boundary.integrable_composedValue_of_continuous s τ hp
  have hstate_cont : Continuous
      (fun μ : ProbDist Ω => ∫ ω, p (s.m ω) ∂μ.toMeasure) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction statePrice
  have hstate_int : Integrable
      (fun μ : ProbDist Ω => ∫ ω, p (s.m ω) ∂μ.toMeasure) τ.toMeasure :=
    hstate_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← Boundary.integral_composedValue_bayesianFromJoint_of_continuous s hpi hp]
  calc
    _ ≤ ∫ μ, ∫ ω, p (s.m ω) ∂μ.toMeasure ∂τ.toMeasure :=
      integral_mono hmean_int hstate_int
        (Boundary.price_posteriorMoment_le_integral s hp.continuousOn hpconv)
    _ = _ := hτ statePrice

/-- Continuously differentiable payoffs admit arbitrarily accurate continuous convex prices. -/
theorem exists_approximate_convex_price_of_contDiff (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ univ p ∧ Continuous p ∧
      (∀ x ∈ s.X, v x ≤ p x) ∧
      (∫ ω, p (s.m ω) ∂s.prior.toMeasure) < momentPrimal s v + δ := by
  obtain ⟨L, hL⟩ := hv.contDiffOn.exists_lipschitzOnWith (by norm_num) s.X_convex s.X_compact
  obtain ⟨p, hp_convex, hp_lip, hp_ge, hp_value⟩ :=
    exists_approximate_convex_price s hv.continuous hL hδ
  exact ⟨p, hp_convex, hp_lip.continuous, hp_ge, hp_value⟩

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier
