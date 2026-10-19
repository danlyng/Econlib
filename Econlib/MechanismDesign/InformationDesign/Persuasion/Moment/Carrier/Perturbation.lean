/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.JointBridge
public import Econlib.Optimization.Penalization

/-!
# Quadratic perturbations of moment persuasion

A vanishing penalty on the squared norm of posterior means selects a primary optimum with minimal
second moment. Along a convergent sequence of perturbed optimizers, its normalized perturbed
objective gap tends to zero.

## Main statements

* `exists_auxiliary_minimizer_penalized`: applies quadratic penalties to moment persuasion and
  obtains convergence to an auxiliary-minimizing experiment.

## Tags

information design, persuasion, moments, optimization
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier

open Econlib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable {n : ℕ}

variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

/-- Quadratic penalties select an auxiliary-optimal experiment. The selected perturbed experiments
converge to it, their second moments converge, and its normalized perturbed payoff loss vanishes. -/
theorem exists_auxiliary_minimizer_penalized (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∃ pi, IsAuxiliaryMinimizer s v pi ∧
      ∃ ε : ℕ → ℝ, ∃ z : ℕ → ProbDist (EuclideanSpace ℝ (Fin n) × Ω),
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, z k ∈ feasibleJoint s ∧
        ∫ p, (v p.1 - ε k * ‖p.1‖ ^ 2) ∂(z k).toMeasure =
          momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2)) ∧
      Tendsto z atTop (𝓝 pi) ∧
      Tendsto (fun k => ∫ p, ‖p.1‖ ^ 2 ∂(z k).toMeasure) atTop
        (𝓝 (∫ p, ‖p.1‖ ^ 2 ∂pi.toMeasure)) ∧
      Tendsto (fun k =>
        (momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2) -
          (∫ p, (v p.1 - ε k * ‖p.1‖ ^ 2) ∂pi.toMeasure)) / ε k)
        atTop (𝓝 0) := by
  let f := fun pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
    ∫ p, v p.1 ∂pi.toMeasure
  let g := fun pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
    ∫ p, ‖p.1‖ ^ 2 ∂pi.toMeasure
  have hf : ContinuousOn f (feasibleJoint s) := Boundary.continuousOn_integral_fst s hv
  have hg : ContinuousOn g (feasibleJoint s) :=
    Boundary.continuousOn_integral_fst s (continuous_norm.pow 2)
  obtain ⟨pi, hpi, ε, z, hεpos, hεlim, hz, hzlim, hmax, hmin, hgap⟩ :=
    Econlib.Optimization.exists_penalized_maximizers (Boundary.isCompact_feasibleJoint s)
      (Boundary.feasibleJoint_nonempty s) hf hg
  have hpi_value : f pi = momentPrimal s v :=
    integral_eq_momentPrimal_of_maximizer s hpi hmax
  have haux : IsAuxiliaryMinimizer s v pi := by
    refine ⟨hpi, hpi_value, fun rho hrho hvalue => ?_⟩
    exact hmin rho hrho (hvalue.trans hpi_value.symm)
  have hlinear : ∀ rho ∈ feasibleJoint s, ∀ a : ℝ,
      ∫ p, (v p.1 - a * ‖p.1‖ ^ 2) ∂rho.toMeasure = f rho - a * g rho := by
    intro rho hrho a
    rw [integral_sub (Boundary.integrable_v_fst_of_continuous s rho hrho.fst_supportsOn hv)
      ((Boundary.integrable_v_fst_of_continuous s rho hrho.fst_supportsOn
        (continuous_norm.pow 2)).const_mul a), integral_const_mul]
  have hz_value : ∀ k,
      ∫ p, (v p.1 - ε k * ‖p.1‖ ^ 2) ∂(z k).toMeasure =
        momentPrimal s (fun x => v x - ε k * ‖x‖ ^ 2) := by
    intro k
    apply integral_eq_momentPrimal_of_maximizer s
      (v := fun x => v x - ε k * ‖x‖ ^ 2) (hz k).1
    intro rho hrho
    rw [hlinear rho hrho, hlinear (z k) (hz k).1]
    exact (hz k).2 rho hrho
  refine ⟨pi, haux, ε, z, hεpos, hεlim, fun k => ⟨(hz k).1, hz_value k⟩,
    hzlim, ?_, ?_⟩
  · exact (hg pi hpi).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hzlim, .of_forall fun k => (hz k).1⟩)
  · convert hgap using 1
    ext k
    rw [← hz_value k, hlinear (z k) (hz k).1, hlinear pi hpi]

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier
