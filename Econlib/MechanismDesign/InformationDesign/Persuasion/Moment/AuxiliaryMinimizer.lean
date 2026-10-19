/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Basic

/-!
# Auxiliary minimizers of moment persuasion

An auxiliary minimizer is a feasible joint law attaining the sender's primal value and minimizing
its expected squared posterior moment among all laws attaining that value.

## Main definitions

* `IsAuxiliaryMinimizer`: A primal optimum of minimum expected squared posterior moment.

## Tags

persuasion, moment persuasion, auxiliary minimization
-/

@[expose] public section

open MeasureTheory

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment

open Econlib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable {n : ℕ}

/-- `pi` is auxiliary-minimal if, among all primal-optimal feasible joints, it minimizes the
average squared norm of the posterior moment. -/
def IsAuxiliaryMinimizer (s : MomentSetup Ω n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) : Prop :=
  pi ∈ feasibleJoint s ∧
  (∫ p, v p.1 ∂pi.toMeasure = momentPrimal s v) ∧
  ∀ pi' ∈ feasibleJoint s,
    (∫ p, v p.1 ∂pi'.toMeasure = momentPrimal s v) →
    ∫ p, ‖p.1‖ ^ 2 ∂pi.toMeasure ≤ ∫ p, ‖p.1‖ ^ 2 ∂pi'.toMeasure

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment
