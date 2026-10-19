/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary.Existence
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.ExtremePoints.SupportCell

/-!
# Auxiliary minimizers and cell-conditional data

This file establishes the existence of auxiliary-minimal feasible joints for the moment-persuasion
problem, and provides the structures (`SameCellCompetitor`, `CellConditionalData`) that package
cell-conditional data for the extreme-point structure theorem.

## Main definitions

* `SameCellCompetitor`: A probability measure competing with a cell-conditional measure, matching
  its Ω-marginal and satisfying the local martingale identity within the contact graph.
* `CellConditionalData`: The conditional measure on a contact cell together with its support,
  martingale, auxiliary minimality, and barycentric decomposability properties.

## Main statements

* `pos_cell_fst_ball_of_mem_Sx`: Positive cell-conditional first-marginal mass in any open ball
  around a point of `Sx`.
* `exists_auxiliary_minimizer_with_active_set`: Existence of a primal-optimal, auxiliary-minimal
  feasible joint together with an active-set witnessing `ConditionM`.

## References

* Dworczak, Piotr, and Anton Kolotilin. 2024. “The Persuasion Duality.” *Theoretical Economics* 19
  (4): 1701–55. [https://doi.org/10.3982/te5900](https://doi.org/10.3982/te5900).

## Tags

persuasion, moment persuasion, extreme points, auxiliary minimization
-/

@[expose] public section

open MeasureTheory Set Real
open scoped NNReal Topology ProbabilityTheory

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment

open Econlib.Probability
open Econlib.MechanismDesign.InformationDesign.Persuasion.Duality

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable {n : ℕ}
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
  [TopologicalSpace.PseudoMetrizableSpace Ω] [Inhabited Ω]

/-! ### Cell-conditional interfaces -/

/-- A same-cell competitor to a cell-conditional measure `rho`: A probability measure `rho'` whose
Ω-marginal matches `rho`, whose first marginal is X-supported, that satisfies the local martingale
identity, and whose support is contained in the contact graph `{(x, ω) : s.m ω ∈ Γ_x}`. -/
structure SameCellCompetitor
    (s : MomentSetup Ω n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (rho rho' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) : Prop where
  /-- Ω-marginal preserved. -/
  same_snd_marginal :
    (ProbDist.map rho' Prod.snd measurable_snd).toMeasure =
      (ProbDist.map rho Prod.snd measurable_snd).toMeasure
  /-- First marginal supported on `s.X`. -/
  fst_supportsOn_X :
    rho'.toMeasure ((Prod.fst ⁻¹' s.X)ᶜ) = 0
  /-- Local martingale identity (vector form). -/
  local_martingale :
    ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ∫ p in A ×ˢ (Set.univ : Set Ω), (s.m p.2 - p.1) ∂rho'.toMeasure = 0
  /-- Support lies in the contact graph: `s.m ω ∈ Γ_x` for `rho'`-a.e. `(x, ω)`. -/
  contact_support :
    ∀ᵐ p ∂rho'.toMeasure, s.m p.2 ∈ Gamma_x s v S p.1

/-- Cell-conditional data at a moment `x₀`: The conditional measure `rho := π(· | relint(Γ_{x₀}))`
on `ℝⁿ × Ω` together with its support, martingale, auxiliary minimality, and barycentric
decomposability properties. -/
structure CellConditionalData
    (s : MomentSetup Ω n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω))
    (x₀ : EuclideanSpace ℝ (Fin n)) where
  /-- The cell-conditional probability measure `π(· | relint(Γ_{x₀}))`. -/
  rho : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)
  /-- State-side support in `Γ_{x₀}`. -/
  m_state_mem_cell :
    ∀ᵐ p ∂rho.toMeasure,
      s.m p.2 ∈ Gamma_x s v S x₀
  /-- First-marginal support inside `Sx_{x₀}`. -/
  fst_support_subset_Sx :
    (ProbDist.map rho Prod.fst measurable_fst).toMeasure.support ⊆
      Sx s v S pi x₀
  /-- Pointwise neighborhood positivity on `Sx_{x₀}`. -/
  fst_marginal_pos_on_Sx :
    ∀ {y : EuclideanSpace ℝ (Fin n)}, y ∈ Sx s v S pi x₀ →
      ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, U ∈ nhds y →
        0 < (ProbDist.map rho Prod.fst measurable_fst).toMeasure U
  /-- Local martingale identity in vector form. -/
  local_martingale :
    ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
      ∫ p in A ×ˢ (Set.univ : Set Ω), (s.m p.2 - p.1) ∂rho.toMeasure = 0
  /-- Cell-local auxiliary minimality. -/
  local_aux_min :
    ∀ rho' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω),
      SameCellCompetitor s v S x₀ rho rho' →
        ∫ p, ‖p.1‖ ^ 2 ∂rho.toMeasure ≤
          ∫ p, ‖p.1‖ ^ 2 ∂rho'.toMeasure
  /-- Conditional barycentric decomposability.

  For every non-extreme point `x' ∈ Sx_{x₀} \ ext(closure(conv(Sx_{x₀})))`, there exists a nonzero
  finite sub-measure `α` of the cell-conditional first marginal
  `ν_{cell} := (rho.map Prod.fst).toMeasure` satisfying

  * `α ≤ ν_{cell}` (sub-measure of the cell-conditional first marginal),
  * `α (Sx_{x₀})ᶜ = 0` (concentrated on `Sx_{x₀}`),
  * `α {x'} = 0` (no atom at the bad point itself),
  * `∫ z dα(z) = α(univ).toReal • x'` (the barycenter of `α / α(univ)` is `x'`). -/
  barycentric_decomposability :
    ∀ x' ∈ Sx s v S pi x₀,
      x' ∉ Set.extremePoints ℝ (closure (convexHull ℝ (Sx s v S pi x₀))) →
        ∃ α : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)),
          α ≠ 0 ∧
          α ≤ (ProbDist.map rho Prod.fst measurable_fst).toMeasure ∧
          α ((Sx s v S pi x₀)ᶜ) = 0 ∧
          α {x'} = 0 ∧
          ∫ z, z ∂α = (α Set.univ).toReal • x'

omit [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
  [TopologicalSpace.PseudoMetrizableSpace Ω] [Inhabited Ω] in
/-- The cell-conditional first-marginal measure has positive mass on every open ball around a point
of `Sx`. Per-cell analog of `pos_piX_ball_of_mem_Sx`. -/
lemma pos_cell_fst_ball_of_mem_Sx
    {s : MomentSetup Ω n}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (cell : CellConditionalData s v S pi x₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Sx s v S pi x₀)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < (ProbDist.map cell.rho Prod.fst measurable_fst).toMeasure
          (Metric.ball y δ) :=
  cell.fst_marginal_pos_on_Sx hy (Metric.ball_mem_nhds y hδ)

/-- For a `C¹` value function `v` and a suitable prior, there exists a primal-optimal feasible
joint `π_aux` that is auxiliary-minimal (`IsAuxiliaryMinimizer`) and an active set
`S ⊆ S_star s v S` witnessing `ConditionM s v π_aux S`. -/
lemma exists_auxiliary_minimizer_with_active_set
    (s : MomentSetup Ω n) (hm_lip : s.IsCoordLipschitz)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {L : NNReal}
    (hv_lip : LipschitzWith L v)
    (hv_C1 : ContDiff ℝ 1 v)
    (hv_bdd : ∃ M, ∀ x, |v x| ≤ M)
    (hV_meas : Measurable (s.composedValue v))
    (hV_usc : UpperSemicontinuous (s.composedValue v))
    (h_pcheck_lip : ∀ {p : Ω → ℝ} {K : NNReal},
      LipschitzWith K p → LipschitzOnWith K (convexRoof s p) s.X)
    [s.prior.toMeasure.IsOpenPosMeasure]
    (h_dense : s.X ⊆ closure (Set.range s.m)) :
    ∃ pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω),
    ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      IsAuxiliaryMinimizer s v pi ∧
      ConditionM s v pi S ∧
      S ⊆ S_star s v S := by
  obtain ⟨pi_aux, hpi_aux_feas, hpi_aux_val, hpi_aux_min⟩ :=
    Boundary.exists_auxiliary_minimizer s hv_lip.continuous
  obtain ⟨S, hM, hS_sub⟩ :=
    (optimality_iff_M_with_Sstar s hm_lip hv_lip hv_C1 hv_lip.continuous.measurable hv_bdd
        hv_lip.continuous.upperSemicontinuous hV_meas hV_usc h_pcheck_lip pi_aux hpi_aux_feas
        h_dense).mp hpi_aux_val
  refine ⟨pi_aux, S, ⟨hpi_aux_feas, hpi_aux_val, hpi_aux_min⟩, hM, hS_sub⟩

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment
