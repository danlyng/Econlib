/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.Math.Analysis.Convex.ChordDerivative
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.OptimalDualPrice

/-!
# Contact on the support of a limiting optimal moment law

Convex prices that majorize vanishing quadratic perturbations yield supporting tangent inequalities
at points where the prices converge to the payoff. Almost-sure convergence under a moment law then
identifies the tangent envelope with the payoff throughout the law's support.

## Main statements

* `tangent_le_of_convex_perturbation_limit`: convergence at two points bounds the payoff tangent at
  the first by the payoff at the second.
* `pStar_eq_on_support_of_ae_tendsto`: almost-sure price convergence identifies the tangent
  envelope with the payoff on the support of the moment law.

## Tags

convexity, moment problems, support, tangent inequalities
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier

/-- At two contact points of a sequence of convex majorants of vanishing quadratic perturbations,
the payoff tangent at the first point lies below the payoff at the second. -/
theorem tangent_le_of_convex_perturbation_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {v : E → ℝ} {p : ℕ → E → ℝ} {ε : ℕ → ℝ}
    (hp : ∀ k, ConvexOn ℝ X (p k))
    (hmajor : ∀ k z, z ∈ X → v z - ε k * ‖z‖ ^ 2 ≤ p k z)
    (hε : Tendsto ε atTop (nhds 0)) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) (hv : DifferentiableAt ℝ v x)
    (hpx : Tendsto (fun k => p k x) atTop (nhds (v x)))
    (hpy : Tendsto (fun k => p k y) atTop (nhds (v y))) :
    v x + (fderiv ℝ v x) (y - x) ≤ v y := by
  let γ : ℝ → E := fun t => x + t • (y - x)
  have hγ_combo (t : ℝ) : γ t = (1 - t) • x + t • y := by
    simp only [γ, smul_sub, sub_smul, one_smul]
    abel
  have hchord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      v (γ t) ≤ (1 - t) * v x + t * v y := by
    have hmem : γ t ∈ X := by
      rw [hγ_combo]
      exact (hp 0).1 hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hleft : Tendsto (fun k => v (γ t) - ε k * ‖γ t‖ ^ 2) atTop
        (nhds (v (γ t))) := by
      simpa using tendsto_const_nhds.sub (hε.mul_const (‖γ t‖ ^ 2))
    apply le_of_tendsto_of_tendsto' hleft
      ((hpx.const_mul (1 - t)).add (hpy.const_mul t))
    intro k
    apply (hmajor k _ hmem).trans
    rw [hγ_combo]
    exact (hp k).2 hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hderiv := fderiv_apply_le_sub_of_chord_le hv hchord
  linarith

/-- Almost-sure convergence of convex perturbed prices to a continuously differentiable payoff
identifies its tangent envelope with the payoff on the entire support of the moment law. -/
theorem pStar_eq_on_support_of_ae_tendsto
    {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    {p : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℕ → ℝ}
    (hp : ∀ k, ConvexOn ℝ X (p k))
    (hmajor : ∀ k z, z ∈ X → v z - ε k * ‖z‖ ^ 2 ≤ p k z)
    (hε : Tendsto ε atTop (nhds 0))
    (hνX : ∀ᵐ x ∂ν, x ∈ X)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun k => p k x) atTop (nhds (v x))) :
    ∀ y ∈ ν.support, pStar v ν.support y = v y := by
  have htan_ae : ∀ᵐ x ∂ν, ∀ y ∈ ν.support,
      v x + (fderiv ℝ v x) (y - x) ≤ v y := by
    filter_upwards [hνX, hlim] with x hx hpx
    have hclosed : IsClosed {y | v x + (fderiv ℝ v x) (y - x) ≤ v y} :=
      isClosed_le (continuous_const.add ((fderiv ℝ v x).continuous.comp
        (continuous_id.sub continuous_const))) hv.continuous
    apply ν.support_subset_of_isClosed hclosed
    filter_upwards [hνX, hlim] with y hy hpy
    exact tangent_le_of_convex_perturbation_limit hp hmajor hε hx hy
      (hv.differentiable one_ne_zero x) hpx hpy
  intro y hy
  have htan : ∀ x ∈ ν.support, v x + (fderiv ℝ v x) (y - x) ≤ v y := by
    have hcont : Continuous (fun x => v x + (fderiv ℝ v x) (y - x)) := by
      exact hv.continuous.add ((hv.continuous_fderiv_apply one_ne_zero).comp
        (continuous_id.prodMk (continuous_const.sub continuous_id)))
    apply ν.support_subset_of_isClosed (isClosed_le hcont continuous_const)
    filter_upwards [htan_ae] with x hx
    exact hx y hy
  have hne : ((fun x => v x + (fderiv ℝ v x) (y - x)) '' ν.support).Nonempty :=
    ⟨_, mem_image_of_mem _ hy⟩
  have hbdd : BddAbove ((fun x => v x + (fderiv ℝ v x) (y - x)) '' ν.support) := by
    refine ⟨v y, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact htan x hx
  apply le_antisymm
  · exact csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact htan x hx)
  · have hself := le_csSup hbdd (mem_image_of_mem
      (fun x => v x + (fderiv ℝ v x) (y - x)) hy)
    simpa [pStar] using hself

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier
