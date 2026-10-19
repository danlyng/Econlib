/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.Math.Analysis.StrictJensenNormSq
public import Mathlib.Analysis.Convex.Extreme

/-!
# Extreme points of a carrier

This file characterizes carriers by the extreme points of their convex hull. A carrier on which
convex functions converge pointwise to a strictly concave function is exactly that extreme-point
set. A vanishing normalized quadratic perturbation gap gives a corresponding characterization
when payoffs are affine on the carrier.

## Main statements

- `eq_extremePoints_convexHull_of_tendsto_strictConcaveOn`: pointwise convergence to a strictly
  concave function characterizes the extreme points of the carrier's convex hull.
- `strictConvexOn_norm_sq`: the squared norm is strictly convex in a real inner-product space.
- `eq_extremePoints_convexHull_of_normalized_gap_tendsto`: a normalized quadratic gap condition
  gives the same characterization for affine payoffs.

## Tags

convexity, extreme points, strict concavity
-/

@[expose] public section

open Set Filter

/-- A carrier on which convex functions converge to a strictly concave function consists exactly of
the extreme points of its convex hull. No closure is taken. -/
theorem eq_extremePoints_convexHull_of_tendsto_strictConcaveOn
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X A : Set E} {f : ℕ → E → ℝ} {g : E → ℝ}
    (hAX : A ⊆ X) (hf : ∀ k, ConvexOn ℝ X (f k))
    (hg : StrictConcaveOn ℝ X g)
    (hlim : ∀ x ∈ A, Tendsto (fun k => f k x) atTop (nhds (g x))) :
    A = extremePoints ℝ (convexHull ℝ A) := by
  let T : Set E := {x | x ∈ X ∧ ∃ (r : ℕ → ℝ) (c : ℝ),
    (∀ k, f k x ≤ r k) ∧ Tendsto r atTop (nhds c) ∧ c ≤ g x}
  have hAT : A ⊆ T := by
    intro x hx
    exact ⟨hAX hx, (fun k => f k x), g x, fun _ => le_rfl, hlim x hx, le_rfl⟩
  have hT : Convex ℝ T := by
    rintro y ⟨hyX, r, c, hyr, hrc, hcg⟩ z ⟨hzX, s, d, hzs, hsd, hdg⟩ a b ha hb hab
    refine ⟨hg.1 hyX hzX ha hb hab, (fun k => a * r k + b * s k),
      a * c + b * d, ?_, (hrc.const_mul a).add (hsd.const_mul b), ?_⟩
    · intro k
      exact ((hf k).2 hyX hzX ha hb hab).trans (by
        simpa only [smul_eq_mul] using add_le_add (mul_le_mul_of_nonneg_left (hyr k) ha)
          (mul_le_mul_of_nonneg_left (hzs k) hb))
    · exact (add_le_add (mul_le_mul_of_nonneg_left hcg ha)
        (mul_le_mul_of_nonneg_left hdg hb)).trans (hg.concaveOn.2 hyX hzX ha hb hab)
  have hHullT := convexHull_min hAT hT
  apply Subset.antisymm ?_ extremePoints_convexHull_subset
  intro x hx
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ A hx, ?_⟩
  intro y hy z hz hsegment
  rcases hHullT hy with ⟨hyX, r, c, hyr, hrc, hcg⟩
  rcases hHullT hz with ⟨hzX, s, d, hzs, hsd, hdg⟩
  rcases hsegment with ⟨a, b, ha, hb, hab, hxy⟩
  have hle : g x ≤ a * c + b * d := by
    apply le_of_tendsto_of_tendsto' (hlim x hx)
      ((hrc.const_mul a).add (hsd.const_mul b))
    intro k
    rw [← hxy]
    exact ((hf k).2 hyX hzX ha.le hb.le hab).trans (by
      simpa only [smul_eq_mul] using add_le_add (mul_le_mul_of_nonneg_left (hyr k) ha.le)
        (mul_le_mul_of_nonneg_left (hzs k) hb.le))
  have hyz : y = z := by
    by_contra hne
    have hlt := hg.2 hyX hzX hne ha hb hab
    rw [hxy] at hlt
    have hbound := add_le_add (mul_le_mul_of_nonneg_left hcg ha.le)
      (mul_le_mul_of_nonneg_left hdg hb.le)
    simp only [smul_eq_mul] at hlt
    linarith
  subst z
  simpa [← add_smul, hab] using hxy

/-- The squared norm is strictly convex in a real inner-product space. -/
theorem strictConvexOn_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ (univ : Set E) (fun x => ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hnontriv : ∃ i : Fin 2, (![x, y] : Fin 2 → E) i ≠ a • x + b • y := by
    by_contra! heq
    exact hxy ((heq 0).trans (heq 1).symm)
  simpa [Fin.sum_univ_two, smul_eq_mul] using
    (strict_Jensen_norm_sq (yi := ![x, y]) (lam := ![a, b])
      (by intro i; fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_two] using hab)
      (by simp [Fin.sum_univ_two]) hnontriv)

/-- If the normalized quadratic perturbation gaps of convex prices vanish on a carrier where
payoffs are affine, that carrier consists exactly of the extreme points of its convex hull. -/
theorem eq_extremePoints_convexHull_of_normalized_gap_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X A : Set E} {p : ℕ → E → ℝ} {v : E → ℝ} {ε : ℕ → ℝ}
    (ℓ : E →ᵃ[ℝ] ℝ) (hAX : A ⊆ X) (hp : ∀ k, ConvexOn ℝ X (p k))
    (hε : ∀ k, 0 < ε k) (hv : ∀ x ∈ A, v x = ℓ x)
    (hgap : ∀ x ∈ A, Tendsto
      (fun k => (p k x - v x + ε k * ‖x‖ ^ 2) / ε k) atTop (nhds 0)) :
    A = extremePoints ℝ (convexHull ℝ A) := by
  have hℓ : ConcaveOn ℝ X ℓ := by
    rw [ℓ.decomp]
    exact (ℓ.linear.concaveOn (hp 0).1).add (concaveOn_const (ℓ 0) (hp 0).1)
  apply eq_extremePoints_convexHull_of_tendsto_strictConcaveOn hAX
    (f := fun k x => (ε k)⁻¹ * (p k x - ℓ x))
    (g := fun x => -(‖x‖ ^ 2))
  · intro k
    exact (hp k |>.sub hℓ).smul (inv_nonneg.mpr (hε k).le)
  · exact strictConvexOn_norm_sq.neg.subset (subset_univ X) (hp 0).1
  · intro x hx
    have hlim := (hgap x hx).sub_const (‖x‖ ^ 2)
    simp only [zero_sub] at hlim
    convert hlim using 1
    ext k
    rw [hv x hx]
    field_simp [(hε k).ne']
    ring
