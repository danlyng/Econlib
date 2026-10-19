/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Derivative bounds from chord inequalities

A differentiable function bounded above by an affine chord along a segment has a directional
derivative bounded by the chord slope at the initial endpoint. The chord bound is one-sided and
requires no open neighborhood of the segment's endpoint.

## Main statements

* `fderiv_apply_le_sub_of_chord_le`: an upper chord bounds the directional derivative.

## Tags

derivative, differential, chord, segment
-/

@[expose] public section

open Set Filter

open scoped Topology

/-- An upper affine chord along a segment bounds the directional derivative at its initial endpoint
by the chord slope. -/
theorem fderiv_apply_le_sub_of_chord_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x y : E} {c : ℝ} (hf : DifferentiableAt ℝ f x)
    (hchord : ∀ t ∈ Icc (0 : ℝ) 1,
      f (x + t • (y - x)) ≤ (1 - t) * f x + t * c) :
    (fderiv ℝ f x) (y - x) ≤ c - f x := by
  let γ : ℝ → E := fun t => x + t • (y - x)
  have hγ_zero : γ 0 = x := by simp [γ]
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    have hlinear : HasDerivAt (fun t : ℝ => t • (y - x)) (y - x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x)
    simpa using (hasDerivAt_const (0 : ℝ) x).add hlinear
  have hderiv : HasDerivAt (f ∘ γ) ((fderiv ℝ f x) (y - x)) 0 := by
    have hf_at : HasFDerivAt f (fderiv ℝ f x) (γ 0) := hγ_zero ▸ hf.hasFDerivAt
    exact hf_at.comp_hasDerivAt 0 hγ_deriv
  have hslope : Tendsto (fun t : ℝ => (f (γ t) - f x) / t)
      (𝓝[Ioi 0] 0) (𝓝 ((fderiv ℝ f x) (y - x))) := by
    refine hderiv.tendsto_slope_zero_right.congr' ?_
    filter_upwards with t
    simp [Function.comp_apply, hγ_zero, smul_eq_mul, div_eq_inv_mul]
  have hbound : ∀ᶠ t in 𝓝[Ioi (0 : ℝ)] 0, (f (γ t) - f x) / t ≤ c - f x := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht_upper ht_lower
    have ht_pos : 0 < t := ht_lower
    have hle := hchord t ⟨ht_pos.le, ht_upper.le⟩
    rw [div_le_iff₀ ht_pos]
    dsimp only [γ]
    nlinarith
  haveI : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  exact le_of_tendsto hslope hbound
