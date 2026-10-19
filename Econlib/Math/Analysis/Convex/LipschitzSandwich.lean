/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Convex Lipschitz intermediate functions

A Lipschitz function dominated by a bounded-below convex function on a nonempty convex set admits a
convex Lipschitz intermediate function on the entire normed space. The intermediate function has
the same Lipschitz constant as the lower function.

## Main statements

* `exists_convex_lipschitz_sandwich`: a convex Lipschitz intermediate function exists between the
  two functions on the convex set.

## Tags

convexity, Lipschitz, infimal convolution
-/

@[expose] public section

open Set

open scoped NNReal

/-- A Lipschitz function below a bounded-below convex function on a nonempty convex set admits a
convex Lipschitz intermediate function. -/
theorem exists_convex_lipschitz_sandwich
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} (hX : X.Nonempty) {f g : E → ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f X) (hg : ConvexOn ℝ X g)
    (hfg : ∀ x ∈ X, f x ≤ g x) (hg_bdd : BddBelow (g '' X)) :
    ∃ p : E → ℝ, ConvexOn ℝ univ p ∧ LipschitzWith L p ∧
      (∀ x ∈ X, f x ≤ p x) ∧ (∀ x ∈ X, p x ≤ g x) := by
  let S : E → Set ℝ := fun x => (fun y => g y + (L : ℝ) * ‖x - y‖) '' X
  let p : E → ℝ := fun x => sInf (S x)
  have hS_nonempty (x : E) : (S x).Nonempty := hX.image _
  have hS_bddBelow (x : E) : BddBelow (S x) := by
    obtain ⟨b, hb⟩ := hg_bdd
    refine ⟨b, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    exact (hb (mem_image_of_mem g hy)).trans
      (le_add_of_nonneg_right (mul_nonneg L.coe_nonneg (norm_nonneg _)))
  have hp_le (x y : E) (hy : y ∈ X) : p x ≤ g y + (L : ℝ) * ‖x - y‖ :=
    csInf_le (hS_bddBelow x) (mem_image_of_mem _ hy)
  have hp_lower (x : E) {b : ℝ} (hb : ∀ y ∈ X, b ≤ g y + (L : ℝ) * ‖x - y‖) :
      b ≤ p x :=
    le_csInf (hS_nonempty x) (by
      rintro z ⟨y, hy, rfl⟩
      exact hb y hy)
  have hp_near (x : E) {δ : ℝ} (hδ : 0 < δ) :
      ∃ y ∈ X, g y + (L : ℝ) * ‖x - y‖ < p x + δ := by
    obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ :=
      exists_lt_of_csInf_lt (hS_nonempty x) (show p x < p x + δ by linarith)
    exact ⟨y, hy, hz⟩
  have hp_diff (x z : E) : p x - p z ≤ (L : ℝ) * ‖x - z‖ := by
    have hlow : p x - (L : ℝ) * ‖x - z‖ ≤ p z := by
      apply hp_lower
      intro y hy
      have hnorm : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        simpa [dist_eq_norm] using dist_triangle x z y
      have hmul := mul_le_mul_of_nonneg_left hnorm L.coe_nonneg
      have hle := hp_le x y hy
      linarith
    linarith
  have hp_lip : LipschitzWith L p := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨hp_diff x z, by simpa [norm_sub_rev] using hp_diff z x⟩
  have hp_convex : ConvexOn ℝ univ p := by
    refine ⟨convex_univ, ?_⟩
    intro x _ z _ a b ha hb hab
    simp only [smul_eq_mul]
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨y, hy, hyl⟩ := hp_near x hδ
    obtain ⟨w, hw, hwl⟩ := hp_near z hδ
    have hyw := hg.1 hy hw ha hb hab
    have hp_bound := hp_le (a • x + b • z) (a • y + b • w) hyw
    have hg_bound := hg.2 hy hw ha hb hab
    have hnorm : ‖a • x + b • z - (a • y + b • w)‖ ≤
        a * ‖x - y‖ + b * ‖z - w‖ := by
      calc
        _ = ‖a • (x - y) + b • (z - w)‖ := by
          congr 1
          module
        _ ≤ ‖a • (x - y)‖ + ‖b • (z - w)‖ := norm_add_le _ _
        _ = _ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
    have hmul := mul_le_mul_of_nonneg_left hnorm L.coe_nonneg
    have hay := mul_le_mul_of_nonneg_left hyl.le ha
    have hbw := mul_le_mul_of_nonneg_left hwl.le hb
    simp only [smul_eq_mul] at hg_bound
    nlinarith
  refine ⟨p, hp_convex, hp_lip, ?_, ?_⟩
  · intro x hx
    apply hp_lower
    intro y hy
    have hdist := hf.dist_le_mul x hx y hy
    rw [Real.dist_eq, dist_eq_norm] at hdist
    have hle := (le_abs_self (f x - f y)).trans hdist
    have hfg_y := hfg y hy
    linarith
  · intro x hx
    simpa using hp_le x x hx
