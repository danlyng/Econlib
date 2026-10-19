/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences

/-!
# Vanishing penalties on compact feasible sets

For two continuous objectives on a nonempty compact set, maximizers of the first objective minus a
vanishing positive multiple of the second have a subsequence converging to a primary maximizer that
minimizes the secondary objective among all primary maximizers. The limit's loss in the perturbed
objectives, divided by the penalty, tends to zero.

## Main statements

* `exists_penalized_maximizers`: constructs perturbed maximizers and their secondary-minimizing
  limit.

## Tags

optimization, penalty, compactness, lexicographic optimization
-/

@[expose] public section

open Set Filter

open scoped Topology

namespace Econlib.Optimization

/-- Vanishing continuous penalties select a secondary minimizer on a compact feasible set. The
normalized loss of that limit in the perturbed problems tends to zero. -/
theorem exists_penalized_maximizers
    {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {K : Set α} (hK : IsCompact K) (hne : K.Nonempty)
    {f g : α → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ∃ x ∈ K, ∃ ε : ℕ → ℝ, ∃ z : ℕ → α,
      (∀ k, 0 < ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, z k ∈ K ∧ ∀ y ∈ K, f y - ε k * g y ≤ f (z k) - ε k * g (z k)) ∧
      Tendsto z atTop (𝓝 x) ∧
      (∀ y ∈ K, f y ≤ f x) ∧
      (∀ y ∈ K, f y = f x → g x ≤ g y) ∧
      Tendsto (fun k => (f (z k) - ε k * g (z k) - (f x - ε k * g x)) / ε k)
        atTop (𝓝 0) := by
  classical
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδpos : ∀ k, 0 < δ k := by
    intro k
    dsimp [δ]
    positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ k, ∃ z ∈ K, ∀ y ∈ K, f y - δ k * g y ≤ f z - δ k * g z := by
    intro k
    exact hK.exists_isMaxOn hne (hf.sub (continuousOn_const.mul hg))
  choose w hwK hwmax using hex
  obtain ⟨x, hxK, φ, hφ, hφlim⟩ := hK.tendsto_subseq hwK
  let ε : ℕ → ℝ := δ ∘ φ
  let z : ℕ → α := w ∘ φ
  have hεpos : ∀ k, 0 < ε k := fun k => hδpos (φ k)
  have hεlim : Tendsto ε atTop (𝓝 0) := hδlim.comp hφ.tendsto_atTop
  have hzK : ∀ k, z k ∈ K := fun k => hwK (φ k)
  have hzmax : ∀ k, ∀ y ∈ K, f y - ε k * g y ≤ f (z k) - ε k * g (z k) :=
    fun k => hwmax (φ k)
  have hfz : Tendsto (fun k => f (z k)) atTop (𝓝 (f x)) :=
    (hf x hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hφlim, .of_forall hzK⟩)
  have hgz : Tendsto (fun k => g (z k)) atTop (𝓝 (g x)) :=
    (hg x hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hφlim, .of_forall hzK⟩)
  have hmax : ∀ y ∈ K, f y ≤ f x := by
    intro y hy
    have hl := (tendsto_const_nhds (x := f y) (f := atTop)).sub (hεlim.mul_const (g y))
    have hr := hfz.sub (hεlim.mul hgz)
    simpa using le_of_tendsto_of_tendsto hl hr (.of_forall fun k => hzmax k y hy)
  have hg_bound : ∀ k, ∀ y ∈ K, f y = f x → g (z k) ≤ g y := by
    intro k y hy heq
    have hpenalized_le := hzmax k y hy
    have hprimary_le := hmax (z k) (hzK k)
    have hpenalty_pos := hεpos k
    rw [heq] at hpenalized_le
    nlinarith
  have hmin : ∀ y ∈ K, f y = f x → g x ≤ g y := by
    intro y hy heq
    exact le_of_tendsto hgz (.of_forall fun k => hg_bound k y hy heq)
  refine ⟨x, hxK, ε, z, hεpos, hεlim, fun k => ⟨hzK k, hzmax k⟩,
    hφlim, hmax, hmin, ?_⟩
  have hdiff : Tendsto (fun k => g x - g (z k)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := g x)).sub hgz
  apply squeeze_zero (fun k => div_nonneg (sub_nonneg.mpr (hzmax k x hxK)) (hεpos k).le)
    (fun k => ?_) hdiff
  apply (div_le_iff₀ (hεpos k)).mpr
  have hprimary_le := hmax (z k) (hzK k)
  nlinarith

end Econlib.Optimization
