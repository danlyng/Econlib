/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.Math.Analysis.Convex.CarrierExtreme
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier.Contact
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier.Slack
public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.DifferentiableUniqueness

/-!
# Extreme posterior means on a full-measure carrier

For a continuously differentiable sender payoff, an auxiliary-optimal experiment admits a Borel
full-measure carrier of posterior means contained in the support of their law. The intersection of
this carrier with each contact cell, and with each cell's relative interior, consists exactly of
the extreme points of its convex hull. The carrier and convex hull are used without taking closure,
and the geometric conclusion requires no density assumption on the prior.

## Main statements

* `contact_subset_eq_extremePoints`: a subset of a contact cell with vanishing quadratic gaps
  consists exactly of the extreme points of its convex hull.
* `exists_auxiliary_minimizer_carrier_extremePoints`: an auxiliary-optimal experiment has a Borel
  full-measure carrier with the stated extreme-point property on contact cells and their relative
  interiors.

## Tags

information design, moment problems, extreme points, posterior means
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier

open Econlib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable {n : ℕ}

/-- Any subset of a contact cell on which the quadratic perturbation gaps vanish consists of
extreme points of its own convex hull. -/
theorem contact_subset_eq_extremePoints (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {T A : Set (EuclideanSpace ℝ (Fin n))}
    {p : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℕ → ℝ}
    (hp : ∀ k, ConvexOn ℝ s.X (p k)) (hε : ∀ k, 0 < ε k)
    (hcontact : ∀ y ∈ A, pStar v T y = v y)
    (hgap : ∀ y ∈ A, Tendsto
      (fun k => (p k y - v y + ε k * ‖y‖ ^ 2) / ε k) atTop (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) (hcell : A ⊆ Gamma_x s v T x) :
    A = extremePoints ℝ (convexHull ℝ A) := by
  let ℓ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    (fderiv ℝ v x).toLinearMap.toAffineMap +
      AffineMap.const ℝ _ (v x - (fderiv ℝ v x) x)
  apply eq_extremePoints_convexHull_of_normalized_gap_tendsto ℓ
    (fun y hy => (hcell hy).1) hp hε ?_ hgap
  intro y hy
  have h := (hcell hy).2
  rw [hcontact y hy] at h
  simpa [ℓ, map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h

variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

/-- An auxiliary-optimal experiment admits a Borel full-measure carrier whose intersection with
each contact cell, and with its relative interior, consists exactly of the extreme points of its
convex hull. No closure is taken of the carrier or its convex hull. The geometric conclusion
requires no density assumption on the prior. Contact-cell extremality is studied by Dworczak and
Kolotilin (2024, Theorem 8). -/
theorem exists_auxiliary_minimizer_carrier_extremePoints (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v) :
    ∃ (pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      IsAuxiliaryMinimizer s v pi ∧ MeasurableSet S ∧
      S ⊆ (pi.toMeasure.map Prod.fst).support ∧
      S ∈ ae (pi.toMeasure.map Prod.fst) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        S ∩ Gamma_x s v (pi.toMeasure.map Prod.fst).support x =
          extremePoints ℝ (convexHull ℝ
            (S ∩ Gamma_x s v (pi.toMeasure.map Prod.fst).support x)) ∧
        S ∩ intrinsicInterior ℝ (Gamma_x s v (pi.toMeasure.map Prod.fst).support x) =
          extremePoints ℝ (convexHull ℝ
            (S ∩ intrinsicInterior ℝ (Gamma_x s v (pi.toMeasure.map Prod.fst).support x))) := by
  obtain ⟨pi, hpi, ε, p, S, hεpos, hεlim, hp, hSmeas, hSX, hSsupp, hSae, hgap⟩ :=
    exists_auxiliary_minimizer_price_carrier s hv
  let μ := pi.toMeasure.map Prod.fst
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have hpconv : ∀ k, ConvexOn ℝ s.X (p k) :=
    fun k => (hp k).1.subset (subset_univ _) s.X_convex
  have hμX : ∀ᵐ x ∂μ, x ∈ s.X := by
    filter_upwards [hSae] with x hx
    exact hSX hx
  have hplim : ∀ᵐ x ∂μ, Tendsto (fun k => p k x) atTop (𝓝 (v x)) := by
    filter_upwards [hSae] with x hx
    have h := ((hgap x hx).mul hεlim).add
      ((tendsto_const_nhds (x := v x)).sub (hεlim.mul_const (‖x‖ ^ 2)))
    simp only [zero_mul, sub_zero, zero_add] at h
    convert h using 1
    ext k
    field_simp [(hεpos k).ne']
    ring
  have hcontact := pStar_eq_on_support_of_ae_tendsto hv μ hpconv
    (fun k => (hp k).2.2) hεlim hμX hplim
  have hgap' : ∀ x ∈ S, Tendsto
      (fun k => (p k x - v x + ε k * ‖x‖ ^ 2) / ε k) atTop (𝓝 0) := by
    intro x hx
    convert hgap x hx using 1
    ext k
    ring
  refine ⟨pi, S, hpi, hSmeas, hSsupp, hSae, fun x => ?_⟩
  constructor
  · exact contact_subset_eq_extremePoints s hpconv hεpos
      (fun y hy => hcontact y (hSsupp hy.1)) (fun y hy => hgap' y hy.1)
      x inter_subset_right
  · exact contact_subset_eq_extremePoints s hpconv hεpos
      (fun y hy => hcontact y (hSsupp hy.1)) (fun y hy => hgap' y hy.1)
      x (fun y hy => intrinsicInterior_subset hy.2)

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Carrier
