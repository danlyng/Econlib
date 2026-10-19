/-
Copyright (c) 2026 Daniel Lyng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Lyng
-/

module

public import Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.AuxiliaryMinimizer

/-!
# Auxiliary optimal signals on compact moment domains

For a continuous sender payoff on a compact moment domain, feasible martingale joint laws form a
nonempty compact set. A primary optimum minimizing the squared norm of posterior means exists.

## Main statements

* `isCompact_feasibleJoint`: Feasible martingale joint laws form a compact set.
* `exists_optimal_joint`: A continuous sender payoff attains its optimum.
* `exists_auxiliary_minimizer`: A primary optimum minimizes the expected squared norm of posterior
  means among primary optima.

## Tags

persuasion, compactness, martingale, auxiliary optimization
-/

@[expose] public section

open MeasureTheory Real Set

open scoped NNReal Topology ProbabilityTheory

namespace Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary

open Econlib.Probability

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω] [BorelSpace Ω]
variable {n : ℕ}
variable [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]

omit [T2Space Ω] in
/-- Martingale constraints are closed among joint laws supported on the compact moment domain. -/
lemma isClosed_supported_martingaleJoint (s : MomentSetup Ω n) :
    IsClosed {ν : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
      ν.toMeasure (Prod.fst ⁻¹' s.X) = 1 ∧
      ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) →
          ∀ i : Fin n, ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν.toMeasure = 0} := by
  classical
  have hX_closed : IsClosed (s.X : Set (EuclideanSpace ℝ (Fin n))) :=
    s.X_compact.isClosed
  have hC_closed :
      IsClosed (Prod.fst ⁻¹' s.X : Set (EuclideanSpace ℝ (Fin n) × Ω)) :=
    hX_closed.preimage continuous_fst
  have hK_supp_closed :
      IsClosed {ν : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
        ν.toMeasure (Prod.fst ⁻¹' s.X) = 1} := by
    rw [isClosed_iff_clusterPt]
    intro ν hν_cluster
    set F : Filter (ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) :=
      nhds ν ⊓ Filter.principal
        {ν' | ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1} with hF_def
    haveI hFNeBot : F.NeBot := hν_cluster
    have h_upper : ν.toMeasure (Prod.fst ⁻¹' s.X) ≤ 1 :=
      MeasureTheory.prob_le_one
    have h_limsup :
        Filter.limsup
          (fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
            (ν'.toMeasure (Prod.fst ⁻¹' s.X) : ENNReal)) F
          ≤ ν.toMeasure (Prod.fst ⁻¹' s.X) := by
      have htends :
          Filter.Tendsto (id : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) →
              ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) F (nhds ν) :=
        Filter.tendsto_id.mono_left inf_le_left
      exact MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
        htends hC_closed
    have h_one_le :
        (1 : ENNReal) ≤ Filter.limsup
          (fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
            (ν'.toMeasure (Prod.fst ⁻¹' s.X) : ENNReal)) F := by
      have h_eventually :
          ∀ᶠ ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) in F,
            (ν'.toMeasure (Prod.fst ⁻¹' s.X) : ENNReal) = 1 := by
        apply Filter.eventually_inf_principal.mpr
        filter_upwards with ν' hν'
        rw [hν']
      have h_eq :
          Filter.limsup
            (fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
              (ν'.toMeasure (Prod.fst ⁻¹' s.X) : ENNReal)) F
            = (1 : ENNReal) := by
        rw [Filter.limsup_congr h_eventually, Filter.limsup_const]
      exact h_eq.ge
    have h_one_le_ν : (1 : ENNReal) ≤ ν.toMeasure (Prod.fst ⁻¹' s.X) :=
      h_one_le.trans h_limsup
    exact le_antisymm h_upper h_one_le_ν
  -- A cutoff equal to one on the moment domain makes the martingale integrands bounded.
  obtain ⟨χcut, hχ_one, _, hχ_compactSupport, hχ_mem⟩ :=
    exists_continuous_one_zero_of_isCompact
      (s := (s.X : Set (EuclideanSpace ℝ (Fin n))))
      (t := (∅ : Set (EuclideanSpace ℝ (Fin n))))
      s.X_compact isClosed_empty (Set.disjoint_empty s.X)
  have hχ_le_one : ∀ x, χcut x ≤ 1 := fun x => (hχ_mem x).2
  have hχ_nn : ∀ x, 0 ≤ χcut x := fun x => (hχ_mem x).1
  have hχ_cont : Continuous (χcut : EuclideanSpace ℝ (Fin n) → ℝ) :=
    χcut.continuous
  have hΩ_compact : IsCompact (Set.univ : Set Ω) := isCompact_univ
  obtain ⟨Rm, hRm_nn, hRm_bd⟩ : ∃ Rm : ℝ, 0 ≤ Rm ∧ ∀ ω : Ω, ‖s.m ω‖ ≤ Rm := by
    obtain ⟨Rraw, hRraw⟩ :=
      (hΩ_compact.image s.m_continuous).isBounded.exists_norm_le
    refine ⟨max Rraw 0, le_max_right _ _, fun ω => ?_⟩
    exact (hRraw _ ⟨ω, trivial, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Rχ, hRχ_nn, hRχ_bd⟩ : ∃ Rχ : ℝ, 0 ≤ Rχ ∧
      ∀ x, x ∈ tsupport (χcut : _ → ℝ) → ‖x‖ ≤ Rχ := by
    obtain ⟨Rraw, hRraw⟩ := hχ_compactSupport.isBounded.exists_norm_le
    refine ⟨max Rraw 0, le_max_right _ _, fun x hx => ?_⟩
    exact (hRraw x hx).trans (le_max_left _ _)
  have hK_mart_closed :
      IsClosed {ν : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
        ν.toMeasure (Prod.fst ⁻¹' s.X) = 1 ∧
        ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) →
            ∀ i : Fin n,
              ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν.toMeasure = 0} := by
    rw [isClosed_iff_clusterPt]
    intro ν hν_cluster
    set F : Filter (ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) :=
      nhds ν ⊓ Filter.principal _ with hF_def
    haveI hF_NeBot : F.NeBot := hν_cluster
    have h_tend_id :
        Filter.Tendsto (id : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) →
            ProbDist (EuclideanSpace ℝ (Fin n) × Ω)) F (nhds ν) :=
      Filter.tendsto_id.mono_left inf_le_left
    have h_supp : ν.toMeasure (Prod.fst ⁻¹' s.X) = 1 := by
      have h_support_closed := hK_supp_closed
      rw [isClosed_iff_clusterPt] at h_support_closed
      apply h_support_closed ν
      have h_sub : {ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
          ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1 ∧
          ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) →
              ∀ i : Fin n,
                ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν'.toMeasure = 0} ⊆
          {ν' | ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1} := by
        intro ν' hν'
        exact hν'.1
      have hsubprinc :
          Filter.principal {ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
            ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1 ∧
            ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
              Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) →
                ∀ i : Fin n,
                  ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν'.toMeasure = 0} ≤
            Filter.principal
              {ν' | ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1} :=
        Filter.principal_mono.mpr h_sub
      refine ⟨?_⟩
      have h_le_supp : F ≤ nhds ν ⊓ Filter.principal
          {ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
            ν'.toMeasure (Prod.fst ⁻¹' s.X) = 1} := by
        rw [hF_def]
        exact inf_le_inf_left _ hsubprinc
      exact (Filter.NeBot.mono hF_NeBot h_le_supp).ne'
    refine ⟨h_supp, ?_⟩
    intro φ hφ_cont hφ_bdd i
    obtain ⟨Mφ, hMφ⟩ := hφ_bdd
    have hMφ_nn : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
    have h_integrand_bound :
        ∀ p : EuclideanSpace ℝ (Fin n) × Ω,
          |χcut p.1 * φ p.1 * (s.m p.2 i - p.1 i)|
            ≤ Mφ * (Rm + Rχ) := by
      intro p
      by_cases hsupp : p.1 ∈ tsupport (χcut : _ → ℝ)
      · have hp1_norm : ‖p.1‖ ≤ Rχ := hRχ_bd p.1 hsupp
        have hp1_i : |p.1 i| ≤ Rχ := by
          refine (?_ : |p.1 i| ≤ ‖p.1‖).trans hp1_norm
          have hcoord_norm := PiLp.norm_apply_le p.1 i
          rw [Real.norm_eq_abs] at hcoord_norm
          exact hcoord_norm
        have hm_i : |s.m p.2 i| ≤ Rm := by
          refine (?_ : |s.m p.2 i| ≤ ‖s.m p.2‖).trans (hRm_bd p.2)
          have hcoord_norm := PiLp.norm_apply_le (s.m p.2) i
          rw [Real.norm_eq_abs] at hcoord_norm
          exact hcoord_norm
        have h_diff_bd : |s.m p.2 i - p.1 i| ≤ Rm + Rχ := by
          calc |s.m p.2 i - p.1 i|
              ≤ |s.m p.2 i| + |p.1 i| := abs_sub _ _
            _ ≤ Rm + Rχ := add_le_add hm_i hp1_i
        have hχ_abs : |χcut p.1| ≤ 1 := by
          rw [abs_of_nonneg (hχ_nn p.1)]
          exact hχ_le_one p.1
        calc |χcut p.1 * φ p.1 * (s.m p.2 i - p.1 i)|
            = |χcut p.1| * |φ p.1| * |s.m p.2 i - p.1 i| := by
              rw [abs_mul, abs_mul]
          _ ≤ 1 * Mφ * (Rm + Rχ) := by
              refine mul_le_mul (mul_le_mul hχ_abs (hMφ p.1) (abs_nonneg _) ?_) h_diff_bd
                (abs_nonneg _) ?_
              · exact zero_le_one
              · exact mul_nonneg zero_le_one hMφ_nn
          _ = Mφ * (Rm + Rχ) := by ring
      · have h_zero : χcut p.1 = 0 :=
          image_eq_zero_of_notMem_tsupport hsupp
        rw [h_zero, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg hMφ_nn (add_nonneg hRm_nn hRχ_nn)
    have h_integrand_cont :
        Continuous fun p : EuclideanSpace ℝ (Fin n) × Ω =>
          χcut p.1 * φ p.1 * (s.m p.2 i - p.1 i) := by
      have hcutoff_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × Ω =>
          χcut p.1 := hχ_cont.comp continuous_fst
      have htest_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × Ω =>
          φ p.1 := hφ_cont.comp continuous_fst
      have hproj : Continuous fun x : EuclideanSpace ℝ (Fin n) => x i := by
        fun_prop
      have hstate_coord_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × Ω =>
          s.m p.2 i := hproj.comp (s.m_continuous.comp continuous_snd)
      have hmean_coord_cont : Continuous fun p : EuclideanSpace ℝ (Fin n) × Ω =>
          p.1 i := hproj.comp continuous_fst
      exact (hcutoff_cont.mul htest_cont).mul (hstate_coord_cont.sub hmean_coord_cont)
    let gφi : BoundedContinuousFunction
        (EuclideanSpace ℝ (Fin n) × Ω) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun p => χcut p.1 * φ p.1 * (s.m p.2 i - p.1 i))
        h_integrand_cont
        (Mφ * (Rm + Rχ))
        (fun p => by
          rw [Real.norm_eq_abs]
          exact h_integrand_bound p)
    have h_gφi_cont :
        Continuous fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
          ∫ p, gφi p ∂ν'.toMeasure :=
      MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction gφi
    have h_eventually_zero :
        ∀ᶠ ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) in F,
          ∫ p, gφi p ∂ν'.toMeasure = 0 := by
      apply Filter.eventually_inf_principal.mpr
      filter_upwards with ν' hν'
      obtain ⟨_, hν'_mart⟩ := hν'
      have hχφ_cont : Continuous (fun x => χcut x * φ x) :=
        hχ_cont.mul hφ_cont
      have hχφ_bdd : ∃ M, ∀ x, |χcut x * φ x| ≤ M := by
        refine ⟨Mφ, fun x => ?_⟩
        calc |χcut x * φ x|
            = |χcut x| * |φ x| := abs_mul _ _
          _ ≤ 1 * Mφ := by
              refine mul_le_mul ?_ (hMφ x) (abs_nonneg _) zero_le_one
              rw [abs_of_nonneg (hχ_nn x)]
              exact hχ_le_one x
          _ = Mφ := one_mul _
      exact hν'_mart (fun x => χcut x * φ x) hχφ_cont hχφ_bdd i
    have h_lim : Filter.Tendsto
        (fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
          ∫ p, gφi p ∂ν'.toMeasure) F
        (nhds (∫ p, gφi p ∂ν.toMeasure)) :=
      (h_gφi_cont.tendsto ν).comp h_tend_id
    have h_zero_int_gφi : ∫ p, gφi p ∂ν.toMeasure = 0 := by
      have h_zero_tendsto :
          Filter.Tendsto (fun _ : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
            (0 : ℝ)) F (nhds 0) := tendsto_const_nhds
      have h_lim_zero : Filter.Tendsto
          (fun ν' : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
            ∫ p, gφi p ∂ν'.toMeasure) F (nhds 0) := by
        apply h_zero_tendsto.congr'
        filter_upwards [h_eventually_zero] with ν' hν'
        exact hν'.symm
      exact tendsto_nhds_unique h_lim h_lim_zero
    have hX_meas : MeasurableSet s.X := s.X_compact.isClosed.measurableSet
    have h_supp_meas : MeasurableSet
        (Prod.fst ⁻¹' s.X : Set (EuclideanSpace ℝ (Fin n) × Ω)) :=
      measurable_fst hX_meas
    haveI : MeasureTheory.IsProbabilityMeasure ν.toMeasure := inferInstance
    have h_compl_zero :
        ν.toMeasure (Prod.fst ⁻¹' s.X)ᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff h_supp_meas).mpr h_supp
    have h_ae_X : ∀ᵐ p ∂ν.toMeasure, p.1 ∈ s.X := by
      rw [MeasureTheory.ae_iff]
      convert h_compl_zero using 1
    have h_int_eq :
        ∫ p, χcut p.1 * φ p.1 * (s.m p.2 i - p.1 i) ∂ν.toMeasure
          = ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν.toMeasure := by
      apply integral_congr_ae
      filter_upwards [h_ae_X] with p hp
      have hχp : χcut p.1 = 1 := hχ_one hp
      rw [hχp, one_mul]
    rw [← h_int_eq]
    exact h_zero_int_gφi
  exact hK_mart_closed

/-- Feasible moment-persuasion joint distributions form a compact set. -/
theorem isCompact_feasibleJoint (s : MomentSetup Ω n) : IsCompact (feasibleJoint s) := by
  classical
  let K := feasibleJoint s
  set B : Set (EuclideanSpace ℝ (Fin n) × Ω) :=
    s.X ×ˢ (Set.univ : Set Ω) with hB_def
  have hB_compact : IsCompact B := s.X_compact.prod isCompact_univ
  have hB_meas : MeasurableSet B := hB_compact.isClosed.measurableSet
  have hT_compact :
      IsCompact
        {μ : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
          ∀ _ : ℕ, μ (Bᶜ) ≤ (0 : NNReal)} :=
    isCompact_setOf_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : NNReal))
      (K := fun _ : ℕ => B)
      tendsto_const_nhds
      (fun _ => hB_compact)
      (Or.inr (fun _ _ _ => le_refl _))
  have hK_sub_T : K ⊆
      {μ : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
        ∀ _ : ℕ, μ (Bᶜ) ≤ (0 : NNReal)} := by
    intro μ hμ _
    have hμ_feas : μ ∈ feasibleJoint s := hμ
    have h_supp_one :
        μ.toMeasure (Prod.fst ⁻¹' s.X) = 1 := hμ_feas.fst_supportsOn
    have h_set_eq : ((Prod.fst ⁻¹' s.X) : Set (EuclideanSpace ℝ (Fin n) × Ω))
        = B := by
      ext p
      simp [hB_def]
    haveI : MeasureTheory.IsProbabilityMeasure μ.toMeasure := inferInstance
    have h_supp_one' : μ.toMeasure B = 1 := by
      rw [← h_set_eq]
      exact h_supp_one
    have h_compl_zero : μ.toMeasure Bᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff hB_meas).mpr h_supp_one'
    have h_apply_zero : ((μ (Bᶜ) : NNReal) : ENNReal) = 0 := by
      rw [MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ (Bᶜ)]
      exact h_compl_zero
    exact (ENNReal.coe_eq_zero.mp h_apply_zero).le
  have hK_closed : IsClosed K := by
    set Phi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) → ProbDist Ω :=
      fun ν => MeasureTheory.ProbabilityMeasure.map ν
        (continuous_snd
          (X := EuclideanSpace ℝ (Fin n)) (Y := Ω)).measurable.aemeasurable
      with hPhi_def
    have h_map_cont : Continuous Phi :=
      MeasureTheory.ProbabilityMeasure.continuous_map continuous_snd
    have hK_marg_closed :
        IsClosed {ν : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
          Phi ν = s.prior} := by
      have h_singleton_closed : IsClosed ({s.prior} : Set (ProbDist Ω)) :=
        isClosed_singleton
      exact h_singleton_closed.preimage h_map_cont
    have hK_mart_closed := isClosed_supported_martingaleJoint s
    have h_eq_K :
        K = ({ν | Phi ν = s.prior}
          ∩ {ν | ν.toMeasure (Prod.fst ⁻¹' s.X) = 1 ∧
              ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
                Continuous φ → (∃ M, ∀ x, |φ x| ≤ M) →
                  ∀ i : Fin n,
                    ∫ p, φ p.1 * (s.m p.2 i - p.1 i) ∂ν.toMeasure = 0}) := by
      ext ν
      constructor
      · intro hν
        exact ⟨hν.marginal, hν.fst_supportsOn, hν.martingale⟩
      · rintro ⟨hmarg, hsupp, hmart⟩
        exact ⟨hmarg, hsupp, hmart⟩
    rw [h_eq_K]
    exact hK_marg_closed.inter hK_mart_closed
  exact hT_compact.of_isClosed_subset hK_closed hK_sub_T

omit [CompactSpace Ω] [T2Space Ω] in
/-- Full disclosure supplies a feasible moment-persuasion joint distribution. -/
lemma feasibleJoint_nonempty (s : MomentSetup Ω n) : (feasibleJoint s).Nonempty := by
  let reveal : Ω → EuclideanSpace ℝ (Fin n) × Ω := fun ω => (s.m ω, ω)
  have h_reveal : Continuous reveal := s.m_continuous.prodMk continuous_id
  let pi := ProbDist.map s.prior reveal h_reveal.measurable
  refine ⟨pi, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change Measure.map Prod.snd (Measure.map reveal s.prior.toMeasure) = s.prior.toMeasure
    rw [Measure.map_map measurable_snd h_reveal.measurable]
    simp [reveal, Function.comp_def]
  · change (Measure.map reveal s.prior.toMeasure) (Prod.fst ⁻¹' s.X) = 1
    rw [Measure.map_apply h_reveal.measurable
      (s.X_compact.isClosed.measurableSet.preimage measurable_fst)]
    have h_preimage : reveal ⁻¹' (Prod.fst ⁻¹' s.X) = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact s.m_mem_X ω
    rw [h_preimage, measure_univ]
  · -- Full disclosure cancels the difference pointwise, so the test's bound is unnecessary.
    intro φ hφ _hφ_bdd i
    change ∫ p, φ p.1 * (s.m p.2 i - p.1 i)
      ∂Measure.map reveal s.prior.toMeasure = 0
    have h_integrand : Continuous (fun p : EuclideanSpace ℝ (Fin n) × Ω =>
        φ p.1 * (s.m p.2 i - p.1 i)) := by
      have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
        PiLp.continuous_apply 2 _ i
      exact (hφ.comp continuous_fst).mul
        ((hproj.comp (s.m_continuous.comp continuous_snd)).sub
          (hproj.comp continuous_fst))
    rw [integral_map h_reveal.measurable.aemeasurable
      h_integrand.aestronglyMeasurable]
    simp [reveal]

omit [CompactSpace Ω] [T2Space Ω] in
/-- Expected continuous payoffs vary continuously over feasible joint laws. -/
lemma continuousOn_integral_fst (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ContinuousOn (fun pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
      ∫ p, v p.1 ∂pi.toMeasure) (feasibleJoint s) := by
  obtain ⟨g, hg⟩ := s.exists_boundedContinuous_eqOn_X hv
  have hcontinuous : Continuous (fun pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
      ∫ p, g p.1 ∂pi.toMeasure) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (g.compContinuous ⟨Prod.fst, continuous_fst⟩)
  refine hcontinuous.continuousOn.congr ?_
  intro pi hpi
  exact integral_congr_ae (hpi.ae_fst_mem_X.mono fun p hp => (hg hp).symm)

/-- A primary optimum exists for every continuous payoff on the compact moment domain. -/
theorem exists_optimal_joint (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∃ pi ∈ feasibleJoint s, ∫ p, v p.1 ∂pi.toMeasure = momentPrimal s v := by
  obtain ⟨pi, hpi, hvalue⟩ := (isCompact_feasibleJoint s).exists_sSup_image_eq
    (feasibleJoint_nonempty s) (continuousOn_integral_fst s hv)
  refine ⟨pi, hpi, ?_⟩
  rw [← hvalue]
  congr 1
  ext y
  simp only [mem_image, mem_setOf_eq]
  exact exists_congr fun pi => and_congr_right fun _ => eq_comm

/-- Among primary optima, one minimizes the expected squared norm of posterior means. -/
theorem exists_auxiliary_minimizer (s : MomentSetup Ω n)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v) :
    ∃ pi, IsAuxiliaryMinimizer s v pi := by
  let K := {pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) |
    pi ∈ feasibleJoint s ∧ ∫ p, v p.1 ∂pi.toMeasure = momentPrimal s v}
  have hK_nonempty : K.Nonempty := exists_optimal_joint s hv
  have hK_closed : IsClosed K :=
    (isCompact_feasibleJoint s).isClosed.isClosed_eq
      (continuousOn_integral_fst s hv) continuousOn_const
  have hK_compact : IsCompact K :=
    (isCompact_feasibleJoint s).of_isClosed_subset hK_closed (fun _ hpi => hpi.1)
  have hcost : ContinuousOn
      (fun pi : ProbDist (EuclideanSpace ℝ (Fin n) × Ω) =>
        ∫ p, ‖p.1‖ ^ 2 ∂pi.toMeasure) K :=
    (continuousOn_integral_fst s (continuous_norm.pow 2)).mono (fun _ hpi => hpi.1)
  obtain ⟨pi, hpi, hmin⟩ := hK_compact.exists_isMinOn hK_nonempty hcost
  exact ⟨pi, hpi.1, hpi.2, fun pi' hpi' hvalue => hmin ⟨hpi', hvalue⟩⟩

end Econlib.MechanismDesign.InformationDesign.Persuasion.Moment.Boundary
