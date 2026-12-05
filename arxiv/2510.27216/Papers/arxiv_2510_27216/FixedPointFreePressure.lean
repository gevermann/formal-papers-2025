module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Zhao, Xiao Wen, "Topological and
   Metric Pressure for Singular Flows", arXiv:2510.27216, https://arxiv.org/abs/2510.27216.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2510_27216.Defs

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.FlowErgodicTime
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_2510_27216.FixedPointFreeBV
import Papers.arxiv_2510_27216.FixedPointFreeCover
import Papers.arxiv_2510_27216.HammingAndDiscretization
import Papers.arxiv_2510_27216.KatokLower

/-!
# Metric Pressure Formula for Fixed-Point-Free Flows (He–Yang–Gao Theorem 1 & Theorem A.4)

This module completes Appendix A of Meijie Zhao and Xiao Wen, *Topological and Metric Pressure for
Singular Flows* (`arXiv:2510.27216`). It establishes:

1. Finite small-diameter Borel partitions of compact metric spaces (`exists_finpartition_diam_lt`).
2. The classical Katok upper bound for every continuous flow on a compact metric space
   (`classical_katok_upper_bound`), proved via Pugh–Shub ergodic times, Birkhoff's ergodic theorem,
   the finite Shannon–McMillan–Breiman theorem, Egorov's theorem, and Abramov's scaling formula.
3. Infinitude of the phase space for any fixed-point-free flow (`infinite_of_fixedPointFree`), the
   classical Katok lower bound (`classical_katok_lower_bound`), and He–Yang–Gao Theorem 1
   (`he_yang_gao_theorem_1`).
4. Theorem A.4 (`theorem_A_4_reparam_katok_formula` and its explicit `ε → 0⁺` limit corollary
   `theorem_A_4_reparam_katok_tendsto`), equating the reparametrized upper and lower metric
   pressures of any fixed-point-free flow to `h_μ(ϕ_1) + ∫ f dμ`.

## Main declarations

- `Papers.arxiv_2510_27216.exists_finpartition_diam_lt`
- `Papers.arxiv_2510_27216.classical_katok_upper_bound`
- `Papers.arxiv_2510_27216.infinite_of_fixedPointFree`
- `Papers.arxiv_2510_27216.classical_katok_lower_bound`
- `Papers.arxiv_2510_27216.he_yang_gao_theorem_1`
- `Papers.arxiv_2510_27216.theorem_A_4_reparam_katok_formula`
- `Papers.arxiv_2510_27216.theorem_A_4_reparam_katok_tendsto`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2510.27216`), Appendix A
(lines 1733–1744): He–Yang–Gao (2004) Theorem 1 and Theorem A.4.

## Formalization Notes

None in Appendix A.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_27216

/-! ### Small-Diameter Measurable Partitions and Dynamical Refinements -/

section SmallDiameterPartitions

/-- Every compact metric space admits a finite measurable partition of `Set.univ` whose parts all
have diameter strictly smaller than any prescribed `η > 0`. -/
theorem exists_finpartition_diam_lt {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {η : ℝ} (hη : 0 < η) :
    ∃ P : Finpartition (Set.univ : Set M),
      (∀ A ∈ P.parts, MeasurableSet A) ∧ (∀ A ∈ P.parts, Metric.diam A < η) := by
  classical
  have hη3 : 0 < η / 3 := by positivity
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, Metric.ball x (η / 3) := fun x _ ↦
    Set.mem_iUnion.2 ⟨x, Metric.mem_ball_self hη3⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ Metric.ball x (η / 3))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let e : Fin S.card ≃ S := S.equivFin.symm
  let c : Fin S.card → M := fun i ↦ (e i).1
  let B : Fin S.card → Set M := fun i ↦
    Metric.ball (c i) (η / 3) \ ⋃ j < i, Metric.ball (c j) (η / 3)
  have hB_meas : ∀ i : Fin S.card, MeasurableSet (B i) := fun i ↦
    Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.2 fun x hxi hxj ↦ hxj.2 (Set.mem_iUnion₂.2 ⟨i, hlt, hxi.1⟩)
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 (Set.mem_iUnion₂.2 ⟨j, hgt, hxj.1⟩)
  have hSupIndep : (Finset.univ.image B).SupIndep id :=
    Finset.supIndep_iff_pairwiseDisjoint.2 fun s hs t ht hst ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
      exact hB_disj fun h ↦ hst (by rw [h])
  have hUnion : (Finset.univ.image B).sup id = (Set.univ : Set M) := by
    rw [Finset.sup_id_set_eq_sUnion]
    ext x
    simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and, Set.mem_univ, iff_true]
    let Ix : Finset (Fin S.card) := Finset.univ.filter fun i ↦ x ∈ Metric.ball (c i) (η / 3)
    have hIx_ne : Ix.Nonempty := by
      obtain ⟨y, hyS, hxy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ x))
      refine ⟨e.symm ⟨y, hyS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [c] using hxy
    let i₀ : Fin S.card := Ix.min' hIx_ne
    have hi₀_mem : x ∈ Metric.ball (c i₀) (η / 3) := (Finset.mem_filter.1 (Ix.min'_mem hIx_ne)).2
    refine ⟨i₀, hi₀_mem, fun hxprev ↦ ?_⟩
    obtain ⟨j, hji, hxj⟩ := Set.mem_iUnion₂.1 hxprev
    have hj_mem : j ∈ Ix := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩
    exact not_lt_of_ge (Ix.min'_le j hj_mem) hji
  let P : Finpartition (Set.univ : Set M) := Finpartition.ofErase (Finset.univ.image B)
    hSupIndep hUnion
  refine ⟨P, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hA).2
    exact hB_meas i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hA).2
    have hle : Metric.diam (B i) ≤ Metric.diam (Metric.ball (c i) (η / 3)) :=
      Metric.diam_mono Set.sdiff_subset Metric.isBounded_ball
    have hball : Metric.diam (Metric.ball (c i) (η / 3)) ≤ 2 * (η / 3) :=
      Metric.diam_ball hη3.le
    linarith

private lemma flow_iterate_apply {M : Type*} [TopologicalSpace M] (ϕ : Flow ℝ M) (τ : ℝ)
    (k : ℕ) (x : M) : (ϕ τ)^[k] x = ϕ ((k : ℝ) * τ) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← ϕ.map_add]
    congr 1; push_cast; ring

private lemma same_part_of_mem_dynamicalRefinement {M : Type*}
    (P : Finpartition (Set.univ : Set M)) (T : M → M) :
    ∀ (n : ℕ) {A : Set M}, A ∈ (P.dynamicalRefinement T n).parts →
      ∀ {x y : M}, x ∈ A → y ∈ A →
        ∀ k < n, ∃ C ∈ P.parts, T^[k] x ∈ C ∧ T^[k] y ∈ C
  | 0, _, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, A, hA, x, y, hxA, hyA, k, hk => by
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hA
    rcases hA with ⟨_, ⟨C, B⟩, hCB, rfl⟩
    rcases Finset.mem_product.1 hCB with ⟨hC, hB⟩
    rcases Finpartition.mem_parts_preimage_iff.1 hB with ⟨_, D, hD, rfl⟩
    rcases hxA with ⟨hxC, hxD⟩
    rcases hyA with ⟨hyC, hyD⟩
    cases k with
    | zero => exact ⟨C, hC, hxC, hyC⟩
    | succ j =>
      simpa only [Function.iterate_succ_apply] using
        same_part_of_mem_dynamicalRefinement P T n hD hxD hyD j (Nat.lt_of_succ_lt_succ hk)

end SmallDiameterPartitions

/-! ### Egorov Helpers for Flow Birkhoff Averages and Partition Information -/

section EgorovHelpers

private lemma exists_egorov_birkhoff_set {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {τ η σ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hσ : 0 < σ) :
    ∃ (B : Set M) (N₀ : ℕ), MeasurableSet B ∧ 1 - η < μ.real B ∧
      ∀ n ≥ N₀, ∀ x ∈ B,
        |flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x - ∫ y, f y ∂μ| < σ := by
  have hSemiErg : IsErgodicSemiflow (fun t : ℝ ↦ ϕ t) μ :=
    isErgodicSemiflow_of_isFamilyErgodic hErg
  have hφ_meas : Measurable (Function.uncurry fun t : ℝ ↦ ϕ t) :=
    (ϕ.continuous continuous_fst continuous_snd).measurable
  have hf_int : Integrable f μ :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
  have hBirk_cont : ∀ᵐ x ∂μ,
      Tendsto (fun T : ℝ ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f T x) atTop
        (𝓝 (∫ y, f y ∂μ)) :=
    hSemiErg.ae_tendsto_flowBirkhoffAverage_integral ϕ.map_zero_apply
      (fun s t _ _ x ↦ by rw [add_comm, ϕ.map_add]) hφ_meas (fun t _ ↦ hErg.1 t) hf_int
  have hseq_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * τ) atTop atTop :=
    Tendsto.atTop_mul_const hτ tendsto_natCast_atTop_atTop
  let gBirk : ℕ → M → ℝ := fun n x ↦ flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) x
  have hgBirk_ae : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ gBirk n x) atTop (𝓝 (∫ y, f y ∂μ)) :=
    hBirk_cont.mono fun _ hx ↦ hx.comp hseq_top
  have hgBirk_meas : ∀ n : ℕ, AEStronglyMeasurable (gBirk n) μ := fun n ↦ by
    have hcont_int : Continuous (fun x : M ↦ ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) := by
      have hF : Continuous (Function.uncurry fun (x : M) (s : ℝ) ↦ f (ϕ s x)) :=
        f.continuous.comp (ϕ.continuous continuous_snd continuous_fst)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hF (0 : ℝ) ((n : ℝ) * τ)
    have hcont : Continuous (gBirk n) := by
      have heq : gBirk n = fun x : M ↦
          ((n : ℝ) * τ)⁻¹ * ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x) := by
        funext x
        simp only [gBirk, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul]
      rw [heq]
      exact continuous_const.mul hcont_int
    exact hcont.aestronglyMeasurable
  obtain ⟨t₁, ht₁_meas, ht₁_le, ht₁_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' hgBirk_meas hgBirk_ae
      (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 ht₁_unif) σ hσ)
  refine ⟨t₁ᶜ, N₀, ht₁_meas.compl, ?_, fun n hn x hx ↦ ?_⟩
  · have ht₁_real : μ.real t₁ ≤ η / 2 := by
      rw [measureReal_def]
      calc (μ t₁).toReal
          ≤ (ENNReal.ofReal (η / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht₁_le
        _ = η / 2 := ENNReal.toReal_ofReal (half_pos hη).le
    rw [probReal_compl_eq_one_sub ht₁_meas]
    linarith
  · have hd := hN₀ n hn x hx
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd

private lemma exists_egorov_smb_set {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {T : M → M} (hErg : Ergodic T μ)
    {P : Finpartition (Set.univ : Set M)} (hPm : ∀ A ∈ P.parts, MeasurableSet A)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    ∃ (B : Set M) (N₀ : ℕ), MeasurableSet B ∧ 1 - η < μ.real B ∧
      ∀ n ≥ N₀, ∀ x ∈ B,
        |(1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) x -
          dynamicalPartitionEntropy T μ P| < σ := by
  let gSMB : ℕ → M → ℝ := fun n x ↦
    (1 / (n : ℝ)) * infoFun μ (P.dynamicalRefinement T n) x
  have hgSMB_ae : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ gSMB n x) atTop (𝓝 (dynamicalPartitionEntropy T μ P)) :=
    hErg.ae_tendsto_infoFun_dynamicalRefinement_div hPm
  have hgSMB_meas : ∀ n : ℕ, AEStronglyMeasurable (gSMB n) μ := fun n ↦
    (measurable_const.mul (measurable_infoFun μ fun _ hC ↦
      P.measurableSet_of_mem_dynamicalRefinement hPm hErg.measurable n hC)).aestronglyMeasurable
  obtain ⟨t₂, ht₂_meas, ht₂_le, ht₂_unif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' hgSMB_meas hgSMB_ae
      (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 ht₂_unif) σ hσ)
  refine ⟨t₂ᶜ, N₀, ht₂_meas.compl, ?_, fun n hn x hx ↦ ?_⟩
  · have ht₂_real : μ.real t₂ ≤ η / 2 := by
      rw [measureReal_def]
      calc (μ t₂).toReal
          ≤ (ENNReal.ofReal (η / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht₂_le
        _ = η / 2 := ENNReal.toReal_ofReal (half_pos hη).le
    rw [probReal_compl_eq_one_sub ht₂_meas]
    linarith
  · have hd := hN₀ n hn x hx
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact hd

private lemma measureReal_inter_gt {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {S₁ S₂ : Set M} {a₁ a₂ : ℝ}
    (h₁ : MeasurableSet S₁) (h₂ : MeasurableSet S₂)
    (hm₁ : 1 - a₁ < μ.real S₁) (hm₂ : 1 - a₂ < μ.real S₂) :
    1 - a₁ - a₂ < μ.real (S₁ ∩ S₂) := by
  have hc₁ : μ.real S₁ᶜ < a₁ := by rw [probReal_compl_eq_one_sub h₁]; linarith
  have hc₂ : μ.real S₂ᶜ < a₂ := by rw [probReal_compl_eq_one_sub h₂]; linarith
  have hle : μ.real (S₁ ∩ S₂)ᶜ ≤ μ.real S₁ᶜ + μ.real S₂ᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le _ _
  rw [probReal_compl_eq_one_sub (h₁.inter h₂)] at hle
  linarith

end EgorovHelpers

/-! ### Classical Katok Upper Bound -/

section ClassicalKatokUpper

/-- **Classical Katok upper pressure bound**: for any continuous flow `ϕ : Flow ℝ M` on a compact
metric space `M`, any `ϕ`-ergodic invariant Borel probability measure `μ`, any continuous
observable `f : C(M, ℝ)`, and any `δ ∈ (0, 1)`,
`upperPressureLim (classicalMetricSumInf ϕ μ δ · · f) ≤ h_μ(ϕ_1) + ∫ f dμ`. -/
theorem classical_katok_upper_bound {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) ≤
      (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) := by
  classical
  obtain ⟨τ, hτ, hErgτ⟩ := exists_pos_ergodic_flow_time μ ϕ hErg
  set If : ℝ := ∫ x, f x ∂μ
  rw [upperPressureLim_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hεpos : 0 < ε := hε
  have huc : UniformContinuousOn (fun p : ℝ × M ↦ ϕ p.1 p.2) (Icc 0 τ ×ˢ Set.univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous
      (ϕ.continuous continuous_fst continuous_snd).continuousOn
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.1 huc ε hεpos
  obtain ⟨P, hPm, hPdiam⟩ := exists_finpartition_diam_lt (M := M) hη_pos
  set hP_ent : ℝ := dynamicalPartitionEntropy (ϕ τ) μ P
  have hatom_subset : ∀ n : ℕ, 1 ≤ n →
      ∀ A ∈ (P.dynamicalRefinement (ϕ τ) n).parts, ∀ x ∈ A,
        A ⊆ classicalBowenBall ϕ x ((n : ℝ) * τ) ε := by
    intro n hn A hA x hxA y hyA
    rw [mem_classicalBowenBall_iff]
    intro s hs
    set k : ℕ := min (Nat.floor (s / τ)) (n - 1)
    have hk_lt : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by omega) one_pos)
    have hks_le : (k : ℝ) * τ ≤ s := by
      have h1 : (k : ℝ) ≤ (Nat.floor (s / τ) : ℝ) := by exact_mod_cast min_le_left _ _
      have h2 : (Nat.floor (s / τ) : ℝ) * τ ≤ s :=
        (le_div_iff₀ hτ).1 (Nat.floor_le (div_nonneg hs.1 hτ.le))
      nlinarith
    have hs_sub_k : s - (k : ℝ) * τ ≤ τ := by
      by_cases hkn : Nat.floor (s / τ) ≤ n - 1
      · have hkeq : k = Nat.floor (s / τ) := min_eq_left hkn
        rw [hkeq]
        have hlt := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (s / τ))
        linarith
      · have hkeq : k = n - 1 := min_eq_right (le_of_not_ge hkn)
        rw [hkeq]
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring
        have hbound : ((n - 1 : ℕ) : ℝ) * τ + τ = (n : ℝ) * τ := by
          linarith [congrArg (· * τ) hcast]
        linarith [hs.2]
    obtain ⟨C, hC, hxC, hyC⟩ := same_part_of_mem_dynamicalRefinement P (ϕ τ) n hA hxA hyA k hk_lt
    rw [flow_iterate_apply] at hxC hyC
    have hdist_k : dist (ϕ ((k : ℝ) * τ) x) (ϕ ((k : ℝ) * τ) y) < η :=
      (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all C) hxC hyC).trans_lt (hPdiam C hC)
    have hu_mem : s - (k : ℝ) * τ ∈ Icc 0 τ := ⟨sub_nonneg.2 hks_le, hs_sub_k⟩
    have hpair : dist ((s - (k : ℝ) * τ, ϕ ((k : ℝ) * τ) x) : ℝ × M)
        (s - (k : ℝ) * τ, ϕ ((k : ℝ) * τ) y) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hdist_k
    have hstep := hη _ ⟨hu_mem, trivial⟩ _ ⟨hu_mem, trivial⟩ hpair
    simpa only [← ϕ.map_add, sub_add_cancel] using hstep
  have hup_part : upperPressureAt (fun t ε' ↦ classicalMetricSumInf ϕ μ δ t ε' f) ε ≤
      (((1 / τ) * hP_ent + If : ℝ) : EReal) := by
    rw [(classical_time_discretization ϕ μ f hδ.1 hτ hεpos).1]
    refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
    set σ : ℝ := c / (1 / τ + 1)
    have hσ_pos : 0 < σ := div_pos hc (by positivity)
    obtain ⟨B₁, N₁, hB₁_meas, hB₁_gt, hN₁⟩ :=
      exists_egorov_birkhoff_set ϕ μ hErg f hτ (half_pos hδ.1) hσ_pos
    obtain ⟨B₂, N₂, hB₂_meas, hB₂_gt, hN₂⟩ :=
      exists_egorov_smb_set hErgτ hPm (half_pos hδ.1) hσ_pos
    let B : Set M := B₁ ∩ B₂
    have hB_gt : 1 - δ < μ.real B := by
      have h := measureReal_inter_gt hB₁_meas hB₂_meas hB₁_gt hB₂_gt
      linarith
    have hB_enn : ENNReal.ofReal (1 - δ) < μ B := by
      have hB_pos : 0 < μ.real B := by linarith [hδ.2]
      have h1 := (ENNReal.ofReal_lt_ofReal_iff hB_pos).2 hB_gt
      rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)] at h1
    have hstep : ∀ᶠ n : ℕ in atTop,
        (((1 / ((n : ℝ) * τ)) *
          Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal) ≤
          (((1 / τ) * hP_ent + If : ℝ) : EReal) + (c : EReal) := by
      filter_upwards [eventually_ge_atTop (max (max N₁ N₂) 1)] with n hn
      have hn1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans hn
      have hn2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hn
      have hn_ge1 : 1 ≤ n := (le_max_right _ _).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ
      let Pn : Finpartition (Set.univ : Set M) := P.dynamicalRefinement (ϕ τ) n
      let ℰ : Finset (Set M) := Pn.parts.filter fun A ↦ (A ∩ B).Nonempty ∧ 0 < μ.real A
      let ℰ₀ : Finset (Set M) := Pn.parts.filter fun A ↦ (A ∩ B).Nonempty ∧ μ.real A = 0
      have hB_sub : B ⊆ (⋃ A ∈ ℰ, A) ∪ (⋃ A ∈ ℰ₀, A) := by
        intro x hxB
        have hsup : (⋃ A ∈ Pn.parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using Pn.sup_parts
        obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 (hsup.symm ▸ Set.mem_univ x)
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hA0 | hApos
        · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨hA, ⟨x, hxA, hxB⟩, hA0.symm⟩) hxA)
        · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨hA, ⟨x, hxA, hxB⟩, hApos⟩) hxA)
      have hℰ₀_zero : μ (⋃ A ∈ ℰ₀, A) = 0 := by
        refine nonpos_iff_eq_zero.1 ((measure_biUnion_finset_le ℰ₀ id).trans_eq ?_)
        refine Finset.sum_eq_zero fun A hA ↦ ?_
        have hreal0 : (μ A).toReal = 0 := (Finset.mem_filter.1 hA).2.2
        exact ((ENNReal.toReal_eq_zero_iff (μ A)).1 hreal0).resolve_right (measure_ne_top μ A)
      have hμ_ℰ : ENNReal.ofReal (1 - δ) < μ (⋃ A ∈ ℰ, A) := by
        have hle : μ B ≤ μ (⋃ A ∈ ℰ, A) := by
          calc μ B
              ≤ μ ((⋃ A ∈ ℰ, A) ∪ (⋃ A ∈ ℰ₀, A)) := measure_mono hB_sub
            _ ≤ μ (⋃ A ∈ ℰ, A) + μ (⋃ A ∈ ℰ₀, A) := measure_union_le _ _
            _ = μ (⋃ A ∈ ℰ, A) := by rw [hℰ₀_zero, add_zero]
        exact hB_enn.trans_le hle
      have hchoose : ∀ A : Set M, A ∈ ℰ → ∃ x : M, x ∈ A ∧ x ∈ B := fun A hA ↦
        let ⟨x, hxA, hxB⟩ := (Finset.mem_filter.1 hA).2.1
        ⟨x, hxA, hxB⟩
      let pick : (A : Set M) → A ∈ ℰ → M := fun A hA ↦ (hchoose A hA).choose
      let F : Finset M := ℰ.attach.image fun p ↦ pick p.1 p.2
      have hF_cov : F ∈ metricCoverFamily (classicalBowenBall ϕ) μ δ ((n : ℝ) * τ) ε := by
        rw [mem_metricCoverFamily_iff]
        refine hμ_ℰ.trans_le (measure_mono ?_)
        intro y hy
        obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.1 hy
        have hxF : pick A hA ∈ F :=
          Finset.mem_image.2 ⟨⟨A, hA⟩, Finset.mem_attach _ _, rfl⟩
        have hxA : pick A hA ∈ A := (hchoose A hA).choose_spec.1
        exact Set.mem_biUnion hxF
          (hatom_subset n hn_ge1 A (Finset.mem_filter.1 hA).1 (pick A hA) hxA hyA)
      have hℰ_card : (ℰ.card : ℝ) ≤ Real.exp ((n : ℝ) * (hP_ent + σ)) := by
        have hpart_ge : ∀ A ∈ ℰ, Real.exp (-(n : ℝ) * (hP_ent + σ)) ≤ μ.real A := by
          intro A hA
          have hA_part : A ∈ Pn.parts := (Finset.mem_filter.1 hA).1
          have hA_pos : 0 < μ.real A := (Finset.mem_filter.1 hA).2.2
          have hxA : pick A hA ∈ A := (hchoose A hA).choose_spec.1
          have hxB₂ : pick A hA ∈ B₂ := (hchoose A hA).choose_spec.2.2
          have hclose := hN₂ n hn2 (pick A hA) hxB₂
          have hlt : (1 / (n : ℝ)) * infoFun μ Pn (pick A hA) < hP_ent + σ := by
            linarith [(abs_lt.1 hclose).2]
          rw [infoFun_apply_of_mem μ hA_part hxA] at hlt
          have hmul := mul_lt_mul_of_pos_left hlt hn_pos
          have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * -Real.log (μ.real A)) =
              -Real.log (μ.real A) := by field_simp [hn_pos.ne']
          have hlog : -(n : ℝ) * (hP_ent + σ) < Real.log (μ.real A) := by linarith
          exact ((Real.lt_log_iff_exp_lt hA_pos).1 hlog).le
        have hsum_le_one : ∑ A ∈ ℰ, μ.real A ≤ 1 := by
          have hdisj : (ℰ : Set (Set M)).PairwiseDisjoint (fun A ↦ A) := fun A hA A' hA' hne ↦
            Pn.disjoint (Finset.mem_filter.1 hA).1 (Finset.mem_filter.1 hA').1 hne
          have hmeas : ∀ A ∈ ℰ, MeasurableSet A := fun A hA ↦
            P.measurableSet_of_mem_dynamicalRefinement hPm hErgτ.measurable n
              (Finset.mem_filter.1 hA).1
          rw [← measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A) hdisj hmeas]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
        have hprod : (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hP_ent + σ)) ≤ 1 := by
          calc (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hP_ent + σ))
              = ∑ _A ∈ ℰ, Real.exp (-(n : ℝ) * (hP_ent + σ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ A ∈ ℰ, μ.real A := Finset.sum_le_sum hpart_ge
            _ ≤ 1 := hsum_le_one
        have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos ((n : ℝ) * (hP_ent + σ))).le
        have hcancel : (ℰ.card : ℝ) * Real.exp (-(n : ℝ) * (hP_ent + σ)) *
            Real.exp ((n : ℝ) * (hP_ent + σ)) = (ℰ.card : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]
          have hzero : -(n : ℝ) * (hP_ent + σ) + (n : ℝ) * (hP_ent + σ) = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
        linarith
      have hF_card : (F.card : ℝ) ≤ Real.exp ((n : ℝ) * (hP_ent + σ)) := by
        have hle : F.card ≤ ℰ.card := by
          calc F.card ≤ ℰ.attach.card := Finset.card_image_le
            _ = ℰ.card := Finset.card_attach
        exact (Nat.cast_le.2 hle).trans hℰ_card
      have hN_le : classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f ≤
          Real.exp ((n : ℝ) * (hP_ent + σ) + ((n : ℝ) * τ) * (If + σ)) := by
        have hcs : classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f ≤
            ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) := by
          rw [classicalMetricSumInf_def]
          refine csInf_le ⟨0, ?_⟩ ⟨F, hF_cov, rfl⟩
          rintro _ ⟨H, _, rfl⟩
          exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hsum_le : ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x)) ≤
            Real.exp ((n : ℝ) * (hP_ent + σ) + ((n : ℝ) * τ) * (If + σ)) := by
          calc ∑ x ∈ F, Real.exp (∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s x))
              ≤ ∑ _x ∈ F, Real.exp (((n : ℝ) * τ) * (If + σ)) := by
                refine Finset.sum_le_sum fun x hx ↦ Real.exp_le_exp.2 ?_
                obtain ⟨⟨A, hA⟩, -, rfl⟩ := Finset.mem_image.1 hx
                have hxB₁ : pick A hA ∈ B₁ := (hchoose A hA).choose_spec.2.1
                have hclose := hN₁ n hn1 (pick A hA) hxB₁
                have havg : flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * τ) (pick A hA) <
                    If + σ := by linarith [(abs_lt.1 hclose).2]
                simp only [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul] at havg
                have hmul := mul_lt_mul_of_pos_left havg hnt_pos
                have hcancel : ((n : ℝ) * τ) * (((n : ℝ) * τ)⁻¹ *
                    ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s (pick A hA))) =
                    ∫ s in (0 : ℝ)..((n : ℝ) * τ), f (ϕ s (pick A hA)) := by
                  field_simp [hnt_pos.ne']
                linarith
            _ = (F.card : ℝ) * Real.exp (((n : ℝ) * τ) * (If + σ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Real.exp ((n : ℝ) * (hP_ent + σ)) * Real.exp (((n : ℝ) * τ) * (If + σ)) :=
                mul_le_mul_of_nonneg_right hF_card (Real.exp_pos _).le
            _ = Real.exp ((n : ℝ) * (hP_ent + σ) + ((n : ℝ) * τ) * (If + σ)) :=
                (Real.exp_add _ _).symm
        exact hcs.trans hsum_le
      have hN_pos : 0 < classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f :=
        (Real.exp_pos _).trans_le
          (exp_neg_norm_le_classicalMetricSumInf ϕ μ hδ.1 hnt_pos.le hεpos f)
      have hlog := Real.log_le_log hN_pos hN_le
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.2 hnt_pos).le
      have hσc : (1 / τ + 1) * σ = c := by
        have hpos : (1 / τ + 1 : ℝ) ≠ 0 := by positivity
        simp only [σ]; field_simp [hpos]
      have halg : (1 / ((n : ℝ) * τ)) * ((n : ℝ) * (hP_ent + σ) + ((n : ℝ) * τ) * (If + σ)) =
          (1 / τ) * hP_ent + If + c := by
        rw [← hσc]; field_simp [hn_pos.ne', hτ.ne']; ring
      rw [halg] at hmul
      rw [← EReal.coe_add]
      exact_mod_cast hmul
    calc limsup (fun n : ℕ ↦
            (((1 / ((n : ℝ) * τ)) *
              Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * τ) ε f) : ℝ) : EReal)) atTop
        ≤ limsup (fun _ : ℕ ↦ (((1 / τ) * hP_ent + If : ℝ) : EReal) + (c : EReal)) atTop :=
          Filter.limsup_le_limsup hstep
      _ = (((1 / τ) * hP_ent + If : ℝ) : EReal) + (c : EReal) := by simp
  have hks_le : (((1 / τ) * hP_ent : ℝ) : EReal) ≤ (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal := by
    have hP_le : ENNReal.ofReal hP_ent ≤ kolmogorovSinaiEntropy (ϕ τ) μ := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set M))
        (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy (ϕ τ) μ Q))
        P hPm
    have habr : kolmogorovSinaiEntropy (ϕ τ) μ =
        ENNReal.ofReal τ * kolmogorovSinaiEntropy (ϕ 1) μ := by
      simpa only [abs_of_pos hτ] using kolmogorovSinaiEntropy_flow_apply ϕ μ hErg.1 τ
    have henn : ENNReal.ofReal ((1 / τ) * hP_ent) ≤ kolmogorovSinaiEntropy (ϕ 1) μ := by
      calc ENNReal.ofReal ((1 / τ) * hP_ent)
          = ENNReal.ofReal (1 / τ) * ENNReal.ofReal hP_ent :=
            ENNReal.ofReal_mul (one_div_pos.2 hτ).le
        _ ≤ ENNReal.ofReal (1 / τ) * (ENNReal.ofReal τ * kolmogorovSinaiEntropy (ϕ 1) μ) := by
            rw [← habr]; exact mul_le_mul_right hP_le _
        _ = (ENNReal.ofReal (1 / τ) * ENNReal.ofReal τ) * kolmogorovSinaiEntropy (ϕ 1) μ := by
            rw [mul_assoc]
        _ = kolmogorovSinaiEntropy (ϕ 1) μ := by
            rw [← ENNReal.ofReal_mul (one_div_pos.2 hτ).le, one_div_mul_cancel hτ.ne',
              ENNReal.ofReal_one, one_mul]
    have hnn : 0 ≤ (1 / τ) * hP_ent :=
      mul_nonneg (one_div_pos.2 hτ).le (dynamicalPartitionEntropy_nonneg (ϕ τ) P)
    have h1 : (((1 / τ) * hP_ent : ℝ) : EReal) = (ENNReal.ofReal ((1 / τ) * hP_ent)).toEReal := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]
    have h2 : (ENNReal.ofReal ((1 / τ) * hP_ent)).toEReal ≤
        (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal :=
      EReal.coe_ennreal_strictMono.monotone henn
    exact h1.trans_le h2
  exact hup_part.trans (by rw [EReal.coe_add]; gcongr)

end ClassicalKatokUpper

/-! ### Classical Katok Lower Bound, He–Yang–Gao Theorem 1, and Theorem A.4 -/

section FixedPointFreeKatok

/-- Any nonempty metric space admitting a fixed-point-free continuous flow is infinite. -/
theorem infinite_of_fixedPointFree {M : Type*} [MetricSpace M] [Nonempty M]
    (ϕ : Flow ℝ M) (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) :
    Infinite M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨t₀, ht₀⟩ := hno x₀
  let g : ℝ → ℝ := fun t ↦ dist x₀ (ϕ t x₀)
  have hg_cont : Continuous g :=
    continuous_const.dist (ϕ.continuous continuous_id continuous_const)
  have hsub : Icc (0 : ℝ) (g t₀) ⊆ Set.range (dist x₀) := by
    have hivt : Icc (g 0) (g t₀) ⊆ Set.range g := intermediate_value_univ 0 t₀ hg_cont
    rw [show g 0 = 0 by simp [g]] at hivt
    exact hivt.trans fun r ⟨t, ht⟩ ↦ ⟨ϕ t x₀, ht⟩
  have hinf : (Set.range (dist x₀)).Infinite :=
    (Set.Icc_infinite (dist_pos.2 ht₀.symm)).mono hsub
  exact not_finite_iff_infinite.1 fun hfin ↦ hinf (Set.finite_range _)

private lemma classical_integral_lower_bound {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ((∫ x, f x ∂μ : ℝ) : EReal) ≤
      lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) := by
  set If : ℝ := ∫ x, f x ∂μ
  refine ereal_le_of_forall_pos_add fun c hc ↦ ?_
  set σ : ℝ := c / 2
  have hσ : 0 < σ := half_pos hc
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨ε₀, hε₀, hε₀_uc⟩ := Metric.uniformContinuous_iff.1 huc σ hσ
  obtain ⟨B, N₀, hB_meas, hB_gt, hN₀⟩ :=
    exists_egorov_birkhoff_set ϕ μ hErg f one_pos (half_pos (sub_pos.2 hδ.2)) hσ
  have hstep : ∀ᶠ n : ℕ in atTop,
      (((If - c : ℝ) : EReal)) ≤
        (((1 / ((n : ℝ) * 1)) *
          Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * 1) ε₀ f) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn0 : N₀ ≤ n := (le_max_left N₀ 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hN_ge : Real.exp ((n : ℝ) * (If - c)) ≤
        classicalMetricSumInf ϕ μ δ ((n : ℝ) * 1) ε₀ f := by
      rw [mul_one, classicalMetricSumInf_def]
      refine le_csInf
        ((classicalMetricCoverFamily_nonempty ϕ μ hδ.1 (n : ℝ) hε₀).image _) ?_
      rintro _ ⟨F, hF, rfl⟩
      rw [mem_metricCoverFamily_iff] at hF
      let CF : Set M := ⋃ x ∈ F, classicalBowenBall ϕ x (n : ℝ) ε₀
      have hCF_meas : MeasurableSet CF :=
        Finset.measurableSet_biUnion F fun x _ ↦
          (isOpen_classicalBowenBall ϕ x (n : ℝ) ε₀).measurableSet
      have hCF_gt : 1 - δ < μ.real CF := by
        rw [measureReal_def]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [hδ.2]) (measure_ne_top μ _)).1 hF
      have hinter_pos : 0 < μ.real (CF ∩ B) := by
        have h := measureReal_inter_gt hCF_meas hB_meas hCF_gt hB_gt
        linarith [hδ.2]
      have hinter_ne : (CF ∩ B).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, measureReal_empty] at hinter_pos
        exact lt_irrefl 0 hinter_pos
      obtain ⟨y, hyCF, hyB⟩ := hinter_ne
      obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.1 hyCF
      have hdiff_le : |(∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s x)) -
          (∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s y))| ≤ (n : ℝ) * σ := by
        rw [← intervalIntegral.integral_sub (intervalIntegrable_comp_flow ϕ f x 0 _)
          (intervalIntegrable_comp_flow ϕ f y 0 _)]
        have hpt : ∀ s ∈ uIoc 0 (n : ℝ), ‖f (ϕ s x) - f (ϕ s y)‖ ≤ σ := fun s hs ↦ by
          rw [uIoc_of_le hn_pos.le] at hs
          have hd : dist (ϕ s x) (ϕ s y) < ε₀ :=
            mem_classicalBowenBall_iff.1 hyx s ⟨hs.1.le, hs.2⟩
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hε₀_uc hd).le
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hn_pos] at hb
        linarith
      have hclose := hN₀ n hn0 y hyB
      have hy_avg : If - σ < flowBirkhoffAverage (fun t : ℝ ↦ ϕ t) f ((n : ℝ) * 1) y := by
        linarith [(abs_lt.1 hclose).1]
      simp only [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, mul_one] at hy_avg
      have hy_int : (n : ℝ) * (If - σ) < ∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s y) := by
        have hmul := mul_lt_mul_of_pos_left hy_avg hn_pos
        have hcancel : (n : ℝ) * ((n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s y)) =
            ∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s y) := by
          field_simp [hn_pos.ne']
        linarith
      have hx_int : (n : ℝ) * (If - c) ≤ ∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s x) := by
        have habs := (abs_le.1 hdiff_le).1
        have h2σ : (n : ℝ) * c = 2 * ((n : ℝ) * σ) := by simp only [σ]; ring
        linarith
      calc Real.exp ((n : ℝ) * (If - c))
          ≤ Real.exp (∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s x)) := Real.exp_le_exp.2 hx_int
        _ ≤ ∑ z ∈ F, Real.exp (∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s z)) :=
            Finset.single_le_sum
              (f := fun z ↦ Real.exp (∫ s in (0 : ℝ)..(n : ℝ), f (ϕ s z)))
              (fun _ _ ↦ (Real.exp_pos _).le) hxF
    have hlog := Real.log_le_log (Real.exp_pos _) hN_ge
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / ((n : ℝ) * 1))
    have halg : (1 / ((n : ℝ) * 1)) * ((n : ℝ) * (If - c)) = If - c := by
      field_simp [hn_pos.ne']
    rw [halg] at hmul
    exact_mod_cast hmul
  have hlo_c : ((If - c : ℝ) : EReal) ≤
      lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) := by
    rw [lowerPressureLim_def]
    refine le_trans ?_ (le_biSup (fun ε' ↦
      lowerPressureAt (fun t ε'' ↦ classicalMetricSumInf ϕ μ δ t ε'' f) ε')
      (show ε₀ ∈ Ioi (0 : ℝ) from hε₀))
    rw [(classical_time_discretization ϕ μ f hδ.1 one_pos hε₀).2]
    calc ((If - c : ℝ) : EReal)
        = liminf (fun _ : ℕ ↦ ((If - c : ℝ) : EReal)) atTop := by simp
      _ ≤ liminf (fun n : ℕ ↦
            (((1 / ((n : ℝ) * 1)) *
              Real.log (classicalMetricSumInf ϕ μ δ ((n : ℝ) * 1) ε₀ f) : ℝ) : EReal)) atTop :=
          Filter.liminf_le_liminf hstep
  have hadd := add_le_add hlo_c (le_refl (c : EReal))
  rwa [← EReal.coe_add, sub_add_cancel] at hadd

/-- **Classical Katok lower pressure bound for fixed-point-free flows**: for any fixed-point-free
continuous flow `ϕ : Flow ℝ M` on a compact metric space `M`, any `ϕ`-ergodic invariant Borel
probability measure `μ`, any `f : C(M, ℝ)`, and any `δ ∈ (0, 1)`,
`h_μ(ϕ_1) + ∫ f dμ ≤ lowerPressureLim (classicalMetricSumInf ϕ μ δ · · f)`. -/
theorem classical_katok_lower_bound {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) ≤
      lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) := by
  have hne : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : μ (Set.univ : Set M) = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set M), measure_empty] at h1
    exact zero_ne_one h1
  have hinf : Infinite M := infinite_of_fixedPointFree ϕ hno
  obtain ⟨τ, hτ, hErgτ⟩ := exists_pos_ergodic_flow_time μ ϕ hErg
  set If : ℝ := ∫ x, f x ∂μ
  set L : EReal := lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f)
  let R : EReal := L + ((-If : ℝ) : EReal)
  have hR_add : R + (If : EReal) = L := by
    dsimp only [R]
    induction L using EReal.rec with
    | bot => simp
    | top => simp
    | coe a => rw [← EReal.coe_add, ← EReal.coe_add, neg_add_cancel_right]
  have hR_nonneg : (0 : EReal) ≤ R := by
    have hIf : (If : EReal) ≤ L := classical_integral_lower_bound ϕ μ hErg f hδ
    have h1 := add_le_add hIf (le_refl ((-If : ℝ) : EReal))
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h1
    exact h1
  have hks_le_R : (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal ≤ R := by
    induction hR_eq : R using EReal.rec with
    | bot =>
      rw [hR_eq] at hR_nonneg
      exact absurd hR_nonneg (not_le_of_gt (EReal.bot_lt_coe 0))
    | top => exact le_top
    | coe r =>
      have hr_nn : 0 ≤ r := by
        rw [hR_eq] at hR_nonneg
        exact EReal.coe_le_coe_iff.1 hR_nonneg
      have hL_eq : L = ((r + If : ℝ) : EReal) := by
        rw [← hR_add, hR_eq, EReal.coe_add]
      have hks_tau : kolmogorovSinaiEntropy (ϕ τ) μ ≤ ENNReal.ofReal (τ * r) := by
        rw [kolmogorovSinaiEntropy_eq_iSup_zero_frontier_three_le (ϕ τ) μ (hErg.1 τ)]
        refine iSup₂_le fun ξ hξ ↦ ?_
        have hpart : ((1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ + If : ℝ) : EReal) ≤ L :=
          classical_katok_lower_bound_partition_lim ϕ μ hErg.1 hτ hErgτ ξ
            hξ.1 hξ.2.1 hξ.2.2 hδ f
        rw [hL_eq] at hpart
        have hreal : 1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ + If ≤ r + If :=
          EReal.coe_le_coe_iff.1 hpart
        have hdyn : dynamicalPartitionEntropy (ϕ τ) μ ξ ≤ τ * r := by
          have h1 : 1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ ≤ r := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
          have hcancel : τ * (1 / τ * dynamicalPartitionEntropy (ϕ τ) μ ξ) =
              dynamicalPartitionEntropy (ϕ τ) μ ξ := by field_simp [hτ.ne']
          linarith
        exact ENNReal.ofReal_le_ofReal hdyn
      have habr : kolmogorovSinaiEntropy (ϕ τ) μ =
          ENNReal.ofReal τ * kolmogorovSinaiEntropy (ϕ 1) μ := by
        simpa only [abs_of_pos hτ] using kolmogorovSinaiEntropy_flow_apply ϕ μ hErg.1 τ
      have hks1 : kolmogorovSinaiEntropy (ϕ 1) μ ≤ ENNReal.ofReal r := by
        calc kolmogorovSinaiEntropy (ϕ 1) μ
            = (ENNReal.ofReal (1 / τ) * ENNReal.ofReal τ) * kolmogorovSinaiEntropy (ϕ 1) μ := by
              rw [← ENNReal.ofReal_mul (one_div_pos.2 hτ).le, one_div_mul_cancel hτ.ne',
                ENNReal.ofReal_one, one_mul]
          _ = ENNReal.ofReal (1 / τ) * kolmogorovSinaiEntropy (ϕ τ) μ := by
              rw [mul_assoc, ← habr]
          _ ≤ ENNReal.ofReal (1 / τ) * ENNReal.ofReal (τ * r) :=
              mul_le_mul_right hks_tau _
          _ = ENNReal.ofReal r := by
              rw [← ENNReal.ofReal_mul (one_div_pos.2 hτ).le]
              congr 1; field_simp [hτ.ne']
      have h1 : (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal ≤ (ENNReal.ofReal r).toEReal :=
        EReal.coe_ennreal_strictMono.monotone hks1
      have h2 : (ENNReal.ofReal r).toEReal = (r : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr_nn]
      exact h1.trans_eq h2
  calc (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + (If : EReal)
      ≤ R + (If : EReal) := by gcongr
    _ = L := hR_add

/-- **He–Yang–Gao Theorem 1 (2004)**: for a fixed-point-free continuous flow `ϕ : Flow ℝ M` on a
compact metric space `M`, any `ϕ`-ergodic invariant Borel probability measure `μ`, any
`f : C(M, ℝ)`, and any `δ ∈ (0, 1)`, the classical upper and lower metric pressures both equal
`h_μ(ϕ_1) + ∫ f dμ`. -/
theorem he_yang_gao_theorem_1 {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) =
      (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) ∧
    lowerPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f) =
      (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) := by
  have hup := classical_katok_upper_bound ϕ μ hErg f hδ
  have hlo := classical_katok_lower_bound ϕ hno μ hErg f hδ
  have hle := lowerPressureLim_le_upperPressureLim (fun t ε ↦ classicalMetricSumInf ϕ μ δ t ε f)
  exact ⟨le_antisymm hup (hlo.trans hle), le_antisymm (hle.trans hup) hlo⟩

/-- **Theorem A.4** (Appendix A): for a fixed-point-free continuous flow `ϕ : Flow ℝ M` on a
compact metric space `M`, any `ϕ`-ergodic invariant Borel probability measure `μ`, any
`f : C(M, ℝ)`, and any `δ ∈ (0, 1)`, the reparametrized upper and lower metric pressures both equal
`h_μ(ϕ_1) + ∫ f dμ`. -/
theorem theorem_A_4_reparam_katok_formula {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    upperPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) =
      (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) ∧
    lowerPressureLim (fun t ε ↦ reparamMetricSumInf ϕ μ δ t ε f) =
      (kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal) := by
  obtain ⟨heq_up, heq_lo⟩ := lemma_A_3_metric_pressure_eq ϕ hno μ f hδ.1
  obtain ⟨hcl_up, hcl_lo⟩ := he_yang_gao_theorem_1 ϕ hno μ hErg f hδ
  exact ⟨heq_up.symm.trans hcl_up, heq_lo.symm.trans hcl_lo⟩

private lemma reparamMetricSumInf_anti_eps {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] (ϕ : Flow ℝ M) (μ : Measure M) [IsProbabilityMeasure μ]
    {δ t ε₁ ε₂ : ℝ} (hδ0 : 0 < δ) (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (f : C(M, ℝ)) :
    reparamMetricSumInf ϕ μ δ t ε₂ f ≤ reparamMetricSumInf ϕ μ δ t ε₁ f := by
  have hne₁ : (metricCoverFamily (reparamBowenBall ϕ) μ δ t ε₁).Nonempty := by
    obtain ⟨F, hF⟩ := classicalMetricCoverFamily_nonempty ϕ μ hδ0 t hε₁
    refine ⟨F, mem_metricCoverFamily_iff.2 ((mem_metricCoverFamily_iff.1 hF).trans_le ?_)⟩
    exact measure_mono (iUnion₂_mono fun x _ ↦ classicalBowenBall_subset_reparamBowenBall ϕ x t ε₁)
  rw [reparamMetricSumInf_def, reparamMetricSumInf_def]
  refine csInf_le_csInf ⟨0, ?_⟩ (hne₁.image _) (Set.image_mono fun F hF ↦ ?_)
  · rintro _ ⟨H, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  · exact mem_metricCoverFamily_iff.2 ((mem_metricCoverFamily_iff.1 hF).trans_le
      (measure_mono (iUnion₂_mono fun x _ ↦ reparamBowenBall_mono_eps ϕ x t h12)))

/-- **Theorem A.4** (explicit `ε → 0⁺` limit form): as `ε → 0⁺`, both `upperPressureAt` and
`lowerPressureAt` for `reparamMetricSumInf` converge to `h_μ(ϕ_1) + ∫ f dμ`. -/
theorem theorem_A_4_reparam_katok_tendsto {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ϕ : Flow ℝ M)
    (hno : ∀ x : M, ∃ t : ℝ, ϕ t x ≠ x) (μ : Measure M) [IsProbabilityMeasure μ]
    (hErg : IsFamilyErgodic (fun t : ℝ ↦ ϕ t) μ) (f : C(M, ℝ))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ upperPressureAt (fun t ε' ↦ reparamMetricSumInf ϕ μ δ t ε' f) ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal))) ∧
    Tendsto (fun ε : ℝ ↦ lowerPressureAt (fun t ε' ↦ reparamMetricSumInf ϕ μ δ t ε' f) ε)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((kolmogorovSinaiEntropy (ϕ 1) μ).toEReal + ((∫ x, f x ∂μ : ℝ) : EReal))) := by
  obtain ⟨hup_eq, hlo_eq⟩ := theorem_A_4_reparam_katok_formula ϕ hno μ hErg f hδ
  have hanti_pt : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → ∀ᶠ t : ℝ in atTop,
      (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t b f) : ℝ) : EReal) ≤
        (((1 / t) * Real.log (reparamMetricSumInf ϕ μ δ t a f) : ℝ) : EReal) := by
    intro a b ha hab
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < reparamMetricSumInf ϕ μ δ t b f :=
      (Real.exp_pos _).trans_le
        (exp_neg_norm_le_reparamMetricSumInf ϕ μ hδ.1 ht.le (ha.trans_le hab) f)
    have hle := reparamMetricSumInf_anti_eps ϕ μ (t := t) hδ.1 ha hab f
    exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) (by positivity)
  constructor
  · rw [← hup_eq, upperPressureLim_def]
    refine tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ ?_
    rw [upperPressureAt_def, upperPressureAt_def]
    exact Filter.limsup_le_limsup (hanti_pt ha hab)
  · rw [← hlo_eq, lowerPressureLim_def]
    refine tendsto_nhdsWithin_Ioi_zero_of_antitoneOn fun a b ha hab ↦ ?_
    rw [lowerPressureAt_def, lowerPressureAt_def]
    exact Filter.liminf_le_liminf (hanti_pt ha hab)

end FixedPointFreeKatok

end Papers.arxiv_2510_27216
