module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import PaperLib.Optimization.Control.TrajectoryCompactness

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Repaired Control-Affine Optimal Control Existence Theorem

Formalizes the repaired control-affine existence theorem (minimization and maximization, for both
locally Lipschitz and `C¹` vector fields of global linear growth over `[0, T]` with `0 ≤ T`)
corresponding to Proposition 2.2 of Kemajou-Brown et al.
(`arXiv:2505.18209v1`), proved under standard Lean axioms.

## Main declarations

- `IsControlAffineAdmissible`: Carathéodory admissibility predicate for `(y, u)` on `[0, T]` under
  control-affine dynamics `F₀(y) + ∑ k, u_k • F_k(y)`.
- `norm_le_of_linearGrowth_controlAffine`: uniform trajectory bound from global linear growth and
  compact control set `U`.
- `exists_isControlAffineAdmissible_const`: global Carathéodory trajectory existence on `[0, T]`
  for any constant control `u₀ ∈ U` under locally Lipschitz linear-growth dynamics.
- `exists_optimalControl_controlAffine_min_of_linearGrowth`,
  `exists_optimalControl_controlAffine_max_of_linearGrowth`,
  `exists_optimalControl_controlAffine_min`,
  `exists_optimalControl_controlAffine_max`,
  `witness_exists_optimalControl_controlAffine_min`.

## Source correspondence

- `Optimal_Control_Max.tex` (`\label{prelim}`, Proposition
  `\label{ExistContr}`, lines 230–256): existence of optimal controls for control-affine Bolza
  problems over compact convex nonempty control sets.

## Formalization Notes

- Proposition 2.2 in `arXiv:2505.18209v1` omits control-affinity of the
  dynamics `f` (without which weak control limits need not preserve the ODE trajectory relation
  even under smooth linearly bounded data). Adding control-affinity yields attainment for both
  convex minimization and concave maximization over compact convex nonempty control sets `U`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2505_18209

section ControlAffineExistence

/-- Admissibility predicate for a control-affine Carathéodory trajectory `(y, u)` on `[0, T]`. -/
def IsControlAffineAdmissible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (x₀ : E) (T : ℝ) (U : Set (Fin m → ℝ)) (F₀ : E → E) (F : Fin m → E → E)
    (y : ℝ → E) (u : ℝ → (Fin m → ℝ)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) ∧ ContinuousOn y (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin m, u s k • F k (y s))

lemma isControlAffineAdmissible_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (x₀ : E) (T : ℝ) (U : Set (Fin m → ℝ)) (F₀ : E → E) (F : Fin m → E → E) (y : ℝ → E)
    (u : ℝ → (Fin m → ℝ)) : IsControlAffineAdmissible x₀ T U F₀ F y u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) ∧ ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          y t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin m, u s k • F k (y s))) := by rfl

@[simp, grind =]
lemma isControlAffineAdmissible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    {x₀ : E} {T : ℝ} {U : Set (Fin m → ℝ)} {F₀ : E → E} {F : Fin m → E → E} {y : ℝ → E}
    {u : ℝ → (Fin m → ℝ)} : IsControlAffineAdmissible x₀ T U F₀ F y u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) ∧ ContinuousOn y (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          y t = x₀ + ∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)) := by rfl

private lemma aestronglyMeasurable_controlAffine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {T : ℝ} {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀)
    (hF : ∀ k, Continuous (F k)) {y : ℝ → E} {u : ℝ → (Fin m → ℝ)}
    (hy : ContinuousOn y (Icc 0 T)) (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun s ↦ F₀ (y s) + ∑ k : Fin m, u s k • F k (y s))
      (volume.restrict (Icc 0 T)) :=
  ((hF₀.comp_continuousOn hy).aestronglyMeasurable measurableSet_Icc).add
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((continuous_apply k).comp_aestronglyMeasurable hu).smul
        (((hF k).comp_continuousOn hy).aestronglyMeasurable measurableSet_Icc))

private lemma norm_le_exp_of_linearGrowth_controlAffine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {T R_U : ℝ} (hR_U : 0 ≤ R_U) {U : Set (Fin m → ℝ)}
    (hU_bdd : ∀ v ∈ U, ‖v‖ ≤ R_U) {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀)
    (hF : ∀ k, Continuous (F k)) {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) {x₀ : E} {y : ℝ → E} {u : ℝ → (Fin m → ℝ)}
    (hadm : IsControlAffineAdmissible x₀ T U F₀ F y u) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ≤ (1 + ‖x₀‖) * Real.exp (M * (1 + (m : ℝ) * R_U) * T) := by
  let K : ℝ := M * (1 + (m : ℝ) * R_U)
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨hu_meas, hu_mem, hy_cont, hy_eq⟩ := hadm
  intro t ht
  obtain ⟨Ky, hKy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  have hg_meas := aestronglyMeasurable_controlAffine hF₀ hF hy_cont hu_meas
  have hg_bound : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ‖F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)‖ ≤ K * (1 + ‖y s‖) :=
    hu_mem.mono fun s hs_mem ↦ by
      have hsum : ‖∑ k : Fin m, u s k • F k (y s)‖ ≤ (m : ℝ) * R_U * (M * (1 + ‖y s‖)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((norm_le_pi_norm (u s) k).trans (hU_bdd _ hs_mem)) (hF_lin k (y s))
          (norm_nonneg _) hR_U
      exact (norm_add_le _ _).trans (by dsimp only [K]; linarith [hF₀_lin (y s), hsum])
  have hg_int : IntegrableOn (fun s ↦ F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)) (Icc 0 T) :=
    (integrableOn_const (C := K * (1 + max Ky 0)) (hs := measure_Icc_lt_top.ne)).mono' hg_meas
      (by filter_upwards [hg_bound, ae_restrict_mem measurableSet_Icc] with s hsb hs
          exact hsb.trans (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl ((hKy s hs).trans (le_max_left Ky 0))) hK_nn))
  have hgr_ineq : ∀ r ∈ Icc 0 T, 1 + ‖y r‖ ≤ (1 + ‖x₀‖) + ∫ s in (0 : ℝ)..r, K * (1 + ‖y s‖) :=
    fun r hr ↦ by
      have hg_ii : IntervalIntegrable
          (fun s ↦ F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hg_int.mono_set (Icc_subset_Icc_right hr.2))
      have hk_ii : IntervalIntegrable (fun s ↦ K * (1 + ‖y s‖)) volume 0 r :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          ((continuousOn_const.mul (continuousOn_const.add hy_cont.norm)).mono
            (Icc_subset_Icc_right hr.2) |>.integrableOn_Icc)
      have h1 : ‖y r‖ ≤ ‖x₀‖ + ∫ s in (0 : ℝ)..r, ‖F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)‖ := by
        rw [hy_eq r hr]
        exact (norm_add_le _ _).trans
          (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.1))
      have h2 := intervalIntegral.integral_mono_ae_restrict hr.1 hg_ii.norm hk_ii
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) hg_bound)
      linarith
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun r ↦ 1 + ‖y r‖) (k := fun _ ↦ K) (a := 0) (b := T) (C := 1 + ‖x₀‖)
    (continuousOn_const.add hy_cont.norm) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hK_nn) hgr_ineq t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t K] at hgr
  have hle : (1 + ‖x₀‖) * Real.exp (K * t) ≤ (1 + ‖x₀‖) * Real.exp (K * T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK_nn))
      (by positivity)
  linarith [norm_nonneg (y t)]

/-- Uniform trajectory norm bound on `[0, T]` from global linear growth and compact control set. -/
theorem norm_le_of_linearGrowth_controlAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T : ℝ} {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k))
    {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) (x₀ : E) :
    ∃ R : ℝ, ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u → ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R := by
  obtain ⟨C_U, hC_U⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R_U := max C_U 0
  have hU_bdd : ∀ v ∈ U, ‖v‖ ≤ R_U := fun v hv ↦
    (dist_zero_right v ▸ Metric.mem_closedBall.mp (hC_U hv)).trans (le_max_left C_U 0)
  exact ⟨(1 + ‖x₀‖) * Real.exp (M * (1 + (m : ℝ) * R_U) * T), fun _ _ hadm ↦
    norm_le_exp_of_linearGrowth_controlAffine (le_max_right C_U 0) hU_bdd hF₀ hF hM hF₀_lin
      hF_lin hadm⟩

/-- Global existence of a Carathéodory trajectory on `[0, T]` for any constant admissible control
`u₀ ∈ U` under locally Lipschitz control-affine dynamics of global linear growth. -/
theorem exists_isControlAffineAdmissible_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) {u₀ : Fin m → ℝ} (hu₀ : u₀ ∈ U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : LocallyLipschitz F₀)
    (hF : ∀ k, LocallyLipschitz (F k)) {M : ℝ} (hM : 0 ≤ M)
    (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖)) (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖))
    (x₀ : E) : ∃ y : ℝ → E, IsControlAffineAdmissible x₀ T U F₀ F y (fun _ ↦ u₀) := by
  obtain ⟨C_U, hC_U⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R_U := max C_U 0
  have hR_U : 0 ≤ R_U := le_max_right C_U 0
  have hU_bdd : ∀ v ∈ U, ‖v‖ ≤ R_U := fun v hv ↦
    (dist_zero_right v ▸ Metric.mem_closedBall.mp (hC_U hv)).trans (le_max_left C_U 0)
  let K : ℝ := M * (1 + (m : ℝ) * R_U)
  let R : ℝ := (1 + ‖x₀‖) * Real.exp (K * T) + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨K₀, hK₀⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R) hF₀.locallyLipschitzOn
  choose KF hKF using fun k : Fin m ↦ LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R) (hF k).locallyLipschitzOn
  let F₀' : E → E := F₀ ∘ TauCeti.radialRetraction R
  let F' : Fin m → E → E := fun k ↦ F k ∘ TauCeti.radialRetraction R
  have hF₀'_lip : LipschitzWith (K₀ * 2) F₀' := hK₀.comp_radialRetraction hR_nn
  have hF'_lip : ∀ k, LipschitzWith (KF k * 2) (F' k) :=
    fun k ↦ (hKF k).comp_radialRetraction hR_nn
  have hret_le : ∀ x : E, ‖TauCeti.radialRetraction R x‖ ≤ ‖x‖ := fun x ↦ by
    rw [TauCeti.norm_radialRetraction hR_nn x]; exact min_le_left _ _
  have hF₀'_lin : ∀ x, ‖F₀' x‖ ≤ M * (1 + ‖x‖) := fun x ↦
    (hF₀_lin _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hret_le x)) hM)
  have hF'_lin : ∀ k x, ‖F' k x‖ ≤ M * (1 + ‖x‖) := fun k x ↦
    (hF_lin k _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hret_le x)) hM)
  let L_f : ℝ := (K₀ * 2 : ℝ≥0) + ∑ k : Fin m, |u₀ k| * (KF k * 2 : ℝ≥0)
  let f : ℝ → E → E := fun _ x ↦ F₀' x + ∑ k : Fin m, u₀ k • F' k x
  have hf : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ L_f) :=
    ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity, fun _ ↦ aestronglyMeasurable_const,
      integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ x z ↦ by
        have h0 : ‖F₀' x - F₀' z‖ ≤ (K₀ * 2 : ℝ≥0) * ‖x - z‖ := by
          simpa only [dist_eq_norm] using hF₀'_lip.dist_le_mul x z
        have hsum : ‖∑ k : Fin m, (u₀ k • F' k x - u₀ k • F' k z)‖ ≤
            (∑ k : Fin m, |u₀ k| * (KF k * 2 : ℝ≥0)) * ‖x - z‖ := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
            (Finset.sum_mul _ _ _).symm)
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [dist_eq_norm] using (hF'_lip k).dist_le_mul x z
        have hsub : f 0 x - f 0 z =
            (F₀' x - F₀' z) + ∑ k : Fin m, (u₀ k • F' k x - u₀ k • F' k z) := by
          simp only [f, Finset.sum_sub_distrib, add_sub_add_comm]
        calc ‖f 0 x - f 0 z‖ ≤ ‖F₀' x - F₀' z‖ +
              ‖∑ k : Fin m, (u₀ k • F' k x - u₀ k • F' k z)‖ := hsub ▸ norm_add_le _ _
          _ ≤ L_f * ‖x - z‖ := by dsimp only [L_f]; linarith⟩
  let y := hf.forwardSol x₀
  have hadm' : IsControlAffineAdmissible x₀ T U F₀' F' y (fun _ ↦ u₀) :=
    ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hu₀,
      hf.continuousOn_forwardSol x₀, hf.forwardSol_eq_add_intervalIntegral x₀⟩
  have hy_le : ∀ s ∈ Icc 0 T, ‖y s‖ ≤ R := fun s hs ↦ by
    have h1 := norm_le_exp_of_linearGrowth_controlAffine hR_U hU_bdd hF₀'_lip.continuous
      (fun k ↦ (hF'_lip k).continuous) hM hF₀'_lin hF'_lin hadm' s hs
    dsimp only [R, K]; linarith
  refine ⟨y, aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hu₀,
    hf.continuousOn_forwardSol x₀, fun t ht ↦ ?_⟩
  rw [hadm'.2.2.2 t ht]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hret : TauCeti.radialRetraction R (y s) = y s :=
    TauCeti.radialRetraction_of_norm_le (hy_le s ⟨hs.1, hs.2.trans ht.2⟩)
  simp only [F₀', F', Function.comp_apply, hret]

private lemma continuousOn_comp_aestronglyMeasurable {α β γ : Type*} [MeasurableSpace α]
    [PseudoMetricSpace β] [PseudoMetricSpace γ] {μ : Measure α} {s : Set β}
    {f : α → β} {g : β → γ} (hg : ContinuousOn g s) (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ᵐ a ∂μ, f a ∈ s) : AEStronglyMeasurable (fun a ↦ g (f a)) μ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [ae_iff] using hfs)
    have hz : AEStronglyMeasurable (fun a ↦ g (f a)) (0 : Measure α) :=
      aestronglyMeasurable_zero_measure _
    rwa [hμ0]
  · let f_sub : α → s := fun a ↦ if h : f a ∈ s then ⟨f a, h⟩ else ⟨b₀, hb₀⟩
    have hf_eq : (fun a ↦ (f_sub a : β)) =ᵐ[μ] f := hfs.mono fun a ha ↦ by simp [f_sub, ha]
    exact ((continuousOn_iff_continuous_domRestrict.mp hg).comp_aestronglyMeasurable
      ((Topology.IsEmbedding.subtypeVal (p := fun x : β ↦ x ∈ s)).aestronglyMeasurable_comp_iff.mp
        (hf.congr hf_eq.symm))).congr (hfs.mono fun a ha ↦ by simp [f_sub, ha, Set.domRestrict])

private lemma mem_cb0 {E : Type*} [SeminormedAddCommGroup E] {x : E} {r : ℝ} :
    x ∈ Metric.closedBall (0 : E) r ↔ ‖x‖ ≤ r := by
  rw [Metric.mem_closedBall, dist_zero_right]

private lemma intervalIntegrable_lagrangian {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {T R B_L : ℝ} (hT : 0 ≤ T) {U : Set (Fin m → ℝ)} {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cont : ContinuousOn (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ Set.univ ×ˢ U))
    (hL_bd : ∀ q ∈ Icc 0 T ×ˢ Metric.closedBall (0 : E) R ×ˢ U, |L q.1 q.2.1 q.2.2| ≤ B_L)
    {z : ℝ → E} {w : ℝ → (Fin m → ℝ)} (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_bd : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ R)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ U) :
    IntervalIntegrable (fun t ↦ L t (z t) (w t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (integrableOn_const (C := B_L) (hs := measure_Icc_lt_top.ne)).mono'
    (continuousOn_comp_aestronglyMeasurable hL_cont
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).prodMk
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).prodMk hw_meas))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hw_mem] with t ht htu
          exact ⟨ht, mem_univ _, htu⟩)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hw_mem] with t ht htu
  exact hL_bd (t, z t, w t) ⟨ht, mem_cb0.mpr (hz_bd t ht), htu⟩

private lemma controlAffine_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {T R' R_U M_f : ℝ} (hR_U_nn : 0 ≤ R_U)
    {U : Set (Fin m → ℝ)} (hU_bdd : ∀ v ∈ U, ‖v‖ ≤ R_U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k))
    (hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R', ‖F₀ x‖ ≤ M_f)
    (hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R', ‖F k x‖ ≤ M_f) {x₀ : E} {y : ℝ → E}
    {u : ℝ → (Fin m → ℝ)} (hadm : IsControlAffineAdmissible x₀ T U F₀ F y u)
    (hy_R' : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R') :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖y t - y s‖ ≤ (M_f + (m : ℝ) * (R_U * M_f)) * |t - s| := by
  intro s hs t ht; obtain ⟨hu_meas, hu_mem, hy_cont, hy_eq⟩ := hadm
  let L_unif := M_f + (m : ℝ) * (R_U * M_f)
  have hg_bdd : ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      ‖F₀ (y τ) + ∑ k : Fin m, u τ k • F k (y τ)‖ ≤ L_unif := by
    filter_upwards [hu_mem, ae_restrict_mem measurableSet_Icc] with τ hτu hτ
    have hy_mem := mem_cb0.mpr (hy_R' τ hτ)
    have hsum : ‖∑ k : Fin m, u τ k • F k (y τ)‖ ≤ (m : ℝ) * (R_U * M_f) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((norm_le_pi_norm (u τ) k).trans (hU_bdd _ hτu)) (hF_b k _ hy_mem)
        (norm_nonneg _) hR_U_nn
    exact (norm_add_le _ _).trans (add_le_add (hF₀_b _ hy_mem) hsum)
  have hg_int : IntegrableOn (fun τ ↦ F₀ (y τ) + ∑ k : Fin m, u τ k • F k (y τ)) (Icc 0 T) :=
    (integrableOn_const (C := L_unif) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_controlAffine hF₀ hF hy_cont hu_meas) hg_bdd
  have h_le : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → ‖y b - y a‖ ≤ L_unif * (b - a) := by
    intro a ha b hb hab
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ha.2))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hg_int.mono_set (Icc_subset_Icc ha.1 hb.2))
    rw [show y b - y a = ∫ τ in a..b, (F₀ (y τ) + ∑ k : Fin m, u τ k • F k (y τ)) by
      rw [hy_eq b hb, hy_eq a ha, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]]
    refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ intervalIntegrable_const).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_bdd] with τ hτ hτab
    exact hτ ⟨ha.1.trans hτab.1.le, hτab.2.trans hb.2⟩
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact h_le s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact h_le t ht s hs hts

private lemma exists_subseq_controlAffine_weak_and_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T R : ℝ} (hT : 0 < T)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k))
    {x₀ : E} {y : ℕ → ℝ → E} {u : ℕ → ℝ → (Fin m → ℝ)}
    (hadm : ∀ j, IsControlAffineAdmissible x₀ T U F₀ F (y j) (u j))
    (hy_bdd : ∀ j, ∀ t ∈ Icc 0 T, ‖y j t‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E) (u_lim : ℝ → (Fin m → ℝ)),
      StrictMono φ ∧ IsControlAffineAdmissible x₀ T U F₀ F y_lim u_lim ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 T) ∧
      (∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 T) →
        Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, u (φ r) t k * ψ t) atTop
          (𝓝 (∫ t in (0 : ℝ)..T, u_lim t k * ψ t))) := by
  let R' := max R 0
  have hy_R' : ∀ j, ∀ t ∈ Icc 0 T, ‖y j t‖ ≤ R' :=
    fun j t ht ↦ (hy_bdd j t ht).trans (le_max_left R 0)
  obtain ⟨C_U, hC_U⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  let R_U := max C_U 0; have hR_U_nn : 0 ≤ R_U := le_max_right C_U 0
  have hU_bdd : ∀ v ∈ U, ‖v‖ ≤ R_U := fun v hv ↦
    (dist_zero_right v ▸ Metric.mem_closedBall.mp (hC_U hv)).trans (le_max_left C_U 0)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : E) R').exists_bound_of_continuousOn hF₀.continuousOn
  choose Mf hMf using fun k : Fin m ↦
    (isCompact_closedBall (0 : E) R').exists_bound_of_continuousOn (hF k).continuousOn
  let M_f := max M₀ 0 + ∑ k : Fin m, max (Mf k) 0
  have hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R', ‖F₀ x‖ ≤ M_f := fun x hx ↦ by
    have := Finset.sum_nonneg (s := Finset.univ) fun k : Fin m ↦ fun _ ↦ le_max_right (Mf k) 0
    linarith [(hM₀ x hx).trans (le_max_left M₀ 0)]
  have hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R', ‖F k x‖ ≤ M_f := fun k x hx ↦ by
    have h1 := (hMf k x hx).trans (le_max_left (Mf k) 0)
    have h2 := Finset.single_le_sum (fun j _ ↦ le_max_right (Mf j) 0) (Finset.mem_univ k)
    linarith [le_max_right M₀ 0]
  let L_unif := M_f + (m : ℝ) * (R_U * M_f)
  have hy_lip := fun j ↦ controlAffine_lipschitz hR_U_nn hU_bdd hF₀ hF hF₀_b hF_b (hadm j) (hy_R' j)
  let Y (j : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) T) E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ y j t.1, (hadm j).2.2.1.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R')
      (isCompact_closedBall 0 R') (range Y) (fun _ t ⟨j, h⟩ ↦ by
        rw [← h, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        exact mem_cb0.mpr (hy_R' j t.1 t.2)) ?_
    rw [Equicontinuous]; intro t₀; rw [Metric.equicontinuousAt_iff_pair]; intro ε hε
    have hL_nn : 0 ≤ L_unif := by
      have : 0 ≤ M_f := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      positivity
    let δ := ε / (2 * (L_unif + 1))
    refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ (div_pos hε (by positivity)),
      fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
    change dist (y j t₁.1) (y j t₂.1) < ε; rw [dist_eq_norm]
    have h1 : |t₁.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht₁
    have h2 : |t₂.1 - t₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht₂
    have hdist : |t₁.1 - t₂.1| < 2 * δ := by
      linarith [show |t₁.1 - t₂.1| ≤ |t₁.1 - t₀.1| + |t₂.1 - t₀.1| by
        simpa only [sub_sub_sub_cancel_right] using abs_sub (t₁.1 - t₀.1) (t₂.1 - t₀.1)]
    calc ‖y j t₁.1 - y j t₂.1‖ ≤ L_unif * |t₁.1 - t₂.1| := hy_lip j t₂.1 t₂.2 t₁.1 t₁.2
      _ ≤ (L_unif + 1) * |t₁.1 - t₂.1| := by nlinarith [abs_nonneg (t₁.1 - t₂.1)]
      _ < (L_unif + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by dsimp only [δ]; field_simp
  obtain ⟨Y_lim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hY_compact.isSeqCompact fun j ↦ subset_closure (mem_range_self j)
  let y_lim := IccExtend hT.le Y_lim.toContinuousMap
  obtain ⟨η, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    Dynamics.exists_subseq_weak_tendsto_mem_convex hT.le hU_comp hU_conv
      (fun r ↦ (hadm (ψ r)).1) (fun r ↦ (hadm (ψ r)).2.1)
  let φ := ψ ∘ η
  have hy_unif_φ : TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩; rw [dist_comm]
      exact (show dist (y (φ r) t) (y_lim t) = dist (Y (φ r) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) by
        simp [Y, y_lim, IccExtend_of_mem hT.le _ ht]).trans_lt
        ((BoundedContinuousFunction.dist_coe_le_dist _).trans_lt
          (hN (η r) (hr.trans (hη_mono.id_le r))))
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) :=
    hy_unif_φ.continuousOn (Eventually.of_forall fun r ↦ (hadm (φ r)).2.2.1).frequently
  have hy_lim_bdd : ∀ s ∈ Icc 0 T, ‖y_lim s‖ ≤ R' := fun s hs ↦
    le_of_tendsto (hy_unif_φ.tendsto_at hs).norm (Eventually.of_forall fun r ↦ hy_R' (φ r) s hs)
  have hu_bdd : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖u j s‖ ≤ R_U := fun j ↦
    (hadm j).2.1.mono fun s hs ↦ hU_bdd _ hs
  have hu_lim_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖u_lim s‖ ≤ R_U :=
    hu_lim_mem.mono fun s hs ↦ hU_bdd _ hs
  have hy_lim_eq : ∀ t ∈ Icc 0 T, y_lim t = x₀ +
      ∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)) := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hsub_ioc : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans hsub
    have h_ctrl_int : ∀ (k : Fin m) (z : ℝ → E) (w : ℝ → (Fin m → ℝ)), ContinuousOn z (Icc 0 T) →
        (∀ s ∈ Icc 0 T, ‖z s‖ ≤ R') → AEStronglyMeasurable w (volume.restrict (Icc 0 T)) →
        (∀ᵐ s ∂volume.restrict (Icc 0 T), ‖w s‖ ≤ R_U) →
        IntervalIntegrable (fun s ↦ w s k • F k (z s)) volume 0 t := fun k z w hz hzb hwm hwb ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := R_U * M_f)).mono_set hsub).mono'
          ((((continuous_apply k).comp_aestronglyMeasurable hwm).smul
            (((hF k).comp_continuousOn hz).aestronglyMeasurable measurableSet_Icc)).mono_measure
              (Measure.restrict_mono hsub le_rfl))
          (by filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwb,
                ae_restrict_mem measurableSet_Icc] with s hsw hs
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul ((norm_le_pi_norm (w s) k).trans hsw)
                (hF_b k _ (mem_cb0.mpr (hzb s (hsub hs)))) (norm_nonneg _) hR_U_nn))
    have hsplit : ∀ (z : ℝ → E) (w : ℝ → (Fin m → ℝ)), ContinuousOn z (Icc 0 T) →
        (∀ s ∈ Icc 0 T, ‖z s‖ ≤ R') → AEStronglyMeasurable w (volume.restrict (Icc 0 T)) →
        (∀ᵐ s ∂volume.restrict (Icc 0 T), ‖w s‖ ≤ R_U) →
        (∫ s in (0 : ℝ)..t, (F₀ (z s) + ∑ k : Fin m, w s k • F k (z s))) =
          (∫ s in (0 : ℝ)..t, F₀ (z s)) + ∑ k : Fin m, ∫ s in (0 : ℝ)..t, w s k • F k (z s) :=
      fun z w hz hzb hwm hwb ↦ by
        have hdrift : IntervalIntegrable (fun s ↦ F₀ (z s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hF₀.comp_continuousOn hz).integrableOn_Icc.mono_set hsub)
        have hsum_ii : IntervalIntegrable (fun s ↦ ∑ k : Fin m, w s k • F k (z s)) volume 0 t := by
          rw [show (fun s ↦ ∑ k : Fin m, w s k • F k (z s)) =
            ∑ k : Fin m, fun s ↦ w s k • F k (z s) by ext s; simp]
          exact IntervalIntegrable.sum Finset.univ fun k _ ↦ h_ctrl_int k z w hz hzb hwm hwb
        rw [intervalIntegral.integral_add hdrift hsum_ii,
          intervalIntegral.integral_finsetSum fun k _ ↦ h_ctrl_int k z w hz hzb hwm hwb]
    have hdrift_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, F₀ (y (φ r) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, F₀ (y_lim s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ M_f)
        (fun r ↦ (((hF₀.comp_continuousOn (hadm (φ r)).2.2.1).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl)))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun r ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          hF₀_b _ (mem_cb0.mpr (hy_R' (φ r) s (hsub_ioc hs))))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          (hF₀.tendsto (y_lim s)).comp (hy_unif_φ.tendsto_at (hsub_ioc hs)))
    have hctrl_tend : ∀ k : Fin m, Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, u (φ r) s k • F k (y (φ r) s)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, u_lim s k • F k (y_lim s))) := fun k ↦ by
      have hweak_k := Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul hT.le
        (left_mem_Icc.mpr hT.le) ht ht.1
        (fun r ↦ (continuous_apply k).comp_aestronglyMeasurable (hadm (φ r)).1)
        (fun r ↦ (hu_bdd (φ r)).mono fun s hs ↦ (norm_le_pi_norm (u (φ r) s) k).trans hs)
        ((continuous_apply k).comp_aestronglyMeasurable hu_lim_meas)
        (hu_lim_bdd.mono fun s hs ↦ (norm_le_pi_norm (u_lim s) k).trans hs)
        (hweak k) ((hF k).comp_continuousOn hy_lim_cont).integrableOn_Icc
      have hnorm_tend : Tendsto (fun r ↦
          ∫ s in (0 : ℝ)..t, R_U * ‖F k (y (φ r) s) - F k (y_lim s)‖) atTop (𝓝 0) := by
        simp_rw [intervalIntegral.integral_of_le ht.1]
        suffices Tendsto (fun r ↦ ∫ s in Ioc (0 : ℝ) t, R_U * ‖F k (y (φ r) s) - F k (y_lim s)‖)
            atTop (𝓝 (∫ _ in Ioc (0 : ℝ) t, (0 : ℝ))) by simpa only [integral_zero] using this
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ R_U * (M_f + M_f))
          (fun r ↦ ((continuousOn_const.mul (((hF k).comp_continuousOn (hadm (φ r)).2.2.1).sub
            ((hF k).comp_continuousOn hy_lim_cont)).norm).aestronglyMeasurable
              measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl))
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun r ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hR_U_nn (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
              (hF_b k _ (mem_cb0.mpr (hy_R' (φ r) s (hsub_ioc hs))))
              (hF_b k _ (mem_cb0.mpr (hy_lim_bdd s (hsub_ioc hs)))))) hR_U_nn)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hpt : Tendsto (fun r ↦ F k (y (φ r) s) - F k (y_lim s)) atTop (𝓝 0) := by
              simpa only [Function.comp_apply, sub_self] using
                (((hF k).tendsto (y_lim s)).comp (hy_unif_φ.tendsto_at (hsub_ioc hs))).sub
                  (tendsto_const_nhds (x := F k (y_lim s)))
            simpa only [norm_zero, mul_zero] using hpt.norm.const_mul R_U)
      have hdiff_tend : Tendsto (fun r ↦
          ∫ s in (0 : ℝ)..t, u (φ r) s k • (F k (y (φ r) s) - F k (y_lim s))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun r ↦ intervalIntegral.norm_integral_le_of_norm_le ht.1
          (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_bdd (φ r))] with s hsu hs
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                ((norm_le_pi_norm (u (φ r) s) k).trans (hsu (hsub_ioc hs))) (norm_nonneg _))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((continuousOn_const.mul (((hF k).comp_continuousOn (hadm (φ r)).2.2.1).sub
              ((hF k).comp_continuousOn hy_lim_cont)).norm).integrableOn_Icc.mono_set hsub)))
          hnorm_tend
      have hcomb := hdiff_tend.add hweak_k
      simpa only [Function.comp_apply, zero_add] using hcomb.congr' (Eventually.of_forall fun r ↦ by
        dsimp only [Function.comp_apply]
        rw [show (fun s ↦ u (φ r) s k • (F k (y (φ r) s) - F k (y_lim s))) =
          fun s ↦ u (φ r) s k • F k (y (φ r) s) - u (φ r) s k • F k (y_lim s) by
            ext s; exact smul_sub _ _ _,
          intervalIntegral.integral_sub
            (h_ctrl_int k (y (φ r)) (u (φ r)) (hadm (φ r)).2.2.1 (hy_R' (φ r))
              (hadm (φ r)).1 (hu_bdd (φ r)))
            (h_ctrl_int k y_lim (u (φ r)) hy_lim_cont hy_lim_bdd (hadm (φ r)).1 (hu_bdd (φ r))),
          sub_add_cancel])
    have hint_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t,
        (F₀ (y (φ r) s) + ∑ k : Fin m, u (φ r) s k • F k (y (φ r) s))) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)))) := by
      simp_rw [hsplit (y (φ _)) (u (φ _)) (hadm (φ _)).2.2.1 (hy_R' (φ _))
          (hadm (φ _)).1 (hu_bdd (φ _)),
        hsplit y_lim u_lim hy_lim_cont hy_lim_bdd hu_lim_meas hu_lim_bdd]
      exact hdrift_tend.add (tendsto_finsetSum _ fun k _ ↦ hctrl_tend k)
    exact tendsto_nhds_unique (hy_unif_φ.tendsto_at ht)
      ((hint_tend.const_add x₀).congr fun r ↦ ((hadm (φ r)).2.2.2 t ht).symm)
  exact ⟨φ, y_lim, u_lim, hψ_mono.comp hη_mono, ⟨hu_lim_meas, hu_lim_mem, hy_lim_cont, hy_lim_eq⟩,
    hy_unif_φ, hweak⟩

private lemma add_fderiv_le_of_convexOn {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {S : Set U} {f : U → ℝ} (hf : ConvexOn ℝ S f) {u₀ v : U} (hu₀ : u₀ ∈ S) (hv : v ∈ S)
    (hdiff : DifferentiableAt ℝ f u₀) : f u₀ + fderiv ℝ f u₀ (v - u₀) ≤ f v := by
  have hslope : Tendsto (fun θ : ℝ ↦ θ⁻¹ * (f (u₀ + θ • (v - u₀)) - f u₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f u₀ (v - u₀))) := by
    have hline : HasDerivAt (fun θ : ℝ ↦ u₀ + θ • (v - u₀)) (v - u₀) 0 := by
      simpa only [zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u₀)).const_add u₀
    have hfd : HasFDerivAt f (fderiv ℝ f u₀) (u₀ + (0 : ℝ) • (v - u₀)) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact (hfd.comp_hasDerivAt 0 hline).tendsto_slope_zero_right.congr'
      (Eventually.of_forall fun θ ↦ by simp [smul_eq_mul])
  refine le_of_tendsto (tendsto_const_nhds.add hslope) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
  have hconv := hf.2 hu₀ hv (sub_nonneg.mpr hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
  rw [show (1 - θ) • u₀ + θ • v = u₀ + θ • (v - u₀) by module, smul_eq_mul, smul_eq_mul] at hconv
  have hdiv := mul_le_mul_of_nonneg_left
    (show f (u₀ + θ • (v - u₀)) - f u₀ ≤ θ * (f v - f u₀) by linarith) (inv_nonneg.mpr hθ.1.le)
  rw [← mul_assoc, inv_mul_cancel₀ hθ.1.ne', one_mul] at hdiv; linarith

private lemma fderiv_lagrangian_integrableOn {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} {T R M_d : ℝ} {U : Set (Fin m → ℝ)} {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_fderiv : ContinuousOn (fun q : ℝ × E × (Fin m → ℝ) ↦ fderiv ℝ (L q.1 q.2.1) q.2.2)
      (Icc 0 T ×ˢ Set.univ ×ˢ U))
    (hM_d : ∀ q ∈ Icc 0 T ×ˢ Metric.closedBall (0 : E) R ×ˢ U,
      ‖fderiv ℝ (L q.1 q.2.1) q.2.2‖ ≤ M_d)
    {y_lim : ℝ → E} {u_lim : ℝ → (Fin m → ℝ)} (hy_cont : ContinuousOn y_lim (Icc 0 T))
    (hy_R : ∀ t ∈ Icc 0 T, ‖y_lim t‖ ≤ R)
    (hu_meas : AEStronglyMeasurable u_lim (volume.restrict (Icc 0 T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), u_lim t ∈ U) (k : Fin m) :
    IntegrableOn (fun t ↦ fderiv ℝ (L t (y_lim t)) (u_lim t) (Pi.single k 1)) (Icc 0 T) := by
  have hfd_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (L t (y_lim t)) (u_lim t))
      (volume.restrict (Icc 0 T)) :=
    continuousOn_comp_aestronglyMeasurable hL_fderiv
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).prodMk
        ((hy_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_meas))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht htu
          exact ⟨ht, mem_univ _, htu⟩)
  refine (integrableOn_const (C := max M_d 0) (hs := measure_Icc_lt_top.ne)).mono'
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.comp_aestronglyMeasurable
      hfd_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht htu
  have hsingle : ‖(Pi.single k (1 : ℝ) : Fin m → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by by_cases hj : j = k <;> simp [hj]
  have hnd : ‖fderiv ℝ (L t (y_lim t)) (u_lim t)‖ ≤ max M_d 0 :=
    (hM_d (t, y_lim t, u_lim t) ⟨ht, mem_cb0.mpr (hy_R t ht), htu⟩).trans (le_max_left M_d 0)
  exact (((fderiv ℝ (L t (y_lim t)) (u_lim t)).le_opNorm (Pi.single k 1)).trans
    (mul_le_mul_of_nonneg_right hnd (norm_nonneg _))).trans
    (mul_le_of_le_one_right (le_max_right M_d 0) hsingle)

private theorem exists_optimalControl_controlAffine_min_of_bdd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ} (hT : 0 < T)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k))
    (x₀ : E)
    (hy_bdd : ∃ R, ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u → ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R)
    (h_ne : ∃ y u, IsControlAffineAdmissible x₀ T U F₀ F y u)
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cont : ContinuousOn (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ Set.univ ×ˢ U))
    (hL_diff : ∀ t ∈ Icc 0 T, ∀ x : E, ∀ u ∈ U, DifferentiableAt ℝ (L t x) u)
    (hL_fderiv : ContinuousOn (fun q : ℝ × E × (Fin m → ℝ) ↦ fderiv ℝ (L q.1 q.2.1) q.2.2)
      (Icc 0 T ×ˢ Set.univ ×ˢ U))
    (hL_conv : ∀ t ∈ Icc 0 T, ∀ x : E, ConvexOn ℝ U (L t x)) {φ : E → ℝ} (hφ : Continuous φ) :
    ∃ y_star u_star, IsControlAffineAdmissible x₀ T U F₀ F y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u →
        Dynamics.bolzaCost L φ 0 T y_star u_star ≤ Dynamics.bolzaCost L φ 0 T y u := by
  classical
  obtain ⟨R₀, hR₀⟩ := hy_bdd; let R := max R₀ 0
  have hy_R : ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u → ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R :=
    fun y u ha t ht ↦ (hR₀ y u ha t ht).trans (le_max_left R₀ 0)
  let K_prod : Set (ℝ × E × (Fin m → ℝ)) := Icc 0 T ×ˢ Metric.closedBall 0 R ×ˢ U
  have hK_comp : IsCompact K_prod :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : E) R).prod hU_comp)
  have hK_sub : K_prod ⊆ Icc 0 T ×ˢ Set.univ ×ˢ U :=
    prod_mono Subset.rfl (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨M_L, hM_L⟩ := hK_comp.exists_bound_of_continuousOn (hL_cont.mono hK_sub)
  let B_L := max M_L 0
  have hL_bd : ∀ q ∈ K_prod, |L q.1 q.2.1 q.2.2| ≤ B_L := fun q hq ↦
    (hM_L q hq).trans (le_max_left M_L 0)
  obtain ⟨M_φ, hM_φ⟩ :=
    (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hφ.continuousOn
  let S : Set ℝ :=
    {J : ℝ | ∃ y u, IsControlAffineAdmissible x₀ T U F₀ F y u ∧ Dynamics.bolzaCost L φ 0 T y u = J}
  have hS_ne : S.Nonempty := by
    obtain ⟨y, u, ha⟩ := h_ne; exact ⟨Dynamics.bolzaCost L φ 0 T y u, y, u, ha, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-(T * B_L + max M_φ 0), ?_⟩; rintro _ ⟨y, u, hadm, rfl⟩
    have hint_ge : -(T * B_L) ≤ ∫ t in (0 : ℝ)..T, L t (y t) (u t) := by
      have hmono := intervalIntegral.integral_mono_ae_restrict hT.le intervalIntegrable_const
        (intervalIntegrable_lagrangian hT.le hL_cont hL_bd hadm.2.2.1 (hy_R y u hadm)
          hadm.1 hadm.2.1)
        ((hadm.2.1.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨htu, ht⟩ ↦
          (abs_le.mp (hL_bd (t, y t, u t) ⟨ht, mem_cb0.mpr (hy_R y u hadm t ht), htu⟩)).1)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono; linarith
    have hφ_ge : -max M_φ 0 ≤ φ (y T) := (abs_le.mp ((hM_φ _
      (mem_cb0.mpr (hy_R y u hadm T (right_mem_Icc.mpr hT.le)))).trans
      (le_max_left M_φ 0))).1
    simp only [Dynamics.bolzaCost_apply]; linarith
  obtain ⟨seq, -, hseq_tend, hseq_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  have hseq_mem' : ∀ n, ∃ y u, IsControlAffineAdmissible x₀ T U F₀ F y u ∧
      Dynamics.bolzaCost L φ 0 T y u = seq n := hseq_mem
  choose y u hadm hseq_eq using hseq_mem'
  obtain ⟨φ_sub, y_lim, u_lim, hφ_mono, hadm_lim, hy_unif, hweak⟩ :=
    exists_subseq_controlAffine_weak_and_uniform hT hU_comp hU_conv hF₀ hF hadm
      (fun j ↦ hy_R (y j) (u j) (hadm j))
  have hbolza_le : Dynamics.bolzaCost L φ 0 T y_lim u_lim ≤ sInf S := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_φ : ∀ᶠ r in atTop, φ (y_lim T) - φ (y (φ_sub r) T) ≤ ε / 3 := by
      filter_upwards [((hφ.tendsto (y_lim T)).comp (hy_unif.tendsto_at
        (right_mem_Icc.mpr hT.le))).eventually
          (lt_mem_nhds (by linarith : φ (y_lim T) - ε / 3 < φ (y_lim T)))] with r hr
      dsimp only [Function.comp_apply] at hr; linarith
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous (hL_cont.mono hK_sub)) (ε / (3 * T))
      (by positivity)
    have hev_int_state : ∀ᶠ r in atTop, (∫ t in (0 : ℝ)..T, L t (y_lim t) (u (φ_sub r) t)) -
        (∫ t in (0 : ℝ)..T, L t (y (φ_sub r) t) (u (φ_sub r) t)) ≤ ε / 3 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hy_unif δ hδ] with r hr_unif
      have hmid := intervalIntegrable_lagrangian hT.le hL_cont hL_bd hadm_lim.2.2.1
        (hy_R y_lim u_lim hadm_lim) (hadm (φ_sub r)).1 (hadm (φ_sub r)).2.1
      have hcur := intervalIntegrable_lagrangian hT.le hL_cont hL_bd (hadm (φ_sub r)).2.2.1
        (hy_R _ _ (hadm (φ_sub r))) (hadm (φ_sub r)).1 (hadm (φ_sub r)).2.1
      have hmono := intervalIntegral.integral_mono_ae_restrict hT.le (hmid.sub hcur)
        intervalIntegrable_const
        (((hadm (φ_sub r)).2.1.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨htu, ht⟩ ↦ by
          have hdist : dist (t, y_lim t, u (φ_sub r) t) (t, y (φ_sub r) t, u (φ_sub r) t) < δ := by
            rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_left dist_nonneg,
              max_eq_right dist_nonneg]; exact hr_unif t ht
          have hdiff := hδ_uc _ ⟨ht, mem_cb0.mpr (hy_R y_lim u_lim hadm_lim t ht), htu⟩
            _ ⟨ht, mem_cb0.mpr (hy_R _ _ (hadm (φ_sub r)) t ht), htu⟩ hdist
          rw [Real.dist_eq] at hdiff; exact (le_abs_self _).trans hdiff.le)
      rw [intervalIntegral.integral_sub hmid hcur, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul] at hmono; exact hmono.trans_eq (by field_simp)
    let ψ_grad : Fin m → ℝ → ℝ := fun k t ↦ fderiv ℝ (L t (y_lim t)) (u_lim t) (Pi.single k 1)
    obtain ⟨M_d, hM_d⟩ := hK_comp.exists_bound_of_continuousOn (hL_fderiv.mono hK_sub)
    have hψ_int : ∀ k : Fin m, IntegrableOn (ψ_grad k) (Icc 0 T) := fun k ↦
      fderiv_lagrangian_integrableOn hL_fderiv hM_d hadm_lim.2.2.1 (hy_R y_lim u_lim hadm_lim)
        hadm_lim.1 hadm_lim.2.1 k
    have hweak_sum : Tendsto (fun r ↦ ∑ k : Fin m, ((∫ t in (0 : ℝ)..T, u_lim t k * ψ_grad k t) -
        (∫ t in (0 : ℝ)..T, u (φ_sub r) t k * ψ_grad k t))) atTop (𝓝 0) := by
      have h0 : ∀ k : Fin m, Tendsto (fun r ↦ (∫ t in (0 : ℝ)..T, u_lim t k * ψ_grad k t) -
          ∫ t in (0 : ℝ)..T, u (φ_sub r) t k * ψ_grad k t) atTop (𝓝 0) := fun k ↦ by
        simpa only [sub_self] using (tendsto_const_nhds (x :=
          ∫ t in (0 : ℝ)..T, u_lim t k * ψ_grad k t)).sub (hweak k (ψ_grad k) (hψ_int k))
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun k _ ↦ h0 k
    have hev_ctrl : ∀ᶠ r in atTop, (∫ t in (0 : ℝ)..T, L t (y_lim t) (u_lim t)) -
        (∫ t in (0 : ℝ)..T, L t (y_lim t) (u (φ_sub r) t)) ≤ ε / 3 := by
      obtain ⟨C_U, hC_U⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
      have hprod_int : ∀ (w : ℝ → (Fin m → ℝ)), AEStronglyMeasurable w (volume.restrict (Icc 0 T)) →
          (∀ᵐ t ∂volume.restrict (Icc 0 T), w t ∈ U) →
          ∀ k : Fin m, IntervalIntegrable (fun t ↦ w t k * ψ_grad k t) volume 0 T :=
        fun w hw_m hw_U k ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
          (((hψ_int k).norm.const_mul (max C_U 0)).mono'
            (((continuous_apply k).comp_aestronglyMeasurable hw_m).mul
              (hψ_int k).aestronglyMeasurable)
            (hw_U.mono fun t htw ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (w t) k).trans
                ((dist_zero_right (w t) ▸ Metric.mem_closedBall.mp (hC_U htw)).trans
                  (le_max_left _ _))) (abs_nonneg _)))
      filter_upwards [hweak_sum.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))]
        with r hr_weak
      have hlim_ii := intervalIntegrable_lagrangian hT.le hL_cont hL_bd hadm_lim.2.2.1
        (hy_R y_lim u_lim hadm_lim) hadm_lim.1 hadm_lim.2.1
      have hmid_ii := intervalIntegrable_lagrangian hT.le hL_cont hL_bd hadm_lim.2.2.1
        (hy_R y_lim u_lim hadm_lim) (hadm (φ_sub r)).1 (hadm (φ_sub r)).2.1
      have hterm_ii : ∀ k : Fin m, IntervalIntegrable
          (fun t ↦ (u_lim t k - u (φ_sub r) t k) * ψ_grad k t) volume 0 T := fun k ↦ by
        simpa only [sub_mul] using (hprod_int u_lim hadm_lim.1 hadm_lim.2.1 k).sub
          (hprod_int (u (φ_sub r)) (hadm (φ_sub r)).1 (hadm (φ_sub r)).2.1 k)
      have hsum_ii : IntervalIntegrable
          (fun t ↦ ∑ k : Fin m, (u_lim t k - u (φ_sub r) t k) * ψ_grad k t) volume 0 T := by
        rw [show (fun t ↦ ∑ k : Fin m, (u_lim t k - u (φ_sub r) t k) * ψ_grad k t) =
          ∑ k : Fin m, fun t ↦ (u_lim t k - u (φ_sub r) t k) * ψ_grad k t by ext t; simp]
        exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hterm_ii k
      have hsum_eq : ∑ k : Fin m, ((∫ t in (0 : ℝ)..T, u_lim t k * ψ_grad k t) -
            (∫ t in (0 : ℝ)..T, u (φ_sub r) t k * ψ_grad k t)) =
          ∫ t in (0 : ℝ)..T, ∑ k : Fin m, (u_lim t k - u (φ_sub r) t k) * ψ_grad k t := by
        rw [intervalIntegral.integral_finsetSum fun k _ ↦ hterm_ii k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← intervalIntegral.integral_sub (hprod_int u_lim hadm_lim.1 hadm_lim.2.1 k)
          (hprod_int (u (φ_sub r)) (hadm (φ_sub r)).1 (hadm (φ_sub r)).2.1 k)]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have hmono := intervalIntegral.integral_mono_ae_restrict hT.le (hlim_ii.sub hmid_ii) hsum_ii
        (by
          filter_upwards [hadm_lim.2.1, (hadm (φ_sub r)).2.1,
            ae_restrict_mem measurableSet_Icc] with t htl htr ht
          have hsupp := add_fderiv_le_of_convexOn (hL_conv t ht (y_lim t))
            htl htr (hL_diff t ht (y_lim t) (u_lim t) htl)
          have hdecomp : fderiv ℝ (L t (y_lim t)) (u_lim t) (u (φ_sub r) t - u_lim t) =
              ∑ k : Fin m, (u (φ_sub r) t k - u_lim t k) * ψ_grad k t := by
            have hvec : u (φ_sub r) t - u_lim t = ∑ k : Fin m,
                (u (φ_sub r) t k - u_lim t k) • (Pi.single k (1 : ℝ) : Fin m → ℝ) := by
              ext i; simp [Pi.single_apply]
            rw [hvec, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
          have hneg_sum : -fderiv ℝ (L t (y_lim t)) (u_lim t) (u (φ_sub r) t - u_lim t) =
              ∑ k : Fin m, (u_lim t k - u (φ_sub r) t k) * ψ_grad k t := by
            rw [hdecomp, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith)
      rw [intervalIntegral.integral_sub hlim_ii hmid_ii, ← hsum_eq] at hmono; linarith
    have hev_all : ∀ᶠ r in atTop, Dynamics.bolzaCost L φ 0 T y_lim u_lim ≤
        Dynamics.bolzaCost L φ 0 T (y (φ_sub r)) (u (φ_sub r)) + ε := by
      filter_upwards [hev_φ, hev_int_state, hev_ctrl] with r _ _ _
      simp only [Dynamics.bolzaCost_apply]; linarith
    have htend_sub : Tendsto (fun r ↦ Dynamics.bolzaCost L φ 0 T (y (φ_sub r)) (u (φ_sub r)) + ε)
        atTop (𝓝 (sInf S + ε)) := by
      rw [show (fun r ↦ Dynamics.bolzaCost L φ 0 T (y (φ_sub r)) (u (φ_sub r)) + ε) =
        fun r ↦ seq (φ_sub r) + ε from funext fun r ↦ congrArg (· + ε) (hseq_eq (φ_sub r))]
      exact (hseq_tend.comp hφ_mono.tendsto_atTop).add tendsto_const_nhds
    exact ge_of_tendsto htend_sub hev_all
  exact ⟨y_lim, u_lim, hadm_lim, fun y' u' ha' ↦
    hbolza_le.trans (csInf_le hS_bdd ⟨y', u', ha', rfl⟩)⟩

/-- Control-affine existence theorem (minimization) under locally Lipschitz dynamics of global
linear growth over `[0, T]` (`0 ≤ T`) and a compact convex nonempty control set `U`. -/
theorem exists_optimalControl_controlAffine_min_of_linearGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : LocallyLipschitz F₀) (hF : ∀ k, LocallyLipschitz (F k))
    {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) (x₀ : E)
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cd : ContDiff ℝ 1 (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2))
    (hL_conv : ∀ t ∈ Icc 0 T, ∀ x : E, ConvexOn ℝ U (L t x))
    {φ : E → ℝ} (hφ : Continuous φ) :
    ∃ y_star u_star, IsControlAffineAdmissible x₀ T U F₀ F y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u →
        Dynamics.bolzaCost L φ 0 T y_star u_star ≤ Dynamics.bolzaCost L φ 0 T y u := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · obtain ⟨u₀, hu₀⟩ := hU_ne
    refine ⟨fun _ ↦ x₀, fun _ ↦ u₀, ⟨aestronglyMeasurable_const,
      Eventually.of_forall fun _ ↦ hu₀, continuousOn_const, fun t ht ↦ ?_⟩, fun y u hadm ↦ ?_⟩
    · rw [le_antisymm ht.2 ht.1, intervalIntegral.integral_same, add_zero]
    · have hy0 : y 0 = x₀ := by
        simpa only [intervalIntegral.integral_same, add_zero] using hadm.2.2.2 0 ⟨le_rfl, le_rfl⟩
      simp only [Dynamics.bolzaCost_apply, intervalIntegral.integral_same, zero_add, hy0, le_rfl]
  · obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨y₀, hy₀⟩ := exists_isControlAffineAdmissible_const hT_pos.le hU_comp hu₀ hF₀ hF hM
      hF₀_lin hF_lin x₀
    let L' : ℝ × E × (Fin m → ℝ) → ℝ := fun q ↦ L q.1 q.2.1 q.2.2
    let incl : (Fin m → ℝ) →L[ℝ] (ℝ × E × (Fin m → ℝ)) :=
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 (.id ℝ (Fin m → ℝ)))
    have hline : ∀ (t : ℝ) (x : E) (v : Fin m → ℝ),
        HasFDerivAt (fun w : Fin m → ℝ ↦ (t, x, w)) incl v := fun t x v ↦
      (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    have h_fd : ∀ (t : ℝ) (x : E) (u : Fin m → ℝ),
        HasFDerivAt (L' ∘ fun w : Fin m → ℝ ↦ (t, x, w)) ((fderiv ℝ L' (t, x, u)).comp incl) u :=
      fun t x u ↦ ((hL_cd.differentiable one_ne_zero (t, x, u)).hasFDerivAt).comp u (hline t x u)
    have hL_fderiv : ContinuousOn (fun q : ℝ × E × (Fin m → ℝ) ↦ fderiv ℝ (L q.1 q.2.1) q.2.2)
        (Icc 0 T ×ˢ Set.univ ×ˢ U) := by
      rw [show (fun q : ℝ × E × (Fin m → ℝ) ↦ fderiv ℝ (L q.1 q.2.1) q.2.2) = fun q ↦
        (fderiv ℝ L' q).comp incl from funext fun q ↦ (h_fd q.1 q.2.1 q.2.2).fderiv]
      exact ((hL_cd.continuous_fderiv one_ne_zero).clm_comp continuous_const).continuousOn
    exact exists_optimalControl_controlAffine_min_of_bdd hT_pos hU_comp hU_conv hF₀.continuous
      (fun k ↦ (hF k).continuous) x₀
      (norm_le_of_linearGrowth_controlAffine hU_comp hF₀.continuous (fun k ↦ (hF k).continuous)
        hM hF₀_lin hF_lin x₀)
      ⟨y₀, fun _ ↦ u₀, hy₀⟩ hL_cd.continuous.continuousOn
      (fun t _ x u _ ↦ (h_fd t x u).differentiableAt) hL_fderiv hL_conv hφ

/-- Control-affine existence theorem (maximization) under locally Lipschitz dynamics of global
linear growth over `[0, T]` (`0 ≤ T`) and a compact convex nonempty control set `U`. -/
theorem exists_optimalControl_controlAffine_max_of_linearGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : LocallyLipschitz F₀) (hF : ∀ k, LocallyLipschitz (F k))
    {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) (x₀ : E)
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cd : ContDiff ℝ 1 (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2))
    (hL_conc : ∀ t ∈ Icc 0 T, ∀ x : E, ConcaveOn ℝ U (L t x))
    {φ : E → ℝ} (hφ : Continuous φ) :
    ∃ y_star u_star, IsControlAffineAdmissible x₀ T U F₀ F y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u →
        Dynamics.bolzaCost L φ 0 T y u ≤ Dynamics.bolzaCost L φ 0 T y_star u_star := by
  obtain ⟨y_star, u_star, hadm_star, hmin⟩ :=
    exists_optimalControl_controlAffine_min_of_linearGrowth hT hU_comp hU_conv hU_ne hF₀ hF hM
      hF₀_lin hF_lin x₀ (L := fun t x u ↦ -L t x u) hL_cd.neg
      (fun t ht x ↦ (hL_conc t ht x).neg) (φ := fun x ↦ -φ x) hφ.neg
  refine ⟨y_star, u_star, hadm_star, fun y u hadm ↦ ?_⟩
  have hle := hmin y u hadm
  simp only [Dynamics.bolzaCost_apply, intervalIntegral.integral_neg] at hle ⊢; linarith

/-- Repaired Proposition 2.2 (minimization): for `C¹` control-affine dynamics `(F₀, F)` of global
linear growth over `[0, T]` (`0 ≤ T`), compact convex nonempty `U`, `C¹` running cost `L` convex
in `u` on `U`, and continuous terminal cost `φ`, `Dynamics.bolzaCost L φ 0 T` attains its minimum
at an admissible pair `(y*, u*)`. -/
theorem exists_optimalControl_controlAffine_min {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : ContDiff ℝ 1 F₀) (hF : ∀ k, ContDiff ℝ 1 (F k))
    {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) (x₀ : E)
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cd : ContDiff ℝ 1 (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2))
    (hL_conv : ∀ t ∈ Icc 0 T, ∀ x : E, ConvexOn ℝ U (L t x))
    {φ : E → ℝ} (hφ : Continuous φ) :
    ∃ y_star u_star, IsControlAffineAdmissible x₀ T U F₀ F y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u →
        Dynamics.bolzaCost L φ 0 T y_star u_star ≤ Dynamics.bolzaCost L φ 0 T y u :=
  exists_optimalControl_controlAffine_min_of_linearGrowth hT hU_comp hU_conv hU_ne
    hF₀.locallyLipschitz (fun k ↦ (hF k).locallyLipschitz) hM hF₀_lin hF_lin x₀ hL_cd hL_conv hφ

/-- Repaired Proposition 2.2 (maximization): for `C¹` control-affine dynamics `(F₀, F)` of global
linear growth over `[0, T]` (`0 ≤ T`), compact convex nonempty `U`, `C¹` running cost `L` concave
in `u` on `U`, and continuous terminal cost `φ`, `Dynamics.bolzaCost L φ 0 T` attains its maximum
at an admissible pair `(y*, u*)`. -/
theorem exists_optimalControl_controlAffine_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : ContDiff ℝ 1 F₀) (hF : ∀ k, ContDiff ℝ 1 (F k))
    {M : ℝ} (hM : 0 ≤ M) (hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖))
    (hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖)) (x₀ : E)
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cd : ContDiff ℝ 1 (fun q : ℝ × E × (Fin m → ℝ) ↦ L q.1 q.2.1 q.2.2))
    (hL_conc : ∀ t ∈ Icc 0 T, ∀ x : E, ConcaveOn ℝ U (L t x))
    {φ : E → ℝ} (hφ : Continuous φ) :
    ∃ y_star u_star, IsControlAffineAdmissible x₀ T U F₀ F y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible x₀ T U F₀ F y u →
        Dynamics.bolzaCost L φ 0 T y u ≤ Dynamics.bolzaCost L φ 0 T y_star u_star :=
  exists_optimalControl_controlAffine_max_of_linearGrowth hT hU_comp hU_conv hU_ne
    hF₀.locallyLipschitz (fun k ↦ (hF k).locallyLipschitz) hM hF₀_lin hF_lin x₀ hL_cd hL_conc hφ

/-- Non-vacuity witness for `exists_optimalControl_controlAffine_min` on state-dependent dynamics
`F₀(x) = -x`, `F(0, x) = 1`, quadratic running cost `x² + u₀² / 2`, and terminal cost `-x` over
`[0, 1]`. -/
theorem witness_exists_optimalControl_controlAffine_min :
    let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
    let L : ℝ → ℝ → (Fin 1 → ℝ) → ℝ := fun _ x u ↦ x ^ 2 + (u 0) ^ 2 / 2
    ∃ y_star u_star,
      IsControlAffineAdmissible (0 : ℝ) 1 U (fun x ↦ -x) (fun _ _ ↦ 1) y_star u_star ∧
      ∀ y u, IsControlAffineAdmissible (0 : ℝ) 1 U (fun x ↦ -x) (fun _ _ ↦ 1) y u →
        Dynamics.bolzaCost L (fun x ↦ -x) 0 1 y_star u_star ≤
          Dynamics.bolzaCost L (fun x ↦ -x) 0 1 y u := by
  intro U L
  have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hU_ne : U.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let pr_x : ℝ × ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 1 → ℝ)))
  let pr_u : ℝ × ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 1 → ℝ))))
  have hL_conv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, ConvexOn ℝ U (L t x) := fun t _ x ↦ by
    have hsq : ConvexOn ℝ U (fun u : Fin 1 → ℝ ↦ u 0 ^ 2 / 2) := by
      rw [show (fun u : Fin 1 → ℝ ↦ u 0 ^ 2 / 2) = fun u ↦ (1 / 2 : ℝ) • ((u 0) ^ 2) by
        ext u; simp [smul_eq_mul, div_eq_inv_mul]]
      exact (((by decide : Even 2).convexOn_pow.comp_linearMap
        (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ)).subset
        (fun _ _ ↦ mem_univ _) hU_conv).smul (by norm_num)
    exact (convexOn_const _ hU_conv).add hsq
  exact exists_optimalControl_controlAffine_min zero_le_one hU_comp hU_conv hU_ne
    (F₀ := fun x ↦ -x) (F := fun _ _ ↦ 1) contDiff_id.neg (fun _ ↦ contDiff_const) zero_le_one
    (fun x ↦ by rw [norm_neg]; linarith)
    (fun _ x ↦ by rw [norm_one]; linarith [norm_nonneg x]) 0
    ((pr_x.contDiff.pow 2).add ((pr_u.contDiff.pow 2).div_const 2)) hL_conv continuous_id.neg

end ControlAffineExistence

end Papers.arxiv_2505_18209
