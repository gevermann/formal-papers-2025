module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.MinControlMeasurability

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Diameter of Small `C^0` Carnot–Carathéodory Balls (`Theorem \ref{eps diam}`)

This module formalizes `Theorem \ref{eps diam}` (`QUINQUIES.tex:114-119, 210-244`) under standard
Lean axioms:

1. Topological exit-time helper `exists_first_exit_Icc` and local Euclidean-vs-CC ball containment
   `exists_open_c0Ball_subset`.
2. Construction of the quasi-calibration exact 1-form `ω = df` around `p`, Peano integral curves
   of the normalized minimal-norm control `u₀ = ‖hbar‖⁻¹ • hbar`, and the AC FTC lower bound
   `2 r (1 - ε) ≤ diam(B(q, r)) ≤ 2 r` (`c0_small_ball_ediam`, `c0_small_ball_diam`).

## Main declarations

- `Papers.arxiv_2505_02790.exists_first_exit_Icc`
- `Papers.arxiv_2505_02790.exists_open_c0Ball_subset`
- `Papers.arxiv_2505_02790.c0_small_ball_ediam`
- `Papers.arxiv_2505_02790.c0_small_ball_diam`

## Source correspondence

- `QUINQUIES.tex:114-119`, `QUINQUIES.tex:210-244`
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

section ExitAndChartHelpers

private theorem continuousOn_fin_sum {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] {m : ℕ} {f : Fin m → α → β}
    {s : Set α} (hf : ∀ j, ContinuousOn (f j) s) :
    ContinuousOn (fun x ↦ ∑ j : Fin m, f j x) s := by
  classical
  have hsum : ∀ F : Finset (Fin m), ContinuousOn (fun x ↦ ∑ j ∈ F, f j x) s := fun F ↦
    Finset.induction_on F (by simp [continuousOn_const]) fun a F ha ih ↦ by
      simp only [Finset.sum_insert ha]
      exact show ContinuousOn (fun x ↦ f a x + ∑ j ∈ F, f j x) s from (hf a).add ih
  exact hsum Finset.univ

private theorem abs_sum_mul_le_mul_prod {m : ℕ} (u w : Fin m → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ j : Fin m, u j ^ 2 ≤ A ^ 2) (hw : ∑ j : Fin m, w j ^ 2 ≤ B ^ 2) :
    |∑ j : Fin m, u j * w j| ≤ A * B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) u w
  have hsq : |∑ j : Fin m, u j * w j| ^ 2 ≤ (A * B) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hcs.trans (mul_le_mul hu hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg A))
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hA hB) hsq

/-- First exit time from an open set `B` along a continuous curve `γ : [a, b] → M` starting in `B`
and ending outside `B`, staying inside a closed superset `K ⊇ B` on `[a, t₁]`. -/
theorem exists_first_exit_Icc {M : Type*} [TopologicalSpace M] {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) {B K : Set M}
    (hB_open : IsOpen B) (hK_closed : IsClosed K) (hBK : B ⊆ K)
    (ha : γ a ∈ B) (hb : γ b ∉ B) :
    ∃ t₁ ∈ Ioc a b, MapsTo γ (Icc a t₁) K ∧ γ t₁ ∉ B := by
  let S : Set ℝ := {t ∈ Icc a b | γ t ∉ B}
  have hS_ne : S.Nonempty := ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hS_closed : IsClosed S := by
    have heq : S = Icc a b ∩ (Icc a b ∩ γ ⁻¹' Bᶜ) := by
      ext t; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]; tauto
    rw [heq]
    exact isClosed_Icc.inter
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc hB_open.isClosed_compl)
  have hS_bdd : BddBelow S := ⟨a, fun t ht ↦ ht.1.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_ab : t₁ ∈ Icc a b := ht₁_mem.1
  have ht₁_out : γ t₁ ∉ B := ht₁_mem.2
  have ht₁_gt : a < t₁ := lt_of_le_of_ne ht₁_ab.1 (fun heq ↦ ht₁_out (heq ▸ ha))
  have hIco_maps : MapsTo γ (Ico a t₁) K := fun t ht ↦ by
    have hnot : t ∉ S := fun hS ↦ not_le_of_gt ht.2 (csInf_le hS_bdd hS)
    exact hBK (by by_contra hnb; exact hnot ⟨⟨ht.1, ht.2.le.trans ht₁_ab.2⟩, hnb⟩)
  have ht₁_K : γ t₁ ∈ K := by
    have htend : Tendsto γ (𝓝[<] t₁) (𝓝 (γ t₁)) :=
      (hcont t₁ ht₁_ab).tendsto.mono_left
        (nhdsWithin_mono t₁ (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht₁_ab.2))
          |>.trans' (nhdsWithin_le_of_mem (Ico_mem_nhdsLT ht₁_gt)))
    exact hK_closed.mem_of_tendsto htend (Eventually.mono (Ico_mem_nhdsLT ht₁_gt) hIco_maps)
  refine ⟨t₁, ⟨ht₁_gt, ht₁_ab.2⟩, fun t ht ↦ ?_, ht₁_out⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact ht₁_K
  · exact hIco_maps ⟨ht.1, hlt⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Inverse-chart differential cancellation on a boundaryless manifold. -/
theorem mfderiv_extChartAt_symm_comp_mfderiv_extChartAt [I.Boundaryless]
    [IsManifold I ∞ M] (p : M) {y : M} (hy : y ∈ (extChartAt I p).source) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p y)).comp
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y) = ContinuousLinearMap.id ℝ (TangentSpace I y) := by
  let z : E := extChartAt I p y
  have hz : z ∈ (extChartAt I p).target := (extChartAt I p).map_source hy
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have h2 : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I p).symm (extChartAt I p).target :=
    contMDiffOn_extChartAt_symm p
  have hm1 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) y :=
    (h1.mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isOpen_extChartAt_source p).mem_nhds hy)
  have hm2 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm z :=
    (h2.mdifferentiableOn (by norm_num)).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hz)
  have hcomp : HasMFDerivAt I I ((extChartAt I p).symm ∘ extChartAt I p) y
      ((mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm z).comp (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y)) :=
    hm2.hasMFDerivAt.comp y hm1.hasMFDerivAt
  have heq : (extChartAt I p).symm ∘ extChartAt I p =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hy] with w hw
    exact (extChartAt I p).left_inv hw
  have hid : HasMFDerivAt I I ((extChartAt I p).symm ∘ extChartAt I p) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y)) :=
    (hasMFDerivAt_id (I := I) y).congr_of_eventuallyEq heq
  exact hcomp.mfderiv.symm.trans hid.mfderiv

/-- Continuity of `q ↦ mvfderiv I (extChartAt I p) q (V q)` on `(extChartAt I p).source` for a
continuous vector field `V`. -/
theorem continuousOn_mvfderiv_extChartAt [IsManifold I ∞ M]
    (p : M) {V : (q : M) → TangentSpace I q}
    (hV : Continuous (fun q : M ↦ (TotalSpace.mk' E q (V q) : TangentBundle I M))) :
    ContinuousOn (fun q ↦ mvfderiv I (extChartAt I p) q (V q)) (extChartAt I p).source := by
  have hopen : IsOpen (extChartAt I p).source := isOpen_extChartAt_source p
  have hcd : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have htm : ContinuousOn
      (tangentMapWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source)
      (Bundle.TotalSpace.proj ⁻¹' (extChartAt I p).source) :=
    (hcd.contMDiffOn_tangentMapWithin (m := 0) (by norm_num) hopen.uniqueMDiffOn).continuousOn
  have hcomp : ContinuousOn
      (fun q ↦ tangentMapWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source
        (TotalSpace.mk' E q (V q))) (extChartAt I p).source :=
    htm.comp hV.continuousOn fun q hq ↦ by simpa [mem_preimage] using hq
  have hsnd : Continuous (fun z : TangentBundle 𝓘(ℝ, E) E ↦ z.2) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  refine (hsnd.comp_continuousOn hcomp).congr fun q hq ↦ ?_
  change mvfderiv I (extChartAt I p) q (V q) =
    mfderivWithin I 𝓘(ℝ, E) (extChartAt I p) (extChartAt I p).source q (V q)
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffOn _ hq)
    ((hcd.mdifferentiableOn (by norm_num)).mdifferentiableAt (hopen.mem_nhds hq))]
  rfl

/-- Local CC-vs-Euclidean containment for `C^0` Carnot–Carathéodory balls: around `p ∈ U`
(`U` open), there exist an open neighborhood `V ⊆ U` of `p` and `rBar > 0` such that
`c0Ball I X q (2 * rBar) ⊆ U` for every `q ∈ V`. -/
theorem exists_open_c0Ball_subset [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ rBar > 0,
      ∀ q ∈ V, c0Ball I X q (2 * rBar) ⊆ U := by
  let φ := extChartAt I p
  obtain ⟨ρ, hρ_targ, hρ_U⟩ := exists_contDiffBump_extChartAt_subset (I := I) hU hp
  let z₀ : E := φ p
  let R₀ : ℝ := ρ.rOut
  have hR₀ : 0 < R₀ := ρ.rOut_pos
  let K : Set M := φ.symm '' closedBall z₀ R₀
  have hK_cpt : IsCompact K := isCompact_extChartAt_symm_image_closedBall hρ_targ
  have hK_closed : IsClosed K := hK_cpt.isClosed
  have hK_src : K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hρ_targ hz)
  have hbd_j : ∀ j : Fin m, ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ q ∈ K, ‖mvfderiv I φ q (X j q)‖ ≤ C_j := fun j ↦ by
    obtain ⟨M_j, hMj⟩ := hK_cpt.exists_bound_of_continuousOn
      ((continuousOn_mvfderiv_extChartAt p (hX.continuous j)).mono hK_src)
    exact ⟨max M_j 0, le_max_right _ _, fun q hq ↦ (hMj q hq).trans (le_max_left _ _)⟩
  choose C_j hC_j0 hC_j using hbd_j
  let C_X : ℝ := ∑ j : Fin m, C_j j + 1
  have hCX_pos : 0 < C_X := by
    have hsum : 0 ≤ ∑ j : Fin m, C_j j := Finset.sum_nonneg fun j _ ↦ hC_j0 j
    linarith
  let C_eucl : ℝ := Real.sqrt (m : ℝ) * C_X + 1
  have hCeucl_pos : 0 < C_eucl := by positivity
  let B_mid : Set M := φ.source ∩ φ ⁻¹' ball z₀ (R₀ / 2)
  let V : Set M := φ.source ∩ φ ⁻¹' ball z₀ (R₀ / 4)
  have hBmid_open : IsOpen B_mid :=
    (continuousOn_extChartAt (I := I) (x := p)).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt (I := I) (x := p)).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  have hBmid_K : B_mid ⊆ K := fun y hy ↦
    ⟨φ y, ball_subset_closedBall (ball_subset_ball (by linarith) hy.2), φ.left_inv hy.1⟩
  have hV_Bmid : V ⊆ B_mid := fun y hy ↦ ⟨hy.1, ball_subset_ball (by linarith) hy.2⟩
  have hp_V : p ∈ V := ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩
  let rBar : ℝ := R₀ / (8 * C_eucl)
  have hrBar_pos : 0 < rBar := by positivity
  refine ⟨V, hV_open, hp_V, hV_Bmid.trans (hBmid_K.trans hρ_U), rBar, hrBar_pos, fun q hq x hx ↦ ?_⟩
  by_cases hx_mid : x ∈ B_mid
  · exact hρ_U (hBmid_K hx_mid)
  · exfalso
    rw [mem_c0Ball] at hx
    have hdist_ge : ENNReal.ofReal (R₀ / (4 * C_eucl)) ≤ c0EDist I X q x := by
      refine le_c0EDist_of_forall_le fun a b γ hjoin ↦ ?_
      obtain ⟨hγ, ha, hb⟩ := isC0AdmissibleCurveJoining_iff.mp hjoin
      obtain ⟨t₁, ht₁_mem, hmaps_K, ht₁_out⟩ := exists_first_exit_Icc hγ.absCont.le
        hγ.absCont.continuousOn hBmid_open hK_closed hBmid_K (ha ▸ hV_Bmid hq) (hb ▸ hx_mid)
      have ht₁_sub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁_mem.2
      have hmaps_chart : MapsTo γ (Icc a t₁) (chartAt H p).source := fun t ht ↦ by
        have hsrc := hK_src (hmaps_K ht); simpa only [φ, extChartAt_source] using hsrc
      have hac : AbsolutelyContinuousOnInterval (φ ∘ γ) a t₁ :=
        hγ.absCont.chart_absCont (chartAt H p) (chart_mem_atlas H p) a t₁
          ht₁_mem.1.le ht₁_sub hmaps_chart
      have hφ_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
        rw [extChartAt_source]; exact contMDiffOn_extChartAt
      have hint_deriv := hac.integrableOn_deriv_Ioc
      have hftc := hac.integral_deriv_eq_sub_of_finiteDimensional
      have hq_dist : dist (φ q) z₀ < R₀ / 4 := hq.2
      have ht₁_src : γ t₁ ∈ φ.source := hK_src (hmaps_K ⟨ht₁_mem.1.le, le_rfl⟩)
      have ht₁_not_ball : R₀ / 2 ≤ dist (φ (γ t₁)) z₀ := by
        by_contra hlt
        exact ht₁_out ⟨ht₁_src, by simpa only [mem_preimage, mem_ball] using not_le.mp hlt⟩
      have hdiff_norm : R₀ / 4 ≤ ‖φ (γ t₁) - φ q‖ := by
        have htri := dist_triangle (φ (γ t₁)) (φ q) z₀
        rw [← dist_eq_norm]
        linarith
      have hnorm_int : R₀ / 4 ≤ ∫ t in a..t₁, ‖deriv (φ ∘ γ) t‖ := by
        have h1 : ‖φ (γ t₁) - φ q‖ = ‖∫ t in a..t₁, deriv (φ ∘ γ) t‖ := by
          rw [hftc, Function.comp_apply, Function.comp_apply, ha]
        have h2 : ‖∫ t in a..t₁, deriv (φ ∘ γ) t‖ ≤ ∫ t in a..t₁, ‖deriv (φ ∘ γ) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₁_mem.1.le
        linarith
      have hc0_mono := hγ.mono ht₁_mem.1.le ht₁_sub
      have hvel_ae := c0MinControl_ae_controlEval hc0_mono
      obtain ⟨_, _, hmd_ae⟩ := hc0_mono.exists_control
      have hmeas : AEStronglyMeasurable (c0MinControl I X γ) (volume.restrict (Icc a t₁)) :=
        hX.c0MinControl_ae_stronglyMeasurable hc0_mono
      have hderiv_bound : ∀ᵐ t ∂volume.restrict (Icc a t₁),
          ‖deriv (φ ∘ γ) t‖ ≤ C_eucl * ‖c0MinControl I X γ t‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hmd_ae, hvel_ae] with t ht hmd heval
        have hsrc_t : γ t ∈ φ.source := hK_src (hmaps_K ht)
        have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ (γ t) :=
          (hφ_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
            ((isOpen_extChartAt_source p).mem_nhds hsrc_t)
        have hd := hasDerivAt_comp_curve hφ_md (hasMFDerivAt_curveVelocity hmd.1)
        have hder_eq : deriv (φ ∘ γ) t =
            mvfderiv I φ (γ t) (controlEval I X (γ t) (c0MinControl I X γ t)) := by
          rw [hd.deriv, ← heval]
        rw [hder_eq, controlEval_apply, map_sum]
        simp_rw [map_smul]
        calc ‖∑ j : Fin m, (c0MinControl I X γ t j) • mvfderiv I φ (γ t) (X j (γ t))‖
            ≤ ∑ j : Fin m, |c0MinControl I X γ t j| * ‖mvfderiv I φ (γ t) (X j (γ t))‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ j : Fin m, |c0MinControl I X γ t j| * C_X :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                ((hC_j j (γ t) (hmaps_K ht)).trans
                  (le_trans (Finset.single_le_sum (f := C_j) (fun k _ ↦ hC_j0 k)
                    (Finset.mem_univ j)) (by linarith)))
                (abs_nonneg _)
          _ = |∑ j : Fin m, |c0MinControl I X γ t j| * C_X| :=
              (abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
                mul_nonneg (abs_nonneg _) hCX_pos.le)).symm
          _ ≤ ‖c0MinControl I X γ t‖ * (Real.sqrt (m : ℝ) * C_X) := by
              refine abs_sum_mul_le_mul_prod _ _ (norm_nonneg _) (by positivity) ?_ ?_
              · rw [EuclideanSpace.norm_sq_eq]
                exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs])
              · simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
          _ ≤ C_eucl * ‖c0MinControl I X γ t‖ := by
              rw [mul_comm ‖c0MinControl I X γ t‖ _]
              exact mul_le_mul_of_nonneg_right (by dsimp only [C_eucl]; linarith) (norm_nonneg _)
      have hlint : ENNReal.ofReal (R₀ / 4) ≤ ENNReal.ofReal C_eucl * c0Length I X γ a t₁ := by
        have hof : ENNReal.ofReal (R₀ / 4) ≤
            ENNReal.ofReal (∫ t in a..t₁, ‖deriv (φ ∘ γ) t‖) := ENNReal.ofReal_le_ofReal hnorm_int
        have hioc : ∫ t in a..t₁, ‖deriv (φ ∘ γ) t‖ =
            ∫ t in Icc a t₁, ‖deriv (φ ∘ γ) t‖ := by
          rw [intervalIntegral.integral_of_le ht₁_mem.1.le, ← setIntegral_congr_set Ioc_ae_eq_Icc]
        have heq_l : ENNReal.ofReal (∫ t in Icc a t₁, ‖deriv (φ ∘ γ) t‖) =
            ∫⁻ t in Icc a t₁, ‖deriv (φ ∘ γ) t‖ₑ :=
          MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
            (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hint_deriv)
        rw [hioc, heq_l] at hof
        refine hof.trans ?_
        calc ∫⁻ t in Icc a t₁, ‖deriv (φ ∘ γ) t‖ₑ
            ≤ ∫⁻ t in Icc a t₁, ENNReal.ofReal C_eucl * ‖c0MinControl I X γ t‖ₑ := by
              refine lintegral_mono_ae ?_
              filter_upwards [hderiv_bound] with t ht
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCeucl_pos.le]
              exact ENNReal.ofReal_le_ofReal ht
          _ = ENNReal.ofReal C_eucl * ∫⁻ t in Icc a t₁, ‖c0MinControl I X γ t‖ₑ :=
              lintegral_const_mul'' _ hmeas.eNorm
          _ = ENNReal.ofReal C_eucl * c0Length I X γ a t₁ := by rw [c0Length_def]
      have hlen_mono : c0Length I X γ a t₁ ≤ c0Length I X γ a b := by
        rw [c0Length_split (t := t₁) ⟨ht₁_mem.1.le, ht₁_mem.2⟩]; exact le_self_add
      have hmul : ENNReal.ofReal (R₀ / 4) ≤ ENNReal.ofReal C_eucl * c0Length I X γ a b :=
        hlint.trans (by gcongr)
      have hdiv_le : ENNReal.ofReal (R₀ / 4) / ENNReal.ofReal C_eucl ≤ c0Length I X γ a b := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hCeucl_pos])) (Or.inl (by simp))]
        simpa only [mul_comm] using hmul
      exact le_trans (by rw [← ENNReal.ofReal_div_of_pos hCeucl_pos, div_div]) hdiv_le
    have hnum : R₀ / (4 * C_eucl) < 2 * rBar :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mp (lt_of_le_of_lt hdist_ge hx)
    dsimp only [rBar] at hnum
    field_simp [hCeucl_pos.ne'] at hnum
    linarith

end ExitAndChartHelpers

/-! ### 2. `Theorem \ref{eps diam}` (`QUINQUIES.tex:114-119, 210-244`) -/

section C0SmallBallDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Helper for `Theorem \ref{eps diam}` in the nontrivial regime `0 < ε < 1`. -/
private theorem c0_small_ball_ediam_lt_one [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) (p : M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ rBar > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < rBar →
        ENNReal.ofReal (2 * r * (1 - ε)) ≤ c0Diam I X (c0Ball I X q r) ∧
        c0Diam I X (c0Ball I X q r) ≤ ENNReal.ofReal (2 * r) := by
  obtain ⟨i₀, hi₀⟩ := hX.exists_ne_zero p
  let v₀ : TangentSpace I p := X i₀ p
  have hv₀_mem : v₀ ∈ c0Dist I X p := apply_mem_c0Dist X p i₀
  let hbar : EuclideanSpace ℝ (Fin m) := minNormControlAt I X p v₀
  have hhbar_spec := minNormControlAt_spec X hv₀_mem
  have hhbar_ne : hbar ≠ 0 := by
    intro h0
    apply hi₀
    change v₀ = 0
    rw [← hhbar_spec.1]
    change controlEval I X p hbar = 0
    rw [h0, map_zero]
  have hhbar_norm_pos : 0 < ‖hbar‖ := norm_pos_iff.mpr hhbar_ne
  let u₀ : EuclideanSpace ℝ (Fin m) := ‖hbar‖⁻¹ • hbar
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hhbar_norm_pos),
      inv_mul_cancel₀ hhbar_norm_pos.ne']
  let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := controlEval I X p
  let lam : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    (innerSL ℝ u₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).toLinearMap
  have hlam_apply : ∀ u : EuclideanSpace ℝ (Fin m), lam u = ⟪u₀, u⟫_ℝ := fun _ ↦ rfl
  have hlam_ker : LinearMap.ker A ≤ LinearMap.ker lam := fun u hu ↦ by
    rw [LinearMap.mem_ker] at hu ⊢
    have hhbar_orth : hbar ∈ (LinearMap.ker A)ᗮ := by
      have hmem : hbar = (LinearMap.ker A)ᗮ.starProjection _ :=
        minNormControlAt_of_mem X hv₀_mem
      rw [hmem]
      exact Submodule.starProjection_apply_mem _ _
    have hinner0 : ⟪hbar, u⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal hu hhbar_orth
    rw [hlam_apply, show u₀ = ‖hbar‖⁻¹ • hbar from rfl, real_inner_smul_left, hinner0, mul_zero]
  let lam_range : LinearMap.range A →ₗ[ℝ] ℝ :=
    (Submodule.liftQ (LinearMap.ker A) lam hlam_ker).comp A.quotKerEquivRange.symm.toLinearMap
  have hlam_range_apply : ∀ u : EuclideanSpace ℝ (Fin m),
      lam_range ⟨A u, ⟨u, rfl⟩⟩ = lam u := fun u ↦ by
    dsimp only [lam_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hq : A.quotKerEquivRange (Submodule.Quotient.mk u) = ⟨A u, ⟨u, rfl⟩⟩ := rfl
    rw [← hq, A.quotKerEquivRange.symm_apply_apply]
    rfl
  obtain ⟨α₀_lin, hα₀_ext⟩ := lam_range.exists_extend
  let α₀ : E →L[ℝ] ℝ := α₀_lin.toContinuousLinearMap
  have hα₀_eval : ∀ u : EuclideanSpace ℝ (Fin m), α₀ (controlEval I X p u) = ⟪u₀, u⟫_ℝ := fun u ↦ by
    change α₀_lin (A u) = lam u
    have h1 := LinearMap.congr_fun hα₀_ext ⟨A u, ⟨u, rfl⟩⟩
    exact h1.trans (hlam_range_apply u)
  have hα₀_le : ∀ u : EuclideanSpace ℝ (Fin m), |α₀ (controlEval I X p u)| ≤ ‖u‖ := fun u ↦ by
    rw [hα₀_eval u]
    exact (abs_real_inner_le_norm u₀ u).trans (by rw [hu₀_norm, one_mul])
  have hα₀_u₀ : α₀ (controlEval I X p u₀) = 1 := by
    rw [hα₀_eval u₀, real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  let φ := extChartAt I p
  let f : M → ℝ := fun q ↦ α₀ (φ q - φ p)
  have hφ_cd : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hf_cd : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f φ.source :=
    ((α₀.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff).comp_contMDiffOn hφ_cd
  have hf_mfd_eq : ∀ q ∈ φ.source,
      mvfderiv I f q = α₀.comp (mfderiv I 𝓘(ℝ, E) φ q) := fun q hq ↦ by
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ q :=
      (hφ_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_extChartAt_source p).mem_nhds hq)
    have haff_fd : HasFDerivAt (fun z : E ↦ α₀ (z - φ p)) α₀ (φ q) := by
      have hc := α₀.hasFDerivAt.comp (φ q) ((hasFDerivAt_id (φ q)).sub_const (φ p))
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    exact (haff_fd.hasMFDerivAt.comp q hφ_md.hasMFDerivAt).mfderiv
  let ψ : Fin m → M → ℝ := fun j q ↦ mvfderiv I f q (X j q)
  have hψ_cont : ∀ j : Fin m, ContinuousOn (ψ j) φ.source := fun j ↦ by
    have heq : EqOn (ψ j) (fun q ↦ α₀ (mvfderiv I φ q (X j q))) φ.source :=
      fun q hq ↦ by dsimp only [ψ]; rw [hf_mfd_eq q hq]; rfl
    exact (α₀.continuous.comp_continuousOn
      (continuousOn_mvfderiv_extChartAt p (hX.continuous j))).congr heq
  let err : M → ℝ := fun q ↦ ∑ j : Fin m, (ψ j q - ψ j p) ^ 2
  have herr_cont : ContinuousOn err φ.source :=
    continuousOn_fin_sum fun j ↦ ((hψ_cont j).sub continuousOn_const).pow 2
  have herr_p : err p = 0 := by simp [err]
  let δ_err : ℝ := min ε (ε ^ 2)
  have hδ_pos : 0 < δ_err := lt_min hε0 (sq_pos_of_pos hε0)
  have hU_nhds : err ⁻¹' Iio (δ_err ^ 2) ∈ 𝓝 p :=
    (herr_cont.continuousAt ((isOpen_extChartAt_source p).mem_nhds
      (mem_extChartAt_source p))).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (herr_p ▸ sq_pos_of_pos hδ_pos))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hp_U₀⟩ := mem_nhds_iff.mp hU_nhds
  let U : Set M := φ.source ∩ U₀
  have hU_open : IsOpen U := (isOpen_extChartAt_source p).inter hU₀_open
  have hp_U : p ∈ U := ⟨mem_extChartAt_source p, hp_U₀⟩
  have hψ_p : ∀ j : Fin m, ψ j p = α₀ (X j p) := fun j ↦ by
    dsimp only [ψ]
    rw [hf_mfd_eq p (mem_extChartAt_source p)]
    change α₀ (mfderiv I 𝓘(ℝ, E) φ p (X j p)) = α₀ (X j p)
    rw [mfderiv_extChartAt_eq_id]; rfl
  have hctrl_eq : ∀ q : M, ∀ h : EuclideanSpace ℝ (Fin m),
      mvfderiv I f q (controlEval I X q h) = ∑ j : Fin m, h j * ψ j q := fun q h ↦ by
    rw [controlEval_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have hctrl_p : ∀ h : EuclideanSpace ℝ (Fin m),
      α₀ (controlEval I X p h) = ∑ j : Fin m, h j * ψ j p := fun h ↦ by
    let xE : Fin m → E := fun j ↦ X j p
    have heq : (controlEval I X p h : E) = ∑ j : Fin m, h j • xE j :=
      controlEval_apply I X p h
    rw [heq, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hψ_p j]
  have hU_in_q1 : ∀ q ∈ U, ∀ h : EuclideanSpace ℝ (Fin m),
      |mvfderiv I f q (controlEval I X q h)| ≤ (1 + ε) * ‖h‖ := fun q hq h ↦ by
    have hdiff_sum : |∑ j : Fin m, h j * (ψ j q - ψ j p)| ≤ δ_err * ‖h‖ := by
      have hbd := abs_sum_mul_le_mul_prod h (fun j ↦ ψ j q - ψ j p) (norm_nonneg h) hδ_pos.le
        (by rw [EuclideanSpace.norm_sq_eq]
            exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]))
        (hU₀_sub hq.2).le
      simpa only [mul_comm ‖h‖ δ_err] using hbd
    have hdecomp : ∑ j : Fin m, h j * ψ j q =
        α₀ (controlEval I X p h) + ∑ j : Fin m, h j * (ψ j q - ψ j p) := by
      rw [hctrl_p h, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hctrl_eq q h, hdecomp]
    calc |α₀ (controlEval I X p h) + ∑ j : Fin m, h j * (ψ j q - ψ j p)|
        ≤ |α₀ (controlEval I X p h)| + |∑ j : Fin m, h j * (ψ j q - ψ j p)| := abs_add_le _ _
      _ ≤ ‖h‖ + δ_err * ‖h‖ := add_le_add (hα₀_le h) hdiff_sum
      _ ≤ ‖h‖ + ε * ‖h‖ := by gcongr; exact min_le_left _ _
      _ = (1 + ε) * ‖h‖ := by ring
  have hU_in_q2 : ∀ q ∈ U,
      1 - ε ^ 2 ≤ mvfderiv I f q (controlEval I X q u₀) := fun q hq ↦ by
    have hnorm_sq : ∑ j : Fin m, u₀ j ^ 2 ≤ 1 ^ 2 := by
      have heq : ∑ j : Fin m, u₀ j ^ 2 = ‖u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [heq, hu₀_norm]
    have hdiff_sum := abs_sum_mul_le_mul_prod u₀ (fun j ↦ ψ j q - ψ j p) zero_le_one
      hδ_pos.le hnorm_sq (hU₀_sub hq.2).le
    rw [one_mul] at hdiff_sum
    have hsub : mvfderiv I f q (controlEval I X q u₀) - 1 =
        ∑ j : Fin m, u₀ j * (ψ j q - ψ j p) := by
      rw [hctrl_eq q u₀, ← hα₀_u₀, hctrl_p u₀, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hle := (abs_le.mp (hsub ▸ hdiff_sum)).1
    have hδ_sq : δ_err ≤ ε ^ 2 := min_le_right _ _
    linarith
  obtain ⟨V₁, hV₁_open, hp_V₁, hV₁_U, r₁, hr₁_pos, hball_U⟩ :=
    exists_open_c0Ball_subset hX p hU_open hp_U
  obtain ⟨ρ, hρ_targ, hρ_U⟩ := exists_contDiffBump_extChartAt_subset (I := I) hV₁_open hp_V₁
  let z₀ : E := φ p
  let R₀ : ℝ := ρ.rOut
  have hR₀ : 0 < R₀ := ρ.rOut_pos
  let F_chart : E → E := fun z ↦ mvfderiv I φ (φ.symm z) (controlEval I X (φ.symm z) u₀)
  have hF_cont : ContinuousOn F_chart (closedBall z₀ R₀) := by
    have hmaps : MapsTo φ.symm (closedBall z₀ R₀) φ.source := fun z hz ↦ φ.map_target (hρ_targ hz)
    have hsymm_cont : ContinuousOn φ.symm (closedBall z₀ R₀) :=
      (continuousOn_extChartAt_symm p).mono hρ_targ
    have hF_eq : EqOn F_chart
        (fun z ↦ ∑ j : Fin m, (u₀ j • ((fun q ↦ mvfderiv I φ q (X j q)) ∘ φ.symm)) z)
        (closedBall z₀ R₀) := fun z _ ↦ by
      dsimp only [F_chart, Function.comp_def, Pi.smul_apply]
      rw [controlEval_apply, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
    exact (continuousOn_fin_sum fun j ↦
      ((continuousOn_mvfderiv_extChartAt p (hX.continuous j)).comp hsymm_cont hmaps).const_smul
        (u₀ j)).congr hF_eq
  obtain ⟨M_F, hMF⟩ := (isCompact_closedBall z₀ R₀).exists_bound_of_continuousOn hF_cont
  let L_F : ℝ := max M_F 0 + 1
  have hLF_pos : 0 < L_F := by positivity
  let V : Set M := φ.source ∩ φ ⁻¹' ball z₀ (R₀ / 2)
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt (I := I) (x := p)).isOpen_inter_preimage
      (isOpen_extChartAt_source p) isOpen_ball
  have hp_V : p ∈ V := ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩
  have hV_V₁ : V ⊆ V₁ := fun q hq ↦ by
    have hmem : φ q ∈ closedBall z₀ R₀ :=
      ball_subset_closedBall (ball_subset_ball (by linarith) hq.2)
    have hq_mem : (extChartAt I p).symm (φ q) ∈ V₁ := hρ_U ⟨φ q, hmem, rfl⟩
    rwa [(extChartAt I p).left_inv hq.1] at hq_mem
  let rBar : ℝ := min r₁ (R₀ / (4 * L_F))
  have hrBar_pos : 0 < rBar := lt_min hr₁_pos (by positivity)
  refine ⟨V, hV_open, hp_V, rBar, hrBar_pos, fun q hq r hr0 hrr ↦ ?_⟩
  refine ⟨?_, (c0Diam_c0Ball_le q r).trans_eq
    (by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat])⟩
  have hq_V₁ : q ∈ V₁ := hV_V₁ hq
  have hball_qU : c0Ball I X q (2 * rBar) ⊆ U := by
    intro y hy
    refine hball_U q hq_V₁ ?_
    rw [mem_c0Ball] at hy ⊢
    exact hy.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith [min_le_left r₁ (R₀ / (4 * L_F))]))
  have hsub_cb : closedBall (φ q) (R₀ / 2) ⊆ closedBall z₀ R₀ := by
    intro z hz
    have h1 : dist (φ q) z₀ < R₀ / 2 := hq.2
    have h2 : dist z (φ q) ≤ R₀ / 2 := hz
    exact mem_closedBall.mpr ((dist_triangle z (φ q) z₀).trans (by linarith))
  have hmul : L_F * max (r - 0) (0 - (-r)) ≤ R₀ / 2 := by
    rw [sub_zero, zero_sub, neg_neg, max_self]
    have hr_bd : r ≤ R₀ / (4 * L_F) := hrr.le.trans (min_le_right _ _)
    calc L_F * r ≤ L_F * (R₀ / (4 * L_F)) := mul_le_mul_of_nonneg_left hr_bd hLF_pos.le
      _ = R₀ / 4 := by field_simp [hLF_pos.ne']
      _ ≤ R₀ / 2 := by linarith
  have hpeano := ODE.exists_eq_forall_mem_Ioo_hasDerivAt_of_continuousOn
    (f := fun (_ : ℝ) z ↦ F_chart z) (tmin := -r) (tmax := r) (t₀ := 0) (a := R₀ / 2)
    (L := L_F) (x₀ := φ q) ⟨by linarith, hr0.le⟩ (by positivity) hLF_pos.le hmul
    (hF_cont.comp continuousOn_snd fun _ hp ↦ hsub_cb hp.2)
    (fun _ _ z hz ↦ (hMF z (hsub_cb hz)).trans (by dsimp only [L_F]; linarith [le_max_left M_F 0]))
  obtain ⟨α, hα_cont, hα0, hα_ball, hα_deriv⟩ := hpeano
  let γ₀ : ℝ → M := fun t ↦ φ.symm (α t)
  have hγ₀_0 : γ₀ 0 = q := by
    dsimp only [γ₀]; rw [hα0]; exact φ.left_inv hq.1
  have hα_targ : ∀ t ∈ Icc (-r) r, α t ∈ φ.target := fun t ht ↦
    hρ_targ (hsub_cb (hα_ball t ht))
  have hγ₀_V₁ : MapsTo γ₀ (Icc (-r) r) V₁ := fun t ht ↦
    hρ_U ⟨α t, hsub_cb (hα_ball t ht), rfl⟩
  have hγ₀_U : MapsTo γ₀ (Icc (-r) r) U := fun t ht ↦ hV₁_U (hγ₀_V₁ ht)
  have hγ₀_src : MapsTo γ₀ (Icc (-r) r) (chartAt H p).source := fun t ht ↦ by
    have hs := φ.map_target (hα_targ t ht)
    simpa only [φ, extChartAt_source] using hs
  have hφγ₀ : ∀ t ∈ Icc (-r) r, φ (γ₀ t) = α t := fun t ht ↦ φ.right_inv (hα_targ t ht)
  have hγ₀_ac : IsAbsContCurveOn I γ₀ (-r) r := by
    refine isAbsContCurveOn_of_chart_hasDerivAt (v := fun t ↦ F_chart (α t))
      (by linarith) (chart_mem_atlas H p) hγ₀_src ?_ ?_ ?_
    · exact hα_cont.continuousOn.congr fun t ht ↦ by
        change φ (γ₀ t) = α t; exact hφγ₀ t ht
    · intro t ht
      have hev : (chartAt H p).extend I ∘ γ₀ =ᶠ[𝓝 t] α := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
        change φ (γ₀ τ) = α τ
        exact hφγ₀ τ (Ioo_subset_Icc_self hτ)
      exact (hα_deriv t ht).congr_of_eventuallyEq hev
    · have hc : ContinuousOn (fun t ↦ F_chart (α t)) (Icc (-r) r) :=
        hF_cont.comp hα_cont.continuousOn fun t ht ↦ hsub_cb (hα_ball t ht)
      rw [← uIcc_of_le (by linarith : -r ≤ r)] at hc
      exact hc.intervalIntegrable
  have hγ₀_vel : ∀ t ∈ Ioo (-r) r,
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ t ∧ curveVelocity I γ₀ t = controlEval I X (γ₀ t) u₀ := by
    intro t ht
    have hα_t : α t ∈ φ.target := hα_targ t (Ioo_subset_Icc_self ht)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (α t) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) p).mdifferentiableOn (by norm_num)).mdifferentiableAt
        ((isOpen_extChartAt_target p).mem_nhds hα_t)
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ t :=
      hsymm_md.comp t (hα_deriv t ht).differentiableAt.mdifferentiableAt
    refine ⟨hmd, ?_⟩
    have hcv := hsymm_md.curveVelocity_comp_mfderiv (hα_deriv t ht)
    change curveVelocity I γ₀ t = mfderiv 𝓘(ℝ, E) I φ.symm (α t) (F_chart (α t)) at hcv
    rw [hcv]
    have hsrc_t : γ₀ t ∈ φ.source := φ.map_target hα_t
    have hinv := mfderiv_extChartAt_symm_comp_mfderiv_extChartAt p hsrc_t
    rw [hφγ₀ t (Ioo_subset_Icc_self ht)] at hinv
    exact DFunLike.congr_fun hinv (controlEval I X (γ₀ t) u₀)
  have hγ₀_adm : IsC0AdmissibleCurveOn I X γ₀ (-r) r := by
    refine ⟨hγ₀_ac, fun _ ↦ u₀, measurable_const, ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hγ₀_vel t ht
  have hγ₀_len_le : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (-r) r →
      c0Length I X γ₀ c d ≤ ENNReal.ofReal (d - c) := fun c d hcd hsub ↦ by
    have hae : ∀ᵐ t ∂volume.restrict (Icc c d),
        curveVelocity I γ₀ t = controlEval I X (γ₀ t) u₀ := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rcases eq_or_lt_of_le hcd with rfl | _
      · exact False.elim (lt_irrefl c (ht.1.trans ht.2))
      · have hc_mem := hsub ⟨le_rfl, hcd⟩
        have hd_mem := hsub ⟨hcd, le_rfl⟩
        exact (hγ₀_vel t ⟨lt_of_le_of_lt hc_mem.1 ht.1, lt_of_lt_of_le ht.2 hd_mem.2⟩).2
    calc c0Length I X γ₀ c d
        ≤ ∫⁻ _ in Icc c d, ‖u₀‖ₑ := c0Length_le_lintegral_of_ae_controlEval hae
      _ = ENNReal.ofReal (d - c) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
            show ‖u₀‖ₑ = 1 from by rw [← ofReal_norm, hu₀_norm, ENNReal.ofReal_one], one_mul]
  have hbound_delta : ∀ δ ∈ Ioo 0 r,
      ENNReal.ofReal (2 * (r - δ) * (1 - ε)) ≤ c0Diam I X (c0Ball I X q r) := by
    intro δ hδ
    let q₁ : M := γ₀ (-r + δ)
    let q₂ : M := γ₀ (r - δ)
    have hq₁_mem : q₁ ∈ c0Ball I X q r := by
      rw [mem_c0Ball]
      have hadm : IsC0AdmissibleCurveOn I X γ₀ (-r + δ) 0 :=
        hγ₀_adm.mono (by linarith [hδ.2])
          (Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hr0]))
      have hjoin : IsC0AdmissibleCurveJoining I X (curveReverse γ₀ (-r + δ) 0)
          (-r + δ) 0 q q₁ :=
        isC0AdmissibleCurveJoining_iff.mpr
          ⟨hadm.reverse, by rw [curveReverse_left, hγ₀_0], by rw [curveReverse_right]⟩
      calc c0EDist I X q q₁
          ≤ c0Length I X γ₀ (-r + δ) 0 :=
            (c0EDist_le_c0Length hjoin).trans_eq (c0Length_curveReverse hadm)
        _ ≤ ENNReal.ofReal (0 - (-r + δ)) :=
            hγ₀_len_le (-r + δ) 0 (by linarith [hδ.2])
              (Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hr0]))
        _ < ENNReal.ofReal r := ENNReal.ofReal_lt_ofReal_iff hr0 |>.mpr (by linarith [hδ.1])
    have hq₂_mem : q₂ ∈ c0Ball I X q r := by
      rw [mem_c0Ball]
      have hadm : IsC0AdmissibleCurveOn I X γ₀ 0 (r - δ) :=
        hγ₀_adm.mono (by linarith [hδ.2])
          (Icc_subset_Icc (by linarith [hr0]) (by linarith [hδ.1]))
      calc c0EDist I X q q₂
          ≤ c0Length I X γ₀ 0 (r - δ) :=
            c0EDist_le_c0Length (isC0AdmissibleCurveJoining_iff.mpr ⟨hadm, hγ₀_0, rfl⟩)
        _ ≤ ENNReal.ofReal ((r - δ) - 0) :=
            hγ₀_len_le 0 (r - δ) (by linarith [hδ.2])
              (Icc_subset_Icc (by linarith [hr0]) (by linarith [hδ.1]))
        _ < ENNReal.ofReal r := ENNReal.ofReal_lt_ofReal_iff hr0 |>.mpr (by linarith [hδ.1])
    have hdist_q₁q₂ : ENNReal.ofReal (2 * (r - δ) * (1 - ε)) ≤ c0EDist I X q₁ q₂ := by
      refine le_c0EDist_of_forall_le fun a b γ hjoin ↦ ?_
      obtain ⟨hγ, ha, hb⟩ := isC0AdmissibleCurveJoining_iff.mp hjoin
      by_cases hmaps : MapsTo γ (Icc a b) (c0Ball I X q (2 * rBar))
      · by_cases hlen_top : c0Length I X γ a b = ⊤
        · rw [hlen_top]; exact le_top
        · have hγ_U : MapsTo γ (Icc a b) U := fun t ht ↦ hball_qU (hmaps ht)
          have hf_u : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U :=
            (hf_cd.of_le (by norm_num)).mono (fun _ hx ↦ hx.1)
          have hftc := hγ.absCont.intervalIntegrable_and_integral_mfderiv_eq_sub hU_open hγ_U hf_u
          have hsub_0 : (-r + δ) ≤ r - δ := by linarith [hδ.2]
          have hsub_icc : Icc (-r + δ) (r - δ) ⊆ Icc (-r) r :=
            Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1])
          have hftc₀ := (hγ₀_ac.mono hsub_0 hsub_icc).intervalIntegrable_and_integral_mfderiv_eq_sub
            hU_open (fun t ht ↦ hγ₀_U (hsub_icc ht)) hf_u
          have hlow₀ : 2 * (r - δ) * (1 - ε ^ 2) ≤ f q₂ - f q₁ := by
            have hle_ae : (fun _ : ℝ ↦ (1 - ε ^ 2 : ℝ)) ≤ᵐ[volume.restrict (Icc (-r + δ) (r - δ))]
                fun t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ₀ t) (curveVelocity I γ₀ t) := by
              rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have ht_oo : t ∈ Ioo (-r) r :=
                ⟨by linarith [ht.1, hδ.1], by linarith [ht.2, hδ.1]⟩
              change 1 - ε ^ 2 ≤ mvfderiv I f (γ₀ t) (curveVelocity I γ₀ t)
              rw [(hγ₀_vel t ht_oo).2]
              exact hU_in_q2 (γ₀ t) (hγ₀_U (Ioo_subset_Icc_self ht_oo))
            have hmono := intervalIntegral.integral_mono_ae_restrict hsub_0
              (intervalIntegrable_const (c := (1 - ε ^ 2 : ℝ))) hftc₀.1 hle_ae
            rw [hftc₀.2, intervalIntegral.integral_const, smul_eq_mul] at hmono
            linarith
          have hint_ctrl_icc : IntegrableOn (c0MinControl I X γ) (Icc a b) :=
            ⟨hX.c0MinControl_ae_stronglyMeasurable hγ, by
              rw [HasFiniteIntegral, ← c0Length_def]; exact lt_top_iff_ne_top.mpr hlen_top⟩
          have hint_ctrl : IntervalIntegrable (fun t ↦ (1 + ε) * ‖c0MinControl I X γ t‖)
              volume a b := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.absCont.le]
            exact (hint_ctrl_icc.mono_set Ioc_subset_Icc_self).norm.const_mul (1 + ε)
          have hup : f q₂ - f q₁ ≤ (1 + ε) * ∫ t in a..b, ‖c0MinControl I X γ t‖ := by
            have hae_le : (fun t ↦ mfderiv I 𝓘(ℝ, ℝ) f (γ t) (curveVelocity I γ t))
                ≤ᵐ[volume.restrict (Icc a b)] fun t ↦ (1 + ε) * ‖c0MinControl I X γ t‖ := by
              filter_upwards [ae_restrict_mem measurableSet_Icc,
                c0MinControl_ae_controlEval hγ] with t ht heval
              change mvfderiv I f (γ t) (curveVelocity I γ t) ≤ (1 + ε) * ‖c0MinControl I X γ t‖
              rw [← heval]
              exact (le_abs_self _).trans (hU_in_q1 (γ t) (hγ_U ht) (c0MinControl I X γ t))
            have hmono := intervalIntegral.integral_mono_ae_restrict hγ.absCont.le hftc.1
              hint_ctrl hae_le
            rw [hftc.2, ha, hb, intervalIntegral.integral_const_mul] at hmono
            exact hmono
          have h1ε_pos : 0 < 1 + ε := by linarith
          have hreal_le : 2 * (r - δ) * (1 - ε) ≤ ∫ t in a..b, ‖c0MinControl I X γ t‖ := by
            have hcomb := hlow₀.trans hup
            have hid : 2 * (r - δ) * (1 - ε) * (1 + ε) = 2 * (r - δ) * (1 - ε ^ 2) := by ring
            exact (le_div_iff₀ h1ε_pos).mpr (by linarith) |>.trans_eq
              (mul_div_cancel_left₀ _ h1ε_pos.ne')
          have hlen_eq : ENNReal.ofReal (∫ t in a..b, ‖c0MinControl I X γ t‖) =
              c0Length I X γ a b := by
            rw [intervalIntegral.integral_of_le hγ.absCont.le, setIntegral_congr_set Ioc_ae_eq_Icc,
              MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hint_ctrl_icc, c0Length_def]
          exact hlen_eq ▸ ENNReal.ofReal_le_ofReal hreal_le
      · simp only [MapsTo, not_forall] at hmaps
        obtain ⟨t₀, ht₀_mem, ht₀_out⟩ := hmaps
        rw [mem_c0Ball, not_lt] at ht₀_out
        have hq₁_ball : c0EDist I X q q₁ < ENNReal.ofReal rBar :=
          (mem_c0Ball.mp hq₁_mem).trans ((ENNReal.ofReal_lt_ofReal_iff hrBar_pos).mpr hrr)
        have hq₂_ball : c0EDist I X q q₂ < ENNReal.ofReal rBar :=
          (mem_c0Ball.mp hq₂_mem).trans ((ENNReal.ofReal_lt_ofReal_iff hrBar_pos).mpr hrr)
        have htri_l : ENNReal.ofReal (2 * rBar) ≤ ENNReal.ofReal rBar + c0Length I X γ a t₀ :=
          ht₀_out.trans ((c0EDist_triangle X q q₁ (γ t₀)).trans (add_le_add hq₁_ball.le
            (c0EDist_le_c0Length (isC0AdmissibleCurveJoining_iff.mpr
              ⟨hγ.mono ht₀_mem.1 (Icc_subset_Icc_right ht₀_mem.2), ha, rfl⟩))))
        have htri_r : ENNReal.ofReal (2 * rBar) ≤ ENNReal.ofReal rBar + c0Length I X γ t₀ b :=
          ht₀_out.trans ((c0EDist_triangle X q q₂ (γ t₀)).trans (by
            rw [c0EDist_comm X q₂ (γ t₀)]
            exact add_le_add hq₂_ball.le (c0EDist_le_c0Length (isC0AdmissibleCurveJoining_iff.mpr
              ⟨hγ.mono ht₀_mem.2 (Icc_subset_Icc_left ht₀_mem.1), rfl, hb⟩))))
        have h2r : ENNReal.ofReal (2 * rBar) = ENNReal.ofReal rBar + ENNReal.ofReal rBar := by
          rw [two_mul, ENNReal.ofReal_add hrBar_pos.le hrBar_pos.le]
        have hl : ENNReal.ofReal rBar ≤ c0Length I X γ a t₀ :=
          ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_l)
        have hr_l : ENNReal.ofReal rBar ≤ c0Length I X γ t₀ b :=
          ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_r)
        have hsum : ENNReal.ofReal (2 * rBar) ≤ c0Length I X γ a b := by
          rw [c0Length_split (t := t₀) ht₀_mem, h2r]; exact add_le_add hl hr_l
        have hle_2r : 2 * (r - δ) * (1 - ε) ≤ 2 * rBar := by
          nlinarith [hδ.1, hδ.2]
        exact (ENNReal.ofReal_le_ofReal hle_2r).trans hsum
    calc ENNReal.ofReal (2 * (r - δ) * (1 - ε))
        ≤ c0EDist I X q₁ q₂ := hdist_q₁q₂
      _ ≤ c0Diam I X (c0Ball I X q r) := by
          rw [c0Diam_def]; exact le_iSup₂_of_le q₁ hq₁_mem (le_iSup₂_of_le q₂ hq₂_mem le_rfl)
  have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (2 * (r - δ) * (1 - ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * r * (1 - ε)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hcont : Continuous (fun δ : ℝ ↦ 2 * (r - δ) * (1 - ε)) := by fun_prop
    simpa only [sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT hr0) hbound_delta)

/-- **Theorem 1.3**, extended-distance formulation: on a smooth manifold `M`
with a `C^0` Carnot–Carathéodory structure `X`, for every `p ∈ M` and `ε > 0`, there exist an open
neighborhood `V ∋ p` and `rBar > 0` such that
`2 r (1 - ε) ≤ diam(B(q, r)) ≤ 2 r` for all `q ∈ V` and `0 < r < rBar`. -/
theorem c0_small_ball_ediam [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ rBar > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < rBar →
        ENNReal.ofReal (2 * r * (1 - ε)) ≤ c0Diam I X (c0Ball I X q r) ∧
        c0Diam I X (c0Ball I X q r) ≤ ENNReal.ofReal (2 * r) := by
  by_cases hε1 : ε < 1
  · exact c0_small_ball_ediam_lt_one hX p hε hε1
  · push Not at hε1
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, 1, zero_lt_one, fun q _ r hr0 _ ↦ ?_⟩
    have hnonpos : 2 * r * (1 - ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    refine ⟨by rw [ENNReal.ofReal_of_nonpos hnonpos]; exact bot_le, ?_⟩
    calc c0Diam I X (c0Ball I X q r)
        ≤ 2 * ENNReal.ofReal r := c0Diam_c0Ball_le q r
      _ = ENNReal.ofReal (2 * r) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- **Theorem 1.3**, real-valued formulation: on a smooth manifold `M` with a
`C^0` Carnot–Carathéodory structure `X`, for every `p ∈ M` and `ε > 0`, there exist an open
neighborhood `V ∋ p` and `rBar > 0` such that `c0Diam I X (c0Ball I X q r) < ⊤` and
`2 r (1 - ε) ≤ (c0Diam I X (c0Ball I X q r)).toReal ≤ 2 r` for all `q ∈ V` and `0 < r < rBar`. -/
theorem c0_small_ball_diam [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} {X : Fin m → (p : M) → TangentSpace I p}
    (hX : IsC0CarnotCaratheodory I X) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ rBar > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < rBar →
        c0Diam I X (c0Ball I X q r) ≠ ⊤ ∧
        2 * r * (1 - ε) ≤ (c0Diam I X (c0Ball I X q r)).toReal ∧
        (c0Diam I X (c0Ball I X q r)).toReal ≤ 2 * r := by
  obtain ⟨V, hV, hpV, rBar, hrBar, hmain⟩ := c0_small_ball_ediam hX p hε
  refine ⟨V, hV, hpV, rBar, hrBar, fun q hq r hr0 hrr ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hmain q hq r hr0 hrr
  have hne : c0Diam I X (c0Ball I X q r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine ⟨hne, ?_, ?_⟩
  · by_cases h1 : ε ≤ 1
    · have hnonneg : 0 ≤ 2 * r * (1 - ε) := mul_nonneg (by positivity) (by linarith)
      simpa only [ENNReal.toReal_ofReal hnonneg] using
        ENNReal.toReal_mono hne hlow
    · have hneg : 2 * r * (1 - ε) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact hneg.trans ENNReal.toReal_nonneg
  · simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hup

end C0SmallBallDiameter

end Papers.arxiv_2505_02790
