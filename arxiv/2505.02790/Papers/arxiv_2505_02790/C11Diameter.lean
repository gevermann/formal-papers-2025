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

public import Papers.arxiv_2505_02790.Calibration

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Diameter of Small Balls on `C^{1,1}` Sub-Riemannian Manifolds

This module formalizes the main `C^{1,1}` theorems of `arXiv:2505.02790` under standard Lean
axioms:

1. `exists_open_c11Ball_subset`: local containment of `C^{1,1}` Carnot–Carathéodory balls inside
   a manifold neighborhood (`B(q, 2 r̄) ⊆ W` for `q ∈ V`).
2. `c11_small_ball_ediam` and `c11_small_ball_diam`: `Theorem \ref{teo_liscio}`
   (`QUINQUIES.tex:87-92, 170-178`), showing `diam(B(q, r)) = 2 r` for every `q ∈ V` and
   `0 < r < r̄` (under the standing positive-rank hypothesis `0 < m` matching
   `Calibration.exists_local_calibration`).
3. `exists_length_minimizing_curve_through`: `Corollary \ref{cor_esistgeod}`
   (`QUINQUIES.tex:103-105`), constructing a non-degenerate length-minimizing admissible curve
   passing through any prescribed point `p ∈ M`.

## Main declarations

- `Papers.arxiv_2505_02790.exists_open_c11Ball_subset`
- `Papers.arxiv_2505_02790.c11_small_ball_ediam`
- `Papers.arxiv_2505_02790.c11_small_ball_diam`
- `Papers.arxiv_2505_02790.exists_length_minimizing_curve_through`

## Source correspondence

- `QUINQUIES.tex:87-92`, `103-105`,
  `170-178` (Section 2 proof)
-/

public section

noncomputable section

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace Papers.arxiv_2505_02790

/-! ### 1. Local CC-vs-Euclidean Ball Containment for `C^{1,1}` Structures -/

section BallContainment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem normSq_orthonormal_sum_c11 {m : ℕ}
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    {X : Fin m → (p : M) → TangentSpace I p} {q : M}
    (hX_mem : ∀ i, X i q ∈ Δ q)
    (hX_orth : ∀ (i j : Fin m) (hi : X i q ∈ Δ q) (hj : X j q ∈ Δ q),
      g q ⟨X i q, hi⟩ ⟨X j q, hj⟩ = if i = j then 1 else 0)
    (c : Fin m → ℝ) (hc_mem : ∑ i : Fin m, c i • X i q ∈ Δ q) :
    g q ⟨∑ i : Fin m, c i • X i q, hc_mem⟩ ⟨∑ i : Fin m, c i • X i q, hc_mem⟩ =
      ∑ i : Fin m, c i ^ 2 := by
  have hsub : (⟨∑ i : Fin m, c i • X i q, hc_mem⟩ : Δ q) =
      ∑ i : Fin m, c i • ⟨X i q, hX_mem i⟩ := by
    apply Subtype.ext; simp
  rw [hsub]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ j : Fin m, c j * (c i * g q ⟨X i q, hX_mem i⟩ ⟨X j q, hX_mem j⟩) =
      c i * c i := by
    have hterm : ∀ j : Fin m, c j * (c i * g q ⟨X i q, hX_mem i⟩ ⟨X j q, hX_mem j⟩) =
        if j = i then c i * c i else 0 := fun j ↦ by
      rw [hX_orth i j (hX_mem i) (hX_mem j)]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
    simp [hterm]
  rw [hinner, sq]

private theorem fin_sum_abs_mul_const_le {m : ℕ} (c : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∑ j : Fin m, |c j| * C ≤ Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j ↦ |c j|) (fun _ ↦ C)
  have hsq_rhs : (∑ j : Fin m, |c j| ^ 2) * (∑ _j : Fin m, C ^ 2) =
      (Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2)) ^ 2 := by
    have hsum_c : ∑ j : Fin m, |c j| ^ 2 = ∑ j : Fin m, c j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ sq_abs _
    have hsum_C : ∑ _j : Fin m, C ^ 2 = (m : ℝ) * C ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_c, hsum_C, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (c j))]
    ring
  have hsq : (∑ j : Fin m, |c j| * C) ^ 2 ≤
      (Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2)) ^ 2 :=
    hcs.trans_eq hsq_rhs
  have hnonneg : 0 ≤ Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2) := by positivity
  calc ∑ j : Fin m, |c j| * C
      ≤ |∑ j : Fin m, |c j| * C| := le_abs_self _
    _ = Real.sqrt ((∑ j : Fin m, |c j| * C) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (m : ℝ) * C * Real.sqrt (∑ j : Fin m, c j ^ 2) := Real.sqrt_sq hnonneg

/-- Local CC-vs-Euclidean containment for `C^{1,1}` Carnot–Carathéodory balls: around `p ∈ U`
(`U` open), there exist an open neighborhood `V ⊆ U` of `p` and `rBar > 0` such that
`c11Ball I Δ g q (2 * rBar) ⊆ U` for every `q ∈ V`. -/
theorem exists_open_c11Ball_subset [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ} (hg : IsC11SubRiemannian I m Δ g)
    (p : M) {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ rBar > 0,
      ∀ q ∈ V, c11Ball I Δ g q (2 * rBar) ⊆ U := by
  obtain ⟨W₀, hW₀_open, hpW₀, Xtilde, hFrame, hXt_c11, hXt_orth⟩ :=
    exists_local_orthonormal_c11_frame hg p
  let φ := extChartAt I p
  obtain ⟨ρ, hρ_targ, hρ_UW⟩ :=
    exists_contDiffBump_extChartAt_subset (I := I) (hU.inter hW₀_open) ⟨hp, hpW₀⟩
  let z₀ : E := φ p
  let R₀ : ℝ := ρ.rOut
  have hR₀ : 0 < R₀ := ρ.rOut_pos
  let K : Set M := φ.symm '' closedBall z₀ R₀
  have hK_cpt : IsCompact K := isCompact_extChartAt_symm_image_closedBall hρ_targ
  have hK_closed : IsClosed K := hK_cpt.isClosed
  have hK_UW : K ⊆ U ∩ W₀ := hρ_UW
  have hK_U : K ⊆ U := hK_UW.trans inter_subset_left
  have hK_W₀ : K ⊆ W₀ := hK_UW.trans inter_subset_right
  have hK_src : K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hρ_targ hz)
  have hbd_j : ∀ j : Fin m, ∃ C_j : ℝ, 0 ≤ C_j ∧
      ∀ q ∈ K, ‖mvfderiv I φ q (Xtilde j q)‖ ≤ C_j := fun j ↦ by
    have hcont_j : ContinuousOn
        (fun q ↦ (TotalSpace.mk' E q (Xtilde j q) : TangentBundle I M)) W₀ :=
      ((isC11VectorFieldOn_iff.mp (hXt_c11 j)).1).continuousOn
    have hmfd_cont : ContinuousOn (fun q ↦ mvfderiv I φ q (Xtilde j q)) K :=
      (continuousOn_mvfderiv_extChartAt_of_continuousOn p hW₀_open hcont_j).mono
        (subset_inter hK_W₀ hK_src)
    obtain ⟨M_j, hMj⟩ := hK_cpt.exists_bound_of_continuousOn hmfd_cont
    exact ⟨max M_j 0, le_max_right _ _, fun q hq ↦ (hMj q hq).trans (le_max_left _ _)⟩
  choose C_j hC_j0 hC_j using hbd_j
  let C_X : ℝ := ∑ j : Fin m, C_j j + 1
  have hCX_pos : 0 < C_X := by
    have hsum : 0 ≤ ∑ j : Fin m, C_j j := Finset.sum_nonneg fun j _ ↦ hC_j0 j
    linarith
  let C_eucl : ℝ := Real.sqrt (m : ℝ) * C_X + 1
  have hCeucl_pos : 0 < C_eucl := by positivity
  have hvel_bound : ∀ q ∈ K, ∀ (v : TangentSpace I q) (hv : v ∈ Δ q),
      ‖mvfderiv I φ q v‖ ≤ C_eucl * subRiemNorm g q ⟨v, hv⟩ := by
    intro q hqK v hv
    have hqW : q ∈ W₀ := hK_W₀ hqK
    have hv_span : v ∈ Submodule.span ℝ (Set.range (fun j ↦ Xtilde j q)) := by
      rwa [hFrame.span_eq hqW]
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_span
    obtain ⟨c, rfl⟩ := hv_span
    have hX_mem : ∀ j : Fin m, Xtilde j q ∈ Δ q := fun j ↦ by
      rw [← hFrame.span_eq hqW]; exact Submodule.subset_span ⟨j, rfl⟩
    have hnorm_sq : (subRiemNorm g q ⟨∑ j : Fin m, c j • Xtilde j q, hv⟩) ^ 2 =
        ∑ j : Fin m, c j ^ 2 := by
      rw [subRiemNorm_sq hg]
      exact normSq_orthonormal_sum_c11 hX_mem
        (fun i j hi hj ↦ hXt_orth i j q hqW hi hj) c hv
    have hnorm_eq : subRiemNorm g q ⟨∑ j : Fin m, c j • Xtilde j q, hv⟩ =
        Real.sqrt (∑ j : Fin m, c j ^ 2) := by
      rw [← hnorm_sq, Real.sqrt_sq (subRiemNorm_nonneg _ _ _)]
    rw [map_sum]
    simp_rw [map_smul]
    calc ‖∑ j : Fin m, c j • mvfderiv I φ q (Xtilde j q)‖
        ≤ ∑ j : Fin m, |c j| * ‖mvfderiv I φ q (Xtilde j q)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin m, |c j| * C_X :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hC_j j q hqK).trans
              (le_trans (Finset.single_le_sum (f := C_j) (fun k _ ↦ hC_j0 k)
                (Finset.mem_univ j)) (by linarith)))
            (abs_nonneg _)
      _ ≤ Real.sqrt (m : ℝ) * C_X * Real.sqrt (∑ j : Fin m, c j ^ 2) :=
          fin_sum_abs_mul_const_le c hCX_pos.le
      _ = Real.sqrt (m : ℝ) * C_X *
            subRiemNorm g q ⟨∑ j : Fin m, c j • Xtilde j q, hv⟩ := by rw [hnorm_eq]
      _ ≤ C_eucl * subRiemNorm g q ⟨∑ j : Fin m, c j • Xtilde j q, hv⟩ := by
          gcongr
          · exact subRiemNorm_nonneg _ _ _
          · dsimp only [C_eucl]; linarith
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
  refine ⟨V, hV_open, hp_V, hV_Bmid.trans (hBmid_K.trans hK_U), rBar, hrBar_pos, fun q hq x hx ↦ ?_⟩
  by_cases hx_mid : x ∈ B_mid
  · exact hK_U (hBmid_K hx_mid)
  · exfalso
    rw [mem_c11Ball] at hx
    have hdist_ge : ENNReal.ofReal (R₀ / (4 * C_eucl)) ≤ c11EDist I Δ g q x := by
      refine le_c11EDist_of_forall_le fun a b γ hjoin ↦ ?_
      obtain ⟨hγ, ha, hb⟩ := isC11AdmissibleCurveJoining_iff.mp hjoin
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
      have hγ_mono := hγ.mono ht₁_mem.1.le ht₁_sub
      have hderiv_bound : ∀ᵐ t ∂volume.restrict (Icc a t₁),
          ‖deriv (φ ∘ γ) t‖ₑ ≤
            ENNReal.ofReal C_eucl * subRiemENorm Δ g (γ t) (curveVelocity I γ t) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hγ_mono.ae_horizontal] with t ht hhor
        have hsrc_t : γ t ∈ φ.source := hK_src (hmaps_K ht)
        have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ (γ t) :=
          (hφ_cd.mdifferentiableOn (by norm_num)).mdifferentiableAt
            ((isOpen_extChartAt_source p).mem_nhds hsrc_t)
        have hd := hasDerivAt_comp_curve hφ_md (hasMFDerivAt_curveVelocity hhor.1)
        have hle := hd.deriv ▸ hvel_bound (γ t) (hmaps_K ht) (curveVelocity I γ t) hhor.2
        rw [subRiemENorm_of_mem hhor.2, ← ofReal_norm, ← ENNReal.ofReal_mul hCeucl_pos.le]
        exact ENNReal.ofReal_le_ofReal hle
      have hlint : ENNReal.ofReal (R₀ / 4) ≤ ENNReal.ofReal C_eucl * c11Length I Δ g γ a t₁ := by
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
            ≤ ∫⁻ t in Icc a t₁,
                ENNReal.ofReal C_eucl * subRiemENorm Δ g (γ t) (curveVelocity I γ t) :=
              lintegral_mono_ae hderiv_bound
          _ = ENNReal.ofReal C_eucl *
                ∫⁻ t in Icc a t₁, subRiemENorm Δ g (γ t) (curveVelocity I γ t) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal C_eucl * c11Length I Δ g γ a t₁ := by rw [c11Length_def]
      have hlen_mono : c11Length I Δ g γ a t₁ ≤ c11Length I Δ g γ a b := by
        rw [c11Length_split (t := t₁) ⟨ht₁_mem.1.le, ht₁_mem.2⟩]; exact le_self_add
      have hmul : ENNReal.ofReal (R₀ / 4) ≤ ENNReal.ofReal C_eucl * c11Length I Δ g γ a b :=
        hlint.trans (by gcongr)
      have hdiv_le : ENNReal.ofReal (R₀ / 4) / ENNReal.ofReal C_eucl ≤ c11Length I Δ g γ a b := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by simp [hCeucl_pos])) (Or.inl (by simp))]
        simpa only [mul_comm] using hmul
      exact le_trans (by rw [← ENNReal.ofReal_div_of_pos hCeucl_pos, div_div]) hdiv_le
    have hnum : R₀ / (4 * C_eucl) < 2 * rBar :=
      ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mp (lt_of_le_of_lt hdist_ge hx)
    dsimp only [rBar] at hnum
    field_simp [hCeucl_pos.ne'] at hnum
    linarith

end BallContainment

/-! ### 2. `Theorem \ref{teo_liscio}` and `Corollary \ref{cor_esistgeod}` -/

section C11SmallBallDiameter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem integral_curve_admissible_and_length
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    {W : Set M} {Y : (q : M) → TangentSpace I q}
    (hY_mem : ∀ q ∈ W, Y q ∈ Δ q)
    (hY_norm : ∀ q ∈ W, ∀ (hYq : Y q ∈ Δ q), subRiemNorm g q ⟨Y q, hYq⟩ = 1)
    {γ₀ : ℝ → M} {r a' b' : ℝ} (hab' : a' ≤ b') (hsub : Icc a' b' ⊆ Icc (-r) r)
    (hγ₀_W : MapsTo γ₀ (Icc (-r) r) W)
    (hγ₀_ac : IsAbsContCurveOn I γ₀ (-r) r)
    (hγ₀_vel : ∀ t ∈ Ioo (-r) r,
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ t ∧ curveVelocity I γ₀ t = Y (γ₀ t)) :
    IsC11AdmissibleCurveOn I Δ γ₀ a' b' ∧
      c11Length I Δ g γ₀ a' b' = ENNReal.ofReal (b' - a') := by
  have hIoo_sub : ∀ t ∈ Ioo a' b', t ∈ Ioo (-r) r := fun t ht ↦
    ⟨by linarith [(hsub ⟨le_rfl, hab'⟩).1, ht.1],
      by linarith [(hsub ⟨hab', le_rfl⟩).2, ht.2]⟩
  have hadm : IsC11AdmissibleCurveOn I Δ γ₀ a' b' := by
    refine ⟨hγ₀_ac.mono hab' hsub, ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_oo := hIoo_sub t ht
    obtain ⟨hmd, hvel⟩ := hγ₀_vel t ht_oo
    exact ⟨hmd, hvel ▸ hY_mem (γ₀ t) (hγ₀_W (Ioo_subset_Icc_self ht_oo))⟩
  have hlen : c11Length I Δ g γ₀ a' b' = ENNReal.ofReal (b' - a') := by
    rw [c11Length_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hae : ∀ᵐ t ∂volume.restrict (Ioo a' b'),
        subRiemENorm Δ g (γ₀ t) (curveVelocity I γ₀ t) = 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_oo := hIoo_sub t ht
      have hYq : Y (γ₀ t) ∈ Δ (γ₀ t) := hY_mem (γ₀ t) (hγ₀_W (Ioo_subset_Icc_self ht_oo))
      have hcv : curveVelocity I γ₀ t ∈ Δ (γ₀ t) := (hγ₀_vel t ht_oo).2 ▸ hYq
      rw [subRiemENorm_of_mem hcv]
      have hns : subRiemNorm g (γ₀ t) ⟨curveVelocity I γ₀ t, hcv⟩ = 1 := by
        have heq_sub : (⟨curveVelocity I γ₀ t, hcv⟩ : Δ (γ₀ t)) = ⟨Y (γ₀ t), hYq⟩ :=
          Subtype.ext (hγ₀_vel t ht_oo).2
        rw [heq_sub]
        exact hY_norm (γ₀ t) (hγ₀_W (Ioo_subset_Icc_self ht_oo)) hYq
      rw [hns, ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, setLIntegral_one, Real.volume_Ioo]
  exact ⟨hadm, hlen⟩

private theorem calibrated_curve_lower_bound
    [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    {W : Set M} (hW_open : IsOpen W)
    {f : M → ℝ} (hf_cd : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f W)
    {Y : (q : M) → TangentSpace I q}
    (hcal_le : ∀ q ∈ W, ∀ (v : TangentSpace I q) (hv : v ∈ Δ q),
      mvfderiv I f q v ≤ subRiemNorm g q ⟨v, hv⟩)
    (hcal_Ym : ∀ q ∈ W, mvfderiv I f q (Y q) = 1)
    {γ₀ : ℝ → M} {r a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀) (hsub₀ : Icc a₀ b₀ ⊆ Icc (-r) r)
    (hγ₀_W : MapsTo γ₀ (Icc (-r) r) W)
    (hγ₀_ac : IsAbsContCurveOn I γ₀ (-r) r)
    (hγ₀_vel : ∀ t ∈ Ioo (-r) r,
      MDifferentiableAt 𝓘(ℝ, ℝ) I γ₀ t ∧ curveVelocity I γ₀ t = Y (γ₀ t))
    {q₁ q₂ : M} (hq₁ : γ₀ a₀ = q₁) (hq₂ : γ₀ b₀ = q₂) :
    f q₂ - f q₁ = b₀ - a₀ ∧
    ∀ {a b : ℝ} {κ : ℝ → M},
      IsC11AdmissibleCurveJoining I Δ κ a b q₁ q₂ →
      MapsTo κ (Icc a b) W →
      ENNReal.ofReal (b₀ - a₀) ≤ c11Length I Δ g κ a b := by
  have hIoo_sub : ∀ t ∈ Ioo a₀ b₀, t ∈ Ioo (-r) r := fun t ht ↦
    ⟨by linarith [(hsub₀ ⟨le_rfl, hab₀⟩).1, ht.1],
      by linarith [(hsub₀ ⟨hab₀, le_rfl⟩).2, ht.2]⟩
  have hftc₀ := (hγ₀_ac.mono hab₀ hsub₀).intervalIntegrable_and_integral_mfderiv_eq_sub
    hW_open (fun t ht ↦ hγ₀_W (hsub₀ ht)) hf_cd
  have hdiff_f : f q₂ - f q₁ = b₀ - a₀ := by
    have hconst_ae :
        (fun t ↦ mvfderiv I f (γ₀ t) (curveVelocity I γ₀ t)) =ᵐ[volume.restrict (Ioo a₀ b₀)]
          fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_oo := hIoo_sub t ht
      rw [(hγ₀_vel t ht_oo).2]
      exact hcal_Ym (γ₀ t) (hγ₀_W (Ioo_subset_Icc_self ht_oo))
    have hconst_i : ∫ t in a₀..b₀, mvfderiv I f (γ₀ t) (curveVelocity I γ₀ t) =
        ∫ _t in a₀..b₀, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le hab₀, intervalIntegral.integral_of_le hab₀]
      simp_rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_congr_ae hconst_ae
    have hftc₀_eq : ∫ t in a₀..b₀, mvfderiv I f (γ₀ t) (curveVelocity I γ₀ t) =
        f (γ₀ b₀) - f (γ₀ a₀) := hftc₀.2
    rw [← hq₁, ← hq₂, ← hftc₀_eq, hconst_i, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  refine ⟨hdiff_f, fun {a b κ} hjoin hκ_W ↦ ?_⟩
  obtain ⟨hκ, ha, hb⟩ := isC11AdmissibleCurveJoining_iff.mp hjoin
  have hftc := hκ.absCont.intervalIntegrable_and_integral_mfderiv_eq_sub hW_open hκ_W hf_cd
  have hftc_eq : ∫ t in a..b, mvfderiv I f (κ t) (curveVelocity I κ t) =
      f (κ b) - f (κ a) := hftc.2
  have h_eq : b₀ - a₀ = ∫ t in Icc a b, mvfderiv I f (κ t) (curveVelocity I κ t) := by
    rw [← hdiff_f, ← ha, ← hb, ← hftc_eq, intervalIntegral.integral_of_le hκ.absCont.le,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [h_eq]
  refine (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal).trans ?_
  rw [c11Length_def]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hκ.ae_horizontal] with t ht hhor
  rw [subRiemENorm_of_mem hhor.2]
  exact ENNReal.ofReal_le_ofReal (hcal_le (κ t) (hκ_W ht) (curveVelocity I κ t) hhor.2)

/-- **Theorem 1.1**, extended-distance formulation: on a smooth manifold `M`
with a positive-rank (`0 < m`) `C^{1,1}` sub-Riemannian structure `(Δ, g)`, for every `p ∈ M`,
there exist an open neighborhood `V ∋ p` and `rBar > 0` such that `diam(B(q, r)) = 2 r` for
every `q ∈ V` and `0 < r < rBar`. -/
theorem c11_small_ball_ediam [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} (hm : 0 < m)
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    (hg : IsC11SubRiemannian I m Δ g) (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ rBar > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < rBar →
        c11Diam I Δ g (c11Ball I Δ g q r) = ENNReal.ofReal (2 * r) := by
  obtain ⟨W, f, Y, hW_open, hpW, hf_cd, hY_cont, hY_mem, hcal_le, hcal_Y⟩ :=
    exists_local_calibration hm hg p
  obtain ⟨V₁, hV₁_open, hpV₁, _, rBar₁, hrBar₁_pos, hball_W⟩ :=
    exists_open_c11Ball_subset hg p hW_open hpW
  obtain ⟨V₂, hV₂_open, hpV₂, _, r₀, hr₀_pos, hcurve⟩ :=
    exists_integral_curve_on_open p hW_open hpW hY_cont
  let rBar : ℝ := min rBar₁ r₀
  have hrBar_pos : 0 < rBar := lt_min hrBar₁_pos hr₀_pos
  refine ⟨V₁ ∩ V₂, hV₁_open.inter hV₂_open, ⟨hpV₁, hpV₂⟩, rBar, hrBar_pos,
    fun q hq r hr0 hrr ↦ ?_⟩
  have hup : c11Diam I Δ g (c11Ball I Δ g q r) ≤ ENNReal.ofReal (2 * r) := by
    calc c11Diam I Δ g (c11Ball I Δ g q r)
        ≤ 2 * ENNReal.ofReal r := c11Diam_c11Ball_le q r
      _ = ENNReal.ofReal (2 * r) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine le_antisymm hup ?_
  have hrr₀ : r < r₀ := hrr.trans_le (min_le_right _ _)
  have hrr₁ : r < rBar₁ := hrr.trans_le (min_le_left _ _)
  obtain ⟨γ₀, hγ₀_0, hγ₀_W, hγ₀_ac, hγ₀_vel⟩ := hcurve q hq.2 r hr0 hrr₀
  have hbound_delta : ∀ δ ∈ Ioo 0 r,
      ENNReal.ofReal (2 * (r - δ)) ≤ c11Diam I Δ g (c11Ball I Δ g q r) := by
    intro δ hδ
    let q₁ : M := γ₀ (-r + δ)
    let q₂ : M := γ₀ (r - δ)
    have hq₂_adm := integral_curve_admissible_and_length (Δ := Δ) (g := g) (a' := 0) (b' := r - δ)
      hY_mem (fun x hx hYx ↦ (hcal_Y x hx hYx).2) (by linarith [hδ.2])
      (Icc_subset_Icc (by linarith) (by linarith [hδ.1])) hγ₀_W hγ₀_ac hγ₀_vel
    have hq₁_adm := integral_curve_admissible_and_length (Δ := Δ) (g := g) (a' := -r + δ) (b' := 0)
      hY_mem (fun x hx hYx ↦ (hcal_Y x hx hYx).2) (by linarith [hδ.2])
      (Icc_subset_Icc (by linarith [hδ.1]) (by linarith)) hγ₀_W hγ₀_ac hγ₀_vel
    have hq₂_mem : q₂ ∈ c11Ball I Δ g q r := by
      rw [mem_c11Ball]
      calc c11EDist I Δ g q q₂
          ≤ c11Length I Δ g γ₀ 0 (r - δ) :=
            c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
              ⟨hq₂_adm.1, hγ₀_0, rfl⟩)
        _ = ENNReal.ofReal (r - δ) := by simpa only [sub_zero] using hq₂_adm.2
        _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith [hδ.1])
    have hq₁_mem : q₁ ∈ c11Ball I Δ g q r := by
      rw [mem_c11Ball]
      calc c11EDist I Δ g q q₁
          ≤ c11Length I Δ g (curveReverse γ₀ (-r + δ) 0) (-r + δ) 0 :=
            c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
              ⟨hq₁_adm.1.reverse, by rw [curveReverse_left, hγ₀_0], by rw [curveReverse_right]⟩)
        _ = c11Length I Δ g γ₀ (-r + δ) 0 := c11Length_curveReverse hq₁_adm.1
        _ = ENNReal.ofReal (r - δ) := by
            rw [hq₁_adm.2]; congr 1; ring
        _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr0).mpr (by linarith [hδ.1])
    have hcal_lb := calibrated_curve_lower_bound hW_open hf_cd hcal_le
      (fun x hx ↦ (hcal_Y x hx (hY_mem x hx)).1) (a₀ := -r + δ) (b₀ := r - δ)
      (by linarith [hδ.2]) (Icc_subset_Icc (by linarith [hδ.1]) (by linarith [hδ.1]))
      hγ₀_W hγ₀_ac hγ₀_vel (q₁ := q₁) (q₂ := q₂) rfl rfl
    have hdist_q₁q₂ : ENNReal.ofReal (2 * (r - δ)) ≤ c11EDist I Δ g q₁ q₂ := by
      refine le_c11EDist_of_forall_le fun a b κ hjoin ↦ ?_
      obtain ⟨hκ, ha, hb⟩ := isC11AdmissibleCurveJoining_iff.mp hjoin
      by_cases hmaps : MapsTo κ (Icc a b) (c11Ball I Δ g q (2 * rBar₁))
      · have hlen := hcal_lb.2 hjoin (hmaps.mono_right (hball_W q hq.1))
        simpa only [show (r - δ) - (-r + δ) = 2 * (r - δ) by ring] using hlen
      · simp only [MapsTo, not_forall] at hmaps
        obtain ⟨t₀, ht₀_mem, ht₀_out⟩ := hmaps
        rw [mem_c11Ball, not_lt] at ht₀_out
        have hq₁_ball : c11EDist I Δ g q q₁ < ENNReal.ofReal rBar₁ :=
          (mem_c11Ball.mp hq₁_mem).trans ((ENNReal.ofReal_lt_ofReal_iff hrBar₁_pos).mpr hrr₁)
        have hq₂_ball : c11EDist I Δ g q q₂ < ENNReal.ofReal rBar₁ :=
          (mem_c11Ball.mp hq₂_mem).trans ((ENNReal.ofReal_lt_ofReal_iff hrBar₁_pos).mpr hrr₁)
        have htri_l : ENNReal.ofReal (2 * rBar₁) ≤ ENNReal.ofReal rBar₁ + c11Length I Δ g κ a t₀ :=
          ht₀_out.trans ((c11EDist_triangle Δ g q q₁ (κ t₀)).trans (add_le_add hq₁_ball.le
            (c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
              ⟨hκ.mono ht₀_mem.1 (Icc_subset_Icc_right ht₀_mem.2), ha, rfl⟩))))
        have htri_r : ENNReal.ofReal (2 * rBar₁) ≤ ENNReal.ofReal rBar₁ + c11Length I Δ g κ t₀ b :=
          ht₀_out.trans ((c11EDist_triangle Δ g q q₂ (κ t₀)).trans (by
            rw [c11EDist_comm Δ g q₂ (κ t₀)]
            exact add_le_add hq₂_ball.le (c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
              ⟨hκ.mono ht₀_mem.2 (Icc_subset_Icc_left ht₀_mem.1), rfl, hb⟩))))
        have h2r : ENNReal.ofReal (2 * rBar₁) = ENNReal.ofReal rBar₁ + ENNReal.ofReal rBar₁ := by
          rw [two_mul, ENNReal.ofReal_add hrBar₁_pos.le hrBar₁_pos.le]
        have hl : ENNReal.ofReal rBar₁ ≤ c11Length I Δ g κ a t₀ :=
          ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_l)
        have hr_l : ENNReal.ofReal rBar₁ ≤ c11Length I Δ g κ t₀ b :=
          ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_r)
        have hsum : ENNReal.ofReal (2 * rBar₁) ≤ c11Length I Δ g κ a b := by
          rw [c11Length_split (t := t₀) ht₀_mem, h2r]; exact add_le_add hl hr_l
        have hle_2r : 2 * (r - δ) ≤ 2 * rBar₁ := by linarith [hδ.1, hrr₁]
        exact (ENNReal.ofReal_le_ofReal hle_2r).trans hsum
    calc ENNReal.ofReal (2 * (r - δ))
        ≤ c11EDist I Δ g q₁ q₂ := hdist_q₁q₂
      _ ≤ c11Diam I Δ g (c11Ball I Δ g q r) := by
          rw [c11Diam_def]; exact le_iSup₂_of_le q₁ hq₁_mem (le_iSup₂_of_le q₂ hq₂_mem le_rfl)
  have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (2 * (r - δ)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2 * r))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hcont : Continuous (fun δ : ℝ ↦ 2 * (r - δ)) := by fun_prop
    simpa only [sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT hr0) hbound_delta)

/-- **Theorem 1.1**, real-valued formulation: on a smooth manifold `M` with
a positive-rank (`0 < m`) `C^{1,1}` sub-Riemannian structure `(Δ, g)`, for every `p ∈ M`, there
exist an open neighborhood `V ∋ p` and `rBar > 0` such that `c11Diam I Δ g (c11Ball I Δ g q r) ≠ ⊤`
and `(c11Diam I Δ g (c11Ball I Δ g q r)).toReal = 2 * r` for every `q ∈ V` and `0 < r < rBar`. -/
theorem c11_small_ball_diam [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {m : ℕ} (hm : 0 < m)
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    (hg : IsC11SubRiemannian I m Δ g) (p : M) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ rBar > 0,
      ∀ q ∈ V, ∀ r : ℝ, 0 < r → r < rBar →
        c11Diam I Δ g (c11Ball I Δ g q r) ≠ ⊤ ∧
        (c11Diam I Δ g (c11Ball I Δ g q r)).toReal = 2 * r := by
  obtain ⟨V, hV, hpV, rBar, hrBar, hmain⟩ := c11_small_ball_ediam hm hg p
  refine ⟨V, hV, hpV, rBar, hrBar, fun q hq r hr0 hrr ↦ ?_⟩
  rw [hmain q hq r hr0 hrr]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)⟩

/-- **Corollary 1.2**: on a smooth manifold `M` with a positive-rank
(`0 < m`) `C^{1,1}` sub-Riemannian structure `(Δ, g)`, through every `p ∈ M` there exists a
non-degenerate length-minimizing admissible curve passing through `p` (`γ 0 = p`). -/
theorem exists_length_minimizing_curve_through [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] {m : ℕ} (hm : 0 < m)
    {Δ : (p : M) → Submodule ℝ (TangentSpace I p)}
    {g : (p : M) → (Δ p) →ₗ[ℝ] (Δ p) →ₗ[ℝ] ℝ}
    (hg : IsC11SubRiemannian I m Δ g) (p : M) :
    ∃ (a b : ℝ) (γ : ℝ → M),
      a < 0 ∧ 0 < b ∧ γ 0 = p ∧ γ a ≠ γ b ∧
      IsC11AdmissibleCurveOn I Δ γ a b ∧
      0 < c11Length I Δ g γ a b ∧
      c11Length I Δ g γ a b = c11EDist I Δ g (γ a) (γ b) ∧
      ∀ (a' b' : ℝ) (κ : ℝ → M),
        IsC11AdmissibleCurveJoining I Δ κ a' b' (γ a) (γ b) →
        c11Length I Δ g γ a b ≤ c11Length I Δ g κ a' b' := by
  obtain ⟨W, f, Y, hW_open, hpW, hf_cd, hY_cont, hY_mem, hcal_le, hcal_Y⟩ :=
    exists_local_calibration hm hg p
  obtain ⟨V₁, _hV₁_open, hpV₁, _, rBar₁, hrBar₁_pos, hball_W⟩ :=
    exists_open_c11Ball_subset hg p hW_open hpW
  obtain ⟨V₂, _hV₂_open, hpV₂, _, r₀, hr₀_pos, hcurve⟩ :=
    exists_integral_curve_on_open p hW_open hpW hY_cont
  let r : ℝ := min rBar₁ r₀ / 2
  have hr_pos : 0 < r := by positivity
  have hr_r₀ : r < r₀ := by dsimp only [r]; linarith [min_le_right rBar₁ r₀]
  have hr_rBar₁ : r < rBar₁ := by dsimp only [r]; linarith [min_le_left rBar₁ r₀]
  obtain ⟨γ, hγ_0, hγ_W, hγ_ac, hγ_vel⟩ := hcurve p hpV₂ r hr_pos hr_r₀
  let a : ℝ := -(r / 2)
  let b : ℝ := r / 2
  have hadm := integral_curve_admissible_and_length (Δ := Δ) (g := g) (a' := a) (b' := b) hY_mem
    (fun x hx hYx ↦ (hcal_Y x hx hYx).2) (by dsimp only [a, b]; linarith)
    (Icc_subset_Icc (by dsimp only [a]; linarith) (by dsimp only [b]; linarith))
    hγ_W hγ_ac hγ_vel
  have hadm_r := integral_curve_admissible_and_length (Δ := Δ) (g := g) (a' := 0) (b' := b) hY_mem
    (fun x hx hYx ↦ (hcal_Y x hx hYx).2) (by dsimp only [b]; linarith)
    (Icc_subset_Icc (by linarith) (by dsimp only [b]; linarith))
    hγ_W hγ_ac hγ_vel
  have hadm_l := integral_curve_admissible_and_length (Δ := Δ) (g := g) (a' := a) (b' := 0) hY_mem
    (fun x hx hYx ↦ (hcal_Y x hx hYx).2) (by dsimp only [a]; linarith)
    (Icc_subset_Icc (by dsimp only [a]; linarith) (by linarith))
    hγ_W hγ_ac hγ_vel
  have hcal_lb := calibrated_curve_lower_bound hW_open hf_cd hcal_le
    (fun x hx ↦ (hcal_Y x hx (hY_mem x hx)).1) (a₀ := a) (b₀ := b)
    (by dsimp only [a, b]; linarith)
    (Icc_subset_Icc (by dsimp only [a]; linarith) (by dsimp only [b]; linarith))
    hγ_W hγ_ac hγ_vel rfl rfl
  have hba_eq : b - a = r := by dsimp only [a, b]; ring
  have hne : γ a ≠ γ b := by
    intro h_eq
    have h0 := hcal_lb.1
    rw [h_eq, sub_self, hba_eq] at h0
    linarith
  have hlen_eq : c11Length I Δ g γ a b = ENNReal.ofReal r := by rw [hadm.2, hba_eq]
  have hlen_pos : 0 < c11Length I Δ g γ a b := by
    rw [hlen_eq]; exact ENNReal.ofReal_pos.mpr hr_pos
  have hmin : ∀ (a' b' : ℝ) (κ : ℝ → M),
      IsC11AdmissibleCurveJoining I Δ κ a' b' (γ a) (γ b) →
      c11Length I Δ g γ a b ≤ c11Length I Δ g κ a' b' := by
    intro a' b' κ hjoin
    rw [hlen_eq]
    obtain ⟨hκ, ha', hb'⟩ := isC11AdmissibleCurveJoining_iff.mp hjoin
    by_cases hmaps : MapsTo κ (Icc a' b') (c11Ball I Δ g p (2 * rBar₁))
    · have hlen := hcal_lb.2 hjoin (hmaps.mono_right (hball_W p hpV₁))
      rwa [hba_eq] at hlen
    · simp only [MapsTo, not_forall] at hmaps
      obtain ⟨t₀, ht₀_mem, ht₀_out⟩ := hmaps
      rw [mem_c11Ball, not_lt] at ht₀_out
      have hqb_ball : c11EDist I Δ g p (γ b) < ENNReal.ofReal rBar₁ := by
        calc c11EDist I Δ g p (γ b)
            ≤ c11Length I Δ g γ 0 b :=
              c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
                ⟨hadm_r.1, hγ_0, rfl⟩)
          _ = ENNReal.ofReal (r / 2) := by
              rw [hadm_r.2]; dsimp only [b]; ring_nf
          _ < ENNReal.ofReal rBar₁ :=
              (ENNReal.ofReal_lt_ofReal_iff hrBar₁_pos).mpr (by linarith)
      have hqa_ball : c11EDist I Δ g p (γ a) < ENNReal.ofReal rBar₁ := by
        calc c11EDist I Δ g p (γ a)
            ≤ c11Length I Δ g (curveReverse γ a 0) a 0 :=
              c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
                ⟨hadm_l.1.reverse, by rw [curveReverse_left, hγ_0], by rw [curveReverse_right]⟩)
          _ = c11Length I Δ g γ a 0 := c11Length_curveReverse hadm_l.1
          _ = ENNReal.ofReal (r / 2) := by
              rw [hadm_l.2]; dsimp only [a]; ring_nf
          _ < ENNReal.ofReal rBar₁ :=
              (ENNReal.ofReal_lt_ofReal_iff hrBar₁_pos).mpr (by linarith)
      have htri_l : ENNReal.ofReal (2 * rBar₁) ≤
          ENNReal.ofReal rBar₁ + c11Length I Δ g κ a' t₀ :=
        ht₀_out.trans ((c11EDist_triangle Δ g p (γ a) (κ t₀)).trans (add_le_add hqa_ball.le
          (c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
            ⟨hκ.mono ht₀_mem.1 (Icc_subset_Icc_right ht₀_mem.2), ha', rfl⟩))))
      have htri_r : ENNReal.ofReal (2 * rBar₁) ≤
          ENNReal.ofReal rBar₁ + c11Length I Δ g κ t₀ b' :=
        ht₀_out.trans ((c11EDist_triangle Δ g p (γ b) (κ t₀)).trans (by
          rw [c11EDist_comm Δ g (γ b) (κ t₀)]
          exact add_le_add hqb_ball.le (c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr
            ⟨hκ.mono ht₀_mem.2 (Icc_subset_Icc_left ht₀_mem.1), rfl, hb'⟩))))
      have h2r : ENNReal.ofReal (2 * rBar₁) = ENNReal.ofReal rBar₁ + ENNReal.ofReal rBar₁ := by
        rw [two_mul, ENNReal.ofReal_add hrBar₁_pos.le hrBar₁_pos.le]
      have hl : ENNReal.ofReal rBar₁ ≤ c11Length I Δ g κ a' t₀ :=
        ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_l)
      have hr_l : ENNReal.ofReal rBar₁ ≤ c11Length I Δ g κ t₀ b' :=
        ENNReal.add_le_add_iff_left (by simp) |>.mp (h2r ▸ htri_r)
      have hsum : ENNReal.ofReal (2 * rBar₁) ≤ c11Length I Δ g κ a' b' := by
        rw [c11Length_split (t := t₀) ht₀_mem, h2r]; exact add_le_add hl hr_l
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hsum
  have heq_edist : c11Length I Δ g γ a b = c11EDist I Δ g (γ a) (γ b) :=
    le_antisymm
      (le_c11EDist_of_forall_le fun a' b' κ hjoin ↦ hmin a' b' κ hjoin)
      (c11EDist_le_c11Length (isC11AdmissibleCurveJoining_iff.mpr ⟨hadm.1, rfl, rfl⟩))
  exact ⟨a, b, γ, by dsimp only [a]; linarith, by dsimp only [b]; linarith,
    hγ_0, hne, hadm.1, hlen_pos, heq_edist, hmin⟩

end C11SmallBallDiameter

end Papers.arxiv_2505_02790
