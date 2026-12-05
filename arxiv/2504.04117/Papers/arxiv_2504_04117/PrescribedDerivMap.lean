module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2504_04117.CompactPurelyUnrectifiable

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Papers.arxiv_2504_04117.Appendix

/-!
# Prescribed-Derivative Lipschitz Mappings around Compact Purely Unrectifiable Sets

This file formalizes Lemma 4.4 of Michael
Dymond and Olga Maleva, *Extreme non-differentiability of typical Lipschitz mappings*
(`arXiv:2504.04117v1`): given a compact purely `1`-unrectifiable subset `E` of an open set `U` in a
finite-dimensional real normed space `X`, `θ > 0`, and a bounded linear operator `T : X →L[ℝ] Y`,
there exist a globally `(cylConstant T + θ)`-Lipschitz mapping `g : X → Y` valued in
`LinearMap.range T.toLinearMap` with `tsupport g ⊆ U` and `‖g x‖ ≤ θ`, and an open set `H` with
`E ⊆ H ⊆ closure H ⊆ U` on which `‖fderiv ℝ g x - T‖ ≤ θ` almost everywhere.

## Main declarations

- `exists_pu_mapping_with_prescribed_derivative`: construction of a globally Lipschitz
  mapping with prescribed approximate derivative `T` near a compact purely `1`-unrectifiable set `E`
  and global Lipschitz constant bounded by `cylConstant T + θ`.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{lemma:pu_mapping_with_prescribed_derivative}`:
    `exists_pu_mapping_with_prescribed_derivative` (establishing global Lipschitz continuity on
    `X` directly from the uniform summability bound in step (B) rather than appealing to boundary
    local finiteness of `(φ_k^{(i)})` at `frontier U_{i-1}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04117

section PrescribedDerivHelpers

private lemma exists_sphere_norm_attaining {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : StrongDual ℝ X} (hP : P ≠ 0) : ∃ v : X, ‖v‖ = 1 ∧ P v = ‖P‖ := by
  have hne0 : ∃ x₀ : X, x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hP (ContinuousLinearMap.ext fun x ↦ by simp [h x])
  obtain ⟨x₀, hx₀⟩ := hne0
  have : Nontrivial X := ⟨⟨x₀, 0, hx₀⟩⟩
  obtain ⟨v, hv_sph, hv_max⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) P.continuous.continuousOn
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_sph
  refine ⟨v, hv_norm, le_antisymm ((le_abs_self _).trans
      ((P.le_opNorm v).trans_eq (by rw [hv_norm, mul_one])))
    (ContinuousLinearMap.opNorm_le_bound P ?_ fun x ↦ ?_)⟩
  · have hm : ‖x₀‖⁻¹ • x₀ ∈ Metric.sphere (0 : X) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have h1 : P (‖x₀‖⁻¹ • x₀) ≤ P v := hv_max hm
    have h2 : P (-(‖x₀‖⁻¹ • x₀)) ≤ P v := hv_max (by simpa [Metric.mem_sphere] using hm)
    rw [map_neg] at h2; linarith
  · by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have h1 : P (‖x‖⁻¹ • x) ≤ P v := hv_max hm
      have h2 : P (-(‖x‖⁻¹ • x)) ≤ P v := hv_max (by simpa [Metric.mem_sphere] using hm)
      rw [map_neg, map_smul, smul_eq_mul] at h2; rw [map_smul, smul_eq_mul] at h1
      have habs : |‖x‖⁻¹ * P x| ≤ P v := abs_le.mpr ⟨by linarith, h1⟩
      rw [abs_mul, abs_inv, abs_of_pos hx_pos, inv_mul_le_iff₀ hx_pos] at habs
      rwa [Real.norm_eq_abs, mul_comm]

private lemma coneCurveLengthSup_mono_left {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    {G₁ G₂ : Set X} (hG : G₁ ⊆ G₂) (P : StrongDual ℝ X) (α : ℝ) :
    coneCurveLengthSup G₁ P α ≤ coneCurveLengthSup G₂ P α :=
  coneCurveLengthSup_le_iff.mpr fun _γ hlip hcone ↦
    (measure_mono (inter_subset_inter_left _ hG)).trans (le_coneCurveLengthSup hlip hcone)

private lemma hasFDerivAt_zero_of_notMem_tsupport {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {x : X} (hx : x ∉ tsupport g) : HasFDerivAt g (0 : X →L[ℝ] Y) x :=
  (hasFDerivAt_const (0 : Y) x).congr_of_eventuallyEq <|
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun _ hz ↦
      image_eq_zero_of_notMem_tsupport hz

private lemma norm_fderiv_sub_le_of_local_ball {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {L : X →L[ℝ] Y} {x : X} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hg_diff : DifferentiableAt ℝ g x)
    (hbound : ∀ z ∈ Metric.ball (0 : X) r, ‖g (x + z) - g x - L z‖ ≤ C * ‖z‖) :
    ‖fderiv ℝ g x - L‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hline : HasDerivAt (fun t : ℝ ↦ g (x + t • v) - L (t • v)) (fderiv ℝ g x v - L v) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hg_diff.hasFDerivAt
      have h1 : HasDerivAt (g ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ g x v) (0 : ℝ) := by
        simpa using hg'.comp_hasDerivAt (0 : ℝ) hadd
      exact h1.sub (by
        rw [show (fun t : ℝ ↦ L (t • v)) = fun t : ℝ ↦ t • L v from funext fun t ↦ L.map_smul t v]
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (L v))
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • ((g (x + t • v) - L (t • v)) - g x))
        (𝓝[>] 0) (𝓝 (fderiv ℝ g x v - L v)) := by
      have ht := hline.tendsto_slope_zero
      simp only [zero_add, zero_smul, L.map_zero, sub_zero, add_zero] at ht
      exact ht.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt (mem_Ioi.mp h))
    refine le_of_tendsto htend.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hv_pos)] with t ht
    have hb := hbound (t • v) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (lt_div_iff₀ hv_pos).mp ht.2)
    rw [L.map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1, sub_right_comm]
    exact (mul_le_mul_of_nonneg_left (by simpa [L.map_smul] using hb)
      (inv_nonneg.mpr ht.1.le)).trans_eq (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]; field_simp [ht.1.ne'])

private lemma summable_half_pow_add (m : ℕ) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m)) :=
  ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp_injective
    (add_left_injective m)).congr fun k ↦ by simp [Function.comp_apply]

private lemma tsum_half_pow_add (m : ℕ) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m) = (2 : ℝ)⁻¹ ^ m * 2 := by
  have h0 : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)]; norm_num
  rw [show (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + m)) = fun k ↦ (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ k from
    funext fun k ↦ by rw [add_comm k m, pow_add], tsum_mul_left, h0]

private lemma ae_differentiableAt_of_lipschitzWith_mem_submodule {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Submodule ℝ Y} [FiniteDimensional ℝ W]
    {g : X → Y} {K : ℝ≥0} (hg_lip : LipschitzWith K g) (hg_mem : ∀ x, g x ∈ W) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  let gW : X → W := fun x ↦ ⟨g x, hg_mem x⟩
  have hgW_lip : LipschitzWith K gW := LipschitzWith.of_dist_le_mul fun x y ↦ hg_lip.dist_le_mul x y
  filter_upwards [hgW_lip.ae_differentiableAt (μ := μ)] with x hx
  exact W.subtypeL.differentiableAt.comp x hx

private lemma summable_level_err {Lφ : ℕ → ℝ≥0} {ε : ℕ → ℝ}
    (hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ))
    (hε_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k))) (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun k ↦ (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * a) ∧
      ∑' k, (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * a ≤
        2 * a * ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k) := by
  have hle : ∀ k, (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * a ≤
      2 * a * (ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) := fun k ↦ by
    have h1m_pos : 0 < 1 - ε k := by linarith [(hε_mem k).2]
    have hεL : 0 ≤ ε k * (Lφ k : ℝ) := mul_nonneg (hε_mem k).1.le (Lφ k).coe_nonneg
    have h1 : ε k * (Lφ k : ℝ) ≤ 2 * (ε k * (Lφ k : ℝ)) / (1 - ε k) :=
      (le_div_self hεL h1m_pos (by linarith [(hε_mem k).1])).trans
        (div_le_div_of_nonneg_right (by linarith) h1m_pos.le)
    have h2 : 2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ) ≤
        2 * (ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) := by
      simp only [div_eq_mul_inv] at h1 ⊢; linarith
    exact (mul_le_mul_of_nonneg_right h2 ha).trans_eq (by ring)
  have hsumm_lhs : Summable (fun k ↦ (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * a) :=
    (hε_summ.mul_left (2 * a)).of_nonneg_of_le (fun k ↦ by
      have h1m : 0 < 1 - ε k := by linarith [(hε_mem k).2]
      have hεk := (hε_mem k).1.le; positivity) hle
  exact ⟨hsumm_lhs, (hsumm_lhs.tsum_le_tsum hle (hε_summ.mul_left (2 * a))).trans_eq tsum_mul_left⟩

private lemma exists_pu_level_step {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {E V : Set X} (hEV : E ⊆ V) (hE_comp : IsCompact E)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) (hV_open : IsOpen V)
    {P : StrongDual ℝ X} (hP : P ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∃ (φ : ℕ → X → ℝ) (Lφ : ℕ → ℝ≥0) (ε : ℕ → ℝ) (G : ℕ → Set X) (g : ℕ → X → ℝ)
      (K : ℕ) (U : Set X),
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ k)) ∧ (∀ k, LipschitzWith (Lφ k) (φ k)) ∧
      (∀ k x, 0 ≤ φ k x) ∧ (∀ k, tsupport (φ k) ⊆ V) ∧
      (∀ x ∈ V, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite) ∧
      (∀ x ∈ V, ∑' k, φ k x = 1) ∧ (∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ)) ∧
      Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) ∧
      (∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k) ≤ B) ∧
      (∀ k, IsOpen (G k) ∧ E ⊆ G k ∧ G k ⊆ V) ∧ (∀ k x, 0 ≤ g k x ∧ g k x ≤ ‖P‖ * ε k) ∧
      (∀ k, LipschitzWith ⟨3 * ‖P‖, by positivity⟩ (g k)) ∧
      (∀ k x w, ∃ lam ∈ Icc (0 : ℝ) 1,
        |g k (x + w) - g k x - lam * P w| ≤ (2 * ε k * ‖P‖ / (1 - ε k)) * ‖w‖ ∧
        (∀ r : ℝ, Metric.ball x r ⊆ G k → ‖w‖ < r → lam = 1)) ∧
      IsOpen U ∧ E ⊆ U ∧ closure U ⊆ V ∧ (∀ k ≤ K, closure U ⊆ G k) ∧
      (∀ k > K, Disjoint (tsupport (φ k)) U) ∧ μ (frontier U) = 0 := by
  obtain ⟨vP, hvP_norm, hPvP⟩ := exists_sphere_norm_attaining hP
  obtain ⟨φ, Lφ, hφ_smooth, hφ_lip, hφ_nonneg, hφ_supp, hφ_lf, hφ_sum⟩ :=
    exists_countable_smooth_lipschitz_partitionOfUnity hV_open
      (fun _ : PUnit ↦ hV_open) (fun _ hx ↦ mem_iUnion.mpr ⟨(), hx⟩)
  let ε : ℕ → ℝ := fun k ↦ min (1 / 4 : ℝ) (B / (2 ^ (k + 2) * (1 + (Lφ k : ℝ))))
  have hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ) := fun k ↦
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hterm_le : ∀ k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k) ≤ B * (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    have hden : 0 < 1 + (Lφ k : ℝ) := by positivity
    have hnum : ε k * (1 + (Lφ k : ℝ)) ≤ B / 2 ^ (k + 2) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans_eq (by field_simp)
    exact (div_le_div₀ (by positivity) hnum (by positivity)
      (by linarith [min_le_left (1 / 4 : ℝ) (B / (2 ^ (k + 2) * (1 + (Lφ k : ℝ))))]) :
        ε k * (1 + (Lφ k : ℝ)) / (1 - ε k) ≤ (B / 2 ^ (k + 2)) / (1 / 2 : ℝ)).trans_eq
      (by rw [pow_succ, inv_pow]; field_simp)
  have hgeom_summ := (summable_half_pow_add 1).mul_left B
  have hterm_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) :=
    hgeom_summ.of_nonneg_of_le (fun k ↦ div_nonneg (mul_nonneg (hε_mem k).1.le (by positivity))
      (sub_nonneg.mpr ((hε_mem k).2.le.trans (by norm_num)))) hterm_le
  have hterm_sum_le : ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k) ≤ B :=
    (hterm_summ.tsum_le_tsum hterm_le hgeom_summ).trans_eq
      (by rw [tsum_mul_left, tsum_half_pow_add 1]; norm_num)
  have hG_ex : ∀ k : ℕ, ∃ Gk : Set X,
      IsOpen Gk ∧ E ⊆ Gk ∧ Gk ⊆ V ∧ coneCurveLengthSup Gk P (ε k) ≤ ENNReal.ofReal (ε k) :=
    fun k ↦ by
      obtain ⟨G₀, hG₀_open, hEG₀, hG₀_sup⟩ :=
        exists_open_compact_pu_coneCurveLengthSup_le' hE_comp hE_pu hP (hε_mem k).1
      exact ⟨G₀ ∩ V, hG₀_open.inter hV_open, subset_inter hEG₀ hEV, inter_subset_right,
        (coneCurveLengthSup_mono_left inter_subset_left P (ε k)).trans hG₀_sup⟩
  choose G hG_open hEG hGV hG_sup using hG_ex
  have hg_ex : ∀ k : ℕ, ∃ gk : X → ℝ, (∀ x, 0 ≤ gk x ∧ gk x ≤ ‖P‖ * ε k) ∧
      LipschitzWith ⟨3 * ‖P‖, by positivity⟩ gk ∧
      (∀ x w, ∃ lam ∈ Icc (0 : ℝ) 1,
        |gk (x + w) - gk x - lam * P w| ≤ (2 * ε k * ‖P‖ / (1 - ε k)) * ‖w‖ ∧
        (∀ r : ℝ, Metric.ball x r ⊆ G k → ‖w‖ < r → lam = 1)) := fun k ↦ by
    obtain ⟨gk, hgk_bd, _, hgk_dec, hgk_lip⟩ := exists_one_direction_steep_function (G k) P vP
      hvP_norm hPvP ⟨(hε_mem k).1, (hε_mem k).2.trans (by norm_num)⟩
      (lt_of_le_of_lt (hG_sup k) ENNReal.ofReal_lt_top)
    have hεq : ε k ≤ 1 / 4 := min_le_left _ _
    have h1m : 0 < 1 - ε k := by linarith
    have hdiv : 2 * ε k / (1 - ε k) ≤ 2 := (div_le_iff₀ h1m).mpr (by linarith)
    refine ⟨gk, fun x ↦ ⟨(hgk_bd x).1, (hgk_bd x).2.trans (mul_le_mul_of_nonneg_left (by
      simpa [ENNReal.toReal_ofReal (hε_mem k).1.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG_sup k)) (norm_nonneg P))⟩,
      hgk_lip.weaken (mul_le_mul_of_nonneg_right (by change 1 + 2 * ε k / (1 - ε k) ≤ 3; linarith)
        (norm_nonneg P)), fun x w ↦ ?_⟩
    obtain ⟨lam, hl_mem, hl_est, hl_one⟩ := hgk_dec x w
    refine ⟨lam, hl_mem, by simpa [sub_sub] using hl_est, fun r hr hw ↦ hl_one (Or.inr ⟨hP, ?_⟩)⟩
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg w) hw
    have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP
    exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr_pos) (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hvP_norm, mul_one,
        Real.norm_eq_abs, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos]
      exact (P.le_opNorm w).trans_lt ((mul_lt_mul_of_pos_left hw hP_pos).trans_eq
        (mul_comm _ _)))).trans hr
  choose g hg_bd hg_lip hg_dec using hg_ex
  obtain ⟨K, U, hU_open, hEU, hclU_V, hclU_G, hdisj, hfront⟩ :=
    exists_isOpen_closure_subset_inter_disjoint_tsupport_measure_frontier_zero
      (μ := μ) hEV hE_comp hV_open (fun k ↦ ⟨hG_open k, hEG k⟩) hφ_lf
  exact ⟨φ, Lφ, ε, G, g, K, U, hφ_smooth, hφ_lip, hφ_nonneg, fun k ↦ (hφ_supp k).2.1,
    hφ_lf, hφ_sum, hε_mem, hterm_summ, hterm_sum_le,
    fun k ↦ ⟨hG_open k, hEG k, hGV k⟩, hg_bd, hg_lip, hg_dec,
    hU_open, hEU, hclU_V, hclU_G, hdisj, hfront⟩

private lemma exists_pu_level_family {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    {E U₀ : Set X} (hEU₀ : E ⊆ U₀) (hE_comp : IsCompact E)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) (hU₀_open : IsOpen U₀)
    (hU₀_front : μ (frontier U₀) = 0)
    (l : ℕ) (P : Fin l → StrongDual ℝ X) (hP : ∀ i, P i ≠ 0) (B : Fin l → ℝ) (hB : ∀ i, 0 < B i) :
    ∀ n (hn : n ≤ l), ∃ (U : ℕ → Set X) (φ : ℕ → ℕ → X → ℝ) (Lφ : ℕ → ℕ → ℝ≥0)
      (ε : ℕ → ℕ → ℝ) (G : ℕ → ℕ → Set X) (g : ℕ → ℕ → X → ℝ) (K : ℕ → ℕ),
      U 0 = U₀ ∧ (∀ i ≤ n, IsOpen (U i) ∧ E ⊆ U i ∧ μ (frontier (U i)) = 0) ∧
      (∀ i < n, closure (U (i + 1)) ⊆ U i) ∧
      (∀ i (hi : i < n),
        (∀ k, ContDiff ℝ (⊤ : ℕ∞) (φ i k)) ∧ (∀ k, LipschitzWith (Lφ i k) (φ i k)) ∧
        (∀ k x, 0 ≤ φ i k x) ∧ (∀ k, tsupport (φ i k) ⊆ U i) ∧
        (∀ x ∈ U i, ∃ N ∈ 𝓝 x, {k | (tsupport (φ i k) ∩ N).Nonempty}.Finite) ∧
        (∀ x ∈ U i, ∑' k, φ i k x = 1) ∧ (∀ k, ε i k ∈ Ioo 0 (1 / 2 : ℝ)) ∧
        Summable (fun k ↦ ε i k * (1 + (Lφ i k : ℝ)) / (1 - ε i k)) ∧
        (∑' k, ε i k * (1 + (Lφ i k : ℝ)) / (1 - ε i k) ≤ B ⟨i, hi.trans_le hn⟩) ∧
        (∀ k, IsOpen (G i k) ∧ E ⊆ G i k ∧ G i k ⊆ U i) ∧
        (∀ k x, 0 ≤ g i k x ∧ g i k x ≤ ‖P ⟨i, hi.trans_le hn⟩‖ * ε i k) ∧
        (∀ k, LipschitzWith ⟨3 * ‖P ⟨i, hi.trans_le hn⟩‖, by positivity⟩ (g i k)) ∧
        (∀ k x w, ∃ lam ∈ Icc (0 : ℝ) 1,
          |g i k (x + w) - g i k x - lam * P ⟨i, hi.trans_le hn⟩ w| ≤
            (2 * ε i k * ‖P ⟨i, hi.trans_le hn⟩‖ / (1 - ε i k)) * ‖w‖ ∧
          (∀ r : ℝ, Metric.ball x r ⊆ G i k → ‖w‖ < r → lam = 1)) ∧
        (∀ k ≤ K i, closure (U (i + 1)) ⊆ G i k) ∧
        (∀ k > K i, Disjoint (tsupport (φ i k)) (U (i + 1)))) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨fun _ ↦ U₀, fun _ _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ ∅,
      fun _ _ _ ↦ 0, fun _ ↦ 0, rfl, fun i hi ↦ (Nat.le_zero.mp hi) ▸
        ⟨hU₀_open, hEU₀, hU₀_front⟩, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    intro hm
    obtain ⟨U, φ, Lφ, ε, G, g, K, hU0, hU_prop, hU_nest, hlevel⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨φm, Lφm, εm, Gm, gm, Km, Um1, hφ_cd, hφ_lip, hφ_nn, hφ_ts, hφ_lf, hφ_sum,
        hε_mem, hε_summ, hε_sum_le, hG_prop, hg_bd, hg_lip, hg_dec,
        hUm1_open, hEUm1, hclUm1, hcl_G, hdisj, hfront⟩ :=
      exists_pu_level_step (μ := μ) (hU_prop m le_rfl).2.1 hE_comp hE_pu (hU_prop m le_rfl).1
        (hP ⟨m, hm⟩) (hB ⟨m, hm⟩)
    classical
    refine ⟨Function.update U (m + 1) Um1, Function.update φ m φm, Function.update Lφ m Lφm,
      Function.update ε m εm, Function.update G m Gm, Function.update g m gm,
      Function.update K m Km,
      by simp only [Function.update_of_ne (Nat.zero_ne_add_one m)]; exact hU0,
      fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · simp only [Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact hU_prop i (Nat.lt_succ_iff.mp hlt)
      · simp only [Function.update_self]; exact ⟨hUm1_open, hEUm1, hfront⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [Function.update_of_ne (by omega : i + 1 ≠ m + 1),
          Function.update_of_ne (by omega : i ≠ m + 1)]; exact hU_nest i hlt
      · simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]
        exact hclUm1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [Function.update_of_ne (Nat.ne_of_lt hlt),
          Function.update_of_ne (by omega : i + 1 ≠ m + 1),
          Function.update_of_ne (by omega : i ≠ m + 1)]; exact hlevel i hlt
      · simp only [Function.update_self, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]
        exact ⟨hφ_cd, hφ_lip, hφ_nn, hφ_ts, hφ_lf, hφ_sum, hε_mem, hε_summ, hε_sum_le,
          hG_prop, hg_bd, hg_lip, hg_dec, hcl_G, hdisj⟩

private lemma summable_of_locally_finite_tsupport {X : Type*} [TopologicalSpace X]
    {U : Set X} {φ : ℕ → X → ℝ} (hφ_ts : ∀ k, tsupport (φ k) ⊆ U)
    (hφ_lf : ∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite)
    (f : ℕ → X → ℝ) (x : X) : ∃ I : Finset ℕ, ∀ k ∉ I, φ k x * f k x = 0 := by
  by_cases hxU : x ∈ U
  · obtain ⟨N, hN, hN_fin⟩ := hφ_lf x hxU
    refine ⟨hN_fin.toFinset, fun k hk ↦ ?_⟩
    have hk0 : φ k x = 0 := by
      by_contra hne
      exact hk (hN_fin.mem_toFinset.mpr ⟨x, subset_closure hne, mem_of_mem_nhds hN⟩)
    simp [hk0]
  · exact ⟨∅, fun k _ ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hφ_ts k hmem)]⟩

private lemma level_lipschitz {X : Type*} [NormedAddCommGroup X]
    {U : Set X} {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_lip : ∀ k, LipschitzWith (Lφ k) (φ k)) (hφ_nn : ∀ k x, 0 ≤ φ k x)
    (hφ_ts : ∀ k, tsupport (φ k) ⊆ U)
    (hφ_lf : ∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1) {ε : ℕ → ℝ} (hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ))
    (hε_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)))
    {g : ℕ → X → ℝ} {P_norm : ℝ} (hP_nonneg : 0 ≤ P_norm)
    (hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x ≤ P_norm * ε k)
    (hg_lip : ∀ k, LipschitzWith ⟨3 * P_norm, by positivity⟩ (g k)) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ ∑' k, φ k x * g k x) := by
  have hεL_summ : Summable (fun k ↦ (Lφ k : ℝ) * ε k) :=
    hε_summ.of_nonneg_of_le (fun k ↦ mul_nonneg (Lφ k).coe_nonneg (hε_mem k).1.le) fun k ↦
      (by nlinarith [(hε_mem k).1] : (Lφ k : ℝ) * ε k ≤ ε k * (1 + (Lφ k : ℝ))).trans
        (le_div_self (mul_nonneg (hε_mem k).1.le (by positivity))
          (by linarith [(hε_mem k).2]) (by linarith [(hε_mem k).1]))
  let C : ℝ := 3 * P_norm + P_norm * ∑' k, (Lφ k : ℝ) * ε k
  refine ⟨⟨C, add_nonneg (by positivity) (mul_nonneg hP_nonneg (tsum_nonneg fun k ↦
    mul_nonneg (Lφ k).coe_nonneg (hε_mem k).1.le))⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  obtain ⟨Ix, hIx⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf g x
  obtain ⟨Iy, hIy⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf g y
  let I : Finset ℕ := Ix ∪ Iy
  have hsum_φx_le : ∑ k ∈ I, φ k x ≤ 1 := by
    by_cases hxU : x ∈ U
    · obtain ⟨Ix0, hIx0⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf (fun _ _ ↦ 1) x
      rw [← hφ_sum x hxU]
      exact (summable_of_ne_finset_zero (s := Ix0) fun k hk ↦ by
        simpa using hIx0 k hk).sum_le_tsum I fun k _ ↦ hφ_nn k x
    · rw [Finset.sum_eq_zero fun k _ ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hφ_ts k hm)]
      exact zero_le_one
  rw [tsum_eq_sum fun k hk ↦ hIx k fun h ↦ hk (Finset.mem_union_left Iy h),
    tsum_eq_sum fun k hk ↦ hIy k fun h ↦ hk (Finset.mem_union_right Ix h), ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ I, (φ k x * g k x - φ k y * g k y)|
        ≤ ∑ k ∈ I, |φ k x * g k x - φ k y * g k y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ I, (3 * P_norm * φ k x + P_norm * ((Lφ k : ℝ) * ε k)) * dist x y :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [show φ k x * g k x - φ k y * g k y =
            φ k x * (g k x - g k y) + (φ k x - φ k y) * g k y by ring]
          have hdg : |g k x - g k y| ≤ 3 * P_norm * dist x y := by
            have h := (hg_lip k).dist_le_mul x y
            rw [Real.dist_eq] at h; exact h
          have hdφ : |φ k x - φ k y| ≤ (Lφ k : ℝ) * dist x y := by
            simpa [Real.dist_eq] using (hφ_lip k).dist_le_mul x y
          have h1 : |φ k x * (g k x - g k y)| ≤ 3 * P_norm * φ k x * dist x y := by
            rw [abs_mul, abs_of_nonneg (hφ_nn k x)]
            exact (mul_le_mul_of_nonneg_left hdg (hφ_nn k x)).trans_eq (by ring)
          have h2 : |(φ k x - φ k y) * g k y| ≤ P_norm * ((Lφ k : ℝ) * ε k) * dist x y := by
            rw [abs_mul, abs_of_nonneg (hg_bd k y).1]
            exact (mul_le_mul hdφ (hg_bd k y).2 (hg_bd k y).1
              (mul_nonneg (Lφ k).coe_nonneg dist_nonneg)).trans_eq (by ring)
          exact (abs_add_le _ _).trans (by linarith)
    _ = (3 * P_norm * (∑ k ∈ I, φ k x) + P_norm * (∑ k ∈ I, (Lφ k : ℝ) * ε k)) * dist x y := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (3 * P_norm * 1 + P_norm * (∑' k, (Lφ k : ℝ) * ε k)) * dist x y := by
        gcongr; exact hεL_summ.sum_le_tsum I fun k _ ↦ mul_nonneg (Lφ k).coe_nonneg (hε_mem k).1.le
    _ = C * dist x y := by simp [C]

private lemma sum_partition_approx_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0} {ε : ℕ → ℝ} {g : ℕ → X → ℝ} {P : StrongDual ℝ X}
    (hφ_lip : ∀ k, LipschitzWith (Lφ k) (φ k)) (hφ_nn : ∀ k x, 0 ≤ φ k x)
    (hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ))
    (hε_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)))
    (hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x ≤ ‖P‖ * ε k) {x z : X} {I : Finset ℕ}
    (hφ_le1 : ∀ k, φ k x ≤ 1) {lam_k : ℕ → ℝ} (hlam_est : ∀ k ∈ I,
      |g k (x + z) - g k x - lam_k k * P z| ≤ (2 * ε k * ‖P‖ / (1 - ε k)) * ‖z‖) :
    |(∑ k ∈ I, φ k (x + z) * g k (x + z)) - (∑ k ∈ I, φ k x * g k x) -
        (∑ k ∈ I, φ k x * (lam_k k * P z))| ≤
      (2 * ‖P‖ * ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) * ‖z‖ := by
  obtain ⟨hsumm_lhs, hsum_bd⟩ := summable_level_err hε_mem hε_summ ‖P‖ (norm_nonneg P)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ I, ((φ k (x + z) * g k (x + z) - φ k x * g k x) - φ k x * (lam_k k * P z))|
        ≤ ∑ k ∈ I, |(φ k (x + z) * g k (x + z) - φ k x * g k x) - φ k x * (lam_k k * P z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ k ∈ I, (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * ‖P‖) * ‖z‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [show (φ k (x + z) * g k (x + z) - φ k x * g k x) - φ k x * (lam_k k * P z) =
          φ k x * (g k (x + z) - g k x - lam_k k * P z) + g k (x + z) * (φ k (x + z) - φ k x)
          by ring]
        have h1 : |φ k x * (g k (x + z) - g k x - lam_k k * P z)| ≤
            (2 * ε k / (1 - ε k)) * ‖P‖ * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg (hφ_nn k x)]
          exact (mul_le_mul (hφ_le1 k) (hlam_est k hk) (abs_nonneg _) zero_le_one).trans_eq
            (by ring)
        have hdφ : |φ k (x + z) - φ k x| ≤ (Lφ k : ℝ) * ‖z‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using (hφ_lip k).dist_le_mul (x + z) x
        have h2 : |g k (x + z) * (φ k (x + z) - φ k x)| ≤ (ε k * (Lφ k : ℝ)) * ‖P‖ * ‖z‖ := by
          rw [abs_mul, abs_of_nonneg (hg_bd k (x + z)).1]
          exact (mul_le_mul (hg_bd k (x + z)).2 hdφ (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (hε_mem k).1.le)).trans_eq (by ring)
        exact (abs_add_le _ _).trans (by linarith)
    _ ≤ (∑' k, (2 * ε k / (1 - ε k) + ε k * (Lφ k : ℝ)) * ‖P‖) * ‖z‖ := by
        gcongr; refine hsumm_lhs.sum_le_tsum I fun k _ ↦ ?_
        have h1m : 0 < 1 - ε k := by linarith [(hε_mem k).2]
        have hεk := (hε_mem k).1.le; positivity
    _ ≤ (2 * ‖P‖ * ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) * ‖z‖ := by gcongr

private lemma level_approx_of_mem_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U Unext : Set X} {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_lip : ∀ k, LipschitzWith (Lφ k) (φ k)) (hφ_nn : ∀ k x, 0 ≤ φ k x)
    (hφ_ts : ∀ k, tsupport (φ k) ⊆ U)
    (hφ_lf : ∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1) {ε : ℕ → ℝ} (hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ))
    (hε_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)))
    {G : ℕ → Set X} {g : ℕ → X → ℝ} {K : ℕ} {P : StrongDual ℝ X}
    (hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x ≤ ‖P‖ * ε k) (hg_dec : ∀ k x w, ∃ lam ∈ Icc (0 : ℝ) 1,
      |g k (x + w) - g k x - lam * P w| ≤ (2 * ε k * ‖P‖ / (1 - ε k)) * ‖w‖ ∧
      (∀ r : ℝ, Metric.ball x r ⊆ G k → ‖w‖ < r → lam = 1))
    (hcl_G : ∀ k ≤ K, closure Unext ⊆ G k) (hdisj : ∀ k > K, Disjoint (tsupport (φ k)) Unext)
    (hUnext_sub : Unext ⊆ U) {x z : X} {r : ℝ} (hr : Metric.ball x r ⊆ Unext)
    (hz : z ∈ Metric.ball (0 : X) r) :
    |(∑' k, φ k (x + z) * g k (x + z)) - (∑' k, φ k x * g k x) - P z| ≤
      (2 * ‖P‖ * ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) * ‖z‖ := by
  have hz_lt : ‖z‖ < r := by simpa [mem_ball_zero_iff] using hz
  have hx_mem : x ∈ Unext := hr (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hz_lt))
  have hxz_mem : x + z ∈ Unext := hr (by simpa [Metric.mem_ball, dist_eq_norm] using hz_lt)
  have hvan : ∀ k > K, φ k x = 0 ∧ φ k (x + z) = 0 := fun k hk ↦
    ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ Set.disjoint_left.mp (hdisj k hk) hm hx_mem,
     image_eq_zero_of_notMem_tsupport fun hm ↦ Set.disjoint_left.mp (hdisj k hk) hm hxz_mem⟩
  let I : Finset ℕ := Finset.Iic K
  have hφ_one : ∑ k ∈ I, φ k x = 1 := (tsum_eq_sum fun k hk ↦
    (hvan k (not_le.mp (Finset.mem_Iic.not.mp hk))).1).symm.trans (hφ_sum x (hUnext_sub hx_mem))
  have hφ_le1 : ∀ k, φ k x ≤ 1 := fun k ↦ by
    obtain ⟨Ix, hIx⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf (fun _ _ ↦ 1) x
    rw [← hφ_sum x (hUnext_sub hx_mem)]
    exact (summable_of_ne_finset_zero (s := Ix) fun m hm ↦ by
      simpa using hIx m hm).le_tsum k fun m _ ↦ hφ_nn m x
  rw [tsum_eq_sum fun k hk ↦ by simp [(hvan k (not_le.mp (Finset.mem_Iic.not.mp hk))).2],
    tsum_eq_sum fun k hk ↦ by simp [(hvan k (not_le.mp (Finset.mem_Iic.not.mp hk))).1],
    show P z = ∑ k ∈ I, φ k x * (1 * P z) by
      simp_rw [one_mul]; rw [← Finset.sum_mul, hφ_one, one_mul]]
  exact sum_partition_approx_le hφ_lip hφ_nn hε_mem hε_summ hg_bd hφ_le1 fun k hk ↦ by
    obtain ⟨_, _, hle, hone⟩ := hg_dec k x z
    rwa [hone r (hr.trans (subset_closure.trans (hcl_G k (Finset.mem_Iic.mp hk)))) hz_lt] at hle

private lemma level_approx_of_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {φ : ℕ → X → ℝ} {Lφ : ℕ → ℝ≥0}
    (hφ_lip : ∀ k, LipschitzWith (Lφ k) (φ k)) (hφ_nn : ∀ k x, 0 ≤ φ k x)
    (hφ_ts : ∀ k, tsupport (φ k) ⊆ U)
    (hφ_lf : ∀ x ∈ U, ∃ N ∈ 𝓝 x, {k | (tsupport (φ k) ∩ N).Nonempty}.Finite)
    (hφ_sum : ∀ x ∈ U, ∑' k, φ k x = 1) {ε : ℕ → ℝ} (hε_mem : ∀ k, ε k ∈ Ioo 0 (1 / 2 : ℝ))
    (hε_summ : Summable (fun k ↦ ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)))
    {G : ℕ → Set X} {g : ℕ → X → ℝ} {P : StrongDual ℝ X}
    (hg_bd : ∀ k x, 0 ≤ g k x ∧ g k x ≤ ‖P‖ * ε k) (hg_dec : ∀ k x w, ∃ lam ∈ Icc (0 : ℝ) 1,
      |g k (x + w) - g k x - lam * P w| ≤ (2 * ε k * ‖P‖ / (1 - ε k)) * ‖w‖ ∧
      (∀ r : ℝ, Metric.ball x r ⊆ G k → ‖w‖ < r → lam = 1)) {x : X} (hxU : x ∈ U) (z : X) :
    ∃ lam ∈ Icc (0 : ℝ) 1,
      |(∑' k, φ k (x + z) * g k (x + z)) - (∑' k, φ k x * g k x) - lam * P z| ≤
        (2 * ‖P‖ * ∑' k, ε k * (1 + (Lφ k : ℝ)) / (1 - ε k)) * ‖z‖ := by
  choose lam_k hlam_mem hlam_est _ using fun k ↦ hg_dec k x z
  obtain ⟨Ix, hIx⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf (fun _ _ ↦ 1) x
  obtain ⟨I1, hI1⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf g x
  obtain ⟨I2, hI2⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf g (x + z)
  let I : Finset ℕ := Ix ∪ I1 ∪ I2
  have hφ_summ : Summable fun k ↦ φ k x :=
    summable_of_ne_finset_zero (s := Ix) fun k hk ↦ by simpa using hIx k hk
  have hφ_one : ∑ k ∈ I, φ k x = 1 := (tsum_eq_sum fun k hk ↦ by
    simpa using hIx k fun h ↦ hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))).symm.trans
      (hφ_sum x hxU)
  let lam : ℝ := ∑ k ∈ I, φ k x * lam_k k
  refine ⟨lam, ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hφ_nn k x) (hlam_mem k).1,
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hlam_mem k).2
      (hφ_nn k x)).trans_eq (by simpa using hφ_one)⟩, ?_⟩
  rw [tsum_eq_sum fun k hk ↦ hI2 k fun h ↦ hk (Finset.mem_union_right _ h),
    tsum_eq_sum fun k hk ↦ hI1 k fun h ↦ hk (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    show lam * P z = ∑ k ∈ I, φ k x * (lam_k k * P z) by
      dsimp [lam]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  exact sum_partition_approx_le hφ_lip hφ_nn hε_mem hε_summ hg_bd
    (fun k ↦ (hφ_sum x hxU) ▸ hφ_summ.le_tsum k fun m _ ↦ hφ_nn m x) fun k _ ↦ hlam_est k

end PrescribedDerivHelpers

section PrescribedDerivMapping

/-- Given a compact purely `1`-unrectifiable subset `E` of an open set `U` in a finite-dimensional
real normed space `X`, `θ > 0`, and `T : X →L[ℝ] Y`, there exist a Lipschitz mapping `g : X → Y`
valued in `LinearMap.range T.toLinearMap` and an open set `H` such that `tsupport g ⊆ U`,
`HasFDerivAt g 0 x` for `x ∉ U`, `‖g x‖ ≤ θ`, `E ⊆ H`, `closure H ⊆ U`, `g` is Fréchet
differentiable with `‖fderiv ℝ g x - T‖ ≤ θ` almost everywhere on `H`, and
`LipschitzWith (cylConstant T + θ) g`. -/
theorem exists_pu_mapping_with_prescribed_derivative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E U : Set X} (hEU : E ⊆ U) (hE_comp : IsCompact E)
    (hE_pu : MeasureTheory.PurelyUnrectifiable 1 E) (hU_open : IsOpen U)
    {θ : ℝ} (hθ : 0 < θ) (T : X →L[ℝ] Y) :
    ∃ (g : X → Y) (H : Set X),
      (∀ x, g x ∈ LinearMap.range T.toLinearMap) ∧
      LipschitzWith ⟨cylConstant T + θ, add_nonneg (cylConstant_nonneg T) hθ.le⟩ g ∧
      tsupport g ⊆ U ∧
      (∀ x ∉ U, HasFDerivAt g (0 : X →L[ℝ] Y) x) ∧
      (∀ x, ‖g x‖ ≤ θ) ∧
      IsOpen H ∧ E ⊆ H ∧ closure H ⊆ U ∧
      ∀ᵐ x ∂(μ.restrict H), DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x - T‖ ≤ θ := by
  by_cases hT0 : T = 0
  · subst hT0
    obtain ⟨U₀, hU₀_open, hEU₀, hclU₀, _⟩ :=
      exists_isOpen_closure_subset_measure_frontier_eq_zero (μ := μ) hEU hE_comp hU_open
    refine ⟨0, U₀, fun _ ↦ Submodule.zero_mem _, LipschitzWith.of_dist_le_mul fun _ _ ↦ by
      simp only [Pi.zero_apply, dist_self]; exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg,
      by simp, fun x _ ↦ hasFDerivAt_const (0 : Y) x, fun _ ↦ by simp [hθ.le], hU₀_open, hEU₀,
      hclU₀, Eventually.of_forall fun _ ↦ ⟨differentiableAt_const (0 : Y), by simp [hθ.le]⟩⟩
  let Z := LinearMap.range T.toLinearMap
  let l : ℕ := Module.finrank ℝ Z
  have hl_pos : 0 < l := by
    by_contra hl0; apply hT0; ext x
    simpa using ((Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hl0)) ▸
      ⟨x, rfl⟩ : T x ∈ (⊥ : Submodule ℝ Y))
  obtain ⟨b, hb_cyl⟩ := exists_basis_cylBasisVal_eq_cylConstant T
  let w : Fin l → Y := fun i ↦ (b i : Y)
  let Ti : Fin l → StrongDual ℝ X := fun i ↦ cylCoordFunc T b i
  have hT_eq : ∀ x : X, ∑ i : Fin l, Ti i x • w i = T x := fun x ↦ by
    have hlast := congrArg (fun L : X →L[ℝ] Y ↦ L x) (cylPartialSum_last T b hl_pos)
    rw [cylPartialSum_apply] at hlast
    have hfilt : Finset.univ.filter
        (· ≤ (⟨l - 1, Nat.sub_lt hl_pos Nat.one_pos⟩ : Fin l)) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
      exact Nat.le_sub_one_of_lt i.2
    rwa [hfilt] at hlast
  have hTi_ne : ∀ i : Fin l, Ti i ≠ 0 := fun i h0 ↦ by
    obtain ⟨xi, hxi⟩ := (b i).2
    have h1 : Ti i xi = 0 := by simp [h0]
    have h2 : Ti i xi = 1 := by
      change b.coord i ⟨T xi, ⟨xi, rfl⟩⟩ = 1
      rw [show (⟨T xi, ⟨xi, rfl⟩⟩ : Z) = b i from Subtype.ext hxi, b.coord_apply,
        b.repr_self, Finsupp.single_eq_same]
    linarith
  obtain ⟨U₀, hU₀_open, hEU₀, hclU₀, hU₀_front⟩ :=
    exists_isOpen_closure_subset_measure_frontier_eq_zero (μ := μ) hEU hE_comp hU_open
  obtain ⟨Useq, φ, Lφ, ε, G, gseq, K, hU0_eq, hU_prop, hU_nest, hlevel⟩ :=
    exists_pu_level_family hEU₀ hE_comp hE_pu hU₀_open hU₀_front l Ti hTi_ne
      (fun i ↦ θ / (4 * (l : ℝ) * (1 + ‖Ti i‖) * (1 + ‖w i‖))) (fun _ ↦ by positivity) l le_rfl
  have hU_sub : ∀ a b : ℕ, a ≤ b → b ≤ l → Useq b ⊆ Useq a := fun a b hab hbl ↦ by
    induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih =>
      exact (subset_closure.trans (hU_nest k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hbl))).trans
        (ih (Nat.le_of_succ_le hbl))
  let gLevel : Fin l → X → ℝ := fun i x ↦ ∑' k, φ i.1 k x * gseq i.1 k x
  let g : X → Y := fun x ↦ ∑ i : Fin l, gLevel i x • w i
  let H : Set X := Useq l
  have hg_mem_Z : ∀ x, g x ∈ Z := fun x ↦
    Submodule.sum_mem Z fun i _ ↦ Submodule.smul_mem Z _ (b i).2
  have hgLevel_bd : ∀ i : Fin l, ∀ x : X,
      0 ≤ gLevel i x ∧ gLevel i x ≤ ‖Ti i‖ * (∑' k, ε i.1 k) := fun i x ↦ by
    obtain ⟨_, _, hφ_nn, hφ_ts, hφ_lf, hφ_sum, hε_mem, hε_summ, _, _, hg_bd, _, _, _, _⟩ :=
      hlevel i.1 i.2
    have hε_summ' : Summable (ε i.1) := hε_summ.of_nonneg_of_le (fun k ↦ (hε_mem k).1.le)
      fun k ↦ (le_mul_of_one_le_right (hε_mem k).1.le (by linarith [(Lφ i.1 k).coe_nonneg])).trans
        (le_div_self (mul_nonneg (hε_mem k).1.le (by positivity))
          (by linarith [(hε_mem k).2]) (by linarith [(hε_mem k).1]))
    obtain ⟨I, hI⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf (gseq i.1) x
    rw [show gLevel i x = ∑ k ∈ I, φ i.1 k x * gseq i.1 k x from tsum_eq_sum hI]
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (hφ_nn k x) (hg_bd k x).1, ?_⟩
    have hφ_le1 : ∀ k, φ i.1 k x ≤ 1 := fun k ↦ by
      by_cases hxU : x ∈ Useq i.1
      · obtain ⟨Ix, hIx⟩ := summable_of_locally_finite_tsupport hφ_ts hφ_lf (fun _ _ ↦ 1) x
        rw [← hφ_sum x hxU]
        exact (summable_of_ne_finset_zero (s := Ix) fun m hm ↦ by
          simpa using hIx m hm).le_tsum k fun m _ ↦ hφ_nn m x
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hφ_ts k hm)]
    exact (Finset.sum_le_sum fun k _ ↦ mul_le_mul (hφ_le1 k) (hg_bd k x).2 (hg_bd k x).1
      zero_le_one).trans ((by simp_rw [one_mul]; rw [← Finset.mul_sum] :
        ∑ k ∈ I, 1 * (‖Ti i‖ * ε i.1 k) = ‖Ti i‖ * ∑ k ∈ I, ε i.1 k).trans_le
        (mul_le_mul_of_nonneg_left (hε_summ'.sum_le_tsum I fun k _ ↦ (hε_mem k).1.le)
          (norm_nonneg _)))
  have hB_err : ∀ i : Fin l,
      (2 * ‖Ti i‖ * ∑' k, ε i.1 k * (1 + (Lφ i.1 k : ℝ)) / (1 - ε i.1 k)) * ‖w i‖ ≤
        θ / (2 * (l : ℝ)) := fun i ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, hB_le, _, _, _, _, _, _⟩ := hlevel i.1 i.2
    have hnum_le : ‖Ti i‖ * ‖w i‖ ≤ (1 + ‖Ti i‖) * (1 + ‖w i‖) := by
      nlinarith [norm_nonneg (Ti i), norm_nonneg (w i)]
    calc
      (2 * ‖Ti i‖ * ∑' k, ε i.1 k * (1 + (Lφ i.1 k : ℝ)) / (1 - ε i.1 k)) * ‖w i‖
          ≤ (2 * ‖Ti i‖ * (θ / (4 * (l : ℝ) * (1 + ‖Ti i‖) * (1 + ‖w i‖)))) * ‖w i‖ := by gcongr
      _ = (‖Ti i‖ * ‖w i‖ / ((1 + ‖Ti i‖) * (1 + ‖w i‖))) * (θ / (2 * (l : ℝ))) := by
          field_simp; ring
      _ ≤ 1 * (θ / (2 * (l : ℝ))) := by gcongr; exact (div_le_one (by positivity)).mpr hnum_le
      _ = θ / (2 * (l : ℝ)) := one_mul _
  have hg_norm_le : ∀ x : X, ‖g x‖ ≤ θ := fun x ↦ by
    calc
      ‖g x‖ ≤ ∑ i : Fin l, ‖gLevel i x • w i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin l, θ / (2 * (l : ℝ)) := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨_, _, _, _, _, _, hε_mem, hε_summ, _, _, _, _, _, _, _⟩ := hlevel i.1 i.2
          have hε_le : ∀ k, ε i.1 k ≤ ε i.1 k * (1 + (Lφ i.1 k : ℝ)) / (1 - ε i.1 k) := fun k ↦
            (le_mul_of_one_le_right (hε_mem k).1.le (by linarith [(Lφ i.1 k).coe_nonneg])).trans
              (le_div_self (mul_nonneg (hε_mem k).1.le (by positivity))
                (by linarith [(hε_mem k).2] : 0 < 1 - ε i.1 k)
                (by linarith [(hε_mem k).1] : 1 - ε i.1 k ≤ 1))
          have hts := (hε_summ.of_nonneg_of_le (fun k ↦ (hε_mem k).1.le) hε_le).tsum_le_tsum
            hε_le hε_summ
          have hts_nn : 0 ≤ ∑' k, ε i.1 k * (1 + (Lφ i.1 k : ℝ)) / (1 - ε i.1 k) :=
            tsum_nonneg fun k ↦ div_nonneg (mul_nonneg (hε_mem k).1.le (by positivity))
              (by linarith [(hε_mem k).2] : 0 ≤ 1 - ε i.1 k)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgLevel_bd i x).1]
          have h2 : ‖Ti i‖ * ∑' k, ε i.1 k ≤
              2 * ‖Ti i‖ * ∑' k, ε i.1 k * (1 + (Lφ i.1 k : ℝ)) / (1 - ε i.1 k) := by
            have h3 := mul_le_mul_of_nonneg_left hts (norm_nonneg (Ti i))
            linarith [mul_nonneg (norm_nonneg (Ti i)) hts_nn]
          exact (mul_le_mul_of_nonneg_right ((hgLevel_bd i x).2.trans h2)
            (norm_nonneg _)).trans (hB_err i)
      _ = θ / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hl_pos.ne']
      _ ≤ θ := by linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ≥0, LipschitzWith K₀ g := by
    choose Ki hKi using fun i : Fin l ↦ by
      obtain ⟨_, hφ_lip, hφ_nn, hφ_ts, hφ_lf, hφ_sum, hε_mem, hε_summ, _, _,
        hg_bd, hg_lip, _, _, _⟩ := hlevel i.1 i.2
      exact level_lipschitz hφ_lip hφ_nn hφ_ts hφ_lf hφ_sum hε_mem hε_summ (norm_nonneg _)
        hg_bd hg_lip
    refine ⟨∑ i : Fin l, Ki i * ‖w i‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, ← Finset.sum_sub_distrib]
    calc
      ‖∑ i : Fin l, (gLevel i x • w i - gLevel i y • w i)‖
          ≤ ∑ i : Fin l, ‖gLevel i x • w i - gLevel i y • w i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin l, ((Ki i : ℝ) * ‖w i‖) * dist x y := Finset.sum_le_sum fun i _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hKi i).dist_le_mul x y)
            (norm_nonneg _)).trans_eq (by ring)
      _ = ((∑ i : Fin l, Ki i * ‖w i‖₊ : ℝ≥0) : ℝ) * dist x y := by push_cast; rw [← Finset.sum_mul]
  have hg_supp_U₀ : tsupport g ⊆ closure U₀ := closure_minimal (fun x hx ↦ by
    by_contra hx0; apply hx
    have hsub_zero : ∀ i : Fin l, gLevel i x = 0 := fun i ↦ by
      obtain ⟨_, _, _, hφ_ts, _, _, _, _, _, _, _, _, _, _, _⟩ := hlevel i.1 i.2
      have hxUi : x ∉ Useq i.1 := fun hmem ↦
        hx0 (subset_closure (hU0_eq ▸ hU_sub 0 i.1 (Nat.zero_le _) i.2.le hmem))
      dsimp [gLevel]
      rw [show (fun k ↦ φ i.1 k x * gseq i.1 k x) = fun _ ↦ (0 : ℝ) from funext fun k ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxUi (hφ_ts k hm)], tsum_zero]
    simp [g, hsub_zero]) isClosed_closure
  have h_succ_err : ∀ (i : Fin l) {x z : X} {r : ℝ},
      Metric.ball x r ⊆ Useq (i.1 + 1) → z ∈ Metric.ball (0 : X) r →
      ‖(gLevel i (x + z) - gLevel i x - Ti i z) • w i‖ ≤ (θ / (2 * (l : ℝ))) * ‖z‖ :=
    fun i x z r hball_succ hz ↦ by
      obtain ⟨_, hφ_lip, hφ_nn, hφ_ts, hφ_lf, hφ_sum, hε_mem, hε_summ, _, _,
        hg_bd, _, hg_dec, hcl_G, hdisj⟩ := hlevel i.1 i.2
      rw [norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_right (level_approx_of_mem_succ hφ_lip hφ_nn hφ_ts hφ_lf hφ_sum
        hε_mem hε_summ hg_bd hg_dec hcl_G hdisj (hU_sub i.1 (i.1 + 1) (Nat.le_succ _) i.2)
        hball_succ hz) (norm_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (hB_err i) (norm_nonneg _))
  have hH_ball_est : ∀ x ∈ H, ∃ r > 0, ∀ z ∈ Metric.ball (0 : X) r,
      ‖g (x + z) - g x - T z‖ ≤ (θ / 2) * ‖z‖ := fun x hxH ↦ by
    obtain ⟨r, hr_pos, hrH⟩ := Metric.isOpen_iff.mp (hU_prop l le_rfl).1 x hxH
    refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
    rw [← hT_eq z, show g (x + z) - g x - ∑ i : Fin l, Ti i z • w i =
      ∑ i : Fin l, (gLevel i (x + z) - gLevel i x - Ti i z) • w i by
        simp only [g, ← Finset.sum_sub_distrib, sub_smul]]
    exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      h_succ_err i (hrH.trans (hU_sub (i.1 + 1) l i.2 le_rfl)) hz).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hl_pos.ne'])
  have hDiff_ball_est : ∀ j : Fin l, ∀ x ∈ Useq j.1 \ closure (Useq (j.1 + 1)),
      ∃ r > 0, ∀ z ∈ Metric.ball (0 : X) r, ‖g (x + z) - g x‖ ≤ (cylConstant T + θ) * ‖z‖ :=
    fun j x hx ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
        ((hU_prop j.1 j.2.le).1.sdiff isClosed_closure) x hx
      refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
      have hxz_mem : x + z ∈ Useq j.1 \ closure (Useq (j.1 + 1)) :=
        hr_sub (by simpa [Metric.mem_ball, dist_eq_norm, mem_ball_zero_iff] using hz)
      obtain ⟨_, hφ_lip_j, hφ_nn_j, hφ_ts_j, hφ_lf_j, hφ_sum_j, hε_mem_j, hε_summ_j, _, _,
        hg_bd_j, _, hg_dec_j, _, _⟩ := hlevel j.1 j.2
      obtain ⟨lam, hlam_mem, hlam_est⟩ := level_approx_of_mem hφ_lip_j hφ_nn_j hφ_ts_j
        hφ_lf_j hφ_sum_j hε_mem_j hε_summ_j hg_bd_j hg_dec_j hx.1 z
      let L_lin : X →L[ℝ] Y :=
        (∑ i ∈ Finset.univ.filter (· < j), (Ti i).smulRight (w i)) + lam • (Ti j).smulRight (w j)
      have hL_norm : ‖L_lin‖ ≤ cylConstant T := by
        by_cases hj0 : j.1 = 0
        · have hflt : Finset.univ.filter (· < j) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Fin.lt_def, hj0]; omega
          have hfle : Finset.univ.filter (· ≤ j) = {j} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.le_def, hj0]; omega
          rw [show L_lin = lam • cylPartialSum T b j by
            dsimp [L_lin]; rw [hflt, Finset.sum_empty, zero_add]
            congr 1; rw [cylPartialSum_def, hfle, Finset.sum_singleton],
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam_mem.1]
          exact (mul_le_mul hlam_mem.2 (norm_cylPartialSum_le_cylBasisVal T b j)
            (norm_nonneg _) zero_le_one).trans_eq (by rw [one_mul, hb_cyl])
        · let jp : Fin l := ⟨j.1 - 1, by omega⟩
          have hflt : Finset.univ.filter (· < j) = Finset.univ.filter (· ≤ jp) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
              Fin.le_def, jp]; omega
          have hfle : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· ≤ jp)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def, Fin.ext_iff, jp]; omega
          have hj_not : j ∉ Finset.univ.filter (· ≤ jp) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, jp]; omega
          have hps_j : cylPartialSum T b j = cylPartialSum T b jp + (Ti j).smulRight (w j) := by
            rw [cylPartialSum_def, cylPartialSum_def, hfle, Finset.sum_insert hj_not, add_comm]
          rw [show L_lin = (1 - lam) • cylPartialSum T b jp + lam • cylPartialSum T b j by
            dsimp [L_lin]; rw [hflt, ← cylPartialSum_def T b jp, hps_j, smul_add, sub_smul,
              one_smul]; abel]
          have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_mem.2
          exact ((norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg h1m, abs_of_nonneg hlam_mem.1])).trans <|
            ((add_le_add
              (mul_le_mul_of_nonneg_left
                ((norm_cylPartialSum_le_cylBasisVal T b jp).trans_eq hb_cyl) h1m)
              (mul_le_mul_of_nonneg_left
                ((norm_cylPartialSum_le_cylBasisVal T b j).trans_eq hb_cyl) hlam_mem.1)).trans_eq
              (by ring))
      have hgt_zero : ∀ i : Fin l, j < i → gLevel i (x + z) = 0 ∧ gLevel i x = 0 := fun i hij ↦ by
        obtain ⟨_, _, _, hφ_ts_i, _, _, _, _, _, _, _, _, _, _, _⟩ := hlevel i.1 i.2
        have hsub_j : Useq i.1 ⊆ closure (Useq (j.1 + 1)) :=
          (hU_sub (j.1 + 1) i.1 hij i.2.le).trans subset_closure
        exact ⟨by rw [show gLevel i (x + z) = ∑' k, (0 : ℝ) from tsum_congr fun k ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxz_mem.2 (hsub_j (hφ_ts_i k hm))],
          tsum_zero], by rw [show gLevel i x = ∑' k, (0 : ℝ) from tsum_congr fun k ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx.2 (hsub_j (hφ_ts_i k hm))],
          tsum_zero]⟩
      have hsplit : g (x + z) - g x - L_lin z =
          ∑ i : Fin l, if i < j then (gLevel i (x + z) - gLevel i x - Ti i z) • w i
            else if i = j then (gLevel j (x + z) - gLevel j x - lam * Ti j z) • w j else 0 := by
        have hL_apply : L_lin z =
            (∑ i ∈ Finset.univ.filter (· < j), Ti i z • w i) + (lam * Ti j z) • w j := by
          dsimp [L_lin]
          simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            smul_smul]
        rw [show g (x + z) - g x = ∑ i : Fin l, (gLevel i (x + z) - gLevel i x) • w i by
          simp only [g, ← Finset.sum_sub_distrib, sub_smul], hL_apply, Finset.sum_filter,
          show (lam * Ti j z) • w j = ∑ i : Fin l, if i = j then (lam * Ti j z) • w j else 0 by
            simp, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, hlt.ne, sub_smul]
        · simp [sub_smul]
        · obtain ⟨h1, h2⟩ := hgt_zero i hgt
          simp [not_lt.mpr hgt.le, hgt.ne', h1, h2]
      have hdiff_bd : ‖g (x + z) - g x - L_lin z‖ ≤ (θ / 2) * ‖z‖ := by
        rw [hsplit]
        exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hij heq
          · exact h_succ_err i (hr_sub.trans (sdiff_subset.trans
              (hU_sub (i.1 + 1) j.1 hij j.2.le))) hz
          · subst heq; rw [norm_smul, Real.norm_eq_abs]
            exact ((mul_le_mul_of_nonneg_right hlam_est (norm_nonneg _)).trans_eq (by ring)).trans
              (mul_le_mul_of_nonneg_right (hB_err i) (norm_nonneg _))
          · simp [mul_nonneg (by positivity : 0 ≤ θ / (2 * (l : ℝ))) (norm_nonneg z)]).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hl_pos.ne'])
      exact ((norm_add_le (g (x + z) - g x - L_lin z) (L_lin z)).trans_eq'
        (by rw [sub_add_cancel])).trans ((add_le_add hdiff_bd ((L_lin.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg z)))).trans (by
          have : 0 ≤ θ * ‖z‖ := mul_nonneg hθ.le (norm_nonneg z); linarith))
  have hae_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x :=
    ae_differentiableAt_of_lipschitzWith_mem_submodule hK₀ hg_mem_Z
  have hnull_F : μ (frontier U₀ ∪ ⋃ j : Fin l, frontier (Useq (j.1 + 1))) = 0 :=
    measure_union_null hU₀_front (measure_iUnion_null fun j ↦ (hU_prop (j.1 + 1) j.2).2.2)
  have hae_norm_le : ∀ᵐ x ∂(μ.restrict univ), DifferentiableAt ℝ g x ∧
      ‖fderiv ℝ g x‖ ≤ ((⟨cylConstant T + θ,
        add_nonneg (cylConstant_nonneg T) hθ.le⟩ : ℝ≥0) : ℝ) := by
    rw [Measure.restrict_univ]
    filter_upwards [hae_diff, measure_eq_zero_iff_ae_notMem.mp hnull_F] with x hx_diff hxnotF
    refine ⟨hx_diff, ?_⟩
    by_cases hxU₀ : x ∈ U₀
    · by_cases hxH : x ∈ H
      · obtain ⟨r, hr_pos, hbd⟩ := hH_ball_est x hxH
        have h1 := norm_fderiv_sub_le_of_local_ball hr_pos (by positivity) hx_diff hbd
        exact ((norm_add_le (fderiv ℝ g x - T) T).trans_eq' (by rw [sub_add_cancel])).trans
          ((add_le_add h1 (norm_le_cylConstant T)).trans (by linarith))
      · have hex_not : ∃ i ≤ l, x ∉ Useq i := ⟨l, le_rfl, hxH⟩
        classical
        let m := Nat.find hex_not
        have hm_spec : m ≤ l ∧ x ∉ Useq m := Nat.find_spec hex_not
        have hm_pos : 0 < m := by
          by_contra hm0; exact hm_spec.2 ((Nat.eq_zero_of_not_pos hm0) ▸ hU0_eq.symm ▸ hxU₀)
        let j : Fin l := ⟨m - 1, by omega⟩
        have hx_prev : x ∈ Useq j.1 := by
          have hm1 := Nat.find_min hex_not (Nat.sub_lt hm_pos Nat.one_pos)
          push Not at hm1; exact hm1 (by omega)
        have hx_not_cl : x ∉ closure (Useq (j.1 + 1)) := fun hcl ↦ hxnotF (Or.inr
          (mem_iUnion.mpr ⟨j, (hU_prop (j.1 + 1) j.2).1.frontier_eq ▸
            ⟨hcl, fun hx_in ↦ hm_spec.2 ((Nat.sub_add_cancel hm_pos) ▸ hx_in)⟩⟩))
        obtain ⟨r, hr_pos, hbd⟩ := hDiff_ball_est j x ⟨hx_prev, hx_not_cl⟩
        simpa using norm_fderiv_sub_le_of_local_ball (L := 0) hr_pos
          (add_nonneg (cylConstant_nonneg T) hθ.le) hx_diff fun z hz ↦ by
            simpa only [zero_apply, sub_zero] using hbd z hz
    · have hx_not_cl : x ∉ closure U₀ := fun hcl ↦
        hxnotF (Or.inl (hU₀_open.frontier_eq ▸ ⟨hcl, hxU₀⟩))
      rw [(hasFDerivAt_zero_of_notMem_tsupport fun hm ↦ hx_not_cl (hg_supp_U₀ hm)).fderiv,
        norm_zero]
      exact add_nonneg (cylConstant_nonneg T) hθ.le
  exact ⟨g, H, hg_mem_Z, by
    rw [← lipschitzOnWith_univ (K := ⟨cylConstant T + θ, add_nonneg (cylConstant_nonneg T) hθ.le⟩)]
    exact lipschitzOnWith_of_locallyLipschitzOn_of_ae_norm_fderiv_le (μ := μ) isOpen_univ
      convex_univ (fun _ _ ↦ ⟨K₀, univ, self_mem_nhdsWithin, hK₀.lipschitzOnWith⟩) hae_norm_le,
    hg_supp_U₀.trans hclU₀, fun x hx ↦
      hasFDerivAt_zero_of_notMem_tsupport fun hm ↦ hx ((hg_supp_U₀.trans hclU₀) hm),
    hg_norm_le, (hU_prop l le_rfl).1, (hU_prop l le_rfl).2.1,
    (closure_mono (hU0_eq ▸ hU_sub 0 l (Nat.zero_le _) le_rfl)).trans hclU₀, by
      rw [ae_restrict_iff' (hU_prop l le_rfl).1.measurableSet]
      filter_upwards [hae_diff] with x hx_diff hxH
      obtain ⟨r, hr_pos, hbd⟩ := hH_ball_est x hxH
      exact ⟨hx_diff,
        (norm_fderiv_sub_le_of_local_ball hr_pos (by positivity) hx_diff hbd).trans (by linarith)⟩⟩

end PrescribedDerivMapping

end Papers.arxiv_2504_04117
