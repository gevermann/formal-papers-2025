/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.Defs
public import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Singular Pseudo-Parabolic Equation: Hardy and Sobolev Inequalities

Formalization of Section 2.1 of `arXiv:2506.04498v3`: variable-exponent pointwise and integral
splitting, the Hardy inequality on $W^{1,2}_0(\Omega)$ (Lemma 2.1), the subcritical Sobolev
embedding on $W^{1,2}_0(\Omega)$ (Lemma 2.2), and the Poincaré-type norm
energy bound.

## Main declarations

- Variable-exponent pointwise and integral estimates:
  `Papers.arxiv_2506_04498.rpow_le_rpow_max_add_rpow_min`,
  `Papers.arxiv_2506_04498.memLp_value_of_lt_sobolevStar`,
  `Papers.arxiv_2506_04498.integrable_abs_value_rpow_of_lt_sobolevStar`,
  `Papers.arxiv_2506_04498.integrable_abs_value_rpow_of_bounds`,
  `Papers.arxiv_2506_04498.integral_rpow_le_add_of_bounds`.
- Hardy inequality (Lemma 2.1):
  `Papers.arxiv_2506_04498.norm_hardyL_sq_le`,
  `Papers.arxiv_2506_04498.integrable_value_sq_div_norm_sq`,
  `Papers.arxiv_2506_04498.integral_value_sq_div_norm_sq_eq`,
  `Papers.arxiv_2506_04498.integral_value_sq_div_norm_sq_le`.
- Subcritical Sobolev embedding (Lemma 2.2):
  `Papers.arxiv_2506_04498.sobolev_embedding_w1p0`,
  `Papers.arxiv_2506_04498.integral_abs_value_rpow_le_sobolev`,
  `Papers.arxiv_2506_04498.norm_value_sq_le_normEnergy`.

## Source correspondence

- `manuscript_v1.3.tex` (`arXiv:2506.04498v3`), Section 2.1:
  - Lemma 2.1 (Hardy inequality): `norm_hardyL_sq_le`, `integral_value_sq_div_norm_sq_le`.
  - Lemma 2.2: `sobolev_embedding_w1p0`,
    `integral_abs_value_rpow_le_sobolev`, `norm_value_sq_le_normEnergy`.
  - Equation `\eqref{eq:variable-power}`: `rpow_le_rpow_max_add_rpow_min`,
    `integral_rpow_le_add_of_bounds`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

private abbrev hardyOp {n : ℕ} (hn : 3 ≤ n) (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  hardyL hn Ω

/-! ### Variable-exponent pointwise and integral bounds -/

/-- Pointwise variable-exponent splitting $a^p \le a^{p^+} + a^{p^-}$ for $a \ge 0$ and
$0 < p^- \le p \le p^+$ (`\eqref{eq:variable-power}`). -/
lemma rpow_le_rpow_max_add_rpow_min {a p pMin pMax : ℝ} (ha : 0 ≤ a)
    (hpMin0 : 0 < pMin) (hpMin : pMin ≤ p) (hpMax : p ≤ pMax) :
    a ^ p ≤ a ^ pMax + a ^ pMin := by
  rcases le_or_gt a 1 with ha1 | ha1
  · rcases ha.eq_or_lt with rfl | ha0
    · simp [Real.zero_rpow (hpMin0.trans_le hpMin).ne', Real.zero_rpow hpMin0.ne',
        Real.zero_rpow (hpMin0.trans_le (hpMin.trans hpMax)).ne']
    · exact (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hpMin).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
  · exact (Real.rpow_le_rpow_of_exponent_le ha1.le hpMax).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha _))

private lemma sobolevStar_inv_add_finrank_inv {n : ℕ} (hn : 3 ≤ n) :
    (ENNReal.ofReal (sobolevStar n))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hstar_pos : 0 < sobolevStar n := sobolevStar_pos hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hstar_ne : sobolevStar n ≠ 0 := hstar_pos.ne'
  have h2_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [finrank_euclideanSpace_fin, ← ENNReal.ofReal_inv_of_pos hstar_pos,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by linarith),
    ← ENNReal.ofReal_add (by positivity) (by positivity), h2_inv]
  congr 1; rw [sobolevStar_def]; field_simp; ring

/-- Any $u \in W^{1,2}_0(\Omega)$ belongs to $L^q(\Omega)$ for all $2 \le q \le 2^*$. -/
theorem memLp_value_of_le_sobolevStar {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q ≤ sobolevStar n) :
    MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hf2 : MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := Lp.memLp _
  have hfstar : MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (sobolevStar n))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    W1p0.memLp_value ENNReal.ofReal_ne_top (sobolevStar_inv_add_finrank_inv hn) u
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq2
  exact MemLp.of_le_of_le hf2 hfstar (by norm_num) h2_le (ENNReal.ofReal_le_ofReal hq)

/-- Any $u \in W^{1,2}_0(\Omega)$ belongs to $L^q(\Omega)$ for all $2 \le q < 2^*$. -/
theorem memLp_value_of_lt_sobolevStar {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    MemLp (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  memLp_value_of_le_sobolevStar hn u hq2 hq.le

/-- For $u \in W^{1,2}_0(\Omega)$ and $2 \le q < 2^*$, $|u|^q$ is integrable on $\Omega$. -/
theorem integrable_abs_value_rpow_of_lt_sobolevStar {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    IntegrableOn (fun x ↦ |W1p.value (u : W1p volume Ω 2) x| ^ q)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hq0 : 0 < q := by linarith
  have hint := (memLp_value_of_lt_sobolevStar hn u hq2 hq).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
  refine hint.congr (.of_forall fun _ ↦ ?_)
  simp [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le]

/-- For $u \in W^{1,2}_0(\Omega)$ and a measurable exponent $s : \Omega \to [p^-, p^+]$ with
$2 \le p^- \le p^+ < 2^*$, $|u(\cdot)|^{s(\cdot)}$ is integrable on $\Omega$. -/
theorem integrable_abs_value_rpow_of_bounds {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {s : EuclideanSpace ℝ (Fin n) → ℝ} (hs_meas : Measurable s)
    {pMin pMax : ℝ} (hpMin : 2 ≤ pMin) (hpMax : pMax < sobolevStar n)
    (hs_bounds : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), pMin ≤ s x ∧ s x ≤ pMax) :
    IntegrableOn (fun x ↦ |W1p.value (u : W1p volume Ω 2) x| ^ s x)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  by_cases hle : pMin ≤ pMax
  · have hdom := (integrable_abs_value_rpow_of_lt_sobolevStar hn u (hpMin.trans hle) hpMax).add
      (integrable_abs_value_rpow_of_lt_sobolevStar hn u hpMin (hle.trans_lt hpMax))
    have hmeas : AEStronglyMeasurable (fun x ↦ |W1p.value (u : W1p volume Ω 2) x| ^ s x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      ((Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω 2))).norm.aemeasurable.pow
        hs_meas.aemeasurable).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact rpow_le_rpow_max_add_rpow_min (abs_nonneg _) (by linarith)
      (hs_bounds x hx).1 (hs_bounds x hx).2
  · have hemp : (Ω : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hle ((hs_bounds x hx).1.trans (hs_bounds x hx).2)
    simp [IntegrableOn, hemp]

/-- Integral splitting $\int_\Omega |u(x)|^{s(x)}\,dx \le \int_\Omega |u(x)|^{p^+}\,dx +
\int_\Omega |u(x)|^{p^-}\,dx$ for $u \in W^{1,2}_0(\Omega)$ and
$2 \le p^- \le s(x) \le p^+ < 2^*$. -/
theorem integral_rpow_le_add_of_bounds {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {s : EuclideanSpace ℝ (Fin n) → ℝ} (hs_meas : Measurable s)
    {pMin pMax : ℝ} (hpMin : 2 ≤ pMin) (hpMax : pMax < sobolevStar n)
    (hs_bounds : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), pMin ≤ s x ∧ s x ≤ pMax) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ^ s x ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u : W1p volume Ω 2) x| ^ pMax) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u : W1p volume Ω 2) x| ^ pMin) := by
  by_cases hle : pMin ≤ pMax
  · have hi_s := integrable_abs_value_rpow_of_bounds hn u hs_meas hpMin hpMax hs_bounds
    have hi_max := integrable_abs_value_rpow_of_lt_sobolevStar hn u (hpMin.trans hle) hpMax
    have hi_min := integrable_abs_value_rpow_of_lt_sobolevStar hn u hpMin (hle.trans_lt hpMax)
    rw [← integral_add hi_max hi_min]
    refine integral_mono_ae hi_s (hi_max.add hi_min) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact rpow_le_rpow_max_add_rpow_min (abs_nonneg _) (by linarith)
      (hs_bounds x hx).1 (hs_bounds x hx).2
  · have hemp : (Ω : Set (EuclideanSpace ℝ (Fin n))) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hle ((hs_bounds x hx).1.trans (hs_bounds x hx).2)
    simp [hemp]

/-! ### Hardy inequality on `W^{1,2}_0(Ω)` (Lemma 2.1) -/

/-- Squared Hardy operator bound $\|u / |x|\|_{L^2(\Omega)}^2 \le H_n \|\nabla u\|_{L^2(\Omega)}^2$
on $W^{1,2}_0(\Omega)$ for $n \ge 3$ (Lemma 2.1). -/
theorem norm_hardyL_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ‖hardyL hn Ω u‖ ^ 2 ≤
      hardyConst n * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  have h1 := norm_hardyL_le hn u
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
  rw [hardyConst_def]
  calc (2 / ((n : ℝ) - 2) * ‖W1p.gradient (u : W1p volume Ω 2)‖) ^ 2
      = (2 / ((n : ℝ) - 2)) ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by ring
    _ = 4 / ((n : ℝ) - 2) ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
        congr 1; field_simp; ring

/-- Integrability of $|u(x)|^2 / \|x\|^2$ on $\Omega$ for $u \in W^{1,2}_0(\Omega)$, $n \ge 3$. -/
theorem integrable_value_sq_div_norm_sq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    IntegrableOn (fun x ↦ |W1p.value (u : W1p volume Ω 2) x| ^ 2 / ‖x‖ ^ 2)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  refine (Lp.memLp (hardyOp hn Ω u)).norm.integrable_sq.congr ?_
  filter_upwards [hardyL_apply_ae hn u] with x hx
  simp only [hx, Real.norm_eq_abs, norm_div, div_pow, abs_of_nonneg (norm_nonneg x)]

/-- Integral identity $\int_\Omega |u(x)|^2 / \|x\|^2\,dx = \|\text{hardyL}(u)\|^2$. -/
theorem integral_value_sq_div_norm_sq_eq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ^ 2 / ‖x‖ ^ 2) =
      ‖hardyL hn Ω u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hardyL_apply_ae hn u] with x hx
  simp only [hx, Real.norm_eq_abs, norm_div, div_pow, abs_of_nonneg (norm_nonneg x)]

/-- Integral form of Hardy's inequality (Lemma 2.1):
$\int_\Omega \frac{|u|^2}{|x|^2}\,dx \le H_n \|\nabla u\|_{L^2(\Omega)}^2$. -/
theorem integral_value_sq_div_norm_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ^ 2 / ‖x‖ ^ 2) ≤
      hardyConst n * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  rw [integral_value_sq_div_norm_sq_eq hn u]; exact norm_hardyL_sq_le hn u

/-! ### Subcritical Sobolev embedding (Lemma 2.2) -/

private lemma setIntegral_abs_value_rpow_eq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2)
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ^ q) =
      (eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
        (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal ^ q := by
  have hq0 : 0 < q := by linarith
  have hI : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |W1p.value (u : W1p volume Ω 2) x| ^ q :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [(memLp_value_of_lt_sobolevStar hn u hq2 hq).eLpNorm_eq_integral_rpow_norm
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hq0.ne']

/-- Subcritical Sobolev embedding $\|u\|_{L^q(\Omega)} \le S_q \|\nabla u\|_{L^2(\Omega)}$ on
bounded $\Omega$ for $n \ge 3$ and $2 \le q < 2^*$ (Lemma 2.2). -/
theorem sobolev_embedding_w1p0 {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    ∃ S > 0, ∀ u : W1p0 volume Ω 2,
      (eLpNorm (W1p.value (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ)
        (ENNReal.ofReal q) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal ≤
        S * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  have hq0 : 0 < q := by linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let qNN : ℝ≥0 := ⟨q, hq0.le⟩
  generalize hC : (eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) ((2 : ℝ≥0∞)).toNNReal qNN : ℝ) = C
  have hC_nonneg : 0 ≤ C := hC ▸ NNReal.coe_nonneg _
  refine ⟨C + 1, by positivity, fun u ↦ ?_⟩
  have hpn : (2 : ℝ≥0∞) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 2 < n)
  have hpq : ((2 : ℝ≥0∞)).toReal⁻¹ -
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ ≤ (qNN : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]
    have hstar_inv : (2 : ℝ)⁻¹ - (n : ℝ)⁻¹ = (sobolevStar n)⁻¹ := by
      rw [sobolevStar_def]; field_simp
    rw [hstar_inv]; exact inv_anti₀ hq0 hq.le
  have hbound := W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
    (mu := volume) (Omega := Ω) (p := 2) (q := qNN) hpn hpq hΩ u.2
  have hq_eq : (qNN : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_eq_coe_nnreal hq0.le]; rfl
  rw [hq_eq, ← ENNReal.ofReal_coe_nnreal, hC] at hbound
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg, toReal_eNorm] at htr
  exact htr.trans (by gcongr; linarith)

/-- Integral Sobolev inequality $\int_\Omega |u|^q\,dx \le C_q \|\nabla u\|_{L^2(\Omega)}^q$ on
bounded $\Omega$ for $n \ge 3$ and $2 \le q < 2^*$. -/
theorem integral_abs_value_rpow_le_sobolev {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq2 : 2 ≤ q) (hq : q < sobolevStar n) :
    ∃ C > 0, ∀ u : W1p0 volume Ω 2,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |W1p.value (u : W1p volume Ω 2) x| ^ q) ≤
        C * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ q := by
  obtain ⟨S, hS, hsob⟩ := sobolev_embedding_w1p0 hn hΩ hq2 hq
  have hq0 : 0 < q := by linarith
  refine ⟨S ^ q, Real.rpow_pos_of_pos hS q, fun u ↦ ?_⟩
  rw [setIntegral_abs_value_rpow_eq hn u hq2 hq]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (hsob u) hq0.le).trans_eq
    (Real.mul_rpow hS.le (norm_nonneg _))

/-- Poincaré-type bound $\|u\|_{L^2(\Omega)}^2 \le C L(u)$ on bounded $\Omega$ for $n \ge 3$. -/
theorem norm_value_sq_le_normEnergy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ u : W1p0 volume Ω 2,
      ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤ C * normEnergyFunctional hn u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR⟩ := hΩ.subset_ball 0
  set R' := max R 1
  have hR' : 0 < R' := by positivity
  refine ⟨2 * (2 * R') ^ 2, by positivity, fun u ↦ ?_⟩
  have hval : ‖W1p.value (u : W1p volume Ω 2)‖ ≤ 2 * R' * ‖W1p.gradient (u : W1p volume Ω 2)‖ :=
    (W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2) hR u.2).trans
      (by gcongr; exact le_max_left R 1)
  have hsq : ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 ≤
      (2 * R') ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hval 2).trans_eq (by ring)
  have hgrad : ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 ≤ 2 * normEnergyFunctional hn u := by
    rw [normEnergyFunctional_def]; linarith [sq_nonneg ‖hardyOp hn Ω u‖]
  calc ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2
      ≤ (2 * R') ^ 2 * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := hsq
    _ ≤ (2 * R') ^ 2 * (2 * normEnergyFunctional hn u) := by gcongr
    _ = 2 * (2 * R') ^ 2 * normEnergyFunctional hn u := by ring

end Papers.arxiv_2506_04498
