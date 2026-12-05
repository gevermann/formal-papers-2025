module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.ExtremePoints

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2510_20710.ExtremalRepresentation

/-!
# Convexity Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}$ (Theorem 5)

This module formalizes Theorem 5 from Section 2 of Altınkaya and Yalçın, *On the inclusion
properties for harmonic error functions* (`arXiv:2510.20710`), establishing convexity of
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ as well as closure under finite
and convergent countable convex combinations on $\mathbb{U} = \mathrm{Metric.ball}\
(0 : \mathbb{C})\ 1$, together with a genuinely varying infinite-sequence non-vacuity witness.

## Main declarations

* `Papers.arxiv_2510_20710.convex_classESHBar`: convexity of
  `{f : ℂ → ℂ | IsInClassESHBar k lam γ f}` over `ℝ`.
* `Papers.arxiv_2510_20710.convex_classESHBarOnBall`: convexity of `classESHBarOnBall k lam γ`.
* `Papers.arxiv_2510_20710.finset_convex_comb_mem_classESHBar`: closure under finite convex
  combinations.
* `Papers.arxiv_2510_20710.tsum_convex_comb_mem_classESHBar`: closure under convergent
  countable convex combinations on $\mathbb{U}$.
* `Papers.arxiv_2510_20710.tsum_convex_comb_nonvacuity`: non-vacuity of
  `tsum_convex_comb_mem_classESHBar` for an injective sequence of functions with
  $t_i = 2^{-(i+1)}$.

## Source correspondence

Corresponds to Theorem 5 (lines 466–510) of `SA_SY_2023_Harmonik.tex` (`arXiv:2510.20710`),
requiring explicit convergence hypotheses `(hA)`, `(hB)`, and `(hsum)` for countable convex
combinations on $\mathbb{U}$.

## Formalization Notes

In the source preprint, Theorem 5 treats arbitrary countable convex combinations as converging on
$\mathbb{U}$ without further assumptions, whereas the factorial decay of the coefficient weights
allows divergent combinations on $\mathbb{U} \setminus \{0\}$. See
`README.md#formalization-notes` and `Papers/arxiv_2510_20710/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology

section Convexity

/-- Convexity of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ in `ℂ → ℂ` for
`0 ≤ γ < 1`. -/
theorem convex_classESHBar {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Convex ℝ {f : ℂ → ℂ | IsInClassESHBar k lam γ f} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  exact isInClassESHBar_of_convex_comb hγ0 hγ1 ha hb hab hf₁ hf₂ fun z _ ↦ by
    simp [Pi.add_apply, Pi.smul_apply, Complex.real_smul]

/-- Convexity of `classESHBarOnBall k lam γ` on the open unit disk $\mathbb{U}$ for
`0 ≤ γ < 1`. -/
theorem convex_classESHBarOnBall {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Convex ℝ (classESHBarOnBall k lam γ) := by
  intro F₁ hF₁ F₂ hF₂ a b ha hb hab
  obtain ⟨f₁, hf₁, hF₁⟩ := mem_classESHBarOnBall.mp hF₁
  obtain ⟨f₂, hf₂, hF₂⟩ := mem_classESHBarOnBall.mp hF₂
  refine mem_classESHBarOnBall.mpr
    ⟨a • f₁ + b • f₂, convex_classESHBar hγ0 hγ1 hf₁ hf₂ ha hb hab, fun z ↦ ?_⟩
  simp [Pi.add_apply, Pi.smul_apply, hF₁ z, hF₂ z]

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under finite convex
combinations for `0 ≤ γ < 1`. -/
theorem finset_convex_comb_mem_classESHBar {ι : Type*} {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {s : Finset ι} {t : ι → ℝ} {f : ι → ℂ → ℂ}
    (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∑ i ∈ s, t i = 1)
    (hf : ∀ i ∈ s, IsInClassESHBar k lam γ (f i)) :
    IsInClassESHBar k lam γ (∑ i ∈ s, t i • f i) :=
  (convex_classESHBar hγ0 hγ1).sum_mem ht0 ht1 hf

/-- Closure of $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ under convergent
countable convex combinations $f(z) = \sum_{i=0}^{\infty} t_i f_i(z)$ on $\mathbb{U}$ whose
averaged coefficient series converge on $[0, 1)$, for `0 ≤ γ < 1`. -/
theorem tsum_convex_comb_mem_classESHBar {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {t : ℕ → ℝ} {fseq : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (ht0 : ∀ i : ℕ, 0 ≤ t i) (ht1 : HasSum t 1)
    (hf : ∀ i : ℕ, IsInClassESHBar k lam γ (fseq i))
    (hA : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ (∑' i : ℕ, t i * ‖harmonicCoeffA (fseq i) n‖) * r ^ n))
    (hB : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ (∑' i : ℕ, t i * ‖harmonicCoeffB (fseq i) n‖) * r ^ n))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun i : ℕ ↦ (t i : ℂ) * fseq i z) (f z)) :
    IsInClassESHBar k lam γ f := by
  have htail : ∀ i : ℕ,
      Summable (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) ∧
      Summable (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) ∧
      (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) +
        (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) ≤ 1 :=
    fun i ↦ (coeffSumLeTwo_iff_tail hγ0 hγ1 (hf i).1.1).mp
      ((isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 (hf i).1).mp (hf i))
  have hAi_summ : ∀ n : ℕ, Summable (fun i : ℕ ↦ t i * ‖harmonicCoeffA (fseq i) n‖) := by
    intro n
    match n with
    | 0 => simp [fun i ↦ (hf i).1.1.harmonicCoeffA_zero]
    | 1 => simpa [fun i ↦ (hf i).1.1.harmonicCoeffA_one] using ht1.summable
    | m + 2 =>
        have hwA : 0 < coeffWeightA k lam γ (m + 2) := coeffWeightA_pos k lam hγ1 (by omega)
        refine (ht1.summable.mul_right (coeffWeightA k lam γ (m + 2))⁻¹).of_nonneg_of_le
          (fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _)) fun i ↦ ?_
        have h1 : coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖ ≤ 1 := by
          have hle1 := (htail i).1.le_tsum m fun j _ ↦
            mul_nonneg (coeffWeightA_nonneg k lam hγ1 (j + 2)) (norm_nonneg _)
          have hBnn : 0 ≤
              ∑' j, coeffWeightB k lam γ (j + 1) * ‖harmonicCoeffB (fseq i) (j + 1)‖ :=
            tsum_nonneg fun j ↦
              mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (j + 1)) (norm_nonneg _)
          linarith [(htail i).2.2]
        have hle_inv : ‖harmonicCoeffA (fseq i) (m + 2)‖ ≤ (coeffWeightA k lam γ (m + 2))⁻¹ :=
          (le_inv_mul_iff₀ hwA).mpr (by linarith) |>.trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_left hle_inv (ht0 i)
  have hBi_summ : ∀ n : ℕ, Summable (fun i : ℕ ↦ t i * ‖harmonicCoeffB (fseq i) n‖) := by
    intro n
    match n with
    | 0 => simp [fun i ↦ (hf i).1.1.harmonicCoeffB_zero]
    | m + 1 =>
        have hwB : 0 < coeffWeightB k lam γ (m + 1) :=
          coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos m)
        refine (ht1.summable.mul_right (coeffWeightB k lam γ (m + 1))⁻¹).of_nonneg_of_le
          (fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _)) fun i ↦ ?_
        have h1 : coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖ ≤ 1 := by
          have hle1 := (htail i).2.1.le_tsum m fun j _ ↦
            mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (j + 1)) (norm_nonneg _)
          have hAnn : 0 ≤
              ∑' j, coeffWeightA k lam γ (j + 2) * ‖harmonicCoeffA (fseq i) (j + 2)‖ :=
            tsum_nonneg fun j ↦
              mul_nonneg (coeffWeightA_nonneg k lam hγ1 (j + 2)) (norm_nonneg _)
          linarith [(htail i).2.2]
        have hle_inv : ‖harmonicCoeffB (fseq i) (m + 1)‖ ≤ (coeffWeightB k lam γ (m + 1))⁻¹ :=
          (le_inv_mul_iff₀ hwB).mpr (by linarith) |>.trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_left hle_inv (ht0 i)
  let A : ℕ → ℝ := fun n ↦ ∑' i : ℕ, t i * ‖harmonicCoeffA (fseq i) n‖
  let B : ℕ → ℝ := fun n ↦ ∑' i : ℕ, t i * ‖harmonicCoeffB (fseq i) n‖
  have hA_nn : ∀ n : ℕ, 0 ≤ A n := fun n ↦ tsum_nonneg fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _)
  have hB_nn : ∀ n : ℕ, 0 ≤ B n := fun n ↦ tsum_nonneg fun i ↦ mul_nonneg (ht0 i) (norm_nonneg _)
  let aSeq : ℕ → ℂ := fun n ↦
    match n with
    | 0 => 0
    | 1 => 1
    | m + 2 => (((-1 : ℝ) ^ (m + 2) * A (m + 2) : ℝ) : ℂ)
  let bSeq : ℕ → ℂ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => (((-1 : ℝ) ^ m * B (m + 1) : ℝ) : ℂ)
  have haSeq_tsum : ∀ n : ℕ, ∑' i : ℕ, (t i : ℂ) * harmonicCoeffA (fseq i) n = aSeq n := by
    intro n
    match n with
    | 0 => simp [aSeq, fun i ↦ (hf i).1.1.harmonicCoeffA_zero]
    | 1 =>
        have hC := ht1.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        simpa [aSeq, fun i ↦ (hf i).1.1.harmonicCoeffA_one] using hC.tsum_eq
    | m + 2 =>
        have hreal :
            HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ (m + 2) * (t i * ‖harmonicCoeffA (fseq i) (m + 2)‖))
              ((-1 : ℝ) ^ (m + 2) * A (m + 2)) :=
          (hAi_summ (m + 2)).hasSum.mul_left _
        have hC := hreal.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        have hterm : (fun i : ℕ ↦ (t i : ℂ) * harmonicCoeffA (fseq i) (m + 2)) =
            fun i : ℕ ↦
              (((-1 : ℝ) ^ (m + 2) * (t i * ‖harmonicCoeffA (fseq i) (m + 2)‖) : ℝ) : ℂ) := by
          ext i
          conv_lhs => rw [(hf i).1.2.1 m]
          push_cast
          ring
        rw [hterm]
        exact hC.tsum_eq
  have hbSeq_tsum : ∀ n : ℕ, ∑' i : ℕ, (t i : ℂ) * harmonicCoeffB (fseq i) n = bSeq n := by
    intro n
    match n with
    | 0 => simp [bSeq, fun i ↦ (hf i).1.1.harmonicCoeffB_zero]
    | m + 1 =>
        have hreal :
            HasSum (fun i : ℕ ↦ (-1 : ℝ) ^ m * (t i * ‖harmonicCoeffB (fseq i) (m + 1)‖))
              ((-1 : ℝ) ^ m * B (m + 1)) :=
          (hBi_summ (m + 1)).hasSum.mul_left _
        have hC := hreal.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
        have hterm : (fun i : ℕ ↦ (t i : ℂ) * harmonicCoeffB (fseq i) (m + 1)) =
            fun i : ℕ ↦
              (((-1 : ℝ) ^ m * (t i * ‖harmonicCoeffB (fseq i) (m + 1)‖) : ℝ) : ℂ) := by
          ext i
          conv_lhs => rw [(hf i).1.2.2 m]
          push_cast
          ring
        rw [hterm]
        exact hC.tsum_eq
  have ha_norm : ∀ n : ℕ, ‖aSeq n‖ = A n := by
    intro n
    match n with
    | 0 => simp [aSeq, A, fun i ↦ (hf i).1.1.harmonicCoeffA_zero]
    | 1 => simp [aSeq, A, fun i ↦ (hf i).1.1.harmonicCoeffA_one, ht1.tsum_eq]
    | m + 2 =>
        simp [aSeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA_nn _)]
  have hb_norm : ∀ n : ℕ, ‖bSeq n‖ = B n := by
    intro n
    match n with
    | 0 => simp [bSeq, B, fun i ↦ (hf i).1.1.harmonicCoeffB_zero]
    | m + 1 =>
        simp [bSeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB_nn _)]
  have ha_lim : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun n : ℕ ↦ ‖aSeq n‖ * r ^ n) atTop (𝓝 0) :=
    fun r hr0 hr1 ↦ (hA r ⟨hr0.le, hr1⟩).tendsto_atTop_zero.congr fun n ↦ by rw [ha_norm n]
  have hb_lim : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun n : ℕ ↦ ‖bSeq n‖ * r ^ n) atTop (𝓝 0) :=
    fun r hr0 hr1 ↦ (hB r ⟨hr0.le, hr1⟩).tendsto_atTop_zero.congr fun n ↦ by rw [hb_norm n]
  let h : ℂ → ℂ := fun z ↦ ∑' n : ℕ, aSeq n * z ^ n
  let g : ℂ → ℂ := fun z ↦ ∑' n : ℕ, bSeq n * z ^ n
  have heqOn : Set.EqOn f (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) := by
    intro z hz
    have hz_mem : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    let FA : ℕ × ℕ → ℂ := fun p ↦ (t p.1 : ℂ) * harmonicCoeffA (fseq p.1) p.2 * z ^ p.2
    let FB : ℕ × ℕ → ℂ := fun p ↦ (t p.1 : ℂ) * harmonicCoeffB (fseq p.1) p.2 * z ^ p.2
    have hFA_summ : Summable FA := by
      have hswap : Summable (fun p : ℕ × ℕ ↦ ‖FA (p.2, p.1)‖) := by
        rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
        refine ⟨fun n ↦ ?_, ?_⟩
        · refine ((hAi_summ n).mul_right (‖z‖ ^ n)).congr fun i ↦ ?_
          dsimp only [FA]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 i), norm_pow]
        · refine (hA ‖z‖ hz_mem).congr fun n ↦ ?_
          rw [← tsum_mul_right]
          refine tsum_congr fun i ↦ ?_
          dsimp only [FA]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 i), norm_pow]
      exact (hswap.comp_injective Prod.swap_injective).of_norm
    have hFB_summ : Summable FB := by
      have hswap : Summable (fun p : ℕ × ℕ ↦ ‖FB (p.2, p.1)‖) := by
        rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
        refine ⟨fun n ↦ ?_, ?_⟩
        · refine ((hBi_summ n).mul_right (‖z‖ ^ n)).congr fun i ↦ ?_
          dsimp only [FB]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 i), norm_pow]
        · refine (hB ‖z‖ hz_mem).congr fun n ↦ ?_
          rw [← tsum_mul_right]
          refine tsum_congr fun i ↦ ?_
          dsimp only [FB]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 i), norm_pow]
      exact (hswap.comp_injective Prod.swap_injective).of_norm
    have hA_row : ∀ i : ℕ, ∑' n : ℕ, FA (i, n) = (t i : ℂ) * analyticPart (fseq i) z :=
      fun i ↦ by
        have hs := ((hf i).1.1.hasSum_harmonicCoeffA hz).mul_left (t i : ℂ)
        exact (hs.congr_fun fun n ↦ by dsimp only [FA]; ring).tsum_eq
    have hB_row : ∀ i : ℕ, ∑' n : ℕ, FB (i, n) = (t i : ℂ) * coanalyticPart (fseq i) z :=
      fun i ↦ by
        have hs := ((hf i).1.1.hasSum_harmonicCoeffB hz).mul_left (t i : ℂ)
        exact (hs.congr_fun fun n ↦ by dsimp only [FB]; ring).tsum_eq
    have hA_hasSum : HasSum (fun i : ℕ ↦ (t i : ℂ) * analyticPart (fseq i) z) (h z) := by
      have hsumm : Summable (fun i : ℕ ↦ (t i : ℂ) * analyticPart (fseq i) z) :=
        hFA_summ.prod.congr hA_row
      have heq_sum : ∑' i : ℕ, (t i : ℂ) * analyticPart (fseq i) z = h z := by
        calc
          ∑' i : ℕ, (t i : ℂ) * analyticPart (fseq i) z
              = ∑' i : ℕ, ∑' n : ℕ, FA (i, n) := tsum_congr fun i ↦ (hA_row i).symm
          _ = ∑' n : ℕ, ∑' i : ℕ, FA (i, n) := hFA_summ.tsum_comm.symm
          _ = ∑' n : ℕ, aSeq n * z ^ n := tsum_congr fun n ↦ by
                dsimp only [FA]; rw [tsum_mul_right, haSeq_tsum n]
      rw [← heq_sum]
      exact hsumm.hasSum
    have hB_hasSum :
        HasSum (fun i : ℕ ↦ (t i : ℂ) * starRingEnd ℂ (coanalyticPart (fseq i) z))
          (starRingEnd ℂ (g z)) := by
      have hsumm : Summable (fun i : ℕ ↦ (t i : ℂ) * coanalyticPart (fseq i) z) :=
        hFB_summ.prod.congr hB_row
      have heq_sum : ∑' i : ℕ, (t i : ℂ) * coanalyticPart (fseq i) z = g z := by
        calc
          ∑' i : ℕ, (t i : ℂ) * coanalyticPart (fseq i) z
              = ∑' i : ℕ, ∑' n : ℕ, FB (i, n) := tsum_congr fun i ↦ (hB_row i).symm
          _ = ∑' n : ℕ, ∑' i : ℕ, FB (i, n) := hFB_summ.tsum_comm.symm
          _ = ∑' n : ℕ, bSeq n * z ^ n := tsum_congr fun n ↦ by
                dsimp only [FB]; rw [tsum_mul_right, hbSeq_tsum n]
      have hconj := (heq_sum ▸ hsumm.hasSum).map
        (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
      refine hconj.congr_fun fun i ↦ ?_
      simp [map_mul, Complex.conj_ofReal]
    have hcomb : HasSum (fun i : ℕ ↦ (t i : ℂ) * fseq i z) (h z + starRingEnd ℂ (g z)) :=
      (hA_hasSum.add hB_hasSum).congr_fun fun i ↦ by
        rw [(hf i).1.1.eqOn_analyticPart_add_conj hz, mul_add]
    exact (hsum z hz).unique hcomb
  obtain ⟨hfH, hA_tc, hB_tc⟩ := isInClassH_of_powerSeries_coeffs
    (by rfl) (by rfl) (by rfl) ha_lim hb_lim heqOn
  have halt : HasAlternatingForm f := by
    refine ⟨hfH, fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [hA_tc (m + 2), ha_norm (m + 2)]
    · rw [hB_tc (m + 1), hb_norm (m + 1)]
  rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt, coeffSumLeTwo_iff_tail hγ0 hγ1 hfH]
  let PA : ℕ × ℕ → ℝ := fun p ↦
    t p.1 * (coeffWeightA k lam γ (p.2 + 2) * ‖harmonicCoeffA (fseq p.1) (p.2 + 2)‖)
  let PB : ℕ × ℕ → ℝ := fun p ↦
    t p.1 * (coeffWeightB k lam γ (p.2 + 1) * ‖harmonicCoeffB (fseq p.1) (p.2 + 1)‖)
  have hPA_nn : ∀ p, 0 ≤ PA p := fun p ↦
    mul_nonneg (ht0 p.1)
      (mul_nonneg (coeffWeightA_nonneg k lam hγ1 (p.2 + 2)) (norm_nonneg _))
  have hPB_nn : ∀ p, 0 ≤ PB p := fun p ↦
    mul_nonneg (ht0 p.1)
      (mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (p.2 + 1)) (norm_nonneg _))
  have hPA_row : ∀ i : ℕ, ∑' m : ℕ, PA (i, m) =
      t i * ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖ :=
    fun i ↦ by dsimp only [PA]; exact tsum_mul_left
  have hPB_row : ∀ i : ℕ, ∑' m : ℕ, PB (i, m) =
      t i * ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖ :=
    fun i ↦ by dsimp only [PB]; exact tsum_mul_left
  have hPA_summ : Summable PA := by
    rw [summable_prod_of_nonneg hPA_nn]
    refine ⟨fun i ↦ (htail i).1.mul_left (t i), ?_⟩
    refine ht1.summable.of_nonneg_of_le
      (fun i ↦ tsum_nonneg fun m ↦ hPA_nn (i, m)) fun i ↦ ?_
    rw [hPA_row i]
    have hBnn : 0 ≤
        ∑' m, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖ :=
      tsum_nonneg fun m ↦
        mul_nonneg (coeffWeightB_nonneg k lam hγ0 hγ1 (m + 1)) (norm_nonneg _)
    nlinarith [(htail i).2.2, ht0 i]
  have hPB_summ : Summable PB := by
    rw [summable_prod_of_nonneg hPB_nn]
    refine ⟨fun i ↦ (htail i).2.1.mul_left (t i), ?_⟩
    refine ht1.summable.of_nonneg_of_le
      (fun i ↦ tsum_nonneg fun m ↦ hPB_nn (i, m)) fun i ↦ ?_
    rw [hPB_row i]
    have hAnn : 0 ≤
        ∑' m, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖ :=
      tsum_nonneg fun m ↦
        mul_nonneg (coeffWeightA_nonneg k lam hγ1 (m + 2)) (norm_nonneg _)
    nlinarith [(htail i).2.2, ht0 i]
  have hA_col : ∀ m : ℕ,
      ∑' i : ℕ, PA (i, m) = coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ := by
    intro m
    rw [hA_tc (m + 2), ha_norm (m + 2)]
    dsimp only [PA, A]
    rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ by ring
  have hB_col : ∀ m : ℕ,
      ∑' i : ℕ, PB (i, m) = coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ := by
    intro m
    rw [hB_tc (m + 1), hb_norm (m + 1)]
    dsimp only [PB, B]
    rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ by ring
  have hsa_f : Summable
      (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖) :=
    (hPA_summ.comp_injective Prod.swap_injective).prod.congr hA_col
  have hsb_f : Summable
      (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖) :=
    (hPB_summ.comp_injective Prod.swap_injective).prod.congr hB_col
  refine ⟨hsa_f, hsb_f, ?_⟩
  have hsumA : ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖ =
      ∑' i : ℕ, t i *
        (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) := by
    calc
      ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA f (m + 2)‖
          = ∑' m : ℕ, ∑' i : ℕ, PA (i, m) := tsum_congr fun m ↦ (hA_col m).symm
      _ = ∑' i : ℕ, ∑' m : ℕ, PA (i, m) := hPA_summ.tsum_comm
      _ = ∑' i : ℕ, t i *
            (∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) :=
          tsum_congr hPA_row
  have hsumB : ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖ =
      ∑' i : ℕ, t i *
        (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) := by
    calc
      ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB f (m + 1)‖
          = ∑' m : ℕ, ∑' i : ℕ, PB (i, m) := tsum_congr fun m ↦ (hB_col m).symm
      _ = ∑' i : ℕ, ∑' m : ℕ, PB (i, m) := hPB_summ.tsum_comm
      _ = ∑' i : ℕ, t i *
            (∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) :=
          tsum_congr hPB_row
  rw [hsumA, hsumB]
  have hsA_i : Summable (fun i : ℕ ↦
      t i * ∑' m : ℕ, coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) :=
    hPA_summ.prod.congr hPA_row
  have hsB_i : Summable (fun i : ℕ ↦
      t i * ∑' m : ℕ, coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) :=
    hPB_summ.prod.congr hPB_row
  rw [← hsA_i.tsum_add hsB_i, ← ht1.tsum_eq]
  refine (hsA_i.add hsB_i).tsum_le_tsum (fun i ↦ ?_) ht1.summable
  nlinarith [(htail i).2.2, ht0 i]

private lemma hasSum_ite_mul_pow (c z : ℂ) (m : ℕ) :
    HasSum (fun n : ℕ ↦ (if n = m then c else 0) * z ^ n) (c * z ^ m) :=
  (hasSum_ite_eq m (c * z ^ m)).congr_fun fun n ↦ by
    by_cases hn : n = m
    · subst hn; simp
    · simp [hn]

/-- Non-vacuity of `tsum_convex_comb_mem_classESHBar`: for all `k, lam : ℕ` and `0 ≤ γ < 1`,
there exists an injective sequence `fseq : ℕ → ℂ → ℂ` in
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ whose countable convex combination
with weights $t_i = 2^{-(i+1)}$ satisfies the convergence hypotheses `(hA)` and `(hB)` and
converges on $\mathbb{U}$ to a limit in
$\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$. -/
theorem tsum_convex_comb_nonvacuity {k lam : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ (fseq : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
      Function.Injective fseq ∧
      (∀ i : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (i + 1)) ∧
      HasSum (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) 1 ∧
      (∀ i : ℕ, IsInClassESHBar k lam γ (fseq i)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        Summable (fun n : ℕ ↦
          (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * ‖harmonicCoeffA (fseq i) n‖) * r ^ n)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        Summable (fun n : ℕ ↦
          (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * ‖harmonicCoeffB (fseq i) n‖) * r ^ n)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun i : ℕ ↦ (((1 / 2 : ℝ) ^ (i + 1) : ℝ) : ℂ) * fseq i z) (f z)) ∧
      IsInClassESHBar k lam γ f := by
  let t : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1)
  let a : ℕ → ℝ := fun i ↦ (2 * (1 + coeffWeightA k lam γ (i + 2)))⁻¹
  let b : ℕ → ℝ := fun i ↦ (2 * (1 + coeffWeightB k lam γ (i + 1)))⁻¹
  let fseq : ℕ → ℂ → ℂ := fun i z ↦
    z + ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ) * z ^ (i + 2)) +
      ((((-1 : ℝ) ^ i * b i : ℝ) : ℂ) * starRingEnd ℂ (z ^ (i + 1)))
  let aSeq : ℕ → ℕ → ℂ := fun i n ↦
    (if n = 1 then 1 else 0) +
      (if n = i + 2 then ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) else 0)
  let bSeq : ℕ → ℕ → ℂ := fun i n ↦
    if n = i + 1 then ((((-1 : ℝ) ^ i * b i : ℝ) : ℂ)) else 0
  have ha_pos : ∀ i : ℕ, 0 < a i := fun i ↦ by
    have hw := coeffWeightA_pos k lam hγ1 (by omega : 1 ≤ i + 2)
    dsimp only [a]; positivity
  have hb_pos : ∀ i : ℕ, 0 < b i := fun i ↦ by
    have hw := coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos i)
    dsimp only [b]; positivity
  have ha_le_one : ∀ i : ℕ, a i ≤ 1 := fun i ↦ by
    have hw := coeffWeightA_nonneg k lam hγ1 (i + 2)
    dsimp only [a]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hb_le_one : ∀ i : ℕ, b i ≤ 1 := fun i ↦ by
    have hw := coeffWeightB_nonneg k lam hγ0 hγ1 (i + 1)
    dsimp only [b]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hwa_le : ∀ i : ℕ, coeffWeightA k lam γ (i + 2) * a i ≤ 1 / 2 := fun i ↦ by
    have hw := coeffWeightA_pos k lam hγ1 (by omega : 1 ≤ i + 2)
    dsimp only [a]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hwb_le : ∀ i : ℕ, coeffWeightB k lam γ (i + 1) * b i ≤ 1 / 2 := fun i ↦ by
    have hw := coeffWeightB_pos k lam hγ0 hγ1 (Nat.succ_pos i)
    dsimp only [b]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hcoeffs : ∀ i : ℕ,
      IsInClassH (fseq i) ∧
        (∀ n : ℕ, harmonicCoeffA (fseq i) n = aSeq i n) ∧
        (∀ n : ℕ, harmonicCoeffB (fseq i) n = bSeq i n) := by
    intro i
    refine isInClassH_of_powerSeries_coeffs
      (by simp [aSeq]) (by simp [aSeq]) (by simp [bSeq]) ?_ ?_ (fun z _ ↦ ?_)
    · intro r _ _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 3)] with n hn
      have hn1 : n ≠ 1 := by omega
      have hni : n ≠ i + 2 := by omega
      simp [aSeq, hn1, hni]
    · intro r _ _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 2)] with n hn
      have hni : n ≠ i + 1 := by omega
      simp [bSeq, hni]
    · have hA1 : HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * z ^ n) z := by
        simpa using hasSum_ite_mul_pow 1 z 1
      have hA2 : HasSum
          (fun n : ℕ ↦ (if n = i + 2 then ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) else 0) *
            z ^ n)
          (((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) * z ^ (i + 2)) :=
        hasSum_ite_mul_pow _ z (i + 2)
      have hA : ∑' n : ℕ, aSeq i n * z ^ n =
          z + ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) * z ^ (i + 2) :=
        ((hA1.add hA2).congr_fun fun n ↦ by dsimp only [aSeq]; rw [add_mul]).tsum_eq
      have hB : ∑' n : ℕ, bSeq i n * z ^ n =
          ((((-1 : ℝ) ^ i * b i : ℝ) : ℂ)) * z ^ (i + 1) :=
        (hasSum_ite_mul_pow _ z (i + 1)).tsum_eq
      dsimp only
      rw [hA, hB, map_mul, Complex.conj_ofReal]
  have hA_tail : ∀ i m : ℕ,
      harmonicCoeffA (fseq i) (m + 2) =
        if m = i then ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) else 0 := by
    intro i m
    rw [(hcoeffs i).2.1 (m + 2)]
    have hne : m + 2 ≠ 1 := by omega
    simp [aSeq, hne]
  have hB_tail : ∀ i m : ℕ,
      harmonicCoeffB (fseq i) (m + 1) =
        if m = i then ((((-1 : ℝ) ^ i * b i : ℝ) : ℂ)) else 0 := by
    intro i m
    rw [(hcoeffs i).2.2 (m + 1)]
    simp [bSeq]
  have ht0 : ∀ i : ℕ, 0 ≤ t i := fun i ↦ by dsimp only [t]; positivity
  have ht1 : HasSum t 1 := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (1 / 2 : ℝ)
    have hval : (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hval] at hg
    exact hg.congr_fun fun i ↦ by dsimp only [t]; rw [pow_succ]
  have hf : ∀ i : ℕ, IsInClassESHBar k lam γ (fseq i) := by
    intro i
    have halt : HasAlternatingForm (fseq i) := by
      refine ⟨(hcoeffs i).1, fun m ↦ ?_, fun m ↦ ?_⟩
      · rw [hA_tail i m]
        by_cases hmi : m = i
        · subst hmi
          simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_of_pos (ha_pos m)]
        · simp [hmi]
      · rw [hB_tail i m]
        by_cases hmi : m = i
        · subst hmi
          simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
            abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hb_pos m)]
        · simp [hmi]
    rw [isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt,
      coeffSumLeTwo_iff_tail hγ0 hγ1 (hcoeffs i).1]
    have hAe : (fun m : ℕ ↦ coeffWeightA k lam γ (m + 2) * ‖harmonicCoeffA (fseq i) (m + 2)‖) =
        fun m : ℕ ↦ if m = i then coeffWeightA k lam γ (i + 2) * a i else 0 := by
      ext m
      rw [hA_tail i m]
      by_cases hmi : m = i
      · subst hmi
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos m)]
      · simp [hmi]
    have hBe : (fun m : ℕ ↦ coeffWeightB k lam γ (m + 1) * ‖harmonicCoeffB (fseq i) (m + 1)‖) =
        fun m : ℕ ↦ if m = i then coeffWeightB k lam γ (i + 1) * b i else 0 := by
      ext m
      rw [hB_tail i m]
      by_cases hmi : m = i
      · subst hmi
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos m)]
      · simp [hmi]
    rw [hAe, hBe]
    refine ⟨(hasSum_ite_eq i _).summable, (hasSum_ite_eq i _).summable, ?_⟩
    rw [(hasSum_ite_eq i _).tsum_eq, (hasSum_ite_eq i _).tsum_eq]
    linarith [hwa_le i, hwb_le i]
  have hinj : Function.Injective fseq := by
    intro i j hij
    by_contra hne
    have hcoeff := congrArg (fun g : ℂ → ℂ ↦ harmonicCoeffA g (i + 2)) hij
    rw [hA_tail i i, hA_tail j i] at hcoeff
    simp only [↓reduceIte, hne] at hcoeff
    have hnz : ((((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ)) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero, mul_eq_zero]
      rintro (hpow | ha0)
      · exact pow_ne_zero (i + 2) (by norm_num : (-1 : ℝ) ≠ 0) hpow
      · exact (ha_pos i).ne' ha0
    exact hnz hcoeff
  have hA_conv : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ (∑' i : ℕ, t i * ‖harmonicCoeffA (fseq i) n‖) * r ^ n) := by
    intro r hr
    refine (summable_nat_add_iff 2).mp ?_
    refine ht1.summable.of_nonneg_of_le (fun m ↦ mul_nonneg (tsum_nonneg fun i ↦
      mul_nonneg (ht0 i) (norm_nonneg _)) (pow_nonneg hr.1 _)) fun m ↦ ?_
    have hcol : (fun i : ℕ ↦ t i * ‖harmonicCoeffA (fseq i) (m + 2)‖) =
        fun i : ℕ ↦ if i = m then t m * a m else 0 := by
      ext i
      rw [hA_tail i m]
      by_cases him : i = m
      · subst him
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos i)]
      · simp [him, Ne.symm him]
    rw [hcol, (hasSum_ite_eq m (t m * a m)).tsum_eq]
    have h1 : t m * a m ≤ t m :=
      (mul_le_mul_of_nonneg_left (ha_le_one m) (ht0 m)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.1 _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1 hr.2.le) (ht0 m)).trans_eq (mul_one _))
  have hB_conv : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      Summable (fun n : ℕ ↦ (∑' i : ℕ, t i * ‖harmonicCoeffB (fseq i) n‖) * r ^ n) := by
    intro r hr
    refine (summable_nat_add_iff 1).mp ?_
    refine ht1.summable.of_nonneg_of_le (fun m ↦ mul_nonneg (tsum_nonneg fun i ↦
      mul_nonneg (ht0 i) (norm_nonneg _)) (pow_nonneg hr.1 _)) fun m ↦ ?_
    have hcol : (fun i : ℕ ↦ t i * ‖harmonicCoeffB (fseq i) (m + 1)‖) =
        fun i : ℕ ↦ if i = m then t m * b m else 0 := by
      ext i
      rw [hB_tail i m]
      by_cases him : i = m
      · subst him
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb_pos i)]
      · simp [him, Ne.symm him]
    rw [hcol, (hasSum_ite_eq m (t m * b m)).tsum_eq]
    have h1 : t m * b m ≤ t m :=
      (mul_le_mul_of_nonneg_left (hb_le_one m) (ht0 m)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr.1 _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1 hr.2.le) (ht0 m)).trans_eq (mul_one _))
  let f : ℂ → ℂ := fun z ↦ ∑' i : ℕ, (t i : ℂ) * fseq i z
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun i : ℕ ↦ (t i : ℂ) * fseq i z) (f z) := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
    have hsumm : Summable (fun i : ℕ ↦ (t i : ℂ) * fseq i z) := by
      refine ((ht1.summable.mul_right 3).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun i ↦ ?_).of_norm
      have hf_le : ‖fseq i z‖ ≤ 3 := by
        have h1 : ‖(((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ) * z ^ (i + 2)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, abs_of_pos (ha_pos i), norm_pow]
          exact (mul_le_mul (ha_le_one i) (pow_le_one₀ (norm_nonneg z) hz_le)
            (pow_nonneg (norm_nonneg z) _) zero_le_one).trans_eq (mul_one _)
        have h2 : ‖(((-1 : ℝ) ^ i * b i : ℝ) : ℂ) * starRingEnd ℂ (z ^ (i + 1))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, abs_of_pos (hb_pos i), Complex.norm_conj, norm_pow]
          exact (mul_le_mul (hb_le_one i) (pow_le_one₀ (norm_nonneg z) hz_le)
            (pow_nonneg (norm_nonneg z) _) zero_le_one).trans_eq (mul_one _)
        calc
          ‖fseq i z‖ ≤ ‖z + (((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ) * z ^ (i + 2)‖ +
              ‖(((-1 : ℝ) ^ i * b i : ℝ) : ℂ) * starRingEnd ℂ (z ^ (i + 1))‖ :=
            norm_add_le _ _
          _ ≤ (‖z‖ + ‖(((-1 : ℝ) ^ (i + 2) * a i : ℝ) : ℂ) * z ^ (i + 2)‖) +
              ‖(((-1 : ℝ) ^ i * b i : ℝ) : ℂ) * starRingEnd ℂ (z ^ (i + 1))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (1 + 1) + 1 := by linarith
          _ = 3 := by norm_num
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht0 i)]
      exact mul_le_mul_of_nonneg_left hf_le (ht0 i)
    exact hsumm.hasSum
  exact ⟨fseq, f, hinj, ht0, ht1, hf, hA_conv, hB_conv, hsum,
    tsum_convex_comb_mem_classESHBar hγ0 hγ1 ht0 ht1 hf hA_conv hB_conv hsum⟩

end Convexity

end Papers.arxiv_2510_20710
