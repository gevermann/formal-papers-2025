module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcilio Ferreira dos Santos,
   "Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian
   SIR Model", arXiv:2512.10331, https://arxiv.org/abs/2512.10331. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10331.Model

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Positivity, Invariance of `Ω`, and Global Forward Well-Posedness (`arXiv:2512.10331`)

Formalization of Section 2.4 (`lines 385–404`) of Marcílio Ferreira dos Santos, *Curvature-Weighted
Contact Networks: Spectral Reduction and Global Stability in a Markovian SIR Model*
(`arXiv:2512.10331`, `elsarticle-template-num.tex`), including the
exact condition `u ≤ γ` required for positive invariance of `Ω` and a compiling counterexample
when `u > γ`.

## Main declarations

- `Papers.arxiv_2512_10331.sir_nonneg_and_fst_le_one_on_Icc`: entrywise nonnegativity of `s, y`
  and `s ≤ 1` along solutions on `[0, b]` (without requiring `u ≤ γ`).
- `Papers.arxiv_2512_10331.sirInvariantRegion_mem_on_Icc`,
  `Papers.arxiv_2512_10331.sirInvariantRegion_positivelyInvariant`,
  `Papers.arxiv_2512_10331.sirInvariantRegion_positivelyInvariant_Ici`: positive invariance of
  `sirInvariantRegion ι` when `u ≤ γ`.
- `Papers.arxiv_2512_10331.sir_existsUnique_globalForward_sirInvariantRegion`,
  `Papers.arxiv_2512_10331.sir_exists_localSolutionOn_open`: global forward existence and
  uniqueness on `sirInvariantRegion ι` when `u ≤ γ`, and local maximal solutions on `Set.univ`.
- `Papers.arxiv_2512_10331.sirInvariantRegion_not_positivelyInvariant_of_gt`: counterexample
  showing trajectories starting at `(0, 1) ∈ Ω` exit `Ω` when `u > γ`.

## Source correspondence

- Section 2.4 (`lines 387–403`): `sirInvariantRegion_positivelyInvariant`,
  `sirInvariantRegion_positivelyInvariant_Ici`,
  `sir_existsUnique_globalForward_sirInvariantRegion`.

## Formalization notes

- Lemma 1 (Section 2.4, `lines 387–403`): Positive invariance of `Ω = {(s, y) ∈ [0, 1]^n ×
  [0, 1]^n : s_i + y_i ≤ 1}` under Equation (1) requires `u ≤ γ`, because `(s_i + y_i)' =
  (u - γ) y_i` whenever `s_i + y_i = 1`; when `u > γ`, trajectories starting at `(0, 1) ∈ Ω` exit
  `Ω` (`sirInvariantRegion_not_positivelyInvariant_of_gt`).
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10331

section InvarianceAndFlow

variable {ι : Type*} [Fintype ι]

private lemma coord_fst_hasDerivAt {M : Matrix ι ι ℝ} {β γ u : ℝ}
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (h : HasDerivAt sol (sirField M β γ u (sol t)) t) (i : ι) :
    HasDerivAt (fun τ ↦ (sol τ).1 i) ((sirField M β γ u (sol t)).1 i) t :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h) i

private lemma coord_snd_hasDerivAt {M : Matrix ι ι ℝ} {β γ u : ℝ}
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (h : HasDerivAt sol (sirField M β γ u (sol t)) t) (i : ι) :
    HasDerivAt (fun τ ↦ (sol τ).2 i) ((sirField M β γ u (sol t)).2 i) t :=
  hasDerivAt_pi.mp ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h) i

private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- Along any solution of `sirField` on `[0, b]` starting with `0 ≤ s(0) ≤ 1` and `0 ≤ y(0)`,
both components stay nonnegative and `s_i(t) ≤ 1` on `[0, b]` (no `u ≤ γ` needed). -/
theorem sir_nonneg_and_fst_le_one_on_Icc {M : Matrix ι ι ℝ} {β γ u b : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} (hcont : ContinuousOn sol (Icc 0 b))
    (hderiv : ∀ t ∈ Ioo 0 b, HasDerivAt sol (sirField M β γ u (sol t)) t)
    (hs0 : ∀ i, 0 ≤ (sol 0).1 i ∧ (sol 0).1 i ≤ 1) (hy0 : ∀ i, 0 ≤ (sol 0).2 i) :
    ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ (sol t).1 i ∧ (sol t).1 i ≤ 1 ∧ 0 ≤ (sol t).2 i := by
  have hs_nonneg : ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ (sol t).1 i := by
    intro t ht i
    let q : ℝ → ℝ := fun τ ↦ u + β * (M *ᵥ (sol τ).2) i
    have hq_cont : ContinuousOn q (Icc 0 b) := by
      have hsnd : ContinuousOn (fun τ ↦ (sol τ).2) (Icc 0 b) :=
        continuous_snd.comp_continuousOn hcont
      refine continuousOn_const.add (continuousOn_const.mul ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul ((continuous_apply j).comp_continuousOn hsnd)
    have hlow := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
      (f := fun τ ↦ (sol τ).1 i)
      (f' := fun τ ↦ u * (1 - (sol τ).1 i) - β * (sol τ).1 i * (M *ᵥ (sol τ).2) i)
      (q := q)
      (((continuous_apply i).comp continuous_fst).comp_continuousOn hcont |>.mono
        (Icc_subset_Icc le_rfl ht.2))
      (hq_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
      ((hq_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      (fun τ hτ ↦ by
        simpa only [sirField_fst_apply] using
          coord_fst_hasDerivAt (hderiv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) i)
      (fun τ _ ↦ by dsimp only [q]; linarith)
    exact (mul_nonneg (hs0 i).1 (Real.exp_pos _).le).trans hlow
  have hy_nonneg : ∀ t ∈ Icc 0 b, ∀ i, 0 ≤ (sol t).2 i := by
    have hbd : ∃ Smax : ℝ, 0 ≤ Smax ∧ ∀ t ∈ Icc 0 b, ∀ i, (sol t).1 i ≤ Smax := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
      refine ⟨max B 0, le_max_right _ _, fun t ht i ↦ ?_⟩
      have hnorm : ‖(sol t).1 i‖ ≤ B :=
        (norm_le_pi_norm (sol t).1 i).trans
          ((le_max_left _ _).trans (hB (sol t) ⟨t, ht, rfl⟩))
      exact (le_abs_self _).trans (hnorm.trans (le_max_left _ _))
    obtain ⟨Smax, hSmax_nn, hSmax⟩ := hbd
    let E : ℝ → ℝ := fun τ ↦ ∑ i, (min ((sol τ).2 i) 0) ^ 2
    have hE_cont : ContinuousOn E (Icc 0 b) := by
      refine continuousOn_finsetSum _ fun i _ ↦ ?_
      have hi : ContinuousOn (fun τ ↦ (sol τ).2 i) (Icc 0 b) :=
        ((continuous_apply i).comp continuous_snd).comp_continuousOn hcont
      exact (hi.inf continuousOn_const).pow 2
    have hE_deriv : ∀ τ ∈ Ioo 0 b, HasDerivAt E
        (∑ i, (2 * min ((sol τ).2 i) 0) *
          (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i - γ * (sol τ).2 i)) τ := by
      intro τ hτ
      exact HasDerivAt.fun_sum fun i _ ↦ by
        simpa only [Function.comp_def] using
          (hasDerivAt_sq_min_zero ((sol τ).2 i)).comp τ
            (by simpa only [sirField_snd_apply] using coord_snd_hasDerivAt (hderiv τ hτ) i)
    let C : ℝ := 2 * β * Smax * (∑ i, ∑ j, M i j) + 2 * |γ|
    have hE_le : ∀ τ ∈ Ioo 0 b, deriv E τ ≤ C * E τ := by
      intro τ hτ
      rw [(hE_deriv τ hτ).deriv]
      have hterm : ∀ i, (2 * min ((sol τ).2 i) 0) *
          (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i - γ * (sol τ).2 i) ≤
          (∑ j, (2 * β * Smax * M i j) * E τ) + 2 * |γ| * (min ((sol τ).2 i) 0) ^ 2 := by
        intro i
        let m := fun k : ι ↦ min ((sol τ).2 k) 0
        have hm_le0 : ∀ k, m k ≤ 0 := fun k ↦ min_le_right _ _
        have hmy : ∀ k, m k ≤ (sol τ).2 k := fun k ↦ min_le_left _ _
        have hsi_nn : 0 ≤ (sol τ).1 i := hs_nonneg τ (Ioo_subset_Icc_self hτ) i
        have hsi_le : (sol τ).1 i ≤ Smax := hSmax τ (Ioo_subset_Icc_self hτ) i
        have hsq_le : ∀ k, m k ^ 2 ≤ E τ := fun k ↦
          Finset.single_le_sum (f := fun j ↦ m j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have hsum_part : 2 * m i * (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i) ≤
            ∑ j, (2 * β * Smax * M i j) * E τ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hMij : 0 ≤ M i j := hM i j
          have hcoef_nn : 0 ≤ 2 * β * (sol τ).1 i * M i j := by positivity
          have h1 : 2 * m i * (β * (sol τ).1 i * (M i j * (sol τ).2 j)) =
              (2 * β * (sol τ).1 i * M i j) * (m i * (sol τ).2 j) := by ring
          have h2 : m i * (sol τ).2 j ≤ m i * m j :=
            mul_le_mul_of_nonpos_left (hmy j) (hm_le0 i)
          have h3 : m i * m j ≤ (m i ^ 2 + m j ^ 2) / 2 := by
            nlinarith [sq_nonneg (m i - m j)]
          have h4 : (m i ^ 2 + m j ^ 2) / 2 ≤ E τ := by
            linarith [hsq_le i, hsq_le j]
          have h5 : 2 * β * (sol τ).1 i * M i j ≤ 2 * β * Smax * M i j := by
            gcongr
          calc 2 * m i * (β * (sol τ).1 i * (M i j * (sol τ).2 j))
              = (2 * β * (sol τ).1 i * M i j) * (m i * (sol τ).2 j) := h1
            _ ≤ (2 * β * (sol τ).1 i * M i j) * E τ :=
                mul_le_mul_of_nonneg_left (h2.trans (h3.trans h4)) hcoef_nn
            _ ≤ (2 * β * Smax * M i j) * E τ :=
                mul_le_mul_of_nonneg_right h5 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hdiag : -(2 * m i * (γ * (sol τ).2 i)) ≤ 2 * |γ| * m i ^ 2 := by
          rcases le_total ((sol τ).2 i) 0 with hy_le | hy_ge
          · have hmeq : m i = (sol τ).2 i := min_eq_left hy_le
            have hle_abs : -γ ≤ |γ| := neg_le_abs γ
            rw [← hmeq]
            nlinarith [sq_nonneg (m i)]
          · have hmeq : m i = 0 := min_eq_right hy_ge
            simp [hmeq]
        have hsplit : 2 * m i * (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i - γ * (sol τ).2 i) =
            2 * m i * (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i) +
              (-(2 * m i * (γ * (sol τ).2 i))) := by ring
        rw [hsplit]
        exact add_le_add hsum_part hdiag
      calc ∑ i, (2 * min ((sol τ).2 i) 0) *
              (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i - γ * (sol τ).2 i)
          ≤ ∑ i, ((∑ j, (2 * β * Smax * M i j) * E τ) + 2 * |γ| * (min ((sol τ).2 i) 0) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = C * E τ := by
            rw [Finset.sum_add_distrib]
            simp only [← Finset.sum_mul, ← Finset.mul_sum, C, E]
            ring
    have hE0 : E 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [min_eq_right (hy0 i), zero_pow two_ne_zero]
    have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun τ hτ ↦ (hE_deriv τ hτ).differentiableAt) hE0
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_le
    intro t ht i
    have hsq0 : (min ((sol t).2 i) 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) i
        (Finset.mem_univ i)
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)
  have hs_le_one : ∀ t ∈ Icc 0 b, ∀ i, (sol t).1 i ≤ 1 := by
    intro t ht i
    have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
      (f := fun τ ↦ (sol τ).1 i - 1)
      (f' := fun τ ↦ u * (1 - (sol τ).1 i) - β * (sol τ).1 i * (M *ᵥ (sol τ).2) i)
      (q := fun _ ↦ -u)
      ((((continuous_apply i).comp continuous_fst).comp_continuousOn hcont |>.mono
        (Icc_subset_Icc le_rfl ht.2)).sub continuousOn_const)
      continuousOn_const intervalIntegrable_const
      (fun τ hτ ↦ by
        simpa only [sirField_fst_apply] using
          (coord_fst_hasDerivAt (hderiv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) i).sub_const 1)
      (fun τ hτ ↦ by
        have hτb : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
        have hsτ : 0 ≤ (sol τ).1 i := hs_nonneg τ hτb i
        have hMτ : 0 ≤ (M *ᵥ (sol τ).2) i :=
          Matrix.mulVec_nonneg hM (fun j ↦ hy_nonneg τ hτb j) i
        have hprod : 0 ≤ β * (sol τ).1 i * (M *ᵥ (sol τ).2) i :=
          mul_nonneg (mul_nonneg hβ hsτ) hMτ
        linarith)
    have h0le : ((sol 0).1 i - 1) * Real.exp (∫ _ in (0 : ℝ)..t, -u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs0 i).2) (Real.exp_pos _).le
    linarith
  exact fun t ht i ↦ ⟨hs_nonneg t ht i, hs_le_one t ht i, hy_nonneg t ht i⟩

/-- Repaired Lemma (§2.4, `lines 387–403`): When `u ≤ γ`, any solution of `sirField` on `[0, b]`
starting in `sirInvariantRegion ι` stays in `sirInvariantRegion ι` on `[0, b]`. -/
theorem sirInvariantRegion_mem_on_Icc {M : Matrix ι ι ℝ} {β γ u b : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 ≤ β) (hu : 0 ≤ u) (huy : u ≤ γ)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} (hcont : ContinuousOn sol (Icc 0 b))
    (hderiv : ∀ t ∈ Ioo 0 b, HasDerivAt sol (sirField M β γ u (sol t)) t)
    (h0 : sol 0 ∈ sirInvariantRegion ι) :
    ∀ t ∈ Icc 0 b, sol t ∈ sirInvariantRegion ι := by
  rw [mem_sirInvariantRegion_iff] at h0
  have hbounds := sir_nonneg_and_fst_le_one_on_Icc hM hβ hu hcont hderiv
    (fun i ↦ ⟨(h0 i).1, (by linarith [(h0 i).2.1, (h0 i).2.2] : (sol 0).1 i ≤ 1)⟩)
    (fun i ↦ (h0 i).2.1)
  intro t ht
  rw [mem_sirInvariantRegion_iff]
  intro i
  refine ⟨(hbounds t ht i).1, (hbounds t ht i).2.2, ?_⟩
  have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1
    (f := fun τ ↦ (sol τ).1 i + (sol τ).2 i - 1)
    (f' := fun τ ↦ u * (1 - (sol τ).1 i) - γ * (sol τ).2 i)
    (q := fun _ ↦ -u)
    (((((continuous_apply i).comp continuous_fst).comp_continuousOn hcont |>.mono
      (Icc_subset_Icc le_rfl ht.2)).add
      (((continuous_apply i).comp continuous_snd).comp_continuousOn hcont |>.mono
      (Icc_subset_Icc le_rfl ht.2))).sub continuousOn_const)
    continuousOn_const intervalIntegrable_const
    (fun τ hτ ↦ by
      have hd1 := coord_fst_hasDerivAt (hderiv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) i
      have hd2 := coord_snd_hasDerivAt (hderiv τ ⟨hτ.1, hτ.2.trans_le ht.2⟩) i
      exact ((hd1.add hd2).sub_const 1).congr_deriv
        (by simp only [sirField_fst_apply, sirField_snd_apply]; ring))
    (fun τ hτ ↦ by
      have hτb : τ ∈ Icc 0 b := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      have hyτ : 0 ≤ (sol τ).2 i := (hbounds τ hτb i).2.2
      have hsub : (u - γ) * (sol τ).2 i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hyτ
      linarith)
  have h0le : ((sol 0).1 i + (sol 0).2 i - 1) * Real.exp (∫ _ in (0 : ℝ)..t, -u) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h0 i).2.2) (Real.exp_pos _).le
  linarith

/-- Positive invariance of `sirInvariantRegion ι` under any forward solution of `sirField M β γ u`
on `[0, T)` when `u ≤ γ`. -/
theorem sirInvariantRegion_positivelyInvariant {M : Matrix ι ι ℝ} {β γ u T : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 ≤ β) (hu : 0 ≤ u) (huy : u ≤ γ)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} (h0 : sol 0 ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt sol (sirField M β γ u (sol t)) (Ici 0) t) :
    ∀ t ∈ Ico 0 T, sol t ∈ sirInvariantRegion ι := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn sol (Icc 0 t) := fun s hs ↦
    ((hderiv s (hsub hs)).continuousWithinAt).mono Icc_subset_Ici_self
  have hd_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt sol (sirField M β γ u (sol s)) s := fun s hs ↦
    (hderiv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt (Ici_mem_nhds hs.1)
  exact sirInvariantRegion_mem_on_Icc hM hβ hu huy hcont hd_Ioo h0 t ⟨ht.1, le_rfl⟩

/-- Positive invariance of `sirInvariantRegion ι` on `[0, ∞)` when `u ≤ γ`. -/
theorem sirInvariantRegion_positivelyInvariant_Ici {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 ≤ β) (hu : 0 ≤ u) (huy : u ≤ γ)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)} (h0 : sol 0 ∈ sirInvariantRegion ι)
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt sol (sirField M β γ u (sol t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι := fun t ht ↦
  sirInvariantRegion_positivelyInvariant (T := t + 1) hM hβ hu huy h0
    (fun s hs ↦ hderiv s hs.1) t ⟨ht, by linarith⟩

/-- Global forward existence and uniqueness on `sirInvariantRegion ι` when `u ≤ γ`: every initial
state `x₀ ∈ sirInvariantRegion ι` admits a unique global forward solution on `[0, ∞)` staying inside
`sirInvariantRegion ι`. -/
theorem sir_existsUnique_globalForward_sirInvariantRegion {M : Matrix ι ι ℝ} {β γ u : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hβ : 0 ≤ β) (hu : 0 ≤ u) (huy : u ≤ γ)
    {x₀ : (ι → ℝ) × (ι → ℝ)} (hx₀ : x₀ ∈ sirInvariantRegion ι) :
    ∃ sol : ℝ → (ι → ℝ) × (ι → ℝ),
      sol 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι ∧
        HasDerivAt sol (sirField M β γ u (sol t)) t) ∧
      ∀ alt : ℝ → (ι → ℝ) × (ι → ℝ), alt 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt alt (sirField M β γ u (alt t)) (Ici 0) t) →
        EqOn alt sol (Ici 0) := by
  have hv_c1 : ContDiffOn ℝ 1 (sirField M β γ u) univ :=
    (sirField_contDiff M β γ u).of_le (by norm_num) |>.contDiffOn
  obtain ⟨sol, h0, hsol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hv_c1 (mem_univ x₀) (isCompact_sirInvariantRegion ι) (subset_univ _)
    (fun T γc _ hγ0 hγ t ht ↦
      sirInvariantRegion_positivelyInvariant hM hβ hu huy (hγ0 ▸ hx₀)
        (fun s hs ↦ (hγ s hs).2) t ht)
  exact ⟨sol, h0, fun t ht ↦ ⟨(hsol t ht).2.1, (hsol t ht).2.2⟩,
    fun alt halt0 halt ↦ huniq alt halt0 fun t ht ↦ ⟨mem_univ _, halt t ht⟩⟩

/-- Maximal open-interval solution of `sirField M β γ u` through any `x₀` (valid for arbitrary
parameters `β, γ, u`). -/
theorem sir_exists_localSolutionOn_open (M : Matrix ι ι ℝ) (β γ u : ℝ)
    (x₀ : (ι → ℝ) × (ι → ℝ)) :
    ∃ (J : Set ℝ) (sol : ℝ → (ι → ℝ) × (ι → ℝ)),
      IsOpen J ∧ (0 : ℝ) ∈ J ∧ sol 0 = x₀ ∧
      ∀ t ∈ J, HasDerivAt sol (sirField M β γ u (sol t)) t := by
  have hv_c1 : ContDiffOn ℝ 1 (sirField M β γ u) univ :=
    (sirField_contDiff M β γ u).of_le (by norm_num) |>.contDiffOn
  obtain ⟨J, sol, hJ, _, h0J, hsol0, hsol, _⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv_c1 (mem_univ x₀)
  exact ⟨J, sol, hJ, h0J, hsol0, fun t ht ↦ (hsol t ht).2⟩

/-- Source erratum counterexample (§2.4, `lines 387–403`): when `u > γ` (here `M = 0`, `β = 1`,
`γ = 1`, `u = 2`), the explicit trajectory `s(t) = 1 - exp(-2t)`, `y(t) = exp(-t)` starts at
`(0, 1) ∈ sirInvariantRegion (Fin 1)` and solves `sirField` globally on `ℝ`, yet exits
`sirInvariantRegion (Fin 1)` at `t = Real.log 2` (`s(ln 2) + y(ln 2) = 5/4 > 1`). -/
theorem sirInvariantRegion_not_positivelyInvariant_of_gt :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let sol : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
      fun t ↦ (fun _ ↦ 1 - Real.exp (-2 * t), fun _ ↦ Real.exp (-t))
    sol 0 ∈ sirInvariantRegion (Fin 1) ∧
    (∀ t : ℝ, HasDerivAt sol (sirField M 1 1 2 (sol t)) t) ∧
    sol (Real.log 2) ∉ sirInvariantRegion (Fin 1) := by
  intro M sol
  refine ⟨?_, fun t ↦ ?_, fun hmem ↦ ?_⟩
  · rw [mem_sirInvariantRegion_iff]
    intro i
    dsimp [sol]
    norm_num
  · have hs : HasDerivAt (fun τ : ℝ ↦ (1 - Real.exp (-2 * τ) : ℝ)) (2 * Real.exp (-2 * t)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (-2 : ℝ) * τ) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact (h1.exp.const_sub 1).congr_deriv (by ring)
    have hy : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine (hasDerivAt_pi.mpr fun _ ↦ ?_).prodMk (hasDerivAt_pi.mpr fun _ ↦ ?_)
    · simp only [sol, M, sirField_fst_apply, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, sub_zero]
      exact hs.congr_deriv (by ring)
    · simp only [sol, M, sirField_snd_apply, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, zero_sub]
      exact hy.congr_deriv (by ring)
  · rw [mem_sirInvariantRegion_iff] at hmem
    have hsum := (hmem 0).2.2
    dsimp [sol] at hsum
    have hlog1 : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log two_pos]
    have hlog2 : Real.exp (-2 * Real.log 2) = (4 : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) * Real.log 2 = (-Real.log 2) * 2 by ring, Real.exp_mul, hlog1]
      norm_num
    linarith

end InvarianceAndFlow

end Papers.arxiv_2512_10331
