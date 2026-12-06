module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsalan Hojjat Ansari, Olaoluwa Jeremiah
   Omidire, "Convergence of C-Class Enriched Hardy-Rogers Contractions in some Banach Spaces",
   arXiv:2506.17806v1, https://arxiv.org/abs/2506.17806v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2506_17806.Contractions

/-!
# Fixed-Point and Common Fixed-Point Theorems for $C$-Class Enriched Contractions

Convergence of Schaefer and Jungck–Schaefer iterations, existence and uniqueness of fixed points
and common fixed points on real Banach spaces, and non-degenerate 2D Euclidean Banach-space
witnesses for Ansari and Omidire, *Convergence of $C$-class Enriched Hardy–Rogers Contractions
in Some Banach Spaces* (`arXiv:2506.17806`).

## Main declarations

- `Papers.arxiv_2506_17806.schaeferIterate`: the Schaefer/Krasnoselskii iteration of parameter
  $\delta \ge 0$, with `schaeferIterate_def`, `schaeferIterate_apply`, `schaeferIterate_zero`,
  and `schaeferIterate_succ`.
- `Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction`,
  `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction`:
  fixed-point convergence and uniqueness for enriched Hardy–Rogers $C$-class contractions.
- `Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersContraction`,
  `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersContraction`: Theorem 2.12
  corollaries for ordinary enriched Hardy–Rogers contractions.
- `Papers.arxiv_2506_17806.exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction`,
  `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`:
  common fixed-point convergence and uniqueness for enriched Jungck-type Hardy–Rogers $C$-class
  contractions.
- `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_continuous`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isClosed_range`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_delta_zero`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_continuousAffineMap`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction`:
  specializations and Theorem 2.13 corollary for commuting pairs.
- `Papers.arxiv_2506_17806.e₀`, `Papers.arxiv_2506_17806.e₀_ne_zero`,
  `Papers.arxiv_2506_17806.reflectAffine2D`, `Papers.arxiv_2506_17806.dilateAffine2D`,
  `Papers.arxiv_2506_17806.isEnrichedHardyRogersCClassContraction_reflectAffine2D`,
  `Papers.arxiv_2506_17806.isEnrichedHardyRogersContraction_reflectAffine2D`,
  `Papers.arxiv_2506_17806.not_exists_isEnrichedHardyRogersCClassContraction_zero_reflectAffine2D`,
  `Papers.arxiv_2506_17806.existsUnique_fixedPt_reflectAffine2D`,
  `Papers.arxiv_2506_17806.existsUnique_fixedPt_reflectAffine2D_enriched`,
  `Papers.arxiv_2506_17806.fixedPt_reflectAffine2D_eq`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersCClassContraction_dilate_reflect`,
  `Papers.arxiv_2506_17806.isEnrichedJungckHardyRogersContraction_dilate_reflect`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_dilate_reflect`,
  `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_dilate_reflect_enriched`,
  `Papers.arxiv_2506_17806.commonFixedPt_dilate_reflect_eq`:
  non-degenerate 2D Euclidean Banach-space witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- `MANUSCRIPT_ANSARI_OMIDIRE__1_.tex` (`arXiv:2506.17806`):
  - Section 2, Theorem 2.12 (lines 240–243):
    `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersContraction`,
    `Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersContraction`.
  - Section 2, Theorem 2.13 (lines 245–250):
    `Papers.arxiv_2506_17806.existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction`.
  - Section 4, Theorem 4.1 (lines 310–504):
    `Papers.arxiv_2506_17806.schaeferIterate`,
    `Papers.arxiv_2506_17806.tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction`,
    `Papers.arxiv_2506_17806.existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction`.
  - Section 4, Theorem 4.2 (lines 505–695):
    `Papers.arxiv_2506_17806.exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction`,
    `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`,
    and its specializations.
-/

public section

namespace Papers.arxiv_2506_17806

open Metric Set Filter Function
open scoped Topology

section ConvergenceEngine

private lemma sum5_nonneg {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i)
    {a0 a1 a2 a3 a4 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) :
    0 ≤ c 0 * a0 + c 1 * a1 + c 2 * a2 + c 3 * a3 + c 4 * a4 := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hc3 := hc 3
  have hc4 := hc 4
  positivity

private lemma sum5_c24_le {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    c 2 + c 4 ≤ 1 := by
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by simpa [Fin.sum_univ_five] using hsum
  linarith [hc 0, hc 1, hc 3]

private lemma sum5_c023_le {c : Fin 5 → ℝ} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    c 0 + c 2 + c 3 ≤ 1 := by
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by simpa [Fin.sum_univ_five] using hsum
  linarith [hc 1, hc 4]

private lemma eq_zero_of_le_of_apply_le {G : ℝ → ℝ → ℝ} {ψ φ : ℝ → ℝ} {L M : ℝ}
    (hG : IsCClassFunction G) (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ)
    (hM0 : 0 ≤ M) (hML : M ≤ L) (hle : ψ L ≤ G (ψ M) (φ M)) : L = 0 :=
  (eq_zero_of_tendsto_le_of_isAlteringDistance hG hψ hφ
    (fun _ ↦ hM0.trans hML) (fun _ ↦ hM0)
    tendsto_const_nhds tendsto_const_nhds hML (Eventually.of_forall fun _ ↦ hle)).1

private lemma iter_smul_succ_eq {B : Type*} [AddCommGroup B] [Module ℝ B] {δ : ℝ} (hδ : 0 ≤ δ)
    {y f_u : ℕ → B} (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (n : ℕ) :
    (1 + δ) • y (n + 1) = δ • y n + f_u n := by
  have h1 : 1 + δ ≠ 0 := by linarith
  have hc1 : (1 + δ) * (1 - 1 / (1 + δ)) = δ := by
    field_simp
    ring
  have hc2 : (1 + δ) * (1 / (1 + δ)) = 1 := mul_one_div_cancel h1
  rw [hy n, smul_add, smul_smul, smul_smul, hc1, hc2, one_smul]

private lemma iter_sub_fu_eq {B : Type*} [AddCommGroup B] [Module ℝ B] {δ : ℝ} (hδ : 0 ≤ δ)
    {y f_u : ℕ → B} (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (a b : ℕ) :
    y a - f_u b = (y a - y (b + 1)) + δ • (y b - y (b + 1)) := by
  have hsucc := iter_smul_succ_eq hδ hy b
  have hfu : f_u b = (1 + δ) • y (b + 1) - δ • y b := eq_sub_of_add_eq' hsucc.symm
  rw [hfu, smul_sub, add_smul, one_smul]
  abel

private lemma iter_smul_sub_eq {B : Type*} [AddCommGroup B] [Module ℝ B] {δ : ℝ} (hδ : 0 ≤ δ)
    {y f_u : ℕ → B} (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (n m : ℕ) :
    (1 + δ) • (y (n + 1) - y (m + 1)) = δ • (y n - y m) + (f_u n - f_u m) := by
  rw [smul_sub, iter_smul_succ_eq hδ hy n, iter_smul_succ_eq hδ hy m, smul_sub]
  abel

private lemma iter_norm_sub_fu_self {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} (hδ : 0 ≤ δ) {y f_u : ℕ → B}
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n) (n : ℕ) :
    ‖y n - f_u n‖ = (1 + δ) * ‖y n - y (n + 1)‖ := by
  have hvec : y n - f_u n = (1 + δ) • (y n - y (n + 1)) := by
    rw [iter_sub_fu_eq hδ hy n n, add_smul, one_smul]
  rw [hvec, norm_smul, Real.norm_of_nonneg (by linarith)]

private lemma iter_norm_succ_sub_fu {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} (hδ : 0 ≤ δ) {y f_u : ℕ → B}
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n) (n : ℕ) :
    ‖y (n + 1) - f_u n‖ = δ * ‖y n - y (n + 1)‖ := by
  have hvec : y (n + 1) - f_u n = δ • (y n - y (n + 1)) := by
    rw [iter_sub_fu_eq hδ hy (n + 1) n, sub_self, zero_add]
  rw [hvec, norm_smul, Real.norm_of_nonneg hδ]

private lemma iter_norm_sub_fu_succ_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} (hδ : 0 ≤ δ) {y f_u : ℕ → B}
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n) (n : ℕ) :
    ‖y n - f_u (n + 1)‖ ≤ ‖y n - y (n + 1)‖ + (1 + δ) * ‖y (n + 1) - y (n + 2)‖ := by
  have hsplit : y n - f_u (n + 1) = (y n - y (n + 1)) + (y (n + 1) - f_u (n + 1)) := by abel
  calc
    ‖y n - f_u (n + 1)‖ ≤ ‖y n - y (n + 1)‖ + ‖y (n + 1) - f_u (n + 1)‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ = ‖y n - y (n + 1)‖ + (1 + δ) * ‖y (n + 1) - y (n + 2)‖ := by
      rw [iter_norm_sub_fu_self hδ hy (n + 1)]

private lemma iter_norm_le_of_ineq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {y f_u : ℕ → B}
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (hineq : ∀ n m,
      let R := c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
        c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖
      ψ ‖δ • (y n - y m) + (f_u n - f_u m)‖ ≤ G (ψ R) (φ R))
    (n m : ℕ) :
    (1 + δ) * ‖y (n + 1) - y (m + 1)‖ ≤
      c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
        c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖ := by
  have hR_nn : 0 ≤ c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
      c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖ :=
    sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hle := le_of_apply_le_of_isAlteringDistance hG hψ hφ (norm_nonneg _) hR_nn (hineq n m)
  rwa [← iter_smul_sub_eq hδ hy n m, norm_smul, Real.norm_of_nonneg (by linarith)] at hle

private lemma iter_step_antitone {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {y f_u : ℕ → B}
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (hineq : ∀ n m,
      let R := c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
        c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖
      ψ ‖δ • (y n - y m) + (f_u n - f_u m)‖ ≤ G (ψ R) (φ R)) :
    ∀ n, ‖y (n + 1) - y (n + 2)‖ ≤ ‖y n - y (n + 1)‖ := by
  intro n
  let d0 : ℝ := ‖y n - y (n + 1)‖
  let d1 : ℝ := ‖y (n + 1) - y (n + 2)‖
  have hnorm_le := iter_norm_le_of_ineq hδ hc hψ hφ hG hy hineq
  have h1 := hnorm_le n (n + 1)
  have h2 := hnorm_le (n + 1) n
  have h1' : (1 + δ) * d1 ≤ c 0 * d0 + c 1 * ((1 + δ) * d0) +
      c 2 * (d0 + (1 + δ) * d1) + c 3 * (δ * d0) + c 4 * ((1 + δ) * d1) := by
    refine h1.trans ?_
    rw [iter_norm_sub_fu_self hδ hy n, iter_norm_succ_sub_fu hδ hy n,
      iter_norm_sub_fu_self hδ hy (n + 1)]
    gcongr
    · exact hc 2
    · exact iter_norm_sub_fu_succ_le hδ hy n
  have h2' : (1 + δ) * d1 ≤ c 0 * d0 + c 1 * ((1 + δ) * d1) +
      c 2 * (δ * d0) + c 3 * (d0 + (1 + δ) * d1) + c 4 * ((1 + δ) * d0) := by
    rw [norm_sub_rev (y (n + 1 + 1)) (y (n + 1)), add_assoc,
      norm_sub_rev (y (n + 1)) (y n)] at h2
    refine h2.trans ?_
    rw [iter_norm_sub_fu_self hδ hy (n + 1), iter_norm_succ_sub_fu hδ hy n,
      iter_norm_sub_fu_self hδ hy n]
    gcongr
    · exact hc 3
    · exact iter_norm_sub_fu_succ_le hδ hy n
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by simpa [Fin.sum_univ_five] using hsum
  have hadd := add_le_add h1' h2'
  have hl : (1 + δ) * (1 + c 0) * d1 =
      2 * ((1 + δ) * d1) - (c 1 * ((1 + δ) * d1) + c 2 * ((1 + δ) * d1) +
        c 3 * ((1 + δ) * d1) + c 4 * ((1 + δ) * d1)) := by
    rw [show c 1 * ((1 + δ) * d1) + c 2 * ((1 + δ) * d1) + c 3 * ((1 + δ) * d1) +
        c 4 * ((1 + δ) * d1) = (c 1 + c 2 + c 3 + c 4) * ((1 + δ) * d1) by ring,
      show c 1 + c 2 + c 3 + c 4 = 1 - c 0 by linarith]
    ring
  have hr : (2 * c 0 + (1 + δ) * (1 - c 0)) * d0 =
      c 0 * d0 + c 1 * ((1 + δ) * d0) + c 2 * d0 + c 3 * (δ * d0) +
        (c 0 * d0 + c 2 * (δ * d0) + c 3 * d0 + c 4 * ((1 + δ) * d0)) := by
    rw [show 1 - c 0 = c 1 + c 2 + c 3 + c 4 by linarith]
    ring
  have hcomb : (1 + δ) * (1 + c 0) * d1 ≤ (2 * c 0 + (1 + δ) * (1 - c 0)) * d0 := by
    linarith
  have hcoeff_le : 2 * c 0 + (1 + δ) * (1 - c 0) ≤ (1 + δ) * (1 + c 0) := by
    nlinarith [hc 0]
  have hd0_nn : 0 ≤ d0 := norm_nonneg _
  have hpos : 0 < (1 + δ) * (1 + c 0) := by nlinarith [hc 0]
  have hmul : (1 + δ) * (1 + c 0) * d1 ≤ (1 + δ) * (1 + c 0) * d0 :=
    hcomb.trans (mul_le_mul_of_nonneg_right hcoeff_le hd0_nn)
  exact le_of_mul_le_mul_left hmul hpos

private lemma iter_step_subseq_zero {δ : ℝ} (hδ : 0 ≤ δ) {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    (d R : ℕ → ℝ) {r : ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_ant : Antitone d)
    (hd_lim : Tendsto d atTop (𝓝 r)) (hR_nn : ∀ n, 0 ≤ R n)
    (hR_le : ∀ n, R n ≤ (1 + δ) * d n)
    (hR_ineq : ∀ n, ψ ((1 + δ) * d (n + 1)) ≤ G (ψ (R n)) (φ (R n))) :
    r = 0 := by
  have hmem : ∀ n, R n ∈ Icc 0 ((1 + δ) * d 0) := fun n ↦
    ⟨hR_nn n, (hR_le n).trans (mul_le_mul_of_nonneg_left (hd_ant (Nat.zero_le n)) (by linarith))⟩
  obtain ⟨M, _, σ, hσ, hRσ⟩ := isCompact_Icc.tendsto_subseq hmem
  have hdσ : Tendsto (fun k ↦ (1 + δ) * d (σ k)) atTop (𝓝 ((1 + δ) * r)) :=
    (tendsto_const_nhds (x := 1 + δ)).mul (hd_lim.comp hσ.tendsto_atTop)
  have hdσ1 : Tendsto (fun k ↦ (1 + δ) * d (σ k + 1)) atTop (𝓝 ((1 + δ) * r)) :=
    (tendsto_const_nhds (x := 1 + δ)).mul
      (hd_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.le_succ (σ k)) hσ.tendsto_atTop))
  have hML : M ≤ (1 + δ) * r := le_of_tendsto_of_tendsto hRσ hdσ (Eventually.of_forall fun k ↦
    hR_le (σ k))
  have hzero := eq_zero_of_tendsto_le_of_isAlteringDistance hG hψ hφ
    (fun k ↦ mul_nonneg (by linarith) (hd_nn (σ k + 1)))
    (fun k ↦ hR_nn (σ k)) hdσ1 hRσ hML (Eventually.of_forall fun k ↦ hR_ineq (σ k))
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  exact (mul_eq_zero.mp hzero.1).resolve_left h1δ.ne'

private lemma iter_step_tendsto_zero {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {y f_u : ℕ → B}
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (hineq : ∀ n m,
      let R := c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
        c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖
      ψ ‖δ • (y n - y m) + (f_u n - f_u m)‖ ≤ G (ψ R) (φ R)) :
    Tendsto (fun n ↦ ‖y n - y (n + 1)‖) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun n ↦ ‖y n - y (n + 1)‖
  have hd_ant : Antitone d :=
    antitone_nat_of_succ_le (iter_step_antitone hδ hc hsum hψ hφ hG hy hineq)
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ norm_nonneg _
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nn n⟩
  have hd_lim : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hd_ant hd_bdd
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by simpa [Fin.sum_univ_five] using hsum
  have hr_eq : ⨅ n, d n = 0 := by
    rcases le_total (c 2) (c 3) with h23 | h32
    · let R1 : ℕ → ℝ := fun n ↦
        c 0 * ‖y n - y (n + 1)‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u (n + 1)‖ +
          c 3 * ‖y (n + 1) - f_u n‖ + c 4 * ‖y (n + 1) - f_u (n + 1)‖
      refine iter_step_subseq_zero hδ hψ hφ hG d R1 hd_nn hd_ant hd_lim
        (fun _ ↦ sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) (norm_nonneg _))
        (fun n ↦ ?_) (fun n ↦ ?_)
      · calc
          R1 n ≤ c 0 * d n + c 1 * ((1 + δ) * d n) + c 2 * (d n + (1 + δ) * d (n + 1)) +
              c 3 * (δ * d n) + c 4 * ((1 + δ) * d (n + 1)) := by
            dsimp only [R1, d]
            rw [iter_norm_sub_fu_self hδ hy n, iter_norm_succ_sub_fu hδ hy n,
              iter_norm_sub_fu_self hδ hy (n + 1)]
            gcongr
            · exact hc 2
            · exact iter_norm_sub_fu_succ_le hδ hy n
          _ ≤ (c 0 + c 1 * (1 + δ) + c 2 * (2 + δ) + c 3 * δ + c 4 * (1 + δ)) * d n := by
            have hd1 : d (n + 1) ≤ d n := hd_ant (Nat.le_succ n)
            have hc2 := hc 2
            have hc4 := hc 4
            nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ c 2 * (1 + δ) by positivity),
              mul_le_mul_of_nonneg_left hd1 (show 0 ≤ c 4 * (1 + δ) by positivity)]
          _ ≤ (1 + δ) * d n := by
            refine mul_le_mul_of_nonneg_right ?_ (hd_nn n)
            nlinarith [hc 0, hc 1, hc 2, hc 3, hc 4]
      · have hI := hineq n (n + 1)
        rwa [← iter_smul_sub_eq hδ hy n (n + 1), norm_smul,
          Real.norm_of_nonneg (by linarith)] at hI
    · let R2 : ℕ → ℝ := fun n ↦
        c 0 * ‖y (n + 1) - y n‖ + c 1 * ‖y (n + 1) - f_u (n + 1)‖ + c 2 * ‖y (n + 1) - f_u n‖ +
          c 3 * ‖y n - f_u (n + 1)‖ + c 4 * ‖y n - f_u n‖
      refine iter_step_subseq_zero hδ hψ hφ hG d R2 hd_nn hd_ant hd_lim
        (fun _ ↦ sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) (norm_nonneg _))
        (fun n ↦ ?_) (fun n ↦ ?_)
      · calc
          R2 n ≤ c 0 * d n + c 1 * ((1 + δ) * d (n + 1)) + c 2 * (δ * d n) +
              c 3 * (d n + (1 + δ) * d (n + 1)) + c 4 * ((1 + δ) * d n) := by
            dsimp only [R2, d]
            rw [norm_sub_rev (y (n + 1)) (y n), iter_norm_sub_fu_self hδ hy (n + 1),
              iter_norm_succ_sub_fu hδ hy n, iter_norm_sub_fu_self hδ hy n]
            gcongr
            · exact hc 3
            · exact iter_norm_sub_fu_succ_le hδ hy n
          _ ≤ (c 0 + c 1 * (1 + δ) + c 2 * δ + c 3 * (2 + δ) + c 4 * (1 + δ)) * d n := by
            have hd1 : d (n + 1) ≤ d n := hd_ant (Nat.le_succ n)
            have hc1 := hc 1
            have hc3 := hc 3
            nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ c 1 * (1 + δ) by positivity),
              mul_le_mul_of_nonneg_left hd1 (show 0 ≤ c 3 * (1 + δ) by positivity)]
          _ ≤ (1 + δ) * d n := by
            refine mul_le_mul_of_nonneg_right ?_ (hd_nn n)
            nlinarith [hc 0, hc 1, hc 2, hc 3, hc 4]
      · have hI := hineq (n + 1) n
        rw [← iter_smul_sub_eq hδ hy (n + 1) n, norm_smul, Real.norm_of_nonneg (by linarith),
          norm_sub_rev (y (n + 1 + 1)) (y (n + 1))] at hI
        exact hI
  rwa [hr_eq] at hd_lim

private lemma tendsto_norm_add_smul_of_tendsto {B : Type*} [NormedAddCommGroup B]
    {u v : ℕ → B} {L : ℝ} (hu : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 L))
    (hv : Tendsto (fun k ↦ ‖v k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖u k + v k‖) atTop (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using hu.sub hv) (by simpa using hu.add hv) (fun k ↦ ?_) (fun k ↦ norm_add_le _ _)
  have htri : ‖u k‖ ≤ ‖u k + v k‖ + ‖v k‖ := by
    calc
      ‖u k‖ = ‖(u k + v k) - v k‖ := by simp
      _ ≤ ‖u k + v k‖ + ‖v k‖ := norm_sub_le _ _
  linarith

private lemma iter_cauchySeq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {y f_u : ℕ → B}
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    (hineq : ∀ n m,
      let R := c 0 * ‖y n - y m‖ + c 1 * ‖y n - f_u n‖ + c 2 * ‖y n - f_u m‖ +
        c 3 * ‖y m - f_u n‖ + c 4 * ‖y m - f_u m‖
      ψ ‖δ • (y n - y m) + (f_u n - f_u m)‖ ≤ G (ψ R) (φ R)) :
    CauchySeq y := by
  have hstep := iter_step_tendsto_zero hδ hc hsum hψ hφ hG hy hineq
  by_contra hnc
  obtain ⟨ε, hε, m, n, hord, _, _, _, ht_ii, ht_iii, _, ht_v, ht_prev⟩ :=
    exists_subseq_norm_sub_tendsto_five_of_not_cauchySeq hstep hnc
  have hm_pos : ∀ k, 1 ≤ m k := fun k ↦ by have := (hord k).1; have := (hord k).2; omega
  have hn_pos : ∀ k, 1 ≤ n k := fun k ↦ by have := (hord k).1; omega
  have hm1_top : Tendsto (fun k ↦ m k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    change k ≤ m k - 1
    have := (hord k).1
    have := (hord k).2
    omega
  have hn1_top : Tendsto (fun k ↦ n k - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    change k ≤ n k - 1
    have := (hord k).1
    omega
  have hd_m : Tendsto (fun k ↦ ‖y (m k - 1) - y (m k)‖) atTop (𝓝 0) :=
    (hstep.comp hm1_top).congr' (Eventually.of_forall fun k ↦ by
      simp [Nat.sub_add_cancel (hm_pos k)])
  have hd_n : Tendsto (fun k ↦ ‖y (n k - 1) - y (n k)‖) atTop (𝓝 0) :=
    (hstep.comp hn1_top).congr' (Eventually.of_forall fun k ↦ by
      simp [Nat.sub_add_cancel (hn_pos k)])
  have h1 : Tendsto (fun k ↦ ‖y (m k - 1) - f_u (m k - 1)‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 1 + δ)).mul hd_m
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [iter_norm_sub_fu_self hδ hy (m k - 1), Nat.sub_add_cancel (hm_pos k)]
  have h4 : Tendsto (fun k ↦ ‖y (n k - 1) - f_u (n k - 1)‖) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 1 + δ)).mul hd_n
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [iter_norm_sub_fu_self hδ hy (n k - 1), Nat.sub_add_cancel (hn_pos k)]
  have h2 : Tendsto (fun k ↦ ‖y (m k - 1) - f_u (n k - 1)‖) atTop (𝓝 ε) := by
    have hsm : Tendsto (fun k ↦ ‖δ • (y (n k - 1) - y (n k))‖) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := δ)).mul hd_n
      rw [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hδ]
    refine (tendsto_norm_add_smul_of_tendsto ht_iii hsm).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [iter_sub_fu_eq hδ hy (m k - 1) (n k - 1), Nat.sub_add_cancel (hn_pos k)]
  have h3 : Tendsto (fun k ↦ ‖y (n k - 1) - f_u (m k - 1)‖) atTop (𝓝 ε) := by
    have hrev : Tendsto (fun k ↦ ‖y (n k - 1) - y (m k)‖) atTop (𝓝 ε) :=
      ht_v.congr' (Eventually.of_forall fun k ↦ norm_sub_rev _ _)
    have hsm : Tendsto (fun k ↦ ‖δ • (y (m k - 1) - y (m k))‖) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := δ)).mul hd_m
      rw [mul_zero] at h
      refine h.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hδ]
    refine (tendsto_norm_add_smul_of_tendsto hrev hsm).congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [iter_sub_fu_eq hδ hy (n k - 1) (m k - 1), Nat.sub_add_cancel (hm_pos k)]
  let R : ℕ → ℝ := fun k ↦
    c 0 * ‖y (m k - 1) - y (n k - 1)‖ + c 1 * ‖y (m k - 1) - f_u (m k - 1)‖ +
      c 2 * ‖y (m k - 1) - f_u (n k - 1)‖ + c 3 * ‖y (n k - 1) - f_u (m k - 1)‖ +
      c 4 * ‖y (n k - 1) - f_u (n k - 1)‖
  have hR_lim : Tendsto R atTop (𝓝 ((c 0 + c 2 + c 3) * ε)) := by
    have h := (((((tendsto_const_nhds (x := c 0)).mul ht_prev).add
      ((tendsto_const_nhds (x := c 1)).mul h1)).add
      ((tendsto_const_nhds (x := c 2)).mul h2)).add
      ((tendsto_const_nhds (x := c 3)).mul h3)).add
      ((tendsto_const_nhds (x := c 4)).mul h4)
    have hlim : c 0 * ε + c 1 * 0 + c 2 * ε + c 3 * ε + c 4 * 0 = (c 0 + c 2 + c 3) * ε := by
      ring
    rwa [hlim] at h
  have hLHS_lim : Tendsto (fun k ↦ (1 + δ) * ‖y (m k) - y (n k)‖) atTop (𝓝 ((1 + δ) * ε)) :=
    (tendsto_const_nhds (x := 1 + δ)).mul ht_ii
  have hML : (c 0 + c 2 + c 3) * ε ≤ (1 + δ) * ε := by
    nlinarith [sum5_c023_le hc hsum]
  have hzero := eq_zero_of_tendsto_le_of_isAlteringDistance hG hψ hφ
    (fun k ↦ mul_nonneg (by linarith) (norm_nonneg _))
    (fun _ ↦ sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _))
    hLHS_lim hR_lim hML (Eventually.of_forall fun k ↦ by
      have hI := hineq (m k - 1) (n k - 1)
      rwa [← iter_smul_sub_eq hδ hy (m k - 1) (n k - 1), Nat.sub_add_cancel (hm_pos k),
        Nat.sub_add_cancel (hn_pos k), norm_smul, Real.norm_of_nonneg (by linarith)] at hI)
  nlinarith

private lemma iter_fu_tendsto {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} (hδ : 0 ≤ δ) {y f_u : ℕ → B}
    (hy : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n)
    {uStar : B} (hlim : Tendsto y atTop (𝓝 uStar)) :
    Tendsto f_u atTop (𝓝 uStar) := by
  have hlim1 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hsm := ((tendsto_const_nhds (x := 1 + δ)).smul hlim1).sub
    ((tendsto_const_nhds (x := δ)).smul hlim)
  have heq : (1 + δ) • uStar - δ • uStar = uStar := by
    rw [← sub_smul, add_sub_cancel_right, one_smul]
  rw [heq] at hsm
  refine hsm.congr' (Eventually.of_forall fun n ↦ ?_)
  exact (eq_sub_of_add_eq' (iter_smul_succ_eq hδ hy n).symm).symm

private lemma eq_of_tendsto_cClass_pair {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    {a b : ℕ → B} {w z : B} (ha : Tendsto a atTop (𝓝 w)) (hb : Tendsto b atTop (𝓝 w))
    (hineq : ∀ n,
      let R := c 0 * ‖a n - w‖ + c 1 * ‖a n - b n‖ + c 2 * ‖a n - z‖ +
        c 3 * ‖w - b n‖ + c 4 * ‖w - z‖
      ψ ‖δ • (a n - w) + (b n - z)‖ ≤ G (ψ R) (φ R)) :
    w = z := by
  have hLHS : Tendsto (fun n ↦ ‖δ • (a n - w) + (b n - z)‖) atTop (𝓝 ‖w - z‖) := by
    have hvec : Tendsto (fun n ↦ δ • (a n - w) + (b n - z)) atTop
        (𝓝 (δ • (w - w) + (w - z))) :=
      ((tendsto_const_nhds (x := δ)).smul (ha.sub (tendsto_const_nhds (x := w)))).add
        (hb.sub (tendsto_const_nhds (x := z)))
    simpa [sub_self, smul_zero, zero_add] using hvec.norm
  let R : ℕ → ℝ := fun n ↦
    c 0 * ‖a n - w‖ + c 1 * ‖a n - b n‖ + c 2 * ‖a n - z‖ + c 3 * ‖w - b n‖ + c 4 * ‖w - z‖
  have h0 : Tendsto (fun n ↦ ‖a n - w‖) atTop (𝓝 0) := by
    simpa [sub_self] using (ha.sub (tendsto_const_nhds (x := w))).norm
  have h1 : Tendsto (fun n ↦ ‖a n - b n‖) atTop (𝓝 0) := by
    simpa [sub_self] using (ha.sub hb).norm
  have h2 : Tendsto (fun n ↦ ‖a n - z‖) atTop (𝓝 ‖w - z‖) :=
    (ha.sub (tendsto_const_nhds (x := z))).norm
  have h3 : Tendsto (fun n ↦ ‖w - b n‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((tendsto_const_nhds (x := w)).sub hb).norm
  have hR : Tendsto R atTop (𝓝 ((c 2 + c 4) * ‖w - z‖)) := by
    have h := (((((tendsto_const_nhds (x := c 0)).mul h0).add
      ((tendsto_const_nhds (x := c 1)).mul h1)).add
      ((tendsto_const_nhds (x := c 2)).mul h2)).add
      ((tendsto_const_nhds (x := c 3)).mul h3)).add
      (tendsto_const_nhds (x := c 4 * ‖w - z‖))
    have hlim : c 0 * 0 + c 1 * 0 + c 2 * ‖w - z‖ + c 3 * 0 + c 4 * ‖w - z‖ =
        (c 2 + c 4) * ‖w - z‖ := by
      ring
    rwa [hlim] at h
  have hML : (c 2 + c 4) * ‖w - z‖ ≤ ‖w - z‖ := by
    nlinarith [sum5_c24_le hc hsum, norm_nonneg (w - z)]
  have hzero := eq_zero_of_tendsto_le_of_isAlteringDistance hG hψ hφ
    (fun _ ↦ norm_nonneg _)
    (fun _ ↦ sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _))
    hLHS hR hML (Eventually.of_forall hineq)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero.1)

private lemma eq_of_tendsto_cClass_fixed {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1)
    (hψ : IsAlteringDistance ψ) (hφ : IsAnsariControlPhi φ) (hG : IsCClassFunction G)
    {a b : ℕ → B} {u w : B} (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 u))
    (hineq : ∀ n,
      let R := c 0 * ‖a n - w‖ + c 1 * ‖a n - b n‖ + c 2 * ‖a n - w‖ +
        c 3 * ‖w - b n‖ + c 4 * ‖w - w‖
      ψ ‖δ • (a n - w) + (b n - w)‖ ≤ G (ψ R) (φ R)) :
    u = w := by
  have hLHS : Tendsto (fun n ↦ ‖δ • (a n - w) + (b n - w)‖) atTop (𝓝 ((1 + δ) * ‖u - w‖)) := by
    have hvec : Tendsto (fun n ↦ δ • (a n - w) + (b n - w)) atTop
        (𝓝 (δ • (u - w) + (u - w))) :=
      ((tendsto_const_nhds (x := δ)).smul (ha.sub (tendsto_const_nhds (x := w)))).add
        (hb.sub (tendsto_const_nhds (x := w)))
    have hnorm := hvec.norm
    have heq : ‖δ • (u - w) + (u - w)‖ = (1 + δ) * ‖u - w‖ := by
      have hsm : δ • (u - w) + (u - w) = (1 + δ) • (u - w) := by
        rw [add_smul, one_smul, add_comm]
      rw [hsm, norm_smul, Real.norm_of_nonneg (by linarith)]
    rwa [heq] at hnorm
  let R : ℕ → ℝ := fun n ↦
    c 0 * ‖a n - w‖ + c 1 * ‖a n - b n‖ + c 2 * ‖a n - w‖ + c 3 * ‖w - b n‖ + c 4 * ‖w - w‖
  have h0 : Tendsto (fun n ↦ ‖a n - w‖) atTop (𝓝 ‖u - w‖) :=
    (ha.sub (tendsto_const_nhds (x := w))).norm
  have h1 : Tendsto (fun n ↦ ‖a n - b n‖) atTop (𝓝 0) := by
    simpa [sub_self] using (ha.sub hb).norm
  have h3 : Tendsto (fun n ↦ ‖w - b n‖) atTop (𝓝 ‖u - w‖) := by
    simpa [norm_sub_rev] using ((tendsto_const_nhds (x := w)).sub hb).norm
  have hR : Tendsto R atTop (𝓝 ((c 0 + c 2 + c 3) * ‖u - w‖)) := by
    have h := (((((tendsto_const_nhds (x := c 0)).mul h0).add
      ((tendsto_const_nhds (x := c 1)).mul h1)).add
      ((tendsto_const_nhds (x := c 2)).mul h0)).add
      ((tendsto_const_nhds (x := c 3)).mul h3)).add
      (tendsto_const_nhds (x := c 4 * ‖w - w‖))
    have hlim : c 0 * ‖u - w‖ + c 1 * 0 + c 2 * ‖u - w‖ + c 3 * ‖u - w‖ + c 4 * ‖w - w‖ =
        (c 0 + c 2 + c 3) * ‖u - w‖ := by
      rw [sub_self, norm_zero]
      ring
    rwa [hlim] at h
  have hML : (c 0 + c 2 + c 3) * ‖u - w‖ ≤ (1 + δ) * ‖u - w‖ := by
    nlinarith [sum5_c023_le hc hsum, norm_nonneg (u - w)]
  have hzero := eq_zero_of_tendsto_le_of_isAlteringDistance hG hψ hφ
    (fun _ ↦ norm_nonneg _)
    (fun _ ↦ sum5_nonneg hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _))
    hLHS hR hML (Eventually.of_forall hineq)
  have h1δ : (0 : ℝ) < 1 + δ := by linarith
  have hnorm0 : ‖u - w‖ = 0 := (mul_eq_zero.mp hzero.1).resolve_left h1δ.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end ConvergenceEngine

section Theorem41

/-- The Schaefer (Krasnoselskii) iteration of parameter $\delta \ge 0$ starting at $u_0$, defined
recursively by $y_{n+1} = (1 - c) y_n + c f(y_n)$ with $c = \frac{1}{1 + \delta}$. -/
@[nolint defsWithUnderscore]
noncomputable def schaeferIterate {B : Type*} [AddCommGroup B] [Module ℝ B] (δ : ℝ) (f : B → B)
    (u₀ : B) (n : ℕ) : B :=
  (averagedMap (1 / (1 + δ)) f)^[n] u₀

/-- Unfolding identity for `schaeferIterate`. -/
lemma schaeferIterate_def {B : Type*} [AddCommGroup B] [Module ℝ B] (δ : ℝ) (f : B → B)
    (u₀ : B) :
    schaeferIterate δ f u₀ = fun n ↦ (averagedMap (1 / (1 + δ)) f)^[n] u₀ := by
  rfl

/-- Evaluation formula for `schaeferIterate δ f u₀ n`. -/
@[simp, grind =]
lemma schaeferIterate_apply {B : Type*} [AddCommGroup B] [Module ℝ B] (δ : ℝ) (f : B → B)
    (u₀ : B) (n : ℕ) :
    schaeferIterate δ f u₀ n = (averagedMap (1 / (1 + δ)) f)^[n] u₀ := by
  rfl

/-- Base step of `schaeferIterate` at $n = 0$. -/
lemma schaeferIterate_zero {B : Type*} [AddCommGroup B] [Module ℝ B] (δ : ℝ) (f : B → B)
    (u₀ : B) :
    schaeferIterate δ f u₀ 0 = u₀ := by
  rfl

/-- Inductive step of `schaeferIterate` at $n + 1$. -/
lemma schaeferIterate_succ {B : Type*} [AddCommGroup B] [Module ℝ B] (δ : ℝ) (f : B → B)
    (u₀ : B) (n : ℕ) :
    schaeferIterate δ f u₀ (n + 1) =
      averagedMap (1 / (1 + δ)) f (schaeferIterate δ f u₀ n) :=
  Function.iterate_succ_apply' _ _ _

/-- For any enriched Hardy–Rogers $C$-class contraction $f$ on a real Banach space $B$ and any
initial point $u_0 \in B$, the Schaefer iteration converges to the unique fixed point of $f$. -/
theorem tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {f : B → B}
    (hf : IsEnrichedHardyRogersCClassContraction δ c ψ φ G f) (u₀ : B) :
    ∃ uStar : B, Function.IsFixedPt f uStar ∧
      Tendsto (schaeferIterate δ f u₀) atTop (𝓝 uStar) ∧
      ∀ vStar : B, Function.IsFixedPt f vStar → vStar = uStar := by
  let y : ℕ → B := schaeferIterate δ f u₀
  let f_u : ℕ → B := fun n ↦ f (y n)
  have hy_rec : ∀ n, y (n + 1) = (1 - 1 / (1 + δ)) • y n + (1 / (1 + δ)) • f_u n := fun n ↦ by
    dsimp only [y, f_u]
    rw [schaeferIterate_succ, averagedMap_apply]
  have hcauchy : CauchySeq y :=
    iter_cauchySeq hf.delta_nonneg hf.coeff_nonneg hf.sum_coeff_eq_one
      hf.isAlteringDistance hf.isAnsariControlPhi hf.isCClassFunction
      hy_rec (fun n m ↦ hf.ineq (y n) (y m))
  obtain ⟨uStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfu_lim : Tendsto f_u atTop (𝓝 uStar) :=
    iter_fu_tendsto hf.delta_nonneg hy_rec hlim
  have hfix_eq : uStar = f uStar :=
    eq_of_tendsto_cClass_pair hf.coeff_nonneg hf.sum_coeff_eq_one
      hf.isAlteringDistance hf.isAnsariControlPhi hf.isCClassFunction
      hlim hfu_lim (fun n ↦ hf.ineq (y n) uStar)
  have hfix : Function.IsFixedPt f uStar := hfix_eq.symm
  refine ⟨uStar, hfix, hlim, fun vStar hv ↦ ?_⟩
  exact eq_of_tendsto_cClass_fixed hf.delta_nonneg hf.coeff_nonneg hf.sum_coeff_eq_one
    hf.isAlteringDistance hf.isAnsariControlPhi hf.isCClassFunction
    (tendsto_const_nhds (x := vStar)) (tendsto_const_nhds (x := vStar)) (fun _ ↦ by
      have hI := hf.ineq vStar uStar
      rwa [hv.eq, hfix.eq] at hI)

/-- Existence and uniqueness of a fixed point for any enriched Hardy–Rogers $C$-class contraction on
a real Banach space. -/
theorem existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {f : B → B}
    (hf : IsEnrichedHardyRogersCClassContraction δ c ψ φ G f) :
    ∃! uStar : B, Function.IsFixedPt f uStar := by
  obtain ⟨uStar, hfix, _, huniq⟩ :=
    tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction hf (0 : B)
  exact ⟨uStar, hfix, huniq⟩

/-- Existence and uniqueness of a fixed point for any enriched Hardy–Rogers contraction on a
real Banach space. -/
theorem existsUnique_fixedPt_of_isEnrichedHardyRogersContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {f : B → B}
    (hf : IsEnrichedHardyRogersContraction δ c f) :
    ∃! uStar : B, Function.IsFixedPt f uStar := by
  obtain ⟨c', ψ, φ, G, hC⟩ := hf.exists_cClass
  exact existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction hC

/-- Convergence of the Schaefer iteration to the unique fixed point for any enriched Hardy–Rogers
contraction on a real Banach space. -/
theorem tendsto_schaeferIterate_of_isEnrichedHardyRogersContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {f : B → B}
    (hf : IsEnrichedHardyRogersContraction δ c f) (u₀ : B) :
    ∃ uStar : B, Function.IsFixedPt f uStar ∧
      Tendsto (schaeferIterate δ f u₀) atTop (𝓝 uStar) ∧
      ∀ vStar : B, Function.IsFixedPt f vStar → vStar = uStar := by
  obtain ⟨c', ψ, φ, G, hC⟩ := hf.exists_cClass
  exact tendsto_schaeferIterate_of_isEnrichedHardyRogersCClassContraction hC u₀

end Theorem41

section Theorem42

private lemma exists_jungckStep {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : ℝ} (hδ : 0 ≤ δ) {S f : B → B} (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S)) (x : B) :
    ∃ x' : B, S x' = (1 - 1 / (1 + δ)) • S x + (1 / (1 + δ)) • f x := by
  rcases hconv with rfl | hS
  · obtain ⟨x', hx'⟩ := hrange ⟨x, rfl⟩
    refine ⟨x', ?_⟩
    simp [hx']
  · have hc0 : 0 ≤ 1 / (1 + δ) := div_nonneg zero_le_one (by linarith)
    have hc1 : 1 / (1 + δ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    exact hS (mem_range_self x) (hrange ⟨x, rfl⟩) (sub_nonneg.mpr hc1) hc0 (sub_add_cancel 1 _)

/-- For a commuting pair $(S, f)$ on a real Banach space $B$ making $f$ an enriched Jungck-type
Hardy–Rogers $C$-class contraction with respect to $S$, if $\mathrm{range}(f) \subseteq
\mathrm{range}(S)$, $\delta = 0$ or $\mathrm{range}(S)$ is convex, and $S$ is continuous or has
closed range, then for any $u_0 \in B$ there exists a Jungck–Schaefer sequence $(u_n)$ starting at
$u_0$ whose $S$-images converge to the unique common fixed point of $S$ and $f$. -/
theorem exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S))
    (hreg : Continuous S ∨ IsClosed (Set.range S)) (u₀ : B) :
    ∃ u : ℕ → B, u 0 = u₀ ∧
      (∀ n, S (u (n + 1)) = (1 - 1 / (1 + δ)) • S (u n) + (1 / (1 + δ)) • f (u n)) ∧
      ∃ uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar ∧
        Tendsto (fun n ↦ S (u n)) atTop (𝓝 uStar) ∧
        ∀ vStar : B, Function.IsFixedPt S vStar → Function.IsFixedPt f vStar → vStar = uStar := by
  classical
  let step : B → B := fun x ↦
    Classical.choose (exists_jungckStep h.delta_nonneg hrange hconv x)
  let u : ℕ → B := fun n ↦ step^[n] u₀
  have hu_rec : ∀ n, S (u (n + 1)) = (1 - 1 / (1 + δ)) • S (u n) + (1 / (1 + δ)) • f (u n) :=
    fun n ↦ by
      have hspec := Classical.choose_spec (exists_jungckStep h.delta_nonneg hrange hconv (u n))
      simpa [u, step, Function.iterate_succ_apply'] using hspec
  let y : ℕ → B := fun n ↦ S (u n)
  let f_u : ℕ → B := fun n ↦ f (u n)
  have hcauchy : CauchySeq y :=
    iter_cauchySeq h.delta_nonneg h.coeff_nonneg h.sum_coeff_eq_one
      h.isAlteringDistance h.isAnsariControlPhi h.isCClassFunction
      hu_rec (fun n m ↦ h.ineq (u n) (u m))
  obtain ⟨uStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfu_lim : Tendsto f_u atTop (𝓝 uStar) :=
    iter_fu_tendsto h.delta_nonneg hu_rec hlim
  have hcoinc : S uStar = f uStar := by
    rcases hreg with hcont | hclosed
    · have hSy : Tendsto (fun n ↦ S (y n)) atTop (𝓝 (S uStar)) :=
        hcont.continuousAt.tendsto.comp hlim
      have hfy : Tendsto (fun n ↦ f (y n)) atTop (𝓝 (S uStar)) := by
        have hSfu : Tendsto (fun n ↦ S (f_u n)) atTop (𝓝 (S uStar)) :=
          hcont.continuousAt.tendsto.comp hfu_lim
        exact hSfu.congr fun n ↦ h.commute (u n)
      exact eq_of_tendsto_cClass_pair h.coeff_nonneg h.sum_coeff_eq_one
        h.isAlteringDistance h.isAnsariControlPhi h.isCClassFunction
        hSy hfy (fun n ↦ h.ineq (y n) uStar)
    · obtain ⟨p, hp⟩ := hclosed.mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ mem_range_self _)
      have hSp_eq : S p = f p := by
        have hy_p : Tendsto y atTop (𝓝 (S p)) := hp ▸ hlim
        have hfu_p : Tendsto f_u atTop (𝓝 (S p)) := hp ▸ hfu_lim
        exact eq_of_tendsto_cClass_pair h.coeff_nonneg h.sum_coeff_eq_one
          h.isAlteringDistance h.isAnsariControlPhi h.isCClassFunction
          hy_p hfu_p (fun n ↦ h.ineq (u n) p)
      calc
        S uStar = S (f p) := by rw [← hp, hSp_eq]
        _ = f (S p) := h.commute p
        _ = f uStar := by rw [hp]
  have hfixS_eq : uStar = S uStar :=
    eq_of_tendsto_cClass_fixed h.delta_nonneg h.coeff_nonneg h.sum_coeff_eq_one
      h.isAlteringDistance h.isAnsariControlPhi h.isCClassFunction
      hlim hfu_lim (fun n ↦ by
        have hI := h.ineq (u n) uStar
        rwa [← hcoinc] at hI)
  have hfixS : Function.IsFixedPt S uStar := hfixS_eq.symm
  have hfixf : Function.IsFixedPt f uStar := hcoinc.symm.trans hfixS.eq
  refine ⟨u, rfl, hu_rec, uStar, hfixS, hfixf, hlim, fun vStar hvS hvf ↦ ?_⟩
  exact eq_of_tendsto_cClass_fixed h.delta_nonneg h.coeff_nonneg h.sum_coeff_eq_one
    h.isAlteringDistance h.isAnsariControlPhi h.isCClassFunction
    (tendsto_const_nhds (x := vStar)) (tendsto_const_nhds (x := vStar)) (fun _ ↦ by
      have hI := h.ineq vStar uStar
      rwa [hvS.eq, hvf.eq, hfixS.eq, hfixf.eq] at hI)

/-- Existence and uniqueness of a common fixed point for a commuting pair $(S, f)$ satisfying an
enriched Jungck-type Hardy–Rogers $C$-class contraction condition on a real Banach space. -/
theorem existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S))
    (hreg : Continuous S ∨ IsClosed (Set.range S)) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar := by
  obtain ⟨_, _, _, uStar, hfixS, hfixf, _, huniq⟩ :=
    exists_jungckSchaefer_of_isEnrichedJungckHardyRogersCClassContraction
      h hrange hconv hreg (0 : B)
  exact ⟨uStar, ⟨hfixS, hfixf⟩, fun vStar hv ↦ huniq vStar hv.1 hv.2⟩

/-- Specialization of `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`
when $S$ is continuous. -/
theorem existsUnique_commonFixedPt_of_continuous
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S))
    (hcont : Continuous S) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar :=
  existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    h hrange hconv (Or.inl hcont)

/-- Specialization of `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`
when $\mathrm{range}(S)$ is closed. -/
theorem existsUnique_commonFixedPt_of_isClosed_range
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S))
    (hclosed : IsClosed (Set.range S)) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar :=
  existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    h hrange hconv (Or.inr hclosed)

/-- Specialization of `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`
when $\delta = 0$. -/
theorem existsUnique_commonFixedPt_of_delta_zero
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction 0 c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hreg : Continuous S ∨ IsClosed (Set.range S)) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar :=
  existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    h hrange (Or.inl rfl) hreg

/-- Specialization of `existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction`
when $S : B \to^{\mathrm{A}}[\mathbb{R}] B$ is a continuous affine map. -/
theorem existsUnique_commonFixedPt_of_continuousAffineMap
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {ψ φ : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (S : B →ᴬ[ℝ] B) {f : B → B}
    (h : IsEnrichedJungckHardyRogersCClassContraction δ c ψ φ G S f)
    (hrange : Set.range f ⊆ Set.range S) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar := by
  have hconv : Convex ℝ (Set.range S) := by
    simpa [Set.image_univ] using convex_univ.affine_image S.toAffineMap
  exact existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    h hrange (Or.inr hconv) (Or.inl S.continuous)

/-- Existence and uniqueness of a common fixed point for an enriched Jungck-type Hardy–Rogers
contraction pair $(S, f)$ on a real Banach space. -/
theorem existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {δ : ℝ} {c : Fin 5 → ℝ} {S f : B → B}
    (h : IsEnrichedJungckHardyRogersContraction δ c S f)
    (hrange : Set.range f ⊆ Set.range S)
    (hconv : δ = 0 ∨ Convex ℝ (Set.range S))
    (hreg : Continuous S ∨ IsClosed (Set.range S)) :
    ∃! uStar : B, Function.IsFixedPt S uStar ∧ Function.IsFixedPt f uStar := by
  obtain ⟨c', ψ, φ, G, hC⟩ := h.exists_cClass
  exact existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersCClassContraction
    hC hrange hconv hreg

end Theorem42

section Euclidean2DWitnesses

private lemma unitWeights_nonneg (i : Fin 5) :
    0 ≤ (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i := by
  fin_cases i <;> norm_num

private lemma unitWeights_sum :
    ∑ i, (![1, 0, 0, 0, 0] : Fin 5 → ℝ) i = 1 := by
  rw [Fin.sum_univ_five]
  norm_num

private lemma isAnsariControlPhi_half : IsAnsariControlPhi (fun t : ℝ ↦ t / 2) :=
  (isAnsariControlPhi_const_mul (by norm_num : (0 : ℝ) < 1 / 2)).congr fun t _ ↦ by ring

/-- The first standard basis unit vector $e_0 = (1, 0)$ in $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_e₀ : ‖e₀‖ = 1 := by
  rw [e₀, PiLp.norm_single, norm_one]

/-- The vector $e_0 \in \mathbb{R}^2$ is nonzero. -/
theorem e₀_ne_zero : e₀ ≠ 0 := by
  intro h
  have h1 := norm_e₀
  rw [h, norm_zero] at h1
  norm_num at h1

/-- The affine reflection $x \mapsto -x + 2 e_0$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def reflectAffine2D : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • e₀)

/-- Unfolding identity for `reflectAffine2D`. -/
lemma reflectAffine2D_def :
    reflectAffine2D =
      -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • e₀) := by
  rfl

/-- Evaluation formula for `reflectAffine2D x`. -/
@[simp, grind =]
lemma reflectAffine2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    reflectAffine2D x = -x + (2 : ℝ) • e₀ := by
  rfl

/-- The vector $e_0$ is a fixed point of `reflectAffine2D`. -/
theorem isFixedPt_reflectAffine2D_e₀ : Function.IsFixedPt reflectAffine2D e₀ := by
  change reflectAffine2D e₀ = e₀
  rw [reflectAffine2D_apply, two_smul]
  abel

/-- The affine reflection `reflectAffine2D` is an enriched Hardy–Rogers $C$-class contraction on
`EuclideanSpace ℝ (Fin 2)` with $\delta = 1$, $c = (1, 0, 0, 0, 0)$, $\psi(t) = t$,
$\varphi(t) = t/2$, and $G(s, t) = s - t$. -/
theorem isEnrichedHardyRogersCClassContraction_reflectAffine2D :
    IsEnrichedHardyRogersCClassContraction 1 ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) reflectAffine2D := by
  refine isEnrichedHardyRogersCClassContraction_iff.mpr
    ⟨zero_le_one, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
      isAnsariControlPhi_half, isCClassFunction_sub, fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(1 : ℝ) • (u - v) + (reflectAffine2D u - reflectAffine2D v)‖ = 0 := by
    rw [one_smul, reflectAffine2D_apply, reflectAffine2D_apply]
    have hzero : u - v + (-u + (2 : ℝ) • e₀ - (-v + (2 : ℝ) • e₀)) = 0 := by abel
    rw [hzero, norm_zero]
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖u - v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖u - reflectAffine2D u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖u - reflectAffine2D v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖v - reflectAffine2D u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖v - reflectAffine2D v‖ = ‖u - v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (u - v)]

/-- The affine reflection `reflectAffine2D` is not a $\delta = 0$ enriched Hardy–Rogers $C$-class
contraction for any $(c, \psi, \varphi, G)$, showing non-trivial enrichment ($\delta > 0$). -/
theorem not_exists_isEnrichedHardyRogersCClassContraction_zero_reflectAffine2D :
    ¬ ∃ c ψ φ G, IsEnrichedHardyRogersCClassContraction 0 c ψ φ G reflectAffine2D := by
  rintro ⟨c, ψ, φ, G, h⟩
  have hineq := h.ineq 0 ((2 : ℝ) • e₀)
  have href0 : reflectAffine2D 0 = (2 : ℝ) • e₀ := by simp
  have href2 : reflectAffine2D ((2 : ℝ) • e₀) = 0 := by simp
  have hnorm2 : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_e₀, mul_one]
  have hlhs : ‖(0 : ℝ) • ((0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • e₀) +
      (reflectAffine2D 0 - reflectAffine2D ((2 : ℝ) • e₀))‖ = 2 := by
    rw [zero_smul, zero_add, href0, href2, sub_zero, hnorm2]
  have hR : c 0 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - (2 : ℝ) • e₀‖ +
      c 1 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - reflectAffine2D 0‖ +
      c 2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - reflectAffine2D ((2 : ℝ) • e₀)‖ +
      c 3 * ‖(2 : ℝ) • e₀ - reflectAffine2D 0‖ +
      c 4 * ‖(2 : ℝ) • e₀ - reflectAffine2D ((2 : ℝ) • e₀)‖ =
      (c 0 + c 1 + c 4) * 2 := by
    simp only [href0, href2, sub_zero, zero_sub, norm_neg, sub_self, norm_zero, hnorm2]
    ring
  rw [hlhs, hR] at hineq
  have hsum5 : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by
    simpa [Fin.sum_univ_five] using h.sum_coeff_eq_one
  have hzero := eq_zero_of_le_of_apply_le h.isCClassFunction h.isAlteringDistance
    h.isAnsariControlPhi
    (by have := h.coeff_nonneg 0; have := h.coeff_nonneg 1; have := h.coeff_nonneg 4; positivity)
    (by nlinarith [h.coeff_nonneg 0, h.coeff_nonneg 1, h.coeff_nonneg 2, h.coeff_nonneg 3,
      h.coeff_nonneg 4]) hineq
  norm_num at hzero

/-- Existence and uniqueness of the fixed point of `reflectAffine2D` on `EuclideanSpace ℝ (Fin 2)`,
equal to the nonzero vector $e_0$. -/
theorem existsUnique_fixedPt_reflectAffine2D :
    ∃! u : EuclideanSpace ℝ (Fin 2), Function.IsFixedPt reflectAffine2D u :=
  existsUnique_fixedPt_of_isEnrichedHardyRogersCClassContraction
    isEnrichedHardyRogersCClassContraction_reflectAffine2D

/-- Identification of the unique fixed point of `reflectAffine2D` as $e_0$. -/
theorem fixedPt_reflectAffine2D_eq {u : EuclideanSpace ℝ (Fin 2)}
    (hu : Function.IsFixedPt reflectAffine2D u) : u = e₀ :=
  existsUnique_fixedPt_reflectAffine2D.unique hu isFixedPt_reflectAffine2D_e₀

/-- The affine dilation $x \mapsto 3x - 2 e_0$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def dilateAffine2D : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • e₀)

/-- Unfolding identity for `dilateAffine2D`. -/
lemma dilateAffine2D_def :
    dilateAffine2D =
      (3 : ℝ) • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • e₀) := by
  rfl

/-- Evaluation formula for `dilateAffine2D x`. -/
@[simp, grind =]
lemma dilateAffine2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    dilateAffine2D x = (3 : ℝ) • x - (2 : ℝ) • e₀ := by
  rfl

/-- The vector $e_0$ is a fixed point of `dilateAffine2D`. -/
theorem isFixedPt_dilateAffine2D_e₀ : Function.IsFixedPt dilateAffine2D e₀ := by
  change dilateAffine2D e₀ = e₀
  rw [dilateAffine2D_apply, ← sub_smul]
  norm_num

/-- The affine maps `dilateAffine2D` and `reflectAffine2D` commute on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem commute_dilateAffine2D_reflectAffine2D :
    Function.Commute dilateAffine2D reflectAffine2D := by
  intro x
  simp only [dilateAffine2D_apply, reflectAffine2D_apply]
  module

/-- The range of `reflectAffine2D` is contained in the range of `dilateAffine2D` (indeed
`dilateAffine2D` is surjective). -/
theorem range_reflectAffine2D_subset_range_dilateAffine2D :
    Set.range reflectAffine2D ⊆ Set.range dilateAffine2D := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(1 / 3 : ℝ) • (reflectAffine2D x + (2 : ℝ) • e₀), ?_⟩
  rw [dilateAffine2D_apply, smul_smul]
  norm_num

/-- The pair `(dilateAffine2D, reflectAffine2D)` forms an enriched Jungck-type Hardy–Rogers
$C$-class contraction on `EuclideanSpace ℝ (Fin 2)` with $\delta = 1/3$, $c = (1, 0, 0, 0, 0)$,
$\psi(t) = t$, $\varphi(t) = t/2$, and $G(s, t) = s - t$. -/
theorem isEnrichedJungckHardyRogersCClassContraction_dilate_reflect :
    IsEnrichedJungckHardyRogersCClassContraction (1 / 3) ![1, 0, 0, 0, 0] id (fun t ↦ t / 2)
      (fun s t ↦ s - t) dilateAffine2D reflectAffine2D := by
  refine isEnrichedJungckHardyRogersCClassContraction_iff.mpr
    ⟨by norm_num, unitWeights_nonneg, unitWeights_sum, isAlteringDistance_id,
      isAnsariControlPhi_half, isCClassFunction_sub, commute_dilateAffine2D_reflectAffine2D,
      fun u v ↦ ?_⟩
  dsimp only [id_eq]
  have hlhs : ‖(1 / 3 : ℝ) • (dilateAffine2D u - dilateAffine2D v) +
      (reflectAffine2D u - reflectAffine2D v)‖ = 0 := by
    rw [dilateAffine2D_apply, dilateAffine2D_apply, reflectAffine2D_apply, reflectAffine2D_apply]
    have hvec : (1 / 3 : ℝ) • ((3 : ℝ) • u - (2 : ℝ) • e₀ - ((3 : ℝ) • v - (2 : ℝ) • e₀)) +
        (-u + (2 : ℝ) • e₀ - (-v + (2 : ℝ) • e₀)) = 0 := by
      module
    rw [hvec, norm_zero]
  have hR : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖dilateAffine2D u - dilateAffine2D v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖dilateAffine2D u - reflectAffine2D u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖dilateAffine2D u - reflectAffine2D v‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖dilateAffine2D v - reflectAffine2D u‖ +
      (![1, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖dilateAffine2D v - reflectAffine2D v‖ =
      ‖dilateAffine2D u - dilateAffine2D v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (dilateAffine2D u - dilateAffine2D v)]

/-- Existence and uniqueness of a common fixed point for `dilateAffine2D` and `reflectAffine2D` on
`EuclideanSpace ℝ (Fin 2)` via `existsUnique_commonFixedPt_of_continuousAffineMap`. -/
theorem existsUnique_commonFixedPt_dilate_reflect :
    ∃! u : EuclideanSpace ℝ (Fin 2),
      Function.IsFixedPt dilateAffine2D u ∧ Function.IsFixedPt reflectAffine2D u :=
  existsUnique_commonFixedPt_of_continuousAffineMap dilateAffine2D
    isEnrichedJungckHardyRogersCClassContraction_dilate_reflect
    range_reflectAffine2D_subset_range_dilateAffine2D

/-- Identification of the unique common fixed point of `dilateAffine2D` and `reflectAffine2D` as the
nonzero vector $e_0$. -/
theorem commonFixedPt_dilate_reflect_eq {u : EuclideanSpace ℝ (Fin 2)}
    (hdil : Function.IsFixedPt dilateAffine2D u)
    (href : Function.IsFixedPt reflectAffine2D u) : u = e₀ :=
  existsUnique_commonFixedPt_dilate_reflect.unique ⟨hdil, href⟩
    ⟨isFixedPt_dilateAffine2D_e₀, isFixedPt_reflectAffine2D_e₀⟩

/-- The affine reflection `reflectAffine2D` is an ordinary enriched Hardy–Rogers contraction on
`EuclideanSpace ℝ (Fin 2)` with $\delta = 1$ and $c = (1/2, 0, 0, 0, 0)$. -/
theorem isEnrichedHardyRogersContraction_reflectAffine2D :
    IsEnrichedHardyRogersContraction 1 ![1 / 2, 0, 0, 0, 0] reflectAffine2D := by
  refine isEnrichedHardyRogersContraction_iff.mpr
    ⟨zero_le_one, fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_five]; norm_num, fun u v ↦ ?_⟩
  have hlhs : ‖(1 : ℝ) • (u - v) + (reflectAffine2D u - reflectAffine2D v)‖ = 0 := by
    rw [one_smul, reflectAffine2D_apply, reflectAffine2D_apply]
    have hzero : u - v + (-u + (2 : ℝ) • e₀ - (-v + (2 : ℝ) • e₀)) = 0 := by abel
    rw [hzero, norm_zero]
  have hR : (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖u - v‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖u - reflectAffine2D u‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖u - reflectAffine2D v‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖v - reflectAffine2D u‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖v - reflectAffine2D v‖ =
      (1 / 2 : ℝ) * ‖u - v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (u - v)]

/-- Existence and uniqueness of the fixed point of `reflectAffine2D` on `EuclideanSpace ℝ (Fin 2)`
via Theorem 2.12 (`existsUnique_fixedPt_of_isEnrichedHardyRogersContraction`). -/
theorem existsUnique_fixedPt_reflectAffine2D_enriched :
    ∃! u : EuclideanSpace ℝ (Fin 2), Function.IsFixedPt reflectAffine2D u :=
  existsUnique_fixedPt_of_isEnrichedHardyRogersContraction
    isEnrichedHardyRogersContraction_reflectAffine2D

/-- The pair `(dilateAffine2D, reflectAffine2D)` forms an ordinary enriched Jungck-type
Hardy–Rogers contraction on `EuclideanSpace ℝ (Fin 2)` with $\delta = 1/3$ and
$c = (1/2, 0, 0, 0, 0)$. -/
theorem isEnrichedJungckHardyRogersContraction_dilate_reflect :
    IsEnrichedJungckHardyRogersContraction (1 / 3) ![1 / 2, 0, 0, 0, 0]
      dilateAffine2D reflectAffine2D := by
  refine isEnrichedJungckHardyRogersContraction_iff.mpr
    ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_five]; norm_num, commute_dilateAffine2D_reflectAffine2D, fun u v ↦ ?_⟩
  have hlhs : ‖(1 / 3 : ℝ) • (dilateAffine2D u - dilateAffine2D v) +
      (reflectAffine2D u - reflectAffine2D v)‖ = 0 := by
    rw [dilateAffine2D_apply, dilateAffine2D_apply, reflectAffine2D_apply, reflectAffine2D_apply]
    have hvec : (1 / 3 : ℝ) • ((3 : ℝ) • u - (2 : ℝ) • e₀ - ((3 : ℝ) • v - (2 : ℝ) • e₀)) +
        (-u + (2 : ℝ) • e₀ - (-v + (2 : ℝ) • e₀)) = 0 := by
      module
    rw [hvec, norm_zero]
  have hR : (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 0 * ‖dilateAffine2D u - dilateAffine2D v‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 1 * ‖dilateAffine2D u - reflectAffine2D u‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 2 * ‖dilateAffine2D u - reflectAffine2D v‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 3 * ‖dilateAffine2D v - reflectAffine2D u‖ +
      (![1 / 2, 0, 0, 0, 0] : Fin 5 → ℝ) 4 * ‖dilateAffine2D v - reflectAffine2D v‖ =
      (1 / 2 : ℝ) * ‖dilateAffine2D u - dilateAffine2D v‖ := by
    norm_num
  rw [hlhs, hR]
  linarith [norm_nonneg (dilateAffine2D u - dilateAffine2D v)]

/-- Existence and uniqueness of a common fixed point for `dilateAffine2D` and `reflectAffine2D` on
`EuclideanSpace ℝ (Fin 2)` via Theorem 2.13
(`existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction`). -/
theorem existsUnique_commonFixedPt_dilate_reflect_enriched :
    ∃! u : EuclideanSpace ℝ (Fin 2),
      Function.IsFixedPt dilateAffine2D u ∧ Function.IsFixedPt reflectAffine2D u := by
  have huniv : Set.range dilateAffine2D = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦
      ⟨(1 / 3 : ℝ) • (y + (2 : ℝ) • e₀), by rw [dilateAffine2D_apply, smul_smul]; norm_num⟩
  have hconv : Convex ℝ (Set.range dilateAffine2D) := huniv ▸ convex_univ
  exact existsUnique_commonFixedPt_of_isEnrichedJungckHardyRogersContraction
    isEnrichedJungckHardyRogersContraction_dilate_reflect
    range_reflectAffine2D_subset_range_dilateAffine2D
    (Or.inr hconv) (Or.inl dilateAffine2D.continuous)

end Euclidean2DWitnesses

end Papers.arxiv_2506_17806
