module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.Defs
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Analysis.SpecificLimits.Basic
import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Metric

/-!
# Invariant Projective Directions $E^s, E^u$ and Singular Separation from (SVG) and (FI)

This module formalizes Section 4.1 and the singular part of Section 4.2 of
`main.tex` (`arXiv:2501.15940`, L573–803):

1. **Uniform norm lower bounds (`\label{l:uLargeNorm}`)**: under (SVG) and (FI), proves
   $\|B(j)\| > C^{-1}$ and an explicit uniform lower bound
   $\|B_n(j)\| \ge C^{-n} \mu^{-(1-\varepsilon)n(n-1)/2} > 0$, yielding
   $\inf_{j \in \mathbb{Z}} \|B_n(j)\| > 0$.
2. **Eventual non-degeneracy from boundedness + (SVG)**: derives
   $\sigma_2(B_n(j)) / \sigma_1(B_n(j)) \le M C \mu^{-n}$ and a uniform threshold $N_0(M, C, \mu)$
   such that $B_n(j) \notin \mathscr{D}$ for all $n \ge N_0$ and $j \in \mathbb{Z}$.
3. **Uniform Cauchy convergence and $B$-invariance (`\label{l:SVGImpliesExistence}`)**:
   establishes $d(s_n(j), s_{n+1}(j)), d(u_n(j), u_{n+1}(j)) \le 4 M C \mu^{-n}$, defines the
   canonical limits `sLim B` ($E^s$) and `uLim B` ($E^u$) with uniform exponential convergence
   `\eqref{eq:s_nUconvToEs}`–`\eqref{eq:u_nUconvToEu}`, proves shift and nonzero-scalar invariance,
   and proves $B$-invariance across invertible and singular indices.
4. **Singular-step formulas (`\label{r:InvDirectionSingularCase}`) and separation
   (`\label{l:EsNeqEu_singularCase}`)**: identifies $E^s(j') = \ker B_{j-j'+1}(j')$ for $j' \le j$
   and $E^u(j') = \mathrm{range}\, B_{j'-j}(j)$ for $j' > j$ whenever $\det B(j) = 0$, and proves
   $E^u(j) \neq E^s(j)$ for all $j \in \mathbb{Z}$ whenever at least one matrix $B(j_0)$ is
   singular.

## Main declarations

* `Papers.«arxiv-2501.15940».norm_ge_inv_of_hasSVGWith`,
  `Papers.«arxiv-2501.15940».seqProd_norm_lower_bound_of_svg_fi`,
  `Papers.«arxiv-2501.15940».exists_lower_bound_seqProd_of_svg_fi`,
  `Papers.«arxiv-2501.15940».inf_norm_seqProd_pos_of_svg_fi` (`\label{l:uLargeNorm}`).
* `Papers.«arxiv-2501.15940».sigma2_div_sigma1_le_of_hasSVGWith`,
  `Papers.«arxiv-2501.15940».exists_nondeg_threshold_of_svg`,
  `Papers.«arxiv-2501.15940».eventually_not_isDegenerate_of_hasSVGWith`.
* `Papers.«arxiv-2501.15940».cp1Dist_sSeq_succ_le`,
  `Papers.«arxiv-2501.15940».cp1Dist_uSeq_succ_le`,
  `Papers.«arxiv-2501.15940».sLim`, `Papers.«arxiv-2501.15940».uLim`,
  `Papers.«arxiv-2501.15940».cp1Dist_sSeq_sLim_le`,
  `Papers.«arxiv-2501.15940».cp1Dist_uSeq_uLim_le`,
  `Papers.«arxiv-2501.15940».tendsto_sSeq_sLim`,
  `Papers.«arxiv-2501.15940».tendsto_uSeq_uLim`,
  `Papers.«arxiv-2501.15940».sLim_shift`, `Papers.«arxiv-2501.15940».uLim_shift`,
  `Papers.«arxiv-2501.15940».sLim_smul_eq`, `Papers.«arxiv-2501.15940».uLim_smul_eq`,
  `Papers.«arxiv-2501.15940».isBInvariant_sLim`, `Papers.«arxiv-2501.15940».isBInvariant_uLim`,
  `Papers.«arxiv-2501.15940».exists_invariant_directions_of_svg` (`\label{l:SVGImpliesExistence}`).
* `Papers.«arxiv-2501.15940».sLim_eq_ker_of_det_eq_zero`,
  `Papers.«arxiv-2501.15940».uLim_eq_range_of_det_eq_zero` (`\label{r:InvDirectionSingularCase}`).
* `Papers.«arxiv-2501.15940».uLim_ne_sLim_of_exists_det_eq_zero` (`\label{l:EsNeqEu_singularCase}`).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 4):
* `\label{l:uLargeNorm}` (L577–592): `norm_ge_inv_of_hasSVGWith`,
  `seqProd_norm_lower_bound_of_svg_fi`, `exists_lower_bound_seqProd_of_svg_fi`,
  `inf_norm_seqProd_pos_of_svg_fi`.
* `\label{l:SVGImpliesExistence}` (L631–733): `cp1Dist_sSeq_succ_le`, `cp1Dist_uSeq_succ_le`,
  `sLim`, `uLim`, `cp1Dist_sSeq_sLim_le`, `cp1Dist_uSeq_uLim_le`, `isBInvariant_sLim`,
  `isBInvariant_uLim`, `exists_invariant_directions_of_svg`.
* `\label{r:InvDirectionSingularCase}` (L735–748): `sLim_eq_ker_of_det_eq_zero`,
  `uLim_eq_range_of_det_eq_zero`.
* `\label{l:EsNeqEu_singularCase}` (L755–803): `uLim_ne_sLim_of_exists_det_eq_zero`.

-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Uniform norm lower bounds under (SVG) and (FI) (`\label{l:uLargeNorm}`) -/

section LargeNorm

/-- Parameter positivity and nonvanishing extraction from `HasSVGWith B C μ`. -/
theorem HasSVGWith.pos_and_ne {B : ℤ → Mat2ℂ} {C μ : ℝ} (h : HasSVGWith B C μ) :
    0 < C ∧ 1 < μ ∧ ∀ (n : ℕ) (j : ℤ), seqProd B (n + 1) j ≠ 0 := by
  rw [hasSVGWith_def] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Pointwise extraction of the two (SVG) inequalities from `HasSVGWith B C μ`. -/
theorem HasSVGWith.bound_le {B : ℤ → Mat2ℂ} {C μ : ℝ} (h : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C * μ ^ (-(n : ℤ)) ∧
      sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤ C * μ ^ (-(n : ℤ)) := by
  rw [hasSVGWith_def] at h
  rcases h.2.2.2 n with ⟨M_n, hlt, hle⟩
  have hj := (hle j).trans hlt.le
  exact ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hj⟩

/-- Strict pointwise extraction of the two (SVG) inequalities from `HasSVGWith B C μ`. -/
theorem HasSVGWith.bound_lt {B : ℤ → Mat2ℂ} {C μ : ℝ} (h : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    sigma2 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) < C * μ ^ (-(n : ℤ)) ∧
      sigma2 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) < C * μ ^ (-(n : ℤ)) := by
  rw [hasSVGWith_def] at h
  rcases h.2.2.2 n with ⟨M_n, hlt, hle⟩
  have hj := lt_of_le_of_lt (hle j) hlt
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hj, lt_of_le_of_lt (le_max_right _ _) hj⟩

/-- Parameter positivity extraction from `HasFIWith B C μ ε`. -/
theorem HasFIWith.pos_params {B : ℤ → Mat2ℂ} {C μ ε : ℝ} (h : HasFIWith B C μ ε) :
    0 < C ∧ 1 < μ ∧ 0 < ε ∧ ε < μ := by
  rw [hasFIWith_def] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Pointwise extraction of the two (FI) inequalities from `HasFIWith B C μ ε`. -/
theorem HasFIWith.bound_le {B : ℤ → Mat2ℂ} {C μ ε : ℝ} (h : HasFIWith B C μ ε)
    {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    sigma1 (seqProd B n j) / sigma1 (seqProd B (n + 1) j) ≤ C * μ ^ ((1 - ε) * (n : ℝ)) ∧
      sigma1 (seqProd B n (j + 1)) / sigma1 (seqProd B (n + 1) j) ≤
        C * μ ^ ((1 - ε) * (n : ℝ)) := by
  rw [hasFIWith_def] at h
  rcases h.2.2.2.2.2 n hn with ⟨M_n, hlt, hle⟩
  have hj := (hle j).trans hlt.le
  exact ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hj⟩

/-- From (SVG) at $n = 0$, every matrix $B(j)$ satisfies $\|B(j)\| > C^{-1}$. -/
theorem norm_ge_inv_of_hasSVGWith {B : ℤ → Mat2ℂ} {C μ : ℝ} (h : HasSVGWith B C μ) (j : ℤ) :
    C⁻¹ < ‖B j‖ := by
  obtain ⟨hC, _, hne⟩ := h.pos_and_ne
  have hBj : B j ≠ 0 := by simpa using hne 0 j
  have hpos : 0 < ‖B j‖ := norm_pos_iff.2 hBj
  have h0 := (h.bound_lt 0 j).1
  simp only [seqProd_zero, sigma2_one, zero_add, seqProd_one, sigma1_def, Nat.cast_zero,
    neg_zero, zpow_zero, mul_one] at h0
  rw [inv_lt_comm₀ hC hpos]
  simpa [one_div] using h0

/-- Explicit uniform lower bound on $\|B_n(j)\|$ under `HasSVGWith B C μ` and `HasFIWith B C μ ε`,
depending only on `(C, μ, ε, n)`. -/
theorem seqProd_norm_lower_bound_of_svg_fi {B : ℤ → Mat2ℂ} {C μ ε : ℝ}
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε) (n : ℕ) (j : ℤ) :
    C ^ (-(n : ℤ)) * μ ^ (-(1 - ε) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) ≤ ‖seqProd B n j‖ := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hμ0 : 0 < μ := by linarith
  induction n generalizing j with
  | zero =>
    simp only [seqProd_zero, Nat.cast_zero, neg_zero, zpow_zero, ← sigma1_def, sigma1_one]
    norm_num
  | succ n ih =>
    cases n with
    | zero =>
      simp only [zero_add, seqProd_one, Nat.cast_one, _root_.zpow_neg_one, sub_self, mul_zero,
        zero_div, Real.rpow_zero, mul_one]
      exact (norm_ge_inv_of_hasSVGWith hsvg j).le
    | succ m =>
      set k := m + 1
      have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      have hs1_pos : 0 < sigma1 (seqProd B (k + 1) j) := sigma1_pos_iff.2 (hne_all k j)
      have hfi_k := (hfi.bound_le hk1 j).2
      rw [div_le_iff₀ hs1_pos] at hfi_k
      have hCpow_pos : 0 < C * μ ^ ((1 - ε) * (k : ℝ)) :=
        mul_pos hC (Real.rpow_pos_of_pos hμ0 _)
      have hstep : (C * μ ^ ((1 - ε) * (k : ℝ)))⁻¹ * sigma1 (seqProd B k (j + 1)) ≤
          ‖seqProd B (k + 1) j‖ := by
        rw [← sigma1_def, inv_mul_le_iff₀ hCpow_pos]
        exact hfi_k
      have ih_j1 := ih (j + 1)
      rw [← sigma1_def] at ih_j1
      have hmul := mul_le_mul_of_nonneg_left ih_j1 (inv_nonneg.2 hCpow_pos.le)
      refine le_trans ?_ (hmul.trans hstep)
      have hC_eq : C⁻¹ * C ^ (-(k : ℤ)) = C ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [← _root_.zpow_neg_one, ← zpow_add₀ hC.ne']
        congr 1; push_cast; ring
      have hμ_eq : (μ ^ ((1 - ε) * (k : ℝ)))⁻¹ *
          μ ^ (-(1 - ε) * ((k : ℝ) * ((k : ℝ) - 1) / 2)) =
          μ ^ (-(1 - ε) * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2)) := by
        rw [← Real.rpow_neg hμ0.le, ← Real.rpow_add hμ0]
        congr 1; push_cast; ring
      rw [← hC_eq, ← hμ_eq, mul_inv]
      exact le_of_eq (by ring)

/-- Uniform positive lower bound on $\|B_n(j)\|$ with explicit $(C, \mu, \varepsilon, n)$
parameters. -/
theorem exists_lower_bound_seqProd_of_svg_fi {B : ℤ → Mat2ℂ} {C μ ε : ℝ}
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε) (n : ℕ) :
    ∃ c_n : ℝ, 0 < c_n ∧ ∀ j : ℤ, c_n ≤ ‖seqProd B n j‖ := by
  obtain ⟨hC, hμ, _⟩ := hsvg.pos_and_ne
  refine ⟨C ^ (-(n : ℤ)) * μ ^ (-(1 - ε) * ((n : ℝ) * ((n : ℝ) - 1) / 2)),
    mul_pos (zpow_pos hC _) (Real.rpow_pos_of_pos (by linarith) _), fun j ↦ ?_⟩
  exact seqProd_norm_lower_bound_of_svg_fi hsvg hfi n j

/-- Uniform positivity of $\inf_{j \in \mathbb{Z}} \|B_n(j)\|$ under (SVG) and (FI)
(`\label{l:uLargeNorm}`). -/
theorem inf_norm_seqProd_pos_of_svg_fi {B : ℤ → Mat2ℂ} (h : HasSVGAndFI B) (n : ℕ) :
    (∃ c_n : ℝ, 0 < c_n ∧ ∀ j : ℤ, c_n ≤ ‖seqProd B n j‖) ∧
      0 < ⨅ j : ℤ, ‖seqProd B n j‖ := by
  rw [hasSVGAndFI_def] at h
  rcases h with ⟨C, μ, ε, hsvg, hfi⟩
  have hex := exists_lower_bound_seqProd_of_svg_fi hsvg hfi n
  exact ⟨hex, (exists_pos_le_iff_pos_iInf fun j ↦ norm_nonneg (seqProd B n j)).1 hex⟩

end LargeNorm

/-! ### 2. Eventual non-degeneracy from boundedness and (SVG) -/

section EventualNonDegenerate

/-- Under $\|B(j)\| \le M$ and `HasSVGWith B C μ`, the singular-value ratio satisfies
$\sigma_2(B_n(j)) / \sigma_1(B_n(j)) \le M C \mu^{-n}$ for all $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$. -/
theorem sigma2_div_sigma1_le_of_hasSVGWith {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (_hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    sigma2 (seqProd B n j) / sigma1 (seqProd B n j) ≤ M * C * μ ^ (-(n : ℤ)) := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hs1_succ_pos : 0 < sigma1 (seqProd B (n + 1) j) := sigma1_pos_iff.2 (hne_all n j)
  have hgap := (hsvg.bound_le n j).1
  rw [div_le_iff₀ hs1_succ_pos] at hgap
  have hs1_le : sigma1 (seqProd B (n + 1) j) ≤ M * sigma1 (seqProd B n j) := by
    rw [seqProd_succ]
    refine (sigma1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (sigma1_nonneg _))
    rw [sigma1_def]
    exact hB (j + n)
  have hs1_pos : 0 < sigma1 (seqProd B n j) := by
    by_contra h0
    push Not at h0
    have heq0 : sigma1 (seqProd B n j) = 0 := le_antisymm h0 (sigma1_nonneg _)
    rw [heq0, mul_zero] at hs1_le
    linarith
  have h2 : sigma2 (seqProd B n j) ≤ C * μ ^ (-(n : ℤ)) * (M * sigma1 (seqProd B n j)) :=
    hgap.trans (mul_le_mul_of_nonneg_left hs1_le (mul_nonneg hC.le (zpow_nonneg (by linarith) _)))
  rw [div_le_iff₀ hs1_pos]
  linarith [show C * μ ^ (-(n : ℤ)) * (M * sigma1 (seqProd B n j)) =
    M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B n j) by ring]

/-- Uniform non-degeneracy threshold depending ONLY on `(M, C, μ)`: there exists
$N_0 \in \mathbb{N}$ such that every sequence bounded by $M$ with `HasSVGWith B C μ`
satisfies $B_n(j) \notin \mathscr{D}$ for all $n \ge N_0$ and $j \in \mathbb{Z}$. -/
theorem exists_nondeg_threshold_of_svg {M C μ : ℝ} (hM : 0 < M) (hC : 0 < C) (hμ : 1 < μ) :
    ∃ N₀ : ℕ, ∀ (B : ℤ → Mat2ℂ), (∀ j : ℤ, ‖B j‖ ≤ M) → HasSVGWith B C μ →
      ∀ (n : ℕ) (j : ℤ), N₀ ≤ n → ¬ IsDegenerate (seqProd B n j) := by
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hlim : Tendsto (fun n : ℕ ↦ (M * C) * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.2 (by linarith)) hinv_lt).const_mul (M * C)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim 1 zero_lt_one
  refine ⟨N₀, fun B hB hsvg n j hn ↦ ?_⟩
  have hdist := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (mul_nonneg hM.le hC.le) (pow_nonneg (inv_nonneg.2 (by linarith)) _))] at hdist
  have hlt1 : M * C * μ ^ (-(n : ℤ)) < 1 := by
    simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using hdist
  have hratio_lt : sigma2 (seqProd B n j) / sigma1 (seqProd B n j) < 1 :=
    lt_of_le_of_lt (sigma2_div_sigma1_le_of_hasSVGWith hM hB hsvg n j) hlt1
  rw [not_isDegenerate_iff]
  have hs1_pos : 0 < sigma1 (seqProd B n j) :=
    sigma1_pos_iff.2 (by
      cases n with
      | zero => simp
      | succ k => exact hsvg.pos_and_ne.2.2 k j)
  rwa [div_lt_one hs1_pos] at hratio_lt

/-- Any bounded sequence satisfying `HasSVG B` has `seqProd B n j ∉ mathscr{D}` for all
sufficiently large $n$, uniformly in $j \in \mathbb{Z}$. -/
theorem eventually_not_isDegenerate_of_hasSVGWith {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (j : ℤ), N₀ ≤ n → ¬ IsDegenerate (seqProd B n j) := by
  obtain ⟨hC, hμ, _⟩ := hsvg.pos_and_ne
  obtain ⟨N₀, hN₀⟩ := exists_nondeg_threshold_of_svg hM hC hμ
  exact ⟨N₀, hN₀ B hB hsvg⟩

end EventualNonDegenerate

/-! ### 3. Uniform Cauchy convergence, limits `sLim`/`uLim`, and $B$-invariance -/

section LimitsAndInvariance

/-- Uniform Cauchy step bound for $s_n(j)$ (`\eqref{eq:s_nCauchy}`):
$d(s_n(j), s_{n+1}(j)) \le 4 M C \mu^{-n}$. -/
theorem cp1Dist_sSeq_succ_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    cp1Dist (sSeq B n j) (sSeq B (n + 1) j) ≤ 4 * M * C * μ ^ (-(n : ℤ)) := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hne : seqProd B (n + 1) j ≠ 0 := hne_all n j
  have hs1_pos : 0 < sigma1 (seqProd B (n + 1) j) := sigma1_pos_iff.2 hne
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sSeq B n j)
  rw [sSeq_def] at hv_mem
  have happly : ‖(seqProd B (n + 1) j).toEuclideanLin v‖ ≤ M * sigma2 (seqProd B n j) := by
    have hlin : (seqProd B (n + 1) j).toEuclideanLin v =
        (B (j + n)).toEuclideanLin ((seqProd B n j).toEuclideanLin v) := by
      rw [seqProd_succ]
      ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hlin]
    calc ‖(B (j + n)).toEuclideanLin ((seqProd B n j).toEuclideanLin v)‖
        ≤ sigma1 (B (j + n)) * ‖(seqProd B n j).toEuclideanLin v‖ :=
          norm_toEuclideanLin_le_sigma1 _ _
      _ = ‖B (j + n)‖ * sigma2 (seqProd B n j) := by
          rw [sigma1_def, norm_apply_sDir (seqProd B n j) hv_norm hv_mem]
      _ ≤ M * sigma2 (seqProd B n j) :=
          mul_le_mul_of_nonneg_right (hB (j + n)) (sigma2_nonneg _)
  have hs2_succ : sigma2 (seqProd B (n + 1) j) ≤ M * sigma2 (seqProd B n j) := by
    rw [seqProd_succ]
    refine (sigma2_mul_le_left _ _).trans (mul_le_mul_of_nonneg_right ?_ (sigma2_nonneg _))
    rw [sigma1_def]; exact hB (j + n)
  have hloc := cp1Dist_sDir_le_of_norm_apply_le hne hv_norm hv_mem happly
  have hgap := (hsvg.bound_le n j).1
  rw [div_le_iff₀ hs1_pos] at hgap
  have hnum : 2 * (M * sigma2 (seqProd B n j) + sigma2 (seqProd B (n + 1) j)) ≤
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j) := by
    have h2 : 4 * M * sigma2 (seqProd B n j) ≤
        4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j)) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith [show 4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j)) =
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j) by ring]
  rw [sSeq_def, sSeq_def]
  exact hloc.trans ((div_le_iff₀ hs1_pos).2 hnum)

/-- Uniform Cauchy step bound for $u_n(j)$ (`\eqref{eq:u_nUconvToEu}` step):
$d(u_n(j), u_{n+1}(j)) \le 4 M C \mu^{-n}$. -/
theorem cp1Dist_uSeq_succ_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    cp1Dist (uSeq B n j) (uSeq B (n + 1) j) ≤ 4 * M * C * μ ^ (-(n : ℤ)) := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hidx : j - ((n + 1 : ℕ) : ℤ) = j - (n : ℤ) - 1 := by push_cast; ring
  have hne_orig : seqProd B (n + 1) (j - (n : ℤ) - 1) ≠ 0 := hne_all n (j - n - 1)
  have hne : (seqProd B (n + 1) (j - (n : ℤ) - 1))ᴴ ≠ 0 :=
    fun h ↦ hne_orig (by simpa using congrArg Matrix.conjTranspose h)
  have hs1_pos : 0 < sigma1 (seqProd B (n + 1) (j - (n : ℤ) - 1)) := sigma1_pos_iff.2 hne_orig
  have hprod_eq : (seqProd B (n + 1) (j - (n : ℤ) - 1))ᴴ =
      (B (j - (n : ℤ) - 1))ᴴ * (seqProd B n (j - n))ᴴ := by
    have h1 := seqProd_succ_right B n (j - (n : ℤ) - 1)
    have h2 : j - (n : ℤ) - 1 + 1 = j - n := by ring
    rw [h2] at h1
    rw [h1, Matrix.conjTranspose_mul]
  obtain ⟨v, hv_norm, hv_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir (seqProd B n (j - n))ᴴ)
  have happly : ‖((seqProd B (n + 1) (j - (n : ℤ) - 1))ᴴ).toEuclideanLin v‖ ≤
      M * sigma2 (seqProd B n (j - n)) := by
    have hlin : ((seqProd B (n + 1) (j - (n : ℤ) - 1))ᴴ).toEuclideanLin v =
        (B (j - (n : ℤ) - 1))ᴴ.toEuclideanLin ((seqProd B n (j - n))ᴴ.toEuclideanLin v) := by
      rw [hprod_eq]
      ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hlin]
    calc ‖(B (j - (n : ℤ) - 1))ᴴ.toEuclideanLin ((seqProd B n (j - n))ᴴ.toEuclideanLin v)‖
        ≤ sigma1 (B (j - (n : ℤ) - 1))ᴴ * ‖(seqProd B n (j - n))ᴴ.toEuclideanLin v‖ :=
          norm_toEuclideanLin_le_sigma1 _ _
      _ = ‖B (j - (n : ℤ) - 1)‖ * sigma2 (seqProd B n (j - n)) := by
          rw [sigma1_conjTranspose, sigma1_def,
            norm_apply_sDir (seqProd B n (j - n))ᴴ hv_norm hv_mem, sigma2_conjTranspose]
      _ ≤ M * sigma2 (seqProd B n (j - n)) :=
          mul_le_mul_of_nonneg_right (hB _) (sigma2_nonneg _)
  have hs2_succ : sigma2 (seqProd B (n + 1) (j - (n : ℤ) - 1)) ≤
      M * sigma2 (seqProd B n (j - n)) := by
    have h1 := seqProd_succ_right B n (j - (n : ℤ) - 1)
    have h2 : j - (n : ℤ) - 1 + 1 = j - n := by ring
    rw [h2] at h1
    rw [h1]
    calc sigma2 (seqProd B n (j - n) * B (j - (n : ℤ) - 1))
        ≤ sigma2 (seqProd B n (j - n)) * sigma1 (B (j - (n : ℤ) - 1)) := sigma2_mul_le_right _ _
      _ ≤ sigma2 (seqProd B n (j - n)) * M :=
          mul_le_mul_of_nonneg_left (by rw [sigma1_def]; exact hB _) (sigma2_nonneg _)
      _ = M * sigma2 (seqProd B n (j - n)) := mul_comm _ _
  have hloc := cp1Dist_sDir_le_of_norm_apply_le hne hv_norm hv_mem happly
  rw [sigma2_conjTranspose, sigma1_conjTranspose] at hloc
  have hgap := (hsvg.bound_le n (j - (n : ℤ) - 1)).2
  have h2 : j - (n : ℤ) - 1 + 1 = j - n := by ring
  rw [h2, div_le_iff₀ hs1_pos] at hgap
  have hnum : 2 * (M * sigma2 (seqProd B n (j - n)) +
      sigma2 (seqProd B (n + 1) (j - (n : ℤ) - 1))) ≤
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - (n : ℤ) - 1)) := by
    have h3 : 4 * M * sigma2 (seqProd B n (j - n)) ≤
        4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - (n : ℤ) - 1))) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith [show 4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - (n : ℤ) - 1))) =
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - (n : ℤ) - 1)) by ring]
  rw [← cp1Dist_cp1Perp (uSeq B n j) (uSeq B (n + 1) j), uSeq_def, uSeq_def, hidx,
    cp1Perp_uDir, cp1Perp_uDir]
  exact hloc.trans ((div_le_iff₀ hs1_pos).2 hnum)

/-- Helper: convergence in `CP1` is equivalent to `cp1Dist` tending to `0`. -/
theorem tendsto_cp1_iff_cp1Dist {f : ℕ → CP1} {p : CP1} :
    Tendsto f atTop (𝓝 p) ↔ Tendsto (fun n ↦ cp1Dist (f n) p) atTop (𝓝 0) := by
  have hiff : Tendsto f atTop (𝓝 p) ↔
      Tendsto (fun n ↦ WithChordal.ofProj (f n)) atTop (𝓝 (WithChordal.ofProj p)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [Function.comp_def, withChordalHomeomorph_apply] using
        ((withChordalHomeomorph 1).continuous.tendsto p).comp h
    · have h1 := ((withChordalHomeomorph 1).symm.continuous.tendsto (WithChordal.ofProj p)).comp h
      simpa only [Function.comp_def, withChordalHomeomorph_symm_apply] using h1
  rw [hiff, tendsto_iff_dist_tendsto_zero]
  have heq : (fun n ↦ dist (WithChordal.ofProj (f n)) (WithChordal.ofProj p)) =
      fun n ↦ (1 / 2 : ℝ) * cp1Dist (f n) p := by
    ext n
    rw [dist_withChordal_ofProj, cp1Dist_def]
    ring
  rw [heq]
  exact ⟨fun h ↦ by simpa using h.const_mul 2, fun h ↦ by simpa using h.const_mul (1 / 2 : ℝ)⟩

/-- Helper: any sequence in `CP1` satisfying a geometric step bound
`cp1Dist (f n) (f (n + 1)) ≤ K * μ ^ (-(n : ℤ))` with `1 < μ` converges in `CP1` with tail bound
`cp1Dist (f n) (limUnder atTop f) ≤ (K / (1 - μ⁻¹)) * μ ^ (-(n : ℤ))`. -/
private theorem exists_lim_of_cp1Dist_succ_le {f : ℕ → CP1} {K μ : ℝ}
    (hμ : 1 < μ) (hstep : ∀ n : ℕ, cp1Dist (f n) (f (n + 1)) ≤ K * μ ^ (-(n : ℤ))) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
      ∀ n : ℕ, cp1Dist (f n) (limUnder atTop f) ≤ (K / (1 - μ⁻¹)) * μ ^ (-(n : ℤ)) := by
  let g : ℕ → WithChordal 1 := fun n ↦ WithChordal.ofProj (f n)
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hgeom : ∀ n : ℕ, dist (g n) (g (n + 1)) ≤ (K / 2) * (μ⁻¹) ^ n := by
    intro n
    have h1 := hstep n
    have hdist : dist (g n) (g (n + 1)) = cp1Dist (f n) (f (n + 1)) / 2 := by
      simp [g, cp1Dist_def]
    rw [hdist]
    have hpow : μ ^ (-(n : ℤ)) = (μ⁻¹) ^ n := by simp [_root_.zpow_neg, inv_pow]
    rw [hpow] at h1
    linarith
  have hcauchy : CauchySeq g := cauchySeq_of_le_geometric (μ⁻¹) (K / 2) hinv_lt hgeom
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hconv : Tendsto f atTop (𝓝 x.proj) := by
    have h1 : Tendsto (fun n ↦ (withChordalHomeomorph 1).symm (g n)) atTop
        (𝓝 ((withChordalHomeomorph 1).symm x)) :=
      (withChordalHomeomorph 1).symm.continuous.tendsto x |>.comp hx
    simpa [g] using h1
  have hlim_eq : limUnder atTop f = x.proj := hconv.limUnder_eq
  refine ⟨hlim_eq ▸ hconv, fun n ↦ ?_⟩
  rw [hlim_eq]
  have htail := dist_le_of_le_geometric_of_tendsto (μ⁻¹) (K / 2) hinv_lt hgeom hx n
  have hdist : dist (g n) x = cp1Dist (f n) x.proj / 2 := by
    simp [g, dist_withChordal, cp1Dist_def]
  rw [hdist] at htail
  have hpow : μ ^ (-(n : ℤ)) = (μ⁻¹) ^ n := by simp [_root_.zpow_neg, inv_pow]
  rw [hpow]
  have hdiv : (K / 2) * (μ⁻¹) ^ n / (1 - μ⁻¹) = ((K / (1 - μ⁻¹)) * (μ⁻¹) ^ n) / 2 := by ring
  linarith

/-- Stable invariant direction $E^s(j) = \lim_{n \to \infty} s_n(j) \in \mathbb{CP}^1$. -/
def sLim (B : ℤ → Mat2ℂ) (j : ℤ) : CP1 :=
  limUnder atTop (fun n ↦ sSeq B n j)

/-- Unfolding identity for `sLim`. -/
theorem sLim_def (B : ℤ → Mat2ℂ) (j : ℤ) :
    sLim B j = limUnder atTop (fun n ↦ sSeq B n j) := by rfl

/-- Unstable invariant direction $E^u(j) = \lim_{n \to \infty} u_n(j) \in \mathbb{CP}^1$. -/
def uLim (B : ℤ → Mat2ℂ) (j : ℤ) : CP1 :=
  limUnder atTop (fun n ↦ uSeq B n j)

/-- Unfolding identity for `uLim`. -/
theorem uLim_def (B : ℤ → Mat2ℂ) (j : ℤ) :
    uLim B j = limUnder atTop (fun n ↦ uSeq B n j) := by rfl

/-- Pointwise convergence $s_n(j) \to E^s(j)$ as $n \to \infty$ under boundedness and (SVG). -/
theorem tendsto_sSeq_sLim {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ) (j : ℤ) :
    Tendsto (fun n ↦ sSeq B n j) atTop (𝓝 (sLim B j)) :=
  (exists_lim_of_cp1Dist_succ_le hsvg.pos_and_ne.2.1
    (fun n ↦ cp1Dist_sSeq_succ_le hM hB hsvg n j)).1

/-- Uniform exponential convergence rate `\eqref{eq:s_nUconvToEs}`:
$d(s_n(j), E^s(j)) \le \frac{4 M C}{1 - \mu^{-1}} \mu^{-n}$ for all $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$. -/
theorem cp1Dist_sSeq_sLim_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    cp1Dist (sSeq B n j) (sLim B j) ≤ (4 * M * C / (1 - μ⁻¹)) * μ ^ (-(n : ℤ)) :=
  (exists_lim_of_cp1Dist_succ_le hsvg.pos_and_ne.2.1
    (fun k ↦ cp1Dist_sSeq_succ_le hM hB hsvg k j)).2 n

/-- Pointwise convergence $u_n(j) \to E^u(j)$ as $n \to \infty$ under boundedness and (SVG). -/
theorem tendsto_uSeq_uLim {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ) (j : ℤ) :
    Tendsto (fun n ↦ uSeq B n j) atTop (𝓝 (uLim B j)) :=
  (exists_lim_of_cp1Dist_succ_le hsvg.pos_and_ne.2.1
    (fun n ↦ cp1Dist_uSeq_succ_le hM hB hsvg n j)).1

/-- Uniform exponential convergence rate `\eqref{eq:u_nUconvToEu}`:
$d(u_n(j), E^u(j)) \le \frac{4 M C}{1 - \mu^{-1}} \mu^{-n}$ for all $n \in \mathbb{N}$ and
$j \in \mathbb{Z}$. -/
theorem cp1Dist_uSeq_uLim_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    (n : ℕ) (j : ℤ) :
    cp1Dist (uSeq B n j) (uLim B j) ≤ (4 * M * C / (1 - μ⁻¹)) * μ ^ (-(n : ℤ)) :=
  (exists_lim_of_cp1Dist_succ_le hsvg.pos_and_ne.2.1
    (fun k ↦ cp1Dist_uSeq_succ_le hM hB hsvg k j)).2 n

/-- Shift compatibility of `sSeq`: shifting $B$ by $m$ shifts $s_n$ by $m$. -/
theorem sSeq_shift (B : ℤ → Mat2ℂ) (m : ℤ) (n : ℕ) (j : ℤ) :
    sSeq (fun k ↦ B (k + m)) n j = sSeq B n (j + m) := by
  simp only [sSeq_def, seqProd_shift]

/-- Shift compatibility of `uSeq`: shifting $B$ by $m$ shifts $u_n$ by $m$. -/
theorem uSeq_shift (B : ℤ → Mat2ℂ) (m : ℤ) (n : ℕ) (j : ℤ) :
    uSeq (fun k ↦ B (k + m)) n j = uSeq B n (j + m) := by
  simp only [uSeq_def, seqProd_shift]
  congr 2; ring

/-- Shift compatibility of `sLim`: $E^s_{B(\cdot + m)}(j) = E^s_B(j + m)$. -/
theorem sLim_shift (B : ℤ → Mat2ℂ) (m j : ℤ) :
    sLim (fun k ↦ B (k + m)) j = sLim B (j + m) := by
  simp only [sLim_def, sSeq_shift]

/-- Shift compatibility of `uLim`: $E^u_{B(\cdot + m)}(j) = E^u_B(j + m)$. -/
theorem uLim_shift (B : ℤ → Mat2ℂ) (m j : ℤ) :
    uLim (fun k ↦ B (k + m)) j = uLim B (j + m) := by
  simp only [uLim_def, uSeq_shift]

/-- Nonzero scalar scaling preserves `sLim` under boundedness and (SVG). -/
theorem sLim_smul_eq {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) (hsvg : HasSVG B)
    {c : ℤ → ℂ} (hc : ∀ k : ℤ, c k ≠ 0) (j : ℤ) :
    sLim (fun k ↦ c k • B k) j = sLim B j := by
  rw [isBoundedSeq_def] at hB
  rw [hasSVG_def] at hsvg
  rcases hB with ⟨M, hM, hB⟩
  rcases hsvg with ⟨C, μ, hsvg⟩
  obtain ⟨N₀, hN₀⟩ := eventually_not_isDegenerate_of_hasSVGWith hM (fun k ↦ (hB k).le) hsvg
  have hev : ∀ᶠ n : ℕ in atTop, sSeq (fun k ↦ c k • B k) n j = sSeq B n j := by
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [sSeq_def, sSeq_def, seqProd_smul]
    exact sDir_smul (Finset.prod_ne_zero_iff.2 fun k _ ↦ hc _) (hN₀ n j hn)
  have ht := (tendsto_sSeq_sLim hM (fun k ↦ (hB k).le) hsvg j).congr'
    (hev.mono fun _ h ↦ h.symm)
  exact ht.limUnder_eq

/-- Nonzero scalar scaling preserves `uLim` under boundedness and (SVG). -/
theorem uLim_smul_eq {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) (hsvg : HasSVG B)
    {c : ℤ → ℂ} (hc : ∀ k : ℤ, c k ≠ 0) (j : ℤ) :
    uLim (fun k ↦ c k • B k) j = uLim B j := by
  rw [isBoundedSeq_def] at hB
  rw [hasSVG_def] at hsvg
  rcases hB with ⟨M, hM, hB⟩
  rcases hsvg with ⟨C, μ, hsvg⟩
  obtain ⟨N₀, hN₀⟩ := eventually_not_isDegenerate_of_hasSVGWith hM (fun k ↦ (hB k).le) hsvg
  have hev : ∀ᶠ n : ℕ in atTop, uSeq (fun k ↦ c k • B k) n j = uSeq B n j := by
    rw [eventually_atTop]
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [uSeq_def, uSeq_def, seqProd_smul]
    exact uDir_smul (Finset.prod_ne_zero_iff.2 fun k _ ↦ hc _) (hN₀ n (j - n) hn)
  have ht := (tendsto_uSeq_uLim hM (fun k ↦ (hB k).le) hsvg j).congr'
    (hev.mono fun _ h ↦ h.symm)
  exact ht.limUnder_eq

/-- Remark `\label{r:InvDirectionSingularCase}` (stable part `\eqref{eq:Es_singularCase}`):
if $\det B(j) = 0$ and `HasSVG B`, then for every $j' \le j$,
$E^s(j') = \ker B_{j - j' + 1}(j')$. -/
theorem sLim_eq_ker_of_det_eq_zero {B : ℤ → Mat2ℂ} (hsvg : HasSVG B) {j : ℤ}
    (hdet : (B j).det = 0) {j' : ℤ} (hj' : j' ≤ j) :
    lineSubmodule (sLim B j') =
      LinearMap.ker (seqProd B (j - j' + 1).toNat j').toEuclideanLin := by
  rw [hasSVG_def] at hsvg
  rcases hsvg with ⟨C, μ, hsvg⟩
  obtain ⟨_, _, hne⟩ := hsvg.pos_and_ne
  set m : ℕ := (j - j' + 1).toNat
  have hm_pos : 1 ≤ m := by omega
  have hm_eq : (m : ℤ) = j - j' + 1 := Int.toNat_of_nonneg (by omega)
  have hm_ne : seqProd B m j' ≠ 0 := by
    have h := hne (m - 1) j'
    rwa [Nat.sub_add_cancel hm_pos] at h
  have hm_det : (seqProd B m j').det = 0 := by
    rw [det_seqProd]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : m - 1 < m)) ?_
    have hidx : j' + ((m - 1 : ℕ) : ℤ) = j := by
      have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub hm_pos
      omega
    rw [hidx, hdet]
  have hconst : ∀ n : ℕ, m ≤ n → sSeq B n j' = sSeq B m j' := by
    intro n hn
    have hn_pos : 1 ≤ n := hm_pos.trans hn
    have hn_ne : seqProd B n j' ≠ 0 := by
      have h := hne (n - 1) j'
      rwa [Nat.sub_add_cancel hn_pos] at h
    have hn_det : (seqProd B n j').det = 0 := by
      rw [det_seqProd]
      refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : m - 1 < n)) ?_
      have hidx : j' + ((m - 1 : ℕ) : ℤ) = j := by
        have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Nat.cast_sub hm_pos
        omega
      rw [hidx, hdet]
    have hker_eq : LinearMap.ker (seqProd B n j').toEuclideanLin =
        LinearMap.ker (seqProd B m j').toEuclideanLin := by
      have hsub : LinearMap.ker (seqProd B m j').toEuclideanLin ≤
          LinearMap.ker (seqProd B n j').toEuclideanLin := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        have hdecomp : seqProd B n j' = seqProd B (n - m) (j' + m) * seqProd B m j' := by
          have h := seqProd_add B (n - m) m j'
          rwa [Nat.sub_add_cancel hn] at h
        rw [hdecomp]
        have hlin : (seqProd B (n - m) (j' + m) * seqProd B m j').toEuclideanLin x =
            (seqProd B (n - m) (j' + m)).toEuclideanLin ((seqProd B m j').toEuclideanLin x) := by
          ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
        rw [hlin, hx, map_zero]
      have hrk_m : Module.finrank ℂ (LinearMap.ker (seqProd B m j').toEuclideanLin) = 1 := by
        rw [← sDir_eq_ker_of_det_eq_zero hm_ne hm_det, finrank_lineSubmodule]
      have hrk_n : Module.finrank ℂ (LinearMap.ker (seqProd B n j').toEuclideanLin) = 1 := by
        rw [← sDir_eq_ker_of_det_eq_zero hn_ne hn_det, finrank_lineSubmodule]
      exact (Submodule.eq_of_le_of_finrank_eq hsub (hrk_m.trans hrk_n.symm)).symm
    apply lineSubmodule_injective 1
    rw [sSeq_def, sSeq_def, sDir_eq_ker_of_det_eq_zero hn_ne hn_det,
      sDir_eq_ker_of_det_eq_zero hm_ne hm_det, hker_eq]
  have ht : Tendsto (fun n ↦ sSeq B n j') atTop (𝓝 (sSeq B m j')) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun n hn ↦ (hconst n hn).symm⟩)
  rw [sLim_def, ht.limUnder_eq, sSeq_def]
  exact sDir_eq_ker_of_det_eq_zero hm_ne hm_det

/-- Remark `\label{r:InvDirectionSingularCase}` (unstable part `\eqref{eq:Eu_singularCase}`):
if $\det B(j) = 0$ and `HasSVG B`, then for every $j' > j$,
$E^u(j') = \mathrm{range}\, B_{j' - j}(j)$. -/
theorem uLim_eq_range_of_det_eq_zero {B : ℤ → Mat2ℂ} (hsvg : HasSVG B) {j : ℤ}
    (hdet : (B j).det = 0) {j' : ℤ} (hj' : j < j') :
    lineSubmodule (uLim B j') =
      LinearMap.range (seqProd B (j' - j).toNat j).toEuclideanLin := by
  rw [hasSVG_def] at hsvg
  rcases hsvg with ⟨C, μ, hsvg⟩
  obtain ⟨_, _, hne⟩ := hsvg.pos_and_ne
  set m : ℕ := (j' - j).toNat
  have hm_pos : 1 ≤ m := by omega
  have hm_eq : (m : ℤ) = j' - j := Int.toNat_of_nonneg (by omega)
  have hm_ne : seqProd B m j ≠ 0 := by
    have h := hne (m - 1) j
    rwa [Nat.sub_add_cancel hm_pos] at h
  have hm_det : (seqProd B m j).det = 0 := by
    rw [det_seqProd]
    refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : 0 < m)) ?_
    simp [hdet]
  have hconst : ∀ n : ℕ, m ≤ n → uSeq B n j' = uSeq B m j' := by
    intro n hn
    have hn_pos : 1 ≤ n := hm_pos.trans hn
    have hn_ne : seqProd B n (j' - n) ≠ 0 := by
      have h := hne (n - 1) (j' - n)
      rwa [Nat.sub_add_cancel hn_pos] at h
    have hn_det : (seqProd B n (j' - n)).det = 0 := by
      rw [det_seqProd]
      refine Finset.prod_eq_zero (Finset.mem_range.2 (by omega : n - m < n)) ?_
      have hidx : j' - (n : ℤ) + ((n - m : ℕ) : ℤ) = j := by
        have : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub hn
        omega
      rw [hidx, hdet]
    have hjm : j' - (m : ℤ) = j := by omega
    have hrange_eq : LinearMap.range (seqProd B n (j' - n)).toEuclideanLin =
        LinearMap.range (seqProd B m (j' - m)).toEuclideanLin := by
      have hsub : LinearMap.range (seqProd B n (j' - n)).toEuclideanLin ≤
          LinearMap.range (seqProd B m (j' - m)).toEuclideanLin := by
        rintro y ⟨x, rfl⟩
        have hdecomp : seqProd B n (j' - n) =
            seqProd B m (j' - m) * seqProd B (n - m) (j' - n) := by
          have h := seqProd_add B m (n - m) (j' - n)
          have h1 : m + (n - m) = n := Nat.add_sub_cancel' hn
          have h2 : j' - (n : ℤ) + ((n - m : ℕ) : ℤ) = j' - (m : ℤ) := by
            have : ((n - m : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) := Nat.cast_sub hn
            omega
          rw [h1, h2] at h
          exact h
        rw [hdecomp]
        have hlin : (seqProd B m (j' - m) * seqProd B (n - m) (j' - n)).toEuclideanLin x =
            (seqProd B m (j' - m)).toEuclideanLin
              ((seqProd B (n - m) (j' - n)).toEuclideanLin x) := by
          ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
        rw [hlin]
        exact ⟨(seqProd B (n - m) (j' - n)).toEuclideanLin x, rfl⟩
      have hrk_m :
          Module.finrank ℂ (LinearMap.range (seqProd B m (j' - m)).toEuclideanLin) = 1 := by
        rw [hjm, ← uDir_eq_range_of_det_eq_zero hm_ne hm_det, finrank_lineSubmodule]
      have hrk_n :
          Module.finrank ℂ (LinearMap.range (seqProd B n (j' - n)).toEuclideanLin) = 1 := by
        rw [← uDir_eq_range_of_det_eq_zero hn_ne hn_det, finrank_lineSubmodule]
      exact Submodule.eq_of_le_of_finrank_eq hsub (hrk_n.trans hrk_m.symm)
    apply lineSubmodule_injective 1
    rw [uSeq_def, uSeq_def, hjm, uDir_eq_range_of_det_eq_zero hn_ne hn_det,
      uDir_eq_range_of_det_eq_zero hm_ne hm_det, ← hjm, hrange_eq]
  have ht : Tendsto (fun n ↦ uSeq B n j') atTop (𝓝 (uSeq B m j')) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m, fun n hn ↦ (hconst n hn).symm⟩)
  have hjm : j' - (m : ℤ) = j := by omega
  rw [uLim_def, ht.limUnder_eq, uSeq_def, hjm]
  exact uDir_eq_range_of_det_eq_zero hm_ne hm_det

/-- Case s.I step estimate (L657–664): when $\det B(j) \neq 0$,
$d(B(j)^{-1} \cdot s_n(j + 1), s_{n+1}(j)) \le 4 M C \mu^{-n}$. -/
private theorem cp1Dist_matAct_inv_sSeq_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    {j : ℤ} (hdet : (B j).det ≠ 0) (n : ℕ) :
    cp1Dist (matAct (B j)⁻¹ (sSeq B n (j + 1))) (sSeq B (n + 1) j) ≤
      4 * M * C * μ ^ (-(n : ℤ)) := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hne : seqProd B (n + 1) j ≠ 0 := hne_all n j
  have hs1_pos : 0 < sigma1 (seqProd B (n + 1) j) := sigma1_pos_iff.2 hne
  obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (sSeq B n (j + 1))
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  have hinv_det : (B j)⁻¹.det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (Matrix.det_nonsing_inv_mul_det (B j) (isUnit_iff_ne_zero.2 hdet))
  have hBw0 : (B j)⁻¹.toEuclideanLin w ≠ 0 :=
    (notInKernel_iff_of_ne_zero hw0 hw_mem).1 (notInKernel_of_det_ne_zero hinv_det _)
  let v : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize ((B j)⁻¹.toEuclideanLin w)
  have hv_norm : ‖v‖ = 1 := NormedSpace.norm_normalize hBw0
  have hv_mem : v ∈ lineSubmodule (matAct (B j)⁻¹ (sSeq B n (j + 1))) := by
    rw [matAct_eq_ofNeZero hw0 hw_mem hBw0, ofNeZero_def, lineSubmodule_mk]
    exact Submodule.mem_span_singleton_self _
  have hBinv_norm : ‖(B j)⁻¹.toEuclideanLin w‖⁻¹ ≤ M := by
    have hs2_inv : 0 < sigma2 (B j)⁻¹ := sigma2_pos_iff.2 hinv_det
    have hlow : sigma2 (B j)⁻¹ ≤ ‖(B j)⁻¹.toEuclideanLin w‖ := by
      simpa [hw_norm] using sigma2_mul_norm_le (B j)⁻¹ w
    calc ‖(B j)⁻¹.toEuclideanLin w‖⁻¹
        ≤ (sigma2 (B j)⁻¹)⁻¹ := inv_anti₀ hs2_inv hlow
      _ = sigma1 (B j) := by rw [sigma2_inv hdet, inv_inv]
      _ ≤ M := by rw [sigma1_def]; exact hB j
  have hprod_v : (seqProd B (n + 1) j).toEuclideanLin v =
      ((‖(B j)⁻¹.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • (seqProd B n (j + 1)).toEuclideanLin w := by
    have h1 : (B j * (B j)⁻¹).toEuclideanLin w = w := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
      ext i; simp [toEuclideanLin]
    have h2 : (seqProd B (n + 1) j).toEuclideanLin ((B j)⁻¹.toEuclideanLin w) =
        (seqProd B n (j + 1)).toEuclideanLin w := by
      rw [seqProd_succ_right]
      have hlin : (seqProd B n (j + 1) * B j).toEuclideanLin ((B j)⁻¹.toEuclideanLin w) =
          (seqProd B n (j + 1)).toEuclideanLin ((B j * (B j)⁻¹).toEuclideanLin w) := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, h1]
    have hv_eq : v =
        ((‖(B j)⁻¹.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • (B j)⁻¹.toEuclideanLin w := by
      simp only [v, NormedSpace.normalize]
      exact algebraMap_smul (R := ℝ) ℂ _ _
    rw [hv_eq, map_smul, h2]
  rw [sSeq_def] at hw_mem
  have happly : ‖(seqProd B (n + 1) j).toEuclideanLin v‖ ≤ M * sigma2 (seqProd B n (j + 1)) := by
    rw [hprod_v, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      norm_apply_sDir (seqProd B n (j + 1)) hw_norm hw_mem]
    exact mul_le_mul_of_nonneg_right hBinv_norm (sigma2_nonneg _)
  have hs2_succ : sigma2 (seqProd B (n + 1) j) ≤ M * sigma2 (seqProd B n (j + 1)) := by
    rw [seqProd_succ_right]
    calc sigma2 (seqProd B n (j + 1) * B j)
        ≤ sigma2 (seqProd B n (j + 1)) * sigma1 (B j) := sigma2_mul_le_right _ _
      _ ≤ sigma2 (seqProd B n (j + 1)) * M :=
          mul_le_mul_of_nonneg_left (by rw [sigma1_def]; exact hB j) (sigma2_nonneg _)
      _ = M * sigma2 (seqProd B n (j + 1)) := mul_comm _ _
  have hloc := cp1Dist_sDir_le_of_norm_apply_le hne hv_norm hv_mem happly
  have hgap := (hsvg.bound_le n j).2
  rw [div_le_iff₀ hs1_pos] at hgap
  have hnum : 2 * (M * sigma2 (seqProd B n (j + 1)) + sigma2 (seqProd B (n + 1) j)) ≤
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j) := by
    have h2 : 4 * M * sigma2 (seqProd B n (j + 1)) ≤
        4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j)) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith [show 4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j)) =
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) j) by ring]
  rw [sSeq_def (n := n + 1)]
  exact hloc.trans ((div_le_iff₀ hs1_pos).2 hnum)

/-- $B$-invariance of $E^s = \mathrm{sLim}\, B$ (`\label{l:SVGImpliesExistence}`,
Cases s.I and s.II). -/
theorem isBInvariant_sLim {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) (hsvg : HasSVG B) :
    IsBInvariant B (sLim B) := by
  rw [isBInvariant_def]
  intro j
  rw [isBoundedSeq_def] at hB
  rw [hasSVG_def] at hsvg
  rcases hB with ⟨M, hM, hB⟩
  rcases hsvg with ⟨C, μ, hsvg⟩
  by_cases hdet : (B j).det = 0
  · rw [lineInvariant_def]
    intro y hy
    rw [Submodule.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hsvg' : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvg⟩
    rw [sLim_eq_ker_of_det_eq_zero hsvg' hdet le_rfl] at hx
    have hidx : (j - j + 1).toNat = 1 := by omega
    rw [hidx, seqProd_one, LinearMap.mem_ker] at hx
    rw [hx]
    exact (lineSubmodule (sLim B (j + 1))).zero_mem
  · have hinv_det : (B j)⁻¹.det ≠ 0 :=
      left_ne_zero_of_mul_eq_one
        (Matrix.det_nonsing_inv_mul_det (B j) (isUnit_iff_ne_zero.2 hdet))
    have ht_inv : Tendsto (fun n ↦ matAct (B j)⁻¹ (sSeq B n (j + 1))) atTop
        (𝓝 (matAct (B j)⁻¹ (sLim B (j + 1)))) :=
      (continuous_matAct hinv_det).continuousAt.tendsto.comp
        (tendsto_sSeq_sLim hM (fun k ↦ (hB k).le) hsvg (j + 1))
    have ht_succ : Tendsto (fun n ↦ sSeq B (n + 1) j) atTop (𝓝 (sLim B j)) :=
      (tendsto_sSeq_sLim hM (fun k ↦ (hB k).le) hsvg j).comp (tendsto_add_atTop_nat 1)
    have hdist_zero : Tendsto
        (fun n ↦ cp1Dist (matAct (B j)⁻¹ (sSeq B n (j + 1))) (sSeq B (n + 1) j))
        atTop (𝓝 0) := by
      have hμ := hsvg.pos_and_ne.2.1
      have hgeom : Tendsto (fun n : ℕ ↦ (4 * M * C) * (μ⁻¹) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
          (inv_lt_one_of_one_lt₀ hμ)).const_mul (4 * M * C)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun n ↦ cp1Dist_nonneg _ _) (fun n ↦ ?_)
      have h1 := cp1Dist_matAct_inv_sSeq_le hM (fun k ↦ (hB k).le) hsvg hdet n
      simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using h1
    have ht_lim : Tendsto
        (fun n ↦ cp1Dist (matAct (B j)⁻¹ (sSeq B n (j + 1))) (sSeq B (n + 1) j))
        atTop (𝓝 (cp1Dist (matAct (B j)⁻¹ (sLim B (j + 1))) (sLim B j))) :=
      continuous_cp1Dist.continuousAt.tendsto.comp (ht_inv.prodMk_nhds ht_succ)
    have heq_inv : matAct (B j)⁻¹ (sLim B (j + 1)) = sLim B j :=
      cp1Dist_eq_zero_iff.1 (tendsto_nhds_unique ht_lim hdist_zero)
    have heq : matAct (B j) (sLim B j) = sLim B (j + 1) := by
      rw [← heq_inv, ← matAct_mul (notInKernel_of_det_ne_zero hinv_det _)
        (notInKernel_of_det_ne_zero hdet _),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
      exact (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (by simp) _)).1
        (lineInvariant_one _)
    exact (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hdet _)).2 heq

/-- Case u.I step estimate (L706–715): when $\det B(j) \neq 0$,
$d((B(j)^*)^{-1} \cdot u_n(j)^\perp, u_{n+1}(j + 1)^\perp) \le 4 M C \mu^{-n}$. -/
private theorem cp1Dist_matAct_inv_adj_uSeq_le {B : ℤ → Mat2ℂ} {M C μ : ℝ}
    (hM : 0 < M) (hB : ∀ j : ℤ, ‖B j‖ ≤ M) (hsvg : HasSVGWith B C μ)
    {j : ℤ} (hdet : (B j).det ≠ 0) (n : ℕ) :
    cp1Dist (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uSeq B n j))) (cp1Perp (uSeq B (n + 1) (j + 1))) ≤
      4 * M * C * μ ^ (-(n : ℤ)) := by
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  have hidx : j + 1 - ((n + 1 : ℕ) : ℤ) = j - n := by push_cast; ring
  have hne_orig : seqProd B (n + 1) (j - n) ≠ 0 := hne_all n (j - n)
  have hne : (seqProd B (n + 1) (j - n))ᴴ ≠ 0 :=
    fun h ↦ hne_orig (by simpa using congrArg Matrix.conjTranspose h)
  have hs1_pos : 0 < sigma1 (seqProd B (n + 1) (j - n)) := sigma1_pos_iff.2 hne_orig
  obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (cp1Perp (uSeq B n j))
  rw [uSeq_def, cp1Perp_uDir] at hw_mem
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
  have hdetH : (B j)ᴴ.det ≠ 0 := by
    rw [Matrix.det_conjTranspose]; exact star_ne_zero.2 hdet
  have hinv_det : ((B j)ᴴ)⁻¹.det ≠ 0 :=
    left_ne_zero_of_mul_eq_one
      (Matrix.det_nonsing_inv_mul_det (B j)ᴴ (isUnit_iff_ne_zero.2 hdetH))
  have hBw0 : ((B j)ᴴ)⁻¹.toEuclideanLin w ≠ 0 :=
    (notInKernel_iff_of_ne_zero hw0 hw_mem).1 (notInKernel_of_det_ne_zero hinv_det _)
  let v : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize (((B j)ᴴ)⁻¹.toEuclideanLin w)
  have hv_norm : ‖v‖ = 1 := NormedSpace.norm_normalize hBw0
  have hv_mem : v ∈ lineSubmodule (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uSeq B n j))) := by
    rw [uSeq_def, cp1Perp_uDir, matAct_eq_ofNeZero hw0 hw_mem hBw0, ofNeZero_def, lineSubmodule_mk]
    exact Submodule.mem_span_singleton_self _
  have hBinv_norm : ‖((B j)ᴴ)⁻¹.toEuclideanLin w‖⁻¹ ≤ M := by
    have hs2_inv : 0 < sigma2 ((B j)ᴴ)⁻¹ := sigma2_pos_iff.2 hinv_det
    have hlow : sigma2 ((B j)ᴴ)⁻¹ ≤ ‖((B j)ᴴ)⁻¹.toEuclideanLin w‖ := by
      simpa [hw_norm] using sigma2_mul_norm_le ((B j)ᴴ)⁻¹ w
    calc ‖((B j)ᴴ)⁻¹.toEuclideanLin w‖⁻¹
        ≤ (sigma2 ((B j)ᴴ)⁻¹)⁻¹ := inv_anti₀ hs2_inv hlow
      _ = sigma1 (B j)ᴴ := by rw [sigma2_inv hdetH, inv_inv]
      _ = ‖B j‖ := by rw [sigma1_conjTranspose, sigma1_def]
      _ ≤ M := hB j
  have hprod_v : ((seqProd B (n + 1) (j - n))ᴴ).toEuclideanLin v =
      ((‖((B j)ᴴ)⁻¹.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) •
        ((seqProd B n (j - n))ᴴ).toEuclideanLin w := by
    have h1 : ((B j)ᴴ * ((B j)ᴴ)⁻¹).toEuclideanLin w = w := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetH)]
      ext i; simp [toEuclideanLin]
    have hprod_eq : (seqProd B (n + 1) (j - n))ᴴ =
        (seqProd B n (j - n))ᴴ * (B j)ᴴ := by
      have h := seqProd_succ B n (j - n)
      have hj : j - (n : ℤ) + (n : ℤ) = j := by ring
      rw [hj] at h
      rw [h, Matrix.conjTranspose_mul]
    have h2 : ((seqProd B (n + 1) (j - n))ᴴ).toEuclideanLin (((B j)ᴴ)⁻¹.toEuclideanLin w) =
        ((seqProd B n (j - n))ᴴ).toEuclideanLin w := by
      rw [hprod_eq]
      have hlin : ((seqProd B n (j - n))ᴴ * (B j)ᴴ).toEuclideanLin (((B j)ᴴ)⁻¹.toEuclideanLin w) =
          ((seqProd B n (j - n))ᴴ).toEuclideanLin (((B j)ᴴ * ((B j)ᴴ)⁻¹).toEuclideanLin w) := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, h1]
    have hv_eq : v =
        ((‖((B j)ᴴ)⁻¹.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • ((B j)ᴴ)⁻¹.toEuclideanLin w := by
      simp only [v, NormedSpace.normalize]
      exact algebraMap_smul (R := ℝ) ℂ _ _
    rw [hv_eq, map_smul, h2]
  have happly : ‖((seqProd B (n + 1) (j - n))ᴴ).toEuclideanLin v‖ ≤
      M * sigma2 (seqProd B n (j - n)) := by
    rw [hprod_v, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      norm_apply_sDir (seqProd B n (j - n))ᴴ hw_norm hw_mem, sigma2_conjTranspose]
    exact mul_le_mul_of_nonneg_right hBinv_norm (sigma2_nonneg _)
  have hs2_succ : sigma2 (seqProd B (n + 1) (j - n)) ≤ M * sigma2 (seqProd B n (j - n)) := by
    have h := seqProd_succ B n (j - n)
    have hj : j - (n : ℤ) + (n : ℤ) = j := by ring
    rw [hj] at h
    rw [h]
    refine (sigma2_mul_le_left _ _).trans (mul_le_mul_of_nonneg_right ?_ (sigma2_nonneg _))
    rw [sigma1_def]; exact hB j
  have hloc := cp1Dist_sDir_le_of_norm_apply_le hne hv_norm hv_mem happly
  rw [sigma2_conjTranspose, sigma1_conjTranspose] at hloc
  have hgap := (hsvg.bound_le n (j - n)).1
  rw [div_le_iff₀ hs1_pos] at hgap
  have hnum : 2 * (M * sigma2 (seqProd B n (j - n)) + sigma2 (seqProd B (n + 1) (j - n))) ≤
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - n)) := by
    have h2 : 4 * M * sigma2 (seqProd B n (j - n)) ≤
        4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - n))) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    linarith [show 4 * M * (C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - n))) =
      4 * M * C * μ ^ (-(n : ℤ)) * sigma1 (seqProd B (n + 1) (j - n)) by ring]
  rw [uSeq_def (n := n + 1), hidx, cp1Perp_uDir]
  exact hloc.trans ((div_le_iff₀ hs1_pos).2 hnum)

/-- $B$-invariance of $E^u = \mathrm{uLim}\, B$ (`\label{l:SVGImpliesExistence}`,
Cases u.I and u.II). -/
theorem isBInvariant_uLim {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B) (hsvg : HasSVG B) :
    IsBInvariant B (uLim B) := by
  rw [isBInvariant_def]
  intro j
  rw [isBoundedSeq_def] at hB
  rw [hasSVG_def] at hsvg
  rcases hB with ⟨M, hM, hB⟩
  rcases hsvg with ⟨C, μ, hsvg⟩
  by_cases hdet : (B j).det = 0
  · rw [lineInvariant_def]
    intro y hy
    rw [Submodule.mem_map] at hy
    rcases hy with ⟨x, _, rfl⟩
    have hsvg' : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvg⟩
    rw [uLim_eq_range_of_det_eq_zero hsvg' hdet (lt_add_one j)]
    have hidx : (j + 1 - j).toNat = 1 := by omega
    rw [hidx, seqProd_one]
    exact ⟨x, rfl⟩
  · have hdetH : (B j)ᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]; exact star_ne_zero.2 hdet
    have hinv_det : ((B j)ᴴ)⁻¹.det ≠ 0 :=
      left_ne_zero_of_mul_eq_one
        (Matrix.det_nonsing_inv_mul_det (B j)ᴴ (isUnit_iff_ne_zero.2 hdetH))
    have ht_u : Tendsto (fun n ↦ cp1Perp (uSeq B n j)) atTop (𝓝 (cp1Perp (uLim B j))) :=
      (continuous_cp1Perp.continuousAt.tendsto).comp
        (tendsto_uSeq_uLim hM (fun k ↦ (hB k).le) hsvg j)
    have ht_inv : Tendsto (fun n ↦ matAct ((B j)ᴴ)⁻¹ (cp1Perp (uSeq B n j))) atTop
        (𝓝 (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uLim B j)))) :=
      (continuous_matAct hinv_det).continuousAt.tendsto.comp ht_u
    have ht_succ : Tendsto (fun n ↦ cp1Perp (uSeq B (n + 1) (j + 1))) atTop
        (𝓝 (cp1Perp (uLim B (j + 1)))) :=
      (continuous_cp1Perp.continuousAt.tendsto).comp
        ((tendsto_uSeq_uLim hM (fun k ↦ (hB k).le) hsvg (j + 1)).comp (tendsto_add_atTop_nat 1))
    have hdist_zero : Tendsto
        (fun n ↦ cp1Dist (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uSeq B n j)))
          (cp1Perp (uSeq B (n + 1) (j + 1)))) atTop (𝓝 0) := by
      have hμ := hsvg.pos_and_ne.2.1
      have hgeom : Tendsto (fun n : ℕ ↦ (4 * M * C) * (μ⁻¹) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
          (inv_lt_one_of_one_lt₀ hμ)).const_mul (4 * M * C)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
        (fun n ↦ cp1Dist_nonneg _ _) (fun n ↦ ?_)
      have h1 := cp1Dist_matAct_inv_adj_uSeq_le hM (fun k ↦ (hB k).le) hsvg hdet n
      simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using h1
    have ht_lim : Tendsto
        (fun n ↦ cp1Dist (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uSeq B n j)))
          (cp1Perp (uSeq B (n + 1) (j + 1))))
        atTop (𝓝 (cp1Dist (matAct ((B j)ᴴ)⁻¹ (cp1Perp (uLim B j))) (cp1Perp (uLim B (j + 1))))) :=
      continuous_cp1Dist.continuousAt.tendsto.comp (ht_inv.prodMk_nhds ht_succ)
    have heq_adj : matAct (B j)ᴴ (cp1Perp (uLim B (j + 1))) = cp1Perp (uLim B j) := by
      have h0 : matAct ((B j)ᴴ)⁻¹ (cp1Perp (uLim B j)) = cp1Perp (uLim B (j + 1)) :=
        cp1Dist_eq_zero_iff.1 (tendsto_nhds_unique ht_lim hdist_zero)
      rw [← h0, ← matAct_mul (notInKernel_of_det_ne_zero hinv_det _)
        (notInKernel_of_det_ne_zero hdetH _),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetH)]
      exact (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (by simp) _)).1
        (lineInvariant_one _)
    rw [lineInvariant_iff_forall_unit]
    intro v hv_norm hv_mem
    obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (cp1Perp (uLim B (j + 1)))
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_norm
    have hBw_mem : (B j)ᴴ.toEuclideanLin w ∈ lineSubmodule (cp1Perp (uLim B j)) := by
      have hlin : LineInvariant (B j)ᴴ (cp1Perp (uLim B (j + 1))) (cp1Perp (uLim B j)) :=
        (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hdetH _)).2 heq_adj
      rw [lineInvariant_def] at hlin
      exact hlin (Submodule.mem_map_of_mem hw_mem)
    have hBw_ne : (B j)ᴴ.toEuclideanLin w ≠ 0 :=
      (notInKernel_iff_of_ne_zero hw0 hw_mem).1 (notInKernel_of_det_ne_zero hdetH _)
    have horth_Bw : inner ℂ ((B j)ᴴ.toEuclideanLin w) v = 0 := by
      have ho : IsOrthogonal (cp1Perp (uLim B j)) (uLim B j) := by
        simpa using (isOrthogonal_cp1Perp (uLim B j)).symm
      let ws : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨NormedSpace.normalize ((B j)ᴴ.toEuclideanLin w),
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hBw_ne)⟩
      let vs : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨v, mem_sphere_zero_iff_norm.2 hv_norm⟩
      have hws_mem : (ws : EuclideanSpace ℂ (Fin 2)) ∈ lineSubmodule (cp1Perp (uLim B j)) := by
        change NormedSpace.normalize ((B j)ᴴ.toEuclideanLin w) ∈ _
        rw [NormedSpace.normalize]
        exact (lineSubmodule _).smul_mem _ hBw_mem
      have hws : mk 1 ws = cp1Perp (uLim B j) := (unit_mem_lineSubmodule_iff ws _).1 hws_mem
      have hvs : mk 1 vs = uLim B j := (unit_mem_lineSubmodule_iff vs _).1 hv_mem
      rw [← hws, ← hvs, isOrthogonal_mk_iff] at ho
      have hsc : (B j)ᴴ.toEuclideanLin w =
          ((‖(B j)ᴴ.toEuclideanLin w‖ : ℝ) : ℂ) • (ws : EuclideanSpace ℂ (Fin 2)) := by
        change (B j)ᴴ.toEuclideanLin w =
          ((‖(B j)ᴴ.toEuclideanLin w‖ : ℝ) : ℂ) • NormedSpace.normalize ((B j)ᴴ.toEuclideanLin w)
        rw [NormedSpace.normalize, ← algebraMap_smul (R := ℝ) ℂ, smul_smul,
          ← Complex.coe_algebraMap, ← map_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hBw_ne), map_one, one_smul]
      rw [hsc, inner_smul_left, ho, mul_zero]
    have horth_w : inner ℂ w ((B j).toEuclideanLin v) = 0 := by
      rw [← Matrix.toEuclideanCLM_apply (B j) v, ← ContinuousLinearMap.adjoint_inner_left,
        Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
      exact horth_Bw
    have hw_mk : mk 1 ⟨w, mem_sphere_zero_iff_norm.2 hw_norm⟩ = cp1Perp (uLim B (j + 1)) :=
      (unit_mem_lineSubmodule_iff _ _).1 hw_mem
    by_cases hBv0 : (B j).toEuclideanLin v = 0
    · rw [hBv0]; exact (lineSubmodule _).zero_mem
    · let bs : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
        ⟨NormedSpace.normalize ((B j).toEuclideanLin v),
          mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hBv0)⟩
      have hsc_v : (B j).toEuclideanLin v =
          ((‖(B j).toEuclideanLin v‖ : ℝ) : ℂ) • (bs : EuclideanSpace ℂ (Fin 2)) := by
        change (B j).toEuclideanLin v =
          ((‖(B j).toEuclideanLin v‖ : ℝ) : ℂ) • NormedSpace.normalize ((B j).toEuclideanLin v)
        rw [NormedSpace.normalize, ← algebraMap_smul (R := ℝ) ℂ, smul_smul,
          ← Complex.coe_algebraMap, ← map_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hBv0), map_one, one_smul]
      have horth_pt : IsOrthogonal (cp1Perp (uLim B (j + 1))) (mk 1 bs) := by
        rw [← hw_mk, isOrthogonal_mk_iff]
        change inner ℂ w (bs : EuclideanSpace ℂ (Fin 2)) = 0
        have h0 := horth_w
        rw [hsc_v, inner_smul_right] at h0
        have hnorm_ne : ((‖(B j).toEuclideanLin v‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hBv0)
        exact (mul_eq_zero.1 h0).resolve_left hnorm_ne
      have hbs_eq : mk 1 bs = uLim B (j + 1) := by
        have h := eq_cp1Perp_of_isOrthogonal horth_pt
        rwa [cp1Perp_cp1Perp] at h
      rw [hsc_v]
      exact (lineSubmodule _).smul_mem _ ((unit_mem_lineSubmodule_iff bs _).2 hbs_eq)

/-- Helper: uniform convergence from an exponential tail bound `d(f n j, L j) ≤ K * μ ^ (-n)`. -/
private theorem uniform_tendsto_of_cp1Dist_le {f : ℕ → ℤ → CP1} {L : ℤ → CP1} {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 1 < μ)
    (hbound : ∀ (n : ℕ) (j : ℤ), cp1Dist (f n j) (L j) ≤ K * μ ^ (-(n : ℤ))) :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (j : ℤ), N ≤ n → cp1Dist (f n j) (L j) < ε := by
  intro ε hε
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hlim : Tendsto (fun n : ℕ ↦ K * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith))
      hinv_lt).const_mul K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨N, fun n j hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hK (pow_nonneg (inv_nonneg.2 (by linarith)) _))] at hdist
  refine lt_of_le_of_lt (hbound n j) ?_
  simpa [_root_.zpow_neg, zpow_natCast, inv_pow] using hdist

/-- Existence and uniform convergence of $B$-invariant maps
$E^u, E^s : \mathbb{Z} \to \mathbb{CP}^1$ under boundedness and (SVG)
(`\label{l:SVGImpliesExistence}`). -/
theorem exists_invariant_directions_of_svg {B : ℤ → Mat2ℂ}
    (hB : IsBoundedSeq B) (hsvg : HasSVG B) :
    ∃ Eu Es : ℤ → CP1, IsBInvariant B Eu ∧ IsBInvariant B Es ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (j : ℤ), N ≤ n → cp1Dist (sSeq B n j) (Es j) < ε) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ (n : ℕ) (j : ℤ), N ≤ n → cp1Dist (uSeq B n j) (Eu j) < ε) := by
  refine ⟨uLim B, sLim B, isBInvariant_uLim hB hsvg, isBInvariant_sLim hB hsvg, ?_, ?_⟩
  · rw [isBoundedSeq_def] at hB
    rw [hasSVG_def] at hsvg
    rcases hB with ⟨M, hM, hB⟩
    rcases hsvg with ⟨C, μ, hsvg⟩
    obtain ⟨hC, hμ, _⟩ := hsvg.pos_and_ne
    have hK : 0 ≤ 4 * M * C / (1 - μ⁻¹) :=
      div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
    exact uniform_tendsto_of_cp1Dist_le hK hμ (cp1Dist_sSeq_sLim_le hM (fun k ↦ (hB k).le) hsvg)
  · rw [isBoundedSeq_def] at hB
    rw [hasSVG_def] at hsvg
    rcases hB with ⟨M, hM, hB⟩
    rcases hsvg with ⟨C, μ, hsvg⟩
    obtain ⟨hC, hμ, _⟩ := hsvg.pos_and_ne
    have hK : 0 ≤ 4 * M * C / (1 - μ⁻¹) :=
      div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
    exact uniform_tendsto_of_cp1Dist_le hK hμ (cp1Dist_uSeq_uLim_le hM (fun k ↦ (hB k).le) hsvg)

end LimitsAndInvariance

/-! ### 4. Separation $E^u(j) \neq E^s(j)$ in the singular case
(`\label{l:EsNeqEu_singularCase}`) -/

section SingularSeparation

/-- Helper: contradiction from simultaneous lower bound `σ₁(A_{n+1}) / M ≤ ‖A_n v‖` and upper
bound `‖A_n v‖ ≤ σ₂(A_n) + (K / 2) μ^{-n} σ₁(A_n)` under (SVG) and (FI). -/
private theorem absurd_ratio_bounds {A_n A_n1 : Mat2ℂ} {M C μ ε : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hμ : 1 < μ) (_hε : 0 < ε) (hne_n1 : A_n1 ≠ 0)
    {n : ℕ} {norm_v : ℝ}
    (hlow : sigma1 A_n1 / M ≤ norm_v)
    (hup : norm_v ≤ sigma2 A_n + ((4 * M * C / (1 - μ⁻¹)) / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n)
    (hsvg_n : sigma2 A_n ≤ C * μ ^ (-(n : ℤ)) * sigma1 A_n1)
    (hfi_n : sigma1 A_n ≤ C * μ ^ ((1 - ε) * (n : ℝ)) * sigma1 A_n1)
    (hsmall1 : M * C * (μ⁻¹) ^ n < 1 / 2)
    (hsmall2 : (M * (4 * M * C / (1 - μ⁻¹)) * C / 2) * (μ ^ (-ε)) ^ n < 1 / 2) : False := by
  set K := 4 * M * C / (1 - μ⁻¹)
  have hs1_n1_pos : 0 < sigma1 A_n1 := sigma1_pos_iff.2 hne_n1
  have hterm1 : M * sigma2 A_n / sigma1 A_n1 < 1 / 2 := by
    have hle1 : M * sigma2 A_n ≤ M * C * μ ^ (-(n : ℤ)) * sigma1 A_n1 := by
      calc M * sigma2 A_n
          ≤ M * (C * μ ^ (-(n : ℤ)) * sigma1 A_n1) := mul_le_mul_of_nonneg_left hsvg_n hM.le
        _ = M * C * μ ^ (-(n : ℤ)) * sigma1 A_n1 := by ring
    calc M * sigma2 A_n / sigma1 A_n1
        ≤ M * C * μ ^ (-(n : ℤ)) := (div_le_iff₀ hs1_n1_pos).2 hle1
      _ = M * C * (μ⁻¹) ^ n := by simp [_root_.zpow_neg, inv_pow]
      _ < 1 / 2 := hsmall1
  have hterm2 : M * ((K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n) / sigma1 A_n1 < 1 / 2 := by
    have hK_nn : 0 ≤ K := div_nonneg (by positivity) (by linarith [inv_lt_one_of_one_lt₀ hμ])
    have hpow_comb : μ ^ (-(n : ℤ)) * μ ^ ((1 - ε) * (n : ℝ)) = (μ ^ (-ε)) ^ n := by
      rw [← Real.rpow_intCast μ (-(n : ℤ)), ← Real.rpow_add (by linarith),
        ← Real.rpow_natCast (μ ^ (-ε)) n, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    have hle2 : M * ((K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n) ≤
        (M * K * C / 2) * (μ ^ (-ε)) ^ n * sigma1 A_n1 := by
      have hmul := mul_le_mul_of_nonneg_left hfi_n
        (mul_nonneg (mul_nonneg hM.le (div_nonneg hK_nn two_pos.le))
          (zpow_nonneg (a := μ) (by linarith) (-(n : ℤ))))
      calc M * ((K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n)
          = M * (K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n := by ring
        _ ≤ M * (K / 2) * μ ^ (-(n : ℤ)) * (C * μ ^ ((1 - ε) * (n : ℝ)) * sigma1 A_n1) := hmul
        _ = (M * K * C / 2) * (μ ^ (-(n : ℤ)) * μ ^ ((1 - ε) * (n : ℝ))) * sigma1 A_n1 := by ring
        _ = (M * K * C / 2) * (μ ^ (-ε)) ^ n * sigma1 A_n1 := by rw [hpow_comb]
    calc M * ((K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n) / sigma1 A_n1
        ≤ (M * K * C / 2) * (μ ^ (-ε)) ^ n := (div_le_iff₀ hs1_n1_pos).2 hle2
      _ < 1 / 2 := hsmall2
  have h1 : sigma1 A_n1 ≤ M * (sigma2 A_n + (K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n) := by
    rw [div_le_iff₀ hM] at hlow
    have h2 : sigma1 A_n1 ≤ M * norm_v := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hup hM.le)
  have h2 : (M * sigma2 A_n + M * ((K / 2) * μ ^ (-(n : ℤ)) * sigma1 A_n)) / sigma1 A_n1 < 1 := by
    rw [add_div]; linarith
  rw [div_lt_one hs1_n1_pos] at h2
  linarith

/-- Helper: find a large index `n ≥ 1` where both `(M * C) * (μ⁻¹)^n < 1/2` and
`(M * K * C / 2) * (μ^(-ε))^n < 1/2`. -/
private theorem exists_large_n_of_svg_fi {M C μ ε : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hμ : 1 < μ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      M * C * (μ⁻¹) ^ n < 1 / 2 ∧
      (M * (4 * M * C / (1 - μ⁻¹)) * C / 2) * (μ ^ (-ε)) ^ n < 1 / 2 := by
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  have hpow_neg_eps_lt : μ ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hμ (by linarith)
  set K := 4 * M * C / (1 - μ⁻¹)
  have hlim1 : Tendsto (fun n : ℕ ↦ (M * C) * (μ⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.2 (by linarith)) hinv_lt).const_mul (M * C)
  have hlim2 : Tendsto (fun n : ℕ ↦ (M * K * C / 2) * (μ ^ (-ε)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by linarith) _)
      hpow_neg_eps_lt).const_mul (M * K * C / 2)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim1 (1 / 2 : ℝ) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim2 (1 / 2 : ℝ) (by norm_num)
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, ?_, ?_⟩
  · have hle1 : N₁ ≤ max (max N₁ N₂) 1 := (le_max_left N₁ N₂).trans (le_max_left _ 1)
    have hdist1 := hN₁ (max (max N₁ N₂) 1) hle1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (mul_nonneg hM.le hC.le) (pow_nonneg (inv_nonneg.2 (by linarith)) _))] at hdist1
  · have hle2 : N₂ ≤ max (max N₁ N₂) 1 := (le_max_right N₁ N₂).trans (le_max_left _ 1)
    have hdist2 := hN₂ (max (max N₁ N₂) 1) hle2
    have hK_nn : 0 ≤ K := div_nonneg (by positivity) (by linarith)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (by positivity) (pow_nonneg (Real.rpow_nonneg (by linarith) _) _))] at hdist2

/-- Case I of Lemma `\label{l:EsNeqEu_singularCase}` (L765–783): if $\det B(j - 1) = 0$, then
$E^u(j) \neq E^s(j)$. -/
private theorem uLim_ne_sLim_of_det_pred_eq_zero {B : ℤ → Mat2ℂ}
    {M C μ ε : ℝ} (hM : 0 < M) (hB : ∀ k : ℤ, ‖B k‖ ≤ M)
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε)
    {j : ℤ} (hdet : (B (j - 1)).det = 0) :
    uLim B j ≠ sLim B j := by
  intro heq
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  obtain ⟨_, _, hε, _⟩ := hfi.pos_params
  obtain ⟨n, hn1, hsmall1, hsmall2⟩ := exists_large_n_of_svg_fi hM hC hμ hε
  have hne_n1 : seqProd B (n + 1) (j - 1) ≠ 0 := hne_all n (j - 1)
  have hs1_n1_pos : 0 < sigma1 (seqProd B (n + 1) (j - 1)) := sigma1_pos_iff.2 hne_n1
  obtain ⟨w, hw_norm, hw_mem⟩ :=
    exists_unitVec_mem_lineSubmodule (cp1Perp (sSeq B (n + 1) (j - 1)))
  rw [sSeq_def] at hw_mem
  have hBn1_w : ‖(seqProd B (n + 1) (j - 1)).toEuclideanLin w‖ =
      sigma1 (seqProd B (n + 1) (j - 1)) :=
    norm_apply_cp1Perp_sDir (seqProd B (n + 1) (j - 1)) hw_norm hw_mem
  have hprod_rel : seqProd B (n + 1) (j - 1) = seqProd B n j * B (j - 1) := by
    simpa using seqProd_succ_right B n (j - 1)
  have hBw_ne : (B (j - 1)).toEuclideanLin w ≠ 0 := by
    intro h0
    have h1 : (seqProd B (n + 1) (j - 1)).toEuclideanLin w = 0 := by
      rw [hprod_rel]
      have hlin : (seqProd B n j * B (j - 1)).toEuclideanLin w =
          (seqProd B n j).toEuclideanLin ((B (j - 1)).toEuclideanLin w) := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, h0, map_zero]
    rw [h1, norm_zero] at hBn1_w
    linarith
  let u : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize ((B (j - 1)).toEuclideanLin w)
  have hu_norm : ‖u‖ = 1 := NormedSpace.norm_normalize hBw_ne
  have hu_eq : u =
      ((‖(B (j - 1)).toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • (B (j - 1)).toEuclideanLin w := by
    simp only [u, NormedSpace.normalize]
    exact algebraMap_smul (R := ℝ) ℂ _ _
  have hu_mem : u ∈ lineSubmodule (uLim B j) := by
    have hsvg' : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvg⟩
    rw [uLim_eq_range_of_det_eq_zero hsvg' hdet (sub_one_lt j)]
    have hidx : (j - (j - 1)).toNat = 1 := by omega
    rw [hidx, seqProd_one, hu_eq]
    exact Submodule.smul_mem _ _ ⟨w, rfl⟩
  have hBw_le : ‖(B (j - 1)).toEuclideanLin w‖ ≤ M := by
    calc ‖(B (j - 1)).toEuclideanLin w‖
        ≤ sigma1 (B (j - 1)) * ‖w‖ := norm_toEuclideanLin_le_sigma1 _ _
      _ = ‖B (j - 1)‖ := by rw [sigma1_def, hw_norm, mul_one]
      _ ≤ M := hB (j - 1)
  have hBn_u : sigma1 (seqProd B (n + 1) (j - 1)) / M ≤ ‖(seqProd B n j).toEuclideanLin u‖ := by
    have hlin : (seqProd B n j).toEuclideanLin ((B (j - 1)).toEuclideanLin w) =
        (seqProd B (n + 1) (j - 1)).toEuclideanLin w := by
      rw [hprod_rel]
      ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hu_eq, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      hlin, hBn1_w, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hs1_n1_pos.le (norm_pos_iff.2 hBw_ne) hBw_le
  have hu_mem_s : u ∈ lineSubmodule (sLim B j) := heq ▸ hu_mem
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sSeq B n j)
  obtain ⟨ep, c₁, c₂, hep_norm, hep_mem, _, hu_dec, hc_sq, hc₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hu_norm
  rw [sSeq_def] at hes_mem hep_mem
  have hc₁_le : ‖c₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, norm_nonneg c₁]
  have hu_mk : mk 1 ⟨u, mem_sphere_zero_iff_norm.2 hu_norm⟩ = sLim B j :=
    (unit_mem_lineSubmodule_iff _ _).1 hu_mem_s
  set K := 4 * M * C / (1 - μ⁻¹)
  have hc₂_le : ‖c₂‖ ≤ (K / 2) * μ ^ (-(n : ℤ)) := by
    have hd := cp1Dist_sSeq_sLim_le hM hB hsvg n j
    rw [cp1Dist_comm, ← hu_mk, ← hc₂_dist] at hd
    dsimp only [K]
    linarith
  have hBn_u_upper : ‖(seqProd B n j).toEuclideanLin u‖ ≤
      sigma2 (seqProd B n j) + (K / 2) * μ ^ (-(n : ℤ)) * sigma1 (seqProd B n j) := by
    have hmap : (seqProd B n j).toEuclideanLin u =
        c₁ • (seqProd B n j).toEuclideanLin es + c₂ • (seqProd B n j).toEuclideanLin ep := by
      rw [hu_dec, map_add, map_smul, map_smul]
    calc ‖(seqProd B n j).toEuclideanLin u‖
        ≤ ‖c₁ • (seqProd B n j).toEuclideanLin es‖ +
            ‖c₂ • (seqProd B n j).toEuclideanLin ep‖ := by rw [hmap]; exact norm_add_le _ _
      _ = ‖c₁‖ * sigma2 (seqProd B n j) + ‖c₂‖ * sigma1 (seqProd B n j) := by
          rw [norm_smul, norm_smul, norm_apply_sDir _ hes_norm hes_mem,
            norm_apply_cp1Perp_sDir _ hep_norm hep_mem]
      _ ≤ 1 * sigma2 (seqProd B n j) +
            ((K / 2) * μ ^ (-(n : ℤ))) * sigma1 (seqProd B n j) :=
          add_le_add (mul_le_mul_of_nonneg_right hc₁_le (sigma2_nonneg _))
            (mul_le_mul_of_nonneg_right hc₂_le (sigma1_nonneg _))
      _ = sigma2 (seqProd B n j) + (K / 2) * μ ^ (-(n : ℤ)) * sigma1 (seqProd B n j) := by ring
  have hsvg_n := (hsvg.bound_le n (j - 1)).2
  have hsub : j - 1 + 1 = j := sub_add_cancel j 1
  rw [hsub, div_le_iff₀ hs1_n1_pos] at hsvg_n
  have hfi_n := (hfi.bound_le hn1 (j - 1)).2
  rw [hsub, div_le_iff₀ hs1_n1_pos] at hfi_n
  exact absurd_ratio_bounds hM hC hμ hε hne_n1
    hBn_u hBn_u_upper hsvg_n hfi_n hsmall1 hsmall2

/-- Case II of Lemma `\label{l:EsNeqEu_singularCase}` (L785–800): if $\det B(j) = 0$, then
$E^u(j) \neq E^s(j)$. -/
private theorem uLim_ne_sLim_of_det_eq_zero {B : ℤ → Mat2ℂ}
    {M C μ ε : ℝ} (hM : 0 < M) (hB : ∀ k : ℤ, ‖B k‖ ≤ M)
    (hsvg : HasSVGWith B C μ) (hfi : HasFIWith B C μ ε)
    {j : ℤ} (hdet : (B j).det = 0) :
    uLim B j ≠ sLim B j := by
  intro heq
  obtain ⟨hC, hμ, hne_all⟩ := hsvg.pos_and_ne
  obtain ⟨_, _, hε, _⟩ := hfi.pos_params
  obtain ⟨n, hn1, hsmall1, hsmall2⟩ := exists_large_n_of_svg_fi hM hC hμ hε
  have hne_n1 : seqProd B (n + 1) (j - n) ≠ 0 := hne_all n (j - n)
  have hs1_n1_pos : 0 < sigma1 (seqProd B (n + 1) (j - n)) := sigma1_pos_iff.2 hne_n1
  have hidx : j + 1 - ((n + 1 : ℕ) : ℤ) = j - n := by push_cast; ring
  obtain ⟨w, hw_norm, hw_mem⟩ := exists_unitVec_mem_lineSubmodule (uSeq B (n + 1) (j + 1))
  rw [uSeq_def, hidx] at hw_mem
  have hBn1_w : ‖(seqProd B (n + 1) (j - n))ᴴ.toEuclideanLin w‖ =
      sigma1 (seqProd B (n + 1) (j - n)) :=
    norm_conjTranspose_apply_uDir (seqProd B (n + 1) (j - n)) hw_norm hw_mem
  have hprod_rel : (seqProd B (n + 1) (j - n))ᴴ = (seqProd B n (j - n))ᴴ * (B j)ᴴ := by
    have h := seqProd_succ B n (j - n)
    have hj : j - (n : ℤ) + (n : ℤ) = j := by ring
    rw [hj] at h
    rw [h, Matrix.conjTranspose_mul]
  have hBw_ne : (B j)ᴴ.toEuclideanLin w ≠ 0 := by
    intro h0
    have h1 : (seqProd B (n + 1) (j - n))ᴴ.toEuclideanLin w = 0 := by
      rw [hprod_rel]
      have hlin : ((seqProd B n (j - n))ᴴ * (B j)ᴴ).toEuclideanLin w =
          (seqProd B n (j - n))ᴴ.toEuclideanLin ((B j)ᴴ.toEuclideanLin w) := by
        ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hlin, h0, map_zero]
    rw [h1, norm_zero] at hBn1_w
    linarith
  let sPerp : EuclideanSpace ℂ (Fin 2) := NormedSpace.normalize ((B j)ᴴ.toEuclideanLin w)
  have hsPerp_norm : ‖sPerp‖ = 1 := NormedSpace.norm_normalize hBw_ne
  have hsc : sPerp =
      ((‖(B j)ᴴ.toEuclideanLin w‖⁻¹ : ℝ) : ℂ) • (B j)ᴴ.toEuclideanLin w := by
    simp only [sPerp, NormedSpace.normalize]
    exact algebraMap_smul (R := ℝ) ℂ _ _
  have hsPerp_mem : sPerp ∈ lineSubmodule (cp1Perp (sLim B j)) := by
    have hBj_ne : B j ≠ 0 := by simpa using hne_all 0 j
    have hBjH_ne : (B j)ᴴ ≠ 0 := fun h ↦ hBj_ne (by simpa using congrArg Matrix.conjTranspose h)
    have hBjH_det : (B j)ᴴ.det = 0 := by rw [Matrix.det_conjTranspose, hdet, star_zero]
    have hsvg' : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvg⟩
    have hs_eq : sLim B j = sDir (B j) := by
      apply lineSubmodule_injective 1
      rw [sLim_eq_ker_of_det_eq_zero hsvg' hdet le_rfl,
        sDir_eq_ker_of_det_eq_zero hBj_ne hdet]
      have h1 : (j - j + 1).toNat = 1 := by omega
      rw [h1, seqProd_one]
    have hperp_eq : cp1Perp (sLim B j) = uDir (B j)ᴴ := by
      rw [hs_eq, uDir_def, Matrix.conjTranspose_conjTranspose]
    rw [hperp_eq, uDir_eq_range_of_det_eq_zero hBjH_ne hBjH_det, hsc]
    exact Submodule.smul_mem _ _ ⟨w, rfl⟩
  have hBw_le : ‖(B j)ᴴ.toEuclideanLin w‖ ≤ M := by
    calc ‖(B j)ᴴ.toEuclideanLin w‖
        ≤ sigma1 (B j)ᴴ * ‖w‖ := norm_toEuclideanLin_le_sigma1 _ _
      _ = ‖B j‖ := by rw [sigma1_conjTranspose, sigma1_def, hw_norm, mul_one]
      _ ≤ M := hB j
  have hBn_sPerp : sigma1 (seqProd B (n + 1) (j - n)) / M ≤
      ‖(seqProd B n (j - n))ᴴ.toEuclideanLin sPerp‖ := by
    have hlin : (seqProd B n (j - n))ᴴ.toEuclideanLin ((B j)ᴴ.toEuclideanLin w) =
        (seqProd B (n + 1) (j - n))ᴴ.toEuclideanLin w := by
      rw [hprod_rel]
      ext i; simp [toEuclideanLin, Matrix.mulVec_mulVec]
    rw [hsc, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      hlin, hBn1_w, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hs1_n1_pos.le (norm_pos_iff.2 hBw_ne) hBw_le
  have hsPerp_mem_u : sPerp ∈ lineSubmodule (cp1Perp (uLim B j)) := heq ▸ hsPerp_mem
  obtain ⟨es, hes_norm, hes_mem⟩ := exists_unitVec_mem_lineSubmodule (sDir (seqProd B n (j - n))ᴴ)
  obtain ⟨ep, c₁, c₂, hep_norm, hep_mem, _, hsPerp_dec, hc_sq, hc₂_dist, _⟩ :=
    unit_decomp_of_unit_mem_lineSubmodule hes_norm hes_mem hsPerp_norm
  have hc₁_le : ‖c₁‖ ≤ 1 := by nlinarith [sq_nonneg ‖c₁‖, sq_nonneg ‖c₂‖, norm_nonneg c₁]
  have hsPerp_mk : mk 1 ⟨sPerp, mem_sphere_zero_iff_norm.2 hsPerp_norm⟩ = cp1Perp (uLim B j) :=
    (unit_mem_lineSubmodule_iff _ _).1 hsPerp_mem_u
  set K := 4 * M * C / (1 - μ⁻¹)
  have hc₂_le : ‖c₂‖ ≤ (K / 2) * μ ^ (-(n : ℤ)) := by
    have hd := cp1Dist_uSeq_uLim_le hM hB hsvg n j
    rw [← cp1Dist_cp1Perp, uSeq_def, cp1Perp_uDir, cp1Dist_comm, ← hsPerp_mk, ← hc₂_dist] at hd
    dsimp only [K]
    linarith
  have hBn_sPerp_upper : ‖(seqProd B n (j - n))ᴴ.toEuclideanLin sPerp‖ ≤
      sigma2 (seqProd B n (j - n)) + (K / 2) * μ ^ (-(n : ℤ)) * sigma1 (seqProd B n (j - n)) := by
    have hmap : (seqProd B n (j - n))ᴴ.toEuclideanLin sPerp =
        c₁ • (seqProd B n (j - n))ᴴ.toEuclideanLin es +
          c₂ • (seqProd B n (j - n))ᴴ.toEuclideanLin ep := by
      rw [hsPerp_dec, map_add, map_smul, map_smul]
    calc ‖(seqProd B n (j - n))ᴴ.toEuclideanLin sPerp‖
        ≤ ‖c₁ • (seqProd B n (j - n))ᴴ.toEuclideanLin es‖ +
            ‖c₂ • (seqProd B n (j - n))ᴴ.toEuclideanLin ep‖ := by rw [hmap]; exact norm_add_le _ _
      _ = ‖c₁‖ * sigma2 (seqProd B n (j - n)) + ‖c₂‖ * sigma1 (seqProd B n (j - n)) := by
          rw [norm_smul, norm_smul, norm_apply_sDir _ hes_norm hes_mem,
            norm_apply_cp1Perp_sDir _ hep_norm hep_mem, sigma2_conjTranspose,
            sigma1_conjTranspose]
      _ ≤ 1 * sigma2 (seqProd B n (j - n)) +
            ((K / 2) * μ ^ (-(n : ℤ))) * sigma1 (seqProd B n (j - n)) :=
          add_le_add (mul_le_mul_of_nonneg_right hc₁_le (sigma2_nonneg _))
            (mul_le_mul_of_nonneg_right hc₂_le (sigma1_nonneg _))
      _ = sigma2 (seqProd B n (j - n)) +
            (K / 2) * μ ^ (-(n : ℤ)) * sigma1 (seqProd B n (j - n)) := by ring
  have hsvg_n := (hsvg.bound_le n (j - n)).1
  rw [div_le_iff₀ hs1_n1_pos] at hsvg_n
  have hfi_n := (hfi.bound_le hn1 (j - n)).1
  rw [div_le_iff₀ hs1_n1_pos] at hfi_n
  exact absurd_ratio_bounds hM hC hμ hε hne_n1
    hBn_sPerp hBn_sPerp_upper hsvg_n hfi_n hsmall1 hsmall2

/-- Singular separation (`\label{l:EsNeqEu_singularCase}`): if $B$ is bounded, satisfies (SVG)
and (FI), and $\det B(j_0) = 0$ for at least one $j_0 \in \mathbb{Z}$, then
$E^u(j) \neq E^s(j)$ for every $j \in \mathbb{Z}$. -/
theorem uLim_ne_sLim_of_exists_det_eq_zero {B : ℤ → Mat2ℂ} (hB : IsBoundedSeq B)
    (hsvgfi : HasSVGAndFI B) (hsing : ∃ j₀ : ℤ, (B j₀).det = 0) (j : ℤ) :
    uLim B j ≠ sLim B j := by
  rw [isBoundedSeq_def] at hB
  rw [hasSVGAndFI_def] at hsvgfi
  rcases hB with ⟨M, hM, hB⟩
  rcases hsvgfi with ⟨C, μ, ε, hsvg, hfi⟩
  have hB' : IsBoundedSeq B := by rw [isBoundedSeq_def]; exact ⟨M, hM, hB⟩
  have hsvg' : HasSVG B := by rw [hasSVG_def]; exact ⟨C, μ, hsvg⟩
  have hinv_u : IsBInvariant B (uLim B) := isBInvariant_uLim hB' hsvg'
  have hinv_s : IsBInvariant B (sLim B) := isBInvariant_sLim hB' hsvg'
  rcases hsing with ⟨j₀, hj₀⟩
  by_cases hge : j ≤ j₀
  · by_cases hdet_prod : (seqProd B (j₀ - j).toNat j).det = 0
    · rw [det_seqProd, Finset.prod_eq_zero_iff] at hdet_prod
      rcases hdet_prod with ⟨k, hk, hdet_k⟩
      let P : ℕ → Prop := fun m ↦ m < (j₀ - j).toNat ∧ (B (j + m)).det = 0
      classical
      have hexP : ∃ m, P m := ⟨k, Finset.mem_range.1 hk, hdet_k⟩
      set m₀ : ℕ := Nat.find hexP
      have hm₀ : P m₀ := Nat.find_spec hexP
      have hmin : ∀ m < m₀, ¬ P m := fun m hm ↦ Nat.find_min hexP hm
      have hinv_block : (seqProd B m₀ j).det ≠ 0 := by
        rw [det_seqProd, Finset.prod_ne_zero_iff]
        intro r hr
        have hr_lt : r < m₀ := Finset.mem_range.1 hr
        exact fun h0 ↦ hmin r hr_lt ⟨hr_lt.trans hm₀.1, h0⟩
      intro heq
      have hstep_u := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hinv_block _)).1
        (hinv_u.seqProd m₀ j)
      have hstep_s := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hinv_block _)).1
        (hinv_s.seqProd m₀ j)
      have heq_i : uLim B (j + (m₀ : ℤ)) = sLim B (j + (m₀ : ℤ)) := by
        rw [← hstep_u, ← hstep_s, heq]
      exact uLim_ne_sLim_of_det_eq_zero hM (fun r ↦ (hB r).le) hsvg hfi hm₀.2 heq_i
    · intro heq
      have hstep_u := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hdet_prod _)).1
        (hinv_u.seqProd (j₀ - j).toNat j)
      have hstep_s := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hdet_prod _)).1
        (hinv_s.seqProd (j₀ - j).toNat j)
      have hj_eq : j + ((j₀ - j).toNat : ℤ) = j₀ := by omega
      rw [hj_eq] at hstep_u hstep_s
      have heq_j0 : uLim B j₀ = sLim B j₀ := by rw [← hstep_u, ← hstep_s, heq]
      exact uLim_ne_sLim_of_det_eq_zero hM (fun r ↦ (hB r).le) hsvg hfi hj₀ heq_j0
  · have hlt : j₀ < j := lt_of_not_ge hge
    let P : ℕ → Prop := fun m ↦ (B (j - 1 - (m : ℤ))).det = 0
    classical
    have hexP : ∃ m, P m := by
      refine ⟨(j - 1 - j₀).toNat, ?_⟩
      have hidx : j - 1 - ((j - 1 - j₀).toNat : ℤ) = j₀ := by omega
      dsimp only [P]; rw [hidx]; exact hj₀
    set m₀ : ℕ := Nat.find hexP
    have hm₀ : P m₀ := Nat.find_spec hexP
    have hmin : ∀ m < m₀, ¬ P m := fun m hm ↦ Nat.find_min hexP hm
    set j₁ : ℤ := j - 1 - (m₀ : ℤ)
    have hinv_block : (seqProd B m₀ (j₁ + 1)).det ≠ 0 := by
      rw [det_seqProd, Finset.prod_ne_zero_iff]
      intro r hr
      have hr_lt : r < m₀ := Finset.mem_range.1 hr
      have hidx : j₁ + 1 + (r : ℤ) = j - 1 - ((m₀ - 1 - r : ℕ) : ℤ) := by
        dsimp [j₁]
        have : ((m₀ - 1 - r : ℕ) : ℤ) = (m₀ : ℤ) - 1 - (r : ℤ) := by omega
        omega
      rw [hidx]
      exact hmin (m₀ - 1 - r) (by omega)
    intro heq
    have hstep_u := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hinv_block _)).1
      (hinv_u.seqProd m₀ (j₁ + 1))
    have hstep_s := (lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero hinv_block _)).1
      (hinv_s.seqProd m₀ (j₁ + 1))
    have hj_eq : j₁ + 1 + (m₀ : ℤ) = j := by dsimp [j₁]; omega
    rw [hj_eq] at hstep_u hstep_s
    have heq_j1 : uLim B (j₁ + 1) = sLim B (j₁ + 1) := by
      have h1 : matAct (seqProd B m₀ (j₁ + 1)) (uLim B (j₁ + 1)) =
          matAct (seqProd B m₀ (j₁ + 1)) (sLim B (j₁ + 1)) := by
        rw [hstep_u, hstep_s, heq]
      have h2 := congrArg (matAct (seqProd B m₀ (j₁ + 1))⁻¹) h1
      rwa [matAct_inv_matAct hinv_block, matAct_inv_matAct hinv_block] at h2
    have hpred : (B ((j₁ + 1) - 1)).det = 0 := by rw [add_sub_cancel_right]; exact hm₀
    exact uLim_ne_sLim_of_det_pred_eq_zero hM (fun r ↦ (hB r).le) hsvg hfi hpred heq_j1

end SingularSeparation

end Papers.arxiv_2501_15940
