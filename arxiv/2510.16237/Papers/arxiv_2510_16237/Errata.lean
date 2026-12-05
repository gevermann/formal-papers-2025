/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuji Nakatsukasa and Lloyd N. Trefethen,
   "Applications of AAA rational approximation", arXiv:2510.16237 (v1),
   https://arxiv.org/abs/2510.16237 (DOI: https://doi.org/10.1017/S0962492925100263). Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import PaperLib.Analysis.Complex.HermiteRationalIntegral
public import Papers.arxiv_2510_16237.Zolotarev

import all Papers.arxiv_2510_16237.Zolotarev

/-!
# Errata Disproofs for `arXiv:2510.16237`

Compiling disproofs (under standard Lean axioms) of the five discrepancies in
`p.tex` (documented in `README.md#formalization-notes`):

1. Theorem 21.1, forward Möbius transform (`p.tex:4532`, `σ` vs `√σ` typo).
2. Theorem 21.1, symmetric normalization vs Istace–Thiran formulas (`p.tex:4504–4553`).
3. Theorem 21.1, degree `n = 0` degeneracy (`p.tex:4218, 4535`).
4. Theorem 12.1, missing non-pole guard `z ≠ π_k` (`p.tex:2804–2823`).
5. Theorem 2.1 proof remark (`p.tex:439–440`, `n = ⌊m/2⌋` nonzero weights).

## Main declarations

* `Papers.arxiv_2510_16237.Errata.erratum_zolo2_relation_not_inverse`
* `Papers.arxiv_2510_16237.Errata.erratum_zolo2_twoCircle_deg1_typo`
* `Papers.arxiv_2510_16237.Errata.erratum_zolo2_normalization_mismatch`
* `Papers.arxiv_2510_16237.Errata.erratum_zolo2_deg_zero_degenerate`
* `Papers.arxiv_2510_16237.Errata.erratum_hermite_pole_inside_domain`
* `Papers.arxiv_2510_16237.Errata.erratum_aaa_halfway_unattainable_point`
-/

public section

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2510_16237.Errata

open Papers.arxiv_2510_16237.Zolotarev Complex

private lemma mem_twoCircleE_iff (z : ℂ) : z ∈ twoCircleE ↔ ‖z - (-5 / 4 : ℂ)‖ = 1 :=
  dist_eq_norm z (-5 / 4 : ℂ) ▸ Iff.rfl
private lemma mem_twoCircleF_iff (z : ℂ) : z ∈ twoCircleF ↔ ‖z - (5 / 4 : ℂ)‖ = 1 :=
  dist_eq_norm z (5 / 4 : ℂ) ▸ Iff.rfl
private lemma mem_twoDiskE_iff (z : ℂ) : z ∈ twoDiskE ↔ ‖z - (-5 / 4 : ℂ)‖ ≤ 1 :=
  dist_eq_norm z (-5 / 4 : ℂ) ▸ Iff.rfl
private lemma twoDiskNum_eq (n : ℕ) : twoDiskNum n = (X + C (3 / 4 : ℂ)) ^ n := rfl
private lemma twoDiskDen_eq (n : ℕ) : twoDiskDen n = (X - C (3 / 4 : ℂ)) ^ n := rfl
private lemma zolotarevGamma_eq (σ : ℝ) : zolotarevGamma σ = (1 - σ) / (1 + σ) := rfl
private lemma zolotarevTau_eq (σ : ℝ) : zolotarevTau σ = 2 * Real.sqrt σ / (1 + σ) := rfl
private lemma symRatioToSignNum_eq (σ : ℝ) (p q : ℂ[X]) :
    symRatioToSignNum σ p q = C (zolotarevGamma σ : ℂ) * (p - q) := rfl
private lemma symRatioToSignDen_eq (p q : ℂ[X]) : symRatioToSignDen p q = p + q := rfl
private lemma itSignToRatioNum_eq (σ : ℝ) (p q : ℂ[X]) :
    itSignToRatioNum σ p q = C (Real.sqrt σ : ℂ) * (C (zolotarevGamma σ : ℂ) * q + p) := rfl
private lemma itSignToRatioDen_eq (σ : ℝ) (p q : ℂ[X]) :
    itSignToRatioDen σ p q = C (zolotarevGamma σ : ℂ) * q - p := rfl
private lemma ratNorm_eq (p q : ℂ[X]) (z : ℂ) :
    ratNorm p q z = ENNReal.ofReal ‖p.eval z‖ / ENNReal.ofReal ‖q.eval z‖ := rfl
private lemma supRatNorm_eq (E : Set ℂ) (p q : ℂ[X]) :
    supRatNorm E p q = ⨆ z ∈ E, ratNorm p q z := rfl
private lemma infRatNorm_eq (F : Set ℂ) (p q : ℂ[X]) :
    infRatNorm F p q = ⨅ z ∈ F, ratNorm p q z := rfl
private lemma zolotarevRatio_eq (E F : Set ℂ) (p q : ℂ[X]) :
    zolotarevRatio E F p q = supRatNorm E p q / infRatNorm F p q := rfl
private lemma signError_eq (E F : Set ℂ) (p q : ℂ[X]) :
    signError E F p q = ⨆ z ∈ E ∪ F, ENNReal.ofReal ‖evalRat p q z - signEF E F z‖ := rfl
private lemma isSignAdmissible_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) :
    IsSignAdmissible n E F p q ↔
      p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧ ∀ z ∈ E ∪ F, q.eval z ≠ 0 := Iff.rfl
private lemma isRatioAdmissible_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) :
    IsRatioAdmissible n E F p q ↔
      p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ (∀ z ∈ E ∪ F, p.eval z ≠ 0 ∨ q.eval z ≠ 0) ∧
        supRatNorm E p q < ⊤ ∧ 0 < infRatNorm F p q := Iff.rfl
private lemma isSymmetricNormalized_iff (E F : Set ℂ) (p q : ℂ[X]) :
    IsSymmetricNormalized E F p q ↔ infRatNorm F p q = (supRatNorm E p q)⁻¹ := Iff.rfl
private lemma isIstaceThiranRatioSolution_iff (n : ℕ) (E F : Set ℂ) (p q : ℂ[X]) (σ : ℝ) :
    IsIstaceThiranRatioSolution n E F p q σ ↔
      (IsRatioAdmissible n E F p q ∧ zolotarevRatio E F p q = ENNReal.ofReal σ ∧
        ∀ u v : ℂ[X], IsRatioAdmissible n E F u v →
          ENNReal.ofReal σ ≤ zolotarevRatio E F u v) ∧
      infRatNorm F p q = 1 := Iff.rfl

private lemma twoDisk_deg1_half_admissible (E F : Set ℂ)
    (hE_s : supRatNorm E (twoDiskNum 1) (twoDiskDen 1) = ENNReal.ofReal (1 / 2))
    (hF_i : infRatNorm F (twoDiskNum 1) (twoDiskDen 1) = ENNReal.ofReal 2) :
    IsRatioAdmissible 1 E F (twoDiskNum 1) (C 2 * twoDiskDen 1) ∧
      infRatNorm F (twoDiskNum 1) (C 2 * twoDiskDen 1) = 1 ∧
      zolotarevRatio E F (twoDiskNum 1) (C 2 * twoDiskDen 1) = ENNReal.ofReal (1 / 4) := by
  set pStar : ℂ[X] := twoDiskNum 1
  set qStar : ℂ[X] := C 2 * twoDiskDen 1
  have hdeg : pStar.natDegree ≤ 1 ∧ qStar.natDegree ≤ 1 := by
    dsimp only [pStar, qStar]; rw [twoDiskNum_eq, twoDiskDen_eq, pow_one, pow_one]
    exact ⟨(natDegree_add_le _ _).trans (by simp), natDegree_mul_le.trans (by simp)⟩
  have hcop : ∀ z : ℂ, pStar.eval z ≠ 0 ∨ qStar.eval z ≠ 0 := fun z ↦ by
    by_contra h0; push Not at h0
    dsimp only [pStar, qStar] at h0; rw [twoDiskNum_eq, twoDiskDen_eq, pow_one, pow_one] at h0
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C] at h0
    exact (by norm_num : (3 / 2 : ℂ) ≠ 0) (by linear_combination h0.1 - (1 / 2 : ℂ) * h0.2)
  have hrat_sc : ∀ z : ℂ,
      ratNorm pStar qStar z = ratNorm (twoDiskNum 1) (twoDiskDen 1) z / ENNReal.ofReal 2 :=
    fun z ↦ by
      have hq_eq : qStar.eval z = ((2 : ℝ) : ℂ) * (twoDiskDen 1).eval z := by
        dsimp only [qStar]; rw [eval_mul, eval_C]; norm_num
      rw [ratNorm_eq pStar qStar, ratNorm_eq (twoDiskNum 1) (twoDiskDen 1), hq_eq, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num), ENNReal.ofReal_mul (by norm_num),
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
      dsimp only [pStar]; ring
  have h2_ne0 : ENNReal.ofReal 2 ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hdiv_le : ∀ a b : ℝ≥0∞, a / ENNReal.ofReal 2 ≤ b ↔ a ≤ b * ENNReal.ofReal 2 :=
    fun a b ↦ ENNReal.div_le_iff_le_mul (Or.inl h2_ne0) (Or.inl ENNReal.ofReal_ne_top)
  have hle_div : ∀ a b : ℝ≥0∞, a ≤ b / ENNReal.ofReal 2 ↔ a * ENNReal.ofReal 2 ≤ b :=
    fun a b ↦ ENNReal.le_div_iff_mul_le (Or.inl h2_ne0) (Or.inl ENNReal.ofReal_ne_top)
  have hsup : supRatNorm E pStar qStar = ENNReal.ofReal (1 / 4) := by
    have heq : supRatNorm E pStar qStar =
        supRatNorm E (twoDiskNum 1) (twoDiskDen 1) / ENNReal.ofReal 2 :=
      le_antisymm (supRatNorm_eq _ _ _ ▸ iSup₂_le fun z hz ↦
          (hrat_sc z) ▸ ENNReal.div_le_div_right (supRatNorm_eq _ _ _ ▸ le_biSup _ hz) _)
        ((hdiv_le _ _).mpr (supRatNorm_eq _ _ _ ▸ iSup₂_le fun z hz ↦
          (hdiv_le _ _).mp ((hrat_sc z) ▸ supRatNorm_eq _ _ _ ▸ le_biSup _ hz)))
    rw [heq, hE_s, ← ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hinf : infRatNorm F pStar qStar = 1 := by
    have heq : infRatNorm F pStar qStar =
        infRatNorm F (twoDiskNum 1) (twoDiskDen 1) / ENNReal.ofReal 2 :=
      le_antisymm
        ((hle_div _ _).mpr (infRatNorm_eq _ _ _ ▸ le_iInf₂ fun z hz ↦
          (hle_div _ _).mp ((hrat_sc z) ▸ infRatNorm_eq _ _ _ ▸ biInf_le _ hz)))
        (infRatNorm_eq _ _ _ ▸ le_iInf₂ fun z hz ↦
          (hrat_sc z) ▸ ENNReal.div_le_div_right (infRatNorm_eq _ _ _ ▸ biInf_le _ hz) _)
    rw [heq, hF_i, ENNReal.div_self h2_ne0 ENNReal.ofReal_ne_top]
  rw [isRatioAdmissible_iff, zolotarevRatio_eq, hsup, hinf, div_one]
  exact ⟨⟨hdeg.1, hdeg.2, fun z _ ↦ hcop z, ENNReal.ofReal_lt_top, zero_lt_one⟩, rfl, rfl⟩

/-! ### Erratum 1: Theorem `\label{zolo2-thm}` Algebraic Typo (`σ_n` vs `√σ_n`) -/

/-- **Erratum 1 (`\label{zolo2-thm}`, eq. `\label{zolo2-relation}`, `p.tex:4532`)**:
For `σ ∈ Set.Ioo (0 : ℝ) 1` with `γ = (1 - σ) / (1 + σ)`, `g w = γ * (w - σ) / (w + σ)` fails
to invert `h u = √σ * (γ + u) / (γ - u)` (`h 0 = √σ` and `g (h 0) ≠ 0`). -/
theorem erratum_zolo2_relation_not_inverse {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    let γ : ℝ := zolotarevGamma σ
    let g : ℝ → ℝ := fun w ↦ γ * (w - σ) / (w + σ)
    let h : ℝ → ℝ := fun u ↦ Real.sqrt σ * (γ + u) / (γ - u)
    γ = (1 - σ) / (1 + σ) ∧ h 0 = Real.sqrt σ ∧
      g (h 0) = γ * (Real.sqrt σ - σ) / (Real.sqrt σ + σ) ∧
      g (h 0) ≠ 0 ∧ ¬ Function.LeftInverse g h := by
  intro γ g h
  have hγ_pos : 0 < γ := zolotarevGamma_pos hσ
  have hh0 : h 0 = Real.sqrt σ := by
    simp only [h, add_zero, sub_zero, mul_div_cancel_right₀ _ hγ_pos.ne']
  have hsub_ne : Real.sqrt σ - σ ≠ 0 := fun heq ↦ by
    have hsq : Real.sqrt σ ^ 2 = σ ^ 2 := congrArg (· ^ 2) (sub_eq_zero.mp heq)
    rw [Real.sq_sqrt hσ.1.le] at hsq; nlinarith [hσ.1, hσ.2]
  have hgh0_ne : g (h 0) ≠ 0 :=
    hh0 ▸ div_ne_zero (mul_ne_zero hγ_pos.ne' hsub_ne) (add_pos (Real.sqrt_pos.mpr hσ.1) hσ.1).ne'
  exact ⟨zolotarevGamma_eq σ, hh0, by simp only [g, hh0], hgh0_ne, fun hinv ↦ hgh0_ne (hinv 0)⟩

/-- **Erratum 1 concrete degree-1 witness (`\label{zolo2-thm}`, `p.tex:4532`)**:
At `n = 1` on `twoCircleE`, `twoCircleF` (and `twoDiskE`, `twoDiskF`), applying `g` to the
Istace–Thiran ratio solution produces a pole on `twoCircleE` at `-1/4` and sign error `1 > 4/5`. -/
theorem erratum_zolo2_twoCircle_deg1_typo :
    let γ₁ : ℝ := zolotarevGamma (1 / 4)
    let τ₁ : ℝ := zolotarevTau (1 / 4)
    let g : ℝ → ℝ := fun w ↦ γ₁ * (w - 1 / 4) / (w + 1 / 4)
    let h : ℝ → ℝ := fun u ↦ Real.sqrt (1 / 4) * (γ₁ + u) / (γ₁ - u)
    let pStar : ℂ[X] := twoDiskNum 1
    let qStar : ℂ[X] := C 2 * twoDiskDen 1
    let pBad : ℂ[X] := C (γ₁ : ℂ) * (pStar - C (1 / 4 : ℂ) * qStar)
    let qBad : ℂ[X] := pStar + C (1 / 4 : ℂ) * qStar
    γ₁ = 3 / 5 ∧ τ₁ = 4 / 5 ∧ g (h 0) = 1 / 5 ∧ (1 / 5 : ℝ) ≠ 0 ∧
      IsIstaceThiranRatioSolution 1 twoCircleE twoCircleF pStar qStar (1 / 4) ∧
      IsIstaceThiranRatioSolution 1 twoDiskE twoDiskF pStar qStar (1 / 4) ∧
      (-1 / 4 : ℂ) ∈ twoCircleE ∧ evalRat pStar qStar (-1 / 4) + 1 / 4 = 0 ∧
      (qBad.eval (-1 / 4) = 0 ∧ pBad.eval (-1 / 4) ≠ 0) ∧
      ¬ IsSignAdmissible 1 twoCircleE twoCircleF pBad qBad ∧
      (-9 / 4 : ℂ) ∈ twoCircleE ∧ evalRat pStar qStar (-9 / 4) + 1 / 4 ≠ 0 ∧
      ‖(γ₁ : ℂ) * (evalRat pStar qStar (-9 / 4) - 1 / 4) /
          (evalRat pStar qStar (-9 / 4) + 1 / 4) -
        signEF twoCircleE twoCircleF (-9 / 4)‖ = 1 ∧
      τ₁ < 1 ∧ ENNReal.ofReal τ₁ < signError twoCircleE twoCircleF pBad qBad ∧
      ENNReal.ofReal τ₁ < signError twoDiskE twoDiskF pBad qBad := by
  intro γ₁ τ₁ g h pStar qStar pBad qBad
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ₁ : γ₁ = 3 / 5 := by dsimp only [γ₁]; rw [zolotarevGamma_eq]; norm_num
  have hτ₁ : τ₁ = 4 / 5 := by dsimp only [τ₁]; rw [zolotarevTau_eq, hsqrt]; norm_num
  obtain ⟨hCE, hDE, hCF, hDF⟩ := sup_inf_twoDisk 1
  obtain ⟨hadmC, hinfC, hratC⟩ :=
    twoDisk_deg1_half_admissible twoCircleE twoCircleF (by simpa using hCE) (by simpa using hCF)
  obtain ⟨hadmD, hinfD, hratD⟩ :=
    twoDisk_deg1_half_admissible twoDiskE twoDiskF (by simpa using hDE) (by simpa using hDF)
  have hitC : IsIstaceThiranRatioSolution 1 twoCircleE twoCircleF pStar qStar (1 / 4) :=
    (isIstaceThiranRatioSolution_iff 1 twoCircleE twoCircleF pStar qStar (1 / 4)).mpr
      ⟨⟨hadmC, hratC, fun u v hadm ↦ by
        have hlb := twoCircle_ratio_lower_bound 1 hadm; norm_num at hlb; exact hlb⟩, hinfC⟩
  have hitD : IsIstaceThiranRatioSolution 1 twoDiskE twoDiskF pStar qStar (1 / 4) :=
    (isIstaceThiranRatioSolution_iff 1 twoDiskE twoDiskF pStar qStar (1 / 4)).mpr
      ⟨⟨hadmD, hratD, fun u v hadm ↦ by
        have hopt := (twoDisk_isSymmetricRatioSolution 1).1.2.2 u v hadm
        norm_num at hopt; exact hopt⟩, hinfD⟩
  have hev_star : ∀ z : ℂ, evalRat pStar qStar z = (2 : ℂ)⁻¹ * (z + 3 / 4) / (z - 3 / 4) :=
    fun z ↦ by
      simp only [evalRat_apply, pStar, qStar, twoDiskNum_eq, twoDiskDen_eq, pow_one,
        eval_add, eval_sub, eval_mul, eval_X, eval_C, div_eq_mul_inv, mul_inv]; ring
  have hm1 : (-1 / 4 : ℂ) ∈ twoCircleE := (mem_twoCircleE_iff _).mpr (by norm_num)
  have hm9 : (-9 / 4 : ℂ) ∈ twoCircleE := (mem_twoCircleE_iff _).mpr (by norm_num)
  have hbad0 : qBad.eval (-1 / 4) = 0 ∧ pBad.eval (-1 / 4) ≠ 0 := by
    simp only [pBad, qBad, pStar, qStar, twoDiskNum_eq, twoDiskDen_eq, pow_one, hγ₁,
      eval_mul, eval_add, eval_sub, eval_X, eval_C]; norm_num
  have hbad_pt : ‖evalRat pBad qBad (-9 / 4) - (-1 : ℂ)‖ = 1 := by
    rw [evalRat_apply]
    simp only [pBad, qBad, pStar, qStar, twoDiskNum_eq, twoDiskDen_eq, pow_one, hγ₁,
      eval_mul, eval_add, eval_sub, eval_X, eval_C]; norm_num
  have hsign_gt : ∀ E F : Set ℂ, (-9 / 4 : ℂ) ∈ E → ENNReal.ofReal τ₁ < signError E F pBad qBad :=
    fun E F hzE ↦ ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)).trans_le <| by
      rw [signError_eq, ← hbad_pt, ← signEF_of_mem_left (F := F) hzE]
      exact le_biSup (fun z ↦ ENNReal.ofReal ‖evalRat pBad qBad z - signEF E F z‖) (Or.inl hzE)
  exact ⟨hγ₁, hτ₁, by simp only [g, h, hγ₁, hsqrt]; norm_num, by norm_num, hitC, hitD, hm1,
    by rw [hev_star]; norm_num, hbad0,
    fun h ↦ ((isSignAdmissible_iff 1 twoCircleE twoCircleF pBad qBad).mp h).2.2.2
      (-1 / 4) (Or.inl hm1) hbad0.1,
    hm9, by rw [hev_star]; norm_num,
    by rw [signEF_of_mem_left hm9, hev_star, hγ₁]; norm_num, by linarith,
    hsign_gt twoCircleE twoCircleF hm9,
    hsign_gt twoDiskE twoDiskF ((mem_twoDiskE_iff _).mpr (by norm_num))⟩

/-! ### Erratum 2: Theorem `\label{zolo2-thm}` Normalization Mismatch -/

/-- **Erratum 2 (`\label{zolo2-thm}`, eqs. `\label{zolo2-norm2}` & `\label{zolo2-sets}`,
`p.tex:4504–4553`)**:
On `twoCircleE`, `twoCircleF` at `n = 1` (`σ₁ = 1/4`, `τ₁ = 4/5`, `γ₁ = 3/5`), `r₁*` has
`max_E |r₁*| = 1/2` and `min_F |r₁*| = 2` (so both stated extremal sets are empty), while
`√σ₁ * (γ₁ + r̂₁(z)) / (γ₁ - r̂₁(z))` has `max_E = 1/4` and `min_F = 1`, violating symmetric
normalization. -/
theorem erratum_zolo2_normalization_mismatch :
    let E : Set ℂ := twoCircleE
    let F : Set ℂ := twoCircleF
    let pSym : ℂ[X] := twoDiskNum 1
    let qSym : ℂ[X] := twoDiskDen 1
    let pHat : ℂ[X] := symRatioToSignNum (1 / 4) pSym qSym
    let qHat : ℂ[X] := symRatioToSignDen pSym qSym
    let pFormula : ℂ[X] := itSignToRatioNum (1 / 4) pHat qHat
    let qFormula : ℂ[X] := itSignToRatioDen (1 / 4) pHat qHat
    IsSymmetricRatioSolution 1 E F pSym qSym (1 / 4) ∧
      sSup ((fun z ↦ ‖evalRat pSym qSym z‖) '' E) = 1 / 2 ∧
      sInf ((fun z ↦ ‖evalRat pSym qSym z‖) '' F) = 2 ∧
      {z ∈ E | ‖evalRat pSym qSym z‖ = 1 / 4} = ∅ ∧
      {z ∈ F | ‖evalRat pSym qSym z‖ = 1} = ∅ ∧
      IsZolotarevSignSolution 1 E F pHat qHat (4 / 5) ∧
      {z ∈ E ∪ F | ‖evalRat pHat qHat z - signEF E F z‖ = 4 / 5} = E ∪ F ∧
      (E ∪ F).Nonempty ∧
      supRatNorm E pFormula qFormula = ENNReal.ofReal (1 / 4) ∧
      infRatNorm F pFormula qFormula = 1 ∧
      sSup ((fun z ↦ ‖evalRat pFormula qFormula z‖) '' E) = 1 / 4 ∧
      sInf ((fun z ↦ ‖evalRat pFormula qFormula z‖) '' F) = 1 ∧
      ¬ IsSymmetricNormalized E F pFormula qFormula := by
  intro E F pSym qSym pHat qHat pFormula qFormula
  have hsym := twoCircle_isSymmetricRatioSolution 1; norm_num at hsym
  obtain ⟨hsSup, hsInf⟩ := twoCircle_real_sSup_sInf 1; norm_num at hsSup hsInf
  have hmob := norm_twoDisk_mobius_bounds
  have hev_sym : ∀ z : ℂ, evalRat pSym qSym z = (z + 3 / 4) / (z - 3 / 4) := fun z ↦ by
    simp [evalRat_apply, pSym, qSym, twoDiskNum_eq, twoDiskDen_eq]
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hτ_val : zolotarevTau (1 / 4) = 4 / 5 := by rw [zolotarevTau_eq, hsqrt]; norm_num
  obtain ⟨hsign_sol, hsets⟩ := symRatioToSign_isZolotarevSignSolution
    twoCircleE_nonempty twoCircle_disjoint ⟨by norm_num, by norm_num⟩ hsym
  rw [hτ_val] at hsign_sol hsets
  have hM_eq : {z ∈ E ∪ F | ‖evalRat pHat qHat z - signEF E F z‖ = 4 / 5} = E ∪ F := by
    rw [hsets]; ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨by rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> [exact Or.inl hz; exact Or.inr hz], ?_⟩
    rintro (hzE | hzF)
    · exact Or.inl ⟨hzE,
        by simpa [qSym, twoDiskDen_eq] using (hmob.2.2.1 z (Metric.sphere_subset_closedBall hzE)).1,
        by rw [hev_sym, hmob.1 z hzE, hsqrt]⟩
    · refine Or.inr ⟨hzF, fun h0 ↦ ?_, by rw [hev_sym, hmob.2.1 z hzF, hsqrt]; norm_num⟩
      have hz_eq : z = 3 / 4 :=
        sub_eq_zero.mp (by simpa [qSym, twoDiskDen_eq] using h0 : z - 3 / 4 = 0)
      have hzF' := (mem_twoCircleF_iff z).mp hzF; rw [hz_eq] at hzF'; norm_num at hzF'
  obtain ⟨_, hsup_f, hinf_f, _⟩ := itSignToRatio_isIstaceThiranRatioSolution
    twoCircleE_nonempty twoCircle_disjoint ⟨by norm_num, by norm_num⟩ hsign_sol
  have hσ_eq : zolotarevSigma (4 / 5) = 1 / 4 :=
    hτ_val ▸ zolotarevSigma_zolotarevTau ⟨by norm_num, by norm_num⟩
  rw [hσ_eq] at hsup_f hinf_f
  have hq_nz : ∀ z : ℂ, ‖z - (-5 / 4 : ℂ)‖ = 1 ∨ ‖z - (5 / 4 : ℂ)‖ = 1 →
      qFormula.eval z ≠ 0 := fun z hz h0 ↦ by
    have hev : qFormula.eval z = (6 / 5 : ℂ) * (z - 3 / 4) := by
      dsimp only [qFormula, pHat, qHat, pSym, qSym]
      rw [itSignToRatioDen_eq, symRatioToSignNum_eq, symRatioToSignDen_eq,
        twoDiskNum_eq, twoDiskDen_eq, zolotarevGamma_eq]
      simp only [pow_one, eval_sub, eval_add, eval_mul, eval_X, eval_C]; push_cast; ring
    have hz_eq : z = 3 / 4 :=
      sub_eq_zero.mp (by rw [hev] at h0; linear_combination (5 / 6 : ℂ) * h0)
    rw [hz_eq] at hz; rcases hz with h | h <;> norm_num at h
  have hnot_sym : ¬ IsSymmetricNormalized E F pFormula qFormula := by
    rw [isSymmetricNormalized_iff, hinf_f, hsup_f,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← ENNReal.ofReal_one]
    intro h_eq
    rw [ENNReal.ofReal_eq_ofReal_iff zero_le_one (by norm_num)] at h_eq; norm_num at h_eq
  exact ⟨hsym, by simpa [E, pSym, qSym] using hsSup, by simpa [F, pSym, qSym] using hsInf,
    by ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
       exact fun hz ↦ by rw [hev_sym, hmob.1 z hz]; norm_num,
    by ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
       exact fun hz ↦ by rw [hev_sym, hmob.2.1 z hz]; norm_num,
    hsign_sol, hM_eq, ⟨-1 / 4, Or.inl ((mem_twoCircleE_iff _).mpr (by norm_num))⟩,
    hsup_f, hinf_f,
    by rw [← supRatNorm_toReal_eq_sSup twoCircleE_nonempty (hsup_f ▸ ENNReal.ofReal_lt_top)
        (fun z hz ↦ hq_nz z (Or.inl ((mem_twoCircleE_iff z).mp hz))),
      hsup_f, ENNReal.toReal_ofReal (by norm_num)],
    by rw [← infRatNorm_toReal_eq_sInf twoCircleF_nonempty
        (fun z hz ↦ hq_nz z (Or.inr ((mem_twoCircleF_iff z).mp hz))),
      hinf_f, ENNReal.toReal_one],
    hnot_sym⟩

/-! ### Erratum 3: Theorem `\label{zolo2-thm}` Degree `n = 0` Degeneracy -/

/-- **Erratum 3 (`\label{zolo2-thm}`, eq. `\label{zolo2-relation}`, `p.tex:4218, 4535`)**:
At degree `n = 0` on `twoCircleE`, `twoCircleF`, `σ₀ = 1`, `τ₀ = 1`, `γ₀ = 0`, `r̂₀ ≡ 0`, and
`r₀* ≡ 1`, yet `√σ₀ * (γ₀ + r̂₀(z)) / (γ₀ - r̂₀(z))` collapses identically to `0 / 0 = 0 ≠ 1`. -/
theorem erratum_zolo2_deg_zero_degenerate :
    let E : Set ℂ := twoCircleE
    let F : Set ℂ := twoCircleF
    let γ₀ : ℝ := zolotarevGamma 1
    let τ₀ : ℝ := zolotarevTau 1
    let pHat : ℂ[X] := 0
    let qHat : ℂ[X] := 1
    let pStar : ℂ[X] := twoDiskNum 0
    let qStar : ℂ[X] := twoDiskDen 0
    let pFormula : ℂ[X] := itSignToRatioNum 1 pHat qHat
    let qFormula : ℂ[X] := itSignToRatioDen 1 pHat qHat
    γ₀ = 0 ∧ τ₀ = 1 ∧
      IsZolotarevSignSolution 0 E F pHat qHat 1 ∧
      IsSymmetricRatioSolution 0 E F pStar qStar 1 ∧
      (∀ z : ℂ, evalRat pStar qStar z = 1) ∧
      pFormula = 0 ∧ qFormula = 0 ∧
      ¬ IsRatioAdmissible 0 E F pFormula qFormula ∧
      (∀ z : ℂ, (Real.sqrt 1 : ℂ) * ((γ₀ : ℂ) + evalRat pHat qHat z) /
        ((γ₀ : ℂ) - evalRat pHat qHat z) = 0) ∧
      (∀ z : ℂ, evalRat pFormula qFormula z = 0 ∧
        evalRat pFormula qFormula z ≠ evalRat pStar qStar z) ∧
      (Real.sqrt 1 * (γ₀ + 0) / (γ₀ - 0) = 0 ∧ (0 : ℝ) ≠ 1) := by
  intro E F γ₀ τ₀ pHat qHat pStar qStar pFormula qFormula
  have hγ_val : zolotarevGamma 1 = 0 := by rw [zolotarevGamma_eq]; norm_num
  have hτ_val : zolotarevTau 1 = 1 := by rw [zolotarevTau_eq, Real.sqrt_one]; norm_num
  have hm1 : (-1 / 4 : ℂ) ∈ twoCircleE := (mem_twoCircleE_iff _).mpr (by norm_num)
  have hp1 : (1 / 4 : ℂ) ∈ twoCircleF := (mem_twoCircleF_iff _).mpr (by norm_num)
  have hsign0 : IsZolotarevSignSolution 0 E F pHat qHat 1 := by
    refine ⟨⟨by simp [pHat], by simp [qHat], one_ne_zero, fun z _ ↦ by simp [qHat]⟩, ?_, ?_⟩
    · have hpt : ∀ z ∈ E ∪ F, ‖evalRat pHat qHat z - signEF E F z‖ = 1 := by
        dsimp only [E, F]; rintro z (hzE | hzF)
        · simp [pHat, qHat, evalRat_apply, signEF_of_mem_left hzE]
        · simp [pHat, qHat, evalRat_apply, signEF_of_mem_right twoCircle_disjoint hzF]
      rw [signError_eq]; refine le_antisymm (iSup₂_le fun z hz ↦ by rw [hpt z hz]) ?_
      exact (hpt (-1 / 4) (Or.inl hm1)) ▸
        le_biSup (fun z ↦ ENNReal.ofReal ‖evalRat pHat qHat z - signEF E F z‖) (Or.inl hm1)
    · intro u v hadm
      rw [isSignAdmissible_iff] at hadm; obtain ⟨hu_deg, hv_deg, _, _⟩ := hadm
      set c : ℂ := u.coeff 0 / v.coeff 0
      have hev_c : ∀ z : ℂ, evalRat u v z = c := fun z ↦ by
        rw [evalRat_apply, Polynomial.eq_C_of_natDegree_le_zero hu_deg,
          Polynomial.eq_C_of_natDegree_le_zero hv_deg, eval_C, eval_C]
      have htri : (2 : ℝ) ≤ ‖evalRat u v (-1 / 4) - signEF E F (-1 / 4)‖ +
          ‖evalRat u v (1 / 4) - signEF E F (1 / 4)‖ := by
        rw [hev_c (-1 / 4), hev_c (1 / 4),
          signEF_of_mem_left hm1, signEF_of_mem_right twoCircle_disjoint hp1]
        have h2 : ‖(c - (-1 : ℂ)) - (c - (1 : ℂ))‖ = 2 := by
          rw [show (c - (-1 : ℂ)) - (c - (1 : ℂ)) = 2 by ring, Complex.norm_ofNat]
        exact h2 ▸ norm_sub_le (c - (-1 : ℂ)) (c - (1 : ℂ))
      rw [signError_eq]
      rcases le_or_gt (1 : ℝ) ‖evalRat u v (-1 / 4) - signEF E F (-1 / 4)‖ with hL | hL
      · exact (ENNReal.ofReal_le_ofReal hL).trans
          (le_biSup (fun z ↦ ENNReal.ofReal ‖evalRat u v z - signEF E F z‖) (Or.inl hm1))
      · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
          (le_biSup (fun z ↦ ENNReal.ofReal ‖evalRat u v z - signEF E F z‖) (Or.inr hp1))
  have hpF : pFormula = 0 := by
    dsimp only [pFormula]; rw [itSignToRatioNum_eq, hγ_val]; simp [pHat]
  have hqF : qFormula = 0 := by
    dsimp only [qFormula]; rw [itSignToRatioDen_eq, hγ_val]; simp [pHat]
  have hev_star : ∀ z : ℂ, evalRat pStar qStar z = 1 := fun z ↦ by
    simp [pStar, qStar, twoDiskNum_eq, twoDiskDen_eq, evalRat_apply]
  have hnot_adm : ¬ IsRatioAdmissible 0 E F pFormula qFormula := by
    rw [isRatioAdmissible_iff, hpF, hqF]; rintro ⟨_, _, hcop, _⟩
    rcases hcop (-1 / 4) (Or.inl hm1) with h | h <;> exact h eval_zero
  exact ⟨hγ_val, hτ_val, hsign0, by simpa using twoCircle_isSymmetricRatioSolution 0,
    hev_star, hpF, hqF, hnot_adm, fun z ↦ by simp [γ₀, hγ_val, pHat, evalRat_apply],
    fun z ↦ ⟨by simp [evalRat_apply, hpF, hqF],
      by rw [evalRat_apply, hpF, hqF, eval_zero, zero_div]; exact (hev_star z).symm ▸ zero_ne_one⟩,
    by simp [γ₀, hγ_val]⟩

/-! ### Erratum 4: Theorem `\label{potential-hermite2}` Missing Non-Pole Guard `z ≠ π_k` -/

/-- **Erratum 4 (`\label{potential-hermite2}`, eq. `\label{potential-potential3}`,
`p.tex:2804–2823`)**:
For `n = 1` on `Ω = Metric.ball 0 2`, `f z = (8/3)*z^2 + (4/3)*z - 2` is interpolated at
`ζ = ![0, 1, -1] ⊆ Ω` by `r(z) = 1 / (z - 1/2)` with finite pole `π₁ = 1/2 ∈ Ω`, where the
Hermite integral formula fails (`-2/3 ≠ 0`, and `‖f z - r z‖ → ∞` as `z → 1/2`). -/
theorem erratum_hermite_pole_inside_domain :
    let Ω : Set ℂ := Metric.ball (0 : ℂ) 2
    let f : ℂ → ℂ := fun z ↦ (8 / 3 : ℂ) * z ^ 2 + (4 / 3 : ℂ) * z - 2
    let p : ℂ[X] := 1
    let q : ℂ[X] := X - C (1 / 2 : ℂ)
    let ζ : Fin 3 → ℂ := ![0, 1, -1]
    let π₁ : ℂ := 1 / 2
    Differentiable ℂ f ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p.degree ≤ 1 ∧ q.degree ≤ 1 ∧
      Function.Injective ζ ∧ (∀ k : Fin 3, ζ k ∈ Ω) ∧
      (∀ k : Fin 3, q.eval (ζ k) ≠ 0 ∧ evalRat p q (ζ k) = f (ζ k)) ∧
      π₁ ∈ Ω ∧ q.eval π₁ = 0 ∧ p.eval π₁ ≠ 0 ∧
      f π₁ - evalRat p q π₁ = -2 / 3 ∧
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(0, (2 : ℝ)),
          (hermiteWeight ζ q q π₁ / hermiteWeight ζ q q w) * (f w / (w - π₁)) = 0 ∧
      f π₁ - evalRat p q π₁ ≠
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ w in C(0, (2 : ℝ)),
            (hermiteWeight ζ q q π₁ / hermiteWeight ζ q q w) * (f w / (w - π₁)) ∧
      Tendsto (fun z ↦ ‖f z - evalRat p q z‖) (𝓝[≠] π₁) atTop := by
  intro Ω f p q ζ π₁
  have hζ_inj : Function.Injective ζ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [ζ] at hij ⊢ <;> norm_num at hij
  have hπ_pole : q.eval π₁ = 0 ∧ p.eval π₁ ≠ 0 := by simp [p, q, π₁]
  have hLHS : f π₁ - evalRat p q π₁ = -2 / 3 := by
    simp only [f, evalRat_apply, p, q, π₁, eval_one, eval_sub, eval_X, eval_C, sub_self,
      div_zero, sub_zero]; norm_num
  have hRHS : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ w in C(0, (2 : ℝ)),
        (hermiteWeight ζ q q π₁ / hermiteWeight ζ q q w) * (f w / (w - π₁)) = 0 := by
    rw [hermiteWeight_eq_div_sq, hπ_pole.1, sq, mul_zero, div_zero]; simp [circleIntegral]
  have hblow : Tendsto (fun z ↦ ‖f z - evalRat p q z‖) (𝓝[≠] π₁) atTop := by
    have hev_eq : ∀ᶠ z in 𝓝[≠] π₁,
        ‖f z - evalRat p q z‖ = ‖(8 / 3 : ℂ) * z * (z - 1) * (z + 1)‖ / ‖z - π₁‖ := by
      filter_upwards [eventually_mem_nhdsWithin] with z (hz : z ≠ π₁)
      have hdiv : (8 / 3 : ℂ) * z ^ 2 + (4 / 3 : ℂ) * z - 2 =
          ((8 / 3 : ℂ) * z * (z - 1) * (z + 1) + 1) / (z - 1 / 2) :=
        (eq_div_iff (sub_ne_zero.mpr hz)).mpr (by ring)
      dsimp only [f, p, q, π₁]
      rw [evalRat_apply, eval_one, eval_sub, eval_X, eval_C, hdiv, ← sub_div,
        add_sub_cancel_right, norm_div]
    rw [tendsto_congr' hev_eq]
    have hnum_tend : Tendsto (fun z : ℂ ↦ ‖(8 / 3 : ℂ) * z * (z - 1) * (z + 1)‖)
        (𝓝[≠] π₁) (𝓝 1) :=
      (by rw [show (8 / 3 : ℂ) * π₁ * (π₁ - 1) * (π₁ + 1) = -1 by dsimp [π₁]; ring,
          norm_neg, norm_one] : ‖(8 / 3 : ℂ) * π₁ * (π₁ - 1) * (π₁ + 1)‖ = 1) ▸
        (by fun_prop : Continuous fun z : ℂ ↦
          ‖(8 / 3 : ℂ) * z * (z - 1) * (z + 1)‖).continuousWithinAt.tendsto
    have hden_tend : Tendsto (fun z : ℂ ↦ ‖z - π₁‖) (𝓝[≠] π₁) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(show ‖π₁ - π₁‖ = 0 by simp) ▸
          (by fun_prop : Continuous fun z : ℂ ↦ ‖z - π₁‖).continuousWithinAt.tendsto,
        eventually_nhdsWithin_of_forall fun z hz ↦ norm_pos_iff.mpr (sub_ne_zero.mpr hz)⟩
    exact Tendsto.pos_mul_atTop zero_lt_one hnum_tend (tendsto_inv_nhdsGT_zero.comp hden_tend)
  exact ⟨by fun_prop, one_ne_zero, X_sub_C_ne_zero _, by simp [p], degree_X_sub_C_le _,
    hζ_inj, fun k ↦ by fin_cases k <;> simp [Ω, ζ],
    fun k ↦ by fin_cases k <;> simp [p, q, ζ, f, evalRat_apply] <;> norm_num,
    by simp [Ω, π₁]; norm_num, hπ_pole.1, hπ_pole.2, hLHS, hRHS,
    by rw [hLHS, hRHS]; norm_num, hblow⟩

/-! ### Erratum 5: Theorem 2.1 Proof Remark Half-Way `n = ⌊m/2⌋` Nonzero-Weight Claim -/

/-- **Erratum 5 (Theorem 2.1 proof remark, `p.tex:439–440`)**:
For `m = 3`, `n = ⌊m / 2⌋ = 1`, `t = ![-1, 1]`, `ft = ![1, 1]`, `z = ![0]`, `F = ![0]`,
`β = ![1 / √2, 1 / √2]` has all weights nonzero (`∀ k, β k ≠ 0`) and
`(loewnerMatrix z F t ft).mulVec β = 0`, yet `barycentricDen t β 0 = 0`,
`barycentricNum t ft β 0 = 0`, and `barycentricEval t ft β w = 1` for `w ∉ {-1, 1, 0}`. -/
theorem erratum_aaa_halfway_unattainable_point :
    let m : ℕ := 3
    let t : Fin 2 → ℂ := ![-1, 1]
    let ft : Fin 2 → ℂ := ![1, 1]
    let z : Fin 1 → ℂ := ![0]
    let F : Fin 1 → ℂ := ![0]
    let β : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
    m / 2 = 1 ∧
      (loewnerMatrix z F t ft).mulVec β = 0 ∧
      (∀ k, β k ≠ 0) ∧
      (∑ k, ‖β k‖ ^ 2 = 1) ∧
      barycentricDen t β (z 0) = 0 ∧
      barycentricNum t ft β (z 0) = 0 ∧
      (barycentricDenPoly t β).eval (z 0) = 0 ∧
      (barycentricNumPoly t ft β).eval (z 0) = 0 ∧
      (∀ w : ℂ, w ≠ -1 → w ≠ 1 → w ≠ 0 → barycentricEval t ft β w = 1) ∧
      Tendsto (barycentricEval t ft β) (𝓝[≠] (z 0)) (𝓝 1) ∧
      (1 : ℂ) ≠ F 0 := by
  intro m t ft z F β
  obtain ⟨hker, hnz, hunit, hden, hnum, hev⟩ := unattainable_loewner_nullvector_witness
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  have htend : Tendsto (barycentricEval t ft β) (𝓝[≠] (z 0)) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ -1)),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)),
        eventually_mem_nhdsWithin] with w hw1 hw2 hw0
      exact (hev w hw1 hw2 hw0).symm
  exact ⟨by decide, hker, hnz, hunit, hden, hnum,
    by rw [barycentricDenPoly_def, Fin.sum_univ_two, he0, he1]; simp [t, β, z],
    by rw [barycentricNumPoly_def, Fin.sum_univ_two, he0, he1]; simp [t, ft, β, z],
    hev, htend, by simp [F]⟩

end Papers.arxiv_2510_16237.Errata

end
