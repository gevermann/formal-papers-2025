module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.FloquetBloch
public import Papers.arxiv_2504_09565.BulkGap

import Mathlib.Analysis.Complex.Norm

/-!
# Type-II Interface Symmetries

Intrinsic conjugate-linear symmetry $\widehat{R}(k)$, chiral symmetry $\widehat{V}$, and spatial
reflection $U$ for the Type-II interface Hamiltonian $\widehat{H}_{\mathrm{II}}(k)$ in Borui Miao
and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured
Materials* (`arXiv:2504.09565v2`, `Manuscript_rev2.tex`,
Section 4, `L953–996`).

## Main declarations

* `Papers.«arxiv-2504.09565».swapTypeII`, `Papers.«arxiv-2504.09565».typeIITimeRev`,
  `Papers.«arxiv-2504.09565».edgeSiteChiralV`, `Papers.«arxiv-2504.09565».unitaryFlipII`:
  intrinsic symmetry $\widehat{R}(k)$, chiral symmetry $\widehat{V}$ on `EdgeState`, and
  spatial reflection $U$ linking $(\delta_+, \delta_-)$ to $(\delta_-, \delta_+)$.
* `Papers.«arxiv-2504.09565».hamII_comm_typeIITimeRev`,
  `Papers.«arxiv-2504.09565».hamII_anticomm_siteChiralV`,
  `Papers.«arxiv-2504.09565».hamII_eigen_typeIITimeRev`,
  `Papers.«arxiv-2504.09565».hamII_eigen_siteChiralV`,
  `Papers.«arxiv-2504.09565».prop_typeIISymmetry`,
  `Papers.«arxiv-2504.09565».unitaryFlipII_conj_hamII`,
  `Papers.«arxiv-2504.09565».unitaryFlipII_conj_hamIIDeriv0`: commutation, chiral
  anticommutation, bundled symmetry proposition, and reflection identities (`L972–996`).

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Section 4
(`\label{sec:TypeII}`):
- `L972–996`: `swapTypeII`, `typeIITimeRev`, `edgeSiteChiralV`, `hamII_comm_typeIITimeRev`,
  `hamII_anticomm_siteChiralV`, `hamII_eigen_typeIITimeRev`, `hamII_eigen_siteChiralV`,
  `typeIITimeRev_involutive`, `prop_typeIISymmetry`; plus spatial reflection `unitaryFlipII`,
  `unitaryFlipII_conj_hamII`, `unitaryFlipII_conj_hamIIDeriv0`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Shared $\ell^2$ and phase-exponential helpers -/

private lemma lp_summable_norm_sq (w : EdgeState) : Summable (fun n ↦ ‖w n‖ ^ 2) := by
  simpa using (lp.memℓp w).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private lemma lp_norm_sq_eq_tsum (w : EdgeState) : ‖w‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w

private lemma memℓp_edge_of_norm_sq_summable {f : ℤ → SiteVec}
    (hf : Summable (fun n ↦ ‖f n‖ ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

private lemma star_cexp_I_mul_real (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma norm_cexp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  simp

private lemma norm_cexp_I_mul_int_real (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have h : Complex.I * (n : ℂ) * (x : ℂ) = Complex.I * (((n : ℝ) * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [h]
  exact norm_cexp_I_mul_real ((n : ℝ) * x)

/-! ### 2. Symmetries $\widehat{R}(k)$, $\widehat{V}$, and spatial reflection $U$ -/

private def swapTypeIIFun : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 5
  | 4 => 4
  | 5 => 3

/-- Block-reversal permutation $P_{3 \times 3} \oplus P_{3 \times 3}$ on `Fin 6`
($0 \leftrightarrow 2$, $1 \leftrightarrow 1$, $3 \leftrightarrow 5$, $4 \leftrightarrow 4$). -/
def swapTypeII : Fin 6 ≃ Fin 6 where
  toFun := swapTypeIIFun
  invFun := swapTypeIIFun
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- `swapTypeII` maps sublattice `0` to `2`. -/
@[simp] theorem swapTypeII_zero : swapTypeII 0 = 2 := by unfold swapTypeII; rfl
/-- `swapTypeII` fixes sublattice `1`. -/
@[simp] theorem swapTypeII_one : swapTypeII 1 = 1 := by unfold swapTypeII; rfl
/-- `swapTypeII` maps sublattice `2` to `0`. -/
@[simp] theorem swapTypeII_two : swapTypeII 2 = 0 := by unfold swapTypeII; rfl
/-- `swapTypeII` maps sublattice `3` to `5`. -/
@[simp] theorem swapTypeII_three : swapTypeII 3 = 5 := by unfold swapTypeII; rfl
/-- `swapTypeII` fixes sublattice `4`. -/
@[simp] theorem swapTypeII_four : swapTypeII 4 = 4 := by unfold swapTypeII; rfl
/-- `swapTypeII` maps sublattice `5` to `3`. -/
@[simp] theorem swapTypeII_five : swapTypeII 5 = 3 := by unfold swapTypeII; rfl

/-- `swapTypeII` is its own inverse equivalence. -/
@[simp]
theorem swapTypeII_symm : swapTypeII.symm = swapTypeII := by
  ext j; unfold swapTypeII; rfl

/-- `swapTypeII` is an involution on `Fin 6`. -/
@[simp]
theorem swapTypeII_involutive (j : Fin 6) : swapTypeII (swapTypeII j) = j :=
  swapTypeII.left_inv j

private def typeIITimeRevSite (k : ℝ) (n : ℤ) (v : SiteVec) : SiteVec :=
  WithLp.toLp 2 fun j : Fin 6 ↦
    Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * star (v (swapTypeII j))

private lemma norm_typeIITimeRevSite (k : ℝ) (n : ℤ) (v : SiteVec) :
    ‖typeIITimeRevSite k n v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  have h1 : ∀ j : Fin 6, ‖typeIITimeRevSite k n v j‖ ^ 2 = ‖v (swapTypeII j)‖ ^ 2 := fun j ↦ by
    change ‖Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * star (v (swapTypeII j))‖ ^ 2 = _
    rw [norm_mul, norm_cexp_I_mul_int_real, one_mul, norm_star]
  simp_rw [h1]
  exact Fintype.sum_equiv swapTypeII (fun j ↦ ‖v (swapTypeII j)‖ ^ 2) (fun j ↦ ‖v j‖ ^ 2)
    fun _ ↦ rfl

/-- Intrinsic conjugate-linear symmetry $\widehat{R}(k)$ on `EdgeState`. -/
def typeIITimeRev (k : ℝ) (w : EdgeState) : EdgeState :=
  ⟨fun n ↦ typeIITimeRevSite k n (w n), memℓp_edge_of_norm_sq_summable <|
    (lp_summable_norm_sq w).congr fun n ↦ by rw [norm_typeIITimeRevSite]⟩

/-- Componentwise evaluation of `typeIITimeRev`. -/
@[simp]
theorem typeIITimeRev_apply (k : ℝ) (w : EdgeState) (n : ℤ) (j : Fin 6) :
    typeIITimeRev k w n j =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * star (w n (swapTypeII j)) := by
  unfold typeIITimeRev typeIITimeRevSite; rfl

/-- `typeIITimeRev k` preserves `0`. -/
theorem typeIITimeRev_zero (k : ℝ) : typeIITimeRev k 0 = 0 := by
  ext n j; simp

/-- `typeIITimeRev k` is additive. -/
theorem typeIITimeRev_add (k : ℝ) (u v : EdgeState) :
    typeIITimeRev k (u + v) = typeIITimeRev k u + typeIITimeRev k v := by
  ext n j; simp [mul_add]

/-- `typeIITimeRev k` preserves negation. -/
theorem typeIITimeRev_neg (k : ℝ) (w : EdgeState) :
    typeIITimeRev k (-w) = -typeIITimeRev k w := by
  ext n j; simp

/-- `typeIITimeRev k` preserves subtraction. -/
theorem typeIITimeRev_sub (k : ℝ) (u v : EdgeState) :
    typeIITimeRev k (u - v) = typeIITimeRev k u - typeIITimeRev k v := by
  ext n j; simp [mul_sub]

/-- `typeIITimeRev k` is conjugate-linear under complex scalar multiplication. -/
theorem typeIITimeRev_smul (k : ℝ) (c : ℂ) (w : EdgeState) :
    typeIITimeRev k (c • w) = star c • typeIITimeRev k w := by
  ext n j; simp [star_mul]; ring

/-- `typeIITimeRev k` is an involution on `EdgeState`. -/
theorem typeIITimeRev_involutive (k : ℝ) (w : EdgeState) :
    typeIITimeRev k (typeIITimeRev k w) = w := by
  ext n j
  simp only [typeIITimeRev_apply, star_mul, star_star, swapTypeII_involutive]
  have h1 : Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) *
      star (Complex.exp (Complex.I * (n : ℂ) * (k : ℂ))) = 1 := by
    have hmul : Complex.I * (n : ℂ) * (k : ℂ) = Complex.I * (((n : ℝ) * k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, star_cexp_I_mul_real, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    ring
  linear_combination (w n j) * h1

/-- `typeIITimeRev k` preserves the $\ell^2$ norm on `EdgeState`. -/
theorem norm_typeIITimeRev (k : ℝ) (w : EdgeState) : ‖typeIITimeRev k w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  change ‖typeIITimeRevSite k n (w n)‖ ^ 2 = _
  rw [norm_typeIITimeRevSite]

private lemma norm_siteChiralV (v : SiteVec) : ‖siteChiralV v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [siteChiralV_apply]
  split_ifs <;> simp

/-- Pointwise chiral sublattice symmetry $\widehat{V}$ on `EdgeState`, lifting `siteChiralV`. -/
def edgeSiteChiralV : EdgeState ≃ₗᵢ[ℂ] EdgeState where
  toFun w := ⟨fun n ↦ siteChiralV (w n), memℓp_edge_of_norm_sq_summable <|
    (lp_summable_norm_sq w).congr fun n ↦ by rw [norm_siteChiralV]⟩
  invFun w := ⟨fun n ↦ siteChiralV (w n), memℓp_edge_of_norm_sq_summable <|
    (lp_summable_norm_sq w).congr fun n ↦ by rw [norm_siteChiralV]⟩
  left_inv w := by
    ext n j; change siteChiralV (siteChiralV (w n)) j = w n j
    simp [siteChiralV_apply]; split_ifs <;> simp
  right_inv w := by
    ext n j; change siteChiralV (siteChiralV (w n)) j = w n j
    simp [siteChiralV_apply]; split_ifs <;> simp
  map_add' u v := by
    ext n j
    exact congrArg (fun x : SiteVec ↦ x j) (map_add siteChiralV (u n) (v n))
  map_smul' c w := by
    ext n j
    exact congrArg (fun x : SiteVec ↦ x j) (map_smul siteChiralV c (w n))
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ‖siteChiralV (w n)‖ ^ 2 = _
    rw [norm_siteChiralV]

/-- Componentwise evaluation of `edgeSiteChiralV`. -/
@[simp]
theorem edgeSiteChiralV_apply (w : EdgeState) (n : ℤ) (j : Fin 6) :
    edgeSiteChiralV w n j = siteChiralV (w n) j := by
  unfold edgeSiteChiralV; rfl

/-- `edgeSiteChiralV` is an involution on `EdgeState`. -/
theorem edgeSiteChiralV_involutive (w : EdgeState) :
    edgeSiteChiralV (edgeSiteChiralV w) = w :=
  edgeSiteChiralV.left_inv w

private lemma cexp_real_conj (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-Complex.I * (x : ℂ)) :=
  star_cexp_I_mul_real x

private lemma cexp_neg_real_conj (x : ℝ) :
    star (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp

/-- Commutation $\widehat{H}_{\mathrm{II}}(k)\widehat{R}(k) =
\widehat{R}(k)\widehat{H}_{\mathrm{II}}(k)$. -/
theorem hamII_comm_typeIITimeRev (bPlus δPlus bMinus δMinus c : ℝ) (k : ℝ) (w : EdgeState) :
    hamII bPlus δPlus bMinus δMinus c (k : ℂ) (typeIITimeRev k w) =
      typeIITimeRev k (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w) := by
  ext n j
  have hL := hamII_apply bPlus δPlus bMinus δMinus c (k : ℂ) (typeIITimeRev k w) n
  have hR := hamII_apply bPlus δPlus bMinus δMinus c (k : ℂ) w n
  rw [typeIITimeRev_apply]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hL.1, swapTypeII_zero, hR.2.2.1]
    simp only [typeIITimeRev_apply, swapTypeII_three, swapTypeII_four, swapTypeII_five,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    have he : Complex.exp (-Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(cII bPlus δPlus bMinus δMinus c n : ℂ) *
      (starRingEnd ℂ) (w (n + 1) 3) * he
  · rw [hL.2.1, swapTypeII_one, hR.2.1]
    simp only [typeIITimeRev_apply, swapTypeII_three, swapTypeII_four, swapTypeII_five,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    rw [show (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
        Complex.exp (-Complex.I * (k : ℂ)) from cexp_real_conj k]
    have he : Complex.exp (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((n - 2 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) *
      (starRingEnd ℂ) (w (n - 2) 4) * he
  · rw [hL.2.2.1, swapTypeII_two, hR.1]
    simp only [typeIITimeRev_apply, swapTypeII_three, swapTypeII_four, swapTypeII_five,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    rw [show (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) =
        Complex.exp (Complex.I * (k : ℂ)) from cexp_neg_real_conj k]
    have he : Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(cII bPlus δPlus bMinus δMinus c n : ℂ) *
      (starRingEnd ℂ) (w (n + 1) 5) * he
  · rw [hL.2.2.2.1, swapTypeII_three, hR.2.2.2.2.2]
    simp only [typeIITimeRev_apply, swapTypeII_zero, swapTypeII_one, swapTypeII_two,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    rw [show (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
        Complex.exp (-Complex.I * (k : ℂ)) from cexp_real_conj k]
    have he : Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
      (starRingEnd ℂ) (w (n - 1) 0) * he
  · rw [hL.2.2.2.2.1, swapTypeII_four, hR.2.2.2.2.1]
    simp only [typeIITimeRev_apply, swapTypeII_zero, swapTypeII_one, swapTypeII_two,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    rw [show (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) =
        Complex.exp (Complex.I * (k : ℂ)) from cexp_neg_real_conj k]
    have he : Complex.exp (-Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((n + 2 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(dII bPlus δPlus bMinus δMinus c n : ℂ) *
      (starRingEnd ℂ) (w (n + 2) 1) * he
  · rw [hL.2.2.2.2.2, swapTypeII_five, hR.2.2.2.1]
    simp only [typeIITimeRev_apply, swapTypeII_zero, swapTypeII_one, swapTypeII_two,
      map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.star_def]
    have he : Complex.exp (Complex.I * (k : ℂ)) *
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
      (starRingEnd ℂ) (w (n - 1) 2) * he

/-- Chiral anticommutation $\widehat{H}_{\mathrm{II}}(k)\widehat{V} =
-\widehat{V}\widehat{H}_{\mathrm{II}}(k)$. -/
theorem hamII_anticomm_siteChiralV (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    hamII bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) =
      -edgeSiteChiralV (hamII bPlus δPlus bMinus δMinus c k w) := by
  ext n j
  have hL := hamII_apply bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) n
  have hR := hamII_apply bPlus δPlus bMinus δMinus c k w n
  change hamII bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) n j =
    -siteChiralV (hamII bPlus δPlus bMinus δMinus c k w n) j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hL, hR, siteChiralV_apply]
  all_goals ring

/-- Componentwise chiral anticommutation for $\widehat{H}_{\mathrm{II}}(k)$ and $\widehat{V}$. -/
theorem hamII_anticomm_siteChiralV_apply (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (w : EdgeState) (n : ℤ) (j : Fin 6) :
    hamII bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) n j =
      -siteChiralV (hamII bPlus δPlus bMinus δMinus c k w n) j := by
  rw [hamII_anticomm_siteChiralV]
  simp

/-- Real-energy eigenstates of $\widehat{H}_{\mathrm{II}}(k)$ are preserved by
$\widehat{R}(k)$. -/
theorem hamII_eigen_typeIITimeRev (bPlus δPlus bMinus δMinus c k E : ℝ) {w : EdgeState}
    (hw : hamII bPlus δPlus bMinus δMinus c (k : ℂ) w = (E : ℂ) • w) :
    hamII bPlus δPlus bMinus δMinus c (k : ℂ) (typeIITimeRev k w) =
      (E : ℂ) • typeIITimeRev k w := by
  rw [hamII_comm_typeIITimeRev, hw, typeIITimeRev_smul, Complex.star_def, Complex.conj_ofReal]

/-- Chiral symmetry maps $E$-eigenstates of $\widehat{H}_{\mathrm{II}}(k)$ to
$-E$-eigenstates. -/
theorem hamII_eigen_siteChiralV (bPlus δPlus bMinus δMinus c : ℝ) (k E : ℂ) {w : EdgeState}
    (hw : hamII bPlus δPlus bMinus δMinus c k w = E • w) :
    hamII bPlus δPlus bMinus δMinus c k (edgeSiteChiralV w) = -E • edgeSiteChiralV w := by
  rw [hamII_anticomm_siteChiralV, hw, map_smul, neg_smul]

/-- **Type-II Symmetry Proposition (`Manuscript_rev2.tex:988–996`):**
for any $k \in \mathbb{R}$ (in particular $k \in [-\pi, \pi)$) and any real-energy eigenstate
$\widehat{H}_{\mathrm{II}}(k)\mathbf{w} = E \mathbf{w}$ ($E \in \mathbb{R}$):
(1) $\widehat{H}_{\mathrm{II}}(k)\widehat{R}(k)\mathbf{w} =
    \widehat{R}(k)\widehat{H}_{\mathrm{II}}(k)\mathbf{w} = E\widehat{R}(k)\mathbf{w}$,
(2) $\widehat{R}(k)^2 = \mathrm{Id}$, and
(3) $\widehat{H}_{\mathrm{II}}(k)\widehat{V}\mathbf{w} = -E\widehat{V}\mathbf{w}$. -/
theorem prop_typeIISymmetry (bPlus δPlus bMinus δMinus c k E : ℝ) {w : EdgeState}
    (hw : hamII bPlus δPlus bMinus δMinus c (k : ℂ) w = (E : ℂ) • w) :
    (hamII bPlus δPlus bMinus δMinus c (k : ℂ) (typeIITimeRev k w) =
      typeIITimeRev k (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w) ∧
     typeIITimeRev k (hamII bPlus δPlus bMinus δMinus c (k : ℂ) w) =
      (E : ℂ) • typeIITimeRev k w ∧
     hamII bPlus δPlus bMinus δMinus c (k : ℂ) (typeIITimeRev k w) =
      (E : ℂ) • typeIITimeRev k w) ∧
    (∀ u : EdgeState, typeIITimeRev k (typeIITimeRev k u) = u) ∧
    hamII bPlus δPlus bMinus δMinus c (k : ℂ) (edgeSiteChiralV w) =
      -(E : ℂ) • edgeSiteChiralV w := by
  have hcomm := hamII_comm_typeIITimeRev bPlus δPlus bMinus δMinus c k w
  have heig := hamII_eigen_typeIITimeRev bPlus δPlus bMinus δMinus c k E hw
  exact ⟨⟨hcomm, hcomm.symm.trans heig, heig⟩, typeIITimeRev_involutive k,
    hamII_eigen_siteChiralV bPlus δPlus bMinus δMinus c (k : ℂ) (E : ℂ) hw⟩

private def flipSiteVec (v : SiteVec) : SiteVec :=
  WithLp.toLp 2 fun j : Fin 6 ↦ v j.rev

private lemma norm_flipSiteVec (v : SiteVec) : ‖flipSiteVec v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv Fin.revPerm (fun j ↦ ‖v j.rev‖ ^ 2) (fun j ↦ ‖v j‖ ^ 2) fun _ ↦ rfl

private def flipZEquiv : ℤ ≃ ℤ where
  toFun n := -1 - n
  invFun n := -1 - n
  left_inv n := by dsimp; omega
  right_inv n := by dsimp; omega

/-- Spatial reflection $U : (U\mathbf{w})_n(j) = w_{-1-n}(j^{\mathrm{rev}})$ swapping
$(b_+, \delta_+, k) \leftrightarrow (b_-, \delta_-, -k)$ and sublattices $A \leftrightarrow B$. -/
def unitaryFlipII : EdgeState ≃ₗᵢ[ℂ] EdgeState where
  toFun w := ⟨fun n ↦ flipSiteVec (w (-1 - n)), memℓp_edge_of_norm_sq_summable <|
    ((flipZEquiv.summable_iff).mpr (lp_summable_norm_sq w)).congr fun n ↦ by
      dsimp [flipZEquiv]; rw [norm_flipSiteVec]⟩
  invFun w := ⟨fun n ↦ flipSiteVec (w (-1 - n)), memℓp_edge_of_norm_sq_summable <|
    ((flipZEquiv.summable_iff).mpr (lp_summable_norm_sq w)).congr fun n ↦ by
      dsimp [flipZEquiv]; rw [norm_flipSiteVec]⟩
  left_inv w := by
    ext n j; change w (-1 - (-1 - n)) j.rev.rev = w n j
    rw [Fin.rev_rev, show (-1 - (-1 - n) : ℤ) = n by omega]
  right_inv w := by
    ext n j; change w (-1 - (-1 - n)) j.rev.rev = w n j
    rw [Fin.rev_rev, show (-1 - (-1 - n) : ℤ) = n by omega]
  map_add' _ _ := by ext n j; rfl
  map_smul' _ _ := by ext n j; rfl
  norm_map' w := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    refine (tsum_congr fun n ↦ ?_).trans (flipZEquiv.tsum_eq fun n ↦ ‖w n‖ ^ 2)
    change ‖flipSiteVec (w (-1 - n))‖ ^ 2 = ‖w (flipZEquiv n)‖ ^ 2
    rw [norm_flipSiteVec]; rfl

/-- Componentwise evaluation of `unitaryFlipII`. -/
@[simp]
theorem unitaryFlipII_apply (w : EdgeState) (n : ℤ) (j : Fin 6) :
    unitaryFlipII w n j = w (-1 - n) j.rev := by
  unfold unitaryFlipII flipSiteVec; rfl

/-- `unitaryFlipII` is an involution on `EdgeState`. -/
theorem unitaryFlipII_involutive (w : EdgeState) : unitaryFlipII (unitaryFlipII w) = w :=
  unitaryFlipII.left_inv w

private lemma bII_flip (bPlus bMinus : ℝ) (n : ℤ) :
    bII bPlus bMinus (-1 - n) = bII bMinus bPlus n := by
  by_cases hn : 0 ≤ n
  · rw [bII_of_neg _ _ (by omega), bII_of_nonneg _ _ hn]
  · rw [bII_of_nonneg _ _ (by omega), bII_of_neg _ _ (not_le.mp hn)]

private lemma cII_flip (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    cII bPlus δPlus bMinus δMinus c (-2 - n) = cII bMinus δMinus bPlus δPlus c n := by
  by_cases h1 : n = -1
  · subst h1; simp
  · by_cases hn : 0 ≤ n
    · rw [cII_of_le_neg_two _ _ _ _ _ (by omega), cII_of_nonneg _ _ _ _ _ hn]
    · rw [cII_of_nonneg _ _ _ _ _ (by omega), cII_of_le_neg_two _ _ _ _ _ (by omega)]

private lemma cII_flip_sub_one (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    cII bPlus δPlus bMinus δMinus c (-1 - n) = cII bMinus δMinus bPlus δPlus c (n - 1) := by
  simpa [show (-2 : ℤ) - (n - 1) = -1 - n by omega] using
    cII_flip bPlus δPlus bMinus δMinus c (n - 1)

private lemma dII_flip (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    dII bPlus δPlus bMinus δMinus c (-1 - n) = dII bMinus δMinus bPlus δPlus c (n - 2) := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · by_cases hn : 2 ≤ n
      · rw [dII_of_le_neg_three _ _ _ _ _ (by omega), dII_of_nonneg _ _ _ _ _ (by omega)]
      · rw [dII_of_nonneg _ _ _ _ _ (by omega), dII_of_le_neg_three _ _ _ _ _ (by omega)]

/-- Reflection conjugation $U \widehat{H}_{\mathrm{II}}(b_+,\delta_+,b_-,\delta_-,c,k) =
\widehat{H}_{\mathrm{II}}(b_-,\delta_-,b_+,\delta_+,c,-k) U$. -/
theorem unitaryFlipII_conj_hamII (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) :
    unitaryFlipII (hamII bPlus δPlus bMinus δMinus c k w) =
      hamII bMinus δMinus bPlus δPlus c (-k) (unitaryFlipII w) := by
  ext n j
  have hL := hamII_apply bPlus δPlus bMinus δMinus c k w (-1 - n)
  have hR := hamII_apply bMinus δMinus bPlus δPlus c (-k) (unitaryFlipII w) n
  have hrev0 : (0 : Fin 6).rev = 5 := rfl
  have hrev1 : (1 : Fin 6).rev = 4 := rfl
  have hrev2 : (2 : Fin 6).rev = 3 := rfl
  have hrev3 : (3 : Fin 6).rev = 2 := rfl
  have hrev4 : (4 : Fin 6).rev = 1 := rfl
  have hrev5 : (5 : Fin 6).rev = 0 := rfl
  have hneg1 : -Complex.I * -k = Complex.I * k := by ring
  have hneg2 : Complex.I * -k = -Complex.I * k := by ring
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [unitaryFlipII_apply, hrev0, hL.2.2.2.2.2, hR.1]
    simp only [unitaryFlipII_apply, hrev3, hrev4, hrev5, bII_flip, hneg1,
      show -1 - n - 1 = -2 - n by omega, show -1 - (n + 1) = -2 - n by omega, cII_flip]
    ring
  · rw [unitaryFlipII_apply, hrev1, hL.2.2.2.2.1, hR.2.1]
    simp only [unitaryFlipII_apply, hrev3, hrev4, hrev5, bII_flip, dII_flip, hneg2,
      show -1 - n + 2 = -1 - (n - 2) by omega]
    ring
  · rw [unitaryFlipII_apply, hrev2, hL.2.2.2.1, hR.2.2.1]
    simp only [unitaryFlipII_apply, hrev3, hrev4, hrev5, bII_flip,
      show -1 - n - 1 = -2 - n by omega, show -1 - (n + 1) = -2 - n by omega, cII_flip]
    ring
  · rw [unitaryFlipII_apply, hrev3, hL.2.2.1, hR.2.2.2.1]
    simp only [unitaryFlipII_apply, hrev0, hrev1, hrev2, bII_flip, cII_flip_sub_one,
      show -1 - (n - 1) = -1 - n + 1 by omega]
    ring
  · rw [unitaryFlipII_apply, hrev4, hL.2.1, hR.2.2.2.2.1]
    simp only [unitaryFlipII_apply, hrev0, hrev1, hrev2, bII_flip, hneg1,
      show -1 - n - 2 = -1 - (n + 2) by omega, dII_flip, show n + 2 - 2 = n by omega]
    ring
  · rw [unitaryFlipII_apply, hrev5, hL.1, hR.2.2.2.2.2]
    simp only [unitaryFlipII_apply, hrev0, hrev1, hrev2, bII_flip, cII_flip_sub_one, hneg2,
      show -1 - (n - 1) = -1 - n + 1 by omega]
    ring

/-- Reflection anti-conjugation for the $k = 0$ derivative $\widehat{H}_{\mathrm{II}}^{(1)}$. -/
theorem unitaryFlipII_conj_hamIIDeriv0 (bPlus δPlus bMinus δMinus c : ℝ) (w : EdgeState) :
    unitaryFlipII (hamIIDeriv0 bPlus δPlus bMinus δMinus c w) =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) := by
  ext n j
  have hL := hamIIDeriv0_apply bPlus δPlus bMinus δMinus c w (-1 - n)
  have hR := hamIIDeriv0_apply bMinus δMinus bPlus δPlus c (unitaryFlipII w) n
  have hrev0 : (0 : Fin 6).rev = 5 := rfl
  have hrev1 : (1 : Fin 6).rev = 4 := rfl
  have hrev2 : (2 : Fin 6).rev = 3 := rfl
  have hrev3 : (3 : Fin 6).rev = 2 := rfl
  have hrev4 : (4 : Fin 6).rev = 1 := rfl
  have hrev5 : (5 : Fin 6).rev = 0 := rfl
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (0 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 0
    rw [hrev0, hL.2.2.2.2.2, hR.1, unitaryFlipII_apply, hrev5,
      show -1 - n - 1 = -2 - n by omega, show -1 - (n + 1) = -2 - n by omega, cII_flip]
    ring
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (1 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 1
    rw [hrev1, hL.2.2.2.2.1, hR.2.1, unitaryFlipII_apply, hrev4, dII_flip,
      show -1 - n + 2 = -1 - (n - 2) by omega]
    ring
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (2 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 2
    rw [hrev2, hL.2.2.2.1, hR.2.2.1, neg_zero]
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (3 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 3
    rw [hrev3, hL.2.2.1, hR.2.2.2.1, neg_zero]
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (4 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 4
    rw [hrev4, hL.2.1, hR.2.2.2.2.1, unitaryFlipII_apply, hrev1,
      show -1 - n - 2 = -1 - (n + 2) by omega, dII_flip, show n + 2 - 2 = n by omega]
    ring
  · change hamIIDeriv0 bPlus δPlus bMinus δMinus c w (-1 - n) (5 : Fin 6).rev =
      -hamIIDeriv0 bMinus δMinus bPlus δPlus c (unitaryFlipII w) n 5
    rw [hrev5, hL.1, hR.2.2.2.2.2, unitaryFlipII_apply, hrev0, cII_flip_sub_one,
      show -1 - (n - 1) = -1 - n + 1 by omega]
    ring

end Papers.arxiv_2504_09565

end
