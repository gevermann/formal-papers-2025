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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Type-I Interface Symmetries and Propagation Matrix Algebra

Intrinsic symmetries $\widehat{T}(k)$ and $\widehat{V}$ for $\widehat{H}_{\mathrm{I}}(k)$,
sublattice kernel splitting (`prop:TwoFold`), and transfer/propagation matrices $A_1,\dots,A_6$,
$\widetilde{A}_1(k)$, $\widetilde{A}_6$, $P(b, \varepsilon, k)$ with explicit entries, determinant,
and trace in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for
Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 3 and Subsection 3.1).

## Main declarations

* `swapSublattice`, `typeITimeRev`, `edgeChiralV`: symmetries $\widehat{T}(k)$ and $\widehat{V}$.
* `hamI_comm_typeITimeRev`, `hamI_anticomm_edgeChiralV`, `hamI_eigen_typeITimeRev`,
  `hamI_eigen_edgeChiralV`, `typeITimeRev_involutive`, `prop_typeISymmetry`: commutation and
  involution properties of $\widehat{T}(k)$ and chiral anticommutation with $\widehat{V}$.
* `kerISubA`, `kerISubB`, `ker_hamI_eq_sup`, `kerITimeRevEquiv`: sublattice kernel splitting.
* `matA1`–`matA6`, `matA1Tilde`, `matA6Tilde`, `propMatI`, `propMatI_eq`, `det_propMatI`,
  `trace_propMatI`: transfer and propagation matrix identities.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, `L400–599`:
- `L400–437`: `typeITimeRev`, `edgeChiralV`, `prop_typeISymmetry`, sublattice decomposition for
  `prop:TwoFold`.
- `L453–599`: `eqn:DefPropagationMat`, `propMatI`, `det_propMatI`, `eqn:MatrixForm`,
  `eqn:MatrixElement`, `trace_propMatI`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Intrinsic symmetries $\widehat{T}(k)$ and $\widehat{V}$, and sublattice splitting -/

/-- Sublattice involution swapping $\{0, 1, 2\} \leftrightarrow \{3, 4, 5\}$. -/
def swapSublattice : Fin 6 ≃ Fin 6 where
  toFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  invFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

@[simp]
theorem swapSublattice_symm : swapSublattice.symm = swapSublattice := by
  ext j; fin_cases j <;> rfl

/-- `swapSublattice` is an involution on `Fin 6`. -/
@[simp]
theorem swapSublattice_involutive (j : Fin 6) : swapSublattice (swapSublattice j) = j := by
  fin_cases j <;> rfl

private lemma norm_phase_nk (n : ℤ) (k : ℝ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ))‖ = 1 := by
  have h : -Complex.I * (n : ℂ) * (k : ℂ) = (((-(n : ℝ) * k : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma memℓp_typeITimeRev (k : ℝ) (u : EdgeState) :
    Memℓp (fun n : ℤ ↦ WithLp.toLp 2 fun j : Fin 6 ↦
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * star (u n (swapSublattice j))) 2 := by
  have hnorm : ∀ n : ℤ, ‖WithLp.toLp 2 (fun j : Fin 6 ↦
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * star (u n (swapSublattice j)))‖ =
      ‖u n‖ := fun n ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [norm_mul, norm_phase_nk n k, one_mul, norm_star]
    exact Equiv.sum_comp swapSublattice (fun j ↦ ‖u n j‖ ^ 2)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u)).congr
    fun n ↦ by rw [hnorm n]

/-- Conjugate-linear time-reversal operator $\widehat{T}(k)$ on `EdgeState`. -/
def typeITimeRev (k : ℝ) (u : EdgeState) : EdgeState :=
  ⟨fun n ↦ WithLp.toLp 2 fun j : Fin 6 ↦
    Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * star (u n (swapSublattice j)),
    memℓp_typeITimeRev k u⟩

theorem typeITimeRev_def (k : ℝ) (u : EdgeState) :
    (typeITimeRev k u : ℤ → SiteVec) = fun n : ℤ ↦ WithLp.toLp 2 fun j : Fin 6 ↦
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * star (u n (swapSublattice j)) := by
  rw [typeITimeRev]

@[simp]
theorem typeITimeRev_apply (k : ℝ) (u : EdgeState) (n : ℤ) (j : Fin 6) :
    typeITimeRev k u n j =
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * star (u n (swapSublattice j)) := by
  rw [typeITimeRev_def]

/-- Additivity of the time-reversal operator `typeITimeRev k`. -/
theorem typeITimeRev_add (k : ℝ) (u v : EdgeState) :
    typeITimeRev k (u + v) = typeITimeRev k u + typeITimeRev k v := by
  ext n j; simp [star_add, mul_add]

/-- Conjugate-linearity of `typeITimeRev k` under scalar multiplication. -/
theorem typeITimeRev_smul (k : ℝ) (a : ℂ) (u : EdgeState) :
    typeITimeRev k (a • u) = star a • typeITimeRev k u := by
  ext n j; simp [star_mul']; ring

/-- Involution property $\widehat{T}(k)^2 = \mathrm{Id}$ on `EdgeState`. -/
theorem typeITimeRev_involutive (k : ℝ) (u : EdgeState) :
    typeITimeRev k (typeITimeRev k u) = u := by
  ext n j
  simp only [typeITimeRev_apply, swapSublattice_involutive, star_mul', star_star]
  have hs : star (Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ))) =
      Complex.exp (Complex.I * (n : ℂ) * (k : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hs, ← mul_assoc, ← Complex.exp_add]; simp

/-- Isometric property of `typeITimeRev k` on `EdgeState`. -/
theorem norm_typeITimeRev (k : ℝ) (u : EdgeState) : ‖typeITimeRev k u‖ = ‖u‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two ‖typeITimeRev k u‖,
    ← Real.rpow_two ‖u‖, ← h2,
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine tsum_congr fun n ↦ ?_
  simp only [h2, Real.rpow_two, EuclideanSpace.norm_sq_eq, typeITimeRev_apply,
    norm_mul, norm_phase_nk n k, one_mul, norm_star]
  exact Equiv.sum_comp swapSublattice (fun j ↦ ‖u n j‖ ^ 2)

/-- Anti-unitarity of `typeITimeRev k`: it conjugates inner products on `EdgeState`. -/
theorem inner_typeITimeRev (k : ℝ) (u v : EdgeState) :
    ⟪typeITimeRev k u, typeITimeRev k v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, map_sum]
  have hp : star (Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ))) *
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp
  have ht : ∀ j : Fin 6, typeITimeRev k v n j * star (typeITimeRev k u n j) =
      (starRingEnd ℂ) (v n (swapSublattice j) * star (u n (swapSublattice j))) := fun j ↦ by
    simp only [← Complex.star_def, typeITimeRev_apply, star_mul', star_star]
    linear_combination (u n (swapSublattice j) * star (v n (swapSublattice j))) * hp
  refine (Finset.sum_congr rfl fun j _ ↦ by simpa [Pi.star_apply] using ht j).trans ?_
  simpa [Pi.star_apply] using
    Equiv.sum_comp swapSublattice (fun j ↦ (starRingEnd ℂ) (v n j * star (u n j)))

private lemma norm_siteChiralV (v : SiteVec) : ‖siteChiralV v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [siteChiralV_apply]; split_ifs <;> simp

private lemma memℓp_edgeChiralV (u : EdgeState) : Memℓp (fun n : ℤ ↦ siteChiralV (u n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp u)).congr
    fun n ↦ by simp [norm_siteChiralV]

/-- Unitary chiral symmetry $\widehat{V} = \mathrm{diag}(I_3, -I_3)$ on `EdgeState`. -/
def edgeChiralV : EdgeState ≃ₗᵢ[ℂ] EdgeState where
  toFun u := ⟨fun n ↦ siteChiralV (u n), memℓp_edgeChiralV u⟩
  invFun u := ⟨fun n ↦ siteChiralV (u n), memℓp_edgeChiralV u⟩
  left_inv u := by
    ext n j; change siteChiralV (siteChiralV (u n)) j = u n j
    rw [siteChiralV_apply, siteChiralV_apply]; split_ifs <;> simp
  right_inv u := by
    ext n j; change siteChiralV (siteChiralV (u n)) j = u n j
    rw [siteChiralV_apply, siteChiralV_apply]; split_ifs <;> simp
  map_add' u v := by ext n j; exact congrArg (· j) (map_add siteChiralV (u n) (v n))
  map_smul' a u := by ext n j; exact congrArg (· j) (map_smul siteChiralV a (u n))
  norm_map' u := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let uV : EdgeState := ⟨fun n ↦ siteChiralV (u n), memℓp_edgeChiralV u⟩
    change ‖uV‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Real.rpow_two ‖uV‖,
      ← Real.rpow_two ‖u‖, ← h2,
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact tsum_congr fun n ↦ by change ‖siteChiralV (u n)‖ ^ _ = _; rw [norm_siteChiralV]

@[simp]
theorem edgeChiralV_apply (u : EdgeState) (n : ℤ) (j : Fin 6) :
    edgeChiralV u n j = siteChiralV (u n) j := by rw [edgeChiralV]; rfl

/-- Involution property $\widehat{V}^2 = \mathrm{Id}$ on `EdgeState`. -/
theorem edgeChiralV_involutive (u : EdgeState) : edgeChiralV (edgeChiralV u) = u :=
  edgeChiralV.left_inv u

/-- Commutation $\widehat{H}_{\mathrm{I}}(k)\widehat{T}(k) =
\widehat{T}(k)\widehat{H}_{\mathrm{I}}(k)$ for all $k \in \mathbb{R}$. -/
theorem hamI_comm_typeITimeRev (bPlus δPlus bMinus δMinus c : ℝ) (k : ℝ) (u : EdgeState) :
    hamI bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) =
      typeITimeRev k (hamI bPlus δPlus bMinus δMinus c (k : ℂ) u) := by
  ext n j
  have hl := hamI_apply bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) n
  have hr := hamI_apply bPlus δPlus bMinus δMinus c (k : ℂ) u n
  have hst1 : (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) =
      Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hst2 : (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]; simp
  have hcm1 : Complex.exp (-Complex.I * ((n - 1 : ℤ) : ℂ) * (k : ℂ)) =
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcp1 : Complex.exp (-Complex.I * ((n + 1 : ℤ) : ℂ) * (k : ℂ)) =
      Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he1 : Complex.exp (-Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hs0 : swapSublattice 0 = 3 := by rw [swapSublattice]; rfl
  have hs1 : swapSublattice 1 = 4 := by rw [swapSublattice]; rfl
  have hs2 : swapSublattice 2 = 5 := by rw [swapSublattice]; rfl
  have hs3 : swapSublattice 3 = 0 := by rw [swapSublattice]; rfl
  have hs4 : swapSublattice 4 = 1 := by rw [swapSublattice]; rfl
  have hs5 : swapSublattice 5 = 2 := by rw [swapSublattice]; rfl
  set eP := Complex.exp (Complex.I * (k : ℂ))
  set eM := Complex.exp (-Complex.I * (k : ℂ))
  set eN := Complex.exp (-Complex.I * (n : ℂ) * (k : ℂ))
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [typeITimeRev_apply, hs0, hl.1, hr.2.2.2.1]
    simp only [typeITimeRev_apply, hs3, hs4, hs5, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hcm1]
    linear_combination
      -(↑(cI bPlus δPlus bMinus δMinus c (n - 1)) * eN * (starRingEnd ℂ) (u (n - 1) 2)) * he1
  · rw [typeITimeRev_apply, hs1, hl.2.1, hr.2.2.2.2.1]
    simp only [typeITimeRev_apply, hs3, hs4, hs5, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hst1]
    ring
  · rw [typeITimeRev_apply, hs2, hl.2.2.1, hr.2.2.2.2.2]
    simp only [typeITimeRev_apply, hs3, hs4, hs5, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hst2, hcp1]
    ring
  · rw [typeITimeRev_apply, hs3, hl.2.2.2.1, hr.1]
    simp only [typeITimeRev_apply, hs0, hs1, hs2, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hst1, hcm1]
    ring
  · rw [typeITimeRev_apply, hs4, hl.2.2.2.2.1, hr.2.1]
    simp only [typeITimeRev_apply, hs0, hs1, hs2, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hst2]
    ring
  · rw [typeITimeRev_apply, hs5, hl.2.2.2.2.2, hr.2.2.1]
    simp only [typeITimeRev_apply, hs0, hs1, hs2, Complex.star_def, map_sub, map_neg, map_mul,
      Complex.conj_ofReal, hcp1]
    linear_combination
      -(↑(cI bPlus δPlus bMinus δMinus c n) * eN * (starRingEnd ℂ) (u (n + 1) 3)) * he1

/-- Chiral anticommutation $\widehat{H}_{\mathrm{I}}(k)\widehat{V} =
-\widehat{V}\widehat{H}_{\mathrm{I}}(k)$ for all $k \in \mathbb{C}$. -/
theorem hamI_anticomm_edgeChiralV (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    hamI bPlus δPlus bMinus δMinus c k (edgeChiralV u) =
      -edgeChiralV (hamI bPlus δPlus bMinus δMinus c k u) := by
  ext n j
  have hl := hamI_apply bPlus δPlus bMinus δMinus c k (edgeChiralV u) n
  have hr := hamI_apply bPlus δPlus bMinus δMinus c k u n
  simp only [lp.coeFn_neg, Pi.neg_apply, PiLp.neg_apply, edgeChiralV_apply, siteChiralV_apply]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, hl.1, hr.1,
      edgeChiralV_apply, siteChiralV_apply]; norm_num; ring
  · simp only [Fin.isValue, Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte, hl.2.1, hr.2.1,
      edgeChiralV_apply, siteChiralV_apply]; norm_num; ring
  · simp only [Fin.isValue, Fin.val_two, Nat.lt_add_one, ↓reduceIte, hl.2.2.1, hr.2.2.1,
      edgeChiralV_apply, siteChiralV_apply]; norm_num; ring
  · simp only [Fin.isValue, hl.2.2.2.1, hr.2.2.2.1, edgeChiralV_apply, siteChiralV_apply]
    norm_num
  · simp only [Fin.isValue, hl.2.2.2.2.1, hr.2.2.2.2.1, edgeChiralV_apply, siteChiralV_apply]
    norm_num
  · simp only [Fin.isValue, hl.2.2.2.2.2, hr.2.2.2.2.2, edgeChiralV_apply, siteChiralV_apply]
    norm_num

/-- If $\widehat{H}_{\mathrm{I}}(k) u = E u$ ($E \in \mathbb{R}$), then $\widehat{T}(k) u$
is also an $E$-eigenstate. -/
theorem hamI_eigen_typeITimeRev (bPlus δPlus bMinus δMinus c k E : ℝ) {u : EdgeState}
    (hu : hamI bPlus δPlus bMinus δMinus c (k : ℂ) u = (E : ℂ) • u) :
    hamI bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) =
      (E : ℂ) • typeITimeRev k u := by
  rw [hamI_comm_typeITimeRev, hu, typeITimeRev_smul, Complex.star_def, Complex.conj_ofReal]

/-- If $\widehat{H}_{\mathrm{I}}(k) u = E u$, then $\widehat{H}_{\mathrm{I}}(k)(\widehat{V} u)
= -E (\widehat{V} u)$. -/
theorem hamI_eigen_edgeChiralV (bPlus δPlus bMinus δMinus c : ℝ) (k E : ℂ) {u : EdgeState}
    (hu : hamI bPlus δPlus bMinus δMinus c k u = E • u) :
    hamI bPlus δPlus bMinus δMinus c k (edgeChiralV u) = -E • edgeChiralV u := by
  rw [hamI_anticomm_edgeChiralV, hu, map_smul, ← neg_smul]

/-- Intrinsic symmetries of $\widehat{H}_{\mathrm{I}}(k)$: on any real-$E$ eigenstate
$\mathbf{u}$, $\widehat{T}(k)$ commutes with $\widehat{H}_{\mathrm{I}}(k)$ and maps
$\mathbf{u}$ to an $E$-eigenstate, $\widehat{T}(k)^2 = \mathrm{Id}$, and
$\widehat{H}_{\mathrm{I}}(k)\widehat{V}\mathbf{u} = -E\widehat{V}\mathbf{u}$. -/
theorem prop_typeISymmetry (bPlus δPlus bMinus δMinus c k E : ℝ) {u : EdgeState}
    (hu : hamI bPlus δPlus bMinus δMinus c (k : ℂ) u = (E : ℂ) • u) :
    (hamI bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) =
        typeITimeRev k (hamI bPlus δPlus bMinus δMinus c (k : ℂ) u) ∧
      typeITimeRev k (hamI bPlus δPlus bMinus δMinus c (k : ℂ) u) =
        (E : ℂ) • typeITimeRev k u) ∧
    (typeITimeRev k ∘ typeITimeRev k = id) ∧
    hamI bPlus δPlus bMinus δMinus c (k : ℂ) (edgeChiralV u) =
      -(E : ℂ) • edgeChiralV u :=
  ⟨⟨hamI_comm_typeITimeRev bPlus δPlus bMinus δMinus c k u,
      by rw [hu, typeITimeRev_smul, Complex.star_def, Complex.conj_ofReal]⟩,
    funext (typeITimeRev_involutive k),
    hamI_eigen_edgeChiralV bPlus δPlus bMinus δMinus c (k : ℂ) (E : ℂ) hu⟩

/-- Subspace of `ker (hamI ... k)` supported on sublattices $\{3, 4, 5\}$. -/
def kerISubA (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : Submodule ℂ EdgeState where
  carrier := {u | u ∈ LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap ∧
    ∀ n : ℤ, u n 0 = 0 ∧ u n 1 = 0 ∧ u n 2 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, fun n ↦
    ⟨by simp [(ha.2 n).1, (hb.2 n).1], by simp [(ha.2 n).2.1, (hb.2 n).2.1],
      by simp [(ha.2 n).2.2, (hb.2 n).2.2]⟩⟩
  smul_mem' a _ hx := ⟨Submodule.smul_mem _ a hx.1, fun n ↦
    ⟨by simp [(hx.2 n).1], by simp [(hx.2 n).2.1], by simp [(hx.2 n).2.2]⟩⟩

/-- Subspace of `ker (hamI ... k)` supported on sublattices $\{0, 1, 2\}$. -/
def kerISubB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : Submodule ℂ EdgeState where
  carrier := {u | u ∈ LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap ∧
    ∀ n : ℤ, u n 3 = 0 ∧ u n 4 = 0 ∧ u n 5 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  add_mem' ha hb := ⟨Submodule.add_mem _ ha.1 hb.1, fun n ↦
    ⟨by simp [(ha.2 n).1, (hb.2 n).1], by simp [(ha.2 n).2.1, (hb.2 n).2.1],
      by simp [(ha.2 n).2.2, (hb.2 n).2.2]⟩⟩
  smul_mem' a _ hx := ⟨Submodule.smul_mem _ a hx.1, fun n ↦
    ⟨by simp [(hx.2 n).1], by simp [(hx.2 n).2.1], by simp [(hx.2 n).2.2]⟩⟩

@[simp]
theorem mem_kerISubA_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    u ∈ kerISubA bPlus δPlus bMinus δMinus c k ↔
      u ∈ LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap ∧
        ∀ n : ℤ, u n 0 = 0 ∧ u n 1 = 0 ∧ u n 2 = 0 := Iff.rfl

@[simp]
theorem mem_kerISubB_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    u ∈ kerISubB bPlus δPlus bMinus δMinus c k ↔
      u ∈ LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap ∧
        ∀ n : ℤ, u n 3 = 0 ∧ u n 4 = 0 ∧ u n 5 = 0 := Iff.rfl

/-- The sublattice kernel subspaces `kerISubA` and `kerISubB` have trivial intersection. -/
theorem disjoint_kerISubA_kerISubB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    Disjoint (kerISubA bPlus δPlus bMinus δMinus c k)
      (kerISubB bPlus δPlus bMinus δMinus c k) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro u ⟨⟨_, ha⟩, ⟨_, hb⟩⟩
  ext n j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(ha n).1, (ha n).2.1, (ha n).2.2, (hb n).1, (hb n).2.1, (hb n).2.2]

/-- Vectors in `kerISubA` and `kerISubB` are mutually orthogonal in `EdgeState`. -/
theorem inner_kerISubA_kerISubB (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) {u v : EdgeState}
    (hu : u ∈ kerISubA bPlus δPlus bMinus δMinus c k)
    (hv : v ∈ kerISubB bPlus δPlus bMinus δMinus c k) : ⟪u, v⟫_ℂ = 0 := by
  rw [mem_kerISubA_iff] at hu; rw [mem_kerISubB_iff] at hv
  rw [lp.inner_eq_tsum, tsum_congr (fun n : ℤ ↦ show ⟪u n, v n⟫_ℂ = 0 by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    simp [(hu.2 n).1, (hu.2 n).2.1, (hu.2 n).2.2, (hv.2 n).1, (hv.2 n).2.1, (hv.2 n).2.2]),
    tsum_zero]

/-- Direct-sum splitting of `ker (hamI ... k)` into the two chiral sublattice subspaces
`kerISubA` and `kerISubB`. -/
theorem ker_hamI_eq_sup (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap =
      kerISubA bPlus δPlus bMinus δMinus c k ⊔ kerISubB bPlus δPlus bMinus δMinus c k := by
  apply le_antisymm
  · intro u hu
    have hVu : edgeChiralV u ∈ LinearMap.ker (hamI bPlus δPlus bMinus δMinus c k).toLinearMap := by
      change hamI bPlus δPlus bMinus δMinus c k (edgeChiralV u) = 0
      rw [hamI_anticomm_edgeChiralV, show hamI bPlus δPlus bMinus δMinus c k u = 0 from hu,
        map_zero, neg_zero]
    let uA : EdgeState := (1 / 2 : ℂ) • (u - edgeChiralV u)
    let uB : EdgeState := (1 / 2 : ℂ) • (u + edgeChiralV u)
    have huA : uA ∈ kerISubA bPlus δPlus bMinus δMinus c k := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hu hVu), fun n ↦ ?_⟩
      simp only [uA, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, edgeChiralV_apply, siteChiralV_apply]
      simp
    have huB : uB ∈ kerISubB bPlus δPlus bMinus δMinus c k := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hu hVu), fun n ↦ ?_⟩
      simp only [uB, lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, edgeChiralV_apply, siteChiralV_apply]
      simp
    have hsum : uA + uB = u := by
      ext n j; simp only [uA, uB, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [← hsum]; exact Submodule.add_mem_sup huA huB
  · exact sup_le (fun _ hu ↦ ((mem_kerISubA_iff _ _ _ _ _ _ _).mp hu).1)
      (fun _ hu ↦ ((mem_kerISubB_iff _ _ _ _ _ _ _).mp hu).1)

/-- Time reversal $\widehat{T}(k)$ maps `kerISubA` into `kerISubB`. -/
theorem typeITimeRev_mem_kerISubB (bPlus δPlus bMinus δMinus c k : ℝ) {u : EdgeState}
    (hu : u ∈ kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :
    typeITimeRev k u ∈ kerISubB bPlus δPlus bMinus δMinus c (k : ℂ) := by
  rw [mem_kerISubA_iff] at hu
  refine ⟨?_, fun n ↦ ?_⟩
  · change hamI bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) = 0
    rw [hamI_comm_typeITimeRev, show hamI bPlus δPlus bMinus δMinus c (k : ℂ) u = 0 from hu.1]
    ext m j; simp
  · simp [swapSublattice, (hu.2 n).1, (hu.2 n).2.1, (hu.2 n).2.2]

/-- Time reversal $\widehat{T}(k)$ maps `kerISubB` into `kerISubA`. -/
theorem typeITimeRev_mem_kerISubA (bPlus δPlus bMinus δMinus c k : ℝ) {u : EdgeState}
    (hu : u ∈ kerISubB bPlus δPlus bMinus δMinus c (k : ℂ)) :
    typeITimeRev k u ∈ kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) := by
  rw [mem_kerISubB_iff] at hu
  refine ⟨?_, fun n ↦ ?_⟩
  · change hamI bPlus δPlus bMinus δMinus c (k : ℂ) (typeITimeRev k u) = 0
    rw [hamI_comm_typeITimeRev, show hamI bPlus δPlus bMinus δMinus c (k : ℂ) u = 0 from hu.1]
    ext m j; simp
  · simp [swapSublattice, (hu.2 n).1, (hu.2 n).2.1, (hu.2 n).2.2]

/-- Conjugate-linear bijection `kerISubA ≃ kerISubB` induced by $\widehat{T}(k)$. -/
def kerITimeRevEquiv (bPlus δPlus bMinus δMinus c k : ℝ) :
    kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ≃ₛₗ[starRingEnd ℂ]
      kerISubB bPlus δPlus bMinus δMinus c (k : ℂ) where
  toFun u := ⟨typeITimeRev k u.1, typeITimeRev_mem_kerISubB bPlus δPlus bMinus δMinus c k u.2⟩
  invFun v := ⟨typeITimeRev k v.1, typeITimeRev_mem_kerISubA bPlus δPlus bMinus δMinus c k v.2⟩
  left_inv u := Subtype.ext (typeITimeRev_involutive k u.1)
  right_inv v := Subtype.ext (typeITimeRev_involutive k v.1)
  map_add' u v := Subtype.ext (typeITimeRev_add k u.1 v.1)
  map_smul' a u := Subtype.ext (typeITimeRev_smul k a u.1)

/-! ### 2. Transfer matrices $A_1,\dots,A_6$, $\widetilde{A}_1$, $\widetilde{A}_6$, and $P$ -/

/-- Transfer matrix $A_1(b, \varepsilon, k)$. -/
def matA1 (b ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => 0
    | 1, 0 => -(b : ℂ)
    | 1, 1 => -((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k)

/-- Transfer matrix $A_2(b, \varepsilon, k)$. -/
def matA2 (b ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => -((b + ε : ℝ) : ℂ) * Complex.exp (Complex.I * k)
    | 1, 0 => 0
    | 1, 1 => -(b : ℂ)

/-- Transfer matrix $A_3(b, \varepsilon, k)$. -/
def matA3 (b ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k)
    | 0, 1 => 0
    | 1, 0 => -(b : ℂ)
    | 1, 1 => -(b : ℂ)

/-- Transfer matrix $A_4(b, \varepsilon, k)$. -/
def matA4 (b ε : ℝ) (_k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => -(b : ℂ)
    | 1, 0 => 0
    | 1, 1 => -((b + ε : ℝ) : ℂ)

/-- Transfer matrix $A_5(b, \varepsilon, k)$. -/
def matA5 (b ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => 0
    | 1, 0 => -((b + ε : ℝ) : ℂ) * Complex.exp (Complex.I * k)
    | 1, 1 => -(b : ℂ)

/-- Transfer matrix $A_6(b, \varepsilon, k)$. -/
def matA6 (b ε : ℝ) (_k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -((b + ε : ℝ) : ℂ)
    | 0, 1 => -(b : ℂ)
    | 1, 0 => 0
    | 1, 1 => -(b : ℂ)

/-- Interface transfer matrix $\widetilde{A}_1(k)$. -/
def matA1Tilde (bPlus c : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(bPlus : ℂ)
    | 0, 1 => 0
    | 1, 0 => -(bPlus : ℂ)
    | 1, 1 => -(c : ℂ) * Complex.exp (-Complex.I * k)

/-- Interface transfer matrix $\widetilde{A}_6$. -/
def matA6Tilde (bMinus c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => -(c : ℂ)
    | 0, 1 => -(bMinus : ℂ)
    | 1, 0 => 0
    | 1, 1 => -(bMinus : ℂ)

theorem matA1_def (b ε : ℝ) (k : ℂ) : matA1 b ε k = Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => 0
    | 1, 0 => -(b : ℂ)
    | 1, 1 => -((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k) := by
  rw [matA1]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA2_def (b ε : ℝ) (k : ℂ) : matA2 b ε k = Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => -((b + ε : ℝ) : ℂ) * Complex.exp (Complex.I * k)
    | 1, 0 => 0
    | 1, 1 => -(b : ℂ) := by
  rw [matA2]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA3_def (b ε : ℝ) (k : ℂ) : matA3 b ε k = Matrix.of fun
    | 0, 0 => -((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k)
    | 0, 1 => 0
    | 1, 0 => -(b : ℂ)
    | 1, 1 => -(b : ℂ) := by
  rw [matA3]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA4_def (b ε : ℝ) (k : ℂ) : matA4 b ε k = Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => -(b : ℂ)
    | 1, 0 => 0
    | 1, 1 => -((b + ε : ℝ) : ℂ) := by
  rw [matA4]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA5_def (b ε : ℝ) (k : ℂ) : matA5 b ε k = Matrix.of fun
    | 0, 0 => -(b : ℂ)
    | 0, 1 => 0
    | 1, 0 => -((b + ε : ℝ) : ℂ) * Complex.exp (Complex.I * k)
    | 1, 1 => -(b : ℂ) := by
  rw [matA5]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA6_def (b ε : ℝ) (k : ℂ) : matA6 b ε k = Matrix.of fun
    | 0, 0 => -((b + ε : ℝ) : ℂ)
    | 0, 1 => -(b : ℂ)
    | 1, 0 => 0
    | 1, 1 => -(b : ℂ) := by
  rw [matA6]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA1Tilde_def (bPlus c : ℝ) (k : ℂ) : matA1Tilde bPlus c k = Matrix.of fun
    | 0, 0 => -(bPlus : ℂ)
    | 0, 1 => 0
    | 1, 0 => -(bPlus : ℂ)
    | 1, 1 => -(c : ℂ) * Complex.exp (-Complex.I * k) := by
  rw [matA1Tilde]; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem matA6Tilde_def (bMinus c : ℝ) : matA6Tilde bMinus c = Matrix.of fun
    | 0, 0 => -(c : ℂ)
    | 0, 1 => -(bMinus : ℂ)
    | 1, 0 => 0
    | 1, 1 => -(bMinus : ℂ) := by
  rw [matA6Tilde]; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of the transfer matrix `matA1 b ε k`. -/
theorem det_matA1 (b ε : ℝ) (k : ℂ) :
    (matA1 b ε k).det = (b : ℂ) * ((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k) := by
  rw [Matrix.det_fin_two, matA1_def]; simp; ring

/-- Determinant of the transfer matrix `matA2 b ε k`. -/
theorem det_matA2 (b ε : ℝ) (k : ℂ) : (matA2 b ε k).det = (b : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two, matA2_def]; simp; ring

/-- Determinant of the transfer matrix `matA3 b ε k`. -/
theorem det_matA3 (b ε : ℝ) (k : ℂ) :
    (matA3 b ε k).det = (b : ℂ) * ((b + ε : ℝ) : ℂ) * Complex.exp (-Complex.I * k) := by
  rw [Matrix.det_fin_two, matA3_def]; simp; ring

/-- Determinant of the transfer matrix `matA4 b ε k`. -/
theorem det_matA4 (b ε : ℝ) (k : ℂ) :
    (matA4 b ε k).det = (b : ℂ) * ((b + ε : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, matA4_def]; simp; ring

/-- Determinant of the transfer matrix `matA5 b ε k`. -/
theorem det_matA5 (b ε : ℝ) (k : ℂ) : (matA5 b ε k).det = (b : ℂ) ^ 2 := by
  rw [Matrix.det_fin_two, matA5_def]; simp; ring

/-- Determinant of the transfer matrix `matA6 b ε k`. -/
theorem det_matA6 (b ε : ℝ) (k : ℂ) :
    (matA6 b ε k).det = (b : ℂ) * ((b + ε : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, matA6_def]; simp; ring

/-- Determinant of the interface transfer matrix `matA1Tilde bPlus c k`. -/
theorem det_matA1Tilde (bPlus c : ℝ) (k : ℂ) :
    (matA1Tilde bPlus c k).det = (bPlus : ℂ) * (c : ℂ) * Complex.exp (-Complex.I * k) := by
  rw [Matrix.det_fin_two, matA1Tilde_def]; simp; ring

/-- Determinant of the interface transfer matrix `matA6Tilde bMinus c`. -/
theorem det_matA6Tilde (bMinus c : ℝ) :
    (matA6Tilde bMinus c).det = (bMinus : ℂ) * (c : ℂ) := by
  rw [Matrix.det_fin_two, matA6Tilde_def]; simp; ring

/-- Invertibility of `matA1 b ε k` when `b ≠ 0` and `b + ε ≠ 0`. -/
theorem isUnit_det_matA1 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    IsUnit (matA1 b ε k).det := by
  rw [det_matA1]; exact ((Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul
    (Ne.isUnit (Complex.ofReal_ne_zero.mpr hbe))).mul (Ne.isUnit (Complex.exp_ne_zero _))

/-- Invertibility of `matA2 b ε k` when `b ≠ 0`. -/
theorem isUnit_det_matA2 {b : ℝ} (hb : b ≠ 0) (ε : ℝ) (k : ℂ) : IsUnit (matA2 b ε k).det := by
  rw [det_matA2]; exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).pow 2

/-- Invertibility of `matA3 b ε k` when `b ≠ 0` and `b + ε ≠ 0`. -/
theorem isUnit_det_matA3 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    IsUnit (matA3 b ε k).det := by
  rw [det_matA3]; exact ((Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul
    (Ne.isUnit (Complex.ofReal_ne_zero.mpr hbe))).mul (Ne.isUnit (Complex.exp_ne_zero _))

/-- Invertibility of `matA4 b ε k` when `b ≠ 0` and `b + ε ≠ 0`. -/
theorem isUnit_det_matA4 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    IsUnit (matA4 b ε k).det := by
  rw [det_matA4]
  exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul (Ne.isUnit (Complex.ofReal_ne_zero.mpr hbe))

/-- Invertibility of `matA5 b ε k` when `b ≠ 0`. -/
theorem isUnit_det_matA5 {b : ℝ} (hb : b ≠ 0) (ε : ℝ) (k : ℂ) : IsUnit (matA5 b ε k).det := by
  rw [det_matA5]; exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).pow 2

/-- Invertibility of `matA6 b ε k` when `b ≠ 0` and `b + ε ≠ 0`. -/
theorem isUnit_det_matA6 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    IsUnit (matA6 b ε k).det := by
  rw [det_matA6]
  exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul (Ne.isUnit (Complex.ofReal_ne_zero.mpr hbe))

/-- Invertibility of `matA1Tilde bPlus c k` when `bPlus ≠ 0` and `c ≠ 0`. -/
theorem isUnit_det_matA1Tilde {bPlus c : ℝ} (hb : bPlus ≠ 0) (hc : c ≠ 0) (k : ℂ) :
    IsUnit (matA1Tilde bPlus c k).det := by
  rw [det_matA1Tilde]; exact ((Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul
    (Ne.isUnit (Complex.ofReal_ne_zero.mpr hc))).mul (Ne.isUnit (Complex.exp_ne_zero _))

/-- Invertibility of `matA6Tilde bMinus c` when `bMinus ≠ 0` and `c ≠ 0`. -/
theorem isUnit_det_matA6Tilde {bMinus c : ℝ} (hb : bMinus ≠ 0) (hc : c ≠ 0) :
    IsUnit (matA6Tilde bMinus c).det := by
  rw [det_matA6Tilde]
  exact (Ne.isUnit (Complex.ofReal_ne_zero.mpr hb)).mul (Ne.isUnit (Complex.ofReal_ne_zero.mpr hc))

/-- Propagation matrix $P(b, \varepsilon, k) =
-A_6^{-1} A_5 A_4^{-1} A_3 A_2^{-1} A_1$. -/
def propMatI (b ε : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -((matA6 b ε k)⁻¹ * matA5 b ε k * (matA4 b ε k)⁻¹ *
    matA3 b ε k * (matA2 b ε k)⁻¹ * matA1 b ε k)

theorem propMatI_def (b ε : ℝ) (k : ℂ) : propMatI b ε k = -((matA6 b ε k)⁻¹ * matA5 b ε k *
    (matA4 b ε k)⁻¹ * matA3 b ε k * (matA2 b ε k)⁻¹ * matA1 b ε k) := by rw [propMatI]

attribute [irreducible] propMatI

/-- Entry $\alpha(b, \varepsilon, k)$ of $P(b, \varepsilon, k)$. -/
def alphaI (b ε : ℝ) (k : ℂ) : ℂ :=
  let t : ℂ := ((b + ε : ℝ) : ℂ);
  -Complex.exp (Complex.I * k) * (t ^ 2 / (b : ℂ) ^ 2) + 2 * (t / (b : ℂ)) -
    Complex.exp (-Complex.I * k) + Complex.exp (2 * Complex.I * k) -
    4 * Complex.exp (Complex.I * k) * ((b : ℂ) / t) + 4 * ((b : ℂ) ^ 2 / t ^ 2)

/-- Entry $\beta(b, \varepsilon, k)$ of $P(b, \varepsilon, k)$. -/
def betaI (b ε : ℝ) (k : ℂ) : ℂ :=
  let t : ℂ := ((b + ε : ℝ) : ℂ);
  -(t ^ 3 / (b : ℂ) ^ 3) + Complex.exp (-Complex.I * k) * (t ^ 2 / (b : ℂ) ^ 2) +
    Complex.exp (Complex.I * k) * (t / (b : ℂ)) - 3 +
    2 * Complex.exp (-Complex.I * k) * ((b : ℂ) / t)

/-- Entry $\gamma(b, \varepsilon, k)$ of $P(b, \varepsilon, k)$. -/
def gammaI (b ε : ℝ) (k : ℂ) : ℂ :=
  let t : ℂ := ((b + ε : ℝ) : ℂ);
  t ^ 4 / (b : ℂ) ^ 4 - Complex.exp (Complex.I * k) * (t ^ 2 / (b : ℂ) ^ 2) +
    2 * (t / (b : ℂ)) - Complex.exp (-Complex.I * k)

theorem alphaI_def (b ε : ℝ) (k : ℂ) : alphaI b ε k =
    -Complex.exp (Complex.I * k) * (((b + ε : ℝ) : ℂ) ^ 2 / (b : ℂ) ^ 2) +
      2 * (((b + ε : ℝ) : ℂ) / (b : ℂ)) - Complex.exp (-Complex.I * k) +
      Complex.exp (2 * Complex.I * k) -
      4 * Complex.exp (Complex.I * k) * ((b : ℂ) / ((b + ε : ℝ) : ℂ)) +
      4 * ((b : ℂ) ^ 2 / ((b + ε : ℝ) : ℂ) ^ 2) := by rw [alphaI]

theorem betaI_def (b ε : ℝ) (k : ℂ) : betaI b ε k =
    -(((b + ε : ℝ) : ℂ) ^ 3 / (b : ℂ) ^ 3) +
      Complex.exp (-Complex.I * k) * (((b + ε : ℝ) : ℂ) ^ 2 / (b : ℂ) ^ 2) +
      Complex.exp (Complex.I * k) * (((b + ε : ℝ) : ℂ) / (b : ℂ)) - 3 +
      2 * Complex.exp (-Complex.I * k) * ((b : ℂ) / ((b + ε : ℝ) : ℂ)) := by rw [betaI]

theorem gammaI_def (b ε : ℝ) (k : ℂ) : gammaI b ε k =
    ((b + ε : ℝ) : ℂ) ^ 4 / (b : ℂ) ^ 4 -
      Complex.exp (Complex.I * k) * (((b + ε : ℝ) : ℂ) ^ 2 / (b : ℂ) ^ 2) +
      2 * (((b + ε : ℝ) : ℂ) / (b : ℂ)) - Complex.exp (-Complex.I * k) := by rw [gammaI]

private lemma inv_mul_eq_of_mul_eq {A X Y : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det)
    (h : A * Y = X) : A⁻¹ * X = Y := by
  rw [← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private lemma cexp_neg_Ik (k : ℂ) :
    Complex.exp (-Complex.I * k) = (Complex.exp (Complex.I * k))⁻¹ := by
  rw [← Complex.exp_neg]; congr 1; ring

private lemma cexp_two_Ik (k : ℂ) :
    Complex.exp (2 * Complex.I * k) = Complex.exp (Complex.I * k) ^ 2 := by
  rw [sq, ← Complex.exp_add]; congr 1; ring

private lemma matA2_inv_mul_matA1 {b ε : ℝ} (hb : b ≠ 0) (k : ℂ) :
    (matA2 b ε k)⁻¹ * matA1 b ε k =
      let t : ℂ := ((b + ε : ℝ) : ℂ);
      Matrix.of fun
        | 0, 0 => 1 - Complex.exp (Complex.I * k) * (t / (b : ℂ))
        | 0, 1 => -(t ^ 2 / (b : ℂ) ^ 2)
        | 1, 0 => 1
        | 1, 1 => Complex.exp (-Complex.I * k) * (t / (b : ℂ)) := by
  refine inv_mul_eq_of_mul_eq (isUnit_det_matA2 hb ε k) ?_
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matA2_def, matA1_def, Matrix.of_apply,
      cexp_neg_Ik]
    field_simp [hbC, Complex.exp_ne_zero]; ring

private lemma matA4_inv_mul_matA3 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (matA4 b ε k)⁻¹ * matA3 b ε k =
      let t : ℂ := ((b + ε : ℝ) : ℂ);
      Matrix.of fun
        | 0, 0 => Complex.exp (-Complex.I * k) * (t / (b : ℂ)) - (b : ℂ) / t
        | 0, 1 => -((b : ℂ) / t)
        | 1, 0 => (b : ℂ) / t
        | 1, 1 => (b : ℂ) / t := by
  refine inv_mul_eq_of_mul_eq (isUnit_det_matA4 hb hbe k) ?_
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matA4_def, matA3_def, Matrix.of_apply]
    field_simp [hbC, hbeC]; ring

private lemma matA6_inv_mul_matA5 {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (matA6 b ε k)⁻¹ * matA5 b ε k =
      let t : ℂ := ((b + ε : ℝ) : ℂ);
      Matrix.of fun
        | 0, 0 => (b : ℂ) / t - Complex.exp (Complex.I * k)
        | 0, 1 => -((b : ℂ) / t)
        | 1, 0 => Complex.exp (Complex.I * k) * (t / (b : ℂ))
        | 1, 1 => 1 := by
  refine inv_mul_eq_of_mul_eq (isUnit_det_matA6 hb hbe k) ?_
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, matA6_def, matA5_def, Matrix.of_apply]
    field_simp [hbC, hbeC]; ring

/-- Explicit entry formula for $P(b, \varepsilon, k)$. -/
theorem propMatI_eq {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    propMatI b ε k = Matrix.of fun
      | 0, 0 => alphaI b ε k
      | 0, 1 => betaI b ε k
      | 1, 0 => -Complex.exp (Complex.I * k) * betaI b ε k
      | 1, 1 => gammaI b ε k := by
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  have hmul : propMatI b ε k = -(((matA6 b ε k)⁻¹ * matA5 b ε k) *
      ((matA4 b ε k)⁻¹ * matA3 b ε k) * ((matA2 b ε k)⁻¹ * matA1 b ε k)) := by
    rw [propMatI_def]; simp only [Matrix.mul_assoc]
  rw [hmul, matA6_inv_mul_matA5 hb hbe k, matA4_inv_mul_matA3 hb hbe k, matA2_inv_mul_matA1 hb k]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      alphaI_def, betaI_def, gammaI_def, cexp_neg_Ik, cexp_two_Ik]
    field_simp [hbC, hbeC, Complex.exp_ne_zero]; ring

/-- Determinant formula $\det P(b, \varepsilon, k) = e^{-2ik}$ for the propagation matrix. -/
theorem det_propMatI {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (propMatI b ε k).det = Complex.exp (-2 * Complex.I * k) := by
  rw [propMatI_def, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
  simp only [Ring.inverse_eq_inv', det_matA1, det_matA2, det_matA3, det_matA4, det_matA5,
    det_matA6, cexp_neg_Ik]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  field_simp [hbC, hbeC, Complex.exp_ne_zero]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  have h0 : ((2 : ℕ) : ℂ) * (Complex.I * k) + -(Complex.I * k * 2) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

/-- Invertibility of the propagation matrix `propMatI b ε k` when `b ≠ 0` and `b + ε ≠ 0`. -/
theorem isUnit_det_propMatI {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    IsUnit (propMatI b ε k).det := by
  rw [det_propMatI hb hbe k]; exact Ne.isUnit (Complex.exp_ne_zero _)

/-- Explicit trace formula for the propagation matrix $P(b, \varepsilon, k)$. -/
theorem trace_propMatI {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    Matrix.trace (propMatI b ε k) = (2 * (b : ℂ) / ((b + ε : ℝ) : ℂ) +
      ((b + ε : ℝ) / (b : ℂ)) ^ 2 - Complex.exp (Complex.I * k)) ^ 2 -
      2 * Complex.exp (-Complex.I * k) := by
  rw [Matrix.trace_fin_two, propMatI_eq hb hbe k]
  simp only [Matrix.of_apply, alphaI_def, gammaI_def, cexp_neg_Ik, cexp_two_Ik]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
  field_simp [hbC, hbeC, Complex.exp_ne_zero]; ring

end Papers.arxiv_2504_09565

end
