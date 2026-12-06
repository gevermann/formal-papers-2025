module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Auffarth, Jorge Duque Franco, "On
   the Picard number and the extension degree of period matrices of complex tori",
   arXiv:2503.21642, https://arxiv.org/abs/2503.21642, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108097. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PeriodMatrix
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Inv
public import Papers.arxiv_2503_21642.PeriodExtension

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Picard Number via Period-Matrix Linear Maps and Extension-Degree Lower Bounds

Period-matrix linear-map characterization of `NS_ℚ(X)` and `ρ(X)`, block matrices with a `g = 3`
index witness, the `g = 2` formula, and pair-subspace / period-degree lower bounds
(`arXiv:2503.21642`), under standard Lean axioms.

## Main declarations
- Sec 1: `UpperPairs`, `card_upperPairs`, `periodNeronSeveriMap`, `kerPeriodNeronSeveriMapEquiv`,
  `picardNumber_eq_finrank_ker_periodNeronSeveriMap`,
  `picardNumber_add_finrank_range_periodNeronSeveriMap`, `picardNumber_eq_sub_finrank_range`.
- Sec 2: `periodNSBlockB`, `periodNSBlockC`, `periodNSBlockC_eq_det_submatrix`,
  `periodNeronSeveriMap_eq_blocks`, `remark_2_1_blockB_discrepancy`.
- Sec 3: `upperPairTwo`, `eq_upperPairTwo`, `periodNeronSeveriMap_dim_two_apply`,
  `picardNumber_dim_two_eq`.
- Sec 4: `periodPairGeneratorSet`, `periodPairSubspace`, `periodPairDim`,
  `finrank_range_periodNeronSeveriMap_le`, `two_mul_sq_sub_le_picardNumber_add_sum_periodPairDim`,
  `picardNumber_ge_sub_sum_periodPairDim`, `periodPairDim_le_of_periodDegree_eq`,
  `periodPairDim_enat_le_periodDegree`, `picardNumber_rat_ge_of_periodDegree_eq_nat`,
  `picardNumber_ereal_ge`.

## Source correspondence & errata
- `arXiv:2503.21642` (`s2.tex`): Proposition 2.1 (`3-43`),
  blocks & erratum witness (`45-79`, `s2.tex:60-66` uses overlapping `i < i_0`, `i_0 < j` for
  `g ≥ 3`; disjoint ones are `j = i_0`, `i = i_0`), `g = 2` (`81-88`),
  Proposition 2.3 / Equation (2) (`142-165`).
-/

public section
noncomputable section

universe u

namespace Papers.arxiv_2503_21642

open PaperLib.AlgebraicGeometry PaperLib.AlgebraicGeometry.ComplexTorus Function
open scoped Matrix TensorProduct

/-! ### 1. Period-matrix linear map and Picard rank formula (`Proposition 2.1`, `s2.tex:3-43`) -/

/-- Strictly upper-triangular index pairs `{(i, j) ∈ Fin g × Fin g | i < j}`. -/
abbrev UpperPairs (g : ℕ) : Type := { p : Fin g × Fin g // p.1 < p.2 }

private def finProdEquivUpperPairs (g : ℕ) :
    Fin g ⊕ (UpperPairs g ⊕ UpperPairs g) ≃ Fin g × Fin g where
  toFun := Sum.elim (fun i ↦ (i, i)) (Sum.elim Subtype.val fun p ↦ (p.1.2, p.1.1))
  invFun pq := if h₁ : pq.1 < pq.2 then Sum.inr (Sum.inl ⟨pq, h₁⟩)
    else if h₂ : pq.2 < pq.1 then Sum.inr (Sum.inr ⟨(pq.2, pq.1), h₂⟩) else Sum.inl pq.1
  left_inv := by rintro (i | (p | p)) <;> [simp; simp [p.2]; simp [p.2, asymm p.2]]
  right_inv := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i j with h | rfl | h <;> [simp [h]; simp; simp [h, asymm h]]

/-- The cardinality of `UpperPairs g` is `g * (g - 1) / 2`. -/
theorem card_upperPairs (g : ℕ) : Fintype.card (UpperPairs g) = g * (g - 1) / 2 := by
  have h := Fintype.card_congr (finProdEquivUpperPairs g)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [show g * (g - 1) = g * g - g by rw [Nat.mul_sub_left_distrib, mul_one]]; omega

private lemma qsmul_complex (q : ℚ) (z : ℂ) : q • z = (q : ℂ) * z := by
  rw [Algebra.smul_def, eq_ratCast]

/-- The `ℚ`-linear map `T : ℚ^{g(g-1)/2} × M_g(ℚ) × ℚ^{g(g-1)/2} → ℂ^{g(g-1)/2}` sending
`(a, b, c)` to the strictly upper-triangular entries of `A - B τ + τᵀ Bᵀ + τᵀ C τ`. -/
def periodNeronSeveriMap {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    ((UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ)) →ₗ[ℚ]
      (UpperPairs g → ℂ) where
  toFun abc p := (abc.1 p : ℂ) +
    ∑ k : Fin g, ((abc.2.1 p.1.2 k : ℂ) * τ k p.1.1 - (abc.2.1 p.1.1 k : ℂ) * τ k p.1.2) +
    ∑ r : UpperPairs g,
      (abc.2.2 r : ℂ) * (τ r.1.2 p.1.2 * τ r.1.1 p.1.1 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1)
  map_add' _ _ := funext fun _ ↦ by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Rat.cast_add, add_mul,
      sub_eq_add_neg, neg_add, Finset.sum_add_distrib]; abel
  map_smul' q _ := funext fun _ ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply,
      qsmul_complex, smul_eq_mul, Rat.cast_mul, mul_add, mul_sub, Finset.mul_sum, mul_assoc]
theorem periodNeronSeveriMap_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    ⇑(periodNeronSeveriMap τ) = fun abc p ↦ (abc.1 p : ℂ) +
      ∑ k : Fin g, ((abc.2.1 p.1.2 k : ℂ) * τ k p.1.1 - (abc.2.1 p.1.1 k : ℂ) * τ k p.1.2) +
      ∑ r : UpperPairs g, (abc.2.2 r : ℂ) *
        (τ r.1.2 p.1.2 * τ r.1.1 p.1.1 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1) := by rfl
@[simp, grind =] theorem periodNeronSeveriMap_apply {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : UpperPairs g → ℚ) (b : Matrix (Fin g) (Fin g) ℚ) (c : UpperPairs g → ℚ)
    (p : UpperPairs g) : periodNeronSeveriMap τ (a, b, c) p = (a p : ℂ) +
      ∑ k : Fin g, ((b p.1.2 k : ℂ) * τ k p.1.1 - (b p.1.1 k : ℂ) * τ k p.1.2) +
      ∑ r : UpperPairs g, (c r : ℂ) *
        (τ r.1.2 p.1.2 * τ r.1.1 p.1.1 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1) := by rfl

private def skewUpper {g : ℕ} (u : UpperPairs g → ℚ) : Matrix (Fin g) (Fin g) ℚ :=
  Matrix.of fun i j ↦
    if h₁ : i < j then u ⟨(i, j), h₁⟩ else if h₂ : j < i then -u ⟨(j, i), h₂⟩ else 0
private lemma skewUpper_skew {g : ℕ} (u : UpperPairs g → ℚ) :
    ((skewUpper u).map (Rat.cast : ℚ → ℝ))ᵀ = -(skewUpper u).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, ← Rat.cast_neg]
  exact congrArg (Rat.cast : ℚ → ℝ) <| by
    rcases lt_trichotomy i j with h | rfl | h <;>
      [simp [skewUpper, h, asymm h]; simp [skewUpper]; simp [skewUpper, h, asymm h]]
private abbrev r2c {g : ℕ} (R : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  Complex.ofRealHom.mapMatrix R
private abbrev cmat {g : ℕ} (S C : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  Matrix.of fun i j ↦ ⟨S i j, C i j⟩
private lemma reMatrix_mul {g : ℕ} (M N : Matrix (Fin g) (Fin g) ℂ) :
    reMatrix (M * N) = reMatrix M * reMatrix N - imMatrix M * imMatrix N := Matrix.ext fun _ _ ↦ by
  simp [reMatrix_apply, imMatrix_apply, Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]
private lemma imMatrix_mul {g : ℕ} (M N : Matrix (Fin g) (Fin g) ℂ) :
    imMatrix (M * N) = reMatrix M * imMatrix N + imMatrix M * reMatrix N := Matrix.ext fun _ _ ↦ by
  simp [reMatrix_apply, imMatrix_apply, Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]
private lemma isUnit_im_t {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMatrix τ) :
    IsUnit (imMatrix τ)ᵀ.det := by
  rw [Matrix.det_transpose, isUnit_iff_ne_zero]; exact (isPeriodMatrix_iff τ).mp hτ
private def riemannW {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (A B C : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  r2c A - r2c B * τ + τᵀ * r2c Bᵀ + τᵀ * r2c C * τ
private lemma riemannW_entry {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : UpperPairs g → ℚ)
    (b : Matrix (Fin g) (Fin g) ℚ) (c : UpperPairs g → ℚ) (p : UpperPairs g) :
    riemannW τ ((skewUpper a).map Rat.cast) (b.map Rat.cast) ((skewUpper c).map Rat.cast)
      p.1.1 p.1.2 = periodNeronSeveriMap τ (a, b, c) p := by
  let f : Fin g × Fin g → ℂ := fun x ↦ ((skewUpper c x.1 x.2 : ℚ) : ℂ) * (τ x.1 p.1.1 * τ x.2 p.1.2)
  have hm : (τᵀ * r2c ((skewUpper c).map Rat.cast) * τ) p.1.1 p.1.2 = ∑ x, f x := by
    rw [Fintype.sum_prod_type, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [f]; ring
  have hC : (τᵀ * r2c ((skewUpper c).map Rat.cast) * τ) p.1.1 p.1.2 = ∑ r : UpperPairs g,
      (c r : ℂ) * (τ r.1.2 p.1.2 * τ r.1.1 p.1.1 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1) := by
    rw [hm, ← (finProdEquivUpperPairs g).sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun x _ ↦ by simp [f, finProdEquivUpperPairs, skewUpper]), zero_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp [f, finProdEquivUpperPairs, skewUpper, r.2, asymm r.2]; ring
  have hB2 : (τᵀ * r2c (b.map (Rat.cast : ℚ → ℝ))ᵀ) p.1.1 p.1.2 =
      ∑ k : Fin g, (b p.1.2 k : ℂ) * τ k p.1.1 := by simp [Matrix.mul_apply, mul_comm]
  rw [riemannW, Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, hB2, hC,
    periodNeronSeveriMap_apply, Finset.sum_sub_distrib]
  simp [skewUpper, p.2, Matrix.mul_apply]; abel
private lemma riemannW_eq_zero_iff_symm {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (hτ : IsPeriodMatrix τ) {A B C : Matrix (Fin g) (Fin g) ℝ} (hC : Cᵀ = -C) :
    riemannW τ A B C = 0 ↔ let S := (imMatrix τ)ᵀ⁻¹ * (B - (reMatrix τ)ᵀ * C)
      Sᵀ = S ∧ A = imMatrix (τᵀ * cmat S C * τ.map star) := by
  let S := (imMatrix τ)ᵀ⁻¹ * (B - (reMatrix τ)ᵀ * C)
  have hB1 : B = (reMatrix τ)ᵀ * C + (imMatrix τ)ᵀ * S :=
    eq_add_of_sub_eq' (Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_im_t hτ)).symm
  have hB2 : Bᵀ = -C * reMatrix τ + Sᵀ * imMatrix τ := by
    simpa only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hC,
      Matrix.neg_mul] using congrArg Matrix.transpose hB1
  have hrR (R : Matrix (Fin g) (Fin g) ℝ) : reMatrix (r2c R) = R := Matrix.ext fun _ _ ↦ rfl
  have hiR (R : Matrix (Fin g) (Fin g) ℝ) : imMatrix (r2c R) = 0 := Matrix.ext fun _ _ ↦ rfl
  have h1 : reMatrix (τ.map star) = reMatrix τ := rfl
  have h2 : imMatrix (τ.map star) = -imMatrix τ := Matrix.ext fun _ _ ↦ rfl
  have hM : imMatrix (τᵀ * cmat S C * τ.map star) = ((reMatrix τ)ᵀ * C + (imMatrix τ)ᵀ * S) *
      reMatrix τ - ((reMatrix τ)ᵀ * S - (imMatrix τ)ᵀ * C) * imMatrix τ := by
    have hre : reMatrix (cmat S C) = S := rfl; have him : imMatrix (cmat S C) = C := rfl
    simp only [imMatrix_mul, reMatrix_mul, hre, him, reMatrix_transpose, imMatrix_transpose, h1, h2,
      Matrix.mul_neg]; abel
  have hreW : reMatrix (riemannW τ A B C) =
      A - imMatrix (τᵀ * cmat S C * τ.map star) + (reMatrix τ)ᵀ * (Sᵀ - S) * imMatrix τ := by
    change reMatrix (r2c A - r2c B * τ + τᵀ * r2c Bᵀ + τᵀ * r2c C * τ) = _
    simp only [show ∀ P Q : Matrix (Fin g) (Fin g) ℂ, reMatrix (P + Q) = reMatrix P + reMatrix Q
      from fun _ _ ↦ rfl, show ∀ P Q : Matrix (Fin g) (Fin g) ℂ, reMatrix (P - Q) =
      reMatrix P - reMatrix Q from fun _ _ ↦ rfl, reMatrix_mul, imMatrix_mul, hrR, hiR,
      reMatrix_transpose, imMatrix_transpose, Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_add,
      hM]
    nth_rw 1 [hB1]; rw [hB2]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]; noncomm_ring
  have himW : imMatrix (riemannW τ A B C) = (imMatrix τ)ᵀ * (Sᵀ - S) * imMatrix τ := by
    change imMatrix (r2c A - r2c B * τ + τᵀ * r2c Bᵀ + τᵀ * r2c C * τ) = _
    simp only [show ∀ P Q : Matrix (Fin g) (Fin g) ℂ, imMatrix (P + Q) = imMatrix P + imMatrix Q
      from fun _ _ ↦ rfl, show ∀ P Q : Matrix (Fin g) (Fin g) ℂ, imMatrix (P - Q) =
      imMatrix P - imMatrix Q from fun _ _ ↦ rfl, imMatrix_mul, reMatrix_mul, hrR, hiR,
      reMatrix_transpose, imMatrix_transpose, Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_add,
      add_zero, zero_sub]
    nth_rw 1 [hB1]; rw [hB2]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]; noncomm_ring
  have hcancel : (imMatrix τ)ᵀ * (Sᵀ - S) * imMatrix τ = 0 ↔ Sᵀ = S :=
    ⟨fun h0 ↦ sub_eq_zero.mp <| by
      have h1 := congrArg (fun X ↦ (imMatrix τ)ᵀ⁻¹ * X * (imMatrix τ)⁻¹) h0
      rwa [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_im_t hτ), Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((isPeriodMatrix_iff τ).mp hτ)),
        Matrix.mul_one] at h1, fun hs ↦ by rw [hs, sub_self, Matrix.mul_zero, Matrix.zero_mul]⟩
  have hz : riemannW τ A B C = 0 ↔
      reMatrix (riemannW τ A B C) = 0 ∧ imMatrix (riemannW τ A B C) = 0 :=
    ⟨fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ Matrix.ext fun i j ↦
      Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)⟩
  rw [hz, hreW, himW, hcancel]
  exact ⟨fun ⟨hr, hs⟩ ↦ ⟨hs, sub_eq_zero.mp (by simpa [hs] using hr)⟩, fun ⟨hs, ha⟩ ↦ by
    rw [hs, ha, sub_self, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]; exact ⟨rfl, rfl⟩⟩
private lemma riemannW_eq_zero_of_ker {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMatrix τ)
    {x : (UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ)}
    (hx : x ∈ LinearMap.ker (periodNeronSeveriMap τ)) :
    let S := (imMatrix τ)ᵀ⁻¹ * (x.2.1.map Rat.cast - (reMatrix τ)ᵀ * (skewUpper x.2.2).map Rat.cast)
    Sᵀ = S ∧ (skewUpper x.1).map (Rat.cast : ℚ → ℝ) =
      imMatrix (τᵀ * cmat S ((skewUpper x.2.2).map Rat.cast) * τ.map star) := by
  let W := riemannW τ ((skewUpper x.1).map Rat.cast) (x.2.1.map Rat.cast)
    ((skewUpper x.2.2).map Rat.cast)
  have htr (M : Matrix (Fin g) (Fin g) ℝ) : (r2c M)ᵀ = r2c Mᵀ := rfl
  have hskew : Wᵀ = -W := by simp only [W, riemannW, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, htr, skewUpper_skew, map_neg, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hmem : ∀ p, periodNeronSeveriMap τ x p = 0 := congrFun (LinearMap.mem_ker.mp hx)
  have hW : W = 0 := Matrix.ext fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (riemannW_entry τ x.1 x.2.1 x.2.2 ⟨(i, j), hij⟩).trans (hmem ⟨(i, j), hij⟩)
    · have hii : W i i = -W i i := congrFun (congrFun hskew i) i
      rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero] at hii; exact hii.resolve_left two_ne_zero
    · have hij : W j i = -W i j := congrFun (congrFun hskew i) j
      rw [show W j i = _ from (riemannW_entry τ x.1 x.2.1 x.2.2 ⟨(j, i), hji⟩).trans
        (hmem ⟨(j, i), hji⟩)] at hij; exact neg_eq_zero.mp hij.symm
  exact (riemannW_eq_zero_iff_symm τ hτ (skewUpper_skew _)).mp hW
private lemma herm_matrix_im_eq {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (v : Module.Basis (Fin g) ℂ X.space) (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice)
    (hinr : ∀ i, (b (Sum.inr i) : X.space) = v i)
    (hinl : ∀ j, (b (Sum.inl j) : X.space) = ∑ k : Fin g, τ k j • v k) (H : HermitianForm X.space) :
    let M : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j ↦ H (v i) (v j)
    reMatrix Mᵀ = reMatrix M ∧
      (∀ i j, (H (b (Sum.inr i) : X.space) (b (Sum.inr j) : X.space)).im = imMatrix M i j) ∧
      (∀ i j, (H (b (Sum.inl i) : X.space) (b (Sum.inr j) : X.space)).im =
        (reMatrix τᵀ * imMatrix M + imMatrix τᵀ * reMatrix M) i j) ∧
      (∀ i j, (H (b (Sum.inl i) : X.space) (b (Sum.inl j) : X.space)).im =
        imMatrix (τᵀ * M * τ.map star) i j) := by
  intro M; refine ⟨Matrix.ext fun i j ↦ H.re_symm (v i) (v j), fun i j ↦ by
    rw [hinr i, hinr j]; rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hinl i, hinr j, H.map_sum_left, Complex.im_sum]; simp only [Matrix.add_apply,
      Matrix.mul_apply, reMatrix_transpose, imMatrix_transpose, Matrix.transpose_apply,
      reMatrix_apply, imMatrix_apply, M, Matrix.of_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [H.map_smul_left, Complex.mul_im]
  · rw [hinl i, hinl j, H.map_sum_left, Complex.im_sum]; simp_rw [H.map_smul_left,
      H.map_sum_right, Finset.mul_sum, Complex.im_sum, H.map_smul_right]; rw [Finset.sum_comm]
    simp only [imMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, M,
      Matrix.of_apply, Finset.sum_mul, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ congrArg Complex.im (by ring)
private noncomputable def ratNSChoice {X : ComplexTorus.{u}} (H : X.ratNeronSeveriSubmodule)
    (s t : X.lattice) : ℚ := (H.2 s.1 s.2 t.1 t.2).choose
private lemma cast_ratNSChoice {X : ComplexTorus.{u}} (H : X.ratNeronSeveriSubmodule)
    (s t : X.lattice) : (ratNSChoice H s t : ℝ) = (H.1 s.1 t.1).im :=
  (H.2 s.1 s.2 t.1 t.2).choose_spec.symm
private def ratNSTup {X : ComplexTorus.{u}} {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice) (H : X.ratNeronSeveriSubmodule) :
    (UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ) :=
  (fun p ↦ ratNSChoice H (b (Sum.inl p.1.1)) (b (Sum.inl p.1.2)),
   Matrix.of (fun i j ↦ ratNSChoice H (b (Sum.inl i)) (b (Sum.inr j))),
   fun p ↦ ratNSChoice H (b (Sum.inr p.1.1)) (b (Sum.inr p.1.2)))
private lemma skewUpper_ratNSChoice {X : ComplexTorus.{u}} {g : ℕ}
    (H : X.ratNeronSeveriSubmodule) (f : Fin g → X.lattice) :
    ((skewUpper (fun p : UpperPairs g ↦ ratNSChoice H (f p.1.1) (f p.1.2))).map
      (Rat.cast : ℚ → ℝ)) = Matrix.of fun i j ↦ (H.1 (f i).1 (f j).1).im := by
  ext i j; rw [Matrix.map_apply, skewUpper, Matrix.of_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceDIte, cast_ratNSChoice]
  · simp only [lt_irrefl, ↓reduceDIte, Rat.cast_zero, H.1.im_self]
  · simp only [h, asymm h, ↓reduceDIte, Rat.cast_neg, cast_ratNSChoice]; rw [H.1.im_symm, neg_neg]
private def kerMatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (x : (UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ)) :
    Matrix (Fin g) (Fin g) ℂ :=
  cmat ((imMatrix τ)ᵀ⁻¹ * (x.2.1.map Rat.cast - (reMatrix τ)ᵀ * (skewUpper x.2.2).map Rat.cast))
    ((skewUpper x.2.2).map Rat.cast)
private lemma kerMatrix_herm {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMatrix τ)
    {x : (UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ)}
    (hx : x ∈ LinearMap.ker (periodNeronSeveriMap τ)) (i j : Fin g) :
    kerMatrix τ x j i = star (kerMatrix τ x i j) :=
  Complex.ext (congrFun (congrFun (riemannW_eq_zero_of_ker hτ hx).1 i) j)
    (by simpa [kerMatrix] using congrFun (congrFun (skewUpper_skew x.2.2) i) j)
private lemma kerMatrix_im_basis {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (v : Module.Basis (Fin g) ℂ X.space) (b : Module.Basis (Fin g ⊕ Fin g) ℤ X.lattice)
    (hinr : ∀ i, (b (Sum.inr i) : X.space) = v i)
    (hinl : ∀ j, (b (Sum.inl j) : X.space) = ∑ k : Fin g, τ k j • v k)
    (hτ : IsPeriodMatrix τ) (x : LinearMap.ker (periodNeronSeveriMap τ)) :
    let H := HermitianForm.ofMatrix v (kerMatrix τ x.1) (kerMatrix_herm hτ x.2)
    (∀ i j, (H (b (Sum.inl i) : X.space) (b (Sum.inl j) : X.space)).im =
      ((skewUpper x.1.1).map (Rat.cast : ℚ → ℝ)) i j) ∧
    (∀ i j, (H (b (Sum.inl i) : X.space) (b (Sum.inr j) : X.space)).im = (x.1.2.1 i j : ℝ)) ∧
    (∀ i j, (H (b (Sum.inr i) : X.space) (b (Sum.inr j) : X.space)).im =
      ((skewUpper x.1.2.2).map (Rat.cast : ℚ → ℝ)) i j) := by
  intro H; have ⟨_, hCC, hBB, hAA⟩ := herm_matrix_im_eq v b hinr hinl H
  have hM : (Matrix.of fun i j ↦ H (v i) (v j)) = kerMatrix τ x.1 :=
    Matrix.ext fun i j ↦ HermitianForm.ofMatrix_basis v _ (kerMatrix_herm hτ x.2) i j
  have ⟨_, hA⟩ := riemannW_eq_zero_of_ker hτ x.2
  have hB : x.1.2.1.map (Rat.cast : ℚ → ℝ) = reMatrix τᵀ * imMatrix (kerMatrix τ x.1) +
      imMatrix τᵀ * reMatrix (kerMatrix τ x.1) := by
    rw [reMatrix_transpose, imMatrix_transpose]
    exact eq_add_of_sub_eq' (Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_im_t hτ)).symm
  exact ⟨fun i j ↦ (hAA i j).trans (by rw [hM]; exact congrFun (congrFun hA.symm i) j),
    fun i j ↦ by have h := hBB i j; rwa [hM, ← hB] at h,
    fun i j ↦ by have h := hCC i j; rwa [hM] at h⟩

/-- The `ℚ`-linear isomorphism `ker(periodNeronSeveriMap τ) ≃ₗ[ℚ] X.RatNeronSeveri`. -/
def kerPeriodNeronSeveriMapEquiv {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : X.HasPeriodMatrix g τ) : LinearMap.ker (periodNeronSeveriMap τ) ≃ₗ[ℚ] X.RatNeronSeveri :=
  let v := hτ.choose; let b := hτ.choose_spec.choose
  let hinr := hτ.choose_spec.choose_spec.1; let hinl := hτ.choose_spec.choose_spec.2
  let hper : IsPeriodMatrix τ := hτ.isPeriodMatrix
  let hHK (H : X.ratNeronSeveriSubmodule) :
      kerMatrix τ (ratNSTup b H) = Matrix.of (fun i j ↦ H.1 (v i) (v j)) ∧
        ratNSTup b H ∈ LinearMap.ker (periodNeronSeveriMap τ) := by
    obtain ⟨hS, hCC, hBB, hAA⟩ := herm_matrix_im_eq v b hinr hinl H.1
    let M : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j ↦ H.1 (v i) (v j)
    let A := (skewUpper (ratNSTup b H).1).map (Rat.cast : ℚ → ℝ)
    let B := (ratNSTup b H).2.1.map (Rat.cast : ℚ → ℝ)
    let C' := (skewUpper (ratNSTup b H).2.2).map (Rat.cast : ℚ → ℝ)
    have hA : A = imMatrix (τᵀ * M * τ.map star) :=
      (skewUpper_ratNSChoice H (fun i ↦ b (Sum.inl i))).trans (Matrix.ext hAA)
    have hC : C' = imMatrix M :=
      (skewUpper_ratNSChoice H (fun i ↦ b (Sum.inr i))).trans (Matrix.ext hCC)
    have hB : B = (reMatrix τ)ᵀ * imMatrix M + (imMatrix τ)ᵀ * reMatrix M := Matrix.ext fun i j ↦ by
      simpa [B, ratNSTup, cast_ratNSChoice, reMatrix_transpose, imMatrix_transpose] using hBB i j
    have hS_eq : reMatrix M = (imMatrix τ)ᵀ⁻¹ * (B - (reMatrix τ)ᵀ * C') := by
      rw [show B - (reMatrix τ)ᵀ * C' = (imMatrix τ)ᵀ * reMatrix M by rw [hB, hC]; abel,
        ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_im_t hper), Matrix.one_mul]
    have hKM : kerMatrix τ (ratNSTup b H) = M := Matrix.ext fun i j ↦
      Complex.ext (congrFun (congrFun hS_eq i) j).symm (congrFun (congrFun hC i) j)
    refine ⟨hKM, LinearMap.mem_ker.mpr <| funext fun p ↦ ?_⟩
    have hW0 : riemannW τ A B C' = 0 := (riemannW_eq_zero_iff_symm τ hper (skewUpper_skew _)).mpr
      ⟨by rwa [← hS_eq], by
        change A = imMatrix (τᵀ * kerMatrix τ (ratNSTup b H) * τ.map star); rw [hKM, hA]⟩
    exact (riemannW_entry τ _ _ _ p).symm.trans (congrFun (congrFun hW0 p.1.1) p.1.2)
  let kerToRatNS (x : LinearMap.ker (periodNeronSeveriMap τ)) : X.ratNeronSeveriSubmodule := by
    let H := HermitianForm.ofMatrix v (kerMatrix τ x.1) (kerMatrix_herm hper x.2)
    refine ⟨H, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    have ⟨hAA, hBB, hCC⟩ := kerMatrix_im_basis v b hinr hinl hper x
    have hb : ∀ s t : Fin g ⊕ Fin g, ∃ q : ℚ, (H (b s : X.space) (b t : X.space)).im = (q : ℝ)
      | Sum.inl i, Sum.inl j => ⟨skewUpper x.1.1 i j, hAA i j⟩
      | Sum.inl i, Sum.inr j => ⟨x.1.2.1 i j, hBB i j⟩
      | Sum.inr i, Sum.inl j => ⟨-x.1.2.1 j i, by rw [H.im_symm, hBB j i, Rat.cast_neg]⟩
      | Sum.inr i, Sum.inr j => ⟨skewUpper x.1.2.2 i j, hCC i j⟩
    let u₁' : X.lattice := ⟨u₁, hu₁⟩; let u₂' : X.lattice := ⟨u₂, hu₂⟩
    refine ⟨∑ s, ∑ t, b.repr u₁' s * b.repr u₂' t * (hb s t).choose, ?_⟩
    have hexp (z : X.lattice) : (z : X.space) = ∑ s, (b.repr z s : ℤ) • (b s : X.space) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg (Subtype.val : X.lattice → X.space) (b.sum_repr z).symm
    change (H u₁'.1 u₂'.1).im = _
    rw [hexp u₁', hexp u₂', H.map_sum_left, Complex.im_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [H.map_zsmul_left, H.map_sum_right, Finset.mul_sum, Complex.im_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [H.map_zsmul_right, Rat.cast_mul, Rat.cast_mul, ← (hb s t).choose_spec]
    simp only [← Complex.ofReal_intCast, Complex.im_ofReal_mul]; push_cast; ring
  let hadd H₁ H₂ s t : ratNSChoice (H₁ + H₂) s t = ratNSChoice H₁ s t + ratNSChoice H₂ s t :=
    Rat.cast_injective (α := ℝ) <| by simp only [Rat.cast_add, cast_ratNSChoice]; rfl
  let hsmul (q : ℚ) H s t : ratNSChoice (q • H) s t = q * ratNSChoice H s t :=
    Rat.cast_injective (α := ℝ) <| by
      rw [Rat.cast_mul, cast_ratNSChoice, cast_ratNSChoice]; change ((q • H.1) s.1 t.1).im = _
      rw [HermitianForm.rat_smul_apply, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul]
  let e : X.ratNeronSeveriSubmodule ≃ₗ[ℚ] LinearMap.ker (periodNeronSeveriMap τ) :=
    { toFun H := ⟨ratNSTup b H, (hHK H).2⟩, invFun := kerToRatNS
      left_inv H := Subtype.ext <| HermitianForm.ext_im fun w₁ w₂ ↦ by
        rw [(kerToRatNS _).1.basis_repr_eq v w₁ w₂, H.1.basis_repr_eq v w₁ w₂]
        exact congrArg Complex.im <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg _ <| (HermitianForm.ofMatrix_basis v _ (kerMatrix_herm hper (hHK H).2) i j).trans
            (congrFun (congrFun (hHK H).1 i) j)
      right_inv x := Subtype.ext <| by
        have ⟨hAA, hBB, hCC⟩ := kerMatrix_im_basis v b hinr hinl hper x
        ext p <;> apply Rat.cast_injective (α := ℝ) <;> dsimp [ratNSTup] <;> rw [cast_ratNSChoice]
        · exact (hAA p.1.1 p.1.2).trans (by simp [skewUpper, p.2])
        · exact hBB _ _
        · exact (hCC p.1.1 p.1.2).trans (by simp [skewUpper, p.2])
      map_add' H₁ H₂ := Subtype.ext <| Prod.ext (funext fun _ ↦ hadd H₁ H₂ _ _)
        (Prod.ext (Matrix.ext fun _ _ ↦ hadd H₁ H₂ _ _) (funext fun _ ↦ hadd H₁ H₂ _ _))
      map_smul' q H := Subtype.ext <| Prod.ext (funext fun _ ↦ hsmul q H _ _)
        (Prod.ext (Matrix.ext fun _ _ ↦ hsmul q H _ _) (funext fun _ ↦ hsmul q H _ _)) }
  e.symm.trans (ratNeronSeveriEquiv X).symm

/-- `X.picardNumber = finrank ℚ (ker (periodNeronSeveriMap τ))`. -/
theorem picardNumber_eq_finrank_ker_periodNeronSeveriMap {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) :
    X.picardNumber = Module.finrank ℚ (LinearMap.ker (periodNeronSeveriMap τ)) := by
  rw [← finrank_ratNeronSeveri, (kerPeriodNeronSeveriMapEquiv hτ).finrank_eq]

/-- Rank-nullity identity `X.picardNumber + finrank ℚ (range (periodNeronSeveriMap τ)) =
2 * g ^ 2 - g`. -/
theorem picardNumber_add_finrank_range_periodNeronSeveriMap {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) :
    X.picardNumber + Module.finrank ℚ (LinearMap.range (periodNeronSeveriMap τ)) =
      2 * g ^ 2 - g := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (periodNeronSeveriMap τ)
  have hdom : Module.finrank ℚ
      ((UpperPairs g → ℚ) × Matrix (Fin g) (Fin g) ℚ × (UpperPairs g → ℚ)) = 2 * g ^ 2 - g := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_matrix,
      Module.finrank_self, mul_one, card_upperPairs, Fintype.card_fin]
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self g).two_dvd
    have : g * (g - 1) = g * g - g := by rw [Nat.mul_sub_left_distrib, mul_one]
    have : g ≤ g * g := Nat.le_mul_self g; rw [sq]; omega
  rw [picardNumber_eq_finrank_ker_periodNeronSeveriMap hτ, add_comm, hrn, hdom]

/-- For a complex torus `X` with period matrix `τ`,
`X.picardNumber = 2 * g ^ 2 - g - finrank ℚ (range (periodNeronSeveriMap τ))`. -/
theorem picardNumber_eq_sub_finrank_range {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) :
    X.picardNumber =
      2 * g ^ 2 - g - Module.finrank ℚ (LinearMap.range (periodNeronSeveriMap τ)) := by
  have := picardNumber_add_finrank_range_periodNeronSeveriMap hτ; omega

/-! ### 2. Block-matrix representation and `g = 3` discrepancy witness (`s2.tex:45-79`) -/

/-- Repaired `B`-block matrix `ℬ` with disjoint conditions `p.1.2 = q.1` and `p.1.1 = q.1`. -/
def periodNSBlockB {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (UpperPairs g) (Fin g × Fin g) ℂ :=
  Matrix.of fun p q ↦ if p.1.2 = q.1 then τ q.2 p.1.1 else if p.1.1 = q.1 then -τ q.2 p.1.2 else 0
theorem periodNSBlockB_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : periodNSBlockB τ =
    Matrix.of fun p q ↦
      if p.1.2 = q.1 then τ q.2 p.1.1 else if p.1.1 = q.1 then -τ q.2 p.1.2 else 0 := by rfl
@[simp, grind =] theorem periodNSBlockB_apply {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : UpperPairs g) (q : Fin g × Fin g) : periodNSBlockB τ p q =
      if p.1.2 = q.1 then τ q.2 p.1.1 else if p.1.1 = q.1 then -τ q.2 p.1.2 else 0 := by rfl

/-- The `C`-block matrix `𝒞` with `(p, r)` entry `τ r.1.1 p.1.1 * τ r.1.2 p.1.2 - ...`. -/
def periodNSBlockC {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (UpperPairs g) (UpperPairs g) ℂ :=
  Matrix.of fun p r ↦ τ r.1.1 p.1.1 * τ r.1.2 p.1.2 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1
theorem periodNSBlockC_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) : periodNSBlockC τ =
    Matrix.of fun p r ↦ τ r.1.1 p.1.1 * τ r.1.2 p.1.2 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1 := by rfl
@[simp, grind =] theorem periodNSBlockC_apply {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (p r : UpperPairs g) : periodNSBlockC τ p r =
      τ r.1.1 p.1.1 * τ r.1.2 p.1.2 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1 := by rfl

/-- Each entry of `periodNSBlockC τ` equals the `2 × 2` submatrix determinant `(r, p)`. -/
theorem periodNSBlockC_eq_det_submatrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (p r : UpperPairs g) :
    periodNSBlockC τ p r = (τ.submatrix ![r.1.1, r.1.2] ![p.1.1, p.1.2]).det := by
  rw [Matrix.det_fin_two]; simp [Matrix.submatrix_apply]

/-- Block-matrix expansion of `periodNeronSeveriMap τ (a, b, c) p`. -/
theorem periodNeronSeveriMap_eq_blocks {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : UpperPairs g → ℚ) (b : Matrix (Fin g) (Fin g) ℚ) (c : UpperPairs g → ℚ)
    (p : UpperPairs g) :
    periodNeronSeveriMap τ (a, b, c) p = (a p : ℂ) +
      ∑ q : Fin g × Fin g, periodNSBlockB τ p q * (b q.1 q.2 : ℂ) +
      ∑ r : UpperPairs g, periodNSBlockC τ p r * (c r : ℂ) := by
  have hB : (∑ q : Fin g × Fin g, periodNSBlockB τ p q * (b q.1 q.2 : ℂ)) =
      ∑ k : Fin g, ((b p.1.2 k : ℂ) * τ k p.1.1 - (b p.1.1 k : ℂ) * τ k p.1.2) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_add p.1.2 p.1.1 (ne_of_gt p.2) (fun l _ hl ↦
      Finset.sum_eq_zero fun k _ ↦ by simp [periodNSBlockB_apply, hl.1.symm, hl.2.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [periodNSBlockB_apply, ne_of_gt p.2, sub_eq_add_neg, Finset.sum_add_distrib, mul_comm]
  have hC : (∑ r : UpperPairs g, periodNSBlockC τ p r * (c r : ℂ)) = ∑ r : UpperPairs g,
      (c r : ℂ) * (τ r.1.2 p.1.2 * τ r.1.1 p.1.1 - τ r.1.1 p.1.2 * τ r.1.2 p.1.1) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [periodNSBlockC_apply]; ring
  rw [periodNeronSeveriMap_apply, hB, hC]

/-- **Erratum witness**: at `g = 3`, `p = (0, 2)`, `q = (1, 1)` both `p.1 < q.1` and `q.1 < p.2`
hold, while `τ_{1,0}` and `-τ_{1,2}` are nonzero, distinct, and disagree with `periodNSBlockB`. -/
theorem remark_2_1_blockB_discrepancy :
    let τ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = j then 2 * Complex.I else Complex.I
    let p : UpperPairs 3 := ⟨(0, 2), by decide⟩
    let q : Fin 3 × Fin 3 := (1, 1)
    IsPeriodMatrix τ ∧ p.1.1 < q.1 ∧ q.1 < p.1.2 ∧ τ q.2 p.1.1 ≠ 0 ∧ -τ q.2 p.1.2 ≠ 0 ∧
      τ q.2 p.1.1 ≠ -τ q.2 p.1.2 ∧ periodNSBlockB τ p q = 0 ∧
      periodNSBlockB τ p q ≠ τ q.2 p.1.1 ∧ periodNSBlockB τ p q ≠ -τ q.2 p.1.2 := by
  let τ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = j then 2 * Complex.I else Complex.I
  have hper : IsPeriodMatrix τ := by
    rw [isPeriodMatrix_iff, Matrix.det_fin_three]; simp [imMatrix_apply, τ]; norm_num
  refine ⟨hper, by decide, by decide, by simp, by simp, ?_, by simp [periodNSBlockB_apply], ?_,
    by simp⟩
  · intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  · simp [periodNSBlockB_apply, Complex.I_ne_zero.symm]

/-! ### 3. Explicit `g = 2` Picard-number formula (`s2.tex:81-88`) -/

/-- The unique strictly upper-triangular index `(0, 1) : UpperPairs 2`. -/
def upperPairTwo : UpperPairs 2 := ⟨(0, 1), by decide⟩
theorem upperPairTwo_def : upperPairTwo = ⟨(0, 1), by decide⟩ := by rfl

/-- Every element of `UpperPairs 2` equals `upperPairTwo`. -/
theorem eq_upperPairTwo (p : UpperPairs 2) : p = upperPairTwo := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

/-- Explicit `g = 2` formula for `periodNeronSeveriMap τ (a, b, c) upperPairTwo`. -/
theorem periodNeronSeveriMap_dim_two_apply (τ : Matrix (Fin 2) (Fin 2) ℂ)
    (a : UpperPairs 2 → ℚ) (b : Matrix (Fin 2) (Fin 2) ℚ) (c : UpperPairs 2 → ℚ) :
    periodNeronSeveriMap τ (a, b, c) upperPairTwo =
      (a upperPairTwo : ℂ) - (b 0 0 : ℂ) * τ 0 1 - (b 0 1 : ℂ) * τ 1 1 +
        (b 1 0 : ℂ) * τ 0 0 + (b 1 1 : ℂ) * τ 1 0 + (c upperPairTwo : ℂ) * τ.det := by
  rw [periodNeronSeveriMap_apply, Fin.sum_univ_two, Finset.sum_eq_single upperPairTwo
    (fun r _ hr ↦ absurd (eq_upperPairTwo r) hr) (fun h ↦ absurd (Finset.mem_univ _) h),
    Matrix.det_fin_two]; simp only [upperPairTwo]; ring

/-- For a complex torus `X` of dimension `2` with period matrix `τ`,
`X.picardNumber = 6 - finrank ℚ (span ℚ {1, τ 0 0, τ 0 1, τ 1 0, τ 1 1, τ.det})`. -/
theorem picardNumber_dim_two_eq {X : ComplexTorus.{u}} {τ : Matrix (Fin 2) (Fin 2) ℂ}
    (hτ : X.HasPeriodMatrix 2 τ) :
    X.picardNumber = 6 - Module.finrank ℚ
      (Submodule.span ℚ ({1, τ 0 0, τ 0 1, τ 1 0, τ 1 1, τ.det} : Set ℂ)) := by
  let S : Submodule ℚ ℂ := Submodule.span ℚ ({1, τ 0 0, τ 0 1, τ 1 0, τ 1 1, τ.det} : Set ℂ)
  let ev : (UpperPairs 2 → ℂ) ≃ₗ[ℚ] ℂ :=
    { toFun f := f upperPairTwo, invFun z _ := z, right_inv _ := rfl
      left_inv f := funext fun p ↦ by rw [eq_upperPairTwo p], map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have him : Submodule.map ev.toLinearMap (LinearMap.range (periodNeronSeveriMap τ)) = S := by
    apply le_antisymm
    · rintro z ⟨_, ⟨⟨a, b, c⟩, rfl⟩, rfl⟩
      change periodNeronSeveriMap τ (a, b, c) upperPairTwo ∈ S
      rw [periodNeronSeveriMap_dim_two_apply]
      have hq (q : ℚ) (w : ℂ) (hw : w ∈ ({1, τ 0 0, τ 0 1, τ 1 0, τ 1 1, τ.det} : Set ℂ)) :
          (q : ℂ) * w ∈ S := by rw [← qsmul_complex]; exact S.smul_mem q (Submodule.subset_span hw)
      exact add_mem (add_mem (add_mem (sub_mem (sub_mem (by simpa using hq _ 1 (by simp))
        (hq _ _ (by simp))) (hq _ _ (by simp))) (hq _ _ (by simp))) (hq _ _ (by simp)))
        (hq _ _ (by simp))
    · rw [Submodule.span_le]
      let E (i₀ j₀ : Fin 2) (r : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
        Matrix.of fun i j ↦ if (i, j) = (i₀, j₀) then r else 0
      have hit a b c {z : ℂ} (hz : periodNeronSeveriMap τ (a, b, c) upperPairTwo = z) :
          z ∈ Submodule.map ev.toLinearMap (LinearMap.range (periodNeronSeveriMap τ)) :=
        ⟨_, ⟨(a, b, c), rfl⟩, hz⟩
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        [refine hit (fun _ ↦ 1) 0 0 ?_; refine hit 0 (E 1 0 1) 0 ?_;
         refine hit 0 (E 0 0 (-1)) 0 ?_; refine hit 0 (E 1 1 1) 0 ?_;
         refine hit 0 (E 0 1 (-1)) 0 ?_; refine hit 0 0 (fun _ ↦ 1) ?_] <;>
        (rw [periodNeronSeveriMap_dim_two_apply]; simp [E])
  have hr : Module.finrank ℚ (LinearMap.range (periodNeronSeveriMap τ)) = Module.finrank ℚ S := by
    rw [← him]; exact (Submodule.equivMapOfInjective ev.toLinearMap ev.injective _).finrank_eq
  rw [picardNumber_eq_sub_finrank_range hτ, hr]; rfl

/-! ### 4. Pair-subspace and extension-degree lower bounds -/

/-- The generating set `{1, τ_{k,i}, τ_{k,j}, τ_{l,i} τ_{k,j} - τ_{k,i} τ_{l,j}}`. -/
def periodPairGeneratorSet {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) : Set ℂ :=
  {1} ∪ {z | ∃ k : Fin g, z = τ k i} ∪ {z | ∃ k : Fin g, z = τ k j} ∪
    {z | ∃ l k : Fin g, z = τ l i * τ k j - τ k i * τ l j}
theorem periodPairGeneratorSet_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    periodPairGeneratorSet τ i j = {1} ∪ {z | ∃ k : Fin g, z = τ k i} ∪
      {z | ∃ k : Fin g, z = τ k j} ∪
      {z | ∃ l k : Fin g, z = τ l i * τ k j - τ k i * τ l j} := by rfl
@[simp, grind =] theorem mem_periodPairGeneratorSet_iff {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (i j : Fin g) {z : ℂ} : z ∈ periodPairGeneratorSet τ i j ↔ z = 1 ∨
      (∃ k : Fin g, z = τ k i) ∨ (∃ k : Fin g, z = τ k j) ∨
      (∃ l k : Fin g, z = τ l i * τ k j - τ k i * τ l j) := by
  simp [periodPairGeneratorSet_def, or_assoc]

/-- `periodPairGeneratorSet τ i j` is finite. -/
theorem finite_periodPairGeneratorSet {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    (periodPairGeneratorSet τ i j).Finite := by
  have heq : periodPairGeneratorSet τ i j = {1} ∪ Set.range (τ · i) ∪ Set.range (τ · j) ∪
      Set.range (fun p : Fin g × Fin g ↦ τ p.1 i * τ p.2 j - τ p.2 i * τ p.1 j) := by
    ext; simp [eq_comm]; tauto
  rw [heq]
  exact (((Set.finite_singleton 1).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)

/-- The `ℚ`-subspace of `ℂ` generated by `periodPairGeneratorSet τ i j`. -/
def periodPairSubspace {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) : Submodule ℚ ℂ :=
  Submodule.span ℚ (periodPairGeneratorSet τ i j)
theorem periodPairSubspace_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    periodPairSubspace τ i j = Submodule.span ℚ (periodPairGeneratorSet τ i j) := by rfl

/-- `periodPairSubspace τ i j` is finite-dimensional over `ℚ`. -/
instance instFiniteDimensionalPeriodPairSubspace {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (i j : Fin g) : FiniteDimensional ℚ (periodPairSubspace τ i j) :=
  FiniteDimensional.span_of_finite ℚ (finite_periodPairGeneratorSet τ i j)

/-- The `ℚ`-dimension `d_{i,j} = dim_ℚ (periodPairSubspace τ i j)`. -/
def periodPairDim {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) : ℕ :=
  Module.finrank ℚ (periodPairSubspace τ i j)
theorem periodPairDim_def {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i j : Fin g) :
    periodPairDim τ i j = Module.finrank ℚ (periodPairSubspace τ i j) := by rfl

/-- `finrank ℚ (range (periodNeronSeveriMap τ)) ≤ ∑ p : UpperPairs g, periodPairDim τ p.1.1 p.1.2`.
-/
theorem finrank_range_periodNeronSeveriMap_le {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Module.finrank ℚ (LinearMap.range (periodNeronSeveriMap τ)) ≤
      ∑ p : UpperPairs g, periodPairDim τ p.1.1 p.1.2 := by
  let P : Submodule ℚ (UpperPairs g → ℂ) :=
    Submodule.pi Set.univ fun p ↦ periodPairSubspace τ p.1.1 p.1.2
  have hle : LinearMap.range (periodNeronSeveriMap τ) ≤ P := by
    rintro _ ⟨⟨a, b, c⟩, rfl⟩ p _; rw [periodNeronSeveriMap_apply]
    have hq (q : ℚ) {z : ℂ} (hz : z ∈ periodPairGeneratorSet τ p.1.1 p.1.2) :
        (q : ℂ) * z ∈ periodPairSubspace τ p.1.1 p.1.2 := by
      rw [← qsmul_complex]
      exact (periodPairSubspace τ p.1.1 p.1.2).smul_mem q (Submodule.subset_span hz)
    refine add_mem (add_mem (by simpa using hq (a p) (z := 1) (by simp))
      (Submodule.sum_mem _ fun k _ ↦ sub_mem
        (hq _ ((mem_periodPairGeneratorSet_iff _ _ _).mpr (Or.inr (Or.inl ⟨k, rfl⟩))))
        (hq _ ((mem_periodPairGeneratorSet_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))))))
      (Submodule.sum_mem _ fun r _ ↦ hq _ ((mem_periodPairGeneratorSet_iff _ _ _).mpr
        (Or.inr (Or.inr (Or.inr ⟨r.1.1, r.1.2, by ring⟩)))))
  let e : P ≃ₗ[ℚ] (p : UpperPairs g) → periodPairSubspace τ p.1.1 p.1.2 :=
    { toFun f p := ⟨f.1 p, f.2 p trivial⟩, invFun f := ⟨fun p ↦ (f p).1, fun p _ ↦ (f p).2⟩
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hP : Module.finrank ℚ P = ∑ p : UpperPairs g, periodPairDim τ p.1.1 p.1.2 :=
    e.finrank_eq.trans (Module.finrank_pi_fintype _)
  have hPfin : FiniteDimensional ℚ P := Module.Finite.equiv e.symm
  exact (Submodule.finrank_mono hle).trans hP.le

/-- Pair-subspace Picard lower bound (`ℕ` addition form). -/
theorem two_mul_sq_sub_le_picardNumber_add_sum_periodPairDim {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) :
    2 * g ^ 2 - g ≤ X.picardNumber + ∑ p : UpperPairs g, periodPairDim τ p.1.1 p.1.2 := by
  have := picardNumber_add_finrank_range_periodNeronSeveriMap hτ
  have := finrank_range_periodNeronSeveriMap_le τ; omega

/-- Pair-subspace Picard lower bound (`ℤ` subtraction form). -/
theorem picardNumber_ge_sub_sum_periodPairDim {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) :
    ((2 * g ^ 2 - g : ℕ) : ℤ) - ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℤ) ≤
      (X.picardNumber : ℤ) := by
  have h := two_mul_sq_sub_le_picardNumber_add_sum_periodPairDim hτ
  have hc : ((∑ p : UpperPairs g, periodPairDim τ p.1.1 p.1.2 : ℕ) : ℤ) =
      ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℤ) := by push_cast; rfl
  omega

/-- When `periodDegree X = (d : ℕ∞)`, `periodPairDim τ i j ≤ d`. -/
theorem periodPairDim_le_of_periodDegree_eq {X : ComplexTorus.{u}} {g d : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) (hd : periodDegree X = (d : ℕ∞))
    (i j : Fin g) : periodPairDim τ i j ≤ d := by
  obtain ⟨_, _, hfr⟩ := (periodDegree_eq_natCast_iff X).mp hd
  have hsub : periodPairSubspace τ i j ≤ (periodField X).toSubmodule := by
    rw [periodPairSubspace_def, Submodule.span_le]; rintro z hz
    have mem := HasPeriodMatrix.entry_mem_periodField hτ
    rcases (mem_periodPairGeneratorSet_iff τ i j).mp hz with
      rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨l, k, rfl⟩ <;>
      [exact (periodField X).one_mem; exact mem _ _; exact mem _ _;
       exact (periodField X).sub_mem ((periodField X).mul_mem (mem _ _) (mem _ _))
         ((periodField X).mul_mem (mem _ _) (mem _ _))]
  rw [periodPairDim_def, ← hfr]; exact Submodule.finrank_mono hsub

/-- Unconditional `ℕ∞` bound `(periodPairDim τ i j : ℕ∞) ≤ periodDegree X`. -/
theorem periodPairDim_enat_le_periodDegree {X : ComplexTorus.{u}} {g : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) (i j : Fin g) :
    (periodPairDim τ i j : ℕ∞) ≤ periodDegree X := by
  by_cases htop : periodDegree X = ⊤
  · simp [htop]
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    simpa [← hd] using
      (Nat.cast_le (α := ℕ∞)).mpr (periodPairDim_le_of_periodDegree_eq hτ hd.symm i j)

/-- For `X` with period matrix `τ` and finite period degree `d`,
`g^2 - g(g-1)(d/2 - 1) ≤ (2g^2 - g) - ∑_{i<j} d_{ij} ≤ ρ(X)` over `ℚ`. -/
theorem picardNumber_rat_ge_of_periodDegree_eq_nat {X : ComplexTorus.{u}} {g d : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : X.HasPeriodMatrix g τ) (hd : periodDegree X = (d : ℕ∞)) :
    (g : ℚ) ^ 2 - (g : ℚ) * ((g : ℚ) - 1) * ((d : ℚ) / 2 - 1) ≤
      ((2 * g ^ 2 - g : ℕ) : ℚ) - ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℚ) ∧
      ((2 * g ^ 2 - g : ℕ) : ℚ) - ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℚ) ≤
        (X.picardNumber : ℚ) := by
  have h1 : ((2 * g ^ 2 - g : ℕ) : ℚ) - ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℚ) ≤
      (X.picardNumber : ℚ) := by exact_mod_cast picardNumber_ge_sub_sum_periodPairDim hτ
  have hsum : ∑ p : UpperPairs g, (periodPairDim τ p.1.1 p.1.2 : ℚ) ≤
      ((g * (g - 1) / 2 : ℕ) : ℚ) * (d : ℚ) :=
    (Finset.sum_le_sum fun p _ ↦
      Nat.cast_le.mpr (periodPairDim_le_of_periodDegree_eq hτ hd p.1.1 p.1.2)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_upperPairs]
  have hpair : ((g * (g - 1) / 2 : ℕ) : ℚ) = (g : ℚ) * ((g : ℚ) - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self g).two_dvd (by norm_num), Nat.cast_mul]
    cases g <;> simp
  have hmain : ((2 * g ^ 2 - g : ℕ) : ℚ) = (g : ℚ) ^ 2 + (g : ℚ) * ((g : ℚ) - 1) := by
    rw [Nat.cast_sub (by nlinarith : g ≤ 2 * g ^ 2)]; push_cast; ring
  refine ⟨?_, h1⟩; rw [hmain]; rw [hpair] at hsum; linarith

/-- Unconditional `EReal` lower bound `g^2 - g(g-1)(d_X/2 - 1) ≤ ρ(X)` for every complex torus `X`
with period matrix `τ`, including `periodDegree X = ⊤`. -/
theorem picardNumber_ereal_ge {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : X.HasPeriodMatrix g τ) :
    ((g : ℝ) ^ 2 : EReal) - ((g : ℝ) * ((g : ℝ) - 1) : EReal) *
      (ENNReal.toEReal (ENat.toENNReal (periodDegree X)) / 2 - 1) ≤ (X.picardNumber : EReal) := by
  by_cases htop : periodDegree X = ⊤
  · have hdiv : (⊤ : EReal) / (2 : EReal) = ⊤ :=
      EReal.top_div_of_pos_ne_top (by norm_num) (EReal.coe_ne_top 2)
    have hsub : (⊤ : EReal) - 1 = ⊤ := EReal.top_sub (EReal.coe_ne_top 1)
    rw [htop, ENat.toENNReal_top, EReal.coe_ennreal_top, hdiv, hsub]
    rcases le_or_gt g 1 with hg1 | hg2
    · interval_cases g
      · simp
      · have h0 : (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) : EReal) = 0 := by
          simpa using EReal.sub_self (EReal.coe_ne_top 1) (EReal.coe_ne_bot 1)
        rw [h0, zero_mul, sub_zero, ((X.isEllipticCurve_iff).mpr hτ.dim_eq).picardNumber_eq_one]
        norm_num
    · have hpos : (0 : EReal) < ((g : ℝ) * ((g : ℝ) - 1) : EReal) := EReal.coe_pos.mpr
        (mul_pos (Nat.cast_pos.mpr (by omega)) (sub_pos.mpr (Nat.one_lt_cast.mpr hg2)))
      rw [EReal.mul_top_of_pos hpos, EReal.sub_top]; exact bot_le
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    have hrat := picardNumber_rat_ge_of_periodDegree_eq_nat hτ hd.symm
    have hR : (g : ℝ) ^ 2 - (g : ℝ) * ((g : ℝ) - 1) * ((d : ℝ) / 2 - 1) ≤ (X.picardNumber : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (hrat.1.trans hrat.2)
    rw [← hd, ENat.toENNReal_coe, ENNReal.toEReal_natCast]
    change (((g : ℝ) ^ 2 : ℝ) : EReal) - (((g : ℝ) * ((g : ℝ) - 1) : ℝ) : EReal) *
        ((((d : ℝ) : EReal) / ((2 : ℝ) : EReal)) - ((1 : ℝ) : EReal)) ≤
      ((X.picardNumber : ℝ) : EReal)
    rw [← EReal.coe_div, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hR

end Papers.arxiv_2503_21642
