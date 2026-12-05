module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Witt type
   Realizations of 2-D Cayley-Klein Algebras with non-zero curvatures", arXiv:2512.00064 (v1),
   https://arxiv.org/abs/2512.00064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00064.CayleyKleinAlgebra
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bi-Orthogonal Systems and Matrix Realizations of Cayley-Klein Algebras

Section 3 and matrix Casimirs of Section 5 of
Chakraborty (`arXiv:2512.00064v1`): `IsBiorthogonalPair`, `inner_euclideanSpace_fin2`, `pauliMat`,
`transOp` (Theorem 1), `qVec`, `unitTransOp`, `biorthoPhi`, `biorthoChiUnnorm`, `biorthoChi`,
`sigmaGamma`, `ketBra`, `cCoeff` (Eqs. 5–7), `matrixRep{Elliptic,Hyperbolic,CoHyperbolic,
DoublyHyperbolic}` (Eqs. 8–9), injectivity, Casimirs `(±3/4 : ℂ) • 1`, `cos_sq_eq_one_sub_sin_sq`.

## Formalization Notes
- Theorem 1 (`CK_ijtp.tex:224-235`): asks for `⟨v_j | v_k⟩ = 0` (`δ_{jk}` intended) and claims
  validity for all `ϑ`, though `det T = cos²(ϑ/2) - 4 sin²(ϑ/2)` vanishes at `tan(ϑ/2) = ±1/2`.
- Eq. (5) (`CK_ijtp.tex:244-253`): uses unit `+1` (not `-2` from `T(ϑ, π)`), prints
  `e^{±i(3/2 - jϑ)}`, and omits `(cos θ)⁻¹` on `|χ_j⟩`.
- Eq. (6) (`CK_ijtp.tex:258`): uses `ω^{-δ_{m2}}` (`|χ_k⟩` unnormalized), while normalized
  `(biorthoPhi θ, biorthoChi θ)` requires `ω^{1 - δ_{m2}}`.
-/

namespace Papers.arxiv_2512_00064
public section
open Complex Matrix
open scoped ComplexConjugate InnerProductSpace

/-! ### Bi-Orthogonal Systems and Transformation Operator `T` -/

/-- Two pairs `(φ, χ)` in `ℂ²` form a bi-orthogonal set when `⟪φ j, χ k⟫_ℂ = δ_{jk}`
(`CK_ijtp.tex:215`). -/
def IsBiorthogonalPair (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ j k : Fin 2, ⟪φ j, χ k⟫_ℂ = if j = k then 1 else 0
theorem isBiorthogonalPair_def (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    IsBiorthogonalPair φ χ = ∀ j k : Fin 2, ⟪φ j, χ k⟫_ℂ = if j = k then 1 else 0 := by rfl
@[simp] theorem isBiorthogonalPair_iff (φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    IsBiorthogonalPair φ χ ↔ ∀ j k : Fin 2, ⟪φ j, χ k⟫_ℂ = if j = k then 1 else 0 := Iff.rfl
/-- Symmetry of bi-orthogonality in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isBiorthogonalPair_symm {φ χ : Fin 2 → EuclideanSpace ℂ (Fin 2)} :
    IsBiorthogonalPair φ χ ↔ IsBiorthogonalPair χ φ := by
  simp only [isBiorthogonalPair_iff]; constructor <;> intro h j k <;>
    (rw [← inner_conj_symm, h k j]; split_ifs with hjk hkj <;> simp_all)
/-- Coordinate formula for the inner product on `EuclideanSpace ℂ (Fin 2)` (`CK_ijtp.tex:220`). -/
theorem inner_euclideanSpace_fin2 (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
private lemma mulVec_fin2_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (u : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : (A *ᵥ u.ofLp) i = A i 0 * u 0 + A i 1 * u 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private lemma one_div_sqrt2_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  norm_cast; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Standard `2 × 2` Pauli matrices `σ₁, σ₂, σ₃` obtained from `TauCeti.pauli`. -/
def pauliMat (m : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (fun i ↦ if i = m then (1 : ℝ) else 0)
theorem pauliMat_def (m : Fin 3) :
    pauliMat m = TauCeti.pauli (fun i ↦ if i = m then (1 : ℝ) else 0) := by rfl
@[simp] theorem pauliMat_zero_apply (i j : Fin 2) : pauliMat 0 i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]
@[simp] theorem pauliMat_one_apply (i j : Fin 2) : pauliMat 1 i j =
    if i = j then 0 else if i = 0 then -I else I := by
  fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]
@[simp] theorem pauliMat_two_apply (i j : Fin 2) : pauliMat 2 i j =
    if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliMat_def, TauCeti.pauli_apply]
theorem isHermitian_pauliMat (m : Fin 3) : (pauliMat m).IsHermitian := TauCeti.isHermitian_pauli _

/-- Transformation matrix `T(ϑ, φ)` (`CK_ijtp.tex:227`). -/
noncomputable def transOp (ϑ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (ϑ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (2 * Real.cos (φ / 2) * Real.sin (ϑ / 2)) • pauliMat 0 -
    (2 * Real.sin (φ / 2) * Real.sin (ϑ / 2)) • pauliMat 1
theorem transOp_def (ϑ φ : ℝ) : transOp ϑ φ = Real.cos (ϑ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (2 * Real.cos (φ / 2) * Real.sin (ϑ / 2)) • pauliMat 0 -
    (2 * Real.sin (φ / 2) * Real.sin (ϑ / 2)) • pauliMat 1 := by rfl
private lemma transOp_entries (ϑ φ : ℝ) : transOp ϑ φ 0 0 = (Real.cos (ϑ / 2) : ℂ) ∧
    transOp ϑ φ 0 1 = 2 * Real.sin (ϑ / 2) * (Real.cos (φ / 2) + I * Real.sin (φ / 2)) ∧
    transOp ϑ φ 1 0 = 2 * Real.sin (ϑ / 2) * (Real.cos (φ / 2) - I * Real.sin (φ / 2)) ∧
    transOp ϑ φ 1 1 = (Real.cos (ϑ / 2) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [transOp_def, Matrix.smul_apply, Complex.real_smul] <;> ring
theorem isHermitian_transOp (ϑ φ : ℝ) : (transOp ϑ φ).IsHermitian := by
  rw [transOp_def, sub_eq_add_neg]; exact ((isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((isHermitian_pauliMat 0).smul (IsSelfAdjoint.all _))).add
    ((isHermitian_pauliMat 1).smul (IsSelfAdjoint.all _)).neg
/-- Determinant of `transOp ϑ φ` equals `cos²(ϑ/2) - 4 sin²(ϑ/2)` (`CK_ijtp.tex:227`). -/
theorem det_transOp (ϑ φ : ℝ) :
    (transOp ϑ φ).det = ((Real.cos (ϑ / 2) ^ 2 - 4 * Real.sin (ϑ / 2) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := transOp_entries ϑ φ
  have hid : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  push_cast [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  linear_combination 4 * (Real.sin (ϑ / 2) : ℂ) ^ 2 * (Real.sin (φ / 2) : ℂ) ^ 2 * I_sq -
    4 * (Real.sin (ϑ / 2) : ℂ) ^ 2 * hid
theorem isUnit_transOp_iff (ϑ φ : ℝ) :
    IsUnit (transOp ϑ φ) ↔ Real.cos (ϑ / 2) ^ 2 - 4 * Real.sin (ϑ / 2) ^ 2 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_transOp, isUnit_iff_ne_zero, ne_eq,
    Complex.ofReal_eq_zero]
/-- Any invertible `2 × 2` matrix `T` maps an orthonormal pair `v` to `(T v, (T⁻¹)ᴴ v)`. -/
theorem biorthogonalPair_of_isUnit_matrix {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : IsUnit T)
    {v : Fin 2 → EuclideanSpace ℂ (Fin 2)} (hv : Orthonormal ℂ v) : IsBiorthogonalPair
    (fun j ↦ T.toEuclideanLin (v j)) (fun j ↦ (T⁻¹ᴴ).toEuclideanLin (v j)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (A := T)).mp hT
  rw [isBiorthogonalPair_iff]; intro j k
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul T hdet,
    Matrix.toLpLin_one, LinearMap.id_apply]
  exact orthonormal_iff_ite.mp hv j k
/-- Orthonormal `v` and invertible `transOp ϑ φ` yield a bi-orthogonal pair
(`CK_ijtp.tex:224-235`). -/
theorem biorthogonalPair_of_transOp {ϑ φ : ℝ} {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : Orthonormal ℂ v) (hT : IsUnit (transOp ϑ φ)) : IsBiorthogonalPair
    (fun j ↦ (transOp ϑ φ).toEuclideanLin (v j))
    (fun j ↦ ((transOp ϑ φ)⁻¹ᴴ).toEuclideanLin (v j)) := biorthogonalPair_of_isUnit_matrix hT hv
theorem biorthogonalPair_of_transOp_of_ne_zero {ϑ φ : ℝ} {v : Fin 2 → EuclideanSpace ℂ (Fin 2)}
    (hv : Orthonormal ℂ v) (hdet : Real.cos (ϑ / 2) ^ 2 - 4 * Real.sin (ϑ / 2) ^ 2 ≠ 0) :
    IsBiorthogonalPair (fun j ↦ (transOp ϑ φ).toEuclideanLin (v j))
      (fun j ↦ ((transOp ϑ φ)⁻¹ᴴ).toEuclideanLin (v j)) :=
  biorthogonalPair_of_transOp hv ((isUnit_transOp_iff ϑ φ).mpr hdet)
/-- Requiring `⟨v_j | v_k⟩ = 0` for all `j, k` forces `v = 0` and breaks bi-orthogonality
(`CK_ijtp.tex:230`). -/
theorem transOp_zero_inner_errata_counterexample :
    let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ 0
    (∀ j k : Fin 2, ⟪v j, v k⟫_ℂ = 0) ∧ IsUnit (transOp 0 0) ∧
      ¬ IsBiorthogonalPair (fun j ↦ (transOp 0 0).toEuclideanLin (v j))
        (fun j ↦ ((transOp 0 0)⁻¹ᴴ).toEuclideanLin (v j)) := by
  refine ⟨fun _ _ ↦ inner_zero_left _, (isUnit_transOp_iff 0 0).mpr (by norm_num), fun h ↦ ?_⟩
  have h0 := (isBiorthogonalPair_iff _ _).mp h 0 0; simp at h0
/-- At `ϑ = 2 arctan(1/2)` and `φ = π`, `transOp ϑ φ` is singular (`CK_ijtp.tex:235`). -/
theorem transOp_not_invertible_errata_counterexample :
    let ϑ : ℝ := 2 * Real.arctan (1 / 2); let φ : ℝ := Real.pi
    (transOp ϑ φ).det = 0 ∧ ¬ IsUnit (transOp ϑ φ) ∧
      ∃ w : EuclideanSpace ℂ (Fin 2), w ≠ 0 ∧ (transOp ϑ φ).toEuclideanLin w = 0 := by
  intro ϑ φ
  have h2 : ϑ / 2 = Real.arctan (1 / 2) := by simp [ϑ]
  have htan : Real.sin (ϑ / 2) / Real.cos (ϑ / 2) = 1 / 2 := by
    rw [← Real.tan_eq_sin_div_cos, h2, Real.tan_arctan]
  have hrel : Real.cos (ϑ / 2) = 2 * Real.sin (ϑ / 2) := by
    have hne := (h2 ▸ Real.cos_arctan_pos _).ne'; field_simp [hne] at htan ⊢; linarith
  have hdet0 : Real.cos (ϑ / 2) ^ 2 - 4 * Real.sin (ϑ / 2) ^ 2 = 0 := by rw [hrel]; ring
  obtain ⟨h00, h01, h10, h11⟩ := transOp_entries ϑ φ
  rw [show φ / 2 = Real.pi / 2 by simp [φ], Real.cos_pi_div_two, Real.sin_pi_div_two] at h01 h10
  refine ⟨by rw [det_transOp, hdet0, Complex.ofReal_zero],
    by rw [isUnit_transOp_iff]; push Not; exact hdet0, WithLp.toLp 2 ![1, I],
    fun hw ↦ by simpa using congrArg (· 0) hw, ?_⟩
  ext i; fin_cases i <;>
    (dsimp; rw [mulVec_fin2_apply]; simp [h00, h01, h10, h11, hrel, Complex.ofReal_mul])
  ring_nf; simp [I_sq]

/-! ### Explicit Vectors `|q_j⟩`, `|φ_j⟩`, `|χ_j⟩` and Modified Pauli Generators `σ_m^γ` -/

/-- Orthonormal basis vectors `|q_j⟩ = 2⁻¹/² (1, (-1)^j)ᵀ` (`CK_ijtp.tex:239-242`). -/
noncomputable def qVec (j : Fin 2) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else (-1 : ℂ) ^ (j : ℕ)
theorem qVec_def (j : Fin 2) : qVec j = WithLp.toLp 2 (fun i : Fin 2 ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then 1 else (-1 : ℂ) ^ (j : ℕ)) := by rfl
@[simp] theorem qVec_apply_zero (j : Fin 2) :
    qVec j 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp [qVec_def]
@[simp] theorem qVec_apply_one (j : Fin 2) :
    qVec j 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (j : ℕ) := by simp [qVec_def]
/-- The vectors `|q₀⟩, |q₁⟩` are orthonormal in `EuclideanSpace ℂ (Fin 2)`. -/
theorem orthonormal_qVec : Orthonormal ℂ qVec := by
  rw [orthonormal_iff_ite]; intro j k; rw [inner_euclideanSpace_fin2]
  have hsq : (((Real.sqrt 2) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    simpa [Complex.ofReal_inv] using one_div_sqrt2_sq
  fin_cases j <;> fin_cases k <;> simp [Complex.ofReal_inv] <;> ring_nf <;> simp [hsq]

/-- Unit-coefficient operator `T₀(θ) = cos(θ/2) I + sin(θ/2) σ₂` (`CK_ijtp.tex:242-253`). -/
noncomputable def unitTransOp (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Real.cos (θ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin (θ / 2) • pauliMat 1
theorem unitTransOp_def (θ : ℝ) : unitTransOp θ =
    Real.cos (θ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin (θ / 2) • pauliMat 1 := by rfl
theorem isHermitian_unitTransOp (θ : ℝ) : (unitTransOp θ).IsHermitian := by
  rw [unitTransOp_def]; exact (isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((isHermitian_pauliMat 1).smul (IsSelfAdjoint.all _))
private lemma unitTransOp_entries (θ : ℝ) : unitTransOp θ 0 0 = (Real.cos (θ / 2) : ℂ) ∧
    unitTransOp θ 0 1 = -I * (Real.sin (θ / 2) : ℂ) ∧
    unitTransOp θ 1 0 = I * (Real.sin (θ / 2) : ℂ) ∧
    unitTransOp θ 1 1 = (Real.cos (θ / 2) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [unitTransOp_def, Matrix.smul_apply, Complex.real_smul] <;> ring
private lemma cos_half_sq_sub_sin_half_sq (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
  have hc := Complex.cos_two_mul' (x := (θ / 2 : ℂ))
  rw [show 2 * (θ / 2 : ℂ) = (θ : ℂ) by ring] at hc
  simpa [Complex.ofReal_cos, Complex.ofReal_sin] using hc.symm
/-- Determinant of `unitTransOp θ` is `cos θ`. -/
theorem det_unitTransOp (θ : ℝ) : (unitTransOp θ).det = (Real.cos θ : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := unitTransOp_entries θ
  rw [Matrix.det_fin_two, h00, h01, h10, h11, ← cos_half_sq_sub_sin_half_sq θ]
  linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * I_sq
theorem isUnit_unitTransOp_iff (θ : ℝ) : IsUnit (unitTransOp θ) ↔ Real.cos θ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_unitTransOp, isUnit_iff_ne_zero, ne_eq,
    Complex.ofReal_eq_zero]

/-- Bi-orthogonal vector `|φ_j⟩` with angle `(1/2 - j) θ` (`CK_ijtp.tex:245-248`). -/
noncomputable def biorthoPhi (θ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
    Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) else
    (-1 : ℂ) ^ (j : ℕ) * Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ))
theorem biorthoPhi_def (θ : ℝ) (j : Fin 2) : biorthoPhi θ j = WithLp.toLp 2 (fun i : Fin 2 ↦
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
      Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) else
      (-1 : ℂ) ^ (j : ℕ) * Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ))) := by rfl
@[simp] theorem biorthoPhi_apply_zero (θ : ℝ) (j : Fin 2) : biorthoPhi θ j 0 =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) := by
  simp [biorthoPhi_def]
@[simp] theorem biorthoPhi_apply_one (θ : ℝ) (j : Fin 2) : biorthoPhi θ j 1 =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (j : ℕ) *
      Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) := by simp [biorthoPhi_def, mul_assoc]
/-- Unnormalized dual vector `|χ_j⟩` with angle `(1/2 - j) θ` (`CK_ijtp.tex:249-253`). -/
noncomputable def biorthoChiUnnorm (θ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
    Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) else
    (-1 : ℂ) ^ (j : ℕ) * Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ))
theorem biorthoChiUnnorm_def (θ : ℝ) (j : Fin 2) : biorthoChiUnnorm θ j = WithLp.toLp 2
    (fun i : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
      Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) else
      (-1 : ℂ) ^ (j : ℕ) * Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ))) := by rfl
@[simp] theorem biorthoChiUnnorm_apply_zero (θ : ℝ) (j : Fin 2) : biorthoChiUnnorm θ j 0 =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) := by
  simp [biorthoChiUnnorm_def]
@[simp] theorem biorthoChiUnnorm_apply_one (θ : ℝ) (j : Fin 2) : biorthoChiUnnorm θ j 1 =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (j : ℕ) *
      Complex.exp (-I * (((1 / 2 - (j : ℝ)) * θ : ℝ) : ℂ)) := by
  simp [biorthoChiUnnorm_def, mul_assoc]
/-- Normalized bi-orthogonal partner `(cos θ)⁻¹ • biorthoChiUnnorm θ j`
(`CK_ijtp.tex:249-253`). -/
noncomputable def biorthoChi (θ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  ((Real.cos θ)⁻¹ : ℝ) • biorthoChiUnnorm θ j
theorem biorthoChi_def (θ : ℝ) (j : Fin 2) :
    biorthoChi θ j = ((Real.cos θ)⁻¹ : ℝ) • biorthoChiUnnorm θ j := by rfl
@[simp] theorem biorthoChi_apply (θ : ℝ) (j i : Fin 2) : biorthoChi θ j i =
    (((Real.cos θ)⁻¹ : ℝ) : ℂ) * biorthoChiUnnorm θ j i := by
  simp [biorthoChi_def, Complex.real_smul]

private lemma cexp_I_real (α : ℝ) : Complex.exp (I * (α : ℂ)) =
    (Real.cos α : ℂ) + I * (Real.sin α : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
private lemma cexp_neg_I_real (α : ℝ) : Complex.exp (-I * (α : ℂ)) =
    (Real.cos α : ℂ) - I * (Real.sin α : ℂ) := by
  simpa [Complex.ofReal_neg, Real.cos_neg, Real.sin_neg, mul_neg, sub_eq_add_neg] using
    cexp_I_real (-α)
private lemma half_sub_zero (θ : ℝ) : (((1 / 2 - ((0 : Fin 2) : ℝ)) * θ : ℝ) : ℂ) =
    ((θ / 2 : ℝ) : ℂ) := by
  simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]; push_cast; ring
private lemma half_sub_one (θ : ℝ) : (((1 / 2 - ((1 : Fin 2) : ℝ)) * θ : ℝ) : ℂ) =
    -((θ / 2 : ℝ) : ℂ) := by simp only [Fin.val_one, Nat.cast_one]; push_cast; ring
private lemma biorthoPhi_eval (θ : ℝ) (j a : Fin 2) : biorthoPhi θ j a =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if j = 0 then (if a = 0 then
      (Real.cos (θ / 2) : ℂ) - I * (Real.sin (θ / 2) : ℂ) else
      (Real.cos (θ / 2) : ℂ) + I * (Real.sin (θ / 2) : ℂ)) else (if a = 0 then
      (Real.cos (θ / 2) : ℂ) + I * (Real.sin (θ / 2) : ℂ) else
      -((Real.cos (θ / 2) : ℂ) - I * (Real.sin (θ / 2) : ℂ)))) := by
  fin_cases j <;> fin_cases a <;> dsimp
  · rw [biorthoPhi_apply_zero, half_sub_zero, cexp_neg_I_real]
  · rw [biorthoPhi_apply_one, half_sub_zero, cexp_I_real]
    simp only [Fin.val_zero, pow_zero, mul_one]
  · rw [biorthoPhi_apply_zero, half_sub_one,
      show -I * -((θ / 2 : ℝ) : ℂ) = I * ((θ / 2 : ℝ) : ℂ) by ring, cexp_I_real]
  · rw [biorthoPhi_apply_one, half_sub_one,
      show I * -((θ / 2 : ℝ) : ℂ) = -I * ((θ / 2 : ℝ) : ℂ) by ring, cexp_neg_I_real]
    simp only [Fin.val_one, pow_one]; ring
private lemma star_biorthoChiUnnorm_eval (θ : ℝ) (k b : Fin 2) :
    star (biorthoChiUnnorm θ k b) = biorthoPhi θ k b := by
  fin_cases k <;> fin_cases b <;>
    simp [biorthoChiUnnorm_def, biorthoPhi_def, ← Complex.exp_conj, map_ofNat, mul_comm]

/-- `unitTransOp θ` maps `qVec j` to `biorthoPhi θ j`. -/
theorem unitTransOp_toEuclideanLin_qVec (θ : ℝ) (j : Fin 2) :
    (unitTransOp θ).toEuclideanLin (qVec j) = biorthoPhi θ j := by
  obtain ⟨h00, h01, h10, h11⟩ := unitTransOp_entries θ
  ext i; fin_cases j <;> fin_cases i <;>
    (dsimp; rw [mulVec_fin2_apply, biorthoPhi_eval]; simp [h00, h01, h10, h11]; ring)
private lemma unitTransOp_toEuclideanLin_biorthoChi {θ : ℝ} (hcos : Real.cos θ ≠ 0) (j : Fin 2) :
    (unitTransOp θ).toEuclideanLin (biorthoChi θ j) = qVec j := by
  obtain ⟨h00, h01, h10, h11⟩ := unitTransOp_entries θ
  have hid := cos_half_sq_sub_sin_half_sq θ
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  ext i; fin_cases j <;> fin_cases i <;>
    (dsimp; rw [mulVec_fin2_apply]
     simp only [h00, h01, h10, h11, biorthoChi_apply, biorthoChiUnnorm_apply_zero,
       biorthoChiUnnorm_apply_one, qVec_apply_zero, qVec_apply_one, half_sub_zero, half_sub_one,
       Complex.ofReal_inv]
     simp only [show I * -((θ / 2 : ℝ) : ℂ) = -I * ((θ / 2 : ℝ) : ℂ) by ring,
       show -I * -((θ / 2 : ℝ) : ℂ) = I * ((θ / 2 : ℝ) : ℂ) by ring, cexp_I_real,
       cexp_neg_I_real, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
     field_simp [hcos_c]) <;> (rw [← hid]; ring_nf; simp [I_sq]) <;> ring
/-- When `cos θ ≠ 0`, `((unitTransOp θ)⁻¹)ᴴ` maps `qVec j` to `biorthoChi θ j`. -/
theorem unitTransOp_inv_conjTranspose_toEuclideanLin_qVec {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (j : Fin 2) : ((unitTransOp θ)⁻¹ᴴ).toEuclideanLin (qVec j) = biorthoChi θ j := by
  have hdet := (Matrix.isUnit_iff_isUnit_det (A := unitTransOp θ)).mp
    ((isUnit_unitTransOp_iff θ).mpr hcos)
  rw [Matrix.conjTranspose_nonsing_inv, (isHermitian_unitTransOp θ).eq,
    ← unitTransOp_toEuclideanLin_biorthoChi hcos j, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet, Matrix.toLpLin_one,
    LinearMap.id_apply]
/-- When `cos θ ≠ 0`, `(biorthoPhi θ, biorthoChi θ)` is bi-orthogonal (`CK_ijtp.tex:244-253`). -/
theorem isBiorthogonalPair_biortho {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    IsBiorthogonalPair (biorthoPhi θ) (biorthoChi θ) := by
  simpa only [unitTransOp_toEuclideanLin_qVec,
    unitTransOp_inv_conjTranspose_toEuclideanLin_qVec hcos] using
    biorthogonalPair_of_isUnit_matrix ((isUnit_unitTransOp_iff θ).mpr hcos) orthonormal_qVec

/-- Literally printed `|φ_j⟩` with exponent `3/2 - (j + 1) ϑ` (`CK_ijtp.tex:246-247`). -/
noncomputable def phiLit (ϑ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
    Complex.exp (-I * (((3 / 2 - ((j : ℕ) + 1 : ℝ) * ϑ : ℝ) : ℂ))) else
    (-1 : ℂ) ^ (j : ℕ) * Complex.exp (I * (((3 / 2 - ((j : ℕ) + 1 : ℝ) * ϑ : ℝ) : ℂ)))
/-- Literally printed `|χ_j⟩` with exponent `3/2 - (j + 1) ϑ` (`CK_ijtp.tex:250-251`). -/
noncomputable def chiLit (ϑ : ℝ) (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if i = 0 then
    Complex.exp (I * (((3 / 2 - ((j : ℕ) + 1 : ℝ) * ϑ : ℝ) : ℂ))) else
    (-1 : ℂ) ^ (j : ℕ) * Complex.exp (-I * (((3 / 2 - ((j : ℕ) + 1 : ℝ) * ϑ : ℝ) : ℂ)))
private lemma inner_exp_pair (α : ℝ) (s : ℂ) (hs : s * s = 1) :
    star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-I * (α : ℂ))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (I * (α : ℂ))) +
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * s * Complex.exp (I * (α : ℂ))) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * s * Complex.exp (-I * (α : ℂ))) =
      (Real.cos (2 * α) : ℂ) := by
  have hc0 := Complex.cos_two_mul' (x := (α : ℂ))
  rw [show 2 * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; ring] at hc0
  have hc : (Real.cos (2 * α) : ℂ) = (Real.cos α : ℂ) ^ 2 - (Real.sin α : ℂ) ^ 2 := by
    simpa [Complex.ofReal_cos, Complex.ofReal_sin] using hc0
  rcases mul_self_eq_one_iff.mp hs with rfl | rfl <;>
    (simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
       map_neg, Complex.conj_I, neg_neg, map_one]
     rw [cexp_I_real, cexp_neg_I_real, hc]; ring_nf; simp only [one_div_sqrt2_sq, I_sq]; ring)
/-- At `ϑ = 0`, the literally printed pair satisfies `⟪phiLit 0 0, chiLit 0 0⟫_ℂ = cos 3 ≠ 1`
(`CK_ijtp.tex:244-253`). -/
theorem eq5_literal_not_biorthogonal :
    ⟪phiLit 0 0, chiLit 0 0⟫_ℂ = (Real.cos 3 : ℂ) ∧
      ¬ IsBiorthogonalPair (phiLit 0) (chiLit 0) := by
  have hinner : ⟪phiLit 0 0, chiLit 0 0⟫_ℂ = (Real.cos 3 : ℂ) := by
    rw [inner_euclideanSpace_fin2]
    simpa [phiLit, chiLit, show (2 * (3 / 2) : ℝ) = 3 by norm_num] using
      inner_exp_pair (3 / 2) 1 (mul_one 1)
  refine ⟨hinner, fun h ↦ ?_⟩
  have h0 := (isBiorthogonalPair_iff _ _).mp h 0 0
  have hcos3 : Real.cos 3 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  simp only [↓reduceIte, hinner] at h0; linarith [Complex.ofReal_injective h0]
/-- Unnormalized inner product equals `cos θ`, accounting for the missing `(cos θ)⁻¹` factor. -/
theorem eq5_unnorm_inner_eq_cos (θ : ℝ) (j : Fin 2) :
    ⟪biorthoPhi θ j, biorthoChiUnnorm θ j⟫_ℂ = (Real.cos θ : ℂ) := by
  rw [inner_euclideanSpace_fin2, biorthoPhi_apply_zero, biorthoPhi_apply_one,
    biorthoChiUnnorm_apply_zero, biorthoChiUnnorm_apply_one]
  have hs : ((-1 : ℂ) ^ (j : ℕ)) * ((-1 : ℂ) ^ (j : ℕ)) = 1 := by fin_cases j <;> simp
  have h := inner_exp_pair ((1 / 2 - (j : ℝ)) * θ) ((-1 : ℂ) ^ (j : ℕ)) hs
  have hj : (j : ℝ) = 0 ∨ (j : ℝ) = 1 := by fin_cases j <;> simp
  have h2α : Real.cos (2 * ((1 / 2 - (j : ℝ)) * θ)) = Real.cos θ := by
    rcases hj with hj | hj <;> rw [hj]
    · rw [show 2 * ((1 / 2 - 0) * θ) = θ by ring]
    · rw [show 2 * ((1 / 2 - 1) * θ) = -θ by ring, Real.cos_neg]
  rw [h2α] at h; simpa [mul_assoc] using h
/-- The unnormalized pair fails bi-orthogonality at `θ = π / 3`. -/
theorem eq5_unnorm_not_biorthogonal :
    ¬ IsBiorthogonalPair (biorthoPhi (Real.pi / 3)) (biorthoChiUnnorm (Real.pi / 3)) := by
  intro h; have h0 := (isBiorthogonalPair_iff _ _).mp h 0 0
  simp [eq5_unnorm_inner_eq_cos, Real.cos_pi_div_three] at h0

/-- Modified Pauli matrices `σ₁^γ, σ₂^γ, σ₃^γ` (`CK_ijtp.tex:262-273`). -/
noncomputable def sigmaGamma (γ : ℂ) (m : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • Matrix.of fun i j : Fin 2 ↦
    if m = 0 then (if i = 0 then (if j = 0 then -I * γ else 1) else if j = 0 then 1 else I * γ)
    else if m = 1 then (if i = 0 then (if j = 0 then 0 else -I) else if j = 0 then I else 0)
    else if i = 0 then (if j = 0 then 1 else I * γ) else if j = 0 then I * γ else -1
theorem sigmaGamma_def (γ : ℂ) (m : Fin 3) : sigmaGamma γ m = (1 / 2 : ℂ) • Matrix.of
    fun i j : Fin 2 ↦
      if m = 0 then (if i = 0 then (if j = 0 then -I * γ else 1) else if j = 0 then 1 else I * γ)
      else if m = 1 then (if i = 0 then (if j = 0 then 0 else -I) else if j = 0 then I else 0)
      else if i = 0 then (if j = 0 then 1 else I * γ) else if j = 0 then I * γ else -1 := by rfl
@[simp] theorem sigmaGamma_zero_apply (γ : ℂ) (i j : Fin 2) : sigmaGamma γ 0 i j = (1 / 2 : ℂ) *
    (if i = 0 then (if j = 0 then -I * γ else 1) else (if j = 0 then 1 else I * γ)) := by
  simp [sigmaGamma_def]
@[simp] theorem sigmaGamma_one_apply (γ : ℂ) (i j : Fin 2) : sigmaGamma γ 1 i j = (1 / 2 : ℂ) *
    (if i = 0 then (if j = 0 then 0 else -I) else (if j = 0 then I else 0)) := by
  simp [sigmaGamma_def]
@[simp] theorem sigmaGamma_two_apply (γ : ℂ) (i j : Fin 2) : sigmaGamma γ 2 i j = (1 / 2 : ℂ) *
    (if i = 0 then (if j = 0 then 1 else I * γ) else (if j = 0 then I * γ else -1)) := by
  simp [sigmaGamma_def]
/-- Outer product `|u⟩⟨v|` on `EuclideanSpace ℂ (Fin 2)`. -/
def ketBra (u v : EuclideanSpace ℂ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ u a * star (v b)
theorem ketBra_def (u v : EuclideanSpace ℂ (Fin 2)) :
    ketBra u v = Matrix.of fun a b ↦ u a * star (v b) := by rfl
@[simp] theorem ketBra_apply (u v : EuclideanSpace ℂ (Fin 2)) (a b : Fin 2) :
    ketBra u v a b = u a * star (v b) := by rfl
/-- Outer-product expansion coefficients `c_{jk}^{(m)}` (`CK_ijtp.tex:260`). -/
def cCoeff (m : Fin 3) (j k : Fin 2) : ℂ :=
  if m = 0 then (if j = k then (-1 : ℂ) ^ ((j : ℕ) + 1) else 0)
  else if m = 1 then (if j = k then 0 else (-1 : ℂ) ^ ((j : ℕ) + 1)) else (if j = k then 0 else 1)
theorem cCoeff_def (m : Fin 3) (j k : Fin 2) : cCoeff m j k =
    if m = 0 then (if j = k then (-1 : ℂ) ^ ((j : ℕ) + 1) else 0)
    else if m = 1 then (if j = k then 0 else (-1 : ℂ) ^ ((j : ℕ) + 1))
    else (if j = k then 0 else 1) := by rfl
@[simp] theorem cCoeff_zero (j k : Fin 2) :
    cCoeff 0 j k = if j = k then (-1 : ℂ) ^ ((j : ℕ) + 1) else 0 := by simp [cCoeff_def]
@[simp] theorem cCoeff_one (j k : Fin 2) :
    cCoeff 1 j k = if j = k then 0 else (-1 : ℂ) ^ ((j : ℕ) + 1) := by simp [cCoeff_def]
@[simp] theorem cCoeff_two (j k : Fin 2) : cCoeff 2 j k = if j = k then 0 else 1 := by
  simp [cCoeff_def]
/-- Coefficient identities `c_{jk}^{(3)} = (-1)^j c_{jk}^{(2)} = 1 - (-1)^j c_{jk}^{(1)}`. -/
theorem cCoeff_spec (j k : Fin 2) : cCoeff 2 j k = (-1 : ℂ) ^ ((j : ℕ) + 1) * cCoeff 1 j k ∧
    cCoeff 2 j k = 1 - (-1 : ℂ) ^ ((j : ℕ) + 1) * cCoeff 0 j k := by
  fin_cases j <;> fin_cases k <;> simp

private lemma sum_cCoeff_ketBra_unnorm (θ : ℝ) (m : Fin 3) :
    (I ^ ((m : ℕ) + 2) / 2) • ∑ j : Fin 2, ∑ k : Fin 2,
        cCoeff m j k • ketBra (biorthoPhi θ j) (biorthoChiUnnorm θ k) =
      (if m = 1 then (Real.cos θ : ℂ) else 1) • sigmaGamma (Real.sin θ) m := by
  set c : ℂ := (Real.cos (θ / 2) : ℂ); set s : ℂ := (Real.sin (θ / 2) : ℂ)
  have hcos : (Real.cos θ : ℂ) = c ^ 2 - s ^ 2 := (cos_half_sq_sub_sin_half_sq θ).symm
  have hsin : (Real.sin θ : ℂ) = 2 * s * c := by
    have hs := Complex.sin_two_mul (x := (θ / 2 : ℂ))
    rw [show 2 * (θ / 2 : ℂ) = (θ : ℂ) by ring] at hs
    simpa [c, s, Complex.ofReal_cos, Complex.ofReal_sin] using hs
  have hid : c ^ 2 + s ^ 2 = 1 := by dsimp [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hphi : ∀ j a, biorthoPhi θ j a = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if j = 0 then (if a = 0 then c - I * s else c + I * s)
       else (if a = 0 then c + I * s else -(c - I * s))) := biorthoPhi_eval θ
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
  have hI5 : I ^ 5 = I := by rw [pow_succ, hI4, one_mul]
  have hI6 : I ^ 6 = -1 := by rw [pow_succ, hI5]; exact Complex.I_mul_I
  ext a b; fin_cases m <;> fin_cases a <;> fin_cases b
  all_goals
    dsimp; simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      ketBra_apply, star_biorthoChiUnnorm_eval, hphi, cCoeff_zero, cCoeff_one, cCoeff_two,
      sigmaGamma_zero_apply, sigmaGamma_one_apply, sigmaGamma_two_apply, hcos, hsin,
      Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.one_add, pow_one, pow_two, Fin.isValue,
      Fin.ext_iff, Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false]
    ring_nf
  all_goals simp only [I_sq, hI3, hI4, hI5, hI6, one_div_sqrt2_sq]
  all_goals ((try rw [eq_sub_of_add_eq hid]); ring)
/-- Outer-product realization of `sigmaGamma (Real.sin θ) m` on `(biorthoPhi θ, biorthoChi θ)`
with corrected factor `ω^{1 - δ_{m2}}` (`CK_ijtp.tex:258`). -/
theorem sigmaGamma_eq_ketBra_biortho {θ : ℝ} (hcos : Real.cos θ ≠ 0) (m : Fin 3) :
    sigmaGamma (Real.sin θ) m =
      (I ^ ((m : ℕ) + 2) / 2 * (if m = 1 then (1 : ℂ) else (Real.cos θ : ℂ))) •
        ∑ j : Fin 2, ∑ k : Fin 2, cCoeff m j k • ketBra (biorthoPhi θ j) (biorthoChi θ k) := by
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hkb : ∀ j k, ketBra (biorthoPhi θ j) (biorthoChi θ k) =
      ((Real.cos θ : ℂ)⁻¹) • ketBra (biorthoPhi θ j) (biorthoChiUnnorm θ k) := fun j k ↦ by
    ext a b; simp only [ketBra_apply, biorthoChi_apply, star_mul, Complex.ofReal_inv, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hkb, smul_comm (cCoeff m _ _) ((Real.cos θ : ℂ)⁻¹), ← Finset.smul_sum, smul_smul]
  have hsum := sum_cCoeff_ketBra_unnorm θ m
  rcases eq_or_ne m 1 with rfl | hm <;> simp only [*, ↓reduceIte] at hsum ⊢
  · rw [mul_one, mul_comm _ (Real.cos θ : ℂ)⁻¹, ← smul_smul, hsum, smul_smul,
      inv_mul_cancel₀ hcos_c, one_smul]
  · rw [one_smul] at hsum; rw [mul_assoc, mul_inv_cancel₀ hcos_c, mul_one, hsum]
/-- Outer-product realization using the unnormalized `biorthoChiUnnorm` (`CK_ijtp.tex:258`). -/
theorem sigmaGamma_eq_ketBra_unnorm {θ : ℝ} (hcos : Real.cos θ ≠ 0) (m : Fin 3) :
    sigmaGamma (Real.sin θ) m = (I ^ ((m : ℕ) + 2) / 2) • ∑ j : Fin 2, ∑ k : Fin 2,
      (cCoeff m j k / (if m = 1 then (Real.cos θ : ℂ) else 1)) •
        ketBra (biorthoPhi θ j) (biorthoChiUnnorm θ k) := by
  have hsum := sum_cCoeff_ketBra_unnorm θ m
  rcases eq_or_ne m 1 with rfl | hm <;> simp only [*, ↓reduceIte] at hsum ⊢
  · have hdiv (j k : Fin 2) : (cCoeff 1 j k / (Real.cos θ : ℂ)) •
        ketBra (biorthoPhi θ j) (biorthoChiUnnorm θ k) = (Real.cos θ : ℂ)⁻¹ •
          (cCoeff 1 j k • ketBra (biorthoPhi θ j) (biorthoChiUnnorm θ k)) := by
      rw [div_eq_mul_inv, mul_comm, smul_smul]
    simp_rw [hdiv, ← Finset.smul_sum]
    rw [smul_comm _ ((Real.cos θ : ℂ)⁻¹), hsum, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hcos), one_smul]
  · simp only [div_one]; simp only [one_smul] at hsum; exact hsum.symm

/-! ### Commutators, Squares, Matrix `LieHom`s, and Non-Vanishing Casimirs -/

section MatrixLie
attribute [local instance 100] LieRing.ofAssociativeRing

/-- `[σ₁^γ, σ₂^γ] = i σ₃^γ`, `[σ₂^γ, σ₃^γ] = i σ₁^γ`, `[σ₃^γ, σ₁^γ] = i (1 - γ²) σ₂^γ`. -/
theorem bracket_sigmaGamma_0_1 (γ : ℂ) :
    ⁅sigmaGamma γ 0, sigmaGamma γ 1⁆ = I • sigmaGamma γ 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem bracket_sigmaGamma_1_2 (γ : ℂ) :
    ⁅sigmaGamma γ 1, sigmaGamma γ 2⁆ = I • sigmaGamma γ 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem bracket_sigmaGamma_2_0 (γ : ℂ) :
    ⁅sigmaGamma γ 2, sigmaGamma γ 0⁆ = (I * (1 - γ ^ 2)) • sigmaGamma γ 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LieRing.of_associative_ring_bracket,
    Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring
/-- Squares `(σ₁^γ)² = ((1 - γ²) / 4) • 1`, `(σ₂^γ)² = (1 / 4) • 1`, and
`(σ₃^γ)² = ((1 - γ²) / 4) • 1`. -/
theorem sigmaGamma_zero_sq (γ : ℂ) :
    sigmaGamma γ 0 ^ 2 = ((1 - γ ^ 2) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring
theorem sigmaGamma_one_sq (γ : ℂ) :
    sigmaGamma γ 1 ^ 2 = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring
theorem sigmaGamma_two_sq (γ : ℂ) :
    sigmaGamma γ 2 ^ 2 = ((1 - γ ^ 2) / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

/-- When `1 - γ² ≠ 0`, `σ₁^γ, σ₂^γ, σ₃^γ` are linearly independent over `ℂ`. -/
theorem linearIndependent_sigmaGamma {γ : ℂ} (hγ : 1 - γ ^ 2 ≠ 0) :
    LinearIndependent ℂ (sigmaGamma γ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hc
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hc
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hc
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    sigmaGamma_zero_apply, sigmaGamma_one_apply, sigmaGamma_two_apply, Fin.isValue, ite_true,
    ite_false, Fin.one_eq_zero_iff, Nat.succ_ne_self, smul_eq_mul, mul_zero,
    add_zero] at h00 h01 h10
  have hc2 : c 2 = I * γ * c 0 := by linear_combination 2 * h00
  have hc0 : c 0 = 0 := (mul_eq_zero.mp (by
    linear_combination (h01 + h10) - I * γ * hc2 - γ ^ 2 * c 0 * I_sq :
      (1 - γ ^ 2) * c 0 = 0)).resolve_left hγ
  rw [hc0, mul_zero] at hc2; rw [hc0, hc2] at h01
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination -2 * h01 : I * c 1 = 0)).resolve_left I_ne_zero
  intro i; fin_cases i <;> [exact hc0; exact hc1; exact hc2]

private lemma li_perm {γ ω : ℂ} (hω : ω ≠ 0) (hωsq : ω ^ 2 = 1 - γ ^ 2)
    (c : Fin 3 → ℂ) (hc : ∀ i, c i ≠ 0) (σ : Fin 3 ≃ Fin 3)
    {M₀ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℂ} (h0 : M₀ = c 0 • sigmaGamma γ (σ 0))
    (h1 : M₁ = c 1 • sigmaGamma γ (σ 1)) (h2 : M₂ = c 2 • sigmaGamma γ (σ 2)) :
    LinearIndependent ℂ ![M₀, M₁, M₂] := by
  let u : Fin 3 → ℂˣ := fun i ↦ Units.mk0 (c i) (hc i)
  convert ((linearIndependent_sigmaGamma (hωsq ▸ pow_ne_zero 2 hω)).comp σ
    σ.injective).units_smul u using 1
  ext i; fin_cases i <;> simp [u, Units.smul_def, h0, h1, h2]
private lemma lie_0_1 {γ : ℂ} (a b c : ℂ) (h : a * b * I = c) :
    ⁅a • sigmaGamma γ 0, b • sigmaGamma γ 1⁆ = c • sigmaGamma γ 2 := by
  rw [lie_smul, smul_lie, bracket_sigmaGamma_0_1, smul_smul, smul_smul, ← h]; congr 1; ring
private lemma lie_1_2 {γ : ℂ} (a b c : ℂ) (h : a * b * I = c) :
    ⁅a • sigmaGamma γ 1, b • sigmaGamma γ 2⁆ = c • sigmaGamma γ 0 := by
  rw [lie_smul, smul_lie, bracket_sigmaGamma_1_2, smul_smul, smul_smul, ← h]; congr 1; ring
private lemma lie_0_2 {γ ω : ℂ} (hωsq : ω ^ 2 = 1 - γ ^ 2) {a b c : ℂ}
    (h : a * b * (-I * ω ^ 2) = c) :
    ⁅a • sigmaGamma γ 0, b • sigmaGamma γ 2⁆ = c • sigmaGamma γ 1 := by
  rw [lie_smul, smul_lie, ← lie_skew, bracket_sigmaGamma_2_0, ← hωsq]
  simp only [smul_neg, smul_smul]; rw [← neg_smul]; congr 1; linear_combination h
private lemma sg0_sq {γ ω : ℂ} (hωsq : ω ^ 2 = 1 - γ ^ 2) (c : ℂ) :
    (c • sigmaGamma γ 0) ^ 2 = (c ^ 2 * ω ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [smul_pow, sigmaGamma_zero_sq, ← hωsq, smul_smul]; congr 1; ring
private lemma sg1_sq {γ : ℂ} (c : ℂ) :
    (c • sigmaGamma γ 1) ^ 2 = (c ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [smul_pow, sigmaGamma_one_sq, smul_smul]; congr 1; ring
private lemma sg2_sq {γ ω : ℂ} (hωsq : ω ^ 2 = 1 - γ ^ 2) (c : ℂ) :
    (c • sigmaGamma γ 2) ^ 2 = (c ^ 2 * ω ^ 2 / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [smul_pow, sigmaGamma_two_sq, ← hωsq, smul_smul]; congr 1; ring
private lemma smul_one_ne_zero {c : ℂ} (hc : c ≠ 0) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
  intro h; have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h; simp [hc] at h0

section Reps
variable (γ ω : ℂ) (hω : ω ≠ 0) (hωsq : ω ^ 2 = 1 - γ ^ 2)

/-- Elliptic `2 × 2` matrix realization of `NormalizedCKLie ℂ .elliptic` (`CK_ijtp.tex:276`). -/
noncomputable def matrixRepElliptic :
    NormalizedCKLie ℂ .elliptic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  liftLieHom ((I / ω) • sigmaGamma γ 0) (I • sigmaGamma γ 1) ((-I / ω) • sigmaGamma γ 2)
    (lie_0_1 (I / ω) I (-I / ω) (by linear_combination (I / ω) * I_sq))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_elliptic, Int.cast_one, smul_smul, neg_one_mul]
        exact lie_0_2 hωsq (by field_simp [hω]; ring_nf; simp [I_sq]))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_elliptic, Int.cast_one, one_smul]
        exact lie_1_2 I (-I / ω) (I / ω) (by linear_combination -ω⁻¹ * I * I_sq))
/-- Hyperbolic `2 × 2` matrix realization of `NormalizedCKLie ℂ .hyperbolic`
(`CK_ijtp.tex:284`). -/
noncomputable def matrixRepHyperbolic :
    NormalizedCKLie ℂ .hyperbolic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  liftLieHom ((I / ω) • sigmaGamma γ 0) (sigmaGamma γ 1) ((-1 / ω) • sigmaGamma γ 2)
    (by simpa [one_smul] using lie_0_1 (I / ω) 1 (-1 / ω) (by linear_combination ω⁻¹ * I_sq))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_hyperbolic, Int.cast_one]
        exact lie_0_2 hωsq (by field_simp [hω]; ring_nf; simp [I_sq]))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_hyperbolic, Int.cast_neg, Int.cast_one]
        simpa [one_smul, neg_smul] using lie_1_2 1 (-1 / ω) (-(I / ω)) (by ring))
/-- Co-hyperbolic `2 × 2` matrix realization of `NormalizedCKLie ℂ .coHyperbolic`
(`CK_ijtp.tex:285`). -/
noncomputable def matrixRepCoHyperbolic :
    NormalizedCKLie ℂ .coHyperbolic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  liftLieHom ((-1 / ω) • sigmaGamma γ 0) (I • sigmaGamma γ 1) ((1 / ω) • sigmaGamma γ 2)
    (lie_0_1 (-1 / ω) I (1 / ω) (by linear_combination -ω⁻¹ * I_sq))
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_coHyperbolic, Int.cast_neg, Int.cast_one, neg_neg,
          one_smul]
        exact lie_0_2 hωsq (by field_simp [hω]))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_coHyperbolic, Int.cast_one, one_smul]
        exact lie_1_2 I (1 / ω) (-1 / ω) (by linear_combination ω⁻¹ * I_sq))
/-- Doubly hyperbolic `2 × 2` matrix realization of `NormalizedCKLie ℂ .doublyHyperbolic`
(`CK_ijtp.tex:286`). -/
noncomputable def matrixRepDoublyHyperbolic :
    NormalizedCKLie ℂ .doublyHyperbolic →ₗ⁅ℂ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  liftLieHom (sigmaGamma γ 1) ((-1 / ω) • sigmaGamma γ 0) ((I / ω) • sigmaGamma γ 2)
    (by rw [lie_smul, ← lie_skew, bracket_sigmaGamma_0_1, smul_neg, smul_smul, ← neg_smul]
        congr 1; ring)
    (by rw [CKType.coeff₂_eq_intCast, CKType.κ₂_doublyHyperbolic, Int.cast_neg, Int.cast_one,
          neg_neg, one_smul]
        simpa [one_smul] using lie_1_2 1 (I / ω) (-1 / ω) (by linear_combination ω⁻¹ * I_sq))
    (by rw [CKType.coeff₁_eq_intCast, CKType.κ₁_doublyHyperbolic, Int.cast_neg, Int.cast_one]
        exact lie_0_2 hωsq (by field_simp [hω]; ring_nf; simp [I_sq]))

theorem matrixRepElliptic_apply (x : NormalizedCKLie ℂ .elliptic) :
    matrixRepElliptic γ ω hω hωsq x = x.coordJ • ((I / ω) • sigmaGamma γ 0) +
      x.coordP₁ • (I • sigmaGamma γ 1) + x.coordP₂ • ((-I / ω) • sigmaGamma γ 2) :=
  liftLieHom_apply _ _ _ _ _ _ x
theorem matrixRepHyperbolic_apply (x : NormalizedCKLie ℂ .hyperbolic) :
    matrixRepHyperbolic γ ω hω hωsq x = x.coordJ • ((I / ω) • sigmaGamma γ 0) +
      x.coordP₁ • sigmaGamma γ 1 + x.coordP₂ • ((-1 / ω) • sigmaGamma γ 2) :=
  liftLieHom_apply _ _ _ _ _ _ x
theorem matrixRepCoHyperbolic_apply (x : NormalizedCKLie ℂ .coHyperbolic) :
    matrixRepCoHyperbolic γ ω hω hωsq x = x.coordJ • ((-1 / ω) • sigmaGamma γ 0) +
      x.coordP₁ • (I • sigmaGamma γ 1) + x.coordP₂ • ((1 / ω) • sigmaGamma γ 2) :=
  liftLieHom_apply _ _ _ _ _ _ x
theorem matrixRepDoublyHyperbolic_apply (x : NormalizedCKLie ℂ .doublyHyperbolic) :
    matrixRepDoublyHyperbolic γ ω hω hωsq x = x.coordJ • sigmaGamma γ 1 +
      x.coordP₁ • ((-1 / ω) • sigmaGamma γ 0) + x.coordP₂ • ((I / ω) • sigmaGamma γ 2) :=
  liftLieHom_apply _ _ _ _ _ _ x

theorem matrixRepElliptic_genJ :
    matrixRepElliptic γ ω hω hωsq genJ = (I / ω) • sigmaGamma γ 0 := by simp [matrixRepElliptic]
theorem matrixRepElliptic_genP₁ :
    matrixRepElliptic γ ω hω hωsq genP₁ = I • sigmaGamma γ 1 := by simp [matrixRepElliptic]
theorem matrixRepElliptic_genP₂ :
    matrixRepElliptic γ ω hω hωsq genP₂ = (-I / ω) • sigmaGamma γ 2 := by simp [matrixRepElliptic]
theorem matrixRepHyperbolic_genJ : matrixRepHyperbolic γ ω hω hωsq genJ =
    (I / ω) • sigmaGamma γ 0 := by simp [matrixRepHyperbolic]
theorem matrixRepHyperbolic_genP₁ :
    matrixRepHyperbolic γ ω hω hωsq genP₁ = sigmaGamma γ 1 := by simp [matrixRepHyperbolic]
theorem matrixRepHyperbolic_genP₂ : matrixRepHyperbolic γ ω hω hωsq genP₂ =
    (-1 / ω) • sigmaGamma γ 2 := by simp [matrixRepHyperbolic]
theorem matrixRepCoHyperbolic_genJ : matrixRepCoHyperbolic γ ω hω hωsq genJ =
    (-1 / ω) • sigmaGamma γ 0 := by simp [matrixRepCoHyperbolic]
theorem matrixRepCoHyperbolic_genP₁ : matrixRepCoHyperbolic γ ω hω hωsq genP₁ =
    I • sigmaGamma γ 1 := by simp [matrixRepCoHyperbolic]
theorem matrixRepCoHyperbolic_genP₂ : matrixRepCoHyperbolic γ ω hω hωsq genP₂ =
    (1 / ω) • sigmaGamma γ 2 := by simp [matrixRepCoHyperbolic]
theorem matrixRepDoublyHyperbolic_genJ : matrixRepDoublyHyperbolic γ ω hω hωsq genJ =
    sigmaGamma γ 1 := by simp [matrixRepDoublyHyperbolic]
theorem matrixRepDoublyHyperbolic_genP₁ : matrixRepDoublyHyperbolic γ ω hω hωsq genP₁ =
    (-1 / ω) • sigmaGamma γ 0 := by simp [matrixRepDoublyHyperbolic]
theorem matrixRepDoublyHyperbolic_genP₂ : matrixRepDoublyHyperbolic γ ω hω hωsq genP₂ =
    (I / ω) • sigmaGamma γ 2 := by simp [matrixRepDoublyHyperbolic]

/-- Injectivity of all four `2 × 2` matrix representations. -/
theorem injective_matrixRepElliptic : Function.Injective (matrixRepElliptic γ ω hω hωsq) :=
  injective_liftLieHom_of_linearIndependent _ _ _ _ _ _ (li_perm hω hωsq ![I / ω, I, -I / ω]
    (fun i ↦ by fin_cases i <;> simp [I_ne_zero, hω]) (Equiv.refl _) rfl rfl rfl)
theorem injective_matrixRepHyperbolic : Function.Injective (matrixRepHyperbolic γ ω hω hωsq) :=
  injective_liftLieHom_of_linearIndependent _ _ _ _ _ _ (li_perm hω hωsq ![I / ω, 1, -1 / ω]
    (fun i ↦ by fin_cases i <;> simp [I_ne_zero, hω]) (Equiv.refl _) rfl (one_smul ℂ _).symm rfl)
theorem injective_matrixRepCoHyperbolic :
    Function.Injective (matrixRepCoHyperbolic γ ω hω hωsq) :=
  injective_liftLieHom_of_linearIndependent _ _ _ _ _ _ (li_perm hω hωsq ![-1 / ω, I, 1 / ω]
    (fun i ↦ by fin_cases i <;> simp [I_ne_zero, hω]) (Equiv.refl _) rfl rfl rfl)
theorem injective_matrixRepDoublyHyperbolic :
    Function.Injective (matrixRepDoublyHyperbolic γ ω hω hωsq) :=
  injective_liftLieHom_of_linearIndependent _ _ _ _ _ _ (li_perm hω hωsq ![1, -1 / ω, I / ω]
    (fun i ↦ by fin_cases i <;> simp [I_ne_zero, hω])
    (Equiv.swap 0 1) (one_smul ℂ _).symm rfl rfl)

/-- Non-vanishing elliptic, hyperbolic, co-hyperbolic, and doubly hyperbolic matrix Casimirs
`(±3 / 4 : ℂ) • 1` (`CK_ijtp.tex:592`). -/
theorem assocCasimir_matrixRepElliptic :
    assocCasimir (matrixRepElliptic γ ω hω hωsq) = (-3 / 4 : ℂ) • 1 := by
  rw [assocCasimir_elliptic, matrixRepElliptic_genP₁, matrixRepElliptic_genP₂,
    matrixRepElliptic_genJ, sg1_sq, sg2_sq hωsq, sg0_sq hωsq, ← add_smul, ← add_smul]
  congr 1; field_simp [hω]; ring_nf; simp [I_sq]
theorem assocCasimir_matrixRepElliptic_ne_zero :
    assocCasimir (matrixRepElliptic γ ω hω hωsq) ≠ 0 :=
  (assocCasimir_matrixRepElliptic γ ω hω hωsq).symm ▸ smul_one_ne_zero (by norm_num)
theorem assocCasimir_matrixRepHyperbolic :
    assocCasimir (matrixRepHyperbolic γ ω hω hωsq) = (3 / 4 : ℂ) • 1 := by
  rw [assocCasimir_hyperbolic, matrixRepHyperbolic_genP₁, matrixRepHyperbolic_genP₂,
    matrixRepHyperbolic_genJ, sigmaGamma_one_sq, sg2_sq hωsq, sg0_sq hωsq, ← add_smul,
    ← sub_smul]
  congr 1; field_simp [hω]; ring_nf; simp [I_sq]; norm_num
theorem assocCasimir_matrixRepHyperbolic_ne_zero :
    assocCasimir (matrixRepHyperbolic γ ω hω hωsq) ≠ 0 :=
  (assocCasimir_matrixRepHyperbolic γ ω hω hωsq).symm ▸ smul_one_ne_zero (by norm_num)
theorem assocCasimir_matrixRepCoHyperbolic :
    assocCasimir (matrixRepCoHyperbolic γ ω hω hωsq) = (3 / 4 : ℂ) • 1 := by
  rw [assocCasimir_coHyperbolic, matrixRepCoHyperbolic_genP₁, matrixRepCoHyperbolic_genP₂,
    matrixRepCoHyperbolic_genJ, sg1_sq, sg2_sq hωsq, sg0_sq hωsq, ← neg_smul, ← add_smul,
    ← add_smul]
  congr 1; field_simp [hω]; ring_nf; simp [I_sq]; norm_num
theorem assocCasimir_matrixRepCoHyperbolic_ne_zero :
    assocCasimir (matrixRepCoHyperbolic γ ω hω hωsq) ≠ 0 :=
  (assocCasimir_matrixRepCoHyperbolic γ ω hω hωsq).symm ▸ smul_one_ne_zero (by norm_num)
theorem assocCasimir_matrixRepDoublyHyperbolic :
    assocCasimir (matrixRepDoublyHyperbolic γ ω hω hωsq) = (-3 / 4 : ℂ) • 1 := by
  rw [assocCasimir_doublyHyperbolic, matrixRepDoublyHyperbolic_genP₁,
    matrixRepDoublyHyperbolic_genP₂, matrixRepDoublyHyperbolic_genJ, sg0_sq hωsq, sg2_sq hωsq,
    sigmaGamma_one_sq, ← sub_smul, ← sub_smul]
  congr 1; field_simp [hω]; ring_nf; simp [I_sq]; norm_num
theorem assocCasimir_matrixRepDoublyHyperbolic_ne_zero :
    assocCasimir (matrixRepDoublyHyperbolic γ ω hω hωsq) ≠ 0 :=
  (assocCasimir_matrixRepDoublyHyperbolic γ ω hω hωsq).symm ▸ smul_one_ne_zero (by norm_num)
end Reps

/-- Trigonometric identity `cos² θ = 1 - sin² θ` in `ℂ` instantiating `ω² = 1 - γ²`. -/
theorem cos_sq_eq_one_sub_sin_sq (θ : ℝ) : (Real.cos θ : ℂ) ^ 2 = 1 - (Real.sin θ : ℂ) ^ 2 := by
  have hid : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination hid

end MatrixLie
end
end Papers.arxiv_2512_00064
