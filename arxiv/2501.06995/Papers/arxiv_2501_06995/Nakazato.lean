module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajit Sahoo, Narayan Behera,
   "Generalized numerical radius inequalities for certain operator matrices",
   arXiv:2501.06995 (v1), https://arxiv.org/abs/2501.06995. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06995.Defs
public import PaperLib.Analysis.Matrix.CNumericalRange

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Nakazato's `2 × 2` Unitary Normal Form and `q`-Numerical Range Ellipse

This module formalizes Lemma 2.5 (`\label{lem1}`) of Satyajit Sahoo and Narayan Behera,
*Generalized numerical radius inequalities for certain operator matrices* (`arXiv:2501.06995v1`),
citing Nakazato (1994), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2501.06995».nakazatoMatrix`: canonical `2 × 2` equal-diagonal matrix
  `[[γ, a], [b, γ]]` with real off-diagonal entries `a, b`.
- `Papers.«arxiv-2501.06995».qNumericalRange_toEuclideanCLM_of_mem_unitaryOrbit`,
  `Papers.«arxiv-2501.06995».qNumericalRadius_toEuclideanCLM_of_mem_unitaryOrbit`,
  `Papers.«arxiv-2501.06995».qNumericalRange_smul_add_smul_one`,
  `Papers.«arxiv-2501.06995».qNumericalRange_exp_smul_nakazatoMatrix`: unitary-orbit invariance
  and affine covariance for `qNumericalRange` and `qNumericalRadius`.
- `Papers.«arxiv-2501.06995».exists_mem_unitaryOrbit_nakazatoMatrix`: every `2 × 2` complex
  matrix lies in the unitary orbit of `e^{it} • nakazatoMatrix γ a b` with `t ∈ [0, 2π]` and
  `0 ≤ b ≤ a`.
- `Papers.«arxiv-2501.06995».qNumericalRange_nakazatoMatrix`,
  `Papers.«arxiv-2501.06995».exists_nakazato_unitary_and_qNumericalRange`: exact elliptical disk
  formula for $W_q(T)$ when $0 \le q \le 1$.
- `Papers.«arxiv-2501.06995».qNumericalRadius_nakazatoMatrix_real_symm`: closed-form
  `q`-numerical radius `γ * q + a` for real symmetric `2 × 2` matrices `[[γ, a], [a, γ]]`
  (`0 ≤ γ`, `0 ≤ a`, `0 ≤ q ≤ 1`).

## Source correspondence

- `main.tex`, Section 2, Lemma 2.5 (`\label{lem1}`, lines 273–282):
  `exists_mem_unitaryOrbit_nakazatoMatrix`, `qNumericalRange_nakazatoMatrix`,
  `exists_nakazato_unitary_and_qNumericalRange`.

-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2501_06995

/-! ### Nakazato Normal-Form Matrix, Unitary Invariance, and Affine Covariance -/

section BasicAPI

/-- Canonical `2 × 2` complex matrix with equal diagonal `γ` and real off-diagonals `a, b`. -/
def nakazatoMatrix (γ : ℂ) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![γ, (a : ℂ)], ![(b : ℂ), γ]]

theorem nakazatoMatrix_def (γ : ℂ) (a b : ℝ) :
    nakazatoMatrix γ a b = Matrix.of ![![γ, (a : ℂ)], ![(b : ℂ), γ]] :=
  rfl

@[simp, grind =]
theorem nakazatoMatrix_zero_zero (γ : ℂ) (a b : ℝ) : nakazatoMatrix γ a b 0 0 = γ :=
  rfl

@[simp, grind =]
theorem nakazatoMatrix_zero_one (γ : ℂ) (a b : ℝ) : nakazatoMatrix γ a b 0 1 = (a : ℂ) :=
  rfl

@[simp, grind =]
theorem nakazatoMatrix_one_zero (γ : ℂ) (a b : ℝ) : nakazatoMatrix γ a b 1 0 = (b : ℂ) :=
  rfl

@[simp, grind =]
theorem nakazatoMatrix_one_one (γ : ℂ) (a b : ℝ) : nakazatoMatrix γ a b 1 1 = γ :=
  rfl

/-- Splitting off the scalar diagonal `γ • 1` from `nakazatoMatrix γ a b`. -/
theorem nakazatoMatrix_eq_add_smul_one (γ : ℂ) (a b : ℝ) :
    nakazatoMatrix γ a b = nakazatoMatrix 0 a b + γ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Over `H = ℂ`, `scalarOpMatrix M` agrees with `Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M`. -/
theorem scalarOpMatrix_complex_eq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    scalarOpMatrix (H := ℂ) M = Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M := by
  ext x i
  simp [Matrix.mulVec, dotProduct]

/-- Unitary-orbit invariance of `qNumericalRange` for `Matrix.toEuclideanCLM`. -/
theorem qNumericalRange_toEuclideanCLM_of_mem_unitaryOrbit {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂ) {T X : Matrix n n ℂ} (hX : X ∈ T.unitaryOrbit) :
    qNumericalRange q (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) =
      qNumericalRange q (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) T) := by
  obtain ⟨U, hU, rfl⟩ := Matrix.mem_unitaryOrbit_iff.mp hX
  let V : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  have hV :
      (V.symm.toContinuousLinearEquiv.symm : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U := by
    ext x i
    change (V x) i = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) U x) i
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hVs :
      (V.symm.toContinuousLinearEquiv : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ := by
    ext y j
    change (V.symm y) j = (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Uᴴ y) j
    rw [← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hconj :
      ((V.symm.toContinuousLinearEquiv : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) ∘L
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) T ∘L
          (V.symm.toContinuousLinearEquiv.symm :
            EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) =
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (Uᴴ * T * U) := by
    rw [hVs, hV, map_mul, map_mul]
    rfl
  rw [← hconj]
  exact qNumericalRange_toContinuousLinearEquiv_conj q V.symm
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) T)

/-- Unitary-orbit invariance of `qNumericalRadius` for `Matrix.toEuclideanCLM`. -/
theorem qNumericalRadius_toEuclideanCLM_of_mem_unitaryOrbit {n : Type*} [Fintype n] [DecidableEq n]
    (q : ℂ) {T X : Matrix n n ℂ} (hX : X ∈ T.unitaryOrbit) :
    qNumericalRadius q (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X) =
      qNumericalRadius q (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) T) := by
  rw [qNumericalRadius_def, qNumericalRange_toEuclideanCLM_of_mem_unitaryOrbit q hX,
    ← qNumericalRadius_def]

/-- Affine covariance of `qNumericalRange`:
`qNumericalRange q (α • S + β • 1) = (fun w ↦ α * w + β * q) '' qNumericalRange q S`. -/
theorem qNumericalRange_smul_add_smul_one {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (q α β : ℂ) (S : E →L[ℂ] E) :
    qNumericalRange q (α • S + β • (1 : E →L[ℂ] E)) =
      (fun w ↦ α * w + β * q) '' qNumericalRange q S := by
  ext z
  simp only [mem_qNumericalRange_iff, Set.mem_image, add_apply, smul_apply, one_apply_eq_self,
    inner_add_right, inner_smul_right]
  refine ⟨fun ⟨x, y, hx, hy, hxy, hz⟩ ↦ ⟨⟪y, S x⟫_ℂ, ⟨x, y, hx, hy, hxy, rfl⟩, ?_⟩,
    fun ⟨w, ⟨x, y, hx, hy, hxy, hw⟩, hz⟩ ↦ ⟨x, y, hx, hy, hxy, ?_⟩⟩
  · rw [← hz, hxy]
  · rw [← hz, hw, hxy]

/-- Phase and diagonal-shift covariance of `qNumericalRange` for `nakazatoMatrix`. -/
theorem qNumericalRange_exp_smul_nakazatoMatrix (q : ℂ) (t : ℝ) (γ : ℂ) (a b : ℝ) :
    qNumericalRange q
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b)) =
      (fun w ↦ Complex.exp ((t : ℂ) * Complex.I) * (γ * q + w)) ''
        qNumericalRange q (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b)) := by
  have hmat :
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b) =
        Complex.exp ((t : ℂ) * Complex.I) •
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b) +
          (Complex.exp ((t : ℂ) * Complex.I) * γ) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [nakazatoMatrix_eq_add_smul_one, smul_add, smul_smul, map_add, map_smul, map_smul,
      map_one]
  rw [hmat, qNumericalRange_smul_add_smul_one]
  congr 1
  ext w
  ring

end BasicAPI

/-! ### Unitary Normal Form (`2 × 2` Equal-Diagonal Nonnegative Off-Diagonal Reduction) -/

section NormalForm

private lemma swapMat_mem_unitaryGroup :
    (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma diagPhase_mem_unitaryGroup (φ : ℝ) :
    Matrix.diagonal ![1, Complex.exp ((φ : ℂ) * Complex.I)] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have hexp :
      Complex.exp ((φ : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_conj]
    simp [← Complex.exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hexp]

/-- Every `2 × 2` complex matrix is unitarily similar to `e^{it} • nakazatoMatrix γ a b` for
some `t ∈ [0, 2π]`, `γ : ℂ`, and `0 ≤ b ≤ a`. -/
theorem exists_mem_unitaryOrbit_nakazatoMatrix (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (t : ℝ) (γ : ℂ) (a b : ℝ),
      t ∈ Set.Icc 0 (2 * Real.pi) ∧ 0 ≤ b ∧ b ≤ a ∧
        Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b ∈ T.unitaryOrbit := by
  let μ : ℂ := T.trace / 2
  let T₀ : Matrix (Fin 2) (Fin 2) ℂ := T - μ • 1
  have htrT₀ : T₀.trace = 0 := by
    simp only [T₀, μ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  obtain ⟨M₁, hM₁_orb, hM₁_diag⟩ :=
    (Matrix.exists_mem_unitaryOrbit_diag_eq_zero_iff_trace_eq_zero T₀).mpr htrT₀
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
  have hswap : ∃ M₂ ∈ T₀.unitaryOrbit, M₂ 0 0 = 0 ∧ M₂ 1 1 = 0 ∧ ‖M₂ 1 0‖ ≤ ‖M₂ 0 1‖ := by
    by_cases hlt : ‖M₁ 0 1‖ < ‖M₁ 1 0‖
    · refine ⟨Pᴴ * M₁ * P, Matrix.mem_unitaryOrbit_trans hM₁_orb
        (Matrix.mem_unitaryOrbit_iff.mpr ⟨P, swapMat_mem_unitaryGroup, rfl⟩), ?_, ?_, ?_⟩
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, hM₁_diag 1]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two, hM₁_diag 0]
      · have h01 : (Pᴴ * M₁ * P) 0 1 = M₁ 1 0 := by
          simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : (Pᴴ * M₁ * P) 1 0 = M₁ 0 1 := by
          simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h01, h10]
        exact hlt.le
    · exact ⟨M₁, hM₁_orb, hM₁_diag 0, hM₁_diag 1, not_lt.mp hlt⟩
  obtain ⟨M₂, hM₂_orb, hM₂_00, hM₂_11, hM₂_le⟩ := hswap
  set α : ℂ := M₂ 0 1
  set β : ℂ := M₂ 1 0
  set a : ℝ := ‖α‖
  set b : ℝ := ‖β‖
  set θ₁ : ℝ := Complex.arg α
  set θ₂ : ℝ := Complex.arg β
  set φ : ℝ := (θ₂ - θ₁) / 2
  set ψ : ℝ := (θ₁ + θ₂) / 2
  let d : Fin 2 → ℂ := ![1, Complex.exp ((φ : ℂ) * Complex.I)]
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  have hD_mem : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := diagPhase_mem_unitaryGroup φ
  have hα : (a : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) = α := Complex.norm_mul_exp_arg_mul_I α
  have hβ : (b : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) = β := Complex.norm_mul_exp_arg_mul_I β
  have hconj_exp :
      star (Complex.exp ((φ : ℂ) * Complex.I)) = Complex.exp ((-(φ : ℂ)) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have htwo_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set t : ℝ := Int.fract (ψ / (2 * Real.pi)) * (2 * Real.pi)
  have ht_mem : t ∈ Set.Icc 0 (2 * Real.pi) :=
    let hIco := Int.fract_div_mul_self_mem_Ico (2 * Real.pi) ψ htwo_pi_pos
    ⟨hIco.1, hIco.2.le⟩
  have hexp_t : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((ψ : ℂ) * Complex.I) := by
    let k : ℤ := ⌊ψ / (2 * Real.pi)⌋
    have hsum : t + (k : ℝ) * (2 * Real.pi) = ψ := by
      simpa [t, k, zsmul_eq_mul] using
        Int.fract_div_mul_self_add_zsmul_eq (2 * Real.pi) ψ htwo_pi_pos.ne'
    have hsumC : (ψ : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I) := by
      rw [← hsum]; push_cast; ring
    rw [hsumC, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hDM₂D :
      Dᴴ * M₂ * D = Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix 0 a b := by
    have hmul :
        Dᴴ * M₂ * D = Matrix.of fun i j : Fin 2 ↦ star (d i) * M₂ i j * d j := by
      ext i j
      dsimp only [D]
      rw [Matrix.mul_assoc, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Matrix.mul_diagonal]
      simp [Pi.star_apply, mul_assoc]
    rw [hmul]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [d, hM₂_00]
    · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        star_one, one_mul, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
        nakazatoMatrix_zero_one, d]
      change α * Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) * (a : ℂ)
      rw [← hα, hexp_t, mul_assoc, ← Complex.exp_add]
      have harg : (θ₁ : ℂ) * Complex.I + (φ : ℂ) * Complex.I = (ψ : ℂ) * Complex.I := by
        dsimp only [φ, ψ]; push_cast; ring
      rw [harg, mul_comm]
    · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, Matrix.smul_apply, smul_eq_mul,
        nakazatoMatrix_one_zero, d]
      change star (Complex.exp ((φ : ℂ) * Complex.I)) * β =
        Complex.exp ((t : ℂ) * Complex.I) * (b : ℂ)
      rw [hconj_exp, ← hβ, hexp_t, ← mul_assoc, mul_comm (Complex.exp ((-(φ : ℂ)) * Complex.I)) _,
        mul_assoc, ← Complex.exp_add]
      have harg : (-(φ : ℂ)) * Complex.I + (θ₂ : ℂ) * Complex.I = (ψ : ℂ) * Complex.I := by
        dsimp only [φ, ψ]; push_cast; ring
      rw [harg, mul_comm]
    · simp [d, hM₂_11]
  have h_orb_zero :
      Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix 0 a b ∈ T₀.unitaryOrbit := by
    rw [← hDM₂D]
    exact Matrix.mem_unitaryOrbit_trans hM₂_orb
      (Matrix.mem_unitaryOrbit_iff.mpr ⟨D, hD_mem, rfl⟩)
  obtain ⟨U, hU, hU_eq⟩ := Matrix.mem_unitaryOrbit_iff.mp h_orb_zero
  set γ : ℂ := Complex.exp (-(t : ℂ) * Complex.I) * μ
  have hexp_γ : Complex.exp ((t : ℂ) * Complex.I) * γ = μ := by
    dsimp only [γ]; rw [← mul_assoc, ← Complex.exp_add]; simp
  have hU_one : Uᴴ * (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U = μ • 1 := by
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hUTU :
      Uᴴ * T * U = Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b := by
    calc Uᴴ * T * U = Uᴴ * T₀ * U + Uᴴ * (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * U := by
          rw [show T = T₀ + μ • 1 by simp [T₀], Matrix.mul_add, Matrix.add_mul]
      _ = Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix 0 a b + μ • 1 := by
          rw [hU_eq, hU_one]
      _ = Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b := by
          rw [nakazatoMatrix_eq_add_smul_one γ a b, smul_add, smul_smul, hexp_γ]
  exact ⟨t, γ, a, b, ht_mem, norm_nonneg β, hM₂_le,
    Matrix.mem_unitaryOrbit_iff.mpr ⟨U, hU, hUTU⟩⟩

end NormalForm

/-! ### Unit-Pair Parametrization on `EuclideanSpace ℂ (Fin 2)` -/

section UnitPairParametrization

private noncomputable def perpVec (x : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![-star (x 1), star (x 0)]

private lemma norm_sq_fin_two (x : EuclideanSpace ℂ (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma norm_perpVec (x : EuclideanSpace ℂ (Fin 2)) : ‖perpVec x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [norm_sq_fin_two, perpVec, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg,
    norm_star]
  ring

private lemma inner_perpVec_self (x : EuclideanSpace ℂ (Fin 2)) : ⟪perpVec x, x⟫_ℂ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, perpVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg, starRingEnd_self_apply]
  ring

private lemma inner_self_perpVec (x : EuclideanSpace ℂ (Fin 2)) : ⟪x, perpVec x⟫_ℂ = 0 := by
  rw [inner_eq_zero_symm]
  exact inner_perpVec_self x

private lemma eq_inner_perpVec_smul_of_inner_eq_zero {x z : EuclideanSpace ℂ (Fin 2)}
    (hx : ‖x‖ = 1) (hzx : ⟪z, x⟫_ℂ = 0) :
    z = ⟪perpVec x, z⟫_ℂ • perpVec x := by
  have hxx : x 0 * star (x 0) + x 1 * star (x 1) = 1 := by
    have hnorm : ((‖x‖ ^ 2 : ℝ) : ℂ) = (‖x 0‖ ^ 2 : ℝ) + (‖x 1‖ ^ 2 : ℝ) := by
      rw [norm_sq_fin_two]; push_cast; rfl
    have h0 : ((‖x 0‖ ^ 2 : ℝ) : ℂ) = x 0 * star (x 0) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h1 : ((‖x 1‖ ^ 2 : ℝ) : ℂ) = x 1 * star (x 1) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hx, one_pow, Complex.ofReal_one, h0, h1] at hnorm
    exact hnorm.symm
  have hxz : z 0 * star (x 0) + z 1 * star (x 1) = 0 := by
    have hxz0 := inner_eq_zero_symm.mp hzx
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] at hxz0
    simpa only [Complex.star_def] using hxz0
  have hc : ⟪perpVec x, z⟫_ℂ = -z 0 * x 1 + z 1 * x 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, perpVec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg, starRingEnd_self_apply]
    ring
  ext i
  fin_cases i
  · change z 0 = ⟪perpVec x, z⟫_ℂ * (-star (x 1))
    rw [hc]
    linear_combination -z 0 * hxx + x 0 * hxz
  · change z 1 = ⟪perpVec x, z⟫_ℂ * star (x 0)
    rw [hc]
    linear_combination -z 1 * hxx + x 1 * hxz

private lemma inner_nakazatoZero_perpVec (a b q : ℝ) (x : EuclideanSpace ℂ (Fin 2)) (c₀ : ℂ) :
    let p : ℝ := Real.sqrt (1 - q ^ 2)
    let y : EuclideanSpace ℂ (Fin 2) := (q : ℂ) • x + (p : ℂ) • (c₀ • perpVec x)
    ⟪y, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b) x⟫_ℂ =
      (q : ℂ) * ((a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0) +
        (p : ℂ) * star c₀ * ((b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2) := by
  intro p y
  have hMx0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b) x) 0 =
      (a : ℂ) * x 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hMx1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b) x) 1 =
      (b : ℂ) * x 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, hMx0, hMx1]
  simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perpVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

private lemma exists_unit_combo_of_mem_qNumericalRange {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {a b : ℝ} {z : ℂ}
    (hz : z ∈ qNumericalRange (q : ℂ)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b))) :
    ∃ (x : EuclideanSpace ℂ (Fin 2)) (c₀ : ℂ),
      ‖x‖ = 1 ∧ ‖c₀‖ = 1 ∧
        z = (q : ℂ) * ((a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0) +
          (Real.sqrt (1 - q ^ 2) : ℂ) * star c₀ * ((b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2) := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hz
  set p : ℝ := Real.sqrt (1 - q ^ 2)
  have hp_sq : p ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  by_cases hq_eq : q = 1
  · subst hq_eq
    have hp0 : p = 0 := by simp [p]
    have hyx : y = x := by
      simpa using eq_smul_of_norm_eq_one_of_inner_eq hx hy norm_one hxy
    refine ⟨x, 1, hx, norm_one, ?_⟩
    rw [hyx]
    simpa [hp0] using inner_nakazatoZero_perpVec a b 1 x 1
  · have hq_lt : q < 1 := lt_of_le_of_ne hq1 hq_eq
    have hp_pos : 0 < p := Real.sqrt_pos.mpr (by nlinarith)
    have hpc_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    let z_perp : EuclideanSpace ℂ (Fin 2) := (p : ℂ)⁻¹ • (y - (q : ℂ) • x)
    have hzx : ⟪z_perp, x⟫_ℂ = 0 := by
      simp only [z_perp, inner_smul_left, inner_sub_left, hxy, inner_self_eq_norm_sq_to_K, hx,
        RCLike.ofReal_one, one_pow, mul_one, Complex.conj_ofReal, sub_self, mul_zero]
    have hyq_sq : ‖y - (q : ℂ) • x‖ ^ 2 = p ^ 2 := by
      apply Complex.ofReal_injective
      have h1 : ((‖y - (q : ℂ) • x‖ ^ 2 : ℝ) : ℂ) = ⟪y - (q : ℂ) • x, y - (q : ℂ) • x⟫_ℂ := by
        simp [inner_self_eq_norm_sq_to_K]
      have hyx : ⟪x, y⟫_ℂ = (q : ℂ) := by
        rw [← inner_conj_symm, hxy, Complex.conj_ofReal]
      rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hx, hy, hxy, hyx]
      simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.conj_ofReal, Complex.ofReal_pow,
        hp_sq, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hz_norm : ‖z_perp‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
      have hnorm_eq : ‖y - (q : ℂ) • x‖ = p := by nlinarith [norm_nonneg (y - (q : ℂ) • x)]
      rw [hnorm_eq, inv_mul_cancel₀ hp_pos.ne']
    have hz_eq : z_perp = ⟪perpVec x, z_perp⟫_ℂ • perpVec x :=
      eq_inner_perpVec_smul_of_inner_eq_zero hx hzx
    set c₀ : ℂ := ⟪perpVec x, z_perp⟫_ℂ
    have hc₀ : ‖c₀‖ = 1 := by
      have h1 : ‖z_perp‖ = ‖c₀‖ * ‖perpVec x‖ := by rw [hz_eq, norm_smul]
      rw [hz_norm, norm_perpVec x, hx, mul_one] at h1
      exact h1.symm
    have hy_eq : y = (q : ℂ) • x + (p : ℂ) • (c₀ • perpVec x) := by
      rw [← hz_eq]
      dsimp only [z_perp]
      rw [smul_inv_smul₀ hpc_ne]
      abel
    refine ⟨x, c₀, hx, hc₀, ?_⟩
    rw [hy_eq]
    exact inner_nakazatoZero_perpVec a b q x c₀

private lemma mem_qNumericalRange_of_unit_combo {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {a b : ℝ} {x : EuclideanSpace ℂ (Fin 2)} {c₀ : ℂ} (hx : ‖x‖ = 1) (hc₀ : ‖c₀‖ = 1) :
    (q : ℂ) * ((a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0) +
        (Real.sqrt (1 - q ^ 2) : ℂ) * star c₀ * ((b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2) ∈
      qNumericalRange (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b)) := by
  set p : ℝ := Real.sqrt (1 - q ^ 2)
  have hp_sq : p ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  let y : EuclideanSpace ℂ (Fin 2) := (q : ℂ) • x + (p : ℂ) • (c₀ • perpVec x)
  have hyx : ⟪y, x⟫_ℂ = (q : ℂ) := by
    simp only [y, inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one, inner_perpVec_self, mul_zero, add_zero,
      Complex.conj_ofReal]
  have hyy : ⟪y, y⟫_ℂ = 1 := by
    have hcc : star c₀ * c₀ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hc₀, one_pow,
        Complex.ofReal_one]
    have hpp : ⟪perpVec x, perpVec x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_perpVec, hx, RCLike.ofReal_one, one_pow]
    have hxx : ⟪x, x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
    calc ⟪y, y⟫_ℂ
        = ((q : ℂ) * (q : ℂ)) * ⟪x, x⟫_ℂ + ((q : ℂ) * (p : ℂ)) * (c₀ * ⟪x, perpVec x⟫_ℂ) +
            ((p : ℂ) * (q : ℂ)) * (star c₀ * ⟪perpVec x, x⟫_ℂ) +
            ((p : ℂ) * (p : ℂ)) * ((star c₀ * c₀) * ⟪perpVec x, perpVec x⟫_ℂ) := by
          simp only [y, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal]
          rw [← Complex.star_def]
          ring
      _ = ((q ^ 2 + p ^ 2 : ℝ) : ℂ) := by
          rw [hxx, inner_self_perpVec, inner_perpVec_self, hcc, hpp]
          push_cast
          ring
      _ = 1 := by rw [show q ^ 2 + p ^ 2 = 1 by linarith]; simp
  have hy_norm : ‖y‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp ?_
    have hre := congrArg Complex.re hyy
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y] at hre
    simpa [← Complex.ofReal_pow] using hre
  rw [← inner_nakazatoZero_perpVec a b q x c₀]
  exact inner_mem_qNumericalRange _ hx hy_norm hyx

end UnitPairParametrization

/-! ### Ellipse Containment `⊇` via Intermediate-Value Path -/

section EllipseToRange

private lemma norm_sq_complex_of_re_add_im (u v : ℝ) :
    ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + v ^ 2 := by
  have hre : ((u : ℂ) + (v : ℂ) * Complex.I).re = u := by simp
  have him : ((u : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]

private noncomputable def startVec (q r s : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  let τ := Real.sqrt (1 - q ^ 2 * r ^ 2)
  WithLp.toLp 2
    ![(Real.sqrt ((1 - τ) / 2) : ℂ) * Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I),
      (Real.sqrt ((1 + τ) / 2) : ℂ) * Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I)]

private lemma startVec_eval {q a b r s : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    let c := (a + b) / 2
    let d := (a - b) / 2
    let p := Real.sqrt (1 - q ^ 2)
    let x := startVec q r s
    let w₀ : ℂ := ((c + p * d) * (r * Real.cos s) : ℝ) +
      ((d + p * c) * (r * Real.sin s) : ℝ) * Complex.I
    let fx : ℂ := (q : ℂ) * ((a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0)
    let rx : ℝ := p * ‖(b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2‖
    ‖x‖ = 1 ∧
      fx = (q ^ 2 * c * (r * Real.cos s) : ℝ) + (q ^ 2 * d * (r * Real.sin s) : ℝ) * Complex.I ∧
      ‖w₀ - fx‖ ≤ rx := by
  intro c d p x w₀ fx rx
  set τ : ℝ := Real.sqrt (1 - q ^ 2 * r ^ 2)
  set α₀ : ℝ := Real.sqrt ((1 - τ) / 2)
  set α₁ : ℝ := Real.sqrt ((1 + τ) / 2)
  have hq2_le : q ^ 2 ≤ 1 := by nlinarith
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have hqr2 : q ^ 2 * r ^ 2 ≤ 1 := by
    simpa using mul_le_mul hq2_le hr2_le (sq_nonneg r) zero_le_one
  have hτ_nonneg : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ_sq : τ ^ 2 = 1 - q ^ 2 * r ^ 2 := Real.sq_sqrt (by linarith)
  have hτ_le : τ ≤ 1 := Real.sqrt_le_one.mpr (by linarith [mul_nonneg (sq_nonneg q) (sq_nonneg r)])
  have hα₀_sq : α₀ ^ 2 = (1 - τ) / 2 := Real.sq_sqrt (by linarith [hτ_le])
  have hα₁_sq : α₁ ^ 2 = (1 + τ) / 2 := Real.sq_sqrt (by linarith [hτ_nonneg])
  have hα_prod : α₀ * α₁ = q * r / 2 := by
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (by positivity)).mp ?_
    calc (α₀ * α₁) ^ 2 = α₀ ^ 2 * α₁ ^ 2 := by ring
      _ = ((1 - τ) / 2) * ((1 + τ) / 2) := by rw [hα₀_sq, hα₁_sq]
      _ = (1 - τ ^ 2) / 4 := by ring
      _ = (q * r / 2) ^ 2 := by rw [hτ_sq]; ring
  have hx0 : x 0 = (α₀ : ℂ) * Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) := rfl
  have hx1 : x 1 = (α₁ : ℂ) * Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) := rfl
  have hx_norm : ‖x‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp ?_
    rw [norm_sq_fin_two, hx0, hx1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hα₀_sq, hα₁_sq]
    ring
  have hconj_m :
      star (Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  have hconj_p :
      star (Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, mul_neg, neg_mul]
  have hexp_s :
      Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) =
        (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_ms :
      Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) =
        (Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -(s / 2) + -(s / 2) = -s by ring, Complex.ofReal_neg, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have h01 : star (x 0) * x 1 =
      ((q * r / 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I) := by
    rw [hx0, hx1, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj_m]
    calc _
        = ((α₀ * α₁ : ℝ) : ℂ) * (Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_mul]; ring
      _ = ((q * r / 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I) := by
          rw [hα_prod, hexp_s]
  have h10 : star (x 1) * x 0 =
      ((q * r / 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I) := by
    rw [hx0, hx1, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj_p]
    calc _
        = ((α₀ * α₁ : ℝ) : ℂ) * (Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I)) := by
          rw [Complex.ofReal_mul]; ring
      _ = ((q * r / 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I) := by
          rw [hα_prod, hexp_ms]
  have hfx :
      fx = (q ^ 2 * c * (r * Real.cos s) : ℝ) + (q ^ 2 * d * (r * Real.sin s) : ℝ) * Complex.I := by
    dsimp only [fx]
    rw [mul_assoc (a : ℂ), mul_assoc (b : ℂ), h01, h10]
    dsimp only [c, d]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  refine ⟨hx_norm, hfx, ?_⟩
  have hp_sq : p ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp_nonneg : 0 ≤ p := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hdiff_sq :
      ‖w₀ - fx‖ ^ 2 =
        p ^ 2 * r ^ 2 *
          ((p * c + d) ^ 2 * Real.cos s ^ 2 + (c + p * d) ^ 2 * Real.sin s ^ 2) := by
    have hdiff :
        w₀ - fx =
          ((p * (p * c + d) * (r * Real.cos s) : ℝ) : ℂ) +
            ((p * (c + p * d) * (r * Real.sin s) : ℝ) : ℂ) * Complex.I := by
      rw [hfx]
      have hq2 : (q : ℂ) ^ 2 = 1 - (p : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, show q ^ 2 = 1 - p ^ 2 by linarith,
          Complex.ofReal_sub, Complex.ofReal_one]
      dsimp only [w₀]
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
      rw [hq2]
      ring
    rw [hdiff, norm_sq_complex_of_re_add_im]
    ring
  have hbx02 :
      (b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2 =
        ((-(d + c * τ) * Real.cos s : ℝ) : ℂ) +
          ((-(c + d * τ) * Real.sin s : ℝ) : ℂ) * Complex.I := by
    have hx02 :
        x 0 ^ 2 = ((α₀ ^ 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I) := by
      rw [hx0, mul_pow, ← Complex.ofReal_pow,
        sq (Complex.exp (((-(s / 2) : ℝ) : ℂ) * Complex.I)), hexp_ms]
    have hx12 :
        x 1 ^ 2 = ((α₁ ^ 2 : ℝ) : ℂ) * ((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I) := by
      rw [hx1, mul_pow, ← Complex.ofReal_pow,
        sq (Complex.exp (((s / 2 : ℝ) : ℂ) * Complex.I)), hexp_s]
    rw [hx02, hx12, hα₀_sq, hα₁_sq]
    dsimp only [c, d]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hrx_sq :
      rx ^ 2 = p ^ 2 * ((d + c * τ) ^ 2 * Real.cos s ^ 2 + (c + d * τ) ^ 2 * Real.sin s ^ 2) := by
    dsimp only [rx]
    rw [mul_pow, hbx02, norm_sq_complex_of_re_add_im]
    ring
  have hτ_ge : p * r ^ 2 ≤ τ := by
    refine (sq_le_sq₀ (by positivity) hτ_nonneg).mp ?_
    have hq2p2 : q ^ 2 = 1 - p ^ 2 := by linarith
    have h1r : 0 ≤ (1 - r ^ 2) * (1 + p ^ 2 * r ^ 2) := mul_nonneg (by nlinarith) (by positivity)
    rw [hτ_sq, hq2p2]
    linarith
  have htrig : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
  have hgap :
      (d + c * τ) ^ 2 * Real.cos s ^ 2 + (c + d * τ) ^ 2 * Real.sin s ^ 2 -
        r ^ 2 * ((p * c + d) ^ 2 * Real.cos s ^ 2 + (c + p * d) ^ 2 * Real.sin s ^ 2) =
      (c ^ 2 + d ^ 2) * (1 - r ^ 2) + 2 * c * d * (τ - p * r ^ 2) := by
    have hq2p2 : q ^ 2 = 1 - p ^ 2 := by linarith
    have h1 : (d + c * τ) ^ 2 * Real.cos s ^ 2 + (c + d * τ) ^ 2 * Real.sin s ^ 2 -
          r ^ 2 * ((p * c + d) ^ 2 * Real.cos s ^ 2 + (c + p * d) ^ 2 * Real.sin s ^ 2) =
        (c ^ 2 * Real.cos s ^ 2 + d ^ 2 * Real.sin s ^ 2) * (τ ^ 2 - p ^ 2 * r ^ 2) +
          (d ^ 2 * Real.cos s ^ 2 + c ^ 2 * Real.sin s ^ 2) * (1 - r ^ 2) +
          2 * c * d * (τ - p * r ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) := by
      ring
    rw [h1, hτ_sq, hq2p2, htrig]
    have h2 : 1 - (1 - p ^ 2) * r ^ 2 - p ^ 2 * r ^ 2 = 1 - r ^ 2 := by ring
    rw [h2]
    calc (c ^ 2 * Real.cos s ^ 2 + d ^ 2 * Real.sin s ^ 2) * (1 - r ^ 2) +
          (d ^ 2 * Real.cos s ^ 2 + c ^ 2 * Real.sin s ^ 2) * (1 - r ^ 2) +
          2 * c * d * (τ - p * r ^ 2) * 1
        = (c ^ 2 + d ^ 2) * (Real.cos s ^ 2 + Real.sin s ^ 2) * (1 - r ^ 2) +
            2 * c * d * (τ - p * r ^ 2) := by ring
      _ = (c ^ 2 + d ^ 2) * (1 - r ^ 2) + 2 * c * d * (τ - p * r ^ 2) := by rw [htrig, mul_one]
  have hnonneg :
      0 ≤ (d + c * τ) ^ 2 * Real.cos s ^ 2 + (c + d * τ) ^ 2 * Real.sin s ^ 2 -
        r ^ 2 * ((p * c + d) ^ 2 * Real.cos s ^ 2 + (c + p * d) ^ 2 * Real.sin s ^ 2) := by
    rw [hgap]
    have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hτp : 0 ≤ τ - p * r ^ 2 := sub_nonneg.mpr hτ_ge
    positivity
  have hsq_le : ‖w₀ - fx‖ ^ 2 ≤ rx ^ 2 := by
    have hle : r ^ 2 * ((p * c + d) ^ 2 * Real.cos s ^ 2 + (c + p * d) ^ 2 * Real.sin s ^ 2) ≤
        (d + c * τ) ^ 2 * Real.cos s ^ 2 + (c + d * τ) ^ 2 * Real.sin s ^ 2 :=
      sub_nonneg.mp hnonneg
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg p)
    rw [hdiff_sq, hrx_sq]
    linarith [hmul]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

private lemma ellipsePoint_mem_qNumericalRange {q a b r s : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let c := (a + b) / 2
    let d := (a - b) / 2
    let p := Real.sqrt (1 - q ^ 2)
    (r : ℂ) * (((c + p * d) * Real.cos s : ℝ) + ((d + p * c) * Real.sin s : ℝ) * Complex.I) ∈
      qNumericalRange (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b)) := by
  intro c d p
  set X₀ : ℝ := r * Real.cos s
  set Y₀ : ℝ := r * Real.sin s
  set w₀ : ℂ := ((c + p * d) * X₀ : ℝ) + ((d + p * c) * Y₀ : ℝ) * Complex.I
  have hw_eq :
      (r : ℂ) * (((c + p * d) * Real.cos s : ℝ) + ((d + p * c) * Real.sin s : ℝ) * Complex.I) =
        w₀ := by
    dsimp only [w₀, X₀, Y₀]
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    ring
  rw [hw_eq]
  obtain ⟨hx_start_norm, hfx_start, hle_start⟩ :=
    startVec_eval (q := q) (a := a) (b := b) (r := r) (s := s) hq0 hq1 hr0 hr1 hb0 hba
  let x_start : EuclideanSpace ℂ (Fin 2) := startVec q r s
  by_cases hp0 : p = 0
  · have hq_eq : q = 1 := by
      have hp_sq : p ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
      rw [hp0] at hp_sq
      nlinarith
    have hfx_eq :
        (q : ℂ) * ((a : ℂ) * star (x_start 0) * x_start 1 +
          (b : ℂ) * star (x_start 1) * x_start 0) = w₀ := by
      rw [hfx_start, hq_eq]
      apply Complex.ext <;> simp [w₀, X₀, Y₀, c, d, hp0]
    have hmem := mem_qNumericalRange_of_unit_combo (a := a) (b := b) hq0 hq1
      hx_start_norm (norm_one (α := ℂ))
    have hp0_c : (Real.sqrt (1 - q ^ 2) : ℂ) = 0 := by
      rw [show Real.sqrt (1 - q ^ 2) = p from rfl, hp0, Complex.ofReal_zero]
    rw [hp0_c, zero_mul, zero_mul, add_zero, hfx_eq] at hmem
    exact hmem
  · have hp_pos : 0 < p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp0)
    by_cases ha0 : a = 0
    · have hb_zero : b = 0 := by linarith
      have hw0_zero : w₀ = 0 := by simp [w₀, c, d, ha0, hb_zero]
      rw [hw0_zero]
      have hmem := mem_qNumericalRange_of_unit_combo (a := a) (b := b) hq0 hq1
        hx_start_norm (norm_one (α := ℂ))
      simpa [ha0, hb_zero] using hmem
    · have ha_pos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
      have hab_pos : 0 < a + b := by linarith
      set β₀ : ℝ := Real.sqrt (a / (a + b))
      set β₁ : ℝ := Real.sqrt (b / (a + b))
      let x_end₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(β₀ : ℂ), (β₁ : ℂ)]
      have hx_end₀_norm : ‖x_end₀‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [norm_sq_fin_two]
        have h0 : x_end₀ 0 = (β₀ : ℂ) := rfl
        have h1 : x_end₀ 1 = (β₁ : ℂ) := rfl
        rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hab_pos.ne']
      let x_end : EuclideanSpace ℂ (Fin 2) :=
        if x_start + x_end₀ = 0 then Complex.I • x_end₀ else x_end₀
      have hx_end_norm : ‖x_end‖ = 1 := by
        dsimp only [x_end]
        split_ifs
        · rw [norm_smul, Complex.norm_I, one_mul, hx_end₀_norm]
        · exact hx_end₀_norm
      have hx_end_anti : x_start + x_end ≠ 0 := by
        dsimp only [x_end]
        split_ifs with h0
        · intro h1
          have hI : (1 - Complex.I) • x_end₀ = 0 := by
            rw [sub_smul, one_smul]
            calc x_end₀ - Complex.I • x_end₀
                = (x_start + x_end₀) - (x_start + Complex.I • x_end₀) := by abel
              _ = 0 := by rw [h0, h1, sub_zero]
          have h1I : (1 - Complex.I : ℂ) ≠ 0 := by
            intro h; have him := congrArg Complex.im h; simp at him
          have hx0 : x_end₀ = 0 := (smul_eq_zero.mp hI).resolve_left h1I
          rw [hx0, norm_zero] at hx_end₀_norm
          exact zero_ne_one hx_end₀_norm
        · exact h0
      have hx_end_rad : (b : ℂ) * x_end 0 ^ 2 - (a : ℂ) * x_end 1 ^ 2 = 0 := by
        have h_base : (b : ℂ) * x_end₀ 0 ^ 2 - (a : ℂ) * x_end₀ 1 ^ 2 = 0 := by
          have h0 : x_end₀ 0 = (β₀ : ℂ) := rfl
          have h1 : x_end₀ 1 = (β₁ : ℂ) := rfl
          rw [h0, h1, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast; field_simp [hab_pos.ne']; ring
        dsimp only [x_end]
        split_ifs
        · simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Complex.I_sq]
          linear_combination -h_base
        · exact h_base
      let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun x ↦
        (q : ℂ) * ((a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0)
      let R : EuclideanSpace ℂ (Fin 2) → ℝ := fun x ↦
        p * ‖(b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2‖
      let g : EuclideanSpace ℂ (Fin 2) → ℝ := fun x ↦ ‖w₀ - f x‖ - R x
      let v : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦
        ((1 - t : ℝ) : ℂ) • x_start + (t : ℂ) • x_end
      have hv_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ≠ 0 := by
        intro t ht hvt
        have hsmul : ((1 - t : ℝ) : ℂ) • x_start = -((t : ℂ) • x_end) :=
          eq_neg_of_add_eq_zero_left hvt
        have hnorm := congrArg norm hsmul
        rw [norm_smul, norm_neg, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1,
          hx_start_norm, hx_end_norm, mul_one, mul_one] at hnorm
        have ht_half : t = (1 / 2 : ℝ) := by linarith
        have hhalf : ((2⁻¹ : ℝ) : ℂ) • (x_start + x_end) = 0 := by
          have hvt' : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) • x_start + ((1 / 2 : ℝ) : ℂ) • x_end = 0 := by
            rwa [← ht_half]
          have h12 : (1 - (1 / 2 : ℝ)) = (2⁻¹ : ℝ) := by norm_num
          rw [h12, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add] at hvt'
          exact hvt'
        exact hx_end_anti ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
      let xPath : ℝ → EuclideanSpace ℂ (Fin 2) := fun t ↦ ((‖v t‖ : ℂ)⁻¹) • v t
      have hxPath_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖xPath t‖ = 1 := by
        intro t ht
        have hne : ‖v t‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne t ht)
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ hne]
      have hxPath0 : xPath 0 = x_start := by
        dsimp only [xPath, v]
        rw [sub_zero, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero,
          hx_start_norm, Complex.ofReal_one, inv_one, one_smul]
      have hxPath1 : xPath 1 = x_end := by
        dsimp only [xPath, v]
        rw [sub_self, Complex.ofReal_zero, zero_smul, Complex.ofReal_one, one_smul, zero_add,
          hx_end_norm, Complex.ofReal_one, inv_one, one_smul]
      have hv_cont : Continuous v := by fun_prop
      have hinv_cont : ContinuousOn (fun t ↦ (‖v t‖ : ℂ)⁻¹) (Set.Icc 0 1) :=
        ContinuousOn.inv₀ (Complex.continuous_ofReal.comp hv_cont.norm).continuousOn
          fun t ht ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv_ne t ht))
      have hxPath_cont : ContinuousOn xPath (Set.Icc 0 1) :=
        hinv_cont.smul hv_cont.continuousOn
      have hcoord : ∀ i : Fin 2, Continuous fun x : EuclideanSpace ℂ (Fin 2) ↦ x i :=
        fun i ↦ (PiLp.continuous_apply 2 _ i).comp continuous_id
      have hf_cont : Continuous f := by
        refine continuous_const.mul (Continuous.add ?_ ?_)
        · exact (continuous_const.mul (continuous_star.comp (hcoord 0))).mul (hcoord 1)
        · exact (continuous_const.mul (continuous_star.comp (hcoord 1))).mul (hcoord 0)
      have hR_cont : Continuous R :=
        continuous_const.mul (Continuous.norm
          ((continuous_const.mul ((hcoord 0).pow 2)).sub
            (continuous_const.mul ((hcoord 1).pow 2))))
      have hg_cont : Continuous g := (continuous_const.sub hf_cont).norm.sub hR_cont
      have hg0 : g (xPath 0) ≤ 0 := by
        rw [hxPath0]
        exact sub_nonpos.mpr hle_start
      have hg1 : 0 ≤ g (xPath 1) := by
        rw [hxPath1]
        have hRx : R x_end = 0 := by simp [R, hx_end_rad]
        dsimp only [g]
        rw [hRx, sub_zero]
        exact norm_nonneg _
      obtain ⟨t₀, ht₀, hgt₀⟩ :=
        intermediate_value_Icc zero_le_one (hg_cont.comp_continuousOn hxPath_cont) ⟨hg0, hg1⟩
      set x : EuclideanSpace ℂ (Fin 2) := xPath t₀
      have hx_norm : ‖x‖ = 1 := hxPath_norm t₀ ht₀
      have hnorm_eq : ‖w₀ - f x‖ = R x := sub_eq_zero.mp hgt₀
      set zdiff : ℂ := w₀ - f x
      set ξ : ℂ := (b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2
      have hω : ∃ ω : ℂ, ‖ω‖ = 1 ∧ (p : ℂ) * ω * ξ = zdiff := by
        by_cases hξ : ξ = 0
        · have hz0 : zdiff = 0 := norm_eq_zero.mp (by simpa [R, ξ, hξ] using hnorm_eq)
          exact ⟨1, norm_one, by simp [hξ, hz0]⟩
        · have hpξ : (p : ℂ) * ξ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne') hξ
          have hR_ne : p * ‖ξ‖ ≠ 0 := mul_ne_zero hp_pos.ne' (norm_ne_zero_iff.mpr hξ)
          refine ⟨zdiff / ((p : ℂ) * ξ), ?_, ?_⟩
          · rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp_pos.le]
            exact (div_eq_one_iff_eq hR_ne).mpr hnorm_eq
          · calc (p : ℂ) * (zdiff / ((p : ℂ) * ξ)) * ξ
                = zdiff * (((p : ℂ) * ξ) / ((p : ℂ) * ξ)) := by ring
              _ = zdiff := by rw [div_self hpξ, mul_one]
      obtain ⟨ω, hω_norm, hω_eq⟩ := hω
      have hw₀_eq : f x + (p : ℂ) * star (star ω) * ξ = w₀ := by
        rw [star_star, hω_eq]
        ring
      rw [← hw₀_eq]
      exact mem_qNumericalRange_of_unit_combo hq0 hq1 hx_norm (by simpa using hω_norm)

end EllipseToRange

/-! ### Ellipse Containment `⊆` via 3D Orthonormal Frame -/

section RangeToEllipse

private lemma bloch_frame_orthonormal (x₀ x₁ ω : ℂ) (hx : ‖x₀‖ ^ 2 + ‖x₁‖ ^ 2 = 1)
    (hω : ‖ω‖ = 1) :
    let ξ₁ : ℂ := ω * (x₀ ^ 2 - x₁ ^ 2)
    let ξ₂ : ℂ := Complex.I * ω * (x₀ ^ 2 + x₁ ^ 2)
    let η : ℂ := star x₀ * x₁
    let r₁ : Fin 3 → ℝ := ![ξ₁.re, ξ₁.im, 2 * η.re]
    let r₂ : Fin 3 → ℝ := ![ξ₂.re, ξ₂.im, 2 * η.im]
    r₁ ⬝ᵥ r₁ = 1 ∧ r₂ ⬝ᵥ r₂ = 1 ∧ r₁ ⬝ᵥ r₂ = 0 := by
  intro ξ₁ ξ₂ η r₁ r₂
  have hω2 : ‖ω‖ ^ 2 = 1 := by rw [hω, one_pow]
  have hx_re : x₀.re ^ 2 + x₀.im ^ 2 + x₁.re ^ 2 + x₁.im ^ 2 = 1 := by
    have h0 : ‖x₀‖ ^ 2 = x₀.re ^ 2 + x₀.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have h1 : ‖x₁‖ ^ 2 = x₁.re ^ 2 + x₁.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    linarith
  have hnorm_ξ₁ : ξ₁.re ^ 2 + ξ₁.im ^ 2 = ‖x₀ ^ 2 - x₁ ^ 2‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    dsimp only [ξ₁]
    rw [norm_mul, mul_pow, hω2, one_mul]
  have hnorm_ξ₂ : ξ₂.re ^ 2 + ξ₂.im ^ 2 = ‖x₀ ^ 2 + x₁ ^ 2‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    dsimp only [ξ₂]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow, hω2, one_mul]
  have hdot12 :
      ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im =
        (Complex.I * star (x₀ ^ 2 - x₁ ^ 2) * (x₀ ^ 2 + x₁ ^ 2)).re := by
    have hω_mul : star ω * ω = 1 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hω2, Complex.ofReal_one]
    have hst :
        star ξ₁ * ξ₂ = Complex.I * star (x₀ ^ 2 - x₁ ^ 2) * (x₀ ^ 2 + x₁ ^ 2) := by
      dsimp only [ξ₁, ξ₂]
      rw [star_mul']
      linear_combination (Complex.I * star (x₀ ^ 2 - x₁ ^ 2) * (x₀ ^ 2 + x₁ ^ 2)) * hω_mul
    rw [← hst]
    simp [Complex.mul_re]
  have hx1_sq :
      ‖x₀ ^ 2 - x₁ ^ 2‖ ^ 2 + 4 * η.re ^ 2 =
        (x₀.re ^ 2 + x₀.im ^ 2 + x₁.re ^ 2 + x₁.im ^ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [η, Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, sq]
    ring
  have hx2_sq :
      ‖x₀ ^ 2 + x₁ ^ 2‖ ^ 2 + 4 * η.im ^ 2 =
        (x₀.re ^ 2 + x₀.im ^ 2 + x₁.re ^ 2 + x₁.im ^ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [η, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, sq]
    ring
  have hx12_zero :
      (Complex.I * star (x₀ ^ 2 - x₁ ^ 2) * (x₀ ^ 2 + x₁ ^ 2)).re + 4 * η.re * η.im = 0 := by
    simp only [η, Complex.star_def, star_sub, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [r₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc ξ₁.re * ξ₁.re + ξ₁.im * ξ₁.im + 2 * η.re * (2 * η.re)
        = (ξ₁.re ^ 2 + ξ₁.im ^ 2) + 4 * η.re ^ 2 := by ring
      _ = ‖x₀ ^ 2 - x₁ ^ 2‖ ^ 2 + 4 * η.re ^ 2 := by rw [hnorm_ξ₁]
      _ = 1 := by rw [hx1_sq, hx_re, one_pow]
  · simp only [r₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc ξ₂.re * ξ₂.re + ξ₂.im * ξ₂.im + 2 * η.im * (2 * η.im)
        = (ξ₂.re ^ 2 + ξ₂.im ^ 2) + 4 * η.im ^ 2 := by ring
      _ = ‖x₀ ^ 2 + x₁ ^ 2‖ ^ 2 + 4 * η.im ^ 2 := by rw [hnorm_ξ₂]
      _ = 1 := by rw [hx2_sq, hx_re, one_pow]
  · simp only [r₁, r₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im + 2 * η.re * (2 * η.im)
        = (ξ₁.re * ξ₂.re + ξ₁.im * ξ₂.im) + 4 * η.re * η.im := by ring
      _ = 0 := by rw [hdot12, hx12_zero]

private lemma orthonormal_frame_linear_bound {b₁ b₂ r₁ r₂ : Fin 3 → ℝ}
    (hr₁ : r₁ ⬝ᵥ r₁ = 1) (hr₂ : r₂ ⬝ᵥ r₂ = 1) (hr₁₂ : r₁ ⬝ᵥ r₂ = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : (b₁ ⬝ᵥ b₁) * (b₂ ⬝ᵥ b₂) - (b₁ ⬝ᵥ b₂) ^ 2 = M ^ 2) :
    (b₁ ⬝ᵥ r₁ + b₂ ⬝ᵥ r₂) ^ 2 ≤ b₁ ⬝ᵥ b₁ + b₂ ⬝ᵥ b₂ + 2 * M := by
  let r₃ : Fin 3 → ℝ :=
    ![r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1, r₁ 2 * r₂ 0 - r₁ 0 * r₂ 2, r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0]
  have hr₃₁ : r₃ ⬝ᵥ r₁ = 0 := by simp [r₃, dotProduct, Fin.sum_univ_three]; ring
  have hr₃₂ : r₃ ⬝ᵥ r₂ = 0 := by simp [r₃, dotProduct, Fin.sum_univ_three]; ring
  have hr₃₃ : r₃ ⬝ᵥ r₃ = 1 := by
    have hlag : r₃ ⬝ᵥ r₃ = (r₁ ⬝ᵥ r₁) * (r₂ ⬝ᵥ r₂) - (r₁ ⬝ᵥ r₂) ^ 2 := by
      simp [r₃, dotProduct, Fin.sum_univ_three]; ring
    rw [hlag, hr₁, hr₂, hr₁₂]
    norm_num
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![r₁, r₂, r₃]
  have hQQT : Q * Qᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Q, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply]
    · simpa [dotProduct, Fin.sum_univ_three] using hr₁
    · simpa [dotProduct, Fin.sum_univ_three] using hr₁₂
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hr₃₁
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hr₁₂
    · simpa [dotProduct, Fin.sum_univ_three] using hr₂
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hr₃₂
    · simpa [dotProduct, Fin.sum_univ_three] using hr₃₁
    · simpa [dotProduct, Fin.sum_univ_three] using hr₃₂
    · simpa [dotProduct, Fin.sum_univ_three] using hr₃₃
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQT
  let u : Fin 3 → ℝ := Q *ᵥ b₁
  let v : Fin 3 → ℝ := Q *ᵥ b₂
  have hdot (x y : Fin 3 → ℝ) : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
    calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = ((Q *ᵥ x) ᵥ* Q) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
      _ = (Qᵀ *ᵥ (Q *ᵥ x)) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
      _ = ((Qᵀ * Q) *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ y := by rw [hQTQ, Matrix.one_mulVec]
  have hu0 : u 0 = b₁ ⬝ᵥ r₁ := by
    simp [u, Q, dotProduct, Fin.sum_univ_three, mul_comm]
  have hv1 : v 1 = b₂ ⬝ᵥ r₂ := by
    simp [v, Q, dotProduct, Fin.sum_univ_three, mul_comm]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = b₁ ⬝ᵥ b₁ := by
    simpa [u, dotProduct, Fin.sum_univ_three, sq] using hdot b₁ b₁
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = b₂ ⬝ᵥ b₂ := by
    simpa [v, dotProduct, Fin.sum_univ_three, sq] using hdot b₂ b₂
  have huv : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = b₁ ⬝ᵥ b₂ := by
    simpa [u, v, dotProduct, Fin.sum_univ_three] using hdot b₁ b₂
  have hdet_sq : (u 0 * v 1 - u 1 * v 0) ^ 2 ≤ M ^ 2 := by
    rw [← hM, ← hu2, ← hv2, ← huv]
    nlinarith [sq_nonneg (u 0 * v 2 - v 0 * u 2), sq_nonneg (u 1 * v 2 - v 1 * u 2)]
  have hdet_le : u 0 * v 1 - u 1 * v 0 ≤ M := by
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0 - M), hM0]
  rw [← hu0, ← hv1]
  nlinarith [sq_nonneg (u 1 - v 0), sq_nonneg (u 2), sq_nonneg (v 2), hu2, hv2, hdet_le]

private lemma support_ineq_ellipse {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hb0 : 0 ≤ b) (hba : b ≤ a) {z : ℂ}
    (hz : z ∈ qNumericalRange (q : ℂ)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b)))
    (cα sα : ℝ) :
    let c := (a + b) / 2
    let d := (a - b) / 2
    let p := Real.sqrt (1 - q ^ 2)
    (z.re * cα + z.im * sα) ^ 2 ≤ (c + p * d) ^ 2 * cα ^ 2 + (d + p * c) ^ 2 * sα ^ 2 := by
  intro c d p
  obtain ⟨x, c₀, hx, hc₀, hz_eq⟩ := exists_unit_combo_of_mem_qNumericalRange hq0 hq1 hz
  set ω : ℂ := star c₀
  have hω : ‖ω‖ = 1 := by simpa [ω] using hc₀
  have hx2 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
    rw [← norm_sq_fin_two, hx, one_pow]
  set ξ₁ : ℂ := ω * (x 0 ^ 2 - x 1 ^ 2)
  set ξ₂ : ℂ := Complex.I * ω * (x 0 ^ 2 + x 1 ^ 2)
  set η : ℂ := star (x 0) * x 1
  have hz_split :
      z =
        ((q * c * (2 * η.re) : ℝ) : ℂ) + ((q * d * (2 * η.im) : ℝ) : ℂ) * Complex.I +
          (p : ℂ) * ((c : ℂ) * ξ₁ + (d : ℂ) * (Complex.I * ξ₂)) := by
    rw [hz_eq]
    have hη_add :
        (a : ℂ) * star (x 0) * x 1 + (b : ℂ) * star (x 1) * x 0 =
          ((c * (2 * η.re) : ℝ) : ℂ) + ((d * (2 * η.im) : ℝ) : ℂ) * Complex.I := by
      have hconj : star (x 1) * x 0 = star η := by simp [η, mul_comm]
      rw [mul_assoc (a : ℂ), mul_assoc (b : ℂ), show star (x 0) * x 1 = η from rfl, hconj]
      apply Complex.ext <;> simp [c, d] <;> ring
    have hξ_lin :
        ω * ((b : ℂ) * x 0 ^ 2 - (a : ℂ) * x 1 ^ 2) =
          (c : ℂ) * ξ₁ + (d : ℂ) * (Complex.I * ξ₂) := by
      dsimp only [c, d, ξ₁, ξ₂]
      have hII : Complex.I * (Complex.I * ω * (x 0 ^ 2 + x 1 ^ 2)) =
          -ω * (x 0 ^ 2 + x 1 ^ 2) := by
        calc Complex.I * (Complex.I * ω * (x 0 ^ 2 + x 1 ^ 2))
            = Complex.I ^ 2 * ω * (x 0 ^ 2 + x 1 ^ 2) := by ring
          _ = -ω * (x 0 ^ 2 + x 1 ^ 2) := by rw [Complex.I_sq]; ring
      rw [hII]
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ofNat]
      ring
    rw [hη_add, mul_assoc (p : ℂ), hξ_lin]
    simp only [Complex.ofReal_mul]
    ring
  have hz_re : z.re = q * c * (2 * η.re) + p * (c * ξ₁.re - d * ξ₂.im) := by
    rw [hz_split]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    ring
  have hz_im : z.im = q * d * (2 * η.im) + p * (c * ξ₁.im + d * ξ₂.re) := by
    rw [hz_split]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
    ring
  let r₁ : Fin 3 → ℝ := ![ξ₁.re, ξ₁.im, 2 * η.re]
  let r₂ : Fin 3 → ℝ := ![ξ₂.re, ξ₂.im, 2 * η.im]
  obtain ⟨hr₁, hr₂, hr₁₂⟩ := bloch_frame_orthonormal (x 0) (x 1) ω hx2 hω
  let b₁ : Fin 3 → ℝ := ![p * c * cα, p * c * sα, q * c * cα]
  let b₂ : Fin 3 → ℝ := ![p * d * sα, -p * d * cα, q * d * sα]
  have hlin : z.re * cα + z.im * sα = b₁ ⬝ᵥ r₁ + b₂ ⬝ᵥ r₂ := by
    rw [hz_re, hz_im]
    simp only [b₁, b₂, r₁, r₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hpq : p ^ 2 + q ^ 2 = 1 := by rw [Real.sq_sqrt (by nlinarith)]; ring
  have hM0 : 0 ≤ c * d * p * (cα ^ 2 + sα ^ 2) := by positivity
  have hM : (b₁ ⬝ᵥ b₁) * (b₂ ⬝ᵥ b₂) - (b₁ ⬝ᵥ b₂) ^ 2 = (c * d * p * (cα ^ 2 + sα ^ 2)) ^ 2 := by
    simp only [b₁, b₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination c ^ 2 * d ^ 2 * p ^ 2 * (cα ^ 2 + sα ^ 2) ^ 2 * hpq
  have hbound := orthonormal_frame_linear_bound hr₁ hr₂ hr₁₂ hM0 hM
  have hrhs :
      b₁ ⬝ᵥ b₁ + b₂ ⬝ᵥ b₂ + 2 * (c * d * p * (cα ^ 2 + sα ^ 2)) =
        (c + p * d) ^ 2 * cα ^ 2 + (d + p * c) ^ 2 * sα ^ 2 := by
    simp only [b₁, b₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (c ^ 2 * cα ^ 2 + d ^ 2 * sα ^ 2) * hpq
  rw [hlin]
  exact hbound.trans_eq hrhs

private lemma mem_qNumericalRange_subset_ellipse {q a b : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb0 : 0 ≤ b) (hba : b ≤ a) {z : ℂ}
    (hz : z ∈ qNumericalRange (q : ℂ)
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b))) :
    let c := (a + b) / 2
    let d := (a - b) / 2
    let p := Real.sqrt (1 - q ^ 2)
    ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      z = (r : ℂ) *
        (((c + p * d) * Real.cos s : ℝ) + ((d + p * c) * Real.sin s : ℝ) * Complex.I) := by
  intro c d p
  set A : ℝ := c + p * d
  set B : ℝ := d + p * c
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hd0 : 0 ≤ d := by dsimp only [d]; linarith
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  by_cases ha0 : a = 0
  · have hb_zero : b = 0 := by linarith
    have hM0 : nakazatoMatrix 0 a b = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb_zero]
    have hz0 : z = 0 := by obtain ⟨x, y, -, -, -, rfl⟩ := hz; simp [hM0]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, by positivity⟩, by simp [hz0]⟩
  · have ha_pos : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm ha0)
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    by_cases hB0_eq : B = 0
    · have hp_zero : p = 0 := by
        by_contra hp_ne
        have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne)
        linarith [mul_pos hp_pos hc_pos]
      have hd_zero : d = 0 := by
        dsimp only [B] at hB0_eq
        rw [hp_zero, zero_mul, add_zero] at hB0_eq
        exact hB0_eq
      have him_bound := support_ineq_ellipse hq0 hq1 hb0 hba hz 0 1
      dsimp only at him_bound
      have hz_im : z.im = 0 := by
        have hB_sq : z.im ^ 2 ≤ 0 := by
          have hB_eq : (a - b) / 2 + Real.sqrt (1 - q ^ 2) * ((a + b) / 2) = B := rfl
          simpa [hB_eq, hB0_eq] using him_bound
        nlinarith
      have hre_bound := support_ineq_ellipse hq0 hq1 hb0 hba hz 1 0
      dsimp only at hre_bound
      have hz_re_sq : z.re ^ 2 ≤ A ^ 2 := by
        have hA_eq : (a + b) / 2 + Real.sqrt (1 - q ^ 2) * ((a - b) / 2) = A := rfl
        simpa [hA_eq] using hre_bound
      have hz_re_abs : |z.re| ≤ A := by
        rw [← abs_of_nonneg hA0]
        exact sq_le_sq.mp hz_re_sq
      by_cases hre_nonneg : 0 ≤ z.re
      · refine ⟨z.re / A, ⟨div_nonneg hre_nonneg hA0, (div_le_one hA_pos).mpr ?_⟩,
          0, ⟨le_rfl, by positivity⟩, ?_⟩
        · linarith [le_abs_self z.re]
        · apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
              Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, add_zero, Real.cos_zero, Real.sin_zero]
            exact (div_mul_cancel₀ _ hA_pos.ne').symm
          · simp [hz_im, Real.sin_zero]
      · push Not at hre_nonneg
        refine ⟨-z.re / A, ⟨div_nonneg (by linarith) hA0, (div_le_one hA_pos).mpr ?_⟩,
          Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
        · linarith [neg_le_abs z.re]
        · apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
              Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, add_zero, Real.cos_pi, Real.sin_pi]
            field_simp [hA_pos.ne']
          · simp [hz_im, Real.sin_pi]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB0_eq)
      have hsup := support_ineq_ellipse hq0 hq1 hb0 hba hz (z.re / A ^ 2) (z.im / B ^ 2)
      dsimp only at hsup
      set S : ℝ := (z.re / A) ^ 2 + (z.im / B) ^ 2
      have hS_nonneg : 0 ≤ S := by positivity
      have hS_sq : S ^ 2 ≤ S := by
        have h1 : z.re * (z.re / A ^ 2) + z.im * (z.im / B ^ 2) = S := by
          dsimp only [S]; field_simp [hA_pos.ne', hB_pos.ne']
        have h2 : A ^ 2 * (z.re / A ^ 2) ^ 2 + B ^ 2 * (z.im / B ^ 2) ^ 2 = S := by
          dsimp only [S]; field_simp [hA_pos.ne', hB_pos.ne']
        rw [h1, h2] at hsup
        exact hsup
      have hS_le : S ≤ 1 := by nlinarith
      set r : ℝ := Real.sqrt S
      have hr0 : 0 ≤ r := Real.sqrt_nonneg S
      have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr hS_le
      have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_nonneg
      by_cases hr_zero : r = 0
      · have hS_zero : (z.re / A) ^ 2 + (z.im / B) ^ 2 = 0 := by
          change S = 0; rw [← hr_sq, hr_zero]; norm_num
        have hz_re : z.re = 0 := by
          have h0 : (z.re / A) ^ 2 = 0 :=
            le_antisymm (by linarith [hS_zero, sq_nonneg (z.im / B)]) (sq_nonneg _)
          exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h0)).resolve_right hA_pos.ne'
        have hz_im : z.im = 0 := by
          have h0 : (z.im / B) ^ 2 = 0 :=
            le_antisymm (by linarith [hS_zero, sq_nonneg (z.re / A)]) (sq_nonneg _)
          exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h0)).resolve_right hB_pos.ne'
        have hz0 : z = 0 := Complex.ext hz_re hz_im
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, by positivity⟩, by simp [hz0]⟩
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        set u : ℝ := (z.re / A) / r
        set v : ℝ := (z.im / B) / r
        have huv : u ^ 2 + v ^ 2 = 1 := by
          have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
          calc u ^ 2 + v ^ 2 = ((z.re / A) ^ 2 + (z.im / B) ^ 2) / r ^ 2 := by
                dsimp only [u, v]; ring
            _ = S / r ^ 2 := rfl
            _ = 1 := by rw [← hr_sq, div_self hr2_ne]
        let ζ : ℂ := ⟨u, v⟩
        have hζ_norm : ‖ζ‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg ζ) zero_le_one).mp ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simpa [ζ, sq] using huv
        set θ : ℝ := Complex.arg ζ
        have hcos : Real.cos θ = u := by
          simpa [θ, hζ_norm, ζ] using Complex.norm_mul_cos_arg ζ
        have hsin : Real.sin θ = v := by
          simpa [θ, hζ_norm, ζ] using Complex.norm_mul_sin_arg ζ
        let s : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
        have hs_mem : s ∈ Set.Icc 0 (2 * Real.pi) := by
          have hlt := Complex.neg_pi_lt_arg ζ
          have hle := Complex.arg_le_pi ζ
          dsimp only [s]
          split_ifs with hθ
          · exact ⟨hθ, by linarith [Real.pi_pos]⟩
          · push Not at hθ
            exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have hcos_s : Real.cos s = u := by
          dsimp only [s]; split_ifs
          · exact hcos
          · rw [Real.cos_add_two_pi, hcos]
        have hsin_s : Real.sin s = v := by
          dsimp only [s]; split_ifs
          · exact hsin
          · rw [Real.sin_add_two_pi, hsin]
        refine ⟨r, ⟨hr0, hr1⟩, s, hs_mem, ?_⟩
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, zero_mul, add_zero, hcos_s, u]
          field_simp [hA_pos.ne', hr_pos.ne']
        · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.add_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_one, mul_zero,
            zero_mul, zero_add, add_zero, hsin_s, v]
          field_simp [hB_pos.ne', hr_pos.ne']

end RangeToEllipse

/-! ### Main Theorem and Section 4 Corollaries -/

section MainTheorem

/-- Exact elliptical `q`-numerical range formula for `nakazatoMatrix 0 a b` with `0 ≤ b ≤ a` and
`0 ≤ q ≤ 1`. -/
theorem qNumericalRange_nakazatoMatrix_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    qNumericalRange (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b)) =
      {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        z = (r : ℂ) *
          ((((a + b) / 2 + Real.sqrt (1 - q ^ 2) * ((a - b) / 2)) * Real.cos s : ℝ) +
            (((a - b) / 2 + Real.sqrt (1 - q ^ 2) * ((a + b) / 2)) * Real.sin s : ℝ) *
              Complex.I)} := by
  ext z
  refine ⟨fun hz ↦ mem_qNumericalRange_subset_ellipse hq0 hq1 hb0 hba hz, ?_⟩
  rintro ⟨r, hr, s, hs, rfl⟩
  exact ellipsePoint_mem_qNumericalRange hq0 hq1 hb0 hba hr.1 hr.2

/-- Exact shifted elliptical `q`-numerical range formula for `nakazatoMatrix γ a b` with `γ : ℂ`,
`0 ≤ b ≤ a`, and `0 ≤ q ≤ 1`. -/
theorem qNumericalRange_nakazatoMatrix {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (γ : ℂ) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    qNumericalRange (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix γ a b)) =
      {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        z = γ * (q : ℂ) + (r : ℂ) *
          ((((a + b) / 2 + Real.sqrt (1 - q ^ 2) * ((a - b) / 2)) * Real.cos s : ℝ) +
            (((a - b) / 2 + Real.sqrt (1 - q ^ 2) * ((a + b) / 2)) * Real.sin s : ℝ) *
              Complex.I)} := by
  have hmat :
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix γ a b) =
        (1 : ℂ) • Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix 0 a b) +
          γ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [nakazatoMatrix_eq_add_smul_one, map_add, map_smul, map_one, one_smul]
  rw [hmat, qNumericalRange_smul_add_smul_one, qNumericalRange_nakazatoMatrix_zero hq0 hq1 hb0 hba]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, one_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨r, hr, s, hs, rfl⟩, rfl⟩
    exact ⟨r, hr, s, hs, add_comm _ _⟩
  · rintro ⟨r, hr, s, hs, rfl⟩
    exact ⟨_, ⟨r, hr, s, hs, rfl⟩, add_comm _ _⟩

/-- Every `2 × 2` complex matrix `T` is unitarily similar to `e^{it} • nakazatoMatrix γ a b`
with `t ∈ [0, 2π]` and `0 ≤ b ≤ a`, and for every `0 ≤ q ≤ 1` its `q`-numerical range equals the
corresponding rotated elliptical disk. -/
theorem exists_nakazato_unitary_and_qNumericalRange {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (t : ℝ) (γ : ℂ) (a b : ℝ),
      t ∈ Set.Icc 0 (2 * Real.pi) ∧ 0 ≤ b ∧ b ≤ a ∧
        Complex.exp ((t : ℂ) * Complex.I) • nakazatoMatrix γ a b ∈ T.unitaryOrbit ∧
        let c := (a + b) / 2
        let d := (a - b) / 2
        let p := Real.sqrt (1 - q ^ 2)
        qNumericalRange (q : ℂ) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) T) =
          (fun z ↦ Complex.exp ((t : ℂ) * Complex.I) * z) ''
            {z : ℂ | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              z = γ * (q : ℂ) + (r : ℂ) *
                (((c + p * d) * Real.cos s : ℝ) + ((d + p * c) * Real.sin s : ℝ) * Complex.I)} := by
  obtain ⟨t, γ, a, b, ht, hb0, hba, horb⟩ := exists_mem_unitaryOrbit_nakazatoMatrix T
  refine ⟨t, γ, a, b, ht, hb0, hba, horb, ?_⟩
  rw [← qNumericalRange_toEuclideanCLM_of_mem_unitaryOrbit (q : ℂ) horb,
    qNumericalRange_exp_smul_nakazatoMatrix, qNumericalRange_nakazatoMatrix_zero hq0 hq1 hb0 hba]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨r, hr, s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨r, hr, s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, s, hs, rfl⟩, rfl⟩

/-- Exact `q`-numerical radius `γ * q + a` for real symmetric `2 × 2` matrices
`[[γ, a], [a, γ]]` with `0 ≤ γ`, `0 ≤ a`, and `0 ≤ q ≤ 1`. -/
theorem qNumericalRadius_nakazatoMatrix_real_symm {q γ a : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 ≤ γ) (ha : 0 ≤ a) :
    qNumericalRadius (q : ℂ)
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix (γ : ℂ) a a)) =
      γ * q + a := by
  have hrange := qNumericalRange_nakazatoMatrix hq0 hq1 (γ : ℂ) ha (le_refl a)
  set p : ℝ := Real.sqrt (1 - q ^ 2)
  have hp_sq : p ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp_le : p ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
  refine le_antisymm ?_ ?_
  · rw [qNumericalRadius_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨z, hz, rfl⟩
    rw [hrange] at hz
    obtain ⟨r, hr, s, -, rfl⟩ := hz
    have hc_eq : (a + a) / 2 = a := by ring
    have hd_eq : (a - a) / 2 = 0 := by ring
    rw [hc_eq, hd_eq, mul_zero, add_zero, zero_add]
    have hell_norm :
        ‖((a * Real.cos s : ℝ) : ℂ) + ((p * a * Real.sin s : ℝ) : ℂ) * Complex.I‖ ≤ a := by
      refine (sq_le_sq₀ (norm_nonneg _) ha).mp ?_
      rw [norm_sq_complex_of_re_add_im]
      calc (a * Real.cos s) ^ 2 + (p * a * Real.sin s) ^ 2
          = a ^ 2 * (Real.cos s ^ 2 + p ^ 2 * Real.sin s ^ 2) := by ring
        _ ≤ a ^ 2 * (Real.cos s ^ 2 + 1 * Real.sin s ^ 2) := by gcongr
        _ = a ^ 2 := by rw [one_mul, Real.cos_sq_add_sin_sq, mul_one]
    calc ‖(γ : ℂ) * (q : ℂ) + (r : ℂ) * (((a * Real.cos s : ℝ) : ℂ) +
            ((p * a * Real.sin s : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖(γ : ℂ) * (q : ℂ)‖ +
            ‖(r : ℂ) * (((a * Real.cos s : ℝ) : ℂ) +
              ((p * a * Real.sin s : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ = γ * q + r * ‖((a * Real.cos s : ℝ) : ℂ) +
            ((p * a * Real.sin s : ℝ) : ℂ) * Complex.I‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hγ, Real.norm_of_nonneg hq0, Real.norm_of_nonneg hr.1]
      _ ≤ γ * q + 1 * a := by gcongr; exact hr.2
      _ = γ * q + a := by ring
  · have hmem : ((γ * q + a : ℝ) : ℂ) ∈
        qNumericalRange (q : ℂ)
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (nakazatoMatrix (γ : ℂ) a a)) := by
      rw [hrange]
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, by positivity⟩, ?_⟩
      simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_self, zero_div,
        Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hle := norm_le_qNumericalRadius_of_mem hmem
    rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle

end MainTheorem

end Papers.arxiv_2501_06995
