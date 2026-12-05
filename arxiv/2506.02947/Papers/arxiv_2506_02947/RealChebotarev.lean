module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02947.RealCosineMinpoly
public import Papers.arxiv_2506_02947.SchurPrerequisites

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Real Versions of Chebotarëv's Theorem

This module formalizes the real Vandermonde and discrete cosine transform versions of
Chebotarëv's theorem from Tarek Emmrich and Stefan Kunis, *Real and finite field versions of
Chebotarëv's theorem* (`arXiv:2506.02947`, version dated `2025-09-30`, Sections 1 and 3):

1. **Chebyshev polynomial substitution `substChebAlgHom`**: the `R`-algebra homomorphism
   `MvPolynomial (Fin l) R →ₐ[R] R[X]` mapping `X j ↦ cosinePhi R (b j)`, its evaluation at `2`
   (yielding `MvPolynomial.eval (fun _ ↦ 2)`), and its evaluation at `realCyclotomicGen p =
   2 * cos(2π/p)` (yielding `2 * cos(2π b_j / p)`).
2. **Real Vandermonde version of Chebotarëv's theorem**:
   - `det_genVandermondeCols_two_mul_cos_ne_zero`: for any odd prime `p ≠ 2`, any injective
     exponent map `a : Fin l → Fin p`, and any injective node map `b : Fin l → Fin ((p - 1) / 2)`,
     the generalized Vandermonde determinant `det (genVandermondeCols a (2 * cos(2π(b_j + 1)/p)))`
     is nonzero.
   - `det_submatrix_realChebotarevVandermonde_ne_zero` and
     `det_submatrix_complexRealVandermonde_ne_zero`: every minor of
     `((ω_p^j + ω_p^{-j})^m)_{j,m=1,...,(p-1)/2}` is nonzero for every prime `p`.
   - `det_submatrix_cosVandermonde_ne_zero`, `det_submatrix_twoCosVandermonde_ne_zero`, and
     `det_submatrix_cosVandermondeZero_ne_zero`: every minor of
     `(cos(2π j / p)^m)_{j,m=1,...,(p-1)/2}` and its zero-based Vandermonde counterpart is nonzero.
3. **Example (`p = 7`)**: all minors of `cosVandermondeZero 7` and `cosVandermonde 7` are nonzero,
   while `cosVandermondeZero 7` is not totally positive (`cos(4π/7) < 0`).
4. **Discrete cosine transform version (`cosineTransformMatrix`)**: every minor of
   `(2 * cos(2π k j / p))_{k,j=1,...,(p-1)/2}` is nonzero, deduced from Chebotarëv's complex theorem
   by symmetric extension.
5. **Complement property for real phase retrieval**: any `m × k` real matrix with `m ≥ 2 * k - 1`
   and all `k × k` minors nonzero satisfies the complement property, specializing to
   `cosVandermonde` and `cosineTransformMatrix`.

## Main declarations

* `Papers.arxiv_2506_02947.substChebAlgHom`,
  `Papers.arxiv_2506_02947.substChebAlgHom_def`,
  `Papers.arxiv_2506_02947.substChebAlgHom_X`,
  `Papers.arxiv_2506_02947.map_substChebAlgHom`,
  `Papers.arxiv_2506_02947.eval_two_substChebAlgHom`,
  `Papers.arxiv_2506_02947.aeval_realCyclotomicGen_substChebAlgHom`.
* `Papers.arxiv_2506_02947.realChebotarevVandermonde`,
  `Papers.arxiv_2506_02947.cosVandermonde`,
  `Papers.arxiv_2506_02947.twoCosVandermonde`,
  `Papers.arxiv_2506_02947.cosVandermondeZero`.
* `Papers.arxiv_2506_02947.det_genVandermondeCols_two_mul_cos_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_realChebotarevVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_complexRealVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_cosVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_twoCosVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_cosVandermondeZero_ne_zero`.
* `Papers.arxiv_2506_02947.witness_cosVandermonde_seven_not_totally_positive`.
* `Papers.arxiv_2506_02947.cosineTransformMatrix`,
  `Papers.arxiv_2506_02947.det_submatrix_cosineTransformMatrix_ne_zero`.
* `Papers.arxiv_2506_02947.complementProperty_of_all_minors_ne_zero`,
  `Papers.arxiv_2506_02947.complementProperty_cosVandermonde`,
  `Papers.arxiv_2506_02947.complementProperty_cosineTransformMatrix`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_iff_complementProperty`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_cosVandermonde`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_chebyshev_cosine`.

## Source correspondence

Source file: `main.tex` (`arXiv:2506.02947`, version 2025-09-30):

* Section 1 (`\label{th:introReal}`, `lines 225–237`):
  `Papers.arxiv_2506_02947.realChebotarevVandermonde`,
  `Papers.arxiv_2506_02947.det_submatrix_realChebotarevVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_complexRealVandermonde_ne_zero`.
* Section 3 (`\label{VandermondeCosine}`, `lines 441–465`):
  `Papers.arxiv_2506_02947.cosVandermonde`,
  `Papers.arxiv_2506_02947.twoCosVandermonde`,
  `Papers.arxiv_2506_02947.substChebAlgHom`,
  `Papers.arxiv_2506_02947.det_genVandermondeCols_two_mul_cos_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_cosVandermonde_ne_zero`,
  `Papers.arxiv_2506_02947.det_submatrix_twoCosVandermonde_ne_zero`.
* Section 3 (Example `p = 7`, `lines 467–477`):
  `Papers.arxiv_2506_02947.cosVandermondeZero`,
  `Papers.arxiv_2506_02947.det_submatrix_cosVandermondeZero_ne_zero`,
  `Papers.arxiv_2506_02947.witness_cosVandermonde_seven_not_totally_positive`.
* Section 3 (`\label{rem:Cos}`, `lines 479–497`):
  `Papers.arxiv_2506_02947.cosineTransformMatrix`,
  `Papers.arxiv_2506_02947.det_submatrix_cosineTransformMatrix_ne_zero`.
* Section 3 (Complement property remark, `line 499`):
  `Papers.arxiv_2506_02947.complementProperty_of_all_minors_ne_zero`,
  `Papers.arxiv_2506_02947.complementProperty_cosVandermonde`,
  `Papers.arxiv_2506_02947.complementProperty_cosineTransformMatrix`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_iff_complementProperty`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_cosVandermonde`,
  `Papers.arxiv_2506_02947.realPhaseRetrieval_chebyshev_cosine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02947

open scoped Matrix Polynomial

/-! ### 1. Chebyshev substitution homomorphism -/

section SubstCheb

/-- The Chebyshev substitution homomorphism `MvPolynomial (Fin l) R →ₐ[R] R[X]` mapping each
variable `X j` to `cosinePhi R (b j)`. -/
noncomputable def substChebAlgHom (R : Type*) [CommRing R] {l : ℕ} (b : Fin l → ℕ) :
    MvPolynomial (Fin l) R →ₐ[R] R[X] :=
  MvPolynomial.aeval fun j ↦ cosinePhi R (b j)

/-- Definitional expansion of `Papers.arxiv_2506_02947.substChebAlgHom`. -/
theorem substChebAlgHom_def (R : Type*) [CommRing R] {l : ℕ} (b : Fin l → ℕ) :
    substChebAlgHom R b = MvPolynomial.aeval fun j ↦ cosinePhi R (b j) :=
  (rfl)

@[simp, grind =]
theorem substChebAlgHom_X (R : Type*) [CommRing R] {l : ℕ} (b : Fin l → ℕ) (j : Fin l) :
    substChebAlgHom R b (MvPolynomial.X j) = cosinePhi R (b j) :=
  MvPolynomial.aeval_X _ j

/-- Coefficient ring homomorphisms commute with `substChebAlgHom`. -/
theorem map_substChebAlgHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {l : ℕ} (b : Fin l → ℕ) (g : MvPolynomial (Fin l) R) :
    Polynomial.map f (substChebAlgHom R b g) = substChebAlgHom S b (MvPolynomial.map f g) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp [substChebAlgHom_def]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp [map_mul, hp]

/-- Because `2` is a common fixed point of every `cosinePhi R k`, evaluating
`substChebAlgHom R b g` at `2` equals `MvPolynomial.eval (fun _ ↦ 2) g`. -/
theorem eval_two_substChebAlgHom {R : Type*} [CommRing R] {l : ℕ} (b : Fin l → ℕ)
    (g : MvPolynomial (Fin l) R) :
    (substChebAlgHom R b g).eval 2 = MvPolynomial.eval (fun _ ↦ (2 : R)) g := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp [substChebAlgHom_def]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    simp [map_mul, Polynomial.eval_mul, eval_two_cosinePhi, hp]

/-- Evaluating `substChebAlgHom ℤ b g` at `realCyclotomicGen p = 2 * cos(2π/p)` agrees with
evaluating `g` at `fun j ↦ 2 * cos(2π (b j) / p)` over `ℝ`. -/
theorem aeval_realCyclotomicGen_substChebAlgHom (p : ℕ) {l : ℕ} (b : Fin l → ℕ)
    (g : MvPolynomial (Fin l) ℤ) :
    Polynomial.aeval (realCyclotomicGen p) (substChebAlgHom ℤ b g) =
      MvPolynomial.eval (fun j ↦ 2 * Real.cos (2 * (b j : ℕ) * Real.pi / p))
        (MvPolynomial.map (Int.castRingHom ℝ) g) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp [substChebAlgHom_def]
  | add p₁ p₂ hp₁ hp₂ =>
    simp [map_add, hp₁, hp₂]
  | mul_X q j hq =>
    simp only [map_mul, hq, substChebAlgHom_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    have hcos : Polynomial.aeval (realCyclotomicGen p) (cosinePhi ℤ (b j)) =
        2 * Real.cos (2 * (b j : ℕ) * Real.pi / p) := by
      have hmap : cosinePhi ℚ (b j) = (cosinePhi ℤ (b j)).map (Int.castRingHom ℚ) :=
        (map_cosinePhi (Int.castRingHom ℚ) (b j)).symm
      rw [← aeval_cosinePhi_realCyclotomicGen p (b j), hmap, Polynomial.aeval_def,
        Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
    rw [hcos]

end SubstCheb

/-! ### 2. Real Vandermonde matrices and Chebotarëv's theorem -/

section RealVandermonde

/-- The real Vandermonde matrix `((2 * cos(2π j / p))^m)_{j, m = 1, …, (p - 1)/2}`. -/
noncomputable def realChebotarevVandermonde (p : ℕ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
    (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1)

/-- Definitional expansion of `Papers.arxiv_2506_02947.realChebotarevVandermonde`. -/
theorem realChebotarevVandermonde_def (p : ℕ) :
    realChebotarevVandermonde p =
      Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
        (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1) :=
  (rfl)

@[simp, grind =]
theorem realChebotarevVandermonde_apply (p : ℕ) (j m : Fin ((p - 1) / 2)) :
    realChebotarevVandermonde p j m =
      (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1) :=
  (rfl)

/-- Over `ℂ`, `realChebotarevVandermonde p j m` equals `(ω_p^(j + 1) + ω_p^(-(j + 1)))^(m + 1)`
for `ω_p = exp(2πi/p)`. -/
theorem complex_realChebotarevVandermonde_apply (p : ℕ) (j m : Fin ((p - 1) / 2)) :
    (realChebotarevVandermonde p j m : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I / p) ^ ((j : ℕ) + 1) +
        (Complex.exp (2 * Real.pi * Complex.I / p))⁻¹ ^ ((j : ℕ) + 1)) ^ ((m : ℕ) + 1) := by
  rw [realChebotarevVandermonde_apply]
  have hcos : ((2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / p) ^ ((j : ℕ) + 1) +
        (Complex.exp (2 * Real.pi * Complex.I / p))⁻¹ ^ ((j : ℕ) + 1) := by
    have h1 : ((2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p) : ℝ) : ℂ) =
        2 * Complex.cos (2 * (((j : ℕ) + 1 : ℕ) : ℂ) * Real.pi / p) := by
      push_cast
      simp
    rw [h1, Complex.cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have ha : (((j : ℕ) + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / p) =
        (2 * (((j : ℕ) + 1 : ℕ) : ℂ) * Real.pi / p) * Complex.I := by
      ring
    have hb : (((j : ℕ) + 1 : ℕ) : ℂ) * -(2 * Real.pi * Complex.I / p) =
        -(2 * (((j : ℕ) + 1 : ℕ) : ℂ) * Real.pi / p) * Complex.I := by
      ring
    rw [ha, hb]
    ring
  rw [Complex.ofReal_pow, hcos]

/-- The cosine Vandermonde matrix `(cos(2π j / p)^m)_{j, m = 1, …, (p - 1)/2}`. -/
noncomputable def cosVandermonde (p : ℕ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
    (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1)

/-- Definitional expansion of `Papers.arxiv_2506_02947.cosVandermonde`. -/
theorem cosVandermonde_def (p : ℕ) :
    cosVandermonde p =
      Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
        (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1) :=
  (rfl)

@[simp, grind =]
theorem cosVandermonde_apply (p : ℕ) (j m : Fin ((p - 1) / 2)) :
    cosVandermonde p j m = (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1) :=
  (rfl)

/-- The zero-based Vandermonde matrix `((2 * cos(2π j / p))^m)` with `j = 1, …, (p - 1)/2` and
`m = 0, …, (p - 1)/2 - 1`. -/
noncomputable def twoCosVandermonde (p : ℕ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
    (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ)

/-- Definitional expansion of `Papers.arxiv_2506_02947.twoCosVandermonde`. -/
theorem twoCosVandermonde_def (p : ℕ) :
    twoCosVandermonde p =
      Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
        (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ) :=
  (rfl)

@[simp, grind =]
theorem twoCosVandermonde_apply (p : ℕ) (j m : Fin ((p - 1) / 2)) :
    twoCosVandermonde p j m = (2 * Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ) :=
  (rfl)

/-- The zero-based cosine Vandermonde matrix `(cos(2π j / p)^m)` with `j = 1, …, (p - 1)/2` and
`m = 0, …, (p - 1)/2 - 1`. -/
noncomputable def cosVandermondeZero (p : ℕ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
    (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ)

/-- Definitional expansion of `Papers.arxiv_2506_02947.cosVandermondeZero`. -/
theorem cosVandermondeZero_def (p : ℕ) :
    cosVandermondeZero p =
      Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
        (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ) :=
  (rfl)

@[simp, grind =]
theorem cosVandermondeZero_apply (p : ℕ) (j m : Fin ((p - 1) / 2)) :
    cosVandermondeZero p j m = (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ (m : ℕ) :=
  (rfl)

/-- Core real Chebotarëv determinant theorem: for an odd prime `p ≠ 2`, any injective exponent
tuple `a : Fin l → Fin p`, and any injective node tuple `b : Fin l → Fin ((p - 1) / 2)`, the
generalized Vandermonde matrix `genVandermondeCols a (fun j ↦ 2 * cos(2π(b j + 1)/p))` has
nonzero determinant. -/
theorem det_genVandermondeCols_two_mul_cos_ne_zero {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : Fin l → Fin p} {b : Fin l → Fin ((p - 1) / 2)}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (genVandermondeCols a
      (fun j ↦ 2 * Real.cos (2 * ((b j : ℕ) + 1) * Real.pi / p))).det ≠ 0 := by
  let x : Fin l → ℝ := fun j ↦ 2 * Real.cos (2 * ((b j : ℕ) + 1) * Real.pi / p)
  let σ : Equiv.Perm (Fin l) := Tuple.sort a
  have hstrict : StrictMono (a ∘ σ) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp σ.injective)
  let a' : Fin l ↪o Fin p := OrderEmbedding.ofStrictMono (a ∘ σ) hstrict
  have hsub :
      genVandermondeCols a x = (genVandermondeCols a' x).submatrix σ.symm id := by
    ext i j
    simp [a']
  rw [hsub, Matrix.det_permute]
  have hsign : ((Equiv.Perm.sign σ.symm : ℤ) : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Units.ne_zero _)
  refine mul_ne_zero hsign ?_
  rw [det_genVandermondeCols_eq_vandermonde_mul_schur]
  have hvand : (Matrix.vandermonde x).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    refine sub_ne_zero.mpr fun heq ↦ ?_
    have hij_ne : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    have hi_mem : (b i : ℕ) + 1 ∈ Finset.Icc 1 ((p - 1) / 2) := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, by have := (b i).isLt; omega⟩
    have hj_mem : (b j : ℕ) + 1 ∈ Finset.Icc 1 ((p - 1) / 2) := by
      rw [Finset.mem_Icc]
      exact ⟨by omega, by have := (b j).isLt; omega⟩
    have hval_eq : (b j : ℕ) + 1 = (b i : ℕ) + 1 :=
      (strictAntiOn_two_mul_cos_Icc p).injOn hj_mem hi_mem (by simpa [x] using heq)
    exact hij_ne (hb (Fin.ext (by omega))).symm
  refine mul_ne_zero hvand ?_
  intro heval_zero
  let bℕ : Fin l → ℕ := fun j ↦ (b j : ℕ) + 1
  let Q : ℤ[X] := substChebAlgHom ℤ bℕ (schurOfOrderEmb ℤ a')
  have hQ_zero : Polynomial.aeval (realCyclotomicGen p) Q = 0 := by
    rw [show Q = substChebAlgHom ℤ bℕ (schurOfOrderEmb ℤ a') from rfl,
      aeval_realCyclotomicGen_substChebAlgHom, map_schurOfOrderEmb]
    simpa [x, bℕ] using heval_zero
  have hdvd : minpoly ℤ (realCyclotomicGen p) ∣ Q :=
    minpoly.isIntegrallyClosed_dvd (isIntegral_realCyclotomicGen p) hQ_zero
  have hdvd_eval2 : (minpoly ℤ (realCyclotomicGen p)).eval 2 ∣ Q.eval 2 :=
    map_dvd (Polynomial.evalRingHom (2 : ℤ)) hdvd
  rw [eval_two_minpoly_int_realCyclotomicGen hp hp2] at hdvd_eval2
  have hQ_eval2 : Q.eval 2 =
      (2 : ℤ) ^ (YoungDiagram.ofOrderEmb a').card *
        MvPolynomial.eval 1 (schurOfOrderEmb ℤ a') := by
    rw [show Q = substChebAlgHom ℤ bℕ (schurOfOrderEmb ℤ a') from rfl,
      eval_two_substChebAlgHom]
    have hsmul : (fun _ : Fin l ↦ (2 : ℤ)) = fun j ↦ (2 : ℤ) * (1 : Fin l → ℤ) j := by
      ext j
      simp
    rw [hsmul, eval_smul_schurOfOrderEmb]
  rw [hQ_eval2] at hdvd_eval2
  have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hcop : IsCoprime (p : ℤ) ((2 : ℤ) ^ (YoungDiagram.ofOrderEmb a').card) :=
    Nat.isCoprime_iff_coprime.mpr (hcop2.pow_right (YoungDiagram.ofOrderEmb a').card)
  exact not_prime_dvd_eval_one_schurOfOrderEmb_int hp a'
    (hcop.dvd_of_dvd_mul_left hdvd_eval2)

/-- **Real Chebotarëv theorem** (`realChebotarevVandermonde`): for every prime `p`, every square
submatrix of `((2 * cos(2π j / p))^m)_{j, m = 1, …, (p - 1)/2}` has nonzero determinant. -/
theorem det_submatrix_realChebotarevVandermonde_ne_zero {p l : ℕ} (hp : p.Prime)
    {J K : Fin l → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    ((realChebotarevVandermonde p).submatrix J K).det ≠ 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hl0 : l = 0 := by
      by_contra hl
      exact Fin.elim0 (J ⟨0, Nat.pos_of_ne_zero hl⟩)
    subst hl0
    simp
  · have hk_lt : ∀ i, (K i : ℕ) + 1 < p := fun i ↦ by
      have := (K i).isLt
      omega
    let a : Fin l → Fin p := fun i ↦ ⟨(K i : ℕ) + 1, hk_lt i⟩
    have ha : Function.Injective a := fun i j hij ↦
      hK (Fin.ext (by have := congrArg Fin.val hij; dsimp [a] at this; omega))
    have hT :
        ((realChebotarevVandermonde p).submatrix J K)ᵀ =
          genVandermondeCols a
            (fun j ↦ 2 * Real.cos (2 * ((J j : ℕ) + 1) * Real.pi / p)) := by
      ext i j
      simp [a]
    rw [← Matrix.det_transpose, hT]
    exact det_genVandermondeCols_two_mul_cos_ne_zero hp hp2 ha hJ

/-- Complex-expression form of `det_submatrix_realChebotarevVandermonde_ne_zero`: for every prime
`p`, every square submatrix of `((ω_p^j + ω_p^(-j))^m)_{j, m = 1, …, (p - 1)/2}` has nonzero
determinant, where `ω_p = exp(2πi/p)`. -/
theorem det_submatrix_complexRealVandermonde_ne_zero {p l : ℕ} (hp : p.Prime)
    {J K : Fin l → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ((Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
      (ω ^ ((j : ℕ) + 1) + ω⁻¹ ^ ((j : ℕ) + 1)) ^ ((m : ℕ) + 1)).submatrix J K).det ≠ 0 := by
  intro ω
  have heq :
      (Matrix.of fun (j m : Fin ((p - 1) / 2)) ↦
          (ω ^ ((j : ℕ) + 1) + ω⁻¹ ^ ((j : ℕ) + 1)) ^ ((m : ℕ) + 1)).submatrix J K =
        ((realChebotarevVandermonde p).submatrix J K).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply]
    change _ = ((realChebotarevVandermonde p (J i) (K j) : ℝ) : ℂ)
    exact (complex_realChebotarevVandermonde_apply p (J i) (K j)).symm
  rw [heq]
  change ((RingHom.mapMatrix (algebraMap ℝ ℂ))
    ((realChebotarevVandermonde p).submatrix J K)).det ≠ 0
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr
    (det_submatrix_realChebotarevVandermonde_ne_zero hp hJ hK)

/-- **Cosine Vandermonde Chebotarëv theorem**: for every prime `p`, every square submatrix of
`(cos(2π j / p)^m)_{j, m = 1, …, (p - 1)/2}` has nonzero determinant. -/
theorem det_submatrix_cosVandermonde_ne_zero {p l : ℕ} (hp : p.Prime)
    {J K : Fin l → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    ((cosVandermonde p).submatrix J K).det ≠ 0 := by
  let c : Fin l → ℝ := fun m ↦ (1 / 2 : ℝ) ^ ((K m : ℕ) + 1)
  have hmat :
      (cosVandermonde p).submatrix J K =
        ((realChebotarevVandermonde p).submatrix J K) * Matrix.diagonal c := by
    ext i m
    simp only [Matrix.submatrix_apply, cosVandermonde_apply, Matrix.mul_diagonal,
      realChebotarevVandermonde_apply, c]
    rw [← mul_pow]
    congr 1
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (det_submatrix_realChebotarevVandermonde_ne_zero hp hJ hK) ?_
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero _ (by norm_num)

/-- For every prime `p`, every square submatrix of the zero-based Vandermonde matrix
`((2 * cos(2π j / p))^m)` (`j = 1, …, (p - 1)/2`, `m = 0, …, (p - 1)/2 - 1`) has nonzero
determinant. -/
theorem det_submatrix_twoCosVandermonde_ne_zero {p l : ℕ} (hp : p.Prime)
    {J K : Fin l → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    ((twoCosVandermonde p).submatrix J K).det ≠ 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hl0 : l = 0 := by
      by_contra hl
      exact Fin.elim0 (J ⟨0, Nat.pos_of_ne_zero hl⟩)
    subst hl0
    simp
  · have hk_lt : ∀ i, (K i : ℕ) < p := fun i ↦ by
      have := (K i).isLt
      omega
    let a : Fin l → Fin p := fun i ↦ ⟨(K i : ℕ), hk_lt i⟩
    have ha : Function.Injective a := fun i j hij ↦
      hK (Fin.ext (by simpa [a] using congrArg Fin.val hij))
    have hT :
        ((twoCosVandermonde p).submatrix J K)ᵀ =
          genVandermondeCols a
            (fun j ↦ 2 * Real.cos (2 * ((J j : ℕ) + 1) * Real.pi / p)) := by
      ext i j
      simp [a]
    rw [← Matrix.det_transpose, hT]
    exact det_genVandermondeCols_two_mul_cos_ne_zero hp hp2 ha hJ

/-- For every prime `p`, every square submatrix of the zero-based cosine Vandermonde matrix
`(cos(2π j / p)^m)` (`j = 1, …, (p - 1)/2`, `m = 0, …, (p - 1)/2 - 1`) has nonzero determinant. -/
theorem det_submatrix_cosVandermondeZero_ne_zero {p l : ℕ} (hp : p.Prime)
    {J K : Fin l → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    ((cosVandermondeZero p).submatrix J K).det ≠ 0 := by
  let c : Fin l → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (K m : ℕ)
  have hmat :
      (cosVandermondeZero p).submatrix J K =
        ((twoCosVandermonde p).submatrix J K) * Matrix.diagonal c := by
    ext i m
    simp only [Matrix.submatrix_apply, cosVandermondeZero_apply, Matrix.mul_diagonal,
      twoCosVandermonde_apply, c]
    rw [← mul_pow]
    congr 1
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (det_submatrix_twoCosVandermonde_ne_zero hp hJ hK) ?_
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ pow_ne_zero _ (by norm_num)

end RealVandermonde

/-! ### 3. Example (`p = 7`) -/

section WitnessSeven

/-- Example (`p = 7`): all minors of `cosVandermondeZero 7` (and `cosVandermonde 7`) are nonzero,
while `cosVandermondeZero 7` is not totally positive because its `(1, 1)` entry
`cos(4π/7)` is negative. -/
theorem witness_cosVandermonde_seven_not_totally_positive :
    (∀ (l : ℕ) (J K : Fin l → Fin 3), Function.Injective J → Function.Injective K →
      ((cosVandermondeZero 7).submatrix J K).det ≠ 0 ∧
        ((cosVandermonde 7).submatrix J K).det ≠ 0) ∧
      cosVandermondeZero 7 1 1 < 0 ∧ cosVandermonde 7 1 0 < 0 := by
  have hp : Nat.Prime 7 := by decide
  have hcos_neg : Real.cos (4 * Real.pi / 7) < 0 := by
    have hpi2 : Real.pi / 2 < 4 * Real.pi / 7 := by
      have := Real.pi_pos
      linarith
    have hpi : 4 * Real.pi / 7 < Real.pi + Real.pi / 2 := by
      have := Real.pi_pos
      linarith
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hpi2 hpi
  refine ⟨fun l J K hJ hK ↦
    ⟨det_submatrix_cosVandermondeZero_ne_zero hp hJ hK,
      det_submatrix_cosVandermonde_ne_zero hp hJ hK⟩, ?_, ?_⟩
  · simp only [cosVandermondeZero_apply, Fin.val_one, pow_one]
    convert hcos_neg using 2
    ring
  · simp only [cosVandermonde_apply, Fin.val_one, Fin.val_zero, zero_add, pow_one]
    convert hcos_neg using 2
    ring

end WitnessSeven

/-! ### 4. Discrete cosine transform version (`C_{J × K}`) -/

section CosineTransform

/-- The `(p - 1)/2 × (p - 1)/2` discrete cosine matrix
`C = (2 * cos(2π k j / p))_{k, j = 1, …, (p - 1)/2}`. -/
noncomputable def cosineTransformMatrix (p : ℕ) :
    Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun (k j : Fin ((p - 1) / 2)) ↦
    2 * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * ((j : ℕ) + 1) / p)

/-- Definitional expansion of `Papers.arxiv_2506_02947.cosineTransformMatrix`. -/
theorem cosineTransformMatrix_def (p : ℕ) :
    cosineTransformMatrix p =
      Matrix.of fun (k j : Fin ((p - 1) / 2)) ↦
        2 * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * ((j : ℕ) + 1) / p) :=
  (rfl)

@[simp, grind =]
theorem cosineTransformMatrix_apply (p : ℕ) (k j : Fin ((p - 1) / 2)) :
    cosineTransformMatrix p k j =
      2 * Real.cos (2 * Real.pi * ((k : ℕ) + 1) * ((j : ℕ) + 1) / p) :=
  (rfl)

/-- `cosineTransformMatrix p` is symmetric. -/
theorem cosineTransformMatrix_transpose (p : ℕ) :
    (cosineTransformMatrix p)ᵀ = cosineTransformMatrix p := by
  ext k j
  simp [mul_assoc, mul_comm ((k : ℝ) + 1)]

/-- Helper: `ω ^ a + ω⁻¹ ^ a = 2 * cos(2π a / p)` for `ω = exp(2πi/p)`. -/
private lemma exp_add_exp_sub_eq_two_mul_cos (p a : ℕ) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    ω ^ a + ω⁻¹ ^ a = (2 * Real.cos (2 * Real.pi * a / p) : ℝ) := by
  intro ω
  have hcos : ((2 * Real.cos (2 * Real.pi * a / p) : ℝ) : ℂ) =
      2 * Complex.cos (2 * Real.pi * a / p) := by
    push_cast
    simp
  rw [hcos, Complex.cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (a : ℂ) * (2 * Real.pi * Complex.I / p) = (2 * Real.pi * a / p : ℂ) * Complex.I := by
    ring
  have h2 : (a : ℂ) * -(2 * Real.pi * Complex.I / p) = -(2 * Real.pi * a / p : ℂ) * Complex.I := by
    ring
  rw [h1, h2]
  ring

/-- Helper: for `ω` with `ω ^ p = 1` and `m ≤ p`, `ω ^ (p - m) = ω⁻¹ ^ m`. -/
private lemma pow_sub_eq_inv_pow {K : Type*} [Field K] {ω : K} {p : ℕ}
    (hω : ω ^ p = 1) (hω0 : ω ≠ 0) {m : ℕ} (hm : m ≤ p) :
    ω ^ (p - m) = ω⁻¹ ^ m := by
  apply mul_right_cancel₀ (pow_ne_zero m hω0)
  rw [← pow_add, Nat.sub_add_cancel hm, hω, inv_pow, inv_mul_cancel₀ (pow_ne_zero m hω0)]

/-- **Cosine transform Chebotarëv theorem**: for every prime `p`, every square submatrix of
`cosineTransformMatrix p = (2 * cos(2π k j / p))_{k, j = 1, …, (p - 1)/2}` has nonzero
determinant. -/
theorem det_submatrix_cosineTransformMatrix_ne_zero {p s : ℕ} (hp : p.Prime)
    {J K : Fin s → Fin ((p - 1) / 2)} (hJ : Function.Injective J) (hK : Function.Injective K) :
    ((cosineTransformMatrix p).submatrix J K).det ≠ 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hs0 : s = 0 := by
      by_contra hs
      exact Fin.elim0 (J ⟨0, Nat.pos_of_ne_zero hs⟩)
    subst hs0
    simp
  · intro hdet
    obtain ⟨f, hf_ne, hMf⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
    have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hω_pow : ω ^ p = 1 := hω.pow_eq_one
    have hω0 : ω ≠ 0 := hω.ne_zero hp.ne_zero
    let idxVal : (Fin s → Fin ((p - 1) / 2)) → Fin s ⊕ Fin s → ℕ := fun L u ↦
      match u with
      | Sum.inl i => (L i : ℕ) + 1
      | Sum.inr i => p - ((L i : ℕ) + 1)
    have hidxVal_lt : ∀ (L : Fin s → Fin ((p - 1) / 2)) (u : Fin s ⊕ Fin s),
        idxVal L u < p := by
      intro L u
      rcases u with i | i <;> have := (L i).isLt <;> dsimp [idxVal] <;> omega
    let idxOf : (Fin s → Fin ((p - 1) / 2)) → Fin (s + s) → Fin p := fun L t ↦
      ⟨idxVal L (finSumFinEquiv.symm t), hidxVal_lt L (finSumFinEquiv.symm t)⟩
    have hidx_inj : ∀ {L : Fin s → Fin ((p - 1) / 2)},
        Function.Injective L → Function.Injective (idxOf L) := by
      intro L hL t₁ t₂ ht
      apply finSumFinEquiv.symm.injective
      set u₁ := finSumFinEquiv.symm t₁
      set u₂ := finSumFinEquiv.symm t₂
      have hval : idxVal L u₁ = idxVal L u₂ := congrArg Fin.val ht
      rcases u₁ with i₁ | i₁ <;> rcases u₂ with i₂ | i₂
      · dsimp [idxVal] at hval
        exact congrArg Sum.inl (hL (Fin.ext (by omega)))
      · have h1 := (L i₁).isLt
        have h2 := (L i₂).isLt
        dsimp [idxVal] at hval
        omega
      · have h1 := (L i₁).isLt
        have h2 := (L i₂).isLt
        dsimp [idxVal] at hval
        omega
      · dsimp [idxVal] at hval
        exact congrArg Sum.inr (hL (Fin.ext (by omega)))
    let fSymm : Fin (s + s) → ℂ := fun t ↦
      match finSumFinEquiv.symm t with
      | Sum.inl i => (f i : ℂ)
      | Sum.inr i => (f i : ℂ)
    have hfSymm_ne : fSymm ≠ 0 := by
      intro h0
      apply hf_ne
      ext i
      have hi := congrFun h0 (finSumFinEquiv (Sum.inl i))
      simpa [fSymm] using hi
    have hmul_zero :
        ((fourierMatrix p ω).submatrix (idxOf J) (idxOf K)).mulVec fSymm = 0 := by
      ext t
      have hpair : ∀ (r : ℕ) (k : Fin s),
          ω ^ (r * ((K k : ℕ) + 1)) + ω ^ (r * (p - ((K k : ℕ) + 1))) =
            (2 * Real.cos (2 * Real.pi * r * ((K k : ℕ) + 1) / p) : ℝ) := by
        intro r k
        have hle : (K k : ℕ) + 1 ≤ p := by have := (K k).isLt; omega
        have h1 : ω ^ (r * (p - ((K k : ℕ) + 1))) = ω⁻¹ ^ (r * ((K k : ℕ) + 1)) := by
          rw [mul_comm r _, pow_mul, pow_sub_eq_inv_pow hω_pow hω0 hle, ← pow_mul, mul_comm _ r]
        rw [h1, exp_add_exp_sub_eq_two_mul_cos p (r * ((K k : ℕ) + 1))]
        congr 2
        push_cast
        rw [mul_assoc (2 * Real.pi) (r : ℝ) _]
      have hpair_neg : ∀ (r : ℕ) (hr : r ≤ p) (k : Fin s),
          ω ^ ((p - r) * ((K k : ℕ) + 1)) + ω ^ ((p - r) * (p - ((K k : ℕ) + 1))) =
            (2 * Real.cos (2 * Real.pi * r * ((K k : ℕ) + 1) / p) : ℝ) := by
        intro r hr k
        have hle : (K k : ℕ) + 1 ≤ p := by have := (K k).isLt; omega
        have h1 : ω ^ ((p - r) * ((K k : ℕ) + 1)) = ω⁻¹ ^ (r * ((K k : ℕ) + 1)) := by
          rw [pow_mul, pow_sub_eq_inv_pow hω_pow hω0 hr, ← pow_mul, inv_pow, ← inv_pow]
        have h2 : ω ^ ((p - r) * (p - ((K k : ℕ) + 1))) = ω ^ (r * ((K k : ℕ) + 1)) := by
          rw [pow_mul, pow_sub_eq_inv_pow hω_pow hω0 hr, ← pow_mul, mul_comm r _, pow_mul,
            inv_pow, pow_sub_eq_inv_pow hω_pow hω0 hle, ← inv_pow, inv_inv, ← pow_mul,
            mul_comm ((K k : ℕ) + 1) r]
        rw [h1, h2, add_comm, exp_add_exp_sub_eq_two_mul_cos p (r * ((K k : ℕ) + 1))]
        congr 2
        push_cast
        rw [mul_assoc (2 * Real.pi) (r : ℝ) _]
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, fourierMatrix_apply,
        Pi.zero_apply]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have hsum_split : ∀ (r : ℕ)
          (hval : ∀ k : Fin s,
            ω ^ (r * ((K k : ℕ) + 1)) + ω ^ (r * (p - ((K k : ℕ) + 1))) =
              (2 * Real.cos (2 * Real.pi * r * ((K k : ℕ) + 1) / p) : ℝ)),
          (∑ k : Fin s, ω ^ (r * ((K k : ℕ) + 1)) * (f k : ℂ)) +
            (∑ k : Fin s, ω ^ (r * (p - ((K k : ℕ) + 1))) * (f k : ℂ)) =
          ∑ k : Fin s, ((2 * Real.cos (2 * Real.pi * r * ((K k : ℕ) + 1) / p) : ℝ) : ℂ) *
            (f k : ℂ) := by
        intro r hval
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_mul, hval k]
      have hidx_J_symm : ∀ i, finSumFinEquiv.symm t = Sum.inl i →
          (idxOf J t : ℕ) = (J i : ℕ) + 1 := by
        intro i hi
        simp [idxOf, idxVal, hi]
      have hidx_J_symm_inr : ∀ i, finSumFinEquiv.symm t = Sum.inr i →
          (idxOf J t : ℕ) = p - ((J i : ℕ) + 1) := by
        intro i hi
        simp [idxOf, idxVal, hi]
      have hidx_K_inl (x : Fin s) :
          (idxOf K (finSumFinEquiv (Sum.inl x : Fin s ⊕ Fin s)) : ℕ) = (K x : ℕ) + 1 := by
        have hsym_inl : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x : Fin s ⊕ Fin s)) =
            Sum.inl x :=
          finSumFinEquiv.symm_apply_apply (Sum.inl x : Fin s ⊕ Fin s)
        dsimp only [idxOf, idxVal]
        rw [hsym_inl]
      have hidx_K_inr (x : Fin s) :
          (idxOf K (finSumFinEquiv (Sum.inr x : Fin s ⊕ Fin s)) : ℕ) = p - ((K x : ℕ) + 1) := by
        have hsym_inr : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x : Fin s ⊕ Fin s)) =
            Sum.inr x :=
          finSumFinEquiv.symm_apply_apply (Sum.inr x : Fin s ⊕ Fin s)
        dsimp only [idxOf, idxVal]
        rw [hsym_inr]
      have hf_inl (x : Fin s) :
          fSymm (finSumFinEquiv (Sum.inl x : Fin s ⊕ Fin s)) = (f x : ℂ) := by
        have hsym_inl : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x : Fin s ⊕ Fin s)) =
            Sum.inl x :=
          finSumFinEquiv.symm_apply_apply (Sum.inl x : Fin s ⊕ Fin s)
        dsimp only [fSymm]
        rw [hsym_inl]
      have hf_inr (x : Fin s) :
          fSymm (finSumFinEquiv (Sum.inr x : Fin s ⊕ Fin s)) = (f x : ℂ) := by
        have hsym_inr : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr x : Fin s ⊕ Fin s)) =
            Sum.inr x :=
          finSumFinEquiv.symm_apply_apply (Sum.inr x : Fin s ⊕ Fin s)
        dsimp only [fSymm]
        rw [hsym_inr]
      rcases hsym : finSumFinEquiv.symm t with i | i
      · have hj_row : ∑ k : Fin s,
            (2 * Real.cos (2 * Real.pi * ((J i : ℕ) + 1) * ((K k : ℕ) + 1) / p)) * f k = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hMf i
        have hsum_lhs1 :
            (∑ x : Fin s,
              ω ^ ((idxOf J t : ℕ) * (idxOf K (finSumFinEquiv (Sum.inl x)) : ℕ)) *
                fSymm (finSumFinEquiv (Sum.inl x))) =
              ∑ x : Fin s, ω ^ (((J i : ℕ) + 1) * ((K x : ℕ) + 1)) * (f x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hidx_J_symm i hsym, hidx_K_inl x, hf_inl x]
        have hsum_lhs2 :
            (∑ x : Fin s,
              ω ^ ((idxOf J t : ℕ) * (idxOf K (finSumFinEquiv (Sum.inr x)) : ℕ)) *
                fSymm (finSumFinEquiv (Sum.inr x))) =
              ∑ x : Fin s, ω ^ (((J i : ℕ) + 1) * (p - ((K x : ℕ) + 1))) * (f x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hidx_J_symm i hsym, hidx_K_inr x, hf_inr x]
        rw [hsum_lhs1, hsum_lhs2, hsum_split ((J i : ℕ) + 1) (fun k ↦ by
          convert hpair ((J i : ℕ) + 1) k using 3)]
        have hj_rowC :
            ∑ k : Fin s, ((2 * Real.cos (2 * Real.pi * ((J i : ℕ) + 1) * ((K k : ℕ) + 1) / p) :
              ℝ) : ℂ) * (f k : ℂ) = 0 := by
          exact_mod_cast hj_row
        simpa [Nat.cast_add, Nat.cast_one] using hj_rowC
      · have hj_row : ∑ k : Fin s,
            (2 * Real.cos (2 * Real.pi * ((J i : ℕ) + 1) * ((K k : ℕ) + 1) / p)) * f k = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hMf i
        have hle : (J i : ℕ) + 1 ≤ p := by have := (J i).isLt; omega
        have hsum_lhs1 :
            (∑ x : Fin s,
              ω ^ ((idxOf J t : ℕ) * (idxOf K (finSumFinEquiv (Sum.inl x)) : ℕ)) *
                fSymm (finSumFinEquiv (Sum.inl x))) =
              ∑ x : Fin s, ω ^ ((p - ((J i : ℕ) + 1)) * ((K x : ℕ) + 1)) * (f x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hidx_J_symm_inr i hsym, hidx_K_inl x, hf_inl x]
        have hsum_lhs2 :
            (∑ x : Fin s,
              ω ^ ((idxOf J t : ℕ) * (idxOf K (finSumFinEquiv (Sum.inr x)) : ℕ)) *
                fSymm (finSumFinEquiv (Sum.inr x))) =
              ∑ x : Fin s, ω ^ ((p - ((J i : ℕ) + 1)) * (p - ((K x : ℕ) + 1))) * (f x : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hidx_J_symm_inr i hsym, hidx_K_inr x, hf_inr x]
        have hsum_split_neg :
            (∑ k : Fin s, ω ^ ((p - ((J i : ℕ) + 1)) * ((K k : ℕ) + 1)) * (f k : ℂ)) +
              (∑ k : Fin s, ω ^ ((p - ((J i : ℕ) + 1)) * (p - ((K k : ℕ) + 1))) * (f k : ℂ)) =
            ∑ k : Fin s,
              ((2 * Real.cos (2 * Real.pi * ((J i : ℕ) + 1) * ((K k : ℕ) + 1) / p) : ℝ) : ℂ) *
                (f k : ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← add_mul, hpair_neg ((J i : ℕ) + 1) hle k]
          push_cast
          rfl
        rw [hsum_lhs1, hsum_lhs2, hsum_split_neg]
        exact_mod_cast hj_row
    have hdet_zero : ((fourierMatrix p ω).submatrix (idxOf J) (idxOf K)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨fSymm, hfSymm_ne, hmul_zero⟩
    exact chebotarev_complex_fourierMatrix hp (hidx_inj hJ) (hidx_inj hK) hdet_zero

end CosineTransform

/-! ### 5. Complement property for real phase retrieval -/

section ComplementProperty

/-- If an `m × k` real matrix `M` with `2 * k - 1 ≤ m` has every `k × k` minor nonzero, then
for every subset `S ⊆ Fin m`, either the rows indexed by `S` span `Fin k → ℝ` or the rows
indexed by `Sᶜ` span `Fin k → ℝ` (the **complement property**). -/
theorem complementProperty_of_all_minors_ne_zero {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (hm : 2 * k - 1 ≤ m)
    (hmin : ∀ (J : Fin k → Fin m), Function.Injective J →
      (M.submatrix J id).det ≠ 0) :
    ∀ S : Finset (Fin m),
      Submodule.span ℝ (Set.range fun i : S ↦ M i.1) = ⊤ ∨
        Submodule.span ℝ (Set.range fun i : (Sᶜ : Finset (Fin m)) ↦ M i.1) = ⊤ := by
  intro S
  have hcard : k ≤ S.card ∨ k ≤ (Sᶜ : Finset (Fin m)).card := by
    have hsum : S.card + (Sᶜ : Finset (Fin m)).card = m := by
      simp [Finset.card_add_card_compl]
    omega
  have hspan_of_le : ∀ T : Finset (Fin m), k ≤ T.card →
      Submodule.span ℝ (Set.range fun i : T ↦ M i.1) = ⊤ := by
    intro T hkT
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hkT
    let e : Fin k ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let J : Fin k → Fin m := fun i ↦ (e i).1
    have hJ : Function.Injective J := Subtype.val_injective.comp e.injective
    have hdet : (M.submatrix J id).det ≠ 0 := hmin J hJ
    have hli : LinearIndependent ℝ (fun i : Fin k ↦ M (J i)) :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := M.submatrix J id) hdet
    have hspan_J : Submodule.span ℝ (Set.range fun i : Fin k ↦ M (J i)) = ⊤ := by
      by_cases hk0 : k = 0
      · subst hk0
        exact Submodule.eq_top_iff'.mpr fun v ↦
          by simp [Subsingleton.elim v 0]
      · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
        have hfin : Module.finrank ℝ (Fin k → ℝ) = Fintype.card (Fin k) := by simp
        exact hli.span_eq_top_of_card_eq_finrank hfin.symm
    refine top_le_iff.mp ?_
    rw [← hspan_J]
    refine Submodule.span_mono ?_
    rintro v ⟨i, rfl⟩
    exact ⟨⟨(e i).1, hUT (e i).2⟩, rfl⟩
  rcases hcard with h | h
  · left; exact hspan_of_le S h
  · right; exact hspan_of_le Sᶜ h

/-- For a prime `p` and sparsity `k` with `2 * k - 1 ≤ (p - 1) / 2`, the `(p - 1)/2 × k`
leading columns of `cosVandermonde p` satisfy the complement property for real phase retrieval. -/
theorem complementProperty_cosVandermonde {p k : ℕ} (hp : p.Prime)
    (hk_le : k ≤ (p - 1) / 2) (hm : 2 * k - 1 ≤ (p - 1) / 2) :
    let K : Fin k → Fin ((p - 1) / 2) := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hk_le⟩
    let M : Matrix (Fin ((p - 1) / 2)) (Fin k) ℝ := (cosVandermonde p).submatrix id K
    ∀ S : Finset (Fin ((p - 1) / 2)),
      Submodule.span ℝ (Set.range fun i : S ↦ M i.1) = ⊤ ∨
        Submodule.span ℝ (Set.range fun i : (Sᶜ : Finset (Fin ((p - 1) / 2))) ↦ M i.1) = ⊤ := by
  intro K M S
  refine complementProperty_of_all_minors_ne_zero M hm (fun J hJ ↦ ?_) S
  have hK : Function.Injective K := fun i j hij ↦ Fin.ext (by simpa [K] using congrArg Fin.val hij)
  simpa [M, Matrix.submatrix_submatrix] using det_submatrix_cosVandermonde_ne_zero hp hJ hK

/-- For a prime `p` and sparsity `k` with `2 * k - 1 ≤ (p - 1) / 2`, the `(p - 1)/2 × k`
leading columns of `cosineTransformMatrix p` satisfy the complement property for real phase
retrieval. -/
theorem complementProperty_cosineTransformMatrix {p k : ℕ} (hp : p.Prime)
    (hk_le : k ≤ (p - 1) / 2) (hm : 2 * k - 1 ≤ (p - 1) / 2) :
    let K : Fin k → Fin ((p - 1) / 2) := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hk_le⟩
    let M : Matrix (Fin ((p - 1) / 2)) (Fin k) ℝ := (cosineTransformMatrix p).submatrix id K
    ∀ S : Finset (Fin ((p - 1) / 2)),
      Submodule.span ℝ (Set.range fun i : S ↦ M i.1) = ⊤ ∨
        Submodule.span ℝ (Set.range fun i : (Sᶜ : Finset (Fin ((p - 1) / 2))) ↦ M i.1) = ⊤ := by
  intro K M S
  refine complementProperty_of_all_minors_ne_zero M hm (fun J hJ ↦ ?_) S
  have hK : Function.Injective K := fun i j hij ↦ Fin.ext (by simpa [K] using congrArg Fin.val hij)
  simpa [M, Matrix.submatrix_submatrix] using
    det_submatrix_cosineTransformMatrix_ne_zero hp hJ hK

/-- Real phase retrieval uniqueness up to global sign `±1` for an `m × k` real matrix `M` is
equivalent to the complement property. -/
theorem realPhaseRetrieval_iff_complementProperty {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    (∀ x y : Fin k → ℝ, (∀ i : Fin m, |M.mulVec x i| = |M.mulVec y i|) → x = y ∨ x = -y) ↔
      ∀ S : Finset (Fin m),
        Submodule.span ℝ (Set.range fun i : S ↦ M i.1) = ⊤ ∨
          Submodule.span ℝ (Set.range fun i : (Sᶜ : Finset (Fin m)) ↦ M i.1) = ⊤ := by
  have hmulVec_eq_zero_of_span :
      ∀ (T : Finset (Fin m)) (v : Fin k → ℝ),
        Submodule.span ℝ (Set.range fun i : T ↦ M i.1) = ⊤ →
        (∀ i : T, M.mulVec v i.1 = 0) → v = 0 := by
    intro T v hspan hv
    let φ : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ dotProduct w v
        map_add' := fun w₁ w₂ ↦ add_dotProduct w₁ w₂ v
        map_smul' := fun c w ↦ smul_dotProduct c w v }
    have hker : Submodule.span ℝ (Set.range fun i : T ↦ M i.1) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hv i
    rw [hspan, top_le_iff] at hker
    ext j
    have hj : Pi.single j (1 : ℝ) ∈ LinearMap.ker φ := by
      rw [hker]
      trivial
    simpa [φ, single_dotProduct] using hj
  constructor
  · intro hpr S
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hS, hSc⟩ := hnot
    obtain ⟨f₁, hf₁_ne, hf₁_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hS)
    obtain ⟨f₂, hf₂_ne, hf₂_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hSc)
    let u : Fin k → ℝ := fun j ↦ f₁ (Pi.single j 1)
    let v : Fin k → ℝ := fun j ↦ f₂ (Pi.single j 1)
    have hdot₁ : ∀ w : Fin k → ℝ, dotProduct w u = f₁ w := fun w ↦ by
      have hw : w = ∑ j : Fin k, w j • Pi.single j (1 : ℝ) := by
        ext t
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      simp [dotProduct, u]
    have hdot₂ : ∀ w : Fin k → ℝ, dotProduct w v = f₂ w := fun w ↦ by
      have hw : w = ∑ j : Fin k, w j • Pi.single j (1 : ℝ) := by
        ext t
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      simp [dotProduct, v]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hf₁_ne
      exact LinearMap.ext fun w ↦ (hdot₁ w).symm.trans (by simp [hu0])
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hf₂_ne
      exact LinearMap.ext fun w ↦ (hdot₂ w).symm.trans (by simp [hv0])
    have hu_S : ∀ i : Fin m, i ∈ S → M.mulVec u i = 0 := fun i hi ↦ by
      change dotProduct (M i) u = 0
      rw [hdot₁]
      exact hf₁_ker (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hv_Sc : ∀ i : Fin m, i ∉ S → M.mulVec v i = 0 := fun i hi ↦ by
      change dotProduct (M i) v = 0
      rw [hdot₂]
      exact hf₂_ker (Submodule.subset_span ⟨⟨i, Finset.mem_compl.mpr hi⟩, rfl⟩)
    have habs : ∀ i : Fin m, |M.mulVec (u + v) i| = |M.mulVec (u - v) i| := by
      intro i
      by_cases hi : i ∈ S
      · have hui : M.mulVec u i = 0 := hu_S i hi
        simp [Matrix.mulVec_add, Matrix.mulVec_sub, hui]
      · have hvi : M.mulVec v i = 0 := hv_Sc i hi
        simp [Matrix.mulVec_add, Matrix.mulVec_sub, hvi]
    rcases hpr (u + v) (u - v) habs with h_eq | h_neg
    · apply hv_ne
      ext j
      have hj := congrFun h_eq j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at hj ⊢
      linarith
    · apply hu_ne
      ext j
      have hj := congrFun h_neg j
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hj ⊢
      linarith
  · intro hcomp x y habs
    classical
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ M.mulVec x i = M.mulVec y i
    rcases hcomp S with hS | hSc
    · left
      refine sub_eq_zero.mp (hmulVec_eq_zero_of_span S (x - y) hS fun i ↦ ?_)
      have hi : M.mulVec x i.1 = M.mulVec y i.1 := (Finset.mem_filter.mp i.2).2
      simp [Matrix.mulVec_sub, hi]
    · right
      refine eq_neg_iff_add_eq_zero.mpr (hmulVec_eq_zero_of_span Sᶜ (x + y) hSc fun i ↦ ?_)
      have hne : M.mulVec x i.1 ≠ M.mulVec y i.1 := by
        simpa [S] using Finset.mem_compl.mp i.2
      have heq : M.mulVec x i.1 = -M.mulVec y i.1 :=
        (abs_eq_abs.mp (habs i.1)).resolve_left hne
      simp [Matrix.mulVec_add, heq]

/-- Uniqueness of real phase retrieval for sparse monomials evaluated at `cos(2π j / p)`,
`1 ≤ j ≤ (p - 1)/2`, when `2 * k - 1 ≤ (p - 1) / 2`. -/
theorem realPhaseRetrieval_cosVandermonde {p k : ℕ} (hp : p.Prime)
    (hk_le : k ≤ (p - 1) / 2) (hm : 2 * k - 1 ≤ (p - 1) / 2) (c₁ c₂ : Fin k → ℝ)
    (habs : ∀ j : Fin ((p - 1) / 2),
      |∑ m : Fin k, c₁ m * (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1)| =
        |∑ m : Fin k, c₂ m * (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) ^ ((m : ℕ) + 1)|) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  let K : Fin k → Fin ((p - 1) / 2) := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hk_le⟩
  let M : Matrix (Fin ((p - 1) / 2)) (Fin k) ℝ := (cosVandermonde p).submatrix id K
  refine (realPhaseRetrieval_iff_complementProperty M).mpr
    (complementProperty_cosVandermonde hp hk_le hm) c₁ c₂ fun j ↦ ?_
  simpa [M, Matrix.mulVec, dotProduct, mul_comm] using habs j

/-- Uniqueness of real phase retrieval for sparse Chebyshev expansions
`∑ m, c_m * T_{m + 1}(cos(2π j / p))` (`1 ≤ j ≤ (p - 1)/2`) when `2 * k - 1 ≤ (p - 1) / 2`. -/
theorem realPhaseRetrieval_chebyshev_cosine {p k : ℕ} (hp : p.Prime)
    (hk_le : k ≤ (p - 1) / 2) (hm : 2 * k - 1 ≤ (p - 1) / 2) (c₁ c₂ : Fin k → ℝ)
    (habs : ∀ j : Fin ((p - 1) / 2),
      |∑ m : Fin k, c₁ m *
          (Polynomial.Chebyshev.T ℝ ((m : ℕ) + 1 : ℤ)).eval
            (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p))| =
        |∑ m : Fin k, c₂ m *
          (Polynomial.Chebyshev.T ℝ ((m : ℕ) + 1 : ℤ)).eval
            (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p))|) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  let K : Fin k → Fin ((p - 1) / 2) := fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hk_le⟩
  let M : Matrix (Fin ((p - 1) / 2)) (Fin k) ℝ := (cosineTransformMatrix p).submatrix id K
  refine (realPhaseRetrieval_iff_complementProperty M).mpr
    (complementProperty_cosineTransformMatrix hp hk_le hm) c₁ c₂ fun j ↦ ?_
  have hrow : ∀ c : Fin k → ℝ,
      M.mulVec c j = 2 * ∑ m : Fin k, c m *
        (Polynomial.Chebyshev.T ℝ ((m : ℕ) + 1 : ℤ)).eval
          (Real.cos (2 * ((j : ℕ) + 1) * Real.pi / p)) := by
    intro c
    simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      cosineTransformMatrix_apply, K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.Chebyshev.T_real_cos]
    have harg : ((((m : ℕ) + 1 : ℤ) : ℝ) * (2 * ((j : ℕ) + 1) * Real.pi / p)) =
        2 * Real.pi * ((j : ℕ) + 1) * ((m : ℕ) + 1) / p := by
      push_cast
      ring
    rw [harg]
    ring
  rw [hrow c₁, hrow c₂, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact congrArg (2 * ·) (habs j)

end ComplementProperty

end Papers.arxiv_2506_02947
