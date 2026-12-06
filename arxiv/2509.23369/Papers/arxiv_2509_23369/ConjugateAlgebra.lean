module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Courchesne, Sébastien Tremblay,
   "Binary Representation in Multicomplex and Clifford Algebras", arXiv:2509.23369 (v1),
   https://arxiv.org/abs/2509.23369. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Perplex
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2509_23369.DiagonalBasis
public import Papers.arxiv_2509_23369.MultIndex

/-!
# Conjugate Algebra on Multiperplex Spaces (Section 6)

Formalization of Section 6 (`main.tex:764-918`) of Derek Courchesne and Sébastien Tremblay,
*Binary Representation in Multicomplex and Clifford Algebras*, `arXiv:2509.23369v1`.

## Main declarations

- `perplexDagger`, `perplexConjOp`: principal and binary-indexed conjugation automorphisms of the
  multiperplex algebra `Multicomplex.multiperplex ℝ (n + 1)` (`main.tex:767-776`, `805-818`).
- `mplexConjStarOp`, `complex_polar_conj_decomposition`: extended multicomplex conjugations
  `‡_* = ‡ ∪ †_* ∘ ‡` (`main.tex:777-779`) and polar decomposition `z = |z| e^{i θ}` via the
  complex conjugate algebra (`main.tex:791-799`).
- `multiperplexBasis_isDiagBasis`, `perplexConjOp_multiperplexBasis`,
  `perplexConjOp_bijective_on_diagBasis`: diagonal basis action via bitwise XOR and invariance
  (Proposition 26 and Corollary 27, `main.tex:819-836`).
- `perplexRpow`, `IsStrictlyPositivePerplex`, `perplexConjOp_comm_apply`, `perplexConjOp_rpow`,
  `isUnit_perplexConjOp`: real exponentiation on multiperplex numbers and commutation with
  conjugations (Definition 28 and Proposition 29, `main.tex:837-851`).
- `ConjugateSystem`, `conjEval`, `conjEval_add`, `conjEval_smul`, `conjEval_mul`,
  `conjugateSystemAlgEquiv`, `conjugateDiagBasis`: the conjugate algebra `(‡, +, ∘)_x` over `ℝ`,
  its `ℝ`-algebra isomorphism with `Multicomplex.multiperplex ℝ (n + 1)`, its Walsh-Hadamard
  diagonal basis `conjugateDiagBasis`, and the product factorization
  `∏ p, conjEval x (conjugateDiagBasis x p) = x` (Definition 25, Theorem 31, Remark 32, and
  Corollary 33, `main.tex:780-785`, `871-917`).

## Source correspondence

- `main.tex:767-776`, `805-818`: `perplexDagger`, `perplexConjOp`, `perplexConjOp_zero`,
  `perplexConjOp_involutive`, `perplexConjOp_comm`, `perplexConjOp_mul`.
- `main.tex:777-779` (Remark 24): `mplexConjStarOp`.
- `main.tex:791-799`: `complex_polar_conj_decomposition`,
  `complex_arg_ne_arctan_of_neg_one`.
- `main.tex:819-826` (Proposition 26):
  `multiperplexBasis_isDiagBasis`, `perplexConjOp_multiperplexBasis`.
- `main.tex:827-836` (Corollary 27):
  `perplexConjOp_bijective_on_diagBasis`.
- `main.tex:837-842` (Definition 28):
  `perplexRpow`, `IsStrictlyPositivePerplex`.
- `main.tex:843-851` (Proposition 29):
  `perplexConjOp_comm_apply`, `perplexConjOp_rpow`, `isUnit_perplexConjOp`.
- `main.tex:780-785` (Definition 25), `main.tex:871-908` (Theorem 31), `main.tex:909-913`
  (Remark 32), `main.tex:914-917` (Corollary 33): `ConjugateSystem`, `conjEval`, `conjEval_add`,
  `conjEval_smul`, `conjEval_mul`, `conjugateSystemAlgEquiv`, `conjugateDiagBasis`,
  `prod_conjEval_conjugateDiagBasis`, `neg_one_isUnit_and_not_exists_sq_multiperplex`,
  `no_real_pow_hom_neg_one`, `no_real_pow_hom_of_not_isStrictlyPositivePerplex`.

## Formalization Notes

1. In `main.tex:798-799`, the polar decomposition of an arbitrary `z = x + iy ∈ ℂ` defines the angle
   via `\theta := \arctan(y/x)`, which equals `\arg z` only on the open right half-plane `x > 0`
   (guarded in `complex_polar_conj_decomposition`; at `z = -1`,
   `\arctan(0 / (-1)) = 0 ≠ π = arg(-1)`, see `complex_arg_ne_arctan_of_neg_one`).
2. In `main.tex:837-917` (Definition 28, Theorem 31, Corollary 33), real exponentiation `x ^ a`
   and the conjugate-algebra axioms for `(‡, +, ∘)_x` and `x = ∏_p x^{‡̃_p}` are stated for
   arbitrary invertible elements `x ∈ 𝔻_n` (`x_{\hat k} ≠ 0`), whereas over `ℝ` an invertible
   element with negative idempotent coordinates such as `x = -1 ∈ 𝔻_n` admits no real square root
   (`neg_one_isUnit_and_not_exists_sq_multiperplex`), and in fact any invertible `x ∈ 𝔻_n` failing
   `IsStrictlyPositivePerplex x` admits no real-exponent power map `f : ℝ → 𝔻_n` with `f 1 = x`
   and `f (a + b) = f a * f b` (`no_real_pow_hom_neg_one`,
   `no_real_pow_hom_of_not_isStrictlyPositivePerplex`). Restricting to `IsStrictlyPositivePerplex x`
   (`∀ k, 0 < projPerplex ℝ n k x`) is therefore exact and restores `conjEval_add`, `conjEval_smul`,
   `conjEval_mul`, and `prod_conjEval_conjugateDiagBasis`.
   See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_23369

section MultiperplexConjugates

private theorem totalConj_eq_conjZMod_ones (n : ℕ) :
    Multicomplex.totalConj ℝ n = Multicomplex.conjZMod ℝ n (fun _ ↦ 1) := by
  rw [Multicomplex.totalConj_def, Multicomplex.conjWord_def]
  congr 1
  ext k
  simp

/-- Every binary-indexed conjugation `Multicomplex.conjZMod ℝ (n + 1) v` preserves the
multiperplex subalgebra `Multicomplex.multiperplex ℝ (n + 1)`. -/
theorem conjZMod_mem_multiperplex (n : ℕ) (v : Fin (n + 1) → ZMod 2)
    {x : Multicomplex ℝ (n + 1)} (hx : x ∈ Multicomplex.multiperplex ℝ (n + 1)) :
    Multicomplex.conjZMod ℝ (n + 1) v x ∈ Multicomplex.multiperplex ℝ (n + 1) := by
  rw [Multicomplex.mem_multiperplex_iff] at hx ⊢
  have hcomm := congrArg (fun f : Multicomplex ℝ (n + 1) ≃ₐ[ℝ] Multicomplex ℝ (n + 1) ↦ f x)
    (Multicomplex.conjZMod_comm (n + 1) (fun _ ↦ 1) v)
  change Multicomplex.conjZMod ℝ (n + 1) (fun _ ↦ 1) (Multicomplex.conjZMod ℝ (n + 1) v x) =
    Multicomplex.conjZMod ℝ (n + 1) v (Multicomplex.conjZMod ℝ (n + 1) (fun _ ↦ 1) x) at hcomm
  rw [totalConj_eq_conjZMod_ones, hcomm, ← totalConj_eq_conjZMod_ones, hx]

/-- Restriction of any binary-indexed conjugation `Multicomplex.conjZMod ℝ (n + 1) v` to the
multiperplex subalgebra `Multicomplex.multiperplex ℝ (n + 1)`. -/
@[expose] def restrictConjZMod (n : ℕ) (v : Fin (n + 1) → ZMod 2) :
    Multicomplex.multiperplex ℝ (n + 1) ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1) where
  toFun x := ⟨Multicomplex.conjZMod ℝ (n + 1) v x.1, conjZMod_mem_multiperplex n v x.2⟩
  invFun x := ⟨Multicomplex.conjZMod ℝ (n + 1) v x.1, conjZMod_mem_multiperplex n v x.2⟩
  left_inv x := Subtype.ext (Multicomplex.conjZMod_involutive (n + 1) v x.1)
  right_inv x := Subtype.ext (Multicomplex.conjZMod_involutive (n + 1) v x.1)
  map_mul' x y := Subtype.ext (map_mul (Multicomplex.conjZMod ℝ (n + 1) v) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (Multicomplex.conjZMod ℝ (n + 1) v) x.1 y.1)
  commutes' r := Subtype.ext ((Multicomplex.conjZMod ℝ (n + 1) v).commutes r)

@[simp]
theorem restrictConjZMod_coe (n : ℕ) (v : Fin (n + 1) → ZMod 2)
    (x : Multicomplex.multiperplex ℝ (n + 1)) :
    (restrictConjZMod n v x : Multicomplex ℝ (n + 1)) = Multicomplex.conjZMod ℝ (n + 1) v x.1 :=
  rfl

@[simp]
theorem restrictConjZMod_zero (n : ℕ) : restrictConjZMod n 0 = 1 := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp

theorem restrictConjZMod_add (n : ℕ) (u v : Fin (n + 1) → ZMod 2) :
    restrictConjZMod n (u + v) = restrictConjZMod n u * restrictConjZMod n v := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  simp [Multicomplex.conjZMod_add]

/-- Indicator vector on `Fin (n + 1)` supported on `{0, ..., k}`, representing the `(k + 1)`-th
principal multiperplex conjugation `†_{k+1}` on `Multicomplex.multiperplex ℝ (n + 1)`. -/
def daggerVec (n : ℕ) (k : Fin n) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ if i.1 ≤ k.1 then 1 else 0

/-- Binary conjugation vector on `Fin (n + 1)` corresponding to `p : Fin (2 ^ n)` in the
multiperplex algebra `Multicomplex.multiperplex ℝ (n + 1)`. -/
def perplexConjVec (n : ℕ) (p : Fin (2 ^ n)) : Fin (n + 1) → ZMod 2 :=
  fun i ↦ ∑ k : Fin n, if i.1 ≤ k.1 then ((bin n p k).1 : ZMod 2) else 0

/-- Principal multiperplex conjugation `†_{k+1}` on `Multicomplex.multiperplex ℝ (n + 1)`,
negating the `(k + 1)`-th hyperbolic unit `j_{k+1} = i_{k+1} i_{k+2}` and fixing all other
hyperbolic units. -/
def perplexDagger (n : ℕ) (k : Fin n) :
    Multicomplex.multiperplex ℝ (n + 1) ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1) :=
  restrictConjZMod n (daggerVec n k)

/-- Binary-indexed multiperplex conjugation `‡_p = ∏_{k=0}^{n-1} †_{k+1}^{p_k}` on
`Multicomplex.multiperplex ℝ (n + 1)`. -/
def perplexConjOp (n : ℕ) (p : Fin (2 ^ n)) :
    Multicomplex.multiperplex ℝ (n + 1) ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1) :=
  restrictConjZMod n (perplexConjVec n p)

private theorem perplexConjVec_zero (n : ℕ) : perplexConjVec n 0 = 0 := by
  ext i
  simp [perplexConjVec]

private theorem perplexConjVec_bitXor (n : ℕ) (p q : Fin (2 ^ n)) :
    perplexConjVec n (bitXor n p q) = perplexConjVec n p + perplexConjVec n q := by
  ext i
  simp only [perplexConjVec, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i.1 ≤ k.1
  · simp only [hik, ↓reduceIte, bin_bitXor, Fin.add_def]
    have ha : (bin n p k).1 = 0 ∨ (bin n p k).1 = 1 := by
      have := (bin n p k).2
      omega
    have hb : (bin n q k).1 = 0 ∨ (bin n q k).1 = 1 := by
      have := (bin n q k).2
      omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp only [ha, hb] <;> decide
  · simp [hik]

private theorem perplexConjVec_val_single (n : ℕ) (k : Fin n) :
    perplexConjVec n (val n (by classical exact Pi.single k 1)) = daggerVec n k := by
  classical
  ext i
  simp only [perplexConjVec, daggerVec, bin_val, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- `perplexConjOp n` on `val n (Pi.single k 1)` agrees with `perplexDagger n k`. -/
theorem perplexConjOp_val_single (n : ℕ) (k : Fin n) :
    perplexConjOp n (val n (by classical exact Pi.single k 1)) = perplexDagger n k := by
  rw [perplexConjOp, perplexConjVec_val_single, perplexDagger]

/-- `perplexConjOp n 0` is the identity automorphism. -/
@[simp]
theorem perplexConjOp_zero (n : ℕ) : perplexConjOp n 0 = 1 := by
  rw [perplexConjOp, perplexConjVec_zero, restrictConjZMod_zero]

/-- Multiplication of binary-indexed conjugations corresponds to bitwise XOR. -/
theorem perplexConjOp_mul (n : ℕ) (p q : Fin (2 ^ n)) :
    perplexConjOp n p * perplexConjOp n q = perplexConjOp n (bitXor n p q) := by
  rw [perplexConjOp, perplexConjOp, perplexConjOp, ← restrictConjZMod_add,
    perplexConjVec_bitXor]

/-- Every `perplexConjOp n p` is involutive. -/
@[simp]
theorem perplexConjOp_involutive (n : ℕ) (p : Fin (2 ^ n))
    (x : Multicomplex.multiperplex ℝ (n + 1)) :
    perplexConjOp n p (perplexConjOp n p x) = x := by
  change (perplexConjOp n p * perplexConjOp n p) x = x
  rw [perplexConjOp_mul, bitXor_self, perplexConjOp_zero, AlgEquiv.one_apply]

/-- Binary-indexed multiperplex conjugations commute pairwise. -/
theorem perplexConjOp_comm (n : ℕ) (p q : Fin (2 ^ n)) :
    perplexConjOp n p * perplexConjOp n q = perplexConjOp n q * perplexConjOp n p := by
  rw [perplexConjOp_mul, bitXor_comm, ← perplexConjOp_mul]

end MultiperplexConjugates

section ComplexConjugateAlgebra

/-- Extended multicomplex conjugation `‡_* = ‡ ∪ †_* ∘ ‡` on `Multicomplex ℝ (n + 1)`, where
`b = false` gives the `ℂ`-linear conjugation `‡_p` and `b = true` composes with
`Multicomplex.totalConj ℝ (n + 1)` (`†_*`). -/
def mplexConjStarOp (n : ℕ) (b : Bool) (p : Fin (2 ^ n)) :
    Multicomplex ℝ (n + 1) ≃ₐ[ℝ] Multicomplex ℝ (n + 1) :=
  let φ := Multicomplex.conjZMod ℝ (n + 1)
    (fun i ↦ perplexConjVec n p i + perplexConjVec n p 0)
  if b then Multicomplex.totalConj ℝ (n + 1) * φ else φ

/-- `mplexConjStarOp n false 0` is the identity automorphism. -/
@[simp]
theorem mplexConjStarOp_false_zero (n : ℕ) : mplexConjStarOp n false 0 = 1 := by
  apply AlgEquiv.ext
  intro x
  have hv : (fun i : Fin (n + 1) ↦ perplexConjVec n 0 i + perplexConjVec n 0 0) = 0 := by
    ext i
    simp [perplexConjVec_zero]
  simp [mplexConjStarOp, hv]

/-- Action of `mplexConjStarOp n b p` on embedded complex scalars `complexToMulticomplex n z`. -/
@[simp]
theorem mplexConjStarOp_complexToMulticomplex (n : ℕ) (b : Bool) (p : Fin (2 ^ n)) (z : ℂ) :
    mplexConjStarOp n b p (Multicomplex.complexToMulticomplex n z) =
      Multicomplex.complexToMulticomplex n (if b then star z else z) := by
  have hlin :
      Multicomplex.conjZMod ℝ (n + 1)
          (fun i ↦ perplexConjVec n p i + perplexConjVec n p 0)
          (Multicomplex.complexToMulticomplex n z) =
        Multicomplex.complexToMulticomplex n z := by
    rw [Multicomplex.complexToMulticomplex_re_add_im, map_add, AlgEquiv.commutes, map_smul,
      Multicomplex.conjZMod_unit]
    have h0 : perplexConjVec n p 0 + perplexConjVec n p 0 = 0 := by
      generalize perplexConjVec n p 0 = c
      fin_cases c <;> decide
    simp [h0]
  cases b
  · simp [mplexConjStarOp, hlin]
  · simp [mplexConjStarOp, hlin]

/-- Polar decomposition of a nonzero complex number `z = ‖z‖ * (z / ‖z‖) = ‖z‖ * exp (arg z * I)`
realizing `z = z^{†̃_0} z^{†̃_1} = |z| e^{i θ}`, with `arg z = arctan (z.im / z.re)` on the open
right half-plane `0 < z.re`. -/
theorem complex_polar_conj_decomposition (z : ℂ) (hz : z ≠ 0) :
    z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) ∧
      ‖z / (‖z‖ : ℂ)‖ = 1 ∧
      (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z ∧
      (0 < z.re → Complex.arg z = Real.arctan (z.im / z.re)) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine ⟨?_, ?_, Complex.norm_mul_exp_arg_mul_I z, fun hre ↦ ?_⟩
  · rw [mul_div_cancel₀ _ hnorm]
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]
  · have hlt : |Complex.arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    rw [abs_lt] at hlt
    rw [← Real.arctan_tan hlt.1 hlt.2, Complex.tan_arg]

/-- Counterexample showing that `θ = arctan (y / x)` fails off the open right half-plane `x > 0`:
for `z = (-1 : ℂ) ≠ 0`, `Real.arctan ((-1).im / (-1).re) = 0` whereas `Complex.arg (-1) = Real.pi`
and `‖(-1 : ℂ)‖ * Complex.exp (0 * Complex.I) = 1 ≠ -1`. -/
theorem complex_arg_ne_arctan_of_neg_one :
    (-1 : ℂ) ≠ 0 ∧
      Real.arctan ((-1 : ℂ).im / (-1 : ℂ).re) = 0 ∧
      Complex.arg (-1 : ℂ) = Real.pi ∧
      Real.arctan ((-1 : ℂ).im / (-1 : ℂ).re) ≠ Complex.arg (-1 : ℂ) ∧
      (‖(-1 : ℂ)‖ : ℂ) * Complex.exp (Real.arctan ((-1 : ℂ).im / (-1 : ℂ).re) * Complex.I) ≠
        (-1 : ℂ) := by
  refine ⟨by norm_num, by simp, Complex.arg_neg_one, ?_, ?_⟩
  · simp [Complex.arg_neg_one, Real.pi_ne_zero.symm]
  · simp only [Complex.neg_im, Complex.one_im, neg_zero, Complex.neg_re, Complex.one_re, zero_div,
      Real.arctan_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_neg, norm_one,
      Complex.ofReal_one, mul_one]
    norm_num

end ComplexConjugateAlgebra

section DiagonalBasisAction

/-- `Multicomplex.multiperplexBasis ℝ n` is a multiplicative diagonal basis of
`Multicomplex.multiperplex ℝ (n + 1)`. -/
theorem multiperplexBasis_isDiagBasis (n : ℕ) :
    IsDiagBasis (Multicomplex.multiperplexBasis ℝ n) := by
  intro α β
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext i
  classical
  have hα : Multicomplex.multiperplexEquivPi ℝ n (Multicomplex.multiperplexBasis ℝ n α) =
      Pi.single α 1 := by
    have hcoe : Multicomplex.multiperplexBasis ℝ n α =
        ⟨Multicomplex.canonIdem ℝ n α, Multicomplex.canonIdem_mem_multiperplex n α⟩ :=
      Subtype.ext (Multicomplex.multiperplexBasis_apply n α)
    rw [hcoe, Multicomplex.multiperplexEquivPi_canonIdem]
  have hβ : Multicomplex.multiperplexEquivPi ℝ n (Multicomplex.multiperplexBasis ℝ n β) =
      Pi.single β 1 := by
    have hcoe : Multicomplex.multiperplexBasis ℝ n β =
        ⟨Multicomplex.canonIdem ℝ n β, Multicomplex.canonIdem_mem_multiperplex n β⟩ :=
      Subtype.ext (Multicomplex.multiperplexBasis_apply n β)
    rw [hcoe, Multicomplex.multiperplexEquivPi_canonIdem]
  by_cases hab : α = β
  · subst hab
    simp only [map_mul, hα, Pi.mul_apply, Pi.single_apply, ↓reduceIte]
    by_cases hi : i = α <;> simp [hi]
  · rw [ite_eq_right (fun h ↦ absurd h hab), map_zero, Pi.zero_apply]
    simp only [map_mul, hα, hβ, Pi.mul_apply, Pi.single_apply]
    by_cases hia : i = α
    · subst hia
      simp [hab]
    · simp [hia]

private lemma daggerVec_succ_castSucc (n : ℕ) (j : Fin n) :
    daggerVec (n + 1) j.castSucc = Fin.lastCases 0 (daggerVec n j) := by
  ext i
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · simp [daggerVec]
  · simp [daggerVec]

private lemma daggerVec_succ_last (n : ℕ) :
    daggerVec (n + 1) (Fin.last n) = Fin.lastCases 0 (fun _ ↦ 1) := by
  ext i
  refine Fin.lastCases ?_ (fun m ↦ ?_) i
  · simp [daggerVec]
  · simp [daggerVec]
    omega

private lemma conjWord_image_castSucc (n : ℕ) (t : Finset (Fin (n + 1))) :
    Multicomplex.conjWord ℝ (n + 2) (t.image Fin.castSucc) =
      Multicomplex.mapSuccAlgEquiv ℝ (Multicomplex.conjWord ℝ (n + 1) t) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hna : a.castSucc ∉ t.image Fin.castSucc := by
      simpa [Fin.castSucc_inj] using ha
    rw [Finset.image_insert, Multicomplex.conjWord_insert (n + 2) hna,
      Multicomplex.conjWord_insert (n + 1) ha, Multicomplex.conj_castSucc,
      Multicomplex.mapSuccAlgEquiv_mul, ih]

private lemma conjZMod_lastCases_zero (n : ℕ) (v : Fin (n + 1) → ZMod 2) :
    Multicomplex.conjZMod ℝ (n + 2) (Fin.lastCases 0 v) =
      Multicomplex.mapSuccAlgEquiv ℝ (Multicomplex.conjZMod ℝ (n + 1) v) := by
  classical
  let t : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ v j ≠ 0
  have hv : v = fun j ↦ if j ∈ t then 1 else 0 := by
    funext j
    by_cases hj : v j = 0
    · simp [t, hj]
    · have h1 : v j = 1 := by
        have hlt := ZMod.val_lt (v j)
        have hne : (v j).val ≠ 0 := fun hz ↦ hj ((ZMod.val_eq_zero (v j)).mp hz)
        have hval1 : (v j).val = 1 := by omega
        calc v j = ((v j).val : ZMod 2) := (ZMod.natCast_zmod_val (v j)).symm
          _ = (1 : ZMod 2) := by rw [hval1]; rfl
      simp [t, h1]
  have hv' : Fin.lastCases 0 v = fun i ↦ if i ∈ t.image Fin.castSucc then 1 else 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.castSucc_ne_last]
    · simp only [Fin.lastCases_castSucc, Finset.mem_image, Fin.castSucc_inj, exists_eq_right, t,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : v j = 0
      · simp [hj]
      · have h1 : v j = 1 := by
          have hlt := ZMod.val_lt (v j)
          have hne : (v j).val ≠ 0 := fun hz ↦ hj ((ZMod.val_eq_zero (v j)).mp hz)
          have hval1 : (v j).val = 1 := by omega
          calc v j = ((v j).val : ZMod 2) := (ZMod.natCast_zmod_val (v j)).symm
            _ = (1 : ZMod 2) := by rw [hval1]; rfl
        simp [h1]
  rw [hv', hv, ← Multicomplex.conjWord_def, ← Multicomplex.conjWord_def]
  exact conjWord_image_castSucc n t

private lemma conjZMod_daggerVec_canonIdem :
    ∀ (n : ℕ) (k : Fin n) (p : Fin (2 ^ n)),
      Multicomplex.conjZMod ℝ (n + 1) (daggerVec n k) (Multicomplex.canonIdem ℝ n p) =
        Multicomplex.canonIdem ℝ n (bitXor n p (val n (by classical exact Pi.single k 1)))
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, p => by
    classical
    obtain ⟨s, rfl⟩ := (Multicomplex.finTwoPowEquiv n).surjective p
    have hlow (q : Fin (2 ^ n)) :
        Multicomplex.finTwoPowEquiv n (Sum.inl q) = lowHalf n q :=
      rfl
    have hhigh (q : Fin (2 ^ n)) :
        Multicomplex.finTwoPowEquiv n (Sum.inr q) = highHalf n q := by
      ext
      change (2 ^ n + q.1 : ℕ) = q.1 + 2 ^ n
      exact Nat.add_comm _ _
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [daggerVec_succ_last, conjZMod_lastCases_zero, ← totalConj_eq_conjZMod_ones]
      rcases s with q | q
      · have hxor :
            bitXor (n + 1) (Multicomplex.finTwoPowEquiv n (Sum.inl q))
              (val (n + 1) (Pi.single (Fin.last n) 1)) =
              Multicomplex.finTwoPowEquiv n (Sum.inr q) := by
          apply (binEquiv (n + 1)).injective
          ext i
          refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> simp [hlow, hhigh]
        rw [hxor, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_succ_inr, map_mul,
          Multicomplex.mapSuccAlgEquiv_stepHom, Multicomplex.totalConj_canonIdem]
        congr 1
        ext <;> simp [Multicomplex.stdGamma_def, Multicomplex.stdGammaConj_def,
          Multicomplex.unit_castSucc, Multicomplex.unit_last, sub_eq_add_neg]
      · have hxor :
            bitXor (n + 1) (Multicomplex.finTwoPowEquiv n (Sum.inr q))
              (val (n + 1) (Pi.single (Fin.last n) 1)) =
              Multicomplex.finTwoPowEquiv n (Sum.inl q) := by
          apply (binEquiv (n + 1)).injective
          ext i
          refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> simp [hlow, hhigh]
        rw [hxor, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_succ_inl, map_mul,
          Multicomplex.mapSuccAlgEquiv_stepHom, Multicomplex.totalConj_canonIdem]
        congr 1
        ext <;> simp [Multicomplex.stdGamma_def, Multicomplex.stdGammaConj_def,
          Multicomplex.unit_castSucc, Multicomplex.unit_last, sub_eq_add_neg]
    · rw [daggerVec_succ_castSucc, conjZMod_lastCases_zero]
      have hstd :
          Multicomplex.mapSuccAlgEquiv ℝ (Multicomplex.conjZMod ℝ (n + 1) (daggerVec n j))
            (Multicomplex.stdGamma ℝ n) = Multicomplex.stdGamma ℝ n := by
        rw [← conjZMod_lastCases_zero, ← daggerVec_succ_castSucc, Multicomplex.stdGamma_def,
          map_smul, map_add, map_one, map_mul, Multicomplex.conjZMod_unit,
          Multicomplex.conjZMod_unit]
        simp [daggerVec]
      have hstdConj :
          Multicomplex.mapSuccAlgEquiv ℝ (Multicomplex.conjZMod ℝ (n + 1) (daggerVec n j))
            (Multicomplex.stdGammaConj ℝ n) = Multicomplex.stdGammaConj ℝ n := by
        rw [← Multicomplex.one_sub_stdGamma, map_sub, map_one, hstd]
      rcases s with q | q
      · have hxor :
            bitXor (n + 1) (Multicomplex.finTwoPowEquiv n (Sum.inl q))
              (val (n + 1) (Pi.single j.castSucc 1)) =
              Multicomplex.finTwoPowEquiv n
                (Sum.inl (bitXor n q (val n (Pi.single j 1)))) := by
          apply (binEquiv (n + 1)).injective
          ext i
          refine Fin.lastCases ?_ (fun m ↦ ?_) i <;>
            simp [hlow, Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj]
        rw [hxor, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_succ_inl, map_mul,
          Multicomplex.mapSuccAlgEquiv_stepHom, conjZMod_daggerVec_canonIdem n j q, hstd]
      · have hxor :
            bitXor (n + 1) (Multicomplex.finTwoPowEquiv n (Sum.inr q))
              (val (n + 1) (Pi.single j.castSucc 1)) =
              Multicomplex.finTwoPowEquiv n
                (Sum.inr (bitXor n q (val n (Pi.single j 1)))) := by
          apply (binEquiv (n + 1)).injective
          ext i
          refine Fin.lastCases ?_ (fun m ↦ ?_) i <;>
            simp [hhigh, Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj]
        rw [hxor, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_succ_inr, map_mul,
          Multicomplex.mapSuccAlgEquiv_stepHom, conjZMod_daggerVec_canonIdem n j q, hstdConj]

private theorem perplexDagger_multiperplexBasis (n : ℕ) (k : Fin n) (p : Fin (2 ^ n)) :
    perplexDagger n k (Multicomplex.multiperplexBasis ℝ n p) =
      Multicomplex.multiperplexBasis ℝ n
        (bitXor n p (val n (by classical exact Pi.single k 1))) := by
  apply Subtype.ext
  simp only [perplexDagger, restrictConjZMod_coe, Multicomplex.multiperplexBasis_apply]
  exact conjZMod_daggerVec_canonIdem n k p

/-- Conjugation `‡_q` acts on the canonical diagonal basis `Multicomplex.multiperplexBasis ℝ n`
by bitwise XOR of indices: `‡_q(ε_p) = ε_{p ⊕ q}`. -/
theorem perplexConjOp_multiperplexBasis (n : ℕ) (p q : Fin (2 ^ n)) :
    perplexConjOp n q (Multicomplex.multiperplexBasis ℝ n p) =
      Multicomplex.multiperplexBasis ℝ n (bitXor n p q) := by
  classical
  have hfinset :
      ∀ (s : Finset (Fin n)) (p : Fin (2 ^ n)),
        perplexConjOp n (val n (fun j ↦ if j ∈ s then 1 else 0))
            (Multicomplex.multiperplexBasis ℝ n p) =
          Multicomplex.multiperplexBasis ℝ n
            (bitXor n p (val n (fun j ↦ if j ∈ s then 1 else 0))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro p
      have hv0 :
          val n (fun j : Fin n ↦ if j ∈ (∅ : Finset (Fin n)) then (1 : Fin 2) else 0) = 0 := by
        apply (binEquiv n).injective
        ext j
        simp
      rw [hv0, perplexConjOp_zero, bitXor_zero, AlgEquiv.one_apply]
    | insert k s hk ih =>
      intro p
      let qs := val n (fun j : Fin n ↦ if j ∈ s then (1 : Fin 2) else 0)
      let qk := val n (Pi.single k (1 : Fin 2))
      have hsplit :
          val n (fun j : Fin n ↦ if j ∈ insert k s then (1 : Fin 2) else 0) =
            bitXor n qk qs := by
        apply (binEquiv n).injective
        ext j
        by_cases hjk : j = k
        · subst hjk
          simp [qk, qs, hk]
        · simp [qk, qs, hjk]
      rw [hsplit, ← perplexConjOp_mul, AlgEquiv.mul_apply, ih p, perplexConjOp_val_single,
        perplexDagger_multiperplexBasis, bitXor_assoc, bitXor_comm n qs qk]
  let s : Finset (Fin n) := Finset.univ.filter fun j ↦ (bin n q j).1 ≠ 0
  have hq : q = val n (fun j ↦ if j ∈ s then 1 else 0) := by
    apply (binEquiv n).injective
    ext j
    simp only [binEquiv_apply, bin_val, s, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hb : bin n q j = b
    fin_cases b <;> simp
  rw [hq]
  exact hfinset s p

/-- Bitwise XOR translation `p ↦ bitXor n p q` is a bijection on `Fin (2 ^ n)`, so
`perplexConjOp n q` bijectively permutes the canonical diagonal basis
`Multicomplex.multiperplexBasis ℝ n`. -/
theorem perplexConjOp_bijective_on_diagBasis (n : ℕ) (q : Fin (2 ^ n)) :
    Function.Bijective (fun p : Fin (2 ^ n) ↦ bitXor n p q) := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun p ↦ ⟨bitXor n p q, bitXor_cancel_right n p q⟩⟩
  dsimp only at h
  calc
    p₁ = bitXor n (bitXor n p₁ q) q := (bitXor_cancel_right n p₁ q).symm
    _ = bitXor n (bitXor n p₂ q) q := by rw [h]
    _ = p₂ := bitXor_cancel_right n p₂ q

end DiagonalBasisAction

section MultiperplexExponentiation

/-- Real exponentiation `x ^ a` on `Multicomplex.multiperplex ℝ (n + 1)` defined componentwise in
the canonical idempotent basis. -/
noncomputable def perplexRpow {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) (a : ℝ) :
    Multicomplex.multiperplex ℝ (n + 1) :=
  (Multicomplex.multiperplexEquivPi ℝ n).symm fun k ↦ (Multicomplex.projPerplex ℝ n k x) ^ a

/-- Positivity predicate on `Multicomplex.multiperplex ℝ (n + 1)` ensuring `perplexRpow x a` is
well-behaved for all real exponents `a : ℝ`. -/
def IsStrictlyPositivePerplex {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) : Prop :=
  ∀ k : Fin (2 ^ n), 0 < Multicomplex.projPerplex ℝ n k x

@[simp]
theorem projPerplex_perplexRpow {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) (a : ℝ)
    (k : Fin (2 ^ n)) :
    Multicomplex.projPerplex ℝ n k (perplexRpow x a) =
      (Multicomplex.projPerplex ℝ n k x) ^ a := by
  change (Multicomplex.multiperplexEquivPi ℝ n
    ((Multicomplex.multiperplexEquivPi ℝ n).symm
      fun i ↦ (Multicomplex.projPerplex ℝ n i x) ^ a)) k = _
  rw [AlgEquiv.apply_symm_apply]

@[simp]
theorem perplexRpow_zero {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    perplexRpow x 0 = 1 := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow x 0) = Multicomplex.projPerplex ℝ n k 1
  simp

@[simp]
theorem perplexRpow_one {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    perplexRpow x 1 = x := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow x 1) = Multicomplex.projPerplex ℝ n k x
  simp

@[simp]
theorem perplexRpow_one_base (n : ℕ) (a : ℝ) :
    perplexRpow (1 : Multicomplex.multiperplex ℝ (n + 1)) a = 1 := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow 1 a) = Multicomplex.projPerplex ℝ n k 1
  simp

theorem perplexRpow_add {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (a b : ℝ) :
    perplexRpow x (a + b) = perplexRpow x a * perplexRpow x b := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow x (a + b)) =
    Multicomplex.projPerplex ℝ n k (perplexRpow x a * perplexRpow x b)
  rw [map_mul, projPerplex_perplexRpow, projPerplex_perplexRpow, projPerplex_perplexRpow,
    Real.rpow_add (hx k)]

theorem perplexRpow_mul {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (a b : ℝ) :
    perplexRpow x (a * b) = perplexRpow (perplexRpow x a) b := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow x (a * b)) =
    Multicomplex.projPerplex ℝ n k (perplexRpow (perplexRpow x a) b)
  rw [projPerplex_perplexRpow, projPerplex_perplexRpow, projPerplex_perplexRpow,
    Real.rpow_mul (le_of_lt (hx k))]

theorem perplexRpow_mul_base {n : ℕ} {x y : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (hy : IsStrictlyPositivePerplex y) (a : ℝ) :
    perplexRpow (x * y) a = perplexRpow x a * perplexRpow y a := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexRpow (x * y) a) =
    Multicomplex.projPerplex ℝ n k (perplexRpow x a * perplexRpow y a)
  rw [map_mul, projPerplex_perplexRpow, projPerplex_perplexRpow, projPerplex_perplexRpow, map_mul,
    Real.mul_rpow (le_of_lt (hx k)) (le_of_lt (hy k))]

theorem isStrictlyPositivePerplex_one (n : ℕ) :
    IsStrictlyPositivePerplex (1 : Multicomplex.multiperplex ℝ (n + 1)) := by
  intro k
  simp

theorem isStrictlyPositivePerplex_mul {n : ℕ} {x y : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (hy : IsStrictlyPositivePerplex y) :
    IsStrictlyPositivePerplex (x * y) := by
  intro k
  rw [map_mul]
  exact mul_pos (hx k) (hy k)

theorem isStrictlyPositivePerplex_perplexRpow {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (a : ℝ) :
    IsStrictlyPositivePerplex (perplexRpow x a) := by
  intro k
  rw [projPerplex_perplexRpow]
  exact Real.rpow_pos_of_pos (hx k) a

/-- Action of `perplexConjOp n p` on canonical projections:
`projPerplex ℝ n k (perplexConjOp n p x) = projPerplex ℝ n (bitXor n k p) x`. -/
@[simp]
theorem projPerplex_perplexConjOp (n : ℕ) (p k : Fin (2 ^ n))
    (x : Multicomplex.multiperplex ℝ (n + 1)) :
    Multicomplex.projPerplex ℝ n k (perplexConjOp n p x) =
      Multicomplex.projPerplex ℝ n (bitXor n k p) x := by
  classical
  have hx : x = ∑ j : Fin (2 ^ n),
      Multicomplex.projPerplex ℝ n j x • Multicomplex.multiperplexBasis ℝ n j := by
    simpa [Multicomplex.multiperplexBasis_repr_apply] using
      ((Multicomplex.multiperplexBasis ℝ n).sum_repr x).symm
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, perplexConjOp_multiperplexBasis, smul_eq_mul]
  have hproj : ∀ j : Fin (2 ^ n),
      Multicomplex.projPerplex ℝ n k (Multicomplex.multiperplexBasis ℝ n (bitXor n j p)) =
        if j = bitXor n k p then 1 else 0 := by
    intro j
    have hb : Multicomplex.multiperplexBasis ℝ n (bitXor n j p) =
        ⟨Multicomplex.canonIdem ℝ n (bitXor n j p),
          Multicomplex.canonIdem_mem_multiperplex n (bitXor n j p)⟩ :=
      Subtype.ext (Multicomplex.multiperplexBasis_apply n (bitXor n j p))
    rw [hb, Multicomplex.projPerplex_canonIdem]
    by_cases h : j = bitXor n k p
    · subst h
      simp
    · have hne : k ≠ bitXor n j p := fun hk ↦ h (by rw [hk, bitXor_cancel_right])
      simp [h, hne]
  simp [hproj]

theorem isStrictlyPositivePerplex_perplexConjOp {n : ℕ}
    {x : Multicomplex.multiperplex ℝ (n + 1)} (hx : IsStrictlyPositivePerplex x)
    (p : Fin (2 ^ n)) :
    IsStrictlyPositivePerplex (perplexConjOp n p x) := by
  intro k
  rw [projPerplex_perplexConjOp]
  exact hx (bitXor n k p)

/-- Binary-indexed multiperplex conjugations commute pointwise on
`Multicomplex.multiperplex ℝ (n + 1)`. -/
theorem perplexConjOp_comm_apply (n : ℕ) (p q : Fin (2 ^ n))
    (x : Multicomplex.multiperplex ℝ (n + 1)) :
    perplexConjOp n q (perplexConjOp n p x) = perplexConjOp n p (perplexConjOp n q x) :=
  AlgEquiv.ext_iff.mp (perplexConjOp_comm n q p) x

/-- Conjugation commutes with real exponentiation on `Multicomplex.multiperplex ℝ (n + 1)`:
`(x ^ a)^{‡_p} = (x^{‡_p}) ^ a`. -/
theorem perplexConjOp_rpow (n : ℕ) (p : Fin (2 ^ n))
    (x : Multicomplex.multiperplex ℝ (n + 1)) (a : ℝ) :
    perplexConjOp n p (perplexRpow x a) = perplexRpow (perplexConjOp n p x) a := by
  apply (Multicomplex.multiperplexEquivPi ℝ n).injective
  funext k
  change Multicomplex.projPerplex ℝ n k (perplexConjOp n p (perplexRpow x a)) =
    Multicomplex.projPerplex ℝ n k (perplexRpow (perplexConjOp n p x) a)
  rw [projPerplex_perplexConjOp, projPerplex_perplexRpow, projPerplex_perplexRpow,
    projPerplex_perplexConjOp]

/-- If `x` is invertible in `Multicomplex.multiperplex ℝ (n + 1)`, then `perplexConjOp n p x` is
also invertible. -/
theorem isUnit_perplexConjOp {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)} (hx : IsUnit x)
    (p : Fin (2 ^ n)) :
    IsUnit (perplexConjOp n p x) :=
  RingHom.isUnit_map (perplexConjOp n p).toRingHom hx

end MultiperplexExponentiation

section ConjugateSystemAlgebra

/-- The conjugate hypercomplex system `(‡, +, ∘)_x` on `x : Multicomplex.multiperplex ℝ (n + 1)`,
whose elements are formal real linear combinations `η = ∑ p, η p • ‡_p`. -/
@[ext]
structure ConjugateSystem {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) where
  /-- Coordinate function `p ↦ η_p` in the conjugation basis `{‡_p}`. -/
  coeff : Fin (2 ^ n) → ℝ

instance {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)} :
    DFunLike (ConjugateSystem x) (Fin (2 ^ n)) (fun _ ↦ ℝ) where
  coe η := η.coeff
  coe_injective _ _ h := ConjugateSystem.ext h

/-- Zero element of `ConjugateSystem x`. -/
@[expose] def csZero {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)} : ConjugateSystem x :=
  ⟨0⟩

/-- Multiplicative identity `1 = ‡_0` of `ConjugateSystem x`. -/
@[expose] def csOne {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)} : ConjugateSystem x :=
  ⟨fun p ↦ if p = 0 then 1 else 0⟩

/-- Coordinatewise addition on `ConjugateSystem x`. -/
@[expose] def csAdd {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) : ConjugateSystem x :=
  ⟨fun p ↦ η p + ζ p⟩

/-- Coordinatewise negation on `ConjugateSystem x`. -/
@[expose] def csNeg {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η : ConjugateSystem x) : ConjugateSystem x :=
  ⟨fun p ↦ -η p⟩

/-- Coordinatewise subtraction on `ConjugateSystem x`. -/
@[expose] def csSub {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) : ConjugateSystem x :=
  ⟨fun p ↦ η p - ζ p⟩

/-- Coordinatewise `ℝ`-scalar multiplication on `ConjugateSystem x`. -/
@[expose] def csSmul {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (a : ℝ) (η : ConjugateSystem x) : ConjugateSystem x :=
  ⟨fun p ↦ a * η p⟩

/-- Bitwise-XOR convolution multiplication on `ConjugateSystem x`. -/
@[expose] def csMul {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) : ConjugateSystem x :=
  ⟨fun r ↦ ∑ p : Fin (2 ^ n), η p * ζ (bitXor n p r)⟩

/-- `ConjugateSystem x` carries a commutative ring structure under coordinatewise addition and
bitwise-XOR convolution multiplication. -/
instance instCommRingConjugateSystem {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    CommRing (ConjugateSystem x) where
  zero := csZero
  one := csOne
  add := csAdd
  neg := csNeg
  sub := csSub
  mul := csMul
  nsmul m a := csSmul (m : ℝ) a
  nsmul_zero a := by
    ext p
    change ((0 : ℕ) : ℝ) * a p = (0 : ℝ)
    simp
  nsmul_succ m a := by
    ext p
    change ((m + 1 : ℕ) : ℝ) * a p = (m : ℝ) * a p + a p
    push_cast
    ring
  zsmul m a := csSmul (m : ℝ) a
  zsmul_zero' a := by
    ext p
    change ((0 : ℤ) : ℝ) * a p = (0 : ℝ)
    simp
  zsmul_succ' m a := by
    ext p
    change ((m.succ : ℕ) : ℝ) * a p = (m : ℝ) * a p + a p
    push_cast
    ring
  zsmul_neg' m a := by
    ext p
    change (Int.negSucc m : ℝ) * a p = -(((m.succ : ℕ) : ℝ) * a p)
    push_cast
    ring
  add_assoc a b c := by ext p; exact add_assoc (a p) (b p) (c p)
  zero_add a := by ext p; exact zero_add (a p)
  add_zero a := by ext p; exact add_zero (a p)
  neg_add_cancel a := by ext p; exact neg_add_cancel (a p)
  add_comm a b := by ext p; exact add_comm (a p) (b p)
  sub_eq_add_neg a b := by ext p; exact sub_eq_add_neg (a p) (b p)
  left_distrib a b c := by
    ext r
    change ∑ p : Fin (2 ^ n), a p * (b (bitXor n p r) + c (bitXor n p r)) =
      (∑ p : Fin (2 ^ n), a p * b (bitXor n p r)) +
        ∑ p : Fin (2 ^ n), a p * c (bitXor n p r)
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext r
    change ∑ p : Fin (2 ^ n), (a p + b p) * c (bitXor n p r) =
      (∑ p : Fin (2 ^ n), a p * c (bitXor n p r)) +
        ∑ p : Fin (2 ^ n), b p * c (bitXor n p r)
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    ext r
    change ∑ p : Fin (2 ^ n), (0 : ℝ) * a (bitXor n p r) = 0
    simp
  mul_zero a := by
    ext r
    change ∑ p : Fin (2 ^ n), a p * (0 : ℝ) = 0
    simp
  mul_assoc a b c := by
    ext r
    change ∑ q : Fin (2 ^ n), (∑ p : Fin (2 ^ n), a p * b (bitXor n p q)) * c (bitXor n q r) =
      ∑ p : Fin (2 ^ n), a p * ∑ s : Fin (2 ^ n), b s * c (bitXor n s (bitXor n p r))
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hbij : Function.Bijective (fun q : Fin (2 ^ n) ↦ bitXor n p q) := by
      refine ⟨?_, fun s ↦ ⟨bitXor n p s, bitXor_cancel_left n p s⟩⟩
      intro q₁ q₂ h
      dsimp only at h
      rw [← bitXor_cancel_left n p q₁, h, bitXor_cancel_left]
    refine Finset.sum_equiv (Equiv.ofBijective (fun q ↦ bitXor n p q) hbij)
      (fun _ ↦ by simp) (fun q _ ↦ ?_)
    change a p * b (bitXor n p q) * c (bitXor n q r) =
      a p * (b (bitXor n p q) * c (bitXor n (bitXor n p q) (bitXor n p r)))
    rw [mul_assoc]
    congr 2
    have hxor : bitXor n (bitXor n p q) (bitXor n p r) = bitXor n q r := by
      rw [bitXor_comm n p q, bitXor_assoc, bitXor_cancel_left]
    rw [hxor]
  one_mul a := by
    ext r
    change ∑ p : Fin (2 ^ n), (if p = 0 then (1 : ℝ) else 0) * a (bitXor n p r) = a r
    simp
  mul_comm a b := by
    ext r
    change ∑ p : Fin (2 ^ n), a p * b (bitXor n p r) =
      ∑ q : Fin (2 ^ n), b q * a (bitXor n q r)
    refine Finset.sum_equiv (Equiv.ofBijective (fun p ↦ bitXor n p r)
      (perplexConjOp_bijective_on_diagBasis n r)) (fun _ ↦ by simp) (fun p _ ↦ ?_)
    change a p * b (bitXor n p r) = b (bitXor n p r) * a (bitXor n (bitXor n p r) r)
    rw [bitXor_cancel_right, mul_comm]
  mul_one a := by
    ext r
    change ∑ p : Fin (2 ^ n), a p * (if bitXor n p r = 0 then (1 : ℝ) else 0) = a r
    rw [Finset.sum_eq_single r]
    · simp
    · intro p _ hpr
      have hne : bitXor n p r ≠ 0 := fun h ↦ hpr (by
        rw [← bitXor_cancel_right n p r, h, zero_bitXor])
      simp [hne]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))

/-- `ConjugateSystem x` is a commutative `ℝ`-algebra. -/
instance instAlgebraRealConjugateSystem {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    Algebra ℝ (ConjugateSystem x) where
  smul := csSmul
  algebraMap :=
    { toFun a := csSmul a csOne
      map_one' := by
        ext p
        change (1 : ℝ) * (if p = 0 then (1 : ℝ) else 0) = if p = 0 then (1 : ℝ) else 0
        rw [one_mul]
      map_mul' a b := by
        ext r
        change (a * b) * (if r = 0 then (1 : ℝ) else 0) =
          ∑ p : Fin (2 ^ n), (a * (if p = 0 then (1 : ℝ) else 0)) *
            (b * (if bitXor n p r = 0 then (1 : ℝ) else 0))
        rw [Finset.sum_eq_single 0]
        · simp
        · intro p _ hp0
          simp [hp0]
        · intro h0
          exact False.elim (h0 (Finset.mem_univ 0))
      map_zero' := by
        ext p
        change (0 : ℝ) * (if p = 0 then (1 : ℝ) else 0) = (0 : ℝ)
        rw [zero_mul]
      map_add' a b := by
        ext p
        change (a + b) * (if p = 0 then (1 : ℝ) else 0) =
          a * (if p = 0 then (1 : ℝ) else 0) + b * (if p = 0 then (1 : ℝ) else 0)
        rw [add_mul] }
  commutes' _ _ := mul_comm _ _
  smul_def' a η := by
    ext r
    change a * η r =
      ∑ p : Fin (2 ^ n), (a * (if p = 0 then (1 : ℝ) else 0)) * η (bitXor n p r)
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_bitXor]

@[simp]
theorem conjugateSystem_zero_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (p : Fin (2 ^ n)) :
    (0 : ConjugateSystem x) p = 0 :=
  rfl

@[simp]
theorem conjugateSystem_one_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (p : Fin (2 ^ n)) :
    (1 : ConjugateSystem x) p = if p = 0 then (1 : ℝ) else 0 :=
  rfl

@[simp]
theorem conjugateSystem_add_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) (p : Fin (2 ^ n)) :
    (η + ζ) p = η p + ζ p :=
  rfl

@[simp]
theorem conjugateSystem_neg_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η : ConjugateSystem x) (p : Fin (2 ^ n)) :
    (-η) p = -η p :=
  rfl

@[simp]
theorem conjugateSystem_sub_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) (p : Fin (2 ^ n)) :
    (η - ζ) p = η p - ζ p :=
  rfl

@[simp]
theorem conjugateSystem_smul_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (a : ℝ) (η : ConjugateSystem x) (p : Fin (2 ^ n)) :
    (a • η) p = a * η p :=
  rfl

theorem conjugateSystem_mul_apply {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (η ζ : ConjugateSystem x) (r : Fin (2 ^ n)) :
    (η * ζ) r = ∑ p : Fin (2 ^ n), η p * ζ (bitXor n p r) :=
  rfl

/-- Exponential action `x ^ η = ∏_{p=0}^{2^n-1} (x ^ {η_p})^{‡_p}` of a conjugate-system
element `η` on `x`. -/
noncomputable def conjEval {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (η : ConjugateSystem x) : Multicomplex.multiperplex ℝ (n + 1) :=
  ∏ p : Fin (2 ^ n), perplexConjOp n p (perplexRpow x (η p))

@[simp]
theorem conjEval_zero {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    conjEval x 0 = 1 := by
  simp [conjEval]

@[simp]
theorem conjEval_one {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    conjEval x 1 = x := by
  simp only [conjEval, conjugateSystem_one_apply]
  rw [Finset.prod_eq_single 0]
  · simp
  · intro p _ hp0
    simp [hp0]
  · intro h0
    exact False.elim (h0 (Finset.mem_univ 0))

/-- Exponential homomorphism property for addition in `ConjugateSystem x`:
`x ^ {η + ζ} = x ^ η * x ^ ζ` for strictly positive `x`. -/
theorem conjEval_add {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (η ζ : ConjugateSystem x) :
    conjEval x (η + ζ) = conjEval x η * conjEval x ζ := by
  simp only [conjEval, conjugateSystem_add_apply, perplexRpow_add hx, map_mul,
    Finset.prod_mul_distrib]

private theorem isStrictlyPositivePerplex_finset_prod {n : ℕ} (s : Finset (Fin (2 ^ n)))
    (f : Fin (2 ^ n) → Multicomplex.multiperplex ℝ (n + 1))
    (hf : ∀ p ∈ s, IsStrictlyPositivePerplex (f p)) :
    IsStrictlyPositivePerplex (∏ p ∈ s, f p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isStrictlyPositivePerplex_one n
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isStrictlyPositivePerplex_mul (hf a (Finset.mem_insert_self a s))
      (ih fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))

private theorem perplexRpow_finset_prod {n : ℕ} (s : Finset (Fin (2 ^ n)))
    (f : Fin (2 ^ n) → Multicomplex.multiperplex ℝ (n + 1))
    (hf : ∀ p ∈ s, IsStrictlyPositivePerplex (f p)) (a : ℝ) :
    perplexRpow (∏ p ∈ s, f p) a = ∏ p ∈ s, perplexRpow (f p) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      perplexRpow_mul_base (hf p (Finset.mem_insert_self p s))
        (isStrictlyPositivePerplex_finset_prod s f fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)),
      ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)]

private theorem perplexRpow_finset_sum {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (s : Finset (Fin (2 ^ n))) (c : Fin (2 ^ n) → ℝ) :
    perplexRpow x (∑ p ∈ s, c p) = ∏ p ∈ s, perplexRpow x (c p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp, perplexRpow_add hx, ih]

/-- Exponential compatibility with scalar multiplication in `ConjugateSystem x`:
`x ^ {a • η} = (x ^ η) ^ a` for strictly positive `x`. -/
theorem conjEval_smul {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (a : ℝ) (η : ConjugateSystem x) :
    conjEval x (a • η) = perplexRpow (conjEval x η) a := by
  have hpos : ∀ p ∈ (Finset.univ : Finset (Fin (2 ^ n))),
      IsStrictlyPositivePerplex (perplexConjOp n p (perplexRpow x (η p))) :=
    fun p _ ↦ isStrictlyPositivePerplex_perplexConjOp (isStrictlyPositivePerplex_perplexRpow hx _) p
  conv_rhs =>
    rw [conjEval, perplexRpow_finset_prod Finset.univ
      (fun p ↦ perplexConjOp n p (perplexRpow x (η p))) hpos a]
  simp only [conjEval, conjugateSystem_smul_apply]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_comm a (η p), perplexRpow_mul hx, perplexConjOp_rpow]

/-- Exponential compatibility with multiplication in `ConjugateSystem x`:
`x ^ {η * ζ} = (x ^ η) ^ ζ` for strictly positive `x`. -/
theorem conjEval_mul {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) (η ζ : ConjugateSystem x) :
    conjEval x (η * ζ) =
      ∏ q : Fin (2 ^ n), perplexConjOp n q (perplexRpow (conjEval x η) (ζ q)) := by
  have hpos : ∀ p ∈ (Finset.univ : Finset (Fin (2 ^ n))),
      IsStrictlyPositivePerplex (perplexConjOp n p (perplexRpow x (η p))) :=
    fun p _ ↦ isStrictlyPositivePerplex_perplexConjOp (isStrictlyPositivePerplex_perplexRpow hx _) p
  simp only [conjEval, conjugateSystem_mul_apply, perplexRpow_finset_sum hx, map_prod]
  rw [Finset.prod_comm]
  have hswap :
      (∏ p : Fin (2 ^ n), ∏ r : Fin (2 ^ n),
        perplexConjOp n r (perplexRpow x (η p * ζ (bitXor n p r)))) =
        ∏ q : Fin (2 ^ n), ∏ p : Fin (2 ^ n),
          perplexConjOp n q (perplexRpow (perplexConjOp n p (perplexRpow x (η p))) (ζ q)) := by
    have hinner : ∀ p : Fin (2 ^ n),
        (∏ r : Fin (2 ^ n),
          perplexConjOp n r (perplexRpow x (η p * ζ (bitXor n p r)))) =
          ∏ q : Fin (2 ^ n),
            perplexConjOp n q (perplexRpow (perplexConjOp n p (perplexRpow x (η p))) (ζ q)) := by
      intro p
      have hbij : Function.Bijective (fun q : Fin (2 ^ n) ↦ bitXor n p q) := by
        refine ⟨?_, fun r ↦ ⟨bitXor n p r, bitXor_cancel_left n p r⟩⟩
        intro q₁ q₂ h
        dsimp only at h
        rw [← bitXor_cancel_left n p q₁, h, bitXor_cancel_left]
      refine (Finset.prod_equiv (Equiv.ofBijective (fun q ↦ bitXor n p q) hbij)
        (fun _ ↦ by simp) (fun q _ ↦ ?_)).symm
      simp only [Equiv.ofBijective_apply]
      rw [bitXor_cancel_left n p q, perplexRpow_mul hx, ← perplexConjOp_rpow,
        ← AlgEquiv.mul_apply, perplexConjOp_mul, bitXor_comm n q p]
    simp_rw [hinner]
    exact Finset.prod_comm
  rw [hswap]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [perplexRpow_finset_prod Finset.univ
    (fun p ↦ perplexConjOp n p (perplexRpow x (η p))) hpos (ζ q), map_prod]

/-- Walsh-Hadamard character `(-1) ^ ⟨p, q⟩` on `Fin (2 ^ n)`. -/
def walshSign (n : ℕ) (p q : Fin (2 ^ n)) : ℝ :=
  (-1 : ℝ) ^ (bitInner n p q)

private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private theorem bitInner_bitXor_mod_two (n : ℕ) (p q r : Fin (2 ^ n)) :
    bitInner n p (bitXor n q r) % 2 = (bitInner n p q + bitInner n p r) % 2 := by
  rw [bitInner_def, bitInner_def, bitInner_def]
  conv_lhs => rw [Finset.sum_nat_mod]
  conv_rhs => rw [← Finset.sum_add_distrib, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bin_bitXor, Fin.add_def]
  have hp : (bin n p j).1 = 0 ∨ (bin n p j).1 = 1 := by
    have := (bin n p j).2
    omega
  have hq : (bin n q j).1 = 0 ∨ (bin n q j).1 = 1 := by
    have := (bin n q j).2
    omega
  have hr : (bin n r j).1 = 0 ∨ (bin n r j).1 = 1 := by
    have := (bin n r j).2
    omega
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> rcases hr with hr | hr <;>
    simp only [hp, hq, hr]; decide

private theorem walshSign_bitXor_right (n : ℕ) (p q r : Fin (2 ^ n)) :
    walshSign n p (bitXor n q r) = walshSign n p q * walshSign n p r := by
  simp only [walshSign, ← pow_add]
  exact neg_one_pow_eq_of_mod_two_eq (bitInner_bitXor_mod_two n p q r)

private theorem walshSign_bitXor_left (n : ℕ) (p p' q : Fin (2 ^ n)) :
    walshSign n (bitXor n p p') q = walshSign n p q * walshSign n p' q := by
  rw [walshSign, bitInner_comm, ← walshSign, walshSign_bitXor_right]
  simp only [walshSign, bitInner_comm]

private theorem sum_walshSign (n : ℕ) (d : Fin (2 ^ n)) :
    ∑ q : Fin (2 ^ n), walshSign n d q = if d = 0 then (2 : ℝ) ^ n else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [walshSign]
  · simp only [hd, ↓reduceIte]
    have hex : ∃ j : Fin n, bin n d j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hd
      apply (binEquiv n).injective
      ext j
      simp [hall j]
    obtain ⟨j, hj⟩ := hex
    classical
    let ej : Fin (2 ^ n) := val n (Pi.single j 1)
    have hinner : bitInner n d ej = 1 := by
      simp only [bitInner_def, ej, bin_val, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · have hd1 : (bin n d j).1 = 1 := by
          have hlt : (bin n d j).1 < 2 := (bin n d j).2
          have hne : (bin n d j).1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          omega
        rw [bin_apply] at hd1
        simp [hd1]
      · intro i _ hij
        simp [hij]
      · intro hjmem
        exact False.elim (hjmem (Finset.mem_univ j))
    have hsign_ej : walshSign n d ej = -1 := by
      simp [walshSign, hinner]
    have hinv :
        ∑ q : Fin (2 ^ n), walshSign n d q =
          ∑ q : Fin (2 ^ n), walshSign n d (bitXor n q ej) := by
      refine (Finset.sum_equiv (Equiv.ofBijective (fun q ↦ bitXor n q ej)
        (perplexConjOp_bijective_on_diagBasis n ej)) (fun _ ↦ by simp) (fun q _ ↦ ?_)).symm
      rfl
    have hneg : ∑ q : Fin (2 ^ n), walshSign n d q = -∑ q : Fin (2 ^ n), walshSign n d q := by
      conv_lhs => rw [hinv]
      simp only [walshSign_bitXor_right, hsign_ej, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Walsh-Hadamard primitive idempotent `‡̃_p = 2^{-n} ∑_q (-1)^{⟨p, q⟩} ‡_q` in
`ConjugateSystem x`. -/
@[expose] noncomputable def walshIdem {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (p : Fin (2 ^ n)) : ConjugateSystem x where
  coeff q := ((2 : ℝ) ^ n)⁻¹ * walshSign n p q

@[simp]
theorem walshIdem_apply {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (p q : Fin (2 ^ n)) :
    walshIdem x p q = ((2 : ℝ) ^ n)⁻¹ * walshSign n p q :=
  rfl

private theorem walshIdem_mul {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (p p' : Fin (2 ^ n)) :
    walshIdem x p * walshIdem x p' = if p = p' then walshIdem x p else 0 := by
  ext r
  change (walshIdem x p * walshIdem x p') r = (if p = p' then walshIdem x p else 0) r
  have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [conjugateSystem_mul_apply]
  have hterm :
      ∑ q : Fin (2 ^ n), walshIdem x p q * walshIdem x p' (bitXor n q r) =
        (((2 : ℝ) ^ n)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * walshSign n p' r)) *
          ∑ q : Fin (2 ^ n), walshSign n (bitXor n p p') q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [walshIdem_apply, walshSign_bitXor_right, walshSign_bitXor_left]
    ring
  rw [hterm, sum_walshSign]
  by_cases hpp : p = p'
  · subst hpp
    simp only [bitXor_self, ↓reduceIte, walshIdem_apply]
    field_simp [hpow_ne]
  · have hd : bitXor n p p' ≠ 0 := fun h ↦ hpp (by
      rw [← bitXor_cancel_right n p p', h, zero_bitXor])
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpp), ite_eq_right_iff.mpr (fun h ↦ absurd h hd),
      mul_zero, conjugateSystem_zero_apply]

private theorem sum_walshIdem {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    ∑ p : Fin (2 ^ n), walshIdem x p = 1 := by
  ext q
  change (∑ p : Fin (2 ^ n), walshIdem x p) q = (1 : ConjugateSystem x) q
  have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hcoord :
      (∑ p : Fin (2 ^ n), walshIdem x p) q =
        ((2 : ℝ) ^ n)⁻¹ * ∑ p : Fin (2 ^ n), walshSign n q p := by
    have heval : ∀ (s : Finset (Fin (2 ^ n))),
        (∑ p ∈ s, walshIdem x p) q = ∑ p ∈ s, walshIdem x p q := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, conjugateSystem_zero_apply]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, conjugateSystem_add_apply, ih]
    rw [heval Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [walshIdem_apply, walshSign, bitInner_comm]
  rw [hcoord, sum_walshSign, conjugateSystem_one_apply]
  by_cases hq : q = 0
  · subst hq
    simp [hpow_ne]
  · simp [hq]

private theorem mul_walshIdem_self {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (η : ConjugateSystem x) (p : Fin (2 ^ n)) :
    (η * walshIdem x p) * walshIdem x p =
      ((2 : ℝ) ^ n * (η * walshIdem x p) 0) • walshIdem x p := by
  have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  ext r
  change ((η * walshIdem x p) * walshIdem x p) r =
    (((2 : ℝ) ^ n * (η * walshIdem x p) 0) • walshIdem x p) r
  simp only [conjugateSystem_mul_apply, conjugateSystem_smul_apply, walshIdem_apply]
  have hsum :
      ∑ q : Fin (2 ^ n), (∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ *
        walshSign n p (bitXor n s q))) *
        (((2 : ℝ) ^ n)⁻¹ * walshSign n p (bitXor n q r)) =
        (((2 : ℝ) ^ n)⁻¹ * walshSign n p r) *
          ∑ q : Fin (2 ^ n), (∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ *
            walshSign n p (bitXor n s q))) * walshSign n p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [walshSign_bitXor_right]
    ring
  have hqeq :
      ∑ q : Fin (2 ^ n), (∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ *
        walshSign n p (bitXor n s q))) * walshSign n p q =
        ∑ q : Fin (2 ^ n), η q * walshSign n p q := by
    have h1' :
        ∑ q : Fin (2 ^ n), (∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ *
          walshSign n p (bitXor n s q))) * walshSign n p q =
          ∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ * walshSign n p s) *
            ∑ q : Fin (2 ^ n), (walshSign n p q * walshSign n p q) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [walshSign_bitXor_right]
      ring
    rw [h1']
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsq : ∀ q : Fin (2 ^ n), walshSign n p q * walshSign n p q = 1 := by
      intro q
      simp only [walshSign, ← pow_add, ← two_mul, pow_mul]
      norm_num
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    field_simp [hpow_ne]
  have hzero :
      ∑ s : Fin (2 ^ n), η s * (((2 : ℝ) ^ n)⁻¹ * walshSign n p (bitXor n s 0)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ q : Fin (2 ^ n), η q * walshSign n p q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [bitXor_zero]
    ring
  rw [hsum, hqeq, hzero]
  field_simp [hpow_ne]

/-- Canonical Walsh-Hadamard diagonal basis `{‡̃_p}_{p=0}^{2^n-1}` of `ConjugateSystem x`. -/
noncomputable def conjugateDiagBasis {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    Module.Basis (Fin (2 ^ n)) ℝ (ConjugateSystem x) :=
  Module.Basis.mk
    (v := walshIdem x)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg p
      have hmul := congrArg (fun η ↦ η * walshIdem x p) hg
      rw [zero_mul, Finset.sum_mul] at hmul
      have hsingle :
          ∑ q : Fin (2 ^ n), (g q • walshIdem x q) * walshIdem x p =
            g p • walshIdem x p := by
        rw [Finset.sum_eq_single p]
        · rw [smul_mul_assoc, walshIdem_mul, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro q _ hqp
          rw [smul_mul_assoc, walshIdem_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hqp, smul_zero]
        · intro hp
          exact False.elim (hp (Finset.mem_univ p))
      rw [hsingle] at hmul
      have h0 := congrArg (fun η : ConjugateSystem x ↦ η 0) hmul
      have hpow_ne : ((2 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      change (g p • walshIdem x p) 0 = (0 : ℝ) at h0
      simp only [conjugateSystem_smul_apply, walshIdem_apply, walshSign,
        bitInner_zero, pow_zero, mul_one, mul_eq_zero, inv_eq_zero] at h0
      exact h0.resolve_right hpow_ne)
    (by
      intro η _
      have hexp : η = ∑ p : Fin (2 ^ n),
          ((2 : ℝ) ^ n * (η * walshIdem x p) 0) • walshIdem x p := by
        have h1 : η = ∑ p : Fin (2 ^ n), η * walshIdem x p := by
          rw [← Finset.mul_sum, sum_walshIdem, mul_one]
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_walshIdem_self, mul_assoc, walshIdem_mul,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [hexp]
      exact Submodule.sum_mem _ fun p _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

@[simp]
theorem conjugateDiagBasis_apply {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1))
    (p : Fin (2 ^ n)) :
    conjugateDiagBasis x p = walshIdem x p :=
  Module.Basis.mk_apply _ _ p

/-- `conjugateDiagBasis x` is a multiplicative diagonal basis of `ConjugateSystem x`. -/
theorem conjugateDiagBasis_isDiagBasis {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    IsDiagBasis (conjugateDiagBasis x) := by
  intro p q
  simp only [conjugateDiagBasis_apply, walshIdem_mul]

/-- The diagonal basis elements of `ConjugateSystem x` sum to `1`. -/
theorem sum_conjugateDiagBasis {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    ∑ p : Fin (2 ^ n), conjugateDiagBasis x p = 1 := by
  simp [sum_walshIdem]

/-- `ConjugateSystem x` is isomorphic as an `ℝ`-algebra to `Multicomplex.multiperplex ℝ (n + 1)`.
-/
noncomputable def conjugateSystemAlgEquiv {n : ℕ} (x : Multicomplex.multiperplex ℝ (n + 1)) :
    ConjugateSystem x ≃ₐ[ℝ] Multicomplex.multiperplex ℝ (n + 1) :=
  let b₁ := conjugateDiagBasis x
  let b₂ := Multicomplex.multiperplexBasis ℝ n
  let φ := nonUnitalAlgHomOfSameMultIndex b₁ b₂
    (conjugateDiagBasis_isDiagBasis x).hasMultIndex (multiperplexBasis_isDiagBasis n).hasMultIndex
  have h1 : φ 1 = 1 := by
    rw [← sum_conjugateDiagBasis x, map_sum]
    have hsum : ∑ p : Fin (2 ^ n), φ (b₁ p) = ∑ p : Fin (2 ^ n), b₂ p :=
      Finset.sum_congr rfl fun p _ ↦
        nonUnitalAlgHomOfSameMultIndex_apply_basis b₁ b₂
          (conjugateDiagBasis_isDiagBasis x).hasMultIndex
          (multiperplexBasis_isDiagBasis n).hasMultIndex p
    rw [hsum]
    apply Subtype.ext
    change (Multicomplex.multiperplex ℝ (n + 1)).val (∑ p : Fin (2 ^ n), b₂ p) = 1
    rw [map_sum]
    simp only [b₂, Subalgebra.val_apply, Multicomplex.multiperplexBasis_apply,
      Multicomplex.sum_canonIdem]
  { toFun := b₁.equiv b₂ (Equiv.refl _)
    invFun := (b₁.equiv b₂ (Equiv.refl _)).symm
    left_inv := (b₁.equiv b₂ (Equiv.refl _)).left_inv
    right_inv := (b₁.equiv b₂ (Equiv.refl _)).right_inv
    map_add' := fun a b ↦ φ.map_add a b
    map_mul' := fun a b ↦ φ.map_mul a b
    commutes' := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have hact : (b₁.equiv b₂ (Equiv.refl _)) (r • 1) = φ (r • 1) := rfl
      rw [hact, map_smul, h1] }

/-- Product decomposition of a strictly positive multiperplex element `x` over the diagonal basis
`conjugateDiagBasis x`: `x = x^{∑_p ‡̃_p} = ∏_p x^{‡̃_p}`. -/
theorem prod_conjEval_conjugateDiagBasis {n : ℕ} {x : Multicomplex.multiperplex ℝ (n + 1)}
    (hx : IsStrictlyPositivePerplex x) :
    ∏ p : Fin (2 ^ n), conjEval x (conjugateDiagBasis x p) = x := by
  have hprod :
      ∀ s : Finset (Fin (2 ^ n)),
        ∏ p ∈ s, conjEval x (conjugateDiagBasis x p) =
          conjEval x (∑ p ∈ s, conjugateDiagBasis x p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.sum_insert hp, conjEval_add hx, ih]
  rw [hprod Finset.univ, sum_conjugateDiagBasis, conjEval_one]

/-- Counterexample in the genuine multiperplex algebra `Multicomplex.multiperplex ℝ (n + 1)`:
`x = -1` is invertible (`IsUnit (-1)`), yet there is no element `y` satisfying `y ^ 2 = -1`, so
real exponentiation at `a = 1 / 2` cannot exist inside the real algebra `𝔻_n` on arbitrary
invertible elements. -/
theorem neg_one_isUnit_and_not_exists_sq_multiperplex (n : ℕ) :
    IsUnit (-1 : Multicomplex.multiperplex ℝ (n + 1)) ∧
      ¬ ∃ y : Multicomplex.multiperplex ℝ (n + 1), y ^ 2 = -1 := by
  refine ⟨isUnit_one.neg, ?_⟩
  rintro ⟨y, hy⟩
  have hproj := congrArg (Multicomplex.projPerplex ℝ n 0) hy
  simp only [map_pow, map_neg, map_one] at hproj
  nlinarith [sq_nonneg (Multicomplex.projPerplex ℝ n 0 y)]

/-- Convention-independent impossibility theorem at `x = -1 ∈ Multicomplex.multiperplex ℝ (n + 1)`:
although `-1` is invertible (`IsUnit (-1)`), there exists no real-exponent power map
`f : ℝ → Multicomplex.multiperplex ℝ (n + 1)` satisfying `f 1 = -1` and
`∀ a b, f (a + b) = f a * f b`, since `f (1 / 2) ^ 2 = f 1 = -1` has no solution in
`Multicomplex.multiperplex ℝ (n + 1)`. -/
theorem no_real_pow_hom_neg_one (n : ℕ) :
    IsUnit (-1 : Multicomplex.multiperplex ℝ (n + 1)) ∧
      ¬ IsStrictlyPositivePerplex (-1 : Multicomplex.multiperplex ℝ (n + 1)) ∧
      ¬ ∃ f : ℝ → Multicomplex.multiperplex ℝ (n + 1),
          f 1 = -1 ∧ ∀ a b : ℝ, f (a + b) = f a * f b := by
  refine ⟨isUnit_one.neg, ?_, ?_⟩
  · intro hpos
    have h0 := hpos 0
    simp only [map_neg, map_one] at h0
    linarith
  · rintro ⟨f, hf1, hfadd⟩
    have hsq : f (1 / 2) ^ 2 = -1 := by
      calc
        f (1 / 2) ^ 2 = f (1 / 2) * f (1 / 2) := sq (f (1 / 2))
        _ = f ((1 / 2 : ℝ) + 1 / 2) := (hfadd (1 / 2) (1 / 2)).symm
        _ = f 1 := by norm_num
        _ = -1 := hf1
    exact (neg_one_isUnit_and_not_exists_sq_multiperplex n).2 ⟨f (1 / 2), hsq⟩

/-- Exact maximality of `IsStrictlyPositivePerplex` in `Multicomplex.multiperplex ℝ (n + 1)`:
for every invertible element `x` that is not strictly positive (`¬ IsStrictlyPositivePerplex x`),
there exists no real-exponent power map `f : ℝ → Multicomplex.multiperplex ℝ (n + 1)` satisfying
`f 1 = x` and `∀ a b, f (a + b) = f a * f b`. -/
theorem no_real_pow_hom_of_not_isStrictlyPositivePerplex {n : ℕ}
    {x : Multicomplex.multiperplex ℝ (n + 1)} (hx : IsUnit x)
    (hneg : ¬ IsStrictlyPositivePerplex x) :
    ¬ ∃ f : ℝ → Multicomplex.multiperplex ℝ (n + 1),
        f 1 = x ∧ ∀ a b : ℝ, f (a + b) = f a * f b := by
  simp only [IsStrictlyPositivePerplex, not_forall, not_lt] at hneg
  obtain ⟨k, hk_le⟩ := hneg
  have hunit_k : IsUnit (Multicomplex.projPerplex ℝ n k x) :=
    RingHom.isUnit_map (Multicomplex.projPerplex ℝ n k).toRingHom hx
  have hk_lt : Multicomplex.projPerplex ℝ n k x < 0 :=
    lt_of_le_of_ne hk_le hunit_k.ne_zero
  rintro ⟨f, hf1, hfadd⟩
  have hsq : f (1 / 2) ^ 2 = x := by
    calc
      f (1 / 2) ^ 2 = f (1 / 2) * f (1 / 2) := sq (f (1 / 2))
      _ = f ((1 / 2 : ℝ) + 1 / 2) := (hfadd (1 / 2) (1 / 2)).symm
      _ = f 1 := by norm_num
      _ = x := hf1
  have hproj := congrArg (Multicomplex.projPerplex ℝ n k) hsq
  rw [map_pow] at hproj
  nlinarith [sq_nonneg (Multicomplex.projPerplex ℝ n k (f (1 / 2)))]

end ConjugateSystemAlgebra

end Papers.arxiv_2509_23369
