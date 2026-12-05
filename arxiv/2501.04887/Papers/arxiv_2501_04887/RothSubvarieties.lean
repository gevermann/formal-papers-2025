module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04887.RothSpreadingOut
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Roth Subvariety Cleared Models, Jacobian Ranks, and `ZMod p` Bridges

This module constructs the cleared integer polynomial models, characteristic-zero Jacobian rank
bounds, and mod-`p` zero-locus bridges for the smooth subvarieties appearing in Section 4 of Zi Li
Lim's proof of the dimension bound for the Roth variety for corners:

- Cleared rational linear combinations `clearedRatSum` and parametric variants
  `clearedRatSumSubParam`, together with their evaluation and partial-derivative identities.
- Cleared integer systems and open-locus polynomials for `Y_gen`, `Z'_gen`, `X_{a,b,gen}`, and
  `W_{a,b,gen}`, their characteristic-zero Jacobian rank bounds (`rank_rothClearedPolys_ge_ten`,
  `rank_zPrimeClearedPolys_ge_three`, `rank_xParamClearedPolys_ge_two`,
  `rank_wParamClearedPolys_ge_two`), and their `ZMod p` bridges.

## Main declarations

- `clearedRatSum`, `clearedRatSumSubParam`
- `rothClearedPolys`, `rothOpenPoly`, `rank_rothClearedPolys_ge_ten`, `zmod_mem_rothOpen_of_det_ne`
- `IsOnZPrime`, `zPrimeFinset`, `zPrimeClearedPolys`, `zPrimeOpenPoly`,
  `rank_zPrimeClearedPolys_ge_three`, `zmod_mem_zPrimeOpen_of_det_ne`
- `IsOnXFiber`, `xFiberFinset`, `xParamClearedPolys`, `xParamOpenPoly`,
  `rank_xParamClearedPolys_ge_two`, `zmod_mem_xParamOpen_of_det_ne`
- `IsOnWFiber`, `wFiberFinset`, `wParamClearedPolys`, `wParamOpenPoly`,
  `rank_wParamClearedPolys_ge_two`, `zmod_mem_wParamOpen_of_det_ne`

## Source correspondence

Corresponds to Steps 1, 2, 4, and 8 of the proof of Theorem 4.2 (`\label{thm: dim}`) in Section 4
of Zi Li Lim (`arXiv:2501.04887v1`).
-/

public section

namespace Papers.arxiv_2501_04887

open Finset Matrix
open scoped BigOperators Polynomial

/-! ### 1. Cleared rational linear combinations and partial derivatives -/

section ClearedRatSum

private lemma aeval_int_eq_eval_map {σ R : Type*} [CommRing R] (x : σ → R)
    (f : MvPolynomial σ ℤ) :
    MvPolynomial.aeval x f = MvPolynomial.eval x (f.map (Int.castRingHom R)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_map,
    Subsingleton.elim (Int.castRingHom R) (algebraMap ℤ R)]

private lemma mvVarPoly_X {R : Type*} [CommSemiring R] {n : ℕ} (k : Fin n) :
    mvVarPoly k (Polynomial.X : R[X]) = MvPolynomial.X k := by
  simp [mvVarPoly_def, Polynomial.coe_eval₂RingHom]

private lemma pderiv_mvVarPoly {R : Type*} [CommRing R] {n : ℕ} (i k : Fin n) (p : R[X]) :
    MvPolynomial.pderiv i (mvVarPoly k p) =
      if i = k then mvVarPoly k p.derivative else 0 := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp [mvVarPoly_def]
  | add f g hf hg =>
    rw [mvVarPoly_def, map_add, map_add, Polynomial.derivative_add, ← mvVarPoly_def,
      ← mvVarPoly_def, hf, hg]
    split_ifs <;> simp [mvVarPoly_def]
  | monomial d a ih =>
    let g : R[X] := Polynomial.C a * Polynomial.X ^ d
    have hmul : Polynomial.C a * Polynomial.X ^ (d + 1) = g * Polynomial.X := by
      dsimp only [g]; ring
    have hg_ih : MvPolynomial.pderiv i (mvVarPoly k g) =
        if i = k then mvVarPoly k g.derivative else 0 := ih
    have hd_mul : (g * Polynomial.X).derivative = g.derivative * Polynomial.X + g := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    rw [hmul, mvVarPoly_def, map_mul, ← mvVarPoly_def, ← mvVarPoly_def, mvVarPoly_X,
      MvPolynomial.pderiv_mul, hg_ih, hd_mul]
    split_ifs with hik
    · subst hik
      rw [MvPolynomial.pderiv_X_self, mvVarPoly_def i (g.derivative * Polynomial.X + g),
        RingHom.map_add, RingHom.map_mul, ← mvVarPoly_def, ← mvVarPoly_def, ← mvVarPoly_def,
        mvVarPoly_X]
      ring
    · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hik)]
      ring

private lemma pderiv_prod_eq_zero {σ R ι : Type*} [CommSemiring R] (i : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) (h0 : ∀ x ∈ s, MvPolynomial.pderiv i (f x) = 0) :
    MvPolynomial.pderiv i (∏ x ∈ s, f x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul,
      h0 a (Finset.mem_insert_self a s),
      ih (fun x hx ↦ h0 x (Finset.mem_insert_of_mem hx))]
    simp

/-- Cleared integer polynomial corresponding to the rational linear combination
`∑ r : Fin k, ε r * (A(y_{idx r}) / B(y_{idx r}))`. -/
noncomputable def clearedRatSum {n k : ℕ} (idx : Fin k → Fin n) (ε : Fin k → ℤ)
    (A B : ℤ[X]) : MvPolynomial (Fin n) ℤ :=
  ∑ r : Fin k, MvPolynomial.C (ε r) * mvVarPoly (idx r) A *
    ∏ s ∈ Finset.univ.erase r, mvVarPoly (idx s) B

/-- Definitional expansion of `clearedRatSum`. -/
theorem clearedRatSum_def {n k : ℕ} (idx : Fin k → Fin n) (ε : Fin k → ℤ) (A B : ℤ[X]) :
    clearedRatSum idx ε A B =
      ∑ r : Fin k, MvPolynomial.C (ε r) * mvVarPoly (idx r) A *
        ∏ s ∈ Finset.univ.erase r, mvVarPoly (idx s) B := by
  rfl

/-- Parametric cleared integer polynomial corresponding to
`(∑ r : Fin k, ε r * (A(y_{idx r}) / B(y_{idx r}))) - a_{pIdx}`. -/
noncomputable def clearedRatSumSubParam {pdim n k : ℕ} (pIdx : Fin pdim)
    (idx : Fin k → Fin n) (ε : Fin k → ℤ) (A B : ℤ[X]) :
    MvPolynomial (Fin pdim ⊕ Fin n) ℤ :=
  MvPolynomial.rename Sum.inr (clearedRatSum idx ε A B) -
    MvPolynomial.X (Sum.inl pIdx) *
      ∏ s : Fin k, MvPolynomial.rename Sum.inr (mvVarPoly (idx s) B)

/-- Definitional expansion of `clearedRatSumSubParam`. -/
theorem clearedRatSumSubParam_def {pdim n k : ℕ} (pIdx : Fin pdim) (idx : Fin k → Fin n)
    (ε : Fin k → ℤ) (A B : ℤ[X]) :
    clearedRatSumSubParam pIdx idx ε A B =
      MvPolynomial.rename Sum.inr (clearedRatSum idx ε A B) -
        MvPolynomial.X (Sum.inl pIdx) *
          ∏ s : Fin k, MvPolynomial.rename Sum.inr (mvVarPoly (idx s) B) := by
  rfl

/-- Evaluation of `clearedRatSum` along `φ : ℤ →+* K` at non-roots of `B`. -/
theorem eval_map_clearedRatSum {n k : ℕ} (idx : Fin k → Fin n) (ε : Fin k → ℤ) (A B : ℤ[X])
    {K : Type*} [Field K] (φ : ℤ →+* K) (y : Fin n → K)
    (hB : ∀ r : Fin k, (B.map φ).eval (y (idx r)) ≠ 0) :
    MvPolynomial.eval y ((clearedRatSum idx ε A B).map φ) =
      (∏ s : Fin k, (B.map φ).eval (y (idx s))) *
        ∑ r : Fin k, (ε r : K) * ((A.map φ).eval (y (idx r)) / (B.map φ).eval (y (idx r))) := by
  rw [clearedRatSum_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [map_mul, MvPolynomial.map_C, map_mvVarPoly, map_prod,
    MvPolynomial.eval_C, eval_mvVarPoly]
  have hφ : φ (ε r) = (ε r : K) := by
    rw [Subsingleton.elim φ (Int.castRingHom K)]; rfl
  rw [hφ, ← Finset.mul_prod_erase Finset.univ (fun s ↦ (B.map φ).eval (y (idx s)))
    (Finset.mem_univ r)]
  have hBr := hB r
  field_simp [hBr]

/-- Evaluation of `clearedRatSumSubParam` along `φ : ℤ →+* K` at non-roots of `B`. -/
theorem eval_map_clearedRatSumSubParam {pdim n k : ℕ} (pIdx : Fin pdim)
    (idx : Fin k → Fin n) (ε : Fin k → ℤ) (A B : ℤ[X])
    {K : Type*} [Field K] (φ : ℤ →+* K) (param : Fin pdim → K) (y : Fin n → K)
    (hB : ∀ r : Fin k, (B.map φ).eval (y (idx r)) ≠ 0) :
    MvPolynomial.eval (Sum.elim param y) ((clearedRatSumSubParam pIdx idx ε A B).map φ) =
      (∏ s : Fin k, (B.map φ).eval (y (idx s))) *
        ((∑ r : Fin k, (ε r : K) *
          ((A.map φ).eval (y (idx r)) / (B.map φ).eval (y (idx r)))) - param pIdx) := by
  simp only [clearedRatSumSubParam_def, map_sub, map_mul, MvPolynomial.map_rename,
    MvPolynomial.map_X, map_prod, MvPolynomial.eval_rename, MvPolynomial.eval_X,
    Sum.elim_inl, Function.comp_def, Sum.elim_inr, map_mvVarPoly, eval_mvVarPoly]
  rw [eval_map_clearedRatSum idx ε A B φ y hB]
  ring

/-- Outside the range of `idx`, `pderiv i` of `clearedRatSum` vanishes identically. -/
theorem pderiv_clearedRatSum_of_notMem_range {n k : ℕ} (idx : Fin k → Fin n)
    (ε : Fin k → ℤ) (A B : ℤ[X]) {i : Fin n} (hi : i ∉ Set.range idx) :
    MvPolynomial.pderiv i (clearedRatSum idx ε A B) = 0 := by
  have hne : ∀ r : Fin k, i ≠ idx r := fun r h ↦ hi ⟨r, h.symm⟩
  rw [clearedRatSum_def, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    pderiv_mvVarPoly, ite_eq_right (hne r),
    pderiv_prod_eq_zero i _ _ (fun s _ ↦ by rw [pderiv_mvVarPoly, ite_eq_right (hne s)])]
  simp

/-- Outside the range of `idx`, `pderiv (Sum.inr i)` of `clearedRatSumSubParam` vanishes. -/
theorem pderiv_clearedRatSumSubParam_of_notMem_range {pdim n k : ℕ} (pIdx : Fin pdim)
    (idx : Fin k → Fin n) (ε : Fin k → ℤ) (A B : ℤ[X]) {i : Fin n}
    (hi : i ∉ Set.range idx) :
    MvPolynomial.pderiv (Sum.inr i) (clearedRatSumSubParam pIdx idx ε A B) = 0 := by
  have hne : ∀ r : Fin k, i ≠ idx r := fun r h ↦ hi ⟨r, h.symm⟩
  rw [clearedRatSumSubParam_def, map_sub, MvPolynomial.pderiv_rename Sum.inr_injective,
    pderiv_clearedRatSum_of_notMem_range idx ε A B hi, map_zero, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_X_of_ne (by simp),
    pderiv_prod_eq_zero (Sum.inr i) _ _ (fun s _ ↦ by
      rw [MvPolynomial.pderiv_rename Sum.inr_injective, pderiv_mvVarPoly, ite_eq_right (hne s),
        map_zero])]
  simp

private lemma mul_pderiv_clearedRatSum_sub {n k : ℕ} {idx : Fin k → Fin n}
    (hInj : Function.Injective idx) (ε : Fin k → ℤ) (A B : ℤ[X]) (r₀ : Fin k) :
    mvVarPoly (idx r₀) B * MvPolynomial.pderiv (idx r₀) (clearedRatSum idx ε A B) -
        mvVarPoly (idx r₀) B.derivative * clearedRatSum idx ε A B =
      MvPolynomial.C (ε r₀) * mvVarPoly (idx r₀) (A.derivative * B - A * B.derivative) *
        ∏ s ∈ Finset.univ.erase r₀, mvVarPoly (idx s) B := by
  rw [clearedRatSum_def, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single r₀]
  · have hprod0 : MvPolynomial.pderiv (idx r₀)
        (∏ s ∈ Finset.univ.erase r₀, mvVarPoly (idx s) B) = 0 :=
      pderiv_prod_eq_zero _ _ _ fun s hs ↦ by
        rw [pderiv_mvVarPoly, ite_eq_right (hInj.ne (Finset.mem_erase.mp hs).1.symm)]
    rw [MvPolynomial.pderiv_mul, hprod0, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      pderiv_mvVarPoly, ite_eq_left rfl]
    simp only [mvVarPoly_def, map_sub, map_mul]
    ring
  · intro r _ hr
    have hr₀_mem : r₀ ∈ Finset.univ.erase r :=
      Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ _⟩
    have hsplit := (Finset.mul_prod_erase (Finset.univ.erase r)
      (fun s ↦ mvVarPoly (idx s) B) hr₀_mem).symm
    have hprod0 : MvPolynomial.pderiv (idx r₀)
        (∏ s ∈ (Finset.univ.erase r).erase r₀, mvVarPoly (idx s) B) = 0 :=
      pderiv_prod_eq_zero _ _ _ fun s hs ↦ by
        rw [pderiv_mvVarPoly, ite_eq_right (hInj.ne (Finset.mem_erase.mp hs).1.symm)]
    have hpA : MvPolynomial.pderiv (idx r₀) (MvPolynomial.C (ε r) * mvVarPoly (idx r) A) = 0 := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, pderiv_mvVarPoly,
        ite_eq_right (hInj.ne hr.symm)]
      simp
    have hpB : MvPolynomial.pderiv (idx r₀)
        (mvVarPoly (idx r₀) B * ∏ s ∈ (Finset.univ.erase r).erase r₀, mvVarPoly (idx s) B) =
        mvVarPoly (idx r₀) B.derivative *
          ∏ s ∈ (Finset.univ.erase r).erase r₀, mvVarPoly (idx s) B := by
      rw [MvPolynomial.pderiv_mul, hprod0, pderiv_mvVarPoly, ite_eq_left rfl]
      ring
    rw [hsplit, MvPolynomial.pderiv_mul, hpA, hpB]
    ring
  · intro h
    exact absurd (Finset.mem_univ r₀) h

/-- Partial derivative evaluation of `clearedRatSum` at `idx r₀` when `clearedRatSum` vanishes
and `ratDen P` has no roots at `y ∘ idx`. -/
theorem aeval_pderiv_clearedRatSum_idx {n k : ℕ} {idx : Fin k → Fin n}
    (hInj : Function.Injective idx) (ε : Fin k → ℤ) (P : RatFunc ℚ)
    {L : Type*} [Field L] (y : Fin n → L)
    (hzero : MvPolynomial.aeval y (clearedRatSum idx ε (ratNum P) (ratDen P)) = 0)
    (hB : ∀ r : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx r)) ≠ 0)
    (r₀ : Fin k) :
    MvPolynomial.aeval y
        (MvPolynomial.pderiv (idx r₀) (clearedRatSum idx ε (ratNum P) (ratDen P))) =
      (∏ s : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx s))) *
        ((ε r₀ : L) * ratDerivEvalIn (Int.castRingHom L) P (y (idx r₀))) := by
  let φ := Int.castRingHom L
  have hid := congrArg (MvPolynomial.aeval y)
    (mul_pderiv_clearedRatSum_sub hInj ε (ratNum P) (ratDen P) r₀)
  rw [map_sub, map_mul, map_mul, hzero, mul_zero, sub_zero, map_mul, map_mul,
    ← ratDerivNum_def P] at hid
  simp only [aeval_int_eq_eval_map y (mvVarPoly _ _), aeval_int_eq_eval_map y (MvPolynomial.C _),
    aeval_int_eq_eval_map y (∏ _ ∈ _, _), MvPolynomial.map_C, Int.coe_castRingHom,
    MvPolynomial.eval_C, map_mvVarPoly, eval_mvVarPoly, map_prod] at hid
  have hBr₀ : ((ratDen P).map φ).eval (y (idx r₀)) ≠ 0 := hB r₀
  have hdDen : ((ratDerivDen P).map φ).eval (y (idx r₀)) =
      ((ratDen P).map φ).eval (y (idx r₀)) ^ 2 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ ((ratDen P).map φ).eval (y (idx s)))
    (Finset.mem_univ r₀), ratDerivEvalIn_def]
  apply mul_left_cancel₀ hBr₀
  dsimp only [φ] at hid hBr₀ hdDen ⊢
  rw [hid, hdDen]
  field_simp [hBr₀]

/-- Partial derivative evaluation of `clearedRatSumSubParam` at `Sum.inr (idx r₀)` when
`clearedRatSumSubParam` vanishes and `ratDen P` has no roots at `y ∘ idx`. -/
theorem aeval_pderiv_clearedRatSumSubParam_idx {pdim n k : ℕ} (pIdx : Fin pdim)
    {idx : Fin k → Fin n} (hInj : Function.Injective idx) (ε : Fin k → ℤ) (P : RatFunc ℚ)
    {L : Type*} [Field L] (a : Fin pdim → L) (y : Fin n → L)
    (hzero : MvPolynomial.aeval (Sum.elim a y)
      (clearedRatSumSubParam pIdx idx ε (ratNum P) (ratDen P)) = 0)
    (hB : ∀ r : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx r)) ≠ 0)
    (r₀ : Fin k) :
    MvPolynomial.aeval (Sum.elim a y)
        (MvPolynomial.pderiv (Sum.inr (idx r₀))
          (clearedRatSumSubParam pIdx idx ε (ratNum P) (ratDen P))) =
      (∏ s : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx s))) *
        ((ε r₀ : L) * ratDerivEvalIn (Int.castRingHom L) P (y (idx r₀))) := by
  let φ := Int.castRingHom L
  let B := ratDen P
  let ren : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin pdim ⊕ Fin n) ℤ :=
    MvPolynomial.rename Sum.inr
  have hp_prod : MvPolynomial.pderiv (idx r₀) (∏ s : Fin k, mvVarPoly (idx s) B) =
      mvVarPoly (idx r₀) B.derivative *
        ∏ s ∈ Finset.univ.erase r₀, mvVarPoly (idx s) B := by
    rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ mvVarPoly (idx s) B) (Finset.mem_univ r₀),
      MvPolynomial.pderiv_mul, pderiv_mvVarPoly, ite_eq_left rfl,
      pderiv_prod_eq_zero _ _ _ (fun s hs ↦ by
        rw [pderiv_mvVarPoly, ite_eq_right (hInj.ne (Finset.mem_erase.mp hs).1.symm)])]
    ring
  have hp_sub : MvPolynomial.pderiv (Sum.inr (idx r₀))
      (clearedRatSumSubParam pIdx idx ε (ratNum P) B) =
      ren (MvPolynomial.pderiv (idx r₀) (clearedRatSum idx ε (ratNum P) B)) -
        MvPolynomial.X (Sum.inl pIdx) *
          ren (MvPolynomial.pderiv (idx r₀) (∏ s : Fin k, mvVarPoly (idx s) B)) := by
    rw [clearedRatSumSubParam_def, map_sub, MvPolynomial.pderiv_rename Sum.inr_injective,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (by simp), zero_mul, zero_add]
    change _ - MvPolynomial.X (Sum.inl pIdx) *
      MvPolynomial.pderiv (Sum.inr (idx r₀)) (∏ s : Fin k, ren (mvVarPoly (idx s) B)) = _
    rw [← map_prod ren, MvPolynomial.pderiv_rename Sum.inr_injective]
  have hid_poly :
      ren (mvVarPoly (idx r₀) B) *
          MvPolynomial.pderiv (Sum.inr (idx r₀))
            (clearedRatSumSubParam pIdx idx ε (ratNum P) B) -
        ren (mvVarPoly (idx r₀) B.derivative) *
          clearedRatSumSubParam pIdx idx ε (ratNum P) B =
      ren (MvPolynomial.C (ε r₀) * mvVarPoly (idx r₀) (ratDerivNum P) *
          ∏ s ∈ Finset.univ.erase r₀, mvVarPoly (idx s) B) := by
    rw [hp_sub, clearedRatSumSubParam_def]
    change ren (mvVarPoly (idx r₀) B) * _ -
      ren (mvVarPoly (idx r₀) B.derivative) *
        (ren (clearedRatSum idx ε (ratNum P) B) -
          MvPolynomial.X (Sum.inl pIdx) * ∏ s : Fin k, ren (mvVarPoly (idx s) B)) = _
    rw [← map_prod ren, hp_prod,
      ← Finset.mul_prod_erase Finset.univ (fun s ↦ mvVarPoly (idx s) B) (Finset.mem_univ r₀)]
    have hmul_sub := congrArg ren (mul_pderiv_clearedRatSum_sub hInj ε (ratNum P) B r₀)
    rw [map_sub, map_mul, map_mul, ← ratDerivNum_def P] at hmul_sub
    rw [← hmul_sub, map_mul, map_mul]
    ring
  have hid := congrArg (MvPolynomial.aeval (Sum.elim a y)) hid_poly
  rw [map_sub, map_mul, map_mul, hzero, mul_zero, sub_zero] at hid
  dsimp only [ren] at hid
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at hid
  simp only [Function.comp_def, Sum.elim_inr] at hid
  simp only [aeval_int_eq_eval_map y, map_mul, MvPolynomial.map_C, Int.coe_castRingHom,
    MvPolynomial.eval_C, map_mvVarPoly, eval_mvVarPoly, map_prod] at hid
  have hBr₀ : (B.map φ).eval (y (idx r₀)) ≠ 0 := hB r₀
  have hdDen : ((ratDerivDen P).map φ).eval (y (idx r₀)) = (B.map φ).eval (y (idx r₀)) ^ 2 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
  rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ (B.map φ).eval (y (idx s)))
    (Finset.mem_univ r₀), ratDerivEvalIn_def]
  apply mul_left_cancel₀ hBr₀
  dsimp only [φ, B] at hid hBr₀ hdDen ⊢
  rw [hid, hdDen]
  field_simp [hBr₀]

private lemma aeval_pderiv_clearedRatSum_any {n k : ℕ} {idx : Fin k → Fin n}
    (hInj : Function.Injective idx) (ε : Fin k → ℤ) (P : RatFunc ℚ)
    {L : Type*} [Field L] (y : Fin n → L)
    (hzero : MvPolynomial.aeval y (clearedRatSum idx ε (ratNum P) (ratDen P)) = 0)
    (hB : ∀ r : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx r)) ≠ 0)
    (i : Fin n) :
    MvPolynomial.aeval y
        (MvPolynomial.pderiv i (clearedRatSum idx ε (ratNum P) (ratDen P))) =
      (∏ s : Fin k, ((ratDen P).map (Int.castRingHom L)).eval (y (idx s))) *
        ((∑ r : Fin k, if idx r = i then (ε r : L) else 0) *
          ratDerivEvalIn (Int.castRingHom L) P (y i)) := by
  by_cases hi : i ∈ Set.range idx
  · rcases hi with ⟨r₀, rfl⟩
    rw [aeval_pderiv_clearedRatSum_idx hInj ε P y hzero hB r₀,
      Finset.sum_eq_single r₀
        (fun r _ hr ↦ ite_eq_right (hInj.ne hr))
        (fun h ↦ absurd (Finset.mem_univ r₀) h),
      ite_eq_left rfl]
  · rw [pderiv_clearedRatSum_of_notMem_range idx ε _ _ hi, map_zero,
      Finset.sum_eq_zero (fun r _ ↦ ite_eq_right fun h ↦ hi ⟨r, h⟩), zero_mul, mul_zero]

private lemma rank_ge_of_row_scaled_submatrix {L : Type*} [Field L] {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) L) (cols : Fin m → Fin n)
    (scale : Fin m → L) (M : Matrix (Fin m) (Fin m) L)
    (hscale : ∀ j : Fin m, scale j ≠ 0) (hdet : M.det ≠ 0)
    (hentry : ∀ j k : Fin m, J j (cols k) = scale j * M j k) :
    m ≤ J.rank := by
  let S : Matrix (Fin m) (Fin m) L := J.submatrix id cols
  have hS_det : S.det ≠ 0 := by
    rw [show S = Matrix.of fun j k ↦ scale j * M j k from Matrix.ext hentry, Matrix.det_mul_column]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hscale j) hdet
  have hS_rank : S.rank = m := by
    rw [Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det S).mpr hS_det.isUnit),
      Fintype.card_fin]
  exact hS_rank.symm.le.trans (Matrix.rank_submatrix_le J id cols)

end ClearedRatSum

/-! ### 2. Cleared systems, characteristic-zero Jacobian ranks, and `ZMod p` bridges -/

section ClearedSystemsAndRanks

private def zPrimePosIdx : Fin 4 → Fin 8 := ![0, 3, 5, 6]
private def zPrimeNegIdx : Fin 4 → Fin 8 := ![1, 2, 4, 7]
private def rothFourSign : Fin 4 → ℤ := ![1, -1, -1, 1]
private def rothEightSign : Fin 8 → ℤ := ![1, -1, -1, 1, -1, 1, 1, -1]
private def xSign : Fin 5 → ℤ := ![-1, -1, -1, 1, -1]
private def wSign : Fin 6 → ℤ := ![-1, 1, -1, 1, 1, -1]

private noncomputable def zPrimeCrossPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 8) ℤ :=
  (∏ a : Fin 4, mvVarPoly (zPrimePosIdx a) (rNum P Q)) *
      (∏ b : Fin 4, mvVarPoly (zPrimeNegIdx b) (rDen P Q)) -
    (∏ a : Fin 4, mvVarPoly (zPrimePosIdx a) (rDen P Q)) *
      (∏ b : Fin 4, mvVarPoly (zPrimeNegIdx b) (rNum P Q))

private lemma eval_rNum_eq_mul_ratDerivEvalIn {K : Type*} [Field K] (φ : ℤ →+* K)
    (P Q : RatFunc ℚ) {t : K} (hP : ((ratDen P).map φ).eval t ≠ 0) :
    ((rNum P Q).map φ).eval t =
      (((ratDerivDen P).map φ).eval t * ((ratDerivDen Q).map φ).eval t) *
        ratDerivEvalIn φ P t := by
  have hdP : ((ratDerivDen P).map φ).eval t ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hP
  rw [rNum_def, Polynomial.map_mul, Polynomial.eval_mul, ratDerivEvalIn_def]
  field_simp [hdP]

private lemma eval_rDen_eq_mul_ratDerivEvalIn {K : Type*} [Field K] (φ : ℤ →+* K)
    (P Q : RatFunc ℚ) {t : K} (hQ : ((ratDen Q).map φ).eval t ≠ 0) :
    ((rDen P Q).map φ).eval t =
      (((ratDerivDen P).map φ).eval t * ((ratDerivDen Q).map φ).eval t) *
        ratDerivEvalIn φ Q t := by
  have hdQ : ((ratDerivDen Q).map φ).eval t ≠ 0 := by
    rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]; exact pow_ne_zero 2 hQ
  rw [rDen_def, Polynomial.map_mul, Polynomial.eval_mul, ratDerivEvalIn_def]
  field_simp [hdQ]

private lemma eval_map_zPrimeCrossPoly_eq {K : Type*} [Field K] (φ : ℤ →+* K)
    (P Q : RatFunc ℚ) (z : Fin 8 → K)
    (hP : ∀ k : Fin 8, ((ratDen P).map φ).eval (z k) ≠ 0)
    (hQ : ∀ k : Fin 8, ((ratDen Q).map φ).eval (z k) ≠ 0) :
    MvPolynomial.eval z ((zPrimeCrossPoly P Q).map φ) =
      (∏ k : Fin 8, ((ratDerivDen P).map φ).eval (z k) * ((ratDerivDen Q).map φ).eval (z k)) *
        (ratDerivEvalIn φ P (z 0) * ratDerivEvalIn φ Q (z 1) * ratDerivEvalIn φ Q (z 2) *
          ratDerivEvalIn φ P (z 3) * ratDerivEvalIn φ Q (z 4) * ratDerivEvalIn φ P (z 5) *
          ratDerivEvalIn φ P (z 6) * ratDerivEvalIn φ Q (z 7) -
         ratDerivEvalIn φ Q (z 0) * ratDerivEvalIn φ P (z 1) * ratDerivEvalIn φ P (z 2) *
          ratDerivEvalIn φ Q (z 3) * ratDerivEvalIn φ P (z 4) * ratDerivEvalIn φ Q (z 5) *
          ratDerivEvalIn φ Q (z 6) * ratDerivEvalIn φ P (z 7)) := by
  simp only [zPrimeCrossPoly, map_sub, map_mul, map_mvVarPoly, eval_mvVarPoly,
    Fin.prod_univ_four, Fin.prod_univ_eight, zPrimePosIdx, zPrimeNegIdx, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp only [eval_rNum_eq_mul_ratDerivEvalIn φ P Q (hP _),
    eval_rDen_eq_mul_ratDerivEvalIn φ P Q (hQ _)]
  ring

private lemma aeval_pderiv_zPrimeCrossPoly_posIdx {P Q : RatFunc ℚ}
    {L : Type*} [Field L] (x : Fin 8 → L)
    (hzero : MvPolynomial.aeval x (zPrimeCrossPoly P Q) = 0)
    (hrD : ∀ k : Fin 8, ((rDen P Q).map (Int.castRingHom L)).eval (x k) ≠ 0)
    (hrN : ∀ a : Fin 4, ((rNum P Q).map (Int.castRingHom L)).eval (x (zPrimePosIdx a)) ≠ 0)
    (a₀ : Fin 4) :
    MvPolynomial.aeval x (MvPolynomial.pderiv (zPrimePosIdx a₀) (zPrimeCrossPoly P Q)) =
      ((∏ a : Fin 4, ((rNum P Q).map (Int.castRingHom L)).eval (x (zPrimePosIdx a))) *
        (∏ b : Fin 4, ((rDen P Q).map (Int.castRingHom L)).eval (x (zPrimeNegIdx b)))) *
        ratLogDerivREvalIn (Int.castRingHom L) P Q (x (zPrimePosIdx a₀)) := by
  let φ := Int.castRingHom L
  let i := zPrimePosIdx a₀
  have hInjPos : Function.Injective zPrimePosIdx := by
    intro a₁ a₂ h; fin_cases a₁ <;> fin_cases a₂ <;> cases h <;> rfl
  have hDisj : ∀ b : Fin 4, i ≠ zPrimeNegIdx b := by
    intro b; dsimp only [i]; fin_cases a₀ <;> fin_cases b <;> decide
  let PN := ∏ a : Fin 4, mvVarPoly (zPrimePosIdx a) (rNum P Q)
  let PD := ∏ a : Fin 4, mvVarPoly (zPrimePosIdx a) (rDen P Q)
  let QN := ∏ b : Fin 4, mvVarPoly (zPrimeNegIdx b) (rNum P Q)
  let QD := ∏ b : Fin 4, mvVarPoly (zPrimeNegIdx b) (rDen P Q)
  have hpQN : MvPolynomial.pderiv i QN = 0 :=
    pderiv_prod_eq_zero i _ _ fun b _ ↦ by rw [pderiv_mvVarPoly, ite_eq_right (hDisj b)]
  have hpQD : MvPolynomial.pderiv i QD = 0 :=
    pderiv_prod_eq_zero i _ _ fun b _ ↦ by rw [pderiv_mvVarPoly, ite_eq_right (hDisj b)]
  have hpPN : MvPolynomial.pderiv i PN =
      mvVarPoly i (rNum P Q).derivative *
        ∏ a ∈ Finset.univ.erase a₀, mvVarPoly (zPrimePosIdx a) (rNum P Q) := by
    dsimp only [PN, i]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a ↦ mvVarPoly (zPrimePosIdx a) (rNum P Q)) (Finset.mem_univ a₀),
      MvPolynomial.pderiv_mul, pderiv_mvVarPoly, ite_eq_left rfl,
      pderiv_prod_eq_zero _ _ _ (fun a ha ↦ by
        rw [pderiv_mvVarPoly, ite_eq_right (hInjPos.ne (Finset.mem_erase.mp ha).1.symm)])]
    ring
  have hpPD : MvPolynomial.pderiv i PD =
      mvVarPoly i (rDen P Q).derivative *
        ∏ a ∈ Finset.univ.erase a₀, mvVarPoly (zPrimePosIdx a) (rDen P Q) := by
    dsimp only [PD, i]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun a ↦ mvVarPoly (zPrimePosIdx a) (rDen P Q)) (Finset.mem_univ a₀),
      MvPolynomial.pderiv_mul, pderiv_mvVarPoly, ite_eq_left rfl,
      pderiv_prod_eq_zero _ _ _ (fun a ha ↦ by
        rw [pderiv_mvVarPoly, ite_eq_right (hInjPos.ne (Finset.mem_erase.mp ha).1.symm)])]
    ring
  have hid_poly :
      mvVarPoly i (sDen P Q) * MvPolynomial.pderiv i (zPrimeCrossPoly P Q) -
        mvVarPoly i (rNum P Q) * mvVarPoly i (rDen P Q).derivative * zPrimeCrossPoly P Q =
      mvVarPoly i (sNum P Q) * PN * QD := by
    change mvVarPoly i (sDen P Q) * MvPolynomial.pderiv i (PN * QD - PD * QN) -
      mvVarPoly i (rNum P Q) * mvVarPoly i (rDen P Q).derivative * (PN * QD - PD * QN) = _
    rw [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, hpPN, hpPD, hpQN, hpQD]
    have hPN_split : mvVarPoly i (rNum P Q) *
        (∏ a ∈ Finset.univ.erase a₀, mvVarPoly (zPrimePosIdx a) (rNum P Q)) = PN :=
      Finset.mul_prod_erase Finset.univ (fun a ↦ mvVarPoly (zPrimePosIdx a) (rNum P Q))
        (Finset.mem_univ a₀)
    have hPD_split : mvVarPoly i (rDen P Q) *
        (∏ a ∈ Finset.univ.erase a₀, mvVarPoly (zPrimePosIdx a) (rDen P Q)) = PD :=
      Finset.mul_prod_erase Finset.univ (fun a ↦ mvVarPoly (zPrimePosIdx a) (rDen P Q))
        (Finset.mem_univ a₀)
    rw [sDen_def, sNum_def, mvVarPoly_def i (rNum P Q * rDen P Q), map_mul,
      mvVarPoly_def i ((rNum P Q).derivative * rDen P Q - rNum P Q * (rDen P Q).derivative),
      map_sub, map_mul, map_mul]
    simp only [← mvVarPoly_def]
    linear_combination
      mvVarPoly i (rNum P Q).derivative * mvVarPoly i (rDen P Q) * QD * hPN_split -
        mvVarPoly i (rNum P Q) * mvVarPoly i (rDen P Q).derivative * QN * hPD_split
  have hid := congrArg (MvPolynomial.aeval x) hid_poly
  rw [map_sub, map_mul, map_mul, hzero, mul_zero, sub_zero, map_mul, map_mul] at hid
  simp only [aeval_int_eq_eval_map x (mvVarPoly _ _), aeval_int_eq_eval_map x PN,
    aeval_int_eq_eval_map x QD, map_mvVarPoly, eval_mvVarPoly, PN, QD, map_prod] at hid
  have hsD_ne : ((sDen P Q).map φ).eval (x i) ≠ 0 := by
    rw [sDen_def, Polynomial.map_mul, Polynomial.eval_mul]
    exact mul_ne_zero (hrN a₀) (hrD i)
  apply mul_left_cancel₀ hsD_ne
  dsimp only [φ, i] at hid hsD_ne ⊢
  rw [hid, ratLogDerivREvalIn_def]
  field_simp [hsD_ne]

/-- The 10 cleared integer polynomials defining the Roth variety `Y` in `ℤ[y₀, …, y₁₅]`. -/
noncomputable def rothClearedPolys (P Q : RatFunc ℚ) :
    Fin 10 → MvPolynomial (Fin 16) ℤ :=
  ![clearedRatSum ![0, 2, 8, 10] rothFourSign (ratNum P) (ratDen P),
    clearedRatSum ![1, 3, 9, 11] rothFourSign (ratNum P) (ratDen P),
    clearedRatSum ![4, 6, 12, 14] rothFourSign (ratNum P) (ratDen P),
    clearedRatSum ![5, 7, 13, 15] rothFourSign (ratNum P) (ratDen P),
    clearedRatSum ![0, 1, 8, 9] rothFourSign (ratNum Q) (ratDen Q),
    clearedRatSum ![2, 6, 10, 14] rothFourSign (ratNum Q) (ratDen Q),
    clearedRatSum ![3, 7, 11, 15] rothFourSign (ratNum Q) (ratDen Q),
    clearedRatSum ![4, 5, 12, 13] rothFourSign (ratNum Q) (ratDen Q),
    clearedRatSum (Fin.natAdd 8) rothEightSign (ratNum P) (ratDen P),
    clearedRatSum (Fin.natAdd 8) rothEightSign (ratNum Q) (ratDen Q)]

/-- Open-locus polynomial for `Y_gen`: product of all 32 denominator factors times the cleared
`10 × 10` Jacobian determinant in `y₀, …, y₉`. -/
noncomputable def rothOpenPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 16) ℤ :=
  (∏ i : Fin 16, mvVarPoly i (ratDen P) * mvVarPoly i (ratDen Q)) *
    MvPolynomial.rename (Fin.castAdd 8) (zPrimeCrossPoly P Q) *
    MvPolynomial.rename ![8, 9] (jxClearedPoly P Q)

private lemma eval_map_rothOpenPoly_ne_zero_iff {K : Type*} [Field K] (φ : ℤ →+* K)
    (P Q : RatFunc ℚ) (y : Fin 16 → K) :
    MvPolynomial.eval y ((rothOpenPoly P Q).map φ) ≠ 0 ↔
      (∀ i : Fin 16, ((ratDen P).map φ).eval (y i) ≠ 0 ∧ ((ratDen Q).map φ).eval (y i) ≠ 0) ∧
      (rothJacMatrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
        (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0 := by
  simp only [rothOpenPoly, map_mul, map_prod, map_mvVarPoly, eval_mvVarPoly,
    MvPolynomial.map_rename, MvPolynomial.eval_rename]
  have hvec89 : y ∘ ![8, 9] = ![y 8, y 9] := by ext c; fin_cases c <;> rfl
  rw [hvec89]
  constructor
  · intro hne
    rcases mul_ne_zero_iff.mp hne with ⟨h12, hjx⟩
    rcases mul_ne_zero_iff.mp h12 with ⟨hprod, hcross⟩
    have hnp : ∀ i : Fin 16,
        ((ratDen P).map φ).eval (y i) ≠ 0 ∧ ((ratDen Q).map φ).eval (y i) ≠ 0 := fun i ↦
      mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod i (Finset.mem_univ i))
    refine ⟨hnp, ?_⟩
    rw [eval_map_zPrimeCrossPoly_eq φ P Q (y ∘ Fin.castAdd 8)
      (fun k ↦ (hnp _).1) (fun k ↦ (hnp _).2)] at hcross
    have hjx' : -ratDerivEvalIn φ P (y 8) * ratDerivEvalIn φ Q (y 9) +
        ratDerivEvalIn φ Q (y 8) * ratDerivEvalIn φ P (y 9) ≠ 0 := fun h0 ↦
      hjx ((eval_jxClearedPoly_eq_zero_iff φ P Q ![y 8, y 9]
        (hnp 8).1 (hnp 8).2 (hnp 9).1 (hnp 9).2).mp h0)
    rw [prop_Jac]
    exact mul_ne_zero (mul_ne_zero_iff.mp hcross).2 hjx'
  · rintro ⟨hnp, hdet⟩
    rw [prop_Jac] at hdet
    rcases mul_ne_zero_iff.mp hdet with ⟨hdet8, hdet2⟩
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (hnp i).1 (hnp i).2
    · rw [eval_map_zPrimeCrossPoly_eq φ P Q (y ∘ Fin.castAdd 8)
        (fun k ↦ (hnp _).1) (fun k ↦ (hnp _).2)]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_) hdet8
      simp only [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
      exact mul_ne_zero (pow_ne_zero 2 (hnp _).1) (pow_ne_zero 2 (hnp _).2)
    · intro hjx0
      exact hdet2 ((eval_jxClearedPoly_eq_zero_iff φ P Q ![y 8, y 9]
        (hnp 8).1 (hnp 8).2 (hnp 9).1 (hnp 9).2).mpr hjx0)

/-- Characteristic-zero Jacobian rank on `Y_gen`: over any field `L`, the Jacobian matrix of
`rothClearedPolys P Q` has rank at least `10` at every point of the smooth open locus cut out by
`rothOpenPoly P Q ≠ 0`. -/
theorem rank_rothClearedPolys_ge_ten (P Q : RatFunc ℚ)
    (L : Type*) [Field L] (x : Fin 16 → L)
    (hzero : ∀ j, MvPolynomial.aeval x (rothClearedPolys P Q j) = 0)
    (hopen : MvPolynomial.aeval x (rothOpenPoly P Q) ≠ 0) :
    10 ≤ (Matrix.of fun j i ↦
      MvPolynomial.aeval x (MvPolynomial.pderiv i (rothClearedPolys P Q j))).rank := by
  let φ := Int.castRingHom L
  rw [aeval_int_eq_eval_map, eval_map_rothOpenPoly_ne_zero_iff] at hopen
  rcases hopen with ⟨hnp, hdet⟩
  let cols : Fin 10 → Fin 16 := Fin.castLE (by decide)
  let bP : Fin 16 → L := fun i ↦ ((ratDen P).map φ).eval (x i)
  let bQ : Fin 16 → L := fun i ↦ ((ratDen Q).map φ).eval (x i)
  let scale : Fin 10 → L :=
    ![∏ s : Fin 4, bP (![0, 2, 8, 10] s),
      ∏ s : Fin 4, bP (![1, 3, 9, 11] s),
      ∏ s : Fin 4, bP (![4, 6, 12, 14] s),
      ∏ s : Fin 4, bP (![5, 7, 13, 15] s),
      ∏ s : Fin 4, bQ (![0, 1, 8, 9] s),
      ∏ s : Fin 4, bQ (![2, 6, 10, 14] s),
      ∏ s : Fin 4, bQ (![3, 7, 11, 15] s),
      ∏ s : Fin 4, bQ (![4, 5, 12, 13] s),
      ∏ s : Fin 8, bP (Fin.natAdd 8 s),
      ∏ s : Fin 8, bQ (Fin.natAdd 8 s)]
  have hscale : ∀ j : Fin 10, scale j ≠ 0 := fun j ↦ by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, scale, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      refine Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_ <;>
      first | exact (hnp _).1 | exact (hnp _).2
  refine rank_ge_of_row_scaled_submatrix _ cols scale
    (rothJacMatrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q) (fun i ↦ x (cols i)))
    hscale hdet fun j col ↦ ?_
  simp only [Matrix.of_apply]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, scale, rothClearedPolys,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · trans (∏ s : Fin 4, ((ratDen P).map (Int.castRingHom L)).eval (x (![0, 2, 8, 10] s))) *
      ((∑ r : Fin 4, if (![0, 2, 8, 10] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) P (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign P x (hzero 0) (fun s ↦ (hnp _).1) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen P).map (Int.castRingHom L)).eval (x (![1, 3, 9, 11] s))) *
      ((∑ r : Fin 4, if (![1, 3, 9, 11] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) P (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign P x (hzero 1) (fun s ↦ (hnp _).1) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen P).map (Int.castRingHom L)).eval (x (![4, 6, 12, 14] s))) *
      ((∑ r : Fin 4, if (![4, 6, 12, 14] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) P (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign P x (hzero 2) (fun s ↦ (hnp _).1) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen P).map (Int.castRingHom L)).eval (x (![5, 7, 13, 15] s))) *
      ((∑ r : Fin 4, if (![5, 7, 13, 15] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) P (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign P x (hzero 3) (fun s ↦ (hnp _).1) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen Q).map (Int.castRingHom L)).eval (x (![0, 1, 8, 9] s))) *
      ((∑ r : Fin 4, if (![0, 1, 8, 9] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign Q x (hzero 4) (fun s ↦ (hnp _).2) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen Q).map (Int.castRingHom L)).eval (x (![2, 6, 10, 14] s))) *
      ((∑ r : Fin 4, if (![2, 6, 10, 14] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign Q x (hzero 5) (fun s ↦ (hnp _).2) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen Q).map (Int.castRingHom L)).eval (x (![3, 7, 11, 15] s))) *
      ((∑ r : Fin 4, if (![3, 7, 11, 15] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign Q x (hzero 6) (fun s ↦ (hnp _).2) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 4, ((ratDen Q).map (Int.castRingHom L)).eval (x (![4, 5, 12, 13] s))) *
      ((∑ r : Fin 4, if (![4, 5, 12, 13] : Fin 4 → Fin 16) r = cols col
        then (rothFourSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any
        (by intro a b h; fin_cases a <;> fin_cases b <;> cases h <;> rfl)
        rothFourSign Q x (hzero 7) (fun s ↦ (hnp _).2) (cols col)
    · congr 1
      fin_cases col <;> simp [cols, φ, rothJacMatrix_apply, rothFourSign, Fin.sum_univ_four]
  · trans (∏ s : Fin 8, ((ratDen P).map (Int.castRingHom L)).eval (x (Fin.natAdd 8 s))) *
      ((∑ r : Fin 8, if Fin.natAdd 8 r = cols col
        then (rothEightSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) P (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any (Fin.natAdd_injective 8 8)
        rothEightSign P x (hzero 8) (fun s ↦ (hnp _).1) (cols col)
    · congr 1; fin_cases col <;>
        simp [cols, φ, Fin.natAdd, Fin.reduceFinMk, rothJacMatrix_apply, rothEightSign,
          Fin.sum_univ_eight]
  · trans (∏ s : Fin 8, ((ratDen Q).map (Int.castRingHom L)).eval (x (Fin.natAdd 8 s))) *
      ((∑ r : Fin 8, if Fin.natAdd 8 r = cols col
        then (rothEightSign r : L) else 0) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols col)))
    · exact aeval_pderiv_clearedRatSum_any (Fin.natAdd_injective 8 8)
        rothEightSign Q x (hzero 9) (fun s ↦ (hnp _).2) (cols col)
    · congr 1; fin_cases col <;>
        simp [cols, φ, Fin.natAdd, Fin.reduceFinMk, rothJacMatrix_apply, rothEightSign,
          Fin.sum_univ_eight]

/-- `ZMod p` bridge for `Y_gen`: every point `y ∈ rothVarietyFinset P Q p` with nonzero
`10 × 10` Jacobian determinant lies in the open zero locus of `rothClearedPolys` and
`rothOpenPoly`. -/
theorem zmod_mem_rothOpen_of_det_ne {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {y : Fin 16 → ZMod p} (hy : y ∈ rothVarietyFinset P Q p)
    (hdet : (rothJacMatrix (ratDerivEval P p) (ratDerivEval Q p)
      (fun i : Fin 10 ↦ y (Fin.castLE (by decide) i))).det ≠ 0) :
    (∀ j, MvPolynomial.eval y
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (rothClearedPolys P Q j)) = 0) ∧
    MvPolynomial.eval y
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (rothOpenPoly P Q)) ≠ 0 := by
  rw [mem_rothVarietyFinset_iff] at hy
  rcases hy with ⟨hnp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨fun j ↦ ?_, (eval_map_rothOpenPoly_ne_zero_iff _ P Q y).mpr ⟨hnp, hdet⟩⟩
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rothClearedPolys,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).1)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h0)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).1)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h1)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).1)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h2)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).1)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h3)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).2)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h4)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).2)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h5)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).2)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h6)
  · rw [eval_map_clearedRatSum _ _ _ _ _ y (fun r ↦ (hnp _).2)]
    simp only [Fin.sum_univ_four, rothFourSign, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    exact mul_eq_zero_of_right _ (by linear_combination h7)
  · rw [eval_map_clearedRatSum (Fin.natAdd 8 : Fin 8 → Fin 16) rothEightSign _ _ _ y
        (fun r ↦ (hnp _).1)]
    simp only [Fin.sum_univ_eight, Fin.natAdd, rothEightSign, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    refine mul_eq_zero_of_right _ ?_
    convert h8 using 1; norm_num; ring
  · rw [eval_map_clearedRatSum (Fin.natAdd 8 : Fin 8 → Fin 16) rothEightSign _ _ _ y
        (fun r ↦ (hnp _).2)]
    simp only [Fin.sum_univ_eight, Fin.natAdd, rothEightSign, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
    refine mul_eq_zero_of_right _ ?_
    convert h9 using 1; norm_num; ring

/-- Predicate characterizing points `z : Fin 8 → ZMod p` lying on the auxiliary 8-variable
subvariety `Z'(𝔽_p)` (where `Q'(z_k) ≠ 0` for all `k : Fin 8`). -/
def IsOnZPrime (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (z : Fin 8 → ZMod p) : Prop :=
  (∀ k : Fin 8, ratNonPole P p (z k) ∧ ratNonPole Q p (z k) ∧ ratDerivEval Q p (z k) ≠ 0) ∧
    ratEval P p (z 0) - ratEval P p (z 1) - ratEval P p (z 2) + ratEval P p (z 3) -
      ratEval P p (z 4) + ratEval P p (z 5) + ratEval P p (z 6) - ratEval P p (z 7) = 0 ∧
    ratEval Q p (z 0) - ratEval Q p (z 1) - ratEval Q p (z 2) + ratEval Q p (z 3) -
      ratEval Q p (z 4) + ratEval Q p (z 5) + ratEval Q p (z 6) - ratEval Q p (z 7) = 0 ∧
    (ratDerivEval P p (z 0) / ratDerivEval Q p (z 0)) *
        (ratDerivEval P p (z 3) / ratDerivEval Q p (z 3)) *
        (ratDerivEval P p (z 5) / ratDerivEval Q p (z 5)) *
        (ratDerivEval P p (z 6) / ratDerivEval Q p (z 6)) -
      (ratDerivEval P p (z 1) / ratDerivEval Q p (z 1)) *
        (ratDerivEval P p (z 2) / ratDerivEval Q p (z 2)) *
        (ratDerivEval P p (z 4) / ratDerivEval Q p (z 4)) *
        (ratDerivEval P p (z 7) / ratDerivEval Q p (z 7)) = 0

/-- Definitional characterization of `IsOnZPrime`. -/
theorem isOnZPrime_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (z : Fin 8 → ZMod p) :
    IsOnZPrime P Q p z ↔
      (∀ k : Fin 8, ratNonPole P p (z k) ∧ ratNonPole Q p (z k) ∧ ratDerivEval Q p (z k) ≠ 0) ∧
        ratEval P p (z 0) - ratEval P p (z 1) - ratEval P p (z 2) + ratEval P p (z 3) -
          ratEval P p (z 4) + ratEval P p (z 5) + ratEval P p (z 6) - ratEval P p (z 7) = 0 ∧
        ratEval Q p (z 0) - ratEval Q p (z 1) - ratEval Q p (z 2) + ratEval Q p (z 3) -
          ratEval Q p (z 4) + ratEval Q p (z 5) + ratEval Q p (z 6) - ratEval Q p (z 7) = 0 ∧
        (ratDerivEval P p (z 0) / ratDerivEval Q p (z 0)) *
            (ratDerivEval P p (z 3) / ratDerivEval Q p (z 3)) *
            (ratDerivEval P p (z 5) / ratDerivEval Q p (z 5)) *
            (ratDerivEval P p (z 6) / ratDerivEval Q p (z 6)) -
          (ratDerivEval P p (z 1) / ratDerivEval Q p (z 1)) *
            (ratDerivEval P p (z 2) / ratDerivEval Q p (z 2)) *
            (ratDerivEval P p (z 4) / ratDerivEval Q p (z 4)) *
            (ratDerivEval P p (z 7) / ratDerivEval Q p (z 7)) = 0 :=
  Iff.rfl

/-- Decidability of `IsOnZPrime` over `ZMod p`. -/
noncomputable instance instDecidableIsOnZPrime (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] :
    DecidablePred (IsOnZPrime P Q p) :=
  Classical.decPred _

/-- Finite set `Z'(𝔽_p)` of `𝔽_p`-points of the auxiliary 8-variable variety `Z'`. -/
noncomputable def zPrimeFinset (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] :
    Finset (Fin 8 → ZMod p) :=
  Finset.univ.filter (IsOnZPrime P Q p)

@[simp]
theorem mem_zPrimeFinset_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (z : Fin 8 → ZMod p) :
    z ∈ zPrimeFinset P Q p ↔ IsOnZPrime P Q p z := by
  simp [zPrimeFinset]

/-- The 3 cleared integer polynomials defining `Z'` in `ℤ[y₀, …, y₇]`. -/
noncomputable def zPrimeClearedPolys (P Q : RatFunc ℚ) :
    Fin 3 → MvPolynomial (Fin 8) ℤ :=
  ![clearedRatSum id rothEightSign (ratNum P) (ratDen P),
    clearedRatSum id rothEightSign (ratNum Q) (ratDen Q),
    zPrimeCrossPoly P Q]

/-- Open-locus polynomial for `Z'_gen`: ensures non-poles at `0..7`, `rDen ≠ 0` at `0..7`,
`rNum ≠ 0` at `{0, 3, 5, 6}`, and nonvanishing of `d3ClearedPoly P Q` at `(y₀, y₃, y₅)`. -/
noncomputable def zPrimeOpenPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 8) ℤ :=
  (∏ k : Fin 8, mvVarPoly k (ratDen P) * mvVarPoly k (ratDen Q) * mvVarPoly k (rDen P Q)) *
    (∏ a : Fin 4, mvVarPoly (zPrimePosIdx a) (rNum P Q)) *
    MvPolynomial.rename ![0, 3, 5] (d3ClearedPoly P Q)

/-- Jacobian rank lower bound for `zPrimeClearedPolys`: over any field `L` of characteristic zero,
the Jacobian matrix of `zPrimeClearedPolys P Q` has rank at least `3` at every point of the smooth
open locus cut out by `zPrimeOpenPoly P Q ≠ 0`. -/
theorem rank_zPrimeClearedPolys_ge_three (P Q : RatFunc ℚ)
    (L : Type*) [Field L] (x : Fin 8 → L)
    (hzero : ∀ j, MvPolynomial.aeval x (zPrimeClearedPolys P Q j) = 0)
    (hopen : MvPolynomial.aeval x (zPrimeOpenPoly P Q) ≠ 0) :
    3 ≤ (Matrix.of fun j i ↦
      MvPolynomial.aeval x (MvPolynomial.pderiv i (zPrimeClearedPolys P Q j))).rank := by
  let φ := Int.castRingHom L
  rw [aeval_int_eq_eval_map] at hopen
  simp only [zPrimeOpenPoly, map_mul, map_prod, map_mvVarPoly, eval_mvVarPoly,
    MvPolynomial.map_rename, MvPolynomial.eval_rename] at hopen
  rcases mul_ne_zero_iff.mp hopen with ⟨h12, hd3⟩
  rcases mul_ne_zero_iff.mp h12 with ⟨hprod8, hprod4⟩
  have h8 : ∀ k : Fin 8, ((ratDen P).map φ).eval (x k) ≠ 0 ∧
      ((ratDen Q).map φ).eval (x k) ≠ 0 ∧ ((rDen P Q).map φ).eval (x k) ≠ 0 := fun k ↦ by
    have hk := Finset.prod_ne_zero_iff.mp hprod8 k (Finset.mem_univ k)
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).1,
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).2, (mul_ne_zero_iff.mp hk).2⟩
  have hrN : ∀ a : Fin 4, ((rNum P Q).map φ).eval (x (zPrimePosIdx a)) ≠ 0 := fun a ↦
    Finset.prod_ne_zero_iff.mp hprod4 a (Finset.mem_univ a)
  let cols : Fin 3 → Fin 8 := ![0, 3, 5]
  have hsD_cols : ∀ c : Fin 3, ((sDen P Q).map φ).eval (x (cols c)) ≠ 0 := fun c ↦ by
    rw [sDen_def, Polynomial.map_mul, Polynomial.eval_mul]
    fin_cases c
    · exact mul_ne_zero (hrN 0) (h8 0).2.2
    · exact mul_ne_zero (hrN 1) (h8 3).2.2
    · exact mul_ne_zero (hrN 2) (h8 5).2.2
  have hdet : (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
      (ratLogDerivREvalIn φ P Q) (x ∘ cols)).det ≠ 0 := fun h0 ↦
    hd3 ((eval_d3ClearedPoly_eq_zero_iff φ P Q (x ∘ cols)
      (fun c ↦ (h8 (cols c)).1) (fun c ↦ (h8 (cols c)).2.1) hsD_cols).mp h0)
  let scale : Fin 3 → L :=
    ![∏ k : Fin 8, ((ratDen P).map φ).eval (x k),
      ∏ k : Fin 8, ((ratDen Q).map φ).eval (x k),
      (∏ a : Fin 4, ((rNum P Q).map φ).eval (x (zPrimePosIdx a))) *
        (∏ b : Fin 4, ((rDen P Q).map φ).eval (x (zPrimeNegIdx b)))]
  have hscale : ∀ j : Fin 3, scale j ≠ 0 := fun j ↦ by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, scale, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (h8 k).1
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (h8 k).2.1
    · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hrN a)
        (Finset.prod_ne_zero_iff.mpr fun b _ ↦ (h8 _).2.2)
  refine rank_ge_of_row_scaled_submatrix _ cols scale
    (rothD3Matrix (ratDerivEvalIn φ P) (ratDerivEvalIn φ Q)
      (ratLogDerivREvalIn φ P Q) (x ∘ cols))
    hscale hdet fun j c ↦ ?_
  simp only [Matrix.of_apply]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, scale, zPrimeClearedPolys,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · trans (∏ s : Fin 8, ((ratDen P).map (Int.castRingHom L)).eval (x s)) *
      ((rothEightSign (cols c) : L) * ratDerivEvalIn (Int.castRingHom L) P (x (cols c)))
    · simpa only [id_eq] using aeval_pderiv_clearedRatSum_idx Function.injective_id
        rothEightSign P x (hzero 0) (fun k ↦ (h8 k).1) (cols c)
    · fin_cases c <;> simp [cols, φ, rothD3Matrix_apply, rothEightSign]
  · trans (∏ s : Fin 8, ((ratDen Q).map (Int.castRingHom L)).eval (x s)) *
      ((rothEightSign (cols c) : L) * ratDerivEvalIn (Int.castRingHom L) Q (x (cols c)))
    · simpa only [id_eq] using aeval_pderiv_clearedRatSum_idx Function.injective_id
        rothEightSign Q x (hzero 1) (fun k ↦ (h8 k).2.1) (cols c)
    · fin_cases c <;> simp [cols, φ, rothD3Matrix_apply, rothEightSign]
  · fin_cases c
    · simpa [cols, φ, rothD3Matrix_apply, zPrimePosIdx] using
        aeval_pderiv_zPrimeCrossPoly_posIdx x (hzero 2) (fun k ↦ (h8 k).2.2) hrN 0
    · simpa [cols, φ, rothD3Matrix_apply, zPrimePosIdx] using
        aeval_pderiv_zPrimeCrossPoly_posIdx x (hzero 2) (fun k ↦ (h8 k).2.2) hrN 1
    · simpa [cols, φ, rothD3Matrix_apply, zPrimePosIdx] using
        aeval_pderiv_zPrimeCrossPoly_posIdx x (hzero 2) (fun k ↦ (h8 k).2.2) hrN 2

/-- `ZMod p` bridge for `Z'_gen`: every `z ∈ zPrimeFinset P Q p` with `P'(z_k) ≠ 0` on
`{0, 3, 5, 6}` and nonzero `3 × 3` determinant `D(z₀, z₃, z₅)` lies in the open zero locus of
`zPrimeClearedPolys` and `zPrimeOpenPoly`. -/
theorem zmod_mem_zPrimeOpen_of_det_ne {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {z : Fin 8 → ZMod p} (hz : z ∈ zPrimeFinset P Q p)
    (hdP : ∀ k ∈ ({0, 3, 5, 6} : Finset (Fin 8)), ratDerivEval P p (z k) ≠ 0)
    (hdet : (rothD3Matrix (ratDerivEval P p) (ratDerivEval Q p)
      (ratLogDerivREval P Q p) ![z 0, z 3, z 5]).det ≠ 0) :
    (∀ j, MvPolynomial.eval z
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (zPrimeClearedPolys P Q j)) = 0) ∧
    MvPolynomial.eval z
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (zPrimeOpenPoly P Q)) ≠ 0 := by
  let φ := Int.castRingHom (ZMod p)
  rw [mem_zPrimeFinset_iff] at hz
  rcases hz with ⟨hnp, heqP, heqQ, heqR⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zPrimeClearedPolys,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · rw [eval_map_clearedRatSum id rothEightSign _ _ _ z (fun k ↦ (hnp k).1)]
      simp only [Fin.sum_univ_eight, rothEightSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqP)
    · rw [eval_map_clearedRatSum id rothEightSign _ _ _ z (fun k ↦ (hnp k).2.1)]
      simp only [Fin.sum_univ_eight, rothEightSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqQ)
    · rw [eval_map_zPrimeCrossPoly_eq φ P Q z (fun k ↦ (hnp k).1) (fun k ↦ (hnp k).2.1)]
      refine mul_eq_zero_of_right _ ?_
      change ratDerivEval P p (z 0) * ratDerivEval Q p (z 1) * ratDerivEval Q p (z 2) *
          ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) * ratDerivEval P p (z 5) *
          ratDerivEval P p (z 6) * ratDerivEval Q p (z 7) -
        ratDerivEval Q p (z 0) * ratDerivEval P p (z 1) * ratDerivEval P p (z 2) *
          ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) * ratDerivEval Q p (z 5) *
          ratDerivEval Q p (z 6) * ratDerivEval P p (z 7) = 0
      have hQ0 := (hnp 0).2.2; have hQ1 := (hnp 1).2.2; have hQ2 := (hnp 2).2.2
      have hQ3 := (hnp 3).2.2; have hQ4 := (hnp 4).2.2; have hQ5 := (hnp 5).2.2
      have hQ6 := (hnp 6).2.2; have hQ7 := (hnp 7).2.2
      have hclear := congrArg (· * (ratDerivEval Q p (z 0) * ratDerivEval Q p (z 1) *
        ratDerivEval Q p (z 2) * ratDerivEval Q p (z 3) * ratDerivEval Q p (z 4) *
        ratDerivEval Q p (z 5) * ratDerivEval Q p (z 6) * ratDerivEval Q p (z 7))) heqR
      rw [zero_mul] at hclear
      rw [← hclear]
      field_simp [hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7]
  · simp only [zPrimeOpenPoly, map_mul, map_prod, map_mvVarPoly, eval_mvVarPoly,
      MvPolynomial.map_rename, MvPolynomial.eval_rename]
    have hvec035 : z ∘ ![0, 3, 5] = ![z 0, z 3, z 5] := by ext c; fin_cases c <;> rfl
    rw [hvec035]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
      rw [eval_rDen_eq_mul_ratDerivEvalIn φ P Q (hnp k).2.1]
      have hdDenP : ((ratDerivDen P).map φ).eval (z k) ≠ 0 := by
        rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
        exact pow_ne_zero 2 (hnp k).1
      have hdDenQ : ((ratDerivDen Q).map φ).eval (z k) ≠ 0 := by
        rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
        exact pow_ne_zero 2 (hnp k).2.1
      exact mul_ne_zero (mul_ne_zero (hnp k).1 (hnp k).2.1)
        (mul_ne_zero (mul_ne_zero hdDenP hdDenQ) (hnp k).2.2)
    · refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      rw [eval_rNum_eq_mul_ratDerivEvalIn φ P Q (hnp (zPrimePosIdx a)).1]
      have hdDenP : ((ratDerivDen P).map φ).eval (z (zPrimePosIdx a)) ≠ 0 := by
        rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
        exact pow_ne_zero 2 (hnp _).1
      have hdDenQ : ((ratDerivDen Q).map φ).eval (z (zPrimePosIdx a)) ≠ 0 := by
        rw [ratDerivDen_def, Polynomial.map_pow, Polynomial.eval_pow]
        exact pow_ne_zero 2 (hnp _).2.1
      have hdPa : ratDerivEval P p (z (zPrimePosIdx a)) ≠ 0 := by
        fin_cases a <;> exact hdP _ (by decide)
      exact mul_ne_zero (mul_ne_zero hdDenP hdDenQ) hdPa
    · intro hd3_0
      have hnp3 : ∀ c : Fin 3, ratNonPole P p (![z 0, z 3, z 5] c) ∧
          ratNonPole Q p (![z 0, z 3, z 5] c) ∧
          ratDerivEval P p (![z 0, z 3, z 5] c) ≠ 0 ∧
          ratDerivEval Q p (![z 0, z 3, z 5] c) ≠ 0 := fun c ↦ by
        fin_cases c
        · exact ⟨(hnp 0).1, (hnp 0).2.1, hdP 0 (by decide), (hnp 0).2.2⟩
        · exact ⟨(hnp 3).1, (hnp 3).2.1, hdP 3 (by decide), (hnp 3).2.2⟩
        · exact ⟨(hnp 5).1, (hnp 5).2.1, hdP 5 (by decide), (hnp 5).2.2⟩
      exact hdet ((eval_d3ClearedPoly_zmod_eq_zero_iff hnp3).mpr hd3_0)

/-- Parametric cleared integer system for `X_{a, b}` (`pdim = 2, n = 5, m = 2`). -/
noncomputable def xParamClearedPolys (P Q : RatFunc ℚ) :
    Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 5) ℤ :=
  ![clearedRatSumSubParam 0 id xSign (ratNum P) (ratDen P),
    clearedRatSumSubParam 1 id xSign (ratNum Q) (ratDen Q)]

/-- Open-locus polynomial for `X_{a, b, gen}`: non-poles at `z₀..z₄` and `J_X(z₃, z₄) ≠ 0`. -/
noncomputable def xParamOpenPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 2 ⊕ Fin 5) ℤ :=
  (∏ k : Fin 5, MvPolynomial.rename Sum.inr (mvVarPoly k (ratDen P) * mvVarPoly k (ratDen Q))) *
    MvPolynomial.rename (Sum.inr ∘ ![3, 4]) (jxClearedPoly P Q)

/-- Fiber Jacobian rank lower bound for `xParamClearedPolys`: over any field `L` of characteristic
zero, the fiber Jacobian matrix of `xParamClearedPolys P Q` has rank at least `2` on the smooth open
locus cut out by `xParamOpenPoly P Q ≠ 0`. -/
theorem rank_xParamClearedPolys_ge_two (P Q : RatFunc ℚ)
    (L : Type*) [Field L] (a : Fin 2 → L) (x : Fin 5 → L)
    (hzero : ∀ j, MvPolynomial.aeval (Sum.elim a x) (xParamClearedPolys P Q j) = 0)
    (hopen : MvPolynomial.aeval (Sum.elim a x) (xParamOpenPoly P Q) ≠ 0) :
    2 ≤ (Matrix.of fun j i ↦
      MvPolynomial.aeval (Sum.elim a x)
        (MvPolynomial.pderiv (Sum.inr i) (xParamClearedPolys P Q j))).rank := by
  let φ := Int.castRingHom L
  rw [aeval_int_eq_eval_map] at hopen
  simp only [xParamOpenPoly, map_mul, map_prod, MvPolynomial.map_rename,
    MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inr, map_mvVarPoly,
    eval_mvVarPoly] at hopen
  rcases mul_ne_zero_iff.mp hopen with ⟨hprod, hjx⟩
  have hvec34 : (fun i ↦ x (![3, 4] i)) = ![x 3, x 4] := by ext c; fin_cases c <;> rfl
  rw [hvec34] at hjx
  have hnp : ∀ k : Fin 5,
      ((ratDen P).map φ).eval (x k) ≠ 0 ∧ ((ratDen Q).map φ).eval (x k) ≠ 0 := fun k ↦
    mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k))
  let M : Matrix (Fin 2) (Fin 2) L :=
    Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => ratDerivEvalIn φ P (x 3)
      | 0, _ => -ratDerivEvalIn φ P (x 4)
      | _, 0 => ratDerivEvalIn φ Q (x 3)
      | _, _ => -ratDerivEvalIn φ Q (x 4)
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        -ratDerivEvalIn φ P (x 3) * ratDerivEvalIn φ Q (x 4) +
          ratDerivEvalIn φ Q (x 3) * ratDerivEvalIn φ P (x 4) := by
      change ratDerivEvalIn φ P (x 3) * (-ratDerivEvalIn φ Q (x 4)) -
        (-ratDerivEvalIn φ P (x 4)) * ratDerivEvalIn φ Q (x 3) = _
      ring
    rw [hdet_eq]
    intro h0
    exact hjx ((eval_jxClearedPoly_eq_zero_iff φ P Q ![x 3, x 4]
      (hnp 3).1 (hnp 3).2 (hnp 4).1 (hnp 4).2).mp h0)
  let scale : Fin 2 → L :=
    ![∏ k : Fin 5, ((ratDen P).map φ).eval (x k), ∏ k : Fin 5, ((ratDen Q).map φ).eval (x k)]
  have hscale : ∀ j : Fin 2, scale j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, scale, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hnp k).1
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hnp k).2
  refine rank_ge_of_row_scaled_submatrix _ ![3, 4] scale M hscale hdet fun j c ↦ ?_
  simp only [Matrix.of_apply]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, scale, Matrix.cons_val_zero,
    Matrix.cons_val_one, xParamClearedPolys]
  · have hp := aeval_pderiv_clearedRatSumSubParam_idx 0 Function.injective_id xSign P a x
      (hzero 0) (fun k ↦ (hnp k).1) (![3, 4] c)
    dsimp only [id_eq] at hp; rw [hp]
    fin_cases c <;> simp [M, φ, xSign]
  · have hp := aeval_pderiv_clearedRatSumSubParam_idx 1 Function.injective_id xSign Q a x
      (hzero 1) (fun k ↦ (hnp k).2) (![3, 4] c)
    dsimp only [id_eq] at hp; rw [hp]
    fin_cases c <;> simp [M, φ, xSign]

/-- Predicate characterizing points `z : Fin 5 → ZMod p` lying on the auxiliary 5-variable
fiber variety `X_{a, b}(𝔽_p)`. -/
def IsOnXFiber (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (z : Fin 5 → ZMod p) : Prop :=
  (∀ k : Fin 5, ratNonPole P p (z k) ∧ ratNonPole Q p (z k)) ∧
    -ratEval P p (z 0) - ratEval P p (z 1) - ratEval P p (z 2) +
      ratEval P p (z 3) - ratEval P p (z 4) = a ∧
    -ratEval Q p (z 0) - ratEval Q p (z 1) - ratEval Q p (z 2) +
      ratEval Q p (z 3) - ratEval Q p (z 4) = b

/-- Definitional characterization of `IsOnXFiber`. -/
theorem isOnXFiber_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (z : Fin 5 → ZMod p) :
    IsOnXFiber P Q p a b z ↔
      (∀ k : Fin 5, ratNonPole P p (z k) ∧ ratNonPole Q p (z k)) ∧
        -ratEval P p (z 0) - ratEval P p (z 1) - ratEval P p (z 2) +
          ratEval P p (z 3) - ratEval P p (z 4) = a ∧
        -ratEval Q p (z 0) - ratEval Q p (z 1) - ratEval Q p (z 2) +
          ratEval Q p (z 3) - ratEval Q p (z 4) = b :=
  Iff.rfl

/-- Decidability of `IsOnXFiber` over `ZMod p`. -/
noncomputable instance instDecidableIsOnXFiber (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : DecidablePred (IsOnXFiber P Q p a b) :=
  Classical.decPred _

/-- Finite set `X_{a, b}(𝔽_p)` of `𝔽_p`-points of the auxiliary 5-variable fiber variety. -/
noncomputable def xFiberFinset (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : Finset (Fin 5 → ZMod p) :=
  Finset.univ.filter (IsOnXFiber P Q p a b)

@[simp]
theorem mem_xFiberFinset_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) (z : Fin 5 → ZMod p) :
    z ∈ xFiberFinset P Q p a b ↔ IsOnXFiber P Q p a b z := by
  simp [xFiberFinset]

/-- `ZMod p` bridge for `X_{a, b, gen}`: every `z ∈ xFiberFinset P Q p a b` with
`J_X(z₃, z₄) ≠ 0` lies in the open zero locus of `xParamClearedPolys` and `xParamOpenPoly` at
parameter `![a, b]`. -/
theorem zmod_mem_xParamOpen_of_det_ne {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} {z : Fin 5 → ZMod p} (hz : z ∈ xFiberFinset P Q p a b)
    (hdet : -ratDerivEval P p (z 3) * ratDerivEval Q p (z 4) +
      ratDerivEval Q p (z 3) * ratDerivEval P p (z 4) ≠ 0) :
    (∀ j, MvPolynomial.eval (Sum.elim ![a, b] z)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (xParamClearedPolys P Q j)) = 0) ∧
    MvPolynomial.eval (Sum.elim ![a, b] z)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (xParamOpenPoly P Q)) ≠ 0 := by
  rw [mem_xFiberFinset_iff] at hz
  rcases hz with ⟨hnp, heqP, heqQ⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, xParamClearedPolys, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · rw [eval_map_clearedRatSumSubParam 0 id xSign _ _ _ ![a, b] z (fun k ↦ (hnp k).1)]
      simp only [Fin.sum_univ_five, xSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqP)
    · rw [eval_map_clearedRatSumSubParam 1 id xSign _ _ _ ![a, b] z (fun k ↦ (hnp k).2)]
      simp only [Fin.sum_univ_five, xSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqQ)
  · simp only [xParamOpenPoly, map_mul, map_prod, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inr, map_mvVarPoly, eval_mvVarPoly]
    have hvec34 : (fun i ↦ z (![3, 4] i)) = ![z 3, z 4] := by ext c; fin_cases c <;> rfl
    rw [hvec34]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero (hnp k).1 (hnp k).2) ?_
    intro hjx0
    exact hdet ((eval_jxClearedPoly_zmod_eq_zero_iff
      (hnp 3).1 (hnp 3).2 (hnp 4).1 (hnp 4).2).mpr hjx0)

/-- Parametric cleared integer system for `W_{a, b}` (`pdim = 2, n = 6, m = 2`). -/
noncomputable def wParamClearedPolys (P Q : RatFunc ℚ) :
    Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 6) ℤ :=
  ![clearedRatSumSubParam 0 id wSign (ratNum P) (ratDen P),
    clearedRatSumSubParam 1 id wSign (ratNum Q) (ratDen Q)]

/-- Open-locus polynomial for `W_{a, b, gen}`: non-poles at `w₀..w₅` and `J_W(w₄, w₅) ≠ 0`. -/
noncomputable def wParamOpenPoly (P Q : RatFunc ℚ) : MvPolynomial (Fin 2 ⊕ Fin 6) ℤ :=
  (∏ k : Fin 6, MvPolynomial.rename Sum.inr (mvVarPoly k (ratDen P) * mvVarPoly k (ratDen Q))) *
    MvPolynomial.rename (Sum.inr ∘ ![4, 5]) (jxClearedPoly P Q)

/-- Fiber Jacobian rank lower bound for `wParamClearedPolys`: over any field `L` of characteristic
zero, the fiber Jacobian matrix of `wParamClearedPolys P Q` has rank at least `2` on the smooth open
locus cut out by `wParamOpenPoly P Q ≠ 0`. -/
theorem rank_wParamClearedPolys_ge_two (P Q : RatFunc ℚ)
    (L : Type*) [Field L] (a : Fin 2 → L) (x : Fin 6 → L)
    (hzero : ∀ j, MvPolynomial.aeval (Sum.elim a x) (wParamClearedPolys P Q j) = 0)
    (hopen : MvPolynomial.aeval (Sum.elim a x) (wParamOpenPoly P Q) ≠ 0) :
    2 ≤ (Matrix.of fun j i ↦
      MvPolynomial.aeval (Sum.elim a x)
        (MvPolynomial.pderiv (Sum.inr i) (wParamClearedPolys P Q j))).rank := by
  let φ := Int.castRingHom L
  rw [aeval_int_eq_eval_map] at hopen
  simp only [wParamOpenPoly, map_mul, map_prod, MvPolynomial.map_rename,
    MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inr, map_mvVarPoly,
    eval_mvVarPoly] at hopen
  rcases mul_ne_zero_iff.mp hopen with ⟨hprod, hjx⟩
  have hvec45 : (fun i ↦ x (![4, 5] i)) = ![x 4, x 5] := by ext c; fin_cases c <;> rfl
  rw [hvec45] at hjx
  have hnp : ∀ k : Fin 6,
      ((ratDen P).map φ).eval (x k) ≠ 0 ∧ ((ratDen Q).map φ).eval (x k) ≠ 0 := fun k ↦
    mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k))
  let M : Matrix (Fin 2) (Fin 2) L :=
    Matrix.of fun r c ↦
      match r.1, c.1 with
      | 0, 0 => ratDerivEvalIn φ P (x 4)
      | 0, _ => -ratDerivEvalIn φ P (x 5)
      | _, 0 => ratDerivEvalIn φ Q (x 4)
      | _, _ => -ratDerivEvalIn φ Q (x 5)
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hdet_eq : M 0 0 * M 1 1 - M 0 1 * M 1 0 =
        -ratDerivEvalIn φ P (x 4) * ratDerivEvalIn φ Q (x 5) +
          ratDerivEvalIn φ Q (x 4) * ratDerivEvalIn φ P (x 5) := by
      change ratDerivEvalIn φ P (x 4) * (-ratDerivEvalIn φ Q (x 5)) -
        (-ratDerivEvalIn φ P (x 5)) * ratDerivEvalIn φ Q (x 4) = _
      ring
    rw [hdet_eq]
    intro h0
    exact hjx ((eval_jxClearedPoly_eq_zero_iff φ P Q ![x 4, x 5]
      (hnp 4).1 (hnp 4).2 (hnp 5).1 (hnp 5).2).mp h0)
  let scale : Fin 2 → L :=
    ![∏ k : Fin 6, ((ratDen P).map φ).eval (x k), ∏ k : Fin 6, ((ratDen Q).map φ).eval (x k)]
  have hscale : ∀ j : Fin 2, scale j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, scale, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hnp k).1
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hnp k).2
  refine rank_ge_of_row_scaled_submatrix _ ![4, 5] scale M hscale hdet fun j c ↦ ?_
  simp only [Matrix.of_apply]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, scale, Matrix.cons_val_zero,
    Matrix.cons_val_one, wParamClearedPolys]
  · have hp := aeval_pderiv_clearedRatSumSubParam_idx 0 Function.injective_id wSign P a x
      (hzero 0) (fun k ↦ (hnp k).1) (![4, 5] c)
    dsimp only [id_eq] at hp; rw [hp]
    fin_cases c <;> simp [M, φ, wSign]
  · have hp := aeval_pderiv_clearedRatSumSubParam_idx 1 Function.injective_id wSign Q a x
      (hzero 1) (fun k ↦ (hnp k).2) (![4, 5] c)
    dsimp only [id_eq] at hp; rw [hp]
    fin_cases c <;> simp [M, φ, wSign]

/-- Predicate characterizing points `w : Fin 6 → ZMod p` lying on the auxiliary 6-variable
fiber variety `W_{a, b}(𝔽_p)`. -/
def IsOnWFiber (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (w : Fin 6 → ZMod p) : Prop :=
  (∀ k : Fin 6, ratNonPole P p (w k) ∧ ratNonPole Q p (w k)) ∧
    -ratEval P p (w 0) + ratEval P p (w 1) - ratEval P p (w 2) +
      ratEval P p (w 3) + ratEval P p (w 4) - ratEval P p (w 5) = a ∧
    -ratEval Q p (w 0) + ratEval Q p (w 1) - ratEval Q p (w 2) +
      ratEval Q p (w 3) + ratEval Q p (w 4) - ratEval Q p (w 5) = b

/-- Definitional characterization of `IsOnWFiber`. -/
theorem isOnWFiber_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (w : Fin 6 → ZMod p) :
    IsOnWFiber P Q p a b w ↔
      (∀ k : Fin 6, ratNonPole P p (w k) ∧ ratNonPole Q p (w k)) ∧
        -ratEval P p (w 0) + ratEval P p (w 1) - ratEval P p (w 2) +
          ratEval P p (w 3) + ratEval P p (w 4) - ratEval P p (w 5) = a ∧
        -ratEval Q p (w 0) + ratEval Q p (w 1) - ratEval Q p (w 2) +
          ratEval Q p (w 3) + ratEval Q p (w 4) - ratEval Q p (w 5) = b :=
  Iff.rfl

/-- Decidability of `IsOnWFiber` over `ZMod p`. -/
noncomputable instance instDecidableIsOnWFiber (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : DecidablePred (IsOnWFiber P Q p a b) :=
  Classical.decPred _

/-- Finite set `W_{a, b}(𝔽_p)` of `𝔽_p`-points of the auxiliary 6-variable fiber variety. -/
noncomputable def wFiberFinset (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : Finset (Fin 6 → ZMod p) :=
  Finset.univ.filter (IsOnWFiber P Q p a b)

@[simp]
theorem mem_wFiberFinset_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) (w : Fin 6 → ZMod p) :
    w ∈ wFiberFinset P Q p a b ↔ IsOnWFiber P Q p a b w := by
  simp [wFiberFinset]

/-- `ZMod p` bridge for `W_{a, b, gen}`: every `w ∈ wFiberFinset P Q p a b` with
`J_W(w₄, w₅) ≠ 0` lies in the open zero locus of `wParamClearedPolys` and `wParamOpenPoly` at
parameter `![a, b]`. -/
theorem zmod_mem_wParamOpen_of_det_ne {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} {w : Fin 6 → ZMod p} (hw : w ∈ wFiberFinset P Q p a b)
    (hdet : -ratDerivEval P p (w 4) * ratDerivEval Q p (w 5) +
      ratDerivEval Q p (w 4) * ratDerivEval P p (w 5) ≠ 0) :
    (∀ j, MvPolynomial.eval (Sum.elim ![a, b] w)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (wParamClearedPolys P Q j)) = 0) ∧
    MvPolynomial.eval (Sum.elim ![a, b] w)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) (wParamOpenPoly P Q)) ≠ 0 := by
  rw [mem_wFiberFinset_iff] at hw
  rcases hw with ⟨hnp, heqP, heqQ⟩
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, wParamClearedPolys, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · rw [eval_map_clearedRatSumSubParam 0 id wSign _ _ _ ![a, b] w (fun k ↦ (hnp k).1)]
      simp only [Fin.sum_univ_six, wSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqP)
    · rw [eval_map_clearedRatSumSubParam 1 id wSign _ _ _ ![a, b] w (fun k ↦ (hnp k).2)]
      simp only [Fin.sum_univ_six, wSign, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, id_eq, ← ratModNum_def, ← ratModDen_def, ← ratEval_def]
      exact mul_eq_zero_of_right _ (by linear_combination heqQ)
  · simp only [wParamOpenPoly, map_mul, map_prod, MvPolynomial.map_rename,
      MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inr, map_mvVarPoly, eval_mvVarPoly]
    have hvec45 : (fun i ↦ w (![4, 5] i)) = ![w 4, w 5] := by ext c; fin_cases c <;> rfl
    rw [hvec45]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero (hnp k).1 (hnp k).2) ?_
    intro hjx0
    exact hdet ((eval_jxClearedPoly_zmod_eq_zero_iff
      (hnp 4).1 (hnp 4).2 (hnp 5).1 (hnp 5).2).mpr hjx0)

end ClearedSystemsAndRanks

end Papers.arxiv_2501_04887
