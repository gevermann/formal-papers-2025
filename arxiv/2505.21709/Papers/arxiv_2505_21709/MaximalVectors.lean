module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Chapovskyi, A. Petravchuk, "Module
   structure of the Lie algebra $W_n(K)$ over $sl_n(K)$", arXiv:2505.21709,
   https://arxiv.org/abs/2505.21709. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21709.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Maximal Vectors and Direct Sum Decomposition of $W_n^{[m]}$

This module proves Lemma 4 (`lm:l4`) characterizing homogeneous derivations annihilated by the
strictly upper-triangular linear derivations $x_\alpha \frac{\partial}{\partial x_\beta}$
($1 \le \alpha < \beta \le n$), refines it to show that the space of such derivations in
$W_n^{[m]}$ ($m \ge 0$, $n \ge 2$) is spanned by the two maximal vectors
$D_{\lambda_1} = x_1^m E_n \in N_m$ and $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}
\in M_m$, computes their exact diagonal and Cartan weights, and establishes the direct sum
decomposition $W_n^{[m]} = M_m \oplus N_m$ of $W_n^{[0]}$-submodules.

## Main declarations

- `Papers.arxiv_2505_21709.eulerMaxVec`: $D_{\lambda_1} = x_1^m E_n \in N_m$.
- `Papers.arxiv_2505_21709.divFreeMaxVec`: $D_{\lambda_2} = x_1^{m+1} \partial_n \in M_m$.
- `Papers.arxiv_2505_21709.lemma4_upperTriangular_annihilated`: Lemma 4 (`lm:l4`).
- `Papers.arxiv_2505_21709.eq_smul_eulerMaxVec_add_smul_divFreeMaxVec`: every upper-triangular
  annihilated derivation in $W_n^{[m]}$ is a linear combination of $D_{\lambda_1}$ and
  $D_{\lambda_2}$.
- `Papers.arxiv_2505_21709.isCompl_divFree_eulerMult`: $W_n^{[m]} = M_m \oplus N_m$.
- `Papers.arxiv_2505_21709.lie_upper_eulerMaxVec`, `lie_diag_eulerMaxVec`,
  `lie_upper_divFreeMaxVec`, `lie_diag_divFreeMaxVec`, `lie_cartan_eulerMaxVec`,
  `lie_cartan_divFreeMaxVec`: weights and upper-triangular annihilation of $D_{\lambda_1}$ and
  $D_{\lambda_2}$.

## Source correspondence

- `main.tex` (`arXiv:2505.21709`):
  - Lemma 4 (`lm:l4`, lines 179-260): `lemma4_upperTriangular_annihilated`.
  - Theorem 1 (`Th1`, lines 288-404): `eq_smul_eulerMaxVec_add_smul_divFreeMaxVec`,
    `isCompl_divFree_eulerMult`, `lie_upper_eulerMaxVec`, `lie_diag_eulerMaxVec`,
    `lie_upper_divFreeMaxVec`, `lie_diag_divFreeMaxVec`, `lie_cartan_eulerMaxVec`,
    `lie_cartan_divFreeMaxVec`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2505_21709

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-- The first maximal vector $D_{\lambda_1} = x_1^m E_n \in N_m$. -/
noncomputable def eulerMaxVec (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : Wn K n :=
  ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m) • euler K n

/-- The second maximal vector $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n} \in M_m$. -/
noncomputable def divFreeMaxVec (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (m : ℕ) : Wn K n :=
  ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ (m + 1)) •
    pderiv (R := K) (⟨n - 1, by omega⟩ : Fin n)

section BasicMaxVec

variable {K : Type*} [CommRing K] {n : ℕ}

private lemma isHomogeneous_X_pow (i : Fin n) (m : ℕ) :
    ((X i : MvPolynomial (Fin n) K) ^ m).IsHomogeneous m := by
  simpa using (isHomogeneous_X K i).pow m

private lemma weight_one_eq_degree' (s : Fin n →₀ ℕ) :
    Finsupp.weight 1 s = s.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

/-- Equation `(eq:e2)`: $[x_\alpha \frac{\partial}{\partial x_\beta}, D](x_i)
= x_\alpha \frac{\partial (D(x_i))}{\partial x_\beta} - \delta_{i\beta} D(x_\alpha)$. -/
theorem lie_X_smul_pderiv_apply_X (α β i : Fin n) (D : Wn K n) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, D⁆ (X i) =
      X α * pderiv β (D (X i)) - if i = β then D (X α) else 0 := by
  classical
  rw [smul_lie_derivation, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Derivation.commutator_apply, pderiv_X, Pi.single_apply]
  by_cases hi : i = β
  · subst hi
    simp
  · simp [hi]

/-- $D_{\lambda_1} = x_1^m E_n$ belongs to $N_m$. -/
theorem eulerMaxVec_mem_eulerMultWnSubmodule (hn : 2 ≤ n) (m : ℕ) :
    eulerMaxVec K hn m ∈ eulerMultWnSubmodule K n m := by
  rw [eulerMaxVec]
  exact mem_eulerMultWnSubmodule_iff.mpr
    ⟨(X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m,
      isHomogeneous_X_pow (⟨0, by omega⟩ : Fin n) m, rfl⟩

/-- $D_{\lambda_1} = x_1^m E_n$ belongs to $W_n^{[m]}$. -/
theorem eulerMaxVec_mem_homComp (hn : 2 ≤ n) (m : ℕ) :
    eulerMaxVec K hn m ∈ homComp K n (m : ℤ) :=
  mem_homCompLieSubmodule_iff.mp
    (eulerMultWnSubmodule_le_homComp m (eulerMaxVec_mem_eulerMultWnSubmodule hn m))

/-- $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ belongs to $W_n^{[m]}$. -/
theorem divFreeMaxVec_mem_homComp (hn : 2 ≤ n) (m : ℕ) :
    divFreeMaxVec K hn m ∈ homComp K n (m : ℤ) := by
  have h := smul_pderiv_mem_homComp (isHomogeneous_X_pow (K := K) (⟨0, by omega⟩ : Fin n) (m + 1))
    (⟨n - 1, by omega⟩ : Fin n)
  have hm : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
  rwa [hm] at h

/-- $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ has zero divergence. -/
theorem divergence_divFreeMaxVec (hn : 2 ≤ n) (m : ℕ) :
    divergence K n (divFreeMaxVec K hn m) = 0 := by
  rw [divFreeMaxVec, divergence_smul, divergence_pderiv, mul_zero, zero_add, pderiv_pow]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hval : 0 = n - 1 := Fin.mk.inj h
    omega
  rw [pderiv_X_of_ne hne, mul_zero]

/-- $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ belongs to $M_m$. -/
theorem divFreeMaxVec_mem_divFreeWnSubmodule (hn : 2 ≤ n) (m : ℕ) :
    divFreeMaxVec K hn m ∈ divFreeWnSubmodule K n m :=
  mem_divFreeWnSubmodule_iff.mpr ⟨divFreeMaxVec_mem_homComp hn m, divergence_divFreeMaxVec hn m⟩

/-- Action of $x_\alpha \frac{\partial}{\partial x_\beta}$ on $D_{\lambda_1} = x_1^m E_n$
for $\alpha < \beta$: vanishes identically. -/
theorem lie_upper_eulerMaxVec (hn : 2 ≤ n) (m : ℕ) {α β : Fin n} (hαβ : α < β) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, eulerMaxVec K hn m⁆ = 0 := by
  rw [eulerMaxVec, lie_smul_derivation]
  have hβ0 : (⟨0, by omega⟩ : Fin n) ≠ β := by
    intro h
    have hlt : α.1 < β.1 := hαβ
    have : β.1 = 0 := by simpa using congrArg Fin.val h.symm
    omega
  have hderiv : ((X α : MvPolynomial (Fin n) K) • pderiv (R := K) β) (X ⟨0, by omega⟩ ^ m) = 0 := by
    rw [smul_apply, smul_eq_mul, pderiv_pow, pderiv_X_of_ne hβ0, mul_zero, mul_zero]
  have hcomm : ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, euler K n⁆ = 0 := by
    have hmem : (X α : MvPolynomial (Fin n) K) • pderiv (R := K) β ∈ homComp K n 0 := by
      have h := smul_pderiv_mem_homComp (isHomogeneous_X K α) β
      simpa using h
    rw [← lie_skew, lie_euler_eq_zero_of_mem_homComp_zero hmem, neg_zero]
  rw [hderiv, hcomm, zero_smul, smul_zero, add_zero]

/-- Action of $x_\alpha \frac{\partial}{\partial x_\alpha}$ on $D_{\lambda_1} = x_1^m E_n$. -/
theorem lie_diag_eulerMaxVec (hn : 2 ≤ n) (m : ℕ) (α : Fin n) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) α, eulerMaxVec K hn m⁆ =
      (if α = ⟨0, by omega⟩ then (m : K) else 0) • eulerMaxVec K hn m := by
  rw [eulerMaxVec, lie_smul_derivation]
  have hcomm : ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) α, euler K n⁆ = 0 := by
    have hmem : (X α : MvPolynomial (Fin n) K) • pderiv (R := K) α ∈ homComp K n 0 := by
      have h := smul_pderiv_mem_homComp (isHomogeneous_X K α) α
      simpa using h
    rw [← lie_skew, lie_euler_eq_zero_of_mem_homComp_zero hmem, neg_zero]
  rw [hcomm, smul_zero, add_zero]
  by_cases hα : α = ⟨0, by omega⟩
  · subst hα
    simp only [↓reduceIte]
    have hderiv : ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) •
        pderiv (R := K) (⟨0, by omega⟩ : Fin n))
        ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m) =
        (m : K) • ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m) := by
      rw [smul_apply, smul_eq_mul, pderiv_pow, pderiv_X_self, mul_one]
      cases m with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel, ← C_mul', C_eq_natCast, pow_succ']
        ring
    rw [hderiv, smul_assoc]
  · simp only [hα, ↓reduceIte, zero_smul]
    have hderiv : ((X α : MvPolynomial (Fin n) K) • pderiv (R := K) α)
        ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m) = 0 := by
      rw [smul_apply, smul_eq_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hα), mul_zero, mul_zero]
    rw [hderiv, zero_smul]

/-- Action of $x_\alpha \frac{\partial}{\partial x_\beta}$ on
$D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ for $\alpha < \beta$: vanishes. -/
theorem lie_upper_divFreeMaxVec (hn : 2 ≤ n) (m : ℕ) {α β : Fin n} (hαβ : α < β) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, divFreeMaxVec K hn m⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [lie_X_smul_pderiv_apply_X, zero_apply]
  have hβ0 : (⟨0, by omega⟩ : Fin n) ≠ β := by
    intro h
    have hlt : α.1 < β.1 := hαβ
    have : β.1 = 0 := by simpa using congrArg Fin.val h.symm
    omega
  have hαn : α ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hlt : α.1 < β.1 := hαβ
    have hβ : β.1 < n := β.2
    have hα : α.1 = n - 1 := congrArg Fin.val h
    omega
  have hDα : divFreeMaxVec K hn m (X α) = 0 := by
    rw [divFreeMaxVec, smul_apply, smul_eq_mul, pderiv_X_of_ne hαn, mul_zero]
  have hDi : pderiv β (divFreeMaxVec K hn m (X i)) = 0 := by
    rw [divFreeMaxVec, smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi
      rw [pderiv_X_self, mul_one, pderiv_pow, pderiv_X_of_ne hβ0, mul_zero]
    · rw [pderiv_X_of_ne hi, mul_zero, map_zero]
  simp [hDi, hDα]

/-- Action of $x_\alpha \frac{\partial}{\partial x_\alpha}$ on
$D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$. -/
theorem lie_diag_divFreeMaxVec (hn : 2 ≤ n) (m : ℕ) (α : Fin n) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) α, divFreeMaxVec K hn m⁆ =
      ((if α = ⟨0, by omega⟩ then ((m + 1 : ℕ) : K) else 0) -
        (if α = ⟨n - 1, by omega⟩ then (1 : K) else 0)) • divFreeMaxVec K hn m := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [lie_X_smul_pderiv_apply_X, smul_apply]
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hval : 0 = n - 1 := Fin.mk.inj h
    omega
  by_cases hi : i = ⟨n - 1, by omega⟩
  · subst hi
    rw [divFreeMaxVec, smul_apply, smul_eq_mul, pderiv_X_self, mul_one]
    by_cases hα0 : α = ⟨0, by omega⟩
    · subst hα0
      simp only [↓reduceIte, h0n, sub_zero, Ne.symm h0n]
      rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, ← C_mul', C_eq_natCast,
        pow_succ']
      ring
    · by_cases hαn : α = ⟨n - 1, by omega⟩
      · subst hαn
        simp only [hα0, ↓reduceIte, zero_sub, neg_smul, one_smul]
        rw [pderiv_pow, pderiv_X_of_ne h0n, mul_zero, mul_zero, zero_sub,
          smul_apply, smul_eq_mul, pderiv_X_self, mul_one]
      · simp only [hα0, hαn, ↓reduceIte, sub_self, zero_smul, Ne.symm hαn]
        rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hα0), mul_zero, mul_zero, sub_zero]
  · have hDi0 : divFreeMaxVec K hn m (X i) = 0 := by
      rw [divFreeMaxVec, smul_apply, smul_eq_mul, pderiv_X_of_ne hi, mul_zero]
    rw [hDi0, map_zero, mul_zero, smul_zero, zero_sub]
    split_ifs with hiα
    · subst hiα
      rw [hDi0, neg_zero]
    · simp

/-- Exact Cartan weight of $D_{\lambda_1} = x_1^m E_n$ on
$x_\alpha \frac{\partial}{\partial x_\alpha} - x_n \frac{\partial}{\partial x_n}$
(lines 386-389 of the paper). -/
theorem lie_cartan_eulerMaxVec (hn : 2 ≤ n) (m : ℕ) {α : Fin n}
    (_hα : α < ⟨n - 1, by omega⟩) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) α -
        (X (⟨n - 1, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) •
          pderiv (R := K) ⟨n - 1, by omega⟩,
      eulerMaxVec K hn m⁆ =
      (if α = ⟨0, by omega⟩ then (m : K) else 0) • eulerMaxVec K hn m := by
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hval : n - 1 = 0 := Fin.mk.inj h
    omega
  rw [sub_lie, lie_diag_eulerMaxVec hn m α, lie_diag_eulerMaxVec hn m ⟨n - 1, by omega⟩]
  simp [hne]

/-- Exact Cartan weight of $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ on
$x_\alpha \frac{\partial}{\partial x_\alpha} - x_n \frac{\partial}{\partial x_n}$
(lines 390-394 of the paper). -/
theorem lie_cartan_divFreeMaxVec (hn : 2 ≤ n) (m : ℕ) {α : Fin n}
    (hα : α < ⟨n - 1, by omega⟩) :
    ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) α -
        (X (⟨n - 1, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) •
          pderiv (R := K) ⟨n - 1, by omega⟩,
      divFreeMaxVec K hn m⁆ =
      (1 + if α = ⟨0, by omega⟩ then ((m + 1 : ℕ) : K) else 0) • divFreeMaxVec K hn m := by
  have hαn : α ≠ ⟨n - 1, by omega⟩ := ne_of_lt hα
  have hn0 : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h
    have hval : n - 1 = 0 := Fin.mk.inj h
    omega
  rw [sub_lie, lie_diag_divFreeMaxVec hn m α, lie_diag_divFreeMaxVec hn m ⟨n - 1, by omega⟩]
  simp only [hαn, hn0, ↓reduceIte, sub_zero, zero_sub, neg_smul, one_smul, sub_neg_eq_add]
  rw [add_comm]
  split_ifs <;> simp [add_smul]

/-- $D_{\lambda_1} = x_1^m E_n$ is nonzero over any nontrivial commutative ring. -/
theorem eulerMaxVec_ne_zero [Nontrivial K] (hn : 2 ≤ n) (m : ℕ) :
    eulerMaxVec K hn m ≠ 0 := by
  intro h
  have hx := congrArg (fun D : Wn K n ↦ (D (X ⟨0, by omega⟩)).coeff
    (Finsupp.single ⟨0, by omega⟩ (m + 1))) h
  simp only [eulerMaxVec, smul_apply, smul_eq_mul, euler_X, ← pow_succ, zero_apply,
    AddMonoidAlgebra.coeff_zero, coeff_X_pow] at hx
  simp at hx

/-- $D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$ is nonzero over any nontrivial ring.
-/
theorem divFreeMaxVec_ne_zero [Nontrivial K] (hn : 2 ≤ n) (m : ℕ) :
    divFreeMaxVec K hn m ≠ 0 := by
  intro h
  have hx := congrArg (fun D : Wn K n ↦ (D (X ⟨n - 1, by omega⟩)).coeff
    (Finsupp.single ⟨0, by omega⟩ (m + 1))) h
  simp only [divFreeMaxVec, smul_apply, smul_eq_mul, pderiv_X_self, mul_one, zero_apply,
    AddMonoidAlgebra.coeff_zero, coeff_X_pow] at hx
  simp at hx

end BasicMaxVec

section CharZeroAnalysis

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

private lemma coeff_eq_zero_of_pderiv_eq_zero {f : MvPolynomial (Fin n) K} {β : Fin n}
    (h : pderiv β f = 0) {s : Fin n →₀ ℕ} (hs : s β ≠ 0) : f.coeff s = 0 := by
  have hk : 1 ≤ s β := Nat.pos_of_ne_zero hs
  let t : Fin n →₀ ℕ := s - Finsupp.single β 1
  have hts : t + Finsupp.single β 1 = s := by
    ext j
    simp only [t, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : β = j
    · subst hj
      simp only [↓reduceIte]
      omega
    · simp only [hj, ↓reduceIte, add_zero, tsub_zero]
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff t) h
  rw [coeff_pderiv, hts, AddMonoidAlgebra.coeff_zero] at hcoeff
  have htβ : (t β : K) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (t β)
  have hmul : f.coeff s * ((t β : K) + 1) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hcoeff
  exact (mul_eq_zero.mp hmul).resolve_right htβ

private lemma eq_C_mul_X_pow_of_pderiv_eq_zero {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) (i₀ : Fin n) (hpd : ∀ β : Fin n, β ≠ i₀ → pderiv β f = 0) :
    f = C (f.coeff (Finsupp.single i₀ m)) * X i₀ ^ m := by
  ext s
  rw [coeff_C_mul, coeff_X_pow]
  by_cases hs : s = Finsupp.single i₀ m
  · subst hs
    simp
  · simp only [Ne.symm hs, ↓reduceIte, mul_zero]
    by_contra hne
    apply hs
    have hzero : ∀ β ≠ i₀, s β = 0 := fun β hβ ↦ by
      by_contra hsβ
      exact hne (coeff_eq_zero_of_pderiv_eq_zero (hpd β hβ) hsβ)
    have hdeg : s.degree = m := (weight_one_eq_degree' s).symm.trans (hf hne)
    have hsi : s i₀ = m := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] at hdeg
      have hsub : s.support ⊆ {i₀} := by
        intro β hβ
        rw [Finset.mem_singleton]
        by_contra hne'
        exact Finsupp.mem_support_iff.mp hβ (hzero β hne')
      by_cases hi0 : i₀ ∈ s.support
      · have hsupp : s.support = {i₀} := Finset.Subset.antisymm hsub
          (Finset.singleton_subset_iff.mpr hi0)
        simpa [hsupp] using hdeg
      · have hsupp : s.support = ∅ := Finset.subset_singleton_iff.mp hsub |>.resolve_right
          (fun heq ↦ hi0 (heq ▸ Finset.mem_singleton_self i₀))
        have hm0 : m = 0 := by simpa [hsupp] using hdeg.symm
        rw [Finsupp.notMem_support_iff.mp hi0, hm0]
    ext β
    by_cases hβ : β = i₀
    · subst hβ
      simp [hsi]
    · simp [hzero β hβ, hβ]

private lemma eq_sum_two_vars_of_pderiv_eq_zero {f : MvPolynomial (Fin n) K} {m : ℕ}
    (hf : f.IsHomogeneous m) (i₀ i₁ : Fin n) (hne01 : i₁ ≠ i₀)
    (hpd : ∀ β : Fin n, β ≠ i₀ → β ≠ i₁ → pderiv β f = 0) :
    f = ∑ k : Fin (m + 1),
      C (f.coeff (Finsupp.single i₀ (m - k.1) + Finsupp.single i₁ k.1)) *
        X i₀ ^ (m - k.1) * X i₁ ^ k.1 := by
  ext s
  rw [coeff_sum]
  have hterm : ∀ k : Fin (m + 1),
      (C (f.coeff (Finsupp.single i₀ (m - k.1) + Finsupp.single i₁ k.1)) *
        X i₀ ^ (m - k.1) * X i₁ ^ k.1).coeff s =
      if s = Finsupp.single i₀ (m - k.1) + Finsupp.single i₁ k.1 then f.coeff s else 0 := by
    intro k
    rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      coeff_C_mul, coeff_monomial]
    by_cases h : s = Finsupp.single i₀ (m - k.1) + Finsupp.single i₁ k.1
    · subst h
      simp
    · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  by_cases hne : f.coeff s = 0
  · simp [hne]
  · have hzero : ∀ β, β ≠ i₀ → β ≠ i₁ → s β = 0 := fun β h0 h1 ↦ by
      by_contra hsβ
      exact hne (coeff_eq_zero_of_pderiv_eq_zero (hpd β h0 h1) hsβ)
    have hdeg : s.degree = m := (weight_one_eq_degree' s).symm.trans (hf hne)
    have hsum01 : s i₀ + s i₁ = m := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] at hdeg
      have hsub : s.support ⊆ {i₀, i₁} := by
        intro β hβ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        exact Finsupp.mem_support_iff.mp hβ (hzero β hnot.1 hnot.2)
      have hsum_eq : ∑ x ∈ s.support, s x = ∑ x ∈ ({i₀, i₁} : Finset (Fin n)), s x := by
        refine Finset.sum_subset hsub fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx
      have hpair : ∑ x ∈ ({i₀, i₁} : Finset (Fin n)), s x = s i₀ + s i₁ :=
        Finset.sum_pair hne01.symm
      simpa [hsum_eq, hpair] using hdeg
    let k₀ : Fin (m + 1) := ⟨s i₁, by omega⟩
    have hs_eq : s = Finsupp.single i₀ (m - k₀.1) + Finsupp.single i₁ k₀.1 := by
      ext β
      by_cases h0 : β = i₀
      · subst h0
        simp [k₀, hne01]
        omega
      · by_cases h1 : β = i₁
        · subst h1
          simp [k₀, hne01.symm]
        · simp [hzero β h0 h1, h0, h1]
    rw [Finset.sum_eq_single k₀]
    · simp only [hs_eq, ↓reduceIte]
    · intro k _ hkk
      have hneq : s ≠ Finsupp.single i₀ (m - k.1) + Finsupp.single i₁ k.1 := by
        intro heq
        apply hkk
        apply Fin.ext
        have := congrArg (fun t : Fin n →₀ ℕ ↦ t i₁) heq
        simp [hne01] at this
        exact this.symm
      simp only [hneq, ↓reduceIte]
    · intro hk
      exact absurd (Finset.mem_univ k₀) hk

/-- Lemma 4 (`lm:l4`): any homogeneous derivation $D \in W_n^{[m]}$ ($m \ge 0$, $n \ge 2$)
annihilated by all strictly upper-triangular linear derivations
$x_\alpha \frac{\partial}{\partial x_\beta}$ ($1 \le \alpha < \beta \le n$) has the coordinate
form $c^1 x_1^{m+1} \partial_1 + \sum_{i=2}^n (\sum_{k=0}^{m+1} c_k^i x_1^{m+1-k} x_i^k)
\partial_i$. -/
theorem lemma4_upperTriangular_annihilated (hn : 2 ≤ n) {m : ℕ} {D : Wn K n}
    (hD : D ∈ homComp K n (m : ℤ))
    (hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, D⁆ = 0) :
    ∃ (c₁ : K) (c : Fin n → Fin (m + 2) → K),
      D = (C c₁ * X (⟨0, by omega⟩ : Fin n) ^ (m + 1)) • pderiv (R := K) ⟨0, by omega⟩ +
        ∑ i : Fin n, if i = ⟨0, by omega⟩ then 0 else
          (∑ k : Fin (m + 2),
            C (c i k) * X (⟨0, by omega⟩ : Fin n) ^ (m + 1 - k.1) * X i ^ k.1) •
              pderiv (R := K) i := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpd_zero : ∀ i β : Fin n, β ≠ i₀ → i ≠ β → pderiv β (D (X i)) = 0 := by
    intro i β hβ0 hiβ
    have hlt : i₀ < β := by
      change (0 : ℕ) < β.1
      have : β.1 ≠ 0 := fun h ↦ hβ0 (Fin.ext h)
      omega
    have h0 := congrArg (fun E : Wn K n ↦ E (X i)) (hann i₀ β hlt)
    rw [lie_X_smul_pderiv_apply_X] at h0
    simp only [hiβ, ↓reduceIte, sub_zero, zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero i₀)
  have hD0 : D (X i₀) = C ((D (X i₀)).coeff (Finsupp.single i₀ (m + 1))) * X i₀ ^ (m + 1) :=
    eq_C_mul_X_pow_of_pderiv_eq_zero (mem_homComp_nat_iff.mp hD i₀) i₀ fun β hβ0 ↦
      hpd_zero i₀ β hβ0 hβ0.symm
  have hDi : ∀ i : Fin n, i ≠ i₀ →
      D (X i) = ∑ k : Fin (m + 2),
        C ((D (X i)).coeff (Finsupp.single i₀ (m + 1 - k.1) + Finsupp.single i k.1)) *
          X i₀ ^ (m + 1 - k.1) * X i ^ k.1 := by
    intro i hi0
    exact eq_sum_two_vars_of_pderiv_eq_zero (mem_homComp_nat_iff.mp hD i) i₀ i hi0 fun β hβ0 hβi ↦
      hpd_zero i β hβ0 hβi.symm
  refine ⟨(D (X i₀)).coeff (Finsupp.single i₀ (m + 1)),
    fun i k ↦ (D (X i)).coeff (Finsupp.single i₀ (m + 1 - k.1) + Finsupp.single i k.1), ?_⟩
  apply MvPolynomial.derivation_ext
  intro j
  rw [add_apply, smul_apply, smul_eq_mul, pderiv_X, Pi.single_apply]
  have hsum_apply : ∀ (s : Finset (Fin n)) (g : Fin n → Wn K n),
      (∑ i ∈ s, g i) (X j) = ∑ i ∈ s, g i (X j) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, Finset.sum_insert hat, ih]
  rw [hsum_apply]
  by_cases hj : j = i₀
  · subst hj
    simp only [i₀, ↓reduceIte, mul_one]
    have hrest : ∑ i : Fin n,
        (if i = i₀ then (0 : Wn K n) else
          (∑ k : Fin (m + 2), C ((D (X i)).coeff
            (Finsupp.single i₀ (m + 1 - k.1) + Finsupp.single i k.1)) *
            X i₀ ^ (m + 1 - k.1) * X i ^ k.1) • pderiv (R := K) i) (X i₀) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · simp
      · rw [smul_apply, smul_eq_mul, pderiv_X_of_ne (Ne.symm hi), mul_zero]
    rw [hrest, add_zero]
    exact hD0
  · simp only [show j ≠ ⟨0, by omega⟩ from hj, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp only [show j ≠ ⟨0, by omega⟩ from hj, ↓reduceIte, smul_apply, smul_eq_mul,
        pderiv_X_self, mul_one]
      exact hDi j hj
    · intro i _ hij
      split_ifs with hi
      · simp
      · rw [smul_apply, smul_eq_mul, pderiv_X_of_ne hij.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot

/-- Core calculation of Theorem 1 (lines 288-367): every homogeneous derivation $D \in W_n^{[m]}$
($m \ge 0$, $n \ge 2$) annihilated by all $x_\alpha \frac{\partial}{\partial x_\beta}$
($\alpha < \beta$) is a $K$-linear combination of $D_{\lambda_1} = x_1^m E_n$ and
$D_{\lambda_2} = x_1^{m+1} \frac{\partial}{\partial x_n}$. -/
theorem eq_smul_eulerMaxVec_add_smul_divFreeMaxVec (hn : 2 ≤ n) {m : ℕ} {D : Wn K n}
    (hD : D ∈ homComp K n (m : ℤ))
    (hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, D⁆ = 0) :
    ∃ c₁ c₂ : K, D = c₁ • eulerMaxVec K hn m + c₂ • divFreeMaxVec K hn m := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let iLast : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨c₁, c, hform⟩ := lemma4_upperTriangular_annihilated hn hD hann
  have hsum_apply : ∀ (s : Finset (Fin n)) (g : Fin n → Wn K n) (f : MvPolynomial (Fin n) K),
      (∑ i ∈ s, g i) f = ∑ i ∈ s, g i f := by
    intro s g f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, Finset.sum_insert hat, ih]
  have hD_eval0 : D (X i₀) = C c₁ * X i₀ ^ (m + 1) := by
    rw [hform, add_apply, smul_apply, smul_eq_mul, pderiv_X_self, mul_one, hsum_apply]
    have hrest : ∑ i : Fin n,
        (if i = i₀ then (0 : Wn K n) else
          (∑ k : Fin (m + 2), C (c i k) * X i₀ ^ (m + 1 - k.1) * X i ^ k.1) •
            pderiv (R := K) i) (X i₀) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · simp
      · rw [smul_apply, smul_eq_mul, pderiv_X_of_ne (Ne.symm hi), mul_zero]
    rw [hrest, add_zero]
  have hD_eval_ne : ∀ i : Fin n, i ≠ i₀ →
      D (X i) = ∑ k : Fin (m + 2), C (c i k) * X i₀ ^ (m + 1 - k.1) * X i ^ k.1 := by
    intro i hi
    rw [hform, add_apply, smul_apply, smul_eq_mul, pderiv_X_of_ne hi, mul_zero, zero_add,
      hsum_apply, Finset.sum_eq_single i]
    · simp only [show i ≠ ⟨0, by omega⟩ from hi, ↓reduceIte, smul_apply, smul_eq_mul,
        pderiv_X_self, mul_one]
      rfl
    · intro j _ hji
      split_ifs with hj
      · simp
      · rw [smul_apply, smul_eq_mul, pderiv_X_of_ne hji.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ i) hnot
  have heq_diag : ∀ α β : Fin n, α < β → X α * pderiv β (D (X β)) = D (X α) := by
    intro α β hαβ
    have h0 := congrArg (fun E : Wn K n ↦ E (X β)) (hann α β hαβ)
    rw [lie_X_smul_pderiv_apply_X] at h0
    simp only [↓reduceIte, zero_apply] at h0
    exact sub_eq_zero.mp h0
  have hpderiv_beta : ∀ β : Fin n, β ≠ i₀ →
      pderiv β (D (X β)) =
        ∑ k : Fin (m + 2),
          C ((k.1 : K) * c β k) * X i₀ ^ (m + 1 - k.1) * X β ^ (k.1 - 1) := by
    intro β hβ0
    rw [hD_eval_ne β hβ0, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_pow, pderiv_X_of_ne hβ0.symm, mul_zero,
      zero_mul, zero_add, pderiv_pow, pderiv_X_self, mul_one, map_mul, C_eq_natCast]
    ring
  have hcoeff_beta : ∀ (β : Fin n) (hβ0 : β ≠ i₀) (k : Fin (m + 2)),
      1 ≤ k.1 →
      (X i₀ * pderiv β (D (X β))).coeff
        (Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1)) =
      (k.1 : K) * c β k := by
    intro β hβ0 k hk1
    rw [hpderiv_beta β hβ0, Finset.mul_sum, coeff_sum]
    rw [Finset.sum_eq_single k]
    · have hexp : X i₀ * (C ((k.1 : K) * c β k) * X i₀ ^ (m + 1 - k.1) * X β ^ (k.1 - 1)) =
          C ((k.1 : K) * c β k) *
            monomial (Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1)) 1 := by
        have hmon : monomial (Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1))
            (1 : K) = X i₀ ^ (m + 2 - k.1) * X β ^ (k.1 - 1) := by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        rw [hmon]
        have hpow : m + 2 - k.1 = (m + 1 - k.1) + 1 := by omega
        rw [hpow, pow_succ]
        ring
      rw [hexp, coeff_C_mul, coeff_monomial]
      simp
    · intro j _ hjk
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · have hexp : X i₀ * (C ((j.1 : K) * c β j) * X i₀ ^ (m + 1 - j.1) * X β ^ (j.1 - 1)) =
            C ((j.1 : K) * c β j) *
              monomial (Finsupp.single i₀ (m + 2 - j.1) + Finsupp.single β (j.1 - 1)) 1 := by
          have hmon : monomial (Finsupp.single i₀ (m + 2 - j.1) + Finsupp.single β (j.1 - 1))
              (1 : K) = X i₀ ^ (m + 2 - j.1) * X β ^ (j.1 - 1) := by
            rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
          rw [hmon]
          have hpow : m + 2 - j.1 = (m + 1 - j.1) + 1 := by omega
          rw [hpow, pow_succ]
          ring
        rw [hexp, coeff_C_mul, coeff_monomial]
        have hneq : Finsupp.single i₀ (m + 2 - j.1) + Finsupp.single β (j.1 - 1) ≠
            Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1) := by
          intro heq
          apply hjk
          apply Fin.ext
          have hval := congrArg (fun t : Fin n →₀ ℕ ↦ t β) heq
          simp [hβ0] at hval
          omega
        simp only [hneq, ↓reduceIte, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k) hnot
  have hc_one : ∀ β : Fin n, β ≠ i₀ → c β ⟨1, by omega⟩ = c₁ := by
    intro β hβ0
    have hlt : i₀ < β := by
      change (0 : ℕ) < β.1
      have : β.1 ≠ 0 := fun h ↦ hβ0 (Fin.ext h)
      omega
    have h := congrArg (fun p : MvPolynomial (Fin n) K ↦
      p.coeff (Finsupp.single i₀ (m + 1))) (heq_diag i₀ β hlt)
    have h1 := hcoeff_beta β hβ0 ⟨1, by omega⟩ (le_refl 1)
    simp only [Nat.reduceSub, Finsupp.single_zero, add_zero, Nat.cast_one, one_mul] at h1
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at h1
    rw [h1, hD_eval0, coeff_C_mul, coeff_X_pow] at h
    simpa using h
  have hc_ge_two : ∀ β : Fin n, β ≠ i₀ → ∀ k : Fin (m + 2), 2 ≤ k.1 → c β k = 0 := by
    intro β hβ0 k hk2
    have hlt : i₀ < β := by
      change (0 : ℕ) < β.1
      have : β.1 ≠ 0 := fun h ↦ hβ0 (Fin.ext h)
      omega
    have h := congrArg (fun p : MvPolynomial (Fin n) K ↦
      p.coeff (Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1))) (heq_diag i₀ β hlt)
    rw [hcoeff_beta β hβ0 k (by omega), hD_eval0, coeff_C_mul, coeff_X_pow] at h
    have hneq : Finsupp.single i₀ (m + 2 - k.1) + Finsupp.single β (k.1 - 1) ≠
        Finsupp.single i₀ (m + 1) := by
      intro heq
      have hval := congrArg (fun t : Fin n →₀ ℕ ↦ t β) heq
      simp [hβ0] at hval
      omega
    simp only [Ne.symm hneq, ↓reduceIte, mul_zero] at h
    have hk_ne : (k.1 : K) ≠ 0 := by
      exact_mod_cast (show k.1 ≠ 0 by omega)
    exact (mul_eq_zero.mp h).resolve_left hk_ne
  have hD_simp : ∀ i : Fin n, i ≠ i₀ →
      D (X i) = C (c i ⟨0, by omega⟩) * X i₀ ^ (m + 1) + C c₁ * X i₀ ^ m * X i := by
    intro i hi0
    rw [hD_eval_ne i hi0]
    let k0 : Fin (m + 2) := ⟨0, by omega⟩
    let k1 : Fin (m + 2) := ⟨1, by omega⟩
    have hk01 : k0 ≠ k1 := by intro h; simpa [k0, k1] using congrArg Fin.val h
    have hsum_pair :
        ∑ k : Fin (m + 2), C (c i k) * X i₀ ^ (m + 1 - k.1) * X i ^ k.1 =
        (C (c i k0) * X i₀ ^ (m + 1 - k0.1) * X i ^ k0.1) +
        (C (c i k1) * X i₀ ^ (m + 1 - k1.1) * X i ^ k1.1) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({k0, k1} : Finset (Fin (m + 2))))]
      · exact Finset.sum_pair hk01
      · intro k _ hnot
        have hk2 : 2 ≤ k.1 := by
          have h0' : k.1 ≠ 0 := fun h ↦ hnot (by
            have : k = k0 := Fin.ext h
            simp only [this, Finset.mem_insert, true_or])
          have h1' : k.1 ≠ 1 := fun h ↦ hnot (by
            have : k = k1 := Fin.ext h
            simp only [this, Finset.mem_insert, Finset.mem_singleton, or_true])
          omega
        simp [hc_ge_two i hi0 k hk2]
    rw [hsum_pair]
    simp only [k0, k1, Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_cancel, pow_one,
      hc_one i hi0]
  have hc_zero : ∀ α : Fin n, α ≠ i₀ → α ≠ iLast → c α ⟨0, by omega⟩ = 0 := by
    intro α hα0 hαL
    have hlt : α < iLast := by
      change α.1 < n - 1
      have h1 : α.1 < n := α.2
      have h2 : α.1 ≠ n - 1 := fun h ↦ hαL (Fin.ext h)
      omega
    have hiL0 : iLast ≠ i₀ := by
      intro h
      have hval : n - 1 = 0 := Fin.mk.inj h
      omega
    have heq := heq_diag α iLast hlt
    rw [hD_simp iLast hiL0, hD_simp α hα0] at heq
    rw [map_add, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hiL0.symm, mul_zero, mul_zero, zero_add,
      mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_pow, pderiv_X_of_ne hiL0.symm, mul_zero,
      zero_mul, zero_add, pderiv_X_self, mul_one] at heq
    have hcancel : C (c α ⟨0, by omega⟩) * X i₀ ^ (m + 1) = 0 := by
      have : C c₁ * X i₀ ^ m * X α = C (c α ⟨0, by omega⟩) * X i₀ ^ (m + 1) +
          C c₁ * X i₀ ^ m * X α := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using heq
      exact add_eq_right.mp this.symm
    have hcoeff := congrArg (fun p : MvPolynomial (Fin n) K ↦
      p.coeff (Finsupp.single i₀ (m + 1))) hcancel
    simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hcoeff
  refine ⟨c₁, c iLast ⟨0, by omega⟩, ?_⟩
  apply MvPolynomial.derivation_ext
  intro j
  rw [add_apply, smul_apply, smul_apply]
  by_cases hj0 : j = i₀
  · subst hj0
    rw [hD_eval0, eulerMaxVec, divFreeMaxVec, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      euler_X]
    have h0L : i₀ ≠ iLast := by
      intro h
      have hval : 0 = n - 1 := Fin.mk.inj h
      omega
    rw [pderiv_X_of_ne h0L, mul_zero, smul_zero, add_zero, ← C_mul', ← pow_succ]
  · by_cases hjL : j = iLast
    · subst hjL
      rw [hD_simp iLast hj0, eulerMaxVec, divFreeMaxVec, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, euler_X, pderiv_X_self, mul_one, ← C_mul', ← C_mul']
      ring
    · rw [hD_simp j hj0, hc_zero j hj0 hjL, map_zero, zero_mul, zero_add,
        eulerMaxVec, divFreeMaxVec, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        euler_X, pderiv_X_of_ne hjL, mul_zero, smul_zero, add_zero, ← C_mul']
      ring

/-- Direct sum decomposition $W_n^{[m]} = M_m \oplus N_m$ of $W_n^{[0]}$-submodules
for $m \ge 0$ and $n \ge 2$ over a characteristic-zero field. -/
theorem isCompl_divFree_eulerMult (hn : 2 ≤ n) (m : ℕ) :
    IsCompl (divFreeSubmodule K n m) (eulerMultSubmodule K n m) := by
  have hmn : ((m + n : ℕ) : K) ≠ 0 := by
    exact_mod_cast (show m + n ≠ 0 by omega)
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro D hD
    rcases hD with ⟨hM, hN⟩
    change D ∈ divFreeSubmodule K n m at hM
    change D ∈ eulerMultSubmodule K n m at hN
    rw [mem_divFreeSubmodule_iff] at hM
    rw [mem_eulerMultSubmodule_iff] at hN
    rcases hN with ⟨f, hf, hDf⟩
    rw [hDf, divergence_smul_euler hf] at hM
    have hf0 : f = 0 := (smul_eq_zero.mp hM).resolve_left hmn
    rw [LieSubmodule.mem_bot]
    ext1
    rw [hDf, hf0, zero_smul]
    rfl
  · rw [codisjoint_iff, eq_top_iff]
    intro D _
    let f : MvPolynomial (Fin n) K := ((m + n : ℕ) : K)⁻¹ • divergence K n D.1
    have hf : f.IsHomogeneous m := by
      have hd : (divergence K n D.1).IsHomogeneous m :=
        divergence_isHomogeneous_of_mem_homComp (mem_homCompLieSubmodule_iff.mp D.2)
      have hc : (C (((m + n : ℕ) : K)⁻¹) : MvPolynomial (Fin n) K).IsHomogeneous 0 :=
        isHomogeneous_C (Fin n) _
      simpa [f, C_mul'] using hc.mul hd
    let D_N : homCompLieSubmodule K n (m : ℤ) :=
      ⟨f • euler K n, mem_homCompLieSubmodule_iff.mpr (smul_euler_mem_homComp hf)⟩
    let D_M : homCompLieSubmodule K n (m : ℤ) := D - D_N
    have hDN : D_N ∈ eulerMultSubmodule K n m := mem_eulerMultSubmodule_iff.mpr ⟨f, hf, rfl⟩
    have hDM : D_M ∈ divFreeSubmodule K n m := by
      rw [mem_divFreeSubmodule_iff]
      change divergence K n (D.1 - f • euler K n) = 0
      rw [divergence_sub, divergence_smul_euler hf]
      simp only [f, smul_smul, mul_inv_cancel₀ hmn, one_smul, sub_self]
    have hsum : D_M + D_N = D := sub_add_cancel D D_N
    rw [← hsum]
    exact Submodule.add_mem_sup hDM hDN

/-- Uniqueness of the maximal vector in $M_m$ up to scalar multiples. -/
theorem eq_smul_divFreeMaxVec_of_mem_divFree (hn : 2 ≤ n) {m : ℕ} {D : Wn K n}
    (hD : D ∈ divFreeWnSubmodule K n m)
    (hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, D⁆ = 0) :
    ∃ c : K, D = c • divFreeMaxVec K hn m := by
  rw [mem_divFreeWnSubmodule_iff] at hD
  obtain ⟨c₁, c₂, hEq⟩ := eq_smul_eulerMaxVec_add_smul_divFreeMaxVec hn hD.1 hann
  have hdiv : divergence K n D = 0 := hD.2
  rw [hEq, divergence_add, map_smul, map_smul, divergence_divFreeMaxVec hn m, smul_zero,
    add_zero] at hdiv
  have h1 : divergence K n (eulerMaxVec K hn m) =
      ((m + n : ℕ) : K) • ((X (⟨0, by omega⟩ : Fin n) : MvPolynomial (Fin n) K) ^ m) :=
    divergence_smul_euler (isHomogeneous_X_pow (K := K) (⟨0, by omega⟩ : Fin n) m)
  rw [h1, smul_smul] at hdiv
  have hxne : (X (⟨0, by omega⟩ : Fin n) ^ m : MvPolynomial (Fin n) K) ≠ 0 :=
    pow_ne_zero m (X_ne_zero _)
  have hc1 : c₁ * ((m + n : ℕ) : K) = 0 := (smul_eq_zero.mp hdiv).resolve_right hxne
  have hmn : ((m + n : ℕ) : K) ≠ 0 := by
    exact_mod_cast (show m + n ≠ 0 by omega)
  have hc1' : c₁ = 0 := (mul_eq_zero.mp hc1).resolve_right hmn
  exact ⟨c₂, by rw [hEq, hc1', zero_smul, zero_add]⟩

/-- Uniqueness of the maximal vector in $N_m$ up to scalar multiples. -/
theorem eq_smul_eulerMaxVec_of_mem_eulerMult (hn : 2 ≤ n) {m : ℕ} {D : Wn K n}
    (hD : D ∈ eulerMultWnSubmodule K n m)
    (hann : ∀ α β : Fin n, α < β →
      ⁅(X α : MvPolynomial (Fin n) K) • pderiv (R := K) β, D⁆ = 0) :
    ∃ c : K, D = c • eulerMaxVec K hn m := by
  obtain ⟨c₁, c₂, hEq⟩ := eq_smul_eulerMaxVec_add_smul_divFreeMaxVec hn
    (mem_homCompLieSubmodule_iff.mp (eulerMultWnSubmodule_le_homComp m hD)) hann
  have hc2 : c₂ • divFreeMaxVec K hn m ∈ eulerMultWnSubmodule K n m := by
    have hsub : D - c₁ • eulerMaxVec K hn m ∈ eulerMultWnSubmodule K n m :=
      Submodule.sub_mem _ hD (Submodule.smul_mem _ c₁ (eulerMaxVec_mem_eulerMultWnSubmodule hn m))
    have heq2 : D - c₁ • eulerMaxVec K hn m = c₂ • divFreeMaxVec K hn m := by
      rw [hEq]
      abel
    rwa [← heq2]
  have hc2M : c₂ • divFreeMaxVec K hn m ∈ divFreeWnSubmodule K n m :=
    Submodule.smul_mem _ c₂ (divFreeMaxVec_mem_divFreeWnSubmodule hn m)
  have hdisj := (isCompl_divFree_eulerMult (K := K) hn m).disjoint
  have hzero : (⟨c₂ • divFreeMaxVec K hn m,
      divFreeWnSubmodule_le_homComp m hc2M⟩ : homCompLieSubmodule K n (m : ℤ)) = 0 := by
    have hmem : (⟨c₂ • divFreeMaxVec K hn m,
        divFreeWnSubmodule_le_homComp m hc2M⟩ : homCompLieSubmodule K n (m : ℤ)) ∈
        divFreeSubmodule K n m ⊓ eulerMultSubmodule K n m :=
      ⟨mem_divFreeSubmodule_iff.mpr (mem_divFreeWnSubmodule_iff.mp hc2M).2,
        mem_eulerMultSubmodule_iff.mpr (mem_eulerMultWnSubmodule_iff.mp hc2)⟩
    rw [disjoint_iff.mp hdisj, LieSubmodule.mem_bot] at hmem
    exact hmem
  have hzero' : c₂ • divFreeMaxVec K hn m = 0 := congrArg Subtype.val hzero
  have hc2_0 : c₂ = 0 := (smul_eq_zero.mp hzero').resolve_right (divFreeMaxVec_ne_zero hn m)
  exact ⟨c₁, by rw [hEq, hc2_0, zero_smul, add_zero]⟩

end CharZeroAnalysis

end

end Papers.arxiv_2505_21709
