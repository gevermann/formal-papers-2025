module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_03489.FourierKKT

/-!
# Cooley--Tukey DFT Comparison of Dirichlet Forms on Cyclic Groups

This module formalizes Section 4 (`\label{Sec: Induction from n to 2n}`, Proposition
`\label{Prop: Compare Dirichlet form for n and 2n}`) of Gan Yao, *Optimal Hypercontractivity
and Log--Sobolev inequalities on Cyclic Groups $\mathbb{Z}_{m\cdot 2^k}$* (`arXiv:2512.03489v1`)
inside `namespace Papers.«arxiv-2512.03489»`, comparing the Dirichlet form on `ZMod (2 * n)` with
the sum of the two sliced Dirichlet forms on `ZMod n` plus the two-point variance term via the
Cooley--Tukey factorization of the discrete Fourier transform.

## Main declarations

- `interleaveVec`, `evenSlice`, `oddSlice`:
  interleaving and even/odd slicing maps between `ZMod n → ℝ` and `ZMod (2 * n) → ℝ`, with
  `interleaveVec_def`, `evenSlice_def`, `oddSlice_def`, `evenSlice_interleaveVec`,
  `oddSlice_interleaveVec`, `interleaveVec_evenSlice_oddSlice`, `evenSlice_nonneg`,
  `oddSlice_nonneg`, `sum_interleaveVec`, and `sum_sq_interleaveVec`.
- `twiddle`, `dft_interleaveVec_lo`, `dft_interleaveVec_hi`:
  the Cooley--Tukey twiddle factor $e^{-2\pi i k / (2n)}$ and the low/high frequency split of
  `ZMod.dft` (`𝓕`) for interleaved vectors, together with conjugate symmetries
  (`star_dft_ofReal_neg`, `twiddle_neg`, `twiddle_nat_sub`), norm bounds (`norm_dft_ofReal_zero`,
  `norm_dft_ofReal_le`), and Parseval's identity (`sum_sq_eq_inv_mul_sum_norm_dft_sq`).
- `HasGammaPairCond`, `hasGammaPairCond_def`, `hasGammaPairCond_iff`:
  weight-pair compatibility predicate `\eqref{Cond: gamma pair condition}`.
- `HasQuadComparisonIneq`, `hasQuadComparisonIneq_def`, `hasQuadComparisonIneq_iff`:
  low-frequency quadratic inequality `\eqref{Ineq: Quadratic inequality from n to 2n}` for both
  even and odd `n`.
- `compare_dirichletForm`, `compare_dirichletForm_interleave`, `compare_dirichletForm_hermitian`:
  the Dirichlet-form comparison inequality `\eqref{Ineq: Compare Dirichlet form for n and 2n}` in
  both real (`dirichletMatrixReal`) and complex Hermitian (`dirichletMatrix`) formulations.

## Source correspondence

- `LSI_on_a_tower_of_Z_n.tex` (`arXiv:2512.03489v1`), Section 4,
  lines 686–920:
  - `\eqref{Cond: gamma pair condition}`: `HasGammaPairCond`.
  - `\eqref{Ineq: Quadratic inequality from n to 2n}`: `HasQuadComparisonIneq`.
  - `\label{Prop: Compare Dirichlet form for n and 2n}` and
    `\eqref{Ineq: Compare Dirichlet form for n and 2n}`: `compare_dirichletForm`,
    `compare_dirichletForm_interleave`, `compare_dirichletForm_hermitian`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Papers.arxiv_2512_03489

/-! ### 1. Even/odd vector interleaving and slicing -/

section InterleaveAndSlice

/-- Interleave two `n`-vectors `a, b : ZMod n → ℝ` into `(a₀, b₀, a₁, b₁, ...)` on
`ZMod (2 * n)`. -/
def interleaveVec (n : ℕ) (a b : ZMod n → ℝ) : ZMod (2 * n) → ℝ :=
  fun m ↦ if m.val % 2 = 0 then a (m.val / 2 : ℕ) else b (m.val / 2 : ℕ)

/-- Definitional unfolding of `interleaveVec`. -/
lemma interleaveVec_def (n : ℕ) (a b : ZMod n → ℝ) :
    interleaveVec n a b =
      fun m ↦ if m.val % 2 = 0 then a (m.val / 2 : ℕ) else b (m.val / 2 : ℕ) := rfl

/-- Pointwise evaluation formula for `interleaveVec`. -/
@[grind =]
lemma interleaveVec_apply (n : ℕ) (a b : ZMod n → ℝ) (m : ZMod (2 * n)) :
    interleaveVec n a b m =
      if m.val % 2 = 0 then a (m.val / 2 : ℕ) else b (m.val / 2 : ℕ) := rfl

/-- Even-indexed slice `j ↦ lam (2 * j)` extracting a vector on `ZMod n` from `ZMod (2 * n)`. -/
def evenSlice (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) : ℝ :=
  lam ((2 * j.val : ℕ) : ZMod (2 * n))

/-- Definitional unfolding of `evenSlice`. -/
lemma evenSlice_def (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) :
    evenSlice n lam j = lam ((2 * j.val : ℕ) : ZMod (2 * n)) := rfl

/-- Pointwise evaluation formula for `evenSlice`. -/
@[grind =]
lemma evenSlice_apply (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) :
    evenSlice n lam j = lam ((2 * j.val : ℕ) : ZMod (2 * n)) := rfl

/-- Odd-indexed slice `j ↦ lam (2 * j + 1)` extracting a vector on `ZMod n` from
`ZMod (2 * n)`. -/
def oddSlice (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) : ℝ :=
  lam ((2 * j.val + 1 : ℕ) : ZMod (2 * n))

/-- Definitional unfolding of `oddSlice`. -/
lemma oddSlice_def (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) :
    oddSlice n lam j = lam ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) := rfl

/-- Pointwise evaluation formula for `oddSlice`. -/
@[grind =]
lemma oddSlice_apply (n : ℕ) (lam : ZMod (2 * n) → ℝ) (j : ZMod n) :
    oddSlice n lam j = lam ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) := rfl

/-- Nonnegativity preservation for `evenSlice`. -/
lemma evenSlice_nonneg {n : ℕ} {lam : ZMod (2 * n) → ℝ} (hlam : ∀ m, 0 ≤ lam m) (j : ZMod n) :
    0 ≤ evenSlice n lam j :=
  hlam _

/-- Nonnegativity preservation for `oddSlice`. -/
lemma oddSlice_nonneg {n : ℕ} {lam : ZMod (2 * n) → ℝ} (hlam : ∀ m, 0 ≤ lam m) (j : ZMod n) :
    0 ≤ oddSlice n lam j :=
  hlam _

/-- Nonnegativity preservation for `interleaveVec`. -/
lemma interleaveVec_nonneg {n : ℕ} {a b : ZMod n → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, 0 ≤ b j) (m : ZMod (2 * n)) : 0 ≤ interleaveVec n a b m := by
  rw [interleaveVec_apply]
  split_ifs
  · exact ha _
  · exact hb _

private lemma val_two_mul_cast {n : ℕ} [NeZero n] (j : ZMod n) :
    ((2 * j.val : ℕ) : ZMod (2 * n)).val = 2 * j.val :=
  ZMod.val_natCast_of_lt (by have := ZMod.val_lt j; omega)

private lemma val_two_mul_add_one_cast {n : ℕ} [NeZero n] (j : ZMod n) :
    ((2 * j.val + 1 : ℕ) : ZMod (2 * n)).val = 2 * j.val + 1 :=
  ZMod.val_natCast_of_lt (by have := ZMod.val_lt j; omega)

private def evenOddEquiv (n : ℕ) [NeZero n] : ZMod n ⊕ ZMod n ≃ ZMod (2 * n) where
  toFun := Sum.elim (fun j ↦ ((2 * j.val : ℕ) : ZMod (2 * n)))
    (fun j ↦ ((2 * j.val + 1 : ℕ) : ZMod (2 * n)))
  invFun m :=
    if m.val % 2 = 0 then Sum.inl ((m.val / 2 : ℕ) : ZMod n)
    else Sum.inr ((m.val / 2 : ℕ) : ZMod n)
  left_inv x := by
    rcases x with j | j
    · dsimp only [Sum.elim_inl]
      rw [val_two_mul_cast, Nat.mul_mod_right, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
    · dsimp only [Sum.elim_inr]
      have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      rw [val_two_mul_add_one_cast, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), hdiv,
        ZMod.natCast_zmod_val]
  right_inv m := by
    have hm : m.val < 2 * n := ZMod.val_lt m
    have hq : m.val / 2 < n := by omega
    dsimp only
    split_ifs with hpar
    · rw [Sum.elim_inl, ZMod.val_natCast_of_lt hq,
        show 2 * (m.val / 2) = m.val by omega, ZMod.natCast_zmod_val]
    · rw [Sum.elim_inr, ZMod.val_natCast_of_lt hq,
        show 2 * (m.val / 2) + 1 = m.val by omega, ZMod.natCast_zmod_val]

lemma interleaveVec_apply_even (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (j : ZMod n) :
    interleaveVec n a b ((2 * j.val : ℕ) : ZMod (2 * n)) = a j := by
  rw [interleaveVec_apply, val_two_mul_cast, Nat.mul_mod_right,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.mul_div_right _ (by decide),
    ZMod.natCast_zmod_val]

lemma interleaveVec_apply_odd (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (j : ZMod n) :
    interleaveVec n a b ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) = b j := by
  have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  rw [interleaveVec_apply, val_two_mul_add_one_cast, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod),
    hdiv, ZMod.natCast_zmod_val]

@[simp]
lemma evenSlice_interleaveVec (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (j : ZMod n) :
    evenSlice n (interleaveVec n a b) j = a j := by
  rw [evenSlice_apply, interleaveVec_apply_even]

@[simp]
lemma oddSlice_interleaveVec (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (j : ZMod n) :
    oddSlice n (interleaveVec n a b) j = b j := by
  rw [oddSlice_apply, interleaveVec_apply_odd]

@[simp]
lemma interleaveVec_evenSlice_oddSlice (n : ℕ) [NeZero n] (lam : ZMod (2 * n) → ℝ) :
    interleaveVec n (evenSlice n lam) (oddSlice n lam) = lam := by
  ext m
  have hm : m.val < 2 * n := ZMod.val_lt m
  have hq : m.val / 2 < n := by omega
  rw [interleaveVec_apply]
  split_ifs with hpar
  · rw [evenSlice_apply, ZMod.val_natCast_of_lt hq,
      show 2 * (m.val / 2) = m.val by omega, ZMod.natCast_zmod_val]
  · rw [oddSlice_apply, ZMod.val_natCast_of_lt hq,
      show 2 * (m.val / 2) + 1 = m.val by omega, ZMod.natCast_zmod_val]

private lemma sum_zmod_two_mul_even_odd {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : ZMod (2 * n) → M) :
    ∑ m : ZMod (2 * n), f m =
      (∑ j : ZMod n, f ((2 * j.val : ℕ) : ZMod (2 * n))) +
        ∑ j : ZMod n, f ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) := by
  rw [← Fintype.sum_equiv (evenOddEquiv n) _ f fun _ ↦ rfl, Fintype.sum_sum_type]
  rfl

/-- Sum of an interleaved vector splits as the sum of its even and odd components. -/
theorem sum_interleaveVec (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) :
    ∑ m : ZMod (2 * n), interleaveVec n a b m = (∑ j : ZMod n, a j) + ∑ j : ZMod n, b j := by
  rw [sum_zmod_two_mul_even_odd]
  simp only [interleaveVec_apply_even, interleaveVec_apply_odd]

/-- Squared `l2`-norm of an interleaved vector splits as the sum of the squared `l2`-norms of its
components. -/
theorem sum_sq_interleaveVec (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) :
    ∑ m : ZMod (2 * n), interleaveVec n a b m ^ 2 =
      (∑ j : ZMod n, a j ^ 2) + ∑ j : ZMod n, b j ^ 2 := by
  rw [sum_zmod_two_mul_even_odd]
  simp only [interleaveVec_apply_even, interleaveVec_apply_odd]

end InterleaveAndSlice

/-! ### 2. Cooley--Tukey DFT identities, conjugate symmetries, and Parseval -/

section CooleyTukeyDFT

/-- The Cooley--Tukey twiddle factor `e^{-2π i k / (2n)} = ZMod.stdAddChar (-k)` on
`ZMod (2 * n)`. -/
noncomputable def twiddle (n : ℕ) [NeZero n] (k : ZMod (2 * n)) : ℂ :=
  ZMod.stdAddChar (-k)

/-- Definitional unfolding of `twiddle`. -/
lemma twiddle_def (n : ℕ) [NeZero n] (k : ZMod (2 * n)) :
    twiddle n k = ZMod.stdAddChar (-k) := rfl

/-- Pointwise evaluation formula for `twiddle`. -/
@[grind =]
lemma twiddle_apply (n : ℕ) [NeZero n] (k : ZMod (2 * n)) :
    twiddle n k = ZMod.stdAddChar (-k) := rfl

/-- Pointwise `0` evaluation of `twiddle`. -/
@[simp]
lemma twiddle_zero (n : ℕ) [NeZero n] : twiddle n 0 = 1 := by
  simp [twiddle_apply]

private lemma star_stdAddChar_local {N : ℕ} [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- The twiddle factor has unit complex norm. -/
lemma norm_twiddle (n : ℕ) [NeZero n] (k : ZMod (2 * n)) : ‖twiddle n k‖ = 1 := by
  rw [twiddle_apply, ZMod.stdAddChar_apply, Circle.norm_coe]

/-- Conjugate symmetry of `twiddle` under negation on `ZMod (2 * n)`. -/
lemma twiddle_neg (n : ℕ) [NeZero n] (k : ZMod (2 * n)) :
    twiddle n (-k) = star (twiddle n k) := by
  rw [twiddle_apply, twiddle_apply, star_stdAddChar_local]

private lemma stdAddChar_neg_half (n : ℕ) [NeZero n] :
    ZMod.stdAddChar (-(n : ZMod (2 * n))) = (-1 : ℂ) := by
  rw [show (-(n : ZMod (2 * n))) = (((-(n : ℤ) : ℤ)) : ZMod (2 * n)) by push_cast; rfl,
    ZMod.stdAddChar_coe]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have harg : (2 * ↑Real.pi * Complex.I * ↑(-(n : ℤ)) / ↑(2 * n) : ℂ) =
      -(↑Real.pi * Complex.I) := by
    push_cast; field_simp [hn0]
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Twiddle reflection across `n`: `twiddle n (n - k) = - star (twiddle n k)`. -/
lemma twiddle_nat_sub (n : ℕ) [NeZero n] {k : ℕ} (hk : k ≤ n) :
    twiddle n ((n - k : ℕ) : ZMod (2 * n)) = - star (twiddle n (k : ZMod (2 * n))) := by
  have hcast : ((n - k : ℕ) : ZMod (2 * n)) = (n : ZMod (2 * n)) - (k : ZMod (2 * n)) := by
    rw [Nat.cast_sub hk]
  rw [twiddle_apply, hcast, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
    stdAddChar_neg_half, twiddle_apply, star_stdAddChar_local, neg_neg]
  ring

private lemma stdAddChar_two_mul_nat (n : ℕ) [NeZero n] (j : ZMod n) (k : ℕ) :
    ZMod.stdAddChar (-(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) =
      ZMod.stdAddChar (-(j * (k : ZMod n))) := by
  have h1 : (-(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) =
      ((-(2 * (j.val : ℤ) * (k : ℤ)) : ℤ) : ZMod (2 * n)) := by
    push_cast; ring
  have h2 : (-(j * (k : ZMod n))) = (((-((j.val : ℤ) * (k : ℤ)) : ℤ)) : ZMod n) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val j]
    push_cast; ring
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  congr 1
  push_cast
  field_simp [hn0]

/-- Low-frequency Cooley--Tukey identity: for `k : ℕ`, the `k`-th DFT coefficient of
`interleaveVec n a b` equals `â_k + e^{-2π i k / (2n)} b̂_k`. -/
theorem dft_interleaveVec_lo (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (k : ℕ) :
    𝓕 (Complex.ofReal ∘ interleaveVec n a b) (k : ZMod (2 * n)) =
      𝓕 (Complex.ofReal ∘ a) (k : ZMod n) +
        twiddle n (k : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (k : ZMod n) := by
  simp only [ZMod.dft_apply, smul_eq_mul, Function.comp_apply]
  rw [sum_zmod_two_mul_even_odd]
  simp only [interleaveVec_apply_even, interleaveVec_apply_odd]
  have hEven : ∑ j : ZMod n,
      ZMod.stdAddChar (-(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) *
        (a j : ℂ) =
      ∑ j : ZMod n, ZMod.stdAddChar (-(j * (k : ZMod n))) * (a j : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [stdAddChar_two_mul_nat]
  have hOdd : ∑ j : ZMod n,
      ZMod.stdAddChar (-(((2 * j.val + 1 : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) *
        (b j : ℂ) =
      twiddle n (k : ZMod (2 * n)) *
        ∑ j : ZMod n, ZMod.stdAddChar (-(j * (k : ZMod n))) * (b j : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : (-(((2 * j.val + 1 : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) =
        -(k : ZMod (2 * n)) + -(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n))) := by
      push_cast; ring
    rw [hsplit, AddChar.map_add_eq_mul, stdAddChar_two_mul_nat, twiddle_apply]
    ring
  rw [hEven, hOdd]

/-- High-frequency Cooley--Tukey identity: for `k : ℕ`, the `(n + k)`-th DFT coefficient of
`interleaveVec n a b` equals `â_k - e^{-2π i k / (2n)} b̂_k`. -/
theorem dft_interleaveVec_hi (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (k : ℕ) :
    𝓕 (Complex.ofReal ∘ interleaveVec n a b) ((n + k : ℕ) : ZMod (2 * n)) =
      𝓕 (Complex.ofReal ∘ a) (k : ZMod n) -
        twiddle n (k : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (k : ZMod n) := by
  simp only [ZMod.dft_apply, smul_eq_mul, Function.comp_apply]
  rw [sum_zmod_two_mul_even_odd]
  simp only [interleaveVec_apply_even, interleaveVec_apply_odd]
  have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  have h0 (j : ZMod n) : ((2 * j.val : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    calc ((2 * j.val : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n))
        = (j.val : ZMod (2 * n)) * ((2 * n : ℕ) : ZMod (2 * n)) := by push_cast; ring
      _ = 0 := by rw [h2n, mul_zero]
  have hEven : ∑ j : ZMod n,
      ZMod.stdAddChar (-(((2 * j.val : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n)))) *
        (a j : ℂ) =
      ∑ j : ZMod n, ZMod.stdAddChar (-(j * (k : ZMod n))) * (a j : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ((2 * j.val : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n)) =
        ((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)) := by
      calc ((2 * j.val : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n))
          = ((2 * j.val : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n)) +
              ((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)) := by
            push_cast; ring
        _ = ((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)) := by rw [h0 j, zero_add]
    rw [hmul, stdAddChar_two_mul_nat]
  have hOdd : ∑ j : ZMod n,
      ZMod.stdAddChar
          (-(((2 * j.val + 1 : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n)))) *
        (b j : ℂ) =
      -(twiddle n (k : ZMod (2 * n)) *
        ∑ j : ZMod n, ZMod.stdAddChar (-(j * (k : ZMod n))) * (b j : ℂ)) := by
    rw [← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : (-(((2 * j.val + 1 : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n)))) =
        -(n : ZMod (2 * n)) +
          (-(k : ZMod (2 * n)) + -(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) := by
      calc (-(((2 * j.val + 1 : ℕ) : ZMod (2 * n)) * ((n + k : ℕ) : ZMod (2 * n))))
          = -(((2 * j.val : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n))) +
              -(n : ZMod (2 * n)) +
              (-(k : ZMod (2 * n)) +
                -(((2 * j.val : ℕ) : ZMod (2 * n)) * (k : ZMod (2 * n)))) := by
            push_cast; ring
        _ = _ := by rw [h0 j, neg_zero, zero_add]
    rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, stdAddChar_neg_half,
      stdAddChar_two_mul_nat, twiddle_apply]
    ring
  rw [hEven, hOdd, sub_eq_add_neg]

/-- Conjugate symmetry of `ZMod.dft` for real vectors: `star (𝓕 (ofReal ∘ a) (-k)) = ...`. -/
lemma star_dft_ofReal_neg (n : ℕ) [NeZero n] (a : ZMod n → ℝ) (k : ZMod n) :
    star (𝓕 (Complex.ofReal ∘ a) (-k)) = 𝓕 (Complex.ofReal ∘ a) k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Function.comp_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar_local, mul_neg,
    neg_neg, mul_comm]

private lemma norm_dft_ofReal_neg (n : ℕ) [NeZero n] (a : ZMod n → ℝ) (k : ZMod n) :
    ‖𝓕 (Complex.ofReal ∘ a) (-k)‖ = ‖𝓕 (Complex.ofReal ∘ a) k‖ := by
  rw [← star_dft_ofReal_neg n a k, norm_star]

private lemma dft_ofReal_zero (n : ℕ) [NeZero n] (a : ZMod n → ℝ) :
    𝓕 (Complex.ofReal ∘ a) 0 = ((∑ j : ZMod n, a j : ℝ) : ℂ) := by
  simp [ZMod.dft_apply_zero]

/-- Zero-frequency norm of `ZMod.dft` for a nonnegative real vector equals the coordinate sum. -/
lemma norm_dft_ofReal_zero {n : ℕ} [NeZero n] {a : ZMod n → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ‖𝓕 (Complex.ofReal ∘ a) 0‖ = ∑ j : ZMod n, a j := by
  rw [dft_ofReal_zero, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ ha j)]

/-- Triangle-inequality bound `‖𝓕 (ofReal ∘ a) k‖ ≤ (𝓕 (ofReal ∘ a) 0).re` for nonnegative
vectors `a`. -/
lemma norm_dft_ofReal_le {n : ℕ} [NeZero n] {a : ZMod n → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ZMod n) :
    ‖𝓕 (Complex.ofReal ∘ a) k‖ ≤ (𝓕 (Complex.ofReal ∘ a) 0).re := by
  rw [dft_ofReal_zero, Complex.ofReal_re, ZMod.dft_apply]
  calc ‖∑ j : ZMod n, ZMod.stdAddChar (-(j * k)) • (a j : ℂ)‖
      ≤ ∑ j : ZMod n, ‖ZMod.stdAddChar (-(j * k)) • (a j : ℂ)‖ := norm_sum_le _ _
    _ = ∑ j : ZMod n, a j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (ha j)]

/-- Parseval's identity for `ZMod.dft` on real vectors:
`∑ j, a j ^ 2 = n⁻¹ ∑ k, ‖𝓕 (ofReal ∘ a) k‖ ^ 2`. -/
theorem sum_sq_eq_inv_mul_sum_norm_dft_sq (n : ℕ) [NeZero n] (a : ZMod n → ℝ) :
    ∑ j : ZMod n, a j ^ 2 = (n : ℝ)⁻¹ * ∑ k : ZMod n, ‖𝓕 (Complex.ofReal ∘ a) k‖ ^ 2 := by
  let v : ZMod n → ℂ := Complex.ofReal ∘ a
  have h1 : (∑ k : ZMod n, ‖𝓕 v k‖ ^ 2 : ℝ) = (star (𝓕 v) ⬝ᵥ 𝓕 v).re := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : star (𝓕 v) ⬝ᵥ 𝓕 v = (n : ℂ) * (star v ⬝ᵥ v) := by
    rw [← conjTranspose_dftMatrix_mulVec]
    have hvec : star ((dftMatrix n)ᴴ *ᵥ v) = star v ᵥ* dftMatrix n := by
      ext k
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, dftMatrix_conjTranspose_apply,
        dftMatrix_apply, Pi.star_apply, star_sum, star_mul', star_stdAddChar_local, neg_neg,
        mul_comm]
    calc star ((dftMatrix n)ᴴ *ᵥ v) ⬝ᵥ ((dftMatrix n)ᴴ *ᵥ v)
        = (star v ᵥ* dftMatrix n) ⬝ᵥ ((dftMatrix n)ᴴ *ᵥ v) := by rw [hvec]
      _ = star v ⬝ᵥ (dftMatrix n *ᵥ ((dftMatrix n)ᴴ *ᵥ v)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((dftMatrix n * (dftMatrix n)ᴴ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ (((n : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ)) *ᵥ v) := by
          rw [dftMatrix_mul_conjTranspose]
      _ = (n : ℂ) * (star v ⬝ᵥ v) := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : (star v ⬝ᵥ v).re = ∑ j : ZMod n, a j ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [v, Function.comp_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← sq,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : ∑ k : ZMod n, ‖𝓕 v k‖ ^ 2 = (n : ℝ) * ∑ j : ZMod n, a j ^ 2 := by
    rw [h1, h2, show (n : ℂ) = ((n : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, h3]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

end CooleyTukeyDFT

/-! ### 3. Weight-pair compatibility and quadratic comparison predicates -/

section Predicates

/-- Weight-pair compatibility conditions `\eqref{Cond: gamma pair condition}` for comparing the
`n`-level and `2n`-level Dirichlet forms. -/
def HasGammaPairCond {n : ℕ} (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) : Prop :=
  γn 0 = 0 ∧ γ2n 0 = 0 ∧
    (∀ k : ZMod n, γn (-k) = γn k) ∧
    (∀ k : ZMod (2 * n), γ2n (-k) = γ2n k) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 → γn (k : ZMod n) ≤ γ2n (k : ZMod (2 * n))) ∧
    (∀ k : ℕ, k ≤ (n - 1) / 2 →
      0 ≤ γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n)) - 1)

/-- Definitional unfolding of `HasGammaPairCond`. -/
lemma hasGammaPairCond_def {n : ℕ} (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) :
    HasGammaPairCond γn γ2n =
      (γn 0 = 0 ∧ γ2n 0 = 0 ∧
        (∀ k : ZMod n, γn (-k) = γn k) ∧
        (∀ k : ZMod (2 * n), γ2n (-k) = γ2n k) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 → γn (k : ZMod n) ≤ γ2n (k : ZMod (2 * n))) ∧
        (∀ k : ℕ, k ≤ (n - 1) / 2 →
          0 ≤ γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n)) - 1)) := rfl

/-- Expanded characterization of `HasGammaPairCond`. -/
@[simp, grind =]
lemma hasGammaPairCond_iff {n : ℕ} (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) :
    HasGammaPairCond γn γ2n ↔
      γn 0 = 0 ∧ γ2n 0 = 0 ∧
        (∀ k : ZMod n, γn (-k) = γn k) ∧
        (∀ k : ZMod (2 * n), γ2n (-k) = γ2n k) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ (n - 1) / 2 → γn (k : ZMod n) ≤ γ2n (k : ZMod (2 * n))) ∧
        (∀ k : ℕ, k ≤ (n - 1) / 2 →
          0 ≤ γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n)) - 1) := Iff.rfl

/-- Low-frequency quadratic comparison inequality `\eqref{Ineq: Quadratic inequality from n to 2n}`
needed at frequencies `0` and `n / 2` (when `n` is even) or frequency `0` (when `n` is odd). -/
def HasQuadComparisonIneq (n : ℕ) (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) : Prop :=
  ∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
    if Even n then
      0 ≤ (2 * γ2n ((n / 2 : ℕ) : ZMod (2 * n)) - 2 * γn ((n / 2 : ℕ) : ZMod n) - 1) *
            (ra + rb * x ^ 2) +
          γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) +
          2 * x * Real.sqrt ((1 + ra) * (1 + rb))
    else
      0 ≤ γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x

/-- Definitional unfolding of `HasQuadComparisonIneq`. -/
lemma hasQuadComparisonIneq_def (n : ℕ) (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) :
    HasQuadComparisonIneq n γn γ2n =
      (∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
        if Even n then
          0 ≤ (2 * γ2n ((n / 2 : ℕ) : ZMod (2 * n)) - 2 * γn ((n / 2 : ℕ) : ZMod n) - 1) *
                (ra + rb * x ^ 2) +
              γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) +
              2 * x * Real.sqrt ((1 + ra) * (1 + rb))
        else
          0 ≤ γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x) := rfl

/-- Expanded characterization of `HasQuadComparisonIneq`. -/
@[simp, grind =]
lemma hasQuadComparisonIneq_iff (n : ℕ) (γn : ZMod n → ℝ) (γ2n : ZMod (2 * n) → ℝ) :
    HasQuadComparisonIneq n γn γ2n ↔
      ∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
        if Even n then
          0 ≤ (2 * γ2n ((n / 2 : ℕ) : ZMod (2 * n)) - 2 * γn ((n / 2 : ℕ) : ZMod n) - 1) *
                (ra + rb * x ^ 2) +
              γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) +
              2 * x * Real.sqrt ((1 + ra) * (1 + rb))
        else
          0 ≤ γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x := Iff.rfl

end Predicates

/-! ### 4. Dirichlet-form comparison from `n` to `2n` -/

section DirichletComparison

private lemma sum_zmod_eq_range (n : ℕ) [NeZero n] (f : ZMod n → ℝ) :
    ∑ k : ZMod n, f k = ∑ k ∈ Finset.range n, f (k : ZMod n) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_range] at hk₁ hk₂
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hk₁, ZMod.val_natCast_of_lt hk₂] at this)
    (fun m _ ↦ ⟨m.val, Finset.mem_range.mpr (ZMod.val_lt m), ZMod.natCast_zmod_val m⟩)
    (fun _ _ ↦ rfl)

private lemma sum_zmod_two_mul_half_split (n : ℕ) [NeZero n] (f : ZMod (2 * n) → ℝ) :
    ∑ m : ZMod (2 * n), f m =
      (∑ k ∈ Finset.range n, f (k : ZMod (2 * n))) +
        ∑ k ∈ Finset.range n, f ((n + k : ℕ) : ZMod (2 * n)) := by
  rw [sum_zmod_eq_range]
  have hsplit : ∑ k ∈ Finset.range (2 * n), f (k : ZMod (2 * n)) =
      ∑ k ∈ Finset.range (n + n), f (k : ZMod (2 * n)) :=
    Finset.sum_congr (congrArg Finset.range (two_mul n)) (fun _ _ ↦ rfl)
  rw [hsplit, Finset.sum_range_add]

private lemma sum_Ico_reflect {n a : ℕ} (ha : a ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico (n - a) n, f k = ∑ k ∈ Finset.Ico 1 (a + 1), f (n - k) :=
  Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
    (fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      exact ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [show n - (n - k) = k by omega])

private lemma sum_Ico_one_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 n, f k =
      (∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1), (f k + f (n - k))) + f (n / 2) := by
  obtain ⟨d, hd⟩ := heven
  have hm : (n - 1) / 2 + 1 = d := by omega
  have hhalf : n / 2 = d := by omega
  rw [hm, hhalf]
  have hsplit1 := (Finset.sum_Ico_consecutive f (by omega : 1 ≤ d) (by omega : d ≤ n)).symm
  have hsplit2 := Finset.sum_eq_sum_Ico_succ_bot (by omega : d < n) f
  have hbij : ∑ k ∈ Finset.Ico (d + 1) n, f k = ∑ k ∈ Finset.Ico 1 d, f (n - k) := by
    simpa [show n - (d - 1) = d + 1 by omega, show (d - 1) + 1 = d by omega] using
      sum_Ico_reflect (n := n) (a := d - 1) (by omega) f
  calc ∑ k ∈ Finset.Ico 1 n, f k
      = ∑ k ∈ Finset.Ico 1 d, f k + (f d + ∑ k ∈ Finset.Ico 1 d, f (n - k)) := by
        rw [hsplit1, hsplit2, hbij]
    _ = (∑ k ∈ Finset.Ico 1 d, f k + ∑ k ∈ Finset.Ico 1 d, f (n - k)) + f d := by ring
    _ = (∑ k ∈ Finset.Ico 1 d, (f k + f (n - k))) + f d := by rw [← Finset.sum_add_distrib]

private lemma sum_Ico_one_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico 1 n, f k =
      ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1), (f k + f (n - k)) := by
  obtain ⟨m, hm⟩ := hodd
  have hm_eq : (n - 1) / 2 + 1 = m + 1 := by omega
  rw [hm_eq]
  have hsplit := (Finset.sum_Ico_consecutive f (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n)).symm
  have hbij : ∑ k ∈ Finset.Ico (m + 1) n, f k = ∑ k ∈ Finset.Ico 1 (m + 1), f (n - k) := by
    simpa [show n - m = m + 1 by omega] using sum_Ico_reflect (n := n) (a := m) (by omega) f
  rw [hsplit, hbij, ← Finset.sum_add_distrib]

private lemma zmod_nat_sub_eq_neg {N : ℕ} (k : ℕ) (hk : k ≤ N) :
    ((N - k : ℕ) : ZMod N) = -(k : ZMod N) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

private lemma twiddle_term_nat_sub (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) (k : ℕ) (hk : k ≤ n) :
    let w : ℕ → ℂ := fun m ↦ twiddle n (m : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (m : ZMod n)
    ‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) + w (n - k)‖ ^ 2 =
      ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 ∧
    ‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) - w (n - k)‖ ^ 2 =
      ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 := by
  intro w
  have ha_sub : 𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) =
      star (𝓕 (Complex.ofReal ∘ a) (k : ZMod n)) := by
    have hs := congrArg star (star_dft_ofReal_neg n a (k : ZMod n))
    rw [star_star] at hs
    rw [zmod_nat_sub_eq_neg k hk, hs]
  have hb_sub : 𝓕 (Complex.ofReal ∘ b) ((n - k : ℕ) : ZMod n) =
      star (𝓕 (Complex.ofReal ∘ b) (k : ZMod n)) := by
    have hs := congrArg star (star_dft_ofReal_neg n b (k : ZMod n))
    rw [star_star] at hs
    rw [zmod_nat_sub_eq_neg k hk, hs]
  have hw_sub : w (n - k) = - star (w k) := by
    dsimp [w]
    rw [twiddle_nat_sub n hk, hb_sub, Complex.star_def, map_mul]
    simp only [neg_mul]
  have h1 : 𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) + w (n - k) =
      star (𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k) := by
    rw [ha_sub, hw_sub, star_sub]; ring
  have h2 : 𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) - w (n - k) =
      star (𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k) := by
    rw [ha_sub, hw_sub, star_add]; ring
  exact ⟨by rw [h1, norm_star], by rw [h2, norm_star]⟩

private lemma two_mul_gamma2n_paired_term {n : ℕ} [NeZero n]
    {γ2n : ZMod (2 * n) → ℝ} (hγ2n_even : ∀ m, γ2n (-m) = γ2n m)
    (a b : ZMod n → ℝ) (k : ℕ) (hk : k ≤ n) :
    let w : ℕ → ℂ := fun m ↦ twiddle n (m : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (m : ZMod n)
    let term : ℕ → ℝ := fun m ↦
      γ2n (m : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (m : ZMod n) + w m‖ ^ 2 +
        γ2n ((n + m : ℕ) : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (m : ZMod n) - w m‖ ^ 2
    term k + term (n - k) =
      4 * γ2n (k : ZMod (2 * n)) *
          (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
            ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) +
        2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
          ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 := by
  intro w term
  have hg1 : γ2n ((n + k : ℕ) : ZMod (2 * n)) = γ2n ((n - k : ℕ) : ZMod (2 * n)) := by
    have heq : ((n + k : ℕ) : ZMod (2 * n)) = -((n - k : ℕ) : ZMod (2 * n)) := by
      have h0 : ((n + k : ℕ) : ZMod (2 * n)) + ((n - k : ℕ) : ZMod (2 * n)) = 0 := by
        rw [← Nat.cast_add, show (n + k) + (n - k) = 2 * n by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    rw [heq, hγ2n_even]
  have hg2 : γ2n ((n + (n - k) : ℕ) : ZMod (2 * n)) = γ2n (k : ZMod (2 * n)) := by
    have heq : ((n + (n - k) : ℕ) : ZMod (2 * n)) = -(k : ZMod (2 * n)) := by
      have h0 : ((n + (n - k) : ℕ) : ZMod (2 * n)) + (k : ZMod (2 * n)) = 0 := by
        rw [← Nat.cast_add, show (n + (n - k)) + k = 2 * n by omega, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left h0
    rw [heq, hγ2n_even]
  obtain ⟨hnorm1, hnorm2⟩ := twiddle_term_nat_sub n a b k hk
  have hpara :
      ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
        ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 =
      2 * (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 + ‖w k‖ ^ 2) := by
    simpa [sq] using parallelogram_law_with_norm ℝ (𝓕 (Complex.ofReal ∘ a) (k : ZMod n)) (w k)
  have hw_norm : ‖w k‖ = ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ := by
    dsimp [w]; rw [norm_mul, norm_twiddle, one_mul]
  dsimp only [term]
  rw [hg1, hg2, hnorm1, hnorm2]
  calc
    (γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
        γ2n ((n - k : ℕ) : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2) +
      (γ2n ((n - k : ℕ) : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 +
        γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2)
      = 2 * γ2n (k : ZMod (2 * n)) *
          (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
            ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2) +
        2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
          ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 := by ring
    _ = 4 * γ2n (k : ZMod (2 * n)) *
          (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
            ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) +
        2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
          ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2 := by rw [hpara, hw_norm]; ring

private lemma two_mul_gamma2n_half_term {n : ℕ} [NeZero n] (heven : Even n)
    {γ2n : ZMod (2 * n) → ℝ} (hγ2n_even : ∀ m, γ2n (-m) = γ2n m) (a b : ZMod n → ℝ) :
    let d := n / 2
    let w := twiddle n (d : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (d : ZMod n)
    γ2n (d : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n) + w‖ ^ 2 +
        γ2n ((n + d : ℕ) : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n) - w‖ ^ 2 =
      2 * γ2n (d : ZMod (2 * n)) *
        (‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n)‖ ^ 2 +
          ‖𝓕 (Complex.ofReal ∘ b) (d : ZMod n)‖ ^ 2) := by
  intro d w
  have hneg : ((n + d : ℕ) : ZMod (2 * n)) = -(d : ZMod (2 * n)) := by
    have h0 : ((n + d : ℕ) : ZMod (2 * n)) + (d : ZMod (2 * n)) = 0 := by
      rw [← Nat.cast_add, show (n + d) + d = 2 * n by obtain ⟨m, hm⟩ := heven; dsimp [d]; omega,
        ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left h0
  have hpara :
      ‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n) + w‖ ^ 2 +
        ‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n) - w‖ ^ 2 =
      2 * (‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n)‖ ^ 2 + ‖w‖ ^ 2) := by
    simpa [sq] using parallelogram_law_with_norm ℝ (𝓕 (Complex.ofReal ∘ a) (d : ZMod n)) w
  have hw_norm : ‖w‖ = ‖𝓕 (Complex.ofReal ∘ b) (d : ZMod n)‖ := by
    dsimp [w]; rw [norm_mul, norm_twiddle, one_mul]
  rw [hneg, hγ2n_even, ← mul_add, hpara, hw_norm]
  ring

private lemma dft_diff_zero_sq (n : ℕ) [NeZero n] (a b : ZMod n → ℝ) :
    ‖𝓕 (Complex.ofReal ∘ a) 0 - 𝓕 (Complex.ofReal ∘ b) 0‖ ^ 2 =
      ((∑ j : ZMod n, a j) - ∑ j : ZMod n, b j) ^ 2 := by
  rw [dft_ofReal_zero, dft_ofReal_zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

private noncomputable def pairedFreqSum {n : ℕ} [NeZero n] (γn : ZMod n → ℝ)
    (γ2n : ZMod (2 * n) → ℝ) (a b : ZMod n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
    (4 * (γ2n (k : ZMod (2 * n)) - γn (k : ZMod n)) *
        (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
          ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) +
      2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
        ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) -
          twiddle n (k : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2)

private noncomputable def normDiffSqSum {n : ℕ} [NeZero n] (a b : ZMod n → ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
    (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ - ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖) ^ 2

private lemma two_mul_dirichlet_interleave_Ico {n : ℕ} [NeZero n]
    {γ2n : ZMod (2 * n) → ℝ} (hγ2n_0 : γ2n 0 = 0) (a b : ZMod n → ℝ) :
    let lam := interleaveVec n a b
    let w : ℕ → ℂ := fun m ↦ twiddle n (m : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (m : ZMod n)
    2 * (lam ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ lam)) =
      (2 * (n : ℝ) ^ 2)⁻¹ *
        (γ2n (n : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) 0 - 𝓕 (Complex.ofReal ∘ b) 0‖ ^ 2 +
          ∑ k ∈ Finset.Ico 1 n,
            (γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
              γ2n ((n + k : ℕ) : ZMod (2 * n)) *
                ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2)) := by
  intro lam w
  rw [← dotProduct_dirichletMatrixReal_eq, dirichletQuad_eq_dft]
  have hcoef : 2 * ((2 * n : ℕ) : ℝ)⁻¹ ^ 2 = (2 * (n : ℝ) ^ 2)⁻¹ := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    push_cast; field_simp [hn0]
  rw [← mul_assoc, hcoef]
  congr 1
  rw [sum_zmod_two_mul_half_split]
  have hpair_sum :
      (∑ k ∈ Finset.range n,
          γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ lam) (k : ZMod (2 * n))‖ ^ 2) +
        (∑ k ∈ Finset.range n,
          γ2n ((n + k : ℕ) : ZMod (2 * n)) *
            ‖𝓕 (Complex.ofReal ∘ lam) ((n + k : ℕ) : ZMod (2 * n))‖ ^ 2) =
      ∑ k ∈ Finset.range n,
        (γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
          γ2n ((n + k : ℕ) : ZMod (2 * n)) *
            ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dft_interleaveVec_lo, dft_interleaveVec_hi]
  rw [hpair_sum, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos n)]
  simp [w, hγ2n_0]

private lemma sum_n_dirichlet_Ico {n : ℕ} [NeZero n] {γn : ZMod n → ℝ} (hγn_0 : γn 0 = 0)
    (a b : ZMod n → ℝ) :
    a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a) + b ⬝ᵥ (dirichletMatrixReal γn *ᵥ b) =
      (2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.Ico 1 n,
          2 * γn (k : ZMod n) *
            (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
              ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) := by
  rw [← dotProduct_dirichletMatrixReal_eq, ← dotProduct_dirichletMatrixReal_eq,
    dirichletQuad_eq_dft, dirichletQuad_eq_dft, ← mul_add, ← Finset.sum_add_distrib]
  have hsum :
      ∑ k : ZMod n, (γn k * ‖𝓕 (Complex.ofReal ∘ a) k‖ ^ 2 +
          γn k * ‖𝓕 (Complex.ofReal ∘ b) k‖ ^ 2) =
        ∑ k ∈ Finset.range n, γn (k : ZMod n) *
          (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
            ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) := by
    rw [sum_zmod_eq_range]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos n)]
  have h0 :
      γn ((0 : ℕ) : ZMod n) *
          (‖𝓕 (Complex.ofReal ∘ a) ((0 : ℕ) : ZMod n)‖ ^ 2 +
            ‖𝓕 (Complex.ofReal ∘ b) ((0 : ℕ) : ZMod n)‖ ^ 2) = 0 := by
    simp [hγn_0]
  rw [h0, zero_add, Finset.mul_sum, Finset.mul_sum]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hn0]

private lemma dirichlet_paired_Ico_sub {n : ℕ} [NeZero n]
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hγn_even : ∀ k, γn (-k) = γn k) (hγ2n_even : ∀ m, γ2n (-m) = γ2n m)
    (a b : ZMod n → ℝ) :
    let w : ℕ → ℂ := fun m ↦ twiddle n (m : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (m : ZMod n)
    (∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
        ((γ2n (k : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) + w k‖ ^ 2 +
            γ2n ((n + k : ℕ) : ZMod (2 * n)) *
              ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w k‖ ^ 2) +
          (γ2n ((n - k : ℕ) : ZMod (2 * n)) *
              ‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) + w (n - k)‖ ^ 2 +
            γ2n ((n + (n - k) : ℕ) : ZMod (2 * n)) *
              ‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n) - w (n - k)‖ ^ 2))) -
      ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
        (2 * γn (k : ZMod n) *
            (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
              ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) +
          2 * γn ((n - k : ℕ) : ZMod n) *
            (‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n)‖ ^ 2 +
              ‖𝓕 (Complex.ofReal ∘ b) ((n - k : ℕ) : ZMod n)‖ ^ 2)) =
      pairedFreqSum γn γ2n a b := by
  intro w
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hkn : k ≤ n := by omega
  have hpair_k := two_mul_gamma2n_paired_term hγ2n_even a b k hkn
  dsimp only at hpair_k
  rw [hpair_k, zmod_nat_sub_eq_neg k hkn, hγn_even, norm_dft_ofReal_neg, norm_dft_ofReal_neg]
  ring

private lemma dirichlet_diff_even {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ} (hpair : HasGammaPairCond γn γ2n)
    (a b : ZMod n → ℝ) :
    2 * (interleaveVec n a b ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ interleaveVec n a b)) -
        (a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a) + b ⬝ᵥ (dirichletMatrixReal γn *ᵥ b)) =
      (2 * (n : ℝ) ^ 2)⁻¹ *
        (γ2n (n : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) 0 - 𝓕 (Complex.ofReal ∘ b) 0‖ ^ 2 +
          (2 * γ2n ((n / 2 : ℕ) : ZMod (2 * n)) - 2 * γn ((n / 2 : ℕ) : ZMod n)) *
            (‖𝓕 (Complex.ofReal ∘ a) ((n / 2 : ℕ) : ZMod n)‖ ^ 2 +
              ‖𝓕 (Complex.ofReal ∘ b) ((n / 2 : ℕ) : ZMod n)‖ ^ 2) +
          pairedFreqSum γn γ2n a b) := by
  obtain ⟨hγn_0, hγ2n_0, hγn_even, hγ2n_even, _, _⟩ := (hasGammaPairCond_iff γn γ2n).1 hpair
  rw [two_mul_dirichlet_interleave_Ico hγ2n_0 a b, sum_n_dirichlet_Ico hγn_0 a b, ← mul_sub]
  congr 1
  rw [sum_Ico_one_even hn heven, sum_Ico_one_even hn heven]
  have hhalf := two_mul_gamma2n_half_term heven hγ2n_even a b
  dsimp only at hhalf
  rw [hhalf]
  linarith [dirichlet_paired_Ico_sub hγn_even hγ2n_even a b]

private lemma dirichlet_diff_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ} (hpair : HasGammaPairCond γn γ2n)
    (a b : ZMod n → ℝ) :
    2 * (interleaveVec n a b ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ interleaveVec n a b)) -
        (a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a) + b ⬝ᵥ (dirichletMatrixReal γn *ᵥ b)) =
      (2 * (n : ℝ) ^ 2)⁻¹ *
        (γ2n (n : ZMod (2 * n)) * ‖𝓕 (Complex.ofReal ∘ a) 0 - 𝓕 (Complex.ofReal ∘ b) 0‖ ^ 2 +
          pairedFreqSum γn γ2n a b) := by
  obtain ⟨hγn_0, hγ2n_0, hγn_even, hγ2n_even, _, _⟩ := (hasGammaPairCond_iff γn γ2n).1 hpair
  rw [two_mul_dirichlet_interleave_Ico hγ2n_0 a b, sum_n_dirichlet_Ico hγn_0 a b, ← mul_sub]
  congr 1
  rw [sum_Ico_one_odd hn hodd, sum_Ico_one_odd hn hodd]
  linarith [dirichlet_paired_Ico_sub hγn_even hγ2n_even a b]

private lemma sqrt_diff_sq_le_of_split {m : ℕ} {x0 y0 : ℝ} (hx0 : 0 ≤ x0) (hy0 : 0 ≤ y0)
    (f g : ℕ → ℝ) :
    let S := x0 + ∑ k ∈ Finset.Ico 1 (m + 1), 2 * f k ^ 2
    let T := y0 + ∑ k ∈ Finset.Ico 1 (m + 1), 2 * g k ^ 2
    (Real.sqrt S - Real.sqrt T) ^ 2 ≤
      x0 + y0 - 2 * Real.sqrt (x0 * y0) +
        2 * ∑ k ∈ Finset.Ico 1 (m + 1), (f k - g k) ^ 2 := by
  intro S T
  let s : Finset ℕ := insert 0 (Finset.Ico 1 (m + 1))
  let u : ℕ → ℝ := fun k ↦ if k = 0 then Real.sqrt x0 else Real.sqrt 2 * f k
  let v : ℕ → ℝ := fun k ↦ if k = 0 then Real.sqrt y0 else Real.sqrt 2 * g k
  have h0mem : 0 ∉ Finset.Ico 1 (m + 1) := by simp
  have hS : ∑ k ∈ s, u k ^ 2 = S := by
    rw [Finset.sum_insert h0mem]
    have h0 : u 0 ^ 2 = x0 := by simp [u, Real.sq_sqrt hx0]
    have hrest : ∑ k ∈ Finset.Ico 1 (m + 1), u k ^ 2 =
        ∑ k ∈ Finset.Ico 1 (m + 1), 2 * f k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      dsimp [u]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h0, hrest]
  have hT : ∑ k ∈ s, v k ^ 2 = T := by
    rw [Finset.sum_insert h0mem]
    have h0 : v 0 ^ 2 = y0 := by simp [v, Real.sq_sqrt hy0]
    have hrest : ∑ k ∈ Finset.Ico 1 (m + 1), v k ^ 2 =
        ∑ k ∈ Finset.Ico 1 (m + 1), 2 * g k ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      dsimp [v]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h0, hrest]
  have hdot : ∑ k ∈ s, u k * v k =
      Real.sqrt (x0 * y0) + ∑ k ∈ Finset.Ico 1 (m + 1), 2 * (f k * g k) := by
    rw [Finset.sum_insert h0mem]
    have h0 : u 0 * v 0 = Real.sqrt (x0 * y0) := by simp [u, v, Real.sqrt_mul hx0]
    have hrest : ∑ k ∈ Finset.Ico 1 (m + 1), u k * v k =
        ∑ k ∈ Finset.Ico 1 (m + 1), 2 * (f k * g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hk0 : k ≠ 0 := by omega
      dsimp [u, v]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
      calc (Real.sqrt 2 * f k) * (Real.sqrt 2 * g k)
          = (Real.sqrt 2) ^ 2 * (f k * g k) := by ring
        _ = 2 * (f k * g k) := by rw [Real.sq_sqrt (by norm_num)]
    rw [h0, hrest]
  have hcs_sq : (∑ k ∈ s, u k * v k) ^ 2 ≤ S * T := by
    rw [← hS, ← hT]
    exact Finset.sum_mul_sq_le_sq_mul_sq s u v
  have hS_nn : 0 ≤ S :=
    add_nonneg hx0 (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
  have hT_nn : 0 ≤ T :=
    add_nonneg hy0 (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
  have hcs : ∑ k ∈ s, u k * v k ≤ Real.sqrt S * Real.sqrt T := by
    rw [← Real.sqrt_mul hS_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hdiff : (Real.sqrt S - Real.sqrt T) ^ 2 = S + T - 2 * (Real.sqrt S * Real.sqrt T) := by
    calc (Real.sqrt S - Real.sqrt T) ^ 2
        = (Real.sqrt S) ^ 2 + (Real.sqrt T) ^ 2 - 2 * (Real.sqrt S * Real.sqrt T) := by ring
      _ = S + T - 2 * (Real.sqrt S * Real.sqrt T) := by
          rw [Real.sq_sqrt hS_nn, Real.sq_sqrt hT_nn]
  have hrhs : S + T - 2 * (∑ k ∈ s, u k * v k) =
      x0 + y0 - 2 * Real.sqrt (x0 * y0) +
        2 * ∑ k ∈ Finset.Ico 1 (m + 1), (f k - g k) ^ 2 := by
    rw [hdot]
    dsimp [S, T]
    have hfg : 2 * ∑ k ∈ Finset.Ico 1 (m + 1), (f k - g k) ^ 2 =
        ∑ k ∈ Finset.Ico 1 (m + 1), 2 * f k ^ 2 +
          ∑ k ∈ Finset.Ico 1 (m + 1), 2 * g k ^ 2 -
          2 * ∑ k ∈ Finset.Ico 1 (m + 1), 2 * (f k * g k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hfg]
  linarith

private lemma parseval_split_aux {n : ℕ} [NeZero n] (a : ZMod n → ℝ) :
    (n : ℝ) * ∑ j : ZMod n, a j ^ 2 =
      ‖𝓕 (Complex.ofReal ∘ a) 0‖ ^ 2 +
        ∑ k ∈ Finset.Ico 1 n, ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 := by
  rw [sum_sq_eq_inv_mul_sum_norm_dft_sq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul, sum_zmod_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos n)]
  simp only [Nat.cast_zero]

private lemma parseval_even_split {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n)
    (a : ZMod n → ℝ) :
    (n : ℝ) * ∑ j : ZMod n, a j ^ 2 =
      (‖𝓕 (Complex.ofReal ∘ a) 0‖ ^ 2 + ‖𝓕 (Complex.ofReal ∘ a) ((n / 2 : ℕ) : ZMod n)‖ ^ 2) +
        ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
          2 * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 := by
  rw [parseval_split_aux, sum_Ico_one_even hn heven]
  have hIco :
      ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
        (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
          ‖𝓕 (Complex.ofReal ∘ a) ((n - k : ℕ) : ZMod n)‖ ^ 2) =
      ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1), 2 * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [zmod_nat_sub_eq_neg k (by omega), norm_dft_ofReal_neg]; ring
  rw [hIco]; ring

private lemma parseval_odd_split {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (a : ZMod n → ℝ) :
    (n : ℝ) * ∑ j : ZMod n, a j ^ 2 =
      ‖𝓕 (Complex.ofReal ∘ a) 0‖ ^ 2 +
        ∑ k ∈ Finset.Ico 1 ((n - 1) / 2 + 1),
          2 * ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 := by
  rw [parseval_split_aux, sum_Ico_one_odd hn hodd]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  rw [zmod_nat_sub_eq_neg k (by omega), norm_dft_ofReal_neg]
  ring

private lemma quad_ineq_even_of_pos (c2 c0 : ℝ)
    (hquad : ∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
      0 ≤ c2 * (ra + rb * x ^ 2) + c0 * (1 - x) ^ 2 - (1 + x ^ 2) +
        2 * x * Real.sqrt ((1 + ra) * (1 + rb)))
    {A0 B0 Ad Bd : ℝ} (hA0 : 0 < A0) (hB0 : 0 ≤ B0) (hAd0 : 0 ≤ Ad) (hAd : Ad ≤ A0)
    (hBd0 : 0 ≤ Bd) (hBd : Bd ≤ B0) :
    0 ≤ c2 * (Ad ^ 2 + Bd ^ 2) + c0 * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) +
      2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) := by
  let x : ℝ := B0 / A0
  let ra : ℝ := (Ad / A0) ^ 2
  let rb : ℝ := if B0 = 0 then 0 else (Bd / B0) ^ 2
  have hx0 : 0 ≤ x := div_nonneg hB0 hA0.le
  have hra0 : 0 ≤ ra := sq_nonneg _
  have hra1 : ra ≤ 1 := by
    have h1 : 0 ≤ Ad / A0 := div_nonneg hAd0 hA0.le
    have h2 : Ad / A0 ≤ 1 := (div_le_one hA0).2 hAd
    dsimp [ra]; nlinarith
  have hrb0 : 0 ≤ rb := by dsimp [rb]; split_ifs <;> positivity
  have hrb1 : rb ≤ 1 := by
    dsimp [rb]
    split_ifs with hB
    · norm_num
    · have hBpos : 0 < B0 := lt_of_le_of_ne hB0 (Ne.symm hB)
      have h1 : 0 ≤ Bd / B0 := div_nonneg hBd0 hB0
      have h2 : Bd / B0 ≤ 1 := (div_le_one hBpos).2 hBd
      nlinarith
  have hAd_eq : Ad ^ 2 = ra * A0 ^ 2 := by dsimp [ra]; field_simp [hA0.ne']
  have hBd_eq : Bd ^ 2 = rb * B0 ^ 2 := by
    dsimp [rb]
    split_ifs with hB
    · subst hB; have : Bd = 0 := le_antisymm hBd hBd0; simp [this]
    · field_simp [hB]
  have hB0_eq : B0 = x * A0 := by dsimp [x]; field_simp [hA0.ne']
  have hsqrt : Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) =
      A0 ^ 2 * (x * Real.sqrt ((1 + ra) * (1 + rb))) := by
    have hprod : (A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2) =
        (A0 ^ 2 * x) ^ 2 * ((1 + ra) * (1 + rb)) := by
      rw [hAd_eq, hBd_eq, hB0_eq]; ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (sq_nonneg _) hx0)]
    ring
  have hscale :
      c2 * (Ad ^ 2 + Bd ^ 2) + c0 * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) +
        2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) =
      A0 ^ 2 * (c2 * (ra + rb * x ^ 2) + c0 * (1 - x) ^ 2 - (1 + x ^ 2) +
        2 * x * Real.sqrt ((1 + ra) * (1 + rb))) := by
    rw [hsqrt, hAd_eq, hBd_eq, hB0_eq]; ring
  rw [hscale]
  exact mul_nonneg (sq_nonneg _) (hquad x ra rb hx0 hra0 hra1 hrb0 hrb1)

private lemma quad_ineq_even_homogeneous (c2 c0 : ℝ)
    (hquad : ∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
      0 ≤ c2 * (ra + rb * x ^ 2) + c0 * (1 - x) ^ 2 - (1 + x ^ 2) +
        2 * x * Real.sqrt ((1 + ra) * (1 + rb)))
    {A0 B0 Ad Bd : ℝ} (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) (hAd0 : 0 ≤ Ad) (hAd : Ad ≤ A0)
    (hBd0 : 0 ≤ Bd) (hBd : Bd ≤ B0) :
    0 ≤ c2 * (Ad ^ 2 + Bd ^ 2) + c0 * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) +
      2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) := by
  rcases eq_or_lt_of_le hA0 with rfl | hA0_pos
  · rcases eq_or_lt_of_le hB0 with rfl | hB0_pos
    · have : Ad = 0 := le_antisymm hAd hAd0
      have : Bd = 0 := le_antisymm hBd hBd0
      simp_all
    · have hswap := quad_ineq_even_of_pos c2 c0 hquad hB0_pos hA0 hBd0 hBd hAd0 hAd
      have heq :
          c2 * (Bd ^ 2 + Ad ^ 2) + c0 * (B0 - 0) ^ 2 - (B0 ^ 2 + 0 ^ 2) +
            2 * Real.sqrt ((B0 ^ 2 + Bd ^ 2) * (0 ^ 2 + Ad ^ 2)) =
          c2 * (Ad ^ 2 + Bd ^ 2) + c0 * (0 - B0) ^ 2 - (0 ^ 2 + B0 ^ 2) +
            2 * Real.sqrt ((0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) := by
        rw [mul_comm (B0 ^ 2 + Bd ^ 2) (0 ^ 2 + Ad ^ 2)]
        ring
      rwa [heq] at hswap
  · exact quad_ineq_even_of_pos c2 c0 hquad hA0_pos hB0 hAd0 hAd hBd0 hBd

private lemma quad_ineq_odd_homogeneous (c0 : ℝ)
    (hquad : ∀ x : ℝ, 0 ≤ x → 0 ≤ c0 * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x)
    {A0 B0 : ℝ} (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) :
    0 ≤ c0 * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) + 2 * A0 * B0 := by
  rcases eq_or_lt_of_le hA0 with rfl | hA0_pos
  · rcases eq_or_lt_of_le hB0 with rfl | hB0_pos
    · simp
    · have heq : c0 * (0 - B0) ^ 2 - (0 ^ 2 + B0 ^ 2) + 2 * 0 * B0 =
          B0 ^ 2 * (c0 * (1 - 0) ^ 2 - (1 + 0 ^ 2) + 2 * 0) := by ring
      rw [heq]
      exact mul_nonneg (sq_nonneg _) (hquad 0 le_rfl)
  · let x : ℝ := B0 / A0
    have hx0 : 0 ≤ x := div_nonneg hB0 hA0_pos.le
    have hB0_eq : B0 = x * A0 := by dsimp [x]; field_simp [hA0_pos.ne']
    have heq : c0 * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) + 2 * A0 * B0 =
        A0 ^ 2 * (c0 * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x) := by
      rw [hB0_eq]; ring
    rw [heq]
    exact mul_nonneg (sq_nonneg _) (hquad x hx0)

private lemma ico_remainder_nonneg {n : ℕ} [NeZero n]
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ} (hpair : HasGammaPairCond γn γ2n)
    (a b : ZMod n → ℝ) :
    0 ≤ pairedFreqSum γn γ2n a b - 2 * normDiffSqSum a b := by
  obtain ⟨_, _, _, _, hle, hgap⟩ := (hasGammaPairCond_iff γn γ2n).1 hpair
  rw [pairedFreqSum, normDiffSqSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hkm : k ≤ (n - 1) / 2 := by omega
  have hdiff1 : 0 ≤ γ2n (k : ZMod (2 * n)) - γn (k : ZMod n) := sub_nonneg.2 (hle k hk.1 hkm)
  have hdiff2 : 0 ≤ γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n)) - 1 := hgap k hkm
  let w := twiddle n (k : ZMod (2 * n)) * 𝓕 (Complex.ofReal ∘ b) (k : ZMod n)
  have hnorm_sub :
      (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ - ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖) ^ 2 ≤
        ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w‖ ^ 2 := by
    have hw_norm : ‖w‖ = ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ := by
      dsimp [w]; rw [norm_mul, norm_twiddle, one_mul]
    rw [← hw_norm, ← sq_abs (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ - ‖w‖)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_norm_sub_norm_le (𝓕 (Complex.ofReal ∘ a) (k : ZMod n)) w) 2
  have hterm1 :
      0 ≤ 4 * (γ2n (k : ZMod (2 * n)) - γn (k : ZMod n)) *
        (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ ^ 2 +
          ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖ ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hdiff1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hterm2 :
      2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
        (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ - ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖) ^ 2 ≤
      2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n))) *
        ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n) - w‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_sub (mul_nonneg (by norm_num) (by linarith))
  have hterm3 :
      0 ≤ 2 * (γ2n ((n - k : ℕ) : ZMod (2 * n)) - γ2n (k : ZMod (2 * n)) - 1) *
        (‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖ - ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hdiff2) (sq_nonneg _)
  change 0 ≤ _ - _
  linarith

private lemma sqrt_diff_scaled {n : ℕ} [NeZero n] (a b : ZMod n → ℝ) :
    (2 * (n : ℝ))⁻¹ *
        (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 =
      (2 * (n : ℝ) ^ 2)⁻¹ *
        (Real.sqrt ((n : ℝ) * ∑ j : ZMod n, a j ^ 2) -
          Real.sqrt ((n : ℝ) * ∑ j : ZMod n, b j ^ 2)) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
  have hsq : (Real.sqrt (n : ℝ) * Real.sqrt (∑ j : ZMod n, a j ^ 2) -
        Real.sqrt (n : ℝ) * Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 =
      (n : ℝ) * (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 := by
    calc (Real.sqrt (n : ℝ) * Real.sqrt (∑ j : ZMod n, a j ^ 2) -
          Real.sqrt (n : ℝ) * Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2
        = (Real.sqrt (n : ℝ)) ^ 2 *
            (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 := by
          ring
      _ = (n : ℝ) *
            (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt hn_pos.le]
  rw [hsq]
  field_simp [hn_pos.ne']

/-- Comparison of Dirichlet forms between `n` and `2n`
(`\label{Prop: Compare Dirichlet form for n and 2n}`) for an interleaved vector
`lam = interleaveVec n a b` with `0 ≤ a` and `0 ≤ b`. -/
theorem compare_dirichletForm_interleave {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hpair : HasGammaPairCond γn γ2n) (hquad : HasQuadComparisonIneq n γn γ2n)
    {a b : ZMod n → ℝ} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    a ⬝ᵥ (dirichletMatrixReal γn *ᵥ a) + b ⬝ᵥ (dirichletMatrixReal γn *ᵥ b) +
        (2 * (n : ℝ))⁻¹ *
          (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 ≤
      2 * (interleaveVec n a b ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ interleaveVec n a b)) := by
  have hcoef_nn : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹ := by positivity
  let A0 : ℝ := ∑ j : ZMod n, a j
  let B0 : ℝ := ∑ j : ZMod n, b j
  have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun j _ ↦ ha j
  have hB0_nn : 0 ≤ B0 := Finset.sum_nonneg fun j _ ↦ hb j
  have ha0_norm : ‖𝓕 (Complex.ofReal ∘ a) 0‖ = A0 := norm_dft_ofReal_zero ha
  have hb0_norm : ‖𝓕 (Complex.ofReal ∘ b) 0‖ = B0 := norm_dft_ofReal_zero hb
  have hdiff0 := dft_diff_zero_sq n a b
  have hrem := ico_remainder_nonneg hpair a b
  rw [← sub_nonneg, sub_add_eq_sub_sub]
  by_cases heven : Even n
  · let d : ℕ := n / 2
    let Ad : ℝ := ‖𝓕 (Complex.ofReal ∘ a) (d : ZMod n)‖
    let Bd : ℝ := ‖𝓕 (Complex.ofReal ∘ b) (d : ZMod n)‖
    have hAd_le : Ad ≤ A0 := by
      simpa [Ad, A0, dft_ofReal_zero] using norm_dft_ofReal_le ha (d : ZMod n)
    have hBd_le : Bd ≤ B0 := by
      simpa [Bd, B0, dft_ofReal_zero] using norm_dft_ofReal_le hb (d : ZMod n)
    have hquad_even :
        ∀ x ra rb : ℝ, 0 ≤ x → 0 ≤ ra → ra ≤ 1 → 0 ≤ rb → rb ≤ 1 →
          0 ≤ (2 * γ2n (d : ZMod (2 * n)) - 2 * γn (d : ZMod n) - 1) * (ra + rb * x ^ 2) +
            γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) +
            2 * x * Real.sqrt ((1 + ra) * (1 + rb)) := fun x ra rb hx0 hra0 hra1 hrb0 hrb1 ↦ by
      simpa [heven, d] using
        (hasQuadComparisonIneq_iff n γn γ2n).1 hquad x ra rb hx0 hra0 hra1 hrb0 hrb1
    have hlow := quad_ineq_even_homogeneous
      (2 * γ2n (d : ZMod (2 * n)) - 2 * γn (d : ZMod n) - 1) (γ2n (n : ZMod (2 * n)))
      hquad_even hA0_nn hB0_nn (norm_nonneg _) hAd_le (norm_nonneg _) hBd_le
    have hcs := sqrt_diff_sq_le_of_split
      (m := (n - 1) / 2)
      (x0 := A0 ^ 2 + Ad ^ 2) (y0 := B0 ^ 2 + Bd ^ 2)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k ↦ ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖)
      (fun k ↦ ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖)
    have hparseval_a := parseval_even_split hn heven a
    have hparseval_b := parseval_even_split hn heven b
    rw [ha0_norm] at hparseval_a
    rw [hb0_norm] at hparseval_b
    have hnorm_le :
        (2 * (n : ℝ))⁻¹ *
            (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 ≤
          (2 * (n : ℝ) ^ 2)⁻¹ *
            (A0 ^ 2 + Ad ^ 2 + B0 ^ 2 + Bd ^ 2 -
              2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) +
              2 * normDiffSqSum a b) := by
      rw [sqrt_diff_scaled, hparseval_a, hparseval_b]
      exact mul_le_mul_of_nonneg_left (by simpa [add_assoc, normDiffSqSum] using hcs) hcoef_nn
    rw [dirichlet_diff_even hn heven hpair a b, hdiff0]
    have hid :
        (2 * (n : ℝ) ^ 2)⁻¹ *
          ((2 * γ2n (d : ZMod (2 * n)) - 2 * γn (d : ZMod n) - 1) * (Ad ^ 2 + Bd ^ 2) +
            γ2n (n : ZMod (2 * n)) * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) +
            2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) +
            (pairedFreqSum γn γ2n a b - 2 * normDiffSqSum a b)) =
        (2 * (n : ℝ) ^ 2)⁻¹ *
          (γ2n (n : ZMod (2 * n)) * (A0 - B0) ^ 2 +
            (2 * γ2n (d : ZMod (2 * n)) - 2 * γn (d : ZMod n)) * (Ad ^ 2 + Bd ^ 2) +
            pairedFreqSum γn γ2n a b) -
          (2 * (n : ℝ) ^ 2)⁻¹ *
            (A0 ^ 2 + Ad ^ 2 + B0 ^ 2 + Bd ^ 2 -
              2 * Real.sqrt ((A0 ^ 2 + Ad ^ 2) * (B0 ^ 2 + Bd ^ 2)) +
              2 * normDiffSqSum a b) := by
      ring
    have hnn := mul_nonneg hcoef_nn (add_nonneg hlow hrem)
    rw [hid] at hnn
    linarith [hnorm_le, hnn]
  · have hodd : Odd n := Nat.not_even_iff_odd.1 heven
    have hquad_odd :
        ∀ x : ℝ, 0 ≤ x → 0 ≤ γ2n (n : ZMod (2 * n)) * (1 - x) ^ 2 - (1 + x ^ 2) + 2 * x :=
      fun x hx0 ↦ by
        simpa [heven] using
          (hasQuadComparisonIneq_iff n γn γ2n).1 hquad x 0 0 hx0 le_rfl zero_le_one
            le_rfl zero_le_one
    have hlow := quad_ineq_odd_homogeneous (γ2n (n : ZMod (2 * n))) hquad_odd hA0_nn hB0_nn
    have hcs := sqrt_diff_sq_le_of_split
      (m := (n - 1) / 2)
      (x0 := A0 ^ 2) (y0 := B0 ^ 2) (sq_nonneg _) (sq_nonneg _)
      (fun k ↦ ‖𝓕 (Complex.ofReal ∘ a) (k : ZMod n)‖)
      (fun k ↦ ‖𝓕 (Complex.ofReal ∘ b) (k : ZMod n)‖)
    have hparseval_a := parseval_odd_split hn hodd a
    have hparseval_b := parseval_odd_split hn hodd b
    rw [ha0_norm] at hparseval_a
    rw [hb0_norm] at hparseval_b
    have hsqrt_ab : Real.sqrt (A0 ^ 2 * B0 ^ 2) = A0 * B0 := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hA0_nn hB0_nn)]
    rw [hsqrt_ab] at hcs
    have hnorm_le :
        (2 * (n : ℝ))⁻¹ *
            (Real.sqrt (∑ j : ZMod n, a j ^ 2) - Real.sqrt (∑ j : ZMod n, b j ^ 2)) ^ 2 ≤
          (2 * (n : ℝ) ^ 2)⁻¹ *
            (A0 ^ 2 + B0 ^ 2 - 2 * (A0 * B0) + 2 * normDiffSqSum a b) := by
      rw [sqrt_diff_scaled, hparseval_a, hparseval_b]
      exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc, normDiffSqSum] using hcs) hcoef_nn
    rw [dirichlet_diff_odd hn hodd hpair a b, hdiff0]
    have hid :
        (2 * (n : ℝ) ^ 2)⁻¹ *
          (γ2n (n : ZMod (2 * n)) * (A0 - B0) ^ 2 - (A0 ^ 2 + B0 ^ 2) + 2 * A0 * B0 +
            (pairedFreqSum γn γ2n a b - 2 * normDiffSqSum a b)) =
        (2 * (n : ℝ) ^ 2)⁻¹ * (γ2n (n : ZMod (2 * n)) * (A0 - B0) ^ 2 + pairedFreqSum γn γ2n a b) -
          (2 * (n : ℝ) ^ 2)⁻¹ * (A0 ^ 2 + B0 ^ 2 - 2 * (A0 * B0) + 2 * normDiffSqSum a b) := by
      ring
    have hnn := mul_nonneg hcoef_nn (add_nonneg hlow hrem)
    rw [hid] at hnn
    linarith [hnorm_le, hnn]

/-- Comparison of Dirichlet forms between `n` and `2n`
(`\label{Prop: Compare Dirichlet form for n and 2n}`) for any nonnegative vector
`lam : ZMod (2 * n) → ℝ` with slices `evenSlice n lam` and `oddSlice n lam`. -/
theorem compare_dirichletForm {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hpair : HasGammaPairCond γn γ2n) (hquad : HasQuadComparisonIneq n γn γ2n)
    {lam : ZMod (2 * n) → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    evenSlice n lam ⬝ᵥ (dirichletMatrixReal γn *ᵥ evenSlice n lam) +
        oddSlice n lam ⬝ᵥ (dirichletMatrixReal γn *ᵥ oddSlice n lam) +
        (2 * (n : ℝ))⁻¹ *
          (Real.sqrt (∑ j : ZMod n, evenSlice n lam j ^ 2) -
            Real.sqrt (∑ j : ZMod n, oddSlice n lam j ^ 2)) ^ 2 ≤
      2 * (lam ⬝ᵥ (dirichletMatrixReal γ2n *ᵥ lam)) := by
  have h := compare_dirichletForm_interleave hn hpair hquad
    (evenSlice_nonneg hlam) (oddSlice_nonneg hlam)
  rwa [interleaveVec_evenSlice_oddSlice] at h

/-- Hermitian `dirichletMatrix` form of `compare_dirichletForm`. -/
theorem compare_dirichletForm_hermitian {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {γn : ZMod n → ℝ} {γ2n : ZMod (2 * n) → ℝ}
    (hpair : HasGammaPairCond γn γ2n) (hquad : HasQuadComparisonIneq n γn γ2n)
    {lam : ZMod (2 * n) → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    (star (Complex.ofReal ∘ evenSlice n lam) ⬝ᵥ
          (dirichletMatrix γn *ᵥ (Complex.ofReal ∘ evenSlice n lam))).re +
        (star (Complex.ofReal ∘ oddSlice n lam) ⬝ᵥ
          (dirichletMatrix γn *ᵥ (Complex.ofReal ∘ oddSlice n lam))).re +
        (2 * (n : ℝ))⁻¹ *
          (Real.sqrt (∑ j : ZMod n, evenSlice n lam j ^ 2) -
            Real.sqrt (∑ j : ZMod n, oddSlice n lam j ^ 2)) ^ 2 ≤
      2 * (star (Complex.ofReal ∘ lam) ⬝ᵥ
        (dirichletMatrix γ2n *ᵥ (Complex.ofReal ∘ lam))).re := by
  rw [dotProduct_dirichletMatrixReal_eq, dotProduct_dirichletMatrixReal_eq,
    dotProduct_dirichletMatrixReal_eq]
  exact compare_dirichletForm hn hpair hquad hlam

end DirichletComparison

end Papers.arxiv_2512_03489
