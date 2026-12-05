module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import PaperLib.InformationTheory.Coding.QuasiTwisted.Quotient
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2505_06201.ConstacyclicStructure

/-!
# Quotient-Ring Ideal Correspondences for 1-D and 2-D Constacyclic Codes

This module formalizes the one-to-one correspondences between 1-D $\lambda$-constacyclic (and
cyclic) codes of length $n$ over $R$ and ideals of $R[x] / \langle x^n - \lambda \rangle$ (reusing
`InformationTheory.constacyclicQuotLinearEquiv`), as well as between 2-D
$(\lambda_1, \lambda_2)$-constacyclic (and TDC) codes of area $M \times N$ over $R$ and ideals of
$R[x, y] / \langle x^M - \lambda_1, y^N - \lambda_2 \rangle$, together with the ideal-generation
characterization and concrete witnesses for Definition 7 (`IsIdealBasis2D`), from Section 2
(lines 129–130, 134, 189–193) of `arXiv:2505.06201v1` using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.reduceBivarMod_X0_mul`,
  `Papers.arxiv_2505_06201.reduceBivarMod_X1_mul`,
  `Papers.arxiv_2505_06201.reduceBivarMod_eq_zero_of_mem_constacyclicIdeal2D`,
  `Papers.arxiv_2505_06201.sub_arrayToMvPoly_reduceBivarMod_mem`,
  `Papers.arxiv_2505_06201.mem_ker_reduceBivarMod_iff`,
  `Papers.arxiv_2505_06201.constacyclicIdeal2D_le_codePreimageSubmodule2D`,
  `Papers.arxiv_2505_06201.isConstacyclicCode2D_iff_codePreimageSubmodule2D_mul_X`,
  `Papers.arxiv_2505_06201.isConstacyclicCode2D_iff_codePreimageSubmodule2D_ideal`,
  `Papers.arxiv_2505_06201.arrayEquivConstacyclicQuot2D`,
  `Papers.arxiv_2505_06201.mem_codeToQuotientSubmodule_mk_iff`,
  `Papers.arxiv_2505_06201.isConstacyclicCode2D_iff_codeToQuotientSubmodule_mul`, and
  `Papers.arxiv_2505_06201.constacyclicCode2DEquivQuotientIdeal`: 2-D quotient-ring ideal
  correspondence.
* `Papers.arxiv_2505_06201.isIdealBasis2D_iff_ideal_span`,
  `Papers.arxiv_2505_06201.isIdealBasis2D_pos_witness`,
  `Papers.arxiv_2505_06201.isIdealBasis2D_neg_witness_nonconstacyclic`, and
  `Papers.arxiv_2505_06201.isIdealBasis2D_neg_witness_not_generating`: Definition 7 ideal-basis
  characterization in the quotient ring and positive/negative sharpness witnesses.
* `Papers.arxiv_2505_06201.constacyclicIdeal1D`,
  `Papers.arxiv_2505_06201.codeToQuotientSubmodule1D`,
  `Papers.arxiv_2505_06201.mem_codeToQuotientSubmodule1D_iff`,
  `Papers.arxiv_2505_06201.isConstacyclicCode1D_iff_codeToQuotientSubmodule1D_mul`,
  `Papers.arxiv_2505_06201.constacyclicCode1DEquivQuotientIdeal`, and
  `Papers.arxiv_2505_06201.cyclicCode1DEquivQuotientIdeal`: 1-D quotient-ring ideal
  correspondence via `InformationTheory.constacyclicQuotLinearEquiv`.

## Source correspondence

* Section 2 (lines 129–130, 134): 1-D cyclic and $\lambda$-constacyclic codes as ideals of
  $\mathbb{F}_q[x] / \langle x^n - 1 \rangle$ and
  $\mathbb{F}_q[x] / \langle x^n - \lambda \rangle$.
* Section 2 (lines 189–193, Definition 7): 2-D cyclic (TDC) and
  $(\lambda_1, \lambda_2)$-constacyclic codes as ideals of
  $\mathbb{F}_q[x, y] / \langle x^M - 1, y^N - 1 \rangle$ and
  $\mathbb{F}_q[x, y] / \langle x^M - \lambda_1, y^N - \lambda_2 \rangle$, and ideal bases.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_06201

/-! ### 2-D Quotient-Ring Ideal Correspondence (Section 2, lines 189–190) -/

section TwoDimQuotientIdeal

private lemma reduceBivarMod_X0_mul_monomial {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (d : Fin 2 →₀ ℕ) (r : R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 0 * MvPolynomial.monomial d r) =
      colConstacyclicShift R M N μ₁ (reduceBivarMod μ₁ μ₂ (MvPolynomial.monomial d r)) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hmul : MvPolynomial.X (0 : Fin 2) * MvPolynomial.monomial d r =
      MvPolynomial.monomial (d + Finsupp.single (0 : Fin 2) 1) r := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rw [hmul, reduceBivarMod_monomial, reduceBivarMod_monomial]
  ext i j
  simp only [colConstacyclicShift_apply, TauCeti.constacyclicShift_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Fin.ext_iff,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm, add_zero]
  set q₀ := d 0 / M
  set r₀ := d 0 % M
  have hr₀ : r₀ < M := Nat.mod_lt _ (NeZero.pos M)
  have hd₀ : d 0 = q₀ * M + r₀ := by
    rw [mul_comm q₀ M]
    exact (Nat.div_add_mod (d 0) M).symm
  have hperm_val : (((TauCeti.cyclicShiftPerm M).symm i : ℕ) + 1) % M = (i : ℕ) := by
    have h := congrArg Fin.val (Equiv.apply_symm_apply (TauCeti.cyclicShiftPerm M) i)
    rwa [TauCeti.cyclicShiftPerm_apply_val] at h
  have hperm_iff : ((TauCeti.cyclicShiftPerm M).symm i : ℕ) = r₀ ↔ (r₀ + 1) % M = (i : ℕ) := by
    constructor
    · intro h
      rw [← h, hperm_val]
    · intro h
      have h1 : TauCeti.cyclicShiftPerm M ⟨r₀, hr₀⟩ = i := by
        ext; rw [TauCeti.cyclicShiftPerm_apply_val]; exact h
      have h2 := congrArg (TauCeti.cyclicShiftPerm M).symm h1
      rw [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
  have hmod : (d 0 + 1) % M = (r₀ + 1) % M := by
    rw [hd₀, add_assoc, mul_comm q₀ M, Nat.mul_add_mod]
  have hdiv : (d 0 + 1) / M = q₀ + (r₀ + 1) / M := by
    rw [hd₀, add_assoc, add_comm (q₀ * M), Nat.add_mul_div_right _ _ (NeZero.pos M), add_comm]
  rw [hmod, hdiv]
  simp only [eq_comm (a := r₀), hperm_iff]
  by_cases hc : (r₀ + 1) % M = (i : ℕ) ∧ d 1 % N = (j : ℕ)
  · simp only [hc, and_self, ↓reduceIte]
    by_cases hi0 : (i : ℕ) = 0
    · simp only [hi0, ↓reduceIte]
      have hr₀_eq : r₀ + 1 = M := by
        by_contra hne
        have hlt : r₀ + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hlt, hi0] at hc
        exact Nat.succ_ne_zero r₀ hc.1
      rw [hr₀_eq, Nat.div_self (NeZero.pos M), pow_add, pow_one]
      ring
    · simp only [hi0, ↓reduceIte]
      have hlt : r₀ + 1 < M := by
        by_contra hge
        have heq : r₀ + 1 = M := by omega
        rw [heq, Nat.mod_self] at hc
        exact hi0 hc.1.symm
      rw [Nat.div_eq_of_lt hlt, add_zero]
  · simp [hc]

private lemma reduceBivarMod_X1_mul_monomial {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (d : Fin 2 →₀ ℕ) (r : R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 1 * MvPolynomial.monomial d r) =
      rowConstacyclicShift R M N μ₂ (reduceBivarMod μ₁ μ₂ (MvPolynomial.monomial d r)) := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hmul : MvPolynomial.X (1 : Fin 2) * MvPolynomial.monomial d r =
      MvPolynomial.monomial (d + Finsupp.single (1 : Fin 2) 1) r := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rw [hmul, reduceBivarMod_monomial, reduceBivarMod_monomial]
  ext i j
  simp only [rowConstacyclicShift_apply, TauCeti.constacyclicShift_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Fin.ext_iff,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, add_zero]
  set q₁ := d 1 / N
  set r₁ := d 1 % N
  have hr₁ : r₁ < N := Nat.mod_lt _ (NeZero.pos N)
  have hd₁ : d 1 = q₁ * N + r₁ := by
    rw [mul_comm q₁ N]
    exact (Nat.div_add_mod (d 1) N).symm
  have hperm_val : (((TauCeti.cyclicShiftPerm N).symm j : ℕ) + 1) % N = (j : ℕ) := by
    have h := congrArg Fin.val (Equiv.apply_symm_apply (TauCeti.cyclicShiftPerm N) j)
    rwa [TauCeti.cyclicShiftPerm_apply_val] at h
  have hperm_iff : ((TauCeti.cyclicShiftPerm N).symm j : ℕ) = r₁ ↔ (r₁ + 1) % N = (j : ℕ) := by
    constructor
    · intro h
      rw [← h, hperm_val]
    · intro h
      have h1 : TauCeti.cyclicShiftPerm N ⟨r₁, hr₁⟩ = j := by
        ext; rw [TauCeti.cyclicShiftPerm_apply_val]; exact h
      have h2 := congrArg (TauCeti.cyclicShiftPerm N).symm h1
      rw [Equiv.symm_apply_apply] at h2
      exact congrArg Fin.val h2.symm
  have hmod : (d 1 + 1) % N = (r₁ + 1) % N := by
    rw [hd₁, add_assoc, mul_comm q₁ N, Nat.mul_add_mod]
  have hdiv : (d 1 + 1) / N = q₁ + (r₁ + 1) / N := by
    rw [hd₁, add_assoc, add_comm (q₁ * N), Nat.add_mul_div_right _ _ (NeZero.pos N), add_comm]
  rw [hmod, hdiv]
  simp only [eq_comm (a := r₁), hperm_iff]
  by_cases hc : d 0 % M = (i : ℕ) ∧ (r₁ + 1) % N = (j : ℕ)
  · simp only [hc, and_self, ↓reduceIte]
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, ↓reduceIte]
      have hr₁_eq : r₁ + 1 = N := by
        by_contra hne
        have hlt : r₁ + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, hj0] at hc
        exact Nat.succ_ne_zero r₁ hc.2
      rw [hr₁_eq, Nat.div_self (NeZero.pos N), pow_add, pow_one]
      ring
    · simp only [hj0, ↓reduceIte]
      have hlt : r₁ + 1 < N := by
        by_contra hge
        have heq : r₁ + 1 = N := by omega
        rw [heq, Nat.mod_self] at hc
        exact hj0 hc.2.symm
      rw [Nat.div_eq_of_lt hlt, add_zero]
  · simp [hc]

/-- Multiplying any bivariate polynomial `f : MvPolynomial (Fin 2) R` by `X 0` commutes with
`reduceBivarMod μ₁ μ₂` via `colConstacyclicShift R M N μ₁`. -/
theorem reduceBivarMod_X0_mul {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) (f : MvPolynomial (Fin 2) R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 0 * f) =
      colConstacyclicShift R M N μ₁ (reduceBivarMod μ₁ μ₂ f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial d r =>
    exact reduceBivarMod_X0_mul_monomial μ₁ μ₂ d r

/-- Multiplying any bivariate polynomial `f : MvPolynomial (Fin 2) R` by `X 1` commutes with
`reduceBivarMod μ₁ μ₂` via `rowConstacyclicShift R M N μ₂`. -/
theorem reduceBivarMod_X1_mul {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) (f : MvPolynomial (Fin 2) R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 1 * f) =
      rowConstacyclicShift R M N μ₂ (reduceBivarMod μ₁ μ₂ f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial d r =>
    exact reduceBivarMod_X1_mul_monomial μ₁ μ₂ d r

private lemma reduceBivarMod_mul_eq_zero_of_eq_zero {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (p g : MvPolynomial (Fin 2) R)
    (hg : reduceBivarMod (M := M) (N := N) μ₁ μ₂ g = 0) :
    reduceBivarMod (M := M) (N := N) μ₁ μ₂ (p * g) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.C_mul', map_smul, hg, smul_zero]
  | add p q hp hq =>
    rw [add_mul, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [mul_assoc, mul_left_comm]
    fin_cases i
    · change reduceBivarMod (M := M) (N := N) μ₁ μ₂ (MvPolynomial.X 0 * (p * g)) = 0
      rw [reduceBivarMod_X0_mul, hp, map_zero]
    · change reduceBivarMod (M := M) (N := N) μ₁ μ₂ (MvPolynomial.X 1 * (p * g)) = 0
      rw [reduceBivarMod_X1_mul, hp, map_zero]

private lemma reduceBivarMod_X0_pow_sub_C {R : Type*} [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) :
    reduceBivarMod (M := M) (N := N) μ₁ μ₂
      (MvPolynomial.X (0 : Fin 2) ^ M - MvPolynomial.C (μ₁ : R)) = 0 := by
  rw [map_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
    reduceBivarMod_monomial, reduceBivarMod_monomial]
  ext i j
  simp [Nat.div_self (NeZero.pos M), Nat.mod_self]

private lemma reduceBivarMod_X1_pow_sub_C {R : Type*} [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) :
    reduceBivarMod (M := M) (N := N) μ₁ μ₂
      (MvPolynomial.X (1 : Fin 2) ^ N - MvPolynomial.C (μ₂ : R)) = 0 := by
  rw [map_sub, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
    reduceBivarMod_monomial, reduceBivarMod_monomial]
  ext i j
  simp [Nat.div_self (NeZero.pos N), Nat.mod_self]

/-- Every element of `constacyclicIdeal2D M N μ₁ μ₂` lies in the kernel of `reduceBivarMod μ₁ μ₂`.
-/
theorem reduceBivarMod_eq_zero_of_mem_constacyclicIdeal2D {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) {f : MvPolynomial (Fin 2) R}
    (hf : f ∈ constacyclicIdeal2D M N μ₁ μ₂) :
    reduceBivarMod (M := M) (N := N) μ₁ μ₂ f = 0 := by
  rw [constacyclicIdeal2D_def] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact reduceBivarMod_X0_pow_sub_C μ₁ μ₂
    · exact reduceBivarMod_X1_pow_sub_C μ₁ μ₂
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul p x _ hx =>
    rw [smul_eq_mul]
    exact reduceBivarMod_mul_eq_zero_of_eq_zero μ₁ μ₂ p x hx

/-- Every bivariate polynomial `f` is congruent to `arrayToMvPoly (reduceBivarMod μ₁ μ₂ f)` modulo
`constacyclicIdeal2D M N μ₁ μ₂`. -/
theorem sub_arrayToMvPoly_reduceBivarMod_mem {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (f : MvPolynomial (Fin 2) R) :
    f - arrayToMvPoly (reduceBivarMod (M := M) (N := N) μ₁ μ₂ f) ∈
      constacyclicIdeal2D M N μ₁ μ₂ := by
  classical
  let q : MvPolynomial (Fin 2) R →ₐ[R]
      MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂ :=
    Ideal.Quotient.mkₐ R (constacyclicIdeal2D M N μ₁ μ₂)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q (f - arrayToMvPoly (reduceBivarMod (M := M) (N := N) μ₁ μ₂ f)) = 0
  rw [map_sub, sub_eq_zero]
  have hX0 : q (MvPolynomial.X 0) ^ M = q (MvPolynomial.C (μ₁ : R)) := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [constacyclicIdeal2D_def]
    exact Ideal.subset_span (Or.inl rfl)
  have hX1 : q (MvPolynomial.X 1) ^ N = q (MvPolynomial.C (μ₂ : R)) := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [constacyclicIdeal2D_def]
    exact Ideal.subset_span (Or.inr rfl)
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial d r =>
    have hd_decomp : MvPolynomial.monomial d r =
        MvPolynomial.C r * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
      have hd_eq : d = Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) := by
        ext k; fin_cases k <;> simp
      calc MvPolynomial.monomial d r
          = MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1)) r := by
            rw [← hd_eq]
        _ = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d 0)) r *
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) (d 1)) 1 := by
            rw [MvPolynomial.monomial_mul_monomial, mul_one]
        _ = MvPolynomial.C r * MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X 1 ^ (d 1) := by
            rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
    have hsum :
        (∑ x : Fin M, ∑ y : Fin N,
          MvPolynomial.C (Matrix.single (⟨d 0 % M, Nat.mod_lt _ (NeZero.pos M)⟩ : Fin M)
            (⟨d 1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
            ((μ₁ : R) ^ (d 0 / M) * (μ₂ : R) ^ (d 1 / N)) x y) *
            MvPolynomial.X (0 : Fin 2) ^ (x : ℕ) * MvPolynomial.X 1 ^ (y : ℕ)) =
        MvPolynomial.C ((μ₁ : R) ^ (d 0 / M) * (μ₂ : R) ^ (d 1 / N)) *
          MvPolynomial.X (0 : Fin 2) ^ (d 0 % M) * MvPolynomial.X 1 ^ (d 1 % N) := by
      rw [Finset.sum_eq_single ⟨d 0 % M, Nat.mod_lt _ (NeZero.pos M)⟩]
      · rw [Finset.sum_eq_single ⟨d 1 % N, Nat.mod_lt _ (NeZero.pos N)⟩]
        · simp
        · intro y _ hy
          simp [hy.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx.symm]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [reduceBivarMod_monomial, map_smul, arrayToMvPoly_apply, hsum]
    rw [hd_decomp, map_mul, map_mul, map_pow, map_pow]
    have hd0 : d 0 = M * (d 0 / M) + d 0 % M := (Nat.div_add_mod (d 0) M).symm
    have hd1 : d 1 = N * (d 1 / N) + d 1 % N := (Nat.div_add_mod (d 1) N).symm
    have hpow0 : q (MvPolynomial.X 0) ^ (d 0) =
        q (MvPolynomial.C ((μ₁ : R) ^ (d 0 / M))) * q (MvPolynomial.X 0) ^ (d 0 % M) := by
      nth_rw 1 [hd0]
      rw [pow_add, pow_mul, hX0, ← map_pow, ← map_pow]
    have hpow1 : q (MvPolynomial.X 1) ^ (d 1) =
        q (MvPolynomial.C ((μ₂ : R) ^ (d 1 / N))) * q (MvPolynomial.X 1) ^ (d 1 % N) := by
      nth_rw 1 [hd1]
      rw [pow_add, pow_mul, hX1, ← map_pow, ← map_pow]
    rw [hpow0, hpow1, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp only [map_mul, map_pow]
    ring

/-- The kernel of `reduceBivarMod μ₁ μ₂` coincides with `constacyclicIdeal2D M N μ₁ μ₂`. -/
theorem mem_ker_reduceBivarMod_iff {R : Type*} [CommRing R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) (f : MvPolynomial (Fin 2) R) :
    reduceBivarMod (M := M) (N := N) μ₁ μ₂ f = 0 ↔ f ∈ constacyclicIdeal2D M N μ₁ μ₂ := by
  refine ⟨fun hf ↦ ?_, reduceBivarMod_eq_zero_of_mem_constacyclicIdeal2D μ₁ μ₂⟩
  have hmem := sub_arrayToMvPoly_reduceBivarMod_mem (M := M) (N := N) μ₁ μ₂ f
  rwa [hf, map_zero, sub_zero] at hmem

/-- `constacyclicIdeal2D M N μ₁ μ₂` is always contained in `codePreimageSubmodule2D μ₁ μ₂ C`. -/
theorem constacyclicIdeal2D_le_codePreimageSubmodule2D {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N)
    {f : MvPolynomial (Fin 2) R} (hf : f ∈ constacyclicIdeal2D M N μ₁ μ₂) :
    f ∈ codePreimageSubmodule2D μ₁ μ₂ C := by
  rw [codePreimageSubmodule2D_def, Submodule.mem_comap,
    reduceBivarMod_eq_zero_of_mem_constacyclicIdeal2D (M := M) (N := N) μ₁ μ₂ hf]
  exact C.zero_mem

/-- A 2-D linear code `C` is `(μ₁, μ₂)`-constacyclic if and only if its preimage
`codePreimageSubmodule2D μ₁ μ₂ C` is closed under multiplication by `X 0` and `X 1`. -/
theorem isConstacyclicCode2D_iff_codePreimageSubmodule2D_mul_X {R : Type*} [CommRing R]
    {M N : ℕ} [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    IsConstacyclicCode2D μ₁ μ₂ C ↔
      (∀ f ∈ codePreimageSubmodule2D μ₁ μ₂ C,
        MvPolynomial.X 0 * f ∈ codePreimageSubmodule2D μ₁ μ₂ C) ∧
      (∀ f ∈ codePreimageSubmodule2D μ₁ μ₂ C,
        MvPolynomial.X 1 * f ∈ codePreimageSubmodule2D μ₁ μ₂ C) := by
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  simp only [codePreimageSubmodule2D_def, Submodule.mem_comap]
  constructor
  · rintro ⟨hcol, hrow⟩
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · rw [reduceBivarMod_X0_mul]
      exact hcol _ hf
    · rw [reduceBivarMod_X1_mul]
      exact hrow _ hf
  · rintro ⟨hX0, hX1⟩
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have hmem : reduceBivarMod μ₁ μ₂ (arrayToMvPoly c) ∈ C := by
        rw [reduceBivarMod_arrayToMvPoly]
        exact hc
      have hmul := hX0 _ hmem
      rwa [reduceBivarMod_X0_mul_arrayToMvPoly] at hmul
    · have hmem : reduceBivarMod μ₁ μ₂ (arrayToMvPoly c) ∈ C := by
        rw [reduceBivarMod_arrayToMvPoly]
        exact hc
      have hmul := hX1 _ hmem
      rwa [reduceBivarMod_X1_mul_arrayToMvPoly] at hmul

/-- A 2-D linear code `C` is `(μ₁, μ₂)`-constacyclic if and only if
`codePreimageSubmodule2D μ₁ μ₂ C` is the underlying submodule of an ideal of `R[x, y]` containing
`constacyclicIdeal2D M N μ₁ μ₂`. -/
theorem isConstacyclicCode2D_iff_codePreimageSubmodule2D_ideal {R : Type*} [CommRing R]
    {M N : ℕ} [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    IsConstacyclicCode2D μ₁ μ₂ C ↔
      ∃ I : Ideal (MvPolynomial (Fin 2) R),
        constacyclicIdeal2D M N μ₁ μ₂ ≤ I ∧
          (I : Set (MvPolynomial (Fin 2) R)) = codePreimageSubmodule2D μ₁ μ₂ C := by
  constructor
  · intro hC
    have hmul := (isConstacyclicCode2D_iff_codePreimageSubmodule2D_mul_X μ₁ μ₂ C).mp hC
    have hsmul : ∀ (p f : MvPolynomial (Fin 2) R),
        f ∈ codePreimageSubmodule2D μ₁ μ₂ C →
        p * f ∈ codePreimageSubmodule2D μ₁ μ₂ C := by
      intro p f hf
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.C_mul']
        exact (codePreimageSubmodule2D μ₁ μ₂ C).smul_mem a hf
      | add p q hp hq =>
        rw [add_mul]
        exact (codePreimageSubmodule2D μ₁ μ₂ C).add_mem hp hq
      | mul_X p i hp =>
        rw [mul_assoc, mul_left_comm]
        fin_cases i
        · exact hmul.1 _ hp
        · exact hmul.2 _ hp
    let I : Ideal (MvPolynomial (Fin 2) R) :=
      { carrier := codePreimageSubmodule2D μ₁ μ₂ C
        zero_mem' := (codePreimageSubmodule2D μ₁ μ₂ C).zero_mem
        add_mem' := (codePreimageSubmodule2D μ₁ μ₂ C).add_mem
        smul_mem' := fun p _ hf ↦ hsmul p _ hf }
    refine ⟨I, fun _ hf ↦ constacyclicIdeal2D_le_codePreimageSubmodule2D μ₁ μ₂ C hf, rfl⟩
  · rintro ⟨I, _, hI⟩
    rw [isConstacyclicCode2D_iff_codePreimageSubmodule2D_mul_X]
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · have hfI : f ∈ I := by rwa [← SetLike.mem_coe, hI]
      have hmul := I.mul_mem_left (MvPolynomial.X 0) hfI
      rwa [← SetLike.mem_coe, hI] at hmul
    · have hfI : f ∈ I := by rwa [← SetLike.mem_coe, hI]
      have hmul := I.mul_mem_left (MvPolynomial.X 1) hfI
      rwa [← SetLike.mem_coe, hI] at hmul

/-- Linear isomorphism between `Matrix (Fin M) (Fin N) R` and
`MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂`. -/
noncomputable def arrayEquivConstacyclicQuot2D (R : Type*) [CommRing R] (M N : ℕ)
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) :
    Matrix (Fin M) (Fin N) R ≃ₗ[R]
      (MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂) :=
  let toFun := (Ideal.Quotient.mkₐ R (constacyclicIdeal2D M N μ₁ μ₂)).toLinearMap.comp arrayToMvPoly
  let invFun :
      (MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂) →ₗ[R]
        Matrix (Fin M) (Fin N) R :=
    Submodule.liftQ ((constacyclicIdeal2D M N μ₁ μ₂).restrictScalars R)
      (reduceBivarMod μ₁ μ₂)
      (fun _ hf ↦ LinearMap.mem_ker.mpr
        (reduceBivarMod_eq_zero_of_mem_constacyclicIdeal2D μ₁ μ₂ hf))
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    map_smul' := toFun.map_smul
    left_inv := fun c ↦ by
      change invFun (Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) (arrayToMvPoly c)) = c
      exact reduceBivarMod_arrayToMvPoly μ₁ μ₂ c
    right_inv := fun q ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
          (arrayToMvPoly (invFun (Ideal.Quotient.mk _ f))) =
        Ideal.Quotient.mk _ f
      rw [eq_comm, Ideal.Quotient.eq]
      exact sub_arrayToMvPoly_reduceBivarMod_mem μ₁ μ₂ f }

@[simp, grind =]
theorem arrayEquivConstacyclicQuot2D_apply {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (c : Matrix (Fin M) (Fin N) R) :
    arrayEquivConstacyclicQuot2D R M N μ₁ μ₂ c =
      Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) (arrayToMvPoly c) := by
  rfl

@[simp, grind =]
theorem arrayEquivConstacyclicQuot2D_symm_mk {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (f : MvPolynomial (Fin 2) R) :
    (arrayEquivConstacyclicQuot2D R M N μ₁ μ₂).symm
        (Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) f) =
      reduceBivarMod μ₁ μ₂ f := by
  rfl

/-- Membership of a quotient class in `codeToQuotientSubmodule μ₁ μ₂ C` matches membership of
its modular reduction in `C`. -/
@[simp, grind =]
theorem mem_codeToQuotientSubmodule_mk_iff {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N)
    (f : MvPolynomial (Fin 2) R) :
    Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) f ∈ codeToQuotientSubmodule μ₁ μ₂ C ↔
      reduceBivarMod μ₁ μ₂ f ∈ C := by
  rw [codeToQuotientSubmodule_def, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, hceq⟩
    have h : reduceBivarMod μ₁ μ₂ (arrayToMvPoly c) = reduceBivarMod μ₁ μ₂ f :=
      congrArg (arrayEquivConstacyclicQuot2D R M N μ₁ μ₂).symm hceq
    rw [reduceBivarMod_arrayToMvPoly] at h
    rwa [← h]
  · intro hf
    refine ⟨reduceBivarMod μ₁ μ₂ f, hf, ?_⟩
    change Ideal.Quotient.mk _ (arrayToMvPoly (reduceBivarMod μ₁ μ₂ f)) = Ideal.Quotient.mk _ f
    rw [eq_comm, Ideal.Quotient.eq]
    exact sub_arrayToMvPoly_reduceBivarMod_mem μ₁ μ₂ f

/-- A 2-D linear code `C` is `(μ₁, μ₂)`-constacyclic if and only if
`codeToQuotientSubmodule μ₁ μ₂ C` is closed under multiplication in the quotient ring
`R[x, y] / ⟨x^M - μ₁, y^N - μ₂⟩`. -/
theorem isConstacyclicCode2D_iff_codeToQuotientSubmodule_mul {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    IsConstacyclicCode2D μ₁ μ₂ C ↔
      ∀ z : MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂,
        ∀ w ∈ codeToQuotientSubmodule μ₁ μ₂ C, z * w ∈ codeToQuotientSubmodule μ₁ μ₂ C := by
  rw [isConstacyclicCode2D_iff_codePreimageSubmodule2D_ideal]
  constructor
  · rintro ⟨I, _, hI⟩ z w hw
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, mem_codeToQuotientSubmodule_mk_iff]
    rw [mem_codeToQuotientSubmodule_mk_iff] at hw
    have hfI : f ∈ I := by
      rw [← SetLike.mem_coe, hI, codePreimageSubmodule2D_def, SetLike.mem_coe, Submodule.mem_comap]
      exact hw
    have hmul : p * f ∈ I := I.mul_mem_left p hfI
    rw [← SetLike.mem_coe, hI, codePreimageSubmodule2D_def, SetLike.mem_coe,
      Submodule.mem_comap] at hmul
    exact hmul
  · intro hmul
    have hpre : ∀ p f, f ∈ codePreimageSubmodule2D μ₁ μ₂ C →
        p * f ∈ codePreimageSubmodule2D μ₁ μ₂ C := by
      intro p f hf
      rw [codePreimageSubmodule2D_def, Submodule.mem_comap] at hf ⊢
      have hq := hmul (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ f)
        ((mem_codeToQuotientSubmodule_mk_iff μ₁ μ₂ C f).mpr hf)
      rw [← map_mul, mem_codeToQuotientSubmodule_mk_iff] at hq
      exact hq
    refine ⟨{
      carrier := codePreimageSubmodule2D μ₁ μ₂ C
      zero_mem' := (codePreimageSubmodule2D μ₁ μ₂ C).zero_mem
      add_mem' := (codePreimageSubmodule2D μ₁ μ₂ C).add_mem
      smul_mem' := fun p _ hf ↦ hpre p _ hf
    }, fun _ hf ↦ constacyclicIdeal2D_le_codePreimageSubmodule2D μ₁ μ₂ C hf, rfl⟩

/-- Equivalence between 2-D `(μ₁, μ₂)`-constacyclic codes of area `M × N` over `R` and ideals
of `R[x, y] / ⟨x^M - μ₁, y^N - μ₂⟩` (Section 2, lines 189–190). -/
noncomputable def constacyclicCode2DEquivQuotientIdeal (R : Type*) [CommRing R] (M N : ℕ)
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) :
    {C : TwoDimLinearCode R M N // IsConstacyclicCode2D μ₁ μ₂ C} ≃
      Ideal (MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂) where
  toFun C :=
    { carrier := codeToQuotientSubmodule μ₁ μ₂ C.1
      zero_mem' := (codeToQuotientSubmodule μ₁ μ₂ C.1).zero_mem
      add_mem' := (codeToQuotientSubmodule μ₁ μ₂ C.1).add_mem
      smul_mem' := fun z _ hw ↦
        (isConstacyclicCode2D_iff_codeToQuotientSubmodule_mul μ₁ μ₂ C.1).mp C.2 z _ hw }
  invFun J :=
    ⟨(J.restrictScalars R).comap (arrayEquivConstacyclicQuot2D R M N μ₁ μ₂).toLinearMap, by
      rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
      constructor
      · intro c hc
        change arrayEquivConstacyclicQuot2D R M N μ₁ μ₂ (colConstacyclicShift R M N μ₁ c) ∈ J
        rw [arrayEquivConstacyclicQuot2D_apply, ← reduceBivarMod_X0_mul_arrayToMvPoly (μ₂ := μ₂)]
        have hcong : Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
            (arrayToMvPoly (reduceBivarMod (M := M) (N := N) μ₁ μ₂
              (MvPolynomial.X 0 * arrayToMvPoly c))) =
            Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
              (MvPolynomial.X 0 * arrayToMvPoly c) := by
          rw [eq_comm, Ideal.Quotient.eq]
          exact sub_arrayToMvPoly_reduceBivarMod_mem (M := M) (N := N) μ₁ μ₂
            (MvPolynomial.X 0 * arrayToMvPoly c)
        rw [hcong, map_mul]
        exact J.mul_mem_left _ hc
      · intro c hc
        change arrayEquivConstacyclicQuot2D R M N μ₁ μ₂ (rowConstacyclicShift R M N μ₂ c) ∈ J
        rw [arrayEquivConstacyclicQuot2D_apply, ← reduceBivarMod_X1_mul_arrayToMvPoly (μ₁ := μ₁)]
        have hcong : Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
            (arrayToMvPoly (reduceBivarMod (M := M) (N := N) μ₁ μ₂
              (MvPolynomial.X 1 * arrayToMvPoly c))) =
            Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
              (MvPolynomial.X 1 * arrayToMvPoly c) := by
          rw [eq_comm, Ideal.Quotient.eq]
          exact sub_arrayToMvPoly_reduceBivarMod_mem (M := M) (N := N) μ₁ μ₂
            (MvPolynomial.X 1 * arrayToMvPoly c)
        rw [hcong, map_mul]
        exact J.mul_mem_left _ hc⟩
  left_inv C := by
    ext c
    change Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) (arrayToMvPoly c) ∈
      codeToQuotientSubmodule μ₁ μ₂ C.1 ↔ c ∈ C.1
    rw [mem_codeToQuotientSubmodule_mk_iff, reduceBivarMod_arrayToMvPoly]
  right_inv J := by
    ext q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) f ∈
      codeToQuotientSubmodule μ₁ μ₂
        ((J.restrictScalars R).comap (arrayEquivConstacyclicQuot2D R M N μ₁ μ₂).toLinearMap) ↔ _
    rw [mem_codeToQuotientSubmodule_mk_iff, Submodule.mem_comap, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe, arrayEquivConstacyclicQuot2D_apply]
    have hcong : Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂)
        (arrayToMvPoly (reduceBivarMod (M := M) (N := N) μ₁ μ₂ f)) =
        Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) f := by
      rw [eq_comm, Ideal.Quotient.eq]
      exact sub_arrayToMvPoly_reduceBivarMod_mem (M := M) (N := N) μ₁ μ₂ f
    rw [hcong]

/-- Bridge for Definition 7 (lines 191–193): a subset `B` is an ideal basis of a 2-D
`(μ₁, μ₂)`-constacyclic code `C` if and only if the ideal corresponding to `C` in
`R[x, y] / ⟨x^M - μ₁, y^N - μ₂⟩` is generated by the image of `B` under
`arrayEquivConstacyclicQuot2D R M N μ₁ μ₂`. -/
theorem isIdealBasis2D_iff_ideal_span {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) {C : TwoDimLinearCode R M N}
    (hC : IsConstacyclicCode2D μ₁ μ₂ C) (B : Set (Matrix (Fin M) (Fin N) R)) :
    IsIdealBasis2D μ₁ μ₂ C B ↔
      constacyclicCode2DEquivQuotientIdeal R M N μ₁ μ₂ ⟨C, hC⟩ =
        Ideal.span ((arrayEquivConstacyclicQuot2D R M N μ₁ μ₂) '' B) := by
  let e := arrayEquivConstacyclicQuot2D R M N μ₁ μ₂
  let Φ := constacyclicCode2DEquivQuotientIdeal R M N μ₁ μ₂
  have hmem_iff : ∀ (D : TwoDimLinearCode R M N) (hD : IsConstacyclicCode2D μ₁ μ₂ D)
      (c : Matrix (Fin M) (Fin N) R), e c ∈ Φ ⟨D, hD⟩ ↔ c ∈ D := by
    intro D hD c
    change Ideal.Quotient.mk (constacyclicIdeal2D M N μ₁ μ₂) (arrayToMvPoly c) ∈
      codeToQuotientSubmodule μ₁ μ₂ D ↔ c ∈ D
    rw [mem_codeToQuotientSubmodule_mk_iff, reduceBivarMod_arrayToMvPoly]
  have hsymm_mem : ∀ (J : Ideal (MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂))
      (c : Matrix (Fin M) (Fin N) R), c ∈ (Φ.symm J).1 ↔ e c ∈ J := fun _ _ ↦ Iff.rfl
  rw [isIdealBasis2D_iff]
  constructor
  · rintro ⟨_, hBC, hmin⟩
    apply le_antisymm
    · let J := Ideal.span (e '' B)
      let D := Φ.symm J
      have hBD : B ⊆ D.1 := by
        intro b hb
        exact (hsymm_mem J b).mpr (Ideal.subset_span ⟨b, hb, rfl⟩)
      have hCD : C ≤ D.1 := hmin D.1 D.2 hBD
      intro q hq
      have hq' : e (e.symm q) ∈ Φ ⟨C, hC⟩ := by rwa [LinearEquiv.apply_symm_apply]
      have hcC : e.symm q ∈ C := (hmem_iff C hC (e.symm q)).mp hq'
      have hcD : e.symm q ∈ D.1 := hCD hcC
      have hqJ : e (e.symm q) ∈ J := (hsymm_mem J (e.symm q)).mp hcD
      rwa [LinearEquiv.apply_symm_apply] at hqJ
    · rw [Ideal.span_le]
      rintro q ⟨b, hb, rfl⟩
      exact (hmem_iff C hC b).mpr (hBC hb)
  · intro hspan
    refine ⟨hC, ?_, ?_⟩
    · intro b hb
      have hqb : e b ∈ Φ ⟨C, hC⟩ := by
        rw [hspan]
        exact Ideal.subset_span ⟨b, hb, rfl⟩
      exact (hmem_iff C hC b).mp hqb
    · intro D hD hBD c hc
      have hJle : Ideal.span (e '' B) ≤ Φ ⟨D, hD⟩ := by
        rw [Ideal.span_le]
        rintro q ⟨b, hb, rfl⟩
        exact (hmem_iff D hD b).mpr (hBD hb)
      have hq : e c ∈ Φ ⟨C, hC⟩ := (hmem_iff C hC c).mpr hc
      rw [hspan] at hq
      exact (hmem_iff D hD c).mp (hJle hq)

/-- Positive witness for Definition 7: over `ZMod 3` with `M = N = 2`, the 1-dimensional all-ones
2-D cyclic code `C = span {allOnes}` is proper and nontrivial (`C ≠ ⊥ ∧ C ≠ ⊤`) and has
`{allOnes}` as an ideal basis. -/
theorem isIdealBasis2D_pos_witness :
    let allOnes : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun _ _ ↦ 1
    let C : TwoDimLinearCode (ZMod 3) 2 2 := Submodule.span (ZMod 3) {allOnes}
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsIdealBasis2D (1 : (ZMod 3)ˣ) 1 C {allOnes} := by
  intro allOnes C
  have hcol : colConstacyclicShift (ZMod 3) 2 2 1 allOnes = allOnes := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [colConstacyclicShift_apply, allOnes]
  have hrow : rowConstacyclicShift (ZMod 3) 2 2 1 allOnes = allOnes := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rowConstacyclicShift_apply, allOnes]
  have hC_const : IsConstacyclicCode2D (1 : (ZMod 3)ˣ) 1 C := by
    rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
    constructor
    · intro c hc
      rw [Submodule.mem_span_singleton] at hc
      rcases hc with ⟨r, rfl⟩
      rw [map_smul, hcol]
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
    · intro c hc
      rw [Submodule.mem_span_singleton] at hc
      rcases hc with ⟨r, rfl⟩
      rw [map_smul, hrow]
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    have hall : allOnes ∈ C := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hall
    have h00 := congrFun (congrFun hall 0) 0
    simp [allOnes] at h00
  · intro htop
    have hmem : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 3) ∈ C := by
      rw [htop]
      trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have h00 := congrFun (congrFun hr 0) 0
    have h01 := congrFun (congrFun hr 0) 1
    have hr1 : r = 1 := by simpa [allOnes] using h00
    have hr0 : r = 0 := by simpa [allOnes] using h01
    rw [hr1] at hr0
    exact one_ne_zero hr0
  · rw [isIdealBasis2D_iff]
    exact ⟨hC_const, Set.singleton_subset_iff.mpr (Submodule.subset_span rfl),
      fun D _ hBD ↦ Submodule.span_le.mpr hBD⟩

/-- Negative witness for Definition 7 (non-constacyclic code): over `ZMod 3` with `M = N = 2`,
the linear code `C = span {e00}` spanned by `Matrix.single 0 0 1` is not `(1, 1)`-constacyclic and
hence `{e00}` is not an ideal basis of `C`. -/
theorem isIdealBasis2D_neg_witness_nonconstacyclic :
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.single 0 0 1
    let C : TwoDimLinearCode (ZMod 3) 2 2 := Submodule.span (ZMod 3) {e00}
    ¬ IsConstacyclicCode2D (1 : (ZMod 3)ˣ) 1 C ∧
      ¬ IsIdealBasis2D (1 : (ZMod 3)ˣ) 1 C {e00} := by
  intro e00 C
  have hnot : ¬ IsConstacyclicCode2D (1 : (ZMod 3)ˣ) 1 C := by
    intro hC
    have hcol : colConstacyclicShift (ZMod 3) 2 2 1 e00 ∈ C :=
      isColConstacyclicCode_iff.mp (isConstacyclicCode2D_iff.mp hC).1 e00
        (Submodule.subset_span rfl)
    rw [Submodule.mem_span_singleton] at hcol
    rcases hcol with ⟨r, hr⟩
    have h10 := congrFun (congrFun hr 1) 0
    have hlhs : (r • e00) 1 0 = 0 := by simp [e00]
    have hperm : (TauCeti.cyclicShiftPerm 2).symm 1 = 0 := by
      apply (TauCeti.cyclicShiftPerm 2).injective
      rw [Equiv.apply_symm_apply]
      ext
      rw [TauCeti.cyclicShiftPerm_apply_val]
      decide
    have hrhs : colConstacyclicShift (ZMod 3) 2 2 1 e00 1 0 = 1 := by
      simp [colConstacyclicShift_apply, hperm, e00]
    rw [hlhs, hrhs] at h10
    exact zero_ne_one h10
  exact ⟨hnot, fun h ↦ hnot (isIdealBasis2D_iff.mp h).1⟩

/-- Negative witness for Definition 7 (non-generating subset): on the proper nontrivial 2-D cyclic
code `C = span {allOnes}` over `ZMod 3` with `M = N = 2`, the singleton `{0}` is not an ideal
basis of `C`. -/
theorem isIdealBasis2D_neg_witness_not_generating :
    let allOnes : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of fun _ _ ↦ 1
    let C : TwoDimLinearCode (ZMod 3) 2 2 := Submodule.span (ZMod 3) {allOnes}
    ¬ IsIdealBasis2D (1 : (ZMod 3)ˣ) 1 C {(0 : Matrix (Fin 2) (Fin 2) (ZMod 3))} := by
  intro allOnes C hbasis
  have hbot_const :
      IsConstacyclicCode2D (1 : (ZMod 3)ˣ) 1 (⊥ : TwoDimLinearCode (ZMod 3) 2 2) := by
    rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
    exact ⟨fun c hc ↦ by rw [Submodule.mem_bot] at hc ⊢; rw [hc, map_zero],
      fun c hc ↦ by rw [Submodule.mem_bot] at hc ⊢; rw [hc, map_zero]⟩
  have hle : C ≤ ⊥ :=
    (isIdealBasis2D_iff.mp hbasis).2.2 ⊥ hbot_const
      (Set.singleton_subset_iff.mpr (Submodule.zero_mem _))
  have hall : allOnes ∈ (⊥ : TwoDimLinearCode (ZMod 3) 2 2) := hle (Submodule.subset_span rfl)
  rw [Submodule.mem_bot] at hall
  have h00 := congrFun (congrFun hall 0) 0
  simp [allOnes] at h00

end TwoDimQuotientIdeal

/-! ### 1-D Quotient-Ring Ideal Correspondence (Section 2, lines 129–130, 134) -/

section OneDimQuotientIdeal

open Polynomial

/-- Defining ideal $\langle x^n - \mu \rangle \subseteq R[x]$ for 1-D $\mu$-constacyclic codes
of length $n$ (Section 2, lines 129–130, 134). -/
noncomputable abbrev constacyclicIdeal1D (R : Type*) [CommRing R] (n : ℕ) (μ : Rˣ) : Ideal R[X] :=
  Ideal.span ({Polynomial.X ^ n - Polynomial.C (μ : R)} : Set R[X])

/-- Image of a 1-D linear code `C : TauCeti.LinearCode R (Fin n)` in the quotient ring
$R[x] / \langle x^n - \mu \rangle$ via `InformationTheory.constacyclicQuotLinearEquiv`
(Section 2, lines 129–130, 134). -/
noncomputable def codeToQuotientSubmodule1D {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (μ : Rˣ) (C : TauCeti.LinearCode R (Fin n)) :
    Submodule R (R[X] ⧸ constacyclicIdeal1D R n μ) :=
  C.map (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).toLinearMap

theorem codeToQuotientSubmodule1D_def {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (μ : Rˣ) (C : TauCeti.LinearCode R (Fin n)) :
    codeToQuotientSubmodule1D μ C =
      C.map (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).toLinearMap := by
  rfl

/-- Membership in `codeToQuotientSubmodule1D μ C` matches membership of the inverse image under
`InformationTheory.constacyclicQuotLinearEquiv` in `C`. -/
@[simp, grind =]
theorem mem_codeToQuotientSubmodule1D_iff {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (μ : Rˣ) (C : TauCeti.LinearCode R (Fin n)) (w : R[X] ⧸ constacyclicIdeal1D R n μ) :
    w ∈ codeToQuotientSubmodule1D μ C ↔
      (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).symm w ∈ C := by
  rw [codeToQuotientSubmodule1D_def, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    change (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).symm
      (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R) c) ∈ C
    rwa [LinearEquiv.symm_apply_apply]
  · intro hw
    exact ⟨_, hw, LinearEquiv.apply_symm_apply _ w⟩

/-- A 1-D linear code `C` of length `n` is `μ`-constacyclic if and only if
`codeToQuotientSubmodule1D μ C` is closed under multiplication in `R[x] / ⟨x^n - μ⟩`
(Section 2, lines 129–130, 134). -/
theorem isConstacyclicCode1D_iff_codeToQuotientSubmodule1D_mul {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (μ : Rˣ) (C : TauCeti.LinearCode R (Fin n)) :
    TauCeti.IsConstacyclicCode μ C ↔
      ∀ z : R[X] ⧸ constacyclicIdeal1D R n μ,
        ∀ w ∈ codeToQuotientSubmodule1D μ C, z * w ∈ codeToQuotientSubmodule1D μ C := by
  rw [TauCeti.isConstacyclicCode_iff]
  let e := InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)
  constructor
  · intro hC z w hw
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction p using Polynomial.induction_on with
    | C a =>
      have ha : Ideal.Quotient.mk (constacyclicIdeal1D R n μ) (Polynomial.C a) * w = a • w := by
        rw [Algebra.smul_def]
        rfl
      rw [ha]
      exact (codeToQuotientSubmodule1D μ C).smul_mem a hw
    | add p q hp hq =>
      rw [map_add, add_mul]
      exact (codeToQuotientSubmodule1D μ C).add_mem hp hq
    | monomial m a hp =>
      have hpow : Polynomial.C a * Polynomial.X ^ (m + 1) =
          Polynomial.X * (Polynomial.C a * Polynomial.X ^ m) := by
        rw [pow_succ']
        ring
      rw [hpow, map_mul, mul_assoc]
      set u : R[X] ⧸ constacyclicIdeal1D R n μ :=
        Ideal.Quotient.mk (constacyclicIdeal1D R n μ) (Polynomial.C a * Polynomial.X ^ m) * w
      have hu : e.symm u ∈ C := (mem_codeToQuotientSubmodule1D_iff μ C u).mp hp
      have hshift : e (TauCeti.constacyclicShift R n μ (e.symm u)) ∈
          codeToQuotientSubmodule1D μ C := by
        rw [mem_codeToQuotientSubmodule1D_iff]
        change e.symm (e (TauCeti.constacyclicShift R n μ (e.symm u))) ∈ C
        rw [LinearEquiv.symm_apply_apply]
        exact hC _ hu
      rw [InformationTheory.constacyclicQuotLinearEquiv_constacyclicShift] at hshift
      rwa [LinearEquiv.apply_symm_apply] at hshift
  · intro hmul c hc
    have hw : e c ∈ codeToQuotientSubmodule1D μ C := by
      rw [mem_codeToQuotientSubmodule1D_iff]
      change e.symm (e c) ∈ C
      rwa [LinearEquiv.symm_apply_apply]
    have hprod := hmul (Ideal.Quotient.mk (constacyclicIdeal1D R n μ) Polynomial.X) _ hw
    rw [← InformationTheory.constacyclicQuotLinearEquiv_constacyclicShift,
      mem_codeToQuotientSubmodule1D_iff] at hprod
    change e.symm (e (TauCeti.constacyclicShift R n μ c)) ∈ C at hprod
    rwa [LinearEquiv.symm_apply_apply] at hprod

/-- Equivalence between 1-D `μ`-constacyclic codes of length `n` over `R` and ideals of
$R[x] / \langle x^n - \mu \rangle$ (Section 2, lines 129–130, 134). -/
noncomputable def constacyclicCode1DEquivQuotientIdeal (R : Type*) [CommRing R] (n : ℕ)
    [NeZero n] (μ : Rˣ) :
    {C : TauCeti.LinearCode R (Fin n) // TauCeti.IsConstacyclicCode μ C} ≃
      Ideal (R[X] ⧸ constacyclicIdeal1D R n μ) where
  toFun C :=
    { carrier := codeToQuotientSubmodule1D μ C.1
      zero_mem' := (codeToQuotientSubmodule1D μ C.1).zero_mem
      add_mem' := (codeToQuotientSubmodule1D μ C.1).add_mem
      smul_mem' := fun z _ hw ↦
        (isConstacyclicCode1D_iff_codeToQuotientSubmodule1D_mul μ C.1).mp C.2 z _ hw }
  invFun J :=
    ⟨(J.restrictScalars R).comap
        (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).toLinearMap, by
      rw [TauCeti.isConstacyclicCode_iff]
      intro c hc
      change InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)
        (TauCeti.constacyclicShift R n μ c) ∈ J
      rw [InformationTheory.constacyclicQuotLinearEquiv_constacyclicShift]
      exact J.mul_mem_left _ hc⟩
  left_inv C := by
    ext c
    change InformationTheory.constacyclicQuotLinearEquiv R n (μ : R) c ∈
      codeToQuotientSubmodule1D μ C.1 ↔ c ∈ C.1
    rw [mem_codeToQuotientSubmodule1D_iff, LinearEquiv.symm_apply_apply]
  right_inv J := by
    ext q
    change q ∈ codeToQuotientSubmodule1D μ
        ((J.restrictScalars R).comap
          (InformationTheory.constacyclicQuotLinearEquiv R n (μ : R)).toLinearMap) ↔ q ∈ J
    rw [mem_codeToQuotientSubmodule1D_iff, Submodule.mem_comap, Submodule.restrictScalars_mem,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- Specialization of `constacyclicCode1DEquivQuotientIdeal` to cyclic codes ($\mu = 1$):
equivalence between 1-D cyclic codes of length `n` over `R` and ideals of
$R[x] / \langle x^n - 1 \rangle$ (Section 2, lines 129–130). -/
noncomputable def cyclicCode1DEquivQuotientIdeal (R : Type*) [CommRing R] (n : ℕ) [NeZero n] :
    {C : TauCeti.LinearCode R (Fin n) // TauCeti.IsCyclicCode C} ≃
      Ideal (R[X] ⧸ constacyclicIdeal1D R n 1) :=
  (Equiv.subtypeEquivRight fun _ ↦ (TauCeti.isConstacyclicCode_one_iff_isCyclicCode).symm).trans
    (constacyclicCode1DEquivQuotientIdeal R n 1)

end OneDimQuotientIdeal

end Papers.arxiv_2505_06201
end
