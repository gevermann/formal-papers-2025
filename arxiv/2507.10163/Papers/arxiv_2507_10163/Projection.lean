module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Crăciun, "Linear Independence of Powers for Polynomials", arXiv:2507.10163 (v1),
https://arxiv.org/abs/2507.10163 (arXiv:2507.10163v1). Original paper copyright (c) 2025 Alexandru
Crăciun, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.RingTheory.Polynomial.HasseWronskian

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Coordinate Specialization and Projection Lemma (`arXiv:2507.10163v1`, §2.2)

Formalization of the coordinate-projection setup, counterexamples, and repaired function-field
Wronskian specialization lemma from Section 2.2 of Alexandru Crăciun, *Linear Independence of
Powers for Polynomials* (`main.tex`, `arXiv:2507.10163v1`). All
results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10163.specializeTail`: evaluating the trailing `n` variables of
  `p : MvPolynomial (Fin (n + 1)) R` at `α : Fin n → R` to produce a univariate polynomial
  `specializeTail α p : Polynomial R` in `x₀`, together with `@[simp, grind =]` evaluation and
  algebraic lemmas (including `Papers.arxiv_2507_10163.specializeTail_sum`).
* `Papers.arxiv_2507_10163.counterexample_projection_pair`,
  `Papers.arxiv_2507_10163.counterexample_projection_coprime`,
  `Papers.arxiv_2507_10163.counterexample_section22_constant_drop`: counterexamples showing
  that pairwise `F`-linear independence with positive `x₀`-degree (even with setwise coprimality)
  does not ensure a specialization `α` preserving pairwise `F`-linear independence, and that even
  when a specialization preserves pairwise independence, one factor may drop to a nonzero
  constant and collide with the remaining constant term in Section 2.2.
* `Papers.arxiv_2507_10163.hasseWronskian_finSuccEquiv_ne_zero_iff_linearIndependent`: over a
  characteristic-zero field `F`, the univariate Hasse Wronskian of two polynomials in
  `Polynomial (MvPolynomial (Fin n) F)` is nonzero iff their images are linearly independent over
  the function field `FractionRing (MvPolynomial (Fin n) F)`.
* `Papers.arxiv_2507_10163.exists_eval_tail_pairwise_linearIndependent`: repaired projection
  lemma assuming pairwise linear independence over `FractionRing (MvPolynomial (Fin n) F)`
  (instead of only over `F`), yielding a specialization `α : Fin n → F` that preserves both
  positive `x₀`-degree and pairwise `F`-linear independence.

## Source correspondence

* `main.tex`, `arXiv:2507.10163v1`:
  * Lemma `\label{lem:projection}` (lines 261–338):
    `Papers.arxiv_2507_10163.counterexample_projection_pair`,
    `Papers.arxiv_2507_10163.counterexample_projection_coprime`,
    `Papers.arxiv_2507_10163.exists_eval_tail_pairwise_linearIndependent`.
  * Section 2.2 reduction step (lines 363–370):
    `Papers.arxiv_2507_10163.counterexample_section22_constant_drop`.

## Formalization Notes

* In `main.tex` (`arXiv:2507.10163v1`), lines 261–338, assuming only
  pairwise `F`-linear independence of `p₁, …, pₖ ∈ F[x₁, …, x_d]` is insufficient for a
  specialization `(α₂, …, α_d) ∈ F^{d-1}` to preserve pairwise `F`-linear independence (for
  instance, `x₀` and `x₀ * x₁`), because the ratio parameter `β` in the proof can vary with
  `(α₂, …, α_d)`. In lines 363–370, pairwise independence of `(p̄₁, …, p̄_{k'})` also fails to
  prevent some `p̄ᵢ` from dropping to a nonzero constant and becoming dependent with the constant
  `γ` from the remaining terms. Strengthening the assumption to pairwise linear independence over
  `FractionRing (F[x₁, …, x_n])` (equivalently nonvanishing pairwise Wronskians) yields a
  specialization preserving both positive degree and pairwise `F`-linear independence; see
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10163

open MvPolynomial

section SpecializeTail

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- Viewing `p : MvPolynomial (Fin (n + 1)) R` as a univariate polynomial in `x₀` over
`MvPolynomial (Fin n) R` and evaluating the trailing `n` variables at `α : Fin n → R`. -/
def specializeTail (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) : Polynomial R :=
  Polynomial.map (eval α) (finSuccEquiv R n p)

/-- Defining equation for `specializeTail`. -/
theorem specializeTail_def (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α p = Polynomial.map (eval α) (finSuccEquiv R n p) := by
  rfl

@[simp, grind =]
theorem specializeTail_eval (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) (y : R) :
    (specializeTail α p).eval y = eval (Fin.cons y α) p := by
  rw [specializeTail_def, ← eval_eq_eval_mv_eval']

@[simp, grind =]
theorem coeff_specializeTail (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    (specializeTail α p).coeff m = eval α ((finSuccEquiv R n p).coeff m) := by
  rw [specializeTail_def, Polynomial.coeff_map]

@[simp, grind =]
theorem specializeTail_zero (α : Fin n → R) :
    specializeTail α (0 : MvPolynomial (Fin (n + 1)) R) = 0 := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_one (α : Fin n → R) :
    specializeTail α (1 : MvPolynomial (Fin (n + 1)) R) = 1 := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_add (α : Fin n → R) (p q : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (p + q) = specializeTail α p + specializeTail α q := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_sum {ι : Type*} (α : Fin n → R) (s : Finset ι)
    (f : ι → MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (∑ i ∈ s, f i) = ∑ i ∈ s, specializeTail α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem specializeTail_mul (α : Fin n → R) (p q : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (p * q) = specializeTail α p * specializeTail α q := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_pow (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) (m : ℕ) :
    specializeTail α (p ^ m) = specializeTail α p ^ m := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_smul (α : Fin n → R) (r : R) (p : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (r • p) = r • specializeTail α p := by
  rw [smul_eq_C_mul, specializeTail_mul, specializeTail_def, finSuccEquiv_apply, eval₂Hom_C,
    RingHom.comp_apply, Polynomial.map_C, eval_C, Polynomial.smul_eq_C_mul]

@[simp, grind =]
theorem specializeTail_C (α : Fin n → R) (c : R) :
    specializeTail α (C c) = Polynomial.C c := by
  rw [specializeTail_def, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C,
    eval_C]

@[simp, grind =]
theorem specializeTail_X_zero (α : Fin n → R) :
    specializeTail α (X 0 : MvPolynomial (Fin (n + 1)) R) = Polynomial.X := by
  simp [specializeTail_def, finSuccEquiv_X_zero]

@[simp, grind =]
theorem specializeTail_X_succ (α : Fin n → R) (j : Fin n) :
    specializeTail α (X j.succ : MvPolynomial (Fin (n + 1)) R) = Polynomial.C (α j) := by
  simp [specializeTail_def, finSuccEquiv_X_succ]

/-- Specializing the trailing `n` variables does not increase the degree in `x₀`. -/
theorem natDegree_specializeTail_le (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    (specializeTail α p).natDegree ≤ p.degreeOf 0 := by
  rw [specializeTail_def, ← natDegree_finSuccEquiv]
  exact Polynomial.natDegree_map_le

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ}

@[simp, grind =]
theorem specializeTail_neg (α : Fin n → R) (p : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (-p) = -specializeTail α p := by
  simp [specializeTail_def]

@[simp, grind =]
theorem specializeTail_sub (α : Fin n → R) (p q : MvPolynomial (Fin (n + 1)) R) :
    specializeTail α (p - q) = specializeTail α p - specializeTail α q := by
  simp [specializeTail_def]

end CommRing

end SpecializeTail

section Counterexamples

private lemma linearIndependent_swap {F M : Type*} [CommRing F] [AddCommMonoid M] [Module F M]
    {a b : M} (h : LinearIndependent F ![a, b]) : LinearIndependent F ![b, a] := by
  have heq : (![b, a] : Fin 2 → M) = ![a, b] ∘ Equiv.swap 0 1 := by
    ext i
    fin_cases i <;> rfl
  rw [heq]
  exact h.comp _ (Equiv.swap (0 : Fin 2) 1).injective

private lemma pairwise_linearIndependent_fin_three {F M : Type*} [CommRing F] [AddCommMonoid M]
    [Module F M] {p : Fin 3 → M} (h01 : LinearIndependent F ![p 0, p 1])
    (h02 : LinearIndependent F ![p 0, p 2]) (h12 : LinearIndependent F ![p 1, p 2])
    ⦃i j : Fin 3⦄ (hij : i ≠ j) : LinearIndependent F ![p i, p j] := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact linearIndependent_swap h01
  · exact absurd rfl hij
  · exact h12
  · exact linearIndependent_swap h02
  · exact linearIndependent_swap h12
  · exact absurd rfl hij

private lemma not_linearIndependent_pair_smul {F M : Type*} [Ring F] [Nontrivial F]
    [AddCommGroup M] [Module F M] (c : F) (v : M) :
    ¬ LinearIndependent F ![v, c • v] := by
  intro hli
  have hrel : ∑ i : Fin 2, (![c, -1] i) • (![v, c • v] i) = 0 := by
    simp [Fin.sum_univ_two]
  have hzero := Fintype.linearIndependent_iff.mp hli ![c, -1] hrel 1
  simp at hzero

private lemma coeff_X_zero_mul_X_one {F : Type*} [CommSemiring F] (m : Fin 2 →₀ ℕ) :
    (X 0 * X 1 : MvPolynomial (Fin 2) F).coeff m =
      if Finsupp.single 0 1 + Finsupp.single 1 1 = m then 1 else 0 := by
  rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial]

private lemma linearIndependent_pair_of_coeff {F σ : Type*} [Field F]
    {p₀ p₁ : MvPolynomial σ F} (m₀ m₁ : σ →₀ ℕ)
    (hp₀ : p₀.coeff m₀ = 1) (hp₁₀ : p₁.coeff m₀ = 0) (hp₁₁ : p₁.coeff m₁ = 1) :
    LinearIndependent F ![p₀, p₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun q : MvPolynomial σ F ↦ q.coeff m₀) hc
    simpa [hp₀, hp₁₀] using h
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun q : MvPolynomial σ F ↦ q.coeff m₁) hc
    simpa [hc0, hp₁₁] using h
  intro i
  fin_cases i <;> assumption

private lemma single_zero_add_single_one_ne_zero :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
  intro heq
  have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
  simp at hv

private lemma single_zero_add_single_one_ne_single_zero :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
  intro heq
  have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
  simp at hv

private lemma single_zero_add_single_one_ne_single_one :
    Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
  intro heq
  have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
  simp at hv

private lemma linearIndependent_X_zero_X_zero_mul_X_one {F : Type*} [Field F] :
    LinearIndependent F (![X 0, X 0 * X 1] : Fin 2 → MvPolynomial (Fin 2) F) :=
  linearIndependent_pair_of_coeff (Finsupp.single 0 1) (Finsupp.single 0 1 + Finsupp.single 1 1)
    (coeff_X_same 0)
    (by rw [coeff_X_zero_mul_X_one, ite_eq_right single_zero_add_single_one_ne_single_zero])
    (by rw [coeff_X_zero_mul_X_one, ite_eq_left rfl])

private lemma degreeOf_zero_X_zero_pos {F : Type*} [CommSemiring F] [Nontrivial F] :
    0 < (X 0 : MvPolynomial (Fin 2) F).degreeOf 0 := by
  rw [degreeOf_X_self]
  decide

private lemma degreeOf_zero_X_zero_mul_X_one_pos {F : Type*} [CommRing F] [IsDomain F] :
    0 < (X 0 * X 1 : MvPolynomial (Fin 2) F).degreeOf 0 := by
  rw [degreeOf_mul_X_of_ne _ (by decide : (0 : Fin 2) ≠ 1), degreeOf_X_self]
  decide

/-- Over every field `F`, the pair `p = ![X 0, X 0 * X 1]` in `MvPolynomial (Fin 2) F` satisfies
`0 < (p i).degreeOf 0` and `LinearIndependent F ![p 0, p 1]`, yet for every specialization
`α : Fin 1 → F` of the trailing variable, the univariate polynomials `specializeTail α (p 0)` and
`specializeTail α (p 1)` are linearly dependent over `F`. -/
theorem counterexample_projection_pair (F : Type*) [Field F] :
    ∃ p : Fin 2 → MvPolynomial (Fin 2) F,
      (∀ i, 0 < (p i).degreeOf 0) ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j → LinearIndependent F ![p i, p j]) ∧
      (∀ α : Fin 1 → F,
        ¬ LinearIndependent F ![specializeTail α (p 0), specializeTail α (p 1)]) := by
  let p : Fin 2 → MvPolynomial (Fin 2) F := ![X 0, X 0 * X 1]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact degreeOf_zero_X_zero_pos
    · exact degreeOf_zero_X_zero_mul_X_one_pos
  · intro i j hij
    have h01 : LinearIndependent F ![p 0, p 1] := linearIndependent_X_zero_X_zero_mul_X_one
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact linearIndependent_swap h01
    · exact absurd rfl hij
  · intro α
    have hpair : ![specializeTail α (p 0), specializeTail α (p 1)] =
        ![Polynomial.X, α 0 • Polynomial.X] := by
      ext i
      fin_cases i
      · simp [p]
      · simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, specializeTail_mul,
          specializeTail_X_zero]
        rw [← Fin.succ_zero_eq_one, specializeTail_X_succ, Polynomial.smul_eq_C_mul, mul_comm]
    rw [hpair]
    exact not_linearIndependent_pair_smul (α 0) Polynomial.X

/-- Over every field `F`, the triple `p = ![X 0, X 0 * X 1, X 0 + 1]` in `MvPolynomial (Fin 2) F`
is setwise coprime (`Ideal.span (Set.range p) = ⊤`), pairwise `F`-linearly independent, and has
positive degree in `X 0` in every entry, yet admits no specialization `α : Fin 1 → F` preserving
pairwise `F`-linear independence. -/
theorem counterexample_projection_coprime (F : Type*) [Field F] :
    ∃ p : Fin 3 → MvPolynomial (Fin 2) F,
      (∀ i, 0 < (p i).degreeOf 0) ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j → LinearIndependent F ![p i, p j]) ∧
      Ideal.span (Set.range p) = ⊤ ∧
      (∀ α : Fin 1 → F,
        ¬ ∀ ⦃i j : Fin 3⦄, i ≠ j →
          LinearIndependent F ![specializeTail α (p i), specializeTail α (p j)]) := by
  let p : Fin 3 → MvPolynomial (Fin 2) F := ![X 0, X 0 * X 1, X 0 + 1]
  have h01 : LinearIndependent F ![p 0, p 1] := linearIndependent_X_zero_X_zero_mul_X_one
  have h02 : LinearIndependent F ![p 0, p 2] :=
    linearIndependent_swap <|
      linearIndependent_pair_of_coeff 0 (Finsupp.single 0 1)
        (by simp [p])
        (coeff_zero_X 0)
        (coeff_X_same 0)
  have h12 : LinearIndependent F ![p 1, p 2] :=
    linearIndependent_pair_of_coeff (Finsupp.single 0 1 + Finsupp.single 1 1) 0
      (by simp [p])
      (by
        simp [p, coeff_X, coeff_one, single_zero_add_single_one_ne_single_zero.symm,
          single_zero_add_single_one_ne_zero.symm])
      (by simp [p])
  refine ⟨p, ?_, pairwise_linearIndependent_fin_three h01 h02 h12, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact degreeOf_zero_X_zero_pos
    · exact degreeOf_zero_X_zero_mul_X_one_pos
    · change 0 < (X 0 + 1 : MvPolynomial (Fin 2) F).degreeOf 0
      rw [← C_1, degreeOf_add_eq_of_degreeOf_lt]
      · exact degreeOf_zero_X_zero_pos
      · rw [degreeOf_C, degreeOf_X_self]; decide
  · rw [Ideal.eq_top_iff_one]
    have hp0 : p 0 ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨0, rfl⟩
    have hp2 : p 2 ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨2, rfl⟩
    have h1 : (1 : MvPolynomial (Fin 2) F) = p 2 - p 0 := by
      simp only [p, Matrix.cons_val, Matrix.cons_val_zero]
      ring
    rw [h1]
    exact Ideal.sub_mem _ hp2 hp0
  · intro α hall
    have hli := hall (by decide : (0 : Fin 3) ≠ 1)
    have hpair : ![specializeTail α (p 0), specializeTail α (p 1)] =
        ![Polynomial.X, α 0 • Polynomial.X] := by
      ext i
      fin_cases i
      · simp [p]
      · simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, specializeTail_mul,
          specializeTail_X_zero]
        rw [← Fin.succ_zero_eq_one, specializeTail_X_succ, Polynomial.smul_eq_C_mul, mul_comm]
    rw [hpair] at hli
    exact not_linearIndependent_pair_smul (α 0) Polynomial.X hli

/-- Over every field `F`, the triple `p = ![X 0 * X 1 + 1, X 0, X 1 + 1]` in
`MvPolynomial (Fin 2) F` is pairwise `F`-linearly independent with `0 < (p 0).degreeOf 0`,
`0 < (p 1).degreeOf 0`, and `(p 2).degreeOf 0 = 0`, and at `α = ![0]` the specialized pair
`![specializeTail α (p 0), specializeTail α (p 1)]` remains `F`-linearly independent, yet
`specializeTail α (p 0) = 1` drops to a nonzero constant and is linearly dependent over `F` with
every constant polynomial `Polynomial.C γ`. -/
theorem counterexample_section22_constant_drop (F : Type*) [Field F] :
    ∃ p : Fin 3 → MvPolynomial (Fin 2) F,
      0 < (p 0).degreeOf 0 ∧
      0 < (p 1).degreeOf 0 ∧
      (p 2).degreeOf 0 = 0 ∧
      (∀ ⦃i j : Fin 3⦄, i ≠ j → LinearIndependent F ![p i, p j]) ∧
      ∃ α : Fin 1 → F,
        LinearIndependent F ![specializeTail α (p 0), specializeTail α (p 1)] ∧
        specializeTail α (p 0) = 1 ∧
        ∀ γ : F, ¬ LinearIndependent F ![specializeTail α (p 0), Polynomial.C γ] := by
  let p : Fin 3 → MvPolynomial (Fin 2) F := ![X 0 * X 1 + 1, X 0, X 1 + 1]
  have h01 : LinearIndependent F ![p 0, p 1] :=
    linearIndependent_pair_of_coeff 0 (Finsupp.single 0 1)
      (by simp [p, coeff_X_zero_mul_X_one])
      (coeff_zero_X 0)
      (coeff_X_same 0)
  have h02 : LinearIndependent F ![p 0, p 2] :=
    linearIndependent_pair_of_coeff (Finsupp.single 0 1 + Finsupp.single 1 1) 0
      (by simp [p, coeff_one, single_zero_add_single_one_ne_zero.symm])
      (by
        simp [p, coeff_X, coeff_one, single_zero_add_single_one_ne_single_one.symm,
          single_zero_add_single_one_ne_zero.symm])
      (by simp [p])
  have h12 : LinearIndependent F ![p 1, p 2] :=
    linearIndependent_pair_of_coeff (Finsupp.single 0 1) 0
      (coeff_X_same 0)
      (by
        have h01_ne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 1 := by
          intro heq; have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simp at hv
        have h0_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro heq; have hv := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simp at hv
        simp [p, coeff_X, coeff_one, h01_ne, h0_ne])
      (by simp [p])
  have hsp0 : specializeTail (![0] : Fin 1 → F) (p 0) = 1 := by
    simp only [p, Matrix.cons_val_zero, specializeTail_add, specializeTail_mul,
      specializeTail_X_zero, specializeTail_one]
    rw [← Fin.succ_zero_eq_one, specializeTail_X_succ]
    simp
  have hsp1 : specializeTail (![0] : Fin 1 → F) (p 1) = Polynomial.X := by
    simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, specializeTail_X_zero]
  refine ⟨p, ?_, degreeOf_zero_X_zero_pos, ?_,
    pairwise_linearIndependent_fin_three h01 h02 h12, ![0], ?_, hsp0, ?_⟩
  · change 0 < (X 0 * X 1 + 1 : MvPolynomial (Fin 2) F).degreeOf 0
    rw [← C_1, degreeOf_add_eq_of_degreeOf_lt]
    · exact degreeOf_zero_X_zero_mul_X_one_pos
    · rw [degreeOf_C]
      exact degreeOf_zero_X_zero_mul_X_one_pos
  · change (X 1 + 1 : MvPolynomial (Fin 2) F).degreeOf 0 = 0
    have hle : (X 1 + 1 : MvPolynomial (Fin 2) F).degreeOf 0 ≤
        max ((X 1 : MvPolynomial (Fin 2) F).degreeOf 0)
          ((1 : MvPolynomial (Fin 2) F).degreeOf 0) :=
      degreeOf_add_le 0 _ _
    rw [degreeOf_X_of_ne (by decide : (0 : Fin 2) ≠ 1), ← C_1, degreeOf_C, max_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsp0, hsp1] at hc
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun f : Polynomial F ↦ f.coeff 0) hc
      simpa [Polynomial.smul_eq_C_mul] using h0
    have hc1 : c 1 = 0 := by
      have h1 := congrArg (fun f : Polynomial F ↦ f.coeff 1) hc
      simpa [hc0, Polynomial.smul_eq_C_mul] using h1
    intro i
    fin_cases i <;> assumption
  · intro γ
    have hpair : ![specializeTail (![0] : Fin 1 → F) (p 0), Polynomial.C γ] =
        ![1, γ • (1 : Polynomial F)] := by
      ext i
      fin_cases i
      · simp [hsp0]
      · simp [Polynomial.smul_eq_C_mul]
    rw [hpair]
    exact not_linearIndependent_pair_smul γ (1 : Polynomial F)

end Counterexamples

section RepairedProjection

/-- Over a characteristic-zero field `F`, the univariate Hasse Wronskian of
`![finSuccEquiv F n p₀, finSuccEquiv F n p₁]` is nonzero in `Polynomial (MvPolynomial (Fin n) F)`
if and only if their images over the function field `FractionRing (MvPolynomial (Fin n) F)` are
linearly independent. -/
theorem hasseWronskian_finSuccEquiv_ne_zero_iff_linearIndependent {F : Type*} [Field F]
    [CharZero F] {n : ℕ} (p₀ p₁ : MvPolynomial (Fin (n + 1)) F) :
    Polynomial.hasseWronskian ![finSuccEquiv F n p₀, finSuccEquiv F n p₁] ≠ 0 ↔
      LinearIndependent (FractionRing (MvPolynomial (Fin n) F))
        ![(finSuccEquiv F n p₀).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F))),
          (finSuccEquiv F n p₁).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F)))] := by
  let R := MvPolynomial (Fin n) F
  let K := FractionRing R
  let q : Fin 2 → Polynomial R := ![finSuccEquiv F n p₀, finSuccEquiv F n p₁]
  have hmap_eq :
      ![(finSuccEquiv F n p₀).map (algebraMap R K),
        (finSuccEquiv F n p₁).map (algebraMap R K)] =
        fun l : Fin 2 ↦ (q l).map (algebraMap R K) := by
    ext l
    fin_cases l <;> rfl
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hW_iff : Polynomial.hasseWronskian q ≠ 0 ↔
      Polynomial.hasseWronskian (fun l : Fin 2 ↦ (q l).map (algebraMap R K)) ≠ 0 := by
    rw [Polynomial.hasseWronskian_map, ne_eq, ne_eq, not_iff_not]
    constructor
    · intro h
      rw [h, Polynomial.map_zero]
    · intro h
      exact (Polynomial.map_injective (algebraMap R K) hinj) (by simpa using h)
  rw [hmap_eq, hW_iff]
  have : CharZero R := charZero_of_injective_ringHom (C_injective (Fin n) F)
  have : CharZero K := IsFractionRing.charZero R
  exact (Polynomial.linearIndependent_iff_hasseWronskian_ne_zero
    (g := fun l : Fin 2 ↦ (q l).map (algebraMap R K))).symm

/-- Over a characteristic-zero field `F`, given finitely many polynomials
`p : Fin k → MvPolynomial (Fin (n + 1)) F` each with `0 < (p i).degreeOf 0` and pairwise linearly
independent over the function field `FractionRing (MvPolynomial (Fin n) F)`, there exists a
specialization `α : Fin n → F` of the trailing variables such that every `specializeTail α (p i)`
retains positive degree, every distinct pair `![specializeTail α (p i), specializeTail α (p j)]`
is linearly independent over `F`, and evaluating `p i` at `Fin.cons y α` agrees with evaluating
`specializeTail α (p i)` at `y`. -/
theorem exists_eval_tail_pairwise_linearIndependent {F : Type*} [Field F] [CharZero F]
    {n k : ℕ} {p : Fin k → MvPolynomial (Fin (n + 1)) F}
    (hp_deg : ∀ i, 0 < (p i).degreeOf 0)
    (hp_ind : ∀ ⦃i j : Fin k⦄, i ≠ j →
      LinearIndependent (FractionRing (MvPolynomial (Fin n) F))
        ![(finSuccEquiv F n (p i)).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F))),
          (finSuccEquiv F n (p j)).map (algebraMap _ (FractionRing (MvPolynomial (Fin n) F)))]) :
    ∃ α : Fin n → F,
      (∀ i, 0 < (specializeTail α (p i)).natDegree) ∧
      (∀ ⦃i j : Fin k⦄, i ≠ j →
        LinearIndependent F ![specializeTail α (p i), specializeTail α (p j)]) ∧
      (∀ i (y : F), eval (Fin.cons y α) (p i) = (specializeTail α (p i)).eval y) := by
  let q : Fin k → Polynomial (MvPolynomial (Fin n) F) := fun i ↦ finSuccEquiv F n (p i)
  have hq_deg : ∀ i, 0 < (q i).natDegree := fun i ↦ by
    simpa only [q, natDegree_finSuccEquiv] using hp_deg i
  have hq_ne : ∀ i, q i ≠ 0 := fun i h0 ↦ by
    have hd := hq_deg i
    rw [h0, Polynomial.natDegree_zero] at hd
    exact Nat.lt_irrefl 0 hd
  have hW_ne : ∀ ⦃i j : Fin k⦄, i ≠ j →
      Polynomial.hasseWronskian ![q i, q j] ≠ 0 := fun i j hij ↦
    (hasseWronskian_finSuccEquiv_ne_zero_iff_linearIndependent (p i) (p j)).mpr (hp_ind hij)
  let Q : MvPolynomial (Fin n) F :=
    (∏ i : Fin k, (q i).leadingCoeff) *
      ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·),
        (Polynomial.hasseWronskian ![q i, q j]).leadingCoeff
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
    · exact Polynomial.leadingCoeff_ne_zero.mpr (hq_ne i)
    · have hij : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      exact Polynomial.leadingCoeff_ne_zero.mpr (hW_ne hij)
  have hex : ∃ α : Fin n → F, eval α Q ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hQ_ne (MvPolynomial.funext fun α ↦ by rw [hzero α, map_zero])
  obtain ⟨α, hα⟩ := hex
  have hα_prod₁ : (∏ i : Fin k, eval α (q i).leadingCoeff) ≠ 0 := by
    intro h0
    apply hα
    rw [map_mul, map_prod]
    simp only [h0, zero_mul]
  have hα_prod₂ : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (i < ·),
      eval α (Polynomial.hasseWronskian ![q i, q j]).leadingCoeff) ≠ 0 := by
    intro h0
    apply hα
    rw [map_mul, map_prod]
    simp_rw [map_prod]
    simp only [h0, mul_zero]
  have hlc_ne : ∀ i : Fin k, eval α (q i).leadingCoeff ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mp hα_prod₁ i (Finset.mem_univ i)
  have hW_lc_ne : ∀ i j : Fin k, i < j →
      eval α (Polynomial.hasseWronskian ![q i, q j]).leadingCoeff ≠ 0 := by
    intro i j hij
    have h1 := Finset.prod_ne_zero_iff.mp hα_prod₂ i (Finset.mem_univ i)
    exact Finset.prod_ne_zero_iff.mp h1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)
  refine ⟨α, ?_, ?_, ?_⟩
  · intro i
    have hnat : (specializeTail α (p i)).natDegree = (q i).natDegree := by
      rw [specializeTail_def]
      exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (eval α) (hlc_ne i)
    rw [hnat]
    exact hq_deg i
  · intro i j hij
    have hpair_lt : ∀ a b : Fin k, a < b →
        LinearIndependent F ![specializeTail α (p a), specializeTail α (p b)] := by
      intro a b hab
      refine Polynomial.linearIndependent_iff_hasseWronskian_ne_zero.mpr ?_
      have hmap_W : Polynomial.hasseWronskian ![specializeTail α (p a), specializeTail α (p b)] =
          (Polynomial.hasseWronskian ![q a, q b]).map (eval α) := by
        have hvec : ![specializeTail α (p a), specializeTail α (p b)] =
            fun l : Fin 2 ↦ Polynomial.map (eval α) (![q a, q b] l) := by
          ext l
          fin_cases l <;> simp [specializeTail_def, q]
        rw [hvec, Polynomial.hasseWronskian_map]
      rw [hmap_W]
      intro hW0
      have hc := congrArg
        (fun f : Polynomial F ↦ f.coeff (Polynomial.hasseWronskian ![q a, q b]).natDegree) hW0
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
      exact hW_lc_ne a b hab hc
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair_lt i j hlt
    · exact linearIndependent_swap (hpair_lt j i hgt)
  · intro i y
    exact (specializeTail_eval α (p i) y).symm

end RepairedProjection

end Papers.arxiv_2507_10163
