module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_03101.CantorOrder
public import Papers.arxiv_2505_03101.ModularGadgets

import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Compiled Hypotheses in `arXiv:2505.03101`

This module formalizes genuine-carrier counterexamples under standard Lean axioms showing that
four compiled lemmas in Chunlei Liu, "Multiplication of polynomials over the binary field"
(`arXiv:2505.03101`) are mathematically false as stated due to typographical errors in the
preprint source:

1. **Remaindering mechanism (`remainderingMechanism_counterexample`)**: the compiled index
   bound $0 \le i < 2^{l - 1}$ restricts only the first $2^{l - 1}$ coefficients instead of
   all $2^{2^{l - 1}}$ coefficients ($L = 1, m = 2, f = X, r = 0$).
2. **Interpolation mechanism (`interpolationMechanism_counterexample`)**: the compiled index
   bound $0 \le i < 2^{l - 1}$ omits the odd evaluation points, leaving $v_1$ unconstrained
   ($L = 2, m = 2, a = \beta(2), v_u = [u = 1], r = 0, f = 0$).
3. **Dividend reconstruction mechanism (`dividendReconstructionMechanism_counterexample`)**:
   the compiled index bound $0 \le i < 2^{l - 1}$ leaves $t_1$ unconstrained
   ($L = 1, m = 2, t_0 = 0, t_1 = 1, r = 0, f = X$).
4. **Multiplication mechanism (`multiplicationMechanism_counterexample`)**: the compiled
   evaluation hypothesis reads $h(\varpi_i) = f(\varpi_i) f(\varpi_i)$ instead of
   $f(\varpi_i) g(\varpi_i)$ ($L = 1, m = 1, f = 1, g = 0, h = 1$).

## Source correspondence

* Lemma 2.4 (`main.tex`, lines 141-149):
  `remainderingMechanism_counterexample`, `not_compiledRemainderingMechanism`.
* Lemma 3.1 (`main.tex`, lines 309-318):
  `interpolationMechanism_counterexample`, `not_compiledInterpolationMechanism`.
* Lemma 3.2 (`main.tex`, lines 323-332):
  `dividendReconstructionMechanism_counterexample`,
  `not_compiledDividendReconstructionMechanism`.
* Lemma 4.1 (`main.tex`, lines 401-406):
  `multiplicationMechanism_counterexample`, `not_compiledMultiplicationMechanism`.
-/

public section

namespace Papers.arxiv_2505_03101

open Polynomial

/-! ### Shared Witness Helpers -/

private lemma clog_two_two : Nat.clog 2 2 = 1 := by decide

private lemma basis_notMem_W {L : ℕ} {β : Fin (2 ^ L) → GF2Pow L} (hβ : IsCantorBasis L β)
    (i : Fin (2 ^ L)) : β i ∉ W L β i.val := by
  rw [W_eq_cantorSubspace hβ, mem_cantorSubspace_iff, hβ.frobDiff_iterate_eq_one]
  exact one_ne_zero

private lemma sum_fin_eq_two {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2)
    (F : ℕ → α) : (∑ i : Fin n, F i.val) = F 0 + F 1 := by
  subst hn
  exact Fin.sum_univ_two fun i ↦ F i.val

private lemma X_modByMonic_quad {K : Type*} [Field K] (c : K) :
    (X : K[X]) %ₘ (X ^ 2 - X - C c) = X := by
  have hsub : (X ^ 2 - X - C c : K[X]) = X ^ 2 - (X + C c) := by ring
  have hlt : (X + C c : K[X]).degree < (2 : ℕ) := by
    have hx : (X : K[X]).degree ≤ (1 : ℕ) := degree_X_le
    have hc : (C c : K[X]).degree ≤ (1 : ℕ) :=
      le_trans degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt_iff.mpr
      ⟨lt_of_le_of_lt hx (WithBot.coe_lt_coe.mpr one_lt_two),
       lt_of_le_of_lt hc (WithBot.coe_lt_coe.mpr one_lt_two)⟩)
  have hmon : (X ^ 2 - (X + C c) : K[X]).Monic := monic_X_pow_sub hlt
  have hdeg_sq : (X ^ 2 : K[X]).degree = (2 : ℕ) := degree_X_pow 2
  have hdeg : (X ^ 2 - (X + C c) : K[X]).degree = (2 : ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (hdeg_sq.symm ▸ hlt), hdeg_sq]
  rw [hsub, modByMonic_eq_self_iff hmon, hdeg, degree_X]
  exact WithBot.coe_lt_coe.mpr one_lt_two

/-! ### 1. Erratum: Remaindering Mechanism Index Bound -/

/-- Counterexample refuting the compiled remaindering mechanism statement whose coefficient
specification is restricted to $0 \le i < 2^{\lceil \log_2 m \rceil - 1}$ instead of
$0 \le i < 2^{2^{\lceil \log_2 m \rceil - 1}}$: for $L = 1, m = 2$, $f = X$, and $r = 0$, all
compiled hypotheses hold yet the reconstructed remainder at $j = 0$ is $0 \ne X$. -/
theorem remainderingMechanism_counterexample :
    ∃ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
      (f : Polynomial (GF2Pow L))
      (fhat : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) → Polynomial (GF2Pow L))
      (r : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) →
        Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → GF2Pow L),
      0 < L ∧ 1 < m ∧ m ≤ 2 ^ L ∧ IsCantorBasis L β ∧
        b ∈ W L β (2 ^ L) ∧ b ∉ W L β (m - 2 ^ (Nat.clog 2 m - 1)) ∧
        f.degree < (2 ^ m : ℕ) ∧
        f = ∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          X ^ i.val * (fhat i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X) ∧
        (∀ (i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          i.val < 2 ^ (Nat.clog 2 m - 1) → r i j = (fhat i).eval (b + varpi L β j.val)) ∧
        ¬ (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)), C (r i j) * X ^ i.val) =
            f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val))) := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis 1
  let b : GF2Pow 1 := β ⟨1, by decide⟩
  let f : Polynomial (GF2Pow 1) := X
  let fhat : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)) → Polynomial (GF2Pow 1) :=
    fun i ↦ if i.val = 0 then 0 else 1
  let r : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)) →
      Fin (2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1))) → GF2Pow 1 :=
    fun _ _ ↦ 0
  have h1 : 2 ^ (Nat.clog 2 2 - 1) = 1 := by rw [clog_two_two]; decide
  have h2 : 2 ^ 2 ^ (Nat.clog 2 2 - 1) = 2 := by rw [clog_two_two]; decide
  have hm1 : 2 - 2 ^ (Nat.clog 2 2 - 1) = 1 := by rw [clog_two_two]; decide
  refine ⟨1, 2, β, b, f, fhat, r, Nat.one_pos, one_lt_two, le_rfl, hβ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_W_of_lt β (by decide)
  · rw [hm1]
    exact basis_notMem_W hβ ⟨1, by decide⟩
  · simp [f]
  · have hsum : (∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)),
        X ^ i.val * (fhat i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) =
        X ^ 0 * ((if (0 : ℕ) = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) +
        X ^ 1 * ((if (1 : ℕ) = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) :=
      sum_fin_eq_two h2 fun k ↦
        X ^ k * ((if k = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X))
    rw [hsum]
    simp [f]
  · intro i j hi
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hi h1)
    simp only [r, fhat, hi0, ↓reduceIte, eval_zero]
  · intro hall
    let j0 : Fin (2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1))) := ⟨0, Nat.two_pow_pos _⟩
    have hj0 := hall j0
    have hlhs : (∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)), C (r i j0) * X ^ i.val) = 0 := by
      rw [← polyOfVec_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [r]
    rw [hlhs, h2] at hj0
    dsimp only [f] at hj0
    rw [X_modByMonic_quad] at hj0
    exact X_ne_zero hj0.symm

/-- Direct universal falsity of the compiled remaindering mechanism statement. -/
theorem not_compiledRemainderingMechanism :
    ¬ ∀ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
      (f : Polynomial (GF2Pow L))
      (fhat : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) → Polynomial (GF2Pow L))
      (r : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) →
        Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → GF2Pow L),
      0 < L → 1 < m → m ≤ 2 ^ L → IsCantorBasis L β →
        b ∈ W L β (2 ^ L) → b ∉ W L β (m - 2 ^ (Nat.clog 2 m - 1)) →
        f.degree < (2 ^ m : ℕ) →
        f = ∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          X ^ i.val * (fhat i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X) →
        (∀ (i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          i.val < 2 ^ (Nat.clog 2 m - 1) → r i j = (fhat i).eval (b + varpi L β j.val)) →
        ∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)), C (r i j) * X ^ i.val) =
            f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val)) := by
  intro hall
  obtain ⟨L, m, β, b, f, fhat, r, hL, hm1, hmL, hβ, hb1, hb2, hfdeg, hgm, hr, hneq⟩ :=
    remainderingMechanism_counterexample
  exact hneq (hall L m β b f fhat r hL hm1 hmL hβ hb1 hb2 hfdeg hgm hr)

/-! ### 2. Erratum: Interpolation Mechanism Index Bound -/

/-- Counterexample refuting the compiled interpolation mechanism statement whose evaluation
hypothesis is restricted to $0 \le i < 2^{\lceil \log_2 m \rceil - 1}$ instead of
$0 \le i < 2^{2^{\lceil \log_2 m \rceil - 1}}$: for $L = 2, m = 2$, $a = \beta(2)$,
$v_u = [u = 1]$, $r = 0$, $f = 0$, all compiled hypotheses hold yet $f(a + \varpi_1) \ne 1$. -/
theorem interpolationMechanism_counterexample :
    ∃ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a b : GF2Pow L)
      (v : Fin (2 ^ m) → GF2Pow L)
      (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
      (f : Polynomial (GF2Pow L)),
      0 < L ∧ 1 < m ∧ m ≤ 2 ^ L ∧ IsCantorBasis L β ∧
        a ∈ W L β (2 ^ L) ∧ a ∉ W L β m ∧
        b = a ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - a ∧
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (r j).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) ∧
        (∀ (i : Fin (2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          ∃ hij : i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1) < 2 ^ m,
            (r j).eval (a + varpi L β (j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1)) + varpi L β i.val) =
              v ⟨i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1), hij⟩) ∧
        f.degree < (2 ^ m : ℕ) ∧
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val)) = r j) ∧
        ¬ (∀ u : Fin (2 ^ m), f.eval (a + varpi L β u.val) = v u) := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis 2
  let a : GF2Pow 2 := β ⟨2, by decide⟩
  let b : GF2Pow 2 := a ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - a
  let v : Fin (2 ^ 2) → GF2Pow 2 := fun u ↦ if u.val = 1 then 1 else 0
  let r : Fin (2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1))) → Polynomial (GF2Pow 2) := fun _ ↦ 0
  let f : Polynomial (GF2Pow 2) := 0
  have h1 : 2 ^ (Nat.clog 2 2 - 1) = 1 := by rw [clog_two_two]; decide
  have h2 : 2 ^ 2 ^ (Nat.clog 2 2 - 1) = 2 := by rw [clog_two_two]; decide
  have hj2 : 2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1)) = 2 := by rw [clog_two_two]; decide
  refine ⟨2, 2, β, a, b, v, r, f, by decide, one_lt_two, by decide, hβ, ?_, ?_, rfl, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact mem_W_of_lt β (by decide)
  · exact basis_notMem_W hβ ⟨2, by decide⟩
  · intro j
    simp only [r, degree_zero]
    exact WithBot.bot_lt_coe _
  · intro i j
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq i.isLt h1)
    have hjlt : j.val < 2 := lt_of_lt_of_eq j.isLt hj2
    have hij : i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 2 - 1) < 2 ^ 2 := by
      rw [hi0, h2]
      omega
    have hne : i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 2 - 1) ≠ 1 := by
      rw [hi0, h2]
      omega
    refine ⟨hij, ?_⟩
    simp [r, v, hne]
  · simp only [f, degree_zero]
    exact WithBot.bot_lt_coe _
  · intro j
    simp [f, r]
  · intro hall
    have h1u := hall ⟨1, by decide⟩
    simp [f, v] at h1u

/-- Direct universal falsity of the compiled interpolation mechanism statement. -/
theorem not_compiledInterpolationMechanism :
    ¬ ∀ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (a b : GF2Pow L)
      (v : Fin (2 ^ m) → GF2Pow L)
      (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
      (f : Polynomial (GF2Pow L)),
      0 < L → 1 < m → m ≤ 2 ^ L → IsCantorBasis L β →
        a ∈ W L β (2 ^ L) → a ∉ W L β m →
        b = a ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - a →
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (r j).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) →
        (∀ (i : Fin (2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          ∃ hij : i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1) < 2 ^ m,
            (r j).eval (a + varpi L β (j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1)) + varpi L β i.val) =
              v ⟨i.val + j.val * 2 ^ 2 ^ (Nat.clog 2 m - 1), hij⟩) →
        f.degree < (2 ^ m : ℕ) →
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val)) = r j) →
        ∀ u : Fin (2 ^ m), f.eval (a + varpi L β u.val) = v u := by
  intro hall
  obtain ⟨L, m, β, a, b, v, r, f, hL, hm1, hmL, hβ, ha1, ha2, hb, hrdeg, hreval, hfdeg, hmod,
    hneq⟩ := interpolationMechanism_counterexample
  exact hneq (hall L m β a b v r f hL hm1 hmL hβ ha1 ha2 hb hrdeg hreval hfdeg hmod)

/-! ### 3. Erratum: Dividend Reconstruction Mechanism Index Bound -/

/-- Counterexample refuting the compiled dividend reconstruction mechanism statement whose
interpolant specification is restricted to $0 \le i < 2^{\lceil \log_2 m \rceil - 1}$ instead of
$0 \le i < 2^{2^{\lceil \log_2 m \rceil - 1}}$: for $L = 1, m = 2$, $r = 0$, $t_0 = 0$, $t_1 = 1$,
and $f = X$, all compiled hypotheses hold yet $f \bmod (X^2 - X - b) = X \ne 0$. -/
theorem dividendReconstructionMechanism_counterexample :
    ∃ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
      (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
      (t : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) → Polynomial (GF2Pow L))
      (f : Polynomial (GF2Pow L)),
      0 < L ∧ 1 < m ∧ m ≤ 2 ^ L ∧ IsCantorBasis L β ∧
        b ∈ W L β (2 ^ L) ∧ b ∉ W L β (m - 2 ^ (Nat.clog 2 m - 1)) ∧
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (r j).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) ∧
        (∀ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          i.val < 2 ^ (Nat.clog 2 m - 1) →
          (t i).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) ∧
        (∀ (i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          i.val < 2 ^ (Nat.clog 2 m - 1) →
          (t i).eval (b + varpi L β j.val) = (r j).coeff i.val) ∧
        f = ∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          X ^ i.val * (t i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X) ∧
        ¬ (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val)) = r j) := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis 1
  let b : GF2Pow 1 := β ⟨1, by decide⟩
  let r : Fin (2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1))) → Polynomial (GF2Pow 1) := fun _ ↦ 0
  let t : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)) → Polynomial (GF2Pow 1) :=
    fun i ↦ if i.val = 0 then 0 else 1
  let f : Polynomial (GF2Pow 1) := X
  have h1 : 2 ^ (Nat.clog 2 2 - 1) = 1 := by rw [clog_two_two]; decide
  have h2 : 2 ^ 2 ^ (Nat.clog 2 2 - 1) = 2 := by rw [clog_two_two]; decide
  have hm1 : 2 - 2 ^ (Nat.clog 2 2 - 1) = 1 := by rw [clog_two_two]; decide
  refine ⟨1, 2, β, b, r, t, f, Nat.one_pos, one_lt_two, le_rfl, hβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_W_of_lt β (by decide)
  · rw [hm1]
    exact basis_notMem_W hβ ⟨1, by decide⟩
  · intro j
    simp only [r, degree_zero]
    exact WithBot.bot_lt_coe _
  · intro i hi
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hi h1)
    simp only [t, hi0, ↓reduceIte, degree_zero]
    exact WithBot.bot_lt_coe _
  · intro i j hi
    have hi0 : i.val = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq hi h1)
    simp only [t, r, hi0, ↓reduceIte, eval_zero, coeff_zero]
  · have hsum : (∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 2 - 1)),
        X ^ i.val * (t i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) =
        X ^ 0 * ((if (0 : ℕ) = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) +
        X ^ 1 * ((if (1 : ℕ) = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X)) :=
      sum_fin_eq_two h2 fun k ↦
        X ^ k * ((if k = 0 then (0 : (GF2Pow 1)[X]) else 1).comp
          (X ^ 2 ^ 2 ^ (Nat.clog 2 2 - 1) - X))
    rw [hsum]
    simp [f]
  · intro hall
    let j0 : Fin (2 ^ (2 - 2 ^ (Nat.clog 2 2 - 1))) := ⟨0, Nat.two_pow_pos _⟩
    have hj0 := hall j0
    rw [h2] at hj0
    dsimp only [f, r] at hj0
    rw [X_modByMonic_quad] at hj0
    exact X_ne_zero hj0

/-- Direct universal falsity of the compiled dividend reconstruction mechanism statement. -/
theorem not_compiledDividendReconstructionMechanism :
    ¬ ∀ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (b : GF2Pow L)
      (r : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))) → Polynomial (GF2Pow L))
      (t : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)) → Polynomial (GF2Pow L))
      (f : Polynomial (GF2Pow L)),
      0 < L → 1 < m → m ≤ 2 ^ L → IsCantorBasis L β →
        b ∈ W L β (2 ^ L) → b ∉ W L β (m - 2 ^ (Nat.clog 2 m - 1)) →
        (∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          (r j).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) →
        (∀ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          i.val < 2 ^ (Nat.clog 2 m - 1) →
          (t i).degree < (2 ^ 2 ^ (Nat.clog 2 m - 1) : ℕ)) →
        (∀ (i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)))
          (j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1)))),
          i.val < 2 ^ (Nat.clog 2 m - 1) →
          (t i).eval (b + varpi L β j.val) = (r j).coeff i.val) →
        f = ∑ i : Fin (2 ^ 2 ^ (Nat.clog 2 m - 1)),
          X ^ i.val * (t i).comp (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X) →
        ∀ j : Fin (2 ^ (m - 2 ^ (Nat.clog 2 m - 1))),
          f %ₘ (X ^ 2 ^ 2 ^ (Nat.clog 2 m - 1) - X - C (b + varpi L β j.val)) = r j := by
  intro hall
  obtain ⟨L, m, β, b, r, t, f, hL, hm1, hmL, hβ, hb1, hb2, hrdeg, htdeg, hteval, hgm, hneq⟩ :=
    dividendReconstructionMechanism_counterexample
  exact hneq (hall L m β b r t f hL hm1 hmL hβ hb1 hb2 hrdeg htdeg hteval hgm)

/-! ### 4. Erratum: Multiplication Mechanism Evaluation Formula -/

/-- Counterexample refuting the compiled multiplication mechanism statement whose evaluation
condition equates $h(\varpi_i)$ with $f(\varpi_i) f(\varpi_i)$ instead of
$f(\varpi_i) g(\varpi_i)$: for $L = 1, m = 1$, $f = 1$, $g = 0$, and $h = 1$, all compiled
hypotheses hold yet $h = 1 \ne 0 = f g$. -/
theorem multiplicationMechanism_counterexample :
    ∃ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (f g h : Polynomial (GF2Pow L)),
      0 < L ∧ 1 < m + 1 ∧ m + 1 ≤ 2 ^ L ∧ IsCantorBasis L β ∧
        f.degree < (2 ^ m : ℕ) ∧ g.degree < (2 ^ m : ℕ) ∧ h.degree < (2 ^ (m + 1) : ℕ) ∧
        (∀ i : Fin (2 ^ (m + 1)),
          h.eval (varpi L β i.val) = f.eval (varpi L β i.val) * f.eval (varpi L β i.val)) ∧
        h ≠ f * g := by
  obtain ⟨β, hβ⟩ := exists_cantorBasis 1
  refine ⟨1, 1, β, 1, 0, 1, Nat.one_pos, one_lt_two, le_rfl, hβ, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp only [degree_zero]
    exact WithBot.bot_lt_coe _
  · simp
  · intro i
    simp
  · simp

/-- Direct universal falsity of the compiled multiplication mechanism statement. -/
theorem not_compiledMultiplicationMechanism :
    ¬ ∀ (L m : ℕ) (β : Fin (2 ^ L) → GF2Pow L) (f g h : Polynomial (GF2Pow L)),
      0 < L → 1 < m + 1 → m + 1 ≤ 2 ^ L → IsCantorBasis L β →
        f.degree < (2 ^ m : ℕ) → g.degree < (2 ^ m : ℕ) → h.degree < (2 ^ (m + 1) : ℕ) →
        (∀ i : Fin (2 ^ (m + 1)),
          h.eval (varpi L β i.val) = f.eval (varpi L β i.val) * f.eval (varpi L β i.val)) →
        h = f * g := by
  intro hall
  obtain ⟨L, m, β, f, g, h, hL, hm1, hmL, hβ, hf, hg, hh, heval, hneq⟩ :=
    multiplicationMechanism_counterexample
  exact hneq (hall L m β f g h hL hm1 hmL hβ hf hg hh heval)

end Papers.arxiv_2505_03101
