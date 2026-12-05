module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24839.GlobalFamilies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: The Sibling Permutation `κ = γ_0 + γ_2 + γ_4`

Formalizes Section 4 of Kriepke and Kyureghyan (`arXiv:2509.24839v1`), studying
$\kappa = \gamma_0 + \gamma_2 + \gamma_4 = \psi([1 + X + X^2])$ on $\mathbb{F}_2^n$:

- **Definition, coordinate formula, and complementing landscape**:
  - `kappa`: $\kappa = \gamma_0 + \gamma_2 + \gamma_4$, with `kappa_eq_evalGammas`, `kappa_apply`,
    and `shiftLeft_kappa`.
  - `kappaComplementingLandscape` & `kappa_flip_iff_complementingLandscape`: coordinatewise bit-flip
    characterization $*011 \lor *01{-}0 \lor *0001$.
- **Lemma 8** (`lem:1+x+x^2_permutation`):
  - `xiMinSet_kappa`: $\xi(\kappa) = \{6\}$.
  - `bijective_kappa_iff`: $\kappa : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is a permutation if and
    only if $6 \nmid n$.
- **Explicit inverses (Lemmas 9 & 10, Table 1)**:
  - `polyP3k`: $P_0 = 0$ and $P_{3k}(X) = (1 + X)\sum_{j=0}^{k-1} X^{3j}$, satisfying
    $(1 + X + X^2)P_{3k}(X) = 1 + X^{3k}$ (`one_add_X_add_X_sq_mul_polyP3k`),
    `natDegree_polyP3k`, and `polyP3k_coeff`.
  - **Lemma 9** (`lem:1+x+x^2_inverse_n_odd`, `quotMk_odd_kappa_inv`,
    `quotMk_odd_kappa_inv_mod_one`, `natDegree_odd_kappa_inv_lt`, `invFun_kappa_of_odd`,
    `invFun_kappa_five`): explicit inverse of $\kappa$ for odd $n \ge 1$, recovering
    $\kappa^{-1} = \chi$ on $\mathbb{F}_2^5$.
  - **Lemma 10** (`lem:1+x+x^2_inverse_n_even`, `invFun_kappa_of_even_mod_two`,
    `invFun_kappa_of_even_mod_four`, `invFun_kappa_of_even`): explicit inverse of $\kappa$ for
    even $n \ge 2$ with $6 \nmid n$, together with coefficient pattern and palindrome theorems
    (`kappa_inv_even_mod_two_coeff`, `kappa_inv_even_mod_two_palindrome`,
    `kappa_inv_even_mod_four_coeff`, `kappa_inv_even_mod_four_palindrome`) and `table1_n8`,
    `table1_n10`, `table1_n14`, `table1_n16`.
- **Theorem 4 & Open Problem 1**:
  - `vecAlgebraicDegree_kappa`: for $n \ge 4$, $\deg(\kappa) = 3$.
  - `vecAlgebraicDegree_invFun_kappa_of_even`, `vecAlgebraicDegree_invFun_kappa_of_odd_mod_one`,
    `vecAlgebraicDegree_invFun_kappa_of_odd_mod_three`,
    `vecAlgebraicDegree_invFun_kappa_of_odd_mod_five`, and `theorem4_kappa`: permutation criterion,
    explicit inverse, and exact algebraic degrees of $\kappa$ and $\kappa^{-1}$ for $n \ge 4$.
  - `not_bijective_kappa_six`: counterexample at $n = 6$ for the source degree table's inclusion
    of $n \equiv 0 \pmod 6$ for $\kappa^{-1}$.
  - `not_openProblem1_at_five`, `not_openProblem1`,
    `differentialUniformity_kappa_five_eq_eight`, and `RepairedOpenProblem1`: disproof of Open
    Problem 1 at $n = 5$ (where $\delta(\kappa) = 8 \ne 2^3 - 2^0 = 7$) and statement of the
    repaired conjecture for $n \ge 6$.

## Main declarations

- `Papers.«arxiv-2509.24839».kappa`: $\kappa = \gamma_0 + \gamma_2 + \gamma_4$.
- `Papers.«arxiv-2509.24839».bijective_kappa_iff`: Lemma 8 (`lem:1+x+x^2_permutation`).
- `Papers.«arxiv-2509.24839».kappa_flip_iff_complementingLandscape`: complementing landscape
  $*011 \lor *01{-}0 \lor *0001$.
- `Papers.«arxiv-2509.24839».polyP3k`: auxiliary polynomials $P_{3k}$.
- `Papers.«arxiv-2509.24839».invFun_kappa_of_odd`, `Papers.«arxiv-2509.24839».invFun_kappa_of_even`:
  Lemmas 9 and 10.
- `Papers.«arxiv-2509.24839».vecAlgebraicDegree_kappa`,
  `Papers.«arxiv-2509.24839».theorem4_kappa`: Theorem 4.
- `Papers.«arxiv-2509.24839».not_bijective_kappa_six`: counterexample at $n = 6$.
- `Papers.«arxiv-2509.24839».not_openProblem1_at_five`,
  `Papers.«arxiv-2509.24839».differentialUniformity_kappa_five_eq_eight`,
  `Papers.«arxiv-2509.24839».RepairedOpenProblem1`: Open Problem 1 disproof at $n = 5$ and repair.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 4
  (Lemma 8, Complementing Landscape, Lemmas 9–10, Table 1, Theorem 4, and Open Problem 1).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma poly_two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_neg_eq' (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-! ### Definition, Coordinate Formula, Lemma 8, and Complementing Landscape -/

section DefinitionAndLemma8

/-- The shift-invariant function $\kappa = \gamma_0 + \gamma_2 + \gamma_4 = \psi([1 + X + X^2])$
on $\mathbb{F}_2^n$. -/
def kappa (n : ℕ) : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  gamma n 0 + gamma n 2 + gamma n 4

/-- Definitional unfolding of `kappa`. -/
lemma kappa_def (n : ℕ) : kappa n = gamma n 0 + gamma n 2 + gamma n 4 := rfl

/-- Polynomial evaluation representation $\kappa = \psi([1 + X + X^2])$. -/
theorem kappa_eq_evalGammas (n : ℕ) : kappa n = evalGammas n (1 + X + X ^ 2) := by
  rw [kappa_def, map_add, map_add, evalGammas_one, evalGammas_X, evalGammas_X_pow]

/-- Shift-invariance of `kappa`: `shiftLeft n (kappa n x) = kappa n (shiftLeft n x)`. -/
theorem shiftLeft_kappa (n : ℕ) (x : Fin n → ZMod 2) :
    shiftLeft n (kappa n x) = kappa n (shiftLeft n x) := by
  ext i
  simp only [kappa_def, Pi.add_apply, shiftLeft_apply, ← shiftLeft_gamma]

/-- Coordinate formula for `kappa`:
$\kappa(x)_i = x_i + (1 + x_{i+1})x_{i+2} + (1 + x_{i+1})(1 + x_{i+3})x_{i+4}$. -/
theorem kappa_apply (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    kappa n x i =
      x i +
        (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) *
          x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ +
        (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) *
          (1 + x ⟨(i.val + 3) % n, Nat.mod_lt _ i.pos⟩) *
          x ⟨(i.val + 4) % n, Nat.mod_lt _ i.pos⟩ := by
  simp only [kappa_def, Pi.add_apply, gamma_zero, id_eq]
  have hg2 : gamma n 2 x i =
      (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) *
        x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ := by
    conv_lhs => rw [show (2 : ℕ) = 2 * 1 from rfl, gamma_two_mul_apply, Finset.prod_range_one]
    simp only [mul_zero, zero_add]
    ring
  have hg4 : gamma n 4 x i =
      (1 + x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) *
        (1 + x ⟨(i.val + 3) % n, Nat.mod_lt _ i.pos⟩) *
        x ⟨(i.val + 4) % n, Nat.mod_lt _ i.pos⟩ := by
    conv_lhs =>
      rw [show (4 : ℕ) = 2 * 2 from rfl, gamma_two_mul_apply, Finset.prod_range_succ,
        Finset.prod_range_one]
    simp only [mul_zero, zero_add, show 2 * 1 + 1 = 3 from rfl]
    ring
  rw [hg2, hg4]

/-- Minimal generating set $\xi(\kappa) = \{6\}$ of non-invertible block lengths for $\kappa$. -/
theorem xiMinSet_kappa : xiMinSet kappa = {6} := by
  have hkappa : kappa = fun n ↦ evalGammas n ((1 + X + X ^ 2) ^ 1) := by
    ext n x i
    rw [pow_one, ← kappa_eq_evalGammas]
  rw [hkappa, xiMinSet_evalGammas_of_irreducible_pow irreducible_one_add_X_add_X_sq
    (by simp) le_rfl, polyOrder_one_add_X_add_X_sq]

/-- For $n \ge 1$,
$\kappa = \gamma_0 + \gamma_2 + \gamma_4$ is a permutation on $\mathbb{F}_2^n$ if and only if
$6 \nmid n$. -/
theorem bijective_kappa_iff {n : ℕ} (hn : 0 < n) :
    Function.Bijective (kappa n) ↔ ¬ (6 ∣ n) := by
  have hgen : IsGenSetForNonInv kappa {6} := by
    have hclosed : ∀ d m, 0 < d → d ∣ m → d ∉ invSet kappa → m ∉ invSet kappa := by
      intro d m hd hdm hdnot ⟨hmpos, hmbij⟩
      refine hdnot ⟨hd, ?_⟩
      rw [kappa_eq_evalGammas] at hmbij ⊢
      exact bijective_evalGammas_of_dvd hd hmpos hdm hmbij
    have hg := isGenSetForNonInv_xiMinSet_of_closed kappa hclosed
    rwa [xiMinSet_kappa] at hg
  have h := hgen.2 n hn
  simp only [mem_invSet_iff, hn, true_and, Set.mem_singleton_iff, exists_eq_left] at h
  tauto

/-- Counterexample at $n = 6$: $\kappa : \mathbb{F}_2^6 \to \mathbb{F}_2^6$ is not a permutation.
This refutes the inclusion of $n \equiv 0 \pmod 6$ in the degree table of $\kappa^{-1}$ in
Theorem 4 of the source paper. -/
theorem not_bijective_kappa_six : ¬ Function.Bijective (kappa 6) :=
  (bijective_kappa_iff (by decide : 0 < 6)).not.mpr (by decide : ¬ ¬ (6 ∣ 6))

/-- The complementing landscape $*011 \lor *01{-}0 \lor *0001$ on four consecutive bits
$(b_1, b_2, b_3, b_4) = (x_{i+1}, x_{i+2}, x_{i+3}, x_{i+4})$. -/
def kappaComplementingLandscape (b₁ b₂ b₃ b₄ : ZMod 2) : Prop :=
  (b₁ = 0 ∧ b₂ = 1 ∧ b₃ = 1) ∨
    (b₁ = 0 ∧ b₂ = 1 ∧ b₄ = 0) ∨
    (b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 ∧ b₄ = 1)

/-- Definitional unfolding of `kappaComplementingLandscape`. -/
lemma kappaComplementingLandscape_def (b₁ b₂ b₃ b₄ : ZMod 2) :
    kappaComplementingLandscape b₁ b₂ b₃ b₄ =
      ((b₁ = 0 ∧ b₂ = 1 ∧ b₃ = 1) ∨
        (b₁ = 0 ∧ b₂ = 1 ∧ b₄ = 0) ∨
        (b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 ∧ b₄ = 1)) := rfl

private lemma zmod2_eq_zero_or_one' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **Complementing Landscape of $\kappa$**: for every $n \ge 1$, $x \in \mathbb{F}_2^n$, and
coordinate $i \in \mathrm{Fin}\,n$, the bit $x_i$ is flipped ($\kappa(x)_i \ne x_i$) if and only
if $(x_{i+1}, x_{i+2}, x_{i+3}, x_{i+4})$ matches $*011 \lor *01{-}0 \lor *0001$. -/
theorem kappa_flip_iff_complementingLandscape (n : ℕ) (x : Fin n → ZMod 2) (i : Fin n) :
    kappa n x i ≠ x i ↔
      kappaComplementingLandscape
        (x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩)
        (x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩)
        (x ⟨(i.val + 3) % n, Nat.mod_lt _ i.pos⟩)
        (x ⟨(i.val + 4) % n, Nat.mod_lt _ i.pos⟩) := by
  rw [kappa_apply, kappaComplementingLandscape_def]
  generalize x i = b₀
  generalize x ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ = b₁
  generalize x ⟨(i.val + 2) % n, Nat.mod_lt _ i.pos⟩ = b₂
  generalize x ⟨(i.val + 3) % n, Nat.mod_lt _ i.pos⟩ = b₃
  generalize x ⟨(i.val + 4) % n, Nat.mod_lt _ i.pos⟩ = b₄
  rcases zmod2_eq_zero_or_one' b₀ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₃ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one' b₄ with rfl | rfl <;> decide

end DefinitionAndLemma8

/-! ### Auxiliary Polynomials `P_{3k}` and Factorizations of `1 + X^{3k}` -/

section PolyP3k

/-- Auxiliary polynomial $P_{3k} \in \mathbb{F}_2[X]$, defined by $P_0 = 0$ and
$P_{3k}(X) = (1 + X)\sum_{j=0}^{k-1} X^{3j}$ for $k \ge 1$. -/
noncomputable def polyP3k (k : ℕ) : (ZMod 2)[X] :=
  (1 + X) * ∑ j ∈ Finset.range k, X ^ (3 * j)

/-- Definitional unfolding of `polyP3k`. -/
lemma polyP3k_def (k : ℕ) :
    polyP3k k = (1 + X) * ∑ j ∈ Finset.range k, X ^ (3 * j) := rfl

/-- Base value $P_0 = 0$. -/
@[simp] lemma polyP3k_zero : polyP3k 0 = 0 := by
  simp [polyP3k_def]

/-- Step recurrence $P_{3(k+1)}(X) = P_{3k}(X) + (1 + X)X^{3k}$. -/
lemma polyP3k_succ (k : ℕ) :
    polyP3k (k + 1) = polyP3k k + (1 + X) * X ^ (3 * k) := by
  rw [polyP3k_def, Finset.sum_range_succ, mul_add, ← polyP3k_def]

/-- Key polynomial identity $(1 + X + X^2) P_{3k}(X) = 1 + X^{3k}$ for all $k \ge 0$ in
$\mathbb{F}_2[X]$. -/
theorem one_add_X_add_X_sq_mul_polyP3k (k : ℕ) :
    (1 + X + X ^ 2 : (ZMod 2)[X]) * polyP3k k = 1 + X ^ (3 * k) := by
  induction k with
  | zero =>
    rw [polyP3k_zero, mul_zero, mul_zero, pow_zero]
    exact sub_eq_zero.mp (by
      calc (0 : (ZMod 2)[X]) - (1 + 1) = -(2 * 1) := by ring
        _ = 0 := by rw [poly_two_eq_zero', zero_mul, neg_zero])
  | succ k ih =>
    rw [polyP3k_succ, mul_add, ih]
    apply sub_eq_zero.mp
    calc ((1 + X ^ (3 * k)) + (1 + X + X ^ 2) * ((1 + X) * X ^ (3 * k)) : (ZMod 2)[X]) -
          (1 + X ^ (3 * (k + 1)))
        = (1 + X ^ (3 * k)) + (1 + X ^ 3 + 2 * (X + X ^ 2)) * X ^ (3 * k) -
            (1 + X ^ (3 * k + 3)) := by ring
      _ = 2 * X ^ (3 * k) := by
          rw [poly_two_eq_zero', zero_mul, add_zero, pow_add]
          ring_nf
          rw [poly_two_eq_zero', mul_zero]
      _ = 0 := by rw [poly_two_eq_zero', zero_mul]

/-- Constant term $P_{3k}(0) = 1$ for all $k \ge 1$. -/
@[simp] lemma polyP3k_eval_zero {k : ℕ} (hk : 1 ≤ k) : (polyP3k k).eval 0 = 1 := by
  have h := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) (one_add_X_add_X_sq_mul_polyP3k k)
  simp only [eval_mul, eval_add, eval_one, eval_pow, eval_X] at h
  have hk0 : 3 * k ≠ 0 := by omega
  rw [zero_pow hk0, zero_pow (by decide : 2 ≠ 0), add_zero, add_zero, one_mul] at h
  exact h

/-- Non-vanishing $P_{3k} \ne 0$ for all $k \ge 1$. -/
lemma polyP3k_ne_zero {k : ℕ} (hk : 1 ≤ k) : polyP3k k ≠ 0 := by
  intro h
  have h0 := polyP3k_eval_zero hk
  rw [h, eval_zero] at h0
  exact absurd h0 (by decide)

/-- Degree formula $\deg P_{3k} = 3k - 2$ for all $k \ge 1$. -/
theorem natDegree_polyP3k {k : ℕ} (hk : 1 ≤ k) : (polyP3k k).natDegree = 3 * k - 2 := by
  have h1 : (1 + X + X ^ 2 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
    simp at this
  have h2 : polyP3k k ≠ 0 := polyP3k_ne_zero hk
  have hmul := congrArg natDegree (one_add_X_add_X_sq_mul_polyP3k k)
  rw [natDegree_mul h1 h2] at hmul
  have hdeg1 : (1 + X + X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by
    have h1X : (1 + X : (ZMod 2)[X]).natDegree ≤ 1 := (natDegree_add_le 1 X).trans (by simp)
    have hlt : (1 + X : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by
      rw [natDegree_X_pow]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hdeg_rhs : (1 + X ^ (3 * k) : (ZMod 2)[X]).natDegree = 3 * k := by
    have hlt : (1 : (ZMod 2)[X]).natDegree < (X ^ (3 * k) : (ZMod 2)[X]).natDegree := by
      rw [natDegree_one, natDegree_X_pow]
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  rw [hdeg1, hdeg_rhs] at hmul
  omega

/-- Explicit coefficient pattern of $P_{3k}$: for $i < 3k$, the coefficient of $X^i$ in $P_{3k}$ is
$0$ if and only if $i \equiv 2 \pmod 3$, and for $i \ge 3k$ the coefficient is $0$. -/
theorem polyP3k_coeff (k i : ℕ) :
    (polyP3k k).coeff i = if i < 3 * k then (if i % 3 = 2 then 0 else 1) else 0 := by
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    rw [polyP3k_succ]
    have hexp : (1 + X : (ZMod 2)[X]) * X ^ (3 * k) = X ^ (3 * k) + X ^ (3 * k + 1) := by ring
    rw [hexp, coeff_add, coeff_add, ih, coeff_X_pow, coeff_X_pow]
    split_ifs <;> first | omega | decide

end PolyP3k

/-! ### Lemma 9: Inverse of `κ` for Odd `n` -/

section InverseOdd

/-- Quotient inverse identity in $\mathbb{F}_2[X]/(X^{(n+1)/2})$: for odd $n \ge 1$
and $k = (n + 5) / 6$, $(1 + X + X^2) P_{3k}(X) \equiv 1 \pmod{X^{(n+1)/2}}$. -/
theorem quotMk_odd_kappa_inv {n : ℕ} (hn : Odd n) :
    let k := (n + 5) / 6
    Ideal.Quotient.mk (Ideal.span ({X ^ ((n + 1) / 2)} : Set (ZMod 2)[X]))
      ((1 + X + X ^ 2) * polyP3k k) = 1 := by
  intro k
  obtain ⟨q, rfl⟩ := hn
  have hle : (2 * q + 1 + 1) / 2 ≤ 3 * k := by omega
  rw [one_add_X_add_X_sq_mul_polyP3k, map_add, map_one,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow X hle)),
    add_zero]

/-- Quotient reduction when $n \equiv 1 \pmod 6$: since $3k - 2 = (n + 1) / 2$,
$P_{3k}(X) \equiv P_{3k}(X) - X^{3k-2} \pmod{X^{(n+1)/2}}$. -/
theorem quotMk_odd_kappa_inv_mod_one {n : ℕ} (hmod : n % 6 = 1) :
    let k := (n + 5) / 6
    Ideal.Quotient.mk (Ideal.span ({X ^ ((n + 1) / 2)} : Set (ZMod 2)[X])) (polyP3k k) =
      Ideal.Quotient.mk (Ideal.span ({X ^ ((n + 1) / 2)} : Set (ZMod 2)[X]))
        (polyP3k k - X ^ (3 * k - 2)) := by
  intro k
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hdiff : polyP3k k - (polyP3k k - X ^ (3 * k - 2)) = X ^ (3 * k - 2) := by ring
  rw [hdiff, show 3 * k - 2 = (n + 1) / 2 by omega]

/-- Canonical degree bound for the odd-$n$ inverse representative in Lemma 9: for odd $n \ge 1$
and $k = (n + 5) / 6$, the representative $P_{3k}(X) - X^{3k-2}$ (when $n \equiv 1 \pmod 6$) or
$P_{3k}(X)$ (when $n \equiv 3, 5 \pmod 6$) has degree strictly less than $(n + 1) / 2$. -/
theorem natDegree_odd_kappa_inv_lt {n : ℕ} (hn : Odd n) :
    let k := (n + 5) / 6
    (if n % 6 = 1 then polyP3k k - X ^ (3 * k - 2) else polyP3k k).natDegree <
      (n + 1) / 2 := by
  intro k
  obtain ⟨q, rfl⟩ := hn
  split_ifs with hmod
  · obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hm, polyP3k_succ, show 3 * (m + 1) - 2 = 3 * m + 1 by omega,
      show polyP3k m + (1 + X) * X ^ (3 * m) - X ^ (3 * m + 1) = polyP3k m + X ^ (3 * m) by ring]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · have hlt : (polyP3k m).natDegree < (X ^ (3 * m) : (ZMod 2)[X]).natDegree := by
        rw [natDegree_polyP3k hmpos, natDegree_X_pow]
        omega
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
      omega
  · rw [natDegree_polyP3k (by omega)]
    omega

/-- For odd $n \ge 1$, let $k = (n + 5) / 6$
(which equals $(n+5)/6$, $(n+3)/6$, $(n+1)/6$ according as $n \equiv 1, 3, 5 \pmod 6$, and is the
minimal positive integer with $3k \ge (n+1)/2$). Then $\kappa : \mathbb{F}_2^n \to \mathbb{F}_2^n$
is a permutation with inverse $\kappa^{-1} = \psi([P_{3k}(X)])$, and when $n \equiv 1 \pmod 6$,
$\kappa^{-1} = \psi([P_{3k}(X) - X^{3k-2}])$. -/
theorem invFun_kappa_of_odd {n : ℕ} (hn : Odd n) :
    let k := (n + 5) / 6
    (1 ≤ k ∧ (n + 1) / 2 ≤ 3 * k ∧ (∀ k', 0 < k' → (n + 1) / 2 ≤ 3 * k' → k ≤ k')) ∧
    Function.Bijective (kappa n) ∧
    Function.invFun (kappa n) = evalGammas n (polyP3k k) ∧
    (n % 6 = 1 →
      k = (n + 5) / 6 ∧
      Function.invFun (kappa n) = evalGammas n (polyP3k k - X ^ (3 * k - 2))) ∧
    (n % 6 = 3 → k = (n + 3) / 6) ∧
    (n % 6 = 5 → k = (n + 1) / 6) := by
  intro k
  obtain ⟨q, rfl⟩ := hn
  have hk_bounds :
      1 ≤ k ∧ (2 * q + 1 + 1) / 2 ≤ 3 * k ∧
        (∀ k', 0 < k' → (2 * q + 1 + 1) / 2 ≤ 3 * k' → k ≤ k') := by
    refine ⟨by omega, by omega, fun k' _ hk' ↦ by omega⟩
  have hdvd : X ^ ((2 * q + 1 + 1) / 2) ∣
      (1 + X + X ^ 2 : (ZMod 2)[X]) * polyP3k k - 1 := by
    rw [one_add_X_add_X_sq_mul_polyP3k]
    have hsub : (1 + X ^ (3 * k) : (ZMod 2)[X]) - 1 = X ^ (3 * k) := by ring
    rw [hsub]
    exact pow_dvd_pow X hk_bounds.2.1
  have h1XX0 : (1 + X + X ^ 2 : (ZMod 2)[X]).eval 0 = 1 := by simp
  obtain ⟨hbij, hinv⟩ := inv_evalGammas_eq_of_odd ⟨q, rfl⟩ h1XX0 hdvd
  rw [← kappa_eq_evalGammas] at hbij hinv
  refine ⟨hk_bounds, hbij, hinv, ?_, ?_, ?_⟩
  · intro hmod1
    refine ⟨rfl, ?_⟩
    rw [hinv, ← sub_eq_zero, ← map_sub, evalGammas_eq_zero_iff_X_pow_dvd_of_odd ⟨q, rfl⟩]
    have hdiff : polyP3k k - (polyP3k k - X ^ (3 * k - 2)) = X ^ (3 * k - 2) := by ring
    have hdeg_eq : 3 * k - 2 = (2 * q + 1 + 1) / 2 := by omega
    rw [hdiff, hdeg_eq]
  · intro hmod3
    omega
  · intro hmod5
    omega

/-- Special case $n = 5$: on $\mathbb{F}_2^5$, $\kappa^{-1} = \chi$. -/
theorem invFun_kappa_five : Function.invFun (kappa 5) = chi 5 := by
  have h := (invFun_kappa_of_odd (by decide : Odd 5)).2.2.1
  have hk1 : (5 + 5) / 6 = 1 := by decide
  rw [hk1, polyP3k_def, Finset.sum_range_one, pow_zero, mul_one, map_add,
    evalGammas_one, evalGammas_X, ← chi_eq_gamma_zero_add_gamma_two] at h
  exact h

end InverseOdd

/-! ### Lemma 10 and Table 1: Inverse of `κ` for Even `n` -/

section InverseEven

/-- Polynomial inverse identity in $\mathcal{R}_{6k+2}$:
$(1 + X + X^2)(1 + X P_{3k}(X) + X^2 P_{6k}(X)) = 1 + X^{6k+2} + X^{3k+1}$ in $\mathbb{F}_2[X]$,
hence `rQuotMk (6 * k + 2) ((1 + X + X^2) * (1 + X * polyP3k k + X^2 * polyP3k (2 * k))) = 1`. -/
theorem rQuotMk_kappa_inv_even_mod_two (k : ℕ) :
    rQuotMk (6 * k + 2)
      ((1 + X + X ^ 2) * (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k))) = 1 := by
  have hid : (1 + X + X ^ 2 : (ZMod 2)[X]) * (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k)) =
      1 + (X ^ (6 * k + 2) + X ^ ((6 * k + 2) / 2)) := by
    have hsplit : (1 + X + X ^ 2 : (ZMod 2)[X]) * (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k)) =
        (1 + X + X ^ 2) + X * ((1 + X + X ^ 2) * polyP3k k) +
          X ^ 2 * ((1 + X + X ^ 2) * polyP3k (2 * k)) := by ring
    rw [hsplit, one_add_X_add_X_sq_mul_polyP3k k, one_add_X_add_X_sq_mul_polyP3k (2 * k)]
    have hhalf : (6 * k + 2) / 2 = 3 * k + 1 := by omega
    rw [hhalf]
    apply sub_eq_zero.mp
    calc ((1 + X + X ^ 2 : (ZMod 2)[X]) + X * (1 + X ^ (3 * k)) + X ^ 2 * (1 + X ^ (3 * (2 * k)))) -
          (1 + (X ^ (6 * k + 2) + X ^ (3 * k + 1)))
        = 2 * (X + X ^ 2) + X ^ (3 * (2 * k) + 2) - X ^ (6 * k + 2) +
            X ^ (3 * k + 1) - X ^ (3 * k + 1) := by ring
      _ = 0 := by
          rw [poly_two_eq_zero', zero_mul, zero_add,
            show 3 * (2 * k) + 2 = 6 * k + 2 by omega]
          ring
  rw [hid, map_add, map_one, rQuotMk_def, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _)), add_zero]

/-- For $n = 6k + 2$,
$\kappa^{-1} = \psi([1 + X P_{3k}(X) + X^2 P_{6k}(X)])$. -/
theorem invFun_kappa_of_even_mod_two (k : ℕ) :
    Function.Bijective (kappa (6 * k + 2)) ∧
    Function.invFun (kappa (6 * k + 2)) =
      evalGammas (6 * k + 2) (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k)) := by
  have heven : Even (6 * k + 2) := ⟨3 * k + 1, by ring⟩
  have h1XX0 : (1 + X + X ^ 2 : (ZMod 2)[X]).eval 0 = 1 := by simp
  obtain ⟨hbij, hinv⟩ :=
    inv_evalGammas_eq_of_even heven (by omega) h1XX0 (rQuotMk_kappa_inv_even_mod_two k)
  rw [← kappa_eq_evalGammas] at hbij hinv
  exact ⟨hbij, hinv⟩

/-- Polynomial inverse identity in $\mathcal{R}_{6k+4}$:
$(1 + X + X^2)(1 + X^2 P_{3k}(X) + X P_{6k+3}(X)) = 1 + X^{6k+4} + X^{3k+2}$ in $\mathbb{F}_2[X]$,
hence `rQuotMk (6 * k + 4) ((1 + X + X^2) * (1 + X^2 * polyP3k k + X * polyP3k (2 * k + 1))) = 1`.
-/
theorem rQuotMk_kappa_inv_even_mod_four (k : ℕ) :
    rQuotMk (6 * k + 4)
      ((1 + X + X ^ 2) * (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1))) = 1 := by
  have hid : (1 + X + X ^ 2 : (ZMod 2)[X]) *
      (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1)) =
      1 + (X ^ (6 * k + 4) + X ^ ((6 * k + 4) / 2)) := by
    have hsplit : (1 + X + X ^ 2 : (ZMod 2)[X]) *
        (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1)) =
        (1 + X + X ^ 2) + X ^ 2 * ((1 + X + X ^ 2) * polyP3k k) +
          X * ((1 + X + X ^ 2) * polyP3k (2 * k + 1)) := by ring
    rw [hsplit, one_add_X_add_X_sq_mul_polyP3k k, one_add_X_add_X_sq_mul_polyP3k (2 * k + 1)]
    have hhalf : (6 * k + 4) / 2 = 3 * k + 2 := by omega
    rw [hhalf]
    apply sub_eq_zero.mp
    calc ((1 + X + X ^ 2 : (ZMod 2)[X]) + X ^ 2 * (1 + X ^ (3 * k)) +
            X * (1 + X ^ (3 * (2 * k + 1)))) -
          (1 + (X ^ (6 * k + 4) + X ^ (3 * k + 2)))
        = 2 * (X + X ^ 2) + X ^ (3 * (2 * k + 1) + 1) - X ^ (6 * k + 4) +
            X ^ (3 * k + 2) - X ^ (3 * k + 2) := by ring
      _ = 0 := by
          rw [poly_two_eq_zero', zero_mul, zero_add,
            show 3 * (2 * k + 1) + 1 = 6 * k + 4 by omega]
          ring
  rw [hid, map_add, map_one, rQuotMk_def, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _)), add_zero]

/-- For $n = 6k + 4$,
$\kappa^{-1} = \psi([1 + X^2 P_{3k}(X) + X P_{6k+3}(X)])$. -/
theorem invFun_kappa_of_even_mod_four (k : ℕ) :
    Function.Bijective (kappa (6 * k + 4)) ∧
    Function.invFun (kappa (6 * k + 4)) =
      evalGammas (6 * k + 4) (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1)) := by
  have heven : Even (6 * k + 4) := ⟨3 * k + 2, by ring⟩
  have h1XX0 : (1 + X + X ^ 2 : (ZMod 2)[X]).eval 0 = 1 := by simp
  obtain ⟨hbij, hinv⟩ :=
    inv_evalGammas_eq_of_even heven (by omega) h1XX0 (rQuotMk_kappa_inv_even_mod_four k)
  rw [← kappa_eq_evalGammas] at hbij hinv
  exact ⟨hbij, hinv⟩

/-- Explicit inverse and quotient inverse of $\kappa$ for even $n \ge 2$ with $6 \nmid n$:
$\kappa$ is a permutation on $\mathbb{F}_2^n$, $[1 + X + X^2]^{-1} = [1 + X P_{3k} + X^2 P_{6k}]$
when $n = 6k + 2$ ($k = n / 6$), and $[1 + X + X^2]^{-1} = [1 + X^2 P_{3k} + X P_{6k+3}]$
when $n = 6k + 4$. -/
theorem invFun_kappa_of_even {n : ℕ} (hn : Even n) (hn6 : ¬ (6 ∣ n)) :
    let k := n / 6
    let P : (ZMod 2)[X] :=
      if n % 6 = 2 then 1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k)
      else 1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1)
    Function.Bijective (kappa n) ∧
    rQuotMk n ((1 + X + X ^ 2) * P) = 1 ∧
    Function.invFun (kappa n) = evalGammas n P := by
  intro k P
  obtain ⟨m, rfl⟩ := hn
  have hmod : (m + m) % 6 = 2 ∨ (m + m) % 6 = 4 := by omega
  rcases hmod with h2 | h4
  · obtain ⟨q, hq⟩ : ∃ q, m + m = 6 * q + 2 := ⟨(m + m) / 6, by omega⟩
    have hk_eq : k = q := by dsimp only [k]; omega
    have hP_eq : P = 1 + X * polyP3k q + X ^ 2 * polyP3k (2 * q) := by
      dsimp only [P]
      rw [ite_eq_left h2, hk_eq]
    rw [hP_eq, hq]
    exact ⟨(invFun_kappa_of_even_mod_two q).1, rQuotMk_kappa_inv_even_mod_two q,
      (invFun_kappa_of_even_mod_two q).2⟩
  · obtain ⟨q, hq⟩ : ∃ q, m + m = 6 * q + 4 := ⟨(m + m) / 6, by omega⟩
    have hk_eq : k = q := by dsimp only [k]; omega
    have hne2 : (m + m) % 6 ≠ 2 := by omega
    have hP_eq : P = 1 + X ^ 2 * polyP3k q + X * polyP3k (2 * q + 1) := by
      dsimp only [P]
      rw [ite_eq_right hne2, hk_eq]
    rw [hP_eq, hq]
    exact ⟨(invFun_kappa_of_even_mod_four q).1, rQuotMk_kappa_inv_even_mod_four q,
      (invFun_kappa_of_even_mod_four q).2⟩

private lemma polyP3k_one : polyP3k 1 = 1 + X := by
  have h10 : (1 : ℕ) = 0 + 1 := rfl
  rw [h10, polyP3k_succ, polyP3k_zero]
  ring

private lemma polyP3k_two : polyP3k 2 = 1 + X + X ^ 3 + X ^ 4 := by
  have h21 : polyP3k 2 = polyP3k (1 + 1) := rfl
  rw [h21, polyP3k_succ, polyP3k_one]
  ring

private lemma polyP3k_three : polyP3k 3 = 1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, polyP3k_succ, polyP3k_two]
  ring

private lemma polyP3k_four :
    polyP3k 4 = 1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, polyP3k_succ, polyP3k_three]
  ring

private lemma polyP3k_five :
    polyP3k 5 = 1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 12 + X ^ 13 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, polyP3k_succ, polyP3k_four]
  ring

/-- **Table 1 ($n = 8$)**: on $\mathbb{F}_2^8$, $[1 + X + X^2]^{-1} = [1 + X + X^3 + X^5 + X^6]$
(coefficient pattern `1101011`). -/
theorem table1_n8 :
    let P : (ZMod 2)[X] := 1 + X + X ^ 3 + X ^ 5 + X ^ 6
    Function.invFun (kappa 8) = evalGammas 8 P ∧
      (List.range 7).map P.coeff = [1, 1, 0, 1, 0, 1, 1] := by
  intro P
  have hP_eq : 1 + X * polyP3k 1 + X ^ 2 * polyP3k (2 * 1) = P := by
    rw [mul_one, polyP3k_one, polyP3k_two]
    apply sub_eq_zero.mp
    calc ((1 + X * (1 + X) + X ^ 2 * (1 + X + X ^ 3 + X ^ 4)) : (ZMod 2)[X]) - P
        = 2 * X ^ 2 := by simp only [P]; ring
      _ = 0 := by rw [poly_two_eq_zero', zero_mul]
  refine ⟨?_, ?_⟩
  · have hinv := (invFun_kappa_of_even_mod_two 1).2
    rwa [hP_eq] at hinv
  · have hr : List.range 7 = [0, 1, 2, 3, 4, 5, 6] := rfl
    rw [hr]
    simp only [P, List.map_cons, List.map_nil, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    decide

/-- **Table 1 ($n = 10$)**: on $\mathbb{F}_2^{10}$,
$[1 + X + X^2]^{-1} = [1 + X + X^3 + X^4 + X^5 + X^7 + X^8]$ (coefficient pattern `110111011`). -/
theorem table1_n10 :
    let P : (ZMod 2)[X] := 1 + X + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8
    Function.invFun (kappa 10) = evalGammas 10 P ∧
      (List.range 9).map P.coeff = [1, 1, 0, 1, 1, 1, 0, 1, 1] := by
  intro P
  have hP_eq : 1 + X ^ 2 * polyP3k 1 + X * polyP3k (2 * 1 + 1) = P := by
    rw [show 2 * 1 + 1 = 3 from rfl, polyP3k_one, polyP3k_three]
    apply sub_eq_zero.mp
    calc ((1 + X ^ 2 * (1 + X) + X * (1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7)) : (ZMod 2)[X]) - P
        = 2 * X ^ 2 := by simp only [P]; ring
      _ = 0 := by rw [poly_two_eq_zero', zero_mul]
  refine ⟨?_, ?_⟩
  · have hinv := (invFun_kappa_of_even_mod_four 1).2
    rwa [hP_eq] at hinv
  · have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
    rw [hr]
    simp only [P, List.map_cons, List.map_nil, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    decide

/-- **Table 1 ($n = 14$)**: on $\mathbb{F}_2^{14}$,
$[1 + X + X^2]^{-1} = [1 + X + X^3 + X^4 + X^6 + X^8 + X^9 + X^{11} + X^{12}]$
(coefficient pattern `1101101011011`). -/
theorem table1_n14 :
    let P : (ZMod 2)[X] :=
      1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 8 + X ^ 9 + X ^ 11 + X ^ 12
    Function.invFun (kappa 14) = evalGammas 14 P ∧
      (List.range 13).map P.coeff = [1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  intro P
  have hP_eq : 1 + X * polyP3k 2 + X ^ 2 * polyP3k (2 * 2) = P := by
    rw [show 2 * 2 = 4 from rfl, polyP3k_two, polyP3k_four]
    apply sub_eq_zero.mp
    calc ((1 + X * (1 + X + X ^ 3 + X ^ 4) +
            X ^ 2 * (1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10)) : (ZMod 2)[X]) - P
        = 2 * (X ^ 2 + X ^ 5) := by simp only [P]; ring
      _ = 0 := by rw [poly_two_eq_zero', zero_mul]
  refine ⟨?_, ?_⟩
  · have hinv := (invFun_kappa_of_even_mod_two 2).2
    rwa [hP_eq] at hinv
  · have hr : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := rfl
    rw [hr]
    simp only [P, List.map_cons, List.map_nil, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    decide

/-- **Table 1 ($n = 16$)**: on $\mathbb{F}_2^{16}$,
$[1 + X + X^2]^{-1} = [1 + X + X^3 + X^4 + X^6 + X^7 + X^8 + X^{10} + X^{11} + X^{13} + X^{14}]$
(coefficient pattern `110110111011011`). -/
theorem table1_n16 :
    let P : (ZMod 2)[X] :=
      1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 + X ^ 11 + X ^ 13 + X ^ 14
    Function.invFun (kappa 16) = evalGammas 16 P ∧
      (List.range 15).map P.coeff = [1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1] := by
  intro P
  have hP_eq : 1 + X ^ 2 * polyP3k 2 + X * polyP3k (2 * 2 + 1) = P := by
    rw [show 2 * 2 + 1 = 5 from rfl, polyP3k_two, polyP3k_five]
    apply sub_eq_zero.mp
    calc ((1 + X ^ 2 * (1 + X + X ^ 3 + X ^ 4) +
            X * (1 + X + X ^ 3 + X ^ 4 + X ^ 6 + X ^ 7 + X ^ 9 + X ^ 10 + X ^ 12 +
              X ^ 13)) : (ZMod 2)[X]) - P
        = 2 * (X ^ 2 + X ^ 5) := by simp only [P]; ring
      _ = 0 := by rw [poly_two_eq_zero', zero_mul]
  refine ⟨?_, ?_⟩
  · have hinv := (invFun_kappa_of_even_mod_four 2).2
    rwa [hP_eq] at hinv
  · have hr : List.range 15 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := rfl
    rw [hr]
    simp only [P, List.map_cons, List.map_nil, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    decide

private lemma coeff_one_add_X_mul_add_X_sq_mul (A B : (ZMod 2)[X]) (i : ℕ) :
    (1 + X * A + X ^ 2 * B : (ZMod 2)[X]).coeff i =
      if i = 0 then 1 else if i = 1 then A.coeff 0 else A.coeff (i - 1) + B.coeff (i - 2) := by
  rw [show (1 + X * A + X ^ 2 * B : (ZMod 2)[X]) = 1 + X * A + X * (X * B) by ring,
    coeff_add, coeff_add, coeff_one]
  rcases i with _ | _ | j <;> simp [coeff_X_mul]

/-- Explicit coefficient pattern of $[1 + X + X^2]^{-1} = [1 + X P_{3k}(X) + X^2 P_{6k}(X)]$
for $n = 6k + 2$: a repeating `110` prefix for $i < 3k$, `1` at $i = 3k$, a repeating `011`
suffix for $3k < i \le 6k$, and $0$ for $i > 6k$. -/
theorem kappa_inv_even_mod_two_coeff (k i : ℕ) :
    (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k) : (ZMod 2)[X]).coeff i =
      if i < 3 * k then (if i % 3 = 2 then 0 else 1)
      else if i = 3 * k then 1
      else if i ≤ 6 * k then (if i % 3 = 1 then 0 else 1)
      else 0 := by
  rw [coeff_one_add_X_mul_add_X_sq_mul]
  rcases i with _ | _ | j
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · simp [show 0 < 3 * k by omega]
  · rw [polyP3k_coeff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · simp [show 0 < 3 * k by omega, show 1 < 3 * k by omega]
  · change (polyP3k k).coeff (j + 1) + (polyP3k (2 * k)).coeff j = _
    rw [polyP3k_coeff, polyP3k_coeff]
    rcases Nat.lt_trichotomy (j + 2) (3 * k) with hlt | heq | hgt
    · simp only [hlt, show j + 1 < 3 * k by omega, show j < 3 * (2 * k) by omega, ↓reduceIte]
      split_ifs <;> first | omega | rfl
    · simp only [heq, lt_self_iff_false, show j + 1 < 3 * k by omega,
        show j < 3 * (2 * k) by omega, ↓reduceIte]
      split_ifs <;> first | omega | rfl
    · simp only [show ¬ (j + 2 < 3 * k) by omega, show j + 2 ≠ 3 * k by omega,
        show ¬ (j + 1 < 3 * k) by omega, ↓reduceIte, zero_add]
      split_ifs <;> first | omega | rfl

/-- Palindrome symmetry of $[1 + X + X^2]^{-1}$ for $n = 6k + 2$: the coefficient of $X^{6k - i}$
equals the coefficient of $X^i$ for all $0 \le i \le 6k$. -/
theorem kappa_inv_even_mod_two_palindrome (k : ℕ) {i : ℕ} (hi : i ≤ 6 * k) :
    (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k) : (ZMod 2)[X]).coeff (6 * k - i) =
      (1 + X * polyP3k k + X ^ 2 * polyP3k (2 * k) : (ZMod 2)[X]).coeff i := by
  rw [kappa_inv_even_mod_two_coeff, kappa_inv_even_mod_two_coeff]
  rcases Nat.lt_trichotomy i (3 * k) with hlt | rfl | hgt
  · simp only [show ¬ (6 * k - i < 3 * k) by omega, show 6 * k - i ≠ 3 * k by omega,
      show 6 * k - i ≤ 6 * k by omega, hlt, ↓reduceIte]
    split_ifs <;> first | omega | rfl
  · rw [show 6 * k - 3 * k = 3 * k by omega]
  · simp only [show 6 * k - i < 3 * k by omega, show ¬ (i < 3 * k) by omega,
      show i ≠ 3 * k by omega, hi, ↓reduceIte]
    split_ifs <;> first | omega | rfl

/-- Explicit coefficient pattern of $[1 + X + X^2]^{-1} = [1 + X^2 P_{3k}(X) + X P_{6k+3}(X)]$
for $n = 6k + 4$: a repeating `110` prefix for $i < 3k$, a central block `111` for
$3k \le i \le 3k + 2$, a repeating `011` suffix for $3k + 2 < i \le 6k + 2$, and $0$ for
$i > 6k + 2$. -/
theorem kappa_inv_even_mod_four_coeff (k i : ℕ) :
    (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1) : (ZMod 2)[X]).coeff i =
      if i < 3 * k then (if i % 3 = 2 then 0 else 1)
      else if i ≤ 3 * k + 2 then 1
      else if i ≤ 6 * k + 2 then (if i % 3 = 0 then 0 else 1)
      else 0 := by
  rw [show (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1) : (ZMod 2)[X]) =
      1 + X * polyP3k (2 * k + 1) + X ^ 2 * polyP3k k by ring,
    coeff_one_add_X_mul_add_X_sq_mul]
  rcases i with _ | _ | j
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · simp [show 0 < 3 * k by omega]
  · rw [polyP3k_coeff]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · simp [show 0 < 3 * (2 * k + 1) by omega, show 1 < 3 * k by omega]
  · change (polyP3k (2 * k + 1)).coeff (j + 1) + (polyP3k k).coeff j = _
    rw [polyP3k_coeff, polyP3k_coeff]
    rcases lt_or_ge (j + 2) (3 * k) with hlt | hge
    · simp only [hlt, show j + 1 < 3 * (2 * k + 1) by omega, show j < 3 * k by omega, ↓reduceIte]
      split_ifs <;> first | omega | rfl
    · rcases le_or_gt (j + 2) (3 * k + 2) with hle | hgt
      · simp only [show ¬ (j + 2 < 3 * k) by omega, hle,
          show j + 1 < 3 * (2 * k + 1) by omega, ↓reduceIte]
        split_ifs <;> first | omega | rfl
      · simp only [show ¬ (j + 2 < 3 * k) by omega, show ¬ (j + 2 ≤ 3 * k + 2) by omega,
          show ¬ (j < 3 * k) by omega, ↓reduceIte, add_zero]
        split_ifs <;> first | omega | rfl

/-- Palindrome symmetry of $[1 + X + X^2]^{-1}$ for $n = 6k + 4$: the coefficient of $X^{6k+2-i}$
equals the coefficient of $X^i$ for all $0 \le i \le 6k + 2$. -/
theorem kappa_inv_even_mod_four_palindrome (k : ℕ) {i : ℕ} (hi : i ≤ 6 * k + 2) :
    (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1) : (ZMod 2)[X]).coeff (6 * k + 2 - i) =
      (1 + X ^ 2 * polyP3k k + X * polyP3k (2 * k + 1) : (ZMod 2)[X]).coeff i := by
  rw [kappa_inv_even_mod_four_coeff, kappa_inv_even_mod_four_coeff]
  rcases lt_or_ge i (3 * k) with hlt | hge
  · simp only [show ¬ (6 * k + 2 - i < 3 * k) by omega,
      show ¬ (6 * k + 2 - i ≤ 3 * k + 2) by omega,
      show 6 * k + 2 - i ≤ 6 * k + 2 by omega, hlt, ↓reduceIte]
    split_ifs <;> first | omega | rfl
  · rcases le_or_gt i (3 * k + 2) with hmid | hgt
    · simp only [show ¬ (6 * k + 2 - i < 3 * k) by omega,
        show 6 * k + 2 - i ≤ 3 * k + 2 by omega,
        show ¬ (i < 3 * k) by omega, hmid, ↓reduceIte]
    · simp only [show 6 * k + 2 - i < 3 * k by omega, show ¬ (i < 3 * k) by omega,
        show ¬ (i ≤ 3 * k + 2) by omega, hi, ↓reduceIte]
      split_ifs <;> first | omega | rfl

end InverseEven

/-! ### Theorem 4: Algebraic Degrees of `κ` and `κ⁻¹` -/

section Theorem4

private lemma vecAlgebraicDegree_evalGammas_lt_of_odd {n : ℕ} (hn : Odd n)
    {P : (ZMod 2)[X]} (hP : P ≠ 0) (hdeg : P.natDegree < (n + 1) / 2) :
    vecAlgebraicDegree (evalGammas n P) = P.natDegree + 1 := by
  let k₀ := (n + 1) / 2
  have hk₀_pos : 1 ≤ k₀ := by obtain ⟨m, rfl⟩ := hn; omega
  have hP_lt : ∀ i ∈ P.support, i < k₀ := fun i hi ↦
    (le_natDegree_of_mem_supp i hi).trans_lt hdeg
  have hsum : evalGammas n P = ∑ k : Fin k₀, P.coeff k.val • gamma n (2 * k.val) := by
    rw [evalGammas_eq_sum_range n hP_lt, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  let c : Fin k₀ → ZMod 2 := fun k ↦ P.coeff k.val
  let k_top : Fin k₀ := ⟨P.natDegree, hdeg⟩
  have hc_top : c k_top ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hc : c ≠ 0 := fun h ↦ hc_top (congrFun h k_top)
  rw [hsum, vecAlgebraicDegree_sum_gamma_of_odd hn c hc]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun k hk ↦ ?_
    have hk_ne : P.coeff k.val ≠ 0 := (Finset.mem_filter.mp hk).2
    have hle : k.val ≤ P.natDegree := le_natDegree_of_mem_supp k.val (mem_support_iff.mpr hk_ne)
    omega
  · have hmem : k_top ∈ Finset.univ.filter fun k : Fin k₀ ↦ c k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k_top, hc_top⟩
    exact Finset.le_sup (f := fun k : Fin k₀ ↦ k.val + 1) hmem

private lemma vecAlgebraicDegree_evalGammas_of_natDegree_ge_half_of_even {n : ℕ}
    (hn : Even n) (hn0 : 0 < n) {P : (ZMod 2)[X]}
    (hdeg_lo : n / 2 ≤ P.natDegree) (hdeg_hi : P.natDegree < n) :
    vecAlgebraicDegree (evalGammas n P) = n / 2 + 1 := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hP_pos : 0 < P.natDegree := by omega
  have hP : P ≠ 0 := fun h ↦ by simp [h] at hP_pos
  have hP_lt : ∀ i ∈ P.support, i < n := fun i hi ↦
    (le_natDegree_of_mem_supp i hi).trans_lt hdeg_hi
  have hsum : evalGammas n P = ∑ k : Fin n, P.coeff k.val • gamma n (2 * k.val) := by
    rw [evalGammas_eq_sum_range n hP_lt, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  let c : Fin n → ZMod 2 := fun k ↦ P.coeff k.val
  let k_top : Fin n := ⟨P.natDegree, hdeg_hi⟩
  have hc_top : c k_top ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hc : c ≠ 0 := fun h ↦ hc_top (congrFun h k_top)
  rw [hsum, vecAlgebraicDegree_sum_gamma_of_even hn hn0 c hc]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun k _ ↦ ?_
    omega
  · have hmem : k_top ∈ Finset.univ.filter fun k : Fin n ↦ c k ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k_top, hc_top⟩
    have hle := Finset.le_sup (f := fun k : Fin n ↦ min k.val (n / 2) + 1) hmem
    have hmin : min k_top.val (n / 2) = n / 2 := Nat.min_eq_right hdeg_lo
    omega

/-- For all $n \ge 4$,
$\deg(\kappa : \mathbb{F}_2^n \to \mathbb{F}_2^n) = 3$. -/
theorem vecAlgebraicDegree_kappa {n : ℕ} (hn4 : 4 ≤ n) :
    vecAlgebraicDegree (kappa n) = 3 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have h := vecAlgebraicDegree_gamma_triple_of_even heven (by omega)
      (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2) (by decide : (1 : ℕ) ≠ 2)
      (by omega) (by omega) (by omega)
    rw [kappa_def, h]
    omega
  · obtain ⟨k, rfl⟩ := hodd
    have h := vecAlgebraicDegree_gamma_triple_of_odd ⟨k, rfl⟩
      (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 2) (by decide : (1 : ℕ) ≠ 2)
      (by omega) (by omega) (by omega)
    rw [kappa_def, h]
    omega

/-- For even $n \ge 4$ with $6 \nmid n$
(i.e. $n \equiv 2, 4 \pmod 6$), $\deg(\kappa^{-1}) = n / 2 + 1$. -/
theorem vecAlgebraicDegree_invFun_kappa_of_even {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n)
    (hn6 : ¬ (6 ∣ n)) :
    vecAlgebraicDegree (Function.invFun (kappa n)) = n / 2 + 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hmod : (m + m) % 6 = 2 ∨ (m + m) % 6 = 4 := by omega
  rcases hmod with h2 | h4
  · obtain ⟨k, hk⟩ : ∃ k, m + m = 6 * k + 2 := ⟨(m + m) / 6, by omega⟩
    have hk1 : 1 ≤ k := by omega
    rw [hk, (invFun_kappa_of_even_mod_two k).2]
    let A : (ZMod 2)[X] := 1 + X * polyP3k k
    let B : (ZMod 2)[X] := X ^ 2 * polyP3k (2 * k)
    have hB_ne : B ≠ 0 := mul_ne_zero (pow_ne_zero 2 X_ne_zero) (polyP3k_ne_zero (by omega))
    have hdegB : B.natDegree = 6 * k := by
      rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (polyP3k_ne_zero (by omega)),
        natDegree_X_pow, natDegree_polyP3k (by omega)]
      omega
    have hdegA : A.natDegree < B.natDegree := by
      rw [hdegB]
      refine (natDegree_add_le 1 (X * polyP3k k)).trans_lt ?_
      rw [natDegree_one, natDegree_mul X_ne_zero (polyP3k_ne_zero hk1), natDegree_X,
        natDegree_polyP3k hk1]
      omega
    have hdegAB : (A + B).natDegree = 6 * k := by
      rw [natDegree_add_eq_right_of_natDegree_lt hdegA, hdegB]
    have heven' : Even (6 * k + 2) := ⟨3 * k + 1, by ring⟩
    exact vecAlgebraicDegree_evalGammas_of_natDegree_ge_half_of_even heven' (by omega)
      (by rw [hdegAB]; omega) (by rw [hdegAB]; omega)
  · obtain ⟨k, hk⟩ : ∃ k, m + m = 6 * k + 4 := ⟨(m + m) / 6, by omega⟩
    rw [hk, (invFun_kappa_of_even_mod_four k).2]
    let A : (ZMod 2)[X] := 1 + X ^ 2 * polyP3k k
    let B : (ZMod 2)[X] := X * polyP3k (2 * k + 1)
    have hdegB : B.natDegree = 6 * k + 2 := by
      rw [natDegree_mul X_ne_zero (polyP3k_ne_zero (by omega)), natDegree_X,
        natDegree_polyP3k (by omega)]
      omega
    have hdegA : A.natDegree < B.natDegree := by
      rw [hdegB]
      refine (natDegree_add_le 1 (X ^ 2 * polyP3k k)).trans_lt ?_
      rw [natDegree_one]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (polyP3k_ne_zero hkpos), natDegree_X_pow,
          natDegree_polyP3k hkpos]
        omega
    have hdegAB : (A + B).natDegree = 6 * k + 2 := by
      rw [natDegree_add_eq_right_of_natDegree_lt hdegA, hdegB]
    have heven' : Even (6 * k + 4) := ⟨3 * k + 2, by ring⟩
    exact vecAlgebraicDegree_evalGammas_of_natDegree_ge_half_of_even heven' (by omega)
      (by rw [hdegAB]; omega) (by rw [hdegAB]; omega)

/-- For $n \ge 4$ with $n \equiv 1 \pmod 6$, $\deg(\kappa^{-1}) = (n + 1) / 2$. -/
theorem vecAlgebraicDegree_invFun_kappa_of_odd_mod_one {n : ℕ} (hn4 : 4 ≤ n)
    (hmod : n % 6 = 1) :
    vecAlgebraicDegree (Function.invFun (kappa n)) = (n + 1) / 2 := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h := invFun_kappa_of_odd hodd
  rw [(h.2.2.2.1 hmod).2]
  set k := (n + 5) / 6
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hm]
  have hm1 : 1 ≤ m := by omega
  have hsub_eq : polyP3k (m + 1) - X ^ (3 * (m + 1) - 2) = polyP3k m + X ^ (3 * m) := by
    rw [polyP3k_succ, show 3 * (m + 1) - 2 = 3 * m + 1 by omega]
    ring
  rw [hsub_eq]
  have hlt : (polyP3k m).natDegree < (X ^ (3 * m) : (ZMod 2)[X]).natDegree := by
    rw [natDegree_polyP3k hm1, natDegree_X_pow]
    omega
  have hdeg : (polyP3k m + X ^ (3 * m) : (ZMod 2)[X]).natDegree = 3 * m := by
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]
  have hne : (polyP3k m + X ^ (3 * m) : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  rw [vecAlgebraicDegree_evalGammas_lt_of_odd hodd hne (by rw [hdeg]; omega), hdeg]
  omega

/-- Algebraic degree of $\kappa^{-1}$ when $n \equiv 3 \pmod 6$:
$\deg(\kappa^{-1}) = (n + 1) / 2$. -/
theorem vecAlgebraicDegree_invFun_kappa_of_odd_mod_three {n : ℕ} (hmod : n % 6 = 3) :
    vecAlgebraicDegree (Function.invFun (kappa n)) = (n + 1) / 2 := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h := invFun_kappa_of_odd hodd
  rw [h.2.2.1]
  set k := (n + 5) / 6
  have hdeg : (polyP3k k).natDegree = 3 * k - 2 := natDegree_polyP3k (by omega)
  rw [vecAlgebraicDegree_evalGammas_lt_of_odd hodd (polyP3k_ne_zero (by omega))
    (by rw [hdeg]; omega), hdeg]
  omega

/-- Algebraic degree of $\kappa^{-1}$ when $n \equiv 5 \pmod 6$:
$\deg(\kappa^{-1}) = (n - 1) / 2$. -/
theorem vecAlgebraicDegree_invFun_kappa_of_odd_mod_five {n : ℕ} (hmod : n % 6 = 5) :
    vecAlgebraicDegree (Function.invFun (kappa n)) = (n - 1) / 2 := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h := invFun_kappa_of_odd hodd
  rw [h.2.2.1]
  set k := (n + 5) / 6
  have hk1 : 1 ≤ k := by omega
  have hdeg : (polyP3k k).natDegree = 3 * k - 2 := natDegree_polyP3k hk1
  rw [vecAlgebraicDegree_evalGammas_lt_of_odd hodd (polyP3k_ne_zero hk1)
    (by rw [hdeg]; omega), hdeg]
  omega

/-- Complete summary for $\kappa$ when $n \ge 4$: $\kappa$ is a permutation on $\mathbb{F}_2^n$
if and only if $6 \nmid n$; when $6 \nmid n$, $\kappa^{-1}$ is given explicitly for odd and
even $n$; $\deg(\kappa) = 3$; and when $6 \nmid n$, $\deg(\kappa^{-1})$ equals $n/2 + 1$ for
$n \equiv 2, 4 \pmod 6$, $(n + 1)/2$ for $n \equiv 1, 3 \pmod 6$, and $(n - 1)/2$ for
$n \equiv 5 \pmod 6$. -/
theorem theorem4_kappa {n : ℕ} (hn4 : 4 ≤ n) :
    (Function.Bijective (kappa n) ↔ ¬ (6 ∣ n)) ∧
    vecAlgebraicDegree (kappa n) = 3 ∧
    (¬ (6 ∣ n) →
      (Odd n → Function.invFun (kappa n) = evalGammas n (polyP3k ((n + 5) / 6))) ∧
      (Even n →
        Function.invFun (kappa n) =
          evalGammas n
            (if n % 6 = 2 then 1 + X * polyP3k (n / 6) + X ^ 2 * polyP3k (2 * (n / 6))
             else 1 + X ^ 2 * polyP3k (n / 6) + X * polyP3k (2 * (n / 6) + 1))) ∧
      ((n % 6 = 2 ∨ n % 6 = 4) → vecAlgebraicDegree (Function.invFun (kappa n)) = n / 2 + 1) ∧
      ((n % 6 = 1 ∨ n % 6 = 3) → vecAlgebraicDegree (Function.invFun (kappa n)) = (n + 1) / 2) ∧
      (n % 6 = 5 → vecAlgebraicDegree (Function.invFun (kappa n)) = (n - 1) / 2)) := by
  refine ⟨bijective_kappa_iff (by omega), vecAlgebraicDegree_kappa hn4, fun hn6 ↦ ?_⟩
  refine ⟨fun hn_odd ↦ (invFun_kappa_of_odd hn_odd).2.2.1,
    fun hn_even ↦ (invFun_kappa_of_even hn_even hn6).2.2,
    ?_, ?_, vecAlgebraicDegree_invFun_kappa_of_odd_mod_five⟩
  · rintro (h2 | h4)
    · exact vecAlgebraicDegree_invFun_kappa_of_even ⟨n / 2, by omega⟩ hn4 hn6
    · exact vecAlgebraicDegree_invFun_kappa_of_even ⟨n / 2, by omega⟩ hn4 hn6
  · rintro (h1 | h3)
    · exact vecAlgebraicDegree_invFun_kappa_of_odd_mod_one hn4 h1
    · exact vecAlgebraicDegree_invFun_kappa_of_odd_mod_three h3

end Theorem4

/-! ### Open Problem 1: Disproof at `n = 5` and Repaired Conjecture for `n ≥ 6` -/

section OpenProblem1

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

private lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> rfl

private lemma boolToZMod2_not (a : Bool) :
    boolToZMod2 (!a) = 1 + boolToZMod2 a := by
  cases a <;> rfl

private def bool5EquivVec5 : (Fin 5 → Bool) ≃ (Fin 5 → ZMod 2) where
  toFun x i := boolToZMod2 (x i)
  invFun y i := !(y i == 0)
  left_inv x := by
    ext i
    cases hxi : x i <;> simp [boolToZMod2, hxi]
  right_inv y := by
    ext i
    rcases zmod2_eq_zero_or_one' (y i) with h | h <;> simp [h, boolToZMod2]

private def natToBool5 (k : ℕ) (i : Fin 5) : Bool :=
  (k / 2 ^ i.val) % 2 == 1

private def bool5ToNat (x : Fin 5 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
    (if x 3 then 8 else 0) + (if x 4 then 16 else 0)

private lemma bool5ToNat_lt (x : Fin 5 → Bool) : bool5ToNat x < 32 := by
  dsimp only [bool5ToNat]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bool5ToNat_natToBool5 {k : ℕ} (hk : k < 32) :
    bool5ToNat (natToBool5 k) = k := by
  have h : ∀ m : Fin 32, bool5ToNat (natToBool5 m.val) = m.val := by
    intro m
    fin_cases m <;> rfl
  exact h ⟨k, hk⟩

private lemma natToBool5_bool5ToNat (x : Fin 5 → Bool) :
    natToBool5 (bool5ToNat x) = x := by
  have hx : x = fun j : Fin 5 ↦ match j with
      | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => x 4 := by
    ext j
    fin_cases j <;> rfl
  rw [hx]
  generalize x 0 = b0
  generalize x 1 = b1
  generalize x 2 = b2
  generalize x 3 = b3
  generalize x 4 = b4
  ext j
  fin_cases j <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private def fin32EquivVec5 : Fin 32 ≃ (Fin 5 → ZMod 2) where
  toFun k := bool5EquivVec5 (natToBool5 k.val)
  invFun y := ⟨bool5ToNat (bool5EquivVec5.symm y), bool5ToNat_lt _⟩
  left_inv k := by
    ext
    change bool5ToNat (bool5EquivVec5.symm (bool5EquivVec5 (natToBool5 k.val))) = k.val
    rw [Equiv.symm_apply_apply, bool5ToNat_natToBool5 k.isLt]
  right_inv y := by
    simp only [natToBool5_bool5ToNat, Equiv.apply_symm_apply]

private def kappa5Bool (x : Fin 5 → Bool) (i : Fin 5) : Bool :=
  xor (x i)
    (xor
      ((!(x ⟨(i.val + 1) % 5, Nat.mod_lt _ i.pos⟩)) &&
        x ⟨(i.val + 2) % 5, Nat.mod_lt _ i.pos⟩)
      ((!(x ⟨(i.val + 1) % 5, Nat.mod_lt _ i.pos⟩)) &&
        (!(x ⟨(i.val + 3) % 5, Nat.mod_lt _ i.pos⟩)) &&
        x ⟨(i.val + 4) % 5, Nat.mod_lt _ i.pos⟩))

private def xor5Nat (a b : ℕ) : ℕ :=
  bool5ToNat (fun i ↦ xor (natToBool5 a i) (natToBool5 b i))

private def kappa5Nat (k : ℕ) : ℕ :=
  bool5ToNat (kappa5Bool (natToBool5 k))

private def kappa5Fast (k : ℕ) : ℕ :=
  let b0 := k &&& 1
  let b1 := (k >>> 1) &&& 1
  let b2 := (k >>> 2) &&& 1
  let b3 := (k >>> 3) &&& 1
  let b4 := (k >>> 4) &&& 1
  let y0 := b0 ^^^ ((1 ^^^ b1) &&& b2) ^^^ ((1 ^^^ b1) &&& (1 ^^^ b3) &&& b4)
  let y1 := b1 ^^^ ((1 ^^^ b2) &&& b3) ^^^ ((1 ^^^ b2) &&& (1 ^^^ b4) &&& b0)
  let y2 := b2 ^^^ ((1 ^^^ b3) &&& b4) ^^^ ((1 ^^^ b3) &&& (1 ^^^ b0) &&& b1)
  let y3 := b3 ^^^ ((1 ^^^ b4) &&& b0) ^^^ ((1 ^^^ b4) &&& (1 ^^^ b1) &&& b2)
  let y4 := b4 ^^^ ((1 ^^^ b0) &&& b1) ^^^ ((1 ^^^ b0) &&& (1 ^^^ b2) &&& b3)
  y0 + 2 * y1 + 4 * y2 + 8 * y3 + 16 * y4

private lemma kappa5Nat_eq_fast {k : ℕ} (hk : k < 32) : kappa5Nat k = kappa5Fast k := by
  have h : ∀ m : Fin 32, kappa5Nat m.val = kappa5Fast m.val := by
    intro m
    fin_cases m <;> rfl
  exact h ⟨k, hk⟩

private lemma xor5Nat_eq_xor {a b : ℕ} (ha : a < 32) (hb : b < 32) :
    xor5Nat a b = a ^^^ b := by
  have h : ∀ m₁ m₂ : Fin 32, xor5Nat m₁.val m₂.val = m₁.val ^^^ m₂.val := by
    intro m₁ m₂
    fin_cases m₁ <;> fin_cases m₂ <;> rfl
  exact h ⟨a, ha⟩ ⟨b, hb⟩

private lemma xor5Nat_lt (a b : ℕ) : xor5Nat a b < 32 :=
  bool5ToNat_lt _

private lemma kappa5Nat_lt (k : ℕ) : kappa5Nat k < 32 :=
  bool5ToNat_lt _

private lemma natToBool5_xor5Nat (a b : ℕ) :
    natToBool5 (xor5Nat a b) = fun i ↦ xor (natToBool5 a i) (natToBool5 b i) :=
  natToBool5_bool5ToNat _

private lemma natToBool5_kappa5Nat (k : ℕ) :
    natToBool5 (kappa5Nat k) = kappa5Bool (natToBool5 k) :=
  natToBool5_bool5ToNat _

private lemma bool5EquivVec5_add (x y : Fin 5 → Bool) :
    bool5EquivVec5 x + bool5EquivVec5 y = bool5EquivVec5 (fun i ↦ xor (x i) (y i)) := by
  ext i
  exact (boolToZMod2_xor (x i) (y i)).symm

private lemma kappa5_bool5EquivVec5 (x : Fin 5 → Bool) :
    kappa 5 (bool5EquivVec5 x) = bool5EquivVec5 (kappa5Bool x) := by
  ext i
  rw [kappa_apply]
  change boolToZMod2 (x i) +
      (1 + boolToZMod2 (x ⟨(i.val + 1) % 5, Nat.mod_lt _ i.pos⟩)) *
        boolToZMod2 (x ⟨(i.val + 2) % 5, Nat.mod_lt _ i.pos⟩) +
      (1 + boolToZMod2 (x ⟨(i.val + 1) % 5, Nat.mod_lt _ i.pos⟩)) *
        (1 + boolToZMod2 (x ⟨(i.val + 3) % 5, Nat.mod_lt _ i.pos⟩)) *
        boolToZMod2 (x ⟨(i.val + 4) % 5, Nat.mod_lt _ i.pos⟩) =
    boolToZMod2 (kappa5Bool x i)
  rw [← boolToZMod2_not, ← boolToZMod2_not, ← boolToZMod2_and, ← boolToZMod2_and,
    ← boolToZMod2_and, ← boolToZMod2_xor, ← boolToZMod2_xor, Bool.xor_assoc]
  rfl

private lemma univ_vec5_eq_map :
    (Finset.univ : Finset (Fin 5 → ZMod 2)) = Finset.univ.map fin32EquivVec5.toEmbedding := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_map, Function.Embedding.coeFn_mk, true_and, true_iff]
  exact ⟨fin32EquivVec5.symm x, fin32EquivVec5.apply_symm_apply x⟩

private def diffs5 (a : ℕ) : List ℕ :=
  (List.range 32).map fun k ↦ kappa5Fast (k ^^^ a) ^^^ kappa5Fast k

private def countDiff5List (a b : ℕ) : ℕ :=
  (diffs5 a).count b

private def maxDiff5OverBList (a : ℕ) : ℕ :=
  ((List.range 32).map fun b ↦ countDiff5List a b).foldl max 0

private lemma list_range_map_count_eq_finset_card (f : ℕ → ℕ) (n b : ℕ) :
    ((List.range n).map f).count b = ((Finset.range n).filter fun k ↦ f k = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_singleton, Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter fun k ↦ f k = b :=
      fun h ↦ Finset.notMem_range_self ((Finset.mem_filter.mp h).1)
    split_ifs <;> simp_all [Finset.card_insert_of_notMem hnot]

private lemma list_range_map_foldl_max_eq_finset_sup (g : ℕ → ℕ) (n acc : ℕ) :
    ((List.range n).map g).foldl max acc = max acc ((Finset.range n).sup g) := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
      List.foldl_cons, List.foldl_nil, ih, Finset.range_add_one, Finset.sup_insert]
    omega

private lemma countDiff5List_eq {a b : ℕ} (ha : a < 32) :
    countDiff5List a b =
      ((Finset.range 32).filter fun k ↦
        xor5Nat (kappa5Nat (xor5Nat k a)) (kappa5Nat k) = b).card := by
  rw [countDiff5List, diffs5, list_range_map_count_eq_finset_card]
  refine congrArg Finset.card (Finset.filter_congr fun k hk ↦ ?_)
  have hk32 : k < 32 := Finset.mem_range.mp hk
  have hka32 : xor5Nat k a < 32 := xor5Nat_lt k a
  rw [← xor5Nat_eq_xor hk32 ha, ← kappa5Nat_eq_fast hka32, ← kappa5Nat_eq_fast hk32,
    ← xor5Nat_eq_xor (kappa5Nat_lt _) (kappa5Nat_lt _)]

private lemma differentialCount_kappa5_nat_eq {a b : ℕ} (ha : a < 32) (hb : b < 32) :
    BooleanFunction.differentialCount (kappa 5)
      (bool5EquivVec5 (natToBool5 a)) (bool5EquivVec5 (natToBool5 b)) =
      countDiff5List a b := by
  rw [BooleanFunction.differentialCount_def, univ_vec5_eq_map, Finset.filter_map,
    Finset.card_map, countDiff5List_eq ha]
  refine Finset.card_bij
    (fun k _ ↦ k.val)
    (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · obtain ⟨_, hk_eq⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, ?_⟩
    change kappa 5 (bool5EquivVec5 (natToBool5 k.val) + bool5EquivVec5 (natToBool5 a)) +
      kappa 5 (bool5EquivVec5 (natToBool5 k.val)) = bool5EquivVec5 (natToBool5 b) at hk_eq
    rw [bool5EquivVec5_add, kappa5_bool5EquivVec5, kappa5_bool5EquivVec5, bool5EquivVec5_add,
      bool5EquivVec5.apply_eq_iff_eq] at hk_eq
    have hsum := congrArg bool5ToNat hk_eq
    rw [bool5ToNat_natToBool5 hb] at hsum
    change bool5ToNat (fun i ↦
        xor (kappa5Bool (fun j ↦ xor (natToBool5 k.val j) (natToBool5 a j)) i)
          (kappa5Bool (natToBool5 k.val) i)) = b at hsum
    rw [← natToBool5_xor5Nat k.val a, ← natToBool5_kappa5Nat (xor5Nat k.val a),
      ← natToBool5_kappa5Nat k.val] at hsum
    exact hsum
  · obtain ⟨hk32, hk_eq⟩ := Finset.mem_filter.mp hk
    refine ⟨⟨k, Finset.mem_range.mp hk32⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change kappa 5 (bool5EquivVec5 (natToBool5 k) + bool5EquivVec5 (natToBool5 a)) +
      kappa 5 (bool5EquivVec5 (natToBool5 k)) = bool5EquivVec5 (natToBool5 b)
    rw [bool5EquivVec5_add, kappa5_bool5EquivVec5, kappa5_bool5EquivVec5, bool5EquivVec5_add,
      bool5EquivVec5.apply_eq_iff_eq, ← hk_eq, xor5Nat]
    ext i
    rw [natToBool5_kappa5Nat, natToBool5_kappa5Nat, natToBool5_xor5Nat]
    exact congrFun
      (natToBool5_bool5ToNat (fun j ↦
        xor (kappa5Bool (fun l ↦ xor (natToBool5 k l) (natToBool5 a l)) j)
          (kappa5Bool (natToBool5 k) j))).symm i

private lemma sup_differentialCount_kappa5_nat_eq {a : ℕ} (ha : a < 32) :
    (Finset.univ.sup fun b : Fin 5 → ZMod 2 ↦
      BooleanFunction.differentialCount (kappa 5) (bool5EquivVec5 (natToBool5 a)) b) =
    maxDiff5OverBList a := by
  rw [maxDiff5OverBList, list_range_map_foldl_max_eq_finset_sup, zero_max,
    univ_vec5_eq_map, Finset.sup_map]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun b _ ↦ ?_
    change BooleanFunction.differentialCount (kappa 5)
      (bool5EquivVec5 (natToBool5 a)) (bool5EquivVec5 (natToBool5 b.val)) ≤ _
    rw [differentialCount_kappa5_nat_eq ha b.isLt]
    exact Finset.le_sup (f := fun m ↦ countDiff5List a m) (Finset.mem_range.mpr b.isLt)
  · refine Finset.sup_le fun m hm ↦ ?_
    have hm32 : m < 32 := Finset.mem_range.mp hm
    let b : Fin 32 := ⟨m, hm32⟩
    change countDiff5List a b.val ≤ _
    rw [← differentialCount_kappa5_nat_eq ha b.isLt]
    exact Finset.le_sup
      (f := fun b' : Fin 32 ↦ BooleanFunction.differentialCount (kappa 5)
        (bool5EquivVec5 (natToBool5 a)) (fin32EquivVec5.toEmbedding b'))
      (Finset.mem_univ b)

private lemma shiftLeft_add (n : ℕ) (x y : Fin n → ZMod 2) :
    shiftLeft n (x + y) = shiftLeft n x + shiftLeft n y := by
  ext i
  rfl

private lemma shiftLeft_bijective (n : ℕ) : Function.Bijective (shiftLeft n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
  · have hiter : (shiftLeft n)^[n] = id := by
      ext x i
      rw [shiftLeft_iterate_apply, id_eq]
      congr 1
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    have hbij_iter : Function.Bijective ((shiftLeft n)^[n]) := by
      rw [hiter]
      exact Function.bijective_id
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hbij_succ : Function.Bijective (shiftLeft (m + 1) ∘ (shiftLeft (m + 1))^[m]) := by
      rwa [← Function.iterate_succ']
    have hbij_succ' : Function.Bijective ((shiftLeft (m + 1))^[m] ∘ shiftLeft (m + 1)) := by
      rwa [← Function.iterate_succ]
    exact ⟨hbij_succ'.injective.of_comp, hbij_succ.surjective.of_comp⟩

private lemma differentialCount_shiftLeft {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hf : ∀ x, shiftLeft n (f x) = f (shiftLeft n x))
    (a b : Fin n → ZMod 2) :
    BooleanFunction.differentialCount f (shiftLeft n a) (shiftLeft n b) =
      BooleanFunction.differentialCount f a b := by
  rw [BooleanFunction.differentialCount_def, BooleanFunction.differentialCount_def]
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    Equiv.ofBijective (shiftLeft n) (shiftLeft_bijective n)
  refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h) (fun y hy ↦ ?_)
  · obtain ⟨_, hx_eq⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply e.injective
    have he : shiftLeft n (e.symm x) = x := e.apply_symm_apply x
    change shiftLeft n (f (e.symm x + a) + f (e.symm x)) = shiftLeft n b
    rw [shiftLeft_add, hf, hf, shiftLeft_add, he]
    exact hx_eq
  · obtain ⟨_, hy_eq⟩ := Finset.mem_filter.mp hy
    refine ⟨e y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply y⟩
    change f (shiftLeft n y + shiftLeft n a) + f (shiftLeft n y) = shiftLeft n b
    rw [← shiftLeft_add, ← hf, ← hf, ← shiftLeft_add, hy_eq]

private lemma differentialCount_shiftLeft_iterate {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hf : ∀ x, shiftLeft n (f x) = f (shiftLeft n x))
    (r : ℕ) (a b : Fin n → ZMod 2) :
    BooleanFunction.differentialCount f ((shiftLeft n)^[r] a) ((shiftLeft n)^[r] b) =
      BooleanFunction.differentialCount f a b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      differentialCount_shiftLeft f hf, ih]

private lemma sup_differentialCount_shiftLeft_iterate {n : ℕ}
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2))
    (hf : ∀ x, shiftLeft n (f x) = f (shiftLeft n x))
    (r : ℕ) (a : Fin n → ZMod 2) :
    (Finset.univ.sup fun b : Fin n → ZMod 2 ↦
      BooleanFunction.differentialCount f ((shiftLeft n)^[r] a) b) =
    (Finset.univ.sup fun b : Fin n → ZMod 2 ↦
      BooleanFunction.differentialCount f a b) := by
  have hsurj : Function.Surjective ((shiftLeft n)^[r]) :=
    ((shiftLeft_bijective n).iterate r).surjective
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun b _ ↦ ?_
    obtain ⟨b₀, rfl⟩ := hsurj b
    rw [differentialCount_shiftLeft_iterate f hf r a b₀]
    exact Finset.le_sup
      (f := fun b' ↦ BooleanFunction.differentialCount f a b') (Finset.mem_univ b₀)
  · refine Finset.sup_le fun b₀ _ ↦ ?_
    rw [← differentialCount_shiftLeft_iterate f hf r a b₀]
    exact Finset.le_sup
      (f := fun b' ↦ BooleanFunction.differentialCount f ((shiftLeft n)^[r] a) b')
      (Finset.mem_univ ((shiftLeft n)^[r] b₀))

private def rotl5 (m : ℕ) : ℕ :=
  (m >>> 1) + 16 * (m &&& 1)

private lemma rotl5_lt {m : ℕ} (hm : m < 32) : rotl5 m < 32 := by
  have h : ∀ k : Fin 32, rotl5 k.val < 32 := by
    intro k
    fin_cases k <;> decide
  exact h ⟨m, hm⟩

private lemma rotl5_iterate_lt (r : ℕ) {m : ℕ} (hm : m < 32) : rotl5^[r] m < 32 := by
  induction r with
  | zero => exact hm
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact rotl5_lt ih

private lemma shiftLeft_bool5EquivVec5_natToBool5 {m : ℕ} (hm : m < 32) :
    shiftLeft 5 (bool5EquivVec5 (natToBool5 m)) = bool5EquivVec5 (natToBool5 (rotl5 m)) := by
  have h : ∀ k : Fin 32,
      shiftLeft 5 (bool5EquivVec5 (natToBool5 k.val)) =
        bool5EquivVec5 (natToBool5 (rotl5 k.val)) := by
    intro k
    fin_cases k <;> ext i <;> fin_cases i <;> rfl
  exact h ⟨m, hm⟩

private lemma shiftLeft_iterate_bool5EquivVec5_natToBool5 (r : ℕ) {m : ℕ} (hm : m < 32) :
    (shiftLeft 5)^[r] (bool5EquivVec5 (natToBool5 m)) =
      bool5EquivVec5 (natToBool5 (rotl5^[r] m)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      shiftLeft_bool5EquivVec5_natToBool5 (rotl5_iterate_lt r hm)]

private lemma maxDiff5OverBList_1 : maxDiff5OverBList 1 = 8 := rfl
private lemma maxDiff5OverBList_3 : maxDiff5OverBList 3 ≤ 8 := by decide
private lemma maxDiff5OverBList_5 : maxDiff5OverBList 5 ≤ 8 := by decide
private lemma maxDiff5OverBList_7 : maxDiff5OverBList 7 ≤ 8 := by decide
private lemma maxDiff5OverBList_11 : maxDiff5OverBList 11 ≤ 8 := by decide
private lemma maxDiff5OverBList_15 : maxDiff5OverBList 15 ≤ 8 := by decide
private lemma maxDiff5OverBList_31 : maxDiff5OverBList 31 ≤ 8 := by decide

private lemma exists_orbit_rep_of_fin32 {m : Fin 32} (hm0 : m.val ≠ 0) :
    ∃ rep ∈ ({1, 3, 5, 7, 11, 15, 31} : Finset ℕ), ∃ r < 5, rotl5^[r] rep = m.val := by
  fin_cases m
  · exact absurd rfl hm0
  all_goals decide

/-- **Source Erratum Disproof for Open Problem 1 at $n = 5$**:
Open Problem 1 conjectures that for all $n \ge 5$, the differential uniformity of $\kappa$ on
$\mathbb{F}_2^n$ is $2^{n-2} - 2^{n-5}$. At $n = 5$, $2^{5-2} - 2^{5-5} = 7$ is odd, whereas the
differential uniformity of any Boolean map over $\mathbb{F}_2$ is even. -/
theorem not_openProblem1_at_five :
    BooleanFunction.differentialUniformity (kappa 5) ≠ 2 ^ (5 - 2) - 2 ^ (5 - 5) := by
  intro h
  have heven := BooleanFunction.even_differentialUniformity (kappa 5)
  rw [h] at heven
  revert heven
  decide

/-- Refutation of the universally quantified statement of Open Problem 1 ($n \ge 5$). -/
theorem not_openProblem1 :
    ¬ ∀ n : ℕ, 5 ≤ n →
      BooleanFunction.differentialUniformity (kappa n) = 2 ^ (n - 2) - 2 ^ (n - 5) :=
  fun h ↦ not_openProblem1_at_five (h 5 le_rfl)

/-- Exact differential uniformity of $\kappa$ on $\mathbb{F}_2^5$:
$\delta(\kappa) = 8$ (attained at $a = b = (1, 0, 0, 0, 0)$). -/
theorem differentialUniformity_kappa_five_eq_eight :
    BooleanFunction.differentialUniformity (kappa 5) = 8 := by
  rw [BooleanFunction.differentialUniformity_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a ha ↦ ?_
    have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
    let m : Fin 32 := fin32EquivVec5.symm a
    have ha_eq : a = bool5EquivVec5 (natToBool5 m.val) :=
      (fin32EquivVec5.apply_symm_apply a).symm
    have hm0 : m.val ≠ 0 := by
      rintro h0
      apply ha0
      rw [ha_eq, h0]
      ext i
      fin_cases i <;> rfl
    obtain ⟨rep, hrep_mem, r, _, hrot⟩ := exists_orbit_rep_of_fin32 hm0
    have hrep_lt : rep < 32 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrep_mem
      rcases hrep_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have ha_rot : a = (shiftLeft 5)^[r] (bool5EquivVec5 (natToBool5 rep)) := by
      rw [shiftLeft_iterate_bool5EquivVec5_natToBool5 r hrep_lt, hrot, ← ha_eq]
    rw [ha_rot, sup_differentialCount_shiftLeft_iterate (kappa 5) (shiftLeft_kappa 5),
      sup_differentialCount_kappa5_nat_eq hrep_lt]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrep_mem
    rcases hrep_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_of_eq maxDiff5OverBList_1
    · exact maxDiff5OverBList_3
    · exact maxDiff5OverBList_5
    · exact maxDiff5OverBList_7
    · exact maxDiff5OverBList_11
    · exact maxDiff5OverBList_15
    · exact maxDiff5OverBList_31
  · let a₁ : Fin 5 → ZMod 2 := bool5EquivVec5 (natToBool5 1)
    have ha₁0 : a₁ ≠ 0 := by
      intro h
      have := congrFun h 0
      revert this
      decide
    have hmem : a₁ ∈ Finset.univ.filter fun a : Fin 5 → ZMod 2 ↦ a ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁0⟩
    have hle := Finset.le_sup
      (f := fun a ↦ Finset.univ.sup fun b ↦ BooleanFunction.differentialCount (kappa 5) a b)
      hmem
    rw [sup_differentialCount_kappa5_nat_eq (by decide), maxDiff5OverBList_1] at hle
    exact hle

/-- Explicit differential witness on $\mathbb{F}_2^5$: for $a = b = (1, 0, 0, 0, 0) \ne 0$,
the differential count $\delta_\kappa(a, b) = 8$. -/
theorem differentialCount_kappa_five_witness :
    let a : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
    a ≠ 0 ∧ BooleanFunction.differentialCount (kappa 5) a a = 8 := by
  intro a
  refine ⟨fun h ↦ by have := congrFun h 0; revert this; decide, ?_⟩
  have ha_eq : a = bool5EquivVec5 (natToBool5 1) := by
    ext i
    fin_cases i <;> rfl
  rw [ha_eq, differentialCount_kappa5_nat_eq (by decide) (by decide)]
  rfl

/-- Repaired Open Problem 1: for every $n \ge 6$, the differential uniformity of
$\kappa = \gamma_0 + \gamma_2 + \gamma_4$ on $\mathbb{F}_2^n$ is $2^{n-2} - 2^{n-5}$. -/
def RepairedOpenProblem1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → BooleanFunction.differentialUniformity (kappa n) = 2 ^ (n - 2) - 2 ^ (n - 5)

/-- Definitional unfolding of `RepairedOpenProblem1`. -/
lemma repairedOpenProblem1_def :
    RepairedOpenProblem1 =
      ∀ n : ℕ, 6 ≤ n →
        BooleanFunction.differentialUniformity (kappa n) = 2 ^ (n - 2) - 2 ^ (n - 5) := rfl

end OpenProblem1

end Papers.arxiv_2509_24839
