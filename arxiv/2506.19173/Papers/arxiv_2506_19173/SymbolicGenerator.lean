module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamal Agbanwa, "A Closed-Form Symbolic
   Generator: $A^n + B^n = C^n + D^n$, for $n = 2,3$", arXiv:2506.19173 (v1),
   https://arxiv.org/abs/2506.19173v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2506_19173.QuadraticDivisor
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Symbolic Generator for Equal Sums of Two Cubes

This module formalizes the closed-form symbolic generator and integer recurrence sequences for the
Diophantine equation $A^3 + B^3 = C^3 + D^3$ from Jamal Agbanwa, *A Closed-Form Symbolic Generator:
$A^n + B^n = C^n + D^n$, for $n = 2,3$* (`arXiv:2506.19173v1`).

## Main declarations

* `alphaRoot`, `betaRoot`: Quadratic conjugate roots $7 \mp 4\sqrt{3}$ with
  `alphaRoot_add_betaRoot`, `alphaRoot_mul_betaRoot`, `alphaRoot_sq`, and `betaRoot_sq`.
* `genA`, `genB`, `genC`, `genD`: Closed-form real radical-exponential sequences indexed by
  $c_1 \in \mathbb{N}$.
* `genIntA`, `genIntB`, `genIntC`, `genIntD`: Second-order linear recurrence sequences over
  $\mathbb{Z}$, proved equal to the real closed-form sequences in `genA_eq_int`, `genB_eq_int`,
  `genC_eq_int`, `genD_eq_int`, and `gen_is_integer`.
* `gen_pell_identity`, `gen_coupled_quadratic`, `gen_cube_diff_eq_delta3`, `theorem_3_1_real`,
  `theorem_3_1_int`, `theorem_3_1_isEqualPowerSum`: Verification that
  $(A(c_1), B(c_1), C(c_1), D(c_1))$ satisfies $A^3 + B^3 = C^3 + D^3$ for all $c_1 \in \mathbb{N}$.
* `genInt_zero_example`, `table_1_solutions`, `record_c1_8_example`, `example_c1_5`,
  `genInt_cube_sum_ne_1729`: Explicit verification of the $c_1 = 0$ base case, the seven
  tabulated solutions for $1 \le c_1 \le 7$, the 10-digit solution at $c_1 = 8$, the $c_1 = 5$
  computational efficiency identity, and the non-occurrence of $1729$.
* `genInt_strict_order`, `genInt_cube_sum_strictMono`, `conjecture_1_infinite_two_cube_sums`,
  `conjecture_1_infinite_two_cube_sums_nat`, `exists_infinite_two_cube_sums`: Strict ordering and
  strict monotonicity of the generated cube sums, proving that the symbolic generator produces
  infinitely many positive integers (and natural numbers) expressible as sums of two positive cubes
  in two distinct ways.

## Source correspondence

* Closed-form symbolic generator, cube-difference identities for $\Delta_3$, and coupled quadratic
  identity (`eq:2.15`), Theorem 3.1 (closed-form family), Table 1 (`tab:solutions`), the $1729$
  non-occurrence remark, the $c_1 = 8$ record example, the $c_1 = 5$ efficiency example, and
  Conjecture 1 (infinite families for $n = 3$) in `main.tex`
  (Section 2.2 and Section 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19173

/-! ### Closed-form and integer recurrence definitions -/

/-- Smaller quadratic conjugate root $7 - 4\sqrt{3}$ of $x^2 - 14x + 1 = 0$. -/
@[expose] noncomputable def alphaRoot : ℝ := 7 - 4 * Real.sqrt 3

/-- Definitional equation for `alphaRoot`. -/
theorem alphaRoot_def : alphaRoot = 7 - 4 * Real.sqrt 3 := rfl

/-- Larger quadratic conjugate root $7 + 4\sqrt{3}$ of $x^2 - 14x + 1 = 0$. -/
@[expose] noncomputable def betaRoot : ℝ := 7 + 4 * Real.sqrt 3

/-- Definitional equation for `betaRoot`. -/
theorem betaRoot_def : betaRoot = 7 + 4 * Real.sqrt 3 := rfl

/-- Closed-form real sequence $C(c_1)$ of the symbolic generator. -/
@[expose] noncomputable def genC (c₁ : ℕ) : ℝ :=
  (-6 + (15 - 7 * Real.sqrt 3) * alphaRoot ^ c₁ + (15 + 7 * Real.sqrt 3) * betaRoot ^ c₁) / 4

/-- Definitional equation for `genC`. -/
theorem genC_def (c₁ : ℕ) :
    genC c₁ =
      (-6 + (15 - 7 * Real.sqrt 3) * alphaRoot ^ c₁ +
        (15 + 7 * Real.sqrt 3) * betaRoot ^ c₁) / 4 :=
  rfl

/-- Closed-form real sequence $B(c_1)$ of the symbolic generator. -/
@[expose] noncomputable def genB (c₁ : ℕ) : ℝ :=
  (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ c₁ + (7 + 5 * Real.sqrt 3) * betaRoot ^ c₁) / 4

/-- Definitional equation for `genB`. -/
theorem genB_def (c₁ : ℕ) :
    genB c₁ =
      (-18 + (7 - 5 * Real.sqrt 3) * alphaRoot ^ c₁ +
        (7 + 5 * Real.sqrt 3) * betaRoot ^ c₁) / 4 :=
  rfl

/-- Closed-form real sequence $A(c_1) = C(c_1) + 3$ of the symbolic generator. -/
@[expose] noncomputable def genA (c₁ : ℕ) : ℝ := genC c₁ + 3

/-- Definitional equation for `genA`. -/
theorem genA_def (c₁ : ℕ) : genA c₁ = genC c₁ + 3 := rfl

/-- Closed-form real sequence $D(c_1) = B(c_1) + 9$ of the symbolic generator. -/
@[expose] noncomputable def genD (c₁ : ℕ) : ℝ := genB c₁ + 9

/-- Definitional equation for `genD`. -/
theorem genD_def (c₁ : ℕ) : genD c₁ = genB c₁ + 9 := rfl

/-- Integer recurrence sequence $C_{\mathbb{Z}}(c_1)$ matching `genC`. -/
@[expose] def genIntC : ℕ → ℤ
  | 0 => 6
  | 1 => 93
  | n + 2 => 14 * genIntC (n + 1) - genIntC n + 18

/-- Base value of `genIntC` at $0$. -/
theorem genIntC_zero : genIntC 0 = 6 := rfl

/-- Base value of `genIntC` at $1$. -/
theorem genIntC_one : genIntC 1 = 93 := rfl

/-- Second-order linear recurrence relation for `genIntC`. -/
theorem genIntC_succ_succ (n : ℕ) :
    genIntC (n + 2) = 14 * genIntC (n + 1) - genIntC n + 18 :=
  rfl

/-- Definitional pattern-match characterization of `genIntC`. -/
theorem genIntC_def (c₁ : ℕ) :
    genIntC c₁ = match c₁ with
      | 0 => 6
      | 1 => 93
      | n + 2 => 14 * genIntC (n + 1) - genIntC n + 18 := by
  rcases c₁ with _ | _ | n <;> rfl

/-- Integer recurrence sequence $B_{\mathbb{Z}}(c_1)$ matching `genB`. -/
@[expose] def genIntB : ℕ → ℤ
  | 0 => -1
  | 1 => 50
  | n + 2 => 14 * genIntB (n + 1) - genIntB n + 54

/-- Base value of `genIntB` at $0$. -/
theorem genIntB_zero : genIntB 0 = -1 := rfl

/-- Base value of `genIntB` at $1$. -/
theorem genIntB_one : genIntB 1 = 50 := rfl

/-- Second-order linear recurrence relation for `genIntB`. -/
theorem genIntB_succ_succ (n : ℕ) :
    genIntB (n + 2) = 14 * genIntB (n + 1) - genIntB n + 54 :=
  rfl

/-- Definitional pattern-match characterization of `genIntB`. -/
theorem genIntB_def (c₁ : ℕ) :
    genIntB c₁ = match c₁ with
      | 0 => -1
      | 1 => 50
      | n + 2 => 14 * genIntB (n + 1) - genIntB n + 54 := by
  rcases c₁ with _ | _ | n <;> rfl

/-- Integer recurrence sequence $A_{\mathbb{Z}}(c_1) = C_{\mathbb{Z}}(c_1) + 3$. -/
@[expose] def genIntA (c₁ : ℕ) : ℤ := genIntC c₁ + 3

/-- Definitional equation for `genIntA`. -/
theorem genIntA_def (c₁ : ℕ) : genIntA c₁ = genIntC c₁ + 3 := rfl

/-- Integer recurrence sequence $D_{\mathbb{Z}}(c_1) = B_{\mathbb{Z}}(c_1) + 9$. -/
@[expose] def genIntD (c₁ : ℕ) : ℤ := genIntB c₁ + 9

/-- Definitional equation for `genIntD`. -/
theorem genIntD_def (c₁ : ℕ) : genIntD c₁ = genIntB c₁ + 9 := rfl

/-! ### Quadratic root identities and integrality -/

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- Sum of the conjugate roots `alphaRoot` and `betaRoot`. -/
theorem alphaRoot_add_betaRoot : alphaRoot + betaRoot = 14 := by
  rw [alphaRoot_def, betaRoot_def]
  ring

/-- Product of the conjugate roots `alphaRoot` and `betaRoot`. -/
theorem alphaRoot_mul_betaRoot : alphaRoot * betaRoot = 1 := by
  rw [alphaRoot_def, betaRoot_def]
  calc
    (7 - 4 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3) = 49 - 16 * Real.sqrt 3 ^ 2 := by ring
    _ = 49 - 16 * 3 := by rw [sqrt_three_sq]
    _ = 1 := by norm_num

/-- Quadratic equation satisfied by `alphaRoot`. -/
theorem alphaRoot_sq : alphaRoot ^ 2 = 14 * alphaRoot - 1 := by
  have hadd := alphaRoot_add_betaRoot
  have hmul := alphaRoot_mul_betaRoot
  calc
    alphaRoot ^ 2 = alphaRoot * (alphaRoot + betaRoot) - alphaRoot * betaRoot := by ring
    _ = alphaRoot * 14 - 1 := by rw [hadd, hmul]
    _ = 14 * alphaRoot - 1 := by ring

/-- Quadratic equation satisfied by `betaRoot`. -/
theorem betaRoot_sq : betaRoot ^ 2 = 14 * betaRoot - 1 := by
  have hadd := alphaRoot_add_betaRoot
  have hmul := alphaRoot_mul_betaRoot
  calc
    betaRoot ^ 2 = betaRoot * (alphaRoot + betaRoot) - alphaRoot * betaRoot := by ring
    _ = betaRoot * 14 - 1 := by rw [hadd, hmul]
    _ = 14 * betaRoot - 1 := by ring

private lemma root_linear_comb_recurrence (u v : ℝ) (n : ℕ) :
    u * alphaRoot ^ (n + 2) + v * betaRoot ^ (n + 2) =
      14 * (u * alphaRoot ^ (n + 1) + v * betaRoot ^ (n + 1)) -
        (u * alphaRoot ^ n + v * betaRoot ^ n) := by
  have ha : alphaRoot ^ (n + 2) = 14 * alphaRoot ^ (n + 1) - alphaRoot ^ n := by
    calc
      alphaRoot ^ (n + 2) = alphaRoot ^ n * alphaRoot ^ 2 := by ring
      _ = alphaRoot ^ n * (14 * alphaRoot - 1) := by rw [alphaRoot_sq]
      _ = 14 * alphaRoot ^ (n + 1) - alphaRoot ^ n := by ring
  have hb : betaRoot ^ (n + 2) = 14 * betaRoot ^ (n + 1) - betaRoot ^ n := by
    calc
      betaRoot ^ (n + 2) = betaRoot ^ n * betaRoot ^ 2 := by ring
      _ = betaRoot ^ n * (14 * betaRoot - 1) := by rw [betaRoot_sq]
      _ = 14 * betaRoot ^ (n + 1) - betaRoot ^ n := by ring
  rw [ha, hb]
  ring

private lemma real_eq_int_of_recurrence (g : ℕ → ℝ) (h : ℕ → ℤ) (K : ℤ)
    (h0 : g 0 = (h 0 : ℝ)) (h1 : g 1 = (h 1 : ℝ))
    (hg : ∀ n, g (n + 2) = 14 * g (n + 1) - g n + (K : ℝ))
    (hh : ∀ n, h (n + 2) = 14 * h (n + 1) - h n + K) (c₁ : ℕ) :
    g c₁ = (h c₁ : ℝ) := by
  induction c₁ using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h0
    · exact h1
    · rw [hg k, hh k, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

/-- Closed-form real sequence `genC` coincides with the integer recurrence `genIntC`. -/
theorem genC_eq_int (c₁ : ℕ) : genC c₁ = (genIntC c₁ : ℝ) := by
  refine real_eq_int_of_recurrence genC genIntC 18 ?_ ?_ ?_ genIntC_succ_succ c₁
  · rw [genC_def, genIntC_zero]
    ring
  · rw [genC_def, genIntC_one, alphaRoot_def, betaRoot_def]
    calc
      (-6 + (15 - 7 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3) ^ 1 +
          (15 + 7 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3) ^ 1) / 4
        = 51 + 14 * Real.sqrt 3 ^ 2 := by ring
      _ = 51 + 14 * 3 := by rw [sqrt_three_sq]
      _ = ((93 : ℤ) : ℝ) := by norm_num
  · intro n
    have hrec := root_linear_comb_recurrence (15 - 7 * Real.sqrt 3) (15 + 7 * Real.sqrt 3) n
    rw [genC_def, genC_def, genC_def]
    linarith

/-- Closed-form real sequence `genB` coincides with the integer recurrence `genIntB`. -/
theorem genB_eq_int (c₁ : ℕ) : genB c₁ = (genIntB c₁ : ℝ) := by
  refine real_eq_int_of_recurrence genB genIntB 54 ?_ ?_ ?_ genIntB_succ_succ c₁
  · rw [genB_def, genIntB_zero]
    ring
  · rw [genB_def, genIntB_one, alphaRoot_def, betaRoot_def]
    calc
      (-18 + (7 - 5 * Real.sqrt 3) * (7 - 4 * Real.sqrt 3) ^ 1 +
          (7 + 5 * Real.sqrt 3) * (7 + 4 * Real.sqrt 3) ^ 1) / 4
        = 20 + 10 * Real.sqrt 3 ^ 2 := by ring
      _ = 20 + 10 * 3 := by rw [sqrt_three_sq]
      _ = ((50 : ℤ) : ℝ) := by norm_num
  · intro n
    have hrec := root_linear_comb_recurrence (7 - 5 * Real.sqrt 3) (7 + 5 * Real.sqrt 3) n
    rw [genB_def, genB_def, genB_def]
    linarith

/-- Closed-form real sequence `genA` coincides with the integer recurrence `genIntA`. -/
theorem genA_eq_int (c₁ : ℕ) : genA c₁ = (genIntA c₁ : ℝ) := by
  rw [genA_def, genIntA_def, genC_eq_int]
  push_cast
  ring

/-- Closed-form real sequence `genD` coincides with the integer recurrence `genIntD`. -/
theorem genD_eq_int (c₁ : ℕ) : genD c₁ = (genIntD c₁ : ℝ) := by
  rw [genD_def, genIntD_def, genB_eq_int]
  push_cast
  ring

/-- All four closed-form generator values are integers for every $c_1 \in \mathbb{N}$. -/
theorem gen_is_integer (c₁ : ℕ) :
    (∃ a : ℤ, (a : ℝ) = genA c₁) ∧
      (∃ b : ℤ, (b : ℝ) = genB c₁) ∧
      (∃ c : ℤ, (c : ℝ) = genC c₁) ∧
      (∃ d : ℤ, (d : ℝ) = genD c₁) :=
  ⟨⟨genIntA c₁, (genA_eq_int c₁).symm⟩,
    ⟨genIntB c₁, (genB_eq_int c₁).symm⟩,
    ⟨genIntC c₁, (genC_eq_int c₁).symm⟩,
    ⟨genIntD c₁, (genD_eq_int c₁).symm⟩⟩

/-! ### Pell identity and equality of two cubes -/

/-- Pell-type quadratic invariant satisfied by `genC` and `genB` for all $c_1 \in \mathbb{N}$. -/
theorem gen_pell_identity (c₁ : ℕ) :
    (4 * genC c₁ + 6) ^ 2 - 3 * (4 * genB c₁ + 18) ^ 2 = 312 := by
  set p : ℝ := 15 - 7 * Real.sqrt 3
  set p' : ℝ := 15 + 7 * Real.sqrt 3
  set q : ℝ := 7 - 5 * Real.sqrt 3
  set q' : ℝ := 7 + 5 * Real.sqrt 3
  have hc : 4 * genC c₁ + 6 = p * alphaRoot ^ c₁ + p' * betaRoot ^ c₁ := by
    rw [genC_def]
    ring
  have hb : 4 * genB c₁ + 18 = q * alphaRoot ^ c₁ + q' * betaRoot ^ c₁ := by
    rw [genB_def]
    ring
  have hpq : p ^ 2 - 3 * q ^ 2 = 0 := by
    dsimp only [p, q]
    calc
      (15 - 7 * Real.sqrt 3) ^ 2 - 3 * (7 - 5 * Real.sqrt 3) ^ 2
        = 78 - 26 * Real.sqrt 3 ^ 2 := by ring
      _ = 78 - 26 * 3 := by rw [sqrt_three_sq]
      _ = 0 := by norm_num
  have hpq' : p' ^ 2 - 3 * q' ^ 2 = 0 := by
    dsimp only [p', q']
    calc
      (15 + 7 * Real.sqrt 3) ^ 2 - 3 * (7 + 5 * Real.sqrt 3) ^ 2
        = 78 - 26 * Real.sqrt 3 ^ 2 := by ring
      _ = 78 - 26 * 3 := by rw [sqrt_three_sq]
      _ = 0 := by norm_num
  have hcross : 2 * (p * p' - 3 * q * q') = 312 := by
    dsimp only [p, p', q, q']
    calc
      2 * ((15 - 7 * Real.sqrt 3) * (15 + 7 * Real.sqrt 3) -
          3 * (7 - 5 * Real.sqrt 3) * (7 + 5 * Real.sqrt 3))
        = 156 + 52 * Real.sqrt 3 ^ 2 := by ring
      _ = 156 + 52 * 3 := by rw [sqrt_three_sq]
      _ = 312 := by norm_num
  have hab : (alphaRoot * betaRoot) ^ c₁ = 1 := by
    rw [alphaRoot_mul_betaRoot, one_pow]
  rw [hc, hb]
  calc
    (p * alphaRoot ^ c₁ + p' * betaRoot ^ c₁) ^ 2 -
        3 * (q * alphaRoot ^ c₁ + q' * betaRoot ^ c₁) ^ 2
      = (p ^ 2 - 3 * q ^ 2) * alphaRoot ^ (2 * c₁) +
          (p' ^ 2 - 3 * q' ^ 2) * betaRoot ^ (2 * c₁) +
          2 * (p * p' - 3 * q * q') * (alphaRoot * betaRoot) ^ c₁ := by ring
    _ = 0 * alphaRoot ^ (2 * c₁) + 0 * betaRoot ^ (2 * c₁) + 312 * 1 := by
        rw [hpq, hpq', hcross, hab]
    _ = 312 := by ring

/-- Cube-difference identities $A(c_1)^3 = \Delta_3 + C(c_1)^3$ and
$D(c_1)^3 = \Delta_3 + B(c_1)^3$ for the closed-form symbolic generator. -/
theorem gen_cube_diff_eq_delta3 (c₁ : ℕ) :
    (genA c₁) ^ 3 = (9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27) + (genC c₁) ^ 3 ∧
      (genD c₁) ^ 3 = (27 * (genB c₁) ^ 2 + 243 * genB c₁ + 729) + (genB c₁) ^ 3 := by
  rw [genA_def, genD_def]
  constructor <;> ring

/-- Coupled quadratic relation linking `genC` and `genB`. -/
theorem gen_coupled_quadratic (c₁ : ℕ) :
    9 * (genC c₁) ^ 2 + 27 * genC c₁ + 27 = 27 * (genB c₁) ^ 2 + 243 * genB c₁ + 729 := by
  have hpell := gen_pell_identity c₁
  linarith

/-- Real closed-form identity $A(c_1)^3 + B(c_1)^3 = C(c_1)^3 + D(c_1)^3$ for all
$c_1 \in \mathbb{N}$. -/
theorem theorem_3_1_real (c₁ : ℕ) :
    (genA c₁) ^ 3 + (genB c₁) ^ 3 = (genC c₁) ^ 3 + (genD c₁) ^ 3 := by
  have hq := gen_coupled_quadratic c₁
  rw [genA_def, genD_def]
  linarith

/-- Integer recurrence identity $A_{\mathbb{Z}}(c_1)^3 + B_{\mathbb{Z}}(c_1)^3 =
C_{\mathbb{Z}}(c_1)^3 + D_{\mathbb{Z}}(c_1)^3$ for all $c_1 \in \mathbb{N}$. -/
theorem theorem_3_1_int (c₁ : ℕ) :
    (genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 = (genIntC c₁) ^ 3 + (genIntD c₁) ^ 3 := by
  have hreal :
      (((genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 : ℤ) : ℝ) =
        (((genIntC c₁) ^ 3 + (genIntD c₁) ^ 3 : ℤ) : ℝ) := by
    push_cast
    rw [← genA_eq_int, ← genB_eq_int, ← genC_eq_int, ← genD_eq_int]
    exact theorem_3_1_real c₁
  exact Int.cast_injective hreal

/-- Theorem 3.1 restated using `IsEqualPowerSum` and `IsEqualPowerSumReal`. -/
theorem theorem_3_1_isEqualPowerSum (c₁ : ℕ) :
    IsEqualPowerSum 3 (genIntA c₁) (genIntB c₁) (genIntC c₁) (genIntD c₁) ∧
      IsEqualPowerSumReal 3 (genA c₁) (genB c₁) (genC c₁) (genD c₁) :=
  ⟨theorem_3_1_int c₁, theorem_3_1_real c₁⟩

/-! ### Tabulated solutions and record example -/

/-- Verification of the base case at $c_1 = 0$, giving $9^3 + (-1)^3 = 6^3 + 8^3 = 728$. -/
theorem genInt_zero_example :
    genIntA 0 = 9 ∧ genIntB 0 = -1 ∧ genIntC 0 = 6 ∧ genIntD 0 = 8 ∧
      (genIntA 0) ^ 3 + (genIntB 0) ^ 3 = 728 ∧
      (genIntC 0) ^ 3 + (genIntD 0) ^ 3 = 728 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verification of the seven tabulated integer solutions for $1 \le c_1 \le 7$. -/
theorem table_1_solutions :
    (genIntA 1, genIntB 1, genIntC 1, genIntD 1, (genIntA 1) ^ 3 + (genIntB 1) ^ 3) =
      (96, 50, 93, 59, 1009736) ∧
    (genIntA 2, genIntB 2, genIntC 2, genIntD 2, (genIntA 2) ^ 3 + (genIntB 2) ^ 3) =
      (1317, 755, 1314, 764, 2714690888) ∧
    (genIntA 3, genIntB 3, genIntC 3, genIntD 3, (genIntA 3) ^ 3 + (genIntB 3) ^ 3) =
      (18324, 10574, 18321, 10583, 7334904115448) ∧
    (genIntA 4, genIntB 4, genIntC 4, genIntD 4, (genIntA 4) ^ 3 + (genIntB 4) ^ 3) =
      (255201, 147335, 255198, 147344, 19818905563705976) ∧
    (genIntA 5, genIntB 5, genIntC 5, genIntD 5, (genIntA 5) ^ 3 + (genIntB 5) ^ 3) =
      (3554472, 2052170, 3554469, 2052179, 53550675461437475048) ∧
    (genIntA 6, genIntB 6, genIntC 6, genIntD 6, (genIntA 6) ^ 3 + (genIntB 6) ^ 3) =
      (49507389, 28583099, 49507386, 28583108, 144693905277386048024168) ∧
    (genIntA 7, genIntB 7, genIntC 7, genIntD 7, (genIntA 7) ^ 3 + (genIntB 7) ^ 3) =
      (689548956, 398111270, 689548953, 398111279, 390962878508814502873889816) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verification of the 10-digit solution at $c_1 = 8$. -/
theorem record_c1_8_example :
    genIntA 8 = 9604177977 ∧
      genIntB 8 = 5544974735 ∧
      genIntC 8 = 9604177974 ∧
      genIntD 8 = 5544974744 ∧
      (genIntA 8) ^ 3 + (genIntB 8) ^ 3 = (genIntC 8) ^ 3 + (genIntD 8) ^ 3 :=
  ⟨rfl, rfl, rfl, rfl, theorem_3_1_int 8⟩

/-- Computational efficiency example at $c_1 = 5$:
$3554472^3 + 2052170^3 = 3554469^3 + 2052179^3$. -/
theorem example_c1_5 : (3554472 : ℤ) ^ 3 + 2052170 ^ 3 = 3554469 ^ 3 + 2052179 ^ 3 := by
  norm_num

/-! ### Ordering, strict monotonicity, and infinite families -/

private lemma int_rec_step_pos (f : ℕ → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (h01 : f 0 < f 1) (h1 : 0 < f 1)
    (hrec : ∀ n, f (n + 2) = 14 * f (n + 1) - f n + K) :
    ∀ n, f n < f (n + 1) ∧ 0 < f (n + 1)
  | 0 => ⟨h01, h1⟩
  | n + 1 => by
    obtain ⟨h_lt, h_pos⟩ := int_rec_step_pos f K hK h01 h1 hrec n
    have hn : f (n + 1 + 1) = 14 * f (n + 1) - f n + K := hrec n
    omega

private lemma genIntB_step_pos (n : ℕ) : genIntB n < genIntB (n + 1) ∧ 0 < genIntB (n + 1) :=
  int_rec_step_pos genIntB 54 (by norm_num) (by norm_num [genIntB_zero, genIntB_one])
    (by norm_num [genIntB_one]) genIntB_succ_succ n

private lemma genIntC_step_pos (n : ℕ) : genIntC n < genIntC (n + 1) ∧ 0 < genIntC (n + 1) :=
  int_rec_step_pos genIntC 18 (by norm_num) (by norm_num [genIntC_zero, genIntC_one])
    (by norm_num [genIntC_one]) genIntC_succ_succ n

/-- Strict ordering $0 < B_{\mathbb{Z}}(c_1) < D_{\mathbb{Z}}(c_1) < C_{\mathbb{Z}}(c_1) <
A_{\mathbb{Z}}(c_1)$ for all $c_1 \ge 1$. -/
theorem genInt_strict_order {c₁ : ℕ} (hc : 1 ≤ c₁) :
    0 < genIntB c₁ ∧ genIntB c₁ < genIntD c₁ ∧
      genIntD c₁ < genIntC c₁ ∧ genIntC c₁ < genIntA c₁ := by
  obtain ⟨n, rfl⟩ : ∃ n, c₁ = n + 1 := ⟨c₁ - 1, by omega⟩
  have hb : 0 < genIntB (n + 1) := (genIntB_step_pos n).2
  have hbd : genIntB (n + 1) < genIntD (n + 1) := by
    rw [genIntD_def]
    omega
  have hca : genIntC (n + 1) < genIntA (n + 1) := by
    rw [genIntA_def]
    omega
  have hdc_pos : 0 < genIntC (n + 1) - genIntD (n + 1) := by
    refine (int_rec_step_pos (fun k ↦ genIntC k - genIntD k) 72 (by norm_num) ?_ ?_ ?_ n).2
    · rw [genIntD_def, genIntD_def, genIntC_zero, genIntB_zero, genIntC_one, genIntB_one]
      norm_num
    · rw [genIntD_def, genIntC_one, genIntB_one]
      norm_num
    · intro k
      rw [genIntD_def, genIntD_def, genIntD_def, genIntC_succ_succ, genIntB_succ_succ]
      ring
  exact ⟨hb, hbd, by omega, hca⟩

private lemma int_cube_lt_cube {x y : ℤ} (hx : 0 < x) (hxy : x < y) : x ^ 3 < y ^ 3 := by
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  nlinarith

/-- The generated integer cube sum $c_1 \mapsto A_{\mathbb{Z}}(c_1)^3 + B_{\mathbb{Z}}(c_1)^3$
is strictly monotone on $\mathbb{N}$. -/
theorem genInt_cube_sum_strictMono :
    StrictMono (fun c₁ : ℕ ↦ (genIntA c₁) ^ 3 + (genIntB c₁) ^ 3) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases n with _ | k
  · have h0 : (genIntA 0) ^ 3 + (genIntB 0) ^ 3 = 728 := rfl
    have h1 : (genIntA (0 + 1)) ^ 3 + (genIntB (0 + 1)) ^ 3 = 1009736 := rfl
    omega
  · have ha_pos : 0 < genIntA (k + 1) := by
      rw [genIntA_def]
      have := (genIntC_step_pos k).2
      omega
    have ha_lt : genIntA (k + 1) < genIntA (k + 1 + 1) := by
      rw [genIntA_def, genIntA_def]
      have := (genIntC_step_pos (k + 1)).1
      omega
    have hb_pos : 0 < genIntB (k + 1) := (genIntB_step_pos k).2
    have hb_lt : genIntB (k + 1) < genIntB (k + 1 + 1) := (genIntB_step_pos (k + 1)).1
    have ha3 := int_cube_lt_cube ha_pos ha_lt
    have hb3 := int_cube_lt_cube hb_pos hb_lt
    omega

/-- Non-occurrence of the Hardy–Ramanujan taxicab number $1729$ in the closed-form cube-sum
generator: $c_1 = 0$ produces $728$ and every $c_1 \ge 1$ produces at least $1009736 > 1729$. -/
theorem genInt_cube_sum_ne_1729 (c₁ : ℕ) :
    (genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 ≠ 1729 ∧
      (genIntC c₁) ^ 3 + (genIntD c₁) ^ 3 ≠ 1729 := by
  have hAB : (genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 ≠ 1729 := by
    rcases c₁ with _ | k
    · have h0 : (genIntA 0) ^ 3 + (genIntB 0) ^ 3 = 728 := rfl
      omega
    · have hmono := genInt_cube_sum_strictMono.monotone (by omega : 1 ≤ k + 1)
      have h1 : (genIntA 1) ^ 3 + (genIntB 1) ^ 3 = 1009736 := rfl
      omega
  refine ⟨hAB, ?_⟩
  rw [← theorem_3_1_int c₁]
  exact hAB

private lemma nat_cube_sum_witness (k : ℕ) :
    0 < (genIntA (k + 1)).toNat ∧ 0 < (genIntB (k + 1)).toNat ∧
      0 < (genIntC (k + 1)).toNat ∧ 0 < (genIntD (k + 1)).toNat ∧
      ({(genIntA (k + 1)).toNat, (genIntB (k + 1)).toNat} : Finset ℕ) ≠
        {(genIntC (k + 1)).toNat, (genIntD (k + 1)).toNat} ∧
      (genIntA (k + 1)).toNat ^ 3 + (genIntB (k + 1)).toNat ^ 3 =
        (genIntC (k + 1)).toNat ^ 3 + (genIntD (k + 1)).toNat ^ 3 ∧
      (((genIntA (k + 1)).toNat ^ 3 + (genIntB (k + 1)).toNat ^ 3 : ℕ) : ℤ) =
        (genIntA (k + 1)) ^ 3 + (genIntB (k + 1)) ^ 3 := by
  obtain ⟨hb, hbd, hdc, hca⟩ := genInt_strict_order (by omega : 1 ≤ k + 1)
  have ha_eq : ((genIntA (k + 1)).toNat : ℤ) = genIntA (k + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hb_eq : ((genIntB (k + 1)).toNat : ℤ) = genIntB (k + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hc_eq : ((genIntC (k + 1)).toNat : ℤ) = genIntC (k + 1) :=
    Int.toNat_of_nonneg (by omega)
  have hd_eq : ((genIntD (k + 1)).toNat : ℤ) = genIntD (k + 1) :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro hset
    have ha_mem :
        (genIntA (k + 1)).toNat ∈
          ({(genIntC (k + 1)).toNat, (genIntD (k + 1)).toNat} : Finset ℕ) := by
      rw [← hset]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    omega
  · have hint := theorem_3_1_int (k + 1)
    have hcast :
        (((genIntA (k + 1)).toNat ^ 3 + (genIntB (k + 1)).toNat ^ 3 : ℕ) : ℤ) =
          (((genIntC (k + 1)).toNat ^ 3 + (genIntD (k + 1)).toNat ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [ha_eq, hb_eq, hc_eq, hd_eq]
      exact hint
    exact Int.ofNat.inj hcast
  · push_cast
    rw [ha_eq, hb_eq]

/-- The symbolic generator produces infinitely many positive natural numbers expressible as sums of
two positive cubes in two distinct ways. -/
theorem conjecture_1_infinite_two_cube_sums_nat :
    Set.Infinite
      {N : ℕ | ∃ c₁ : ℕ, 1 ≤ c₁ ∧
        0 < genIntA c₁ ∧ 0 < genIntB c₁ ∧ 0 < genIntC c₁ ∧ 0 < genIntD c₁ ∧
        ({(genIntA c₁).toNat, (genIntB c₁).toNat} : Finset ℕ) ≠
          {(genIntC c₁).toNat, (genIntD c₁).toNat} ∧
        (genIntA c₁).toNat ^ 3 + (genIntB c₁).toNat ^ 3 = N ∧
        (genIntC c₁).toNat ^ 3 + (genIntD c₁).toNat ^ 3 = N ∧
        (genA c₁) ^ 3 + (genB c₁) ^ 3 = (N : ℝ) ∧
        (genC c₁) ^ 3 + (genD c₁) ^ 3 = (N : ℝ)} := by
  let g : ℕ → ℕ := fun k ↦ (genIntA (k + 1)).toNat ^ 3 + (genIntB (k + 1)).toNat ^ 3
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h1 := (nat_cube_sum_witness k).2.2.2.2.2.2
    have h2 := (nat_cube_sum_witness (k + 1)).2.2.2.2.2.2
    have hlt := genInt_cube_sum_strictMono (by omega : k + 1 < k + 1 + 1)
    rw [← Int.ofNat_lt]
    dsimp only [g]
    rw [h1, h2]
    exact hlt
  refine Set.infinite_of_injective_forall_mem hg_mono.injective fun k ↦ ?_
  obtain ⟨hb, hbd, hdc, hca⟩ := genInt_strict_order (by omega : 1 ≤ k + 1)
  obtain ⟨_, _, _, _, hne, heq, hcast⟩ := nat_cube_sum_witness k
  refine ⟨k + 1, by omega, by omega, hb, by omega, by omega, hne, rfl, heq.symm, ?_, ?_⟩
  · have hr1 : (genA (k + 1)) ^ 3 + (genB (k + 1)) ^ 3 =
        (((genIntA (k + 1)) ^ 3 + (genIntB (k + 1)) ^ 3 : ℤ) : ℝ) := by
      rw [genA_eq_int, genB_eq_int]
      push_cast
      rfl
    rw [hr1, ← hcast]
    dsimp only [g]
    push_cast
    rfl
  · have hr2 : (genC (k + 1)) ^ 3 + (genD (k + 1)) ^ 3 =
        (((genIntA (k + 1)) ^ 3 + (genIntB (k + 1)) ^ 3 : ℤ) : ℝ) := by
      rw [genC_eq_int, genD_eq_int]
      exact_mod_cast (theorem_3_1_int (k + 1)).symm
    rw [hr2, ← hcast]
    dsimp only [g]
    push_cast
    rfl

/-- The symbolic generator produces infinitely many positive integers expressible as sums of two
positive cubes in two distinct ways. -/
theorem conjecture_1_infinite_two_cube_sums :
    Set.Infinite
      {N : ℤ | ∃ c₁ : ℕ, 1 ≤ c₁ ∧
        0 < genIntA c₁ ∧ 0 < genIntB c₁ ∧ 0 < genIntC c₁ ∧ 0 < genIntD c₁ ∧
        ({genIntA c₁, genIntB c₁} : Finset ℤ) ≠ {genIntC c₁, genIntD c₁} ∧
        (genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 = N ∧
        (genIntC c₁) ^ 3 + (genIntD c₁) ^ 3 = N ∧
        (genA c₁) ^ 3 + (genB c₁) ^ 3 = (N : ℝ) ∧
        (genC c₁) ^ 3 + (genD c₁) ^ 3 = (N : ℝ)} := by
  have hinf := conjecture_1_infinite_two_cube_sums_nat
  refine (hinf.image Int.ofNat_injective.injOn).mono ?_
  rintro _ ⟨N, ⟨c₁, hc₁, ha, hb, hc, hd, hne, hN1, hN2, hr1, hr2⟩, rfl⟩
  have ha_eq : ((genIntA c₁).toNat : ℤ) = genIntA c₁ := Int.toNat_of_nonneg (by omega)
  have hb_eq : ((genIntB c₁).toNat : ℤ) = genIntB c₁ := Int.toNat_of_nonneg (by omega)
  have hc_eq : ((genIntC c₁).toNat : ℤ) = genIntC c₁ := Int.toNat_of_nonneg (by omega)
  have hd_eq : ((genIntD c₁).toNat : ℤ) = genIntD c₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨c₁, hc₁, ha, hb, hc, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro hset
    apply hne
    have himg :
        ({(genIntA c₁).toNat, (genIntB c₁).toNat} : Finset ℕ).image Int.ofNat =
          ({(genIntC c₁).toNat, (genIntD c₁).toNat} : Finset ℕ).image Int.ofNat := by
      simpa [Finset.image_insert, Finset.image_singleton, ha_eq, hb_eq, hc_eq, hd_eq] using hset
    exact Finset.image_injective Int.ofNat_injective himg
  · have hcast1 : ((genIntA c₁) ^ 3 + (genIntB c₁) ^ 3 : ℤ) =
        (((genIntA c₁).toNat ^ 3 + (genIntB c₁).toNat ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [ha_eq, hb_eq]
    rw [hcast1, hN1]
    rfl
  · have hcast2 : ((genIntC c₁) ^ 3 + (genIntD c₁) ^ 3 : ℤ) =
        (((genIntC c₁).toNat ^ 3 + (genIntD c₁).toNat ^ 3 : ℕ) : ℤ) := by
      push_cast
      rw [hc_eq, hd_eq]
    rw [hcast2, hN2]
    rfl
  · simpa using hr1
  · simpa using hr2

/-- Existential corollary: infinitely many positive integers are expressible as sums of two
positive cubes in two distinct ways. -/
theorem exists_infinite_two_cube_sums :
    Set.Infinite
      {N : ℤ | ∃ a b c d : ℤ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        ({a, b} : Finset ℤ) ≠ {c, d} ∧
        a ^ 3 + b ^ 3 = N ∧ c ^ 3 + d ^ 3 = N} := by
  refine conjecture_1_infinite_two_cube_sums.mono ?_
  rintro N ⟨c₁, _, ha, hb, hc, hd, hne, h1, h2, _, _⟩
  exact ⟨genIntA c₁, genIntB c₁, genIntC c₁, genIntD c₁, ha, hb, hc, hd, hne, h1, h2⟩

end Papers.arxiv_2506_19173
