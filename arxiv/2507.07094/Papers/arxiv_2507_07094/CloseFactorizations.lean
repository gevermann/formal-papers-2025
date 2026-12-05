module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan,
   "Numbers with three close factorizations and central lattice points on hyperbolas",
   arXiv:2507.07094 (v1), https://arxiv.org/abs/2507.07094. Original paper copyright (c) 2025
   Tsz Ho Chan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2507_07094.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Close Factorizations and Three-Close-Factorization Bounds

Formalization of Sections 1 and 2 of Tsz Ho Chan, *"Numbers with three close factorizations and
central lattice points on hyperbolas"* (`arXiv:2507.07094v1`,
`New3CloseFactor.tex`, lines 28–86 and 137–182), building on the
shared carrier definitions `IsCloseFactorization` and `IsThreeCloseFactorization` from
`Papers.«arxiv-2507.07094».Defs`.

## Main declarations

* `Papers.«arxiv-2507.07094».IsCloseFactorization.lt_B`,
  `Papers.«arxiv-2507.07094».isCloseFactorization_iff_nat`:
  positivity and upper-bound properties for general $k$-close factorizations
  $N = A B = (A + a_i)(B - b_i)$ with $0 < A, B$ and strictly increasing positive
  $a, b : \mathrm{Fin}\ m \to \mathbb{N}$, plus equivalence with natural-number subtraction.
* `Papers.«arxiv-2507.07094».isThreeCloseFactorization_iff_isCloseFactorization`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.b₁_lt_B`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.b₂_lt_B`,
  `Papers.«arxiv-2507.07094».isThreeCloseFactorization_iff_nat`:
  equivalence of the three-close-factorization predicate ($k = 3$) with the `Fin 2`
  specialization and natural-number subtraction.
* `Papers.«arxiv-2507.07094».isThreeCloseFactorization_3950100`,
  `Papers.«arxiv-2507.07094».isThreeCloseFactorization_72`,
  `Papers.«arxiv-2507.07094».not_forall_le_quarter_max_mul_sub_one_sq_of_four_le`:
  explicit numerical examples and counterexample showing that
  $A, B \le \frac{1}{4}\max(a_2,b_2)(\max(a_2,b_2)-1)^2$ fails at $\max(a_2,b_2) = 4$.
* `Papers.«arxiv-2507.07094».closeFactor_mul_eq_add_mul`,
  `Papers.«arxiv-2507.07094».closeFactor_mul_lt_mul`,
  `Papers.«arxiv-2507.07094».closeFactor_div_sub_div`,
  `Papers.«arxiv-2507.07094».closeFactor_le_div_mul_and_lt`,
  `Papers.«arxiv-2507.07094».closeFactor_lt_of_le`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.b₁_lt_a₁`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.b₂_lt_a₂`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.max_eq_a₂`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.det_eq_and_pos`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.det_pos`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.one_le_det`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.mul_lt_mul`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.div_b_sub_div_b`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.det_mul_A_eq`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_eq_div_det`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.div_a_sub_div_a`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.det_mul_B_eq`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.B_eq_div_det`:
  fundamental factorization identities and determinant $D = a_2 b_1 - b_2 a_1 > 0$.
* `Papers.«arxiv-2507.07094».le_sqrt_mul_and_sqrt_mul_le_iff`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.le_sqrt_and_sqrt_le_iff`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.four_mul_A_le`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.four_le_a₂`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_le_quarter_of_le`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_le_quarter`,
  `Papers.«arxiv-2507.07094».le_quarter_mul_sub_three_mul_add_one`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_eq_quarter_iff`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.A_eq_quarter_iff_nat`,
  `Papers.«arxiv-2507.07094».eq_quarter_mul_sub_three_mul_add_one_iff`,
  `Papers.«arxiv-2507.07094».isThreeCloseFactorization_extremal`,
  `Papers.«arxiv-2507.07094».exists_isThreeCloseFactorization_eq_quarter_of_odd`:
  upper bound $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$ for $B \le \sqrt{N} \le A$, complete
  equality characterization, and parametric extremal family.
* `Papers.«arxiv-2507.07094».extremal_cube_root_and_sixth_root_bounds`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.cube_root_and_sixth_root_bounds_of_eq`,
  `Papers.«arxiv-2507.07094».infinite_isThreeCloseFactorization_sixth_root_bounds`,
  `Papers.«arxiv-2507.07094».extremal_sub_eq_and_lt`,
  `Papers.«arxiv-2507.07094».IsThreeCloseFactorization.extremal_center_gap`:
  hyperbola lattice-point bounds and center-distance gap for $a_2 > 8$.

## Source correspondence

* `New3CloseFactor.tex`:
  * Section 1 (`\eqref{factor1}`, lines 32–50):
    `Papers.«arxiv-2507.07094».isThreeCloseFactorization_3950100`,
    `Papers.«arxiv-2507.07094».isThreeCloseFactorization_72`, and refutation
    `Papers.«arxiv-2507.07094».not_forall_le_quarter_max_mul_sub_one_sq_of_four_le` of
    `\label{thm0}`.
  * Section 1 (`\label{thm1}`, `\eqref{ab}`, `\eqref{lattice2}`, lines 59–86) and Section 2
    (`\eqref{basic1}`, `\eqref{basic2}`, `D > 0`, `\eqref{basic3}`, extremal family, lines
    137–182): single-factor and determinant identities, upper bound
    $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$, equality characterization, converse
    construction, lattice-point bounds `\eqref{lattice2}`, and center-distance gap for $a_2 > 8$.
-/

public section

namespace Papers.arxiv_2507_07094

/-! ### General $k$-Close Factorizations and Three Close Factorizations -/

/-- In a close factorization, every downward shift $b_i$ satisfies $b_i < B$. -/
theorem IsCloseFactorization.lt_B {N A B m : ℕ} {a b : Fin m → ℕ}
    (h : IsCloseFactorization N A B a b) (i : Fin m) : b i < B := by
  rcases h with ⟨hN, hA, _, _, _, ha, _, _, hEq⟩
  have hEq_i := hEq i
  have h1 : (0 : ℤ) < N := by exact_mod_cast hN
  have h2 : (0 : ℤ) < A + a i := by
    have := ha i
    omega
  nlinarith

/-- Equivalence between `IsCloseFactorization` and the natural-number formulation
$N = (A + a_i)(B - b_i)$ using truncated subtraction. -/
theorem isCloseFactorization_iff_nat {N A B m : ℕ} {a b : Fin m → ℕ} :
    IsCloseFactorization N A B a b ↔
      0 < N ∧ 0 < A ∧ 0 < B ∧ StrictMono a ∧ StrictMono b ∧
        (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ N = A * B ∧
        ∀ i, N = (A + a i) * (B - b i) := by
  constructor
  · intro h
    have hlt : ∀ i, b i < B := h.lt_B
    rcases h with ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, hEq⟩
    refine ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, fun i ↦ ?_⟩
    have hEq_i := hEq i
    have hle : b i ≤ B := (hlt i).le
    zify [hle]
    exact hEq_i
  · rintro ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, hEq⟩
    refine ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, fun i ↦ ?_⟩
    have hEq_i := hEq i
    have hpos : 0 < B - b i := by
      by_contra h0
      have hsub : B - b i = 0 := by omega
      rw [hsub, mul_zero] at hEq_i
      omega
    have hle : b i ≤ B := by omega
    have hz := congrArg (Int.ofNat : ℕ → ℤ) hEq_i
    simpa [Int.ofNat_sub hle] using hz

/-- Equivalence between `IsThreeCloseFactorization` and the `Fin 2` specialization
`IsCloseFactorization N A B ![a₁, a₂] ![b₁, b₂]`. -/
theorem isThreeCloseFactorization_iff_isCloseFactorization (N A B a₁ a₂ b₁ b₂ : ℕ) :
    IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ↔
      IsCloseFactorization N A B ![a₁, a₂] ![b₁, b₂] := by
  have strictMono_vec2 : ∀ x y : ℕ, StrictMono ![x, y] ↔ x < y := by
    intro x y
    constructor
    · intro hs
      exact hs (by decide : (0 : Fin 2) < 1)
    · intro hxy i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  constructor
  · rintro ⟨hN, hA, hB, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hEq₁, hEq₂⟩
    refine ⟨hN, hA, hB, (strictMono_vec2 a₁ a₂).2 ha₁₂, (strictMono_vec2 b₁ b₂).2 hb₁₂,
      ?_, ?_, hMul, ?_⟩
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> simpa using ‹_›
  · rintro ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, hEq⟩
    have ha₁₂ : a₁ < a₂ := (strictMono_vec2 a₁ a₂).1 haM
    have hb₁₂ : b₁ < b₂ := (strictMono_vec2 b₁ b₂).1 hbM
    refine ⟨hN, hA, hB, ?_, ha₁₂, ?_, hb₁₂, hMul, ?_, ?_⟩
    · simpa using ha 0
    · simpa using hb 0
    · simpa using hEq 0
    · simpa using hEq 1

/-- In three close factorizations, $b_2 < B$. -/
theorem IsThreeCloseFactorization.b₂_lt_B {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) : b₂ < B :=
  ((isThreeCloseFactorization_iff_isCloseFactorization N A B a₁ a₂ b₁ b₂).1 h).lt_B 1

/-- In three close factorizations, $b_1 < B$. -/
theorem IsThreeCloseFactorization.b₁_lt_B {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) : b₁ < B :=
  ((isThreeCloseFactorization_iff_isCloseFactorization N A B a₁ a₂ b₁ b₂).1 h).lt_B 0

/-- Equivalence between `IsThreeCloseFactorization` and the natural-number formulation
$N = (A + a_1)(B - b_1) = (A + a_2)(B - b_2)$. -/
theorem isThreeCloseFactorization_iff_nat {N A B a₁ a₂ b₁ b₂ : ℕ} :
    IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ↔
      0 < N ∧ 0 < A ∧ 0 < B ∧ 0 < a₁ ∧ a₁ < a₂ ∧ 0 < b₁ ∧ b₁ < b₂ ∧ N = A * B ∧
        N = (A + a₁) * (B - b₁) ∧ N = (A + a₂) * (B - b₂) := by
  rw [isThreeCloseFactorization_iff_isCloseFactorization, isCloseFactorization_iff_nat]
  constructor
  · rintro ⟨hN, hA, hB, haM, hbM, ha, hb, hMul, hEq⟩
    have ha₁₂ : a₁ < a₂ := haM (by decide : (0 : Fin 2) < 1)
    have hb₁₂ : b₁ < b₂ := hbM (by decide : (0 : Fin 2) < 1)
    refine ⟨hN, hA, hB, ?_, ha₁₂, ?_, hb₁₂, hMul, ?_, ?_⟩
    · simpa using ha 0
    · simpa using hb 0
    · simpa using hEq 0
    · simpa using hEq 1
  · rintro ⟨hN, hA, hB, ha₁, ha₁₂, hb₁, hb₁₂, hMul, hEq₁, hEq₂⟩
    refine ⟨hN, hA, hB, ?_, ?_, ?_, ?_, hMul, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i
      · simpa using hEq₁
      · simpa using hEq₂

/-! ### Concrete Examples and Refutation of the $\max(a_2, b_2) \ge 4$ Bound -/

/-- The introductory example $3950100 = 1881 \cdot 2100 = 1890 \cdot 2090 = 1900 \cdot 2079$. -/
theorem isThreeCloseFactorization_3950100 :
    IsThreeCloseFactorization 3950100 1881 2100 9 19 10 21 := by
  rw [isThreeCloseFactorization_iff]
  norm_num

/-- The small example $72 = 6 \cdot 12 = 8 \cdot 9 = 9 \cdot 8$ with $A = 6$, $B = 12$,
$a_1 = 2$, $a_2 = 3$, $b_1 = 3$, $b_2 = 4$. -/
theorem isThreeCloseFactorization_72 :
    IsThreeCloseFactorization 72 6 12 2 3 3 4 := by
  rw [isThreeCloseFactorization_iff]
  norm_num

/-- Counterexample showing that $A, B \le \frac{1}{4}\max(a_2, b_2)(\max(a_2, b_2) - 1)^2$
does not hold for all three close factorizations with $\max(a_2, b_2) \ge 4$, witnessed by
$N = 72 = 6 \cdot 12 = 8 \cdot 9 = 9 \cdot 8$ where $\max(3, 4) = 4$ and $B = 12 > 9$. -/
theorem not_forall_le_quarter_max_mul_sub_one_sq_of_four_le :
    ¬ ∀ N A B a₁ a₂ b₁ b₂ : ℕ,
      IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ →
      4 ≤ max a₂ b₂ →
      (A : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 ∧
        (B : ℝ) ≤ (1 / 4 : ℝ) * max a₂ b₂ * ((max a₂ b₂ : ℝ) - 1) ^ 2 := by
  intro hAll
  have h72 := hAll 72 6 12 2 3 3 4 isThreeCloseFactorization_72 (by decide)
  norm_num at h72

/-! ### Basic Factorization Identities and the Determinant $D$ -/

/-- Expanding $A B = (A + a)(B - b)$ with $b < B$ gives $a B = b A + a b$. -/
theorem closeFactor_mul_eq_add_mul {A B a b : ℕ} (hb : b < B)
    (h : A * B = (A + a) * (B - b)) : a * B = b * A + a * b := by
  have hle : b ≤ B := hb.le
  zify [hle] at h ⊢
  linarith

/-- From $A B = (A + a)(B - b)$ with $a > 0$, $b > 0$, and $b < B$, we have $b A < a B$. -/
theorem closeFactor_mul_lt_mul {A B a b : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < B)
    (h : A * B = (A + a) * (B - b)) : b * A < a * B := by
  have heq := closeFactor_mul_eq_add_mul hb h
  have hab : 0 < a * b := Nat.mul_pos ha hb0
  omega

/-- From $A B = (A + a)(B - b)$ with $A > 0$, $a > 0$, and $b < B$, we have
$\frac{B}{A} - \frac{b}{a} = \frac{b}{A}$. -/
theorem closeFactor_div_sub_div {A B a b : ℕ} (hA : 0 < A) (ha : 0 < a) (hb : b < B)
    (h : A * B = (A + a) * (B - b)) :
    (B : ℝ) / A - (b : ℝ) / a = (b : ℝ) / A := by
  have heq : (a : ℝ) * B = b * A + a * b := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb h
  have hA0 : (A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  linarith

/-- When $B \le A$, $A B = (A + a)(B - b)$ with $B, a, b > 0$ and $b < B$ yields
$b \le \frac{A}{B} b < a$. -/
theorem closeFactor_le_div_mul_and_lt {A B a b : ℕ} (hB : 0 < B) (ha : 0 < a) (hb0 : 0 < b)
    (hb : b < B) (hBA : B ≤ A) (h : A * B = (A + a) * (B - b)) :
    (b : ℝ) ≤ (A : ℝ) / B * b ∧ (A : ℝ) / B * b < a := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hBAr : (B : ℝ) ≤ A := by exact_mod_cast hBA
  have hbpos : (0 : ℝ) ≤ b := by positivity
  have hlt : (b : ℝ) * A < a * B := by
    exact_mod_cast closeFactor_mul_lt_mul ha hb0 hb h
  constructor
  · have h1 : (1 : ℝ) ≤ (A : ℝ) / B := (one_le_div hBpos).2 hBAr
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hBpos]
    linarith

/-- When $B \le A$, $A B = (A + a)(B - b)$ with $a, b > 0$ and $b < B$ implies $b < a$. -/
theorem closeFactor_lt_of_le {A B a b : ℕ} (ha : 0 < a) (hb0 : 0 < b)
    (hb : b < B) (hBA : B ≤ A) (h : A * B = (A + a) * (B - b)) : b < a := by
  have hlt : b * A < a * B := closeFactor_mul_lt_mul ha hb0 hb h
  have h1 : b * B ≤ b * A := Nat.mul_le_mul_left b hBA
  have h2 : b * B < a * B := lt_of_le_of_lt h1 hlt
  exact Nat.lt_of_mul_lt_mul_right h2

/-- When $B \le A$, three close factorizations satisfy $b_1 < a_1$. -/
theorem IsThreeCloseFactorization.b₁_lt_a₁ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) : b₁ < a₁ := by
  have hb₁ := h.b₁_lt_B
  have hnat := (isThreeCloseFactorization_iff_nat.1 h)
  exact closeFactor_lt_of_le hnat.2.2.2.1 hnat.2.2.2.2.2.1 hb₁ hBA
    (hnat.2.2.2.2.2.2.2.1.symm.trans hnat.2.2.2.2.2.2.2.2.1)

/-- When $B \le A$, three close factorizations satisfy $b_2 < a_2$. -/
theorem IsThreeCloseFactorization.b₂_lt_a₂ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) : b₂ < a₂ := by
  have hb₂ := h.b₂_lt_B
  have hnat := (isThreeCloseFactorization_iff_nat.1 h)
  have ha₂ : 0 < a₂ := by omega
  have hb₂0 : 0 < b₂ := by omega
  exact closeFactor_lt_of_le ha₂ hb₂0 hb₂ hBA
    (hnat.2.2.2.2.2.2.2.1.symm.trans hnat.2.2.2.2.2.2.2.2.2)

/-- When $B \le A$, $a_2$ is the largest of $a_1, a_2, b_1, b_2$. -/
theorem IsThreeCloseFactorization.max_eq_a₂ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    max (max a₁ a₂) (max b₁ b₂) = a₂ := by
  have hb₂a₂ : b₂ < a₂ := h.b₂_lt_a₂ hBA
  rcases h with ⟨_, _, _, _, ha₁₂, _, hb₁₂, _, _, _⟩
  omega

/-- Algebraic rewrite and positivity of the determinant $D = a_2 b_1 - b_2 a_1 =
(a_2 - a_1) b_1 - (b_2 - b_1) a_1 > 0$. -/
theorem IsThreeCloseFactorization.det_eq_and_pos {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ =
      ((a₂ : ℤ) - a₁) * b₁ - ((b₂ : ℤ) - b₁) * a₁ ∧
      0 < (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ := by
  have hb₁B := h.b₁_lt_B
  have hb₂B := h.b₂_lt_B
  have hnat := isThreeCloseFactorization_iff_nat.1 h
  rcases hnat with ⟨_, hA, _, ha₁, ha₁₂, _, hb₁₂, hN, hN₁, hN₂⟩
  have heq1 : a₁ * B = b₁ * A + a₁ * b₁ := closeFactor_mul_eq_add_mul hb₁B (hN.symm.trans hN₁)
  have heq2 : a₂ * B = b₂ * A + a₂ * b₂ := closeFactor_mul_eq_add_mul hb₂B (hN.symm.trans hN₂)
  have hDetA : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A = a₂ * a₁ * ((b₂ : ℤ) - b₁) := by
    have hz1 : (a₁ : ℤ) * B = b₁ * A + a₁ * b₁ := by exact_mod_cast heq1
    have hz2 : (a₂ : ℤ) * B = b₂ * A + a₂ * b₂ := by exact_mod_cast heq2
    nlinarith
  have hRhsPos : (0 : ℤ) < a₂ * a₁ * ((b₂ : ℤ) - b₁) := by
    have ha₁z : (0 : ℤ) < a₁ := by exact_mod_cast ha₁
    have ha₂z : (0 : ℤ) < a₂ := by
      have : 0 < a₂ := by omega
      exact_mod_cast this
    have hbDiff : (0 : ℤ) < (b₂ : ℤ) - b₁ := by
      have : b₁ < b₂ := hb₁₂
      omega
    positivity
  have hAz : (0 : ℤ) < A := by exact_mod_cast hA
  refine ⟨by ring, ?_⟩
  nlinarith

/-- Positivity of the integer determinant $D = a_2 b_1 - b_2 a_1 > 0$. -/
theorem IsThreeCloseFactorization.det_pos {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    0 < (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ :=
  h.det_eq_and_pos.2

/-- Integer lower bound $1 \le a_2 b_1 - b_2 a_1$ on the determinant. -/
theorem IsThreeCloseFactorization.one_le_det {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    1 ≤ (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ := by
  have := h.det_pos
  omega

/-- Natural-number strict inequality $b_2 a_1 < a_2 b_1$. -/
theorem IsThreeCloseFactorization.mul_lt_mul {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    b₂ * a₁ < a₂ * b₁ := by
  have := h.det_pos
  zify
  linarith

/-- Determinant identity $((a_2 b_1 - b_2 a_1) : \mathbb{Z}) \cdot A = a_2 a_1 (b_2 - b_1)$. -/
theorem IsThreeCloseFactorization.det_mul_A_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A = a₂ * a₁ * ((b₂ : ℤ) - b₁) := by
  have hb₁B := h.b₁_lt_B
  have hb₂B := h.b₂_lt_B
  have hnat := isThreeCloseFactorization_iff_nat.1 h
  rcases hnat with ⟨_, _, _, _, _, _, _, hN, hN₁, hN₂⟩
  have hz1 : (a₁ : ℤ) * B = b₁ * A + a₁ * b₁ := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb₁B (hN.symm.trans hN₁)
  have hz2 : (a₂ : ℤ) * B = b₂ * A + a₂ * b₂ := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb₂B (hN.symm.trans hN₂)
  nlinarith

/-- Determinant identity $((a_2 b_1 - b_2 a_1) : \mathbb{Z}) \cdot B = b_2 b_1 (a_2 - a_1)$. -/
theorem IsThreeCloseFactorization.det_mul_B_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * B = b₂ * b₁ * ((a₂ : ℤ) - a₁) := by
  have hb₁B := h.b₁_lt_B
  have hb₂B := h.b₂_lt_B
  have hnat := isThreeCloseFactorization_iff_nat.1 h
  rcases hnat with ⟨_, _, _, _, _, _, _, hN, hN₁, hN₂⟩
  have hz1 : (a₁ : ℤ) * B = b₁ * A + a₁ * b₁ := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb₁B (hN.symm.trans hN₁)
  have hz2 : (a₂ : ℤ) * B = b₂ * A + a₂ * b₂ := by
    exact_mod_cast closeFactor_mul_eq_add_mul hb₂B (hN.symm.trans hN₂)
  nlinarith

/-- Real identity $\frac{b_1}{a_1} - \frac{b_2}{a_2} = \frac{b_2 - b_1}{A}$. -/
theorem IsThreeCloseFactorization.div_b_sub_div_b {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (b₁ : ℝ) / a₁ - (b₂ : ℝ) / a₂ = ((b₂ : ℝ) - b₁) / A := by
  have hb₁B := h.b₁_lt_B
  have hb₂B := h.b₂_lt_B
  have hnat := isThreeCloseFactorization_iff_nat.1 h
  rcases hnat with ⟨_, hA, _, ha₁, ha₁₂, _, _, hN, hN₁, hN₂⟩
  have ha₂ : 0 < a₂ := by omega
  have h1 := closeFactor_div_sub_div hA ha₁ hb₁B (hN.symm.trans hN₁)
  have h2 := closeFactor_div_sub_div hA ha₂ hb₂B (hN.symm.trans hN₂)
  rw [sub_div]
  linarith

/-- Explicit formula $A = \frac{a_2 a_1 (b_2 - b_1)}{a_2 b_1 - b_2 a_1}$ over $\mathbb{R}$. -/
theorem IsThreeCloseFactorization.A_eq_div_det {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (A : ℝ) = a₂ * a₁ * ((b₂ : ℝ) - b₁) / ((a₂ : ℝ) * b₁ - b₂ * a₁) := by
  have hDetPos : (0 : ℝ) < (a₂ : ℝ) * b₁ - b₂ * a₁ := by exact_mod_cast h.det_pos
  have hDetA : ((a₂ : ℝ) * b₁ - b₂ * a₁) * A = a₂ * a₁ * ((b₂ : ℝ) - b₁) := by
    exact_mod_cast h.det_mul_A_eq
  rw [eq_div_iff hDetPos.ne', mul_comm]
  exact hDetA

/-- Real identity $\frac{a_2}{b_2} - \frac{a_1}{b_1} = \frac{a_2 - a_1}{B}$. -/
theorem IsThreeCloseFactorization.div_a_sub_div_a {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (a₂ : ℝ) / b₂ - (a₁ : ℝ) / b₁ = ((a₂ : ℝ) - a₁) / B := by
  have hDetB : ((a₂ : ℝ) * b₁ - b₂ * a₁) * B = b₂ * b₁ * ((a₂ : ℝ) - a₁) := by
    exact_mod_cast h.det_mul_B_eq
  rcases h with ⟨_, _, hB, _, _, hb₁, hb₁₂, _, _, _⟩
  have hb₂ : 0 < b₂ := by omega
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hb₁0 : (b₁ : ℝ) ≠ 0 := by exact_mod_cast hb₁.ne'
  have hb₂0 : (b₂ : ℝ) ≠ 0 := by exact_mod_cast hb₂.ne'
  field_simp [hB0, hb₁0, hb₂0]
  linear_combination hDetB

/-- Explicit formula $B = \frac{b_2 b_1 (a_2 - a_1)}{a_2 b_1 - b_2 a_1}$ over $\mathbb{R}$. -/
theorem IsThreeCloseFactorization.B_eq_div_det {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (B : ℝ) = b₂ * b₁ * ((a₂ : ℝ) - a₁) / ((a₂ : ℝ) * b₁ - b₂ * a₁) := by
  have hDetPos : (0 : ℝ) < (a₂ : ℝ) * b₁ - b₂ * a₁ := by exact_mod_cast h.det_pos
  have hDetB : ((a₂ : ℝ) * b₁ - b₂ * a₁) * B = b₂ * b₁ * ((a₂ : ℝ) - a₁) := by
    exact_mod_cast h.det_mul_B_eq
  rw [eq_div_iff hDetPos.ne', mul_comm]
  exact hDetB

/-! ### Upper Bound $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$ and Equality Characterization -/

/-- When $N = A B$ for natural numbers $A, B$, the condition $B \le \sqrt{N} \le A$ is
equivalent to $B \le A$. -/
theorem le_sqrt_mul_and_sqrt_mul_le_iff {N A B : ℕ} (hN : N = A * B) :
    (B : ℝ) ≤ Real.sqrt N ∧ Real.sqrt N ≤ A ↔ B ≤ A := by
  subst hN
  constructor
  · rintro ⟨hB, hA⟩
    have hBA : (B : ℝ) ≤ A := hB.trans hA
    exact_mod_cast hBA
  · intro hBA
    have hBA_r : (B : ℝ) ≤ A := by exact_mod_cast hBA
    have hA0 : (0 : ℝ) ≤ A := by positivity
    refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_left hA0).2 ?_⟩
    · push_cast
      nlinarith
    · push_cast
      nlinarith

/-- Equivalence of $B \le \sqrt{N} \le A$ and $B \le A$ for three close factorizations. -/
theorem IsThreeCloseFactorization.le_sqrt_and_sqrt_le_iff {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) :
    (B : ℝ) ≤ Real.sqrt N ∧ Real.sqrt N ≤ A ↔ B ≤ A :=
  le_sqrt_mul_and_sqrt_mul_le_iff (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.2.1

/-- Private algebraic core for the upper bound and equality case of three close factorizations. -/
private theorem isThreeCloseFactorization_four_mul_A_chain {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    4 * (A : ℤ) ≤ 4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) ∧
      4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) ≤
        4 * (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) ∧
      4 * (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) =
        (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) -
          (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 ∧
      (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) -
          (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 ≤
        (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) := by
  have hb₁a₁ : (b₁ : ℤ) ≤ (a₁ : ℤ) - 1 := by
    have := h.b₁_lt_a₁ hBA
    omega
  have hDetEq : (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ =
      ((a₂ : ℤ) - a₁) * b₁ - ((b₂ : ℤ) - b₁) * a₁ := h.det_eq_and_pos.1
  have hDetOne : 1 ≤ (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ := h.one_le_det
  have hDetA : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A = a₂ * a₁ * ((b₂ : ℤ) - b₁) := h.det_mul_A_eq
  rcases h with ⟨_, hA, _, _, ha₁₂, _, _, _, _, _⟩
  have hAz : (0 : ℤ) ≤ A := by positivity
  have ha₂z : (0 : ℤ) ≤ a₂ := by positivity
  have haDiff : (0 : ℤ) ≤ (a₂ : ℤ) - a₁ := by omega
  have h1 : 4 * (A : ℤ) ≤ 4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) := by nlinarith
  have hSub : ((a₂ : ℤ) - a₁) * b₁ - ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) ≤
      ((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1 := by
    have hm : ((a₂ : ℤ) - a₁) * b₁ ≤ ((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hb₁a₁ haDiff
    linarith
  have hA_eq : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A =
      a₂ * (((a₂ : ℤ) - a₁) * b₁ - ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁)) := by
    linear_combination hDetA + a₂ * hDetEq
  have h2 : 4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) ≤
      4 * (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) := by
    rw [hA_eq]
    nlinarith
  have h3 : 4 * (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) =
      (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) -
        (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 := by ring
  have hsq : 0 ≤ (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 := by positivity
  have h4 : (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) -
        (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 ≤
      (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) := by linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Integer upper bound $4 A \le a_2 (a_2 - 3)(a_2 + 1)$ when $B \le A$. -/
theorem IsThreeCloseFactorization.four_mul_A_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    4 * (A : ℤ) ≤ a₂ * ((a₂ : ℤ) - 3) * (a₂ + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := isThreeCloseFactorization_four_mul_A_chain h hBA
  linarith

/-- When $B \le A$, any three close factorizations satisfy $4 \le a_2$. -/
theorem IsThreeCloseFactorization.four_le_a₂ {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) : 4 ≤ a₂ := by
  have hbound := h.four_mul_A_le hBA
  have hA : 0 < A := (isThreeCloseFactorization_iff.1 h).2.1
  have hpos : (0 : ℤ) < (a₂ : ℤ) * ((a₂ : ℤ) - 3) * (a₂ + 1) := by
    have : (0 : ℤ) < 4 * A := by positivity
    linarith
  have ha₂_nonneg : (0 : ℤ) ≤ a₂ := by positivity
  have ha₂1_pos : (0 : ℤ) < a₂ + 1 := by positivity
  by_contra hlt
  have hle3 : (a₂ : ℤ) - 3 ≤ 0 := by omega
  have h12 : (a₂ : ℤ) * ((a₂ : ℤ) - 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha₂_nonneg hle3
  have hle0 : (a₂ : ℤ) * ((a₂ : ℤ) - 3) * (a₂ + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h12 ha₂1_pos.le
  linarith

/-- Real upper bound $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$ when $B \le A$. -/
theorem IsThreeCloseFactorization.A_le_quarter_of_le {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂) (hBA : B ≤ A) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) := by
  have hbound : (4 * (A : ℝ)) ≤ a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) := by
    exact_mod_cast h.four_mul_A_le hBA
  linarith

/-- Real upper bound $A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$ when $B \le \sqrt{N} \le A$. -/
theorem IsThreeCloseFactorization.A_le_quarter {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) :=
  h.A_le_quarter_of_le (h.le_sqrt_and_sqrt_le_iff.1 ⟨hB, hA⟩)

/-- Flat-binder upper bound matching the $k = 3$ close-factorization hypothesis: if positive
integers satisfy $N = A B = (A + a_1)(B - b_1) = (A + a_2)(B - b_2)$ with $0 < a_1 < a_2$,
$0 < b_1 < b_2$, and $B \le \sqrt{N} \le A$, then
$A \le \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$. -/
theorem le_quarter_mul_sub_three_mul_add_one {N A B a₁ a₂ b₁ b₂ : ℕ}
    (hNpos : 0 < N) (hApos : 0 < A) (hBpos : 0 < B)
    (ha₁pos : 0 < a₁) (ha₁₂ : a₁ < a₂) (hb₁pos : 0 < b₁) (hb₁₂ : b₁ < b₂)
    (hN : N = A * B) (hN₁ : N = (A + a₁) * (B - b₁)) (hN₂ : N = (A + a₂) * (B - b₂))
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A) :
    (A : ℝ) ≤ (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) := by
  have hcf : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ :=
    isThreeCloseFactorization_iff_nat.2
      ⟨hNpos, hApos, hBpos, ha₁pos, ha₁₂, hb₁pos, hb₁₂, hN, hN₁, hN₂⟩
  exact hcf.A_le_quarter hB hA

/-- Natural-number equality characterization for $A = \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$
when $B \le \sqrt{N} \le A$. -/
theorem IsThreeCloseFactorization.A_eq_quarter_iff_nat {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A) :
    (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) ↔
      3 < a₂ ∧ Odd a₂ ∧ 4 * A = a₂ * (a₂ + 1) * (a₂ - 3) ∧
        4 * B = (a₂ - 2) * (a₂ - 1) ^ 2 ∧ 2 * a₁ = a₂ + 1 ∧ 2 * b₁ = a₂ - 1 ∧
        b₂ = a₂ - 2 := by
  have hBA : B ≤ A := h.le_sqrt_and_sqrt_le_iff.1 ⟨hB, hA⟩
  constructor
  · intro hEq
    have h4A_z : 4 * (A : ℤ) = a₂ * ((a₂ : ℤ) - 3) * (a₂ + 1) := by
      have hr : (4 * (A : ℝ)) = a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) := by linarith
      exact_mod_cast hr
    have ha₂4 : 4 ≤ a₂ := h.four_le_a₂ hBA
    obtain ⟨h1, h2, h3, h4⟩ := isThreeCloseFactorization_four_mul_A_chain h hBA
    have hD_eq : 4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) = 4 * (A : ℤ) := by linarith
    have h2_eq : 4 * (((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A) =
        4 * (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) := by linarith
    have h4_eq : (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) -
          (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 =
        (a₂ : ℤ) * ((a₂ : ℤ) - 3) * ((a₂ : ℤ) + 1) := by linarith
    have hDetOne : (a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁ = 1 := by
      have hApos : (0 : ℤ) < A := by
        exact_mod_cast (isThreeCloseFactorization_iff.1 h).2.1
      have hMul : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A = 1 * A := by linarith
      exact mul_right_cancel₀ hApos.ne' hMul
    have ha₂_pos : (0 : ℤ) < a₂ := by omega
    have hSqZero : (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 = 0 := by
      have hm : (a₂ : ℤ) * (2 * (a₁ : ℤ) - ((a₂ : ℤ) + 1)) ^ 2 = 0 := by linarith
      rcases Int.mul_eq_zero.1 hm with h0 | h0
      · exact absurd h0 ha₂_pos.ne'
      · exact h0
    have h2a₁_z : 2 * (a₁ : ℤ) = (a₂ : ℤ) + 1 := by
      have := sq_eq_zero_iff.1 hSqZero
      omega
    have ha₁2 : 2 * a₁ = a₂ + 1 := by exact_mod_cast h2a₁_z
    have hOdd : Odd a₂ := ⟨a₁ - 1, by
      have : 0 < a₁ := (isThreeCloseFactorization_iff.1 h).2.2.2.1
      omega⟩
    have hDetA : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A = a₂ * a₁ * ((b₂ : ℤ) - b₁) :=
      h.det_mul_A_eq
    have hDetEq := h.det_eq_and_pos.1
    have hA_eq_det : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A =
        a₂ * (((a₂ : ℤ) - a₁) * b₁ - ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁)) := by
      linear_combination hDetA + a₂ * hDetEq
    have hb₁_eq : (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * b₁ - 1) =
        a₂ * (((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1) := by
      have hLHS : ((a₂ : ℤ) * b₁ - (b₂ : ℤ) * a₁) * A =
          (a₂ : ℤ) * (((a₂ : ℤ) - a₁) * b₁ - 1) := by
        rw [hA_eq_det, hDetOne]
      linarith
    have haDiffPos : (0 : ℤ) < (a₂ : ℤ) - a₁ := by
      have : a₁ < a₂ := (isThreeCloseFactorization_iff.1 h).2.2.2.2.1
      omega
    have hb₁_z : (b₁ : ℤ) = (a₁ : ℤ) - 1 := by
      have hsub1 : ((a₂ : ℤ) - a₁) * b₁ - 1 = ((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) - 1 :=
        mul_left_cancel₀ ha₂_pos.ne' hb₁_eq
      have hsub2 : ((a₂ : ℤ) - a₁) * b₁ = ((a₂ : ℤ) - a₁) * ((a₁ : ℤ) - 1) := by linarith
      exact mul_left_cancel₀ haDiffPos.ne' hsub2
    have h2b₁ : 2 * b₁ = a₂ - 1 := by omega
    have hb₂_z : (b₂ : ℤ) = (a₂ : ℤ) - 2 := by
      have ha₁pos_z : (0 : ℤ) < a₁ := by omega
      have h2b₁_z : 2 * (b₁ : ℤ) = (a₂ : ℤ) - 1 := by omega
      have h2mul : 2 * ((b₂ : ℤ) * a₁) = 2 * (((a₂ : ℤ) - 2) * a₁) := by
        calc
          2 * ((b₂ : ℤ) * a₁) = (a₂ : ℤ) * (2 * (b₁ : ℤ)) - 2 := by
            linear_combination -2 * hDetOne
          _ = (a₂ : ℤ) * ((a₂ : ℤ) - 1) - 2 := by rw [h2b₁_z]
          _ = ((a₂ : ℤ) - 2) * ((a₂ : ℤ) + 1) := by ring
          _ = ((a₂ : ℤ) - 2) * (2 * (a₁ : ℤ)) := by rw [h2a₁_z]
          _ = 2 * (((a₂ : ℤ) - 2) * a₁) := by ring
      have hmul : (b₂ : ℤ) * a₁ = ((a₂ : ℤ) - 2) * a₁ := by omega
      exact mul_right_cancel₀ ha₁pos_z.ne' hmul
    have hb₂_nat : b₂ = a₂ - 2 := by omega
    have h4A_nat : 4 * A = a₂ * (a₂ + 1) * (a₂ - 3) := by
      zify [show 3 ≤ a₂ by omega]
      linarith
    have hDetB := h.det_mul_B_eq
    have h4B_z : 4 * (B : ℤ) = ((a₂ : ℤ) - 2) * ((a₂ : ℤ) - 1) ^ 2 := by
      have hB_eq : (B : ℤ) = b₂ * b₁ * ((a₂ : ℤ) - a₁) := by
        rw [hDetOne, one_mul] at hDetB
        exact hDetB
      have h2b₁_z : 2 * (b₁ : ℤ) = (a₂ : ℤ) - 1 := by omega
      calc
        4 * (B : ℤ) = (b₂ : ℤ) * (2 * (b₁ : ℤ)) * (2 * (a₂ : ℤ) - 2 * (a₁ : ℤ)) := by
          rw [hB_eq]; ring
        _ = ((a₂ : ℤ) - 2) * ((a₂ : ℤ) - 1) ^ 2 := by
          rw [hb₂_z, h2b₁_z, h2a₁_z]; ring
    have h4B_nat : 4 * B = (a₂ - 2) * (a₂ - 1) ^ 2 := by
      zify [show 2 ≤ a₂ by omega, show 1 ≤ a₂ by omega]
      exact h4B_z
    exact ⟨by omega, hOdd, h4A_nat, h4B_nat, ha₁2, h2b₁, hb₂_nat⟩
  · rintro ⟨_, _, h4A, _, _, _, _⟩
    have h4A_z : 4 * (A : ℤ) = a₂ * (a₂ + 1) * ((a₂ : ℤ) - 3) := by
      zify [show 3 ≤ a₂ by omega] at h4A
      linarith
    have h4A_r : 4 * (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) := by exact_mod_cast h4A_z
    linarith

/-- Real equality characterization for $A = \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$
when $B \le \sqrt{N} \le A$. -/
theorem IsThreeCloseFactorization.A_eq_quarter_iff {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A) :
    (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) ↔
      3 < a₂ ∧ Odd a₂ ∧ (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) / 4 ∧
        (B : ℝ) = ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 / 4 ∧
        (a₁ : ℝ) = (a₂ + 1 : ℝ) / 2 ∧ (b₁ : ℝ) = ((a₂ : ℝ) - 1) / 2 ∧
        (b₂ : ℝ) = (a₂ : ℝ) - 2 := by
  rw [h.A_eq_quarter_iff_nat hB hA]
  constructor
  · rintro ⟨ha₂3, hOdd, h4A, h4B, h2a₁, h2b₁, hb₂⟩
    have hA_r : 4 * (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) := by
      have hz : 4 * (A : ℤ) = a₂ * (a₂ + 1) * ((a₂ : ℤ) - 3) := by
        zify [show 3 ≤ a₂ by omega] at h4A; exact h4A
      exact_mod_cast hz
    have hB_r : 4 * (B : ℝ) = ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 := by
      have hz : 4 * (B : ℤ) = ((a₂ : ℤ) - 2) * ((a₂ : ℤ) - 1) ^ 2 := by
        zify [show 2 ≤ a₂ by omega, show 1 ≤ a₂ by omega] at h4B; exact h4B
      exact_mod_cast hz
    have ha₁_r : 2 * (a₁ : ℝ) = (a₂ : ℝ) + 1 := by exact_mod_cast h2a₁
    have hb₁_r : 2 * (b₁ : ℝ) = (a₂ : ℝ) - 1 := by
      have hz : 2 * (b₁ : ℤ) = (a₂ : ℤ) - 1 := by
        zify [show 1 ≤ a₂ by omega] at h2b₁; exact h2b₁
      exact_mod_cast hz
    have hb₂_r : (b₂ : ℝ) = (a₂ : ℝ) - 2 := by
      have hz : (b₂ : ℤ) = (a₂ : ℤ) - 2 := by
        zify [show 2 ≤ a₂ by omega] at hb₂; exact hb₂
      exact_mod_cast hz
    refine ⟨ha₂3, hOdd, by linarith, by linarith, by linarith, by linarith, hb₂_r⟩
  · rintro ⟨ha₂3, hOdd, hA_r, hB_r, ha₁_r, hb₁_r, hb₂_r⟩
    have h4A_z : 4 * (A : ℤ) = a₂ * (a₂ + 1) * ((a₂ : ℤ) - 3) := by
      have : 4 * (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) := by linarith
      exact_mod_cast this
    have h4B_z : 4 * (B : ℤ) = ((a₂ : ℤ) - 2) * ((a₂ : ℤ) - 1) ^ 2 := by
      have : 4 * (B : ℝ) = ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 := by linarith
      exact_mod_cast this
    have h2a₁_z : 2 * (a₁ : ℤ) = a₂ + 1 := by
      have : 2 * (a₁ : ℝ) = (a₂ : ℝ) + 1 := by linarith
      exact_mod_cast this
    have h2b₁_z : 2 * (b₁ : ℤ) = (a₂ : ℤ) - 1 := by
      have : 2 * (b₁ : ℝ) = (a₂ : ℝ) - 1 := by linarith
      exact_mod_cast this
    have hb₂_z : (b₂ : ℤ) = (a₂ : ℤ) - 2 := by exact_mod_cast hb₂_r
    refine ⟨ha₂3, hOdd, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · zify [show 3 ≤ a₂ by omega, show 2 ≤ a₂ by omega, show 1 ≤ a₂ by omega]
        linarith

/-- Flat-binder equality characterization for $A = \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$
under the $k = 3$ close-factorization hypothesis with $B \le \sqrt{N} \le A$. -/
theorem eq_quarter_mul_sub_three_mul_add_one_iff {N A B a₁ a₂ b₁ b₂ : ℕ}
    (hNpos : 0 < N) (hApos : 0 < A) (hBpos : 0 < B)
    (ha₁pos : 0 < a₁) (ha₁₂ : a₁ < a₂) (hb₁pos : 0 < b₁) (hb₁₂ : b₁ < b₂)
    (hN : N = A * B) (hN₁ : N = (A + a₁) * (B - b₁)) (hN₂ : N = (A + a₂) * (B - b₂))
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A) :
    (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) ↔
      3 < a₂ ∧ Odd a₂ ∧ (A : ℝ) = a₂ * (a₂ + 1) * ((a₂ : ℝ) - 3) / 4 ∧
        (B : ℝ) = ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 / 4 ∧
        (a₁ : ℝ) = (a₂ + 1 : ℝ) / 2 ∧ (b₁ : ℝ) = ((a₂ : ℝ) - 1) / 2 ∧
        (b₂ : ℝ) = (a₂ : ℝ) - 2 := by
  have hcf : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ :=
    isThreeCloseFactorization_iff_nat.2
      ⟨hNpos, hApos, hBpos, ha₁pos, ha₁₂, hb₁pos, hb₁₂, hN, hN₁, hN₂⟩
  exact hcf.A_eq_quarter_iff hB hA

/-- Converse extremal family: for every integer $K \ge 2$, setting $a_2 = 2K + 1$, $a_1 = K + 1$,
$b_2 = 2K - 1$, $b_1 = K$, $A = (2K + 1)(K + 1)(K - 1)$, $B = (2K - 1)K^2$, and $N = A B$ gives
three close factorizations satisfying $B \le \sqrt{N} \le A$ and attaining equality
$A = \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$. -/
theorem isThreeCloseFactorization_extremal {K : ℕ} (hK : 2 ≤ K) :
    IsThreeCloseFactorization
        (((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2))
        ((2 * K + 1) * (K + 1) * (K - 1)) ((2 * K - 1) * K ^ 2)
        (K + 1) (2 * K + 1) K (2 * K - 1) ∧
      (((2 * K - 1) * K ^ 2 : ℕ) : ℝ) ≤
        Real.sqrt ((((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2) : ℕ)) ∧
      Real.sqrt ((((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2) : ℕ)) ≤
        (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) ∧
      (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) =
        (1 / 4 : ℝ) * (2 * K + 1 : ℕ) * (((2 * K + 1 : ℕ) : ℝ) - 3) *
          (((2 * K + 1 : ℕ) : ℝ) + 1) := by
  have hK1 : 1 ≤ K := by omega
  have hApos : 0 < (2 * K + 1) * (K + 1) * (K - 1) := by
    have : 0 < K - 1 := by omega
    positivity
  have hBpos : 0 < (2 * K - 1) * K ^ 2 := by
    have : 0 < 2 * K - 1 := by omega
    positivity
  have hcf : IsThreeCloseFactorization
      (((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2))
      ((2 * K + 1) * (K + 1) * (K - 1)) ((2 * K - 1) * K ^ 2)
      (K + 1) (2 * K + 1) K (2 * K - 1) := by
    rw [isThreeCloseFactorization_iff]
    refine ⟨Nat.mul_pos hApos hBpos, hApos, hBpos, by omega, by omega, by omega, by omega, rfl,
      ?_, ?_⟩ <;>
    · zify [hK1, show 1 ≤ 2 * K by omega]
      ring
  have hBA : (2 * K - 1) * K ^ 2 ≤ (2 * K + 1) * (K + 1) * (K - 1) := by
    zify [hK1, show 1 ≤ 2 * K by omega]
    nlinarith
  have hSqrt := hcf.le_sqrt_and_sqrt_le_iff.2 hBA
  have hEq : (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) =
      (1 / 4 : ℝ) * (2 * K + 1 : ℕ) * (((2 * K + 1 : ℕ) : ℝ) - 3) *
        (((2 * K + 1 : ℕ) : ℝ) + 1) := by
    have hz : (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℤ) =
        (2 * (K : ℤ) + 1) * ((K : ℤ) + 1) * ((K : ℤ) - 1) := by
      zify [hK1]
    have hr : (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℝ) =
        (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) * ((K : ℝ) - 1) := by exact_mod_cast hz
    rw [hr]
    push_cast
    ring
  exact ⟨hcf, hSqrt.1, hSqrt.2, hEq⟩

/-- Existence of an equality-attaining three close factorization for every odd integer $a_2 > 3$. -/
theorem exists_isThreeCloseFactorization_eq_quarter_of_odd {a₂ : ℕ}
    (ha₂ : 3 < a₂) (hodd : Odd a₂) :
    ∃ N A B a₁ b₁ b₂ : ℕ,
      IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ∧
      (B : ℝ) ≤ Real.sqrt N ∧ Real.sqrt N ≤ A ∧
      (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1) := by
  rcases hodd with ⟨K, rfl⟩
  have hK : 2 ≤ K := by omega
  obtain ⟨hcf, hB, hA, hEq⟩ := isThreeCloseFactorization_extremal hK
  exact ⟨_, _, _, _, _, _, hcf, hB, hA, hEq⟩

/-! ### Hyperbola Lattice-Point Bounds and Center-Distance Gap -/

/-- On the extremal family for $K \ge 2$ (where $a_2 = 2K + 1$, $b_2 = 2K - 1$,
$A = (2K + 1)(K + 1)(K - 1)$, $B = (2K - 1)K^2$, $N = A B$), the lattice-point bounds
$a_2 - 2 \le (4 B)^{1/3} < (4 A)^{1/3}$ and $b_2 < a_2 < 2^{2/3} N^{1/6} + 2$ hold. -/
theorem extremal_cube_root_and_sixth_root_bounds {K : ℕ} (hK : 2 ≤ K) :
    let a₂ : ℕ := 2 * K + 1
    let b₂ : ℕ := 2 * K - 1
    let A : ℕ := (2 * K + 1) * (K + 1) * (K - 1)
    let B : ℕ := (2 * K - 1) * K ^ 2
    let N : ℕ := A * B
    ((a₂ : ℝ) - 2 ≤ (4 * (B : ℝ)) ^ (1 / 3 : ℝ) ∧
        (4 * (B : ℝ)) ^ (1 / 3 : ℝ) < (4 * (A : ℝ)) ^ (1 / 3 : ℝ)) ∧
      ((b₂ : ℝ) < a₂ ∧ (a₂ : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) + 2) := by
  intro a₂ b₂ A B N
  have hK1 : 1 ≤ K := by omega
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hAr : (A : ℝ) = (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) * ((K : ℝ) - 1) := by
    have hz : (A : ℤ) = (2 * (K : ℤ) + 1) * ((K : ℤ) + 1) * ((K : ℤ) - 1) := by
      change (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℤ) = _
      zify [hK1]
    exact_mod_cast hz
  have hBr : (B : ℝ) = (2 * (K : ℝ) - 1) * (K : ℝ) ^ 2 := by
    have hz : (B : ℤ) = (2 * (K : ℤ) - 1) * (K : ℤ) ^ 2 := by
      change (((2 * K - 1) * K ^ 2 : ℕ) : ℤ) = _
      zify [show 1 ≤ 2 * K by omega]
    exact_mod_cast hz
  have hb₂r : (b₂ : ℝ) = 2 * (K : ℝ) - 1 := by
    have hz : (b₂ : ℤ) = 2 * (K : ℤ) - 1 := by
      change ((2 * K - 1 : ℕ) : ℤ) = _
      zify [show 1 ≤ 2 * K by omega]
    exact_mod_cast hz
  have ha₂r : (a₂ : ℝ) = 2 * (K : ℝ) + 1 := by
    change ((2 * K + 1 : ℕ) : ℝ) = _
    push_cast
    ring
  have hBA : (B : ℝ) < A := by rw [hAr, hBr]; nlinarith
  have hB_pos : (0 : ℝ) < B := by
    rw [hBr]
    have : (0 : ℝ) < 2 * (K : ℝ) - 1 := by linarith
    positivity
  have hCube : ((a₂ : ℝ) - 2) ^ (3 : ℝ) ≤ 4 * (B : ℝ) := by
    have h1 : ((a₂ : ℝ) - 2) ^ 3 ≤ 4 * (B : ℝ) := by
      rw [ha₂r, hBr]
      nlinarith [sq_nonneg ((K : ℝ) - 1)]
    simpa [Real.rpow_natCast] using h1
  have h13_pos : (0 : ℝ) < 1 / 3 := by norm_num
  have ha₂_sub_nonneg : (0 : ℝ) ≤ (a₂ : ℝ) - 2 := by rw [ha₂r]; linarith
  have hLeft : (a₂ : ℝ) - 2 ≤ (4 * (B : ℝ)) ^ (1 / 3 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hCube h13_pos.le
    rwa [← Real.rpow_mul ha₂_sub_nonneg, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have hMid : (4 * (B : ℝ)) ^ (1 / 3 : ℝ) < (4 * (A : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) h13_pos
  have hPow6 : ((a₂ : ℝ) - 2) ^ (6 : ℝ) < 16 * (N : ℝ) := by
    have h4B : ((a₂ : ℝ) - 2) ^ 3 < 4 * (B : ℝ) := by
      rw [ha₂r, hBr]
      nlinarith
    have hN_eq : (N : ℝ) = (A : ℝ) * B := by
      change ((A * B : ℕ) : ℝ) = _
      push_cast
      ring
    have hsq : (((a₂ : ℝ) - 2) ^ 3) ^ 2 < (4 * (B : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h4B (by positivity) (by norm_num)
    have hBA_sq : (4 * (B : ℝ)) ^ 2 < 16 * (N : ℝ) := by rw [hN_eq]; nlinarith
    have h6 : ((a₂ : ℝ) - 2) ^ 6 < 16 * (N : ℝ) := by linarith
    simpa [Real.rpow_natCast] using h6
  have h16_pos : (0 : ℝ) < 1 / 6 := by norm_num
  have hN_nonneg : (0 : ℝ) ≤ N := by positivity
  have hRpow6 : (a₂ : ℝ) - 2 < (16 * (N : ℝ)) ^ (1 / 6 : ℝ) := by
    have hr := Real.rpow_lt_rpow (by positivity) hPow6 h16_pos
    rwa [← Real.rpow_mul ha₂_sub_nonneg, show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
  have hRhs_id : (16 * (N : ℝ)) ^ (1 / 6 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, Real.mul_rpow (by positivity) hN_nonneg,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hLast : (a₂ : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) + 2 := by linarith
  exact ⟨⟨hLeft, hMid⟩, ⟨by rw [hb₂r, ha₂r]; linarith, hLast⟩⟩

/-- Cube-root and sixth-root lattice-point bounds $a_2 - 2 \le (4 B)^{1/3} < (4 A)^{1/3}$ and
$b_2 < a_2 < 2^{2/3} N^{1/6} + 2$ for any three close factorizations with $B \le \sqrt{N} \le A$
attaining $A = \frac{1}{4} a_2 (a_2 - 3)(a_2 + 1)$. -/
theorem IsThreeCloseFactorization.cube_root_and_sixth_root_bounds_of_eq {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A)
    (hEq : (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1)) :
    ((a₂ : ℝ) - 2 ≤ (4 * (B : ℝ)) ^ (1 / 3 : ℝ) ∧
        (4 * (B : ℝ)) ^ (1 / 3 : ℝ) < (4 * (A : ℝ)) ^ (1 / 3 : ℝ)) ∧
      ((b₂ : ℝ) < a₂ ∧ (a₂ : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) + 2) := by
  obtain ⟨ha₂3, hOdd, h4A, h4B, _, _, hb₂_eq⟩ := (h.A_eq_quarter_iff_nat hB hA).1 hEq
  rcases hOdd with ⟨K, rfl⟩
  have hK : 2 ≤ K := by omega
  have hExt := extremal_cube_root_and_sixth_root_bounds hK
  have hA_eq : A = (2 * K + 1) * (K + 1) * (K - 1) := by
    have h4 : 4 * A = 4 * ((2 * K + 1) * (K + 1) * (K - 1)) := by
      rw [h4A, show 2 * K + 1 + 1 = 2 * (K + 1) by omega,
        show 2 * K + 1 - 3 = 2 * (K - 1) by omega]
      ring
    omega
  have hB_eq : B = (2 * K - 1) * K ^ 2 := by
    have h4 : 4 * B = 4 * ((2 * K - 1) * K ^ 2) := by
      rw [h4B, show 2 * K + 1 - 2 = 2 * K - 1 by omega,
        show 2 * K + 1 - 1 = 2 * K by omega]
      ring
    omega
  have hN_eq : N = ((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2) := by
    have := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.2.1
    rw [this, hA_eq, hB_eq]
  have hb₂_eq' : b₂ = 2 * K - 1 := by omega
  simpa [hA_eq, hB_eq, hN_eq, hb₂_eq'] using hExt

/-- Infinitely many positive integers $N$ admit three close factorizations satisfying the
lattice-point bounds $a_2 - 2 \le (4 B)^{1/3} < (4 A)^{1/3}$ and
$b_2 < a_2 < 2^{2/3} N^{1/6} + 2$. -/
theorem infinite_isThreeCloseFactorization_sixth_root_bounds :
    {N : ℕ | ∃ A B a₁ a₂ b₁ b₂ : ℕ,
      IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂ ∧
        ((a₂ : ℝ) - 2 ≤ (4 * (B : ℝ)) ^ (1 / 3 : ℝ) ∧
          (4 * (B : ℝ)) ^ (1 / 3 : ℝ) < (4 * (A : ℝ)) ^ (1 / 3 : ℝ)) ∧
        ((b₂ : ℝ) < a₂ ∧
          (a₂ : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) + 2)}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  let K : ℕ := M + 2
  have hK : 2 ≤ K := by omega
  obtain ⟨hcf, _, _, _⟩ := isThreeCloseFactorization_extremal hK
  have hLat := extremal_cube_root_and_sixth_root_bounds hK
  let A : ℕ := (2 * K + 1) * (K + 1) * (K - 1)
  let B : ℕ := (2 * K - 1) * K ^ 2
  let N : ℕ := A * B
  have hA_ge : K ≤ A := by
    have hK1 : 1 ≤ K - 1 := by omega
    have h1 : K + 1 ≤ (2 * K + 1) * (K + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : (2 * K + 1) * (K + 1) ≤ A := Nat.le_mul_of_pos_right _ hK1
    omega
  have hB_pos : 1 ≤ B := by
    have : 1 ≤ 2 * K - 1 := by omega
    have : 1 ≤ K ^ 2 := by nlinarith
    exact Nat.mul_pos ‹_› ‹_›
  have hN_gt : M < N := by
    have : A ≤ A * B := Nat.le_mul_of_pos_right A hB_pos
    omega
  exact ⟨N, ⟨A, B, K + 1, 2 * K + 1, K, 2 * K - 1, hcf, hLat⟩, hN_gt⟩

/-- On the extremal family for $K \ge 4$ (equivalently $a_2 = 2K + 1 > 8$),
$A - B = \frac{a_2^2 - 4 a_2 + 1}{2} > \frac{a_2^2}{4} > \frac{N^{1/3}}{2}$, and therefore
either $A - \sqrt{N} > \frac{N^{1/3}}{4}$ or $\sqrt{N} - B > \frac{N^{1/3}}{4}$. -/
theorem extremal_sub_eq_and_lt {K : ℕ} (hK : 4 ≤ K) :
    let a₂ : ℕ := 2 * K + 1
    let A : ℕ := (2 * K + 1) * (K + 1) * (K - 1)
    let B : ℕ := (2 * K - 1) * K ^ 2
    let N : ℕ := A * B
    (A : ℝ) - B = ((a₂ : ℝ) ^ 2 - 4 * a₂ + 1) / 2 ∧
      (a₂ : ℝ) ^ 2 / 4 < (A : ℝ) - B ∧
      (N : ℝ) ^ (1 / 3 : ℝ) / 2 < (a₂ : ℝ) ^ 2 / 4 ∧
      ((N : ℝ) ^ (1 / 3 : ℝ) / 4 < (A : ℝ) - Real.sqrt N ∨
        (N : ℝ) ^ (1 / 3 : ℝ) / 4 < Real.sqrt N - B) := by
  intro a₂ A B N
  have hK1 : 1 ≤ K := by omega
  have hKr : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have ha₂r : (a₂ : ℝ) = 2 * (K : ℝ) + 1 := by
    change ((2 * K + 1 : ℕ) : ℝ) = _
    push_cast
    ring
  have hAr : (A : ℝ) = (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) * ((K : ℝ) - 1) := by
    have hz : (A : ℤ) = (2 * (K : ℤ) + 1) * ((K : ℤ) + 1) * ((K : ℤ) - 1) := by
      change (((2 * K + 1) * (K + 1) * (K - 1) : ℕ) : ℤ) = _
      zify [hK1]
    exact_mod_cast hz
  have hBr : (B : ℝ) = (2 * (K : ℝ) - 1) * (K : ℝ) ^ 2 := by
    have hz : (B : ℤ) = (2 * (K : ℤ) - 1) * (K : ℤ) ^ 2 := by
      change (((2 * K - 1) * K ^ 2 : ℕ) : ℤ) = _
      zify [show 1 ≤ 2 * K by omega]
    exact_mod_cast hz
  have hSub : (A : ℝ) - B = ((a₂ : ℝ) ^ 2 - 4 * a₂ + 1) / 2 := by
    rw [hAr, hBr, ha₂r]
    ring
  have hGap1 : (a₂ : ℝ) ^ 2 / 4 < (A : ℝ) - B := by
    rw [hSub, ha₂r]
    nlinarith
  have hN_eq : (N : ℝ) = (A : ℝ) * B := by
    change ((A * B : ℕ) : ℝ) = _
    push_cast
    ring
  have h8N : 8 * (N : ℝ) < (a₂ : ℝ) ^ 6 := by
    have h16N : 16 * (N : ℝ) = (a₂ : ℝ) * ((a₂ : ℝ) + 1) * ((a₂ : ℝ) - 3) *
        ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) ^ 2 := by
      rw [hN_eq, hAr, hBr, ha₂r]
      ring
    have ha₂9 : (9 : ℝ) ≤ a₂ := by rw [ha₂r]; linarith
    have hp1 : 0 < (a₂ : ℝ) * ((a₂ : ℝ) - 1) := by nlinarith
    have hp2 : 0 < ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) := by nlinarith
    have hp3 : 0 < ((a₂ : ℝ) - 3) * ((a₂ : ℝ) + 1) := by nlinarith
    have hlt1 : (a₂ : ℝ) * ((a₂ : ℝ) - 1) < (a₂ : ℝ) ^ 2 := by nlinarith
    have hlt2 : ((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1) < (a₂ : ℝ) ^ 2 := by nlinarith
    have hlt3 : ((a₂ : ℝ) - 3) * ((a₂ : ℝ) + 1) < (a₂ : ℝ) ^ 2 := by nlinarith
    have hprod : 16 * (N : ℝ) < (a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 := by
      have h12 : (a₂ : ℝ) * ((a₂ : ℝ) - 1) * (((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1)) <
          (a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 := by
        calc
          (a₂ : ℝ) * ((a₂ : ℝ) - 1) * (((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1))
              < (a₂ : ℝ) ^ 2 * (((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1)) :=
            mul_lt_mul_of_pos_right hlt1 hp2
          _ < (a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2 := by
            gcongr
      have h123 : ((a₂ : ℝ) * ((a₂ : ℝ) - 1) * (((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1))) *
          (((a₂ : ℝ) - 3) * ((a₂ : ℝ) + 1)) <
          ((a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * (a₂ : ℝ) ^ 2 := by
        calc
          ((a₂ : ℝ) * ((a₂ : ℝ) - 1) * (((a₂ : ℝ) - 2) * ((a₂ : ℝ) - 1))) *
              (((a₂ : ℝ) - 3) * ((a₂ : ℝ) + 1))
              < ((a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * (((a₂ : ℝ) - 3) * ((a₂ : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right h12 hp3
          _ < ((a₂ : ℝ) ^ 2 * (a₂ : ℝ) ^ 2) * (a₂ : ℝ) ^ 2 := by
            gcongr
      linarith
    linarith
  have hPow3 : (N : ℝ) < ((a₂ : ℝ) ^ 2 / 2) ^ (3 : ℝ) := by
    have : (N : ℝ) < ((a₂ : ℝ) ^ 2 / 2) ^ 3 := by linarith
    simpa [Real.rpow_natCast] using this
  have hGap2 : (N : ℝ) ^ (1 / 3 : ℝ) / 2 < (a₂ : ℝ) ^ 2 / 4 := by
    have h13_pos : (0 : ℝ) < 1 / 3 := by norm_num
    have hN_nonneg : (0 : ℝ) ≤ N := by positivity
    have hr := Real.rpow_lt_rpow hN_nonneg hPow3 h13_pos
    have ha2sq_nonneg : (0 : ℝ) ≤ (a₂ : ℝ) ^ 2 / 2 := by positivity
    rw [← Real.rpow_mul ha2sq_nonneg, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hr
    linarith
  have hOr : (N : ℝ) ^ (1 / 3 : ℝ) / 4 < (A : ℝ) - Real.sqrt N ∨
      (N : ℝ) ^ (1 / 3 : ℝ) / 4 < Real.sqrt N - B := by
    by_contra hnot
    push Not at hnot
    linarith
  exact ⟨hSub, hGap1, hGap2, hOr⟩

/-- Center-distance gap for any equality-attaining three close factorization with
$B \le \sqrt{N} \le A$ and $8 < a_2$. -/
theorem IsThreeCloseFactorization.extremal_center_gap {N A B a₁ a₂ b₁ b₂ : ℕ}
    (h : IsThreeCloseFactorization N A B a₁ a₂ b₁ b₂)
    (hB : (B : ℝ) ≤ Real.sqrt N) (hA : Real.sqrt N ≤ A)
    (hEq : (A : ℝ) = (1 / 4 : ℝ) * a₂ * ((a₂ : ℝ) - 3) * (a₂ + 1)) (ha₂ : 8 < a₂) :
    (A : ℝ) - B = ((a₂ : ℝ) ^ 2 - 4 * a₂ + 1) / 2 ∧
      (a₂ : ℝ) ^ 2 / 4 < (A : ℝ) - B ∧
      (N : ℝ) ^ (1 / 3 : ℝ) / 2 < (a₂ : ℝ) ^ 2 / 4 ∧
      ((N : ℝ) ^ (1 / 3 : ℝ) / 4 < (A : ℝ) - Real.sqrt N ∨
        (N : ℝ) ^ (1 / 3 : ℝ) / 4 < Real.sqrt N - B) := by
  obtain ⟨_, hOdd, h4A, h4B, _, _, _⟩ := (h.A_eq_quarter_iff_nat hB hA).1 hEq
  rcases hOdd with ⟨K, rfl⟩
  have hK : 4 ≤ K := by omega
  have hGap := extremal_sub_eq_and_lt hK
  have hA_eq : A = (2 * K + 1) * (K + 1) * (K - 1) := by
    have h4 : 4 * A = 4 * ((2 * K + 1) * (K + 1) * (K - 1)) := by
      rw [h4A, show 2 * K + 1 + 1 = 2 * (K + 1) by omega,
        show 2 * K + 1 - 3 = 2 * (K - 1) by omega]
      ring
    omega
  have hB_eq : B = (2 * K - 1) * K ^ 2 := by
    have h4 : 4 * B = 4 * ((2 * K - 1) * K ^ 2) := by
      rw [h4B, show 2 * K + 1 - 2 = 2 * K - 1 by omega,
        show 2 * K + 1 - 1 = 2 * K by omega]
      ring
    omega
  have hN_eq : N = ((2 * K + 1) * (K + 1) * (K - 1)) * ((2 * K - 1) * K ^ 2) := by
    have := (isThreeCloseFactorization_iff.1 h).2.2.2.2.2.2.2.1
    rw [this, hA_eq, hB_eq]
  simpa [hA_eq, hB_eq, hN_eq] using hGap

end Papers.arxiv_2507_07094
