module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "An iterative approach
   toward hypergeometric accelerations", arXiv:2505.14392, https://arxiv.org/abs/2505.14392.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Pochhammer Symbols and Iterative Wilf–Zeilberger Acceleration Framework

This module formalizes in Lean with standard axioms the foundational definitions, rising-factorial
and shifted Gamma-quotient identities, Ramanujan-type series predicates, general Wilf–Zeilberger
(WZ) iteration operators, and explicit hypergeometric input kernels from John M. Campbell,
*An iterative approach toward hypergeometric accelerations* (`arXiv:2505.14392v1`).

## Main declarations

* `Papers.arxiv_2505_14392.pochhammer`, `Papers.arxiv_2505_14392.hyperPochhammer`,
  `Papers.arxiv_2505_14392.shiftedPochhammer`: rising factorials `(x)_n`, Chu-style multiparameter
  rising-factorial quotients, and real-shifted Pochhammer symbols `(x)_α = Γ(x + α) / Γ(x)`,
  together with the unconditional pole-safe reciprocal Gamma step
  `(Γ(y + 1))⁻¹ * y = (Γ(y))⁻¹`.
* `Papers.arxiv_2505_14392.ramanujanTypeTerm`,
  `Papers.arxiv_2505_14392.IsIrreducibleRamanujanParams`: general summand and irreducibility
  condition (`bᵢ - aⱼ ∉ ℤ`) for series of Ramanujan type, instantiated on Ramanujan's parameters
  `(1/4, 1/2, 3/4; 1, 1, 1)`.
* `Papers.arxiv_2505_14392.inputSum`, `Papers.arxiv_2505_14392.wzG1`–`wzG6`,
  `Papers.arxiv_2505_14392.wzG3Bar`–`wzG6Bar`: bivariate input series `\mathfrak{f}(n, a)` and
  rational WZ recursion coefficients for iteration patterns `(1, 1)` and `(1, 2)`, accompanied by
  finite `m`-step telescoping and infinite-series convergence theorems (`iterated_recurrence_eq`,
  `tendsto_iterated_recurrence`, `hasSum_iterated_recurrence`).
* `Papers.arxiv_2505_14392.thm1Input`–`sec5Input6`: all fifteen hypergeometric input families and
  explicit Zeilberger rational certificates studied across the paper.

## Source correspondence

* Section 1–2 (`IterativeV227.tex`, lines 69–146): `pochhammer`, `hyperPochhammer`,
  `ramanujanTypeTerm`, `IsIrreducibleRamanujanParams`.
* Section 3 (`IterativeV227.tex`, lines 745–855, 1500–1528): `inputSum`, `wzG1`–`wzG6`,
  `wzG3Bar`–`wzG6Bar`, `wz_tsum_telescope`, `iterated_recurrence_eq`,
  `tendsto_iterated_recurrence`, `hasSum_iterated_recurrence`.
* Sections 4–5 (`IterativeV227.tex`, lines 1034–2508): `thm1Input`–`thm1P4`, `rem2Input`,
  `thm2Input`–`thm2P4`, `thm3Input`–`thm3P4`, `thm4Input`, `unary1Input`–`unary1P2`, `unary2Input`,
  `ternaryInput`, `sec5Input1`–`sec5Input6`.

## Formalization Notes note

In Section 3.1 (`IterativeV227.tex`, line 804), the secondary WZ certificate relation is printed as
`F(n, k, a) = \mathcal{R}(n, k, a) \mathcal{G}(n, k, a)` rather than
`\mathcal{G}(n, k, a) = \mathcal{R}(n, k, a) F(n, k, a)` (matching `G = R F` on line 753 and
`\mathcal{H} = \mathcal{S} \mathcal{F}` on line 787). All explicit secondary certificates
(`thm1Rcal`, `thm2Rcal`, `thm3Rcal`) satisfy the difference equation under
`\mathcal{G} = \mathcal{R} F`; the concrete discrepancy witness is proved in `MainTheorems.lean`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2505_14392

/-! ### Rising factorials and multiparameter Pochhammer quotients -/

/-- Rising factorial (Pochhammer symbol) `(x)_n = x (x + 1) ⋯ (x + n - 1)` on `ℝ`. -/
noncomputable def pochhammer (x : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval x

/-- Unfolding identity for `pochhammer`. -/
theorem pochhammer_def (x : ℝ) (n : ℕ) :
    pochhammer x n = (ascPochhammer ℝ n).eval x := by rfl

/-- Base value `(x)_0 = 1` of the rising factorial. -/
@[simp, grind =]
theorem pochhammer_zero (x : ℝ) : pochhammer x 0 = 1 := by
  simp [pochhammer]

/-- Unit-order identity `(x)_1 = x` for the rising factorial. -/
@[simp, grind =]
theorem pochhammer_one (x : ℝ) : pochhammer x 1 = x := by
  simp [pochhammer]

/-- Right step identity `(x)_{n + 1} = (x)_n (x + n)`. -/
theorem pochhammer_succ_right (x : ℝ) (n : ℕ) :
    pochhammer x (n + 1) = pochhammer x n * (x + n) := by
  simp [pochhammer, ascPochhammer_succ_right]

/-- Left step identity `(x)_{n + 1} = x (x + 1)_n`. -/
theorem pochhammer_succ_left (x : ℝ) (n : ℕ) :
    pochhammer x (n + 1) = x * pochhammer (x + 1) n := by
  rw [pochhammer, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  rfl

/-- Product expansion `(x)_n = ∏_{k < n} (x + k)` over `Finset.range n`. -/
theorem pochhammer_eq_prod_range (x : ℝ) (n : ℕ) :
    pochhammer x n = ∏ k ∈ Finset.range n, (x + k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pochhammer_succ_right, Finset.prod_range_succ, ih]

/-- Specialization `(1)_n = n!` of the rising factorial at `1`. -/
@[simp, grind =]
theorem pochhammer_one_eq_factorial (n : ℕ) :
    pochhammer 1 n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pochhammer_succ_right, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- Addition formula `(x)_{m + n} = (x)_m (x + m)_n` for rising factorials. -/
theorem pochhammer_add (x : ℝ) (m n : ℕ) :
    pochhammer x (m + n) = pochhammer x m * pochhammer (x + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, pochhammer_succ_right, ih, pochhammer_succ_right, Nat.cast_add]
    ring

/-- Gamma-quotient representation `(x)_n = Γ(x + n) / Γ(x)` away from nonpositive integer poles. -/
theorem pochhammer_eq_Gamma_div_Gamma (x : ℝ) (n : ℕ) (hx : ∀ k : ℕ, x ≠ -k) :
    pochhammer x n = Real.Gamma (x + n) / Real.Gamma x :=
  (Real.Gamma_add_nat_div_Gamma_eq x hx).symm

/-- Non-vanishing of `(x)_n` when `x + k ≠ 0` for all `k < n`. -/
theorem pochhammer_ne_zero {x : ℝ} {n : ℕ} (hx : ∀ k < n, x + k ≠ 0) :
    pochhammer x n ≠ 0 := by
  rw [pochhammer_eq_prod_range]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hx k (Finset.mem_range.mp hk)

/-- Strict positivity of `(x)_n` for positive `x`. -/
theorem pochhammer_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 < pochhammer x n := by
  rw [pochhammer_eq_prod_range]
  exact Finset.prod_pos fun k _ ↦ by positivity

/-- Multiparameter rising-factorial quotient `(∏_{α ∈ upper} (α)_n) / (∏_{A ∈ lower} (A)_n)`. -/
noncomputable def hyperPochhammer (upper lower : List ℝ) (n : ℕ) : ℝ :=
  (upper.map (pochhammer · n)).prod / (lower.map (pochhammer · n)).prod

/-- Unfolding identity for `hyperPochhammer`. -/
theorem hyperPochhammer_def (upper lower : List ℝ) (n : ℕ) :
    hyperPochhammer upper lower n =
      (upper.map (pochhammer · n)).prod / (lower.map (pochhammer · n)).prod := by rfl

private theorem list_map_pochhammer_succ_prod (l : List ℝ) (n : ℕ) :
    (l.map (pochhammer · (n + 1))).prod =
      (l.map (pochhammer · n)).prod * (l.map (· + (n : ℝ))).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pochhammer_succ_right, ih]
    ring

/-- Unconditional base identity `hyperPochhammer upper lower 0 = 1`. -/
@[simp, grind =]
theorem hyperPochhammer_zero (upper lower : List ℝ) :
    hyperPochhammer upper lower 0 = 1 := by
  simp [hyperPochhammer]

/-- Step identity relating `hyperPochhammer` at `n + 1` to `hyperPochhammer` at `n`. -/
theorem hyperPochhammer_succ (upper lower : List ℝ) (n : ℕ) :
    hyperPochhammer upper lower (n + 1) =
      hyperPochhammer upper lower n *
        ((upper.map (· + (n : ℝ))).prod / (lower.map (· + (n : ℝ))).prod) := by
  simp only [hyperPochhammer, list_map_pochhammer_succ_prod, mul_div_mul_comm]

/-- Empty-parameter evaluation of `hyperPochhammer`. -/
@[simp, grind =]
theorem hyperPochhammer_nil_nil (n : ℕ) : hyperPochhammer [] [] n = 1 := by
  simp [hyperPochhammer]

/-- Peeling an upper parameter from `hyperPochhammer`. -/
@[simp, grind =]
theorem hyperPochhammer_cons_left (a : ℝ) (upper lower : List ℝ) (n : ℕ) :
    hyperPochhammer (a :: upper) lower n = pochhammer a n * hyperPochhammer upper lower n := by
  simp [hyperPochhammer, mul_div_assoc]

/-- Peeling a lower parameter from `hyperPochhammer`. -/
@[simp, grind =]
theorem hyperPochhammer_cons_right (b : ℝ) (upper lower : List ℝ) (n : ℕ) :
    hyperPochhammer upper (b :: lower) n = hyperPochhammer upper lower n / pochhammer b n := by
  simp [hyperPochhammer, div_div, mul_comm]

/-! ### Real-shifted Pochhammer symbols and reciprocal Gamma steps -/

/-- Real-shifted Pochhammer symbol `(x)_α = Γ(x + α) / Γ(x)`. -/
noncomputable def shiftedPochhammer (x α : ℝ) : ℝ :=
  Real.Gamma (x + α) / Real.Gamma x

/-- Unfolding identity for `shiftedPochhammer`. -/
theorem shiftedPochhammer_def (x α : ℝ) :
    shiftedPochhammer x α = Real.Gamma (x + α) / Real.Gamma x := by rfl

/-- Agreement of `shiftedPochhammer x n` with `pochhammer x n` away from nonpositive integers. -/
theorem shiftedPochhammer_natCast (x : ℝ) (n : ℕ) (hx : ∀ k : ℕ, x ≠ -k) :
    shiftedPochhammer x n = pochhammer x n :=
  Real.Gamma_add_nat_div_Gamma_eq x hx

/-- Evaluation `shiftedPochhammer x 0 = 1` when `Γ(x) ≠ 0`. -/
theorem shiftedPochhammer_zero {x : ℝ} (hx : Real.Gamma x ≠ 0) :
    shiftedPochhammer x 0 = 1 := by
  simp [shiftedPochhammer, hx]

/-- Right shift identity `(x)_{α + 1} = (x + α) (x)_α` when `x + α ≠ 0`. -/
theorem shiftedPochhammer_add_one_right {x α : ℝ} (h : x + α ≠ 0) :
    shiftedPochhammer x (α + 1) = (x + α) * shiftedPochhammer x α := by
  rw [shiftedPochhammer, shiftedPochhammer, ← add_assoc, Real.Gamma_add_one h, mul_div_assoc]

/-- Left shift identity `(x + 1)_α = ((x + α) / x) (x)_α` when `x ≠ 0` and `x + α ≠ 0`. -/
theorem shiftedPochhammer_add_one_left {x α : ℝ} (hx : x ≠ 0) (hxα : x + α ≠ 0) :
    shiftedPochhammer (x + 1) α = ((x + α) / x) * shiftedPochhammer x α := by
  rw [shiftedPochhammer, shiftedPochhammer, show x + 1 + α = (x + α) + 1 by ring,
    Real.Gamma_add_one hxα, Real.Gamma_add_one hx]
  ring

/-- Reciprocal formula `((x)_α)⁻¹ = Γ(x) (Γ(x + α))⁻¹`. -/
theorem inv_shiftedPochhammer_eq (x α : ℝ) :
    (shiftedPochhammer x α)⁻¹ = Real.Gamma x * (Real.Gamma (x + α))⁻¹ := by
  rw [shiftedPochhammer, inv_div, div_eq_mul_inv]

/-- Unconditional pole-safe reciprocal Gamma step `(Γ(y + 1))⁻¹ * y = (Γ(y))⁻¹` for all `y : ℝ`,
valid at `y = 0`, at all negative integer poles `y = -(m + 1)`, and away from `-ℕ`. -/
theorem inv_Gamma_add_one_mul (y : ℝ) :
    (Real.Gamma (y + 1))⁻¹ * y = (Real.Gamma y)⁻¹ := by
  by_cases hneg : ∃ m : ℕ, y = -m
  · rcases hneg with ⟨m, rfl⟩
    rcases m with _ | k
    · simp
    · have hy1 : (-(↑(k + 1) : ℝ)) + 1 = -(k : ℝ) := by push_cast; ring
      rw [hy1, Real.Gamma_neg_nat_eq_zero k, Real.Gamma_neg_nat_eq_zero (k + 1)]
      simp
  · push Not at hneg
    have hy0 : y ≠ 0 := by simpa using hneg 0
    have hΓy : Real.Gamma y ≠ 0 := Real.Gamma_ne_zero hneg
    rw [Real.Gamma_add_one hy0]
    field_simp

private theorem mul_inv_Gamma_add_one (y : ℝ) :
    y * (Real.Gamma (y + 1))⁻¹ = (Real.Gamma y)⁻¹ := by
  rw [mul_comm, inv_Gamma_add_one_mul]

/-- Unconditional `n`-fold reciprocal Gamma identity `(Γ(y))⁻¹ = (y)_n (Γ(y + n))⁻¹`. -/
theorem inv_Gamma_eq_pochhammer_mul_inv_Gamma_add (y : ℝ) (n : ℕ) :
    (Real.Gamma y)⁻¹ = pochhammer y n * (Real.Gamma (y + n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, pochhammer_succ_right, Nat.cast_succ, ← add_assoc, ← mul_inv_Gamma_add_one (y + n)]
    ring

/-! ### Series of Ramanujan type -/

/-- General `n`-th summand `z^n ((a₁)_n (a₂)_n (a₃)_n / ((b₁)_n (b₂)_n (b₃)_n)) (c₁ n + c₂)` of a
series of Ramanujan type. -/
noncomputable def ramanujanTypeTerm (z a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ : ℝ) (n : ℕ) : ℝ :=
  z ^ n * hyperPochhammer [a₁, a₂, a₃] [b₁, b₂, b₃] n * (c₁ * n + c₂)

/-- Unfolding identity for `ramanujanTypeTerm`. -/
theorem ramanujanTypeTerm_def (z a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ : ℝ) (n : ℕ) :
    ramanujanTypeTerm z a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ n =
      z ^ n * hyperPochhammer [a₁, a₂, a₃] [b₁, b₂, b₃] n * (c₁ * n + c₂) := by rfl

/-- Initial term `ramanujanTypeTerm ... 0 = c₂`. -/
@[simp, grind =]
theorem ramanujanTypeTerm_zero (z a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ : ℝ) :
    ramanujanTypeTerm z a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ 0 = c₂ := by
  simp [ramanujanTypeTerm]

/-- Irreducibility condition for parameters `(a₁, a₂, a₃; b₁, b₂, b₃)` of a Ramanujan-type series:
no difference `bᵢ - aⱼ` between a lower and an upper Pochhammer argument is an integer. -/
def IsIrreducibleRamanujanParams (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) : Prop :=
  ∀ a ∈ [a₁, a₂, a₃], ∀ b ∈ [b₁, b₂, b₃], ∀ m : ℤ, b - a ≠ m

/-- Unfolding identity for `IsIrreducibleRamanujanParams`. -/
theorem IsIrreducibleRamanujanParams_def (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    IsIrreducibleRamanujanParams a₁ a₂ a₃ b₁ b₂ b₃ =
      (∀ a ∈ [a₁, a₂, a₃], ∀ b ∈ [b₁, b₂, b₃], ∀ m : ℤ, b - a ≠ m) := by rfl

/-- Explicit pairwise-difference characterization of `IsIrreducibleRamanujanParams`. -/
theorem isIrreducibleRamanujanParams_iff (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    IsIrreducibleRamanujanParams a₁ a₂ a₃ b₁ b₂ b₃ ↔
      ∀ m : ℤ,
        b₁ - a₁ ≠ m ∧ b₂ - a₁ ≠ m ∧ b₃ - a₁ ≠ m ∧
        b₁ - a₂ ≠ m ∧ b₂ - a₂ ≠ m ∧ b₃ - a₂ ≠ m ∧
        b₁ - a₃ ≠ m ∧ b₂ - a₃ ≠ m ∧ b₃ - a₃ ≠ m := by
  simp only [IsIrreducibleRamanujanParams, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  aesop

/-- Non-vacuity witness: Ramanujan's classical parameter tuple `(1/4, 1/2, 3/4; 1, 1, 1)` satisfies
`IsIrreducibleRamanujanParams`. -/
theorem isIrreducibleRamanujanParams_ramanujan :
    IsIrreducibleRamanujanParams (1 / 4) (1 / 2) (3 / 4) 1 1 1 := by
  rw [isIrreducibleRamanujanParams_iff]
  intro m
  have h1 : (1 : ℝ) - 1 / 4 ≠ m := by
    intro h
    have h4 : ((4 * m : ℤ) : ℝ) = (3 : ℤ) := by push_cast; linarith
    have h4' : 4 * m = 3 := Int.cast_injective h4
    omega
  have h2 : (1 : ℝ) - 1 / 2 ≠ m := by
    intro h
    have h4 : ((2 * m : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h4' : 2 * m = 1 := Int.cast_injective h4
    omega
  have h3 : (1 : ℝ) - 3 / 4 ≠ m := by
    intro h
    have h4 : ((4 * m : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h4' : 4 * m = 1 := Int.cast_injective h4
    omega
  exact ⟨h1, h1, h1, h2, h2, h2, h3, h3, h3⟩

/-! ### General Wilf–Zeilberger iteration framework -/

/-- Bivariate hypergeometric input series `\mathfrak{f}(n, a) = ∑'_{k : ℕ} F(n, k, a)`. -/
noncomputable def inputSum (F : ℝ → ℕ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  ∑' k : ℕ, F n k a

/-- Unfolding identity for `inputSum`. -/
theorem inputSum_def (F : ℝ → ℕ → ℝ → ℝ) (n a : ℝ) :
    inputSum F n a = ∑' k : ℕ, F n k a := by rfl

/-- Unary hypergeometric input series `\mathfrak{f}(n) = ∑'_{k : ℕ} F(n, k)`. -/
noncomputable def unaryInputSum (F : ℝ → ℕ → ℝ) (n : ℝ) : ℝ :=
  ∑' k : ℕ, F n k

/-- Unfolding identity for `unaryInputSum`. -/
theorem unaryInputSum_def (F : ℝ → ℕ → ℝ) (n : ℝ) :
    unaryInputSum F n = ∑' k : ℕ, F n k := by rfl

/-- Ternary hypergeometric input series `\mathfrak{f}(n, a, b) = ∑'_{k : ℕ} F(n, k, a, b)`. -/
noncomputable def ternaryInputSum (F : ℝ → ℕ → ℝ → ℝ → ℝ) (n a b : ℝ) : ℝ :=
  ∑' k : ℕ, F n k a b

/-- Unfolding identity for `ternaryInputSum`. -/
theorem ternaryInputSum_def (F : ℝ → ℕ → ℝ → ℝ → ℝ) (n a b : ℝ) :
    ternaryInputSum F n a b = ∑' k : ℕ, F n k a b := by rfl

/-- Inhomogeneous term `g₁(n, a) = -G(n, 0, a) / p₂(n, a)` of the primary `n`-shift WZ equation. -/
noncomputable def wzG1 (p₂ G₀ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  -G₀ n a / p₂ n a

/-- Homogeneous coefficient `g₂(n, a) = -p₁(n, a) / p₂(n, a)` of the primary `n`-shift WZ
equation. -/
noncomputable def wzG2 (p₁ p₂ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  -p₁ n a / p₂ n a

/-- Inhomogeneous term `g₃(n, a) = -\mathcal{G}(n, 0, a) / p₄(n, a)` of the secondary `a`-shift WZ
equation. -/
noncomputable def wzG3 (p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  -Gcal₀ n a / p₄ n a

/-- Homogeneous coefficient `g₄(n, a) = -p₃(n, a) / p₄(n, a)` of the secondary `a`-shift WZ
equation. -/
noncomputable def wzG4 (p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  -p₃ n a / p₄ n a

/-- Combined inhomogeneous term `g₅(n, a) = g₁(n, a) + g₂(n, a) g₃(n + 1, a)` for iteration pattern
`(1, 1)`. -/
noncomputable def wzG5 (p₁ p₂ G₀ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG1 p₂ G₀ n a + wzG2 p₁ p₂ n a * wzG3 p₄ Gcal₀ (n + 1) a

/-- Combined homogeneous coefficient `g₆(n, a) = g₂(n, a) g₄(n + 1, a)` for iteration pattern
`(1, 1)`. -/
noncomputable def wzG6 (p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG2 p₁ p₂ n a * wzG4 p₃ p₄ (n + 1) a

/-- Unfolding identity for `wzG1`. -/
theorem wzG1_def (p₂ G₀ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG1 p₂ G₀ n a = -G₀ n a / p₂ n a := by rfl

/-- Unfolding identity for `wzG2`. -/
theorem wzG2_def (p₁ p₂ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG2 p₁ p₂ n a = -p₁ n a / p₂ n a := by rfl

/-- Unfolding identity for `wzG3`. -/
theorem wzG3_def (p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG3 p₄ Gcal₀ n a = -Gcal₀ n a / p₄ n a := by rfl

/-- Unfolding identity for `wzG4`. -/
theorem wzG4_def (p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG4 p₃ p₄ n a = -p₃ n a / p₄ n a := by rfl

/-- Unfolding identity for `wzG5`. -/
theorem wzG5_def (p₁ p₂ G₀ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG5 p₁ p₂ G₀ p₄ Gcal₀ n a =
      wzG1 p₂ G₀ n a + wzG2 p₁ p₂ n a * wzG3 p₄ Gcal₀ (n + 1) a := by rfl

/-- Unfolding identity for `wzG6`. -/
theorem wzG6_def (p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG6 p₁ p₂ p₃ p₄ n a = wzG2 p₁ p₂ n a * wzG4 p₃ p₄ (n + 1) a := by rfl

/-- Doubled `a`-shift inhomogeneous term `\overline{g₃}(n, a) = g₃(n, a) + g₄(n, a) g₃(n, a + 1)`
for iteration pattern `(1, 2)`. -/
noncomputable def wzG3Bar (p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG3 p₄ Gcal₀ n a + wzG4 p₃ p₄ n a * wzG3 p₄ Gcal₀ n (a + 1)

/-- Doubled `a`-shift homogeneous coefficient `\overline{g₄}(n, a) = g₄(n, a) g₄(n, a + 1)` for
iteration pattern `(1, 2)`. -/
noncomputable def wzG4Bar (p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG4 p₃ p₄ n a * wzG4 p₃ p₄ n (a + 1)

/-- Combined inhomogeneous term `\overline{g₅}(n, a) = g₁(n, a) + g₂(n, a) \overline{g₃}(n + 1, a)`
for iteration pattern `(1, 2)`. -/
noncomputable def wzG5Bar (p₁ p₂ G₀ p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG1 p₂ G₀ n a + wzG2 p₁ p₂ n a * wzG3Bar p₃ p₄ Gcal₀ (n + 1) a

/-- Combined homogeneous coefficient `\overline{g₆}(n, a) = g₂(n, a) \overline{g₄}(n + 1, a)` for
iteration pattern `(1, 2)`. -/
noncomputable def wzG6Bar (p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) : ℝ :=
  wzG2 p₁ p₂ n a * wzG4Bar p₃ p₄ (n + 1) a

/-- Unfolding identity for `wzG3Bar`. -/
theorem wzG3Bar_def (p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG3Bar p₃ p₄ Gcal₀ n a =
      wzG3 p₄ Gcal₀ n a + wzG4 p₃ p₄ n a * wzG3 p₄ Gcal₀ n (a + 1) := by rfl

/-- Unfolding identity for `wzG4Bar`. -/
theorem wzG4Bar_def (p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG4Bar p₃ p₄ n a = wzG4 p₃ p₄ n a * wzG4 p₃ p₄ n (a + 1) := by rfl

/-- Unfolding identity for `wzG5Bar`. -/
theorem wzG5Bar_def (p₁ p₂ G₀ p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG5Bar p₁ p₂ G₀ p₃ p₄ Gcal₀ n a =
      wzG1 p₂ G₀ n a + wzG2 p₁ p₂ n a * wzG3Bar p₃ p₄ Gcal₀ (n + 1) a := by rfl

/-- Unfolding identity for `wzG6Bar`. -/
theorem wzG6Bar_def (p₁ p₂ p₃ p₄ : ℝ → ℝ → ℝ) (n a : ℝ) :
    wzG6Bar p₁ p₂ p₃ p₄ n a = wzG2 p₁ p₂ n a * wzG4Bar p₃ p₄ (n + 1) a := by rfl

/-- Telescoping summation lemma for a first-order WZ difference equation
`c₁ u(k) + c₂ v(k) = G(k + 1) - G(k)` with `G(k) → 0` as `k → ∞`. -/
theorem wz_tsum_telescope {u v G : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hu : Summable u) (hv : Summable v)
    (hdiff : ∀ k : ℕ, c₁ * u k + c₂ * v k = G (k + 1) - G k)
    (hlim : Tendsto G atTop (𝓝 0)) :
    c₁ * (∑' k : ℕ, u k) + c₂ * (∑' k : ℕ, v k) = -G 0 := by
  have hsum : HasSum (fun k ↦ c₁ * u k + c₂ * v k)
      (c₁ * (∑' k : ℕ, u k) + c₂ * (∑' k : ℕ, v k)) :=
    (hu.hasSum.mul_left c₁).add (hv.hasSum.mul_left c₂)
  have htend1 := hsum.tendsto_sum_nat
  have htend2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (c₁ * u k + c₂ * v k))
      atTop (𝓝 (-G 0)) := by
    have hsub : ∀ N : ℕ, ∑ k ∈ Finset.range N, (c₁ * u k + c₂ * v k) = G N - G 0 := by
      intro N
      simp_rw [hdiff]
      exact Finset.sum_range_sub G N
    simp_rw [hsub]
    simpa using hlim.sub_const (G 0)
  exact tendsto_nhds_unique htend1 htend2

/-- Solving `p₁(n, a) f(n + 1, a) + p₂(n, a) f(n, a) = -G₀(n, a)` and
`p₃(n + 1, a) f(n + 1, a + 1) + p₄(n + 1, a) f(n + 1, a) = -\mathcal{G}₀(n + 1, a)` yields the
one-step pattern `(1, 1)` recursion `f(n, a) = g₅(n, a) + g₆(n, a) f(n + 1, a + 1)`. -/
theorem wz_pattern11_step {f p₁ p₂ G₀ p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ} {n a : ℝ}
    (h1 : p₁ n a * f (n + 1) a + p₂ n a * f n a = -G₀ n a)
    (h2 : p₃ (n + 1) a * f (n + 1) (a + 1) + p₄ (n + 1) a * f (n + 1) a = -Gcal₀ (n + 1) a)
    (hp2 : p₂ n a ≠ 0) (hp4 : p₄ (n + 1) a ≠ 0) :
    f n a = wzG5 p₁ p₂ G₀ p₄ Gcal₀ n a + wzG6 p₁ p₂ p₃ p₄ n a * f (n + 1) (a + 1) := by
  have hf1 : f n a = (-G₀ n a - p₁ n a * f (n + 1) a) / p₂ n a := by
    rw [eq_div_iff hp2]; linarith
  have hf2 : f (n + 1) a =
      (-Gcal₀ (n + 1) a - p₃ (n + 1) a * f (n + 1) (a + 1)) / p₄ (n + 1) a := by
    rw [eq_div_iff hp4]; linarith
  simp only [hf1, hf2, wzG5, wzG6, wzG1, wzG2, wzG3, wzG4]
  field_simp
  ring

/-- Solving the primary `n`-shift equation together with two consecutive secondary `a`-shift
equations yields the one-step pattern `(1, 2)` recursion
`f(n, a) = \overline{g₅}(n, a) + \overline{g₆}(n, a) f(n + 1, a + 2)`. -/
theorem wz_pattern12_step {f p₁ p₂ G₀ p₃ p₄ Gcal₀ : ℝ → ℝ → ℝ} {n a : ℝ}
    (h1 : p₁ n a * f (n + 1) a + p₂ n a * f n a = -G₀ n a)
    (h2 : p₃ (n + 1) a * f (n + 1) (a + 1) + p₄ (n + 1) a * f (n + 1) a = -Gcal₀ (n + 1) a)
    (h3 : p₃ (n + 1) (a + 1) * f (n + 1) (a + 2) + p₄ (n + 1) (a + 1) * f (n + 1) (a + 1) =
      -Gcal₀ (n + 1) (a + 1))
    (hp2 : p₂ n a ≠ 0) (hp4a : p₄ (n + 1) a ≠ 0) (hp4b : p₄ (n + 1) (a + 1) ≠ 0) :
    f n a =
      wzG5Bar p₁ p₂ G₀ p₃ p₄ Gcal₀ n a + wzG6Bar p₁ p₂ p₃ p₄ n a * f (n + 1) (a + 2) := by
  have hstep1 := wz_pattern11_step h1 h2 hp2 hp4a
  have hf3 : f (n + 1) (a + 1) = (-Gcal₀ (n + 1) (a + 1) -
      p₃ (n + 1) (a + 1) * f (n + 1) (a + 2)) / p₄ (n + 1) (a + 1) := by
    rw [eq_div_iff hp4b]; linarith
  simp only [hstep1, hf3, wzG5Bar, wzG6Bar, wzG3Bar, wzG4Bar, wzG5, wzG6, wzG1, wzG2, wzG3, wzG4]
  field_simp
  ring

/-- Finite `m`-step unfolding of a linear inhomogeneous recursion `f(y) = A(y) + B(y) f(step y)`
along the forward orbit of `x`. -/
theorem iterated_recurrence_traj {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α) (m : ℕ)
    (hrec : ∀ i < m,
      f ((step^[i]) x) = A ((step^[i]) x) + B ((step^[i]) x) * f ((step^[i + 1]) x)) :
    f x =
      (∑ j ∈ Finset.range m, (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) +
        (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun i hi ↦ hrec i (Nat.lt_succ_of_lt hi)), hrec m (Nat.lt_succ_self m),
      Finset.sum_range_succ, Finset.prod_range_succ]
    ring

/-- Finite `m`-step unfolding of a global linear inhomogeneous recursion
`∀ y, f y = A y + B y * f (step y)`. -/
theorem iterated_recurrence_eq {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α) (m : ℕ)
    (hrec : ∀ y : α, f y = A y + B y * f (step y)) :
    f x =
      (∑ j ∈ Finset.range m, (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) +
        (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x) :=
  iterated_recurrence_traj f A B step x m fun i _ ↦ by
    rw [Function.iterate_succ_apply', hrec]

/-- Partial-sum convergence of an iterated WZ acceleration along the orbit of `x` whenever the
remainder `(∏_{i < m} B(step^[i] x)) f(step^[m] x)` tends to `0` as `m → ∞` (covering both
absolutely convergent and conditionally convergent series). -/
theorem tendsto_iterated_recurrence_traj {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α)
    (hrec : ∀ i : ℕ,
      f ((step^[i]) x) = A ((step^[i]) x) + B ((step^[i]) x) * f ((step^[i + 1]) x))
    (hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x))
      atTop (𝓝 0)) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x))
      atTop (𝓝 (f x)) := by
  have heq : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) =
        f x - (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x) := by
    intro m
    linarith [iterated_recurrence_traj f A B step x m (fun i _ ↦ hrec i)]
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hrem

/-- Global-hypothesis specialization of `tendsto_iterated_recurrence_traj`. -/
theorem tendsto_iterated_recurrence {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α)
    (hrec : ∀ y : α, f y = A y + B y * f (step y))
    (hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x))
      atTop (𝓝 0)) :
    Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.range m,
        (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x))
      atTop (𝓝 (f x)) :=
  tendsto_iterated_recurrence_traj f A B step x
    (fun i ↦ by rw [Function.iterate_succ_apply', hrec]) hrem

/-- `HasSum` evaluation of an iterated WZ acceleration along the orbit of `x` when the remainder
vanishes and the accelerated summand is `Summable`. -/
theorem hasSum_iterated_recurrence_traj {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α)
    (hrec : ∀ i : ℕ,
      f ((step^[i]) x) = A ((step^[i]) x) + B ((step^[i]) x) * f ((step^[i + 1]) x))
    (hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x))
      atTop (𝓝 0))
    (hsum : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x))) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) (f x) := by
  have ht1 := hsum.hasSum.tendsto_sum_nat
  have ht2 := tendsto_iterated_recurrence_traj f A B step x hrec hrem
  exact tendsto_nhds_unique ht1 ht2 ▸ hsum.hasSum

/-- Global-hypothesis specialization of `hasSum_iterated_recurrence_traj`. -/
theorem hasSum_iterated_recurrence {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α)
    (hrec : ∀ y : α, f y = A y + B y * f (step y))
    (hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x))
      atTop (𝓝 0))
    (hsum : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x))) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) (f x) :=
  hasSum_iterated_recurrence_traj f A B step x
    (fun i ↦ by rw [Function.iterate_succ_apply', hrec]) hrem hsum

/-- Direct `tsum` corollary of `hasSum_iterated_recurrence`. -/
theorem tsum_iterated_recurrence {α : Type*} (f A B : α → ℝ) (step : α → α) (x : α)
    (hrec : ∀ y : α, f y = A y + B y * f (step y))
    (hrem : Tendsto (fun m : ℕ ↦ (∏ i ∈ Finset.range m, B ((step^[i]) x)) * f ((step^[m]) x))
      atTop (𝓝 0))
    (hsum : Summable (fun j : ℕ ↦ (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x))) :
    (∑' j : ℕ, (∏ i ∈ Finset.range j, B ((step^[i]) x)) * A ((step^[j]) x)) = f x :=
  (hasSum_iterated_recurrence f A B step x hrec hrem hsum).tsum_eq

/-! ### Explicit hypergeometric input functions and WZ certificates -/

-- First main hypergeometric family

/-- First bivariate hypergeometric input kernel
`F(n, k, a) = (a)_{k + f} (b)_{k + e} / ((n + a)_{k + d} (n)_{k + c})`. -/
noncomputable def thm1Input (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `thm1Input`. -/
theorem thm1Input_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm1Input b c d e f n k a =
      shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c)) := by rfl

/-- Primary Zeilberger rational certificate `R(n, k, a)` for `thm1Input`. -/
def thm1R (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  -n * (a + n) *
    (a * d - a * f + a * n - b * c - b * d + b * f - b * k - 2 * b * n + b +
      c ^ 2 + c * d - c * e - c * f + c * k + 3 * c * n - c +
      d ^ 2 - d * e - d * f + d * k + 3 * d * n - d +
      e * f - e * k - 2 * e * n + e - f * k - 2 * f * n + f +
      2 * k * n + 3 * n ^ 2 - 2 * n)

/-- Unfolding identity for `thm1R`. -/
theorem thm1R_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm1R b c d e f n k a =
      -n * (a + n) *
        (a * d - a * f + a * n - b * c - b * d + b * f - b * k - 2 * b * n + b +
          c ^ 2 + c * d - c * e - c * f + c * k + 3 * c * n - c +
          d ^ 2 - d * e - d * f + d * k + 3 * d * n - d +
          e * f - e * k - 2 * e * n + e - f * k - 2 * f * n + f +
          2 * k * n + 3 * n ^ 2 - 2 * n) := by rfl

/-- Primary `n`-shift polynomial `p₁(n, a)` for `thm1Input`. -/
def thm1P1 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  (d - f + n) * (a - c + f - n) * (-b + c - e + n) * (a - b + d - e + n)

/-- Unfolding identity for `thm1P1`. -/
theorem thm1P1_def (b c d e f : ℝ) (n a : ℝ) :
    thm1P1 b c d e f n a =
      (d - f + n) * (a - c + f - n) * (-b + c - e + n) * (a - b + d - e + n) := by rfl

/-- Primary `n`-shift polynomial `p₂(n, a)` for `thm1Input`. -/
def thm1P2 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  n * (a + n) * (b - c - d + e + f - 2 * n) * (b - c - d + e + f - 2 * n + 1)

/-- Unfolding identity for `thm1P2`. -/
theorem thm1P2_def (b c d e f : ℝ) (n a : ℝ) :
    thm1P2 b c d e f n a =
      n * (a + n) * (b - c - d + e + f - 2 * n) * (b - c - d + e + f - 2 * n + 1) := by rfl

/-- Secondary `a`-shift Zeilberger certificate `\mathcal{R}(n, k, a) = (n + a)(c + k + n - 1)` for
`thm1Input`. -/
def thm1Rcal (c : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (n + a) * (c + k + n - 1)

/-- Unfolding identity for `thm1Rcal`. -/
theorem thm1Rcal_def (c : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm1Rcal c n k a = (n + a) * (c + k + n - 1) := by rfl

/-- Secondary `a`-shift polynomial `p₃(n, a)` for `thm1Input`. -/
def thm1P3 (b d e : ℝ) (n a : ℝ) : ℝ :=
  a * (b - d + e - n - a)

/-- Unfolding identity for `thm1P3`. -/
theorem thm1P3_def (b d e : ℝ) (n a : ℝ) :
    thm1P3 b d e n a = a * (b - d + e - n - a) := by rfl

/-- Secondary `a`-shift polynomial `p₄(n, a)` for `thm1Input`. -/
def thm1P4 (c f : ℝ) (n a : ℝ) : ℝ :=
  (n + a) * (-c + f - n + a + 1)

/-- Unfolding identity for `thm1P4`. -/
theorem thm1P4_def (c f : ℝ) (n a : ℝ) :
    thm1P4 c f n a = (n + a) * (-c + f - n + a + 1) := by rfl

-- Bauer–Ramanujan-rate unmixed-denominator variant

/-- Unmixed-denominator bivariate input kernel
`F(n, k, a) = (a)_{k + f} (b)_{k + e} / ((n)_{k + d} (n)_{k + c})` yielding series of
Bauer–Ramanujan convergence rate `-1`. -/
noncomputable def rem2Input (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer n (k + d) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `rem2Input`. -/
theorem rem2Input_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    rem2Input b c d e f n k a =
      shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer n (k + d) * shiftedPochhammer n (k + c)) := by rfl

-- Second main hypergeometric family (iterative index shifting in lower parameter)

/-- Iteratively index-shifted input kernel
`F(n, k, a) = (a)_{k + f} (b)_{k + e} / ((n)_{k + d + a} (n)_{k + c})`. -/
noncomputable def thm2Input (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer n (k + d + a) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `thm2Input`. -/
theorem thm2Input_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm2Input b c d e f n k a =
      shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer n (k + d + a) * shiftedPochhammer n (k + c)) := by rfl

/-- Primary Zeilberger rational certificate `R(n, k, a)` for `thm2Input`. -/
def thm2R (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  n ^ 2 *
    (-a * d + a * f - a * n + b * c + b * d - b * f + b * k + 2 * b * n - b -
      c ^ 2 - c * d + c * e + c * f - c * k - 3 * c * n + c -
      d ^ 2 + d * e + d * f - d * k - 3 * d * n + d -
      e * f + e * k + 2 * e * n - e + f * k + 2 * f * n - f -
      2 * k * n - 3 * n ^ 2 + 2 * n)

/-- Unfolding identity for `thm2R`. -/
theorem thm2R_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm2R b c d e f n k a =
      n ^ 2 *
        (-a * d + a * f - a * n + b * c + b * d - b * f + b * k + 2 * b * n - b -
          c ^ 2 - c * d + c * e + c * f - c * k - 3 * c * n + c -
          d ^ 2 + d * e + d * f - d * k - 3 * d * n + d -
          e * f + e * k + 2 * e * n - e + f * k + 2 * f * n - f -
          2 * k * n - 3 * n ^ 2 + 2 * n) := by rfl

/-- Primary `n`-shift polynomial `p₁(n, a)` for `thm2Input`. -/
def thm2P1 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  (d - f + n) * (a - c + f - n) * (-b + c - e + n) * (a - b + d - e + n)

/-- Unfolding identity for `thm2P1`. -/
theorem thm2P1_def (b c d e f : ℝ) (n a : ℝ) :
    thm2P1 b c d e f n a =
      (d - f + n) * (a - c + f - n) * (-b + c - e + n) * (a - b + d - e + n) := by rfl

/-- Primary `n`-shift polynomial `p₂(n, a)` for `thm2Input`. -/
def thm2P2 (b c d e f : ℝ) (n : ℝ) (_ : ℝ) : ℝ :=
  n ^ 2 * (b - c - d + e + f - 2 * n) * (b - c - d + e + f - 2 * n + 1)

/-- Unfolding identity for `thm2P2`. -/
theorem thm2P2_def (b c d e f : ℝ) (n a : ℝ) :
    thm2P2 b c d e f n a =
      n ^ 2 * (b - c - d + e + f - 2 * n) * (b - c - d + e + f - 2 * n + 1) := by rfl

/-- Secondary `a`-shift Zeilberger certificate `\mathcal{R}(n, k, a) = c + k + n - 1` for
`thm2Input`. -/
def thm2Rcal (c : ℝ) (n : ℝ) (k : ℕ) (_ : ℝ) : ℝ :=
  c + k + n - 1

/-- Unfolding identity for `thm2Rcal`. -/
theorem thm2Rcal_def (c : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm2Rcal c n k a = c + k + n - 1 := by rfl

/-- Secondary `a`-shift polynomial `p₃(n, a)` for `thm2Input`. -/
def thm2P3 (b d e : ℝ) (n a : ℝ) : ℝ :=
  a * (-a + b - d + e - n)

/-- Unfolding identity for `thm2P3`. -/
theorem thm2P3_def (b d e : ℝ) (n a : ℝ) :
    thm2P3 b d e n a = a * (-a + b - d + e - n) := by rfl

/-- Secondary `a`-shift polynomial `p₄(n, a)` for `thm2Input`. -/
def thm2P4 (c f : ℝ) (n a : ℝ) : ℝ :=
  a - c + f - n + 1

/-- Unfolding identity for `thm2P4`. -/
theorem thm2P4_def (c f : ℝ) (n a : ℝ) :
    thm2P4 c f n a = a - c + f - n + 1 := by rfl

-- Third main hypergeometric family (iterative index shifting in upper parameter)

/-- Upper-index-shifted bivariate input kernel
`F(n, k, a) = (d)_{k + a} (b)_{k + e} / ((n + a)_{k + f} (n)_{k + c})`. -/
noncomputable def thm3Input (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer d (k + a) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + f) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `thm3Input`. -/
theorem thm3Input_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm3Input b c d e f n k a =
      shiftedPochhammer d (k + a) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + f) * shiftedPochhammer n (k + c)) := by rfl

/-- Primary Zeilberger rational certificate `R(n, k, a)` for `thm3Input`. -/
def thm3R (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  -n * (a + n) *
    (-a * d + a * f + a * n - b * c + b * d - b * f - b * k - 2 * b * n + b +
      c ^ 2 - c * d - c * e + c * f + c * k + 3 * c * n - c +
      d * e - d * f - d * k - 2 * d * n + d - e * f - e * k - 2 * e * n + e +
      f ^ 2 + f * k + 3 * f * n - f + 2 * k * n + 3 * n ^ 2 - 2 * n)

/-- Unfolding identity for `thm3R`. -/
theorem thm3R_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm3R b c d e f n k a =
      -n * (a + n) *
        (-a * d + a * f + a * n - b * c + b * d - b * f - b * k - 2 * b * n + b +
          c ^ 2 - c * d - c * e + c * f + c * k + 3 * c * n - c +
          d * e - d * f - d * k - 2 * d * n + d - e * f - e * k - 2 * e * n + e +
          f ^ 2 + f * k + 3 * f * n - f + 2 * k * n + 3 * n ^ 2 - 2 * n) := by rfl

/-- Primary `n`-shift polynomial `p₁(n, a)` for `thm3Input`. -/
def thm3P1 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  (f - d + n) * (a - c + d - n) * (-b + c - e + n) * (a - b + f - e + n)

/-- Unfolding identity for `thm3P1`. -/
theorem thm3P1_def (b c d e f : ℝ) (n a : ℝ) :
    thm3P1 b c d e f n a =
      (f - d + n) * (a - c + d - n) * (-b + c - e + n) * (a - b + f - e + n) := by rfl

/-- Primary `n`-shift polynomial `p₂(n, a)` for `thm3Input`. -/
def thm3P2 (b c d e f : ℝ) (n a : ℝ) : ℝ :=
  n * (a + n) * (b - c - f + e + d - 2 * n) * (b - c - f + e + d - 2 * n + 1)

/-- Unfolding identity for `thm3P2`. -/
theorem thm3P2_def (b c d e f : ℝ) (n a : ℝ) :
    thm3P2 b c d e f n a =
      n * (a + n) * (b - c - f + e + d - 2 * n) * (b - c - f + e + d - 2 * n + 1) := by rfl

/-- Secondary `a`-shift Zeilberger certificate `\mathcal{R}(n, k, a) = (a + n)(c + k + n - 1)` for
`thm3Input`. -/
def thm3Rcal (c : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (a + n) * (c + k + n - 1)

/-- Unfolding identity for `thm3Rcal`. -/
theorem thm3Rcal_def (c : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm3Rcal c n k a = (a + n) * (c + k + n - 1) := by rfl

/-- Secondary `a`-shift polynomial `p₃(n, a)` for `thm3Input`. -/
def thm3P3 (b e f : ℝ) (n a : ℝ) : ℝ :=
  b - f + e - n - a

/-- Unfolding identity for `thm3P3`. -/
theorem thm3P3_def (b e f : ℝ) (n a : ℝ) :
    thm3P3 b e f n a = b - f + e - n - a := by rfl

/-- Secondary `a`-shift polynomial `p₄(n, a)` for `thm3Input`. -/
def thm3P4 (c d : ℝ) (n a : ℝ) : ℝ :=
  (n + a) * (-c + d - n + a + 1)

/-- Unfolding identity for `thm3P4`. -/
theorem thm3P4_def (c d : ℝ) (n a : ℝ) :
    thm3P4 c d n a = (n + a) * (-c + d - n + a + 1) := by rfl

-- Fourth main hypergeometric family (reversed-sign index shift, rate `+1/4`)

/-- Reversed-sign index-shifted input kernel
`F(n, k, a) = (b)_{k + f} (c)_{k + e} / ((2n)_{k - a} (n)_{k + d})` yielding convergence rate
`1/4`. -/
noncomputable def thm4Input (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer b (k + f) * shiftedPochhammer c (k + e) /
    (shiftedPochhammer (2 * n) (k - a) * shiftedPochhammer n (k + d))

/-- Unfolding identity for `thm4Input`. -/
theorem thm4Input_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    thm4Input b c d e f n k a =
      shiftedPochhammer b (k + f) * shiftedPochhammer c (k + e) /
        (shiftedPochhammer (2 * n) (k - a) * shiftedPochhammer n (k + d)) := by rfl

-- Unary and ternary iteration families

/-- First unary input kernel
`F(n, k) = (n - a)_{k + f} (b)_{k + e} / ((n + a)_{k + d} (2n)_{k + c})`. -/
noncomputable def unary1Input (a b c d e f : ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  shiftedPochhammer (n - a) (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer (2 * n) (k + c))

/-- Unfolding identity for `unary1Input`. -/
theorem unary1Input_def (a b c d e f : ℝ) (n : ℝ) (k : ℕ) :
    unary1Input a b c d e f n k =
      shiftedPochhammer (n - a) (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer (2 * n) (k + c)) := by rfl

/-- Numerator polynomial factor of the Zeilberger rational certificate `unary1R`. -/
def unary1RPoly (a b c d e f : ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  (-a ^ 2 * b + 3 * a ^ 2 * c - a ^ 2 * e + 2 * a ^ 2 * k + 6 * a ^ 2 * n +
      a * b ^ 2 - 4 * a * b * c - a * b * d + 2 * a * b * e + a * b * f) +
    (-2 * a * b * k - 8 * a * b * n + 3 * a * c ^ 2 + 4 * a * c * d -
      4 * a * c * e - 2 * a * c * f + 4 * a * c * k + 14 * a * c * n -
      2 * a * c - a * d * e) +
    (3 * a * d * k + 8 * a * d * n + a * e ^ 2 + a * e * f - 2 * a * e * k -
      8 * a * e * n - a * f * k - 4 * a * f * n + 2 * a * k ^ 2 + 10 * a * k * n) +
    (-2 * a * k + 16 * a * n ^ 2 - 4 * a * n + b ^ 2 * c - b ^ 2 * f + b ^ 2 * n -
      2 * b * c ^ 2 - 2 * b * c * d + 2 * b * c * e + 2 * b * c * f) +
    (-2 * b * c * k - 8 * b * c * n + b * c + b * d * f - b * d * k - 3 * b * d * n -
      2 * b * e * f + 2 * b * e * n + b * f * k + 5 * b * f * n) +
    (-b * k ^ 2 - 4 * b * k * n + b * k - 7 * b * n ^ 2 + 2 * b * n + c ^ 3 +
      2 * c ^ 2 * d - 2 * c ^ 2 * e - c ^ 2 * f + 2 * c ^ 2 * k) +
    (7 * c ^ 2 * n - c ^ 2 + c * d ^ 2 - 2 * c * d * e - 2 * c * d * f +
      2 * c * d * k + 8 * c * d * n - c * d + c * e ^ 2 + 2 * c * e * f) +
    (-2 * c * e * k - 8 * c * e * n + c * e - 2 * c * f * k - 6 * c * f * n + c * f +
      c * k ^ 2 + 8 * c * k * n - c * k + 15 * c * n ^ 2 - 4 * c * n) +
    (d ^ 2 * k + 2 * d ^ 2 * n + d * e * f - d * e * k - 3 * d * e * n - d * f * k -
      4 * d * f * n + d * k ^ 2 + 5 * d * k * n - d * k + 8 * d * n ^ 2 - 2 * d * n) +
    (-e ^ 2 * f + e ^ 2 * n + e * f * k + 5 * e * f * n - e * k ^ 2 - 4 * e * k * n +
      e * k - 7 * e * n ^ 2 + 2 * e * n - f * k ^ 2 - 5 * f * k * n + f * k -
      8 * f * n ^ 2 + 2 * f * n + 2 * k ^ 2 * n + 8 * k * n ^ 2 - 2 * k * n +
      10 * n ^ 3 - 4 * n ^ 2)

/-- Unfolding identity for `unary1RPoly`. -/
theorem unary1RPoly_def (a b c d e f : ℝ) (n : ℝ) (k : ℕ) :
    unary1RPoly a b c d e f n k =
      (-a ^ 2 * b + 3 * a ^ 2 * c - a ^ 2 * e + 2 * a ^ 2 * k + 6 * a ^ 2 * n +
          a * b ^ 2 - 4 * a * b * c - a * b * d + 2 * a * b * e + a * b * f) +
        (-2 * a * b * k - 8 * a * b * n + 3 * a * c ^ 2 + 4 * a * c * d -
          4 * a * c * e - 2 * a * c * f + 4 * a * c * k + 14 * a * c * n -
          2 * a * c - a * d * e) +
        (3 * a * d * k + 8 * a * d * n + a * e ^ 2 + a * e * f - 2 * a * e * k -
          8 * a * e * n - a * f * k - 4 * a * f * n + 2 * a * k ^ 2 + 10 * a * k * n) +
        (-2 * a * k + 16 * a * n ^ 2 - 4 * a * n + b ^ 2 * c - b ^ 2 * f + b ^ 2 * n -
          2 * b * c ^ 2 - 2 * b * c * d + 2 * b * c * e + 2 * b * c * f) +
        (-2 * b * c * k - 8 * b * c * n + b * c + b * d * f - b * d * k - 3 * b * d * n -
          2 * b * e * f + 2 * b * e * n + b * f * k + 5 * b * f * n) +
        (-b * k ^ 2 - 4 * b * k * n + b * k - 7 * b * n ^ 2 + 2 * b * n + c ^ 3 +
          2 * c ^ 2 * d - 2 * c ^ 2 * e - c ^ 2 * f + 2 * c ^ 2 * k) +
        (7 * c ^ 2 * n - c ^ 2 + c * d ^ 2 - 2 * c * d * e - 2 * c * d * f +
          2 * c * d * k + 8 * c * d * n - c * d + c * e ^ 2 + 2 * c * e * f) +
        (-2 * c * e * k - 8 * c * e * n + c * e - 2 * c * f * k - 6 * c * f * n + c * f +
          c * k ^ 2 + 8 * c * k * n - c * k + 15 * c * n ^ 2 - 4 * c * n) +
        (d ^ 2 * k + 2 * d ^ 2 * n + d * e * f - d * e * k - 3 * d * e * n - d * f * k -
          4 * d * f * n + d * k ^ 2 + 5 * d * k * n - d * k + 8 * d * n ^ 2 - 2 * d * n) +
        (-e ^ 2 * f + e ^ 2 * n + e * f * k + 5 * e * f * n - e * k ^ 2 - 4 * e * k * n +
          e * k - 7 * e * n ^ 2 + 2 * e * n - f * k ^ 2 - 5 * f * k * n + f * k -
          8 * f * n ^ 2 + 2 * f * n + 2 * k ^ 2 * n + 8 * k * n ^ 2 - 2 * k * n +
          10 * n ^ 3 - 4 * n ^ 2) := by rfl

/-- Zeilberger rational certificate `R(n, k)` for `unary1Input`. -/
noncomputable def unary1R (a b c d e f : ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  (1 / (c + k + 2 * n)) * (2 * n * (2 * n + 1) * (a + n)) * unary1RPoly a b c d e f n k

/-- Unfolding identity for `unary1R`. -/
theorem unary1R_def (a b c d e f : ℝ) (n : ℝ) (k : ℕ) :
    unary1R a b c d e f n k =
      (1 / (c + k + 2 * n)) * (2 * n * (2 * n + 1) * (a + n)) *
        unary1RPoly a b c d e f n k := by rfl

/-- Polynomial coefficient `p₁(n)` for `unary1Input`. -/
def unary1P1 (a b c d e f : ℝ) (n : ℝ) : ℝ :=
  (-1 + b - c + e - 2 * n) * (b - c + e - 2 * n) * (a - n) * (a - b + d - e + n) *
    (a + c - f + n)

/-- Unfolding identity for `unary1P1`. -/
theorem unary1P1_def (a b c d e f : ℝ) (n : ℝ) :
    unary1P1 a b c d e f n =
      (-1 + b - c + e - 2 * n) * (b - c + e - 2 * n) * (a - n) * (a - b + d - e + n) *
        (a + c - f + n) := by rfl

/-- Polynomial coefficient `p₂(n)` for `unary1Input`. -/
def unary1P2 (a b c d e f : ℝ) (n : ℝ) : ℝ :=
  -2 * n * (2 * n + 1) * (a + n) * (2 * a - b + c + d - e - f + 2 * n - 1) *
    (2 * a - b + c + d - e - f + 2 * n)

/-- Unfolding identity for `unary1P2`. -/
theorem unary1P2_def (a b c d e f : ℝ) (n : ℝ) :
    unary1P2 a b c d e f n =
      -2 * n * (2 * n + 1) * (a + n) * (2 * a - b + c + d - e - f + 2 * n - 1) *
        (2 * a - b + c + d - e - f + 2 * n) := by rfl

/-- Second unary input kernel
`F(n, k) = (a - n)_{k + f} (b)_{k + e} / ((n + a)_{k + d} (n)_{k + c})` yielding convergence rate
`16/27`. -/
noncomputable def unary2Input (a b c d e f : ℝ) (n : ℝ) (k : ℕ) : ℝ :=
  shiftedPochhammer (a - n) (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `unary2Input`. -/
theorem unary2Input_def (a b c d e f : ℝ) (n : ℝ) (k : ℕ) :
    unary2Input a b c d e f n k =
      shiftedPochhammer (a - n) (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c)) := by rfl

/-- Ternary input kernel
`F(n, k, a, b) = (a)_{k + f} (b)_{k + e} / ((n + a)_{k + d} (n + b)_{k + c})` for iteration pattern
`(1, 1, 1)`, yielding convergence rate `1/64`. -/
noncomputable def ternaryInput (c d e f : ℝ) (n : ℝ) (k : ℕ) (a b : ℝ) : ℝ :=
  shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer (n + b) (k + c))

/-- Unfolding identity for `ternaryInput`. -/
theorem ternaryInput_def (c d e f : ℝ) (n : ℝ) (k : ℕ) (a b : ℝ) :
    ternaryInput c d e f n k a b =
      shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer (n + b) (k + c)) := by rfl

-- Further bivariate hypergeometric and rational-factor families

/-- Rational-denominator input kernel
`F(n, k, a) = (a + e)_{k + d} / ((n + a + f)_{k + c} (n + 2k + b))` for iteration pattern `(2, 1)`,
yielding convergence rate `4/27`. -/
noncomputable def sec5Input1 (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer (a + e) (k + d) /
    (shiftedPochhammer (n + a + f) (k + c) * (n + 2 * k + b))

/-- Unfolding identity for `sec5Input1`. -/
theorem sec5Input1_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input1 b c d e f n k a =
      shiftedPochhammer (a + e) (k + d) /
        (shiftedPochhammer (n + a + f) (k + c) * (n + 2 * k + b)) := by rfl

/-- Mixed-sign upper-parameter input kernel
`F(n, k, a) = (a - n)_{k + f} (b)_{k + e} / ((n + d)_{k + a} (n)_{k + c})` for iteration pattern
`(1, 1)`, yielding convergence rate `4/27`. -/
noncomputable def sec5Input2 (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer (a - n) (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + d) (k + a) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `sec5Input2`. -/
theorem sec5Input2_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input2 b c d e f n k a =
      shiftedPochhammer (a - n) (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + d) (k + a) * shiftedPochhammer n (k + c)) := by rfl

/-- Negated-upper-argument input kernel
`F(n, k, a) = (-a)_{k + f} (b)_{k + e} / ((n + a)_{k + d} (n)_{k + c})` for iteration pattern
`(1, 1)`, yielding convergence rate `27/64`. -/
noncomputable def sec5Input3 (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer (-a) (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c))

/-- Unfolding identity for `sec5Input3`. -/
theorem sec5Input3_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input3 b c d e f n k a =
      shiftedPochhammer (-a) (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + d) * shiftedPochhammer n (k + c)) := by rfl

/-- Paired-mixed-lower-argument input kernel
`F(n, k, a) = (a)_{k + f} (b)_{k + e} / ((n + a)_{k + c} (n + a)_{k + d})` for iteration pattern
`(1, 1)`, yielding convergence rate `-1/27`. -/
noncomputable def sec5Input4 (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) (k + c) * shiftedPochhammer (n + a) (k + d))

/-- Unfolding identity for `sec5Input4`. -/
theorem sec5Input4_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input4 b c d e f n k a =
      shiftedPochhammer a (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) (k + c) * shiftedPochhammer (n + a) (k + d)) := by rfl

/-- Unshifted-first-denominator input kernel
`F(n, k, a) = (d)_{k + f} (b)_{k + e} / ((n + a)_k (n)_{k + c})` for iteration pattern `(1, 1)`,
yielding convergence rate `4/27`. -/
noncomputable def sec5Input5 (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  shiftedPochhammer d (k + f) * shiftedPochhammer b (k + e) /
    (shiftedPochhammer (n + a) k * shiftedPochhammer n (k + c))

/-- Unfolding identity for `sec5Input5`. -/
theorem sec5Input5_def (b c d e f : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input5 b c d e f n k a =
      shiftedPochhammer d (k + f) * shiftedPochhammer b (k + e) /
        (shiftedPochhammer (n + a) k * shiftedPochhammer n (k + c)) := by rfl

/-- Alternating squared-Pochhammer input kernel
`F(n, k, a) = (-1)^k ((a + e)_{k + c})^2 / ((n + a + d)_{k + b})^2` for iteration pattern `(2, 1)`,
yielding convergence rate `4/729`. -/
noncomputable def sec5Input6 (b c d e : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * shiftedPochhammer (a + e) (k + c) ^ 2 /
    shiftedPochhammer (n + a + d) (k + b) ^ 2

/-- Unfolding identity for `sec5Input6`. -/
theorem sec5Input6_def (b c d e : ℝ) (n : ℝ) (k : ℕ) (a : ℝ) :
    sec5Input6 b c d e n k a =
      (-1 : ℝ) ^ k * shiftedPochhammer (a + e) (k + c) ^ 2 /
        shiftedPochhammer (n + a + d) (k + b) ^ 2 := by rfl

end Papers.arxiv_2505_14392
