module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Two-Variable Splitting Recurrence Analysis

This module formalizes the two-variable divide-and-conquer recurrence analysis from Section 4.2 of
Chris Umans and Siki Wang, `arXiv:2511.10851` (Lemma 4.5 and its base-change logarithm bound),
including concrete counterexamples to the literal printed recurrence bound and the sharp repaired
recurrence bound proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.twoVarRecurrenceLiteral`,
  `Papers.arxiv_2511_10851.twoVarRecurrenceLiteral_counterexample_one`,
  `Papers.arxiv_2511_10851.twoVarRecurrenceLiteral_counterexample_const`: literal printed
  two-variable recurrence and concrete counterexamples at `a = 1` and for `f = 1`.
* `Papers.arxiv_2511_10851.twoVarRecurrence`,
  `Papers.arxiv_2511_10851.superadditive_of_convexOn_Ici_of_nonpos_zero`,
  `Papers.arxiv_2511_10851.twoVarRecurrence_le`,
  `Papers.arxiv_2511_10851.twoVarRecurrence_le_of_convexOn`,
  `Papers.arxiv_2511_10851.logb_one_div_one_sub_le`: repaired two-variable recurrence with
  zero cost at `a = 0`, superadditivity of convex functions on `[0, ∞)` with `f 0 ≤ 0`, sharp
  upper bound `f (2a) g(b) (log_{1/(1-ε)}(a) + 1) b`, and base-change bound `(1 / ε) log a`.

## Source correspondence

* `distinct_degree_factor.tex` (`arXiv:2511.10851`):
  * Lemma 4.5 (`\label{lem:recurrence}`, lines 252–275; base-change inequality at line 335):
    `twoVarRecurrenceLiteral`, `twoVarRecurrenceLiteral_counterexample_one`,
    `twoVarRecurrenceLiteral_counterexample_const`, `twoVarRecurrence`,
    `superadditive_of_convexOn_Ici_of_nonpos_zero`, `twoVarRecurrence_le`,
    `twoVarRecurrence_le_of_convexOn`, `logb_one_div_one_sub_le`.

## Formalization notes

* Lemma 4.5 (`arXiv:2511.10851`, lines 252–275): the printed upper
  bound `T(a, b) ≤ f(2a) g(b) log_{1/(1-ε)}(a) b` under convexity of `f` on `ℝ_{>0}` has
  statement discrepancies documented by `twoVarRecurrenceLiteral_counterexample_one` and
  `twoVarRecurrenceLiteral_counterexample_const`: (1) at `a = 1`, `log_{1/(1-ε)}(1) = 0` makes
  the right-hand side `0` while `T(1, b) = g(b)`; (2) convexity on `ℝ_{>0}` alone admits
  positive constant functions such as `f(x) = 1`, for which `f(2a') + f(2(a - a')) = 2 > f(2a)`
  yields `T(2^k, k + 1) ≥ 2^(k + 1) - 1`; and (3) matching the recursive calls of Algorithm 1
  (lines 316, 318) and Theorem 4.8 (lines 367, 372) omits the second recursive call when
  `a' = a` (`T(0, b) = 0`). Extending convexity to `[0, ∞)` with `f(0) ≤ 0` (hence
  superadditivity `f(x) + f(y) ≤ f(x + y)`) and replacing `log_{1/(1-ε)}(a)` by
  `log_{1/(1-ε)}(a) + 1` gives the sharp bound `twoVarRecurrence_le`.
-/

public section

namespace Papers.arxiv_2511_10851

/-! ### Literal and Repaired Two-Variable Recurrences -/

section TwoVarRecurrence

/-- Every integer interval `[max 1 ⌈ε a⌉₊, a]` contains `a` whenever `ε ≤ 1` and `1 ≤ a`. -/
theorem nonempty_Icc_ceil_mul {ε : ℝ} {a : ℕ} (hε : ε ≤ 1) (ha : 1 ≤ a) :
    (Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).Nonempty := by
  refine ⟨a, Finset.mem_Icc.mpr ⟨max_le ha (Nat.ceil_le.mpr ?_), le_rfl⟩⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) a]

/-- Literal printed two-variable recurrence `T(a, b)` with base branches `a ≤ A` and `b ≤ B` and
maximizing step over integer `a' ∈ [max 1 ⌈ε a⌉, a]`. -/
noncomputable def twoVarRecurrenceLiteral (f g : ℝ → ℝ) (ε : ℝ) (A B : ℕ) : ℕ → ℕ → ℝ
  | a, b =>
    if a ≤ A then g b
    else if b ≤ B then f a
    else if hI : (Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).Nonempty then
      f a * g b +
        ((Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).attach.image fun x ↦
          twoVarRecurrenceLiteral f g ε A B x.1 (b - 1) +
            twoVarRecurrenceLiteral f g ε A B (a - x.1) b).max' (hI.attach.image _)
    else f a * g b
termination_by a b => a + b
decreasing_by
  · have hx := Finset.mem_Icc.mp x.2; omega
  · have hx := Finset.mem_Icc.mp x.2; have := le_trans (le_max_left 1 _) hx.1; omega

/-- Unfolding equation for `twoVarRecurrenceLiteral` when `a ≤ A`. -/
theorem twoVarRecurrenceLiteral_le_A (f g : ℝ → ℝ) (ε : ℝ) {A B a : ℕ} (b : ℕ) (ha : a ≤ A) :
    twoVarRecurrenceLiteral f g ε A B a b = g b := by
  rw [twoVarRecurrenceLiteral]; simp [ha]

/-- Unfolding equation for `twoVarRecurrenceLiteral` when `A < a` and `b ≤ B`. -/
theorem twoVarRecurrenceLiteral_le_B (f g : ℝ → ℝ) (ε : ℝ) {A B a b : ℕ}
    (ha : A < a) (hb : b ≤ B) :
    twoVarRecurrenceLiteral f g ε A B a b = f a := by
  rw [twoVarRecurrenceLiteral]; simp [not_le.mpr ha, hb]

/-- Unfolding equation for `twoVarRecurrenceLiteral` when `A < a`, `B < b`, and `ε ≤ 1`. -/
theorem twoVarRecurrenceLiteral_gt (f g : ℝ → ℝ) {ε : ℝ} {A B a b : ℕ}
    (hε : ε ≤ 1) (ha : A < a) (hb : B < b) :
    twoVarRecurrenceLiteral f g ε A B a b =
      f a * g b +
        ((Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).image fun a' ↦
          twoVarRecurrenceLiteral f g ε A B a' (b - 1) +
            twoVarRecurrenceLiteral f g ε A B (a - a') b).max'
          ((nonempty_Icc_ceil_mul hε (by omega)).image _) := by
  rw [twoVarRecurrenceLiteral]
  have hI := nonempty_Icc_ceil_mul hε (by omega : 1 ≤ a)
  simp only [not_le.mpr ha, not_le.mpr hb, hI, ↓reduceIte, ↓reduceDIte]
  congr 2; ext y; simp

/-- Boundary counterexample at `a = 1, b = 1` (`A = 1, B = 1, ε = 1 / 4, f = id, g = 1`): all
positivity, monotonicity, and convexity hypotheses on `(0, ∞)` hold, yet
`twoVarRecurrenceLiteral` evaluates to `1` while the printed bound evaluates to `0`. -/
theorem twoVarRecurrenceLiteral_counterexample_one :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 4
    MonotoneOn f (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧ ConvexOn ℝ (Set.Ioi 0) f ∧
      MonotoneOn g (Set.Ioi 0) ∧ (∀ y > 0, 0 ≤ g y) ∧ (0 < ε ∧ ε < 1 / 2) ∧
      twoVarRecurrenceLiteral f g ε 1 1 1 1 = 1 ∧
      f (2 * (1 : ℕ)) * g (1 : ℕ) * Real.logb (1 / (1 - ε)) (1 : ℕ) * (1 : ℕ) <
        twoVarRecurrenceLiteral f g ε 1 1 1 1 := by
  refine ⟨monotone_id.monotoneOn _, fun _ hx ↦ hx.le, convexOn_id (convex_Ioi 0),
    monotoneOn_const, fun _ _ ↦ zero_le_one, ⟨by norm_num, by norm_num⟩,
    twoVarRecurrenceLiteral_le_A _ _ _ 1 le_rfl, ?_⟩
  rw [twoVarRecurrenceLiteral_le_A _ _ _ 1 le_rfl]; simp

private lemma twoVarRecurrenceLiteral_const_lower (k : ℕ) :
    ∀ {b : ℕ}, k + 1 ≤ b →
      (2 : ℝ) ^ (k + 1) - 1 ≤
        twoVarRecurrenceLiteral (fun _ ↦ 1) (fun _ ↦ 1) (1 / 4) 1 1 (2 ^ k) b := by
  induction k with
  | zero => intro b _; rw [pow_zero, twoVarRecurrenceLiteral_le_A _ _ _ b le_rfl]; norm_num
  | succ k ih =>
    intro b hb
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [twoVarRecurrenceLiteral_gt _ _ (by norm_num) (by rw [pow_succ]; omega) (by omega)]
    have hmem : 2 ^ k ∈ Finset.Icc (max 1 ⌈(1 / 4 : ℝ) * (2 ^ (k + 1) : ℕ)⌉₊) (2 ^ (k + 1)) := by
      refine Finset.mem_Icc.mpr ⟨max_le hk_pos (Nat.ceil_le.mpr ?_), by rw [pow_succ]; omega⟩
      push_cast; have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      linarith [show ((2 : ℝ) ^ (k + 1)) = 2 * (2 : ℝ) ^ k by ring]
    let stepFn : ℕ → ℝ := fun a' ↦
      twoVarRecurrenceLiteral (fun _ ↦ 1) (fun _ ↦ 1) (1 / 4) 1 1 a' (b - 1) +
        twoVarRecurrenceLiteral (fun _ ↦ 1) (fun _ ↦ 1) (1 / 4) 1 1 (2 ^ (k + 1) - a') b
    have hmax := Finset.le_max'
      ((Finset.Icc (max 1 ⌈(1 / 4 : ℝ) * (2 ^ (k + 1) : ℕ)⌉₊) (2 ^ (k + 1))).image stepFn)
      (stepFn (2 ^ k)) (Finset.mem_image_of_mem stepFn hmem)
    dsimp only [stepFn] at hmax
    rw [show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega] at hmax
    linarith [ih (b := b - 1) (by omega), ih (b := b) (by omega),
      show ((2 : ℝ) ^ (k + 2)) = 2 * (2 : ℝ) ^ (k + 1) by ring]

/-- Exponential-blowup counterexample for the constant convex function `f = 1, g = 1` at
`A = 1, B = 1, ε = 1 / 4, a = 1024, b = 11`: every printed hypothesis on `(0, ∞)` holds, yet
`twoVarRecurrenceLiteral` is at least `2047` while `f(2a) g(b) log_{4/3}(1024) · 11 < 275`. -/
theorem twoVarRecurrenceLiteral_counterexample_const :
    let f : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let ε : ℝ := 1 / 4
    MonotoneOn f (Set.Ioi 0) ∧ (∀ x > 0, 0 ≤ f x) ∧ ConvexOn ℝ (Set.Ioi 0) f ∧
      MonotoneOn g (Set.Ioi 0) ∧ (∀ y > 0, 0 ≤ g y) ∧ (0 < ε ∧ ε < 1 / 2) ∧
      2047 ≤ twoVarRecurrenceLiteral f g ε 1 1 1024 11 ∧
      f (2 * (1024 : ℕ)) * g (11 : ℕ) * Real.logb (1 / (1 - ε)) (1024 : ℕ) * (11 : ℕ) <
        twoVarRecurrenceLiteral f g ε 1 1 1024 11 := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) :=
    ⟨convex_Ioi 0, fun _ _ _ _ a b _ _ hab ↦ by simp only [smul_eq_mul]; linarith⟩
  have hlow : (2047 : ℝ) ≤
      twoVarRecurrenceLiteral (fun _ ↦ 1) (fun _ ↦ 1) (1 / 4) 1 1 1024 11 := by
    have h10 := twoVarRecurrenceLiteral_const_lower 10 (b := 11) le_rfl
    norm_num at h10 ⊢; exact h10
  have hlog : Real.logb (1 / (1 - (1 / 4 : ℝ))) (1024 : ℕ) < 25 := by
    rw [show (1 / (1 - (1 / 4 : ℝ))) = 4 / 3 by norm_num]
    refine (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr ?_
    rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨monotoneOn_const, fun _ _ ↦ zero_le_one, hconv, monotoneOn_const,
    fun _ _ ↦ zero_le_one, ⟨by norm_num, by norm_num⟩, hlow, ?_⟩
  push_cast; linarith

/-- Repaired two-variable splitting recurrence `T(a, b)` matching recursive algorithms that make
no second call on an empty factor (`T(0, b) = 0`), return `g b` for `1 ≤ a ≤ A`, return `f a`
for `A < a` and `b ≤ B`, and otherwise maximize `T(a', b - 1) + T(a - a', b)` over integer
`a' ∈ [max 1 ⌈ε a⌉, a]`. -/
noncomputable def twoVarRecurrence (f : ℝ → ℝ) (g : ℕ → ℝ) (ε : ℝ) (A B : ℕ) : ℕ → ℕ → ℝ
  | a, b =>
    if a = 0 then 0
    else if a ≤ A then g b
    else if b ≤ B then f a
    else if hI : (Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).Nonempty then
      f a * g b +
        ((Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).attach.image fun x ↦
          twoVarRecurrence f g ε A B x.1 (b - 1) +
            twoVarRecurrence f g ε A B (a - x.1) b).max' (hI.attach.image _)
    else f a * g b
termination_by a b => a + b
decreasing_by
  · have hx := Finset.mem_Icc.mp x.2; omega
  · have hx := Finset.mem_Icc.mp x.2; have := le_trans (le_max_left 1 _) hx.1; omega

@[simp]
theorem twoVarRecurrence_zero_left (f : ℝ → ℝ) (g : ℕ → ℝ) (ε : ℝ) (A B b : ℕ) :
    twoVarRecurrence f g ε A B 0 b = 0 := by
  rw [twoVarRecurrence]; simp

/-- Unfolding equation for `twoVarRecurrence` when `1 ≤ a ≤ A`. -/
theorem twoVarRecurrence_le_A (f : ℝ → ℝ) (g : ℕ → ℝ) (ε : ℝ) {A B a : ℕ} (b : ℕ)
    (ha0 : 1 ≤ a) (ha : a ≤ A) :
    twoVarRecurrence f g ε A B a b = g b := by
  rw [twoVarRecurrence]; simp [show a ≠ 0 by omega, ha]

/-- Unfolding equation for `twoVarRecurrence` when `A < a` and `b ≤ B`. -/
theorem twoVarRecurrence_le_B (f : ℝ → ℝ) (g : ℕ → ℝ) (ε : ℝ) {A B a b : ℕ}
    (ha : A < a) (hb : b ≤ B) :
    twoVarRecurrence f g ε A B a b = f a := by
  rw [twoVarRecurrence]; simp [show a ≠ 0 by omega, not_le.mpr ha, hb]

/-- Unfolding equation for `twoVarRecurrence` when `A < a`, `B < b`, and `ε ≤ 1`. -/
theorem twoVarRecurrence_gt (f : ℝ → ℝ) (g : ℕ → ℝ) {ε : ℝ} {A B a b : ℕ}
    (hε : ε ≤ 1) (ha : A < a) (hb : B < b) :
    twoVarRecurrence f g ε A B a b =
      f a * g b +
        ((Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).image fun a' ↦
          twoVarRecurrence f g ε A B a' (b - 1) +
            twoVarRecurrence f g ε A B (a - a') b).max'
          ((nonempty_Icc_ceil_mul hε (by omega)).image _) := by
  rw [twoVarRecurrence]
  have hI := nonempty_Icc_ceil_mul hε (by omega : 1 ≤ a)
  simp only [show a ≠ 0 by omega, not_le.mpr ha, not_le.mpr hb, hI, ↓reduceIte, ↓reduceDIte]
  congr 2; ext y; simp

/-- Every convex function `f : ℝ → ℝ` on `[0, ∞)` satisfying `f 0 ≤ 0` is superadditive on
`[0, ∞)`. -/
theorem superadditive_of_convexOn_Ici_of_nonpos_zero {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : f 0 ≤ 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f x + f y ≤ f (x + y) := by
  rcases (add_nonneg hx hy).eq_or_lt with hxy0 | hxy_pos
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    rw [add_zero]; linarith
  · have hmem_xy : x + y ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hxy_pos.le
    have hmem_0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have hwx : 0 ≤ x / (x + y) := div_nonneg hx hxy_pos.le
    have hwy : 0 ≤ y / (x + y) := div_nonneg hy hxy_pos.le
    have hw_sum : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hxy_pos.ne']
    have h1 := hf.2 hmem_xy hmem_0 hwx hwy hw_sum
    have h2 := hf.2 hmem_xy hmem_0 hwy hwx (by linarith)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hxy_pos.ne'] at h1 h2
    linarith [mul_nonpos_of_nonneg_of_nonpos hwx hf0, mul_nonpos_of_nonneg_of_nonpos hwy hf0,
      show x / (x + y) * f (x + y) + y / (x + y) * f (x + y) = f (x + y) by
        rw [← add_mul, hw_sum, one_mul]]

private lemma le_mul_of_one_le_right' {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) : x ≤ x * y := by
  simpa using mul_le_mul_of_nonneg_left hy hx

private lemma le_mul_of_one_le_left' {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) : y ≤ x * y := by
  simpa using mul_le_mul_of_nonneg_right hx hy

/-- Sharp upper bound for the repaired two-variable recurrence `twoVarRecurrence`: under
monotonicity, superadditivity of `f` on `[0, ∞)`, and `1 ≤ f 1`, `1 ≤ g 1`, every `1 ≤ a` and
`1 ≤ b` satisfies
`twoVarRecurrence f g ε A B a b ≤ f (2a) * g b * (log_{1/(1-ε)}(a) + 1) * b`. -/
theorem twoVarRecurrence_le {f : ℝ → ℝ} {g : ℕ → ℝ} {ε : ℝ} {A B : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hB : 1 ≤ B)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_super : ∀ x ≥ 0, ∀ y ≥ 0, f x + f y ≤ f (x + y))
    (hf1 : 1 ≤ f 1) (hg_mono : ∀ b₁ b₂, 1 ≤ b₁ → b₁ ≤ b₂ → g b₁ ≤ g b₂) (hg1 : 1 ≤ g 1) :
    ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      twoVarRecurrence f g ε A B a b ≤
        f (2 * (a : ℝ)) * g b * (Real.logb (1 / (1 - ε)) (a : ℝ) + 1) * (b : ℝ) := by
  set β : ℝ := 1 / (1 - ε)
  have hβ : 1 < β := by dsimp [β]; rw [lt_div_iff₀ (by linarith)]; linarith
  suffices hmain : ∀ s : ℕ, ∀ {a b : ℕ}, a + b ≤ s → 1 ≤ a → 1 ≤ b →
      twoVarRecurrence f g ε A B a b ≤
        f (2 * (a : ℝ)) * g b * (Real.logb β (a : ℝ) + 1) * (b : ℝ) by
    intro a b ha hb; exact hmain (a + b) le_rfl ha hb
  intro s; induction s with
  | zero => intro a b hs ha _; omega
  | succ s ih =>
    intro a b hs ha hb
    have ha_r : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb_r : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hlog_ge : 1 ≤ Real.logb β a + 1 := by linarith [Real.logb_nonneg hβ ha_r]
    have hg_ge : 1 ≤ g b := le_trans hg1 (hg_mono 1 b le_rfl hb)
    have hfa_ge : 1 ≤ f a :=
      le_trans hf1 (hf_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) ha_r)
    have hf2a_ge_fa : f a ≤ f (2 * a) :=
      hf_mono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hf2a_ge : 1 ≤ f (2 * a) := le_trans hfa_ge hf2a_ge_fa
    by_cases haA : a ≤ A
    · rw [twoVarRecurrence_le_A f g ε b ha haA]
      exact le_trans (le_mul_of_one_le_left' hf2a_ge (by linarith))
        (le_trans (le_mul_of_one_le_right' (mul_nonneg (by linarith) (by linarith)) hlog_ge)
          (le_mul_of_one_le_right'
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hb_r))
    · have ha_gt : A < a := not_le.mp haA
      by_cases hbB : b ≤ B
      · rw [twoVarRecurrence_le_B f g ε ha_gt hbB]
        exact le_trans hf2a_ge_fa (le_trans (le_mul_of_one_le_right' (by linarith) hg_ge)
          (le_trans (le_mul_of_one_le_right' (mul_nonneg (by linarith) (by linarith)) hlog_ge)
            (le_mul_of_one_le_right'
              (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hb_r)))
      · have hb_gt : B < b := not_le.mp hbB
        rw [twoVarRecurrence_gt f g (by linarith) ha_gt hb_gt]
        suffices hbranch : ∀ a' ∈ Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a,
            f a * g b + (twoVarRecurrence f g ε A B a' (b - 1) +
              twoVarRecurrence f g ε A B (a - a') b) ≤
              f (2 * a) * g b * (Real.logb β a + 1) * b by
          have hmax_le :
              ((Finset.Icc (max 1 ⌈ε * (a : ℝ)⌉₊) a).image fun a' ↦
                twoVarRecurrence f g ε A B a' (b - 1) +
                  twoVarRecurrence f g ε A B (a - a') b).max'
                ((nonempty_Icc_ceil_mul (by linarith) ha).image _) ≤
                f (2 * a) * g b * (Real.logb β a + 1) * b - f a * g b := by
            refine Finset.max'_le _ _ _ fun y hy ↦ ?_
            rcases Finset.mem_image.mp hy with ⟨a', ha', rfl⟩; linarith [hbranch a' ha']
          linarith
        intro a' ha'_mem
        obtain ⟨ha'_lo, ha'_hi⟩ := Finset.mem_Icc.mp ha'_mem
        have ha'1 : 1 ≤ a' := le_trans (le_max_left 1 _) ha'_lo
        have ha'_eps : ε * a ≤ a' := Nat.ceil_le.mp (le_trans (le_max_right 1 _) ha'_lo)
        have hbm1_cast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        have hg_bm1 : g (b - 1) ≤ g b := hg_mono (b - 1) b (by omega) (by omega)
        rcases ha'_hi.eq_or_lt with ha'_eq | ha'_lt
        · rw [ha'_eq, Nat.sub_self, twoVarRecurrence_zero_left, add_zero]
          have hih1 := ih (by omega) ha (by omega : 1 ≤ b - 1)
          rw [hbm1_cast] at hih1
          have hstep1 :
              f (2 * a) * g (b - 1) * (Real.logb β a + 1) * ((b : ℝ) - 1) ≤
                f (2 * a) * g b * (Real.logb β a + 1) * ((b : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_bm1 (by linarith))
                (by linarith)) (by linarith : 0 ≤ (b : ℝ) - 1)
          have hgap : f a * g b ≤ f (2 * a) * g b * (Real.logb β a + 1) :=
            le_trans (mul_le_mul_of_nonneg_right hf2a_ge_fa (by linarith))
              (le_mul_of_one_le_right' (mul_nonneg (by linarith) (by linarith)) hlog_ge)
          linarith [show f (2 * a) * g b * (Real.logb β a + 1) * ((b : ℝ) - 1) =
            f (2 * a) * g b * (Real.logb β a + 1) * b -
              f (2 * a) * g b * (Real.logb β a + 1) by ring]
        · have hsub1 : 1 ≤ a - a' := by omega
          have hih1 := ih (by omega) ha'1 (by omega : 1 ≤ b - 1)
          have hih2 := ih (by omega) hsub1 hb
          rw [hbm1_cast] at hih1
          have ha'_r : (1 : ℝ) ≤ a' := by exact_mod_cast ha'1
          have hsub_r : (1 : ℝ) ≤ ((a - a' : ℕ) : ℝ) := by exact_mod_cast hsub1
          have hf2a'_ge : 1 ≤ f (2 * a') := le_trans hf1
            (hf_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) (by linarith))
          have hf2sub_ge : 1 ≤ f (2 * ((a - a' : ℕ) : ℝ)) := le_trans hf1
            (hf_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) (by linarith))
          have hlog_a' : Real.logb β a' ≤ Real.logb β a :=
            Real.logb_le_logb_of_le hβ (by linarith) (by exact_mod_cast ha'_hi)
          have hterm1 : twoVarRecurrence f g ε A B a' (b - 1) ≤
              f (2 * a') * g b * (Real.logb β a + 1) * b - f (2 * a') * g b := by
            have hmono1 :
                f (2 * a') * g (b - 1) * (Real.logb β a' + 1) * ((b : ℝ) - 1) ≤
                  f (2 * a') * g b * (Real.logb β a + 1) * ((b : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hg_bm1 (by linarith)) (by linarith)
                  (by linarith [Real.logb_nonneg hβ ha'_r])
                  (mul_nonneg (by linarith) (by linarith))) (by linarith)
            have hdrop := le_mul_of_one_le_right'
              (show 0 ≤ f (2 * a') * g b from mul_nonneg (by linarith) (by linarith)) hlog_ge
            linarith [show f (2 * a') * g b * (Real.logb β a + 1) * ((b : ℝ) - 1) =
              f (2 * a') * g b * (Real.logb β a + 1) * b -
                f (2 * a') * g b * (Real.logb β a + 1) by ring]
          have hlog_sub : Real.logb β ((a - a' : ℕ) : ℝ) + 1 ≤ Real.logb β a := by
            have hsub_le : ((a - a' : ℕ) : ℝ) ≤ (a : ℝ) / β := by
              rw [Nat.cast_sub ha'_hi, show (a : ℝ) / β = (1 - ε) * a by
                dsimp [β]; rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]]
              linarith
            have hle := Real.logb_le_logb_of_le hβ (by linarith) hsub_le
            rw [Real.logb_div (by linarith) (by linarith), Real.logb_self_eq_one hβ] at hle
            linarith
          have hterm2 : twoVarRecurrence f g ε A B (a - a') b ≤
              f (2 * ((a - a' : ℕ) : ℝ)) * g b * (Real.logb β a + 1) * b -
                f (2 * ((a - a' : ℕ) : ℝ)) * g b := by
            have hmul_b : (Real.logb β ((a - a' : ℕ) : ℝ) + 1) * b ≤
                (Real.logb β a + 1) * b - 1 := by
              linarith [mul_le_mul_of_nonneg_right hlog_sub (show (0 : ℝ) ≤ b by linarith)]
            have hmul2 := mul_le_mul_of_nonneg_left hmul_b
              (show 0 ≤ f (2 * ((a - a' : ℕ) : ℝ)) * g b from
                mul_nonneg (by linarith) (by linarith))
            linarith [show f (2 * ((a - a' : ℕ) : ℝ)) * g b * ((Real.logb β a + 1) * b - 1) =
              f (2 * ((a - a' : ℕ) : ℝ)) * g b * (Real.logb β a + 1) * b -
                f (2 * ((a - a' : ℕ) : ℝ)) * g b by ring]
          have hsum_up : f (2 * a') + f (2 * ((a - a' : ℕ) : ℝ)) ≤ f (2 * a) := by
            have hsup := hf_super (2 * a') (by linarith) (2 * ((a - a' : ℕ) : ℝ)) (by linarith)
            rwa [show 2 * (a' : ℝ) + 2 * ((a - a' : ℕ) : ℝ) = 2 * a by
              rw [Nat.cast_sub ha'_hi]; ring] at hsup
          have hsum_lo : f a ≤ f (2 * a') + f (2 * ((a - a' : ℕ) : ℝ)) := by
            by_cases hhalf : (a : ℝ) ≤ 2 * a'
            · linarith [hf_mono (Set.mem_Ici.mpr (by linarith))
                (Set.mem_Ici.mpr (by linarith)) hhalf]
            · have hhalf' : (a : ℝ) ≤ 2 * ((a - a' : ℕ) : ℝ) := by
                rw [Nat.cast_sub ha'_hi]; linarith
              linarith [hf_mono (Set.mem_Ici.mpr (by linarith))
                (Set.mem_Ici.mpr (by linarith)) hhalf']
          have hup_mul := mul_le_mul_of_nonneg_right hsum_up
            (show 0 ≤ g b * (Real.logb β a + 1) * b from
              mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
          have hlo_mul := mul_le_mul_of_nonneg_right hsum_lo (show 0 ≤ g b by linarith)
          linarith [show (f (2 * a') + f (2 * ((a - a' : ℕ) : ℝ))) *
              (g b * (Real.logb β a + 1) * b) =
              f (2 * a') * g b * (Real.logb β a + 1) * b +
                f (2 * ((a - a' : ℕ) : ℝ)) * g b * (Real.logb β a + 1) * b by ring,
            show f (2 * a) * (g b * (Real.logb β a + 1) * b) =
              f (2 * a) * g b * (Real.logb β a + 1) * b by ring,
            show (f (2 * a') + f (2 * ((a - a' : ℕ) : ℝ))) * g b =
              f (2 * a') * g b + f (2 * ((a - a' : ℕ) : ℝ)) * g b by ring]

/-- Convex-function specialization of `twoVarRecurrence_le` for `ConvexOn ℝ (Set.Ici 0) f` with
`f 0 ≤ 0`. -/
theorem twoVarRecurrence_le_of_convexOn {f : ℝ → ℝ} {g : ℕ → ℝ} {ε : ℝ} {A B : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hB : 1 ≤ B)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf0 : f 0 ≤ 0)
    (hf1 : 1 ≤ f 1) (hg_mono : ∀ b₁ b₂, 1 ≤ b₁ → b₁ ≤ b₂ → g b₁ ≤ g b₂) (hg1 : 1 ≤ g 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    twoVarRecurrence f g ε A B a b ≤
      f (2 * (a : ℝ)) * g b * (Real.logb (1 / (1 - ε)) (a : ℝ) + 1) * (b : ℝ) :=
  twoVarRecurrence_le hε0 hε1 hB hf_mono
    (fun _ hx _ hy ↦ superadditive_of_convexOn_Ici_of_nonpos_zero hf_conv hf0 hx hy)
    hf1 hg_mono hg1 ha hb

/-- Base-change upper bound `log_{1/(1-ε)}(a) ≤ (1 / ε) * log a` for `0 < ε < 1` and `1 ≤ a`. -/
theorem logb_one_div_one_sub_le {ε : ℝ} {a : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1) (ha : 1 ≤ a) :
    Real.logb (1 / (1 - ε)) (a : ℝ) ≤ (1 / ε) * Real.log (a : ℝ) := by
  have h1sub : 0 < 1 - ε := by linarith
  have hlog_a : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hexp : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hlog_le : Real.log (1 - ε) ≤ -ε := by
    simpa [Real.log_exp] using Real.log_le_log h1sub hexp
  rw [Real.logb, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left hlog_a hε0 (by rw [one_div, Real.log_inv]; linarith)

end TwoVarRecurrence

end Papers.arxiv_2511_10851
