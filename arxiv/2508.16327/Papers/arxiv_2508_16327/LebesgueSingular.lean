module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Mitrea, Alef E. Sterk, "Singular
   functions obtained via random function iteration", arXiv:2508.16327 (v1),
   https://arxiv.org/abs/2508.16327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16327.EscapeProbability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Monotone

/-!
# Lebesgue Singular Functions via Random Function Iteration

This module formalizes Section 3.2 of Mitrea and Sterk (`arXiv:2508.16327v1`): the Lebesgue
singular function family obtained by setting $a = b = 1/2$ in Equation (6), yielding the affine
maps $f_0(x) = 2x$ and $f_1(x) = 2x - 1$ and the functional equation
$$F_p(x) = p F_p(2x) + (1 - p) F_p(2x - 1).$$
For $p = 1/2$, $F_{1/2}$ is the piecewise linear ramp on $[0, 1]$, whereas for $p \in (0, 1)$
with $p \neq 1/2$, $F_p$ is strictly increasing on $[0, 1]$ (having no intervals of constancy)
and satisfies $F_p'(x) = 0$ for Lebesgue-almost every $x \in \mathbb{R}$.

## Main definitions

* `Papers.arxiv_2508_16327.lebesgueMapZero`, `Papers.arxiv_2508_16327.lebesgueMapOne`: the
  doubling maps $f_0(x) = 2x$ and $f_1(x) = 2x - 1$.
* `Papers.arxiv_2508_16327.lebesgueDyadicDiffQuot`: dyadic difference quotient
  $\Delta_n(p, k) = 2^n (F_p((k + 1)/2^n) - F_p(k/2^n))$.

## Main results

* `Papers.arxiv_2508_16327.isRfiPair_lebesgue`,
  `Papers.arxiv_2508_16327.lebesgueMapZero_one_sub_add_lebesgueMapOne`: verification of
  `(A1)–(A4)` with $a = b = 1/2$ and $s = 2$.
* `Papers.arxiv_2508_16327.escapeProb_lebesgue_functional_eq`,
  `Papers.arxiv_2508_16327.escapeProb_lebesgue_one_sub`: self-similarity functional equation
  $F_p(x) = p F_p(2x) + (1 - p) F_p(2x - 1)$ and reflection symmetry
  $F_p(1 - x) = 1 - F_{1 - p}(x)$.
* `Papers.arxiv_2508_16327.escapeProb_lebesgue_half_eq`: explicit piecewise linear formula for
  $F_{1/2}$.
* `Papers.arxiv_2508_16327.escapeProb_lebesgue_dyadic_sub_pos`,
  `Papers.arxiv_2508_16327.lebesgueDyadicDiffQuot_succ_two_mul`,
  `Papers.arxiv_2508_16327.lebesgueDyadicDiffQuot_succ_two_mul_add_one`: strict positivity of
  dyadic increments and binary scaling recurrences for $\Delta_n(p, k)$.
* `Papers.arxiv_2508_16327.strictMonoOn_escapeProb_lebesgue`,
  `Papers.arxiv_2508_16327.not_constOn_escapeProb_lebesgue`: strict monotonicity on $[0, 1]$ and
  absence of constancy intervals for $0 < p < 1$.
* `Papers.arxiv_2508_16327.ae_hasDerivAt_escapeProb_lebesgue`: almost everywhere zero derivative
  $F_p'(x) = 0$ when $0 < p < 1$ and $p \neq 1/2$.

## Source correspondence

* Section 3.2 (Lebesgue singular functions, `fig:plot2`) of `singular-functions-arXiv-v1.tex`
  (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2508_16327

/-- Left affine map $f_0(x) = 2x$ for the Lebesgue singular function family (Section 3.2 of
Mitrea–Sterk). -/
def lebesgueMapZero (x : ℝ) : ℝ :=
  2 * x

lemma lebesgueMapZero_def : lebesgueMapZero = fun x : ℝ ↦ 2 * x := by
  unfold lebesgueMapZero
  rfl

@[simp]
lemma lebesgueMapZero_apply (x : ℝ) : lebesgueMapZero x = 2 * x := by
  unfold lebesgueMapZero
  rfl

/-- Right affine map $f_1(x) = 2x - 1$ for the Lebesgue singular function family (Section 3.2 of
Mitrea–Sterk). -/
def lebesgueMapOne (x : ℝ) : ℝ :=
  2 * x - 1

lemma lebesgueMapOne_def : lebesgueMapOne = fun x : ℝ ↦ 2 * x - 1 := by
  unfold lebesgueMapOne
  rfl

@[simp]
lemma lebesgueMapOne_apply (x : ℝ) : lebesgueMapOne x = 2 * x - 1 := by
  unfold lebesgueMapOne
  rfl

/-- The maps $f_0(x) = 2x$ and $f_1(x) = 2x - 1$ satisfy standing conditions `(A1)–(A3)` with
parameters $a = b = 1/2$ and $s = 2$. -/
theorem isRfiPair_lebesgue : IsRfiPair lebesgueMapZero lebesgueMapOne where
  continuous_zero := by
    rw [lebesgueMapZero_def]
    exact continuous_const.mul continuous_id
  continuous_one := by
    rw [lebesgueMapOne_def]
    exact (continuous_const.mul continuous_id).sub continuous_const
  strictMono_zero := fun x y hxy ↦ by simp; linarith
  strictMono_one := fun x y hxy ↦ by simp; linarith
  exists_params := by
    refine ⟨1 / 2, 1 / 2, 2, ?_⟩
    refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · simp; norm_num
    · intro x hx; simp
    · intro x hx; simp; linarith
    · intro x hx; simp; linarith
    · intro x hx; simp; linarith

/-- The maps $f_0(x) = 2x$ and $f_1(x) = 2x - 1$ satisfy reflection symmetry `(A4)`:
$f_0(1 - x) + f_1(x) = 1$. -/
theorem lebesgueMapZero_one_sub_add_lebesgueMapOne (x : ℝ) :
    lebesgueMapZero (1 - x) + lebesgueMapOne x = 1 := by
  simp
  ring

/-- The maps $f_0(x) = 2x$ and $f_1(x) = 2x - 1$ satisfy reflection symmetry `(A4)`. -/
theorem isSymmetricRfiPair_lebesgue :
    IsSymmetricRfiPair lebesgueMapZero lebesgueMapOne :=
  lebesgueMapZero_one_sub_add_lebesgueMapOne

/-- Functional equation $F_p(x) = p F_p(2x) + (1 - p) F_p(2x - 1)$ for the Lebesgue singular
function family (Section 3.2 of Mitrea–Sterk). -/
theorem escapeProb_lebesgue_functional_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    escapeProb lebesgueMapZero lebesgueMapOne p x =
      p * escapeProb lebesgueMapZero lebesgueMapOne p (2 * x) +
        (1 - p) * escapeProb lebesgueMapZero lebesgueMapOne p (2 * x - 1) := by
  simpa using isRfiPair_lebesgue.escapeProb_functional_eq hp0 hp1 x

/-- Reflection symmetry $F_p(1 - x) = 1 - F_{1 - p}(x)$ for the Lebesgue singular function
family when $0 < p < 1$. -/
theorem escapeProb_lebesgue_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    escapeProb lebesgueMapZero lebesgueMapOne p (1 - x) =
      1 - escapeProb lebesgueMapZero lebesgueMapOne (1 - p) x := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  let G : ℝ → ℝ := fun y ↦ 1 - escapeProb lebesgueMapZero lebesgueMapOne (1 - p) (1 - y)
  have hG : G = escapeProb lebesgueMapZero lebesgueMapOne p := by
    refine isRfiPair_lebesgue.eq_escapeProb_of_fixedPt hp0 hp1
      ⟨1, fun y ↦ ?_⟩ (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y ↦ ?_)
    · dsimp only [G]
      have h0 := escapeProb_nonneg lebesgueMapZero lebesgueMapOne (1 - p) (1 - y)
      have h1 := escapeProb_le_one lebesgueMapZero lebesgueMapOne (1 - p) (1 - y)
      rw [abs_le]
      constructor <;> linarith
    · dsimp only [G]
      rw [isRfiPair_lebesgue.escapeProb_of_one_le hq0 hq1 (by linarith)]
      ring
    · dsimp only [G]
      rw [isRfiPair_lebesgue.escapeProb_of_nonpos (1 - p) (by linarith)]
      ring
    · rw [rfiBellmanFun_def, lebesgueMapZero_apply, lebesgueMapOne_apply]
      dsimp only [G]
      have hfeq := escapeProb_lebesgue_functional_eq hq0.le hq1.le (1 - y)
      have h1 : 2 * (1 - y) = 1 - (2 * y - 1) := by ring
      have h2 : 2 * (1 - y) - 1 = 1 - 2 * y := by ring
      rw [h2, h1] at hfeq
      linarith
  have hGx := congrFun hG (1 - x)
  dsimp only [G] at hGx
  rw [sub_sub_cancel] at hGx
  exact hGx.symm

/-- For $p = 1/2$, $F_{1/2}$ is the piecewise linear function equal to $0$ on $(-\infty, 0)$,
$x$ on $[0, 1]$, and $1$ on $(1, \infty)$ (Section 3.2 of Mitrea–Sterk). -/
theorem escapeProb_lebesgue_half_eq (x : ℝ) :
    escapeProb lebesgueMapZero lebesgueMapOne (1 / 2) x =
      if x < 0 then 0 else if x ≤ 1 then x else 1 := by
  let G : ℝ → ℝ := fun y ↦ if y < 0 then 0 else if y ≤ 1 then y else 1
  have hG : G = escapeProb lebesgueMapZero lebesgueMapOne (1 / 2) := by
    refine isRfiPair_lebesgue.eq_escapeProb_of_fixedPt (by norm_num) (by norm_num)
      ⟨1, fun y ↦ ?_⟩ (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y ↦ ?_)
    · dsimp only [G]
      split_ifs with h1 h2 <;> norm_num
      rw [abs_of_nonneg (not_lt.mp h1)]
      exact h2
    · dsimp only [G]
      split_ifs with h1 h2
      · rfl
      · linarith
      · linarith
    · dsimp only [G]
      split_ifs with h1 h2
      · linarith
      · linarith
      · rfl
    · rw [rfiBellmanFun_def, lebesgueMapZero_apply, lebesgueMapOne_apply]
      dsimp only [G]
      split_ifs <;> linarith
  exact (congrFun hG x).symm

/-- Dyadic difference quotient $\Delta_n(p, k) = 2^n (F_p((k + 1)/2^n) - F_p(k/2^n))$. -/
noncomputable def lebesgueDyadicDiffQuot (p : ℝ) (n k : ℕ) : ℝ :=
  (2 : ℝ) ^ n *
    (escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) -
      escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n))

lemma lebesgueDyadicDiffQuot_def (p : ℝ) (n k : ℕ) :
    lebesgueDyadicDiffQuot p n k =
      (2 : ℝ) ^ n *
        (escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) -
          escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n)) := by
  unfold lebesgueDyadicDiffQuot
  rfl

@[simp]
lemma lebesgueDyadicDiffQuot_apply (p : ℝ) (n k : ℕ) :
    lebesgueDyadicDiffQuot p n k =
      (2 : ℝ) ^ n *
        (escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) -
          escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n)) := by
  unfold lebesgueDyadicDiffQuot
  rfl

private lemma escapeProb_lebesgue_eq_mul_of_le_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℝ} (hx : x ≤ 1 / 2) :
    escapeProb lebesgueMapZero lebesgueMapOne p x =
      p * escapeProb lebesgueMapZero lebesgueMapOne p (2 * x) := by
  have h2x1 : escapeProb lebesgueMapZero lebesgueMapOne p (2 * x - 1) = 0 :=
    isRfiPair_lebesgue.escapeProb_of_nonpos p (by linarith)
  rw [escapeProb_lebesgue_functional_eq hp0.le hp1.le x, h2x1]
  ring

private lemma escapeProb_lebesgue_eq_add_mul_of_half_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℝ} (hx : 1 / 2 ≤ x) :
    escapeProb lebesgueMapZero lebesgueMapOne p x =
      p + (1 - p) * escapeProb lebesgueMapZero lebesgueMapOne p (2 * x - 1) := by
  have h2x : escapeProb lebesgueMapZero lebesgueMapOne p (2 * x) = 1 :=
    isRfiPair_lebesgue.escapeProb_of_one_le hp0 hp1 (by linarith)
  rw [escapeProb_lebesgue_functional_eq hp0.le hp1.le x, h2x]
  ring

private lemma lebesgueDyadicDiffQuot_succ_left_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    lebesgueDyadicDiffQuot p (n + 1) k = (2 * p) * lebesgueDyadicDiffQuot p n k := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hk_real : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt hk
  have hx0 : (k : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ', div_le_div_iff₀ (mul_pos zero_lt_two h2n_pos) zero_lt_two]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx1 : ((k : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ', div_le_div_iff₀ (mul_pos zero_lt_two h2n_pos) zero_lt_two]
    linarith
  have h2x0 : 2 * ((k : ℝ) / (2 : ℝ) ^ (n + 1)) = (k : ℝ) / (2 : ℝ) ^ n := by
    rw [pow_succ']; field_simp
  have h2x1 : 2 * (((k : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [pow_succ']; field_simp
  rw [lebesgueDyadicDiffQuot_apply, lebesgueDyadicDiffQuot_apply,
    escapeProb_lebesgue_eq_mul_of_le_half hp0 hp1 hx1,
    escapeProb_lebesgue_eq_mul_of_le_half hp0 hp1 hx0, h2x1, h2x0, pow_succ']
  ring

private lemma lebesgueDyadicDiffQuot_succ_right_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n k : ℕ) :
    lebesgueDyadicDiffQuot p (n + 1) (2 ^ n + k) =
      (2 * (1 - p)) * lebesgueDyadicDiffQuot p n k := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hx0 : 1 / 2 ≤ ((2 ^ n + k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ', div_le_div_iff₀ zero_lt_two (mul_pos zero_lt_two h2n_pos)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx1 : 1 / 2 ≤ (((2 ^ n + k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := by
    push_cast
    rw [pow_succ', div_le_div_iff₀ zero_lt_two (mul_pos zero_lt_two h2n_pos)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2x0 : 2 * (((2 ^ n + k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) - 1 = (k : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    rw [pow_succ']
    field_simp
    ring
  have h2x1 : 2 * ((((2 ^ n + k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) - 1 =
      ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    push_cast
    rw [pow_succ']
    field_simp
    ring
  rw [lebesgueDyadicDiffQuot_apply, lebesgueDyadicDiffQuot_apply,
    escapeProb_lebesgue_eq_add_mul_of_half_le hp0 hp1 hx1,
    escapeProb_lebesgue_eq_add_mul_of_half_le hp0 hp1 hx0,
    h2x1, h2x0, pow_succ']
  ring

private lemma lebesgueDyadicDiffQuot_pair_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) {k : ℕ}, k < 2 ^ n →
      p * lebesgueDyadicDiffQuot p (n + 1) (2 * k + 1) =
        (1 - p) * lebesgueDyadicDiffQuot p (n + 1) (2 * k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have h0 := lebesgueDyadicDiffQuot_succ_left_half hp0 hp1 0 zero_lt_one
    have h1 := lebesgueDyadicDiffQuot_succ_right_half hp0 hp1 0 0
    simp only [Nat.mul_zero, zero_add, add_zero, pow_zero] at h0 h1 ⊢
    rw [h0, h1]
    ring
  | succ m ih =>
    intro k hk
    rcases lt_or_ge k (2 ^ m) with hlt | hge
    · have hk0 : 2 * k < 2 ^ (m + 1) := by rw [pow_succ']; omega
      have hk1 : 2 * k + 1 < 2 ^ (m + 1) := by rw [pow_succ']; omega
      rw [lebesgueDyadicDiffQuot_succ_left_half hp0 hp1 (m + 1) hk0,
        lebesgueDyadicDiffQuot_succ_left_half hp0 hp1 (m + 1) hk1]
      linear_combination (2 * p) * ih hlt
    · have hj : k - 2 ^ m < 2 ^ m := by rw [pow_succ'] at hk; omega
      have h2k_eq : 2 * k = 2 ^ (m + 1) + 2 * (k - 2 ^ m) := by
        rw [pow_succ']; omega
      have h2k1_eq : 2 * k + 1 = 2 ^ (m + 1) + (2 * (k - 2 ^ m) + 1) := by
        rw [pow_succ']; omega
      rw [h2k1_eq, h2k_eq,
        lebesgueDyadicDiffQuot_succ_right_half hp0 hp1 (m + 1) (2 * (k - 2 ^ m) + 1),
        lebesgueDyadicDiffQuot_succ_right_half hp0 hp1 (m + 1) (2 * (k - 2 ^ m))]
      linear_combination (2 * (1 - p)) * ih hj

private lemma lebesgueDyadicDiffQuot_pair_sum (p : ℝ) (n k : ℕ) :
    lebesgueDyadicDiffQuot p (n + 1) (2 * k) + lebesgueDyadicDiffQuot p (n + 1) (2 * k + 1) =
      2 * lebesgueDyadicDiffQuot p n k := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hx0 : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ']; field_simp
  have hx2 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ']; field_simp; ring
  have hx1 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
      ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    push_cast; ring
  rw [lebesgueDyadicDiffQuot_apply, lebesgueDyadicDiffQuot_apply,
    lebesgueDyadicDiffQuot_apply, hx0, hx2, hx1, pow_succ']
  ring

/-- Left child scaling recurrence $\Delta_{n+1}(p, 2k) = 2p\,\Delta_n(p, k)$ for $0 < p < 1$
and $k < 2^n$. -/
theorem lebesgueDyadicDiffQuot_succ_two_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    lebesgueDyadicDiffQuot p (n + 1) (2 * k) = (2 * p) * lebesgueDyadicDiffQuot p n k := by
  have hratio := lebesgueDyadicDiffQuot_pair_ratio hp0 hp1 n hk
  have hsum := lebesgueDyadicDiffQuot_pair_sum p n k
  linear_combination p * hsum - hratio

/-- Right child scaling recurrence $\Delta_{n+1}(p, 2k + 1) = 2(1 - p)\,\Delta_n(p, k)$ for
$0 < p < 1$ and $k < 2^n$. -/
theorem lebesgueDyadicDiffQuot_succ_two_mul_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    lebesgueDyadicDiffQuot p (n + 1) (2 * k + 1) =
      (2 * (1 - p)) * lebesgueDyadicDiffQuot p n k := by
  have hratio := lebesgueDyadicDiffQuot_pair_ratio hp0 hp1 n hk
  have hsum := lebesgueDyadicDiffQuot_pair_sum p n k
  linear_combination (1 - p) * hsum + hratio

/-- Every dyadic difference quotient $\Delta_n(p, k)$ is strictly positive when $0 < p < 1$ and
$k < 2^n$. -/
theorem lebesgueDyadicDiffQuot_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) {k : ℕ}, k < 2 ^ n → 0 < lebesgueDyadicDiffQuot p n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [lebesgueDyadicDiffQuot_apply]
    simp only [Nat.cast_zero, zero_add, pow_zero, div_one, one_mul]
    rw [isRfiPair_lebesgue.escapeProb_of_one_le hp0 hp1 le_rfl,
      isRfiPair_lebesgue.escapeProb_of_nonpos p le_rfl]
    norm_num
  | succ m ih =>
    intro k hk
    rcases lt_or_ge k (2 ^ m) with hlt | hge
    · rw [lebesgueDyadicDiffQuot_succ_left_half hp0 hp1 m hlt]
      exact mul_pos (mul_pos zero_lt_two hp0) (ih hlt)
    · have hj : k - 2 ^ m < 2 ^ m := by rw [pow_succ'] at hk; omega
      have hk_eq : k = 2 ^ m + (k - 2 ^ m) := (Nat.add_sub_of_le hge).symm
      rw [hk_eq, lebesgueDyadicDiffQuot_succ_right_half hp0 hp1 m (k - 2 ^ m)]
      exact mul_pos (mul_pos zero_lt_two (sub_pos.mpr hp1)) (ih hj)

/-- Every dyadic increment $F_p((k + 1)/2^n) - F_p(k/2^n)$ is strictly positive when
$0 < p < 1$ and $k < 2^n$. -/
theorem escapeProb_lebesgue_dyadic_sub_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    0 < escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) -
      escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n) := by
  have hpos := lebesgueDyadicDiffQuot_pos hp0 hp1 n hk
  rw [lebesgueDyadicDiffQuot_apply] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg zero_le_two n)

/-- For every $0 < p < 1$, $F_p$ is strictly increasing on $[0, 1]$ (Section 3.2 of
Mitrea–Sterk). -/
theorem strictMonoOn_escapeProb_lebesgue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (escapeProb lebesgueMapZero lebesgueMapOne p) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 / (y - x)) one_lt_two
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hspan : 2 < (y - x) * (2 : ℝ) ^ n := by
    rw [div_lt_iff₀ (sub_pos.mpr hxy)] at hn
    linarith
  let m : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
  let k : ℕ := m + 1
  have hxm_nonneg : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx.1 h2n_pos.le
  have hm_le : (m : ℝ) ≤ x * (2 : ℝ) ^ n := Nat.floor_le hxm_nonneg
  have hlt_k : x * (2 : ℝ) ^ n < (k : ℝ) := by
    push_cast [k]
    exact Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  have hk_lt_y : ((k : ℝ) + 1) / (2 : ℝ) ^ n < y := by
    rw [div_lt_iff₀ h2n_pos]
    push_cast [k]
    linarith
  have hk_lt_pow : k < 2 ^ n := by
    have hk_real : (k : ℝ) < (2 : ℝ) ^ n := by
      have hy1 : y * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hy.2 h2n_pos.le
      rw [div_lt_iff₀ h2n_pos] at hk_lt_y
      linarith
    exact_mod_cast hk_real
  have hle1 : escapeProb lebesgueMapZero lebesgueMapOne p x ≤
      escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n) :=
    isRfiPair_lebesgue.monotone_escapeProb p ((le_div_iff₀ h2n_pos).mpr hlt_k.le)
  have hlt2 : escapeProb lebesgueMapZero lebesgueMapOne p ((k : ℝ) / (2 : ℝ) ^ n) <
      escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) :=
    sub_pos.mp (escapeProb_lebesgue_dyadic_sub_pos hp0 hp1 n hk_lt_pow)
  have hle3 : escapeProb lebesgueMapZero lebesgueMapOne p (((k : ℝ) + 1) / (2 : ℝ) ^ n) ≤
      escapeProb lebesgueMapZero lebesgueMapOne p y :=
    isRfiPair_lebesgue.monotone_escapeProb p hk_lt_y.le
  linarith

/-- For every $0 < p < 1$, $F_p$ has no intervals of constancy inside $[0, 1]$ (Section 3.2 of
Mitrea–Sterk). -/
theorem not_constOn_escapeProb_lebesgue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (c : ℝ) :
    ¬ Set.EqOn (escapeProb lebesgueMapZero lebesgueMapOne p) (fun _ ↦ c) (Set.Icc u v) := by
  intro hconst
  have hlt := strictMonoOn_escapeProb_lebesgue hp0 hp1 ⟨hu, le_trans huv.le hv⟩
    ⟨le_trans hu huv.le, hv⟩ huv
  have h1 := hconst ⟨le_rfl, huv.le⟩
  have h2 := hconst ⟨huv.le, le_rfl⟩
  linarith

private lemma tendsto_lebesgueDyadicDiffQuot_of_hasDerivAt {p x d : ℝ}
    (hx0 : 0 < x)
    (hd : HasDerivAt (escapeProb lebesgueMapZero lebesgueMapOne p) d x) :
    Tendsto (fun n : ℕ ↦ lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊) atTop (𝓝 d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlo := (hasDerivAt_iff_isLittleO.mp hd).def (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨δ, hδ_pos, hδ⟩ := hlo
  have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop] at hhalf
  obtain ⟨N, hN⟩ := hhalf δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
  let a : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ n
  have hxk_nonneg : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx0.le h2n_pos.le
  have hax : a ≤ x := (div_le_iff₀ h2n_pos).mpr (Nat.floor_le hxk_nonneg)
  have hxb : x ≤ b := (le_div_iff₀ h2n_pos).mpr (Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)).le
  have hba : b - a = (1 / 2 : ℝ) ^ n := by
    dsimp only [a, b]
    rw [one_div, inv_pow]
    field_simp
    ring
  have hhalf_le : (1 / 2 : ℝ) ^ n < δ := by
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) n)] at hdist
    exact hdist
  have hdist_b : dist b x < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxb)]
    linarith
  have hdist_a : dist a x < δ := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hax)]
    linarith
  have hrb := hδ hdist_b
  have hra := hδ hdist_a
  simp only [Real.norm_eq_abs, smul_eq_mul] at hrb hra
  rw [abs_of_nonneg (sub_nonneg.mpr hxb)] at hrb
  rw [abs_sub_comm a x, abs_of_nonneg (sub_nonneg.mpr hax)] at hra
  have h1 : (2 : ℝ) ^ n * (b - a) = 1 := by
    rw [hba, one_div, inv_pow]
    field_simp
  have hdiff : lebesgueDyadicDiffQuot p n k - d =
      (2 : ℝ) ^ n *
        ((escapeProb lebesgueMapZero lebesgueMapOne p b -
            escapeProb lebesgueMapZero lebesgueMapOne p x - (b - x) * d) -
          (escapeProb lebesgueMapZero lebesgueMapOne p a -
            escapeProb lebesgueMapZero lebesgueMapOne p x - (a - x) * d)) := by
    rw [lebesgueDyadicDiffQuot_apply]
    change (2 : ℝ) ^ n *
      (escapeProb lebesgueMapZero lebesgueMapOne p b -
        escapeProb lebesgueMapZero lebesgueMapOne p a) - d = _
    calc (2 : ℝ) ^ n *
          (escapeProb lebesgueMapZero lebesgueMapOne p b -
            escapeProb lebesgueMapZero lebesgueMapOne p a) - d
        = (2 : ℝ) ^ n *
            (escapeProb lebesgueMapZero lebesgueMapOne p b -
              escapeProb lebesgueMapZero lebesgueMapOne p a) -
          ((2 : ℝ) ^ n * (b - a)) * d := by rw [h1, one_mul]
      _ = _ := by ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg h2n_pos.le]
  calc (2 : ℝ) ^ n *
        |(escapeProb lebesgueMapZero lebesgueMapOne p b -
            escapeProb lebesgueMapZero lebesgueMapOne p x - (b - x) * d) -
          (escapeProb lebesgueMapZero lebesgueMapOne p a -
            escapeProb lebesgueMapZero lebesgueMapOne p x - (a - x) * d)|
      ≤ (2 : ℝ) ^ n *
          (|escapeProb lebesgueMapZero lebesgueMapOne p b -
              escapeProb lebesgueMapZero lebesgueMapOne p x - (b - x) * d| +
            |escapeProb lebesgueMapZero lebesgueMapOne p a -
              escapeProb lebesgueMapZero lebesgueMapOne p x - (a - x) * d|) := by
        gcongr
        exact abs_sub _ _
    _ ≤ (2 : ℝ) ^ n * (ε / 2 * (b - x) + ε / 2 * (x - a)) := by
        gcongr
    _ = ε / 2 * ((2 : ℝ) ^ n * (b - a)) := by ring
    _ = ε / 2 := by rw [h1, mul_one]
    _ < ε := half_lt_self hε

private lemma hasDerivAt_zero_of_interior_differentiableAt {p x : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2)
    (hx0 : 0 < x) (hx1 : x < 1)
    (hdiff : DifferentiableAt ℝ (escapeProb lebesgueMapZero lebesgueMapOne p) x) :
    HasDerivAt (escapeProb lebesgueMapZero lebesgueMapOne p) 0 x := by
  let d : ℝ := deriv (escapeProb lebesgueMapZero lebesgueMapOne p) x
  have hd : HasDerivAt (escapeProb lebesgueMapZero lebesgueMapOne p) d x := hdiff.hasDerivAt
  have htend : Tendsto (fun n : ℕ ↦ lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊) atTop (𝓝 d) :=
    tendsto_lebesgueDyadicDiffQuot_of_hasDerivAt hx0 hd
  have hd_zero : d = 0 := by
    by_contra hd_ne
    let δ : ℝ := min |2 * p - 1| |2 * (1 - p) - 1|
    have hδ_pos : 0 < δ :=
      lt_min
        (abs_pos.mpr (fun h ↦ hp_half (by linarith)))
        (abs_pos.mpr (fun h ↦ hp_half (by linarith)))
    have hstep : ∀ n : ℕ,
        δ * |lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊| ≤
          |lebesgueDyadicDiffQuot p (n + 1) ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ -
            lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊| := by
      intro n
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
      let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
      have hk_lt : k < 2 ^ n := by
        have hlt_pow : x * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
          push_cast
          nlinarith
        exact (Nat.floor_lt (mul_nonneg hx0.le h2n_pos.le)).mpr hlt_pow
      have hsucc_cases :
          ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ = 2 * k ∨ ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ = 2 * k + 1 := by
        have hxk_nonneg : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx0.le h2n_pos.le
        have hlo : ((2 * k : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ (n + 1) := by
          push_cast [k]
          rw [pow_succ']
          linarith [Nat.floor_le hxk_nonneg]
        have hhi : x * (2 : ℝ) ^ (n + 1) < ((2 * k + 2 : ℕ) : ℝ) := by
          push_cast [k]
          rw [pow_succ']
          linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)]
        have hge : 2 * k ≤ ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ := Nat.le_floor hlo
        have hlt2 : ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ < 2 * k + 2 :=
          (Nat.floor_lt (mul_nonneg hx0.le (pow_nonneg zero_le_two (n + 1)))).mpr hhi
        omega
      rcases hsucc_cases with hleft | hright
      · rw [hleft, lebesgueDyadicDiffQuot_succ_two_mul hp0 hp1 n hk_lt]
        have hsub : (2 * p) * lebesgueDyadicDiffQuot p n k - lebesgueDyadicDiffQuot p n k =
            (2 * p - 1) * lebesgueDyadicDiffQuot p n k := by ring
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      · rw [hright, lebesgueDyadicDiffQuot_succ_two_mul_add_one hp0 hp1 n hk_lt]
        have hsub : (2 * (1 - p)) * lebesgueDyadicDiffQuot p n k - lebesgueDyadicDiffQuot p n k =
            (2 * (1 - p) - 1) * lebesgueDyadicDiffQuot p n k := by ring
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
    have hlim_lhs : Tendsto
        (fun n : ℕ ↦ δ * |lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊|) atTop (𝓝 (δ * |d|)) :=
      tendsto_const_nhds.mul htend.abs
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ |lebesgueDyadicDiffQuot p (n + 1) ⌊x * (2 : ℝ) ^ (n + 1)⌋₊ -
          lebesgueDyadicDiffQuot p n ⌊x * (2 : ℝ) ^ n⌋₊|) atTop (𝓝 |d - d|) :=
      ((htend.comp (tendsto_add_atTop_nat 1)).sub htend).abs
    rw [sub_self, abs_zero] at hlim_rhs
    have hle_zero : δ * |d| ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.Eventually.of_forall hstep)
    linarith [mul_pos hδ_pos (abs_pos.mpr hd_ne)]
  rwa [hd_zero] at hd

/-- For every $0 < p < 1$ with $p \neq 1/2$, $F_p$ has derivative $0$ almost everywhere on
$\mathbb{R}$ (Section 3.2 of Mitrea–Sterk). -/
theorem ae_hasDerivAt_escapeProb_lebesgue {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    ∀ᵐ x, HasDerivAt (escapeProb lebesgueMapZero lebesgueMapOne p) 0 x := by
  have hae_diff : ∀ᵐ x, DifferentiableAt ℝ (escapeProb lebesgueMapZero lebesgueMapOne p) x :=
    (isRfiPair_lebesgue.monotone_escapeProb p).ae_differentiableAt
  have hae_ne0 : ∀ᵐ x : ℝ, x ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  have hae_ne1 : ∀ᵐ x : ℝ, x ≠ 1 :=
    compl_mem_ae_iff.mpr (measure_singleton 1)
  filter_upwards [hae_diff, hae_ne0, hae_ne1] with x hdiff hx0 hx1
  rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
  · have hev : escapeProb lebesgueMapZero lebesgueMapOne p =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt0] with y hy
      exact isRfiPair_lebesgue.escapeProb_of_nonpos p (le_of_lt hy)
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · exact absurd rfl hx0
  · rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · exact hasDerivAt_zero_of_interior_differentiableAt hp0 hp1 hp_half hgt0 hlt1 hdiff
    · exact absurd rfl hx1
    · have hev : escapeProb lebesgueMapZero lebesgueMapOne p =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt1] with y hy
        exact isRfiPair_lebesgue.escapeProb_of_one_le hp0 hp1 (le_of_lt hy)
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev

end Papers.arxiv_2508_16327
