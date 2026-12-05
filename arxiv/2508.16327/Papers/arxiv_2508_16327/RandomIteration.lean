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

public import Papers.arxiv_2508_16327.BernoulliShift
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Random Function Iteration and Almost Sure Divergence

This module formalizes Section 2.2 of Mitrea and Sterk (`arXiv:2508.16327v1`): standing
monotonicity and expansion conditions `(A1)–(A3)` and optional symmetry condition `(A4)` on a pair
of maps $f_0, f_1 : \mathbb{R} \to \mathbb{R}$, the random trajectory
$x_n = (f_{\omega_n} \circ \dots \circ f_{\omega_1})(x_0)$, and the escape/trapping dichotomy.

## Main definitions

* `Papers.arxiv_2508_16327.IsRfiPair`: standing assumptions `(A1)–(A3)` on $f_0, f_1 : \mathbb{R}
  \to \mathbb{R}$.
* `Papers.arxiv_2508_16327.IsSymmetricRfiPair`: reflection symmetry `(A4)`
  $f_0(1 - x) + f_1(x) = 1$.
* `Papers.arxiv_2508_16327.rfiSeq`: random trajectory $n \mapsto x_n(x_0, \omega)$.

## Main results

* `Papers.arxiv_2508_16327.IsRfiPair.eq_one_sub_of_symmetric`: under `(A1)–(A4)`, $a = 1 - b$.
* `Papers.arxiv_2508_16327.trichotomy_rfiSeq`: Lemma 2.2 (`lemma:properties1`), showing that
  every trajectory diverges to $-\infty$, stays in $[0, 1]$ forever, or diverges to $+\infty$.
* `Papers.arxiv_2508_16327.rfiSeq_mono_init`,
  `Papers.arxiv_2508_16327.rfiSeq_one_sub_flipSeq`: Lemma 2.3 (`lemma:properties2`).
* `Papers.arxiv_2508_16327.measurableSet_rfiSeq_tendsto_atTop`,
  `Papers.arxiv_2508_16327.measurableSet_rfiSeq_tendsto_atBot`,
  `Papers.arxiv_2508_16327.measurableSet_rfiSeq_mem_Icc`: Lemma 2.4 (`lemma:measurable`).
* `Papers.arxiv_2508_16327.prob_rfiSeq_tendsto_atTop_of_nonpos`,
  `Papers.arxiv_2508_16327.prob_rfiSeq_tendsto_atTop_of_one_le`,
  `Papers.arxiv_2508_16327.prob_rfiSeq_mem_Icc`,
  `Papers.arxiv_2508_16327.prob_rfiSeq_tendsto_atBot`: Lemma 2.5 (`lemma:properties3`).

## Source correspondence

* Section 2.2, Equation (3) (`eq:def_sequence`), Lemma 2.2 (`lemma:properties1`), Lemma 2.3
  (`lemma:properties2`), Lemma 2.4 (`lemma:measurable`), and Lemma 2.5 (`lemma:properties3`)
  of `singular-functions-arXiv-v1.tex` (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2508_16327

/-- Standing hypotheses `(A1)–(A3)` on a pair of real functions $f_0, f_1 : \mathbb{R} \to
\mathbb{R}$: continuity and strict monotonicity (`A1`), boundary normalizations at $0 < a \le b < 1$
(`A2`), and uniform slope expansion $s > 1$ outside $[0, a]$ and $[b, 1]$ (`A3`). -/
structure IsRfiPair (f₀ f₁ : ℝ → ℝ) : Prop where
  continuous_zero : Continuous f₀
  continuous_one : Continuous f₁
  strictMono_zero : StrictMono f₀
  strictMono_one : StrictMono f₁
  exists_params : ∃ a b s : ℝ,
    0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
    f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
    (∀ x ≤ 0, f₀ x ≤ s * x) ∧
    (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
    (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
    (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1))

/-- Optional reflection symmetry condition `(A4)`: $f_0(1 - x) + f_1(x) = 1$ for all $x \in
\mathbb{R}$. -/
@[expose]
def IsSymmetricRfiPair (f₀ f₁ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, f₀ (1 - x) + f₁ x = 1

@[simp]
lemma isSymmetricRfiPair_iff (f₀ f₁ : ℝ → ℝ) :
    IsSymmetricRfiPair f₀ f₁ ↔ ∀ x : ℝ, f₀ (1 - x) + f₁ x = 1 :=
  Iff.rfl

lemma IsSymmetricRfiPair.symm {f₀ f₁ : ℝ → ℝ} (h : IsSymmetricRfiPair f₀ f₁) :
    IsSymmetricRfiPair f₁ f₀ := by
  intro x
  have hx := h (1 - x)
  rw [sub_sub_cancel] at hx
  linarith

/-- Under `(A1)–(A4)`, the normalization parameters satisfy $a = 1 - b$. -/
theorem IsRfiPair.eq_one_sub_of_symmetric {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (hsym : IsSymmetricRfiPair f₀ f₁) {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1))) :
    a = 1 - b := by
  rcases hp with ⟨_, _, _, _, _, hf0a, hf1b, _⟩
  have hb := hsym b
  rw [hf1b, add_zero] at hb
  exact h.strictMono_zero.injective (hf0a.trans hb.symm)

/-- Random function iteration trajectory $x_0(\omega) = x_0$ and
$x_{n+1}(\omega) = f_{\omega_n}(x_n(\omega))$ (Equation (3) of Mitrea–Sterk). -/
def rfiSeq (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (ω : BinarySeq) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (if ω n then f₁ else f₀) (rfiSeq f₀ f₁ x₀ ω n)

@[simp]
lemma rfiSeq_zero (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (ω : BinarySeq) :
    rfiSeq f₀ f₁ x₀ ω 0 = x₀ := by
  unfold rfiSeq
  rfl

@[simp]
lemma rfiSeq_succ (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (ω : BinarySeq) (n : ℕ) :
    rfiSeq f₀ f₁ x₀ ω (n + 1) = (if ω n then f₁ else f₀) (rfiSeq f₀ f₁ x₀ ω n) := by
  rw [rfiSeq]

/-- Shifting the symbolic itinerary by one step corresponds to advancing the initial condition by
one random step. -/
theorem rfiSeq_succ_shift (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (ω : BinarySeq) (n : ℕ) :
    rfiSeq f₀ f₁ x₀ ω (n + 1) =
      rfiSeq f₀ f₁ ((if ω 0 then f₁ else f₀) x₀) (TauCeti.Probability.shift Bool ω) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rfiSeq_succ, ih, rfiSeq_succ]
    rfl

/-- The $n$-th iterate depends only on the first $n$ symbols $\omega_0, \dots, \omega_{n-1}$. -/
theorem rfiSeq_congr_prefix (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) {ω η : BinarySeq} {n : ℕ}
    (h : ∀ i < n, ω i = η i) :
    rfiSeq f₀ f₁ x₀ ω n = rfiSeq f₀ f₁ x₀ η n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rfiSeq_succ, rfiSeq_succ, h k (Nat.lt_succ_self k),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- Deterministic $k$-step iterate determined by a finite word $\alpha : \mathrm{Fin}\ k \to
\mathrm{Bool}$. -/
def finiteIter (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) : {k : ℕ} → (Fin k → Bool) → ℝ
  | 0, _ => x₀
  | k + 1, α =>
    (if α ⟨k, Nat.lt_succ_self k⟩ then f₁ else f₀)
      (finiteIter f₀ f₁ x₀ fun i : Fin k ↦ α ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

lemma rfiSeq_eq_finiteIter (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (ω : BinarySeq) (k : ℕ) :
    rfiSeq f₀ f₁ x₀ ω k = finiteIter f₀ f₁ x₀ (fun i : Fin k ↦ ω i.val) := by
  induction k with
  | zero =>
    unfold finiteIter
    simp
  | succ m ih =>
    unfold finiteIter
    simp [ih]

/-- Exponential bound $x_n \le s^{n-k} x_k$ once a trajectory enters $(-\infty, 0)$. -/
theorem rfiSeq_le_of_lt_zero {f₀ f₁ : ℝ → ℝ}
    {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    (x₀ : ℝ) (ω : BinarySeq) {k : ℕ} (hk : rfiSeq f₀ f₁ x₀ ω k < 0) :
    ∀ n ≥ k, rfiSeq f₀ f₁ x₀ ω n ≤ s ^ (n - k) * rfiSeq f₀ f₁ x₀ ω k := by
  rcases hp with ⟨ha, hab, _, hs, _, _, _, _, hf0_le, _, hf1_le, _⟩
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := by linarith
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ d ih =>
    have hd_neg : rfiSeq f₀ f₁ x₀ ω (k + d) < 0 := by
      have hpow : 0 < s ^ d := pow_pos hs0 d
      nlinarith
    rw [← Nat.add_assoc, rfiSeq_succ, pow_succ', mul_assoc]
    cases ω (k + d)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hf0_le (rfiSeq f₀ f₁ x₀ ω (k + d)) hd_neg.le
      have h2 : s * rfiSeq f₀ f₁ x₀ ω (k + d) ≤ s * (s ^ d * rfiSeq f₀ f₁ x₀ ω k) :=
        mul_le_mul_of_nonneg_left ih hs0.le
      linarith
    · simp only [↓reduceIte]
      have h1 := hf1_le (rfiSeq f₀ f₁ x₀ ω (k + d)) (by linarith)
      have h2 : s * (rfiSeq f₀ f₁ x₀ ω (k + d) - b) < s * rfiSeq f₀ f₁ x₀ ω (k + d) := by
        nlinarith
      have h3 : s * rfiSeq f₀ f₁ x₀ ω (k + d) ≤ s * (s ^ d * rfiSeq f₀ f₁ x₀ ω k) :=
        mul_le_mul_of_nonneg_left ih hs0.le
      linarith

/-- Lemma 2.2(i) (`lemma:properties1`) of Mitrea–Sterk: if $x_k < 0$ for some $k \in \mathbb{N}_0$,
then $x_n \to -\infty$ as $n \to \infty$. -/
theorem IsRfiPair.tendsto_atBot_of_lt_zero {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) (ω : BinarySeq) {k : ℕ} (hk : rfiSeq f₀ f₁ x₀ ω k < 0) :
    Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  have hs : 1 < s := hp.2.2.2.1
  have hbound := rfiSeq_le_of_lt_zero hp x₀ ω hk
  have hlim : Tendsto (fun n : ℕ ↦ s ^ (n - k) * rfiSeq f₀ f₁ x₀ ω k) atTop atBot := by
    have hshift : Tendsto (fun n : ℕ ↦ s ^ (n - k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hs).comp (tendsto_sub_atTop_nat k)
    exact Filter.Tendsto.atTop_mul_const_of_neg hk hshift
  refine tendsto_atBot_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hbound n hn

/-- Exponential bound $x_n \ge 1 + s^{n-k}(x_k - 1)$ once a trajectory enters $(1, \infty)$. -/
theorem rfiSeq_ge_of_one_lt {f₀ f₁ : ℝ → ℝ}
    {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    (x₀ : ℝ) (ω : BinarySeq) {k : ℕ} (hk : 1 < rfiSeq f₀ f₁ x₀ ω k) :
    ∀ n ≥ k, 1 + s ^ (n - k) * (rfiSeq f₀ f₁ x₀ ω k - 1) ≤ rfiSeq f₀ f₁ x₀ ω n := by
  rcases hp with ⟨ha, hab, hb1, hs, _, _, _, _, _, hf0_ge, _, hf1_ge⟩
  have hs0 : 0 < s := by linarith
  have ha1 : a < 1 := by linarith
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ d ih =>
    have hd_gt : 1 < rfiSeq f₀ f₁ x₀ ω (k + d) := by
      have hpow : 0 < s ^ d := pow_pos hs0 d
      nlinarith
    rw [← Nat.add_assoc, rfiSeq_succ, pow_succ', mul_assoc]
    cases ω (k + d)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := hf0_ge (rfiSeq f₀ f₁ x₀ ω (k + d)) (by linarith)
      have h2 : 1 + s * (rfiSeq f₀ f₁ x₀ ω (k + d) - a) =
          s * rfiSeq f₀ f₁ x₀ ω (k + d) + (1 - s * a) := by ring
      have h3 : s * (1 + s ^ d * (rfiSeq f₀ f₁ x₀ ω k - 1)) ≤
          s * rfiSeq f₀ f₁ x₀ ω (k + d) :=
        mul_le_mul_of_nonneg_left ih hs0.le
      nlinarith
    · simp only [↓reduceIte]
      have h1 := hf1_ge (rfiSeq f₀ f₁ x₀ ω (k + d)) hd_gt.le
      have h2 : s * (1 + s ^ d * (rfiSeq f₀ f₁ x₀ ω k - 1) - 1) ≤
          s * (rfiSeq f₀ f₁ x₀ ω (k + d) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hs0.le
      linarith

/-- Lemma 2.2(ii) (`lemma:properties1`) of Mitrea–Sterk: if $x_k > 1$ for some $k \in \mathbb{N}_0$,
then $x_n \to +\infty$ as $n \to \infty$. -/
theorem IsRfiPair.tendsto_atTop_of_one_lt {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) (ω : BinarySeq) {k : ℕ} (hk : 1 < rfiSeq f₀ f₁ x₀ ω k) :
    Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  have hs : 1 < s := hp.2.2.2.1
  have hbound := rfiSeq_ge_of_one_lt hp x₀ ω hk
  have hpos : 0 < rfiSeq f₀ f₁ x₀ ω k - 1 := sub_pos.mpr hk
  have hlim :
      Tendsto (fun n : ℕ ↦ 1 + s ^ (n - k) * (rfiSeq f₀ f₁ x₀ ω k - 1))
        atTop atTop := by
    have hshift : Tendsto (fun n : ℕ ↦ s ^ (n - k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hs).comp (tendsto_sub_atTop_nat k)
    exact tendsto_const_nhds.add_atTop (hshift.atTop_mul_const hpos)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hbound n hn

/-- Lemma 2.2(iii) (`lemma:properties1`) of Mitrea–Sterk: every trajectory satisfies
$x_n \to -\infty$, stays in $[0, 1]$ for all $n \in \mathbb{N}_0$, or satisfies
$x_n \to +\infty$. -/
theorem IsRfiPair.trichotomy_rfiSeq
    {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁) (x₀ : ℝ) (ω : BinarySeq) :
    Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot ∨
      (∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1) ∨
      Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop := by
  by_cases hstay : ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1
  · exact Or.inr (Or.inl hstay)
  · push Not at hstay
    obtain ⟨k, hk⟩ := hstay
    rw [mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk0 | hk1
    · exact Or.inl (h.tendsto_atBot_of_lt_zero x₀ ω hk0)
    · exact Or.inr (Or.inr (h.tendsto_atTop_of_one_lt x₀ ω hk1))

/-- Mutual exclusivity of the three regimes in Lemma 2.2(iii). -/
theorem rfiSeq_disjoint_regimes (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) :
    Disjoint {ω | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot}
      {ω | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1} ∧
    Disjoint {ω | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop}
      {ω | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1} ∧
    Disjoint {ω | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot}
      {ω | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro ω hbot hmem
    obtain ⟨n, hn⟩ := (tendsto_atBot.mp hbot (-1)).exists
    linarith [(hmem n).1]
  · rw [Set.disjoint_left]
    intro ω htop hmem
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htop 2).exists
    linarith [(hmem n).2]
  · rw [Set.disjoint_left]
    intro ω hbot htop
    obtain ⟨n1, hn1⟩ := (eventually_atTop.mp (tendsto_atBot.mp hbot 0))
    obtain ⟨n2, hn2⟩ := (eventually_atTop.mp (tendsto_atTop.mp htop 1))
    linarith [hn1 (max n1 n2) (le_max_left _ _), hn2 (max n1 n2) (le_max_right _ _)]

/-- Lemma 2.3(i) (`lemma:properties2`) of Mitrea–Sterk: monotonicity with respect to the initial
condition. -/
theorem IsRfiPair.rfiSeq_mono_init {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {x₀ y₀ : ℝ} (hxy : x₀ ≤ y₀) (ω : BinarySeq) (n : ℕ) :
    rfiSeq f₀ f₁ x₀ ω n ≤ rfiSeq f₀ f₁ y₀ ω n := by
  induction n with
  | zero => simpa using hxy
  | succ k ih =>
    rw [rfiSeq_succ, rfiSeq_succ]
    cases ω k
    · exact h.strictMono_zero.monotone ih
    · exact h.strictMono_one.monotone ih

/-- Lemma 2.3(ii) (`lemma:properties2`) of Mitrea–Sterk: under symmetry condition `(A4)`,
reflecting the initial point $x_0 \mapsto 1 - x_0$ and flipping $\omega \mapsto \overline{\omega}$
reflects every iterate $x_n \mapsto 1 - x_n$. -/
theorem rfiSeq_one_sub_flipSeq {f₀ f₁ : ℝ → ℝ} (hsym : IsSymmetricRfiPair f₀ f₁)
    (x₀ : ℝ) (ω : BinarySeq) (n : ℕ) :
    rfiSeq f₀ f₁ (1 - x₀) (flipSeq ω) n = 1 - rfiSeq f₀ f₁ x₀ ω n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [rfiSeq_succ, rfiSeq_succ, ih, flipSeq_apply]
    cases ω k
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      have h := hsym.symm (rfiSeq f₀ f₁ x₀ ω k)
      linarith
    · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      have h := hsym (rfiSeq f₀ f₁ x₀ ω k)
      linarith

/-- Equivalence of $+\infty$ and $-\infty$ divergence under reflection symmetry `(A4)`. -/
theorem tendsto_atTop_one_sub_flipSeq_iff {f₀ f₁ : ℝ → ℝ} (hsym : IsSymmetricRfiPair f₀ f₁)
    (x₀ : ℝ) (ω : BinarySeq) :
    Tendsto (rfiSeq f₀ f₁ (1 - x₀) (flipSeq ω)) atTop atTop ↔
      Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot := by
  have heq : rfiSeq f₀ f₁ (1 - x₀) (flipSeq ω) = fun n ↦ 1 - rfiSeq f₀ f₁ x₀ ω n := by
    funext n
    exact rfiSeq_one_sub_flipSeq hsym x₀ ω n
  rw [heq]
  constructor
  · intro h
    rw [tendsto_atBot]
    intro b
    filter_upwards [tendsto_atTop.mp h (1 - b)] with n hn
    linarith
  · intro h
    rw [tendsto_atTop]
    intro b
    filter_upwards [tendsto_atBot.mp h (1 - b)] with n hn
    linarith

@[fun_prop]
lemma IsRfiPair.measurable_rfiSeq_eval {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) (k : ℕ) :
    Measurable (fun ω : BinarySeq ↦ rfiSeq f₀ f₁ x₀ ω k) := by
  induction k with
  | zero =>
    simp only [rfiSeq_zero]
    exact measurable_const
  | succ m ih =>
    have heq : (fun ω : BinarySeq ↦ rfiSeq f₀ f₁ x₀ ω (m + 1)) =
        fun ω : BinarySeq ↦
          if ω m = true then f₁ (rfiSeq f₀ f₁ x₀ ω m) else f₀ (rfiSeq f₀ f₁ x₀ ω m) := by
      funext ω
      rw [rfiSeq_succ]
      split_ifs <;> rfl
    rw [heq]
    refine Measurable.ite ?_ (h.continuous_one.measurable.comp ih)
      (h.continuous_zero.measurable.comp ih)
    exact measurableSet_eq_fun (measurable_pi_apply m) measurable_const

/-- Lemma 2.4(i) (`lemma:measurable`) of Mitrea–Sterk: the event $\{x_n \to +\infty\}$ is
measurable. -/
theorem IsRfiPair.measurableSet_rfiSeq_tendsto_atTop {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) :
    MeasurableSet {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} := by
  have heq : {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} =
      ⋂ t : ℕ, ⋃ m : ℕ, ⋂ k ≥ m, {ω : BinarySeq | (t : ℝ) < rfiSeq f₀ f₁ x₀ ω k} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro htop t
      obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atTop.mp htop (t + 1))
      refine ⟨m, fun k hk ↦ ?_⟩
      linarith [hm k hk]
    · intro hlim
      rw [tendsto_atTop]
      intro b
      obtain ⟨t, ht⟩ := exists_nat_gt b
      obtain ⟨m, hm⟩ := hlim t
      refine Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
      linarith [hm k hk]
  rw [heq]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.biInter (to_countable _) fun k _ ↦ ?_
  exact measurableSet_lt measurable_const (h.measurable_rfiSeq_eval x₀ k)

/-- Lemma 2.4(ii) (`lemma:measurable`) of Mitrea–Sterk: the event $\{x_n \to -\infty\}$ is
measurable. -/
theorem IsRfiPair.measurableSet_rfiSeq_tendsto_atBot {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) :
    MeasurableSet {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot} := by
  have heq : {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot} =
      ⋂ t : ℕ, ⋃ m : ℕ, ⋂ k ≥ m, {ω : BinarySeq | rfiSeq f₀ f₁ x₀ ω k < -(t : ℝ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hbot t
      obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_atBot.mp hbot (-(t : ℝ) - 1))
      refine ⟨m, fun k hk ↦ ?_⟩
      linarith [hm k hk]
    · intro hlim
      rw [tendsto_atBot]
      intro b
      obtain ⟨t, ht⟩ := exists_nat_gt (-b)
      obtain ⟨m, hm⟩ := hlim t
      refine Filter.eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
      linarith [hm k hk]
  rw [heq]
  refine MeasurableSet.iInter fun t ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.biInter (to_countable _) fun k _ ↦ ?_
  exact measurableSet_lt (h.measurable_rfiSeq_eval x₀ k) measurable_const

/-- Lemma 2.4(iii) (`lemma:measurable`) of Mitrea–Sterk: the trapped event
$\{\forall n \in \mathbb{N}_0,\, x_n \in [0, 1]\}$ is measurable. -/
theorem IsRfiPair.measurableSet_rfiSeq_mem_Icc {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (x₀ : ℝ) :
    MeasurableSet {ω : BinarySeq | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1} := by
  have heq : {ω : BinarySeq | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1} =
      ⋂ n : ℕ, (fun ω : BinarySeq ↦ rfiSeq f₀ f₁ x₀ ω n) ⁻¹' Icc (0 : ℝ) 1 := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦
    (h.measurable_rfiSeq_eval x₀ n) measurableSet_Icc

/-- Lemma 2.5(i) (`lemma:properties3`) of Mitrea–Sterk: if $x_0 \le 0$, then
$\mathbb{P}_p(\{x_n \to +\infty\}) = 0$. -/
theorem IsRfiPair.prob_rfiSeq_tendsto_atTop_of_nonpos {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (p : ℝ) {x₀ : ℝ} (hx₀ : x₀ ≤ 0) :
    (bernoulliPathMeasure p).real
      {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} = 0 := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  have hf00 : f₀ 0 = 0 := hp.2.2.2.2.1
  have hempty : {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro htop
    have hzero : ∀ n : ℕ, rfiSeq f₀ f₁ 0 ω n ≤ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [rfiSeq_succ]
        cases ω k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          calc f₀ (rfiSeq f₀ f₁ 0 ω k) ≤ f₀ 0 := h.strictMono_zero.monotone ih
            _ = 0 := hf00
        · simp only [↓reduceIte]
          have hb : 0 < b := by linarith [hp.1, hp.2.1]
          have hf1b : f₁ b = 0 := hp.2.2.2.2.2.2.1
          calc f₁ (rfiSeq f₀ f₁ 0 ω k) ≤ f₁ b := h.strictMono_one.monotone (by linarith)
            _ = 0 := hf1b
    have hnonpos : ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ≤ 0 := fun n ↦
      le_trans (h.rfiSeq_mono_init hx₀ ω n) (hzero n)
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htop 1).exists
    linarith [hnonpos n]
  rw [hempty, measureReal_empty]

private def trappedPrefixSet (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : Set BinarySeq :=
  {ω | ∀ k ≤ n, rfiSeq f₀ f₁ x₀ ω k ∈ Icc (0 : ℝ) 1}

private lemma trappedPrefixSet_eq_biUnion_cylinders (f₀ f₁ : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    trappedPrefixSet f₀ f₁ x₀ n =
      ⋃ α ∈ {α : Fin n → Bool | ∀ k (hk : k ≤ n),
        finiteIter f₀ f₁ x₀ (fun i : Fin k ↦ α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ∈
          Icc (0 : ℝ) 1},
        cylinderSet α := by
  ext ω
  simp only [trappedPrefixSet, mem_ofPred_eq, mem_iUnion, mem_cylinderSet, exists_prop]
  constructor
  · intro h
    refine ⟨fun i : Fin n ↦ ω i.val, ?_, fun _ ↦ rfl⟩
    intro k hk
    have h1 := h k hk
    rwa [rfiSeq_eq_finiteIter] at h1
  · rintro ⟨α, hα, hω⟩ k hk
    rw [rfiSeq_eq_finiteIter]
    have hcongr : (fun i : Fin k ↦ ω i.val) =
        fun i : Fin k ↦ α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
      funext i
      exact hω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
    rw [hcongr]
    exact hα k hk

private def extendWord {n : ℕ} (α : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.snoc α b

private lemma cylinderSet_extendWord {n : ℕ} (α : Fin n → Bool) (b : Bool) :
    cylinderSet (extendWord α b) = cylinderSet α ∩ {ω : BinarySeq | ω n = b} := by
  ext ω
  simp only [mem_cylinderSet, extendWord, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := h (Fin.castSucc i)
      simpa [Fin.snoc_castSucc] using hi
    · have hn := h (Fin.last n)
      simpa [Fin.snoc_last] using hn
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using h2
    · intro j
      simpa [Fin.snoc_castSucc] using h1 j

private lemma prob_cylinderSet_extendWord {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (α : Fin n → Bool) (b : Bool) :
    (bernoulliPathMeasure p).real (cylinderSet (extendWord α b)) =
      (if b = false then p else 1 - p) * (bernoulliPathMeasure p).real (cylinderSet α) := by
  have hsplit := bernoulliPathMeasure_cylinderSet_split hp0 hp1 (k := n) (m := 1)
    (fun i : Fin (n + 1) ↦ extendWord α b i)
  have hcast : (cylinderSet fun i : Fin n ↦ extendWord α b (Fin.castAdd 1 i)) = cylinderSet α := by
    ext ω
    simp only [mem_cylinderSet, extendWord]
    refine forall_congr' fun i ↦ ?_
    have hidx : Fin.castAdd 1 i = Fin.castSucc i := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc]
  have hlast : (cylinderSet fun j : Fin 1 ↦ extendWord α b (Fin.natAdd n j)) =
      cylinderSet (fun _ : Fin 1 ↦ b) := by
    ext ω
    simp only [mem_cylinderSet, extendWord, Fin.forall_fin_one]
    have hidx : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext rfl
    rw [hidx, Fin.snoc_last]
  rw [hcast, hlast] at hsplit
  rw [hsplit, mul_comm]
  congr 1
  cases b
  · rw [bernoulliPathMeasure_cylinderSet hp0 hp1]
    simp
  · rw [bernoulliPathMeasure_cylinderSet hp0 hp1]
    simp

private theorem IsRfiPair.prob_trappedPrefixSet_add_two_le {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : ℝ) (n : ℕ) :
    (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (n + 2)) ≤
      max p (1 - p) * (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ n) := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  rcases hp with ⟨ha0, hab, hb1, _, hf00, hf0a, hf1b, hf11, _⟩
  let I : Finset (Fin n → Bool) := Finset.univ.filter fun α : Fin n → Bool ↦
    ∀ k (hk : k ≤ n),
      finiteIter f₀ f₁ x₀ (fun i : Fin k ↦ α ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) ∈
        Icc (0 : ℝ) 1
  have hdisj : (↑I : Set (Fin n → Bool)).PairwiseDisjoint cylinderSet := by
    intro α _ β _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro ω hα hβ
    apply hne
    funext i
    exact (mem_cylinderSet.mp hα i).symm.trans (mem_cylinderSet.mp hβ i)
  have hBn : trappedPrefixSet f₀ f₁ x₀ n = ⋃ α ∈ I, cylinderSet α := by
    rw [trappedPrefixSet_eq_biUnion_cylinders]
    ext ω
    simp [I]
  have hprob_Bn : (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ n) =
      ∑ α ∈ I, (bernoulliPathMeasure p).real (cylinderSet α) := by
    rw [hBn, measureReal_biUnion_finset hdisj (fun α _ ↦ measurableSet_cylinderSet α)]
  let cover : (Fin n → Bool) → Set BinarySeq := fun α ↦
    if finiteIter f₀ f₁ x₀ α < a then cylinderSet (extendWord α false)
    else if a < finiteIter f₀ f₁ x₀ α then cylinderSet (extendWord α true)
    else if a < b then cylinderSet (extendWord α false)
    else cylinderSet (extendWord (extendWord α false) true) ∪
      cylinderSet (extendWord (extendWord α true) false)
  have hsub : trappedPrefixSet f₀ f₁ x₀ (n + 2) ⊆ ⋃ α ∈ I, cover α := by
    intro ω hω
    let α : Fin n → Bool := fun i ↦ ω i.val
    have hα : α ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k hk
      have h1 := hω k (by omega)
      rwa [rfiSeq_eq_finiteIter] at h1
    have hstep1 := hω (n + 1) (by omega)
    have hstep2 := hω (n + 2) (le_refl (n + 2))
    rw [rfiSeq_succ, rfiSeq_eq_finiteIter] at hstep1
    rw [rfiSeq_succ, rfiSeq_succ, rfiSeq_eq_finiteIter] at hstep2
    have hmem_cover : ω ∈ cover α := by
      simp only [cover]
      split_ifs with hlt hgt hab_lt
      · cases hbit : ω n
        · rw [cylinderSet_extendWord]
          exact ⟨mem_cylinderSet.mpr fun _ ↦ rfl, hbit⟩
        · rw [hbit] at hstep1
          simp only [↓reduceIte] at hstep1
          change f₁ (finiteIter f₀ f₁ x₀ α) ∈ Icc 0 1 at hstep1
          have h1 : f₁ (finiteIter f₀ f₁ x₀ α) < f₁ a := h.strictMono_one hlt
          have h2 : f₁ a ≤ f₁ b := h.strictMono_one.monotone hab
          exact absurd (by linarith [hstep1.1] : (0 : ℝ) < 0) (lt_irrefl 0)
      · cases hbit : ω n
        · rw [hbit] at hstep1
          simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
          change f₀ (finiteIter f₀ f₁ x₀ α) ∈ Icc 0 1 at hstep1
          have h1 : f₀ a < f₀ (finiteIter f₀ f₁ x₀ α) := h.strictMono_zero hgt
          exact absurd (by linarith [hstep1.2] : (1 : ℝ) < 1) (lt_irrefl 1)
        · rw [cylinderSet_extendWord]
          exact ⟨mem_cylinderSet.mpr fun _ ↦ rfl, hbit⟩
      · cases hbit : ω n
        · rw [cylinderSet_extendWord]
          exact ⟨mem_cylinderSet.mpr fun _ ↦ rfl, hbit⟩
        · rw [hbit] at hstep1
          simp only [↓reduceIte] at hstep1
          change f₁ (finiteIter f₀ f₁ x₀ α) ∈ Icc 0 1 at hstep1
          have h1 : f₁ (finiteIter f₀ f₁ x₀ α) ≤ f₁ a :=
            h.strictMono_one.monotone (le_of_not_gt hgt)
          have h2 : f₁ a < f₁ b := h.strictMono_one hab_lt
          exact absurd (by linarith [hstep1.1] : (0 : ℝ) < 0) (lt_irrefl 0)
      · have hxa : finiteIter f₀ f₁ x₀ α = a := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        have hab_eq : a = b := le_antisymm hab (le_of_not_gt hab_lt)
        cases hbit1 : ω n
        · left
          rw [cylinderSet_extendWord, cylinderSet_extendWord]
          refine ⟨⟨mem_cylinderSet.mpr fun _ ↦ rfl, hbit1⟩, ?_⟩
          cases hbit2 : ω (n + 1)
          · rw [hbit1, hbit2] at hstep2
            simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
            change f₀ (f₀ (finiteIter f₀ f₁ x₀ α)) ∈ Icc 0 1 at hstep2
            rw [hxa, hf0a] at hstep2
            have h1 : f₀ a < f₀ 1 := h.strictMono_zero (by linarith)
            exact absurd (by linarith [hstep2.2] : (1 : ℝ) < 1) (lt_irrefl 1)
          · exact hbit2
        · right
          rw [cylinderSet_extendWord, cylinderSet_extendWord]
          refine ⟨⟨mem_cylinderSet.mpr fun _ ↦ rfl, hbit1⟩, ?_⟩
          cases hbit2 : ω (n + 1)
          · exact hbit2
          · rw [hbit1, hbit2] at hstep2
            simp only [↓reduceIte] at hstep2
            change f₁ (f₁ (finiteIter f₀ f₁ x₀ α)) ∈ Icc 0 1 at hstep2
            rw [hxa, hab_eq, hf1b] at hstep2
            have h1 : f₁ 0 < f₁ b := h.strictMono_one (by linarith)
            exact absurd (by linarith [hstep2.1] : (0 : ℝ) < 0) (lt_irrefl 0)
    exact mem_iUnion.mpr ⟨α, mem_iUnion.mpr ⟨hα, hmem_cover⟩⟩
  have hcover_sub : ∀ α : Fin n → Bool, cover α ⊆ cylinderSet α := by
    intro α
    simp only [cover]
    split_ifs
    · rw [cylinderSet_extendWord]
      exact inter_subset_left
    · rw [cylinderSet_extendWord]
      exact inter_subset_left
    · rw [cylinderSet_extendWord]
      exact inter_subset_left
    · rw [union_subset_iff]
      constructor <;>
      · rw [cylinderSet_extendWord, cylinderSet_extendWord]
        exact inter_subset_left.trans inter_subset_left
  have hdisj_ext : (↑I : Set (Fin n → Bool)).PairwiseDisjoint cover := by
    intro α hα β hβ hne
    exact (hdisj hα hβ hne).mono (hcover_sub α) (hcover_sub β)
  have hcover_meas : ∀ α : Fin n → Bool, MeasurableSet (cover α) := by
    intro α
    simp only [cover]
    split_ifs <;> simp [measurableSet_cylinderSet]
  have hcover_prob : ∀ α : Fin n → Bool,
      (bernoulliPathMeasure p).real (cover α) ≤
        max p (1 - p) * (bernoulliPathMeasure p).real (cylinderSet α) := by
    intro α
    simp only [cover]
    split_ifs
    · rw [prob_cylinderSet_extendWord hp0 hp1]
      simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_right (le_max_left p (1 - p)) measureReal_nonneg
    · rw [prob_cylinderSet_extendWord hp0 hp1]
      simp only [Bool.true_eq_false, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (le_max_right p (1 - p)) measureReal_nonneg
    · rw [prob_cylinderSet_extendWord hp0 hp1]
      simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_right (le_max_left p (1 - p)) measureReal_nonneg
    · have hdisj2 : Disjoint
          (cylinderSet (extendWord (extendWord α false) true))
          (cylinderSet (extendWord (extendWord α true) false)) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        rw [cylinderSet_extendWord, cylinderSet_extendWord] at h1 h2
        have hf : ω n = false := h1.1.2
        have ht : ω n = true := h2.1.2
        rw [hf] at ht
        contradiction
      rw [measureReal_union hdisj2 (measurableSet_cylinderSet _),
        prob_cylinderSet_extendWord hp0 hp1, prob_cylinderSet_extendWord hp0 hp1,
        prob_cylinderSet_extendWord hp0 hp1, prob_cylinderSet_extendWord hp0 hp1]
      simp only [↓reduceIte]
      have hquad : (1 - p) * (p * (bernoulliPathMeasure p).real (cylinderSet α)) +
          p * ((1 - p) * (bernoulliPathMeasure p).real (cylinderSet α)) ≤
          max p (1 - p) * (bernoulliPathMeasure p).real (cylinderSet α) := by
        have hnonneg : 0 ≤ (bernoulliPathMeasure p).real (cylinderSet α) := measureReal_nonneg
        have hpq : (1 - p) * p + p * (1 - p) ≤ max p (1 - p) := by
          cases le_total p (1 - p) with
          | inl hle =>
            rw [max_eq_right hle]
            nlinarith
          | inr hle =>
            rw [max_eq_left hle]
            nlinarith
        calc (1 - p) * (p * (bernoulliPathMeasure p).real (cylinderSet α)) +
              p * ((1 - p) * (bernoulliPathMeasure p).real (cylinderSet α))
            = ((1 - p) * p + p * (1 - p)) * (bernoulliPathMeasure p).real (cylinderSet α) := by
              ring
          _ ≤ max p (1 - p) * (bernoulliPathMeasure p).real (cylinderSet α) :=
              mul_le_mul_of_nonneg_right hpq hnonneg
      exact hquad
  calc (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (n + 2))
      ≤ (bernoulliPathMeasure p).real (⋃ α ∈ I, cover α) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ∑ α ∈ I, (bernoulliPathMeasure p).real (cover α) :=
        measureReal_biUnion_finset hdisj_ext (fun α _ ↦ hcover_meas α)
    _ ≤ ∑ α ∈ I, max p (1 - p) * (bernoulliPathMeasure p).real (cylinderSet α) :=
        Finset.sum_le_sum fun α _ ↦ hcover_prob α
    _ = max p (1 - p) * ∑ α ∈ I, (bernoulliPathMeasure p).real (cylinderSet α) := by
        rw [Finset.mul_sum]
    _ = max p (1 - p) * (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ n) := by
        rw [hprob_Bn]

/-- Lemma 2.5(iii) (`lemma:properties3`) of Mitrea–Sterk: for every $x_0 \in \mathbb{R}$ and
$0 < p < 1$, the set of trajectories remaining forever in $[0, 1]$ has
$\mathbb{P}_p$-measure $0$. -/
theorem IsRfiPair.prob_rfiSeq_mem_Icc {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x₀ : ℝ) :
    (bernoulliPathMeasure p).real
      {ω : BinarySeq | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1} = 0 := by
  let μ := max p (1 - p)
  have hμ0 : 0 ≤ μ := le_trans hp0.le (le_max_left p (1 - p))
  have hμ1 : μ < 1 := max_lt hp1 (by linarith)
  have hstep : ∀ k : ℕ,
      (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (2 * k)) ≤ μ ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    | succ m ih =>
      have hidx : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [hidx]
      calc (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (2 * m + 2))
          ≤ μ * (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (2 * m)) :=
            h.prob_trappedPrefixSet_add_two_le hp0.le hp1.le x₀ (2 * m)
        _ ≤ μ * μ ^ m := mul_le_mul_of_nonneg_left ih hμ0
        _ = μ ^ (m + 1) := by ring
  have hle : ∀ k : ℕ,
      (bernoulliPathMeasure p).real
        {ω : BinarySeq | ∀ m : ℕ, rfiSeq f₀ f₁ x₀ ω m ∈ Icc (0 : ℝ) 1} ≤ μ ^ k := by
    intro k
    calc (bernoulliPathMeasure p).real
          {ω : BinarySeq | ∀ m : ℕ, rfiSeq f₀ f₁ x₀ ω m ∈ Icc (0 : ℝ) 1}
        ≤ (bernoulliPathMeasure p).real (trappedPrefixSet f₀ f₁ x₀ (2 * k)) :=
          measureReal_mono (fun ω hω m _ ↦ hω m) (measure_ne_top _ _)
      _ ≤ μ ^ k := hstep k
  have htend : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1
  exact le_antisymm (ge_of_tendsto' htend hle) measureReal_nonneg

/-- Lemma 2.5(iv) (`lemma:properties3`) of Mitrea–Sterk:
$\mathbb{P}_p(\{x_n \to -\infty\}) = 1 - \mathbb{P}_p(\{x_n \to +\infty\})$. -/
theorem IsRfiPair.prob_rfiSeq_tendsto_atBot {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x₀ : ℝ) :
    (bernoulliPathMeasure p).real
      {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot} =
    1 - (bernoulliPathMeasure p).real
      {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} := by
  let A_bot := {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot}
  let A_mid := {ω : BinarySeq | ∀ n : ℕ, rfiSeq f₀ f₁ x₀ ω n ∈ Icc (0 : ℝ) 1}
  let A_top := {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop}
  have huniv : A_bot ∪ A_mid ∪ A_top = Set.univ := by
    ext ω
    simp only [mem_union, mem_univ, iff_true, A_bot, A_mid, A_top, mem_ofPred_eq]
    rcases h.trichotomy_rfiSeq x₀ ω with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  obtain ⟨hd1, hd2, hd3⟩ := rfiSeq_disjoint_regimes f₀ f₁ x₀
  have hd12 : Disjoint (A_bot ∪ A_mid) A_top := by
    rw [Set.disjoint_union_left]
    exact ⟨hd3, hd2.symm⟩
  have hm_bot : MeasurableSet A_bot := h.measurableSet_rfiSeq_tendsto_atBot x₀
  have hm_mid : MeasurableSet A_mid := h.measurableSet_rfiSeq_mem_Icc x₀
  have hm_top : MeasurableSet A_top := h.measurableSet_rfiSeq_tendsto_atTop x₀
  have hsum : (bernoulliPathMeasure p).real A_bot + (bernoulliPathMeasure p).real A_mid +
      (bernoulliPathMeasure p).real A_top = 1 := by
    rw [← measureReal_union hd1 hm_mid, ← measureReal_union hd12 hm_top, huniv, probReal_univ]
  have hmid0 : (bernoulliPathMeasure p).real A_mid = 0 := h.prob_rfiSeq_mem_Icc hp0 hp1 x₀
  linarith

/-- Lemma 2.5(ii) (`lemma:properties3`) of Mitrea–Sterk: if $x_0 \ge 1$ and $0 < p < 1$, then
$\mathbb{P}_p(\{x_n \to +\infty\}) = 1$. -/
theorem IsRfiPair.prob_rfiSeq_tendsto_atTop_of_one_le {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    (bernoulliPathMeasure p).real
      {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atTop} = 1 := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  have hf11 : f₁ 1 = 1 := hp.2.2.2.2.2.2.2.1
  have hempty : {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hbot
    have hone_lb : ∀ n : ℕ, 1 ≤ rfiSeq f₀ f₁ 1 ω n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [rfiSeq_succ]
        cases ω k
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ha1 : a ≤ 1 := by linarith [hp.2.1, hp.2.2.1]
          have hf0a : f₀ a = 1 := hp.2.2.2.2.2.1
          calc (1 : ℝ) = f₀ a := hf0a.symm
            _ ≤ f₀ (rfiSeq f₀ f₁ 1 ω k) := h.strictMono_zero.monotone (by linarith)
        · simp only [↓reduceIte]
          calc (1 : ℝ) = f₁ 1 := hf11.symm
            _ ≤ f₁ (rfiSeq f₀ f₁ 1 ω k) := h.strictMono_one.monotone ih
    have hge1 : ∀ n : ℕ, 1 ≤ rfiSeq f₀ f₁ x₀ ω n := fun n ↦
      le_trans (hone_lb n) (h.rfiSeq_mono_init hx₀ ω n)
    obtain ⟨n, hn⟩ := (tendsto_atBot.mp hbot 0).exists
    linarith [hge1 n]
  have hbot0 : (bernoulliPathMeasure p).real
      {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x₀ ω) atTop atBot} = 0 := by
    rw [hempty, measureReal_empty]
  have hrel := h.prob_rfiSeq_tendsto_atBot hp0 hp1 x₀
  linarith

end Papers.arxiv_2508_16327
