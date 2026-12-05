module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zouaoui Bekri and Nicola Fabiano, "Fixed Point Theory For Singh-Chatterjea Type Contractive
Mappings", arXiv:2510.11975 (v1, 2025-10-13), https://arxiv.org/abs/2510.11975. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2510_11975.NonBanachExample
public import Papers.arxiv_2510_11975.Preliminaries

/-!
# Section 3.2: Banach Contractions Are Eventually Singh–Chatterjea

Formalization of Section 3.2 (`CS-NZ-preprint.tex`, lines 288–361)
of Zouaoui Bekri and Nicola Fabiano, *Fixed Point Theory For Singh-Chatterjea Type Contractive
Mappings* (`arXiv:2510.11975v1`):

1. **Eventual Singh–Chatterjea transfer**: every Banach contraction $T : X \to X$ with constant
   $c \in [0, 1)$ satisfies the Singh–Chatterjea condition at some iterate order $p \ge 1$ with
   parameter $\alpha \in [0, 1/2)$ (and in fact $\alpha \in (0, 1/2)$), together with small-constant
   Banach-to-Chatterjea transfer for $c \in [0, 1/3)$ and boundary counterexamples at $c = 1/3$ and
   $\alpha = c$.
2. **Minimal iterate-order thresholds**: guard at $c = 0$ ($p_{\min} = 1$), exact least-order
   characterization of `minIterPowLeThird c` $= \lceil \ln 3 / (-\ln c) \rceil =
   \lceil \ln(1/3) / \ln c \rceil$ for $c^p \le 1/3$, boundary analysis at $c = 1/3$, agreement
   `minIterPowLeThird c = minIterPowLtThird c` whenever $c^{\mathrm{minIterPowLeThird}(c)} < 1/3$,
   and universal optimality of `minIterPowLtThird c` $= \lfloor \ln 3 / (-\ln c) \rfloor + 1$ across
   all $c$-Banach contractions.
3. **Concrete $c = 9/10$ benchmark**: exact threshold `minIterPowLeThird (9 / 10) = 11` and
   `minIterPowLtThird (9 / 10) = 11` via $(9/10)^{10} > 1/3 > (9/10)^{11}$, Singh–Chatterjea
   contraction of `nineTenthsMap` ($x \mapsto \frac{9}{10} x$) at $p = 11$, exact ratio $9/19 > 1/3$
   at $(1, 0)$, sharp Chatterjea interval $\alpha \in [c/(1+c), 1/2)$ for positive scalar maps
   $x \mapsto c x$ (yielding $[9/19, 1/2)$ for `nineTenthsMap` at $p = 1$), and signed $9/10$-Banach
   contractions failing the Singh–Chatterjea condition at $p = 1$ and for all $1 \le p \le 10$.
4. **Strict universality inclusion**: set-theoretic inclusion of Banach contractions inside the
   union of Singh–Chatterjea contractions over $p \ge 1$ on every pseudometric space, and strict
   inclusion on $[0, 1]$ (`Set.Icc (0 : ℝ) 1`, witnessed by `nonBanachMap`) and on $\mathbb{R}$.

## Main declarations

- **Eventual Singh–Chatterjea theorem & small-constant bridges**:
  - `Papers.«arxiv-2510.11975».banach_implies_eventually_singhChatterjea`
  - `Papers.«arxiv-2510.11975».banach_implies_eventually_pos_singhChatterjea`
  - `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.exists_isSinghChatterjeaContraction`
  - `Papers.«arxiv-2510.11975».IsBanachContraction.exists_isSinghChatterjeaContraction`
  - `Papers.«arxiv-2510.11975».banach_lt_third_isChatterjea`
  - `Papers.«arxiv-2510.11975».counterexample_banach_third_not_chatterjea`
  - `Papers.«arxiv-2510.11975».counterexample_banach_chatterjea_same_const`
- **Minimal iterate-order formulas & optimality**:
  - `Papers.«arxiv-2510.11975».isLeast_pow_le_third_zero`
  - `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_one_of_dist_le_zero_mul`
  - `Papers.«arxiv-2510.11975».isLeast_singhChatterjea_order_of_dist_le_zero_mul`
  - `Papers.«arxiv-2510.11975».minIterPowLeThird_isLeast_pow_le_third`
  - `Papers.«arxiv-2510.11975».minIterPowLeThird_one_third_eq_one`
  - `Papers.«arxiv-2510.11975».minIterPowLtThird_one_third_eq_two`
  - `Papers.«arxiv-2510.11975».counterexample_ceil_formula_at_one_third`
  - `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_neg_third_two`
  - `Papers.«arxiv-2510.11975».minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt`
  - `Papers.«arxiv-2510.11975».isSinghChatterjea_at_minIterPowLeThird_of_pow_lt`
  - `Papers.«arxiv-2510.11975».minIterPowLtThird_universal_minimal`
- **Concrete $c = 9/10$ benchmark & sharp scalar Chatterjea threshold**:
  - `Papers.«arxiv-2510.11975».nineTenthsMap`, `Papers.«arxiv-2510.11975».nineTenthsMap_def`,
    `Papers.«arxiv-2510.11975».nineTenthsMap_apply`
  - `Papers.«arxiv-2510.11975».isBanachContraction_nineTenthsMap`
  - `Papers.«arxiv-2510.11975».nine_tenths_pow_ten_gt_third`,
    `Papers.«arxiv-2510.11975».nine_tenths_pow_eleven_lt_third`
  - `Papers.«arxiv-2510.11975».minIterPowLeThird_nine_tenths`,
    `Papers.«arxiv-2510.11975».minIterPowLtThird_nine_tenths`
  - `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_nineTenthsMap_eleven`
  - `Papers.«arxiv-2510.11975».nineTenthsMap_chatterjea_ratio_one_zero`
  - `Papers.«arxiv-2510.11975».isChatterjeaContraction_pos_mul`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_pos_mul_iff`,
    `Papers.«arxiv-2510.11975».exists_isChatterjeaContraction_pos_mul`
  - `Papers.«arxiv-2510.11975».isChatterjeaContraction_nineTenthsMap_iff`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_nineTenthsMap_half_witness`
  - `Papers.«arxiv-2510.11975».isBanachContraction_neg_nine_tenths`,
    `Papers.«arxiv-2510.11975».not_isChatterjeaContraction_neg_nine_tenths`,
    `Papers.«arxiv-2510.11975».exists_nine_tenths_banach_sharp_order_eleven`
- **Universality & strict inclusion**:
  - `Papers.«arxiv-2510.11975».setOf_exists_isBanachContraction_eq`
  - `Papers.«arxiv-2510.11975».iUnion_singhChatterjea_eq_setOf`
  - `Papers.«arxiv-2510.11975».banach_subset_iUnion_singhChatterjea`
  - `Papers.«arxiv-2510.11975».not_isNonnegBanachContraction_nonBanachMap`
  - `Papers.«arxiv-2510.11975».banach_ssubset_singhChatterjea_Icc`,
    `Papers.«arxiv-2510.11975».banach_ssubset_iUnion_singhChatterjea_Icc`,
    `Papers.«arxiv-2510.11975».banach_ssubset_singhChatterjea_real`

## Source correspondence

- Specification file: `CS-NZ-preprint.tex` (`arXiv:2510.11975v1`)
- Section 3.2 (lines 288–361):
  - Lines 292–302 (eventual Singh–Chatterjea theorem for Banach contractions):
    `Papers.«arxiv-2510.11975».banach_implies_eventually_singhChatterjea`,
    `Papers.«arxiv-2510.11975».banach_implies_eventually_pos_singhChatterjea`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.exists_isSinghChatterjeaContraction`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.exists_isSinghChatterjeaContraction`.
  - Lines 304–318 (iterate Lipschitz bound and small-constant Banach-to-Chatterjea step):
    `dist_iterate_le_pow_mul_of_dist_le_mul`,
    `Papers.«arxiv-2510.11975».banach_lt_third_isChatterjea`,
    `Papers.«arxiv-2510.11975».counterexample_banach_third_not_chatterjea`,
    `Papers.«arxiv-2510.11975».counterexample_banach_chatterjea_same_const`.
  - Lines 320–326 (minimal iterate order $p_{\min}$):
    `Papers.«arxiv-2510.11975».isLeast_pow_le_third_zero`,
    `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_one_of_dist_le_zero_mul`,
    `Papers.«arxiv-2510.11975».isLeast_singhChatterjea_order_of_dist_le_zero_mul`,
    `Papers.«arxiv-2510.11975».minIterPowLeThird_isLeast_pow_le_third`,
    `Papers.«arxiv-2510.11975».minIterPowLeThird_one_third_eq_one`,
    `Papers.«arxiv-2510.11975».minIterPowLtThird_one_third_eq_two`,
    `Papers.«arxiv-2510.11975».counterexample_ceil_formula_at_one_third`,
    `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_neg_third_two`,
    `Papers.«arxiv-2510.11975».minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt`,
    `Papers.«arxiv-2510.11975».isSinghChatterjea_at_minIterPowLeThird_of_pow_lt`,
    `Papers.«arxiv-2510.11975».minIterPowLtThird_universal_minimal`.
  - Lines 328–349 (concrete $\lambda = 0.9$ example):
    `Papers.«arxiv-2510.11975».nineTenthsMap`,
    `Papers.«arxiv-2510.11975».isBanachContraction_nineTenthsMap`,
    `Papers.«arxiv-2510.11975».nine_tenths_pow_ten_gt_third`,
    `Papers.«arxiv-2510.11975».nine_tenths_pow_eleven_lt_third`,
    `Papers.«arxiv-2510.11975».minIterPowLeThird_nine_tenths`,
    `Papers.«arxiv-2510.11975».minIterPowLtThird_nine_tenths`,
    `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_nineTenthsMap_eleven`,
    `Papers.«arxiv-2510.11975».nineTenthsMap_chatterjea_ratio_one_zero`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_pos_mul`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_pos_mul_iff`,
    `Papers.«arxiv-2510.11975».exists_isChatterjeaContraction_pos_mul`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_nineTenthsMap_iff`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_nineTenthsMap_half_witness`,
    `Papers.«arxiv-2510.11975».isBanachContraction_neg_nine_tenths`,
    `Papers.«arxiv-2510.11975».not_isChatterjeaContraction_neg_nine_tenths`,
    `Papers.«arxiv-2510.11975».exists_nine_tenths_banach_sharp_order_eleven`.
  - Lines 351–361 (universality and strict inclusion via Section 3.1):
    `Papers.«arxiv-2510.11975».setOf_exists_isBanachContraction_eq`,
    `Papers.«arxiv-2510.11975».iUnion_singhChatterjea_eq_setOf`,
    `Papers.«arxiv-2510.11975».banach_subset_iUnion_singhChatterjea`,
    `Papers.«arxiv-2510.11975».not_isNonnegBanachContraction_nonBanachMap`,
    `Papers.«arxiv-2510.11975».banach_ssubset_singhChatterjea_Icc`,
    `Papers.«arxiv-2510.11975».banach_ssubset_iUnion_singhChatterjea_Icc`,
    `Papers.«arxiv-2510.11975».banach_ssubset_singhChatterjea_real`.

## Mathematical remarks

- **Banach-to-Chatterjea parameter shift**: Any $c$-Banach contraction with $0 \le c < 1/3$ is a
  Chatterjea contraction with transformed parameter $\frac{c}{1 - c} < \frac{1}{2}$
  (`banach_lt_third_isChatterjea`). At $c = 1/3$, $x \mapsto -\frac{1}{3} x$ on $\mathbb{R}$ fails
  the Chatterjea condition for every $\alpha < 1/2$ (`counterexample_banach_third_not_chatterjea`),
  and for $0 < c < 1/3$ the map $x \mapsto -c x$ fails `IsChatterjeaContraction c`
  (`counterexample_banach_chatterjea_same_const`).
- **Exact-root boundary in minimal iterate order**: For $c \in (0, 1)$,
  `minIterPowLeThird c` $= \lceil \ln 3 / (-\ln c) \rceil$ is the least $p \ge 1$ with
  $c^p \le 1/3$ (`minIterPowLeThird_isLeast_pow_le_third`), and agrees with
  `minIterPowLtThird c` $= \lfloor \ln 3 / (-\ln c) \rfloor + 1$ whenever
  $c^{\mathrm{minIterPowLeThird}(c)} < 1/3$ (`isSinghChatterjea_at_minIterPowLeThird_of_pow_lt`).
  At exact-root values such as $c = 1/3$, $x \mapsto -\frac{1}{3} x$ requires order
  `minIterPowLtThird (1 / 3) = 2` (`counterexample_ceil_formula_at_one_third`,
  `isSinghChatterjeaContraction_neg_third_two`), and `minIterPowLtThird` is universally minimal
  over all $c$-Banach contractions (`minIterPowLtThird_universal_minimal`).
- **Positive vs. signed scalar contractions at $c = 9/10$**: For $c \ge 0$, the identity
  $(x - c y) - (y - c x) = (1 + c)(x - y)$ implies that $x \mapsto c x$ on $\mathbb{R}$ satisfies
  `IsChatterjeaContraction α` at $p = 1$ if and only if $\frac{c}{1 + c} \le \alpha < \frac{1}{2}$
  (`isChatterjeaContraction_pos_mul_iff`, `isChatterjeaContraction_nineTenthsMap_iff`,
  `isChatterjeaContraction_nineTenthsMap_half_witness`). Reversing orientation
  ($x \mapsto -\frac{9}{10} x$, `not_isChatterjeaContraction_neg_nine_tenths`) or using signed
  cyclic shifts (`exists_nine_tenths_banach_sharp_order_eleven`) gives explicit
  $\frac{9}{10}$-Banach contractions failing the Chatterjea condition at $p = 1$ and for all
  $1 \le p \le 10$ while succeeding at $p = 11$.
-/

@[expose] public section

namespace Papers.arxiv_2510_11975

open Function Set
open scoped NNReal

section EventualSinghChatterjea

/-- Every Banach contraction on a metric space with constant $c \in [0, 1)$ is eventually a
Singh–Chatterjea contraction: there exist $p \ge 1$ and $\alpha \in [0, 1/2)$ such that
$d(T^{[p]} x, T^{[p]} y) \le \alpha \bigl(d(x, T^{[p]} y) + d(y, T^{[p]} x)\bigr)$ for all
$x, y \in X$. -/
theorem banach_implies_eventually_singhChatterjea {X : Type*} [MetricSpace X] {T : X → X}
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hT : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    ∃ (p : ℕ) (α : ℝ), 1 ≤ p ∧ 0 ≤ α ∧ α < 1 / 2 ∧
      ∀ x y : X, dist (T^[p] x) (T^[p] y) ≤ α * (dist x (T^[p] y) + dist y (T^[p] x)) := by
  obtain ⟨p, α, hSC⟩ := exists_isSinghChatterjeaContraction_of_dist_le_mul hc₀ hc₁ hT
  obtain ⟨hp, hCh⟩ := isSinghChatterjeaContraction_iff.mp hSC
  obtain ⟨hα₀, hα₁, hineq⟩ := isChatterjeaContraction_iff.mp hCh
  exact ⟨p, α, hp, hα₀, hα₁, hineq⟩

/-- Strict-parameter refinement: every Banach contraction on a metric space with constant
$c \in [0, 1)$ satisfies the Singh–Chatterjea inequality for some $p \ge 1$ and strictly positive
parameter $\alpha \in (0, 1/2)$. -/
theorem banach_implies_eventually_pos_singhChatterjea {X : Type*} [MetricSpace X] {T : X → X}
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) (hT : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    ∃ (p : ℕ) (α : ℝ), 1 ≤ p ∧ 0 < α ∧ α < 1 / 2 ∧
      ∀ x y : X, dist (T^[p] x) (T^[p] y) ≤ α * (dist x (T^[p] y) + dist y (T^[p] x)) := by
  obtain ⟨p, α, hα₀, hα₁, hSC⟩ :=
    exists_pos_isSinghChatterjeaContraction_of_dist_le_mul hc₀ hc₁ hT
  obtain ⟨hp, hCh⟩ := isSinghChatterjeaContraction_iff.mp hSC
  exact ⟨p, α, hp, hα₀, hα₁, (isChatterjeaContraction_iff.mp hCh).2.2⟩

/-- Every `IsNonnegBanachContraction c T` on a pseudometric space admits an iterate order $p \ge 1$
and parameter $\alpha \in [0, 1/2)$ satisfying `IsSinghChatterjeaContraction p α T`. -/
theorem IsNonnegBanachContraction.exists_isSinghChatterjeaContraction {X : Type*}
    [PseudoMetricSpace X] {c : ℝ} {T : X → X} (h : IsNonnegBanachContraction c T) :
    ∃ p α, IsSinghChatterjeaContraction p α T := by
  obtain ⟨hc₀, hc₁, hT⟩ := isNonnegBanachContraction_iff.mp h
  exact exists_isSinghChatterjeaContraction_of_dist_le_mul hc₀ hc₁ hT

/-- Every strict-parameter `IsBanachContraction c T` on a pseudometric space admits an iterate
order $p \ge 1$ and parameter $\alpha \in [0, 1/2)$ satisfying
`IsSinghChatterjeaContraction p α T`. -/
theorem IsBanachContraction.exists_isSinghChatterjeaContraction {X : Type*}
    [PseudoMetricSpace X] {c : ℝ} {T : X → X} (h : IsBanachContraction c T) :
    ∃ p α, IsSinghChatterjeaContraction p α T :=
  h.isNonnegBanachContraction.exists_isSinghChatterjeaContraction

/-- Repaired small-constant Banach-to-Chatterjea bridge: any self-mapping $T : X \to X$ on a
pseudometric space satisfying $d(Tx, Ty) \le c \, d(x, y)$ with $0 \le c < 1/3$ is a Chatterjea
contraction with parameter $\frac{c}{1 - c} \in [0, 1/2)$. -/
theorem banach_lt_third_isChatterjea {X : Type*} [PseudoMetricSpace X] {c : ℝ} {T : X → X}
    (hc₀ : 0 ≤ c) (hc₁ : c < 1 / 3) (hT : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    IsChatterjeaContraction (c / (1 - c)) T :=
  IsChatterjeaContraction.of_dist_le_mul hc₀ hc₁ hT

/-- Boundary counterexample at $c = 1/3$: the linear contraction $x \mapsto -\frac{1}{3} x$ on
$\mathbb{R}$ satisfies $d(Tx, Ty) \le \frac{1}{3} d(x, y)$ for all $x, y \in \mathbb{R}$, yet fails
`IsChatterjeaContraction α` for every $\alpha \in \mathbb{R}$. -/
theorem counterexample_banach_third_not_chatterjea :
    (∀ x y : ℝ, dist (-(1 / 3 : ℝ) * x) (-(1 / 3 : ℝ) * y) ≤ (1 / 3) * dist x y) ∧
      ∀ α : ℝ, ¬ IsChatterjeaContraction α (fun x : ℝ ↦ -(1 / 3) * x) := by
  refine ⟨fun x y ↦ ?_, not_isChatterjeaContraction_neg_third_mul⟩
  simp only [Real.dist_eq]
  rw [show -(1 / 3 : ℝ) * x - -(1 / 3 : ℝ) * y = -(1 / 3 : ℝ) * (x - y) by ring, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]

/-- Parameter-shift counterexample for $0 < c < 1/3$: the linear contraction $x \mapsto -c x$ on
$\mathbb{R}$ satisfies $d(Tx, Ty) \le c \, d(x, y)$ for all $x, y \in \mathbb{R}$, yet fails
`IsChatterjeaContraction c` with the unshifted constant $\alpha = c$. -/
theorem counterexample_banach_chatterjea_same_const {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1 / 3) :
    (∀ x y : ℝ, dist (-c * x) (-c * y) ≤ c * dist x y) ∧
      ¬ IsChatterjeaContraction c (fun x : ℝ ↦ -c * x) := by
  refine ⟨fun x y ↦ ?_, neg_mul_fails_chatterjea_same_const hc₀ hc₁⟩
  simp only [Real.dist_eq]
  rw [show -c * x - -c * y = -c * (x - y) by ring, abs_mul, abs_neg, abs_of_pos hc₀]

end EventualSinghChatterjea

section MinimalIterateOrder

/-- Guarded $c = 0$ case: $p = 1$ is the least positive integer satisfying $0^p \le 1/3$. -/
theorem isLeast_pow_le_third_zero :
    IsLeast {p : ℕ | 1 ≤ p ∧ (0 : ℝ) ^ p ≤ 1 / 3} 1 :=
  ⟨⟨le_rfl, by norm_num⟩, fun _ hp ↦ hp.1⟩

/-- Guarded $c = 0$ case: any $0$-Lipschitz self-map on a pseudometric space is already a
Singh–Chatterjea contraction at order $p = 1$ and parameter $\alpha = 0$. -/
theorem isSinghChatterjeaContraction_one_of_dist_le_zero_mul {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : ∀ x y : X, dist (T x) (T y) ≤ 0 * dist x y) :
    IsSinghChatterjeaContraction 1 0 T := by
  simpa using IsSinghChatterjeaContraction.of_dist_le_mul (p := 1) (c := 0) le_rfl le_rfl
    (by norm_num) hT

/-- Guarded $c = 0$ case: for any $0$-Lipschitz self-map $T$, the minimal Singh–Chatterjea order is
$p_{\min} = 1$. -/
theorem isLeast_singhChatterjea_order_of_dist_le_zero_mul {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : ∀ x y : X, dist (T x) (T y) ≤ 0 * dist x y) :
    IsLeast {p : ℕ | ∃ α : ℝ, IsSinghChatterjeaContraction p α T} 1 :=
  ⟨⟨0, isSinghChatterjeaContraction_one_of_dist_le_zero_mul hT⟩,
    fun _ ⟨_, hSC⟩ ↦ hSC.pos_order⟩

/-- Exact least-order characterization for $c \in (0, 1)$:
`minIterPowLeThird c` $= \lceil \ln 3 / (-\ln c) \rceil = \lceil \ln(1/3) / \ln c \rceil$ is the
least integer $p \ge 1$ satisfying $c^p \le 1/3$. -/
theorem minIterPowLeThird_isLeast_pow_le_third {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    IsLeast {p : ℕ | 1 ≤ p ∧ c ^ p ≤ 1 / 3} (minIterPowLeThird c) :=
  ⟨⟨one_le_minIterPowLeThird hc₀ hc₁, pow_minIterPowLeThird_le_third hc₀ hc₁⟩,
    fun _ ⟨hp, hpow⟩ ↦ (minIterPowLeThird_le_iff hc₀ hc₁ hp).mpr hpow⟩

/-- At the boundary value $c = 1/3$, the ceiling threshold `minIterPowLeThird (1 / 3)` equals
$1$. -/
theorem minIterPowLeThird_one_third_eq_one : minIterPowLeThird (1 / 3) = 1 := by
  apply le_antisymm
  · exact (minIterPowLeThird_le_iff (by norm_num) (by norm_num) le_rfl).mpr (by norm_num)
  · exact one_le_minIterPowLeThird (by norm_num) (by norm_num)

/-- At the boundary value $c = 1/3$, the strict-inequality threshold `minIterPowLtThird (1 / 3)`
equals $2$. -/
theorem minIterPowLtThird_one_third_eq_two : minIterPowLtThird (1 / 3) = 2 := by
  apply le_antisymm
  · exact (minIterPowLtThird_le_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  · by_contra! hlt
    have h1 : minIterPowLtThird (1 / 3) ≤ 1 := by omega
    have hpow := (minIterPowLtThird_le_iff (by norm_num) (by norm_num) le_rfl).mp h1
    norm_num at hpow

/-- Boundary counterexample to sufficiency of `minIterPowLeThird c` at $c = 1/3$: the map
$x \mapsto -\frac{1}{3} x$ is a strict-parameter $\frac{1}{3}$-Banach contraction with
`minIterPowLeThird (1 / 3) = 1`, yet fails `IsSinghChatterjeaContraction` at order
`minIterPowLeThird (1 / 3)` for every $\alpha \in \mathbb{R}$. -/
theorem counterexample_ceil_formula_at_one_third :
    IsBanachContraction (1 / 3) (fun x : ℝ ↦ -(1 / 3) * x) ∧
      minIterPowLeThird (1 / 3) = 1 ∧
      ∀ α : ℝ, ¬ IsSinghChatterjeaContraction (minIterPowLeThird (1 / 3)) α
        (fun x : ℝ ↦ -(1 / 3) * x) := by
  refine ⟨isBanachContraction_iff.mpr ⟨by norm_num, by norm_num,
    counterexample_banach_third_not_chatterjea.1⟩, minIterPowLeThird_one_third_eq_one,
    fun α hSC ↦ ?_⟩
  rw [minIterPowLeThird_one_third_eq_one] at hSC
  exact not_isChatterjeaContraction_neg_third_mul α hSC.isChatterjeaContraction

/-- At $p = \mathrm{minIterPowLtThird}(1 / 3) = 2$, the boundary map $x \mapsto -\frac{1}{3} x$ is
a Singh–Chatterjea contraction with parameter $\frac{(1/3)^2}{1 - (1/3)^2} = \frac{1}{8}$. -/
theorem isSinghChatterjeaContraction_neg_third_two :
    IsSinghChatterjeaContraction 2 (1 / 8) (fun x : ℝ ↦ -(1 / 3) * x) := by
  have h := isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird (c := 1 / 3)
    (by norm_num) (by norm_num) counterexample_banach_third_not_chatterjea.1
  rw [minIterPowLtThird_one_third_eq_two,
    show ((1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ) ^ 2)) = 1 / 8 by norm_num] at h
  exact h

/-- Whenever $c \in (0, 1)$ satisfies the strict inequality $c^{\mathrm{minIterPowLeThird}(c)} <
1/3$ (in particular whenever $1/3$ is not an integer power of $c$), the ceiling formula
`minIterPowLeThird c` and floor-plus-one formula `minIterPowLtThird c` coincide. -/
theorem minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1)
    (hpow : c ^ minIterPowLeThird c < 1 / 3) :
    minIterPowLeThird c = minIterPowLtThird c := by
  apply le_antisymm
  · exact (minIterPowLeThird_le_iff hc₀ hc₁ (one_le_minIterPowLtThird c)).mpr
      (pow_minIterPowLtThird_lt_third hc₀ hc₁).le
  · exact (minIterPowLtThird_le_iff hc₀ hc₁ (one_le_minIterPowLeThird hc₀ hc₁)).mpr hpow

/-- Whenever $c \in (0, 1)$ satisfies $c^{\mathrm{minIterPowLeThird}(c)} < 1/3$, every $c$-Banach
contraction is already a Singh–Chatterjea contraction at the ceiling order `minIterPowLeThird c`
with parameter $\frac{c^p}{1 - c^p}$. -/
theorem isSinghChatterjea_at_minIterPowLeThird_of_pow_lt {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) (hpow : c ^ minIterPowLeThird c < 1 / 3) {T : X → X}
    (hT : ∀ x y : X, dist (T x) (T y) ≤ c * dist x y) :
    IsSinghChatterjeaContraction (minIterPowLeThird c)
      (c ^ minIterPowLeThird c / (1 - c ^ minIterPowLeThird c)) T := by
  rw [minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt hc₀ hc₁ hpow]
  exact isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird hc₀ hc₁ hT

/-- Universal optimality of `minIterPowLtThird c` $= \lfloor \ln 3 / (-\ln c) \rfloor + 1$: for
every $c \in (0, 1)$, `minIterPowLtThird c` is the least order $p \ge 1$ such that *every*
$c$-Banach contraction on a metric space is a Singh–Chatterjea contraction of order $p$. -/
theorem minIterPowLtThird_universal_minimal {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    IsLeast
      {p : ℕ | 1 ≤ p ∧ ∀ (X : Type) [MetricSpace X] (T : X → X),
        (∀ x y : X, dist (T x) (T y) ≤ c * dist x y) →
          ∃ α : ℝ, IsSinghChatterjeaContraction p α T}
      (minIterPowLtThird c) := by
  refine ⟨⟨one_le_minIterPowLtThird c, fun X _ T hT ↦
    ⟨_, isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird hc₀ hc₁ hT⟩⟩, ?_⟩
  rintro p ⟨hp, huniv⟩
  by_contra! hlt
  have hnotlt : ¬ minIterPowLtThird c ≤ p := not_le.mpr hlt
  rw [minIterPowLtThird_le_iff hc₀ hc₁ hp] at hnotlt
  obtain ⟨T, _, _, _, hlip, hfail⟩ :=
    exists_banach_not_isSinghChatterjeaContraction_le hc₀ hc₁ hp (not_lt.mp hnotlt)
  obtain ⟨α, hSC⟩ := huniv _ T hlip
  exact hfail p hp le_rfl α hSC

end MinimalIterateOrder

section NineTenthsExample

/-- Concrete linear Banach contraction $T : \mathbb{R} \to \mathbb{R}$ defined by
$T(x) = \frac{9}{10} x$ ($0.9 x$). -/
noncomputable def nineTenthsMap (x : ℝ) : ℝ := (9 / 10) * x

/-- Explicit unfolding formula for `nineTenthsMap`. -/
lemma nineTenthsMap_def : nineTenthsMap = fun x : ℝ ↦ (9 / 10) * x := rfl

/-- Evaluation formula for `nineTenthsMap x`. -/
@[simp, grind =]
lemma nineTenthsMap_apply (x : ℝ) : nineTenthsMap x = (9 / 10) * x := rfl

/-- `nineTenthsMap` is a strict-parameter Banach contraction on $\mathbb{R}$ with constant
$9 / 10$. -/
theorem isBanachContraction_nineTenthsMap : IsBanachContraction (9 / 10) nineTenthsMap := by
  refine isBanachContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, nineTenthsMap_apply]
  rw [show (9 / 10 : ℝ) * x - (9 / 10) * y = (9 / 10 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]

/-- At $p = 10$, $(9 / 10)^{10} > 1 / 3$. -/
theorem nine_tenths_pow_ten_gt_third : (1 / 3 : ℝ) < (9 / 10 : ℝ) ^ 10 := by norm_num

/-- At $p = 11$, $(9 / 10)^{11} < 1 / 3$. -/
theorem nine_tenths_pow_eleven_lt_third : (9 / 10 : ℝ) ^ 11 < 1 / 3 := by norm_num

/-- Exact evaluation $\mathrm{minIterPowLeThird}(9 / 10) = 11$. -/
theorem minIterPowLeThird_nine_tenths : minIterPowLeThird (9 / 10) = 11 := by
  have hle : minIterPowLeThird (9 / 10) ≤ 11 :=
    (minIterPowLeThird_le_iff (by norm_num) (by norm_num) (by norm_num)).mpr
      nine_tenths_pow_eleven_lt_third.le
  have hgt : ¬ minIterPowLeThird (9 / 10) ≤ 10 := by
    rw [minIterPowLeThird_le_iff (by norm_num) (by norm_num) (by norm_num)]
    exact not_le.mpr nine_tenths_pow_ten_gt_third
  omega

/-- Exact evaluation $\mathrm{minIterPowLtThird}(9 / 10) = 11$. -/
theorem minIterPowLtThird_nine_tenths : minIterPowLtThird (9 / 10) = 11 := by
  rw [← minIterPowLeThird_eq_minIterPowLtThird_of_pow_lt (by norm_num) (by norm_num)
    (by simpa only [minIterPowLeThird_nine_tenths] using nine_tenths_pow_eleven_lt_third)]
  exact minIterPowLeThird_nine_tenths

/-- `nineTenthsMap` is a Singh–Chatterjea contraction of order $11$ with parameter
$\frac{(9/10)^{11}}{1 - (9/10)^{11}} < \frac{1}{2}$. -/
theorem isSinghChatterjeaContraction_nineTenthsMap_eleven :
    IsSinghChatterjeaContraction 11
      ((9 / 10 : ℝ) ^ 11 / (1 - (9 / 10 : ℝ) ^ 11)) nineTenthsMap := by
  have h := isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird (c := 9 / 10)
    (by norm_num) (by norm_num) (isBanachContraction_iff.mp isBanachContraction_nineTenthsMap).2.2
  simpa only [minIterPowLtThird_nine_tenths] using h

/-- Exact Chatterjea quotient of `nineTenthsMap` at $(x, y) = (1, 0)$:
$d(T(1), T(0)) = 9/10$, $d(1, T(0)) + d(0, T(1)) = 19/10$, and their ratio equals $9/19 > 1/3$. -/
theorem nineTenthsMap_chatterjea_ratio_one_zero :
    dist (nineTenthsMap 1) (nineTenthsMap 0) = 9 / 10 ∧
      dist 1 (nineTenthsMap 0) + dist 0 (nineTenthsMap 1) = 19 / 10 ∧
      dist (nineTenthsMap 1) (nineTenthsMap 0) /
          (dist 1 (nineTenthsMap 0) + dist 0 (nineTenthsMap 1)) = 9 / 19 ∧
      (1 / 3 : ℝ) < 9 / 19 := by
  norm_num [Real.dist_eq, nineTenthsMap_apply]

/-- Every nonnegative scalar multiplication $x \mapsto c x$ on $\mathbb{R}$ ($c \ge 0$) satisfies
`IsChatterjeaContraction α` whenever $\frac{c}{1 + c} \le \alpha < \frac{1}{2}$, via the identity
$(x - c y) - (y - c x) = (1 + c)(x - y)$. -/
theorem isChatterjeaContraction_pos_mul {c α : ℝ} (hc₀ : 0 ≤ c) (hα_lo : c / (1 + c) ≤ α)
    (hα_hi : α < 1 / 2) : IsChatterjeaContraction α (fun x : ℝ ↦ c * x) := by
  have hden : 0 < 1 + c := by linarith
  have hratio_nonneg : 0 ≤ c / (1 + c) := div_nonneg hc₀ hden.le
  refine isChatterjeaContraction_iff.mpr ⟨hratio_nonneg.trans hα_lo, hα_hi, fun x y ↦ ?_⟩
  simp only [Real.dist_eq]
  have htri : (1 + c) * |x - y| ≤ |x - c * y| + |y - c * x| := by
    have habs := abs_sub_le (x - c * y) 0 (y - c * x)
    rw [sub_zero, zero_sub, abs_neg,
      show (x - c * y) - (y - c * x) = (1 + c) * (x - y) by ring, abs_mul,
      abs_of_pos hden] at habs
    exact habs
  rw [show c * x - c * y = c * (x - y) by ring, abs_mul, abs_of_nonneg hc₀]
  calc c * |x - y|
      = (c / (1 + c)) * ((1 + c) * |x - y|) := by
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff hden.ne').mpr (by ring)
    _ ≤ (c / (1 + c)) * (|x - c * y| + |y - c * x|) :=
        mul_le_mul_of_nonneg_left htri hratio_nonneg
    _ ≤ α * (|x - c * y| + |y - c * x|) :=
        mul_le_mul_of_nonneg_right hα_lo (by positivity)

/-- Sharp characterization of the Chatterjea parameter range for nonnegative scalar multiplication
$x \mapsto c x$ on $\mathbb{R}$ ($c \ge 0$): `IsChatterjeaContraction α (fun x ↦ c * x)` holds if
and only if $\frac{c}{1 + c} \le \alpha < \frac{1}{2}$. -/
theorem isChatterjeaContraction_pos_mul_iff {c α : ℝ} (hc₀ : 0 ≤ c) :
    IsChatterjeaContraction α (fun x : ℝ ↦ c * x) ↔ c / (1 + c) ≤ α ∧ α < 1 / 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ ↦ isChatterjeaContraction_pos_mul hc₀ hlo hhi⟩
  obtain ⟨_, hhi, hineq⟩ := isChatterjeaContraction_iff.mp h
  have h10 := hineq 1 0
  simp only [Real.dist_eq, mul_one, mul_zero, sub_zero, zero_sub, abs_neg,
    abs_of_nonneg hc₀, abs_one] at h10
  exact ⟨(div_le_iff₀ (by linarith : 0 < 1 + c)).mpr (by linarith), hhi⟩

/-- Every nonnegative scalar Banach contraction $x \mapsto c x$ on $\mathbb{R}$ with $0 \le c < 1$
is already a Chatterjea contraction at order $p = 1$, since $\frac{c}{1 + c} < \frac{1}{2}$. -/
theorem exists_isChatterjeaContraction_pos_mul {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ α : ℝ, c / (1 + c) ≤ α ∧ α < 1 / 2 ∧
      IsChatterjeaContraction α (fun x : ℝ ↦ c * x) := by
  have hden : 0 < 1 + c := by linarith
  have hlt : c / (1 + c) < 1 / 2 := (div_lt_iff₀ hden).mpr (by linarith)
  refine ⟨(c / (1 + c) + 1 / 2) / 2, by linarith, by linarith, ?_⟩
  exact isChatterjeaContraction_pos_mul hc₀ (by linarith) (by linarith)

/-- Sharp Chatterjea parameter characterization for `nineTenthsMap`:
`IsChatterjeaContraction α nineTenthsMap` holds if and only if $\frac{9}{19} \le \alpha <
\frac{1}{2}$. -/
theorem isChatterjeaContraction_nineTenthsMap_iff {α : ℝ} :
    IsChatterjeaContraction α nineTenthsMap ↔ 9 / 19 ≤ α ∧ α < 1 / 2 := by
  rw [nineTenthsMap_def, isChatterjeaContraction_pos_mul_iff (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  norm_num

/-- Explicit witness $\alpha = 19 / 39 \in [9 / 19, 1 / 2)$ showing that `nineTenthsMap`
($x \mapsto 0.9 x$) is already a Chatterjea contraction at $p = 1$. -/
theorem isChatterjeaContraction_nineTenthsMap_half_witness :
    IsChatterjeaContraction (19 / 39) nineTenthsMap :=
  isChatterjeaContraction_nineTenthsMap_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Reversed-sign $\frac{9}{10}$-contraction: $x \mapsto -\frac{9}{10} x$ is a strict-parameter
Banach contraction on $\mathbb{R}$ with constant $9 / 10$. -/
theorem isBanachContraction_neg_nine_tenths :
    IsBanachContraction (9 / 10) (fun x : ℝ ↦ -(9 / 10) * x) := by
  refine isBanachContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq]
  rw [show -(9 / 10 : ℝ) * x - -(9 / 10) * y = -(9 / 10 : ℝ) * (x - y) by ring, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]

/-- Reversed-sign repair at $p = 1$: unlike `nineTenthsMap`, the $\frac{9}{10}$-Banach contraction
$x \mapsto -\frac{9}{10} x$ on $\mathbb{R}$ fails `IsChatterjeaContraction α` for every
$\alpha \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_neg_nine_tenths (α : ℝ) :
    ¬ IsChatterjeaContraction α (fun x : ℝ ↦ -(9 / 10) * x) := by
  intro h
  obtain ⟨_, hα₁, hineq⟩ := isChatterjeaContraction_iff.mp h
  have hle := hineq 1 (-1)
  norm_num [Real.dist_eq] at hle
  linarith

/-- Full-order repair of the $\lambda = 9 / 10$ benchmark: there exists a strict-parameter
$\frac{9}{10}$-Banach contraction on the nontrivial complete metric space
$\prod_{k : \mathrm{Fin}\,10} (\mathrm{Fin}(k + 1) \to \mathbb{R})$ that fails
`IsSinghChatterjeaContraction p α` for all $1 \le p \le 10$ and all $\alpha \in \mathbb{R}$, while
succeeding at $p = 11$ so its exact minimal Singh–Chatterjea order is $11$. -/
theorem exists_nine_tenths_banach_sharp_order_eleven :
    ∃ T : (∀ k : Fin 10, Fin (k.1 + 1) → ℝ) → (∀ k : Fin 10, Fin (k.1 + 1) → ℝ),
      IsBanachContraction (9 / 10) T ∧
      (∀ p, 1 ≤ p → p ≤ 10 → ∀ α, ¬ IsSinghChatterjeaContraction p α T) ∧
      IsSinghChatterjeaContraction 11 ((9 / 10 : ℝ) ^ 11 / (1 - (9 / 10 : ℝ) ^ 11)) T ∧
      IsLeast {p : ℕ | ∃ α : ℝ, IsSinghChatterjeaContraction p α T} 11 := by
  obtain ⟨T, _, _, _, hlip, hnot⟩ :=
    exists_banach_not_isSinghChatterjeaContraction_le (c := 9 / 10) (by norm_num) (by norm_num)
      (m := 10) (by norm_num) nine_tenths_pow_ten_gt_third.le
  have h11 : IsSinghChatterjeaContraction 11
      ((9 / 10 : ℝ) ^ 11 / (1 - (9 / 10 : ℝ) ^ 11)) T := by
    simpa only [minIterPowLtThird_nine_tenths] using
      isSinghChatterjeaContraction_of_dist_le_mul_minIterPowLtThird (by norm_num) (by norm_num)
        hlip
  refine ⟨T, isBanachContraction_iff.mpr ⟨by norm_num, by norm_num, hlip⟩, hnot, h11,
    ⟨⟨_, h11⟩, ?_⟩⟩
  rintro p ⟨α, hSC⟩
  have hp1 : 1 ≤ p := hSC.pos_order
  by_contra! hlt
  exact hnot p hp1 (by omega) α hSC

end NineTenthsExample

section UniversalityInclusion

/-- The class of self-mappings admitting a strict Banach parameter $c \in (0, 1)$ coincides with
the class of self-mappings admitting a nonnegative Banach parameter $c \in [0, 1)$. -/
theorem setOf_exists_isBanachContraction_eq {X : Type*} [PseudoMetricSpace X] :
    {T : X → X | ∃ c, IsBanachContraction c T} =
      {T : X → X | ∃ c, IsNonnegBanachContraction c T} := by
  ext T
  exact ⟨fun ⟨_, h⟩ ↦ ⟨_, h.isNonnegBanachContraction⟩,
    fun ⟨_, h⟩ ↦ h.exists_isBanachContraction⟩

/-- The indexed union $\bigcup_{p \ge 1} \{T \mid \exists \alpha,\,
\mathrm{IsSinghChatterjeaContraction}\,p\,\alpha\,T\}$ equals the set of all self-mappings
satisfying `IsSinghChatterjeaContraction p α` for some $p, \alpha$. -/
theorem iUnion_singhChatterjea_eq_setOf {X : Type*} [PseudoMetricSpace X] :
    (⋃ (p : ℕ) (_ : 1 ≤ p), {T : X → X | ∃ α, IsSinghChatterjeaContraction p α T}) =
      {T : X → X | ∃ p α, IsSinghChatterjeaContraction p α T} := by
  ext T
  constructor
  · intro h
    obtain ⟨p, _, α, hSC⟩ := Set.mem_iUnion₂.mp h
    exact ⟨p, α, hSC⟩
  · rintro ⟨p, α, hSC⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hSC.pos_order, α, hSC⟩

/-- Universality of Singh–Chatterjea contractions for Banach contractions: on every pseudometric
space $X$, every nonnegative Banach contraction belongs to the union over $p \ge 1$ of
Singh–Chatterjea contractions of order $p$. -/
theorem banach_subset_iUnion_singhChatterjea {X : Type*} [PseudoMetricSpace X] :
    {T : X → X | ∃ c, IsNonnegBanachContraction c T} ⊆
      ⋃ (p : ℕ) (_ : 1 ≤ p), {T : X → X | ∃ α, IsSinghChatterjeaContraction p α T} := by
  rintro T ⟨_, hT⟩
  obtain ⟨p, α, hSC⟩ := hT.exists_isSinghChatterjeaContraction
  exact Set.mem_iUnion₂.mpr ⟨p, hSC.pos_order, α, hSC⟩

/-- `nonBanachMap` on $[0, 1]$ fails `IsNonnegBanachContraction c` for every $c \in \mathbb{R}$. -/
theorem not_isNonnegBanachContraction_nonBanachMap (c : ℝ) :
    ¬ IsNonnegBanachContraction c nonBanachMap :=
  fun h ↦ not_contractingWith_nonBanachMap c.toNNReal h.contractingWith

/-- Strict universality inclusion on the compact unit interval $X = [0, 1]$: the family of
Banach contractions on `Set.Icc (0 : ℝ) 1` is a strict subset of the family of Singh–Chatterjea
contractions, witnessed by `nonBanachMap`. -/
theorem banach_ssubset_singhChatterjea_Icc :
    {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 | ∃ c, IsNonnegBanachContraction c T} ⊂
      {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 |
        ∃ p α, IsSinghChatterjeaContraction p α T} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ ⟨_, hT⟩ ↦ hT.exists_isSinghChatterjeaContraction, fun heq ↦ ?_⟩
  have hmem : nonBanachMap ∈
      {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 |
        ∃ p α, IsSinghChatterjeaContraction p α T} :=
    ⟨2, 0, isSinghChatterjeaContraction_nonBanachMap le_rfl (by norm_num)⟩
  rw [← heq] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact not_isNonnegBanachContraction_nonBanachMap c hc

/-- Indexed-union form of the strict universality inclusion on $X = [0, 1]$:
$\mathrm{Banach} \subsetneq \bigcup_{p \ge 1} \mathrm{SinghChatterjea}_p$. -/
theorem banach_ssubset_iUnion_singhChatterjea_Icc :
    {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 | ∃ c, IsNonnegBanachContraction c T} ⊂
      ⋃ (p : ℕ) (_ : 1 ≤ p),
        {T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 |
          ∃ α, IsSinghChatterjeaContraction p α T} := by
  rw [iUnion_singhChatterjea_eq_setOf]
  exact banach_ssubset_singhChatterjea_Icc

/-- Strict universality inclusion on $\mathbb{R}$: the family of Banach contractions on
$\mathbb{R}$ is a strict subset of the family of Singh–Chatterjea contractions on $\mathbb{R}$. -/
theorem banach_ssubset_singhChatterjea_real :
    {T : ℝ → ℝ | ∃ c, IsNonnegBanachContraction c T} ⊂
      {T : ℝ → ℝ | ∃ p α, IsSinghChatterjeaContraction p α T} := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ ⟨_, hT⟩ ↦ hT.exists_isSinghChatterjeaContraction, fun heq ↦ ?_⟩
  have hmem : singhChatterjeaNonBanachMap ∈
      {T : ℝ → ℝ | ∃ p α, IsSinghChatterjeaContraction p α T} :=
    ⟨2, 0, isSinghChatterjeaContraction_singhChatterjeaNonBanachMap le_rfl (by norm_num)⟩
  rw [← heq] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact not_contractingWith_singhChatterjeaNonBanachMap c.toNNReal hc.contractingWith

end UniversalityInclusion

end Papers.arxiv_2510_11975
