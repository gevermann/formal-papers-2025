module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zouaoui Bekri and Nicola Fabiano, "Fixed Point Theory For Singh-Chatterjea Type Contractive
Mappings", arXiv:2510.11975 (v1, 2025-10-13), https://arxiv.org/abs/2510.11975. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.IteratedContraction

/-!
# Section 2: Preliminaries on Contractive Mappings

Formalization of Section 2 (`\label{sec:pre}`) of Zouaoui Bekri and Nicola Fabiano,
*Fixed Point Theory For Singh-Chatterjea Type Contractive Mappings* (`arXiv:2510.11975v1`):
Banach contractions with strict parameter $\alpha \in (0, 1)$ (`IsBanachContraction`) and
nonnegative parameter $c \in [0, 1)$ (`IsNonnegBanachContraction`), Mathlib `ContractingWith`
bridges, open-interval bridges to the canonical Kannan, Chatterjea, and Singh contraction classes
(`IsKannanContraction`, `IsChatterjeaContraction`, `IsSinghContraction`), and concrete
non-vacuity and separation benchmarks on $\mathbb{R}$.

## Main declarations

- **Banach contractions**:
  - `Papers.«arxiv-2510.11975».IsBanachContraction`,
    `Papers.«arxiv-2510.11975».isBanachContraction_def`,
    `Papers.«arxiv-2510.11975».isBanachContraction_iff`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.contractingWith`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.of_contractingWith`,
    `Papers.«arxiv-2510.11975».isBanachContraction_of_nonneg_lt_one`,
    `Papers.«arxiv-2510.11975».exists_isBanachContraction_of_nonneg_lt_one`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.continuous`.
  - `Papers.«arxiv-2510.11975».IsNonnegBanachContraction`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_def`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_iff`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.isNonnegBanachContraction`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.contractingWith`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.of_contractingWith`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_iff_contractingWith`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_iff_nonneg_and_contractingWith`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.exists_isBanachContraction`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction.continuous`.
- **Kannan, Chatterjea, and Singh open-interval bridges**:
  - `Papers.«arxiv-2510.11975».isKannanContraction_of_open_interval`
  - `Papers.«arxiv-2510.11975».isChatterjeaContraction_of_open_interval`
  - `Papers.«arxiv-2510.11975».isSinghContraction_of_open_interval`
- **Non-vacuity & separation benchmarks**:
  - `Papers.«arxiv-2510.11975».exists_isBanachContraction_real`
  - `Papers.«arxiv-2510.11975».exists_isKannanContraction_real`
  - `Papers.«arxiv-2510.11975».exists_isChatterjeaContraction_real`
  - `Papers.«arxiv-2510.11975».exists_isSinghContraction_real`
  - `Papers.«arxiv-2510.11975».isNonnegBanachContraction_zero_const`,
    `Papers.«arxiv-2510.11975».not_isBanachContraction_zero`,
    `Papers.«arxiv-2510.11975».not_isBanachContraction_id`,
    `Papers.«arxiv-2510.11975».not_isNonnegBanachContraction_id`,
    `Papers.«arxiv-2510.11975».not_isBanachContraction_kannanDiscontinuousMap`,
    `Papers.«arxiv-2510.11975».not_isBanachContraction_chatterjeaDiscontinuousMap`,
    `Papers.«arxiv-2510.11975».not_isBanachContraction_singhChatterjeaSepMap`,
    `Papers.«arxiv-2510.11975».exists_isKannanContraction_not_isBanachContraction`,
    `Papers.«arxiv-2510.11975».exists_isChatterjeaContraction_not_isBanachContraction`,
    `Papers.«arxiv-2510.11975».exists_isSinghContraction_not_isKannan_not_isBanach`.

## Source correspondence

- Specification file: `CS-NZ-preprint.tex`
- Section 2 (`\label{sec:pre}`, lines 71–101):
  - Definition 2.1 (Banach contraction, lines 75–80):
    `Papers.«arxiv-2510.11975».IsBanachContraction`,
    `Papers.«arxiv-2510.11975».isBanachContraction_def`,
    `Papers.«arxiv-2510.11975».isBanachContraction_iff`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.contractingWith`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.of_contractingWith`,
    `Papers.«arxiv-2510.11975».isBanachContraction_of_nonneg_lt_one`,
    `Papers.«arxiv-2510.11975».IsNonnegBanachContraction`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_iff`,
    `Papers.«arxiv-2510.11975».IsBanachContraction.isNonnegBanachContraction`,
    `Papers.«arxiv-2510.11975».isNonnegBanachContraction_iff_contractingWith`.
  - Definition 2.2 (Kannan contraction, lines 82–87): `IsKannanContraction`,
    `Papers.«arxiv-2510.11975».isKannanContraction_of_open_interval`.
  - Definition 2.3 (Chatterjea contraction, lines 89–94): `IsChatterjeaContraction`,
    `Papers.«arxiv-2510.11975».isChatterjeaContraction_of_open_interval`.
  - Definition 2.4 (Singh contraction, lines 96–101): `IsSinghContraction`,
    `Papers.«arxiv-2510.11975».isSinghContraction_of_open_interval`.
-/

@[expose] public section

namespace Papers.arxiv_2510_11975

open Function
open scoped NNReal

section BanachContraction

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Banach contraction* with strict
parameter $\alpha \in (0, 1)$ if $d(Tx, Ty) \le \alpha \, d(x, y)$ for all $x, y \in X$. -/
def IsBanachContraction {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) : Prop :=
  0 < α ∧ α < 1 ∧ ∀ x y, dist (T x) (T y) ≤ α * dist x y

/-- Explicit definition of `IsBanachContraction α T`. -/
lemma isBanachContraction_def {X : Type*} [PseudoMetricSpace X] (α : ℝ) (T : X → X) :
    IsBanachContraction α T = (0 < α ∧ α < 1 ∧ ∀ x y, dist (T x) (T y) ≤ α * dist x y) :=
  rfl

/-- Unfolding characterization of `IsBanachContraction α T`. -/
@[simp, grind =]
lemma isBanachContraction_iff {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X} :
    IsBanachContraction α T ↔ 0 < α ∧ α < 1 ∧ ∀ x y, dist (T x) (T y) ≤ α * dist x y :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *nonnegative Banach contraction*
with parameter $c \in [0, 1)$ if $d(Tx, Ty) \le c \, d(x, y)$ for all $x, y \in X$. -/
def IsNonnegBanachContraction {X : Type*} [PseudoMetricSpace X] (c : ℝ) (T : X → X) : Prop :=
  0 ≤ c ∧ c < 1 ∧ ∀ x y, dist (T x) (T y) ≤ c * dist x y

/-- Explicit definition of `IsNonnegBanachContraction c T`. -/
lemma isNonnegBanachContraction_def {X : Type*} [PseudoMetricSpace X] (c : ℝ) (T : X → X) :
    IsNonnegBanachContraction c T = (0 ≤ c ∧ c < 1 ∧ ∀ x y, dist (T x) (T y) ≤ c * dist x y) :=
  rfl

/-- Unfolding characterization of `IsNonnegBanachContraction c T`. -/
@[simp, grind =]
lemma isNonnegBanachContraction_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} {T : X → X} :
    IsNonnegBanachContraction c T ↔ 0 ≤ c ∧ c < 1 ∧ ∀ x y, dist (T x) (T y) ≤ c * dist x y :=
  Iff.rfl

/-- Every strict-parameter Banach contraction is a nonnegative Banach contraction with the same
constant. -/
theorem IsBanachContraction.isNonnegBanachContraction {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (h : IsBanachContraction α T) : IsNonnegBanachContraction α T := by
  obtain ⟨hα₀, hα₁, hT⟩ := isBanachContraction_iff.mp h
  exact isNonnegBanachContraction_iff.mpr ⟨hα₀.le, hα₁, hT⟩

/-- Every nonnegative Banach contraction on a pseudometric space is continuous. -/
theorem IsNonnegBanachContraction.continuous {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    {T : X → X} (h : IsNonnegBanachContraction c T) : Continuous T := by
  obtain ⟨hc₀, _, hT⟩ := isNonnegBanachContraction_iff.mp h
  exact (LipschitzWith.of_dist_le_mul (K := c.toNNReal) fun x y ↦ by
    simpa only [Real.coe_toNNReal _ hc₀] using hT x y).continuous

/-- Every strict-parameter Banach contraction on a pseudometric space is continuous. -/
theorem IsBanachContraction.continuous {X : Type*} [PseudoMetricSpace X] {α : ℝ} {T : X → X}
    (h : IsBanachContraction α T) : Continuous T :=
  h.isNonnegBanachContraction.continuous

/-- Every self-map satisfying $d(Tx, Ty) \le \alpha \, d(x, y)$ with $\alpha \in [0, 1)$ is a
strict-parameter Banach contraction with constant $(\alpha + 1) / 2 \in (0, 1)$. -/
theorem isBanachContraction_of_nonneg_lt_one {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hT : ∀ x y, dist (T x) (T y) ≤ α * dist x y) :
    IsBanachContraction ((α + 1) / 2) T := by
  refine isBanachContraction_iff.mpr ⟨by linarith, by linarith, fun x y ↦ ?_⟩
  exact (hT x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- Every self-map satisfying $d(Tx, Ty) \le \alpha \, d(x, y)$ with $\alpha \in [0, 1)$ admits a
strict-parameter Banach contraction constant in $(0, 1)$. -/
theorem exists_isBanachContraction_of_nonneg_lt_one {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hT : ∀ x y, dist (T x) (T y) ≤ α * dist x y) :
    ∃ β : ℝ, IsBanachContraction β T :=
  ⟨(α + 1) / 2, isBanachContraction_of_nonneg_lt_one hα₀ hα₁ hT⟩

/-- Every nonnegative Banach contraction admits a strict-parameter Banach contraction constant in
$(0, 1)$. -/
theorem IsNonnegBanachContraction.exists_isBanachContraction {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {T : X → X} (h : IsNonnegBanachContraction c T) :
    ∃ α : ℝ, IsBanachContraction α T := by
  obtain ⟨hc₀, hc₁, hT⟩ := isNonnegBanachContraction_iff.mp h
  exact exists_isBanachContraction_of_nonneg_lt_one hc₀ hc₁ hT

section MetricSpaceBridges

/-- Every `IsNonnegBanachContraction c T` on a metric space satisfies Mathlib's
`ContractingWith c.toNNReal T`. -/
theorem IsNonnegBanachContraction.contractingWith {X : Type*} [MetricSpace X] {c : ℝ}
    {T : X → X} (h : IsNonnegBanachContraction c T) : ContractingWith c.toNNReal T := by
  obtain ⟨hc₀, hc₁, hT⟩ := isNonnegBanachContraction_iff.mp h
  refine ⟨Real.toNNReal_lt_one.mpr hc₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [Real.coe_toNNReal _ hc₀] using hT x y

/-- Every Mathlib `ContractingWith K T` map on a metric space satisfies
`IsNonnegBanachContraction (K : ℝ) T`. -/
theorem IsNonnegBanachContraction.of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (h : ContractingWith K T) : IsNonnegBanachContraction (K : ℝ) T :=
  isNonnegBanachContraction_iff.mpr ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr h.1, h.dist_le_mul⟩

/-- Equivalence between `IsNonnegBanachContraction (K : ℝ) T` and Mathlib's `ContractingWith K T`
for any nonnegative real constant `K : ℝ≥0` on a metric space. -/
theorem isNonnegBanachContraction_iff_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} : IsNonnegBanachContraction (K : ℝ) T ↔ ContractingWith K T :=
  ⟨fun h ↦ by simpa only [Real.toNNReal_coe] using h.contractingWith,
    IsNonnegBanachContraction.of_contractingWith⟩

/-- Equivalence between `IsNonnegBanachContraction c T` and `0 ≤ c ∧ ContractingWith c.toNNReal T`
for any real constant $c \in \mathbb{R}$ on a metric space. -/
theorem isNonnegBanachContraction_iff_nonneg_and_contractingWith {X : Type*} [MetricSpace X]
    {c : ℝ} {T : X → X} :
    IsNonnegBanachContraction c T ↔ 0 ≤ c ∧ ContractingWith c.toNNReal T := by
  refine ⟨fun h ↦ ⟨(isNonnegBanachContraction_iff.mp h).1, h.contractingWith⟩, ?_⟩
  rintro ⟨hc₀, h⟩
  simpa only [Real.coe_toNNReal _ hc₀] using IsNonnegBanachContraction.of_contractingWith h

/-- Every `IsBanachContraction α T` on a metric space satisfies Mathlib's
`ContractingWith α.toNNReal T`. -/
theorem IsBanachContraction.contractingWith {X : Type*} [MetricSpace X] {α : ℝ} {T : X → X}
    (h : IsBanachContraction α T) : ContractingWith α.toNNReal T :=
  h.isNonnegBanachContraction.contractingWith

/-- Every Mathlib `ContractingWith K T` map with strictly positive constant $0 < (K : \mathbb{R})$
satisfies `IsBanachContraction (K : ℝ) T`. -/
theorem IsBanachContraction.of_contractingWith {X : Type*} [MetricSpace X] {K : ℝ≥0}
    {T : X → X} (h : ContractingWith K T) (hK : 0 < (K : ℝ)) : IsBanachContraction (K : ℝ) T :=
  isBanachContraction_iff.mpr ⟨hK, NNReal.coe_lt_one.mpr h.1, h.dist_le_mul⟩

end MetricSpaceBridges

end BanachContraction

section GeneralizedBridges

/-- Every self-map satisfying Kannan's contractive inequality with strict parameter
$\alpha \in (0, 1/2)$ satisfies `IsKannanContraction α T`. -/
theorem isKannanContraction_of_open_interval {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hT : ∀ x y, dist (T x) (T y) ≤ α * (dist x (T x) + dist y (T y))) :
    IsKannanContraction α T :=
  isKannanContraction_iff.mpr ⟨hα₀.le, hα₁, hT⟩

/-- Every self-map satisfying Chatterjea's contractive inequality with strict parameter
$\alpha \in (0, 1/2)$ satisfies `IsChatterjeaContraction α T`. -/
theorem isChatterjeaContraction_of_open_interval {X : Type*} [PseudoMetricSpace X] {α : ℝ}
    {T : X → X} (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hT : ∀ x y, dist (T x) (T y) ≤ α * (dist x (T y) + dist y (T x))) :
    IsChatterjeaContraction α T :=
  isChatterjeaContraction_iff.mpr ⟨hα₀.le, hα₁, hT⟩

/-- Every self-map whose $p$-th iterate ($p \ge 1$) satisfies Kannan's contractive inequality with
strict parameter $\alpha \in (0, 1/2)$ satisfies `IsSinghContraction p α T`. -/
theorem isSinghContraction_of_open_interval {X : Type*} [PseudoMetricSpace X] {p : ℕ} {α : ℝ}
    {T : X → X} (hp : 1 ≤ p) (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hT : ∀ x y, dist (T^[p] x) (T^[p] y) ≤ α * (dist x (T^[p] x) + dist y (T^[p] y))) :
    IsSinghContraction p α T :=
  isSinghContraction_iff.mpr ⟨hp, isKannanContraction_of_open_interval hα₀ hα₁ hT⟩

end GeneralizedBridges

section Benchmarks

/-- Non-vacuity benchmark on $\mathbb{R}$: $x \mapsto x / 2$ is a strict-parameter Banach
contraction with constant $1 / 2$. -/
theorem exists_isBanachContraction_real : ∃ T : ℝ → ℝ, IsBanachContraction (1 / 2) T := by
  refine ⟨fun x ↦ x / 2, isBanachContraction_iff.mpr ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩⟩
  simp only [Real.dist_eq]
  rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Non-vacuity benchmark on $\mathbb{R}$: `kannanDiscontinuousMap` is a Kannan contraction with
strict parameter $1 / 4$. -/
theorem exists_isKannanContraction_real : ∃ T : ℝ → ℝ, IsKannanContraction (1 / 4) T :=
  ⟨kannanDiscontinuousMap, isKannanContraction_kannanDiscontinuousMap⟩

/-- Non-vacuity benchmark on $\mathbb{R}$: `chatterjeaDiscontinuousMap` is a Chatterjea contraction
with strict parameter $2 / 5$. -/
theorem exists_isChatterjeaContraction_real : ∃ T : ℝ → ℝ, IsChatterjeaContraction (2 / 5) T :=
  ⟨chatterjeaDiscontinuousMap, isChatterjeaContraction_chatterjeaDiscontinuousMap⟩

/-- Non-vacuity benchmark on $\mathbb{R}$: `singhChatterjeaSepMap` is a Singh contraction of
order $2$ and strict parameter $1 / 4$. -/
theorem exists_isSinghContraction_real : ∃ T : ℝ → ℝ, IsSinghContraction 2 (1 / 4) T :=
  ⟨singhChatterjeaSepMap, isSinghContraction_singhChatterjeaSepMap (by norm_num) (by norm_num)⟩

/-- Boundary separation: the constant zero map on $\mathbb{R}$ is a nonnegative Banach contraction
with parameter $0$. -/
theorem isNonnegBanachContraction_zero_const :
    IsNonnegBanachContraction 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine isNonnegBanachContraction_iff.mpr ⟨le_rfl, by norm_num, fun x y ↦ ?_⟩
  simp

/-- Boundary separation: no self-map on a pseudometric space satisfies `IsBanachContraction 0 T`. -/
theorem not_isBanachContraction_zero {X : Type*} [PseudoMetricSpace X] (T : X → X) :
    ¬ IsBanachContraction 0 T := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (isBanachContraction_iff.mp h).1

/-- Non-tautology benchmark: the identity map on $\mathbb{R}$ fails `IsBanachContraction α` for
every $\alpha \in \mathbb{R}$. -/
theorem not_isBanachContraction_id (α : ℝ) : ¬ IsBanachContraction α (id : ℝ → ℝ) := by
  intro h
  obtain ⟨_, hα₁, hT⟩ := isBanachContraction_iff.mp h
  have h01 := hT 0 1
  simp only [id_eq, Real.dist_eq] at h01
  norm_num at h01
  linarith

/-- Non-tautology benchmark: the identity map on $\mathbb{R}$ fails `IsNonnegBanachContraction c`
for every $c \in \mathbb{R}$. -/
theorem not_isNonnegBanachContraction_id (c : ℝ) : ¬ IsNonnegBanachContraction c (id : ℝ → ℝ) := by
  intro h
  obtain ⟨_, hc₁, hT⟩ := isNonnegBanachContraction_iff.mp h
  have h01 := hT 0 1
  simp only [id_eq, Real.dist_eq] at h01
  norm_num at h01
  linarith

/-- Separation benchmark: `kannanDiscontinuousMap` fails `IsBanachContraction α` for every
$\alpha \in \mathbb{R}$. -/
theorem not_isBanachContraction_kannanDiscontinuousMap (α : ℝ) :
    ¬ IsBanachContraction α kannanDiscontinuousMap :=
  fun h ↦ not_continuous_kannanDiscontinuousMap h.continuous

/-- Separation benchmark: `chatterjeaDiscontinuousMap` fails `IsBanachContraction α` for every
$\alpha \in \mathbb{R}$. -/
theorem not_isBanachContraction_chatterjeaDiscontinuousMap (α : ℝ) :
    ¬ IsBanachContraction α chatterjeaDiscontinuousMap :=
  fun h ↦ not_continuous_chatterjeaDiscontinuousMap h.continuous

/-- Separation benchmark: `singhChatterjeaSepMap` fails `IsBanachContraction α` for every
$\alpha \in \mathbb{R}$. -/
theorem not_isBanachContraction_singhChatterjeaSepMap (α : ℝ) :
    ¬ IsBanachContraction α singhChatterjeaSepMap :=
  fun h ↦ not_continuous_singhChatterjeaSepMap h.continuous

/-- Separation witness on $\mathbb{R}$: Kannan contractions need not be Banach contractions. -/
theorem exists_isKannanContraction_not_isBanachContraction :
    ∃ T : ℝ → ℝ, IsKannanContraction (1 / 4) T ∧ ∀ α, ¬ IsBanachContraction α T :=
  ⟨kannanDiscontinuousMap, isKannanContraction_kannanDiscontinuousMap,
    not_isBanachContraction_kannanDiscontinuousMap⟩

/-- Separation witness on $\mathbb{R}$: Chatterjea contractions need not be Banach
contractions. -/
theorem exists_isChatterjeaContraction_not_isBanachContraction :
    ∃ T : ℝ → ℝ, IsChatterjeaContraction (2 / 5) T ∧ ∀ α, ¬ IsBanachContraction α T :=
  ⟨chatterjeaDiscontinuousMap, isChatterjeaContraction_chatterjeaDiscontinuousMap,
    not_isBanachContraction_chatterjeaDiscontinuousMap⟩

/-- Separation witness on $\mathbb{R}$: Singh contractions need not be Kannan or Banach
contractions. -/
theorem exists_isSinghContraction_not_isKannan_not_isBanach :
    ∃ T : ℝ → ℝ, IsSinghContraction 2 (1 / 4) T ∧
      (∀ a, ¬ IsKannanContraction a T) ∧ (∀ α, ¬ IsBanachContraction α T) :=
  ⟨singhChatterjeaSepMap, isSinghContraction_singhChatterjeaSepMap (by norm_num) (by norm_num),
    not_isKannanContraction_singhChatterjeaSepMap, not_isBanachContraction_singhChatterjeaSepMap⟩

end Benchmarks

end Papers.arxiv_2510_11975
