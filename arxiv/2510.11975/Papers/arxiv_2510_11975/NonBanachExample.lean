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
# Section 3.1: A Singh–Chatterjea Mapping That Is Not Banach

Formalization of the explicit piecewise-linear example on the compact unit interval $X = [0, 1]$
(`Set.Icc (0 : ℝ) 1` with the standard metric $d(x, y) = |x - y|$) from Section 3.1 of
Bekri–Fabiano (`arXiv:2510.11975v1`): $T(x) = 1 - x$ for $x \in [0, 1/2]$ and $T(x) = 1/2$ for
$x \in (1/2, 1]$. Its second iterate is constantly $1/2$, so $T$ is a Singh–Chatterjea
contraction of order $p = 2$ for every $\alpha \in [0, 1/2)$ with unique fixed point $1/2$ and
full-orbit convergence from every initial point, while failing the Banach contraction condition
(having exact Lipschitz constant $1$) as well as the Kannan and Chatterjea contraction conditions.

## Main declarations

- `Papers.«arxiv-2510.11975».nonBanachMap`, `Papers.«arxiv-2510.11975».nonBanachMap_def`,
  `Papers.«arxiv-2510.11975».coe_nonBanachMap`: the self-mapping $T$ on `Set.Icc (0 : ℝ) 1`.
- `Papers.«arxiv-2510.11975».nonBanachMap_half`,
  `Papers.«arxiv-2510.11975».nonBanachMap_iterate_two`,
  `Papers.«arxiv-2510.11975».nonBanachMap_iterate_eq_half_of_two_le`,
  `Papers.«arxiv-2510.11975».tendsto_iterate_nonBanachMap`: evaluation at $1/2$, constancy of
  $T^{[n]}$ at $1/2$ for all $n \ge 2$, and full-orbit convergence to $1/2$.
- `Papers.«arxiv-2510.11975».isSinghChatterjeaContraction_nonBanachMap`: $T$ satisfies
  `IsSinghChatterjeaContraction 2 α` for every $\alpha \in [0, 1/2)$.
- `Papers.«arxiv-2510.11975».not_banach_nonBanachMap`,
  `Papers.«arxiv-2510.11975».not_contractingWith_nonBanachMap`,
  `Papers.«arxiv-2510.11975».lipschitzWith_nonBanachMap`,
  `Papers.«arxiv-2510.11975».not_lipschitzWith_lt_one_nonBanachMap`,
  `Papers.«arxiv-2510.11975».not_isChatterjeaContraction_nonBanachMap`,
  `Papers.«arxiv-2510.11975».not_isKannanContraction_nonBanachMap`: non-Banachness, exact Lipschitz
  constant $1$, and failure of the Chatterjea and Kannan contraction conditions.
- `Papers.«arxiv-2510.11975».isFixedPt_nonBanachMap_half`,
  `Papers.«arxiv-2510.11975».eq_half_of_isFixedPt_nonBanachMap`,
  `Papers.«arxiv-2510.11975».existsUnique_fixedPt_nonBanachMap`: existence and uniqueness of the
  fixed point $1/2$.
- `Papers.«arxiv-2510.11975».continuous_nonBanachMap`,
  `Papers.«arxiv-2510.11975».continuousAt_nonBanachMap_half`: global continuity on $[0, 1]$ and
  continuity at $x = 1/2$.

## Source correspondence

- `CS-NZ-preprint.tex` (`arXiv:2510.11975v1`):
  - `\label{sec:scnotbanach}`: `nonBanachMap`, `nonBanachMap_def`, `coe_nonBanachMap`,
    `nonBanachMap_half`, `nonBanachMap_iterate_two`, `nonBanachMap_iterate_eq_half_of_two_le`,
    `isSinghChatterjeaContraction_nonBanachMap`, `not_banach_nonBanachMap`,
    `not_contractingWith_nonBanachMap`, `lipschitzWith_nonBanachMap`,
    `not_lipschitzWith_lt_one_nonBanachMap`, `not_isChatterjeaContraction_nonBanachMap`,
    `not_isKannanContraction_nonBanachMap`, `isFixedPt_nonBanachMap_half`,
    `eq_half_of_isFixedPt_nonBanachMap`, `existsUnique_fixedPt_nonBanachMap`,
    `continuous_nonBanachMap`, `continuousAt_nonBanachMap_half`.
  - `\label{fig:cs-convergence}`: `tendsto_iterate_nonBanachMap`.

## Continuity remark

Both one-sided limits of $T$ at $x = 1/2$ agree with $T(1/2) = 1 - 1/2 = 1/2$, so $T$ is globally
$1$-Lipschitz and continuous on $[0, 1]$ (`continuous_nonBanachMap`,
`continuousAt_nonBanachMap_half`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11975

open Function
open scoped NNReal

/-- Piecewise-linear self-mapping $T : [0, 1] \to [0, 1]$ defined by $T(x) = 1 - x$ for
$x \le 1/2$ and $T(x) = 1/2$ for $x > 1/2$. -/
noncomputable def nonBanachMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) ≤ 1 / 2 then ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
  else ⟨1 / 2, by norm_num, by norm_num⟩

/-- Explicit unfolding formula for `nonBanachMap`. -/
lemma nonBanachMap_def :
    nonBanachMap = fun x : Set.Icc (0 : ℝ) 1 ↦
      if (x : ℝ) ≤ 1 / 2 then ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
      else ⟨1 / 2, by norm_num, by norm_num⟩ :=
  rfl

/-- Underlying real value of `nonBanachMap x`. -/
@[simp, grind =]
lemma coe_nonBanachMap (x : Set.Icc (0 : ℝ) 1) :
    (nonBanachMap x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 1 - (x : ℝ) else 1 / 2 := by
  rw [nonBanachMap_def]
  dsimp only
  split_ifs <;> rfl

/-- Evaluation of `nonBanachMap` at $x = 1/2$. -/
lemma nonBanachMap_half :
    nonBanachMap ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext
  simp only [coe_nonBanachMap]
  split_ifs <;> linarith

/-- The second iterate of `nonBanachMap` is constantly $1/2$ on $[0, 1]$. -/
lemma nonBanachMap_iterate_two (x : Set.Icc (0 : ℝ) 1) :
    nonBanachMap^[2] x = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext
  simp only [iterate_succ_apply', iterate_zero_apply, coe_nonBanachMap]
  split_ifs <;> linarith

/-- Every iterate `nonBanachMap^[n]` with $n \ge 2$ is constantly $1/2$ on $[0, 1]$. -/
theorem nonBanachMap_iterate_eq_half_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : Set.Icc (0 : ℝ) 1) :
    nonBanachMap^[n] x = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [iterate_add_apply, nonBanachMap_iterate_two]

/-- Every Picard orbit of `nonBanachMap` on $[0, 1]$ converges to $1/2$. -/
theorem tendsto_iterate_nonBanachMap (x₀ : Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ nonBanachMap^[n] x₀) Filter.atTop
      (nhds ⟨1 / 2, by norm_num, by norm_num⟩) :=
  tendsto_const_nhds.congr'
    (Filter.eventually_atTop.mpr
      ⟨2, fun _ hn ↦ (nonBanachMap_iterate_eq_half_of_two_le hn x₀).symm⟩)

/-- `nonBanachMap` is a Singh–Chatterjea contraction of order $2$ for any $\alpha \in [0, 1/2)$. -/
theorem isSinghChatterjeaContraction_nonBanachMap {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 2) :
    IsSinghChatterjeaContraction 2 α nonBanachMap := by
  refine isSinghChatterjeaContraction_iff.mpr
    ⟨by norm_num, isChatterjeaContraction_iff.mpr ⟨hα₀, hα₁, fun x y ↦ ?_⟩⟩
  simp only [nonBanachMap_iterate_two, dist_self]
  positivity

/-- `nonBanachMap` fails the Banach contraction inequality for every constant $c < 1$. -/
theorem not_banach_nonBanachMap :
    ∀ c : ℝ, c < 1 →
      ∃ x y : Set.Icc (0 : ℝ) 1, c * dist x y < dist (nonBanachMap x) (nonBanachMap y) := by
  intro c hc
  refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
  norm_num [Subtype.dist_eq, coe_nonBanachMap, Real.dist_eq]
  linarith

/-- `nonBanachMap` is not a Banach contraction (`ContractingWith`) for any $K$. -/
theorem not_contractingWith_nonBanachMap (K : ℝ≥0) : ¬ ContractingWith K nonBanachMap := by
  intro hK
  obtain ⟨x, y, hlt⟩ := not_banach_nonBanachMap K (NNReal.coe_lt_one.mpr hK.1)
  linarith [hK.dist_le_mul x y]

/-- `nonBanachMap` is $1$-Lipschitz on $[0, 1]$. -/
theorem lipschitzWith_nonBanachMap : LipschitzWith 1 nonBanachMap := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, coe_nonBanachMap, Real.dist_eq]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self ((x : ℝ) - y), neg_le_abs ((x : ℝ) - y)]

/-- `nonBanachMap` fails `LipschitzWith K` for every $K < 1$ (so its sharp Lipschitz constant
is $1$). -/
theorem not_lipschitzWith_lt_one_nonBanachMap {K : ℝ≥0} (hK : K < 1) :
    ¬ LipschitzWith K nonBanachMap := by
  intro hLip
  obtain ⟨x, y, hlt⟩ := not_banach_nonBanachMap K (NNReal.coe_lt_one.mpr hK)
  linarith [hLip.dist_le_mul x y]

/-- `nonBanachMap` is not a Chatterjea contraction for any parameter $b$. -/
theorem not_isChatterjeaContraction_nonBanachMap (b : ℝ) :
    ¬ IsChatterjeaContraction b nonBanachMap := by
  intro h
  have hle := (isChatterjeaContraction_iff.mp h).2.2
    ⟨0, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [Subtype.dist_eq, coe_nonBanachMap, Real.dist_eq] at hle
  linarith [(isChatterjeaContraction_iff.mp h).2.1]

/-- `nonBanachMap` is not a Kannan contraction for any parameter $a$. -/
theorem not_isKannanContraction_nonBanachMap (a : ℝ) :
    ¬ IsKannanContraction a nonBanachMap := by
  intro h
  have hle := (isKannanContraction_iff.mp h).2.2
    ⟨0, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
  norm_num [Subtype.dist_eq, coe_nonBanachMap, Real.dist_eq] at hle
  linarith [(isKannanContraction_iff.mp h).2.1]

/-- $1/2$ is a fixed point of `nonBanachMap`. -/
theorem isFixedPt_nonBanachMap_half :
    IsFixedPt nonBanachMap ⟨1 / 2, by norm_num, by norm_num⟩ :=
  nonBanachMap_half

/-- Every fixed point of `nonBanachMap` in $[0, 1]$ equals $1/2$. -/
theorem eq_half_of_isFixedPt_nonBanachMap {x : Set.Icc (0 : ℝ) 1}
    (hx : IsFixedPt nonBanachMap x) :
    x = ⟨1 / 2, by norm_num, by norm_num⟩ :=
  (hx.iterate 2).eq.symm.trans (nonBanachMap_iterate_two x)

/-- `nonBanachMap` has a unique fixed point in $[0, 1]$ (namely $1/2$). -/
theorem existsUnique_fixedPt_nonBanachMap :
    ∃! x : Set.Icc (0 : ℝ) 1, IsFixedPt nonBanachMap x :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, isFixedPt_nonBanachMap_half,
    fun _ hy ↦ eq_half_of_isFixedPt_nonBanachMap hy⟩

/-- `nonBanachMap` is continuous everywhere on $[0, 1]$. -/
theorem continuous_nonBanachMap : Continuous nonBanachMap :=
  lipschitzWith_nonBanachMap.continuous

/-- `nonBanachMap` is continuous at $x = 1/2$ (disproving the source note's assertion of a
discontinuity at $1/2$). -/
theorem continuousAt_nonBanachMap_half :
    ContinuousAt nonBanachMap ⟨1 / 2, by norm_num, by norm_num⟩ :=
  continuous_nonBanachMap.continuousAt

end Papers.arxiv_2510_11975
