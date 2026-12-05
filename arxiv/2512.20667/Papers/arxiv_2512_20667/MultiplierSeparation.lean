module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Font, Sergio Macario, "Best
   approximation results for fuzzy-number-valued continuous functions", arXiv:2512.20667 (v1),
   https://arxiv.org/abs/2512.20667v1, DOI: https://doi.org/10.3390/axioms12020192. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.FuzzyNumber.Metric
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Preliminaries, Multiplier Subsets `Conv(W)`, and Neighborhood Separation in $C(K, \mathbb{E}^1)$

This module formalizes Section 2 (Theorem 2.1, Definition 2.2, Proposition 2.3, Definition 2.4,
Proposition 2.5, Definition 2.6, and Lemma 2.7) of Font and Macario (`arXiv:2512.20667v1`),
developing:

1. Preliminary recalls on fuzzy numbers $\mathbb{E}^1$ (`FuzzyNumber`): the Goetschel–Voxman
   endpoint characterization (`goetschelVoxman_pair`, `existsUnique_of_goetschelVoxman_pair`,
   Theorem 2.1), the supremum metric $d_\infty$ (`fuzzyDist_eq_sSup`, Definition 2.2), and the
   metric and scaling inequalities (`fuzzyDist_sum_le_sum_dist`, `fuzzyDist_smul_of_pos`,
   `fuzzyDist_smul_left_eq_of_nonneg`, `fuzzyDist_smul_le_of_nonneg`, Proposition 2.3).
2. Pointwise addition, zero, and $[0, 1]$-valued continuous scalar multiplication on
   `C(K, FuzzyNumber)`.
3. The multiplier set `convSet W` ($\mathrm{Conv}(W)$, Definition 2.4) of continuous functions
   $\varphi \in C(K, [0, 1])$ preserving $W \subseteq C(K, \mathbb{E}^1)$ under convex
   combinations $\varphi f + (1 - \varphi) g \in W$, together with its closure under
   $\varphi \mapsto 1 - \varphi$ and multiplication $(\varphi, \psi) \mapsto \varphi \cdot \psi$
   (Proposition 2.5).
4. Point separation `SeparatesPoints` for subsets of $C(K, [0, 1])$ (Definition 2.6), Jewett's
   polynomial approximation lemma for $(1 - x^m)^n$ on $[0, 1]$, and the compact-Hausdorff
   neighborhood separation lemma (`exists_nhds_approx_of_separatesPoints`, Lemma 2.7).

## Main declarations

- `Papers.arxiv_2512_20667.goetschelVoxman_pair`,
  `Papers.arxiv_2512_20667.existsUnique_of_goetschelVoxman_pair`:
  Goetschel–Voxman endpoint representation of `FuzzyNumber` (Theorem 2.1).
- `Papers.arxiv_2512_20667.fuzzyDist_eq_sSup`,
  `Papers.arxiv_2512_20667.fuzzyDist_sum_le_sum_dist`,
  `Papers.arxiv_2512_20667.fuzzyDist_smul_of_pos`,
  `Papers.arxiv_2512_20667.fuzzyDist_smul_left_eq_of_nonneg`,
  `Papers.arxiv_2512_20667.fuzzyDist_smul_le_of_nonneg`:
  supremum Hausdorff metric definition and metric properties on `FuzzyNumber`
  (Definition 2.2, Proposition 2.3).
- `Papers.arxiv_2512_20667.pointwiseAdd`, `Papers.arxiv_2512_20667.pointwiseZero`,
  `Papers.arxiv_2512_20667.unitIntervalSmul`:
  pointwise operations on continuous fuzzy-number-valued functions.
- `Papers.arxiv_2512_20667.convSet`, `Papers.arxiv_2512_20667.one_mem_convSet`,
  `Papers.arxiv_2512_20667.one_sub_mem_convSet`, `Papers.arxiv_2512_20667.mul_mem_convSet`,
  `Papers.arxiv_2512_20667.pow_mem_convSet`:
  the multiplier set $\mathrm{Conv}(W)$ and its algebraic stability properties
  (Definition 2.4, Proposition 2.5).
- `Papers.arxiv_2512_20667.SeparatesPoints`,
  `Papers.arxiv_2512_20667.exists_nhds_approx_of_separatesPoints`:
  point separation and Urysohn-type neighborhood separation by elements of $\mathrm{Conv}(W)$
  (Definition 2.6, Lemma 2.7).

## Source correspondence

- `BestApproxFuzzyRevised.tex` lines 215–238 (`\label{GW1}`,
  Theorem 2.1): `goetschelVoxman_pair`, `existsUnique_of_goetschelVoxman_pair`.
- `BestApproxFuzzyRevised.tex` lines 246–254 (`\label{GW2}`,
  Definition 2.2): `fuzzyDist_eq_sSup`.
- `BestApproxFuzzyRevised.tex` lines 271–278 (`\label{properties}`,
  Proposition 2.3): `fuzzyDist_sum_le_sum_dist`, `fuzzyDist_smul_of_pos`,
  `fuzzyDist_smul_left_eq_of_nonneg`, `fuzzyDist_smul_le_of_nonneg`.
- `BestApproxFuzzyRevised.tex` lines 316–318 (`\label{multi}`,
  Definition 2.4): `convSet`.
- `BestApproxFuzzyRevised.tex` lines 320–327 (`\label{multiplier}`,
  Proposition 2.5): `one_sub_mem_convSet`, `mul_mem_convSet`.
- `BestApproxFuzzyRevised.tex` lines 343–345 (Definition 2.6):
  `SeparatesPoints`.
- `BestApproxFuzzyRevised.tex` lines 359–366 (`\label{pat3}`,
  Lemma 2.7): `exists_nhds_approx_of_separatesPoints`.

## Formalization notes

None.
-/

@[expose] public section

open PaperLib (FuzzyNumber)
open Set Filter Topology

namespace Papers.arxiv_2512_20667

section Preliminaries

/-- Forward Goetschel–Voxman endpoint characterization: the lower and upper level-endpoint
functions `(u.lower, u.upper)` of a fuzzy number `u` satisfy `FuzzyNumber.IsGoetschelVoxmanPair`. -/
theorem goetschelVoxman_pair (u : FuzzyNumber) :
    FuzzyNumber.IsGoetschelVoxmanPair u.lower u.upper :=
  FuzzyNumber.isGoetschelVoxmanPair u

/-- Converse Goetschel–Voxman characterization: any pair `(u, v)` satisfying
`FuzzyNumber.IsGoetschelVoxmanPair` uniquely determines a fuzzy number `X` with level endpoints
`u` and `v` on `[0, 1]`. -/
theorem existsUnique_of_goetschelVoxman_pair {u v : ℝ → ℝ}
    (h : FuzzyNumber.IsGoetschelVoxmanPair u v) :
    ∃! X : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, X.lower α = u α ∧ X.upper α = v α :=
  FuzzyNumber.existsUnique_of_isGoetschelVoxmanPair h

/-- Supremum Hausdorff metric on `FuzzyNumber`: `dist u v` is the supremum of
`u.levelDist v α` over `α ∈ [0, 1]`. -/
theorem fuzzyDist_eq_sSup (u v : FuzzyNumber) :
    dist u v = sSup (u.levelDist v '' Set.Icc (0 : ℝ) 1) :=
  FuzzyNumber.dist_def u v

/-- Subadditivity of the supremum metric over finite sums of fuzzy numbers. -/
theorem fuzzyDist_sum_le_sum_dist {ι : Type*} (s : Finset ι) (u v : ι → FuzzyNumber) :
    dist (∑ i ∈ s, u i) (∑ i ∈ s, v i) ≤ ∑ i ∈ s, dist (u i) (v i) :=
  FuzzyNumber.dist_sum_le_sum_dist s u v

/-- Positive homogeneity of the supremum metric on `FuzzyNumber` for `k > 0`. -/
theorem fuzzyDist_smul_of_pos {k : ℝ} (hk : 0 < k) (u v : FuzzyNumber) :
    dist (k • u) (k • v) = k * dist u v := by
  rw [FuzzyNumber.dist_smul, abs_of_pos hk]

/-- Exact scalar-difference identity `dist (k • u) (μ • u) = |k - μ| * dist u 0` for nonnegative
scalars `k, μ ≥ 0`. -/
theorem fuzzyDist_smul_left_eq_of_nonneg {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) (u : FuzzyNumber) :
    dist (k • u) (μ • u) = |k - μ| * dist u 0 := by
  have hlevel : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (k • u).levelDist (μ • u) α = |k - μ| * u.levelDist 0 α := by
    intro α hα
    rw [FuzzyNumber.levelDist_def, FuzzyNumber.levelDist_def,
      FuzzyNumber.lower_smul_of_nonneg hk u hα, FuzzyNumber.lower_smul_of_nonneg hμ u hα,
      FuzzyNumber.upper_smul_of_nonneg hk u hα, FuzzyNumber.upper_smul_of_nonneg hμ u hα,
      FuzzyNumber.lower_zero hα, FuzzyNumber.upper_zero hα, sub_zero, sub_zero,
      ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      mul_max_of_nonneg _ _ (abs_nonneg (k - μ))]
  refine le_antisymm ?_ ?_
  · rw [FuzzyNumber.dist_def, FuzzyNumber.dist_def]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [hlevel α hα]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (u.bddAbove_levelDist_image 0) ⟨α, hα, rfl⟩) (abs_nonneg (k - μ))
  · by_cases hkm : k = μ
    · subst hkm
      simp
    · have hpos : 0 < |k - μ| := abs_pos.mpr (sub_ne_zero.mpr hkm)
      rw [← le_div_iff₀' hpos, FuzzyNumber.dist_def, FuzzyNumber.dist_def]
      refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨α, hα, rfl⟩
      rw [le_div_iff₀' hpos, ← hlevel α hα]
      exact le_csSup ((k • u).bddAbove_levelDist_image (μ • u)) ⟨α, hα, rfl⟩

/-- Joint scalar-and-argument Lipschitz bound for nonnegative scalars `k, μ ≥ 0`. -/
theorem fuzzyDist_smul_le_of_nonneg {k μ : ℝ} (hk : 0 ≤ k) (hμ : 0 ≤ μ) (u v : FuzzyNumber) :
    dist (k • u) (μ • v) ≤ |k - μ| * dist u 0 + μ * dist u v :=
  FuzzyNumber.dist_smul_le_of_nonneg hk hμ u v

end Preliminaries

section Operations

variable {K : Type*} [TopologicalSpace K]

/-- Pointwise addition of two continuous fuzzy-number-valued functions
`f, g : C(K, FuzzyNumber)`. -/
noncomputable def pointwiseAdd (f g : C(K, FuzzyNumber)) : C(K, FuzzyNumber) where
  toFun x := f x + g x
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hf := Metric.tendsto_nhds.mp (f.continuous.continuousAt (x := x)) (ε / 2) (half_pos hε)
    have hg := Metric.tendsto_nhds.mp (g.continuous.continuousAt (x := x)) (ε / 2) (half_pos hε)
    filter_upwards [hf, hg] with y hy₁ hy₂
    exact (FuzzyNumber.dist_add_add_le (f y) (g y) (f x) (g x)).trans_lt (by linarith)

/-- Evaluation of `pointwiseAdd f g` at `x`. -/
@[simp] lemma pointwiseAdd_apply (f g : C(K, FuzzyNumber)) (x : K) :
    pointwiseAdd f g x = f x + g x := rfl

/-- The constant zero function in `C(K, FuzzyNumber)`. -/
noncomputable def pointwiseZero : C(K, FuzzyNumber) := ContinuousMap.const K 0

/-- Evaluation of `pointwiseZero` at `x`. -/
@[simp] lemma pointwiseZero_apply (x : K) : (pointwiseZero : C(K, FuzzyNumber)) x = 0 := rfl

/-- Pointwise scalar multiplication of `f : C(K, FuzzyNumber)` by `φ : C(K, unitInterval)`. -/
noncomputable def unitIntervalSmul (φ : C(K, unitInterval)) (f : C(K, FuzzyNumber)) :
    C(K, FuzzyNumber) where
  toFun x := (φ x : ℝ) • f x
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let c : ℝ := dist (f x) 0 + 1
    have hc : 0 < c := by linarith [dist_nonneg (x := f x) (y := (0 : FuzzyNumber))]
    have hφ := Metric.tendsto_nhds.mp
      ((continuous_subtype_val.comp φ.continuous).continuousAt (x := x))
      (ε / (2 * c)) (div_pos hε (by linarith))
    have hf := Metric.tendsto_nhds.mp (f.continuous.continuousAt (x := x)) (ε / 2) (half_pos hε)
    filter_upwards [hφ, hf] with y hy₁ hy₂
    have hy₁' : |(φ y : ℝ) - (φ x : ℝ)| < ε / (2 * c) := by
      simpa [Real.dist_eq] using hy₁
    have h1 : |(φ y : ℝ) - (φ x : ℝ)| * dist (f x) 0 < ε / 2 := by
      calc |(φ y : ℝ) - (φ x : ℝ)| * dist (f x) 0
          ≤ |(φ y : ℝ) - (φ x : ℝ)| * c :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (2 * c)) * c := mul_lt_mul_of_pos_right hy₁' hc
        _ = ε / 2 := by field_simp
    have h2 : (φ y : ℝ) * dist (f y) (f x) ≤ ε / 2 := by
      calc (φ y : ℝ) * dist (f y) (f x)
          ≤ 1 * (ε / 2) :=
            mul_le_mul (unitInterval.le_one (φ y)) hy₂.le dist_nonneg zero_le_one
        _ = ε / 2 := one_mul _
    calc dist ((φ y : ℝ) • f y) ((φ x : ℝ) • f x)
        = dist ((φ x : ℝ) • f x) ((φ y : ℝ) • f y) := dist_comm _ _
      _ ≤ |(φ x : ℝ) - (φ y : ℝ)| * dist (f x) 0 + (φ y : ℝ) * dist (f x) (f y) :=
          FuzzyNumber.dist_smul_le_of_nonneg
            (unitInterval.nonneg (φ x)) (unitInterval.nonneg (φ y)) (f x) (f y)
      _ = |(φ y : ℝ) - (φ x : ℝ)| * dist (f x) 0 + (φ y : ℝ) * dist (f y) (f x) := by
          rw [abs_sub_comm, dist_comm (f x) (f y)]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε

/-- Evaluation of `unitIntervalSmul φ f` at `x`. -/
@[simp] lemma unitIntervalSmul_apply (φ : C(K, unitInterval)) (f : C(K, FuzzyNumber)) (x : K) :
    unitIntervalSmul φ f x = (φ x : ℝ) • f x := rfl

/-- Constant `1` in `C(K, unitInterval)`. -/
def unitIntervalOne : C(K, unitInterval) := ContinuousMap.const K 1

/-- Evaluation of `unitIntervalOne` at `x`. -/
@[simp] lemma unitIntervalOne_apply (x : K) : (unitIntervalOne : C(K, unitInterval)) x = 1 := rfl

/-- Pointwise complement `1 - φ` in `C(K, unitInterval)`. -/
def oneSub (φ : C(K, unitInterval)) : C(K, unitInterval) where
  toFun x := ⟨1 - (φ x : ℝ), sub_nonneg.mpr (unitInterval.le_one (φ x)),
    sub_le_self 1 (unitInterval.nonneg (φ x))⟩
  continuous_toFun :=
    (continuous_const.sub (continuous_subtype_val.comp φ.continuous)).subtype_mk _

/-- Real value of `oneSub φ` at `x`. -/
@[simp] lemma coe_oneSub_apply (φ : C(K, unitInterval)) (x : K) :
    (oneSub φ x : ℝ) = 1 - (φ x : ℝ) := rfl

/-- Involution property `oneSub (oneSub φ) = φ`. -/
@[simp] lemma oneSub_oneSub (φ : C(K, unitInterval)) : oneSub (oneSub φ) = φ := by
  ext x; simp

/-- Pointwise product `φ * ψ` in `C(K, unitInterval)`. -/
def unitIntervalMul (φ ψ : C(K, unitInterval)) : C(K, unitInterval) where
  toFun x := φ x * ψ x
  continuous_toFun :=
    ((continuous_subtype_val.comp φ.continuous).mul
      (continuous_subtype_val.comp ψ.continuous)).subtype_mk _

/-- Real value of `unitIntervalMul φ ψ` at `x`. -/
@[simp] lemma coe_unitIntervalMul_apply (φ ψ : C(K, unitInterval)) (x : K) :
    (unitIntervalMul φ ψ x : ℝ) = (φ x : ℝ) * (ψ x : ℝ) := rfl

/-- Pointwise `n`-th power `φ ^ n` in `C(K, unitInterval)`. -/
def unitIntervalPow (φ : C(K, unitInterval)) (n : ℕ) : C(K, unitInterval) where
  toFun x := φ x ^ n
  continuous_toFun :=
    ((continuous_subtype_val.comp φ.continuous).pow n).subtype_mk _

/-- Real value of `unitIntervalPow φ n` at `x`. -/
@[simp] lemma coe_unitIntervalPow_apply (φ : C(K, unitInterval)) (n : ℕ) (x : K) :
    (unitIntervalPow φ n x : ℝ) = (φ x : ℝ) ^ n := rfl

end Operations

section ConvMultipliers

variable {K : Type*} [TopologicalSpace K]

/-- The multiplier set $\mathrm{Conv}(W)$ of a subset $W \subseteq C(K, \mathbb{E}^1)$:
all continuous functions $\varphi \in C(K, [0, 1])$ such that $\varphi f + (1 - \varphi) g \in W$
for every $f, g \in W$. -/
def convSet (W : Set C(K, FuzzyNumber)) : Set C(K, unitInterval) :=
  {φ : C(K, unitInterval) | ∀ f ∈ W, ∀ g ∈ W,
    pointwiseAdd (unitIntervalSmul φ f) (unitIntervalSmul (oneSub φ) g) ∈ W}

/-- Membership characterization for `convSet W`. -/
@[simp, grind =] lemma mem_convSet_iff {W : Set C(K, FuzzyNumber)} {φ : C(K, unitInterval)} :
    φ ∈ convSet W ↔ ∀ f ∈ W, ∀ g ∈ W,
      pointwiseAdd (unitIntervalSmul φ f) (unitIntervalSmul (oneSub φ) g) ∈ W := Iff.rfl

/-- The constant function `1` always lies in `convSet W`. -/
theorem one_mem_convSet (W : Set C(K, FuzzyNumber)) : unitIntervalOne ∈ convSet W := by
  intro f hf g _
  have heq : pointwiseAdd (unitIntervalSmul unitIntervalOne f)
      (unitIntervalSmul (oneSub unitIntervalOne) g) = f := by
    exact ContinuousMap.ext fun x ↦ by simp
  rwa [heq]

/-- **Multiplier complement stability**: if `φ ∈ convSet W`, then `1 - φ ∈ convSet W`. -/
theorem one_sub_mem_convSet {W : Set C(K, FuzzyNumber)} {φ : C(K, unitInterval)}
    (hφ : φ ∈ convSet W) : oneSub φ ∈ convSet W := by
  intro f hf g hg
  have heq : pointwiseAdd (unitIntervalSmul (oneSub φ) f) (unitIntervalSmul (oneSub (oneSub φ)) g) =
      pointwiseAdd (unitIntervalSmul φ g) (unitIntervalSmul (oneSub φ) f) := by
    ext x; simp [add_comm]
  rw [heq]
  exact hφ g hg f hf

/-- **Multiplier product stability**: if `φ, ψ ∈ convSet W`, then `φ * ψ ∈ convSet W`. -/
theorem mul_mem_convSet {W : Set C(K, FuzzyNumber)} {φ ψ : C(K, unitInterval)}
    (hφ : φ ∈ convSet W) (hψ : ψ ∈ convSet W) : unitIntervalMul φ ψ ∈ convSet W := by
  intro f hf g hg
  have hinner : pointwiseAdd (unitIntervalSmul ψ f) (unitIntervalSmul (oneSub ψ) g) ∈ W :=
    hψ f hf g hg
  have houter := hφ _ hinner g hg
  have heq : pointwiseAdd (unitIntervalSmul (unitIntervalMul φ ψ) f)
      (unitIntervalSmul (oneSub (unitIntervalMul φ ψ)) g) =
      pointwiseAdd (unitIntervalSmul φ
        (pointwiseAdd (unitIntervalSmul ψ f) (unitIntervalSmul (oneSub ψ) g)))
        (unitIntervalSmul (oneSub φ) g) := by
    ext x
    simp only [pointwiseAdd_apply, unitIntervalSmul_apply, coe_unitIntervalMul_apply,
      coe_oneSub_apply]
    have hφ0 : 0 ≤ (φ x : ℝ) := unitInterval.nonneg (φ x)
    have h1φ0 : 0 ≤ 1 - (φ x : ℝ) := sub_nonneg.mpr (unitInterval.le_one (φ x))
    have h1ψ0 : 0 ≤ 1 - (ψ x : ℝ) := sub_nonneg.mpr (unitInterval.le_one (ψ x))
    have hid : 1 - (φ x : ℝ) * (ψ x : ℝ) =
        (φ x : ℝ) * (1 - (ψ x : ℝ)) + (1 - (φ x : ℝ)) := by ring
    rw [hid, smul_add (φ x : ℝ),
      FuzzyNumber.add_smul_of_nonneg (mul_nonneg hφ0 h1ψ0) h1φ0,
      mul_smul, mul_smul, add_assoc]
  rwa [heq]

/-- Power stability of `convSet W`: if `φ ∈ convSet W`, then `φ ^ n ∈ convSet W` for all `n`. -/
theorem pow_mem_convSet {W : Set C(K, FuzzyNumber)} {φ : C(K, unitInterval)}
    (hφ : φ ∈ convSet W) (n : ℕ) : unitIntervalPow φ n ∈ convSet W := by
  induction n with
  | zero =>
    have heq : unitIntervalPow φ 0 = unitIntervalOne := by ext x; simp
    rw [heq]; exact one_mem_convSet W
  | succ n ih =>
    have heq : unitIntervalPow φ (n + 1) = unitIntervalMul (unitIntervalPow φ n) φ := by
      ext x; simp [pow_succ]
    rw [heq]; exact mul_mem_convSet ih hφ

/-- A subset $M \subseteq C(K, [0, 1])$ separates the points of $K$ if for any distinct
$s, t \in K$, there exists $\varphi \in M$ with $\varphi(s) \ne \varphi(t)$. -/
def SeparatesPoints (M : Set C(K, unitInterval)) : Prop :=
  ∀ ⦃s t : K⦄, s ≠ t → ∃ φ ∈ M, φ s ≠ φ t

/-- Definitional unfolding of `SeparatesPoints`. -/
lemma separatesPoints_def (M : Set C(K, unitInterval)) :
    SeparatesPoints M = (∀ ⦃s t : K⦄, s ≠ t → ∃ φ ∈ M, φ s ≠ φ t) := rfl

end ConvMultipliers

section NeighborhoodSeparation

private lemma exists_pow_one_sub_pow_bounds {a b δ : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hδ : 0 < δ) :
    ∃ m n : ℕ, (∀ x : ℝ, 0 ≤ x → x ≤ a → 1 - δ < (1 - x ^ m) ^ n) ∧
      (∀ x : ℝ, b ≤ x → x ≤ 1 → (1 - x ^ m) ^ n < δ) := by
  have hb0 : 0 < b := ha0.trans hab
  have ha1 : a < 1 := hab.trans hb1
  have hab_lt1 : a / b < 1 := (div_lt_one hb0).mpr hab
  have hab_nonneg : 0 ≤ a / b := div_nonneg ha0.le hb0.le
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1) (δ / 2) (half_pos hδ)
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hab_nonneg hab_lt1) (δ * δ / 4) (by positivity)
  let m : ℕ := max (max m₁ m₂) 1
  have hm_ge₁ : m₁ ≤ m := (le_max_left m₁ m₂).trans (le_max_left _ 1)
  have hm_ge₂ : m₂ ≤ m := (le_max_right m₁ m₂).trans (le_max_left _ 1)
  have ham_lt : a ^ m < δ / 2 := by
    have h := hm₁ m hm_ge₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg ha0.le m)] at h
  have habm_lt : (a / b) ^ m < δ * δ / 4 := by
    have h := hm₂ m hm_ge₂
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hab_nonneg m)] at h
  have hbm_pos : 0 < b ^ m := pow_pos hb0 m
  let n : ℕ := Nat.ceil (2 / (δ * b ^ m))
  have hn_ge : 2 / (δ * b ^ m) ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < 2 / (δ * b ^ m) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m, n, fun x hx0 hxa ↦ ?_, fun x hbx hx1 ↦ ?_⟩
  · have hxm_le : x ^ m ≤ a ^ m := pow_le_pow_left₀ hx0 hxa m
    have hxm_le1 : x ^ m ≤ 1 := hxm_le.trans (pow_le_one₀ ha0.le ha1.le)
    have hbern : 1 - (n : ℝ) * x ^ m ≤ (1 - x ^ m) ^ n := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x ^ m) n
      simpa [sub_eq_add_neg, neg_mul] using h1
    have hnam : (n : ℝ) * a ^ m < δ := by
      calc (n : ℝ) * a ^ m
          < (2 / (δ * b ^ m) + 1) * a ^ m := mul_lt_mul_of_pos_right hn_lt (pow_pos ha0 m)
        _ = (2 / δ) * (a / b) ^ m + a ^ m := by rw [div_pow]; field_simp
        _ < (2 / δ) * (δ * δ / 4) + δ / 2 :=
            add_lt_add (mul_lt_mul_of_pos_left habm_lt (by positivity)) ham_lt
        _ = δ := by field_simp; ring
    have hnxm : (n : ℝ) * x ^ m ≤ (n : ℝ) * a ^ m :=
      mul_le_mul_of_nonneg_left hxm_le (Nat.cast_nonneg n)
    linarith
  · have hxm_ge : b ^ m ≤ x ^ m := pow_le_pow_left₀ hb0.le hbx m
    have hxm_pos : 0 < x ^ m := hbm_pos.trans_le hxm_ge
    have hxm_le1 : x ^ m ≤ 1 := pow_le_one₀ (hb0.le.trans hbx) hx1
    have h1m_nonneg : 0 ≤ 1 - x ^ m := sub_nonneg.mpr hxm_le1
    have h1p_pos : 0 < 1 + x ^ m := by linarith
    have hprod_le1 : (1 - x ^ m) * (1 + x ^ m) ≤ 1 := by nlinarith [sq_nonneg (x ^ m)]
    have hpow_le : (1 - x ^ m) ^ n * (1 + x ^ m) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg h1m_nonneg h1p_pos.le) hprod_le1
    have hbern : 1 + (n : ℝ) * x ^ m ≤ (1 + x ^ m) ^ n :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x ^ m) n
    have h1p_ge : 1 + 2 / δ ≤ 1 + (n : ℝ) * x ^ m := by
      have hnb : 2 / δ ≤ (n : ℝ) * b ^ m := by
        calc 2 / δ = (2 / (δ * b ^ m)) * b ^ m := by field_simp
          _ ≤ (n : ℝ) * b ^ m := mul_le_mul_of_nonneg_right hn_ge hbm_pos.le
      have hnx : (n : ℝ) * b ^ m ≤ (n : ℝ) * x ^ m :=
        mul_le_mul_of_nonneg_left hxm_ge (Nat.cast_nonneg n)
      linarith
    have hdenom_pos : 0 < 1 + 2 / δ := by positivity
    have hmul : (1 - x ^ m) ^ n * (1 + 2 / δ) ≤ 1 := by
      calc (1 - x ^ m) ^ n * (1 + 2 / δ)
          ≤ (1 - x ^ m) ^ n * (1 + (n : ℝ) * x ^ m) :=
            mul_le_mul_of_nonneg_left h1p_ge (pow_nonneg h1m_nonneg n)
        _ ≤ (1 - x ^ m) ^ n * (1 + x ^ m) ^ n :=
            mul_le_mul_of_nonneg_left hbern (pow_nonneg h1m_nonneg n)
        _ ≤ 1 := hpow_le
    have hlt1 : 1 < δ * (1 + 2 / δ) := by
      have : δ * (1 + 2 / δ) = δ + 2 := by field_simp
      linarith
    nlinarith

private lemma finset_prod_one_sub_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) ∧ ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa0 := hf0 a (Finset.mem_insert_self a s)
    have hfa1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · calc 1 - (f a + ∑ i ∈ s, f i)
          ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by nlinarith
        _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
            mul_le_mul_of_nonneg_left ih'.1 (sub_nonneg.mpr hfa1)
    · calc (1 - f a) * ∏ i ∈ s, (1 - f i)
          ≤ 1 * 1 := mul_le_mul (sub_le_self 1 hfa0) ih'.2
            (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hf1 i (Finset.mem_insert_of_mem hi)))
            zero_le_one
        _ = 1 := one_mul 1

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    calc g a * ∏ i ∈ s, g i
        ≤ 1 * 1 := mul_le_mul (hg1 a (Finset.mem_insert_self a s))
          (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)))
          (Finset.prod_nonneg fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi)) zero_le_one
      _ = 1 := one_mul 1

private lemma finset_prod_le_of_mem {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∏ i ∈ s, g i ≤ g i₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hi₀ (Finset.notMem_empty _)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases Finset.mem_insert.mp hi₀ with rfl | hi₀'
    · exact mul_le_of_le_one_right (hg0 i₀ (Finset.mem_insert_self i₀ s))
        (finset_prod_le_one s g (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)))
    · exact (mul_le_of_le_one_left
        (Finset.prod_nonneg fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
        (hg1 a (Finset.mem_insert_self a s))).trans
        (ih (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi)) hi₀')

/-- **Neighborhood separation lemma**: if $K$ is compact Hausdorff and $\mathrm{Conv}(W)$
separates the points of $K$, then for any $x_0 \in K$ and open neighborhood $N$ of $x_0$,
there exists an open neighborhood $U \subseteq N$ of $x_0$ such that for every
$0 < \delta < 1/2$, some $\varphi \in \mathrm{Conv}(W)$ satisfies $\varphi(t) > 1 - \delta$ on $U$
and $\varphi(t) < \delta$ outside $N$. -/
theorem exists_nhds_approx_of_separatesPoints {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {W : Set C(K, FuzzyNumber)}
    (hsep : SeparatesPoints (convSet W)) {x₀ : K} {N : Set K}
    (hN_open : IsOpen N) (hx₀ : x₀ ∈ N) :
    ∃ U : Set K, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ N ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∃ φ ∈ convSet W, (∀ t ∈ U, 1 - δ < (φ t : ℝ)) ∧ (∀ t ∉ N, (φ t : ℝ) < δ) := by
  classical
  let H : Set K := Nᶜ
  by_cases hHc : H.Nonempty
  · have hpair : ∀ t ∈ H, ∃ (φt : C(K, unitInterval)) (a b b' : ℝ),
        φt ∈ convSet W ∧ 0 < a ∧ a < b ∧ b < b' ∧ b' < 1 ∧
        (φt t : ℝ) < a ∧ b' < (φt x₀ : ℝ) := by
      intro t ht
      have hne : t ≠ x₀ := fun h ↦ ht (h ▸ hx₀)
      obtain ⟨φ₀, hφ₀_mem, hφ₀_ne⟩ := hsep hne
      have hval_ne : (φ₀ t : ℝ) ≠ (φ₀ x₀ : ℝ) := fun h ↦ hφ₀_ne (Subtype.ext h)
      obtain ⟨φt, hφt_mem, hlt⟩ :
          ∃ φt ∈ convSet W, (φt t : ℝ) < (φt x₀ : ℝ) := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact ⟨φ₀, hφ₀_mem, hlt⟩
        · refine ⟨oneSub φ₀, one_sub_mem_convSet hφ₀_mem, ?_⟩
          simp only [coe_oneSub_apply]; linarith
      obtain ⟨c, htc, hcx₀⟩ := exists_between hlt
      obtain ⟨a, hta, hac⟩ := exists_between htc
      obtain ⟨b, hcb, hbx₀⟩ := exists_between hcx₀
      obtain ⟨b', hbb', hb'x₀⟩ := exists_between hbx₀
      exact ⟨φt, a, b, b', hφt_mem, (unitInterval.nonneg (φt t)).trans_lt hta,
        hac.trans hcb, hbb', hb'x₀.trans_le (unitInterval.le_one (φt x₀)), hta, hb'x₀⟩
    choose φt a b b' hφt_mem ha0 hab hbb' hb'1 hta hb'x₀ using hpair
    have hpoly₁ : ∀ t (ht : t ∈ H), ∃ m n : ℕ,
        (∀ x : ℝ, 0 ≤ x → x ≤ a t ht → 3 / 4 < (1 - x ^ m) ^ n) ∧
        (∀ x : ℝ, b t ht ≤ x → x ≤ 1 → (1 - x ^ m) ^ n < 1 / 4) := by
      intro t ht
      obtain ⟨m, n, hlo, hhi⟩ := exists_pow_one_sub_pow_bounds (ha0 t ht) (hab t ht)
        ((hbb' t ht).trans (hb'1 t ht)) (by norm_num : (0 : ℝ) < 1 / 4)
      exact ⟨m, n, fun x hx0 hxa ↦ by linarith [hlo x hx0 hxa], hhi⟩
    choose m₁ n₁ hm₁_lo hm₁_hi using hpoly₁
    let p₁ : ∀ t (ht : t ∈ H), C(K, unitInterval) := fun t ht ↦
      unitIntervalPow (oneSub (unitIntervalPow (φt t ht) (m₁ t ht))) (n₁ t ht)
    let V : ∀ t (ht : t ∈ H), Set K := fun t ht ↦ {s : K | 3 / 4 < (p₁ t ht s : ℝ)}
    have hV_open : ∀ t (ht : t ∈ H), IsOpen (V t ht) := fun t ht ↦
      isOpen_lt continuous_const (continuous_subtype_val.comp (p₁ t ht).continuous)
    have hHc_comp : IsCompact H := hN_open.isClosed_compl.isCompact
    have hcov : H ⊆ ⋃ t : H, V t.1 t.2 := by
      intro t ht
      refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, ?_⟩
      change 3 / 4 < (1 - (φt t ht t : ℝ) ^ m₁ t ht) ^ n₁ t ht
      exact hm₁_lo t ht _ (unitInterval.nonneg _) (hta t ht).le
    obtain ⟨F, hF_cov⟩ := hHc_comp.elim_finite_subcover (fun i : H ↦ V i.1 i.2)
      (fun i ↦ hV_open i.1 i.2) hcov
    have hF_ne : F.Nonempty := by
      obtain ⟨t₀, ht₀⟩ := hHc
      obtain ⟨i, hiF, _⟩ := Set.mem_iUnion₂.mp (hF_cov ht₀)
      exact ⟨i, hiF⟩
    have hcard_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF_ne)
    let δ₁ : ℝ := 1 / (4 * (F.card : ℝ))
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₁_le : δ₁ ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hF_ne
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpoly₂ : ∀ i : H, ∃ m n : ℕ,
        (∀ x : ℝ, 0 ≤ x → x ≤ b i.1 i.2 → 1 - δ₁ < (1 - x ^ m) ^ n) ∧
        (∀ x : ℝ, b' i.1 i.2 ≤ x → x ≤ 1 → (1 - x ^ m) ^ n < δ₁) := fun i ↦
      exists_pow_one_sub_pow_bounds ((ha0 i.1 i.2).trans (hab i.1 i.2))
        (hbb' i.1 i.2) (hb'1 i.1 i.2) hδ₁_pos
    choose m₂ n₂ hm₂_lo hm₂_hi using hpoly₂
    let p₂ : H → C(K, unitInterval) := fun i ↦
      unitIntervalPow (oneSub (unitIntervalPow (φt i.1 i.2) (m₂ i))) (n₂ i)
    have hp₂_mem : ∀ i : H, p₂ i ∈ convSet W := fun i ↦
      pow_mem_convSet (one_sub_mem_convSet (pow_mem_convSet (hφt_mem i.1 i.2) (m₂ i))) (n₂ i)
    have hprod_cont : ∀ S : Finset H, Continuous fun s : K ↦ ∏ i ∈ S, (1 - (p₂ i s : ℝ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have heq : (fun s_1 : K ↦ ∏ i ∈ insert a s, (1 - (p₂ i s_1 : ℝ))) =
            fun s_1 : K ↦ (1 - (p₂ a s_1 : ℝ)) * ∏ i ∈ s, (1 - (p₂ i s_1 : ℝ)) := by
          ext s_1; rw [Finset.prod_insert ha]
        rw [heq]
        exact (continuous_const.sub (continuous_subtype_val.comp (p₂ a).continuous)).mul ih
    let mkProd : Finset H → C(K, unitInterval) := fun S ↦
      { toFun := fun s ↦ ⟨∏ i ∈ S, (1 - (p₂ i s : ℝ)),
          Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (unitInterval.le_one _),
          finset_prod_le_one S (fun i ↦ 1 - (p₂ i s : ℝ))
            (fun i _ ↦ sub_nonneg.mpr (unitInterval.le_one _))
            (fun i _ ↦ sub_le_self 1 (unitInterval.nonneg _))⟩
        continuous_toFun := Continuous.subtype_mk (hprod_cont S) _ }
    let prodRest : C(K, unitInterval) := mkProd F
    have hprodRest_mem : prodRest ∈ convSet W := by
      have hgen : ∀ S : Finset H, mkProd S ∈ convSet W := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          convert one_mem_convSet W
          ext s; simp [mkProd]
        | @insert a s ha ih =>
          convert mul_mem_convSet (one_sub_mem_convSet (hp₂_mem a)) ih
          ext x
          simp [mkProd, Finset.prod_insert ha]
      exact hgen F
    let ψ : C(K, unitInterval) := oneSub prodRest
    have hψ_mem : ψ ∈ convSet W := one_sub_mem_convSet hprodRest_mem
    have hψ_x₀ : (ψ x₀ : ℝ) < 1 / 4 := by
      rw [coe_oneSub_apply]
      change 1 - ∏ i ∈ F, (1 - (p₂ i x₀ : ℝ)) < 1 / 4
      have hbound := (finset_prod_one_sub_bounds F (fun i ↦ (p₂ i x₀ : ℝ))
        (fun i _ ↦ unitInterval.nonneg _) (fun i _ ↦ unitInterval.le_one _)).1
      have hsum_lt : ∑ i ∈ F, (p₂ i x₀ : ℝ) < 1 / 4 := by
        calc ∑ i ∈ F, (p₂ i x₀ : ℝ)
            < ∑ _i ∈ F, δ₁ := Finset.sum_lt_sum_of_nonempty hF_ne fun i _ ↦ by
              change (1 - (φt i.1 i.2 x₀ : ℝ) ^ m₂ i) ^ n₂ i < δ₁
              exact hm₂_hi i _ (hb'x₀ i.1 i.2).le (unitInterval.le_one _)
          _ = (F.card : ℝ) * δ₁ := by simp
          _ = 1 / 4 := by dsimp [δ₁]; field_simp
      linarith
    have hψ_Hc : ∀ t ∈ H, 3 / 4 < (ψ t : ℝ) := by
      intro t ht
      obtain ⟨i, hiF, hti⟩ := Set.mem_iUnion₂.mp (hF_cov ht)
      have hlt_b : (φt i.1 i.2 t : ℝ) < b i.1 i.2 := by
        by_contra hge
        push Not at hge
        have hbad : (p₁ i.1 i.2 t : ℝ) < 1 / 4 := by
          change (1 - (φt i.1 i.2 t : ℝ) ^ m₁ i.1 i.2) ^ n₁ i.1 i.2 < 1 / 4
          exact hm₁_hi i.1 i.2 _ hge (unitInterval.le_one _)
        change 3 / 4 < (p₁ i.1 i.2 t : ℝ) at hti
        linarith
      have hp₂_gt : 3 / 4 < (p₂ i t : ℝ) := by
        have h1 : 1 - δ₁ < (p₂ i t : ℝ) := by
          change 1 - δ₁ < (1 - (φt i.1 i.2 t : ℝ) ^ m₂ i) ^ n₂ i
          exact hm₂_lo i _ (unitInterval.nonneg _) hlt_b.le
        linarith
      rw [coe_oneSub_apply]
      change 3 / 4 < 1 - ∏ j ∈ F, (1 - (p₂ j t : ℝ))
      have hle_term : ∏ j ∈ F, (1 - (p₂ j t : ℝ)) ≤ 1 - (p₂ i t : ℝ) :=
        finset_prod_le_of_mem F (fun j ↦ 1 - (p₂ j t : ℝ))
          (fun j _ ↦ sub_nonneg.mpr (unitInterval.le_one _))
          (fun j _ ↦ sub_le_self 1 (unitInterval.nonneg _)) hiF
      linarith
    let U : Set K := {s : K | (ψ s : ℝ) < 1 / 4}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_subtype_val.comp ψ.continuous) continuous_const
    have hU_sub : U ⊆ N := fun t htU ↦ by
      by_contra htN
      have := hψ_Hc t htN
      change (ψ t : ℝ) < 1 / 4 at htU
      linarith
    refine ⟨U, hU_open, hψ_x₀, hU_sub, fun δ hδ0 _ ↦ ?_⟩
    obtain ⟨M, N', hM_lo, hM_hi⟩ := exists_pow_one_sub_pow_bounds
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) hδ0
    let φ : C(K, unitInterval) := unitIntervalPow (oneSub (unitIntervalPow ψ M)) N'
    refine ⟨φ, pow_mem_convSet (one_sub_mem_convSet (pow_mem_convSet hψ_mem M)) N',
      fun t htU ↦ ?_, fun t htN ↦ ?_⟩
    · change 1 - δ < (1 - (ψ t : ℝ) ^ M) ^ N'
      exact hM_lo _ (unitInterval.nonneg _) (le_of_lt htU)
    · change (1 - (ψ t : ℝ) ^ M) ^ N' < δ
      exact hM_hi _ (le_of_lt (hψ_Hc t htN)) (unitInterval.le_one _)
  · rw [Set.not_nonempty_iff_eq_empty] at hHc
    have hN_univ : N = Set.univ := compl_empty_iff.mp hHc
    subst hN_univ
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x₀, Set.Subset.rfl, fun δ hδ0 hδ1 ↦ ?_⟩
    refine ⟨unitIntervalOne, one_mem_convSet W, fun t _ ↦ ?_, fun t ht ↦ absurd (Set.mem_univ t) ht⟩
    simp only [unitIntervalOne_apply, Set.Icc.coe_one]
    linarith

end NeighborhoodSeparation

end Papers.arxiv_2512_20667
