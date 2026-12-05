module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: G. V. R. Babu and Alemayehu G. Negash
(G. N. Alemayehu), "A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying
Property (E. A)", arXiv:2508.00839 (v1), https://arxiv.org/abs/2508.00839 (Applied Mathematics
E-Notes, 10 (2010), 167-174). Original paper copyright (c) 2010, 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.PropertyEA
public import Papers.arxiv_2508_00839.Examples

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hypothesis-Sharpness Counterexamples for the Main Common Fixed-Point Theorem

This module formalizes the hypothesis-sharpness remarks and counterexamples from Section 3 of
G. V. R. Babu and A. G. Negash, *"A Common Fixed Point Theorem For Weakly Compatible Mappings
Satisfying Property (E. A)"*, `arXiv:2508.00839v1` (`AMEN__090818__Final_version.tex`,
lines 505–571):

1. **Sharpness of closedness of `f(X)` (Remark 3.8 & Example 3.9)**: `openRangeSharpF`,
   `openRangeSharpT`, and `openRangeSharpPhi` on $[1/2, 1]$, showing that when $f(X) = (2/3, 1]$
   is not closed, weakly compatible relatively weakly contractive self-maps satisfying property
   (E.A) may fail to possess any common fixed point.
2. **Sharpness of property (E.A) (Remark 3.10 & Example 3.11)**: `noPropertyEASharpF`,
   `noPropertyEASharpT`, and `noPropertyEASharpPhi` on $[1/2, 1]$, showing that when property
   (E.A) fails, weakly compatible relatively weakly contractive self-maps with closed range
   $f(X) = \{2/3, 1\}$ may fail to possess any common fixed point.

## Main declarations

- `openRangeSharpF`, `openRangeSharpT`, `openRangeSharpPhi`,
  `isWeakControl_openRangeSharpPhi`, `hasPropertyEA_openRangeSharp`,
  `weaklyCompatible_openRangeSharp`, `isWeaklyContractiveWithRel_openRangeSharp`,
  `image_coe_range_openRangeSharpF`, `not_isClosed_range_openRangeSharpF`,
  `not_range_openRangeSharpT_subset`, `not_exists_commonFixedPt_openRangeSharp`,
  `exists_hasPropertyEA_not_isClosed_no_commonFixedPt`.
- `noPropertyEASharpF`, `noPropertyEASharpT`, `noPropertyEASharpPhi`,
  `isWeakControl_noPropertyEASharpPhi`, `weaklyCompatible_noPropertyEASharp`,
  `image_coe_range_noPropertyEASharpF`, `isClosed_range_noPropertyEASharpF`,
  `isWeaklyContractiveWithRel_noPropertyEASharp`, `one_sixth_le_sub_noPropertyEASharp`,
  `not_hasPropertyEA_noPropertyEASharp`, `not_exists_commonFixedPt_noPropertyEASharp`,
  `exists_isClosed_not_hasPropertyEA_no_commonFixedPt`.

## Source correspondence

- `arXiv:2508.00839v1`, Section 3 (`AMEN__090818__Final_version.tex`):
  - Remark 3.8 & Example 3.9 (lines 505–540): `openRangeSharpF`, `openRangeSharpT`,
    `openRangeSharpPhi`, and `exists_hasPropertyEA_not_isClosed_no_commonFixedPt`.
  - Remark 3.10 & Example 3.11 (lines 542–570): `noPropertyEASharpF`, `noPropertyEASharpT`,
    `noPropertyEASharpPhi`, and `exists_isClosed_not_hasPropertyEA_no_commonFixedPt`.

## Formalization Notes

- In Remark 3.8 (line 506), the cross-reference to "Theorem 2.1" is a typographical slip for
  "Theorem 3.1": Example 3.9 has $T(X) \not\subseteq f(X)$ (e.g. $1/2 \in T(X) \setminus f(X)$)
  and instead isolates the necessity of closedness of $f(X)$ in Theorem 3.1
  (`not_range_openRangeSharpT_subset`, `exists_hasPropertyEA_not_isClosed_no_commonFixedPt`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00839

open Filter Metric

/-! ### 1. Sharpness of Closedness of `f(X)` -/

section OpenRangeSharp

private lemma half_le_sub_three_halves_sq_sharp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    t / 2 ≤ t - (3 / 2 : ℝ) * t ^ 2 := by
  have hfac : 0 ≤ t * (1 - 3 * t) := mul_nonneg ht0 (by linarith)
  linarith

/-- The self-map $f : [1/2, 1] \to [1/2, 1]$ given by $f(x) = 1$ for $x \le 2/3$ and $f(x) = x$
for $x > 2/3$. -/
noncomputable def openRangeSharpF (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else x

lemma openRangeSharpF_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    openRangeSharpF x = if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else x := rfl

@[simp, grind =]
theorem openRangeSharpF_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    openRangeSharpF x = if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else x := rfl

/-- The self-map $T : [1/2, 1] \to [1/2, 1]$ given by $T(x) = 1/2$ for $x \le 2/3$ and
$T(x) = 1 - x/2$ for $x > 2/3$. -/
noncomputable def openRangeSharpT (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if h : (x : ℝ) ≤ 2 / 3 then ⟨1 / 2, by norm_num⟩
  else ⟨1 - (x : ℝ) / 2, by
    have _hgt : 2 / 3 < (x : ℝ) := lt_of_not_ge h
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    constructor <;> linarith⟩

lemma openRangeSharpT_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    openRangeSharpT x =
      if h : (x : ℝ) ≤ 2 / 3 then ⟨1 / 2, by norm_num⟩
      else ⟨1 - (x : ℝ) / 2, by
        have _hgt : 2 / 3 < (x : ℝ) := lt_of_not_ge h
        have hx1 : (x : ℝ) ≤ 1 := x.2.2
        constructor <;> linarith⟩ := rfl

@[simp, grind =]
theorem openRangeSharpT_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    (openRangeSharpT x : ℝ) = if (x : ℝ) ≤ 2 / 3 then 1 / 2 else 1 - (x : ℝ) / 2 := by
  by_cases h : (x : ℝ) ≤ 2 / 3
  · simp [openRangeSharpT_def, h]
  · simp [openRangeSharpT_def, h]

/-- Quadratic weak control function $\varphi(t) = \frac{3}{2} t^2$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def openRangeSharpPhi (t : NNReal) : NNReal := (3 / 2 : NNReal) * t ^ 2

lemma openRangeSharpPhi_def (t : NNReal) :
    openRangeSharpPhi t = (3 / 2 : NNReal) * t ^ 2 := rfl

@[simp, grind =]
theorem openRangeSharpPhi_apply (t : NNReal) :
    openRangeSharpPhi t = (3 / 2 : NNReal) * t ^ 2 := rfl

/-- The control function `openRangeSharpPhi` is a weak control function. -/
theorem isWeakControl_openRangeSharpPhi : IsWeakControl openRangeSharpPhi :=
  isWeakControl_const_mul_pow (by norm_num) (by decide)

/-- The pair `(openRangeSharpF, openRangeSharpT)` satisfies property (E.A) on $[1/2, 1]$. -/
theorem hasPropertyEA_openRangeSharp :
    Topology.HasPropertyEA openRangeSharpF openRangeSharpT := by
  rw [Topology.hasPropertyEA_iff]
  refine ⟨closedUnitHalfSeq, ⟨2 / 3, by norm_num⟩, ?_, ?_⟩
  · have heq : (fun n ↦ openRangeSharpF (closedUnitHalfSeq n)) =
        fun n ↦ closedUnitHalfF (closedUnitHalfSeq n) := by
      funext n
      have hgt : 2 / 3 < (closedUnitHalfSeq n : ℝ) := two_thirds_lt_closedUnitHalfSeq n
      rw [openRangeSharpF_apply, closedUnitHalfF_apply]
      split_ifs
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    rw [heq]
    exact tendsto_closedUnitHalfF_seq
  · have heq : (fun n ↦ openRangeSharpT (closedUnitHalfSeq n)) =
        fun n ↦ closedUnitHalfT (closedUnitHalfSeq n) := by
      funext n
      have hgt : 2 / 3 < (closedUnitHalfSeq n : ℝ) := two_thirds_lt_closedUnitHalfSeq n
      ext1
      rw [openRangeSharpT_apply, closedUnitHalfT_apply]
      split_ifs
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    rw [heq]
    exact tendsto_closedUnitHalfT_seq

/-- The pair `(openRangeSharpF, openRangeSharpT)` has no coincidence points and is therefore
weakly compatible on $[1/2, 1]$. -/
theorem weaklyCompatible_openRangeSharp :
    Function.WeaklyCompatible openRangeSharpF openRangeSharpT := by
  rw [Function.weaklyCompatible_iff]
  intro x hcoinc
  have hval := congrArg Subtype.val hcoinc
  by_cases hx : (x : ℝ) ≤ 2 / 3
  · simp [openRangeSharpF_apply, openRangeSharpT_apply, hx] at hval
  · simp only [openRangeSharpF_apply, openRangeSharpT_apply, hx, ↓reduceIte] at hval
    have hgt : 2 / 3 < (x : ℝ) := lt_of_not_ge hx
    linarith

/-- The map `openRangeSharpT` is weakly contractive relative to `openRangeSharpF` with control
`openRangeSharpPhi`. -/
theorem isWeaklyContractiveWithRel_openRangeSharp :
    IsWeaklyContractiveWithRel openRangeSharpPhi openRangeSharpT openRangeSharpF := by
  rw [isWeaklyContractiveWithRel_iff]
  refine ⟨isWeakControl_openRangeSharpPhi, fun x y ↦ ?_⟩
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  by_cases hx : (x : ℝ) ≤ 2 / 3 <;> by_cases hy : (y : ℝ) ≤ 2 / 3
  · have hTx : openRangeSharpT x = openRangeSharpT y := by
      ext; simp [openRangeSharpT_apply, hx, hy]
    have hfx : openRangeSharpF x = openRangeSharpF y := by
      ext; simp [openRangeSharpF_apply, hx, hy]
    rw [hTx, hfx, dist_self, dist_self, show nndist (openRangeSharpF y) (openRangeSharpF y) = 0 by
      simp]
    simp [openRangeSharpPhi_apply]
  · have hy_gt : 2 / 3 < (y : ℝ) := lt_of_not_ge hy
    have ht_le : (1 : ℝ) - (y : ℝ) ≤ 1 / 3 := by linarith
    have ht0 : 0 ≤ (1 : ℝ) - (y : ℝ) := by linarith
    have hdist_f : dist (openRangeSharpF x) (openRangeSharpF y) = 1 - (y : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [openRangeSharpF_apply, hx, hy, abs_of_nonneg ht0]
    have hdist_T : dist (openRangeSharpT x) (openRangeSharpT y) = (1 - (y : ℝ)) / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [openRangeSharpT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 / 2 : ℝ) - (1 - (y : ℝ) / 2) = -((1 - (y : ℝ)) / 2) := by ring
      rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    have hphi : (openRangeSharpPhi (nndist (openRangeSharpF x) (openRangeSharpF y)) : ℝ) =
        (3 / 2 : ℝ) * (1 - (y : ℝ)) ^ 2 := by
      rw [openRangeSharpPhi_apply]
      push_cast
      rw [hdist_f]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq_sharp ht0 ht_le
  · have hx_gt : 2 / 3 < (x : ℝ) := lt_of_not_ge hx
    have ht_le : (1 : ℝ) - (x : ℝ) ≤ 1 / 3 := by linarith
    have ht0 : 0 ≤ (1 : ℝ) - (x : ℝ) := by linarith
    have hdist_f : dist (openRangeSharpF x) (openRangeSharpF y) = 1 - (x : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [openRangeSharpF_apply, hx, hy, ↓reduceIte]
      rw [abs_sub_comm, abs_of_nonneg ht0]
    have hdist_T : dist (openRangeSharpT x) (openRangeSharpT y) = (1 - (x : ℝ)) / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [openRangeSharpT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 - (x : ℝ) / 2) - (1 / 2 : ℝ) = (1 - (x : ℝ)) / 2 := by ring
      rw [hdiff, abs_of_nonneg (by linarith)]
    have hphi : (openRangeSharpPhi (nndist (openRangeSharpF x) (openRangeSharpF y)) : ℝ) =
        (3 / 2 : ℝ) * (1 - (x : ℝ)) ^ 2 := by
      rw [openRangeSharpPhi_apply]
      push_cast
      rw [hdist_f]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq_sharp ht0 ht_le
  · have hx_gt : 2 / 3 < (x : ℝ) := lt_of_not_ge hx
    have hy_gt : 2 / 3 < (y : ℝ) := lt_of_not_ge hy
    have hdist_f : dist (openRangeSharpF x) (openRangeSharpF y) = |(x : ℝ) - (y : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [openRangeSharpF_apply, hx, hy]
    have hdist_T : dist (openRangeSharpT x) (openRangeSharpT y) = |(x : ℝ) - (y : ℝ)| / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [openRangeSharpT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 - (x : ℝ) / 2) - (1 - (y : ℝ) / 2) = -(((x : ℝ) - (y : ℝ)) / 2) := by ring
      rw [hdiff, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle_third : |(x : ℝ) - (y : ℝ)| ≤ 1 / 3 := by
      rw [abs_le]
      constructor <;> linarith
    have hphi : (openRangeSharpPhi (nndist (openRangeSharpF x) (openRangeSharpF y)) : ℝ) =
        (3 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| ^ 2 := by
      rw [openRangeSharpPhi_apply]
      push_cast
      rw [hdist_f, sq_abs]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq_sharp (abs_nonneg _) hle_third

/-- The range of `openRangeSharpF` in $\mathbb{R}$ is $(2/3, 1]$. -/
theorem image_coe_range_openRangeSharpF :
    Subtype.val '' Set.range openRangeSharpF = Set.Ioc (2 / 3 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    by_cases hx : (x : ℝ) ≤ 2 / 3
    · simp [openRangeSharpF_apply, hx]
      norm_num
    · simp only [openRangeSharpF_apply, hx, ↓reduceIte]
      exact ⟨lt_of_not_ge hx, x.2.2⟩
  · rintro ⟨hy0, hy1⟩
    have hy_mem : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hy1⟩
    refine ⟨openRangeSharpF ⟨y, hy_mem⟩, ⟨⟨y, hy_mem⟩, rfl⟩, ?_⟩
    have hnot : ¬ y ≤ 2 / 3 := not_le_of_gt hy0
    simp [openRangeSharpF_apply, hnot]

/-- The range of `openRangeSharpF` is not closed in $[1/2, 1]$. -/
theorem not_isClosed_range_openRangeSharpF : ¬ IsClosed (Set.range openRangeSharpF) := by
  intro hclosed
  have htend : Tendsto (fun n ↦ openRangeSharpF (closedUnitHalfSeq n)) atTop
      (nhds ⟨2 / 3, by norm_num⟩) := by
    have heq : (fun n ↦ openRangeSharpF (closedUnitHalfSeq n)) =
        fun n ↦ closedUnitHalfF (closedUnitHalfSeq n) := by
      funext n
      have hgt : 2 / 3 < (closedUnitHalfSeq n : ℝ) := two_thirds_lt_closedUnitHalfSeq n
      rw [openRangeSharpF_apply, closedUnitHalfF_apply]
      split_ifs
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    rw [heq]
    exact tendsto_closedUnitHalfF_seq
  have hmem : (⟨2 / 3, by norm_num⟩ : Set.Icc (1 / 2 : ℝ) 1) ∈ Set.range openRangeSharpF :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨closedUnitHalfSeq n, rfl⟩)
  have hval : (2 / 3 : ℝ) ∈ Subtype.val '' Set.range openRangeSharpF := ⟨_, hmem, rfl⟩
  rw [image_coe_range_openRangeSharpF] at hval
  exact lt_irrefl (2 / 3 : ℝ) hval.1

/-- The range of `openRangeSharpT` is not contained in the range of `openRangeSharpF`. -/
theorem not_range_openRangeSharpT_subset :
    ¬ (Set.range openRangeSharpT ⊆ Set.range openRangeSharpF) := by
  intro hsub
  have hmem : openRangeSharpT ⟨1 / 2, by norm_num⟩ ∈ Set.range openRangeSharpF :=
    hsub ⟨⟨1 / 2, by norm_num⟩, rfl⟩
  have hval : (openRangeSharpT ⟨1 / 2, by norm_num⟩ : ℝ) ∈
      Subtype.val '' Set.range openRangeSharpF := ⟨_, hmem, rfl⟩
  rw [image_coe_range_openRangeSharpF] at hval
  simp [openRangeSharpT_apply] at hval
  norm_num at hval

/-- The pair `(openRangeSharpF, openRangeSharpT)` has no common fixed point in $[1/2, 1]$. -/
theorem not_exists_commonFixedPt_openRangeSharp :
    ¬ ∃ z, Function.IsCommonFixedPt openRangeSharpF openRangeSharpT z := by
  rintro ⟨z, hz⟩
  have hcoinc : openRangeSharpF z = openRangeSharpT z := hz.isCoincidencePt
  have hval := congrArg Subtype.val hcoinc
  by_cases hz_le : (z : ℝ) ≤ 2 / 3
  · simp [openRangeSharpF_apply, openRangeSharpT_apply, hz_le] at hval
  · simp only [openRangeSharpF_apply, openRangeSharpT_apply, hz_le, ↓reduceIte] at hval
    have hz_gt : 2 / 3 < (z : ℝ) := lt_of_not_ge hz_le
    linarith

/-- Sharpness of closedness of $f(X)$: there exist a metric space $X$ and weakly compatible,
relatively weakly contractive self-maps $(f, T)$ satisfying property (E.A) whose range $f(X)$ is
not closed and which admit no common fixed point. -/
theorem exists_hasPropertyEA_not_isClosed_no_commonFixedPt :
    ∃ (X : Type) (_ : MetricSpace X) (f T : X → X),
      Function.WeaklyCompatible f T ∧
      Topology.HasPropertyEA f T ∧
      IsWeaklyContractiveRel T f ∧
      ¬ IsClosed (Set.range f) ∧
      ¬ ∃ z : X, Function.IsCommonFixedPt f T z :=
  ⟨Set.Icc (1 / 2 : ℝ) 1, inferInstance, openRangeSharpF, openRangeSharpT,
    weaklyCompatible_openRangeSharp, hasPropertyEA_openRangeSharp,
    isWeaklyContractiveWithRel_openRangeSharp.isWeaklyContractiveRel,
    not_isClosed_range_openRangeSharpF, not_exists_commonFixedPt_openRangeSharp⟩

end OpenRangeSharp

/-! ### 2. Sharpness of Property (E.A) -/

section NoPropertyEASharp

/-- The self-map $f : [1/2, 1] \to [1/2, 1]$ given by $f(x) = 1$ for $x \le 2/3$ and $f(x) = 2/3$
for $x > 2/3$. -/
noncomputable def noPropertyEASharpF (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else ⟨2 / 3, by norm_num⟩

lemma noPropertyEASharpF_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    noPropertyEASharpF x =
      if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else ⟨2 / 3, by norm_num⟩ := rfl

@[simp, grind =]
theorem noPropertyEASharpF_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    noPropertyEASharpF x =
      if (x : ℝ) ≤ 2 / 3 then ⟨1, by norm_num⟩ else ⟨2 / 3, by norm_num⟩ := rfl

/-- The self-map $T : [1/2, 1] \to [1/2, 1]$ given by $T(x) = 2/3$ for $x \le 2/3$ and
$T(x) = 1/2$ for $x > 2/3$. -/
noncomputable def noPropertyEASharpT (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if (x : ℝ) ≤ 2 / 3 then ⟨2 / 3, by norm_num⟩ else ⟨1 / 2, by norm_num⟩

lemma noPropertyEASharpT_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    noPropertyEASharpT x =
      if (x : ℝ) ≤ 2 / 3 then ⟨2 / 3, by norm_num⟩ else ⟨1 / 2, by norm_num⟩ := rfl

@[simp, grind =]
theorem noPropertyEASharpT_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    noPropertyEASharpT x =
      if (x : ℝ) ≤ 2 / 3 then ⟨2 / 3, by norm_num⟩ else ⟨1 / 2, by norm_num⟩ := rfl

/-- Linear weak control function $\varphi(t) = \frac{1}{2} t$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def noPropertyEASharpPhi (t : NNReal) : NNReal := (1 / 2 : NNReal) * t

lemma noPropertyEASharpPhi_def (t : NNReal) :
    noPropertyEASharpPhi t = (1 / 2 : NNReal) * t := rfl

@[simp, grind =]
theorem noPropertyEASharpPhi_apply (t : NNReal) :
    noPropertyEASharpPhi t = (1 / 2 : NNReal) * t := rfl

/-- The control function `noPropertyEASharpPhi` is a weak control function. -/
theorem isWeakControl_noPropertyEASharpPhi : IsWeakControl noPropertyEASharpPhi :=
  isWeakControl_const_mul (by norm_num)

/-- The pair `(noPropertyEASharpF, noPropertyEASharpT)` has no coincidence points and is
therefore weakly compatible on $[1/2, 1]$. -/
theorem weaklyCompatible_noPropertyEASharp :
    Function.WeaklyCompatible noPropertyEASharpF noPropertyEASharpT := by
  rw [Function.weaklyCompatible_iff]
  intro x hcoinc
  have hval := congrArg Subtype.val hcoinc
  by_cases hx : (x : ℝ) ≤ 2 / 3 <;>
    simp [noPropertyEASharpF_apply, noPropertyEASharpT_apply, hx] at hval <;>
    norm_num at hval

/-- The range of `noPropertyEASharpF` in $\mathbb{R}$ is $\{2/3, 1\}$. -/
theorem image_coe_range_noPropertyEASharpF :
    Subtype.val '' Set.range noPropertyEASharpF = {2 / 3, 1} := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    by_cases hx : (x : ℝ) ≤ 2 / 3
    · simp [noPropertyEASharpF_apply, hx]
    · simp [noPropertyEASharpF_apply, hx]
  · rintro (rfl | rfl)
    · refine ⟨noPropertyEASharpF ⟨1, by norm_num⟩, ⟨⟨1, by norm_num⟩, rfl⟩, ?_⟩
      simp [noPropertyEASharpF_apply]
      norm_num
    · refine ⟨noPropertyEASharpF ⟨1 / 2, by norm_num⟩, ⟨⟨1 / 2, by norm_num⟩, rfl⟩, ?_⟩
      simp [noPropertyEASharpF_apply]
      norm_num

/-- The range of `noPropertyEASharpF` is closed in $[1/2, 1]$. -/
theorem isClosed_range_noPropertyEASharpF : IsClosed (Set.range noPropertyEASharpF) := by
  have heq : Set.range noPropertyEASharpF = Subtype.val ⁻¹' ({2 / 3, 1} : Set ℝ) := by
    rw [← image_coe_range_noPropertyEASharpF]
    exact (Set.preimage_image_eq _ Subtype.coe_injective).symm
  rw [heq]
  have hfin : ({2 / 3, 1} : Set ℝ).Finite := Set.toFinite _
  exact hfin.isClosed.preimage continuous_subtype_val

/-- The map `noPropertyEASharpT` is weakly contractive relative to `noPropertyEASharpF` with
control `noPropertyEASharpPhi`. -/
theorem isWeaklyContractiveWithRel_noPropertyEASharp :
    IsWeaklyContractiveWithRel noPropertyEASharpPhi noPropertyEASharpT noPropertyEASharpF := by
  rw [isWeaklyContractiveWithRel_iff]
  refine ⟨isWeakControl_noPropertyEASharpPhi, fun x y ↦ ?_⟩
  by_cases hx : (x : ℝ) ≤ 2 / 3 <;> by_cases hy : (y : ℝ) ≤ 2 / 3
  · simp [noPropertyEASharpF_apply, noPropertyEASharpT_apply, hx, hy, noPropertyEASharpPhi_apply]
  · simp [Subtype.dist_eq, Real.dist_eq, noPropertyEASharpF_apply, noPropertyEASharpT_apply,
      hx, hy, noPropertyEASharpPhi_apply, coe_nndist]
    norm_num
  · simp [Subtype.dist_eq, Real.dist_eq, noPropertyEASharpF_apply, noPropertyEASharpT_apply,
      hx, hy, noPropertyEASharpPhi_apply, coe_nndist]
    norm_num
  · simp [noPropertyEASharpF_apply, noPropertyEASharpT_apply, hx, hy, noPropertyEASharpPhi_apply]

/-- For every $x \in [1/2, 1]$, the gap $f(x) - T(x)$ is bounded below by $1/6$. -/
theorem one_sixth_le_sub_noPropertyEASharp (x : Set.Icc (1 / 2 : ℝ) 1) :
    (1 / 6 : ℝ) ≤ (noPropertyEASharpF x : ℝ) - (noPropertyEASharpT x : ℝ) := by
  by_cases hx : (x : ℝ) ≤ 2 / 3
  · simp [noPropertyEASharpF_apply, noPropertyEASharpT_apply, hx]
    norm_num
  · simp [noPropertyEASharpF_apply, noPropertyEASharpT_apply, hx]
    norm_num

/-- The pair `(noPropertyEASharpF, noPropertyEASharpT)` does not satisfy property (E.A) on
$[1/2, 1]$. -/
theorem not_hasPropertyEA_noPropertyEASharp :
    ¬ Topology.HasPropertyEA noPropertyEASharpF noPropertyEASharpT := by
  rw [Topology.hasPropertyEA_iff]
  rintro ⟨u, t, hf, hT⟩
  have hf' : Tendsto (fun n ↦ (noPropertyEASharpF (u n) : ℝ)) atTop (nhds (t : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hf
  have hT' : Tendsto (fun n ↦ (noPropertyEASharpT (u n) : ℝ)) atTop (nhds (t : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hT
  have hsub : Tendsto (fun n ↦ (noPropertyEASharpF (u n) : ℝ) - (noPropertyEASharpT (u n) : ℝ))
      atTop (nhds 0) := by
    simpa using hf'.sub hT'
  have hle : (1 / 6 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsub (Eventually.of_forall fun n ↦ ?_)
    exact one_sixth_le_sub_noPropertyEASharp (u n)
  norm_num at hle

/-- The pair `(noPropertyEASharpF, noPropertyEASharpT)` has no common fixed point in $[1/2, 1]$.
-/
theorem not_exists_commonFixedPt_noPropertyEASharp :
    ¬ ∃ z, Function.IsCommonFixedPt noPropertyEASharpF noPropertyEASharpT z := by
  rintro ⟨z, hz⟩
  have hle := one_sixth_le_sub_noPropertyEASharp z
  have hcoinc : noPropertyEASharpF z = noPropertyEASharpT z := hz.isCoincidencePt
  rw [hcoinc, sub_self] at hle
  norm_num at hle

/-- Sharpness of property (E.A): there exist a metric space $X$ and weakly compatible, relatively
weakly contractive self-maps $(f, T)$ with closed range $f(X)$ that fail property (E.A) and admit
no common fixed point. -/
theorem exists_isClosed_not_hasPropertyEA_no_commonFixedPt :
    ∃ (X : Type) (_ : MetricSpace X) (f T : X → X),
      Function.WeaklyCompatible f T ∧
      IsClosed (Set.range f) ∧
      IsWeaklyContractiveRel T f ∧
      ¬ Topology.HasPropertyEA f T ∧
      ¬ ∃ z : X, Function.IsCommonFixedPt f T z :=
  ⟨Set.Icc (1 / 2 : ℝ) 1, inferInstance, noPropertyEASharpF, noPropertyEASharpT,
    weaklyCompatible_noPropertyEASharp, isClosed_range_noPropertyEASharpF,
    isWeaklyContractiveWithRel_noPropertyEASharp.isWeaklyContractiveRel,
    not_hasPropertyEA_noPropertyEASharp, not_exists_commonFixedPt_noPropertyEASharp⟩

end NoPropertyEASharp

end Papers.arxiv_2508_00839
