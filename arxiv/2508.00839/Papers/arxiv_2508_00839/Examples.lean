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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Supporting Examples for Relative Weak Contractions and Closed Subsets

This module formalizes the positive supporting examples from Section 3 of G. V. R. Babu and
A. G. Negash, *"A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying Property
(E. A)"*, `arXiv:2508.00839v1` (`AMEN__090818__Final_version.tex`, lines 385–504):

1. **Noncompatible supporting pair on `[1/2, 1]` (Example 3.4)**: `closedUnitHalfF`,
   `closedUnitHalfT`, `closedUnitHalfPhi`, and `closedUnitHalfSeq`, showing that weak
   compatibility, property (E.A), closedness of $f(X) = [2/3, 1]$, and relative weak
   contractivity yield the unique common fixed point $2/3$ even when $(f, T)$ is noncompatible,
   neither $T(X) \subseteq f(X)$ nor $f(X) \subseteq T(X)$ holds, and $\varphi$ is non-monotone.
2. **Closed-subset single-map weak contraction on `{0} ∪ [1/3, 1]` (Example 3.7)**:
   `disjointZeroIntervalK`, `disjointZeroIntervalT`, `disjointZeroIntervalExtT`, and
   `disjointZeroIntervalSeq`, verifying Corollary 3.6 with $\varphi(t) = t^2 / (1 + t)$ and
   unique fixed point $2/3$.

## Main declarations

- `closedUnitHalfF`, `closedUnitHalfT`, `closedUnitHalfPhi`, `closedUnitHalfSeq`,
  `hasPropertyEA_closedUnitHalf`, `weaklyCompatible_closedUnitHalf`,
  `isClosed_range_closedUnitHalfF`, `isWeakControl_closedUnitHalfPhi`,
  `isWeaklyContractiveWithRel_closedUnitHalf`, `isCommonFixedPt_closedUnitHalf_two_thirds`,
  `eq_two_thirds_of_isCommonFixedPt_closedUnitHalf`, `tendsto_dist_comm_closedUnitHalfSeq`,
  `not_tendsto_dist_comm_closedUnitHalfSeq_one_sixth`, `isNoncompatiblePair_closedUnitHalf`,
  `not_metricCompatible_closedUnitHalf`, `not_range_closedUnitHalfT_subset`,
  `not_range_closedUnitHalfF_subset`, `not_monotone_closedUnitHalfPhi`.
- `disjointZeroIntervalK`, `disjointZeroIntervalT`, `disjointZeroIntervalExtT`,
  `disjointZeroIntervalSeq`, `isClosed_disjointZeroIntervalK`,
  `nonempty_disjointZeroIntervalK`, `isWeaklyContractiveWith_disjointZeroIntervalT`,
  `isWeaklyContractiveWith_disjointZeroIntervalExtT`, `tendsto_disjointZeroIntervalSubSeq`,
  `tendsto_disjointZeroIntervalT_seq`, `isFixedPt_disjointZeroIntervalT_two_thirds`,
  `eq_two_thirds_of_isFixedPt_disjointZeroIntervalT`.

## Source correspondence

- `arXiv:2508.00839v1`, Section 3 (`AMEN__090818__Final_version.tex`):
  - Example 3.4 (lines 388–426): `closedUnitHalfF`, `closedUnitHalfT`, `closedUnitHalfPhi`,
    `closedUnitHalfSeq`, and their associated properties.
  - Example 3.7 (lines 486–503): `disjointZeroIntervalK`, `disjointZeroIntervalT`,
    `disjointZeroIntervalExtT`, `disjointZeroIntervalSeq`, and unique fixed point $2/3$.

## Formalization Notes

- In Example 3.4 (line 422), the paper states $\lim_{n\to\infty} d(fTx_n, Tfx_n) = 1/6 \neq 0$ for
  $x_n = 2/3 + 1/n$. In fact, $Tx_n = 2/3 - 1/(2n) < 2/3$ implies $f(Tx_n) = 1$, while
  $fx_n = x_n \ge 2/3$ implies $T(fx_n) = Tx_n = 2/3 - 1/(2n)$, so
  $d(fTx_n, Tfx_n) = 1/3 + 1/(2n) \to 1/3 \neq 0$. The limit is still nonzero, so the pair
  remains noncompatible (`tendsto_dist_comm_closedUnitHalfSeq`,
  `not_tendsto_dist_comm_closedUnitHalfSeq_one_sixth`).
-/

@[expose] public section

namespace Papers.arxiv_2508_00839

open Filter Metric

/-! ### 1. Supporting Noncompatible Pair on `[1/2, 1]` -/

section ClosedUnitHalf

private lemma half_le_sub_three_halves_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    t / 2 ≤ t - (3 / 2 : ℝ) * t ^ 2 := by
  have hfac : 0 ≤ t * (1 - 3 * t) := mul_nonneg ht0 (by linarith)
  linarith

private lemma tendsto_two_thirds_add_inv_nat_add_four :
    Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) + 1 / (n + 4 : ℝ)) atTop (nhds (2 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 4 : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)
  have hinv' : Tendsto (fun n : ℕ ↦ 1 / (n + 4 : ℝ)) atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using hinv
  simpa using tendsto_const_nhds.add hinv'

/-- The self-map $f : [1/2, 1] \to [1/2, 1]$ given by $f(x) = 1$ for $x < 2/3$ and $f(x) = x$
for $x \ge 2/3$. -/
noncomputable def closedUnitHalfF (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if (x : ℝ) < 2 / 3 then ⟨1, by norm_num⟩ else x

lemma closedUnitHalfF_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    closedUnitHalfF x = if (x : ℝ) < 2 / 3 then ⟨1, by norm_num⟩ else x := rfl

@[simp, grind =]
theorem closedUnitHalfF_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    closedUnitHalfF x = if (x : ℝ) < 2 / 3 then ⟨1, by norm_num⟩ else x := rfl

/-- The self-map $T : [1/2, 1] \to [1/2, 1]$ given by $T(x) = 1/2$ for $x < 2/3$ and
$T(x) = 1 - x/2$ for $x \ge 2/3$. -/
noncomputable def closedUnitHalfT (x : Set.Icc (1 / 2 : ℝ) 1) : Set.Icc (1 / 2 : ℝ) 1 :=
  if h : (x : ℝ) < 2 / 3 then ⟨1 / 2, by norm_num⟩
  else ⟨1 - (x : ℝ) / 2, by
    have _hge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt h
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    constructor <;> linarith⟩

lemma closedUnitHalfT_def (x : Set.Icc (1 / 2 : ℝ) 1) :
    closedUnitHalfT x =
      if h : (x : ℝ) < 2 / 3 then ⟨1 / 2, by norm_num⟩
      else ⟨1 - (x : ℝ) / 2, by
        have _hge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt h
        have hx1 : (x : ℝ) ≤ 1 := x.2.2
        constructor <;> linarith⟩ := rfl

@[simp, grind =]
theorem closedUnitHalfT_apply (x : Set.Icc (1 / 2 : ℝ) 1) :
    (closedUnitHalfT x : ℝ) = if (x : ℝ) < 2 / 3 then 1 / 2 else 1 - (x : ℝ) / 2 := by
  by_cases h : (x : ℝ) < 2 / 3
  · simp [closedUnitHalfT_def, h]
  · simp [closedUnitHalfT_def, h]

/-- Non-monotone weak control function $\varphi(t) = \frac{3}{2} t^2$ for $t \le 2/3$ and
$\varphi(t) = \frac{10}{9(1 + t)}$ for $t > 2/3$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def closedUnitHalfPhi (t : NNReal) : NNReal :=
  if t ≤ 2 / 3 then (3 / 2 : NNReal) * t ^ 2 else 10 / (9 * (1 + t))

lemma closedUnitHalfPhi_def (t : NNReal) :
    closedUnitHalfPhi t =
      if t ≤ 2 / 3 then (3 / 2 : NNReal) * t ^ 2 else 10 / (9 * (1 + t)) := rfl

@[simp, grind =]
theorem closedUnitHalfPhi_apply (t : NNReal) :
    closedUnitHalfPhi t =
      if t ≤ 2 / 3 then (3 / 2 : NNReal) * t ^ 2 else 10 / (9 * (1 + t)) := rfl

/-- Witness sequence $x_n = 2/3 + 1/(n + 4)$ in $[1/2, 1]$ for property (E.A) and
noncompatibility. -/
noncomputable def closedUnitHalfSeq (n : ℕ) : Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨2 / 3 + 1 / (n + 4 : ℝ), by
    have hpos : (0 : ℝ) < (n + 4 : ℝ) := by positivity
    have hle : (1 : ℝ) / (n + 4 : ℝ) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (n + 4 : ℝ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) h4
    have hgt : (0 : ℝ) < 1 / (n + 4 : ℝ) := one_div_pos.mpr hpos
    constructor <;> linarith⟩

lemma closedUnitHalfSeq_def (n : ℕ) :
    (closedUnitHalfSeq n : ℝ) = 2 / 3 + 1 / (n + 4 : ℝ) := rfl

@[simp, grind =]
theorem closedUnitHalfSeq_apply (n : ℕ) :
    (closedUnitHalfSeq n : ℝ) = 2 / 3 + 1 / (n + 4 : ℝ) := rfl

/-- Every term of `closedUnitHalfSeq` satisfies $2/3 < x_n$. -/
theorem two_thirds_lt_closedUnitHalfSeq (n : ℕ) :
    (2 / 3 : ℝ) < (closedUnitHalfSeq n : ℝ) := by
  have hpos : (0 : ℝ) < 1 / (n + 4 : ℝ) := by
    have hden : (0 : ℝ) < (n + 4 : ℝ) := by positivity
    positivity
  rw [closedUnitHalfSeq_apply]
  linarith

/-- Along `closedUnitHalfSeq`, the values $f(x_n)$ converge to $2/3$ in $[1/2, 1]$. -/
theorem tendsto_closedUnitHalfF_seq :
    Tendsto (fun n ↦ closedUnitHalfF (closedUnitHalfSeq n)) atTop
      (nhds ⟨2 / 3, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  have heq : (fun n : ℕ ↦ (closedUnitHalfF (closedUnitHalfSeq n) : ℝ)) =
      fun n : ℕ ↦ (2 / 3 : ℝ) + 1 / (n + 4 : ℝ) := by
    ext n
    have hnot : ¬ (closedUnitHalfSeq n : ℝ) < 2 / 3 :=
      not_lt_of_gt (two_thirds_lt_closedUnitHalfSeq n)
    rw [closedUnitHalfF_apply, closedUnitHalfSeq_apply]
    split_ifs with h
    · exact absurd h hnot
    · rfl
  rw [heq]
  exact tendsto_two_thirds_add_inv_nat_add_four

/-- Along `closedUnitHalfSeq`, the values $T(x_n)$ converge to $2/3$ in $[1/2, 1]$. -/
theorem tendsto_closedUnitHalfT_seq :
    Tendsto (fun n ↦ closedUnitHalfT (closedUnitHalfSeq n)) atTop
      (nhds ⟨2 / 3, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  have heq : (fun n : ℕ ↦ (closedUnitHalfT (closedUnitHalfSeq n) : ℝ)) =
      fun n : ℕ ↦ 1 - ((2 / 3 : ℝ) + 1 / (n + 4 : ℝ)) / 2 := by
    ext n
    have hnot : ¬ (closedUnitHalfSeq n : ℝ) < 2 / 3 :=
      not_lt_of_gt (two_thirds_lt_closedUnitHalfSeq n)
    rw [closedUnitHalfT_apply, closedUnitHalfSeq_apply]
    split_ifs with h
    · exact absurd h hnot
    · rfl
  rw [heq]
  have hlim : Tendsto (fun n : ℕ ↦ 1 - ((2 / 3 : ℝ) + 1 / (n + 4 : ℝ)) / 2) atTop
      (nhds (1 - (2 / 3 : ℝ) / 2)) :=
    tendsto_const_nhds.sub (tendsto_two_thirds_add_inv_nat_add_four.div_const 2)
  have hval : (1 - (2 / 3 : ℝ) / 2) = 2 / 3 := by norm_num
  rwa [hval] at hlim

/-- The pair `(closedUnitHalfF, closedUnitHalfT)` satisfies property (E.A) on $[1/2, 1]$. -/
theorem hasPropertyEA_closedUnitHalf :
    Topology.HasPropertyEA closedUnitHalfF closedUnitHalfT :=
  Topology.hasPropertyEA_iff.mpr
    ⟨closedUnitHalfSeq, ⟨2 / 3, by norm_num⟩,
      tendsto_closedUnitHalfF_seq, tendsto_closedUnitHalfT_seq⟩

/-- The pair `(closedUnitHalfF, closedUnitHalfT)` is weakly compatible on $[1/2, 1]$. -/
theorem weaklyCompatible_closedUnitHalf :
    Function.WeaklyCompatible closedUnitHalfF closedUnitHalfT := by
  rw [Function.weaklyCompatible_iff]
  intro x hcoinc
  have hval := congrArg Subtype.val hcoinc
  by_cases hx : (x : ℝ) < 2 / 3
  · simp [closedUnitHalfF_apply, closedUnitHalfT_apply, hx] at hval
  · simp only [closedUnitHalfF_apply, closedUnitHalfT_apply, hx, ↓reduceIte] at hval
    have hx_eq : (x : ℝ) = 2 / 3 := by linarith
    have hx_sub : x = ⟨2 / 3, by norm_num⟩ := Subtype.ext hx_eq
    subst hx_sub
    ext
    simp only [closedUnitHalfT_apply, closedUnitHalfF_apply]
    norm_num

/-- The range of `closedUnitHalfF` in $\mathbb{R}$ is $[2/3, 1]$. -/
theorem image_coe_range_closedUnitHalfF :
    Subtype.val '' Set.range closedUnitHalfF = Set.Icc (2 / 3 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    by_cases hx : (x : ℝ) < 2 / 3
    · simp [closedUnitHalfF_apply, hx]
      norm_num
    · simp only [closedUnitHalfF_apply, hx, ↓reduceIte]
      exact ⟨le_of_not_gt hx, x.2.2⟩
  · rintro ⟨hy0, hy1⟩
    have hy_mem : y ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hy1⟩
    refine ⟨closedUnitHalfF ⟨y, hy_mem⟩, ⟨⟨y, hy_mem⟩, rfl⟩, ?_⟩
    have hnot : ¬ y < 2 / 3 := not_lt_of_ge hy0
    simp [closedUnitHalfF_apply, hnot]

/-- The range of `closedUnitHalfF` is a closed subset of $[1/2, 1]$. -/
theorem isClosed_range_closedUnitHalfF : IsClosed (Set.range closedUnitHalfF) := by
  have heq : Set.range closedUnitHalfF = Subtype.val ⁻¹' Set.Icc (2 / 3 : ℝ) 1 := by
    rw [← image_coe_range_closedUnitHalfF]
    exact (Set.preimage_image_eq _ Subtype.coe_injective).symm
  rw [heq]
  exact isClosed_Icc.preimage continuous_subtype_val

/-- The piecewise control function `closedUnitHalfPhi` is a weak control function. -/
theorem isWeakControl_closedUnitHalfPhi : IsWeakControl closedUnitHalfPhi := by
  rw [isWeakControl_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hleft : Continuous (fun t : NNReal ↦ (3 / 2 : NNReal) * t ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    have hright : Continuous (fun t : NNReal ↦ (10 : NNReal) / (9 * (1 + t))) :=
      continuous_const.div (continuous_const.mul (continuous_const.add continuous_id)) fun t ↦ by
        positivity
    have hmatch : (3 / 2 : NNReal) * (2 / 3 : NNReal) ^ 2 = 10 / (9 * (1 + (2 / 3 : NNReal))) := by
      ext
      norm_num
    have heq : closedUnitHalfPhi =
        fun t ↦ if t ≤ 2 / 3 then (3 / 2 : NNReal) * t ^ 2 else 10 / (9 * (1 + t)) :=
      funext closedUnitHalfPhi_apply
    rw [heq]
    exact Continuous.if_le hleft hright continuous_id continuous_const fun _ ht ↦ by
      rw [ht, hmatch]
  · simp [closedUnitHalfPhi_apply]
  · intro t ht
    by_cases hle : t ≤ 2 / 3
    · simp only [closedUnitHalfPhi_apply, hle, ↓reduceIte]
      positivity
    · simp only [closedUnitHalfPhi_apply, hle, ↓reduceIte]
      positivity

/-- The map `closedUnitHalfT` is weakly contractive relative to `closedUnitHalfF` with control
`closedUnitHalfPhi`. -/
theorem isWeaklyContractiveWithRel_closedUnitHalf :
    IsWeaklyContractiveWithRel closedUnitHalfPhi closedUnitHalfT closedUnitHalfF := by
  rw [isWeaklyContractiveWithRel_iff]
  refine ⟨isWeakControl_closedUnitHalfPhi, fun x y ↦ ?_⟩
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hy1 : (y : ℝ) ≤ 1 := y.2.2
  by_cases hx : (x : ℝ) < 2 / 3 <;> by_cases hy : (y : ℝ) < 2 / 3
  · have hTx : closedUnitHalfT x = closedUnitHalfT y := by
      ext; simp [closedUnitHalfT_apply, hx, hy]
    have hfx : closedUnitHalfF x = closedUnitHalfF y := by
      ext; simp [closedUnitHalfF_apply, hx, hy]
    rw [hTx, hfx, dist_self, dist_self, show nndist (closedUnitHalfF y) (closedUnitHalfF y) = 0 by
      simp]
    simp [closedUnitHalfPhi_apply]
  · have hy_ge : 2 / 3 ≤ (y : ℝ) := le_of_not_gt hy
    have ht_le : (1 : ℝ) - (y : ℝ) ≤ 1 / 3 := by linarith
    have ht0 : 0 ≤ (1 : ℝ) - (y : ℝ) := by linarith
    have hdist_f : dist (closedUnitHalfF x) (closedUnitHalfF y) = 1 - (y : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [closedUnitHalfF_apply, hx, hy, abs_of_nonneg ht0]
    have hdist_T : dist (closedUnitHalfT x) (closedUnitHalfT y) = (1 - (y : ℝ)) / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [closedUnitHalfT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 / 2 : ℝ) - (1 - (y : ℝ) / 2) = -((1 - (y : ℝ)) / 2) := by ring
      rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
    have hnndist_le : nndist (closedUnitHalfF x) (closedUnitHalfF y) ≤ 2 / 3 := by
      rw [← NNReal.coe_le_coe, coe_nndist, hdist_f]
      norm_num
      linarith
    have hphi : (closedUnitHalfPhi (nndist (closedUnitHalfF x) (closedUnitHalfF y)) : ℝ) =
        (3 / 2 : ℝ) * (1 - (y : ℝ)) ^ 2 := by
      rw [closedUnitHalfPhi_apply]
      split_ifs
      push_cast
      rw [hdist_f]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq ht0 ht_le
  · have hx_ge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt hx
    have ht_le : (1 : ℝ) - (x : ℝ) ≤ 1 / 3 := by linarith
    have ht0 : 0 ≤ (1 : ℝ) - (x : ℝ) := by linarith
    have hdist_f : dist (closedUnitHalfF x) (closedUnitHalfF y) = 1 - (x : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [closedUnitHalfF_apply, hx, hy, ↓reduceIte]
      rw [abs_sub_comm, abs_of_nonneg ht0]
    have hdist_T : dist (closedUnitHalfT x) (closedUnitHalfT y) = (1 - (x : ℝ)) / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [closedUnitHalfT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 - (x : ℝ) / 2) - (1 / 2 : ℝ) = (1 - (x : ℝ)) / 2 := by ring
      rw [hdiff, abs_of_nonneg (by linarith)]
    have hnndist_le : nndist (closedUnitHalfF x) (closedUnitHalfF y) ≤ 2 / 3 := by
      rw [← NNReal.coe_le_coe, coe_nndist, hdist_f]
      norm_num
      linarith
    have hphi : (closedUnitHalfPhi (nndist (closedUnitHalfF x) (closedUnitHalfF y)) : ℝ) =
        (3 / 2 : ℝ) * (1 - (x : ℝ)) ^ 2 := by
      rw [closedUnitHalfPhi_apply]
      split_ifs
      push_cast
      rw [hdist_f]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq ht0 ht_le
  · have hx_ge : 2 / 3 ≤ (x : ℝ) := le_of_not_gt hx
    have hy_ge : 2 / 3 ≤ (y : ℝ) := le_of_not_gt hy
    have hdist_f : dist (closedUnitHalfF x) (closedUnitHalfF y) = |(x : ℝ) - (y : ℝ)| := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [closedUnitHalfF_apply, hx, hy]
    have hdist_T : dist (closedUnitHalfT x) (closedUnitHalfT y) = |(x : ℝ) - (y : ℝ)| / 2 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [closedUnitHalfT_apply, hx, hy, ↓reduceIte]
      have hdiff : (1 - (x : ℝ) / 2) - (1 - (y : ℝ) / 2) = -(((x : ℝ) - (y : ℝ)) / 2) := by ring
      rw [hdiff, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle_third : |(x : ℝ) - (y : ℝ)| ≤ 1 / 3 := by
      rw [abs_le]
      constructor <;> linarith
    have hnndist_le : nndist (closedUnitHalfF x) (closedUnitHalfF y) ≤ 2 / 3 := by
      rw [← NNReal.coe_le_coe, coe_nndist, hdist_f]
      norm_num
      linarith
    have hphi : (closedUnitHalfPhi (nndist (closedUnitHalfF x) (closedUnitHalfF y)) : ℝ) =
        (3 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| ^ 2 := by
      rw [closedUnitHalfPhi_apply]
      split_ifs
      push_cast
      rw [hdist_f, sq_abs]
    rw [hdist_T, hdist_f, hphi]
    exact half_le_sub_three_halves_sq (abs_nonneg _) hle_third

/-- The point $2/3 \in [1/2, 1]$ is a common fixed point of `closedUnitHalfF` and
`closedUnitHalfT`. -/
theorem isCommonFixedPt_closedUnitHalf_two_thirds :
    Function.IsCommonFixedPt closedUnitHalfF closedUnitHalfT ⟨2 / 3, by norm_num⟩ := by
  rw [Function.isCommonFixedPt_iff]
  constructor <;> ext <;> simp [closedUnitHalfF_apply, closedUnitHalfT_apply]; norm_num

/-- The point $2/3$ is the unique common fixed point of `closedUnitHalfF` and
`closedUnitHalfT`. -/
theorem eq_two_thirds_of_isCommonFixedPt_closedUnitHalf {z : Set.Icc (1 / 2 : ℝ) 1}
    (hz : Function.IsCommonFixedPt closedUnitHalfF closedUnitHalfT z) :
    z = ⟨2 / 3, by norm_num⟩ :=
  isWeaklyContractiveWithRel_closedUnitHalf.isWeaklyContractiveRel.eq_of_isCommonFixedPt
    hz isCommonFixedPt_closedUnitHalf_two_thirds

/-- Along `closedUnitHalfSeq`, $d(f(T(x_n)), T(f(x_n))) \to 1/3$. -/
theorem tendsto_dist_comm_closedUnitHalfSeq :
    Tendsto
      (fun n ↦ dist (closedUnitHalfF (closedUnitHalfT (closedUnitHalfSeq n)))
        (closedUnitHalfT (closedUnitHalfF (closedUnitHalfSeq n))))
      atTop (nhds (1 / 3)) := by
  have heq :
      (fun n : ℕ ↦ dist (closedUnitHalfF (closedUnitHalfT (closedUnitHalfSeq n)))
        (closedUnitHalfT (closedUnitHalfF (closedUnitHalfSeq n)))) =
      fun n : ℕ ↦ 1 / 3 + 1 / (2 * (n + 4 : ℝ)) := by
    ext n
    have hgt : 2 / 3 < (closedUnitHalfSeq n : ℝ) := two_thirds_lt_closedUnitHalfSeq n
    have hnot : ¬ (closedUnitHalfSeq n : ℝ) < 2 / 3 := not_lt_of_gt hgt
    have hf_eq : closedUnitHalfF (closedUnitHalfSeq n) = closedUnitHalfSeq n := by
      rw [closedUnitHalfF_apply]
      split_ifs
      rfl
    have hT_lt : (closedUnitHalfT (closedUnitHalfSeq n) : ℝ) < 2 / 3 := by
      rw [closedUnitHalfT_apply, closedUnitHalfSeq_apply]
      split_ifs
      · norm_num
      · have hpos : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
        linarith
    have hfT : (closedUnitHalfF (closedUnitHalfT (closedUnitHalfSeq n)) : ℝ) = 1 := by
      rw [closedUnitHalfF_apply]
      split_ifs
      rfl
    have hTf : (closedUnitHalfT (closedUnitHalfF (closedUnitHalfSeq n)) : ℝ) =
        2 / 3 - 1 / (2 * (n + 4 : ℝ)) := by
      rw [hf_eq, closedUnitHalfT_apply, closedUnitHalfSeq_apply]
      split_ifs
      · exfalso
        have hpos : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
        linarith
      · have hden : (n : ℝ) + 4 ≠ 0 := by positivity
        field_simp [hden]
        ring
    rw [Subtype.dist_eq, Real.dist_eq, hfT, hTf]
    have hpos : (0 : ℝ) < 1 / (2 * (n + 4 : ℝ)) := by positivity
    have hdiff : (1 : ℝ) - (2 / 3 - 1 / (2 * (n + 4 : ℝ))) = 1 / 3 + 1 / (2 * (n + 4 : ℝ)) := by
      ring
    rw [hdiff, abs_of_pos (by linarith)]
  rw [heq]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n + 4 : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n + 4 : ℕ) : ℝ)) / 2) atTop (nhds (0 / 2)) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 4)).div_const 2
    convert h0 using 1
    · ext n
      have hden : (n : ℝ) + 4 ≠ 0 := by positivity
      push_cast
      field_simp [hden]
    · norm_num
  simpa using tendsto_const_nhds.add hinv

/-- Along `closedUnitHalfSeq`, $d(f(T(x_n)), T(f(x_n)))$ does not converge to $1/6$. -/
theorem not_tendsto_dist_comm_closedUnitHalfSeq_one_sixth :
    ¬ Tendsto
      (fun n ↦ dist (closedUnitHalfF (closedUnitHalfT (closedUnitHalfSeq n)))
        (closedUnitHalfT (closedUnitHalfF (closedUnitHalfSeq n))))
      atTop (nhds (1 / 6)) := by
  intro h
  have heq : (1 / 3 : ℝ) = 1 / 6 :=
    tendsto_nhds_unique tendsto_dist_comm_closedUnitHalfSeq h
  norm_num at heq

/-- The pair `(closedUnitHalfF, closedUnitHalfT)` is noncompatible on $[1/2, 1]$. -/
theorem isNoncompatiblePair_closedUnitHalf :
    IsNoncompatiblePair closedUnitHalfF closedUnitHalfT := by
  rw [isNoncompatiblePair_iff]
  refine ⟨closedUnitHalfSeq, ⟨2 / 3, by norm_num⟩,
    tendsto_closedUnitHalfF_seq, tendsto_closedUnitHalfT_seq, ?_⟩
  intro hzero
  have heq : (1 / 3 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_dist_comm_closedUnitHalfSeq hzero
  norm_num at heq

/-- The pair `(closedUnitHalfF, closedUnitHalfT)` is not Jungck compatible on $[1/2, 1]$. -/
theorem not_metricCompatible_closedUnitHalf :
    ¬ Function.MetricCompatible closedUnitHalfF closedUnitHalfT :=
  isNoncompatiblePair_iff_not_metricCompatible.mp isNoncompatiblePair_closedUnitHalf

/-- The range of `closedUnitHalfT` is not contained in the range of `closedUnitHalfF`. -/
theorem not_range_closedUnitHalfT_subset :
    ¬ (Set.range closedUnitHalfT ⊆ Set.range closedUnitHalfF) := by
  intro hsub
  have hmem : closedUnitHalfT ⟨1 / 2, by norm_num⟩ ∈ Set.range closedUnitHalfF :=
    hsub ⟨⟨1 / 2, by norm_num⟩, rfl⟩
  have hval : (closedUnitHalfT ⟨1 / 2, by norm_num⟩ : ℝ) ∈
      Subtype.val '' Set.range closedUnitHalfF := ⟨_, hmem, rfl⟩
  rw [image_coe_range_closedUnitHalfF] at hval
  simp [closedUnitHalfT_apply] at hval
  norm_num at hval

/-- The range of `closedUnitHalfF` is not contained in the range of `closedUnitHalfT`. -/
theorem not_range_closedUnitHalfF_subset :
    ¬ (Set.range closedUnitHalfF ⊆ Set.range closedUnitHalfT) := by
  intro hsub
  have hmem : closedUnitHalfF ⟨1 / 2, by norm_num⟩ ∈ Set.range closedUnitHalfT :=
    hsub ⟨⟨1 / 2, by norm_num⟩, rfl⟩
  obtain ⟨y, hy⟩ := hmem
  have hval := congrArg Subtype.val hy
  simp only [closedUnitHalfF_apply, show (1 / 2 : ℝ) < 2 / 3 by norm_num, ↓reduceIte,
    closedUnitHalfT_apply] at hval
  by_cases hy_lt : (y : ℝ) < 2 / 3
  · simp [hy_lt] at hval
  · simp only [hy_lt, ↓reduceIte] at hval
    have hy_ge : 2 / 3 ≤ (y : ℝ) := le_of_not_gt hy_lt
    linarith

/-- The control function `closedUnitHalfPhi` is not monotone on $\mathbb{R}_{\ge 0}$. -/
theorem not_monotone_closedUnitHalfPhi : ¬ Monotone closedUnitHalfPhi := by
  intro hmono
  have hle : closedUnitHalfPhi (2 / 3) ≤ closedUnitHalfPhi 1 :=
    hmono (by rw [← NNReal.coe_le_coe]; norm_num)
  have h1 : closedUnitHalfPhi (2 / 3) = 2 / 3 := by
    ext
    simp [closedUnitHalfPhi_apply]
    norm_num
  have h2 : closedUnitHalfPhi 1 = 5 / 9 := by
    have hnot : ¬ (1 : NNReal) ≤ 2 / 3 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    ext
    simp [closedUnitHalfPhi_apply, hnot]
    norm_num
  rw [h1, h2, ← NNReal.coe_le_coe] at hle
  norm_num at hle

end ClosedUnitHalf

/-! ### 2. Closed-Subset Single-Map Weak Contraction on `{0} ∪ [1/3, 1]` -/

section DisjointZeroInterval

private lemma disjointZeroIntervalK_mem_bound {x : NNReal}
    (hx : (1 / 3 : NNReal) ≤ x) (hx1 : x ≤ 1) :
    1 / 3 ≤ 1 / 3 + (1 / 2 : NNReal) * x ∧ 1 / 3 + (1 / 2 : NNReal) * x ≤ 1 := by
  have hx_coe : (1 / 3 : ℝ) ≤ (x : ℝ) := hx
  have hx1_coe : (x : ℝ) ≤ 1 := hx1
  constructor
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

/-- The closed subset $K = \{0\} \cup [1/3, 1] \subseteq \mathbb{R}_{\ge 0}$. -/
noncomputable def disjointZeroIntervalK : Set NNReal := {0} ∪ Set.Icc (1 / 3) 1

lemma disjointZeroIntervalK_def :
    disjointZeroIntervalK = ({0} ∪ Set.Icc (1 / 3) 1 : Set NNReal) := rfl

@[simp, grind =]
theorem mem_disjointZeroIntervalK {x : NNReal} :
    x ∈ disjointZeroIntervalK ↔ x = 0 ∨ (1 / 3 ≤ x ∧ x ≤ 1) := Iff.rfl

/-- The subset `disjointZeroIntervalK` is closed in $\mathbb{R}_{\ge 0}$. -/
theorem isClosed_disjointZeroIntervalK : IsClosed disjointZeroIntervalK := by
  rw [disjointZeroIntervalK_def]
  exact isClosed_singleton.union isClosed_Icc

/-- The subset `disjointZeroIntervalK` is nonempty. -/
theorem nonempty_disjointZeroIntervalK : disjointZeroIntervalK.Nonempty := ⟨0, Or.inl rfl⟩

/-- The self-map $T : K \to K$ defined by $T(0) = 1/3$ and $T(x) = 1/3 + x/2$ for
$x \in [1/3, 1]$. -/
noncomputable def disjointZeroIntervalT (x : disjointZeroIntervalK) : disjointZeroIntervalK :=
  if h0 : (x : NNReal) = 0 then ⟨1 / 3, Or.inr ⟨le_rfl, by rw [← NNReal.coe_le_coe]; norm_num⟩⟩
  else ⟨1 / 3 + (1 / 2 : NNReal) * x, by
    rcases mem_disjointZeroIntervalK.mp x.2 with hx0 | ⟨hx13, hx1⟩
    · exact absurd hx0 h0
    · exact Or.inr (disjointZeroIntervalK_mem_bound hx13 hx1)⟩

lemma disjointZeroIntervalT_def (x : disjointZeroIntervalK) :
    disjointZeroIntervalT x =
      if h0 : (x : NNReal) = 0 then ⟨1 / 3, Or.inr ⟨le_rfl, by rw [← NNReal.coe_le_coe]; norm_num⟩⟩
      else ⟨1 / 3 + (1 / 2 : NNReal) * x, by
        rcases mem_disjointZeroIntervalK.mp x.2 with hx0 | ⟨hx13, hx1⟩
        · exact absurd hx0 h0
        · exact Or.inr (disjointZeroIntervalK_mem_bound hx13 hx1)⟩ := rfl

@[simp, grind =]
theorem disjointZeroIntervalT_apply (x : disjointZeroIntervalK) :
    (disjointZeroIntervalT x : NNReal) =
      if (x : NNReal) = 0 then 1 / 3 else 1 / 3 + (1 / 2 : NNReal) * x := by
  by_cases h0 : (x : NNReal) = 0
  · simp [disjointZeroIntervalT_def, h0]
  · simp [disjointZeroIntervalT_def, h0]

/-- Ambient weak-contraction extension $T_{\mathrm{ext}}(x) = 1/3 + \frac{1}{2}\min(x, 1)$ on
$\mathbb{R}_{\ge 0}$, agreeing with `disjointZeroIntervalT` on `disjointZeroIntervalK`. -/
noncomputable def disjointZeroIntervalExtT (x : NNReal) : NNReal :=
  1 / 3 + (1 / 2 : NNReal) * min x 1

lemma disjointZeroIntervalExtT_def (x : NNReal) :
    disjointZeroIntervalExtT x = 1 / 3 + (1 / 2 : NNReal) * min x 1 := rfl

@[simp, grind =]
theorem disjointZeroIntervalExtT_apply (x : NNReal) :
    disjointZeroIntervalExtT x = 1 / 3 + (1 / 2 : NNReal) * min x 1 := rfl

/-- The subspace map `disjointZeroIntervalT` agrees with the ambient extension
`disjointZeroIntervalExtT` at every point of `disjointZeroIntervalK`. -/
theorem coe_disjointZeroIntervalT_eq_extT (x : disjointZeroIntervalK) :
    (disjointZeroIntervalT x : NNReal) = disjointZeroIntervalExtT x := by
  rcases mem_disjointZeroIntervalK.mp x.2 with hx0 | ⟨hx13, hx1⟩
  · simp [hx0]
  · have hne : (x : NNReal) ≠ 0 := by
      intro h0
      rw [h0, ← NNReal.coe_le_coe] at hx13
      norm_num at hx13
    simp [hne, min_eq_left hx1]

/-- Sequence $x_n = 2/3 + 1/(n + 4)$ in $\mathbb{R}_{\ge 0}$, lying in
`disjointZeroIntervalK`. -/
noncomputable def disjointZeroIntervalSeq (n : ℕ) : NNReal := 2 / 3 + 1 / (n + 4 : NNReal)

lemma disjointZeroIntervalSeq_def (n : ℕ) :
    disjointZeroIntervalSeq n = 2 / 3 + 1 / (n + 4 : NNReal) := rfl

@[simp, grind =]
theorem disjointZeroIntervalSeq_apply (n : ℕ) :
    disjointZeroIntervalSeq n = 2 / 3 + 1 / (n + 4 : NNReal) := rfl

/-- Every term of `disjointZeroIntervalSeq` lies in `disjointZeroIntervalK`. -/
theorem disjointZeroIntervalSeq_mem (n : ℕ) :
    disjointZeroIntervalSeq n ∈ disjointZeroIntervalK := by
  rw [mem_disjointZeroIntervalK]
  refine Or.inr ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe, disjointZeroIntervalSeq_apply]
    push_cast
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    linarith
  · rw [← NNReal.coe_le_coe, disjointZeroIntervalSeq_apply]
    push_cast
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith

/-- The ambient extension `disjointZeroIntervalExtT` is weakly contractive on $\mathbb{R}_{\ge 0}$
with rational control $\varphi(t) = t^2 / (1 + t)$. -/
theorem isWeaklyContractiveWith_disjointZeroIntervalExtT :
    IsWeaklyContractiveWith (fun t : NNReal ↦ t ^ 2 / (1 + t)) disjointZeroIntervalExtT := by
  rw [isWeaklyContractiveWith_iff]
  refine ⟨isWeakControl_sq_div_one_add, fun x y ↦ ?_⟩
  have hmin_diff : |min (x : ℝ) 1 - min (y : ℝ) 1| ≤ min |(x : ℝ) - (y : ℝ)| 1 := by
    refine le_min ?_ ?_
    · rw [abs_sub_le_iff]
      constructor
      · have ha : min (x : ℝ) 1 ≤ (y : ℝ) + |(x : ℝ) - (y : ℝ)| := by
          linarith [min_le_left (x : ℝ) 1, le_abs_self ((x : ℝ) - (y : ℝ))]
        have hb : min (x : ℝ) 1 ≤ 1 + |(x : ℝ) - (y : ℝ)| := by
          linarith [min_le_right (x : ℝ) 1, abs_nonneg ((x : ℝ) - (y : ℝ))]
        have hmin :
            min (x : ℝ) 1 ≤ min ((y : ℝ) + |(x : ℝ) - (y : ℝ)|) (1 + |(x : ℝ) - (y : ℝ)|) :=
          le_min ha hb
        have heq_min : min ((y : ℝ) + |(x : ℝ) - (y : ℝ)|) (1 + |(x : ℝ) - (y : ℝ)|) =
            min (y : ℝ) 1 + |(x : ℝ) - (y : ℝ)| := min_add_add_right _ _ _
        linarith
      · have ha : min (y : ℝ) 1 ≤ (x : ℝ) + |(x : ℝ) - (y : ℝ)| := by
          linarith [min_le_left (y : ℝ) 1, neg_le_abs ((x : ℝ) - (y : ℝ))]
        have hb : min (y : ℝ) 1 ≤ 1 + |(x : ℝ) - (y : ℝ)| := by
          linarith [min_le_right (y : ℝ) 1, abs_nonneg ((x : ℝ) - (y : ℝ))]
        have hmin :
            min (y : ℝ) 1 ≤ min ((x : ℝ) + |(x : ℝ) - (y : ℝ)|) (1 + |(x : ℝ) - (y : ℝ)|) :=
          le_min ha hb
        have heq_min : min ((x : ℝ) + |(x : ℝ) - (y : ℝ)|) (1 + |(x : ℝ) - (y : ℝ)|) =
            min (x : ℝ) 1 + |(x : ℝ) - (y : ℝ)| := min_add_add_right _ _ _
        linarith
    · have hx0 : 0 ≤ min (x : ℝ) 1 := le_min (NNReal.coe_nonneg x) zero_le_one
      have hy0 : 0 ≤ min (y : ℝ) 1 := le_min (NNReal.coe_nonneg y) zero_le_one
      have hx1 : min (x : ℝ) 1 ≤ 1 := min_le_right _ _
      have hy1 : min (y : ℝ) 1 ≤ 1 := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith
  have hdist_ext : dist (disjointZeroIntervalExtT x) (disjointZeroIntervalExtT y) =
      (1 / 2 : ℝ) * |min (x : ℝ) 1 - min (y : ℝ) 1| := by
    rw [NNReal.dist_eq]
    simp only [disjointZeroIntervalExtT_apply, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, NNReal.coe_mul, NNReal.coe_min]
    have hdiff : (1 / 3 + (1 / 2 : ℝ) * min (x : ℝ) 1) - (1 / 3 + (1 / 2 : ℝ) * min (y : ℝ) 1) =
        (1 / 2 : ℝ) * (min (x : ℝ) 1 - min (y : ℝ) 1) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  set t : ℝ := dist x y
  have ht0 : 0 ≤ t := dist_nonneg
  have ht_eq : |(x : ℝ) - (y : ℝ)| = t := (NNReal.dist_eq x y).symm
  have h1t : 0 < 1 + t := by linarith
  have hhalf_min : (1 / 2 : ℝ) * min t 1 ≤ t / (1 + t) := by
    by_cases ht1 : t ≤ 1
    · rw [min_eq_left ht1, le_div_iff₀ h1t]
      nlinarith
    · have h1t_le : 1 ≤ t := le_of_not_ge ht1
      rw [min_eq_right h1t_le, le_div_iff₀ h1t]
      linarith
  have hsub_eq :
      t - (((fun t : NNReal ↦ t ^ 2 / (1 + t)) (nndist x y) : NNReal) : ℝ) = t / (1 + t) := by
    change t - ((nndist x y ^ 2 / (1 + nndist x y) : NNReal) : ℝ) = t / (1 + t)
    push_cast
    change t - t ^ 2 / (1 + t) = t / (1 + t)
    field_simp [h1t.ne']
    ring
  rw [hsub_eq, hdist_ext]
  rw [ht_eq] at hmin_diff
  exact le_trans (mul_le_mul_of_nonneg_left hmin_diff (by norm_num)) hhalf_min

/-- The restricted map `disjointZeroIntervalT` is weakly contractive on `disjointZeroIntervalK`
with rational control $\varphi(t) = t^2 / (1 + t)$. -/
theorem isWeaklyContractiveWith_disjointZeroIntervalT :
    IsWeaklyContractiveWith (fun t : NNReal ↦ t ^ 2 / (1 + t)) disjointZeroIntervalT := by
  rw [isWeaklyContractiveWith_iff]
  refine ⟨isWeakControl_sq_div_one_add, fun x y ↦ ?_⟩
  have h := isWeaklyContractiveWith_disjointZeroIntervalExtT.2 x y
  rw [Subtype.dist_eq, coe_disjointZeroIntervalT_eq_extT, coe_disjointZeroIntervalT_eq_extT]
  exact h

/-- The sequence `disjointZeroIntervalSeq` converges to $2/3$ in $\mathbb{R}_{\ge 0}$. -/
theorem tendsto_disjointZeroIntervalSeq :
    Tendsto disjointZeroIntervalSeq atTop (nhds (2 / 3)) := by
  rw [← NNReal.tendsto_coe]
  have heq : (fun n : ℕ ↦ (disjointZeroIntervalSeq n : ℝ)) =
      fun n : ℕ ↦ (2 / 3 : ℝ) + 1 / (n + 4 : ℝ) := by
    ext n; simp
  rw [heq]
  exact tendsto_two_thirds_add_inv_nat_add_four

/-- Along `disjointZeroIntervalSeq`, `disjointZeroIntervalExtT` converges to $2/3$. -/
theorem tendsto_disjointZeroIntervalExtT_seq :
    Tendsto (fun n ↦ disjointZeroIntervalExtT (disjointZeroIntervalSeq n))
      atTop (nhds (2 / 3)) := by
  have hcont : Continuous disjointZeroIntervalExtT :=
    isWeaklyContractiveWith_disjointZeroIntervalExtT.continuous
  have hfix : disjointZeroIntervalExtT (2 / 3) = 2 / 3 := by
    ext
    simp [disjointZeroIntervalExtT_apply]
    norm_num
  rw [← hfix]
  exact (hcont.tendsto (2 / 3)).comp tendsto_disjointZeroIntervalSeq

/-- The embedded sequence `disjointZeroIntervalSeq` in `disjointZeroIntervalK` converges to
$2/3 \in K$. -/
theorem tendsto_disjointZeroIntervalSubSeq :
    Tendsto (fun n ↦ (⟨disjointZeroIntervalSeq n, disjointZeroIntervalSeq_mem n⟩ :
      disjointZeroIntervalK)) atTop
      (nhds ⟨2 / 3, Or.inr ⟨by rw [← NNReal.coe_le_coe]; norm_num,
        by rw [← NNReal.coe_le_coe]; norm_num⟩⟩) := by
  rw [tendsto_subtype_rng]
  exact tendsto_disjointZeroIntervalSeq

/-- Along `disjointZeroIntervalSeq`, `disjointZeroIntervalT` converges to $2/3 \in K$. -/
theorem tendsto_disjointZeroIntervalT_seq :
    Tendsto (fun n ↦ disjointZeroIntervalT
      ⟨disjointZeroIntervalSeq n, disjointZeroIntervalSeq_mem n⟩) atTop
      (nhds ⟨2 / 3, Or.inr ⟨by rw [← NNReal.coe_le_coe]; norm_num,
        by rw [← NNReal.coe_le_coe]; norm_num⟩⟩) := by
  rw [tendsto_subtype_rng]
  have heq :
      (fun n ↦ (disjointZeroIntervalT
        ⟨disjointZeroIntervalSeq n, disjointZeroIntervalSeq_mem n⟩ : NNReal)) =
      fun n ↦ disjointZeroIntervalExtT (disjointZeroIntervalSeq n) := by
    funext n
    exact coe_disjointZeroIntervalT_eq_extT
      ⟨disjointZeroIntervalSeq n, disjointZeroIntervalSeq_mem n⟩
  rw [heq]
  exact tendsto_disjointZeroIntervalExtT_seq

/-- The point $2/3$ is a fixed point of `disjointZeroIntervalExtT`. -/
theorem isFixedPt_disjointZeroIntervalExtT_two_thirds :
    Function.IsFixedPt disjointZeroIntervalExtT (2 / 3) := by
  change disjointZeroIntervalExtT (2 / 3) = 2 / 3
  ext
  simp [disjointZeroIntervalExtT_apply]
  norm_num

/-- The point $2/3$ is the unique fixed point of `disjointZeroIntervalExtT` in
$\mathbb{R}_{\ge 0}$. -/
theorem eq_two_thirds_of_isFixedPt_disjointZeroIntervalExtT {z : NNReal}
    (hz : Function.IsFixedPt disjointZeroIntervalExtT z) : z = 2 / 3 :=
  (isWeaklyContractiveWithRel_id_iff.mpr
    isWeaklyContractiveWith_disjointZeroIntervalExtT).isWeaklyContractiveRel.eq_of_isCommonFixedPt
    ⟨rfl, hz⟩ ⟨rfl, isFixedPt_disjointZeroIntervalExtT_two_thirds⟩

/-- The point $2/3 \in K$ is a fixed point of `disjointZeroIntervalT`. -/
theorem isFixedPt_disjointZeroIntervalT_two_thirds :
    Function.IsFixedPt disjointZeroIntervalT
      ⟨2 / 3, Or.inr ⟨by rw [← NNReal.coe_le_coe]; norm_num,
        by rw [← NNReal.coe_le_coe]; norm_num⟩⟩ := by
  change disjointZeroIntervalT _ = _
  ext
  rw [coe_disjointZeroIntervalT_eq_extT]
  exact congrArg Subtype.val isFixedPt_disjointZeroIntervalExtT_two_thirds.eq

/-- The point $2/3 \in K$ is the unique fixed point of `disjointZeroIntervalT`. -/
theorem eq_two_thirds_of_isFixedPt_disjointZeroIntervalT {z : disjointZeroIntervalK}
    (hz : Function.IsFixedPt disjointZeroIntervalT z) :
    z = ⟨2 / 3, Or.inr ⟨by rw [← NNReal.coe_le_coe]; norm_num,
      by rw [← NNReal.coe_le_coe]; norm_num⟩⟩ :=
  (isWeaklyContractiveWithRel_id_iff.mpr
    isWeaklyContractiveWith_disjointZeroIntervalT).isWeaklyContractiveRel.eq_of_isCommonFixedPt
    ⟨rfl, hz⟩ ⟨rfl, isFixedPt_disjointZeroIntervalT_two_thirds⟩

end DisjointZeroInterval

end Papers.arxiv_2508_00839
