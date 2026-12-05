module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.KneadingSeries

/-!
# Maximal-Root Dimension and Entropy Formulas and Substitution Bounds for Hole Subshifts

This module combines the Bowen--Barreira cylinder-separation / interval-filling theory from
`Papers.arxiv_2509_04227.CylinderSeparation` with the kneading generating-series equations from
`Papers.arxiv_2509_04227.KneadingSeries` to establish the explicit maximal-root formulas for
Hausdorff dimension and topological entropy, full-shift Moran--Hutchinson specializations, and
binary-substitution dimension bounds:

- **Maximal-root formulas on $W$ (`kneadingMaxRoot`, `kneadingEqualBaseMaxRoot`)**:
  characterization of positive critical exponents as greatest positive roots of
  $\pi_{q_0^t,q_1^t}(\mathbf{a}) = \pi_{q_0^t,q_1^t}(\mathbf{b})$, zero-entropy kneading criteria,
  $d_{q_0,q_1}(\mathbf{a},\mathbf{b}) = \min(1, s)$,
  $h(\Omega_{\mathbf{a},\mathbf{b}}) = \log \beta$, full-dimension / full-interval equivalence,
  zero-entropy vs. positive-entropy dichotomy on $W$, and countable-subshift corollaries.
- **Full shift and concrete witnesses**: $\Omega_{01^\infty,10^\infty} = \{0,1\}^\infty$,
  $h(\Omega_{01^\infty,10^\infty}) = \log 2$, Moran--Hutchinson root formulas in the overlapping
  and separated regimes, and concrete zero/positive dimension and entropy witnesses.
- **Substitution dimension bounds**: for any order-preserving binary substitution $\varphi$,
  $0 \le d_{q_0,q_1}(\varphi(\mathbf{a}),\varphi(\mathbf{b})) -
  d_{q_0,q_1}(\varphi(0^\infty),\varphi(1^\infty)) \le
  \dim_H \pi_{q_0,q_1}(\varphi(\Omega_{\mathbf{a},\mathbf{b}}))$, vanishing when
  $h(\Omega_{\mathbf{a},\mathbf{b}}) = 0$.

## Main declarations

* `isGreatest_root_of_weightedSubshiftDim_pos`,
  `isGreatest_root_of_exists_rpow_eq`,
  `holeEntropy_eq_zero_iff_forall_rpow_ne`,
  `holeEntropy_eq_zero_iff_forall_rpow_lt`.
* `kneadingMaxRoot`, `kneadingEqualBaseMaxRoot`,
  `holeDim_eq_min_one_maxRoot`,
  `holeDim_eq_zero_iff_holeEntropy_eq_zero`,
  `holeDim_eq_one_iff_image_eq_Icc`,
  `holeEntropy_eq_log_maxRoot`,
  `holeEntropy_and_holeDim_of_forall_lt`,
  `holeEntropy_and_holeDim_of_exists_eq`,
  `holeEntropy_eq_zero_of_countable_of_zero_one`.
* `holeShift_prependWord_0_oneSeq_1_zeroSeq`,
  `holeEntropy_prependWord_0_oneSeq_1_zeroSeq`,
  `holeDim_prependWord_0_oneSeq_1_zeroSeq_of_le`,
  `holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt`,
  `holeDim_zeroSeq_oneSeq`, `holeEntropy_zeroSeq_oneSeq`.
* `toReal_dimH_image_evalSeq_le_holeDim`,
  `holeDim_evalSeq_sub_nonneg`,
  `holeDim_evalSeq_sub_le`,
  `holeDim_evalSeq_eq_of_holeEntropy_eq_zero`.

## Source correspondence

* `uniquehd.tex`:
  - , , : `holeEntropy_and_holeDim_of_forall_lt`,
    `holeEntropy_and_holeDim_of_exists_eq`.
  - : `isGreatest_root_of_weightedSubshiftDim_pos`,
    `isGreatest_root_of_exists_rpow_eq`, `holeEntropy_eq_zero_iff_forall_rpow_ne`,
    `holeEntropy_eq_zero_iff_forall_rpow_lt`.
  - : `holeDim_eq_min_one_maxRoot`, `holeDim_eq_zero_iff_holeEntropy_eq_zero`,
    `holeDim_eq_one_iff_image_eq_Icc`.
  - : `holeEntropy_eq_log_maxRoot`.
  - : `holeDim_evalSeq_sub_nonneg`, `holeDim_evalSeq_sub_le`,
    `holeDim_evalSeq_eq_of_holeEntropy_eq_zero`.

## Formalization Notes

None (see `Papers.arxiv_2509_04227.KneadingSeries` regarding monotonicity of $\tilde{K}$ at
$s = 0$).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Maximal-root dimension & entropy formulas, full shift, and witnesses -/

/-- **Greatest-root characterization for positive `weightedSubshiftDim`**: when
`0 < s = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` and `(a, b) ∈ W`, `s` is the
greatest positive root of
`doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`. -/
theorem isGreatest_root_of_weightedSubshiftDim_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hs : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) :
    IsGreatest
      {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}
      (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) := by
  refine ⟨⟨hs, doubleBaseEval_rpow_eq_of_pos hq₀ hq₁ hW hs⟩, ?_⟩
  rintro t ⟨ht0, hteq⟩
  by_contra! hgt
  exact (doubleBaseEval_rpow_lt_of_gt hq₀ hq₁ hW (max_lt ht0 hgt)).ne hteq

/-- For `(a, b) ∈ W` and `1 < q₀, 1 < q₁`, `0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)`
if and only if
`∃ t : ℝ, 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`. -/
theorem weightedSubshiftDim_pos_iff_exists_rpow_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ↔
      ∃ t : ℝ, 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  refine ⟨fun hs ↦ ⟨weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b), hs,
    doubleBaseEval_rpow_eq_of_pos hq₀ hq₁ hW hs⟩, ?_⟩
  rintro ⟨t, ht0, hteq⟩
  have hs0 := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  rcases hs0.eq_or_lt with hs_eq | hs_pos
  · exfalso
    have hlt := doubleBaseEval_rpow_lt_of_gt hq₀ hq₁ hW (t := t)
      (by rw [← hs_eq, max_self]; exact ht0)
    exact hlt.ne hteq
  · exact hs_pos

/-- **Converse greatest-root characterization**: for `(a, b) ∈ W` and `1 < q₀, 1 < q₁`, if
`∃ t : ℝ, 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`, then
`0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` and it is the greatest positive root. -/
theorem isGreatest_root_of_exists_rpow_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hex : ∃ t : ℝ, 0 < t ∧
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b) :
    0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) ∧
      IsGreatest
        {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}
        (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)) := by
  have hs := (weightedSubshiftDim_pos_iff_exists_rpow_eq hq₀ hq₁ hW).mpr hex
  exact ⟨hs, isGreatest_root_of_weightedSubshiftDim_pos hq₀ hq₁ hW hs⟩

/-- **Zero-entropy kneading criterion (`≠` form)**: for `(a, b) ∈ W` and `1 < q₀, 1 < q₁`,
`holeEntropy a b = 0` iff `doubleBaseEval (q₀ ^ t) (q₁ ^ t) a ≠ doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`
for every real `t > 0`. -/
theorem holeEntropy_eq_zero_iff_forall_rpow_ne {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    holeEntropy a b = 0 ↔
      ∀ t : ℝ, 0 < t →
        doubleBaseEval (q₀ ^ t) (q₁ ^ t) a ≠ doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  have hs0 := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  rw [← weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a b,
    show (weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) = 0) ↔
      ¬ 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) from
      ⟨fun h ↦ by simp [h], fun h ↦ le_antisymm (not_lt.mp h) hs0⟩,
    weightedSubshiftDim_pos_iff_exists_rpow_eq hq₀ hq₁ hW]
  push Not
  rfl

/-- **Zero-entropy kneading criterion (`<` form)**: for `(a, b) ∈ W` and `1 < q₀, 1 < q₁`,
`holeEntropy a b = 0` iff `doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b`
for every real `t > 0`. -/
theorem holeEntropy_eq_zero_iff_forall_rpow_lt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    holeEntropy a b = 0 ↔
      ∀ t : ℝ, 0 < t →
        doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  refine ⟨fun h0 t ht0 ↦ ?_, fun hall ↦
    (holeEntropy_eq_zero_iff_forall_rpow_ne hq₀ hq₁ hW).mpr fun t ht0 ↦ (hall t ht0).ne⟩
  have hs_eq0 : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) = 0 :=
    (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a b).mpr h0
  exact doubleBaseEval_rpow_lt_of_gt hq₀ hq₁ hW (by rw [hs_eq0, max_self]; exact ht0)

/-- Maximal positive root $s > 0$ of $\pi_{q_0^s, q_1^s}(\mathbf{a}) =
\pi_{q_0^s, q_1^s}(\mathbf{b})$ if a positive root exists, and $0$ otherwise. -/
def kneadingMaxRoot (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) : ℝ :=
  sSup ({0} ∪ {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a =
    doubleBaseEval (q₀ ^ t) (q₁ ^ t) b})

/-- Definitional expansion of `kneadingMaxRoot`. -/
theorem kneadingMaxRoot_def (q₀ q₁ : ℝ) (a b : ℕ → Fin 2) :
    kneadingMaxRoot q₀ q₁ a b =
      sSup ({0} ∪ {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a =
        doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}) := rfl

/-- When no positive root exists, `kneadingMaxRoot q₀ q₁ a b = 0`. -/
theorem kneadingMaxRoot_eq_zero_of_forall_ne {q₀ q₁ : ℝ} {a b : ℕ → Fin 2}
    (h : ∀ t : ℝ, 0 < t →
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a ≠ doubleBaseEval (q₀ ^ t) (q₁ ^ t) b) :
    kneadingMaxRoot q₀ q₁ a b = 0 := by
  have hempty : {t : ℝ | 0 < t ∧
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t ⟨ht0, hteq⟩ ↦ h t ht0 hteq
  rw [kneadingMaxRoot_def, hempty, union_empty, csSup_singleton]

/-- On `admissiblePairs`, `kneadingMaxRoot q₀ q₁ a b` coincides identically with
`weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` for `1 < q₀, 1 < q₁`. -/
theorem kneadingMaxRoot_eq_weightedSubshiftDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    kneadingMaxRoot q₀ q₁ a b = weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) := by
  let s := weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)
  have hs0 : 0 ≤ s := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁)
    (holeShift a b)
  rcases hs0.eq_or_lt with hs_eq | hs_pos
  · change kneadingMaxRoot q₀ q₁ a b = s
    rw [← hs_eq]
    refine kneadingMaxRoot_eq_zero_of_forall_ne ?_
    exact (holeEntropy_eq_zero_iff_forall_rpow_ne hq₀ hq₁ hW).mp
      ((weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a b).mp hs_eq.symm)
  · have hgr := isGreatest_root_of_weightedSubshiftDim_pos hq₀ hq₁ hW hs_pos
    have hgr_union : IsGreatest ({0} ∪ {t : ℝ | 0 < t ∧
        doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}) s := by
      refine ⟨.inr hgr.1, ?_⟩
      rintro t (rfl | ht)
      · exact hs0
      · exact hgr.2 ht
    rw [kneadingMaxRoot_def, hgr_union.csSup_eq]

/-- **Maximal-root Hausdorff dimension formula on `W`**: for `(a, b) ∈ W` and `1 < q₀, 1 < q₁`,
`holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b)`. -/
theorem holeDim_eq_min_one_maxRoot {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b) := by
  rcases mem_admissiblePairs_iff.mp hW with ⟨ha0, hb0, _, _⟩
  rw [kneadingMaxRoot_eq_weightedSubshiftDim hq₀ hq₁ hW,
    holeDim_eq_min_one_weightedSubshiftDim hq₀ hq₁ ha0 hb0]

/-- **Zero-dimension / zero-entropy equivalence on `W`**: for `(a, b) ∈ W` and `1 < q₀, 1 < q₁`,
`holeDim q₀ q₁ a b = 0 ↔ holeEntropy a b = 0`. -/
theorem holeDim_eq_zero_iff_holeEntropy_eq_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    holeDim q₀ q₁ a b = 0 ↔ holeEntropy a b = 0 := by
  rcases mem_admissiblePairs_iff.mp hW with ⟨ha0, hb0, _, _⟩
  exact holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one hq₀ hq₁ ha0 hb0

/-- **Full-dimension / full-interval equivalence**: for `1 < q₀, 1 < q₁` and `a 0 = 0, b 0 = 1`,
`holeDim q₀ q₁ a b = 1` iff `doubleBaseEval q₀ q₁ '' holeShift a b = Icc 0 (1 / (q₁ - 1))`. -/
theorem holeDim_eq_one_iff_image_eq_Icc {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    holeDim q₀ q₁ a b = 1 ↔
      doubleBaseEval q₀ q₁ '' holeShift a b = Icc 0 (1 / (q₁ - 1)) := by
  refine ⟨fun hdim1 ↦ ?_, fun himg ↦ by
    rw [holeDim_def, himg, dimH_Icc_zero_inv_sub_one hq₁, ENNReal.toReal_one]⟩
  let a' := leftExt a b
  let b' := rightExt a b
  have hW' : (a', b') ∈ admissiblePairs := leftExt_rightExt_mem_admissiblePairs ha0 hb0
  rcases mem_admissiblePairs_iff.mp hW' with ⟨ha'0, hb'0, ha'_mem, hb'_mem⟩
  have hdim1' : holeDim q₀ q₁ a' b' = 1 := by
    rwa [holeDim_leftExt_rightExt]
  rw [← holeShift_leftExt_rightExt a b]
  refine image_doubleBaseEval_holeShift_eq_Icc hq₀ hq₁ ha'0 hb'0 ?_
  by_contra! hgap
  have hs1 : weightedSubshiftDim (baseInv q₀ q₁) (holeShift a' b') = 1 := by
    rw [← holeDim_eq_weightedSubshiftDim_of_max_lt_min hq₀ hq₁ hgap, hdim1']
  have heval_eq := doubleBaseEval_rpow_eq_of_pos hq₀ hq₁ hW' (by rw [hs1]; exact zero_lt_one)
  rw [hs1, Real.rpow_one, Real.rpow_one] at heval_eq
  have ha'_le : doubleBaseEval q₀ q₁ a' ≤ sSup (doubleBaseEval q₀ q₁ '' holeCyl a' b' [0]) :=
    (isGreatest_image_doubleBaseEval_holeCyl_zero hq₀ hq₁ a' b').2
      ⟨a', mem_holeCyl_singleton_iff.mpr ⟨ha'_mem, ha'0⟩, rfl⟩
  have hb'_ge : sInf (doubleBaseEval q₀ q₁ '' holeCyl a' b' [1]) ≤ doubleBaseEval q₀ q₁ b' :=
    (isLeast_image_doubleBaseEval_holeCyl_one hq₀ hq₁ a' b').2
      ⟨b', mem_holeCyl_singleton_iff.mpr ⟨hb'_mem, hb'0⟩, rfl⟩
  linarith

/-- Maximal equal-base root $\beta > 1$ of $\pi_{\beta,\beta}(\mathbf{a}) =
\pi_{\beta,\beta}(\mathbf{b})$ if such a root exists, and $1$ otherwise. -/
def kneadingEqualBaseMaxRoot (a b : ℕ → Fin 2) : ℝ :=
  sSup ({1} ∪ {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b})

/-- Definitional expansion of `kneadingEqualBaseMaxRoot`. -/
theorem kneadingEqualBaseMaxRoot_def (a b : ℕ → Fin 2) :
    kneadingEqualBaseMaxRoot a b =
      sSup ({1} ∪ {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b}) := rfl

private theorem weightedSubshiftDim_two_two_eq_div_log_two (a b : ℕ → Fin 2) :
    weightedSubshiftDim (baseInv 2 2) (holeShift a b) = holeEntropy a b / Real.log 2 := by
  have hbase : baseInv 2 2 = fun _ : Fin 2 ↦ (2⁻¹ : ℝ) := by
    ext i; fin_cases i <;> simp
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  symm
  refine (tendsto_log_weightedPrefixSum_holeShift_eq_zero_iff one_lt_two one_lt_two a b).mp ?_
  set s := holeEntropy a b / Real.log 2
  have hZ : ∀ n : ℕ, weightedPrefixSum (baseInv 2 2) (holeShift a b) s n =
      (2⁻¹ ^ s) ^ n * weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n := by
    intro n
    classical
    rw [hbase, weightedPrefixSum_def, weightedPrefixSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [wordWeight_const, List.length_ofFn, Real.rpow_zero, mul_one,
      ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have ht0 : Tendsto (fun n : ℕ ↦
      Real.log (weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n) / (n : ℝ))
      atTop (𝓝 (holeEntropy a b)) :=
    tendsto_log_weightedPrefixSum_div (fun _ ↦ by norm_num) (holeShift_nonempty a b)
      (mapsTo_shift_holeShift a b 1) 0
  have hshift := (tendsto_const_nhds (x := -s * Real.log 2)).add ht0
  have hzero : -s * Real.log 2 + holeEntropy a b = 0 := by
    dsimp [s]; field_simp; ring
  rw [hzero] at hshift
  refine hshift.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos1 : 0 < ((2⁻¹ : ℝ) ^ s) ^ n := pow_pos (Real.rpow_pos_of_pos (by norm_num) s) n
  have hpos2 : 0 < weightedPrefixSum (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) (holeShift a b) 0 n :=
    weightedPrefixSum_pos (fun _ ↦ by norm_num) (holeShift_nonempty a b) 0 n
  dsimp only
  rw [hZ n, Real.log_mul hpos1.ne' hpos2.ne', Real.log_pow, Real.log_rpow (by norm_num),
    Real.log_inv, add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn_ne]
  ring

/-- On `W`, `kneadingEqualBaseMaxRoot a b = Real.exp (holeEntropy a b)` (equivalently
`2 ^ weightedSubshiftDim (baseInv 2 2) (holeShift a b)`). -/
theorem kneadingEqualBaseMaxRoot_eq_exp_holeEntropy {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) :
    kneadingEqualBaseMaxRoot a b = Real.exp (holeEntropy a b) := by
  let s := weightedSubshiftDim (baseInv 2 2) (holeShift a b)
  have hs_eq : s = holeEntropy a b / Real.log 2 :=
    weightedSubshiftDim_two_two_eq_div_log_two a b
  have h2s : (2 : ℝ) ^ s = Real.exp (holeEntropy a b) := by
    rw [Real.rpow_def_of_pos zero_lt_two, hs_eq]
    congr 1
    field_simp [(Real.log_pos one_lt_two).ne']
  rw [← h2s]
  have hs0 : 0 ≤ s := weightedSubshiftDim_nonneg (baseInv_pos one_lt_two one_lt_two)
    (baseInv_lt_one one_lt_two one_lt_two) (holeShift a b)
  rcases hs0.eq_or_lt with hs_zero | hs_pos
  · have hempty : {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun β ⟨hβ1, hβeq⟩ ↦ ?_
      let t := Real.log β / Real.log 2
      have ht0 : 0 < t := div_pos (Real.log_pos hβ1) (Real.log_pos one_lt_two)
      have h2t : (2 : ℝ) ^ t = β := by
        rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * t = Real.log β by
          dsimp [t]; field_simp [(Real.log_pos one_lt_two).ne'],
          Real.exp_log (zero_lt_one.trans hβ1)]
      have hs_pos' := (weightedSubshiftDim_pos_iff_exists_rpow_eq one_lt_two one_lt_two hW).mpr
        ⟨t, ht0, by rwa [h2t]⟩
      linarith
    rw [kneadingEqualBaseMaxRoot_def, hempty, union_empty, csSup_singleton, ← hs_zero,
      Real.rpow_zero]
  · have hgr := isGreatest_root_of_weightedSubshiftDim_pos one_lt_two one_lt_two hW hs_pos
    have hgr_β : IsGreatest ({1} ∪ {β : ℝ | 1 < β ∧
        doubleBaseEval β β a = doubleBaseEval β β b}) ((2 : ℝ) ^ s) := by
      refine ⟨.inr ⟨Real.one_lt_rpow one_lt_two hs_pos, hgr.1.2⟩, ?_⟩
      rintro β (rfl | ⟨hβ1, hβeq⟩)
      · exact (Real.one_lt_rpow one_lt_two hs_pos).le
      · let t := Real.log β / Real.log 2
        have ht0 : 0 < t := div_pos (Real.log_pos hβ1) (Real.log_pos one_lt_two)
        have h2t : (2 : ℝ) ^ t = β := by
          rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * t = Real.log β by
            dsimp [t]; field_simp [(Real.log_pos one_lt_two).ne'],
            Real.exp_log (zero_lt_one.trans hβ1)]
        have hts : t ≤ s := hgr.2 ⟨ht0, by rwa [h2t]⟩
        rw [← h2t]
        exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le hts
    rw [kneadingEqualBaseMaxRoot_def, hgr_β.csSup_eq]

/-- **Maximal-root topological entropy formula on `W`**: for `(a, b) ∈ W`,
`holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b)`. -/
theorem holeEntropy_eq_log_maxRoot {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) :
    holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b) := by
  rw [kneadingEqualBaseMaxRoot_eq_exp_holeEntropy hW, Real.log_exp]

/-- **Main dimension and entropy theorem (zero-entropy regime)**: for `(a, b) ∈ W` and
`1 < q₀, 1 < q₁`, if `doubleBaseEval β β a < doubleBaseEval β β b` for every `β > 1`, then
`holeEntropy a b = 0` and `holeDim q₀ q₁ a b = 0`. -/
theorem holeEntropy_and_holeDim_of_forall_lt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hall : ∀ β : ℝ, 1 < β → doubleBaseEval β β a < doubleBaseEval β β b) :
    holeEntropy a b = 0 ∧ holeDim q₀ q₁ a b = 0 := by
  have hent : holeEntropy a b = 0 :=
    (holeEntropy_eq_zero_iff_forall_rpow_lt one_lt_two one_lt_two hW).mpr fun t ht0 ↦
      hall (2 ^ t) (Real.one_lt_rpow one_lt_two ht0)
  exact ⟨hent, (holeDim_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ hW).mpr hent⟩

/-- **Main dimension and entropy theorem (positive-entropy regime)**: for `(a, b) ∈ W` and
`1 < q₀, 1 < q₁`, if `∃ β : ℝ, 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b` (equivalently
`¬ ∀ β > 1, doubleBaseEval β β a < doubleBaseEval β β b`), then `0 < holeEntropy a b`,
`0 < holeDim q₀ q₁ a b`, `kneadingEqualBaseMaxRoot a b` is the greatest root `> 1` of
`π_{β,β}(a) = π_{β,β}(b)` with `holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b)`, and
`kneadingMaxRoot q₀ q₁ a b` is the greatest root `> 0` of
`π_{q₀^s,q₁^s}(a) = π_{q₀^s,q₁^s}(b)` with
`holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b)`. -/
theorem holeEntropy_and_holeDim_of_exists_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hex : ∃ β : ℝ, 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b) :
    0 < holeEntropy a b ∧ 0 < holeDim q₀ q₁ a b ∧
      IsGreatest {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b}
        (kneadingEqualBaseMaxRoot a b) ∧
      holeEntropy a b = Real.log (kneadingEqualBaseMaxRoot a b) ∧
      IsGreatest
        {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}
        (kneadingMaxRoot q₀ q₁ a b) ∧
      holeDim q₀ q₁ a b = min 1 (kneadingMaxRoot q₀ q₁ a b) := by
  rcases hex with ⟨β₀, hβ₀1, hβ₀eq⟩
  have hent_ne : holeEntropy a b ≠ 0 := by
    intro h0
    let t₀ := Real.log β₀ / Real.log 2
    have ht₀ : 0 < t₀ := div_pos (Real.log_pos hβ₀1) (Real.log_pos one_lt_two)
    have h2t₀ : (2 : ℝ) ^ t₀ = β₀ := by
      rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * t₀ = Real.log β₀ by
        dsimp [t₀]; field_simp [(Real.log_pos one_lt_two).ne'],
        Real.exp_log (zero_lt_one.trans hβ₀1)]
    exact (holeEntropy_eq_zero_iff_forall_rpow_ne one_lt_two one_lt_two hW).mp h0 t₀ ht₀
      (by rwa [h2t₀])
  have hent_pos : 0 < holeEntropy a b :=
    lt_of_le_of_ne (holeEntropy_nonneg a b) hent_ne.symm
  have hdim_ne : holeDim q₀ q₁ a b ≠ 0 :=
    mt (holeDim_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ hW).mp hent_ne
  have hdim_pos : 0 < holeDim q₀ q₁ a b :=
    lt_of_le_of_ne (holeDim_nonneg q₀ q₁ a b) hdim_ne.symm
  have hs_pos : 0 < weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b) :=
    lt_of_le_of_ne
      (weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) (holeShift a b))
      (Ne.symm (mt (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero hq₀ hq₁ a b).mp
        hent_ne))
  have hs2_pos : 0 < weightedSubshiftDim (baseInv 2 2) (holeShift a b) :=
    lt_of_le_of_ne
      (weightedSubshiftDim_nonneg (baseInv_pos one_lt_two one_lt_two)
        (baseInv_lt_one one_lt_two one_lt_two) (holeShift a b))
      (Ne.symm (mt (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero
        one_lt_two one_lt_two a b).mp hent_ne))
  have hgr_s : IsGreatest
      {t : ℝ | 0 < t ∧ doubleBaseEval (q₀ ^ t) (q₁ ^ t) a = doubleBaseEval (q₀ ^ t) (q₁ ^ t) b}
      (kneadingMaxRoot q₀ q₁ a b) := by
    rw [kneadingMaxRoot_eq_weightedSubshiftDim hq₀ hq₁ hW]
    exact isGreatest_root_of_weightedSubshiftDim_pos hq₀ hq₁ hW hs_pos
  have hgr_β : IsGreatest {β : ℝ | 1 < β ∧ doubleBaseEval β β a = doubleBaseEval β β b}
      (kneadingEqualBaseMaxRoot a b) := by
    have hgr2 := isGreatest_root_of_weightedSubshiftDim_pos one_lt_two one_lt_two hW hs2_pos
    have hβ_eq : kneadingEqualBaseMaxRoot a b =
        (2 : ℝ) ^ weightedSubshiftDim (baseInv 2 2) (holeShift a b) := by
      rw [kneadingEqualBaseMaxRoot_eq_exp_holeEntropy hW, Real.rpow_def_of_pos zero_lt_two,
        weightedSubshiftDim_two_two_eq_div_log_two]
      congr 1; field_simp [(Real.log_pos one_lt_two).ne']
    rw [hβ_eq]
    refine ⟨⟨Real.one_lt_rpow one_lt_two hs2_pos, hgr2.1.2⟩, fun β ⟨hβ1, hβeq⟩ ↦ ?_⟩
    let t := Real.log β / Real.log 2
    have ht0 : 0 < t := div_pos (Real.log_pos hβ1) (Real.log_pos one_lt_two)
    have h2t : (2 : ℝ) ^ t = β := by
      rw [Real.rpow_def_of_pos zero_lt_two, show Real.log 2 * t = Real.log β by
        dsimp [t]; field_simp [(Real.log_pos one_lt_two).ne'],
        Real.exp_log (zero_lt_one.trans hβ1)]
    rw [← h2t]
    exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (hgr2.2 ⟨ht0, by rwa [h2t]⟩)
  exact ⟨hent_pos, hdim_pos, hgr_β, holeEntropy_eq_log_maxRoot hW, hgr_s,
    holeDim_eq_min_one_maxRoot hq₀ hq₁ hW⟩

/-- **Zero topological entropy of countable binary hole subshifts**: if `a 0 = 0`, `b 0 = 1`, and
`holeShift a b` is countable, then `holeEntropy a b = 0`. -/
theorem holeEntropy_eq_zero_of_countable_of_zero_one {a b : ℕ → Fin 2} (ha0 : a 0 = 0)
    (hb0 : b 0 = 1) (hc : (holeShift a b).Countable) :
    holeEntropy a b = 0 := by
  have hdim0 : holeDim 2 2 a b = 0 := by
    rw [holeDim_def, (hc.image _).dimH_zero, ENNReal.toReal_zero]
  exact (holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one one_lt_two one_lt_two ha0 hb0).mp hdim0

/-- The open-hole subshift with endpoints $(01^\infty, 10^\infty)$ is the full shift `univ`. -/
@[simp]
theorem holeShift_prependWord_0_oneSeq_1_zeroSeq :
    holeShift (prependWord [0] oneSeq) (prependWord [1] zeroSeq) = univ := by
  refine eq_univ_of_forall fun x ↦ mem_holeShift_iff_le_or_le.mpr fun n ↦ ?_
  let y := shift n x
  have hy_split : y = prependWord [y 0] (shift 1 y) := by
    conv_lhs => rw [← prependWord_prefixList_shift y 1]
    simp [prefixList_succ, prefixList_zero]
  have hy01 : y 0 = 0 ∨ y 0 = 1 := by omega
  rcases hy01 with hy0 | hy1
  · left
    change toLex y ≤ toLex (prependWord [0] oneSeq)
    rw [hy_split, hy0, toLex_prependWord_le_iff]
    exact le_toLex_oneSeq (shift 1 y)
  · right
    change toLex (prependWord [1] zeroSeq) ≤ toLex y
    rw [hy_split, hy1, toLex_prependWord_le_iff]
    exact toLex_zeroSeq_le (shift 1 y)

/-- $(01^\infty, 10^\infty)$ belongs to `admissiblePairs`. -/
theorem prependWord_0_oneSeq_1_zeroSeq_mem_admissiblePairs :
    (prependWord [0] oneSeq, prependWord [1] zeroSeq) ∈ admissiblePairs := by
  rw [mem_admissiblePairs_iff]
  exact ⟨by rw [prependWord_apply_of_lt (by simp)]; rfl,
    by rw [prependWord_apply_of_lt (by simp)]; rfl,
    by simp, by simp⟩

/-- Full-shift topological entropy `holeEntropy (01^∞) (10^∞) = Real.log 2`. -/
@[simp]
theorem holeEntropy_prependWord_0_oneSeq_1_zeroSeq :
    holeEntropy (prependWord [0] oneSeq) (prependWord [1] zeroSeq) = Real.log 2 := by
  rw [holeEntropy_def, holeShift_prependWord_0_oneSeq_1_zeroSeq,
    weightedSubshiftPressure_univ (fun _ ↦ by norm_num) 0]
  simp

/-- **Moran--Hutchinson characterization on the full shift**: for `1 < q₀, 1 < q₁`,
`weightedSubshiftDim (baseInv q₀ q₁) univ = s ↔ q₀ ^ (-s) + q₁ ^ (-s) = 1`. -/
theorem weightedSubshiftDim_baseInv_univ_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) {s : ℝ} :
    weightedSubshiftDim (baseInv q₀ q₁) (univ : Set (ℕ → Fin 2)) = s ↔
      q₀ ^ (-s) + q₁ ^ (-s) = 1 := by
  rw [weightedSubshiftDim_univ (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁), Fin.sum_univ_two,
    baseInv_zero, baseInv_one, Real.inv_rpow (zero_lt_one.trans hq₀).le,
    Real.inv_rpow (zero_lt_one.trans hq₁).le, Real.rpow_neg (zero_lt_one.trans hq₀).le,
    Real.rpow_neg (zero_lt_one.trans hq₁).le]

/-- **Full-shift Hausdorff dimension in the overlapping regime (`q₁ ≤ q₀ / (q₀ - 1)`)**:
`holeDim q₀ q₁ (01^∞) (10^∞) = 1` and `doubleBaseSet q₀ q₁ = Icc 0 (1 / (q₁ - 1))`. -/
theorem holeDim_prependWord_0_oneSeq_1_zeroSeq_of_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hle : q₁ ≤ q₀ / (q₀ - 1)) :
    holeDim q₀ q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) = 1 ∧
      doubleBaseSet q₀ q₁ = Icc 0 (1 / (q₁ - 1)) := by
  have ha0 : prependWord [0] oneSeq 0 = 0 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  have hb0 : prependWord [1] zeroSeq 0 = 1 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  let s := weightedSubshiftDim (baseInv q₀ q₁) (univ : Set (ℕ → Fin 2))
  have hs_eq : q₀ ^ (-s) + q₁ ^ (-s) = 1 :=
    (weightedSubshiftDim_baseInv_univ_iff hq₀ hq₁).mp rfl
  have hov := (base_overlap_iff hq₀).mp hle
  have h1_le_sum : 1 ≤ q₀ ^ (-1 : ℝ) + q₁ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀
    have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
    rw [show q₀⁻¹ + q₁⁻¹ = (q₀ + q₁) / (q₀ * q₁) by field_simp; ring]
    exact (one_le_div (mul_pos hq₀0 hq₁0)).mpr hov
  have h1_le_s : 1 ≤ s := by
    by_contra! hlt
    have hlt0 : q₀ ^ (-1 : ℝ) < q₀ ^ (-s) :=
      Real.rpow_lt_rpow_of_exponent_lt hq₀ (by linarith)
    have hlt1 : q₁ ^ (-1 : ℝ) < q₁ ^ (-s) :=
      Real.rpow_lt_rpow_of_exponent_lt hq₁ (by linarith)
    linarith
  have hdim1 : holeDim q₀ q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) = 1 := by
    rw [holeDim_eq_min_one_weightedSubshiftDim hq₀ hq₁ ha0 hb0,
      holeShift_prependWord_0_oneSeq_1_zeroSeq, min_eq_left h1_le_s]
  have himg := (holeDim_eq_one_iff_image_eq_Icc hq₀ hq₁ ha0 hb0).mp hdim1
  rw [holeShift_prependWord_0_oneSeq_1_zeroSeq, image_univ, ← doubleBaseSet_def] at himg
  exact ⟨hdim1, himg⟩

/-- **Full-shift Hausdorff dimension in the separated regime (`q₀ / (q₀ - 1) < q₁`)**:
`holeDim q₀ q₁ (01^∞) (10^∞)` lies strictly in `(0, 1)` and is the unique solution of
`q₀ ^ (-s) + q₁ ^ (-s) = 1`. -/
theorem holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (hgt : q₀ / (q₀ - 1) < q₁) :
    let s := holeDim q₀ q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq)
    0 < s ∧ s < 1 ∧ q₀ ^ (-s) + q₁ ^ (-s) = 1 ∧
      ∀ t : ℝ, q₀ ^ (-t) + q₁ ^ (-t) = 1 → t = s := by
  have ha0 : prependWord [0] oneSeq 0 = 0 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  have hb0 : prependWord [1] zeroSeq 0 = 1 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  let s₀ := weightedSubshiftDim (baseInv q₀ q₁) (univ : Set (ℕ → Fin 2))
  have hs₀_pos : 0 < s₀ := weightedSubshiftDim_univ_pos (baseInv_pos hq₀ hq₁)
    (baseInv_lt_one hq₀ hq₁)
  have hs₀_eq : q₀ ^ (-s₀) + q₁ ^ (-s₀) = 1 :=
    (weightedSubshiftDim_baseInv_univ_iff hq₀ hq₁).mp rfl
  have hsep : q₀ + q₁ < q₀ * q₁ := by
    by_contra! hle
    exact hgt.not_ge ((base_overlap_iff hq₀).mpr hle)
  have hsum_lt_1 : q₀ ^ (-1 : ℝ) + q₁ ^ (-1 : ℝ) < 1 := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    have hq₀0 : 0 < q₀ := zero_lt_one.trans hq₀
    have hq₁0 : 0 < q₁ := zero_lt_one.trans hq₁
    rw [show q₀⁻¹ + q₁⁻¹ = (q₀ + q₁) / (q₀ * q₁) by field_simp; ring]
    exact (div_lt_one (mul_pos hq₀0 hq₁0)).mpr hsep
  have hs₀_lt_1 : s₀ < 1 := by
    by_contra! hge
    have hle0 : q₀ ^ (-s₀) ≤ q₀ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq₀.le (by linarith)
    have hle1 : q₁ ^ (-s₀) ≤ q₁ ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq₁.le (by linarith)
    linarith
  have hdim_eq : holeDim q₀ q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) = s₀ := by
    rw [holeDim_eq_min_one_weightedSubshiftDim hq₀ hq₁ ha0 hb0,
      holeShift_prependWord_0_oneSeq_1_zeroSeq, min_eq_right hs₀_lt_1.le]
  dsimp only
  rw [hdim_eq]
  refine ⟨hs₀_pos, hs₀_lt_1, hs₀_eq, fun t ht ↦ ?_⟩
  exact ((weightedSubshiftDim_baseInv_univ_iff hq₀ hq₁).mpr ht).symm

/-- The extremal hole shift `holeShift zeroSeq oneSeq` consists solely of `{zeroSeq, oneSeq}`. -/
@[simp]
theorem holeShift_zeroSeq_oneSeq : holeShift zeroSeq oneSeq = {zeroSeq, oneSeq} := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · by_contra hnot
    have hne0 : x ≠ zeroSeq := fun h ↦ hnot (by simp [h])
    have hne1 : x ≠ oneSeq := fun h ↦ hnot (by simp [h])
    have hgt0 : toLex zeroSeq < toLex x :=
      lt_of_le_of_ne (toLex_zeroSeq_le x) (mt toLex_inj.mp hne0.symm)
    have hlt1 : toLex x < toLex oneSeq :=
      lt_of_le_of_ne (le_toLex_oneSeq x) (mt toLex_inj.mp hne1)
    exact hx 0 (by simpa using ⟨hgt0, hlt1⟩)
  · rcases hx with rfl | rfl
    · exact zeroSeq_mem_holeShift zeroSeq oneSeq
    · exact oneSeq_mem_holeShift zeroSeq oneSeq

/-- Zero-dimension witness: `holeDim q₀ q₁ zeroSeq oneSeq = 0`. -/
@[simp]
theorem holeDim_zeroSeq_oneSeq (q₀ q₁ : ℝ) : holeDim q₀ q₁ zeroSeq oneSeq = 0 := by
  have hc : (doubleBaseEval q₀ q₁ '' holeShift zeroSeq oneSeq).Countable := by
    rw [holeShift_zeroSeq_oneSeq]
    exact (Set.toFinite {zeroSeq, oneSeq}).countable.image _
  rw [holeDim_def, hc.dimH_zero, ENNReal.toReal_zero]

/-- Zero-entropy witness: `holeEntropy zeroSeq oneSeq = 0`. -/
@[simp]
theorem holeEntropy_zeroSeq_oneSeq : holeEntropy zeroSeq oneSeq = 0 :=
  holeEntropy_eq_zero_of_countable_of_zero_one rfl rfl
    (by rw [holeShift_zeroSeq_oneSeq]; exact (Set.toFinite _).countable)

/-- Positive-entropy witness on $(01^\infty, 10^\infty)$. -/
theorem holeEntropy_prependWord_0_oneSeq_1_zeroSeq_pos :
    0 < holeEntropy (prependWord [0] oneSeq) (prependWord [1] zeroSeq) := by
  rw [holeEntropy_prependWord_0_oneSeq_1_zeroSeq]
  exact Real.log_pos one_lt_two

/-- Positive-dimension witness on $(01^\infty, 10^\infty)$ for `1 < q₀, 1 < q₁`. -/
theorem holeDim_prependWord_0_oneSeq_1_zeroSeq_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    0 < holeDim q₀ q₁ (prependWord [0] oneSeq) (prependWord [1] zeroSeq) := by
  rcases le_or_gt q₁ (q₀ / (q₀ - 1)) with hle | hgt
  · rw [(holeDim_prependWord_0_oneSeq_1_zeroSeq_of_le hq₀ hq₁ hle).1]
    exact zero_lt_one
  · exact (holeDim_prependWord_0_oneSeq_1_zeroSeq_of_gt hq₀ hq₁ hgt).1

/-! ### 2. Substitution dimension inequalities and zero-entropy invariance -/

private theorem evalSeq_eq_prependWord_shift (φ : BinSubst) (x : ℕ → Fin 2) :
    φ.evalSeq x = prependWord (if x 0 = 0 then φ.w0 else φ.w1) (φ.evalSeq (shift 1 x)) := by
  have hx : x = prependWord [x 0] (shift 1 x) := by
    conv_lhs => rw [← prependWord_prefixList_shift x 1]
    simp [prefixList_succ, prefixList_zero]
  conv_lhs => rw [hx]
  rw [φ.evalSeq_prependWord, φ.evalWord_singleton, φ.word_def]

/-- Upper bound on the Hausdorff dimension of
$\pi_{q_0,q_1}(\varphi(\Omega_{\mathbf{a},\mathbf{b}}))$ by
`holeDim (doubleBaseSubstBase q₀ q₁ φ.w0) (doubleBaseSubstBase q₀ q₁ φ.w1) a b`. -/
theorem toReal_dimH_image_evalSeq_le_holeDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (φ : BinSubst) (a b : ℕ → Fin 2) :
    (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b))).toReal ≤
      holeDim (doubleBaseSubstBase q₀ q₁ φ.w0) (doubleBaseSubstBase q₀ q₁ φ.w1) a b := by
  have hw0 : φ.w0 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 0
  have hw1 : φ.w1 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 1
  have hle := dimH_image_doubleBaseEval_subst_le hq₀ hq₁ hw0 hw1
    (evalSeq_eq_prependWord_shift φ) (holeShift a b)
  exact ENNReal.toReal_mono (dimH_real_ne_top _) hle

/-- **Substitution dimension nonnegativity**: for any binary substitution $\varphi$,
`0 ≤ holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b) -
holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq)`. -/
theorem holeDim_evalSeq_sub_nonneg (q₀ q₁ : ℝ) (φ : BinSubst) (a b : ℕ → Fin 2) :
    0 ≤ holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b) -
      holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) :=
  sub_nonneg.mpr (holeDim_mono (holeShift_evalSeq_zeroSeq_oneSeq_subset φ a b))

/-- **Substitution dimension difference bound**: for `1 < q₀, 1 < q₁`, `a 0 = 0`, `b 0 = 1`, and
any order-preserving binary substitution $\varphi$,
`holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b) - holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤
(dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b))).toReal`. -/
theorem holeDim_evalSeq_sub_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (φ : BinSubst)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b) -
        holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤
      (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b))).toReal := by
  let S₀ := holeShift (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq)
  let S := holeShift a b
  have hcov : holeShift (φ.evalSeq a) (φ.evalSeq b) ⊆
      S₀ ∪ ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S) := fun x hx ↦ by
    by_cases hx₀ : x ∈ S₀
    · exact .inl hx₀
    · exact .inr (holeShift_evalSeq_sdiff_subset φ ha0 hb0 ⟨hx, hx₀⟩)
  have hprep_dim : ∀ w : List (Fin 2),
      dimH (doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S))) ≤
        dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S)) := fun w ↦ by
    let g : ℝ → ℝ := fun y ↦
      doubleBaseWordEval q₀ q₁ w + wordWeight (baseInv q₀ q₁) w * y
    have hg : Differentiable ℝ g := by fun_prop
    have himg : doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S)) =
        g '' (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S)) := by
      rw [← image_comp, ← image_comp (f := g)]
      exact image_congr fun x _ ↦ doubleBaseEval_prependWord hq₀ hq₁ w x
    rw [himg]
    exact hg.differentiableOn.dimH_image_le
  have hdim_le : dimH (doubleBaseEval q₀ q₁ '' holeShift (φ.evalSeq a) (φ.evalSeq b)) ≤
      max (dimH (doubleBaseEval q₀ q₁ '' S₀))
        (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S))) := by
    calc dimH (doubleBaseEval q₀ q₁ '' holeShift (φ.evalSeq a) (φ.evalSeq b))
        ≤ dimH (doubleBaseEval q₀ q₁ ''
            (S₀ ∪ ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S))) :=
          dimH_mono (image_mono hcov)
      _ = max (dimH (doubleBaseEval q₀ q₁ '' S₀))
            (dimH (doubleBaseEval q₀ q₁ ''
              ⋃ w : List (Fin 2), prependWord w '' (φ.evalSeq '' S))) := by
          rw [image_union, dimH_union]
      _ = max (dimH (doubleBaseEval q₀ q₁ '' S₀))
            (⨆ w : List (Fin 2),
              dimH (doubleBaseEval q₀ q₁ '' (prependWord w '' (φ.evalSeq '' S)))) := by
          rw [image_iUnion, dimH_iUnion]
      _ ≤ max (dimH (doubleBaseEval q₀ q₁ '' S₀))
            (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S))) :=
          max_le_max le_rfl (iSup_le hprep_dim)
  have hadd : dimH (doubleBaseEval q₀ q₁ '' holeShift (φ.evalSeq a) (φ.evalSeq b)) ≤
      dimH (doubleBaseEval q₀ q₁ '' S₀) +
        dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' S)) :=
    hdim_le.trans (max_le le_self_add le_add_self)
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨dimH_real_ne_top _, dimH_real_ne_top _⟩) hadd
  rw [ENNReal.toReal_add (dimH_real_ne_top _) (dimH_real_ne_top _)] at hreal
  dsimp only [S₀, S] at hreal
  rw [holeDim_def, holeDim_def]
  linarith

/-- **Zero-entropy substitution dimension invariance**: when `holeEntropy a b = 0`, `a 0 = 0`,
`b 0 = 1`, and `1 < q₀, 1 < q₁`, `holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b)` equals
`holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq)`. -/
theorem holeDim_evalSeq_eq_of_holeEntropy_eq_zero {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (φ : BinSubst) {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    (hent0 : holeEntropy a b = 0) :
    holeDim q₀ q₁ (φ.evalSeq a) (φ.evalSeq b) =
      holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) := by
  have hw0 : φ.w0 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 0
  have hw1 : φ.w1 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 1
  have hq'₀ : 1 < doubleBaseSubstBase q₀ q₁ φ.w0 := one_lt_doubleBaseSubstBase hq₀ hq₁ hw0
  have hq'₁ : 1 < doubleBaseSubstBase q₀ q₁ φ.w1 := one_lt_doubleBaseSubstBase hq₀ hq₁ hw1
  have hdim_sub0 : holeDim (doubleBaseSubstBase q₀ q₁ φ.w0)
      (doubleBaseSubstBase q₀ q₁ φ.w1) a b = 0 :=
    (holeDim_eq_zero_iff_holeEntropy_eq_zero_of_zero_one hq'₀ hq'₁ ha0 hb0).mpr hent0
  have hle0 : (dimH (doubleBaseEval q₀ q₁ '' (φ.evalSeq '' holeShift a b))).toReal ≤ 0 :=
    (toReal_dimH_image_evalSeq_le_holeDim hq₀ hq₁ φ a b).trans_eq hdim_sub0
  linarith [holeDim_evalSeq_sub_nonneg q₀ q₁ φ a b,
    holeDim_evalSeq_sub_le hq₀ hq₁ φ ha0 hb0]

end Papers.arxiv_2509_04227
