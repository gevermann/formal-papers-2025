module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhu, Xian Yu, Yu-Li Huang,
   "Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and
   Multi-Modal Uncertainty", arXiv:2510.10953, https://arxiv.org/abs/2510.10953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_10953.BreakpointRefinement
public import Papers.arxiv_2510_10953.GroupDuality

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Section 3.2 Exact Group Subproblems and Schematic Partition (`arXiv:2510.10953`)

Exact single-group subproblem decomposition on the refined breakpoint partition
$\{\mathcal{T}_j\}_{j=1}^J$ for both $\rho = 0$ (`algo:theorem2`, early-break soundness, and
finite-candidate optimality including piece-5 boundary kinks) and $\rho > 0$ (`algo:eq14 algo1`,
finite-dimensional Theorem 2 dual subproblems), together with the $L = 2$ nine-interval schematic
(`fig:schematic`, `schematic.png`) for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Algorithm 1 (`algo:theorem2`)**: `algo1CellCost`, `rhoZeroGroupCost_eq_algo1CellCost`,
  `algo_theorem2_break_isMinOn`, `algo_theorem2_exact_min`.
- **Figure `fig:schematic` (`schematic.png`)**: `schematicBreakpoints`, `schematicPieces`,
  `fig_schematic_partition_and_formulas`, `fig_schematic_concrete_witness`.
- **Algorithm 3 (`algo:eq14 algo1`)**: `algoEq14CellDualVal`, `sInf_omegaDual_eq_of_active_eq`,
  `algo_eq14_algo1_cell_eq`, `algo_eq14_algo1_exact_min`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (`\label{algo:theorem2}`, `\label{fig:schematic}`, `schematic.png`,
  `\label{algo:eq14 algo1}`, lines 744–856 and 952–993).

## Formalization notes

In Algorithm `\ref{algo:theorem2}` (lines 760–782), checking only smooth stationary points
$\mathrm{d}\Pi/\mathrm{d}t_g = 0$ on raw piece intervals $\{\mathcal{T}_j\}$ and endpoints omits
interior piece-5 boundary kinks at $s_l = (\sigma_l^2 - m_l^2)/(\sigma_l^2 + m_l^2)$ and
$t = m_l + m_l(1+s_l)/(1-s_l)$
(`OptimalityAnalysis.piece5_kink_not_differentiable_minimizer_witness`).
Including those kinks with the breakpoints restores exactness (`algo_theorem2_exact_min`).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2510_10953

/-! ### 1. Algorithm 1 (`algo:theorem2`, $\rho = 0$) and Schematic (`fig:schematic`) -/

section AlgoTheorem2AndSchematic

/-- Explicit single-piece group objective $J_j(t) = \sum_{l} p_l f_{l, i(j, l)}(t)$ on
`groupCell m σ s x T j`. -/
noncomputable def algo1CellCost {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (b q T : ℝ) (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (t : ℝ) : ℝ :=
  ∑ l : Fin L, nominalGroupProb pHat x l *
    innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t

lemma algo1CellCost_def {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool) (b q T : ℝ)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (t : ℝ) :
    algo1CellCost m σ s pHat x b q T j t =
      ∑ l : Fin L, nominalGroupProb pHat x l *
        innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t := by
  unfold algo1CellCost; rfl

@[simp, grind =] lemma algo1CellCost_apply {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (b q T : ℝ) (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (t : ℝ) :
    algo1CellCost m σ s pHat x b q T j t =
      ∑ l : Fin L, nominalGroupProb pHat x l *
        innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t :=
  algo1CellCost_def m σ s pHat x b q T j t

theorem rhoZeroGroupCost_eq_algo1CellCost {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1))
    {t : ℝ} (ht : t ∈ groupCell m σ s x T j) :
    rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t = algo1CellCost m σ s pHat x b q T j t := by
  have ht0 : 0 ≤ t := (groupCell_subset_Icc m σ s x hT j ht).1
  rw [rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq ht0, rhoZeroClosedFormCost_def,
    algo1CellCost_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  cases hl : x l
  · rw [nominalGroupProb_eq_zero_of_false pHat hl]; ring
  · rw [closedFormInnerCost_eq_innerPieceAt_of_mem_groupCell hfeas hT j hl ht]

/-- **Algorithm 1 (`algo:theorem2`) early-break soundness**: if `r ∈ groupCell m σ s x T j`
is a smooth interior stationary point (`HasDerivAt ... 0 r`) of `algo1CellCost`, or a zero
right-hand derivative at the left cell endpoint, or a zero left-hand derivative at the right cell
endpoint, then `r` is already a global minimizer of `rhoZeroGroupCost` on `[0, T]`. -/
theorem algo_theorem2_break_isMinOn {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) {r : ℝ}
    (hr_cell : r ∈ groupCell m σ s x T j)
    (hstat :
      (r ∈ Set.Ioo (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
          (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) ∧
        HasDerivAt (algo1CellCost m σ s pHat x b q T j) 0 r) ∨
      (r = groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ ∧
        HasDerivWithinAt (algo1CellCost m σ s pHat x b q T j) 0
          (Set.Ici (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)) r) ∨
      (r = groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ ∧
        HasDerivWithinAt (algo1CellCost m σ s pHat x b q T j) 0
          (Set.Iic (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩)) r)) :
    r ∈ Set.Icc 0 T ∧ IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) r := by
  let a := groupBreakpointVal m σ s x T ⟨j.1, by omega⟩
  let b' := groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩
  have hab : a < b' :=
    groupBreakpointVal_strictMono m σ s x T (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hr_Icc : r ∈ Set.Icc 0 T := groupCell_subset_Icc m σ s x hT j hr_cell
  have hU : ∀ l, x l = true → (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty :=
    fun l hl ↦ ⟨twoPointModeMeasure (m l) (σ l) (s l),
      twoPointModeMeasure_mem_modeAmbiguitySet_Ici (hfeas l hl)⟩
  have hconv := convexOn_rhoZeroGroupCost hpHat hb hq hU
  let f := rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q
  have hagree : Set.EqOn f (algo1CellCost m σ s pHat x b q T j) (Set.Icc a b') := fun t ht ↦
    rhoZeroGroupCost_eq_algo1CellCost hfeas hb hq hT j (mem_groupCell_iff.mpr ht)
  rw [isMinOn_Icc_iff_zero_mem_erealSubdifferential_add_normalCone hconv hT, Set.mem_add]
  rcases hstat with ⟨hr_oo, hd⟩ | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · have hd_f : HasDerivAt f 0 r :=
      hd.congr_of_eventuallyEq (Eventually.mono (Ioo_mem_nhds hr_oo.1 hr_oo.2) fun t ht ↦
        hagree ⟨ht.1.le, ht.2.le⟩)
    have hr0T : r ∈ Set.Ioo 0 T := by
      have ha0 := (groupCell_subset_Icc m σ s x hT j (mem_groupCell_iff.mpr ⟨le_rfl, hab.le⟩)).1
      have hbT := (groupCell_subset_Icc m σ s x hT j (mem_groupCell_iff.mpr ⟨hab.le, le_rfl⟩)).2
      exact ⟨ha0.trans_lt hr_oo.1, hr_oo.2.trans_le hbT⟩
    refine ⟨0, ?_, 0, ?_, zero_add 0⟩
    · rw [erealSubdifferential_coe_eq_Icc hconv r]
      exact ⟨(hd_f.hasDerivWithinAt (s := Set.Iio r)).derivWithin (uniqueDiffWithinAt_Iio r)
          |>.le,
        (hd_f.hasDerivWithinAt (s := Set.Ioi r)).derivWithin (uniqueDiffWithinAt_Ioi r) |>.ge⟩
    · rw [mem_normalCone_Icc_iff hT]
      exact ⟨hr_Icc, Or.inr (Or.inr (Or.inr ⟨hr0T, rfl⟩))⟩
  · have hmem_ioi : Set.Ioo a b' ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
    have hd_f : HasDerivWithinAt f 0 (Set.Ioi a) a := by
      refine (hd.mono Set.Ioi_subset_Ici_self).congr_of_eventuallyEq ?_
        (hagree ⟨le_rfl, hab.le⟩)
      filter_upwards [hmem_ioi] with t ht
      exact hagree ⟨ht.1.le, ht.2.le⟩
    have hrd0 : derivWithin f (Set.Ioi a) a = 0 := hd_f.derivWithin (uniqueDiffWithinAt_Ioi a)
    have hld_le : derivWithin f (Set.Iio a) a ≤ 0 :=
      (hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans_eq hrd0
    refine ⟨0, ?_, 0, ?_, zero_add 0⟩
    · rw [erealSubdifferential_coe_eq_Icc hconv a]; exact ⟨hld_le, hrd0.ge⟩
    · rw [mem_normalCone_Icc_iff hT]
      have hT_pos : 0 < T := by
        linarith [hr_Icc.1, hr_Icc.2,
          (groupCell_subset_Icc m σ s x hT j (mem_groupCell_iff.mpr ⟨hab.le, le_rfl⟩)).2]
      rcases eq_or_lt_of_le hr_Icc.1 with ha0 | ha0
      · exact ⟨hr_Icc, Or.inr (Or.inl ⟨ha0.symm, hT_pos, le_rfl⟩)⟩
      · exact ⟨hr_Icc, Or.inr (Or.inr (Or.inr ⟨⟨ha0,
          hab.trans_le (groupCell_subset_Icc m σ s x hT j
            (mem_groupCell_iff.mpr ⟨hab.le, le_rfl⟩)).2⟩, rfl⟩))⟩
  · have hmem_iio : Set.Ioo a b' ∈ 𝓝[<] b' := Ioo_mem_nhdsLT hab
    have hd_f : HasDerivWithinAt f 0 (Set.Iio b') b' := by
      refine (hd.mono Set.Iio_subset_Iic_self).congr_of_eventuallyEq ?_
        (hagree ⟨hab.le, le_rfl⟩)
      filter_upwards [hmem_iio] with t ht
      exact hagree ⟨ht.1.le, ht.2.le⟩
    have hld0 : derivWithin f (Set.Iio b') b' = 0 := hd_f.derivWithin (uniqueDiffWithinAt_Iio b')
    have hrd_ge : 0 ≤ derivWithin f (Set.Ioi b') b' :=
      hld0.symm.le.trans (hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    refine ⟨0, ?_, 0, ?_, zero_add 0⟩
    · rw [erealSubdifferential_coe_eq_Icc hconv b']; exact ⟨hld0.le, hrd_ge⟩
    · rw [mem_normalCone_Icc_iff hT]
      have hT_pos : 0 < T := by
        linarith [hr_Icc.1, hr_Icc.2,
          (groupCell_subset_Icc m σ s x hT j (mem_groupCell_iff.mpr ⟨le_rfl, hab.le⟩)).1]
      rcases eq_or_lt_of_le hr_Icc.2 with hbT | hbT
      · exact ⟨hr_Icc, Or.inr (Or.inr (Or.inl ⟨hbT, hT_pos, le_rfl⟩))⟩
      · exact ⟨hr_Icc, Or.inr (Or.inr (Or.inr ⟨⟨
          (groupCell_subset_Icc m σ s x hT j (mem_groupCell_iff.mpr ⟨le_rfl, hab.le⟩)).1.trans_lt
            hab, hbT⟩, rfl⟩))⟩

/-- **Algorithm 1 (`algo:theorem2`) subproblem equivalence & candidate completeness**:
on `0 < T`, `rhoZeroGroupCost` attains its minimum on `[0, T]`; every global minimizer lies in
`groupBreakpointSet` or an active piece-5 boundary kink or an interior smooth root of
`algo1CellCost` on some cell `j`; and `sInf_{t ∈ [0,T]} Π(t) = min_j sInf_{t ∈ T_j} J_j(t)`. -/
theorem algo_theorem2_exact_min {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 < T) :
    let card := (groupBreakpointSet m σ s x T).card
    have hpos : 0 < card - 1 := by
      have := two_le_card_groupBreakpointSet m σ s x hT; omega
    (∃ tStar ∈ Set.Icc 0 T,
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) tStar) ∧
    (∀ tStar ∈ Set.Icc 0 T,
      IsMinOn (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) (Set.Icc 0 T) tStar →
        tStar ∈ groupBreakpointSet m σ s x T ∨
        (∃ l : Fin L, x l = true ∧ nominalGroupProb pHat x l ≠ 0 ∧
          s l = ((σ l) ^ 2 - (m l) ^ 2) / ((σ l) ^ 2 + (m l) ^ 2) ∧
          tStar = m l + m l * (1 + s l) / (1 - s l)) ∨
        ∃ j : Fin (card - 1),
          tStar ∈ Set.Ioo (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
            (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) ∧
          HasDerivAt (algo1CellCost m σ s pHat x b q T j) 0 tStar) ∧
    sInf ((rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) '' Set.Icc 0 T) =
      Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun j : Fin (card - 1) ↦
        sInf ((algo1CellCost m σ s pHat x b q T j) '' groupCell m σ s x T j)) := by
  intro card hpos
  have hU : ∀ l, x l = true → (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty :=
    fun l hl ↦ ⟨twoPointModeMeasure (m l) (σ l) (s l),
      twoPointModeMeasure_mem_modeAmbiguitySet_Ici (hfeas l hl)⟩
  have hcont : Continuous (rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) := by
    rw [← continuousOn_univ]
    exact (convexOn_rhoZeroGroupCost hpHat hb hq hU).continuousOn isOpen_univ
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) hcont.continuousOn
  refine ⟨⟨t₀, ht₀_mem, ht₀_min⟩, ?_, ?_⟩
  · intro tStar htStar_mem htStar_min
    by_cases hmem : tStar ∈ groupBreakpointSet m σ s x T
    · exact Or.inl hmem
    by_cases hkink : ∃ l : Fin L, x l = true ∧ nominalGroupProb pHat x l ≠ 0 ∧
        s l = ((σ l) ^ 2 - (m l) ^ 2) / ((σ l) ^ 2 + (m l) ^ 2) ∧
        tStar = m l + m l * (1 + s l) / (1 - s l)
    · exact Or.inr (Or.inl hkink)
    have ht_union : tStar ∈ ⋃ j : Fin (card - 1), groupCell m σ s x T j := by
      rw [iUnion_groupCell_eq_Icc m σ s x hT]; exact htStar_mem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht_union
    have hj_iff := mem_groupCell_iff.mp hj
    have hne_l : tStar ≠ groupBreakpointVal m σ s x T ⟨j.1, by omega⟩ := fun heq ↦
      hmem (heq ▸ by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)
    have hne_r : tStar ≠ groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩ := fun heq ↦
      hmem (heq ▸ by rw [groupBreakpointVal_def]; exact Finset.orderEmbOfFin_mem _ _ _)
    have h_oo : tStar ∈ Set.Ioo (groupBreakpointVal m σ s x T ⟨j.1, by omega⟩)
        (groupBreakpointVal m σ s x T ⟨j.1 + 1, by omega⟩) :=
      ⟨lt_of_le_of_ne hj_iff.1 hne_l.symm, lt_of_le_of_ne hj_iff.2 hne_r⟩
    have hdich := thm_convexity_dichotomy hb hq hfeas ⟨htStar_mem, htStar_min⟩
    have hne0 : tStar ≠ 0 := fun h0 ↦ hmem (h0 ▸ mem_groupBreakpointSet_zero m σ s x T)
    have hneT : tStar ≠ T := fun hT_eq ↦ hmem (hT_eq ▸ mem_groupBreakpointSet_T m σ s x T)
    have hno_bp : ¬ ∃ l : Fin L, x l = true ∧
        (tStar = innerBreakpoint1 (m l) ∨ tStar = innerBreakpoint2 (m l) (σ l) (s l) ∨
          tStar = innerBreakpoint3 (m l) (σ l) (s l) ∨ tStar = innerBreakpoint4 (m l) (s l)) := by
      rintro ⟨l, hl, hb_eq⟩
      apply hmem
      rw [mem_groupBreakpointSet_iff]
      refine Or.inr (Or.inr ⟨l, hl, ?_⟩)
      rcases hb_eq with rfl | rfl | rfl | rfl
      · exact Or.inl (by rw [min_eq_right htStar_mem.2, max_eq_right htStar_mem.1])
      · exact Or.inr (Or.inl (by rw [min_eq_right htStar_mem.2, max_eq_right htStar_mem.1]))
      · exact Or.inr (Or.inr (Or.inl
          (by rw [min_eq_right htStar_mem.2, max_eq_right htStar_mem.1])))
      · exact Or.inr (Or.inr (Or.inr
          (by rw [min_eq_right htStar_mem.2, max_eq_right htStar_mem.1])))
    rcases hdich with h0 | hTeq | hbp | hk | hd
    · exact False.elim (hne0 h0)
    · exact False.elim (hneT hTeq)
    · exact False.elim (hno_bp hbp)
    · exact False.elim (hkink hk)
    · refine Or.inr (Or.inr ⟨j, h_oo, hd.congr_of_eventuallyEq ?_⟩)
      filter_upwards [Ioo_mem_nhds h_oo.1 h_oo.2] with u hu
      exact (rhoZeroGroupCost_eq_algo1CellCost hfeas hb hq hT.le j
        (mem_groupCell_iff.mpr ⟨hu.1.le, hu.2.le⟩)).symm
  · have hbdd : BddBelow ((rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) '' Set.Icc 0 T) :=
      ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact ht₀_min ht⟩
    have hinf_eq : sInf ((rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q) '' Set.Icc 0 T) =
        rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t₀ :=
      le_antisymm (csInf_le hbdd (Set.mem_image_of_mem _ ht₀_mem))
        (le_csInf ((Set.nonempty_Icc.mpr hT.le).image _) fun _ ⟨_, ht, heq⟩ ↦
          heq ▸ ht₀_min ht)
    have hcell_ne : ∀ j : Fin (card - 1), (groupCell m σ s x T j).Nonempty :=
      fun j ↦ nonempty_groupCell m σ s x T j
    have hcell_le : ∀ j : Fin (card - 1),
        rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t₀ ≤
          sInf ((algo1CellCost m σ s pHat x b q T j) '' groupCell m σ s x T j) := fun j ↦ by
      refine le_csInf ((hcell_ne j).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [← rhoZeroGroupCost_eq_algo1CellCost hfeas hb hq hT.le j ht]
      exact ht₀_min (groupCell_subset_Icc m σ s x hT.le j ht)
    rw [hinf_eq]
    refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ hcell_le j) ?_
    have ht₀_union : t₀ ∈ ⋃ j : Fin (card - 1), groupCell m σ s x T j := by
      rw [iUnion_groupCell_eq_Icc m σ s x hT]; exact ht₀_mem
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ht₀_union
    have hcell_bdd : BddBelow ((algo1CellCost m σ s pHat x b q T j₀) '' groupCell m σ s x T j₀) :=
      ⟨rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t₀, by
        rintro _ ⟨t, ht, rfl⟩
        rw [← rhoZeroGroupCost_eq_algo1CellCost hfeas hb hq hT.le j₀ ht]
        exact ht₀_min (groupCell_subset_Icc m σ s x hT.le j₀ ht)⟩
    refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
    rw [rhoZeroGroupCost_eq_algo1CellCost hfeas hb hq hT.le j₀ hj₀]
    exact csInf_le hcell_bdd (Set.mem_image_of_mem _ hj₀)

/-- Explicit 10-point breakpoint chain $\tau_1 < \dots < \tau_{10}$ from Figure
`\ref{fig:schematic}` (`schematic.png`) for two modes. -/
noncomputable def schematicBreakpoints (m₁ σ₁ s₁ m₂ σ₂ s₂ T : ℝ) : Fin 10 → ℝ :=
  ![0, innerBreakpoint1 m₁, innerBreakpoint1 m₂, innerBreakpoint2 m₁ σ₁ s₁,
    innerBreakpoint2 m₂ σ₂ s₂, innerBreakpoint3 m₁ σ₁ s₁, innerBreakpoint3 m₂ σ₂ s₂,
    innerBreakpoint4 m₁ s₁, innerBreakpoint4 m₂ s₂, T]

lemma schematicBreakpoints_def (m₁ σ₁ s₁ m₂ σ₂ s₂ T : ℝ) :
    schematicBreakpoints m₁ σ₁ s₁ m₂ σ₂ s₂ T =
      ![0, innerBreakpoint1 m₁, innerBreakpoint1 m₂, innerBreakpoint2 m₁ σ₁ s₁,
        innerBreakpoint2 m₂ σ₂ s₂, innerBreakpoint3 m₁ σ₁ s₁, innerBreakpoint3 m₂ σ₂ s₂,
        innerBreakpoint4 m₁ s₁, innerBreakpoint4 m₂ s₂, T] := by
  unfold schematicBreakpoints; rfl

/-- Piece pair `(i₁, i₂) : Fin 5 × Fin 5` active on interval $\mathcal{T}_j$ (`j : Fin 9`) of
Figure `\ref{fig:schematic}`. -/
def schematicPieces : Fin 9 → Fin 5 × Fin 5 :=
  ![(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4)]

/-- **Figure `fig:schematic` (`L = 2`, 9-interval diagram & `schematic.png`)**: under the strict
breakpoint ordering $\tau_1 < \tau_2 < \dots < \tau_{10}$ and Assumption 1 for both modes, the
nine intervals cover `[0, T]` with pairwise-disjoint half-open cells `Ico (τ j) (τ (j + 1))` and
exact piecewise formulas matching lines 789–856. -/
theorem fig_schematic_partition_and_formulas {m₁ σ₁ s₁ m₂ σ₂ s₂ b q T : ℝ}
    (h1 : IsAsymmetricMomentFeasible m₁ σ₁ s₁) (h2 : IsAsymmetricMomentFeasible m₂ σ₂ s₂)
    (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hchain : ∀ j : Fin 9,
      schematicBreakpoints m₁ σ₁ s₁ m₂ σ₂ s₂ T ⟨j.1, by omega⟩ <
        schematicBreakpoints m₁ σ₁ s₁ m₂ σ₂ s₂ T ⟨j.1 + 1, by omega⟩)
    {pHat : Fin 2 → ℝ} :
    let τ := schematicBreakpoints m₁ σ₁ s₁ m₂ σ₂ s₂ T
    (⋃ j : Fin 9, Set.Icc (τ ⟨j.1, by omega⟩) (τ ⟨j.1 + 1, by omega⟩)) = Set.Icc 0 T ∧
    (Pairwise fun j₁ j₂ : Fin 9 ↦
      Disjoint (Set.Ico (τ ⟨j₁.1, by omega⟩) (τ ⟨j₁.1 + 1, by omega⟩))
        (Set.Ico (τ ⟨j₂.1, by omega⟩) (τ ⟨j₂.1 + 1, by omega⟩))) ∧
    (⋃ j : Fin 9, Set.Ico (τ ⟨j.1, by omega⟩) (τ ⟨j.1 + 1, by omega⟩)) = Set.Ico 0 T ∧
    ∀ (j : Fin 9) {t : ℝ}, t ∈ Set.Icc (τ ⟨j.1, by omega⟩) (τ ⟨j.1 + 1, by omega⟩) →
      let m : Fin 2 → ℝ := ![m₁, m₂]
      let σ : Fin 2 → ℝ := ![σ₁, σ₂]
      let s : Fin 2 → ℝ := ![s₁, s₂]
      let x : Fin 2 → Bool := fun _ ↦ true
      rhoZeroGroupCost (Set.Ici 0) m σ s pHat x b q t =
        nominalGroupProb pHat x 0 * innerPieceAt (schematicPieces j).1 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt (schematicPieces j).2 m₂ σ₂ s₂ b q t := by
  intro τ
  have hmono : ∀ a c : Fin 10, a.1 < c.1 → τ a < τ c := by
    intro a c hac
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hac
    induction k generalizing a with
    | zero =>
      have hidx : (⟨a.1 + 1, by omega⟩ : Fin 10) = c := Fin.ext (by dsimp; omega)
      simpa [hidx] using hchain ⟨a.1, by omega⟩
    | succ k ih =>
      have hmid := hchain ⟨a.1, by omega⟩
      have hrest := ih ⟨a.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      exact hmid.trans hrest
  have hτ0 : τ 0 = 0 := by simp [τ, schematicBreakpoints_def]
  have hτ9 : τ 9 = T := by simp [τ, schematicBreakpoints_def]
  have hIcc : (⋃ j : Fin 9, Set.Icc (τ ⟨j.1, by omega⟩) (τ ⟨j.1 + 1, by omega⟩)) =
      Set.Icc 0 T := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
    · have h0j : 0 ≤ τ ⟨j.1, by omega⟩ := by
        rw [← hτ0]; by_cases h : j.1 = 0
        · rw [show (⟨j.1, by omega⟩ : Fin 10) = 0 from Fin.ext h]
        · exact (hmono 0 ⟨j.1, by omega⟩ (by dsimp; omega)).le
      have hj9 : τ ⟨j.1 + 1, by omega⟩ ≤ T := by
        rw [← hτ9]; by_cases h : j.1 + 1 = 9
        · rw [show (⟨j.1 + 1, by omega⟩ : Fin 10) = 9 from Fin.ext h]
        · exact (hmono ⟨j.1 + 1, by omega⟩ 9 (by dsimp; omega)).le
      exact ⟨h0j.trans ht.1, ht.2.trans hj9⟩
    · rcases eq_or_lt_of_le ht.2 with htT_eq | htT
      · refine Set.mem_iUnion.mpr ⟨8, ?_⟩
        rw [htT_eq]
        exact ⟨(hchain 8).le.trans_eq hτ9, hτ9.symm.le⟩
      · let S := Finset.univ.filter fun i : Fin 10 ↦ τ i ≤ t
        have h0_mem : (0 : Fin 10) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hτ0]; exact ht.1
        let i := S.max' ⟨_, h0_mem⟩
        have hi_le : τ i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
        have hi_lt : i.1 < 10 := i.isLt
        have hi9 : i.1 < 9 := by
          by_contra hge; push Not at hge
          have : i = 9 := Fin.ext (by dsimp; omega)
          rw [this, hτ9] at hi_le; linarith
        refine Set.mem_iUnion.mpr ⟨⟨i.1, hi9⟩, hi_le, ?_⟩
        by_contra hgt; push Not at hgt
        have hi1 : (⟨i.1 + 1, by omega⟩ : Fin 10) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
        have hle_max : (⟨i.1 + 1, by omega⟩ : Fin 10) ≤ i := Finset.le_max' S _ hi1
        have : i.1 + 1 ≤ i.1 := hle_max
        omega
  refine ⟨hIcc, fun j₁ j₂ hne ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [Set.disjoint_iff]
    rintro t ⟨ht₁, ht₂⟩
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : τ ⟨j₁.1 + 1, by omega⟩ ≤ τ ⟨j₂.1, by omega⟩ := by
        by_cases heq : j₁.1 + 1 = j₂.1
        · rw [show (⟨j₁.1 + 1, by omega⟩ : Fin 10) = ⟨j₂.1, by omega⟩ from Fin.ext heq]
        · exact (hmono ⟨j₁.1 + 1, by omega⟩ ⟨j₂.1, by omega⟩
            (by dsimp; omega)).le
      linarith [ht₁.2, ht₂.1]
    · have hle : τ ⟨j₂.1 + 1, by omega⟩ ≤ τ ⟨j₁.1, by omega⟩ := by
        by_cases heq : j₂.1 + 1 = j₁.1
        · rw [show (⟨j₂.1 + 1, by omega⟩ : Fin 10) = ⟨j₁.1, by omega⟩ from Fin.ext heq]
        · exact (hmono ⟨j₂.1 + 1, by omega⟩ ⟨j₁.1, by omega⟩
            (by dsimp; omega)).le
      linarith [ht₁.1, ht₂.2]
  · refine Set.Subset.antisymm (Set.iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
    · have hsub : t ∈ Set.Icc 0 T := by
        rw [← hIcc]; exact Set.mem_iUnion.mpr ⟨j, ⟨ht.1, ht.2.le⟩⟩
      have hj9 : τ ⟨j.1 + 1, by omega⟩ ≤ T := by
        rw [← hτ9]; by_cases h : j.1 + 1 = 9
        · rw [show (⟨j.1 + 1, by omega⟩ : Fin 10) = 9 from Fin.ext h]
        · exact (hmono ⟨j.1 + 1, by omega⟩ 9 (by dsimp; omega)).le
      exact ⟨hsub.1, ht.2.trans_le hj9⟩
    · let S := Finset.univ.filter fun i : Fin 10 ↦ τ i ≤ t
      have h0_mem : (0 : Fin 10) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hτ0]; exact ht.1
      let i := S.max' ⟨_, h0_mem⟩
      have hi_le : τ i ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
      have hi_lt : i.1 < 10 := i.isLt
      have hi9 : i.1 < 9 := by
        by_contra hge; push Not at hge
        have : i = 9 := Fin.ext (by dsimp; omega)
        rw [this, hτ9] at hi_le; linarith [ht.2]
      refine Set.mem_iUnion.mpr ⟨⟨i.1, hi9⟩, hi_le, ?_⟩
      by_contra hge; push Not at hge
      have hi1 : (⟨i.1 + 1, by omega⟩ : Fin 10) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have hle_max : (⟨i.1 + 1, by omega⟩ : Fin 10) ≤ i := Finset.le_max' S _ hi1
      have : i.1 + 1 ≤ i.1 := hle_max
      omega
  · intro j t ht m σ s x
    have ht0 : 0 ≤ t := by
      have : t ∈ Set.Icc 0 T := by rw [← hIcc]; exact Set.mem_iUnion.mpr ⟨j, ht⟩
      exact this.1
    have hfeas : ∀ l : Fin 2, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l) := by
      intro l _; fin_cases l <;> [exact h1; exact h2]
    rw [rhoZeroGroupCost_Ici_eq_closedForm hfeas hb hq ht0, rhoZeroClosedFormCost_def,
      Fin.sum_univ_two]
    fin_cases j <;> simp only [Fin.isValue, m, σ, s] at ht ⊢
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 0 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 0 m₂ σ₂ s₂ b q t
      have hτ12 := hmono 1 2 (by decide)
      rw [closedFormInnerCost_eq_innerPiece1 ht.2, innerPieceAt_zero,
        closedFormInnerCost_eq_innerPiece1 (ht.2.trans hτ12.le), innerPieceAt_zero]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 1 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 0 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece2 h1 ht.1 (ht.2.trans (hmono 2 3 (by decide)).le),
        innerPieceAt_one, closedFormInnerCost_eq_innerPiece1 ht.2, innerPieceAt_zero]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 1 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 1 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece2 h1 ((hmono 1 2 (by decide)).le.trans ht.1) ht.2,
        innerPieceAt_one, closedFormInnerCost_eq_innerPiece2 h2 ht.1
          (ht.2.trans (hmono 3 4 (by decide)).le), innerPieceAt_one]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 2 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 1 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece3 h1 ht.1 (ht.2.trans (hmono 4 5 (by decide)).le),
        innerPieceAt_two, closedFormInnerCost_eq_innerPiece2 h2
          ((hmono 2 3 (by decide)).le.trans ht.1) ht.2, innerPieceAt_one]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 2 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 2 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece3 h1 ((hmono 3 4 (by decide)).le.trans ht.1) ht.2,
        innerPieceAt_two, closedFormInnerCost_eq_innerPiece3 h2 ht.1
          (ht.2.trans (hmono 5 6 (by decide)).le), innerPieceAt_two]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 3 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 2 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece4 h1 ht.1 (ht.2.trans (hmono 6 7 (by decide)).le),
        innerPieceAt_three, closedFormInnerCost_eq_innerPiece3 h2
          ((hmono 4 5 (by decide)).le.trans ht.1) ht.2, innerPieceAt_two]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 3 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 3 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece4 h1 ((hmono 5 6 (by decide)).le.trans ht.1) ht.2,
        innerPieceAt_three, closedFormInnerCost_eq_innerPiece4 h2 ht.1
          (ht.2.trans (hmono 7 8 (by decide)).le), innerPieceAt_three]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 4 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 3 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece5 h1 ht.1, innerPieceAt_four,
        closedFormInnerCost_eq_innerPiece4 h2 ((hmono 6 7 (by decide)).le.trans ht.1) ht.2,
        innerPieceAt_three]
    · change nominalGroupProb pHat x 0 * closedFormInnerCost m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * closedFormInnerCost m₂ σ₂ s₂ b q t =
        nominalGroupProb pHat x 0 * innerPieceAt 4 m₁ σ₁ s₁ b q t +
          nominalGroupProb pHat x 1 * innerPieceAt 4 m₂ σ₂ s₂ b q t
      rw [closedFormInnerCost_eq_innerPiece5 h1 ((hmono 7 8 (by decide)).le.trans ht.1),
        innerPieceAt_four, closedFormInnerCost_eq_innerPiece5 h2 ht.1, innerPieceAt_four]

/-- Concrete non-vacuity witness for Figure `\ref{fig:schematic}` (`(m₁, σ₁, s₁) = (20, 10, 0)`,
`(m₂, σ₂, s₂) = (22, 10, 0)`, `T = 40`) satisfying Assumption 1 and strict 9-interval ordering
`0 < 10 < 11 < 15 < 17 < 25 < 27 < 30 < 33 < 40`. -/
theorem fig_schematic_concrete_witness :
    IsAsymmetricMomentFeasible 20 10 0 ∧ IsAsymmetricMomentFeasible 22 10 0 ∧
      ∀ j : Fin 9,
        schematicBreakpoints 20 10 0 22 10 0 40 ⟨j.1, by omega⟩ <
          schematicBreakpoints 20 10 0 22 10 0 40 ⟨j.1 + 1, by omega⟩ := by
  refine ⟨by rw [isAsymmetricMomentFeasible_iff]; norm_num,
    by rw [isAsymmetricMomentFeasible_iff]; norm_num, fun j ↦ ?_⟩
  fin_cases j <;> simp [schematicBreakpoints_def] <;> norm_num

end AlgoTheorem2AndSchematic

/-! ### 2. Algorithm 3 (`algo:eq14 algo1`, $\rho > 0$ Subproblems) -/

section AlgoEq14Subproblems

/-- Finite-dimensional convex dual value for `Ω_g(t)` on `groupCell m σ s x T j` substituting
the closed-form piece `innerPieceAt (cellPiece m σ s x T j l)` on active modes (`algo:eq14 algo1`).
-/
noncomputable def algoEq14CellDualVal {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (ρ b q T : ℝ) (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (t : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
    IsOmegaDualFeasible
      (fun l ↦ if x l then innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t
        else 0)
      pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
      z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) (boolIndicator true) ρ μ τ lam α β}

lemma algoEq14CellDualVal_def {L : ℕ} (m σ s pHat : Fin L → ℝ) (x : Fin L → Bool)
    (ρ b q T : ℝ) (j : Fin ((groupBreakpointSet m σ s x T).card - 1)) (t : ℝ) :
    algoEq14CellDualVal m σ s pHat x ρ b q T j t =
      sInf {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible
          (fun l ↦ if x l then innerPieceAt (cellPiece m σ s x T j l) (m l) (σ l) (s l) b q t
            else 0)
          pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
          z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) (boolIndicator true) ρ
            μ τ lam α β} := by
  unfold algoEq14CellDualVal; rfl

/-- Inactive-mode invariance of the Theorem 2 dual infimum: `omegaDualObj` does not penalize
`lam l` when `x l = false`, so modifying `v l` on inactive modes leaves the infimal dual value
unchanged. -/
theorem sInf_omegaDual_eq_of_active_eq {L : ℕ} {pHat v₁ v₂ : Fin L → ℝ} {x : Fin L → Bool}
    (y ρ : ℝ) (hact : ∀ l, x l = true → v₁ l = v₂ l) :
    sInf {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible v₁ pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
          z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) y ρ μ τ lam α β} =
      sInf {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible v₂ pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
          z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) y ρ μ τ lam α β} := by
  have hmem : ∀ (u₁ u₂ : Fin L → ℝ), (∀ l, x l = true → u₁ l = u₂ l) →
      {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible u₁ pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
          z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) y ρ μ τ lam α β} ⊆
      {z : ℝ | ∃ (μ τ : ℝ) (lam α β : Fin L → ℝ),
        IsOmegaDualFeasible u₂ pHat (fun l ↦ boolIndicator (x l)) μ τ lam α β ∧
          z = omegaDualObj pHat (fun l ↦ boolIndicator (x l)) y ρ μ τ lam α β} := by
    rintro u₁ u₂ hu _ ⟨μ, τ, lam, α, β, hfeas, rfl⟩
    let S := ∑ k : Fin L, boolIndicator (x k) * pHat k
    let lam' : Fin L → ℝ := fun l ↦
      if x l then lam l else max 0 (u₂ l - (μ + (α l - β l) * S))
    refine ⟨μ, τ, lam', α, β, ?_, ?_⟩
    · rw [isOmegaDualFeasible_iff] at hfeas ⊢
      refine ⟨fun l ↦ ?_, hfeas.2.1, hfeas.2.2.1, fun l ↦ ?_, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩
      · by_cases hl : x l = true
        · simp only [lam', hl, ↓reduceIte]; rw [← hu l hl]; exact hfeas.1 l
        · have hlf : x l = false := Bool.eq_false_iff.mpr hl
          simp only [lam', hlf, Bool.false_eq_true, ↓reduceIte]
          change u₂ l ≤ μ + max 0 (u₂ l - (μ + (α l - β l) * S)) + (α l - β l) * S
          linarith [le_max_right 0 (u₂ l - (μ + (α l - β l) * S))]
      · by_cases hl : x l = true
        · simp only [lam', hl, ↓reduceIte]; exact hfeas.2.2.2.1 l
        · have hlf : x l = false := Bool.eq_false_iff.mpr hl
          simp only [lam', hlf, Bool.false_eq_true, ↓reduceIte]; exact le_max_left _ _
    · rw [omegaDualObj_def, omegaDualObj_def]
      congr 2; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : x l = true
      · simp [lam', hl]
      · have hlf : x l = false := Bool.eq_false_iff.mpr hl
        simp [hlf]
  exact congrArg sInf
    (Set.Subset.antisymm (hmem v₁ v₂ hact) (hmem v₂ v₁ fun l hl ↦ (hact l hl).symm))

/-- Pointwise equivalence $\Omega_g(t) = \mathrm{algoEq14CellDualVal}_j(t)$ on cell `j`
(`algo:eq14 algo1`). -/
theorem algo_eq14_algo1_cell_eq {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {ρ b q T : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (j : Fin ((groupBreakpointSet m σ s x T).card - 1))
    {t : ℝ} (ht : t ∈ groupCell m σ s x T j) :
    groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t =
      algoEq14CellDualVal m σ s pHat x ρ b q T j t := by
  obtain ⟨l₀, hl₀⟩ := exists_true_of_sum_nominal_pos hS
  have hne : (modeVariationSet pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator true) ρ).Nonempty :=
    nonempty_modeVariationSet_of_binary hpHat hρ (fun _ ↦ boolIndicator_eq_zero_or_one _)
      (Or.inr ⟨rfl, l₀, by simp [hl₀]⟩)
  rw [groupWorstCaseCost_eq_sInf_omegaDualObj _ _ _ _ _ _ _ _ _ _ _ hne,
    algoEq14CellDualVal_def]
  refine sInf_omegaDual_eq_of_active_eq _ ρ fun l hl ↦ ?_
  simp only [hl, ↓reduceIte]
  have ht0 : 0 ≤ t := (groupCell_subset_Icc m σ s x hT j ht).1
  rw [innerModeCost_eq_closedForm_Ici (hfeas l hl) hb hq ht0,
    closedFormInnerCost_eq_innerPieceAt_of_mem_groupCell hfeas hT j hl ht]

/-- **Algorithm 3 (`algo:eq14 algo1`) exact subproblem decomposition**: for `ρ ≥ 0` and `0 < T`,
`Ω_g` attains its minimum on `[0, T]`, and $\min_{t \in [0, T]} \Omega_g(t) =
\min_j \min_{t \in \mathcal{T}_j} \mathrm{algoEq14CellDualVal}_j(t)$. -/
theorem algo_eq14_algo1_exact_min {L : ℕ} {m σ s pHat : Fin L → ℝ} {x : Fin L → Bool}
    (hpHat : ∀ l, 0 ≤ pHat l) (hS : 0 < ∑ k : Fin L, boolIndicator (x k) * pHat k)
    (hfeas : ∀ l, x l = true → IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {ρ b q T : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 < T) :
    let card := (groupBreakpointSet m σ s x T).card
    have hpos : 0 < card - 1 := by
      have := two_le_card_groupBreakpointSet m σ s x hT; omega
    (∃ tStar ∈ Set.Icc 0 T,
      IsMinOn (groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q) (Set.Icc 0 T) tStar) ∧
    sInf ((groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q) '' Set.Icc 0 T) =
      Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun j : Fin (card - 1) ↦
        sInf ((algoEq14CellDualVal m σ s pHat x ρ b q T j) '' groupCell m σ s x T j)) := by
  intro card hpos
  obtain ⟨l₀, hl₀⟩ := exists_true_of_sum_nominal_pos hS
  have hne : (modeVariationSet pHat (fun l ↦ boolIndicator (x l))
      (boolIndicator true) ρ).Nonempty :=
    nonempty_modeVariationSet_of_binary hpHat hρ (fun _ ↦ boolIndicator_eq_zero_or_one _)
      (Or.inr ⟨rfl, l₀, by simp [hl₀]⟩)
  have hU : ∀ l, boolIndicator (x l) ≠ 0 →
      (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty := fun l hx ↦ by
    have hxt : x l = true := by
      cases hxl : x l
      · simp [hxl] at hx
      · rfl
    exact ⟨twoPointModeMeasure (m l) (σ l) (s l),
      twoPointModeMeasure_mem_modeAmbiguitySet_Ici (hfeas l hxt)⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    exists_isMinOn_groupWorstCaseCost_Icc (Ξ := Set.Ici 0) (m := m) (σ := σ) (s := s)
      (pHat := pHat) (x := fun l ↦ boolIndicator (x l)) (y := boolIndicator true) (ρ := ρ)
      hb hq hT.le hne hU
  refine ⟨⟨t₀, ht₀_mem, ht₀_min⟩, ?_⟩
  have hbdd : BddBelow ((groupWorstCaseCost (Set.Ici 0) m σ s pHat
      (fun l ↦ boolIndicator (x l)) (boolIndicator true) ρ b q) '' Set.Icc 0 T) :=
    ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact ht₀_min ht⟩
  have hinf_eq : sInf ((groupWorstCaseCost (Set.Ici 0) m σ s pHat
      (fun l ↦ boolIndicator (x l)) (boolIndicator true) ρ b q) '' Set.Icc 0 T) =
      groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t₀ :=
    le_antisymm (csInf_le hbdd (Set.mem_image_of_mem _ ht₀_mem))
      (le_csInf ((Set.nonempty_Icc.mpr hT.le).image _) fun _ ⟨_, ht, heq⟩ ↦ heq ▸ ht₀_min ht)
  have hcell_ne : ∀ j : Fin (card - 1), (groupCell m σ s x T j).Nonempty :=
    fun j ↦ nonempty_groupCell m σ s x T j
  have hcell_le : ∀ j : Fin (card - 1),
      groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t₀ ≤
        sInf ((algoEq14CellDualVal m σ s pHat x ρ b q T j) '' groupCell m σ s x T j) := fun j ↦ by
    refine le_csInf ((hcell_ne j).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [← algo_eq14_algo1_cell_eq hpHat hS hfeas hρ hb hq hT.le j ht]
    exact ht₀_min (groupCell_subset_Icc m σ s x hT.le j ht)
  rw [hinf_eq]
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ hcell_le j) ?_
  have ht₀_union : t₀ ∈ ⋃ j : Fin (card - 1), groupCell m σ s x T j := by
    rw [iUnion_groupCell_eq_Icc m σ s x hT]; exact ht₀_mem
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ht₀_union
  have hcell_bdd : BddBelow ((algoEq14CellDualVal m σ s pHat x ρ b q T j₀) ''
      groupCell m σ s x T j₀) :=
    ⟨groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (x l))
        (boolIndicator true) ρ b q t₀, by
      rintro _ ⟨t, ht, rfl⟩
      rw [← algo_eq14_algo1_cell_eq hpHat hS hfeas hρ hb hq hT.le j₀ ht]
      exact ht₀_min (groupCell_subset_Icc m σ s x hT.le j₀ ht)⟩
  refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
  rw [algo_eq14_algo1_cell_eq hpHat hS hfeas hρ hb hq hT.le j₀ hj₀]
  exact csInf_le hcell_bdd (Set.mem_image_of_mem _ hj₀)

end AlgoEq14Subproblems

end Papers.arxiv_2510_10953
