module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19681.BipartiteConstrained
public import Papers.arxiv_2510_19681.ShiftedSplitReduction
public import Papers.arxiv_2510_19681.SplitDecomposition

import Papers.arxiv_2510_19681.Appendix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split-Graph Case 1 Bound and Asymptotic Cherry Density Bridge

First Zagreb index upper bound for Case 1 ($\omega_1 < n / 2$) of the clean shifted split-graph
extremal reduction and the general asymptotic cherry-density bridge passing $O(n^3)$ Zagreb bounds
to `asymptoticCherryDensity`, formalized under standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* **Clean shifted split set and threshold extrema**: `cleanShiftedSplitSet`,
  `cleanShiftedSplitSet_def`, `mem_cleanShiftedSplitSet_iff`, `cleanShiftedSplitSet_nonempty`,
  `minCleanOmega`, `minCleanOmega_def`, `maxCleanOmega`, `maxCleanOmega_def`,
  `minCleanOmega_le_omegaThreshold`, `omegaThreshold_le_maxCleanOmega`,
  `exists_cleanShiftedSplit_omegaThreshold_eq_min`,
  `exists_cleanShiftedSplit_omegaThreshold_eq_max`, `minCleanOmega_le_maxCleanOmega`.
* **Case 1 extremal Zagreb bound**: `firstZagrebIndex_le_of_minCleanOmega_case1`.
* **Asymptotic bridge**: `abs_two_mul_floor_choose_two_sub_le`,
  `asymptoticCherryDensity_le_of_eventually_zagreb_div_cube`.

## Source correspondence

Corresponds to Section 4 Case 1 and Section 5 Case 1
(`Star_main_revision.tex`, lines 840--949 and 1146--1151):
`\label{EQ:Z_{1}(G)_equals_Z_{1}(B_1)}`, `\label{EQ:Z_{1}(G)-B2-omega1}`, and
`\label{EQ:alpha-calculation-w_1-Z_1(G)}`
(`arXiv:2510.19681`).

## Formalization Notes

None in the Case 1 bounds and asymptotic bridge formalized in this module.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Clean Shifted Split Set and Clique Threshold Extrema -/

/-- Set of clean shifted split extremal graphs in `extremalGraphFamily n m l k`. -/
def cleanShiftedSplitSet (n m l k : ℕ) : Set (SimpleGraph (Fin n)) :=
  {G | IsCleanShiftedSplit n m l k G}

/-- Definitional unfolding of `cleanShiftedSplitSet`. -/
theorem cleanShiftedSplitSet_def (n m l k : ℕ) :
    cleanShiftedSplitSet n m l k = {G | IsCleanShiftedSplit n m l k G} := by rfl

/-- Membership characterization for `cleanShiftedSplitSet`. -/
@[simp, grind =]
theorem mem_cleanShiftedSplitSet_iff {n m l k : ℕ} {G : SimpleGraph (Fin n)} :
    G ∈ cleanShiftedSplitSet n m l k ↔ IsCleanShiftedSplit n m l k G := by rfl

/-- Nonemptiness of `cleanShiftedSplitSet n m l k` from `exists_cleanShiftedSplit`. -/
theorem cleanShiftedSplitSet_nonempty {n m l k : ℕ} (hl : l ≤ n)
    (hne : (constrainedGraphFamily n m l k).Nonempty)
    (hω : ∀ G ∈ extremalGraphFamily n m l k, IsOrderedConstrained n m l k G →
      k ≤ omegaThreshold n l G) :
    (cleanShiftedSplitSet n m l k).Nonempty := by
  obtain ⟨G, _, hG⟩ := exists_cleanShiftedSplit hl hne hω
  exact ⟨G, hG⟩

/-- Minimum clique-prefix threshold $\omega_1$ among graphs in `cleanShiftedSplitSet n m l k`
(`0` when empty). -/
noncomputable def minCleanOmega (n m l k : ℕ) : ℕ :=
  sInf (omegaThreshold n l '' cleanShiftedSplitSet n m l k)

/-- Definitional unfolding of `minCleanOmega`. -/
theorem minCleanOmega_def (n m l k : ℕ) :
    minCleanOmega n m l k = sInf (omegaThreshold n l '' cleanShiftedSplitSet n m l k) := by rfl

/-- Maximum clique-prefix threshold $\omega_2$ among graphs in `cleanShiftedSplitSet n m l k`
(`0` when empty). -/
noncomputable def maxCleanOmega (n m l k : ℕ) : ℕ :=
  sSup (omegaThreshold n l '' cleanShiftedSplitSet n m l k)

/-- Definitional unfolding of `maxCleanOmega`. -/
theorem maxCleanOmega_def (n m l k : ℕ) :
    maxCleanOmega n m l k = sSup (omegaThreshold n l '' cleanShiftedSplitSet n m l k) := by rfl

/-- Every graph in `cleanShiftedSplitSet` satisfies `minCleanOmega ≤ omegaThreshold`. -/
theorem minCleanOmega_le_omegaThreshold {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ cleanShiftedSplitSet n m l k) :
    minCleanOmega n m l k ≤ omegaThreshold n l G :=
  Nat.sInf_le (Set.mem_image_of_mem _ hG)

/-- Every graph in `cleanShiftedSplitSet` satisfies `omegaThreshold ≤ maxCleanOmega`. -/
theorem omegaThreshold_le_maxCleanOmega {n m l k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ cleanShiftedSplitSet n m l k) :
    omegaThreshold n l G ≤ maxCleanOmega n m l k := by
  have hbdd : BddAbove (omegaThreshold n l '' cleanShiftedSplitSet n m l k) :=
    ⟨n, fun _ ⟨H, _, hH⟩ ↦ hH ▸ (omegaThreshold_le n l H).trans (Nat.sub_le n l)⟩
  exact le_csSup hbdd (Set.mem_image_of_mem _ hG)

/-- Attainment of `minCleanOmega` when `cleanShiftedSplitSet n m l k` is nonempty. -/
theorem exists_cleanShiftedSplit_omegaThreshold_eq_min {n m l k : ℕ}
    (hne : (cleanShiftedSplitSet n m l k).Nonempty) :
    ∃ G ∈ cleanShiftedSplitSet n m l k, omegaThreshold n l G = minCleanOmega n m l k :=
  (Set.mem_image _ _ _).mp (Nat.sInf_mem (hne.image (omegaThreshold n l)))

/-- Attainment of `maxCleanOmega` when `cleanShiftedSplitSet n m l k` is nonempty. -/
theorem exists_cleanShiftedSplit_omegaThreshold_eq_max {n m l k : ℕ}
    (hne : (cleanShiftedSplitSet n m l k).Nonempty) :
    ∃ G ∈ cleanShiftedSplitSet n m l k, omegaThreshold n l G = maxCleanOmega n m l k := by
  have hbdd : BddAbove (omegaThreshold n l '' cleanShiftedSplitSet n m l k) :=
    ⟨n, fun _ ⟨H, _, hH⟩ ↦ hH ▸ (omegaThreshold_le n l H).trans (Nat.sub_le n l)⟩
  exact (Set.mem_image _ _ _).mp (Nat.sSup_mem (hne.image (omegaThreshold n l)) hbdd)

/-- Order relation `minCleanOmega n m l k ≤ maxCleanOmega n m l k`. -/
theorem minCleanOmega_le_maxCleanOmega (n m l k : ℕ) :
    minCleanOmega n m l k ≤ maxCleanOmega n m l k := by
  by_cases hne : (cleanShiftedSplitSet n m l k).Nonempty
  · obtain ⟨G, hG, hmin⟩ := exists_cleanShiftedSplit_omegaThreshold_eq_min hne
    exact hmin ▸ omegaThreshold_le_maxCleanOmega hG
  · rw [minCleanOmega_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Nat.sInf_empty]
    exact Nat.zero_le _

/-! ### 2. Split-Bipartite Replacement and Case 1 Zagreb Bound -/

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ r 1
    rw [hstep, mul_add, ih]
    rcases r with _ | t <;> simp
    ring

private lemma splitCrossBipartiteLeft_props {n m l k c : ℕ} (hl : l ≤ n) (hc : c ≤ n - l)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_ord : IsOrderedConstrained n m l k G)
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    let hc_n : c ≤ n := hc.trans (Nat.sub_le n l)
    let B := splitCrossBipartiteLeft c hc_n G
    B ∈ constrainedBipartiteFamily (n - c) c l k #B.edgeFinset ∧
      m = c.choose 2 + #B.edgeFinset ∧
      k * l ≤ #B.edgeFinset ∧
      #B.edgeFinset ≤ c * (n - c) := by
  intro hc_n B
  have hbip := isBipartiteWith_splitCrossBipartiteLeft c hc_n G
  obtain ⟨hmG, _, hI_min, _, _⟩ := isOrderedConstrained_iff_degree.mp hG_ord
  let I_B : Finset (Fin (n - c)) := Finset.univ.filter fun i : Fin (n - c) ↦ n - l - c ≤ i.1
  have hI_card : #I_B = l := by
    have h := card_fin_ge (n := n - c) (a := n - l - c) (by omega)
    rw [show (n - c) - (n - l - c) = l by omega] at h
    exact h
  have hI_deg : ∀ i ∈ I_B, k ≤ B.degree (.inl i) := by
    intro i hi
    have hi_ge : n - l - c ≤ i.1 := (Finset.mem_filter.mp hi).2
    let u : Fin n := ⟨c + i.1, by have := i.isLt; omega⟩
    rw [← degree_split_ge_left hc_n hind i]
    exact hI_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u]; omega⟩)
  have hB_mem : B ∈ constrainedBipartiteFamily (n - c) c l k #B.edgeFinset :=
    mem_constrainedBipartiteFamily_iff_degree.mpr ⟨hbip, rfl, I_B, hI_card, hI_deg⟩
  have hm_eq : m = c.choose 2 + #B.edgeFinset :=
    hmG.symm.trans (card_edgeFinset_eq_choose_two_add_splitCrossBipartiteLeft hc_n hclq hind)
  have hkl_m : k * l ≤ #B.edgeFinset := by
    calc
      k * l = ∑ _ ∈ I_B, k := by rw [Finset.sum_const, hI_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I_B, B.degree (.inl i) := Finset.sum_le_sum hI_deg
      _ ≤ ∑ i : Fin (n - c), B.degree (.inl i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = #B.edgeFinset := sum_left_degrees_eq_edges hbip
  have hm_ub : #B.edgeFinset ≤ c * (n - c) :=
    (card_edgeFinset_le_mul hbip).trans_eq (mul_comm _ _)
  exact ⟨hB_mem, hm_eq, hkl_m, hm_ub⟩

private lemma bipartite_extremal_replacement_of_split {n m l k c : ℕ} (hl : l ≤ n)
    (hc : c ≤ n - l) (hsr : c ≤ n - c) (hkl : k ≤ l) (hc1 : 1 ≤ c) (hkc : k + 1 ≤ c)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_ext : G ∈ extremalGraphFamily n m l k)
    (hG_ord : IsOrderedConstrained n m l k G)
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    let hc_n : c ≤ n := hc.trans (Nat.sub_le n l)
    let m_B := #(splitCrossBipartiteLeft c hc_n G).edgeFinset
    m_B ≤ (c - 1) * (n - c) →
      ∃ G' ∈ cleanShiftedSplitSet n m l k,
        omegaThreshold n l G' = c ∧
        (m_B < (c - 1) * (n - c) → ∀ u : Fin n, n - l ≤ u.1 → ¬ G'.Adj u ⟨c - 1, by omega⟩) := by
  classical
  intro hc_n m_B hmB_le
  let B := splitCrossBipartiteLeft c hc_n G
  let r := n - c
  let s := c
  obtain ⟨hB_mem, hm_eq, hkl_m, hm_ub⟩ :=
    splitCrossBipartiteLeft_props hl hc hG_ord hclq hind
  rw [mul_comm] at hm_ub
  have hlr : l ≤ r := by omega
  have hks : k ≤ s := by omega
  have hr_pos : 0 < r := by omega
  let K_star : SimpleGraph (Fin r ⊕ Fin s) :=
    if m_B ≤ r * k then
      if k + l ≤ r then bipartiteExtremalB1 r s m_B l k
      else bipartiteExtremalB2 r s m_B l k
    else bipartiteQuasiStar r s m_B
  have hK_cases :
      (m_B ≤ r * k ∧ k + l ≤ r ∧ K_star = bipartiteExtremalB1 r s m_B l k) ∨
      (m_B ≤ r * k ∧ ¬ k + l ≤ r ∧ K_star = bipartiteExtremalB2 r s m_B l k) ∨
      (¬ m_B ≤ r * k ∧ K_star = bipartiteQuasiStar r s m_B) := by
    dsimp [K_star]
    by_cases hm_rk : m_B ≤ r * k
    · by_cases hklr : k + l ≤ r
      · exact Or.inl ⟨hm_rk, hklr, by simp [hm_rk, hklr]⟩
      · exact Or.inr (Or.inl ⟨hm_rk, hklr, by simp [hm_rk, hklr]⟩)
    · exact Or.inr (Or.inr ⟨hm_rk, by simp [hm_rk]⟩)
  have hB_le_K := firstZagrebIndex_le_bipartiteConstrained_left hB_mem hsr hkl
  have hK_no_inl : ∀ i₁ i₂ : Fin r, ¬ K_star.Adj (.inl i₁) (.inl i₂) := by
    intro i₁ i₂
    rcases hK_cases with ⟨_, _, hK_eq⟩ | ⟨_, _, hK_eq⟩ | ⟨_, hK_eq⟩ <;> rw [hK_eq] <;> simp
  have hK_no_inr : ∀ j₁ j₂ : Fin s, ¬ K_star.Adj (.inr j₁) (.inr j₂) := by
    intro j₁ j₂
    rcases hK_cases with ⟨_, _, hK_eq⟩ | ⟨_, _, hK_eq⟩ | ⟨_, hK_eq⟩ <;> rw [hK_eq] <;> simp
  have hK_edges : #K_star.edgeFinset = m_B := by
    rcases hK_cases with ⟨hm_rk, _, hK_eq⟩ | ⟨hm_rk, _, hK_eq⟩ | ⟨_, hK_eq⟩
    · rw [card_edgeFinset_congr_eq hK_eq]
      exact card_edgeFinset_bipartiteExtremalB1 hlr hks hkl_m hm_rk
    · rw [card_edgeFinset_congr_eq hK_eq]
      exact card_edgeFinset_bipartiteExtremalB2 hlr hks hkl_m hm_rk
    · rw [card_edgeFinset_congr_eq hK_eq]
      exact card_edgeFinset_bipartiteQuasiStar hm_ub
  have hK_Z_le : B.firstZagrebIndex ≤ K_star.firstZagrebIndex := by
    rcases hK_cases with ⟨hm_rk, hklr, hK_eq⟩ | ⟨hm_rk, hklr, hK_eq⟩ | ⟨hm_rk, hK_eq⟩
    · dsimp [r, m_B] at hm_rk hklr
      simp only [hm_rk, hklr, ↓reduceIte] at hB_le_K
      exact hB_le_K.trans_eq (firstZagrebIndex_congr_eq hK_eq.symm)
    · dsimp [r, m_B] at hm_rk hklr
      simp only [hm_rk, hklr, ↓reduceIte] at hB_le_K
      exact hB_le_K.trans_eq (firstZagrebIndex_congr_eq hK_eq.symm)
    · dsimp [r, m_B] at hm_rk
      simp only [hm_rk, ↓reduceIte] at hB_le_K
      exact hB_le_K.trans_eq (firstZagrebIndex_congr_eq hK_eq.symm)
  let I_K : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.1 < l
  have hIK_card : #I_K = l := card_fin_lt hlr
  have hIK_deg : ∀ i ∈ I_K, k ≤ K_star.degree (.inl i) := by
    intro i hi
    have hil : i.1 < l := (Finset.mem_filter.mp hi).2
    rcases hK_cases with ⟨_, _, hK_eq⟩ | ⟨_, _, hK_eq⟩ | ⟨hm_rk, hK_eq⟩
    · rw [degree_congr_eq hK_eq (.inl i), degree_bipartiteExtremalB1_inl_of_lt hlr hks hil]
    · rw [degree_congr_eq hK_eq (.inl i), degree_bipartiteExtremalB2_inl_of_lt hlr hks hil]
    · rw [degree_congr_eq hK_eq (.inl i), degree_bipartiteQuasiStar_inl hm_ub i]
      have hk_div : k ≤ m_B / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by linarith)
      dsimp [m_B, r] at hk_div
      split_ifs <;> omega
  let G_star := splitAssembleLeft c hc_n K_star
  have hG_star_mem : G_star ∈ constrainedGraphFamily n m l k :=
    mem_constrainedGraphFamily_splitAssembleLeft hc_n hK_no_inl hK_no_inr
      (by rw [hK_edges, ← hm_eq]) hIK_card hIK_deg
  have hZ_G_le : G.firstZagrebIndex ≤ G_star.firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteLeft hc_n hclq hind,
      firstZagrebIndex_splitAssembleLeft c hc_n hK_no_inl hK_no_inr, hK_edges,
      (isOrderedConstrained_iff_degree.mp hG_ord).1, hm_eq, Nat.cast_add, add_sub_cancel_left]
    linarith
  have hG_star_ext : G_star ∈ extremalGraphFamily n m l k :=
    mem_extremalGraphFamily_of_le hG_ext hG_star_mem hZ_G_le
  let I₀ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ c ≤ u.1 ∧ u.1 < c + l
  have hI₀_sub : ∀ u ∈ I₀, c ≤ u.1 := fun u hu ↦ (Finset.mem_filter.mp hu).2.1
  have hI₀_card : #I₀ = l := by
    have h := card_fin_Ico (n := n) (a := c) (b := c + l) (Nat.le_add_right c l) (by omega)
    simpa [Nat.add_sub_cancel_left] using h
  have hI₀_deg : ∀ u ∈ I₀, k ≤ G_star.degree u := by
    intro u hu
    obtain ⟨hcu, hucl⟩ := (Finset.mem_filter.mp hu).2
    let i : Fin r := ⟨u.1 - c, by have := u.isLt; omega⟩
    have hueq : u = ⟨c + i.1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hdeg_eq : G_star.degree u = K_star.degree (.inl i) := by
      rw [hueq, degree_split_ge_left hc_n (isIndepSet_splitAssembleLeft c hc_n K_star) i]
      exact degree_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc_n hK_no_inl hK_no_inr)
        (.inl i)
    rw [hdeg_eq]
    exact hIK_deg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩)
  obtain ⟨G', _, hG'_clean, hG'_ω, hG'_no_adj⟩ :=
    exists_cleanShiftedSplit_of_split hl hc hG_star_ext
      (isClique_splitAssembleLeft c hc_n K_star)
      (isIndepSet_splitAssembleLeft c hc_n K_star) hI₀_sub hI₀_card hI₀_deg
  have hw_lt : ∀ w ∈ (Finset.univ.filter fun x : Fin n ↦ c ≤ x.1) \ I₀, G_star.degree w < c := by
    intro w hw
    have hcw : c ≤ w.1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    let i : Fin r := ⟨w.1 - c, by have := w.isLt; omega⟩
    have hweq : w = ⟨c + i.1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hdeg_eq : G_star.degree w = K_star.degree (.inl i) := by
      rw [hweq, degree_split_ge_left hc_n (isIndepSet_splitAssembleLeft c hc_n K_star) i]
      exact degree_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc_n hK_no_inl hK_no_inr)
        (.inl i)
    rw [hdeg_eq]
    rcases hK_cases with ⟨_, _, hK_eq⟩ | ⟨_, _, hK_eq⟩ | ⟨_, hK_eq⟩
    · rw [degree_congr_eq hK_eq (.inl i)]
      have hle := degree_bipartiteExtremalB1_inl_le (m := m_B) (l := l) hks i
      omega
    · rw [degree_congr_eq hK_eq (.inl i)]
      have hle := degree_bipartiteExtremalB2_inl_le (m := m_B) (l := l) hks i
      omega
    · rw [degree_congr_eq hK_eq (.inl i), degree_bipartiteQuasiStar_inl hm_ub i]
      rcases eq_or_lt_of_le hmB_le with hmeq | hmlt
      · have hmod : m_B % r = 0 := by rw [hmeq, mul_comm]; exact Nat.mul_mod_right r (c - 1)
        have hdiv : m_B / r = c - 1 := by
          rw [hmeq, mul_comm]; exact Nat.mul_div_right (c - 1) hr_pos
        rw [hmod, hdiv]
        simp only [Nat.not_lt_zero, ↓reduceIte]
        omega
      · have hdiv_lt : m_B / r < c - 1 := Nat.div_lt_of_lt_mul (by linarith)
        dsimp [m_B, r] at hdiv_lt
        split_ifs <;> omega
  have hnot_ex : ¬ ∃ w ∈ (Finset.univ.filter fun x : Fin n ↦ c ≤ x.1) \ I₀,
      G_star.degree w = c := by
    rintro ⟨w, hw, hweq⟩
    have := hw_lt w hw
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_ex)] at hG'_ω
  refine ⟨G', hG'_clean, hG'_ω, fun hmB_lt ↦ ?_⟩
  let v₀ : Fin n := ⟨c - 1, by omega⟩
  let j₀ : Fin s := ⟨c - 1, by omega⟩
  have hv₀_deg_split :
      G_star.degree v₀ = (c - 1) + K_star.degree (.inr j₀) := by
    have hv₀_eq : v₀ = ⟨j₀.1, by have := j₀.isLt; omega⟩ := rfl
    rw [hv₀_eq, degree_split_lt_left hc_n (isClique_splitAssembleLeft c hc_n K_star)
      (isIndepSet_splitAssembleLeft c hc_n K_star) j₀]
    congr 1
    exact degree_congr_eq (splitCrossBipartiteLeft_splitAssembleLeft c hc_n hK_no_inl hK_no_inr)
      (.inr j₀)
  have hK_j₀_zero : K_star.degree (.inr j₀) = 0 := by
    rcases hK_cases with ⟨_, _, hK_eq⟩ | ⟨_, _, hK_eq⟩ | ⟨_, hK_eq⟩
    · rw [degree_congr_eq hK_eq (.inr j₀), ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro (i | j) hu
      · rw [SimpleGraph.mem_neighborFinset, bipartiteExtremalB1_adj_inr_inl] at hu
        have := hu.1
        dsimp [j₀] at this
        omega
      · exact not_bipartiteExtremalB1_adj_inr_inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
    · rw [degree_congr_eq hK_eq (.inr j₀), ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      rintro (i | j) hu
      · rw [SimpleGraph.mem_neighborFinset, bipartiteExtremalB2_adj_inr_inl] at hu
        rcases hu with ⟨hk0, ⟨_, hj⟩ | ⟨_, hj⟩⟩
        · dsimp [j₀] at hj; omega
        · have hmod := Nat.mod_lt (m_B - k * l) (Nat.pos_of_ne_zero hk0)
          dsimp [j₀] at hj; omega
      · exact not_bipartiteExtremalB2_adj_inr_inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)
    · rw [degree_congr_eq hK_eq (.inr j₀), degree_bipartiteQuasiStar_inr hr_pos j₀]
      have hdiv_lt : m_B / r < c - 1 := Nat.div_lt_of_lt_mul (by linarith)
      have hj₀_val : j₀.1 = c - 1 := rfl
      rw [hj₀_val,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_lt.mpr hdiv_lt.le)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdiv_lt.ne')]
  have hv₀_deg : G_star.degree v₀ = c - 1 := by omega
  exact hG'_no_adj hc1 hw_lt ⟨v₀, by dsimp [v₀]; omega, hv₀_deg⟩

private lemma zagreb_le_of_split_bounds {n m c m_B : ℕ} {ρ Z : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10)) (hn : 20 ≤ n)
    (hm_abs : |2 * (m : ℝ) - ρ * (n : ℝ) * (n - 1)| ≤ 2)
    (hc1 : 1 ≤ c) (hc2n : 2 * c ≤ n) (hm_eq : m = c.choose 2 + m_B)
    (hmB_lb : (c - 1) * (n - c) ≤ m_B) (hmB_ub : m_B ≤ c * (n - c))
    (hZ_le : Z ≤ (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 + 2 * ((c - 1 : ℕ) : ℝ) * (m_B : ℝ) +
      (n : ℝ) * (m_B : ℝ)) :
    Z ≤ (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2)) * (n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 := by
  rcases hρ with ⟨hρ₁, hρ₂⟩
  let N : ℝ := (n : ℝ)
  let C : ℝ := (c : ℝ)
  let u : ℝ := ((n - c : ℕ) : ℝ)
  have hN20 : (20 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hC1 : (1 : ℝ) ≤ C := by dsimp [C]; exact_mod_cast hc1
  have h2CN : 2 * C ≤ N := by dsimp [C, N]; exact_mod_cast hc2n
  have hcn : c ≤ n := by omega
  have hu_eq : u = N - C := by
    dsimp [u, N, C]
    exact Nat.cast_sub hcn
  have hu_lb : N / 2 ≤ u := by linarith only [hu_eq, h2CN]
  have hu_ub : u ≤ N := by linarith only [hu_eq, hC1]
  have hc_sub_cast : ((c - 1 : ℕ) : ℝ) = C - 1 := by
    dsimp [C]; simpa using Nat.cast_sub hc1
  have hmB_nonneg : (0 : ℝ) ≤ (m_B : ℝ) := Nat.cast_nonneg m_B
  have hmB_ubR : (m_B : ℝ) ≤ C * u := by dsimp [C, u]; exact_mod_cast hmB_ub
  have hZ_cubic : Z ≤ N ^ 3 - 2 * N * u ^ 2 + u ^ 3 := by
    have hsq_le : (C - 1) ^ 2 ≤ C ^ 2 := by
      have hdiff : C ^ 2 - (C - 1) ^ 2 = 2 * C - 1 := by ring
      linarith only [hdiff, hC1]
    have h1 : C * (C - 1) ^ 2 ≤ C ^ 3 := by
      calc
        C * (C - 1) ^ 2 ≤ C * C ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by linarith only [hC1])
        _ = C ^ 3 := by ring
    have h2 : (2 * (C - 1) + N) * (m_B : ℝ) ≤ (2 * C + N) * (C * u) := by
      have ha : 2 * (C - 1) + N ≤ 2 * C + N := by linarith only []
      have hb : 0 ≤ 2 * C + N := by linarith only [hC1, hN20]
      exact mul_le_mul ha hmB_ubR hmB_nonneg hb
    have h_id : C ^ 3 + (2 * C + N) * (C * u) = N ^ 3 - 2 * N * u ^ 2 + u ^ 3 := by
      rw [show C = N - u by linarith only [hu_eq]]
      ring
    have hZ_alg : Z ≤ C * (C - 1) ^ 2 + (2 * (C - 1) + N) * (m_B : ℝ) := by
      have hZ_le' := hZ_le
      rw [hc_sub_cast] at hZ_le'
      linarith only [hZ_le']
    linarith only [hZ_alg, h1, h2, h_id]
  have h2m_nat_lb : c * (c - 1) + 2 * ((c - 1) * (n - c)) ≤ 2 * m := by
    have h := two_mul_choose_two_eq_mul_pred c
    omega
  have h2m_nat_ub : 2 * m ≤ c * (c - 1) + 2 * (c * (n - c)) := by
    have h := two_mul_choose_two_eq_mul_pred c
    omega
  have h2m_lb : N ^ 2 - u ^ 2 - 2 * N ≤ 2 * (m : ℝ) := by
    have hcast : ((c * (c - 1) + 2 * ((c - 1) * (n - c)) : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast h2m_nat_lb
    have hrew : ((c * (c - 1) + 2 * ((c - 1) * (n - c)) : ℕ) : ℝ) =
        C * (C - 1) + 2 * (C - 1) * u := by
      push_cast [hc_sub_cast]
      dsimp [C, u]
      ring
    have h_alg : C * (C - 1) + 2 * (C - 1) * u - (N ^ 2 - u ^ 2 - 2 * N) = C := by
      rw [show C = N - u by linarith only [hu_eq]]
      ring
    linarith only [hcast, hrew, h_alg, hC1]
  have h2m_ub : 2 * (m : ℝ) ≤ N ^ 2 - u ^ 2 := by
    have hcast : 2 * (m : ℝ) ≤ ((c * (c - 1) + 2 * (c * (n - c)) : ℕ) : ℝ) := by
      exact_mod_cast h2m_nat_ub
    have hrew : ((c * (c - 1) + 2 * (c * (n - c)) : ℕ) : ℝ) = C * (C - 1) + 2 * C * u := by
      push_cast [hc_sub_cast]
      dsimp [C, u]
      ring
    have h_alg : N ^ 2 - u ^ 2 - (C * (C - 1) + 2 * C * u) = C := by
      rw [show C = N - u by linarith only [hu_eq]]
      ring
    linarith only [hcast, hrew, h_alg, hC1]
  obtain ⟨hm_abs_lo, hm_abs_hi⟩ := abs_le.mp hm_abs
  let s : ℝ := Real.sqrt (1 - ρ) * N
  have hs_sq : s ^ 2 = (1 - ρ) * N ^ 2 := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt (by linarith only [hρ₂])]
  have hsqrt_lb : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ρ) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith only [hρ₂]
  have hsqrt_ub : Real.sqrt (1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hρ₁])
  have hs_lb : N / 2 ≤ s := by
    have h := mul_le_mul_of_nonneg_right hsqrt_lb (by linarith only [hN20] : 0 ≤ N)
    dsimp [s]
    linarith only [h]
  have hs_ub : s ≤ N := by
    have h := mul_le_mul_of_nonneg_right hsqrt_ub (by linarith only [hN20] : 0 ≤ N)
    dsimp [s]
    linarith only [h]
  have hus_sq : |u ^ 2 - s ^ 2| ≤ 2 * N := by
    have hρN_lb : (17 / 25 : ℝ) * N ≤ ρ * N :=
      mul_le_mul_of_nonneg_right hρ₁ (by linarith only [hN20])
    have hρN_ub : ρ * N ≤ (7 / 10 : ℝ) * N :=
      mul_le_mul_of_nonneg_right hρ₂ (by linarith only [hN20])
    have hρ_id : ρ * N * (N - 1) = ρ * N ^ 2 - ρ * N := by ring
    have hs_id : s ^ 2 = N ^ 2 - ρ * N ^ 2 := by rw [hs_sq]; ring
    have hup : u ^ 2 - s ^ 2 ≤ 2 * N := by
      linarith only [h2m_ub, hm_abs_lo, hρN_ub, hρ_id, hs_id, hN20]
    have hlo : - (2 * N) ≤ u ^ 2 - s ^ 2 := by
      linarith only [h2m_lb, hm_abs_hi, hρN_lb, hρ_id, hs_id, hN20]
    exact abs_le.mpr ⟨hlo, hup⟩
  have hus_lin : |u - s| ≤ 2 := by
    have hdiff : (u + s) * |u - s| = |u ^ 2 - s ^ 2| := by
      rw [← abs_of_nonneg (by linarith only [hu_lb, hs_lb, hN20] : 0 ≤ u + s), ← abs_mul]
      congr 1
      ring
    have hN_mul : N * |u - s| ≤ N * 2 := by
      have h1 : N * |u - s| ≤ (u + s) * |u - s| :=
        mul_le_mul_of_nonneg_right (by linarith only [hu_lb, hs_lb]) (abs_nonneg _)
      linarith only [h1, hdiff, hus_sq]
    exact le_of_mul_le_mul_left hN_mul (by linarith only [hN20])
  have h_rpow : (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2)) * N ^ 3 =
      N ^ 3 - 2 * N * s ^ 2 + s ^ 3 := by
    rw [one_sub_rpow_three_div_two (by linarith only [hρ₂])]
    have hs3 : s ^ 3 = (1 - ρ) * Real.sqrt (1 - ρ) * N ^ 3 := by
      calc
        s ^ 3 = s ^ 2 * s := by ring
        _ = ((1 - ρ) * N ^ 2) * (Real.sqrt (1 - ρ) * N) := by rw [hs_sq]
        _ = (1 - ρ) * Real.sqrt (1 - ρ) * N ^ 3 := by ring
    rw [hs_sq, hs3]
    ring
  rw [h_rpow]
  have h_t1 : 2 * N * (s ^ 2 - u ^ 2) ≤ 4 * N ^ 2 := by
    have hs_diff : s ^ 2 - u ^ 2 ≤ 2 * N := by linarith only [(abs_le.mp hus_sq).1]
    calc
      2 * N * (s ^ 2 - u ^ 2) ≤ 2 * N * (2 * N) :=
        mul_le_mul_of_nonneg_left hs_diff (by linarith only [hN20])
      _ = 4 * N ^ 2 := by ring
  have h_t2 : u ^ 3 - s ^ 3 ≤ 6 * N ^ 2 := by
    have hfac : u ^ 3 - s ^ 3 = (u - s) * (u ^ 2 + u * s + s ^ 2) := by ring
    have hu0 : 0 ≤ u := by linarith only [hu_lb, hN20]
    have hs0 : 0 ≤ s := by linarith only [hs_lb, hN20]
    have hN0 : 0 ≤ N := by linarith only [hN20]
    have hsq_u : u ^ 2 ≤ N ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hu0 hu_ub
    have hsq_s : s ^ 2 ≤ N ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hs0 hs_ub
    have hus_prod : u * s ≤ N ^ 2 := by rw [sq]; exact mul_le_mul hu_ub hs_ub hs0 hN0
    have hsum_pos : 0 ≤ u ^ 2 + u * s + s ^ 2 := by positivity
    have hsub_ub : u - s ≤ 2 := (abs_le.mp hus_lin).2
    have hstep1 : (u - s) * (u ^ 2 + u * s + s ^ 2) ≤ 2 * (u ^ 2 + u * s + s ^ 2) :=
      mul_le_mul_of_nonneg_right hsub_ub hsum_pos
    linarith only [hfac, hstep1, hsq_u, hsq_s, hus_prod]
  linarith only [hZ_cubic, h_t1, h_t2]

/-- Case 1 extremal first Zagreb index bound (`2 * minCleanOmega n m l k < n`): for
$\rho \in [17/25, 7/10]$, $n \ge 20$, and $|2m - \rho n(n-1)| \le 2$,
$\phi(n, m, \ell, k) \le (2\rho - 1 + (1 - \rho)^{3/2}) n^3 + 10 n^2$. -/
theorem firstZagrebIndex_le_of_minCleanOmega_case1 {n m l k : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10)) (hn : 20 ≤ n)
    (hm_abs : |2 * (m : ℝ) - ρ * (n : ℝ) * (n - 1)| ≤ 2)
    (hne : (constrainedGraphFamily n m l k).Nonempty)
    (hclean_ne : (cleanShiftedSplitSet n m l k).Nonempty) (hl_ge_k : k ≤ l)
    (hclean_lb : ∀ G, IsCleanShiftedSplit n m l k G →
      k + 2 ≤ omegaThreshold n l G ∧ l + 1 ≤ omegaThreshold n l G)
    (hcase1 : 2 * minCleanOmega n m l k < n) :
    maxConstrainedZagreb n m l k ≤
      (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2)) * (n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 := by
  classical
  let ω₁ := minCleanOmega n m l k
  have hl : l ≤ n := le_of_constrainedGraphFamily_nonempty hne
  obtain ⟨G₀, hG₀_mem, hG₀_ω⟩ := exists_cleanShiftedSplit_omegaThreshold_eq_min hclean_ne
  have hG₀_clean : IsCleanShiftedSplit n m l k G₀ :=
    mem_cleanShiftedSplitSet_iff.mp hG₀_mem
  have hω₁_k2 : k + 2 ≤ ω₁ := by dsimp [ω₁]; rw [← hG₀_ω]; exact (hclean_lb G₀ hG₀_clean).1
  have hω₁_le : ω₁ ≤ n - l := by dsimp [ω₁]; rw [← hG₀_ω]; exact omegaThreshold_le n l G₀
  let v_last : Fin n := ⟨ω₁ - 1, by omega⟩
  let J : SimpleGraph (Fin n) → Finset (Fin n) := fun H ↦
    Finset.univ.filter fun u : Fin n ↦ n - l ≤ u.1 ∧ H.Adj u v_last
  let S : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun H : SimpleGraph (Fin n) ↦
      IsCleanShiftedSplit n m l k H ∧ omegaThreshold n l H = ω₁
  have hSne : S.Nonempty := ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀_clean, hG₀_ω⟩⟩
  obtain ⟨G, hG_S, hG_minJ⟩ := Finset.exists_min_image S (fun H ↦ #(J H)) hSne
  obtain ⟨_, hG_clean, hG_ω⟩ := Finset.mem_filter.mp hG_S
  have hG_ext : G ∈ extremalGraphFamily n m l k := hG_clean.mem_extremalGraphFamily
  have hG_ord : IsOrderedConstrained n m l k G := hG_clean.isOrderedConstrained
  have hZ_max : maxConstrainedZagreb n m l k = G.firstZagrebIndex :=
    (mem_extremalGraphFamily_iff.mp hG_ext).2.symm
  rw [hZ_max]
  by_cases hJ_empty : J G = ∅
  · let c : ℕ := ω₁ - 1
    have hc : c ≤ n - l := by omega
    have hc_n : c ≤ n := hc.trans (Nat.sub_le n l)
    have hsr : c ≤ n - c := by omega
    have hc1 : 1 ≤ c := by omega
    have hkc : k + 1 ≤ c := by omega
    have hno_I : ∀ u : Fin n, n - l ≤ u.1 →
        ¬ G.Adj u ⟨omegaThreshold n l G - 1, by
          have := omegaThreshold_le n l G; omega⟩ := by
      intro u hu hAdj
      have hv_eq : (⟨omegaThreshold n l G - 1, by
          have := omegaThreshold_le n l G; omega⟩ : Fin n) = v_last :=
        Fin.ext (by simp [v_last, hG_ω])
      have huJ : u ∈ J G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv_eq ▸ hAdj⟩
      rw [hJ_empty] at huJ
      exact Finset.notMem_empty u huJ
    have hclq : G.IsClique {x : Fin n | x.1 < c} := by
      intro x hx y hy hxy
      exact hG_clean.isClique_prefix (by dsimp at hx ⊢; omega) (by dsimp at hy ⊢; omega) hxy
    have hind : G.IsIndepSet {x : Fin n | c ≤ x.1} := by
      have hind0 := isIndepSet_pred_omegaThreshold_of_no_cross hl hG_clean (by omega) hno_I
      simpa [c, hG_ω] using hind0
    let B := splitCrossBipartiteLeft c hc_n G
    obtain ⟨_, hm_eq, _, hmB_ub⟩ := splitCrossBipartiteLeft_props hl hc hG_ord hclq hind
    have hmB_lb : (c - 1) * (n - c) ≤ #B.edgeFinset := by
      by_contra! hlt
      obtain ⟨G', hG'_mem, hG'_ω, _⟩ :=
        bipartite_extremal_replacement_of_split hl hc hsr hl_ge_k hc1 hkc hG_ext hG_ord hclq hind
          hlt.le
      have hle := minCleanOmega_le_omegaThreshold hG'_mem
      change ω₁ ≤ omegaThreshold n l G' at hle
      omega
    have hZ_le : G.firstZagrebIndex ≤
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
          2 * ((c - 1 : ℕ) : ℝ) * (#B.edgeFinset : ℝ) + (n : ℝ) * (#B.edgeFinset : ℝ) := by
      rw [firstZagrebIndex_eq_splitCrossBipartiteLeft hc_n hclq hind,
        (isOrderedConstrained_iff_degree.mp hG_ord).1, hm_eq, Nat.cast_add, add_sub_cancel_left]
      have hB_le := firstZagrebIndex_bipartite_le_add_mul_edges
        (isBipartiteWith_splitCrossBipartiteLeft c hc_n G)
      rw [Nat.cast_sub hc_n, sub_add_cancel] at hB_le
      linarith
    exact zagreb_le_of_split_bounds hρ hn hm_abs hc1 (by omega) hm_eq hmB_lb hmB_ub hZ_le
  · let c : ℕ := ω₁
    have hc : c ≤ n - l := hω₁_le
    have hc_n : c ≤ n := hc.trans (Nat.sub_le n l)
    have hsr : c ≤ n - c := by omega
    have hc1 : 1 ≤ c := by omega
    have hkc : k + 1 ≤ c := by omega
    have hclq : G.IsClique {x : Fin n | x.1 < c} := by
      simpa [c, hG_ω] using hG_clean.isClique_prefix
    have hind : G.IsIndepSet {x : Fin n | c ≤ x.1} := by
      simpa [c, hG_ω] using hG_clean.isIndepSet_suffix
    let B := splitCrossBipartiteLeft c hc_n G
    obtain ⟨_, hm_eq, _, hmB_ub⟩ := splitCrossBipartiteLeft_props hl hc hG_ord hclq hind
    have hmB_lb : (c - 1) * (n - c) ≤ #B.edgeFinset := by
      by_contra! hlt
      obtain ⟨G', hG'_mem, hG'_ω, hG'_noJ⟩ :=
        bipartite_extremal_replacement_of_split hl hc hsr hl_ge_k hc1 hkc hG_ext hG_ord hclq hind
          hlt.le
      have hG'_S : G' ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_cleanShiftedSplitSet_iff.mp hG'_mem, hG'_ω⟩
      have hJ'_empty : J G' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        obtain ⟨hu_ge, hAdj⟩ := (Finset.mem_filter.mp hu).2
        exact hG'_noJ hlt u hu_ge hAdj
      have hcard_le := hG_minJ G' hG'_S
      rw [hJ'_empty, Finset.card_empty, Nat.le_zero, Finset.card_eq_zero] at hcard_le
      exact hJ_empty hcard_le
    have hZ_le : G.firstZagrebIndex ≤
        (c : ℝ) * ((c - 1 : ℕ) : ℝ) ^ 2 +
          2 * ((c - 1 : ℕ) : ℝ) * (#B.edgeFinset : ℝ) + (n : ℝ) * (#B.edgeFinset : ℝ) := by
      rw [firstZagrebIndex_eq_splitCrossBipartiteLeft hc_n hclq hind,
        (isOrderedConstrained_iff_degree.mp hG_ord).1, hm_eq, Nat.cast_add, add_sub_cancel_left]
      have hB_le := firstZagrebIndex_bipartite_le_add_mul_edges
        (isBipartiteWith_splitCrossBipartiteLeft c hc_n G)
      rw [Nat.cast_sub hc_n, sub_add_cancel] at hB_le
      linarith
    exact zagreb_le_of_split_bounds hρ hn hm_abs hc1 (by omega) hm_eq hmB_lb hmB_ub hZ_le

/-! ### 3. Asymptotic Bridge to `asymptoticCherryDensity` -/

/-- Exact edge-rounding error bound for `m = ⌊ρ * n.choose 2⌋₊` when `0 ≤ ρ`:
`|2 * m - ρ * n * (n - 1)| ≤ 2`. -/
theorem abs_two_mul_floor_choose_two_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) :
    |2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) - ρ * (n : ℝ) * ((n : ℝ) - 1)| ≤ 2 := by
  have hx_nonneg : 0 ≤ ρ * (n.choose 2 : ℝ) := mul_nonneg hρ (Nat.cast_nonneg _)
  have hfloor_le : (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) ≤ ρ * (n.choose 2 : ℝ) :=
    Nat.floor_le hx_nonneg
  have hlt_floor : ρ * (n.choose 2 : ℝ) < (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hchoose_eq : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    rcases n with _ | k
    · simp
    · have hcast : ((2 * (k + 1).choose 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
        exact_mod_cast two_mul_choose_two_eq_mul_pred (k + 1)
      simpa [Nat.cast_add, Nat.cast_one] using hcast
  rw [abs_le]
  constructor <;> nlinarith

/-- Passing an eventual $O(n^3)$ upper bound on `maxConstrainedZagreb` to
`asymptoticCherryDensity`. -/
theorem asymptoticCherryDensity_le_of_eventually_zagreb_div_cube {ρ α β B C : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ᶠ n : ℕ in Filter.atTop,
      (constrainedGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
        ⌊β * (n : ℝ)⌋₊).Nonempty →
      maxConstrainedZagreb n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ ≤
        B * (n : ℝ) ^ 3 + C * (n : ℝ) ^ 2) :
    asymptoticCherryDensity ρ α β ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine asymptoticCherryDensity_le_of_eventually ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((3 * B + 3 * ε + C) / ε)
  filter_upwards [h, Filter.eventually_ge_atTop (max 3 N₀)] with n hn_zag hn_ge
  have hn3 : 3 ≤ n := le_trans (le_max_left 3 N₀) hn_ge
  have hnN₀ : N₀ ≤ n := le_trans (le_max_right 3 N₀) hn_ge
  by_cases hne : (constrainedGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊β * (n : ℝ)⌋₊).Nonempty
  · have hmul := mul_maxCherryDensity_eq_maxConstrainedZagreb_sub hn3 hne
    have hzag := hn_zag hne
    have hm_nonneg : (0 : ℝ) ≤ 2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) := by positivity
    have hN : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN₀
    have hεn : 3 * B + 3 * ε + C ≤ ε * (n : ℝ) := by
      have h1 : (3 * B + 3 * ε + C) / ε ≤ (n : ℝ) := hN₀.trans hN
      exact (div_le_iff₀' hε).mp h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
    have hpoly : B * (n : ℝ) ^ 3 + C * (n : ℝ) ^ 2 ≤
        (B + ε) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      have hdiff : (B + ε) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) -
          (B * (n : ℝ) ^ 3 + C * (n : ℝ) ^ 2) =
          (n : ℝ) ^ 2 * (ε * (n : ℝ) - (3 * B + 3 * ε + C)) + 2 * (B + ε) * (n : ℝ) := by
        ring
      have hterm1 : 0 ≤ (n : ℝ) ^ 2 * (ε * (n : ℝ) - (3 * B + 3 * ε + C)) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have hterm2 : 0 ≤ 2 * (B + ε) * (n : ℝ) := by positivity
      linarith
    have hprod_le :
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) *
          maxCherryDensity n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊β * (n : ℝ)⌋₊ ≤
          ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * (B + ε) := by
      linarith
    exact le_of_mul_le_mul_left hprod_le hden_pos
  · rw [maxCherryDensity_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty,
      Real.sSup_empty]
    linarith

end Papers.arxiv_2510_19681
