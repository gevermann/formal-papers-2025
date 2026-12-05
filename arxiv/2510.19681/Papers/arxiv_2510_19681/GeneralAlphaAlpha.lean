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

public import Papers.arxiv_2510_19681.SplitCaseOne

import Papers.arxiv_2510_19681.Appendix
import Papers.arxiv_2510_19681.LowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.4: Asymptotic Cherry Density for Equal Minimum-Degree Constraint ($\beta = \alpha$)

Exact determination of the asymptotic cherry ($S_2$) density $I(S_2, \rho, \alpha, \alpha)$ for
$\rho \in [17/25, 7/10]$ and $\alpha \in [17/100, 23/100]$, together with the clique-prefix
threshold lower bound $\omega(G) \ge \ell + n/50$ and Case 2 ($n \le 2\omega_1$) first Zagreb
index upper bound, formalized under standard Lean axioms (`arXiv:2510.19681`).

## Main declarations

* `omegaThreshold_alpha_alpha_lb`: lower bound $\ell + \lfloor n/50 \rfloor \le \omega(G)$ for
  degree-ordered extremal graphs in $\Phi(n, m, \ell, \ell)$.
* `firstZagrebIndex_le_alpha_alpha_case2`: Case 2 ($n \le 2 \omega_1$) extremal first Zagreb
  index upper bound $\phi(n, m, \ell, \ell) \le
  \bigl(\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\bigr) n^3 + 2000 n^2$.
* `asymptoticCherryDensity_eq_of_alpha_eq_beta`: Theorem 1.4, showing
  $I(S_2, \rho, \alpha, \alpha) = \alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}$ on
  $\rho \in [17/25, 7/10]$ and $\alpha \in [17/100, 23/100]$.

## Source correspondence

Corresponds to Section 1.1 (`Star_main_revision.tex`, lines
253--260) and Section 4 (lines 711--1047, using Appendix Lemmas
`\label{LEM:alpha-inequality-star-two-upper-bounds}` and `\label{Lem:Appe-calculation_1}`)
(`arXiv:2510.19681`).

## Formalization Notes

None in Theorem 1.4 and Section 4 of `arXiv:2510.19681`.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Clique-Prefix Threshold Lower Bound -/

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ r 1
    rw [hstep, mul_add, ih]
    rcases r with _ | t <;> simp
    ring

private lemma two_mul_cast_choose_two_eq (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  rcases d with _ | r
  · simp
  · simpa [Nat.cast_mul, Nat.cast_add] using
      congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq_mul_pred (r + 1))

/-- Clique-prefix threshold lower bound for Section 4: for
$\rho \in [17/25, 7/10]$, $\alpha \in [17/100, 23/100]$, and $n \ge 2000$, every degree-ordered
extremal graph $G \in \Phi(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor,
\lfloor \alpha n \rfloor)$ satisfies $\lfloor \alpha n \rfloor + \lfloor n / 50 \rfloor \le
\omega(G)$. -/
theorem omegaThreshold_alpha_alpha_lb {n : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (17 / 100 : ℝ) (23 / 100))
    (hn : 2000 ≤ n)
    {G : SimpleGraph (Fin n)}
    (hG_ext :
      G ∈ extremalGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊)
    (hG_ord :
      IsOrderedConstrained n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ G) :
    ⌊α * (n : ℝ)⌋₊ + n / 50 ≤ omegaThreshold n ⌊α * (n : ℝ)⌋₊ G := by
  classical
  rcases hρ with ⟨hρ₁, hρ₂⟩
  rcases hα with ⟨hα₁, hα₂⟩
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  set ω := omegaThreshold n l G
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl_leR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hl_ltR : α * (n : ℝ) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : l ≤ n := Nat.floor_le_of_le (by nlinarith only [hα₂, hnR])
  have hω_le : ω ≤ n - l := omegaThreshold_le n l G
  have hI_ind : G.IsIndepSet {u : Fin n | n - l ≤ u.1} :=
    ((isOrderedConstrained_def n m l l G).mp hG_ord).2.1
  have hcard := card_edgeFinset_add_choose_two_le hl hω_le
    (isIndepSet_Ico_omegaThreshold hl hG_ext hG_ord) hI_ind
  have hm_eq : #G.edgeFinset = m := (isOrderedConstrained_iff_degree.mp hG_ord).1
  rw [hm_eq] at hcard
  have h2 : 2 * ((m + l.choose 2 + (n - l - ω).choose 2 : ℕ) : ℝ) ≤
      2 * (n.choose 2 : ℝ) := by
    exact_mod_cast (by omega : 2 * (m + l.choose 2 + (n - l - ω).choose 2) ≤ 2 * n.choose 2)
  push_cast at h2
  rw [mul_add, mul_add, two_mul_cast_choose_two_eq, two_mul_cast_choose_two_eq,
    two_mul_cast_choose_two_eq] at h2
  have hcast_d : ((n - l - ω : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) - (ω : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hl]
  rw [hcast_d] at h2
  have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ₁]) n
  have hm_lb : ρ * (n : ℝ) * ((n : ℝ) - 1) - 2 ≤ 2 * (m : ℝ) := by
    linarith only [(abs_le.mp hm_abs).1]
  have hl_lb : (α * (n : ℝ) - 1) * (α * (n : ℝ) - 2) ≤ (l : ℝ) * ((l : ℝ) - 1) := by
    have h1 : α * (n : ℝ) - 1 ≤ (l : ℝ) := by linarith only [hl_ltR]
    have h2' : α * (n : ℝ) - 2 ≤ (l : ℝ) - 1 := by linarith only [hl_ltR]
    have hpos1 : 0 ≤ α * (n : ℝ) - 1 := by nlinarith only [hα₁, hnR]
    have hpos2 : 0 ≤ α * (n : ℝ) - 2 := by nlinarith only [hα₁, hnR]
    nlinarith only [h1, h2', hpos1, hpos2]
  set D : ℝ := (n : ℝ) - (l : ℝ) - (ω : ℝ)
  have hD_le : D ≤ (n : ℝ) := by
    dsimp [D]
    linarith only [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) ω]
  have hD_sq : D ^ 2 ≤ (1 - ρ - α ^ 2) * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 2 := by
    have hcomb : D ^ 2 - D ≤ (n : ℝ) ^ 2 - (n : ℝ) -
        (ρ * (n : ℝ) * ((n : ℝ) - 1) - 2) - (α * (n : ℝ) - 1) * (α * (n : ℝ) - 2) := by
      nlinarith only [h2, hm_lb, hl_lb]
    have hlin : (ρ + 3 * α) * (n : ℝ) ≤ 4 * (n : ℝ) := by nlinarith only [hρ₂, hα₂, hnR]
    nlinarith only [hcomb, hlin, hD_le, hnR]
  have hpoly : (49 / 50 - 2 * α) ^ 2 - (1 - 17 / 25 - α ^ 2) =
      33 / 10000 + (23 / 100 - α) * (98 / 25 - 5 * (23 / 100 + α)) := by ring
  have hpoly_pos : 33 / 10000 ≤ (49 / 50 - 2 * α) ^ 2 - (1 - ρ - α ^ 2) := by
    have hprod : 0 ≤ (23 / 100 - α) * (98 / 25 - 5 * (23 / 100 + α)) :=
      mul_nonneg (by linarith only [hα₂]) (by linarith only [hα₁, hα₂])
    linarith only [hpoly, hprod, hρ₁]
  have hgap : 5 * (n : ℝ) + 2 < (33 / 10000 : ℝ) * (n : ℝ) ^ 2 := by nlinarith only [hnR]
  have hD_lt_sq : D ^ 2 < ((49 / 50 - 2 * α) * (n : ℝ)) ^ 2 := by
    have h1 : (1 - ρ - α ^ 2) * (n : ℝ) ^ 2 + 5 * (n : ℝ) + 2 <
        ((49 / 50 - 2 * α) * (n : ℝ)) ^ 2 := by
      nlinarith only [hpoly_pos, hgap, sq_nonneg (n : ℝ)]
    linarith only [hD_sq, h1]
  have hD_lt : D < (49 / 50 - 2 * α) * (n : ℝ) := by
    by_contra hge
    push Not at hge
    have hpos_r : 0 ≤ (49 / 50 - 2 * α) * (n : ℝ) := by nlinarith only [hα₂, hnR]
    nlinarith only [hD_lt_sq, hge, hpos_r]
  have hω_gtR : (l : ℝ) + (n : ℝ) / 50 < (ω : ℝ) := by
    dsimp [D] at hD_lt
    linarith only [hD_lt, hl_leR]
  have hdiv_le : ((n / 50 : ℕ) : ℝ) ≤ (n : ℝ) / 50 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 50
  have hltR : ((l + n / 50 : ℕ) : ℝ) < (ω : ℝ) := by
    push_cast
    linarith only [hω_gtR, hdiv_le]
  exact ((Nat.cast_lt (α := ℝ)).mp hltR).le

/-! ### 2. Case 2 (`n ≤ 2 * ω₁`) Right-Constrained Bipartite Bound -/

private lemma splitCrossBipartiteRight_props {n m l k c : ℕ} (hl : l ≤ n) (hc : c ≤ n - l)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_ord : IsOrderedConstrained n m l k G)
    (hclq : G.IsClique {x : Fin n | x.1 < c})
    (hind : G.IsIndepSet {x : Fin n | c ≤ x.1}) :
    let hc_n : c ≤ n := hc.trans (Nat.sub_le n l)
    let B := splitCrossBipartiteRight c hc_n G
    B ∈ constrainedBipartiteRightFamily c (n - c) l k #B.edgeFinset ∧
      m = c.choose 2 + #B.edgeFinset ∧
      k * l ≤ #B.edgeFinset ∧
      #B.edgeFinset ≤ c * (n - c) := by
  intro hc_n B
  have hbip := isBipartiteWith_splitCrossBipartiteRight c hc_n G
  obtain ⟨hmG, _, hI_min, _, _⟩ := isOrderedConstrained_iff_degree.mp hG_ord
  let J_B : Finset (Fin (n - c)) := Finset.univ.filter fun i : Fin (n - c) ↦ n - l - c ≤ i.1
  have hJ_card : #J_B = l := by
    have h := card_fin_ge (n := n - c) (a := n - l - c) (by omega)
    rw [show (n - c) - (n - l - c) = l by omega] at h
    exact h
  have hJ_deg : ∀ i ∈ J_B, k ≤ B.degree (.inr i) := by
    intro i hi
    have hi_ge : n - l - c ≤ i.1 := (Finset.mem_filter.mp hi).2
    let u : Fin n := ⟨c + i.1, by have := i.isLt; omega⟩
    rw [← degree_split_ge_right hc_n hind i]
    exact hI_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [u]; omega⟩)
  have hB_mem : B ∈ constrainedBipartiteRightFamily c (n - c) l k #B.edgeFinset :=
    mem_constrainedBipartiteRightFamily_iff_degree.mpr ⟨hbip, rfl, J_B, hJ_card, hJ_deg⟩
  have hm_eq : m = c.choose 2 + #B.edgeFinset :=
    hmG.symm.trans (card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hc_n hclq hind)
  have hkl_m : k * l ≤ #B.edgeFinset := by
    calc
      k * l = ∑ _ ∈ J_B, k := by rw [Finset.sum_const, hJ_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J_B, B.degree (.inr i) := Finset.sum_le_sum hJ_deg
      _ ≤ ∑ i : Fin (n - c), B.degree (.inr i) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = #B.edgeFinset := sum_right_degrees_eq_edges hbip
  have hm_ub : #B.edgeFinset ≤ c * (n - c) := card_edgeFinset_le_mul hbip
  exact ⟨hB_mem, hm_eq, hkl_m, hm_ub⟩

private lemma card_edgeFinset_splitCrossBipartiteRight_lt {n m l ω₂ : ℕ}
    (hl : l ≤ n) (hω₂_le : ω₂ ≤ n - l) (hω₂_pos : 0 < ω₂) (hlω₂ : l ≤ ω₂)
    (hsr : n - ω₂ ≤ ω₂) (hmax : maxCleanOmega n m l l = ω₂)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_clean : IsCleanShiftedSplit n m l l G)
    (hG_ω : omegaThreshold n l G = ω₂) :
    #(splitCrossBipartiteRight ω₂ (hω₂_le.trans (Nat.sub_le n l)) G).edgeFinset <
      (l + 1) * ω₂ := by
  classical
  have hω₂_n : ω₂ ≤ n := hω₂_le.trans (Nat.sub_le n l)
  set B₂ := splitCrossBipartiteRight ω₂ hω₂_n G
  set m_B := #B₂.edgeFinset
  have hclq : G.IsClique {x : Fin n | x.1 < ω₂} := by
    simpa [hG_ω] using hG_clean.isClique_prefix
  have hind : G.IsIndepSet {x : Fin n | ω₂ ≤ x.1} := by
    simpa [hG_ω] using hG_clean.isIndepSet_suffix
  have hG_ext : G ∈ extremalGraphFamily n m l l := hG_clean.mem_extremalGraphFamily
  have hG_ord : IsOrderedConstrained n m l l G := hG_clean.isOrderedConstrained
  obtain ⟨_, hm_eq, _, hm_ub⟩ := splitCrossBipartiteRight_props hl hω₂_le hG_ord hclq hind
  by_contra! hge
  have hbip := isBipartiteWith_splitCrossBipartiteRight ω₂ hω₂_n G
  have hl1_le : l + 1 ≤ n - ω₂ := by
    have hmul : (l + 1) * ω₂ ≤ (n - ω₂) * ω₂ := hge.trans (by rw [mul_comm]; exact hm_ub)
    exact Nat.le_of_mul_le_mul_right hmul hω₂_pos
  have hl1_div : l + 1 ≤ m_B / ω₂ := (Nat.le_div_iff_mul_le hω₂_pos).mpr (by linarith)
  let K := bipartiteQuasiStar ω₂ (n - ω₂) m_B
  have hB_le_K : B₂.firstZagrebIndex ≤ K.firstZagrebIndex :=
    firstZagrebIndex_le_bipartiteQuasiStar hbip hsr rfl
  have hK_no_inl : ∀ j₁ j₂ : Fin ω₂, ¬ K.Adj (.inl j₁) (.inl j₂) := fun _ _ ↦ by simp [K]
  have hK_no_inr : ∀ i₁ i₂ : Fin (n - ω₂), ¬ K.Adj (.inr i₁) (.inr i₂) := fun _ _ ↦ by simp [K]
  have hK_edges : #K.edgeFinset = m_B := card_edgeFinset_bipartiteQuasiStar hm_ub
  let I_K : Finset (Fin (n - ω₂)) := Finset.univ.filter fun i : Fin (n - ω₂) ↦ i.1 < l
  have hIK_card : #I_K = l := card_fin_lt (by omega)
  have hIK_deg : ∀ i ∈ I_K, l ≤ K.degree (.inr i) := by
    intro i hi
    have hil : i.1 < l := (Finset.mem_filter.mp hi).2
    rw [degree_bipartiteQuasiStar_inr hω₂_pos i, ite_eq_left_iff.mpr (by omega)]
    exact hlω₂
  let G_star := splitAssembleRight ω₂ hω₂_n K
  have hG_star_mem : G_star ∈ constrainedGraphFamily n m l l :=
    mem_constrainedGraphFamily_splitAssembleRight hω₂_n hK_no_inl hK_no_inr
      (by rw [hK_edges, ← hm_eq]) hIK_card hIK_deg
  have hZ_le : G.firstZagrebIndex ≤ G_star.firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteRight hω₂_n hclq hind,
      firstZagrebIndex_splitAssembleRight ω₂ hω₂_n hK_no_inl hK_no_inr, hK_edges,
      (isOrderedConstrained_iff_degree.mp hG_ord).1, hm_eq, Nat.cast_add, add_sub_cancel_left]
    linarith
  have hG_star_ext : G_star ∈ extremalGraphFamily n m l l :=
    mem_extremalGraphFamily_of_le hG_ext hG_star_mem hZ_le
  let I₀ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ ω₂ ≤ u.1 ∧ u.1 < ω₂ + l
  have hI₀_sub : ∀ u ∈ I₀, ω₂ ≤ u.1 := fun u hu ↦ (Finset.mem_filter.mp hu).2.1
  have hI₀_card : #I₀ = l := by
    have h := card_fin_Ico (n := n) (a := ω₂) (b := ω₂ + l) (Nat.le_add_right ω₂ l) (by omega)
    simpa [Nat.add_sub_cancel_left] using h
  have hI₀_deg : ∀ u ∈ I₀, l ≤ G_star.degree u := by
    intro u hu
    obtain ⟨hωu, hul⟩ := (Finset.mem_filter.mp hu).2
    let i : Fin (n - ω₂) := ⟨u.1 - ω₂, by have := u.isLt; omega⟩
    have hueq : u = ⟨ω₂ + i.1, by have := i.isLt; omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hdeg_eq : G_star.degree u = K.degree (.inr i) := by
      rw [hueq, degree_split_ge_right hω₂_n (isIndepSet_splitAssembleRight ω₂ hω₂_n K) i]
      exact degree_congr_eq (splitCrossBipartiteRight_splitAssembleRight ω₂ hω₂_n
        hK_no_inl hK_no_inr) (.inr i)
    rw [hdeg_eq]
    exact hIK_deg i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i]; omega⟩)
  obtain ⟨G', _, hG'_clean, hG'_ω, _⟩ := exists_cleanShiftedSplit_of_split hl hω₂_le hG_star_ext
    (isClique_splitAssembleRight ω₂ hω₂_n K) (isIndepSet_splitAssembleRight ω₂ hω₂_n K)
    hI₀_sub hI₀_card hI₀_deg
  let w₀ : Fin n := ⟨ω₂ + l, by omega⟩
  let i₀ : Fin (n - ω₂) := ⟨l, by omega⟩
  have hw₀_W₀ : w₀ ∈ (Finset.univ.filter fun x : Fin n ↦ ω₂ ≤ x.1) \ I₀ := by
    simp only [I₀, w₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact ⟨Nat.le_add_right ω₂ l, fun _ ↦ Nat.lt_irrefl _⟩
  have hw₀_deg : G_star.degree w₀ = ω₂ := by
    have hweq : w₀ = ⟨ω₂ + i₀.1, by have := i₀.isLt; omega⟩ := rfl
    rw [hweq, degree_split_ge_right hω₂_n (isIndepSet_splitAssembleRight ω₂ hω₂_n K) i₀,
      degree_congr_eq (splitCrossBipartiteRight_splitAssembleRight ω₂ hω₂_n hK_no_inl hK_no_inr)
        (.inr i₀),
      degree_bipartiteQuasiStar_inr hω₂_pos i₀, ite_eq_left_iff.mpr (by dsimp [i₀]; omega)]
  have hex : ∃ w ∈ (Finset.univ.filter fun x : Fin n ↦ ω₂ ≤ x.1) \ I₀,
      G_star.degree w = ω₂ := ⟨w₀, hw₀_W₀, hw₀_deg⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)] at hG'_ω
  have hle_max := omegaThreshold_le_maxCleanOmega (mem_cleanShiftedSplitSet_iff.mpr hG'_clean)
  omega

private lemma cube_add_three_mul_le_appendixF1 {a x y : ℝ}
    (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ y) :
    y ^ 3 + 3 * x * y ^ 2 + x ^ 2 * y ≤ appendixF1 a x y := by
  have hdiff : appendixF1 a x y - (y ^ 3 + 3 * x * y ^ 2 + x ^ 2 * y) =
      (a - x) * (2 * a * y + 2 * a ^ 2 + a * x) := by
    rw [appendixF1_def]; ring
  have hpos : 0 ≤ (a - x) * (2 * a * y + 2 * a ^ 2 + a * x) :=
    mul_nonneg (by linarith only [hxa]) (by positivity)
  linarith only [hdiff, hpos]

private lemma abs_appendixF1_sub_le {a a' x y : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (ha' : a' ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |appendixF1 a' x y - appendixF1 a x y| ≤ 10 * |a' - a| := by
  rcases ha with ⟨ha0, ha1⟩
  rcases ha' with ⟨ha'0, ha'1⟩
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  set C : ℝ := 2 * (a' ^ 2 + a' * a + a ^ 2) + (2 * y - x) * (a' + a) - (x ^ 2 + 2 * x * y)
  have hfac : appendixF1 a' x y - appendixF1 a x y = (a' - a) * C := by
    rw [appendixF1_def, appendixF1_def]
    dsimp [C]
    ring
  have hC_ub : C ≤ 10 := by
    have h1 : a' ^ 2 + a' * a + a ^ 2 ≤ 3 := by nlinarith only [ha0, ha1, ha'0, ha'1]
    have h2 : (2 * y - x) * (a' + a) ≤ 4 := by
      nlinarith only [ha0, ha1, ha'0, ha'1, hx0, hx1, hy0, hy1]
    have h3 : 0 ≤ x ^ 2 + 2 * x * y := by positivity
    dsimp [C]; linarith only [h1, h2, h3]
  have hC_lb : -10 ≤ C := by
    have h1 : 0 ≤ a' ^ 2 + a' * a + a ^ 2 := by nlinarith only [ha0, ha'0]
    have h2 : -2 ≤ (2 * y - x) * (a' + a) := by
      nlinarith only [ha0, ha1, ha'0, ha'1, hx0, hx1, hy0, hy1]
    have h3 : x ^ 2 + 2 * x * y ≤ 3 := by nlinarith only [hx0, hx1, hy0, hy1]
    dsimp [C]; linarith only [h1, h2, h3]
  have hC_abs : |C| ≤ 10 := abs_le.mpr ⟨hC_lb, hC_ub⟩
  rw [hfac, abs_mul]
  calc
    |a' - a| * |C| ≤ |a' - a| * 10 := mul_le_mul_of_nonneg_left hC_abs (abs_nonneg _)
    _ = 10 * |a' - a| := by ring

/-- Case 2 extremal first Zagreb index bound (`n ≤ 2 * minCleanOmega n m l l`): for
$\rho \in [17/25, 7/10]$, $\alpha \in [17/100, 23/100]$, and $n \ge 2000$,
$\phi(n, m, \ell, \ell) \le \bigl(\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\bigr) n^3 +
2000 n^2$. -/
theorem firstZagrebIndex_le_alpha_alpha_case2 {n : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (17 / 100 : ℝ) (23 / 100))
    (hn : 2000 ≤ n)
    (hne : (constrainedGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊α * (n : ℝ)⌋₊).Nonempty)
    (hclean_ne : (cleanShiftedSplitSet n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊α * (n : ℝ)⌋₊).Nonempty)
    (hcase2 : n ≤ 2 * minCleanOmega n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊α * (n : ℝ)⌋₊) :
    maxConstrainedZagreb n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ ≤
      (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 2000 * (n : ℝ) ^ 2 := by
  classical
  rcases hρ with ⟨hρ₁, hρ₂⟩
  rcases hα with ⟨hα₁, hα₂⟩
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  obtain ⟨G, hG_mem, hG_ω⟩ := exists_cleanShiftedSplit_omegaThreshold_eq_max hclean_ne
  set ω₂ := maxCleanOmega n m l l
  have hG_clean : IsCleanShiftedSplit n m l l G := mem_cleanShiftedSplitSet_iff.mp hG_mem
  have hG_ext : G ∈ extremalGraphFamily n m l l := hG_clean.mem_extremalGraphFamily
  have hG_ord : IsOrderedConstrained n m l l G := hG_clean.isOrderedConstrained
  have hZ_max : maxConstrainedZagreb n m l l = G.firstZagrebIndex :=
    (mem_extremalGraphFamily_iff.mp hG_ext).2.symm
  rw [hZ_max]
  have hl : l ≤ n := le_of_constrainedGraphFamily_nonempty hne
  have hω₂_le : ω₂ ≤ n - l := hG_ω ▸ omegaThreshold_le n l G
  have hω₂_n : ω₂ ≤ n := hω₂_le.trans (Nat.sub_le n l)
  have hmin_le : minCleanOmega n m l l ≤ ω₂ := minCleanOmega_le_maxCleanOmega n m l l
  have hn_2ω₂ : n ≤ 2 * ω₂ := hcase2.trans (Nat.mul_le_mul_left 2 hmin_le)
  have hsr : n - ω₂ ≤ ω₂ := by omega
  have hω₂_pos : 0 < ω₂ := by omega
  have hnR : (2000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hl_leR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hl_ltR : α * (n : ℝ) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2l_ω₂ : l + l ≤ ω₂ := by
    have h2lR : ((l + l : ℕ) : ℝ) ≤ (ω₂ : ℝ) := by
      have h2ω : (n : ℝ) ≤ 2 * (ω₂ : ℝ) := by exact_mod_cast hn_2ω₂
      push_cast
      nlinarith only [h2ω, hl_leR, hα₂, hnR]
    exact_mod_cast h2lR
  have hlω₂ : l ≤ ω₂ := by omega
  have hclq : G.IsClique {x : Fin n | x.1 < ω₂} := by
    simpa [hG_ω] using hG_clean.isClique_prefix
  have hind : G.IsIndepSet {x : Fin n | ω₂ ≤ x.1} := by
    simpa [hG_ω] using hG_clean.isIndepSet_suffix
  let B₂ := splitCrossBipartiteRight ω₂ hω₂_n G
  set m_B := #B₂.edgeFinset
  obtain ⟨hB₂_mem, hm_eq, hll_mB, hmB_ub⟩ :=
    splitCrossBipartiteRight_props hl hω₂_le hG_ord hclq hind
  have hmB_lt : m_B < (l + 1) * ω₂ :=
    card_edgeFinset_splitCrossBipartiteRight_lt hl hω₂_le hω₂_pos hlω₂ hsr rfl hG_clean hG_ω
  have hZ_split : G.firstZagrebIndex ≤
      (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (m_B : ℝ) + B₂.firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteRight hω₂_n hclq hind,
      (isOrderedConstrained_iff_degree.mp hG_ord).1, hm_eq, Nat.cast_add, add_sub_cancel_left]
    have hω₂_1 : 1 ≤ ω₂ := hω₂_pos
    have hsub : ((ω₂ - 1 : ℕ) : ℝ) = (ω₂ : ℝ) - 1 := by
      rw [Nat.cast_sub hω₂_1, Nat.cast_one]
    have h1R : (1 : ℝ) ≤ (ω₂ : ℝ) := by exact_mod_cast hω₂_1
    have h1 : (ω₂ : ℝ) * ((ω₂ - 1 : ℕ) : ℝ) ^ 2 ≤ (ω₂ : ℝ) ^ 3 := by
      rw [hsub]
      nlinarith only [h1R]
    have h2 : 2 * ((ω₂ - 1 : ℕ) : ℝ) * (m_B : ℝ) ≤ 2 * (ω₂ : ℝ) * (m_B : ℝ) := by
      rw [hsub]
      nlinarith only [Nat.cast_nonneg (α := ℝ) m_B]
    linarith only [h1, h2]
  have hB₂_bound := firstZagrebIndex_le_bipartiteConstrained_right hB₂_mem hsr le_rfl
  change B₂.firstZagrebIndex ≤
    if m_B ≤ ω₂ * l then
      if l + l ≤ ω₂ then (bipartiteExtremalB1 ω₂ (n - ω₂) m_B l l).firstZagrebIndex
      else (bipartiteExtremalB2 ω₂ (n - ω₂) m_B l l).firstZagrebIndex
    else (bipartiteQuasiStar ω₂ (n - ω₂) m_B).firstZagrebIndex at hB₂_bound
  have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ₁]) n
  have h2m_sub : |2 * (m : ℝ) - ρ * (n : ℝ) ^ 2| ≤ (n : ℝ) + 2 := by
    have h1 := (abs_le.mp hm_abs).1
    have h2 := (abs_le.mp hm_abs).2
    rw [abs_le]
    constructor <;> nlinarith only [h1, h2, hρ₁, hρ₂, hnR]
  have hd_mem : ρ / 2 ∈ Set.Icc (17 / 50 : ℝ) (7 / 20) :=
    ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
  have hδ_nonneg : (0 : ℝ) ≤ 10 / (n : ℝ) := by positivity
  have hy_mem : (ω₂ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    exact_mod_cast hω₂_n
  have h2_eq : 2 * (ρ / 2) = ρ := by ring
  by_cases hmB_ge : ω₂ * l ≤ m_B
  · have hB₂_qs : B₂.firstZagrebIndex ≤
        (bipartiteQuasiStar ω₂ (n - ω₂) m_B).firstZagrebIndex := by
      rcases eq_or_lt_of_le hmB_ge with hmB_eq | hmB_gt
      · have heq := firstZagrebIndex_bipartiteExtremalB1_eq_bipartiteQuasiStar_of_eq
          (r := ω₂) (s := n - ω₂) (m := m_B) (l := l) (k := l) hlω₂ (by omega) hmB_eq.symm
        have hle : m_B ≤ ω₂ * l := hmB_eq.symm.le
        simp only [hle, ↓reduceIte, h2l_ω₂] at hB₂_bound
        exact hB₂_bound.trans_eq heq
      · simp only [show ¬ m_B ≤ ω₂ * l by omega, ↓reduceIte] at hB₂_bound
        exact hB₂_bound
    have hdiv_eq : m_B / ω₂ = l := by
      refine le_antisymm ?_
        ((Nat.le_div_iff_mul_le hω₂_pos).mpr (by rw [mul_comm]; exact hmB_ge))
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith only [hmB_lt]))
    set q := m_B % ω₂
    have hq_lt : q < ω₂ := Nat.mod_lt m_B hω₂_pos
    have hmB_decomp : m_B = l * ω₂ + q := by
      have hdm := Nat.div_add_mod m_B ω₂
      rw [hdiv_eq, mul_comm] at hdm
      exact hdm.symm
    have hqs_eq : (bipartiteQuasiStar ω₂ (n - ω₂) m_B).firstZagrebIndex =
        (l : ℝ) * (ω₂ : ℝ) ^ 2 + (ω₂ : ℝ) * (l : ℝ) ^ 2 +
          (q : ℝ) ^ 2 + (q : ℝ) * (2 * (l : ℝ) + 1) := by
      have h := firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hmB_ub
      rwa [hdiv_eq] at h
    have hZ_num : G.firstZagrebIndex ≤
        ((ω₂ : ℝ) ^ 3 + 3 * (l : ℝ) * (ω₂ : ℝ) ^ 2 + (l : ℝ) ^ 2 * (ω₂ : ℝ)) +
          6 * (n : ℝ) ^ 2 := by
      have hmBR : (m_B : ℝ) = (l : ℝ) * (ω₂ : ℝ) + (q : ℝ) := by exact_mod_cast hmB_decomp
      have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_lt.le.trans hω₂_n
      have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
      have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have herr : 2 * (ω₂ : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 + (q : ℝ) * (2 * (l : ℝ) + 1) ≤
          6 * (n : ℝ) ^ 2 := by
        nlinarith only [hqR, hlR, hω₂R, hq0, hnR]
      rw [hmBR] at hZ_split
      have hring : (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((l : ℝ) * (ω₂ : ℝ) + (q : ℝ)) +
          ((l : ℝ) * (ω₂ : ℝ) ^ 2 + (ω₂ : ℝ) * (l : ℝ) ^ 2 +
            (q : ℝ) ^ 2 + (q : ℝ) * (2 * (l : ℝ) + 1)) =
          ((ω₂ : ℝ) ^ 3 + 3 * (l : ℝ) * (ω₂ : ℝ) ^ 2 + (l : ℝ) ^ 2 * (ω₂ : ℝ)) +
            (2 * (ω₂ : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 + (q : ℝ) * (2 * (l : ℝ) + 1)) := by
        ring
      linarith only [hZ_split, hB₂_qs, hqs_eq, hring, herr]
    have hx_mem : (l : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hl)⟩
    have hx_ub : (l : ℝ) / (n : ℝ) ≤ α + 10 / (n : ℝ) := by
      have h1 : (l : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr hl_leR
      linarith only [h1, hδ_nonneg]
    have hxy_err : |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 + ((l : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) +
        α ^ 2 - α * ((l : ℝ) / (n : ℝ)) - ρ / 2| ≤ 10 / (n : ℝ) := by
      have h2m_B : |((ω₂ : ℝ) ^ 2 + 2 * (l : ℝ) * (ω₂ : ℝ)) - 2 * (m : ℝ)| ≤ (n : ℝ) := by
        have h2m_eq : 2 * (m : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) + 2 * (m_B : ℝ) := by
          have h2c : 2 * (ω₂.choose 2 : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) := by
            rw [two_mul_cast_choose_two_eq]; ring
          have hmR : (m : ℝ) = (ω₂.choose 2 : ℝ) + (m_B : ℝ) := by exact_mod_cast hm_eq
          linarith only [hmR, h2c]
        have h2mB_lo : 2 * (l : ℝ) * (ω₂ : ℝ) ≤ 2 * (m_B : ℝ) := by
          have h : 2 * l * ω₂ ≤ 2 * m_B := by nlinarith only [hmB_ge]
          exact_mod_cast h
        have h2mB_hi : 2 * (m_B : ℝ) ≤ 2 * (l : ℝ) * (ω₂ : ℝ) + 2 * (ω₂ : ℝ) := by
          have h : 2 * m_B ≤ 2 * l * ω₂ + 2 * ω₂ := by nlinarith only [hmB_lt]
          exact_mod_cast h
        have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
        have hω₂0 : (0 : ℝ) ≤ (ω₂ : ℝ) := Nat.cast_nonneg ω₂
        rw [abs_le]
        constructor <;> linarith only [h2m_eq, h2mB_lo, h2mB_hi, hω₂R, hω₂0]
      have hdiff_mul : 2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((l : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((l : ℝ) / (n : ℝ)) -
          ρ / 2) =
          (((ω₂ : ℝ) ^ 2 + 2 * (l : ℝ) * (ω₂ : ℝ)) - 2 * (m : ℝ)) +
            (2 * (m : ℝ) - ρ * (n : ℝ) ^ 2) + 2 * α * (n : ℝ) * (α * (n : ℝ) - (l : ℝ)) := by
        field_simp [hn_ne]
        ring
      have hfrac_bound : |2 * α * (n : ℝ) * (α * (n : ℝ) - (l : ℝ))| ≤ (n : ℝ) := by
        have hpos : 0 ≤ 2 * α * (n : ℝ) * (α * (n : ℝ) - (l : ℝ)) := by
          nlinarith only [hα₁, hn_pos, hl_leR]
        have h2αn : 0 ≤ 2 * α * (n : ℝ) := by nlinarith only [hα₁, hn_pos]
        have hdiff_le1 : α * (n : ℝ) - (l : ℝ) ≤ 1 := by linarith only [hl_ltR]
        have hmul1 : 2 * α * (n : ℝ) * (α * (n : ℝ) - (l : ℝ)) ≤ 2 * α * (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hdiff_le1 h2αn
        rw [abs_of_nonneg hpos]
        nlinarith only [hmul1, hα₂, hn_pos]
      have htot_abs : |2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((l : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((l : ℝ) / (n : ℝ)) -
          ρ / 2)| ≤ 20 * (n : ℝ) := by
        rw [hdiff_mul]
        have h1 := (abs_le.mp h2m_B).1
        have h2 := (abs_le.mp h2m_B).2
        have h3 := (abs_le.mp h2m_sub).1
        have h4 := (abs_le.mp h2m_sub).2
        have h5 := (abs_le.mp hfrac_bound).1
        have h6 := (abs_le.mp hfrac_bound).2
        rw [abs_le]
        constructor <;> linarith only [h1, h2, h3, h4, h5, h6, hnR]
      rw [abs_mul, abs_of_nonneg (by positivity)] at htot_abs
      rw [le_div_iff₀ hn_pos]
      have hdiv : (n : ℝ) * |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((l : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((l : ℝ) / (n : ℝ)) -
          ρ / 2| ≤ 10 := by
        nlinarith only [htot_abs, hn_pos]
      linarith only [hdiv]
    have hF1 := appendixF1_le_add_error hd_mem ⟨hα₁, hα₂⟩ hδ_nonneg hx_mem hx_ub hy_mem hxy_err
    rw [h2_eq] at hF1
    have hmain_div : ((ω₂ : ℝ) ^ 3 + 3 * (l : ℝ) * (ω₂ : ℝ) ^ 2 + (l : ℝ) ^ 2 * (ω₂ : ℝ)) ≤
        (n : ℝ) ^ 3 * appendixF1 α ((l : ℝ) / (n : ℝ)) ((ω₂ : ℝ) / (n : ℝ)) := by
      have hpow := cube_add_three_mul_le_appendixF1 (by linarith only [hα₁]) hx_mem.1
        ((div_le_iff₀ hn_pos).mpr hl_leR) hy_mem.1
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (n : ℝ) ^ 3)
      have hid : (n : ℝ) ^ 3 * (((ω₂ : ℝ) / (n : ℝ)) ^ 3 +
          3 * ((l : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) ^ 2 +
          ((l : ℝ) / (n : ℝ)) ^ 2 * ((ω₂ : ℝ) / (n : ℝ))) =
          (ω₂ : ℝ) ^ 3 + 3 * (l : ℝ) * (ω₂ : ℝ) ^ 2 + (l : ℝ) ^ 2 * (ω₂ : ℝ) := by
        field_simp [hn_ne]
      linarith only [hmul, hid]
    have hmul_F1 := mul_le_mul_of_nonneg_left hF1 (by positivity : 0 ≤ (n : ℝ) ^ 3)
    have herr_mul : (n : ℝ) ^ 3 * (120 * (10 / (n : ℝ))) = 1200 * (n : ℝ) ^ 2 := by
      field_simp [hn_ne]; ring
    rw [mul_add, herr_mul] at hmul_F1
    nlinarith only [hZ_num, hmain_div, hmul_F1, hnR, sq_nonneg (n : ℝ)]
  · push Not at hmB_ge
    simp only [hmB_ge.le, ↓reduceIte, h2l_ω₂] at hB₂_bound
    have hB1_eq := firstZagrebIndex_bipartiteExtremalB1
      (r := ω₂) (s := n - ω₂) (m := m_B) (l := l) (k := l)
      hlω₂ (by omega) hll_mB hmB_ge.le
    have hm'_le : m_B - l * l ≤ (ω₂ - l) * l := by
      have hll_mB' : l * l ≤ m_B := hll_mB
      zify [hlω₂, hll_mB']
      have hmB_ltZ : (m_B : ℤ) < (ω₂ : ℤ) * (l : ℤ) := by exact_mod_cast hmB_ge
      have hid : ((ω₂ : ℤ) - (l : ℤ)) * (l : ℤ) = (ω₂ : ℤ) * (l : ℤ) - (l : ℤ) * (l : ℤ) := by
        ring
      linarith only [hmB_ltZ, hid]
    have hω₂l_pos : 0 < ω₂ - l := by
      have hl_pos : 0 < l := Nat.floor_pos.mpr (by nlinarith only [hα₁, hnR])
      omega
    set m' := m_B - l * l
    set p := m' / (ω₂ - l)
    set q := m' % (ω₂ - l)
    have hp_le_l : p ≤ l := Nat.div_le_of_le_mul hm'_le
    have hq_lt : q < ω₂ - l := Nat.mod_lt m' hω₂l_pos
    have hmB_decomp : m_B = l * l + p * (ω₂ - l) + q := by
      have hdm := Nat.div_add_mod m' (ω₂ - l)
      have hll_mB' : l * l ≤ m_B := hll_mB
      change (ω₂ - l) * p + q = m_B - l * l at hdm
      rw [Nat.mul_comm] at hdm
      omega
    have hqs_eq : (bipartiteQuasiStar (ω₂ - l) l m').firstZagrebIndex =
        (p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) ^ 2 + ((ω₂ : ℝ) - (l : ℝ)) * (p : ℝ) ^ 2 +
          (q : ℝ) ^ 2 + (q : ℝ) * (2 * (p : ℝ) + 1) := by
      have h := firstZagrebIndex_bipartiteQuasiStar_eq_div_mod hm'_le
      rwa [Nat.cast_sub hlω₂] at h
    have hZ_num : G.firstZagrebIndex ≤
        ((p : ℝ) * (ω₂ : ℝ) ^ 2 + ((l : ℝ) - (p : ℝ)) * (l : ℝ) ^ 2 +
          (l : ℝ) * ((l : ℝ) + (ω₂ : ℝ)) ^ 2 + ((ω₂ : ℝ) - (l : ℝ)) * ((p : ℝ) + (ω₂ : ℝ)) ^ 2) +
          8 * (n : ℝ) ^ 2 := by
      have hmBR : (m_B : ℝ) = (l : ℝ) ^ 2 + (p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) + (q : ℝ) := by
        have h1 : ((m_B : ℕ) : ℝ) = ((l * l + p * (ω₂ - l) + q : ℕ) : ℝ) := by
          exact_mod_cast hmB_decomp
        push_cast [Nat.cast_sub hlω₂] at h1
        linarith only [h1]
      have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hq_lt.le.trans (by omega : ω₂ - l ≤ n))
      have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
      have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
      have hpR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp_le_l.trans hl
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have herr : 2 * ((ω₂ : ℝ) + (l : ℝ)) * (q : ℝ) + (q : ℝ) ^ 2 +
          (q : ℝ) * (2 * (p : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 2 := by
        nlinarith only [hqR, hlR, hω₂R, hpR, hq0, hnR]
      have hB1_simp : (bipartiteExtremalB1 ω₂ (n - ω₂) m_B l l).firstZagrebIndex =
          2 * (m_B : ℝ) * (l : ℝ) + (bipartiteQuasiStar (ω₂ - l) l m').firstZagrebIndex := by
        have hcancel : (l : ℝ) * (l : ℝ) ^ 2 - (l : ℝ) * (l : ℝ) ^ 2 = 0 := by ring
        linarith only [hB1_eq, hcancel]
      rw [hmBR] at hB1_simp hZ_split
      have hpoly_eq : (ω₂ : ℝ) ^ 3 +
          2 * (ω₂ : ℝ) * ((l : ℝ) ^ 2 + (p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) + (q : ℝ)) +
          (2 * ((l : ℝ) ^ 2 + (p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) + (q : ℝ)) * (l : ℝ) +
          ((p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) ^ 2 + ((ω₂ : ℝ) - (l : ℝ)) * (p : ℝ) ^ 2 +
            (q : ℝ) ^ 2 + (q : ℝ) * (2 * (p : ℝ) + 1))) =
          ((p : ℝ) * (ω₂ : ℝ) ^ 2 + ((l : ℝ) - (p : ℝ)) * (l : ℝ) ^ 2 +
            (l : ℝ) * ((l : ℝ) + (ω₂ : ℝ)) ^ 2 +
            ((ω₂ : ℝ) - (l : ℝ)) * ((p : ℝ) + (ω₂ : ℝ)) ^ 2) +
          (2 * ((ω₂ : ℝ) + (l : ℝ)) * (q : ℝ) + (q : ℝ) ^ 2 + (q : ℝ) * (2 * (p : ℝ) + 1)) := by
        ring
      linarith only [hZ_split, hB₂_bound, hB1_simp, hqs_eq, hpoly_eq, herr]
    have hx_mem : (p : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hp_le_l.trans hl)⟩
    have hx_ub : (p : ℝ) / (n : ℝ) ≤ α + 10 / (n : ℝ) := by
      have hp_leR : (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp_le_l
      have h1 : (p : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr (hp_leR.trans hl_leR)
      linarith only [h1, hδ_nonneg]
    have ha'_mem : (l : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hl)⟩
    have hxy_err : |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 + ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) +
        α ^ 2 - α * ((p : ℝ) / (n : ℝ)) - ρ / 2| ≤ 10 / (n : ℝ) := by
      have h2m_B : |((ω₂ : ℝ) ^ 2 + 2 * (p : ℝ) * (ω₂ : ℝ) + 2 * α ^ 2 * (n : ℝ) ^ 2 -
          2 * α * (n : ℝ) * (p : ℝ)) - 2 * (m : ℝ)| ≤ 10 * (n : ℝ) := by
        have hmBR : (m_B : ℝ) = (l : ℝ) ^ 2 + (p : ℝ) * ((ω₂ : ℝ) - (l : ℝ)) + (q : ℝ) := by
          have h1 : ((m_B : ℕ) : ℝ) = ((l * l + p * (ω₂ - l) + q : ℕ) : ℝ) := by
            exact_mod_cast hmB_decomp
          push_cast [Nat.cast_sub hlω₂] at h1
          linarith only [h1]
        have h2m_eq : 2 * (m : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) + 2 * (l : ℝ) ^ 2 +
            2 * (p : ℝ) * (ω₂ : ℝ) - 2 * (p : ℝ) * (l : ℝ) + 2 * (q : ℝ) := by
          have h2c : 2 * (ω₂.choose 2 : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) := by
            rw [two_mul_cast_choose_two_eq]; ring
          have hmR : (m : ℝ) = (ω₂.choose 2 : ℝ) + (m_B : ℝ) := by exact_mod_cast hm_eq
          linarith only [hmR, h2c, hmBR]
        have hdiff_id : ((ω₂ : ℝ) ^ 2 + 2 * (p : ℝ) * (ω₂ : ℝ) + 2 * α ^ 2 * (n : ℝ) ^ 2 -
            2 * α * (n : ℝ) * (p : ℝ)) - 2 * (m : ℝ) =
            (ω₂ : ℝ) + 2 * (α * (n : ℝ) - (l : ℝ)) * (α * (n : ℝ) + (l : ℝ) - (p : ℝ)) -
              2 * (q : ℝ) := by
          rw [h2m_eq]; ring
        have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
        have hqR : (q : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (hq_lt.le.trans (by omega : ω₂ - l ≤ n))
        have hp_leR : (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp_le_l
        have hl_n : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
        have hmid_nonneg : 0 ≤ 2 * (α * (n : ℝ) - (l : ℝ)) * (α * (n : ℝ) + (l : ℝ) - (p : ℝ)) := by
          nlinarith only [hl_leR, hp_leR, hα₁, hn_pos]
        have hmid_ub : 2 * (α * (n : ℝ) - (l : ℝ)) * (α * (n : ℝ) + (l : ℝ) - (p : ℝ)) ≤
            4 * (n : ℝ) := by
          nlinarith only [hl_leR, hl_ltR, hp_leR, hl_n, hα₂, Nat.cast_nonneg (α := ℝ) p, hnR]
        rw [hdiff_id, abs_le]
        constructor <;> linarith only [hmid_nonneg, hmid_ub, hω₂R, hqR,
          Nat.cast_nonneg (α := ℝ) ω₂, Nat.cast_nonneg (α := ℝ) q]
      have hdiff_mul : 2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((p : ℝ) / (n : ℝ)) -
          ρ / 2) =
          (((ω₂ : ℝ) ^ 2 + 2 * (p : ℝ) * (ω₂ : ℝ) + 2 * α ^ 2 * (n : ℝ) ^ 2 -
            2 * α * (n : ℝ) * (p : ℝ)) - 2 * (m : ℝ)) + (2 * (m : ℝ) - ρ * (n : ℝ) ^ 2) := by
        field_simp [hn_ne]
        ring
      have htot_abs : |2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((p : ℝ) / (n : ℝ)) -
          ρ / 2)| ≤ 20 * (n : ℝ) := by
        rw [hdiff_mul]
        have h1 := (abs_le.mp h2m_B).1
        have h2 := (abs_le.mp h2m_B).2
        have h3 := (abs_le.mp h2m_sub).1
        have h4 := (abs_le.mp h2m_sub).2
        rw [abs_le]
        constructor <;> linarith only [h1, h2, h3, h4, hnR]
      rw [abs_mul, abs_of_nonneg (by positivity)] at htot_abs
      rw [le_div_iff₀ hn_pos]
      have hdiv : (n : ℝ) * |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α ^ 2 - α * ((p : ℝ) / (n : ℝ)) -
          ρ / 2| ≤ 10 := by
        nlinarith only [htot_abs, hn_pos]
      linarith only [hdiv]
    have hF1 := appendixF1_le_add_error hd_mem ⟨hα₁, hα₂⟩ hδ_nonneg hx_mem hx_ub hy_mem hxy_err
    rw [h2_eq] at hF1
    have ha_diff : |(l : ℝ) / (n : ℝ) - α| ≤ 1 / (n : ℝ) := by
      rw [abs_le]
      have hid : ((l : ℝ) / (n : ℝ) - α) * (n : ℝ) = (l : ℝ) - α * (n : ℝ) := by
        field_simp [hn_ne]
      have hmul1 : (-1 : ℝ) ≤ ((l : ℝ) / (n : ℝ) - α) * (n : ℝ) := by linarith only [hl_ltR, hid]
      have hmul2 : ((l : ℝ) / (n : ℝ) - α) * (n : ℝ) ≤ 1 := by linarith only [hl_leR, hid]
      refine ⟨?_, (le_div_iff₀ hn_pos).mpr (by linarith only [hmul2])⟩
      rw [← neg_div]
      exact (div_le_iff₀ hn_pos).mpr (by linarith only [hmul1])
    have hF1_diff := abs_appendixF1_sub_le ⟨by linarith only [hα₁], by linarith only [hα₂]⟩
      ha'_mem hx_mem hy_mem
    have hF1_lip : appendixF1 ((l : ℝ) / (n : ℝ)) ((p : ℝ) / (n : ℝ)) ((ω₂ : ℝ) / (n : ℝ)) ≤
        appendixF1 α ((p : ℝ) / (n : ℝ)) ((ω₂ : ℝ) / (n : ℝ)) + 10 / (n : ℝ) := by
      have hbound : 10 * |(l : ℝ) / (n : ℝ) - α| ≤ 10 / (n : ℝ) := by
        calc
          10 * |(l : ℝ) / (n : ℝ) - α| ≤ 10 * (1 / (n : ℝ)) := by linarith only [ha_diff]
          _ = 10 / (n : ℝ) := by ring
      linarith only [(abs_le.mp hF1_diff).2, hbound]
    have hid_F1 : (p : ℝ) * (ω₂ : ℝ) ^ 2 + ((l : ℝ) - (p : ℝ)) * (l : ℝ) ^ 2 +
        (l : ℝ) * ((l : ℝ) + (ω₂ : ℝ)) ^ 2 + ((ω₂ : ℝ) - (l : ℝ)) * ((p : ℝ) + (ω₂ : ℝ)) ^ 2 =
        (n : ℝ) ^ 3 * appendixF1 ((l : ℝ) / (n : ℝ)) ((p : ℝ) / (n : ℝ)) ((ω₂ : ℝ) / (n : ℝ)) := by
      rw [appendixF1_def]
      field_simp [hn_ne]
    have hF1_tot : appendixF1 ((l : ℝ) / (n : ℝ)) ((p : ℝ) / (n : ℝ)) ((ω₂ : ℝ) / (n : ℝ)) ≤
        (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) +
          (120 * (10 / (n : ℝ)) + 10 / (n : ℝ)) := by
      linarith only [hF1, hF1_lip]
    have hmul_F1 := mul_le_mul_of_nonneg_left hF1_tot (by positivity : 0 ≤ (n : ℝ) ^ 3)
    have herr_mul : (n : ℝ) ^ 3 * (120 * (10 / (n : ℝ)) + 10 / (n : ℝ)) = 1210 * (n : ℝ) ^ 2 := by
      field_simp [hn_ne]; ring
    rw [mul_add, herr_mul] at hmul_F1
    nlinarith only [hZ_num, hid_F1, hmul_F1, hnR, sq_nonneg (n : ℝ)]

/-! ### 3. Main Theorem 1.4 (`Thm:Max-S2-alpha-alpha`) -/

/-- Theorem 1.4 (`arXiv:2510.19681`): for
$\rho \in [17/25, 7/10]$ and $\alpha \in [17/100, 23/100]$,
$I(S_2, \rho, \alpha, \alpha) = \alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}$. -/
theorem asymptoticCherryDensity_eq_of_alpha_eq_beta {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (17 / 100 : ℝ) (23 / 100)) :
    asymptoticCherryDensity ρ α α = α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2) := by
  rcases hρ with ⟨hρ₁, hρ₂⟩
  rcases hα with ⟨hα₁, hα₂⟩
  refine le_antisymm ?_ ?_
  · refine asymptoticCherryDensity_le_of_eventually_zagreb_div_cube (B :=
        α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) (C := 2000) ?_ ?_
    · have h1 : 0 ≤ ρ - α ^ 2 := by nlinarith only [hρ₁, hα₁, hα₂]
      have h2 : 0 ≤ Real.sqrt (ρ + α ^ 2) := Real.sqrt_nonneg _
      positivity
    · refine Filter.eventually_atTop.mpr ⟨2000, fun n hn hne ↦ ?_⟩
      have hl : ⌊α * (n : ℝ)⌋₊ ≤ n := le_of_constrainedGraphFamily_nonempty hne
      have hclean_ne : (cleanShiftedSplitSet n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
          ⌊α * (n : ℝ)⌋₊).Nonempty := by
        refine cleanShiftedSplitSet_nonempty hl hne fun G hG_ext hG_ord ↦ ?_
        exact (Nat.le_add_right _ _).trans
          (omegaThreshold_alpha_alpha_lb ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hG_ext hG_ord)
      rcases lt_or_ge (2 * minCleanOmega n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
          ⌊α * (n : ℝ)⌋₊) n with hcase1 | hcase2
      · have hc1 := firstZagrebIndex_le_of_minCleanOmega_case1 ⟨hρ₁, hρ₂⟩ (by omega)
          (abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ₁]) n)
          hne hclean_ne le_rfl
          (fun G hG_clean ↦ by
            have hω := omegaThreshold_alpha_alpha_lb ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn
              hG_clean.mem_extremalGraphFamily hG_clean.isOrderedConstrained
            have hn50 : 2 ≤ n / 50 := by omega
            exact ⟨by omega, by omega⟩) hcase1
        have hlt := two_mul_sub_one_add_rpow_lt_alpha_cube_add_sqrt ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩
        have hn3_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        have hn2_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
        nlinarith only [hc1, hlt, hn3_nonneg, hn2_nonneg]
      · exact firstZagrebIndex_le_alpha_alpha_case2 ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hne hclean_ne hcase2
  · exact alpha_cube_add_sqrt_le_asymptoticCherryDensity
      ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
      ⟨by linarith only [hα₁], by linarith only [hα₂]⟩
      ⟨by linarith only [hα₁], by linarith only [hα₂]⟩
      (by linarith only [hα₂])
      (by nlinarith only [hρ₁, hα₁, hα₂])
      (by nlinarith only [hρ₂, hα₁, hα₂])

end Papers.arxiv_2510_19681
