module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.ParetoStructure

/-!
# Transformation Subroutines for Threshold, Forward-Cap, and Gap Closure

This module formalizes Subroutines 1, 2, and 3 of Section 4.4 and their correctness proofs in
Appendices G.1, G.2, and G.3 of Hassaan Khalid and Bradley Sturt, *Assortment Optimization and the
Sample Average Approximation* (`arXiv:2510.00850v1`), under standard Lean axioms:

1. **Subroutine 1 (non-special threshold enforcement)**: second-highest considered revenue
   `secondMaxConsideredRev` ($\bar{r}_k'$), capping operator `subroutine1`, and `prop_subroutine_1`
   establishing chain-dual feasibility, `PropNotSpecial`, fixed-point characterization, and strict
   cut dominance whenever modified.
2. **Subroutine 2 (forward-cap enforcement)**: first-coordinate cap `subroutine2` and
   `prop_subroutine_2` establishing preservation of `ChainDualFeasible` and `PropNotSpecial`,
   satisfaction of `PropForward`, fixed-point characterization, and strict cut dominance whenever
   modified.
3. **Subroutine 3 (intermediate gap closure)**: backward-pass recursion `subroutine3`, fixed-point
   lemma `subroutine3_eq_self_of_propGap`, coordinatewise lower bound `le_subroutine3`, summand
   comparison `subroutine3_term_le`, and `prop_subroutine_3` establishing preservation of
   `ChainDualFeasible`, `PropNotSpecial`, and `PropForward`, satisfaction of `PropGap`, fixed-point
   characterization, and strict cut dominance whenever modified.

## Main declarations

* `Papers.arxiv_2510_00850.secondMaxConsideredRev`,
  `Papers.arxiv_2510_00850.secondMaxConsideredRev_nonneg`,
  `Papers.arxiv_2510_00850.secondMaxConsideredRev_lt_maxConsideredRev`,
  `Papers.arxiv_2510_00850.exists_prefProduct_eq_secondMaxConsideredRev`,
  `Papers.arxiv_2510_00850.le_secondMaxConsideredRev_of_lt_maxConsideredRev`,
  `Papers.arxiv_2510_00850.subroutine1`, `Papers.arxiv_2510_00850.prop_subroutine_1`.
* `Papers.arxiv_2510_00850.subroutine2`, `Papers.arxiv_2510_00850.prop_subroutine_2`.
* `Papers.arxiv_2510_00850.subroutine3`,
  `Papers.arxiv_2510_00850.subroutine3_eq_self_of_propGap`,
  `Papers.arxiv_2510_00850.le_subroutine3`, `Papers.arxiv_2510_00850.subroutine3_term_le`,
  `Papers.arxiv_2510_00850.prop_subroutine_3`.

## Source correspondence

* `\label{sec:transformation}`,
  `\label{appx:proof:subroutine:1:dominate}`: `secondMaxConsideredRev`,
  `secondMaxConsideredRev_nonneg`, `secondMaxConsideredRev_lt_maxConsideredRev`,
  `exists_prefProduct_eq_secondMaxConsideredRev`,
  `le_secondMaxConsideredRev_of_lt_maxConsideredRev`, `subroutine1`, `prop_subroutine_1`.
* `\label{prop:subroutine:2}`, `\label{appx:proof:subroutine:2:dominate}`:
  `subroutine2`, `prop_subroutine_2`.
* `\label{prop:subroutine:3}`,
  `\label{appx:proof:subroutine:3:dominate}`: `subroutine3`, `subroutine3_eq_self_of_propGap`,
  `le_subroutine3`, `subroutine3_term_le`, `prop_subroutine_3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset

private lemma sum_fin_succ_sub_castSucc :
    ∀ (L : ℕ) (f : Fin (L + 1) → ℝ),
      ∑ ℓ : Fin L, (f ℓ.succ - f ℓ.castSucc) = f (Fin.last L) - f 0
  | 0, _ => by simp
  | L + 1, f => by
    have hsucc : ∀ ℓ : Fin L, (ℓ.castSucc).succ = (ℓ.succ).castSucc := fun _ ↦ Fin.ext rfl
    rw [Fin.sum_univ_castSucc]
    simp only [hsucc, Fin.succ_last]
    rw [sum_fin_succ_sub_castSucc L (fun i ↦ f i.castSucc)]
    simp only [Fin.castSucc_zero]
    ring

private lemma pairIndicator_mem_and_chainDualObj {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (j : Fin (numPreferred σk)) :
    let xBar := assortmentIndicator ({prefProduct σk j.castSucc, Fin.last N} : Finset (Fin (N + 1)))
    xBar ∈ RelaxedAssortment N ∧
      ∀ γ : Fin (numPreferred σk + 1) → ℝ,
        chainDualObj r σk xBar γ =
          γ (Fin.last (numPreferred σk)) +
            (max 0 (r (prefProduct σk j.castSucc) - γ j.castSucc) - (γ j.succ - γ j.castSucc)) := by
  intro xBar
  refine ⟨binaryAssortment_subset_relaxedAssortment N
    (assortmentIndicator_mem_binaryAssortment_iff.mpr (by simp)), fun γ ↦ ?_⟩
  rw [chainDualObj_def, sum_eq_single j]
  · have hx1 : xBar (prefProduct σk j.castSucc) = 1 := by simp [xBar]
    rw [hx1, mul_one]
  · intro ℓ _ hne
    have hne_p : prefProduct σk ℓ.castSucc ≠ prefProduct σk j.castSucc := fun hp ↦
      hne (Fin.castSucc_injective _ (prefProduct_injective σk hp))
    have hx0 : xBar (prefProduct σk ℓ.castSucc) = 0 := by
      simp [xBar, hne_p, prefProduct_castSucc_ne_last σk ℓ]
    rw [hx0, mul_zero]
  · exact fun hnot ↦ absurd (mem_univ j) hnot

/-! ### 1. Subroutine 1: Second-Highest Considered Revenue and Non-Special Threshold Enforcement -/

/-- Second-highest considered revenue $\bar{r}_k' = \max \{r \in \mathcal{R}_k : r < \bar{r}_k\}$
under ranking `σk` (defaulting to `0` when no strictly smaller considered revenue exists). -/
noncomputable def secondMaxConsideredRev {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) : ℝ := by
  classical
  exact if h : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty then
    ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' h
  else 0

lemma secondMaxConsideredRev_def {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) :
    secondMaxConsideredRev r σk = by
      classical
      exact if h : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty then
        ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' h
      else 0 := rfl

/-- Under `IsAssortmentRevenue r`, `0 ≤ secondMaxConsideredRev r σk`. -/
theorem secondMaxConsideredRev_nonneg {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    (σk : Equiv.Perm (Fin (N + 1))) :
    0 ≤ secondMaxConsideredRev r σk := by
  classical
  by_cases h : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty
  · have heq : secondMaxConsideredRev r σk =
        ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' h := by
      simp only [secondMaxConsideredRev, h, ↓reduceDIte]
    obtain ⟨ℓ, hℓ⟩ := mem_consideredRevenues_iff.mp (mem_filter.mp (max'_mem _ h)).1
    rw [heq, ← hℓ]
    exact hr.nonneg _
  · simp [secondMaxConsideredRev, h]

/-- Under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, the second-highest considered revenue
is strictly smaller than `maxConsideredRev r σk`. -/
theorem secondMaxConsideredRev_lt_maxConsideredRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) :
    secondMaxConsideredRev r σk < maxConsideredRev r σk := by
  classical
  have hne : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty :=
    ⟨0, mem_filter.mpr ⟨zero_mem_consideredRevenues hr σk, maxConsideredRev_pos hr hLk⟩⟩
  have heq : secondMaxConsideredRev r σk =
      ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' hne := by
    simp only [secondMaxConsideredRev, hne, ↓reduceDIte]
  rw [heq]
  exact (mem_filter.mp (max'_mem _ hne)).2

/-- Under `IsAssortmentRevenue r`, there exists a prefix index `ℓ : Fin (numPreferred σk + 1)`
attaining `secondMaxConsideredRev r σk`. -/
theorem exists_prefProduct_eq_secondMaxConsideredRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) (σk : Equiv.Perm (Fin (N + 1))) :
    ∃ ℓ : Fin (numPreferred σk + 1), r (prefProduct σk ℓ) = secondMaxConsideredRev r σk := by
  classical
  by_cases h : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty
  · have heq : secondMaxConsideredRev r σk =
        ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' h := by
      simp only [secondMaxConsideredRev, h, ↓reduceDIte]
    rw [heq]
    exact mem_consideredRevenues_iff.mp (mem_filter.mp (max'_mem _ h)).1
  · have heq : secondMaxConsideredRev r σk = 0 := by
      simp only [secondMaxConsideredRev, h, ↓reduceDIte]
    exact ⟨Fin.last (numPreferred σk), by rw [heq, prefProduct_last, hr.last_eq_zero]⟩

/-- Any prefix product revenue strictly below `maxConsideredRev r σk` is bounded above by
`secondMaxConsideredRev r σk`. -/
theorem le_secondMaxConsideredRev_of_lt_maxConsideredRev {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {ℓ : Fin (numPreferred σk + 1)}
    (hℓ : r (prefProduct σk ℓ) < maxConsideredRev r σk) :
    r (prefProduct σk ℓ) ≤ secondMaxConsideredRev r σk := by
  classical
  have hmem : r (prefProduct σk ℓ) ∈
      (consideredRevenues r σk).filter (· < maxConsideredRev r σk) :=
    mem_filter.mpr ⟨mem_consideredRevenues_iff.mpr ⟨ℓ, rfl⟩, hℓ⟩
  have hne : ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).Nonempty := ⟨_, hmem⟩
  have heq : secondMaxConsideredRev r σk =
      ((consideredRevenues r σk).filter (· < maxConsideredRev r σk)).max' hne := by
    simp only [secondMaxConsideredRev, hne, ↓reduceDIte]
  rw [heq]
  exact le_max' _ _ hmem

/-- Subroutine 1 transformation: leaves `δ` unchanged when `PropNotSpecial r σk δ` holds, and
otherwise caps every coordinate at `secondMaxConsideredRev r σk`. -/
noncomputable def subroutine1 {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Fin (numPreferred σk + 1) → ℝ := by
  classical
  exact if PropNotSpecial r σk δ then δ else fun ℓ ↦ min (δ ℓ) (secondMaxConsideredRev r σk)

lemma subroutine1_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine1 r σk δ = by
      classical
      exact if PropNotSpecial r σk δ then δ
        else fun ℓ ↦ min (δ ℓ) (secondMaxConsideredRev r σk) := rfl

/-- When `PropNotSpecial r σk δ` holds, `subroutine1 r σk δ` returns `δ` unchanged. -/
theorem subroutine1_eq_self_of_propNotSpecial {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (h : PropNotSpecial r σk δ) :
    subroutine1 r σk δ = δ := by
  classical
  rw [subroutine1_def]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- When `¬ PropNotSpecial r σk δ`, `subroutine1 r σk δ` evaluates at `ℓ` to
`min (δ ℓ) (secondMaxConsideredRev r σk)`. -/
theorem subroutine1_apply_of_not_propNotSpecial {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (h : ¬ PropNotSpecial r σk δ) (ℓ : Fin (numPreferred σk + 1)) :
    subroutine1 r σk δ ℓ = min (δ ℓ) (secondMaxConsideredRev r σk) := by
  classical
  have hfun : subroutine1 r σk δ = fun m ↦ min (δ m) (secondMaxConsideredRev r σk) := by
    rw [subroutine1_def]
    exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h
  rw [hfun]

private lemma chainDualObj_of_le_zero_of_ge_pos {N : ℕ} (r : Fin (N + 1) → ℝ)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk) (x : Fin (N + 1) → ℝ)
    {γ : Fin (numPreferred σk + 1) → ℝ} (h0 : γ 0 ≤ r (prefProduct σk 0))
    (hpos : ∀ ℓ : Fin (numPreferred σk), 0 < ℓ.val →
      r (prefProduct σk ℓ.castSucc) ≤ γ ℓ.castSucc) :
    chainDualObj r σk x γ =
      γ (Fin.last (numPreferred σk)) -
        (∑ ℓ : Fin (numPreferred σk),
          (γ ℓ.succ - γ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) +
        (r (prefProduct σk 0) - γ 0) * x (prefProduct σk 0) := by
  let ℓ₀ : Fin (numPreferred σk) := ⟨0, hLk⟩
  have hcast0 : ℓ₀.castSucc = 0 := Fin.ext rfl
  rw [chainDualObj_def]
  have hsum :
      ∑ ℓ : Fin (numPreferred σk),
          (max 0 (r (prefProduct σk ℓ.castSucc) - γ ℓ.castSucc) - (γ ℓ.succ - γ ℓ.castSucc)) *
            x (prefProduct σk ℓ.castSucc) =
        (∑ ℓ : Fin (numPreferred σk),
            if ℓ = ℓ₀ then (r (prefProduct σk 0) - γ 0) * x (prefProduct σk 0) else 0) -
          ∑ ℓ : Fin (numPreferred σk),
            (γ ℓ.succ - γ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ℓ _ ↦ ?_
    by_cases hEq : ℓ = ℓ₀
    · subst hEq
      simp only [↓reduceIte, hcast0, max_eq_right (sub_nonneg.mpr h0)]
      ring
    · have hlt : 0 < ℓ.val := Nat.pos_of_ne_zero fun hv ↦ hEq (Fin.ext hv)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hEq), max_eq_left (sub_nonpos.mpr (hpos ℓ hlt))]
      ring
  rw [hsum, sum_ite_eq' univ ℓ₀]
  simp only [mem_univ, ↓reduceIte]
  ring

/-- Correctness of `subroutine1`: under `IsAssortmentRevenue r`, `1 ≤ numPreferred σk`, and
`δ ∈ ChainDualFeasible r σk`, the output `δ' = subroutine1 r σk δ` lies in
`ChainDualFeasible r σk`, satisfies `PropNotSpecial r σk δ'`, equals `δ` if and only if
`PropNotSpecial r σk δ` already holds, and dominates `δ` whenever `δ' ≠ δ`. -/
theorem prop_subroutine_1 {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    let δ' := subroutine1 r σk δ
    δ' ∈ ChainDualFeasible r σk ∧
      PropNotSpecial r σk δ' ∧
      (δ' = δ ↔ PropNotSpecial r σk δ) ∧
      (δ' ≠ δ → DominatesChainCut r σk δ' δ) := by
  intro δ'
  by_cases h1 : PropNotSpecial r σk δ
  · have hEq : δ' = δ := subroutine1_eq_self_of_propNotSpecial h1
    exact ⟨hEq ▸ hδ, hEq ▸ h1, ⟨fun _ ↦ h1, fun _ ↦ hEq⟩, fun hne ↦ absurd hEq hne⟩
  · let rBar' := secondMaxConsideredRev r σk
    have hδ'_apply : ∀ ℓ, δ' ℓ = min (δ ℓ) rBar' := subroutine1_apply_of_not_propNotSpecial h1
    have hT0 : thresholdIdx r σk δ = 0 :=
      le_antisymm (not_lt.mp (propNotSpecial_iff.not.mp h1)) (Fin.zero_le _)
    have hδ0_le : δ 0 ≤ r (prefProduct σk 0) := hT0 ▸ thresholdIdx_le_prefRev r σk hδ
    have hgt_pos : ∀ ℓ : Fin (numPreferred σk + 1), 0 < ℓ → r (prefProduct σk ℓ) < δ ℓ :=
      fun ℓ hpos ↦ lt_of_thresholdIdx_lt r σk (hT0 ▸ hpos)
    have hr0_eq : r (prefProduct σk 0) = maxConsideredRev r σk := by
      obtain ⟨ℓm, hℓm⟩ := exists_prefProduct_eq_maxConsideredRev r σk
      by_cases hm0 : ℓm = 0
      · rwa [← hm0]
      · exact False.elim (((hgt_pos ℓm (Fin.pos_of_ne_zero hm0)).trans_le
          (ChainDualFeasible.le_maxConsideredRev hδ ℓm)).ne hℓm)
    have hle_rBar'_pos : ∀ ℓ : Fin (numPreferred σk + 1), 0 < ℓ →
        r (prefProduct σk ℓ) ≤ rBar' := fun ℓ hpos ↦
      le_secondMaxConsideredRev_of_lt_maxConsideredRev
        ((hgt_pos ℓ hpos).trans_le (ChainDualFeasible.le_maxConsideredRev hδ ℓ))
    obtain ⟨ℓStar, hℓStar_rev⟩ := exists_prefProduct_eq_secondMaxConsideredRev hr σk
    have hℓStar_pos : 0 < ℓStar := Fin.pos_of_ne_zero fun h0 ↦ by
      rw [h0, hr0_eq] at hℓStar_rev
      exact (secondMaxConsideredRev_lt_maxConsideredRev hr hLk).ne hℓStar_rev.symm
    have hfeas : δ' ∈ ChainDualFeasible r σk := by
      rw [mem_chainDualFeasible_iff]
      refine ⟨by rw [hδ'_apply]; exact le_min hδ.1 (secondMaxConsideredRev_nonneg hr σk),
        fun a b hab ↦ by rw [hδ'_apply, hδ'_apply]; exact min_le_min_right rBar' (hδ.2.1 hab),
        by rw [hδ'_apply]; exact (min_le_left _ _).trans hδ.2.2⟩
    have h1' : PropNotSpecial r σk δ' := by
      rw [propNotSpecial_iff]
      refine hℓStar_pos.trans_le (le_thresholdIdx_of_le_prefRev r σk ?_)
      rw [hδ'_apply, hℓStar_rev]; exact min_le_right _ _
    have hne_δ' : δ' ≠ δ := fun hEq ↦ h1 (hEq ▸ h1')
    have hrBar'_lt_last : rBar' < δ (Fin.last (numPreferred σk)) :=
      (hℓStar_rev.symm ▸ hgt_pos ℓStar hℓStar_pos).trans_le (hδ.2.1 (Fin.le_last ℓStar))
    have hdom : DominatesChainCut r σk δ' δ := by
      rw [dominatesChainCut_iff]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hcpos : ∀ {ℓ : Fin (numPreferred σk)}, 0 < ℓ.val →
            (0 : Fin (numPreferred σk + 1)) < ℓ.castSucc := fun hpos ↦
          Fin.pos_iff_ne_zero.mpr fun h0 ↦ hpos.ne' (congrArg Fin.val h0)
        have hJδ := chainDualObj_of_le_zero_of_ge_pos r hLk x hδ0_le fun ℓ hpos ↦
          (hgt_pos ℓ.castSucc (hcpos hpos)).le
        have hJδ' := chainDualObj_of_le_zero_of_ge_pos (γ := δ') r hLk x
          (by rw [hδ'_apply]; exact (min_le_left _ _).trans hδ0_le) fun ℓ hpos ↦ by
            rw [hδ'_apply]
            exact le_min (hgt_pos ℓ.castSucc (hcpos hpos)).le
              (hle_rBar'_pos ℓ.castSucc (hcpos hpos))
        let g : Fin (numPreferred σk + 1) → ℝ := fun m ↦ δ m - δ' m
        have hg_max : ∀ m, g m = max 0 (δ m - rBar') := fun m ↦ by
          simp only [g, hδ'_apply]
          rcases le_total (δ m) rBar' with hle | hge
          · rw [min_eq_left hle, sub_self, max_eq_left (sub_nonpos.mpr hle)]
          · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
        have hg_mono : ∀ ℓ : Fin (numPreferred σk), 0 ≤ g ℓ.succ - g ℓ.castSucc := fun ℓ ↦ by
          rw [hg_max, hg_max, sub_nonneg]
          exact max_le_max_left 0 (sub_le_sub_right (hδ.2.1 ℓ.castSucc_le_succ) rBar')
        have hdiff : chainDualObj r σk x δ' - chainDualObj r σk x δ =
            -g (Fin.last (numPreferred σk)) +
              (∑ ℓ : Fin (numPreferred σk),
                (g ℓ.succ - g ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) +
              g 0 * x (prefProduct σk 0) := by
          rw [hJδ', hJδ]
          have hsum_g :
              (∑ ℓ : Fin (numPreferred σk),
                  (δ ℓ.succ - δ ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)) -
                ∑ ℓ : Fin (numPreferred σk),
                  (δ' ℓ.succ - δ' ℓ.castSucc) * x (prefProduct σk ℓ.castSucc) =
                ∑ ℓ : Fin (numPreferred σk),
                  (g ℓ.succ - g ℓ.castSucc) * x (prefProduct σk ℓ.castSucc) := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun ℓ _ ↦ by simp only [g]; ring
          linarith
        have hsum_le :
            ∑ ℓ : Fin (numPreferred σk),
                (g ℓ.succ - g ℓ.castSucc) * x (prefProduct σk ℓ.castSucc) ≤
              g (Fin.last (numPreferred σk)) - g 0 := by
          calc ∑ ℓ : Fin (numPreferred σk),
                (g ℓ.succ - g ℓ.castSucc) * x (prefProduct σk ℓ.castSucc)
            _ ≤ ∑ ℓ : Fin (numPreferred σk), (g ℓ.succ - g ℓ.castSucc) * 1 :=
                sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hx.1 _).2 (hg_mono ℓ)
            _ = g (Fin.last (numPreferred σk)) - g 0 := by
                simp [sum_fin_succ_sub_castSucc (numPreferred σk) g]
        have hg0_nonneg : 0 ≤ g 0 := by rw [hg_max]; exact le_max_left _ _
        have hg0_le : g 0 * x (prefProduct σk 0) ≤ g 0 := by
          nlinarith [(hx.1 (prefProduct σk 0)).2, hg0_nonneg]
        linarith
      · let xBar := assortmentIndicator ({Fin.last N} : Finset (Fin (N + 1)))
        have hxBar_eval : ∀ γ : Fin (numPreferred σk + 1) → ℝ,
            chainDualObj r σk xBar γ = γ (Fin.last (numPreferred σk)) := fun γ ↦ by
          rw [chainDualObj_def, sum_eq_zero fun ℓ _ ↦ ?_, add_zero]
          simp [xBar, prefProduct_castSucc_ne_last σk ℓ]
        refine ⟨xBar, binaryAssortment_subset_relaxedAssortment N
          (assortmentIndicator_mem_binaryAssortment_iff.mpr (mem_singleton_self _)), ?_⟩
        rw [hxBar_eval, hxBar_eval, hδ'_apply, min_eq_right hrBar'_lt_last.le]
        exact hrBar'_lt_last
    exact ⟨hfeas, h1', ⟨fun hEq ↦ absurd hEq hne_δ', fun hp ↦ absurd hp h1⟩, fun _ ↦ hdom⟩

/-! ### 2. Subroutine 2: First-Coordinate Forward-Cap Enforcement -/

/-- Subroutine 2 transformation: caps the first coordinate `δ 0` at `r (prefProduct σk 0)` while
leaving all subsequent coordinates unchanged. -/
def subroutine2 {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) : Fin (numPreferred σk + 1) → ℝ :=
  fun ℓ ↦ if ℓ = 0 then min (δ 0) (r (prefProduct σk 0)) else δ ℓ

lemma subroutine2_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine2 r σk δ =
      fun ℓ ↦ if ℓ = 0 then min (δ 0) (r (prefProduct σk 0)) else δ ℓ := rfl

@[simp, grind =]
lemma subroutine2_zero {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine2 r σk δ 0 = min (δ 0) (r (prefProduct σk 0)) := by
  simp [subroutine2_def]

@[simp, grind =]
lemma subroutine2_of_ne_zero {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (numPreferred σk + 1)} (hℓ : ℓ ≠ 0) :
    subroutine2 r σk δ ℓ = δ ℓ := by
  simp [subroutine2_def, hℓ]

/-- When `PropForward r σk δ` holds, `subroutine2 r σk δ` returns `δ` unchanged. -/
theorem subroutine2_eq_self_of_propForward {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (h : PropForward r σk δ) :
    subroutine2 r σk δ = δ := by
  ext ℓ
  by_cases h0 : ℓ = 0
  · subst h0; rw [subroutine2_zero, min_eq_left (propForward_iff.mp h)]
  · exact subroutine2_of_ne_zero r σk δ h0

/-- Correctness of `subroutine2`: under `IsAssortmentRevenue r`, `1 ≤ numPreferred σk`,
`δ ∈ ChainDualFeasible r σk`, and `PropNotSpecial r σk δ`, the output `δ' = subroutine2 r σk δ`
lies in `ChainDualFeasible r σk`, preserves `PropNotSpecial`, satisfies `PropForward`, equals `δ`
if and only if `PropForward r σk δ` already holds, and dominates `δ` whenever `δ' ≠ δ`. -/
theorem prop_subroutine_2 {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (h1 : PropNotSpecial r σk δ) :
    let δ' := subroutine2 r σk δ
    δ' ∈ ChainDualFeasible r σk ∧
      PropNotSpecial r σk δ' ∧
      PropForward r σk δ' ∧
      (δ' = δ ↔ PropForward r σk δ) ∧
      (δ' ≠ δ → DominatesChainCut r σk δ' δ) := by
  intro δ'
  by_cases h2 : PropForward r σk δ
  · have hEq : δ' = δ := subroutine2_eq_self_of_propForward h2
    exact ⟨hEq ▸ hδ, hEq ▸ h1, hEq ▸ h2, ⟨fun _ ↦ h2, fun _ ↦ hEq⟩, fun hne ↦ absurd hEq hne⟩
  · have hgt : r (prefProduct σk 0) < δ 0 := not_le.mp (propForward_iff.not.mp h2)
    have hδ'0 : δ' 0 = r (prefProduct σk 0) :=
      (subroutine2_zero r σk δ).trans (min_eq_right hgt.le)
    have hδ'_ne : ∀ {m : Fin (numPreferred σk + 1)}, m ≠ 0 → δ' m = δ m :=
      fun hm ↦ subroutine2_of_ne_zero r σk δ hm
    have hfeas : δ' ∈ ChainDualFeasible r σk := by
      rw [mem_chainDualFeasible_iff]
      refine ⟨hδ'0 ▸ hr.nonneg _, fun a b hab ↦ ?_, ?_⟩
      · by_cases ha : a = 0
        · subst ha
          by_cases hb : b = 0
          · subst hb; exact le_rfl
          · rw [hδ'0, hδ'_ne hb]; exact hgt.le.trans (hδ.2.1 (Fin.zero_le b))
        · have hb : b ≠ 0 := fun hb0 ↦ ha (le_antisymm (hb0 ▸ hab) (Fin.zero_le a))
          rw [hδ'_ne ha, hδ'_ne hb]; exact hδ.2.1 hab
      · have hlast_ne : Fin.last (numPreferred σk) ≠ 0 :=
          (Fin.pos_iff_ne_zero.mp (Fin.lt_def.mpr hLk))
        rw [hδ'_ne hlast_ne]; exact hδ.2.2
    have h1' : PropNotSpecial r σk δ' := by
      rw [propNotSpecial_iff] at h1 ⊢
      refine h1.trans_le (le_thresholdIdx_of_le_prefRev r σk ?_)
      rw [hδ'_ne h1.ne']; exact thresholdIdx_le_prefRev r σk hδ
    have h2' : PropForward r σk δ' := by rw [propForward_iff, hδ'0]
    have hne_δ' : δ' ≠ δ := fun hEq ↦ h2 (hEq ▸ h2')
    have hdiff_obj : ∀ x : Fin (N + 1) → ℝ,
        chainDualObj r σk x δ' - chainDualObj r σk x δ =
          (r (prefProduct σk 0) - δ 0) * x (prefProduct σk 0) := fun x ↦ by
      rw [chainDualObj_eq_sum_chainTermObj r σk hLk x δ',
        chainDualObj_eq_sum_chainTermObj r σk hLk x δ, ← sum_sub_distrib, sum_eq_single 0]
      · rw [chainTermObj_zero, chainTermObj_zero, hδ'0, sub_self, max_eq_left le_rfl,
          max_eq_left (sub_nonpos.mpr hgt.le)]
        ring
      · intro ℓ _ hℓ0; rw [hδ'_ne hℓ0, sub_self]
      · exact fun hnot ↦ absurd (mem_univ 0) hnot
    have hdom : DominatesChainCut r σk δ' δ := by
      rw [dominatesChainCut_iff]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · have hle : (r (prefProduct σk 0) - δ 0) * x (prefProduct σk 0) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le) (hx.1 _).1
        linarith [hdiff_obj x]
      · obtain ⟨hxBar, _⟩ := pairIndicator_mem_and_chainDualObj r σk ⟨0, hLk⟩
        let xBar := assortmentIndicator ({prefProduct σk 0, Fin.last N} : Finset (Fin (N + 1)))
        have hxBar0 : xBar (prefProduct σk 0) = 1 := by simp [xBar]
        refine ⟨xBar, hxBar, ?_⟩
        have hd := hdiff_obj xBar
        rw [hxBar0, mul_one] at hd
        linarith
    exact ⟨hfeas, h1', h2', ⟨fun hEq ↦ absurd hEq hne_δ', fun hp ↦ absurd hp h2⟩, fun _ ↦ hdom⟩

/-! ### 3. Subroutine 3: Backward-Pass Intermediate Gap Closure -/

/-- Subroutine 3 transformation: backward pass keeping `δ' (Fin.last L_k) = δ (Fin.last L_k)` and
`δ' 0 = δ 0`, and setting intermediate coordinates `δ' ℓ.castSucc` (`0 < ℓ.val`) to `δ ℓ.castSucc`
when `r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc` and `min (r (prefProduct σk ℓ.castSucc))
(δ' ℓ.succ)` otherwise. -/
noncomputable def subroutine3 {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) : ℝ :=
  if ℓ.val = 0 then
    δ 0
  else if hL : ℓ.val < numPreferred σk then
    by
      classical
      exact if r (prefProduct σk ℓ) ≤ δ ℓ then δ ℓ
        else min (r (prefProduct σk ℓ)) (subroutine3 r σk δ ⟨ℓ.val + 1, Nat.succ_lt_succ hL⟩)
  else
    δ (Fin.last (numPreferred σk))
termination_by numPreferred σk - ℓ.val
decreasing_by omega

lemma subroutine3_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) (ℓ : Fin (numPreferred σk + 1)) :
    subroutine3 r σk δ ℓ =
      if ℓ.val = 0 then
        δ 0
      else if hL : ℓ.val < numPreferred σk then
        by
          classical
          exact if r (prefProduct σk ℓ) ≤ δ ℓ then δ ℓ
            else min (r (prefProduct σk ℓ)) (subroutine3 r σk δ ⟨ℓ.val + 1, Nat.succ_lt_succ hL⟩)
      else
        δ (Fin.last (numPreferred σk)) := by
  rw [subroutine3]

@[simp, grind =]
lemma subroutine3_zero {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine3 r σk δ 0 = δ 0 := by
  rw [subroutine3_def]; simp

@[simp, grind =]
lemma subroutine3_last {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    subroutine3 r σk δ (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk)) := by
  rw [subroutine3_def]
  by_cases h0 : numPreferred σk = 0
  · have hlast0 : Fin.last (numPreferred σk) = 0 := Fin.ext h0
    simp [h0, hlast0]
  · simp [h0]

@[simp]
lemma subroutine3_castSucc_of_pos {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (numPreferred σk)} (hℓ : 0 < ℓ.val)
    [Decidable (r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc)] :
    subroutine3 r σk δ ℓ.castSucc =
      if r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc then δ ℓ.castSucc
      else min (r (prefProduct σk ℓ.castSucc)) (subroutine3 r σk δ ℓ.succ) := by
  classical
  rw [subroutine3_def]
  have hne : (ℓ.castSucc).val ≠ 0 := hℓ.ne'
  have hlt : (ℓ.castSucc).val < numPreferred σk := ℓ.isLt
  simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
  have hsucc : (⟨(ℓ.castSucc).val + 1, Nat.succ_lt_succ hlt⟩ : Fin (numPreferred σk + 1)) =
      ℓ.succ := Fin.ext rfl
  rw [hsucc]
  congr!

lemma subroutine3_castSucc_of_le {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (numPreferred σk)} (hℓ : 0 < ℓ.val)
    (hle : r (prefProduct σk ℓ.castSucc) ≤ δ ℓ.castSucc) :
    subroutine3 r σk δ ℓ.castSucc = δ ℓ.castSucc := by
  classical
  rw [subroutine3_castSucc_of_pos r σk δ hℓ, ite_eq_left_iff.mpr fun h ↦ absurd hle h]

lemma subroutine3_castSucc_of_lt {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) {ℓ : Fin (numPreferred σk)} (hℓ : 0 < ℓ.val)
    (hlt : δ ℓ.castSucc < r (prefProduct σk ℓ.castSucc)) :
    subroutine3 r σk δ ℓ.castSucc =
      min (r (prefProduct σk ℓ.castSucc)) (subroutine3 r σk δ ℓ.succ) := by
  classical
  rw [subroutine3_castSucc_of_pos r σk δ hℓ,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hlt)]

private lemma fin_backward_induction {L : ℕ} (P : Fin (L + 1) → Prop)
    (h0 : P 0) (hlast : P (Fin.last L))
    (hstep : ∀ j : Fin L, 0 < j.val → P j.succ → P j.castSucc) (m : Fin (L + 1)) :
    P m := by
  suffices ∀ (rem : ℕ) (u : Fin (L + 1)), L - u.val = rem → P u from this (L - m.val) m rfl
  intro rem
  induction rem with
  | zero =>
    intro u hrem
    have heq : u = Fin.last L := Fin.ext (by simp only [Fin.val_last]; have := u.isLt; omega)
    exact heq ▸ hlast
  | succ rem ih =>
    intro u hrem
    by_cases hu0 : u.val = 0
    · exact (Fin.ext hu0 : u = 0) ▸ h0
    · let j : Fin L := ⟨u.val, by omega⟩
      have hj : j.castSucc = u := Fin.ext rfl
      exact hj ▸ hstep j (Nat.pos_of_ne_zero hu0)
        (ih j.succ (by simp only [j, Fin.val_succ]; omega))

/-- Whenever `δ` already satisfies `PropGap r σk δ`, `subroutine3 r σk δ` leaves `δ` unchanged. -/
theorem subroutine3_eq_self_of_propGap {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hgap : PropGap r σk δ) :
    subroutine3 r σk δ = δ := by
  ext m
  refine fin_backward_induction (fun u ↦ subroutine3 r σk δ u = δ u)
    (subroutine3_zero r σk δ) (subroutine3_last r σk δ) (fun j hpos ih ↦ ?_) m
  rcases le_or_gt (r (prefProduct σk j.castSucc)) (δ j.castSucc) with hle | hlt
  · exact subroutine3_castSucc_of_le r σk δ hpos hle
  · rw [subroutine3_castSucc_of_lt r σk δ hpos hlt, ih, ← propGap_iff.mp hgap j hpos hlt,
      min_eq_right hlt.le]

/-- Coordinatewise lower bound for `subroutine3`: for every `δ ∈ ChainDualFeasible r σk` and every
index `ℓ : Fin (numPreferred σk + 1)`, `δ ℓ ≤ subroutine3 r σk δ ℓ`. -/
theorem le_subroutine3 {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (ℓ : Fin (numPreferred σk + 1)) :
    δ ℓ ≤ subroutine3 r σk δ ℓ := by
  refine fin_backward_induction (fun u ↦ δ u ≤ subroutine3 r σk δ u)
    (by rw [subroutine3_zero]) (by rw [subroutine3_last]) (fun j hpos ih ↦ ?_) ℓ
  rcases le_or_gt (r (prefProduct σk j.castSucc)) (δ j.castSucc) with hle | hlt
  · rw [subroutine3_castSucc_of_le r σk δ hpos hle]
  · rw [subroutine3_castSucc_of_lt r σk δ hpos hlt]
    exact le_min hlt.le ((hδ.2.1 j.castSucc_le_succ).trans ih)

/-- Termwise objective coefficient comparison for `subroutine3`: for every
`δ ∈ ChainDualFeasible r σk` and every `ℓ : Fin (numPreferred σk)`, the `ℓ`-th coefficient of
`chainDualObj` at `subroutine3 r σk δ` is at most that at `δ`. -/
theorem subroutine3_term_le {N : ℕ} {r : Fin (N + 1) → ℝ} {σk : Equiv.Perm (Fin (N + 1))}
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (ℓ : Fin (numPreferred σk)) :
    let δ' := subroutine3 r σk δ
    max 0 (r (prefProduct σk ℓ.castSucc) - δ' ℓ.castSucc) - (δ' ℓ.succ - δ' ℓ.castSucc) ≤
      max 0 (r (prefProduct σk ℓ.castSucc) - δ ℓ.castSucc) - (δ ℓ.succ - δ ℓ.castSucc) := by
  intro δ'
  have hsucc_le : δ ℓ.succ ≤ δ' ℓ.succ := le_subroutine3 hδ ℓ.succ
  by_cases h0 : ℓ.val = 0
  · have hδ'0 : δ' ℓ.castSucc = δ ℓ.castSucc :=
      (Fin.ext h0 : ℓ.castSucc = 0) ▸ subroutine3_zero r σk δ
    rw [hδ'0]; linarith
  · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
    rcases le_or_gt (r (prefProduct σk ℓ.castSucc)) (δ ℓ.castSucc) with hle | hlt
    · have hδ'c : δ' ℓ.castSucc = δ ℓ.castSucc := subroutine3_castSucc_of_le r σk δ hpos hle
      rw [hδ'c]; linarith
    · have hδ'c : δ' ℓ.castSucc = min (r (prefProduct σk ℓ.castSucc)) (δ' ℓ.succ) :=
        subroutine3_castSucc_of_lt r σk δ hpos hlt
      rw [max_eq_right (sub_nonneg.mpr (hδ'c ▸ min_le_left _ _)),
        max_eq_right (sub_nonneg.mpr hlt.le)]
      linarith

private lemma fin_monotone_of_castSucc_le_succ {L : ℕ} {f : Fin (L + 1) → ℝ}
    (hstep : ∀ ℓ : Fin L, f ℓ.castSucc ≤ f ℓ.succ) :
    Monotone f := by
  intro a b hab
  suffices ∀ (d : ℕ) (u v : Fin (L + 1)), v.val - u.val = d → u ≤ v → f u ≤ f v from
    this (b.val - a.val) a b rfl hab
  intro d
  induction d with
  | zero =>
    intro u v hd huv
    exact (Fin.ext (by have := Fin.le_def.mp huv; omega) : u = v) ▸ le_rfl
  | succ d ih =>
    intro u v hd huv
    let j : Fin L := ⟨u.val, by have := v.isLt; omega⟩
    have hj_cast : j.castSucc = u := Fin.ext rfl
    have hj_le : j.succ ≤ v := Fin.le_def.mpr (by simp only [j, Fin.val_succ]; omega)
    exact (hj_cast ▸ hstep j).trans (ih j.succ v (by simp only [j, Fin.val_succ]; omega) hj_le)

/-- Correctness of `subroutine3`: under `IsAssortmentRevenue r`, `1 ≤ numPreferred σk`,
`δ ∈ ChainDualFeasible r σk`, `PropNotSpecial r σk δ`, and `PropForward r σk δ`, the output
`δ' = subroutine3 r σk δ` lies in `ChainDualFeasible r σk`, preserves `PropNotSpecial` and
`PropForward`, satisfies `PropGap`, equals `δ` if and only if `PropGap r σk δ` already holds, and
dominates `δ` whenever `δ' ≠ δ`. -/
theorem prop_subroutine_3 {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (h1 : PropNotSpecial r σk δ) (h2 : PropForward r σk δ) :
    let δ' := subroutine3 r σk δ
    δ' ∈ ChainDualFeasible r σk ∧
      PropNotSpecial r σk δ' ∧
      PropForward r σk δ' ∧
      PropGap r σk δ' ∧
      (δ' = δ ↔ PropGap r σk δ) ∧
      (δ' ≠ δ → DominatesChainCut r σk δ' δ) := by
  intro δ'
  have hδ'0 : δ' 0 = δ 0 := subroutine3_zero r σk δ
  have hδ'L : δ' (Fin.last (numPreferred σk)) = δ (Fin.last (numPreferred σk)) :=
    subroutine3_last r σk δ
  have hfeas : δ' ∈ ChainDualFeasible r σk := by
    rw [mem_chainDualFeasible_iff]
    refine ⟨hδ'0 ▸ hδ.1, fin_monotone_of_castSucc_le_succ fun ℓ ↦ ?_, hδ'L ▸ hδ.2.2⟩
    by_cases h0 : ℓ.val = 0
    · have hc0 : ℓ.castSucc = 0 := Fin.ext h0
      rw [hc0, hδ'0]
      exact (hδ.2.1 (Fin.zero_le ℓ.succ)).trans (le_subroutine3 hδ ℓ.succ)
    · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero h0
      rcases le_or_gt (r (prefProduct σk ℓ.castSucc)) (δ ℓ.castSucc) with hle | hlt
      · have hc : δ' ℓ.castSucc = δ ℓ.castSucc := subroutine3_castSucc_of_le r σk δ hpos hle
        rw [hc]
        exact (hδ.2.1 ℓ.castSucc_le_succ).trans (le_subroutine3 hδ ℓ.succ)
      · have hc : δ' ℓ.castSucc = min (r (prefProduct σk ℓ.castSucc)) (δ' ℓ.succ) :=
          subroutine3_castSucc_of_lt r σk δ hpos hlt
        rw [hc]; exact min_le_right _ _
  have h1' : PropNotSpecial r σk δ' := by
    rw [propNotSpecial_iff] at h1 ⊢
    let ℓStar := thresholdIdx r σk δ
    have hle_Star : δ ℓStar ≤ r (prefProduct σk ℓStar) := thresholdIdx_le_prefRev r σk hδ
    by_cases hlast : ℓStar = Fin.last (numPreferred σk)
    · have hδ'_last : δ' (Fin.last (numPreferred σk)) ≤
          r (prefProduct σk (Fin.last (numPreferred σk))) := by
        rw [hδ'L, prefProduct_last, hr.last_eq_zero]
        have hle0 := hlast ▸ hle_Star
        rwa [prefProduct_last, hr.last_eq_zero] at hle0
      have hpos_last : (0 : Fin (numPreferred σk + 1)) < Fin.last (numPreferred σk) :=
        Fin.lt_def.mpr hLk
      exact hpos_last.trans_le (le_thresholdIdx_of_le_prefRev r σk hδ'_last)
    · let j : Fin (numPreferred σk) :=
        ⟨ℓStar.val, Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last _) hlast)⟩
      have hj_cast : j.castSucc = ℓStar := Fin.ext rfl
      have hj_pos : 0 < j.val := Fin.lt_def.mp h1
      have hδ'_le : δ' ℓStar ≤ r (prefProduct σk ℓStar) := by
        rw [← hj_cast]
        rcases le_or_gt (r (prefProduct σk j.castSucc)) (δ j.castSucc) with hle | hlt
        · have hc : δ' j.castSucc = δ j.castSucc := subroutine3_castSucc_of_le r σk δ hj_pos hle
          rw [hc, hj_cast]; exact hle_Star
        · have hc : δ' j.castSucc = min (r (prefProduct σk j.castSucc)) (δ' j.succ) :=
            subroutine3_castSucc_of_lt r σk δ hj_pos hlt
          rw [hc]; exact min_le_left _ _
      exact h1.trans_le (le_thresholdIdx_of_le_prefRev r σk hδ'_le)
  have h2' : PropForward r σk δ' := by rw [propForward_iff, hδ'0]; exact propForward_iff.mp h2
  have h3' : PropGap r σk δ' := by
    rw [propGap_iff]
    intro ℓ hpos hlt
    rcases le_or_gt (r (prefProduct σk ℓ.castSucc)) (δ ℓ.castSucc) with hle | hlt_δ
    · have hc : δ' ℓ.castSucc = δ ℓ.castSucc := subroutine3_castSucc_of_le r σk δ hpos hle
      exact absurd hlt (not_lt_of_ge (hc ▸ hle))
    · have hc : δ' ℓ.castSucc = min (r (prefProduct σk ℓ.castSucc)) (δ' ℓ.succ) :=
        subroutine3_castSucc_of_lt r σk δ hpos hlt_δ
      rcases le_total (r (prefProduct σk ℓ.castSucc)) (δ' ℓ.succ) with hmin | hmin
      · rw [hc, min_eq_left hmin] at hlt; exact absurd hlt (lt_irrefl _)
      · exact hc.trans (min_eq_right hmin)
  refine ⟨hfeas, h1', h2', h3', ⟨fun hEq ↦ hEq ▸ h3', subroutine3_eq_self_of_propGap⟩, fun hne ↦ ?_⟩
  rw [dominatesChainCut_iff]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [chainDualObj_def, chainDualObj_def, hδ'L]
    exact add_le_add_right (sum_le_sum fun ℓ _ ↦
      mul_le_mul_of_nonneg_right (subroutine3_term_le hδ ℓ) (hx.1 _).1) _
  · classical
    have hex : ∃ m : Fin (numPreferred σk + 1), δ m < δ' m := by
      by_contra! hall
      exact hne (funext fun m ↦ le_antisymm (hall m) (le_subroutine3 hδ m))
    let S := univ.filter fun m : Fin (numPreferred σk + 1) ↦ δ m < δ' m
    have hSne : S.Nonempty := ⟨hex.choose, mem_filter.mpr ⟨mem_univ _, hex.choose_spec⟩⟩
    let ℓStar := S.min' hSne
    have hℓStar_gt : δ ℓStar < δ' ℓStar := (mem_filter.mp (min'_mem S hSne)).2
    have hlt_eq : ∀ m : Fin (numPreferred σk + 1), m < ℓStar → δ' m = δ m := fun m hm ↦
      le_antisymm (not_lt.mp fun hgt ↦
        not_le_of_gt hm (min'_le S m (mem_filter.mpr ⟨mem_univ m, hgt⟩))) (le_subroutine3 hδ m)
    have hℓStar_ne0 : ℓStar ≠ 0 := fun h0 ↦ (h0 ▸ hℓStar_gt).ne' hδ'0
    have hℓStar_neL : ℓStar ≠ Fin.last (numPreferred σk) := fun hL ↦ (hL ▸ hℓStar_gt).ne' hδ'L
    have hℓStar_pos : 0 < ℓStar.val := Fin.pos_of_ne_zero hℓStar_ne0
    have hℓStar_ltL : ℓStar.val < numPreferred σk :=
      Fin.lt_def.mp (lt_of_le_of_ne (Fin.le_last _) hℓStar_neL)
    let j : Fin (numPreferred σk) := ⟨ℓStar.val - 1, by omega⟩
    have hj_succ : j.succ = ℓStar := Fin.ext (by simp only [j, Fin.val_succ]; omega)
    have hj_cast_eq : δ' j.castSucc = δ j.castSucc :=
      hlt_eq j.castSucc (hj_succ ▸ j.castSucc_lt_succ)
    obtain ⟨hxBar_mem, hxBar_eval⟩ := pairIndicator_mem_and_chainDualObj r σk j
    refine ⟨_, hxBar_mem, ?_⟩
    rw [hxBar_eval, hxBar_eval, hδ'L, hj_cast_eq, hj_succ]
    linarith

end Papers.arxiv_2510_00850
