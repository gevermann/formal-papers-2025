module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25861.Movement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reorganization, Relocation, and Main Competitiveness Theorems

This module formalizes Section 3.3.2 (Reorganization and Relocation) and the two main theorems
of Christian Coester and Tze-Yang Poon, *Online 3-Taxi on General Metrics* (`arXiv:2510.25861`):

## Main results

- `reorg_sigma_le`: **Lemma (Section 3.3.2, `main.tex:407-409`)**: `ΔΣ_t^org ≤ 0`.
- `claim_x2NotMatchedToR`: **Claim `claim:x2NotMatchedTor`** (`main.tex:429-431`).
- `claim_reorg_stay_pairCost_le`: **Claim (Section 3.3.2, `main.tex:441-443`)**: `x₂`'s matching
  contribution does not increase during reorganization when its partner is unchanged.
- `reorg_matching_le`: **Lemma `lemma:nonMovementCases`** (`main.tex:415-417`):
  `ΔM_t^org ≤ ψ · OPT_t`.
- `reloc_potential_le`: **Lemma (Section 3.3.2, `main.tex:470-472`)**: `ΔΦ_t^rel ≤ 0`.
- `tripodTracker_cost_le_opt`, `tripodTracker_isCompetitive`: **Theorem (Section 3.3.2,
  `main.tex:481-483`)**: `TripodTracker` is `κ`-competitive for the hard 3-taxi problem on any
  metric space.
- `exists_competitive_threeTaxi`: **Theorem (Section 1, `main.tex:81-83`)**: there exists an
  `O(1)`-competitive deterministic online algorithm for the 3-taxi problem on general metric
  spaces.
- `nonvacuity_euclideanPlane`: concrete non-degenerate intended-domain witness on `ℝ × ℝ` with
  3 distinct taxis and positive `OPT`.
-/

public section

namespace Papers.arxiv_2510_25861

universe u

/-! ### Symmetry Between Passive Taxis `x₂` and `x₃` -/

private def TrackerState.swap23 {E : Type u} (st : TrackerState E) : TrackerState E :=
  ⟨st.x₁, st.x₃, st.x₂, st.ℓ₃, st.ℓ₂⟩

private theorem validState_swap23 {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} (hv : ValidState st) : ValidState st.swap23 :=
  validState_iff.2 ⟨hv.ℓ₃_nonneg, hv.ℓ₂_nonneg, by
    simp only [TrackerState.swap23, dist_comm]; linarith [hv.sum_le]⟩

private theorem matchingPotential_swap23 {E : Type u} [PseudoMetricSpace E]
    (ψ : ℝ) (st : TrackerState E) (y : TaxiTriple E) :
    matchingPotential ψ st.swap23 y = matchingPotential ψ st y := by
  rw [matchingPotential_eq, matchingPotential_eq, min_comm]
  congr 1 <;> (rw [matchingCost_eq, matchingCost_eq]; simp only [TrackerState.swap23]; ring)

private theorem sigmaPotential_swap23 {E : Type u} [PseudoMetricSpace E]
    (st : TrackerState E) : sigmaPotential st.swap23 = sigmaPotential st := by
  rw [sigmaPotential_eq, sigmaPotential_eq]
  simp only [TrackerState.swap23, min_comm, dist_comm]
  ring_nf

/-! ### Reorganization `Σ` Lemma (`main.tex:407-413`) -/

private theorem reorg3_sigma_le {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} (hv : ValidState st) :
    sigmaPotential
      ⟨st.x₃, st.x₂, st.x₁,
       min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂),
       max 0 (st.ℓ₃ - dist st.x₁ st.x₃)⟩ ≤ sigmaPotential st := by
  obtain ⟨hℓ₂, hℓ₃, hsum⟩ := validState_iff.1 hv
  set f1 := arm st.x₁ st.x₂ st.x₃
  set f2 := arm st.x₂ st.x₁ st.x₃
  set f3 := arm st.x₃ st.x₁ st.x₂
  have hf12 : f1 + f2 = dist st.x₁ st.x₂ := arm_add_arm_eq_dist st.x₁ st.x₂ st.x₃
  have hf13 : f1 + f3 = dist st.x₁ st.x₃ := by
    change arm st.x₁ st.x₂ st.x₃ + arm st.x₃ st.x₁ st.x₂ = dist st.x₁ st.x₃
    rw [arm_comm st.x₁ st.x₂ st.x₃]; exact arm_add_arm_eq_dist st.x₁ st.x₃ st.x₂
  have hf23 : f2 + f3 = dist st.x₂ st.x₃ := by
    change arm st.x₂ st.x₁ st.x₃ + arm st.x₃ st.x₁ st.x₂ = dist st.x₂ st.x₃
    rw [arm_comm st.x₂ st.x₁ st.x₃, arm_comm st.x₃ st.x₁ st.x₂]
    exact arm_add_arm_eq_dist st.x₂ st.x₃ st.x₁
  have hf1_nn : 0 ≤ f1 := arm_nonneg st.x₁ st.x₂ st.x₃
  rw [sigmaPotential_eq, sigmaPotential_eq]
  dsimp only
  by_cases h3 : st.ℓ₃ ≤ dist st.x₁ st.x₃
  · have hmax : max 0 (st.ℓ₃ - dist st.x₁ st.x₃) = 0 := max_eq_left (by linarith)
    rw [hmax]
    have hmin_le : min (min (st.ℓ₂ + f1) (dist st.x₁ st.x₂)) 0 ≤ 0 := min_le_right _ _
    have hgap_nn : 0 ≤ dist st.x₂ st.x₁ - min (st.ℓ₂ + f1) (dist st.x₁ st.x₂) - 0 := by
      rw [dist_comm st.x₂ st.x₁]; linarith [min_le_right (st.ℓ₂ + f1) (dist st.x₁ st.x₂)]
    rw [max_eq_left (by linarith)]
    exact le_max_left _ _
  · push Not at h3
    have hmax : max 0 (st.ℓ₃ - dist st.x₁ st.x₃) = st.ℓ₃ - dist st.x₁ st.x₃ :=
      max_eq_right (by linarith)
    have hmin2 : min (st.ℓ₂ + f1) (dist st.x₁ st.x₂) = st.ℓ₂ + f1 :=
      min_eq_left (by linarith)
    rw [hmax, hmin2]
    apply max_le_max_left 0
    have hdist21 : dist st.x₂ st.x₁ = dist st.x₁ st.x₂ := dist_comm st.x₂ st.x₁
    have hmin_new : min (st.ℓ₂ + f1) (st.ℓ₃ - dist st.x₁ st.x₃) ≤ min st.ℓ₂ st.ℓ₃ + f1 := by
      rcases le_total st.ℓ₂ st.ℓ₃ with h23 | h32
      · rw [min_eq_left h23]; exact min_le_left _ _
      · rw [min_eq_right h32]
        exact le_trans (min_le_right _ _) (by linarith [dist_nonneg (x := st.x₁) (y := st.x₃)])
    linarith

/-- **Lemma (Section 3.3.2, `main.tex:407-409`)**: during reorganization it holds that
`ΔΣ_t^org ≤ 0`. -/
theorem reorg_sigma_le {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} (hv : ValidState st) (r : E) :
    sigmaPotential (reorgPhase st r) ≤ sigmaPotential st := by
  cases hidx : reorgIdx st r
  · rw [reorgPhase_of_active hidx]
  · rw [reorgPhase_of_passive2 hidx]
    have hsw := reorg3_sigma_le (validState_swap23 hv)
    rw [sigmaPotential_swap23] at hsw
    have heq : sigmaPotential
        ⟨st.x₂, st.x₁, st.x₃,
         max 0 (st.ℓ₂ - dist st.x₁ st.x₂),
         min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃)⟩ =
      sigmaPotential
        ⟨st.x₂, st.x₃, st.x₁,
         min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃),
         max 0 (st.ℓ₂ - dist st.x₁ st.x₂)⟩ := by
      rw [sigmaPotential_eq, sigmaPotential_eq]
      dsimp only
      rw [min_comm, dist_comm st.x₁ st.x₃]
      ring_nf
    rw [heq]
    exact hsw
  · rw [reorgPhase_of_passive3 hidx]
    exact reorg3_sigma_le hv

/-! ### Reorganization Claims and Lemma `lemma:nonMovementCases` (`main.tex:415-466`) -/

/-- **Claim `claim:x2NotMatchedTor`** (`main.tex:429-431`): before reorganization when `x₃ = r`
and an offline taxi is at `r`, either the active offline taxi `y₁ = r` (so `x₁` is matched to
`r`) or there exists a minimum matching where `x₃` is matched to `r`. -/
theorem claim_x2NotMatchedToR {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < 1) {st : TrackerState E} {r : E}
    (hx3 : st.x₃ = r) (y : TaxiTriple E) (hy : y.x₁ = r ∨ y.x₂ = r ∨ y.x₃ = r) :
    y.x₁ = r ∨
      (y.x₃ = r ∧ matchingPotential ψ st y = matchingCost ψ st y.x₁ y.x₂ r) ∨
      (y.x₂ = r ∧ matchingPotential ψ st y = matchingCost ψ st y.x₁ y.x₃ r) := by
  rcases hy with h1 | h2 | h3
  · exact Or.inl h1
  · right; right
    refine ⟨h2, ?_⟩
    rw [matchingPotential_eq]
    have hle : matchingCost ψ st y.x₁ y.x₃ r ≤ matchingCost ψ st y.x₁ r y.x₃ := by
      rw [matchingCost_eq, matchingCost_eq]
      have hb := (branchingPointOrder_iff_arm hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ st.ℓ₃ r y.x₃).2
        (by rw [← hx3, arm_diag]; exact arm_le_dist_left _ _ _)
      linarith
    rw [h2, min_eq_right hle]
  · right; left
    refine ⟨h3, ?_⟩
    rw [matchingPotential_eq]
    have hle : matchingCost ψ st y.x₁ y.x₂ r ≤ matchingCost ψ st y.x₁ r y.x₂ := by
      rw [matchingCost_eq, matchingCost_eq]
      have hb := (branchingPointOrder_iff_arm hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ st.ℓ₃ r y.x₂).2
        (by rw [← hx3, arm_diag]; exact arm_le_dist_left _ _ _)
      linarith
    rw [h3, min_eq_left hle]

/-- **Claim (Section 3.3.2, `main.tex:441-443`)**: if `x₃` serves the request and `x₂`'s
matched partner `y₂` does not change, then `x₂`'s matching contribution does not increase after
reorganization. -/
theorem claim_reorg_stay_pairCost_le {E : Type u} [PseudoMetricSpace E]
    {ψ : ℝ} (hψ0 : 0 ≤ ψ) (x₁ x₂ x₃ y₂ : E) (ℓ₂ : ℝ) :
    let ℓ₂' := min (ℓ₂ + arm x₁ x₂ x₃) (dist x₁ x₂)
    pairCost ψ x₂ x₁ ℓ₂' y₂ ≤ pairCost ψ x₂ x₃ ℓ₂ y₂ := by
  dsimp only
  rw [pairCost_eq, pairCost_eq]
  have hmax : max 0 (arm x₂ x₁ y₂ - min (ℓ₂ + arm x₁ x₂ x₃) (dist x₁ x₂)) ≤
      max 0 (arm x₂ x₃ y₂ - ℓ₂) := by
    rcases le_total (ℓ₂ + arm x₁ x₂ x₃) (dist x₁ x₂) with hle | hge
    · rw [min_eq_left hle]
      apply max_le_max_left 0
      have htri : 0 ≤ arm x₁ x₂ x₃ + arm x₂ x₃ y₂ - arm x₂ x₁ y₂ := by
        rw [arm_eq, arm_eq, arm_eq, dist_comm x₂ x₁]
        linarith [dist_triangle x₃ x₁ y₂, dist_comm x₃ x₁]
      linarith
    · rw [min_eq_right hge]
      have hle' : arm x₂ x₁ y₂ ≤ dist x₁ x₂ := by
        rw [dist_comm]; exact arm_le_dist_left x₂ x₁ y₂
      rw [max_eq_left (by linarith)]
      exact le_max_left _ _
  nlinarith

private theorem reorg_active_online_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) {st : TrackerState E} {r : E} (hx1 : st.x₁ = r)
    (y : TaxiTriple E) (i : TaxiIdx) :
    matchingPotential p.ψ st ((y.moveOne i r).reindex i) -
      matchingPotential p.ψ st (y.moveOne i r) ≤ 0 := by
  have hψ0 := le_of_lt p.hψ_pos
  have hψ1 := le_of_lt p.hψ_lt
  cases i
  · simp
  · -- Offline passive2 moved to `r`: `yOff = (y.x₁, r, y.x₃)`, `yNew = (r, y.x₁, y.x₃)`
    simp only [TaxiTriple.moveOne_passive2, TaxiTriple.reindex_passive2]
    rw [matchingPotential_eq, matchingPotential_eq]
    rcases min_cases (matchingCost p.ψ st y.x₁ r y.x₃) (matchingCost p.ψ st y.x₁ y.x₃ r)
      with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      have hle := min_le_left (matchingCost p.ψ st r y.x₁ y.x₃) (matchingCost p.ψ st r y.x₃ y.x₁)
      simp only [matchingCost_eq] at hle ⊢
      have hlip := pairCost_sub_le hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ r y.x₁
      rw [hx1, dist_self] at hle ⊢
      linarith
    · rw [hm]
      have hle := min_le_right (matchingCost p.ψ st r y.x₁ y.x₃) (matchingCost p.ψ st r y.x₃ y.x₁)
      simp only [matchingCost_eq] at hle ⊢
      have hlip := pairCost_sub_le hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ r y.x₁
      rw [hx1, dist_self] at hle ⊢
      linarith
  · -- Offline passive3 moved to `r`: `yOff = (y.x₁, y.x₂, r)`, `yNew = (r, y.x₂, y.x₁)`
    simp only [TaxiTriple.moveOne_passive3, TaxiTriple.reindex_passive3]
    rw [matchingPotential_eq, matchingPotential_eq]
    rcases min_cases (matchingCost p.ψ st y.x₁ y.x₂ r) (matchingCost p.ψ st y.x₁ r y.x₂)
      with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      have hle := min_le_left (matchingCost p.ψ st r y.x₂ y.x₁) (matchingCost p.ψ st r y.x₁ y.x₂)
      simp only [matchingCost_eq] at hle ⊢
      have hlip := pairCost_sub_le hψ0 hψ1 st.x₃ st.x₂ st.ℓ₃ r y.x₁
      rw [hx1, dist_self] at hle ⊢
      linarith
    · rw [hm]
      have hle := min_le_right (matchingCost p.ψ st r y.x₂ y.x₁) (matchingCost p.ψ st r y.x₁ y.x₂)
      simp only [matchingCost_eq] at hle ⊢
      have hlip := pairCost_sub_le hψ0 hψ1 st.x₂ st.x₃ st.ℓ₂ r y.x₁
      rw [hx1, dist_self] at hle ⊢
      linarith

private theorem reorg_passive3_matching_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) {st : TrackerState E} {r : E}
    (hv : ValidState st) (hx3 : st.x₃ = r)
    (y : TaxiTriple E) (i : TaxiIdx)
    (hx1_le : dist st.x₁ r ≤ dist (y.get .active) r) :
    let stNew : TrackerState E :=
      ⟨st.x₃, st.x₂, st.x₁,
       min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂),
       max 0 (st.ℓ₃ - dist st.x₁ st.x₃)⟩
    matchingPotential p.ψ stNew ((y.moveOne i r).reindex i) -
      matchingPotential p.ψ st (y.moveOne i r) ≤ p.ψ * dist (y.get i) r := by
  dsimp only
  set stNew : TrackerState E :=
    ⟨st.x₃, st.x₂, st.x₁,
     min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂),
     max 0 (st.ℓ₃ - dist st.x₁ st.x₃)⟩
  have hψ0 := le_of_lt p.hψ_pos
  have hψ1 := le_of_lt p.hψ_lt
  cases i
  · -- Case 4: `x₃` (passive) and `y₁` (active) serve `r` (`main.tex:465`)
    simp only [TaxiTriple.moveOne_active, TaxiTriple.reindex_active]
    have hpair_x1_sub : ∀ z : E,
        pairCost p.ψ st.x₁ st.x₂ stNew.ℓ₃ z - pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ z ≤
          (1 + p.ψ) * dist st.x₁ st.x₃ := by
      intro z
      have hd : dist st.x₁ z - dist st.x₃ z ≤ dist st.x₁ st.x₃ := by
        linarith [dist_triangle st.x₁ st.x₃ z]
      have harm : arm st.x₁ st.x₂ z - arm st.x₃ st.x₂ z ≤ dist st.x₁ st.x₃ := by
        exact (abs_le.1 (deformBridges_arm st.x₂ z st.x₁ st.x₃).2.2).2
      have hℓ : st.ℓ₃ - stNew.ℓ₃ ≤ dist st.x₁ st.x₃ := by
        have hge : st.ℓ₃ - dist st.x₁ st.x₃ ≤ stNew.ℓ₃ := le_max_right _ _
        linarith
      have hmax : max 0 (arm st.x₁ st.x₂ z - stNew.ℓ₃) - max 0 (arm st.x₃ st.x₂ z - st.ℓ₃) ≤
          2 * dist st.x₁ st.x₃ := by
        have hdn : 0 ≤ dist st.x₁ st.x₃ := dist_nonneg
        apply sub_le_iff_le_add.2
        exact max_le (by linarith [le_max_left 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
          (by linarith [le_max_right 0 (arm st.x₃ st.x₂ z - st.ℓ₃)])
      rw [pairCost_eq, pairCost_eq]
      nlinarith
    have hstep_cand : ∀ a b : E,
        matchingCost p.ψ stNew r a b - matchingCost p.ψ st r a b ≤ p.ψ * dist st.x₁ st.x₃ := by
      intro a b
      rw [matchingCost_eq, matchingCost_eq]
      dsimp only [stNew]
      have hact0 : dist st.x₃ r = 0 := by rw [hx3, dist_self]
      have hstay := claim_reorg_stay_pairCost_le hψ0 st.x₁ st.x₂ st.x₃ a st.ℓ₂
      dsimp only at hstay
      have hnew := hpair_x1_sub b
      dsimp only [stNew] at hnew
      rw [hx3] at hact0 hstay hnew ⊢
      linarith
    have hM_le : matchingPotential p.ψ stNew ⟨r, y.x₂, y.x₃⟩ -
        matchingPotential p.ψ st ⟨r, y.x₂, y.x₃⟩ ≤ p.ψ * dist st.x₁ st.x₃ := by
      rw [matchingPotential_eq, matchingPotential_eq]
      rcases min_cases (matchingCost p.ψ st r y.x₂ y.x₃) (matchingCost p.ψ st r y.x₃ y.x₂)
        with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
        exact le_trans (sub_le_sub_right (min_le_left _ _) _) (hstep_cand y.x₂ y.x₃)
      · rw [hm]
        exact le_trans (sub_le_sub_right (min_le_right _ _) _) (hstep_cand y.x₃ y.x₂)
    have hfinal : p.ψ * dist st.x₁ st.x₃ ≤ p.ψ * dist (y.get .active) r := by
      rw [hx3]
      exact mul_le_mul_of_nonneg_left hx1_le hψ0
    exact le_trans hM_le hfinal
  · -- Case 3a: `x₃` and `y₂` serve `r` (`main.tex:463`)
    simp only [TaxiTriple.moveOne_passive2, TaxiTriple.reindex_passive2]
    have hclaim := claim_x2NotMatchedToR p.hψ_pos p.hψ_lt hx3 ⟨y.x₁, r, y.x₃⟩ (Or.inr (Or.inl rfl))
    have hM_old : matchingPotential p.ψ st ⟨y.x₁, r, y.x₃⟩ = matchingCost p.ψ st y.x₁ y.x₃ r := by
      rcases hclaim with h1 | ⟨h3, hm⟩ | ⟨_, hm⟩
      · -- Even if `y.x₁ = r`, the direct lemma still holds!
        rw [matchingPotential_eq]
        have hle : matchingCost p.ψ st y.x₁ y.x₃ r ≤ matchingCost p.ψ st y.x₁ r y.x₃ := by
          rw [matchingCost_eq, matchingCost_eq]
          have hb := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st.x₂ st.x₃ st.ℓ₂ st.ℓ₃ r y.x₃).2
            (by rw [← hx3, arm_diag]; exact arm_le_dist_left _ _ _)
          linarith
        exact min_eq_right hle
      · rw [h3] at hm ⊢
        exact hm
      · exact hm
    have hM_le : matchingPotential p.ψ stNew ⟨r, y.x₁, y.x₃⟩ ≤
        matchingPotential p.ψ st ⟨y.x₁, r, y.x₃⟩ := by
      rw [hM_old, matchingPotential_eq]
      refine le_trans (min_le_right _ _) ?_
      rw [matchingCost_eq, matchingCost_eq]
      dsimp only [stNew]
      have hact0 : dist st.x₃ r = 0 := by rw [hx3, dist_self]
      have h30 : pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ r = 0 := by
        rw [← hx3]; exact pairCost_self p.ψ st.x₃ st.x₂ hv.ℓ₃_nonneg
      have hstay := claim_reorg_stay_pairCost_le hψ0 st.x₁ st.x₂ st.x₃ y.x₃ st.ℓ₂
      dsimp only at hstay
      have h1le : pairCost p.ψ st.x₁ st.x₂ (max 0 (st.ℓ₃ - dist st.x₁ st.x₃)) y.x₁ ≤
          dist st.x₁ y.x₁ := pairCost_le_dist hψ0 st.x₁ st.x₂ (le_max_left _ _) y.x₁
      linarith
    have hrhs : 0 ≤ p.ψ * dist (y.get .passive2) r := mul_nonneg hψ0 dist_nonneg
    linarith
  · -- Case 3b: `x₃` and `y₃` serve `r` (`main.tex:463`)
    simp only [TaxiTriple.moveOne_passive3, TaxiTriple.reindex_passive3]
    have hM_old : matchingPotential p.ψ st ⟨y.x₁, y.x₂, r⟩ = matchingCost p.ψ st y.x₁ y.x₂ r := by
      rw [matchingPotential_eq]
      have hle : matchingCost p.ψ st y.x₁ y.x₂ r ≤ matchingCost p.ψ st y.x₁ r y.x₂ := by
        rw [matchingCost_eq, matchingCost_eq]
        have hb := (branchingPointOrder_iff_arm p.hψ_pos p.hψ_lt st.x₂ st.x₃ st.ℓ₂ st.ℓ₃ r y.x₂).2
          (by rw [← hx3, arm_diag]; exact arm_le_dist_left _ _ _)
        linarith
      exact min_eq_left hle
    have hM_le : matchingPotential p.ψ stNew ⟨r, y.x₂, y.x₁⟩ ≤
        matchingPotential p.ψ st ⟨y.x₁, y.x₂, r⟩ := by
      rw [hM_old, matchingPotential_eq]
      refine le_trans (min_le_left _ _) ?_
      rw [matchingCost_eq, matchingCost_eq]
      dsimp only [stNew]
      have hact0 : dist st.x₃ r = 0 := by rw [hx3, dist_self]
      have h30 : pairCost p.ψ st.x₃ st.x₂ st.ℓ₃ r = 0 := by
        rw [← hx3]; exact pairCost_self p.ψ st.x₃ st.x₂ hv.ℓ₃_nonneg
      have hstay := claim_reorg_stay_pairCost_le hψ0 st.x₁ st.x₂ st.x₃ y.x₂ st.ℓ₂
      dsimp only at hstay
      have h1le : pairCost p.ψ st.x₁ st.x₂ (max 0 (st.ℓ₃ - dist st.x₁ st.x₃)) y.x₁ ≤
          dist st.x₁ y.x₁ := pairCost_le_dist hψ0 st.x₁ st.x₂ (le_max_left _ _) y.x₁
      linarith
    have hrhs : 0 ≤ p.ψ * dist (y.get .passive3) r := mul_nonneg hψ0 dist_nonneg
    linarith

/-- **Lemma `lemma:nonMovementCases`** (`main.tex:415-417`): during reorganization,
`ΔM_t^org ≤ ψ · OPT_t`. -/
theorem reorg_matching_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) {st : TrackerState E} {r : E}
    (hv : ValidState st) (hreach : st.x₁ = r ∨ st.x₂ = r ∨ st.x₃ = r)
    (y : TaxiTriple E) (i : TaxiIdx)
    (hx1_le : dist st.x₁ r ≤ dist (y.get .active) r) :
    matchingPotential p.ψ (reorgPhase st r) ((y.moveOne i r).reindex i) -
      matchingPotential p.ψ st (y.moveOne i r) ≤ p.ψ * dist (y.get i) r := by
  cases hidx : reorgIdx st r
  · rw [reorgPhase_of_active hidx]
    have hx1 : st.x₁ = r := (reorgIdx_active_iff st r).1 hidx
    have hle := reorg_active_online_le p hx1 y i
    have hrhs : 0 ≤ p.ψ * dist (y.get i) r := mul_nonneg (le_of_lt p.hψ_pos) dist_nonneg
    linarith
  · rw [reorgPhase_of_passive2 hidx]
    have hne := (reorgIdx_passive2_iff st r).1 hidx
    have hx2 : st.x₂ = r := by
      rcases hreach with h1 | h2 | h3
      · exact (hne.1 h1).elim
      · exact h2
      · exact (hne.2 h3).elim
    have hsw := reorg_passive3_matching_le p (validState_swap23 hv) hx2 y i hx1_le
    rw [matchingPotential_swap23] at hsw
    have heq : matchingPotential p.ψ
        ⟨st.x₂, st.x₁, st.x₃,
         max 0 (st.ℓ₂ - dist st.x₁ st.x₂),
         min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃)⟩
        ((y.moveOne i r).reindex i) =
      matchingPotential p.ψ
        ⟨st.x₂, st.x₃, st.x₁,
         min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃),
         max 0 (st.ℓ₂ - dist st.x₁ st.x₂)⟩
        ((y.moveOne i r).reindex i) := by
      exact (matchingPotential_swap23 p.ψ
        ⟨st.x₂, st.x₁, st.x₃,
         max 0 (st.ℓ₂ - dist st.x₁ st.x₂),
         min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃)⟩
        ((y.moveOne i r).reindex i)).symm
    rw [heq]
    exact hsw
  · rw [reorgPhase_of_passive3 hidx]
    have hx3 : st.x₃ = r := ((reorgIdx_passive3_iff st r).1 hidx).2
    exact reorg_passive3_matching_le p hv hx3 y i hx1_le

/-- Combined reorganization potential bound (`main.tex:402`): `ΔΦ_t^org ≤ α · ψ · OPT_t`. -/
theorem reorg_potential_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) {st : TrackerState E} {r : E}
    (hv : ValidState st) (hreach : st.x₁ = r ∨ st.x₂ = r ∨ st.x₃ = r)
    (y : TaxiTriple E) (i : TaxiIdx)
    (hx1_le : dist st.x₁ r ≤ dist (y.get .active) r) :
    potential p (reorgPhase st r) ((y.moveOne i r).reindex i) -
      potential p st (y.moveOne i r) ≤ p.α * p.ψ * dist (y.get i) r := by
  have hM := reorg_matching_le p hv hreach y i hx1_le
  have hSig := reorg_sigma_le hv r
  rw [potential_eq, potential_eq]
  have hα := le_of_lt p.α_pos
  have hβ := le_of_lt p.β_pos
  nlinarith

/-! ### Relocation Lemma (`main.tex:470-477`) -/

/-- **Lemma (Section 3.3.2, `main.tex:470-472`)**: during line `line:serveRequest` (relocation),
when the active online and offline taxis are at the same location, `ΔΦ_t^rel ≤ 0` (in fact `0`). -/
theorem reloc_potential_le {E : Type u} [PseudoMetricSpace E]
    (p : AnalysisParams) {st : TrackerState E} {y : TaxiTriple E}
    (hact : st.x₁ = y.x₁) (s : E) :
    potential p (relocPhase st s) (y.relocActive s) - potential p st y ≤ 0 := by
  have heq : potential p (relocPhase st s) (y.relocActive s) = potential p st y := by
    rw [potential_eq, potential_eq, relocPhase_eq, TaxiTriple.relocActive_eq,
      sigmaPotential_eq, sigmaPotential_eq, matchingPotential_eq, matchingPotential_eq]
    simp only [matchingCost_eq, hact, dist_self]
  linarith

/-! ### Single-Request Amortized Inequality `(2)` and Telescoping -/

/-- Single-request amortized inequality `(2)` (`main.tex:262-265`): for any valid virtual tracker
state synchronized with a lazy offline state (`vst.state.x₁ = y.x₁`), one request step satisfies
`stepCost + ΔΦ ≤ κ · OPT_t` and preserves active-taxi synchronization. -/
theorem single_request_amortized {S : Type u} [TopologicalSpace S] (p : AnalysisParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ))
    (y : TaxiTriple (BoundedContinuousFunction S ℝ))
    (hact : vst.state.x₁ = y.x₁)
    (req : BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ)
    (i : TaxiIdx) :
    let runner := tripodTrackerRunner p.speed
    let vstNext := (runner.step vst req).2.2
    let yNext := lazyOfflineNext y i req
    runner.stepCost vst req + potential p vstNext.state yNext - potential p vst.state y ≤
      p.kappa * dist (y.get i) req.1 ∧
    vstNext.state.x₁ = yNext.x₁ := by
  dsimp only
  rcases req with ⟨r, s⟩
  set e := tripodCenter vst.state.x₂ vst.state.x₃ r
  have he : IsTripodCenter vst.state.x₂ vst.state.x₃ r e :=
    isTripodCenter_tripodCenter vst.state.x₂ vst.state.x₃ r
  set res := movePhaseWith p.speed vst.state r e
  have hspec := movePhaseWith_spec p.speed vst.valid he
  have hmov := movementCondition_le p vst.valid he hact i
  have hx1_le : dist res.1.x₁ r ≤ dist (y.get .active) r := by
    rw [TaxiTriple.get_active, ← hact, hspec.2.2.2.1]
    have hmul : 0 ≤ p.speed.a * res.2.1 := mul_nonneg (le_of_lt p.speed.ha_pos) hspec.2.2.1
    linarith
  have hreorg := reorg_potential_le p hspec.1 hspec.2.1 y i hx1_le
  have hact_reorg : (reorgPhase res.1 r).x₁ = ((y.moveOne i r).reindex i).x₁ := by
    have h1 : (reorgPhase res.1 r).x₁ = r := by
      have hget := reorgIdx_serves hspec.2.1
      cases hidx : reorgIdx res.1 r <;> rw [hidx] at hget
      · rw [reorgPhase_of_active hidx]; simpa using hget
      · rw [reorgPhase_of_passive2 hidx]; simpa using hget
      · rw [reorgPhase_of_passive3 hidx]; simpa using hget
    rw [h1, y.reindex_moveOne_x₁ i r]
  have hreloc := reloc_potential_le p hact_reorg s
  have hstep_le : (tripodTrackerRunner p.speed).stepCost vst (r, s) ≤ res.2.2 := by
    rw [VirtualRunner.stepCost_eq, tripodTrackerRunner_pos, tripodTrackerRunner_step_fst,
      movePhase_eq]
    exact hspec.2.2.2.2
  have hnext_st : ((tripodTrackerRunner p.speed).step vst (r, s)).2.2.state =
      relocPhase (reorgPhase res.1 r) s := by
    rw [tripodTrackerRunner_step_snd_snd, movePhase_eq]
  have hnext_y : lazyOfflineNext y i (r, s) = ((y.moveOne i r).reindex i).relocActive s :=
    lazyOfflineNext_eq y i (r, s)
  refine ⟨?_, ?_⟩
  · rw [hnext_st, hnext_y]
    linarith
  · rw [hnext_st, hnext_y, relocPhase_eq, TaxiTriple.relocActive_eq]

private theorem tripodTrackerRunner_runCost_aux {S : Type u} [TopologicalSpace S]
    (p : AnalysisParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ))
    (y : TaxiTriple (BoundedContinuousFunction S ℝ))
    (hact : vst.state.x₁ = y.x₁)
    (reqs : List (BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ))
    (choices : List TaxiIdx) (hlen : choices.length = reqs.length) :
    (tripodTrackerRunner p.speed).runCost vst reqs ≤
      potential p vst.state y + p.kappa * lazyOfflineCost y reqs choices := by
  induction reqs generalizing vst y choices with
  | nil =>
    simp only [VirtualRunner.runCost_nil, lazyOfflineCost_nil, mul_zero, add_zero]
    exact potential_nonneg p vst.state y
  | cons req rest ih =>
    cases choices with
    | nil => simp at hlen
    | cons i is =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hamort, hact'⟩ := single_request_amortized p vst y hact req i
      have hih := ih ((tripodTrackerRunner p.speed).step vst req).2.2
        (lazyOfflineNext y i req) hact' is hlen
      simp only [VirtualRunner.runCost_cons, lazyOfflineCost_cons]
      linarith

/-- Telescoping bound for the virtual `TripodTracker` runner against any lazy offline schedule. -/
theorem tripodTrackerRunner_runCost_le {S : Type u} [TopologicalSpace S] (p : AnalysisParams)
    (t₀ : TaxiTriple (BoundedContinuousFunction S ℝ))
    (reqs : List (BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ))
    (choices : List TaxiIdx) (hlen : choices.length = reqs.length) :
    (tripodTrackerRunner p.speed).runCost ((tripodTrackerRunner p.speed).init t₀) reqs ≤
      p.kappa * lazyOfflineCost t₀ reqs choices := by
  have hact : ((tripodTrackerRunner p.speed).init t₀).state.x₁ = t₀.x₁ := by
    rw [tripodTrackerRunner_init, initState_x₁]
  have h := tripodTrackerRunner_runCost_aux p _ t₀ hact reqs choices hlen
  rw [tripodTrackerRunner_init, potential_init_eq_zero, zero_add] at h
  exact h

/-! ### Main Theorems (`main.tex:481-483` and `main.tex:81-83`) -/

/-- Strictly `κ`-competitive bound (additive constant `0`) for `TripodTracker` on any metric
space `S`, any initial configuration `C₀`, and any request sequence `reqs`. -/
theorem tripodTracker_cost_le_opt {S : Type u} [MetricSpace S] (p : AnalysisParams)
    (C₀ : Config S 3) (reqs : List (S × S)) :
    (tripodTrackerAlg S p.speed).cost C₀ reqs ≤ p.kappa * optCost C₀ reqs := by
  set u₀ := chooseTriple C₀
  let ι : S → BoundedContinuousFunction S ℝ := TauCeti.kuratowskiEmbedding u₀.x₁
  have hι : Isometry ι := TauCeti.isometry_kuratowskiEmbedding u₀.x₁
  have hdef := tripodTrackerAlg_cost_le_runCost p.speed C₀ reqs
  dsimp only at hdef
  have hκ_pos : 0 < p.kappa := by
    rw [AnalysisParams.kappa_eq]
    have hα := p.α_pos; have hβ := p.β_pos; have ha := p.speed.ha_pos
    have hb := p.speed.hb_pos; have hψ := p.hψ_pos
    positivity
  rw [← div_le_iff₀' hκ_pos]
  apply le_optCost C₀ reqs
  intro hats hserves
  rw [div_le_iff₀' hκ_pos]
  have hu₀C : u₀.toConfig = C₀ := chooseTriple_toConfig C₀
  obtain ⟨choices, hlen, hlazy⟩ := exists_lazy_offline_le u₀ hserves
  rw [hu₀C] at hlazy
  have hlen_map : choices.length = (reqs.map (Prod.map ι ι)).length := by simp [hlen]
  have hrun := tripodTrackerRunner_runCost_le p (u₀.map ι) (reqs.map (Prod.map ι ι))
    choices hlen_map
  have hiso := lazyOfflineCost_map_isometry hι u₀ reqs choices
  rw [hiso] at hrun
  have hκ_nn := p.kappa_nonneg
  calc
    (tripodTrackerAlg S p.speed).cost C₀ reqs
        ≤ (tripodTrackerRunner p.speed).runCost
            ((tripodTrackerRunner p.speed).init (u₀.map ι)) (reqs.map (Prod.map ι ι)) := hdef
    _ ≤ p.kappa * lazyOfflineCost u₀ reqs choices := hrun
    _ ≤ p.kappa * scheduleCost C₀ reqs hats := mul_le_mul_of_nonneg_left hlazy hκ_nn

/-- **Theorem (Section 3.3.2, `main.tex:481-483`)**: `TripodTracker` is a `κ`-competitive
deterministic online algorithm for the hard 3-taxi problem on any general metric space `S`. -/
theorem tripodTracker_isCompetitive {S : Type u} [MetricSpace S] (p : AnalysisParams) :
    IsCompetitive (tripodTrackerAlg S p.speed) p.kappa := by
  rw [isCompetitive_iff]
  intro C₀
  refine ⟨0, fun reqs ↦ ?_⟩
  rw [add_zero]
  exact tripodTracker_cost_le_opt p C₀ reqs

/-- **Theorem (Section 1, `main.tex:81-83`)**: there exists a universal constant `κ ≥ 0`
(independent of the metric space) such that on every metric space `S` there exists a
`κ`-competitive deterministic online algorithm for the hard 3-taxi problem. -/
theorem exists_competitive_threeTaxi :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (S : Type u) [MetricSpace S],
      ∃ alg : OnlineAlgorithm S 3, IsCompetitive alg κ :=
  ⟨defaultParams.kappa, defaultParams.kappa_nonneg,
    fun S _ ↦ ⟨tripodTrackerAlg S defaultParams.speed, tripodTracker_isCompetitive defaultParams⟩⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witness (`ℝ × ℝ`) -/

/-- Non-vacuity witness on the 2D plane `ℝ × ℝ` (3 distinct taxis, nontrivial request sequence
with strictly positive `OPT`): `TripodTracker` serves the sequence and satisfies the competitive
bound with `0 < OPT`. -/
theorem nonvacuity_euclideanPlane :
    let p₀ : ℝ × ℝ := (0, 0)
    let p₁ : ℝ × ℝ := (1, 0)
    let p₂ : ℝ × ℝ := (0, 1)
    let C₀ : Config (ℝ × ℝ) 3 := ofTriple p₀ p₁ p₂
    let reqs : List ((ℝ × ℝ) × (ℝ × ℝ)) := [((3, 0), (3, 1)), ((0, 3), (1, 3))]
    let alg := tripodTrackerAlg (ℝ × ℝ) defaultParams.speed
    Serves reqs (alg.hats C₀ reqs) ∧
    0 < optCost C₀ reqs ∧
    alg.cost C₀ reqs ≤ defaultParams.kappa * optCost C₀ reqs := by
  dsimp only
  refine ⟨(tripodTrackerAlg (ℝ × ℝ) defaultParams.speed).serves _ _, ?_,
    tripodTracker_cost_le_opt defaultParams _ _⟩
  have hopt_ge : (2 : ℝ) ≤
      optCost (ofTriple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1))
        [((3, 0), (3, 1)), ((0, 3), (1, 3))] := by
    apply le_optCost
    intro hats hserves
    cases hats with
    | nil => exact (not_serves_cons_nil hserves).elim
    | cons Chat hats' =>
      rcases serves_cons_iff.1 hserves with ⟨hr, _⟩
      rw [scheduleCost_cons_of_mem _ _ _ _ _ _ hr]
      have hnn := scheduleCost_nonneg (relocate Chat (3, 0) (3, 1) hr) [((0, 3), (1, 3))] hats'
      obtain ⟨y₁, y₂, y₃, hy⟩ := exists_ofTriple Chat
      have hmem : ((3 : ℝ), (0 : ℝ)) ∈ ofTriple y₁ y₂ y₃ := hy.symm ▸ hr
      rw [mem_ofTriple_iff] at hmem
      have hmd : (2 : ℝ) ≤ matchDist (ofTriple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1)) Chat := by
        rw [← hy, ofTriple_eq_ofTuple, ofTriple_eq_ofTuple, matchDist_ofTuple]
        obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq
          (tripleToTuple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1)) (tripleToTuple y₁ y₂ y₃)
        rw [hσ]
        have hex : ∃ j : Fin 3, tripleToTuple y₁ y₂ y₃ (σ j) = (3, 0) := by
          rcases hmem with rfl | rfl | rfl
          · exact ⟨σ.symm 0, by simp⟩
          · exact ⟨σ.symm 1, by simp⟩
          · exact ⟨σ.symm 2, by simp⟩
        obtain ⟨j, hj⟩ := hex
        have hsingle : dist (tripleToTuple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1) j) (3, 0) ≤
            ∑ i : Fin 3,
              dist (tripleToTuple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1) i)
                (tripleToTuple y₁ y₂ y₃ (σ i)) := by
          rw [← hj]
          exact Finset.single_le_sum (f := fun i : Fin 3 ↦
            dist (tripleToTuple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1) i)
              (tripleToTuple y₁ y₂ y₃ (σ i))) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
        have h2 : (2 : ℝ) ≤ dist (tripleToTuple ((0 : ℝ), (0 : ℝ)) (1, 0) (0, 1) j) (3, 0) := by
          fin_cases j <;>
            simp [Prod.dist_eq, Real.dist_eq] <;> norm_num
        linarith
      linarith
  linarith

end Papers.arxiv_2510_25861
