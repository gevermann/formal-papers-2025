module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, Alexander Holroyd, Sangchul
   Lee, David Sivakoff, "Polluted Modified Bootstrap Percolation", arXiv:2503.15746,
   https://arxiv.org/abs/2503.15746, DOI: https://doi.org/10.1214/25-ecp713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15746.DiamondEvents

/-!
# Polluted Modified Bootstrap Percolation: Upper Bound (Theorem 1.1)

This module proves Theorem 1.1 (`main.tex:250-257`, and proof
`main.tex:504-512`) together with the vertical-pair augmented remark (`main.tex:514-518`) under
standard Lean axioms:
- `not_vertAugOcc_of_goodDiamondEvents`: deterministic assembly of the sealed-tail diamond from
  left/right diamond trials, tail-contour non-occurrence, initial horizontal strips, absence of
  six occupied sites in any `19 × 19` square inside the bounding box, and no occupied sites in
  `[-8, 8]^2`.
- `originVertAugOccProb_le` and `originOccProb_le`: uniform quantitative decay for Theorem 1.1 in
  the regime $q \ge C p^2 / \log(1 / p)$ with $0 \le p$, $0 < q$, $p + q \le 1$.
- `tendsto_originVertAugOccProb_zero` and `tendsto_originOccProb_zero`: `Filter.Tendsto` forms
  of Theorem 1.1 (`main.tex:250-257`) and the vertical-augmented remark (`main.tex:514-518`).
- `exists_upperBound_regime_witness`: joint non-vacuity witness inside the Theorem 1.1 regime.
-/

public section

namespace Papers.arxiv_2503_15746

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Deterministic sealed-diamond assembly -/

private lemma SideBarColGood.all_ne_occupied {N : ℕ} {x_col : ℤ} {ξ : (ℤ × ℤ) → SiteState}
    (h : SideBarColGood N x_col ξ) :
    ∀ u ∈ barFullStrip N x_col, ξ u ≠ .occupied := by
  rw [sideBarColGood_iff] at h
  intro u hu
  by_cases h1 : u ∈ barTopCol N x_col
  · exact h.2.1 u h1
  · by_cases h2 : u ∈ barBotCol N x_col
    · exact h.2.2.2.1 u h2
    · exact h.2.2.2.2 u
        (by rw [barRest_def]; exact Finset.mem_sdiff.mpr ⟨hu, Finset.notMem_union.mpr ⟨h1, h2⟩⟩)

private lemma macroTileIndicator_refl_eq_equivId (m k : ℕ) (ε δ p : ℝ) (z₀ : ℤ × ℤ)
    (ξ : (ℤ × ℤ) → SiteState) :
    macroTileIndicator m k ε δ p z₀ (Equiv.refl _) ξ =
      macroTileIndicator m k ε δ p z₀ equivId ξ := by
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [macroTileIndicator_eq_true_iff, equivId_apply]

private lemma exists_orientedPath_level_of_not_bad {ω : ℕ × ℕ → Bool} {L_loc L_end : ℕ}
    (hloc : ¬ isBadLocalContour ω L_loc) (htail : ¬ isBadTailContour ω L_loc) :
    ∃ u ∈ orientedWetCluster ω, u.1 + u.2 = L_end := by
  have hinf := orientedInfEvent_of_not_badLocal_not_badTail hloc htail
  rw [orientedInfEvent_eq_iInter, Set.mem_iInter] at hinf
  exact mem_orientedLevelEvent_iff.mp (hinf L_end)

private lemma not_vertAugOcc_of_goodDiamondEvents {ε δ p : ℝ} (hM60 : 60 ≤ blockWidth δ p)
    (hN100 : 100 ≤ blockHeight ubOddM ε p)
    (hHV : 3 * blockHeight ubOddM ε p ≤ vertProtHeight ubProtK ε p)
    {L_loc J D L_end : ℕ}
    (hD : J * (6 * L_loc + 12) + 100 ≤ D) (hL_end : 2 * D + 6 ≤ L_end)
    {ξ : (ℤ × ℤ) → SiteState}
    (hL_ex : ∃ j ∈ Finset.range J,
      LeftDiamondTrial ε δ p L_loc (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) ξ)
    (hR_ex : ∃ j ∈ Finset.range J,
      LeftDiamondTrial ε δ p L_loc
        (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) (negFstCfg ξ))
    (htail_NW : ∀ j ∈ Finset.range J, ¬ isBadTailContour
      (macroTileIndicator ubOddM ubProtK ε δ p
        (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12), 4) equivId ξ) L_loc)
    (htail_SW : ∀ j ∈ Finset.range J, ¬ isBadTailContour
      (macroTileIndicator ubOddM ubProtK ε δ p
        (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12), 4) equivNegSnd ξ) L_loc)
    (htail_NE : ∀ j ∈ Finset.range J, ¬ isBadTailContour
      (macroTileIndicator ubOddM ubProtK ε δ p
        (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12), 4) equivNegFst ξ) L_loc)
    (htail_SE : ∀ j ∈ Finset.range J, ¬ isBadTailContour
      (macroTileIndicator ubOddM ubProtK ε δ p
        (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12), 4) equivNegFstNegSnd ξ) L_loc)
    (hstrip_NW : ∀ j ∈ Finset.range J,
      InitStripGood ε δ p (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) ξ)
    (hstrip_SW : ∀ j ∈ Finset.range J,
      InitStripGood ε δ p (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) (negSndCfg ξ))
    (hstrip_NE : ∀ j ∈ Finset.range J,
      InitStripGood ε δ p (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) (negFstCfg ξ))
    (hstrip_SE : ∀ j ∈ Finset.range J,
      InitStripGood ε δ p (-(D : ℤ) + (j : ℤ) * (6 * (L_loc : ℤ) + 12)) (negFstNegSndCfg ξ))
    (hno6_box : ∀ u ∈ rectFinset
        (-(blockWidth δ p : ℤ) * ((D : ℤ) + 1) - 18)
        (-(blockHeight ubOddM ε p : ℤ) * (4 * (D : ℤ) + 10) - 18)
        (2 * blockWidth δ p * (D + 1) + 19)
        (2 * blockHeight ubOddM ε p * (4 * D + 10) + 19),
      ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card < 6)
    (hno_center : ¬ ∃ u : ℤ × ℤ, lInfDistZ2 (0, 0) u ≤ 8 ∧ ξ u = .occupied) :
    ¬ EventuallyVertAugOccupied ξ (0, 0) := by
  let M := blockWidth δ p
  let N := blockHeight ubOddM ε p
  let W_tr : ℤ := 6 * (L_loc : ℤ) + 12
  let X_fn : ℕ → ℤ := fun j ↦ -(D : ℤ) + (j : ℤ) * W_tr
  obtain ⟨j_L, hj_L, htrial_L⟩ := hL_ex
  obtain ⟨j_R, hj_R, htrial_R⟩ := hR_ex
  have hjL_lt : j_L < J := Finset.mem_range.mp hj_L
  have hjR_lt : j_R < J := Finset.mem_range.mp hj_R
  let X_L : ℤ := X_fn j_L
  let X_R' : ℤ := X_fn j_R
  have hXL_rng : -(D : ℤ) ≤ X_L ∧ X_L ≤ -100 := by
    have hmul : (j_L : ℤ) * W_tr ≤ (J : ℤ) * W_tr :=
      mul_le_mul_of_nonneg_right (by omega) (by dsimp [W_tr]; omega)
    have : (0 : ℤ) ≤ (j_L : ℤ) * W_tr := mul_nonneg (by positivity) (by dsimp [W_tr]; omega)
    have : (J : ℤ) * W_tr + 100 ≤ (D : ℤ) := by
      dsimp only [W_tr]; exact_mod_cast hD
    dsimp only [X_L, X_fn]; omega
  have hXR'_rng : -(D : ℤ) ≤ X_R' ∧ X_R' ≤ -100 := by
    have hmul : (j_R : ℤ) * W_tr ≤ (J : ℤ) * W_tr :=
      mul_le_mul_of_nonneg_right (by omega) (by dsimp [W_tr]; omega)
    have : (0 : ℤ) ≤ (j_R : ℤ) * W_tr := mul_nonneg (by positivity) (by dsimp [W_tr]; omega)
    have : (J : ℤ) * W_tr + 100 ≤ (D : ℤ) := by
      dsimp only [W_tr]; exact_mod_cast hD
    dsimp only [X_R', X_fn]; omega
  -- Extract left side bar
  rw [leftDiamondTrial_iff] at htrial_L
  obtain ⟨hL_bar, hL_nw, hL_sw⟩ := htrial_L
  rw [leftBarBlockGood_iff] at hL_bar
  obtain ⟨i_L, hi_L, hbar_L⟩ := hL_bar
  have hbar_L' := (sideBarColGood_iff _ _ _).mp hbar_L
  rw [Finset.mem_range] at hi_L
  let x_L : ℤ := (M : ℤ) * (X_L - 1) + 19 * (i_L : ℤ)
  have hxL_bounds : (M : ℤ) * (X_L - 1) ≤ x_L ∧ x_L + 19 ≤ (M : ℤ) * X_L := by
    have h19 : (19 * i_L + 19 : ℤ) ≤ (M : ℤ) := by exact_mod_cast (by omega : 19 * i_L + 19 ≤ M)
    dsimp only [x_L]
    have : (M : ℤ) * (X_L - 1) + (M : ℤ) = (M : ℤ) * X_L := by ring
    omega
  obtain ⟨u_topL, hu_topL, hclose_topL0⟩ := hbar_L'.1
  obtain ⟨u_botL, hu_botL, hclose_botL0⟩ := hbar_L'.2.2.1
  rw [barTopCol_def, mem_rectFinset_iff] at hu_topL
  rw [barBotCol_def, mem_rectFinset_iff] at hu_botL
  change (x_L ≤ u_topL.1 ∧ u_topL.1 < x_L + 1) ∧
    (5 * (N : ℤ) ≤ u_topL.2 ∧ u_topL.2 < 5 * (N : ℤ) + (N : ℤ)) at hu_topL
  change (x_L ≤ u_botL.1 ∧ u_botL.1 < x_L + 1) ∧
    (-(6 * (N : ℤ)) + 1 ≤ u_botL.2 ∧ u_botL.2 < -(6 * (N : ℤ)) + 1 + (N : ℤ)) at hu_botL
  let y_topL : ℤ := u_topL.2
  let y_botL : ℤ := u_botL.2
  have hu_topL_eq : u_topL = (x_L, y_topL) := Prod.ext (by omega) rfl
  have hu_botL_eq : u_botL = (x_L, y_botL) := Prod.ext (by omega) rfl
  have hclose_topL : ξ (x_L, y_topL) = .closed := hu_topL_eq ▸ hclose_topL0
  have hclose_botL : ξ (x_L, y_botL) = .closed := hu_botL_eq ▸ hclose_botL0
  have hy_topL_rng : 5 * (N : ℤ) ≤ y_topL ∧ y_topL < 6 * (N : ℤ) := by dsimp [y_topL]; omega
  have hy_botL_rng : 5 * (N : ℤ) ≤ -y_botL ∧ -y_botL < 6 * (N : ℤ) := by dsimp [y_botL]; omega
  have hleft_bar : ∀ w : ℤ × ℤ, x_L ≤ w.1 → w.1 ≤ x_L + (ubOddM / 2 : ℕ) →
      y_botL ≤ w.2 → w.2 ≤ y_topL → ξ w ≠ .occupied := fun w h1 h2 h3 h4 ↦ by
    have hm18 : (ubOddM / 2 : ℕ) = 18 := by rw [ubOddM_def]
    rw [hm18] at h2
    refine hbar_L.all_ne_occupied w ?_
    rw [barFullStrip_def, mem_rectFinset_iff]
    change (x_L ≤ w.1 ∧ w.1 < x_L + 19) ∧
      (-(6 * (N : ℤ)) + 1 ≤ w.2 ∧ w.2 < -(6 * (N : ℤ)) + 1 + ((12 * N : ℕ) : ℤ))
    push_cast
    omega
  -- Extract right side bar (from `negFstCfg ξ` at `X_R'`)
  rw [leftDiamondTrial_iff] at htrial_R
  obtain ⟨hR_bar, hR_nw, hR_sw⟩ := htrial_R
  rw [leftBarBlockGood_iff] at hR_bar
  obtain ⟨i_R, hi_R, hbar_R⟩ := hR_bar
  have hbar_R' := (sideBarColGood_iff _ _ _).mp hbar_R
  rw [Finset.mem_range] at hi_R
  let x_R' : ℤ := (M : ℤ) * (X_R' - 1) + 19 * (i_R : ℤ)
  let x_R : ℤ := -x_R'
  have hxR_bounds : (M : ℤ) * (-X_R') + 19 ≤ x_R ∧ x_R ≤ (M : ℤ) * (-X_R' + 1) := by
    have h19 : 19 * (i_R : ℤ) + 19 ≤ (M : ℤ) := by omega
    dsimp only [x_R, x_R']
    have : (M : ℤ) * (X_R' - 1) + (M : ℤ) = -((M : ℤ) * (-X_R')) := by ring
    have : -(M : ℤ) * (X_R' - 1) = (M : ℤ) * (-X_R' + 1) := by ring
    constructor <;> linarith
  have hxR_neg_bounds : (M : ℤ) * (X_R' - 1) ≤ -x_R ∧ -x_R + 19 ≤ (M : ℤ) * X_R' := by
    have h1 : -((M : ℤ) * (-X_R' + 1)) = (M : ℤ) * (X_R' - 1) := by ring
    have h2 : -((M : ℤ) * (-X_R')) = (M : ℤ) * X_R' := by ring
    omega
  obtain ⟨u_topR, hu_topR, hclose_topR0⟩ := hbar_R'.1
  obtain ⟨u_botR, hu_botR, hclose_botR0⟩ := hbar_R'.2.2.1
  rw [barTopCol_def, mem_rectFinset_iff] at hu_topR
  rw [barBotCol_def, mem_rectFinset_iff] at hu_botR
  change (x_R' ≤ u_topR.1 ∧ u_topR.1 < x_R' + 1) ∧
    (5 * (N : ℤ) ≤ u_topR.2 ∧ u_topR.2 < 5 * (N : ℤ) + (N : ℤ)) at hu_topR
  change (x_R' ≤ u_botR.1 ∧ u_botR.1 < x_R' + 1) ∧
    (-(6 * (N : ℤ)) + 1 ≤ u_botR.2 ∧ u_botR.2 < -(6 * (N : ℤ)) + 1 + (N : ℤ)) at hu_botR
  let y_topR : ℤ := u_topR.2
  let y_botR : ℤ := u_botR.2
  have hclose_topR : ξ (x_R, y_topR) = .closed := by
    have hu_eq : u_topR = (x_R', y_topR) := Prod.ext (by omega) rfl
    rw [hu_eq, negFstCfg_apply] at hclose_topR0
    simpa [x_R] using hclose_topR0
  have hclose_botR : ξ (x_R, y_botR) = .closed := by
    have hu_eq : u_botR = (x_R', y_botR) := Prod.ext (by omega) rfl
    rw [hu_eq, negFstCfg_apply] at hclose_botR0
    simpa [x_R] using hclose_botR0
  have hy_topR_rng : 5 * (N : ℤ) ≤ y_topR ∧ y_topR < 6 * (N : ℤ) := by dsimp [y_topR]; omega
  have hy_botR_rng : 5 * (N : ℤ) ≤ -y_botR ∧ -y_botR < 6 * (N : ℤ) := by dsimp [y_botR]; omega
  have hright_bar : ∀ w : ℤ × ℤ, x_R - (ubOddM / 2 : ℕ) ≤ w.1 → w.1 ≤ x_R →
      y_botR ≤ w.2 → w.2 ≤ y_topR → ξ w ≠ .occupied := fun w h1 h2 h3 h4 ↦ by
    have hm18 : (ubOddM / 2 : ℕ) = 18 := by rw [ubOddM_def]
    rw [hm18] at h1
    have hmem : (-w.1, w.2) ∈ barFullStrip N x_R' := by
      rw [barFullStrip_def, mem_rectFinset_iff]
      change (x_R' ≤ -w.1 ∧ -w.1 < x_R' + 19) ∧
        (-(6 * (N : ℤ)) + 1 ≤ w.2 ∧ w.2 < -(6 * (N : ℤ)) + 1 + ((12 * N : ℕ) : ℤ))
      dsimp only [x_R] at h1 h2; push_cast; omega
    have hne := hbar_R.all_ne_occupied (-w.1, w.2) hmem
    simpa [negFstCfg_apply] using hne
  -- Extract initial horizontal strips
  obtain ⟨y_init_NW, hy_NW_lo, hy_NW_hi, h_NW_strip⟩ :=
    initStripGood_yields_y_init (hstrip_NW j_L hj_L)
  obtain ⟨y_init_SW, hy_SW_lo, hy_SW_hi, h_SW_strip⟩ :=
    initStripGood_yields_y_init (hstrip_SW j_L hj_L)
  obtain ⟨y_init_NE, hy_NE_lo, hy_NE_hi, h_NE_strip⟩ :=
    initStripGood_yields_y_init (hstrip_NE j_R hj_R)
  obtain ⟨y_init_SE, hy_SE_lo, hy_SE_hi, h_SE_strip⟩ :=
    initStripGood_yields_y_init (hstrip_SE j_R hj_R)
  change ∀ w : ℤ × ℤ, (M : ℤ) * (X_L - 1) - 18 ≤ w.1 → w.1 ≤ (M : ℤ) * (X_L + 2) - 1 →
    (w.2 - y_init_NW).natAbs ≤ 18 → ξ w ≠ .occupied at h_NW_strip
  change ∀ w : ℤ × ℤ, (M : ℤ) * (X_L - 1) - 18 ≤ w.1 → w.1 ≤ (M : ℤ) * (X_L + 2) - 1 →
    (w.2 - y_init_SW).natAbs ≤ 18 → negSndCfg ξ w ≠ .occupied at h_SW_strip
  change ∀ w : ℤ × ℤ, (M : ℤ) * (X_R' - 1) - 18 ≤ w.1 → w.1 ≤ (M : ℤ) * (X_R' + 2) - 1 →
    (w.2 - y_init_NE).natAbs ≤ 18 → negFstCfg ξ w ≠ .occupied at h_NE_strip
  change ∀ w : ℤ × ℤ, (M : ℤ) * (X_R' - 1) - 18 ≤ w.1 → w.1 ≤ (M : ℤ) * (X_R' + 2) - 1 →
    (w.2 - y_init_SE).natAbs ≤ 18 → negFstNegSndCfg ξ w ≠ .occupied at h_SE_strip
  have hm18 : (ubOddM / 2 : ℕ) = 18 := by rw [ubOddM_def]
  change (N : ℤ) * (4 - 2) + (ubOddM / 2 : ℕ) ≤ y_init_NW at hy_NW_lo
  change y_init_NW < (N : ℤ) * 4 at hy_NW_hi
  change (N : ℤ) * (4 - 2) + (ubOddM / 2 : ℕ) ≤ y_init_SW at hy_SW_lo
  change y_init_SW < (N : ℤ) * 4 at hy_SW_hi
  change (N : ℤ) * (4 - 2) + (ubOddM / 2 : ℕ) ≤ y_init_NE at hy_NE_lo
  change y_init_NE < (N : ℤ) * 4 at hy_NE_hi
  change (N : ℤ) * (4 - 2) + (ubOddM / 2 : ℕ) ≤ y_init_SE at hy_SE_lo
  change y_init_SE < (N : ℤ) * 4 at hy_SE_hi
  -- Extract oriented paths in the 4 quadrants
  have hL2 : 2 ≤ L_end := by omega
  have hpath_NW : ∃ u ∈ orientedWetCluster
      (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4) (Equiv.refl _) ξ),
      u.1 + u.2 = L_end := by
    have hloc : ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4)
        (Equiv.refl _) ξ) L_loc := by
      rw [macroTileIndicator_refl_eq_equivId]; exact hL_nw
    have htail : ¬ isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4)
        (Equiv.refl _) ξ) L_loc := by
      rw [macroTileIndicator_refl_eq_equivId]; exact htail_NW j_L hj_L
    exact exists_orientedPath_level_of_not_bad hloc htail
  have hpath_SW : ∃ u ∈ orientedWetCluster
      (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4) (Equiv.refl _) (negSndCfg ξ)),
      u.1 + u.2 = L_end := by
    have hloc : ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4)
        (Equiv.refl _) (negSndCfg ξ)) L_loc := by
      rw [negSndCfg_eq_comp, ← macroTileIndicator_eq_refl]; exact hL_sw
    have htail : ¬ isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p (X_L, 4)
        (Equiv.refl _) (negSndCfg ξ)) L_loc := by
      rw [negSndCfg_eq_comp, ← macroTileIndicator_eq_refl]; exact htail_SW j_L hj_L
    exact exists_orientedPath_level_of_not_bad hloc htail
  have hpath_NE : ∃ u ∈ orientedWetCluster
      (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4) (Equiv.refl _) (negFstCfg ξ)),
      u.1 + u.2 = L_end := by
    have hloc : ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4)
        (Equiv.refl _) (negFstCfg ξ)) L_loc := by
      rw [macroTileIndicator_refl_eq_equivId]; exact hR_nw
    have htail : ¬ isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4)
        (Equiv.refl _) (negFstCfg ξ)) L_loc := by
      rw [negFstCfg_eq_comp, ← macroTileIndicator_eq_refl]; exact htail_NE j_R hj_R
    exact exists_orientedPath_level_of_not_bad hloc htail
  have hpath_SE : ∃ u ∈ orientedWetCluster
      (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4) (Equiv.refl _) (negFstNegSndCfg ξ)),
      u.1 + u.2 = L_end := by
    have hloc : ¬ isBadLocalContour (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4)
        (Equiv.refl _) (negFstNegSndCfg ξ)) L_loc := by
      rw [← negSndCfg_negFstCfg_eq, negSndCfg_eq_comp, ← macroTileIndicator_eq_refl]
      exact hR_sw
    have htail : ¬ isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p (X_R', 4)
        (Equiv.refl _) (negFstNegSndCfg ξ)) L_loc := by
      rw [negFstNegSndCfg_eq_comp_equiv, ← macroTileIndicator_eq_refl]
      exact htail_SE j_R hj_R
    exact exists_orientedPath_level_of_not_bad hloc htail
  -- Extract the 4 finite blocking-wall segments
  have hN2_pos : 0 ≤ (blockHeight ubOddM ε p / 2 : ℕ) := Nat.zero_le _
  obtain ⟨R_NW, x_NW, y_NW, yc_NW, hw_NW, hx0_NW, hy0_NW, hxR_NW_seg, hslope_NW, hyc_NW⟩ :=
    exists_isBlockingWallSeg_of_orientedPath hHV hL2 hpath_NW hy_NW_lo (by omega)
  obtain ⟨R_SW, x_SW, y_SW, yc_SW, hw_SW, hx0_SW, hy0_SW, hxR_SW_seg, hslope_SW, hyc_SW⟩ :=
    exists_isBlockingWallSeg_of_orientedPath hHV hL2 hpath_SW hy_SW_lo (by omega)
  obtain ⟨R_NE, u_NE, y_NE, yc_NE, hw_NE, hx0_NE, hy0_NE, hxR_NE_seg, hslope_NE, hyc_NE⟩ :=
    exists_isBlockingWallSeg_of_orientedPath hHV hL2 hpath_NE hy_NE_lo (by omega)
  obtain ⟨R_SE, u_SE, y_SE, yc_SE, hw_SE, hx0_SE, hy0_SE, hxR_SE_seg, hslope_SE, hyc_SE⟩ :=
    exists_isBlockingWallSeg_of_orientedPath hHV hL2 hpath_SE hy_SE_lo (by omega)
  have h2N_eq : ∀ a : ℤ, a * (4 - 2) = 2 * a := fun a ↦ by ring
  rw [hm18, h2N_eq (N : ℤ)] at hy_NW_lo hy_SW_lo hy_NE_lo hy_SE_lo
  push_cast at hy_NW_lo hy_SW_lo hy_NE_lo hy_SE_lo
  change (M : ℤ) * X_L + 18 ≤ x_NW 0 ∧ x_NW 0 + 18 < (M : ℤ) * (X_L + 2) at hx0_NW
  change (N : ℤ) * 4 + 18 ≤ y_NW 0 at hy0_NW
  change (M : ℤ) * (X_L + (L_end : ℤ) - 5) + 18 ≤ x_NW R_NW at hxR_NW_seg
  change ∀ d x : ℤ, 2 ≤ d → (M : ℤ) * (X_L + d + 1) ≤ x → x ≤ x_NW R_NW →
    (N : ℤ) * (4 + (d - 3) / 2) + 18 ≤ loWallFn R_NW x_NW y_NW y_init_NW x at hslope_NW
  change ∀ (X_max : ℤ) (r : ℕ), r ≤ R_NW → x_NW r ≤ (M : ℤ) * X_max → 1 ≤ (M : ℤ) →
    yc_NW r < (N : ℤ) * (4 + 2 * (X_max - X_L) + 4) at hyc_NW
  change (M : ℤ) * X_L + 18 ≤ x_SW 0 ∧ x_SW 0 + 18 < (M : ℤ) * (X_L + 2) at hx0_SW
  change (N : ℤ) * 4 + 18 ≤ y_SW 0 at hy0_SW
  change (M : ℤ) * (X_L + (L_end : ℤ) - 5) + 18 ≤ x_SW R_SW at hxR_SW_seg
  change ∀ d x : ℤ, 2 ≤ d → (M : ℤ) * (X_L + d + 1) ≤ x → x ≤ x_SW R_SW →
    (N : ℤ) * (4 + (d - 3) / 2) + 18 ≤ loWallFn R_SW x_SW y_SW y_init_SW x at hslope_SW
  change ∀ (X_max : ℤ) (r : ℕ), r ≤ R_SW → x_SW r ≤ (M : ℤ) * X_max → 1 ≤ (M : ℤ) →
    yc_SW r < (N : ℤ) * (4 + 2 * (X_max - X_L) + 4) at hyc_SW
  change (M : ℤ) * X_R' + 18 ≤ u_NE 0 ∧ u_NE 0 + 18 < (M : ℤ) * (X_R' + 2) at hx0_NE
  change (N : ℤ) * 4 + 18 ≤ y_NE 0 at hy0_NE
  change (M : ℤ) * (X_R' + (L_end : ℤ) - 5) + 18 ≤ u_NE R_NE at hxR_NE_seg
  change ∀ d x : ℤ, 2 ≤ d → (M : ℤ) * (X_R' + d + 1) ≤ x → x ≤ u_NE R_NE →
    (N : ℤ) * (4 + (d - 3) / 2) + 18 ≤ loWallFn R_NE u_NE y_NE y_init_NE x at hslope_NE
  change ∀ (X_max : ℤ) (r : ℕ), r ≤ R_NE → u_NE r ≤ (M : ℤ) * X_max → 1 ≤ (M : ℤ) →
    yc_NE r < (N : ℤ) * (4 + 2 * (X_max - X_R') + 4) at hyc_NE
  change (M : ℤ) * X_R' + 18 ≤ u_SE 0 ∧ u_SE 0 + 18 < (M : ℤ) * (X_R' + 2) at hx0_SE
  change (N : ℤ) * 4 + 18 ≤ y_SE 0 at hy0_SE
  change (M : ℤ) * (X_R' + (L_end : ℤ) - 5) + 18 ≤ u_SE R_SE at hxR_SE_seg
  change ∀ d x : ℤ, 2 ≤ d → (M : ℤ) * (X_R' + d + 1) ≤ x → x ≤ u_SE R_SE →
    (N : ℤ) * (4 + (d - 3) / 2) + 18 ≤ loWallFn R_SE u_SE y_SE y_init_SE x at hslope_SE
  change ∀ (X_max : ℤ) (r : ℕ), r ≤ R_SE → u_SE r ≤ (M : ℤ) * X_max → 1 ≤ (M : ℤ) →
    yc_SE r < (N : ℤ) * (4 + 2 * (X_max - X_R') + 4) at hyc_SE
  -- Helper arithmetic on M and N
  have hM_pos : 1 ≤ (M : ℤ) := by dsimp [M]; omega
  have hN_pos : 100 ≤ (N : ℤ) := by dsimp [N]; omega
  have hxL_neg_bd : -(M : ℤ) * ((D : ℤ) + 1) ≤ x_L := by
    have hm1 : (M : ℤ) * (-(D : ℤ) - 1) ≤ (M : ℤ) * (X_L - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have heq : -(M : ℤ) * ((D : ℤ) + 1) = (M : ℤ) * (-(D : ℤ) - 1) := by ring
    linarith only [hm1, heq, hxL_bounds.1]
  have hxR_pos_bd : x_R ≤ (M : ℤ) * ((D : ℤ) + 1) := by
    have hm1 : (M : ℤ) * (-X_R' + 1) ≤ (M : ℤ) * ((D : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact hxR_bounds.2.trans hm1
  have hxR_lt_seg_L : x_R < (M : ℤ) * (X_L + (L_end : ℤ) - 5) + 18 := by
    have hm1 : (M : ℤ) * (-X_R' + 1) ≤ (M : ℤ) * (X_L + (L_end : ℤ) - 5) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact lt_of_le_of_lt hxR_bounds.2 (lt_of_le_of_lt hm1 (by omega))
  have hxL_lt_seg_R : -x_L < (M : ℤ) * (X_R' + (L_end : ℤ) - 5) + 18 := by
    have hm1 : (M : ℤ) * (-X_L + 1) ≤ (M : ℤ) * (X_R' + (L_end : ℤ) - 5) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h1 : -x_L ≤ (M : ℤ) * (-X_L + 1) := by
      have heq : -(M : ℤ) * (X_L - 1) = (M : ℤ) * (-X_L + 1) := by ring
      linarith only [hxL_bounds.1, heq]
    exact lt_of_le_of_lt h1 (lt_of_le_of_lt hm1 (by omega))
  have hxL_lo_7 : (M : ℤ) * (X_L + 7 + 1) ≤ x_R - 18 := by
    have hm1 : (M : ℤ) * (X_L + 8) ≤ (M : ℤ) * (-X_R') :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith only [hxR_bounds.1, hm1]
  have hxR_lo_7 : (M : ℤ) * (X_R' + 7 + 1) ≤ -(x_L + 18) := by
    have hm1 : (M : ℤ) * (X_R' + 8) ≤ (M : ℤ) * (-X_L) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h1 : (M : ℤ) * (-X_L) ≤ -(x_L + 18) := by
      have heq : -(M : ℤ) * X_L = (M : ℤ) * (-X_L) := by ring
      linarith only [hxL_bounds.2, heq]
    linarith only [hm1, h1]
  have hm37 : (ubOddM : ℤ) = 37 := by rw [ubOddM_def]; norm_num
  have hxL_lt_xR_37 : x_L + 37 ≤ x_R := by
    have hm8 : (M : ℤ) * X_L + 8 * (M : ℤ) = (M : ℤ) * (X_L + 7 + 1) := by ring
    omega
  have h18_lt_N : (18 : ℤ) < (N : ℤ) := by omega
  have htop_ge_K : 2 * (N : ℤ) + 18 ≤ y_topL ∧ 2 * (N : ℤ) + 18 ≤ y_topR := ⟨by omega, by omega⟩
  have hbot_ge_K : 2 * (N : ℤ) + 18 ≤ -y_botL ∧ 2 * (N : ℤ) + 18 ≤ -y_botR := ⟨by omega, by omega⟩
  have hsep : ∀ x y : ℤ, x_L ≤ x → x ≤ x_R → x_L ≤ y → y ≤ x_R → (x - y).natAbs ≤ 1 →
      (-topDiamondMin x_L x_R (-y_botL) (-y_botR)
        R_SW x_SW y_SW y_init_SW R_SE u_SE y_SE y_init_SE x) + 2 ≤
      topDiamondMin x_L x_R y_topL y_topR
        R_NW x_NW y_NW y_init_NW R_NE u_NE y_NE y_init_NE y := by
    intro x y _ _ _ _ _
    have hlo := topDiamondMin_ge_of_lower (x_L := x_L) (x_R := x_R)
      hw_NW (by omega) hw_NE (by omega) htop_ge_K.1 htop_ge_K.2 (by omega) (by omega) y
    have hhi := topDiamondMin_ge_of_lower (x_L := x_L) (x_R := x_R)
      hw_SW (by omega) hw_SE (by omega) hbot_ge_K.1 hbot_ge_K.2 (by omega) (by omega) x
    omega
  have hN_mul_6 : 6 * (N : ℤ) ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by
    have h1 : (6 : ℤ) ≤ 4 * (D : ℤ) + 10 := by omega
    have h2 : (N : ℤ) * 6 ≤ (N : ℤ) * (4 * (D : ℤ) + 10) :=
      mul_le_mul_of_nonneg_left h1 (by omega)
    omega
  have hy_topL_leB : y_topL ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_topR_leB : y_topR ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_botL_leB : -y_botL ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_botR_leB : -y_botR ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_iNW_leB : y_init_NW ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_iNE_leB : y_init_NE ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_iSW_leB : y_init_SW ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hy_iSE_leB : y_init_SE ≤ (N : ℤ) * (4 * (D : ℤ) + 10) := by omega
  have hyc_bnd {z0x : ℤ} {R : ℕ} {xw yc : ℕ → ℤ} (hz0x : -(D : ℤ) ≤ z0x)
      (hyc : ∀ (X_max : ℤ) (r : ℕ), r ≤ R → xw r ≤ (M : ℤ) * X_max → 1 ≤ (M : ℤ) →
        yc r < (N : ℤ) * (4 + 2 * (X_max - z0x) + 4)) :
      ∀ r ≤ R, xw r ≤ (M : ℤ) * ((D : ℤ) + 1) → yc r < (N : ℤ) * (4 * (D : ℤ) + 10) := by
    intro r hr hxw
    have h1 := hyc ((D : ℤ) + 1) r hr hxw hM_pos
    have h2 : 4 + 2 * ((D : ℤ) + 1 - z0x) + 4 ≤ 4 * (D : ℤ) + 10 := by omega
    have hmul : (N : ℤ) * (4 + 2 * ((D : ℤ) + 1 - z0x) + 4) ≤ (N : ℤ) * (4 * (D : ℤ) + 10) :=
      mul_le_mul_of_nonneg_left h2 (by omega)
    omega
  have hbound : ∀ x : ℤ, x_L ≤ x → x ≤ x_R →
      -(N : ℤ) * (4 * (D : ℤ) + 10) ≤
        -topDiamondEnv x_L x_R (-y_botL) (-y_botR)
          R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE x ∧
      topDiamondEnv x_L x_R y_topL y_topR
        R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE x ≤
        (N : ℤ) * (4 * (D : ℤ) + 10) := by
    intro x hx1 hx2
    have htop := topDiamondEnv_le_bound hw_NW hw_NE hy_topL_leB hy_topR_leB hy_iNW_leB hy_iNE_leB
      (by omega) (by omega) hxL_neg_bd hxR_pos_bd
      (hyc_bnd hXL_rng.1 hyc_NW) (hyc_bnd hXR'_rng.1 hyc_NE) hx1 hx2
    have hbot := topDiamondEnv_le_bound hw_SW hw_SE hy_botL_leB hy_botR_leB hy_iSW_leB hy_iSE_leB
      (by omega) (by omega) hxL_neg_bd hxR_pos_bd
      (hyc_bnd hXL_rng.1 hyc_SW) (hyc_bnd hXR'_rng.1 hyc_SE) hx1 hx2
    exact ⟨by linarith only [hbot], htop⟩
  have hxL_neg : x_L ≤ 0 := by
    have : (M : ℤ) * X_L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have hxR_pos : 0 ≤ x_R := by
    have : 0 ≤ (M : ℤ) * (-X_R') := mul_nonneg (by omega) (by omega)
    omega
  have horigin : x_L ≤ 0 ∧ 0 ≤ x_R ∧
      -topDiamondEnv x_L x_R (-y_botL) (-y_botR)
        R_SW x_SW y_SW yc_SW y_init_SW R_SE u_SE y_SE yc_SE y_init_SE 0 ≤ 0 ∧
      0 ≤ topDiamondEnv x_L x_R y_topL y_topR
        R_NW x_NW y_NW yc_NW y_init_NW R_NE u_NE y_NE yc_NE y_init_NE 0 := by
    have htop0 := (topDiamondMin_ge_of_lower (x_L := x_L) (x_R := x_R) hw_NW (by omega)
      hw_NE (by omega) htop_ge_K.1 htop_ge_K.2 (by omega) (by omega) 0).trans
      (topDiamondMin_le_topDiamondEnv (yc_NE := yc_NE) hw_NW (by omega))
    have hbot0 := (topDiamondMin_ge_of_lower (x_L := x_L) (x_R := x_R) hw_SW (by omega)
      hw_SE (by omega) hbot_ge_K.1 hbot_ge_K.2 (by omega) (by omega) 0).trans
      (topDiamondMin_le_topDiamondEnv (yc_NE := yc_SE) hw_SW (by omega))
    exact ⟨hxL_neg, hxR_pos, by omega, by omega⟩
  have hno6 : ∀ x₀ y₀ : ℤ, x_L - 18 ≤ x₀ → x₀ ≤ x_R →
      -(N : ℤ) * (4 * (D : ℤ) + 10) - 18 ≤ y₀ → y₀ ≤ (N : ℤ) * (4 * (D : ℤ) + 10) →
      ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card < 6 := by
    intro x₀ y₀ hx1 hx2 hy1 hy2
    refine hno6_box (x₀, y₀) ?_
    rw [mem_rectFinset_iff]
    change (-(M : ℤ) * ((D : ℤ) + 1) - 18 ≤ x₀ ∧
        x₀ < -(M : ℤ) * ((D : ℤ) + 1) - 18 + ((2 * M * (D + 1) + 19 : ℕ) : ℤ)) ∧
      (-(N : ℤ) * (4 * (D : ℤ) + 10) - 18 ≤ y₀ ∧
        y₀ < -(N : ℤ) * (4 * (D : ℤ) + 10) - 18 + ((2 * N * (4 * D + 10) + 19 : ℕ) : ℤ))
    have hx_eq : -(M : ℤ) * ((D : ℤ) + 1) - 18 + ((2 * M * (D + 1) + 19 : ℕ) : ℤ) =
        (M : ℤ) * ((D : ℤ) + 1) + 1 := by push_cast; ring
    have hy_eq : -(N : ℤ) * (4 * (D : ℤ) + 10) - 18 + ((2 * N * (4 * D + 10) + 19 : ℕ) : ℤ) =
        (N : ℤ) * (4 * (D : ℤ) + 10) + 1 := by push_cast; ring
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hN6 : (N : ℤ) * (4 + (7 - 3) / 2) = 6 * (N : ℤ) := by ring
  intro hocc0
  have hfind := exists_sealed_diamond_blocking (m := ubOddM)
    (by rw [ubOddM_def]; decide : 19 ≤ ubOddM)
    (x_L := x_L) (x_R := x_R) (y_topL := y_topL) (y_topR := y_topR)
    (y_botL := y_botL) (y_botR := y_botR)
    (y_bot_bound := -(N : ℤ) * (4 * (D : ℤ) + 10))
    (y_top_bound := (N : ℤ) * (4 * (D : ℤ) + 10))
    (by omega)
    hw_NW (by omega) (by omega) (by omega)
    (fun w h1 h2 h3 ↦ by rw [hm18] at h1 h2 h3; exact h_NW_strip w (by omega) (by omega) h3)
    hw_NE (by omega) (by omega) (by omega)
    (fun w h1 h2 h3 ↦ by rw [hm18] at h1 h2 h3; exact h_NE_strip w (by omega) (by omega) h3)
    hw_SW (by omega) (by omega) (by omega)
    (fun w h1 h2 h3 ↦ by rw [hm18] at h1 h2 h3; exact h_SW_strip w (by omega) (by omega) h3)
    hw_SE (by omega) (by omega) (by omega)
    (fun w h1 h2 h3 ↦ by rw [hm18] at h1 h2 h3; exact h_SE_strip w (by omega) (by omega) h3)
    (by omega)
    (by
      rw [hm18, show ((18 : ℕ) : ℤ) = 18 by rfl]
      have hs := hslope_NE 7 (-(x_L + 18)) (by omega) hxR_lo_7 (by omega)
      rw [hN6] at hs
      omega)
    (by omega)
    (by
      rw [hm18, show ((18 : ℕ) : ℤ) = 18 by rfl]
      have hs := hslope_NW 7 (x_R - 18) (by omega) hxL_lo_7 (by omega)
      rw [hN6] at hs
      omega)
    (by omega)
    (by
      rw [hm18, show ((18 : ℕ) : ℤ) = 18 by rfl]
      have hs := hslope_SE 7 (-(x_L + 18)) (by omega) hxR_lo_7 (by omega)
      rw [hN6] at hs
      omega)
    (by omega)
    (by
      rw [hm18, show ((18 : ℕ) : ℤ) = 18 by rfl]
      have hs := hslope_SW 7 (x_R - 18) (by omega) hxL_lo_7 (by omega)
      rw [hN6] at hs
      omega)
    hclose_topL hclose_botL hclose_topR hclose_botR
    hleft_bar hright_bar hsep horigin hbound hno6 hocc0
  exact hno_center hfind

/-! ### Probabilistic estimates and Theorem 1.1 asymptotics -/

private lemma measurableSet_initStripGood (ε δ p : ℝ) (X : ℤ) :
    MeasurableSet {ξ : (ℤ × ℤ) → SiteState | InitStripGood ε δ p X ξ} := by
  have heq : {ξ : (ℤ × ℤ) → SiteState | InitStripGood ε δ p X ξ} =
      ⋃ t ∈ Finset.range (4 * ⌈ε / (37 * p)⌉₊),
        ⋂ w ∈ rectFinset ((blockWidth δ p : ℤ) * (X - 1) - 18)
          (2 * (blockHeight ubOddM ε p : ℤ) + 18 + 37 * (t : ℤ))
          (3 * blockWidth δ p + 18) 37,
          {ξ | ξ w ≠ .occupied} := by
    ext ξ; simp [initStripGood_iff]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦
    Finset.measurableSet_biInter _ fun w _ ↦
      (measurableSet_singleton _).compl.preimage (measurable_pi_apply w)

private lemma prob_not_initStripGood_equiv_le {ε p q : ℝ} (hp : 0 < p) (hp_half : p ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hM60 : 60 ≤ blockWidth (1 / 1036) p)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (X : ℤ) :
    let δ : ℝ := 1 / 1036
    let T := 4 * ⌈ε / (37 * p)⌉₊
    (pollutedMeasure p q).real {ξ | ¬ InitStripGood ε δ p X (fun u ↦ ξ (e u))} ≤
      Real.exp (-((T : ℝ) * Real.sqrt p)) := by
  intro δ T
  have heq : {ξ : (ℤ × ℤ) → SiteState | ¬ InitStripGood ε δ p X (fun u ↦ ξ (e u))} =
      {ξ | (fun u ↦ ξ (e u)) ∈ {η | InitStripGood ε δ p X η}ᶜ} := rfl
  rw [heq, pollutedMeasure_real_preimage_equiv p q e (measurableSet_initStripGood ε δ p X).compl]
  exact prob_not_initStripGood_le hp hp_half hq0 hpq hM60 X

private lemma exp_neg_two_mul_le_one_sub_ub {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) :
    Real.exp (-(2 * p)) ≤ 1 - p := by
  have hsq : (1 + p) ^ 2 ≤ Real.exp (2 * p) := by
    calc (1 + p) ^ 2 ≤ (Real.exp p) ^ 2 :=
          sq_le_sq' (by linarith [Real.exp_pos p]) (by linarith [Real.add_one_le_exp p])
      _ = Real.exp ((2 : ℕ) * p) := (Real.exp_nat_mul p 2).symm
      _ = Real.exp (2 * p) := by ring_nf
  have hpoly : 1 ≤ (1 - p) * (1 + p) ^ 2 := by
    have : (1 - p) * (1 + p) ^ 2 = 1 + p * (1 - p - p ^ 2) := by ring
    have hp2 : p ^ 2 ≤ p / 2 := by nlinarith
    linarith [mul_nonneg hp0 (show 0 ≤ 1 - p - p ^ 2 by linarith)]
  have hprod : 1 ≤ (1 - p) * Real.exp (2 * p) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hsq (by linarith))
  have hexp := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(2 * p))).le
  have hcancel : (1 - p) * Real.exp (2 * p) * Real.exp (-(2 * p)) = 1 - p := by
    rw [mul_assoc, ← Real.exp_add]; simp
  linarith

private lemma prob_trial_lower_bound {ε C p q : ℝ} (hε : 0 < ε) (hC4 : 4 ≤ C)
    (hp : 0 < p) (hp14 : p ≤ 1 / 4) (hp_eps : p ≤ ε / 222)
    (hp_small : p ≤ 1 / (8 * ε)) (hp_cbar : p ≤ 1 / (16 * Real.exp (-1824 * ε) * ε ^ 2 / 51800))
    (hq0 : 0 ≤ q) (hpq : p + q ≤ 1) (hqC : C * p ^ 2 / Real.log (1 / p) ≤ q)
    (hM60 : 60 ≤ blockWidth (1 / 1036) p) :
    let N := blockHeight ubOddM ε p
    let M := blockWidth (1 / 1036) p
    let p_bar := 1 - (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19)
    let p_trial := p_bar * (15 / 16 : ℝ) ^ 2
    let c_tr : ℝ := (16 * Real.exp (-1824 * ε) * ε ^ 2 / 51800 / 2) * (225 / 256)
    0 < c_tr ∧ c_tr * p / Real.log (1 / p) ≤ p_trial ∧ p_trial ≤ 1 := by
  intro N M p_bar p_trial c_tr
  have hctr_pos : 0 < c_tr := by dsimp [c_tr]; positivity
  have h4p : (4 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have hlog_gt1 : 1 < Real.log (1 / p) :=
    real_log_four_gt_one.trans_le (Real.log_le_log (by norm_num) h4p)
  have hlog_nn : 0 ≤ Real.log (1 / p) := by linarith
  have hN_bounds : 2 * ε / p ≤ (N : ℝ) ∧ (N : ℝ) ≤ 4 * ε / p := by
    have hm37 : ubOddM = 37 := ubOddM_def
    have hN_eq : (N : ℝ) = 74 * (⌈ε / (37 * p)⌉₊ : ℝ) := by
      dsimp only [N]; rw [blockHeight_def, hm37]; push_cast; ring
    have hc_ge : ε / (37 * p) ≤ (⌈ε / (37 * p)⌉₊ : ℝ) := Nat.le_ceil _
    have h6 : 6 ≤ ε / (37 * p) := by
      have : 222 * p ≤ ε := by linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 222)).mp hp_eps]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hc_lt : (⌈ε / (37 * p)⌉₊ : ℝ) < 2 * (ε / (37 * p)) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ ε / (37 * p) by positivity)
      linarith
    constructor
    · rw [hN_eq]; calc 2 * ε / p = 74 * (ε / (37 * p)) := by field_simp [hp.ne']; ring
        _ ≤ 74 * (⌈ε / (37 * p)⌉₊ : ℝ) := by gcongr
    · rw [hN_eq]; calc 74 * (⌈ε / (37 * p)⌉₊ : ℝ) ≤ 74 * (2 * (ε / (37 * p))) := by gcongr
        _ = 4 * ε / p := by field_simp [hp.ne']; ring
  have hcN_le : Real.exp (-1824 * ε) ≤ (1 - p) ^ (19 * 12 * N) := by
    have h1 : Real.exp (-(2 * p)) ≤ 1 - p := exp_neg_two_mul_le_one_sub_ub hp.le (by linarith)
    have hexp_pow : Real.exp (-(456 * p * (N : ℝ))) ≤ (1 - p) ^ (19 * 12 * N) := by
      calc Real.exp (-(456 * p * (N : ℝ)))
          = (Real.exp (-(2 * p))) ^ (19 * 12 * N) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ (1 - p) ^ (19 * 12 * N) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
    have hpn : 456 * p * (N : ℝ) ≤ 1824 * ε := by
      have : p * (N : ℝ) ≤ 4 * ε := by
        have := mul_le_mul_of_nonneg_left hN_bounds.2 hp.le
        rwa [mul_div_cancel₀ _ hp.ne'] at this
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_pow
  have h1q_le : 4 * ε * p / Real.log (1 / p) ≤ 1 - (1 - q) ^ N := by
    have hNq : 8 * ε * p / Real.log (1 / p) ≤ (N : ℝ) * q := by
      have hq4 : 4 * p ^ 2 / Real.log (1 / p) ≤ q :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC4 (sq_nonneg p)) hlog_nn).trans hqC
      calc 8 * ε * p / Real.log (1 / p)
          = (2 * ε / p) * (4 * p ^ 2 / Real.log (1 / p)) := by field_simp [hp.ne']; ring
        _ ≤ (N : ℝ) * q := mul_le_mul hN_bounds.1 hq4 (by positivity) (by positivity)
    have hκ_le1 : 8 * ε * p / Real.log (1 / p) ≤ 1 := by
      have h8 : 8 * ε * p ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ε)).mp hp_small
        linarith
      exact div_le_one_of_le₀ (h8.trans hlog_gt1.le) hlog_nn
    have h1q_exp : (1 - q) ^ N ≤ Real.exp (-((N : ℝ) * q)) := by
      have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      calc (1 - q) ^ N ≤ (Real.exp (-q)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
        _ = Real.exp (-((N : ℝ) * q)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_κ : Real.exp (-((N : ℝ) * q)) ≤ Real.exp (-(8 * ε * p / Real.log (1 / p))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsub := real_exp_neg_le_one_sub_half (by positivity) hκ_le1
    have hhalf : (8 * ε * p / Real.log (1 / p)) / 2 = 4 * ε * p / Real.log (1 / p) := by ring
    linarith
  have hM19_lb : (1 / 51800 : ℝ) * p⁻¹ * Real.log (1 / p) ≤ ((M / 19 : ℕ) : ℝ) := by
    have hdiv25 : M ≤ 25 * (M / 19) := by omega
    have hM_real : (1 / 2 : ℝ) * ((1 / 1036 : ℝ) * p⁻¹ * Real.log (1 / p)) ≤ (M : ℝ) := by
      have hlt : (1 / 1036 : ℝ) * p⁻¹ * Real.log p⁻¹ - 1 < (M : ℝ) := by
        dsimp [M]; rw [blockWidth_def]; exact Nat.sub_one_lt_floor _
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      simp only [one_div] at hlt ⊢
      linarith only [hlt, hM1]
    calc (1 / 51800 : ℝ) * p⁻¹ * Real.log (1 / p)
        = (1 / 25 : ℝ) * ((1 / 2 : ℝ) * ((1 / 1036 : ℝ) * p⁻¹ * Real.log (1 / p))) := by ring
      _ ≤ (1 / 25 : ℝ) * (M : ℝ) := by gcongr
      _ ≤ ((M / 19 : ℕ) : ℝ) := by
          have : (M : ℝ) ≤ 25 * ((M / 19 : ℕ) : ℝ) := by exact_mod_cast hdiv25
          linarith
  let x : ℝ := (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2
  have hx01 : 0 ≤ x ∧ x ≤ 1 := by
    have h1p0 : 0 ≤ (1 - p) ^ (19 * 12 * N) := pow_nonneg (by linarith) _
    have h1p1 : (1 - p) ^ (19 * 12 * N) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h1q0 : 0 ≤ (1 - q) ^ N := pow_nonneg (by linarith) _
    have h1q1 : (1 - q) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hsq1 : (1 - (1 - q) ^ N) ^ 2 ≤ 1 := by nlinarith
    exact ⟨mul_nonneg h1p0 (sq_nonneg _), by nlinarith⟩
  let c_bar : ℝ := 16 * Real.exp (-1824 * ε) * ε ^ 2 / 51800
  have hcbar_pos : 0 < c_bar := by dsimp [c_bar]; positivity
  have hMx_lb : c_bar * p / Real.log (1 / p) ≤ ((M / 19 : ℕ) : ℝ) * x := by
    have hx_lb : 16 * Real.exp (-1824 * ε) * ε ^ 2 * p ^ 2 / (Real.log (1 / p)) ^ 2 ≤ x := by
      have hsq : (4 * ε * p / Real.log (1 / p)) ^ 2 ≤ (1 - (1 - q) ^ N) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1q_le 2
      have heq : 16 * Real.exp (-1824 * ε) * ε ^ 2 * p ^ 2 / (Real.log (1 / p)) ^ 2 =
          Real.exp (-1824 * ε) * (4 * ε * p / Real.log (1 / p)) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul hcN_le hsq (by positivity) (pow_nonneg (by linarith) _)
    calc c_bar * p / Real.log (1 / p)
        = ((1 / 51800 : ℝ) * p⁻¹ * Real.log (1 / p)) *
            (16 * Real.exp (-1824 * ε) * ε ^ 2 * p ^ 2 / (Real.log (1 / p)) ^ 2) := by
          dsimp [c_bar]; field_simp [hp.ne', hlog_gt1.ne']
      _ ≤ ((M / 19 : ℕ) : ℝ) * x := mul_le_mul hM19_lb hx_lb (by positivity) (by positivity)
  have hcb_le1 : c_bar * p / Real.log (1 / p) ≤ 1 := by
    have h1 : c_bar * p ≤ 1 := by
      have := (le_div_iff₀ hcbar_pos).mp hp_cbar
      linarith
    exact div_le_one_of_le₀ (h1.trans hlog_gt1.le) hlog_nn
  have hpow_ub : (1 - x) ^ (M / 19) ≤ 1 - c_bar * p / Real.log (1 / p) / 2 := by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hexp : (1 - x) ^ (M / 19) ≤ Real.exp (-(((M / 19 : ℕ) : ℝ) * x)) := by
      calc (1 - x) ^ (M / 19) ≤ (Real.exp (-x)) ^ (M / 19) :=
            pow_le_pow_left₀ (by linarith [hx01.2]) h1 _
        _ = Real.exp (-(((M / 19 : ℕ) : ℝ) * x)) := by rw [← Real.exp_nat_mul]; ring_nf
    exact hexp.trans ((Real.exp_le_exp.mpr (by linarith)).trans
      (real_exp_neg_le_one_sub_half (by positivity) hcb_le1))
  have hp_bar_lb : c_bar * p / Real.log (1 / p) / 2 ≤ p_bar := by
    change c_bar * p / Real.log (1 / p) / 2 ≤ 1 - (1 - x) ^ (M / 19)
    linarith
  have hp_bar_le1 : p_bar ≤ 1 := by
    have : 0 ≤ (1 - x) ^ (M / 19) := pow_nonneg (by linarith [hx01.2]) _
    change 1 - (1 - x) ^ (M / 19) ≤ 1; linarith
  refine ⟨hctr_pos, ?_, ?_⟩
  · calc c_tr * p / Real.log (1 / p)
        = (c_bar * p / Real.log (1 / p) / 2) * (15 / 16 : ℝ) ^ 2 := by
          dsimp [c_tr, c_bar]; ring
      _ ≤ p_bar * (15 / 16 : ℝ) ^ 2 := by gcongr
  · calc p_bar * (15 / 16 : ℝ) ^ 2
        ≤ 1 * 1 := mul_le_mul hp_bar_le1 (by norm_num) (by norm_num) zero_le_one
      _ = 1 := one_mul 1

private lemma measureReal_union4_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A₁ A₂ A₃ A₄ : Set α) :
    μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄) ≤ μ.real A₁ + μ.real A₂ + μ.real A₃ + μ.real A₄ := by
  calc μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄)
      ≤ μ.real (A₁ ∪ A₂ ∪ A₃) + μ.real A₄ := measureReal_union_le _ _
    _ ≤ (μ.real (A₁ ∪ A₂) + μ.real A₃) + μ.real A₄ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ μ.real A₁ + μ.real A₂ + μ.real A₃ + μ.real A₄ :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl

private lemma measureReal_union6_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A₁ A₂ A₃ A₄ A₅ A₆ : Set α) :
    μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) ≤
      μ.real A₁ + μ.real A₂ + μ.real A₃ + μ.real A₄ + μ.real A₅ + μ.real A₆ := by
  calc μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆)
      ≤ μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) + μ.real A₆ := measureReal_union_le _ _
    _ ≤ (μ.real (A₁ ∪ A₂ ∪ A₃ ∪ A₄) + μ.real A₅) + μ.real A₆ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ (μ.real (A₁ ∪ A₂ ∪ A₃) + μ.real A₄ + μ.real A₅) + μ.real A₆ :=
        add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
    _ ≤ (μ.real (A₁ ∪ A₂) + μ.real A₃ + μ.real A₄ + μ.real A₅) + μ.real A₆ :=
        add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ μ.real A₁ + μ.real A₂ + μ.real A₃ + μ.real A₄ + μ.real A₅ + μ.real A₆ :=
        add_le_add (add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl)
          le_rfl) le_rfl

private lemma originVertAugOccProb_le_linear_mul :
    ∃ (C p₁ B : ℝ), 4 ≤ C ∧ 0 < p₁ ∧ 0 < B ∧
      ∀ {p q : ℝ}, 0 < p → p ≤ p₁ → p + q ≤ 1 → C * p ^ 2 / Real.log (1 / p) ≤ q →
        originVertAugOccProb p q ≤ B * p := by
  obtain ⟨ε, hε, C, hC4, p₀, hp₀, hp₀_14, hp₀_eps, hsafe, hdims⟩ := exists_ubSafeParams
  let c_N : ℝ := Real.exp (-1824 * ε)
  let c_bar : ℝ := 16 * c_N * ε ^ 2 / 51800
  let c_tr : ℝ := (c_bar / 2) * (225 / 256 : ℝ)
  have hcN_pos : 0 < c_N := Real.exp_pos _
  have hcbar_pos : 0 < c_bar := by dsimp [c_bar]; positivity
  have hctr_pos : 0 < c_tr := by dsimp [c_tr]; positivity
  let p₁ : ℝ := min p₀ (min (1 / (8 * ε)) (1 / c_bar))
  have hp₁_pos : 0 < p₁ := lt_min hp₀ (lt_min (by positivity) (by positivity))
  let K_J : ℕ := ⌈1 / c_tr⌉₊
  have hKJ_ge : 1 / c_tr ≤ (K_J : ℝ) := Nat.le_ceil _
  have hKJ_pos : 1 ≤ K_J := Nat.ceil_pos.mpr (by positivity)
  let C_tail : ℝ := 4 * ((K_J : ℝ) + 1)
  let C_strip : ℝ := 4 * ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256
  let C_D : ℝ := 132 * ((K_J : ℝ) + 1) + 100
  let C_W : ℝ := 2 * (C_D + 1) + 19
  let C_H : ℝ := 8 * ε * (4 * C_D + 10) + 19
  let C_box : ℝ := C_W * C_H * (361 ^ 6 : ℝ) * (16 ^ 7 : ℝ)
  let B : ℝ := 2 + C_tail + C_strip + C_box + 289
  have hB_pos : 0 < B := by dsimp [B, C_tail, C_strip, C_box, C_W, C_H, C_D]; positivity
  refine ⟨C, p₁, B, hC4, hp₁_pos, hB_pos, fun {p q} hp hpp₁ hpq hqC ↦ ?_⟩
  have hpp₀ : p ≤ p₀ := hpp₁.trans (min_le_left _ _)
  have hp14 : p ≤ 1 / 4 := hpp₀.trans hp₀_14
  have hp_eps : p ≤ ε / 222 := hpp₀.trans hp₀_eps
  have hp_small : p ≤ 1 / (8 * ε) := hpp₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp_cbar : p ≤ 1 / c_bar := hpp₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4p : (4 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have hlog_gt1 : 1 < Real.log (1 / p) :=
    real_log_four_gt_one.trans_le (Real.log_le_log (by norm_num) h4p)
  have hlog_nn : 0 ≤ Real.log (1 / p) := by linarith
  have hq0 : 0 ≤ q := le_trans (div_nonneg (by positivity) hlog_nn) hqC
  have hq1 : q ≤ 1 := by linarith
  obtain ⟨hM60, hHV, _, hN100⟩ := hdims hp hpp₀
  have hsafe_p : ∀ z : ℤ × ℤ, 1 - ubEta ≤
      (pollutedMeasure p q).real {ξ | IsSafeBlock ubOddM ubProtK ε (1 / 1036) p z ξ} :=
    fun z ↦ hsafe z hp hpp₀ hpq hqC
  let δ : ℝ := 1 / 1036
  let M : ℕ := blockWidth δ p
  let N : ℕ := blockHeight ubOddM ε p
  let L_loc : ℕ := 10 * ⌈Real.log (1 / p)⌉₊
  let J : ℕ := ⌈(K_J : ℝ) * (Real.log (1 / p)) ^ 2 / p⌉₊
  let D : ℕ := J * (6 * L_loc + 12) + 100
  let L_end : ℕ := 2 * D + 6
  let W_tr : ℤ := 6 * (L_loc : ℤ) + 12
  let X_fn : ℕ → ℤ := fun j ↦ -(D : ℤ) + (j : ℤ) * W_tr
  have hL_loc_ge : 2 ≤ L_loc := by
    have : 1 ≤ ⌈Real.log (1 / p)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    dsimp [L_loc]; omega
  -- Define bad events
  let BadL : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ¬ ∃ j ∈ Finset.range J, LeftDiamondTrial ε δ p L_loc (X_fn j) ξ}
  let BadR : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ¬ ∃ j ∈ Finset.range J, LeftDiamondTrial ε δ p L_loc (X_fn j) (negFstCfg ξ)}
  let BadTail (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (j : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | isBadTailContour (macroTileIndicator ubOddM ubProtK ε δ p (X_fn j, 4) e ξ) L_loc}
  let BadStrip (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) (j : ℕ) : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ¬ InitStripGood ε δ p (X_fn j) (fun u ↦ ξ (e u))}
  let W_box : ℕ := 2 * M * (D + 1) + 19
  let H_box : ℕ := 2 * N * (4 * D + 10) + 19
  let BadSix : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ∃ u ∈ rectFinset (-(M : ℤ) * ((D : ℤ) + 1) - 18) (-(N : ℤ) * (4 * (D : ℤ) + 10) - 18)
      W_box H_box, 6 ≤ ((rectFinset u.1 u.2 19 19).filter fun w ↦ ξ w = .occupied).card}
  let BadCenter : Set ((ℤ × ℤ) → SiteState) :=
    {ξ | ∃ u : ℤ × ℤ, lInfDistZ2 (0, 0) u ≤ 8 ∧ ξ u = .occupied}
  let E_tail : Set ((ℤ × ℤ) → SiteState) :=
    (⋃ j ∈ Finset.range J, BadTail equivId j) ∪
    (⋃ j ∈ Finset.range J, BadTail equivNegSnd j) ∪
    (⋃ j ∈ Finset.range J, BadTail equivNegFst j) ∪
    (⋃ j ∈ Finset.range J, BadTail equivNegFstNegSnd j)
  let E_strip : Set ((ℤ × ℤ) → SiteState) :=
    (⋃ j ∈ Finset.range J, BadStrip equivId j) ∪
    (⋃ j ∈ Finset.range J, BadStrip equivNegSnd j) ∪
    (⋃ j ∈ Finset.range J, BadStrip equivNegFst j) ∪
    (⋃ j ∈ Finset.range J, BadStrip equivNegFstNegSnd j)
  have hcov : {ξ : (ℤ × ℤ) → SiteState | EventuallyVertAugOccupied ξ (0, 0)} ⊆
      BadL ∪ BadR ∪ E_tail ∪ E_strip ∪ BadSix ∪ BadCenter := by
    intro ξ hocc
    by_cases hL : ξ ∈ BadL
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hL))))
    · by_cases hR : ξ ∈ BadR
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hR))))
      · by_cases htNW : ∃ j ∈ Finset.range J, ξ ∈ BadTail equivId j
        · rcases htNW with ⟨j, hj, h⟩
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl
            (Set.mem_biUnion hj h)))))))
        · by_cases htSW : ∃ j ∈ Finset.range J, ξ ∈ BadTail equivNegSnd j
          · rcases htSW with ⟨j, hj, h⟩
            exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr
              (Set.mem_biUnion hj h)))))))
          · by_cases htNE : ∃ j ∈ Finset.range J, ξ ∈ BadTail equivNegFst j
            · rcases htNE with ⟨j, hj, h⟩
              exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_biUnion hj h))))))
            · by_cases htSE : ∃ j ∈ Finset.range J, ξ ∈ BadTail equivNegFstNegSnd j
              · rcases htSE with ⟨j, hj, h⟩
                exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_biUnion hj h)))))
              · by_cases hsNW : ∃ j ∈ Finset.range J, ξ ∈ BadStrip equivId j
                · rcases hsNW with ⟨j, hj, h⟩
                  exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl
                    (Set.mem_biUnion hj h))))))
                · by_cases hsSW : ∃ j ∈ Finset.range J, ξ ∈ BadStrip equivNegSnd j
                  · rcases hsSW with ⟨j, hj, h⟩
                    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr
                      (Set.mem_biUnion hj h))))))
                  · by_cases hsNE : ∃ j ∈ Finset.range J, ξ ∈ BadStrip equivNegFst j
                    · rcases hsNE with ⟨j, hj, h⟩
                      exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Set.mem_biUnion hj h)))))
                    · by_cases hsSE : ∃ j ∈ Finset.range J, ξ ∈ BadStrip equivNegFstNegSnd j
                      · rcases hsSE with ⟨j, hj, h⟩
                        exact Or.inl (Or.inl (Or.inr (Or.inr (Set.mem_biUnion hj h))))
                      · by_cases hsix : ξ ∈ BadSix
                        · exact Or.inl (Or.inr hsix)
                        · by_cases hcen : ξ ∈ BadCenter
                          · exact Or.inr hcen
                          · exfalso
                            refine not_vertAugOcc_of_goodDiamondEvents
                              (ε := ε) (δ := δ) (p := p) hM60 hN100 hHV le_rfl le_rfl
                              (not_not.mp hL) (not_not.mp hR) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcen hocc
                            · intro j hj h; exact htNW ⟨j, hj, h⟩
                            · intro j hj h; exact htSW ⟨j, hj, h⟩
                            · intro j hj h; exact htNE ⟨j, hj, h⟩
                            · intro j hj h; exact htSE ⟨j, hj, h⟩
                            · intro j hj; by_contra h
                              exact hsNW ⟨j, hj, by
                                simpa only [BadStrip, Set.mem_ofPred_eq, equivId_apply] using h⟩
                            · intro j hj; by_contra h
                              exact hsSW ⟨j, hj, by
                                simpa only [BadStrip, Set.mem_ofPred_eq,
                                  ← negSndCfg_eq_comp] using h⟩
                            · intro j hj; by_contra h
                              exact hsNE ⟨j, hj, by
                                simpa only [BadStrip, Set.mem_ofPred_eq,
                                  ← negFstCfg_eq_comp] using h⟩
                            · intro j hj; by_contra h
                              exact hsSE ⟨j, hj, by
                                simpa only [BadStrip, Set.mem_ofPred_eq,
                                  ← negFstNegSndCfg_eq_comp_equiv] using h⟩
                            · intro u hu; by_contra hge
                              exact hsix ⟨u, hu, by omega⟩
  -- Bound each bad event
  obtain ⟨_, hp_trial_lb, hp_trial_le1⟩ :=
    prob_trial_lower_bound hε hC4 hp hp14 hp_eps hp_small hp_cbar hq0 hpq hqC hM60
  have hBadL_le : (pollutedMeasure p q).real BadL ≤ p := by
    have htr := prob_not_exists_leftDiamondTrial_le hε hp (by linarith only [hp14]) hq0 hq1
      hpq hp_eps hsafe_p L_loc J (D : ℤ)
    set p_bar := 1 - (1 - (1 - p) ^ (19 * 12 * N) * (1 - (1 - q) ^ N) ^ 2) ^ (M / 19)
    set p_trial := p_bar * (15 / 16 : ℝ) ^ 2
    have hexp_pow : (1 - p_trial) ^ J ≤ Real.exp (-((J : ℝ) * p_trial)) := by
      have h1 : 1 - p_trial ≤ Real.exp (-p_trial) :=
        by linarith only [Real.add_one_le_exp (-p_trial)]
      calc (1 - p_trial) ^ J ≤ (Real.exp (-p_trial)) ^ J :=
            pow_le_pow_left₀ (by linarith only [hp_trial_le1]) h1 J
        _ = Real.exp (-((J : ℝ) * p_trial)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hJp : Real.log (1 / p) ≤ (J : ℝ) * p_trial := by
      have hJ_ge : (K_J : ℝ) * (Real.log (1 / p)) ^ 2 / p ≤ (J : ℝ) := Nat.le_ceil _
      calc Real.log (1 / p) = 1 * Real.log (1 / p) := (one_mul _).symm
        _ ≤ ((K_J : ℝ) * c_tr) * Real.log (1 / p) := by
            gcongr; exact (div_le_iff₀ hctr_pos).mp hKJ_ge
        _ = ((K_J : ℝ) * (Real.log (1 / p)) ^ 2 / p) * (c_tr * p / Real.log (1 / p)) := by
            field_simp [hp.ne', hlog_gt1.ne']
        _ ≤ (J : ℝ) * p_trial := mul_le_mul hJ_ge hp_trial_lb (by positivity) (by positivity)
    have hexp_log : Real.exp (-((J : ℝ) * p_trial)) ≤ p := by
      calc Real.exp (-((J : ℝ) * p_trial)) ≤ Real.exp (-Real.log (1 / p)) :=
            Real.exp_le_exp.mpr (by linarith only [hJp])
        _ = p := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    exact htr.trans (hexp_pow.trans hexp_log)
  have hBadR_le : (pollutedMeasure p q).real BadR ≤ p := by
    have hm_j : ∀ j ∈ Finset.range J, MeasurableSet
        {ξ : (ℤ × ℤ) → SiteState | LeftDiamondTrial ε δ p L_loc (X_fn j) ξ} := fun j _ ↦
      TauCeti.Probability.blockSigma_le _ (fun i _ ↦ measurable_pi_apply i) _
        (measurableSet_blockSigma_leftDiamondTrial hε hp hp_eps L_loc (X_fn j))
    have hm_amb : MeasurableSet BadL := by
      rw [show BadL = (⋃ j ∈ Finset.range J,
          {ξ : (ℤ × ℤ) → SiteState | LeftDiamondTrial ε δ p L_loc (X_fn j) ξ})ᶜ by
        ext ξ; simp [BadL]]
      exact (Finset.measurableSet_biUnion _ hm_j).compl
    have heqR : BadR = {ξ | (fun u ↦ ξ (equivNegFst u)) ∈ BadL} := by
      ext ξ; simp [BadR, BadL, negFstCfg_eq_comp]
    rw [heqR, pollutedMeasure_real_preimage_equiv p q equivNegFst hm_amb]
    exact hBadL_le
  -- Common bounds on `J`, `r = (1/p)^(1/16)`, and `log(1/p)`
  let r : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (1 / p))))
  have hr_ge1 : 1 ≤ r :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr
      (by rw [one_div]; exact (one_le_inv₀ hp).mpr (by linarith only [hp14])))))
  have hsqrt_le1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hp14])
  have hlog_le_r : Real.log (1 / p) ≤ 16 * r := real_log_inv_le_16_pow hp
  have hpr8 : p * r ^ 8 ≤ Real.sqrt p := real_sqrt16_inv_sq_mul_le hp
  have hp_r8_le : p * r ^ 8 ≤ 1 := (hpr8.trans hsqrt_le1)
  have hJ_ub : (J : ℝ) ≤ ((K_J : ℝ) + 1) * (Real.log (1 / p)) ^ 2 / p := by
    have h1 : (J : ℝ) < (K_J : ℝ) * (Real.log (1 / p)) ^ 2 / p + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (Real.log (1 / p)) ^ 2 / p := by
      have hlog_sq : 1 ≤ (Real.log (1 / p)) ^ 2 := one_le_pow₀ hlog_gt1.le
      exact (le_div_iff₀ hp).mpr (by linarith only [hlog_sq, hp14])
    have heq : ((K_J : ℝ) + 1) * (Real.log (1 / p)) ^ 2 / p =
        (K_J : ℝ) * (Real.log (1 / p)) ^ 2 / p + (Real.log (1 / p)) ^ 2 / p := by ring
    linarith only [h1, h2, heq]
  -- Tail contour bound
  have hTail_le (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
      (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail e j) ≤
        ((K_J : ℝ) + 1) * p := by
    have hpow4 : (1 / 4 : ℝ) ^ L_loc ≤ p ^ 10 := by
      have h14_eq : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hL_ge : 10 * Real.log (1 / p) ≤ (L_loc : ℝ) * Real.log 4 := by
        have hc : Real.log (1 / p) ≤ (⌈Real.log (1 / p)⌉₊ : ℝ) := Nat.le_ceil _
        have hL10 : 10 * Real.log (1 / p) ≤ (L_loc : ℝ) := by
          dsimp [L_loc]; push_cast; linarith only [hc]
        calc 10 * Real.log (1 / p) = (10 * Real.log (1 / p)) * 1 := (mul_one _).symm
          _ ≤ (L_loc : ℝ) * Real.log 4 :=
            mul_le_mul hL10 real_log_four_gt_one.le zero_le_one (by positivity)
      calc (1 / 4 : ℝ) ^ L_loc = Real.exp (-((L_loc : ℝ) * Real.log 4)) := by
            rw [h14_eq, ← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(10 * Real.log (1 / p))) := Real.exp_le_exp.mpr (by linarith only [hL_ge])
        _ = (Real.exp (-Real.log (1 / p))) ^ 10 := by rw [← Real.exp_nat_mul]; ring_nf
        _ = p ^ 10 := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hJ_p3 : (J : ℝ) ≤ ((K_J : ℝ) + 1) / p ^ 3 := by
      have hlog_inv : Real.log (1 / p) ≤ 1 / p := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / p by positivity)
        linarith only [h1]
      have hlog2 : (Real.log (1 / p)) ^ 2 ≤ (1 / p) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_inv 2
      calc (J : ℝ) ≤ ((K_J : ℝ) + 1) * (Real.log (1 / p)) ^ 2 / p := hJ_ub
        _ ≤ ((K_J : ℝ) + 1) * (1 / p) ^ 2 / p := by gcongr
        _ = ((K_J : ℝ) + 1) / p ^ 3 := by ring
    have hp7 : p ^ 7 ≤ p := by
      calc p ^ 7 = p * p ^ 6 := by ring
        _ ≤ p * 1 := by gcongr; exact pow_le_one₀ hp.le (by linarith only [hp14])
        _ = p := mul_one p
    calc (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail e j)
        ≤ ∑ j ∈ Finset.range J, (pollutedMeasure p q).real (BadTail e j) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, (1 / 4 : ℝ) ^ L_loc :=
          Finset.sum_le_sum fun j _ ↦ prob_isBadTailContour_le hε hp hp_eps hsafe_p _ e hL_loc_ge
      _ = (J : ℝ) * (1 / 4 : ℝ) ^ L_loc := by simp
      _ ≤ (((K_J : ℝ) + 1) / p ^ 3) * p ^ 10 :=
          mul_le_mul hJ_p3 hpow4 (by positivity) (by positivity)
      _ = ((K_J : ℝ) + 1) * p ^ 7 := by field_simp [hp.ne']
      _ ≤ ((K_J : ℝ) + 1) * p := by gcongr
  -- Init-strip bound
  have hStrip_le (e : (ℤ × ℤ) ≃ (ℤ × ℤ)) :
      (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip e j) ≤
        ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p := by
    let T := 4 * ⌈ε / (37 * p)⌉₊
    have hT_sqrt : 4 * ε / 37 / Real.sqrt p ≤ (T : ℝ) * Real.sqrt p := by
      have hceil : ε / (37 * p) ≤ (⌈ε / (37 * p)⌉₊ : ℝ) := Nat.le_ceil _
      have hT_ge : 4 * ε / (37 * p) ≤ (T : ℝ) := by
        dsimp [T]; push_cast
        calc 4 * ε / (37 * p) = 4 * (ε / (37 * p)) := by ring
          _ ≤ 4 * (⌈ε / (37 * p)⌉₊ : ℝ) := by gcongr
      calc 4 * ε / 37 / Real.sqrt p
          = (4 * ε / (37 * Real.sqrt p ^ 2)) * Real.sqrt p := by
            field_simp [(Real.sqrt_pos.mpr hp).ne']
        _ = (4 * ε / (37 * p)) * Real.sqrt p := by rw [Real.sq_sqrt hp.le]
        _ ≤ (T : ℝ) * Real.sqrt p := by gcongr
    have hexp_p3 : Real.exp (-((T : ℝ) * Real.sqrt p)) ≤ (111 / (2 * ε)) ^ 6 * p ^ 3 := by
      have hTpos : 0 < (T : ℝ) * Real.sqrt p := by positivity
      have hfrac : 6 / (4 * ε / 37 / Real.sqrt p) = (111 / (2 * ε)) * Real.sqrt p := by
        field_simp [hε.ne', (Real.sqrt_pos.mpr hp).ne']; ring
      calc Real.exp (-((T : ℝ) * Real.sqrt p))
          ≤ (6 / ((T : ℝ) * Real.sqrt p)) ^ 6 := real_exp_neg_le_pow6 hTpos
        _ ≤ (6 / (4 * ε / 37 / Real.sqrt p)) ^ 6 := by gcongr
        _ = ((111 / (2 * ε)) * Real.sqrt p) ^ 6 := by rw [hfrac]
        _ = (111 / (2 * ε)) ^ 6 * (Real.sqrt p) ^ 6 := mul_pow _ _ 6
        _ = (111 / (2 * ε)) ^ 6 * p ^ 3 := by
            rw [show (Real.sqrt p) ^ 6 = (Real.sqrt p ^ 2) ^ 3 by ring, Real.sq_sqrt hp.le]
    have hplog2 : p * (Real.log (1 / p)) ^ 2 ≤ 256 := by
      have hlog2 : (Real.log (1 / p)) ^ 2 ≤ 256 * r ^ 2 := by
        calc (Real.log (1 / p)) ^ 2 ≤ (16 * r) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le_r 2
          _ = 256 * r ^ 2 := by ring
      have hr2_r8 : r ^ 2 ≤ r ^ 8 := pow_le_pow_right₀ hr_ge1 (by omega)
      calc p * (Real.log (1 / p)) ^ 2 ≤ p * (256 * r ^ 2) := by gcongr
        _ = 256 * (p * r ^ 2) := by ring
        _ ≤ 256 * (p * r ^ 8) := by gcongr
        _ ≤ 256 * 1 := by gcongr
        _ = 256 := mul_one 256
    calc (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip e j)
        ≤ ∑ j ∈ Finset.range J, (pollutedMeasure p q).real (BadStrip e j) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, Real.exp (-((T : ℝ) * Real.sqrt p)) :=
          Finset.sum_le_sum fun j _ ↦
            prob_not_initStripGood_equiv_le hp (by linarith only [hp14]) hq0 hpq hM60 e (X_fn j)
      _ = (J : ℝ) * Real.exp (-((T : ℝ) * Real.sqrt p)) := by simp
      _ ≤ (((K_J : ℝ) + 1) * (Real.log (1 / p)) ^ 2 / p) * ((111 / (2 * ε)) ^ 6 * p ^ 3) :=
          mul_le_mul hJ_ub hexp_p3 (by positivity) (by positivity)
      _ = ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * (p * (Real.log (1 / p)) ^ 2) * p := by
          field_simp [hp.ne']
      _ ≤ ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p := by gcongr
  -- Bounding-box 6-occupied bound
  have hBadSix_le : (pollutedMeasure p q).real BadSix ≤ C_box * p := by
    have hM_ub : (M : ℝ) ≤ p⁻¹ * Real.log (1 / p) := by
      have hlog_inv_nn : 0 ≤ Real.log p⁻¹ := by simpa only [one_div] using hlog_nn
      have hfl : (M : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ := by
        dsimp [M]; rw [blockWidth_def]
        exact Nat.floor_le
          (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp.le)) hlog_inv_nn)
      rw [one_div]
      calc (M : ℝ) ≤ δ * p⁻¹ * Real.log p⁻¹ := hfl
        _ ≤ 1 * p⁻¹ * Real.log p⁻¹ := by gcongr; norm_num [δ]
        _ = p⁻¹ * Real.log p⁻¹ := by rw [one_mul]
    have hN_ub : (N : ℝ) ≤ 4 * ε * p⁻¹ := by
      have hm37 : ubOddM = 37 := ubOddM_def
      have hN_eq : (N : ℝ) = 74 * (⌈ε / (37 * p)⌉₊ : ℝ) := by
        dsimp only [N]; rw [blockHeight_def, hm37]; push_cast; ring
      have h6 : 1 ≤ ε / (37 * p) := by
        have h222 : 222 * p ≤ ε :=
          by linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 222)).mp hp_eps]
        rw [le_div_iff₀ (by positivity)]
        linarith only [h222, hp]
      have hc_lt : (⌈ε / (37 * p)⌉₊ : ℝ) ≤ 2 * (ε / (37 * p)) := by
        have hceil := Nat.ceil_lt_add_one (show 0 ≤ ε / (37 * p) by positivity)
        linarith only [hceil, h6]
      rw [hN_eq]
      calc 74 * (⌈ε / (37 * p)⌉₊ : ℝ) ≤ 74 * (2 * (ε / (37 * p))) := by gcongr
        _ = 4 * ε * p⁻¹ := by field_simp [hp.ne']; ring
    have hL_ub : (L_loc : ℝ) ≤ 20 * Real.log (1 / p) := by
      have hc := Nat.ceil_lt_add_one hlog_nn
      dsimp [L_loc]; push_cast; linarith only [hc, hlog_gt1]
    have hinv1 : 1 ≤ p⁻¹ := (one_le_inv₀ hp).mpr (by linarith only [hp14])
    have hlog1 : 1 ≤ Real.log (1 / p) := hlog_gt1.le
    have hlog3 : 1 ≤ (Real.log (1 / p)) ^ 3 := one_le_pow₀ hlog1
    have h1_pinv_log3 : (1 : ℝ) ≤ p⁻¹ * (Real.log (1 / p)) ^ 3 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ p⁻¹ * (Real.log (1 / p)) ^ 3 := mul_le_mul hinv1 hlog3 zero_le_one (by positivity)
    have h1_pinv2_log4 : (1 : ℝ) ≤ p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4 :=
          mul_le_mul (one_le_pow₀ hinv1) (one_le_pow₀ hlog1) zero_le_one (by positivity)
    have h1_pinv2_log3 : (1 : ℝ) ≤ p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3 := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3 :=
          mul_le_mul (one_le_pow₀ hinv1) hlog3 zero_le_one (by positivity)
    have hD_ub : (D : ℝ) ≤ C_D * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
      have hWtr_ub : 6 * (L_loc : ℝ) + 12 ≤ 132 * Real.log (1 / p) :=
        by linarith only [hL_ub, hlog_gt1]
      have h100 : (100 : ℝ) ≤ 100 * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
        calc (100 : ℝ) = 100 * 1 := (mul_one 100).symm
          _ ≤ 100 * (p⁻¹ * (Real.log (1 / p)) ^ 3) := by gcongr
          _ = 100 * p⁻¹ * (Real.log (1 / p)) ^ 3 := by ring
      have hJ_mul : (J : ℝ) * (6 * (L_loc : ℝ) + 12) ≤
          132 * ((K_J : ℝ) + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
        calc (J : ℝ) * (6 * (L_loc : ℝ) + 12)
            ≤ (((K_J : ℝ) + 1) * (Real.log (1 / p)) ^ 2 / p) * (132 * Real.log (1 / p)) :=
              mul_le_mul hJ_ub hWtr_ub (by positivity) (by positivity)
          _ = 132 * ((K_J : ℝ) + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
              rw [div_eq_mul_inv]; ring
      dsimp [D, C_D]; push_cast
      have hadd := add_le_add hJ_mul h100
      have heq : 132 * ((K_J : ℝ) + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3 +
          100 * p⁻¹ * (Real.log (1 / p)) ^ 3 =
          (132 * ((K_J : ℝ) + 1) + 100) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by ring
      linarith only [hadd, heq]
    have hW_ub : (W_box : ℝ) ≤ C_W * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4 := by
      have hD1 : (D : ℝ) + 1 ≤ (C_D + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
        calc (D : ℝ) + 1
            ≤ C_D * p⁻¹ * (Real.log (1 / p)) ^ 3 + 1 * (p⁻¹ * (Real.log (1 / p)) ^ 3) :=
              add_le_add hD_ub (by linarith only [h1_pinv_log3])
          _ = (C_D + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by ring
      dsimp [W_box, C_W]; push_cast
      calc 2 * (M : ℝ) * ((D : ℝ) + 1) + 19
          ≤ 2 * (p⁻¹ * Real.log (1 / p)) * ((C_D + 1) * p⁻¹ * (Real.log (1 / p)) ^ 3) +
              19 * (p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4) :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hM_ub zero_le_two) hD1
                (by positivity) (by positivity))
              (le_mul_of_one_le_right (by norm_num) h1_pinv2_log4)
        _ = (2 * (C_D + 1) + 19) * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4 := by ring
    have hH_ub : (H_box : ℝ) ≤ C_H * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3 := by
      have h4D10 : 4 * (D : ℝ) + 10 ≤ (4 * C_D + 10) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by
        calc 4 * (D : ℝ) + 10
            ≤ 4 * (C_D * p⁻¹ * (Real.log (1 / p)) ^ 3) +
                10 * (p⁻¹ * (Real.log (1 / p)) ^ 3) :=
              add_le_add (mul_le_mul_of_nonneg_left hD_ub (by norm_num))
                (le_mul_of_one_le_right (by norm_num) h1_pinv_log3)
          _ = (4 * C_D + 10) * p⁻¹ * (Real.log (1 / p)) ^ 3 := by ring
      dsimp [H_box, C_H]; push_cast
      calc 2 * (N : ℝ) * (4 * (D : ℝ) + 10) + 19
          ≤ 2 * (4 * ε * p⁻¹) * ((4 * C_D + 10) * p⁻¹ * (Real.log (1 / p)) ^ 3) +
              19 * (p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3) :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hN_ub zero_le_two) h4D10
                (by positivity) (by positivity))
              (le_mul_of_one_le_right (by norm_num) h1_pinv2_log3)
        _ = (8 * ε * (4 * C_D + 10) + 19) * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3 := by ring
    have hlog7_ub : p * (Real.log (1 / p)) ^ 7 ≤ 16 ^ 7 := by
      have hlog7 : (Real.log (1 / p)) ^ 7 ≤ (16 * r) ^ 7 :=
        pow_le_pow_left₀ hlog_nn hlog_le_r 7
      have hr7_r8 : r ^ 7 ≤ r ^ 8 := pow_le_pow_right₀ hr_ge1 (by omega)
      calc p * (Real.log (1 / p)) ^ 7 ≤ p * ((16 * r) ^ 7) := by gcongr
        _ = 16 ^ 7 * (p * r ^ 7) := by ring
        _ ≤ 16 ^ 7 * (p * r ^ 8) := by gcongr
        _ ≤ 16 ^ 7 * 1 := by gcongr
        _ = 16 ^ 7 := mul_one _
    calc (pollutedMeasure p q).real BadSix
        ≤ (W_box : ℝ) * (H_box : ℝ) * (361 ^ 6 : ℝ) * p ^ 6 :=
          prob_union_six_occupied_le hp.le hq0 hpq _ _ W_box H_box
      _ ≤ (C_W * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 4) *
            (C_H * p⁻¹ ^ 2 * (Real.log (1 / p)) ^ 3) * (361 ^ 6 : ℝ) * p ^ 6 := by gcongr
      _ = C_W * C_H * (361 ^ 6 : ℝ) * (p * (Real.log (1 / p)) ^ 7) * p := by
          field_simp [hp.ne']
      _ ≤ C_W * C_H * (361 ^ 6 : ℝ) * (16 ^ 7 : ℝ) * p := by gcongr
      _ = C_box * p := by dsimp [C_box]
  have hCenter_le : (pollutedMeasure p q).real BadCenter ≤ 289 * p :=
    prob_center_occupied_le hp.le hq0 hpq
  -- Combine all union bounds
  have hmono : originVertAugOccProb p q ≤
      (pollutedMeasure p q).real (BadL ∪ BadR ∪ E_tail ∪ E_strip ∪ BadSix ∪ BadCenter) := by
    rw [originVertAugOccProb_def]
    exact measureReal_mono hcov (measure_ne_top _ _)
  have hTail4 : (pollutedMeasure p q).real E_tail ≤ C_tail * p := by
    dsimp only [E_tail]
    calc (pollutedMeasure p q).real _
        ≤ (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail equivId j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail equivNegSnd j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail equivNegFst j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadTail equivNegFstNegSnd j) :=
          measureReal_union4_le _ _ _ _ _
      _ ≤ ((K_J : ℝ) + 1) * p + ((K_J : ℝ) + 1) * p +
            ((K_J : ℝ) + 1) * p + ((K_J : ℝ) + 1) * p :=
          add_le_add (add_le_add (add_le_add (hTail_le equivId) (hTail_le equivNegSnd))
            (hTail_le equivNegFst)) (hTail_le equivNegFstNegSnd)
      _ = C_tail * p := by dsimp [C_tail]; ring
  have hStrip4 : (pollutedMeasure p q).real E_strip ≤ C_strip * p := by
    dsimp only [E_strip]
    calc (pollutedMeasure p q).real _
        ≤ (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip equivId j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip equivNegSnd j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip equivNegFst j) +
            (pollutedMeasure p q).real (⋃ j ∈ Finset.range J, BadStrip equivNegFstNegSnd j) :=
          measureReal_union4_le _ _ _ _ _
      _ ≤ ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p +
            ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p +
            ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p +
            ((K_J : ℝ) + 1) * (111 / (2 * ε)) ^ 6 * 256 * p :=
          add_le_add (add_le_add (add_le_add (hStrip_le equivId) (hStrip_le equivNegSnd))
            (hStrip_le equivNegFst)) (hStrip_le equivNegFstNegSnd)
      _ = C_strip * p := by dsimp [C_strip]; ring
  calc originVertAugOccProb p q
      ≤ (pollutedMeasure p q).real (BadL ∪ BadR ∪ E_tail ∪ E_strip ∪ BadSix ∪ BadCenter) := hmono
    _ ≤ (pollutedMeasure p q).real BadL + (pollutedMeasure p q).real BadR +
          (pollutedMeasure p q).real E_tail + (pollutedMeasure p q).real E_strip +
          (pollutedMeasure p q).real BadSix + (pollutedMeasure p q).real BadCenter :=
        measureReal_union6_le _ _ _ _ _ _ _
    _ ≤ p + p + C_tail * p + C_strip * p + C_box * p + 289 * p :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hBadL_le hBadR_le)
          hTail4) hStrip4) hBadSix_le) hCenter_le
    _ = B * p := by dsimp [B]; ring

/-! ### Main Theorem 1.1 statements (`main.tex:250-257`, `514-518`) -/

/-- Uniform `(γ, q₀)` upper bound for the vertical-pair augmented dynamics (`main.tex:514-518`). -/
theorem originVertAugOccProb_le :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → ∃ q₀ > 0,
      ∀ {p q : ℝ}, 0 ≤ p → 0 < q → q ≤ q₀ → p + q ≤ 1 →
        C * p ^ 2 / Real.log (1 / p) ≤ q →
        originVertAugOccProb p q ≤ γ := by
  obtain ⟨C, p₁, B, hC4, hp₁, hB, hbound⟩ := originVertAugOccProb_le_linear_mul
  refine ⟨C, by linarith, fun {γ} hγ ↦ ?_⟩
  let p₂ : ℝ := min p₁ (γ / (B + 1))
  have hp₂ : 0 < p₂ := lt_min hp₁ (by positivity)
  refine ⟨4 * p₂ ^ 3, by positivity, fun {p q} hp0 hq0 hqq₀ hpq hqC ↦ ?_⟩
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [originVertAugOccProb_zero_left hq0.le (by linarith)]
    exact hγ.le
  · have h4p3 : 4 * p ^ 3 ≤ q := real_four_cube_le_of_regime hp_pos hq0 hpq hC4 hqC
    have hp3_le : p ^ 3 ≤ p₂ ^ 3 := by linarith
    have hp_le_p2 : p ≤ p₂ := le_of_pow_le_pow_left₀ (by decide) hp₂.le hp3_le
    have hp_le_p1 : p ≤ p₁ := hp_le_p2.trans (min_le_left _ _)
    have hp_le_γ : p ≤ γ / (B + 1) := hp_le_p2.trans (min_le_right _ _)
    have hBp : B * p ≤ γ := by
      have : p * (B + 1) ≤ γ := (le_div_iff₀ (by linarith)).mp hp_le_γ
      linarith
    exact (hbound hp_pos hp_le_p1 hpq hqC).trans hBp

/-- Uniform `(γ, q₀)` upper bound for `originOccProb` (`\label{thm:ub}`, `main.tex:250-257`). -/
theorem originOccProb_le :
    ∃ C > 0, ∀ {γ : ℝ}, 0 < γ → ∃ q₀ > 0,
      ∀ {p q : ℝ}, 0 ≤ p → 0 < q → q ≤ q₀ → p + q ≤ 1 →
        C * p ^ 2 / Real.log (1 / p) ≤ q →
        originOccProb p q ≤ γ := by
  obtain ⟨C, hC, h⟩ := originVertAugOccProb_le
  refine ⟨C, hC, fun {γ} hγ ↦ ?_⟩
  obtain ⟨q₀, hq₀, hbound⟩ := h hγ
  exact ⟨q₀, hq₀, fun hp0 hq0 hqq₀ hpq hqC ↦
    (originOccProb_le_vertAug _ _).trans (hbound hp0 hq0 hqq₀ hpq hqC)⟩

/-- **Remark (Vertical-pair augmented dynamics, `main.tex:514-518`)**: there exists a constant
$C > 0$ such that Theorem 1.1 holds for `originVertAugOccProb`. -/
theorem tendsto_originVertAugOccProb_zero :
    ∃ C > 0, ∀ {p : ℝ → ℝ},
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), 0 ≤ p q) →
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), p q + q ≤ 1) →
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), C * (p q) ^ 2 / Real.log (1 / p q) ≤ q) →
      Filter.Tendsto (fun q ↦ originVertAugOccProb (p q) q)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := originVertAugOccProb_le
  refine ⟨C, hC, fun {p} hp0 hpq hqC ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro γ hγ
  obtain ⟨q₀, hq₀, hq_bound⟩ := hbound (half_pos hγ)
  have hq_mem : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), 0 < q ∧ q ≤ q₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hq₀)] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  filter_upwards [hq_mem, hp0, hpq, hqC] with q ⟨hq_pos, hqq₀⟩ hp0_q hpq_q hqC_q
  have hle := hq_bound hp0_q hq_pos hqq₀ hpq_q hqC_q
  have hnn : 0 ≤ originVertAugOccProb (p q) q := by
    rw [originVertAugOccProb_def]; exact measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Theorem 1.1** (`main.tex:250-257`):
there exists a constant $C > 0$ such that for any function $p(q)$ with $0 \le p(q)$,
$p(q) + q \le 1$, and $q \ge C p(q)^2 / \log(1 / p(q))$ eventually as $q \to 0^+$, the origin
eventual occupation probability $\mathbb{P}_{p(q),q}((0,0)\text{ is eventually occupied})$
converges to $0$. -/
theorem tendsto_originOccProb_zero :
    ∃ C > 0, ∀ {p : ℝ → ℝ},
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), 0 ≤ p q) →
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), p q + q ≤ 1) →
      (∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), C * (p q) ^ 2 / Real.log (1 / p q) ≤ q) →
      Filter.Tendsto (fun q ↦ originOccProb (p q) q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC, htend⟩ := tendsto_originVertAugOccProb_zero
  refine ⟨C, hC, fun {p} hp0 hpq hqC ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htend hp0 hpq hqC)
    (fun q ↦ by rw [originOccProb_def]; exact measureReal_nonneg)
    (fun q ↦ originOccProb_le_vertAug (p q) q)

/-- Joint non-vacuity witness for Theorem 1.1: there exist $C > 0$ and parameters $0 < p$,
$0 < q$ satisfying $p + q \le 1$ and $C p^2 / \log(1 / p) \le q$ such that
$\mathbb{P}_{p,q}((0,0)\text{ is eventually occupied under augmented dynamics}) \le 1 / 100$. -/
theorem exists_upperBound_regime_witness :
    ∃ C > 0, ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q ≤ 1 ∧
      C * p ^ 2 / Real.log (1 / p) ≤ q ∧
      originVertAugOccProb p q ≤ 1 / 100 := by
  obtain ⟨C, p₁, B, hC4, hp₁, hB, hbound⟩ := originVertAugOccProb_le_linear_mul
  let p : ℝ := min p₁ (min (1 / (100 * (B + 1))) (1 / (2 * C + 4)))
  have hp : 0 < p := lt_min hp₁ (lt_min (by positivity) (by positivity))
  have hp_p1 : p ≤ p₁ := min_le_left _ _
  have hp_B : p ≤ 1 / (100 * (B + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hp_C : p ≤ 1 / (2 * C + 4) := (min_le_right _ _).trans (min_le_right _ _)
  have hp_14 : p ≤ 1 / 4 := hp_C.trans (by
    rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith)
  have h4p : (4 : ℝ) ≤ 1 / p := (le_div_iff₀ hp).mpr (by linarith)
  have hlog_gt1 : 1 < Real.log (1 / p) :=
    real_log_four_gt_one.trans_le (Real.log_le_log (by norm_num) h4p)
  let q : ℝ := C * p ^ 2 / Real.log (1 / p)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_le_Cp : q ≤ C * p := by
    dsimp [q]
    have h1 : C * p ^ 2 / Real.log (1 / p) ≤ C * p ^ 2 :=
      div_le_self (by positivity) hlog_gt1.le
    have h2 : C * p ^ 2 ≤ C * p := by
      have : p ^ 2 ≤ p := by nlinarith
      nlinarith
    exact h1.trans h2
  have hpq : p + q ≤ 1 := by
    have hp_C1 : p * (2 * C + 4) ≤ 1 := (le_div_iff₀ (by linarith)).mp hp_C
    nlinarith
  have hBp : B * p ≤ 1 / 100 := by
    have hp_B1 : p * (100 * (B + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hp_B
    nlinarith
  exact ⟨C, by linarith, p, q, hp, hq_pos, hpq, le_rfl, (hbound hp hp_p1 hpq le_rfl).trans hBp⟩

end Papers.arxiv_2503_15746
