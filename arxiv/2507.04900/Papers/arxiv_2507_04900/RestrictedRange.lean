module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emrah Korkmaz and Hayrullah Ayık,
   "Combinatorial results for zero-divisors regarding right zero elements of order-preserving
   transformations", arXiv:2507.04900, https://arxiv.org/abs/2507.04900. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04900.IntervalOrderPreserving

import Mathlib.Data.Finset.Card
import Papers.arxiv_2507_04900.RestrictedRangeHelpers

/-!
# Ranks of Restricted-Range Semigroups $\mathcal{O}_n(Y)$ and $\mathsf{L}_1, \mathsf{L}_n$

Upper-bound generating set construction and exact rank formula
$\mathrm{rank}(\mathcal{O}_n(Y)) = \binom{n - 1}{\lvert Y \rvert - 1} + \lvert Y^\sharp \rvert$
for $1 < \lvert Y \rvert < n$, together with the exact ranks $2n - 3$ and minimal generating sets
$D_{n-1}(\mathsf{L}_1) \cup E^+$ and $D_{n-1}(\mathsf{L}_n) \cup E^-$ of $\mathsf{L}_1$ and
$\mathsf{L}_n$ for $n \ge 3$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.04900».semigroupRank_restrictedRangeSubsemigroup`
- `Papers.«arxiv-2507.04900».semigroupRank_leftZeroDivisorSubsemigroup_first`,
  `Papers.«arxiv-2507.04900».semigroupRank_leftZeroDivisorSubsemigroup_last`
- `Papers.«arxiv-2507.04900».leftZeroDivisorFirstGenSet`,
  `Papers.«arxiv-2507.04900».leftZeroDivisorLastGenSet`,
  `Papers.«arxiv-2507.04900».isMinimalGeneratingSet_leftZeroDivisorFirstGenSet`,
  `Papers.«arxiv-2507.04900».isMinimalGeneratingSet_leftZeroDivisorLastGenSet`

## Source correspondence

- Section 3, Theorem 5 (`\label{t5}`, lines 259–263):
  `semigroupRank_restrictedRangeSubsemigroup`.
- Section 3, Corollary 6 (`\label{c6}`, line 270) and line 280:
  `semigroupRank_leftZeroDivisorSubsemigroup_first`,
  `semigroupRank_leftZeroDivisorSubsemigroup_last`,
  `leftZeroDivisorFirstGenSet`, `leftZeroDivisorLastGenSet`,
  `isMinimalGeneratingSet_leftZeroDivisorFirstGenSet`,
  `isMinimalGeneratingSet_leftZeroDivisorLastGenSet`.
-/

@[expose] public section

namespace Papers.arxiv_2507_04900

private lemma nat_sub_eq_of_add_eq_pred {a l1 r0 r n : ℕ}
    (h1 : a + (r - 1 - l1) = n) (h2 : l1 = r0 + 1) :
    a = n - (r - 2 - r0) := by omega

private lemma isGeneratingSet_restrictedRange_upper {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) (hrn : Y.ncard < n) :
    ∃ A : Set (restrictedRangeSubsemigroup Y),
      IsGeneratingSet A ∧ A.ncard = (n - 1).choose (Y.ncard - 1) + (captiveSet Y).ncard := by
  classical
  let r := Y.ncard
  let eY : Fin r ≃o Y := Fintype.orderIsoFinOfCardEq Y
    (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let S₀ : Finset (Fin r) := Finset.univ.filter fun s ↦ (eY s).1.1 = s.1 + 1
  let S₁ : Finset (Fin r) := Finset.univ.filter fun s ↦ (eY s).1.1 + (r - 1 - s.1) = n
  let R₀ : Fin r := if h0 : (eY ⟨0, by omega⟩).1.1 = 1 then
      S₀.max' ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    else ⟨0, by omega⟩
  let L₁ : Fin r := if hn : (eY ⟨r - 1, by omega⟩).1.1 = n then
      S₁.min' ⟨⟨r - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp; rw [hn]; omega⟩⟩
    else ⟨r - 1, by omega⟩
  let blkLeft : Fin r → Fin r := fun t ↦
    ((Finset.univ : Finset (Fin r)).filter fun s ↦
      s.1 ≤ t.1 ∧ (eY t).1.1 - (eY s).1.1 = t.1 - s.1).min'
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩⟩
  let srcIdx : Fin r → Fin r := fun t ↦
    if (eY ⟨0, by omega⟩).1.1 = 1 ∧ t.1 ≤ R₀.1 then
      if hR : R₀.1 + 1 < r then ⟨R₀.1 + 1, hR⟩ else ⟨r - 1, by omega⟩
    else if (eY ⟨r - 1, by omega⟩).1.1 = n ∧ L₁.1 ≤ t.1 then
      if 0 < L₁.1 then ⟨L₁.1 - 1, by have := L₁.2; omega⟩ else ⟨0, by omega⟩
    else blkLeft t
  let buildCap : Fin r → restrictedRangeSubsemigroup Y := fun t ↦
    extUpRestricted (by omega) eY
      (fun q ↦ ⟨shiftBetween (srcIdx t).1 t.1 q.1, shiftBetween_lt (srcIdx t).2 t.2 q.2⟩)
      (fun _ _ hq ↦ Fin.le_def.mpr (shiftBetween_mono (srcIdx t).1 t.1 hq))
  let pickCap : captiveSet Y → restrictedRangeSubsemigroup Y := fun y ↦
    buildCap (eY.symm ⟨y.1, (mem_captiveSet_iff.mp y.2).1⟩)
  have hR₀_eq : (eY ⟨0, by omega⟩).1.1 = 1 → ∀ s : Fin r, s.1 ≤ R₀.1 → (eY s).1.1 = s.1 + 1 := by
    intro h0 s hs
    have hR₀_mem : R₀ ∈ S₀ := by
      dsimp only [R₀]; rw [dite_eq_left h0]
      exact Finset.max'_mem S₀ _
    have hR₀_val : (eY R₀).1.1 = R₀.1 + 1 := (Finset.mem_filter.mp hR₀_mem).2
    have h1 := orderIso_sub_le eY (show (⟨0, by omega⟩ : Fin r).1 ≤ s.1 by dsimp; omega)
    have h2 := orderIso_sub_le eY hs
    have h3 : (eY ⟨0, by omega⟩).1.1 ≤ (eY s).1.1 :=
      eY.monotone (Fin.le_def.mpr (by dsimp; omega))
    have h4 : (eY s).1.1 ≤ (eY R₀).1.1 := eY.monotone (Fin.le_def.mpr hs)
    dsimp at h1; omega
  have hR₀_rf : ∀ h0 : (eY ⟨0, by omega⟩).1.1 = 1,
      (eY R₀).1.1 < n ∧
      chainElem ((eY R₀).1.1 + 1) (by omega) (by
        have := hR₀_eq h0 R₀ le_rfl; have := R₀.2; omega) ∉ Y := by
    intro h0
    have hval := hR₀_eq h0 R₀ le_rfl
    have hlt : (eY R₀).1.1 < n := by have := R₀.2; omega
    refine ⟨hlt, fun hmem ↦ ?_⟩
    let q := eY.symm ⟨chainElem ((eY R₀).1.1 + 1) (by omega) (by omega), hmem⟩
    have hq_val : (eY q).1.1 = (eY R₀).1.1 + 1 :=
      congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
    have hgt : R₀.1 < q.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY R₀).1.1 < (eY q).1.1; omega))
    have hsub := orderIso_sub_le eY (le_of_lt hgt)
    have hq_eq : q.1 = R₀.1 + 1 := by omega
    have hq_S₀ : q ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hle_max : q ≤ R₀ := by
      dsimp only [R₀]; rw [dite_eq_left h0]; exact Finset.le_max' S₀ q hq_S₀
    change q.1 ≤ R₀.1 at hle_max; omega
  have hR₀p_lf : ∀ (h0 : (eY ⟨0, by omega⟩).1.1 = 1) (hR : R₀.1 + 1 < r),
      1 < (eY ⟨R₀.1 + 1, hR⟩).1.1 ∧
      chainElem ((eY ⟨R₀.1 + 1, hR⟩).1.1 - 1) (by
        have hlt := eY.strictMono (Fin.lt_def.mpr (show R₀.1 < (⟨R₀.1 + 1, hR⟩ : Fin r).1 by
          dsimp; omega))
        have := (eY R₀).1.2.1; change (eY R₀).1.1 < (eY ⟨R₀.1 + 1, hR⟩).1.1 at hlt; omega)
        (by have := (eY ⟨R₀.1 + 1, hR⟩).1.2.2; omega) ∉ Y := by
    intro h0 hR
    have hval := hR₀_eq h0 R₀ le_rfl
    have hnot_S₀ : (⟨R₀.1 + 1, hR⟩ : Fin r) ∉ S₀ := fun hm ↦ by
      have hle : (⟨R₀.1 + 1, hR⟩ : Fin r) ≤ S₀.max'
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩ :=
        Finset.le_max' S₀ _ hm
      have hR_eq : R₀ = S₀.max'
          ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩ :=
        dite_eq_left h0
      rw [← hR_eq] at hle
      change R₀.1 + 1 ≤ R₀.1 at hle; omega
    have hne_p : (eY ⟨R₀.1 + 1, hR⟩).1.1 ≠ R₀.1 + 2 := fun heq ↦
      hnot_S₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    have hgt_p : (eY R₀).1.1 < (eY ⟨R₀.1 + 1, hR⟩).1.1 :=
      eY.strictMono (Fin.lt_def.mpr (show R₀.1 < (⟨R₀.1 + 1, hR⟩ : Fin r).1 by dsimp; omega))
    refine ⟨by omega, fun hmem ↦ ?_⟩
    let q := eY.symm ⟨_, hmem⟩
    have hq_val : (eY q).1.1 = (eY ⟨R₀.1 + 1, hR⟩).1.1 - 1 :=
      congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
    have hlt1 : q.1 < R₀.1 + 1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY q).1.1 < (eY ⟨R₀.1 + 1, hR⟩).1.1; omega))
    have hgt1 : R₀.1 < q.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY R₀).1.1 < (eY q).1.1; omega))
    omega
  have hL₁_eq : (eY ⟨r - 1, by omega⟩).1.1 = n →
      ∀ s : Fin r, L₁.1 ≤ s.1 → (eY s).1.1 + (r - 1 - s.1) = n := by
    intro hn s hs
    have hL₁_mem : L₁ ∈ S₁ := by
      dsimp only [L₁]; rw [dite_eq_left hn]; exact Finset.min'_mem S₁ _
    have hL₁_val : (eY L₁).1.1 + (r - 1 - L₁.1) = n := (Finset.mem_filter.mp hL₁_mem).2
    have h1 := orderIso_sub_le eY hs
    have h2 := orderIso_sub_le eY (show s.1 ≤ (⟨r - 1, by omega⟩ : Fin r).1 by
      have := s.2; dsimp; omega)
    have h3 : (eY L₁).1.1 ≤ (eY s).1.1 := eY.monotone (Fin.le_def.mpr hs)
    have h4 : (eY s).1.1 ≤ (eY ⟨r - 1, by omega⟩).1.1 :=
      eY.monotone (Fin.le_def.mpr (by have := s.2; dsimp; omega))
    dsimp at h2; omega
  have hL₁_lf : ∀ hn : (eY ⟨r - 1, by omega⟩).1.1 = n,
      1 < (eY L₁).1.1 ∧
      chainElem ((eY L₁).1.1 - 1) (by
        have := hL₁_eq hn L₁ le_rfl; have := L₁.2; omega)
        (by have := (eY L₁).1.2.2; omega) ∉ Y := by
    intro hn
    have hval := hL₁_eq hn L₁ le_rfl
    have hgt : 1 < (eY L₁).1.1 := by have := L₁.2; omega
    refine ⟨hgt, fun hmem ↦ ?_⟩
    let q := eY.symm ⟨_, hmem⟩
    have hq_val : (eY q).1.1 = (eY L₁).1.1 - 1 :=
      congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
    have hlt : q.1 < L₁.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY q).1.1 < (eY L₁).1.1; omega))
    have hsub := orderIso_sub_le eY (le_of_lt hlt)
    have hq_S₁ : q ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hmin : L₁ ≤ q := by
      dsimp only [L₁]; rw [dite_eq_left hn]; exact Finset.min'_le S₁ q hq_S₁
    change L₁.1 ≤ q.1 at hmin; omega
  have hL₁m_rf : ∀ (hn : (eY ⟨r - 1, by omega⟩).1.1 = n) (hL : 0 < L₁.1),
      (eY ⟨L₁.1 - 1, by have := L₁.2; omega⟩).1.1 < n ∧
      chainElem ((eY ⟨L₁.1 - 1, by have := L₁.2; omega⟩).1.1 + 1) (by omega) (by
        have hlt := eY.strictMono (Fin.lt_def.mpr
          (show (⟨L₁.1 - 1, by have := L₁.2; omega⟩ : Fin r).1 < L₁.1 by dsimp; omega))
        have := (eY L₁).1.2.2
        change (eY ⟨L₁.1 - 1, _⟩).1.1 < (eY L₁).1.1 at hlt; omega) ∉ Y := by
    intro hn hL
    have hval := hL₁_eq hn L₁ le_rfl
    let lm : Fin r := ⟨L₁.1 - 1, by have := L₁.2; omega⟩
    have hnot_S₁ : lm ∉ S₁ := fun hm ↦ by
      have hle : L₁ ≤ lm := by
        have hL_eq : L₁ = S₁.min' ⟨⟨r - 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; rw [hn]; omega⟩⟩ :=
          dite_eq_left hn
        rw [hL_eq]; exact Finset.min'_le S₁ _ hm
      change L₁.1 ≤ L₁.1 - 1 at hle; omega
    have hlt_m : (eY lm).1.1 < (eY L₁).1.1 :=
      eY.strictMono (Fin.lt_def.mpr (show lm.1 < L₁.1 by dsimp [lm]; omega))
    have hne_m : (eY lm).1.1 + (r - 1 - (L₁.1 - 1)) ≠ n := fun heq ↦
      hnot_S₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    refine ⟨by dsimp only [lm] at hlt_m
               exact Nat.lt_of_lt_of_le hlt_m (eY L₁).1.2.2,
      fun hmem ↦ ?_⟩
    let q := eY.symm ⟨_, hmem⟩
    have hq_val : (eY q).1.1 = (eY lm).1.1 + 1 :=
      congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
    have hgt1 : lm.1 < q.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY lm).1.1 < (eY q).1.1; omega))
    have hlt1 : q.1 < L₁.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY q).1.1 < (eY L₁).1.1; omega))
    dsimp only [lm] at hgt1; omega
  have hR₀_lt_L₁ : (eY ⟨0, by omega⟩).1.1 = 1 → (eY ⟨r - 1, by omega⟩).1.1 = n →
      R₀.1 < L₁.1 := fun h0 hn ↦ by
    by_contra! hle
    have h1 := hR₀_eq h0 L₁ hle
    have h2 := hL₁_eq hn L₁ le_rfl
    have := L₁.2; omega
  have hblk_prop : ∀ t : Fin r,
      (blkLeft t).1 ≤ t.1 ∧ (eY t).1.1 - (eY (blkLeft t)).1.1 = t.1 - (blkLeft t).1 := by
    intro t
    have hm := Finset.min'_mem
      ((Finset.univ : Finset (Fin r)).filter fun s ↦
        s.1 ≤ t.1 ∧ (eY t).1.1 - (eY s).1.1 = t.1 - s.1)
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by omega⟩⟩
    exact (Finset.mem_filter.mp hm).2
  have hblk_lf : ∀ (t : Fin r) (_ : 1 < (eY (blkLeft t)).1.1),
      chainElem ((eY (blkLeft t)).1.1 - 1) (by
        have := (eY (blkLeft t)).1.2.1; omega)
        (by have := (eY (blkLeft t)).1.2.2; omega) ∉ Y := by
    intro t hgt hmem
    let q := eY.symm ⟨_, hmem⟩
    have hq_val : (eY q).1.1 = (eY (blkLeft t)).1.1 - 1 :=
      congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
    have hlt : q.1 < (blkLeft t).1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
      change (eY q).1.1 < (eY (blkLeft t)).1.1; omega))
    have hsub := orderIso_sub_le eY (le_of_lt hlt)
    have hbp := hblk_prop t
    have hle_bt : (eY (blkLeft t)).1.1 ≤ (eY t).1.1 := eY.monotone (Fin.le_def.mpr hbp.1)
    have hq_in : q ∈ (Finset.univ : Finset (Fin r)).filter (fun s ↦
        s.1 ≤ t.1 ∧ (eY t).1.1 - (eY s).1.1 = t.1 - s.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hmin : blkLeft t ≤ q := Finset.min'_le _ q hq_in
    change (blkLeft t).1 ≤ q.1 at hmin; omega
  have hsrc_ne : ∀ t : Fin r, (eY t).1 ∈ captiveSet Y → (srcIdx t).1 ≠ t.1 := by
    intro t ht
    dsimp only [srcIdx]
    by_cases hc1 : (eY ⟨0, by omega⟩).1.1 = 1 ∧ t.1 ≤ R₀.1
    · rw [ite_eq_left hc1]
      by_cases hR : R₀.1 + 1 < r
      · rw [dite_eq_left hR]; dsimp; omega
      · rw [dite_eq_right hR]; dsimp
        have hR_eq : R₀.1 = r - 1 := by have := R₀.2; omega
        intro hteq
        have htR : t = R₀ := Fin.ext (by omega)
        subst htR
        have hval := hR₀_eq hc1.1 R₀ le_rfl
        have hrf := hR₀_rf hc1.1
        rcases (mem_captiveSet_iff.mp ht).2 with hy1 | hyn | ⟨_, _, _, _, yp, hypY, _, hpy⟩
        · omega
        · omega
        · have hyp_eq : yp = chainElem ((eY R₀).1.1 + 1) (by omega) (by omega) := Subtype.ext hpy
          exact hrf.2 (hyp_eq ▸ hypY)
    · rw [ite_eq_right hc1]
      by_cases hc2 : (eY ⟨r - 1, by omega⟩).1.1 = n ∧ L₁.1 ≤ t.1
      · rw [ite_eq_left hc2]
        by_cases hL : 0 < L₁.1
        · rw [ite_eq_left hL]; dsimp; omega
        · rw [ite_eq_right hL]; dsimp
          have hL_eq : L₁.1 = 0 := by omega
          intro hteq
          have htL : t = L₁ := Fin.ext (by omega)
          subst htL
          have hlf := hL₁_lf hc2.1
          rcases (mem_captiveSet_iff.mp ht).2 with hy1 | hyn | ⟨_, _, ym, hymY, _, _, hmy, _⟩
          · omega
          · have hval := hL₁_eq hc2.1 L₁ le_rfl; omega
          · have hym_eq : ym = chainElem ((eY L₁).1.1 - 1) (by omega) (by omega) :=
              Subtype.ext (by
                rw [coe_chainElem]; have := (eY L₁).1.2.1; have := hlf.1; have := ym.2.1; omega)
            exact hlf.2 (hym_eq ▸ hymY)
      · rw [ite_eq_right hc2]
        rcases (mem_captiveSet_iff.mp ht).2 with hy1 | hyn | ⟨_, _, ym, hymY, _, _, hmy, _⟩
        · have ht0 : t.1 = 0 := by
            by_contra hpos
            have hlt := eY.strictMono (Fin.lt_def.mpr (show (⟨0, by omega⟩ : Fin r).1 < t.1 by
              dsimp; omega))
            have := (eY ⟨0, by omega⟩).1.2.1; change (eY ⟨0, _⟩).1.1 < (eY t).1.1 at hlt; omega
          exact False.elim (hc1 ⟨by rw [show (⟨0, by omega⟩ : Fin r) = t from Fin.ext ht0.symm,
            hy1], by omega⟩)
        · have htr : t.1 = r - 1 := by
            by_contra hlt; have := t.2
            have h1 := eY.strictMono (Fin.lt_def.mpr (show t.1 < (⟨r - 1, by omega⟩ : Fin r).1 by
              dsimp; omega))
            have := (eY ⟨r - 1, by omega⟩).1.2.2; change (eY t).1.1 < _ at h1; omega
          exact False.elim (hc2 ⟨by rw [show (⟨r - 1, by omega⟩ : Fin r) = t from
            Fin.ext htr.symm, hyn], by have := L₁.2; omega⟩)
        · let q := eY.symm ⟨ym, hymY⟩
          have hq_val : (eY q).1 = ym := congrArg Subtype.val (eY.apply_symm_apply _)
          have hqt : q.1 < t.1 := eY.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by
            change (eY q).1.1 < (eY t).1.1; rw [hq_val]; omega))
          have hsub := orderIso_sub_le eY (le_of_lt hqt)
          have hle_qt : (eY q).1.1 ≤ (eY t).1.1 := eY.monotone (Fin.le_def.mpr (le_of_lt hqt))
          have hq_in : q ∈ (Finset.univ : Finset (Fin r)).filter (fun s ↦
              s.1 ≤ t.1 ∧ (eY t).1.1 - (eY s).1.1 = t.1 - s.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hqt, by
              have hqt_v : (eY q).1.1 ≤ (eY t).1.1 := hle_qt
              have hq1 : (eY q).1.1 = ym.1 := congrArg Subtype.val hq_val
              omega⟩
          have hmin : (blkLeft t).1 ≤ q.1 := Finset.min'_le _ q hq_in
          omega
  have hbuild_im : ∀ t : Fin r, (eY t).1 ∈ captiveSet Y →
      imSet (buildCap t).1 = Y \ {(eY t).1} := fun t ht ↦ by
    have hne := hsrc_ne t ht
    have h1 := image_sdiff_of_shiftBetween eY hne (σ := buildCap t)
      (extUpRestricted_apply_eY (by omega) eY _ _)
    refine Set.Subset.antisymm ?_ (h1 ▸ Set.image_subset_range _ _)
    have hsub : imSet (extUpRestricted (by omega) eY
        (fun q ↦ ⟨shiftBetween (srcIdx t).1 t.1 q.1, shiftBetween_lt (srcIdx t).2 t.2 q.2⟩)
        (fun _ _ hq ↦ Fin.le_def.mpr (shiftBetween_mono (srcIdx t).1 t.1 hq))).1 =
        Set.range (fun q : Fin r ↦
          (eY ⟨shiftBetween (srcIdx t).1 t.1 q.1, shiftBetween_lt (srcIdx t).2 t.2 q.2⟩).1) :=
      imSet_extUpRestricted (by omega) eY _ _
    change imSet (extUpRestricted (by omega) eY
        (fun q ↦ ⟨shiftBetween (srcIdx t).1 t.1 q.1, shiftBetween_lt (srcIdx t).2 t.2 q.2⟩)
        (fun _ _ hq ↦ Fin.le_def.mpr (shiftBetween_mono (srcIdx t).1 t.1 hq))).1 ⊆ Y \ {(eY t).1}
    rw [hsub]
    rintro _ ⟨q, rfl⟩
    refine ⟨(eY _).2, fun heq ↦ ?_⟩
    have hfin : shiftBetween (srcIdx t).1 t.1 q.1 = t.1 :=
      congrArg Fin.val (eY.injective (Subtype.ext (Set.mem_singleton_iff.mp heq)))
    rw [shiftBetween_def] at hfin; split_ifs at hfin <;> omega
  have hpick_im : ∀ y : captiveSet Y, imSet (pickCap y).1 = Y \ {y.1} := fun y ↦ by
    let t := eY.symm ⟨y.1, (mem_captiveSet_iff.mp y.2).1⟩
    have ht_val : (eY t).1 = y.1 := congrArg Subtype.val (eY.apply_symm_apply _)
    simpa only [pickCap, t, ht_val] using hbuild_im t (ht_val.symm ▸ y.2)
  have hpick_inj : Function.Injective pickCap := fun y₁ y₂ heq ↦ by
    have h1 := hpick_im y₁; have h2 := hpick_im y₂; rw [heq] at h1
    have h_eq := h1.symm.trans h2
    refine Subtype.ext ?_; by_contra hne
    have hmem : y₁.1 ∈ Y \ {y₂.1} := ⟨(mem_captiveSet_iff.mp y₁.2).1, hne⟩
    rw [← h_eq] at hmem; exact hmem.2 rfl
  let H : Set (restrictedRangeSubsemigroup Y) := topRestrictedSet Y ∪ Set.range pickCap
  have hdisj : Disjoint (topRestrictedSet Y) (Set.range pickCap) :=
    Set.disjoint_left.mpr fun α hα ⟨y, hy⟩ ↦ by
      have hc1 : (imSet α.1).ncard = r := congrArg Set.ncard hα
      have hc2 : (imSet α.1).ncard = r - 1 := by
        rw [← hy, hpick_im y,
          Set.ncard_sdiff (Set.singleton_subset_iff.mpr (mem_captiveSet_iff.mp y.2).1),
          Set.ncard_singleton]
      omega
  have hH_card : H.ncard = (n - 1).choose (r - 1) + (captiveSet Y).ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_topRestrictedSet (by omega) (by omega), Set.ncard_range_of_injective hpick_inj,
      Nat.card_coe_set_eq]
  refine ⟨H, ?_, hH_card⟩
  have hstep_rf : ∀ {a g : Fin r}, a.1 < g.1 → (hg_lt : (eY g).1.1 < n) →
      chainElem ((eY g).1.1 + 1) (by omega) (by omega) ∉ Y →
      StepRestricted eY H a g := fun {a g} hag hg_lt hg_not ↦ by
    obtain ⟨τ, hτ_top, hτ_Y⟩ := rightFree_top_exists hr1 eY hag hg_lt hg_not
    exact ⟨τ, Subsemigroup.subset_closure (Or.inl hτ_top),
      image_sdiff_of_shiftBetween eY (by omega) hτ_Y⟩
  have hstep_lf : ∀ {h a : Fin r}, h.1 < a.1 → (hh_gt : 1 < (eY h).1.1) →
      chainElem ((eY h).1.1 - 1) (by omega) (by have := (eY h).1.2.2; omega) ∉ Y →
      StepRestricted eY H a h := fun {h a} hha hh_gt hh_not ↦ by
    obtain ⟨τ, hτ_top, hτ_Y⟩ := leftFree_top_exists hr1 eY hha hh_gt hh_not
    exact ⟨τ, Subsemigroup.subset_closure (Or.inl hτ_top),
      image_sdiff_of_shiftBetween eY (by omega) hτ_Y⟩
  have hstep_cap : ∀ (t : Fin r) (ht : (eY t).1 ∈ captiveSet Y),
      StepRestricted eY H (srcIdx t) t := fun t ht ↦ by
    have hmem_H : buildCap t ∈ H := Or.inr ⟨⟨(eY t).1, ht⟩, by
      dsimp only [pickCap]; simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]⟩
    exact ⟨buildCap t, Subsemigroup.subset_closure hmem_H,
      image_sdiff_of_shiftBetween eY (hsrc_ne t ht) (extUpRestricted_apply_eY (by omega) eY _ _)⟩
  let z0 : Fin r := ⟨0, by omega⟩
  let zr : Fin r := ⟨r - 1, by omega⟩
  have hpath_rf : ∀ {g : Fin r}, (hg_lt : (eY g).1.1 < n) →
      chainElem ((eY g).1.1 + 1) (by omega) (by omega) ∉ Y →
      Relation.ReflTransGen (StepRestricted eY H) z0 g := fun {g} hg_lt hg_not ↦ by
    rcases Nat.eq_zero_or_pos g.1 with hg0 | hgpos
    · rw [show g = z0 from Fin.ext hg0]
    · exact Relation.ReflTransGen.single (hstep_rf hgpos hg_lt hg_not)
  have hpath_lf : ∀ {h : Fin r}, (hh_gt : 1 < (eY h).1.1) →
      chainElem ((eY h).1.1 - 1) (by omega) (by have := (eY h).1.2.2; omega) ∉ Y →
      Relation.ReflTransGen (StepRestricted eY H) zr h := fun {h} hh_gt hh_not ↦ by
    rcases eq_or_lt_of_le (show h.1 ≤ r - 1 by have := h.2; omega) with hhr | hhlt
    · rw [show h = zr from Fin.ext hhr]
    · exact Relation.ReflTransGen.single (hstep_lf hhlt hh_gt hh_not)
  have h0_to_r : Relation.ReflTransGen (StepRestricted eY H) z0 zr := by
    by_cases hn_eq : (eY zr).1.1 = n
    · have hzr_cap : (eY zr).1 ∈ captiveSet Y :=
        mem_captiveSet_iff.mpr ⟨(eY zr).2, Or.inr (Or.inl hn_eq)⟩
      have hsrc_zr : srcIdx zr = if 0 < L₁.1 then ⟨L₁.1 - 1, by have := L₁.2; omega⟩ else z0 := by
        dsimp only [srcIdx]
        have hnot1 : ¬ ((eY z0).1.1 = 1 ∧ zr.1 ≤ R₀.1) := fun ⟨h0, hle⟩ ↦ by
          have := hR₀_lt_L₁ h0 hn_eq; have := L₁.2; dsimp [zr] at hle; omega
        rw [ite_eq_right hnot1, ite_eq_left ⟨hn_eq, by have := L₁.2; dsimp [zr]; omega⟩]
      have hcap_zr := hstep_cap zr hzr_cap; rw [hsrc_zr] at hcap_zr
      by_cases hL : 0 < L₁.1
      · rw [ite_eq_left hL] at hcap_zr
        have hrf := hL₁m_rf hn_eq hL
        exact (hpath_rf hrf.1 hrf.2).tail hcap_zr
      · rw [ite_eq_right hL] at hcap_zr
        exact Relation.ReflTransGen.single hcap_zr
    · have hlt : (eY zr).1.1 < n := by have := (eY zr).1.2.2; omega
      have hnot : chainElem ((eY zr).1.1 + 1) (by omega) (by omega) ∉ Y := fun hm ↦ by
        let q := eY.symm ⟨_, hm⟩
        have hq_val : (eY q).1.1 = (eY zr).1.1 + 1 :=
          congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
        have := eY.monotone (Fin.le_def.mpr (show q.1 ≤ zr.1 by have := q.2; dsimp [zr]; omega))
        change (eY q).1.1 ≤ (eY zr).1.1 at this; omega
      exact hpath_rf hlt hnot
  have hr_to_0 : Relation.ReflTransGen (StepRestricted eY H) zr z0 := by
    by_cases h0_eq : (eY z0).1.1 = 1
    · have hz0_cap : (eY z0).1 ∈ captiveSet Y :=
        mem_captiveSet_iff.mpr ⟨(eY z0).2, Or.inl h0_eq⟩
      have hsrc_z0 : srcIdx z0 = if hR : R₀.1 + 1 < r then ⟨R₀.1 + 1, hR⟩ else zr := by
        dsimp only [srcIdx]
        rw [ite_eq_left ⟨h0_eq, Nat.zero_le _⟩]
      have hcap_z0 := hstep_cap z0 hz0_cap; rw [hsrc_z0] at hcap_z0
      by_cases hR : R₀.1 + 1 < r
      · rw [dite_eq_left hR] at hcap_z0
        have hlf := hR₀p_lf h0_eq hR
        exact (hpath_lf hlf.1 hlf.2).tail hcap_z0
      · rw [dite_eq_right hR] at hcap_z0
        exact Relation.ReflTransGen.single hcap_z0
    · have hgt : 1 < (eY z0).1.1 := by have := (eY z0).1.2.1; omega
      have hnot : chainElem ((eY z0).1.1 - 1) (by omega)
          (by have := (eY z0).1.2.2; omega) ∉ Y := fun hm ↦ by
        let q := eY.symm ⟨_, hm⟩
        have hq_val : (eY q).1.1 = (eY z0).1.1 - 1 :=
          congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
        have := eY.monotone (Fin.le_def.mpr (show z0.1 ≤ q.1 by dsimp [z0]; exact Nat.zero_le q.1))
        change (eY z0).1.1 ≤ (eY q).1.1 at this; omega
      exact hpath_lf hgt hnot
  have h0_to_all : ∀ b : Fin r, Relation.ReflTransGen (StepRestricted eY H) z0 b := fun b ↦ by
    by_cases hb_cap : (eY b).1 ∈ captiveSet Y
    · have hcap_b := hstep_cap b hb_cap
      have h0_to_src : Relation.ReflTransGen (StepRestricted eY H) z0 (srcIdx b) := by
        dsimp only [srcIdx]
        by_cases hc1 : (eY z0).1.1 = 1 ∧ b.1 ≤ R₀.1
        · rw [ite_eq_left hc1]
          by_cases hR : R₀.1 + 1 < r
          · rw [dite_eq_left hR]
            have hlf := hR₀p_lf hc1.1 hR
            exact h0_to_r.trans (hpath_lf hlf.1 hlf.2)
          · rw [dite_eq_right hR]; exact h0_to_r
        · rw [ite_eq_right hc1]
          by_cases hc2 : (eY zr).1.1 = n ∧ L₁.1 ≤ b.1
          · rw [ite_eq_left hc2]
            by_cases hL : 0 < L₁.1
            · rw [ite_eq_left hL]
              have hrf := hL₁m_rf hc2.1 hL
              exact hpath_rf hrf.1 hrf.2
            · rw [ite_eq_right hL]
          · rw [ite_eq_right hc2]
            have hgt1 : 1 < (eY (blkLeft b)).1.1 := by
              by_contra hle1
              have heq1 : (eY (blkLeft b)).1.1 = 1 := by
                have := (eY (blkLeft b)).1.2.1; omega
              have hbl0 : (blkLeft b).1 = 0 := by
                by_contra hpos
                have hlt := eY.strictMono (Fin.lt_def.mpr (show z0.1 < (blkLeft b).1 by
                  dsimp [z0]; omega))
                have := (eY z0).1.2.1
                change (eY z0).1.1 < (eY (blkLeft b)).1.1 at hlt; omega
              have hz0_1 : (eY z0).1.1 = 1 := by
                rw [show z0 = blkLeft b from Fin.ext hbl0.symm]; exact heq1
              have hbp := hblk_prop b
              have hb_S₀ : b ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
              have hb_le : b ≤ R₀ := by
                dsimp only [R₀]; rw [dite_eq_left hz0_1]; exact Finset.le_max' S₀ b hb_S₀
              exact hc1 ⟨hz0_1, hb_le⟩
            exact h0_to_r.trans (hpath_lf hgt1 (hblk_lf b hgt1))
      exact h0_to_src.tail hcap_b
    · have hb1 : (eY b).1.1 ≠ 1 := fun h1 ↦ hb_cap (mem_captiveSet_iff.mpr ⟨(eY b).2, Or.inl h1⟩)
      have hbn : (eY b).1.1 ≠ n := fun hn ↦
        hb_cap (mem_captiveSet_iff.mpr ⟨(eY b).2, Or.inr (Or.inl hn)⟩)
      have hb_gt1 : 1 < (eY b).1.1 := by have := (eY b).1.2.1; omega
      have hb_ltn : (eY b).1.1 < n := by have := (eY b).1.2.2; omega
      by_cases hlm : chainElem ((eY b).1.1 - 1) (by omega) (by omega) ∈ Y
      · have hrm : chainElem ((eY b).1.1 + 1) (by omega) (by omega) ∉ Y := fun hr_in ↦
          hb_cap (mem_captiveSet_iff.mpr ⟨(eY b).2, Or.inr (Or.inr
            ⟨hb_gt1, hb_ltn, _, hlm, _, hr_in, by rw [coe_chainElem]; omega,
              by rw [coe_chainElem]⟩)⟩)
        exact hpath_rf hb_ltn hrm
      · exact h0_to_r.trans (hpath_lf hb_gt1 hlm)
  refine isGeneratingSet_of_layer_pred hr1 hrn Set.subset_union_left fun α hα_card ↦ ?_
  have hdiff_ne : (Y \ imSet α.1).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Y ⊆ imSet α.1 := fun t ht ↦ by
      by_contra ht'; exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, ht'⟩
    have := Set.ncard_le_ncard hsub; omega
  obtain ⟨w, hwY, hw_not⟩ := hdiff_ne
  let b : Fin r := eY.symm ⟨w, hwY⟩
  have hb_val : (eY b).1 = w := congrArg Subtype.val (eY.apply_symm_apply _)
  have hα : imSet α.1 = Y \ {(eY b).1} := Set.eq_of_subset_of_ncard_le
    (fun u hu ↦ ⟨α.2 hu, fun heq ↦ hw_not (hb_val ▸ (Set.mem_singleton_iff.mp heq) ▸ hu)⟩)
    (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY b).2), Set.ncard_singleton, hα_card])
    (Set.toFinite _)
  let eB := sdiffOrderIsoFin Y eY b
  let fidx : Chain n → Fin (r - 1) := fun x ↦
    eB.symm ⟨α.1.1.unop x, by rw [← hα]; exact apply_mem_imSet α.1 x⟩
  have hfidx_mono : Monotone fidx := fun _ _ hxy ↦ eB.symm.monotone (apply_mono α.1 hxy)
  have hinit_rf : ∀ (g : Fin r) (hg_lt : (eY g).1.1 < n)
      (_ : chainElem ((eY g).1.1 + 1) (by omega) (by omega) ∉ Y)
      (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      fidx (chainElem i hi1 (by omega)) = fidx (chainElem (i + 1) (by omega) (by omega)) →
      (fidx (chainElem i hi1 (by omega))).1 < g.1 →
      relabelRestricted eY hα g ∈ Subsemigroup.closure H := by
    intro g hg_lt hg_not i hi1 hin hfeq hflt
    let rel := relabelRestricted eY hα g
    have hrel_im : imSet rel.1 = Y \ {(eY g).1} := imSet_relabelRestricted eY hα g
    have hkm : (eY g).1 ∉ imSet rel.1 := by rw [hrel_im]; simp
    have hieq : rel.1.1.unop (chainElem i hi1 (by omega)) =
        rel.1.1.unop (chainElem (i + 1) (by omega) (by omega)) := by
      change (sdiffOrderIsoFin Y eY g (fidx _)).1 = (sdiffOrderIsoFin Y eY g (fidx _)).1
      rw [hfeq]
    obtain ⟨δ, hδ_gt, hδ_mul⟩ := split_fiber_factor hr1 eY hi1 hin hieq hkm
    have hk₀_eq : (eY.symm ⟨rel.1.1.unop (chainElem i hi1 (by omega)),
        rel.2 (apply_mem_imSet rel.1 _)⟩).1 = (fidx (chainElem i hi1 (by omega))).1 := by
      have h1 : rel.1.1.unop (chainElem i hi1 (by omega)) =
          (eY ⟨if (fidx (chainElem i hi1 (by omega))).1 < g.1 then
            (fidx (chainElem i hi1 (by omega))).1 else
            (fidx (chainElem i hi1 (by omega))).1 + 1, by
              have := (fidx (chainElem i hi1 (by omega))).2; have := g.2; split_ifs <;> omega⟩).1 :=
        coe_sdiffOrderIsoFin_apply Y eY g _
      have hsub : (⟨rel.1.1.unop (chainElem i hi1 (by omega)),
          rel.2 (apply_mem_imSet rel.1 _)⟩ : Y) =
          eY ⟨(fidx (chainElem i hi1 (by omega))).1,
            by have := (fidx (chainElem i hi1 (by omega))).2; omega⟩ := by
        refine Subtype.ext (h1.trans ?_); congr 2; exact Fin.ext (ite_eq_left hflt)
      rw [hsub, OrderIso.symm_apply_apply]
    obtain ⟨τ, hτ_top, hτ_Y⟩ := rightFree_top_exists hr1 eY
      (a := eY.symm ⟨rel.1.1.unop (chainElem i hi1 (by omega)), rel.2 (apply_mem_imSet rel.1 _)⟩)
      (by rw [hk₀_eq]; exact hflt) hg_lt hg_not
    have hrel_card : (imSet rel.1).ncard = r - 1 := by
      rw [hrel_im, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY g).2), Set.ncard_singleton]
    have hδ_top : δ ∈ topRestrictedSet Y :=
      Set.eq_of_subset_of_ncard_le δ.2 (by omega) (Set.toFinite Y)
    change rel ∈ Subsemigroup.closure H
    rw [← hδ_mul τ hτ_Y]
    exact Subsemigroup.mul_mem _
      (Subsemigroup.subset_closure (Or.inl hδ_top))
      (Subsemigroup.subset_closure (Or.inl hτ_top))
  have hinit_lf : ∀ (h : Fin r) (hh_gt : 1 < (eY h).1.1)
      (_ : chainElem ((eY h).1.1 - 1) (by omega) (by have := (eY h).1.2.2; omega) ∉ Y)
      (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
      fidx (chainElem i hi1 (by omega)) = fidx (chainElem (i + 1) (by omega) (by omega)) →
      h.1 ≤ (fidx (chainElem i hi1 (by omega))).1 →
      relabelRestricted eY hα h ∈ Subsemigroup.closure H := by
    intro h hh_gt hh_not i hi1 hin hfeq hfge
    let rel := relabelRestricted eY hα h
    have hrel_im : imSet rel.1 = Y \ {(eY h).1} := imSet_relabelRestricted eY hα h
    have hkm : (eY h).1 ∉ imSet rel.1 := by rw [hrel_im]; simp
    have hieq : rel.1.1.unop (chainElem i hi1 (by omega)) =
        rel.1.1.unop (chainElem (i + 1) (by omega) (by omega)) := by
      change (sdiffOrderIsoFin Y eY h (fidx _)).1 = (sdiffOrderIsoFin Y eY h (fidx _)).1
      rw [hfeq]
    obtain ⟨δ, hδ_gt, hδ_mul⟩ := split_fiber_factor hr1 eY hi1 hin hieq hkm
    have hk₀_eq : (eY.symm ⟨rel.1.1.unop (chainElem i hi1 (by omega)),
        rel.2 (apply_mem_imSet rel.1 _)⟩).1 = (fidx (chainElem i hi1 (by omega))).1 + 1 := by
      have h1 : rel.1.1.unop (chainElem i hi1 (by omega)) =
          (eY ⟨if (fidx (chainElem i hi1 (by omega))).1 < h.1 then
            (fidx (chainElem i hi1 (by omega))).1 else
            (fidx (chainElem i hi1 (by omega))).1 + 1, by
              have := (fidx (chainElem i hi1 (by omega))).2; have := h.2; split_ifs <;> omega⟩).1 :=
        coe_sdiffOrderIsoFin_apply Y eY h _
      have hsub : (⟨rel.1.1.unop (chainElem i hi1 (by omega)),
          rel.2 (apply_mem_imSet rel.1 _)⟩ : Y) =
          eY ⟨(fidx (chainElem i hi1 (by omega))).1 + 1,
            by have := (fidx (chainElem i hi1 (by omega))).2; omega⟩ := by
        refine Subtype.ext (h1.trans ?_); congr 2; exact Fin.ext (ite_eq_right (by omega))
      rw [hsub, OrderIso.symm_apply_apply]
    obtain ⟨τ, hτ_top, hτ_Y⟩ := leftFree_top_exists hr1 eY
      (a := eY.symm ⟨rel.1.1.unop (chainElem i hi1 (by omega)), rel.2 (apply_mem_imSet rel.1 _)⟩)
      (by rw [hk₀_eq]; omega) hh_gt hh_not
    have hrel_card : (imSet rel.1).ncard = r - 1 := by
      rw [hrel_im, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY h).2), Set.ncard_singleton]
    have hδ_top : δ ∈ topRestrictedSet Y :=
      Set.eq_of_subset_of_ncard_le δ.2 (by omega) (Set.toFinite Y)
    change rel ∈ Subsemigroup.closure H
    rw [← hδ_mul τ hτ_Y]
    exact Subsemigroup.mul_mem _
      (Subsemigroup.subset_closure (Or.inl hδ_top))
      (Subsemigroup.subset_closure (Or.inl hτ_top))
  have hne1 : α.1 ≠ 1 := fun h1 ↦ by
    rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hα_card; omega
  obtain ⟨i₀, hi₀1, hi₀n, hieq₀⟩ := exists_adj_eq_of_ne_one hne1
  have hfeq₀ : fidx (chainElem i₀ hi₀1 (by omega)) =
      fidx (chainElem (i₀ + 1) (by omega) (by omega)) := by
    dsimp only [fidx]; congr 1; exact Subtype.ext hieq₀
  suffices h0_mem : relabelRestricted eY hα z0 ∈ Subsemigroup.closure H by
    rw [← relabelRestricted_self eY hα]
    exact relabel_mem_of_reflTransGen eY hα (h0_to_all b) h0_mem
  by_cases hn_lt : (eY zr).1.1 < n
  · have hnot : chainElem ((eY zr).1.1 + 1) (by omega) (by omega) ∉ Y := fun hm ↦ by
      let q := eY.symm ⟨_, hm⟩
      have hq_val : (eY q).1.1 = (eY zr).1.1 + 1 :=
        congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
      have := eY.monotone (Fin.le_def.mpr (show q.1 ≤ zr.1 by have := q.2; dsimp [zr]; omega))
      change (eY q).1.1 ≤ (eY zr).1.1 at this; omega
    have hzr_mem := hinit_rf zr hn_lt hnot i₀ hi₀1 hi₀n hfeq₀
      (by have := (fidx (chainElem i₀ hi₀1 (by omega))).2; dsimp [zr]; omega)
    exact relabel_mem_of_reflTransGen eY hα hr_to_0 hzr_mem
  · have hn_eq : (eY zr).1.1 = n := by have := (eY zr).1.2.2; omega
    by_cases h0_gt : 1 < (eY z0).1.1
    · have hnot : chainElem ((eY z0).1.1 - 1) (by omega)
          (by have := (eY z0).1.2.2; omega) ∉ Y := fun hm ↦ by
        let q := eY.symm ⟨_, hm⟩
        have hq_val : (eY q).1.1 = (eY z0).1.1 - 1 :=
          congrArg (fun u ↦ u.1.1) (eY.apply_symm_apply _)
        have := eY.monotone (Fin.le_def.mpr (show z0.1 ≤ q.1 by dsimp [z0]; exact Nat.zero_le q.1))
        change (eY z0).1.1 ≤ (eY q).1.1 at this; omega
      exact hinit_lf z0 h0_gt hnot i₀ hi₀1 hi₀n hfeq₀ (Nat.zero_le _)
    · have h0_eq : (eY z0).1.1 = 1 := by have := (eY z0).1.2.1; omega
      have hRL := hR₀_lt_L₁ h0_eq hn_eq
      have hL_pos : 0 < L₁.1 := by omega
      have hR_lt : R₀.1 + 1 < r := by have := L₁.2; omega
      by_cases hex_rf : ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
          fidx (chainElem i hi1 (by omega)) = fidx (chainElem (i + 1) (by omega) (by omega)) ∧
          (fidx (chainElem i hi1 (by omega))).1 < L₁.1 - 1
      · obtain ⟨i, hi1, hin, hfeq, hflt⟩ := hex_rf
        have hrf := hL₁m_rf hn_eq hL_pos
        have hlm_mem := hinit_rf ⟨L₁.1 - 1, by have := L₁.2; omega⟩ hrf.1 hrf.2 i hi1 hin hfeq hflt
        have hzr_cap : (eY zr).1 ∈ captiveSet Y :=
          mem_captiveSet_iff.mpr ⟨(eY zr).2, Or.inr (Or.inl hn_eq)⟩
        have hsrc_zr : srcIdx zr = ⟨L₁.1 - 1, by have := L₁.2; omega⟩ := by
          dsimp only [srcIdx]
          have hnot1 : ¬ ((eY z0).1.1 = 1 ∧ zr.1 ≤ R₀.1) := by dsimp [zr]; omega
          rw [ite_eq_right hnot1,
            ite_eq_left ⟨hn_eq, by have := L₁.2; dsimp [zr]; omega⟩, ite_eq_left hL_pos]
        have hstep1 := hstep_cap zr hzr_cap; rw [hsrc_zr] at hstep1
        exact relabel_mem_of_reflTransGen eY hα
          ((Relation.ReflTransGen.single hstep1).trans hr_to_0) hlm_mem
      · by_cases hex_lf : ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
            fidx (chainElem i hi1 (by omega)) = fidx (chainElem (i + 1) (by omega) (by omega)) ∧
            R₀.1 + 1 ≤ (fidx (chainElem i hi1 (by omega))).1
        · obtain ⟨i, hi1, hin, hfeq, hfge⟩ := hex_lf
          have hlf := hR₀p_lf h0_eq hR_lt
          have hrp_mem := hinit_lf ⟨R₀.1 + 1, hR_lt⟩ hlf.1 hlf.2 i hi1 hin hfeq hfge
          have hz0_cap : (eY z0).1 ∈ captiveSet Y :=
            mem_captiveSet_iff.mpr ⟨(eY z0).2, Or.inl h0_eq⟩
          have hsrc_z0 : srcIdx z0 = ⟨R₀.1 + 1, hR_lt⟩ := by
            dsimp only [srcIdx]; rw [ite_eq_left ⟨h0_eq, Nat.zero_le _⟩, dite_eq_left hR_lt]
          have hstep1 := hstep_cap z0 hz0_cap; rw [hsrc_z0] at hstep1
          exact relabel_mem_of_reflTransGen eY hα (Relation.ReflTransGen.single hstep1) hrp_mem
        · push Not at hex_rf hex_lf
          have h0_i₀ := hex_rf i₀ hi₀1 hi₀n hfeq₀
          have h1_i₀ := hex_lf i₀ hi₀1 hi₀n hfeq₀
          have hL_eq_R : L₁.1 = R₀.1 + 1 := by omega
          have hfidx_surj : Function.Surjective fidx := fun t ↦ by
            have hm : (eB t).1 ∈ imSet α.1 := by rw [hα]; exact (eB t).2
            obtain ⟨x, hx⟩ := mem_imSet_iff.mp hm
            refine ⟨x, ?_⟩; dsimp only [fidx]
            exact (congrArg eB.symm (Subtype.ext hx)).trans (eB.symm_apply_apply t)
          have hfidx_first : (fidx (firstElem (by omega))).1 = 0 := by
            obtain ⟨x, hx⟩ := hfidx_surj ⟨0, by omega⟩
            have hle : (fidx (firstElem (by omega))).1 ≤ (fidx x).1 :=
              hfidx_mono (firstElem_le (by omega) x)
            rw [hx] at hle; dsimp at hle; omega
          have hfidx_last : (fidx (lastElem (by omega))).1 = r - 2 := by
            obtain ⟨x, hx⟩ := hfidx_surj ⟨r - 2, by omega⟩
            have hle : (fidx x).1 ≤ (fidx (lastElem (by omega))).1 :=
              hfidx_mono (le_lastElem (by omega) x)
            have := (fidx (lastElem (by omega))).2; rw [hx] at hle; dsimp at hle; omega
          have hfidx_step : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
              (fidx (chainElem (i + 1) (by omega) (by omega))).1 ≤
                (fidx (chainElem i hi1 (by omega))).1 + 1 := fun i hi1 hin ↦ by
            by_contra! hgt
            obtain ⟨x, hx⟩ := hfidx_surj ⟨(fidx (chainElem i hi1 (by omega))).1 + 1, by
              have := (fidx (chainElem (i + 1) (by omega) (by omega))).2; omega⟩
            by_cases hxi : x.1 ≤ i
            · have hle : (fidx x).1 ≤ (fidx (chainElem i hi1 (by omega))).1 := hfidx_mono hxi
              rw [hx] at hle; dsimp at hle; omega
            · have hle : (fidx (chainElem (i + 1) (by omega) (by omega))).1 ≤ (fidx x).1 :=
                hfidx_mono (by change i + 1 ≤ x.1; omega)
              rw [hx] at hle; dsimp at hle; omega
          have hfidx_low : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkr : k ≤ R₀.1 + 1),
              (fidx (chainElem k hk1 (by have := R₀.2; omega))).1 = k - 1 := by
            intro k; induction k with
            | zero => intro hk1; omega
            | succ m ihm =>
              intro hk1 hmr
              rcases eq_or_lt_of_le hk1 with hm0 | hm1
              · have hm_eq : m = 0 := by omega
                subst hm_eq; exact hfidx_first
              · have hprev := ihm (by omega) (by omega)
                have hstep := hfidx_step m (by omega) (by have := R₀.2; omega)
                have hmono : (fidx (chainElem m (by omega) (by have := R₀.2; omega))).1 ≤
                    (fidx (chainElem (m + 1) hk1 (by have := R₀.2; omega))).1 :=
                  hfidx_mono (by change m ≤ m + 1; omega)
                by_contra hne
                have heq_f : fidx (chainElem m (by omega) (by have := R₀.2; omega)) =
                    fidx (chainElem (m + 1) hk1 (by have := R₀.2; omega)) := Fin.ext (by omega)
                have := hex_rf m (by omega) (by have := R₀.2; omega) heq_f; omega
          have hfidx_high : ∀ (d : ℕ) (hd : d ≤ r - 2 - R₀.1),
              (fidx (chainElem (n - d) (by omega) (by omega))).1 = r - 2 - d := by
            intro d; induction d with
            | zero => intro _; exact hfidx_last
            | succ d ihd =>
              intro hd
              have hprev := ihd (by omega)
              let i_d := n - (d + 1)
              have hr_lt_n : r < n := hrn
              have hid_le : d + 1 < n := by have := R₀.2; omega
              have hid1 : 1 ≤ i_d := by dsimp [i_d]; omega
              have hidn : i_d ≤ n - 1 := by dsimp [i_d]; omega
              have hip1 : chainElem (n := n) (i_d + 1) (by omega) (by dsimp [i_d]; omega) =
                  chainElem (n - d) (by omega) (by omega) := Subtype.ext (by dsimp [i_d]; omega)
              have hstep := hfidx_step i_d hid1 hidn
              rw [hip1, hprev] at hstep
              have hmono : (fidx (chainElem i_d hid1 (by omega))).1 ≤
                  (fidx (chainElem (n - d) (by omega) (by omega))).1 :=
                hfidx_mono (by change i_d ≤ n - d; omega)
              rw [hprev] at hmono
              have hd_lt : d < r - 2 - R₀.1 := by omega
              have hr_gt : 1 ≤ r - 2 - d := by omega
              have h_cases : (fidx (chainElem i_d hid1 (by omega))).1 = r - 2 - (d + 1) ∨
                  (fidx (chainElem i_d hid1 (by omega))).1 = r - 2 - d := by omega
              rcases h_cases with h_eq | h_eq
              · exact h_eq
              · have heq_f : fidx (chainElem i_d hid1 (by omega)) =
                    fidx (chainElem (i_d + 1) (by omega) (by dsimp [i_d]; omega)) := by
                  rw [hip1]; exact Fin.ext (by rw [hprev, h_eq])
                have h_bound := hex_lf i_d hid1 hidn heq_f
                omega
          have hz0_cap : (eY z0).1 ∈ captiveSet Y :=
            mem_captiveSet_iff.mpr ⟨(eY z0).2, Or.inl h0_eq⟩
          have hmem_H : buildCap z0 ∈ H := Or.inr ⟨⟨(eY z0).1, hz0_cap⟩, by
            dsimp only [pickCap]; simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]⟩
          suffices heq_cap : relabelRestricted eY hα z0 = buildCap z0 by
            rw [heq_cap]; exact Subsemigroup.subset_closure hmem_H
          have hsrc_z0 : (srcIdx z0).1 = R₀.1 + 1 := by
            dsimp only [srcIdx]; rw [ite_eq_left ⟨h0_eq, Nat.zero_le _⟩, dite_eq_left hR_lt]
          refine Subtype.ext (orderPreservingChain_ext fun x ↦ ?_)
          change (sdiffOrderIsoFin Y eY z0 (fidx x)).1 = (buildCap z0).1.1.unop x
          rw [coe_sdiffOrderIsoFin_apply]
          change (eY _).1 =
            (eY ⟨shiftBetween (srcIdx z0).1 0 (retUpFin (by omega) eY x).1, _⟩).1
          congr 2; refine Fin.ext ?_
          dsimp only; rw [ite_eq_right (Nat.not_lt_zero _), hsrc_z0]
          rw [shiftBetween_def, ite_eq_right (by omega)]
          have hcx : chainElem x.1 x.2.1 x.2.2 = x := Subtype.ext rfl
          by_cases hx_low : x.1 ≤ R₀.1 + 1
          · have hfx := hfidx_low x.1 x.2.1 hx_low; rw [hcx] at hfx
            let s : Fin r := ⟨x.1 - 1, by have := R₀.2; omega⟩
            have hs_eq : (eY s).1 = x := Subtype.ext (by
              have hR := hR₀_eq h0_eq s (by dsimp [s]; omega)
              have hs_val : s.1 = x.1 - 1 := rfl
              have := x.2.1; change (eY s).1.1 = s.1 + 1 at hR; omega)
            have hret : (retUpFin (by omega) eY x).1 = s.1 := by
              rw [← hs_eq, retUpFin_apply_eY]
            have hret' : (retUpFin (by omega) eY x).1 = x.1 - 1 := hret
            rw [hfx, hret']; have := x.2.1; split_ifs <;> omega
          · by_cases hx_high : n - (r - 2 - R₀.1) < x.1
            · let d := n - x.1
              have hd_le : d ≤ r - 2 - R₀.1 := by have := x.2.2; omega
              have hnd : chainElem (n - d) (by omega) (by omega) = x :=
                Subtype.ext (by have := x.2.2; dsimp [d]; omega)
              have hfx := hfidx_high d hd_le; rw [hnd] at hfx
              let s : Fin r := ⟨r - 1 - d, by omega⟩
              have hs_eq : (eY s).1 = x := Subtype.ext (by
                have hL := hL₁_eq hn_eq s (by dsimp [s]; omega)
                have hs_val : s.1 = r - 1 - d := rfl
                have hd_val : d = n - x.1 := rfl
                have := R₀.2; have := x.2.2
                change (eY s).1.1 + (r - 1 - s.1) = n at hL; omega)
              have hret : (retUpFin (by omega) eY x).1 = s.1 := by
                rw [← hs_eq, retUpFin_apply_eY]
              have hret' : (retUpFin (by omega) eY x).1 = r - 1 - d := hret
              rw [hfx, hret']; split_ifs <;> omega
            · have hf_lo := hfidx_low (R₀.1 + 1) (by omega) le_rfl
              have hf_hi := hfidx_high (r - 2 - R₀.1) le_rfl
              have hle1 : (fidx (chainElem (R₀.1 + 1) (by omega)
                  (by have := R₀.2; omega))).1 ≤ (fidx x).1 :=
                hfidx_mono (by change R₀.1 + 1 ≤ x.1; omega)
              have hle2 : (fidx x).1 ≤
                  (fidx (chainElem (n - (r - 2 - R₀.1)) (by omega) (by omega))).1 :=
                hfidx_mono (by change x.1 ≤ n - (r - 2 - R₀.1); omega)
              have hlo_eq : (fidx (chainElem (R₀.1 + 1) (by omega)
                  (by have := R₀.2; omega))).1 = R₀.1 := by rw [hf_lo]; omega
              have hhi_eq : (fidx (chainElem (n - (r - 2 - R₀.1)) (by omega) (by omega))).1 =
                  R₀.1 := by rw [hf_hi]; omega
              have hfx : (fidx x).1 = R₀.1 :=
                le_antisymm (hle2.trans_eq hhi_eq) (hlo_eq.symm.trans_le hle1)
              have heR_val : (eY R₀).1.1 = R₀.1 + 1 := hR₀_eq h0_eq R₀ le_rfl
              have hL1 := hL₁_eq hn_eq L₁ le_rfl
              have heL_val : (eY L₁).1.1 = n - (r - 2 - R₀.1) :=
                nat_sub_eq_of_add_eq_pred hL1 hL_eq_R
              have h_rx1 : R₀.1 + 1 < x.1 := Nat.lt_of_not_le hx_low
              have h_xr2 : x.1 ≤ n - (r - 2 - R₀.1) := Nat.le_of_not_lt hx_high
              have hr1_le : R₀.1 ≤ (retUpFin hr1.le eY x).1 := by
                have hle_R : (eY R₀).1 ≤ x := show (eY R₀).1.1 ≤ x.1 by
                  rw [heR_val]; exact Nat.le_of_lt h_rx1
                have h := retUpFin_mono hr1.le eY hle_R
                rw [retUpFin_apply_eY] at h
                exact h
              have hr2_le : (retUpFin hr1.le eY x).1 ≤ R₀.1 + 1 := by
                have hle_L : x ≤ (eY L₁).1 := show x.1 ≤ (eY L₁).1.1 by
                  rw [heL_val]; exact h_xr2
                have h := retUpFin_mono hr1.le eY hle_L
                rw [retUpFin_apply_eY] at h
                exact hL_eq_R ▸ h
              rw [hfx]
              rcases lt_or_eq_of_le hr2_le with hlt | h1
              · rw [le_antisymm (Nat.lt_succ_iff.mp hlt) hr1_le,
                  ite_eq_left ⟨Nat.zero_le _, Nat.lt_succ_self _⟩]
              · rw [h1, ite_eq_right fun h ↦ lt_irrefl _ h.2]

/-- For $1 < \lvert Y \rvert < n$, the rank of the restricted-range transformation semigroup
$\mathcal{O}_n(Y)$ is $\binom{n - 1}{\lvert Y \rvert - 1} + \lvert Y^\sharp \rvert$, where
$Y^\sharp$ is the set of captive elements of $Y$ (Fernandes–Honyam–Quinteiro–Singha). -/
theorem semigroupRank_restrictedRangeSubsemigroup {n : ℕ} {Y : Set (Chain n)}
    (hr1 : 1 < Y.ncard) (hrn : Y.ncard < n) :
    semigroupRank (restrictedRangeSubsemigroup Y) =
      (n - 1).choose (Y.ncard - 1) + (captiveSet Y).ncard := by
  obtain ⟨A, hA_gen, hA_card⟩ := isGeneratingSet_restrictedRange_upper hr1 hrn
  rw [← hA_card]
  exact semigroupRank_eq_of_isGeneratingSet_of_forall_le hA_gen fun B hB ↦
    hA_card ▸ le_ncard_of_isGeneratingSet_restrictedRange hr1 hrn hB

/-! ### 4. Ranks and Minimal Generating Sets of $\mathsf{L}_1$ and $\mathsf{L}_n$ -/

private lemma leftZeroDivisorSubsemigroup_first_eq_restrictedRange {n : ℕ} (hn1 : 1 ≤ n) :
    leftZeroDivisorSubsemigroup (firstElem hn1) =
      restrictedRangeSubsemigroup ({x : Chain n | x ≠ lastElem hn1}) := by
  ext α
  rw [mem_leftZeroDivisorSubsemigroup_iff, mem_restrictedRangeSubsemigroup_iff]
  rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
  · have h_empty : ({x : Chain 1 | x ≠ lastElem le_rfl} : Set (Chain 1)) = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Subtype.ext (by rw [coe_lastElem]; have := y.2.1; have := y.2.2; omega)
    rw [h_empty, Set.subset_empty_iff]
    have h1 : firstElem le_rfl = lastElem le_rfl := Subtype.ext rfl
    rw [h1, mem_leftZeroDivisorSet_iff]
    constructor
    · rintro ⟨β, hβ, _⟩
      exact False.elim (hβ (orderPreservingChain_ext fun x ↦ Subtype.ext (by
        rw [constTrans_apply, coe_lastElem]
        have := (β.1.unop x).2.1; have := (β.1.unop x).2.2; omega)))
    · intro h
      have hne : (imSet α).Nonempty := ⟨_, apply_mem_imSet α (firstElem le_rfl)⟩
      rw [h] at hne; exact False.elim (hne.ne_empty rfl)
  · rw [mem_leftZeroDivisorSet_first_iff_not_last hn2]
    exact ⟨fun h y hy heq ↦ h (heq ▸ hy), fun h hlast ↦ h hlast rfl⟩

/-- For $3 \le n$, the rank of the left zero-divisor semigroup $\mathsf{L}_1$ is $2n - 3$. -/
theorem semigroupRank_leftZeroDivisorSubsemigroup_first {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n))) = 2 * n - 3 := by
  have hn1 : 1 ≤ n := by omega
  let Y₁ : Set (Chain n) := {x : Chain n | x ≠ lastElem hn1}
  have hY₁_eq : Y₁ = Set.univ \ {lastElem hn1} := by ext x; simp [Y₁]
  have hY₁_card : Y₁.ncard = n - 1 := by
    rw [hY₁_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)),
      Set.ncard_univ, natCard_chain, Set.ncard_singleton]
  have hcap_eq : captiveSet Y₁ =
      Set.univ \ {chainElem (n - 1) (by omega) (by omega), lastElem hn1} := by
    ext y; rw [mem_captiveSet_iff]
    simp only [Y₁, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and, not_or]
    refine ⟨fun ⟨hne_n, hcap⟩ ↦ ⟨?_, hne_n⟩, fun ⟨hne_pred, hne_n⟩ ↦ ⟨hne_n, ?_⟩⟩
    · intro hy_pred
      have hy_val : y.1 = n - 1 := congrArg Subtype.val hy_pred
      rcases hcap with hy1 | hyn | ⟨_, _, _, _, yp, hyp_ne, _, hpy⟩
      · omega
      · omega
      · exact hyp_ne (Subtype.ext (by rw [hpy, hy_val, coe_lastElem]; omega))
    · by_cases hy1 : y.1 = 1
      · exact Or.inl hy1
      · have hy_lt : y.1 < n - 1 := by
          have := y.2.2
          have : y.1 ≠ n := fun h ↦ hne_n (Subtype.ext h)
          have : y.1 ≠ n - 1 := fun h ↦ hne_pred (Subtype.ext h)
          omega
        exact Or.inr (Or.inr ⟨by have := y.2.1; omega, by omega,
          chainElem (y.1 - 1) (by have := y.2.1; omega) (by omega),
          fun h ↦ by
            have := congrArg Subtype.val h; rw [coe_chainElem, coe_lastElem] at this; omega,
          chainElem (y.1 + 1) (by omega) (by omega),
          fun h ↦ by
            have := congrArg Subtype.val h; rw [coe_chainElem, coe_lastElem] at this; omega,
          by rw [coe_chainElem]; have := y.2.1; omega, by rw [coe_chainElem]⟩)
  have hpair_ne : chainElem (n - 1) (by omega) (by omega) ≠ lastElem hn1 := fun h ↦ by
    have := congrArg Subtype.val h; rw [coe_chainElem, coe_lastElem] at this; omega
  have hcap_card : (captiveSet Y₁).ncard = n - 2 := by
    rw [hcap_eq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, natCard_chain,
      Set.ncard_pair hpair_ne]
  have heq_sub := leftZeroDivisorSubsemigroup_first_eq_restrictedRange hn1
  let iso : leftZeroDivisorSubsemigroup (firstElem hn1) ≃* restrictedRangeSubsemigroup Y₁ :=
    MulEquiv.subsemigroupCongr heq_sub
  rw [MulEquiv.semigroupRank_eq iso,
    semigroupRank_restrictedRangeSubsemigroup (by rw [hY₁_card]; omega) (by rw [hY₁_card]; omega),
    hY₁_card, hcap_card, show n - 1 - 1 = n - 2 by omega,
    ← Nat.choose_symm (show n - 2 ≤ n - 1 by omega),
    show n - 1 - (n - 2) = 1 by omega, Nat.choose_one_right]
  omega

/-- For $3 \le n$, the rank of the left zero-divisor semigroup $\mathsf{L}_n$ is $2n - 3$. -/
theorem semigroupRank_leftZeroDivisorSubsemigroup_last {n : ℕ} (hn : 3 ≤ n) :
    semigroupRank (leftZeroDivisorSubsemigroup (lastElem (by omega : 1 ≤ n))) = 2 * n - 3 := by
  have hn1 : 1 ≤ n := by omega
  have hdual : dualChain (firstElem hn1) = lastElem hn1 := dualChain_firstElem hn1
  let iso := (leftZeroDivisorDualEquiv (firstElem hn1)).trans
    (MulEquiv.subsemigroupCongr (congrArg leftZeroDivisorSubsemigroup hdual))
  rw [← MulEquiv.semigroupRank_eq iso, semigroupRank_leftZeroDivisorSubsemigroup_first hn]

/-- The Fernandes–Honyam–Quinteiro–Singha generating set $D_{n - 1}(\mathsf{L}_1) \cup E^+$ of
$\mathsf{L}_1$ for $3 \le n$. -/
def leftZeroDivisorFirstGenSet {n : ℕ} (hn : 3 ≤ n) :
    Set (leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n))) :=
  {α | α.1 ∈ imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) ∪
    ePlusSet n}

lemma leftZeroDivisorFirstGenSet_def {n : ℕ} (hn : 3 ≤ n) :
    leftZeroDivisorFirstGenSet hn =
      {α | α.1 ∈ imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) ∪
        ePlusSet n} := rfl

@[simp, grind =] lemma mem_leftZeroDivisorFirstGenSet_iff {n : ℕ} (hn : 3 ≤ n)
    {α : leftZeroDivisorSubsemigroup (firstElem (by omega : 1 ≤ n))} :
    α ∈ leftZeroDivisorFirstGenSet hn ↔
      α.1 ∈ imageCardLayer (leftZeroDivisorSet (firstElem (by omega : 1 ≤ n))) (n - 1) ∪
        ePlusSet n := Iff.rfl

/-- The Fernandes–Honyam–Quinteiro–Singha generating set $D_{n - 1}(\mathsf{L}_n) \cup E^-$ of
$\mathsf{L}_n$ for $3 \le n$. -/
def leftZeroDivisorLastGenSet {n : ℕ} (hn : 3 ≤ n) :
    Set (leftZeroDivisorSubsemigroup (lastElem (by omega : 1 ≤ n))) :=
  {α | α.1 ∈ imageCardLayer (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))) (n - 1) ∪
    eMinusSet n}

lemma leftZeroDivisorLastGenSet_def {n : ℕ} (hn : 3 ≤ n) :
    leftZeroDivisorLastGenSet hn =
      {α | α.1 ∈ imageCardLayer (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))) (n - 1) ∪
        eMinusSet n} := rfl

@[simp, grind =] lemma mem_leftZeroDivisorLastGenSet_iff {n : ℕ} (hn : 3 ≤ n)
    {α : leftZeroDivisorSubsemigroup (lastElem (by omega : 1 ≤ n))} :
    α ∈ leftZeroDivisorLastGenSet hn ↔
      α.1 ∈ imageCardLayer (leftZeroDivisorSet (lastElem (by omega : 1 ≤ n))) (n - 1) ∪
        eMinusSet n := Iff.rfl

/-- For $3 \le n$, $D_{n - 1}(\mathsf{L}_1) \cup E^+$ is a minimal generating set of
$\mathsf{L}_1$ (Fernandes–Honyam–Quinteiro–Singha). -/
theorem isMinimalGeneratingSet_leftZeroDivisorFirstGenSet {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalGeneratingSet (leftZeroDivisorFirstGenSet hn) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let Y₁ : Set (Chain n) := {x : Chain n | x ≠ lastElem hn1}
  have hY₁_eq : Y₁ = Set.univ \ {lastElem hn1} := by ext x; simp [Y₁]
  have hY₁_card : Y₁.ncard = n - 1 := by
    rw [hY₁_eq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)),
      Set.ncard_univ, natCard_chain, Set.ncard_singleton]
  let iso : leftZeroDivisorSubsemigroup (firstElem hn1) ≃* restrictedRangeSubsemigroup Y₁ :=
    MulEquiv.subsemigroupCongr (leftZeroDivisorSubsemigroup_first_eq_restrictedRange hn1)
  let H₁ : Set (restrictedRangeSubsemigroup Y₁) := iso '' leftZeroDivisorFirstGenSet hn
  have htop_sub : topRestrictedSet Y₁ ⊆ H₁ := fun α hα ↦ by
    have him : imSet α.1 = Y₁ := hα
    have hlzd : α.1 ∈ leftZeroDivisorSet (firstElem hn1) := by
      rw [mem_leftZeroDivisorSet_first_iff_not_last (by omega), him]; simp [Y₁]
    refine ⟨⟨α.1, hlzd⟩, Or.inl ?_, Subtype.ext rfl⟩
    rw [mem_imageCardLayer_iff]
    exact ⟨hlzd, by rw [him, hY₁_card]⟩
  have hH₁_gen : IsGeneratingSet H₁ := by
    refine isGeneratingSet_of_layer_pred (by rw [hY₁_card]; omega) (by rw [hY₁_card]; omega)
      htop_sub fun α hα_card ↦ ?_
    let eY : Fin Y₁.ncard ≃o Y₁ := Fintype.orderIsoFinOfCardEq Y₁
      (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    have heY_val : ∀ q : Fin Y₁.ncard, (eY q).1.1 = q.1 + 1 := fun q ↦ by
      have h1 := orderIso_sub_le eY (show (⟨0, by omega⟩ : Fin Y₁.ncard).1 ≤ q.1 by dsimp; omega)
      have h2 := orderIso_sub_le eY
        (show q.1 ≤ (⟨Y₁.ncard - 1, by omega⟩ : Fin Y₁.ncard).1 by have := q.2; dsimp; omega)
      have hmin : 1 ≤ (eY ⟨0, by omega⟩).1.1 := (eY ⟨0, by omega⟩).1.2.1
      have hmax_ne : (eY ⟨Y₁.ncard - 1, by omega⟩).1 ≠ lastElem hn1 :=
        (eY ⟨Y₁.ncard - 1, by omega⟩).2
      have hmax_le : (eY ⟨Y₁.ncard - 1, by omega⟩).1.1 ≤ n - 1 := by
        have := (eY ⟨Y₁.ncard - 1, by omega⟩).1.2.2
        have : (eY ⟨Y₁.ncard - 1, by omega⟩).1.1 ≠ n := fun h ↦ hmax_ne (Subtype.ext h)
        omega
      have h3 : (eY ⟨0, by omega⟩).1.1 ≤ (eY q).1.1 :=
        eY.monotone (Fin.le_def.mpr (by dsimp; omega))
      have h4 : (eY q).1.1 ≤ (eY ⟨Y₁.ncard - 1, by omega⟩).1.1 :=
        eY.monotone (Fin.le_def.mpr (by have := q.2; dsimp; omega))
      dsimp at h1 h2; omega
    have hdiff_ne : (Y₁ \ imSet α.1).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Y₁ ⊆ imSet α.1 := fun t ht ↦ by
        by_contra ht'; exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht, ht'⟩
      have := Set.ncard_le_ncard hsub; omega
    obtain ⟨w, hwY, hw_not⟩ := hdiff_ne
    let b : Fin Y₁.ncard := eY.symm ⟨w, hwY⟩
    have hb_val : (eY b).1 = w := congrArg Subtype.val (eY.apply_symm_apply _)
    have hα : imSet α.1 = Y₁ \ {(eY b).1} := Set.eq_of_subset_of_ncard_le
      (fun u hu ↦ ⟨α.2 hu, fun heq ↦ hw_not (hb_val ▸ (Set.mem_singleton_iff.mp heq) ▸ hu)⟩)
      (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY b).2), Set.ncard_singleton,
            hα_card])
      (Set.toFinite _)
    let zr : Fin Y₁.ncard := ⟨Y₁.ncard - 1, by omega⟩
    have hzr_lt : (eY zr).1.1 < n := by rw [heY_val zr]; dsimp [zr]; omega
    have hzr_not : chainElem ((eY zr).1.1 + 1) (by omega) (by omega) ∉ Y₁ := by
      intro hm; simp only [Y₁, Set.mem_ofPred_eq] at hm
      exact hm (Subtype.ext (by rw [coe_chainElem, heY_val zr, coe_lastElem]; dsimp [zr]; omega))
    have hne1 : α.1 ≠ 1 := fun h1 ↦ by
      rw [h1, imSet_one, Set.ncard_univ, natCard_chain] at hα_card; omega
    obtain ⟨i₀, hi₀1, hi₀n, hieq₀⟩ := exists_adj_eq_of_ne_one hne1
    let rel_zr := relabelRestricted eY hα zr
    have hrel_im : imSet rel_zr.1 = Y₁ \ {(eY zr).1} := imSet_relabelRestricted eY hα zr
    have hkm : (eY zr).1 ∉ imSet rel_zr.1 := by rw [hrel_im]; simp
    have hieq_rel : rel_zr.1.1.unop (chainElem i₀ hi₀1 (by omega)) =
        rel_zr.1.1.unop (chainElem (i₀ + 1) (by omega) (by omega)) := by
      let eB := sdiffOrderIsoFin Y₁ eY b
      change (sdiffOrderIsoFin Y₁ eY zr (eB.symm ⟨α.1.1.unop _, _⟩)).1 =
        (sdiffOrderIsoFin Y₁ eY zr (eB.symm ⟨α.1.1.unop _, _⟩)).1
      congr 3; exact Subtype.ext hieq₀
    obtain ⟨δ, hδ_gt, hδ_mul⟩ := split_fiber_factor (by omega) eY hi₀1 hi₀n hieq_rel hkm
    let k₀ := eY.symm ⟨rel_zr.1.1.unop (chainElem i₀ hi₀1 (by omega)),
      rel_zr.2 (apply_mem_imSet rel_zr.1 _)⟩
    have hk₀_lt : k₀.1 < zr.1 := by
      have hk_ne : k₀ ≠ zr := fun h ↦ hkm (by
        have h1 : (eY k₀).1 = (eY zr).1 := congrArg (fun q ↦ (eY q).1) h
        have h2 : (eY k₀).1 = rel_zr.1.1.unop (chainElem i₀ hi₀1 (by omega)) :=
          congrArg Subtype.val (eY.apply_symm_apply _)
        rw [← h1, h2]; exact apply_mem_imSet rel_zr.1 _)
      have hlt_r : k₀.1 < Y₁.ncard := k₀.2
      have hne_val : k₀.1 ≠ zr.1 := fun h ↦ hk_ne (Fin.ext h)
      have hzr_val : zr.1 = Y₁.ncard - 1 := rfl
      omega
    obtain ⟨τ, hτ_top, hτ_Y⟩ := rightFree_top_exists (by omega) eY hk₀_lt hzr_lt hzr_not
    have hrel_card : (imSet rel_zr.1).ncard = Y₁.ncard - 1 := by
      rw [hrel_im, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (eY zr).2), Set.ncard_singleton]
    have hδ_top : δ ∈ topRestrictedSet Y₁ :=
      Set.eq_of_subset_of_ncard_le δ.2 (by rw [hrel_card] at hδ_gt; omega) (Set.toFinite Y₁)
    have hzr_cl : rel_zr ∈ Subsemigroup.closure H₁ := by
      rw [← hδ_mul τ hτ_Y]
      exact Subsemigroup.mul_mem _
        (Subsemigroup.subset_closure (htop_sub hδ_top))
        (Subsemigroup.subset_closure (htop_sub hτ_top))
    have hstep_xi : ∀ (m : ℕ) (hm : m + 1 < Y₁.ncard),
        StepRestricted eY H₁ ⟨m + 1, hm⟩ ⟨m, by omega⟩ := fun m hm ↦ by
      have hi2 : 2 ≤ m + 2 := by omega
      have hin_m : m + 2 ≤ n - 1 := by omega
      let ξ : restrictedRangeSubsemigroup Y₁ := ⟨xiTrans (m + 2) hi2 hin_m, fun y hy ↦ by
        rw [imSet_xiTrans] at hy; simp only [Y₁, Set.mem_ofPred_eq]
        intro hlast; exact hy.2 (by rw [hlast, coe_lastElem])⟩
      have hξ_H₁ : ξ ∈ H₁ := ⟨⟨xiTrans (m + 2) hi2 hin_m, by
          rw [mem_leftZeroDivisorSubsemigroup_iff]
          exact ePlusSet_subset_leftZeroDivisorSet (k := firstElem hn1)
            (by rw [coe_firstElem]; omega) ⟨m + 2, hi2, hin_m, rfl⟩⟩,
        Or.inr ⟨m + 2, hi2, hin_m, rfl⟩, Subtype.ext rfl⟩
      refine ⟨ξ, Subsemigroup.subset_closure hξ_H₁, ?_⟩
      refine image_sdiff_of_shiftBetween eY (by dsimp; omega) fun q ↦ ?_
      change (xiTrans (m + 2) hi2 hin_m).1.unop (eY q).1 = _
      refine Subtype.ext ?_
      rw [coe_xiTrans_apply, heY_val q, heY_val ⟨shiftBetween (m + 1) m q.1, _⟩]
      have hq_lt : q.1 < n - 1 := by have := q.2; omega
      dsimp only; rw [shiftBetween_def]; split_ifs <;> omega
    have hpath_down : ∀ (d : ℕ) (u : Fin Y₁.ncard), zr.1 - u.1 = d →
        Relation.ReflTransGen (StepRestricted eY H₁) zr u := by
      intro d; induction d with
      | zero =>
        intro u hd; rw [show u = zr from Fin.ext (by have := u.2; dsimp [zr] at hd ⊢; omega)]
      | succ d ihd =>
        intro u hd
        have hu_lt : u.1 + 1 < Y₁.ncard := by have := u.2; dsimp [zr] at hd; omega
        exact (ihd ⟨u.1 + 1, hu_lt⟩ (by dsimp [zr] at hd ⊢; omega)).tail (hstep_xi u.1 hu_lt)
    rw [← relabelRestricted_self eY hα]
    exact relabel_mem_of_reflTransGen eY hα (hpath_down _ b rfl) hzr_cl
  have hgen : IsGeneratingSet (leftZeroDivisorFirstGenSet hn) := by
    rw [isGeneratingSet_iff_forall_mem]
    intro α
    have hmem := (isGeneratingSet_iff_forall_mem.mp hH₁_gen) (iso α)
    obtain ⟨a, l, ha, hl, hfold⟩ := mem_closure_iff_exists_list.mp hmem
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have hl' : ∀ x ∈ l, ∃ x₀ ∈ leftZeroDivisorFirstGenSet hn, iso x₀ = x := hl
    choose f hf_mem hf_eq using fun (x : {u // u ∈ l}) ↦ hl' x.1 x.2
    let l₀ : List (leftZeroDivisorSubsemigroup (firstElem hn1)) := l.attach.map f
    have hmap : l₀.map iso = l := by
      dsimp only [l₀]; rw [List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val l]
      exact List.map_congr_left fun x _ ↦ hf_eq x
    have hiso_fold : iso (l₀.foldl (· * ·) a₀) = iso α := by
      have haux : ∀ (m : List (leftZeroDivisorSubsemigroup (firstElem hn1)))
          (z : leftZeroDivisorSubsemigroup (firstElem hn1)),
          iso (m.foldl (· * ·) z) = (m.map iso).foldl (· * ·) (iso z) := by
        intro m; induction m with
        | nil => intro z; rfl
        | cons hd tl ih => intro z; simp only [List.foldl_cons, List.map_cons, ih, map_mul]
      rw [haux, hmap, hfold]
    exact mem_closure_iff_exists_list.mpr ⟨a₀, l₀, ha₀,
      by intro u hu; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hu; exact hf_mem x,
      iso.injective hiso_fold⟩
  have hcard_le : (leftZeroDivisorFirstGenSet hn).ncard ≤ 2 * n - 3 := by
    let subVal : leftZeroDivisorSubsemigroup (firstElem hn1) → OrderPreservingChain n := Subtype.val
    have hinj : Function.Injective subVal := Subtype.val_injective
    rw [← Set.ncard_image_of_injective _ hinj]
    have him_sub : subVal '' leftZeroDivisorFirstGenSet hn ⊆
        imageCardLayer (leftZeroDivisorSet (firstElem hn1)) (n - 1) ∪ ePlusSet n := by
      rintro _ ⟨α, hα, rfl⟩; exact hα
    have hle1 := (Set.ncard_le_ncard him_sub (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)
    have hcard_D : (imageCardLayer (leftZeroDivisorSet (firstElem hn1)) (n - 1)).ncard ≤ n - 1 := by
      rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega)]
      let g : Fin (n - 1) → OrderPreservingChain n := fun i ↦
        gammaTrans (i.1 + 1) (by omega) (by omega)
      have hsub_g : {α | ∃ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1),
          α = gammaTrans i hi1 hin} ⊆ Set.range g := by
        rintro _ ⟨i, hi1, hin, rfl⟩
        exact ⟨⟨i - 1, by omega⟩, by dsimp only [g]; congr 1; omega⟩
      exact (Set.ncard_le_ncard hsub_g (Set.toFinite _)).trans <| by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    have hcard_E : (ePlusSet n).ncard ≤ n - 2 := by
      let g : Fin (n - 2) → OrderPreservingChain n := fun i ↦
        xiTrans (i.1 + 2) (by omega) (by omega)
      have hsub_g : ePlusSet n ⊆ Set.range g := by
        rintro _ ⟨i, hi2, hin, rfl⟩
        exact ⟨⟨i - 2, by omega⟩, by dsimp only [g]; congr 1; omega⟩
      exact (Set.ncard_le_ncard hsub_g (Set.toFinite _)).trans <| by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite _)).trans_eq (by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    omega
  rw [isMinimalGeneratingSet_iff]
  refine ⟨hgen, le_antisymm ?_ (semigroupRank_le_of_isGeneratingSet hgen)⟩
  rw [semigroupRank_leftZeroDivisorSubsemigroup_first hn]; exact hcard_le

/-- For $3 \le n$, $D_{n - 1}(\mathsf{L}_n) \cup E^-$ is a minimal generating set of
$\mathsf{L}_n$ (Fernandes–Honyam–Quinteiro–Singha). -/
theorem isMinimalGeneratingSet_leftZeroDivisorLastGenSet {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalGeneratingSet (leftZeroDivisorLastGenSet hn) := by
  have hn1 : 1 ≤ n := by omega
  have hdual : dualChain (firstElem hn1) = lastElem hn1 := dualChain_firstElem hn1
  let iso := (leftZeroDivisorDualEquiv (firstElem hn1)).trans
    (MulEquiv.subsemigroupCongr (congrArg leftZeroDivisorSubsemigroup hdual))
  have him : iso '' leftZeroDivisorFirstGenSet hn = leftZeroDivisorLastGenSet hn := by
    ext β; constructor
    · rintro ⟨α, hα, rfl⟩
      have hval : (iso α).1 = dualOrderPreservingEquiv n α.1 := rfl
      rw [mem_leftZeroDivisorLastGenSet_iff, hval]
      rcases hα with hD | hE
      · left
        have h1 : α.1 ∈ imageCardLayer (leftZeroDivisorSet (firstElem hn1)) (n - 1) := hD
        rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega), Set.mem_ofPred_eq] at h1
        obtain ⟨i, hi1, hin, h_eq⟩ := h1
        rw [imageCardLayer_leftZeroDivisorSet_last_pred (by omega), Set.mem_ofPred_eq]
        refine ⟨n - i, by omega, by omega, ?_⟩
        rw [h_eq, dualOrderPreservingEquiv_gammaTrans]
      · right
        rw [← image_dualOrderPreservingEquiv_ePlusSet]
        exact ⟨α.1, hE, rfl⟩
    · intro hβ
      refine ⟨iso.symm β, ?_, iso.apply_symm_apply β⟩
      have hval : (iso.symm β).1 = dualOrderPreservingEquiv n β.1 := rfl
      rw [mem_leftZeroDivisorFirstGenSet_iff, hval]
      rcases hβ with hD | hE
      · left
        have h1 : β.1 ∈ imageCardLayer (leftZeroDivisorSet (lastElem hn1)) (n - 1) := hD
        rw [imageCardLayer_leftZeroDivisorSet_last_pred (by omega), Set.mem_ofPred_eq] at h1
        obtain ⟨i, hi1, hin, h_eq⟩ := h1
        rw [imageCardLayer_leftZeroDivisorSet_first_pred (by omega), Set.mem_ofPred_eq]
        refine ⟨n - i, by omega, by omega, ?_⟩
        rw [h_eq, dualOrderPreservingEquiv_betaTrans]
      · right
        rw [← image_dualOrderPreservingEquiv_ePlusSet] at hE
        obtain ⟨α₀, hα₀, heq⟩ := hE
        rw [← heq, dualOrderPreservingEquiv_apply_self]; exact hα₀
  rw [← him, MulEquiv.isMinimalGeneratingSet_image_iff iso]
  exact isMinimalGeneratingSet_leftZeroDivisorFirstGenSet hn

end Papers.arxiv_2507_04900
