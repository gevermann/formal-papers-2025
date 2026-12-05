module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.LowerBoundsSmid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-`m` Lower Bounds on `f_2(n, m)` (`arXiv:2502.17600`, Section 3)

This module proves slab-embedding monotonicity (`maxClosestPairs_mono_of_slab_le`), the general
`m = O(√n)` lower bound (`lower_bound_small_m`), and the Section 3 Corollary (`corollary_small_m`,
`main.tex:571-605`).
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Slab-embedding monotonicity and small-`m` lower bounds (`main.tex:571-605`) -/

private theorem abs_sub_one_le_dist (p q : Point 2) : |p 1 - q 1| ≤ dist p q := by
  have hp : p = pt2 (p 0) (p 1) := by ext c; fin_cases c <;> simp
  have hq : q = pt2 (q 0) (q 1) := by ext c; fin_cases c <;> simp
  conv_rhs => rw [hp, hq]
  exact dist_pt2_ge_abs_y (p 0) (p 1) (q 0) (q 1)

/-- Embedding monotonicity: if `1 ≤ m' ≤ m`, `n' ≤ n`, and every unit slab `u < m'` satisfies
`blockSize n' m' u ≤ blockSize n m u`, then `f_2(n', m') ≤ f_2(n, m)`. -/
theorem maxClosestPairs_mono_of_slab_le {n n' m m' : ℕ} (hm' : 1 ≤ m') (hmm' : m' ≤ m)
    (hblock : ∀ u : ℕ, u < m' → blockSize n' m' u ≤ blockSize n m u) :
    maxClosestPairs 2 (by omega) n' m' ≤ maxClosestPairs 2 (by omega) n m := by
  classical
  have hm : 1 ≤ m := le_trans hm' hmm'
  obtain ⟨S', hcardS', hgp', hmaxEq⟩ :=
    exists_inGeneralPosition_card_eq_maxClosestPairs (by omega : 0 < 2) n' m'
  obtain ⟨a', ha'⟩ := exists_isSlabPartition (by omega : 0 < 2) hgp'.1 hm'
  -- Extend `a'` strictly monotonically to `a : Fin (m + 1) → ℝ`.
  let a : Fin (m + 1) → ℝ := fun r ↦
    if h : r.val ≤ m' then a' ⟨r.val, by omega⟩
    else a' ⟨m', by omega⟩ + ((r.val - m' : ℕ) : ℝ)
  have ha_strict : StrictMono a := by
    intro i j hij
    dsimp [a]
    split_ifs with hi hj hj
    · exact ha'.1 (by rw [Fin.lt_def]; exact hij)
    · have h1 : a' ⟨i.val, by omega⟩ ≤ a' ⟨m', by omega⟩ :=
        ha'.1.monotone (by rw [Fin.le_def]; exact hi)
      have h2 : (0 : ℝ) < ((j.val - m' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j.val - m')
      linarith
    · omega
    · have : ((i.val - m' : ℕ) : ℝ) < ((j.val - m' : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i.val - m' < j.val - m')
      linarith
  have ha_eq : ∀ r : Fin (m' + 1), a ⟨r.val, by omega⟩ = a' r := by
    intro r
    dsimp [a]
    rw [ite_eq_left (Nat.le_of_lt_succ r.isLt)]
  -- Choose `ε > 0` small enough that `(a u, a u + ε]` lies inside `(a u, a (u + 1))` and contains
  -- no first coordinate of `S'`.
  let gaps : Finset ℝ :=
    (Finset.univ : Finset (Fin m)).image (fun u ↦ a u.succ - a u.castSucc) ∪
    (((Finset.univ : Finset (Fin m)) ×ˢ S').filter
      (fun up ↦ a up.1.castSucc < up.2 0)).image (fun up ↦ up.2 0 - a up.1.castSucc)
  have hgaps_ne : gaps.Nonempty :=
    ⟨a ⟨1, by omega⟩ - a ⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)⟩
  let ε : ℝ := gaps.min' hgaps_ne / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hpos : 0 < gaps.min' hgaps_ne := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        have := ha_strict (show u.castSucc < u.succ by rw [Fin.lt_def]; simp)
        linarith
      · rcases Finset.mem_image.mp h2 with ⟨up, hup, rfl⟩
        have := (Finset.mem_filter.mp hup).2
        linarith
    linarith
  have hε_lt_slab : ∀ u : Fin m, a u.castSucc + ε < a u.succ := by
    intro u
    have hmem : a u.succ - a u.castSucc ∈ gaps :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    have hle := Finset.min'_le gaps _ hmem
    dsimp [ε] at hε_pos ⊢; linarith
  have hε_lt_pts : ∀ u : Fin m, ∀ p ∈ S', a u.castSucc < p 0 → a u.castSucc + ε < p 0 := by
    intro u p hp hlt
    have hmem : p 0 - a u.castSucc ∈ gaps :=
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(u, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hp⟩, hlt⟩, rfl⟩)
    have hle := Finset.min'_le gaps _ hmem
    dsimp [ε] at hε_pos ⊢; linarith
  -- Choose vertical separation `D` strictly larger than all pairwise distances in `S'`.
  let D : ℝ := 1 + ∑ p ∈ S', ∑ q ∈ S', dist p q
  let Y : ℝ := 1 + ∑ p ∈ S', |p 1|
  have hD_pos : 0 < D := by
    dsimp [D]
    have : 0 ≤ ∑ p ∈ S', ∑ q ∈ S', dist p q :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    linarith
  have hY_ge : ∀ p ∈ S', |p 1| < Y := by
    intro p hp
    have h1 : |p 1| ≤ ∑ q ∈ S', |q 1| :=
      Finset.single_le_sum (f := fun q ↦ |q 1|) (fun _ _ ↦ abs_nonneg _) hp
    dsimp [Y]; linarith
  have hD_gt : ∀ p ∈ S', ∀ q ∈ S', dist p q < D := by
    intro p hp q hq
    have h1 : dist p q ≤ ∑ q' ∈ S', dist p q' :=
      Finset.single_le_sum (f := fun q' ↦ dist p q') (fun _ _ ↦ dist_nonneg) hq
    have h2 : ∑ q' ∈ S', dist p q' ≤ ∑ p' ∈ S', ∑ q' ∈ S', dist p' q' :=
      Finset.single_le_sum (f := fun p' ↦ ∑ q' ∈ S', dist p' q')
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) hp
    dsimp [D]; linarith
  -- Extra filler points in each slab `u : Fin m`.
  let extra (u : Fin m) : ℕ :=
    if u.val < m' then blockSize n m u.val - blockSize n' m' u.val
    else blockSize n m u.val
  let fPt (u : Fin m) (t : ℕ) : Point 2 :=
    pt2 (a u.castSucc + ε * ((t : ℝ) + 1) / ((n : ℝ) + 2))
      (Y + (((u.val * (n + 1) + t + 1 : ℕ) : ℝ)) * (2 * D + 2))
  let F : Finset (Fin m × ℕ) :=
    Finset.univ.biUnion fun u : Fin m ↦ (Finset.range (extra u)).image fun t ↦ (u, t)
  let PF : Finset (Point 2) := F.image fun ut ↦ fPt ut.1 ut.2
  let S : Finset (Point 2) := S' ∪ PF
  -- Bounds on filler points.
  have hextra_le : ∀ u : Fin m, extra u ≤ n := by
    intro u
    have hble : blockSize n m u.val ≤ n := by
      have hsum : blockSize n m u.val ≤ ∑ k ∈ Finset.range m, blockSize n m k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr u.isLt)
      rw [sum_blockSize, Nat.mul_div_right n (by omega)] at hsum
      exact hsum
    dsimp [extra]; split_ifs <;> omega
  have hf_x : ∀ ut ∈ F, a ut.1.castSucc < (fPt ut.1 ut.2) 0 ∧
      (fPt ut.1 ut.2) 0 < a ut.1.castSucc + ε := by
    intro ⟨u, t⟩ hut
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq] at hut
    rcases hut with ⟨u', t', ht', hu', ht''⟩
    subst hu'; subst ht''
    have ht_lt : t' < n := lt_of_lt_of_le ht' (hextra_le u')
    have htR : (t' : ℝ) + 1 < (n : ℝ) + 2 := by exact_mod_cast (by omega : t' + 1 < n + 2)
    have h1 : 0 < ε * ((t' : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have h2 : ε * ((t' : ℝ) + 1) / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      nlinarith
    simp only [fPt, pt2_zero]; constructor <;> linarith
  -- Every point of `S'` lies inside `(a' 0, a' m') = (a 0, a m')`.
  have hS'_in_open : ∀ p ∈ S', ∃ u : Fin m',
      p ∈ slabPointsOpen (by omega : 0 < 2) S' (a' u.castSucc) (a' u.succ) := by
    have hdisj : ∀ k₁ k₂ : Fin m', k₁ ≠ k₂ →
        Disjoint (slabPointsOpen (by omega : 0 < 2) S' (a' k₁.castSucc) (a' k₁.succ))
          (slabPointsOpen (by omega : 0 < 2) S' (a' k₂.castSucc) (a' k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen (by omega)).mp hp₁ with ⟨_, h1l, h1r⟩
      rcases (mem_slabPointsOpen (by omega)).mp hp₂ with ⟨_, h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a' k₁.succ ≤ a' k₂.castSucc :=
          ha'.1.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      · have : a' k₂.succ ≤ a' k₁.castSucc :=
          ha'.1.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
    have hunion : Finset.univ.biUnion (fun k : Fin m' ↦
        slabPointsOpen (by omega : 0 < 2) S' (a' k.castSucc) (a' k.succ)) = S' := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
        exact ((mem_slabPointsOpen (by omega)).mp hpk).1
      · rw [Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne]
        simp_rw [ha'.2]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize S'.card m' k) m', sum_blockSize,
          Nat.mul_div_right _ (by omega)]
    intro p hp
    rw [← hunion, Finset.mem_biUnion] at hp
    rcases hp with ⟨u, _, hpu⟩
    exact ⟨u, hpu⟩
  -- Distinct first coordinates on `S = S' ∪ PF`.
  have hf_ne_S' : ∀ ut ∈ F, ∀ p ∈ S', (fPt ut.1 ut.2) 0 ≠ p 0 := by
    intro ⟨u, t⟩ hut p hp heq
    have hfx := hf_x (u, t) hut
    have hlt : a u.castSucc < p 0 := heq ▸ hfx.1
    have hgt := hε_lt_pts u p hp hlt
    linarith
  have hf_x_inj : ∀ a₁ ∈ F, ∀ a₂ ∈ F, (fPt a₁.1 a₁.2) 0 = (fPt a₂.1 a₂.2) 0 → a₁ = a₂ := by
    intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ heq
    have hb1 := hf_x (u₁, t₁) h₁
    have hb2 := hf_x (u₂, t₂) h₂
    have hu : u₁ = u₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : a u₁.succ ≤ a u₂.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        have := hε_lt_slab u₁
        linarith
      · have hle : a u₂.succ ≤ a u₁.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        have := hε_lt_slab u₂
        linarith
    subst hu
    simp only [fPt, pt2_zero] at heq
    have h1 : ε * ((t₁ : ℝ) + 1) / ((n : ℝ) + 2) = ε * ((t₂ : ℝ) + 1) / ((n : ℝ) + 2) := by
      linarith
    have h2 : ε * ((t₁ : ℝ) + 1) = ε * ((t₂ : ℝ) + 1) :=
      (div_left_inj₀ (by positivity : ((n : ℝ) + 2) ≠ 0)).mp h1
    have h3 : (t₁ : ℝ) + 1 = (t₂ : ℝ) + 1 := mul_left_cancel₀ (ne_of_gt hε_pos) h2
    exact Prod.ext rfl (by exact_mod_cast (by linarith : (t₁ : ℝ) = (t₂ : ℝ)))
  have hS_dfc : DistinctFirstCoord (by omega : 0 < 2) S := by
    intro p hp q hq hpq heq
    rcases Finset.mem_union.mp hp with hp' | hpF <;> rcases Finset.mem_union.mp hq with hq' | hqF
    · exact hgp'.1 p hp' q hq' hpq heq
    · rcases Finset.mem_image.mp hqF with ⟨ut, hut, rfl⟩
      exact hf_ne_S' ut hut p hp' (by simpa [firstCoord_eq_coord] using heq.symm)
    · rcases Finset.mem_image.mp hpF with ⟨ut, hut, rfl⟩
      exact hf_ne_S' ut hut q hq' (by simpa [firstCoord_eq_coord] using heq)
    · rcases Finset.mem_image.mp hpF with ⟨ut₁, hut₁, rfl⟩
      rcases Finset.mem_image.mp hqF with ⟨ut₂, hut₂, rfl⟩
      exact hpq (congrArg (fun x : Fin m × ℕ ↦ fPt x.1 x.2)
        (hf_x_inj ut₁ hut₁ ut₂ hut₂ (by simpa [firstCoord_eq_coord] using heq)))
  -- Count points in each unit slab `(a u, a (u + 1))`.
  have hslab_card : ∀ u : Fin m,
      (slabPointsOpen (by omega : 0 < 2) S (a u.castSucc) (a u.succ)).card =
        blockSize n m u.val := by
    intro u
    let S'u := slabPointsOpen (by omega : 0 < 2) S' (a u.castSucc) (a u.succ)
    let PFu := (Finset.range (extra u)).image fun t ↦ fPt u t
    have hEq : slabPointsOpen (by omega : 0 < 2) S (a u.castSucc) (a u.succ) = S'u ∪ PFu := by
      ext z
      simp only [mem_slabPointsOpen, S, S'u, PFu, PF, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      constructor
      · rintro ⟨hzS' | ⟨⟨u', t⟩, hut, rfl⟩, h1, h2⟩
        · exact Or.inl ⟨hzS', h1, h2⟩
        · right
          have hfx := hf_x (u', t) hut
          dsimp only at hfx
          have h1' : a u.castSucc < (fPt u' t) 0 := by simpa [firstCoord_eq_coord] using h1
          have h2' : (fPt u' t) 0 < a u.succ := by simpa [firstCoord_eq_coord] using h2
          have huEq : u' = u := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : a u'.succ ≤ a u.castSucc :=
                ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
              have := hε_lt_slab u'; linarith
            · have hle : a u.succ ≤ a u'.castSucc :=
                ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
              linarith
          subst huEq
          simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range, Prod.mk.injEq] at hut
          rcases hut with ⟨u'', t', ht', hu'', ht''⟩
          subst hu''; subst ht''
          exact ⟨t', ht', rfl⟩
      · rintro (⟨hzS', h1, h2⟩ | ⟨t, ht, rfl⟩)
        · exact ⟨Or.inl hzS', h1, h2⟩
        · have hut : (u, t) ∈ F := by
            simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_range]
            exact ⟨u, t, ht, rfl⟩
          have hfx := hf_x (u, t) hut
          dsimp only at hfx
          have hlt := hε_lt_slab u
          refine ⟨Or.inr ⟨(u, t), hut, rfl⟩, by simpa [firstCoord_eq_coord] using hfx.1, ?_⟩
          change (fPt u t) 0 < a u.succ
          linarith
    rw [hEq]
    have hdisj : Disjoint S'u PFu := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz2 with ⟨t, ht, rfl⟩
      have hut : (u, t) ∈ F := by
        simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        exact ⟨u, t, Finset.mem_range.mp ht, rfl⟩
      exact hf_ne_S' (u, t) hut (fPt u t) ((mem_slabPointsOpen (by omega)).mp hz1).1 rfl
    rw [Finset.card_union_of_disjoint hdisj]
    have hcPFu : PFu.card = extra u := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : (u, t₁) ∈ F := by
          simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range]
          exact ⟨u, t₁, Finset.mem_range.mp ht₁, rfl⟩
        have h2 : (u, t₂) ∈ F := by
          simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_range]
          exact ⟨u, t₂, Finset.mem_range.mp ht₂, rfl⟩
        exact congrArg Prod.snd (hf_x_inj (u, t₁) h1 (u, t₂) h2
          (congrArg (fun p : Point 2 ↦ p 0) heq))
    rw [hcPFu]
    by_cases hu : u.val < m'
    · have hS'u : S'u.card = blockSize n' m' u.val := by
        have h1 : a u.castSucc = a' (⟨u.val, hu⟩ : Fin m').castSucc :=
          ha_eq (⟨u.val, hu⟩ : Fin m').castSucc
        have h2 : a u.succ = a' (⟨u.val, hu⟩ : Fin m').succ :=
          ha_eq (⟨u.val, hu⟩ : Fin m').succ
        dsimp [S'u]
        rw [h1, h2, ha'.2 ⟨u.val, hu⟩, hcardS']
      have hbl := hblock u.val hu
      dsimp [extra]; rw [ite_eq_left hu, hS'u]; omega
    · have hS'u : S'u = ∅ := by
        ext z
        simp only [S'u, mem_slabPointsOpen, Finset.notMem_empty, iff_false, not_and]
        intro hzS' h1 _
        obtain ⟨v, hv⟩ := hS'_in_open z hzS'
        rcases (mem_slabPointsOpen (by omega)).mp hv with ⟨_, _, hv2⟩
        have hle1 : a' v.succ ≤ a' ⟨m', by omega⟩ :=
          ha'.1.monotone (by rw [Fin.le_def]; simp)
        have hle2 : a' ⟨m', by omega⟩ ≤ a u.castSucc := by
          rw [← ha_eq ⟨m', by omega⟩]
          exact ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      dsimp [extra]; rw [ite_eq_right hu, hS'u]; simp
  have hS_card : S.card = n := by
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        Disjoint (slabPointsOpen (by omega : 0 < 2) S (a k₁.castSucc) (a k₁.succ))
          (slabPointsOpen (by omega : 0 < 2) S (a k₂.castSucc) (a k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen (by omega)).mp hp₁ with ⟨_, h1l, h1r⟩
      rcases (mem_slabPointsOpen (by omega)).mp hp₂ with ⟨_, h2l, h2r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a k₁.succ ≤ a k₂.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
      · have : a k₂.succ ≤ a k₁.castSucc :=
          ha_strict.monotone (by rw [Fin.le_def]; simp; omega)
        linarith
    have hunion : Finset.univ.biUnion
        (fun k : Fin m ↦ slabPointsOpen (by omega : 0 < 2) S (a k.castSucc) (a k.succ)) = S := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_slabPointsOpen]
      constructor
      · rintro ⟨_, hzS, _, _⟩; exact hzS
      · intro hzS
        rcases Finset.mem_union.mp hzS with hzS' | hzF
        · obtain ⟨u, hu⟩ := hS'_in_open z hzS'
          rcases (mem_slabPointsOpen (by omega)).mp hu with ⟨_, h1, h2⟩
          refine ⟨⟨u.val, by omega⟩, Finset.mem_union_left _ hzS', ?_, ?_⟩
          · change a ⟨u.castSucc.val, _⟩ < firstCoord _ z
            rw [ha_eq u.castSucc]; exact h1
          · change firstCoord _ z < a ⟨u.succ.val, _⟩
            rw [ha_eq u.succ]; exact h2
        · rcases Finset.mem_image.mp hzF with ⟨⟨u, t⟩, hut, rfl⟩
          have hfx := hf_x (u, t) hut
          dsimp only at hfx
          have hlt := hε_lt_slab u
          refine ⟨u, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hut),
            by simpa [firstCoord_eq_coord] using hfx.1, ?_⟩
          change (fPt u t) 0 < a u.succ
          linarith
    rw [← hunion, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne]
    simp_rw [hslab_card]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize n m k) m, sum_blockSize,
      Nat.mul_div_right n (by omega)]
  have ha_part : IsSlabPartition (by omega : 0 < 2) S m a :=
    ⟨ha_strict, fun u ↦ by rw [hslab_card u, hS_card]⟩
  -- Every pair in `A(S', m')` remains the strictly unique closest pair in the same slab of `S`.
  have hdist_filler_S' : ∀ ut ∈ F, ∀ p ∈ S', D < dist (fPt ut.1 ut.2) p := by
    intro ⟨u, t⟩ _ p hp
    have hY := hY_ge p hp
    have h1 : 1 ≤ ((u.val * (n + 1) + t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega :
      1 ≤ u.val * (n + 1) + t + 1)
    have hp1 : p 1 ≤ Y := le_of_lt (lt_of_le_of_lt (le_abs_self _) hY)
    have hge : |(fPt u t) 1 - p 1| ≤ dist (fPt u t) p := abs_sub_one_le_dist (fPt u t) p
    have hsub : D < (fPt u t) 1 - p 1 := by simp only [fPt, pt2_one]; nlinarith
    have := le_abs_self ((fPt u t) 1 - p 1)
    linarith
  have hdist_filler_filler : ∀ a₁ ∈ F, ∀ a₂ ∈ F, a₁ ≠ a₂ →
      D < dist (fPt a₁.1 a₁.2) (fPt a₂.1 a₂.2) := by
    intro ⟨u₁, t₁⟩ h₁ ⟨u₂, t₂⟩ h₂ hne
    have ht1 : t₁ < n + 1 := by
      simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq] at h₁
      rcases h₁ with ⟨u₁', t', ht', hu₁', ht''⟩
      subst hu₁'; subst ht''
      exact lt_of_lt_of_le ht' (le_trans (hextra_le u₁') (Nat.le_succ n))
    have ht2 : t₂ < n + 1 := by
      simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq] at h₂
      rcases h₂ with ⟨u₂', t', ht', hu₂', ht''⟩
      subst hu₂'; subst ht''
      exact lt_of_lt_of_le ht' (le_trans (hextra_le u₂') (Nat.le_succ n))
    have hidx_ne : u₁.val * (n + 1) + t₁ + 1 ≠ u₂.val * (n + 1) + t₂ + 1 := by
      intro heq
      have h12 : u₁.val * (n + 1) + t₁ = u₂.val * (n + 1) + t₂ := by omega
      have hq1 : (u₁.val * (n + 1) + t₁) / (n + 1) = u₁.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt ht1, add_zero]
      have hq2 : (u₂.val * (n + 1) + t₂) / (n + 1) = u₂.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt ht2, add_zero]
      have hu : u₁ = u₂ := Fin.ext (by rw [← hq1, ← hq2, h12])
      subst hu
      exact hne (Prod.ext rfl (by omega))
    have hge : |(fPt u₁ t₁) 1 - (fPt u₂ t₂) 1| ≤ dist (fPt u₁ t₁) (fPt u₂ t₂) :=
      abs_sub_one_le_dist (fPt u₁ t₁) (fPt u₂ t₂)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · have h1 : ((u₁.val * (n + 1) + t₁ + 1 : ℕ) : ℝ) + 1 ≤
          ((u₂.val * (n + 1) + t₂ + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      have hdiff : 2 * D + 2 ≤ (fPt u₂ t₂) 1 - (fPt u₁ t₁) 1 := by
        simp only [fPt, pt2_one]; nlinarith
      have habs : (fPt u₂ t₂) 1 - (fPt u₁ t₁) 1 ≤ |(fPt u₁ t₁) 1 - (fPt u₂ t₂) 1| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · have h1 : ((u₂.val * (n + 1) + t₂ + 1 : ℕ) : ℝ) + 1 ≤
          ((u₁.val * (n + 1) + t₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hgt
      have hdiff : 2 * D + 2 ≤ (fPt u₁ t₁) 1 - (fPt u₂ t₂) 1 := by
        simp only [fPt, pt2_one]; nlinarith
      have habs : (fPt u₁ t₁) 1 - (fPt u₂ t₂) 1 ≤ |(fPt u₁ t₁) 1 - (fPt u₂ t₂) 1| := le_abs_self _
      linarith
  have hW_spec : ∀ e ∈ slabClosestPairs (by omega : 0 < 2) S' m',
      ∃ (i j : Fin (m + 1)), i < j ∧
      ∃ p ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
      ∃ q ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
        p ≠ q ∧ e = s(p, q) ∧
        ∀ u ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
        ∀ v ∈ slabPoints (by omega : 0 < 2) S (a i) (a j),
          u ≠ v → s(u, v) ≠ s(p, q) → dist p q < dist u v := by
    intro e he
    rw [slabClosestPairs_eq_with (by omega) hgp'.1 hm' ha', mem_slabClosestPairsWith] at he
    rcases he with ⟨i, j, hij, hcp⟩
    rcases (slabClosestPair_eq_some_iff (by omega)).mp hcp with ⟨p, hp, q, hq, hpq, rfl, hmin⟩
    rcases (mem_slabPoints (by omega)).mp hp with ⟨hpS', hp1, hp2⟩
    rcases (mem_slabPoints (by omega)).mp hq with ⟨hqS', hq1, hq2⟩
    let i' : Fin (m + 1) := ⟨i.val, by omega⟩
    let j' : Fin (m + 1) := ⟨j.val, by omega⟩
    have hi' : a i' = a' i := ha_eq i
    have hj' : a j' = a' j := ha_eq j
    refine ⟨i', j', by rw [Fin.lt_def]; exact hij,
      p, (mem_slabPoints (by omega)).mpr ⟨Finset.mem_union_left _ hpS', hi' ▸ hp1, hj' ▸ hp2⟩,
      q, (mem_slabPoints (by omega)).mpr ⟨Finset.mem_union_left _ hqS', hi' ▸ hq1, hj' ▸ hq2⟩,
      hpq, rfl, ?_⟩
    intro u hu v hv huv hne
    rcases (mem_slabPoints (by omega)).mp hu with ⟨huS, hu1, hu2⟩
    rcases (mem_slabPoints (by omega)).mp hv with ⟨hvS, hv1, hv2⟩
    have hdpq : dist p q < D := hD_gt p hpS' q hqS'
    rcases Finset.mem_union.mp huS with huS' | huF <;>
      rcases Finset.mem_union.mp hvS with hvS' | hvF
    · exact hmin u ((mem_slabPoints (by omega)).mpr ⟨huS', hi' ▸ hu1, hj' ▸ hu2⟩)
        v ((mem_slabPoints (by omega)).mpr ⟨hvS', hi' ▸ hv1, hj' ▸ hv2⟩) huv hne
    · rcases Finset.mem_image.mp hvF with ⟨ut, hut, rfl⟩
      have := hdist_filler_S' ut hut u huS'
      rw [dist_comm] at this; linarith
    · rcases Finset.mem_image.mp huF with ⟨ut, hut, rfl⟩
      have := hdist_filler_S' ut hut v hvS'; linarith
    · rcases Finset.mem_image.mp huF with ⟨ut₁, hut₁, rfl⟩
      rcases Finset.mem_image.mp hvF with ⟨ut₂, hut₂, rfl⟩
      have hne_ut : ut₁ ≠ ut₂ := fun h ↦ huv (by rw [h])
      have := hdist_filler_filler ut₁ hut₁ ut₂ hut₂ hne_ut; linarith
  have hge := exists_generalPosition_card_slabClosestPairs_ge hS_dfc hm ha_part
    (slabClosestPairs (by omega : 0 < 2) S' m') hW_spec
  rw [hmaxEq, hS_card] at hge
  exact hge

/-- General `m ≤ C * √n` lower bound (`main.tex:269, 571-605`): for any `C > 0`, there exists
`c > 0` such that for all `2 ≤ n` and `1 ≤ m ≤ n` with `m ≤ C * √n`,
`c * m^2 ≤ f_2(n, m)`. -/
theorem lower_bound_small_m {C : ℝ} (_hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ n m : ℕ, 2 ≤ n → 1 ≤ m → m ≤ n → (m : ℝ) ≤ C * Real.sqrt n →
      c * (m : ℝ) ^ 2 ≤ (maxClosestPairs 2 (by omega) n m : ℝ) := by
  let K : ℕ := Nat.ceil C + 1
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hCK : C ≤ (K : ℝ) := le_trans (Nat.le_ceil C) (by dsimp [K]; push_cast; linarith)
  refine ⟨1 / (32 * (K : ℝ) ^ 4), by positivity, fun n m hn hm _hmn hmC ↦ ?_⟩
  have hm2_le : m ^ 2 ≤ K ^ 2 * n := by
    have h1 : (m : ℝ) ≤ (K : ℝ) * Real.sqrt n :=
      le_trans hmC (mul_le_mul_of_nonneg_right hCK (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg m) h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h2
    exact_mod_cast h2
  by_cases hsm : m * (m + 1) ≤ n
  · rw [theorem_smid_set hm hsm]
    have hch : m ^ 2 ≤ 2 * (m + 1).choose 2 := by
      rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
      have hev : 2 ∣ (m + 1) * m := by
        rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      have hmul : 2 * ((m + 1) * m / 2) = (m + 1) * m := Nat.mul_div_cancel' hev
      nlinarith
    have hchR : (m : ℝ) ^ 2 ≤ 2 * ((m + 1).choose 2 : ℝ) := by exact_mod_cast hch
    have hK4 : (1 : ℝ) ≤ (K : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hK1)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · by_cases hsmall : m < 2 * K ^ 2
    · have h1 : (1 : ℝ) ≤ (maxClosestPairs 2 (by omega) n m : ℝ) := by
        exact_mod_cast one_le_maxClosestPairs (by omega : 0 < 2) hn hm
      have hmR : (m : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by exact_mod_cast le_of_lt hsmall
      have hm2R : (m : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 4 := by nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    · push Not at hsmall
      set m' : ℕ := m / (2 * K ^ 2)
      have hm'_pos : 1 ≤ m' := Nat.div_pos hsmall (by positivity)
      have hm'_le : m' ≤ m := Nat.div_le_self m _
      have h2m'K2 : 2 * m' * K ^ 2 ≤ m := by
        have h1 : m' * (2 * K ^ 2) ≤ m := Nat.div_mul_le_self m (2 * K ^ 2)
        linarith
      have hm'_ge : m ≤ 4 * K ^ 2 * m' := by
        have hdiv := Nat.div_add_mod m (2 * K ^ 2)
        have hmod := Nat.mod_lt m (show 0 < 2 * K ^ 2 by positivity)
        have hcomm : 2 * K ^ 2 * m' = 2 * K ^ 2 * (m / (2 * K ^ 2)) := rfl
        nlinarith
      set n' : ℕ := m' * (m' + 1)
      have hblock : ∀ u : ℕ, u < m' → blockSize n' m' u ≤ blockSize n m u := by
        intro u _
        have h1 : blockSize n' m' u = m' + 1 := by
          rw [blockSize_eq_div_of_dvd (by omega) ⟨m' + 1, rfl⟩]
          exact Nat.mul_div_right (m' + 1) (by omega)
        rw [h1]
        have h2 : (m' + 1) * m ≤ n := by
          have hstep1 : (m' + 1) * K ^ 2 ≤ m := by nlinarith
          have hstep2 : (m' + 1) * m * K ^ 2 ≤ m ^ 2 := by nlinarith
          have hK2pos : 0 < K ^ 2 := by positivity
          have hstep3 : (m' + 1) * m * K ^ 2 ≤ n * K ^ 2 := by linarith
          exact Nat.le_of_mul_le_mul_right hstep3 hK2pos
        have h3 : m' + 1 ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).mpr h2
        exact le_trans h3 div_le_blockSize
      have hmono := maxClosestPairs_mono_of_slab_le hm'_pos hm'_le hblock
      rw [theorem_smid_set hm'_pos le_rfl] at hmono
      have hch : m' ^ 2 ≤ 2 * (m' + 1).choose 2 := by
        rw [Nat.choose_two_right]; simp only [Nat.add_sub_cancel]
        have hev : 2 ∣ (m' + 1) * m' := by
          rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self m').two_dvd
        have hmul : 2 * ((m' + 1) * m' / 2) = (m' + 1) * m' := Nat.mul_div_cancel' hev
        nlinarith
      have hmonoR : ((m' + 1).choose 2 : ℝ) ≤ (maxClosestPairs 2 (by omega) n m : ℝ) := by
        exact_mod_cast hmono
      have hchR : (m' : ℝ) ^ 2 ≤ 2 * ((m' + 1).choose 2 : ℝ) := by exact_mod_cast hch
      have hm_leR : (m : ℝ) ≤ 4 * (K : ℝ) ^ 2 * (m' : ℝ) := by exact_mod_cast hm'_ge
      have hm2_leR : (m : ℝ) ^ 2 ≤ 16 * (K : ℝ) ^ 4 * (m' : ℝ) ^ 2 := by nlinarith
      have hstep : (m : ℝ) ^ 2 ≤ 32 * (K : ℝ) ^ 4 * ((m' + 1).choose 2 : ℝ) := by
        have hK4 : (0 : ℝ) ≤ (K : ℝ) ^ 4 := by positivity
        nlinarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hK4 : (0 : ℝ) ≤ (K : ℝ) ^ 4 := by positivity
      nlinarith

/-- **Corollary (`main.tex:571-605`)**:
For sufficiently large positive integers `n` and `m` with `n < m * (m + 1)` and `m ≤ 3 * √n`,
`f_2(n, m) = Ω(m^2)`. -/
theorem corollary_small_m :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n m : ℕ, N₀ ≤ n → 1 ≤ m →
      n < m * (m + 1) → (m : ℝ) ≤ 3 * Real.sqrt n →
      c * (m : ℝ) ^ 2 ≤ (maxClosestPairs 2 (by omega) n m : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := lower_bound_small_m (C := 3) (by norm_num)
  refine ⟨c, hc, 9, fun n m hn hm _hnm hm3 ↦ ?_⟩
  have hmn : m ≤ n := by
    have hsq : Real.sqrt n ≤ (n : ℝ) / 3 := by
      have hnR : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) ≤ ((n : ℝ) / 3) ^ 2 := by nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have : (m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  exact hbound n m (by omega) hm hmn hm3

end Papers.arxiv_2502_17600
