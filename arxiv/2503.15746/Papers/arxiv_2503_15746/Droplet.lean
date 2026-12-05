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

public import Papers.arxiv_2503_15746.VertAugFinal

/-!
# Polluted Modified Bootstrap Percolation: Finite Droplet Diameter Bound

This module proves the deterministic Aizenman–Lebowitz / droplet-merging bound required in
Section 2 (`main.tex:498-501`, `514-518`):
- `GridRect`, its semi-perimeter `GridRect.semiPerim`, and rectangle merging `GridRect.merge`
  under either standard nearest-neighbor interaction (`gap_x ≤ 1 ∧ gap_y ≤ 1`) or vertical-pair
  augmented bridge interaction (`gap_x ≤ 0 ∧ gap_y ≤ 2`).
- `exists_square_six_occupied_of_vertAug_diam_ge_nine`: if all occupied sites of `ξ` lie in a
  finite set `Ω` (`∀ w ∉ Ω, ξ w = .closed`) and `{v | mbpVertAugFinal ξ v = .occupied}`
  contains a `gridGraphZ2`-connected pair `u, v` with `9 ≤ lInfDistZ2 u v`, then there exists a
  `19 × 19` lattice square containing at least `6` initially occupied sites of `ξ`.
- `exists_square_six_occupied_of_diam_ge_nine`: the corresponding bound for `mbpFinal ξ`.
-/

public section

namespace Papers.arxiv_2503_15746

open Combinatorics.Grid

private structure GridRect where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  hx : x0 ≤ x1
  hy : y0 ≤ y1
  deriving DecidableEq

namespace GridRect

private def singleton (w : ℤ × ℤ) : GridRect :=
  ⟨w.1, w.1, w.2, w.2, le_rfl, le_rfl⟩

private def width (R : GridRect) : ℕ :=
  (R.x1 - R.x0 + 1).toNat

private def height (R : GridRect) : ℕ :=
  (R.y1 - R.y0 + 1).toNat

private def semiPerim (R : GridRect) : ℕ :=
  R.width + R.height

private def toFinset (R : GridRect) : Finset (ℤ × ℤ) :=
  rectFinset R.x0 R.y0 R.width R.height

private def toSet (R : GridRect) : Set (ℤ × ℤ) :=
  {w | R.x0 ≤ w.1 ∧ w.1 ≤ R.x1 ∧ R.y0 ≤ w.2 ∧ w.2 ≤ R.y1}

private lemma width_pos (R : GridRect) : 1 ≤ R.width := by
  have := R.hx; simp only [width]; omega

private lemma height_pos (R : GridRect) : 1 ≤ R.height := by
  have := R.hy; simp only [height]; omega

private lemma mem_toFinset_iff {R : GridRect} {w : ℤ × ℤ} :
    w ∈ R.toFinset ↔ R.x0 ≤ w.1 ∧ w.1 ≤ R.x1 ∧ R.y0 ≤ w.2 ∧ w.2 ≤ R.y1 := by
  have hx := R.hx; have hy := R.hy
  simp only [toFinset, mem_rectFinset_iff, width, height]
  omega

private lemma mem_toSet_iff {R : GridRect} {w : ℤ × ℤ} :
    w ∈ R.toSet ↔ R.x0 ≤ w.1 ∧ w.1 ≤ R.x1 ∧ R.y0 ≤ w.2 ∧ w.2 ≤ R.y1 := by rfl

private lemma mem_singleton_toFinset {u w : ℤ × ℤ} (huw : u = w) :
    u ∈ (singleton w).toFinset := by
  subst huw; simp [mem_toFinset_iff, singleton]

private def merge (R₁ R₂ : GridRect) : GridRect :=
  ⟨min R₁.x0 R₂.x0, max R₁.x1 R₂.x1, min R₁.y0 R₂.y0, max R₁.y1 R₂.y1,
    le_trans (min_le_left _ _) (le_trans R₁.hx (le_max_left _ _)),
    le_trans (min_le_left _ _) (le_trans R₁.hy (le_max_left _ _))⟩

private lemma toFinset_subset_merge_left (R₁ R₂ : GridRect) :
    R₁.toFinset ⊆ (R₁.merge R₂).toFinset := by
  intro w hw
  rw [mem_toFinset_iff] at hw ⊢
  refine ⟨le_trans (min_le_left _ _) hw.1, le_trans hw.2.1 (le_max_left _ _),
    le_trans (min_le_left _ _) hw.2.2.1, le_trans hw.2.2.2 (le_max_left _ _)⟩

private lemma toFinset_subset_merge_right (R₁ R₂ : GridRect) :
    R₂.toFinset ⊆ (R₁.merge R₂).toFinset := by
  intro w hw
  rw [mem_toFinset_iff] at hw ⊢
  refine ⟨le_trans (min_le_right _ _) hw.1, le_trans hw.2.1 (le_max_right _ _),
    le_trans (min_le_right _ _) hw.2.2.1, le_trans hw.2.2.2 (le_max_right _ _)⟩

private lemma toFinset_subset_square_of_semiPerim_le {R : GridRect} (hsp : R.semiPerim ≤ 20) :
    R.toFinset ⊆ rectFinset R.x0 R.y0 19 19 := by
  have hw := R.width_pos; have hh := R.height_pos
  have hsp' : R.width + R.height ≤ 20 := hsp
  have h19 : R.width ≤ 19 ∧ R.height ≤ 19 := by omega
  intro w hw_mem
  rw [mem_toFinset_iff] at hw_mem
  rw [mem_rectFinset_iff]
  have hx := R.hx; have hy := R.hy
  simp only [width, height] at h19
  omega

private def CanMerge (R₁ R₂ : GridRect) : Prop :=
  (R₁.x0 ≤ R₂.x1 + 1 ∧ R₂.x0 ≤ R₁.x1 + 1 ∧ R₁.y0 ≤ R₂.y1 + 1 ∧ R₂.y0 ≤ R₁.y1 + 1) ∨
  (R₁.x0 ≤ R₂.x1 ∧ R₂.x0 ≤ R₁.x1 ∧ R₁.y0 ≤ R₂.y1 + 2 ∧ R₂.y0 ≤ R₁.y1 + 2)

private instance instDecidableCanMerge (R₁ R₂ : GridRect) : Decidable (CanMerge R₁ R₂) := by
  unfold CanMerge; infer_instance

private lemma canMerge_symm {R₁ R₂ : GridRect} (h : CanMerge R₁ R₂) : CanMerge R₂ R₁ := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h2, h1, h4, h3⟩
  · exact Or.inr ⟨h2, h1, h4, h3⟩

private lemma semiPerim_merge_le {R₁ R₂ : GridRect} (h : CanMerge R₁ R₂) :
    (R₁.merge R₂).semiPerim ≤ R₁.semiPerim + R₂.semiPerim := by
  have hx1 := R₁.hx; have hy1 := R₁.hy; have hx2 := R₂.hx; have hy2 := R₂.hy
  simp only [semiPerim, width, height, merge]
  rcases h with ⟨hx_a, hx_b, hy_a, hy_b⟩ | ⟨hx_a, hx_b, hy_a, hy_b⟩ <;> omega

private lemma lInfDistZ2_le_eight_of_semiPerim_le_ten {R : GridRect} (hsp : R.semiPerim ≤ 10)
    {u v : ℤ × ℤ} (hu : u ∈ R.toFinset) (hv : v ∈ R.toFinset) :
    lInfDistZ2 u v ≤ 8 := by
  rw [mem_toFinset_iff] at hu hv
  have hw := R.width_pos; have hh := R.height_pos
  have hsp' : R.width + R.height ≤ 10 := hsp
  have h9 : R.width ≤ 9 ∧ R.height ≤ 9 := by omega
  simp only [width, height] at h9
  have hx := R.hx; have hy := R.hy
  rw [lInfDistZ2_def]
  omega

end GridRect

private lemma exists_square_six_occupied_or_unmergeable {ξ : (ℤ × ℤ) → SiteState} :
    ∀ n : ℕ, ∀ L : List (GridRect × Finset (ℤ × ℤ)), L.length = n →
      (∀ p ∈ L, p.2.Nonempty) →
      (∀ p ∈ L, ∀ w ∈ p.2, ξ w = .occupied) →
      (∀ p ∈ L, p.2 ⊆ p.1.toFinset) →
      (∀ p ∈ L, p.1.semiPerim ≤ 2 * p.2.card) →
      L.Pairwise (fun a b ↦ Disjoint a.2 b.2) →
      (∀ p ∈ L, p.1.semiPerim ≤ 10) →
      (∀ w, ξ w = .occupied → ∃ p ∈ L, w ∈ p.2) →
      (∃ x₀ y₀ : ℤ, 6 ≤ ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card) ∨
      (∃ L' : List (GridRect × Finset (ℤ × ℤ)),
        (∀ p ∈ L', p.1.semiPerim ≤ 10) ∧
        (∀ w, ξ w = .occupied → ∃ p ∈ L', w ∈ p.1.toFinset) ∧
        (∀ i j : Fin L'.length, i ≠ j → ¬ GridRect.CanMerge (L'[i]).1 (L'[j]).1)) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hne hocc hsub hperim hdisj hsmall hcov
    by_cases hmerge : ∃ i j : Fin L.length, i.1 < j.1 ∧ GridRect.CanMerge (L[i]).1 (L[j]).1
    · rcases hmerge with ⟨i, j, hij, hcm⟩
      let p := L[i]
      let q := L[j]
      let R' := p.1.merge q.1
      let S' := p.2 ∪ q.2
      have hdisj_pq : Disjoint p.2 q.2 :=
        (List.pairwise_iff_getElem.mp hdisj) i.1 j.1 i.2 j.2 hij
      have hsp_le : R'.semiPerim ≤ p.1.semiPerim + q.1.semiPerim :=
        GridRect.semiPerim_merge_le hcm
      have hperim' : R'.semiPerim ≤ 2 * S'.card := by
        have hp_sp := hperim p (List.getElem_mem i.2)
        have hq_sp := hperim q (List.getElem_mem j.2)
        have hcard : S'.card = p.2.card + q.2.card := Finset.card_union_of_disjoint hdisj_pq
        omega
      by_cases hbig : 11 ≤ R'.semiPerim
      · left
        have hp10 := hsmall p (List.getElem_mem i.2)
        have hq10 := hsmall q (List.getElem_mem j.2)
        have hsp20 : R'.semiPerim ≤ 20 := by omega
        have h6 : 6 ≤ S'.card := by omega
        have hS'_sub : S' ⊆ R'.toFinset := Finset.union_subset
          ((hsub p (List.getElem_mem i.2)).trans (GridRect.toFinset_subset_merge_left p.1 q.1))
          ((hsub q (List.getElem_mem j.2)).trans (GridRect.toFinset_subset_merge_right p.1 q.1))
        have hS'_sq : S' ⊆ (rectFinset R'.x0 R'.y0 19 19).filter fun w ↦ ξ w = .occupied := by
          intro w hwS
          refine Finset.mem_filter.mpr ⟨GridRect.toFinset_subset_square_of_semiPerim_le hsp20
            (hS'_sub hwS), ?_⟩
          rcases Finset.mem_union.mp hwS with hw1 | hw2
          · exact hocc p (List.getElem_mem i.2) w hw1
          · exact hocc q (List.getElem_mem j.2) w hw2
        exact ⟨R'.x0, R'.y0, h6.trans (Finset.card_le_card hS'_sq)⟩
      · have hR'_10 : R'.semiPerim ≤ 10 := by omega
        let idxs : List (Fin L.length) :=
          (List.finRange L.length).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)
        let rest : List (GridRect × Finset (ℤ × ℤ)) := idxs.map fun k ↦ L[k]
        let L' := (R', S') :: rest
        have hnodup_idxs : idxs.Nodup := (List.nodup_finRange L.length).filter _
        have htoFinset_idxs : idxs.toFinset = (Finset.univ.erase j).erase i := by
          ext k
          simp only [idxs, List.mem_toFinset, List.mem_filter, List.mem_finRange,
            decide_eq_true_eq, true_and, Finset.mem_erase, Finset.mem_univ, and_true]
        have hij_ne : i ≠ j := Fin.ne_of_lt hij
        have hlen_idxs : idxs.length = L.length - 2 := by
          rw [← List.toFinset_card_of_nodup hnodup_idxs, htoFinset_idxs,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        have hL_ge2 : 2 ≤ L.length := by have := j.2; omega
        have hL'_lt : L'.length < n := by
          simp only [L', List.length_cons, rest, List.length_map, hlen_idxs, ← hlen]
          omega
        have hL_k_disj : ∀ a b : Fin L.length, a ≠ b → Disjoint (L[a]).2 (L[b]).2 := by
          intro a b hab
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hdisj) a.1 b.1 a.2 b.2 hlt
          · exact ((List.pairwise_iff_getElem.mp hdisj) b.1 a.1 b.2 a.2 hgt).symm
        have hmem_rest {x : GridRect × Finset (ℤ × ℤ)} (hx : x ∈ rest) :
            ∃ k : Fin L.length, k ≠ i ∧ k ≠ j ∧ L[k] = x := by
          rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
          have hk' := List.mem_filter.mp hk
          rw [decide_eq_true_eq] at hk'
          exact ⟨k, hk'.2.1, hk'.2.2, rfl⟩
        refine ih L'.length hL'_lt L' rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro x hx; rw [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact (hne p (List.getElem_mem i.2)).mono Finset.subset_union_left
          · obtain ⟨k, _, _, rfl⟩ := hmem_rest hx; exact hne _ (List.getElem_mem k.2)
        · intro x hx w hw; rw [List.mem_cons] at hx; rcases hx with rfl | hx
          · rcases Finset.mem_union.mp hw with hw1 | hw2
            · exact hocc p (List.getElem_mem i.2) w hw1
            · exact hocc q (List.getElem_mem j.2) w hw2
          · obtain ⟨k, _, _, rfl⟩ := hmem_rest hx; exact hocc _ (List.getElem_mem k.2) w hw
        · intro x hx; rw [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact Finset.union_subset
              ((hsub p (List.getElem_mem i.2)).trans (GridRect.toFinset_subset_merge_left p.1 q.1))
              ((hsub q (List.getElem_mem j.2)).trans (GridRect.toFinset_subset_merge_right p.1 q.1))
          · obtain ⟨k, _, _, rfl⟩ := hmem_rest hx; exact hsub _ (List.getElem_mem k.2)
        · intro x hx; rw [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact hperim'
          · obtain ⟨k, _, _, rfl⟩ := hmem_rest hx; exact hperim _ (List.getElem_mem k.2)
        · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ?_⟩
          · obtain ⟨k, hki, hkj, rfl⟩ := hmem_rest hx
            exact Finset.disjoint_union_left.mpr
              ⟨hL_k_disj i k hki.symm, hL_k_disj j k hkj.symm⟩
          · rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            have ha' : a < idxs.length := by simpa [rest] using ha
            have hb' : b < idxs.length := by simpa [rest] using hb
            have hne_idx : idxs[a] ≠ idxs[b] :=
              fun heq ↦ absurd (hnodup_idxs.getElem_inj_iff.mp heq) hab.ne
            simpa [rest] using hL_k_disj idxs[a] idxs[b] hne_idx
        · intro x hx; rw [List.mem_cons] at hx; rcases hx with rfl | hx
          · exact hR'_10
          · obtain ⟨k, _, _, rfl⟩ := hmem_rest hx; exact hsmall _ (List.getElem_mem k.2)
        · intro w hw_occ
          obtain ⟨r, hrL, hwr⟩ := hcov w hw_occ
          obtain ⟨k, _, hkr⟩ := List.mem_iff_getElem.mp hrL
          let kf : Fin L.length := ⟨k, ‹k < L.length›⟩
          by_cases hki : kf = i
          · refine ⟨(R', S'), List.mem_cons_self, Finset.mem_union_left _ ?_⟩
            simpa [p, ← hkr, ← hki] using hwr
          · by_cases hkj : kf = j
            · refine ⟨(R', S'), List.mem_cons_self, Finset.mem_union_right _ ?_⟩
              simpa [q, ← hkr, ← hkj] using hwr
            · refine ⟨L[kf], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kf, ?_, rfl⟩), ?_⟩
              · simp [idxs, hki, hkj]
              · simpa [← hkr] using hwr
    · right
      push Not at hmerge
      refine ⟨L, hsmall, fun w hw ↦ ?_, fun a b hab ↦ ?_⟩
      · obtain ⟨p, hpL, hwp⟩ := hcov w hw
        exact ⟨p, hpL, hsub p hpL hwp⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact hmerge a b hlt
        · exact fun hcm ↦ hmerge b a hgt (GridRect.canMerge_symm hcm)

/-- **Finite droplet bound (`\label{thm:ub}` droplet step, `main.tex:498-501`, `514-518`)**:
if `ξ` has finitely many initially occupied sites (contained in `Ω`), and `mbpVertAugFinal ξ` has
an occupied `gridGraphZ2`-connected component of $\ell^\infty$-diameter at least `9`, then some
`19 × 19` lattice square contains at least `6` initially occupied sites of `ξ`. -/
theorem exists_square_six_occupied_of_vertAug_diam_ge_nine (Ω : Finset (ℤ × ℤ))
    {ξ : (ℤ × ℤ) → SiteState} (hclosed : ∀ w ∉ Ω, ξ w = .closed)
    (hdiam : ∃ u v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧
          mbpVertAugFinal ξ a = .occupied ∧ mbpVertAugFinal ξ b = .occupied)
        u v ∧ 9 ≤ lInfDistZ2 u v) :
    ∃ x₀ y₀ : ℤ, 6 ≤ ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card := by
  classical
  let F₀ : Finset (ℤ × ℤ) := Ω.filter fun w ↦ ξ w = .occupied
  let L₀ : List (GridRect × Finset (ℤ × ℤ)) :=
    F₀.toList.map fun w ↦ (GridRect.singleton w, {w})
  have hF₀_mem {w : ℤ × ℤ} (hw : ξ w = .occupied) : w ∈ F₀ := by
    refine Finset.mem_filter.mpr ⟨?_, hw⟩
    by_contra hwΩ
    have hc := hclosed w hwΩ
    rw [hc] at hw
    exact absurd hw (by decide)
  have hres := exists_square_six_occupied_or_unmergeable L₀.length L₀ rfl
    (fun p hp ↦ by rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; simp)
    (fun p hp u hu ↦ by
      rcases List.mem_map.mp hp with ⟨w, hwL, rfl⟩
      rw [Finset.mem_singleton] at hu; subst hu
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hwL)).2)
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
      intro u hu
      exact GridRect.mem_singleton_toFinset (Finset.mem_singleton.mp hu))
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
      simp [GridRect.semiPerim, GridRect.width, GridRect.height, GridRect.singleton])
    (by
      rw [List.pairwise_map]
      refine (F₀.nodup_toList).imp fun {a b} hab ↦ ?_
      simp [hab])
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
      simp [GridRect.semiPerim, GridRect.width, GridRect.height, GridRect.singleton])
    (fun w hw ↦ ⟨(GridRect.singleton w, {w}),
      List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (hF₀_mem hw), rfl⟩, Finset.mem_singleton_self w⟩)
  rcases hres with ⟨x₀, y₀, hcard⟩ | ⟨L', hsmall', hcov', hno_merge⟩
  · exact ⟨x₀, y₀, hcard⟩
  · exfalso
    let S : Set (ℤ × ℤ) := ⋃ p ∈ L', (p.1.toFinset : Set (ℤ × ℤ))
    have hmem_S {w : ℤ × ℤ} : w ∈ S ↔ ∃ i : Fin L'.length, w ∈ (L'[i]).1.toFinset := by
      simp only [S, Set.mem_iUnion, Finset.mem_coe, exists_prop]
      constructor
      · rintro ⟨p, hp, hwp⟩
        obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨k, ‹k < L'.length›⟩, hwp⟩
      · rintro ⟨i, hwi⟩
        exact ⟨L'[i], List.getElem_mem i.2, hwi⟩
    have hocc_sub : {w | EventuallyVertAugOccupied ξ w} ⊆ S := by
      refine eventuallyVertAugOccupied_subset_of_closed (fun w hw ↦ ?_) (fun w _ hcond ↦ ?_)
      · obtain ⟨p, hp, hwp⟩ := hcov' w hw
        exact Set.mem_iUnion₂.mpr ⟨p, hp, hwp⟩
      · by_contra hwS
        rcases hcond with ⟨hH, hV⟩ | ⟨hS_mem, hN_mem⟩
        · obtain ⟨wH, hwx_eq, hwy_eq, hwH⟩ :
              ∃ wH : ℤ × ℤ, (wH.1 - w.1).natAbs = 1 ∧ wH.2 = w.2 ∧ wH ∈ S := by
            rcases hH with hL | hR
            · exact ⟨(w.1 - 1, w.2), by simp, rfl, hL⟩
            · exact ⟨(w.1 + 1, w.2), by simp, rfl, hR⟩
          obtain ⟨wV, hVx_eq, hVy_eq, hwV⟩ :
              ∃ wV : ℤ × ℤ, wV.1 = w.1 ∧ (wV.2 - w.2).natAbs = 1 ∧ wV ∈ S := by
            rcases hV with hD | hU
            · exact ⟨(w.1, w.2 - 1), rfl, by simp, hD⟩
            · exact ⟨(w.1, w.2 + 1), rfl, by simp, hU⟩
          obtain ⟨i, hi⟩ := hmem_S.mp hwH
          obtain ⟨j, hj⟩ := hmem_S.mp hwV
          rw [GridRect.mem_toFinset_iff] at hi hj
          have hij : i ≠ j := by
            intro h; subst h; rw [hwy_eq] at hi; rw [hVx_eq] at hj
            exact hwS (hmem_S.mpr ⟨i, GridRect.mem_toFinset_iff.mpr
              ⟨hj.1, hj.2.1, hi.2.2.1, hi.2.2.2⟩⟩)
          exact hno_merge i j hij (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
        · obtain ⟨i, hi⟩ := hmem_S.mp hS_mem
          obtain ⟨j, hj⟩ := hmem_S.mp hN_mem
          rw [GridRect.mem_toFinset_iff] at hi hj
          have hij : i ≠ j := by
            intro h; subst h
            exact hwS (hmem_S.mpr ⟨i, GridRect.mem_toFinset_iff.mpr
              ⟨hi.1, hi.2.1, by omega, by omega⟩⟩)
          exact hno_merge i j hij (Or.inr ⟨by omega, by omega, by omega, by omega⟩)
    rcases hdiam with ⟨u, v, huv, huv_dist⟩
    have hu_occ : mbpVertAugFinal ξ u = .occupied := by
      cases huv using Relation.ReflTransGen.head_induction_on with
      | refl => exfalso; simp at huv_dist
      | head hadj _ => exact hadj.2.1
    have hsame_rect : ∀ {a b : ℤ × ℤ},
        Relation.ReflTransGen
          (fun p q ↦ gridGraphZ2.Adj p q ∧
            mbpVertAugFinal ξ p = .occupied ∧ mbpVertAugFinal ξ q = .occupied) a b →
        ∀ i : Fin L'.length, a ∈ (L'[i]).1.toFinset → b ∈ (L'[i]).1.toFinset := by
      intro a b hab
      induction hab with
      | refl => intro i ha; exact ha
      | tail _ hbc ih =>
        intro i ha
        have hb := ih i ha
        obtain ⟨j, hj⟩ := hmem_S.mp (hocc_sub (mbpVertAugFinal_eq_occupied_iff.mp hbc.2.2))
        have hij : i = j := by
          by_contra hne
          have hadj := gridGraphZ2_adj.mp hbc.1
          rw [GridRect.mem_toFinset_iff] at hb hj
          exact hno_merge i j hne (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
        subst hij
        exact hj
    obtain ⟨i, hi_u⟩ := hmem_S.mp (hocc_sub (mbpVertAugFinal_eq_occupied_iff.mp hu_occ))
    have hi_v := hsame_rect huv i hi_u
    have hle8 := GridRect.lInfDistZ2_le_eight_of_semiPerim_le_ten
      (hsmall' L'[i] (List.getElem_mem i.2)) hi_u hi_v
    omega

/-- Standard-dynamics version of `exists_square_six_occupied_of_vertAug_diam_ge_nine`. -/
theorem exists_square_six_occupied_of_diam_ge_nine (Ω : Finset (ℤ × ℤ))
    {ξ : (ℤ × ℤ) → SiteState} (hclosed : ∀ w ∉ Ω, ξ w = .closed)
    (hdiam : ∃ u v : ℤ × ℤ,
      Relation.ReflTransGen
        (fun a b ↦ gridGraphZ2.Adj a b ∧ mbpFinal ξ a = .occupied ∧ mbpFinal ξ b = .occupied)
        u v ∧ 9 ≤ lInfDistZ2 u v) :
    ∃ x₀ y₀ : ℤ, 6 ≤ ((rectFinset x₀ y₀ 19 19).filter fun w ↦ ξ w = .occupied).card := by
  rcases hdiam with ⟨u, v, huv, huv_dist⟩
  have huv' : Relation.ReflTransGen
      (fun a b ↦ gridGraphZ2.Adj a b ∧
        mbpVertAugFinal ξ a = .occupied ∧ mbpVertAugFinal ξ b = .occupied) u v := by
    clear huv_dist
    induction huv with
    | refl => exact .refl
    | tail _ hab ih =>
      exact Relation.ReflTransGen.tail ih ⟨hab.1,
        SiteState.occupied_le_iff.mp (hab.2.1 ▸ mbpFinal_le_mbpVertAugFinal ξ _),
        SiteState.occupied_le_iff.mp (hab.2.2 ▸ mbpFinal_le_mbpVertAugFinal ξ _)⟩
  exact exists_square_six_occupied_of_vertAug_diam_ge_nine Ω hclosed ⟨u, v, huv', huv_dist⟩

end Papers.arxiv_2503_15746
