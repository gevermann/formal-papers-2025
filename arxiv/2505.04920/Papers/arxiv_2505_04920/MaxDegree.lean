module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.KSudoku
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Recoloring

/-!
# Maximum-Degree Characterization of Full-Order $k$-Sudoku Numbers (Theorem 3.1)

Formalization under standard Lean axioms of Theorem 3.1 of Manju S Nair, Aparna
Lakshmanan S., and S Arumugam, *The $k$-Sudoku Number of Graphs* (`arXiv:2505.04920v1`,
`k-sudoku_number.tex`, lines 212--221): greedy
$(\Delta(G) + 1)$-colorability and partial-coloring extension, neighborhood palette saturation in
the regime $1 \le k \le \Delta(G) + 1$, and the exact characterization
$\mathrm{sn}(G, k) = |V(G)| \iff k \ge \Delta(G) + 2$ on nonempty and connected finite simple
graphs.

## Main declarations

- `colorable_maxDegree_add_one`: every finite simple graph `G` is `(G.maxDegree + 1)`-colorable.
- `exists_coloring_card_image_neighborFinset_eq`: neighborhood palette saturation for
  `1 ≤ k ≤ G.maxDegree + 1`.
- `kSudokuNumber_eq_card_iff`: `G.kSudokuNumber k = Fintype.card V ↔ G.maxDegree + 2 ≤ k` on any
  nonempty finite simple graph `G`.
- `kSudokuNumber_eq_card_iff_of_connected`: `G.kSudokuNumber k = Fintype.card V ↔
  G.maxDegree + 2 ≤ k` on any connected finite simple graph `G` (Theorem 3.1).
- `chromaticSudokuNumber_lt_card_of_nonempty`: `G.chromaticSudokuNumber < Fintype.card V` on any
  nonempty finite simple graph `G`.
- Witnesses: `kSudokuNumber_cycleGraph_three`, `chromaticSudokuNumber_cycleGraph_three`,
  `kSudokuNumber_cycleGraph_three_four`.

## Source correspondence

Corresponds to Theorem 3.1 (`\label{thm1}`, lines 212--221) of
`k-sudoku_number.tex` (`arXiv:2505.04920v1`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2505_04920

open SimpleGraph

/-! ### 1. Greedy Extension, Neighborhood Palette Saturation, and Theorem 3.1 -/

section MaxDegreeCharacterization

private lemma isExtendablePartialColoring_of_maxDegree_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (hΔ : G.maxDegree < q)
    (S : Set V) (c₀ : (G.induce S).Coloring (Fin q)) :
    G.IsExtendablePartialColoring c₀ := by
  classical
  suffices ∀ (n : ℕ) (T : Set V) (d₀ : (G.induce T).Coloring (Fin q)),
      Tᶜ.ncard = n → G.IsExtendablePartialColoring d₀ from
    this Sᶜ.ncard S c₀ rfl
  intro n
  induction n with
  | zero =>
    intro T d₀ hn
    have hTc : Tᶜ = ∅ := (Set.ncard_eq_zero (s := Tᶜ)).mp hn
    have hT : ∀ v : V, v ∈ T := fun v ↦ Set.notMem_compl_iff.mp (by simp [hTc])
    exact isExtendablePartialColoring_iff.mpr
      ⟨Coloring.mk (fun v ↦ d₀ ⟨v, hT v⟩) fun {u w} huw ↦ d₀.valid huw, fun _ ↦ rfl⟩
  | succ m ih =>
    intro T d₀ hn
    obtain ⟨z, hzT⟩ := Set.nonempty_of_ncard_ne_zero (by omega : Tᶜ.ncard ≠ 0)
    rw [Set.mem_compl_iff] at hzT
    let Fz : Finset (Fin q) := ((G.neighborFinset z).filter (· ∈ T)).attach.image
      fun u ↦ d₀ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have hFz : Fz.card < (Finset.univ : Finset (Fin q)).card := by
      have h1 : Fz.card ≤ ((G.neighborFinset z).filter (· ∈ T)).attach.card := Finset.card_image_le
      have h2 : ((G.neighborFinset z).filter (· ∈ T)).card ≤ (G.neighborFinset z).card :=
        Finset.card_filter_le _ _
      have h3 : (G.neighborFinset z).card ≤ G.maxDegree := by
        simpa [card_neighborFinset_eq_degree] using G.degree_le_maxDegree z
      simpa using lt_of_le_of_lt (h1.trans (by simpa using h2.trans h3)) hΔ
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hFz
    let d₁ : (G.induce (insert z T)).Coloring (Fin q) :=
      Coloring.mk (fun x ↦ if hx : x.1 = z then a else d₀ ⟨x.1, x.2.resolve_left hx⟩)
        fun {x y} hxy ↦ by
          have hxy' : G.Adj x.1 y.1 := hxy
          by_cases hxz : x.1 = z
          · have hyz : y.1 ≠ z := fun h ↦ G.ne_of_adj hxy' (hxz.trans h.symm)
            rw [dite_eq_left hxz, dite_eq_right hyz]
            have hyT : y.1 ∈ T := y.2.resolve_left hyz
            have hadj_z : G.Adj z y.1 := by rwa [hxz] at hxy'
            exact fun h ↦ ha <| Finset.mem_image.mpr
              ⟨⟨y.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z y.1).mpr hadj_z, hyT⟩⟩,
                Finset.mem_attach _ _, h.symm⟩
          · rw [dite_eq_right hxz]
            by_cases hyz : y.1 = z
            · rw [dite_eq_left hyz]
              have hxT : x.1 ∈ T := x.2.resolve_left hxz
              have hadj_z : G.Adj z x.1 := by
                have hsymm := hxy'.symm
                rwa [hyz] at hsymm
              exact fun h ↦ ha <| Finset.mem_image.mpr
                ⟨⟨x.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z x.1).mpr hadj_z, hxT⟩⟩,
                  Finset.mem_attach _ _, h⟩
            · rw [dite_eq_right hyz]
              exact d₀.valid (v := ⟨x.1, x.2.resolve_left hxz⟩)
                (w := ⟨y.1, y.2.resolve_left hyz⟩) hxy
    have hcard' : (insert z T)ᶜ.ncard = m := by
      have hins : insert z (insert z T)ᶜ = Tᶜ := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_compl_iff]
        by_cases hwz : w = z
        · subst hwz; exact ⟨fun _ ↦ hzT, fun _ ↦ Or.inl rfl⟩
        · simp [hwz]
      have hnot : z ∉ (insert z T)ᶜ := by simp
      have hnc := Set.ncard_insert_of_notMem hnot
      rw [hins, hn] at hnc
      omega
    obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp (ih (insert z T) d₁ hcard')
    refine isExtendablePartialColoring_iff.mpr ⟨c, fun x ↦ ?_⟩
    have hxz : x.1 ≠ z := fun h ↦ hzT (h ▸ x.2)
    have hcx := hc ⟨x.1, Set.mem_insert_of_mem z x.2⟩
    change c x.1 = if hx : x.1 = z then a else d₀ ⟨x.1, _⟩ at hcx
    rwa [dite_eq_right hxz] at hcx

/-- Every finite simple graph `G` is `(G.maxDegree + 1)`-colorable. -/
theorem colorable_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) := by
  have hext := isExtendablePartialColoring_of_maxDegree_lt G (Nat.lt_succ_self G.maxDegree) ∅
    (Coloring.mk (fun x ↦ False.elim x.2) fun {x} ↦ False.elim x.2)
  obtain ⟨c, _⟩ := isExtendablePartialColoring_iff.mp hext
  exact ⟨c⟩

private lemma card_image_neighborFinset_le_pred {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (c : G.Coloring (Fin k)) (v : V) :
    ((G.neighborFinset v).image c).card ≤ k - 1 := by
  classical
  have hnot : c v ∉ (G.neighborFinset v).image c := by
    intro hmem
    obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hmem
    exact c.valid ((G.mem_neighborFinset v w).mp hw) hcw.symm
  have hsub : insert (c v) ((G.neighborFinset v).image c) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma exists_coloring_card_image_of_eq_maxDegree {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hmax : m = G.maxDegree) :
    ∃ (c : G.Coloring (Fin (m + 1))) (v : V), ((G.neighborFinset v).image c).card = m := by
  classical
  obtain ⟨v, hv_deg⟩ := G.exists_maximal_degree_vertex
  have hv_card : Fintype.card (G.neighborFinset v) = m := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, ← hv_deg, hmax]
  let eN : G.neighborFinset v ≃ Fin m := Fintype.equivFinOfCardEq hv_card
  let H := G.induce ({v}ᶜ : Set V)
  let SN : Set ({v}ᶜ : Set V) := {x | x.1 ∈ G.neighborFinset v}
  let d₀ : (H.induce SN).Coloring (Fin (m + 1)) :=
    Coloring.mk (fun x ↦ (eN ⟨x.1.1, x.2⟩).castSucc) fun {x y} hxy heq ↦
      G.ne_of_adj (show G.Adj x.1.1 y.1.1 from hxy)
        (congrArg (Subtype.val : G.neighborFinset v → V)
          (eN.injective (Fin.castSucc_injective m heq)))
  have hΔH : H.maxDegree < m + 1 := by
    refine Nat.lt_succ_of_le (H.maxDegree_le_of_forall_degree_le m fun x ↦ ?_)
    have hsub : (H.neighborFinset x).map (Function.Embedding.subtype _) ⊆ G.neighborFinset x.1 := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset x.1 y.1).mpr ((H.mem_neighborFinset x y).mp hy)
    calc H.degree x
        = ((H.neighborFinset x).map (Function.Embedding.subtype _)).card := by
            rw [Finset.card_map, card_neighborFinset_eq_degree]
      _ ≤ (G.neighborFinset x.1).card := Finset.card_le_card hsub
      _ = G.degree x.1 := card_neighborFinset_eq_degree _ _
      _ ≤ m := hmax ▸ G.degree_le_maxDegree x.1
  obtain ⟨cH, hcH⟩ := isExtendablePartialColoring_iff.mp
    (isExtendablePartialColoring_of_maxDegree_lt H hΔH SN d₀)
  let c : G.Coloring (Fin (m + 1)) :=
    Coloring.mk (fun u ↦ if hu : u = v then Fin.last m else cH ⟨u, hu⟩) fun {x y} hxy ↦ by
      by_cases hxv : x = v
      · have hyv : y ≠ v := fun h ↦ G.ne_of_adj hxy (hxv.trans h.symm)
        rw [dite_eq_left hxv, dite_eq_right hyv,
          hcH ⟨⟨y, hyv⟩, (G.mem_neighborFinset v y).mpr (hxv ▸ hxy)⟩]
        exact (Fin.castSucc_ne_last _).symm
      · rw [dite_eq_right hxv]
        by_cases hyv : y = v
        · rw [dite_eq_left hyv,
            hcH ⟨⟨x, hxv⟩, (G.mem_neighborFinset v x).mpr (hyv ▸ hxy.symm)⟩]
          exact Fin.castSucc_ne_last _
        · rw [dite_eq_right hyv]
          exact cH.valid (v := ⟨x, hxv⟩) (w := ⟨y, hyv⟩) hxy
  refine ⟨c, v, ?_⟩
  have himg : (G.neighborFinset v).image c = Finset.univ.image (Fin.castSucc (n := m)) := by
    ext col
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have hwv : w ≠ v := G.ne_of_adj ((G.mem_neighborFinset v w).mp hw) |>.symm
      refine ⟨eN ⟨w, hw⟩, ?_⟩
      change (eN ⟨w, hw⟩).castSucc = if hu : w = v then Fin.last m else cH ⟨w, hu⟩
      rw [dite_eq_right hwv, hcH ⟨⟨w, hwv⟩, hw⟩]
      rfl
    · rintro ⟨b, rfl⟩
      let w := eN.symm b
      have hwv : w.1 ≠ v := G.ne_of_adj ((G.mem_neighborFinset v w.1).mp w.2) |>.symm
      refine ⟨w.1, w.2, ?_⟩
      change (if hu : w.1 = v then Fin.last m else cH ⟨w.1, hu⟩) = b.castSucc
      rw [dite_eq_right hwv, hcH ⟨⟨w, hwv⟩, w.2⟩]
      exact congrArg Fin.castSucc (eN.apply_symm_apply b)
  rw [himg, Finset.card_image_of_injective _ (Fin.castSucc_injective m),
    Finset.card_univ, Fintype.card_fin]

private lemma exists_coloring_card_image_of_not_colorable {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hcol : G.Colorable (m + 1))
    (hcolm : ¬ G.Colorable m) :
    ∃ (c : G.Coloring (Fin (m + 1))) (v : V), ((G.neighborFinset v).image c).card = m := by
  classical
  obtain ⟨c⟩ := hcol
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ u : V, ((G.neighborFinset u).image c).card < m := fun u ↦ by
    have hle := card_image_neighborFinset_le_pred c u
    have hne := hnone c u
    omega
  have hex : ∀ u : V, c u = Fin.last m →
      ∃ a : Fin m, a.castSucc ∉ (G.neighborFinset u).image c := fun u _ ↦ by
    let used : Finset (Fin m) :=
      Finset.univ.filter (fun a : Fin m ↦ a.castSucc ∈ (G.neighborFinset u).image c)
    have hcard_lt : used.card < (Finset.univ : Finset (Fin m)).card := by
      have hsub : used.image (Fin.castSucc (n := m)) ⊆ (G.neighborFinset u).image c := by
        intro col hcol_mem
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcol_mem
        exact (Finset.mem_filter.mp ha).2
      have hle : used.card ≤ ((G.neighborFinset u).image c).card := by
        rw [← Finset.card_image_of_injective used (Fin.castSucc_injective m)]
        exact Finset.card_le_card hsub
      simpa using lt_of_le_of_lt hle (hlt_all u)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨a, by simpa [used] using ha⟩
  let d : G.Coloring (Fin m) :=
    Coloring.mk
      (fun u ↦ if hu : c u = Fin.last m then (hex u hu).choose
        else ⟨(c u).val, Fin.val_lt_last hu⟩)
      fun {u w} huw ↦ by
        have hne_c : c u ≠ c w := c.valid huw
        by_cases hu : c u = Fin.last m
        · have hw : c w ≠ Fin.last m := fun h ↦ hne_c (hu.trans h.symm)
          rw [dite_eq_left hu, dite_eq_right hw]
          intro heq
          have hd : ((hex u hu).choose).castSucc = c w :=
            (congrArg Fin.castSucc heq).trans (Fin.ext rfl)
          exact (hex u hu).choose_spec
            (hd ▸ Finset.mem_image_of_mem c ((G.mem_neighborFinset u w).mpr huw))
        · rw [dite_eq_right hu]
          by_cases hw : c w = Fin.last m
          · rw [dite_eq_left hw]
            intro heq
            have hd : ((hex w hw).choose).castSucc = c u :=
              (congrArg Fin.castSucc heq.symm).trans (Fin.ext rfl)
            exact (hex w hw).choose_spec
              (hd ▸ Finset.mem_image_of_mem c ((G.mem_neighborFinset w u).mpr huw.symm))
          · rw [dite_eq_right hw]
            exact fun heq ↦ hne_c (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
  exact hcolm ⟨d⟩

private lemma exists_coloring_card_image_neighborFinset_eq_aux :
    ∀ (k n : ℕ) {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ k → G.Colorable k → k ≤ G.maxDegree + 1 →
      ∃ (c : G.Coloring (Fin k)) (v : V), ((G.neighborFinset v).image c).card = k - 1 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih_n =>
      intro V _ _ G _ hn hk hcol hdeg
      classical
      by_cases hk1 : k = 1
      · subst hk1
        have ⟨c⟩ := hcol
        obtain ⟨v⟩ := ‹Nonempty V›
        have hbot : G = ⊥ := colorable_one_iff.mp hcol
        subst hbot
        exact ⟨c, v, by simp⟩
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hm : 1 ≤ m := by omega
        by_cases hcolm : G.Colorable m
        · by_cases hmax : m = G.maxDegree
          · simpa using exists_coloring_card_image_of_eq_maxDegree G hmax
          · have hm_lt_Δ : m + 1 ≤ G.maxDegree := by omega
            by_cases hlow : ∃ z : V, G.degree z ≤ m - 1
            · obtain ⟨z, hdz⟩ := hlow
              obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
              have hv₀z : v₀ ≠ z := fun heq ↦ by subst heq; omega
              let G' := G.induce ({z}ᶜ : Set V)
              have hne_compl : Nonempty ({z}ᶜ : Set V) := ⟨⟨v₀, hv₀z⟩⟩
              have hcard' : Fintype.card ({z}ᶜ : Set V) < n := by
                have hsub_card : Fintype.card ({z}ᶜ : Set V) = Fintype.card V - 1 := by
                  rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
                    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
                have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
                omega
              have hcol' : G'.Colorable (m + 1) := hcol.of_hom (Embedding.induce _).toHom
              have hdeg' : m + 1 ≤ G'.maxDegree + 1 := by
                have hv₀_deg : m ≤ G'.degree ⟨v₀, hv₀z⟩ := by
                  have hmap : ((G'.neighborFinset ⟨v₀, hv₀z⟩).map (Function.Embedding.subtype _)) =
                      (G.neighborFinset v₀).erase z := by
                    ext w; simp [G', Set.mem_compl_iff, and_comm]
                  have hcard_eq : G'.degree ⟨v₀, hv₀z⟩ = ((G.neighborFinset v₀).erase z).card := by
                    rw [← card_neighborFinset_eq_degree,
                      ← Finset.card_map (Function.Embedding.subtype _), hmap]
                  have hpred := Finset.pred_card_le_card_erase (s := G.neighborFinset v₀) (a := z)
                  rw [card_neighborFinset_eq_degree, ← hv₀] at hpred
                  omega
                have := G'.degree_le_maxDegree ⟨v₀, hv₀z⟩
                omega
              obtain ⟨c', u', hu'⟩ := ih_n (Fintype.card ({z}ᶜ : Set V)) hcard' G' rfl
                (by omega) hcol' hdeg'
              let Fz : Finset (Fin (m + 1)) := (G.neighborFinset z).attach.image
                fun w ↦ c' ⟨w.1, G.ne_of_adj ((G.mem_neighborFinset z w.1).mp w.2) |>.symm⟩
              have hFz : Fz.card < (Finset.univ : Finset (Fin (m + 1))).card := by
                have hle : Fz.card ≤ (G.neighborFinset z).attach.card := Finset.card_image_le
                rw [Finset.card_attach, card_neighborFinset_eq_degree] at hle
                rw [Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨az, _, haz⟩ := Finset.exists_mem_notMem_of_card_lt_card hFz
              let c : G.Coloring (Fin (m + 1)) :=
                Coloring.mk (fun x ↦ if hx : x = z then az else c' ⟨x, hx⟩) fun {x y} hxy ↦ by
                  by_cases hxz : x = z
                  · have hyz : y ≠ z := fun h ↦ G.ne_of_adj hxy (hxz.trans h.symm)
                    rw [dite_eq_left hxz, dite_eq_right hyz]
                    exact fun h ↦ haz <| Finset.mem_image.mpr
                      ⟨⟨y, (G.mem_neighborFinset z y).mpr (hxz ▸ hxy)⟩,
                        Finset.mem_attach _ _, h.symm⟩
                  · rw [dite_eq_right hxz]
                    by_cases hyz : y = z
                    · rw [dite_eq_left hyz]
                      exact fun h ↦ haz <| Finset.mem_image.mpr
                        ⟨⟨x, (G.mem_neighborFinset z x).mpr (hyz ▸ hxy.symm)⟩,
                          Finset.mem_attach _ _, h⟩
                    · rw [dite_eq_right hyz]
                      exact c'.valid (v := ⟨x, hxz⟩) (w := ⟨y, hyz⟩) hxy
              refine ⟨c, u'.1, le_antisymm ?_ ?_⟩
              · simpa using card_image_neighborFinset_le_pred c u'.1
              · have hsub : (G'.neighborFinset u').image c' ⊆ (G.neighborFinset u'.1).image c := by
                  intro col hcol_mem
                  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hcol_mem
                  refine Finset.mem_image.mpr ⟨w'.1, (G.mem_neighborFinset u'.1 w'.1).mpr
                    ((G'.mem_neighborFinset u' w').mp hw'), ?_⟩
                  have hwz : w'.1 ≠ z := w'.2
                  change (if hx : w'.1 = z then az else c' ⟨w'.1, _⟩) = c' w'
                  rw [dite_eq_right hwz]
                simpa [hu'] using Finset.card_le_card hsub
            · push Not at hlow
              obtain ⟨c₀, x, hx⟩ := ih_k m (Nat.lt_succ_self m) (Fintype.card V) G rfl hm hcolm
                (by omega)
              have hlt_deg : ((G.neighborFinset x).image c₀).card < (G.neighborFinset x).card := by
                rw [hx, card_neighborFinset_eq_degree]; have := hlow x; omega
              obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne, hy_eq⟩ :=
                Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_deg
                  fun w hw ↦ Finset.mem_image_of_mem c₀ hw
              let c₁ : G.Coloring (Fin (m + 1)) :=
                G.recolorOfEmbedding ⟨Fin.castSucc, Fin.castSucc_injective m⟩ c₀
              have hy₁_avoid : ∀ w, G.Adj y₁ w → c₁ w ≠ Fin.last m :=
                fun _ _ ↦ Fin.castSucc_ne_last _
              refine ⟨c₁.recolorVertex y₁ (Fin.last m) hy₁_avoid, x, ?_⟩
              have himg : (G.neighborFinset x).image
                    (c₁.recolorVertex y₁ (Fin.last m) hy₁_avoid) =
                  insert (Fin.last m) (((G.neighborFinset x).image c₀).image Fin.castSucc) := by
                ext col
                simp only [Finset.mem_image, Finset.mem_insert]
                refine ⟨?_, ?_⟩
                · rintro ⟨w, hw, rfl⟩
                  by_cases hwy : w = y₁
                  · subst hwy; exact Or.inl (c₁.recolorVertex_self _ _ _)
                  · refine Or.inr ⟨c₀ w, ⟨w, hw, rfl⟩, ?_⟩
                    rw [c₁.recolorVertex_of_ne y₁ (Fin.last m) hy₁_avoid hwy]; rfl
                · rintro (rfl | ⟨b, ⟨w, hw, rfl⟩, rfl⟩)
                  · exact ⟨y₁, hy₁, c₁.recolorVertex_self _ _ _⟩
                  · by_cases hwy : w = y₁
                    · subst hwy
                      refine ⟨y₂, hy₂, ?_⟩
                      rw [c₁.recolorVertex_of_ne w (Fin.last m) hy₁_avoid hy_ne.symm]
                      exact congrArg Fin.castSucc hy_eq.symm
                    · refine ⟨w, hw, ?_⟩
                      rw [c₁.recolorVertex_of_ne y₁ (Fin.last m) hy₁_avoid hwy]; rfl
              have hnotMem : Fin.last m ∉
                  (((G.neighborFinset x).image c₀).image (Fin.castSucc (n := m))) := by
                simp [Fin.castSucc_ne_last]
              rw [himg, Finset.card_insert_of_notMem hnotMem,
                Finset.card_image_of_injective _ (Fin.castSucc_injective m), hx]
              omega
        · simpa using exists_coloring_card_image_of_not_colorable G hcol hcolm

/-- **Neighborhood palette saturation**: if `G` is a nonempty finite `k`-colorable simple graph
with `1 ≤ k ≤ G.maxDegree + 1`, then there exist a proper coloring `c : G.Coloring (Fin k)` and a
vertex `v : V` whose open neighborhood `G.neighborFinset v` receives `k - 1` distinct colors under
`c`. -/
theorem exists_coloring_card_image_neighborFinset_eq {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hcol : G.Colorable k)
    (hdeg : k ≤ G.maxDegree + 1) :
    ∃ (c : G.Coloring (Fin k)) (v : V), ((G.neighborFinset v).image c).card = k - 1 :=
  exists_coloring_card_image_neighborFinset_eq_aux k (Fintype.card V) G rfl hk hcol hdeg

/-- **Exact maximum-degree characterization of full-order $k$-Sudoku numbers**: on any nonempty
finite simple graph `G`, `G.kSudokuNumber k = Fintype.card V` holds if and only if
`G.maxDegree + 2 ≤ k`. -/
theorem kSudokuNumber_eq_card_iff {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.kSudokuNumber k = Fintype.card V ↔ G.maxDegree + 2 ≤ k := by
  classical
  refine ⟨fun hcard ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hcol : G.Colorable k := by
      by_contra hnc
      have h0 := kSudokuNumber_eq_zero_of_not_colorable hnc
      omega
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      subst h0
      exact not_isEmpty_of_nonempty V (colorable_zero_iff.mp hcol)
    obtain ⟨c, v, hv_img⟩ :=
      exists_coloring_card_image_neighborFinset_eq G hk1 hcol (by omega)
    have hS : G.IsKSudokuColoring k (c.comap (Embedding.induce {v}ᶜ).toHom) := by
      rw [isKSudokuColoring_iff]
      refine ⟨c, fun _ ↦ rfl, fun c' hc' ↦ DFunLike.ext _ _ fun u ↦ ?_⟩
      by_cases huv : u = v
      · subst huv
        have himg_eq : (G.neighborFinset u).image c' = (G.neighborFinset u).image c := by
          refine Finset.image_congr fun w hw ↦ ?_
          have hw_ne : w ≠ u := G.ne_of_adj ((G.mem_neighborFinset u w).mp hw) |>.symm
          exact hc' ⟨w, hw_ne⟩
        have hcu_not : c u ∉ (G.neighborFinset u).image c := by
          intro hmem
          obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hmem
          exact c.valid ((G.mem_neighborFinset u w).mp hw) hcw.symm
        have hc'u_not : c' u ∉ (G.neighborFinset u).image c := by
          rw [← himg_eq]
          intro hmem
          obtain ⟨w, hw, hcw⟩ := Finset.mem_image.mp hmem
          exact c'.valid ((G.mem_neighborFinset u w).mp hw) hcw.symm
        have hcompl_card : (Finset.univ \ (G.neighborFinset u).image c).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hv_img]
          omega
        obtain ⟨col, hcol_eq⟩ := Finset.card_eq_one.mp hcompl_card
        have h1 : c' u ∈ ({col} : Finset (Fin k)) :=
          hcol_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hc'u_not⟩
        have h2 : c u ∈ ({col} : Finset (Fin k)) :=
          hcol_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hcu_not⟩
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      · exact hc' ⟨u, huv⟩
    have hle := kSudokuNumber_le_of_isKSudokuColoring hS
    have hcompl_ncard : ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
    omega
  · have hcol : G.Colorable k := (colorable_maxDegree_add_one G).mono (by omega)
    obtain ⟨S, c₀, hS_card, hS⟩ := exists_isKSudokuColoring_ncard_eq hcol
    obtain ⟨c, hc⟩ := isExtendablePartialColoring_iff.mp hS.isExtendablePartialColoring
    have hS_univ : S = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      by_contra hvS
      have hlt_col : (insert (c v) ((G.neighborFinset v).image c)).card <
          (Finset.univ : Finset (Fin k)).card := by
        have h1 : (insert (c v) ((G.neighborFinset v).image c)).card ≤
            (G.neighborFinset v).card + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        have h2 : (G.neighborFinset v).card ≤ G.maxDegree := by
          simpa [card_neighborFinset_eq_degree] using G.degree_le_maxDegree v
        simpa using lt_of_le_of_lt (h1.trans (Nat.add_le_add_right h2 1)) (by omega)
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_col
      rw [Finset.mem_insert, not_or] at ha
      have hv_avoid : ∀ y, G.Adj v y → c y ≠ a := fun y hvy h ↦
        ha.2 (h ▸ Finset.mem_image_of_mem c ((G.mem_neighborFinset v y).mpr hvy))
      have hc' : ∀ x : S, c.recolorVertex v a hv_avoid x.1 = c₀ x := fun x ↦ by
        have hxv : x.1 ≠ v := fun h : x.1 = v ↦ hvS (h ▸ x.2)
        rw [c.recolorVertex_of_ne v a hv_avoid hxv, hc x]
      have heq := DFunLike.congr_fun (hS.eq_of_extends hc' hc) v
      rw [c.recolorVertex_self] at heq
      exact ha.1 heq
    rw [← hS_card, hS_univ, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- On any finite connected graph `G`, the `k`-Sudoku number `G.kSudokuNumber k` equals the vertex
order `Fintype.card V` if and only if `G.maxDegree + 2 ≤ k`. -/
theorem kSudokuNumber_eq_card_iff_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (k : ℕ) :
    G.kSudokuNumber k = Fintype.card V ↔ G.maxDegree + 2 ≤ k := by
  have := hconn.nonempty
  exact kSudokuNumber_eq_card_iff G k

/-- On every nonempty finite simple graph `G`, `G.chromaticSudokuNumber < Fintype.card V`. -/
theorem chromaticSudokuNumber_lt_card_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.chromaticSudokuNumber < Fintype.card V := by
  classical
  have hle : G.chromaticSudokuNumber ≤ Fintype.card V := G.chromaticSudokuNumber_le_card
  have hχ_le : G.chromaticNumber ≤ ((G.maxDegree + 1 : ℕ) : ℕ∞) :=
    chromaticNumber_le_iff_colorable.mpr (colorable_maxDegree_add_one G)
  have htoNat : G.chromaticNumber.toNat ≤ G.maxDegree + 1 :=
    ENat.toNat_le_of_le_natCast hχ_le
  have hne : G.kSudokuNumber G.chromaticNumber.toNat ≠ Fintype.card V := by
    rw [ne_eq, kSudokuNumber_eq_card_iff]
    omega
  rw [← chromaticSudokuNumber_def] at hne
  omega

end MaxDegreeCharacterization

/-! ### 2. Concrete Nontrivial Witnesses -/

section Witnesses

/-- On the triangle `cycleGraph 3`, the `3`-Sudoku number equals `2`. -/
theorem kSudokuNumber_cycleGraph_three : (cycleGraph 3).kSudokuNumber 3 = 2 := by
  have h := kSudokuNumber_top_self (V := Fin 3)
  simpa [cycleGraph_three_eq_top] using h

/-- On the triangle `cycleGraph 3`, the chromatic Sudoku number equals `2`. -/
theorem chromaticSudokuNumber_cycleGraph_three : (cycleGraph 3).chromaticSudokuNumber = 2 := by
  simpa [cycleGraph_three_eq_top] using chromaticSudokuNumber_top (V := Fin 3)

/-- On the triangle `cycleGraph 3` (which has maximum degree `2`), the `4`-Sudoku number equals
`3`. -/
theorem kSudokuNumber_cycleGraph_three_four : (cycleGraph 3).kSudokuNumber 4 = 3 := by
  have h : (cycleGraph 3).maxDegree + 2 ≤ 4 := by
    have htop : (cycleGraph 3).maxDegree = 2 := by simp [cycleGraph_three_eq_top]
    omega
  simpa using (kSudokuNumber_eq_card_iff (cycleGraph 3) 4).mpr h

end Witnesses

end Papers.arxiv_2505_04920
