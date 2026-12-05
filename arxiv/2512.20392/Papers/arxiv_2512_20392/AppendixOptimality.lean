module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Kühn, Lisa Sauermann, Raphael
   Steiner, Yuval Wigderson, "Disproof of the Odd Hadwiger Conjecture", arXiv:2512.20392,
   https://arxiv.org/abs/2512.20392. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.OddMinor
public import PaperLib.Combinatorics.SimpleGraph.ChromaticCritical

import PaperLib.Combinatorics.GraphMinor.OddMinorIndependence
import PaperLib.Combinatorics.SimpleGraph.CriticalComplement
import PaperLib.Combinatorics.SimpleGraph.CliqueCover
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Appendix A: Optimality of the $3/2$ Factor for Graphs with $\alpha(G) \le 2$

This module formalizes Appendix A of Marcus Kühn, Lisa Sauermann, Raphael Steiner, and Yuval
Wigderson, *Disproof of the Odd Hadwiger Conjecture* (`arXiv:2512.20392`), proving unconditionally
under standard Lean axioms that every finite graph with $\alpha(G) \le 2$ avoiding $K_t$ as an
odd minor satisfies $\chi(G) \le \lceil \frac{3}{2}(t - 1) \rceil$.

## Main declarations

* `Papers.arxiv_2512_20392.gallai_complete_bipartition`: Gallai's theorem (`thm:gallai`) that
  any $k$-critical graph ($k \ge 2$, using canonical `SimpleGraph.IsChromaticCritical`) on at
  most $2k - 2$ vertices admits a nontrivial bipartition $V = X_1 \sqcup X_2$ with all
  cross-edges present.
* `Papers.arxiv_2512_20392.colorable_ceil_three_halves_sub_one_of_not_hasOddCliqueMinor`,
  `Papers.arxiv_2512_20392.chromaticNumber_toNat_le_ceil_three_halves_of_not_hasOddCliqueMinor`:
  optimality bound (`prop:stupid`) showing $\chi(G) \le \lceil \frac{3}{2}(t - 1) \rceil$ for
  $t \ge 1$ when $\alpha(G) \le 2$ and $G$ has no odd $K_t$-minor.

## Source correspondence

* `main.tex`:
  Section 1 (`prop:stupid`, L215–217) and Appendix A (`appendix:optimality`, L711–755).
* `thm:gallai` ↔ `Papers.arxiv_2512_20392.gallai_complete_bipartition`.
* `prop:stupid` ↔
  `Papers.arxiv_2512_20392.colorable_ceil_three_halves_sub_one_of_not_hasOddCliqueMinor`,
  `Papers.arxiv_2512_20392.chromaticNumber_toNat_le_ceil_three_halves_of_not_hasOddCliqueMinor`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2512_20392

/-! ### 1. Gallai's Theorem (`thm:gallai`) -/

section CriticalAndGallai

/-- **Gallai's theorem (`thm:gallai`)**: if `k ≥ 2` and `G` is a `k`-critical finite graph with
`|V(G)| ≤ 2k - 2`, then `V(G)` partitions into two nonempty sets `X₁` and `X₂` with all
cross-edges between `X₁` and `X₂` present in `G`. -/
private lemma exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl {V : Type*}
    [Nonempty V] {G : SimpleGraph V} (hnc : ¬ Gᶜ.Connected) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Set.univ ∧
      G.IsCompleteBetween A B := by
  have hnp : ¬ Gᶜ.Preconnected := fun hp ↦ hnc ⟨hp⟩
  rw [SimpleGraph.Preconnected] at hnp
  push Not at hnp
  obtain ⟨u, v, huv⟩ := hnp
  let A : Set V := {w | Gᶜ.Reachable u w}
  refine ⟨A, Aᶜ, ⟨u, SimpleGraph.Reachable.refl u⟩, ⟨v, huv⟩, disjoint_compl_right,
    Set.union_compl_self A, fun a ha b hb ↦ ?_⟩
  have hne : a ≠ b := fun heq ↦ hb (heq ▸ ha)
  by_contra hna
  exact hb (ha.trans (SimpleGraph.Adj.reachable (by simp [hne, hna])))

theorem gallai_complete_bipartition {V : Type*} [Finite V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} (hcrit : G.IsChromaticCritical k) (hcard : Nat.card V ≤ 2 * k - 2) :
    ∃ X₁ X₂ : Set V,
      X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧ X₁ ∪ X₂ = Set.univ ∧
        G.IsCompleteBetween X₁ X₂ := by
  have hvc : G.IsVertexCritical k := hcrit.isVertexCritical
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ by
    have hch : G.chromaticNumber = 0 := G.chromaticNumber_eq_zero_of_isEmpty
    rw [hvc.chromaticNumber_eq] at hch
    have hk0 : k = 0 := Nat.cast_injective hch
    omega
  have hnc : ¬ Gᶜ.Connected := fun hconn ↦ by
    have hle := hvc.two_mul_sub_one_le_natCard_of_connected_compl hconn
    omega
  exact exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl hnc

end CriticalAndGallai

/-! ### 2. Optimality Bound (`prop:stupid`) -/

section Optimality

private lemma isOddMinorModel_induce_to_ambient {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {S : Set V} {B : W → Set S} {c : S → Bool}
    (h : IsOddMinorModel H (G.induce S) B c)
    (hw : ∀ u, ∃ x ∈ B u, c x = false) :
    ∃ (B' : W → Set V) (c' : V → Bool),
      IsOddMinorModel H G B' c' ∧ (∀ u, B' u ⊆ S) ∧ (∀ u, ∃ x ∈ B' u, c' x = false) := by
  classical
  let c' : V → Bool := fun v ↦ if hv : v ∈ S then c ⟨v, hv⟩ else false
  have hc' : ∀ x : S, c' x.1 = c x := fun x ↦ by simp [c', x.2]
  refine ⟨fun u ↦ Subtype.val '' B u, c',
    ⟨fun u ↦ (h.nonempty u).image Subtype.val, fun u ↦ ?_,
      fun _ _ hne ↦ Set.disjoint_image_of_injective Subtype.val_injective (h.disjoint hne),
      fun {u v} hadj ↦ ?_⟩,
    fun u _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, fun u ↦ ?_⟩
  · let ψ : (((G.induce S).cutSubgraph c).induce (B u)) ≃g
        ((G.cutSubgraph c').induce (Subtype.val '' B u)) :=
      { toEquiv := Equiv.Set.image Subtype.val (B u) Subtype.val_injective
        map_rel_iff' := by
          intro a b
          change (G.Adj a.1.1 b.1.1 ∧ c' a.1.1 ≠ c' b.1.1) ↔
            (G.Adj a.1.1 b.1.1 ∧ c a.1 ≠ c b.1)
          rw [hc' a.1, hc' b.1] }
    exact ψ.connected_iff.mp (h.cut_connected u)
  · obtain ⟨x, hx, y, hy, hadjG, heq⟩ := h.exists_adj_mono hadj
    exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, hadjG, by rw [hc', hc', heq]⟩
  · obtain ⟨x, hx, hcx⟩ := hw u
    exact ⟨x.1, ⟨x, hx, rfl⟩, by rw [hc', hcx]⟩

private lemma hasOddCliqueMinor_add_one_of_models {V : Type*} {G : SimpleGraph V}
    {t₁ t₂ : ℕ} {Y₁ Y₂ : Set V}
    {B₁ : Fin t₁ → Set V} {c₁ : V → Bool}
    (h₁ : IsOddMinorModel (completeGraph (Fin t₁)) G B₁ c₁)
    (hB₁ : ∀ i, B₁ i ⊆ Y₁) (hw₁ : ∀ i, ∃ x ∈ B₁ i, c₁ x = false)
    {B₂ : Fin t₂ → Set V} {c₂ : V → Bool}
    (h₂ : IsOddMinorModel (completeGraph (Fin t₂)) G B₂ c₂)
    (hB₂ : ∀ j, B₂ j ⊆ Y₂) (hw₂ : ∀ j, ∃ y ∈ B₂ j, c₂ y = false)
    (hcomp : G.IsCompleteBetween Y₁ Y₂)
    {B₃ : Set V} {T₃ : SimpleGraph B₃} (hT₃_le : T₃ ≤ G.induce B₃) (hT₃_tree : T₃.IsTree)
    (c₃ : T₃.Coloring Bool) (hdisj₁₃ : Disjoint Y₁ B₃) (hdisj₂₃ : Disjoint Y₂ B₃)
    (hwhite : ∀ y ∈ Y₁ ∪ Y₂, ∃ z : B₃, G.Adj y z.1 ∧ c₃ z = false) :
    G.HasOddCliqueMinor (t₁ + t₂ + 1) := by
  classical
  let W := (Fin t₁ ⊕ Fin t₂) ⊕ Fin 1
  let B : W → Set V
    | .inl (.inl i) => B₁ i
    | .inl (.inr j) => B₂ j
    | .inr _ => B₃
  let c : V → Bool := fun v ↦
    if v ∈ Y₁ then c₁ v
    else if v ∈ Y₂ then c₂ v
    else if hv₃ : v ∈ B₃ then c₃ ⟨v, hv₃⟩
    else false
  have hdisj₁₂ : Disjoint Y₁ Y₂ := hcomp.disjoint
  have hc₁ : ∀ {v : V}, v ∈ Y₁ → c v = c₁ v := fun hv ↦ by simp [c, hv]
  have hc₂ : ∀ {v : V}, v ∈ Y₂ → c v = c₂ v := fun {v} hv ↦ by
    have hv₁ : v ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj₁₂ h hv
    simp [c, hv₁, hv]
  have hc₃ : ∀ z : B₃, c z.1 = c₃ z := fun z ↦ by
    have hz₁ : z.1 ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj₁₃ h z.2
    have hz₂ : z.1 ∉ Y₂ := fun h ↦ Set.disjoint_left.mp hdisj₂₃ h z.2
    simp [c, hz₁, hz₂, z.2]
  have hminor : IsOddMinor (completeGraph W) G := by
    refine ⟨B, c, fun w ↦ ?_, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun {w₁ w₂} hne ↦ ?_⟩
    · rcases w with (i | j) | _
      · exact h₁.nonempty i
      · exact h₂.nonempty j
      · obtain ⟨z⟩ := hT₃_tree.connected.nonempty
        exact ⟨z.1, z.2⟩
    · rcases w with (i | j) | _
      · let ψ : ((G.cutSubgraph c₁).induce (B₁ i)) ≃g ((G.cutSubgraph c).induce (B₁ i)) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              intro a b
              change (G.Adj a.1 b.1 ∧ c a.1 ≠ c b.1) ↔ (G.Adj a.1 b.1 ∧ c₁ a.1 ≠ c₁ b.1)
              rw [hc₁ (hB₁ i a.2), hc₁ (hB₁ i b.2)] }
        exact ψ.connected_iff.mp (h₁.cut_connected i)
      · let ψ : ((G.cutSubgraph c₂).induce (B₂ j)) ≃g ((G.cutSubgraph c).induce (B₂ j)) :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              intro a b
              change (G.Adj a.1 b.1 ∧ c a.1 ≠ c b.1) ↔ (G.Adj a.1 b.1 ∧ c₂ a.1 ≠ c₂ b.1)
              rw [hc₂ (hB₂ j a.2), hc₂ (hB₂ j b.2)] }
        exact ψ.connected_iff.mp (h₂.cut_connected j)
      · let f : T₃ →g (G.cutSubgraph c).induce B₃ :=
          { toFun := id
            map_rel' := fun {a b} hadj ↦
              ⟨hT₃_le hadj, by simpa [hc₃] using c₃.valid hadj⟩ }
        rw [connected_iff]
        obtain ⟨z₀⟩ := hT₃_tree.connected.nonempty
        refine ⟨fun a b ↦ ?_, ⟨z₀⟩⟩
        obtain ⟨p⟩ := hT₃_tree.connected.preconnected a b
        exact ⟨p.map f⟩
    · rcases w₁ with (i₁ | j₁) | k₁ <;> rcases w₂ with (i₂ | j₂) | k₂
      · exact h₁.disjoint (fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) h))
      · exact hdisj₁₂.mono (hB₁ i₁) (hB₂ j₂)
      · exact hdisj₁₃.mono_left (hB₁ i₁)
      · exact (hdisj₁₂.mono (hB₁ i₂) (hB₂ j₁)).symm
      · exact h₂.disjoint (fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) h))
      · exact hdisj₂₃.mono_left (hB₂ j₁)
      · exact (hdisj₁₃.mono_left (hB₁ i₂)).symm
      · exact (hdisj₂₃.mono_left (hB₂ j₂)).symm
      · exact False.elim (hne (congrArg Sum.inr (Subsingleton.elim k₁ k₂)))
    · rcases w₁ with (i₁ | j₁) | k₁ <;> rcases w₂ with (i₂ | j₂) | k₂
      · obtain ⟨x, hx, y, hy, hadj, hc⟩ :=
          h₁.exists_adj_mono (show (completeGraph (Fin t₁)).Adj i₁ i₂ from
            fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) h))
        exact ⟨x, hx, y, hy, hadj, by rw [hc₁ (hB₁ i₁ hx), hc₁ (hB₁ i₂ hy), hc]⟩
      · obtain ⟨x, hx, hcx⟩ := hw₁ i₁
        obtain ⟨y, hy, hcy⟩ := hw₂ j₂
        exact ⟨x, hx, y, hy, hcomp (hB₁ i₁ hx) (hB₂ j₂ hy), by
          rw [hc₁ (hB₁ i₁ hx), hc₂ (hB₂ j₂ hy), hcx, hcy]⟩
      · obtain ⟨x, hx, hcx⟩ := hw₁ i₁
        obtain ⟨z, hadj, hz⟩ := hwhite x (Or.inl (hB₁ i₁ hx))
        exact ⟨x, hx, z.1, z.2, hadj, by rw [hc₁ (hB₁ i₁ hx), hc₃ z, hcx, hz]⟩
      · obtain ⟨x, hx, hcx⟩ := hw₁ i₂
        obtain ⟨y, hy, hcy⟩ := hw₂ j₁
        exact ⟨y, hy, x, hx, (hcomp (hB₁ i₂ hx) (hB₂ j₁ hy)).symm, by
          rw [hc₂ (hB₂ j₁ hy), hc₁ (hB₁ i₂ hx), hcy, hcx]⟩
      · obtain ⟨x, hx, y, hy, hadj, hc⟩ :=
          h₂.exists_adj_mono (show (completeGraph (Fin t₂)).Adj j₁ j₂ from
            fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) h))
        exact ⟨x, hx, y, hy, hadj, by rw [hc₂ (hB₂ j₁ hx), hc₂ (hB₂ j₂ hy), hc]⟩
      · obtain ⟨y, hy, hcy⟩ := hw₂ j₁
        obtain ⟨z, hadj, hz⟩ := hwhite y (Or.inr (hB₂ j₁ hy))
        exact ⟨y, hy, z.1, z.2, hadj, by rw [hc₂ (hB₂ j₁ hy), hc₃ z, hcy, hz]⟩
      · obtain ⟨x, hx, hcx⟩ := hw₁ i₂
        obtain ⟨z, hadj, hz⟩ := hwhite x (Or.inl (hB₁ i₂ hx))
        exact ⟨z.1, z.2, x, hx, hadj.symm, by rw [hc₃ z, hc₁ (hB₁ i₂ hx), hz, hcx]⟩
      · obtain ⟨y, hy, hcy⟩ := hw₂ j₂
        obtain ⟨z, hadj, hz⟩ := hwhite y (Or.inr (hB₂ j₂ hy))
        exact ⟨z.1, z.2, y, hy, hadj.symm, by rw [hc₃ z, hc₂ (hB₂ j₂ hy), hz, hcy]⟩
      · exact False.elim (hne (congrArg Sum.inr (Subsingleton.elim k₁ k₂)))
  let eqv : Fin (t₁ + t₂ + 1) ≃ W :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin 1))).trans finSumFinEquiv).symm
  let φ : completeGraph (Fin (t₁ + t₂ + 1)) ≃g completeGraph W :=
    { toEquiv := eqv
      map_rel_iff' := fun {_ _} ↦ eqv.injective.ne_iff }
  exact φ.isOddMinor_congr_left.mpr hminor

private lemma case2_tree_of_not_indep {V : Type*} {G : SimpleGraph V}
    {X₁ X₂ Y₁ Y₂ : Set V} (hcomp : G.IsCompleteBetween X₁ X₂)
    (hY₁ : Y₁ ⊆ X₁) (hY₂ : Y₂ ⊆ X₂)
    (hne₁ : (X₁ \ Y₁).Nonempty) (hne₂ : (X₂ \ Y₂).Nonempty)
    (hno₁ : ∀ y ∈ Y₁, ¬ G.IsIndepSet ((X₁ \ Y₁) ∪ {y})) :
    ∃ (B₃ : Set V) (T₃ : SimpleGraph B₃) (c₃ : T₃.Coloring Bool),
      B₃ ⊆ (X₁ \ Y₁) ∪ (X₂ \ Y₂) ∧ T₃ ≤ G.induce B₃ ∧ T₃.IsTree ∧
        ∀ y ∈ Y₁ ∪ Y₂, ∃ z : B₃, G.Adj y z.1 ∧ c₃ z = false := by
  classical
  have hdisj : Disjoint X₁ X₂ := hcomp.disjoint
  by_cases hind : G.IsIndepSet (X₁ \ Y₁)
  · let B₃ : Set V := (X₁ \ Y₁) ∪ (X₂ \ Y₂)
    let K : SimpleGraph B₃ :=
      { Adj := fun x y ↦
          (x.1 ∈ X₁ \ Y₁ ∧ y.1 ∈ X₂ \ Y₂) ∨ (x.1 ∈ X₂ \ Y₂ ∧ y.1 ∈ X₁ \ Y₁)
        symm := ⟨fun _ _ h ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Set.disjoint_left.mp hdisj h1.1 h2.1
          · exact Set.disjoint_left.mp hdisj h2.1 h1.1⟩ }
    have hKG : K ≤ G.induce B₃ := by
      intro x y hxy
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hcomp hx.1 hy.1
      · exact (hcomp hy.1 hx.1).symm
    obtain ⟨a₀, ha₀⟩ := hne₁
    obtain ⟨b₀, hb₀⟩ := hne₂
    let a₀' : B₃ := ⟨a₀, Or.inl ha₀⟩
    let b₀' : B₃ := ⟨b₀, Or.inr hb₀⟩
    have ha₀b₀ : K.Adj a₀' b₀' := Or.inl ⟨ha₀, hb₀⟩
    have hK_conn : K.Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨a₀', fun z ↦ ?_⟩
      rcases z.2 with hz₁ | hz₂
      · have hzb : K.Adj z b₀' := Or.inl ⟨hz₁, hb₀⟩
        exact ha₀b₀.reachable.trans hzb.symm.reachable
      · exact Adj.reachable (Or.inl ⟨ha₀, hz₂⟩)
    obtain ⟨T₃, hTK, hT₃_tree⟩ := hK_conn.exists_isTree_le
    let c₃ : T₃.Coloring Bool := Coloring.mk (fun z ↦ decide (z.1 ∈ X₂ \ Y₂)) fun {x y} hxy ↦ by
      rcases hTK hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hx2 : x.1 ∉ X₂ \ Y₂ := fun h ↦ Set.disjoint_left.mp hdisj hx.1 h.1
        simp [hx2, hy]
      · have hy2 : y.1 ∉ X₂ \ Y₂ := fun h ↦ Set.disjoint_left.mp hdisj hy.1 h.1
        simp [hx, hy2]
    have hc₃ : ∀ (x : V) (hx : x ∈ B₃), x ∈ X₁ → c₃ ⟨x, hx⟩ = false := fun x hx hx₁ ↦
      show decide (x ∈ X₂ \ Y₂) = false from
        decide_eq_false fun h ↦ Set.disjoint_left.mp hdisj hx₁ h.1
    refine ⟨B₃, T₃, c₃, Set.Subset.rfl, hTK.trans hKG, hT₃_tree, fun y hy ↦ ?_⟩
    rcases hy with hy₁ | hy₂
    · have hnot := hno₁ y hy₁
      rw [isIndepSet_iff, Set.Pairwise] at hnot
      push Not at hnot
      obtain ⟨z₁, hz₁, z₂, hz₂, hne, hadj⟩ := hnot
      rcases hz₁ with hz₁ | rfl <;> rcases hz₂ with hz₂ | rfl
      · exact False.elim (hind hz₁ hz₂ hne hadj)
      · exact ⟨⟨z₁, Or.inl hz₁⟩, hadj.symm, hc₃ z₁ (Or.inl hz₁) hz₁.1⟩
      · exact ⟨⟨z₂, Or.inl hz₂⟩, hadj, hc₃ z₂ (Or.inl hz₂) hz₂.1⟩
      · exact False.elim (hne rfl)
    · exact ⟨a₀', (hcomp ha₀.1 (hY₂ hy₂)).symm, hc₃ a₀ (Or.inl ha₀) ha₀.1⟩
  · rw [isIndepSet_iff, Set.Pairwise] at hind
    push Not at hind
    obtain ⟨u, hu, v, hv, huv_ne, huv⟩ := hind
    obtain ⟨w, hw⟩ := hne₂
    have huw_ne : u ≠ w := fun h ↦ Set.disjoint_left.mp hdisj hu.1 (h ▸ hw.1)
    have hvw_ne : v ≠ w := fun h ↦ Set.disjoint_left.mp hdisj hv.1 (h ▸ hw.1)
    let B₃ : Set V := {u, v, w}
    have hB₃_sub : B₃ ⊆ (X₁ \ Y₁) ∪ (X₂ \ Y₂) := by
      intro x hx
      simp only [B₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hu
      · exact Or.inl hv
      · exact Or.inr hw
    have huB : u ∈ B₃ := by simp [B₃]
    have hvB : v ∈ B₃ := by simp [B₃]
    have hwB : w ∈ B₃ := by simp [B₃]
    let e : Fin 3 ≃ B₃ :=
      { toFun := fun k ↦ match k with
          | 0 => ⟨u, huB⟩
          | 1 => ⟨v, hvB⟩
          | 2 => ⟨w, hwB⟩
        invFun := fun x ↦ if x.1 = u then 0 else if x.1 = v then 1 else 2
        left_inv := fun k ↦ by fin_cases k <;> simp [huv_ne.symm, huw_ne.symm, hvw_ne.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          simp only [B₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> simp [huv_ne.symm, huw_ne.symm, hvw_ne.symm] }
    let T₃ : SimpleGraph B₃ := (pathGraph 3).comap e.symm
    have hT₃_tree : T₃.IsTree :=
      (Iso.isTree_iff (⟨e.symm, Iff.rfl⟩ : T₃ ≃g pathGraph 3)).mpr
        (isTree_pathGraph.mpr (by decide))
    have hT₃_le : T₃ ≤ G.induce B₃ := by
      intro x y hxy
      have hxy' : (pathGraph 3).Adj (e.symm x) (e.symm y) := hxy
      rw [pathGraph_adj] at hxy'
      rw [induce_adj, ← e.apply_symm_apply x, ← e.apply_symm_apply y]
      have hvw : G.Adj v w := hcomp hv.1 hw.1
      generalize e.symm x = i at hxy' ⊢
      generalize e.symm y = j at hxy' ⊢
      fin_cases i <;> fin_cases j <;> simp at hxy' <;> simp [e, huv, huv.symm, hvw, hvw.symm]
    let c₃ : T₃.Coloring Bool := Coloring.mk (fun z ↦ decide (e.symm z = 1)) fun {x y} hxy ↦ by
      have hxy' : (pathGraph 3).Adj (e.symm x) (e.symm y) := hxy
      rw [pathGraph_adj] at hxy'
      generalize e.symm x = i at hxy' ⊢
      generalize e.symm y = j at hxy' ⊢
      fin_cases i <;> fin_cases j <;> simp_all
    have hcu : c₃ ⟨u, huB⟩ = false := by
      have heu : e.symm ⟨u, huB⟩ = 0 := e.symm_apply_eq.mpr rfl
      change decide (e.symm ⟨u, huB⟩ = 1) = false
      rw [heu]
      rfl
    have hcw : c₃ ⟨w, hwB⟩ = false := by
      have hew : e.symm ⟨w, hwB⟩ = 2 := e.symm_apply_eq.mpr rfl
      change decide (e.symm ⟨w, hwB⟩ = 1) = false
      rw [hew]
      rfl
    refine ⟨B₃, T₃, c₃, hB₃_sub, hT₃_le, hT₃_tree, fun y hy ↦ ?_⟩
    rcases hy with hy₁ | hy₂
    · exact ⟨⟨w, hwB⟩, hcomp (hY₁ hy₁) hw.1, hcw⟩
    · exact ⟨⟨u, huB⟩, (hcomp hu.1 (hY₂ hy₂)).symm, hcu⟩

private lemma colorable_induce_add_one_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {A Y : Set V} {y : V} {m : ℕ} (hind : G.IsIndepSet ((A \ Y) ∪ {y}))
    (hcol : (G.induce (Y \ {y})).Colorable m) :
    (G.induce A).Colorable (m + 1) := by
  classical
  obtain ⟨C⟩ := hcol
  let Z : Set V := (A \ Y) ∪ {y}
  have hmem : ∀ {x : V}, x ∈ A → x ∉ Z → x ∈ Y \ {y} := fun {x} hxA hxZ ↦ by
    simp only [Z, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and,
      not_not] at hxZ
    exact ⟨hxZ.1 hxA, hxZ.2⟩
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x.1 ∈ Z then Fin.last m else (C ⟨x.1, hmem x.2 hx⟩).castSucc) ?_⟩
  intro u v huv
  have huvG : G.Adj u.1 v.1 := huv
  split_ifs with hu hv hv
  · exact False.elim (hind hu hv (G.ne_of_adj huvG) huvG)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_injective m).ne (C.valid huvG)

private lemma exists_chromaticCritical_subgraph {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) (hcol_k : G.Colorable k) (hnot_k1 : ¬ G.Colorable (k - 1))
    (hdel : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable (k - 1)) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.IsChromaticCritical k := by
  classical
  let P (m : ℕ) : Prop :=
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.Colorable (k - 1) ∧ H.edgeSet.ncard = m
  have hP : ∃ m : ℕ, P m := ⟨G.edgeSet.ncard, G, le_rfl, hnot_k1, rfl⟩
  obtain ⟨G', hG'_le, hG'_nc, hG'_card⟩ := Nat.find_spec hP
  refine ⟨G', hG'_le, isChromaticCritical_iff.mpr ⟨?_, ?_⟩⟩
  · have hG'_col : G'.Colorable k := hcol_k.mono_left hG'_le
    have hch := chromaticNumber_eq_iff_colorable_not_colorable.mpr
      (show G'.Colorable ((k - 1) + 1) ∧ ¬ G'.Colorable (k - 1) by
        rw [Nat.sub_add_cancel hk]
        exact ⟨hG'_col, hG'_nc⟩)
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at hch
    exact hch
  · intro H hH
    have hlt_k : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr (by omega)
    by_cases hverts : H.verts = Set.univ
    · have hle : H.spanningCoe ≤ G' := H.spanningCoe_le
      have hne : H.spanningCoe ≠ G' := fun heq ↦ hH <| by
        ext u v
        · simp [hverts]
        · exact iff_of_eq (congrArg (fun (K : SimpleGraph V) ↦ K.Adj u v) heq)
      have hlt : H.spanningCoe < G' := lt_of_le_of_ne hle hne
      have hss : H.spanningCoe.edgeSet ⊂ G'.edgeSet := edgeSet_strict_mono hlt
      have hcard_lt : H.spanningCoe.edgeSet.ncard < Nat.find hP :=
        hG'_card ▸ Set.ncard_lt_ncard hss (Set.toFinite _)
      have hcol_sp : H.spanningCoe.Colorable (k - 1) := by
        by_contra hnc
        exact Nat.find_min hP hcard_lt ⟨H.spanningCoe, hle.trans hG'_le, hnc, rfl⟩
      exact (hcol_sp.of_hom H.coeEmbeddingSpanningCoe.toHom).chromaticNumber_le.trans_lt hlt_k
    · have hne_univ : ∃ v : V, v ∉ H.verts := by
        by_contra hall
        push Not at hall
        exact hverts (Set.eq_univ_of_forall hall)
      obtain ⟨v, hv⟩ := hne_univ
      let φ : H.coe →g G.induce ({v}ᶜ : Set V) :=
        { toFun := fun x ↦ ⟨x.1, fun heq ↦ hv (heq ▸ x.2)⟩
          map_rel' := fun {_ _} hxy ↦ hG'_le (H.adj_sub hxy) }
      exact ((hdel v).of_hom φ).chromaticNumber_le.trans_lt hlt_k

private lemma toNat_chromaticNumber_le_of_colorable {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hc : G.Colorable m) : G.chromaticNumber.toNat ≤ m := by
  have hne : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr ⟨m, hc⟩
  have hle := hc.chromaticNumber_le
  rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle
  exact hle

private lemma toNat_chromaticNumber_eq_add_of_isCompleteBetween {V : Type*} [Finite V]
    {G : SimpleGraph V} {A B : Set V} (huniv : A ∪ B = Set.univ)
    (hcomp : G.IsCompleteBetween A B) :
    G.chromaticNumber.toNat =
      (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite V
  let k := G.chromaticNumber.toNat
  let k₁ := (G.induce A).chromaticNumber.toNat
  let k₂ := (G.induce B).chromaticNumber.toNat
  have hle : k ≤ k₁ + k₂ := by
    obtain ⟨C₁⟩ := colorable_chromaticNumber_of_fintype (G.induce A)
    obtain ⟨C₂⟩ := colorable_chromaticNumber_of_fintype (G.induce B)
    have hvB : ∀ {v : V}, v ∉ A → v ∈ B := fun {v} hvA ↦
      ((Set.mem_union v A B).mp (huniv.symm ▸ Set.mem_univ v)).resolve_left hvA
    let C : G.Coloring (Fin (k₁ + k₂)) :=
      Coloring.mk (fun v ↦ finSumFinEquiv <|
        if hv : v ∈ A then Sum.inl (C₁ ⟨v, hv⟩) else Sum.inr (C₂ ⟨v, hvB hv⟩))
        fun {u v} huv ↦ by
          refine finSumFinEquiv.injective.ne ?_
          split_ifs with hu hv hv
          · exact Sum.inl_injective.ne (C₁.valid huv)
          · exact Sum.inl_ne_inr
          · exact Sum.inr_ne_inl
          · exact Sum.inr_injective.ne (C₂.valid huv)
    exact toNat_chromaticNumber_le_of_colorable ⟨C⟩
  have hge : k₁ + k₂ ≤ k := by
    obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype G
    let S₁ : Finset (Fin k) := Finset.univ.image fun a : A ↦ C a.1
    let S₂ : Finset (Fin k) := Finset.univ.image fun b : B ↦ C b.1
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨b, _, hcb⟩ := Finset.mem_image.mp hc₂
      exact C.valid (hcomp a.2 b.2) hcb.symm
    have hcard_le : S₁.card + S₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    let e₁ : S₁ ≃ Fin S₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₁)
    let e₂ : S₂ ≃ Fin S₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₂)
    have hk₁ : k₁ ≤ S₁.card := toNat_chromaticNumber_le_of_colorable
      ⟨Coloring.mk (fun a ↦ e₁ ⟨C a.1, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        fun {a₁ a₂} ha ↦ e₁.injective.ne (Subtype.coe_ne_coe.mp (C.valid ha))⟩
    have hk₂ : k₂ ≤ S₂.card := toNat_chromaticNumber_le_of_colorable
      ⟨Coloring.mk (fun b ↦ e₂ ⟨C b.1, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩)
        fun {b₁ b₂} hb ↦ e₂.injective.ne (Subtype.coe_ne_coe.mp (C.valid hb))⟩
    omega
  omega

private lemma colorable_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.indepNum ≤ 2 → ∀ {t : ℕ}, 1 ≤ t → ¬ G.HasOddCliqueMinor t →
        G.Colorable ((3 * (t - 1) + 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hα t ht hno
    classical
    rcases isEmpty_or_nonempty V with hV_empty | hV_ne
    · exact (Colorable.of_isEmpty 0).mono (Nat.zero_le _)
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht1 : t = 1 := by omega
      subst ht1
      exact hno ((hasOddCliqueMinor_one_iff G).mpr hV_ne)
    by_contra hnot
    let k : ℕ := G.chromaticNumber.toNat
    have hG_col : G.Colorable k := colorable_chromaticNumber_of_fintype G
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
    have hlt_k : (3 * (t - 1) + 1) / 2 < k := by
      by_contra hle
      exact hnot (hG_col.mono (by omega))
    have hk2 : 2 ≤ k := by omega
    have hnot_k1 : ¬ G.Colorable (k - 1) := fun hc ↦ by
      have hle := hc.chromaticNumber_le
      rw [← ENat.natCast_toNat hne_top, Nat.cast_le] at hle
      omega
    have hks := hasOddCliqueMinor_card_ceil_div_three_of_indepNum_le_two hα
    have hks_lt : (Fintype.card V + 2) / 3 ≤ t - 1 := by
      by_contra hge
      exact hno (hks.mono (by omega))
    have hcard_le : Nat.card V ≤ 2 * k - 2 := by
      rw [Nat.card_eq_fintype_card]
      omega
    have hdel : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable (k - 1) := fun v ↦ by
      have hcard_del : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
        rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
          Finset.card_singleton, hcard]
      have hlt_n : Fintype.card ({v}ᶜ : Set V) < n := by
        have hpos : 0 < n := hcard ▸ Fintype.card_pos
        omega
      have hα' : (G.induce ({v}ᶜ : Set V)).indepNum ≤ 2 :=
        ((Embedding.induce (G := G) ({v}ᶜ : Set V)).indepNum_le).trans hα
      have hno' : ¬ (G.induce ({v}ᶜ : Set V)).HasOddCliqueMinor t := fun hm ↦
        hno hm.of_induce
      exact (ih _ hlt_n (G.induce ({v}ᶜ : Set V)) rfl hα' ht hno').mono (by omega)
    obtain ⟨G', hG'_le, hG'_crit⟩ :=
      exists_chromaticCritical_subgraph (by omega : 1 ≤ k) hG_col hnot_k1 hdel
    obtain ⟨X₁, X₂, hX₁_ne, hX₂_ne, hX_disj, hX_univ, hcomp'⟩ :=
      gallai_complete_bipartition hk2 hG'_crit hcard_le
    have hcomp : G.IsCompleteBetween X₁ X₂ := fun x hx y hy ↦ hG'_le (hcomp' hx hy)
    let G₁ := G.induce X₁
    let G₂ := G.induce X₂
    have hk_eq : k = G₁.chromaticNumber.toNat + G₂.chromaticNumber.toNat :=
      toNat_chromaticNumber_eq_add_of_isCompleteBetween hX_univ hcomp
    have hcard_sum : Fintype.card X₁ + Fintype.card X₂ = n := by
      rw [← Set.toFinset_card, ← Set.toFinset_card, ← Finset.card_union_of_disjoint
        (Set.disjoint_toFinset.mpr hX_disj)]
      have hunion : X₁.toFinset ∪ X₂.toFinset = Finset.univ := by
        ext v
        simp [← Set.mem_union, hX_univ]
      rw [hunion, Finset.card_univ, hcard]
    have hcard₁_lt : Fintype.card X₁ < n := by
      obtain ⟨x₂, hx₂⟩ := hX₂_ne
      have hpos₂ : 0 < Fintype.card X₂ := Fintype.card_pos_iff.mpr ⟨⟨x₂, hx₂⟩⟩
      omega
    have hcard₂_lt : Fintype.card X₂ < n := by
      obtain ⟨x₁, hx₁⟩ := hX₁_ne
      have hpos₁ : 0 < Fintype.card X₁ := Fintype.card_pos_iff.mpr ⟨⟨x₁, hx₁⟩⟩
      omega
    have hα₁ : G₁.indepNum ≤ 2 := ((Embedding.induce (G := G) X₁).indepNum_le).trans hα
    have hα₂ : G₂.indepNum ≤ 2 := ((Embedding.induce (G := G) X₂).indepNum_le).trans hα
    let S₁ : Set ℕ := {s : ℕ | G₁.HasOddCliqueMinor s}
    let S₂ : Set ℕ := {s : ℕ | G₂.HasOddCliqueMinor s}
    have hS₁_ne : S₁.Nonempty := by
      obtain ⟨x₁, hx₁⟩ := hX₁_ne
      exact ⟨1, (hasOddCliqueMinor_one_iff G₁).mpr ⟨⟨x₁, hx₁⟩⟩⟩
    have hS₂_ne : S₂.Nonempty := by
      obtain ⟨x₂, hx₂⟩ := hX₂_ne
      exact ⟨1, (hasOddCliqueMinor_one_iff G₂).mpr ⟨⟨x₂, hx₂⟩⟩⟩
    have hS₁_bdd : BddAbove S₁ := ⟨Fintype.card X₁, fun s hs ↦ hs.le_card⟩
    have hS₂_bdd : BddAbove S₂ := ⟨Fintype.card X₂, fun s hs ↦ hs.le_card⟩
    let t₁ : ℕ := sSup S₁
    let t₂ : ℕ := sSup S₂
    have ht₁_mem : G₁.HasOddCliqueMinor t₁ := Nat.sSup_mem hS₁_ne hS₁_bdd
    have ht₂_mem : G₂.HasOddCliqueMinor t₂ := Nat.sSup_mem hS₂_ne hS₂_bdd
    have ht₁_pos : 1 ≤ t₁ := by
      obtain ⟨x₁, hx₁⟩ := hX₁_ne
      exact le_csSup hS₁_bdd ((hasOddCliqueMinor_one_iff G₁).mpr ⟨⟨x₁, hx₁⟩⟩)
    have ht₂_pos : 1 ≤ t₂ := by
      obtain ⟨x₂, hx₂⟩ := hX₂_ne
      exact le_csSup hS₂_bdd ((hasOddCliqueMinor_one_iff G₂).mpr ⟨⟨x₂, hx₂⟩⟩)
    have ht₁_max : ¬ G₁.HasOddCliqueMinor (t₁ + 1) := fun h ↦ by
      have hle : t₁ + 1 ≤ t₁ := le_csSup hS₁_bdd h
      omega
    have ht₂_max : ¬ G₂.HasOddCliqueMinor (t₂ + 1) := fun h ↦ by
      have hle : t₂ + 1 ≤ t₂ := le_csSup hS₂_bdd h
      omega
    have hcol₁ : G₁.Colorable ((3 * t₁ + 1) / 2) := by
      simpa using ih _ hcard₁_lt G₁ rfl hα₁ (by omega : 1 ≤ t₁ + 1) ht₁_max
    have hcol₂ : G₂.Colorable ((3 * t₂ + 1) / 2) := by
      simpa using ih _ hcard₂_lt G₂ rfl hα₂ (by omega : 1 ≤ t₂ + 1) ht₂_max
    have hch₁ : G₁.chromaticNumber.toNat ≤ (3 * t₁ + 1) / 2 :=
      toNat_chromaticNumber_le_of_colorable hcol₁
    have hch₂ : G₂.chromaticNumber.toNat ≤ (3 * t₂ + 1) / 2 :=
      toNat_chromaticNumber_le_of_colorable hcol₂
    have ht₁₂_le : t₁ + t₂ ≤ t - 1 := by
      have hm := hasOddCliqueMinor_add_of_isCompleteBetween hX_disj hcomp ht₁_mem ht₂_mem
      by_contra hgt
      exact hno (hm.mono (by omega))
    let P₁ (m : ℕ) : Prop :=
      ∃ Y : Finset V, (Y : Set V) ⊆ X₁ ∧ (G.induce (Y : Set V)).HasOddCliqueMinor t₁ ∧ Y.card = m
    let P₂ (m : ℕ) : Prop :=
      ∃ Y : Finset V, (Y : Set V) ⊆ X₂ ∧ (G.induce (Y : Set V)).HasOddCliqueMinor t₂ ∧ Y.card = m
    have hP₁ : ∃ m : ℕ, P₁ m := ⟨X₁.toFinset.card, X₁.toFinset, by simp, by
      let e : G₁ ≃g G.induce (X₁.toFinset : Set V) :=
        { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact e.isOddMinor_congr_right.mp ht₁_mem, rfl⟩
    have hP₂ : ∃ m : ℕ, P₂ m := ⟨X₂.toFinset.card, X₂.toFinset, by simp, by
      let e : G₂ ≃g G.induce (X₂.toFinset : Set V) :=
        { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact e.isOddMinor_congr_right.mp ht₂_mem, rfl⟩
    obtain ⟨Y₁, hY₁X, hY₁_minor, hY₁_card⟩ := Nat.find_spec hP₁
    obtain ⟨Y₂, hY₂X, hY₂_minor, hY₂_card⟩ := Nat.find_spec hP₂
    have hY₁_min : ∀ y ∈ Y₁, ¬ (G.induce ((Y₁ : Set V) \ {y})).HasOddCliqueMinor t₁ :=
      fun y hy hmy ↦ by
        have hlt : (Y₁.erase y).card < Nat.find hP₁ := by
          rw [Finset.card_erase_of_mem hy, hY₁_card]
          have := Finset.card_pos.mpr ⟨y, hy⟩
          omega
        refine Nat.find_min hP₁ hlt ⟨Y₁.erase y, ?_, ?_, rfl⟩
        · exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset y Y₁)) hY₁X
        · rw [Finset.coe_erase]
          exact hmy
    have hY₂_min : ∀ y ∈ Y₂, ¬ (G.induce ((Y₂ : Set V) \ {y})).HasOddCliqueMinor t₂ :=
      fun y hy hmy ↦ by
        have hlt : (Y₂.erase y).card < Nat.find hP₂ := by
          rw [Finset.card_erase_of_mem hy, hY₂_card]
          have := Finset.card_pos.mpr ⟨y, hy⟩
          omega
        refine Nat.find_min hP₂ hlt ⟨Y₂.erase y, ?_, ?_, rfl⟩
        · exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.erase_subset y Y₂)) hY₂X
        · rw [Finset.coe_erase]
          exact hmy
    have hY₁_ne : Y₁.Nonempty := by
      have hle : t₁ ≤ Fintype.card (Y₁ : Set V) := hY₁_minor.le_card
      have hcard_eq : Fintype.card (Y₁ : Set V) = Y₁.card :=
        (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe Y₁)
      rw [hcard_eq] at hle
      exact Finset.card_pos.mp (by omega)
    have hY₂_ne : Y₂.Nonempty := by
      have hle : t₂ ≤ Fintype.card (Y₂ : Set V) := hY₂_minor.le_card
      have hcard_eq : Fintype.card (Y₂ : Set V) = Y₂.card :=
        (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe Y₂)
      rw [hcard_eq] at hle
      exact Finset.card_pos.mp (by omega)
    have hcase1 : ∀ {A B : Set V} {YA : Finset V} {tA tB : ℕ},
        Disjoint A B → B.Nonempty → (YA : Set V) ⊆ A → 1 ≤ tA → tA + tB ≤ t - 1 →
        (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat = k →
        (G.induce B).chromaticNumber.toNat ≤ (3 * tB + 1) / 2 →
        (∀ y ∈ YA, ¬ (G.induce ((YA : Set V) \ {y})).HasOddCliqueMinor tA) →
        (∃ y ∈ YA, G.IsIndepSet ((A \ (YA : Set V)) ∪ {y})) → False := by
      intro A B YA tA tB hAB_disj hB_ne hYA htA htAB hk_sum hchB hminA ⟨y, hy, hind⟩
      have hcard_lt : Fintype.card ((YA : Set V) \ {y} : Set V) < n := by
        have hle1 : ((YA : Set V) \ {y}).toFinset.card ≤ A.toFinset.card :=
          Finset.card_le_card (Set.toFinset_subset_toFinset.mpr
            (Set.Subset.trans Set.sdiff_subset hYA))
        obtain ⟨b, hb⟩ := hB_ne
        have hdisj : Disjoint A.toFinset B.toFinset := Set.disjoint_toFinset.mpr hAB_disj
        have hle2 : A.toFinset.card + B.toFinset.card ≤ Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_univ _
        have hposB : 0 < B.toFinset.card := Finset.card_pos.mpr ⟨b, Set.mem_toFinset.mpr hb⟩
        rw [← Set.toFinset_card]
        omega
      have hαA' : (G.induce ((YA : Set V) \ {y})).indepNum ≤ 2 :=
        ((Embedding.induce (G := G) ((YA : Set V) \ {y})).indepNum_le).trans hα
      have hcol_del := ih _ hcard_lt (G.induce ((YA : Set V) \ {y})) rfl hαA' htA (hminA y hy)
      have hcol_A : (G.induce A).Colorable ((3 * (tA - 1) + 1) / 2 + 1) :=
        colorable_induce_add_one_of_isIndepSet hind hcol_del
      have hchA : (G.induce A).chromaticNumber.toNat ≤ (3 * (tA - 1) + 1) / 2 + 1 :=
        toNat_chromaticNumber_le_of_colorable hcol_A
      omega
    by_cases h1 : ∃ y ∈ Y₁, G.IsIndepSet ((X₁ \ (Y₁ : Set V)) ∪ {y})
    · exact hcase1 hX_disj hX₂_ne hY₁X ht₁_pos ht₁₂_le hk_eq.symm hch₂ hY₁_min h1
    by_cases h2 : ∃ y ∈ Y₂, G.IsIndepSet ((X₂ \ (Y₂ : Set V)) ∪ {y})
    · exact hcase1 hX_disj.symm hX₁_ne hY₂X ht₂_pos (by omega)
        ((Nat.add_comm _ _).trans hk_eq.symm) hch₁ hY₂_min h2
    push Not at h1 h2
    have hne_diff₁ : (X₁ \ (Y₁ : Set V)).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      obtain ⟨y₁, hy₁⟩ := hY₁_ne
      refine h1 y₁ hy₁ ?_
      rw [he, Set.empty_union]
      intro a ha b hb hab
      exact False.elim (hab (ha.trans hb.symm))
    have hne_diff₂ : (X₂ \ (Y₂ : Set V)).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      obtain ⟨y₂, hy₂⟩ := hY₂_ne
      refine h2 y₂ hy₂ ?_
      rw [he, Set.empty_union]
      intro a ha b hb hab
      exact False.elim (hab (ha.trans hb.symm))
    obtain ⟨B₃, T₃, c₃, hB₃_sub, hT₃_le, hT₃_tree, hwhite⟩ :=
      case2_tree_of_not_indep hcomp hY₁X hY₂X hne_diff₁ hne_diff₂ fun y hy ↦ h1 y hy
    obtain ⟨B₁₀, c₁₀, hB₁₀, hw₁₀⟩ :=
      hY₁_minor.exists_isOddMinorModel_forall_exists_color_false
    obtain ⟨B₂₀, c₂₀, hB₂₀, hw₂₀⟩ :=
      hY₂_minor.exists_isOddMinorModel_forall_exists_color_false
    obtain ⟨B₁, c₁, hB₁, hB₁_sub, hw₁⟩ := isOddMinorModel_induce_to_ambient hB₁₀ hw₁₀
    obtain ⟨B₂, c₂, hB₂, hB₂_sub, hw₂⟩ := isOddMinorModel_induce_to_ambient hB₂₀ hw₂₀
    have hcomp_Y : G.IsCompleteBetween (Y₁ : Set V) (Y₂ : Set V) :=
      fun _ hx _ hy ↦ hcomp (hY₁X hx) (hY₂X hy)
    have hdisj₁₃ : Disjoint (Y₁ : Set V) B₃ := by
      rw [Set.disjoint_left]
      intro v hvY₁ hvB₃
      rcases hB₃_sub hvB₃ with ⟨_, hv_not⟩ | ⟨hvX₂, _⟩
      · exact hv_not hvY₁
      · exact Set.disjoint_left.mp hX_disj (hY₁X hvY₁) hvX₂
    have hdisj₂₃ : Disjoint (Y₂ : Set V) B₃ := by
      rw [Set.disjoint_left]
      intro v hvY₂ hvB₃
      rcases hB₃_sub hvB₃ with ⟨hvX₁, _⟩ | ⟨_, hv_not⟩
      · exact Set.disjoint_left.mp hX_disj hvX₁ (hY₂X hvY₂)
      · exact hv_not hvY₂
    have hminor_plus : G.HasOddCliqueMinor (t₁ + t₂ + 1) :=
      hasOddCliqueMinor_add_one_of_models hB₁ hB₁_sub hw₁ hB₂ hB₂_sub hw₂ hcomp_Y
        hT₃_le hT₃_tree c₃ hdisj₁₃ hdisj₂₃ hwhite
    have ht₁₂_plus : t₁ + t₂ + 1 ≤ t - 1 := by
      by_contra hgt
      exact hno (hminor_plus.mono (by omega))
    omega

/-- **Proposition `prop:stupid` (`main.tex` L215–217, Appendix A)**: any finite graph `G` with
`α(G) ≤ 2` containing no odd `K_t`-minor (`t ≥ 1`) is `⌈3(t - 1)/2⌉`-colorable (written in
`ℕ` as `(3 * (t - 1) + 1) / 2`). -/
theorem colorable_ceil_three_halves_sub_one_of_not_hasOddCliqueMinor
    {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hα : G.indepNum ≤ 2) (hno : ¬ G.HasOddCliqueMinor t) :
    G.Colorable ((3 * (t - 1) + 1) / 2) := by
  have := Fintype.ofFinite V
  exact colorable_aux (Fintype.card V) G rfl hα ht hno

/-- `chromaticNumber.toNat` form of Proposition `prop:stupid`: for any finite graph `G` with
`α(G) ≤ 2` avoiding odd `K_t`-minors (`t ≥ 1`),
`G.chromaticNumber.toNat ≤ (3 * (t - 1) + 1) / 2`. -/
theorem chromaticNumber_toNat_le_ceil_three_halves_of_not_hasOddCliqueMinor
    {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (hα : G.indepNum ≤ 2) (hno : ¬ G.HasOddCliqueMinor t) :
    G.chromaticNumber.toNat ≤ (3 * (t - 1) + 1) / 2 :=
  toNat_chromaticNumber_le_of_colorable
    (colorable_ceil_three_halves_sub_one_of_not_hasOddCliqueMinor ht hα hno)

end Optimality

end Papers.arxiv_2512_20392
