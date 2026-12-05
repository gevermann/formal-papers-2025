module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun-ichi Maezawa, Akira Saito, "Preorder
   induced by rainbow forbidden subgraphs", arXiv:2502.00667, https://arxiv.org/abs/2502.00667,
   DOI: https://doi.org/10.1016/j.disc.2025.114817. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_00667/README.md.
-/

public import Papers.arxiv_2502_00667.NextMinimum

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Classification of Immediate Successors Above $\{K_{1,3}, K_{1,3}^+\}$: Part (2) ($P_5$)

Formalizes part (2) of Theorem `\ref{next_minimum}` (`arXiv:2502.00667`, Section 5,
lines 2176–2178 and 2257–2323):
- If $H \in \mathcal{H} \setminus \{K_{1,3}, K_{1,3}^+\}$ satisfies $H \le P_5$, then
  $H \simeq P_5$ (`iso_pathGraph_five_of_rainbowPreorder_pathGraph_five`).

The proof constructs the threshold complete-graph coloring `p5ExtSym2 t` on
$\mathrm{Fin}\,5 \oplus (\mathrm{Fin}\,(t - 4) \times \mathrm{Bool})$, forcing any rainbow copy of
$H$ in $K_t$ either to split across a unique bridge edge of color $2$ or to lie wholly inside the
$5$-vertex left part, and rules out $K_{1,3}^+$ and proper subgraphs of $P_5$ in both cases.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.iso_pathGraph_five_of_rainbowPreorder_pathGraph_five`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 5,
Theorem `\label{next_minimum}` part (2) (L2176–2178, proof L2257–2323).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

private def sub3Vert : Fin 5 → Option (Σ i : Fin 3, Fin (if i.val = 0 then 2 else 1))
  | 0 => none
  | 1 => some ⟨0, ⟨0, by decide⟩⟩
  | 2 => some ⟨1, ⟨0, by decide⟩⟩
  | 3 => some ⟨2, ⟨0, by decide⟩⟩
  | 4 => some ⟨0, ⟨1, by decide⟩⟩

private def sub3EquivFin5 :
    Option (Σ i : Fin 3, Fin (if i.val = 0 then 2 else 1)) ≃ Fin 5 where
  toFun
    | none => 0
    | some ⟨i, j⟩ =>
      if i.val = 0 then (if j.val = 0 then 1 else 4)
      else if i.val = 1 then 2
      else 3
  invFun := sub3Vert
  left_inv x := by
    rcases x with _ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · rfl
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> dsimp at hj
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      · rcases (by omega : j = 0) with rfl; rfl
      · rcases (by omega : j = 0) with rfl; rfl
  right_inv i := by fin_cases i <;> rfl

private lemma sub3Vert_adj (i j : Fin 5) :
    (subdividedStar 3).Adj (sub3Vert i) (sub3Vert j) ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(0, 3) ∨ s(i, j) = s(1, 4) := by
  fin_cases i <;> fin_cases j <;> decide

private def p5ExtSym2 (t : ℕ) : Sym2 (Fin 5 ⊕ (Fin (t - 4) × Bool)) → ℕ :=
  Sym2.lift ⟨fun u v ↦ match u, v with
    | .inl a, .inl b =>
        if b.val = a.val + 1 then a.val + 1 else if a.val = b.val + 1 then b.val + 1 else 2
    | .inr p, .inr q => if p.1 = q.1 ∧ p.2 ≠ q.2 then 5 + p.1.val else 2
    | _, _ => 2, by
    intro u v; rcases u with a | p <;> rcases v with b | q
    · dsimp; split_ifs <;> omega
    · rfl
    · rfl
    · dsimp; by_cases hpq : p.1 = q.1
      · rw [hpq]; by_cases hb : p.2 = q.2 <;> simp [hb, eq_comm]
      · simp [hpq, Ne.symm hpq]⟩

private lemma p5ExtSym2_inl_ne_two {t : ℕ} {a b : Fin 5}
    (h : p5ExtSym2 t s(.inl a, .inl b) ≠ 2) : a.val ≤ 1 ↔ b.val ≤ 1 := by
  dsimp [p5ExtSym2] at h
  split_ifs at h <;> omega

private lemma p5ExtSym2_inl_edges {t : ℕ} {a b : Fin 5}
    (h : p5ExtSym2 t s(.inl a, .inl b) ≠ 2) :
    s(a, b) ∈ ({s(0, 1), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
  dsimp [p5ExtSym2] at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  split_ifs at h with h1 h2
  · have ha : a.val = 0 ∨ a.val = 2 ∨ a.val = 3 := by omega
    rcases ha with ha | ha | ha
    · exact Or.inl (Or.inl ⟨Fin.ext ha, Fin.ext (by omega)⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨Fin.ext ha, Fin.ext (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext (by omega)⟩))
  · have hb : b.val = 0 ∨ b.val = 2 ∨ b.val = 3 := by omega
    rcases hb with hb | hb | hb
    · exact Or.inl (Or.inr ⟨Fin.ext (by omega), Fin.ext hb⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨Fin.ext (by omega), Fin.ext hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext (by omega), Fin.ext hb⟩))
  · exact absurd rfl h

private lemma p5Ext_colorCount_and_p5 {t : ℕ} (ht : 4 ≤ t) :
    t ≤ (EdgeLabeling.ofSym2 ⊤ (p5ExtSym2 t)).colorCount ∧
    ¬ (EdgeLabeling.ofSym2 ⊤ (p5ExtSym2 t)).IsRainbowFree (pathGraph 5) := by
  let V := Fin 5 ⊕ (Fin (t - 4) × Bool)
  let C : TopEdgeLabeling V ℕ := EdgeLabeling.ofSym2 ⊤ (p5ExtSym2 t)
  refine ⟨C.le_colorCount_of_injective_fin C.finite_usedColors
    (fun i : Fin t ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_,
    fun hfree ↦ ?_⟩
  · by_cases hi : i.val < 4
    · refine ⟨⟨s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩), fun h ↦ by
        injection h with h; have := congrArg Fin.val h; dsimp at this; omega⟩, ?_⟩
      change p5ExtSym2 t s(.inl ⟨i.val, by omega⟩, .inl ⟨i.val + 1, by omega⟩) = i.val + 1
      dsimp [p5ExtSym2]; simp
    · let j : Fin (t - 4) := ⟨i.val - 4, by omega⟩
      refine ⟨⟨s(.inr (j, false), .inr (j, true)), by intro h; cases h⟩, ?_⟩
      change p5ExtSym2 t s(.inr (j, false), .inr (j, true)) = i.val + 1
      simpa [p5ExtSym2, j] using (by omega : 5 + (i.val - 4) = i.val + 1)
  · let g : Copy (pathGraph 5) (⊤ : SimpleGraph V) :=
      ⟨⟨Sum.inl, fun h ↦ Sum.inl_injective.ne ((pathGraph 5).ne_of_adj h)⟩, Sum.inl_injective⟩
    refine hfree g (isRainbowCopy_of_four_edges C g (s₁ := s(0, 1)) (s₂ := s(1, 2))
      (s₃ := s(2, 3)) (s₄ := s(3, 4)) (c₁ := 1) (c₂ := 2) (c₃ := 3) (c₄ := 4) ?_
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ a b =>
    change (pathGraph 5).Adj a b at hs
    change _ ∧ C.get (.inl a) (.inl b) (g.toHom.map_adj hs) = _ ∨ _
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hs (by decide) |
        exact Or.inl ⟨rfl, rfl⟩ | exact Or.inl ⟨Sym2.eq_swap, rfl⟩ |
        exact Or.inr (Or.inl ⟨rfl, rfl⟩) | exact Or.inr (Or.inl ⟨Sym2.eq_swap, rfl⟩) |
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)) |
        exact Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, rfl⟩))

private lemma p5Ext_case_B_fromEdgeSet_iso (lo hi : Fin 5) (hlo : lo.val ≤ 1) (hhi : 2 ≤ hi.val)
    (hnon : s(lo, hi) ∉ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5)))) :
    Nonempty (SimpleGraph.fromEdgeSet
      (({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5))) :
        Set (Sym2 (Fin 5))) ≃g pathGraph 5) ∨
    Nonempty (SimpleGraph.fromEdgeSet
      (({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5))) :
        Set (Sym2 (Fin 5))) ≃g subdividedStar 3) := by
  have mkIsoP5 : ∀ (σ : Equiv.Perm (Fin 5)),
      (∀ u v : Fin 5,
        (u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5)))) ↔
          (pathGraph 5).Adj (σ u) (σ v)) →
      Nonempty (SimpleGraph.fromEdgeSet
        (({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5))) :
          Set (Sym2 (Fin 5))) ≃g pathGraph 5) := fun σ hmap ↦
    ⟨⟨σ, fun {u v} ↦ by rw [fromEdgeSet_adj, Finset.mem_coe, and_comm]; exact (hmap u v).symm⟩⟩
  have mkIsoSub : ∀ (σ : Equiv.Perm (Fin 5)),
      (∀ u v : Fin 5,
        (u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5)))) ↔
          (subdividedStar 3).Adj (sub3Vert (σ u)) (sub3Vert (σ v))) →
      Nonempty (SimpleGraph.fromEdgeSet
        (({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5))) :
          Set (Sym2 (Fin 5))) ≃g subdividedStar 3) := fun σ hmap ↦
    ⟨⟨σ.trans sub3EquivFin5.symm, fun {u v} ↦ by
      rw [fromEdgeSet_adj, Finset.mem_coe, and_comm]
      exact (hmap u v).symm⟩⟩
  rcases (by omega : lo.val = 0 ∨ lo.val = 1) with hl | hl <;>
    rcases (by omega : hi.val = 2 ∨ hi.val = 3 ∨ hi.val = 4) with hh | hh | hh
  · obtain rfl : lo = 0 := Fin.ext hl; obtain rfl : hi = 2 := Fin.ext hh
    exact Or.inl (mkIsoP5 ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)
  · obtain rfl : lo = 0 := Fin.ext hl; obtain rfl : hi = 3 := Fin.ext hh
    exact Or.inr (mkIsoSub ⟨![1, 4, 2, 0, 3], ![3, 0, 2, 4, 1],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      fun u v ↦ by simp only [sub3Vert_adj]; fin_cases u <;> fin_cases v <;> decide)
  · obtain rfl : lo = 0 := Fin.ext hl; obtain rfl : hi = 4 := Fin.ext hh
    exact Or.inl (mkIsoP5 ⟨![1, 0, 4, 3, 2], ![1, 0, 4, 3, 2],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)
  · obtain rfl : lo = 1 := Fin.ext hl; obtain rfl : hi = 2 := Fin.ext hh
    exact absurd (by decide) hnon
  · obtain rfl : lo = 1 := Fin.ext hl; obtain rfl : hi = 3 := Fin.ext hh
    exact Or.inr (mkIsoSub ⟨![4, 1, 2, 0, 3], ![3, 1, 2, 4, 0],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      fun u v ↦ by simp only [sub3Vert_adj]; fin_cases u <;> fin_cases v <;> decide)
  · obtain rfl : lo = 1 := Fin.ext hl; obtain rfl : hi = 4 := Fin.ext hh
    exact Or.inl (mkIsoP5 ⟨![0, 1, 4, 3, 2], ![0, 1, 4, 3, 2],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      fun u v ↦ by fin_cases u <;> fin_cases v <;> decide)

private lemma p5Ext_case_B_iso {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hcard5 : Fintype.card W = 5) (hE4 : H.edgeFinset.card = 4)
    {a₀ b₀ : Fin 5}
    (hnon_path : s(a₀, b₀) ∉ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5))))
    (f : W → Fin 5) (hf_inj : Function.Injective f)
    (hf_edges : ∀ {u v : W}, H.Adj u v →
      s(f u, f v) ∈ ({s(0, 1), s(2, 3), s(3, 4), s(a₀, b₀)} : Finset (Sym2 (Fin 5)))) :
    Nonempty (H ≃g pathGraph 5) ∨ Nonempty (H ≃g subdividedStar 3) := by
  classical
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet
    (({s(0, 1), s(2, 3), s(3, 4), s(a₀, b₀)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5)))
  let cG : Copy H G :=
    ⟨⟨f, fun {u v} huv ↦ by
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      exact ⟨hf_edges huv, hf_inj.ne huv.ne⟩⟩, hf_inj⟩
  have hG_sub : G.edgeFinset ⊆ {s(0, 1), s(2, 3), s(3, 4), s(a₀, b₀)} := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe] at he
    exact he.1
  have hG_le4 : G.edgeFinset.card ≤ 4 :=
    (Finset.card_le_card hG_sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right Finset.card_le_two 1)) 1))
  have hG_ge4 : 4 ≤ G.edgeFinset.card := by
    calc 4 = H.edgeFinset.card := hE4.symm
      _ = Fintype.card H.edgeSet := H.card_edgeSet.symm
      _ ≤ Fintype.card G.edgeSet :=
          Fintype.card_le_of_injective cG.mapEdgeSet cG.mapEdgeSet.injective
      _ = G.edgeFinset.card := G.card_edgeSet
  have hE_eq : H.edgeFinset.card = G.edgeFinset.card := by
    rw [hE4]; exact (le_antisymm hG_le4 hG_ge4).symm
  let eHG : H ≃g G := isoOfCopyEdgeFinsetCardEq cG (by rw [hcard5, Fintype.card_fin])
    (by convert hE_eq)
  have hG_conn : G.Connected := eHG.connected_iff.mp hconn
  let lo := min a₀ b₀; let hi := max a₀ b₀
  have hlo_hi : s(a₀, b₀) = s(lo, hi) := by
    rcases le_total a₀ b₀ with h | h
    · simp [lo, hi, h]
    · rw [Sym2.eq_swap]; simp [lo, hi, h]
  have hlo_le : lo.val ≤ hi.val := min_le_max
  have hbridge : lo.val ≤ 1 ∧ 2 ≤ hi.val := by
    by_contra hnot
    have hsplit : (lo.val ≤ 1 ∧ hi.val ≤ 1) ∨ (2 ≤ lo.val ∧ 2 ≤ hi.val) := by omega
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h02 : ¬ G.Reachable 0 2 := fun hr ↦ by
        obtain ⟨p⟩ := hr
        have aux : ∀ {x y : Fin 5}, G.Walk x y → x.val ≤ 1 → y.val ≤ 1 := by
          intro x y p
          induction p with
          | nil => exact id
          | @cons x z _ hxz _ ih =>
            intro hx; apply ih
            rw [fromEdgeSet_adj, Finset.mem_coe] at hxz
            rcases hxz with ⟨hm, _⟩
            rw [hlo_hi] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hs | hs | hs | hs <;> rw [Sym2.eq_iff] at hs
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have := aux p (by decide)
        omega
      exact h02 (hG_conn.preconnected 0 2)
    · have h02 : ¬ G.Reachable 2 0 := fun hr ↦ by
        obtain ⟨p⟩ := hr
        have aux : ∀ {x y : Fin 5}, G.Walk x y → 2 ≤ x.val → 2 ≤ y.val := by
          intro x y p
          induction p with
          | nil => exact id
          | @cons x z _ hxz _ ih =>
            intro hx; apply ih
            rw [fromEdgeSet_adj, Finset.mem_coe] at hxz
            rcases hxz with ⟨hm, _⟩
            rw [hlo_hi] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hs | hs | hs | hs <;> rw [Sym2.eq_iff] at hs
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
            · rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        have := aux p (by decide)
        omega
      exact h02 (hG_conn.preconnected 2 0)
  have hG_eq : G = SimpleGraph.fromEdgeSet
      (({s(0, 1), s(2, 3), s(3, 4), s(lo, hi)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
    dsimp only [G]; rw [hlo_hi]
  rw [hG_eq] at eHG
  rcases p5Ext_case_B_fromEdgeSet_iso lo hi hbridge.1 hbridge.2 (hlo_hi ▸ hnon_path) with
    h | h
  · obtain ⟨e⟩ := h; exact Or.inl ⟨eHG.trans e⟩
  · obtain ⟨e⟩ := h; exact Or.inr ⟨eHG.trans e⟩

/-- If $H \in \mathcal{H}$ is isomorphic to neither $K_{1,3}$ nor $K_{1,3}^+$ and satisfies
$H \le P_5$ in the rainbow-forbidden preorder, then $H \simeq P_5$. -/
theorem iso_pathGraph_five_of_rainbowPreorder_pathGraph_five {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : IsInFamilyH H)
    (hne1 : IsEmpty (H ≃g starGraph (0 : Fin 4)))
    (hne2 : IsEmpty (H ≃g subdividedStar 3))
    (hle : RainbowPreorder H (pathGraph 5)) : Nonempty (H ≃g pathGraph 5) := by
  classical
  have := Fintype.ofFinite W
  by_contra hnP5
  have hneP5 : IsEmpty (H ≃g pathGraph 5) := ⟨fun e ↦ hnP5 ⟨e⟩⟩
  have hT : H.IsTree := isTree_of_rainbowPreorder_isTree hH (isInFamilyH_pathGraph (by omega))
    ((isTree_pathGraph (n := 5)).mpr (by omega)) hle
  have hcard5 : 5 ≤ Fintype.card W :=
    five_le_card_of_isInFamilyH_of_isTree_of_not_starThree hH hT hne1
  have hnot_subP5 : ¬ (H ⊑ pathGraph 5) := fun ⟨g⟩ ↦ by
    have hV : Fintype.card W = 5 := by
      have hle' := Fintype.card_le_of_injective g g.injective
      rw [Fintype.card_fin] at hle'; omega
    have hEH : H.edgeFinset.card = 4 := by have h := hT.card_edgeFinset; omega
    have hEP5 : (pathGraph 5).edgeFinset.card = 4 := by
      have h := ((isTree_pathGraph (n := 5)).mpr (by omega)).card_edgeFinset
      rw [Fintype.card_fin] at h; omega
    exact hneP5.false
      (isoOfCopyEdgeFinsetCardEq g (by rw [hV, Fintype.card_fin]) (hEH.trans hEP5.symm))
  obtain ⟨t₀, _, hforall⟩ := hle.exists_threshold_forall_finite
  let t := max t₀ 4
  have ht4 : 4 ≤ t := le_max_right _ _
  have ht0 : t₀ ≤ t := le_max_left _ _
  let V := Fin 5 ⊕ (Fin (t - 4) × Bool)
  let C : TopEdgeLabeling V ℕ := EdgeLabeling.ofSym2 ⊤ (p5ExtSym2 t)
  obtain ⟨hcnt, hnotP5⟩ := p5Ext_colorCount_and_p5 ht4
  have hnotH : ¬ C.IsRainbowFree H := fun hfreeH ↦ hnotP5 (hforall C (ht0.trans hcnt) hfreeH)
  obtain ⟨f, hf⟩ := EdgeLabeling.not_isRainbowFree_iff.mp hnotH
  have hcol_get : ∀ {u v : V} (huv : u ≠ v), C.get u v huv = p5ExtSym2 t s(u, v) :=
    fun huv ↦ EdgeLabeling.ofSym2_get ⊤ (p5ExtSym2 t) huv
  have hex_inl : ∃ w₀ : W, (f w₀).isLeft := by
    by_contra hall_inr; push Not at hall_inr
    have hget_inr : ∀ w : W, ∃ p : Fin (t - 4) × Bool, f w = .inr p := fun w ↦ by
      rcases hfw : f w with a | p
      · exfalso; have := hall_inr w; simp [hfw] at this
      · exact ⟨p, rfl⟩
    choose gfun hgfun using hget_inr
    have hfibers : (Finset.univ.image (fun w : W ↦ (gfun w).1)).card ≤ 2 := by
      by_contra hgt
      obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩ :=
        Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.image (fun w : W ↦ (gfun w).1)).card)
      rw [Finset.mem_image] at hj₁ hj₂ hj₃
      obtain ⟨w₁, _, hw₁⟩ := hj₁; obtain ⟨w₂, _, hw₂⟩ := hj₂; obtain ⟨w₃, _, hw₃⟩ := hj₃
      have step_leave : ∀ {x y : W} (p : H.Walk x y), (gfun x).1 ≠ (gfun y).1 →
          ∃ u v : W, H.Adj u v ∧ (gfun u).1 = (gfun x).1 ∧ (gfun v).1 ≠ (gfun x).1 := by
        intro x y p
        induction p with
        | nil => intro h; exact (h rfl).elim
        | @cons a b _ hab _ ih =>
          intro hxy
          by_cases heq : (gfun b).1 = (gfun a).1
          · obtain ⟨u, v, huv, hu, hv⟩ := ih (heq ▸ hxy)
            exact ⟨u, v, huv, hu.trans heq, heq ▸ hv⟩
          · exact ⟨a, b, hab, rfl, heq⟩
      have htwo_unique : ∀ {u₁ v₁ u₂ v₂ : W} (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
          (gfun u₁).1 ≠ (gfun v₁).1 → (gfun u₂).1 ≠ (gfun v₂).1 → s(u₁, v₁) = s(u₂, v₂) := by
        intro u₁ v₁ u₂ v₂ h₁ h₂ hn₁ hn₂
        apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂
        have hc1 : C.get (f u₁) (f v₁) (f.toHom.map_adj h₁) = 2 := by
          rw [hcol_get, hgfun u₁, hgfun v₁]; dsimp [p5ExtSym2]; simp [hn₁]
        have hc2 : C.get (f u₂) (f v₂) (f.toHom.map_adj h₂) = 2 := by
          rw [hcol_get, hgfun u₂, hgfun v₂]; dsimp [p5ExtSym2]; simp [hn₂]
        exact hc1.trans hc2.symm
      obtain ⟨p₂⟩ := hT.connected.preconnected w₂ w₁
      obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := step_leave p₂ (by rw [hw₂, hw₁]; exact h12.symm)
      obtain ⟨p₃⟩ := hT.connected.preconnected w₃ w₁
      obtain ⟨u₃, v₃, hadj₃, hu₃, hv₃⟩ := step_leave p₃ (by rw [hw₃, hw₁]; exact h13.symm)
      have hne_s : s(u₂, v₂) ≠ s(u₃, v₃) := by
        rw [ne_eq, Sym2.eq_iff]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h23 (by rw [← hw₂, ← hu₂, hu₃, hw₃])
        · obtain ⟨p₁⟩ := hT.connected.preconnected w₁ w₂
          obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := step_leave p₁ (by rw [hw₁, hw₂]; exact h12)
          have hs12 := htwo_unique hadj₁ hadj₂ (fun h ↦ hv₁ (h.symm.trans hu₁))
            (fun h ↦ hv₂ (h.symm.trans hu₂))
          rw [Sym2.eq_iff] at hs12
          rcases hs12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h12 (by rw [← hw₁, ← hu₁, hu₂, hw₂])
          · exact h13 (by rw [← hw₁, ← hu₁, hu₃, hw₃])
      exact hne_s (htwo_unique hadj₂ hadj₃ (fun h ↦ hv₂ (h.symm.trans hu₂))
        (fun h ↦ hv₃ (h.symm.trans hu₃)))
    have hgfun_inj : Function.Injective gfun := fun a b hab ↦
      f.injective ((hgfun a).trans ((congrArg Sum.inr hab).trans (hgfun b).symm))
    have hsub_prod : Finset.univ.image gfun ⊆
        (Finset.univ.image (fun w : W ↦ (gfun w).1)) ×ˢ (Finset.univ : Finset Bool) := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w), Finset.mem_univ _⟩
    have hle4 : Fintype.card W ≤ 4 := by
      calc Fintype.card W = (Finset.univ.image gfun).card :=
            (Finset.card_image_of_injective _ hgfun_inj).symm
        _ ≤ ((Finset.univ.image (fun w : W ↦ (gfun w).1)) ×ˢ (Finset.univ : Finset Bool)).card :=
            Finset.card_le_card hsub_prod
        _ = (Finset.univ.image (fun w : W ↦ (gfun w).1)).card * 2 := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
        _ ≤ 4 := by omega
    omega
  obtain ⟨w₀, hw₀⟩ := hex_inl
  by_cases hcross : ∃ u₀ v₀ : W, H.Adj u₀ v₀ ∧ (f u₀).isLeft ≠ (f v₀).isLeft
  · obtain ⟨u_l, v_r, hadj_lr, a_l, p_r, hu_l, hv_r⟩ :
        ∃ (u_l v_r : W), H.Adj u_l v_r ∧ ∃ (a_l : Fin 5) (p_r : Fin (t - 4) × Bool),
          f u_l = .inl a_l ∧ f v_r = .inr p_r := by
      obtain ⟨u₀, v₀, hadj₀, hcross₀⟩ := hcross
      rcases h1 : f u₀ with a | p <;> rcases h2 : f v₀ with b | q
      · rw [h1, h2] at hcross₀; simp at hcross₀
      · exact ⟨u₀, v₀, hadj₀, a, q, h1, h2⟩
      · exact ⟨v₀, u₀, hadj₀.symm, b, p, h2, h1⟩
      · rw [h1, h2] at hcross₀; simp at hcross₀
    have hc0_two : C.get (f u_l) (f v_r) (f.toHom.map_adj hadj_lr) = 2 := by
      rw [hcol_get, hu_l, hv_r]; rfl
    have hno_other_two : ∀ {u v : W} (huv : H.Adj u v),
        s(u, v) ≠ s(u_l, v_r) → C.get (f u) (f v) (f.toHom.map_adj huv) ≠ 2 := fun huv hne heq ↦
      hne ((EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) huv hadj_lr (heq.trans hc0_two.symm))
    have step_ne2 : ∀ {x y : W}, H.Adj x y → s(x, y) ≠ s(u_l, v_r) →
        ((f x).isLeft = (f y).isLeft) ∧
        (∀ ax ay : Fin 5, f x = .inl ax → f y = .inl ay → (ax.val ≤ 1 ↔ ay.val ≤ 1)) ∧
        (∀ px py : Fin (t - 4) × Bool, f x = .inr px → f y = .inr py → px.1 = py.1) := by
      intro x y hxy hne
      have hne2 := hno_other_two hxy hne
      rw [hcol_get] at hne2
      rcases hfx : f x with ax | px <;> rcases hfy : f y with ay | py
      · rw [hfx, hfy] at hne2
        refine ⟨rfl, fun aa ab ha hb ↦ ?_, fun _ _ h _ ↦ by simp at h⟩
        cases ha; cases hb
        exact p5ExtSym2_inl_ne_two hne2
      · rw [hfx, hfy] at hne2; exact absurd rfl hne2
      · rw [hfx, hfy] at hne2; exact absurd rfl hne2
      · rw [hfx, hfy] at hne2
        refine ⟨rfl, fun _ _ h _ ↦ by simp at h, fun pa pb ha hb ↦ ?_⟩
        cases ha; cases hb
        dsimp [p5ExtSym2] at hne2; split_ifs at hne2 with hpq
        · exact hpq.1
        · exact absurd rfl hne2
    have walk_no_z : ∀ {z a b : W} (q : H.Walk a b), (z = u_l ∨ z = v_r) → z ∉ q.support →
        ((f a).isLeft = (f b).isLeft) ∧
        (∀ aa ab : Fin 5, f a = .inl aa → f b = .inl ab → (aa.val ≤ 1 ↔ ab.val ≤ 1)) ∧
        (∀ pa pb : Fin (t - 4) × Bool, f a = .inr pa → f b = .inr pb → pa.1 = pb.1) := by
      intro z a b q hz hnot
      induction q with
      | nil =>
        exact ⟨rfl, fun _ _ ha hb ↦ by rw [ha] at hb; cases hb; rfl,
          fun _ _ ha hb ↦ by rw [ha] at hb; cases hb; rfl⟩
      | @cons x y _ hxy q' ih =>
        rw [Walk.support_cons, List.mem_cons, not_or] at hnot
        have hx_ne : x ≠ z := Ne.symm hnot.1
        have hy_ne : y ≠ z := fun h ↦ hnot.2 (h ▸ q'.start_mem_support)
        have hs_ne : s(x, y) ≠ s(u_l, v_r) := by
          rw [ne_eq, Sym2.eq_iff]
          rcases hz with rfl | rfl <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> contradiction
        obtain ⟨hs1, hs2, hs3⟩ := step_ne2 hxy hs_ne
        obtain ⟨ih1, ih2, ih3⟩ := ih hnot.2
        refine ⟨hs1.trans ih1, fun aa ab ha hb ↦ ?_, fun pa pb ha hb ↦ ?_⟩
        · have hyL : (f y).isLeft = true := by rw [← hs1, ha]; rfl
          rcases hfy : f y with ay | py
          · exact (hs2 aa ay ha hfy).trans (ih2 ay ab hfy hb)
          · simp [hfy] at hyL
        · have hyL : (f y).isLeft = false := by rw [← hs1, ha]; rfl
          rcases hfy : f y with ay | py
          · simp [hfy] at hyL
          · exact (hs3 pa py ha hfy).trans (ih3 py pb hfy hb)
    have hw_inr : ∀ {w : W} {q : Fin (t - 4) × Bool}, f w = .inr q → q.1 = p_r.1 := by
      intro w q hfw
      obtain ⟨pw⟩ := hT.connected.preconnected v_r w
      rcases pw.toPath with ⟨p, hp⟩
      cases p with
      | nil => rw [hv_r] at hfw; cases hfw; rfl
      | @cons _ y _ hvy q' =>
        have hsup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hsup
        obtain ⟨hleft, _, hinr⟩ := walk_no_z q' (Or.inr rfl) hsup.1
        by_cases hy : y = u_l
        · subst hy; have : (f w).isLeft = true := by rw [← hleft, hu_l]; rfl
          simp [hfw] at this
        · have hs_ne : s(v_r, y) ≠ s(u_l, v_r) := by
            rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, hy_eq⟩ | ⟨_, hy_eq⟩)
            · exact hvy.ne hy_eq.symm
            · exact hy hy_eq
          obtain ⟨hs1, _, hs3⟩ := step_ne2 hvy hs_ne
          have hyL : (f y).isLeft = false := by rw [← hs1, hv_r]; rfl
          rcases hfy : f y with ay | py
          · simp [hfy] at hyL
          · exact (hinr py q hfy hfw).symm.trans (hs3 p_r py hv_r hfy).symm
    have hw_inl : ∀ {w : W} {a : Fin 5}, f w = .inl a → (a.val ≤ 1 ↔ a_l.val ≤ 1) := by
      intro w a hfw
      obtain ⟨pw⟩ := hT.connected.preconnected u_l w
      rcases pw.toPath with ⟨p, hp⟩
      cases p with
      | nil => rw [hu_l] at hfw; cases hfw; rfl
      | @cons _ y _ huy q' =>
        have hsup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hsup
        obtain ⟨hleft, hinl, _⟩ := walk_no_z q' (Or.inl rfl) hsup.1
        by_cases hy : y = v_r
        · subst hy; have : (f w).isLeft = false := by rw [← hleft, hv_r]; rfl
          simp [hfw] at this
        · have hs_ne : s(u_l, y) ≠ s(u_l, v_r) := by
            rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, hy_eq⟩ | ⟨_, hy_eq⟩)
            · exact hy hy_eq
            · exact huy.ne hy_eq.symm
          obtain ⟨hs1, hs2, _⟩ := step_ne2 huy hs_ne
          have hyL : (f y).isLeft = true := by rw [← hs1, hu_l]; rfl
          rcases hfy : f y with ay | py
          · exact (hinl ay a hfy hfw).symm.trans (hs2 a_l ay hu_l hfy).symm
          · simp [hfy] at hyL
    by_cases ha_le1 : a_l.val ≤ 1
    · let S_sub : Finset V :=
        {.inl 0, .inl 1, .inr (p_r.1, false), .inr (p_r.1, true)}
      have himg : Finset.univ.image f ⊆ S_sub := by
        intro x hx
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
        rcases hfw : f w with a | ⟨j, b⟩
        · have ha := (hw_inl hfw).mpr ha_le1
          rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
          · have : a = 0 := Fin.ext ha0; simp [this, S_sub]
          · have : a = 1 := Fin.ext ha1; simp [this, S_sub]
        · have hj := hw_inr hfw; dsimp at hj; subst hj
          cases b <;> simp [S_sub]
      have hcard_le4 : Fintype.card W ≤ 4 := by
        calc Fintype.card W = (Finset.univ.image f).card :=
              (Finset.card_image_of_injective _ f.injective).symm
          _ ≤ S_sub.card := Finset.card_le_card himg
          _ ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      omega
    · have ha_ge2 : 2 ≤ a_l.val := by omega
      let g : W → Fin 5 := fun w ↦ match f w with
        | .inl a => if a.val = 2 then 0 else if a.val = 3 then 1 else 2
        | .inr q => if q.2 = p_r.2 then 3 else 4
      have hg_inj : Function.Injective g := fun u v huv ↦ by
        rcases hfu : f u with au | pu <;> rcases hfv : f v with av | pv <;>
          dsimp only [g] at huv <;> rw [hfu, hfv] at huv <;> dsimp only at huv
        · have hau : 2 ≤ au.val := by have := (hw_inl hfu).mp; omega
          have hav : 2 ≤ av.val := by have := (hw_inl hfv).mp; omega
          have hlu := au.isLt; have hlv := av.isLt
          have heqv : au = av := by
            split_ifs at huv <;> have hv := congrArg Fin.val huv <;>
              exact Fin.ext (by dsimp at hv; omega)
          exact f.injective (hfu.trans ((congrArg Sum.inl heqv).trans hfv.symm))
        · exfalso; split_ifs at huv <;> cases huv
        · exfalso; split_ifs at huv <;> cases huv
        · have hpu := hw_inr hfu; have hpv := hw_inr hfv
          have hpb : pu.2 = pv.2 := by
            by_cases b1 : pu.2 = p_r.2 <;> by_cases b2 : pv.2 = p_r.2
            · exact b1.trans b2.symm
            · simp only [b1, ↓reduceIte, b2] at huv; cases huv
            · simp only [b1, ↓reduceIte, b2] at huv; cases huv
            · exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ b1 b2
          exact f.injective
            (hfu.trans ((congrArg Sum.inr (Prod.ext (hpu.trans hpv.symm) hpb)).trans hfv.symm))
      have hV5 : Fintype.card W = 5 := by
        have hle' := Fintype.card_le_of_injective g hg_inj
        rw [Fintype.card_fin] at hle'; omega
      have hE4 : H.edgeFinset.card = 4 := by have h := hT.card_edgeFinset; omega
      have hg_vr : g v_r = 3 := by simp [g, hv_r]
      have hg_edges : ∀ {u v : W}, H.Adj u v →
          s(g u, g v) ∈ ({s(0, 1), s(1, 2), s(3, 4), s(g u_l, 3)} : Finset (Sym2 (Fin 5))) := by
        intro u v huv
        by_cases hs : s(u, v) = s(u_l, v_r)
        · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hg_vr]
          · simp [hg_vr, Sym2.eq_swap]
        · have hne2 := hno_other_two huv hs
          rw [hcol_get] at hne2
          rcases hfu : f u with au | pu <;> rcases hfv : f v with av | pv
          · have hau : 2 ≤ au.val := by have := (hw_inl hfu).mp; omega
            have hav : 2 ≤ av.val := by have := (hw_inl hfv).mp; omega
            rw [hfu, hfv] at hne2
            have hed := p5ExtSym2_inl_edges hne2
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hed ⊢
            dsimp [g]; rw [hfu, hfv]; dsimp only
            rcases hed with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
              (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exfalso; rw [h1] at hau; omega
            · exfalso; rw [h2] at hav; omega
            · rw [h1, h2]; left; exact Or.inl ⟨rfl, rfl⟩
            · rw [h1, h2]; left; exact Or.inr ⟨rfl, rfl⟩
            · rw [h1, h2]; right; left; exact Or.inl ⟨rfl, rfl⟩
            · rw [h1, h2]; right; left; exact Or.inr ⟨rfl, rfl⟩
          · rw [hfu, hfv] at hne2; exact absurd rfl hne2
          · rw [hfu, hfv] at hne2; exact absurd rfl hne2
          · rw [hfu, hfv] at hne2
            dsimp [p5ExtSym2] at hne2; split_ifs at hne2 with hpq
            · dsimp only [g]; rw [hfu, hfv]; dsimp only
              by_cases b1 : pu.2 = p_r.2
              · have b2 : pv.2 ≠ p_r.2 := fun h ↦ hpq.2 (b1.trans h.symm)
                simp [b1, b2]
              · have b2 : pv.2 = p_r.2 :=
                  (by decide : ∀ a b c : Bool, a ≠ c → a ≠ b → b = c) _ _ _ b1 hpq.2
                simp [b1, b2, Sym2.eq_swap]
            · exact absurd rfl hne2
      fin_cases a_l
      · simp at ha_ge2
      · simp at ha_ge2
      · have hg_ul : g u_l = 0 := by simp [g, hu_l]
        let σ : Fin 5 → Fin 5 := ![2, 1, 0, 3, 4]
        have hσ : Function.Injective σ := by decide
        refine hnot_subP5 ⟨⟨⟨σ ∘ g, fun {u v} huv ↦ ?_⟩, hσ.comp hg_inj⟩⟩
        have hm := hg_edges huv; rw [hg_ul] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
          (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          simp only [Function.comp_apply, h1, h2] <;> decide
      · have hg_ul : g u_l = 1 := by simp [g, hu_l]
        let σ : Fin 5 → Fin 5 := ![2, 0, 3, 1, 4]
        have hσ : Function.Injective σ := by decide
        have hadj_sub : ∀ {u v : W}, H.Adj u v →
            (subdividedStar 3).Adj (sub3Vert ((σ ∘ g) u)) (sub3Vert ((σ ∘ g) v)) := by
          intro u v huv
          have hm := hg_edges huv; rw [hg_ul] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
          rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
            (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
            simp only [Function.comp_apply, h1, h2, sub3Vert_adj] <;> decide
        let cSub : Copy H (subdividedStar 3) :=
          ⟨⟨fun u ↦ sub3Vert ((σ ∘ g) u), hadj_sub⟩,
            sub3EquivFin5.symm.injective.comp (hσ.comp hg_inj)⟩
        have hES : (subdividedStar 3).edgeFinset.card = 4 :=
          card_edgeFinset_subdividedStar (by omega)
        exact hne2.false (isoOfCopyEdgeFinsetCardEq cSub
          (by rw [hV5, card_verts_subdividedStar (by omega)]) (hE4.trans hES.symm))
      · have hg_ul : g u_l = 2 := by simp [g, hu_l]
        refine hnot_subP5 ⟨⟨⟨g, fun {u v} huv ↦ ?_⟩, hg_inj⟩⟩
        have hm := hg_edges huv; rw [hg_ul] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
          (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          simp only [h1, h2] <;> decide
  · push Not at hcross
    have hall_inl : ∀ w : W, ∃ a : Fin 5, f w = .inl a := fun w ↦ by
      obtain ⟨pw⟩ := hT.connected.preconnected w₀ w
      have aux : ∀ {x y : W} (q : H.Walk x y), (f x).isLeft → (f y).isLeft := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x z _ hxz _ ih =>
          intro hx
          exact ih ((hcross x z hxz) ▸ hx)
      rcases hfw : f w with a | q
      · exact ⟨a, rfl⟩
      · exfalso; have := aux pw hw₀; simp [hfw] at this
    choose gfun hgfun using hall_inl
    have hgfun_inj : Function.Injective gfun := fun a b hab ↦
      f.injective ((hgfun a).trans ((congrArg Sum.inl hab).trans (hgfun b).symm))
    have hV5 : Fintype.card W = 5 := by
      have hle := Fintype.card_le_of_injective gfun hgfun_inj
      rw [Fintype.card_fin] at hle; omega
    have hE4 : H.edgeFinset.card = 4 := by have h := hT.card_edgeFinset; omega
    have hex_nonpath : ∃ u₀ v₀ : W, H.Adj u₀ v₀ ∧
        s(gfun u₀, gfun v₀) ∉ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
      by_contra hno; push Not at hno
      apply hnot_subP5
      refine ⟨⟨⟨gfun, fun {u v} huv ↦ ?_⟩, hgfun_inj⟩⟩
      have hm := hno u v huv
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
      rcases hm with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> decide
    obtain ⟨u₀, v₀, hadj₀, hnon_path⟩ := hex_nonpath
    have hc0_two : C.get (f u₀) (f v₀) (f.toHom.map_adj hadj₀) = 2 := by
      rw [hcol_get, hgfun u₀, hgfun v₀]
      dsimp [p5ExtSym2]
      have h12 : ¬ ((gfun v₀).val = (gfun u₀).val + 1) := fun h ↦ by
        rcases (by omega : (gfun u₀).val = 0 ∨ (gfun u₀).val = 1 ∨
            (gfun u₀).val = 2 ∨ (gfun u₀).val = 3) with hu | hu | hu | hu
        · apply hnon_path
          rw [(Fin.ext hu : gfun u₀ = 0), (Fin.ext (by omega) : gfun v₀ = 1)]; decide
        · apply hnon_path
          rw [(Fin.ext hu : gfun u₀ = 1), (Fin.ext (by omega) : gfun v₀ = 2)]; decide
        · apply hnon_path
          rw [(Fin.ext hu : gfun u₀ = 2), (Fin.ext (by omega) : gfun v₀ = 3)]; decide
        · apply hnon_path
          rw [(Fin.ext hu : gfun u₀ = 3), (Fin.ext (by omega) : gfun v₀ = 4)]; decide
      have h21 : ¬ ((gfun u₀).val = (gfun v₀).val + 1) := fun h ↦ by
        rcases (by omega : (gfun v₀).val = 0 ∨ (gfun v₀).val = 1 ∨
            (gfun v₀).val = 2 ∨ (gfun v₀).val = 3) with hv | hv | hv | hv
        · apply hnon_path
          rw [(Fin.ext hv : gfun v₀ = 0), (Fin.ext (by omega) : gfun u₀ = 1), Sym2.eq_swap]
          decide
        · apply hnon_path
          rw [(Fin.ext hv : gfun v₀ = 1), (Fin.ext (by omega) : gfun u₀ = 2), Sym2.eq_swap]
          decide
        · apply hnon_path
          rw [(Fin.ext hv : gfun v₀ = 2), (Fin.ext (by omega) : gfun u₀ = 3), Sym2.eq_swap]
          decide
        · apply hnon_path
          rw [(Fin.ext hv : gfun v₀ = 3), (Fin.ext (by omega) : gfun u₀ = 4), Sym2.eq_swap]
          decide
      simp [h12, h21]
    have hf_edges : ∀ {u v : W}, H.Adj u v →
        s(gfun u, gfun v) ∈
          ({s(0, 1), s(2, 3), s(3, 4), s(gfun u₀, gfun v₀)} : Finset (Sym2 (Fin 5))) := by
      intro u v huv
      by_cases hs : s(u, v) = s(u₀, v₀)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [Sym2.eq_swap]
      · have hne2 : C.get (f u) (f v) (f.toHom.map_adj huv) ≠ 2 := fun heq ↦
          hs ((EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) huv hadj₀ (heq.trans hc0_two.symm))
        rw [hcol_get, hgfun u, hgfun v] at hne2
        have hed := p5ExtSym2_inl_edges hne2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hed ⊢
        tauto
    rcases p5Ext_case_B_iso hT.connected hV5 hE4 hnon_path gfun hgfun_inj hf_edges with h1 | h2
    · obtain ⟨e⟩ := h1; exact hneP5.false e
    · obtain ⟨e⟩ := h2; exact hne2.false e

end Papers.arxiv_2502_00667
