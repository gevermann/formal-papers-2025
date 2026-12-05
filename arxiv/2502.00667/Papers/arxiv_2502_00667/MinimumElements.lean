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

public import Papers.arxiv_2502_00667.CLMS
public import Papers.arxiv_2502_00667.Cycles

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Tactic.FinCases
import Papers.arxiv_2502_00667.SpidersAndCycles

/-!
# Minimum Element of $(\mathcal{H}/\!\equiv, \le)$, `P_5 \not\le K_{1,k}+e`, and `P_5 \le B`

Formalizes the first half of Section 5 ("Structure of $(\mathcal{H}/\!\equiv, \le)$") of
`arXiv:2502.00667`:
- Star-default colorings (`starDefaultSym2`) and the classification of rainbow trees
  in `IsInFamilyH` embedded in them (`exists_iso_starGraph_or_subdividedStar_of_starDefault`);
- **Lemma `\ref{P_5_not}`**: for every $k \ge 2$, $P_5 \not\le K_{1,k} + e$
  (`not_rainbowPreorder_pathGraph_five_starPlusEdge`) and in particular $P_5 \not\le K_{1,k}$
  (`not_rainbowPreorder_pathGraph_five_starGraph`);
- **Theorem `\ref{minimun_elements}`**: for every $H \in \mathcal{H}$, $K_{1,3} \le H$
  (`rainbowPreorder_starGraph_three`); if $H \le K_{1,3}$ then $H \simeq K_{1,3}$ or
  $H \simeq K_{1,3}^+$ (`iso_starGraph_three_or_subdividedStar_three_of_rainbowPreorder`); and
  `toHClass (starGraph (0 : Fin 4)) _` is the minimum element (`IsLeast`) of `(HClass, ≤)`
  (`isLeast_toHClass_starGraph_three`);
- **Lemma `\ref{barbell}`**: every rainbow $P_5$-free complete graph is rainbow $B$-free
  (`isRainbowFree_barbellGraph_of_isRainbowFree_pathGraph_five`), hence $P_5 \le B$
  (`rainbowPreorder_pathGraph_five_barbellGraph`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_five_starPlusEdge`
- `Papers.arxiv_2502_00667.not_rainbowPreorder_pathGraph_five_starGraph`
- `Papers.arxiv_2502_00667.rainbowPreorder_starGraph_three`
- `Papers.arxiv_2502_00667.iso_starGraph_three_or_subdividedStar_three_of_rainbowPreorder`
- `Papers.arxiv_2502_00667.isLeast_toHClass_starGraph_three`
- `Papers.arxiv_2502_00667.isRainbowFree_barbellGraph_of_isRainbowFree_pathGraph_five`
- `Papers.arxiv_2502_00667.rainbowPreorder_pathGraph_five_barbellGraph`

## Source correspondence

Corresponds to `rainbow_forbidden_for_arXiv.tex`, Section 5
(lines 1953–2166): Theorem `\label{minimun_elements}` (L1970–1982, proof L2034–2120),
Lemma `\label{P_5_not}` (L1991–2033), and Lemma `\label{barbell}` (L2129–2166).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_00667

open SimpleGraph

/-! ### 1. Shared Graph Copy, Star-Centering Coloring, and Structural Helpers -/

private lemma topGet_comm {V K : Type*} (C : TopEdgeLabeling V K) {u v : V}
    (huv : u ≠ v) (hvu : v ≠ u) : C.get u v huv = C.get v u hvu :=
  congrArg C (Subtype.ext Sym2.eq_swap)

private lemma topGet_congr {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    C.get u₁ v₁ h₁ = C.get u₂ v₂ h₂ := by subst hu; subst hv; rfl

private lemma topGet_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = u₂) (hv : v₁ = v₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := (topGet_congr C h₁ h₂ hu hv).trans hc

private lemma topGet_swap_eq {V K : Type*} (C : TopEdgeLabeling V K) {u₁ v₁ u₂ v₂ : V} {c : K}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hu : u₁ = v₂) (hv : v₁ = u₂) (hc : C.get u₂ v₂ h₂ = c) :
    C.get u₁ v₁ h₁ = c := by subst hu; subst hv; exact (topGet_comm C h₁ h₂).trans hc

/-- Build an isomorphism `G₁ ≃g G₂` from a subgraph embedding `f : Copy G₁ G₂` when the vertex
cardinalities and edge cardinalities match. -/
noncomputable def isoOfCopyEdgeFinsetCardEq {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : Copy G₁ G₂) (hV : Fintype.card W₁ = Fintype.card W₂)
    (hE : G₁.edgeFinset.card = G₂.edgeFinset.card) : G₁ ≃g G₂ := by
  classical
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hV⟩
  have hE' : Fintype.card G₁.edgeSet = Fintype.card G₂.edgeSet := by
    rw [card_edgeSet, card_edgeSet, hE]
  have hfE_bij : Function.Bijective f.mapEdgeSet :=
    (Fintype.bijective_iff_injective_and_card f.mapEdgeSet).mpr
      ⟨f.mapEdgeSet.injective, hE'⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.toHom.map_adj hadj⟩⟩
  obtain ⟨⟨e₀, he₀⟩, heq⟩ := hfE_bij.surjective ⟨s(f u, f v), hadj⟩
  induction e₀ using Sym2.ind with | _ a b =>
  have hsym : Sym2.map f s(a, b) = Sym2.map f s(u, v) := congrArg Subtype.val heq
  rwa [Sym2.map.injective f.injective hsym] at he₀

lemma starGraph_isContained_of_le_degree {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {k : ℕ} {r : W} (hr : k ≤ H.degree r) :
    starGraph (0 : Fin (k + 1)) ⊑ H := by
  classical
  have hk_card : k ≤ (H.neighborFinset r).card := by rwa [card_neighborFinset_eq_degree]
  have hk_fintype : k ≤ Fintype.card (H.neighborFinset r) := by rwa [Fintype.card_coe]
  let eqv := (Fintype.equivFin (H.neighborFinset r)).symm
  let u : Fin k → W := fun i ↦ (eqv ⟨i.val, lt_of_lt_of_le i.isLt hk_fintype⟩).1
  have hu_inj : Function.Injective u := fun i j hij ↦ by
    have hsub : eqv ⟨i.val, lt_of_lt_of_le i.isLt hk_fintype⟩ =
        eqv ⟨j.val, lt_of_lt_of_le j.isLt hk_fintype⟩ := Subtype.ext hij
    have hv := congrArg Fin.val (eqv.injective hsub)
    change i.val = j.val at hv
    exact Fin.ext hv
  have hadj : ∀ i : Fin k, H.Adj r (u i) := fun i ↦
    (mem_neighborFinset H r _).mp (eqv ⟨i.val, lt_of_lt_of_le i.isLt hk_fintype⟩).2
  have hur : ∀ i : Fin k, u i ≠ r := fun i h ↦ (hadj i).ne h.symm
  let toFun : Fin (k + 1) → W := fun x ↦
    if hx : x.val = 0 then r else u ⟨x.val - 1, by have := x.isLt; omega⟩
  have h0 : toFun 0 = r := by simp [toFun]
  refine ⟨⟨⟨toFun, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rcases starGraph_adj.mp hxy with ⟨hne, hx | hy⟩
    · have hx0 : x.val = 0 := congrArg Fin.val hx
      have hy0 : y.val ≠ 0 := fun h ↦ hne (Fin.ext (hx0.trans h.symm))
      simp only [toFun, hx0, ↓reduceDIte, hy0]
      exact hadj _
    · have hy0 : y.val = 0 := congrArg Fin.val hy
      have hx0 : x.val ≠ 0 := fun h ↦ hne (Fin.ext (h.trans hy0.symm))
      simp only [toFun, hx0, ↓reduceDIte, hy0]
      exact (hadj _).symm
  · intro x y hxy
    dsimp [toFun] at hxy
    split_ifs at hxy with hx0 hy0 hy0
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (hur _)
    · exact absurd hxy (hur _)
    · have hv := congrArg Fin.val (hu_inj hxy)
      change x.val - 1 = y.val - 1 at hv
      exact Fin.ext (by omega)

lemma starGraph_isContained_of_le_maxDegree {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hne : Nonempty W) {k : ℕ} (hk : k ≤ H.maxDegree) :
    starGraph (0 : Fin (k + 1)) ⊑ H := by
  obtain ⟨r, hr⟩ := H.exists_maximal_degree_vertex
  exact starGraph_isContained_of_le_degree (hr ▸ hk)

/-- Edge coloring on `Fin n` assigning color `i` to each edge `s(0, i)` (`0 < i`) and
default color `d` to all other edges. -/
def starDefaultSym2 (n d : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if u.val = 0 ∧ 0 < v.val then v.val
    else if v.val = 0 ∧ 0 < u.val then u.val
    else d, by
    intro u v; dsimp; split_ifs <;> omega⟩

lemma starDefaultSym2_get_zero {n d : ℕ} {z v : Fin n} (hz : z.val = 0) (hv : 0 < v.val)
    (hne : z ≠ v) :
    (EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n d)).get z v hne = v.val := by
  rw [EdgeLabeling.ofSym2_get]
  change (if z.val = 0 ∧ 0 < v.val then v.val
    else if v.val = 0 ∧ 0 < z.val then z.val else d) = v.val
  simp [hz, hv]

lemma starDefaultSym2_get_pos {n d : ℕ} {u v : Fin n} (hu : 0 < u.val) (hv : 0 < v.val)
    (hne : u ≠ v) :
    (EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n d)).get u v hne = d := by
  rw [EdgeLabeling.ofSym2_get]
  change (if u.val = 0 ∧ 0 < v.val then v.val
    else if v.val = 0 ∧ 0 < u.val then u.val else d) = d
  have h1 : ¬ (u.val = 0 ∧ 0 < v.val) := by omega
  have h2 : ¬ (v.val = 0 ∧ 0 < u.val) := by omega
  simp [h1, h2]

lemma starDefaultColoring_colorCount {n : ℕ} (hn : 3 ≤ n) :
    n ≤ (EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n n)).colorCount := by
  let C : TopEdgeLabeling (Fin n) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n n)
  refine C.le_colorCount_of_injective_fin C.finite_usedColors
    (fun i : Fin n ↦ i.val + 1) (fun _ _ h ↦ Fin.ext (by dsimp at h; omega)) fun i ↦ ?_
  by_cases hi : i.val + 1 < n
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.val + 1, hi⟩ :=
      fun h ↦ by have hv := congrArg Fin.val h; change 0 = i.val + 1 at hv; omega
    refine ⟨⟨s(⟨0, by omega⟩, ⟨i.val + 1, hi⟩), hne⟩, ?_⟩
    exact starDefaultSym2_get_zero rfl (by change 0 < i.val + 1; omega) hne
  · have hi_eq : i.val + 1 = n := by have := i.isLt; omega
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ :=
      fun h ↦ by have hv := congrArg Fin.val h; change 1 = 2 at hv; omega
    refine ⟨⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), hne⟩, ?_⟩
    change C.get ⟨1, by omega⟩ ⟨2, by omega⟩ hne = i.val + 1
    rw [starDefaultSym2_get_pos (by change 0 < 1; omega) (by change 0 < 2; omega) hne, hi_eq]

lemma four_le_card_of_isInFamilyH_of_isTree {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) (hT : H.IsTree) : 4 ≤ Fintype.card W := by
  classical
  have hV3 := three_le_card_of_isInFamilyH hH
  have hE3 := three_le_card_edgeFinset_of_isInFamilyH hH
  have hET := hT.card_edgeFinset
  omega

/-- Every rainbow tree `H ∈ \mathcal{H}` embedded in `EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n d)`
is isomorphic to `K_{1,k}` or `K_{1,k}^+` for some `3 ≤ k`. -/
lemma exists_iso_starGraph_or_subdividedStar_of_starDefault {n d : ℕ}
    {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) (hT : H.IsTree)
    (f : Copy H (⊤ : SimpleGraph (Fin n)))
    (hf : (EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n d)).IsRainbowGraphCopy f) :
    ∃ k : ℕ, 3 ≤ k ∧
      (Nonempty (H ≃g starGraph (0 : Fin (k + 1))) ∨ Nonempty (H ≃g subdividedStar k)) := by
  classical
  have := Fintype.ofFinite W
  let C : TopEdgeLabeling (Fin n) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 n d)
  have hcard4 : 4 ≤ Fintype.card W := four_le_card_of_isInFamilyH_of_isTree hH hT
  have hE3 : 3 ≤ H.edgeFinset.card := three_le_card_edgeFinset_of_isInFamilyH hH
  have havoid_card : ∀ (s : Finset H.edgeSet),
      (∀ e ∈ s, ∀ u ∈ e.1, (f u).val ≠ 0) → s.card ≤ 1 := fun s hs ↦ by
    by_contra hlt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hcol : ∀ e ∈ s, EdgeLabeling.pullback C f.toHom e = d := fun e he ↦ by
      rcases e with ⟨e, he_edge⟩
      induction e using Sym2.ind with | _ u v =>
      change C.get (f u) (f v) (f.toHom.map_adj he_edge) = d
      exact starDefaultSym2_get_pos (Nat.pos_of_ne_zero (hs ⟨s(u, v), he_edge⟩ he u (by simp)))
        (Nat.pos_of_ne_zero (hs ⟨s(u, v), he_edge⟩ he v (by simp))) _
    exact hne (hf ((hcol e₁ he₁).trans (hcol e₂ he₂).symm))
  have hr_ex : ∃ r : W, (f r).val = 0 := by
    by_contra hno; push Not at hno
    have hle := havoid_card Finset.univ (fun e _ u _ ↦ hno u)
    rw [Finset.card_univ, card_edgeSet] at hle; omega
  obtain ⟨r, hr0⟩ := hr_ex
  have havoid_r : ∀ {u₁ v₁ u₂ v₂ : W}, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      u₁ ≠ r → v₁ ≠ r → u₂ ≠ r → v₂ ≠ r → s(u₁, v₁) = s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hu1 hv1 hu2 hv2
    apply (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) h₁ h₂
    have nz : ∀ {w : W}, w ≠ r → 0 < (f w).val := fun {w} hw ↦
      Nat.pos_of_ne_zero fun hz ↦ hw (f.injective (Fin.ext (hz.trans hr0.symm)))
    exact (starDefaultSym2_get_pos (nz hu1) (nz hv1) _).trans
      (starDefaultSym2_get_pos (nz hu2) (nz hv2) _).symm
  by_cases hnonr : ∃ a b : W, H.Adj a b ∧ a ≠ r ∧ b ≠ r
  · obtain ⟨a₀, b₀, hab₀, har₀, hbr₀⟩ := hnonr
    have hex_adj : H.Adj r a₀ ∨ H.Adj r b₀ := by
      obtain ⟨w⟩ := hT.connected.preconnected r a₀
      rcases w.toPath with ⟨p_walk, hp_is⟩
      have hsup : p_walk.support.Nodup := hp_is.support_nodup
      cases p_walk with
      | nil => exact absurd rfl har₀.symm
      | @cons _ y _ hry q =>
        cases q with
        | nil => exact Or.inl hry
        | @cons _ z _ hyz q' =>
          rw [Walk.support_cons, List.nodup_cons] at hsup
          have hno_r : r ∉ q'.support := fun m ↦ hsup.1 (List.mem_cons_of_mem y m)
          have hno_y : y ∉ q'.support := (List.nodup_cons.mp hsup.2).1
          have hyr : y ≠ r := hry.ne'
          have hzr : z ≠ r := fun h ↦ hno_r (h ▸ Walk.start_mem_support q')
          have hsz := havoid_r hyz hab₀ hyr hzr har₀ hbr₀
          cases q' with
          | nil =>
            rw [Sym2.eq_iff] at hsz
            rcases hsz with ⟨_, h⟩ | ⟨rfl, _⟩
            · exact absurd h hab₀.ne
            · exact Or.inr hry
          | @cons _ t _ hzt q'' =>
            exfalso
            have htr : t ≠ r :=
              fun h ↦ hno_r (List.mem_cons_of_mem z (h ▸ Walk.start_mem_support q''))
            have hty : t ≠ y :=
              fun h ↦ hno_y (List.mem_cons_of_mem z (h ▸ Walk.start_mem_support q''))
            have hst := havoid_r hzt hab₀ hzr htr har₀ hbr₀
            have heq_s : s(y, z) = s(z, t) := hsz.trans hst.symm
            rw [Sym2.eq_iff] at heq_s
            rcases heq_s with ⟨hyz_eq, _⟩ | ⟨hyt, _⟩
            · exact hyz.ne hyz_eq
            · exact hty hyt.symm
    have htri : ¬ (H.Adj r a₀ ∧ H.Adj r b₀) := by
      rintro ⟨hra, hrb⟩
      refine hT.isAcyclic.cliqueFree_three ({r, a₀, b₀} : Finset W) ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hxy | exact hra | exact hra.symm
          | exact hrb | exact hrb.symm | exact hab₀ | exact hab₀.symm
      · rw [Finset.card_insert_of_notMem (by simp [har₀.symm, hbr₀.symm]), Finset.card_pair hab₀.ne]
    have hex_dir : ∃ a b : W, H.Adj a b ∧ a ≠ r ∧ b ≠ r ∧ H.Adj r a ∧ ¬ H.Adj r b := by
      rcases hex_adj with hra | hrb
      · exact ⟨a₀, b₀, hab₀, har₀, hbr₀, hra, fun hrb ↦ htri ⟨hra, hrb⟩⟩
      · exact ⟨b₀, a₀, hab₀.symm, hbr₀, har₀, hrb, fun hra ↦ htri ⟨hra, hrb⟩⟩
    obtain ⟨a, b, hab, har, hbr, hra, hnrb⟩ := hex_dir
    have hother_adj : ∀ z : W, z ≠ r → z ≠ a → z ≠ b → H.Adj r z := fun z hzr hza hzb ↦ by
      obtain ⟨w⟩ := hT.connected.preconnected r z
      rcases w.toPath with ⟨p_walk, hp_is⟩
      have hsup : p_walk.support.Nodup := hp_is.support_nodup
      cases p_walk with
      | nil => exact absurd rfl hzr.symm
      | @cons _ y _ hry q =>
        cases q with
        | nil => exact hry
        | @cons _ t _ hyt q' =>
          exfalso
          rw [Walk.support_cons, List.nodup_cons] at hsup
          have hno_r : r ∉ q'.support := fun m ↦ hsup.1 (List.mem_cons_of_mem y m)
          have hno_y : y ∉ q'.support := (List.nodup_cons.mp hsup.2).1
          have hyr : y ≠ r := hry.ne'
          have htr : t ≠ r := fun h ↦ hno_r (h ▸ Walk.start_mem_support q')
          have hst := havoid_r hyt hab hyr htr har hbr
          cases q' with
          | nil =>
            rw [Sym2.eq_iff] at hst
            rcases hst with ⟨_, h⟩ | ⟨_, h⟩
            · exact hzb h
            · exact hza h
          | @cons _ u _ htu q'' =>
            have hur : u ≠ r :=
              fun h ↦ hno_r (List.mem_cons_of_mem t (h ▸ Walk.start_mem_support q''))
            have huy : u ≠ y :=
              fun h ↦ hno_y (List.mem_cons_of_mem t (h ▸ Walk.start_mem_support q''))
            have hsu := havoid_r htu hab htr hur har hbr
            have heq_s := hst.trans hsu.symm
            rw [Sym2.eq_iff] at heq_s
            rcases heq_s with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hyt.ne h1
            · exact huy h1.symm
    let k := Fintype.card W - 2
    have hk_eq : Fintype.card W = k + 2 := by omega
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    let S3 : Finset W := {r, a, b}
    have hS3_card : S3.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [har.symm, hbr.symm]),
        Finset.card_pair hab.ne]
    let others_equiv : ({x : W // x ≠ r ∧ x ≠ a ∧ x ≠ b}) ≃ Fin (k - 1) := by
      apply Fintype.equivFinOfCardEq
      have hc1 : Fintype.card {x : W // x ∉ S3} = Fintype.card W - Fintype.card {x : W // x ∈ S3} :=
        Fintype.card_subtype_compl (fun x : W ↦ x ∈ S3)
      have hc2 : Fintype.card {x : W // x ∈ S3} = 3 := by rw [Fintype.card_coe, hS3_card]
      have hc3 : Fintype.card {x : W // x ≠ r ∧ x ≠ a ∧ x ≠ b} =
          Fintype.card {x : W // x ∉ S3} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by simp [S3])
      omega
    let u : Fin k → W := fun i ↦
      if hi : i.val = 0 then a
      else (others_equiv.symm ⟨i.val - 1, by omega⟩).1
    have hu_inj : Function.Injective u := fun i j hij ↦ by
      dsimp [u] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (by omega)
      · exact absurd hij.symm (others_equiv.symm _).2.2.1
      · exact absurd hij (others_equiv.symm _).2.2.1
      · have heq := others_equiv.symm.injective (Subtype.ext hij)
        have hv := congrArg Fin.val heq
        change i.val - 1 = j.val - 1 at hv
        exact Fin.ext (by omega)
    have hur : ∀ i : Fin k, u i ≠ r := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · exact har
      · exact (others_equiv.symm _).2.1
    have hwu : ∀ i : Fin k, b ≠ u i := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · exact hab.ne'
      · exact (others_equiv.symm _).2.2.2.symm
    have her : ∀ i : Fin k, H.Adj r (u i) := fun i ↦ by
      dsimp [u]; split_ifs with hi
      · exact hra
      · have hp := (others_equiv.symm ⟨i.val - 1, by omega⟩).2
        exact hother_adj _ hp.1 hp.2.1 hp.2.2
    have hu0 : u ⟨0, hk1⟩ = a := by simp [u]
    let g := copySubdividedStar hk1 hu_inj hur hbr hwu her (hu0 ▸ hab)
    have hE_eq : (subdividedStar k).edgeFinset.card = H.edgeFinset.card := by
      have hH_E := hT.card_edgeFinset
      rw [hk_eq] at hH_E
      rw [card_edgeFinset_subdividedStar hk1]; omega
    let eSub : subdividedStar k ≃g H :=
      isoOfCopyEdgeFinsetCardEq g (by rw [card_verts_subdividedStar hk1, hk_eq]) hE_eq
    by_cases hk3 : 3 ≤ k
    · exact ⟨k, hk3, Or.inr ⟨eSub.symm⟩⟩
    · exfalso; have hk_two : k = 2 := by omega
      rw [hk_two] at eSub
      obtain ⟨eP4⟩ := subdividedStar_two_iso_pathGraph_four
      exact ((isInFamilyH_iff.mp hH).2 4 (by omega) (by omega)).false (eSub.symm.trans eP4)
  · push Not at hnonr
    have huniv : H.IsUniversal r := fun x hxr ↦ by
      obtain ⟨w⟩ := hT.connected.preconnected r x
      rcases w.toPath with ⟨p_walk, hp_is⟩
      have hsup : p_walk.support.Nodup := hp_is.support_nodup
      cases p_walk with
      | nil => exact absurd rfl hxr.symm
      | @cons _ y _ hry q =>
        cases q with
        | nil => exact hry
        | @cons _ z _ hyz q' =>
          exfalso
          rw [Walk.support_cons, List.nodup_cons] at hsup
          have hzr : z ≠ r :=
            fun h ↦ hsup.1 (List.mem_cons_of_mem y (h ▸ Walk.start_mem_support q'))
          exact hzr (hnonr y z hyz hry.ne')
    let k := Fintype.card W - 1
    have hk3 : 3 ≤ k := by omega
    have hk_card : Fintype.card W = k + 1 := by omega
    have hH_eq : H = starGraph r :=
      eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three
    let e₀ := Fintype.equivFinOfCardEq hk_card
    let e : W ≃ Fin (k + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
    have her : e r = 0 := by simp [e]
    refine ⟨k, hk3, Or.inl ⟨⟨e, fun {u v} ↦ ?_⟩⟩⟩
    rw [hH_eq, starGraph_adj, starGraph_adj, e.injective.ne_iff]
    have hur : u = r ↔ e u = 0 := ⟨fun h ↦ h ▸ her, fun h ↦ e.injective (h.trans her.symm)⟩
    have hvr : v = r ↔ e v = 0 := ⟨fun h ↦ h ▸ her, fun h ↦ e.injective (h.trans her.symm)⟩
    rw [hur, hvr]

/-! ### 2. $P_5 \not\le K_{1,k}+e$ and $P_5 \not\le K_{1,k}$ (`Lemma \ref{P_5_not}`) -/

private lemma card_filter_path5_incident (w : Fin 5) :
    (Finset.univ.filter fun i : Fin 4 ↦ i.castSucc = w ∨ i.succ = w).card ≤ 2 := by
  fin_cases w <;> decide

/-- For every integer $k \ge 2$, $P_5 \not\le K_{1,k} + e$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_pathGraph_five_starPlusEdge {k : ℕ} (hk : 2 ≤ k) :
    ¬ RainbowPreorder (pathGraph 5) (starPlusEdge k) := by
  refine not_rainbowPreorder_of_forall_finite fun t₀ _ ↦ ?_
  let t := max t₀ (k + 1)
  have ht3 : 3 ≤ t := by omega
  have ht_k : k + 1 ≤ t := le_max_right _ _
  have ht0 : t₀ ≤ t := le_max_left _ _
  let C : TopEdgeLabeling (Fin t) ℕ := EdgeLabeling.ofSym2 ⊤ (starDefaultSym2 t t)
  refine ⟨Fin t, inferInstance, ℕ, C, ht0.trans (starDefaultColoring_colorCount ht3), ?_, ?_⟩
  · intro f hf
    have hmost1 : (Finset.univ.filter fun i : Fin 4 ↦
        0 < (f i.castSucc).val ∧ 0 < (f i.succ).val).card ≤ 1 := by
      rw [Finset.card_le_one]; intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hadj_i : (pathGraph 5).Adj i.castSucc i.succ := pathGraph_adj.mpr (Or.inl rfl)
      have hadj_j : (pathGraph 5).Adj j.castSucc j.succ := pathGraph_adj.mpr (Or.inl rfl)
      have hcol : C.get (f i.castSucc) (f i.succ) (f.toHom.map_adj hadj_i) =
          C.get (f j.castSucc) (f j.succ) (f.toHom.map_adj hadj_j) :=
        (starDefaultSym2_get_pos hi.1 hi.2 _).trans (starDefaultSym2_get_pos hj.1 hj.2 _).symm
      have hs := (EdgeLabeling.isRainbowGraphCopy_iff_get.mp hf) hadj_i hadj_j hcol
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective 4 h1
      · exfalso
        have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2; omega
    have hex0 : ∃ w : Fin 5, (f w).val = 0 := by
      by_contra hno; push Not at hno
      have hcard4 : (Finset.univ.filter fun i : Fin 4 ↦
          0 < (f i.castSucc).val ∧ 0 < (f i.succ).val).card = 4 := by
        rw [Finset.filter_true_of_mem fun i _ ↦
          ⟨Nat.pos_of_ne_zero (hno _), Nat.pos_of_ne_zero (hno _)⟩, Finset.card_fin]
      omega
    obtain ⟨w, hw0⟩ := hex0
    have hsub : Finset.univ ⊆ (Finset.univ.filter fun i : Fin 4 ↦
          0 < (f i.castSucc).val ∧ 0 < (f i.succ).val) ∪
          (Finset.univ.filter fun i : Fin 4 ↦ i.castSucc = w ∨ i.succ = w) := by
      intro i _; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : (f i.castSucc).val = 0
      · right; exact ⟨Finset.mem_univ _, Or.inl (f.injective (Fin.ext (h1.trans hw0.symm)))⟩
      · by_cases h2 : (f i.succ).val = 0
        · right; exact ⟨Finset.mem_univ _, Or.inr (f.injective (Fin.ext (h2.trans hw0.symm)))⟩
        · left; exact ⟨Finset.mem_univ _, Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩
    have hdegw := card_filter_path5_incident w
    have hcard_tot := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_fin] at hcard_tot
    omega
  · rw [EdgeLabeling.not_isRainbowFree_iff]
    let gFun : Fin (k + 1) → Fin t := Fin.castLE ht_k
    let g : Copy (starPlusEdge k) (⊤ : SimpleGraph (Fin t)) :=
      ⟨⟨gFun, fun {u v} huv ↦ (Fin.castLE_injective ht_k).ne ((starPlusEdge k).ne_of_adj huv)⟩,
        Fin.castLE_injective ht_k⟩
    refine ⟨g, ?_⟩
    rw [EdgeLabeling.isRainbowGraphCopy_iff_get]
    have hcol : ∀ {u v : Fin (k + 1)} (huv : (starPlusEdge k).Adj u v),
        C.get (g u) (g v) (g.toHom.map_adj huv) =
          if u.val = 0 then v.val
          else if v.val = 0 then u.val
          else t := by
      intro u v huv
      rw [starPlusEdgeGraph_adj] at huv
      rcases huv with ⟨hne, hu0 | hv0 | ⟨_, _⟩ | ⟨_, _⟩⟩
      · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (hu0.trans h.symm))
        simp only [hu0, ↓reduceIte]
        exact starDefaultSym2_get_zero (z := g u) (v := g v) hu0 hv_pos (g.toHom.map_adj huv)
      · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (h.trans hv0.symm))
        have hu0 : u.val ≠ 0 := by omega
        simp only [hu0, ↓reduceIte, hv0]
        exact (topGet_comm C (g.toHom.map_adj huv) (g.toHom.map_adj huv).symm).trans
          (starDefaultSym2_get_zero (z := g v) (v := g u) hv0 hu_pos (g.toHom.map_adj huv).symm)
      · have hu0 : u.val ≠ 0 := by omega
        have hv0 : v.val ≠ 0 := by omega
        simp only [hu0, ↓reduceIte, hv0]
        exact starDefaultSym2_get_pos (by change 0 < u.val; omega) (by change 0 < v.val; omega) _
      · have hu0 : u.val ≠ 0 := by omega
        have hv0 : v.val ≠ 0 := by omega
        simp only [hu0, ↓reduceIte, hv0]
        exact starDefaultSym2_get_pos (by change 0 < u.val; omega) (by change 0 < v.val; omega) _
    intro u₁ v₁ u₂ v₂ h₁ h₂ heq
    rw [hcol h₁, hcol h₂] at heq
    rw [starPlusEdgeGraph_adj] at h₁ h₂
    rcases h₁ with ⟨_, hu₁ | hv₁ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩⟩ <;>
      rcases h₂ with ⟨_, hu₂ | hv₂ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩
    · simp only [hu₁, ↓reduceIte, hu₂] at heq
      exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (hu₁.trans hu₂.symm), Fin.ext heq⟩)
    · simp only [hu₁, ↓reduceIte, hv₂, show u₂.val ≠ 0 by omega] at heq
      exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (hu₁.trans hv₂.symm), Fin.ext heq⟩)
    · have : v₁.val < t := by have := v₁.isLt; omega
      simp only [hu₁, ↓reduceIte, show u₂.val ≠ 0 by omega, show v₂.val ≠ 0 by omega] at heq
      omega
    · have : v₁.val < t := by have := v₁.isLt; omega
      simp only [hu₁, ↓reduceIte, show u₂.val ≠ 0 by omega, show v₂.val ≠ 0 by omega] at heq
      omega
    · simp only [hv₁, hu₂, ↓reduceIte, show u₁.val ≠ 0 by omega] at heq
      exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext heq, Fin.ext (hv₁.trans hu₂.symm)⟩)
    · simp only [hv₁, hv₂, ↓reduceIte, show u₁.val ≠ 0 by omega, show u₂.val ≠ 0 by omega] at heq
      exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext heq, Fin.ext (hv₁.trans hv₂.symm)⟩)
    · have : u₁.val < t := by have := u₁.isLt; omega
      simp only [hv₁, ↓reduceIte, show u₁.val ≠ 0 by omega, show u₂.val ≠ 0 by omega,
        show v₂.val ≠ 0 by omega] at heq
      omega
    · have : u₁.val < t := by have := u₁.isLt; omega
      simp only [hv₁, ↓reduceIte, show u₁.val ≠ 0 by omega, show u₂.val ≠ 0 by omega,
        show v₂.val ≠ 0 by omega] at heq
      omega
    · have : v₂.val < t := by have := v₂.isLt; omega
      simp only [hu₂, ↓reduceIte, show u₁.val ≠ 0 by omega, show v₁.val ≠ 0 by omega] at heq
      omega
    · have : u₂.val < t := by have := u₂.isLt; omega
      simp only [hv₂, ↓reduceIte, show u₁.val ≠ 0 by omega, show v₁.val ≠ 0 by omega,
        show u₂.val ≠ 0 by omega] at heq
      omega
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (h1a.trans h2a.symm), Fin.ext (h1b.trans h2b.symm)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (h1a.trans h2b.symm), Fin.ext (h1b.trans h2a.symm)⟩)
    · have : v₂.val < t := by have := v₂.isLt; omega
      simp only [hu₂, ↓reduceIte, show u₁.val ≠ 0 by omega, show v₁.val ≠ 0 by omega] at heq
      omega
    · have : u₂.val < t := by have := u₂.isLt; omega
      simp only [hv₂, ↓reduceIte, show u₁.val ≠ 0 by omega, show v₁.val ≠ 0 by omega,
        show u₂.val ≠ 0 by omega] at heq
      omega
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (h1a.trans h2b.symm), Fin.ext (h1b.trans h2a.symm)⟩)
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (h1a.trans h2a.symm), Fin.ext (h1b.trans h2b.symm)⟩)

/-- For every integer $k \ge 2$, $P_5 \not\le K_{1,k}$ in the rainbow-forbidden preorder. -/
theorem not_rainbowPreorder_pathGraph_five_starGraph {k : ℕ} (hk : 2 ≤ k) :
    ¬ RainbowPreorder (pathGraph 5) (starGraph (0 : Fin (k + 1))) := by
  intro h
  have hle : starGraph (⟨0, by omega⟩ : Fin (k + 1)) ≤ starPlusEdge k :=
    starGraph_le_starPlusEdgeGraph (by omega)
  change starGraph (0 : Fin (k + 1)) ≤ starPlusEdge k at hle
  exact not_rainbowPreorder_pathGraph_five_starPlusEdge hk
    (h.trans (RainbowPreorder.of_isContained ⟨(Hom.ofLE hle).toCopy fun _ _ h ↦ h⟩))

/-! ### 3. Minimum Element of $(\mathcal{H}/\!\equiv, \le)$ (`Theorem \ref{minimun_elements}`) -/

private lemma isRainbowCopy_of_three_edges {W V K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) (g : Copy H (⊤ : SimpleGraph V))
    {s₁ s₂ s₃ : Sym2 W} {c₁ c₂ c₃ : K}
    (hval : ∀ e : H.edgeSet, (e.1 = s₁ ∧ EdgeLabeling.pullback C g.toHom e = c₁) ∨
      (e.1 = s₂ ∧ EdgeLabeling.pullback C g.toHom e = c₂) ∨
      (e.1 = s₃ ∧ EdgeLabeling.pullback C g.toHom e = c₃))
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne23 : c₂ ≠ c₃) : C.IsRainbowGraphCopy g := by
  intro e₁ e₂ heq
  rcases hval e₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
    rcases hval e₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
    rw [hd₁, hd₂] at heq
  all_goals first
    | exact Subtype.ext (hs₁.trans hs₂.symm)
    | exact absurd heq hne12 | exact absurd heq hne12.symm
    | exact absurd heq hne13 | exact absurd heq hne13.symm
    | exact absurd heq hne23 | exact absurd heq hne23.symm

private lemma isRainbowCopy_of_four_edges {W V K : Type*} {H : SimpleGraph W}
    (C : TopEdgeLabeling V K) (g : Copy H (⊤ : SimpleGraph V))
    {s₁ s₂ s₃ s₄ : Sym2 W} {c₁ c₂ c₃ c₄ : K}
    (hval : ∀ e : H.edgeSet, (e.1 = s₁ ∧ EdgeLabeling.pullback C g.toHom e = c₁) ∨
      (e.1 = s₂ ∧ EdgeLabeling.pullback C g.toHom e = c₂) ∨
      (e.1 = s₃ ∧ EdgeLabeling.pullback C g.toHom e = c₃) ∨
      (e.1 = s₄ ∧ EdgeLabeling.pullback C g.toHom e = c₄))
    (hne12 : c₁ ≠ c₂) (hne13 : c₁ ≠ c₃) (hne14 : c₁ ≠ c₄)
    (hne23 : c₂ ≠ c₃) (hne24 : c₂ ≠ c₄) (hne34 : c₃ ≠ c₄) : C.IsRainbowGraphCopy g := by
  intro e₁ e₂ heq
  rcases hval e₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
    rcases hval e₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
    rw [hd₁, hd₂] at heq
  all_goals first
    | exact Subtype.ext (hs₁.trans hs₂.symm)
    | exact absurd heq hne12 | exact absurd heq hne12.symm
    | exact absurd heq hne13 | exact absurd heq hne13.symm
    | exact absurd heq hne14 | exact absurd heq hne14.symm
    | exact absurd heq hne23 | exact absurd heq hne23.symm
    | exact absurd heq hne24 | exact absurd heq hne24.symm
    | exact absurd heq hne34 | exact absurd heq hne34.symm

lemma false_of_starGraph_three {V K : Type*} (C : TopEdgeLabeling V K)
    (hfree : C.IsRainbowFree (starGraph (0 : Fin 4))) {c a b d : V}
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hne1 : C.get c a hca ≠ C.get c b hcb)
    (hne2 : C.get c a hca ≠ C.get c d hcd)
    (hne3 : C.get c b hcb ≠ C.get c d hcd) : False := by
  let x : Fin 4 → V := ![c, a, b, d]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x, Ne.symm]
  let g : Copy (starGraph (0 : Fin 4)) (⊤ : SimpleGraph V) :=
    ⟨⟨x, fun hadj ↦ hx.ne ((starGraph (0 : Fin 4)).ne_of_adj hadj)⟩, hx⟩
  refine hfree g (isRainbowCopy_of_three_edges C g (s₁ := s(0, 1)) (s₂ := s(0, 2))
    (s₃ := s(0, 3)) ?_ hne1 hne2 hne3)
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ i j =>
  change (starGraph (0 : Fin 4)).Adj i j at hs
  change _ ∧ C.get (g i) (g j) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ hca rfl rfl rfl⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ hca rfl rfl rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ hcb rfl rfl rfl⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ hcb rfl rfl rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, topGet_eq C _ hcd rfl rfl rfl⟩)
    | exact Or.inr (Or.inr ⟨Sym2.eq_swap, topGet_swap_eq C _ hcd rfl rfl rfl⟩)

private lemma rainbowPreorder_starGraph_three_pathGraph_five :
    RainbowPreorder (starGraph (0 : Fin 4)) (pathGraph 5) := by
  refine ⟨1, by omega, fun V _ C _ hfree f hf ↦ ?_⟩
  have cne : ∀ {a b c d : Fin 5} (hab : (pathGraph 5).Adj a b) (hcd : (pathGraph 5).Adj c d),
      s(a, b) ≠ s(c, d) →
      C.get (f a) (f b) (f.toHom.map_adj hab) ≠ C.get (f c) (f d) (f.toHom.map_adj hcd) :=
    fun hab hcd hs ↦ hf.ne_of_adj hab hcd hs
  have h12 : (pathGraph 5).Adj 0 1 := by decide
  have h23 : (pathGraph 5).Adj 1 2 := by decide
  have h34 : (pathGraph 5).Adj 2 3 := by decide
  have h45 : (pathGraph 5).Adj 3 4 := by decide
  have hf_ne : ∀ {a b : Fin 5}, a ≠ b → f a ≠ f b := fun h ↦ f.injective.ne h
  have h10 : f 1 ≠ f 0 := hf_ne (by decide)
  have h12' : f 1 ≠ f 2 := hf_ne (by decide)
  have h13 : f 1 ≠ f 3 := hf_ne (by decide)
  have h02 : f 0 ≠ f 2 := hf_ne (by decide)
  have h03 : f 0 ≠ f 3 := hf_ne (by decide)
  have h23' : f 2 ≠ f 3 := hf_ne (by decide)
  have h32 : f 3 ≠ f 2 := hf_ne (by decide)
  have h34' : f 3 ≠ f 4 := hf_ne (by decide)
  have h31 : f 3 ≠ f 1 := hf_ne (by decide)
  have h24 : f 2 ≠ f 4 := hf_ne (by decide)
  have h21 : f 2 ≠ f 1 := hf_ne (by decide)
  have h41 : f 4 ≠ f 1 := hf_ne (by decide)
  have hc012 : C.get (f 1) (f 0) h10 ≠ C.get (f 1) (f 2) h12' := by
    rw [topGet_comm C h10 (f.toHom.map_adj h12)]
    exact cne h12 h23 (by decide)
  have hc234 : C.get (f 3) (f 2) h32 ≠ C.get (f 3) (f 4) h34' := by
    rw [topGet_comm C h32 (f.toHom.map_adj h34)]
    exact cne h34 h45 (by decide)
  have hc24_1 : C.get (f 1) (f 3) h13 = C.get (f 0) (f 1) (f.toHom.map_adj h12) ∨
      C.get (f 1) (f 3) h13 = C.get (f 1) (f 2) h12' := by
    by_contra h; push Not at h
    have hne1 : C.get (f 1) (f 0) h10 ≠ C.get (f 1) (f 3) h13 := by
      rw [topGet_comm C h10 (f.toHom.map_adj h12)]; exact Ne.symm h.1
    exact false_of_starGraph_three C hfree h10 h12' h13 h02 h03 h23' hc012 hne1 h.2.symm
  have step3 : ∀ {c : ℕ} (hc : C.get (f 1) (f 3) h13 = c),
      c ≠ C.get (f 2) (f 3) (f.toHom.map_adj h34) →
      c ≠ C.get (f 3) (f 4) (f.toHom.map_adj h45) → False := fun {c} hc hne1 hne2 ↦ by
    have ha1 : C.get (f 3) (f 2) h32 ≠ C.get (f 3) (f 1) h31 := by
      rw [topGet_comm C h32 (f.toHom.map_adj h34), topGet_comm C h31 h13, hc]
      exact hne1.symm
    have ha2 : C.get (f 3) (f 4) h34' ≠ C.get (f 3) (f 1) h31 := by
      rw [topGet_comm C h31 h13, hc]
      exact hne2.symm
    exact false_of_starGraph_three C hfree h32 h34' h31 h24 h21 h41 hc234 ha1 ha2
  rcases hc24_1 with h | h
  · exact step3 h (fun eq ↦ cne h12 h34 (by decide) eq) (fun eq ↦ cne h12 h45 (by decide) eq)
  · exact step3 h (fun eq ↦ cne h23 h34 (by decide) eq) (fun eq ↦ cne h23 h45 (by decide) eq)

private lemma rainbowPreorder_starGraph_three_cycleGraph_three :
    RainbowPreorder (starGraph (0 : Fin 4)) (cycleGraph 3) := by
  refine ⟨4, by omega, fun V _ C hcnt hfree f hf ↦ ?_⟩
  classical
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have h12 : (cycleGraph 3).Adj 1 2 := by decide
  have h02 : (cycleGraph 3).Adj 0 2 := by decide
  have hf_ne : ∀ {a b : Fin 3}, a ≠ b → f a ≠ f b := fun h ↦ f.injective.ne h
  have hf01 : f 0 ≠ f 1 := hf_ne (by decide)
  have hf10 : f 1 ≠ f 0 := hf_ne (by decide)
  have hf12 : f 1 ≠ f 2 := hf_ne (by decide)
  have hf21 : f 2 ≠ f 1 := hf_ne (by decide)
  have hf02 : f 0 ≠ f 2 := hf_ne (by decide)
  have hf20 : f 2 ≠ f 0 := hf_ne (by decide)
  let c12 := C.get (f 0) (f 1) hf01
  let c23 := C.get (f 1) (f 2) hf12
  let c13 := C.get (f 0) (f 2) hf02
  have hc12_23 : c12 ≠ c23 := hf.ne_of_adj h01 h12 (by decide)
  have hc12_13 : c12 ≠ c13 := hf.ne_of_adj h01 h02 (by decide)
  have hc23_13 : c23 ≠ c13 := hf.ne_of_adj h12 h02 (by decide)
  let S : Set ℕ := {c12, c23, c13}
  have hS_fin : S.Finite := (Set.finite_singleton _).insert _ |>.insert _
  have hS_card : S.ncard ≤ 3 := by
    have : S = (({c12, c23, c13} : Finset ℕ) : Set ℕ) := by ext; simp [S]
    rw [this, Set.ncard_coe_finset]; exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_le_two) 1)
  have hnot_sub : ¬ C.usedColors ⊆ S := fun hsub ↦ by
    have := (Set.ncard_le_ncard hsub hS_fin).trans hS_card
    rw [← EdgeLabeling.colorCount_def] at this; omega
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c₀, ⟨⟨e, he⟩, hc₀_eq⟩, hc₀S⟩ := hnot_sub
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := he
  have hc₀_col : C.get u v huv = c₀ := hc₀_eq
  have hcross : ∀ {i : Fin 3} {y : V} (hy : y ∉ Set.range f) (hfy : f i ≠ y),
      C.get (f i) y hfy ∈ S := by
    intro i y hy hfy; by_contra hnS
    fin_cases i
    · exact false_of_starGraph_three C hfree hf01 hf02 hfy hf12 (fun h ↦ hy ⟨1, h⟩)
        (fun h ↦ hy ⟨2, h⟩) hc12_13 (fun h ↦ hnS (h ▸ by simp [S, c12]))
        (fun h ↦ hnS (h ▸ by simp [S, c13]))
    · have hc21_23 : C.get (f 1) (f 0) hf10 ≠ c23 := by
        rw [topGet_comm C hf10 hf01]; exact hc12_23
      exact false_of_starGraph_three C hfree hf10 hf12 hfy hf02 (fun h ↦ hy ⟨0, h⟩)
        (fun h ↦ hy ⟨2, h⟩) hc21_23
        (fun h ↦ hnS (h ▸ by rw [topGet_comm C hf10 hf01]; simp [S, c12]))
        (fun h ↦ hnS (h ▸ by simp [S, c23]))
    · have hc31_32 : C.get (f 2) (f 0) hf20 ≠ C.get (f 2) (f 1) hf21 := by
        rw [topGet_comm C hf20 hf02, topGet_comm C hf21 hf12]; exact hc23_13.symm
      exact false_of_starGraph_three C hfree hf20 hf21 hfy hf01 (fun h ↦ hy ⟨0, h⟩)
        (fun h ↦ hy ⟨1, h⟩) hc31_32
        (fun h ↦ hnS (h ▸ by rw [topGet_comm C hf20 hf02]; simp [S, c13]))
        (fun h ↦ hnS (h ▸ by rw [topGet_comm C hf21 hf12]; simp [S, c23]))
  have hu_out : u ∉ Set.range f := by
    rintro ⟨i, rfl⟩
    by_cases hv : v ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hv
      apply hc₀S; rw [← hc₀_col]
      fin_cases i <;> fin_cases j
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (topGet_comm C huv hf01)
      · exact absurd rfl huv
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (topGet_comm C huv hf02))
      · exact Or.inr (Or.inl (topGet_comm C huv hf12))
      · exact absurd rfl huv
    · exact hc₀S (hc₀_col ▸ hcross hv huv)
  have hv_out : v ∉ Set.range f := by
    rintro ⟨j, rfl⟩
    apply hc₀S; rw [← hc₀_col, topGet_comm C huv huv.symm]
    exact hcross hu_out huv.symm
  have ux : ∀ i : Fin 3, u ≠ f i := fun i h ↦ hu_out ⟨i, h.symm⟩
  have huf01 : C.get u (f 0) (ux 0) = C.get u (f 1) (ux 1) := by
    by_contra hne
    have hm0 : C.get u (f 0) (ux 0) ∈ S := by
      rw [topGet_comm C (ux 0) (ux 0).symm]; exact hcross hu_out (ux 0).symm
    have hm1 : C.get u (f 1) (ux 1) ∈ S := by
      rw [topGet_comm C (ux 1) (ux 1).symm]; exact hcross hu_out (ux 1).symm
    exact false_of_starGraph_three C hfree (ux 0) (ux 1) huv hf01
      (fun h ↦ hv_out ⟨0, h⟩) (fun h ↦ hv_out ⟨1, h⟩) hne
      (fun h ↦ hc₀S (hc₀_col ▸ h ▸ hm0)) (fun h ↦ hc₀S (hc₀_col ▸ h ▸ hm1))
  have huf02 : C.get u (f 0) (ux 0) = C.get u (f 2) (ux 2) := by
    by_contra hne
    have hm0 : C.get u (f 0) (ux 0) ∈ S := by
      rw [topGet_comm C (ux 0) (ux 0).symm]; exact hcross hu_out (ux 0).symm
    have hm2 : C.get u (f 2) (ux 2) ∈ S := by
      rw [topGet_comm C (ux 2) (ux 2).symm]; exact hcross hu_out (ux 2).symm
    exact false_of_starGraph_three C hfree (ux 0) (ux 2) huv hf02
      (fun h ↦ hv_out ⟨0, h⟩) (fun h ↦ hv_out ⟨2, h⟩) hne
      (fun h ↦ hc₀S (hc₀_col ▸ h ▸ hm0)) (fun h ↦ hc₀S (hc₀_col ▸ h ▸ hm2))
  have hm := hcross hu_out (ux 0).symm
  rw [topGet_comm C (ux 0).symm (ux 0)] at hm
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h | h
  · have h20 : C.get (f 2) (f 0) hf20 = c13 := topGet_comm C hf20 hf02
    have h21 : C.get (f 2) (f 1) hf21 = c23 := topGet_comm C hf21 hf12
    have h2u : C.get (f 2) u (ux 2).symm = c12 :=
      (topGet_comm C (ux 2).symm (ux 2)).trans (huf02.symm.trans h)
    exact false_of_starGraph_three C hfree hf20 hf21 (ux 2).symm hf01 (ux 0).symm (ux 1).symm
      (h20.symm ▸ h21.symm ▸ hc23_13.symm)
      (h20.symm ▸ h2u.symm ▸ hc12_13.symm)
      (h21.symm ▸ h2u.symm ▸ hc12_23.symm)
  · have h0u : C.get (f 0) u (ux 0).symm = c23 :=
      (topGet_comm C (ux 0).symm (ux 0)).trans h
    exact false_of_starGraph_three C hfree hf01 hf02 (ux 0).symm hf12 (ux 1).symm (ux 2).symm
      hc12_13 (h0u.symm ▸ hc12_23) (h0u.symm ▸ hc23_13.symm)
  · have h10 : C.get (f 1) (f 0) hf10 = c12 := topGet_comm C hf10 hf01
    have h1u : C.get (f 1) u (ux 1).symm = c13 :=
      (topGet_comm C (ux 1).symm (ux 1)).trans (huf01.symm.trans h)
    exact false_of_starGraph_three C hfree hf10 hf12 (ux 1).symm hf02 (ux 0).symm (ux 2).symm
      (h10.symm ▸ hc12_23) (h10.symm ▸ h1u.symm ▸ hc12_13) (h1u.symm ▸ hc23_13)

/-- Every graph $H \in \mathcal{H}$ satisfies $K_{1,3} \le H$ in the rainbow-forbidden preorder. -/
theorem rainbowPreorder_starGraph_three {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : IsInFamilyH H) : RainbowPreorder (starGraph (0 : Fin 4)) H := by
  classical
  have := Fintype.ofFinite W
  have hH_conn := (isInFamilyH_iff.mp hH).1
  have hH_np := (isInFamilyH_iff.mp hH).2
  by_cases h3 : 3 ≤ H.maxDegree
  · exact RainbowPreorder.of_isContained
      (starGraph_isContained_of_le_maxDegree hH_conn.nonempty h3)
  · have h2le : 2 ≤ H.maxDegree := two_le_maxDegree_of_isInFamilyH hH
    have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ (H.degree_le_maxDegree w).trans (by omega)
    rcases hH_conn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
      hpath | ⟨hcard3, ⟨e⟩⟩
    · obtain ⟨e⟩ := hpath
      have h5 : 5 ≤ Fintype.card W := by
        by_contra hlt
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH_conn.nonempty
        exact (hH_np (Fintype.card W) hpos (by omega)).false e
      exact rainbowPreorder_starGraph_three_pathGraph_five.trans
        (RainbowPreorder.of_isContained
          ((pathGraph_isContained_of_le h5).trans ⟨e.symm.toCopy⟩))
    · exact rainbowPreorder_starGraph_three_cycleGraph_three.trans
        ((rainbowPreorder_cycleGraph_three_cycleGraph hcard3).trans
          (RainbowPreorder.of_isContained ⟨e.symm.toCopy⟩))

/-- If $H \in \mathcal{H}$ satisfies $H \le K_{1,3}$, then $H \simeq K_{1,3}$ or
$H \simeq K_{1,3}^+$. -/
theorem iso_starGraph_three_or_subdividedStar_three_of_rainbowPreorder
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : IsInFamilyH H)
    (hle : RainbowPreorder H (starGraph (0 : Fin 4))) :
    Nonempty (H ≃g starGraph (0 : Fin 4)) ∨ Nonempty (H ≃g subdividedStar 3) := by
  classical
  have := Fintype.ofFinite W
  have hH_conn := (isInFamilyH_iff.mp hH).1
  have hH_np := (isInFamilyH_iff.mp hH).2
  by_cases hsub : starGraph (0 : Fin 4) ⊑ H
  · by_cases hiso : Nonempty (H ≃g starGraph (0 : Fin 4))
    · exact Or.inl hiso
    · have hstrict : IsStrictSubgraph (starGraph (0 : Fin 4)) H :=
        isStrictSubgraph_iff.mpr ⟨hsub, ⟨fun e ↦ hiso ⟨e⟩⟩⟩
      obtain ⟨k, _, ⟨e₁⟩, ⟨e₂⟩⟩ :=
        (clms_connected_iff hH_conn (connected_starGraph 0) (by decide)).mp ⟨hstrict, hle⟩
      have hk3 : k = 3 := by
        have h := Fintype.card_congr e₂.toEquiv
        simp only [Fintype.card_fin] at h; omega
      exact Or.inr ⟨hk3 ▸ e₁⟩
  · exfalso
    have hdeg2 : ∀ w : W, H.degree w ≤ 2 := fun w ↦ by
      by_contra h3
      exact hsub (starGraph_isContained_of_le_degree (k := 3) (r := w) (by omega))
    have hT : H.IsTree :=
      isTree_of_rainbowPreorder_isTree hH (isInFamilyH_starGraph (by omega))
        (isTree_starGraph 0) hle
    rcases hH_conn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg2 with
      hpath | ⟨hcard3, ⟨e⟩⟩
    · obtain ⟨e⟩ := hpath
      have h5 : 5 ≤ Fintype.card W := by
        by_contra hlt
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH_conn.nonempty
        exact (hH_np (Fintype.card W) hpos (by omega)).false e
      have hP5_sub : pathGraph 5 ⊑ H := (pathGraph_isContained_of_le h5).trans ⟨e.symm.toCopy⟩
      exact not_rainbowPreorder_pathGraph_five_starGraph (by omega : 2 ≤ 3)
        ((RainbowPreorder.of_isContained hP5_sub).trans hle)
    · have hcyc : ¬ (cycleGraph (Fintype.card W)).IsAcyclic := not_isAcyclic_cycleGraph hcard3
      exact hcyc fun _ c hc ↦ hT.isAcyclic (c.map e.symm.toHom) (hc.map e.symm.injective)

/-- In $(\mathcal{H}/\!\equiv, \le)$, the class of $K_{1,3}$ is the minimum element (`IsLeast`). -/
theorem isLeast_toHClass_starGraph_three :
    IsLeast (Set.univ : Set HClass)
      (toHClass (starGraph (0 : Fin 4)) (isInFamilyH_starGraph (by omega))) := by
  refine ⟨Set.mem_univ _, fun x _ ↦ ?_⟩
  obtain ⟨A, rfl⟩ := HClass.exists_rep x
  exact (toHClass_le_toHClass_iff (isInFamilyH_starGraph (by omega)) A.mem_H).mpr
    (rainbowPreorder_starGraph_three A.mem_H)

/-! ### 4. $P_5 \le B$ (`Lemma \ref{barbell}`) -/

private lemma false_of_pathGraph_five {V K : Type*} (C : TopEdgeLabeling V K)
    (hfree : C.IsRainbowFree (pathGraph 5)) {v₀ v₁ v₂ v₃ v₄ : V} {d₁ d₂ d₃ d₄ : K}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hc1 : C.get v₀ v₁ h01 = d₁) (hc2 : C.get v₁ v₂ h12 = d₂)
    (hc3 : C.get v₂ v₃ h23 = d₃) (hc4 : C.get v₃ v₄ h34 = d₄)
    (hd12 : d₁ ≠ d₂) (hd13 : d₁ ≠ d₃) (hd14 : d₁ ≠ d₄)
    (hd23 : d₂ ≠ d₃) (hd24 : d₂ ≠ d₄) (hd34 : d₃ ≠ d₄) : False := by
  let x : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x, Ne.symm]
  let g := copyPathTop x hx
  have hg : ∀ i : Fin 5, g i = x i := copyPathTop_apply x hx
  refine hfree g (isRainbowCopy_of_four_edges C g (s₁ := s(0, 1)) (s₂ := s(1, 2))
    (s₃ := s(2, 3)) (s₄ := s(3, 4)) ?_ hd12 hd13 hd14 hd23 hd24 hd34)
  rintro ⟨s, hs⟩; induction s using Sym2.ind with | _ i j =>
  change (pathGraph 5).Adj i j at hs
  change _ ∧ C.get (g i) (g j) (g.toHom.map_adj hs) = _ ∨ _
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hs (by decide)
    | exact Or.inl ⟨rfl, topGet_eq C _ h01 (hg 0) (hg 1) hc1⟩
    | exact Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h01 (hg 1) (hg 0) hc1⟩
    | exact Or.inr (Or.inl ⟨rfl, topGet_eq C _ h12 (hg 1) (hg 2) hc2⟩)
    | exact Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h12 (hg 2) (hg 1) hc2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, topGet_eq C _ h23 (hg 2) (hg 3) hc3⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, topGet_swap_eq C _ h23 (hg 3) (hg 2) hc3⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, topGet_eq C _ h34 (hg 3) (hg 4) hc4⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, topGet_swap_eq C _ h34 (hg 4) (hg 3) hc4⟩))

/-- Every rainbow $P_5$-free edge-colored complete graph is rainbow $B$-free. -/
theorem isRainbowFree_barbellGraph_of_isRainbowFree_pathGraph_five {V K : Type*}
    (C : TopEdgeLabeling V K) (hfree : C.IsRainbowFree (pathGraph 5)) :
    C.IsRainbowFree barbellGraph := by
  intro f hf
  let x₁ := f (.inl (some 0))
  let x₂ := f (.inl (some 1))
  let x₃ := f (.inl none)
  let x₄ := f (.inr none)
  let x₅ := f (.inr (some 0))
  let x₆ := f (.inr (some 1))
  have hinj : ∀ a b : Option (Fin 2) ⊕ Option (Fin 2), a ≠ b → f a ≠ f b :=
    fun _ _ hab ↦ f.injective.ne hab
  have h13 : x₁ ≠ x₃ := hinj _ _ (by decide)
  have h23 : x₂ ≠ x₃ := hinj _ _ (by decide)
  have h34 : x₃ ≠ x₄ := hinj _ _ (by decide)
  have h45 : x₄ ≠ x₅ := hinj _ _ (by decide)
  have h46 : x₄ ≠ x₆ := hinj _ _ (by decide)
  have h12 : x₁ ≠ x₂ := hinj _ _ (by decide)
  have h21 : x₂ ≠ x₁ := hinj _ _ (by decide)
  have h31 : x₃ ≠ x₁ := hinj _ _ (by decide)
  have h32 : x₃ ≠ x₂ := hinj _ _ (by decide)
  have h43 : x₄ ≠ x₃ := hinj _ _ (by decide)
  have h54 : x₅ ≠ x₄ := hinj _ _ (by decide)
  have h64 : x₆ ≠ x₄ := hinj _ _ (by decide)
  have h56 : x₅ ≠ x₆ := hinj _ _ (by decide)
  have h65 : x₆ ≠ x₅ := hinj _ _ (by decide)
  have h14 : x₁ ≠ x₄ := hinj _ _ (by decide)
  have h41 : x₄ ≠ x₁ := hinj _ _ (by decide)
  have h15 : x₁ ≠ x₅ := hinj _ _ (by decide)
  have h16 : x₁ ≠ x₆ := hinj _ _ (by decide)
  have h24 : x₂ ≠ x₄ := hinj _ _ (by decide)
  have h25 : x₂ ≠ x₅ := hinj _ _ (by decide)
  have h26 : x₂ ≠ x₆ := hinj _ _ (by decide)
  have h35 : x₃ ≠ x₅ := hinj _ _ (by decide)
  have h36 : x₃ ≠ x₆ := hinj _ _ (by decide)
  have h42 : x₄ ≠ x₂ := hinj _ _ (by decide)
  have h51 : x₅ ≠ x₁ := hinj _ _ (by decide)
  have h52 : x₅ ≠ x₂ := hinj _ _ (by decide)
  have h53 : x₅ ≠ x₃ := hinj _ _ (by decide)
  have h61 : x₆ ≠ x₁ := hinj _ _ (by decide)
  have h62 : x₆ ≠ x₂ := hinj _ _ (by decide)
  have h63 : x₆ ≠ x₃ := hinj _ _ (by decide)
  have cne : ∀ {a b c d : Option (Fin 2) ⊕ Option (Fin 2)}
      (hab : barbellGraph.Adj a b) (hcd : barbellGraph.Adj c d), s(a, b) ≠ s(c, d) →
      C.get (f a) (f b) (f.toHom.map_adj hab) ≠ C.get (f c) (f d) (f.toHom.map_adj hcd) :=
    fun hab hcd hs ↦ hf.ne_of_adj hab hcd hs
  have e13 : barbellGraph.Adj (.inl (some 0)) (.inl none) := by decide
  have e23 : barbellGraph.Adj (.inl (some 1)) (.inl none) := by decide
  have e34 : barbellGraph.Adj (.inl none) (.inr none) := by decide
  have e45 : barbellGraph.Adj (.inr none) (.inr (some 0)) := by decide
  have e46 : barbellGraph.Adj (.inr none) (.inr (some 1)) := by decide
  let c1 := C.get x₁ x₃ (f.toHom.map_adj e13)
  let c2 := C.get x₂ x₃ (f.toHom.map_adj e23)
  let c3 := C.get x₃ x₄ (f.toHom.map_adj e34)
  let c4 := C.get x₄ x₅ (f.toHom.map_adj e45)
  let c5 := C.get x₄ x₆ (f.toHom.map_adj e46)
  have h12_ne : c1 ≠ c2 := cne e13 e23 (by decide)
  have h13_ne : c1 ≠ c3 := cne e13 e34 (by decide)
  have h14_ne : c1 ≠ c4 := cne e13 e45 (by decide)
  have h15_ne : c1 ≠ c5 := cne e13 e46 (by decide)
  have h23_ne : c2 ≠ c3 := cne e23 e34 (by decide)
  have h24_ne : c2 ≠ c4 := cne e23 e45 (by decide)
  have h25_ne : c2 ≠ c5 := cne e23 e46 (by decide)
  have h34_ne : c3 ≠ c4 := cne e34 e45 (by decide)
  have h35_ne : c3 ≠ c5 := cne e34 e46 (by decide)
  have h45_ne : c4 ≠ c5 := cne e45 e46 (by decide)
  have hc12_234 : C.get x₁ x₂ h12 = c2 ∨ C.get x₁ x₂ h12 = c3 ∨ C.get x₁ x₂ h12 = c4 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      rfl rfl rfl rfl h.1 h.2.1 h.2.2 h23_ne h24_ne h34_ne
  have hc12_135 : C.get x₁ x₂ h12 = c1 ∨ C.get x₁ x₂ h12 = c3 ∨ C.get x₁ x₂ h12 = c5 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h21 h23 h24 h26 h13 h14 h16 h34 h36 h46
      (topGet_comm C h21 h12) rfl rfl rfl h.1 h.2.1 h.2.2 h13_ne h15_ne h35_ne
  have hc12_eq : C.get x₁ x₂ h12 = c3 := by
    rcases hc12_234 with h | h | h <;> rcases hc12_135 with h' | h' | h' <;>
      first
      | exact h | exact h' | exact absurd (h.symm.trans h') h12_ne.symm
      | exact absurd (h.symm.trans h') h14_ne.symm | exact absurd (h.symm.trans h') h25_ne
      | exact absurd (h.symm.trans h') h45_ne
  have hc56_234 : C.get x₅ x₆ h56 = c4 ∨ C.get x₅ x₆ h56 = c3 ∨ C.get x₅ x₆ h56 = c2 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h65 h64 h63 h62 h54 h53 h52 h43 h42 h32
      (topGet_comm C h65 h56) (topGet_comm C h54 h45) (topGet_comm C h43 h34)
      (topGet_comm C h32 h23) h.1 h.2.1 h.2.2 h34_ne.symm h24_ne.symm h23_ne.symm
  have hc56_135 : C.get x₅ x₆ h56 = c5 ∨ C.get x₅ x₆ h56 = c3 ∨ C.get x₅ x₆ h56 = c1 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h56 h54 h53 h51 h64 h63 h61 h43 h41 h31
      rfl (topGet_comm C h64 h46) (topGet_comm C h43 h34) (topGet_comm C h31 h13)
      h.1 h.2.1 h.2.2 h35_ne.symm h15_ne.symm h13_ne.symm
  have hc56_eq : C.get x₅ x₆ h56 = c3 := by
    rcases hc56_234 with h | h | h <;> rcases hc56_135 with h' | h' | h' <;>
      first
      | exact h | exact h' | exact absurd (h.symm.trans h') h45_ne
      | exact absurd (h.symm.trans h') h14_ne.symm | exact absurd (h.symm.trans h') h25_ne
      | exact absurd (h.symm.trans h') h12_ne.symm
  have hc14_234 : C.get x₁ x₄ h14 = c2 ∨ C.get x₁ x₄ h14 = c3 ∨ C.get x₁ x₄ h14 = c4 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h32 h31 h34 h35 h21 h24 h25 h14 h15 h45
      (topGet_comm C h32 h23) ((topGet_comm C h21 h12).trans hc12_eq) rfl rfl
      h23_ne h.1.symm h24_ne h.2.1.symm h34_ne h.2.2
  have hc14_235 : C.get x₁ x₄ h14 = c2 ∨ C.get x₁ x₄ h14 = c3 ∨ C.get x₁ x₄ h14 = c5 := by
    by_contra h; push Not at h
    exact false_of_pathGraph_five C hfree h32 h31 h34 h36 h21 h24 h26 h14 h16 h46
      (topGet_comm C h32 h23) ((topGet_comm C h21 h12).trans hc12_eq) rfl rfl
      h23_ne h.1.symm h25_ne h.2.1.symm h35_ne h.2.2
  have hc14_23 : C.get x₁ x₄ h14 = c2 ∨ C.get x₁ x₄ h14 = c3 := by
    rcases hc14_234 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · rcases hc14_235 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd (h.symm.trans h') h45_ne
  rcases hc14_23 with h14_2 | h14_3
  · exact false_of_pathGraph_five C hfree h31 h34 h35 h36 h14 h15 h16 h45 h46 h56
      (topGet_comm C h31 h13) h14_2 rfl hc56_eq
      h12_ne h14_ne h13_ne h24_ne h23_ne h34_ne.symm
  · exact false_of_pathGraph_five C hfree h23 h21 h24 h25 h31 h34 h35 h14 h15 h45
      rfl (topGet_comm C h31 h13) h14_3 rfl
      h12_ne.symm h23_ne h24_ne h13_ne h14_ne h34_ne

/-- In the rainbow-forbidden preorder, $P_5 \le B$. -/
theorem rainbowPreorder_pathGraph_five_barbellGraph :
    RainbowPreorder (pathGraph 5) barbellGraph :=
  ⟨1, by omega, fun _ _ C _ hfree ↦
    isRainbowFree_barbellGraph_of_isRainbowFree_pathGraph_five C hfree⟩

end Papers.arxiv_2502_00667
