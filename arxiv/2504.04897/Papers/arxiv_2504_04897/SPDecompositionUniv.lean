module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Federico Corò, Giacomo
   Paesani, "The Minimum Eternal Vertex Cover Problem on a Subclass of Series-Parallel Graphs",
   arXiv:2504.04897, https://arxiv.org/abs/2504.04897. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04897.SPDecomposition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Universal SP-Decomposition Alternation Bound for Melon Graphs

This module completes **Lemma `lem:alt`** from Section 4 of Calamoneri–Corò–Paesani
(`arXiv:2504.04897`), proving the universal direction `melon_spTree_alt_le_one`: *every* binary
SP-decomposition tree `T` representing a `k`-melon multigraph (`k ≥ 1`) satisfies `T.alt ≤ 1`
(and `T.alt = 0` when `k = 1`).
-/

namespace Papers.arxiv_2504_04897

public section

/-! ### Universal Bound: Every SP-Tree of a Melon Has `α(T) ≤ 1` -/

/-- In `seriesMulti G₁ G₂`, every walk in the underlying simple graph from `Sum.inl x` to
`Sum.inr y` passes through `Sum.inl G₁.sink`. -/
private theorem seriesMulti_walk_mem_cut {V₁ V₂ : Type*}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    ∀ {a b : V₁ ⊕ {y : V₂ // y ≠ G₂.source}}
      (p : (seriesMulti G₁ G₂).toSimpleGraph.Walk a b),
      (∃ x, a = .inl x) → (∃ y, b = .inr y) → .inl G₁.sink ∈ p.support := by
  intro a b p
  classical
  induction p with
  | nil => rintro ⟨x, rfl⟩ ⟨y, h⟩; cases h
  | @cons u v w hadj rest ih =>
    rintro ⟨x, rfl⟩ ⟨y, rfl⟩
    rcases v with x' | y'
    · exact List.mem_cons_of_mem _ (ih ⟨x', rfl⟩ ⟨y, rfl⟩)
    · have hcut : x = G₁.sink := by
        change 0 < (if x = G₁.sink then G₂.mult G₂.source y'.1 else 0) at hadj
        split_ifs at hadj with h
        · exact h
        · exact absurd hadj (Nat.lt_irrefl 0)
      subst hcut
      exact List.mem_cons_self

/-- In `parallelMulti G₁ G₂`, no edge connects a non-terminal vertex of `G₁` (`Sum.inl x` with
`x ≠ G₁.source, G₁.sink`) to a vertex of `G₂` (`Sum.inr y`). -/
private theorem parallelMulti_not_adj_inl_inr {V₁ V₂ : Type*}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    {x : V₁} (hxs : x ≠ G₁.source) (hxt : x ≠ G₁.sink)
    (y : {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}) :
    ¬ (parallelMulti G₁ G₂).toSimpleGraph.Adj (.inl x) (.inr y) := by
  classical
  change ¬ (0 < (if x = G₁.source then G₂.mult G₂.source y.1 else 0) +
    (if x = G₁.sink then G₂.mult G₂.sink y.1 else 0))
  simp [hxs, hxt]

/-- In a `1`-melon of length `L ≥ 1`, the source vertex has degree `1`. -/
private theorem oneMelon_degree_source {L : ℕ} (hL : 1 ≤ L) :
    (melonMultiGraph (fun _ : Fin 1 ↦ L)).degree .source = 1 := by
  let eqv : Bool ⊕ Fin (L - 1) ≃ MelonVert (fun _ : Fin 1 ↦ L) :=
    { toFun := fun x ↦ match x with
        | .inl false => .source
        | .inl true => .sink
        | .inr j => .inner 0 j
      invFun := fun v ↦ match v with
        | .source => .inl false
        | .sink => .inl true
        | .inner _ j => .inr j
      left_inv := fun x ↦ by rcases x with (_ | _) | j <;> rfl
      right_inv := fun v ↦ by
        cases v with
        | source => rfl
        | sink => rfl
        | inner i j =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; rfl }
  rw [TwoTermMultiGraph.degree_eq]
  rw [← Equiv.sum_comp eqv, Fintype.sum_sum_type, Fintype.sum_bool]
  change (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source .sink +
      (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source .source +
      ∑ j : Fin (L - 1), (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source (.inner 0 j) = 1
  have hts : (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source .source = 0 := rfl
  have hst : (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source .sink =
      if L = 1 then 1 else 0 := by
    change (Finset.univ.filter fun _ : Fin 1 ↦ L = 1).card = if L = 1 then 1 else 0
    split_ifs with h <;> simp [h]
  rw [hts, hst, Nat.add_zero]
  by_cases h1 : L = 1
  · subst h1; simp
  · simp only [h1, ↓reduceIte, Nat.zero_add]
    have hpt : ∀ j : Fin (L - 1),
        (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult .source (.inner 0 j) =
          if j = ⟨L - 2, by omega⟩ then 1 else 0 := fun j ↦ by
      change (if j.1 + 2 = L then 1 else 0) = if j = ⟨L - 2, by omega⟩ then 1 else 0
      have hiff : j.1 + 2 = L ↔ j = ⟨L - 2, by omega⟩ := by
        constructor
        · intro h; exact Fin.ext (by dsimp; omega)
        · intro h; rw [h]; dsimp; omega
      simp only [hiff]
    simp_rw [hpt]
    simp [Finset.sum_ite_eq']

/-- Every SP-tree representing a `1`-melon (path) has only series internal nodes
(`T.altFrom (some false) = 0`). -/
private theorem oneMelon_spTree_altFrom_false (T : SPTree) :
    ∀ {L : ℕ}, 1 ≤ L →
      Nonempty (T.toMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ L)) →
      T.altFrom (some false) = 0 := by
  induction T with
  | leaf => intro _ _ _; rfl
  | parallel l r _ _ =>
    intro L hL ⟨e⟩
    classical
    have hdeg := e.map_degree (SPTree.parallel l r).toMultiGraph.source
    rw [e.map_source] at hdeg
    change (melonMultiGraph (fun _ : Fin 1 ↦ L)).degree .source = _ at hdeg
    rw [oneMelon_degree_source hL] at hdeg
    have hpar := parallelMulti_degree_source l.toMultiGraph r.toMultiGraph
    have h1 : 1 ≤ l.toMultiGraph.degree l.toMultiGraph.source := l.source_degree_pos
    have h2 : 1 ≤ r.toMultiGraph.degree r.toMultiGraph.source := r.source_degree_pos
    have h3 : (SPTree.parallel l r).toMultiGraph.degree (SPTree.parallel l r).toMultiGraph.source =
        l.toMultiGraph.degree l.toMultiGraph.source +
        r.toMultiGraph.degree r.toMultiGraph.source := hpar
    omega
  | series l r ihl ihr =>
    intro L hL ⟨e⟩
    classical
    have hsrc : e.toEquiv (.inl l.toMultiGraph.source) = .source := e.map_source
    have hsink : e.toEquiv (.inr ⟨r.toMultiGraph.sink, r.toMultiGraph.source_ne_sink.symm⟩) =
        .sink := e.map_sink
    have hsrc_symm : e.toEquiv.symm .source = .inl l.toMultiGraph.source := e.symm.map_source
    have hsink_symm : e.toEquiv.symm .sink =
        .inr ⟨r.toMultiGraph.sink, r.toMultiGraph.source_ne_sink.symm⟩ := e.symm.map_sink
    have hcut_ne_s : e.toEquiv (.inl l.toMultiGraph.sink) ≠ .source := by
      rw [← hsrc]
      exact fun h ↦ l.toMultiGraph.source_ne_sink (Sum.inl.inj (e.toEquiv.injective h)).symm
    have hcut_ne_t : e.toEquiv (.inl l.toMultiGraph.sink) ≠ .sink := by
      rw [← hsink]
      intro h; have := e.toEquiv.injective h; cases this
    cases hcut : e.toEquiv (.inl l.toMultiGraph.sink) with
    | source => exact absurd hcut hcut_ne_s
    | sink => exact absurd hcut hcut_ne_t
    | inner i₀ p =>
      have hi₀ : i₀ = 0 := Subsingleton.elim i₀ 0; subst hi₀
      have hp : p.1 < L - 1 := p.isLt
      let G := seriesMulti l.toMultiGraph r.toMultiGraph
      have hinr_below : ∀ m (hm : m < p.1),
          ∃ y, e.toEquiv.symm (.inner 0 ⟨m, by omega⟩) = .inr y := by
        intro m hm
        induction m with
        | zero =>
          by_contra hnot
          cases hx : e.toEquiv.symm (.inner 0 ⟨0, by omega⟩) with
          | inr y => exact hnot ⟨y, hx⟩
          | inl x =>
            have hadj_m : (melonMultiGraph (fun _ : Fin 1 ↦ L)).toSimpleGraph.Adj
                (.inner 0 ⟨0, by omega⟩) .sink := by
              change 0 < (if (0 : ℕ) = 0 then 1 else 0); decide
            have hadj_G : G.toSimpleGraph.Adj (.inl x) (.inr ⟨r.toMultiGraph.sink,
                r.toMultiGraph.source_ne_sink.symm⟩) := by
              have h := (e.toSimpleGraphIso.symm.map_rel_iff).mpr hadj_m
              change G.toSimpleGraph.Adj (e.toEquiv.symm _) (e.toEquiv.symm _) at h
              rwa [hx, hsink_symm] at h
            have hxeq : x = l.toMultiGraph.sink := by
              change 0 < (if x = l.toMultiGraph.sink then _ else 0) at hadj_G
              split_ifs at hadj_G with h
              · exact h
              · exact absurd hadj_G (Nat.lt_irrefl 0)
            subst hxeq
            have := congrArg e.toEquiv hx
            rw [Equiv.apply_symm_apply, hcut] at this
            have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj this).2)
            dsimp at this; omega
        | succ m ihm =>
          obtain ⟨y, hy⟩ := ihm (by omega)
          by_contra hnot
          cases hx : e.toEquiv.symm (.inner 0 ⟨m + 1, by omega⟩) with
          | inr y' => exact hnot ⟨y', hx⟩
          | inl x =>
            have hadj_m : (melonMultiGraph (fun _ : Fin 1 ↦ L)).toSimpleGraph.Adj
                (.inner 0 ⟨m + 1, by omega⟩) (.inner 0 ⟨m, by omega⟩) := by
              change 0 < (if (0 : Fin 1) = 0 ∧ (m + 1 + 1 = m ∨ m + 1 = m + 1) then 1 else 0)
              simp
            have hadj_G : G.toSimpleGraph.Adj (.inl x) (.inr y) := by
              have h := (e.toSimpleGraphIso.symm.map_rel_iff).mpr hadj_m
              change G.toSimpleGraph.Adj (e.toEquiv.symm _) (e.toEquiv.symm _) at h
              rwa [hx, hy] at h
            have hxeq : x = l.toMultiGraph.sink := by
              change 0 < (if x = l.toMultiGraph.sink then _ else 0) at hadj_G
              split_ifs at hadj_G with h
              · exact h
              · exact absurd hadj_G (Nat.lt_irrefl 0)
            subst hxeq
            have := congrArg e.toEquiv hx
            rw [Equiv.apply_symm_apply, hcut] at this
            have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj this).2)
            dsimp at this; omega
      have hinl_above : ∀ d (hd : p.1 + 1 + d < L - 1),
          ∃ x, e.toEquiv.symm (.inner 0 ⟨L - 2 - d, by omega⟩) = .inl x := by
        intro d hd
        induction d with
        | zero =>
          by_contra hnot
          cases hy : e.toEquiv.symm (.inner 0 ⟨L - 2 - 0, by omega⟩) with
          | inl x => exact hnot ⟨x, hy⟩
          | inr y =>
            have hadj_m : (melonMultiGraph (fun _ : Fin 1 ↦ L)).toSimpleGraph.Adj
                .source (.inner 0 ⟨L - 2 - 0, by omega⟩) := by
              change 0 < (if L - 2 - 0 + 2 = L then 1 else 0)
              have hcond : L - 2 - 0 + 2 = L := by omega
              simp only [hcond, ↓reduceIte]; decide
            have hadj_G : G.toSimpleGraph.Adj (.inl l.toMultiGraph.source) (.inr y) := by
              have h := (e.toSimpleGraphIso.symm.map_rel_iff).mpr hadj_m
              change G.toSimpleGraph.Adj (e.toEquiv.symm _) (e.toEquiv.symm _) at h
              rwa [hsrc_symm, hy] at h
            have hseq : l.toMultiGraph.source = l.toMultiGraph.sink := by
              change 0 < (if l.toMultiGraph.source = l.toMultiGraph.sink then _ else 0) at hadj_G
              split_ifs at hadj_G with h
              · exact h
              · exact absurd hadj_G (Nat.lt_irrefl 0)
            exact l.toMultiGraph.source_ne_sink hseq
        | succ d ihd =>
          obtain ⟨x, hx⟩ := ihd (by omega)
          have hne_cut : x ≠ l.toMultiGraph.sink := by
            intro h; subst h
            have := congrArg e.toEquiv hx
            rw [Equiv.apply_symm_apply, hcut] at this
            have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj this).2)
            dsimp at this; omega
          by_contra hnot
          cases hy : e.toEquiv.symm (.inner 0 ⟨L - 2 - (d + 1), by omega⟩) with
          | inl x' => exact hnot ⟨x', hy⟩
          | inr y =>
            have hadj_m : (melonMultiGraph (fun _ : Fin 1 ↦ L)).toSimpleGraph.Adj
                (.inner 0 ⟨L - 2 - d, by omega⟩) (.inner 0 ⟨L - 2 - (d + 1), by omega⟩) := by
              change 0 < (if (0 : Fin 1) = 0 ∧
                (L - 2 - d + 1 = L - 2 - (d + 1) ∨ L - 2 - (d + 1) + 1 = L - 2 - d) then 1 else 0)
              have hcond : (0 : Fin 1) = 0 ∧
                  (L - 2 - d + 1 = L - 2 - (d + 1) ∨ L - 2 - (d + 1) + 1 = L - 2 - d) :=
                ⟨rfl, Or.inr (by omega)⟩
              simp only [hcond]; decide
            have hadj_G : G.toSimpleGraph.Adj (.inl x) (.inr y) := by
              have h := (e.toSimpleGraphIso.symm.map_rel_iff).mpr hadj_m
              change G.toSimpleGraph.Adj (e.toEquiv.symm _) (e.toEquiv.symm _) at h
              rwa [hx, hy] at h
            have hxeq : x = l.toMultiGraph.sink := by
              change 0 < (if x = l.toMultiGraph.sink then _ else 0) at hadj_G
              split_ifs at hadj_G with h
              · exact h
              · exact absurd hadj_G (Nat.lt_irrefl 0)
            exact hne_cut hxeq
      let b := p.1 + 1
      let a := L - b
      have ha : 1 ≤ a := by omega
      have hb : 1 ≤ b := by omega
      let eL_to : l.Vert → MelonVert (fun _ : Fin 1 ↦ a) := fun x ↦
        match h : e.toEquiv (.inl x) with
        | .source => .source
        | .sink =>
          False.elim (by
            have : e.toEquiv (.inl x) = e.toEquiv (.inr ⟨r.toMultiGraph.sink,
                r.toMultiGraph.source_ne_sink.symm⟩) := h.trans hsink.symm
            cases e.toEquiv.injective this)
        | .inner i j =>
          if hj : j.1 = p.1 then .sink
          else if hj' : p.1 < j.1 then .inner 0 ⟨j.1 - b, by have := j.isLt; omega⟩
          else
            False.elim (by
              have hi : i = 0 := Subsingleton.elim i 0; subst hi
              have hlt : j.1 < p.1 := by omega
              obtain ⟨y, hy⟩ := hinr_below j.1 hlt
              have h1 := (e.toEquiv.symm_apply_apply (.inl x)).symm.trans
                (congrArg e.toEquiv.symm h)
              rw [hy] at h1; cases h1)
      let eL_inv : MelonVert (fun _ : Fin 1 ↦ a) → l.Vert
        | .source => l.toMultiGraph.source
        | .sink => l.toMultiGraph.sink
        | .inner _ j =>
          have hd : p.1 + 1 + (a - 2 - j.1) < L - 1 := by have := j.isLt; omega
          Classical.choose (hinl_above (a - 2 - j.1) hd)
      have heL_spec : ∀ j : Fin (a - 1),
          e.toEquiv (.inl (eL_inv (.inner 0 j))) =
            .inner 0 ⟨b + j.1, by have := j.isLt; omega⟩ := by
        intro j
        have hd : p.1 + 1 + (a - 2 - j.1) < L - 1 := by have := j.isLt; omega
        have hspec := Classical.choose_spec (hinl_above (a - 2 - j.1) hd)
        have h1 := congrArg e.toEquiv hspec
        rw [Equiv.apply_symm_apply] at h1
        rw [← h1]
        exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp; have := j.isLt; omega))
      have heL_apply : ∀ u : MelonVert (fun _ : Fin 1 ↦ a),
          e.toEquiv (.inl (eL_inv u)) =
            match u with
            | .source => .source
            | .sink => .inner 0 p
            | .inner _ j => .inner 0 ⟨b + j.1, by have := j.isLt; omega⟩ := by
        intro u
        cases u with
        | source => exact hsrc
        | sink => exact hcut
        | inner i j =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          exact heL_spec j
      have heL_left : ∀ x : l.Vert, eL_inv (eL_to x) = x := by
        intro x
        dsimp [eL_to]
        split
        · next h => exact Sum.inl.inj (e.toEquiv.injective (hsrc.trans h.symm))
        · next h =>
          have := e.toEquiv.injective (h.trans hsink.symm); cases this
        · next i j h =>
          have hi : i = 0 := Subsingleton.elim i 0; subst hi
          split_ifs with hj1 hj2
          · have hpj : j = p := Fin.ext hj1; subst hpj
            exact Sum.inl.inj (e.toEquiv.injective (hcut.trans h.symm))
          · apply Sum.inl.inj; apply e.toEquiv.injective
            rw [heL_spec, h]
            exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp [b]; omega))
          · exfalso
            obtain ⟨y, hy⟩ := hinr_below j.1 (by omega)
            have h1 := (e.toEquiv.symm_apply_apply (.inl x)).symm.trans (congrArg e.toEquiv.symm h)
            rw [hy] at h1; cases h1
      have eL : l.toMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ a) :=
        { toEquiv :=
            { toFun := eL_to
              invFun := eL_inv
              left_inv := heL_left
              right_inv := fun u ↦ by
                cases u with
                | source =>
                  dsimp [eL_to, eL_inv]
                  split
                  · rfl
                  · next heq => rw [hsrc] at heq; cases heq
                  · next heq => rw [hsrc] at heq; cases heq
                | sink =>
                  dsimp [eL_to, eL_inv]
                  split
                  · next heq => rw [hcut] at heq; cases heq
                  · next heq => rw [hcut] at heq; cases heq
                  · next i j heq =>
                    rw [hcut] at heq
                    have hj : j.1 = p.1 := by
                      have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj heq).2)
                      exact this.symm
                    simp only [hj, ↓reduceDIte]
                | inner i j =>
                  have hi : i = 0 := Subsingleton.elim i 0; subst hi
                  dsimp [eL_to]
                  have h := heL_spec j
                  split
                  · next heq => rw [h] at heq; cases heq
                  · next heq => rw [h] at heq; cases heq
                  · next i₁ j₁ heq =>
                    rw [h] at heq
                    have hj1 : j₁.1 = b + j.1 := by
                      have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj heq).2)
                      exact this.symm
                    have h1 : ¬ j₁.1 = p.1 := by omega
                    have h2 : p.1 < j₁.1 := by omega
                    simp only [h1, ↓reduceDIte, h2]
                    exact congrArg (MelonVert.inner 0) (Fin.ext (by dsimp [b]; omega)) }
          map_mult := fun x y ↦ by
            have hinv_x := heL_left x
            have hinv_y := heL_left y
            have hm := e.map_mult (.inl x) (.inl y)
            change (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult (e.toEquiv (.inl x))
                (e.toEquiv (.inl y)) = l.toMultiGraph.mult x y at hm
            change (melonMultiGraph (fun _ : Fin 1 ↦ a)).mult (eL_to x) (eL_to y) =
              l.toMultiGraph.mult x y
            rw [← hm]
            conv_rhs => rw [← hinv_x, ← hinv_y, heL_apply (eL_to x), heL_apply (eL_to y)]
            cases eL_to x <;> cases eL_to y <;>
              simp only [melonMultiGraph_mult_source_sink, melonMultiGraph_mult_sink_source,
                melonMultiGraph_mult_source_inner, melonMultiGraph_mult_inner_source,
                melonMultiGraph_mult_sink_inner, melonMultiGraph_mult_inner_sink,
                melonMultiGraph_mult_inner_inner, TwoTermMultiGraph.loopless, true_and]
            · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ a = 1).card =
                  if a = 1 then 1 else 0 := by split_ifs with h <;> simp [h]
              rw [hcard]; split_ifs <;> omega
            · split_ifs <;> omega
            · have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ a = 1).card =
                  if a = 1 then 1 else 0 := by split_ifs with h <;> simp [h]
              rw [hcard]; split_ifs <;> omega
            · split_ifs <;> omega
            · split_ifs <;> omega
            · split_ifs <;> omega
            · rename_i i₁ j₁ i₂ j₂
              have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
              have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
              subst hi1; subst hi2
              simp only [true_and]; split_ifs <;> omega
          map_source := by
            change eL_to l.toMultiGraph.source = .source
            dsimp [eL_to]
            split
            · rfl
            · next heq => rw [hsrc] at heq; cases heq
            · next heq => rw [hsrc] at heq; cases heq
          map_sink := by
            change eL_to l.toMultiGraph.sink = .sink
            dsimp [eL_to]
            split
            · next heq => rw [hcut] at heq; cases heq
            · next heq => rw [hcut] at heq; cases heq
            · next i j heq =>
              rw [hcut] at heq
              have hj : j.1 = p.1 := by
                have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj heq).2)
                exact this.symm
              simp only [hj, ↓reduceDIte] }
      let eR_inv : MelonVert (fun _ : Fin 1 ↦ b) → r.Vert
        | .source => r.toMultiGraph.source
        | .sink => r.toMultiGraph.sink
        | .inner _ j => (Classical.choose (hinr_below j.1 (by have := j.isLt; omega))).1
      have heR_spec : ∀ j : Fin (b - 1),
          e.toEquiv (.inr (Classical.choose (hinr_below j.1 (by have := j.isLt; omega)))) =
            .inner 0 ⟨j.1, by have := j.isLt; omega⟩ := by
        intro j
        have hspec := Classical.choose_spec (hinr_below j.1 (by have := j.isLt; omega))
        have h1 := congrArg e.toEquiv hspec
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      let eR_to : r.Vert → MelonVert (fun _ : Fin 1 ↦ b) := fun y ↦
        if hy : y = r.toMultiGraph.source then .source
        else
          match h : e.toEquiv (.inr ⟨y, hy⟩) with
          | .sink => .sink
          | .source =>
            False.elim (by have := e.toEquiv.injective (h.trans hsrc.symm); cases this)
          | .inner i j =>
            if hj : j.1 < p.1 then .inner 0 ⟨j.1, by omega⟩
            else if hj' : j.1 = p.1 then
              False.elim (by
                have hi : i = 0 := Subsingleton.elim i 0; subst hi
                have hpj : j = p := Fin.ext hj'
                have := e.toEquiv.injective ((h.trans (congrArg _ hpj)).trans hcut.symm)
                cases this)
            else
              False.elim (by
                have hi : i = 0 := Subsingleton.elim i 0; subst hi
                have hjlt := j.isLt
                have hd : p.1 + 1 + (L - 2 - j.1) < L - 1 := by omega
                obtain ⟨x, hx⟩ := hinl_above (L - 2 - j.1) hd
                have h1 := (e.toEquiv.symm_apply_apply (.inr ⟨y, hy⟩)).symm.trans
                  (congrArg e.toEquiv.symm h)
                have heq : j = ⟨L - 2 - (L - 2 - j.1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq, hx] at h1; cases h1)
      have heR_left : ∀ y : r.Vert, eR_inv (eR_to y) = y := by
        intro y
        dsimp [eR_to]
        split_ifs with hy
        · exact hy.symm
        · split
          · next h =>
            have h1 := e.toEquiv.injective (h.trans hsink.symm)
            exact (congrArg Subtype.val (Sum.inr.inj h1)).symm
          · next h =>
            have := e.toEquiv.injective (h.trans hsrc.symm); cases this
          · next i j h =>
            have hi : i = 0 := Subsingleton.elim i 0; subst hi
            split_ifs with hj1 hj2
            · dsimp [eR_inv]
              have h1 := heR_spec ⟨j.1, by omega⟩
              have h2 := e.toEquiv.injective (h1.trans h.symm)
              exact congrArg Subtype.val (Sum.inr.inj h2)
            · exfalso
              have hpj : j = p := Fin.ext hj2; subst hpj
              have := e.toEquiv.injective (h.trans hcut.symm); cases this
            · exfalso
              have hd : p.1 + 1 + (L - 2 - j.1) < L - 1 := by have := j.isLt; omega
              obtain ⟨x, hx⟩ := hinl_above (L - 2 - j.1) hd
              have h1 := (e.toEquiv.symm_apply_apply (.inr ⟨y, hy⟩)).symm.trans
                (congrArg e.toEquiv.symm h)
              have heq : j = ⟨L - 2 - (L - 2 - j.1), by omega⟩ :=
                Fin.ext (by dsimp; have := j.isLt; omega)
              rw [heq, hx] at h1; cases h1
      have eR : r.toMultiGraph ≃tm melonMultiGraph (fun _ : Fin 1 ↦ b) :=
        { toEquiv :=
            { toFun := eR_to
              invFun := eR_inv
              left_inv := heR_left
              right_inv := fun u ↦ by
                cases u with
                | source => simp [eR_to, eR_inv]
                | sink =>
                  dsimp [eR_to, eR_inv]
                  simp only [r.toMultiGraph.source_ne_sink.symm, ↓reduceDIte]
                  split
                  · rfl
                  · next heq => rw [hsink] at heq; cases heq
                  · next heq => rw [hsink] at heq; cases heq
                | inner i j =>
                  have hi : i = 0 := Subsingleton.elim i 0; subst hi
                  dsimp [eR_to, eR_inv]
                  have hne := (Classical.choose (hinr_below j.1 (by have := j.isLt; omega))).2
                  simp only [hne, ↓reduceDIte]
                  have h := heR_spec j
                  split
                  · next heq => rw [h] at heq; cases heq
                  · next heq => rw [h] at heq; cases heq
                  · next i₁ j₁ heq =>
                    rw [h] at heq
                    have hj1 : j₁.1 = j.1 := by
                      have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj heq).2)
                      exact this.symm
                    have hlt : j₁.1 < p.1 := by have := j.isLt; omega
                    simp only [hlt, ↓reduceDIte]
                    exact congrArg (MelonVert.inner 0) (Fin.ext hj1) }
          map_mult := fun x y ↦ by
            change (melonMultiGraph (fun _ : Fin 1 ↦ b)).mult (eR_to x) (eR_to y) =
              r.toMultiGraph.mult x y
            by_cases hx : x = r.toMultiGraph.source
            · subst hx
              by_cases hy : y = r.toMultiGraph.source
              · subst hy; rw [r.toMultiGraph.loopless, (melonMultiGraph _).loopless]
              · have hm := e.map_mult (.inl l.toMultiGraph.sink) (.inr ⟨y, hy⟩)
                change (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult
                    (e.toEquiv (.inl l.toMultiGraph.sink)) (e.toEquiv (.inr ⟨y, hy⟩)) =
                    (if l.toMultiGraph.sink = l.toMultiGraph.sink then
                      r.toMultiGraph.mult r.toMultiGraph.source y else 0) at hm
                simp only [↓reduceIte, hcut] at hm
                rw [← hm]
                have hsrcR : eR_to r.toMultiGraph.source = .source := by simp [eR_to]
                rw [hsrcR]
                have hinv := heR_left y
                cases hyt : eR_to y with
                | source =>
                  rw [hyt] at hinv; exact absurd hinv.symm hy
                | sink =>
                  rw [hyt] at hinv
                  have hys : y = r.toMultiGraph.sink := hinv.symm
                  subst hys
                  rw [hsink, melonMultiGraph_mult_source_sink, melonMultiGraph_mult_inner_sink]
                  have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ b = 1).card =
                      if b = 1 then 1 else 0 := by split_ifs with h <;> simp [h]
                  rw [hcard]; split_ifs <;> omega
                | inner i j =>
                  have hi : i = 0 := Subsingleton.elim i 0; subst hi
                  rw [hyt] at hinv
                  have hsub : (⟨y, hy⟩ : {z : r.Vert // z ≠ r.toMultiGraph.source}) =
                      Classical.choose (hinr_below j.1 (by have := j.isLt; omega)) :=
                    Subtype.ext hinv.symm
                  rw [hsub, heR_spec j, melonMultiGraph_mult_source_inner,
                    melonMultiGraph_mult_inner_inner]
                  simp only [true_and]
                  have hj := j.isLt
                  split_ifs <;> omega
            · by_cases hy : y = r.toMultiGraph.source
              · subst hy
                rw [r.toMultiGraph.symm, (melonMultiGraph _).symm]
                have hm := e.map_mult (.inl l.toMultiGraph.sink) (.inr ⟨x, hx⟩)
                change (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult
                    (e.toEquiv (.inl l.toMultiGraph.sink)) (e.toEquiv (.inr ⟨x, hx⟩)) =
                    (if l.toMultiGraph.sink = l.toMultiGraph.sink then
                      r.toMultiGraph.mult r.toMultiGraph.source x else 0) at hm
                simp only [↓reduceIte, hcut] at hm
                rw [← hm]
                have hsrcR : eR_to r.toMultiGraph.source = .source := by simp [eR_to]
                rw [hsrcR]
                have hinv := heR_left x
                cases hxt : eR_to x with
                | source => rw [hxt] at hinv; exact absurd hinv.symm hx
                | sink =>
                  rw [hxt] at hinv
                  have hxs : x = r.toMultiGraph.sink := hinv.symm
                  subst hxs
                  rw [hsink, melonMultiGraph_mult_source_sink, melonMultiGraph_mult_inner_sink]
                  have hcard : (Finset.univ.filter fun _ : Fin 1 ↦ b = 1).card =
                      if b = 1 then 1 else 0 := by split_ifs with h <;> simp [h]
                  rw [hcard]; split_ifs <;> omega
                | inner i j =>
                  have hi : i = 0 := Subsingleton.elim i 0; subst hi
                  rw [hxt] at hinv
                  have hsub : (⟨x, hx⟩ : {z : r.Vert // z ≠ r.toMultiGraph.source}) =
                      Classical.choose (hinr_below j.1 (by have := j.isLt; omega)) :=
                    Subtype.ext hinv.symm
                  rw [hsub, heR_spec j, melonMultiGraph_mult_source_inner,
                    melonMultiGraph_mult_inner_inner]
                  simp only [true_and]
                  have hj := j.isLt
                  split_ifs <;> omega
              · have hm := e.map_mult (.inr ⟨x, hx⟩) (.inr ⟨y, hy⟩)
                change (melonMultiGraph (fun _ : Fin 1 ↦ L)).mult (e.toEquiv (.inr ⟨x, hx⟩))
                    (e.toEquiv (.inr ⟨y, hy⟩)) = r.toMultiGraph.mult x y at hm
                rw [← hm]
                have hinvx := heR_left x; have hinvy := heR_left y
                cases hxt : eR_to x with
                | source => rw [hxt] at hinvx; exact absurd hinvx.symm hx
                | sink =>
                  rw [hxt] at hinvx; have hxs : x = r.toMultiGraph.sink := hinvx.symm; subst hxs
                  rw [hsink]
                  cases hyt : eR_to y with
                  | source => rw [hyt] at hinvy; exact absurd hinvy.symm hy
                  | sink =>
                    rw [hyt] at hinvy; have hys : y = r.toMultiGraph.sink := hinvy.symm; subst hys
                    rw [hsink]; rfl
                  | inner i j =>
                    have hi : i = 0 := Subsingleton.elim i 0; subst hi
                    rw [hyt] at hinvy
                    have hsub : (⟨y, hy⟩ : {z : r.Vert // z ≠ r.toMultiGraph.source}) =
                        Classical.choose (hinr_below j.1 (by have := j.isLt; omega)) :=
                      Subtype.ext hinvy.symm
                    rw [hsub, heR_spec j, melonMultiGraph_mult_sink_inner,
                      melonMultiGraph_mult_sink_inner]
                | inner i₁ j₁ =>
                  have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0; subst hi1
                  rw [hxt] at hinvx
                  have hsub1 : (⟨x, hx⟩ : {z : r.Vert // z ≠ r.toMultiGraph.source}) =
                      Classical.choose (hinr_below j₁.1 (by have := j₁.isLt; omega)) :=
                    Subtype.ext hinvx.symm
                  rw [hsub1, heR_spec j₁]
                  cases hyt : eR_to y with
                  | source => rw [hyt] at hinvy; exact absurd hinvy.symm hy
                  | sink =>
                    rw [hyt] at hinvy; have hys : y = r.toMultiGraph.sink := hinvy.symm; subst hys
                    rw [hsink, melonMultiGraph_mult_inner_sink, melonMultiGraph_mult_inner_sink]
                  | inner i₂ j₂ =>
                    have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0; subst hi2
                    rw [hyt] at hinvy
                    have hsub2 : (⟨y, hy⟩ : {z : r.Vert // z ≠ r.toMultiGraph.source}) =
                        Classical.choose (hinr_below j₂.1 (by have := j₂.isLt; omega)) :=
                      Subtype.ext hinvy.symm
                    rw [hsub2, heR_spec j₂, melonMultiGraph_mult_inner_inner,
                      melonMultiGraph_mult_inner_inner]
          map_source := by simp [eR_to, melonMultiGraph_source]
          map_sink := by
            change eR_to r.toMultiGraph.sink = .sink
            dsimp [eR_to]
            simp only [r.toMultiGraph.source_ne_sink.symm, ↓reduceDIte]
            split
            · rfl
            · next heq => rw [hsink] at heq; cases heq
            · next heq => rw [hsink] at heq; cases heq }
      have h1 := ihl ha ⟨eL⟩
      have h2 := ihr hb ⟨eR⟩
      simp [SPTree.altFrom_series, h1, h2]

/-- Swapping the two components of a parallel multigraph composition yields an isomorphic
two-terminal multigraph. -/
private noncomputable def parallelMulti_swap_iso {V₁ V₂ : Type*}
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂) :
    parallelMulti G₁ G₂ ≃tm parallelMulti G₂ G₁ := by
  classical
  let f : V₁ ⊕ {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink} →
      V₂ ⊕ {x : V₁ // x ≠ G₁.source ∧ x ≠ G₁.sink}
    | .inl x =>
        if hx1 : x = G₁.source then .inl G₂.source
        else if hx2 : x = G₁.sink then .inl G₂.sink
        else .inr ⟨x, hx1, hx2⟩
    | .inr y => .inl y.1
  let g : V₂ ⊕ {x : V₁ // x ≠ G₁.source ∧ x ≠ G₁.sink} →
      V₁ ⊕ {y : V₂ // y ≠ G₂.source ∧ y ≠ G₂.sink}
    | .inl y =>
        if hy1 : y = G₂.source then .inl G₁.source
        else if hy2 : y = G₂.sink then .inl G₁.sink
        else .inr ⟨y, hy1, hy2⟩
    | .inr x => .inl x.1
  refine
    { toEquiv :=
        { toFun := f
          invFun := g
          left_inv := fun a ↦ by
            rcases a with x | ⟨y, hy1, hy2⟩
            · dsimp [f]
              split_ifs with hx1 hx2
              · subst hx1; simp [g]
              · subst hx2; simp [g, G₂.source_ne_sink.symm]
              · rfl
            · dsimp [f, g]; simp [hy1, hy2]
          right_inv := fun b ↦ by
            rcases b with y | ⟨x, hx1, hx2⟩
            · dsimp [g]
              split_ifs with hy1 hy2
              · subst hy1; simp [f]
              · subst hy2; simp [f, G₁.source_ne_sink.symm]
              · rfl
            · dsimp [f, g]; simp [hx1, hx2] }
      map_mult := fun a b ↦ ?_
      map_source := by
        change f (.inl G₁.source) = .inl G₂.source
        simp [f]
      map_sink := by
        change f (.inl G₁.sink) = .inl G₂.sink
        simp [f, G₁.source_ne_sink.symm] }
  change (parallelMulti G₂ G₁).mult (f a) (f b) = (parallelMulti G₁ G₂).mult a b
  rcases a with x | ⟨y, hy1, hy2⟩ <;> rcases b with z | ⟨w, hw1, hw2⟩
  · dsimp [f]
    by_cases hx1 : x = G₁.source
    · subst hx1
      by_cases hz1 : z = G₁.source
      · subst hz1
        simp [parallelMulti_mult_inl_inl, G₁.loopless, G₂.loopless, G₁.source_ne_sink,
          G₂.source_ne_sink]
      · by_cases hz2 : z = G₁.sink
        · subst hz2
          simp [parallelMulti_mult_inl_inl, G₁.source_ne_sink, G₁.source_ne_sink.symm,
            G₂.source_ne_sink, Nat.add_comm]
        · simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inl_inr, hz1, hz2,
            G₁.source_ne_sink, G₂.source_ne_sink]
    · by_cases hx2 : x = G₁.sink
      · subst hx2
        by_cases hz1 : z = G₁.source
        · subst hz1
          simp [parallelMulti_mult_inl_inl, G₁.source_ne_sink, G₁.source_ne_sink.symm,
            G₂.source_ne_sink, G₂.source_ne_sink.symm, G₁.symm, G₂.symm, Nat.add_comm]
        · by_cases hz2 : z = G₁.sink
          · subst hz2
            simp [parallelMulti_mult_inl_inl, G₁.source_ne_sink.symm, G₂.source_ne_sink.symm,
              G₁.loopless, G₂.loopless]
          · simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inl_inr, hz1, hz2,
              G₁.source_ne_sink.symm, G₂.source_ne_sink.symm]
      · by_cases hz1 : z = G₁.source
        · subst hz1
          simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inl, hx1, hx2,
            G₂.source_ne_sink, G₁.symm]
        · by_cases hz2 : z = G₁.sink
          · subst hz2
            simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inl, hx1, hx2,
              G₁.source_ne_sink.symm, G₂.source_ne_sink.symm, G₁.symm]
          · simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inr, hx1, hx2, hz1, hz2]
  · dsimp [f]
    by_cases hx1 : x = G₁.source
    · subst hx1; simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inl_inr,
        G₁.source_ne_sink, hw1, hw2]
    · by_cases hx2 : x = G₁.sink
      · subst hx2; simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inl_inr,
          G₁.source_ne_sink.symm, hw1, hw2]
      · simp [parallelMulti_mult_inl_inr, parallelMulti_mult_inr_inl, hx1, hx2, hw1, hw2]
  · dsimp [f]
    by_cases hz1 : z = G₁.source
    · subst hz1; simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inl,
        G₁.source_ne_sink, hy1, hy2, G₂.symm]
    · by_cases hz2 : z = G₁.sink
      · subst hz2; simp [parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inl,
          G₁.source_ne_sink.symm, hy1, hy2, G₂.symm]
      · simp [parallelMulti_mult_inl_inr, parallelMulti_mult_inr_inl, hz1, hz2, hy1, hy2]
  · simp [f, parallelMulti_mult_inl_inl, parallelMulti_mult_inr_inr, hy1, hy2, hw1, hw2]

/-- Left factor of a parallel composition isomorphic to a `k`-melon is itself a melon multigraph. -/
private theorem parallelMulti_left_is_melon {V₁ V₂ : Type*} [Fintype V₁]
    (G₁ : TwoTermMultiGraph V₁) (G₂ : TwoTermMultiGraph V₂)
    (hdeg₁ : 1 ≤ G₁.degree G₁.source)
    {k : ℕ} {len : Fin k → ℕ} (hpos : ∀ i, 1 ≤ len i)
    (e : parallelMulti G₁ G₂ ≃tm melonMultiGraph len) :
    ∃ (k₁ : ℕ) (len₁ : Fin k₁ → ℕ), 1 ≤ k₁ ∧ (∀ a, 1 ≤ len₁ a) ∧
      Nonempty (G₁ ≃tm melonMultiGraph len₁) := by
  classical
  have hsrc : e.toEquiv (.inl G₁.source) = .source := e.map_source
  have hsink : e.toEquiv (.inl G₁.sink) = .sink := e.map_sink
  have hpath_side : ∀ (i : Fin k) (j₁ j₂ : Fin (len i - 1)),
      (∃ x, e.toEquiv.symm (.inner i j₁) = .inl x) ↔
      (∃ x, e.toEquiv.symm (.inner i j₂) = .inl x) := by
    have hadj_same : ∀ (i : Fin k) (m : ℕ) (hm : m + 1 < len i - 1),
        (∃ x, e.toEquiv.symm (.inner i ⟨m, by omega⟩) = .inl x) ↔
        (∃ x, e.toEquiv.symm (.inner i ⟨m + 1, hm⟩) = .inl x) := by
      intro i m hm
      have hadj_m : (melonMultiGraph len).toSimpleGraph.Adj
          (.inner i ⟨m, by omega⟩) (.inner i ⟨m + 1, hm⟩) := by
        change 0 < (if i = i ∧ (m + 1 = m + 1 ∨ m + 1 + 1 = m) then 1 else 0); simp
      have hadj_G : (parallelMulti G₁ G₂).toSimpleGraph.Adj
          (e.toEquiv.symm (.inner i ⟨m, by omega⟩))
          (e.toEquiv.symm (.inner i ⟨m + 1, hm⟩)) :=
        (e.toSimpleGraphIso.symm.map_rel_iff).mpr hadj_m
      constructor
      · rintro ⟨x, hx⟩
        cases hy : e.toEquiv.symm (.inner i ⟨m + 1, hm⟩) with
        | inl x' => exact ⟨x', rfl⟩
        | inr y =>
          exfalso
          have hxs : x ≠ G₁.source := fun h ↦ by
            subst h; have := congrArg e.toEquiv hx; rw [Equiv.apply_symm_apply, hsrc] at this
            cases this
          have hxt : x ≠ G₁.sink := fun h ↦ by
            subst h; have := congrArg e.toEquiv hx; rw [Equiv.apply_symm_apply, hsink] at this
            cases this
          rw [hx, hy] at hadj_G
          exact parallelMulti_not_adj_inl_inr G₁ G₂ hxs hxt y hadj_G
      · rintro ⟨x, hx⟩
        cases hy : e.toEquiv.symm (.inner i ⟨m, by omega⟩) with
        | inl x' => exact ⟨x', rfl⟩
        | inr y =>
          exfalso
          have hxs : x ≠ G₁.source := fun h ↦ by
            subst h; have := congrArg e.toEquiv hx; rw [Equiv.apply_symm_apply, hsrc] at this
            cases this
          have hxt : x ≠ G₁.sink := fun h ↦ by
            subst h; have := congrArg e.toEquiv hx; rw [Equiv.apply_symm_apply, hsink] at this
            cases this
          rw [hx, hy] at hadj_G
          exact parallelMulti_not_adj_inl_inr G₁ G₂ hxs hxt y hadj_G.symm
    have hzero : ∀ (i : Fin k) (m : ℕ) (hm : m < len i - 1),
        (∃ x, e.toEquiv.symm (.inner i ⟨m, hm⟩) = .inl x) ↔
        (∃ x, e.toEquiv.symm (.inner i ⟨0, by omega⟩) = .inl x) := by
      intro i m
      induction m with
      | zero => intro _; exact Iff.rfl
      | succ m ih => intro hm; exact (hadj_same i m hm).symm.trans (ih (by omega))
    intro i j₁ j₂
    exact (hzero i j₁.1 j₁.isLt).trans (hzero i j₂.1 j₂.isLt).symm
  let L_big : Finset (Fin k) := Finset.univ.filter fun i ↦
    ∃ h : 0 < len i - 1, ∃ x, e.toEquiv.symm (.inner i ⟨0, h⟩) = .inl x
  let cL : ℕ := G₁.mult G₁.source G₁.sink
  let eL_idx : Fin L_big.card ≃ L_big := L_big.equivFin.symm
  let lenL : Fin (L_big.card + cL) → ℕ := Fin.append (fun a ↦ len (eL_idx a).1) (fun _ ↦ 1)
  have hposL : ∀ a, 1 ≤ lenL a := fun a ↦ by
    dsimp [lenL]
    by_cases ha : a.1 < L_big.card
    · have heq : a = Fin.castAdd cL ⟨a.1, ha⟩ := Fin.ext rfl
      rw [heq, Fin.append_left]; exact hpos _
    · have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq, Fin.append_right]
  have hlenL_l : ∀ a : Fin L_big.card, lenL (Fin.castAdd cL a) = len (eL_idx a).1 := fun a ↦
    Fin.append_left _ _ a
  have hlenL_r : ∀ a : Fin cL, lenL (Fin.natAdd L_big.card a) = 1 := fun a ↦
    Fin.append_right _ _ a
  have hL_inner : ∀ (a : Fin L_big.card) (j : Fin (len (eL_idx a).1 - 1)),
      ∃ x, e.toEquiv.symm (.inner (eL_idx a).1 j) = .inl x := by
    intro a j
    have ha_mem := (Finset.mem_filter.mp (eL_idx a).2).2
    obtain ⟨h0, hx0⟩ := ha_mem
    exact (hpath_side (eL_idx a).1 j ⟨0, h0⟩).mpr hx0
  let fL : V₁ → MelonVert lenL := fun x ↦
    match h : e.toEquiv (.inl x) with
    | .source => .source
    | .sink => .sink
    | .inner i j =>
      have hiL : i ∈ L_big := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h0 : 0 < len i - 1 := by have := j.isLt; omega
        refine ⟨h0, (hpath_side i ⟨0, h0⟩ j).mpr ⟨x, ?_⟩⟩
        rw [← h, Equiv.symm_apply_apply]⟩
      .inner (Fin.castAdd cL (eL_idx.symm ⟨i, hiL⟩))
        ⟨j.1, by rw [hlenL_l, Equiv.apply_symm_apply]; exact j.isLt⟩
  let gL : MelonVert lenL → V₁
    | .source => G₁.source
    | .sink => G₁.sink
    | .inner a j =>
      if ha : a.1 < L_big.card then
        have heq : a = Fin.castAdd cL ⟨a.1, ha⟩ := Fin.ext rfl
        Classical.choose (hL_inner ⟨a.1, ha⟩ ⟨j.1, by rw [← hlenL_l, ← heq]; exact j.isLt⟩)
      else
        False.elim (by
          have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj : j.1 < lenL a - 1 := j.isLt
          have h1 : lenL a = 1 := by rw [heq, hlenL_r]
          omega)
  have hgL_spec : ∀ (a : Fin L_big.card) (j : Fin (lenL (Fin.castAdd cL a) - 1)),
      e.toEquiv (.inl (gL (.inner (Fin.castAdd cL a) j))) =
        .inner (eL_idx a).1 ⟨j.1, by rw [← hlenL_l]; exact j.isLt⟩ := by
    intro a j
    dsimp [gL]
    simp only [a.isLt, ↓reduceDIte]
    have hspec := Classical.choose_spec (hL_inner a ⟨j.1, by rw [← hlenL_l]; exact j.isLt⟩)
    have h1 := congrArg e.toEquiv hspec
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hfL_left : ∀ x : V₁, gL (fL x) = x := by
    intro x
    dsimp [fL]
    split
    · next h => exact Sum.inl.inj (e.toEquiv.injective (hsrc.trans h.symm))
    · next h => exact Sum.inl.inj (e.toEquiv.injective (hsink.trans h.symm))
    · next i j h =>
      apply Sum.inl.inj; apply e.toEquiv.injective
      rw [hgL_spec]
      conv_rhs => rw [h]
      have hinner : ∀ (i₁ i₂ : Fin k) (j₁ : Fin (len i₁ - 1)) (j₂ : Fin (len i₂ - 1)),
          i₁ = i₂ → j₁.1 = j₂.1 →
          (MelonVert.inner i₁ j₁ : MelonVert len) = MelonVert.inner i₂ j₂ := by
        intro i₁ i₂ j₁ j₂ hi hj; subst hi; exact congrArg _ (Fin.ext hj)
      exact hinner _ _ _ _ (by simp only [Equiv.apply_symm_apply]) rfl
  have hcard_cL : (Finset.univ.filter fun a : Fin (L_big.card + cL) ↦ lenL a = 1).card = cL := by
    have hsum : (Finset.univ.filter fun a : Fin (L_big.card + cL) ↦ lenL a = 1).card =
        ∑ a : Fin (L_big.card + cL), if lenL a = 1 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum, Fin.sum_univ_add]
    have hL0 : ∑ a : Fin L_big.card, (if lenL (Fin.castAdd cL a) = 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [hlenL_l]
      obtain ⟨h0, _⟩ := (Finset.mem_filter.mp (eL_idx a).2).2
      have hne : len (eL_idx a).1 ≠ 1 := by omega
      simp [hne]
    have hR : ∑ a : Fin cL, (if lenL (Fin.natAdd L_big.card a) = 1 then 1 else 0) = cL := by
      have hpt : ∀ a : Fin cL, (if lenL (Fin.natAdd L_big.card a) = 1 then 1 else 0) = 1 :=
        fun a ↦ by rw [hlenL_r]; simp
      simp [hpt]
    rw [hL0, hR, Nat.zero_add]
  have hkL : 1 ≤ L_big.card + cL := by
    by_contra h0
    have hLb : L_big.card = 0 := by omega
    have hcL : cL = 0 := by omega
    have hdeg0 : G₁.degree G₁.source = 0 := by
      rw [TwoTermMultiGraph.degree_eq]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hxs : x = G₁.source
      · subst hxs; exact G₁.loopless _
      · by_cases hxt : x = G₁.sink
        · subst hxt; exact hcL
        · cases h : e.toEquiv (.inl x) with
          | source => exact absurd (Sum.inl.inj (e.toEquiv.injective (h.trans hsrc.symm))) hxs
          | sink => exact absurd (Sum.inl.inj (e.toEquiv.injective (h.trans hsink.symm))) hxt
          | inner i j =>
            have hiL : i ∈ L_big := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h0' : 0 < len i - 1 := by have := j.isLt; omega
              refine ⟨h0', (hpath_side i ⟨0, h0'⟩ j).mpr ⟨x, ?_⟩⟩
              rw [← h, Equiv.symm_apply_apply]⟩
            exact absurd (Finset.card_pos.mpr ⟨i, hiL⟩) (by omega)
    omega
  refine ⟨L_big.card + cL, lenL, hkL, hposL, ⟨?_⟩⟩
  refine
    { toEquiv :=
        { toFun := fL
          invFun := gL
          left_inv := hfL_left
          right_inv := fun u ↦ by
            cases u with
            | source =>
              dsimp [fL, gL]
              split
              · rfl
              · next heq => rw [hsrc] at heq; cases heq
              · next heq => rw [hsrc] at heq; cases heq
            | sink =>
              dsimp [fL, gL]
              split
              · next heq => rw [hsink] at heq; cases heq
              · rfl
              · next heq => rw [hsink] at heq; cases heq
            | inner a j =>
              by_cases ha : a.1 < L_big.card
              · obtain ⟨a', rfl⟩ : ∃ a' : Fin L_big.card, a = Fin.castAdd cL a' :=
                  ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
                dsimp [fL]
                split
                · next heq => rw [hgL_spec] at heq; cases heq
                · next heq => rw [hgL_spec] at heq; cases heq
                · next i₁ j₁ heq =>
                  rw [hgL_spec] at heq
                  have hi : i₁ = (eL_idx a').1 := (MelonVert.inner.inj heq).1.symm
                  subst hi
                  have hj : j₁.1 = j.1 := by
                    have := congrArg Fin.val (eq_of_heq (MelonVert.inner.inj heq).2)
                    exact this.symm
                  have hinner : ∀ {i₁ i₂ : Fin (L_big.card + cL)}
                      {j₁ : Fin (lenL i₁ - 1)} {j₂ : Fin (lenL i₂ - 1)},
                      i₁ = i₂ → j₁.1 = j₂.1 →
                      (MelonVert.inner i₁ j₁ : MelonVert lenL) = MelonVert.inner i₂ j₂ := by
                    intro i₁ i₂ j₁ j₂ hi hj; subst hi; exact congrArg _ (Fin.ext hj)
                  refine hinner ?_ hj
                  refine congrArg (Fin.castAdd cL) (eL_idx.injective ?_)
                  rw [Equiv.apply_symm_apply]
              · exfalso
                have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                have hj : j.1 < lenL a - 1 := j.isLt
                have h1 : lenL a = 1 := by rw [heq, hlenL_r]
                omega }
      map_mult := fun x y ↦ ?_
      map_source := by
        change fL G₁.source = .source
        dsimp [fL]
        split
        · rfl
        · next heq => rw [hsrc] at heq; cases heq
        · next heq => rw [hsrc] at heq; cases heq
      map_sink := by
        change fL G₁.sink = .sink
        dsimp [fL]
        split
        · next heq => rw [hsink] at heq; cases heq
        · rfl
        · next heq => rw [hsink] at heq; cases heq }
  change (melonMultiGraph lenL).mult (fL x) (fL y) = G₁.mult x y
  have hm := e.map_mult (.inl x) (.inl y)
  change (melonMultiGraph len).mult (e.toEquiv (.inl x)) (e.toEquiv (.inl y)) =
    G₁.mult x y + if (x = G₁.source ∧ y = G₁.sink) ∨ (x = G₁.sink ∧ y = G₁.source) then
      G₂.mult G₂.source G₂.sink else 0 at hm
  by_cases hst : (x = G₁.source ∧ y = G₁.sink) ∨ (x = G₁.sink ∧ y = G₁.source)
  · rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : fL G₁.source = .source := by
        dsimp [fL]; split
        · rfl
        · next heq => rw [hsrc] at heq; cases heq
        · next heq => rw [hsrc] at heq; cases heq
      have h2 : fL G₁.sink = .sink := by
        dsimp [fL]; split
        · next heq => rw [hsink] at heq; cases heq
        · rfl
        · next heq => rw [hsink] at heq; cases heq
      rw [h1, h2]; exact hcard_cL
    · have h1 : fL G₁.source = .source := by
        dsimp [fL]; split
        · rfl
        · next heq => rw [hsrc] at heq; cases heq
        · next heq => rw [hsrc] at heq; cases heq
      have h2 : fL G₁.sink = .sink := by
        dsimp [fL]; split
        · next heq => rw [hsink] at heq; cases heq
        · rfl
        · next heq => rw [hsink] at heq; cases heq
      rw [h1, h2, G₁.symm]; exact hcard_cL
  · simp only [hst, ↓reduceIte, Nat.add_zero] at hm
    rw [← hm]
    have hinvx := hfL_left x; have hinvy := hfL_left y
    have hmap : ∀ z : V₁,
        (match fL z with
          | .source => .source
          | .sink => .sink
          | .inner a j =>
            if ha : a.1 < L_big.card then
              .inner (eL_idx ⟨a.1, ha⟩).1 ⟨j.1, by
                have heq : a = Fin.castAdd cL ⟨a.1, ha⟩ := Fin.ext rfl
                rw [← hlenL_l, ← heq]; exact j.isLt⟩
            else .source) = e.toEquiv (.inl z) := fun z ↦ by
      have hz := hfL_left z
      cases hfz : fL z with
      | source =>
        rw [hfz] at hz; dsimp [gL] at hz; rw [← hz]; exact hsrc.symm
      | sink =>
        rw [hfz] at hz; dsimp [gL] at hz; rw [← hz]; exact hsink.symm
      | inner a j =>
        by_cases ha : a.1 < L_big.card
        · obtain ⟨a', rfl⟩ : ∃ a' : Fin L_big.card, a = Fin.castAdd cL a' :=
            ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
          simp only [Fin.val_castAdd, a'.isLt, ↓reduceDIte]
          rw [hfz] at hz
          rw [← hz, hgL_spec a' j]
        · exfalso
          have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj : j.1 < lenL a - 1 := j.isLt
          have h1 : lenL a = 1 := by rw [heq, hlenL_r]
          omega
    rw [← hmap x, ← hmap y]
    cases hfx : fL x with
    | source =>
      cases hfy : fL y with
      | source => rfl
      | sink =>
        exfalso
        rw [hfx] at hinvx; rw [hfy] at hinvy
        exact hst (Or.inl ⟨hinvx.symm, hinvy.symm⟩)
      | inner a j =>
        by_cases ha : a.1 < L_big.card
        · obtain ⟨a', rfl⟩ : ∃ a' : Fin L_big.card, a = Fin.castAdd cL a' :=
            ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
          simp only [Fin.val_castAdd, a'.isLt, ↓reduceDIte, melonMultiGraph_mult_source_inner,
            hlenL_l]
        · exfalso
          have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj : j.1 < lenL a - 1 := j.isLt
          have h1 : lenL a = 1 := by rw [heq, hlenL_r]
          omega
    | sink =>
      cases hfy : fL y with
      | source =>
        exfalso
        rw [hfx] at hinvx; rw [hfy] at hinvy
        exact hst (Or.inr ⟨hinvx.symm, hinvy.symm⟩)
      | sink => rfl
      | inner a j =>
        by_cases ha : a.1 < L_big.card
        · obtain ⟨a', rfl⟩ : ∃ a' : Fin L_big.card, a = Fin.castAdd cL a' :=
            ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
          simp only [Fin.val_castAdd, a'.isLt, ↓reduceDIte, melonMultiGraph_mult_sink_inner]
        · exfalso
          have heq : a = Fin.natAdd L_big.card ⟨a.1 - L_big.card, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj : j.1 < lenL a - 1 := j.isLt
          have h1 : lenL a = 1 := by rw [heq, hlenL_r]
          omega
    | inner a₁ j₁ =>
      by_cases ha1 : a₁.1 < L_big.card
      · obtain ⟨a₁', rfl⟩ : ∃ a' : Fin L_big.card, a₁ = Fin.castAdd cL a' :=
          ⟨⟨a₁.1, ha1⟩, Fin.ext rfl⟩
        cases hfy : fL y with
        | source =>
          simp only [Fin.val_castAdd, a₁'.isLt, ↓reduceDIte, melonMultiGraph_mult_inner_source,
            hlenL_l]
        | sink =>
          simp only [Fin.val_castAdd, a₁'.isLt, ↓reduceDIte, melonMultiGraph_mult_inner_sink]
        | inner a₂ j₂ =>
          by_cases ha2 : a₂.1 < L_big.card
          · obtain ⟨a₂', rfl⟩ : ∃ a' : Fin L_big.card, a₂ = Fin.castAdd cL a' :=
              ⟨⟨a₂.1, ha2⟩, Fin.ext rfl⟩
            simp only [Fin.val_castAdd, a₁'.isLt, a₂'.isLt, ↓reduceDIte,
              melonMultiGraph_mult_inner_inner]
            have hinj : (Fin.castAdd cL a₁' = Fin.castAdd cL a₂') ↔
                (eL_idx a₁').1 = (eL_idx a₂').1 := by
              constructor
              · intro h; rw [Fin.castAdd_inj.mp h]
              · intro h
                exact congrArg (Fin.castAdd cL) (eL_idx.injective (Subtype.ext h))
            simp only [hinj]
          · exfalso
            have heq2 : a₂ = Fin.natAdd L_big.card ⟨a₂.1 - L_big.card, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hj2 : j₂.1 < lenL a₂ - 1 := j₂.isLt
            have h1 : lenL a₂ = 1 := by rw [heq2, hlenL_r]
            omega
      · exfalso
        have heq1 : a₁ = Fin.natAdd L_big.card ⟨a₁.1 - L_big.card, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hj1 : j₁.1 < lenL a₁ - 1 := j₁.isLt
        have h1 : lenL a₁ = 1 := by rw [heq1, hlenL_r]
        omega

/-- Every SP-decomposition tree `T` representing a `k`-melon multigraph (`k ≥ 1`) satisfies
`T.altFrom (some true) ≤ 1`. -/
private theorem melon_spTree_altFrom_true (T : SPTree) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ {len : Fin k → ℕ}, (∀ i, 1 ≤ len i) →
      Nonempty (T.toMultiGraph ≃tm melonMultiGraph len) →
      T.altFrom (some true) ≤ 1 := by
  induction T with
  | leaf => intro _ _ _ _ _; simp [SPTree.altFrom_leaf]
  | series l r _ _ =>
    intro k hk len hpos ⟨e⟩
    by_cases hk1 : k = 1
    · subst hk1
      have hfn : len = (fun _ : Fin 1 ↦ len 0) := funext fun i ↦ by rw [Subsingleton.elim i 0]
      rw [hfn] at e
      have h0 := oneMelon_spTree_altFrom_false (.series l r) (hpos 0) ⟨e⟩
      simp only [SPTree.altFrom_series, Nat.zero_add] at h0 ⊢
      omega
    · -- `k ≥ 2`: impossible because `seriesMulti` has a cut-vertex separating `source` from `sink`.
      exfalso
      have hsrc : e.toEquiv (.inl l.toMultiGraph.source) = .source := e.map_source
      have hsink : e.toEquiv (.inr ⟨r.toMultiGraph.sink, r.toMultiGraph.source_ne_sink.symm⟩) =
          .sink := e.map_sink
      have hcut_ne_s : e.toEquiv (.inl l.toMultiGraph.sink) ≠ .source := by
        rw [← hsrc]
        exact fun h ↦ l.toMultiGraph.source_ne_sink (Sum.inl.inj (e.toEquiv.injective h)).symm
      have hcut_ne_t : e.toEquiv (.inl l.toMultiGraph.sink) ≠ .sink := by
        rw [← hsink]
        intro h; have := e.toEquiv.injective h; cases this
      cases hcut : e.toEquiv (.inl l.toMultiGraph.sink) with
      | source => exact absurd hcut hcut_ne_s
      | sink => exact absurd hcut hcut_ne_t
      | inner i₀ p =>
        have hex : ∃ i₁ : Fin k, i₁ ≠ i₀ := by
          by_cases h0 : (⟨0, by omega⟩ : Fin k) = i₀
          · exact ⟨⟨1, by omega⟩, fun h ↦ by
              have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
          · exact ⟨⟨0, by omega⟩, h0⟩
        obtain ⟨i₁, hi₁⟩ := hex
        have hwalk : ∃ w : (melonMultiGraph len).toSimpleGraph.Walk .source .sink,
            .inner i₀ p ∉ w.support := by
          rw [melonMultiGraph_toSimpleGraph_eq]
          have hstep : ∀ (r : ℕ) (hr : r ≤ len i₁),
              ∃ w : (melonGraph len).Walk (pathVert len i₁ r hr) .sink,
                ∀ v ∈ w.support, v = .source ∨ v = .sink ∨ ∃ j, v = .inner i₁ j := by
            intro r
            induction r with
            | zero =>
              intro _
              rw [pathVert_zero]
              exact ⟨SimpleGraph.Walk.nil, fun v hv ↦ by
                rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
                exact Or.inr (Or.inl hv)⟩
            | succ r ih =>
              intro hr
              obtain ⟨w, hw⟩ := ih (by omega)
              have hadj : (melonGraph len).Adj (pathVert len i₁ (r + 1) hr)
                  (pathVert len i₁ r (by omega)) :=
                (melonGraph_adj_pathVert len i₁ r (by omega)).symm
              refine ⟨SimpleGraph.Walk.cons hadj w, fun v hv ↦ ?_⟩
              rcases List.mem_cons.mp hv with rfl | hv'
              · by_cases hL : r + 1 = len i₁
                · left
                  have heq : pathVert len i₁ (r + 1) hr = pathVert len i₁ (len i₁) le_rfl := by
                    congr 1
                  rw [heq, pathVert_last len i₁ (hpos i₁)]
                · right; right; exact ⟨⟨r, by omega⟩, pathVert_inner len i₁ (by omega) (by omega)⟩
              · exact hw v hv'
          obtain ⟨w, hw⟩ := hstep (len i₁) le_rfl
          refine ⟨w.copy (pathVert_last len i₁ (hpos i₁)) rfl, fun hmem ↦ ?_⟩
          rw [SimpleGraph.Walk.support_copy] at hmem
          rcases hw _ hmem with h | h | ⟨j, h⟩
          · cases h
          · cases h
          · exact hi₁ (MelonVert.inner.inj h).1.symm
        obtain ⟨w, hw⟩ := hwalk
        let w' := w.map e.toSimpleGraphIso.symm.toHom
        have hmem := seriesMulti_walk_mem_cut l.toMultiGraph r.toMultiGraph w'
          ⟨l.toMultiGraph.source, e.symm.map_source⟩
          ⟨⟨r.toMultiGraph.sink, r.toMultiGraph.source_ne_sink.symm⟩, e.symm.map_sink⟩
        have hmem' : (Sum.inl l.toMultiGraph.sink : (l.series r).Vert) ∈
            (w.map e.toSimpleGraphIso.symm.toHom).support := hmem
        rw [SimpleGraph.Walk.support_map] at hmem'
        obtain ⟨v, hv_supp, hveq⟩ := List.mem_map.mp hmem'
        have hv : v = .inner i₀ p :=
          (e.toEquiv.apply_symm_apply v).symm.trans ((congrArg e.toEquiv hveq).trans hcut)
        exact hw (hv ▸ hv_supp)
  | parallel l r ihl ihr =>
    intro k hk len hpos ⟨e⟩
    obtain ⟨k₁, len₁, hk₁, hpos₁, heL⟩ :=
      parallelMulti_left_is_melon l.toMultiGraph r.toMultiGraph l.source_degree_pos hpos e
    obtain ⟨k₂, len₂, hk₂, hpos₂, heR⟩ :=
      parallelMulti_left_is_melon r.toMultiGraph l.toMultiGraph r.source_degree_pos hpos
        ((parallelMulti_swap_iso r.toMultiGraph l.toMultiGraph).trans e)
    simp only [SPTree.altFrom_parallel, Nat.zero_add]
    exact max_le (ihl hk₁ hpos₁ heL) (ihr hk₂ hpos₂ heR)

/-- **Lemma `lem:alt` (Forward direction — universal over all SP-decompositions)**: for *every*
SP-decomposition tree `T` representing a `k`-melon multigraph (`k ≥ 1`), `T.alt ≤ 1` (and
`T.alt = 0` when `k = 1`). -/
theorem melon_spTree_alt_le_one {k : ℕ} (hk : 1 ≤ k) {len : Fin k → ℕ}
    (hpos : ∀ i, 1 ≤ len i) (T : SPTree)
    (e : T.toMultiGraph ≃tm melonMultiGraph len) :
    T.alt ≤ 1 ∧ (k = 1 → T.alt = 0) := by
  refine ⟨(T.alt_le_altFrom (some true)).trans (melon_spTree_altFrom_true T hk hpos ⟨e⟩),
    fun hk1 ↦ ?_⟩
  subst hk1
  have hfn : len = (fun _ : Fin 1 ↦ len 0) := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [hfn] at e
  exact Nat.eq_zero_of_le_zero
    ((T.alt_le_altFrom (some false)).trans_eq (oneMelon_spTree_altFrom_false T (hpos 0) ⟨e⟩))

end

end Papers.arxiv_2504_04897
