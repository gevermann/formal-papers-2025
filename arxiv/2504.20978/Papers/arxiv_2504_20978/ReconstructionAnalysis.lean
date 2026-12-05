module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Howard W.
   Levinson, "Coloring graphs as complete graph invariants", arXiv:2504.20978,
   https://arxiv.org/abs/2504.20978, DOI: https://doi.org/10.1016/j.disc.2026.115245. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20978.ReconstructionIso

/-!
# Algorithm 1 Analysis on Recoloring Graphs

This module analyzes Algorithm 1 on any `G.recoloringGraph (Fin k)` via `freeColors`,
establishing `isCliqueNeighborhood_recoloringGraph`, `neighborCliqueEquivFreeColors`,
`cliqueColorEquiv`, `inducedSquareCount_eq_card`, `reconstructedGraphAt_recoloringGraph_adj`,
`validColorSelection_const_color`, and `alg1FComp_le_card_freeColors`.

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 2: Algorithm 1 on `G.recoloringGraph (Fin k)` -/

section RecoloringGraphAlg1

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The finite set of colors available to recolor vertex `v` in a proper `k`-coloring `α`. -/
noncomputable def freeColors (G : SimpleGraph V) (k : ℕ) (α : G.Coloring (Fin k))
    (v : V) : Finset (Fin k) :=
  (Set.toFinite {c : Fin k | c ≠ α v ∧ ∀ u, G.Adj u v → α u ≠ c}).toFinset

theorem freeColors_def (G : SimpleGraph V) (k : ℕ) (α : G.Coloring (Fin k)) (v : V) :
    freeColors G k α v =
      (Set.toFinite {c : Fin k | c ≠ α v ∧ ∀ u, G.Adj u v → α u ≠ c}).toFinset := by
  rfl

@[simp]
theorem mem_freeColors {G : SimpleGraph V} {k : ℕ} {α : G.Coloring (Fin k)} {v : V} {c : Fin k} :
    c ∈ freeColors G k α v ↔ c ≠ α v ∧ ∀ u, G.Adj u v → α u ≠ c := by
  rw [freeColors_def, Set.Finite.mem_toFinset]
  rfl

/-- The unique vertex of `G` at which a neighbor `β` of `α` in `G.recoloringGraph (Fin k)`
differs in color from `α`. -/
noncomputable def diffVertex {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) : V :=
  (recoloringGraph_adj_iff_existsUnique.mp hβ).choose

theorem diffVertex_def {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) :
    diffVertex hβ = (recoloringGraph_adj_iff_existsUnique.mp hβ).choose := by
  rfl

private lemma diffVertex_ne {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) :
    α (diffVertex hβ) ≠ β (diffVertex hβ) :=
  (recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.1

private lemma diffVertex_unique {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) {w : V} (hw : w ≠ diffVertex hβ) :
    β w = α w := by
  by_contra hne
  exact hw ((recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.2 w (Ne.symm hne))

private lemma diffVertex_eq_of_ne {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) {v : V} (hv : α v ≠ β v) :
    diffVertex hβ = v :=
  ((recoloringGraph_adj_iff_existsUnique.mp hβ).choose_spec.2 v hv).symm

private lemma color_mem_freeColors_of_neighbor {α β : G.Coloring (Fin k)}
    (hβ : β ∈ (G.recoloringGraph (Fin k)).neighborSet α) :
    β (diffVertex hβ) ∈ freeColors G k α (diffVertex hβ) := by
  refine mem_freeColors.mpr ⟨(diffVertex_ne hβ).symm, fun u hu ↦ ?_⟩
  rw [← diffVertex_unique hβ (G.ne_of_adj hu)]
  exact β.valid hu

/-- Recoloring `v` with a free color `c ∈ freeColors G k α v` yields a neighbor of `α` in
`G.recoloringGraph (Fin k)`. -/
theorem recolorVertex_mem_neighborSet {α : G.Coloring (Fin k)} {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v) :
    α.recolorVertex v c (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm) ∈
      (G.recoloringGraph (Fin k)).neighborSet α := by
  refine Coloring.recolorVertex_adj_of_ne α v _ (mem_freeColors.mp hc).1

private lemma diffVertex_recolorVertex {α : G.Coloring (Fin k)} {v : V} {c : Fin k}
    (hc : c ∈ freeColors G k α v) :
    diffVertex (recolorVertex_mem_neighborSet hc) = v := by
  refine diffVertex_eq_of_ne (recolorVertex_mem_neighborSet hc) ?_
  simpa only [Coloring.recolorVertex_self] using (mem_freeColors.mp hc).1.symm

private lemma neighbor_induce_adj_iff {α : G.Coloring (Fin k)}
    (x₁ x₂ : (G.recoloringGraph (Fin k)).neighborSet α) :
    ((G.recoloringGraph (Fin k)).induce _).Adj x₁ x₂ ↔
      x₁ ≠ x₂ ∧ diffVertex x₁.2 = diffVertex x₂.2 := by
  constructor
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    by_contra hne
    obtain ⟨w, _, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj
    have h1 : x₁.1 (diffVertex x₁.2) ≠ x₂.1 (diffVertex x₁.2) := by
      rw [diffVertex_unique x₂.2 hne]
      exact (diffVertex_ne x₁.2).symm
    have h2 : x₁.1 (diffVertex x₂.2) ≠ x₂.1 (diffVertex x₂.2) := by
      rw [diffVertex_unique x₁.2 (Ne.symm hne)]
      exact diffVertex_ne x₂.2
    exact hne ((huniq (diffVertex x₁.2) h1).trans (huniq (diffVertex x₂.2) h2).symm)
  · rintro ⟨hne, heq⟩
    change (G.recoloringGraph (Fin k)).Adj x₁.1 x₂.1
    refine recoloringGraph_adj_of_ne (diffVertex x₁.2) ?_ fun w hw ↦ ?_
    · intro hval
      apply hne
      refine Subtype.ext (DFunLike.ext x₁.1 x₂.1 fun u ↦ ?_)
      by_cases hu : u = diffVertex x₁.2
      · exact hu ▸ hval
      · rw [diffVertex_unique x₁.2 hu, diffVertex_unique x₂.2 (heq ▸ hu)]
    · rw [diffVertex_unique x₁.2 hw, diffVertex_unique x₂.2 (heq ▸ hw)]

private lemma neighbor_induce_reachable_iff {α : G.Coloring (Fin k)}
    (x₁ x₂ : (G.recoloringGraph (Fin k)).neighborSet α) :
    ((G.recoloringGraph (Fin k)).induce _).Reachable x₁ x₂ ↔
      diffVertex x₁.2 = diffVertex x₂.2 := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact ((neighbor_induce_adj_iff _ _).mp hadj).2.trans ih
  · intro heq
    by_cases h : x₁ = x₂
    · rw [h]
    · exact ((neighbor_induce_adj_iff x₁ x₂).mpr ⟨h, heq⟩).reachable

theorem isCliqueNeighborhood_recoloringGraph (α : G.Coloring (Fin k)) :
    isCliqueNeighborhood (G.recoloringGraph (Fin k)) α := by
  rw [isCliqueNeighborhood_iff]
  intro i x₁ hx₁ x₂ hx₂ hne
  have hreach : ((G.recoloringGraph (Fin k)).induce _).Reachable x₁ x₂ :=
    i.reachable_of_mem_supp hx₁ hx₂
  exact (neighbor_induce_adj_iff x₁ x₂).mpr ⟨hne, (neighbor_induce_reachable_iff x₁ x₂).mp hreach⟩

theorem step1Set_recoloringGraph (G : SimpleGraph V) (k : ℕ) :
    step1Set (G.recoloringGraph (Fin k)) = Set.univ := by
  ext α
  simp only [mem_step1Set, Set.mem_univ, iff_true]
  exact isCliqueNeighborhood_recoloringGraph α

/-- Equivalence between neighborhood cliques around `α` in `G.recoloringGraph (Fin k)` and
vertices of `G` having at least one free color at `α`. -/
noncomputable def neighborCliqueEquivFreeColors (G : SimpleGraph V) (k : ℕ)
    (α : G.Coloring (Fin k)) :
    NeighborClique (G.recoloringGraph (Fin k)) α ≃
      {v : V // (freeColors G k α v).Nonempty} where
  toFun := ConnectedComponent.lift
    (fun x ↦ ⟨diffVertex x.2, ⟨x.1 (diffVertex x.2), color_mem_freeColors_of_neighbor x.2⟩⟩)
    fun _ _ p _ ↦ Subtype.ext ((neighbor_induce_reachable_iff _ _).mp p.reachable)
  invFun v := ((G.recoloringGraph (Fin k)).induce _).connectedComponentMk
    ⟨α.recolorVertex v.1 v.2.choose
       (fun u huv ↦ (mem_freeColors.mp v.2.choose_spec).2 u huv.symm),
     recolorVertex_mem_neighborSet v.2.choose_spec⟩
  left_inv i := i.ind fun x ↦ by
    apply ConnectedComponent.sound
    rw [neighbor_induce_reachable_iff, diffVertex_recolorVertex]
    · rfl
    · exact Exists.choose_spec _
  right_inv v := by
    ext
    simp only [ConnectedComponent.lift_mk]
    exact diffVertex_recolorVertex v.2.choose_spec

@[simp]
theorem neighborCliqueEquivFreeColors_mk (α : G.Coloring (Fin k))
    (x : (G.recoloringGraph (Fin k)).neighborSet α) :
    (neighborCliqueEquivFreeColors G k α
      (((G.recoloringGraph (Fin k)).induce _).connectedComponentMk x)).1 = diffVertex x.2 := by
  rfl

theorem mem_neighborClique_iff_diffVertex {α : G.Coloring (Fin k)}
    {i : NeighborClique (G.recoloringGraph (Fin k)) α}
    {x : (G.recoloringGraph (Fin k)).neighborSet α} :
    x ∈ i ↔ diffVertex x.2 = (neighborCliqueEquivFreeColors G k α i).1 := by
  refine i.ind (fun y ↦ ?_)
  change ((G.recoloringGraph (Fin k)).induce _).connectedComponentMk x =
      ((G.recoloringGraph (Fin k)).induce _).connectedComponentMk y ↔ _
  rw [ConnectedComponent.eq, neighbor_induce_reachable_iff]
  rfl

theorem recolorVertex_mem_neighborClique {α : G.Coloring (Fin k)}
    {i : NeighborClique (G.recoloringGraph (Fin k)) α} {c : Fin k}
    (hc : c ∈ freeColors G k α (neighborCliqueEquivFreeColors G k α i).1) :
    ⟨α.recolorVertex (neighborCliqueEquivFreeColors G k α i).1 c
      (fun u huv ↦ (mem_freeColors.mp hc).2 u huv.symm),
     recolorVertex_mem_neighborSet hc⟩ ∈ i := by
  rw [mem_neighborClique_iff_diffVertex, diffVertex_recolorVertex hc]

/-- Bijection between the neighbors of `α` in clique `i` and the free colors of the corresponding
base-graph vertex. -/
noncomputable def cliqueColorEquiv (G : SimpleGraph V) (k : ℕ) (α : G.Coloring (Fin k))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    ↥i ≃ freeColors G k α (neighborCliqueEquivFreeColors G k α i).1 where
  toFun x :=
    ⟨x.1.1 (neighborCliqueEquivFreeColors G k α i).1, by
      have hx := mem_neighborClique_iff_diffVertex.mp x.2
      rw [← hx]
      exact color_mem_freeColors_of_neighbor x.1.2⟩
  invFun c :=
    ⟨⟨α.recolorVertex (neighborCliqueEquivFreeColors G k α i).1 c.1
      (fun u huv ↦ (mem_freeColors.mp c.2).2 u huv.symm),
      recolorVertex_mem_neighborSet c.2⟩,
     recolorVertex_mem_neighborClique c.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine DFunLike.ext _ _ fun w ↦ ?_
    have hx := mem_neighborClique_iff_diffVertex.mp x.2
    by_cases hw : w = (neighborCliqueEquivFreeColors G k α i).1
    · subst hw; simp [Coloring.recolorVertex_self]
    · rw [Coloring.recolorVertex_of_ne _ _ _ _ hw]
      exact (diffVertex_unique x.1.2 (hx ▸ hw)).symm
  right_inv c := by
    apply Subtype.ext
    simp [Coloring.recolorVertex_self]

@[simp]
theorem cliqueColorEquiv_apply_val (α : G.Coloring (Fin k))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) (x : ↥i) :
    (cliqueColorEquiv G k α i x).1 = x.1.1 (neighborCliqueEquivFreeColors G k α i).1 := by
  rfl

@[simp]
theorem cliqueColorEquiv_symm_apply_self (α : G.Coloring (Fin k))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α)
    (c : freeColors G k α (neighborCliqueEquivFreeColors G k α i).1) :
    ((cliqueColorEquiv G k α i).symm c).1.1 (neighborCliqueEquivFreeColors G k α i).1 = c.1 := by
  simp [cliqueColorEquiv, Coloring.recolorVertex_self]

theorem cliqueColorEquiv_symm_apply_of_ne (α : G.Coloring (Fin k))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α)
    (c : freeColors G k α (neighborCliqueEquivFreeColors G k α i).1) {w : V}
    (hw : w ≠ (neighborCliqueEquivFreeColors G k α i).1) :
    ((cliqueColorEquiv G k α i).symm c).1.1 w = α w := by
  dsimp [cliqueColorEquiv]
  exact Coloring.recolorVertex_of_ne _ _ _ _ hw

theorem card_neighborClique_eq_card_freeColors (α : G.Coloring (Fin k))
    (i : NeighborClique (G.recoloringGraph (Fin k)) α) :
    Nat.card ↥i = (freeColors G k α (neighborCliqueEquivFreeColors G k α i).1).card := by
  rw [Nat.card_congr (cliqueColorEquiv G k α i), Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma spanningSquare_unique_eval {α : G.Coloring (Fin k)}
    {i j : NeighborClique (G.recoloringGraph (Fin k)) α} (hij : i ≠ j)
    {x₁ : ↥i} {x₂ : ↥j} {x : G.Coloring (Fin k)}
    (hx : IsSpanningSquare (G.recoloringGraph (Fin k)) α x₁.1.1 x₂.1.1 x) :
    let u := (neighborCliqueEquivFreeColors G k α i).1
    let v := (neighborCliqueEquivFreeColors G k α j).1
    (∀ w, w ≠ u → w ≠ v → x w = α w) ∧ x u = x₁.1.1 u ∧ x v = x₂.1.1 v := by
  intro u v
  have huv : u ≠ v := fun heq ↦ hij ((neighborCliqueEquivFreeColors G k α).injective
    (Subtype.ext heq))
  have hx₁ := mem_neighborClique_iff_diffVertex.mp x₁.2
  have hx₂ := mem_neighborClique_iff_diffVertex.mp x₂.2
  rcases isSpanningSquare_iff.mp hx with ⟨hxne, hnadj, hadj₁, hadj₂⟩
  obtain ⟨w₁, hw₁_ne, hw₁_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₁
  obtain ⟨w₂, hw₂_ne, hw₂_uniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj₂
  have hnot₁ : ∀ w, w ≠ u → w ≠ v → x w = x₁.1.1 w := by
    intro w hwu hwv
    by_contra hne
    have hw₁_eq : w₁ = w := (hw₁_uniq w (Ne.symm hne)).symm
    have h₁ : x₁.1.1 w = α w := diffVertex_unique x₁.1.2 (hx₁ ▸ hwu)
    have h₂ : x₂.1.1 w = α w := diffVertex_unique x₂.1.2 (hx₂ ▸ hwv)
    have hne₂ : x₂.1.1 w ≠ x w := by rw [h₂, ← h₁]; exact Ne.symm hne
    have hw₂_eq : w₂ = w := (hw₂_uniq w hne₂).symm
    have hxu : x u = x₂.1.1 u := by
      by_contra hbad
      exact hwu (hw₂_eq ▸ hw₂_uniq u (Ne.symm hbad)).symm
    have hxu' : x u = x₁.1.1 u := by
      by_contra hbad
      exact hwu (hw₁_eq ▸ hw₁_uniq u (Ne.symm hbad)).symm
    have hx₂u : x₂.1.1 u = α u := diffVertex_unique x₂.1.2 (hx₂ ▸ huv)
    have hx₁u : x₁.1.1 u ≠ α u := by
      have hx₁' : diffVertex x₁.1.2 = u := hx₁
      rw [← hx₁']
      exact (diffVertex_ne x₁.1.2).symm
    exact hx₁u (hxu'.symm.trans (hxu.trans hx₂u))
  have hoff : ∀ w, w ≠ u → w ≠ v → x w = α w := by
    intro w hwu hwv
    exact (hnot₁ w hwu hwv).trans (diffVertex_unique x₁.1.2 (hx₁ ▸ hwu))
  have hxu_ne : x u ≠ α u := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne v (fun hbad ↦ hxne ?_) fun w hw ↦ ?_
    · refine DFunLike.ext x α fun y ↦ ?_
      by_cases hyu : y = u
      · exact hyu ▸ heq
      · by_cases hyv : y = v
        · exact (hyv ▸ hbad).symm
        · exact hoff y hyu hyv
    · by_cases hwu : w = u
      · exact (hwu ▸ heq).symm
      · exact (hoff w hwu hw).symm
  have hxv_ne : x v ≠ α v := by
    intro heq
    apply hnadj
    refine recoloringGraph_adj_of_ne u (fun hbad ↦ hxne ?_) fun w hw ↦ ?_
    · refine DFunLike.ext x α fun y ↦ ?_
      by_cases hyu : y = u
      · exact (hyu ▸ hbad).symm
      · by_cases hyv : y = v
        · exact hyv ▸ heq
        · exact hoff y hyu hyv
    · by_cases hwv : w = v
      · exact (hwv ▸ heq).symm
      · exact (hoff w hw hwv).symm
  have hxu : x u = x₁.1.1 u := by
    by_contra hne
    have hw₁_eq : w₁ = u := (hw₁_uniq u (Ne.symm hne)).symm
    have hxv₁ : x v = x₁.1.1 v := by
      by_contra hbad
      exact huv.symm (hw₁_eq ▸ hw₁_uniq v (Ne.symm hbad))
    exact hxv_ne (hxv₁.trans (diffVertex_unique x₁.1.2 (hx₁ ▸ huv.symm)))
  have hxv : x v = x₂.1.1 v := by
    by_contra hne
    have hw₂_eq : w₂ = v := (hw₂_uniq v (Ne.symm hne)).symm
    have hxu₂ : x u = x₂.1.1 u := by
      by_contra hbad
      exact huv (hw₂_eq ▸ hw₂_uniq u (Ne.symm hbad))
    exact hxu_ne (hxu₂.trans (diffVertex_unique x₂.1.2 (hx₂ ▸ huv)))
  exact ⟨hoff, hxu, hxv⟩

private noncomputable def twoVertexRecolor {α : G.Coloring (Fin k)}
    {u v : V} {c₁ c₂ : Fin k}
    (hc₁ : c₁ ∈ freeColors G k α u) (hc₂ : c₂ ∈ freeColors G k α v)
    (hprop : ¬ G.Adj u v ∨ c₁ ≠ c₂) : G.Coloring (Fin k) := by
  classical
  refine Coloring.mk (fun w ↦ if w = u then c₁ else if w = v then c₂ else α w) ?_
  intro y z hyz
  have hc₁' := mem_freeColors.mp hc₁
  have hc₂' := mem_freeColors.mp hc₂
  by_cases hyu : y = u
  · rw [hyu] at hyz ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    by_cases hzu : z = u
    · exact (G.irrefl (hzu ▸ hyz)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hzu h).elim]
      by_cases hzv : z = v
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hzv).elim]
        exact hprop.resolve_left fun h ↦ h (hzv ▸ hyz)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hzv h).elim]
        exact (hc₁'.2 z hyz.symm).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hyu h).elim]
    by_cases hyv : y = v
    · rw [hyv] at hyz ⊢
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      by_cases hzu : z = u
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hzu).elim]
        exact (hprop.resolve_left fun h ↦ h (hzu ▸ hyz.symm)).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ (hzu h).elim]
        by_cases hzv : z = v
        · exact (G.irrefl (hzv ▸ hyz)).elim
        · rw [ite_eq_right_iff.mpr fun h ↦ (hzv h).elim]
          exact (hc₂'.2 z hyz.symm).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ (hyv h).elim]
      by_cases hzu : z = u
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hzu).elim]
        exact hc₁'.2 y (hzu ▸ hyz)
      · rw [ite_eq_right_iff.mpr fun h ↦ (hzu h).elim]
        by_cases hzv : z = v
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hzv).elim]
          exact hc₂'.2 y (hzv ▸ hyz)
        · rw [ite_eq_right_iff.mpr fun h ↦ (hzv h).elim]
          exact α.valid hyz

private lemma twoVertexRecolor_left {α : G.Coloring (Fin k)}
    {u v : V} {c₁ c₂ : Fin k}
    (hc₁ : c₁ ∈ freeColors G k α u) (hc₂ : c₂ ∈ freeColors G k α v)
    (hprop : ¬ G.Adj u v ∨ c₁ ≠ c₂) :
    twoVertexRecolor hc₁ hc₂ hprop u = c₁ := by
  classical
  dsimp [twoVertexRecolor, Coloring.mk]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma twoVertexRecolor_right {α : G.Coloring (Fin k)}
    {u v : V} (huv : u ≠ v) {c₁ c₂ : Fin k}
    (hc₁ : c₁ ∈ freeColors G k α u) (hc₂ : c₂ ∈ freeColors G k α v)
    (hprop : ¬ G.Adj u v ∨ c₁ ≠ c₂) :
    twoVertexRecolor hc₁ hc₂ hprop v = c₂ := by
  classical
  dsimp [twoVertexRecolor, Coloring.mk]
  rw [ite_eq_right_iff.mpr fun h ↦ (huv h.symm).elim]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

private lemma twoVertexRecolor_of_ne {α : G.Coloring (Fin k)}
    {u v : V} {c₁ c₂ : Fin k}
    (hc₁ : c₁ ∈ freeColors G k α u) (hc₂ : c₂ ∈ freeColors G k α v)
    (hprop : ¬ G.Adj u v ∨ c₁ ≠ c₂) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    twoVertexRecolor hc₁ hc₂ hprop w = α w := by
  classical
  dsimp [twoVertexRecolor, Coloring.mk]
  rw [ite_eq_right_iff.mpr fun h ↦ (hwu h).elim]
  exact ite_eq_right_iff.mpr fun h ↦ (hwv h).elim

private lemma twoVertexRecolor_isSpanningSquare {α : G.Coloring (Fin k)}
    {i j : NeighborClique (G.recoloringGraph (Fin k)) α} (hij : i ≠ j)
    {x₁ : ↥i} {x₂ : ↥j}
    (hprop : ¬ G.Adj (neighborCliqueEquivFreeColors G k α i).1
                     (neighborCliqueEquivFreeColors G k α j).1 ∨
             (cliqueColorEquiv G k α i x₁).1 ≠ (cliqueColorEquiv G k α j x₂).1) :
    IsSpanningSquare (G.recoloringGraph (Fin k)) α x₁.1.1 x₂.1.1
      (twoVertexRecolor (cliqueColorEquiv G k α i x₁).2
        (cliqueColorEquiv G k α j x₂).2 hprop) := by
  let u := (neighborCliqueEquivFreeColors G k α i).1
  let v := (neighborCliqueEquivFreeColors G k α j).1
  have huv : u ≠ v := fun heq ↦ hij ((neighborCliqueEquivFreeColors G k α).injective
    (Subtype.ext heq))
  have hx₁ : diffVertex x₁.1.2 = u := mem_neighborClique_iff_diffVertex.mp x₁.2
  have hx₂ : diffVertex x₂.1.2 = v := mem_neighborClique_iff_diffVertex.mp x₂.2
  have hc₁ : x₁.1.1 u ≠ α u := (mem_freeColors.mp (cliqueColorEquiv G k α i x₁).2).1
  have hc₂ : x₂.1.1 v ≠ α v := (mem_freeColors.mp (cliqueColorEquiv G k α j x₂).2).1
  refine isSpanningSquare_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hval := DFunLike.congr_fun heq u
    rw [twoVertexRecolor_left] at hval
    exact hc₁ hval
  · rintro ⟨_, w, hw⟩
    by_cases hwu : w = u
    · subst hwu
      have hval := hw v huv.symm
      rw [twoVertexRecolor_right huv] at hval
      exact hc₂ hval.symm
    · have hval := hw u (Ne.symm hwu)
      rw [twoVertexRecolor_left] at hval
      exact hc₁ hval.symm
  · refine recoloringGraph_adj_of_ne v ?_ fun w hw ↦ ?_
    · rw [twoVertexRecolor_right huv, cliqueColorEquiv_apply_val]
      exact ne_of_eq_of_ne (diffVertex_unique x₁.1.2 (hx₁ ▸ huv.symm)) hc₂.symm
    · by_cases hwu : w = u
      · rw [hwu, twoVertexRecolor_left, cliqueColorEquiv_apply_val]
      · rw [twoVertexRecolor_of_ne _ _ _ hwu hw]
        exact diffVertex_unique x₁.1.2 (hx₁ ▸ hwu)
  · refine recoloringGraph_adj_of_ne u ?_ fun w hw ↦ ?_
    · rw [twoVertexRecolor_left, cliqueColorEquiv_apply_val]
      exact ne_of_eq_of_ne (diffVertex_unique x₂.1.2 (hx₂ ▸ huv)) hc₁.symm
    · by_cases hwv : w = v
      · rw [hwv, twoVertexRecolor_right huv, cliqueColorEquiv_apply_val]
      · rw [twoVertexRecolor_of_ne _ _ _ hw hwv]
        exact diffVertex_unique x₂.1.2 (hx₂ ▸ hwv)

theorem exists_isSpanningSquare_iff {α : G.Coloring (Fin k)}
    {i j : NeighborClique (G.recoloringGraph (Fin k)) α} (hij : i ≠ j)
    (x₁ : ↥i) (x₂ : ↥j) :
    (∃ x : G.Coloring (Fin k), IsSpanningSquare (G.recoloringGraph (Fin k)) α x₁.1.1 x₂.1.1 x) ↔
      (¬ G.Adj (neighborCliqueEquivFreeColors G k α i).1
               (neighborCliqueEquivFreeColors G k α j).1 ∨
       (cliqueColorEquiv G k α i x₁).1 ≠ (cliqueColorEquiv G k α j x₂).1) := by
  let u := (neighborCliqueEquivFreeColors G k α i).1
  let v := (neighborCliqueEquivFreeColors G k α j).1
  constructor
  · rintro ⟨x, hx⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨_, hxu, hxv⟩ := spanningSquare_unique_eval hij hx
    have hval : x u = x v := hxu.trans (hnot.2.trans hxv.symm)
    exact x.valid hnot.1 hval
  · intro hprop
    exact ⟨twoVertexRecolor (cliqueColorEquiv G k α i x₁).2
      (cliqueColorEquiv G k α j x₂).2 hprop, twoVertexRecolor_isSpanningSquare hij hprop⟩

theorem inducedSquareCount_eq_card {α : G.Coloring (Fin k)}
    {i j : NeighborClique (G.recoloringGraph (Fin k)) α} (hij : i ≠ j) :
    inducedSquareCount (G.recoloringGraph (Fin k)) α i j =
      Nat.card {p : freeColors G k α (neighborCliqueEquivFreeColors G k α i).1 ×
                    freeColors G k α (neighborCliqueEquivFreeColors G k α j).1 //
        ¬ G.Adj (neighborCliqueEquivFreeColors G k α i).1
                (neighborCliqueEquivFreeColors G k α j).1 ∨ p.1.1 ≠ p.2.1} := by
  classical
  let u := (neighborCliqueEquivFreeColors G k α i).1
  let v := (neighborCliqueEquivFreeColors G k α j).1
  have huv : u ≠ v := fun heq ↦ hij ((neighborCliqueEquivFreeColors G k α).injective
    (Subtype.ext heq))
  rw [inducedSquareCount_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨((x₁, x₂), x), hx⟩ ↦
        ⟨(cliqueColorEquiv G k α i x₁, cliqueColorEquiv G k α j x₂),
          (exists_isSpanningSquare_iff hij x₁ x₂).mp ⟨x, hx⟩⟩
      invFun := fun ⟨(c₁, c₂), hp⟩ ↦
        ⟨(((cliqueColorEquiv G k α i).symm c₁, (cliqueColorEquiv G k α j).symm c₂),
          twoVertexRecolor
            (cliqueColorEquiv G k α i ((cliqueColorEquiv G k α i).symm c₁)).2
            (cliqueColorEquiv G k α j ((cliqueColorEquiv G k α j).symm c₂)).2
            (by simpa using hp)),
         twoVertexRecolor_isSpanningSquare hij (by simpa using hp)⟩
      left_inv := fun ⟨((x₁, x₂), x), hx⟩ ↦ by
        apply Subtype.ext
        have hspec := spanningSquare_unique_eval hij hx
        have hx₁ : (cliqueColorEquiv G k α i).symm (cliqueColorEquiv G k α i x₁) = x₁ :=
          (cliqueColorEquiv G k α i).symm_apply_apply x₁
        have hx₂ : (cliqueColorEquiv G k α j).symm (cliqueColorEquiv G k α j x₂) = x₂ :=
          (cliqueColorEquiv G k α j).symm_apply_apply x₂
        refine Prod.ext (Prod.ext hx₁ hx₂) ?_
        refine DFunLike.ext _ _ fun w ↦ ?_
        by_cases hwu : w = u
        · rw [hwu, twoVertexRecolor_left, Equiv.apply_symm_apply, cliqueColorEquiv_apply_val]
          exact hspec.2.1.symm
        · by_cases hwv : w = v
          · rw [hwv, twoVertexRecolor_right huv, Equiv.apply_symm_apply,
              cliqueColorEquiv_apply_val]
            exact hspec.2.2.symm
          · rw [twoVertexRecolor_of_ne _ _ _ hwu hwv]
            exact (hspec.1 w hwu hwv).symm
      right_inv := fun ⟨(c₁, c₂), hp⟩ ↦ by
        apply Subtype.ext
        exact Prod.ext ((cliqueColorEquiv G k α i).apply_symm_apply c₁)
          ((cliqueColorEquiv G k α j).apply_symm_apply c₂) }

theorem inducedSquareCount_lt_iff {α : G.Coloring (Fin k)}
    {i j : NeighborClique (G.recoloringGraph (Fin k)) α} (hij : i ≠ j) :
    inducedSquareCount (G.recoloringGraph (Fin k)) α i j < Nat.card ↥i * Nat.card ↥j ↔
      G.Adj (neighborCliqueEquivFreeColors G k α i).1
            (neighborCliqueEquivFreeColors G k α j).1 ∧
        (freeColors G k α (neighborCliqueEquivFreeColors G k α i).1 ∩
         freeColors G k α (neighborCliqueEquivFreeColors G k α j).1).Nonempty := by
  classical
  let u := (neighborCliqueEquivFreeColors G k α i).1
  let v := (neighborCliqueEquivFreeColors G k α j).1
  rw [inducedSquareCount_eq_card hij, card_neighborClique_eq_card_freeColors,
    card_neighborClique_eq_card_freeColors, ← Fintype.card_coe (freeColors G k α u),
    ← Fintype.card_coe (freeColors G k α v), ← Fintype.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  have hlt : (Finset.univ.filter fun p : freeColors G k α u × freeColors G k α v ↦
      ¬ G.Adj u v ∨ p.1.1 ≠ p.2.1).card <
      Fintype.card (freeColors G k α u × freeColors G k α v) ↔
      ∃ p : freeColors G k α u × freeColors G k α v, ¬ (¬ G.Adj u v ∨ p.1.1 ≠ p.2.1) := by
    constructor
    · intro h
      by_contra hnone
      push Not at hnone
      have heq : (Finset.univ.filter fun p : freeColors G k α u × freeColors G k α v ↦
          ¬ G.Adj u v ∨ p.1.1 ≠ p.2.1) = Finset.univ := by
        ext p
        simp [hnone p]
      rw [heq, Finset.card_univ] at h
      exact (lt_irrefl _ h)
    · rintro ⟨p, hp⟩
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
      intro heq
      have hmem : p ∈ Finset.univ.filter
          fun q : freeColors G k α u × freeColors G k α v ↦ ¬ G.Adj u v ∨ q.1.1 ≠ q.2.1 := by
        rw [heq]
        exact Finset.mem_univ p
      exact hp (Finset.mem_filter.mp hmem).2
  rw [hlt]
  constructor
  · rintro ⟨⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩, hp⟩
    push Not at hp
    have heq : c₁ = c₂ := hp.2
    rw [heq] at hc₁
    exact ⟨hp.1, ⟨c₂, Finset.mem_inter.mpr ⟨hc₁, hc₂⟩⟩⟩
  · rintro ⟨hadj, ⟨c, hc⟩⟩
    obtain ⟨hcu, hcv⟩ := Finset.mem_inter.mp hc
    refine ⟨⟨⟨c, hcu⟩, ⟨c, hcv⟩⟩, ?_⟩
    dsimp only [u, v]
    simp [hadj]

theorem reconstructedGraphAt_recoloringGraph_adj (α : G.Coloring (Fin k))
    (i j : NeighborClique (G.recoloringGraph (Fin k)) α) :
    (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).Adj i j ↔
      G.Adj (neighborCliqueEquivFreeColors G k α i).1
            (neighborCliqueEquivFreeColors G k α j).1 ∧
        (freeColors G k α (neighborCliqueEquivFreeColors G k α i).1 ∩
         freeColors G k α (neighborCliqueEquivFreeColors G k α j).1).Nonempty := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [reconstructedGraphAt_adj, inducedSquareCount_lt_iff hij]
    exact and_iff_right hij

theorem validColorSelection_const_color {α : G.Coloring (Fin k)}
    {comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent}
    (s : ValidColorSelection (G.recoloringGraph (Fin k)) α comp) :
    ∃ a : Fin k, ∀ u : ↥comp, (cliqueColorEquiv G k α u.1 (s.1 u)).1 = a := by
  have hstep : ∀ {u₁ u₂ : ↥comp},
      (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).Adj u₁.1 u₂.1 →
      (cliqueColorEquiv G k α u₁.1 (s.1 u₁)).1 = (cliqueColorEquiv G k α u₂.1 (s.1 u₂)).1 := by
    intro u₁ u₂ hadj
    have hno := s.2 u₁ u₂ hadj
    have hne : u₁.1 ≠ u₂.1 := hadj.ne
    have hiff := exists_isSpanningSquare_iff hne (s.1 u₁) (s.1 u₂)
    by_contra hcol
    exact hno (hiff.mpr (Or.inr hcol))
  have hwalk : ∀ {u₁ u₂ : ↥comp}, comp.toSimpleGraph.Walk u₁ u₂ →
      (cliqueColorEquiv G k α u₁.1 (s.1 u₁)).1 = (cliqueColorEquiv G k α u₂.1 (s.1 u₂)).1 := by
    intro u₁ u₂ w
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact (hstep hadj).trans ih
  have hreach : ∀ u₁ u₂ : ↥comp,
      (cliqueColorEquiv G k α u₁.1 (s.1 u₁)).1 = (cliqueColorEquiv G k α u₂.1 (s.1 u₂)).1 := by
    intro u₁ u₂
    obtain ⟨w⟩ := comp.reachable_toSimpleGraph u₁.2 u₂.2
    exact hwalk w
  let u₀ : ↥comp := ⟨comp.out, comp.out_eq⟩
  exact ⟨(cliqueColorEquiv G k α u₀.1 (s.1 u₀)).1, fun u ↦ hreach u u₀⟩

theorem alg1FComp_le_card_freeColors {α : G.Coloring (Fin k)}
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent)
    (u : ↥comp) :
    alg1FComp (G.recoloringGraph (Fin k)) α comp ≤
      (freeColors G k α (neighborCliqueEquivFreeColors G k α u.1).1).card := by
  rw [alg1FComp_def]
  refine csSup_le ⟨0, ⟨Fin.elim0, ?_⟩⟩ ?_
  · rw [isDisjointSelectionFamily_def]
    exact fun a ↦ a.elim0
  rintro r ⟨F, hF⟩
  rw [isDisjointSelectionFamily_def] at hF
  have hinj : Function.Injective fun a : Fin r ↦ cliqueColorEquiv G k α u.1 ((F a).1 u) := by
    intro a b hab
    by_contra hne
    exact hF a b hne u ((cliqueColorEquiv G k α u.1).injective hab)
  simpa using Fintype.card_le_of_injective _ hinj

theorem alg1FComp_bddAbove {α : G.Coloring (Fin k)}
    (comp : (reconstructedGraphAt (G.recoloringGraph (Fin k)) α).ConnectedComponent) :
    BddAbove {r : ℕ | ∃ F : Fin r → ValidColorSelection (G.recoloringGraph (Fin k)) α comp,
      IsDisjointSelectionFamily (G.recoloringGraph (Fin k)) α comp F} := by
  let u₀ : ↥comp := ⟨comp.out, comp.out_eq⟩
  refine ⟨k, ?_⟩
  rintro r ⟨F, hF⟩
  rw [isDisjointSelectionFamily_def] at hF
  have hinj : Function.Injective fun a : Fin r ↦
      (cliqueColorEquiv G k α u₀.1 ((F a).1 u₀)).1 := by
    intro a b hab
    by_contra hne
    exact hF a b hne u₀ ((cliqueColorEquiv G k α u₀.1).injective (Subtype.ext hab))
  simpa using Fintype.card_le_of_injective _ hinj

end RecoloringGraphAlg1

end Papers.arxiv_2504_20978
