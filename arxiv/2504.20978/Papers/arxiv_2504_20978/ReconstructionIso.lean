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

public import Papers.arxiv_2504_20978.Defs

/-!
# Algorithm 1 Reconstruction and Link Vertex Equivalence

This module proves the isomorphism invariance of Algorithm 1 (`Alg1SucceedsAt`,
`IsAbstractLinkVertex`, and all intermediate sets/counts), analyzes Algorithm 1 on any
recoloring graph `G.recoloringGraph (Fin k)` via `freeColors`, supporting the link-vertex
characterization (`lem:link-equivalence`: `isAbstractLinkVertex_iff_isLinkColoring`,
`abstractLinkVertexEquivLinkColoring`) and surplus reconstruction (`thm:reconstruction`:
`alg1SucceedsAt_recoloringGraph_of_isLinkColoring`, `alg1SucceedsAt_recoloringGraph_imp`,
`reconstruction_unique`) from Shamil Asgarli, Sara Krehbiel, and Howard W. Levinson,
"Coloring graphs as complete graph invariants" (`arXiv:2504.20978`).

All results are formalised under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_20978

open SimpleGraph

/-! ### Part 1: Graph Isomorphism Transport for Algorithm 1 -/

section IsoTransport

variable {U₁ U₂ : Type*} {C₁ : SimpleGraph U₁} {C₂ : SimpleGraph U₂}

private lemma bijOn_neighborSet (e : C₁ ≃g C₂) (α : U₁) :
    Set.BijOn e (C₁.neighborSet α) (C₂.neighborSet (e α)) := by
  refine ⟨fun _ hx ↦ e.apply_mem_neighborSet_iff.mpr hx, e.injective.injOn, fun y hy ↦ ?_⟩
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  simpa only [RelIso.symm_apply_apply] using e.symm.apply_mem_neighborSet_iff.mpr hy

/-- Graph isomorphism between the neighborhood induced subgraphs around `α` and `e α` induced by
`e : C₁ ≃g C₂`. -/
def neighborSetIso (e : C₁ ≃g C₂) (α : U₁) :
    C₁.induce (C₁.neighborSet α) ≃g C₂.induce (C₂.neighborSet (e α)) :=
  e.induce (bijOn_neighborSet e α)

@[simp]
theorem neighborSetIso_apply_val (e : C₁ ≃g C₂) (α : U₁) (x : C₁.neighborSet α) :
    (neighborSetIso e α x).1 = e x.1 := by
  rfl

@[simp]
theorem neighborSetIso_symm_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (y : C₂.neighborSet (e α)) :
    ((neighborSetIso e α).symm y).1 = e.symm y.1 := by
  rfl

/-- Bijection between `NeighborClique C₁ α` and `NeighborClique C₂ (e α)` induced by
`e : C₁ ≃g C₂`. -/
def neighborCliqueEquiv (e : C₁ ≃g C₂) (α : U₁) :
    NeighborClique C₁ α ≃ NeighborClique C₂ (e α) :=
  (neighborSetIso e α).connectedComponentEquiv

@[simp]
theorem neighborCliqueEquiv_mk (e : C₁ ≃g C₂) (α : U₁) (x : C₁.neighborSet α) :
    neighborCliqueEquiv e α ((C₁.induce (C₁.neighborSet α)).connectedComponentMk x) =
      (C₂.induce (C₂.neighborSet (e α))).connectedComponentMk (neighborSetIso e α x) := by
  rfl

@[simp]
theorem neighborCliqueEquiv_symm_mk (e : C₁ ≃g C₂) (α : U₁) (y : C₂.neighborSet (e α)) :
    (neighborCliqueEquiv e α).symm
        ((C₂.induce (C₂.neighborSet (e α))).connectedComponentMk y) =
      (C₁.induce (C₁.neighborSet α)).connectedComponentMk ((neighborSetIso e α).symm y) := by
  rfl

/-- Bijection between the vertex sets of corresponding neighborhood cliques under
`e : C₁ ≃g C₂`. -/
def neighborCliqueSuppEquiv (e : C₁ ≃g C₂) (α : U₁) (i : NeighborClique C₁ α) :
    ↥i ≃ ↥(neighborCliqueEquiv e α i) :=
  ConnectedComponent.isoEquivSupp (neighborSetIso e α) i

@[simp]
theorem neighborCliqueSuppEquiv_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (i : NeighborClique C₁ α) (x : ↥i) :
    ((neighborCliqueSuppEquiv e α i x).1 : U₂) = e x.1.1 := by
  rfl

@[simp]
theorem neighborCliqueSuppEquiv_symm_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (i : NeighborClique C₁ α) (y : ↥(neighborCliqueEquiv e α i)) :
    (((neighborCliqueSuppEquiv e α i).symm y).1 : U₁) = e.symm y.1.1 := by
  rfl

theorem isCliqueNeighborhood_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    isCliqueNeighborhood C₂ (e α) ↔ isCliqueNeighborhood C₁ α := by
  simp only [isCliqueNeighborhood_iff]
  constructor
  · intro h i x hx y hy hxy
    have hx' : neighborSetIso e α x ∈ (neighborCliqueEquiv e α i).supp := by
      have : (⟨x, hx⟩ : ↥i) ∈ Set.univ := Set.mem_univ _
      exact (neighborCliqueSuppEquiv e α i ⟨x, hx⟩).2
    have hy' : neighborSetIso e α y ∈ (neighborCliqueEquiv e α i).supp :=
      (neighborCliqueSuppEquiv e α i ⟨y, hy⟩).2
    have hne : neighborSetIso e α x ≠ neighborSetIso e α y :=
      (neighborSetIso e α).injective.ne hxy
    exact (neighborSetIso e α).map_adj_iff.mp (h (neighborCliqueEquiv e α i) hx' hy' hne)
  · intro h j x hx y hy hne
    obtain ⟨i, rfl⟩ := (neighborCliqueEquiv e α).surjective j
    let x' := ((neighborCliqueSuppEquiv e α i).symm ⟨x, hx⟩).1
    let y' := ((neighborCliqueSuppEquiv e α i).symm ⟨y, hy⟩).1
    have hx' : x' ∈ i.supp := ((neighborCliqueSuppEquiv e α i).symm ⟨x, hx⟩).2
    have hy' : y' ∈ i.supp := ((neighborCliqueSuppEquiv e α i).symm ⟨y, hy⟩).2
    have hxy' : x' ≠ y' := by
      intro heq
      apply hne
      have := congrArg (neighborSetIso e α) heq
      simpa [x', y'] using this
    have hadj := h i hx' hy' hxy'
    have hmap := (neighborSetIso e α).map_adj_iff.mpr hadj
    simpa [x', y'] using hmap

theorem mem_step1Set_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    e α ∈ step1Set C₂ ↔ α ∈ step1Set C₁ := by
  simp only [mem_step1Set, isCliqueNeighborhood_iso_iff]

theorem alg1N_iso (e : C₁ ≃g C₂) : alg1N C₂ = alg1N C₁ := by
  rw [alg1N_def, alg1N_def]
  congr 1
  ext n
  simp only [Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨e.symm β, (mem_step1Set_iso_iff e (e.symm β)).mp (by simpa using hβ), ?_⟩
    simpa using Nat.card_congr (neighborCliqueEquiv e (e.symm β))
  · rintro ⟨α, hα, rfl⟩
    exact ⟨e α, (mem_step1Set_iso_iff e α).mpr hα,
      (Nat.card_congr (neighborCliqueEquiv e α)).symm⟩

theorem mem_step2Set_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    e α ∈ step2Set C₂ ↔ α ∈ step2Set C₁ := by
  simp only [mem_step2Set, isCliqueNeighborhood_iso_iff, alg1N_iso e,
    Nat.card_congr (neighborCliqueEquiv e α)]

theorem isSpanningSquare_iso_iff (e : C₁ ≃g C₂) {α u v x : U₁} :
    IsSpanningSquare C₂ (e α) (e u) (e v) (e x) ↔ IsSpanningSquare C₁ α u v x := by
  simp only [isSpanningSquare_iff, e.injective.ne_iff, e.map_adj_iff]

theorem inducedSquareCount_iso (e : C₁ ≃g C₂) (α : U₁) (i j : NeighborClique C₁ α) :
    inducedSquareCount C₂ (e α) (neighborCliqueEquiv e α i) (neighborCliqueEquiv e α j) =
      inducedSquareCount C₁ α i j := by
  rw [inducedSquareCount_def, inducedSquareCount_def]
  refine (Nat.card_congr ?_).symm
  let eqP : (↥i × ↥j) × U₁ ≃
      (↥(neighborCliqueEquiv e α i) × ↥(neighborCliqueEquiv e α j)) × U₂ :=
    ((neighborCliqueSuppEquiv e α i).prodCongr (neighborCliqueSuppEquiv e α j)).prodCongr
      e.toEquiv
  refine Equiv.subtypeEquiv eqP ?_
  intro ((u, v), x)
  simp only [eqP, Equiv.prodCongr_apply, Prod.map_apply, RelIso.coe_fn_toEquiv]
  exact (isSpanningSquare_iso_iff e).symm

/-- Graph isomorphism between `reconstructedGraphAt C₁ α` and `reconstructedGraphAt C₂ (e α)`
induced by `e : C₁ ≃g C₂`. -/
noncomputable def reconstructedGraphAtIso (e : C₁ ≃g C₂) (α : U₁) :
    reconstructedGraphAt C₁ α ≃g reconstructedGraphAt C₂ (e α) where
  toEquiv := neighborCliqueEquiv e α
  map_rel_iff' {i j} := by
    simp only [reconstructedGraphAt_adj, Equiv.apply_eq_iff_eq, ne_eq,
      inducedSquareCount_iso, Nat.card_congr (neighborCliqueSuppEquiv e α _)]

@[simp]
theorem reconstructedGraphAtIso_apply (e : C₁ ≃g C₂) (α : U₁) (i : NeighborClique C₁ α) :
    reconstructedGraphAtIso e α i = neighborCliqueEquiv e α i := by
  rfl

@[simp]
theorem reconstructedGraphAtIso_symm_apply (e : C₁ ≃g C₂) (α : U₁)
    (j : NeighborClique C₂ (e α)) :
    (reconstructedGraphAtIso e α).symm j = (neighborCliqueEquiv e α).symm j := by
  rfl

theorem alg1M_iso (e : C₁ ≃g C₂) (α : U₁) : alg1M C₂ (e α) = alg1M C₁ α := by
  rw [alg1M_def, alg1M_def]
  exact (Nat.card_congr (reconstructedGraphAtIso e α).mapEdgeSet).symm

theorem alg1MMax_iso (e : C₁ ≃g C₂) : alg1MMax C₂ = alg1MMax C₁ := by
  rw [alg1MMax_def, alg1MMax_def]
  congr 1
  ext m
  simp only [Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨e.symm β, (mem_step2Set_iso_iff e (e.symm β)).mp (by simpa using hβ), ?_⟩
    simpa using (alg1M_iso e (e.symm β)).symm
  · rintro ⟨α, hα, rfl⟩
    exact ⟨e α, (mem_step2Set_iso_iff e α).mpr hα, alg1M_iso e α⟩

theorem mem_step3Set_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    e α ∈ step3Set C₂ ↔ α ∈ step3Set C₁ := by
  simp only [mem_step3Set, mem_step2Set_iso_iff, alg1M_iso, alg1MMax_iso e]

private noncomputable def validColorSelectionTo (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp) :
    ValidColorSelection C₂ (e α)
      ((reconstructedGraphAtIso e α).connectedComponentEquiv comp) := by
  let isoR := reconstructedGraphAtIso e α
  let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
  refine ⟨fun w ↦ ?_, fun w₁ w₂ hadj hsq ↦ ?_⟩
  · let v := sEquiv.symm w
    have hv : neighborCliqueEquiv e α v.1 = w.1 := by
      change isoR (isoR.symm w.1) = w.1
      exact isoR.apply_symm_apply w.1
    exact ⟨(neighborCliqueSuppEquiv e α v.1 (s.1 v)).1,
      hv ▸ (neighborCliqueSuppEquiv e α v.1 (s.1 v)).2⟩
  · let v₁ := sEquiv.symm w₁
    let v₂ := sEquiv.symm w₂
    have hadj₁ : (reconstructedGraphAt C₁ α).Adj v₁.1 v₂.1 := by
      change (reconstructedGraphAt C₁ α).Adj (isoR.symm w₁.1) (isoR.symm w₂.1)
      exact isoR.symm.map_adj_iff.mpr hadj
    obtain ⟨x, hx⟩ := hsq
    refine s.2 v₁ v₂ hadj₁ ⟨e.symm x, ?_⟩
    have hv₁ : neighborCliqueEquiv e α v₁.1 = w₁.1 := isoR.apply_symm_apply w₁.1
    have hv₂ : neighborCliqueEquiv e α v₂.1 = w₂.1 := isoR.apply_symm_apply w₂.1
    have heq₁ : (((⟨(neighborCliqueSuppEquiv e α v₁.1 (s.1 v₁)).1,
        hv₁ ▸ (neighborCliqueSuppEquiv e α v₁.1 (s.1 v₁)).2⟩ : ↥w₁.1).1 :
        C₂.neighborSet (e α)) : U₂) = e (s.1 v₁).1.1 :=
      neighborCliqueSuppEquiv_apply_val e α v₁.1 (s.1 v₁)
    have heq₂ : (((⟨(neighborCliqueSuppEquiv e α v₂.1 (s.1 v₂)).1,
        hv₂ ▸ (neighborCliqueSuppEquiv e α v₂.1 (s.1 v₂)).2⟩ : ↥w₂.1).1 :
        C₂.neighborSet (e α)) : U₂) = e (s.1 v₂).1.1 :=
      neighborCliqueSuppEquiv_apply_val e α v₂.1 (s.1 v₂)
    rw [heq₁, heq₂] at hx
    have hx' : IsSpanningSquare C₂ (e α) (e (s.1 v₁).1.1) (e (s.1 v₂).1.1) (e (e.symm x)) := by
      simpa only [RelIso.apply_symm_apply] using hx
    exact (isSpanningSquare_iso_iff e).mp hx'

private lemma validColorSelectionTo_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp)
    (w : ↥((reconstructedGraphAtIso e α).connectedComponentEquiv comp)) :
    ((validColorSelectionTo e α comp s).1 w).1.1 =
      e (s.1 ((ConnectedComponent.isoEquivSupp
        (reconstructedGraphAtIso e α) comp).symm w)).1.1 := by
  dsimp [validColorSelectionTo]
  exact neighborCliqueSuppEquiv_apply_val e α _ _

private noncomputable def validColorSelectionFrom (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (t : ValidColorSelection C₂ (e α)
      ((reconstructedGraphAtIso e α).connectedComponentEquiv comp)) :
    ValidColorSelection C₁ α comp := by
  let isoR := reconstructedGraphAtIso e α
  let sEquiv := ConnectedComponent.isoEquivSupp isoR comp
  refine ⟨fun v ↦ ?_, fun v₁ v₂ hadj hsq ↦ ?_⟩
  · let w := sEquiv v
    have hw : neighborCliqueEquiv e α v.1 = w.1 := by rfl
    exact (neighborCliqueSuppEquiv e α v.1).symm ⟨(t.1 w).1, hw.symm ▸ (t.1 w).2⟩
  · let w₁ := sEquiv v₁
    let w₂ := sEquiv v₂
    have hadj₂ : (reconstructedGraphAt C₂ (e α)).Adj w₁.1 w₂.1 := isoR.map_adj_iff.mpr hadj
    obtain ⟨x, hx⟩ := hsq
    refine t.2 w₁ w₂ hadj₂ ⟨e x, ?_⟩
    have hw₁ : ((t.1 w₁).1 : U₂) =
        e ((((neighborCliqueSuppEquiv e α v₁.1).symm ⟨(t.1 w₁).1, (t.1 w₁).2⟩).1 :
          C₁.neighborSet α) : U₁) := by
      simp
    have hw₂ : ((t.1 w₂).1 : U₂) =
        e ((((neighborCliqueSuppEquiv e α v₂.1).symm ⟨(t.1 w₂).1, (t.1 w₂).2⟩).1 :
          C₁.neighborSet α) : U₁) := by
      simp
    rw [hw₁, hw₂]
    exact (isSpanningSquare_iso_iff e).mpr hx

private lemma validColorSelectionFrom_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (t : ValidColorSelection C₂ (e α)
      ((reconstructedGraphAtIso e α).connectedComponentEquiv comp))
    (v : ↥comp) :
    ((validColorSelectionFrom e α comp t).1 v).1.1 =
      e.symm (t.1 ((ConnectedComponent.isoEquivSupp
        (reconstructedGraphAtIso e α) comp) v)).1.1 := by
  dsimp [validColorSelectionFrom]
  exact neighborCliqueSuppEquiv_symm_apply_val e α v.1 _

/-- Bijection between `ValidColorSelection` sets on corresponding components under `e : C₁ ≃g C₂`.
-/
noncomputable def validColorSelectionEquiv (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent) :
    ValidColorSelection C₁ α comp ≃
      ValidColorSelection C₂ (e α)
        ((reconstructedGraphAtIso e α).connectedComponentEquiv comp) where
  toFun := validColorSelectionTo e α comp
  invFun := validColorSelectionFrom e α comp
  left_inv s := by
    ext v
    rw [validColorSelectionFrom_apply_val, validColorSelectionTo_apply_val,
      Equiv.symm_apply_apply, RelIso.symm_apply_apply]
  right_inv t := by
    ext w
    rw [validColorSelectionTo_apply_val, validColorSelectionFrom_apply_val,
      Equiv.apply_symm_apply, RelIso.apply_symm_apply]

@[simp]
theorem validColorSelectionEquiv_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (s : ValidColorSelection C₁ α comp)
    (w : ↥((reconstructedGraphAtIso e α).connectedComponentEquiv comp)) :
    ((validColorSelectionEquiv e α comp s).1 w).1.1 =
      e (s.1 ((ConnectedComponent.isoEquivSupp
        (reconstructedGraphAtIso e α) comp).symm w)).1.1 :=
  validColorSelectionTo_apply_val e α comp s w

@[simp]
theorem validColorSelectionEquiv_symm_apply_val (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent)
    (t : ValidColorSelection C₂ (e α)
      ((reconstructedGraphAtIso e α).connectedComponentEquiv comp))
    (v : ↥comp) :
    (((validColorSelectionEquiv e α comp).symm t).1 v).1.1 =
      e.symm (t.1 ((ConnectedComponent.isoEquivSupp
        (reconstructedGraphAtIso e α) comp) v)).1.1 :=
  validColorSelectionFrom_apply_val e α comp t v

theorem isDisjointSelectionFamily_iso_iff (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent) {r : ℕ}
    (F : Fin r → ValidColorSelection C₁ α comp) :
    IsDisjointSelectionFamily C₂ (e α)
        ((reconstructedGraphAtIso e α).connectedComponentEquiv comp)
        (fun a ↦ validColorSelectionEquiv e α comp (F a)) ↔
      IsDisjointSelectionFamily C₁ α comp F := by
  simp only [isDisjointSelectionFamily_def]
  let sEquiv := ConnectedComponent.isoEquivSupp (reconstructedGraphAtIso e α) comp
  constructor
  · intro h a b hab v
    have hne := h a b hab (sEquiv v)
    intro heq
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    simp only [validColorSelectionEquiv_apply_val]
    change e ((F a).1 (sEquiv.symm (sEquiv v))).1.1 = e ((F b).1 (sEquiv.symm (sEquiv v))).1.1
    rw [congrArg (fun u : ↥comp ↦ ((F a).1 u).1.1) (sEquiv.symm_apply_apply v),
      congrArg (fun u : ↥comp ↦ ((F b).1 u).1.1) (sEquiv.symm_apply_apply v)]
    exact congrArg (fun z : ↥v.1 ↦ e z.1.1) heq
  · intro h a b hab w
    have hne := h a b hab (sEquiv.symm w)
    intro heq
    apply hne
    have hval := congrArg (fun z : ↥w.1 ↦ (z.1 : U₂)) heq
    simp only [validColorSelectionEquiv_apply_val] at hval
    exact Subtype.ext (Subtype.ext (e.injective hval))

theorem alg1FComp_iso (e : C₁ ≃g C₂) (α : U₁)
    (comp : (reconstructedGraphAt C₁ α).ConnectedComponent) :
    alg1FComp C₂ (e α) ((reconstructedGraphAtIso e α).connectedComponentEquiv comp) =
      alg1FComp C₁ α comp := by
  rw [alg1FComp_def, alg1FComp_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨fun a ↦ (validColorSelectionEquiv e α comp).symm (G a), ?_⟩
    rw [← isDisjointSelectionFamily_iso_iff e α comp]
    simpa only [Equiv.apply_symm_apply] using hG
  · rintro ⟨F, hF⟩
    exact ⟨fun a ↦ validColorSelectionEquiv e α comp (F a),
      (isDisjointSelectionFamily_iso_iff e α comp F).mpr hF⟩

theorem alg1FAt_iso (e : C₁ ≃g C₂) (α : U₁) :
    alg1FAt C₂ (e α) = alg1FAt C₁ α := by
  rw [alg1FAt_def, alg1FAt_def]
  rw [← finsum_comp_equiv (reconstructedGraphAtIso e α).connectedComponentEquiv]
  refine finsum_congr fun comp ↦ alg1FComp_iso e α comp

theorem alg1F_iso (e : C₁ ≃g C₂) : alg1F C₂ = alg1F C₁ := by
  rw [alg1F_def, alg1F_def]
  congr 1
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨e.symm β, (mem_step3Set_iso_iff e (e.symm β)).mp (by simpa using hβ), ?_⟩
    simpa using (alg1FAt_iso e (e.symm β)).symm
  · rintro ⟨α, hα, rfl⟩
    exact ⟨e α, (mem_step3Set_iso_iff e α).mpr hα, alg1FAt_iso e α⟩

theorem mem_step6Set_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    e α ∈ step6Set C₂ ↔ α ∈ step6Set C₁ := by
  simp only [mem_step6Set, mem_step3Set_iso_iff, alg1FAt_iso, alg1F_iso e]

theorem alg1SucceedsAt_iso_iff (e : C₁ ≃g C₂) (α₀ : U₁) (k : ℕ) :
    Alg1SucceedsAt C₂ (e α₀) k ↔ Alg1SucceedsAt C₁ α₀ k := by
  let isoR := reconstructedGraphAtIso e α₀
  let cEquiv := isoR.connectedComponentEquiv
  have hcard : Nat.card (reconstructedGraphAt C₂ (e α₀)).ConnectedComponent =
      Nat.card (reconstructedGraphAt C₁ α₀).ConnectedComponent :=
    (Nat.card_congr cEquiv).symm
  have hcongr (c : (reconstructedGraphAt C₁ α₀).ConnectedComponent) :
      c.toSimpleGraph ≃g (cEquiv c).toSimpleGraph :=
    isoR.induce (by
      refine ⟨fun v hv ↦ ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hv,
        isoR.injective.injOn, fun w hw ↦ ⟨isoR.symm w, ?_, isoR.apply_symm_apply w⟩⟩
      exact ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hw)
  simp only [alg1SucceedsAt_def, mem_step6Set_iso_iff, alg1F_iso e, hcard]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · rintro ⟨χs, hχ, hsum⟩
      refine ⟨fun c ↦ χs (cEquiv c), fun c ↦ ?_, ?_⟩
      · rw [chromaticNumber_congr (hcongr c)]
        exact hχ (cEquiv c)
      · rw [hsum, finsum_comp_equiv cEquiv]
    · rintro ⟨χs, hχ, hsum⟩
      refine ⟨fun c' ↦ χs (cEquiv.symm c'), fun c' ↦ ?_, ?_⟩
      · have hc := hcongr (cEquiv.symm c')
        rw [cEquiv.apply_symm_apply c'] at hc
        rw [← chromaticNumber_congr hc]
        exact hχ (cEquiv.symm c')
      · rw [hsum, finsum_comp_equiv cEquiv.symm]
  · constructor
    · rintro ⟨hiso⟩
      exact ⟨(e.trans hiso).trans (recoloringGraphIso isoR.symm (Equiv.refl (Fin k)))⟩
    · rintro ⟨hiso⟩
      exact ⟨(e.symm.trans hiso).trans (recoloringGraphIso isoR (Equiv.refl (Fin k)))⟩

theorem isAbstractLinkVertex_iso_iff (e : C₁ ≃g C₂) (α : U₁) :
    IsAbstractLinkVertex C₂ (e α) ↔ IsAbstractLinkVertex C₁ α := by
  simp only [isAbstractLinkVertex_iff, mem_step6Set_iso_iff]
  refine and_congr Iff.rfl ⟨fun ⟨β, k, hβ⟩ ↦ ?_, fun ⟨α₀, k, hα₀⟩ ↦ ?_⟩
  · exact ⟨e.symm β, k, (alg1SucceedsAt_iso_iff e (e.symm β) k).mp (by simpa using hβ)⟩
  · exact ⟨e α₀, k, (alg1SucceedsAt_iso_iff e α₀ k).mpr hα₀⟩

end IsoTransport

end Papers.arxiv_2504_20978
