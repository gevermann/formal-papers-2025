module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11907.OddReplacements

/-!
# White Cut-Vertices, Staller's Strategy, and Atomic Criticality for Class `𝒜`

Formalization of the white cut-vertex property (`InClassA.exists_white_cutVertex_of_induce`),
Staller's winning strategy (`InClassA.stallerWins`), atomic MBD criticality
(`isAtomicMBDCritical_of_inClassA`, Theorem 6.2 `\label{thm:cA}`), and Maker–Breaker criticality
(`isAtomicMakerBreakerCritical_closedNeighborHypergraph_of_inClassA`, Proposition 6.9
`\label{prop:cactus-hg}`) for `𝒜` from `arXiv:2503.11907v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».InClassA.exists_white_cutVertex_of_induce`
- `Papers.«arxiv-2503.11907».InClassA.stallerWins`
- `Papers.«arxiv-2503.11907».isAtomicMBDCritical_of_inClassA`
- `Papers.«arxiv-2503.11907».isAtomicMakerBreakerCritical_closedNeighborHypergraph_of_inClassA`

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - Theorem 6.2 (`\label{thm:cA}`, `main.tex:1041-1043`): atomic MBD criticality for `𝒜` via
    `\label{thm:cC}` (`main.tex:881-997`).
  - Proposition 6.9 (`\label{prop:cactus-hg}`, `main.tex:1247-1249`): atomic Maker–Breaker
    criticality of `𝒩(A, V(A) \ X(A))`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

universe u

private abbrev KOddV (V : Type*) {k : ℕ} (r : Fin k → ℕ) := V ⊕ Σ i : Fin k, Fin (2 * r i)

private abbrev WhiteCutAt {V : Type*} (G : SimpleGraph V) (B S : Set V)
    (C : (G.induce Sᶜ).ConnectedComponent) : Prop :=
  ∃ (w : V), w ∈ Bᶜ ∧ ∃ (hwS : w ∈ Sᶜ), ⟨w, hwS⟩ ∈ C.supp ∧
    ¬ (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Preconnected

private abbrev WhiteCutProp {W : Type*} (A : SimpleGraph W) (X : Set W) : Prop :=
  ∀ (S : Set W), S ⊆ Xᶜ → ∀ C : (A.induce Sᶜ).ConnectedComponent, 2 ≤ C.supp.ncard →
    WhiteCutAt A X S C

/-! ### 1. Component Cut-Vertex and Walk-Separation Helpers -/

section CutHelpers

private lemma mem_supp_of_val_eq {V : Type*} {G : SimpleGraph V} {s : Set V}
    {C : (G.induce s).ConnectedComponent} {z : ↥s} {v : V} (hz : z ∈ C.supp)
    (hEq : z.1 = v) : (⟨v, hEq ▸ z.2⟩ : ↥s) ∈ C.supp := by cases z; subst hEq; exact hz
private lemma mem_supp_of_mem_walk_support {V : Type*} {G : SimpleGraph V}
    {C : G.ConnectedComponent} {x y z : V} (hx : x ∈ C.supp) (p : G.Walk x y)
    (hz : z ∈ p.support) : z ∈ C.supp := by
  induction p with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx
  | @cons _ _ _ hab _ ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hx) (ih (C.mem_supp_of_adj_mem_supp hx hab))
private lemma not_preconnected_of_walk_mem {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {w a b : V} (haS : a ∈ Sᶜ) (haC : ⟨a, haS⟩ ∈ C.supp)
    (haw : a ≠ w) (hbS : b ∈ Sᶜ) (hbC : ⟨b, hbS⟩ ∈ C.supp) (hbw : b ≠ w)
    (hSep : ∀ q : (G.induce Sᶜ).Walk ⟨a, haS⟩ ⟨b, hbS⟩, ∃ z ∈ q.support, z.1 = w) :
    ¬ (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Preconnected := by
  intro hPre; obtain ⟨p⟩ := hPre ⟨⟨⟨a, haS⟩, haC⟩, haw⟩ ⟨⟨⟨b, hbS⟩, hbC⟩, hbw⟩
  obtain ⟨_, hz, hzw⟩ := hSep (p.map ⟨fun z ↦ z.1.1, id⟩)
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; exact u.2 hzw
private lemma walk_to_cut_reachable {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {w : V} {x y : ↥(Sᶜ)} (q : (G.induce Sᶜ).Walk x y)
    (hxC : x ∈ C.supp) (hq : ∀ z ∈ q.support, z.1 ≠ w) :
    ∃ hyC : y ∈ C.supp, (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Reachable
      ⟨⟨x, hxC⟩, hq x q.start_mem_support⟩ ⟨⟨y, hyC⟩, hq y q.end_mem_support⟩ := by
  induction q with
  | nil => exact ⟨hxC, Reachable.refl _⟩
  | @cons a b _ hab q' ih =>
    have hSub : ∀ z ∈ q'.support, z.1 ≠ w :=
      fun z hz ↦ hq z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz)
    have hbC := C.mem_supp_of_adj_mem_supp hxC hab; obtain ⟨hyC, hR⟩ := ih hbC hSub
    exact ⟨hyC, Reachable.trans (Adj.reachable (show (C.toSimpleGraph.induce
      {z : C.supp | z.1.1 ≠ w}).Adj ⟨⟨a, hxC⟩, hq a (Walk.start_mem_support _)⟩
      ⟨⟨b, hbC⟩, hSub b q'.start_mem_support⟩ from hab)) hR⟩
private lemma exists_pair_not_reachable {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {w : V}
    (hCut : ¬ (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Preconnected) :
    ∃ (x y : C.supp) (hxw : x.1.1 ≠ w) (hyw : y.1.1 ≠ w),
      ¬ (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Reachable ⟨x, hxw⟩ ⟨y, hyw⟩ :=
  Classical.byContradiction fun hAll ↦ hCut fun ⟨x, hxw⟩ ⟨y, hyw⟩ ↦
    Classical.byContradiction fun hN ↦ hAll ⟨x, y, hxw, hyw, hN⟩
private lemma not_preconnected_induce_ne_of_isAcyclic {U : Type*} {T : SimpleGraph U}
    (hT : T.IsAcyclic) {w u v : U} (hwu : T.Adj w u) (hwv : T.Adj w v) (huv : u ≠ v) :
    ¬ (T.induce {z : U | z ≠ w}).Preconnected := by
  classical
  intro hPre; obtain ⟨p⟩ := hPre ⟨u, hwu.ne.symm⟩ ⟨v, hwv.ne.symm⟩
  let q : T.Path u v := p.toPath.mapEmbedding (Embedding.induce {z : U | z ≠ w})
  let r : T.Walk u v := Walk.cons hwu.symm (Walk.cons hwv .nil)
  have hEq : (q : T.Walk u v) = r := congrArg Subtype.val ((hT.subsingleton_path u v).elim q
    ⟨r, Walk.IsPath.mk' (by simp [r, hwu.ne.symm, hwv.ne, huv])⟩)
  have hwR : w ∈ (p.toPath.1.map (Embedding.induce {z : U | z ≠ w}).toHom).support := by
    change w ∈ (q : T.Walk u v).support; rw [hEq]; simp [r]
  obtain ⟨z, _, hzw⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hwR); exact z.2 hzw
end CutHelpers

/-! ### 2. Base (`InClassS`) and Isomorphism Cases -/

section BaseAndIso
private lemma exists_white_cutVertex_of_inClassS {W : Type u} [Finite W] {F : SimpleGraph W}
    {X : Set W} (hS : InClassS F X) : WhiteCutProp F X := by
  intro S hSX C hCard; obtain ⟨_, hBip, hDeg2⟩ := hS.nonempty_and_bipartite_and_deg_two
  obtain ⟨x, y, hxC, hyC, hxy⟩ := (Set.one_lt_ncard_iff (Set.toFinite C.supp)).mp (by omega)
  obtain ⟨p⟩ := C.connected_toSimpleGraph ⟨x, hxC⟩ ⟨y, hyC⟩
  obtain ⟨w, hwX, hwS, hwC⟩ : ∃ (w : W), w ∈ Xᶜ ∧ ∃ (hwS : w ∈ Sᶜ), ⟨w, hwS⟩ ∈ C.supp := by
    rcases p with _ | ⟨hadj, _⟩
    · exact False.elim (hxy rfl)
    · exact (hBip.2 (hadj : F.Adj x.1 _)).elim
        (fun h ↦ ⟨_, h.2, _, C.mem_supp_of_adj_mem_supp hxC hadj⟩) fun h ↦ ⟨x.1, h.1, x.2, hxC⟩
  obtain ⟨y₁, y₂, hy₁, hy₂, hyNe⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp
    (by have := hDeg2 w hwX; omega : 1 < (F.neighborSet w).ncard)
  have hInC : ∀ {u : W}, u ∈ F.neighborSet w → ∃ (huS : u ∈ Sᶜ) (huC : ⟨u, huS⟩ ∈ C.supp),
      C.toSimpleGraph.Adj ⟨⟨w, hwS⟩, hwC⟩ ⟨⟨u, huS⟩, huC⟩ := fun {u} hu ↦
    ⟨fun h ↦ hSX h ((hBip.2 hu).elim (fun h ↦ False.elim (hwX h.1)) And.right),
      C.mem_supp_of_adj_mem_supp hwC hu, hu⟩
  obtain ⟨_, _, hAdj₁⟩ := hInC hy₁; obtain ⟨_, _, hAdj₂⟩ := hInC hy₂
  exact ⟨w, hwX, hwS, hwC, (Set.ext fun z ↦ by simp [Subtype.ext_iff] :
    ({z : C.supp | z ≠ ⟨⟨w, hwS⟩, hwC⟩} : Set C.supp) = {z : C.supp | z.1.1 ≠ w}) ▸
    not_preconnected_induce_ne_of_isAcyclic ((hS.isTree.isAcyclic.induce Sᶜ).induce C.supp)
      hAdj₁ hAdj₂ fun hEq ↦ hyNe (congrArg (fun z : C.supp ↦ z.1.1) hEq)⟩
private lemma exists_white_cutVertex_of_iso {W W' : Type u}
    {A : SimpleGraph W} {A' : SimpleGraph W'} {X : Set W} (e : A ≃g A')
    (hIH : WhiteCutProp A X) : WhiteCutProp A' (e '' X) := by
  intro S' hS' C' hCard'; let S : Set W := e ⁻¹' S'
  have hSX : S ⊆ Xᶜ := fun a haS haX ↦ hS' haS ⟨a, haX, rfl⟩
  let eS : A.induce Sᶜ ≃g A'.induce S'ᶜ :=
    ⟨⟨fun x ↦ ⟨e x.1, fun h ↦ x.2 h⟩, fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa [S] using h)⟩,
      fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩,
      e.map_rel_iff⟩
  obtain ⟨b₀, hb₀C'⟩ := C'.nonempty_supp; let C := (A.induce Sᶜ).connectedComponentMk (eS.symm b₀)
  have hMemIff (x : ↥(Sᶜ)) : x ∈ C.supp ↔ eS x ∈ C'.supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, C'.mem_supp_iff]
    exact ⟨fun ⟨p⟩ ↦ hb₀C' ▸ ConnectedComponent.sound
        ⟨(p.map eS.toHom).copy rfl (eS.apply_symm_apply b₀)⟩,
      fun hEq ↦ let ⟨q⟩ := ConnectedComponent.exact (hEq.trans hb₀C'.symm)
        ⟨(q.map eS.symm.toHom).copy (eS.symm_apply_apply x) rfl⟩⟩
  have hCard : 2 ≤ C.supp.ncard := (Set.ncard_congr (fun x _ ↦ eS x)
    (fun x hx ↦ (hMemIff x).mp hx) (fun _ _ _ _ h ↦ eS.injective h) fun y hy ↦
      ⟨eS.symm y, (hMemIff _).mpr ((eS.apply_symm_apply y).symm ▸ hy),
        eS.apply_symm_apply y⟩) ▸ hCard'
  obtain ⟨w, hwX, hwS, hwC, hCut⟩ := hIH S hSX C hCard
  refine ⟨e w, fun ⟨x, hx, hEq⟩ ↦ hwX (e.injective hEq ▸ hx), hwS, (hMemIff ⟨w, hwS⟩).mp hwC,
    fun hPre ↦ hCut (SimpleGraph.Iso.preconnected_iff
      (⟨⟨fun z ↦ ⟨⟨eS z.1.1, (hMemIff z.1.1).mp z.1.2⟩, fun h ↦ z.2 (e.injective h)⟩,
        fun z' ↦ ⟨⟨eS.symm z'.1.1, (hMemIff _).mpr ((eS.apply_symm_apply _).symm ▸ z'.1.2)⟩,
          fun h ↦ z'.2 ((e.apply_symm_apply _).symm.trans (congrArg e h))⟩,
        fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (e.symm_apply_apply _))),
        fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext (e.apply_symm_apply _)))⟩,
        fun {a b} ↦ e.map_rel_iff⟩ : C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w} ≃g
        C'.toSimpleGraph.induce {z' : C'.supp | z'.1.1 ≠ e w}) |>.mpr hPre)⟩
end BaseAndIso

/-! ### 3. `k`-Odd Replacement Cut-Vertex Analysis -/

section KOddCut
variable {W : Type u} {A : SimpleGraph W} {X : Set W} {u v : W} {k : ℕ} {r : Fin k → ℕ}
private lemma mem_compl_pullback_iff {S' : Set (KOddV W r)}
    (hS' : S' ⊆ (kOddReplaceBlack X u v r)ᶜ) (x : W) :
    x ∈ ({a : W | a ∈ Xᶜ ∧ .inl a ∈ S'} : Set W)ᶜ ↔ .inl x ∈ S'ᶜ :=
  ⟨fun hx hS'x ↦ Classical.byCases (p := x ∈ X)
    (fun h ↦ hS' hS'x ((mem_kOddReplaceBlack_inl X u v r x).mpr h)) fun h ↦ hx ⟨h, hS'x⟩,
    fun hxS' ⟨_, hS'x⟩ ↦ hxS' hS'x⟩
private lemma inr_val_ne {i : Fin k} {j₁ j₂ : Fin (2 * r i)} (h : j₁.1 ≠ j₂.1) :
    (Sum.inr ⟨i, j₁⟩ : KOddV W r) ≠ .inr ⟨i, j₂⟩ :=
  fun hEq ↦ h (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hEq)).2))

private lemma inr_mem_compl_of_even (hu : u ∈ X) {i : Fin k} {j : Fin (2 * r i)}
    (hj : j.1 % 2 = 0) : .inr ⟨i, j⟩ ∈ (kOddReplaceBlack X u v r)ᶜ :=
  (mem_kOddReplaceBlack_inr X u v r _).not.mpr fun h ↦
    h.elim (fun ⟨_, hOdd⟩ ↦ by rw [Nat.odd_iff] at hOdd; dsimp only at hOdd; omega)
      fun ⟨hNot, _⟩ ↦ hNot hu

private lemma inr_mem_compl_S'_of_odd (hu : u ∈ X) {S' : Set (KOddV W r)}
    (hS' : S' ⊆ (kOddReplaceBlack X u v r)ᶜ) {i : Fin k} {j : Fin (2 * r i)} (hj : j.1 % 2 = 1) :
    .inr ⟨i, j⟩ ∈ S'ᶜ :=
  fun hS ↦ hS' hS ((mem_kOddReplaceBlack_inr X u v r _).mpr (Or.inl ⟨hu, Nat.odd_iff.mpr hj⟩))

private lemma walk_inr_hits {S' : Set (KOddV W r)} {i : Fin k} {m : Fin (2 * r i)}
    {y z : ↥(S'ᶜ)} (q : ((kOddReplace A u v r).induce S'ᶜ).Walk y z) {j : Fin (2 * r i)}
    (hy : y.1 = .inr ⟨i, j⟩)
    (hCond : (j.1 ≤ m.1 ∧ (∀ x ∈ q.support, x.1 ≠ .inl u) ∧
        ((∀ b, z.1 ≠ .inl b) → ∃ j₂ : Fin (2 * r i), z.1 = .inr ⟨i, j₂⟩ ∧ m.1 ≤ j₂.1)) ∨
      (m.1 ≤ j.1 ∧ (∀ x ∈ q.support, x.1 ≠ .inl v) ∧
        ((∀ b, z.1 ≠ .inl b) → ∃ j₂ : Fin (2 * r i), z.1 = .inr ⟨i, j₂⟩ ∧ j₂.1 ≤ m.1))) :
    ∃ x ∈ q.support, x.1 = .inr ⟨i, m⟩ := by
  induction q generalizing j with
  | @nil u₀ =>
    have hNotInl : ∀ b, u₀.1 ≠ .inl b := fun _ h ↦ by rw [hy] at h; cases h
    obtain ⟨j₂, hEq, hjOrd⟩ : ∃ j₂ : Fin (2 * r i), u₀.1 = .inr ⟨i, j₂⟩ ∧
        (j.1 ≤ m.1 ∧ m.1 ≤ j₂.1 ∨ m.1 ≤ j.1 ∧ j₂.1 ≤ m.1) := hCond.elim
      (fun ⟨h₁, _, hZ⟩ ↦ (hZ hNotInl).elim fun j₂ ⟨hEq, h₂⟩ ↦ ⟨j₂, hEq, Or.inl ⟨h₁, h₂⟩⟩)
      fun ⟨h₁, _, hZ⟩ ↦ (hZ hNotInl).elim fun j₂ ⟨hEq, h₂⟩ ↦ ⟨j₂, hEq, Or.inr ⟨h₁, h₂⟩⟩
    rw [hy] at hEq
    have hj' := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj hEq)).2)
    dsimp only at hj'
    exact ⟨u₀, Walk.start_mem_support _, by rw [hy, (Fin.ext (by omega) : j = m)]⟩
  | @cons _ p₂ _ hp₁₂ q' ih =>
    by_cases hm : j.1 = m.1
    · exact ⟨_, Walk.start_mem_support _, by rw [hy, (Fin.ext hm : j = m)]⟩
    · rcases hp₂Eq : p₂.1 with b | ⟨i', j'⟩
      · have h := SimpleGraph.induce_adj.mp hp₁₂; rw [hy, hp₂Eq, kOddReplace_adj_inr_inl] at h
        dsimp only at h; have := m.2
        have hp₂Mem : p₂ ∈ (Walk.cons hp₁₂ q').support :=
          Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q'.start_mem_support
        exact False.elim (hCond.elim
          (fun ⟨_, hU, _⟩ ↦ h.elim (fun h' ↦ hU p₂ hp₂Mem (hp₂Eq.trans (congrArg Sum.inl h'.1)))
            fun _ ↦ by omega)
          fun ⟨_, hV, _⟩ ↦ h.elim (fun _ ↦ by omega)
            fun h' ↦ hV p₂ hp₂Mem (hp₂Eq.trans (congrArg Sum.inl h'.1)))
      · have h := SimpleGraph.induce_adj.mp hp₁₂; rw [hy, hp₂Eq, kOddReplace_adj_inr_inr] at h
        dsimp only at h; obtain rfl := h.1
        have hSub : ∀ w : KOddV W r, (∀ x ∈ (Walk.cons hp₁₂ q').support, x.1 ≠ w) →
            ∀ x ∈ q'.support, x.1 ≠ w := fun _ H x hx ↦
          H x (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hx)
        obtain ⟨x, hxQ, hxEq⟩ := ih hp₂Eq (hCond.imp (fun ⟨_, hU, hZ⟩ ↦ ⟨by omega, hSub _ hU, hZ⟩)
          fun ⟨_, hV, hZ⟩ ↦ ⟨by omega, hSub _ hV, hZ⟩)
        exact ⟨x, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hxQ, hxEq⟩

private lemma exists_white_cutVertex_kOddReplace_no_inl (hu : u ∈ X) {S' : Set (KOddV W r)}
    (hS' : S' ⊆ (kOddReplaceBlack X u v r)ᶜ)
    {C' : ((kOddReplace A u v r).induce S'ᶜ).ConnectedComponent} (hCard : 2 ≤ C'.supp.ncard)
    (hNoInl : ∀ a (ha : .inl a ∈ S'ᶜ), ⟨.inl a, ha⟩ ∉ C'.supp) :
    WhiteCutAt (kOddReplace A u v r) (kOddReplaceBlack X u v r) S' C' := by
  classical
  obtain ⟨z₁, z₂, hz₁C, hz₂C, hzNe⟩ := (Set.one_lt_ncard_iff
    (Set.finite_of_ncard_ne_zero (by omega : C'.supp.ncard ≠ 0))).mp (by omega)
  obtain ⟨i₀, j₀, hz₁Eq⟩ : ∃ (i₀ : Fin k) (j₀ : Fin (2 * r i₀)), z₁.1 = .inr ⟨i₀, j₀⟩ :=
    match hz₁ : z₁.1 with
    | .inl a => False.elim (hNoInl a (hz₁ ▸ z₁.2) (mem_supp_of_val_eq hz₁C hz₁))
    | .inr ⟨i₀, j₀⟩ => ⟨i₀, j₀, rfl⟩
  have h₁C := mem_supp_of_val_eq hz₁C hz₁Eq
  have hSameI : ∀ {x y : ↥(S'ᶜ)} (q : ((kOddReplace A u v r).induce S'ᶜ).Walk x y),
      x ∈ C'.supp → ∀ {jx : Fin (2 * r i₀)}, x.1 = .inr ⟨i₀, jx⟩ →
      ∃ jy : Fin (2 * r i₀), y.1 = .inr ⟨i₀, jy⟩ := fun {x y} q ↦ by
    induction q with
    | nil => exact fun _ jx hEq ↦ ⟨jx, hEq⟩
    | @cons _ b _ hab _ ih =>
      intro hxC _ haEq; have hbC := C'.mem_supp_of_adj_mem_supp hxC hab
      rcases hbEq : b.1 with x' | ⟨i', j'⟩
      · exact False.elim (hNoInl x' (hbEq ▸ b.2) (mem_supp_of_val_eq hbC hbEq))
      · have h := SimpleGraph.induce_adj.mp hab; rw [haEq, hbEq, kOddReplace_adj_inr_inr] at h
        obtain rfl := h.1; exact ih hbC hbEq
  obtain ⟨j₂, hz₂Eq⟩ := let ⟨p⟩ := C'.reachable_of_mem_supp h₁C hz₂C; hSameI p h₁C rfl
  let J : Finset (Fin (2 * r i₀)) :=
    Finset.univ.filter fun j ↦ ∃ h : .inr ⟨i₀, j⟩ ∈ S'ᶜ, ⟨.inr ⟨i₀, j⟩, h⟩ ∈ C'.supp
  have hj₀J : j₀ ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁Eq ▸ z₁.2, h₁C⟩
  have hj₂J : j₂ ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂Eq ▸ z₂.2, mem_supp_of_val_eq hz₂C hz₂Eq⟩
  have hJne : J.Nonempty := ⟨j₀, hj₀J⟩; let jMin := J.min' hJne; let jMax := J.max' hJne
  obtain ⟨hMinS, hMinC⟩ := (Finset.mem_filter.mp (J.min'_mem hJne)).2
  obtain ⟨hMaxS, hMaxC⟩ := (Finset.mem_filter.mp (J.max'_mem hJne)).2
  have hMinMax : jMin.1 < jMax.1 := lt_of_le_of_ne (Finset.min'_le J jMax (J.max'_mem hJne))
    fun _ ↦ hzNe (Subtype.ext (by
      rw [hz₁Eq, hz₂Eq]; congr 2; have := Finset.min'_le J j₀ hj₀J
      have := Finset.le_max' J j₀ hj₀J; have := Finset.min'_le J j₂ hj₂J
      have := Finset.le_max' J j₂ hj₂J; exact Fin.ext (by omega)))
  have hjMinOdd : jMin.1 % 2 = 1 := by
    by_contra hMod; by_cases h0 : jMin.1 = 0
    · exact hNoInl u (fun hS ↦ hS' hS ((mem_kOddReplaceBlack_inl X u v r u).mpr hu))
        (C'.mem_supp_of_adj_mem_supp hMinC
          ((kOddReplace_adj_inr_inl A u v r ⟨i₀, jMin⟩ u).mpr (Or.inl ⟨rfl, h0⟩)))
    · have hLe := Finset.min'_le J ⟨jMin.1 - 1, by omega⟩ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, inr_mem_compl_S'_of_odd hu hS' (by dsimp; omega),
          C'.mem_supp_of_adj_mem_supp hMinC ((kOddReplace_adj_inr_inr A u v r _ _).mpr
            ⟨rfl, Or.inr (by dsimp; omega)⟩)⟩)
      change jMin.1 ≤ jMin.1 - 1 at hLe; omega
  have hjMaxOdd : jMax.1 % 2 = 1 := by
    by_contra hMod
    have hLe := Finset.le_max' J ⟨jMax.1 + 1, by have := jMax.2; omega⟩ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, inr_mem_compl_S'_of_odd hu hS' (by dsimp; omega),
        C'.mem_supp_of_adj_mem_supp hMaxC ((kOddReplace_adj_inr_inr A u v r _ _).mpr
          ⟨rfl, Or.inl rfl⟩)⟩)
    change jMax.1 + 1 ≤ jMax.1 at hLe; omega
  let jMid : Fin (2 * r i₀) := ⟨jMin.1 + 1, by have := jMax.2; omega⟩
  have hWalkMid : ∀ p : ((kOddReplace A u v r).induce S'ᶜ).Walk ⟨_, hMinS⟩ ⟨_, hMaxS⟩,
      ∃ z ∈ p.support, z.1 = .inr ⟨i₀, jMid⟩ := fun p ↦ walk_inr_hits p rfl
    (Or.inl ⟨Nat.le_succ _, fun x hx hEq ↦ hNoInl u (hEq ▸ x.2) (mem_supp_of_val_eq
      (mem_supp_of_mem_walk_support hMinC p hx) hEq),
      fun _ ↦ ⟨jMax, rfl, by dsimp [jMid]; omega⟩⟩)
  obtain ⟨p₀⟩ := C'.reachable_of_mem_supp hMinC hMaxC
  obtain ⟨zMid, hzMidP, hzMidEq⟩ := hWalkMid p₀
  exact ⟨.inr ⟨i₀, jMid⟩, inr_mem_compl_of_even hu (by dsimp [jMid]; omega), hzMidEq ▸ zMid.2,
    mem_supp_of_val_eq (mem_supp_of_mem_walk_support hMinC p₀ hzMidP) hzMidEq,
    not_preconnected_of_walk_mem hMinS hMinC (inr_val_ne (by dsimp [jMid]; omega)) hMaxS hMaxC
      (inr_val_ne (by dsimp [jMid]; omega)) hWalkMid⟩

private lemma exists_dropUntil_inr_to_inl {S' : Set (KOddV W r)} {z₁ z₂ : ↥(S'ᶜ)} {i : Fin k}
    {j : Fin (2 * r i)} {b : W} (hz₁ : z₁.1 = .inr ⟨i, j⟩) (hz₂ : z₂.1 = .inl b)
    (q : ((kOddReplace A u v r).induce S'ᶜ).Walk z₁ z₂) :
    ∃ (i₁ : Fin k) (j₁ : Fin (2 * r i₁)) (h₁ : .inr ⟨i₁, j₁⟩ ∈ S'ᶜ) (c : W) (hcS' : .inl c ∈ S'ᶜ)
      (q' : ((kOddReplace A u v r).induce S'ᶜ).Walk ⟨.inl c, hcS'⟩ z₂),
      ((c = u ∧ j₁.1 = 0) ∨ (c = v ∧ j₁.1 = 2 * r i₁ - 1)) ∧ ⟨.inr ⟨i₁, j₁⟩, h₁⟩ ∈ q.support ∧
      q'.length < q.length ∧ ∀ z ∈ q'.support, z ∈ q.support := by
  induction q generalizing i j with
  | nil => rw [hz₁] at hz₂; cases hz₂
  | @cons x y z hxy q₀ ih =>
    rcases hy : y.1 with c | ⟨i', j'⟩
    · have hadj := SimpleGraph.induce_adj.mp hxy; rw [hz₁, hy, kOddReplace_adj_inr_inl] at hadj
      dsimp only at hadj; have := j.2
      refine ⟨i, j, hz₁ ▸ x.2, c, hy ▸ y.2, q₀.copy (Subtype.ext hy) rfl,
        hadj.imp id fun ⟨hc, hj⟩ ↦ ⟨hc, by omega⟩, (Subtype.ext hz₁ :
          x = ⟨.inr ⟨i, j⟩, hz₁ ▸ x.2⟩) ▸ Walk.start_mem_support _, by simp, fun w hw ↦ by
        rw [Walk.support_copy] at hw; exact Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hw⟩
    · obtain ⟨i₁, j₁, h₁, c, hcS', q', hEdge, hSupp, hLen, hSub⟩ := ih hy hz₂
      exact ⟨i₁, j₁, h₁, c, hcS', q', hEdge, Walk.support_cons _ _ ▸
        List.mem_cons_of_mem _ hSupp, by simp; omega,
        fun w hw ↦ Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (hSub w hw)⟩

private lemma exists_walk_inl_of_kOddReplace {S' : Set (KOddV W r)} {S₀ T : Set W} :
    ∀ (n : ℕ) {a b : W} {ha : .inl a ∈ S'ᶜ} {hb : .inl b ∈ S'ᶜ} (ha₀ : a ∈ S₀ᶜ) (hb₀ : b ∈ S₀ᶜ)
      (p : ((kOddReplace A u v r).induce S'ᶜ).Walk ⟨.inl a, ha⟩ ⟨.inl b, hb⟩),
      p.length ≤ n → (∀ z ∈ p.support, ∀ x, z.1 = .inl x → x ∈ S₀ᶜ ∧ x ∉ T) →
      (A.Adj u v ∨ ∀ z ∈ p.support, z.1 ≠ .inl v) →
      ∃ q : (A.induce S₀ᶜ).Walk ⟨a, ha₀⟩ ⟨b, hb₀⟩, ∀ y ∈ q.support, y.1 ∉ T := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb ha₀ hb₀ p hpLen hpP hUV; cases p with
    | nil => exact ⟨.nil, fun y hy ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hy
        exact hy ▸ (hpP _ (Walk.start_mem_support _) a rfl).2⟩
    | @cons _ z₁ _ hAdj q =>
      have haT : a ∉ T := (hpP _ (Walk.start_mem_support _) a rfl).2
      have hqP : ∀ z ∈ q.support, ∀ x, z.1 = .inl x → x ∈ S₀ᶜ ∧ x ∉ T :=
        fun z hz x hx ↦ hpP z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz) x hx
      have hUVq : A.Adj u v ∨ ∀ z ∈ q.support, z.1 ≠ .inl v :=
        hUV.imp id fun hNo z hz ↦ hNo z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hz)
      rcases hz₁ : z₁.1 with c | ⟨i, j⟩
      · have h := SimpleGraph.induce_adj.mp hAdj; rw [hz₁, kOddReplace_adj_inl_inl] at h
        let q' : ((kOddReplace A u v r).induce S'ᶜ).Walk ⟨.inl c, hz₁ ▸ z₁.2⟩ ⟨.inl b, hb⟩ :=
          q.copy (Subtype.ext hz₁) rfl
        obtain ⟨q'', hq''⟩ := ih q'.length (by simp at hpLen; simp [q']; omega)
          (hqP z₁ q.start_mem_support c hz₁).1 hb₀ q' le_rfl
          (fun z hz ↦ by rw [Walk.support_copy] at hz; exact hqP z hz)
          (hUVq.imp id fun hNo z hz ↦ by rw [Walk.support_copy] at hz; exact hNo z hz)
        exact ⟨Walk.cons (SimpleGraph.induce_adj.mpr h.1) q'', fun y hy ↦ by
          rw [Walk.support_cons, List.mem_cons] at hy
          exact hy.elim (fun hEq ↦ hEq ▸ haT) (hq'' y)⟩
      · have h := SimpleGraph.induce_adj.mp hAdj; rw [hz₁, kOddReplace_adj_inl_inr] at h
        obtain ⟨_, _, _, c, _, q', hEdge, _, _, hq'Sub⟩ := exists_dropUntil_inr_to_inl hz₁ rfl q
        obtain ⟨hc₀, hcT⟩ := hqP _ (hq'Sub _ q'.start_mem_support) c rfl
        obtain ⟨q'', hq''⟩ := ih q'.length (by simp at hpLen; omega) hc₀ hb₀ q' le_rfl
          (fun z hz x hx ↦ hqP z (hq'Sub z hz) x hx)
          (hUVq.imp id fun hNo z hz ↦ hNo z (hq'Sub z hz))
        obtain ⟨rW, hrT⟩ : ∃ rW : (A.induce S₀ᶜ).Walk ⟨a, ha₀⟩ ⟨c, hc₀⟩,
            ∀ y ∈ rW.support, y.1 ∉ T := by
          have hOne : A.Adj a c → ∃ rW : (A.induce S₀ᶜ).Walk ⟨a, ha₀⟩ ⟨c, hc₀⟩,
              ∀ y ∈ rW.support, y.1 ∉ T := fun hac ↦
            ⟨Walk.cons (SimpleGraph.induce_adj.mpr hac) .nil, fun y hy ↦ by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hy; exact hy.elim (fun hEq ↦ hEq ▸ haT) fun hEq ↦ hEq ▸ hcT⟩
          have hNil : a = c → ∃ rW : (A.induce S₀ᶜ).Walk ⟨a, ha₀⟩ ⟨c, hc₀⟩,
              ∀ y ∈ rW.support, y.1 ∉ T := by
            rintro rfl; exact ⟨.nil, fun y hy ↦ by
              rw [Walk.support_nil, List.mem_singleton] at hy; exact hy ▸ haT⟩
          rcases h.imp And.left And.left with rfl | rfl <;>
            rcases hEdge.imp And.left And.left with rfl | rfl
          · exact hNil rfl
          · exact hOne (hUV.elim id fun hNo ↦ False.elim (hNo _ (Walk.support_cons _ _ ▸
              List.mem_cons_of_mem _ (hq'Sub _ q'.start_mem_support)) rfl))
          · exact hOne (hUV.elim (fun h ↦ h.symm) fun hNo ↦
              False.elim (hNo _ (Walk.start_mem_support _) rfl))
          · exact hNil rfl
        exact ⟨rW.append q'', fun y hy ↦ by
          rw [Walk.mem_support_append_iff] at hy; exact hy.elim (hrT y) (hq'' y)⟩

private lemma exists_white_cutVertex_kOddReplace_pullback (hIH : WhiteCutProp A X)
    (hu : u ∈ X) (huv : A.Adj u v) {S' : Set (KOddV W r)}
    {C' : ((kOddReplace A u v r).induce S'ᶜ).ConnectedComponent} {S₀ : Set W} (hS₀X : S₀ ⊆ Xᶜ)
    (hS₀_to_S' : ∀ {a : W}, a ∈ S₀ᶜ → .inl a ∈ S'ᶜ)
    (hAllS₀ : ∀ z ∈ C'.supp, ∀ a, z.1 = .inl a → a ∈ S₀ᶜ) {a₀ : W} (ha₀S₀ : a₀ ∈ S₀ᶜ)
    (ha₀C' : ⟨.inl a₀, hS₀_to_S' ha₀S₀⟩ ∈ C'.supp)
    (hCard₀ : 2 ≤ ((A.induce S₀ᶜ).connectedComponentMk ⟨a₀, ha₀S₀⟩).supp.ncard)
    (hStep : ∀ a b : ↥(S₀ᶜ), (A.induce S₀ᶜ).Adj a b → ⟨.inl a.1, hS₀_to_S' a.2⟩ ∈ C'.supp →
      ⟨.inl b.1, hS₀_to_S' b.2⟩ ∈ C'.supp)
    (hEdgeUV : (∀ z ∈ C'.supp, z.1 ≠ .inl v) ∨ a₀ = u) :
    WhiteCutAt (kOddReplace A u v r) (kOddReplaceBlack X u v r) S' C' := by
  classical
  let C₀ := (A.induce S₀ᶜ).connectedComponentMk ⟨a₀, ha₀S₀⟩
  have hFwd : ∀ {a : W} {haS₀ : a ∈ S₀ᶜ}, ⟨a, haS₀⟩ ∈ C₀.supp →
      ⟨.inl a, hS₀_to_S' haS₀⟩ ∈ C'.supp := fun {a haS₀} haC₀ ↦ by
    obtain ⟨q⟩ := C₀.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem haC₀
    have hW : ∀ {x y : ↥(S₀ᶜ)} (p : (A.induce S₀ᶜ).Walk x y),
        ⟨.inl x.1, hS₀_to_S' x.2⟩ ∈ C'.supp → ⟨.inl y.1, hS₀_to_S' y.2⟩ ∈ C'.supp := fun p ↦ by
      induction p with
      | nil => exact id
      | @cons a' b' _ hab' _ ih => exact fun h ↦ ih (hStep a' b' hab' h)
    exact hW q ha₀C'
  obtain ⟨w, hwX, hwS₀, hwC₀, hCut₀⟩ := hIH S₀ hS₀X C₀ hCard₀
  obtain ⟨x₀, y₀, hxw₀, hyw₀, hNotReach₀⟩ := exists_pair_not_reachable hCut₀
  obtain ⟨x, y, hxw, hyw, hNotReach⟩ : ∃ (x y : C₀.supp) (hxw : x.1.1 ≠ w) (hyw : y.1.1 ≠ w),
      ¬ (C₀.toSimpleGraph.induce {z : C₀.supp | z.1.1 ≠ w}).Reachable ⟨x, hxw⟩ ⟨y, hyw⟩ := by
    rcases hEdgeUV with _ | ha₀u
    · exact ⟨x₀, y₀, hxw₀, hyw₀, hNotReach₀⟩
    · let a₀_s : C₀.supp := ⟨⟨a₀, ha₀S₀⟩, ConnectedComponent.connectedComponentMk_mem⟩
      have ha₀w : a₀ ≠ w := ha₀u ▸ fun hEq ↦ hwX (hEq ▸ hu)
      exact if hAX : (C₀.toSimpleGraph.induce {z : C₀.supp | z.1.1 ≠ w}).Reachable
          ⟨a₀_s, ha₀w⟩ ⟨x₀, hxw₀⟩
        then ⟨a₀_s, y₀, ha₀w, hyw₀, fun hAY ↦ hNotReach₀ (hAX.symm.trans hAY)⟩
        else ⟨a₀_s, x₀, ha₀w, hxw₀, hAX⟩
  have hwC' := hFwd hwC₀; have hxC' := hFwd x.2; have hyC' := hFwd y.2
  refine ⟨.inl w, by simpa [mem_kOddReplaceBlack_inl] using hwX, hS₀_to_S' hwS₀, hwC',
    not_preconnected_of_walk_mem (hS₀_to_S' x.1.2) hxC' (fun h ↦ hxw (Sum.inl.inj h))
      (hS₀_to_S' y.1.2) hyC' (fun h ↦ hyw (Sum.inl.inj h)) fun p ↦
    Classical.byContradiction fun hNo ↦ by
      obtain ⟨q, hq⟩ := exists_walk_inl_of_kOddReplace (T := {w}) p.length x.1.2 y.1.2 p le_rfl
        (fun z hz a haEq ↦ ⟨hAllS₀ z (mem_supp_of_mem_walk_support hxC' p hz) a haEq,
          fun haW ↦ hNo ⟨z, hz, haEq.trans (congrArg Sum.inl (Set.mem_singleton_iff.mp haW))⟩⟩)
        (hEdgeUV.elim (fun hNoV ↦ Or.inr fun z hz ↦
          hNoV z (mem_supp_of_mem_walk_support hxC' p hz)) fun _ ↦ Or.inl huv)
      exact hNotReach (walk_to_cut_reachable q x.2
        fun z hz hzw ↦ hq z hz (Set.mem_singleton_iff.mpr hzw)).2⟩

private lemma exists_white_cutVertex_kOddReplace_case_b [Finite W] (hIH : WhiteCutProp A X)
    (huv : A.Adj u v) (hu : u ∈ X) (hv : v ∈ Xᶜ) {S' : Set (KOddV W r)}
    (hS' : S' ⊆ (kOddReplaceBlack X u v r)ᶜ)
    {C' : ((kOddReplace A u v r).induce S'ᶜ).ConnectedComponent} (hCard : 2 ≤ C'.supp.ncard)
    (huS' : .inl u ∈ S'ᶜ) (huC' : ⟨.inl u, huS'⟩ ∈ C'.supp)
    (hNoV : ¬ ∃ h : .inl v ∈ S'ᶜ, ⟨.inl v, h⟩ ∈ C'.supp) :
    WhiteCutAt (kOddReplace A u v r) (kOddReplaceBlack X u v r) S' C' := by
  classical
  let S₁ : Set W := insert v {a | a ∈ Xᶜ ∧ .inl a ∈ S'}
  have hS₁X : S₁ ⊆ Xᶜ := Set.insert_subset hv fun _ h ↦ h.1
  have hS_iff := mem_compl_pullback_iff hS'; have huvNe : u ≠ v := fun hEq ↦ hv (hEq ▸ hu)
  have huS₁ : u ∈ S₁ᶜ := fun h ↦ h.elim huvNe (fun hMem ↦ (hS_iff u).mpr huS' hMem)
  let C₁ := (A.induce S₁ᶜ).connectedComponentMk ⟨u, huS₁⟩
  have hAllS₁ : ∀ z ∈ C'.supp, ∀ a, z.1 = .inl a → a ∈ S₁ᶜ := fun z hzC' a haEq ↦ by
    rintro (rfl | haS)
    · exact hNoV ⟨haEq ▸ z.2, mem_supp_of_val_eq hzC' haEq⟩
    · exact (hS_iff a).mpr (haEq ▸ z.2) haS
  by_cases hCard₁ : 2 ≤ C₁.supp.ncard
  · refine exists_white_cutVertex_kOddReplace_pullback hIH hu huv hS₁X
      (fun ha ↦ (hS_iff _).mp (fun h ↦ ha (Set.mem_insert_of_mem v h))) hAllS₁ huS₁ huC'
      hCard₁ (fun a b hab haC' ↦ ?_)
      (Or.inl fun z hz hEq ↦ hNoV ⟨hEq ▸ z.2, mem_supp_of_val_eq hz hEq⟩)
    exact C'.mem_supp_of_adj_mem_supp haC' ((kOddReplace_adj_inl_inl A u v r a.1 b.1).mpr
      ⟨hab, Or.inl fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
        (fun ⟨_, hbv⟩ ↦ b.2 (hbv ▸ Set.mem_insert v _))
        fun ⟨hav, _⟩ ↦ a.2 (hav ▸ Set.mem_insert v _)⟩)
  · have hOnlyU : ∀ a (ha : .inl a ∈ S'ᶜ), ⟨.inl a, ha⟩ ∈ C'.supp → a = u := fun a _ haC' ↦
      have haS₁ := hAllS₁ _ haC' a rfl; let ⟨p⟩ := C'.reachable_of_mem_supp huC' haC'
      let ⟨q, _⟩ := exists_walk_inl_of_kOddReplace (T := ∅) p.length huS₁ haS₁ p le_rfl
        (fun z hz x hx ↦ ⟨hAllS₁ z (mem_supp_of_mem_walk_support huC' p hz) x hx,
          Set.notMem_empty _⟩) (Or.inr fun z hz hEq ↦ hNoV ⟨hEq ▸ z.2,
          mem_supp_of_val_eq (mem_supp_of_mem_walk_support huC' p hz) hEq⟩)
      Classical.byContradiction fun hau ↦ hCard₁ ((Set.one_lt_ncard_iff (Set.toFinite _)).mpr
        ⟨⟨u, huS₁⟩, ⟨a, haS₁⟩, ConnectedComponent.connectedComponentMk_mem,
          (C₁.mem_supp_iff _).mpr (ConnectedComponent.sound ⟨q⟩).symm,
          fun h ↦ hau (congrArg Subtype.val h).symm⟩)
    obtain ⟨z, hzC', hzNe⟩ : ∃ z ∈ C'.supp, z ≠ ⟨.inl u, huS'⟩ :=
      let ⟨z₁, z₂, hz₁C', hz₂C', hzNe⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (by omega)
      if h1 : z₁ = ⟨.inl u, huS'⟩ then ⟨z₂, hz₂C', (hzNe <| h1.trans ·.symm)⟩ else ⟨z₁, hz₁C', h1⟩
    obtain ⟨i, j, hzEq⟩ : ∃ (i : Fin k) (j : Fin (2 * r i)), z.1 = .inr ⟨i, j⟩ :=
      match hz : z.1 with
      | .inl a => False.elim (hzNe (Subtype.ext (hz.trans
          (congrArg Sum.inl (hOnlyU a (hz ▸ z.2) (mem_supp_of_val_eq hzC' hz))))))
      | .inr ⟨i, j⟩ => ⟨i, j, rfl⟩
    obtain ⟨p⟩ := C'.reachable_of_mem_supp hzC' huC'
    obtain ⟨i₁, j₁, h₁, c, hcS', q', hEdge, hj₁P, _, _⟩ := exists_dropUntil_inr_to_inl hzEq rfl p
    have hcU : c = u := hOnlyU c hcS' ((C'.mem_supp_iff _).mpr
      ((ConnectedComponent.sound ⟨q'⟩).trans ((C'.mem_supp_iff _).mp huC')))
    have hj₀ : j₁.1 = 0 :=
      hEdge.elim And.right fun ⟨hcv, _⟩ ↦ False.elim (huvNe (hcU.symm.trans hcv))
    have := j₁.2; have h₀C : ⟨.inr ⟨i₁, j₁⟩, h₁⟩ ∈ C'.supp :=
      mem_supp_of_mem_walk_support hzC' p hj₁P
    have hbS : .inr ⟨i₁, ⟨1, by omega⟩⟩ ∈ S'ᶜ := inr_mem_compl_S'_of_odd hu hS' rfl
    have hbC : (⟨.inr ⟨i₁, ⟨1, by omega⟩⟩, hbS⟩ : ↥(S'ᶜ)) ∈ C'.supp := C'.mem_supp_of_adj_mem_supp
      h₀C ((kOddReplace_adj_inr_inr A u v r _ _).mpr ⟨rfl, Or.inl (by dsimp; omega)⟩)
    exact ⟨.inr ⟨i₁, j₁⟩, inr_mem_compl_of_even hu (by omega), h₁, h₀C,
      not_preconnected_of_walk_mem hbS hbC (inr_val_ne (by dsimp; omega)) huS' huC'
        (fun hEq ↦ by cases hEq) fun q ↦ walk_inr_hits q rfl (Or.inr ⟨by dsimp; omega,
          fun x hx hEq ↦ hNoV ⟨hEq ▸ x.2, mem_supp_of_val_eq
            (mem_supp_of_mem_walk_support hbC q hx) hEq⟩, fun hNe ↦ False.elim (hNe u rfl)⟩)⟩

private lemma exists_white_cutVertex_kOddReplace_case_c (hk : 2 ≤ k) (huv : A.Adj u v)
    (hu : u ∈ X) (hv : v ∈ Xᶜ) {S' : Set (KOddV W r)} (hS' : S' ⊆ (kOddReplaceBlack X u v r)ᶜ)
    {C' : ((kOddReplace A u v r).induce S'ᶜ).ConnectedComponent}
    (huS' : .inl u ∈ S'ᶜ) (hNoU : ⟨.inl u, huS'⟩ ∉ C'.supp)
    (hvS' : .inl v ∈ S'ᶜ) (hvC' : ⟨.inl v, hvS'⟩ ∈ C'.supp) :
    WhiteCutAt (kOddReplace A u v r) (kOddReplaceBlack X u v r) S' C' := by
  have hrPos : ∀ i : Fin k, 0 < r i := fun i ↦ by
    by_contra hr₀; exact hNoU (C'.mem_supp_of_adj_mem_supp hvC'
      ((kOddReplace_adj_inl_inl A u v r v u).mpr ⟨huv.symm, Or.inr ⟨i, by omega⟩⟩))
  have hLast : ∀ i : Fin k, ∃ hS : .inr ⟨i, ⟨2 * r i - 1, by have := hrPos i; omega⟩⟩ ∈ S'ᶜ,
      ⟨.inr ⟨i, ⟨2 * r i - 1, by have := hrPos i; omega⟩⟩, hS⟩ ∈ C'.supp := fun i ↦
    ⟨inr_mem_compl_S'_of_odd hu hS' (by have := hrPos i; dsimp; omega),
      C'.mem_supp_of_adj_mem_supp hvC' ((kOddReplace_adj_inl_inr A u v r v _).mpr
        (Or.inr ⟨rfl, by have := hrPos i; dsimp; omega⟩))⟩
  by_cases hPen : ∃ i : Fin k, .inr ⟨i, ⟨2 * r i - 2, by have := hrPos i; omega⟩⟩ ∈ S'ᶜ
  · obtain ⟨i, hwS'⟩ := hPen; have hiPos := hrPos i
    let w : KOddV W r := .inr ⟨i, ⟨2 * r i - 2, by omega⟩⟩; obtain ⟨hLastS, hLastC⟩ := hLast i
    have hwC' : ⟨w, hwS'⟩ ∈ C'.supp := C'.mem_supp_of_adj_mem_supp hLastC
      ((kOddReplace_adj_inr_inr A u v r _ _).mpr ⟨rfl, Or.inr (by dsimp [w]; omega)⟩ :
        ((kOddReplace A u v r).induce S'ᶜ).Adj ⟨_, hLastS⟩ ⟨w, hwS'⟩)
    have hrGe2 : 2 ≤ r i := Classical.byContradiction fun _ ↦ hNoU (C'.mem_supp_of_adj_mem_supp
      hwC' ((kOddReplace_adj_inr_inl A u v r _ u).mpr (Or.inl ⟨rfl, by dsimp [w]; omega⟩)))
    have haS' := inr_mem_compl_S'_of_odd hu hS' (i := i) (j := ⟨2 * r i - 3, by omega⟩)
      (by dsimp; omega)
    have haC' : (⟨.inr ⟨i, ⟨2 * r i - 3, by omega⟩⟩, haS'⟩ : ↥(S'ᶜ)) ∈ C'.supp :=
      C'.mem_supp_of_adj_mem_supp hwC' ((kOddReplace_adj_inr_inr A u v r _ _).mpr
        ⟨rfl, Or.inr (by dsimp [w]; omega)⟩ :
        ((kOddReplace A u v r).induce S'ᶜ).Adj ⟨w, hwS'⟩ ⟨_, haS'⟩)
    exact ⟨w, inr_mem_compl_of_even hu (by dsimp [w]; omega), hwS', hwC',
      not_preconnected_of_walk_mem haS' haC' (inr_val_ne (by dsimp [w]; omega)) hvS' hvC'
        (fun hEq ↦ by dsimp [w] at hEq; cases hEq) fun q ↦ walk_inr_hits q rfl
          (Or.inl ⟨by dsimp; omega, fun x hx hEq ↦
            hNoU (mem_supp_of_val_eq (mem_supp_of_mem_walk_support haC' q hx) hEq),
            fun hNe ↦ False.elim (hNe v rfl)⟩)⟩
  · push Not at hPen; let i₀ : Fin k := ⟨0, by omega⟩; let i₁ : Fin k := ⟨1, by omega⟩
    obtain ⟨hS₀, hC₀⟩ := hLast i₀; obtain ⟨hS₁, hC₁⟩ := hLast i₁
    refine ⟨.inl v, by simpa [mem_kOddReplaceBlack_inl] using hv, hvS', hvC',
      not_preconnected_of_walk_mem hS₀ hC₀ (fun hEq ↦ by cases hEq) hS₁ hC₁
        (fun hEq ↦ by cases hEq) fun q ↦ ?_⟩
    exact (show ∀ {x y : ↥(S'ᶜ)} (q₀ : ((kOddReplace A u v r).induce S'ᶜ).Walk x y),
        x.1 = .inr ⟨i₀, ⟨2 * r i₀ - 1, by have := hrPos i₀; omega⟩⟩ →
        y.1 = .inr ⟨i₁, ⟨2 * r i₁ - 1, by have := hrPos i₁; omega⟩⟩ →
        ∃ z ∈ q₀.support, z.1 = .inl v from fun {x y} q₀ hxEq hyEq ↦ by
      cases q₀ with
      | nil => have := congrArg Fin.val (Sigma.ext_iff.mp (Sum.inr.inj (hxEq.symm.trans hyEq))).1
               dsimp [i₀, i₁] at this; omega
      | @cons _ p₂ _ hp₁₂ q' =>
        refine ⟨p₂, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ q'.start_mem_support, ?_⟩
        rcases hp₂Eq : p₂.1 with b | ⟨i', j'⟩
        · have h := SimpleGraph.induce_adj.mp hp₁₂; rw [hxEq, hp₂Eq, kOddReplace_adj_inr_inl] at h
          exact h.elim (fun h' ↦ by have := hrPos i₀; dsimp at h'; omega)
            fun h' ↦ congrArg Sum.inl h'.1
        · have h := SimpleGraph.induce_adj.mp hp₁₂; rw [hxEq, hp₂Eq, kOddReplace_adj_inr_inr] at h
          dsimp only at h; obtain ⟨rfl, _⟩ := h; have := j'.2
          exact False.elim (hPen i₀ ((Fin.ext (by dsimp only; have := hrPos i₀; omega) :
            j' = ⟨2 * r i₀ - 2, by have := hrPos i₀; omega⟩) ▸ hp₂Eq ▸ p₂.2))) q rfl rfl

private lemma exists_white_cutVertex_of_kOddReplace_of_mem [Finite W] (hIH : WhiteCutProp A X)
    (huv : A.Adj u v) (hk : 2 ≤ k) (hu : u ∈ X) (hv : v ∈ Xᶜ) :
    WhiteCutProp (kOddReplace A u v r) (kOddReplaceBlack X u v r) := by
  intro S' hS' C' hCard
  by_cases hInl : ∃ (a₀ : W) (ha₀ : .inl a₀ ∈ S'ᶜ), ⟨.inl a₀, ha₀⟩ ∈ C'.supp
  · obtain ⟨a₀, ha₀S', ha₀C'⟩ := hInl
    have huS' : .inl u ∈ S'ᶜ := fun hS ↦ (hS' hS) ((mem_kOddReplaceBlack_inl X u v r u).mpr hu)
    let S : Set W := {a | a ∈ Xᶜ ∧ .inl a ∈ S'}
    have hSX : S ⊆ Xᶜ := fun _ h ↦ h.1; have hS_iff := mem_compl_pullback_iff hS'
    by_cases huC' : (⟨.inl u, huS'⟩ : ↥(S'ᶜ)) ∈ C'.supp
    · by_cases hvC' : ∃ hvS' : .inl v ∈ S'ᶜ, ⟨.inl v, hvS'⟩ ∈ C'.supp
      · obtain ⟨hvS', hvC''⟩ := hvC'
        have huS : u ∈ Sᶜ := (hS_iff u).mpr huS'; have hvS : v ∈ Sᶜ := (hS_iff v).mpr hvS'
        let C₀ := (A.induce Sᶜ).connectedComponentMk ⟨u, huS⟩
        have hCard₀ : 2 ≤ C₀.supp.ncard := (Set.one_lt_ncard_iff (Set.toFinite C₀.supp)).mpr
          ⟨⟨u, huS⟩, ⟨v, hvS⟩, ConnectedComponent.connectedComponentMk_mem,
            C₀.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem
              (SimpleGraph.induce_adj.mpr huv), fun hEq ↦ huv.ne (congrArg Subtype.val hEq)⟩
        have hReachUV := C'.reachable_of_mem_supp huC' hvC''
        refine exists_white_cutVertex_kOddReplace_pullback hIH hu huv hSX
          (fun ha ↦ (hS_iff _).mp ha) (fun z _ a haEq ↦ (hS_iff a).mpr (haEq ▸ z.2))
          huS huC' hCard₀ (fun ⟨a, ha⟩ ⟨b, hb⟩ hab haC' ↦ (C'.mem_supp_iff _).mpr ?_)
          (Or.inr rfl)
        refine (ConnectedComponent.sound ?_).symm.trans ((C'.mem_supp_iff _).mp haC')
        by_cases hEq : s(a, b) = s(u, v)
        · exact (Sym2.eq_iff.mp hEq).elim (fun ⟨_, _⟩ ↦ by subst_vars; exact hReachUV)
            fun ⟨_, _⟩ ↦ by subst_vars; exact hReachUV.symm
        · exact Adj.reachable ((kOddReplace_adj_inl_inl A u v r a b).mpr ⟨hab, Or.inl hEq⟩)
      · exact exists_white_cutVertex_kOddReplace_case_b hIH huv hu hv hS' hCard huS' huC' hvC'
    · by_cases hvC' : ∃ hvS' : .inl v ∈ S'ᶜ, ⟨.inl v, hvS'⟩ ∈ C'.supp
      · exact exists_white_cutVertex_kOddReplace_case_c hk huv hu hv hS' huS' huC' hvC'.1 hvC'.2
      · let C₀ := (A.induce Sᶜ).connectedComponentMk ⟨a₀, (hS_iff a₀).mpr ha₀S'⟩
        have hNoV : ∀ z ∈ C'.supp, z.1 ≠ .inl v :=
          fun z hz hEq ↦ hvC' ⟨hEq ▸ z.2, mem_supp_of_val_eq hz hEq⟩
        have hBwd : ∀ {z : ↥(S'ᶜ)}, z ∈ C'.supp →
            ∃ (a : W) (haS : a ∈ Sᶜ), z.1 = .inl a ∧ ⟨a, haS⟩ ∈ C₀.supp := fun {z} hzC' ↦ by
          rcases h : z.1 with a | ⟨i, j⟩
          · have haS : a ∈ Sᶜ := (hS_iff a).mpr (h ▸ z.2)
            obtain ⟨p⟩ := C'.reachable_of_mem_supp ha₀C' (mem_supp_of_val_eq hzC' h)
            obtain ⟨q, _⟩ := exists_walk_inl_of_kOddReplace (T := ∅) p.length
              ((hS_iff a₀).mpr ha₀S') haS p le_rfl
              (fun w hw x hx ↦ ⟨(hS_iff x).mpr (hx ▸ w.2), Set.notMem_empty _⟩)
              (Or.inr fun w hw ↦ hNoV w (mem_supp_of_mem_walk_support ha₀C' p hw))
            exact ⟨a, haS, rfl, (C₀.mem_supp_iff _).mpr (ConnectedComponent.sound ⟨q⟩).symm⟩
          · obtain ⟨p⟩ := C'.reachable_of_mem_supp hzC' ha₀C'
            obtain ⟨_, _, _, c, hcS', q', hEdge, _, _, _⟩ := exists_dropUntil_inr_to_inl h rfl p
            have hcC' : ⟨.inl c, hcS'⟩ ∈ C'.supp := (C'.mem_supp_iff _).mpr
              ((ConnectedComponent.sound ⟨q'⟩).trans ((C'.mem_supp_iff _).mp ha₀C'))
            exact False.elim ((hEdge.imp And.left And.left).elim
              (fun h ↦ huC' (mem_supp_of_val_eq hcC' (congrArg Sum.inl h)))
              fun h ↦ hvC' ⟨h ▸ hcS', mem_supp_of_val_eq hcC' (congrArg Sum.inl h)⟩)
        have hCard₀ : 2 ≤ C₀.supp.ncard := by
          obtain ⟨z₁, z₂, hz₁C', hz₂C', hzNe⟩ :=
            (Set.one_lt_ncard_iff (Set.toFinite C'.supp)).mp (by omega)
          obtain ⟨a₁, ha₁S, ha₁Eq, ha₁C₀⟩ := hBwd hz₁C'
          obtain ⟨a₂, ha₂S, ha₂Eq, ha₂C₀⟩ := hBwd hz₂C'
          exact (Set.one_lt_ncard_iff (Set.toFinite C₀.supp)).mpr ⟨⟨a₁, ha₁S⟩, ⟨a₂, ha₂S⟩,
            ha₁C₀, ha₂C₀, fun hEq ↦ hzNe (Subtype.ext (ha₁Eq.trans
              ((congrArg (fun x : ↥(Sᶜ) ↦ Sum.inl x.1) hEq).trans ha₂Eq.symm)))⟩
        refine exists_white_cutVertex_kOddReplace_pullback hIH hu huv hSX
          (fun ha ↦ (hS_iff _).mp ha) (fun z _ a haEq ↦ (hS_iff a).mpr (haEq ▸ z.2))
          ((hS_iff a₀).mpr ha₀S') ha₀C' hCard₀ (fun a b hab haC' ↦ ?_) (Or.inl hNoV)
        exact C'.mem_supp_of_adj_mem_supp haC' ((kOddReplace_adj_inl_inl A u v r a.1 b.1).mpr
          ⟨hab, Or.inl fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
            (fun ⟨hau, _⟩ ↦ huC' (mem_supp_of_val_eq haC' (congrArg Sum.inl hau)))
            fun ⟨hav, _⟩ ↦ hNoV _ haC' (congrArg Sum.inl hav)⟩)
  · push Not at hInl; exact exists_white_cutVertex_kOddReplace_no_inl hu hS' hCard hInl

private lemma exists_white_cutVertex_of_kOddReplace [Finite W] (hBip : A.IsBipartiteWith X Xᶜ)
    (hIH : WhiteCutProp A X) (huv : A.Adj u v) (hk : 2 ≤ k) :
    WhiteCutProp (kOddReplace A u v r) (kOddReplaceBlack X u v r) := by
  by_cases hu : u ∈ X
  · exact exists_white_cutVertex_of_kOddReplace_of_mem hIH huv hk hu
      ((hBip.2 huv).elim And.right fun h ↦ False.elim (h.1 hu))
  · have hv : v ∈ X := (hBip.2 huv).elim (fun h ↦ False.elim (hu h.1)) And.right
    intro S' hS' C' hCard
    rw [← image_kOddReplaceSwapIso_kOddReplaceBlack hBip huv.symm r] at hS' ⊢
    exact exists_white_cutVertex_of_iso (kOddReplaceSwapIso A v u r)
      (exists_white_cutVertex_of_kOddReplace_of_mem hIH huv.symm hk hv hu) S' hS' C' hCard

end KOddCut
/-! ### 4. Main Theorems: White Cut-Vertices, Staller Strategy, and Atomic Criticality -/
section MainTheorems

private lemma exists_white_cutVertex_aux {W : Type u} {A : SimpleGraph W} {X : Set W}
    (hA : InClassA A X) : ∀ [Finite W], WhiteCutProp A X := by
  induction hA with
  | of_inClassS hS => intro _; exact exists_white_cutVertex_of_inClassS hS
  | @iso W W' A A' X _ e ih =>
    intro _; have hFinW : Finite W := Finite.of_equiv W' e.toEquiv.symm
    exact exists_white_cutVertex_of_iso e (@ih hFinW)
  | @kOddReplace W A X u v k r hA huv hk _ ih =>
    intro _; have hFinW : Finite W := Finite.of_injective (Sum.inl : W → KOddV W r)
      Sum.inl_injective
    exact exists_white_cutVertex_of_kOddReplace hA.isBipartiteWith (@ih hFinW) huv hk

/-- Every nontrivial connected component `C` of `A - S` (`(A, X) ∈ 𝒜`, `S ⊆ Xᶜ`) contains a
white cut-vertex `w ∈ Xᶜ`. -/
theorem InClassA.exists_white_cutVertex_of_induce {W : Type u} [Finite W] {A : SimpleGraph W}
    {X : Set W} (hA : InClassA A X) {S : Set W} (hSX : S ⊆ Xᶜ)
    (C : (A.induce Sᶜ).ConnectedComponent) (hCard : 2 ≤ C.supp.ncard) :
    ∃ (w : W), w ∈ Xᶜ ∧ ∃ (hwS : w ∈ Sᶜ), ⟨w, hwS⟩ ∈ C.supp ∧
      ¬ (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Preconnected :=
  exists_white_cutVertex_aux hA S hSX C hCard
private lemma walk_insert_to_cut {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {w : V} {x y : ↥(insert w S)ᶜ}
    (p : (G.induce (insert w S)ᶜ).Walk x y) (hxS : x.1 ∈ Sᶜ) (hxC : ⟨x.1, hxS⟩ ∈ C.supp)
    (hxw : x.1 ≠ w) : ∃ (hyS : y.1 ∈ Sᶜ) (hyC : ⟨y.1, hyS⟩ ∈ C.supp) (hyw : y.1 ≠ w),
      (C.toSimpleGraph.induce {z : C.supp | z.1.1 ≠ w}).Reachable
        ⟨⟨⟨x.1, hxS⟩, hxC⟩, hxw⟩ ⟨⟨⟨y.1, hyS⟩, hyC⟩, hyw⟩ := by
  let f : G.induce (insert w S)ᶜ →g G.induce Sᶜ :=
    ⟨fun z ↦ ⟨z.1, fun h ↦ z.2 (Set.mem_insert_of_mem w h)⟩, id⟩
  obtain ⟨hyC, hR⟩ := walk_to_cut_reachable (p.map f) hxC fun z hz hEq ↦ by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hz)
    exact u.2 (hEq.symm ▸ Set.mem_insert w S)
  exact ⟨(f y).2, hyC, fun hEq ↦ y.2 (hEq.symm ▸ Set.mem_insert w S), hR⟩
private lemma stallerWinsFrom_of_induce_component {W : Type u} [Finite W] {A : SimpleGraph W}
    {X : Set W} (hA : InClassA A X) :
    ∀ (n : ℕ) {S Dom : Set W}, S ⊆ Xᶜ → ∀ C : (A.induce Sᶜ).ConnectedComponent,
      (∀ z ∈ C.supp, z.1 ∉ Dom) → C.supp.ncard = n → StallerWinsFrom A Xᶜ S Dom := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S Dom hSX C hDom hCard; have hNe := C.nonempty_supp
    have hPos : 0 < C.supp.ncard := (Set.ncard_pos (Set.toFinite C.supp)).mpr hNe
    by_cases hOne : C.supp.ncard = 1
    · obtain ⟨⟨v, hvS⟩, hvC⟩ := hNe
      have hAdjInS : ∀ {y : W}, A.Adj v y → y ∈ S := fun {y} hvy ↦
          Classical.byContradiction fun hyS ↦ by
        have := (Set.one_lt_ncard_iff (Set.toFinite C.supp)).mpr ⟨⟨v, hvS⟩, ⟨y, hyS⟩, hvC,
          C.mem_supp_of_adj_mem_supp hvC hvy, fun hEq ↦ hvy.ne (congrArg Subtype.val hEq)⟩; omega
      have hvX : v ∈ X := Classical.byContradiction fun hvNot ↦ by
        obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp
          (by have := hA.deg_ge_two_white v hvNot; omega : 0 < (A.neighborSet v).ncard)
        exact hSX (hAdjInS hy)
          ((hA.isBipartiteWith.2 hy).elim (fun h ↦ False.elim (hvNot h.1)) And.right)
      refine StallerWinsFrom.now v ⟨Set.mem_univ v, fun h ↦ h.elim hvS (hDom ⟨v, hvS⟩ hvC)⟩
        (not_not.mpr hvX) fun y hy ↦ (A.mem_closedNeighborSet v y).mp hy |>.elim
          (fun h ↦ h ▸ Set.mem_insert v S) fun hvy ↦ Set.mem_insert_of_mem v (hAdjInS hvy)
    · obtain ⟨w, hwX, hwS, hwC, hCut⟩ := hA.exists_white_cutVertex_of_induce hSX C (by omega)
      obtain ⟨x₀, y₀, hxw, hyw, hNotReach⟩ := exists_pair_not_reachable hCut
      let S' := insert w S; have hS'X : S' ⊆ Xᶜ := Set.insert_subset hwX hSX
      have hxS' : x₀.1.1 ∈ S'ᶜ := fun h ↦ h.elim hxw x₀.1.2
      have hyS' : y₀.1.1 ∈ S'ᶜ := fun h ↦ h.elim hyw y₀.1.2
      let Cx := (A.induce S'ᶜ).connectedComponentMk ⟨x₀.1.1, hxS'⟩
      let Cy := (A.induce S'ᶜ).connectedComponentMk ⟨y₀.1.1, hyS'⟩
      have hSubC : ∀ (C' : (A.induce S'ᶜ).ConnectedComponent) {a₀ : C.supp} (ha₀w : a₀.1.1 ≠ w)
          (ha₀S' : a₀.1.1 ∈ S'ᶜ), ⟨a₀.1.1, ha₀S'⟩ ∈ C'.supp →
          (∀ z ∈ C'.supp, ⟨z.1, fun h ↦ z.2 (Set.mem_insert_of_mem w h)⟩ ∈ C.supp ∧ z.1 ≠ w) ∧
          C'.supp.ncard < C.supp.ncard := fun C' a₀ ha₀w ha₀S' ha₀C' ↦ by
        have hWalkC : ∀ z ∈ C'.supp, ⟨z.1, fun h ↦ z.2 (Set.mem_insert_of_mem w h)⟩ ∈ C.supp ∧
            z.1 ≠ w := fun z hz ↦ let ⟨p⟩ := C'.reachable_of_mem_supp ha₀C' hz
          let ⟨_, hzC, hzw, _⟩ := walk_insert_to_cut p a₀.1.2 a₀.2 ha₀w; ⟨hzC, hzw⟩
        refine ⟨hWalkC, lt_of_le_of_lt (b := (C.supp \ {⟨w, hwS⟩}).ncard)
          (Set.ncard_le_ncard_of_injOn (fun z ↦ ⟨z.1, fun h ↦ z.2 (Set.mem_insert_of_mem w h)⟩)
            (fun z hz ↦ ⟨(hWalkC z hz).1, fun hEq ↦ (hWalkC z hz).2 (congrArg Subtype.val hEq)⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : ↥(Sᶜ) ↦ x.1) h)) (Set.toFinite _)) ?_⟩
        have := Set.ncard_sdiff_singleton_add_one hwC (Set.toFinite C.supp); omega
      obtain ⟨hSubCx, hLtCx⟩ := hSubC Cx hxw hxS' ConnectedComponent.connectedComponentMk_mem
      obtain ⟨hSubCy, hLtCy⟩ := hSubC Cy hyw hyS' ConnectedComponent.connectedComponentMk_mem
      refine StallerWinsFrom.step w ⟨Set.mem_univ w, fun h ↦ h.elim hwS (hDom ⟨w, hwS⟩ hwC)⟩
        ⟨x₀.1.1, Set.mem_univ _, fun h ↦ h.elim hxS' (hDom x₀.1 x₀.2)⟩ fun d _ ↦ ?_
      have hWin : ∀ (C' : (A.induce S'ᶜ).ConnectedComponent), C'.supp.ncard < C.supp.ncard →
          (∀ z ∈ C'.supp, ⟨z.1, fun h ↦ z.2 (Set.mem_insert_of_mem w h)⟩ ∈ C.supp ∧ z.1 ≠ w) →
          (¬ ∃ hdS' : d ∈ S'ᶜ, ⟨d, hdS'⟩ ∈ C'.supp) → StallerWinsFrom A Xᶜ S' (insert d Dom) :=
        fun C' hLt hSub hMiss ↦ ih C'.supp.ncard (hCard ▸ hLt) hS'X C' (fun z hz hMem ↦
          hMem.elim (fun hEq ↦ hMiss ⟨hEq ▸ z.2, hEq ▸ hz⟩) fun hzDom ↦
            hDom _ (hSub z hz).1 hzDom) rfl
      by_cases hdCx : ∃ hdS' : d ∈ S'ᶜ, ⟨d, hdS'⟩ ∈ Cx.supp
      · refine hWin Cy hLtCy hSubCy fun ⟨_, hdCy'⟩ ↦ hNotReach ?_
        exact let ⟨p⟩ := (Cx.reachable_of_mem_supp ConnectedComponent.connectedComponentMk_mem
          hdCx.2).trans (Cy.reachable_of_mem_supp hdCy'
          ConnectedComponent.connectedComponentMk_mem)
          (walk_insert_to_cut p x₀.1.2 x₀.2 hxw).2.2.2
      · exact hWin Cx hLtCx hSubCx hdCx
/-- For every finite `(A, X) ∈ 𝒜`, Staller wins the MBD game on `(A, Xᶜ)`. -/
theorem InClassA.stallerWins {W : Type u} [Finite W] {A : SimpleGraph W} {X : Set W}
    (hA : InClassA A X) : StallerWins A Xᶜ :=
  let ⟨x₀, _⟩ := hA.x_nonempty
  stallerWins_iff.mpr <| stallerWinsFrom_of_induce_component hA _ (Set.empty_subset _)
    ((A.induce (∅ : Set W)ᶜ).connectedComponentMk ⟨x₀, Set.notMem_empty x₀⟩)
    (fun _ _ h ↦ Set.notMem_empty _ h) rfl
/-- **Theorem 6.2** (`\label{thm:cA}`): for every finite `(A, X) ∈ 𝒜`, the predominated graph
`(A, Xᶜ)` is atomic MBD critical. -/
theorem isAtomicMBDCritical_of_inClassA {W : Type u} [Finite W] {A : SimpleGraph W} {X : Set W}
    (hA : InClassA A X) : IsAtomicMBDCritical A Xᶜ := by
  refine isAtomicMBDCritical_iff.mpr ⟨isMBDCritical_iff.mpr ⟨hA.stallerWins, fun _ hv ↦
    hA.dominatorWins_insert (not_not.mp hv)⟩, ?_, fun u hu hIso ↦ ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    exact fun u hu v hv _ hadj ↦ (hA.isBipartiteWith.2 hadj).elim (fun h ↦ hu h.1) fun h ↦ hv h.2
  · obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (by have := hA.deg_ge_two_white u hu; omega : 0 < (A.neighborSet u).ncard)
    exact hIso v hv
/-- **Proposition 6.9** (`\label{prop:cactus-hg}`): for every finite `(A, X) ∈ 𝒜`, the
predominated closed-neighborhood hypergraph `𝒩(A, Xᶜ)` is atomic Maker–Breaker critical. -/
theorem isAtomicMakerBreakerCritical_closedNeighborHypergraph_of_inClassA {W : Type u} [Finite W]
    {A : SimpleGraph W} {X : Set W} (hA : InClassA A X) :
    IsAtomicMakerBreakerCritical (closedNeighborHypergraph A Xᶜ) :=
  (isAtomicMBDCritical_of_inClassA hA).isAtomicMakerBreakerCritical_closedNeighborHypergraph
end MainTheorems
end Papers.arxiv_2503_11907
