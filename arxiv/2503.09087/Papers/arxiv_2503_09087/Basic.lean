module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Basic
public import TauCeti.Combinatorics.Graph.Serre.OfGraph.Basic
public import TauCeti.Combinatorics.Graph.Serre.Path.Basic

import Mathlib.Tactic.Zify

/-!
# Basic Notions: Orientations, Walks, Circuits, and Cycles

This module formalizes the graph, orientation, walk, circuit, cyclic-translation, and cycle
definitions of Section 1 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology Classes of
Graphs*, Ye Luo), built on Mathlib multigraphs `Graph α β` and `Graph.toSerreGraph`.

## Main declarations

- `NoIsolatedVertices`: standing condition that every vertex of `G` is incident to an edge.
- `canonOrient`, `canonOrient_isOrientation`, `canonOrientEquiv`, `orientToCanon`: canonical and
  arbitrary Serre orientations of `G.toSerreGraph`.
- `serrePath_darts_injective`: injectivity of dart lists on fixed-endpoint Serre paths.
- `Circuit`, `Circuit.darts`, `Circuit.length`, `Circuit.ext_darts`, `Circuit.ofDarts`:
  nonempty cyclically reduced closed Serre walks (`C_G`).
- `Circuit.translate`, `Circuit.cycleRel`, `Circuit.cycleSetoid`, `Circuit.Cycle`: cyclic
  translations `t_k(C)` and cycle equivalence classes `[C]`.

## Source correspondence

- `DCC-arxiv.tex`, Section 1 (`L139--143`): multigraphs without isolated vertices, orientations
  with distinct opposite darts on loops, circuits `C_G`, cyclic translations `t_k`, and cycles.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2503_09087

universe u v

/-! ### Standing Assumptions and Orientations -/

section Orientations

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- A multigraph `G` has no isolated vertices if every vertex of `G` is incident to at least one
edge of `G`. -/
def NoIsolatedVertices : Prop :=
  ∀ v ∈ V(G), (G.incidenceSet v).Nonempty

/-- Unfolding characterization of `NoIsolatedVertices`. -/
theorem noIsolatedVertices_def :
    NoIsolatedVertices G ↔ ∀ v ∈ V(G), (G.incidenceSet v).Nonempty :=
  Iff.rfl

/-- Canonical orientation of `G.toSerreGraph` selecting the positively tagged dart `(e, true)` of
each actual edge `e ∈ E(G)`. -/
@[expose] def canonOrient : Set G.toSerreGraph.E :=
  {d | d.2 = true}

@[simp] theorem mem_canonOrient_iff (d : G.toSerreGraph.E) :
    d ∈ canonOrient G ↔ d.2 = true :=
  Iff.rfl

/-- `canonOrient G` is a valid Serre orientation of `G.toSerreGraph`. -/
theorem canonOrient_isOrientation : G.toSerreGraph.IsOrientation (canonOrient G) :=
  G.toSerreGraph_isOrientation

/-- Canonical bijection between `canonOrient G` and `G.edgeSet`. -/
noncomputable def canonOrientEquiv : canonOrient G ≃ G.edgeSet where
  toFun d := d.1.1
  invFun e := ⟨(e, true), rfl⟩
  left_inv d := by
    apply Subtype.ext
    exact Prod.ext rfl d.2.symm
  right_inv _ := rfl

@[simp] theorem canonOrientEquiv_apply (d : canonOrient G) :
    canonOrientEquiv G d = d.1.1 := by
  rw [canonOrientEquiv]; rfl

@[simp] theorem canonOrientEquiv_symm_apply (e : G.edgeSet) :
    ((canonOrientEquiv G).symm e).1 = (e, true) := by
  rw [canonOrientEquiv]; rfl

/-- An arbitrary orientation `O` admits a bijection with `canonOrient G`. -/
noncomputable def orientToCanon (O : Set G.toSerreGraph.E)
    (hO : G.toSerreGraph.IsOrientation O) : O ≃ canonOrient G := by
  classical
  exact
    { toFun := fun d ↦
        if hd : d.1.2 = true then ⟨d.1, hd⟩
        else ⟨G.toSerreGraph.rev d.1, by simp [Bool.eq_false_of_not_eq_true hd]⟩
      invFun := fun e ↦
        if he : e.1 ∈ O then ⟨e.1, he⟩
        else ⟨G.toSerreGraph.rev e.1,
          (TauCeti.SerreGraph.IsOrientation.mem_rev_iff G.toSerreGraph hO e.1).mpr he⟩
      left_inv := fun d ↦ by
        apply Subtype.ext
        by_cases hd : d.1.2 = true
        · simp [hd, d.2]
        · have hrev : G.toSerreGraph.rev d.1 ∉ O :=
            TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem G.toSerreGraph hO d.1 d.2
          dsimp only
          rw [dite_eq_right_of_eq_false (eq_false hd), dite_eq_right_of_eq_false (eq_false hrev)]
          exact TauCeti.SerreGraph.rev_rev G.toSerreGraph d.1
      right_inv := fun e ↦ by
        apply Subtype.ext
        have he2 : e.1.2 = true := e.2
        dsimp only
        by_cases he : e.1 ∈ O
        · rw [dite_eq_left_of_eq_true (eq_true he), dite_eq_left_of_eq_true (eq_true he2)]
        · have hfalse : ¬ (G.toSerreGraph.rev e.1).2 = true := by simp [he2]
          rw [dite_eq_right_of_eq_false (eq_false he),
            dite_eq_right_of_eq_false (eq_false hfalse)]
          exact TauCeti.SerreGraph.rev_rev G.toSerreGraph e.1 }

@[simp] theorem orientToCanon_symm_val_of_mem {O : Set G.toSerreGraph.E}
    (hO : G.toSerreGraph.IsOrientation O) {e : canonOrient G} (he : e.1 ∈ O) :
    ((orientToCanon G O hO).symm e).1 = e.1 := by
  classical
  simp [orientToCanon, he]

@[simp] theorem orientToCanon_symm_val_of_notMem {O : Set G.toSerreGraph.E}
    (hO : G.toSerreGraph.IsOrientation O) {e : canonOrient G} (he : e.1 ∉ O) :
    ((orientToCanon G O hO).symm e).1 = G.toSerreGraph.rev e.1 := by
  classical
  simp [orientToCanon, he]

end Orientations

/-! ### Serre Paths, Circuits, Cyclic Translations, and Cycles -/

section Circuits

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Injectivity of `TauCeti.SerreGraph.Path.darts` on paths with fixed endpoints. -/
theorem serrePath_darts_injective {Γ : TauCeti.SerreGraph} {a b : Γ.V}
    {p q : Γ.Path a b} (h : TauCeti.SerreGraph.Path.darts Γ p =
      TauCeti.SerreGraph.Path.darts Γ q) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q' e =>
      simp only [TauCeti.SerreGraph.Path.darts_nil,
        TauCeti.SerreGraph.Path.darts_cons] at h
      have hnil := congrArg List.length h
      simp at hnil
  | @cons b' c p' e ih =>
    cases q with
    | nil =>
      simp only [TauCeti.SerreGraph.Path.darts_cons,
        TauCeti.SerreGraph.Path.darts_nil] at h
      have hnil := congrArg List.length h
      simp at hnil
    | @cons b'' _ q' f =>
      simp only [TauCeti.SerreGraph.Path.darts_cons] at h
      have hlen : (TauCeti.SerreGraph.Path.darts Γ p').length =
          (TauCeti.SerreGraph.Path.darts Γ q').length := by
        have hl := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at hl
        omega
      have hpair := List.append_inj h hlen
      have heq : e.1 = f.1 := by simpa using hpair.2
      have hbb : b' = b'' := e.2.1.symm.trans (heq ▸ f.2.1)
      subst hbb
      have hpq : p' = q' := ih hpair.1
      subst hpq
      have hef : e = f := Subtype.ext heq
      subst hef
      rfl

private def pathOfDartsAux (Γ : TauCeti.SerreGraph) :
    ∀ (ds : List Γ.E) (a : Γ.V),
      ds.IsChain (fun d₁ d₂ ↦ Γ.tgt d₁ = Γ.src d₂) →
      (∀ d ∈ ds.head?, Γ.src d = a) →
      {p : (b : Γ.V) × Γ.Path a b // TauCeti.SerreGraph.Path.darts Γ p.2 = ds}
  | [], a, _, _ => ⟨⟨a, Quiver.Path.nil⟩, TauCeti.SerreGraph.Path.darts_nil Γ a⟩
  | d :: ds, a, hchain, hhead =>
    let ha : Γ.src d = a := hhead d (Option.mem_def.mpr rfl)
    have hchain' : ds.IsChain (fun d₁ d₂ ↦ Γ.tgt d₁ = Γ.src d₂) := by
      cases ds with
      | nil => exact .nil
      | cons d₂ ds₂ => exact (List.isChain_cons_cons.mp hchain).2
    have hhead' : ∀ d' ∈ ds.head?, Γ.src d' = Γ.tgt d := by
      intro d' hd'
      cases ds with
      | nil => simp at hd'
      | cons d₂ ds₂ =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact (List.isChain_cons_cons.mp hchain).1.symm
    let ih := pathOfDartsAux Γ ds (Γ.tgt d) hchain' hhead'
    let arr : Quiver.Hom (V := Γ.V) a (Γ.tgt d) := ⟨d, ha, rfl⟩
    let path : Γ.Path a ih.1.1 := (Quiver.Hom.toPath arr).comp ih.1.2
    ⟨⟨ih.1.1, path⟩, by
      change TauCeti.SerreGraph.Path.darts Γ ((Quiver.Hom.toPath arr).comp ih.1.2) = d :: ds
      rw [TauCeti.SerreGraph.Path.darts_comp, TauCeti.SerreGraph.Path.darts_toPath, ih.2]
      rfl⟩

private theorem pathOfDartsAux_fst_of_ne_nil (Γ : TauCeti.SerreGraph) (ds : List Γ.E)
    (hne : ds ≠ []) (a : Γ.V) (hc : ds.IsChain (fun d₁ d₂ ↦ Γ.tgt d₁ = Γ.src d₂))
    (hh : ∀ d ∈ ds.head?, Γ.src d = a) :
    (pathOfDartsAux Γ ds a hc hh).1.1 = Γ.tgt (ds.getLast hne) := by
  induction ds generalizing a with
  | nil => exact absurd rfl hne
  | cons d ds ih =>
    cases ds with
    | nil =>
      simp [pathOfDartsAux]
    | cons d₂ ds₂ =>
      have hc' : (d₂ :: ds₂).IsChain (fun d₁ d₂ ↦ Γ.tgt d₁ = Γ.src d₂) :=
        (List.isChain_cons_cons.mp hc).2
      have hh' : ∀ d' ∈ (d₂ :: ds₂).head?, Γ.src d' = Γ.tgt d := by
        intro d' hd'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact (List.isChain_cons_cons.mp hc).1.symm
      have hrec := ih (List.cons_ne_nil _ _) (Γ.tgt d) hc' hh'
      simpa [pathOfDartsAux] using hrec

/-- A circuit on `G` is a nonempty closed Serre path with no backtracks and no tail. -/
structure Circuit (G : Graph α β) where
  /-- Initial and terminal vertex of the circuit. -/
  base : G.toSerreGraph.V
  /-- Underlying closed Serre path. -/
  path : G.toSerreGraph.Path base base
  /-- Every circuit has positive length. -/
  nonempty : 0 < path.length
  /-- Cyclically reduced: no backtracks inside `path` or across the base vertex (no tail). -/
  cyclicallyReduced : TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph (path.comp path)

namespace Circuit

/-- Ordered list of Serre darts traversed by a circuit `C`. -/
noncomputable def darts (C : Circuit G) : List G.toSerreGraph.E :=
  TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path

theorem darts_def (C : Circuit G) :
    C.darts = TauCeti.SerreGraph.Path.darts G.toSerreGraph C.path := by
  rw [darts]

/-- The length `τ(C)` of a circuit `C` as the number of darts traversed. -/
noncomputable def length (C : Circuit G) : ℕ :=
  C.path.length

theorem length_eq_path_length (C : Circuit G) :
    C.length = C.path.length := by
  rw [length]

@[simp] theorem length_darts (C : Circuit G) :
    C.darts.length = C.length :=
  TauCeti.SerreGraph.Path.length_darts G.toSerreGraph C.path

theorem darts_ne_nil (C : Circuit G) : C.darts ≠ [] := by
  intro h
  have hl := C.length_darts
  rw [h, List.length_nil, C.length_eq_path_length] at hl
  have hpos := C.nonempty
  omega

theorem isReduced (C : Circuit G) : TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph C.path :=
  TauCeti.SerreGraph.Path.IsReduced.of_comp_left G.toSerreGraph C.cyclicallyReduced

theorem isChain_darts (C : Circuit G) :
    C.darts.IsChain (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂) := by
  suffices h : ∀ {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b),
      (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).IsChain
        (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂) ∧
      (∀ d ∈ (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).head?, G.toSerreGraph.src d = a) ∧
      (∀ d ∈ (TauCeti.SerreGraph.Path.darts G.toSerreGraph p).getLast?,
        G.toSerreGraph.tgt d = b) from (h C.path).1
  intro a b p
  induction p with
  | nil => simp [TauCeti.SerreGraph.Path.darts_nil]
  | @cons b' c' p' e ih =>
    rcases ih with ⟨hc, hh, hl⟩
    rw [TauCeti.SerreGraph.Path.darts_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hc, List.isChain_singleton _, fun d₁ hd₁ d₂ hd₂ ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd₂
      subst hd₂
      exact (hl d₁ hd₁).trans e.2.1.symm
    · intro d hd
      cases hpd : TauCeti.SerreGraph.Path.darts G.toSerreGraph p' with
      | nil =>
        have hab : a = b' := TauCeti.SerreGraph.Path.eq_of_darts_eq_nil G.toSerreGraph p' hpd
        subst hab
        rw [hpd] at hd
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hd
        subst hd
        exact e.2.1
      | cons d₀ ds₀ =>
        rw [hpd, List.cons_append, List.head?_cons] at hd
        exact hh d (by rw [hpd]; exact hd)
    · intro d hd
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hd
      simp only [Option.mem_def, Option.some.injEq] at hd
      subst hd
      exact e.2.2

theorem head_src_eq_base (C : Circuit G) :
    G.toSerreGraph.src (C.darts.head C.darts_ne_nil) = C.base :=
  TauCeti.SerreGraph.Path.src_eq_of_mem_head?_darts G.toSerreGraph C.path
    (List.head?_eq_some_head C.darts_ne_nil)

theorem getLast_tgt_eq_base (C : Circuit G) :
    G.toSerreGraph.tgt (C.darts.getLast C.darts_ne_nil) = C.base :=
  TauCeti.SerreGraph.Path.tgt_eq_of_mem_getLast?_darts G.toSerreGraph C.path
    (List.getLast?_eq_some_getLast C.darts_ne_nil)

theorem head_ne_rev_getLast (C : Circuit G) :
    C.darts.head C.darts_ne_nil ≠ G.toSerreGraph.rev (C.darts.getLast C.darts_ne_nil) := by
  have hcomp :=
    (TauCeti.SerreGraph.Path.isReduced_comp_iff G.toSerreGraph C.path C.path).mp C.cyclicallyReduced
  exact hcomp.2.2 (C.darts.getLast C.darts_ne_nil) (List.getLast?_eq_some_getLast C.darts_ne_nil)
    (C.darts.head C.darts_ne_nil) (List.head?_eq_some_head C.darts_ne_nil)

/-- Two circuits with identical dart lists are equal. -/
theorem ext_darts {C₁ C₂ : Circuit G} (h : C₁.darts = C₂.darts) : C₁ = C₂ := by
  have hbase : C₁.base = C₂.base := by
    calc C₁.base = G.toSerreGraph.src (C₁.darts.head C₁.darts_ne_nil) :=
          C₁.head_src_eq_base.symm
      _ = G.toSerreGraph.src (C₂.darts.head C₂.darts_ne_nil) := by
          congr 1; simp [h]
      _ = C₂.base := C₂.head_src_eq_base
  cases C₁ with | mk b₁ p₁ hn₁ hr₁ =>
  cases C₂ with | mk b₂ p₂ hn₂ hr₂ =>
  dsimp only at hbase
  subst hbase
  have hp : p₁ = p₂ := serrePath_darts_injective h
  subst hp
  rfl

/-- Construct a `Circuit` from a nonempty closed reduced chain of Serre darts without tail. -/
noncomputable def ofDarts (G : Graph α β) (ds : List G.toSerreGraph.E) (hne : ds ≠ [])
    (hchain : ds.IsChain (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂))
    (hclose : G.toSerreGraph.tgt (ds.getLast hne) = G.toSerreGraph.src (ds.head hne))
    (hred : ds.IsChain (fun d₁ d₂ ↦ d₂ ≠ G.toSerreGraph.rev d₁))
    (hnotail : ds.head hne ≠ G.toSerreGraph.rev (ds.getLast hne)) : Circuit G :=
  let base := G.toSerreGraph.src (ds.head hne)
  have hh : ∀ d ∈ ds.head?, G.toSerreGraph.src d = base := by
    intro d hd
    rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hd
    subst hd
    rfl
  let built := pathOfDartsAux G.toSerreGraph ds base hchain hh
  have hend : built.1.1 = base :=
    (pathOfDartsAux_fst_of_ne_nil G.toSerreGraph ds hne base hchain hh).trans hclose
  let p : G.toSerreGraph.Path base base := built.1.2.cast rfl hend
  have hdarts : TauCeti.SerreGraph.Path.darts G.toSerreGraph p = ds := by
    simpa [p, TauCeti.SerreGraph.Path.darts_cast] using built.2
  have hpos : 0 < p.length := by
    rw [← TauCeti.SerreGraph.Path.length_darts G.toSerreGraph p, hdarts]
    exact List.length_pos_of_ne_nil hne
  have hredP : TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph p := by
    rw [TauCeti.SerreGraph.Path.isReduced_iff_isChain, hdarts]
    exact hred
  have hcyc : TauCeti.SerreGraph.Path.IsReduced G.toSerreGraph (p.comp p) := by
    rw [TauCeti.SerreGraph.Path.isReduced_comp_iff]
    refine ⟨hredP, hredP, fun e he f hf ↦ ?_⟩
    rw [hdarts, List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at he
    rw [hdarts, List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hf
    subst he; subst hf
    exact hnotail
  { base := base, path := p, nonempty := hpos, cyclicallyReduced := hcyc }

@[simp] theorem darts_ofDarts (G : Graph α β) (ds : List G.toSerreGraph.E) (hne : ds ≠ [])
    (hchain : ds.IsChain (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂))
    (hclose : G.toSerreGraph.tgt (ds.getLast hne) = G.toSerreGraph.src (ds.head hne))
    (hred : ds.IsChain (fun d₁ d₂ ↦ d₂ ≠ G.toSerreGraph.rev d₁))
    (hnotail : ds.head hne ≠ G.toSerreGraph.rev (ds.getLast hne)) :
    (ofDarts G ds hne hchain hclose hred hnotail).darts = ds := by
  rw [darts, ofDarts]
  simp only [TauCeti.SerreGraph.Path.darts_cast]
  exact (pathOfDartsAux G.toSerreGraph ds _ hchain _).2

@[simp] theorem length_ofDarts (G : Graph α β) (ds : List G.toSerreGraph.E) (hne : ds ≠ [])
    (hchain : ds.IsChain (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂))
    (hclose : G.toSerreGraph.tgt (ds.getLast hne) = G.toSerreGraph.src (ds.head hne))
    (hred : ds.IsChain (fun d₁ d₂ ↦ d₂ ≠ G.toSerreGraph.rev d₁))
    (hnotail : ds.head hne ≠ G.toSerreGraph.rev (ds.getLast hne)) :
    (ofDarts G ds hne hchain hclose hred hnotail).length = ds.length := by
  rw [← length_darts, darts_ofDarts]

private theorem isChain_rotate_one {α' : Type*} (R : α' → α' → Prop) (l : List α')
    (hne : l ≠ []) (hc : l.IsChain R) (hwrap : R (l.getLast hne) (l.head hne)) :
    (l.rotate 1).IsChain R := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases t with
    | nil => simp
    | cons b u =>
      have ht : b :: u ≠ [] := List.cons_ne_nil _ _
      have hc' : (b :: u).IsChain R := (List.isChain_cons_cons.mp hc).2
      have hrot : (a :: b :: u).rotate 1 = (b :: u) ++ [a] := by
        rw [List.rotate_cons_succ]; simp
      rw [hrot, List.isChain_append]
      refine ⟨hc', List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [List.getLast?_eq_some_getLast ht, Option.mem_def, Option.some.injEq] at hx
      subst hx
      simpa using hwrap

private theorem isChain_rotate {α' : Type*} (R : α' → α' → Prop) (l : List α')
    (hne : l ≠ []) (n : ℕ) (hc : l.IsChain R) (hwrap : R (l.getLast hne) (l.head hne)) :
    (l.rotate n).IsChain R ∧ R ((l.rotate n).getLast (by simpa using hne))
      ((l.rotate n).head (by simpa using hne)) := by
  induction n with
  | zero => simpa using ⟨hc, hwrap⟩
  | succ m ih =>
    rcases ih with ⟨hcm, hwm⟩
    have hnem : l.rotate m ≠ [] := by simpa using hne
    have hrot1 : l.rotate (m + 1) = (l.rotate m).rotate 1 := by
      rw [← List.rotate_rotate]
    have hc_next : (l.rotate (m + 1)).IsChain R := by
      rw [hrot1]
      exact isChain_rotate_one R (l.rotate m) hnem hcm hwm
    refine ⟨hc_next, ?_⟩
    cases hlm : l.rotate m with
    | nil => exact absurd hlm hnem
    | cons x xs =>
      cases xs with
      | nil =>
        have h1 : l.rotate (m + 1) = [x] := by rw [hrot1, hlm, List.rotate_singleton]
        simpa [hlm, h1] using hwm
      | cons y ys =>
        have hcons : l.rotate (m + 1) = (y :: ys) ++ [x] := by
          rw [hrot1, hlm, List.rotate_cons_succ]; simp
        have hhead : (l.rotate (m + 1)).head (by simpa using hne) = y := by simp [hcons]
        have hlast : (l.rotate (m + 1)).getLast (by simpa using hne) = x := by simp [hcons]
        rw [hhead, hlast]
        exact (List.isChain_cons_cons.mp (hlm ▸ hcm)).1

/-- Cyclic translation `t_k(C)` of a circuit `C = a_0 ... a_{L-1}` sending index `i` to
`(i + k) mod L`. -/
noncomputable def translate (k : ℤ) (C : Circuit G) : Circuit G :=
  let r := (k % (C.length : ℤ)).toNat
  have hne : C.darts.rotate r ≠ [] := by simpa using C.darts_ne_nil
  have hchain := isChain_rotate (fun d₁ d₂ ↦ G.toSerreGraph.tgt d₁ = G.toSerreGraph.src d₂)
    C.darts C.darts_ne_nil r C.isChain_darts
    (C.getLast_tgt_eq_base.trans C.head_src_eq_base.symm)
  have hred := isChain_rotate (fun d₁ d₂ ↦ d₂ ≠ G.toSerreGraph.rev d₁)
    C.darts C.darts_ne_nil r
    ((TauCeti.SerreGraph.Path.isReduced_iff_isChain G.toSerreGraph C.path).mp C.isReduced)
    C.head_ne_rev_getLast
  ofDarts G (C.darts.rotate r) hne hchain.1 hchain.2 hred.1 hred.2

@[simp] theorem darts_translate (k : ℤ) (C : Circuit G) :
    (C.translate k).darts = C.darts.rotate (k % (C.length : ℤ)).toNat := by
  rw [translate]
  simp only [darts_ofDarts]

@[simp] theorem length_translate (k : ℤ) (C : Circuit G) :
    (C.translate k).length = C.length := by
  rw [← length_darts, darts_translate, List.length_rotate, length_darts]

@[simp] theorem translate_zero (C : Circuit G) : C.translate 0 = C := by
  apply ext_darts
  simp

theorem translate_add (k₁ k₂ : ℤ) (C : Circuit G) :
    (C.translate k₁).translate k₂ = C.translate (k₁ + k₂) := by
  apply ext_darts
  simp only [darts_translate, length_translate, List.rotate_rotate]
  have hlen : 0 < C.length := by rw [C.length_eq_path_length]; exact C.nonempty
  have hlenZ : (C.length : ℤ) ≠ 0 := by omega
  have hmod : ((k₁ % (C.length : ℤ)).toNat + (k₂ % (C.length : ℤ)).toNat) % C.length =
      (((k₁ + k₂) % (C.length : ℤ)).toNat) % C.length := by
    have h1 : 0 ≤ k₁ % (C.length : ℤ) := Int.emod_nonneg k₁ hlenZ
    have h2 : 0 ≤ k₂ % (C.length : ℤ) := Int.emod_nonneg k₂ hlenZ
    have h3 : 0 ≤ (k₁ + k₂) % (C.length : ℤ) := Int.emod_nonneg _ hlenZ
    zify
    rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h3]
    rw [← Int.add_emod, Int.emod_emod]
  rw [← List.rotate_mod C.darts _, ← List.rotate_mod C.darts ((k₁ + k₂) % (C.length : ℤ)).toNat]
  rw [C.length_darts, hmod]

/-- Equivalence relation on circuits generated by cyclic translations `t_k`. -/
def cycleRel (C₁ C₂ : Circuit G) : Prop :=
  ∃ k : ℤ, C₂ = C₁.translate k

theorem cycleRel_iff (C₁ C₂ : Circuit G) :
    cycleRel C₁ C₂ ↔ ∃ k : ℤ, C₂ = C₁.translate k :=
  Iff.rfl

theorem cycleRel_equivalence (G : Graph α β) : Equivalence (@cycleRel α β G) where
  refl C := ⟨0, (C.translate_zero).symm⟩
  symm := by
    rintro C₁ C₂ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    rw [translate_add, add_neg_cancel, translate_zero]
  trans := by
    rintro C₁ C₂ C₃ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [translate_add]

/-- Setoid of cyclic equivalence on `Circuit G`. -/
def cycleSetoid (G : Graph α β) : Setoid (Circuit G) where
  r := cycleRel
  iseqv := cycleRel_equivalence G

/-- A cycle on `G` is an equivalence class of circuits modulo cyclic translations. -/
def Cycle (G : Graph α β) : Type _ :=
  Quotient (cycleSetoid G)

end Circuit

end Circuits

end Papers.arxiv_2503_09087
