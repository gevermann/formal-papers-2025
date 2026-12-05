module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Streit, Vijay K. Garg, "Constrained
   Cuts, Flows, and Lattice-Linearity", arXiv:2512.18141, https://arxiv.org/abs/2512.18141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18141.MinCutLattice
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# NP-Completeness of Constraint-Satisfying Minimum Cuts

Formalizes Theorem `thm:hardness` (Section 4, `main.tex:856-926`) of Robert Streit and
Vijay K. Garg, *"Constrained Cuts, Flows, and Lattice-Linearity"* (`arXiv:2512.18141`):
deciding whether a capacitated `(s, t)`-flow network admits a minimum `(s, t)`-cut satisfying a
Boolean constraint (given in conjunctive normal form over vertex membership) is **NP-complete**
under polynomial-time many-one reductions on the multi-tape Turing machine model of
`Cslib.Complexity`.

## Main definitions

* `Papers.arxiv_2512_18141.ConstrainedMinCutInstance`: a finite capacitated `(s, t)`-network
  with binary-encoded vertex labels, arc capacities, and a propositional CNF cut constraint.
* `Papers.arxiv_2512_18141.encConstrainedMinCut`: framed binary encoding of instances.
* `Papers.arxiv_2512_18141.ConstrainedMinCut`: the decision problem asking whether the induced
  `Cslib.Algorithms.Lean.MaxFlow.Network` admits a min-cut satisfying the CNF constraint.
* `Papers.arxiv_2512_18141.toConstrainedMinCut`: the Figure 3 (`fig:hardness`) polynomial-time
  reduction from `Cslib.Complexity.SAT`.

## Main results

* `Papers.arxiv_2512_18141.toConstrainedMinCut_mem_iff`: correctness of the reduction from `SAT`.
* `Papers.arxiv_2512_18141.polyTimeReducible_SAT_ConstrainedMinCut`: `SAT ≤_p ConstrainedMinCut`.
* `Papers.arxiv_2512_18141.ConstrainedMinCut_mem_NP`: membership in `NP` via cut-and-flow duality
  certificates (`Cslib.Complexity.mem_NP_of_check`).
* `Papers.arxiv_2512_18141.ConstrainedMinCut_npHard`: NP-hardness via Cook–Levin.
* `Papers.arxiv_2512_18141.ConstrainedMinCut_npComplete`: **Theorem `thm:hardness`** —
  `ConstrainedMinCut` is NP-complete.
-/

public section

namespace Papers.arxiv_2512_18141

open Cslib.Algorithms.Lean.MaxFlow Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Instance Representation and Canonical Network Semantics -/

/-- An instance of the constraint-satisfying min-cut decision problem (`main.tex:863-869`):
declared vertex labels `vertices`, designated `source` and `sink`, directed arcs `((u, v), cap)`
with non-negative integral capacities, and a propositional CNF constraint `formula` evaluated on
the indicator of the source side `S` of an `(s, t)`-cut. -/
@[ext]
structure ConstrainedMinCutInstance where
  /-- Additional declared vertex labels. -/
  vertices : List ℕ
  /-- Source vertex label `s`. -/
  source : ℕ
  /-- Sink vertex label `t`. -/
  sink : ℕ
  /-- Directed capacitated arcs `((u, v), c)`. -/
  arcs : List ((ℕ × ℕ) × ℕ)
  /-- Propositional CNF constraint on vertex membership in the source side `S`. -/
  formula : CNF ℕ
  deriving DecidableEq

/-- The full list of vertex labels of an instance, always containing `source` and `sink`. -/
@[expose] def ConstrainedMinCutInstance.allVertices (inst : ConstrainedMinCutInstance) : List ℕ :=
  inst.source :: inst.sink :: inst.vertices

/-- The finite set of distinct vertices of an instance. -/
@[expose] def ConstrainedMinCutInstance.vertexFinset (inst : ConstrainedMinCutInstance) :
    Finset ℕ :=
  inst.allVertices.toFinset

/-- Total capacity of all arcs in `arcs` from `u` to `v`. -/
@[expose] def arcCap (arcs : List ((ℕ × ℕ) × ℕ)) (u v : ℕ) : ℕ :=
  ((arcs.filter fun a ↦ a.1.1 == u && a.1.2 == v).map Prod.snd).sum

/-- The canonical `Cslib.Algorithms.Lean.MaxFlow.Network` induced by `inst` on its finite set of
declared vertices `{v // v ∈ inst.vertexFinset}`. -/
@[expose] def ConstrainedMinCutInstance.toNetwork (inst : ConstrainedMinCutInstance) :
    Network { v : ℕ // v ∈ inst.vertexFinset } where
  cap u v := arcCap inst.arcs u.val v.val
  s := ⟨inst.source, by simp [vertexFinset, allVertices]⟩
  t := ⟨inst.sink, by simp [vertexFinset, allVertices]⟩

/-- Boolean truth assignment `ℕ → Bool` induced by the source side `S` of a cut of `inst`. -/
@[expose] def ConstrainedMinCutInstance.cutToAssignment (inst : ConstrainedMinCutInstance)
    (S : Finset { v : ℕ // v ∈ inst.vertexFinset }) : ℕ → Bool :=
  fun v ↦ if hv : v ∈ inst.vertexFinset then decide (⟨v, hv⟩ ∈ S) else false

/-- The **constraint-satisfying min-cuts** decision problem (`main.tex:863-869`): instances with
`source ≠ sink` admitting a minimum `(s, t)`-cut whose source-side membership indicator satisfies
the Boolean CNF constraint `formula`. -/
def ConstrainedMinCut : Set ConstrainedMinCutInstance :=
  { inst | inst.source ≠ inst.sink ∧
      ∃ S : Finset { v : ℕ // v ∈ inst.vertexFinset },
        inst.toNetwork.IsMinCut S ∧ inst.formula.eval (inst.cutToAssignment S) = true }

/-- Framed binary encoding of `ConstrainedMinCutInstance` as the nested tuple of its fields. -/
@[expose] def encConstrainedMinCut : ConstrainedMinCutInstance ↪ List Bool :=
  ⟨fun inst ↦
      encPair (encList encNat)
        (encPair encNat
          (encPair encNat
            (encPair (encList (encPair (encPair encNat encNat) encNat)) encCNF)))
        (inst.vertices, inst.source, inst.sink, inst.arcs, inst.formula),
    fun a b h ↦ by
      have h' :=
        (encPair (encList encNat)
          (encPair encNat
            (encPair encNat
              (encPair (encList (encPair (encPair encNat encNat) encNat)) encCNF)))).injective h
      rcases a with ⟨v₁, s₁, t₁, a₁, f₁⟩
      rcases b with ⟨v₂, s₂, t₂, a₂, f₂⟩
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl⟩

private abbrev encArc : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encPair (encPair encNat encNat) encNat

private abbrev encCMCFields :
    (List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × ℕ) × CNF ℕ) ↪ List Bool :=
  encPair (encList encNat)
    (encPair encNat
      (encPair encNat
        (encPair (encList encArc) encCNF)))

/-! ### Private Encoding and Aggregation Helpers -/

private theorem encConstrainedMinCut_fields_polyTime :
    ComputableInPolyTime
      (fun inst : ConstrainedMinCutInstance ↦
        (inst.vertices, inst.source, inst.sink, inst.arcs, inst.formula))
      encConstrainedMinCut encCMCFields :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem encConstrainedMinCut_vertices_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).vertices) encIn (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp (encConstrainedMinCut_fields_polyTime.comp hg)

private theorem encConstrainedMinCut_source_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).source) encIn encNat :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    (encConstrainedMinCut_fields_polyTime.comp hg)

private theorem encConstrainedMinCut_sink_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).sink) encIn encNat :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))).comp
    (encConstrainedMinCut_fields_polyTime.comp hg)

private theorem encConstrainedMinCut_arcs_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).arcs) encIn (encList encArc) :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp
    (encConstrainedMinCut_fields_polyTime.comp hg)

private theorem encConstrainedMinCut_formula_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).formula) encIn encCNF :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))).comp
    (encConstrainedMinCut_fields_polyTime.comp hg)

private theorem encConstrainedMinCut_mk_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {s t : γ → ℕ} {as : γ → List ((ℕ × ℕ) × ℕ)} {φ : γ → CNF ℕ}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hs : ComputableInPolyTime s encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (has : ComputableInPolyTime as encIn (encList encArc))
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x ↦ ConstrainedMinCutInstance.mk (vs x) (s x) (t x) (as x) (φ x))
      encIn encConstrainedMinCut :=
  ComputableInPolyTime.of_enc_eq
    (hvs.prod (hs.prod (ht.prod (has.prod hφ)))) fun _ ↦ rfl

private theorem sum_weighted_over_finsets (l : List ((ℕ × ℕ) × ℕ)) (A B : Finset ℕ) :
    (∑ u ∈ A, ∑ v ∈ B,
      ((l.filter fun a ↦ a.1.1 == u && a.1.2 == v).map Prod.snd).sum) =
    ((l.filter fun a ↦ decide (a.1.1 ∈ A) && decide (a.1.2 ∈ B)).map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨⟨x, y⟩, c⟩
    simp only [List.filter_cons]
    have hsplit :
        (∑ u ∈ A, ∑ v ∈ B,
          ((if (x == u && y == v) = true then ((x, y), c) :: tl.filter fun a ↦
              a.1.1 == u && a.1.2 == v
            else tl.filter fun a ↦ a.1.1 == u && a.1.2 == v).map Prod.snd).sum) =
        (∑ u ∈ A, ∑ v ∈ B, if x = u ∧ y = v then c else 0) +
        (∑ u ∈ A, ∑ v ∈ B,
          ((tl.filter fun a ↦ a.1.1 == u && a.1.2 == v).map Prod.snd).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hxy : x = u ∧ y = v
      · rcases hxy with ⟨rfl, rfl⟩
        simp
      · have hb : (x == u && y == v) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        simp [hb, hxy]
    rw [hsplit, ih]
    have hpt : (∑ u ∈ A, ∑ v ∈ B, if x = u ∧ y = v then c else 0) =
        if x ∈ A ∧ y ∈ B then c else 0 := by
      have hinner : ∀ u, (∑ v ∈ B, if x = u ∧ y = v then c else 0) =
          if x = u then (if y ∈ B then c else 0) else 0 := by
        intro u
        by_cases hxu : x = u
        · subst hxu
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_ite_eq]
        · simp [hxu]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
    rw [hpt]
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]

private theorem cutCapacity_eq_filter_sum (inst : ConstrainedMinCutInstance)
    (S : Finset { v : ℕ // v ∈ inst.vertexFinset }) :
    inst.toNetwork.cutCapacity S =
      ((inst.arcs.filter fun a ↦
          decide (a.1.1 ∈ S.image Subtype.val) &&
          decide (a.1.2 ∈ (Finset.univ \ S).image Subtype.val)).map Prod.snd).sum := by
  rw [Network.cutCapacity, ← sum_weighted_over_finsets]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  rfl

/-! ### Polynomial-Time Reduction from `SAT` (`fig:hardness`, `main.tex:916-925`) -/

/-- The Figure 3 (`fig:hardness`, `main.tex:916-925`) polynomial-time reduction from `SAT` to
`ConstrainedMinCut`: for a CNF formula `φ`, pick fresh terminals `s = φ.vars.sum + 1` and
`t = s + 1`, non-terminal vertices `CNF.distinctVars φ`, and unit-capacity edges `(s, u)` and
`(u, t)` for every distinct variable `u` of `φ`. -/
@[expose] def toConstrainedMinCut (φ : CNF ℕ) : ConstrainedMinCutInstance :=
  let vs := CNF.distinctVars φ
  let s := φ.vars.sum + 1
  let t := s + 1
  { vertices := vs
    source := s
    sink := t
    arcs := vs.flatMap fun u ↦ [((s, u), 1), ((u, t), 1)]
    formula := φ }

/-- The network produced by `toConstrainedMinCut φ` is a terminal flow network (`IsTerminalNetwork`)
with `source ≠ sink`. -/
theorem toConstrainedMinCut_terminal (φ : CNF ℕ) :
    let inst := toConstrainedMinCut φ
    inst.source ≠ inst.sink ∧ IsTerminalNetwork inst.toNetwork := by
  dsimp only [toConstrainedMinCut]
  refine ⟨by omega, ?_, ?_⟩
  · intro u
    simp only [ConstrainedMinCutInstance.toNetwork, arcCap]
    have hflt :
        (((CNF.distinctVars φ).flatMap fun w ↦
            [((φ.vars.sum + 1, w), 1), ((w, φ.vars.sum + 1 + 1), 1)]).filter
          fun a ↦ a.1.1 == u.val && a.1.2 == φ.vars.sum + 1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨w, hw, rfl | rfl⟩
      · have hwv : w ∈ φ.vars := CNF.mem_distinctVars.mp hw
        have hle : w ≤ φ.vars.sum := List.le_sum_of_mem hwv
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _; omega
      · simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _; omega
    simp [hflt]
  · intro v
    simp only [ConstrainedMinCutInstance.toNetwork, arcCap]
    have hflt :
        (((CNF.distinctVars φ).flatMap fun w ↦
            [((φ.vars.sum + 1, w), 1), ((w, φ.vars.sum + 1 + 1), 1)]).filter
          fun a ↦ a.1.1 == φ.vars.sum + 1 + 1 && a.1.2 == v.val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with ⟨w, hw, rfl | rfl⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        omega
      · have hwv : w ∈ φ.vars := CNF.mem_distinctVars.mp hw
        have hle : w ≤ φ.vars.sum := List.le_sum_of_mem hwv
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        omega
    simp [hflt]

private theorem toConstrainedMinCut_cutCapacity (φ : CNF ℕ)
    {S : Finset { v : ℕ // v ∈ (toConstrainedMinCut φ).vertexFinset }}
    (hS : (toConstrainedMinCut φ).toNetwork.IsCut S) :
    (toConstrainedMinCut φ).toNetwork.cutCapacity S = (CNF.distinctVars φ).length := by
  let inst := toConstrainedMinCut φ
  let A : Finset ℕ := S.image Subtype.val
  let B : Finset ℕ := (Finset.univ \ S).image Subtype.val
  rw [cutCapacity_eq_filter_sum inst S]
  have hsA : inst.source ∈ A := Finset.mem_image.mpr ⟨inst.toNetwork.s, hS.1, rfl⟩
  have htB : inst.sink ∈ B :=
    Finset.mem_image.mpr ⟨inst.toNetwork.t, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
  have hpart : ∀ u ∈ CNF.distinctVars φ, (u ∈ A ∧ u ∉ B) ∨ (u ∉ A ∧ u ∈ B) := by
    intro u hu
    have huV : u ∈ inst.vertexFinset := by
      simp [inst, toConstrainedMinCut, ConstrainedMinCutInstance.vertexFinset,
        ConstrainedMinCutInstance.allVertices, hu]
    by_cases hmem : (⟨u, huV⟩ : { v : ℕ // v ∈ inst.vertexFinset }) ∈ S
    · left
      refine ⟨Finset.mem_image.mpr ⟨⟨u, huV⟩, hmem, rfl⟩, ?_⟩
      intro hB
      rcases Finset.mem_image.mp hB with ⟨x, hx, hxu⟩
      have hxEq : x = ⟨u, huV⟩ := Subtype.ext hxu
      exact (Finset.mem_sdiff.mp hx).2 (hxEq ▸ hmem)
    · right
      refine ⟨?_, Finset.mem_image.mpr
        ⟨⟨u, huV⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩⟩
      intro hA
      rcases Finset.mem_image.mp hA with ⟨x, hx, hxu⟩
      have hxEq : x = ⟨u, huV⟩ := Subtype.ext hxu
      exact hmem (hxEq ▸ hx)
  have hsum : ∀ l : List ℕ, (∀ u ∈ l, (u ∈ A ∧ u ∉ B) ∨ (u ∉ A ∧ u ∈ B)) →
      (((l.flatMap fun u ↦ [((inst.source, u), 1), ((u, inst.sink), 1)]).filter
        fun a ↦ decide (a.1.1 ∈ A) && decide (a.1.2 ∈ B)).map Prod.snd).sum = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons u tl ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons,
        List.length_cons]
      have htl := ih fun w hw ↦ hl w (List.mem_cons_of_mem u hw)
      rcases hl u List.mem_cons_self with ⟨huA, huB⟩ | ⟨huA, huB⟩
      · simp [hsA, htB, huA, huB, htl]
        omega
      · simp [hsA, htB, huA, huB, htl]
        omega
  exact hsum (CNF.distinctVars φ) hpart

/-- **Correctness of the Figure 3 reduction** (`main.tex:916-925`): a CNF formula `φ` is
satisfiable if and only if `toConstrainedMinCut φ ∈ ConstrainedMinCut`. -/
theorem toConstrainedMinCut_mem_iff (φ : CNF ℕ) :
    toConstrainedMinCut φ ∈ ConstrainedMinCut ↔ φ ∈ SAT := by
  let inst := toConstrainedMinCut φ
  constructor
  · rintro ⟨_, S, _, heval⟩
    exact ⟨inst.cutToAssignment S, heval⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨(toConstrainedMinCut_terminal φ).1, ?_⟩
    let S : Finset { v : ℕ // v ∈ inst.vertexFinset } :=
      insert inst.toNetwork.s
        (Finset.univ.filter fun x ↦ x.val ∈ CNF.distinctVars φ ∧ σ x.val = true)
    have hScut : inst.toNetwork.IsCut S := by
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      intro ht
      rcases Finset.mem_insert.mp ht with hts | hflt
      · exact (toConstrainedMinCut_terminal φ).1 (congrArg Subtype.val hts).symm
      · have htv : inst.sink ∈ φ.vars := CNF.mem_distinctVars.mp (Finset.mem_filter.mp hflt).2.1
        have hle : inst.sink ≤ φ.vars.sum := List.le_sum_of_mem htv
        dsimp only [inst, toConstrainedMinCut] at hle
        omega
    have hSmc : inst.toNetwork.IsMinCut S := by
      refine ⟨hScut, fun T hT ↦ ?_⟩
      rw [toConstrainedMinCut_cutCapacity φ hScut, toConstrainedMinCut_cutCapacity φ hT]
    refine ⟨S, hSmc, ?_⟩
    rw [CNF.eval_congr (τ := σ)]
    · exact hσ
    · intro v hv
      have hv' : v ∈ φ.vars := hv
      have hvd : v ∈ CNF.distinctVars φ := CNF.mem_distinctVars.mpr hv'
      have hvV : v ∈ inst.vertexFinset := by
        simp [inst, toConstrainedMinCut, ConstrainedMinCutInstance.vertexFinset,
          ConstrainedMinCutInstance.allVertices, hvd]
      have hvs : v ≠ inst.source := by
        have hle := List.le_sum_of_mem hv'
        dsimp only [inst, toConstrainedMinCut]
        omega
      have hne_sub : (⟨v, hvV⟩ : { x : ℕ // x ∈ inst.vertexFinset }) ≠ inst.toNetwork.s :=
        fun h ↦ hvs (congrArg Subtype.val h)
      change (if hv0 : v ∈ inst.vertexFinset then decide (⟨v, hv0⟩ ∈ S) else false) = σ v
      simp [hvV, S, hne_sub, hvd]

/-- The Figure 3 reduction `toConstrainedMinCut` is computable in polynomial time. -/
theorem computableInPolyTime_toConstrainedMinCut :
    ComputableInPolyTime toConstrainedMinCut encCNF encConstrainedMinCut := by
  have hvs : ComputableInPolyTime (fun φ : CNF ℕ ↦ CNF.distinctVars φ) encCNF (encList encNat) := by
    fun_prop
  have hs : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.sum + 1) encCNF encNat := by
    have hsum : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.sum) encCNF encNat :=
      ComputableInPolyTime.binary_sum.comp SAT.computableInPolyTime_vars
    exact ComputableInPolyTime.binary_add' hsum (ComputableInPolyTime.const 1)
  have ht : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.vars.sum + 1 + 1) encCNF encNat :=
    ComputableInPolyTime.binary_add' hs (ComputableInPolyTime.const 1)
  have harcs : ComputableInPolyTime
      (fun φ : CNF ℕ ↦
        (CNF.distinctVars φ).flatMap fun u ↦
          [((φ.vars.sum + 1, u), 1), ((u, φ.vars.sum + 1 + 1), 1)])
      encCNF (encList encArc) := by
    refine ComputableInPolyTime.flatMapWithInput hvs ?_
    have hp1 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ ((p.1.vars.sum + 1, p.2), 1))
        (encPair encCNF encNat) encArc :=
      ((hs.comp (ComputableInPolyTime.fst encCNF encNat)).prod
        (ComputableInPolyTime.snd encCNF encNat)).prod
        (ComputableInPolyTime.const (encIn := encPair encCNF encNat) (encOut := encNat) 1)
    have hp2 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ ((p.2, p.1.vars.sum + 1 + 1), 1))
        (encPair encCNF encNat) encArc :=
      ((ComputableInPolyTime.snd encCNF encNat).prod
        (ht.comp (ComputableInPolyTime.fst encCNF encNat))).prod
        (ComputableInPolyTime.const (encIn := encPair encCNF encNat) (encOut := encNat) 1)
    have hnil : ComputableInPolyTime
        (fun _ : CNF ℕ × ℕ ↦ ([] : List ((ℕ × ℕ) × ℕ)))
        (encPair encCNF encNat) (encList encArc) :=
      ComputableInPolyTime.const []
    have hcons2 : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ [((p.2, p.1.vars.sum + 1 + 1), 1)])
        (encPair encCNF encNat) (encList encArc) :=
      ((ComputableInPolyTime.cons encArc).comp (hp2.prod hnil)).of_enc_eq fun _ ↦ rfl
    exact ((ComputableInPolyTime.cons encArc).comp (hp1.prod hcons2)).of_enc_eq fun _ ↦ rfl
  unfold toConstrainedMinCut
  dsimp only
  exact encConstrainedMinCut_mk_polyTime hvs hs ht harcs ComputableInPolyTime.id'

/-- `SAT` reduces in polynomial time to `ConstrainedMinCut`. -/
theorem polyTimeReducible_SAT_ConstrainedMinCut :
    PolyTimeReducible encCNF encConstrainedMinCut SAT ConstrainedMinCut :=
  ⟨toConstrainedMinCut, computableInPolyTime_toConstrainedMinCut,
    fun φ ↦ (toConstrainedMinCut_mem_iff φ).symm⟩

/-! ### NP Membership via Cut-and-Flow Strong-Duality Certificates -/

private def cutBit (inst : ConstrainedMinCutInstance) (mask : List Bool) (v : ℕ) : Bool :=
  inst.allVertices.contains v && mask.getD (inst.allVertices.idxOf v) false

private def zipInFlow (inst : ConstrainedMinCutInstance) (arcFlows : List ℕ) (v : ℕ) : ℕ :=
  (((inst.arcs.zip arcFlows).filter fun p ↦ p.1.1.2 == v).map Prod.snd).sum

private def zipOutFlow (inst : ConstrainedMinCutInstance) (arcFlows : List ℕ) (v : ℕ) : ℕ :=
  (((inst.arcs.zip arcFlows).filter fun p ↦ p.1.1.1 == v).map Prod.snd).sum

private def cutCapList (inst : ConstrainedMinCutInstance) (mask : List Bool) : ℕ :=
  ((inst.arcs.filter fun a ↦
      cutBit inst mask a.1.1 && (inst.allVertices.contains a.1.2 && !cutBit inst mask a.1.2)).map
    Prod.snd).sum

/-- Polynomial-time deterministic witness checker for `ConstrainedMinCut`. Given an instance
`inst` and a witness `(mask, arcFlows)` encoding the source side `S` (indexed by first occurrence
in `inst.allVertices`) and per-arc integral flow values `arcFlows`, checks:
1. `source ≠ sink`, `source ∈ S`, `sink ∉ S`;
2. `arcFlows.length = inst.arcs.length`, every arc flow obeys its capacity and vanishes on arcs
   whose endpoints do not both belong to `inst.allVertices`;
3. flow conservation holds at every non-terminal vertex in `inst.allVertices`;
4. strong duality `outFlow(s) = inFlow(s) + cutCapacity(S)` holds (certifying `IsMinCut S`);
5. `inst.formula` evaluates to `true` under `cutBit inst mask`. -/
private def cmcCheck (x : ConstrainedMinCutInstance × (List Bool × List ℕ)) : Bool :=
  let inst := x.1
  let mask := x.2.1
  let arcFlows := x.2.2
  let paired := inst.arcs.zip arcFlows
  decide (inst.source ≠ inst.sink) &&
  cutBit inst mask inst.source &&
  !cutBit inst mask inst.sink &&
  (arcFlows.length == inst.arcs.length) &&
  (paired.all fun p ↦
    decide (p.2 ≤ p.1.2) &&
      ((inst.allVertices.contains p.1.1.1 && inst.allVertices.contains p.1.1.2) || p.2 == 0)) &&
  (inst.allVertices.all fun v ↦
    v == inst.source || v == inst.sink ||
      zipInFlow inst arcFlows v == zipOutFlow inst arcFlows v) &&
  (zipOutFlow inst arcFlows inst.source ==
    zipInFlow inst arcFlows inst.source + cutCapList inst mask) &&
  inst.formula.eval (cutBit inst mask)

private theorem sum_zip_le_sum_arcs (arcs : List ((ℕ × ℕ) × ℕ)) (flows : List ℕ)
    (P : ((ℕ × ℕ) × ℕ) → Bool)
    (hle : ∀ p ∈ arcs.zip flows, p.2 ≤ p.1.2) :
    (((arcs.zip flows).filter fun p ↦ P p.1).map Prod.snd).sum ≤
      ((arcs.filter P).map Prod.snd).sum := by
  induction arcs generalizing flows with
  | nil => simp
  | cons a rest ih =>
    cases flows with
    | nil => simp
    | cons fl fls =>
      simp only [List.zip_cons_cons, List.filter_cons]
      have hhd : fl ≤ a.2 := hle (a, fl) List.mem_cons_self
      have htl := ih fls fun p hp ↦ hle p (List.mem_cons_of_mem _ hp)
      cases P a <;> simp <;> omega

private theorem filter_zip_endpoints_eq (l : List (((ℕ × ℕ) × ℕ) × ℕ)) (V : Finset ℕ)
    (hsupp : ∀ p ∈ l, (p.1.1.1 ∈ V ∧ p.1.1.2 ∈ V) ∨ p.2 = 0)
    (P : ℕ × ℕ → Bool) :
    ((l.filter fun p ↦ decide (p.1.1.1 ∈ V) && decide (p.1.1.2 ∈ V) && P p.1.1).map Prod.snd).sum =
    ((l.filter fun p ↦ P p.1.1).map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    have hhd := hsupp hd List.mem_cons_self
    have htl := ih fun p hp ↦ hsupp p (List.mem_cons_of_mem _ hp)
    simp only [List.filter_cons]
    rcases hhd with ⟨h1, h2⟩ | h0
    · simp only [h1, h2, decide_true, Bool.true_and]
      cases hP : P hd.1.1 <;> simp [htl]
    · cases h1 : decide (hd.1.1.1 ∈ V) <;> cases h2 : decide (hd.1.1.2 ∈ V) <;>
        cases hP : P hd.1.1 <;> simp [h0, htl]

private theorem cmcCheck_sound (inst : ConstrainedMinCutInstance) (w : List Bool × List ℕ)
    (h : cmcCheck (inst, w) = true) : inst ∈ ConstrainedMinCut := by
  rcases w with ⟨mask, arcFlows⟩
  unfold cmcCheck at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hst, hsCut⟩, htCut⟩, _hlen⟩, harcs⟩, hcons⟩, hdual⟩, heval⟩
  let S : Finset { v : ℕ // v ∈ inst.vertexFinset } :=
    Finset.univ.filter fun x ↦ cutBit inst mask x.val = true
  have hScut : inst.toNetwork.IsCut S := by
    refine ⟨?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        ConstrainedMinCutInstance.toNetwork]
      exact hsCut
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        ConstrainedMinCutInstance.toNetwork]
      rw [htCut]; simp
  have hsupp : ∀ p ∈ inst.arcs.zip arcFlows,
      (p.1.1.1 ∈ inst.vertexFinset ∧ p.1.1.2 ∈ inst.vertexFinset) ∨ p.2 = 0 := by
    intro p hp
    rcases (harcs p hp).2 with ⟨h1, h2⟩ | h0
    · left
      exact ⟨List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩
    · right; exact h0
  let fFun : { v : ℕ // v ∈ inst.vertexFinset } → { v : ℕ // v ∈ inst.vertexFinset } → ℕ :=
    fun u v ↦
      (((inst.arcs.zip arcFlows).filter fun p ↦ p.1.1.1 == u.val && p.1.1.2 == v.val).map
        Prod.snd).sum
  have hin_eq : ∀ v : { x : ℕ // x ∈ inst.vertexFinset },
      (∑ u : { x : ℕ // x ∈ inst.vertexFinset }, fFun u v) = zipInFlow inst arcFlows v.val := by
    intro v
    have h1 : (∑ u : { x : ℕ // x ∈ inst.vertexFinset }, fFun u v) =
        ∑ u ∈ inst.vertexFinset, ∑ w ∈ ({v.val} : Finset ℕ),
          ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
              fun a ↦ a.1.1 == u && a.1.2 == w).map Prod.snd).sum := by
      rw [← Finset.sum_attach inst.vertexFinset]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.sum_singleton, fFun, List.filter_map, List.map_map]
      rfl
    rw [h1, sum_weighted_over_finsets _ inst.vertexFinset {v.val}]
    have h2 :
        ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
            fun a ↦ decide (a.1.1 ∈ inst.vertexFinset) && decide (a.1.2 ∈ ({v.val} : Finset ℕ))).map
          Prod.snd).sum =
        (((inst.arcs.zip arcFlows).filter fun p ↦
            decide (p.1.1.1 ∈ inst.vertexFinset) && decide (p.1.1.2 ∈ inst.vertexFinset) &&
              (p.1.1.2 == v.val)).map Prod.snd).sum := by
      simp only [List.filter_map, List.map_map]
      congr 2
      refine List.filter_congr fun p _ ↦ ?_
      by_cases hvp : p.1.1.2 = v.val
      · simp [hvp, v.2]
      · simp [hvp]
    rw [h2, filter_zip_endpoints_eq (inst.arcs.zip arcFlows) inst.vertexFinset hsupp
      (fun e ↦ e.2 == v.val)]
    rfl
  have hout_eq : ∀ v : { x : ℕ // x ∈ inst.vertexFinset },
      (∑ w : { x : ℕ // x ∈ inst.vertexFinset }, fFun v w) = zipOutFlow inst arcFlows v.val := by
    intro v
    have h1 : (∑ w : { x : ℕ // x ∈ inst.vertexFinset }, fFun v w) =
        ∑ u ∈ ({v.val} : Finset ℕ), ∑ w ∈ inst.vertexFinset,
          ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
              fun a ↦ a.1.1 == u && a.1.2 == w).map Prod.snd).sum := by
      simp only [Finset.sum_singleton]
      rw [← Finset.sum_attach inst.vertexFinset]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [fFun, List.filter_map, List.map_map]
      rfl
    rw [h1, sum_weighted_over_finsets _ {v.val} inst.vertexFinset]
    have h2 :
        ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
            fun a ↦ decide (a.1.1 ∈ ({v.val} : Finset ℕ)) && decide (a.1.2 ∈ inst.vertexFinset)).map
          Prod.snd).sum =
        (((inst.arcs.zip arcFlows).filter fun p ↦
            decide (p.1.1.1 ∈ inst.vertexFinset) && decide (p.1.1.2 ∈ inst.vertexFinset) &&
              (p.1.1.1 == v.val)).map Prod.snd).sum := by
      simp only [List.filter_map, List.map_map]
      congr 2
      refine List.filter_congr fun p _ ↦ ?_
      by_cases hvp : p.1.1.1 = v.val
      · simp [hvp, v.2]
      · simp [hvp]
    rw [h2, filter_zip_endpoints_eq (inst.arcs.zip arcFlows) inst.vertexFinset hsupp
      (fun e ↦ e.1 == v.val)]
    rfl
  let f : inst.toNetwork.Flow :=
    { toFun := fFun
      le_cap := fun u v ↦
        sum_zip_le_sum_arcs inst.arcs arcFlows (fun a ↦ a.1.1 == u.val && a.1.2 == v.val)
          (fun p hp ↦ (harcs p hp).1)
      conserve := fun v hvs hvt ↦ by
        rw [hin_eq v, hout_eq v]
        have hvall : v.val ∈ inst.allVertices := List.mem_toFinset.mp v.2
        have hne_s : v.val ≠ inst.source := fun heq ↦ hvs (Subtype.ext heq)
        have hne_t : v.val ≠ inst.sink := fun heq ↦ hvt (Subtype.ext heq)
        rcases hcons v.val hvall with (heq | heq) | heq
        · exact absurd heq hne_s
        · exact absurd heq hne_t
        · exact heq }
  have hcutCap : inst.toNetwork.cutCapacity S = cutCapList inst mask := by
    let A : Finset ℕ := S.image Subtype.val
    let B : Finset ℕ := (Finset.univ \ S).image Subtype.val
    rw [cutCapacity_eq_filter_sum inst S]
    unfold cutCapList
    congr 2
    refine List.filter_congr fun a _ ↦ ?_
    have hA : decide (a.1.1 ∈ A) = cutBit inst mask a.1.1 := by
      cases hcb : cutBit inst mask a.1.1
      · simp only [decide_eq_false_iff_not, A, Finset.mem_image, not_exists, not_and]
        intro x hx hxe
        have hx1 := (Finset.mem_filter.mp hx).2
        rw [hxe] at hx1
        rw [hcb] at hx1
        exact Bool.false_ne_true hx1
      · simp only [decide_eq_true_eq, A, Finset.mem_image]
        have hv : a.1.1 ∈ inst.vertexFinset := by
          unfold cutBit at hcb
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hcb
          exact List.mem_toFinset.mpr hcb.1
        exact ⟨⟨a.1.1, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcb⟩, rfl⟩
    have hB : decide (a.1.2 ∈ B) =
        (inst.allVertices.contains a.1.2 && !cutBit inst mask a.1.2) := by
      by_cases hv : a.1.2 ∈ inst.allVertices
      · have hvF : a.1.2 ∈ inst.vertexFinset := List.mem_toFinset.mpr hv
        cases hcb : cutBit inst mask a.1.2
        · simp only [List.contains_iff_mem.mpr hv, Bool.not_false, Bool.and_true,
            decide_eq_true_eq, B, Finset.mem_image]
          refine ⟨⟨a.1.2, hvF⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp [S, hcb]
        · simp only [List.contains_iff_mem.mpr hv, Bool.not_true, Bool.and_false,
            decide_eq_false_iff_not, B, Finset.mem_image, not_exists, not_and]
          intro x hx hxe
          have hxnot := (Finset.mem_sdiff.mp hx).2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxnot
          rw [hxe] at hxnot
          exact hxnot hcb
      · have hcont : inst.allVertices.contains a.1.2 = false := by
          cases hc : inst.allVertices.contains a.1.2
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hv
        simp only [hcont, Bool.false_and, decide_eq_false_iff_not, B, Finset.mem_image,
          not_exists, not_and]
        intro x _ hxe
        exact hv (List.mem_toFinset.mp (hxe ▸ x.2))
    rw [hA, hB]
  have hfval : f.value = (inst.toNetwork.cutCapacity S : ℤ) := by
    unfold Network.Flow.value Network.Flow.netOut
    have hout_s :
        (∑ w, (f inst.toNetwork.s w : ℤ)) = (zipOutFlow inst arcFlows inst.source : ℤ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (hout_eq inst.toNetwork.s)
    have hin_s :
        (∑ u, (f u inst.toNetwork.s : ℤ)) = (zipInFlow inst arcFlows inst.source : ℤ) := by
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (hin_eq inst.toNetwork.s)
    rw [hout_s, hin_s, hcutCap, hdual]
    omega
  have hSmc : inst.toNetwork.IsMinCut S := by
    refine ⟨hScut, fun T hT ↦ ?_⟩
    have hle := f.value_le_cutCapacity hT
    rw [hfval] at hle
    exact Int.ofNat_le.mp hle
  have hass : inst.cutToAssignment S = cutBit inst mask := by
    funext v
    by_cases hv : v ∈ inst.vertexFinset
    · simp only [ConstrainedMinCutInstance.cutToAssignment, hv, ↓reduceDIte, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases cutBit inst mask v <;> rfl
    · have hvnot : v ∉ inst.allVertices := fun h ↦ hv (List.mem_toFinset.mpr h)
      have hcont : inst.allVertices.contains v = false := by
        cases hc : inst.allVertices.contains v
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hvnot
      simp only [ConstrainedMinCutInstance.cutToAssignment, hv, ↓reduceDIte, cutBit, hcont,
        Bool.false_and]
  exact ⟨hst, S, hSmc, hass.symm ▸ heval⟩

private theorem exists_arcFlows_of_budget (arcs : List ((ℕ × ℕ) × ℕ)) (rem : ℕ → ℕ → ℕ)
    (hle : ∀ u v, rem u v ≤ arcCap arcs u v) :
    ∃ flows : List ℕ,
      flows.length = arcs.length ∧
      (∀ p ∈ arcs.zip flows, p.2 ≤ p.1.2 ∧ (rem p.1.1.1 p.1.1.2 = 0 → p.2 = 0)) ∧
      (∀ u v, (((arcs.zip flows).filter fun p ↦ p.1.1.1 == u && p.1.1.2 == v).map
        Prod.snd).sum = rem u v) := by
  induction arcs generalizing rem with
  | nil =>
    refine ⟨[], rfl, by simp, fun u v ↦ ?_⟩
    have h0 := hle u v
    simp only [arcCap, List.filter_nil, List.map_nil, List.sum_nil, Nat.le_zero] at h0
    simp [h0]
  | cons a rest ih =>
    rcases a with ⟨⟨x, y⟩, c⟩
    let fl : ℕ := min (rem x y) c
    let rem' : ℕ → ℕ → ℕ := fun u v ↦ if u = x ∧ v = y then rem x y - fl else rem u v
    have hle' : ∀ u v, rem' u v ≤ arcCap rest u v := by
      intro u v
      have h0 := hle u v
      simp only [arcCap, List.filter_cons] at h0
      by_cases hxy : u = x ∧ v = y
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons] at h0
        simp only [rem', and_self, ↓reduceIte]
        unfold arcCap
        have : fl = min (rem u v) c := rfl
        omega
      · have hb : (x == u && y == v) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0
        simp only [rem', hxy, ↓reduceIte]
        exact h0
    obtain ⟨fls, hlen, hmem, hsum⟩ := ih rem' hle'
    refine ⟨fl :: fls, by simp [hlen], ?_, ?_⟩
    · intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · refine ⟨Nat.min_le_right _ _, fun h0 ↦ ?_⟩
        simp [fl, h0]
      · refine ⟨(hmem p hp').1, fun h0 ↦ (hmem p hp').2 ?_⟩
        simp only [rem']
        split_ifs with hxy
        · rcases hxy with ⟨h1, h2⟩; rw [← h1, ← h2, h0]; simp
        · exact h0
    · intro u v
      simp only [List.zip_cons_cons, List.filter_cons]
      by_cases hxy : u = x ∧ v = y
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [hsum u v]
        simp only [rem', and_self, ↓reduceIte]
        have : fl ≤ rem u v := Nat.min_le_left _ _
        omega
      · have hb : (x == u && y == v) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [hsum u v]
        simp [rem', hxy]

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  have h1 : (encNat a).length = a.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
  have h2 : (encNat b).length = b.size := by
    rw [encNat_apply, Nat.size_eq_bits_len]
  rw [h1, h2]
  exact Nat.size_le_size h

private theorem length_encList_flows_le_arcs (arcs : List ((ℕ × ℕ) × ℕ)) (flows : List ℕ)
    (hlen : flows.length = arcs.length)
    (hle : ∀ p ∈ arcs.zip flows, p.2 ≤ p.1.2) :
    (encList encNat flows).length ≤ (encList encArc arcs).length := by
  induction arcs generalizing flows with
  | nil =>
    cases flows with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    cases flows with
    | nil => simp at hlen
    | cons fl fls =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhd : fl ≤ a.2 := hle (a, fl) List.mem_cons_self
      have htl := ih fls hlen fun p hp ↦ hle p (List.mem_cons_of_mem _ hp)
      have hbit : (encNat fl).length ≤ (encArc a).length := by
        calc (encNat fl).length
            ≤ (encNat a.2).length := length_encNat_le_of_le hhd
          _ ≤ (encArc a).length := by
              simp only [encArc, length_encPair]
              omega
      simp only [length_encList, List.map_cons, List.sum_cons] at htl ⊢
      omega

private theorem cmcCheck_complete (inst : ConstrainedMinCutInstance)
    (h : inst ∈ ConstrainedMinCut) :
    ∃ w : List Bool × List ℕ, cmcCheck (inst, w) = true ∧
      (encPair encBits (encList encNat) w).length ≤
        (Polynomial.C 3 * Polynomial.X + Polynomial.C 5).eval
          (encConstrainedMinCut inst).length := by
  rcases h with ⟨hst, S, hSmc, heval⟩
  have hst_net : inst.toNetwork.s ≠ inst.toNetwork.t := fun heq ↦ hst (congrArg Subtype.val heq)
  obtain ⟨f, T, _hfmax, hTmc, hfT⟩ := inst.toNetwork.exists_maxFlow_eq_minCut hst_net
  have hfval : f.value = (inst.toNetwork.cutCapacity S : ℤ) := by
    have h1 := hSmc.2 T hTmc.1
    have h2 := hTmc.2 S hSmc.1
    have hcap_eq : inst.toNetwork.cutCapacity S = inst.toNetwork.cutCapacity T := le_antisymm h1 h2
    rw [hcap_eq, ← hfT]
  let mask : List Bool := inst.allVertices.map (inst.cutToAssignment S)
  have hcutBit_eq : cutBit inst mask = inst.cutToAssignment S := by
    funext v
    by_cases hv : v ∈ inst.allVertices
    · have hidx : inst.allVertices.idxOf v < inst.allVertices.length :=
        List.idxOf_lt_length_iff.mpr hv
      have hget : mask.getD (inst.allVertices.idxOf v) false = inst.cutToAssignment S v := by
        simp only [mask, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some,
          List.getElem_idxOf]
      simp only [cutBit, List.contains_iff_mem.mpr hv, Bool.true_and, hget]
    · have hcont : inst.allVertices.contains v = false := by
        cases hc : inst.allVertices.contains v
        · rfl
        · exact absurd (List.contains_iff_mem.mp hc) hv
      have hvF : v ∉ inst.vertexFinset := fun h ↦ hv (List.mem_toFinset.mp h)
      simp only [cutBit, hcont, Bool.false_and, ConstrainedMinCutInstance.cutToAssignment, hvF,
        ↓reduceDIte]
  let rem : ℕ → ℕ → ℕ := fun u v ↦
    if hu : u ∈ inst.vertexFinset then
      if hv : v ∈ inst.vertexFinset then f ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else 0
  have hrem_le : ∀ u v, rem u v ≤ arcCap inst.arcs u v := by
    intro u v
    dsimp only [rem]
    split_ifs with hu hv
    · exact f.le_cap ⟨u, hu⟩ ⟨v, hv⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  obtain ⟨arcFlows, hlen, hmem, hsum⟩ := exists_arcFlows_of_budget inst.arcs rem hrem_le
  have hsupp : ∀ p ∈ inst.arcs.zip arcFlows,
      (p.1.1.1 ∈ inst.vertexFinset ∧ p.1.1.2 ∈ inst.vertexFinset) ∨ p.2 = 0 := by
    intro p hp
    by_cases h1 : p.1.1.1 ∈ inst.vertexFinset
    · by_cases h2 : p.1.1.2 ∈ inst.vertexFinset
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ((hmem p hp).2 (by simp [rem, h1, h2]))
    · exact Or.inr ((hmem p hp).2 (by simp [rem, h1]))
  have hin_eq : ∀ v : { x : ℕ // x ∈ inst.vertexFinset },
      zipInFlow inst arcFlows v.val = ∑ u : { x : ℕ // x ∈ inst.vertexFinset }, f u v := by
    intro v
    symm
    have h1 : (∑ u : { x : ℕ // x ∈ inst.vertexFinset }, f u v) =
        ∑ u ∈ inst.vertexFinset, ∑ w ∈ ({v.val} : Finset ℕ),
          ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
              fun a ↦ a.1.1 == u && a.1.2 == w).map Prod.snd).sum := by
      rw [← Finset.sum_attach inst.vertexFinset]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.sum_singleton, List.filter_map, List.map_map]
      have hsu := hsum u.val v.val
      simp only [rem, u.2, v.2, ↓reduceDIte] at hsu
      exact hsu.symm
    rw [h1, sum_weighted_over_finsets _ inst.vertexFinset {v.val}]
    have h2 :
        ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
            fun a ↦ decide (a.1.1 ∈ inst.vertexFinset) && decide (a.1.2 ∈ ({v.val} : Finset ℕ))).map
          Prod.snd).sum =
        (((inst.arcs.zip arcFlows).filter fun p ↦
            decide (p.1.1.1 ∈ inst.vertexFinset) && decide (p.1.1.2 ∈ inst.vertexFinset) &&
              (p.1.1.2 == v.val)).map Prod.snd).sum := by
      simp only [List.filter_map, List.map_map]
      congr 2
      refine List.filter_congr fun p _ ↦ ?_
      by_cases hvp : p.1.1.2 = v.val
      · simp [hvp, v.2]
      · simp [hvp]
    rw [h2, filter_zip_endpoints_eq (inst.arcs.zip arcFlows) inst.vertexFinset hsupp
      (fun e ↦ e.2 == v.val)]
    rfl
  have hout_eq : ∀ v : { x : ℕ // x ∈ inst.vertexFinset },
      zipOutFlow inst arcFlows v.val = ∑ w : { x : ℕ // x ∈ inst.vertexFinset }, f v w := by
    intro v
    symm
    have h1 : (∑ w : { x : ℕ // x ∈ inst.vertexFinset }, f v w) =
        ∑ u ∈ ({v.val} : Finset ℕ), ∑ w ∈ inst.vertexFinset,
          ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
              fun a ↦ a.1.1 == u && a.1.2 == w).map Prod.snd).sum := by
      simp only [Finset.sum_singleton]
      rw [← Finset.sum_attach inst.vertexFinset]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [List.filter_map, List.map_map]
      have hsu := hsum v.val w.val
      simp only [rem, v.2, w.2, ↓reduceDIte] at hsu
      exact hsu.symm
    rw [h1, sum_weighted_over_finsets _ {v.val} inst.vertexFinset]
    have h2 :
        ((((inst.arcs.zip arcFlows).map fun p ↦ (p.1.1, p.2)).filter
            fun a ↦ decide (a.1.1 ∈ ({v.val} : Finset ℕ)) && decide (a.1.2 ∈ inst.vertexFinset)).map
          Prod.snd).sum =
        (((inst.arcs.zip arcFlows).filter fun p ↦
            decide (p.1.1.1 ∈ inst.vertexFinset) && decide (p.1.1.2 ∈ inst.vertexFinset) &&
              (p.1.1.1 == v.val)).map Prod.snd).sum := by
      simp only [List.filter_map, List.map_map]
      congr 2
      refine List.filter_congr fun p _ ↦ ?_
      by_cases hvp : p.1.1.1 = v.val
      · simp [hvp, v.2]
      · simp [hvp]
    rw [h2, filter_zip_endpoints_eq (inst.arcs.zip arcFlows) inst.vertexFinset hsupp
      (fun e ↦ e.1 == v.val)]
    rfl
  have hcutCap : cutCapList inst mask = inst.toNetwork.cutCapacity S := by
    let A : Finset ℕ := S.image Subtype.val
    let B : Finset ℕ := (Finset.univ \ S).image Subtype.val
    symm
    rw [cutCapacity_eq_filter_sum inst S]
    unfold cutCapList
    congr 2
    refine List.filter_congr fun a _ ↦ ?_
    rw [hcutBit_eq]
    have hA : decide (a.1.1 ∈ A) = inst.cutToAssignment S a.1.1 := by
      by_cases hv : a.1.1 ∈ inst.vertexFinset
      · simp only [ConstrainedMinCutInstance.cutToAssignment, hv, ↓reduceDIte,
          decide_eq_decide]
        exact ⟨fun h ↦ by
            rcases Finset.mem_image.mp h with ⟨x, hx, hxe⟩
            have : x = ⟨a.1.1, hv⟩ := Subtype.ext hxe
            exact this ▸ hx,
          fun h ↦ Finset.mem_image.mpr ⟨⟨a.1.1, hv⟩, h, rfl⟩⟩
      · simp only [ConstrainedMinCutInstance.cutToAssignment, hv, ↓reduceDIte,
          decide_eq_false_iff_not, A, Finset.mem_image, not_exists, not_and]
        intro x _ hxe
        exact hv (hxe ▸ x.2)
    have hB : decide (a.1.2 ∈ B) =
        (inst.allVertices.contains a.1.2 && !inst.cutToAssignment S a.1.2) := by
      by_cases hv : a.1.2 ∈ inst.allVertices
      · have hvF : a.1.2 ∈ inst.vertexFinset := List.mem_toFinset.mpr hv
        by_cases hmem : (⟨a.1.2, hvF⟩ : { v : ℕ // v ∈ inst.vertexFinset }) ∈ S
        · simp only [List.contains_iff_mem.mpr hv, Bool.true_and,
            ConstrainedMinCutInstance.cutToAssignment, hvF, ↓reduceDIte, hmem, decide_true,
            Bool.not_true, decide_eq_false_iff_not, B, Finset.mem_image, not_exists, not_and]
          intro x hx hxe
          have hxEq : x = ⟨a.1.2, hvF⟩ := Subtype.ext hxe
          exact (Finset.mem_sdiff.mp hx).2 (hxEq ▸ hmem)
        · simp only [List.contains_iff_mem.mpr hv, Bool.true_and,
            ConstrainedMinCutInstance.cutToAssignment, hvF, ↓reduceDIte, hmem, decide_false,
            Bool.not_false, decide_eq_true_eq, B, Finset.mem_image]
          exact ⟨⟨a.1.2, hvF⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
      · have hcont : inst.allVertices.contains a.1.2 = false := by
          cases hc : inst.allVertices.contains a.1.2
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hv
        simp only [hcont, Bool.false_and, decide_eq_false_iff_not, B, Finset.mem_image,
          not_exists, not_and]
        intro x _ hxe
        exact hv (List.mem_toFinset.mp (hxe ▸ x.2))
    rw [hA, hB]
  refine ⟨(mask, arcFlows), ?_, ?_⟩
  · unfold cmcCheck
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨⟨⟨hst, ?_⟩, ?_⟩, hlen⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hcutBit_eq]
      have hsV : inst.source ∈ inst.vertexFinset := inst.toNetwork.s.2
      simp only [ConstrainedMinCutInstance.cutToAssignment, hsV, ↓reduceDIte, decide_eq_true_eq]
      exact hSmc.1.1
    · rw [hcutBit_eq]
      have htV : inst.sink ∈ inst.vertexFinset := inst.toNetwork.t.2
      simp only [ConstrainedMinCutInstance.cutToAssignment, htV, ↓reduceDIte,
        decide_eq_false_iff_not]
      exact hSmc.1.2
    · intro p hp
      refine ⟨(hmem p hp).1, ?_⟩
      rcases hsupp p hp with ⟨h1, h2⟩ | h0
      · exact Or.inl ⟨List.mem_toFinset.mp h1, List.mem_toFinset.mp h2⟩
      · exact Or.inr h0
    · intro v hv
      by_cases hvs : v = inst.source
      · exact Or.inl (Or.inl hvs)
      · by_cases hvt : v = inst.sink
        · exact Or.inl (Or.inr hvt)
        · right
          let vx : { x : ℕ // x ∈ inst.vertexFinset } := ⟨v, List.mem_toFinset.mpr hv⟩
          rw [hin_eq vx, hout_eq vx]
          exact f.conserve vx (fun h ↦ hvs (congrArg Subtype.val h))
            (fun h ↦ hvt (congrArg Subtype.val h))
    · change zipOutFlow inst arcFlows inst.toNetwork.s.val =
        zipInFlow inst arcFlows inst.toNetwork.s.val + cutCapList inst mask
      rw [hout_eq inst.toNetwork.s, hin_eq inst.toNetwork.s, hcutCap]
      have hval_int : ((∑ w, f inst.toNetwork.s w : ℕ) : ℤ) -
          ((∑ u, f u inst.toNetwork.s : ℕ) : ℤ) = (inst.toNetwork.cutCapacity S : ℤ) := by
        simpa [Network.Flow.value, Network.Flow.netOut] using hfval
      omega
    · rw [hcutBit_eq]
      exact heval
  · have henc : encConstrainedMinCut inst =
        encCMCFields (inst.vertices, inst.source, inst.sink, inst.arcs, inst.formula) := rfl
    have hverts_len : inst.vertices.length ≤ (encConstrainedMinCut inst).length := by
      calc inst.vertices.length
          ≤ (encList encNat inst.vertices).length := length_le_length_encList _ _
        _ ≤ (encConstrainedMinCut inst).length := by
            rw [henc]
            simp only [encCMCFields, length_encPair]
            omega
    have harcs_len : (encList encNat arcFlows).length ≤ (encConstrainedMinCut inst).length := by
      calc (encList encNat arcFlows).length
          ≤ (encList encArc inst.arcs).length :=
            length_encList_flows_le_arcs inst.arcs arcFlows hlen (fun p hp ↦ (hmem p hp).1)
        _ ≤ (encConstrainedMinCut inst).length := by
            rw [henc]
            simp only [encCMCFields, length_encPair]
            omega
    have hmask_len : mask.length = inst.vertices.length + 2 := by
      simp [mask, ConstrainedMinCutInstance.allVertices]
    simp only [length_encPair, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hmask_len]
    omega

private theorem computableInPolyTime_allVertices {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut) :
    ComputableInPolyTime (fun x ↦ (g x).allVertices) encIn (encList encNat) := by
  unfold ConstrainedMinCutInstance.allVertices
  have h1 := encConstrainedMinCut_source_polyTime hg
  have h2 := encConstrainedMinCut_sink_polyTime hg
  have h3 := encConstrainedMinCut_vertices_polyTime hg
  exact (ComputableInPolyTime.cons encNat).comp
    (h1.prod ((ComputableInPolyTime.cons encNat).comp (h2.prod h3)))

private theorem computableInPolyTime_cutBit {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance} {m : γ → List Bool} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut)
    (hm : ComputableInPolyTime m encIn encBits)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ cutBit (g x) (m x) (v x)) encIn encBool := by
  unfold cutBit
  have hav := computableInPolyTime_allVertices hg
  have hcont : ComputableInPolyTime (fun x ↦ (g x).allVertices.contains (v x)) encIn encBool :=
    ComputableInPolyTime.contains hav hv
  have hidx : ComputableInPolyTime (fun x ↦ (g x).allVertices.idxOf (v x)) encIn encUnary :=
    ComputableInPolyTime.idxOfWithInput hav hv
  have hget : ComputableInPolyTime
      (fun x ↦ (m x).getD ((g x).allVertices.idxOf (v x)) false) encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hm hidx false
  exact ComputableInPolyTime.bool_and' hcont hget

private theorem computableInPolyTime_zipInFlow {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance} {fl : γ → List ℕ} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ zipInFlow (g x) (fl x) (v x)) encIn encNat := by
  unfold zipInFlow
  have hzip : ComputableInPolyTime (fun x ↦ (g x).arcs.zip (fl x)) encIn
      (encList (encPair encArc encNat)) :=
    (ComputableInPolyTime.zip encArc encNat).comp ((encConstrainedMinCut_arcs_polyTime hg).prod hfl)
  have hflt : ComputableInPolyTime
      (fun x ↦ ((g x).arcs.zip (fl x)).filter fun p ↦ p.1.1.2 == v x)
      encIn (encList (encPair encArc encNat)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hl : ComputableInPolyTime (fun q : γ × (((ℕ × ℕ) × ℕ) × ℕ) ↦ q.2.1.1.2)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    have hr : ComputableInPolyTime (fun q : γ × (((ℕ × ℕ) × ℕ) × ℕ) ↦ v q.1)
        (encPair encIn (encPair encArc encNat)) encNat :=
      hv.comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.beq hl hr
  exact ComputableInPolyTime.binary_sum.comp
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encArc encNat)).comp hflt)

private theorem computableInPolyTime_zipOutFlow {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → ConstrainedMinCutInstance} {fl : γ → List ℕ} {v : γ → ℕ}
    (hg : ComputableInPolyTime g encIn encConstrainedMinCut)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ zipOutFlow (g x) (fl x) (v x)) encIn encNat := by
  unfold zipOutFlow
  have hzip : ComputableInPolyTime (fun x ↦ (g x).arcs.zip (fl x)) encIn
      (encList (encPair encArc encNat)) :=
    (ComputableInPolyTime.zip encArc encNat).comp ((encConstrainedMinCut_arcs_polyTime hg).prod hfl)
  have hflt : ComputableInPolyTime
      (fun x ↦ ((g x).arcs.zip (fl x)).filter fun p ↦ p.1.1.1 == v x)
      encIn (encList (encPair encArc encNat)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    have hl : ComputableInPolyTime (fun q : γ × (((ℕ × ℕ) × ℕ) × ℕ) ↦ q.2.1.1.1)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    have hr : ComputableInPolyTime (fun q : γ × (((ℕ × ℕ) × ℕ) × ℕ) ↦ v q.1)
        (encPair encIn (encPair encArc encNat)) encNat :=
      hv.comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.beq hl hr
  exact ComputableInPolyTime.binary_sum.comp
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encArc encNat)).comp hflt)

private theorem computableInPolyTime_cmcCheck :
    ComputableInPolyTime cmcCheck
      (encPair encConstrainedMinCut (encPair encBits (encList encNat))) encBool := by
  unfold cmcCheck
  let encIn := encPair encConstrainedMinCut (encPair encBits (encList encNat))
  have hg : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ x.1) encIn encConstrainedMinCut :=
    ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ x.2.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hfl : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ x.2.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hs := encConstrainedMinCut_source_polyTime hg
  have ht := encConstrainedMinCut_sink_polyTime hg
  have harcs := encConstrainedMinCut_arcs_polyTime hg
  have hav := computableInPolyTime_allVertices hg
  have h1 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ decide (x.1.source ≠ x.1.sink))
      encIn encBool :=
    ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_eq' hs ht)
  have h2 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ cutBit x.1 x.2.1 x.1.source)
      encIn encBool :=
    computableInPolyTime_cutBit hg hm hs
  have h3 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ !cutBit x.1 x.2.1 x.1.sink)
      encIn encBool :=
    ComputableInPolyTime.bool_not.comp (computableInPolyTime_cutBit hg hm ht)
  have h4 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
        x.2.2.length == x.1.arcs.length) encIn encBool :=
    ComputableInPolyTime.unary_beq
      ((ComputableInPolyTime.length_list encNat).comp hfl)
      ((ComputableInPolyTime.length_list encArc).comp harcs)
  have hzip : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ x.1.arcs.zip x.2.2)
      encIn (encList (encPair encArc encNat)) :=
    (ComputableInPolyTime.zip encArc encNat).comp (harcs.prod hfl)
  have h5 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
        (x.1.arcs.zip x.2.2).all fun p ↦
          decide (p.2 ≤ p.1.2) &&
            ((x.1.allVertices.contains p.1.1.1 && x.1.allVertices.contains p.1.1.2) ||
              p.2 == 0))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hzip ?_
    have hav' := hav.comp (ComputableInPolyTime.fst encIn (encPair encArc encNat))
    have hp2 : ComputableInPolyTime
        (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) ↦ q.2.2)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    have hc : ComputableInPolyTime
        (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) ↦
          q.2.1.2)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    have hu : ComputableInPolyTime
        (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) ↦
          q.2.1.1.1)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    have hv : ComputableInPolyTime
        (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × (((ℕ × ℕ) × ℕ) × ℕ) ↦
          q.2.1.1.2)
        (encPair encIn (encPair encArc encNat)) encNat := by fun_prop
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_le' hp2 hc)
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.contains hav' hu)
          (ComputableInPolyTime.contains hav' hv))
        (ComputableInPolyTime.beq hp2 (ComputableInPolyTime.const 0)))
  have h6 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
        x.1.allVertices.all fun v ↦
          v == x.1.source || v == x.1.sink ||
            zipInFlow x.1 x.2.2 v == zipOutFlow x.1 x.2.2 v)
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hav ?_
    have hq1 := ComputableInPolyTime.fst encIn encNat
    have hv := ComputableInPolyTime.snd encIn encNat
    have hg' := hg.comp hq1
    have hfl' := hfl.comp hq1
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.beq hv (hs.comp hq1))
        (ComputableInPolyTime.beq hv (ht.comp hq1)))
      (ComputableInPolyTime.beq
        (computableInPolyTime_zipInFlow hg' hfl' hv)
        (computableInPolyTime_zipOutFlow hg' hfl' hv))
  have hcutCap : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦ cutCapList x.1 x.2.1)
      encIn encNat := by
    unfold cutCapList
    have hflt : ComputableInPolyTime
        (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
          x.1.arcs.filter fun a ↦
            cutBit x.1 x.2.1 a.1.1 &&
              (x.1.allVertices.contains a.1.2 && !cutBit x.1 x.2.1 a.1.2))
        encIn (encList encArc) := by
      refine ComputableInPolyTime.filterWithInput harcs ?_
      have hq1 := ComputableInPolyTime.fst encIn encArc
      have hg' := hg.comp hq1
      have hm' := hm.comp hq1
      have hav' := hav.comp hq1
      have hu : ComputableInPolyTime
          (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1)
          (encPair encIn encArc) encNat := by fun_prop
      have hv : ComputableInPolyTime
          (fun q : (ConstrainedMinCutInstance × (List Bool × List ℕ)) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2)
          (encPair encIn encArc) encNat := by fun_prop
      exact ComputableInPolyTime.bool_and'
        (computableInPolyTime_cutBit hg' hm' hu)
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.contains hav' hv)
          (ComputableInPolyTime.bool_not.comp (computableInPolyTime_cutBit hg' hm' hv)))
    exact ComputableInPolyTime.binary_sum.comp
      ((ComputableInPolyTime.map (ComputableInPolyTime.snd (encPair encNat encNat) encNat)).comp
        hflt)
  have h7 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
        zipOutFlow x.1 x.2.2 x.1.source ==
          zipInFlow x.1 x.2.2 x.1.source + cutCapList x.1 x.2.1)
      encIn encBool :=
    ComputableInPolyTime.beq
      (computableInPolyTime_zipOutFlow hg hfl hs)
      (ComputableInPolyTime.binary_add' (computableInPolyTime_zipInFlow hg hfl hs) hcutCap)
  have h8 : ComputableInPolyTime
      (fun x : ConstrainedMinCutInstance × (List Bool × List ℕ) ↦
        x.1.formula.eval (cutBit x.1 x.2.1))
      encIn encBool := by
    refine CNF.computableInPolyTime_eval (encV := encNat)
      (encConstrainedMinCut_formula_polyTime hg) ?_
    have hq1 := ComputableInPolyTime.fst encIn encNat
    exact computableInPolyTime_cutBit (hg.comp hq1) (hm.comp hq1)
      (ComputableInPolyTime.snd encIn encNat)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5) h6) h7) h8

/-- `ConstrainedMinCut` belongs to `NP` (`main.tex:915`). -/
theorem ConstrainedMinCut_mem_NP : ConstrainedMinCut ∈ NP encConstrainedMinCut :=
  mem_NP_of_check (Decoder.pair Decoder.bits (Decoder.list Decoder.nat))
    computableInPolyTime_cmcCheck cmcCheck_sound cmcCheck_complete

/-- `ConstrainedMinCut` is `NP`-hard (`main.tex:916-925`). -/
theorem ConstrainedMinCut_npHard : NPHard encConstrainedMinCut ConstrainedMinCut :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_ConstrainedMinCut

/-- **Theorem `thm:hardness`** (`main.tex:910-926`): the constraint-satisfying min-cuts decision
problem is **NP-complete**. -/
theorem ConstrainedMinCut_npComplete : NPComplete encConstrainedMinCut ConstrainedMinCut :=
  ⟨ConstrainedMinCut_mem_NP, ConstrainedMinCut_npHard⟩

end Papers.arxiv_2512_18141
