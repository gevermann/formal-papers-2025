module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Toyos-Marfurt, Petr Kuznetsov,
   "Space-Time Trade-off in Bounded Iterated Memory", arXiv:2509.13157,
   https://arxiv.org/abs/2509.13157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2509_13157.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Minimal Bounded Distinguishable Covers (Lemma 4)

This module formalizes Lemma 4 (`NP`, `main.tex:691-695`) of Toyos-Marfurt and Kuznetsov,
*"Space-Time Trade-off in Bounded Iterated Memory"* (`arXiv:2509.13157`): for every bit budget
`b > 0`, deciding whether a finite chromatic simplicial complex `I` admits a `b`-bit encoding
sequence `ωs` of length `R` (`|Im_{≠ ⊥} ω_k| ≤ 2^b - 1`) covering `I` (`D(ωs, I) = I`) is
`NP`-hard.

Rather than following the flawed Set Cover sketch in `main.tex:696-707`, we prove `NP`-hardness
directly from `Cslib.Complexity.KColoring_npHard` for `k = 3 * (2^b - 1) ≥ 3` via a
polynomial-time reduction `G ↦ (graphToComplex G, 3)`.

## Main definitions

* `Papers.arxiv_2509_13157.ChromaticComplexInstance`: explicit finite list representation of a
  chromatic simplicial complex on `ℕ`.
* `Papers.arxiv_2509_13157.DistCoverInstance` and `Papers.arxiv_2509_13157.encDistCover`:
  decision-problem instances `(I, R)` and their polynomial-time binary encoding.
* `Papers.arxiv_2509_13157.DistCoverProblem`: the `b`-bit distinguishable cover decision
  problem.
* `Papers.arxiv_2509_13157.graphToComplex`: polynomial-time reduction mapping a graph `G` to a
  1-dimensional chromatic simplicial complex whose 3-round `b`-bit distinguishable covers correspond
  bijectively to proper `3 * (2^b - 1)`-colorings of `G`.

## Main results

* `Papers.arxiv_2509_13157.lemma_NP_hard` (Lemma 4, `NP`, `main.tex:691-695`): for every `b > 0`,
  `DistCoverProblem b` is `NP`-hard (`Cslib.Complexity.NPHard encDistCover (DistCoverProblem b)`).
-/

public section

namespace Papers.arxiv_2509_13157

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite Encoding of Chromatic Complexes and the Cover Decision Problem -/

/-- Explicit finite presentation of a chromatic simplicial complex on vertex and color labels `ℕ`:
`colors` lists `(vertex, color)` assignments (first match wins, default `0`), and `faces` lists
generating simplices. -/
@[ext]
structure ChromaticComplexInstance where
  /-- Vertex color table as `(vertex, color)` pairs. -/
  colors : List (ℕ × ℕ)
  /-- Generating simplices given as lists of vertex identifiers. -/
  faces : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Color assigned to vertex `v` by `inst` (first matching entry in `inst.colors`, default `0`). -/
def ChromaticComplexInstance.colorOf (inst : ChromaticComplexInstance) (v : ℕ) : ℕ :=
  match inst.colors.find? (fun p => p.1 == v) with
  | some (_, c) => c
  | none => 0

/-- The chromatic simplicial complex on `ℕ` presented by `inst`: all nonempty chromatic subsets of
generating faces listed in `inst.faces`. -/
def ChromaticComplexInstance.toChromaticComplex (inst : ChromaticComplexInstance) :
    ChromaticComplex ℕ ℕ where
  complex :=
    { faces := {σ | σ.Nonempty ∧ (∃ f ∈ inst.faces, σ ⊆ f.toFinset) ∧
        Set.InjOn inst.colorOf σ}
      isRelLowerSet_faces := by
        rintro σ ⟨hne, ⟨f, hf, hsub⟩, hinj⟩
        exact ⟨hne, fun {τ} hτσ hτne =>
          ⟨hτne, ⟨f, hf, hτσ.trans hsub⟩, hinj.mono (Finset.coe_subset.mpr hτσ)⟩⟩ }
  color := inst.colorOf
  chromatic _ hσ := hσ.2.2

theorem ChromaticComplexInstance.mem_toChromaticComplex_iff {inst : ChromaticComplexInstance}
    {σ : Finset ℕ} :
    σ ∈ inst.toChromaticComplex.complex ↔
      σ.Nonempty ∧ (∃ f ∈ inst.faces, σ ⊆ f.toFinset) ∧ Set.InjOn inst.colorOf σ :=
  Iff.rfl

theorem ChromaticComplexInstance.color_toChromaticComplex (inst : ChromaticComplexInstance) :
    inst.toChromaticComplex.color = inst.colorOf := by
  rw [ChromaticComplexInstance.toChromaticComplex]

/-- Instance of the bounded-memory distinguishable cover decision problem (`main.tex:691-695`):
a finite chromatic input complex and a round budget `rounds`. -/
@[ext]
structure DistCoverInstance where
  /-- The encoded chromatic input complex. -/
  complex : ChromaticComplexInstance
  /-- Allowed number of encoding rounds `R`. -/
  rounds : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Standard binary framing encoding of `ChromaticComplexInstance`. -/
def encChromaticComplexInstance : ChromaticComplexInstance ↪ List Bool :=
  (Equiv.mk (fun c => (c.colors, c.faces)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl) (fun _ => rfl)).toEmbedding.trans
    (encPair (encList (encPair encNat encNat)) (encList (encList encNat)))

/-- Standard binary framing encoding of `DistCoverInstance`. -/
def encDistCover : DistCoverInstance ↪ List Bool :=
  (Equiv.mk (fun x => (x.complex, x.rounds)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl) (fun _ => rfl)).toEmbedding.trans
    (encPair encChromaticComplexInstance encNat)

/-- The `b`-bit distinguishable cover decision problem (`main.tex:691-695`): pairs `(I, R)` for
which there exists an `R`-round encoding sequence `ωs : Fin R → ℕ → Option ℕ` using at most
`2^b - 1` non-`⊥` values per round and satisfying `D(ωs, I) = I`. -/
def DistCoverProblem (b : ℕ) : Set DistCoverInstance :=
  {x | ∃ ωs : Fin x.rounds → ℕ → Option ℕ,
    (∀ k : Fin x.rounds, ∃ F : Finset ℕ, F.card ≤ 2 ^ b - 1 ∧
      ∀ v e, ωs k v = some e → e ∈ F) ∧
    distinguishableSubcomplex ωs x.complex.toChromaticComplex = x.complex.toChromaticComplex}

theorem mem_DistCoverProblem_iff {b : ℕ} {x : DistCoverInstance} :
    x ∈ DistCoverProblem b ↔
      ∃ ωs : Fin x.rounds → ℕ → Option ℕ,
        (∀ k : Fin x.rounds, ∃ F : Finset ℕ, F.card ≤ 2 ^ b - 1 ∧
          ∀ v e, ωs k v = some e → e ∈ F) ∧
        distinguishableSubcomplex ωs x.complex.toChromaticComplex =
          x.complex.toChromaticComplex :=
  Iff.rfl

/-! ### Polynomial-Time Reduction from `KColoring (3 * (2^b - 1))` -/

/-- Incidence-subdivision chromatic complex associated to a graph `G`:
- each declared vertex `v ∈ G.vertices` becomes even vertex `v + v` of color `0`;
- each valid edge `(u, w)` at index `j` (`u ≠ w`, `u, w ∈ G.vertices`) creates odd vertex
  `j + j + 1` of unique color `j + 1` adjacent only to `u + u` and `w + w`. -/
def graphToComplex (G : Graph) : ChromaticComplexInstance where
  colors :=
    (G.vertices.map fun v => (v + v, 0)) ++
    (G.edges.zipIdx.map fun p => (p.2 + p.2 + 1, p.2 + 1))
  faces :=
    (G.vertices.map fun v => [v + v]) ++
    (G.edges.zipIdx.flatMap fun p =>
      if decide (p.1.1 ≠ p.1.2) && decide (p.1.1 ∈ G.vertices) && decide (p.1.2 ∈ G.vertices) then
        [[p.1.1 + p.1.1, p.2 + p.2 + 1], [p.1.2 + p.1.2, p.2 + p.2 + 1]]
      else [])

/-- Reduction function `G ↦ (graphToComplex G, 3)`. -/
def graphToDistCover (G : Graph) : DistCoverInstance :=
  ⟨graphToComplex G, 3⟩

private theorem computableInPolyTime_graphToComplex_colors :
    ComputableInPolyTime (fun G : Graph => (graphToComplex G).colors)
      encGraph (encList (encPair encNat encNat)) := by
  have hcol1 : ComputableInPolyTime (fun G : Graph => G.vertices.map fun v => (v + v, 0))
      encGraph (encList (encPair encNat encNat)) := by
    have hf : ComputableInPolyTime (fun p : Graph × ℕ => (p.2 + p.2, 0))
        (encPair encGraph encNat) (encPair encNat encNat) := by
      have hadd : ComputableInPolyTime (fun p : Graph × ℕ => p.2 + p.2)
          (encPair encGraph encNat) encNat :=
        binary_add' (by fun_prop) (by fun_prop)
      exact hadd.prod (const 0)
    exact mapWith hf id' (by fun_prop)
  have hzip : ComputableInPolyTime (fun G : Graph => G.edges.zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp (by fun_prop)
  have hcol2 : ComputableInPolyTime
      (fun G : Graph => G.edges.zipIdx.map fun p => (p.2 + p.2 + 1, p.2 + 1))
      encGraph (encList (encPair encNat encNat)) := by
    have hf : ComputableInPolyTime
        (fun p : Graph × (ℕ × ℕ) × ℕ => (p.2.2 + p.2.2 + 1, p.2.2 + 1))
        (encPair encGraph (encPair (encPair encNat encNat) encUnary))
        (encPair encNat encNat) := by
      have hj : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.2)
          (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encUnary := by
        fun_prop
      have h1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.2 + p.2.2 + 1)
          (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
        unary_to_binary.comp (unary_add' (unary_add' hj hj) (const 1))
      have h2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.2 + 1)
          (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
        unary_to_binary.comp (unary_add' hj (const 1))
      exact h1.prod h2
    exact mapWith hf id' hzip
  exact listAppend' hcol1 hcol2

private theorem computableInPolyTime_edgeFaceCond :
    ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ =>
        decide (p.2.1.1 ≠ p.2.1.2) && decide (p.2.1.1 ∈ p.1.vertices) &&
          decide (p.2.1.2 ∈ p.1.vertices))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encBool := by
  have hV : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.1.vertices)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList encNat) := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.1)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := by
    fun_prop
  have hcond1 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ => decide (p.2.1.1 ≠ p.2.1.2))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encBool :=
    decide_ne hu hw
  have hcond2 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ => decide (p.2.1.1 ∈ p.1.vertices))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encBool :=
    decide_mem hV hu
  have hcond3 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ => decide (p.2.1.2 ∈ p.1.vertices))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encBool :=
    decide_mem hV hw
  have h12 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ =>
        decide (p.2.1.1 ≠ p.2.1.2) && decide (p.2.1.1 ∈ p.1.vertices))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encBool := by
    fun_prop
  fun_prop

private theorem polyCons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {head : γ → α} {tail : γ → List α}
    (hhead : ComputableInPolyTime head encIn encA)
    (htail : ComputableInPolyTime tail encIn (encList encA)) :
    ComputableInPolyTime (fun x => head x :: tail x) encIn (encList encA) :=
  (cons encA).comp' (hhead.prod htail)

private theorem computableInPolyTime_edgeFacePair :
    ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ =>
        [[p.2.1.1 + p.2.1.1, p.2.2 + p.2.2 + 1], [p.2.1.2 + p.2.1.2, p.2.2 + p.2.2 + 1]])
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList (encList encNat)) := by
  have hu : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.1)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := by
    fun_prop
  have hw : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := by
    fun_prop
  have hj : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encUnary := by
    fun_prop
  have h2u : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.1 + p.2.1.1)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := binary_add' hu hu
  have h2w : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.1.2 + p.2.1.2)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat := binary_add' hw hw
  have h2j1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) × ℕ => p.2.2 + p.2.2 + 1)
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) encNat :=
    unary_to_binary.comp' (unary_add' (unary_add' hj hj) (const 1))
  have hnil1 : ComputableInPolyTime (fun _ : Graph × (ℕ × ℕ) × ℕ => ([] : List ℕ))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList encNat) := const []
  have hnil2 : ComputableInPolyTime (fun _ : Graph × (ℕ × ℕ) × ℕ => ([] : List (List ℕ)))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList (encList encNat)) :=
    const []
  have he1 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ => [p.2.1.1 + p.2.1.1, p.2.2 + p.2.2 + 1])
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    polyCons h2u (polyCons h2j1 hnil1)
  have he2 : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) × ℕ => [p.2.1.2 + p.2.1.2, p.2.2 + p.2.2 + 1])
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList encNat) :=
    polyCons h2w (polyCons h2j1 hnil1)
  exact polyCons he1 (polyCons he2 hnil2)

private theorem computableInPolyTime_graphToComplex_face1 :
    ComputableInPolyTime (fun G : Graph => G.vertices.map fun v => [v + v])
      encGraph (encList (encList encNat)) := by
  have hf : ComputableInPolyTime (fun p : Graph × ℕ => [p.2 + p.2])
      (encPair encGraph encNat) (encList encNat) := by
    have hadd : ComputableInPolyTime (fun p : Graph × ℕ => p.2 + p.2)
        (encPair encGraph encNat) encNat :=
      binary_add' (by fun_prop) (by fun_prop)
    have hnil : ComputableInPolyTime (fun _ : Graph × ℕ => ([] : List ℕ))
        (encPair encGraph encNat) (encList encNat) := const []
    exact polyCons hadd hnil
  exact mapWith hf id' (by fun_prop)

private theorem computableInPolyTime_graphToComplex_face2 :
    ComputableInPolyTime
      (fun G : Graph => G.edges.zipIdx.flatMap fun p =>
        if decide (p.1.1 ≠ p.1.2) && decide (p.1.1 ∈ G.vertices) && decide (p.1.2 ∈ G.vertices)
        then [[p.1.1 + p.1.1, p.2 + p.2 + 1], [p.1.2 + p.1.2, p.2 + p.2 + 1]] else [])
      encGraph (encList (encList encNat)) := by
  have hzip : ComputableInPolyTime (fun G : Graph => G.edges.zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
    (zipIdx (encPair encNat encNat)).comp' (by fun_prop)
  have hnil2 : ComputableInPolyTime (fun _ : Graph × (ℕ × ℕ) × ℕ => ([] : List (List ℕ)))
      (encPair encGraph (encPair (encPair encNat encNat) encUnary)) (encList (encList encNat)) :=
    const []
  exact flatMapWithInput hzip
    (ComputableInPolyTime.ite' computableInPolyTime_edgeFaceCond
      computableInPolyTime_edgeFacePair hnil2)

private theorem computableInPolyTime_graphToComplex_faces :
    ComputableInPolyTime (fun G : Graph => (graphToComplex G).faces)
      encGraph (encList (encList encNat)) :=
  listAppend' computableInPolyTime_graphToComplex_face1 computableInPolyTime_graphToComplex_face2

private theorem computableInPolyTime_graphToDistCover :
    ComputableInPolyTime graphToDistCover encGraph encDistCover := by
  have hpair : ComputableInPolyTime
      (fun G : Graph => ((graphToComplex G).colors, (graphToComplex G).faces))
      encGraph (encPair (encList (encPair encNat encNat)) (encList (encList encNat))) :=
    computableInPolyTime_graphToComplex_colors.prod computableInPolyTime_graphToComplex_faces
  have hcomp : ComputableInPolyTime graphToComplex encGraph encChromaticComplexInstance :=
    ComputableInPolyTime.of_enc_eq hpair fun _ => rfl
  have hpair2 : ComputableInPolyTime (fun G : Graph => (graphToComplex G, 3))
      encGraph (encPair encChromaticComplexInstance encNat) :=
    hcomp.prod (const 3)
  exact ComputableInPolyTime.of_enc_eq hpair2 fun _ => rfl

/-! ### Structural Properties of `graphToComplex G` -/

private theorem colorOf_graphToComplex_even (G : Graph) (v : ℕ) :
    (graphToComplex G).colorOf (v + v) = 0 := by
  unfold ChromaticComplexInstance.colorOf graphToComplex
  dsimp only
  rw [List.find?_append]
  cases hf1 : (G.vertices.map fun u => (u + u, 0)).find? (fun p => p.1 == v + v) with
  | some p =>
    have hp := List.mem_of_find?_eq_some hf1
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    rfl
  | none =>
    have hf2 : (G.edges.zipIdx.map fun p => (p.2 + p.2 + 1, p.2 + 1)).find?
        (fun p => p.1 == v + v) = none := by
      rw [List.find?_eq_none]
      intro p hp
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
      simp only [beq_iff_eq]
      omega
    rw [hf2]
    rfl

private theorem colorOf_graphToComplex_odd (G : Graph) {j : ℕ} (hj : j < G.edges.length) :
    (graphToComplex G).colorOf (j + j + 1) = j + 1 := by
  unfold ChromaticComplexInstance.colorOf graphToComplex
  dsimp only
  rw [List.find?_append]
  have hf1 : (G.vertices.map fun u => (u + u, 0)).find?
      (fun p => p.1 == j + j + 1) = none := by
    rw [List.find?_eq_none]
    intro p hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    simp only [beq_iff_eq]
    omega
  rw [hf1]
  have hmem : (j + j + 1, j + 1) ∈
      G.edges.zipIdx.map fun p => (p.2 + p.2 + 1, p.2 + 1) := by
    refine List.mem_map.mpr ⟨(G.edges[j], j), ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hj]
  have hne : ((G.edges.zipIdx.map fun p => (p.2 + p.2 + 1, p.2 + 1)).find?
      (fun p => p.1 == j + j + 1)).isSome := by
    rw [List.find?_isSome]
    exact ⟨(j + j + 1, j + 1), hmem, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hne
  rw [hp]
  have hp_mem := List.mem_of_find?_eq_some hp
  have hp_pred := List.find?_some hp
  simp only [beq_iff_eq] at hp_pred
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp_mem
  dsimp only [Option.or] at hp_pred ⊢
  omega

private theorem mem_graphToComplex_faces_cases {G : Graph} {f : List ℕ}
    (hf : f ∈ (graphToComplex G).faces) :
    (∃ v ∈ G.vertices, f = [v + v]) ∨
    (∃ (j : ℕ) (hj : j < G.edges.length),
      G.edges[j].1 ≠ G.edges[j].2 ∧ G.edges[j].1 ∈ G.vertices ∧ G.edges[j].2 ∈ G.vertices ∧
      (f = [G.edges[j].1 + G.edges[j].1, j + j + 1] ∨
       f = [G.edges[j].2 + G.edges[j].2, j + j + 1])) := by
  simp only [graphToComplex, List.mem_append, List.mem_map, List.mem_flatMap] at hf
  rcases hf with ⟨v, hv, rfl⟩ | ⟨⟨⟨u, w⟩, j⟩, hmem, hf'⟩
  · exact Or.inl ⟨v, hv, rfl⟩
  · right
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hmem
    have hsub : j < G.edges.length := by simpa using hj
    have hge : G.edges[j] = (u, w) := by simpa using hget
    split at hf'
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
      refine ⟨j, hsub, ?_, ?_, ?_, ?_⟩
      · simpa [hge] using hcond.1.1
      · simpa [hge] using hcond.1.2
      · simpa [hge] using hcond.2
      · rcases hf' with rfl | rfl
        · left; simp [hge]
        · right; simp [hge]
    · simp at hf'

private theorem mem_graphToComplex_singleton_even {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    ({v + v} : Finset ℕ) ∈ (graphToComplex G).toChromaticComplex.complex := by
  rw [ChromaticComplexInstance.mem_toChromaticComplex_iff]
  refine ⟨Finset.singleton_nonempty _, ⟨[v + v], ?_, by simp⟩, by simp⟩
  simp only [graphToComplex, List.mem_append, List.mem_map]
  exact Or.inl ⟨v, hv, rfl⟩

private theorem adj_graphToComplex_of_edge {G : Graph} {j : ℕ} (hj : j < G.edges.length)
    (hne : G.edges[j].1 ≠ G.edges[j].2)
    (h1 : G.edges[j].1 ∈ G.vertices) (h2 : G.edges[j].2 ∈ G.vertices) :
    (graphToComplex G).toChromaticComplex.Adj (G.edges[j].1 + G.edges[j].1) (j + j + 1) ∧
    (graphToComplex G).toChromaticComplex.Adj (G.edges[j].2 + G.edges[j].2) (j + j + 1) := by
  have hmem_zip : (G.edges[j], j) ∈ G.edges.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hj]
  have hf1 : [G.edges[j].1 + G.edges[j].1, j + j + 1] ∈ (graphToComplex G).faces := by
    simp only [graphToComplex, List.mem_append, List.mem_flatMap]
    right
    refine ⟨(G.edges[j], j), hmem_zip, ?_⟩
    simp only [hne, h1, h2, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, true_or]
  have hf2 : [G.edges[j].2 + G.edges[j].2, j + j + 1] ∈ (graphToComplex G).faces := by
    simp only [graphToComplex, List.mem_append, List.mem_flatMap]
    right
    refine ⟨(G.edges[j], j), hmem_zip, ?_⟩
    simp [hne, h1, h2]
  have hinj_pair : ∀ a : ℕ, Set.InjOn (graphToComplex G).colorOf
      (({a + a, j + j + 1} : Finset ℕ) : Set ℕ) := by
    intro a x hx y hy hcol
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · rw [colorOf_graphToComplex_even, colorOf_graphToComplex_odd G hj] at hcol
      omega
    · rw [colorOf_graphToComplex_odd G hj, colorOf_graphToComplex_even] at hcol
      omega
    · rfl
  constructor
  · rw [ChromaticComplex.adj_iff_pair_mem, ChromaticComplexInstance.mem_toChromaticComplex_iff]
    refine ⟨by omega, Finset.insert_nonempty _ _, ⟨_, hf1, by simp⟩, hinj_pair _⟩
  · rw [ChromaticComplex.adj_iff_pair_mem, ChromaticComplexInstance.mem_toChromaticComplex_iff]
    refine ⟨by omega, Finset.insert_nonempty _ _, ⟨_, hf2, by simp⟩, hinj_pair _⟩

private theorem graphToComplex_isVertex_cases {G : Graph} {x : ℕ}
    (hx : (graphToComplex G).toChromaticComplex.IsVertex x) :
    (∃ v ∈ G.vertices, x = v + v) ∨
    (∃ j < G.edges.length, x = j + j + 1) := by
  rw [ChromaticComplex.isVertex_iff, ChromaticComplexInstance.mem_toChromaticComplex_iff] at hx
  obtain ⟨-, ⟨f, hf, hsub⟩, -⟩ := hx
  have hxf : x ∈ f := List.mem_toFinset.mp (hsub (Finset.mem_singleton_self x))
  rcases mem_graphToComplex_faces_cases hf with ⟨v, hv, rfl⟩ | ⟨j, hj, _, h1, h2, hfeq⟩
  · left; exact ⟨v, hv, List.mem_singleton.mp hxf⟩
  · rcases hfeq with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
      rcases hxf with rfl | rfl
      · left; exact ⟨G.edges[j].1, h1, rfl⟩
      · right; exact ⟨j, hj, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
      rcases hxf with rfl | rfl
      · left; exact ⟨G.edges[j].2, h2, rfl⟩
      · right; exact ⟨j, hj, rfl⟩

private theorem graphToComplex_odd_distinguishable {G : Graph} {j : ℕ} (hj : j < G.edges.length)
    (hv : (graphToComplex G).toChromaticComplex.IsVertex (j + j + 1))
    {ω : ℕ → Option ℕ} (hsome : (ω (j + j + 1)).isSome) :
    IsVertexDistinguishable (graphToComplex G).toChromaticComplex ω (j + j + 1) := by
  rw [isVertexDistinguishable_iff, isVertexDistinguishableRaw_iff]
  refine ⟨hsome, hv, fun u _ => ?_⟩
  rintro ⟨x, hne, hadj_ux, _, hcol⟩
  have hx_v := (graphToComplex G).toChromaticComplex.isVertex_right_of_adj hadj_ux
  rw [ChromaticComplexInstance.color_toChromaticComplex, colorOf_graphToComplex_odd G hj] at hcol
  rcases graphToComplex_isVertex_cases hx_v with ⟨v, _, rfl⟩ | ⟨j', hj', rfl⟩
  · rw [colorOf_graphToComplex_even] at hcol; omega
  · rw [colorOf_graphToComplex_odd G hj'] at hcol
    have : j' = j := by omega
    exact hne (by omega)

private theorem graphToComplex_two_step_even {G : Graph} {u y x : ℕ}
    (huy : (graphToComplex G).toChromaticComplex.Adj (u + u) y)
    (hyx : (graphToComplex G).toChromaticComplex.Adj y x)
    (hne : x ≠ u + u)
    (hcol : (graphToComplex G).toChromaticComplex.color x =
      (graphToComplex G).toChromaticComplex.color (u + u)) :
    ∃ w ∈ G.vertices, x = w + w ∧ G.toSimpleGraph.Adj u w := by
  have hpair₁ := (ChromaticComplex.adj_iff_pair_mem.mp huy).2
  have hpair₂ := (ChromaticComplex.adj_iff_pair_mem.mp hyx).2
  rw [ChromaticComplexInstance.mem_toChromaticComplex_iff] at hpair₁ hpair₂
  obtain ⟨-, ⟨f₁, hf₁, hsub₁⟩, -⟩ := hpair₁
  obtain ⟨-, ⟨f₂, hf₂, hsub₂⟩, -⟩ := hpair₂
  have hu_f₁ : u + u ∈ f₁ := List.mem_toFinset.mp (hsub₁ (Finset.mem_insert_self _ _))
  have hy_f₁ : y ∈ f₁ :=
    List.mem_toFinset.mp (hsub₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hy_f₂ : y ∈ f₂ := List.mem_toFinset.mp (hsub₂ (Finset.mem_insert_self _ _))
  have hx_f₂ : x ∈ f₂ :=
    List.mem_toFinset.mp (hsub₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have huy_ne : u + u ≠ y := (ChromaticComplex.adj_iff.mp huy).1
  rcases mem_graphToComplex_faces_cases hf₁ with ⟨v, _, rfl⟩ | ⟨j, hj, hne_e, h1, h2, hf₁_eq⟩
  · have h1' := List.mem_singleton.mp hu_f₁
    have h2' := List.mem_singleton.mp hy_f₁
    omega
  · have hy_eq : y = j + j + 1 := by
      rcases hf₁_eq with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_f₁ hy_f₁ <;>
        omega
    have hu_end : u = G.edges[j].1 ∨ u = G.edges[j].2 := by
      rcases hf₁_eq with rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_f₁ <;>
        omega
    rcases mem_graphToComplex_faces_cases hf₂ with ⟨v, _, rfl⟩ | ⟨j', hj', _, h1', h2', hf₂_eq⟩
    · have := List.mem_singleton.mp hy_f₂; omega
    · have hj_eq : j = j' := by
        rcases hf₂_eq with rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_f₂ <;>
          omega
      subst j'
      have hyx_ne : y ≠ x := (ChromaticComplex.adj_iff.mp hyx).1
      have hx_end : (x = G.edges[j].1 + G.edges[j].1 ∧ G.edges[j].1 ∈ G.vertices) ∨
          (x = G.edges[j].2 + G.edges[j].2 ∧ G.edges[j].2 ∈ G.vertices) := by
        rcases hf₂_eq with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_f₂
          rcases hx_f₂ with rfl | rfl
          · exact Or.inl ⟨rfl, h1⟩
          · exact absurd hy_eq hyx_ne
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_f₂
          rcases hx_f₂ with rfl | rfl
          · exact Or.inr ⟨rfl, h2⟩
          · exact absurd hy_eq hyx_ne
      have hedge_mem : (G.edges[j].1, G.edges[j].2) ∈ G.edges := List.getElem_mem hj
      rcases hu_end with rfl | rfl <;> rcases hx_end with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
      · exact absurd rfl hne
      · refine ⟨G.edges[j].2, hw, rfl, ?_⟩
        rw [Graph.toSimpleGraph_adj]
        exact ⟨hne_e, Or.inl hedge_mem⟩
      · refine ⟨G.edges[j].1, hw, rfl, ?_⟩
        rw [Graph.toSimpleGraph_adj]
        exact ⟨hne_e.symm, Or.inr hedge_mem⟩
      · exact absurd rfl hne

/-! ### Correctness of the Reduction and Proof of Lemma 4 (`NP`) -/

/-- Exact reduction equivalence: for every `b > 0` and every graph `G`, `G` is
`3 * (2^b - 1)`-colorable iff `(graphToComplex G, 3) ∈ DistCoverProblem b`. -/
theorem mem_KColoring_iff_graphToDistCover {b : ℕ} (hb : 0 < b) (G : Graph) :
    G ∈ KColoring (3 * (2 ^ b - 1)) ↔ graphToDistCover G ∈ DistCoverProblem b := by
  have hm_pos : 0 < 2 ^ b - 1 := by
    have h2 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  set m : ℕ := 2 ^ b - 1
  rw [mem_KColoring_iff, mem_DistCoverProblem_iff]
  dsimp only [graphToDistCover]
  constructor
  · rintro ⟨c, hc_lt, hc_adj⟩
    let ωs : Fin 3 → ℕ → Option ℕ := fun r x =>
      if x % 2 = 0 then
        if c (x / 2) / m = r.val then some (c (x / 2) % m) else none
      else
        some 0
    refine ⟨ωs, ?_, ?_⟩
    · intro r
      refine ⟨Finset.range m, by rw [Finset.card_range], fun v e he => ?_⟩
      dsimp only [ωs] at he
      split at he
      · split at he
        · cases he; exact Finset.mem_range.mpr (Nat.mod_lt _ hm_pos)
        · cases he
      · cases he; exact Finset.mem_range.mpr hm_pos
    · rw [distinguishableSubcomplex_eq_self_iff]
      intro σ hσ
      have hσ' := hσ
      rw [ChromaticComplexInstance.mem_toChromaticComplex_iff] at hσ'
      obtain ⟨_, ⟨f, hf, hsub⟩, _⟩ := hσ'
      have hdiv_lt : ∀ u ∈ G.vertices, c u / m < 3 := fun u hu =>
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hc_lt u hu)
      have heven_dist : ∀ u (hu : u ∈ G.vertices),
          IsVertexDistinguishable (graphToComplex G).toChromaticComplex
            (ωs ⟨c u / m, hdiv_lt u hu⟩) (u + u) := by
        intro u hu
        rw [isVertexDistinguishable_iff, isVertexDistinguishableRaw_iff]
        have h2u_mod : (u + u) % 2 = 0 := by omega
        have h2u_div : (u + u) / 2 = u := by omega
        refine ⟨?_, ChromaticComplex.isVertex_iff.mpr (mem_graphToComplex_singleton_even hu),
          fun y huy => ?_⟩
        · simp [ωs, h2u_mod, h2u_div]
        · rintro ⟨x, hne, hyx, hω, hcol⟩
          obtain ⟨w, hw, rfl, hadj_uw⟩ := graphToComplex_two_step_even huy hyx hne hcol
          have h2w_mod : (w + w) % 2 = 0 := by omega
          have h2w_div : (w + w) / 2 = w := by omega
          simp only [ωs, h2u_mod, h2u_div, h2w_mod, h2w_div, ↓reduceIte] at hω
          by_cases hdiv : c w / m = c u / m
          · simp only [hdiv, ↓reduceIte, Option.some.injEq] at hω
            have hceq : c u = c w := by
              rw [← Nat.div_add_mod (c u) m, ← Nat.div_add_mod (c w) m, hdiv, hω]
            exact hc_adj u hu w hw hadj_uw hceq
          · simp [hdiv] at hω
      rcases mem_graphToComplex_faces_cases hf with ⟨v, hv, rfl⟩ | ⟨j, hj, _, h1, h2, hfeq⟩
      · refine ⟨⟨c v / m, hdiv_lt v hv⟩, ?_⟩
        rw [isFaceDistinguishable_iff]
        intro x hx
        have hxf := List.mem_toFinset.mp (hsub hx)
        rw [List.mem_singleton.mp hxf]
        exact heven_dist v hv
      · rcases hfeq with rfl | rfl
        · refine ⟨⟨c G.edges[j].1 / m, hdiv_lt _ h1⟩, ?_⟩
          rw [isFaceDistinguishable_iff]
          intro x hx
          have hxf := List.mem_toFinset.mp (hsub hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
          rcases hxf with rfl | rfl
          · exact heven_dist _ h1
          · exact graphToComplex_odd_distinguishable hj
              ((graphToComplex G).toChromaticComplex.isVertex_of_mem_face hσ hx)
              (by simp [ωs, show (j + j + 1) % 2 ≠ 0 by omega])
        · refine ⟨⟨c G.edges[j].2 / m, hdiv_lt _ h2⟩, ?_⟩
          rw [isFaceDistinguishable_iff]
          intro x hx
          have hxf := List.mem_toFinset.mp (hsub hx)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hxf
          rcases hxf with rfl | rfl
          · exact heven_dist _ h2
          · exact graphToComplex_odd_distinguishable hj
              ((graphToComplex G).toChromaticComplex.isVertex_of_mem_face hσ hx)
              (by simp [ωs, show (j + j + 1) % 2 ≠ 0 by omega])
  · rintro ⟨ωs, hbit, hcov⟩
    classical
    choose F hF_card hF_mem using hbit
    have hround : ∀ v : ℕ, v ∈ G.vertices →
        ∃ r : Fin 3,
          IsVertexDistinguishable (graphToComplex G).toChromaticComplex (ωs r) (v + v) := by
      intro v hv
      obtain ⟨r, hr⟩ := distinguishableSubcomplex_eq_self_iff.mp hcov {v + v}
        (mem_graphToComplex_singleton_even hv)
      exact ⟨r, isFaceDistinguishable_iff.mp hr (v + v) (Finset.mem_singleton_self _)⟩
    let idx (r : Fin 3) (e : ℕ) : ℕ :=
      if he : e ∈ F r then ((F r).equivFin ⟨e, he⟩).val else 0
    have hidx_lt : ∀ (r : Fin 3) (e : ℕ), e ∈ F r → idx r e < m := by
      intro r e he
      simp only [idx, he, ↓reduceDIte]
      exact (((F r).equivFin ⟨e, he⟩).isLt).trans_le (hF_card r)
    have hidx_inj : ∀ (r : Fin 3) {e₁ e₂ : ℕ}, e₁ ∈ F r → e₂ ∈ F r →
        idx r e₁ = idx r e₂ → e₁ = e₂ := by
      intro r e₁ e₂ h1 h2 heq
      simp only [idx, h1, h2, ↓reduceDIte] at heq
      have hfin : (F r).equivFin ⟨e₁, h1⟩ = (F r).equivFin ⟨e₂, h2⟩ := Fin.ext heq
      exact congrArg Subtype.val ((F r).equivFin.injective hfin)
    let c : ℕ → ℕ := fun v =>
      if hv : v ∈ G.vertices then
        let r := (hround v hv).choose
        let e := (Option.isSome_iff_exists.mp
          (isVertexDistinguishable_iff.mp (hround v hv).choose_spec).1).choose
        r.val * m + idx r e
      else 0
    refine ⟨c, ?_, ?_⟩
    · intro v hv
      simp only [c, hv, ↓reduceDIte]
      set r := (hround v hv).choose
      have hr_dist := (hround v hv).choose_spec
      set he_ex := Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp hr_dist).1
      have he_mem : he_ex.choose ∈ F r := hF_mem r (v + v) he_ex.choose he_ex.choose_spec
      have hlt_m : idx r he_ex.choose < m := hidx_lt r he_ex.choose he_mem
      have hr_lt : r.val < 3 := r.isLt
      have hle : r.val * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
      change r.val * m + idx r he_ex.choose < 3 * m
      omega
    · intro u hu w hw hadj heq
      rw [Graph.toSimpleGraph_adj] at hadj
      obtain ⟨huw_ne, hmem_e⟩ := hadj
      have hex_idx : ∃ (j : ℕ) (hj : j < G.edges.length),
          (G.edges[j] = (u, w) ∨ G.edges[j] = (w, u)) := by
        rcases hmem_e with h | h
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h
          exact ⟨j, hj, Or.inl hget⟩
        · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h
          exact ⟨j, hj, Or.inr hget⟩
      obtain ⟨j, hj, hge⟩ := hex_idx
      have hadj_j : (graphToComplex G).toChromaticComplex.Adj (u + u) (j + j + 1) ∧
          (graphToComplex G).toChromaticComplex.Adj (j + j + 1) (w + w) := by
        rcases hge with hge | hge
        · have hp := adj_graphToComplex_of_edge hj (by simp [hge, huw_ne])
            (by simp [hge, hu]) (by simp [hge, hw])
          simp only [hge] at hp
          exact ⟨hp.1, (graphToComplex G).toChromaticComplex.adj_symm hp.2⟩
        · have hp := adj_graphToComplex_of_edge hj (by simp [hge, huw_ne.symm])
            (by simp [hge, hw]) (by simp [hge, hu])
          simp only [hge] at hp
          exact ⟨hp.2, (graphToComplex G).toChromaticComplex.adj_symm hp.1⟩
      simp only [c, hu, hw, ↓reduceDIte] at heq
      set ru := (hround u hu).choose
      have hru_dist := (hround u hu).choose_spec
      set eu_ex := Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp hru_dist).1
      set rw_ := (hround w hw).choose
      have hrw_dist := (hround w hw).choose_spec
      set ew_ex := Option.isSome_iff_exists.mp (isVertexDistinguishable_iff.mp hrw_dist).1
      have heu_mem : eu_ex.choose ∈ F ru := hF_mem ru (u + u) eu_ex.choose eu_ex.choose_spec
      have hew_mem : ew_ex.choose ∈ F rw_ := hF_mem rw_ (w + w) ew_ex.choose ew_ex.choose_spec
      have hidx_u_lt : idx ru eu_ex.choose < m := hidx_lt ru _ heu_mem
      have hidx_w_lt : idx rw_ ew_ex.choose < m := hidx_lt rw_ _ hew_mem
      have hru_eq_rw : ru = rw_ := by
        apply Fin.ext
        have hdiv : (m * ru.val + idx ru eu_ex.choose) / m =
            (m * rw_.val + idx rw_ ew_ex.choose) / m := by
          rw [mul_comm m ru.val, mul_comm m rw_.val]
          exact congrArg (· / m) heq
        rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hidx_u_lt,
          Nat.div_eq_of_lt hidx_w_lt, add_zero, add_zero] at hdiv
        exact hdiv
      have hidx_eq : idx ru eu_ex.choose = idx rw_ ew_ex.choose := by
        have hmod : (m * ru.val + idx ru eu_ex.choose) % m =
            (m * rw_.val + idx rw_ ew_ex.choose) % m := by
          rw [mul_comm m ru.val, mul_comm m rw_.val]
          exact congrArg (· % m) heq
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx_u_lt,
          Nat.mod_eq_of_lt hidx_w_lt] at hmod
        exact hmod
      have heu_eq_ew : eu_ex.choose = ew_ex.choose := by
        rw [← hru_eq_rw] at hew_mem hidx_eq
        exact hidx_inj ru heu_mem hew_mem hidx_eq
      have hω_eq : ωs ru (u + u) = ωs ru (w + w) := by
        rw [eu_ex.choose_spec, hru_eq_rw, ew_ex.choose_spec, heu_eq_ew]
      have hcol_eq : (graphToComplex G).toChromaticComplex.color (w + w) =
          (graphToComplex G).toChromaticComplex.color (u + u) := by
        rw [ChromaticComplexInstance.color_toChromaticComplex, colorOf_graphToComplex_even,
          colorOf_graphToComplex_even]
      exact (isVertexDistinguishableRaw_iff.mp
        (isVertexDistinguishable_iff.mp hru_dist).2).2 (j + j + 1) hadj_j.1
        ⟨w + w, by omega, hadj_j.2, hω_eq, hcol_eq⟩

/-- **Lemma 4** (`NP`, `main.tex:691-695`): for every bit budget `b > 0`, deciding whether a finite
chromatic simplicial complex `I` admits a `b`-bit encoding sequence of length `R` covering `I`
(`D(ωs, I) = I`) is `NP`-hard. -/
theorem lemma_NP_hard {b : ℕ} (hb : 0 < b) :
    NPHard encDistCover (DistCoverProblem b) := by
  have hk : 3 ≤ 3 * (2 ^ b - 1) := by
    have h2 : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  exact (KColoring_npHard hk).trans
    ⟨graphToDistCover, computableInPolyTime_graphToDistCover,
      fun G => mem_KColoring_iff_graphToDistCover hb G⟩

/-! ### Non-Vacuity Witness -/

/-- Unconditional non-degenerate witness for `DistCoverProblem 1` on the triangle graph `K₃`. -/
theorem nonvacuity_distCoverProblem_K3 :
    graphToDistCover ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩ ∈ DistCoverProblem 1 := by
  rw [← mem_KColoring_iff_graphToDistCover Nat.zero_lt_one]
  rw [mem_KColoring_iff]
  refine ⟨id, fun v hv => ?_, fun u _ v _ huv => (Graph.toSimpleGraph_adj.mp huv).1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> decide

end Papers.arxiv_2509_13157
