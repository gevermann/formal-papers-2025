module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import PaperLib.Combinatorics.SpectralGraph.OrthogonalSwitching
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Core Switching Definitions, Preliminary Enumeration, and Proof-Setup Sets

This module establishes the shared definitions and preliminary results for Abiad, van de Berg,
and Simoens, *Counting cospectral graphs obtained via switching* (`arXiv:2503.08627`):

1. **Adjacency cospectral mates and switching mate counts**: `IsCospectralMate`,
   `HasCospectralMate`, `HasCospectralMateViaQGamma`, `HasCospectralMateViaMethod`,
   `HasCospectralMateViaQ`, and their unlabeled graph counts `cospectralMateCount`,
   `qGammaMateCount`, `qMethodMateCount`, and `qMateCount` on `SimpleGraph.UnlabeledGraph n`.
2. **Section 2.1 preliminary enumeration (`sec:prelim`)**: Erdős–Rényi's asymmetry theorem
   (`almostAll_asymmetric_labeled`, `almostAll_asymmetric_unlabeled`) and Oberschelp's unlabeled
   graph asymptotic (`nonisomorphic_graphs_asymptotic`).
3. **Section 2.3 switching framework (`sec:prelimswitching`)**: `IsQSwitchingMatrix`,
   `switchingGraphs` ($\mathcal{B}_Q$), `IsQGammaSwitchingMethod`, matrix decomposability /
   indecomposability up to permutation equivalence (`IsDecomposableMatrix`,
   `IsIndecomposableMatrix`), switching method reducibility and irreducibility
   (`SmallerSwitchStep`, `IsReducibleSwitching`, `IsIrreducibleSwitching`), and Lemma 9
   (`isSwitchingDistinguishing_of_produces_mate`).
4. **Section 3.1 proof-setup sets (`sec:thmproof`)**: canonical vertex embeddings `firstEmb` and
   `restEmb`, block-graph assembly `mkBlockGraph`, and the matrix/graph families `calT`
   ($\mathcal{T}_n(Q,\Gamma)$), `calS` ($\mathcal{S}_n(Q,\Gamma)$), `IsExceptional`,
   `HasUniqueSwitching`, and `calSPrime` ($\mathcal{S}_n'(Q,\Gamma)$).

## Main declarations

- `Papers.«arxiv-2503.08627».IsCospectralMate`, `Papers.«arxiv-2503.08627».HasCospectralMate`
- `Papers.«arxiv-2503.08627».HasCospectralMateViaQGamma`,
  `Papers.«arxiv-2503.08627».HasCospectralMateViaMethod`,
  `Papers.«arxiv-2503.08627».HasCospectralMateViaQ`
- `Papers.«arxiv-2503.08627».cospectralMateCount`, `Papers.«arxiv-2503.08627».qGammaMateCount`,
  `Papers.«arxiv-2503.08627».qMethodMateCount`, `Papers.«arxiv-2503.08627».qMateCount`
- `Papers.«arxiv-2503.08627».almostAll_asymmetric_labeled`,
  `Papers.«arxiv-2503.08627».almostAll_asymmetric_unlabeled`,
  `Papers.«arxiv-2503.08627».nonisomorphic_graphs_asymptotic`
- `Papers.«arxiv-2503.08627».IsQSwitchingMatrix`, `Papers.«arxiv-2503.08627».switchingGraphs`,
  `Papers.«arxiv-2503.08627».IsQGammaSwitchingMethod`,
  `Papers.«arxiv-2503.08627».IsDecomposableMatrix`,
  `Papers.«arxiv-2503.08627».IsIndecomposableMatrix`,
  `Papers.«arxiv-2503.08627».IsReducibleSwitching`,
  `Papers.«arxiv-2503.08627».IsIrreducibleSwitching`,
  `Papers.«arxiv-2503.08627».isSwitchingDistinguishing_of_produces_mate`
- `Papers.«arxiv-2503.08627».firstEmb`, `Papers.«arxiv-2503.08627».restEmb`,
  `Papers.«arxiv-2503.08627».outsideVec`, `Papers.«arxiv-2503.08627».mkBlockGraph`,
  `Papers.«arxiv-2503.08627».calT`, `Papers.«arxiv-2503.08627».calS`,
  `Papers.«arxiv-2503.08627».IsExceptional`, `Papers.«arxiv-2503.08627».HasUniqueSwitching`,
  `Papers.«arxiv-2503.08627».calSPrime`

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`):
- Section 2 (`sec:prelim`, lines 142–165): cospectral mates, `\label{thm:asymmetric}`,
  `\label{cor:nonisomgraphs}`.
- Section 2.3 (`sec:prelimswitching`, lines 369–422): `\label{def:qswitching}`, $\mathcal{B}_Q$,
  `\label{def:qgamma}`, `\label{def:reducibility}`, $\mathrm{Aut}_Q(\Gamma)$,
  `\label{def:distinguishing}`, and the unlabelled switching-distinguishing lemma (lines 416–422).
- Section 3.1 (`sec:thmproof`, lines 449–491): $\mathcal{T}_n(Q,\Gamma)$,
  $\mathcal{S}_n(Q,\Gamma)$, and `\label{def:snprime}` ($\mathcal{S}_n'(Q,\Gamma)$).
-/

public section

namespace Papers.arxiv_2503_08627

open Filter Asymptotics
open scoped Matrix Topology

/-! ### 1. Decidability-Irrelevant Bridges & Asymmetry Equivalence -/

private lemma areCospectral_congr_decidable {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (dG₁ dG₂ : DecidableRel G.Adj) (dH₁ dH₂ : DecidableRel H.Adj) :
    @SimpleGraph.AreCospectral V W _ _ _ _ G H dG₁ dH₁ ↔
      @SimpleGraph.AreCospectral V W _ _ _ _ G H dG₂ dH₂ := by
  cases Subsingleton.elim dG₁ dG₂
  cases Subsingleton.elim dH₁ dH₂
  rfl

private lemma isSwitchingGraph_congr_decidable {V : Type*} [Fintype V] (Q : Matrix V V ℝ)
    (Γ : SimpleGraph V) (d₁ d₂ : DecidableRel Γ.Adj) :
    @Matrix.IsSwitchingGraph V _ Q Γ d₁ ↔ @Matrix.IsSwitchingGraph V _ Q Γ d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma hasQSwitchingTuple_congr_decidable {V W : Type*} [Fintype V]
    (G : SimpleGraph W) (Q : Matrix V V ℝ) (X : V ↪ W) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.HasQSwitchingTuple V W _ G d₁ Q X ↔
      @SimpleGraph.HasQSwitchingTuple V W _ G d₂ Q X := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma hasQGammaSwitchingTuple_congr_decidable {V W : Type*} [Fintype V]
    (G : SimpleGraph W) (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (X : V ↪ W)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.HasQGammaSwitchingTuple V W _ G d₁ Q Γ X ↔
      @SimpleGraph.HasQGammaSwitchingTuple V W _ G d₂ Q Γ X := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma qSwitch_congr_decidable {V W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (Q : Matrix V V ℝ) (X : V ↪ W) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.qSwitch V W _ _ G d₁ Q X = @SimpleGraph.qSwitch V W _ _ G d₂ Q X := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- A simple graph is **asymmetric** if its only automorphism is the identity (`G.IsRigid`). -/
abbrev IsAsymmetric {V : Type*} (G : SimpleGraph V) : Prop := G.IsRigid

/-- Equivalence between `IsAsymmetric` and `SimpleGraph.IsRigid`. -/
theorem isAsymmetric_iff_isRigid {V : Type*} (G : SimpleGraph V) :
    IsAsymmetric G ↔ G.IsRigid := Iff.rfl

/-- Isomorphism invariance of `IsAsymmetric`. -/
theorem IsAsymmetric.iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsAsymmetric G ↔ IsAsymmetric H := by
  simp only [isAsymmetric_iff_isRigid, SimpleGraph.isRigid_iff]
  constructor
  · intro hG φ
    have h1 := hG (e.trans (φ.trans e.symm))
    refine RelIso.ext fun x ↦ ?_
    have hx := congrArg (fun f : G ≃g G ↦ e (f (e.symm x))) h1
    simpa using hx
  · intro hH φ
    have h1 := hH (e.symm.trans (φ.trans e))
    refine RelIso.ext fun x ↦ ?_
    have hx := congrArg (fun f : H ≃g H ↦ e.symm (f (e x))) h1
    simpa using hx

/-! ### 2. Cospectral Mates, Switching Mate Predicates, and Unlabeled Counts -/

/-- Two finite simple graphs `G` and `H` are **cospectral mates** if their adjacency matrices have
the same spectrum (characteristic polynomial) and `G` and `H` are non-isomorphic. -/
def IsCospectralMate {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let dG := Classical.decRel G.Adj
  let dH := Classical.decRel H.Adj
  @SimpleGraph.AreCospectral V W _ _ _ _ G H dG dH ∧ IsEmpty (G ≃g H)

/-- Definitional unfolding lemma for `IsCospectralMate`. -/
theorem isCospectralMate_def {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    IsCospectralMate G H =
      (@SimpleGraph.AreCospectral V W _ _ _ _ G H (Classical.decRel G.Adj)
        (Classical.decRel H.Adj) ∧ IsEmpty (G ≃g H)) := by rfl

@[simp, grind =]
theorem isCospectralMate_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [dG : DecidableRel G.Adj] [dH : DecidableRel H.Adj] :
    IsCospectralMate G H ↔ G.AreCospectral H ∧ IsEmpty (G ≃g H) := by
  rw [isCospectralMate_def]
  exact and_congr_left' (areCospectral_congr_decidable G H _ dG _ dH)

/-- Symmetry of the cospectral-mate relation. -/
theorem IsCospectralMate.symm {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : IsCospectralMate G H) :
    IsCospectralMate H G := by
  classical
  rw [isCospectralMate_iff] at h ⊢
  exact ⟨h.1.symm, ⟨fun e ↦ h.2.false e.symm⟩⟩

/-- Generalized cospectral mates are cospectral mates. -/
theorem IsCospectralMate.of_isGeneralizedCospectralMate {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.IsGeneralizedCospectralMate H) :
    IsCospectralMate G H := by
  rw [isCospectralMate_iff, SimpleGraph.isGeneralizedCospectralMate_iff] at *
  exact ⟨h.1.areCospectral, h.2⟩

/-- A finite simple graph `G` **has a cospectral mate** on the same vertex cardinality if there is
a simple graph `H : SimpleGraph (Fin (Fintype.card V))` that is a cospectral mate of `G`. -/
def HasCospectralMate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph (Fin (Fintype.card V)), IsCospectralMate G H

/-- Definitional unfolding lemma for `HasCospectralMate`. -/
theorem hasCospectralMate_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    HasCospectralMate G = ∃ H : SimpleGraph (Fin (Fintype.card V)), IsCospectralMate G H := by rfl

@[simp]
theorem hasCospectralMate_fin_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasCospectralMate G ↔ ∃ H : SimpleGraph (Fin n), IsCospectralMate G H := by
  rw [hasCospectralMate_def]
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · classical
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
    refine ⟨H.map e.toEmbedding, ?_⟩
    rw [isCospectralMate_iff] at hH ⊢
    have hiso : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
    exact ⟨hH.1.trans hiso.areCospectral, ⟨fun φ ↦ hH.2.false (φ.trans hiso.symm)⟩⟩
  · classical
    let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
    refine ⟨H.map e.toEmbedding, ?_⟩
    rw [isCospectralMate_iff] at hH ⊢
    have hiso : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
    exact ⟨hH.1.trans hiso.areCospectral, ⟨fun φ ↦ hH.2.false (φ.trans hiso.symm)⟩⟩

/-- Any cospectral mate `H` on an arbitrary finite vertex type witnesses `HasCospectralMate G`. -/
theorem HasCospectralMate.of_mate {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsCospectralMate G H) : HasCospectralMate G := by
  classical
  rw [isCospectralMate_iff] at h
  have hcard : Fintype.card W = Fintype.card V := h.1.card_eq.symm
  let e : W ≃ Fin (Fintype.card V) := (Fintype.equivFin W).trans (finCongr hcard)
  refine ⟨H.map e.toEmbedding, ?_⟩
  rw [isCospectralMate_iff]
  have hiso : H ≃g H.map e.toEmbedding := SimpleGraph.Iso.map e H
  exact ⟨h.1.trans hiso.areCospectral, ⟨fun φ ↦ h.2.false (φ.trans hiso.symm)⟩⟩

/-- Isomorphism invariance of `HasCospectralMate`. -/
theorem HasCospectralMate.iso_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    HasCospectralMate G ↔ HasCospectralMate G' := by
  classical
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
  · rw [isCospectralMate_iff] at hH
    exact HasCospectralMate.of_mate (H := H) <| (isCospectralMate_iff G' H).mpr
      ⟨e.symm.areCospectral.trans hH.1, ⟨fun φ ↦ hH.2.false (e.trans φ)⟩⟩
  · rw [isCospectralMate_iff] at hH
    exact HasCospectralMate.of_mate (H := H) <| (isCospectralMate_iff G H).mpr
      ⟨e.areCospectral.trans hH.1, ⟨fun φ ↦ hH.2.false (e.symm.trans φ)⟩⟩

/-- Host graph `G` has a **cospectral mate through `(Q, Γ)`-switching** if `G` admits a
`(Q, Γ)`-switching tuple `X` whose switched graph `G.qSwitch Q X` is a cospectral mate of `G`. -/
def HasCospectralMateViaQGamma {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ)
    (Γ : SimpleGraph V) : Prop :=
  let dG := Classical.decRel G.Adj
  ∃ X : V ↪ W, @SimpleGraph.HasQGammaSwitchingTuple V W _ G dG Q Γ X ∧
    IsCospectralMate G (@SimpleGraph.qSwitch V W _ _ G dG Q X)

/-- Definitional unfolding lemma for `HasCospectralMateViaQGamma`. -/
theorem hasCospectralMateViaQGamma_def {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    HasCospectralMateViaQGamma G Q Γ =
      (let dG := Classical.decRel G.Adj
      ∃ X : V ↪ W, @SimpleGraph.HasQGammaSwitchingTuple V W _ G dG Q Γ X ∧
        IsCospectralMate G (@SimpleGraph.qSwitch V W _ _ G dG Q X)) := by rfl

@[simp]
theorem hasCospectralMateViaQGamma_iff {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [dG : DecidableRel G.Adj]
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    HasCospectralMateViaQGamma G Q Γ ↔
      ∃ X : V ↪ W, G.HasQGammaSwitchingTuple Q Γ X ∧ IsCospectralMate G (G.qSwitch Q X) := by
  rw [hasCospectralMateViaQGamma_def]
  refine exists_congr fun X ↦ ?_
  rw [hasQGammaSwitchingTuple_congr_decidable G Q Γ X _ dG, qSwitch_congr_decidable G Q X _ dG]

/-- For an orthogonal matrix `Q`, `(Q, Γ)`-switching on `X` automatically preserves the adjacency
spectrum, so `HasCospectralMateViaQGamma` reduces to non-isomorphism with `G.qSwitch Q X`. -/
theorem hasCospectralMateViaQGamma_iff_isEmpty_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {Q : Matrix V V ℝ} (hQ : Q ∈ Matrix.orthogonalGroup V ℝ) (Γ : SimpleGraph V) :
    HasCospectralMateViaQGamma G Q Γ ↔
      ∃ X : V ↪ W, G.HasQGammaSwitchingTuple Q Γ X ∧ IsEmpty (G ≃g G.qSwitch Q X) := by
  classical
  rw [hasCospectralMateViaQGamma_iff]
  refine exists_congr fun X ↦ and_congr_right fun hGX ↦ ?_
  rw [isCospectralMate_iff]
  exact and_iff_right (SimpleGraph.areCospectral_qSwitch hQ hGX.2)

/-- Host graph `G` has a cospectral mate through `Q`-switching with switching graph in `ℬ`. -/
def HasCospectralMateViaMethod {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ)
    (ℬ : Set (SimpleGraph V)) : Prop :=
  ∃ Γ ∈ ℬ, HasCospectralMateViaQGamma G Q Γ

/-- Definitional unfolding lemma for `HasCospectralMateViaMethod`. -/
theorem hasCospectralMateViaMethod_def {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ)
    (ℬ : Set (SimpleGraph V)) :
    HasCospectralMateViaMethod G Q ℬ = ∃ Γ ∈ ℬ, HasCospectralMateViaQGamma G Q Γ := by rfl

@[simp, grind =]
theorem hasCospectralMateViaMethod_iff {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ)
    (ℬ : Set (SimpleGraph V)) :
    HasCospectralMateViaMethod G Q ℬ ↔ ∃ Γ ∈ ℬ, HasCospectralMateViaQGamma G Q Γ := by rfl

/-- Host graph `G` has a **cospectral mate through `Q`-switching** if `G` admits a `Q`-switching
tuple `X` whose switched graph `G.qSwitch Q X` is a cospectral mate of `G`. -/
def HasCospectralMateViaQ {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ) : Prop :=
  let dG := Classical.decRel G.Adj
  ∃ X : V ↪ W, @SimpleGraph.HasQSwitchingTuple V W _ G dG Q X ∧
    IsCospectralMate G (@SimpleGraph.qSwitch V W _ _ G dG Q X)

/-- Definitional unfolding lemma for `HasCospectralMateViaQ`. -/
theorem hasCospectralMateViaQ_def {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ) :
    HasCospectralMateViaQ G Q =
      (let dG := Classical.decRel G.Adj
      ∃ X : V ↪ W, @SimpleGraph.HasQSwitchingTuple V W _ G dG Q X ∧
        IsCospectralMate G (@SimpleGraph.qSwitch V W _ _ G dG Q X)) := by rfl

@[simp]
theorem hasCospectralMateViaQ_iff {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) [dG : DecidableRel G.Adj]
    (Q : Matrix V V ℝ) :
    HasCospectralMateViaQ G Q ↔
      ∃ X : V ↪ W, G.HasQSwitchingTuple Q X ∧ IsCospectralMate G (G.qSwitch Q X) := by
  rw [hasCospectralMateViaQ_def]
  refine exists_congr fun X ↦ ?_
  rw [hasQSwitchingTuple_congr_decidable G Q X _ dG, qSwitch_congr_decidable G Q X _ dG]

/-- Having a cospectral mate via `(Q, Γ)`-switching implies having one via `Q`-switching. -/
theorem HasCospectralMateViaQGamma.hasCospectralMateViaQ {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph W} {Q : Matrix V V ℝ} {Γ : SimpleGraph V}
    (h : HasCospectralMateViaQGamma G Q Γ) : HasCospectralMateViaQ G Q := by
  classical
  rw [hasCospectralMateViaQGamma_iff] at h
  rw [hasCospectralMateViaQ_iff]
  obtain ⟨X, hGX, hmate⟩ := h
  exact ⟨X, hGX.2, hmate⟩

/-- Having a cospectral mate via `Q`-switching implies `HasCospectralMate`. -/
theorem HasCospectralMateViaQ.hasCospectralMate {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph W} {Q : Matrix V V ℝ}
    (h : HasCospectralMateViaQ G Q) : HasCospectralMate G := by
  classical
  rw [hasCospectralMateViaQ_iff] at h
  obtain ⟨X, _, hmate⟩ := h
  exact HasCospectralMate.of_mate hmate

/-- Isomorphism transport of `(Q, Γ)`-switching tuples: if `e : G ≃g H`, then `e ∘ X` is a
`(Q, Γ)`-switching tuple of `H`. -/
theorem Iso.hasQGammaSwitchingTuple_comp {V W₁ W₂ : Type*} [Fintype V]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (X : V ↪ W₁)
    (hGX : G.HasQGammaSwitchingTuple Q Γ X) :
    H.HasQGammaSwitchingTuple Q Γ (X.trans e.toEquiv.toEmbedding) := by
  have hcom : H.comap (X.trans e.toEquiv.toEmbedding) = G.comap X := by
    ext i j
    exact e.map_rel_iff
  refine ⟨hcom.trans hGX.1, ?_, fun w hw ↦ ?_⟩
  · have hadj : (H.comap (X.trans e.toEquiv.toEmbedding)).adjMatrix ℝ =
        (G.comap X).adjMatrix ℝ := by
      ext i j
      by_cases hadj' : (G.comap X).Adj i j
      · have hij : (H.comap (X.trans e.toEquiv.toEmbedding)).Adj i j := by
          rw [hcom]; exact hadj'
        simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at *
        have h1 : H.Adj (e (X i)) (e (X j)) := e.map_rel_iff.mpr hadj'
        simp [hadj', h1]
      · have hij : ¬ (H.comap (X.trans e.toEquiv.toEmbedding)).Adj i j := by
          rw [hcom]; exact hadj'
        simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at *
        have h1 : ¬ H.Adj (e (X i)) (e (X j)) := fun h ↦ hadj' (e.map_rel_iff.mp h)
        simp [hadj', h1]
    have hsw : Matrix.switchedAdjMatrix Q (H.comap (X.trans e.toEquiv.toEmbedding)) =
        Matrix.switchedAdjMatrix Q (G.comap X) := by
      rw [Matrix.switchedAdjMatrix_def, Matrix.switchedAdjMatrix_def, hadj]
    rw [Matrix.isSwitchingGraph_iff, hsw, ← Matrix.isSwitchingGraph_iff]
    exact hGX.2.1
  · have hw' : e.symm w ∉ Set.range X := by
      rintro ⟨i, hi⟩
      exact hw ⟨i, by simpa using congrArg e hi⟩
    have hvec : (fun i ↦ if H.Adj (e (X i)) w then (1 : ℝ) else 0) =
        (fun i ↦ if G.Adj (X i) (e.symm w) then (1 : ℝ) else 0) := by
      ext i
      have hiff : H.Adj (e (X i)) w ↔ G.Adj (X i) (e.symm w) := by
        conv_lhs => rw [← e.apply_symm_apply w]
        exact e.map_rel_iff
      by_cases h : G.Adj (X i) (e.symm w) <;> simp [hiff, h]
    simpa [Function.Embedding.trans_apply, hvec] using hGX.2.2 (e.symm w) hw'

/-- Isomorphism `G ≃g H` induces `(G.qSwitch Q X) ≃g (H.qSwitch Q (e ∘ X))`. -/
noncomputable def Iso.qSwitchIso {V W₁ W₂ : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (Q : Matrix V V ℝ) (X : V ↪ W₁) :
    G.qSwitch Q X ≃g H.qSwitch Q (X.trans e.toEquiv.toEmbedding) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    let X' : V ↪ W₂ := X.trans e.toEquiv.toEmbedding
    have hU : SimpleGraph.switchingMatrix Q X' =
        Matrix.reindex e.toEquiv e.toEquiv (SimpleGraph.switchingMatrix Q X) := by
      ext a b
      obtain ⟨s, hs⟩ := (SimpleGraph.splitEquiv X).surjective (e.symm a)
      obtain ⟨t, ht⟩ := (SimpleGraph.splitEquiv X).surjective (e.symm b)
      have ha : a = e (SimpleGraph.splitEquiv X s) := by
        rw [hs, e.apply_symm_apply]
      have hb : b = e (SimpleGraph.splitEquiv X t) := by
        rw [ht, e.apply_symm_apply]
      rw [ha, hb]
      let f : V ⊕ {w : W₁ // w ∉ Set.range X} → V ⊕ {w : W₂ // w ∉ Set.range X'} :=
        Sum.map id (fun y ↦ ⟨e y.1, by rintro ⟨i, hi⟩; exact y.2 ⟨i, e.injective hi⟩⟩)
      have hsp : ∀ x, (SimpleGraph.splitEquiv X').symm (e (SimpleGraph.splitEquiv X x)) = f x :=
        fun x ↦ (SimpleGraph.splitEquiv X').injective <| by
          rw [Equiv.apply_symm_apply]
          rcases x with i | y
          · change e (X i) = X' i
            rfl
          · simp [f]
      have hsp' : ∀ x, (SimpleGraph.splitEquiv X).symm
          (e.toEquiv.symm (e (SimpleGraph.splitEquiv X x))) = x := fun x ↦ by
        change (SimpleGraph.splitEquiv X).symm (e.symm (e (SimpleGraph.splitEquiv X x))) = x
        rw [e.symm_apply_apply, Equiv.symm_apply_apply]
      simp only [SimpleGraph.switchingMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      change Matrix.fromBlocks Q 0 0 1
          ((SimpleGraph.splitEquiv X').symm (e (SimpleGraph.splitEquiv X s)))
          ((SimpleGraph.splitEquiv X').symm (e (SimpleGraph.splitEquiv X t))) =
        Matrix.fromBlocks Q 0 0 1
          ((SimpleGraph.splitEquiv X).symm (e.toEquiv.symm (e (SimpleGraph.splitEquiv X s))))
          ((SimpleGraph.splitEquiv X).symm (e.toEquiv.symm (e (SimpleGraph.splitEquiv X t))))
      rw [hsp s, hsp t, hsp' s, hsp' t]
      rcases s with i | y <;> rcases t with j | z <;>
        simp [f, Matrix.one_apply, Subtype.ext_iff, e.injective.eq_iff]
    have hUt : (SimpleGraph.switchingMatrix Q X')ᵀ =
        Matrix.reindex e.toEquiv e.toEquiv (SimpleGraph.switchingMatrix Q X)ᵀ := by
      rw [hU]; ext x y; rfl
    have hA : H.adjMatrix ℝ = Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) :=
      (e.reindex_adjMatrix ℝ).symm
    have hconj : (SimpleGraph.switchingMatrix Q X')ᵀ * H.adjMatrix ℝ *
          SimpleGraph.switchingMatrix Q X' =
        Matrix.reindex e.toEquiv e.toEquiv
          ((SimpleGraph.switchingMatrix Q X)ᵀ * G.adjMatrix ℝ *
            SimpleGraph.switchingMatrix Q X) := by
      rw [hUt, hU, hA]
      simp only [Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [SimpleGraph.qSwitch_adj_iff, SimpleGraph.qSwitch_adj_iff]
    change (e.toEquiv u ≠ e.toEquiv v ∧ ((SimpleGraph.switchingMatrix Q X')ᵀ * H.adjMatrix ℝ *
      SimpleGraph.switchingMatrix Q X') (e.toEquiv u) (e.toEquiv v) = 1) ↔ _
    rw [hconj]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      e.toEquiv.injective.ne_iff]

private lemma hasCospectralMateViaQGamma_of_iso {V W₁ W₂ : Type*} [Fintype V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (e : G ≃g H)
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (h : HasCospectralMateViaQGamma G Q Γ) :
    HasCospectralMateViaQGamma H Q Γ := by
  classical
  rw [hasCospectralMateViaQGamma_iff] at h ⊢
  obtain ⟨X, hGX, hmate⟩ := h
  refine ⟨X.trans e.toEquiv.toEmbedding, Iso.hasQGammaSwitchingTuple_comp e Q Γ X hGX, ?_⟩
  rw [isCospectralMate_iff] at hmate ⊢
  let eSw := Iso.qSwitchIso e Q X
  exact ⟨e.symm.areCospectral.trans (hmate.1.trans eSw.areCospectral),
    ⟨fun ψ ↦ hmate.2.false ((e.trans ψ).trans eSw.symm)⟩⟩

/-- Isomorphism invariance of `HasCospectralMateViaQGamma`. -/
theorem HasCospectralMateViaQGamma.iso_iff {V W₁ W₂ : Type*} [Fintype V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (e : G ≃g H)
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    HasCospectralMateViaQGamma G Q Γ ↔ HasCospectralMateViaQGamma H Q Γ :=
  ⟨hasCospectralMateViaQGamma_of_iso e Q Γ, hasCospectralMateViaQGamma_of_iso e.symm Q Γ⟩

/-- Isomorphism invariance of `HasCospectralMateViaMethod`. -/
theorem HasCospectralMateViaMethod.iso_iff {V W₁ W₂ : Type*} [Fintype V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (e : G ≃g H)
    (Q : Matrix V V ℝ) (ℬ : Set (SimpleGraph V)) :
    HasCospectralMateViaMethod G Q ℬ ↔ HasCospectralMateViaMethod H Q ℬ :=
  exists_congr fun Γ ↦ and_congr_right fun _ ↦ HasCospectralMateViaQGamma.iso_iff e Q Γ

private lemma hasCospectralMateViaQ_iff_univ {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Q : Matrix V V ℝ) :
    HasCospectralMateViaQ G Q ↔ HasCospectralMateViaMethod G Q Set.univ := by
  classical
  rw [hasCospectralMateViaQ_iff, hasCospectralMateViaMethod_iff]
  refine ⟨fun ⟨X, hX, hm⟩ ↦ ⟨G.comap X, Set.mem_univ _,
    (hasCospectralMateViaQGamma_iff G Q (G.comap X)).mpr ⟨X, ⟨rfl, hX⟩, hm⟩⟩,
    fun ⟨Γ, _, h⟩ ↦ h.hasCospectralMateViaQ⟩

/-- Isomorphism invariance of `HasCospectralMateViaQ`. -/
theorem HasCospectralMateViaQ.iso_iff {V W₁ W₂ : Type*} [Fintype V]
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {G : SimpleGraph W₁} {H : SimpleGraph W₂} (e : G ≃g H) (Q : Matrix V V ℝ) :
    HasCospectralMateViaQ G Q ↔ HasCospectralMateViaQ H Q := by
  rw [hasCospectralMateViaQ_iff_univ G Q, hasCospectralMateViaQ_iff_univ H Q]
  exact HasCospectralMateViaMethod.iso_iff e Q Set.univ

/-- Number of non-isomorphic graphs on `n` vertices that have a cospectral mate. -/
noncomputable def cospectralMateCount (n : ℕ) : ℕ :=
  SimpleGraph.unlabeledCount (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMate G)) n

/-- Definitional unfolding lemma for `cospectralMateCount`. -/
theorem cospectralMateCount_def (n : ℕ) :
    cospectralMateCount n =
      SimpleGraph.unlabeledCount (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMate G)) n := by
  rfl

/-- Number of non-isomorphic graphs on `n` vertices that have a cospectral mate through
`(Q, Γ)`-switching. -/
noncomputable def qGammaMateCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) (n : ℕ) : ℕ :=
  SimpleGraph.unlabeledCount
    (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ)) n

/-- Definitional unfolding lemma for `qGammaMateCount`. -/
theorem qGammaMateCount_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    qGammaMateCount Q Γ n =
      SimpleGraph.unlabeledCount
        (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQGamma G Q Γ)) n := by rfl

/-- Number of non-isomorphic graphs on `n` vertices that have a cospectral mate through
`Q`-switching with switching graph in `ℬ`. -/
noncomputable def qMethodMateCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (ℬ : Set (SimpleGraph (Fin m))) (n : ℕ) : ℕ :=
  SimpleGraph.unlabeledCount
    (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ)) n

/-- Definitional unfolding lemma for `qMethodMateCount`. -/
theorem qMethodMateCount_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (ℬ : Set (SimpleGraph (Fin m))) (n : ℕ) :
    qMethodMateCount Q ℬ n =
      SimpleGraph.unlabeledCount
        (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaMethod G Q ℬ)) n := by rfl

/-- Number of non-isomorphic graphs on `n` vertices that have a cospectral mate through
`Q`-switching (across all `Q`-switching graphs). -/
noncomputable def qMateCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) : ℕ :=
  SimpleGraph.unlabeledCount
    (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQ G Q)) n

/-- Definitional unfolding lemma for `qMateCount`. -/
theorem qMateCount_def {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    qMateCount Q n =
      SimpleGraph.unlabeledCount
        (SimpleGraph.liftUnlabeled (fun G ↦ HasCospectralMateViaQ G Q)) n := by rfl

/-- Every graph counted by `qMateCount Q n` is counted by `cospectralMateCount n`. -/
theorem qMateCount_le_cospectralMateCount {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    qMateCount Q n ≤ cospectralMateCount n :=
  SimpleGraph.unlabeledCount_mono fun _ ⟨G, hG, hQ⟩ ↦ ⟨G, hG, hQ.hasCospectralMate⟩

/-! ### 3. Section 2.1 Enumeration Preliminaries (`thm:asymmetric`, `cor:nonisomgraphs`) -/

/-- **Erdős–Rényi Theorem** (`\label{thm:asymmetric}`, labeled form): the proportion of labeled
asymmetric graphs on `n` vertices tends to `1` as `n → ∞`. -/
theorem almostAll_asymmetric_labeled :
    SimpleGraph.AlmostAll (fun G ↦ IsAsymmetric G) :=
  SimpleGraph.almostAll_mono SimpleGraph.almostAll_isRigid fun G hG ↦
    (isAsymmetric_iff_isRigid G).mpr hG

/-- **Erdős–Rényi Theorem** (`\label{thm:asymmetric}`, unlabeled form): the proportion of unlabeled
asymmetric graphs on `n` vertices tends to `1` as `n → ∞`. -/
theorem almostAll_asymmetric_unlabeled :
    SimpleGraph.AlmostAllUnlabeled (SimpleGraph.liftUnlabeled (fun G ↦ IsAsymmetric G)) :=
  SimpleGraph.almostAllUnlabeled_mono SimpleGraph.almostAllUnlabeled_isRigid
    fun _ ⟨G, hG, hrig⟩ ↦ ⟨G, hG, (isAsymmetric_iff_isRigid G).mpr hrig⟩

/-- **Oberschelp's Corollary** (`\label{cor:nonisomgraphs}`): the number `g_n` of non-isomorphic
simple graphs on `n` vertices satisfies `g_n ~ 2 ^ n.choose 2 / n!` as `n → ∞`. -/
theorem nonisomorphic_graphs_asymptotic :
    (fun n ↦ (SimpleGraph.unlabeledGraphCount n : ℝ)) ~[atTop]
      fun n ↦ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) :=
  SimpleGraph.isEquivalent_unlabeledGraphCount

/-! ### 4. Section 2.3 Switching Framework (`def:qswitching`, `def:qgamma`, `def:reducibility`) -/

/-- A real square matrix `Q` is a **`Q`-switching matrix** (`\label{def:qswitching}`) if `Q` is
orthogonal and has no integral columns. -/
def IsQSwitchingMatrix {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup V ℝ ∧ Q.HasNoIntegralCols

theorem isQSwitchingMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) :
    IsQSwitchingMatrix Q = (Q ∈ Matrix.orthogonalGroup V ℝ ∧ Q.HasNoIntegralCols) := by rfl

@[simp, grind =]
theorem isQSwitchingMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) :
    IsQSwitchingMatrix Q ↔ Q ∈ Matrix.orthogonalGroup V ℝ ∧ Q.HasNoIntegralCols := by rfl

theorem IsQSwitchingMatrix.mem_orthogonalGroup {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (h : IsQSwitchingMatrix Q) : Q ∈ Matrix.orthogonalGroup V ℝ :=
  h.1

theorem IsQSwitchingMatrix.hasNoIntegralCols {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} (h : IsQSwitchingMatrix Q) : Q.HasNoIntegralCols :=
  h.2

/-- The set `ℬ_Q` of all `Q`-switching graphs on vertex set `V` (lines 383–385). -/
def switchingGraphs {V : Type*} [Fintype V] (Q : Matrix V V ℝ) : Set (SimpleGraph V) :=
  {Γ | @Matrix.IsSwitchingGraph V _ Q Γ (Classical.decRel Γ.Adj)}

/-- Definitional unfolding lemma for `switchingGraphs`. -/
theorem switchingGraphs_def {V : Type*} [Fintype V] (Q : Matrix V V ℝ) :
    switchingGraphs Q = {Γ | @Matrix.IsSwitchingGraph V _ Q Γ (Classical.decRel Γ.Adj)} := by rfl

@[simp]
theorem mem_switchingGraphs_iff {V : Type*} [Fintype V] (Q : Matrix V V ℝ)
    (Γ : SimpleGraph V) [d : DecidableRel Γ.Adj] :
    Γ ∈ switchingGraphs Q ↔ Matrix.IsSwitchingGraph Q Γ := by
  rw [switchingGraphs_def, Set.mem_ofPred_eq]
  exact isSwitchingGraph_congr_decidable Q Γ _ d

/-- `qMateCount Q n` equals `qMethodMateCount Q (switchingGraphs Q) n`. -/
theorem qMateCount_eq_qMethodMateCount_switchingGraphs {m : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    qMateCount Q n = qMethodMateCount Q (switchingGraphs Q) n := by
  rw [qMateCount_def, qMethodMateCount_def]
  refine SimpleGraph.unlabeledCount_congr fun C ↦ SimpleGraph.liftUnlabeled_congr (fun G ↦ ?_) C
  classical
  rw [hasCospectralMateViaQ_iff, hasCospectralMateViaMethod_iff]
  refine ⟨fun ⟨X, hX, hm⟩ ↦ ⟨G.comap X, (mem_switchingGraphs_iff Q _).mpr hX.1,
    (hasCospectralMateViaQGamma_iff G Q (G.comap X)).mpr ⟨X, ⟨rfl, hX⟩, hm⟩⟩,
    fun ⟨Γ, _, h⟩ ↦ h.hasCospectralMateViaQ⟩

/-- `(Q, Γ)` forms a valid **`(Q, Γ)`-switching method** (`\label{def:qgamma}`) if `Q` is an
orthogonal matrix with no integral columns and `Γ ∈ ℬ_Q`. -/
def IsQGammaSwitchingMethod {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) : Prop :=
  IsQSwitchingMatrix Q ∧ Γ ∈ switchingGraphs Q

theorem isQGammaSwitchingMethod_def {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    IsQGammaSwitchingMethod Q Γ = (IsQSwitchingMatrix Q ∧ Γ ∈ switchingGraphs Q) := by rfl

@[simp, grind =]
theorem isQGammaSwitchingMethod_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) :
    IsQGammaSwitchingMethod Q Γ ↔ IsQSwitchingMatrix Q ∧ Γ ∈ switchingGraphs Q := by rfl

theorem IsQGammaSwitchingMethod.isQSwitchingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} (h : IsQGammaSwitchingMethod Q Γ) :
    IsQSwitchingMatrix Q :=
  h.1

theorem IsQGammaSwitchingMethod.mem_switchingGraphs {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V ℝ} {Γ : SimpleGraph V} (h : IsQGammaSwitchingMethod Q Γ) :
    Γ ∈ switchingGraphs Q :=
  h.2

/-- A matrix `Q : Matrix V V ℝ` is **decomposable** (line 144) if it is permutation-equivalent to a
non-trivial block-diagonal matrix `fromBlocks Q₁ 0 0 Q₂` with `0 < m₁` and `0 < m₂`. -/
def IsDecomposableMatrix {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ) (_ : 0 < m₁) (_ : 0 < m₂) (e : Fin m₁ ⊕ Fin m₂ ≃ V)
    (Q₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (Q₂ : Matrix (Fin m₂) (Fin m₂) ℝ),
    Matrix.AreMatrixEquivalent Q (Matrix.reindex e e (Matrix.fromBlocks Q₁ 0 0 Q₂))

theorem isDecomposableMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) :
    IsDecomposableMatrix Q ↔
      ∃ (m₁ m₂ : ℕ) (_ : 0 < m₁) (_ : 0 < m₂) (e : Fin m₁ ⊕ Fin m₂ ≃ V)
        (Q₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (Q₂ : Matrix (Fin m₂) (Fin m₂) ℝ),
        Matrix.AreMatrixEquivalent Q (Matrix.reindex e e (Matrix.fromBlocks Q₁ 0 0 Q₂)) := by rfl

/-- A matrix `Q : Matrix V V ℝ` is **indecomposable** (line 144) if it is not decomposable. -/
def IsIndecomposableMatrix {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) : Prop :=
  ¬ IsDecomposableMatrix Q

@[simp]
theorem isIndecomposableMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) :
    IsIndecomposableMatrix Q ↔ ¬ IsDecomposableMatrix Q := by rfl

/-- Single switching step on `W` using an indecomposable switching matrix of size `k < m`. -/
def SmallerSwitchStep {W : Type*} [Fintype W] [DecidableEq W] (m : ℕ)
    (G₁ G₂ : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (_ : k < m) (Q' : Matrix (Fin k) (Fin k) ℝ) (X' : Fin k ↪ W),
    IsQSwitchingMatrix Q' ∧ IsIndecomposableMatrix Q' ∧
    @SimpleGraph.HasQSwitchingTuple (Fin k) W _ G₁ (Classical.decRel G₁.Adj) Q' X' ∧
    Nonempty (@SimpleGraph.qSwitch (Fin k) W _ _ G₁ (Classical.decRel G₁.Adj) Q' X' ≃g G₂)

theorem smallerSwitchStep_iff {W : Type*} [Fintype W] [DecidableEq W] (m : ℕ)
    (G₁ G₂ : SimpleGraph W) :
    SmallerSwitchStep m G₁ G₂ ↔
      ∃ (k : ℕ) (_ : k < m) (Q' : Matrix (Fin k) (Fin k) ℝ) (X' : Fin k ↪ W),
        IsQSwitchingMatrix Q' ∧ IsIndecomposableMatrix Q' ∧
        @SimpleGraph.HasQSwitchingTuple (Fin k) W _ G₁ (Classical.decRel G₁.Adj) Q' X' ∧
        Nonempty (@SimpleGraph.qSwitch (Fin k) W _ _ G₁ (Classical.decRel G₁.Adj) Q' X' ≃g G₂) := by
  rfl

/-- A `(Q, Γ)`-switching method on `Fin m` is **reducible** (`\label{def:reducibility}`,
lines 393–397) if every `(Q, Γ)`-switch of a finite graph can be obtained (up to isomorphism) by a
finite sequence of switching steps from indecomposable switching matrices of size `< m`. -/
def IsReducibleSwitching {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) : Prop :=
  ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) (X : Fin m ↪ Fin n),
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G (Classical.decRel G.Adj) Q Γ X →
    Relation.ReflTransGen (SmallerSwitchStep m) G
      (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G (Classical.decRel G.Adj) Q X)

theorem isReducibleSwitching_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) :
    IsReducibleSwitching Q Γ ↔
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)) (X : Fin m ↪ Fin n),
        @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G (Classical.decRel G.Adj) Q Γ X →
        Relation.ReflTransGen (SmallerSwitchStep m) G
          (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G (Classical.decRel G.Adj) Q X) := by rfl

/-- A `(Q, Γ)`-switching method on `Fin m` is **irreducible** (`\label{def:reducibility}`) if it is
not reducible. -/
def IsIrreducibleSwitching {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) : Prop :=
  ¬ IsReducibleSwitching Q Γ

@[simp]
theorem isIrreducibleSwitching_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (Γ : SimpleGraph (Fin m)) :
    IsIrreducibleSwitching Q Γ ↔ ¬ IsReducibleSwitching Q Γ := by rfl

/-- **Lemma (Section 2.3, lines 416–422)**: if a `(Q, Γ)`-switching method produces at least one
pair of cospectral mates, then `(Q, Γ)`-switching is switching-distinguishing. -/
theorem isSwitchingDistinguishing_of_produces_mate {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {Q : Matrix V V ℝ} {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
    {G : SimpleGraph W} (h : HasCospectralMateViaQGamma G Q Γ) :
    SimpleGraph.IsSwitchingDistinguishing Q Γ := by
  classical
  rw [hasCospectralMateViaQGamma_iff] at h
  obtain ⟨X, hGX, hmate⟩ := h
  rw [isCospectralMate_iff] at hmate
  exact SimpleGraph.isSwitchingDistinguishing_of_exists_isEmpty_iso_qSwitch hGX hmate.2

/-! ### 5. Section 3.1 Proof-Setup Carrier Sets (`calT`, `calS`, `calSPrime`) -/

/-- Canonical inclusion `Fin m ↪ Fin n` of the first `m` vertices (`[m]`) when `m ≤ n`. -/
def firstEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n :=
  Fin.castLEEmb h

@[simp]
theorem firstEmb_apply {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (firstEmb h i : ℕ) = i := by rfl

/-- Canonical inclusion `Fin (n - m) ↪ Fin n` of the remaining `n - m` vertices (`[n] \ [m]`). -/
def restEmb {m n : ℕ} (h : m ≤ n) : Fin (n - m) ↪ Fin n where
  toFun y := ⟨m + y.1, by have := y.2; omega⟩
  inj' y₁ y₂ hy := Fin.ext (by have := congrArg Fin.val hy; dsimp at this; omega)

@[simp]
theorem restEmb_apply {m n : ℕ} (h : m ≤ n) (y : Fin (n - m)) :
    (restEmb h y : ℕ) = m + y := by rfl

/-- Disjointness of `[m]` and `[n] \ [m]`. -/
theorem disjoint_range_firstEmb_restEmb {m n : ℕ} (h : m ≤ n) :
    Disjoint (Set.range (firstEmb h)) (Set.range (restEmb h)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨y, hy⟩
  have hval := congrArg Fin.val hy
  simp only [firstEmb_apply, restEmb_apply] at hval
  have := i.2
  omega

/-- The image of `restEmb h` is the complement of `Set.range (firstEmb h)`. -/
theorem range_restEmb_eq_compl {m n : ℕ} (h : m ≤ n) :
    Set.range (restEmb h) = (Set.range (firstEmb h))ᶜ := by
  ext v
  simp only [Set.mem_range, Set.mem_compl_iff]
  constructor
  · rintro ⟨y, rfl⟩ ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    simp only [firstEmb_apply, restEmb_apply] at hval
    have := i.2
    omega
  · intro hv
    have hge : m ≤ v.1 := by
      by_contra hlt
      exact hv ⟨⟨v.1, Nat.lt_of_not_ge hlt⟩, Fin.ext (by simp [firstEmb_apply])⟩
    have hvlt := v.2
    exact ⟨⟨v.1 - m, by omega⟩, Fin.ext (by simp [restEmb_apply]; omega)⟩

theorem firstEmb_val_lt {m n : ℕ} (h : m ≤ n) (i : Fin m) : (firstEmb h i).1 < m :=
  i.2

theorem not_restEmb_val_lt {m n : ℕ} (h : m ≤ n) (y : Fin (n - m)) : ¬ (restEmb h y).1 < m := by
  simp [restEmb_apply]

theorem mem_range_firstEmb_iff {m n : ℕ} (h : m ≤ n) (v : Fin n) :
    v ∈ Set.range (firstEmb h) ↔ v.1 < m := by
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hv ↦ ⟨⟨v.1, hv⟩, Fin.ext (by simp [firstEmb_apply])⟩⟩

theorem mem_range_restEmb_iff {m n : ℕ} (h : m ≤ n) (v : Fin n) :
    v ∈ Set.range (restEmb h) ↔ m ≤ v.1 := by
  rw [range_restEmb_eq_compl h, Set.mem_compl_iff, mem_range_firstEmb_iff, not_lt]

/-- Explicit simple graph constructed from a list of edge pairs on `Fin n`. -/
def graphOfEdges {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem graphOfEdges_adj {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) :
    (graphOfEdges es).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by rfl

instance instDecidableRelGraphOfEdges {n : ℕ} (es : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges es).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)))

/-- Connection vector in `{0, 1}^m ⊆ (Fin m → ℝ)` of the `y`-th outside vertex to `[m]`. -/
noncomputable def outsideVec {m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin n))
    (y : Fin (n - m)) : Fin m → ℝ :=
  fun i ↦ @ite ℝ (G.Adj (firstEmb h i) (restEmb h y)) (Classical.propDecidable _) 1 0

/-- Entrywise characterization of `outsideVec`. -/
theorem outsideVec_apply {m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (y : Fin (n - m)) (i : Fin m) :
    outsideVec h G y i = if G.Adj (firstEmb h i) (restEmb h y) then 1 else 0 := by
  unfold outsideVec
  by_cases hadj : G.Adj (firstEmb h i) (restEmb h y) <;> simp [hadj]

/-- Block-graph constructor on `Fin n` (`m ≤ n`) assembling induced graph `Γ` on `[m]`,
outside connection vectors `V : Fin (n - m) → Fin m → ℝ` (`= 1` for adjacency), and induced graph
`C` on `[n] \ [m]`. -/
def mkBlockGraph {m n : ℕ} (_h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m))) : SimpleGraph (Fin n) where
  Adj u v :=
    if hu : u.1 < m then
      if hv : v.1 < m then Γ.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      else V ⟨v.1 - m, by have := v.2; omega⟩ ⟨u.1, hu⟩ = 1
    else
      if hv : v.1 < m then V ⟨u.1 - m, by have := u.2; omega⟩ ⟨v.1, hv⟩ = 1
      else C.Adj ⟨u.1 - m, by have := u.2; omega⟩ ⟨v.1 - m, by have := v.2; omega⟩
  symm := ⟨fun u v huv ↦ by
    split_ifs at huv ⊢ with hu hv
    · exact Γ.adj_symm huv
    · exact huv
    · exact huv
    · exact C.adj_symm huv⟩
  loopless := ⟨fun u hu ↦ by
    split_ifs at hu with hlt
    · exact Γ.loopless.irrefl ⟨u.1, hlt⟩ hu
    · exact C.loopless.irrefl ⟨u.1 - m, by have := u.2; omega⟩ hu⟩

@[simp]
theorem mkBlockGraph_comap_firstEmb {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m))) :
    (mkBlockGraph h Γ V C).comap (firstEmb h) = Γ := by
  ext i j
  change (if hu : (firstEmb h i).1 < m then if hv : (firstEmb h j).1 < m then _ else _ else _) ↔ _
  simp [firstEmb_apply]

@[simp]
theorem mkBlockGraph_comap_restEmb {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m))) :
    (mkBlockGraph h Γ V C).comap (restEmb h) = C := by
  ext y₁ y₂
  change (if hu : (restEmb h y₁).1 < m then _
    else if hv : (restEmb h y₂).1 < m then _ else _) ↔ _
  simp [restEmb_apply]

@[simp]
theorem mkBlockGraph_adj_first_first {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m))) (i j : Fin m) :
    (mkBlockGraph h Γ V C).Adj (firstEmb h i) (firstEmb h j) ↔ Γ.Adj i j := by
  change ((mkBlockGraph h Γ V C).comap (firstEmb h)).Adj i j ↔ Γ.Adj i j
  rw [mkBlockGraph_comap_firstEmb]

@[simp]
theorem mkBlockGraph_adj_rest_rest {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m))) (y₁ y₂ : Fin (n - m)) :
    (mkBlockGraph h Γ V C).Adj (restEmb h y₁) (restEmb h y₂) ↔ C.Adj y₁ y₂ := by
  change ((mkBlockGraph h Γ V C).comap (restEmb h)).Adj y₁ y₂ ↔ C.Adj y₁ y₂
  rw [mkBlockGraph_comap_restEmb]

@[simp]
theorem mkBlockGraph_adj_first_rest {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m)))
    (i : Fin m) (y : Fin (n - m)) :
    (mkBlockGraph h Γ V C).Adj (firstEmb h i) (restEmb h y) ↔ V y i = 1 := by
  change (if hu : (firstEmb h i).1 < m then if hv : (restEmb h y).1 < m then _ else _ else _) ↔ _
  simp [firstEmb_apply, restEmb_apply]

@[simp]
theorem mkBlockGraph_adj_rest_first {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    (V : Fin (n - m) → Fin m → ℝ) (C : SimpleGraph (Fin (n - m)))
    (y : Fin (n - m)) (i : Fin m) :
    (mkBlockGraph h Γ V C).Adj (restEmb h y) (firstEmb h i) ↔ V y i = 1 := by
  rw [SimpleGraph.adj_comm, mkBlockGraph_adj_first_rest]

@[simp]
theorem outsideVec_mkBlockGraph {m n : ℕ} (h : m ≤ n) (Γ : SimpleGraph (Fin m))
    {V : Fin (n - m) → Fin m → ℝ} (hV : ∀ y, Matrix.IsBinaryVec (V y))
    (C : SimpleGraph (Fin (n - m))) (y : Fin (n - m)) :
    outsideVec h (mkBlockGraph h Γ V C) y = V y := by
  classical
  ext i
  rw [outsideVec_apply, mkBlockGraph_adj_first_rest]
  rcases hV y i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Every simple graph on `Fin n` (`m ≤ n`) decomposes uniquely as `mkBlockGraph`. -/
theorem eq_mkBlockGraph {m n : ℕ} (h : m ≤ n) (G : SimpleGraph (Fin n)) :
    G = mkBlockGraph h (G.comap (firstEmb h)) (outsideVec h G) (G.comap (restEmb h)) := by
  classical
  ext u v
  by_cases hu : u.1 < m <;> by_cases hv : v.1 < m
  · have hu' : u = firstEmb h ⟨u.1, hu⟩ := Fin.ext (by simp [firstEmb_apply])
    have hv' : v = firstEmb h ⟨v.1, hv⟩ := Fin.ext (by simp [firstEmb_apply])
    rw [hu', hv']
    change G.Adj (firstEmb h ⟨u.1, hu⟩) (firstEmb h ⟨v.1, hv⟩) ↔
      ((mkBlockGraph h (G.comap (firstEmb h)) (outsideVec h G)
        (G.comap (restEmb h))).comap (firstEmb h)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
    rw [mkBlockGraph_comap_firstEmb]
    rfl
  · have hu' : u = firstEmb h ⟨u.1, hu⟩ := Fin.ext (by simp [firstEmb_apply])
    have hvlt := v.2
    have hv' : v = restEmb h ⟨v.1 - m, by omega⟩ := Fin.ext (by simp [restEmb_apply]; omega)
    rw [hu', hv', mkBlockGraph_adj_first_rest, outsideVec_apply]
    by_cases hadj : G.Adj (firstEmb h ⟨u.1, hu⟩) (restEmb h ⟨v.1 - m, by omega⟩) <;> simp [hadj]
  · have hult := u.2
    have hu' : u = restEmb h ⟨u.1 - m, by omega⟩ := Fin.ext (by simp [restEmb_apply]; omega)
    have hv' : v = firstEmb h ⟨v.1, hv⟩ := Fin.ext (by simp [firstEmb_apply])
    rw [hu', hv', G.adj_comm, SimpleGraph.adj_comm (mkBlockGraph _ _ _ _),
      mkBlockGraph_adj_first_rest, outsideVec_apply]
    by_cases hadj : G.Adj (firstEmb h ⟨v.1, hv⟩) (restEmb h ⟨u.1 - m, by omega⟩) <;> simp [hadj]
  · have hult := u.2; have hvlt := v.2
    have hu' : u = restEmb h ⟨u.1 - m, by omega⟩ := Fin.ext (by simp [restEmb_apply]; omega)
    have hv' : v = restEmb h ⟨v.1 - m, by omega⟩ := Fin.ext (by simp [restEmb_apply]; omega)
    rw [hu', hv']
    change G.Adj (restEmb h ⟨u.1 - m, by omega⟩) (restEmb h ⟨v.1 - m, by omega⟩) ↔
      ((mkBlockGraph h (G.comap (firstEmb h)) (outsideVec h G)
        (G.comap (restEmb h))).comap (restEmb h)).Adj ⟨u.1 - m, by omega⟩ ⟨v.1 - m, by omega⟩
    rw [mkBlockGraph_comap_restEmb]
    rfl

/-- The set `𝒜_k` of canonical unlabeled representatives on `Fin k`, defined via `Quotient.out` on
`SimpleGraph.UnlabeledGraph k`. -/
noncomputable def canonicalReps (k : ℕ) : Set (SimpleGraph (Fin k)) :=
  Set.range (@Quotient.out _ (SimpleGraph.isoSetoid (Fin k)))

/-- Definitional unfolding lemma for `canonicalReps`. -/
theorem canonicalReps_def (k : ℕ) :
    canonicalReps k = Set.range (@Quotient.out _ (SimpleGraph.isoSetoid (Fin k))) := by rfl

theorem mem_canonicalReps_iff {k : ℕ} (C : SimpleGraph (Fin k)) :
    C ∈ canonicalReps k ↔ (Quotient.mk (SimpleGraph.isoSetoid (Fin k)) C).out = C :=
  ⟨fun ⟨q, hq⟩ ↦ hq ▸ by rw [Quotient.out_eq], fun h ↦ ⟨_, h⟩⟩

@[simp]
theorem out_mem_canonicalReps {k : ℕ} (q : SimpleGraph.UnlabeledGraph k) :
    q.out ∈ canonicalReps k :=
  ⟨q, rfl⟩

/-- Any two isomorphic graphs in `canonicalReps k` are equal. -/
theorem eq_of_mem_canonicalReps_of_iso {k : ℕ} {C₁ C₂ : SimpleGraph (Fin k)}
    (h₁ : C₁ ∈ canonicalReps k) (h₂ : C₂ ∈ canonicalReps k) (e : C₁ ≃g C₂) :
    C₁ = C₂ := by
  rw [canonicalReps_def] at h₁ h₂
  obtain ⟨q₁, rfl⟩ := h₁
  obtain ⟨q₂, rfl⟩ := h₂
  have hq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    exact Quotient.sound ⟨e⟩
  rw [hq]

/-- The set `𝒯_n(Q, Γ)` of host graphs on `Fin n` (`paper_enumeration.tex`, line 452) for which
`(0, …, m - 1)` is a `(Q, Γ)`-switching tuple and the induced subgraph on `[n] \ [m]` lies in
`canonicalReps (n - m)`. -/
def calT {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    Set (SimpleGraph (Fin n)) :=
  {G | ∃ h : m ≤ n,
    @SimpleGraph.HasQGammaSwitchingTuple (Fin m) (Fin n) _ G (Classical.decRel G.Adj)
      Q Γ (firstEmb h) ∧
    G.comap (restEmb h) ∈ canonicalReps (n - m)}

/-- Membership characterization for `calT`. -/
theorem mem_calT_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    {n : ℕ} (G : SimpleGraph (Fin n)) [dG : DecidableRel G.Adj] :
    G ∈ calT Q Γ n ↔ ∃ h : m ≤ n,
      G.HasQGammaSwitchingTuple Q Γ (firstEmb h) ∧
      G.comap (restEmb h) ∈ canonicalReps (n - m) := by
  unfold calT
  rw [Set.mem_ofPred_eq]
  refine exists_congr fun h ↦ and_congr_left' ?_
  exact hasQGammaSwitchingTuple_congr_decidable G Q Γ (firstEmb h) _ dG

/-- The subset `𝒮_n(Q, Γ) ⊆ 𝒯_n(Q, Γ)` (`paper_enumeration.tex`, lines 463–465) where the outside
induced subgraph is asymmetric and every `Q`-respecting vector appears as an outside column. -/
def calS {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    Set (SimpleGraph (Fin n)) :=
  {G ∈ calT Q Γ n | ∀ h : m ≤ n,
    IsAsymmetric (G.comap (restEmb h)) ∧
    ∀ v ∈ Q.respectingVecs, ∃ y : Fin (n - m), outsideVec h G y = v}

/-- Membership characterization for `calS`. -/
theorem mem_calS_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    G ∈ calS Q Γ n ↔ G ∈ calT Q Γ n ∧ ∀ h : m ≤ n,
      IsAsymmetric (G.comap (restEmb h)) ∧
      ∀ v ∈ Q.respectingVecs, ∃ y : Fin (n - m), outsideVec h G y = v := by rfl

/-- Inclusion `calS Q Γ n ⊆ calT Q Γ n`. -/
theorem calS_subset_calT {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (n : ℕ) : calS Q Γ n ⊆ calT Q Γ n := by
  intro G hG
  exact (mem_calS_iff Q Γ G).mp hG |>.1

/-- `S : Set W` is a **`(Q, Γ)`-switching set** of `G` if `S = Set.range X` for some
`(Q, Γ)`-switching tuple `X`. -/
def HasQGammaSwitchingSet {V W : Type*} [Fintype V] (G : SimpleGraph W)
    (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (S : Set W) : Prop :=
  ∃ X : V ↪ W, Set.range X = S ∧
    @SimpleGraph.HasQGammaSwitchingTuple V W _ G (Classical.decRel G.Adj) Q Γ X

@[simp]
theorem hasQGammaSwitchingSet_iff {V W : Type*} [Fintype V] (G : SimpleGraph W)
    [dG : DecidableRel G.Adj] (Q : Matrix V V ℝ) (Γ : SimpleGraph V) (S : Set W) :
    HasQGammaSwitchingSet G Q Γ S ↔
      ∃ X : V ↪ W, Set.range X = S ∧ G.HasQGammaSwitchingTuple Q Γ X := by
  unfold HasQGammaSwitchingSet
  refine exists_congr fun X ↦ and_congr_right' ?_
  exact hasQGammaSwitchingTuple_congr_decidable G Q Γ X _ dG

/-- A graph `G` on `Fin n` is **exceptional** (`\label{def:snprime}`, lines 489–490) if the
switched graph on `[m]` has a `(Q, Γ)`-switching set distinct from `[m]`. -/
def IsExceptional {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (h : m ≤ n) (S : Set (Fin n)), S ≠ Set.range (firstEmb h) ∧
    HasQGammaSwitchingSet
      (@SimpleGraph.qSwitch (Fin m) (Fin n) _ _ G (Classical.decRel G.Adj) Q (firstEmb h)) Q Γ S

@[simp]
theorem isExceptional_iff {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin n)) [dG : DecidableRel G.Adj] :
    IsExceptional Q Γ G ↔ ∃ (h : m ≤ n) (S : Set (Fin n)), S ≠ Set.range (firstEmb h) ∧
      HasQGammaSwitchingSet (G.qSwitch Q (firstEmb h)) Q Γ S := by
  unfold IsExceptional
  refine exists_congr fun h ↦ exists_congr fun S ↦ and_congr_right' ?_
  rw [qSwitch_congr_decidable G Q (firstEmb h) _ dG]

/-- A graph `G` on `Fin n` has a **unique switching** (`\label{def:snprime}`, line 490) if `[m]`
is the only `(Q, Γ)`-switching set in `G`. -/
def HasUniqueSwitching {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ (h : m ≤ n) (S : Set (Fin n)), HasQGammaSwitchingSet G Q Γ S → S = Set.range (firstEmb h)

/-- Definitional unfolding lemma for `HasUniqueSwitching`. -/
theorem hasUniqueSwitching_def {m n : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (G : SimpleGraph (Fin n)) :
    HasUniqueSwitching Q Γ G =
      ∀ (h : m ≤ n) (S : Set (Fin n)),
        HasQGammaSwitchingSet G Q Γ S → S = Set.range (firstEmb h) := by rfl

/-- The subset `𝒮'_n(Q, Γ) ⊆ 𝒮_n(Q, Γ)` (`\label{def:snprime}`, line 491) of non-exceptional
elements that have a unique switching. -/
def calSPrime {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m)) (n : ℕ) :
    Set (SimpleGraph (Fin n)) :=
  {G ∈ calS Q Γ n | ¬ IsExceptional Q Γ G ∧ HasUniqueSwitching Q Γ G}

/-- Membership characterization for `calSPrime`. -/
theorem mem_calSPrime_iff {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    {n : ℕ} (G : SimpleGraph (Fin n)) :
    G ∈ calSPrime Q Γ n ↔
      G ∈ calS Q Γ n ∧ ¬ IsExceptional Q Γ G ∧ HasUniqueSwitching Q Γ G := by rfl

/-- Inclusion `calSPrime Q Γ n ⊆ calS Q Γ n`. -/
theorem calSPrime_subset_calS {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (Γ : SimpleGraph (Fin m))
    (n : ℕ) : calSPrime Q Γ n ⊆ calS Q Γ n := by
  intro G hG
  exact (mem_calSPrime_iff Q Γ G).mp hG |>.1

end Papers.arxiv_2503_08627
