module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sopan Bansode, Sharad Barde, Ganesh Mundhe,
   "On Euler-Sombor Energy of Graphs", arXiv:2502.08304v1, https://arxiv.org/abs/2502.08304v1.
   Original paper copyright (c) 2025 Sopan Bansode, Sharad Barde, Ganesh Mundhe, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.SomborVariants
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Euler-Sombor Matrix, Eigenvalues, and Energy of Graphs: Definitions and Core API

This module formalizes the foundational definitions of Section 1 and the matrix structural
properties stated at the beginning of Section 2 of Sopan Bansode, Sharad Barde, and Ganesh Mundhe,
*On Euler-Sombor Energy of Graphs* (`arXiv:2502.08304v1`), built on canonical `SimpleGraph`,
topological-index (`SimpleGraph.eulerSomborWeight`, `SimpleGraph.eulerSomborIndex`,
`SimpleGraph.somborIndex`, `SimpleGraph.forgottenIndex`, `SimpleGraph.secondZagrebIndex`), and
degree-weighted adjacency carriers.

## Main declarations

* `Papers.arxiv_2502_08304.eulerSomborIndex_eq_sum_edgeFinset`,
  `Papers.arxiv_2502_08304.somborIndex_eq_sum_edgeFinset`,
  `Papers.arxiv_2502_08304.forgottenIndex_eq_sum_edgeFinset`,
  `Papers.arxiv_2502_08304.secondZagrebIndex_eq_sum_edgeFinset`: edge-sum identities matching
  Section 1 for the reused canonical `SimpleGraph` topological indices.
* `Papers.arxiv_2502_08304.esMatrix`: the Euler-Sombor matrix $ES(G)$ of a finite simple graph.
* `Papers.arxiv_2502_08304.esEigenvalues`: the Euler-Sombor eigenvalues
  $\nu_1(G) \ge \nu_2(G) \ge \dots \ge \nu_n(G)$ in non-increasing order.
* `Papers.arxiv_2502_08304.distinctEsEigenvalues`: the finite set of distinct Euler-Sombor
  eigenvalues of $G$.
* `Papers.arxiv_2502_08304.esEnergy`: the Euler-Sombor energy
  $E_{ES}(G) = \sum_{i=1}^n |\nu_i(G)|$.

## Source correspondence

* `main.tex`, Section 1 (lines 65–90): Sombor index $SO(G)$,
  Euler-Sombor index $ES(G)$, Forgotten index $FI(G)$, Second Zagreb index $SZ(G)$, Euler-Sombor
  matrix $ES(G)$, Euler-Sombor eigenvalues $\nu_i(G)$, and Euler-Sombor energy $E_{ES}(G)$.
* `main.tex`, Section 2 (line 99): symmetry, nonnegativity,
  irreducibility (for connected graphs), real spectrum, and zero trace of $ES(G)$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2502_08304

open Matrix SimpleGraph
open scoped BigOperators

/-! ### Private weight helpers -/

private lemma eulerSomborWeight_radicand_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + x * y := by
  have h : x ^ 2 + y ^ 2 + x * y = (x + y / 2) ^ 2 + 3 * (y / 2) ^ 2 := by ring
  rw [h]
  positivity

private lemma eulerSomborWeight_sq (x y : ℝ) :
    eulerSomborWeight x y ^ 2 = x ^ 2 + y ^ 2 + x * y := by
  rw [eulerSomborWeight_def]
  exact Real.sq_sqrt (eulerSomborWeight_radicand_nonneg x y)

/-! ### Topological indices (Section 1, lines 65–80) -/

section Indices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge-sum formula for `SimpleGraph.eulerSomborIndex` matching `main.tex` line 71. -/
theorem eulerSomborIndex_eq_sum_edgeFinset :
    G.eulerSomborIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦
            Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
              (G.degree u : ℝ) * (G.degree v : ℝ)),
            fun _ _ ↦ by dsimp; congr 1; ring⟩
          e := by
  rw [G.eulerSomborIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp [eulerSomborWeight_def]

/-- Edge-sum identity for `SimpleGraph.somborIndex` matching `main.tex` line 67. -/
theorem somborIndex_eq_sum_edgeFinset :
    G.somborIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦ Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2),
            fun _ _ ↦ by dsimp; rw [add_comm]⟩
          e := by
  rw [G.somborIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]

/-- Edge-sum identity for `SimpleGraph.forgottenIndex` matching `main.tex` line 75. -/
theorem forgottenIndex_eq_sum_edgeFinset :
    G.forgottenIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2,
            fun _ _ ↦ add_comm _ _⟩
          e := by
  rw [G.forgottenIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]

/-- Edge-sum identity for `SimpleGraph.secondZagrebIndex` matching `main.tex` line 79. -/
theorem secondZagrebIndex_eq_sum_edgeFinset :
    G.secondZagrebIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ),
            fun _ _ ↦ mul_comm _ _⟩
          e := by
  rw [G.secondZagrebIndex_def, G.edgeDegreeSum_def, G.edgeWeightSum_def]

/-- Combined edge-sum identity for $FI(G) + SZ(G)$. -/
theorem forgottenIndex_add_secondZagrebIndex_eq_sum_edgeFinset :
    G.forgottenIndex + G.secondZagrebIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦
            (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
              (G.degree u : ℝ) * (G.degree v : ℝ),
            fun _ _ ↦ by dsimp; ring⟩
          e := by
  rw [forgottenIndex_eq_sum_edgeFinset, secondZagrebIndex_eq_sum_edgeFinset,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

theorem forgottenIndex_add_secondZagrebIndex_nonneg :
    0 ≤ G.forgottenIndex + G.secondZagrebIndex :=
  add_nonneg G.forgottenIndex_nonneg G.secondZagrebIndex_nonneg

end Indices

/-! ### Euler-Sombor matrix (Section 1, lines 81–86 and Section 2, line 99) -/

section MatrixAPI

variable {V : Type*} [Fintype V]

section ExplicitGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Euler-Sombor matrix $ES(G)$ of a finite simple graph $G$, whose $(u, v)$ entry is
$\sqrt{d_u^2 + d_v^2 + d_u d_v}$ when $u$ and $v$ are adjacent and $0$ otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def esMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix eulerSomborWeight

theorem esMatrix_def : esMatrix G = G.weightedAdjMatrix eulerSomborWeight := by
  rfl

@[simp]
theorem esMatrix_apply (u v : V) :
    esMatrix G u v =
      if G.Adj u v then eulerSomborWeight (G.degree u) (G.degree v) else 0 :=
  G.weightedAdjMatrix_apply eulerSomborWeight u v

theorem esMatrix_apply_self (u : V) : esMatrix G u u = 0 :=
  G.weightedAdjMatrix_apply_self eulerSomborWeight u

/-- $ES(G)$ is a real symmetric matrix (`main.tex` line 99). -/
theorem isSymm_esMatrix : (esMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix eulerSomborWeight eulerSomborWeight_comm

/-- $ES(G)$ is Hermitian (`main.tex` line 99). -/
theorem isHermitian_esMatrix : (esMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix eulerSomborWeight eulerSomborWeight_comm

/-- $ES(G)$ has trace zero (`main.tex` line 99). -/
@[simp]
theorem trace_esMatrix : (esMatrix G).trace = 0 :=
  G.trace_weightedAdjMatrix eulerSomborWeight

/-- All entries of $ES(G)$ are nonnegative (`main.tex` line 99). -/
theorem esMatrix_nonneg (u v : V) : 0 ≤ esMatrix G u v := by
  rw [esMatrix_apply]
  split_ifs
  · exact eulerSomborWeight_nonneg _ _
  · exact le_rfl

/-- Hadamard-product representation of $ES(G)$ over the adjacency matrix $A(G)$. -/
theorem esMatrix_eq_hadamard_adjMatrix :
    esMatrix G =
      Matrix.hadamard
        (Matrix.of fun u v ↦ eulerSomborWeight (G.degree u) (G.degree v))
        (G.adjMatrix ℝ) := by
  ext u v
  by_cases h : G.Adj u v <;> simp [Matrix.hadamard, h]

/-- Graph isomorphisms intertwine $ES(G)$ via `Matrix.reindex`. -/
theorem esMatrix_reindex {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (esMatrix G) = esMatrix H :=
  e.weightedAdjMatrix_reindex eulerSomborWeight

/-- Second-moment trace formula $\mathrm{tr}(ES(G)^2) = 2 (FI(G) + SZ(G))$. -/
theorem trace_esMatrix_sq [DecidableEq V] :
    (esMatrix G ^ 2).trace = 2 * (G.forgottenIndex + G.secondZagrebIndex) := by
  have hsymm := isSymm_esMatrix G
  have htr : (esMatrix G ^ 2).trace = ∑ u : V, ∑ v : V, (esMatrix G u v) ^ 2 := by
    simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsymm.apply u v, ← sq]
  rw [htr]
  have hterm : ∀ u v : V,
      (esMatrix G u v) ^ 2 =
        if G.Adj u v then
          (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
            (G.degree u : ℝ) * (G.degree v : ℝ)
        else 0 := by
    intro u v
    rw [esMatrix_apply]
    split_ifs with h
    · exact eulerSomborWeight_sq _ _
    · norm_num
  simp_rw [hterm]
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ x ^ 2 + y ^ 2 + x * y
  have hψ : ∀ x y : ℝ, ψ x y = ψ y x := fun x y ↦ by dsimp [ψ]; ring
  have hdeg : ∑ u : V, ∑ v : V,
      (if G.Adj u v then ψ (G.degree u) (G.degree v) else 0) =
      2 * G.degreeTopologicalIndex ψ := by
    rw [G.degreeTopologicalIndex_def]
    ring
  rw [hdeg, G.degreeTopologicalIndex_eq_sum_edgeFinset ψ hψ,
    forgottenIndex_add_secondZagrebIndex_eq_sum_edgeFinset]

end ExplicitGraph

@[simp]
theorem esMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    esMatrix (⊥ : SimpleGraph V) = 0 :=
  weightedAdjMatrix_bot eulerSomborWeight

section ImplicitGraph

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem esMatrix_apply_of_adj {u v : V} (h : G.Adj u v) :
    esMatrix G u v =
      Real.sqrt ((G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 +
        (G.degree u : ℝ) * (G.degree v : ℝ)) := by
  simp [h, eulerSomborWeight_def]

theorem esMatrix_apply_of_not_adj {u v : V} (h : ¬ G.Adj u v) : esMatrix G u v = 0 := by
  simp [h]

/-- An entry of $ES(G)$ is strictly positive if and only if the vertices are adjacent. -/
theorem esMatrix_pos_iff_adj {u v : V} :
    0 < esMatrix G u v ↔ G.Adj u v := by
  rw [esMatrix_apply]
  split_ifs with h
  · simp only [h, iff_true]
    have hu : 0 < (G.degree u : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
    have hv : 0 < (G.degree v : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
    exact eulerSomborWeight_pos hu hv
  · simp [h]

theorem esMatrix_ne_zero_iff_adj {u v : V} :
    esMatrix G u v ≠ 0 ↔ G.Adj u v := by
  rw [← esMatrix_pos_iff_adj (G := G)]
  exact ⟨fun hne ↦ lt_of_le_of_ne (esMatrix_nonneg G u v) hne.symm, ne_of_gt⟩

/-- If every edge of $G$ has constant Euler-Sombor weight $c$, then $ES(G) = c \, A(G)$. -/
theorem esMatrix_eq_smul_adjMatrix_of_const {c : ℝ}
    (hc : ∀ u v, G.Adj u v → eulerSomborWeight (G.degree u) (G.degree v) = c) :
    esMatrix G = c • G.adjMatrix ℝ := by
  ext u v
  by_cases h : G.Adj u v
  · simp [h, hc u v h]
  · simp [h]

/-- For an $r$-regular graph $G$, $ES(G) = (r \sqrt{3}) A(G)$. -/
theorem esMatrix_of_isRegularOfDegree {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    esMatrix G = ((r : ℝ) * Real.sqrt 3) • G.adjMatrix ℝ := by
  rw [esMatrix_def, G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree _ hreg,
    eulerSomborWeight_self (Nat.cast_nonneg r), mul_comm]

private noncomputable def walkToEsQuiverPath :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (esMatrix G).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (esMatrix G).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (esMatrix G).toQuiver
    (Quiver.Hom.toPath (PLift.up (esMatrix_pos_iff_adj.mpr hadj))).comp
      (walkToEsQuiverPath w)

private lemma walkToEsQuiverPath_length :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (esMatrix G).toQuiver _ _ (walkToEsQuiverPath w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (esMatrix G).toQuiver
    dsimp only [walkToEsQuiverPath]
    rw [@Quiver.Path.length_comp V (esMatrix G).toQuiver,
      @Quiver.Path.length_toPath V (esMatrix G).toQuiver,
      walkToEsQuiverPath_length w, Walk.length_cons, Nat.add_comm]

/-- For a connected graph $G$ on at least two vertices, $ES(G)$ is an irreducible matrix
(`main.tex` line 99). -/
theorem isIrreducible_esMatrix_of_connected [Nontrivial V] (hG : G.Connected) :
    (esMatrix G).IsIrreducible := by
  refine ⟨fun u v ↦ esMatrix_nonneg G u v, fun u v ↦ ?_⟩
  obtain ⟨k, hku⟩ := exists_ne u
  obtain ⟨w₁⟩ := hG u k
  obtain ⟨w₂⟩ := hG k v
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hku.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk u v := w₁.append w₂
  refine ⟨walkToEsQuiverPath w, ?_⟩
  rw [walkToEsQuiverPath_length w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

end ImplicitGraph

end MatrixAPI

/-! ### Euler-Sombor eigenvalues and energy (Section 1, lines 87–90) -/

section SpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

section ExplicitSpectrum

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Euler-Sombor eigenvalues $\nu_1(G) \ge \nu_2(G) \ge \dots \ge \nu_n(G)$ of $G$,
indexed by `Fin (Fintype.card V)` in non-increasing order. -/
@[nolint defsWithUnderscore]
noncomputable def esEigenvalues : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues eulerSomborWeight eulerSomborWeight_comm

theorem esEigenvalues_def :
    esEigenvalues G = G.weightedAdjEigenvalues eulerSomborWeight eulerSomborWeight_comm := by
  rfl

theorem esEigenvalues_eq_eigenvalues₀ :
    esEigenvalues G = (isHermitian_esMatrix G).eigenvalues₀ :=
  G.weightedAdjEigenvalues_def eulerSomborWeight eulerSomborWeight_comm

theorem esEigenvalues_antitone : Antitone (esEigenvalues G) :=
  G.weightedAdjEigenvalues_antitone eulerSomborWeight eulerSomborWeight_comm

theorem esEigenvalues_zero_nonneg [Nonempty V] :
    0 ≤ esEigenvalues G ⟨0, Fintype.card_pos⟩ :=
  G.weightedSpectralRadius_nonneg eulerSomborWeight eulerSomborWeight_comm

theorem abs_esEigenvalues_le_zero [Nonempty V] (i : Fin (Fintype.card V)) :
    |esEigenvalues G i| ≤ esEigenvalues G ⟨0, Fintype.card_pos⟩ :=
  G.abs_weightedAdjEigenvalues_le_weightedSpectralRadius eulerSomborWeight
    eulerSomborWeight_comm (fun _ _ _ ↦ eulerSomborWeight_nonneg _ _) i

@[simp]
theorem sum_esEigenvalues_eq_zero : ∑ i : Fin (Fintype.card V), esEigenvalues G i = 0 :=
  G.sum_weightedAdjEigenvalues_eq_zero eulerSomborWeight eulerSomborWeight_comm

theorem roots_charpoly_esMatrix :
    (esMatrix G).charpoly.roots = Multiset.map (esEigenvalues G) Finset.univ.val :=
  G.roots_charpoly_weightedAdjMatrix eulerSomborWeight eulerSomborWeight_comm

theorem charpoly_esMatrix_eq_prod :
    (esMatrix G).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (esEigenvalues G i)) :=
  G.charpoly_weightedAdjMatrix_eq_prod eulerSomborWeight eulerSomborWeight_comm

/-- Sum of squares of the Euler-Sombor eigenvalues equals $2 (FI(G) + SZ(G))$. -/
theorem sum_esEigenvalues_sq :
    ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 =
      2 * (G.forgottenIndex + G.secondZagrebIndex) := by
  have hH := isHermitian_esMatrix G
  have hsum :
      ∑ i : Fin (Fintype.card V), esEigenvalues G i ^ 2 = ∑ v : V, hH.eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [esEigenvalues_eq_eigenvalues₀, hH.eigenvalues_apply_equivOfCardEq]
  have htr : ((esMatrix G) ^ 2).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_pow_eq_sum_eigenvalues_pow 2
  rw [hsum, ← htr, trace_esMatrix_sq G]

/-- Graph isomorphisms preserve the sorted Euler-Sombor eigenvalues. -/
theorem esEigenvalues_congr {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    esEigenvalues G = esEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) :=
  e.weightedAdjEigenvalues_eq eulerSomborWeight eulerSomborWeight_comm

/-- The finite set of distinct Euler-Sombor eigenvalues of $G$. -/
@[nolint defsWithUnderscore]
noncomputable def distinctEsEigenvalues : Finset ℝ :=
  Finset.univ.image (esEigenvalues G)

theorem distinctEsEigenvalues_def :
    distinctEsEigenvalues G = Finset.univ.image (esEigenvalues G) := by
  rfl

@[simp]
theorem mem_distinctEsEigenvalues_iff (x : ℝ) :
    x ∈ distinctEsEigenvalues G ↔ ∃ i : Fin (Fintype.card V), esEigenvalues G i = x :=
  Finset.mem_image.trans ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

/-- Graph isomorphisms preserve the set of distinct Euler-Sombor eigenvalues. -/
theorem distinctEsEigenvalues_congr {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    distinctEsEigenvalues G = distinctEsEigenvalues H := by
  ext x
  simp only [mem_distinctEsEigenvalues_iff, esEigenvalues_congr G e, Function.comp_apply]
  exact (finCongr (Fintype.card_congr e.toEquiv)).exists_congr_left

/-- The Euler-Sombor energy $E_{ES}(G) = \sum_{i=1}^n |\nu_i(G)|$ of $G$. -/
@[nolint defsWithUnderscore]
noncomputable def esEnergy : ℝ :=
  G.degreeWeightedEnergy eulerSomborWeight

theorem esEnergy_def : esEnergy G = G.degreeWeightedEnergy eulerSomborWeight := by
  rfl

/-- $E_{ES}(G)$ equals the Hermitian matrix energy of $ES(G)$. -/
theorem esEnergy_eq_isHermitian_energy :
    esEnergy G = (isHermitian_esMatrix G).energy := by
  rw [esEnergy_def, G.degreeWeightedEnergy_def, ← esMatrix_def,
    ← (isHermitian_esMatrix G).energy_eq_charpolyEnergy]

/-- $E_{ES}(G) = \sum_{i=1}^n |\nu_i(G)|$ (`main.tex` line 89). -/
theorem esEnergy_eq_sum_abs_esEigenvalues :
    esEnergy G = ∑ i : Fin (Fintype.card V), |esEigenvalues G i| := by
  rw [esEnergy_eq_isHermitian_energy, Matrix.IsHermitian.energy_eq_sum_eigenvalues₀,
    esEigenvalues_eq_eigenvalues₀]

theorem esEnergy_eq_charpolyEnergy :
    esEnergy G = (esMatrix G).charpolyEnergy :=
  G.degreeWeightedEnergy_def eulerSomborWeight

theorem esEnergy_nonneg : 0 ≤ esEnergy G := by
  rw [esEnergy_eq_sum_abs_esEigenvalues]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Graph isomorphisms preserve the Euler-Sombor energy. -/
theorem esEnergy_congr {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    esEnergy G = esEnergy H :=
  e.weightedEnergy_eq eulerSomborWeight

end ExplicitSpectrum

@[simp]
theorem esEnergy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    esEnergy (⊥ : SimpleGraph V) = 0 :=
  degreeWeightedEnergy_bot eulerSomborWeight

section ImplicitSpectrum

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Nonnegative scalar proportionality $ES(G) = c \, A(G)$ ($c \ge 0$) scales the sorted
eigenvalues by $c$. -/
theorem esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul {c : ℝ} (hc : 0 ≤ c)
    (hM : esMatrix G = c • G.adjMatrix ℝ) (i : Fin (Fintype.card V)) :
    esEigenvalues G i = c * G.adjEigenvalues i := by
  have hanti₁ : Antitone (esEigenvalues G) := esEigenvalues_antitone G
  have hanti₂ : Antitone (fun j : Fin (Fintype.card V) ↦ c * G.adjEigenvalues j) :=
    fun _ _ hij ↦ mul_le_mul_of_nonneg_left (G.adjEigenvalues_antitone hij) hc
  have hroots₁ : (esMatrix G).charpoly.roots =
      Multiset.map (esEigenvalues G) Finset.univ.val :=
    roots_charpoly_esMatrix G
  have hroots₂ : (esMatrix G).charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card V) ↦ c * G.adjEigenvalues j) Finset.univ.val := by
    rw [hM, G.isHermitian_adjMatrix_real.charpoly_smul_eq c]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have heig : ∀ j : Fin (Fintype.card V),
        G.isHermitian_adjMatrix_real.eigenvalues (e j) = G.adjEigenvalues j := by
      intro j
      rw [G.adjEigenvalues_def]
      exact G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq j
    have hprod : (∏ v : V, (Polynomial.X -
        Polynomial.C (c * G.isHermitian_adjMatrix_real.eigenvalues v))) =
        ∏ j : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (c * G.adjEigenvalues j)) := by
      rw [← Equiv.prod_comp e]
      simp_rw [heig]
    have hmap :
        Multiset.map (fun j : Fin (Fintype.card V) ↦
          Polynomial.X - Polynomial.C (c * G.adjEigenvalues j)) Finset.univ.val =
          (Finset.univ.val.map fun j : Fin (Fintype.card V) ↦ c * G.adjEigenvalues j).map
            fun a : ℝ ↦ Polynomial.X - Polynomial.C a := by
      rw [Multiset.map_map]
      rfl
    rw [hprod, Finset.prod_eq_multiset_prod, hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have hperm : List.Perm (List.ofFn (esEigenvalues G))
      (List.ofFn (fun j ↦ c * G.adjEigenvalues j)) := by
    rw [← Multiset.coe_eq_coe]
    have hm1 : (List.ofFn (esEigenvalues G) : Multiset ℝ) =
        Multiset.map (esEigenvalues G) Finset.univ.val := by
      simp [List.ofFn_eq_map, Fin.univ_val_map]
    have hm2 : (List.ofFn (fun j ↦ c * G.adjEigenvalues j) : Multiset ℝ) =
        Multiset.map (fun j ↦ c * G.adjEigenvalues j) Finset.univ.val := by
      simp [List.ofFn_eq_map, Fin.univ_val_map]
    rw [hm1, hm2, ← hroots₁, hroots₂]
  have hsort₁ : (List.ofFn (esEigenvalues G)).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hanti₁ (le_of_lt hij)
  have hsort₂ : (List.ofFn (fun j ↦ c * G.adjEigenvalues j)).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hanti₂ (le_of_lt hij)
  have hlist : List.ofFn (esEigenvalues G) = List.ofFn (fun j ↦ c * G.adjEigenvalues j) :=
    hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) hsort₁ hsort₂
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using hget

/-- If $ES(G) = c \, A(G)$ with $c \ge 0$, then $E_{ES}(G) = c \, E(G)$. -/
theorem esEnergy_eq_mul_energy_of_esMatrix_eq_smul {c : ℝ} (hc : 0 ≤ c)
    (hM : esMatrix G = c • G.adjMatrix ℝ) :
    esEnergy G = c * G.energy := by
  rw [esEnergy_eq_sum_abs_esEigenvalues, G.energy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [esEigenvalues_eq_mul_adjEigenvalues_of_esMatrix_eq_smul hc hM i, abs_mul,
    abs_of_nonneg hc]

end ImplicitSpectrum

end SpectrumAndEnergy

end Papers.arxiv_2502_08304
