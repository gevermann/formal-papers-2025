/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for Expansion in Distance Matrices (`arXiv:2503.10895`)

Core definitions and basic API for John Byrne, Jacob Johnston, Carl Schildkraut, and Michael Tait,
*Expansion in Distance Matrices* (`arXiv:2503.10895`).

## Main declarations

- **Graph distance Cheeger constant**: `distSum` (`D(S, T)`), `distVol` (`vol(S)`),
  `distConductance` (`h(S)`), `distCheeger` (`h_G`), `distVol_eq_distSum_add_cut` (Eq. (2)),
  `inducedEdgeCount` (`e(S)`), and `IsCompleteBipartitePlusEdges`.
- **Finite metric space normalized distance Laplacian**: `metricTransmission`,
  `metricDistMatrix`, `metricTransmissionMatrix`, `metricSqrtTransmissionMatrix`,
  `metricInvSqrtTransmissionMatrix`, `metricDistLapMatrix`, `metricNormDistLapMatrix`,
  `metricNormDistLapEigenvalue`, `metricSpectralGap`, `metricNormDistLapRayleigh`, and basic
  symmetry/PSD/Rayleigh identities.
- **Graph–metric bridge**: `graphMetricSpace` equipping a connected finite graph with its
  shortest-path `MetricSpace`, and exact identification of `metricNormDistLapMatrix` /
  `metricSpectralGap` with `SimpleGraph.normDistLapMatrix` /
  `SimpleGraph.normDistLapEigenvalue ⟨1, _⟩`.
- **Cayley / circulant matrices & Conjecture 1.3**: `abelianCirculantMatrix` (`M_f`) and
  `TwoThirdsConjecture`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2503_10895

/-! ### 1. Distance Volume, Conductance, Cheeger Constant, and Graph Partition Notation -/

section CheegerBasic

variable {V : Type*}

/-- The pairwise distance sum `D(S, T) = ∑ u ∈ S, ∑ v ∈ T, d(u, v)` in a graph `G`. -/
noncomputable def distSum (G : SimpleGraph V) (S T : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ T, G.dist u v

theorem distSum_def (G : SimpleGraph V) (S T : Finset V) :
    distSum G S T = ∑ u ∈ S, ∑ v ∈ T, G.dist u v := by rfl

theorem distSum_comm (G : SimpleGraph V) (S T : Finset V) :
    distSum G S T = distSum G T S := by
  rw [distSum_def, distSum_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ G.dist_comm

/-- The number of edges `e(S)` of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card (G.induce (S : Set V)).edgeSet

theorem inducedEdgeCount_def (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S = Nat.card (G.induce (S : Set V)).edgeSet := by rfl

theorem inducedEdgeCount_eq_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    inducedEdgeCount G S = (G.induce (S : Set V)).edgeFinset.card := by
  rw [inducedEdgeCount_def, ← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

theorem two_mul_inducedEdgeCount_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
  rw [inducedEdgeCount_eq_edgeFinset_card]
  have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x : (S : Set V),
      (G.induce (S : Set V)).degree x = ∑ y : (S : Set V), if G.Adj x.1 y.1 then 1 else 0 := by
    intro x
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def, Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp [SimpleGraph.mem_neighborSet]
  rw [← hhand]
  simp_rw [hdeg]
  have hinner : ∀ x : (S : Set V),
      (∑ y : (S : Set V), if G.Adj x.1 y.1 then (1 : ℕ) else 0) =
        ∑ y ∈ S, if G.Adj x.1 y then 1 else 0 := by
    intro x
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach S fun y ↦ if G.Adj x.1 y then 1 else 0
  simp_rw [hinner]
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach S fun x ↦ ∑ y ∈ S, if G.Adj x y then 1 else 0

theorem inducedEdgeCount_eq_zero_iff (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S = 0 ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  classical
  have h := two_mul_inducedEdgeCount_eq_sum G S
  constructor
  · intro h0 u hu v hv hadj
    have hsum0 : ∑ a ∈ S, ∑ b ∈ S, (if G.Adj a b then (1 : ℕ) else 0) = 0 := by omega
    have hu0 := (Finset.sum_eq_zero_iff.mp hsum0) u hu
    have hv0 := (Finset.sum_eq_zero_iff.mp hu0) v hv
    simp [hadj] at hv0
  · intro hall
    have hsum0 : ∑ a ∈ S, ∑ b ∈ S, (if G.Adj a b then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by simp [hall a ha b hb]
    omega

end CheegerBasic

section CheegerFintype

variable {V : Type*} [Fintype V]

/-- The distance volume `vol(S) = ∑ u ∈ S, t(u)` of a vertex subset `S`. -/
noncomputable def distVol (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ u ∈ S, G.transmission u

theorem distVol_def (G : SimpleGraph V) (S : Finset V) :
    distVol G S = ∑ u ∈ S, G.transmission u := by rfl

theorem distVol_pos_of_connected [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) : 0 < distVol G S := by
  obtain ⟨u, hu⟩ := hS
  rw [distVol_def]
  exact lt_of_lt_of_le (hG.transmission_pos u) <|
    Finset.single_le_sum (f := fun u ↦ G.transmission u) (fun _ _ ↦ Nat.zero_le _) hu

end CheegerFintype

section CheegerDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem distSum_pos_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    0 < distSum G S Sᶜ := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  have huv : u ≠ v := fun h ↦ by subst h; exact (Finset.mem_compl.mp hv) hu
  have hpos : 0 < G.dist u v := hG.pos_dist_of_ne huv
  rw [distSum_def]
  exact lt_of_lt_of_le hpos <|
    (Finset.single_le_sum (f := fun v ↦ G.dist u v) (fun _ _ ↦ Nat.zero_le _) hv).trans <|
      Finset.single_le_sum (f := fun u ↦ ∑ v ∈ Sᶜ, G.dist u v) (fun _ _ ↦ Nat.zero_le _) hu

/-- Equation (2): `vol(S) = D(S, S) + D(S, Sᶜ)`. -/
theorem distVol_eq_distSum_add_cut (G : SimpleGraph V) (S : Finset V) :
    distVol G S = distSum G S S + distSum G S Sᶜ := by
  rw [distVol_def, distSum_def, distSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [SimpleGraph.transmission_def, ← Finset.sum_union disjoint_compl_right,
    Finset.union_compl]

/-- The distance conductance `h(S) = D(S, Sᶜ) / min(vol(S), vol(Sᶜ))` of a vertex subset `S`. -/
noncomputable def distConductance (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (distSum G S Sᶜ : ℝ) / min (distVol G S : ℝ) (distVol G Sᶜ : ℝ)

theorem distConductance_def (G : SimpleGraph V) (S : Finset V) :
    distConductance G S =
      (distSum G S Sᶜ : ℝ) / min (distVol G S : ℝ) (distVol G Sᶜ : ℝ) := by rfl

theorem distConductance_compl (G : SimpleGraph V) (S : Finset V) :
    distConductance G Sᶜ = distConductance G S := by
  rw [distConductance_def, distConductance_def, compl_compl, distSum_comm, min_comm]

theorem distConductance_nonneg (G : SimpleGraph V) (S : Finset V) :
    0 ≤ distConductance G S := by
  rw [distConductance_def]
  exact div_nonneg (Nat.cast_nonneg _) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The set of distance conductances `h(S)` over all nonempty proper subsets `S ⊂ V`. -/
def distConductanceSet (G : SimpleGraph V) : Set ℝ :=
  {r : ℝ | ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ distConductance G S = r}

theorem distConductanceSet_def (G : SimpleGraph V) :
    distConductanceSet G =
      {r : ℝ | ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ distConductance G S = r} := by rfl

theorem distConductanceSet_finite (G : SimpleGraph V) : (distConductanceSet G).Finite := by
  refine ((Set.finite_univ : (Set.univ : Set (Finset V)).Finite).image
    (distConductance G)).subset ?_
  rintro r ⟨S, _, _, rfl⟩
  exact ⟨S, Set.mem_univ _, rfl⟩

theorem distConductanceSet_nonempty [Nontrivial V] (G : SimpleGraph V) :
    (distConductanceSet G).Nonempty := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  refine ⟨distConductance G {u}, {u}, Finset.singleton_nonempty u, ?_, rfl⟩
  intro h
  have hv : v ∈ ({u} : Finset V) := h ▸ Finset.mem_univ v
  exact huv (Finset.mem_singleton.mp hv).symm

/-- The Cheeger constant `h_G = min_{∅ ≠ S ⊂ V} h(S)` of the normalized distance Laplacian. -/
noncomputable def distCheeger (G : SimpleGraph V) : ℝ :=
  sInf (distConductanceSet G)

theorem distCheeger_def (G : SimpleGraph V) :
    distCheeger G = sInf (distConductanceSet G) := by rfl

theorem distCheeger_le_distConductance (G : SimpleGraph V) {S : Finset V}
    (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    distCheeger G ≤ distConductance G S :=
  csInf_le (distConductanceSet_finite G).bddBelow ⟨S, hS, hS', rfl⟩

/-- Existence of a Cheeger partition `S, Sᶜ` attaining `h_G = h(S)` with `vol(S) ≤ vol(Sᶜ)`. -/
theorem exists_cheegerPartition [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧
      distVol G S ≤ distVol G Sᶜ ∧ distConductance G S = distCheeger G := by
  have hfin := distConductanceSet_finite G
  have hne := distConductanceSet_nonempty G
  have hmem : distCheeger G ∈ distConductanceSet G :=
    hfin.isClosed.csInf_mem hne hfin.bddBelow
  obtain ⟨S, hS, hS', hEq⟩ := hmem
  by_cases hvol : distVol G S ≤ distVol G Sᶜ
  · exact ⟨S, hS, hS', hvol, hEq⟩
  · have hSc_ne : Sᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
      exact hS' h
    refine ⟨Sᶜ, hSc_ne, ?_, ?_, by rw [distConductance_compl, hEq]⟩
    · intro hc
      have hSe : S = ∅ := by simpa using congrArg compl hc
      exact hS.ne_empty hSe
    · rw [compl_compl]; omega

/-- `G` is obtained from `K_{m, m+1}` by embedding at most `k` edges in the larger part: there
exists a bipartition `S, Sᶜ` with `|S| = m`, `|Sᶜ| = m + 1`, `e(S) = 0`, all edges between `S`
and `Sᶜ` present, and `e(Sᶜ) ≤ k`. -/
def IsCompleteBipartitePlusEdges (G : SimpleGraph V) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ Sᶜ.card = m + 1 ∧
    inducedEdgeCount G S = 0 ∧
    (∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) ∧
    inducedEdgeCount G Sᶜ ≤ k

theorem isCompleteBipartitePlusEdges_def (G : SimpleGraph V) (m k : ℕ) :
    IsCompleteBipartitePlusEdges G m k =
      (∃ S : Finset V, S.card = m ∧ Sᶜ.card = m + 1 ∧
        inducedEdgeCount G S = 0 ∧
        (∀ u ∈ S, ∀ w ∈ Sᶜ, G.Adj u w) ∧
        inducedEdgeCount G Sᶜ ≤ k) := by rfl

end CheegerDefs

/-! ### 2. Normalized Distance Laplacian of a Finite Metric Space -/

section MetricLaplacian

/-- The transmission `t(u) = ∑ v, d(u, v)` of a point `u` in a finite metric space `X`. -/
noncomputable def metricTransmission (X : Type*) [Fintype X] [MetricSpace X] (u : X) : ℝ :=
  ∑ v : X, dist u v

theorem metricTransmission_def {X : Type*} [Fintype X] [MetricSpace X] (u : X) :
    metricTransmission X u = ∑ v : X, dist u v := by rfl

theorem metricTransmission_nonneg {X : Type*} [Fintype X] [MetricSpace X] (u : X) :
    0 ≤ metricTransmission X u :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

theorem metricTransmission_pos {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] (u : X) :
    0 < metricTransmission X u := by
  obtain ⟨v, huv⟩ := exists_ne u
  exact lt_of_lt_of_le (dist_pos.mpr huv.symm) <|
    Finset.single_le_sum (f := fun w ↦ dist u w) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ v)

/-- The distance matrix `D(X, d)` with `(u, v)`-entry `dist u v`. -/
noncomputable def metricDistMatrix (X : Type*) [MetricSpace X] : Matrix X X ℝ :=
  Matrix.of fun u v ↦ dist u v

theorem metricDistMatrix_def {X : Type*} [MetricSpace X] :
    metricDistMatrix X = Matrix.of fun u v ↦ dist u v := by rfl

@[simp] theorem metricDistMatrix_apply {X : Type*} [MetricSpace X] (u v : X) :
    metricDistMatrix X u v = dist u v := by rfl

/-- The diagonal transmission matrix `T(X, d) = diag(t(u))`. -/
noncomputable def metricTransmissionMatrix (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] :
    Matrix X X ℝ :=
  Matrix.diagonal (metricTransmission X)

theorem metricTransmissionMatrix_def {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    metricTransmissionMatrix X = Matrix.diagonal (metricTransmission X) := by rfl

/-- The square-root transmission matrix `T(X, d)^{1/2}`. -/
noncomputable def metricSqrtTransmissionMatrix (X : Type*) [Fintype X] [DecidableEq X]
    [MetricSpace X] : Matrix X X ℝ :=
  Matrix.diagonal fun u ↦ Real.sqrt (metricTransmission X u)

theorem metricSqrtTransmissionMatrix_def {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    metricSqrtTransmissionMatrix X =
      Matrix.diagonal fun u ↦ Real.sqrt (metricTransmission X u) := by rfl

@[simp] theorem metricSqrtTransmissionMatrix_mulVec_apply {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] (y : X → ℝ) (u : X) :
    (metricSqrtTransmissionMatrix X *ᵥ y) u = Real.sqrt (metricTransmission X u) * y u := by
  rw [metricSqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

/-- The Moore–Penrose inverse square-root transmission matrix `T(X, d)^{-1/2}`. -/
noncomputable def metricInvSqrtTransmissionMatrix (X : Type*) [Fintype X] [DecidableEq X]
    [MetricSpace X] : Matrix X X ℝ :=
  Matrix.diagonal fun u ↦ (Real.sqrt (metricTransmission X u))⁻¹

theorem metricInvSqrtTransmissionMatrix_def {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] :
    metricInvSqrtTransmissionMatrix X =
      Matrix.diagonal fun u ↦ (Real.sqrt (metricTransmission X u))⁻¹ := by rfl

@[simp] theorem metricInvSqrtTransmissionMatrix_mulVec_apply {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] (x : X → ℝ) (u : X) :
    (metricInvSqrtTransmissionMatrix X *ᵥ x) u = (Real.sqrt (metricTransmission X u))⁻¹ * x u := by
  rw [metricInvSqrtTransmissionMatrix_def, Matrix.mulVec_diagonal]

/-- The unnormalized distance Laplacian `T(X, d) - D(X, d)`. -/
noncomputable def metricDistLapMatrix (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] :
    Matrix X X ℝ :=
  metricTransmissionMatrix X - metricDistMatrix X

theorem metricDistLapMatrix_def {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    metricDistLapMatrix X = metricTransmissionMatrix X - metricDistMatrix X := by rfl

/-- The normalized distance Laplacian `D^L(X, d) = T^{-1/2} (T - D) T^{-1/2}`. -/
noncomputable def metricNormDistLapMatrix (X : Type*) [Fintype X] [DecidableEq X] [MetricSpace X] :
    Matrix X X ℝ :=
  metricInvSqrtTransmissionMatrix X * metricDistLapMatrix X * metricInvSqrtTransmissionMatrix X

theorem metricNormDistLapMatrix_def {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    metricNormDistLapMatrix X =
      metricInvSqrtTransmissionMatrix X * metricDistLapMatrix X *
        metricInvSqrtTransmissionMatrix X := by rfl

theorem metricNormDistLapMatrix_apply {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]
    [Nontrivial X] (u v : X) :
    metricNormDistLapMatrix X u v =
      if u = v then 1
      else -dist u v / Real.sqrt (metricTransmission X u * metricTransmission X v) := by
  rw [metricNormDistLapMatrix_def, metricInvSqrtTransmissionMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, metricDistLapMatrix_def, Matrix.sub_apply, metricTransmissionMatrix_def,
    metricDistMatrix_apply]
  have hu : 0 < metricTransmission X u := metricTransmission_pos u
  have hv : 0 < metricTransmission X v := metricTransmission_pos v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, dist_self, sub_zero, ↓reduceIte]
    have hsq := Real.mul_self_sqrt hu.le
    field_simp [(Real.sqrt_pos.mpr hu).ne']
    linarith
  · simp only [Matrix.diagonal_apply_ne _ huv, zero_sub, huv, ↓reduceIte]
    rw [Real.sqrt_mul hu.le]
    ring

theorem isSymm_metricNormDistLapMatrix {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    (metricNormDistLapMatrix X).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, metricNormDistLapMatrix_def,
    metricInvSqrtTransmissionMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    metricDistLapMatrix_def, Matrix.sub_apply, metricTransmissionMatrix_def,
    metricDistMatrix_apply, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · simp [huv, Ne.symm huv, dist_comm]; ring

theorem isHermitian_metricNormDistLapMatrix {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] : (metricNormDistLapMatrix X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_metricNormDistLapMatrix

/-- Quadratic form identity for `T(X, d) - D(X, d)`. -/
theorem two_mul_dotProduct_metricDistLapMatrix_mulVec {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] (y : X → ℝ) :
    2 * (y ⬝ᵥ (metricDistLapMatrix X *ᵥ y)) =
      ∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2 := by
  have hact : ∀ v : X, (metricDistLapMatrix X *ᵥ y) v = ∑ u : X, dist u v * (y v - y u) := by
    intro v
    rw [metricDistLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, metricTransmissionMatrix_def,
      Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, metricTransmission_def, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [metricDistMatrix_apply, dist_comm, mul_sub]
  have hdot : y ⬝ᵥ (metricDistLapMatrix X *ᵥ y) =
      ∑ v : X, ∑ u : X, dist u v * (y v * (y v - y u)) := by
    simp only [dotProduct, hact, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [two_mul, hdot]
  conv_lhs => enter [1]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [dist_comm v u]; ring

/-- Change-of-variables identity `(T^{1/2} y)ᵀ D^L (T^{1/2} y) = yᵀ (T - D) y`. -/
theorem dotProduct_metricNormDistLapMatrix_mulVec_sqrt {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] [Nontrivial X] (y : X → ℝ) :
    (metricSqrtTransmissionMatrix X *ᵥ y) ⬝ᵥ
        (metricNormDistLapMatrix X *ᵥ (metricSqrtTransmissionMatrix X *ᵥ y)) =
      y ⬝ᵥ (metricDistLapMatrix X *ᵥ y) := by
  have hid : metricInvSqrtTransmissionMatrix X * metricSqrtTransmissionMatrix X = 1 := by
    rw [metricInvSqrtTransmissionMatrix_def, metricSqrtTransmissionMatrix_def,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (metricTransmission_pos u)).ne'
  have hid' : metricSqrtTransmissionMatrix X * metricInvSqrtTransmissionMatrix X = 1 := by
    rw [metricSqrtTransmissionMatrix_def, metricInvSqrtTransmissionMatrix_def,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (metricTransmission_pos u)).ne'
  have hsymm : (metricSqrtTransmissionMatrix X)ᵀ = metricSqrtTransmissionMatrix X :=
    Matrix.diagonal_transpose _
  calc (metricSqrtTransmissionMatrix X *ᵥ y) ⬝ᵥ
          (metricNormDistLapMatrix X *ᵥ (metricSqrtTransmissionMatrix X *ᵥ y))
      = (y ᵥ* metricSqrtTransmissionMatrix X) ⬝ᵥ
          (metricNormDistLapMatrix X *ᵥ (metricSqrtTransmissionMatrix X *ᵥ y)) := by
        rw [← Matrix.vecMul_transpose, hsymm]
    _ = y ⬝ᵥ (metricSqrtTransmissionMatrix X *ᵥ
          (metricNormDistLapMatrix X *ᵥ (metricSqrtTransmissionMatrix X *ᵥ y))) :=
        (Matrix.dotProduct_mulVec _ _ _).symm
    _ = y ⬝ᵥ (metricDistLapMatrix X *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, metricNormDistLapMatrix_def,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hid', Matrix.one_mul, Matrix.mul_assoc, hid,
          Matrix.mul_one]

/-- The `i`-th ascending eigenvalue of `metricNormDistLapMatrix X`. -/
noncomputable def metricNormDistLapEigenvalue (X : Type*) [Fintype X] [MetricSpace X]
    (i : Fin (Fintype.card X)) : ℝ := by
  classical exact (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc i

theorem metricNormDistLapEigenvalue_def {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]
    (i : Fin (Fintype.card X)) :
    metricNormDistLapEigenvalue X i =
      (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc i := by
  unfold metricNormDistLapEigenvalue
  congr 1
  have hdec : Classical.decEq X = ‹DecidableEq X› := Subsingleton.elim _ _
  subst hdec; rfl

/-- The spectral gap `∂_2(X, d)` of `metricNormDistLapMatrix X` (the second smallest eigenvalue). -/
noncomputable def metricSpectralGap (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] : ℝ :=
  metricNormDistLapEigenvalue X ⟨1, Fintype.one_lt_card⟩

theorem metricSpectralGap_def {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X] :
    metricSpectralGap X = metricNormDistLapEigenvalue X ⟨1, Fintype.one_lt_card⟩ := by rfl

/-- The Rayleigh quotient `(∑_{u,v} d(u,v) (y_u - y_v)^2) / (2 ∑_u t(u) y_u^2)`. -/
noncomputable def metricNormDistLapRayleigh (X : Type*) [Fintype X] [MetricSpace X] (y : X → ℝ) :
    ℝ :=
  (∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2) / (2 * ∑ u : X, metricTransmission X u * y u ^ 2)

theorem metricNormDistLapRayleigh_def {X : Type*} [Fintype X] [MetricSpace X] (y : X → ℝ) :
    metricNormDistLapRayleigh X y =
      (∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2) /
        (2 * ∑ u : X, metricTransmission X u * y u ^ 2) := by rfl

theorem metricNormDistLapRayleigh_eq_rayleighQuotient {X : Type*} [Fintype X] [DecidableEq X]
    [MetricSpace X] [Nontrivial X] (y : X → ℝ) :
    metricNormDistLapRayleigh X y =
      Matrix.rayleighQuotient (metricNormDistLapMatrix X)
        (metricSqrtTransmissionMatrix X *ᵥ y) := by
  rw [metricNormDistLapRayleigh_def, Matrix.rayleighQuotient_def,
    dotProduct_metricNormDistLapMatrix_mulVec_sqrt]
  have hnum := two_mul_dotProduct_metricDistLapMatrix_mulVec y
  have hden : (metricSqrtTransmissionMatrix X *ᵥ y) ⬝ᵥ (metricSqrtTransmissionMatrix X *ᵥ y) =
      ∑ u : X, metricTransmission X u * y u ^ 2 := by
    simp only [dotProduct, metricSqrtTransmissionMatrix_mulVec_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsq := Real.mul_self_sqrt (metricTransmission_nonneg u)
    calc Real.sqrt (metricTransmission X u) * y u * (Real.sqrt (metricTransmission X u) * y u)
        = (Real.sqrt (metricTransmission X u) * Real.sqrt (metricTransmission X u)) * y u ^ 2 := by
          ring
      _ = metricTransmission X u * y u ^ 2 := by rw [hsq]
  rw [← hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end MetricLaplacian

/-! ### 3. Shortest-Path Metric Space of a Connected Graph and Bridge Lemmas -/

section GraphMetricBridge

variable {V : Type*}

/-- The shortest-path `MetricSpace` on the vertex set of a connected simple graph `G`. -/
@[instance_reducible]
noncomputable def graphMetricSpace {G : SimpleGraph V} (hG : G.Connected) : MetricSpace V :=
  { dist := fun u v ↦ (G.dist u v : ℝ)
    dist_self := fun u ↦ by simp
    dist_comm := fun u v ↦ by rw [G.dist_comm]
    dist_triangle := fun u v w ↦ by exact_mod_cast hG.dist_triangle
    eq_of_dist_eq_zero := fun {x y} h ↦ (hG.dist_eq_zero_iff).mp (by exact_mod_cast h) }

theorem graphMetricSpace_dist {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    @dist V (graphMetricSpace hG).toDist u v = (G.dist u v : ℝ) := by
  rfl

theorem metricTransmission_graphMetricSpace [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (u : V) :
    @metricTransmission V _ (graphMetricSpace hG) u = (G.transmission u : ℝ) := by
  let _ : MetricSpace V := graphMetricSpace hG
  rw [metricTransmission_def, SimpleGraph.transmission_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ graphMetricSpace_dist hG u v

theorem metricNormDistLapMatrix_graphMetricSpace [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    @metricNormDistLapMatrix V _ _ (graphMetricSpace hG) = G.normDistLapMatrix := by
  let _ : MetricSpace V := graphMetricSpace hG
  ext u v
  rw [metricNormDistLapMatrix_apply u v]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    exact (G.normDistLapMatrix_apply_self_of_transmission_pos (hG.transmission_pos u)).symm
  · simp only [huv, ↓reduceIte]
    rw [G.normDistLapMatrix_apply_of_ne huv, graphMetricSpace_dist,
      metricTransmission_graphMetricSpace, metricTransmission_graphMetricSpace]

theorem metricSpectralGap_graphMetricSpace [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    @metricSpectralGap V _ (graphMetricSpace hG) _ =
      G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
  classical
  let _ : MetricSpace V := graphMetricSpace hG
  rw [metricSpectralGap_def, metricNormDistLapEigenvalue_def, SimpleGraph.normDistLapEigenvalue_def]
  exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
    (metricNormDistLapMatrix_graphMetricSpace hG) _ _) ⟨1, Fintype.one_lt_card⟩

end GraphMetricBridge

/-! ### 4. Abelian Circulant Matrix and Conjecture 1.3 -/

section AbelianAndConjecture

/-- The `Γ`-circulant matrix `(M_f)_{u, v} = f(u - v)` on an additive abelian group `Γ`
(Lemma 2.4, `latex.tex:209`). -/
def abelianCirculantMatrix {Γ : Type*} [AddCommGroup Γ] (f : Γ → ℂ) : Matrix Γ Γ ℂ :=
  Matrix.of fun u v ↦ f (u - v)

theorem abelianCirculantMatrix_def {Γ : Type*} [AddCommGroup Γ] (f : Γ → ℂ) :
    abelianCirculantMatrix f = Matrix.of fun u v ↦ f (u - v) := by rfl

@[simp] theorem abelianCirculantMatrix_apply {Γ : Type*} [AddCommGroup Γ] (f : Γ → ℂ) (u v : Γ) :
    abelianCirculantMatrix f u v = f (u - v) := by rfl

/-- Conjecture 1.3 (`\label{2/3 conjecture}`, `latex.tex:141-146`): for every finite connected graph
`G` on at least `2` vertices, the spectral gap `∂_2` of its normalized distance Laplacian is at
least `2 / 3`. -/
def TwoThirdsConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V),
    G.Connected → (2 / 3 : ℝ) ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩

theorem twoThirdsConjecture_def :
    TwoThirdsConjecture =
      (∀ (V : Type) [Fintype V] [Nontrivial V] (G : SimpleGraph V),
        G.Connected → (2 / 3 : ℝ) ≤ G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩) := by rfl

end AbelianAndConjecture

end Papers.arxiv_2503_10895
