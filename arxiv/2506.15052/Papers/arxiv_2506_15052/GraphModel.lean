module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "MIMO Systems
   Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
   Circuit Complexity", arXiv:2506.15052 (v2), https://arxiv.org/abs/2506.15052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15052.SystemModel
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic

/-!
# Graph-Theoretical Modeling of MiLAC and Stem-Connected Architectures

This module formalizes the graph-theoretical modeling of Microwave Linear Analog Computers (MiLACs),
center graphs, circuit complexity bounds, pointwise target realizability, and capacity-achieving
MiLAC predicates from `arXiv:2506.15052v2`.

## Main declarations

- Admittance matrices from circuit components: `admittanceOfComponents`,
  `admittanceOfComponents_apply`, `admittanceOfComponents_apply_self`,
  `admittanceOfComponents_apply_of_ne`, `admittanceOfComponents_isSymm`,
  `admittanceOfComponents_eq_zero_of_ne`, `componentSusceptanceOfMatrix`,
  `componentSusceptanceOfMatrix_apply`,
  `admittanceOfComponents_componentSusceptanceOfMatrix`,
  `isLosslessReciprocalSusceptance_iff_exists_admittanceOfComponents`.
- Graph-constrained susceptance subspaces and circuit complexity: `graphSusceptanceSubmodule`,
  `mem_graphSusceptanceSubmodule_iff`, `graphSusceptanceSubmodule_mono`,
  `graphSusceptanceSubmodule_top`, `mem_graphSusceptanceSubmodule_bot_iff`,
  `IsLosslessReciprocalSusceptance`, `isLosslessReciprocalSusceptance_iff`,
  `IsLosslessReciprocalSusceptance.mono`, `isLosslessReciprocalSusceptance_top_iff`,
  `circuitComplexity`, `circuitComplexity_eq`, `two_mul_circuitComplexity_top`,
  `circuitComplexity_top`, `circuitComplexity_txFully`, `circuitComplexity_rxFully`.
- Center graphs and stem-connected complexity formulas: `IsCenterGraphWith`,
  `isCenterGraphWith_iff`, `IsCenterGraph`, `isCenterGraph_iff`,
  `centerGraph`, `centerGraph_adj`, `instDecidableRelAdjCenterGraph`,
  `isCenterGraphWith_centerGraph`, `isCenterGraph_centerGraph`,
  `eq_centerGraph_of_isCenterGraphWith`, `two_mul_edgeFinset_card_of_isCenterGraphWith`,
  `two_mul_edgeFinset_card_of_isCenterGraph`, `edgeFinset_card_of_isCenterGraph`,
  `two_mul_circuitComplexity_of_isCenterGraph`, `circuitComplexity_of_isCenterGraph`,
  `circuitComplexity_txStem`, `circuitComplexity_rxStem`, `circuitComplexity_txStem_le_fully`,
  `circuitComplexity_txStem_lt_fully`, `circuitComplexity_rxStem_le_fully`,
  `circuitComplexity_rxStem_lt_fully`.
- Stem-connected transmitter and receiver graphs and block susceptance subspaces:
  `IsTxStemGraph`, `IsRxStemGraph`, `isCenterGraph_of_isTxStemGraph`,
  `isCenterGraph_of_isRxStemGraph`, `isTxStemGraph_iff_exists_centerGraphWith`,
  `isRxStemGraph_iff_exists_centerGraphWith`, `circuitComplexity_of_isTxStemGraph`,
  `circuitComplexity_of_isRxStemGraph`, `canonicalTxStemGraph`, `canonicalRxStemGraph`,
  `instDecidableRelAdjCanonicalTxStemGraph`, `instDecidableRelAdjCanonicalRxStemGraph`,
  `isTxStemGraph_canonicalTxStemGraph`, `isRxStemGraph_canonicalRxStemGraph`,
  `B22SusceptanceSubmodule`, `mem_B22SusceptanceSubmodule_iff`,
  `B11SusceptanceSubmodule`, `mem_B11SusceptanceSubmodule_iff`,
  `fromBlocks_mem_graphSusceptanceSubmodule_canonicalTxStemGraph_iff`,
  `fromBlocks_mem_graphSusceptanceSubmodule_canonicalRxStemGraph_iff`,
  `fromBlocks_isLosslessReciprocalSusceptance_canonicalTxStemGraph_iff`,
  `fromBlocks_isLosslessReciprocalSusceptance_canonicalRxStemGraph_iff`,
  `reindex_fromBlocks_mem_B22SusceptanceSubmodule`,
  `reindex_fromBlocks_mem_B11SusceptanceSubmodule`.
- Scattering matrices, block extraction bridges, and pointwise/universal capacity predicates:
  `scatteringOfSusceptance`, `scatteringOfSusceptance_eq`,
  `scatteringOfSusceptance_isSymm`, `scatteringOfSusceptance_conjTranspose_mul_self`,
  `scatteringOfSusceptance_submatrix_inr_inl_eq_of_tx`,
  `milacPrecodingMatrix_eq_half_of_scattering_eq`,
  `scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx`,
  `milacCombiningMatrix_eq_half_of_scattering_eq`,
  `RealizesTxPrecoding`, `RealizesRxCombining`, `RealizesTxPrecoding.mono`,
  `RealizesTxPrecoding.to_top`, `RealizesRxCombining.mono`, `RealizesRxCombining.to_top`,
  `IsTxCapacityAchieving`, `IsRxCapacityAchieving`, `isTxCapacityAchieving_iff`,
  `isRxCapacityAchieving_iff`, `scatteringOfSusceptance_tx_eq_iff`,
  `scatteringOfSusceptance_rx_eq_iff`, `realizesTxPrecoding_of_isCenterGraphWith`,
  `realizesRxCombining_of_isCenterGraphWith`.

## Source correspondence

- `\label{eq:Yik}`: `admittanceOfComponents`, `admittanceOfComponents_isSymm`,
  `admittanceOfComponents_eq_zero_of_ne`, `componentSusceptanceOfMatrix`,
  `admittanceOfComponents_componentSusceptanceOfMatrix`,
  `isLosslessReciprocalSusceptance_iff_exists_admittanceOfComponents`.
- `\label{eq:B-set}`, `\label{eq:fully-tx-complexity}`:
  `graphSusceptanceSubmodule`, `IsLosslessReciprocalSusceptance`, `circuitComplexity`,
  `graphSusceptanceSubmodule_top`, `circuitComplexity_top`, `circuitComplexity_txFully`.
- `\label{eq:tx-cond1}`, `\label{eq:rx-cond1}`: `RealizesTxPrecoding`, `RealizesRxCombining`,
  `IsTxCapacityAchieving`, `IsRxCapacityAchieving`,
  `milacPrecodingMatrix_eq_half_of_scattering_eq`,
  `milacCombiningMatrix_eq_half_of_scattering_eq`.
- Center graph definition, `\label{eq:stem-tx-complexity}`:
  `IsCenterGraphWith`, `IsCenterGraph`, `centerGraph`, `IsTxStemGraph`, `IsRxStemGraph`,
  `isTxStemGraph_iff_exists_centerGraphWith`, `isRxStemGraph_iff_exists_centerGraphWith`,
  `canonicalTxStemGraph`, `canonicalRxStemGraph`, `circuitComplexity_of_isCenterGraph`,
  `circuitComplexity_txStem`, `circuitComplexity_rxStem`, `circuitComplexity_txStem_le_fully`,
  `circuitComplexity_txStem_lt_fully`.
- `\label{eq:B-set-22}`, `\label{eq:B-set-11}`: `B22SusceptanceSubmodule`,
  `B11SusceptanceSubmodule`, `fromBlocks_mem_graphSusceptanceSubmodule_canonicalTxStemGraph_iff`,
  `fromBlocks_mem_graphSusceptanceSubmodule_canonicalRxStemGraph_iff`.

## Source notes

- In `\label{eq:rx-cond1}` (Section IV-A of `arXiv:2506.15052v2`, `main.tex:364–376`), the
  selector matrix multiplying `Θ_G` is printed with upper zero block `0_{N_T × N_S}`;
  `RealizesRxCombining`, `IsRxCapacityAchieving`,
  `scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx`,
  `milacCombiningMatrix_eq_half_of_scattering_eq`, and `scatteringOfSusceptance_rx_eq_iff`
  use the conformable `(N_R × N_S)` zero block
  `Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1`. See
  `Papers/arxiv_2506_15052/README.md` (`## Formalization Notes`, Item 3).
- On the generic imaginary-part non-degeneracy hypothesis omitted in the statements of
  Propositions 1 and 2 relative to
  `IsTxCapacityAchieving` and `IsRxCapacityAchieving`, see
  `Papers/arxiv_2506_15052/README.md` (`## Formalization Notes`, Items 1–2).
-/

public section

namespace Papers.arxiv_2506_15052

open scoped Matrix

/-! ### Admittance Matrix from Circuit Components -/

section AdmittanceComponents

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- Admittance matrix induced by shunt admittances `Y_comp n n` to ground and series admittances
`Y_comp m n` (`m ≠ n`) interconnecting ports `m` and `n`. -/
def admittanceOfComponents (Y_comp : V → V → R) : Matrix V V R :=
  Matrix.of fun m n ↦ if m = n then ∑ k, Y_comp k n else -Y_comp m n

/-- Entrywise formula for `admittanceOfComponents`. -/
theorem admittanceOfComponents_apply (Y_comp : V → V → R) (m n : V) :
    admittanceOfComponents Y_comp m n = if m = n then ∑ k, Y_comp k n else -Y_comp m n := by
  rfl

/-- Diagonal entries of `admittanceOfComponents` equal the column sum of incident admittances. -/
@[simp]
theorem admittanceOfComponents_apply_self (Y_comp : V → V → R) (n : V) :
    admittanceOfComponents Y_comp n n = ∑ k, Y_comp k n := by
  simp [admittanceOfComponents]

/-- Off-diagonal entries of `admittanceOfComponents` equal the negated branch admittance. -/
@[simp]
theorem admittanceOfComponents_apply_of_ne (Y_comp : V → V → R) {m n : V} (h : m ≠ n) :
    admittanceOfComponents Y_comp m n = -Y_comp m n := by
  simp [admittanceOfComponents, h]

/-- If the pairwise component admittances are symmetric (`Y_comp m n = Y_comp n m`), then the
resulting multiport admittance matrix is symmetric. -/
theorem admittanceOfComponents_isSymm (Y_comp : V → V → R)
    (hsymm : ∀ m n, Y_comp m n = Y_comp n m) :
    (admittanceOfComponents Y_comp).IsSymm := by
  refine Matrix.IsSymm.ext fun m n ↦ ?_
  by_cases h : m = n
  · subst h; rfl
  · simp [h, Ne.symm h, hsymm n m]

/-- An open circuit between distinct ports (`Y_comp m n = 0` for `m ≠ n`) forces the `(m, n)`
entry of the admittance matrix to vanish. -/
theorem admittanceOfComponents_eq_zero_of_ne (Y_comp : V → V → R) {m n : V}
    (hne : m ≠ n) (h0 : Y_comp m n = 0) :
    admittanceOfComponents Y_comp m n = 0 := by
  simp [admittanceOfComponents_apply_of_ne Y_comp hne, h0]

/-- Canonical shunt and series branch susceptances recovering a multiport matrix `B` under
`admittanceOfComponents`: series branches `B_comp m n = -B m n` (`m ≠ n`) and shunt susceptances
to ground `B_comp n n = ∑ k, B k n`. -/
def componentSusceptanceOfMatrix (B : Matrix V V R) (m n : V) : R :=
  if m = n then ∑ k, B k n else -B m n

/-- Entrywise formula for `componentSusceptanceOfMatrix`. -/
theorem componentSusceptanceOfMatrix_apply (B : Matrix V V R) (m n : V) :
    componentSusceptanceOfMatrix B m n = if m = n then ∑ k, B k n else -B m n := by
  rfl

/-- Applying `admittanceOfComponents` to `componentSusceptanceOfMatrix B` recovers `B`. -/
@[simp]
theorem admittanceOfComponents_componentSusceptanceOfMatrix (B : Matrix V V R) :
    admittanceOfComponents (componentSusceptanceOfMatrix B) = B := by
  ext m n
  by_cases hmn : m = n
  · subst hmn
    simp only [admittanceOfComponents_apply_self, componentSusceptanceOfMatrix]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    simp only [ite_true]
    have herase : ∑ k ∈ Finset.univ.erase m, (if k = m then ∑ l, B l m else -B k m) =
        ∑ k ∈ Finset.univ.erase m, -B k m := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    rw [herase, Finset.sum_neg_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    abel_nf
  · simp [componentSusceptanceOfMatrix, hmn]

end AdmittanceComponents

/-! ### Graph-Constrained Susceptance Subspace and Circuit Complexity -/

section GraphSusceptance

/-- Real submodule of susceptance matrices compatible with a simple undirected graph `G`:
off-diagonal entries `(u, v)` vanish whenever `u` and `v` are not adjacent in `G`. -/
def graphSusceptanceSubmodule {V : Type*} (G : SimpleGraph V) :
    Submodule ℝ (Matrix V V ℝ) where
  carrier := {B : Matrix V V ℝ | ∀ u v, u ≠ v → ¬ G.Adj u v → B u v = 0}
  zero_mem' u v _ _ := rfl
  add_mem' {A B} hA hB u v huv hadj := by simp [hA u v huv hadj, hB u v huv hadj]
  smul_mem' c {A} hA u v huv hadj := by simp [hA u v huv hadj]

/-- Membership characterization for `graphSusceptanceSubmodule`. -/
@[simp]
theorem mem_graphSusceptanceSubmodule_iff {V : Type*} (G : SimpleGraph V)
    (B : Matrix V V ℝ) :
    B ∈ graphSusceptanceSubmodule G ↔ ∀ u v, u ≠ v → ¬ G.Adj u v → B u v = 0 := by
  rfl

/-- Adding edges to a graph enlarges the constrained susceptance subspace. -/
theorem graphSusceptanceSubmodule_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) :
    graphSusceptanceSubmodule G ≤ graphSusceptanceSubmodule H := by
  exact fun _ hB u v huv hadj ↦ hB u v huv (fun h ↦ hadj (hGH h))

/-- For the complete graph, every real matrix lies in the graph-constrained susceptance subspace. -/
@[simp]
theorem graphSusceptanceSubmodule_top {V : Type*} :
    graphSusceptanceSubmodule (⊤ : SimpleGraph V) = ⊤ := by
  ext B
  simp only [mem_graphSusceptanceSubmodule_iff, SimpleGraph.top_adj, not_not, Submodule.mem_top,
    iff_true]
  intro u v huv hne
  exact absurd hne huv

/-- For the edgeless graph, a matrix lies in the constrained susceptance subspace if and only if
it is diagonal. -/
theorem mem_graphSusceptanceSubmodule_bot_iff {V : Type*} (B : Matrix V V ℝ) :
    B ∈ graphSusceptanceSubmodule (⊥ : SimpleGraph V) ↔ B.IsDiag := by
  exact ⟨fun h _ _ hij ↦ h _ _ hij id, fun h _ _ hij _ ↦ h hij⟩

/-- Predicate characterizing valid real susceptance matrices `B` of a lossless, reciprocal multiport
network with interconnection topology `G`: `B` is symmetric and vanishes on non-edges. -/
@[expose]
def IsLosslessReciprocalSusceptance {V : Type*} (G : SimpleGraph V)
    (B : Matrix V V ℝ) : Prop :=
  B.IsSymm ∧ B ∈ graphSusceptanceSubmodule G

/-- Unfolding characterization for `IsLosslessReciprocalSusceptance`. -/
@[simp]
theorem isLosslessReciprocalSusceptance_iff {V : Type*} (G : SimpleGraph V)
    (B : Matrix V V ℝ) :
    IsLosslessReciprocalSusceptance G B ↔ B.IsSymm ∧ B ∈ graphSusceptanceSubmodule G := by
  rfl

/-- Subgraph monotonicity for lossless reciprocal susceptance matrices. -/
theorem IsLosslessReciprocalSusceptance.mono {V : Type*} {G H : SimpleGraph V}
    {B : Matrix V V ℝ} (hGH : G ≤ H) (hB : IsLosslessReciprocalSusceptance G B) :
    IsLosslessReciprocalSusceptance H B :=
  ⟨hB.1, graphSusceptanceSubmodule_mono hGH hB.2⟩

/-- For the complete graph, a real matrix is a valid lossless reciprocal susceptance matrix if and
only if it is symmetric. -/
theorem isLosslessReciprocalSusceptance_top_iff {V : Type*} (B : Matrix V V ℝ) :
    IsLosslessReciprocalSusceptance (⊤ : SimpleGraph V) B ↔ B.IsSymm := by
  simp

/-- **Component synthesis equivalence**: a real matrix `B : Matrix V V ℝ` is a lossless reciprocal
susceptance matrix compatible with `G` if and only if `B = admittanceOfComponents B_comp` for
symmetric shunt/series susceptances `B_comp` vanishing between non-adjacent distinct ports. -/
theorem isLosslessReciprocalSusceptance_iff_exists_admittanceOfComponents
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Matrix V V ℝ) :
    IsLosslessReciprocalSusceptance G B ↔
      ∃ B_comp : V → V → ℝ,
        (∀ m n, B_comp m n = B_comp n m) ∧
        (∀ m n, m ≠ n → ¬ G.Adj m n → B_comp m n = 0) ∧
        B = admittanceOfComponents B_comp := by
  constructor
  · rintro ⟨hsymm, hsub⟩
    refine ⟨componentSusceptanceOfMatrix B, ?_, ?_,
      (admittanceOfComponents_componentSusceptanceOfMatrix B).symm⟩
    · intro m n
      by_cases hmn : m = n
      · subst hmn; rfl
      · simp [componentSusceptanceOfMatrix, hmn, Ne.symm hmn, hsymm.apply m n]
    · intro m n hmn hadj
      simp [componentSusceptanceOfMatrix, hmn, hsub m n hmn hadj]
  · rintro ⟨B_comp, hsymm, hoff, rfl⟩
    refine ⟨admittanceOfComponents_isSymm B_comp hsymm, fun u v huv hadj ↦ ?_⟩
    exact admittanceOfComponents_eq_zero_of_ne B_comp huv (hoff u v huv hadj)

/-- Circuit complexity of a finite simple graph `G`, defined as the total number of tunable
admittance components: one shunt component per port (`Fintype.card V`) plus one series component
per graph edge (`G.edgeFinset.card`). -/
def circuitComplexity {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card V + G.edgeFinset.card

/-- Definitional equation for `circuitComplexity`. -/
theorem circuitComplexity_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    circuitComplexity G = Fintype.card V + G.edgeFinset.card := by
  rfl

/-- Twice the circuit complexity of the complete graph on `N_V` vertices equals
`N_V * (N_V + 1)`. -/
theorem two_mul_circuitComplexity_top (N_V : ℕ) :
    2 * circuitComplexity (⊤ : SimpleGraph (Fin N_V)) = N_V * (N_V + 1) := by
  rw [circuitComplexity_eq, Fintype.card_fin, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Nat.choose_two_right, Nat.mul_add,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self N_V).two_dvd]
  cases N_V with
  | zero => simp
  | succ k =>
    have hk : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    rw [hk]
    ring

/-- Circuit complexity of a fully-connected network on `N_V` ports: `N_V * (N_V + 1) / 2`. -/
theorem circuitComplexity_top (N_V : ℕ) :
    circuitComplexity (⊤ : SimpleGraph (Fin N_V)) = N_V * (N_V + 1) / 2 := by
  rw [← two_mul_circuitComplexity_top N_V, Nat.mul_div_right _ (by decide)]

/-- Circuit complexity of a fully-connected transmitter-side network with `N_S` input ports and
`N_T` output ports. -/
theorem circuitComplexity_txFully (N_S N_T : ℕ) :
    circuitComplexity (⊤ : SimpleGraph (Fin (N_S + N_T))) =
      (N_S + N_T) * (N_S + N_T + 1) / 2 :=
  circuitComplexity_top (N_S + N_T)

/-- Circuit complexity of a fully-connected receiver-side network with `N_R` input ports and
`N_S` output ports. -/
theorem circuitComplexity_rxFully (N_R N_S : ℕ) :
    circuitComplexity (⊤ : SimpleGraph (Fin (N_R + N_S))) =
      (N_R + N_S) * (N_R + N_S + 1) / 2 :=
  circuitComplexity_top (N_R + N_S)

end GraphSusceptance

/-! ### Center Graphs and Stem-Connected Circuit Complexity -/

section CenterGraphs

/-- Predicate asserting that `S` is a central vertex set witnessing that `G` is a center graph:
every vertex in `S` is adjacent to all other vertices, and no two vertices outside `S` are
adjacent. -/
def IsCenterGraphWith {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ u ∈ S, ∀ v, u ≠ v → G.Adj u v) ∧ (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v)

/-- Unfolding characterization for `IsCenterGraphWith`. -/
theorem isCenterGraphWith_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    IsCenterGraphWith G S ↔
      (∀ u ∈ S, ∀ v, u ≠ v → G.Adj u v) ∧ (∀ u ∉ S, ∀ v ∉ S, ¬ G.Adj u v) := by
  rfl

/-- Predicate asserting that `G` is a center graph with center size `Q`. -/
def IsCenterGraph {V : Type*} (G : SimpleGraph V) (Q : ℕ) : Prop :=
  ∃ S : Finset V, S.card = Q ∧ IsCenterGraphWith G S

/-- Unfolding characterization for `IsCenterGraph`. -/
theorem isCenterGraph_iff {V : Type*} (G : SimpleGraph V) (Q : ℕ) :
    IsCenterGraph G Q ↔ ∃ S : Finset V, S.card = Q ∧ IsCenterGraphWith G S := by
  rfl

/-- Canonical center graph associated with a finite set `S` of central vertices: two distinct
vertices are adjacent if and only if at least one belongs to `S`. -/
def centerGraph {V : Type*} (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `centerGraph`. -/
@[simp]
theorem centerGraph_adj {V : Type*} (S : Finset V) (u v : V) :
    (centerGraph S).Adj u v ↔ u ≠ v ∧ (u ∈ S ∨ v ∈ S) := by
  rfl

/-- Decidable adjacency instance for `centerGraph` when vertex equality is decidable. -/
instance instDecidableRelAdjCenterGraph {V : Type*} [DecidableEq V] (S : Finset V) :
    DecidableRel (centerGraph S).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable (u ≠ v ∧ (u ∈ S ∨ v ∈ S))

/-- The graph `centerGraph S` is a center graph witnessed by `S`. -/
theorem isCenterGraphWith_centerGraph {V : Type*} (S : Finset V) :
    IsCenterGraphWith (centerGraph S) S := by
  exact ⟨fun _ hu _ huv ↦ ⟨huv, Or.inl hu⟩, fun _ hu _ hv h ↦ h.2.elim hu hv⟩

/-- The graph `centerGraph S` is a center graph of center size `S.card`. -/
theorem isCenterGraph_centerGraph {V : Type*} (S : Finset V) :
    IsCenterGraph (centerGraph S) S.card := by
  exact ⟨S, rfl, isCenterGraphWith_centerGraph S⟩

/-- Any simple graph witnessed to be a center graph by `S` equals `centerGraph S`. -/
theorem eq_centerGraph_of_isCenterGraphWith {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (h : IsCenterGraphWith G S) :
    G = centerGraph S := by
  ext u v
  rw [centerGraph_adj]
  refine ⟨fun huv ↦ ⟨huv.ne, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    exact h.2 u hnot.1 v hnot.2 huv
  · rcases hor with hu | hv
    · exact h.1 u hu v hne
    · exact (h.1 v hv u hne.symm).symm

/-- Twice the number of edges of a center graph on a finite vertex type `V` witnessed by `S`
equals `S.card * (2 * Fintype.card V - S.card - 1)`. -/
theorem two_mul_edgeFinset_card_of_isCenterGraphWith {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hG : IsCenterGraphWith G S) :
    2 * G.edgeFinset.card = S.card * (2 * Fintype.card V - S.card - 1) := by
  classical
  have hdeg_in : ∀ v ∈ S, G.degree v = Fintype.card V - 1 := fun v hv ↦
    (G.degree_eq_card_sub_one v).mpr (hG.1 v hv)
  have hdeg_out : ∀ v ∉ S, G.degree v = S.card := by
    intro v hv
    have hnbr : G.neighborFinset v = S := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨fun hvw ↦ ?_, fun hw ↦ (hG.1 w hw v (fun h ↦ hv (h ▸ hw))).symm⟩
      by_contra hw
      exact hG.2 v hv w hw hvw
    rw [← G.card_neighborFinset_eq_degree, hnbr]
  have hsum_deg : ∑ v, G.degree v =
      ∑ v ∈ S, G.degree v + ∑ v ∈ Sᶜ, G.degree v :=
    (Finset.sum_add_sum_compl S (fun v ↦ G.degree v)).symm
  rw [← G.sum_degrees_eq_twice_card_edges, hsum_deg]
  have hs1 : ∑ v ∈ S, G.degree v = S.card * (Fintype.card V - 1) := by
    rw [Finset.sum_congr rfl hdeg_in, Finset.sum_const, smul_eq_mul]
  have hs2 : ∑ v ∈ Sᶜ, G.degree v = (Fintype.card V - S.card) * S.card := by
    have hcompl : ∀ v ∈ Sᶜ, G.degree v = S.card := fun v hv ↦
      hdeg_out v (Finset.mem_compl.mp hv)
    rw [Finset.sum_congr rfl hcompl, Finset.sum_const, smul_eq_mul, Finset.card_compl]
  rw [hs1, hs2]
  by_cases h0 : S.card = 0
  · simp [h0]
  · have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have h1 : S.card ≤ 2 * Fintype.card V := by omega
    have h2 : 1 ≤ 2 * Fintype.card V - S.card := by omega
    have h3 : 1 ≤ Fintype.card V := by omega
    zify [hle, h1, h2, h3]
    ring

/-- Twice the number of edges of a center graph on `N_V` vertices with center size `Q ≤ N_V`
equals `Q * (2 * N_V - Q - 1)`. -/
theorem two_mul_edgeFinset_card_of_isCenterGraph {N_V Q : ℕ}
    (G : SimpleGraph (Fin N_V)) [DecidableRel G.Adj]
    (hG : IsCenterGraph G Q) (hQ : Q ≤ N_V) :
    2 * G.edgeFinset.card = Q * (2 * N_V - Q - 1) := by
  obtain ⟨S, rfl, hS⟩ := hG
  simpa [Fintype.card_fin] using two_mul_edgeFinset_card_of_isCenterGraphWith G hS

/-- Number of edges of a center graph on `N_V` vertices with center size `Q ≤ N_V`:
`Q * (Q - 1) / 2` edges among central vertices plus `Q * (N_V - Q)` edges between central
and non-central vertices. -/
theorem edgeFinset_card_of_isCenterGraph {N_V Q : ℕ}
    (G : SimpleGraph (Fin N_V)) [DecidableRel G.Adj]
    (hG : IsCenterGraph G Q) (hQ : Q ≤ N_V) :
    G.edgeFinset.card = Q * (Q - 1) / 2 + Q * (N_V - Q) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_edgeFinset_card_of_isCenterGraph G hG hQ, Nat.mul_add,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self Q).two_dvd]
  by_cases h0 : Q = 0
  · simp [h0]
  · have h1 : 1 ≤ Q := Nat.pos_of_ne_zero h0
    have h2 : Q ≤ 2 * N_V := by omega
    have h3 : 1 ≤ 2 * N_V - Q := by omega
    zify [hQ, h1, h2, h3]
    ring

/-- Twice the circuit complexity of a center graph on `N_V` vertices with center size `Q ≤ N_V`
equals `(Q + 1) * (2 * N_V - Q)`. -/
theorem two_mul_circuitComplexity_of_isCenterGraph {N_V Q : ℕ}
    (G : SimpleGraph (Fin N_V)) [DecidableRel G.Adj]
    (hG : IsCenterGraph G Q) (hQ : Q ≤ N_V) :
    2 * circuitComplexity G = (Q + 1) * (2 * N_V - Q) := by
  rw [circuitComplexity_eq, Fintype.card_fin, Nat.mul_add,
    two_mul_edgeFinset_card_of_isCenterGraph G hG hQ]
  by_cases h0 : Q = 0
  · simp [h0]
  · have h1 : Q ≤ 2 * N_V := by omega
    have h2 : 1 ≤ 2 * N_V - Q := by omega
    zify [h1, h2]
    ring

/-- Circuit complexity of a center graph on `N_V` vertices with center size `Q ≤ N_V`:
`(Q + 1) * (2 * N_V - Q) / 2`. -/
theorem circuitComplexity_of_isCenterGraph {N_V Q : ℕ}
    (G : SimpleGraph (Fin N_V)) [DecidableRel G.Adj]
    (hG : IsCenterGraph G Q) (hQ : Q ≤ N_V) :
    circuitComplexity G = (Q + 1) * (2 * N_V - Q) / 2 := by
  rw [← two_mul_circuitComplexity_of_isCenterGraph G hG hQ, Nat.mul_div_right _ (by decide)]

/-- Circuit complexity of a stem-connected transmitter-side graph on `N_S + N_T` ports with
center size `Q = 2 * N_S - 1` (`1 ≤ N_S ≤ N_T`): `N_S * (2 * N_T + 1)`. -/
theorem circuitComplexity_txStem {N_S N_T : ℕ}
    (G : SimpleGraph (Fin (N_S + N_T))) [DecidableRel G.Adj]
    (hG : IsCenterGraph G (2 * N_S - 1)) (hS : 1 ≤ N_S) (hST : N_S ≤ N_T) :
    circuitComplexity G = N_S * (2 * N_T + 1) := by
  have hQ : 2 * N_S - 1 ≤ N_S + N_T := by omega
  rw [circuitComplexity_of_isCenterGraph G hG hQ]
  have h1 : 2 * N_S - 1 + 1 = 2 * N_S := by omega
  have h2 : 2 * (N_S + N_T) - (2 * N_S - 1) = 2 * N_T + 1 := by omega
  rw [h1, h2, show 2 * N_S * (2 * N_T + 1) = 2 * (N_S * (2 * N_T + 1)) by ring,
    Nat.mul_div_right _ (by decide)]

/-- Circuit complexity of a stem-connected receiver-side graph on `N_R + N_S` ports with
center size `Q = 2 * N_S - 1` (`1 ≤ N_S ≤ N_R`): `N_S * (2 * N_R + 1)`. -/
theorem circuitComplexity_rxStem {N_R N_S : ℕ}
    (G : SimpleGraph (Fin (N_R + N_S))) [DecidableRel G.Adj]
    (hG : IsCenterGraph G (2 * N_S - 1)) (hS : 1 ≤ N_S) (hSR : N_S ≤ N_R) :
    circuitComplexity G = N_S * (2 * N_R + 1) := by
  have hQ : 2 * N_S - 1 ≤ N_R + N_S := by omega
  rw [circuitComplexity_of_isCenterGraph G hG hQ]
  have h1 : 2 * N_S - 1 + 1 = 2 * N_S := by omega
  have h2 : 2 * (N_R + N_S) - (2 * N_S - 1) = 2 * N_R + 1 := by omega
  rw [h1, h2, show 2 * N_S * (2 * N_R + 1) = 2 * (N_S * (2 * N_R + 1)) by ring,
    Nat.mul_div_right _ (by decide)]

private lemma fully_complexity_eq_stem_add {a b : ℕ} (hab : a ≤ b) :
    (a + b) * (a + b + 1) / 2 = a * (2 * b + 1) + (b - a) * (b - a + 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left a k]
  have hL : 2 * ((a + (a + k)) * (a + (a + k) + 1) / 2) =
      (a + (a + k)) * (a + (a + k) + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (a + (a + k))).two_dvd
  have hR : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_add 2, hL, hR]
  ring

/-- The circuit complexity of a stem-connected transmitter-side architecture never exceeds that of
a fully-connected transmitter-side architecture whenever `N_S ≤ N_T`. -/
theorem circuitComplexity_txStem_le_fully {N_S N_T : ℕ} (hST : N_S ≤ N_T) :
    N_S * (2 * N_T + 1) ≤ (N_S + N_T) * (N_S + N_T + 1) / 2 := by
  rw [fully_complexity_eq_stem_add hST]
  exact Nat.le_add_right _ _

/-- The circuit complexity of a stem-connected transmitter-side architecture is strictly smaller
than that of a fully-connected transmitter-side architecture whenever `N_S < N_T`. -/
theorem circuitComplexity_txStem_lt_fully {N_S N_T : ℕ} (hST : N_S < N_T) :
    N_S * (2 * N_T + 1) < (N_S + N_T) * (N_S + N_T + 1) / 2 := by
  rw [fully_complexity_eq_stem_add hST.le]
  have hdiff : 1 ≤ N_T - N_S := by omega
  have hpos : 0 < (N_T - N_S) * (N_T - N_S + 1) / 2 :=
    Nat.div_pos (by nlinarith) (by decide)
  omega

/-- The circuit complexity of a stem-connected receiver-side architecture never exceeds that of
a fully-connected receiver-side architecture whenever `N_S ≤ N_R`. -/
theorem circuitComplexity_rxStem_le_fully {N_R N_S : ℕ} (hSR : N_S ≤ N_R) :
    N_S * (2 * N_R + 1) ≤ (N_R + N_S) * (N_R + N_S + 1) / 2 := by
  rw [Nat.add_comm N_R N_S, fully_complexity_eq_stem_add hSR]
  exact Nat.le_add_right _ _

/-- The circuit complexity of a stem-connected receiver-side architecture is strictly smaller
than that of a fully-connected receiver-side architecture whenever `N_S < N_R`. -/
theorem circuitComplexity_rxStem_lt_fully {N_R N_S : ℕ} (hSR : N_S < N_R) :
    N_S * (2 * N_R + 1) < (N_R + N_S) * (N_R + N_S + 1) / 2 := by
  rw [Nat.add_comm N_R N_S, fully_complexity_eq_stem_add hSR.le]
  have hdiff : 1 ≤ N_R - N_S := by omega
  have hpos : 0 < (N_R - N_S) * (N_R - N_S + 1) / 2 :=
    Nat.div_pos (by nlinarith) (by decide)
  omega

end CenterGraphs

/-! ### Stem-Connected Transmitter and Receiver Graphs and Block Susceptance Subspaces -/

section StemGraphs

/-- Predicate asserting that `G` on `Fin N_S ⊕ Fin N_T` is a stem-connected transmitter-side
graph: `G` is a center graph whose central vertices consist of all `N_S` input ports together
with `N_S - 1` output ports. -/
@[expose]
def IsTxStemGraph {N_S N_T : ℕ} (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) : Prop :=
  ∃ S_out : Finset (Fin N_T),
    S_out.card = N_S - 1 ∧
      IsCenterGraphWith G (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr)

/-- Predicate asserting that `G` on `Fin N_R ⊕ Fin N_S` is a stem-connected receiver-side
graph: `G` is a center graph whose central vertices consist of `N_S - 1` input ports together
with all `N_S` output ports. -/
@[expose]
def IsRxStemGraph {N_R N_S : ℕ} (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) : Prop :=
  ∃ S_in : Finset (Fin N_R),
    S_in.card = N_S - 1 ∧
      IsCenterGraphWith G (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr)

/-- Any stem-connected transmitter-side graph with `1 ≤ N_S` is a center graph of size
`2 * N_S - 1`. -/
theorem isCenterGraph_of_isTxStemGraph {N_S N_T : ℕ}
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)} (hS : 1 ≤ N_S) (hG : IsTxStemGraph G) :
    IsCenterGraph G (2 * N_S - 1) := by
  obtain ⟨S_out, hcard, hwith⟩ := hG
  refine ⟨Finset.univ.image Sum.inl ∪ S_out.image Sum.inr, ?_, hwith⟩
  have hdisj : Disjoint (Finset.univ.image Sum.inl : Finset (Fin N_S ⊕ Fin N_T))
      (S_out.image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ Sum.inr_injective, hcard]
  omega

/-- Any stem-connected receiver-side graph with `1 ≤ N_S` is a center graph of size
`2 * N_S - 1`. -/
theorem isCenterGraph_of_isRxStemGraph {N_R N_S : ℕ}
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)} (hS : 1 ≤ N_S) (hG : IsRxStemGraph G) :
    IsCenterGraph G (2 * N_S - 1) := by
  obtain ⟨S_in, hcard, hwith⟩ := hG
  refine ⟨S_in.image Sum.inl ∪ Finset.univ.image Sum.inr, ?_, hwith⟩
  have hdisj : Disjoint (S_in.image Sum.inl : Finset (Fin N_R ⊕ Fin N_S))
      (Finset.univ.image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective, hcard,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  omega

/-- **Center-graph characterization of transmitter stem graphs**: when `1 ≤ N_S`, `G` is a
stem-connected transmitter-side graph if and only if `G` is a center graph with `2 * N_S - 1`
central vertices containing all `N_S` input ports. -/
theorem isTxStemGraph_iff_exists_centerGraphWith {N_S N_T : ℕ} (hS : 1 ≤ N_S)
    (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) :
    IsTxStemGraph G ↔
      ∃ S : Finset (Fin N_S ⊕ Fin N_T),
        S.card = 2 * N_S - 1 ∧ (∀ i : Fin N_S, Sum.inl i ∈ S) ∧ IsCenterGraphWith G S := by
  constructor
  · rintro ⟨S_out, hcard, hwith⟩
    refine ⟨Finset.univ.image Sum.inl ∪ S_out.image Sum.inr, ?_, fun i ↦ ?_, hwith⟩
    · have hdisj : Disjoint (Finset.univ.image Sum.inl : Finset (Fin N_S ⊕ Fin N_T))
          (S_out.image Sum.inr) := by
        rw [Finset.disjoint_left]
        simp
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ Sum.inr_injective, hcard]
      omega
    · simp
  · rintro ⟨S, hcard, hinl, hwith⟩
    let S_out : Finset (Fin N_T) := Finset.univ.filter (fun j : Fin N_T ↦ Sum.inr j ∈ S)
    have hSeq : S = Finset.univ.image Sum.inl ∪ S_out.image Sum.inr := by
      ext (i | j)
      · simp [hinl i]
      · simp [S_out]
    have hdisj : Disjoint (Finset.univ.image Sum.inl : Finset (Fin N_S ⊕ Fin N_T))
        (S_out.image Sum.inr) := by
      rw [Finset.disjoint_left]
      simp
    have hcard_union : S.card = N_S + S_out.card := by
      rw [hSeq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ Sum.inr_injective]
    refine ⟨S_out, by omega, hSeq ▸ hwith⟩

/-- **Center-graph characterization of receiver stem graphs**: when `1 ≤ N_S`, `G` is a
stem-connected receiver-side graph if and only if `G` is a center graph with `2 * N_S - 1`
central vertices containing all `N_S` output ports. -/
theorem isRxStemGraph_iff_exists_centerGraphWith {N_R N_S : ℕ} (hS : 1 ≤ N_S)
    (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) :
    IsRxStemGraph G ↔
      ∃ S : Finset (Fin N_R ⊕ Fin N_S),
        S.card = 2 * N_S - 1 ∧ (∀ s : Fin N_S, Sum.inr s ∈ S) ∧ IsCenterGraphWith G S := by
  constructor
  · rintro ⟨S_in, hcard, hwith⟩
    refine ⟨S_in.image Sum.inl ∪ Finset.univ.image Sum.inr, ?_, fun s ↦ ?_, hwith⟩
    · have hdisj : Disjoint (S_in.image Sum.inl : Finset (Fin N_R ⊕ Fin N_S))
          (Finset.univ.image Sum.inr) := by
        rw [Finset.disjoint_left]
        simp
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective, hcard,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      omega
    · simp
  · rintro ⟨S, hcard, hinr, hwith⟩
    let S_in : Finset (Fin N_R) := Finset.univ.filter (fun i : Fin N_R ↦ Sum.inl i ∈ S)
    have hSeq : S = S_in.image Sum.inl ∪ Finset.univ.image Sum.inr := by
      ext (i | s)
      · simp [S_in]
      · simp [hinr s]
    have hdisj : Disjoint (S_in.image Sum.inl : Finset (Fin N_R ⊕ Fin N_S))
        (Finset.univ.image Sum.inr) := by
      rw [Finset.disjoint_left]
      simp
    have hcard_union : S.card = S_in.card + N_S := by
      rw [hSeq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨S_in, by omega, hSeq ▸ hwith⟩

/-- Circuit complexity of any stem-connected transmitter-side graph on `Fin N_S ⊕ Fin N_T`
(`1 ≤ N_S`): `N_S * (2 * N_T + 1)`. -/
theorem circuitComplexity_of_isTxStemGraph {N_S N_T : ℕ}
    (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) [DecidableRel G.Adj]
    (hS : 1 ≤ N_S) (hG : IsTxStemGraph G) :
    circuitComplexity G = N_S * (2 * N_T + 1) := by
  obtain ⟨S, hcard, hwith⟩ := isCenterGraph_of_isTxStemGraph hS hG
  have hcardV : Fintype.card (Fin N_S ⊕ Fin N_T) = N_S + N_T := by simp
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [circuitComplexity_eq, Nat.mul_add, two_mul_edgeFinset_card_of_isCenterGraphWith G hwith,
    hcardV, hcard]
  have h1 : 2 * (N_S + N_T) - (2 * N_S - 1) - 1 = 2 * N_T := by omega
  rw [h1]
  have h2S : 1 ≤ 2 * N_S := by omega
  zify [h2S]
  ring

/-- Circuit complexity of any stem-connected receiver-side graph on `Fin N_R ⊕ Fin N_S`
(`1 ≤ N_S`): `N_S * (2 * N_R + 1)`. -/
theorem circuitComplexity_of_isRxStemGraph {N_R N_S : ℕ}
    (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) [DecidableRel G.Adj]
    (hS : 1 ≤ N_S) (hG : IsRxStemGraph G) :
    circuitComplexity G = N_S * (2 * N_R + 1) := by
  obtain ⟨S, hcard, hwith⟩ := isCenterGraph_of_isRxStemGraph hS hG
  have hcardV : Fintype.card (Fin N_R ⊕ Fin N_S) = N_R + N_S := by simp
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [circuitComplexity_eq, Nat.mul_add, two_mul_edgeFinset_card_of_isCenterGraphWith G hwith,
    hcardV, hcard]
  have h1 : 2 * (N_R + N_S) - (2 * N_S - 1) - 1 = 2 * N_R := by omega
  rw [h1]
  have h2S : 1 ≤ 2 * N_S := by omega
  zify [h2S]
  ring

/-- Cardinality of the initial segment `{j : Fin n | j.1 < k}` when `k ≤ n`. -/
theorem card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)).card = k := by
  have h : Finset.univ.filter (fun j : Fin n ↦ j.1 < k) =
      Finset.univ.image (Fin.castLE hk) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [h, Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_univ,
    Fintype.card_fin]

/-- Canonical stem-connected transmitter-side graph on `Fin N_S ⊕ Fin N_T`, where the central
vertices are all `N_S` input ports and the first `N_S - 1` output ports. -/
@[expose]
def canonicalTxStemGraph (N_S N_T : ℕ) : SimpleGraph (Fin N_S ⊕ Fin N_T) :=
  centerGraph (Finset.univ.image Sum.inl ∪
    (Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1)).image Sum.inr)

/-- Decidable adjacency instance for `canonicalTxStemGraph`. -/
instance instDecidableRelAdjCanonicalTxStemGraph (N_S N_T : ℕ) :
    DecidableRel (canonicalTxStemGraph N_S N_T).Adj :=
  instDecidableRelAdjCenterGraph _

/-- Two input ports are adjacent in `canonicalTxStemGraph` if and only if they are distinct. -/
@[simp]
theorem canonicalTxStemGraph_adj_inl_inl (N_S N_T : ℕ) (i j : Fin N_S) :
    (canonicalTxStemGraph N_S N_T).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := by
  simp [canonicalTxStemGraph]

/-- Every input port is adjacent to every output port in `canonicalTxStemGraph`. -/
@[simp]
theorem canonicalTxStemGraph_adj_inl_inr (N_S N_T : ℕ) (i : Fin N_S) (j : Fin N_T) :
    (canonicalTxStemGraph N_S N_T).Adj (Sum.inl i) (Sum.inr j) := by
  simp [canonicalTxStemGraph]

/-- Every output port is adjacent to every input port in `canonicalTxStemGraph`. -/
@[simp]
theorem canonicalTxStemGraph_adj_inr_inl (N_S N_T : ℕ) (j : Fin N_T) (i : Fin N_S) :
    (canonicalTxStemGraph N_S N_T).Adj (Sum.inr j) (Sum.inl i) := by
  simp [canonicalTxStemGraph]

/-- Two output ports are adjacent in `canonicalTxStemGraph` if and only if they are distinct and
at least one lies among the first `N_S - 1` central output ports. -/
@[simp]
theorem canonicalTxStemGraph_adj_inr_inr (N_S N_T : ℕ) (i j : Fin N_T) :
    (canonicalTxStemGraph N_S N_T).Adj (Sum.inr i) (Sum.inr j) ↔
      i ≠ j ∧ (i.1 < N_S - 1 ∨ j.1 < N_S - 1) := by
  simp [canonicalTxStemGraph]

/-- The canonical transmitter-side stem graph satisfies `IsTxStemGraph` whenever
`N_S ≤ N_T`. -/
theorem isTxStemGraph_canonicalTxStemGraph {N_S N_T : ℕ} (hST : N_S ≤ N_T) :
    IsTxStemGraph (canonicalTxStemGraph N_S N_T) := by
  refine ⟨Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1), ?_,
    isCenterGraphWith_centerGraph _⟩
  exact card_filter_fin_lt (by omega)

/-- Canonical stem-connected receiver-side graph on `Fin N_R ⊕ Fin N_S`, where the central
vertices are the first `N_S - 1` input ports and all `N_S` output ports. -/
@[expose]
def canonicalRxStemGraph (N_R N_S : ℕ) : SimpleGraph (Fin N_R ⊕ Fin N_S) :=
  centerGraph ((Finset.univ.filter (fun i : Fin N_R ↦ i.1 < N_S - 1)).image Sum.inl ∪
    Finset.univ.image Sum.inr)

/-- Decidable adjacency instance for `canonicalRxStemGraph`. -/
instance instDecidableRelAdjCanonicalRxStemGraph (N_R N_S : ℕ) :
    DecidableRel (canonicalRxStemGraph N_R N_S).Adj :=
  instDecidableRelAdjCenterGraph _

/-- Two input ports are adjacent in `canonicalRxStemGraph` if and only if they are distinct and
at least one lies among the first `N_S - 1` central input ports. -/
@[simp]
theorem canonicalRxStemGraph_adj_inl_inl (N_R N_S : ℕ) (i j : Fin N_R) :
    (canonicalRxStemGraph N_R N_S).Adj (Sum.inl i) (Sum.inl j) ↔
      i ≠ j ∧ (i.1 < N_S - 1 ∨ j.1 < N_S - 1) := by
  simp [canonicalRxStemGraph]

/-- Every input port is adjacent to every output port in `canonicalRxStemGraph`. -/
@[simp]
theorem canonicalRxStemGraph_adj_inl_inr (N_R N_S : ℕ) (i : Fin N_R) (j : Fin N_S) :
    (canonicalRxStemGraph N_R N_S).Adj (Sum.inl i) (Sum.inr j) := by
  simp [canonicalRxStemGraph]

/-- Every output port is adjacent to every input port in `canonicalRxStemGraph`. -/
@[simp]
theorem canonicalRxStemGraph_adj_inr_inl (N_R N_S : ℕ) (j : Fin N_S) (i : Fin N_R) :
    (canonicalRxStemGraph N_R N_S).Adj (Sum.inr j) (Sum.inl i) := by
  simp [canonicalRxStemGraph]

/-- Two output ports are adjacent in `canonicalRxStemGraph` if and only if they are distinct. -/
@[simp]
theorem canonicalRxStemGraph_adj_inr_inr (N_R N_S : ℕ) (i j : Fin N_S) :
    (canonicalRxStemGraph N_R N_S).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by
  simp [canonicalRxStemGraph]

/-- The canonical receiver-side stem graph satisfies `IsRxStemGraph` whenever
`N_S ≤ N_R`. -/
theorem isRxStemGraph_canonicalRxStemGraph {N_R N_S : ℕ} (hSR : N_S ≤ N_R) :
    IsRxStemGraph (canonicalRxStemGraph N_R N_S) := by
  refine ⟨Finset.univ.filter (fun i : Fin N_R ↦ i.1 < N_S - 1), ?_,
    isCenterGraphWith_centerGraph _⟩
  exact card_filter_fin_lt (by omega)

/-- Submodule of `N_T × N_T` output-port susceptance blocks `B22` for the canonical
stem-connected transmitter-side MiLAC: distinct non-central output ports (`N_S - 1 ≤ i.1`,
`N_S - 1 ≤ j.1`, `i ≠ j`) are uncoupled (`B22 i j = 0`). -/
def B22SusceptanceSubmodule (N_S N_T : ℕ) : Submodule ℝ (Matrix (Fin N_T) (Fin N_T) ℝ) where
  carrier := {B : Matrix (Fin N_T) (Fin N_T) ℝ |
    ∀ i j, i ≠ j → N_S - 1 ≤ i.1 → N_S - 1 ≤ j.1 → B i j = 0}
  zero_mem' i j _ _ _ := rfl
  add_mem' {A B} hA hB i j hij hi hj := by simp [hA i j hij hi hj, hB i j hij hi hj]
  smul_mem' c {A} hA i j hij hi hj := by simp [hA i j hij hi hj]

/-- Membership characterization for `B22SusceptanceSubmodule`. -/
@[simp]
theorem mem_B22SusceptanceSubmodule_iff (N_S N_T : ℕ)
    (B : Matrix (Fin N_T) (Fin N_T) ℝ) :
    B ∈ B22SusceptanceSubmodule N_S N_T ↔
      ∀ i j, i ≠ j → N_S - 1 ≤ i.1 → N_S - 1 ≤ j.1 → B i j = 0 := by
  rfl

/-- Submodule of `N_R × N_R` input-port susceptance blocks `B11` for the canonical
stem-connected receiver-side MiLAC: distinct non-central input ports (`N_S - 1 ≤ i.1`,
`N_S - 1 ≤ j.1`, `i ≠ j`) are uncoupled (`B11 i j = 0`). -/
def B11SusceptanceSubmodule (N_R N_S : ℕ) : Submodule ℝ (Matrix (Fin N_R) (Fin N_R) ℝ) where
  carrier := {B : Matrix (Fin N_R) (Fin N_R) ℝ |
    ∀ i j, i ≠ j → N_S - 1 ≤ i.1 → N_S - 1 ≤ j.1 → B i j = 0}
  zero_mem' i j _ _ _ := rfl
  add_mem' {A B} hA hB i j hij hi hj := by simp [hA i j hij hi hj, hB i j hij hi hj]
  smul_mem' c {A} hA i j hij hi hj := by simp [hA i j hij hi hj]

/-- Membership characterization for `B11SusceptanceSubmodule`. -/
@[simp]
theorem mem_B11SusceptanceSubmodule_iff (N_R N_S : ℕ)
    (B : Matrix (Fin N_R) (Fin N_R) ℝ) :
    B ∈ B11SusceptanceSubmodule N_R N_S ↔
      ∀ i j, i ≠ j → N_S - 1 ≤ i.1 → N_S - 1 ≤ j.1 → B i j = 0 := by
  rfl

/-- A 2×2 block susceptance matrix `Matrix.fromBlocks B11 B12 B21 B22` belongs to the
graph-constrained susceptance subspace of `canonicalTxStemGraph N_S N_T` if and only if the
output-port block `B22` belongs to `B22SusceptanceSubmodule N_S N_T`. -/
theorem fromBlocks_mem_graphSusceptanceSubmodule_canonicalTxStemGraph_iff
    {N_S N_T : ℕ}
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ) :
    Matrix.fromBlocks B11 B12 B21 B22 ∈
        graphSusceptanceSubmodule (canonicalTxStemGraph N_S N_T) ↔
      B22 ∈ B22SusceptanceSubmodule N_S N_T := by
  rw [mem_graphSusceptanceSubmodule_iff, mem_B22SusceptanceSubmodule_iff]
  refine ⟨fun h i j hij hi hj ↦ ?_, fun h u v huv hadj ↦ ?_⟩
  · have hnadj : ¬ (canonicalTxStemGraph N_S N_T).Adj (Sum.inr i) (Sum.inr j) := by
      rw [canonicalTxStemGraph_adj_inr_inr]
      omega
    simpa using h (Sum.inr i) (Sum.inr j) (Sum.inr_injective.ne hij) hnadj
  · rcases u with i | i <;> rcases v with j | j
    · have hij : i ≠ j := fun heq ↦ huv (congrArg Sum.inl heq)
      exact absurd ((canonicalTxStemGraph_adj_inl_inl N_S N_T i j).mpr hij) hadj
    · exact absurd (canonicalTxStemGraph_adj_inl_inr N_S N_T i j) hadj
    · exact absurd (canonicalTxStemGraph_adj_inr_inl N_S N_T i j) hadj
    · have hij : i ≠ j := fun heq ↦ huv (congrArg Sum.inr heq)
      have hge : N_S - 1 ≤ i.1 ∧ N_S - 1 ≤ j.1 := by
        rw [canonicalTxStemGraph_adj_inr_inr] at hadj
        omega
      exact h i j hij hge.1 hge.2

/-- A 2×2 block susceptance matrix `Matrix.fromBlocks B11 B12 B21 B22` belongs to the
graph-constrained susceptance subspace of `canonicalRxStemGraph N_R N_S` if and only if the
input-port block `B11` belongs to `B11SusceptanceSubmodule N_R N_S`. -/
theorem fromBlocks_mem_graphSusceptanceSubmodule_canonicalRxStemGraph_iff
    {N_R N_S : ℕ}
    (B11 : Matrix (Fin N_R) (Fin N_R) ℝ) (B12 : Matrix (Fin N_R) (Fin N_S) ℝ)
    (B21 : Matrix (Fin N_S) (Fin N_R) ℝ) (B22 : Matrix (Fin N_S) (Fin N_S) ℝ) :
    Matrix.fromBlocks B11 B12 B21 B22 ∈
        graphSusceptanceSubmodule (canonicalRxStemGraph N_R N_S) ↔
      B11 ∈ B11SusceptanceSubmodule N_R N_S := by
  rw [mem_graphSusceptanceSubmodule_iff, mem_B11SusceptanceSubmodule_iff]
  refine ⟨fun h i j hij hi hj ↦ ?_, fun h u v huv hadj ↦ ?_⟩
  · have hnadj : ¬ (canonicalRxStemGraph N_R N_S).Adj (Sum.inl i) (Sum.inl j) := by
      rw [canonicalRxStemGraph_adj_inl_inl]
      omega
    simpa using h (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) hnadj
  · rcases u with i | i <;> rcases v with j | j
    · have hij : i ≠ j := fun heq ↦ huv (congrArg Sum.inl heq)
      have hge : N_S - 1 ≤ i.1 ∧ N_S - 1 ≤ j.1 := by
        rw [canonicalRxStemGraph_adj_inl_inl] at hadj
        omega
      exact h i j hij hge.1 hge.2
    · exact absurd (canonicalRxStemGraph_adj_inl_inr N_R N_S i j) hadj
    · exact absurd (canonicalRxStemGraph_adj_inr_inl N_R N_S i j) hadj
    · have hij : i ≠ j := fun heq ↦ huv (congrArg Sum.inr heq)
      exact absurd ((canonicalRxStemGraph_adj_inr_inr N_R N_S i j).mpr hij) hadj

/-- Block characterization of lossless reciprocal susceptance matrices for
`canonicalTxStemGraph N_S N_T`. -/
theorem fromBlocks_isLosslessReciprocalSusceptance_canonicalTxStemGraph_iff
    {N_S N_T : ℕ}
    (B11 : Matrix (Fin N_S) (Fin N_S) ℝ) (B12 : Matrix (Fin N_S) (Fin N_T) ℝ)
    (B21 : Matrix (Fin N_T) (Fin N_S) ℝ) (B22 : Matrix (Fin N_T) (Fin N_T) ℝ) :
    IsLosslessReciprocalSusceptance (canonicalTxStemGraph N_S N_T)
        (Matrix.fromBlocks B11 B12 B21 B22) ↔
      B11.IsSymm ∧ B12ᵀ = B21 ∧ B22.IsSymm ∧ B22 ∈ B22SusceptanceSubmodule N_S N_T := by
  rw [isLosslessReciprocalSusceptance_iff, Matrix.isSymm_fromBlocks_iff,
    fromBlocks_mem_graphSusceptanceSubmodule_canonicalTxStemGraph_iff]
  tauto

/-- Block characterization of lossless reciprocal susceptance matrices for
`canonicalRxStemGraph N_R N_S`. -/
theorem fromBlocks_isLosslessReciprocalSusceptance_canonicalRxStemGraph_iff
    {N_R N_S : ℕ}
    (B11 : Matrix (Fin N_R) (Fin N_R) ℝ) (B12 : Matrix (Fin N_R) (Fin N_S) ℝ)
    (B21 : Matrix (Fin N_S) (Fin N_R) ℝ) (B22 : Matrix (Fin N_S) (Fin N_S) ℝ) :
    IsLosslessReciprocalSusceptance (canonicalRxStemGraph N_R N_S)
        (Matrix.fromBlocks B11 B12 B21 B22) ↔
      B11.IsSymm ∧ B11 ∈ B11SusceptanceSubmodule N_R N_S ∧ B12ᵀ = B21 ∧ B22.IsSymm := by
  rw [isLosslessReciprocalSusceptance_iff, Matrix.isSymm_fromBlocks_iff,
    fromBlocks_mem_graphSusceptanceSubmodule_canonicalRxStemGraph_iff]
  tauto

private lemma reindex_fromBlocks_mem_stem_block {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin (n - k)) ℝ)
    (C : Matrix (Fin (n - k)) (Fin k) ℝ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℝ)
    (hD : D.IsDiag) :
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    ∀ i j : Fin n, i ≠ j → k ≤ i.1 → k ≤ j.1 →
      (Matrix.fromBlocks A B C D).reindex e e i j = 0 := by
  intro e i j hij hi hj
  obtain ⟨u, rfl⟩ := e.surjective i
  obtain ⟨v, rfl⟩ := e.surjective j
  have huv : u ≠ v := fun h ↦ hij (congrArg e h)
  rcases u with a | a <;> rcases v with b | b
  · exfalso; simp [e] at hi; omega
  · exfalso; simp [e] at hi; omega
  · exfalso; simp [e] at hj; omega
  · have hab : a ≠ b := fun heq ↦ huv (congrArg Sum.inr heq)
    simpa [e] using hD hab

/-- A 2×2 block matrix on `Fin (N_S - 1) ⊕ Fin (N_T - (N_S - 1))` reindexed to `Fin N_T`
belongs to `B22SusceptanceSubmodule N_S N_T` whenever its bottom-right block is diagonal. -/
theorem reindex_fromBlocks_mem_B22SusceptanceSubmodule {N_S N_T : ℕ}
    (h : N_S - 1 ≤ N_T)
    (A : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ)
    (B : Matrix (Fin (N_S - 1)) (Fin (N_T - (N_S - 1))) ℝ)
    (C : Matrix (Fin (N_T - (N_S - 1))) (Fin (N_S - 1)) ℝ)
    (D : Matrix (Fin (N_T - (N_S - 1))) (Fin (N_T - (N_S - 1))) ℝ)
    (hD : D.IsDiag) :
    let e : Fin (N_S - 1) ⊕ Fin (N_T - (N_S - 1)) ≃ Fin N_T :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
    (Matrix.fromBlocks A B C D).reindex e e ∈ B22SusceptanceSubmodule N_S N_T := by
  exact reindex_fromBlocks_mem_stem_block h A B C D hD

/-- A 2×2 block matrix on `Fin (N_S - 1) ⊕ Fin (N_R - (N_S - 1))` reindexed to `Fin N_R`
belongs to `B11SusceptanceSubmodule N_R N_S` whenever its bottom-right block is diagonal. -/
theorem reindex_fromBlocks_mem_B11SusceptanceSubmodule {N_R N_S : ℕ}
    (h : N_S - 1 ≤ N_R)
    (A : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ)
    (B : Matrix (Fin (N_S - 1)) (Fin (N_R - (N_S - 1))) ℝ)
    (C : Matrix (Fin (N_R - (N_S - 1))) (Fin (N_S - 1)) ℝ)
    (D : Matrix (Fin (N_R - (N_S - 1))) (Fin (N_R - (N_S - 1))) ℝ)
    (hD : D.IsDiag) :
    let e : Fin (N_S - 1) ⊕ Fin (N_R - (N_S - 1)) ≃ Fin N_R :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
    (Matrix.fromBlocks A B C D).reindex e e ∈ B11SusceptanceSubmodule N_R N_S := by
  exact reindex_fromBlocks_mem_stem_block h A B C D hD

end StemGraphs

/-! ### Scattering Matrices, Block Extraction Bridges, and Capacity-Achieving Predicates -/

section CapacityAchieving

/-- Scattering matrix `(Y₀ I + j B)⁻¹ (Y₀ I - j B)` of a lossless reciprocal multiport
microwave network with real susceptance matrix `B` and reference admittance `Y₀`, defined
directly as `scatteringMatrix Y₀ (losslessReciprocalAdmittance B)`. -/
@[expose]
noncomputable def scatteringOfSusceptance {V : Type*} [Fintype V] [DecidableEq V]
    (Y₀ : ℝ) (B : Matrix V V ℝ) : Matrix V V ℂ :=
  scatteringMatrix Y₀ (losslessReciprocalAdmittance B)

/-- Definitional expansion of `scatteringOfSusceptance` in terms of `Y₀ • 1 ± I • B`. -/
theorem scatteringOfSusceptance_eq {V : Type*} [Fintype V] [DecidableEq V]
    (Y₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringOfSusceptance Y₀ B =
      ((Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • B.map Complex.ofReal)⁻¹ *
        ((Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • B.map Complex.ofReal) := by
  rfl

/-- The scattering matrix `scatteringOfSusceptance Y₀ B` of a symmetric real susceptance matrix
`B` is symmetric (reciprocal). -/
theorem scatteringOfSusceptance_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (scatteringOfSusceptance Y₀ B).IsSymm :=
  scatteringMatrix_transpose hY₀ hB

/-- The scattering matrix `scatteringOfSusceptance Y₀ B` of a symmetric real susceptance matrix
`B` is unitary (`Θᴴ * Θ = 1`) whenever `Y₀ ≠ 0`. -/
theorem scatteringOfSusceptance_conjTranspose_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (scatteringOfSusceptance Y₀ B)ᴴ * scatteringOfSusceptance Y₀ B = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (scatteringMatrix_mem_unitaryGroup hY₀ hB)

/-- Extracting the lower-left `N_T × N_S` block `[Θ_F]_{21} = V_bar` from the transmitter-side
column equation `Θ_F * [I_{N_S}; 0] = [0; V_bar]`. -/
theorem scatteringOfSusceptance_submatrix_inr_inl_eq_of_tx {N_S N_T : ℕ}
    (Y₀ : ℝ) (B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ)
    (hΘ : scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar) :
    (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = V_bar := by
  ext j s
  have hjs := congrFun (congrFun hΘ (Sum.inr j)) s
  simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hjs

/-- **Precoder realization bridge**: if `B` is symmetric, `Y₀ ≠ 0`, and
`scatteringOfSusceptance Y₀ B` maps `[I_{N_S}; 0]` to `[0; V_bar]`, then the induced MiLAC
precoding matrix equals `(1 / 2 : ℂ) • V_bar`. -/
theorem milacPrecodingMatrix_eq_half_of_scattering_eq {N_S N_T : ℕ}
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ} (hB : B.IsSymm)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ)
    (hΘ : scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar) :
    milacPrecodingMatrix Y₀ (losslessReciprocalAdmittance B) = (1 / 2 : ℂ) • V_bar := by
  rw [milacPrecodingMatrix_eq_half_scattering hY₀ hB]
  exact congrArg ((1 / 2 : ℂ) • ·)
    (scatteringOfSusceptance_submatrix_inr_inl_eq_of_tx Y₀ B V_bar hΘ)

/-- Extracting the lower-left `N_S × N_R` block `[Θ_G]_{21} = U_barᴴ` from the receiver-side
column equation `Θ_G * [0; I_{N_S}] = [U_bar*; 0]` via reciprocity `Θ_Gᵀ = Θ_G`. -/
theorem scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx {N_R N_S : ℕ}
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ)
    (hΘ : scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0) :
    (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = U_barᴴ := by
  have hsymm : (scatteringOfSusceptance Y₀ B).IsSymm := scatteringOfSusceptance_isSymm hY₀ hB
  ext s i
  have his := congrFun (congrFun hΘ (Sum.inl i)) s
  have hcol : scatteringOfSusceptance Y₀ B (Sum.inl i) (Sum.inr s) = star (U_bar i s) := by
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using his
  simpa [Matrix.submatrix_apply, Matrix.conjTranspose_apply, hsymm.apply (Sum.inr s) (Sum.inl i)]
    using hcol

/-- **Combiner realization bridge**: if `B` is symmetric, `Y₀ ≠ 0`, and
`scatteringOfSusceptance Y₀ B` maps `[0; I_{N_S}]` to `[U_bar*; 0]`, then the induced MiLAC
combining matrix equals `(1 / 2 : ℂ) • U_barᴴ`. -/
theorem milacCombiningMatrix_eq_half_of_scattering_eq {N_R N_S : ℕ}
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ)
    (hΘ : scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0) :
    milacCombiningMatrix Y₀ (losslessReciprocalAdmittance B) = (1 / 2 : ℂ) • U_barᴴ := by
  rw [milacCombiningMatrix_eq_half_scattering hY₀ hB]
  exact congrArg ((1 / 2 : ℂ) • ·)
    (scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx hY₀ hB U_bar hΘ)

/-- Pointwise realizability of a transmitter-side precoding target `V_bar` on a MiLAC graph `G`:
there exists a lossless reciprocal susceptance matrix `B` compatible with `G` whose scattering
matrix maps `[I_{N_S}; 0]` to `[0; V_bar]`. -/
@[expose]
def RealizesTxPrecoding {N_S N_T : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) : Prop :=
  ∃ B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ,
    IsLosslessReciprocalSusceptance G B ∧
      scatteringOfSusceptance Y₀ B *
          Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
        Matrix.fromRows 0 V_bar

/-- Pointwise realizability of a receiver-side combining target `U_bar` on a MiLAC graph `G`:
there exists a lossless reciprocal susceptance matrix `B` compatible with `G` whose scattering
matrix maps `[0; I_{N_S}]` to `[U_bar*; 0]`. -/
@[expose]
def RealizesRxCombining {N_R N_S : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) : Prop :=
  ∃ B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ,
    IsLosslessReciprocalSusceptance G B ∧
      scatteringOfSusceptance Y₀ B *
          Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
        Matrix.fromRows (U_bar.map star) 0

/-- Adding edges preserves pointwise transmitter-side precoding realizability. -/
theorem RealizesTxPrecoding.mono {N_S N_T : ℕ} {Y₀ : ℝ}
    {G H : SimpleGraph (Fin N_S ⊕ Fin N_T)} (hGH : G ≤ H)
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hG : RealizesTxPrecoding Y₀ G V_bar) :
    RealizesTxPrecoding Y₀ H V_bar := by
  obtain ⟨B, hB, hΘ⟩ := hG
  exact ⟨B, hB.mono hGH, hΘ⟩

/-- Any target realized on a subgraph `G` is realized on the fully-connected graph `⊤`. -/
theorem RealizesTxPrecoding.to_top {N_S N_T : ℕ} {Y₀ : ℝ}
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)}
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hG : RealizesTxPrecoding Y₀ G V_bar) :
    RealizesTxPrecoding Y₀ ⊤ V_bar :=
  hG.mono le_top

/-- Adding edges preserves pointwise receiver-side combining realizability. -/
theorem RealizesRxCombining.mono {N_R N_S : ℕ} {Y₀ : ℝ}
    {G H : SimpleGraph (Fin N_R ⊕ Fin N_S)} (hGH : G ≤ H)
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ} (hG : RealizesRxCombining Y₀ G U_bar) :
    RealizesRxCombining Y₀ H U_bar := by
  obtain ⟨B, hB, hΘ⟩ := hG
  exact ⟨B, hB.mono hGH, hΘ⟩

/-- Any combining target realized on a subgraph `G` is realized on the fully-connected graph `⊤`. -/
theorem RealizesRxCombining.to_top {N_R N_S : ℕ} {Y₀ : ℝ}
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)}
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ} (hG : RealizesRxCombining Y₀ G U_bar) :
    RealizesRxCombining Y₀ ⊤ U_bar :=
  hG.mono le_top

/-- Universal transmitter-side capacity-achieving predicate asserting that a MiLAC graph `G`
realizes every semi-unitary target `V_bar : Matrix (Fin N_T) (Fin N_S) ℂ` (`V_barᴴ * V_bar = 1`).
Without a generic imaginary-part non-degeneracy hypothesis on `V_bar`, this universal
quantification fails for every graph `G` whenever `1 ≤ N_S ≤ N_T` and `Y₀ ≠ 0`
(see `not_isTxCapacityAchieving`). -/
@[expose]
def IsTxCapacityAchieving {N_S N_T : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) : Prop :=
  ∀ V_bar : Matrix (Fin N_T) (Fin N_S) ℂ, V_barᴴ * V_bar = 1 →
    RealizesTxPrecoding Y₀ G V_bar

/-- Unfolding characterization for `IsTxCapacityAchieving`. -/
theorem isTxCapacityAchieving_iff {N_S N_T : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) :
    IsTxCapacityAchieving Y₀ G ↔
      ∀ V_bar : Matrix (Fin N_T) (Fin N_S) ℂ, V_barᴴ * V_bar = 1 →
        RealizesTxPrecoding Y₀ G V_bar := by
  rfl

/-- Universal receiver-side capacity-achieving predicate asserting that a MiLAC graph `G`
realizes every semi-unitary target `U_bar : Matrix (Fin N_R) (Fin N_S) ℂ` (`U_barᴴ * U_bar = 1`).
Without a generic imaginary-part non-degeneracy hypothesis on `U_bar`, this universal
quantification fails for every graph `G` whenever `1 ≤ N_S ≤ N_R` and `Y₀ ≠ 0`
(see `not_isRxCapacityAchieving`). -/
@[expose]
def IsRxCapacityAchieving {N_R N_S : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) : Prop :=
  ∀ U_bar : Matrix (Fin N_R) (Fin N_S) ℂ, U_barᴴ * U_bar = 1 →
    RealizesRxCombining Y₀ G U_bar

/-- Unfolding characterization for `IsRxCapacityAchieving`. -/
theorem isRxCapacityAchieving_iff {N_R N_S : ℕ} (Y₀ : ℝ)
    (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) :
    IsRxCapacityAchieving Y₀ G ↔
      ∀ U_bar : Matrix (Fin N_R) (Fin N_S) ℂ, U_barᴴ * U_bar = 1 →
        RealizesRxCombining Y₀ G U_bar := by
  rfl

private theorem scatteringOfSusceptance_mul_eq_iff {V W : Type*} [Fintype V] [DecidableEq V]
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) {B : Matrix V V ℝ} (hB : B.IsSymm)
    (P Q : Matrix V W ℂ) :
    scatteringOfSusceptance Y₀ B * P = Q ↔
      ((Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • B.map Complex.ofReal) * P =
        ((Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • B.map Complex.ofReal) * Q := by
  let A : Matrix V V ℂ := (Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • B.map Complex.ofReal
  let C : Matrix V V ℂ := (Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • B.map Complex.ofReal
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_real_add_I_mul_of_isSymm hY₀ hB)
  rw [scatteringOfSusceptance_eq]
  change A⁻¹ * C * P = Q ↔ C * P = A * Q
  rw [Matrix.mul_assoc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mul_nonsing_inv_cancel_left A (C * P) hA_det]
  · rw [h, Matrix.nonsing_inv_mul_cancel_left A Q hA_det]

/-- Linear reformulation of the transmitter-side scattering equation when `Y₀ ≠ 0` and
`B.IsSymm`. -/
theorem scatteringOfSusceptance_tx_eq_iff {N_S N_T : ℕ}
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ} (hB : B.IsSymm)
    (V_bar : Matrix (Fin N_T) (Fin N_S) ℂ) :
    scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar ↔
      ((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) -
          Complex.I • B.map Complex.ofReal) *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      ((Y₀ : ℂ) • (1 : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ) +
          Complex.I • B.map Complex.ofReal) *
        Matrix.fromRows 0 V_bar :=
  scatteringOfSusceptance_mul_eq_iff hY₀ hB _ _

/-- Linear reformulation of the receiver-side scattering equation when `Y₀ ≠ 0` and
`B.IsSymm`. -/
theorem scatteringOfSusceptance_rx_eq_iff {N_R N_S : ℕ}
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) :
    scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0 ↔
      ((Y₀ : ℂ) • (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) -
          Complex.I • B.map Complex.ofReal) *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      ((Y₀ : ℂ) • (1 : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ) +
          Complex.I • B.map Complex.ofReal) *
        Matrix.fromRows (U_bar.map star) 0 :=
  scatteringOfSusceptance_mul_eq_iff hY₀ hB _ _

/-- Constructs a permutation `e : Fin n ≃ Fin n` sending `S₀` bijectively onto `S₁` whenever
`S₀.card = S₁.card`. -/
noncomputable def permOfFinsetCardEq {n : ℕ} (S₀ S₁ : Finset (Fin n))
    (hcard : S₀.card = S₁.card) :
    {e : Fin n ≃ Fin n // ∀ j, e j ∈ S₁ ↔ j ∈ S₀} := by
  classical
  have hcompl : (S₀ᶜ : Finset (Fin n)).card = (S₁ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  let e₁ : S₀ ≃ S₁ := Finset.equivOfCardEq hcard
  let e₂ : (S₀ᶜ : Finset (Fin n)) ≃ (S₁ᶜ : Finset (Fin n)) := Finset.equivOfCardEq hcompl
  let toFun : Fin n → Fin n := fun j ↦
    if hj : j ∈ S₀ then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
  let invFun : Fin n → Fin n := fun k ↦
    if hk : k ∈ S₁ then (e₁.symm ⟨k, hk⟩).1 else (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩).1
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun j ↦ ?_
    right_inv := fun k ↦ ?_
  }, fun j ↦ ?_⟩
  · by_cases hj : j ∈ S₀
    · have hmem : (e₁ ⟨j, hj⟩).1 ∈ S₁ := (e₁ ⟨j, hj⟩).2
      simp [toFun, invFun, hj, hmem]
    · have hmem : (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ S₁ :=
        Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
      simp [toFun, invFun, hj, hmem]
  · by_cases hk : k ∈ S₁
    · have hmem : (e₁.symm ⟨k, hk⟩).1 ∈ S₀ := (e₁.symm ⟨k, hk⟩).2
      simp [toFun, invFun, hk, hmem]
    · have hmem : (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩).1 ∉ S₀ :=
        Finset.mem_compl.mp (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩).2
      simp [toFun, invFun, hk, hmem]
  · change toFun j ∈ S₁ ↔ j ∈ S₀
    by_cases hj : j ∈ S₀
    · simp [toFun, hj, (e₁ ⟨j, hj⟩).2]
    · simp [toFun, hj, Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2]

/-- Reindexing a susceptance matrix `B` by a port permutation `e : V ≃ W` conjugates its
scattering matrix by `e`. -/
theorem scatteringOfSusceptance_reindex {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (Y₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringOfSusceptance Y₀ (B.reindex e e) =
      (scatteringOfSusceptance Y₀ B).reindex e e := by
  rw [scatteringOfSusceptance_eq, scatteringOfSusceptance_eq]
  simp only [Matrix.reindex_apply]
  have hadd : (Y₀ : ℂ) • (1 : Matrix W W ℂ) +
      Complex.I • (B.submatrix e.symm e.symm).map Complex.ofReal =
      ((Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • B.map Complex.ofReal).submatrix
        e.symm e.symm := by
    ext i j
    simp [Matrix.one_apply]
  have hsub : (Y₀ : ℂ) • (1 : Matrix W W ℂ) -
      Complex.I • (B.submatrix e.symm e.symm).map Complex.ofReal =
      ((Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • B.map Complex.ofReal).submatrix
        e.symm e.symm := by
    ext i j
    simp [Matrix.one_apply]
  rw [hadd, hsub, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]

/-- Permutation reduction for transmitter-side stem graphs: any precoding target `V_bar` whose
output-permuted matrix `V_bar.submatrix e id` (for a permutation `e` sending `{0, ..., N_S - 2}`
onto `S_out`) is realized on `canonicalTxStemGraph N_S N_T` is realized on `G`. -/
theorem realizesTxPrecoding_of_isCenterGraphWith {N_S N_T : ℕ} {Y₀ : ℝ}
    {G : SimpleGraph (Fin N_S ⊕ Fin N_T)} {S_out : Finset (Fin N_T)}
    (hG : IsCenterGraphWith G (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr))
    (e : Fin N_T ≃ Fin N_T) (he : ∀ j, e j ∈ S_out ↔ j.1 < N_S - 1)
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ}
    (hcan : RealizesTxPrecoding Y₀ (canonicalTxStemGraph N_S N_T) (V_bar.submatrix e id)) :
    RealizesTxPrecoding Y₀ G V_bar := by
  let S₀ : Finset (Fin N_T) := Finset.univ.filter (fun j : Fin N_T ↦ j.1 < N_S - 1)
  let E : Fin N_S ⊕ Fin N_T ≃ Fin N_S ⊕ Fin N_T := Equiv.sumCongr (Equiv.refl (Fin N_S)) e
  have hG_eq : G = centerGraph (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr) :=
    eq_centerGraph_of_isCenterGraphWith hG
  have hadj_E : ∀ u v : Fin N_S ⊕ Fin N_T,
      G.Adj (E u) (E v) ↔ (canonicalTxStemGraph N_S N_T).Adj u v := by
    intro u v
    rw [hG_eq, canonicalTxStemGraph, centerGraph_adj, centerGraph_adj]
    have hmem : ∀ w : Fin N_S ⊕ Fin N_T,
        E w ∈ (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr :
          Finset (Fin N_S ⊕ Fin N_T)) ↔
        w ∈ (Finset.univ.image Sum.inl ∪ S₀.image Sum.inr :
          Finset (Fin N_S ⊕ Fin N_T)) := by
      rintro (i | j)
      · simp [E]
      · simp [E, S₀, he j]
    rw [E.injective.ne_iff, hmem u, hmem v]
  obtain ⟨B₀, hB₀, hΘ₀⟩ := hcan
  refine ⟨B₀.reindex E E, ⟨hB₀.1.reindex E, fun u' v' huv' hnadj' ↦ ?_⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := E.surjective u'
    obtain ⟨v, rfl⟩ := E.surjective v'
    have huv : u ≠ v := fun h ↦ huv' (congrArg E h)
    have hnadj : ¬ (canonicalTxStemGraph N_S N_T).Adj u v := fun h ↦
      hnadj' ((hadj_E u v).mpr h)
    simpa using hB₀.2 u v huv hnadj
  · rw [scatteringOfSusceptance_reindex]
    ext (i | j) s
    · have hrow := congrFun (congrFun hΘ₀ (Sum.inl i)) s
      simpa [E, Matrix.mul_apply, Fintype.sum_sum_type] using hrow
    · have hrow := congrFun (congrFun hΘ₀ (Sum.inr (e.symm j))) s
      simpa [E, Matrix.mul_apply, Fintype.sum_sum_type] using hrow

/-- Permutation reduction for receiver-side stem graphs: any combining target `U_bar` whose
input-permuted matrix `U_bar.submatrix e id` (for a permutation `e` sending `{0, ..., N_S - 2}`
onto `S_in`) is realized on `canonicalRxStemGraph N_R N_S` is realized on `G`. -/
theorem realizesRxCombining_of_isCenterGraphWith {N_R N_S : ℕ} {Y₀ : ℝ}
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)} {S_in : Finset (Fin N_R)}
    (hG : IsCenterGraphWith G (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr))
    (e : Fin N_R ≃ Fin N_R) (he : ∀ i, e i ∈ S_in ↔ i.1 < N_S - 1)
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ}
    (hcan : RealizesRxCombining Y₀ (canonicalRxStemGraph N_R N_S) (U_bar.submatrix e id)) :
    RealizesRxCombining Y₀ G U_bar := by
  let S₀ : Finset (Fin N_R) := Finset.univ.filter (fun i : Fin N_R ↦ i.1 < N_S - 1)
  let E : Fin N_R ⊕ Fin N_S ≃ Fin N_R ⊕ Fin N_S := Equiv.sumCongr e (Equiv.refl (Fin N_S))
  have hG_eq : G = centerGraph (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr) :=
    eq_centerGraph_of_isCenterGraphWith hG
  have hadj_E : ∀ u v : Fin N_R ⊕ Fin N_S,
      G.Adj (E u) (E v) ↔ (canonicalRxStemGraph N_R N_S).Adj u v := by
    intro u v
    rw [hG_eq, canonicalRxStemGraph, centerGraph_adj, centerGraph_adj]
    have hmem : ∀ w : Fin N_R ⊕ Fin N_S,
        E w ∈ (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr :
          Finset (Fin N_R ⊕ Fin N_S)) ↔
        w ∈ (S₀.image Sum.inl ∪ Finset.univ.image Sum.inr :
          Finset (Fin N_R ⊕ Fin N_S)) := by
      rintro (i | j)
      · simp [E, S₀, he i]
      · simp [E]
    rw [E.injective.ne_iff, hmem u, hmem v]
  obtain ⟨B₀, hB₀, hΘ₀⟩ := hcan
  refine ⟨B₀.reindex E E, ⟨hB₀.1.reindex E, fun u' v' huv' hnadj' ↦ ?_⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := E.surjective u'
    obtain ⟨v, rfl⟩ := E.surjective v'
    have huv : u ≠ v := fun h ↦ huv' (congrArg E h)
    have hnadj : ¬ (canonicalRxStemGraph N_R N_S).Adj u v := fun h ↦
      hnadj' ((hadj_E u v).mpr h)
    simpa using hB₀.2 u v huv hnadj
  · rw [scatteringOfSusceptance_reindex]
    ext (i | j) s
    · have hrow := congrFun (congrFun hΘ₀ (Sum.inl (e.symm i))) s
      simpa [E, Matrix.mul_apply, Fintype.sum_sum_type] using hrow
    · have hrow := congrFun (congrFun hΘ₀ (Sum.inr j)) s
      simpa [E, Matrix.mul_apply, Fintype.sum_sum_type] using hrow

end CapacityAchieving

end Papers.arxiv_2506_15052

end
