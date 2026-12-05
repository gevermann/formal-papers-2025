module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo

/-!
# Core Definitions for Quantum MaxCut and EPR Approximation Algorithms

This module defines the weighted graph matching objects, single-qubit Pauli operators and Bloch
vectors, the 2-qubit Quantum MaxCut (`hQMC`) and EPR (`hEPR`) local Hamiltonian terms, multi-qubit
local embeddings and Hamiltonians (`qmcHamiltonian`, `eprHamiltonian`), and maximum eigenvalues
(`maxEigenvalue`) for `arXiv:2504.15276`.

## Main definitions

* `totalWeight`, `IsFractionalMatching`, `IsIntegralMatching`, `IsMatchingSet`, `matchingWeight`,
  `maxFractionalMatching`, `maxIntegralMatching`: weighted graph matching notions (§2.1).
* `pauliX`, `pauliY`, `pauliZ`, `blochVector`, `blochDensity`: single-qubit Pauli matrices and
  Bloch vectors (§2.2).
* `singletKet`, `eprKet`, `hQMC`, `hEPR`: 2-qubit singlet/EPR states and local terms (§1).
* `embed1`, `embed2`, `embedQMC`, `embedEPR`, `qmcHamiltonian`, `eprHamiltonian`,
  `maxEigenvalue`: multi-qubit Hamiltonians and maximum energy (§1).

## Main results

* `exists_maxFractionalMatching`, `exists_maxIntegralMatching`: optimal fractional and integral
  matchings exist on every finite weighted simple graph.
* `eq_bloch_of_isDensityMatrix`, `blochVector_dotProduct_eq_one_of_pureState`,
  `isDensityMatrix_of_blochVector`, `exists_pureState_of_blochVector`: Bloch-ball characterization
  of 1-qubit density matrices and pure states.
* `hQMC_eq_two_smul_pureState_singlet`, `hEPR_eq_two_smul_pureState_epr`: projector identities for
  the QMC and EPR local terms.
* `re_trace_mul_le_maxEigenvalue`, `exists_pureState_trace_eq_maxEigenvalue`,
  `maxEigenvalue_le_iff_posSemidef_sub`: variational characterization of `maxEigenvalue`.
-/

public section

open Matrix Finset Complex
open scoped Kronecker ComplexOrder ComplexConjugate

namespace Papers.arxiv_2504_15276

/-! ### Section 1: Weighted Graphs and Matchings -/

section Matchings

variable {V : Type*} [Fintype V]

/-- Total edge weight `W_G = ∑_{e ∈ E(G)} w_e` of a weighted simple graph (§2.1). -/
@[expose] noncomputable def totalWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e

/-- Sum representation of `totalWeight`. -/
theorem totalWeight_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    totalWeight G w = ∑ e ∈ G.edgeFinset, w e := rfl

/-- A **fractional matching** of `G` assigns `m_e ∈ [0, 1]` to each edge `e ∈ E(G)` (and `0` off
`E(G)`) such that `∑_{u ∈ N(v)} m_{vu} ≤ 1` for every vertex `v` (§2.1). -/
@[expose] def IsFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ G.edgeFinset, 0 ≤ m e ∧ m e ≤ 1) ∧
  (∀ e ∉ G.edgeFinset, m e = 0) ∧
  (∀ v : V, ∑ u ∈ G.neighborFinset v, m s(v, u) ≤ 1)

/-- An **integral matching** is a fractional matching taking values in `{0, 1}` (§2.1). -/
@[expose] def IsIntegralMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : Sym2 V → ℝ) : Prop :=
  IsFractionalMatching G m ∧ ∀ e ∈ G.edgeFinset, m e = 0 ∨ m e = 1

/-- An edge set `M ⊆ E(G)` is a **matching edge set** if distinct edges in `M` share no vertex. -/
@[expose] def IsMatchingSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)

/-- The weight `Wt(m) = ∑_{e ∈ E(G)} w_e m_e` of a fractional matching `m` (§2.1). -/
@[expose] noncomputable def matchingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (w m : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * m e

/-- Sum representation of `matchingWeight`. -/
theorem matchingWeight_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (w m : Sym2 V → ℝ) :
    matchingWeight G w m = ∑ e ∈ G.edgeFinset, w e * m e := rfl

/-- Maximum fractional matching weight `FM_G` (§2.1). -/
@[expose] noncomputable def maxFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ m, IsFractionalMatching G m ∧ matchingWeight G w m = c}

/-- Maximum integral matching weight `M_G` (§2.1). -/
@[expose] noncomputable def maxIntegralMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ M, IsMatchingSet G M ∧ ∑ e ∈ M, w e = c}

/-- Supremum representation of `maxIntegralMatching`. -/
theorem maxIntegralMatching_eq_sSup (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    maxIntegralMatching G w = sSup {c : ℝ | ∃ M, IsMatchingSet G M ∧ ∑ e ∈ M, w e = c} := rfl

/-- The zero function is a fractional matching. -/
theorem isFractionalMatching_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFractionalMatching G 0 :=
  ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => rfl, fun _ => by simp⟩

/-- The empty edge set is a matching set. -/
theorem isMatchingSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsMatchingSet G ∅ :=
  ⟨empty_subset _, fun _ h => absurd h (notMem_empty _)⟩

/-- Every subset of a matching set is a matching set. -/
theorem IsMatchingSet.subset {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) (hsub : M' ⊆ M) : IsMatchingSet G M' :=
  ⟨hsub.trans hM.1, fun e₁ h₁ e₂ h₂ hne v => hM.2 e₁ (hsub h₁) e₂ (hsub h₂) hne v⟩

/-- Indicator function of a matching edge set. -/
@[expose] def matchingIndicator [DecidableEq V] (M : Finset (Sym2 V)) (e : Sym2 V) : ℝ :=
  if e ∈ M then 1 else 0

omit [Fintype V] in
/-- Branch evaluation of `matchingIndicator`. -/
theorem matchingIndicator_eq_ite [DecidableEq V] (M : Finset (Sym2 V)) (e : Sym2 V) :
    matchingIndicator M e = if e ∈ M then 1 else 0 := rfl

/-- The indicator of a matching set `M` is an integral matching. -/
theorem isIntegralMatching_matchingIndicator [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    IsIntegralMatching G (matchingIndicator M) := by
  refine ⟨⟨fun e _ => ?_, fun e he => ?_, fun v => ?_⟩, fun e _ => ?_⟩
  · unfold matchingIndicator
    split_ifs <;> norm_num
  · unfold matchingIndicator
    exact ite_eq_right (fun h => he (hM.1 h))
  · by_cases hv : ∃ u ∈ G.neighborFinset v, s(v, u) ∈ M
    · obtain ⟨u₀, hu₀, hmem₀⟩ := hv
      rw [Finset.sum_eq_single u₀]
      · simp [matchingIndicator, hmem₀]
      · intro u _ hne
        unfold matchingIndicator
        refine ite_eq_right ?_
        intro hmem
        have hne_e : s(v, u) ≠ s(v, u₀) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hne h
          · exact ((G.mem_neighborFinset v u₀).mp hu₀).ne h
        exact hM.2 s(v, u) hmem s(v, u₀) hmem₀ hne_e v
          ⟨Sym2.mem_mk_left v u, Sym2.mem_mk_left v u₀⟩
      · intro h; exact absurd hu₀ h
    · push Not at hv
      have hzero : ∀ u ∈ G.neighborFinset v, matchingIndicator M s(v, u) = 0 := fun u hu => by
        simp [matchingIndicator, hv u hu]
      rw [Finset.sum_eq_zero hzero]
      exact zero_le_one
  · unfold matchingIndicator
    split_ifs <;> simp

/-- Matching weight of an indicator equals the sum over `M`. -/
theorem matchingWeight_matchingIndicator [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    matchingWeight G w (matchingIndicator M) = ∑ e ∈ M, w e := by
  unfold matchingWeight matchingIndicator
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hfilt : G.edgeFinset.filter (· ∈ M) = M := by
    ext e
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun h => hM.1 h
  rw [hfilt]

/-- The support of an integral matching is a matching edge set. -/
theorem isMatchingSet_support_of_isIntegralMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : Sym2 V → ℝ} (hm : IsIntegralMatching G m) :
    IsMatchingSet G (by classical exact G.edgeFinset.filter (fun e => m e = 1)) := by
  classical
  refine ⟨filter_subset _ _, fun e₁ h₁ e₂ h₂ hne v ⟨hv₁, hv₂⟩ => ?_⟩
  rw [mem_filter] at h₁ h₂
  obtain ⟨u₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨u₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
  have hu₁ : u₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v u₁).mpr (G.mem_edgeFinset.mp h₁.1)
  have hu₂ : u₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v u₂).mpr (G.mem_edgeFinset.mp h₂.1)
  have hne_u : u₁ ≠ u₂ := fun h => hne (by rw [h])
  have hsum := hm.1.2.2 v
  have hle : m s(v, u₁) + m s(v, u₂) ≤ ∑ u ∈ G.neighborFinset v, m s(v, u) := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc m s(v, u₁) + m s(v, u₂)
        = ∑ u ∈ ({u₁, u₂} : Finset V), m s(v, u) := by rw [sum_pair hne_u]
      _ ≤ ∑ u ∈ G.neighborFinset v, m s(v, u) :=
          sum_le_sum_of_subset_of_nonneg hsub fun u hu _ =>
            (hm.1.1 s(v, u) (G.mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp hu))).1
  linarith [h₁.2, h₂.2]

/-- The fractional matching polytope is compact. -/
private theorem isCompact_isFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact {m : Sym2 V → ℝ | IsFractionalMatching G m} := by
  have hsub : {m : Sym2 V → ℝ | IsFractionalMatching G m} ⊆
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro m hm e _
    by_cases he : e ∈ G.edgeFinset
    · exact hm.1 e he
    · rw [hm.2.1 e he]; exact ⟨le_rfl, zero_le_one⟩
  refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {m : Sym2 V → ℝ | ∀ e ∈ G.edgeFinset, 0 ≤ m e ∧ m e ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun e _ =>
      (isClosed_le continuous_const (continuous_apply e)).inter
        (isClosed_le (continuous_apply e) continuous_const)
  have h2 : IsClosed {m : Sym2 V → ℝ | ∀ e ∉ G.edgeFinset, m e = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply e : Continuous fun m : Sym2 V → ℝ => m e) continuous_const
  have h3 : IsClosed {m : Sym2 V → ℝ | ∀ v : V, ∑ u ∈ G.neighborFinset v, m s(v, u) ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v =>
      isClosed_le (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- An optimal fractional matching attaining `maxFractionalMatching G w` always exists. -/
theorem exists_maxFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ m, IsFractionalMatching G m ∧ matchingWeight G w m = maxFractionalMatching G w := by
  have hne : {m : Sym2 V → ℝ | IsFractionalMatching G m}.Nonempty :=
    ⟨0, isFractionalMatching_zero G⟩
  have hcont : ContinuousOn (matchingWeight G w) {m | IsFractionalMatching G m} :=
    (show Continuous (matchingWeight G w) by unfold matchingWeight; fun_prop).continuousOn
  obtain ⟨m, hm, hmax⟩ := (isCompact_isFractionalMatching G).exists_isMaxOn hne hcont
  refine ⟨m, hm, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨m, hm, rfl⟩
    exact ⟨matchingWeight G w m, by rintro _ ⟨m', hm', rfl⟩; exact hmax hm'⟩
  · refine csSup_le ⟨matchingWeight G w m, m, hm, rfl⟩ ?_
    rintro _ ⟨m', hm', rfl⟩
    exact hmax hm'

/-- Every fractional matching has weight at most `maxFractionalMatching G w`. -/
theorem matchingWeight_le_maxFractionalMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {m : Sym2 V → ℝ} (hm : IsFractionalMatching G m) :
    matchingWeight G w m ≤ maxFractionalMatching G w := by
  have hcont : ContinuousOn (matchingWeight G w) {x | IsFractionalMatching G x} :=
    (show Continuous (matchingWeight G w) by unfold matchingWeight; fun_prop).continuousOn
  obtain ⟨m₀, hm₀, hmax⟩ :=
    (isCompact_isFractionalMatching G).exists_isMaxOn ⟨0, isFractionalMatching_zero G⟩ hcont
  refine le_csSup ?_ ⟨m, hm, rfl⟩
  exact ⟨matchingWeight G w m₀, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩

/-- An optimal integral matching attaining `maxIntegralMatching G w` always exists. -/
theorem exists_maxIntegralMatching (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ M, IsMatchingSet G M ∧ ∑ e ∈ M, w e = maxIntegralMatching G w := by
  classical
  let S : Finset (Finset (Sym2 V)) := G.edgeFinset.powerset.filter (IsMatchingSet G)
  have hne : S.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    isMatchingSet_empty G⟩⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S (fun M => ∑ e ∈ M, w e) hne
  have hM : IsMatchingSet G M := (mem_filter.mp hMS).2
  have hmem : ∀ M', IsMatchingSet G M' → M' ∈ S := fun M' hM' =>
    mem_filter.mpr ⟨mem_powerset.mpr hM'.1, hM'⟩
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨M, hM, rfl⟩
    exact ⟨∑ e ∈ M, w e, by rintro _ ⟨M', hM', rfl⟩; exact hmax M' (hmem M' hM')⟩
  · refine csSup_le ⟨∑ e ∈ M, w e, M, hM, rfl⟩ ?_
    rintro _ ⟨M', hM', rfl⟩
    exact hmax M' (hmem M' hM')

/-- Every matching edge set has weight at most `maxIntegralMatching G w`. -/
theorem sum_le_maxIntegralMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    ∑ e ∈ M, w e ≤ maxIntegralMatching G w := by
  classical
  have hbdd : BddAbove {c : ℝ | ∃ M', IsMatchingSet G M' ∧ ∑ e ∈ M', w e = c} := by
    refine ⟨(G.edgeFinset.powerset.image (fun M' => ∑ e ∈ M', w e)).sup'
      (Finset.Nonempty.image ⟨∅, mem_powerset.mpr (empty_subset _)⟩ _) id, ?_⟩
    rintro _ ⟨M', hM', rfl⟩
    exact Finset.le_sup' (f := id)
      (Finset.mem_image_of_mem (fun M' => ∑ e ∈ M', w e) (mem_powerset.mpr hM'.1))
  exact le_csSup hbdd ⟨M, hM, rfl⟩

/-- `maxIntegralMatching G w` is nonnegative. -/
theorem maxIntegralMatching_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    0 ≤ maxIntegralMatching G w := by
  simpa using sum_le_maxIntegralMatching w (isMatchingSet_empty G)

/-- `maxFractionalMatching G w` is nonnegative. -/
theorem maxFractionalMatching_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    0 ≤ maxFractionalMatching G w := by
  have h := matchingWeight_le_maxFractionalMatching w (isFractionalMatching_zero G)
  simpa [matchingWeight] using h

/-- `maxIntegralMatching G w ≤ maxFractionalMatching G w`. -/
theorem maxIntegralMatching_le_maxFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : maxIntegralMatching G w ≤ maxFractionalMatching G w := by
  classical
  obtain ⟨M, hM, hMeq⟩ := exists_maxIntegralMatching G w
  rw [← hMeq, ← matchingWeight_matchingIndicator w hM]
  exact matchingWeight_le_maxFractionalMatching w (isIntegralMatching_matchingIndicator hM).1

end Matchings

/-! ### Section 2: Single-Qubit Pauli Matrices and Bloch Vectors -/

section SingleQubit

/-- Single-qubit Pauli `X` matrix (`TauCeti.pauli (Pi.single 0 1)`). -/
@[expose] def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 0 1)

/-- Single-qubit Pauli `Y` matrix (`TauCeti.pauli (Pi.single 1 1)`). -/
@[expose] def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 1 1)

/-- Single-qubit Pauli `Z` matrix (`TauCeti.pauli (Pi.single 2 1)`). -/
@[expose] def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single 2 1)

/-- Characterization of `pauliX` via `TauCeti.pauli`. -/
theorem pauliX_eq_tauCeti : pauliX = TauCeti.pauli (Pi.single 0 1) := rfl

/-- Characterization of `pauliY` via `TauCeti.pauli`. -/
theorem pauliY_eq_tauCeti : pauliY = TauCeti.pauli (Pi.single 1 1) := rfl

/-- Characterization of `pauliZ` via `TauCeti.pauli`. -/
theorem pauliZ_eq_tauCeti : pauliZ = TauCeti.pauli (Pi.single 2 1) := rfl

/-- The **Bloch vector** `B(ρ) ∈ ℝ³` of a `2 × 2` matrix `ρ`, defined by
`B(ρ)_k = Re Tr(ρ σ_k)` (§2.2). -/
@[expose] noncomputable def blochVector (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  fun k => ((ρ * TauCeti.pauli (Pi.single k 1)).trace).re

/-- Explicit expansion `TauCeti.pauli x = x 0 • X + x 1 • Y + x 2 • Z`. -/
theorem pauli_eq_sum (x : Fin 3 → ℝ) :
    TauCeti.pauli x =
      (x 0 : ℂ) • pauliX + (x 1 : ℂ) • pauliY + (x 2 : ℂ) • pauliZ := by
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, LinearMap.map_smul, pauliX, pauliY, pauliZ]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := TauCeti.isHermitian_pauli _

/-- `pauliY` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := TauCeti.isHermitian_pauli _

/-- `pauliZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := TauCeti.isHermitian_pauli _

/-- `X^2 = I`. -/
@[simp] theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  simp [pauliX, TauCeti.pauli_mul_self]

/-- `Y^2 = I`. -/
@[simp] theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  simp [pauliY, TauCeti.pauli_mul_self]

/-- `Z^2 = I`. -/
@[simp] theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  simp [pauliZ, TauCeti.pauli_mul_self]

/-- `X * Y = i Z`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Y * X = -i Z`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = (-I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Y * Z = i X`. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Z * Y = -i X`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = (-I) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Z * X = i Y`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- `X * Z = -i Y`. -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- A 1-qubit density matrix built from a Bloch vector `b ∈ ℝ³`: `(1 / 2) • (1 + pauli b)`. -/
@[expose] noncomputable def blochDensity (b : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli b)

/-- Pauli expansion of `blochDensity b`. -/
theorem blochDensity_eq_pauli (b : Fin 3 → ℝ) :
    blochDensity b = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli b) := rfl

/-- The Bloch vector of `blochDensity b` is `b`. -/
@[simp] theorem blochVector_blochDensity (b : Fin 3 → ℝ) :
    blochVector (blochDensity b) = b := by
  ext k
  simp only [blochVector, blochDensity, smul_mul_assoc, add_mul, one_mul, trace_smul, trace_add,
    TauCeti.trace_pauli, zero_add, TauCeti.trace_pauli_mul_pauli, smul_eq_mul]
  have hmul : (2 : ℂ)⁻¹ * (2 * ((b ⬝ᵥ Pi.single k 1 : ℝ) : ℂ)) =
      ((b ⬝ᵥ Pi.single k 1 : ℝ) : ℂ) := by ring
  rw [hmul, Complex.ofReal_re]
  fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]

/-- Every Hermitian trace-1 `2 × 2` matrix equals `blochDensity (blochVector ρ)`. -/
theorem eq_blochDensity_of_isHermitian_trace_one {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = blochDensity (blochVector ρ) := by
  have hA : ((2 : ℂ) • ρ - 1).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hH.eq]
    simp
  have htrA : ((2 : ℂ) • ρ - 1).trace = 0 := by
    simp [trace_sub, trace_smul, htr, trace_one]
  set b := TauCeti.pauliCoord ((2 : ℂ) • ρ - 1)
  have hpauli : TauCeti.pauli b = (2 : ℂ) • ρ - 1 := TauCeti.pauli_pauliCoord hA htrA
  have hρ : ρ = blochDensity b := by
    unfold blochDensity
    rw [hpauli]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hb : blochVector ρ = b := by rw [hρ, blochVector_blochDensity]
  rw [hb]
  exact hρ

/-- Every 1-qubit density matrix equals `(1/2)(I + B(ρ) · σ)` (§2.2). -/
theorem eq_bloch_of_isDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ρ = blochDensity (blochVector ρ) :=
  eq_blochDensity_of_isHermitian_trace_one hρ.posSemidef.isHermitian hρ.trace_eq_one

/-- `blochDensity b` is Hermitian. -/
theorem isHermitian_blochDensity (b : Fin 3 → ℝ) : (blochDensity b).IsHermitian := by
  rw [blochDensity, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    (TauCeti.isHermitian_pauli b).eq]
  simp

/-- `blochDensity b` has trace `1`. -/
@[simp] theorem trace_blochDensity (b : Fin 3 → ℝ) : (blochDensity b).trace = 1 := by
  simp [blochDensity, trace_smul, trace_add, trace_one, TauCeti.trace_pauli]

/-- Determinant of `blochDensity b` is `(1 - b · b) / 4`. -/
theorem det_blochDensity (b : Fin 3 → ℝ) :
    (blochDensity b).det = (((1 - b ⬝ᵥ b) / 4 : ℝ) : ℂ) := by
  rw [det_fin_two]
  simp only [blochDensity, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    TauCeti.pauli_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, dotProduct, Fin.sum_univ_three]
  push_cast
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination ((b 1 : ℂ) ^ 2 / 4) * hI

/-- `blochDensity b` is a density matrix if and only if `b ⬝ᵥ b ≤ 1`. -/
theorem isDensityMatrix_blochDensity_iff (b : Fin 3 → ℝ) :
    Cslib.Quantum.IsDensityMatrix (blochDensity b) ↔ b ⬝ᵥ b ≤ 1 := by
  constructor
  · intro h
    have hdet : 0 ≤ (blochDensity b).det :=
      (Matrix.IsHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg
        (isHermitian_blochDensity b)).mp h.posSemidef |>.2
    rw [det_blochDensity] at hdet
    have hre : 0 ≤ (1 - b ⬝ᵥ b) / 4 := by
      simpa using (Complex.le_def.mp hdet).1
    linarith
  · intro hb
    refine ⟨(Matrix.IsHermitian.posSemidef_iff_trace_nonneg_and_det_nonneg
      (isHermitian_blochDensity b)).mpr ⟨?_, ?_⟩, trace_blochDensity b⟩
    · rw [trace_blochDensity]; exact zero_le_one
    · rw [det_blochDensity]
      exact Complex.le_def.mpr ⟨by simp; linarith, by simp⟩

/-- `blochDensity b` is a density matrix when `b ⬝ᵥ b ≤ 1`. -/
theorem isDensityMatrix_of_blochVector {b : Fin 3 → ℝ} (hb : b ⬝ᵥ b ≤ 1) :
    Cslib.Quantum.IsDensityMatrix (blochDensity b) :=
  (isDensityMatrix_blochDensity_iff b).mpr hb

/-- Every 1-qubit density matrix has `B(ρ) · B(ρ) ≤ 1`. -/
theorem blochVector_dotProduct_le_one {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    blochVector ρ ⬝ᵥ blochVector ρ ≤ 1 := by
  have h := hρ
  rw [eq_bloch_of_isDensityMatrix hρ] at h
  exact (isDensityMatrix_blochDensity_iff _).mp h

/-- Pure 1-qubit states have unit Bloch vectors (`B(ρ) · B(ρ) = 1`, §2.2). -/
theorem blochVector_dotProduct_eq_one_of_pureState {ψ : EuclideanSpace ℂ (Fin 2)}
    (hψ : ‖ψ‖ = 1) :
    blochVector (Cslib.Quantum.pureState ψ) ⬝ᵥ blochVector (Cslib.Quantum.pureState ψ) = 1 := by
  have hρ : Cslib.Quantum.IsDensityMatrix (Cslib.Quantum.pureState ψ) :=
    Cslib.Quantum.isDensityMatrix_pureState hψ
  have hdet0 : (Cslib.Quantum.pureState ψ).det = 0 := by
    simp only [det_fin_two, Cslib.Quantum.pureState_apply]
    ring
  rw [eq_bloch_of_isDensityMatrix hρ, det_blochDensity] at hdet0
  have hre : (1 - blochVector (Cslib.Quantum.pureState ψ) ⬝ᵥ
      blochVector (Cslib.Quantum.pureState ψ)) / 4 = 0 := by
    exact_mod_cast hdet0
  linarith

/-- Every unit vector `b ∈ S²` is the Bloch vector of a 1-qubit pure state `|ψ⟩⟨ψ|`. -/
theorem exists_pureState_of_blochVector {b : Fin 3 → ℝ} (hb : b ⬝ᵥ b = 1) :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ‖ψ‖ = 1 ∧ Cslib.Quantum.pureState ψ = blochDensity b := by
  have hnorm : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hb
  by_cases hpos : b 2 = -1
  · let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hψ_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ψ]
    have hψ : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
    have hb0 : b 0 = 0 := by nlinarith
    have hb1 : b 1 = 0 := by nlinarith
    refine ⟨ψ, hψ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ψ, Cslib.Quantum.pureState_apply, blochDensity, TauCeti.pauli_apply,
        hpos, hb0, hb1]
    norm_num
  · have h1pb2 : 0 < 1 + b 2 := lt_of_le_of_ne (by nlinarith) (fun h => hpos (by linarith))
    set r : ℝ := Real.sqrt ((1 + b 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (1 + b 2) / 2 := Real.sq_sqrt (by positivity)
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    let ψ : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(r : ℂ), ((b 0 : ℂ) + (b 1 : ℂ) * I) / (2 * r)]
    have hψ_sq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_div, norm_mul,
        Complex.norm_ofNat]
      have hnum : ‖(b 0 : ℂ) + (b 1 : ℂ) * I‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [div_pow, mul_pow, hnum]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq, hnorm]
    have hψ : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
    have hψ0 : ψ.ofLp 0 = (r : ℂ) := rfl
    have hψ1 : ψ.ofLp 1 = ((b 0 : ℂ) + (b 1 : ℂ) * I) / (2 * r) := rfl
    refine ⟨ψ, hψ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Cslib.Quantum.pureState_apply, hψ0, hψ1,
        blochDensity, TauCeti.pauli_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_div₀, map_add, map_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    · have h : (r : ℂ) * (r : ℂ) = (((1 + b 2) / 2 : ℝ) : ℂ) := by
        exact_mod_cast (show r * r = (1 + b 2) / 2 by rw [← sq, hr_sq])
      rw [h]; push_cast; ring
    · field_simp [hr_ne]; ring
    · field_simp [hr_ne]; ring
    · have h : (r : ℂ) ^ 2 = (1 + (b 2 : ℂ)) / 2 := by
        have h' : (r : ℂ) ^ 2 = (((1 + b 2) / 2 : ℝ) : ℂ) := by exact_mod_cast hr_sq
        push_cast at h'
        exact h'
      have hnormC : (b 0 : ℂ) ^ 2 + (b 1 : ℂ) ^ 2 + (b 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hnorm
      field_simp [hr_ne]
      have hI : I * I = -1 := Complex.I_mul_I
      linear_combination hnormC - (b 1 : ℂ) ^ 2 * hI - 2 * (1 - (b 2 : ℂ)) * h

end SingleQubit

/-! ### Section 3: Two-Qubit States and Local Hamiltonian Terms -/

section TwoQubit

/-- The 2-qubit **singlet state** `|ψ₋⟩ = (|01⟩ - |10⟩) / √2` (§1, §2.2). -/
noncomputable def singletKet : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (0, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
    | (1, 0) => -((Real.sqrt 2)⁻¹ : ℝ)
    | _ => 0

/-- The 2-qubit **EPR (Bell) state** `|φ₊⟩ = (|00⟩ + |11⟩) / √2` (§1, §2.2). -/
noncomputable def eprKet : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (0, 0) => ((Real.sqrt 2)⁻¹ : ℝ)
    | (1, 1) => ((Real.sqrt 2)⁻¹ : ℝ)
    | _ => 0

/-- `‖|ψ₋⟩‖ = 1`. -/
theorem norm_singletKet : ‖singletKet‖ = 1 := by
  have hsq : ‖singletKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, singletKet, WithLp.ofLp_toLp,
      norm_zero, zero_pow two_ne_zero, zero_add, add_zero, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg singletKet]

/-- `‖|φ₊⟩‖ = 1`. -/
theorem norm_eprKet : ‖eprKet‖ = 1 := by
  have hsq : ‖eprKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, eprKet, WithLp.ofLp_toLp,
      norm_zero, zero_pow two_ne_zero, zero_add, add_zero, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg eprKet]

/-- The 2-qubit **Quantum MaxCut** local term
`h^{QMC} = (1 / 2)(I ⊗ I - X ⊗ X - Y ⊗ Y - Z ⊗ Z)` (§1). -/
@[expose] noncomputable def hQMC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 -
    pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ)

/-- Pauli Kronecker expansion of `hQMC`. -/
theorem hQMC_eq_pauli_kronecker :
    hQMC = ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 -
      pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ) := rfl

/-- The 2-qubit **EPR** local term
`h^{EPR} = (1 / 2)(I ⊗ I + X ⊗ X - Y ⊗ Y + Z ⊗ Z)` (§1). -/
@[expose] noncomputable def hEPR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
    pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)

/-- `h^{QMC} = 2 |ψ₋⟩⟨ψ₋|` (§1). -/
theorem hQMC_eq_two_smul_pureState_singlet :
    hQMC = (2 : ℂ) • Cslib.Quantum.pureState singletKet := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hQMC, Cslib.Quantum.pureState_apply, singletKet, pauliX, pauliY, pauliZ,
      TauCeti.pauli_apply, ← sq, h2] <;> ring

/-- `h^{EPR} = 2 |φ₊⟩⟨φ₊|` (§1). -/
theorem hEPR_eq_two_smul_pureState_epr :
    hEPR = (2 : ℂ) • Cslib.Quantum.pureState eprKet := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [hEPR, Cslib.Quantum.pureState_apply, eprKet, pauliX, pauliY, pauliZ,
      TauCeti.pauli_apply, ← sq, h2] <;> ring

/-- `h^{QMC}` is positive semidefinite. -/
theorem hQMC_posSemidef : hQMC.PosSemidef := by
  rw [hQMC_eq_two_smul_pureState_singlet]
  have h : (2 : ℂ) • Cslib.Quantum.pureState singletKet =
      (2 : ℝ) • Cslib.Quantum.pureState singletKet := by
    ext i j; simp [Complex.real_smul]
  rw [h]
  exact (Cslib.Quantum.posSemidef_pureState singletKet).smul (by norm_num : (0 : ℝ) ≤ 2)

/-- `h^{EPR}` is positive semidefinite. -/
theorem hEPR_posSemidef : hEPR.PosSemidef := by
  rw [hEPR_eq_two_smul_pureState_epr]
  have h : (2 : ℂ) • Cslib.Quantum.pureState eprKet =
      (2 : ℝ) • Cslib.Quantum.pureState eprKet := by
    ext i j; simp [Complex.real_smul]
  rw [h]
  exact (Cslib.Quantum.posSemidef_pureState eprKet).smul (by norm_num : (0 : ℝ) ≤ 2)

/-- `h^{QMC}` is invariant under swapping the two qubits. -/
theorem hQMC_swap (a b c d : Fin 2) : hQMC (b, a) (d, c) = hQMC (a, b) (c, d) := by
  rw [hQMC_eq_two_smul_pureState_singlet]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Cslib.Quantum.pureState_apply, singletKet]

/-- `h^{EPR}` is invariant under swapping the two qubits. -/
theorem hEPR_swap (a b c d : Fin 2) : hEPR (b, a) (d, c) = hEPR (a, b) (c, d) := by
  rw [hEPR_eq_two_smul_pureState_epr]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Cslib.Quantum.pureState_apply, eprKet]

end TwoQubit

/-! ### Section 4: Multi-Qubit Embeddings, Hamiltonians, and Maximum Eigenvalue -/

section MultiQubit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Embed a 1-qubit operator `A` on qubit `i ∈ V` into `M_{2^V}(ℂ)`. -/
@[expose] def embed1 (i : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun σ τ => if ∀ v, v ≠ i → σ v = τ v then A (σ i) (τ i) else 0

/-- Matrix entry formula for `embed1`. -/
theorem embed1_entry (i : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (σ τ : V → Fin 2) :
    embed1 i A σ τ = if ∀ v, v ≠ i → σ v = τ v then A (σ i) (τ i) else 0 := rfl

/-- Embed a 2-qubit operator `B` on distinct qubits `(i, j)` into `M_{2^V}(ℂ)`. -/
@[expose] def embed2 {i j : V} (_hij : i ≠ j) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun σ τ => if ∀ v, v ≠ i → v ≠ j → σ v = τ v then B (σ i, σ j) (τ i, τ j) else 0

/-- Matrix entry formula for `embed2`. -/
theorem embed2_entry {i j : V} (hij : i ≠ j) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (σ τ : V → Fin 2) :
    embed2 hij B σ τ =
      if ∀ v, v ≠ i → v ≠ j → σ v = τ v then B (σ i, σ j) (τ i, τ j) else 0 := rfl

@[simp] theorem embed1_one (i : V) :
    embed1 i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext σ τ
  simp only [embed1, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · split_ifs with h1 h2
    · exfalso; apply h; funext v
      by_cases hv : v = i
      · subst hv; exact h2
      · exact h1 v hv
    · rfl
    · rfl

@[simp] theorem embed1_zero (i : V) :
    embed1 i (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext σ τ; simp [embed1]

theorem embed1_add (i : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 i (A + B) = embed1 i A + embed1 i B := by
  ext σ τ; simp only [embed1, Matrix.add_apply]; split_ifs <;> simp

theorem embed1_sub (i : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 i (A - B) = embed1 i A - embed1 i B := by
  ext σ τ; simp only [embed1, Matrix.sub_apply]; split_ifs <;> simp

theorem embed1_smul (i : V) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 i (c • A) = c • embed1 i A := by
  ext σ τ; simp only [embed1, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem embed1_mul (i : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 i (A * B) = embed1 i A * embed1 i B := by
  ext σ τ
  simp only [embed1, Matrix.mul_apply]
  by_cases h : ∀ v, v ≠ i → σ v = τ v
  · rw [ite_eq_left h]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun k : Fin 2 => Function.update σ i k))
      (subset_univ _)]
    · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => by simpa using congrFun heq i)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ v, v ≠ i → σ v = Function.update σ i k v := fun v hv => by
        simp [Function.update_of_ne hv]
      have h2 : ∀ v, v ≠ i → Function.update σ i k v = τ v := fun v hv => by
        rw [Function.update_of_ne hv]; exact h v hv
      rw [ite_eq_left h1, ite_eq_left h2, Function.update_self]
    · intro ρ _ hnot
      have hne : ¬∀ v, v ≠ i → σ v = ρ v := by
        intro heq
        apply hnot
        refine mem_image.mpr ⟨ρ i, mem_univ _, ?_⟩
        funext v
        by_cases hv : v = i
        · subst hv; simp
        · rw [Function.update_of_ne hv]; exact heq v hv
      simp [hne]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ v, v ≠ i → σ v = ρ v
    · have h2 : ¬∀ v, v ≠ i → ρ v = τ v := fun h2 => h fun v hv => (h1 v hv).trans (h2 v hv)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem embed1_conjTranspose (i : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (embed1 i A)ᴴ = embed1 i Aᴴ := by
  ext σ τ
  simp only [conjTranspose_apply, embed1]
  by_cases h : ∀ v, v ≠ i → σ v = τ v
  · have h' : ∀ v, v ≠ i → τ v = σ v := fun v hv => (h v hv).symm
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∀ v, v ≠ i → τ v = σ v := fun h' => h fun v hv => (h' v hv).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

theorem embed1_mul_embed1_eq_embed2 {i j : V} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embed1 i A * embed1 j B = embed2 hij (A ⊗ₖ B) := by
  ext σ τ
  simp only [embed1, embed2, Matrix.mul_apply, kroneckerMap_apply]
  by_cases h : ∀ v, v ≠ i → v ≠ j → σ v = τ v
  · rw [ite_eq_left h]
    let ρ₀ : V → Fin 2 := Function.update σ i (τ i)
    rw [Finset.sum_eq_single ρ₀]
    · have h1 : ∀ v, v ≠ i → σ v = ρ₀ v := fun v hv => by simp [ρ₀, Function.update_of_ne hv]
      have h2 : ∀ v, v ≠ j → ρ₀ v = τ v := fun v hv => by
        by_cases hvi : v = i
        · subst hvi; simp [ρ₀]
        · rw [show ρ₀ v = σ v by simp [ρ₀, Function.update_of_ne hvi]]; exact h v hvi hv
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [ρ₀, Function.update_of_ne hij.symm]
    · intro ρ _ hne
      by_cases h1 : ∀ v, v ≠ i → σ v = ρ v
      · have h2 : ¬∀ v, v ≠ j → ρ v = τ v := by
          intro h2
          apply hne; funext v
          by_cases hvi : v = i
          · rw [hvi]; simp [ρ₀, h2 i hij]
          · rw [show ρ₀ v = σ v by simp [ρ₀, Function.update_of_ne hvi]]
            exact (h1 v hvi).symm
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hmem; exact absurd (mem_univ _) hmem
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ v, v ≠ i → σ v = ρ v
    · have h2 : ¬∀ v, v ≠ j → ρ v = τ v := fun h2 =>
        h fun v hvi hvj => (h1 v hvi).trans (h2 v hvj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Single-qubit operators on distinct sites commute. -/
theorem commute_embed1 {i j : V} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (embed1 i A) (embed1 j B) := by
  rw [Commute, SemiconjBy, embed1_mul_embed1_eq_embed2 hij,
    embed1_mul_embed1_eq_embed2 hij.symm]
  ext σ τ
  simp only [embed2, kroneckerMap_apply]
  by_cases h : ∀ v, v ≠ i → v ≠ j → σ v = τ v
  · have h' : ∀ v, v ≠ j → v ≠ i → σ v = τ v := fun v hvj hvi => h v hvi hvj
    rw [ite_eq_left h, ite_eq_left h', mul_comm]
  · have h' : ¬∀ v, v ≠ j → v ≠ i → σ v = τ v := fun h' => h fun v hvi hvj => h' v hvj hvi
    rw [ite_eq_right h, ite_eq_right h']

theorem embed2_add {i j : V} (hij : i ≠ j) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 hij (A + B) = embed2 hij A + embed2 hij B := by
  ext σ τ; simp only [embed2, Matrix.add_apply]; split_ifs <;> simp

theorem embed2_sub {i j : V} (hij : i ≠ j) (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 hij (A - B) = embed2 hij A - embed2 hij B := by
  ext σ τ; simp only [embed2, Matrix.sub_apply]; split_ifs <;> simp

theorem embed2_smul {i j : V} (hij : i ≠ j) (c : ℂ)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    embed2 hij (c • A) = c • embed2 hij A := by
  ext σ τ; simp only [embed2, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp] theorem embed2_one {i j : V} (hij : i ≠ j) :
    embed2 hij (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 1 := by
  rw [← one_kronecker_one, ← embed1_mul_embed1_eq_embed2 hij, embed1_one, embed1_one, mul_one]

/-- `embed2 hij` preserves positive semidefiniteness. -/
theorem embed2_posSemidef {i j : V} (hij : i ≠ j)
    {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hB : B.PosSemidef) :
    (embed2 hij B).PosSemidef := by
  let e : (V → Fin 2) ≃ (Fin 2 × Fin 2) × ({v : V // v ≠ i ∧ v ≠ j} → Fin 2) :=
    { toFun := fun σ => ((σ i, σ j), fun v => σ v.1)
      invFun := fun p v =>
        if hvi : v = i then p.1.1 else if hvj : v = j then p.1.2 else p.2 ⟨v, hvi, hvj⟩
      left_inv := fun σ => by
        funext v
        by_cases hvi : v = i
        · subst hvi; simp
        · by_cases hvj : v = j
          · subst hvj; simp [hvi]
          · simp [hvi, hvj]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun v => ?_)
        · simp
        · simp [hij.symm]
        · simp [v.2.1, v.2.2] }
  have hsub : embed2 hij B =
      (B ⊗ₖ (1 : Matrix ({v : V // v ≠ i ∧ v ≠ j} → Fin 2) _ ℂ)).submatrix e e := by
    ext σ τ
    simp only [embed2, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, e,
      Equiv.coe_fn_mk]
    have hiff : (∀ v : V, v ≠ i → v ≠ j → σ v = τ v) ↔
        (fun v : {v : V // v ≠ i ∧ v ≠ j} => σ v.1) = (fun v => τ v.1) := by
      constructor
      · intro h; funext v; exact h v.1 v.2.1 v.2.2
      · intro h v hvi hvj; exact congrFun h ⟨v, hvi, hvj⟩
    by_cases h : ∀ v : V, v ≠ i → v ≠ j → σ v = τ v
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [hsub]
  exact (hB.kronecker Matrix.PosSemidef.one).submatrix e

/-- `embed2 hij` preserves Hermiticity. -/
theorem embed2_isHermitian {i j : V} (hij : i ≠ j)
    {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hB : B.IsHermitian) :
    (embed2 hij B).IsHermitian := by
  ext σ τ
  simp only [conjTranspose_apply, embed2]
  by_cases h : ∀ v, v ≠ i → v ≠ j → σ v = τ v
  · have h' : ∀ v, v ≠ i → v ≠ j → τ v = σ v := fun v hvi hvj => (h v hvi hvj).symm
    rw [ite_eq_left h, ite_eq_left h']
    exact congrFun₂ hB (σ i, σ j) (τ i, τ j)
  · have h' : ¬∀ v, v ≠ i → v ≠ j → τ v = σ v := fun h' => h fun v hvi hvj => (h' v hvi hvj).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- Swap-invariant `embed2` is independent of endpoint order. -/
theorem embed2_swap {i j : V} (hij : i ≠ j) {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hswap : ∀ a b c d, B (b, a) (d, c) = B (a, b) (c, d)) :
    embed2 hij B = embed2 hij.symm B := by
  ext σ τ
  simp only [embed2]
  by_cases h : ∀ v, v ≠ i → v ≠ j → σ v = τ v
  · have h' : ∀ v, v ≠ j → v ≠ i → σ v = τ v := fun v hvj hvi => h v hvi hvj
    rw [ite_eq_left h, ite_eq_left h', hswap]
  · have h' : ¬∀ v, v ≠ j → v ≠ i → σ v = τ v := fun h' => h fun v hvi hvj => h' v hvj hvi
    rw [ite_eq_right h, ite_eq_right h']

/-- Embed a swap-invariant 2-qubit term on an unordered non-diagonal edge `e : Sym2 V`. -/
noncomputable def embedSym2 (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hswap : ∀ a b c d, B (b, a) (d, c) = B (a, b) (c, d))
    (e : Sym2 V) (_he : ¬e.IsDiag) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Sym2.lift ⟨fun i j => if hij : i ≠ j then embed2 hij B else 0, fun i j => by
    dsimp only
    by_cases hij : i ≠ j
    · rw [dite_eq_left hij, dite_eq_left hij.symm]
      exact embed2_swap hij hswap
    · have heq : i = j := not_not.mp hij
      subst heq; simp⟩ e

@[simp] theorem embedSym2_mk (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hswap : ∀ a b c d, B (b, a) (d, c) = B (a, b) (c, d))
    {i j : V} (hij : i ≠ j) :
    embedSym2 B hswap s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij) = embed2 hij B := by
  simp [embedSym2, hij]

/-- Embed `h^{QMC}` on edge `e`. -/
@[expose] noncomputable def embedQMC (e : Sym2 V) (he : ¬e.IsDiag) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedSym2 hQMC hQMC_swap e he

/-- Embed `h^{EPR}` on edge `e`. -/
@[expose] noncomputable def embedEPR (e : Sym2 V) (he : ¬e.IsDiag) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  embedSym2 hEPR hEPR_swap e he

/-- Pauli expansion of `embed2 hij hQMC`. -/
theorem embed2_hQMC_eq {i j : V} (hij : i ≠ j) :
    embed2 hij hQMC = ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) -
      embed1 i pauliX * embed1 j pauliX -
      embed1 i pauliY * embed1 j pauliY -
      embed1 i pauliZ * embed1 j pauliZ) := by
  unfold hQMC
  rw [embed2_smul, embed2_sub, embed2_sub, embed2_sub, one_kronecker_one, embed2_one,
    embed1_mul_embed1_eq_embed2 hij, embed1_mul_embed1_eq_embed2 hij,
    embed1_mul_embed1_eq_embed2 hij]

/-- Pauli expansion of `embed2 hij hEPR`. -/
theorem embed2_hEPR_eq {i j : V} (hij : i ≠ j) :
    embed2 hij hEPR = ((2 : ℂ)⁻¹) • ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) +
      embed1 i pauliX * embed1 j pauliX -
      embed1 i pauliY * embed1 j pauliY +
      embed1 i pauliZ * embed1 j pauliZ) := by
  unfold hEPR
  rw [embed2_smul, embed2_add, embed2_sub, embed2_add, one_kronecker_one, embed2_one,
    embed1_mul_embed1_eq_embed2 hij, embed1_mul_embed1_eq_embed2 hij,
    embed1_mul_embed1_eq_embed2 hij]

@[simp] theorem embedQMC_mk {i j : V} (hij : i ≠ j) :
    embedQMC s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij) = embed2 hij hQMC :=
  embedSym2_mk hQMC hQMC_swap hij

@[simp] theorem embedEPR_mk {i j : V} (hij : i ≠ j) :
    embedEPR s(i, j) (Sym2.mk_isDiag_iff.not.mpr hij) = embed2 hij hEPR :=
  embedSym2_mk hEPR hEPR_swap hij

theorem embedQMC_posSemidef (e : Sym2 V) (he : ¬e.IsDiag) :
    (embedQMC e he).PosSemidef := by
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
    rw [embedQMC_mk hij]
    exact embed2_posSemidef hij hQMC_posSemidef

theorem embedEPR_posSemidef (e : Sym2 V) (he : ¬e.IsDiag) :
    (embedEPR e he).PosSemidef := by
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp he
    rw [embedEPR_mk hij]
    exact embed2_posSemidef hij hEPR_posSemidef

/-- The `n`-qubit **Quantum MaxCut Hamiltonian** `H_G^{QMC} = ∑_{e ∈ E(G)} w_e h_e^{QMC}` (§1). -/
@[expose] noncomputable def qmcHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e ∈ G.edgeFinset.attach,
    (w e.1 : ℂ) • embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2)

/-- Edge-sum representation of `qmcHamiltonian`. -/
theorem qmcHamiltonian_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    qmcHamiltonian G w = ∑ e ∈ G.edgeFinset.attach,
      (w e.1 : ℂ) • embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) := rfl

/-- The `n`-qubit **EPR Hamiltonian** `H_G^{EPR} = ∑_{e ∈ E(G)} w_e h_e^{EPR}` (§1). -/
@[expose] noncomputable def eprHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e ∈ G.edgeFinset.attach,
    (w e.1 : ℂ) • embedEPR e.1 (G.not_isDiag_of_mem_edgeFinset e.2)

/-- Edge-sum representation of `eprHamiltonian`. -/
theorem eprHamiltonian_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    eprHamiltonian G w = ∑ e ∈ G.edgeFinset.attach,
      (w e.1 : ℂ) • embedEPR e.1 (G.not_isDiag_of_mem_edgeFinset e.2) := rfl

/-- `H_G^{QMC}` is positive semidefinite for nonnegative edge weights. -/
theorem qmcHamiltonian_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    (qmcHamiltonian G w).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun e _ => ?_
  have h : (w e.1 : ℂ) • embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) =
      w e.1 • embedQMC e.1 (G.not_isDiag_of_mem_edgeFinset e.2) := by
    ext σ τ; simp [Complex.real_smul]
  rw [h]
  exact (embedQMC_posSemidef e.1 _).smul (hw e.1 e.2)

/-- `H_G^{EPR}` is positive semidefinite for nonnegative edge weights. -/
theorem eprHamiltonian_posSemidef (G : SimpleGraph V) [DecidableRel G.Adj] {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    (eprHamiltonian G w).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun e _ => ?_
  have h : (w e.1 : ℂ) • embedEPR e.1 (G.not_isDiag_of_mem_edgeFinset e.2) =
      w e.1 • embedEPR e.1 (G.not_isDiag_of_mem_edgeFinset e.2) := by
    ext σ τ; simp [Complex.real_smul]
  rw [h]
  exact (embedEPR_posSemidef e.1 _).smul (hw e.1 e.2)

/-- `H_G^{QMC}` is Hermitian for any real edge weights. -/
theorem qmcHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (qmcHamiltonian G w).IsHermitian := by
  rw [qmcHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (embedQMC_posSemidef e.1 _).isHermitian.eq]

/-- `H_G^{EPR}` is Hermitian for any real edge weights. -/
theorem eprHamiltonian_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    (eprHamiltonian G w).IsHermitian := by
  rw [eprHamiltonian, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (embedEPR_posSemidef e.1 _).isHermitian.eq]

/-- Maximum eigenvalue `λ_max(H)` of a Hermitian matrix `H` on a finite index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) : ℝ :=
  sSup (Set.range hH.eigenvalues)

/-- Every eigenvalue of `H` is at most `maxEigenvalue H hH`. -/
theorem eigenvalues_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    hH.eigenvalues i ≤ maxEigenvalue H hH :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- `maxEigenvalue H hH ≤ c` if every eigenvalue is at most `c`. -/
theorem maxEigenvalue_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {c : ℝ} (hc : ∀ i, hH.eigenvalues i ≤ c) :
    maxEigenvalue H hH ≤ c :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hc i)

/-- `((maxEigenvalue H hH : ℂ) • 1 - H)` is positive semidefinite. -/
theorem posSemidef_maxEigenvalue_smul_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (((maxEigenvalue H hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : H = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  set lam : ℝ := maxEigenvalue H hH
  have hdiff : ((lam : ℂ) • (1 : Matrix ι ι ℂ) - H) =
      U * diagonal (fun i => ((lam - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [← hU, hspec]
    rw [← smul_mul_assoc, ← sub_mul]
    congr 1
    rw [show (lam : ℂ) • U - U * diagonal (fun i => (hH.eigenvalues i : ℂ)) =
        U * ((lam : ℂ) • (1 : Matrix ι ι ℂ) - diagonal (fun i => (hH.eigenvalues i : ℂ))) by
      rw [mul_sub, mul_smul_comm, Matrix.mul_one]]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiff]
  refine (Matrix.PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same U
  exact Complex.le_def.mpr
    ⟨by simp [sub_nonneg.mpr (eigenvalues_le_maxEigenvalue hH i), lam], by simp⟩

/-- `maxEigenvalue H hH ≤ c` iff `c • 1 - H` is positive semidefinite. -/
theorem maxEigenvalue_le_iff_posSemidef_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) :
    maxEigenvalue H hH ≤ c ↔ ((c : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
  constructor
  · intro hc
    have h1 := posSemidef_maxEigenvalue_smul_one_sub hH
    have h2 : (((c - maxEigenvalue H hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      have : (((c - maxEigenvalue H hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) =
          (c - maxEigenvalue H hH) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      rw [this]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc)
    have hsum : (c : ℂ) • (1 : Matrix ι ι ℂ) - H =
        (((c - maxEigenvalue H hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) +
          (((maxEigenvalue H hH : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H) := by
      ext i j; simp; ring
    rw [hsum]
    exact h2.add h1
  · intro hpsd
    refine maxEigenvalue_le hH fun i => ?_
    let v : ι → ℂ := ⇑(hH.eigenvectorBasis i)
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have h2 : ∑ j, star (v j) * v j = ((‖hH.eigenvectorBasis i‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      simpa [dotProduct, h1] using h2
    have hnonneg := hpsd.re_dotProduct_nonneg v
    have hval : star v ⬝ᵥ (((c : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ v) =
        ((c - hH.eigenvalues i : ℝ) : ℂ) := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hH.mulVec_eigenvectorBasis i,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm]
      simp [Complex.real_smul]
    rw [hval] at hnonneg
    simpa [RCLike.re_to_complex] using sub_nonneg.mp (by simpa using hnonneg)

/-- `Re Tr(H ρ) ≤ maxEigenvalue H hH` for every density matrix `ρ`. -/
theorem re_trace_mul_le_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((H * ρ).trace).re ≤ maxEigenvalue H hH := by
  have hpsd := posSemidef_maxEigenvalue_smul_one_sub hH
  have htr : 0 ≤ ((((maxEigenvalue H hH : ℂ) • (1 : Matrix ι ι ℂ) - H) * ρ).trace) :=
    hpsd.trace_mul_nonneg hρ.posSemidef
  have hexp : (((maxEigenvalue H hH : ℂ) • (1 : Matrix ι ι ℂ) - H) * ρ).trace =
      (maxEigenvalue H hH : ℂ) - (H * ρ).trace := by
    rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, hρ.trace_eq_one, smul_eq_mul,
      mul_one]
  rw [hexp] at htr
  have hre := (Complex.le_def.mp htr).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hre
  linarith

/-- There exists a unit vector `ψ` attaining `Re Tr(H |ψ⟩⟨ψ|) = maxEigenvalue H hH`. -/
theorem exists_pureState_trace_eq_maxEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧
      ((H * Cslib.Quantum.pureState ψ).trace).re = maxEigenvalue H hH := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  have hmax : maxEigenvalue H hH = hH.eigenvalues k :=
    le_antisymm (maxEigenvalue_le hH fun j => hk j (mem_univ j))
      (eigenvalues_le_maxEigenvalue hH k)
  refine ⟨hH.eigenvectorBasis k, hH.eigenvectorBasis.orthonormal.1 k, ?_⟩
  rw [hmax]
  have htr : (H * Cslib.Quantum.pureState (hH.eigenvectorBasis k)).trace =
      star ⇑(hH.eigenvectorBasis k) ⬝ᵥ (H *ᵥ ⇑(hH.eigenvectorBasis k)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Cslib.Quantum.pureState_apply, dotProduct, mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [htr]
  exact (hH.eigenvalues_eq k).symm

/-- `maxEigenvalue` is nonnegative for positive semidefinite matrices. -/
theorem maxEigenvalue_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.PosSemidef) : 0 ≤ maxEigenvalue H hH.isHermitian := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hH.eigenvalues_nonneg i).trans (eigenvalues_le_maxEigenvalue hH.isHermitian i)

/-- `maxEigenvalue` is subadditive on Hermitian matrices. -/
theorem maxEigenvalue_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    maxEigenvalue (A + B) (hA.add hB) ≤ maxEigenvalue A hA + maxEigenvalue B hB := by
  rw [maxEigenvalue_le_iff_posSemidef_sub]
  have h : (((maxEigenvalue A hA + maxEigenvalue B hB : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
      (A + B)) =
      (((maxEigenvalue A hA : ℝ) : ℂ) • 1 - A) +
      (((maxEigenvalue B hB : ℝ) : ℂ) • 1 - B) := by
    ext i j; simp; ring
  rw [h]
  exact (posSemidef_maxEigenvalue_smul_one_sub hA).add (posSemidef_maxEigenvalue_smul_one_sub hB)

/-- `maxEigenvalue` is invariant under unitary conjugation. -/
theorem maxEigenvalue_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    maxEigenvalue (U * H * Uᴴ) (Matrix.isHermitian_mul_mul_conjTranspose U hH) =
      maxEigenvalue H hH := by
  have hUU : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  let hHU : (U * H * Uᴴ).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose U hH
  have h1 : maxEigenvalue (U * H * Uᴴ) hHU ≤ maxEigenvalue H hH := by
    rw [maxEigenvalue_le_iff_posSemidef_sub]
    have heq : (maxEigenvalue H hH : ℂ) • (1 : Matrix ι ι ℂ) - U * H * Uᴴ =
        U * ((maxEigenvalue H hH : ℂ) • 1 - H) * Uᴴ := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hUU]
    rw [heq]
    exact (posSemidef_maxEigenvalue_smul_one_sub hH).mul_mul_conjTranspose_same U
  have h2 : maxEigenvalue H hH ≤ maxEigenvalue (U * H * Uᴴ) hHU := by
    rw [maxEigenvalue_le_iff_posSemidef_sub]
    set lam : ℝ := maxEigenvalue (U * H * Uᴴ) hHU
    have heq : (lam : ℂ) • (1 : Matrix ι ι ℂ) - H =
        Uᴴ * ((lam : ℂ) • 1 - U * H * Uᴴ) * (Uᴴ)ᴴ := by
      rw [conjTranspose_conjTranspose, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        hUU', Matrix.mul_assoc, Matrix.mul_assoc, hUU', mul_one, ← Matrix.mul_assoc, hUU', one_mul]
    rw [heq]
    exact (posSemidef_maxEigenvalue_smul_one_sub hHU).mul_mul_conjTranspose_same Uᴴ
  exact le_antisymm h1 h2

end MultiQubit

end Papers.arxiv_2504_15276
