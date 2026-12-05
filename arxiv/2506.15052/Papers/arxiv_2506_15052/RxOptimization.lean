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

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
public import Papers.arxiv_2506_15052.GraphModel
public import Papers.arxiv_2506_15052.SystemModel
public import Papers.arxiv_2506_15052.TxOptimization

import PaperLib.Analysis.Matrix.SymmetricEquation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Closed-Form Optimization of Receiver-Side Stem-Connected MiLAC Architectures

This module formalizes Section VI of Nerini and Clerckx, *"MIMO Systems Aided by Microwave Linear
Analog Computers: Capacity-Achieving Architectures with Reduced Circuit Complexity"*
(`arXiv:2506.15052v2`), together with general stem-connected receiver-side realization, end-to-end
joint Tx+Rx stem-connected MiLAC capacity achievement, and sharpness counterexamples for
Propositions 1 and 2.

## Main declarations

* `rx_scattering_eq_iff_blocks`: Linear real-coefficient block reformulation of the
  receiver-side capacity-achieving scattering equation.
* `RxNonDegenerateOn`, `RxNonDegenerate`, `rxNonDegenerateOn_canonical_iff`,
  `rxNonDegenerateOn_submatrix_iff`: Permutation-invariant and canonical non-degeneracy predicates
  for receiver-side stem-connected MiLAC optimization.
* `rxB11_22`, `rxB11_12`, `rxB11_21`, `rx_symm_compat`, `rxB11_11`, `rxB11_11_eq_svd`, `rxB11`,
  `rxJ1_mul_rxB11_12_add_rxJ2_mul_rxB11_22`, `rxJ1_mul_rxB11_11`, `rxB11_11_unique`,
  `rxB11_isSymm`, `rxB11_mem_B11SusceptanceSubmodule`, `rxJ_mul_rxB11`: Closed-form construction,
  explicit SVD formula, and uniqueness of the input-port susceptance block `B11`, together with its
  exact sign-duality identities against `txB22`.
* `rxB21`, `rxB12`, `rxB22`, `rxStemSusceptance`, `rxB22_isSymm`, `rxJ_mul_rxB12`,
  `rxR_mul_rxB11_add_rxB21`, `rxR_mul_rxB12_add_rxB22`,
  `isLosslessReciprocalSusceptance_rxStemSusceptance`,
  `scatteringOfSusceptance_rxStemSusceptance`: Full closed-form receiver-side stem-connected
  susceptance construction and optimality verification.
* `exists_rxStemSusceptance_of_isRxStemGraph`, `exists_rxStemSusceptance_of_isCenterGraphWith`,
  `rxWitnessUBar`, `exists_rxStemSusceptance_witness`: General stem-connected receiver-side
  realization for arbitrary central input-port subsets `S_in` of cardinality `N_S - 1` (and center
  graphs of size `2 * N_S - 1` containing all output ports) and a `3 × 2` non-vacuity witness.
* `exists_stem_milac_achieving_mimoCapacity`, `witnessUnitary3`,
  `exists_stem_milac_achieving_mimoCapacity_witness`: End-to-end theorem showing that any MIMO
  channel `H` whose truncated singular vectors satisfy the generic imaginary-part non-degeneracy
  conditions achieves full MIMO capacity `mimoCapacity` using stem-connected Tx and Rx MiLACs,
  together with a concrete `3 × 3` (`N_S = 2`) witness.
* `not_isTxCapacityAchieving`, `not_isRxCapacityAchieving`, `realSemiUnitaryWitness`,
  `not_isTxCapacityAchieving_canonicalTxStemGraph`,
  `not_isRxCapacityAchieving_canonicalRxStemGraph`: Counterexamples showing that Propositions 1
  and 2 fail for every graph `G` whenever `1 ≤ N_S ≤ N_T` (resp. `1 ≤ N_S ≤ N_R`) and `Y₀ ≠ 0`
  without the generic imaginary-part non-degeneracy hypothesis (`TxNonDegenerateOn` /
  `RxNonDegenerateOn`).

## Source correspondence

* `\label{eq:rx-cond3}`–`\label{eq:rx-case4}`: `rx_scattering_eq_iff_blocks`
* `\label{sec:B11-blocks}`, `\label{eq:B1112ji}`: `rxB11_22`, `rxB11_12`,
  `rxB11_21`, `rxJ1_mul_rxB11_12_add_rxJ2_mul_rxB11_22`
* `\label{sec:B11-11}`, and Section VI-B-2
  SVD formula: `rx_symm_compat`, `rxB11_11`, `rxB11_11_isSymm`, `rxJ1_mul_rxB11_11`,
  `rxB11_11_unique`, `rxB11_11_eq_svd`, `rxB11`, `rxJ_mul_rxB11`
* `\label{alg:rx}`, `\label{eq:rx-B21}`–`\label{eq:rx-B22}`: `rxB21`, `rxB12`, `rxB22`,
  `rxStemSusceptance`
* `\label{sec:rx-check}`: `rxB22_isSymm`, `rxJ_mul_rxB12`, `rxR_mul_rxB11_add_rxB21`,
  `rxR_mul_rxB12_add_rxB22`
* `\label{pro:rx}`: `isLosslessReciprocalSusceptance_rxStemSusceptance`,
  `scatteringOfSusceptance_rxStemSusceptance`, `exists_rxStemSusceptance_of_isRxStemGraph`,
  `exists_rxStemSusceptance_of_isCenterGraphWith`, `exists_stem_milac_achieving_mimoCapacity`

## Source notes

* `\label{pro:tx}` and `\label{pro:rx}` omit the generic imaginary-part non-degeneracy condition
  (`TxNonDegenerateOn` / `RxNonDegenerateOn`) invoked in Sections V–VI when inverting
  `[J₁, j_{N_S - 1 + i}]`; `not_isTxCapacityAchieving` and `not_isRxCapacityAchieving` exhibit
  purely real semi-unitary matrices (`Im = 0`) for which no lossless reciprocal susceptance matrix
  exists for any graph `G`.
* `\label{eq:rx-cond1}` and Section VI-A write `0_{N_T × N_S}` for `0_{N_R × N_S}`, and
  `\label{alg:rx}` prints `B_{22,ab}` instead of `B_{11,ab}` when assembling `B₁₁`.
-/

public section

namespace Papers.arxiv_2506_15052

open Matrix

/-! ### 1. Section VI-A Linear & Real-Coefficient Reformulation -/

section RxLinearReformulation

private theorem scatteringOfSusceptance_neg {V : Type*} [Fintype V] [DecidableEq V]
    (Y₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringOfSusceptance Y₀ (-B) = (scatteringOfSusceptance Y₀ B).map star := by
  rw [scatteringOfSusceptance_eq, scatteringOfSusceptance_eq]
  let A : Matrix V V ℂ := (Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • B.map Complex.ofReal
  let C : Matrix V V ℂ := (Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • B.map Complex.ofReal
  have hA : A.map star =
      (Y₀ : ℂ) • (1 : Matrix V V ℂ) + Complex.I • (-B).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [A, hij]
  have hC : C.map star =
      (Y₀ : ℂ) • (1 : Matrix V V ℂ) - Complex.I • (-B).map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [C, hij, sub_eq_add_neg]
  have hadj : (A.map (starRingEnd ℂ)).adjugate = A.adjugate.map (starRingEnd ℂ) := by
    ext i j
    simp only [Matrix.adjugate_apply, Matrix.map_apply, (starRingEnd ℂ).map_det]
    congr 1
    ext a b
    by_cases ha : a = j <;> simp [ha, Pi.single_apply]
  have hinv : (A.map star)⁻¹ = A⁻¹.map star := by
    change (A.map (starRingEnd ℂ))⁻¹ = A⁻¹.map (starRingEnd ℂ)
    ext i j
    simp [Matrix.inv_def, (starRingEnd ℂ).map_det, hadj]
  rw [← hA, ← hC, hinv]
  ext i j
  change (A⁻¹.map star * C.map star) i j = (starRingEnd ℂ) ((A⁻¹ * C) i j)
  simp [Matrix.mul_apply, map_sum, map_mul]

private theorem scatteringOfSusceptance_rx_eq_tx_iff {N_R N_S : ℕ}
    (Y₀ : ℝ) (B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) :
    scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0 ↔
    scatteringOfSusceptance Y₀
        (-(B.reindex (Equiv.sumComm (Fin N_R) (Fin N_S))
          (Equiv.sumComm (Fin N_R) (Fin N_S)))) *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 U_bar := by
  let e : Fin N_R ⊕ Fin N_S ≃ Fin N_S ⊕ Fin N_R := Equiv.sumComm (Fin N_R) (Fin N_S)
  let Θ : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ := scatteringOfSusceptance Y₀ B
  have hmul : ∀ (u : Fin N_S ⊕ Fin N_R) (s : Fin N_S),
      ((Θ.map star).reindex e e *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
          (0 : Matrix (Fin N_R) (Fin N_S) ℂ)) u s =
      star ((Θ *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ)
          (1 : Matrix (Fin N_S) (Fin N_S) ℂ)) (e.symm u) s) := by
    intro u s
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.map_apply]
    rw [← Equiv.sum_comp e (fun w : Fin N_S ⊕ Fin N_R ↦
      star (Θ (e.symm u) (e.symm w)) *
        (Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ)
          (0 : Matrix (Fin N_R) (Fin N_S) ℂ)) w s), star_sum]
    refine Finset.sum_congr rfl fun (v : Fin N_R ⊕ Fin N_S) _ ↦ ?_
    rcases v with i | j
    · simp [e]
    · by_cases hjs : j = s <;> simp [e, hjs]
  have hrhs : ∀ (u : Fin N_S ⊕ Fin N_R) (s : Fin N_S),
      (Matrix.fromRows (0 : Matrix (Fin N_S) (Fin N_S) ℂ) U_bar) u s =
      star ((Matrix.fromRows (U_bar.map star) (0 : Matrix (Fin N_S) (Fin N_S) ℂ))
        (e.symm u) s) := by
    intro u s
    rcases u with j | i
    · simp [e]
    · simp [e]
  have hscat : scatteringOfSusceptance Y₀ (-(B.reindex e e)) = (Θ.map star).reindex e e := by
    rw [scatteringOfSusceptance_neg, scatteringOfSusceptance_reindex]
    rfl
  rw [hscat, ← Matrix.ext_iff, ← Matrix.ext_iff]
  constructor
  · intro h u s
    rw [hmul u s, hrhs u s, h (e.symm u) s]
  · intro h v s
    obtain ⟨u, rfl⟩ := e.symm.surjective v
    have hus := h u s
    rw [hmul u s, hrhs u s] at hus
    exact star_injective hus

/-- Linear real-coefficient block reformulation of the receiver-side capacity-achieving
scattering equation when `Y₀ ≠ 0` and the block susceptance matrix is symmetric. -/
theorem rx_scattering_eq_iff_blocks {N_R N_S : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (B11 : Matrix (Fin N_R) (Fin N_R) ℝ) (B12 : Matrix (Fin N_R) (Fin N_S) ℝ)
    (B21 : Matrix (Fin N_S) (Fin N_R) ℝ) (B22 : Matrix (Fin N_S) (Fin N_S) ℝ)
    (h11 : B11.IsSymm) (h12 : B12ᵀ = B21) (h22 : B22.IsSymm)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) :
    scatteringOfSusceptance Y₀ (Matrix.fromBlocks B11 B12 B21 B22) *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0 ↔
      imagTranspose U_bar * B11 = -(Y₀ • realTranspose U_bar) ∧
      imagTranspose U_bar * B12 = Y₀ • 1 ∧
      realTranspose U_bar * B11 + B21 = Y₀ • imagTranspose U_bar ∧
      realTranspose U_bar * B12 + B22 = 0 := by
  let e : Fin N_R ⊕ Fin N_S ≃ Fin N_S ⊕ Fin N_R := Equiv.sumComm (Fin N_R) (Fin N_S)
  have hreindex :
      -((Matrix.fromBlocks B11 B12 B21 B22).reindex e e) =
        Matrix.fromBlocks (-B22) (-B21) (-B12) (-B11) := by
    ext (i | j) (i' | j') <;> simp [e]
  have h21 : (-B21)ᵀ = -B12 := by
    rw [Matrix.transpose_neg, ← h12, Matrix.transpose_transpose]
  rw [scatteringOfSusceptance_rx_eq_tx_iff, hreindex,
    tx_scattering_eq_iff_blocks hY₀ (-B22) (-B21) (-B12) (-B11) h22.neg h21 h11.neg U_bar]
  simp only [Matrix.mul_neg, neg_eq_iff_eq_neg, neg_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, ?_, ?_⟩
    · rw [← neg_inj]
      simpa [add_comm] using h4
    · rw [← neg_inj]
      simpa [add_comm] using h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h2, h1, ?_, ?_⟩
    · rw [← neg_inj]
      simpa [add_comm] using h4
    · rw [← neg_inj]
      simpa [add_comm] using h3

end RxLinearReformulation

/-! ### 2. Section VI-B Block Construction for `B11` & Non-Degeneracy -/

section RxBlockB11

/-- Permutation-invariant non-degeneracy predicate for a central input-port subset `S_in`:
for every non-central input port `k ∉ S_in`, the rows of `Im(U_bar)` indexed by `insert k S_in`
are linearly independent over `ℝ`. -/
@[expose]
def RxNonDegenerateOn {N_S N_R : ℕ} (S_in : Finset (Fin N_R))
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) : Prop :=
  TxNonDegenerateOn S_in U_bar

theorem rxNonDegenerateOn_def {N_S N_R : ℕ} (S_in : Finset (Fin N_R))
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) :
    RxNonDegenerateOn S_in U_bar ↔
      ∀ k ∉ S_in, ∀ x : Fin N_R → ℝ,
        (∀ j, j ∉ insert k S_in → x j = 0) →
        (∀ s, ∑ j, (U_bar j s).im * x j = 0) →
        x = 0 := by
  rw [RxNonDegenerateOn, txNonDegenerateOn_def]

/-- Equivariance of `RxNonDegenerateOn` under input-port permutations. -/
theorem rxNonDegenerateOn_submatrix_iff {N_S N_R : ℕ}
    (S_in : Finset (Fin N_R)) (e : Fin N_R ≃ Fin N_R)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) :
    RxNonDegenerateOn S_in (U_bar.submatrix e id) ↔
      RxNonDegenerateOn (S_in.image e) U_bar := by
  simp only [RxNonDegenerateOn]
  exact txNonDegenerateOn_submatrix_iff S_in e U_bar

/-- Canonical determinant non-degeneracy condition asserting that every augmented square block
`txAugJ (imagTranspose U_bar) hNS hSR i` is invertible. -/
@[expose]
def RxNonDegenerate {N_S N_R : ℕ} (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) : Prop :=
  TxNonDegenerate U_bar hNS hSR

theorem rxNonDegenerate_def {N_S N_R : ℕ} (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    RxNonDegenerate U_bar hNS hSR ↔
      ∀ i : Fin (N_R - (N_S - 1)), IsUnit (txAugJ (imagTranspose U_bar) hNS hSR i).det := by
  rw [RxNonDegenerate, txNonDegenerate_def]

/-- Equivalence between `RxNonDegenerateOn` on the canonical initial central input set
`{j : Fin N_R | j.1 < N_S - 1}` and `RxNonDegenerate`. -/
theorem rxNonDegenerateOn_canonical_iff {N_S N_R : ℕ}
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    RxNonDegenerateOn (Finset.univ.filter (fun j : Fin N_R ↦ j.1 < N_S - 1)) U_bar ↔
      RxNonDegenerate U_bar hNS hSR := by
  simp only [RxNonDegenerateOn, RxNonDegenerate]
  exact txNonDegenerateOn_canonical_iff U_bar hNS hSR

/-- Bottom-right diagonal block `B11,22` of the receiver-side input-port susceptance matrix. -/
noncomputable def rxB11_22 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    Matrix (Fin (N_R - (N_S - 1))) (Fin (N_R - (N_S - 1))) ℝ :=
  Matrix.diagonal fun i ↦
    -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
      (txStreamEquiv hNS (Sum.inr 0)))

theorem rxB11_22_def {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_22 Y₀ R J hNS hSR = Matrix.diagonal fun i ↦
      -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
        (txStreamEquiv hNS (Sum.inr 0))) := by
  rfl

@[simp, grind =]
theorem rxB11_22_apply_self {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) (i : Fin (N_R - (N_S - 1))) :
    rxB11_22 Y₀ R J hNS hSR i i =
      -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
        (txStreamEquiv hNS (Sum.inr 0))) := by
  rw [rxB11_22_def]
  exact Matrix.diagonal_apply_eq _ i

/-- Diagonality of `rxB11_22`. -/
theorem rxB11_22_isDiag {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    (rxB11_22 Y₀ R J hNS hSR).IsDiag := by
  rw [rxB11_22_def]
  exact Matrix.isDiag_diagonal _

@[simp]
theorem rxB11_22_transpose {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    (rxB11_22 Y₀ R J hNS hSR)ᵀ = rxB11_22 Y₀ R J hNS hSR := by
  rw [rxB11_22_def]
  exact Matrix.diagonal_transpose _

/-- Sign-duality identity `rxB11_22 = -txB22_22`. -/
theorem rxB11_22_eq_neg_txB22_22 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_22 Y₀ R J hNS hSR = -(txB22_22 Y₀ R J hNS hSR) := by
  ext i j
  by_cases hij : i = j <;> simp [rxB11_22_def, txB22_22_def, hij]

/-- Top-right block `B11,12` of the receiver-side input-port susceptance matrix. -/
noncomputable def rxB11_12 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    Matrix (Fin (N_S - 1)) (Fin (N_R - (N_S - 1))) ℝ :=
  Matrix.of fun k i ↦
    -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
      (txStreamEquiv hNS (Sum.inl k)))

theorem rxB11_12_def {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_12 Y₀ R J hNS hSR = Matrix.of fun k i ↦
      -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
        (txStreamEquiv hNS (Sum.inl k))) := by
  rfl

@[simp, grind =]
theorem rxB11_12_apply {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (k : Fin (N_S - 1)) (i : Fin (N_R - (N_S - 1))) :
    rxB11_12 Y₀ R J hNS hSR k i =
      -(Y₀ * ((txAugJ J hNS hSR i)⁻¹ *ᵥ (fun s ↦ txR2 R hSR s i))
        (txStreamEquiv hNS (Sum.inl k))) := by
  rfl

/-- Sign-duality identity `rxB11_12 = -txB22_12`. -/
theorem rxB11_12_eq_neg_txB22_12 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_12 Y₀ R J hNS hSR = -(txB22_12 Y₀ R J hNS hSR) := by
  ext k i
  simp [rxB11_12_apply, txB22_12_apply]

/-- Bottom-left block `B11,21 = B11,12ᵀ` of the receiver-side input-port susceptance matrix. -/
noncomputable def rxB11_21 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    Matrix (Fin (N_R - (N_S - 1))) (Fin (N_S - 1)) ℝ :=
  (rxB11_12 Y₀ R J hNS hSR)ᵀ

theorem rxB11_21_def {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_21 Y₀ R J hNS hSR = (rxB11_12 Y₀ R J hNS hSR)ᵀ := by
  rfl

@[simp]
theorem rxB11_21_transpose {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    (rxB11_21 Y₀ R J hNS hSR)ᵀ = rxB11_12 Y₀ R J hNS hSR := by
  rw [rxB11_21_def]
  exact Matrix.transpose_transpose _

/-- Sign-duality identity `rxB11_21 = -txB22_21`. -/
theorem rxB11_21_eq_neg_txB22_21 {N_S N_R : ℕ} (Y₀ : ℝ) (R J : Matrix (Fin N_S) (Fin N_R) ℝ)
    (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R) :
    rxB11_21 Y₀ R J hNS hSR = -(txB22_21 Y₀ R J hNS hSR) := by
  rw [rxB11_21_def, txB22_21_def, rxB11_12_eq_neg_txB22_12, Matrix.transpose_neg]

/-- Verification of the second block equation `J₁ * B11,12 + J₂ * B11,22 = -(Y₀ • R₂)`. -/
theorem rxJ1_mul_rxB11_12_add_rxJ2_mul_rxB11_22 {N_S N_R : ℕ} (Y₀ : ℝ)
    (R J : Matrix (Fin N_S) (Fin N_R) ℝ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hdet : ∀ i : Fin (N_R - (N_S - 1)), IsUnit (txAugJ J hNS hSR i).det) :
    txJ1 J hSR * rxB11_12 Y₀ R J hNS hSR + txJ2 J hSR * rxB11_22 Y₀ R J hNS hSR =
      -(Y₀ • txR2 R hSR) := by
  rw [rxB11_12_eq_neg_txB22_12, rxB11_22_eq_neg_txB22_22, Matrix.mul_neg, Matrix.mul_neg,
    ← neg_add, txJ1_mul_txB22_12_add_txJ2_mul_txB22_22 Y₀ R J hNS hSR hdet]

/-- Symmetry-compatibility condition
`J₁ * (-(Y₀ • R₁) - J₂ * B11,21)ᵀ = (-(Y₀ • R₁) - J₂ * B11,21) * J₁ᵀ` ensuring the existence of
a unique symmetric solution `B11,11`. -/
theorem rx_symm_compat {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    txJ1 (imagTranspose U_bar) hSR *
        (-(Y₀ • txR1 (realTranspose U_bar) hSR) -
          txJ2 (imagTranspose U_bar) hSR *
            rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR)ᵀ =
      (-(Y₀ • txR1 (realTranspose U_bar) hSR) -
          txJ2 (imagTranspose U_bar) hSR *
            rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR) *
        (txJ1 (imagTranspose U_bar) hSR)ᵀ := by
  have hneg :
      -(Y₀ • txR1 (realTranspose U_bar) hSR) -
          txJ2 (imagTranspose U_bar) hSR *
            rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR =
        -(Y₀ • txR1 (realTranspose U_bar) hSR -
          txJ2 (imagTranspose U_bar) hSR *
            txB22_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR) := by
    rw [rxB11_21_eq_neg_txB22_21, Matrix.mul_neg]
    abel
  rw [hneg, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
    tx_symm_compat Y₀ U_bar hNS hSR hU hnd]

/-- Top-left symmetric block `B11,11` of the receiver-side input-port susceptance matrix,
obtained as the unique symmetric solution to `J₁ * B11,11 = -(Y₀ • R₁) - J₂ * B11,21`. -/
noncomputable def rxB11_11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ :=
  Classical.choose (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq U_bar hNS (le_of_conjTranspose_mul_self_eq_one hU) hnd)
    (rx_symm_compat Y₀ U_bar hNS hSR hU hnd))

/-- Symmetry of the top-left block `rxB11_11`. -/
@[simp]
theorem rxB11_11_isSymm {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    (rxB11_11 Y₀ U_bar hNS hSR hU hnd).IsSymm := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq U_bar hNS (le_of_conjTranspose_mul_self_eq_one hU) hnd)
    (rx_symm_compat Y₀ U_bar hNS hSR hU hnd))).1.1

/-- Linear equation `J₁ * rxB11_11 = -(Y₀ • R₁) - J₂ * B11,21` satisfied by `rxB11_11`. -/
@[simp]
theorem rxJ1_mul_rxB11_11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    txJ1 (imagTranspose U_bar) hSR * rxB11_11 Y₀ U_bar hNS hSR hU hnd =
      -(Y₀ • txR1 (realTranspose U_bar) hSR) -
        txJ2 (imagTranspose U_bar) hSR *
          rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq U_bar hNS (le_of_conjTranspose_mul_self_eq_one hU) hnd)
    (rx_symm_compat Y₀ U_bar hNS hSR hU hnd))).1.2

/-- Uniqueness of `rxB11_11` among symmetric matrices solving
`J₁ * X = -(Y₀ • R₁) - J₂ * B11,21`. -/
theorem rxB11_11_unique {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR)
    {X : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ} (hX : X.IsSymm)
    (hJX : txJ1 (imagTranspose U_bar) hSR * X =
      -(Y₀ • txR1 (realTranspose U_bar) hSR) -
        txJ2 (imagTranspose U_bar) hSR *
          rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR) :
    X = rxB11_11 Y₀ U_bar hNS hSR hU hnd := by
  exact (Classical.choose_spec (Matrix.existsUnique_isSymm_mul_eq_of_rank_eq
    (txJ1_rank_eq U_bar hNS (le_of_conjTranspose_mul_self_eq_one hU) hnd)
    (rx_symm_compat Y₀ U_bar hNS hSR hU hnd))).2 X ⟨hX, hJX⟩

/-- Explicit SVD closed-form formula: for any block SVD
`hSVD : Matrix.IsBlockSVD eRow eCol (txJ1 (imagTranspose U_bar) hSR) U_J σ_J V_J` with empty right
kernel (`IsEmpty n₂`), `rxB11_11` equals
`-(V_{J,1} * Σ_J⁻¹ * U_{J,1}ᵀ * (Y₀ • R₁ + J₂ * B_{11,21}))`. -/
theorem rxB11_11_eq_svd {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR)
    {r m₂ n₂ : Type*} [Fintype r] [DecidableEq r] [IsEmpty n₂]
    {eRow : r ⊕ m₂ ≃ Fin N_S} {eCol : r ⊕ n₂ ≃ Fin (N_S - 1)}
    {U_J : Matrix (Fin N_S) (Fin N_S) ℝ} {σ_J : r → ℝ}
    {V_J : Matrix (Fin (N_S - 1)) (Fin (N_S - 1)) ℝ}
    (hSVD : Matrix.IsBlockSVD eRow eCol (txJ1 (imagTranspose U_bar) hSR) U_J σ_J V_J) :
    rxB11_11 Y₀ U_bar hNS hSR hU hnd =
      -(Matrix.colBlockLeft eCol V_J * Matrix.diagonal σ_J⁻¹ * (Matrix.colBlockLeft eRow U_J)ᵀ *
        (Y₀ • txR1 (realTranspose U_bar) hSR +
          txJ2 (imagTranspose U_bar) hSR *
            rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR)) := by
  have hneg :
      -(Y₀ • txR1 (realTranspose U_bar) hSR) -
        txJ2 (imagTranspose U_bar) hSR *
          rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR =
      -(Y₀ • txR1 (realTranspose U_bar) hSR +
        txJ2 (imagTranspose U_bar) hSR *
          rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR) := by
    abel
  rw [hSVD.eq_of_isSymm_mul_eq_of_isEmpty
    (rxB11_11_isSymm Y₀ U_bar hNS hSR hU hnd)
    (rxJ1_mul_rxB11_11 Y₀ U_bar hNS hSR hU hnd), hneg, Matrix.mul_neg]

/-- Sign-duality identity `rxB11_11 = -txB22_11`. -/
theorem rxB11_11_eq_neg_txB22_11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB11_11 Y₀ U_bar hNS hSR hU hnd = -(txB22_11 Y₀ U_bar hNS hSR hU hnd) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  symm
  refine rxB11_11_unique Y₀ U_bar hNS hSR hU hnd
    (txB22_11_isSymm Y₀ U_bar hNS hSR hU hnd').neg ?_
  rw [Matrix.mul_neg, txJ1_mul_txB22_11 Y₀ U_bar hNS hSR hU hnd',
    rxB11_21_eq_neg_txB22_21, Matrix.mul_neg]
  abel

/-- Assembled `N_R × N_R` input-port susceptance block `B11` of the stem-connected
receiver-side MiLAC. -/
noncomputable def rxB11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin N_R) (Fin N_R) ℝ :=
  let R := realTranspose U_bar
  let J := imagTranspose U_bar
  (Matrix.fromBlocks
    (rxB11_11 Y₀ U_bar hNS hSR hU hnd)
    (rxB11_12 Y₀ R J hNS hSR)
    (rxB11_21 Y₀ R J hNS hSR)
    (rxB11_22 Y₀ R J hNS hSR)).reindex (txPortEquiv hSR) (txPortEquiv hSR)

theorem rxB11_def {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB11 Y₀ U_bar hNS hSR hU hnd =
      (Matrix.fromBlocks
        (rxB11_11 Y₀ U_bar hNS hSR hU hnd)
        (rxB11_12 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR)
        (rxB11_21 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR)
        (rxB11_22 Y₀ (realTranspose U_bar) (imagTranspose U_bar) hNS hSR)).reindex
        (txPortEquiv hSR) (txPortEquiv hSR) := by
  rfl

/-- Sign-duality identity `rxB11 = -txB22`. -/
theorem rxB11_eq_neg_txB22 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB11 Y₀ U_bar hNS hSR hU hnd = -(txB22 Y₀ U_bar hNS hSR hU hnd) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB11_def, txB22_def Y₀ U_bar hNS hSR hU hnd', rxB11_11_eq_neg_txB22_11,
    rxB11_12_eq_neg_txB22_12, rxB11_21_eq_neg_txB22_21, rxB11_22_eq_neg_txB22_22]
  ext i j
  obtain ⟨u, rfl⟩ := (txPortEquiv hSR).surjective i
  obtain ⟨v, rfl⟩ := (txPortEquiv hSR).surjective j
  rcases u with a | a <;> rcases v with b | b <;> simp

/-- Symmetry of the input-port susceptance block `rxB11`. -/
theorem rxB11_isSymm {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    (rxB11 Y₀ U_bar hNS hSR hU hnd).IsSymm := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB11_eq_neg_txB22]
  exact (txB22_isSymm Y₀ U_bar hNS hSR hU hnd').neg

/-- Graph compatibility of `rxB11` with the canonical receiver-side stem graph
(`rxB11 ∈ B11SusceptanceSubmodule N_R N_S`). -/
theorem rxB11_mem_B11SusceptanceSubmodule {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB11 Y₀ U_bar hNS hSR hU hnd ∈ B11SusceptanceSubmodule N_R N_S := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  have htx := (mem_B22SusceptanceSubmodule_iff N_S N_R _).mp
    (txB22_mem_B22SusceptanceSubmodule Y₀ U_bar hNS hSR hU hnd')
  rw [rxB11_eq_neg_txB22, mem_B11SusceptanceSubmodule_iff]
  intro i j hij hi hj
  simp [htx i j hij hi hj]

/-- Verification of the input-port linear equation `J * rxB11 = -(Y₀ • R)`. -/
theorem rxJ_mul_rxB11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    imagTranspose U_bar * rxB11 Y₀ U_bar hNS hSR hU hnd = -(Y₀ • realTranspose U_bar) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB11_eq_neg_txB22, Matrix.mul_neg, txJ_mul_txB22 Y₀ U_bar hNS hSR hU hnd']

end RxBlockB11

/-! ### 3. Section VI-C & VI-D Full Construction, Optimality Check & General Realization -/

section RxFullConstruction

/-- Cross-port susceptance block `B21 = Y₀ • J - R * B11` of the stem-connected receiver-side
MiLAC. -/
noncomputable def rxB21 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin N_S) (Fin N_R) ℝ :=
  Y₀ • imagTranspose U_bar - realTranspose U_bar * rxB11 Y₀ U_bar hNS hSR hU hnd

theorem rxB21_def {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB21 Y₀ U_bar hNS hSR hU hnd =
      Y₀ • imagTranspose U_bar - realTranspose U_bar * rxB11 Y₀ U_bar hNS hSR hU hnd := by
  rfl

/-- Sign-duality identity `rxB21 = -txB12`. -/
theorem rxB21_eq_neg_txB12 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB21 Y₀ U_bar hNS hSR hU hnd = -(txB12 Y₀ U_bar hNS hSR hU hnd) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB21_def, txB12_def Y₀ U_bar hNS hSR hU hnd', rxB11_eq_neg_txB22, Matrix.mul_neg]
  abel

/-- Cross-port susceptance block `B12 = B21ᵀ` of the stem-connected receiver-side MiLAC. -/
noncomputable def rxB12 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin N_R) (Fin N_S) ℝ :=
  (rxB21 Y₀ U_bar hNS hSR hU hnd)ᵀ

theorem rxB12_def {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB12 Y₀ U_bar hNS hSR hU hnd = (rxB21 Y₀ U_bar hNS hSR hU hnd)ᵀ := by
  rfl

/-- Sign-duality identity `rxB12 = -txB21`. -/
theorem rxB12_eq_neg_txB21 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB12 Y₀ U_bar hNS hSR hU hnd = -(txB21 Y₀ U_bar hNS hSR hU hnd) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB12_def, txB21_def Y₀ U_bar hNS hSR hU hnd', rxB21_eq_neg_txB12, Matrix.transpose_neg]

/-- Output-port susceptance block `B22 = -(R * B12)` of the stem-connected receiver-side
MiLAC. -/
noncomputable def rxB22 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin N_S) (Fin N_S) ℝ :=
  -(realTranspose U_bar * rxB12 Y₀ U_bar hNS hSR hU hnd)

theorem rxB22_def {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB22 Y₀ U_bar hNS hSR hU hnd = -(realTranspose U_bar * rxB12 Y₀ U_bar hNS hSR hU hnd) := by
  rfl

/-- Sign-duality identity `rxB22 = -txB11`. -/
theorem rxB22_eq_neg_txB11 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxB22 Y₀ U_bar hNS hSR hU hnd = -(txB11 Y₀ U_bar hNS hSR hU hnd) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB22_def, txB11_def Y₀ U_bar hNS hSR hU hnd', rxB12_eq_neg_txB21, Matrix.mul_neg]

/-- Complete `(N_R + N_S) × (N_R + N_S)` susceptance matrix `B` produced by the closed-form
receiver-side stem-connected optimization algorithm. -/
noncomputable def rxStemSusceptance {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ :=
  Matrix.fromBlocks
    (rxB11 Y₀ U_bar hNS hSR hU hnd)
    (rxB12 Y₀ U_bar hNS hSR hU hnd)
    (rxB21 Y₀ U_bar hNS hSR hU hnd)
    (rxB22 Y₀ U_bar hNS hSR hU hnd)

theorem rxStemSusceptance_def {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxStemSusceptance Y₀ U_bar hNS hSR hU hnd =
      Matrix.fromBlocks
        (rxB11 Y₀ U_bar hNS hSR hU hnd)
        (rxB12 Y₀ U_bar hNS hSR hU hnd)
        (rxB21 Y₀ U_bar hNS hSR hU hnd)
        (rxB22 Y₀ U_bar hNS hSR hU hnd) := by
  rfl

/-- Sign-and-permutation duality relating `rxStemSusceptance` and `txStemSusceptance`. -/
theorem rxStemSusceptance_eq_neg_reindex_txStemSusceptance {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    rxStemSusceptance Y₀ U_bar hNS hSR hU hnd =
      -(txStemSusceptance Y₀ U_bar hNS hSR hU hnd).reindex
        (Equiv.sumComm (Fin N_S) (Fin N_R)) (Equiv.sumComm (Fin N_S) (Fin N_R)) := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxStemSusceptance_def, txStemSusceptance_def Y₀ U_bar hNS hSR hU hnd',
    rxB11_eq_neg_txB22, rxB12_eq_neg_txB21, rxB21_eq_neg_txB12, rxB22_eq_neg_txB11]
  ext (i | j) (i' | j') <;> simp

/-- Optimality check (i): the constructed output-port susceptance block `rxB22` is symmetric
(`B22ᵀ = B22`). -/
theorem rxB22_isSymm {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    (rxB22 Y₀ U_bar hNS hSR hU hnd).IsSymm := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB22_eq_neg_txB11]
  exact (txB11_isSymm Y₀ U_bar hNS hSR hU hnd').neg

/-- Optimality check (ii): the constructed cross-port block `rxB12` satisfies
`J * B12 = Y₀ • 1`. -/
theorem rxJ_mul_rxB12 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    imagTranspose U_bar * rxB12 Y₀ U_bar hNS hSR hU hnd = Y₀ • 1 := by
  let hnd' : TxNonDegenerate U_bar hNS hSR :=
    (txNonDegenerate_def U_bar hNS hSR).mpr ((rxNonDegenerate_def U_bar hNS hSR).mp hnd)
  rw [rxB12_eq_neg_txB21, Matrix.mul_neg, txJ_mul_txB21 Y₀ U_bar hNS hSR hU hnd', neg_neg]

/-- Verification of the cross-port block equation `R * B11 + B21 = Y₀ • J`. -/
theorem rxR_mul_rxB11_add_rxB21 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    realTranspose U_bar * rxB11 Y₀ U_bar hNS hSR hU hnd +
      rxB21 Y₀ U_bar hNS hSR hU hnd = Y₀ • imagTranspose U_bar := by
  rw [rxB21_def, add_sub_cancel]

/-- Verification of the output-port block equation `R * B12 + B22 = 0`. -/
theorem rxR_mul_rxB12_add_rxB22 {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    realTranspose U_bar * rxB12 Y₀ U_bar hNS hSR hU hnd +
      rxB22 Y₀ U_bar hNS hSR hU hnd = 0 := by
  rw [rxB22_def, add_neg_cancel]

/-- The constructed susceptance matrix `rxStemSusceptance` is lossless, reciprocal, and
compatible with `canonicalRxStemGraph N_R N_S`. -/
theorem isLosslessReciprocalSusceptance_rxStemSusceptance {N_S N_R : ℕ} (Y₀ : ℝ)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    IsLosslessReciprocalSusceptance (canonicalRxStemGraph N_R N_S)
      (rxStemSusceptance Y₀ U_bar hNS hSR hU hnd) := by
  rw [rxStemSusceptance_def,
    fromBlocks_isLosslessReciprocalSusceptance_canonicalRxStemGraph_iff]
  exact ⟨rxB11_isSymm Y₀ U_bar hNS hSR hU hnd,
    rxB11_mem_B11SusceptanceSubmodule Y₀ U_bar hNS hSR hU hnd,
    rfl,
    rxB22_isSymm Y₀ U_bar hNS hSR hU hnd⟩

/-- The scattering matrix of `rxStemSusceptance` realizes the target semi-unitary combining
matrix `U_bar` on the last `N_S` columns whenever `Y₀ ≠ 0`. -/
theorem scatteringOfSusceptance_rxStemSusceptance {N_S N_R : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    (U_bar : Matrix (Fin N_R) (Fin N_S) ℂ) (hNS : 1 ≤ N_S) (hSR : N_S - 1 ≤ N_R)
    (hU : U_barᴴ * U_bar = 1) (hnd : RxNonDegenerate U_bar hNS hSR) :
    scatteringOfSusceptance Y₀ (rxStemSusceptance Y₀ U_bar hNS hSR hU hnd) *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0 := by
  rw [rxStemSusceptance_def, rx_scattering_eq_iff_blocks hY₀
    (rxB11 Y₀ U_bar hNS hSR hU hnd) (rxB12 Y₀ U_bar hNS hSR hU hnd)
    (rxB21 Y₀ U_bar hNS hSR hU hnd) (rxB22 Y₀ U_bar hNS hSR hU hnd)
    (rxB11_isSymm Y₀ U_bar hNS hSR hU hnd) rfl
    (rxB22_isSymm Y₀ U_bar hNS hSR hU hnd) U_bar]
  exact ⟨rxJ_mul_rxB11 Y₀ U_bar hNS hSR hU hnd,
    rxJ_mul_rxB12 Y₀ U_bar hNS hSR hU hnd,
    rxR_mul_rxB11_add_rxB21 Y₀ U_bar hNS hSR hU hnd,
    rxR_mul_rxB12_add_rxB22 Y₀ U_bar hNS hSR hU hnd⟩

/-- General stem-connected receiver-side realization: for any center graph `G` whose central
vertices consist of an arbitrary `(N_S - 1)`-element subset `S_in` of input ports together with
all `N_S` output ports, and any semi-unitary matrix `U_bar` satisfying
`RxNonDegenerateOn S_in U_bar`, there exists a lossless reciprocal susceptance matrix `B`
compatible with `G` realizing `U_bar` (`RealizesRxCombining Y₀ G U_bar`). -/
theorem exists_rxStemSusceptance_of_isRxStemGraph
    {N_R N_S : ℕ} (hNS : 1 ≤ N_S) {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)} {S_in : Finset (Fin N_R)}
    (hcard : S_in.card = N_S - 1)
    (hG : IsCenterGraphWith G (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr))
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ} (hU : U_barᴴ * U_bar = 1)
    (hnd : RxNonDegenerateOn S_in U_bar) :
    RealizesRxCombining Y₀ G U_bar := by
  let S_tx : Finset (Fin N_S ⊕ Fin N_R) := Finset.univ.image Sum.inl ∪ S_in.image Sum.inr
  let G_tx : SimpleGraph (Fin N_S ⊕ Fin N_R) := centerGraph S_tx
  have hnd' : TxNonDegenerateOn S_in U_bar :=
    (txNonDegenerateOn_def S_in U_bar).mpr ((rxNonDegenerateOn_def S_in U_bar).mp hnd)
  obtain ⟨B_tx, hB_tx, hΘ_tx⟩ := exists_txStemSusceptance_of_isTxStemGraph hNS hY₀ hcard
    (isCenterGraphWith_centerGraph S_tx) hU hnd'
  let e : Fin N_R ⊕ Fin N_S ≃ Fin N_S ⊕ Fin N_R := Equiv.sumComm (Fin N_R) (Fin N_S)
  have hG_eq : G = centerGraph (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr) :=
    eq_centerGraph_of_isCenterGraphWith hG
  have hadj_e : ∀ u v : Fin N_R ⊕ Fin N_S, G.Adj u v ↔ G_tx.Adj (e u) (e v) := by
    intro u v
    rw [hG_eq, centerGraph_adj, centerGraph_adj]
    rcases u with i | j <;> rcases v with i' | j' <;> simp [e, S_tx]
  rw [isLosslessReciprocalSusceptance_iff, mem_graphSusceptanceSubmodule_iff] at hB_tx
  refine ⟨-(B_tx.reindex e.symm e.symm), ?_, ?_⟩
  · rw [isLosslessReciprocalSusceptance_iff, mem_graphSusceptanceSubmodule_iff]
    refine ⟨(hB_tx.1.reindex e.symm).neg, fun u v huv hnadj ↦ ?_⟩
    have hnadj_tx : ¬ G_tx.Adj (e u) (e v) := fun h ↦ hnadj ((hadj_e u v).mpr h)
    have h0 := hB_tx.2 (e u) (e v) (e.injective.ne huv) hnadj_tx
    simp only [Matrix.neg_apply, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, h0, neg_zero]
  · rw [scatteringOfSusceptance_rx_eq_tx_iff]
    have hback : -((-(B_tx.reindex e.symm e.symm)).reindex e e) = B_tx := by
      ext u v
      simp [e]
    rwa [hback]

/-- Center-graph formulation of receiver-side stem-connected realization: for any center graph
`G` on `Fin N_R ⊕ Fin N_S` with central vertex set `S` of cardinality `2 * N_S - 1` containing all
`N_S` output ports (`∀ s : Fin N_S, Sum.inr s ∈ S`), and any semi-unitary matrix `U_bar`
satisfying `RxNonDegenerateOn` on the central input ports `{i : Fin N_R | Sum.inl i ∈ S}`, there
exists a lossless reciprocal susceptance matrix `B` compatible with `G` realizing `U_bar`
(`RealizesRxCombining Y₀ G U_bar`). -/
theorem exists_rxStemSusceptance_of_isCenterGraphWith
    {N_R N_S : ℕ} (hNS : 1 ≤ N_S) {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {G : SimpleGraph (Fin N_R ⊕ Fin N_S)} {S : Finset (Fin N_R ⊕ Fin N_S)}
    (hcard : S.card = 2 * N_S - 1) (hinr : ∀ s : Fin N_S, Sum.inr s ∈ S)
    (hG : IsCenterGraphWith G S)
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ} (hU : U_barᴴ * U_bar = 1)
    (hnd : RxNonDegenerateOn (Finset.univ.filter (fun i : Fin N_R ↦ Sum.inl i ∈ S)) U_bar) :
    RealizesRxCombining Y₀ G U_bar := by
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
  have hcard_in : S_in.card = N_S - 1 := by omega
  exact exists_rxStemSusceptance_of_isRxStemGraph hNS hY₀ hcard_in (hSeq ▸ hG) hU hnd

end RxFullConstruction

section RxNonVacuityWitness

/-- Explicit `3 × 2` semi-unitary combining matrix witnessing joint satisfiability of the
receiver-side stem-connected non-degeneracy and semi-unitarity hypotheses for `N_R = 3`,
`N_S = 2`. -/
noncomputable def rxWitnessUBar : Matrix (Fin 3) (Fin 2) ℂ :=
  txWitnessVBar

/-- Definitional equality `rxWitnessUBar = txWitnessVBar`. -/
theorem rxWitnessUBar_def : rxWitnessUBar = txWitnessVBar := by
  rfl

/-- Semi-unitarity `rxWitnessUBarᴴ * rxWitnessUBar = 1` of the `3 × 2` witness combiner. -/
theorem rxWitnessUBar_conjTranspose_mul_self :
    rxWitnessUBarᴴ * rxWitnessUBar = 1 := by
  rw [rxWitnessUBar_def]
  exact txWitnessVBar_conjTranspose_mul_self

/-- Non-degeneracy `RxNonDegenerate rxWitnessUBar` of the `3 × 2` witness combiner. -/
theorem rxWitnessUBar_nonDegenerate :
    RxNonDegenerate rxWitnessUBar (by decide) (by decide) := by
  rw [rxNonDegenerate_def, rxWitnessUBar_def, ← txNonDegenerate_def]
  exact txWitnessVBar_nonDegenerate

/-- Non-vacuity witness for `exists_rxStemSusceptance_of_isRxStemGraph` on a `3 × 2`
stem-connected MiLAC (`Q = 3`). -/
theorem exists_rxStemSusceptance_witness :
    RealizesRxCombining 1 (canonicalRxStemGraph 3 2) rxWitnessUBar := by
  exact ⟨rxStemSusceptance 1 rxWitnessUBar (by decide) (by decide)
      rxWitnessUBar_conjTranspose_mul_self rxWitnessUBar_nonDegenerate,
    isLosslessReciprocalSusceptance_rxStemSusceptance 1 rxWitnessUBar (by decide) (by decide)
      rxWitnessUBar_conjTranspose_mul_self rxWitnessUBar_nonDegenerate,
    scatteringOfSusceptance_rxStemSusceptance one_ne_zero rxWitnessUBar (by decide) (by decide)
      rxWitnessUBar_conjTranspose_mul_self rxWitnessUBar_nonDegenerate⟩

end RxNonVacuityWitness

/-! ### 4. End-to-End MIMO Capacity Achievement via Stem-Connected MiLACs -/

section EndToEndCapacityAchievement

/-- **End-to-end MIMO capacity achievement for stem-connected MiLACs**: given any channel matrix
`H = U * Σ * Vᴴ` with `1 ≤ N_S ≤ min N_T N_R`, any transmitter-side stem-connected graph `G_F`
(with central output ports `S_out`, `S_out.card = N_S - 1`), and any receiver-side stem-connected
graph `G_G` (with central input ports `S_in`, `S_in.card = N_S - 1`), if the first `N_S` singular
vectors satisfy `TxNonDegenerateOn S_out V_bar` and `RxNonDegenerateOn S_in U_bar`, then there
exist lossless reciprocal susceptance matrices `B_F` (compatible with `G_F`) and `B_G`
(compatible with `G_G`) whose MiLAC precoder and combiner achieve the exact MIMO channel capacity
`mimoCapacity` for every power allocation `p` and noise variance `σ_sq > 0`. -/
theorem exists_stem_milac_achieving_mimoCapacity
    {N_S N_T N_R : ℕ} (hNS : 1 ≤ N_S) (hST : N_S ≤ N_T) (hSR : N_S ≤ N_R)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {G_F : SimpleGraph (Fin N_S ⊕ Fin N_T)} {S_out : Finset (Fin N_T)}
    (hcard_out : S_out.card = N_S - 1)
    (hG_F : IsCenterGraphWith G_F (Finset.univ.image Sum.inl ∪ S_out.image Sum.inr))
    {G_G : SimpleGraph (Fin N_R ⊕ Fin N_S)} {S_in : Finset (Fin N_R)}
    (hcard_in : S_in.card = N_S - 1)
    (hG_G : IsCenterGraphWith G_G (S_in.image Sum.inl ∪ Finset.univ.image Sum.inr))
    (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (U : Matrix.unitaryGroup (Fin N_R) ℂ) (V : Matrix.unitaryGroup (Fin N_T) ℂ)
    (σ : ℕ → ℝ) (hσ : ∀ i, 0 ≤ σ i)
    (hH : H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
      Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ)
    (hnd_F : TxNonDegenerateOn S_out
      ((V : Matrix (Fin N_T) (Fin N_T) ℂ).submatrix id (Fin.castLE hST)))
    (hnd_G : RxNonDegenerateOn S_in
      ((U : Matrix (Fin N_R) (Fin N_R) ℂ).submatrix id (Fin.castLE hSR))) :
    ∃ (B_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ)
      (B_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ),
      IsLosslessReciprocalSusceptance G_F B_F ∧
      IsLosslessReciprocalSusceptance G_G B_G ∧
      ∀ (p : Fin N_S → ℝ) (P_T σ_sq : ℝ), 0 < σ_sq →
        achievableRate
          (milacPrecodingMatrix Y₀ (losslessReciprocalAdmittance B_F))
          (milacCombiningMatrix Y₀ (losslessReciprocalAdmittance B_G))
          H p P_T σ_sq =
        mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
  let V_bar : Matrix (Fin N_T) (Fin N_S) ℂ :=
    (V : Matrix (Fin N_T) (Fin N_T) ℂ).submatrix id (Fin.castLE hST)
  let U_bar : Matrix (Fin N_R) (Fin N_S) ℂ :=
    (U : Matrix (Fin N_R) (Fin N_R) ℂ).submatrix id (Fin.castLE hSR)
  have hV_bar : V_barᴴ * V_bar = 1 := by
    have hVunit : (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ * (V : Matrix (Fin N_T) (Fin N_T) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    ext s t
    have hst := congrFun (congrFun hVunit (Fin.castLE hST s)) (Fin.castLE hST t)
    simpa [V_bar, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hst
  have hU_bar : U_barᴴ * U_bar = 1 := by
    have hUunit : (U : Matrix (Fin N_R) (Fin N_R) ℂ)ᴴ * (U : Matrix (Fin N_R) (Fin N_R) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    ext s t
    have hst := congrFun (congrFun hUunit (Fin.castLE hSR s)) (Fin.castLE hSR t)
    simpa [U_bar, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hst
  obtain ⟨B_F, hB_F, hΘ_F⟩ :=
    exists_txStemSusceptance_of_isTxStemGraph hNS hY₀ hcard_out hG_F hV_bar hnd_F
  obtain ⟨B_G, hB_G, hΘ_G⟩ :=
    exists_rxStemSusceptance_of_isRxStemGraph hNS hY₀ hcard_in hG_G hU_bar hnd_G
  let Θ_F : Matrix.unitaryGroup (Fin N_S ⊕ Fin N_T) ℂ :=
    ⟨scatteringOfSusceptance Y₀ B_F, scatteringMatrix_mem_unitaryGroup hY₀ hB_F.1⟩
  let Θ_G : Matrix.unitaryGroup (Fin N_R ⊕ Fin N_S) ℂ :=
    ⟨scatteringOfSusceptance Y₀ B_G, scatteringMatrix_mem_unitaryGroup hY₀ hB_G.1⟩
  have hΘ_F_sub : (Θ_F : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℂ).submatrix
      Sum.inr Sum.inl = V_bar * Matrix.diagonal (fun _ : Fin N_S ↦ (1 : ℂ)) := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
    exact scatteringOfSusceptance_submatrix_inr_inl_eq_of_tx Y₀ B_F V_bar hΘ_F
  have hΘ_G_sub : (Θ_G : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℂ).submatrix
      Sum.inr Sum.inl = Matrix.diagonal (fun _ : Fin N_S ↦ (1 : ℂ)) * U_barᴴ := by
    rw [Matrix.diagonal_one, Matrix.one_mul]
    exact scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx hY₀ hB_G.1 U_bar hΘ_G
  refine ⟨B_F, B_G, hB_F, hB_G, fun p P_T σ_sq hσ_sq ↦ ?_⟩
  exact achievableRate_eq_mimoCapacity_of_scattering hST hSR H U V σ hσ hH
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ norm_one) (fun _ ↦ norm_one)
    Θ_F Θ_G hΘ_F_sub hΘ_G_sub
    (milacPrecodingMatrix_eq_half_scattering hY₀ hB_F.1)
    (milacCombiningMatrix_eq_half_scattering hY₀ hB_G.1)
    p P_T σ_sq hσ_sq

/-- Explicit `3 × 3` unitary matrix whose first two columns equal `txWitnessVBar`, witnessing
simultaneous satisfiability of all hypotheses of `exists_stem_milac_achieving_mimoCapacity` for
`N_S = 2`, `N_T = 3`, `N_R = 3`. -/
noncomputable def witnessUnitary3Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ⟨1 / 2, 1 / 2⟩
    | 0, 1 => ⟨0, 0⟩
    | 0, 2 => ⟨-1 / Real.sqrt 2, 0⟩
    | 1, 0 => ⟨1 / 2, 0⟩
    | 1, 1 => ⟨-1 / 2, 1 / 2⟩
    | 1, 2 => ⟨1 / (2 * Real.sqrt 2), -1 / (2 * Real.sqrt 2)⟩
    | 2, 0 => ⟨0, 1 / 2⟩
    | 2, 1 => ⟨1 / 2, 1 / 2⟩
    | 2, 2 => ⟨1 / (2 * Real.sqrt 2), 1 / (2 * Real.sqrt 2)⟩

/-- Unitarity `witnessUnitary3Matᴴ * witnessUnitary3Mat = 1` of `witnessUnitary3Mat`. -/
theorem witnessUnitary3Mat_conjTranspose_mul_self :
    witnessUnitary3Matᴴ * witnessUnitary3Mat = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine Complex.ext ?_ ?_
  · simp only [Complex.add_re, Complex.mul_re, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Matrix.one_apply, apply_ite Complex.re,
      Complex.one_re, Complex.zero_re]
    fin_cases i <;> fin_cases j <;>
      dsimp [witnessUnitary3Mat] <;>
      field_simp <;>
      nlinarith [hsq]
  · simp only [Complex.add_im, Complex.mul_im, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Matrix.one_apply, apply_ite Complex.im,
      Complex.one_im, Complex.zero_im]
    fin_cases i <;> fin_cases j <;>
      dsimp [witnessUnitary3Mat] <;>
      field_simp <;>
      nlinarith [hsq]

/-- `witnessUnitary3Mat` bundled as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
noncomputable def witnessUnitary3 : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨witnessUnitary3Mat, Matrix.mem_unitaryGroup_iff'.mpr witnessUnitary3Mat_conjTranspose_mul_self⟩

/-- Non-vacuity witness for `exists_stem_milac_achieving_mimoCapacity` on a `3 × 3` MIMO channel
with `N_S = 2` streams and canonical stem-connected Tx and Rx MiLAC architectures. -/
theorem exists_stem_milac_achieving_mimoCapacity_witness :
    let σ : ℕ → ℝ := fun i ↦ if i = 0 then 2 else if i = 1 then 1 else 0
    let H : Matrix (Fin 3) (Fin 3) ℂ :=
      (witnessUnitary3 : Matrix (Fin 3) (Fin 3) ℂ) *
        Matrix.of (fun (i : Fin 3) (j : Fin 3) ↦
          if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
        (witnessUnitary3 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ
    ∃ (B_F : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℝ)
      (B_G : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ),
      IsLosslessReciprocalSusceptance (canonicalTxStemGraph 2 3) B_F ∧
      IsLosslessReciprocalSusceptance (canonicalRxStemGraph 3 2) B_G ∧
      ∀ (p : Fin 2 → ℝ) (P_T σ_sq : ℝ), 0 < σ_sq →
        achievableRate
          (milacPrecodingMatrix 1 (losslessReciprocalAdmittance B_F))
          (milacCombiningMatrix 1 (losslessReciprocalAdmittance B_G))
          H p P_T σ_sq =
        mimoCapacity (fun s ↦ σ s ^ 2) p P_T σ_sq := by
  intro σ H
  have hsub : (witnessUnitary3 : Matrix (Fin 3) (Fin 3) ℂ).submatrix
      id (Fin.castLE (by decide : 2 ≤ 3)) = txWitnessVBar := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [txWitnessVBar_apply, witnessUnitary3, witnessUnitary3Mat, Complex.ext_iff]
  have hnd_F : TxNonDegenerateOn (Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2 - 1))
      ((witnessUnitary3 : Matrix (Fin 3) (Fin 3) ℂ).submatrix
        id (Fin.castLE (by decide : 2 ≤ 3))) := by
    rw [hsub, txNonDegenerateOn_canonical_iff txWitnessVBar (by decide) (by decide)]
    exact txWitnessVBar_nonDegenerate
  have hnd_G : RxNonDegenerateOn (Finset.univ.filter (fun i : Fin 3 ↦ i.1 < 2 - 1))
      ((witnessUnitary3 : Matrix (Fin 3) (Fin 3) ℂ).submatrix
        id (Fin.castLE (by decide : 2 ≤ 3))) := by
    rw [rxNonDegenerateOn_def, ← txNonDegenerateOn_def]
    exact hnd_F
  exact exists_stem_milac_achieving_mimoCapacity
    (by decide) (by decide) (by decide) one_ne_zero
    (card_filter_fin_lt (by decide)) (isCenterGraphWith_centerGraph _)
    (card_filter_fin_lt (by decide)) (isCenterGraphWith_centerGraph _)
    H witnessUnitary3 witnessUnitary3 σ
    (fun i ↦ by dsimp [σ]; split_ifs <;> norm_num)
    rfl hnd_F hnd_G

end EndToEndCapacityAchievement

/-! ### 5. Sharpness of the Generic Imaginary-Part Non-Degeneracy Hypothesis -/

section NonDegeneracySharpness

/-- Purely real `3 × 2` semi-unitary matrix `[I₂; 0]` whose imaginary part vanishes identically,
witnessing necessity of the generic imaginary-part non-degeneracy hypothesis for universal
capacity achievement. -/
def realSemiUnitaryWitness : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 0]]

/-- Semi-unitarity `realSemiUnitaryWitnessᴴ * realSemiUnitaryWitness = 1`. -/
theorem realSemiUnitaryWitness_conjTranspose_mul_self :
    realSemiUnitaryWitnessᴴ * realSemiUnitaryWitness = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [realSemiUnitaryWitness]

/-- Vanishing imaginary part `imagTranspose realSemiUnitaryWitness = 0`. -/
@[simp]
theorem imagTranspose_realSemiUnitaryWitness :
    imagTranspose realSemiUnitaryWitness = 0 := by
  ext s j
  fin_cases s <;> fin_cases j <;> simp [realSemiUnitaryWitness]

/-- General counterexample showing that `IsTxCapacityAchieving Y₀ G` fails for **every** graph `G`
whenever `1 ≤ N_S ≤ N_T` and `Y₀ ≠ 0` (via the purely real semi-unitary matrix `[I_{N_S}; 0]`),
proving necessity of the generic imaginary-part non-degeneracy hypothesis `TxNonDegenerateOn`. -/
theorem not_isTxCapacityAchieving {N_S N_T : ℕ} (hNS : 1 ≤ N_S) (hST : N_S ≤ N_T)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) :
    ¬ IsTxCapacityAchieving Y₀ G := by
  intro hcap
  let V₀ : Matrix (Fin N_T) (Fin N_S) ℂ :=
    Matrix.of fun j s ↦ if (j : ℕ) = (s : ℕ) then 1 else 0
  have hV₀ : V₀ᴴ * V₀ = 1 := by
    ext s t
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hST s)]
    · by_cases hst : s = t
      · subst hst; simp [V₀]
      · have hne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
        simp [V₀, hst, hne]
    · intro j _ hj
      have hne : (j : ℕ) ≠ (s : ℕ) := fun h ↦ hj (Fin.ext h)
      simp [V₀, hne]
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  obtain ⟨B, hB, hΘ⟩ := hcap V₀ hV₀
  have hB1 : B.IsSymm := hB.1
  let B11 : Matrix (Fin N_S) (Fin N_S) ℝ := B.submatrix Sum.inl Sum.inl
  let B12 : Matrix (Fin N_S) (Fin N_T) ℝ := B.submatrix Sum.inl Sum.inr
  let B21 : Matrix (Fin N_T) (Fin N_S) ℝ := B.submatrix Sum.inr Sum.inl
  let B22 : Matrix (Fin N_T) (Fin N_T) ℝ := B.submatrix Sum.inr Sum.inr
  have hB_eq : B = Matrix.fromBlocks B11 B12 B21 B22 := by
    ext (i | i) (j | j) <;> rfl
  have h11 : B11.IsSymm := hB1.submatrix Sum.inl
  have h12 : B12ᵀ = B21 := by
    ext j i
    exact hB1.apply (Sum.inr j) (Sum.inl i)
  have h22 : B22.IsSymm := hB1.submatrix Sum.inr
  rw [hB_eq, tx_scattering_eq_iff_blocks hY₀ B11 B12 B21 B22 h11 h12 h22 V₀] at hΘ
  let s₀ : Fin N_S := ⟨0, hNS⟩
  have h00 := congrFun (congrFun hΘ.1 s₀) s₀
  have hJ0 : imagTranspose V₀ = 0 := by
    ext s j
    simp only [imagTranspose_apply, V₀, Matrix.of_apply]
    split_ifs <;> simp
  simp [hJ0, s₀, hY₀] at h00

/-- General counterexample showing that `IsRxCapacityAchieving Y₀ G` fails for **every** graph `G`
whenever `1 ≤ N_S ≤ N_R` and `Y₀ ≠ 0` (via the purely real semi-unitary matrix `[I_{N_S}; 0]`),
proving necessity of the generic imaginary-part non-degeneracy hypothesis `RxNonDegenerateOn`. -/
theorem not_isRxCapacityAchieving {N_R N_S : ℕ} (hNS : 1 ≤ N_S) (hSR : N_S ≤ N_R)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) :
    ¬ IsRxCapacityAchieving Y₀ G := by
  intro hcap
  let U₀ : Matrix (Fin N_R) (Fin N_S) ℂ :=
    Matrix.of fun i s ↦ if (i : ℕ) = (s : ℕ) then 1 else 0
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext s t
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hSR s)]
    · by_cases hst : s = t
      · subst hst; simp [U₀]
      · have hne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
        simp [U₀, hst, hne]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (s : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [U₀, hne]
    · intro hs
      exact absurd (Finset.mem_univ _) hs
  obtain ⟨B, hB, hΘ⟩ := hcap U₀ hU₀
  have hB1 : B.IsSymm := hB.1
  let B11 : Matrix (Fin N_R) (Fin N_R) ℝ := B.submatrix Sum.inl Sum.inl
  let B12 : Matrix (Fin N_R) (Fin N_S) ℝ := B.submatrix Sum.inl Sum.inr
  let B21 : Matrix (Fin N_S) (Fin N_R) ℝ := B.submatrix Sum.inr Sum.inl
  let B22 : Matrix (Fin N_S) (Fin N_S) ℝ := B.submatrix Sum.inr Sum.inr
  have hB_eq : B = Matrix.fromBlocks B11 B12 B21 B22 := by
    ext (i | i) (j | j) <;> rfl
  have h11 : B11.IsSymm := hB1.submatrix Sum.inl
  have h12 : B12ᵀ = B21 := by
    ext j i
    exact hB1.apply (Sum.inr j) (Sum.inl i)
  have h22 : B22.IsSymm := hB1.submatrix Sum.inr
  rw [hB_eq, rx_scattering_eq_iff_blocks hY₀ B11 B12 B21 B22 h11 h12 h22 U₀] at hΘ
  let s₀ : Fin N_S := ⟨0, hNS⟩
  have h00 := congrFun (congrFun hΘ.2.1 s₀) s₀
  have hJ0 : imagTranspose U₀ = 0 := by
    ext s i
    simp only [imagTranspose_apply, U₀, Matrix.of_apply]
    split_ifs <;> simp
  simp [hJ0, s₀] at h00
  exact hY₀ h00.symm

/-- Specialized `2 × 3` counterexample showing that `IsTxCapacityAchieving` fails on
`canonicalTxStemGraph 2 3`. -/
theorem not_isTxCapacityAchieving_canonicalTxStemGraph :
    ¬ IsTxCapacityAchieving 1 (canonicalTxStemGraph 2 3) :=
  not_isTxCapacityAchieving (by decide) (by decide) one_ne_zero (canonicalTxStemGraph 2 3)

/-- Specialized `3 × 2` counterexample showing that `IsRxCapacityAchieving` fails on
`canonicalRxStemGraph 3 2`. -/
theorem not_isRxCapacityAchieving_canonicalRxStemGraph :
    ¬ IsRxCapacityAchieving 1 (canonicalRxStemGraph 3 2) :=
  not_isRxCapacityAchieving (by decide) (by decide) one_ne_zero (canonicalRxStemGraph 3 2)

end NonDegeneracySharpness

end Papers.arxiv_2506_15052

end
