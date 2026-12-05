module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.Naimark
public import Papers.arxiv_2505_16457.DirectProductProtocol
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.QuantumInfoHelpers
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_16457.DirectProductCore

/-!
# Symmetry, Block-Diagonal CQ Domination, and Marginal Matching (`arXiv:2505.16457`)

This module supplies the structural lemmas feeding the single-step direct-product inequality in
`DirectProductStep.lean`:

1. Alice-side operator domination (`protocol_aliceFinal_domination`) obtained from
   `protocol_bobState_domination` by party-exchange symmetry.
2. Subset winning probability `winProbOn` and its monotonicity/boundary properties.
3. The generic block-diagonal classical–quantum relative-entropy domination bound
   `cq_domination_sum_relativeEntropy_le` shared symmetrically between Bob's and Alice's sides.
4. Coordinate-marginal CQ relative-entropy reindexing identities (`relativeEntropyReal_reindex`,
   `cq_left_coord_relativeEntropyReal_eq`, `cq_right_coord_relativeEntropyReal_eq`).

## Main definitions

* `Papers.arxiv_2505_16457.winProbOn`: probability that an interactive quantum protocol for
  `G.pow n` simultaneously wins all coordinates in a subset `C : Finset (Fin n)`.

## Main results

* `Papers.arxiv_2505_16457.protocol_aliceFinal_domination`:
  Alice-side counterpart of `protocol_bobFinal_domination` with factor `4^{q_B}`.
* `Papers.arxiv_2505_16457.cq_domination_sum_relativeEntropy_le`:
  block-diagonal CQ relative-entropy upper bound under operator domination.
* `Papers.arxiv_2505_16457.cq_left_coord_relativeEntropyReal_eq` and
  `Papers.arxiv_2505_16457.cq_right_coord_relativeEntropyReal_eq`:
  exact identification between single-coordinate pure-state CQ relative entropies and
  `coordinateQuantumMarginal` relative entropies.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

/-! ### Part 1: Alice-side domination by party-exchange symmetry -/

/-- Equivalence identifying Alice's register in the swapped protocol with Bob's register in `P`. -/
private def swapAliceRegEquiv {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (ιB : Type*) :
    BobReg dir t ιB ≃ AliceReg (fun r => !dir r) t ιB :=
  Equiv.prodCongr (Equiv.refl ιB)
    (Equiv.piCongrLeft' (fun _ => Bool)
      (Equiv.subtypeEquivRight fun j => by
        rw [aliceOwns_neg]; cases aliceOwns dir t j <;> simp))

/-- Equivalence identifying Bob's register in the swapped protocol with Alice's register in `P`. -/
private def swapBobRegEquiv {q : ℕ} (dir : Fin q → Bool) (t : ℕ) (ιA : Type*) :
    AliceReg dir t ιA ≃ BobReg (fun r => !dir r) t ιA :=
  Equiv.prodCongr (Equiv.refl ιA)
    (Equiv.piCongrLeft' (fun _ => Bool)
      (Equiv.subtypeEquivRight fun j => by
        rw [aliceOwns_neg]; cases aliceOwns dir t j <;> simp))

/-- Auxiliary party-swapped protocol (with trivial `Unit` measurements) preserving the state
evolution of `P` with Alice and Bob exchanged. -/
private noncomputable def swapRawProtocol {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) : QuantumProtocol Y X Unit Unit ιB ιA where
  qubits := P.qubits
  dir := fun j => !P.dir j
  initState := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm ιA ιB) P.initState
  norm_initState := by rw [LinearIsometryEquiv.norm_map, P.norm_initState]
  aliceStep t y := reindexUnitary (swapAliceRegEquiv P.dir t.1 ιB) (P.bobStep t y)
  bobStep t x := reindexUnitary (swapBobRegEquiv P.dir t.1 ιA) (P.aliceStep t x)
  alicePOVM _ := POVM.const ()
  bobPOVM _ := POVM.const ()

private theorem swapRawProtocol_stateAt {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.qubits + 1) (a : ιA) (b : ιB) (m : BitString P.qubits),
      ((swapRawProtocol P).stateAt y x t ht).ofLp ((b, a), m) =
        (P.stateAt x y t ht).ofLp ((a, b), m)
  | 0, _, a, b, m => by
    change (prodState
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm ιA ιB) P.initState)
        (ket (fun _ : Fin P.qubits => false))).ofLp ((b, a), m) =
      (prodState P.initState (ket (fun _ : Fin P.qubits => false))).ofLp ((a, b), m)
    simp [prodState_apply]
  | t + 1, ht, a, b, m => by
    have ih := swapRawProtocol_stateAt P x y t (Nat.le_of_succ_le ht)
    let eP := splitEquiv P.dir t ιA ιB
    let eS := splitEquiv (fun r => !P.dir r) t ιB ιA
    let eSwap : TotalReg P.qubits ιA ιB ≃ TotalReg P.qubits ιB ιA :=
      (Equiv.prodComm ιA ιB).prodCongr (Equiv.refl (BitString P.qubits))
    change ((Matrix.reindex eS.symm eS.symm
        (((swapRawProtocol P).aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ y).1 ⊗ₖ
          ((swapRawProtocol P).bobStep ⟨t, Nat.lt_of_succ_le ht⟩ x).1)) *ᵥ
        ((swapRawProtocol P).stateAt y x t (Nat.le_of_succ_le ht)).ofLp) ((b, a), m) =
      ((Matrix.reindex eP.symm eP.symm
        ((P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x).1 ⊗ₖ
          (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y).1)) *ᵥ
        (P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp) ((a, b), m)
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.kroneckerMap_apply]
    rw [← eSwap.sum_comp]
    refine Finset.sum_congr rfl fun ⟨⟨a', b'⟩, m'⟩ _ => ?_
    change (((P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y : Matrix _ _ ℂ)
        ((swapAliceRegEquiv P.dir t ιB).symm (eS ((b, a), m)).1)
        ((swapAliceRegEquiv P.dir t ιB).symm (eS ((b', a'), m')).1) *
      (P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x : Matrix _ _ ℂ)
        ((swapBobRegEquiv P.dir t ιA).symm (eS ((b, a), m)).2)
        ((swapBobRegEquiv P.dir t ιA).symm (eS ((b', a'), m')).2)) *
      ((swapRawProtocol P).stateAt y x t (Nat.le_of_succ_le ht)).ofLp ((b', a'), m')) = _
    rw [ih a' b' m']
    have hA : ∀ (a₁ : ιA) (b₁ : ιB) (m₁ : BitString P.qubits),
        (swapBobRegEquiv P.dir t ιA).symm (eS ((b₁, a₁), m₁)).2 = (eP ((a₁, b₁), m₁)).1 :=
      fun _ _ _ => rfl
    have hB : ∀ (a₁ : ιA) (b₁ : ιB) (m₁ : BitString P.qubits),
        (swapAliceRegEquiv P.dir t ιB).symm (eS ((b₁, a₁), m₁)).1 = (eP ((a₁, b₁), m₁)).2 :=
      fun _ _ _ => rfl
    rw [hA a b m, hA a' b' m', hB a b m, hB a' b' m']
    ring

/-- Alice-side final-step operator domination (counterpart of `protocol_bobFinal_domination`):
there exists a density matrix `σA` on `X × (AliceReg P.dir q ιA × A)` independent of Bob's input
`y` such that for EVERY `y : Y`, Alice's post-Naimark reduced state is bounded by
`4^{q_B} • σA` where `q_B = aliceToBobCount (fun j => !P.dir j) P.qubits`. -/
theorem protocol_aliceFinal_domination {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Nonempty ιA] [Nonempty ιB] [Nonempty X]
    (P : QuantumProtocol X Y A B ιA ιB) (pX : PMF X) :
    let q := P.qubits
    let aliceDilated (y : Y) :
        EuclideanSpace ℂ ((X × (AliceReg P.dir q ιA × A)) × (BobReg P.dir q ιB × B)) :=
      WithLp.toLp 2 fun ⟨⟨x, pA⟩, pB⟩ =>
        ((Real.sqrt (pX x).toReal : ℝ) : ℂ) *
          ((((P.alicePOVM x).naimarkIsometry ⊗ₖ (P.bobPOVM y).naimarkIsometry) *ᵥ
            (P.finalBipartiteState x y).ofLp) (pA, pB))
    ∃ σA : Matrix (X × (AliceReg P.dir q ιA × A)) (X × (AliceReg P.dir q ιA × A)) ℂ,
      IsDensityMatrix σA ∧
      ∀ y : Y, partialTraceRight (pureState (aliceDilated y)) ≤
        ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σA := by
  classical
  intro q aliceDilated
  obtain ⟨σS, hσS_dm, hσS_le⟩ :=
    protocol_bobState_domination (swapRawProtocol P) pX q le_rfl
  let eB : (X × AliceReg P.dir q ιA) ≃ (X × BobReg (fun j => !P.dir j) q ιA) :=
    Equiv.prodCongr (Equiv.refl X) (swapBobRegEquiv P.dir q ιA)
  let σ : Matrix (X × AliceReg P.dir q ιA) (X × AliceReg P.dir q ιA) ℂ := σS.submatrix eB eB
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨hσS_dm.posSemidef.submatrix eB, ?_⟩
    simp only [σ, Matrix.trace, Matrix.diag_apply]
    exact (eB.sum_comp (fun p => σS p p)).trans hσS_dm.trace_eq_one
  let WA : Matrix (X × AliceReg P.dir q ιA) (X × AliceReg P.dir q ιA) ℂ :=
    Matrix.of fun ⟨x, a⟩ ⟨x', a'⟩ =>
      if x = x' then (P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x : Matrix _ _ ℂ) a a' else 0
  have hWA_mem : WA ∈ unitaryGroup (X × AliceReg P.dir q ιA) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨x, a⟩ ⟨x', a'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, WA]
    rw [Fintype.sum_prod_type]
    by_cases hx : x = x'
    · subst hx
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hU := (Matrix.mem_unitaryGroup_iff).mp (P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x).2
        have hent := congrFun (congrFun hU a) a'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
      · intro x'' _ hx''; simp [Ne.symm hx'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun a'' _ => ?_
      by_cases h1 : x = x''
      · subst h1; simp [Ne.symm hx]
      · simp [h1]
  let VA : Matrix (X × (AliceReg P.dir q ιA × A)) (X × AliceReg P.dir q ιA) ℂ :=
    Matrix.of fun ⟨x, a⟩ ⟨x', a'⟩ =>
      if x = x' then (P.alicePOVM x).naimarkIsometry a a' else 0
  have hVA_iso : VAᴴ * VA = 1 := by
    ext ⟨x, a⟩ ⟨x', a'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, VA]
    rw [Fintype.sum_prod_type]
    by_cases hx : x = x'
    · subst hx
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hI := (P.alicePOVM x).conjTranspose_naimarkIsometry_mul
        have hent := congrFun (congrFun hI a) a'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
      · intro x'' _ hx''; simp [hx'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Prod.mk.injEq, hx, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x'' _ => Finset.sum_eq_zero fun a'' _ => ?_
      by_cases h1 : x'' = x
      · subst h1; simp [hx]
      · simp [h1]
  let σW := WA * σ * WAᴴ
  have hσW_dm : IsDensityMatrix σW := hσ_dm.conj_unitary hWA_mem
  refine ⟨VA * σW * VAᴴ, hσW_dm.conj_isometry hVA_iso, fun y => ?_⟩
  let ρPre : Matrix (X × AliceReg P.dir q ιA) (X × AliceReg P.dir q ιA) ℂ :=
    (bobStateAt (swapRawProtocol P) pX y q (Nat.le_succ q) q).submatrix eB eB
  have hpre_le : ρPre ≤ ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σ := by
    have h1 := hσS_le y
    rw [Matrix.le_iff] at h1 ⊢
    exact h1.submatrix eB
  have hpt_eq : partialTraceRight (pureState (aliceDilated y)) =
      (VA * WA) * ρPre * (VA * WA)ᴴ := by
    let UB : Matrix (BobReg P.dir q ιB) (BobReg P.dir q ιB) ℂ :=
      (P.bobStep ⟨q, Nat.lt_succ_self q⟩ y : Matrix _ _ ℂ)
    let VB : Matrix (BobReg P.dir q ιB × B) (BobReg P.dir q ιB) ℂ :=
      (P.bobPOVM y).naimarkIsometry
    have hIsoB : (VB * UB)ᴴ * (VB * UB) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc VBᴴ,
        (P.bobPOVM y).conjTranspose_naimarkIsometry_mul, one_mul,
        ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp (P.bobStep ⟨q, Nat.lt_succ_self q⟩ y).2]
    have hB_cancel : ∀ (j₁ j₂ : BobReg P.dir q ιB),
        ∑ pB : BobReg P.dir q ιB × B,
          (VB * UB) pB j₁ * star ((VB * UB) pB j₂) = if j₂ = j₁ then (1 : ℂ) else 0 :=
      fun j₁ j₂ => by
        have hent := congrFun (congrFun hIsoB j₂) j₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using hent
    let st (x₁ : X) (iA : AliceReg P.dir q ιA) (iB : BobReg P.dir q ιB) : ℂ :=
      (P.stateAt x₁ y q (Nat.le_succ q)).ofLp ((splitEquiv P.dir q ιA ιB).symm (iA, iB))
    have hact : ∀ (x₁ : X) (pA : AliceReg P.dir q ιA × A) (pB : BobReg P.dir q ιB × B),
        (((P.alicePOVM x₁).naimarkIsometry ⊗ₖ (P.bobPOVM y).naimarkIsometry) *ᵥ
          (P.finalBipartiteState x₁ y).ofLp) (pA, pB) =
        ∑ iA : AliceReg P.dir q ιA, ∑ iB : BobReg P.dir q ιB,
          ((P.alicePOVM x₁).naimarkIsometry *
            (P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x₁).1) pA iA *
          (VB * UB) pB iB * st x₁ iA iB := by
      intro x₁ pA pB
      let e := splitEquiv P.dir q ιA ιB
      have hfin : (P.finalBipartiteState x₁ y).ofLp =
          (((P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x₁).1 ⊗ₖ UB) *ᵥ
            (fun r => (P.stateAt x₁ y q (Nat.le_succ q)).ofLp (e.symm r))) := by
        funext r
        change ((Matrix.reindex e.symm e.symm
          (((P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x₁).1 ⊗ₖ UB))) *ᵥ
          (P.stateAt x₁ y q (Nat.le_succ q)).ofLp) (e.symm r) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Equiv.apply_symm_apply]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun r' _ => by simp
      rw [hfin, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rfl
    have hVW : ∀ (x₁ x₂ : X) (pA : AliceReg P.dir q ιA × A) (iA : AliceReg P.dir q ιA),
        (VA * WA) (x₁, pA) (x₂, iA) =
          if x₁ = x₂ then
            ((P.alicePOVM x₁).naimarkIsometry *
              (P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x₁).1) pA iA
          else 0 := by
      intro x₁ x₂ pA iA
      simp only [Matrix.mul_apply, VA, WA, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      by_cases hx : x₁ = x₂
      · subst hx
        rw [Finset.sum_eq_single x₁]
        · simp only [↓reduceIte]; rfl
        · intro x' _ hx'; simp [Ne.symm hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hx, ↓reduceIte]
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun a' _ => ?_
        by_cases h1 : x₁ = x'
        · subst h1; simp [hx]
        · simp [h1]
    have hρPre : ∀ (x₁ x₂ : X) (iA₁ iA₂ : AliceReg P.dir q ιA),
        ρPre (x₁, iA₁) (x₂, iA₂) =
          ∑ iB : BobReg P.dir q ιB,
            ((Real.sqrt (pX x₁).toReal : ℝ) : ℂ) * st x₁ iA₁ iB *
            star (((Real.sqrt (pX x₂).toReal : ℝ) : ℂ) * st x₂ iA₂ iB) := by
      intro x₁ x₂ iA₁ iA₂
      let i₁ : X × BobReg (swapRawProtocol P).dir (swapRawProtocol P).qubits ιA := eB (x₁, iA₁)
      let i₂ : X × BobReg (swapRawProtocol P).dir (swapRawProtocol P).qubits ιA := eB (x₂, iA₂)
      change bobStateAt (swapRawProtocol P) pX y (swapRawProtocol P).qubits
          (Nat.le_succ _) (swapRawProtocol P).qubits i₁ i₂ = _
      rw [bobStateAt_apply]
      let eA_sw : BobReg P.dir q ιB ≃
          AliceReg (swapRawProtocol P).dir (swapRawProtocol P).qubits ιB :=
        swapAliceRegEquiv P.dir q ιB
      rw [← eA_sw.sum_comp]
      refine Finset.sum_congr rfl fun iB _ => ?_
      have hidx : ∀ (x' : X) (iA' : AliceReg P.dir q ιA),
          ((swapRawProtocol P).stateAt y x' (swapRawProtocol P).qubits (Nat.le_succ _)).ofLp
            ((splitEquiv (swapRawProtocol P).dir (swapRawProtocol P).qubits ιB ιA).symm
              (eA_sw iB, (eB (x', iA')).2)) =
          st x' iA' iB := by
        intro x' iA'
        have hpair :
            (splitEquiv (swapRawProtocol P).dir (swapRawProtocol P).qubits ιB ιA).symm
              (eA_sw iB, (eB (x', iA')).2) =
            ((iB.1, iA'.1), ((splitEquiv P.dir q ιA ιB).symm (iA', iB)).2) := by
          ext
          · rfl
          · rfl
          · rename_i j
            let j' : Fin q := j
            change (if h : aliceOwns (fun r => !P.dir r) q j' = true then
                (swapAliceRegEquiv P.dir q ιB iB).2 ⟨j', h⟩
              else (swapBobRegEquiv P.dir q ιA iA').2 ⟨j', Bool.eq_false_iff.mpr h⟩) =
              if h : aliceOwns P.dir q j' = true then iA'.2 ⟨j', h⟩
              else iB.2 ⟨j', Bool.eq_false_iff.mpr h⟩
            by_cases hown : aliceOwns P.dir q j' = true
            · have hnot : ¬ (aliceOwns (fun r => !P.dir r) q j' = true) := by
                rw [aliceOwns_neg, hown]; simp
              simp only [hown, hnot, ↓reduceDIte]; rfl
            · have hnot : aliceOwns (fun r => !P.dir r) q j' = true := by
                rw [aliceOwns_neg, Bool.eq_false_iff.mpr hown]; rfl
              simp only [hown, hnot, ↓reduceDIte]; rfl
        rw [hpair]
        exact swapRawProtocol_stateAt P x' y q (Nat.le_succ q) iA'.1 iB.1
          ((splitEquiv P.dir q ιA ιB).symm (iA', iB)).2
      change ((Real.sqrt (pX x₁).toReal : ℝ) : ℂ) *
          ((swapRawProtocol P).stateAt y x₁ (swapRawProtocol P).qubits (Nat.le_succ _)).ofLp
            ((splitEquiv (swapRawProtocol P).dir (swapRawProtocol P).qubits ιB ιA).symm
              (eA_sw iB, (eB (x₁, iA₁)).2)) *
          star (((Real.sqrt (pX x₂).toReal : ℝ) : ℂ) *
            ((swapRawProtocol P).stateAt y x₂ (swapRawProtocol P).qubits (Nat.le_succ _)).ofLp
              ((splitEquiv (swapRawProtocol P).dir (swapRawProtocol P).qubits ιB ιA).symm
                (eA_sw iB, (eB (x₂, iA₂)).2))) = _
      rw [hidx x₁ iA₁, hidx x₂ iA₂]
    ext ⟨x, pA⟩ ⟨x', pA'⟩
    simp only [partialTraceRight_apply, pureState_apply, aliceDilated]
    simp_rw [hact]
    let MA (x₁ : X) := (P.alicePOVM x₁).naimarkIsometry *
      (P.aliceStep ⟨q, Nat.lt_succ_self q⟩ x₁).1
    have hlhs :
        ∑ pB : BobReg P.dir q ιB × B,
          ((Real.sqrt (pX x).toReal : ℝ) : ℂ) *
            (∑ iA₁, ∑ iB₁, MA x pA iA₁ * (VB * UB) pB iB₁ * st x iA₁ iB₁) *
          star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) *
            (∑ iA₂, ∑ iB₂, MA x' pA' iA₂ * (VB * UB) pB iB₂ * st x' iA₂ iB₂)) =
        ∑ iA₂ : AliceReg P.dir q ιA, ∑ iA₁ : AliceReg P.dir q ιA,
          MA x pA iA₁ *
          (∑ iB : BobReg P.dir q ιB,
            ((Real.sqrt (pX x).toReal : ℝ) : ℂ) * st x iA₁ iB *
            star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) * st x' iA₂ iB)) *
          star (MA x' pA' iA₂) := by
      calc ∑ pB : BobReg P.dir q ιB × B,
            ((Real.sqrt (pX x).toReal : ℝ) : ℂ) *
              (∑ iA₁, ∑ iB₁, MA x pA iA₁ * (VB * UB) pB iB₁ * st x iA₁ iB₁) *
            star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) *
              (∑ iA₂, ∑ iB₂, MA x' pA' iA₂ * (VB * UB) pB iB₂ * st x' iA₂ iB₂))
          = ∑ pB, ∑ iA₁, ∑ iB₁, ∑ iA₂, ∑ iB₂,
              ((VB * UB) pB iB₁ * star ((VB * UB) pB iB₂)) *
              (MA x pA iA₁ *
                (((Real.sqrt (pX x).toReal : ℝ) : ℂ) * st x iA₁ iB₁ *
                star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) * st x' iA₂ iB₂)) *
                star (MA x' pA' iA₂)) := by
            refine Finset.sum_congr rfl fun pB _ => ?_
            simp_rw [star_mul', star_sum]
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun iA₁ _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun iB₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun iA₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun iB₂ _ => by simp only [star_mul']; ring
        _ = ∑ iA₁, ∑ iB₁, ∑ iA₂, ∑ iB₂,
              (∑ pB, (VB * UB) pB iB₁ * star ((VB * UB) pB iB₂)) *
              (MA x pA iA₁ *
                (((Real.sqrt (pX x).toReal : ℝ) : ℂ) * st x iA₁ iB₁ *
                star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) * st x' iA₂ iB₂)) *
                star (MA x' pA' iA₂)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iA₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₁ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iA₂ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₂ _ => ?_
            rw [← Finset.sum_mul]
        _ = ∑ iA₁, ∑ iB₁, ∑ iA₂,
              MA x pA iA₁ *
                (((Real.sqrt (pX x).toReal : ℝ) : ℂ) * st x iA₁ iB₁ *
                star (((Real.sqrt (pX x').toReal : ℝ) : ℂ) * st x' iA₂ iB₁)) *
                star (MA x' pA' iA₂) := by
            refine Finset.sum_congr rfl fun iA₁ _ => Finset.sum_congr rfl fun iB₁ _ =>
              Finset.sum_congr rfl fun iA₂ _ => ?_
            rw [Finset.sum_eq_single iB₁]
            · rw [hB_cancel iB₁ iB₁]; simp
            · intro iB₂ _ hi; rw [hB_cancel iB₁ iB₂]; simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by
            conv_lhs => arg 2; ext iA₁; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun iA₂ _ => Finset.sum_congr rfl fun iA₁ _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [hlhs]
    symm
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
    · refine Finset.sum_congr rfl fun iA₂ _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun iA₁ _ => ?_
        rw [hVW x x pA iA₁, hVW x' x' pA' iA₂, hρPre x x' iA₁ iA₂]
        simp [MA]
      · intro x₁ _ hx₁
        refine Finset.sum_eq_zero fun iA₁ _ => by rw [hVW x x₁ pA iA₁]; simp [Ne.symm hx₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₂ _ hx₂
      refine Finset.sum_eq_zero fun iA₂ _ => by rw [hVW x' x₂ pA' iA₂]; simp [Ne.symm hx₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpt_eq]
  have hconj_le : (VA * WA) * ρPre * (VA * WA)ᴴ ≤
      (VA * WA) * (((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σ) * (VA * WA)ᴴ := by
    rw [Matrix.le_iff] at hpre_le ⊢
    have heq :
        (VA * WA) * (((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σ) * (VA * WA)ᴴ -
        (VA * WA) * ρPre * (VA * WA)ᴴ =
        (VA * WA) * ((((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σ) - ρPre) *
          (VA * WA)ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    exact hpre_le.mul_mul_conjTranspose_same (VA * WA)
  refine hconj_le.trans_eq ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [σW, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Part 2: `winProbOn` and generic CQ relative-entropy domination bound -/

/-- Probability that an interactive quantum protocol `P` for `G.pow n` simultaneously wins all
coordinates in a subset `C : Finset (Fin n)`. -/
@[expose] noncomputable def winProbOn {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) (C : Finset (Fin n)) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → Y,
    (((G.pow n).questions (x, y)).toReal) *
      ∑ a : Fin n → A, ∑ b : Fin n → B,
        @ite ℝ (∀ j ∈ C, G.accepts (x j) (y j) (a j) (b j)) (Classical.propDecidable _)
          (P.answers x y (a, b)).toReal 0

/-- Explicit finite-sum formula for `winProbOn` using any decidability instance for `G.accepts`. -/
theorem winProbOn_eq_sum {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) (C : Finset (Fin n))
    [∀ x y a b, Decidable (G.accepts x y a b)] :
    winProbOn P G C =
      ∑ x : Fin n → X, ∑ y : Fin n → Y,
        (((G.pow n).questions (x, y)).toReal) *
          ∑ a : Fin n → A, ∑ b : Fin n → B,
            if ∀ j ∈ C, G.accepts (x j) (y j) (a j) (b j) then
              (P.answers x y (a, b)).toReal
            else 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  by_cases h : ∀ j ∈ C, G.accepts (x j) (y j) (a j) (b j) <;> simp [h]

/-- `winProbOn` is always nonnegative. -/
theorem winProbOn_nonneg {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) (C : Finset (Fin n)) : 0 ≤ winProbOn P G C := by
  classical
  rw [winProbOn_eq_sum]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  split_ifs <;> positivity

/-- Winning on the empty coordinate set has probability `1`. -/
theorem winProbOn_empty {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) : winProbOn P G ∅ = 1 := by
  classical
  rw [winProbOn_eq_sum]
  simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte]
  have h1 : ∀ x y, ∑ a : Fin n → A, ∑ b : Fin n → B, (P.answers x y (a, b)).toReal = 1 := by
    intro x y
    rw [← Fintype.sum_prod_type']
    exact Probability.PMF.sum_toReal (P.answers x y)
  simp_rw [h1, mul_one]
  rw [← Fintype.sum_prod_type']
  exact Probability.PMF.sum_toReal (G.pow n).questions

/-- Winning on all coordinates `Finset.univ` equals `P.gameWinProb (G.pow n)`. -/
theorem winProbOn_univ {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) : winProbOn P G Finset.univ = P.gameWinProb (G.pow n) := by
  classical
  rw [P.gameWinProb_eq_sum (G.pow n), winProbOn_eq_sum]
  simp only [TwoProverGame.pow, Finset.mem_univ, forall_const]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  by_cases h : ∀ j : Fin n, G.accepts (x j) (y j) (a j) (b j) <;> simp [h]

/-- `winProbOn` is antitonic with respect to the coordinate subset `C`. -/
theorem winProbOn_anti {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) {C₁ C₂ : Finset (Fin n)} (h : C₁ ⊆ C₂) :
    winProbOn P G C₂ ≤ winProbOn P G C₁ := by
  classical
  rw [winProbOn_eq_sum, winProbOn_eq_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
      ENNReal.toReal_nonneg
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (fun j hj => h2 j (h hj)) h1
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `winProbOn` is bounded above by `1`. -/
theorem winProbOn_le_one {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (G : TwoProverGame X Y A B) (C : Finset (Fin n)) : winProbOn P G C ≤ 1 := by
  rw [← winProbOn_empty P G]
  exact winProbOn_anti P G (Finset.empty_subset C)

/-- A positive semidefinite complex matrix with zero trace is identically zero. -/
private theorem eq_zero_of_posSemidef_trace_re_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  classical
  let S : Matrix ι ι ℂ := CFC.sqrt A
  have hAnn : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hSnn : (0 : Matrix ι ι ℂ) ≤ S := CFC.sqrt_nonneg A
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hSnn
  have hSS : Sᴴ * S = A := by
    rw [hSpsd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A hAnn
  have hsum : ∑ i : ι, ∑ j : ι, ‖S i j‖ ^ 2 = 0 := by
    have htr_eq : A.trace.re = ∑ i : ι, ∑ j : ι, ‖S i j‖ ^ 2 := by
      rw [← hSS, Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [← htr_eq, htr]
  have hS0 : S = 0 := by
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp h1 j (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  rw [← hSS, hS0, Matrix.mul_zero]

/-- Multiplication by a nonnegative real distributes over addition in `WithTop ℝ`. -/
theorem withTop_mul_add {a : ℝ} (ha : 0 ≤ a) (x y : WithTop ℝ) :
    (a : WithTop ℝ) * (x + y) = (a : WithTop ℝ) * x + (a : WithTop ℝ) * y := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have hnz : (a : WithTop ℝ) ≠ 0 := by exact_mod_cast ha0
    cases x with
    | top => simp [WithTop.mul_top hnz]
    | coe rx =>
      cases y with
      | top => simp [WithTop.mul_top hnz]
      | coe ry =>
        rw [← WithTop.coe_add, ← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_mul,
          ← WithTop.coe_add, mul_add]

/-- Multiplication by a nonnegative real distributes over finite sums in `WithTop ℝ`. -/
theorem withTop_mul_sum {α : Type*} (s : Finset α) {a : ℝ} (ha : 0 ≤ a) (f : α → WithTop ℝ) :
    (a : WithTop ℝ) * ∑ i ∈ s, f i = ∑ i ∈ s, (a : WithTop ℝ) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, withTop_mul_add ha, ih, Finset.sum_insert hi]

private theorem withTop_mul_le_mul_left {a : ℝ} (ha : 0 ≤ a) {x y : WithTop ℝ} (h : x ≤ y) :
    (a : WithTop ℝ) * x ≤ (a : WithTop ℝ) * y := by
  cases x with
  | top =>
    have hy : y = ⊤ := top_unique h
    rw [hy]
  | coe rx =>
    cases y with
    | top =>
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hnz : (a : WithTop ℝ) ≠ 0 := by exact_mod_cast ha0
        rw [WithTop.mul_top hnz]; exact le_top
    | coe ry =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_le_coe]
      exact mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp h) ha

/-- **Generic block-diagonal CQ relative-entropy domination bound** (applied symmetrically to both
Bob's side and Alice's side): given transcript-conditioned states `(pD, qXbar, ρB)` dominated by
`c / pC` times a product reference `(pXC, pX^{\otimes m}, σB_slice)`, the sum of expected
coordinate-wise CQ relative entropies is at most `log (1 / pC) + log |AC| + log c`. -/
theorem cq_domination_sum_relativeEntropy_le
    {XC YC AC BC X ι : Type*} {m : ℕ}
    [Fintype XC] [Fintype YC] [Fintype AC] [Fintype BC]
    [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    [Nonempty AC] [Nonempty ι]
    (pXC : PMF XC) (pX : PMF X)
    (pD : PMF (XC × YC × AC × BC))
    (qXbar : (XC × YC × AC × BC) → PMF (Fin m → X))
    (ρB : (XC × YC × AC × BC) → (Fin m → X) → Matrix ι ι ℂ)
    (hρB : ∀ d xbar, IsDensityMatrix (ρB d xbar))
    (σB_slice : YC × BC → Matrix ι ι ℂ)
    (hσB_psd : ∀ ycbc, (σB_slice ycbc).PosSemidef)
    (hσB_tr : ∑ ycbc : YC × BC, (σB_slice ycbc).trace = 1)
    {pC c : ℝ} (hpC : 0 < pC) (hc : 0 < c)
    (hdom : ∀ (d : XC × YC × AC × BC) (xbar : Fin m → X),
      ((pD d).toReal * (qXbar d xbar).toReal) • ρB d xbar ≤
        (c / pC * (pXC d.1).toReal * ((Probability.PMF.pi fun _ : Fin m => pX) xbar).toReal) •
          σB_slice (d.2.1, d.2.2.2)) :
    ∑ k : Fin m, ∑ d : XC × YC × AC × BC,
      ((pD d).toReal : WithTop ℝ) *
        relativeEntropy
          (classicalQuantumState ((qXbar d).map fun x => x k)
            (coordinateQuantumMarginal (qXbar d) (ρB d) k))
          (classicalQuantumState pX
            (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d)))) ≤
      ((Real.log (1 / pC) + Real.log (Fintype.card AC : ℝ) + Real.log c : ℝ) : WithTop ℝ) := by
  classical
  let D := XC × YC × AC × BC
  let pXbar : PMF (Fin m → X) := Probability.PMF.pi fun _ : Fin m => pX
  let wB (ycbc : YC × BC) : ℝ := (σB_slice ycbc).trace.re
  have hwB_nn : ∀ ycbc, 0 ≤ wB ycbc := fun ycbc =>
    (Complex.nonneg_iff.mp (hσB_psd ycbc).trace_nonneg).1
  have hwB_sum : ∑ ycbc : YC × BC, wB ycbc = 1 := by
    simp only [wB, ← Complex.re_sum, hσB_tr, Complex.one_re]
  let σB_norm (ycbc : YC × BC) : Matrix ι ι ℂ :=
    if 0 < wB ycbc then (wB ycbc)⁻¹ • σB_slice ycbc else maxMixed ι
  have hσB_norm_dm : ∀ ycbc, IsDensityMatrix (σB_norm ycbc) := fun ycbc => by
    dsimp only [σB_norm]
    split_ifs with hw
    · refine ⟨(hσB_psd ycbc).smul (inv_nonneg.mpr hw.le), ?_⟩
      rw [Matrix.trace_smul, Complex.real_smul]
      have him : (σB_slice ycbc).trace.im = 0 :=
        ((Complex.nonneg_iff.mp (hσB_psd ycbc).trace_nonneg).2).symm
      have htrC : (σB_slice ycbc).trace = (wB ycbc : ℂ) := Complex.ext rfl him
      rw [htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ hw.ne', Complex.ofReal_one]
    · exact isDensityMatrix_maxMixed ι
  have hσB_recover : ∀ ycbc, wB ycbc • σB_norm ycbc = σB_slice ycbc := fun ycbc => by
    dsimp only [σB_norm]
    split_ifs with hw
    · rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
    · have hw0 : wB ycbc = 0 := le_antisymm (not_lt.mp hw) (hwB_nn ycbc)
      rw [hw0, zero_smul]
      exact (eq_zero_of_posSemidef_trace_re_eq_zero (hσB_psd ycbc) hw0).symm
  have hAC_pos : (0 : ℝ) < Fintype.card AC := Nat.cast_pos.mpr Fintype.card_pos
  let pD_ref_fn (d : D) : ℝ := (pXC d.1).toReal / (Fintype.card AC : ℝ) * wB (d.2.1, d.2.2.2)
  have hpD_ref_nn : ∀ d, 0 ≤ pD_ref_fn d := fun d =>
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg hAC_pos.le) (hwB_nn _)
  have hpD_ref_sum : ∑ d : D, ENNReal.ofReal (pD_ref_fn d) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hpD_ref_nn d)]
    have hsum1 : ∑ d : D, pD_ref_fn d = 1 := by
      simp only [D, pD_ref_fn, Fintype.sum_prod_type]
      have h1 : ∀ xC : XC,
          ∑ yC : YC, ∑ aC : AC, ∑ bC : BC,
            (pXC xC).toReal / (Fintype.card AC : ℝ) * wB (yC, bC) = (pXC xC).toReal := by
        intro xC
        have hswap : ∀ yC : YC,
            ∑ aC : AC, ∑ bC : BC, (pXC xC).toReal / (Fintype.card AC : ℝ) * wB (yC, bC) =
            (pXC xC).toReal * ∑ bC : BC, wB (yC, bC) := by
          intro yC
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            ← mul_assoc, mul_div_cancel₀ _ hAC_pos.ne']
        simp_rw [hswap, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type', hwB_sum, mul_one]
      simp_rw [h1, Probability.PMF.sum_toReal pXC]
    rw [hsum1, ENNReal.ofReal_one]
  let pD_ref : PMF D := PMF.ofFintype (fun d => ENNReal.ofReal (pD_ref_fn d)) hpD_ref_sum
  have hpD_ref_toReal : ∀ d, (pD_ref d).toReal = pD_ref_fn d := fun d => by
    simp [pD_ref, ENNReal.toReal_ofReal (hpD_ref_nn d)]
  let ρ_d (d : D) : Matrix (ι × (Fin m → X)) (ι × (Fin m → X)) ℂ :=
    classicalQuantumState (qXbar d) (ρB d)
  let σ_d (d : D) : Matrix (ι × (Fin m → X)) (ι × (Fin m → X)) ℂ :=
    classicalQuantumState pXbar (fun _ => σB_norm (d.2.1, d.2.2.2))
  have hρ_d_dm : ∀ d, IsDensityMatrix (ρ_d d) :=
    fun d => isDensityMatrix_classicalQuantumState (qXbar d) (hρB d)
  have hσ_d_dm : ∀ d, IsDensityMatrix (σ_d d) :=
    fun d => isDensityMatrix_classicalQuantumState pXbar (fun _ => hσB_norm_dm _)
  let α : ℝ := pC / ((Fintype.card AC : ℝ) * c)
  have hα_pos : 0 < α := div_pos hpC (mul_pos hAC_pos hc)
  have hglobal_le :
      α • classicalQuantumState pD ρ_d ≤ classicalQuantumState pD_ref σ_d := by
    have hsmul_bd : α • classicalQuantumState pD ρ_d =
        Matrix.blockDiagonal (fun d => (α * (pD d).toReal) • ρ_d d) := by
      ext ⟨p, d₁⟩ ⟨q, d₂⟩
      simp only [classicalQuantumState, Matrix.smul_apply, Matrix.blockDiagonal_apply]
      by_cases hd : d₁ = d₂
      · subst hd; simp [mul_smul]
      · simp [hd]
    rw [hsmul_bd, classicalQuantumState]
    refine Matrix.blockDiagonal_mono fun d => ?_
    have hinner_l : (α * (pD d).toReal) • ρ_d d =
        Matrix.blockDiagonal (fun xbar =>
          (α * ((pD d).toReal * (qXbar d xbar).toReal)) • ρB d xbar) := by
      ext ⟨i, x₁⟩ ⟨j, x₂⟩
      simp only [ρ_d, classicalQuantumState, Matrix.smul_apply, Matrix.blockDiagonal_apply]
      by_cases hx : x₁ = x₂
      · subst hx; simp [mul_smul]
      · simp [hx]
    have hinner_r : (pD_ref d).toReal • σ_d d =
        Matrix.blockDiagonal (fun xbar =>
          ((pXC d.1).toReal / (Fintype.card AC : ℝ) * (pXbar xbar).toReal) •
            σB_slice (d.2.1, d.2.2.2)) := by
      ext ⟨i, x₁⟩ ⟨j, x₂⟩
      simp only [σ_d, classicalQuantumState, Matrix.smul_apply, Matrix.blockDiagonal_apply,
        hpD_ref_toReal, pD_ref_fn]
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [↓reduceIte]
        have hrec := congrFun (congrFun (hσB_recover (d.2.1, d.2.2.2)) i) j
        simp only [Matrix.smul_apply, Complex.real_smul] at hrec ⊢
        calc (((pXC d.1).toReal / (Fintype.card AC : ℝ) * wB (d.2.1, d.2.2.2) : ℝ) : ℂ) *
              (((pXbar x₁).toReal : ℂ) * σB_norm (d.2.1, d.2.2.2) i j)
            = (((pXC d.1).toReal / (Fintype.card AC : ℝ) * (pXbar x₁).toReal : ℝ) : ℂ) *
                ((wB (d.2.1, d.2.2.2) : ℂ) * σB_norm (d.2.1, d.2.2.2) i j) := by
              push_cast; ring
          _ = (((pXC d.1).toReal / (Fintype.card AC : ℝ) * (pXbar x₁).toReal : ℝ) : ℂ) *
                σB_slice (d.2.1, d.2.2.2) i j := by rw [hrec]
      · simp [hx]
    rw [hinner_l, hinner_r]
    refine Matrix.blockDiagonal_mono fun xbar => ?_
    have h1 := hdom d xbar
    have h2 : α • (((pD d).toReal * (qXbar d xbar).toReal) • ρB d xbar) ≤
        α • ((c / pC * (pXC d.1).toReal * (pXbar xbar).toReal) •
          σB_slice (d.2.1, d.2.2.2)) := by
      rw [Matrix.le_iff] at h1 ⊢
      rw [← smul_sub]
      exact h1.smul hα_pos.le
    rw [smul_smul, smul_smul] at h2
    refine h2.trans_eq ?_
    congr 1
    dsimp only [α]
    field_simp [hpC.ne', hAC_pos.ne', hc.ne']
  have hrel_global := relativeEntropy_le_neg_log_of_smul_le
    (isDensityMatrix_classicalQuantumState pD hρ_d_dm)
    (isDensityMatrix_classicalQuantumState pD_ref hσ_d_dm).posSemidef hα_pos hglobal_le
  have hlog_eq : -Real.log α = Real.log (1 / pC) + Real.log (Fintype.card AC : ℝ) + Real.log c := by
    dsimp only [α]
    rw [Real.log_div hpC.ne' (mul_pos hAC_pos hc).ne', Real.log_mul hAC_pos.ne' hc.ne',
      one_div, Real.log_inv]
    ring
  rw [hlog_eq] at hrel_global
  let : MeasurableSpace D := ⊤
  let : MeasurableSingletonClass D := ⟨fun _ => trivial⟩
  have hsplit := relativeEntropy_classicalQuantumState pD pD_ref hρ_d_dm hσ_d_dm
  have hkl_nn : (0 : WithTop ℝ) ≤
      (if InformationTheory.klDiv pD.toMeasure pD_ref.toMeasure = ⊤ then ⊤
        else ((InformationTheory.klDiv pD.toMeasure pD_ref.toMeasure).toReal : WithTop ℝ)) := by
    split_ifs
    · exact le_top
    · exact WithTop.coe_le_coe.mpr ENNReal.toReal_nonneg
  have hsum_d :
      ∑ d : D, ((pD d).toReal : WithTop ℝ) * relativeEntropy (ρ_d d) (σ_d d) ≤
        ((Real.log (1 / pC) + Real.log (Fintype.card AC : ℝ) + Real.log c : ℝ) : WithTop ℝ) := by
    calc ∑ d : D, ((pD d).toReal : WithTop ℝ) * relativeEntropy (ρ_d d) (σ_d d)
        ≤ (if InformationTheory.klDiv pD.toMeasure pD_ref.toMeasure = ⊤ then ⊤
            else ((InformationTheory.klDiv pD.toMeasure pD_ref.toMeasure).toReal : WithTop ℝ)) +
          ∑ d : D, ((pD d).toReal : WithTop ℝ) * relativeEntropy (ρ_d d) (σ_d d) :=
          le_add_of_nonneg_left hkl_nn
      _ = relativeEntropy (classicalQuantumState pD ρ_d) (classicalQuantumState pD_ref σ_d) :=
          hsplit.symm
      _ ≤ _ := hrel_global
  have hcoord : ∀ d : D,
      ((pD d).toReal : WithTop ℝ) *
        (∑ k : Fin m,
          relativeEntropy
            (classicalQuantumState ((qXbar d).map fun x => x k)
              (coordinateQuantumMarginal (qXbar d) (ρB d) k))
            (classicalQuantumState pX
              (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d))))) ≤
      ((pD d).toReal : WithTop ℝ) * relativeEntropy (ρ_d d) (σ_d d) := fun d => by
    have hle := sum_relativeEntropy_coordinate_le (qXbar d) (fun _ : Fin m => pX) (hρB d)
      (hσB_norm_dm (d.2.1, d.2.2.2))
    exact withTop_mul_le_mul_left ENNReal.toReal_nonneg hle
  calc ∑ k : Fin m, ∑ d : D,
        ((pD d).toReal : WithTop ℝ) *
          relativeEntropy
            (classicalQuantumState ((qXbar d).map fun x => x k)
              (coordinateQuantumMarginal (qXbar d) (ρB d) k))
            (classicalQuantumState pX
              (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d))))
      = ∑ d : D, ∑ k : Fin m,
          ((pD d).toReal : WithTop ℝ) *
            relativeEntropy
              (classicalQuantumState ((qXbar d).map fun x => x k)
                (coordinateQuantumMarginal (qXbar d) (ρB d) k))
              (classicalQuantumState pX
                (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d)))) :=
        Finset.sum_comm
    _ = ∑ d : D, ((pD d).toReal : WithTop ℝ) *
          ∑ k : Fin m,
            relativeEntropy
              (classicalQuantumState ((qXbar d).map fun x => x k)
                (coordinateQuantumMarginal (qXbar d) (ρB d) k))
              (classicalQuantumState pX
                (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d)))) := by
        refine Finset.sum_congr rfl fun d _ => (withTop_mul_sum _ ENNReal.toReal_nonneg _).symm
    _ ≤ ∑ d : D, ((pD d).toReal : WithTop ℝ) * relativeEntropy (ρ_d d) (σ_d d) :=
        Finset.sum_le_sum fun d _ => hcoord d
    _ ≤ _ := hsum_d

/-! ### Part 3: Parallel-game probabilities and coordinate CQ relative-entropy matching -/

/-- Exact product formula for `(G.pow n).questions` when `G.questions = pX × pY`. -/
theorem pow_questions_prod_apply {X Y A B : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y)
    (hG : G.questions = pX.bind fun x => pY.map (x, ·)) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) :
    (G.pow n).questions (x, y) =
      (Probability.PMF.pi fun _ : Fin n => pX) x * (Probability.PMF.pi fun _ : Fin n => pY) y := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) := Equiv.arrowProdEquivProdArrow _ _ _
  have h1 : (G.pow n).questions (x, y) =
      ((Probability.PMF.pi fun _ : Fin n => G.questions).map e) (x, y) := rfl
  rw [h1, Probability.PMF.map_equiv_apply]
  simp only [Probability.PMF.pi_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hG, Probability.PMF.bind_map_prodMk_apply]
  rfl

/-- Squared norm of a slice of the Naimark-dilated final bipartite state equals the POVM outcome
probability `(P.answers x y (a, b)).toReal`. -/
theorem sum_norm_sq_naimark_finalBipartiteState {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (x : X) (y : Y) (a : A) (b : B) :
    ∑ rA : AliceReg P.dir P.qubits ιA, ∑ rB : BobReg P.dir P.qubits ιB,
      ‖(((P.alicePOVM x).naimarkIsometry ⊗ₖ (P.bobPOVM y).naimarkIsometry) *ᵥ
        (P.finalBipartiteState x y).ofLp) ((rA, a), (rB, b))‖ ^ 2 =
      (P.answers x y (a, b)).toReal := by
  classical
  let MA := P.alicePOVM x
  let MB := P.bobPOVM y
  let RA : Matrix (AliceReg P.dir P.qubits ιA × A) (AliceReg P.dir P.qubits ιA) ℂ :=
    ancillaProj a * MA.naimarkIsometry
  let RB : Matrix (BobReg P.dir P.qubits ιB × B) (BobReg P.dir P.qubits ιB) ℂ :=
    ancillaProj b * MB.naimarkIsometry
  have hRA : RAᴴ * RA = MA.effect a := by
    dsimp only [RA]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaProj a)ᴴ,
      (isHermitian_ancillaProj a).eq, ancillaProj_mul_self, ← Matrix.mul_assoc,
      POVM.naimarkIsometry_compress]
  have hRB : RBᴴ * RB = MB.effect b := by
    dsimp only [RB]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ancillaProj b)ᴴ,
      (isHermitian_ancillaProj b).eq, ancillaProj_mul_self, ← Matrix.mul_assoc,
      POVM.naimarkIsometry_compress]
  have hR : (RA ⊗ₖ RB)ᴴ * (RA ⊗ₖ RB) = MA.effect a ⊗ₖ MB.effect b := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hRA, hRB]
  rw [P.answers_apply_toReal x y a b]
  dsimp only [POVM.prob, POVM.kronecker]
  rw [← hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  have hact : ∀ (pA : AliceReg P.dir P.qubits ιA × A) (pB : BobReg P.dir P.qubits ιB × B),
      ((RA ⊗ₖ RB) *ᵥ (P.finalBipartiteState x y).ofLp) (pA, pB) =
      if pA.2 = a ∧ pB.2 = b then
        ((MA.naimarkIsometry ⊗ₖ MB.naimarkIsometry) *ᵥ
          (P.finalBipartiteState x y).ofLp) (pA, pB)
      else 0 := by
    intro pA pB
    rw [show RA ⊗ₖ RB = (ancillaProj a ⊗ₖ ancillaProj b) *
        (MA.naimarkIsometry ⊗ₖ MB.naimarkIsometry) from
      Matrix.mul_kronecker_mul _ _ _ _, ← Matrix.mulVec_mulVec]
    set v := (MA.naimarkIsometry ⊗ₖ MB.naimarkIsometry) *ᵥ (P.finalBipartiteState x y).ofLp
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ancillaProj,
      Matrix.one_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single (pA, pB)]
    · by_cases h1 : pA.2 = a <;> by_cases h2 : pB.2 = b
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    · intro q _ hq
      have hne : pA.1 ≠ q.1.1 ∨ pA.2 ≠ q.1.2 ∨ pB.1 ≠ q.2.1 ∨ pB.2 ≠ q.2.2 := by
        by_contra h
        push Not at h
        exact hq (Prod.ext (Prod.ext h.1.symm h.2.1.symm) (Prod.ext h.2.2.1.symm h.2.2.2.symm))
      rcases hne with h1 | h2 | h3 | h4
      · simp [h1]
      · by_cases ha : a = pA.2
        · subst ha; simp [h2]
        · simp [ha]
      · simp [h3]
      · by_cases hb : b = pB.2
        · subst hb; simp [h4]
        · simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  symm
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun rA _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun rB _ => ?_
      rw [hact (rA, a) (rB, b)]
      simp only [and_self, ↓reduceIte]
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun rB _ => ?_
      rw [hact (rA, a) (rB, b')]; simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun rA _ => Finset.sum_eq_zero fun pB _ => ?_
    rw [hact (rA, a') pB]; simp [ha']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Relabelling both matrix coordinates by one equivalence preserves `relativeEntropyReal` for
Hermitian matrices. -/
theorem relativeEntropyReal_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relativeEntropyReal (Matrix.reindex e e ρ) (Matrix.reindex e e σ) =
      relativeEntropyReal ρ σ := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  have htr : ∀ A : Matrix ι ι ℂ, (F A).trace = A.trace := fun A => by
    change (Matrix.reindex e e A).trace = _
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
      e.symm.sum_comp fun i : ι => A i i
  have hlog : ∀ (A : Matrix ι ι ℂ), A.IsHermitian → F (cfc Real.log A) = cfc Real.log (F A) :=
    fun A hA =>
      StarAlgHomClass.map_cfc F Real.log A (A.finite_real_spectrum.continuousOn _)
        F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
        hA.isSelfAdjoint (hA.isSelfAdjoint.map F)
  change relativeEntropyReal (F ρ) (F σ) = relativeEntropyReal ρ σ
  rw [relativeEntropyReal, relativeEntropyReal, ← hlog ρ hρ, ← hlog σ hσ, ← map_sub, ← map_mul,
    htr]

/-- Left-marginal CQ relative-entropy identification between a coordinate-reindexed bipartite pure
state `Φ_k` and `coordinateQuantumMarginal` of the tuple-conditioned state `(qX, ρB)`. -/
theorem cq_left_coord_relativeEntropyReal_eq
    {X XR α β β' : Type*} {m : ℕ}
    [Fintype X] [DecidableEq X] [Fintype XR] [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype β'] [DecidableEq β']
    (k₀ : Fin m)
    (eX : (Fin m → X) ≃ X × XR) (heX : ∀ x, (eX x).1 = x k₀)
    (eB : β ≃ β')
    (pX : PMF X)
    (Φ : EuclideanSpace ℂ (((Fin m → X) × α) × β))
    (qX : PMF (Fin m → X))
    (hqX : ∀ xbar, (qX xbar).toReal = ∑ a : α, ∑ b : β, ‖Φ.ofLp ((xbar, a), b)‖ ^ 2)
    (ρB : (Fin m → X) → Matrix β β ℂ)
    (hρB_dm : ∀ xbar, IsDensityMatrix (ρB xbar))
    (hρB_eq : ∀ xbar,
      ρB xbar = partialTraceLeft (pureState
        (if 0 < (qX xbar).toReal then
          (((Real.sqrt (qX xbar).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : ((Fin m → X) × α) × β => if p.1.1 = xbar then Φ.ofLp p else 0)
        else Φ))) :
    let eA : ((Fin m → X) × α) ≃ X × (XR × α) :=
      (eX.prodCongr (Equiv.refl α)).trans (Equiv.prodAssoc X XR α)
    let Φ_k : EuclideanSpace ℂ ((X × (XR × α)) × β') :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eA.prodCongr eB) Φ
    let qXk : PMF X := qX.map fun x => x k₀
    let ρBk (x0 : X) : Matrix β' β' ℂ :=
      partialTraceLeft (pureState
        (if 0 < (qXk x0).toReal then
          (((Real.sqrt (qXk x0).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : (X × (XR × α)) × β' => if p.1.1 = x0 then Φ_k.ofLp p else 0)
        else Φ_k))
    relativeEntropyReal
      (classicalQuantumState qXk ρBk)
      (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ_k))) =
    relativeEntropyReal
      (classicalQuantumState qXk (coordinateQuantumMarginal qX ρB k₀))
      (classicalQuantumState pX (fun _ => partialTraceRight (classicalQuantumState qX ρB))) := by
  classical
  intro eA Φ_k qXk ρBk
  let eCq : (β × X) ≃ (β' × X) := eB.prodCongr (Equiv.refl X)
  have hblock_x : ∀ (xbar : Fin m → X) (q₁ q₂ : β'),
      ((qX xbar).toReal : ℂ) * ρB xbar (eB.symm q₁) (eB.symm q₂) =
        ∑ a : α, Φ.ofLp ((xbar, a), eB.symm q₁) * star (Φ.ofLp ((xbar, a), eB.symm q₂)) := by
    intro xbar q₁ q₂
    rw [hρB_eq xbar]
    simp only [partialTraceLeft_apply, pureState_apply]
    by_cases hpos : 0 < (qX xbar).toReal
    · simp only [hpos, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single xbar]
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp only [↓reduceIte]
        have h1 : (qX xbar).toReal * (Real.sqrt (qX xbar).toReal)⁻¹ *
            (Real.sqrt (qX xbar).toReal)⁻¹ = 1 := by
          have hs := (Real.sqrt_pos.mpr hpos).ne'
          calc _ = (Real.sqrt (qX xbar).toReal * Real.sqrt (qX xbar).toReal) *
                (Real.sqrt (qX xbar).toReal)⁻¹ * (Real.sqrt (qX xbar).toReal)⁻¹ := by
                rw [Real.mul_self_sqrt hpos.le]
            _ = 1 := by field_simp [hs]
        calc ((qX xbar).toReal : ℂ) *
              ((((Real.sqrt (qX xbar).toReal)⁻¹ : ℝ) : ℂ) * Φ.ofLp ((xbar, a), eB.symm q₁) *
              ((((Real.sqrt (qX xbar).toReal)⁻¹ : ℝ) : ℂ) *
                star (Φ.ofLp ((xbar, a), eB.symm q₂))))
            = (((qX xbar).toReal * (Real.sqrt (qX xbar).toReal)⁻¹ *
                (Real.sqrt (qX xbar).toReal)⁻¹ : ℝ) : ℂ) *
              (Φ.ofLp ((xbar, a), eB.symm q₁) * star (Φ.ofLp ((xbar, a), eB.symm q₂))) := by
              push_cast; ring
          _ = Φ.ofLp ((xbar, a), eB.symm q₁) * star (Φ.ofLp ((xbar, a), eB.symm q₂)) := by
              rw [h1, Complex.ofReal_one, one_mul]
          _ = _ := by rw [← Complex.star_def]
      · intro x' _ hx'; simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : (qX xbar).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      rw [h0, Complex.ofReal_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsum0 : ∑ a' : α, ∑ b : β, ‖Φ.ofLp ((xbar, a'), b)‖ ^ 2 = 0 := (hqX xbar).symm.trans h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1
        (eB.symm q₁) (Finset.mem_univ _)
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h2), zero_mul]
  have hconj_l : classicalQuantumState qXk ρBk =
      Matrix.reindex eCq eCq (classicalQuantumState qXk (coordinateQuantumMarginal qX ρB k₀)) := by
    ext ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    simp only [classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eCq, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, Matrix.smul_apply, Complex.real_smul]
      have hlhs : ((qXk x₁).toReal : ℂ) * ρBk x₁ q₁ q₂ =
          ∑ pA : XR × α, Φ_k.ofLp ((x₁, pA), q₁) * star (Φ_k.ofLp ((x₁, pA), q₂)) := by
        simp only [ρBk, partialTraceLeft_apply, pureState_apply]
        by_cases hpos : 0 < (qXk x₁).toReal
        · simp only [hpos, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
            Complex.conj_ofReal, Finset.mul_sum]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
          · refine Finset.sum_congr rfl fun pA _ => ?_
            simp only [↓reduceIte]
            have h1 : (qXk x₁).toReal * (Real.sqrt (qXk x₁).toReal)⁻¹ *
                (Real.sqrt (qXk x₁).toReal)⁻¹ = 1 := by
              have hs := (Real.sqrt_pos.mpr hpos).ne'
              calc _ = (Real.sqrt (qXk x₁).toReal * Real.sqrt (qXk x₁).toReal) *
                    (Real.sqrt (qXk x₁).toReal)⁻¹ * (Real.sqrt (qXk x₁).toReal)⁻¹ := by
                    rw [Real.mul_self_sqrt hpos.le]
                _ = 1 := by field_simp [hs]
            calc ((qXk x₁).toReal : ℂ) *
                  ((((Real.sqrt (qXk x₁).toReal)⁻¹ : ℝ) : ℂ) * Φ_k.ofLp ((x₁, pA), q₁) *
                  ((((Real.sqrt (qXk x₁).toReal)⁻¹ : ℝ) : ℂ) *
                    star (Φ_k.ofLp ((x₁, pA), q₂))))
                = (((qXk x₁).toReal * (Real.sqrt (qXk x₁).toReal)⁻¹ *
                    (Real.sqrt (qXk x₁).toReal)⁻¹ : ℝ) : ℂ) *
                  (Φ_k.ofLp ((x₁, pA), q₁) * star (Φ_k.ofLp ((x₁, pA), q₂))) := by
                  push_cast; ring
              _ = Φ_k.ofLp ((x₁, pA), q₁) * star (Φ_k.ofLp ((x₁, pA), q₂)) := by
                  rw [h1, Complex.ofReal_one, one_mul]
              _ = _ := by rw [← Complex.star_def]
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : (qXk x₁).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
          rw [h0, Complex.ofReal_zero, zero_mul]
          symm
          refine Finset.sum_eq_zero fun pA _ => ?_
          have hxbar_eq : (eX.symm (x₁, pA.1)) k₀ = x₁ := by
            have := heX (eX.symm (x₁, pA.1)); simpa using this.symm
          have hzero : qX (eX.symm (x₁, pA.1)) = 0 := by
            have hz : (qX.map fun x => x k₀) x₁ = 0 :=
              (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero_iff] at hz
            have := hz (eX.symm (x₁, pA.1)) (Finset.mem_univ _)
            simpa [hxbar_eq] using this
          have hsum0 : ∑ a' : α, ∑ b : β, ‖Φ.ofLp ((eX.symm (x₁, pA.1), a'), b)‖ ^ 2 = 0 := by
            rw [← hqX, hzero]; simp
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 pA.2 (Finset.mem_univ _)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1
            (eB.symm q₁) (Finset.mem_univ _)
          have hval : Φ_k.ofLp ((x₁, pA), q₁) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
          rw [hval, zero_mul]
      have hrhs : ((qXk x₁).toReal : ℂ) *
          coordinateQuantumMarginal qX ρB k₀ x₁ (eB.symm q₁) (eB.symm q₂) =
          ∑ pA : XR × α, Φ_k.ofLp ((x₁, pA), q₁) * star (Φ_k.ofLp ((x₁, pA), q₂)) := by
        rw [mul_coordinateQuantumMarginal_apply]
        simp_rw [hblock_x]
        rw [← eX.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun xr _ => ?_
          have hxbar_eq : (eX.symm (x₁, xr)) k₀ = x₁ := by
            have := heX (eX.symm (x₁, xr)); simpa using this.symm
          simp only [hxbar_eq, ↓reduceIte]
          rfl
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun xr _ => ?_
          have hxbar_eq : (eX.symm (x', xr)) k₀ = x' := by
            have := heX (eX.symm (x', xr)); simpa using this.symm
          simp [hxbar_eq, hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hlhs.trans hrhs.symm
    · simp [hx]
  have hconj_r : classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ_k)) =
      Matrix.reindex eCq eCq
        (classicalQuantumState pX (fun _ => partialTraceRight (classicalQuantumState qX ρB))) := by
    ext ⟨q₁, x₁⟩ ⟨q₂, x₂⟩
    simp only [classicalQuantumState, Matrix.blockDiagonal_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, eCq, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, Matrix.smul_apply, Complex.real_smul]
      congr 1
      change partialTraceLeft (pureState Φ_k) q₁ q₂ =
        partialTraceRight (classicalQuantumState qX ρB) (eB.symm q₁) (eB.symm q₂)
      rw [partialTraceRight_classicalQuantumState]
      simp only [partialTraceLeft_apply, pureState_apply, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul]
      simp_rw [hblock_x]
      rw [← eA.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun a _ => ?_
      change Φ.ofLp ((eA.symm (eA (xbar, a))), eB.symm q₁) *
          star (Φ.ofLp ((eA.symm (eA (xbar, a))), eB.symm q₂)) = _
      simp
    · simp [hx]
  rw [hconj_l, hconj_r]
  exact relativeEntropyReal_reindex eCq
    (isDensityMatrix_classicalQuantumState qXk
      (fun a => isDensityMatrix_coordinateQuantumMarginal qX hρB_dm k₀ a)).posSemidef.isHermitian
    (isDensityMatrix_classicalQuantumState pX fun _ =>
      (isDensityMatrix_classicalQuantumState qX hρB_dm).partialTraceRight).posSemidef.isHermitian

/-- Right-marginal counterpart of `cq_left_coord_relativeEntropyReal_eq` (deduced directly by
swapping the two subsystems). -/
theorem cq_right_coord_relativeEntropyReal_eq
    {Y YR α α' β : Type*} {m : ℕ}
    [Fintype Y] [DecidableEq Y] [Fintype YR] [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] [Fintype β]
    (k₀ : Fin m)
    (eY : (Fin m → Y) ≃ Y × YR) (heY : ∀ y, (eY y).1 = y k₀)
    (eA : α ≃ α')
    (pY : PMF Y)
    (Φ : EuclideanSpace ℂ (α × ((Fin m → Y) × β)))
    (qY : PMF (Fin m → Y))
    (hqY : ∀ ybar, (qY ybar).toReal = ∑ a : α, ∑ b : β, ‖Φ.ofLp (a, (ybar, b))‖ ^ 2)
    (ρA : (Fin m → Y) → Matrix α α ℂ)
    (hρA_dm : ∀ ybar, IsDensityMatrix (ρA ybar))
    (hρA_eq : ∀ ybar,
      ρA ybar = partialTraceRight (pureState
        (if 0 < (qY ybar).toReal then
          (((Real.sqrt (qY ybar).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : α × ((Fin m → Y) × β) => if p.2.1 = ybar then Φ.ofLp p else 0)
        else Φ))) :
    let eB : ((Fin m → Y) × β) ≃ Y × (YR × β) :=
      (eY.prodCongr (Equiv.refl β)).trans (Equiv.prodAssoc Y YR β)
    let Φ_k : EuclideanSpace ℂ (α' × (Y × (YR × β))) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eA.prodCongr eB) Φ
    let qYk : PMF Y := qY.map fun y => y k₀
    let ρAk (y0 : Y) : Matrix α' α' ℂ :=
      partialTraceRight (pureState
        (if 0 < (qYk y0).toReal then
          (((Real.sqrt (qYk y0).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : α' × (Y × (YR × β)) => if p.2.1 = y0 then Φ_k.ofLp p else 0)
        else Φ_k))
    relativeEntropyReal
      (classicalQuantumState qYk ρAk)
      (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ_k))) =
    relativeEntropyReal
      (classicalQuantumState qYk (coordinateQuantumMarginal qY ρA k₀))
      (classicalQuantumState pY (fun _ => partialTraceRight (classicalQuantumState qY ρA))) := by
  classical
  intro eB Φ_k qYk ρAk
  let Φ_sw : EuclideanSpace ℂ (((Fin m → Y) × β) × α) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm α ((Fin m → Y) × β)) Φ
  have hqY_sw : ∀ ybar, (qY ybar).toReal = ∑ b : β, ∑ a : α, ‖Φ_sw.ofLp ((ybar, b), a)‖ ^ 2 := by
    intro ybar
    rw [hqY ybar, Finset.sum_comm]
    rfl
  have hρA_sw : ∀ ybar,
      ρA ybar = partialTraceLeft (pureState
        (if 0 < (qY ybar).toReal then
          (((Real.sqrt (qY ybar).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : ((Fin m → Y) × β) × α =>
              if p.1.1 = ybar then Φ_sw.ofLp p else 0)
        else Φ_sw)) := by
    intro ybar
    rw [hρA_eq ybar]
    ext a₁ a₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply]
    split_ifs <;> rfl
  have hmain := cq_left_coord_relativeEntropyReal_eq k₀ eY heY eA pY Φ_sw qY hqY_sw ρA hρA_dm hρA_sw
  dsimp only at hmain
  refine Eq.trans ?_ hmain
  congr 1
  · congr 1
    funext y0
    ext a₁ a₂
    simp only [ρAk, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply]
    split_ifs <;> rfl
  · congr 1
    funext _
    ext a₁ a₂
    simp only [partialTraceRight_apply, partialTraceLeft_apply, pureState_apply]
    rfl

/-- Single-coordinate Uhlmann extraction bound for a normalized bipartite state on
`((Fin m → X) × α) × ((Fin m → Y) × β)` at coordinate `k₀ : Fin m`, expressing the error
directly in terms of the coordinate-marginal classical–quantum relative entropies. -/
theorem coord_winProb_sub_quantumValue_le_sqrt_two_add
    {X Y A B α β : Type*} {m : ℕ}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype A] [Fintype B]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y)
    (hG : G.questions = pX.bind fun x => pY.map (x, ·))
    (k₀ : Fin m) (getA : α → A) (getB : β → B)
    (Φ : EuclideanSpace ℂ (((Fin m → X) × α) × ((Fin m → Y) × β))) (hΦ : ‖Φ‖ = 1)
    (qXbar : PMF (Fin m → X))
    (hqXbar : ∀ xbar, (qXbar xbar).toReal =
      ∑ uA : α, ∑ ybar : Fin m → Y, ∑ uB : β, ‖Φ.ofLp ((xbar, uA), (ybar, uB))‖ ^ 2)
    (qYbar : PMF (Fin m → Y))
    (hqYbar : ∀ ybar, (qYbar ybar).toReal =
      ∑ xbar : Fin m → X, ∑ uA : α, ∑ uB : β, ‖Φ.ofLp ((xbar, uA), (ybar, uB))‖ ^ 2)
    (ρB : (Fin m → X) → Matrix ((Fin m → Y) × β) ((Fin m → Y) × β) ℂ)
    (hρB_dm : ∀ xbar, IsDensityMatrix (ρB xbar))
    (hρB_eq : ∀ xbar,
      ρB xbar = partialTraceLeft (pureState
        (if 0 < (qXbar xbar).toReal then
          (((Real.sqrt (qXbar xbar).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : ((Fin m → X) × α) × ((Fin m → Y) × β) =>
              if p.1.1 = xbar then Φ.ofLp p else 0)
        else Φ)))
    (ρA : (Fin m → Y) → Matrix ((Fin m → X) × α) ((Fin m → X) × α) ℂ)
    (hρA_dm : ∀ ybar, IsDensityMatrix (ρA ybar))
    (hρA_eq : ∀ ybar,
      ρA ybar = partialTraceRight (pureState
        (if 0 < (qYbar ybar).toReal then
          (((Real.sqrt (qYbar ybar).toReal)⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (fun p : ((Fin m → X) × α) × ((Fin m → Y) × β) =>
              if p.2.1 = ybar then Φ.ofLp p else 0)
        else Φ)))
    (hsuppX : (qXbar.map fun x => x k₀).support ⊆ pX.support)
    (hsuppY : (qYbar.map fun y => y k₀).support ⊆ pY.support)
    [∀ x y a b, Decidable (G.accepts x y a b)] :
    let DB := relativeEntropyReal
      (classicalQuantumState (qXbar.map fun x => x k₀)
        (coordinateQuantumMarginal qXbar ρB k₀))
      (classicalQuantumState pX
        (fun _ => partialTraceRight (classicalQuantumState qXbar ρB)))
    let DA := relativeEntropyReal
      (classicalQuantumState (qYbar.map fun y => y k₀)
        (coordinateQuantumMarginal qYbar ρA k₀))
      (classicalQuantumState pY
        (fun _ => partialTraceRight (classicalQuantumState qYbar ρA)))
    0 ≤ DB → 0 ≤ DA →
    (∑ xbar : Fin m → X, ∑ ybar : Fin m → Y, ∑ uA : α, ∑ uB : β,
        if G.accepts (xbar k₀) (ybar k₀) (getA uA) (getB uB) then
          ‖Φ.ofLp ((xbar, uA), (ybar, uB))‖ ^ 2 else 0) - G.quantumValue ≤
      Real.sqrt (2 * (DB + DA)) := by
  classical
  intro DB DA hB_nn hA_nn
  let eXk : (Fin m → X) ≃ X × ({j : Fin m // j ≠ k₀} → X) :=
    { toFun := fun x => (x k₀, fun j => x j.1)
      invFun := fun ⟨x0, xr⟩ j => if h : j = k₀ then x0 else xr ⟨j, h⟩
      left_inv := fun x => funext fun j => by by_cases h : j = k₀ <;> simp [h]
      right_inv := fun ⟨x0, xr⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  let eYk : (Fin m → Y) ≃ Y × ({j : Fin m // j ≠ k₀} → Y) :=
    { toFun := fun y => (y k₀, fun j => y j.1)
      invFun := fun ⟨y0, yr⟩ j => if h : j = k₀ then y0 else yr ⟨j, h⟩
      left_inv := fun y => funext fun j => by by_cases h : j = k₀ <;> simp [h]
      right_inv := fun ⟨y0, yr⟩ => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  let eSysA : ((Fin m → X) × α) ≃ (X × (({j : Fin m // j ≠ k₀} → X) × α)) :=
    (eXk.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let eSysB : ((Fin m → Y) × β) ≃ (Y × (({j : Fin m // j ≠ k₀} → Y) × β)) :=
    (eYk.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let Φ_k : EuclideanSpace ℂ
      ((X × (({j : Fin m // j ≠ k₀} → X) × α)) ×
       (Y × (({j : Fin m // j ≠ k₀} → Y) × β))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eSysA.prodCongr eSysB) Φ
  have hnorm_k : ‖Φ_k‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hΦ]
  have hbound := single_coord_uhlmann_bound G pX pY hG
    (fun p : ({j : Fin m // j ≠ k₀} → X) × α => getA p.2)
    (fun p : ({j : Fin m // j ≠ k₀} → Y) × β => getB p.2)
    Φ_k hnorm_k
  dsimp only at hbound
  have hqXY_k_sum : ∑ z : X × Y, ENNReal.ofReal
      (∑ pA, ∑ pB, ‖Φ_k.ofLp ((z.1, pA), (z.2, pB))‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have htot :
        ∑ z : X × Y, ∑ pA, ∑ pB, ‖Φ_k.ofLp ((z.1, pA), (z.2, pB))‖ ^ 2 = ‖Φ_k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => arg 2; ext p; rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => Finset.sum_comm
    rw [htot, hnorm_k]; norm_num
  let qXY_k : PMF (X × Y) := PMF.ofFintype
    (fun z : X × Y => ENNReal.ofReal (∑ pA, ∑ pB, ‖Φ_k.ofLp ((z.1, pA), (z.2, pB))‖ ^ 2))
    hqXY_k_sum
  have hqX_eq : qXY_k.map Prod.fst = qXbar.map fun x => x k₀ := by
    ext x0
    rw [Probability.PMF.map_fst_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    simp only [qXY_k, PMF.ofFintype_apply, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    trans ENNReal.ofReal (∑ xbar : Fin m → X, if x0 = xbar k₀ then (qXbar xbar).toReal else 0)
    · congr 1
      rw [← eXk.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x0]
      · simp only [eXk, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte, hqXbar]
        conv_lhs =>
          arg 2; ext y0; arg 2; ext pA; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xr _ => Finset.sum_congr rfl fun uA _ => ?_
        rw [← eYk.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y0 _ => Finset.sum_congr rfl fun yr _ =>
          Finset.sum_congr rfl fun uB _ => rfl
      · intro x' _ hx'; simp [eXk, Ne.symm hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ENNReal.ofReal_sum_of_nonneg (fun xbar _ => by split_ifs <;> positivity)]
      refine Finset.sum_congr rfl fun xbar _ => by
        by_cases hx : x0 = xbar k₀
        · simp [hx, ENNReal.ofReal_toReal (PMF.apply_ne_top qXbar xbar)]
        · simp [hx]
  have hqY_eq : qXY_k.map Prod.snd = qYbar.map fun y => y k₀ := by
    ext y0
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    simp only [qXY_k, PMF.ofFintype_apply]
    have h1 : (∑ x : X, ∑ y : Y, if y0 = (x, y).2 then
        ENNReal.ofReal (∑ pA, ∑ pB, ‖Φ_k.ofLp ((x, pA), (y, pB))‖ ^ 2) else 0) =
        ENNReal.ofReal (∑ x : X, ∑ pA, ∑ pB, ‖Φ_k.ofLp ((x, pA), (y0, pB))‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y0]
      · simp
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    trans ENNReal.ofReal (∑ ybar : Fin m → Y, if y0 = ybar k₀ then (qYbar ybar).toReal else 0)
    · refine (Eq.trans (by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases hy : y0 = y <;> simp [hy]) h1).trans ?_
      congr 1
      rw [← eYk.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single y0]
      · simp only [eYk, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte, hqYbar]
        conv_rhs =>
          arg 2; ext yr; rw [← eXk.symm.sum_comp, Fintype.sum_prod_type]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x0 _ => ?_
        rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext xr; arg 2; ext uA; rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext xr; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun yr _ => Finset.sum_congr rfl fun xr _ =>
          Finset.sum_congr rfl fun uA _ => Finset.sum_congr rfl fun uB _ => rfl
      · intro y' _ hy'; simp [eYk, Ne.symm hy']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ENNReal.ofReal_sum_of_nonneg (fun ybar _ => by split_ifs <;> positivity)]
      refine Finset.sum_congr rfl fun ybar _ => by
        by_cases hy : y0 = ybar k₀
        · simp [hy, ENNReal.ofReal_toReal (PMF.apply_ne_top qYbar ybar)]
        · simp [hy]
  have hD_B_eq :
      relativeEntropyReal
        (classicalQuantumState (qXY_k.map Prod.fst)
          (fun x0 => partialTraceLeft (pureState
            (if _hx : 0 < ((qXY_k.map Prod.fst) x0).toReal
            then (((Real.sqrt ((qXY_k.map Prod.fst) x0).toReal)⁻¹ : ℝ) : ℂ) •
              WithLp.toLp 2 (fun p => if p.1.1 = x0 then Φ_k.ofLp p else 0)
            else Φ_k))))
        (classicalQuantumState pX (fun _ => partialTraceLeft (pureState Φ_k))) =
      DB := by
    have hB_core := cq_left_coord_relativeEntropyReal_eq k₀ eXk (fun _ => rfl) eSysB pX
      Φ qXbar
      (fun xbar => by
        rw [hqXbar xbar]
        refine Finset.sum_congr rfl fun uA _ =>
          (Fintype.sum_prod_type (fun p : (Fin m → Y) × β =>
            ‖Φ.ofLp ((xbar, uA), p)‖ ^ 2)).symm)
      ρB hρB_dm hρB_eq
    dsimp only at hB_core
    simp_rw [hqX_eq, dite_eq_ite]
    exact hB_core
  have hD_A_eq :
      relativeEntropyReal
        (classicalQuantumState (qXY_k.map Prod.snd)
          (fun y0 => partialTraceRight (pureState
            (if _hy : 0 < ((qXY_k.map Prod.snd) y0).toReal
            then (((Real.sqrt ((qXY_k.map Prod.snd) y0).toReal)⁻¹ : ℝ) : ℂ) •
              WithLp.toLp 2 (fun p => if p.2.1 = y0 then Φ_k.ofLp p else 0)
            else Φ_k))))
        (classicalQuantumState pY (fun _ => partialTraceRight (pureState Φ_k))) =
      DA := by
    have hA_core := cq_right_coord_relativeEntropyReal_eq k₀ eYk (fun _ => rfl) eSysA pY
      Φ qYbar
      (fun ybar => by rw [hqYbar ybar, Fintype.sum_prod_type])
      ρA hρA_dm hρA_eq
    dsimp only at hA_core
    simp_rw [hqY_eq, dite_eq_ite]
    exact hA_core
  have hwin_eq :
      (∑ x0 : X, ∑ y0 : Y, ∑ pA, ∑ pB,
        if G.accepts x0 y0 (getA pA.2) (getB pB.2) then
          ‖Φ_k.ofLp ((x0, pA), (y0, pB))‖ ^ 2
        else 0) =
      ∑ xbar : Fin m → X, ∑ ybar : Fin m → Y, ∑ uA : α, ∑ uB : β,
        if G.accepts (xbar k₀) (ybar k₀) (getA uA) (getB uB) then
          ‖Φ.ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
        else 0 := by
    symm
    rw [← eXk.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    conv_lhs => arg 2; ext xr; rw [← eYk.symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    conv_lhs =>
      arg 2; ext xr; rw [Finset.sum_comm]
      arg 2; ext uA; rw [← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun pA _ => Finset.sum_congr rfl fun pB _ => ?_
    simp [eXk, eYk, Φ_k, eSysA, eSysB]
  have hstep := hbound (by rw [hqX_eq]; exact hsuppX) (by rw [hqY_eq]; exact hsuppY)
  rw [hwin_eq, hD_B_eq, hD_A_eq] at hstep
  have hsqrt_add : Real.sqrt DB + Real.sqrt DA ≤ Real.sqrt (2 * (DB + DA)) := by
    have hsq : (Real.sqrt DB + Real.sqrt DA) ^ 2 ≤ 2 * (DB + DA) := by
      have hsub_sq : 0 ≤ (Real.sqrt DB - Real.sqrt DA) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn]
    calc Real.sqrt DB + Real.sqrt DA
        = Real.sqrt ((Real.sqrt DB + Real.sqrt DA) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm
      _ ≤ Real.sqrt (2 * (DB + DA)) := Real.sqrt_le_sqrt hsq
  exact hstep.trans hsqrt_add

end Papers.arxiv_2505_16457
