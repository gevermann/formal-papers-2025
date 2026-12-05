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
public import CslibFrontier.Foundations.Quantum.Naimark
public import Papers.arxiv_2505_16457.DirectProductCore
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.QuantumInfoHelpers
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interactive Protocol Operator Domination and Conditional Winning Step (`arXiv:2505.16457`)

This module proves the interactive communication domination theorem for arbitrary entanglement-
assisted `QuantumProtocol`s and combines it with `sum_relativeEntropy_coordinate_le` and
`single_coord_uhlmann_bound` to derive the core conditional-winning-probability step of the
Jain–Kundu direct product theorem (Theorem 5 of `arXiv:2505.16457`, `body.tex:98-102`).

## Main results

* `Papers.arxiv_2505_16457.protocol_bobState_domination`:
  pointwise operator domination `bobState P pY t x ≤ 4^{q_A(t)} • σ` on Bob's system (including
  Bob's coherent input register `Y`) for every step `0 ≤ t ≤ P.qubits` and every Alice input `x`.
* `Papers.arxiv_2505_16457.protocol_bobFinal_domination`:
  final-step operator domination after the final unitary layer and Bob's Naimark POVM isometry.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

/-! ### Part 1: Matrix order helpers for unitaries, isometries, and partial traces -/

private theorem partialTraceLeft_mono {ι κ : Type*} [Fintype ι]
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (h : A ≤ B) :
    partialTraceLeft A ≤ partialTraceLeft B := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : partialTraceLeft B - partialTraceLeft A = partialTraceLeft (B - A) := by
    ext i j
    simp [partialTraceLeft_apply, Finset.sum_sub_distrib]
  rw [hsub]
  exact posSemidef_partialTraceLeft h

private theorem partialTraceRight_mono {ι κ : Type*} [Fintype κ]
    {A B : Matrix (ι × κ) (ι × κ) ℂ} (h : A ≤ B) :
    partialTraceRight A ≤ partialTraceRight B := by
  rw [Matrix.le_iff] at h ⊢
  have hsub : partialTraceRight B - partialTraceRight A = partialTraceRight (B - A) := by
    ext i j
    simp [partialTraceRight_apply, Finset.sum_sub_distrib]
  rw [hsub]
  exact posSemidef_partialTraceRight h

private theorem conj_mono {ι κ : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (h : A ≤ B) (V : Matrix κ ι ℂ) :
    V * A * Vᴴ ≤ V * B * Vᴴ := by
  rw [Matrix.le_iff] at h ⊢
  have heq : V * B * Vᴴ - V * A * Vᴴ = V * (B - A) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact h.mul_mul_conjTranspose_same V

private theorem submatrix_mono {ι κ : Type*}
    {A B : Matrix ι ι ℂ} (h : A ≤ B) (f : κ → ι) :
    A.submatrix f f ≤ B.submatrix f f := by
  rw [Matrix.le_iff] at h ⊢
  have heq : B.submatrix f f - A.submatrix f f = (B - A).submatrix f f := rfl
  rw [heq]
  exact h.submatrix f

private theorem kronecker_right_mono {ι κ : Type*}
    {A B : Matrix ι ι ℂ} (h : A ≤ B) {C : Matrix κ κ ℂ} (hC : C.PosSemidef) :
    A ⊗ₖ C ≤ B ⊗ₖ C := by
  rw [Matrix.le_iff] at h ⊢
  have heq : B ⊗ₖ C - A ⊗ₖ C = (B - A) ⊗ₖ C := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp [Matrix.kroneckerMap_apply, sub_mul]
  rw [heq]
  exact h.kronecker hC

private theorem smul_mono_matrix {ι : Type*}
    {A B : Matrix ι ι ℂ} (h : A ≤ B) {c : ℝ} (hc : 0 ≤ c) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul hc

/-- Tracing out the left register is invariant under a left-local unitary `U ⊗ₖ 1`. -/
private theorem partialTraceLeft_pureState_unitary_left {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ (ι × κ)) :
    partialTraceLeft (pureState (WithLp.toLp 2
        (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp))) =
      partialTraceLeft (pureState ψ) := by
  ext k k'
  simp only [partialTraceLeft_apply, pureState_apply]
  have hmul : ∀ (i : ι) (j : κ),
      (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ ψ.ofLp) (i, j) =
        ∑ i' : ι, (U : Matrix ι ι ℂ) i i' * ψ.ofLp (i', j) := by
    intro i j
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmul, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  calc ∑ i₁ : ι, ∑ i : ι, ∑ i₂ : ι,
          (U : Matrix ι ι ℂ) i i₁ * ψ.ofLp (i₁, k) *
            (star ((U : Matrix ι ι ℂ) i i₂) * star (ψ.ofLp (i₂, k')))
      = ∑ i₁ : ι, ∑ i₂ : ι,
          (((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) i₂ i₁) *
            (ψ.ofLp (i₁, k) * star (ψ.ofLp (i₂, k'))) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i₁ : ι, ψ.ofLp (i₁, k) * star (ψ.ofLp (i₁, k')) := by
        simp_rw [hU, Matrix.one_apply]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i₂ _ hi₂; simp [hi₂]
        · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: Pointwise Bob-side operator domination across `q` communication qubits -/

/-- Number of Alice-to-Bob qubits among the first `t` steps (`j < t` with `dir j = false`). -/
@[expose] def aliceToBobCount {q : ℕ} (dir : Fin q → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin q => j.1 < t ∧ dir j = false).card

/-- The Alice-to-Bob and Bob-to-Alice qubit counts sum to the total number of qubits `q`. -/
theorem aliceToBobCount_add_neg {q : ℕ} (dir : Fin q → Bool) :
    aliceToBobCount dir q + aliceToBobCount (fun j => !dir j) q = q := by
  unfold aliceToBobCount
  have h1 : (Finset.univ.filter fun j : Fin q => j.1 < q ∧ dir j = false) =
      Finset.univ.filter fun j : Fin q => dir j = false := by
    ext j; simp
  have h2 : (Finset.univ.filter fun j : Fin q => j.1 < q ∧ (!dir j) = false) =
      Finset.univ.filter fun j : Fin q => ¬ (dir j = false) := by
    ext j; simp
  rw [h1, h2, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ha hb => hb ha)]
  have hunion : (Finset.univ.filter fun j : Fin q => dir j = false) ∪
      (Finset.univ.filter fun j : Fin q => ¬ (dir j = false)) = Finset.univ := by
    ext j; simp
  rw [hunion, Finset.card_univ, Fintype.card_fin]

/-- Bob's coherent purification at step `t` (`0 ≤ t ≤ P.qubits + 1`) for a fixed Alice input `x`
and input distribution `pY : PMF Y`, split at the step-`min t P.qubits` boundary. -/
@[expose] noncomputable def bobPurifAt {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t ≤ P.qubits + 1) (s : ℕ) :
    EuclideanSpace ℂ (AliceReg P.dir s ιA × (Y × BobReg P.dir s ιB)) :=
  WithLp.toLp 2 fun ⟨pA, y, pB⟩ =>
    ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
      (P.stateAt x y t ht).ofLp ((splitEquiv P.dir s ιA ιB).symm (pA, pB))

theorem norm_bobPurifAt {X Y A B ιA ιB : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t ≤ P.qubits + 1) (s : ℕ) :
    ‖bobPurifAt P pY x t ht s‖ = 1 := by
  have hsq : ‖bobPurifAt P pY x t ht s‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext pA; rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ y : Y,
        ∑ pA : AliceReg P.dir s ιA, ∑ pB : BobReg P.dir s ιB,
          ‖((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
            (P.stateAt x y t ht).ofLp ((splitEquiv P.dir s ιA ιB).symm (pA, pB))‖ ^ 2 =
          (pY y).toReal := by
      intro y
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg, ← Finset.mul_sum]
      have h1 : ∑ pA : AliceReg P.dir s ιA, ∑ pB : BobReg P.dir s ιB,
          ‖(P.stateAt x y t ht).ofLp ((splitEquiv P.dir s ιA ιB).symm (pA, pB))‖ ^ 2 = 1 := by
        rw [← Fintype.sum_prod_type',
          (splitEquiv P.dir s ιA ιB).symm.sum_comp (fun q => ‖(P.stateAt x y t ht).ofLp q‖ ^ 2),
          ← EuclideanSpace.norm_sq_eq, P.norm_stateAt x y t ht]
        norm_num
      rw [h1, mul_one]
    simp_rw [bobPurifAt, hinner, Probability.PMF.sum_toReal pY]
  nlinarith [norm_nonneg (bobPurifAt P pY x t ht s)]

/-- Bob's reduced density matrix on `Y × BobReg P.dir s ιB` at step `t` for fixed Alice input `x`.
-/
@[expose] noncomputable def bobStateAt {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t ≤ P.qubits + 1) (s : ℕ) :
    Matrix (Y × BobReg P.dir s ιB) (Y × BobReg P.dir s ιB) ℂ :=
  partialTraceLeft (pureState (bobPurifAt P pY x t ht s))

theorem isDensityMatrix_bobStateAt {X Y A B ιA ιB : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t ≤ P.qubits + 1) (s : ℕ) :
    IsDensityMatrix (bobStateAt P pY x t ht s) :=
  (isDensityMatrix_pureState (norm_bobPurifAt P pY x t ht s)).partialTraceLeft

/-- Entrywise expansion of `bobStateAt` as a sum over Alice's register `AliceReg P.dir s ιA`. -/
theorem bobStateAt_apply {X Y A B ιA ιB : Type*}
    [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t ≤ P.qubits + 1) (s : ℕ) (i₁ i₂ : Y × BobReg P.dir s ιB) :
    bobStateAt P pY x t ht s i₁ i₂ =
      ∑ pA : AliceReg P.dir s ιA,
        ((Real.sqrt (pY i₁.1).toReal : ℝ) : ℂ) *
          (P.stateAt x i₁.1 t ht).ofLp ((splitEquiv P.dir s ιA ιB).symm (pA, i₁.2)) *
        star (((Real.sqrt (pY i₂.1).toReal : ℝ) : ℂ) *
          (P.stateAt x i₂.1 t ht).ofLp ((splitEquiv P.dir s ιA ιB).symm (pA, i₂.2))) := by
  simp only [bobStateAt, partialTraceLeft_apply, pureState_apply, bobPurifAt]

private noncomputable def bobStepBlock {X Y A B ιA ιB : Type*}
    [DecidableEq Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (t : ℕ) (ht : t + 1 ≤ P.qubits + 1) :
    Matrix (Y × BobReg P.dir t ιB) (Y × BobReg P.dir t ιB) ℂ :=
  Matrix.of fun ⟨y, b⟩ ⟨y', b'⟩ =>
    if y = y' then (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y : Matrix _ _ ℂ) b b' else 0

/-- Applying the step-`t` local unitaries `(aliceStep t x, bobStep t y)` conjugates `bobStateAt`
by Bob's `x`-independent block-diagonal unitary `bobStepBlock P t ht`. -/
private theorem bobStateAt_succ_same_split {X Y A B ιA ιB : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) (x : X)
    (t : ℕ) (ht : t + 1 ≤ P.qubits + 1) :
    bobStepBlock P t ht ∈ unitaryGroup (Y × BobReg P.dir t ιB) ℂ ∧
    bobStateAt P pY x (t + 1) ht t =
      bobStepBlock P t ht * bobStateAt P pY x t (Nat.le_of_succ_le ht) t *
        (bobStepBlock P t ht)ᴴ := by
  let W := bobStepBlock P t ht
  have hW_mem : W ∈ unitaryGroup (Y × BobReg P.dir t ιB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨y, b⟩ ⟨y', b'⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, W, bobStepBlock]
    rw [Fintype.sum_prod_type]
    by_cases hy : y = y'
    · subst hy
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        have hU := (Matrix.mem_unitaryGroup_iff).mp (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y).2
        have hent := congrFun (congrFun hU b) b'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
      · intro y'' _ hy''; simp [Ne.symm hy'']
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [Prod.mk.injEq, hy, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun b'' _ => ?_
      by_cases h1 : y = y''
      · subst h1; simp [Ne.symm hy]
      · simp [h1]
  refine ⟨hW_mem, ?_⟩
  let U := P.aliceStep ⟨t, Nat.lt_of_succ_le ht⟩ x
  have hvec : bobPurifAt P pY x (t + 1) ht t =
      WithLp.toLp 2
        (((1 : Matrix (AliceReg P.dir t ιA) (AliceReg P.dir t ιA) ℂ) ⊗ₖ W) *ᵥ
          (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Y × BobReg P.dir t ιB)
            (Y × BobReg P.dir t ιB) ℂ)) *ᵥ
            (bobPurifAt P pY x t (Nat.le_of_succ_le ht) t).ofLp)) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
    ext ⟨pA, y, pB⟩
    let e := splitEquiv P.dir t ιA ιB
    change ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
        ((Matrix.reindex e.symm e.symm
          ((U : Matrix _ _ ℂ) ⊗ₖ (P.bobStep ⟨t, Nat.lt_of_succ_le ht⟩ y : Matrix _ _ ℂ)) *ᵥ
          (P.stateAt x y t (Nat.le_of_succ_le ht)).ofLp) (e.symm (pA, pB))) = _
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pA' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun pB' _ => ?_
      simp only [W, bobStepBlock, Matrix.of_apply, ↓reduceIte, bobPurifAt, Equiv.apply_symm_apply]
      ring
    · intro y' _ hy'
      refine Finset.sum_eq_zero fun pB' _ => ?_
      simp [W, bobStepBlock, Ne.symm hy']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [bobStateAt, hvec]
  -- Pull `(1 ⊗ₖ W)` out of `partialTraceLeft`, then cancel `U ⊗ₖ 1`!
  have hpull : ∀ (ψ : EuclideanSpace ℂ (AliceReg P.dir t ιA × (Y × BobReg P.dir t ιB))),
      partialTraceLeft (pureState (WithLp.toLp 2
        (((1 : Matrix (AliceReg P.dir t ιA) (AliceReg P.dir t ιA) ℂ) ⊗ₖ W) *ᵥ ψ.ofLp))) =
      W * partialTraceLeft (pureState ψ) * Wᴴ := by
    intro ψ
    ext q q'
    simp only [partialTraceLeft_apply, pureState_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    have hact : ∀ (pA : AliceReg P.dir t ιA) (r : Y × BobReg P.dir t ιB),
        (((1 : Matrix (AliceReg P.dir t ιA) (AliceReg P.dir t ιA) ℂ) ⊗ₖ W) *ᵥ ψ.ofLp) (pA, r) =
          ∑ r', W r r' * ψ.ofLp (pA, r') := by
      intro pA r
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single pA]
      · simp
      · intro pA' _ hpA'; simp [Ne.symm hpA']
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hact, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext pA; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pA _ => by ring
  rw [hpull, partialTraceLeft_pureState_unitary_left U]
  rfl

/-- **Interactive Bob-side operator domination across `t` communication qubits**:
for every `0 ≤ t ≤ P.qubits`, there exists a density matrix `σ` on `Y × BobReg P.dir t ιB`
(independent of Alice's input `x`!) such that for EVERY `x : X`,
`bobStateAt P pY x t _ t ≤ 4 ^ (aliceToBobCount P.dir t) • σ`. -/
theorem protocol_bobState_domination {X Y A B ιA ιB : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Nonempty ιA] [Nonempty ιB] [Nonempty Y]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) :
    ∀ (t : ℕ) (ht : t ≤ P.qubits),
      ∃ σ : Matrix (Y × BobReg P.dir t ιB) (Y × BobReg P.dir t ιB) ℂ,
        IsDensityMatrix σ ∧
        ∀ x : X, bobStateAt P pY x t (Nat.le_succ_of_le ht) t ≤
          ((4 : ℝ) ^ aliceToBobCount P.dir t) • σ
  | 0, _ => by
    have hcount : aliceToBobCount P.dir 0 = 0 := by simp [aliceToBobCount]
    simp only [hcount, pow_zero, one_smul]
    -- `P.stateAt x y 0` is `P.initFullState`, completely independent of `x`!
    let ψ₀ : EuclideanSpace ℂ (AliceReg P.dir 0 ιA × (Y × BobReg P.dir 0 ιB)) :=
      WithLp.toLp 2 fun ⟨pA, y, pB⟩ =>
        ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
          P.initFullState.ofLp ((splitEquiv P.dir 0 ιA ιB).symm (pA, pB))
    have hnorm₀ : ‖ψ₀‖ = 1 := by
      have hsq : ‖ψ₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        conv_lhs => arg 2; ext pA; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hinner : ∀ y : Y,
            ∑ pA : AliceReg P.dir 0 ιA, ∑ pB : BobReg P.dir 0 ιB,
              ‖((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
                P.initFullState.ofLp ((splitEquiv P.dir 0 ιA ιB).symm (pA, pB))‖ ^ 2 =
              (pY y).toReal := by
          intro y
          simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt ENNReal.toReal_nonneg, ← Finset.mul_sum]
          have h1 : ∑ pA : AliceReg P.dir 0 ιA, ∑ pB : BobReg P.dir 0 ιB,
              ‖P.initFullState.ofLp ((splitEquiv P.dir 0 ιA ιB).symm (pA, pB))‖ ^ 2 = 1 := by
            rw [← Fintype.sum_prod_type',
              (splitEquiv P.dir 0 ιA ιB).symm.sum_comp (fun q => ‖P.initFullState.ofLp q‖ ^ 2),
              ← EuclideanSpace.norm_sq_eq, P.norm_initFullState]
            norm_num
          rw [h1, mul_one]
        simp_rw [ψ₀, hinner, Probability.PMF.sum_toReal pY]
      nlinarith [norm_nonneg ψ₀]
    refine ⟨partialTraceLeft (pureState ψ₀), (isDensityMatrix_pureState hnorm₀).partialTraceLeft,
      fun x => le_of_eq rfl⟩
  | t + 1, ht => by
    classical
    have ht' : t < P.qubits := Nat.lt_of_succ_le ht
    obtain ⟨σ, hσ_dm, hσ_le⟩ := protocol_bobState_domination P pY t (Nat.le_of_succ_le ht)
    -- Step 1: apply the step-`t` local unitaries (`W` is independent of `x`).
    let W := bobStepBlock P t (Nat.le_succ_of_le ht)
    have hstep := fun x => bobStateAt_succ_same_split P pY x t (Nat.le_succ_of_le ht)
    by_cases hneX : Nonempty X
    · obtain ⟨x₀⟩ := hneX
      have hW_mem' : W ∈ unitaryGroup (Y × BobReg P.dir t ιB) ℂ := (hstep x₀).1
      let σW : Matrix (Y × BobReg P.dir t ιB) (Y × BobReg P.dir t ιB) ℂ := W * σ * Wᴴ
      have hσW_dm : IsDensityMatrix σW := hσ_dm.conj_unitary hW_mem'
      have hσW_le : ∀ x : X, bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) t ≤
          ((4 : ℝ) ^ aliceToBobCount P.dir t) • σW := by
        intro x
        rw [(hstep x).2]
        have h1 := conj_mono (hσ_le x) W
        simpa [σW, W, Matrix.mul_smul, Matrix.smul_mul] using h1
      -- Step 2: move qubit `t` across the Alice/Bob boundary according to `P.dir ⟨t, ht'⟩`.
      by_cases hdir : P.dir ⟨t, ht'⟩ = false
      · -- Alice sends qubit `t` to Bob: `aliceToBobCount` increases by 1, factor 4!
        have hcount : aliceToBobCount P.dir (t + 1) = aliceToBobCount P.dir t + 1 := by
          unfold aliceToBobCount
          have hset :
              (Finset.univ.filter fun j : Fin P.qubits => j.1 < t + 1 ∧ P.dir j = false) =
              insert ⟨t, ht'⟩
                (Finset.univ.filter fun j : Fin P.qubits => j.1 < t ∧ P.dir j = false) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨hlt, hd⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
              · exact Or.inr ⟨h1, hd⟩
              · exact Or.inl (Fin.ext h2)
            · rintro (rfl | ⟨h1, hd⟩)
              · exact ⟨Nat.lt_succ_self t, hdir⟩
              · exact ⟨Nat.lt_succ_of_lt h1, hd⟩
          have hnot : (⟨t, ht'⟩ : Fin P.qubits) ∉
              Finset.univ.filter (fun j : Fin P.qubits => j.1 < t ∧ P.dir j = false) := by
            simp
          rw [hset, Finset.card_insert_of_notMem hnot]
        -- Equivalence splitting qubit `t` out of `BobReg (t + 1)` as `(Y × BobReg t) × Bool`.
        let eB : (Y × BobReg P.dir (t + 1) ιB) ≃ (Y × BobReg P.dir t ιB) × Bool :=
          { toFun := fun ⟨y, b, mB⟩ =>
              ((y, b, fun j => mB ⟨j.1, by
                  have hj : j.1.1 ≠ t := by
                    intro h; have h1 := j.2
                    rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_self P.dir ht', hdir] at h1
                    simp at h1
                  rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩),
               mB ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdir]⟩)
            invFun := fun ⟨⟨y, b, mB⟩, bit⟩ =>
              (y, b, fun j =>
                if hj : j.1.1 = t then bit
                else mB ⟨j.1, by rw [← aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
            left_inv := fun ⟨y, b, mB⟩ => by
              refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
              by_cases hj : j.1.1 = t
              · simp only [hj, ↓reduceDIte]
                congr 1; exact Subtype.ext (Fin.ext hj.symm)
              · simp [hj]
            right_inv := fun ⟨⟨y, b, mB⟩, bit⟩ => by
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))) (by simp)
              have hj : j.1.1 ≠ t := by
                intro h; have h1 := j.2
                rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_self P.dir ht', hdir] at h1
                simp at h1
              simp [hj] }
        -- Equivalence moving qubit `t` out of `AliceReg t` as `AliceReg (t + 1) × Bool`.
        let eA : AliceReg P.dir t ιA ≃ AliceReg P.dir (t + 1) ιA × Bool :=
          { toFun := fun ⟨a, mA⟩ =>
              ((a, fun j => mA ⟨j.1, by
                  have hj : j.1.1 ≠ t := by
                    intro h; have h1 := j.2
                    rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h,
                      aliceOwns_succ_self P.dir ht', hdir] at h1
                    simp at h1
                  rw [← aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩),
               mA ⟨⟨t, ht'⟩, by rw [aliceOwns_self P.dir ht', hdir]; rfl⟩)
            invFun := fun ⟨⟨a, mA⟩, bit⟩ =>
              (a, fun j =>
                if hj : j.1.1 = t then bit
                else mA ⟨j.1, by rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
            left_inv := fun ⟨a, mA⟩ => by
              refine Prod.ext rfl (funext fun j => ?_)
              by_cases hj : j.1.1 = t
              · simp only [hj, ↓reduceDIte]; congr 1; exact Subtype.ext (Fin.ext hj.symm)
              · simp [hj]
            right_inv := fun ⟨⟨a, mA⟩, bit⟩ => by
              refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (by simp)
              have hj : j.1.1 ≠ t := by
                intro h; have h1 := j.2
                rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_succ_self P.dir ht', hdir] at h1
                simp at h1
              simp [hj] }
        -- Tracing out the newly received qubit `Bool` recovers the `t`-split state.
        have hpt_eq : ∀ x : X,
            partialTraceRight ((bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) (t + 1)).submatrix
              eB.symm eB.symm) = bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) t := by
          intro x
          ext ⟨y, b⟩ ⟨y', b'⟩
          simp only [partialTraceRight_apply, Matrix.submatrix_apply, bobStateAt,
            partialTraceLeft_apply, pureState_apply, bobPurifAt]
          conv_rhs => rw [← eA.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun bit _ => Finset.sum_congr rfl fun pA _ => ?_
          have hidx : ∀ (y₁ : Y) (b₁ : BobReg P.dir t ιB),
              (splitEquiv P.dir (t + 1) ιA ιB).symm (pA, (eB.symm ((y₁, b₁), bit)).2) =
                (splitEquiv P.dir t ιA ιB).symm (eA.symm (pA, bit), b₁) := by
            intro y₁ b₁
            ext
            · rfl
            · rfl
            · rename_i j
              by_cases hj : j.1 = t
              · have hjeq : j = ⟨t, ht'⟩ := Fin.ext hj
                have h1 : aliceOwns P.dir (t + 1) j = false := by
                  rw [hjeq, aliceOwns_succ_self P.dir ht', hdir]
                have h2 : aliceOwns P.dir t j = true := by
                  rw [hjeq, aliceOwns_self P.dir ht', hdir]; rfl
                rw [splitEquiv_symm_snd_of_false P.dir (t + 1) _ _ _ _ h1,
                  splitEquiv_symm_snd_of_true P.dir t _ _ _ _ h2]
                simp [eA, eB, hj]
              · have hown := aliceOwns_succ_of_ne P.dir hj
                by_cases h2 : aliceOwns P.dir t j = true
                · have h1 : aliceOwns P.dir (t + 1) j = true := by rw [hown, h2]
                  rw [splitEquiv_symm_snd_of_true P.dir (t + 1) _ _ _ _ h1,
                    splitEquiv_symm_snd_of_true P.dir t _ _ _ _ h2]
                  simp [eA, hj]
                · have h2f : aliceOwns P.dir t j = false := Bool.eq_false_iff.mpr h2
                  have h1 : aliceOwns P.dir (t + 1) j = false := by rw [hown, h2f]
                  rw [splitEquiv_symm_snd_of_false P.dir (t + 1) _ _ _ _ h1,
                    splitEquiv_symm_snd_of_false P.dir t _ _ _ _ h2f]
                  simp [eB, hj]
          rw [hidx y b, hidx y' b']
          rfl
        let σ' : Matrix (Y × BobReg P.dir (t + 1) ιB) (Y × BobReg P.dir (t + 1) ιB) ℂ :=
          (σW ⊗ₖ maxMixed Bool).submatrix eB eB
        have hσ'_dm : IsDensityMatrix σ' := by
          have hprod : IsDensityMatrix (σW ⊗ₖ maxMixed Bool) :=
            { posSemidef := hσW_dm.posSemidef.kronecker (isDensityMatrix_maxMixed Bool).posSemidef
              trace_eq_one := by
                rw [Matrix.trace_kronecker, hσW_dm.trace_eq_one,
                  (isDensityMatrix_maxMixed Bool).trace_eq_one, mul_one] }
          refine ⟨hprod.posSemidef.submatrix eB, ?_⟩
          simp only [Matrix.trace, Matrix.diag_apply]
          simpa [σ', Matrix.trace, Matrix.diag_apply] using
            (eB.sum_comp (fun p => (σW ⊗ₖ maxMixed Bool) p p)).trans hprod.trace_eq_one
        refine ⟨σ', hσ'_dm, fun x => ?_⟩
        rw [hcount, pow_succ]
        have hdom1 := posSemidef_le_card_sq_smul_partialTraceRight_kronecker_maxMixed
          ((isDensityMatrix_bobStateAt P pY x (t + 1)
            (Nat.le_succ_of_le ht) (t + 1)).posSemidef.submatrix eB.symm)
        rw [hpt_eq x] at hdom1
        have hcard2 : (Fintype.card Bool : ℝ) ^ 2 = 4 := by norm_num
        rw [hcard2] at hdom1
        have hdom2 :
            (4 : ℝ) • (bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) t ⊗ₖ maxMixed Bool) ≤
            ((4 : ℝ) ^ aliceToBobCount P.dir t * 4) • (σW ⊗ₖ maxMixed Bool) := by
          have h1 := kronecker_right_mono (hσW_le x) (isDensityMatrix_maxMixed Bool).posSemidef
          have h2 := smul_mono_matrix h1 (by norm_num : (0 : ℝ) ≤ 4)
          refine h2.trans_eq ?_
          ext p q; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring
        have hdom := submatrix_mono (hdom1.trans hdom2) eB
        have hback : ((bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) (t + 1)).submatrix
            eB.symm eB.symm).submatrix eB eB =
            bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) (t + 1) := by
          ext p q; simp
        rw [hback] at hdom
        exact hdom
      · -- Bob sends qubit `t` to Alice: `aliceToBobCount` unchanged, partial trace preserves `≤`!
        have hdirT : P.dir ⟨t, ht'⟩ = true := Bool.eq_true_of_not_eq_false hdir
        have hcount : aliceToBobCount P.dir (t + 1) = aliceToBobCount P.dir t := by
          unfold aliceToBobCount
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hd⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
            · exact ⟨h1, hd⟩
            · have hjeq : j = ⟨t, ht'⟩ := Fin.ext h2
              rw [hjeq, hdirT] at hd; simp at hd
          · rintro ⟨h1, hd⟩; exact ⟨Nat.lt_succ_of_lt h1, hd⟩
        let eB : (Y × BobReg P.dir t ιB) ≃ (Y × BobReg P.dir (t + 1) ιB) × Bool :=
          { toFun := fun ⟨y, b, mB⟩ =>
              ((y, b, fun j => mB ⟨j.1, by
                  have hj : j.1.1 ≠ t := by
                    intro h; have h1 := j.2
                    rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h,
                      aliceOwns_succ_self P.dir ht', hdirT] at h1
                    simp at h1
                  rw [← aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩),
               mB ⟨⟨t, ht'⟩, by rw [aliceOwns_self P.dir ht', hdirT]; rfl⟩)
            invFun := fun ⟨⟨y, b, mB⟩, bit⟩ =>
              (y, b, fun j =>
                if hj : j.1.1 = t then bit
                else mB ⟨j.1, by rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
            left_inv := fun ⟨y, b, mB⟩ => by
              refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
              by_cases hj : j.1.1 = t
              · simp only [hj, ↓reduceDIte]; congr 1; exact Subtype.ext (Fin.ext hj.symm)
              · simp [hj]
            right_inv := fun ⟨⟨y, b, mB⟩, bit⟩ => by
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))) (by simp)
              have hj : j.1.1 ≠ t := by
                intro h; have h1 := j.2
                rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_succ_self P.dir ht', hdirT] at h1
                simp at h1
              simp [hj] }
        let eA : AliceReg P.dir (t + 1) ιA ≃ AliceReg P.dir t ιA × Bool :=
          { toFun := fun ⟨a, mA⟩ =>
              ((a, fun j => mA ⟨j.1, by
                  have hj : j.1.1 ≠ t := by
                    intro h; have h1 := j.2
                    rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_self P.dir ht', hdirT] at h1
                    simp at h1
                  rw [aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩),
               mA ⟨⟨t, ht'⟩, by rw [aliceOwns_succ_self P.dir ht', hdirT]⟩)
            invFun := fun ⟨⟨a, mA⟩, bit⟩ =>
              (a, fun j =>
                if hj : j.1.1 = t then bit
                else mA ⟨j.1, by rw [← aliceOwns_succ_of_ne P.dir hj]; exact j.2⟩)
            left_inv := fun ⟨a, mA⟩ => by
              refine Prod.ext rfl (funext fun j => ?_)
              by_cases hj : j.1.1 = t
              · simp only [hj, ↓reduceDIte]; congr 1; exact Subtype.ext (Fin.ext hj.symm)
              · simp [hj]
            right_inv := fun ⟨⟨a, mA⟩, bit⟩ => by
              refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (by simp)
              have hj : j.1.1 ≠ t := by
                intro h; have h1 := j.2
                rw [show j.1 = ⟨t, ht'⟩ from Fin.ext h, aliceOwns_self P.dir ht', hdirT] at h1
                simp at h1
              simp [hj] }
        have hpt_eq : ∀ x : X,
            bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) (t + 1) =
              partialTraceRight ((bobStateAt P pY x (t + 1) (Nat.le_succ_of_le ht) t).submatrix
                eB.symm eB.symm) := by
          intro x
          ext ⟨y, b⟩ ⟨y', b'⟩
          simp only [partialTraceRight_apply, Matrix.submatrix_apply, bobStateAt,
            partialTraceLeft_apply, pureState_apply, bobPurifAt]
          conv_lhs => rw [← eA.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun bit _ => Finset.sum_congr rfl fun pA _ => ?_
          have hidx : ∀ (y₁ : Y) (b₁ : BobReg P.dir (t + 1) ιB),
              (splitEquiv P.dir (t + 1) ιA ιB).symm (eA.symm (pA, bit), b₁) =
                (splitEquiv P.dir t ιA ιB).symm (pA, (eB.symm ((y₁, b₁), bit)).2) := by
            intro y₁ b₁
            ext
            · rfl
            · rfl
            · rename_i j
              by_cases hj : j.1 = t
              · have hjeq : j = ⟨t, ht'⟩ := Fin.ext hj
                have h1 : aliceOwns P.dir (t + 1) j = true := by
                  rw [hjeq, aliceOwns_succ_self P.dir ht', hdirT]
                have h2 : aliceOwns P.dir t j = false := by
                  rw [hjeq, aliceOwns_self P.dir ht', hdirT]; rfl
                rw [splitEquiv_symm_snd_of_true P.dir (t + 1) _ _ _ _ h1,
                  splitEquiv_symm_snd_of_false P.dir t _ _ _ _ h2]
                simp [eA, eB, hj]
              · have hown := aliceOwns_succ_of_ne P.dir hj
                by_cases h2 : aliceOwns P.dir t j = true
                · have h1 : aliceOwns P.dir (t + 1) j = true := by rw [hown, h2]
                  rw [splitEquiv_symm_snd_of_true P.dir (t + 1) _ _ _ _ h1,
                    splitEquiv_symm_snd_of_true P.dir t _ _ _ _ h2]
                  simp [eA, hj]
                · have h2f : aliceOwns P.dir t j = false := Bool.eq_false_iff.mpr h2
                  have h1 : aliceOwns P.dir (t + 1) j = false := by rw [hown, h2f]
                  rw [splitEquiv_symm_snd_of_false P.dir (t + 1) _ _ _ _ h1,
                    splitEquiv_symm_snd_of_false P.dir t _ _ _ _ h2f]
                  simp [eB, hj]
          rw [hidx y b, hidx y' b']
          rfl
        let σ' : Matrix (Y × BobReg P.dir (t + 1) ιB) (Y × BobReg P.dir (t + 1) ιB) ℂ :=
          partialTraceRight (σW.submatrix eB.symm eB.symm)
        have hσ'_dm : IsDensityMatrix σ' := by
          have hsub : IsDensityMatrix (σW.submatrix eB.symm eB.symm) := by
            refine ⟨hσW_dm.posSemidef.submatrix eB.symm, ?_⟩
            simp only [Matrix.trace, Matrix.diag_apply]
            simpa [Matrix.trace, Matrix.diag_apply] using
              (eB.symm.sum_comp (fun p => σW p p)).trans hσW_dm.trace_eq_one
          exact hsub.partialTraceRight
        refine ⟨σ', hσ'_dm, fun x => ?_⟩
        rw [hcount, hpt_eq x]
        have h1 := partialTraceRight_mono (submatrix_mono (hσW_le x) eB.symm)
        have hsmul : partialTraceRight
            ((((4 : ℝ) ^ aliceToBobCount P.dir t) • σW).submatrix eB.symm eB.symm) =
            ((4 : ℝ) ^ aliceToBobCount P.dir t) • σ' := by
          ext i j
          simp [σ', partialTraceRight_apply, Complex.real_smul]
        rwa [hsmul] at h1
    · -- `X` is empty: any density matrix (e.g. `maxMixed`) vacuously satisfies `∀ x : X, ...`!
      have : Nonempty (Y × BobReg P.dir (t + 1) ιB) := by
        obtain ⟨y₀⟩ := ‹Nonempty Y›
        obtain ⟨b₀⟩ := ‹Nonempty ιB›
        exact ⟨(y₀, b₀, fun _ => false)⟩
      exact ⟨maxMixed _, isDensityMatrix_maxMixed _, fun x => (hneX ⟨x⟩).elim⟩

/-- Corollary at the final step (`t = P.qubits + 1`, after the final unitary layer and Bob's
Naimark POVM isometry): there exists a density matrix `σB` on `Y × (BobReg P.dir q ιB × B)`
(independent of Alice's input `x`!) dominating Bob's post-Naimark reduced state for every `x`
with factor `4^{q_A}`. -/
theorem protocol_bobFinal_domination {X Y A B ιA ιB : Type*}
    [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Nonempty ιA] [Nonempty ιB] [Nonempty Y] [Nonempty B]
    (P : QuantumProtocol X Y A B ιA ιB) (pY : PMF Y) :
    let q := P.qubits
    let bobDilated (x : X) :
        EuclideanSpace ℂ ((AliceReg P.dir q ιA × A) × (Y × (BobReg P.dir q ιB × B))) :=
      WithLp.toLp 2 fun ⟨pA, y, pB⟩ =>
        ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
          ((((P.alicePOVM x).naimarkIsometry ⊗ₖ (P.bobPOVM y).naimarkIsometry) *ᵥ
            (P.finalBipartiteState x y).ofLp) (pA, pB))
    ∃ σB : Matrix (Y × (BobReg P.dir q ιB × B)) (Y × (BobReg P.dir q ιB × B)) ℂ,
      IsDensityMatrix σB ∧
      ∀ x : X, partialTraceLeft (pureState (bobDilated x)) ≤
        ((4 : ℝ) ^ aliceToBobCount P.dir q) • σB := by
  classical
  intro q bobDilated
  by_cases hneX : Nonempty X
  · obtain ⟨x₀⟩ := hneX
    obtain ⟨σ, hσ_dm, hσ_le⟩ := protocol_bobState_domination P pY q le_rfl
    let W := bobStepBlock P q le_rfl
    have hstep := fun x => bobStateAt_succ_same_split P pY x q le_rfl
    have hW_mem : W ∈ unitaryGroup (Y × BobReg P.dir q ιB) ℂ := (hstep x₀).1
    let σW := W * σ * Wᴴ
    have hσW_dm : IsDensityMatrix σW := hσ_dm.conj_unitary hW_mem
    -- Block-diagonal Bob Naimark isometry `V_B = ⊕_y (P.bobPOVM y).naimarkIsometry`.
    let VB : Matrix (Y × (BobReg P.dir q ιB × B)) (Y × BobReg P.dir q ιB) ℂ :=
      Matrix.of fun ⟨y, b⟩ ⟨y', b'⟩ =>
        if y = y' then (P.bobPOVM y).naimarkIsometry b b' else 0
    have hVB_iso : VBᴴ * VB = 1 := by
      ext ⟨y, b⟩ ⟨y', b'⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, VB]
      rw [Fintype.sum_prod_type]
      by_cases hy : y = y'
      · subst hy
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, Prod.mk.injEq, true_and]
          have hI := (P.bobPOVM y).conjTranspose_naimarkIsometry_mul
          have hent := congrFun (congrFun hI b) b'
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
        · intro y'' _ hy''; simp [hy'']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Prod.mk.injEq, hy, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun b'' _ => ?_
        by_cases h1 : y'' = y
        · subst h1; simp [hy]
        · simp [h1]
    refine ⟨VB * σW * VBᴴ, hσW_dm.conj_isometry hVB_iso, fun x => ?_⟩
    -- `partialTraceLeft (pureState (bobDilated x)) = VB * bobStateAt (q+1) * VBᴴ`.
    have hpt_dil : partialTraceLeft (pureState (bobDilated x)) =
        VB * bobStateAt P pY x (q + 1) le_rfl q * VBᴴ := by
      have hVA_iso := (P.alicePOVM x).conjTranspose_naimarkIsometry_mul
      ext ⟨y, pB⟩ ⟨y', pB'⟩
      simp only [partialTraceLeft_apply, pureState_apply, bobDilated, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      let st (y₁ : Y) (iA : AliceReg P.dir q ιA) (iB : BobReg P.dir q ιB) : ℂ :=
        (P.stateAt x y₁ (q + 1) le_rfl).ofLp ((splitEquiv P.dir q ιA ιB).symm (iA, iB))
      have hact : ∀ (y₁ : Y) (pA : AliceReg P.dir q ιA × A) (rB : BobReg P.dir q ιB × B),
          (((P.alicePOVM x).naimarkIsometry ⊗ₖ (P.bobPOVM y₁).naimarkIsometry) *ᵥ
            (P.finalBipartiteState x y₁).ofLp) (pA, rB) =
            ∑ iA : AliceReg P.dir q ιA, ∑ iB : BobReg P.dir q ιB,
              (P.alicePOVM x).naimarkIsometry pA iA *
              (P.bobPOVM y₁).naimarkIsometry rB iB * st y₁ iA iB := by
        intro y₁ pA rB
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
        rfl
      simp_rw [hact]
      have hA_cancel : ∀ (iA₁ iA₂ : AliceReg P.dir q ιA),
          ∑ pA : AliceReg P.dir q ιA × A,
            (P.alicePOVM x).naimarkIsometry pA iA₁ *
              star ((P.alicePOVM x).naimarkIsometry pA iA₂) =
            if iA₂ = iA₁ then (1 : ℂ) else 0 := fun iA₁ iA₂ => by
        have hent := congrFun (congrFun hVA_iso iA₂) iA₁
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using hent
      have hlhs :
          ∑ pA : AliceReg P.dir q ιA × A,
            ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
              (∑ iA₁, ∑ iB₁, (P.alicePOVM x).naimarkIsometry pA iA₁ *
                (P.bobPOVM y).naimarkIsometry pB iB₁ * st y iA₁ iB₁) *
            star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) *
              (∑ iA₂, ∑ iB₂, (P.alicePOVM x).naimarkIsometry pA iA₂ *
                (P.bobPOVM y').naimarkIsometry pB' iB₂ * st y' iA₂ iB₂)) =
          ∑ iB₁ : BobReg P.dir q ιB, ∑ iB₂ : BobReg P.dir q ιB,
            (P.bobPOVM y).naimarkIsometry pB iB₁ *
            (∑ iA : AliceReg P.dir q ιA,
              ((Real.sqrt (pY y).toReal : ℝ) : ℂ) * st y iA iB₁ *
              star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) * st y' iA iB₂)) *
            star ((P.bobPOVM y').naimarkIsometry pB' iB₂) := by
        calc ∑ pA : AliceReg P.dir q ιA × A,
              ((Real.sqrt (pY y).toReal : ℝ) : ℂ) *
                (∑ iA₁, ∑ iB₁, (P.alicePOVM x).naimarkIsometry pA iA₁ *
                  (P.bobPOVM y).naimarkIsometry pB iB₁ * st y iA₁ iB₁) *
              star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) *
                (∑ iA₂, ∑ iB₂, (P.alicePOVM x).naimarkIsometry pA iA₂ *
                  (P.bobPOVM y').naimarkIsometry pB' iB₂ * st y' iA₂ iB₂))
            = ∑ pA, ∑ iA₁, ∑ iB₁, ∑ iA₂, ∑ iB₂,
                ((P.alicePOVM x).naimarkIsometry pA iA₁ *
                  star ((P.alicePOVM x).naimarkIsometry pA iA₂)) *
                ((P.bobPOVM y).naimarkIsometry pB iB₁ *
                  (((Real.sqrt (pY y).toReal : ℝ) : ℂ) * st y iA₁ iB₁ *
                  star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) * st y' iA₂ iB₂)) *
                  star ((P.bobPOVM y').naimarkIsometry pB' iB₂)) := by
              refine Finset.sum_congr rfl fun pA _ => ?_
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
                (∑ pA, (P.alicePOVM x).naimarkIsometry pA iA₁ *
                  star ((P.alicePOVM x).naimarkIsometry pA iA₂)) *
                ((P.bobPOVM y).naimarkIsometry pB iB₁ *
                  (((Real.sqrt (pY y).toReal : ℝ) : ℂ) * st y iA₁ iB₁ *
                  star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) * st y' iA₂ iB₂)) *
                  star ((P.bobPOVM y').naimarkIsometry pB' iB₂)) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iA₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iA₂ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₂ _ => ?_
              rw [← Finset.sum_mul]
          _ = ∑ iA₁, ∑ iB₁, ∑ iB₂,
                (P.bobPOVM y).naimarkIsometry pB iB₁ *
                  (((Real.sqrt (pY y).toReal : ℝ) : ℂ) * st y iA₁ iB₁ *
                  star (((Real.sqrt (pY y').toReal : ℝ) : ℂ) * st y' iA₁ iB₂)) *
                  star ((P.bobPOVM y').naimarkIsometry pB' iB₂) := by
              refine Finset.sum_congr rfl fun iA₁ _ => Finset.sum_congr rfl fun iB₁ _ => ?_
              rw [Finset.sum_eq_single iA₁]
              · refine Finset.sum_congr rfl fun iB₂ _ => ?_
                rw [hA_cancel iA₁ iA₁]; simp
              · intro iA₂ _ hi
                refine Finset.sum_eq_zero fun iB₂ _ => ?_
                rw [hA_cancel iA₁ iA₂]; simp [hi]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = _ := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₁ _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iB₂ _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [hlhs]
      symm
      conv_rhs => rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y']
      · refine Finset.sum_congr rfl fun iB₂ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single y, Finset.sum_mul]
        · refine Finset.sum_congr rfl fun iB₁ _ => ?_
          simp only [VB, Matrix.of_apply, ↓reduceIte, bobStateAt, partialTraceLeft_apply,
            pureState_apply, bobPurifAt, st]
        · intro y₁ _ hy₁
          refine Finset.sum_eq_zero fun iB₁ _ => by simp [VB, Ne.symm hy₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₂ _ hy₂
        refine Finset.sum_eq_zero fun iB₂ _ => by simp [VB, Ne.symm hy₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpt_dil, (hstep x).2]
    have h1 := conj_mono (hσ_le x) W
    have h2 : W * bobStateAt P pY x q (Nat.le_succ q) q * Wᴴ ≤
        ((4 : ℝ) ^ aliceToBobCount P.dir q) • σW := by
      simpa [σW, Matrix.mul_smul, Matrix.smul_mul] using h1
    have h3 := conj_mono h2 VB
    simpa [Matrix.mul_smul, Matrix.smul_mul] using h3
  · have : Nonempty (Y × (BobReg P.dir q ιB × B)) := by
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      obtain ⟨b₀⟩ := ‹Nonempty ιB›
      obtain ⟨bB⟩ := ‹Nonempty B›
      exact ⟨(y₀, (b₀, fun _ => false), bB)⟩
    exact ⟨maxMixed _, isDensityMatrix_maxMixed _, fun x => (hneX ⟨x⟩).elim⟩

end Papers.arxiv_2505_16457
