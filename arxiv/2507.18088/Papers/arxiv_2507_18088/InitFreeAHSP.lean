module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sekang Kwon, Jeong San Kim, "An
   Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem",
   arXiv:2507.18088, https://arxiv.org/abs/2507.18088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2507_18088.StandardAHSP
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initialization-Free Quantum Algorithm for the Abelian Hidden Subgroup Problem

This module formalizes Section 4 (`sec:ifqa`, Definition 4 `\label{defn:S_z}` and Eqs.
`\eqref{ifqa:initial}`–`\eqref{ifqa:mixed_prob}`) of Sekang Kwon and Jeong San Kim,
*An Initialization-free Quantum Algorithm for General Abelian Hidden Subgroup Problem*
(`arXiv:2507.18088`), building directly on `Cslib.Quantum.{ket, prodState, onFirst, onSecond,
unitaryEquiv, measure, condState, postMeasure, IsDensityMatrix, pureState, partialTraceLeft}`.

All results are proved for an arbitrary finite abelian group `G = ⨁_{j=1}^k ℤ_{N_j}`, an arbitrary
subgroup `H ≤ G` (strictly generalizing Eq. `\eqref{decompsH}`), and an arbitrary finite abelian
auxiliary register `Y = ⨁_{j=1}^m ℤ_{M_j}` with a separating oracle `f : G → Y`:

- Definition 4 (`\label{defn:S_z}`, Eq. `\eqref{S_w}`): the Hermitian involutive unitary
  `unitaryS M_Y z`, its exact factorization `S_z = F_Y^2 D_z` (`unitaryS_eq_qft_sq_mul_phaseDiag`),
  and the exact kickback operator identity
  `(I_A ⊗ S_z) U_f (I_A ⊗ S_z) U_f = D_{f,z} ⊗ I_B` (`ifqaKickback_eq_kronecker`).
- Pure-state evolution (Eqs. `\eqref{ifqa:QFT}`–`\eqref{ifqa:prob}`):
  `ifqaState1_eq`, `ifqaState2_eq` (exact corrected form of Eq. `\eqref{ifqa:U_f}`, together with
  the compiling witness `unitaryS_not_smul_negState`), `ifqaState3_eq` (exact restoration of
  `|Φ⟩_B`), `ifqaState3_eq_coset_sum`, `ifqaState4_eq`, `ifqaProbZ_eq` (Eq. `\eqref{ifqa:prob_z}`),
  and `ifqaAvgProb_eq` (Eq. `\eqref{ifqa:prob}`: expected measurement probability equals
  `|H| / |G|` on `H⊥` and `0` outside `H⊥`).
- Mixed-state quantum channel `Λ` (Eqs. `\eqref{ifqa:superoperator}`–`\eqref{ifqa:mixed_prob}`):
  `ifqaChannel`, `isDensityMatrix_ifqaChannel`, exact factorization
  `Λ(|0⟩⟨0|_A ⊗ ρ_B) = ρ_{H⊥} ⊗ ρ_B` (`ifqaChannel_init_eq_uniform_kron`), exact auxiliary
  restoration `Tr_A(Λ(|0⟩⟨0|_A ⊗ ρ_B)) = ρ_B` (`partialTraceLeft_ifqaChannel_init`),
  exact mixed-state measurement probability `Tr[(|τ⟩⟨τ|_A ⊗ I_B) Λ(|0⟩⟨0|_A ⊗ ρ_B)] = |H| / |G|`
  (`ifqaChannel_mixed_prob`), and multi-round state preservation (`ifqaChannel_iter_restores_aux`).
-/

public section

namespace Papers.arxiv_2507_18088

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Definition 4 (`defn:S_z`): The Unitary Operator `S_z` and Its Factorization -/

private noncomputable def phaseDiagMatrix {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ :=
  Matrix.diagonal fun y ↦ ZMod.stdAddChar (genInnerProd M_Y z y)

private theorem phaseDiagMatrix_mem_unitaryGroup {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) :
    phaseDiagMatrix M_Y z ∈ unitaryGroup (CyclicProd m M_Y) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [phaseDiagMatrix, Matrix.star_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl, Complex.star_def, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), star_zero, mul_zero]

/-- Diagonal character-phase unitary `D_z |y⟩ = (∏_j ω_{h_j}^{z_j y_j}) |y⟩` on `Y`. -/
noncomputable def phaseDiag {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) : unitaryGroup (CyclicProd m M_Y) ℂ :=
  ⟨phaseDiagMatrix M_Y z, phaseDiagMatrix_mem_unitaryGroup M_Y z⟩

/-- Action of `phaseDiag M_Y z` on a computational basis state `|y⟩`. -/
theorem phaseDiag_ket {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z y : CyclicProd m M_Y) :
    unitaryEquiv (phaseDiag M_Y z) (ket y) =
      ZMod.stdAddChar (genInnerProd M_Y z y) • ket y := by
  ext x
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change (∑ w : CyclicProd m M_Y, phaseDiagMatrix M_Y z x w * (ket y).ofLp w) = _
  simp only [phaseDiagMatrix, Matrix.diagonal_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- **Definition 4 (`\label{defn:S_z}`, Eq. `\eqref{S_w}` of `arXiv:2507.18088`)**:
the unitary operator `S_z` on auxiliary register `Y = ⨁_{j=1}^m ℤ_{h_j}` acting on computational
basis states by `S_z |y⟩ = (∏_j ω_{h_j}^{z_j y_j}) |-y⟩`. -/
noncomputable def unitaryS {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) : unitaryGroup (CyclicProd m M_Y) ℂ :=
  abelianQFT M_Y * abelianQFT M_Y * phaseDiag M_Y z

/-- **Exact factorization** `S_z = F_Y^2 D_z` showing that `S_z` reduces to two QFTs on `Y`
plus a diagonal character-phase unitary `D_z`. -/
theorem unitaryS_eq_qft_sq_mul_phaseDiag {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) :
    unitaryS M_Y z = abelianQFT M_Y * abelianQFT M_Y * phaseDiag M_Y z := by
  rfl

/-- **Equation `\eqref{S_w}` (Definition 4)**: action of `unitaryS M_Y z` on a standard basis
state `|y⟩`: `S_z |y⟩ = (∏_{j=1}^m ω_{h_j}^{z_j y_j}) |-y⟩`. -/
theorem unitaryS_ket {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z y : CyclicProd m M_Y) :
    unitaryEquiv (unitaryS M_Y z) (ket y) =
      (∏ j : Fin m, ZMod.stdAddChar (z j * y j)) • ket (-y) := by
  rw [unitaryS_eq_qft_sq_mul_phaseDiag, unitaryEquiv_mul, phaseDiag_ket, map_smul,
    abelianQFT_mul_self_ket, stdAddChar_genInnerProd_eq_prod]

/-- Action of `unitaryS M_Y z` in generalized-inner-product form:
`S_z |y⟩ = ω_{M_Y}^{z · y} |-y⟩`. -/
theorem unitaryS_ket_eq_genInnerProd {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z y : CyclicProd m M_Y) :
    unitaryEquiv (unitaryS M_Y z) (ket y) =
      ZMod.stdAddChar (genInnerProd M_Y z y) • ket (-y) := by
  rw [unitaryS_ket, stdAddChar_genInnerProd_eq_prod]

/-- Matrix entries of `unitaryS M_Y z`: `(S_z)_{y', y} = ω^{z · y}` if `y' = -y`, else `0`. -/
theorem unitaryS_apply {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z y' y : CyclicProd m M_Y) :
    (unitaryS M_Y z : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) y' y =
      if y' = -y then ZMod.stdAddChar (genInnerProd M_Y z y) else 0 := by
  have h := congrArg (fun v : EuclideanSpace ℂ (CyclicProd m M_Y) ↦ v.ofLp y')
    (unitaryS_ket_eq_genInnerProd M_Y z y)
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply] at h
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

/-- `S_z` is an involution: `S_z * S_z = 1`. -/
theorem unitaryS_mul_self {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) : unitaryS M_Y z * unitaryS M_Y z = 1 := by
  apply Subtype.ext
  ext y' y
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  simp only [unitaryS_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (-y)]
  · rw [ite_eq_left rfl, neg_neg]
    by_cases hy : y' = y
    · subst hy
      rw [ite_eq_left rfl, ite_eq_left rfl, ← AddChar.map_add_eq_mul, genInnerProd_neg_right,
        neg_add_cancel, AddChar.map_zero_eq_one]
    · rw [ite_eq_right hy, ite_eq_right hy]
  · intro w _ hw
    rw [ite_eq_right hw]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `S_z` is Hermitian: `S_zᴴ = S_z`. -/
theorem unitaryS_conjTranspose {m : ℕ} (M_Y : Fin m → ℕ) [∀ j, NeZero (M_Y j)]
    (z : CyclicProd m M_Y) :
    (unitaryS M_Y z : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ)ᴴ = unitaryS M_Y z := by
  ext y' y
  rw [Matrix.conjTranspose_apply, unitaryS_apply, unitaryS_apply]
  have heq : (y = -y') ↔ y' = -y := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  rw [if_congr heq rfl rfl]
  split_ifs with h
  · rw [h, Complex.star_def, ← AddChar.map_neg_eq_conj, genInnerProd_neg_right, neg_neg]
  · exact star_zero _

/-! ### Phase-Kickback Operator Identity and Pure-State Evolution (Eqs. (20)–(30)) -/

/-- The kickback unitary `(I_A ⊗ S_z) U_f (I_A ⊗ S_z) U_f` acting on `G × Y`. -/
noncomputable def ifqaKickback {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    unitaryGroup (CyclicProd k N × CyclicProd m M_Y) ℂ :=
  onSecond (unitaryS M_Y z) * abelianAddOracle f * onSecond (unitaryS M_Y z) * abelianAddOracle f

/-- Diagonal phase matrix `D_{f,z}` on register `A` with entries `ω_{M_Y}^{z · f(x)}`. -/
noncomputable def phaseOracleDiag {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    Matrix (CyclicProd k N) (CyclicProd k N) ℂ :=
  Matrix.diagonal fun x ↦ ZMod.stdAddChar (genInnerProd M_Y z (f x))

/-- **Core phase-kickback identity on basis states**:
`(I_A ⊗ S_z) U_f (I_A ⊗ S_z) U_f |x, b⟩ = ω^{z · f(x)} |x, b⟩` — independent of `b` and leaving
register `B` completely unchanged! -/
theorem ifqaKickback_ket {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (x : CyclicProd k N) (b : CyclicProd m M_Y) :
    unitaryEquiv (ifqaKickback f z) (ket (x, b)) =
      ZMod.stdAddChar (genInnerProd M_Y z (f x)) • ket (x, b) := by
  have honSecond : ∀ (w : CyclicProd m M_Y),
      unitaryEquiv (onSecond (ι := CyclicProd k N) (unitaryS M_Y z)) (ket (x, w)) =
        ZMod.stdAddChar (genInnerProd M_Y z w) • ket (x, -w) := fun w ↦ by
    rw [← prodState_ket]
    ext ⟨x', b'⟩
    rw [unitaryEquiv_apply, coe_onSecond, kronecker_mulVec_prodState, Matrix.one_mulVec,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ket_apply, Prod.mk.injEq]
    have hS := congrArg (fun v : EuclideanSpace ℂ (CyclicProd m M_Y) ↦ v.ofLp b')
      (unitaryS_ket_eq_genInnerProd M_Y z w)
    rw [unitaryEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply] at hS
    rw [hS]
    by_cases hx : x' = x <;> by_cases hb : b' = -w <;> simp [hx, hb]
  rw [ifqaKickback, unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul,
    unitaryEquiv_abelianAddOracle_ket, honSecond, map_smul, unitaryEquiv_abelianAddOracle_ket,
    map_smul, neg_add, add_assoc, neg_add_cancel, add_zero, honSecond, smul_smul, neg_neg,
    ← AddChar.map_add_eq_mul, genInnerProd_add_right, genInnerProd_neg_right]
  congr 2
  abel

/-- **Matrix-level kickback factorization**:
`(I_A ⊗ S_z) U_f (I_A ⊗ S_z) U_f = D_{f,z} ⊗ I_B`. -/
theorem ifqaKickback_eq_kronecker {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    (ifqaKickback f z : Matrix (CyclicProd k N × CyclicProd m M_Y) _ ℂ) =
      phaseOracleDiag f z ⊗ₖ (1 : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) := by
  ext ⟨x', b'⟩ ⟨x, b⟩
  have h := congrArg
    (fun v : EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) ↦ v.ofLp (x', b'))
    (ifqaKickback_ket f z x b)
  rw [unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h
  simp only [ket_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [h, kroneckerMap_apply, phaseOracleDiag, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hx : x' = x <;> by_cases hb : b' = b <;> simp [hx, hb]

/-- Single-round unitary `Λ_z = (F_G ⊗ I_B)(I_A ⊗ S_z) U_f (I_A ⊗ S_z) U_f (F_G ⊗ I_B)`
of the initialization-free AHSP algorithm (Section 4, line 387 of `arXiv:2507.18088`). -/
noncomputable def ifqaUnitary {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    unitaryGroup (CyclicProd k N × CyclicProd m M_Y) ℂ :=
  onFirst (abelianQFT N) * ifqaKickback f z * onFirst (abelianQFT N)

/-- Effective register-`A` matrix `U_A(z) = F_G D_{f,z} F_G` induced by `Λ_z`. -/
noncomputable def ifqaMainMatrix {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    Matrix (CyclicProd k N) (CyclicProd k N) ℂ :=
  (abelianQFT N : Matrix _ _ ℂ) * phaseOracleDiag f z * (abelianQFT N : Matrix _ _ ℂ)

/-- **Exact operator decoupling of `Λ_z`**: `Λ_z = U_A(z) ⊗ I_B` acts trivially on the auxiliary
register `B` for every `z ∈ Y`. -/
theorem ifqaUnitary_eq_kronecker {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y) :
    (ifqaUnitary f z : Matrix (CyclicProd k N × CyclicProd m M_Y) _ ℂ) =
      ifqaMainMatrix f z ⊗ₖ (1 : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) := by
  rw [ifqaUnitary, Submonoid.coe_mul, Submonoid.coe_mul, coe_onFirst,
    ifqaKickback_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one, ifqaMainMatrix]

/-! #### Explicit Pure-State Stages `|φ_0⟩`–`|φ_4⟩` (Eqs. (20)–(28)) -/

/-- Initial pure state `|φ_0⟩_{AB} = |0⟩_A |Φ⟩_B` (line 299 of `arXiv:2507.18088`). -/
noncomputable def ifqaInit {k m : ℕ} (N : Fin k → ℕ) {M_Y : Fin m → ℕ}
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) :=
  prodState (ket (0 : CyclicProd k N)) Φ

/-- Shifted auxiliary state `|Φ + a⟩_B = ∑_b β_b |b + a⟩_B` (Eq. `\eqref{ifqa:Phi+f}`). -/
noncomputable def shiftState {m : ℕ} {M_Y : Fin m → ℕ} [∀ j, NeZero (M_Y j)]
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) (a : CyclicProd m M_Y) :
    EuclideanSpace ℂ (CyclicProd m M_Y) :=
  ∑ b : CyclicProd m M_Y, Φ.ofLp b • ket (b + a)

/-- Negated auxiliary state `|-Φ⟩_B = ∑_b β_b |-b⟩_B` (Eq. `\eqref{Phi_inverse}`). -/
noncomputable def negState {m : ℕ} {M_Y : Fin m → ℕ} [∀ j, NeZero (M_Y j)]
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd m M_Y) :=
  ∑ b : CyclicProd m M_Y, Φ.ofLp b • ket (-b)

/-- Stage 1: `|φ_1⟩_{AB} = U_f (F_G ⊗ I_B) |φ_0⟩_{AB}` (Eq. `\eqref{ifqa:QFT}`). -/
noncomputable def ifqaState1 {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) :=
  unitaryEquiv (abelianAddOracle f) (unitaryEquiv (onFirst (abelianQFT N)) (ifqaInit N Φ))

/-- Stage 2: `|φ_2⟩_{AB} = U_f (I_A ⊗ S_z) |φ_1⟩_{AB}` (Eq. `\eqref{ifqa:U_f}`). -/
noncomputable def ifqaState2 {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) :=
  unitaryEquiv (abelianAddOracle f) (unitaryEquiv (onSecond (unitaryS M_Y z)) (ifqaState1 f Φ))

/-- Stage 3: `|φ_3⟩_{AB} = (I_A ⊗ S_z) |φ_2⟩_{AB}` (Eq. `\eqref{ifqa:U_f2}`). -/
noncomputable def ifqaState3 {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) :=
  unitaryEquiv (onSecond (unitaryS M_Y z)) (ifqaState2 f z Φ)

/-- Stage 4: `|φ_4⟩_{AB} = (F_G ⊗ I_B) |φ_3⟩_{AB}` (Eq. `\eqref{ifqa:final}`). -/
noncomputable def ifqaState4 {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) :=
  unitaryEquiv (onFirst (abelianQFT N)) (ifqaState3 f z Φ)

/-- `|φ_4⟩_{AB} = Λ_z |φ_0⟩_{AB}`. -/
theorem ifqaState4_eq_unitary {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState4 f z Φ = unitaryEquiv (ifqaUnitary f z) (ifqaInit N Φ) := by
  simp [ifqaState4, ifqaState3, ifqaState2, ifqaState1, ifqaUnitary, ifqaKickback,
    unitaryEquiv_mul]

/-- `|φ_4⟩_{AB}` preserves the norm of `|Φ⟩_B` (unit vector when `‖Φ‖ = 1`). -/
theorem norm_ifqaState4 {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ‖ifqaState4 f z Φ‖ = ‖Φ‖ := by
  rw [ifqaState4_eq_unitary, LinearIsometryEquiv.norm_map, ifqaInit, norm_prodState, norm_ket,
    one_mul]

/-- Helper: `prodState ψ (∑ b, c b • φ b) = ∑ b, c b • prodState ψ (φ b)`. -/
private theorem prodState_sum_right {ι κ α : Type*} (s : Finset α)
    (ψ : EuclideanSpace ℂ ι) (φ : α → EuclideanSpace ℂ κ) :
    prodState ψ (∑ a ∈ s, φ a) = ∑ a ∈ s, prodState ψ (φ a) := by
  ext ⟨i, k⟩
  simp [prodState_apply, Finset.mul_sum]

private theorem prodState_smul_right {ι κ : Type*} (c : ℂ)
    (ψ : EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    prodState ψ (c • φ) = c • prodState ψ φ := by
  ext ⟨i, k⟩
  simp [prodState_apply]
  ring

private theorem prodState_sum_left {ι κ α : Type*} (s : Finset α)
    (ψ : α → EuclideanSpace ℂ ι) (φ : EuclideanSpace ℂ κ) :
    prodState (∑ a ∈ s, ψ a) φ = ∑ a ∈ s, prodState (ψ a) φ := by
  ext ⟨i, k⟩
  simp [prodState_apply, Finset.sum_mul]

/-- **Equation `\eqref{ifqa:QFT}`**:
`|φ_1⟩_{AB} = |G|^{-1/2} ∑_{x ∈ G} |x⟩_A |Φ + f(x)⟩_B`. -/
theorem ifqaState1_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState1 f Φ =
      (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) •
        ∑ x : CyclicProd k N, prodState (ket x) (shiftState Φ (f x)) := by
  rw [ifqaState1, ifqaInit, unitaryEquiv_onFirst_prodState, abelianQFT_ket_zero,
    prodState_sum_left, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [prodState_smul_left, map_smul]
  congr 1
  conv_lhs => rw [← sum_smul_ket Φ]
  rw [prodState_sum_right, map_sum, shiftState, prodState_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [prodState_smul_right, prodState_smul_right, map_smul, prodState_ket, prodState_ket,
    unitaryEquiv_abelianAddOracle_ket]

/-- **Equation `\eqref{ifqa:U_f2}`**:
`|φ_3⟩_{AB} = (|G|^{-1/2} ∑_{x ∈ G} ω^{z · f(x)} |x⟩_A) ⊗ |Φ⟩_B`, showing exact restoration of
the arbitrary unknown pure state `|Φ⟩_B`. -/
theorem ifqaState3_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState3 f z Φ =
      prodState
        ((((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) •
          ∑ x : CyclicProd k N,
            (∏ j : Fin m, ZMod.stdAddChar (z j * f x j)) • ket x)
        Φ := by
  have hstep : ifqaState3 f z Φ =
      unitaryEquiv (ifqaKickback f z) (unitaryEquiv (onFirst (abelianQFT N)) (ifqaInit N Φ)) := by
    simp [ifqaState3, ifqaState2, ifqaState1, ifqaKickback, unitaryEquiv_mul]
  rw [hstep, ifqaInit, unitaryEquiv_onFirst_prodState, abelianQFT_ket_zero]
  ext ⟨x, b⟩
  rw [unitaryEquiv_apply, ifqaKickback_eq_kronecker, kronecker_mulVec_prodState,
    Matrix.one_mulVec, prodState_apply]
  dsimp only
  congr 1
  rw [phaseOracleDiag, mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [stdAddChar_genInnerProd_eq_prod, mul_comm]

/-- **Exact corrected Eq. `\eqref{ifqa:U_f}`**:
`|φ_2⟩_{AB} = (|G|^{-1/2} ∑_{x ∈ G} ω^{z · f(x)} |x⟩_A) ⊗ (S_z |Φ⟩_B)`.
Unlike Eq. `\eqref{ifqa:U_f}` in `main.tex:328-330`, the `b`-dependent phase `ω^{z · b}` remains
inside `S_z |Φ⟩_B` rather than factoring outside `|-Φ⟩_B`, and cancels cleanly in Eq.
`\eqref{ifqa:U_f2}` because `S_z^2 = I_B`. -/
theorem ifqaState2_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) (z : CyclicProd m M_Y)
    (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState2 f z Φ =
      prodState
        ((((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) •
          ∑ x : CyclicProd k N,
            (∏ j : Fin m, ZMod.stdAddChar (z j * f x j)) • ket x)
        (unitaryEquiv (unitaryS M_Y z) Φ) := by
  have hinv : ifqaState2 f z Φ = unitaryEquiv (onSecond (unitaryS M_Y z)) (ifqaState3 f z Φ) := by
    rw [ifqaState3, ← unitaryEquiv_mul]
    have h1 : onSecond (ι := CyclicProd k N) (unitaryS M_Y z) *
        onSecond (ι := CyclicProd k N) (unitaryS M_Y z) = 1 := by
      apply Subtype.ext
      rw [Submonoid.coe_mul, coe_onSecond, ← mul_kronecker_mul, Matrix.mul_one,
        ← Submonoid.coe_mul, unitaryS_mul_self, Submonoid.coe_one, one_kronecker_one,
        Submonoid.coe_one]
    rw [h1, unitaryEquiv_one]
  rw [hinv, ifqaState3_eq]
  ext ⟨x, b⟩
  rw [unitaryEquiv_apply, coe_onSecond, kronecker_mulVec_prodState, Matrix.one_mulVec,
    prodState_apply, unitaryEquiv_apply]

/-- **Formalization note 3** (`main.tex:326-336`, Eq. `\eqref{ifqa:U_f}`):
on `Y = ℤ_2` with `z = 1` and `|Φ⟩ = |0⟩ + |1⟩`, `S_z |Φ⟩ = |0⟩ - |1⟩` is not a scalar multiple
of `|-Φ⟩ = |0⟩ + |1⟩`, demonstrating why the `b`-dependent phase cannot be factored outside
`|-Φ⟩_B` in Eq. `\eqref{ifqa:U_f}` (while `S_z (S_z |Φ⟩) = |Φ⟩` leaves Eq. `\eqref{ifqa:U_f2}` and
all downstream results unaffected). -/
theorem unitaryS_not_smul_negState :
    let M_Y : Fin 1 → ℕ := fun _ ↦ 2
    let z : CyclicProd 1 M_Y := fun _ ↦ 1
    let Φ : EuclideanSpace ℂ (CyclicProd 1 M_Y) :=
      ket (0 : CyclicProd 1 M_Y) + ket (fun _ ↦ (1 : ZMod 2))
    ∀ c : ℂ, unitaryEquiv (unitaryS M_Y z) Φ ≠ c • negState Φ := by
  intro M_Y z Φ c heq
  have hneg : negState Φ = Φ := by
    ext x
    rw [negState, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (-x)]
    · rw [neg_neg, ite_eq_left rfl]
      have hx : (-x : CyclicProd 1 M_Y) = x := by
        ext j
        fin_cases j
        change -(x 0) = x 0
        have h : x 0 = 0 ∨ x 0 = 1 := by
          rcases x 0 with ⟨v, hv⟩
          interval_cases v <;> [left; right] <;> rfl
        rcases h with h0 | h1
        · simp [h0]
        · rw [h1]; decide
      rw [hx]
    · intro b _ hb
      exact ite_eq_right fun hxb ↦ hb (by rw [hxb, neg_neg])
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hS : unitaryEquiv (unitaryS M_Y z) Φ =
      ket (0 : CyclicProd 1 M_Y) - ket (fun _ ↦ (1 : ZMod 2)) := by
    rw [show Φ = ket (0 : CyclicProd 1 M_Y) + ket (fun _ ↦ (1 : ZMod 2)) from rfl, map_add,
      unitaryS_ket, unitaryS_ket]
    have h0 : (∏ j : Fin 1, ZMod.stdAddChar (z j * (0 : CyclicProd 1 M_Y) j)) = 1 := by simp
    have h1 : (∏ j : Fin 1, ZMod.stdAddChar (z j * (fun _ : Fin 1 ↦ (1 : ZMod 2)) j)) = -1 := by
      simp only [Fin.prod_univ_one, z, mul_one]
      have h1nat : (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) := rfl
      rw [ZMod.stdAddChar_apply, h1nat, ZMod.toCircle_natCast]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℕ) / (2 : ℕ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_pi_mul_I]
    have hneg0 : -(0 : CyclicProd 1 M_Y) = 0 := neg_zero
    have hneg1 : -(fun _ : Fin 1 ↦ (1 : ZMod 2)) = fun _ ↦ (1 : ZMod 2) := by
      ext j; fin_cases j; decide
    rw [h0, h1, hneg0, hneg1, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hS, hneg] at heq
  have hval0 := congrArg (fun v : EuclideanSpace ℂ (CyclicProd 1 M_Y) ↦ v.ofLp 0) heq
  have hval1 := congrArg
    (fun v : EuclideanSpace ℂ (CyclicProd 1 M_Y) ↦ v.ofLp (fun _ ↦ (1 : ZMod 2))) heq
  have hne01 : (0 : CyclicProd 1 M_Y) ≠ fun _ ↦ (1 : ZMod 2) := fun h ↦ by
    have := congrFun h 0
    exact zero_ne_one this
  simp only [Φ, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply, ite_true, ite_eq_right hne01,
    ite_eq_right hne01.symm, sub_zero, add_zero, zero_sub, zero_add] at hval0 hval1
  have hcontr : (1 : ℂ) = -1 := by
    have h0' : (1 : ℂ) = c := by simpa using hval0
    have h1' : (-1 : ℂ) = c := by simpa using hval1
    exact h0'.trans h1'.symm
  norm_num at hcontr

/-- **Equation `\eqref{ifqa:coset}`** (generalized to any subgroup `H ≤ G`):
`|φ_3⟩_{AB} = √(|H| / |G|) ∑_{r ∈ R} ω^{z · f(r)} |r + H⟩_A |Φ⟩_B`. -/
theorem ifqaState3_eq_coset_sum {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q)
    (z : CyclicProd m M_Y) (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState3 f z Φ =
      prodState
        (((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
          ∑ q : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) • cosetState N H (rep q))
        Φ := by
  rw [ifqaState3_eq]
  congr 1
  have hsum :
      (∑ x : CyclicProd k N, (∏ j : Fin m, ZMod.stdAddChar (z j * f x j)) • ket x) =
      ∑ q : CyclicProd k N ⧸ H,
        ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) • ∑ h : H, ket (rep q + h.1) := by
    rw [← Fintype.sum_equiv (cosetSplitEquiv H rep hrep)
      (fun p ↦ ZMod.stdAddChar (genInnerProd M_Y z (f (rep p.1))) • ket (rep p.1 + p.2.1))
      (fun x ↦ (∏ j : Fin m, ZMod.stdAddChar (z j * f x j)) • ket x)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.smul_sum]
    · intro ⟨q, h⟩
      rw [cosetSplitEquiv_apply, hf.map_add_of_mem (rep q) h.2, stdAddChar_genInnerProd_eq_prod]
  rw [hsum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [cosetState_eq_sum, smul_smul, smul_smul, smul_smul]
  congr 1
  have hHpos : (0 : ℝ) < Fintype.card H :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩)
  have hreal :
      Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) *
        (Real.sqrt (Fintype.card H))⁻¹ =
      (Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv, mul_right_comm,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hHpos).ne', one_mul]
  have hC :
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) *
        (((Real.sqrt (Fintype.card H))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (Fintype.card (CyclicProd k N)))⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hreal
  rw [mul_right_comm, hC]

/-- **Equation `\eqref{ifqa:final}`** (generalized to any subgroup `H ≤ G`):
`|φ_4⟩_{AB} = ((|H| / |G|) ∑_{r ∈ R} ω^{z · f(r)} ∑_{t ∈ H⊥} ω_M^{r · t} |t⟩_A) ⊗ |Φ⟩_B`.
Register `A` and auxiliary register `B` are unentangled, and `B` is restored to `|Φ⟩_B`. -/
theorem ifqaState4_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q)
    (z : CyclicProd m M_Y) (Φ : EuclideanSpace ℂ (CyclicProd m M_Y)) :
    ifqaState4 f z Φ =
      prodState
        (((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)) •
          ∑ q : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) •
              ∑ t : orthogonalSubgroup N H,
                ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket t.1)
        Φ := by
  rw [ifqaState4, ifqaState3_eq_coset_sum H hf rep hrep z Φ, unitaryEquiv_onFirst_prodState]
  congr 1
  rw [map_smul, map_sum]
  have hterm : ∀ q : CyclicProd k N ⧸ H,
      unitaryEquiv (abelianQFT N)
        (ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) • cosetState N H (rep q)) =
      ((Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) : ℝ) : ℂ) •
        (ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) •
          ∑ t : orthogonalSubgroup N H,
            ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket t.1) := fun q ↦ by
    rw [map_smul, abelianQFT_cosetState, smul_comm]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, smul_smul]
  congr 1
  have hreal :
      Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) *
        Real.sqrt ((Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)) =
      (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N) :=
    Real.mul_self_sqrt (by positivity)
  rw [← Complex.ofReal_mul, hreal, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_natCast]

/-- Exact amplitude of `|t⟩_A` in the register-`A` factor of `|φ_4⟩_{AB}` for fixed `z ∈ Y`. -/
theorem ifqaMainMatrix_apply_zero {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q)
    (z : CyclicProd m M_Y) (τ : CyclicProd k N) :
    ifqaMainMatrix f z τ 0 =
      if τ ∈ orthogonalSubgroup N H then
        ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)) *
          ∑ q : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) *
              ZMod.stdAddChar (genInnerProd N (rep q) τ)
      else 0 := by
  have h4 := ifqaState4_eq H hf rep hrep z (ket (0 : CyclicProd m M_Y))
  rw [ifqaState4_eq_unitary] at h4
  have hentry := congrArg
    (fun v : EuclideanSpace ℂ (CyclicProd k N × CyclicProd m M_Y) ↦ v.ofLp (τ, 0)) h4
  rw [unitaryEquiv_apply, ifqaUnitary_eq_kronecker, ifqaInit, kronecker_mulVec_prodState,
    Matrix.one_mulVec] at hentry
  dsimp only at hentry
  rw [mulVec, dotProduct, ket_apply, ite_eq_left rfl, mul_one] at hentry
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hentry
  rw [hentry, prodState_apply, ket_apply, ite_eq_left rfl, mul_one, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hqterm : ∀ q : CyclicProd k N ⧸ H,
      (ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) •
        ∑ t : orthogonalSubgroup N H,
          ZMod.stdAddChar (genInnerProd N (rep q) t.1) • ket t.1).ofLp τ =
      if τ ∈ orthogonalSubgroup N H then
        ZMod.stdAddChar (genInnerProd M_Y z (f (rep q))) *
          ZMod.stdAddChar (genInnerProd N (rep q) τ)
      else 0 := fun q ↦ by
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hτ : τ ∈ orthogonalSubgroup N H
    · rw [ite_eq_left hτ, Finset.sum_eq_single (⟨τ, hτ⟩ : orthogonalSubgroup N H)]
      · simp
      · intro t _ ht
        exact ite_eq_right fun heq ↦ ht (Subtype.ext heq.symm)
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hτ]
      have h0 : (∑ t : orthogonalSubgroup N H,
          if τ = t.1 then (ZMod.stdAddChar (genInnerProd N (rep q) t.1) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun (heq : τ = t.1) ↦ hτ (heq ▸ t.2)
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl fun q _ ↦ hqterm q]
  by_cases hτ : τ ∈ orthogonalSubgroup N H <;> simp [hτ]

/-- **Equation `\eqref{ifqa:prob_z}`**: for a given `z ∈ Y` and any normalized pure auxiliary state
`‖Φ‖ = 1`, the probability of measuring `τ ∈ H⊥` on register `A` is
`(|H| / |G|)^2 ∑_{r, r' ∈ R} ω^{z · (f(r) - f(r'))} ω_M^{(r - r') · τ}` (and `0` for `τ ∉ H⊥`). -/
theorem ifqaProbZ_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (rep : (CyclicProd k N ⧸ H) → CyclicProd k N)
    (hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q)
    (z : CyclicProd m M_Y) {Φ : EuclideanSpace ℂ (CyclicProd m M_Y)} (hΦ : ‖Φ‖ = 1)
    (τ : CyclicProd k N) :
    ((‖condState τ (ifqaState4 f z Φ)‖ ^ 2 : ℝ) : ℂ) =
      if τ ∈ orthogonalSubgroup N H then
        ((Fintype.card H : ℂ) ^ 2 / (Fintype.card (CyclicProd k N) : ℂ) ^ 2) *
          ∑ q₁ : CyclicProd k N ⧸ H, ∑ q₂ : CyclicProd k N ⧸ H,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂))) *
              ZMod.stdAddChar (genInnerProd N (rep q₁ - rep q₂) τ)
      else 0 := by
  have hcond : condState τ (ifqaState4 f z Φ) = ifqaMainMatrix f z τ 0 • Φ := by
    ext b
    rw [condState_apply, ifqaState4_eq_unitary, unitaryEquiv_apply, ifqaUnitary_eq_kronecker,
      ifqaInit, kronecker_mulVec_prodState, Matrix.one_mulVec]
    dsimp only
    rw [mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hcond, norm_smul, hΦ, mul_one]
  have hmc : ((‖ifqaMainMatrix f z τ 0‖ ^ 2 : ℝ) : ℂ) =
      ifqaMainMatrix f z τ 0 * (starRingEnd ℂ) (ifqaMainMatrix f z τ 0) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmc, ifqaMainMatrix_apply_zero H hf rep hrep z τ]
  split_ifs with hτ
  · simp only [map_mul, map_div₀, map_natCast, map_sum]
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← genInnerProd_neg_right,
        ← genInnerProd_add_right, ← sub_eq_add_neg, ← genInnerProd_neg_left,
        ← genInnerProd_add_left, ← sub_eq_add_neg]
  · simp

/-- **Equation `\eqref{ifqa:prob}`**: averaging over a uniformly random `z ∈ Y`, the expected
probability of measuring `τ` on register `A` is `|H| / |G|` when `τ ∈ H⊥` and `0` otherwise —
identical to the standard AHSP algorithm (`standardMeasureProb_eq`), for ANY normalized pure
auxiliary state `|Φ⟩_B`. -/
theorem ifqaAvgProb_eq {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    {Φ : EuclideanSpace ℂ (CyclicProd m M_Y)} (hΦ : ‖Φ‖ = 1) (τ : CyclicProd k N) :
    (Fintype.card (CyclicProd m M_Y) : ℝ)⁻¹ *
      ∑ z : CyclicProd m M_Y, ‖condState τ (ifqaState4 f z Φ)‖ ^ 2 =
      if τ ∈ orthogonalSubgroup N H then
        (Fintype.card H : ℝ) / Fintype.card (CyclicProd k N)
      else 0 := by
  let rep : (CyclicProd k N ⧸ H) → CyclicProd k N := Quotient.out
  have hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q := Quotient.out_eq
  have hinj : Function.Injective (fun q : CyclicProd k N ⧸ H ↦ f (rep q)) := fun q₁ q₂ hq ↦ by
    have := (hf.eq_iff (rep q₁) (rep q₂)).mp hq
    rwa [hrep q₁, hrep q₂] at this
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [Finset.sum_congr rfl fun z _ ↦ ifqaProbZ_eq H hf rep hrep z hΦ τ]
  split_ifs with hτ
  · rw [← Finset.mul_sum]
    have hswap :
        (∑ z : CyclicProd m M_Y, ∑ q₁ : CyclicProd k N ⧸ H, ∑ q₂ : CyclicProd k N ⧸ H,
          ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂))) *
            ZMod.stdAddChar (genInnerProd N (rep q₁ - rep q₂) τ)) =
        ∑ q₁ : CyclicProd k N ⧸ H, ∑ q₂ : CyclicProd k N ⧸ H,
          (∑ z : CyclicProd m M_Y,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂)))) *
            ZMod.stdAddChar (genInnerProd N (rep q₁ - rep q₂) τ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hswap]
    have hdiag :
        (∑ q₁ : CyclicProd k N ⧸ H, ∑ q₂ : CyclicProd k N ⧸ H,
          (∑ z : CyclicProd m M_Y,
            ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂)))) *
            ZMod.stdAddChar (genInnerProd N (rep q₁ - rep q₂) τ)) =
        (Fintype.card (CyclicProd m M_Y) : ℂ) * (Fintype.card (CyclicProd k N ⧸ H) : ℂ) := by
      have hinner : ∀ q₁ : CyclicProd k N ⧸ H,
          (∑ q₂ : CyclicProd k N ⧸ H,
            (∑ z : CyclicProd m M_Y,
              ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂)))) *
              ZMod.stdAddChar (genInnerProd N (rep q₁ - rep q₂) τ)) =
          (Fintype.card (CyclicProd m M_Y) : ℂ) := fun q₁ ↦ by
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro q₂ _ hq₂
          rw [sum_stdAddChar_genInnerProd_univ]
          have hne : f (rep q₁) - f (rep q₂) ≠ 0 := by
            rw [sub_ne_zero]
            exact fun heq ↦ hq₂ (hinj heq).symm
          rw [ite_eq_right hne, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [Finset.sum_congr rfl fun q₁ _ ↦ hinner q₁, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]
    rw [hdiag]
    have hYne : (Fintype.card (CyclicProd m M_Y) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hGne : (Fintype.card (CyclicProd k N) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hHne : (Fintype.card H : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩).ne'
    have hlag :
        (Fintype.card (CyclicProd k N ⧸ H) : ℂ) * (Fintype.card H : ℂ) =
          (Fintype.card (CyclicProd k N) : ℂ) := by
      have hN := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      simp only [Nat.card_eq_fintype_card] at hN
      exact_mod_cast hN.symm
    have hquot :
        (Fintype.card (CyclicProd k N ⧸ H) : ℂ) =
          (Fintype.card (CyclicProd k N) : ℂ) / (Fintype.card H : ℂ) := by
      rw [eq_div_iff hHne]
      exact hlag
    rw [hquot]
    push_cast
    field_simp
  · simp

/-! ### Equations (31)–(32): Mixed-State Quantum Channel `Λ` and Exact Auxiliary Restoration -/

/-- **Quantum channel `Λ`** of the initialization-free AHSP algorithm
(Eq. `\eqref{ifqa:superoperator}` of `arXiv:2507.18088`):
`Λ(σ) = |Y|⁻¹ ∑_{z ∈ Y} Λ_z σ Λ_zᴴ`. -/
noncomputable def ifqaChannel {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y)
    (σ : Matrix (CyclicProd k N × CyclicProd m M_Y) (CyclicProd k N × CyclicProd m M_Y) ℂ) :
    Matrix (CyclicProd k N × CyclicProd m M_Y) (CyclicProd k N × CyclicProd m M_Y) ℂ :=
  ((Fintype.card (CyclicProd m M_Y) : ℂ)⁻¹) •
    ∑ z : CyclicProd m M_Y,
      (ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ

/-- When `f` hides `H` and is surjective onto `Y`, `|Y|⁻¹ = |H| / |G|`, matching the literal
prefactor in Eq. `\eqref{ifqa:superoperator}`. -/
theorem ifqaChannel_eq_ratio_sum {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (hsurj : Function.Surjective f)
    (σ : Matrix (CyclicProd k N × CyclicProd m M_Y) (CyclicProd k N × CyclicProd m M_Y) ℂ) :
    ifqaChannel f σ =
      ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)) •
        ∑ z : CyclicProd m M_Y,
          (ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ := by
  rw [ifqaChannel]
  congr 1
  have hmul : (Fintype.card H : ℂ) * (Fintype.card (CyclicProd m M_Y) : ℂ) =
      (Fintype.card (CyclicProd k N) : ℂ) := by
    exact_mod_cast hf.card_mul_card_eq hsurj
  have hYne : (Fintype.card (CyclicProd m M_Y) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hGne : (Fintype.card (CyclicProd k N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hGne, ← hmul, mul_comm (Fintype.card H : ℂ), ← mul_assoc,
    inv_mul_cancel₀ hYne, one_mul]

/-- The quantum channel `ifqaChannel f` is trace-preserving and preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_ifqaChannel {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y)
    {σ : Matrix (CyclicProd k N × CyclicProd m M_Y) (CyclicProd k N × CyclicProd m M_Y) ℂ}
    (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ifqaChannel f σ) := by
  have hYpos : (0 : ℝ) < Fintype.card (CyclicProd m M_Y) := Nat.cast_pos.mpr Fintype.card_pos
  have hYne : (Fintype.card (CyclicProd m M_Y) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hsum_psd :
        (∑ z : CyclicProd m M_Y,
          (ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ).PosSemidef :=
      Matrix.posSemidef_sum _ fun z _ ↦ (hσ.conj_unitary (ifqaUnitary f z).2).posSemidef
    have hinv_nn : (0 : ℝ) ≤ (Fintype.card (CyclicProd m M_Y) : ℝ)⁻¹ := by positivity
    have hsmul :
        ((Fintype.card (CyclicProd m M_Y) : ℂ)⁻¹) •
          (∑ z : CyclicProd m M_Y,
            (ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ) =
        ((Fintype.card (CyclicProd m M_Y) : ℝ)⁻¹) •
          (∑ z : CyclicProd m M_Y,
            (ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ) := by
      ext p q
      simp [Complex.real_smul]
    rw [ifqaChannel, hsmul]
    exact hsum_psd.smul hinv_nn
  · rw [ifqaChannel, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr : ∀ z : CyclicProd m M_Y,
        ((ifqaUnitary f z : Matrix _ _ ℂ) * σ * (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ).trace = 1 :=
      fun z ↦ (hσ.conj_unitary (ifqaUnitary f z).2).trace_eq_one
    rw [Finset.sum_congr rfl fun z _ ↦ htr z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hYne]

/-- The maximally mixed density matrix on `H⊥`:
`ρ_{H⊥} = (|H| / |G|) ∑_{t ∈ H⊥} |t⟩⟨t|`. -/
noncomputable def uniformOrthogonalDensity {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] :
    Matrix (CyclicProd k N) (CyclicProd k N) ℂ :=
  Matrix.diagonal fun t ↦
    if t ∈ orthogonalSubgroup N H then (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) else 0

/-- `uniformOrthogonalDensity N H` has trace `1`. -/
theorem trace_uniformOrthogonalDensity {k : ℕ} (N : Fin k → ℕ) [∀ j, NeZero (N j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)] :
    (uniformOrthogonalDensity N H).trace = 1 := by
  rw [uniformOrthogonalDensity, Matrix.trace_diagonal, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  have hcard : (Fintype.card H : ℂ) * (Fintype.card (orthogonalSubgroup N H) : ℂ) =
      (Fintype.card (CyclicProd k N) : ℂ) := by
    exact_mod_cast card_mul_card_orthogonalSubgroup N H
  have hGne : (Fintype.card (CyclicProd k N) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_assoc', mul_comm, hcard, div_self hGne]

/-- **Exact channel output decoupling and auxiliary restoration**:
for ANY matrix `ρ_B` on auxiliary register `B` (in particular, any density matrix),
`Λ(|0⟩⟨0|_A ⊗ ρ_B) = ρ_{H⊥} ⊗ ρ_B`! -/
theorem ifqaChannel_init_eq_uniform_kron {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (ρ_B : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) :
    ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) =
      uniformOrthogonalDensity N H ⊗ₖ ρ_B := by
  let rep : (CyclicProd k N ⧸ H) → CyclicProd k N := Quotient.out
  have hrep : ∀ q, (rep q : CyclicProd k N ⧸ H) = q := Quotient.out_eq
  have hinj : Function.Injective (fun q : CyclicProd k N ⧸ H ↦ f (rep q)) := fun q₁ q₂ hq ↦ by
    have := (hf.eq_iff (rep q₁) (rep q₂)).mp hq
    rwa [hrep q₁, hrep q₂] at this
  have hterm : ∀ z : CyclicProd m M_Y,
      (ifqaUnitary f z : Matrix _ _ ℂ) * (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) *
        (ifqaUnitary f z : Matrix _ _ ℂ)ᴴ =
      (ifqaMainMatrix f z * pureState (ket (0 : CyclicProd k N)) * (ifqaMainMatrix f z)ᴴ) ⊗ₖ
        ρ_B := fun z ↦ by
    rw [ifqaUnitary_eq_kronecker, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [ifqaChannel, Finset.sum_congr rfl fun z _ ↦ hterm z]
  ext ⟨t₁, b₁⟩ ⟨t₂, b₂⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, kroneckerMap_apply, smul_eq_mul,
    ← Finset.sum_mul, ← mul_assoc]
  congr 1
  -- Compute the `(t₁, t₂)` entry of `|Y|⁻¹ ∑_z U_A(z) |0⟩⟨0| U_A(z)ᴴ`.
  have hmat_entry : ∀ z : CyclicProd m M_Y,
      (ifqaMainMatrix f z * pureState (ket (0 : CyclicProd k N)) * (ifqaMainMatrix f z)ᴴ) t₁ t₂ =
        ifqaMainMatrix f z t₁ 0 * star (ifqaMainMatrix f z t₂ 0) := fun z ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : CyclicProd k N)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (0 : CyclicProd k N)]
      · simp [Matrix.conjTranspose_apply, pureState_apply, ket_apply]
      · intro x _ hx
        simp [pureState_apply, ket_apply, hx]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      have h0 : (ifqaMainMatrix f z * pureState (ket (0 : CyclicProd k N))) t₁ j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [pureState_apply, ket_apply, hj]
      rw [h0, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [Finset.sum_congr rfl fun z _ ↦ hmat_entry z]
  simp only [ifqaMainMatrix_apply_zero H hf rep hrep]
  rw [uniformOrthogonalDensity, Matrix.diagonal_apply]
  by_cases ht₁ : t₁ ∈ orthogonalSubgroup N H
  · by_cases ht₂ : t₂ ∈ orthogonalSubgroup N H
    · simp only [ite_eq_left ht₁, ite_eq_left ht₂]
      have hsum :
          (∑ z : CyclicProd m M_Y,
            ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) *
              ∑ q₁ : CyclicProd k N ⧸ H,
                ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁))) *
                  ZMod.stdAddChar (genInnerProd N (rep q₁) t₁)) *
            star ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) *
              ∑ q₂ : CyclicProd k N ⧸ H,
                ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₂))) *
                  ZMod.stdAddChar (genInnerProd N (rep q₂) t₂))) =
          ((Fintype.card H : ℂ) ^ 2 / (Fintype.card (CyclicProd k N) : ℂ) ^ 2) *
            ((Fintype.card (CyclicProd m M_Y) : ℂ) *
              ∑ q : CyclicProd k N ⧸ H, ZMod.stdAddChar (genInnerProd N (rep q) (t₁ - t₂))) := by
        have hstep1 : ∀ z : CyclicProd m M_Y,
            ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) *
              ∑ q₁ : CyclicProd k N ⧸ H,
                ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁))) *
                  ZMod.stdAddChar (genInnerProd N (rep q₁) t₁)) *
            star ((Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) *
              ∑ q₂ : CyclicProd k N ⧸ H,
                ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₂))) *
                  ZMod.stdAddChar (genInnerProd N (rep q₂) t₂)) =
            ((Fintype.card H : ℂ) ^ 2 / (Fintype.card (CyclicProd k N) : ℂ) ^ 2) *
              ∑ q₁ : CyclicProd k N ⧸ H, ∑ q₂ : CyclicProd k N ⧸ H,
                ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂))) *
                  (ZMod.stdAddChar (genInnerProd N (rep q₁) t₁) *
                    ZMod.stdAddChar (genInnerProd N (rep q₂) (-t₂))) := fun z ↦ by
          simp only [Complex.star_def, map_mul, map_div₀, map_natCast, map_sum,
            ← AddChar.map_neg_eq_conj, ← genInnerProd_neg_right]
          rw [mul_mul_mul_comm, Finset.sum_mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
            rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← genInnerProd_add_right,
              ← sub_eq_add_neg]
        rw [Finset.sum_congr rfl fun z _ ↦ hstep1 z, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        have hq : ∀ q₁ : CyclicProd k N ⧸ H,
            (∑ z : CyclicProd m M_Y, ∑ q₂ : CyclicProd k N ⧸ H,
              ZMod.stdAddChar (genInnerProd M_Y z (f (rep q₁) - f (rep q₂))) *
                (ZMod.stdAddChar (genInnerProd N (rep q₁) t₁) *
                  ZMod.stdAddChar (genInnerProd N (rep q₂) (-t₂)))) =
            (Fintype.card (CyclicProd m M_Y) : ℂ) *
              ZMod.stdAddChar (genInnerProd N (rep q₁) (t₁ - t₂)) := fun q₁ ↦ by
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single q₁]
          · rw [← Finset.sum_mul, sub_self, sum_stdAddChar_genInnerProd_univ, ite_eq_left rfl,
              ← AddChar.map_add_eq_mul, ← genInnerProd_add_right, ← sub_eq_add_neg]
          · intro q₂ _ hq₂
            rw [← Finset.sum_mul, sum_stdAddChar_genInnerProd_univ]
            have hne : f (rep q₁) - f (rep q₂) ≠ 0 := by
              rw [sub_ne_zero]
              exact fun heq ↦ hq₂ (hinj heq).symm
            rw [ite_eq_right hne, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun q₁ _ ↦ hq q₁, ← Finset.mul_sum]
      rw [hsum]
      -- Now evaluate `∑ q : G ⧸ H, ω_M^{rep q · (t₁ - t₂)}`:
      -- multiply by `|H|` to turn it into `∑ x : G, ω_M^{x · (t₁ - t₂)}`!
      have hGsum :
          (Fintype.card H : ℂ) *
            (∑ q : CyclicProd k N ⧸ H, ZMod.stdAddChar (genInnerProd N (rep q) (t₁ - t₂))) =
          if t₁ = t₂ then (Fintype.card (CyclicProd k N) : ℂ) else 0 := by
        have ht_diff : t₁ - t₂ ∈ orthogonalSubgroup N H := (orthogonalSubgroup N H).sub_mem ht₁ ht₂
        have hfull :
            (∑ x : CyclicProd k N, ZMod.stdAddChar (genInnerProd N x (t₁ - t₂))) =
            (Fintype.card H : ℂ) *
              (∑ q : CyclicProd k N ⧸ H, ZMod.stdAddChar (genInnerProd N (rep q) (t₁ - t₂))) := by
          rw [← Fintype.sum_equiv (cosetSplitEquiv H rep hrep)
            (fun p ↦ ZMod.stdAddChar (genInnerProd N (rep p.1) (t₁ - t₂)))
            (fun x ↦ ZMod.stdAddChar (genInnerProd N x (t₁ - t₂)))]
          · rw [Fintype.sum_prod_type]
            simp [Finset.sum_const, Finset.mul_sum]
          · intro ⟨q, h⟩
            have hh0 : genInnerProd N h.1 (t₁ - t₂) = 0 := by
              rw [genInnerProd_comm]
              exact (mem_orthogonalSubgroup_iff N H _).mp ht_diff h.1 h.2
            rw [cosetSplitEquiv_apply, genInnerProd_add_left, hh0, add_zero]
        rw [← hfull, sum_stdAddChar_genInnerProd_univ, if_congr sub_eq_zero rfl rfl]
      have hHne : (Fintype.card H : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨0, H.zero_mem⟩⟩).ne'
      have hYne : (Fintype.card (CyclicProd m M_Y) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hGne : (Fintype.card (CyclicProd k N) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases h12 : t₁ = t₂
      · subst h12
        rw [ite_eq_left rfl] at hGsum ⊢
        have hqval :
            (∑ q : CyclicProd k N ⧸ H, ZMod.stdAddChar (genInnerProd N (rep q) (t₁ - t₁))) =
              (Fintype.card (CyclicProd k N) : ℂ) / (Fintype.card H : ℂ) := by
          rw [eq_div_iff hHne, mul_comm]
          exact hGsum
        rw [hqval]
        field_simp
      · rw [ite_eq_right h12] at hGsum ⊢
        have hq0 :
            (∑ q : CyclicProd k N ⧸ H, ZMod.stdAddChar (genInnerProd N (rep q) (t₁ - t₂))) = 0 :=
          (mul_eq_zero.mp hGsum).resolve_left hHne
        simp [hq0]
    · have h12 : t₁ ≠ t₂ := fun h ↦ ht₂ (h ▸ ht₁)
      simp [ht₁, ht₂, h12]
  · by_cases h12 : t₁ = t₂
    · subst h12; simp [ht₁]
    · simp [ht₁, h12]

/-- **Exact restoration of any unknown mixed state `ρ_B`**: tracing out register `A` after running
the initialization-free AHSP channel `Λ` restores the auxiliary register `B` identically to
`ρ_B`. -/
theorem partialTraceLeft_ifqaChannel_init {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N))
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (ρ_B : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) :
    partialTraceLeft (ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)) = ρ_B := by
  classical
  rw [ifqaChannel_init_eq_uniform_kron H hf ρ_B, partialTraceLeft_kronecker,
    trace_uniformOrthogonalDensity, one_smul]

/-- **Equation `\eqref{ifqa:mixed_prob}`**: for ANY unknown density matrix `ρ_B` on register `B`,
measuring register `A` of `Λ(|0⟩⟨0|_A ⊗ ρ_B)` yields outcome `τ` with probability
`Tr[(|τ⟩⟨τ|_A ⊗ I_B) Λ(|0⟩⟨0|_A ⊗ ρ_B)] = |H| / |G|` when `τ ∈ H⊥` and `0` otherwise. -/
theorem ifqaChannel_mixed_prob {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    {ρ_B : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ} (hρ : IsDensityMatrix ρ_B)
    (τ : CyclicProd k N) :
    ((pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ)) *
      ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B)).trace =
      if τ ∈ orthogonalSubgroup N H then
        (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)
      else 0 := by
  rw [ifqaChannel_init_eq_uniform_kron H hf ρ_B, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, hρ.trace_eq_one, mul_one, Matrix.trace]
  have hdiag : ∀ x : CyclicProd k N,
      (pureState (ket τ) * uniformOrthogonalDensity N H) x x =
        if x = τ then
          if τ ∈ orthogonalSubgroup N H then
            (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)
          else 0
        else 0 := fun x ↦ by
    rw [Matrix.mul_apply, uniformOrthogonalDensity]
    simp only [Matrix.diagonal_apply, pureState_apply, ket_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hx : x = τ
    · subst hx; simp
    · simp [hx]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Post-measurement auxiliary state after observing any outcome `τ ∈ H⊥` on register `A` of
`Λ(|0⟩⟨0|_A ⊗ ρ_B)` is strictly proportional to `ρ_B` (normalizing to `ρ_B` identically!). -/
theorem partialTraceLeft_proj_ifqaChannel_init {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N)) [DecidablePred (· ∈ H)]
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (ρ_B : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) (τ : CyclicProd k N) :
    partialTraceLeft
      ((pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ)) *
        ifqaChannel f (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ρ_B) *
        (pureState (ket τ) ⊗ₖ (1 : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ))) =
      (if τ ∈ orthogonalSubgroup N H then
        (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N) else 0) • ρ_B := by
  rw [ifqaChannel_init_eq_uniform_kron H hf ρ_B, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, partialTraceLeft_kronecker]
  congr 1
  rw [Matrix.trace]
  have hdiag : ∀ x : CyclicProd k N,
      (pureState (ket τ) * uniformOrthogonalDensity N H * pureState (ket τ)) x x =
        if x = τ then
          if τ ∈ orthogonalSubgroup N H then
            (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)
          else 0
        else 0 := fun x ↦ by
    rw [Matrix.mul_apply]
    have hmul : ∀ u : CyclicProd k N,
        (pureState (ket τ) * uniformOrthogonalDensity N H) x u * pureState (ket τ) u x =
          if x = τ ∧ u = τ then
            if τ ∈ orthogonalSubgroup N H then
              (Fintype.card H : ℂ) / Fintype.card (CyclicProd k N)
            else 0
          else 0 := fun u ↦ by
      rw [Matrix.mul_apply, uniformOrthogonalDensity]
      simp only [Matrix.diagonal_apply, pureState_apply, ket_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hx : x = τ <;> by_cases hu : u = τ <;> simp [hx, hu]
    simp only [hmul]
    by_cases hx : x = τ
    · subst hx
      simp [Finset.sum_ite_eq']
    · simp [hx]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Multi-round auxiliary-register evolution: starting from an arbitrary unknown state `ρ_B` on
register `B` and iterating the channel `T` times (re-initializing only register `A` to `|0⟩⟨0|_A`
and tracing out `A` after each round) preserves `ρ_B` identically across all `T` rounds. -/
noncomputable def ifqaIterAuxState {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (f : CyclicProd k N → CyclicProd m M_Y) :
    ℕ → Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ →
      Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ
  | 0, ρ_B => ρ_B
  | T + 1, ρ_B =>
      partialTraceLeft (ifqaChannel f
        (pureState (ket (0 : CyclicProd k N)) ⊗ₖ ifqaIterAuxState f T ρ_B))

/-- After any number `T` of rounds reusing the same uninitialized auxiliary register `B`,
its state remains identically `ρ_B` (Abstract and Section 4 of `arXiv:2507.18088`). -/
theorem ifqaChannel_iter_restores_aux {k m : ℕ} {N : Fin k → ℕ} {M_Y : Fin m → ℕ}
    [∀ j, NeZero (N j)] [∀ j, NeZero (M_Y j)]
    (H : AddSubgroup (CyclicProd k N))
    {f : CyclicProd k N → CyclicProd m M_Y} (hf : HidesAddSubgroup H f)
    (T : ℕ) (ρ_B : Matrix (CyclicProd m M_Y) (CyclicProd m M_Y) ℂ) :
    ifqaIterAuxState f T ρ_B = ρ_B := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [ifqaIterAuxState, ih, partialTraceLeft_ifqaChannel_init H hf ρ_B]

end Papers.arxiv_2507_18088
