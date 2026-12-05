module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matěj Kuře, Adam Peichl, Jaroslav Bušek,
   Nejat Olgac, Tomáš Vyhlídal, "Non-collocated vibration absorption using delayed resonator for
   spectral and spacial tuning -- analysis and experimental validation", arXiv:2504.01812 (v1),
   https://arxiv.org/abs/2504.01812. Original paper copyright (c) 2024 by the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2504_01812.ChainModel
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Resonant-Target-Vibrating Block Decomposition and Pole-to-Zero Transfer

Formalizes the resonant-target-vibrating (R-T-V) substructure decomposition (`eq:expR`) and
Proposition 1 (`prop:poles_resonating_to_zeros_overall`) of `arXiv:2504.01812v1` for an arbitrary
`d`-mass chain with absorber index `p ≤ n` and target mass index `n`.

## Main declarations

- `rtvEquiv`: index equivalence `(Fin (n + 1) ⊕ Unit) ⊕ Fin (d - 1 - n) ≃ Fin (d + 1)`
  partitioning the state coordinates into resonant (`R`), target (`T`), and vibrating (`V`).
- `MassSpringDamperChain.openLoopResonant`, `MassSpringDamperChain.resonantCharMatrix`:
  open-loop dynamic stiffness `M_R s² + C_R s + K_R` and closed-loop resonant characteristic
  matrix `A_R(s; g, τ)`.
- `MassSpringDamperChain.charMatrix_reindex_eq_fromBlocks3`: exact `3 × 3` block decomposition of
  `R(s; g, τ)` when `absorberPos ≤ n`.
- `MassSpringDamperChain.borderedMatrix`, `MassSpringDamperChain.borderedDet`,
  `MassSpringDamperChain.borderedDet_eq_det_mul_targetTransferFun`,
  `MassSpringDamperChain.borderedDet_factorization`: Rosenbrock system determinant `z(s; g, τ)` and
  its unconditional polynomial factorization `z(s; g, τ) = det(A_R(s; g, τ)) * cofactor(s)`.
- `MassSpringDamperChain.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero`:
  Proposition 1 proving that every root of `det(A_R(s; g, τ)) = 0` on the invertible locus of
  `R(s; g, τ)` is a zero of the transfer function `P(s; g, τ)`.

## Source correspondence

Corresponds to `modal_main_Automatica.tex`:
- Section 3, Eq. `\eqref{eq:expR}` and Fig. 1: `rtvEquiv`, `resonantCharMatrix`,
  `charMatrix_reindex_eq_fromBlocks3`.
- Proposition 1 (`\label{prop:poles_resonating_to_zeros_overall}`, Eqs. `\eqref{eq:prop}`–
  `\eqref{eq:prop:z-schur-3}`): `borderedMatrix`, `borderedDet`,
  `borderedDet_eq_det_mul_targetTransferFun`, `borderedDet_factorization`,
  `targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero`.

In `arXiv:2504.01812v1`, `\eqref{eq:expR}` and Proposition 1 implicitly assume `p ≤ n` (shown in
Fig. 1) so that the `(1, 3)` and `(3, 1)` blocks of `R(s; g, τ)` vanish (and in the collocated
case `p = n`, the `(2, 1)` block contains the feedback term `+g e^{-sτ}` in column `0`), and the
proof of Proposition 1 assumes invertibility of `A_R(s; g, τ)` when expanding
`\eqref{eq:prop:z-schur-2}`–`\eqref{eq:prop:z-schur-3}`. Here `absorberPos ≤ n` is stated
explicitly, and the determinant factorization of `borderedDet` is proved unconditionally for all
`s : ℂ` (including singular `A_R(s; g, τ)`) via polynomial identity, requiring only
`(ch.charMatrix s g τ).det ≠ 0` for `targetTransferFun`.
-/

@[expose] public section

namespace Papers.arxiv_2504_01812

open Complex Matrix
open scoped BigOperators

/-! ### 1. Resonant-Target-Vibrating Index Partition -/

/-- Embedding of a resonant substructure index `i : Fin (n + 1)` (`0` for `x_a`, `1..n` for
`x_1..x_n`) into the full state index `Fin (d + 1)`. -/
def resonantIndex {d : ℕ} (n : Fin d) (i : Fin (n.val + 1)) : Fin (d + 1) :=
  ⟨i.val, by omega⟩

theorem resonantIndex_def {d : ℕ} (n : Fin d) (i : Fin (n.val + 1)) :
    resonantIndex n i = ⟨i.val, by omega⟩ := rfl

@[simp, grind =]
lemma resonantIndex_val {d : ℕ} (n : Fin d) (i : Fin (n.val + 1)) :
    (resonantIndex n i : ℕ) = i.val := rfl

/-- Embedding of a vibrating substructure index `k : Fin (d - 1 - n)` (`x_{n+2}..x_d`) into the
full state index `Fin (d + 1)`. -/
def vibratingIndex {d : ℕ} (n : Fin d) (k : Fin (d - 1 - n.val)) : Fin (d + 1) :=
  ⟨n.val + 2 + k.val, by omega⟩

theorem vibratingIndex_def {d : ℕ} (n : Fin d) (k : Fin (d - 1 - n.val)) :
    vibratingIndex n k = ⟨n.val + 2 + k.val, by omega⟩ := rfl

@[simp, grind =]
lemma vibratingIndex_val {d : ℕ} (n : Fin d) (k : Fin (d - 1 - n.val)) :
    (vibratingIndex n k : ℕ) = n.val + 2 + k.val := rfl

/-- Partition equivalence `(Fin (n + 1) ⊕ Unit) ⊕ Fin (d - 1 - n) ≃ Fin (d + 1)` splitting the
system coordinates into resonant (`R`), target (`T`, at `n.succ`), and vibrating (`V`) blocks. -/
def rtvEquiv (d : ℕ) (n : Fin d) :
    (Fin (n.val + 1) ⊕ Unit) ⊕ Fin (d - 1 - n.val) ≃ Fin (d + 1) where
  toFun
    | Sum.inl (Sum.inl i) => resonantIndex n i
    | Sum.inl (Sum.inr _) => n.succ
    | Sum.inr k => vibratingIndex n k
  invFun r :=
    if h1 : r.val < n.val + 1 then
      Sum.inl (Sum.inl ⟨r.val, h1⟩)
    else if h2 : r.val = n.val + 1 then
      Sum.inl (Sum.inr ())
    else
      Sum.inr ⟨r.val - (n.val + 2), by omega⟩
  left_inv x := by
    rcases x with (i | ⟨⟩) | k
    · simp [resonantIndex, i.isLt]
    · simp
    · have h1 : ¬ (n.val + 2 + k.val < n.val + 1) := by omega
      have h2 : ¬ (n.val + 2 + k.val = n.val + 1) := by omega
      simp [vibratingIndex, h1, h2]
  right_inv r := by
    by_cases h1 : r.val < n.val + 1
    · ext; simp [h1, resonantIndex]
    · by_cases h2 : r.val = n.val + 1
      · ext; simp [h2]
      · ext; simp [h1, h2, vibratingIndex]; omega

@[simp, grind =]
lemma rtvEquiv_inl_inl {d : ℕ} (n : Fin d) (i : Fin (n.val + 1)) :
    rtvEquiv d n (Sum.inl (Sum.inl i)) = resonantIndex n i := rfl

@[simp, grind =]
lemma rtvEquiv_inl_inr {d : ℕ} (n : Fin d) (u : Unit) :
    rtvEquiv d n (Sum.inl (Sum.inr u)) = n.succ := rfl

@[simp, grind =]
lemma rtvEquiv_inr {d : ℕ} (n : Fin d) (k : Fin (d - 1 - n.val)) :
    rtvEquiv d n (Sum.inr k) = vibratingIndex n k := rfl

/-! ### 2. Resonant Substructure Matrices and R-T-V Blocks -/

/-- Resonant substructure mass submatrix `M_R` (first `n + 1` rows and columns of `M`). -/
def MassSpringDamperChain.resonantMassMatrix {d : ℕ} (ch : MassSpringDamperChain d) (n : Fin d) :
    Matrix (Fin (n.val + 1)) (Fin (n.val + 1)) ℝ :=
  ch.massMatrix.submatrix (resonantIndex n) (resonantIndex n)

theorem MassSpringDamperChain.resonantMassMatrix_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) :
    ch.resonantMassMatrix n = ch.massMatrix.submatrix (resonantIndex n) (resonantIndex n) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.resonantMassMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (i j : Fin (n.val + 1)) :
    ch.resonantMassMatrix n i j = ch.massMatrix (resonantIndex n i) (resonantIndex n j) := rfl

/-- Resonant substructure damping submatrix `C_R`. -/
def MassSpringDamperChain.resonantDampingMatrix {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) : Matrix (Fin (n.val + 1)) (Fin (n.val + 1)) ℝ :=
  ch.dampingMatrix.submatrix (resonantIndex n) (resonantIndex n)

theorem MassSpringDamperChain.resonantDampingMatrix_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) :
    ch.resonantDampingMatrix n =
      ch.dampingMatrix.submatrix (resonantIndex n) (resonantIndex n) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.resonantDampingMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (i j : Fin (n.val + 1)) :
    ch.resonantDampingMatrix n i j =
      ch.dampingMatrix (resonantIndex n i) (resonantIndex n j) := rfl

/-- Resonant substructure stiffness submatrix `K_R`. -/
def MassSpringDamperChain.resonantStiffnessMatrix {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) : Matrix (Fin (n.val + 1)) (Fin (n.val + 1)) ℝ :=
  ch.stiffnessMatrix.submatrix (resonantIndex n) (resonantIndex n)

theorem MassSpringDamperChain.resonantStiffnessMatrix_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) :
    ch.resonantStiffnessMatrix n =
      ch.stiffnessMatrix.submatrix (resonantIndex n) (resonantIndex n) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.resonantStiffnessMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (i j : Fin (n.val + 1)) :
    ch.resonantStiffnessMatrix n i j =
      ch.stiffnessMatrix (resonantIndex n i) (resonantIndex n j) := rfl

/-- Resonant-block absorber coordinate vector `e_a = [1, 0, ..., 0]ᵀ`. -/
def resonantAbsorberVec {d : ℕ} (n : Fin d) : Fin (n.val + 1) → ℝ :=
  Pi.single 0 1

theorem resonantAbsorberVec_def {d : ℕ} (n : Fin d) :
    resonantAbsorberVec n = Pi.single 0 1 := rfl

@[simp, grind =]
lemma resonantAbsorberVec_apply {d : ℕ} (n : Fin d) (i : Fin (n.val + 1)) :
    resonantAbsorberVec n i = if i = 0 then 1 else 0 := by
  simp [resonantAbsorberVec, Pi.single_apply]

/-- Resonant-block actuator input vector `b_u` (restriction of `B_u = E_a - E_p` to `R`). -/
def MassSpringDamperChain.resonantControlVec {d : ℕ} (ch : MassSpringDamperChain d) (n : Fin d) :
    Fin (n.val + 1) → ℝ :=
  fun i ↦ ch.controlVec (resonantIndex n i)

theorem MassSpringDamperChain.resonantControlVec_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) :
    ch.resonantControlVec n = fun i ↦ ch.controlVec (resonantIndex n i) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.resonantControlVec_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (i : Fin (n.val + 1)) :
    ch.resonantControlVec n i = ch.controlVec (resonantIndex n i) := rfl

/-- Open-loop dynamic stiffness matrix `D_R(s) = M_R s² + C_R s + K_R` of the resonant
substructure. -/
noncomputable def MassSpringDamperChain.openLoopResonant {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) : Matrix (Fin (n.val + 1)) (Fin (n.val + 1)) ℂ :=
  s ^ 2 • (ch.resonantMassMatrix n).map Complex.ofReal +
    s • (ch.resonantDampingMatrix n).map Complex.ofReal +
    (ch.resonantStiffnessMatrix n).map Complex.ofReal

theorem MassSpringDamperChain.openLoopResonant_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) :
    ch.openLoopResonant n s =
      s ^ 2 • (ch.resonantMassMatrix n).map Complex.ofReal +
        s • (ch.resonantDampingMatrix n).map Complex.ofReal +
        (ch.resonantStiffnessMatrix n).map Complex.ofReal := rfl

@[simp, grind =]
lemma MassSpringDamperChain.openLoopResonant_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) (i j : Fin (n.val + 1)) :
    ch.openLoopResonant n s i j =
      s ^ 2 * (ch.resonantMassMatrix n i j : ℂ) +
        s * (ch.resonantDampingMatrix n i j : ℂ) +
        (ch.resonantStiffnessMatrix n i j : ℂ) := by
  simp [MassSpringDamperChain.openLoopResonant]

/-- Closed-loop characteristic matrix `A_R(s; g, τ) = M_R s² + C_R s + K_R - g b_u e_aᵀ e^{-sτ}`
of the resonant substructure. -/
noncomputable def MassSpringDamperChain.resonantCharMatrix {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) (g τ : ℝ) : Matrix (Fin (n.val + 1)) (Fin (n.val + 1)) ℂ :=
  ch.openLoopResonant n s -
    ((g : ℂ) * Complex.exp (-s * (τ : ℂ))) •
      vecMulVec (Complex.ofReal ∘ ch.resonantControlVec n)
        (Complex.ofReal ∘ resonantAbsorberVec n)

theorem MassSpringDamperChain.resonantCharMatrix_def {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) (g τ : ℝ) :
    ch.resonantCharMatrix n s g τ =
      ch.openLoopResonant n s -
        ((g : ℂ) * Complex.exp (-s * (τ : ℂ))) •
          vecMulVec (Complex.ofReal ∘ ch.resonantControlVec n)
            (Complex.ofReal ∘ resonantAbsorberVec n) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.resonantCharMatrix_apply {d : ℕ} (ch : MassSpringDamperChain d)
    (n : Fin d) (s : ℂ) (g τ : ℝ) (i j : Fin (n.val + 1)) :
    ch.resonantCharMatrix n s g τ i j =
      ch.openLoopResonant n s i j -
        (g : ℂ) * Complex.exp (-s * (τ : ℂ)) *
          (ch.resonantControlVec n i : ℂ) * (resonantAbsorberVec n j : ℂ) := by
  simp [MassSpringDamperChain.resonantCharMatrix, vecMulVec_apply, mul_assoc]

/-- Off-diagonal `(R, T)` coupling vector `a_R(s)` between the resonant block `R` and the target
`T`. -/
noncomputable def MassSpringDamperChain.targetResonantCoupling {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) : Fin (n.val + 1) → ℂ :=
  fun i ↦ ch.charMatrix s 0 0 (resonantIndex n i) n.succ

theorem MassSpringDamperChain.targetResonantCoupling_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) :
    ch.targetResonantCoupling n s = fun i ↦ ch.charMatrix s 0 0 (resonantIndex n i) n.succ := rfl

@[simp, grind =]
lemma MassSpringDamperChain.targetResonantCoupling_apply {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (i : Fin (n.val + 1)) :
    ch.targetResonantCoupling n s i = ch.charMatrix s 0 0 (resonantIndex n i) n.succ := rfl

/-- Off-diagonal `(T, R)` coupling row of `R(s; g, τ)` (which equals `targetResonantCoupling`
whenever `absorberPos < n`, and includes `+g e^{-sτ}` at `j = 0` when `absorberPos = n`). -/
noncomputable def MassSpringDamperChain.targetResonantRow {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) : Fin (n.val + 1) → ℂ :=
  fun j ↦ ch.charMatrix s g τ n.succ (resonantIndex n j)

theorem MassSpringDamperChain.targetResonantRow_def {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    ch.targetResonantRow n s g τ = fun j ↦ ch.charMatrix s g τ n.succ (resonantIndex n j) := rfl

@[simp, grind =]
lemma MassSpringDamperChain.targetResonantRow_apply {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) (j : Fin (n.val + 1)) :
    ch.targetResonantRow n s g τ j = ch.charMatrix s g τ n.succ (resonantIndex n j) := rfl

/-- Scalar target diagonal entry `a_T(s)` of `R(s; g, τ)`. -/
noncomputable def MassSpringDamperChain.targetDiagEntry {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) : ℂ :=
  ch.charMatrix s 0 0 n.succ n.succ

/-- Off-diagonal coupling vector `a_V(s)` between the vibrating block `V` and the target `T`. -/
noncomputable def MassSpringDamperChain.targetVibratingCoupling {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) : Fin (d - 1 - n.val) → ℂ :=
  fun k ↦ ch.charMatrix s 0 0 (vibratingIndex n k) n.succ

/-- Vibrating substructure characteristic matrix `A_V(s)`. -/
noncomputable def MassSpringDamperChain.vibratingCharMatrix {d : ℕ}
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) :
    Matrix (Fin (d - 1 - n.val)) (Fin (d - 1 - n.val)) ℂ :=
  (ch.charMatrix s 0 0).submatrix (vibratingIndex n) (vibratingIndex n)

private lemma coupling_zero_of_lt_of_gt {d : ℕ} (wAbs : ℝ) (w : Fin (d + 1) → ℝ)
    {p n : Fin d} (hp : p ≤ n) {i : Fin (n.val + 1)} {k : Fin (d - 1 - n.val)} :
    chainCouplingMatrix wAbs w p (resonantIndex n i) (vibratingIndex n k) = 0 := by
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · have hsucc : vibratingIndex n k = (⟨n.val + 1 + k.val, by omega⟩ : Fin d).succ := by
      ext; simp [vibratingIndex]; omega
    have h0 : resonantIndex n 0 = 0 := by ext; rfl
    rw [h0, hsucc, chainCouplingMatrix_zero_succ]
    refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
    have hval := congrArg Fin.val h
    have hpv : p.val ≤ n.val := hp
    simp at hval; omega
  · have h1 : resonantIndex n i'.succ = (⟨i'.val, by omega⟩ : Fin d).succ := by
      ext; simp [resonantIndex]
    have h2 : vibratingIndex n k = (⟨n.val + 1 + k.val, by omega⟩ : Fin d).succ := by
      ext; simp [vibratingIndex]; omega
    rw [h1, h2, chainCouplingMatrix_succ_succ]
    have hne : (⟨i'.val, by omega⟩ : Fin d) ≠ ⟨n.val + 1 + k.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne1 : ¬ ((⟨i'.val, by omega⟩ : Fin d).val + 1 =
        (⟨n.val + 1 + k.val, by omega⟩ : Fin d).val) := by simp; omega
    have hne2 : ¬ ((⟨n.val + 1 + k.val, by omega⟩ : Fin d).val + 1 =
        (⟨i'.val, by omega⟩ : Fin d).val) := by simp; omega
    simp [hne, hne1, hne2]

private lemma charMatrix_eq_zero_of_lt_of_gt {d : ℕ} (ch : MassSpringDamperChain d)
    {n : Fin d} (hp : ch.absorberPos ≤ n) (s : ℂ) (g τ : ℝ)
    {i : Fin (n.val + 1)} {k : Fin (d - 1 - n.val)} :
    ch.charMatrix s g τ (resonantIndex n i) (vibratingIndex n k) = 0 := by
  have hne : resonantIndex n i ≠ vibratingIndex n k := by
    intro h; have := congrArg Fin.val h; simp [resonantIndex, vibratingIndex] at this; omega
  have hv0 : vibratingIndex n k ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [vibratingIndex] at this
  simp [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply, hne, hv0,
    MassSpringDamperChain.dampingMatrix_def, MassSpringDamperChain.stiffnessMatrix_def,
    coupling_zero_of_lt_of_gt _ _ hp]

private lemma charMatrix_symm_offDiag {d : ℕ} (ch : MassSpringDamperChain d)
    (s : ℂ) (g τ : ℝ) {r c : Fin (d + 1)} (hc : c ≠ 0) (hr : r ≠ 0) :
    ch.charMatrix s g τ r c = ch.charMatrix s 0 0 c r := by
  have hC : ch.dampingMatrix r c = ch.dampingMatrix c r := by
    have ht := congrFun (congrFun ch.dampingMatrix_transpose c) r
    simpa [transpose_apply] using ht
  have hK : ch.stiffnessMatrix r c = ch.stiffnessMatrix c r := by
    have ht := congrFun (congrFun ch.stiffnessMatrix_transpose c) r
    simpa [transpose_apply] using ht
  by_cases hrc : r = c
  · subst hrc
    simp [MassSpringDamperChain.charMatrix_apply, hr]
  · simp [MassSpringDamperChain.charMatrix_apply, MassSpringDamperChain.massMatrix_apply,
      hrc, Ne.symm hrc, hc, hr, hC, hK]

/-- In the non-collocated regime `absorberPos < n`, the `(2, 1)` block `targetResonantRow` equals
`targetResonantCoupling`. -/
theorem MassSpringDamperChain.targetResonantRow_eq_of_lt {d : ℕ}
    (ch : MassSpringDamperChain d) {n : Fin d} (hp : ch.absorberPos < n) (s : ℂ) (g τ : ℝ) :
    ch.targetResonantRow n s g τ = ch.targetResonantCoupling n s := by
  ext j
  simp only [targetResonantRow, targetResonantCoupling]
  have hns : n.succ ≠ 0 := Fin.succ_ne_zero n
  by_cases hj : j = 0
  · subst hj
    have h0 : resonantIndex n 0 = 0 := by ext; rfl
    rw [h0]
    have hne_ap : n ≠ ch.absorberPos := ne_of_gt hp
    have hC : ch.dampingMatrix n.succ 0 = ch.dampingMatrix 0 n.succ := by
      have ht := congrFun (congrFun ch.dampingMatrix_transpose 0) n.succ
      simpa [transpose_apply] using ht
    have hK : ch.stiffnessMatrix n.succ 0 = ch.stiffnessMatrix 0 n.succ := by
      have ht := congrFun (congrFun ch.stiffnessMatrix_transpose 0) n.succ
      simpa [transpose_apply] using ht
    simp [charMatrix_apply, absorberVec_apply, controlVec_apply, hns, hne_ap, massMatrix_apply,
      eq_comm, hC, hK]
  · have hrj : resonantIndex n j ≠ 0 := by
      intro h; apply hj; exact Fin.ext (by simpa using congrArg Fin.val h)
    exact charMatrix_symm_offDiag ch s g τ hrj hns

/-- R-T-V `3 × 3` block decomposition (`\eqref{eq:expR}`) of `R(s; g, τ)` when `absorberPos ≤ n`. -/
theorem MassSpringDamperChain.charMatrix_reindex_eq_fromBlocks3 {d : ℕ}
    (ch : MassSpringDamperChain d) {n : Fin d} (hp : ch.absorberPos ≤ n) (s : ℂ) (g τ : ℝ) :
    (ch.charMatrix s g τ).reindex (rtvEquiv d n).symm (rtvEquiv d n).symm =
      Matrix.fromBlocks3
        (ch.resonantCharMatrix n s g τ)
        (replicateCol Unit (ch.targetResonantCoupling n s))
        0
        (replicateRow Unit (ch.targetResonantRow n s g τ))
        (of fun _ _ ↦ ch.targetDiagEntry n s)
        (replicateRow Unit (ch.targetVibratingCoupling n s))
        0
        (replicateCol Unit (ch.targetVibratingCoupling n s))
        (ch.vibratingCharMatrix n s) := by
  ext a b
  dsimp only [reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases a with (i | ⟨⟩) | k <;> rcases b with (j | ⟨⟩) | l
  · simp only [rtvEquiv_inl_inl, fromBlocks3_apply₁₁, resonantCharMatrix_apply,
      openLoopResonant_apply, charMatrix_apply, resonantMassMatrix_apply,
      resonantDampingMatrix_apply, resonantStiffnessMatrix_apply, resonantControlVec_apply,
      resonantAbsorberVec_apply, absorberVec_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, resonantIndex]
  · simp only [rtvEquiv_inl_inl, rtvEquiv_inl_inr, fromBlocks3_apply₁₂, replicateCol_apply,
      targetResonantCoupling, charMatrix_apply, absorberVec_apply, Fin.succ_ne_zero, ↓reduceIte,
      Complex.ofReal_zero, mul_zero, sub_zero]
  · simp only [rtvEquiv_inl_inl, rtvEquiv_inr, fromBlocks3_apply₁₃]
    exact charMatrix_eq_zero_of_lt_of_gt ch hp s g τ
  · simp [rtvEquiv_inl_inr, rtvEquiv_inl_inl, fromBlocks3_apply₂₁, targetResonantRow]
  · simp only [rtvEquiv_inl_inr, fromBlocks3_apply₂₂, of_apply, targetDiagEntry, charMatrix_apply,
      absorberVec_apply, Fin.succ_ne_zero, ↓reduceIte, Complex.ofReal_zero, mul_zero, sub_zero]
  · simp only [rtvEquiv_inl_inr, rtvEquiv_inr, fromBlocks3_apply₂₃, replicateRow_apply,
      targetVibratingCoupling]
    have hns : n.succ ≠ 0 := Fin.succ_ne_zero n
    have hvl : vibratingIndex n l ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [vibratingIndex] at this
    exact charMatrix_symm_offDiag ch s g τ hvl hns
  · simp only [rtvEquiv_inr, rtvEquiv_inl_inl, fromBlocks3_apply₃₁]
    have hvk : vibratingIndex n k ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [vibratingIndex] at this
    by_cases hj : j = 0
    · subst hj
      have h0 : resonantIndex n 0 = 0 := by ext; rfl
      have hctrl : ch.controlVec (vibratingIndex n k) = 0 := by
        rw [controlVec_apply]
        have hne : vibratingIndex n k ≠ ch.absorberPos.succ := by
          intro h; have := congrArg Fin.val h; have hpv : ch.absorberPos.val ≤ n.val := hp
          simp [vibratingIndex] at this; omega
        simp [hvk, hne]
      have hC : ch.dampingMatrix (vibratingIndex n k) 0 =
          ch.dampingMatrix 0 (vibratingIndex n k) := by
        have ht := congrFun (congrFun ch.dampingMatrix_transpose 0) (vibratingIndex n k)
        simpa [transpose_apply] using ht
      have hK : ch.stiffnessMatrix (vibratingIndex n k) 0 =
          ch.stiffnessMatrix 0 (vibratingIndex n k) := by
        have ht := congrFun (congrFun ch.stiffnessMatrix_transpose 0) (vibratingIndex n k)
        simpa [transpose_apply] using ht
      have hz := charMatrix_eq_zero_of_lt_of_gt ch hp s 0 0 (i := 0) (k := k)
      rw [h0] at hz ⊢
      simp only [charMatrix_apply, hctrl, hC, hK, massMatrix_apply, hvk, hvk.symm, ↓reduceIte,
        Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_add] at hz ⊢
      exact hz
    · have hrj : resonantIndex n j ≠ 0 := by
        intro h; apply hj; exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [charMatrix_symm_offDiag ch s g τ hrj hvk]
      exact charMatrix_eq_zero_of_lt_of_gt ch hp s 0 0
  · simp only [rtvEquiv_inr, rtvEquiv_inl_inr, fromBlocks3_apply₃₂, replicateCol_apply,
      targetVibratingCoupling, charMatrix_apply, absorberVec_apply, Fin.succ_ne_zero, ↓reduceIte,
      Complex.ofReal_zero, mul_zero, sub_zero]
  · simp only [rtvEquiv_inr, fromBlocks3_apply₃₃, vibratingCharMatrix, submatrix_apply,
      charMatrix_apply, absorberVec_apply]
    have hvl : vibratingIndex n l ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [vibratingIndex] at this
    simp [hvl]

/-! ### 3. Rosenbrock System Matrix and Proposition 1 -/

/-- Rosenbrock bordered system matrix (`\eqref{eq:prop:z}`) whose determinant `z(s; g, τ)` captures
the transmission zeros from `B_f` to `E_T`. -/
noncomputable def MassSpringDamperChain.borderedMatrix {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    Matrix (Fin (d + 1) ⊕ Unit) (Fin (d + 1) ⊕ Unit) ℂ :=
  Matrix.fromBlocks
    (ch.charMatrix s g τ)
    (-replicateCol Unit (Complex.ofReal ∘ excitationVec d))
    (replicateRow Unit (Complex.ofReal ∘ massVec n))
    0

theorem MassSpringDamperChain.borderedMatrix_def {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    ch.borderedMatrix n s g τ =
      Matrix.fromBlocks
        (ch.charMatrix s g τ)
        (-replicateCol Unit (Complex.ofReal ∘ excitationVec d))
        (replicateRow Unit (Complex.ofReal ∘ massVec n))
        0 := rfl

/-- Rosenbrock zero-polynomial `z(s; g, τ) = det(borderedMatrix n s g τ)` (`\eqref{eq:prop:z}`). -/
noncomputable def MassSpringDamperChain.borderedDet {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) : ℂ :=
  (ch.borderedMatrix n s g τ).det

theorem MassSpringDamperChain.borderedDet_def {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ) :
    ch.borderedDet n s g τ = (ch.borderedMatrix n s g τ).det := rfl

/-- Schur complement relation `\eqref{eq:prop:z-schur-1}`: on the invertible locus
`det(R(s; g, τ)) ≠ 0`, `z(s; g, τ) = det(R(s; g, τ)) * P(s; g, τ)`. -/
theorem MassSpringDamperChain.borderedDet_eq_det_mul_targetTransferFun {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) (g τ : ℝ)
    (hdet : (ch.charMatrix s g τ).det ≠ 0) :
    ch.borderedDet n s g τ = (ch.charMatrix s g τ).det * ch.targetTransferFun n s g τ := by
  have hunit : IsUnit (ch.charMatrix s g τ).det := isUnit_iff_ne_zero.mpr hdet
  have _ : Invertible (ch.charMatrix s g τ).det := hunit.invertible
  let _ : Invertible (ch.charMatrix s g τ) := Matrix.invertibleOfDetInvertible (ch.charMatrix s g τ)
  rw [borderedDet_def, borderedMatrix_def, Matrix.det_fromBlocks₁₁]
  congr 1
  have hinv : ⅟(ch.charMatrix s g τ) = (ch.charMatrix s g τ)⁻¹ := invOf_eq_nonsing_inv _
  rw [hinv, Matrix.det_unique]
  simp only [zero_sub, Matrix.neg_apply, mul_neg, targetTransferFun_def,
    Matrix.mul_apply, replicateRow_apply, replicateCol_apply, Function.comp_apply,
    Finset.sum_neg_distrib, neg_neg, dotProduct, mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Cofactor determinant of the `(T, V)` bordered submatrix (`\eqref{eq:prop:z-schur-3}`),
which is completely independent of `A_R(s; g, τ)`, `g`, and `τ`. -/
noncomputable def MassSpringDamperChain.vibratingCofactorDet {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (s : ℂ) : ℂ :=
  (Matrix.fromBlocks
    (Matrix.fromBlocks
      (0 : Matrix Unit Unit ℂ)
      (replicateRow Unit (ch.targetVibratingCoupling n s))
      (replicateCol Unit (ch.targetVibratingCoupling n s))
      (ch.vibratingCharMatrix n s))
    (-replicateCol Unit (Sum.elim (fun _ : Unit ↦ (excitationVec d n.succ : ℂ))
      (fun k : Fin (d - 1 - n.val) ↦ (excitationVec d (vibratingIndex n k) : ℂ))))
    (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : Fin (d - 1 - n.val) → ℂ)))
    (0 : Matrix Unit Unit ℂ)).det

private lemma det_border_block_indep {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] [DecidableEq l]
    (B₁₂ : Matrix m Unit ℂ) (B₂₁ : Matrix Unit m ℂ) (D : Matrix (Unit ⊕ l) (Unit ⊕ l) ℂ)
    (b_t : Unit → ℂ) (b_f : l → ℂ) :
    ∀ A : Matrix m m ℂ,
      (Matrix.fromBlocks
        (Matrix.fromBlocks A (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
          (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) D)
        (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f)))
        (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ))))
        (0 : Matrix Unit Unit ℂ)).det =
      A.det * (Matrix.fromBlocks
        (Matrix.of fun r c ↦ if r = Sum.inl () ∧ c = Sum.inl () then 0 else D r c)
        (-replicateCol Unit (Sum.elim b_t b_f))
        (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
        (0 : Matrix Unit Unit ℂ)).det := by
  have h_unit : ∀ (A : Matrix m m ℂ), IsUnit A.det →
      (Matrix.fromBlocks
        (Matrix.fromBlocks A (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
          (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) D)
        (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f)))
        (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ))))
        (0 : Matrix Unit Unit ℂ)).det =
      A.det * (Matrix.fromBlocks
        (Matrix.of fun r c ↦ if r = Sum.inl () ∧ c = Sum.inl () then 0 else D r c)
        (-replicateCol Unit (Sum.elim b_t b_f))
        (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
        (0 : Matrix Unit Unit ℂ)).det := by
    intro A hA
    have _ : Invertible A.det := hA.invertible
    let _ : Invertible A := Matrix.invertibleOfDetInvertible A
    let e : ((m ⊕ (Unit ⊕ l)) ⊕ Unit) ≃ m ⊕ ((Unit ⊕ l) ⊕ Unit) :=
      Equiv.sumAssoc m (Unit ⊕ l) Unit
    have hreindex :
        Matrix.fromBlocks
          (Matrix.fromBlocks A (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
            (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) D)
          (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f)))
          (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ))))
          (0 : Matrix Unit Unit ℂ) =
        (Matrix.fromBlocks
          A
          (Matrix.fromCols (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ)) (0 : Matrix m Unit ℂ))
          (Matrix.fromRows (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) (0 : Matrix Unit m ℂ))
          (Matrix.fromBlocks
            D
            (-replicateCol Unit (Sum.elim b_t b_f))
            (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
            (0 : Matrix Unit Unit ℂ))).reindex e.symm e.symm := by
      ext r c
      rcases r with (i | (u | k)) | v <;> rcases c with (j | (u' | k')) | v' <;>
        simp [e, Matrix.fromBlocks, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    rw [hreindex, Matrix.det_reindex_self, Matrix.det_fromBlocks₁₁]
    congr 1
    let M0 := Matrix.fromBlocks
      (Matrix.of fun r c ↦ if r = Sum.inl () ∧ c = Sum.inl () then 0 else D r c)
      (-replicateCol Unit (Sum.elim b_t b_f))
      (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
      (0 : Matrix Unit Unit ℂ)
    let r0 : (Unit ⊕ l) ⊕ Unit → ℂ := fun c ↦
      (Matrix.fromBlocks
        D
        (-replicateCol Unit (Sum.elim b_t b_f))
        (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
        (0 : Matrix Unit Unit ℂ) -
      Matrix.fromRows (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) (0 : Matrix Unit m ℂ) * ⅟A *
        Matrix.fromCols (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
          (0 : Matrix m Unit ℂ)) (Sum.inl (Sum.inl ())) c
    have hschur :
        Matrix.fromBlocks
          D
          (-replicateCol Unit (Sum.elim b_t b_f))
          (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
          (0 : Matrix Unit Unit ℂ) -
        Matrix.fromRows (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) (0 : Matrix Unit m ℂ) * ⅟A *
          Matrix.fromCols (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ)) (0 : Matrix m Unit ℂ) =
        M0.updateRow (Sum.inl (Sum.inl ())) r0 := by
      ext r c
      rcases r with (u | k) | v <;> rcases c with (u' | k') | v' <;>
        simp [M0, r0, Matrix.fromBlocks, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.fromRows_apply_inl, Matrix.mul_apply, Matrix.updateRow_apply]
    rw [hschur]
    have hdiff : ∀ c : (Unit ⊕ l) ⊕ Unit,
        r0 c - M0 (Sum.inl (Sum.inl ())) c =
          r0 (Sum.inl (Sum.inl ())) * M0 (Sum.inr ()) c := by
      intro c
      rcases c with (u' | k') | v' <;>
        simp [M0, r0, Matrix.fromBlocks, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.fromRows_apply_inl, Matrix.mul_apply]
    have hrow : M0.updateRow (Sum.inl (Sum.inl ())) r0 =
        M0.updateRow (Sum.inl (Sum.inl ()))
          (M0 (Sum.inl (Sum.inl ())) + r0 (Sum.inl (Sum.inl ())) • M0 (Sum.inr ())) := by
      ext r c
      by_cases hr : r = Sum.inl (Sum.inl ())
      · subst hr
        simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hdiff c
        linear_combination this
      · simp [Matrix.updateRow_ne hr]
    rw [hrow, Matrix.det_updateRow_add_smul_self M0 (Sum.inl_ne_inr)]
  intro A
  let c0 := (Matrix.fromBlocks
    (Matrix.of fun r c ↦ if r = Sum.inl () ∧ c = Sum.inl () then 0 else D r c)
    (-replicateCol Unit (Sum.elim b_t b_f))
    (replicateRow Unit (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))
    (0 : Matrix Unit Unit ℂ)).det
  let f : ℂ → ℂ := fun t ↦
    (Matrix.fromBlocks
      (Matrix.fromBlocks (A + t • 1) (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
        (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) D)
      (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f)))
      (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ))))
      (0 : Matrix Unit Unit ℂ)).det -
    (A + t • 1).det * c0
  have hf_poly : ∃ P : Polynomial ℂ, ∀ t : ℂ, P.eval t = f t := by
    let PA : Matrix m m (Polynomial ℂ) :=
      A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ))
    let PB : Matrix m (Unit ⊕ l) (Polynomial ℂ) :=
      (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ)).map Polynomial.C
    let PC : Matrix (Unit ⊕ l) m (Polynomial ℂ) :=
      (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)).map Polynomial.C
    let PD : Matrix (Unit ⊕ l) (Unit ⊕ l) (Polynomial ℂ) := D.map Polynomial.C
    let Pcol : Matrix (m ⊕ (Unit ⊕ l)) Unit (Polynomial ℂ) :=
      (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f))).map Polynomial.C
    let Prow : Matrix Unit (m ⊕ (Unit ⊕ l)) (Polynomial ℂ) :=
      (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ)))).map
        Polynomial.C
    refine ⟨(Matrix.fromBlocks (Matrix.fromBlocks PA PB PC PD) Pcol Prow 0).det -
      PA.det * Polynomial.C c0, fun t ↦ ?_⟩
    have hevA : RingHom.mapMatrix (Polynomial.evalRingHom t) PA = A + t • 1 := by
      ext i j; by_cases hij : i = j <;> simp [PA, hij]
    have hevBig :
        RingHom.mapMatrix (Polynomial.evalRingHom t)
          (Matrix.fromBlocks (Matrix.fromBlocks PA PB PC PD) Pcol Prow 0) =
        Matrix.fromBlocks
          (Matrix.fromBlocks (A + t • 1) (Matrix.fromCols B₁₂ (0 : Matrix m l ℂ))
            (Matrix.fromRows B₂₁ (0 : Matrix l m ℂ)) D)
          (-replicateCol Unit (Sum.elim (0 : m → ℂ) (Sum.elim b_t b_f)))
          (replicateRow Unit (Sum.elim (0 : m → ℂ) (Sum.elim (1 : Unit → ℂ) (0 : l → ℂ))))
          (0 : Matrix Unit Unit ℂ) := by
      ext r c
      rcases r with (i | (u | k)) | v <;> rcases c with (j | (u' | k')) | v'
      · by_cases hij : i = j <;> simp [PA, Matrix.fromBlocks, hij]
      · simp [PB, Matrix.fromBlocks]
      · simp [PB, Matrix.fromBlocks]
      · simp [Pcol, Matrix.fromBlocks]
      · simp [PC, Matrix.fromBlocks]
      · simp [PD, Matrix.fromBlocks]
      · simp [PD, Matrix.fromBlocks]
      · simp [Pcol, Matrix.fromBlocks]
      · simp [PC, Matrix.fromBlocks]
      · simp [PD, Matrix.fromBlocks]
      · simp [PD, Matrix.fromBlocks]
      · simp [Pcol, Matrix.fromBlocks]
      · simp [Prow, Matrix.fromBlocks]
      · simp [Prow, Matrix.fromBlocks]
      · simp [Prow, Matrix.fromBlocks]
      · simp [Matrix.fromBlocks]
    have hdetBig := RingHom.map_det (Polynomial.evalRingHom t)
      (Matrix.fromBlocks (Matrix.fromBlocks PA PB PC PD) Pcol Prow 0)
    have hdetA := RingHom.map_det (Polynomial.evalRingHom t) PA
    rw [hevBig] at hdetBig
    rw [hevA] at hdetA
    simp only [f, c0, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      ← Polynomial.coe_evalRingHom]
    exact congrArg₂ (· - · * c0) hdetBig hdetA
  have hQ_poly : ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t : ℂ, Q.eval t = (A + t • 1).det := by
    let PA : Matrix m m (Polynomial ℂ) :=
      A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (1 : Matrix m m (Polynomial ℂ))
    refine ⟨PA.det, ?_, fun t ↦ ?_⟩
    · intro h0
      have hchar : (Matrix.scalar m (Polynomial.X : Polynomial ℂ) - (-A).map Polynomial.C).det =
          PA.det := by
        congr 1; ext i j
        by_cases hij : i = j <;> simp [PA, Matrix.scalar_apply, hij, sub_eq_add_neg, add_comm]
      rw [← hchar] at h0
      exact (Matrix.charpoly_monic (-A)).ne_zero h0
    · have hevA : RingHom.mapMatrix (Polynomial.evalRingHom t) PA = A + t • 1 := by
        ext i j; by_cases hij : i = j <;> simp [PA, hij]
      have hdetA := RingHom.map_det (Polynomial.evalRingHom t) PA
      rw [hevA] at hdetA
      simpa [← Polynomial.coe_evalRingHom] using hdetA
  rcases hf_poly with ⟨P, hP⟩
  rcases hQ_poly with ⟨Q, hQ0, hQ⟩
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : {t : ℂ | ¬ Q.IsRoot t} ⊆ {t : ℂ | P.IsRoot t} := by
      intro t ht
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ] at ht
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, f]
      exact sub_eq_zero.mpr (h_unit (A + t • 1) (isUnit_iff_ne_zero.mpr ht))
    have hfin : {t : ℂ | Q.IsRoot t}.Finite :=
      Q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot] at ht
        simp [Polynomial.mem_roots hQ0, ht]
    refine (Set.infinite_univ.sdiff hfin).mono fun t ht ↦ ?_
    rw [Set.mem_sdiff] at ht
    exact hsub ht.2
  have h0 := congrArg (Polynomial.eval 0) hP0
  rw [hP] at h0
  simpa [f, c0, sub_eq_zero] using h0

/-- Unconditional determinant factorization
(`\eqref{eq:prop:z-schur-2}`–`\eqref{eq:prop:z-schur-3}`):
`z(s; g, τ) = det(A_R(s; g, τ)) * vibratingCofactorDet(s)` for all `s : ℂ` and any target
`n : Fin d` when `absorberPos ≤ n`, without assuming invertibility of `A_R(s; g, τ)`. -/
theorem MassSpringDamperChain.borderedDet_factorization {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) {n : Fin d} (hp : ch.absorberPos ≤ n) (s : ℂ) (g τ : ℝ) :
    ch.borderedDet n s g τ =
      (ch.resonantCharMatrix n s g τ).det * ch.vibratingCofactorDet n s := by
  let e : ((Fin (n.val + 1) ⊕ (Unit ⊕ Fin (d - 1 - n.val))) ⊕ Unit) ≃
      (Fin (d + 1) ⊕ Unit) :=
    ((Equiv.sumAssoc (Fin (n.val + 1)) Unit (Fin (d - 1 - n.val))).symm.trans
      (rtvEquiv d n)).sumCongr (Equiv.refl Unit)
  let B₁₂ : Matrix (Fin (n.val + 1)) Unit ℂ :=
    replicateCol Unit (ch.targetResonantCoupling n s)
  let B₂₁ : Matrix Unit (Fin (n.val + 1)) ℂ :=
    replicateRow Unit (ch.targetResonantRow n s g τ)
  let D : Matrix (Unit ⊕ Fin (d - 1 - n.val)) (Unit ⊕ Fin (d - 1 - n.val)) ℂ :=
    Matrix.fromBlocks
      (of fun _ _ ↦ ch.targetDiagEntry n s)
      (replicateRow Unit (ch.targetVibratingCoupling n s))
      (replicateCol Unit (ch.targetVibratingCoupling n s))
      (ch.vibratingCharMatrix n s)
  let b_t : Unit → ℂ := fun _ ↦ (excitationVec d n.succ : ℂ)
  let b_f : Fin (d - 1 - n.val) → ℂ :=
    fun k ↦ (excitationVec d (vibratingIndex n k) : ℂ)
  have hreindex :
      (ch.borderedMatrix n s g τ).reindex e.symm e.symm =
      Matrix.fromBlocks
        (Matrix.fromBlocks (ch.resonantCharMatrix n s g τ)
          (Matrix.fromCols B₁₂ (0 : Matrix (Fin (n.val + 1)) (Fin (d - 1 - n.val)) ℂ))
          (Matrix.fromRows B₂₁ (0 : Matrix (Fin (d - 1 - n.val)) (Fin (n.val + 1)) ℂ)) D)
        (-replicateCol Unit (Sum.elim (0 : Fin (n.val + 1) → ℂ) (Sum.elim b_t b_f)))
        (replicateRow Unit
          (Sum.elim (0 : Fin (n.val + 1) → ℂ)
            (Sum.elim (1 : Unit → ℂ) (0 : Fin (d - 1 - n.val) → ℂ))))
        (0 : Matrix Unit Unit ℂ) := by
    have hR := ch.charMatrix_reindex_eq_fromBlocks3 hp s g τ
    ext r c
    dsimp only [reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
    rcases r with (i | (u | k)) | v <;> rcases c with (j | (u' | k')) | v'
    · have := congrFun (congrFun hR (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl j))
      simpa [e, borderedMatrix, Matrix.fromBlocks, B₁₂, B₂₁, D] using this
    · simp [e, borderedMatrix, Matrix.fromBlocks, Matrix.fromCols_apply_inl, B₁₂, B₂₁, D]
    · have := congrFun (congrFun hR (Sum.inl (Sum.inl i))) (Sum.inr k')
      simpa [e, borderedMatrix, Matrix.fromBlocks, Matrix.fromCols_apply_inr, B₁₂, B₂₁, D] using
        this
    · have hne : resonantIndex n i ≠ Fin.last d := by
        intro h; have := congrArg Fin.val h; simp [resonantIndex] at this; omega
      simp [e, borderedMatrix, Matrix.fromBlocks, hne]
    · simp [e, borderedMatrix, Matrix.fromBlocks, Matrix.fromRows_apply_inl, B₁₂, B₂₁, D]
    · have := congrFun (congrFun hR (Sum.inl (Sum.inr u))) (Sum.inl (Sum.inr u'))
      simpa [e, borderedMatrix, Matrix.fromBlocks, B₁₂, B₂₁, D] using this
    · have := congrFun (congrFun hR (Sum.inl (Sum.inr u))) (Sum.inr k')
      simpa [e, borderedMatrix, Matrix.fromBlocks, B₁₂, B₂₁, D] using this
    · simp [e, borderedMatrix, Matrix.fromBlocks, b_t]
    · have := congrFun (congrFun hR (Sum.inr k)) (Sum.inl (Sum.inl j))
      simpa [e, borderedMatrix, Matrix.fromBlocks, Matrix.fromRows_apply_inr, B₁₂, B₂₁, D] using
        this
    · have := congrFun (congrFun hR (Sum.inr k)) (Sum.inl (Sum.inr u'))
      simpa [e, borderedMatrix, Matrix.fromBlocks, B₁₂, B₂₁, D] using this
    · have := congrFun (congrFun hR (Sum.inr k)) (Sum.inr k')
      simpa [e, borderedMatrix, Matrix.fromBlocks, B₁₂, B₂₁, D] using this
    · simp [e, borderedMatrix, Matrix.fromBlocks, b_f]
    · have hne : resonantIndex n j ≠ n.succ := by
        intro h; have := congrArg Fin.val h; simp [resonantIndex] at this; omega
      simp [e, borderedMatrix, Matrix.fromBlocks, hne]
    · simp [e, borderedMatrix, Matrix.fromBlocks]
    · have hne : vibratingIndex n k' ≠ n.succ := by
        intro h; have := congrArg Fin.val h; simp [vibratingIndex] at this; omega
      simp [e, borderedMatrix, Matrix.fromBlocks, hne]
    · simp [e, borderedMatrix, Matrix.fromBlocks]
  rw [borderedDet_def, ← Matrix.det_reindex_self e.symm, hreindex,
    det_border_block_indep B₁₂ B₂₁ D b_t b_f (ch.resonantCharMatrix n s g τ)]
  congr 1
  simp only [vibratingCofactorDet, D, b_t, b_f]
  congr 2
  ext r c
  rcases r with u | k <;> rcases c with u' | k' <;>
    simp [Matrix.fromBlocks]

/-- Proposition 1: for any chain with absorber
index `absorberPos ≤ n`, any root `s` of `det(A_R(s; g, τ)) = 0` on the invertible locus
`det(R(s; g, τ)) ≠ 0` is a zero of the disturbance-to-target transfer function `P(s; g, τ)`. -/
theorem MassSpringDamperChain.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero
    {d : ℕ} [NeZero d] (ch : MassSpringDamperChain d) {n : Fin d} (hp : ch.absorberPos ≤ n)
    {s : ℂ} {g τ : ℝ} (hdetR : (ch.charMatrix s g τ).det ≠ 0)
    (hdetAR : (ch.resonantCharMatrix n s g τ).det = 0) :
    ch.targetTransferFun n s g τ = 0 := by
  have hz : ch.borderedDet n s g τ = 0 := by
    rw [ch.borderedDet_factorization hp s g τ, hdetAR, zero_mul]
  rw [ch.borderedDet_eq_det_mul_targetTransferFun n s g τ hdetR] at hz
  exact (mul_eq_zero.mp hz).resolve_left hdetR

end Papers.arxiv_2504_01812
