module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Bounds, Ellis Edinkrah, "Commuting
   maps on the Heisenberg algebra", arXiv:2511.16638, https://arxiv.org/abs/2511.16638v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16638.Examples
import Mathlib.Tactic.FinCases

/-!
# Characterization of Linear Commuting Maps on the Heisenberg Algebra

Complete formalization under standard Lean axioms of Section 3 and Theorem 1.2 of Jordan Bounds
and Ellis Edinkrah, *Commuting maps on the Heisenberg algebra*
(`arXiv:2511.16638`), built on canonical carriers from `PaperLib` and `TauCeti`, together with
the complete if-and-only-if characterization, the $n = 3$ collapse to standard form, and the
$n \ge 4$ existence of non-standard linear commuting maps.

## Main declarations

- **Witness constructors**: `witnessAMatrix`, `witnessA`, `witnessBMatrix`, `witnessB`,
  `witnessCMatrix`, `witnessC`, `witnessZeta`
- **Intermediate decomposition maps (`\alpha`, `\beta`, `\gamma`)**: `decompAlpha`,
  `decompBeta`, `decompGamma`, `apply_eq_decompAlpha_sub_beta_sub_gamma_add_zeta`,
  `anticommutator_witnessA_eq_decompAlpha`, `antiTranspose_mul_witnessB_eq_decompBeta`,
  `witnessC_mul_antiTranspose_eq_decompGamma`
- **Main theorem (`\label{result}`, Theorem 1.2)**: `apply_eq_signed_witnesses`,
  `apply_eq_heisenbergModelMap_witnesses`, `exists_heisenbergModelMap_of_isCommutingMap`,
  `theorem_1_2_heisenberg_commuting_maps`, `isCommutingMap_heisenberg_iff_exists_model`
- **Dimension-dependent structural consequences**:
  `isCommutingMap_heisenberg_three_iff_hasLinearStandardForm`,
  `exists_linearCommutingMap_heisenberg_not_standardForm`

## Source correspondence

- `heisenberg3.tex`:
  - Abstract & Section 1, Theorem 1.2 (`\label{result}`, lines 42–43, 87–91) —
    `exists_heisenbergModelMap_of_isCommutingMap`, `theorem_1_2_heisenberg_commuting_maps`,
    `isCommutingMap_heisenberg_iff_exists_model`,
    `isCommutingMap_heisenberg_three_iff_hasLinearStandardForm`,
    `exists_linearCommutingMap_heisenberg_not_standardForm`
  - Section 3 (`\label{main}`, lines 238–308) — `decompAlpha`, `decompBeta`, `decompGamma`,
    `witnessA`, `witnessB`, `witnessC`, `witnessZeta`,
    `apply_eq_decompAlpha_sub_beta_sub_gamma_add_zeta`, `anticommutator_witnessA_eq_decompAlpha`,
    `antiTranspose_mul_witnessB_eq_decompBeta`, `witnessC_mul_antiTranspose_eq_decompGamma`,
    `apply_eq_signed_witnesses`, `apply_eq_heisenbergModelMap_witnesses`

## Formalization notes

- **Section 3, line 299**: From $f(X) = \alpha(X) - \beta(X) - \gamma(X) + \zeta(X)$ (line 244),
  $X^\tau B = \beta(X)$ (line 283), and $C X^\tau = \gamma(X)$ (line 294), the signed
  expansion is $f(X) = \{X, A\} - X^\tau B - C X^\tau + \zeta(X)$ (`apply_eq_signed_witnesses`),
  whereas line 299 prints $\{X, A\} - X^\tau B + C X^\tau + \zeta(X)$ (and line 300 carries the
  corresponding sign in the additivity check for $\zeta$). Since $\mathcal{P}_n(F)$ is closed
  under negation, setting $B' = -B \in \mathcal{P}_n(F)$ and $C' = -C \in \mathcal{P}_n(F)$ yields
  Theorem 1.2 (`apply_eq_heisenbergModelMap_witnesses`).
- **Section 3, lines 273 & 294**: The upper summation limits in the entry displays for $XA$, $AX$,
  and $CX^\tau$ are written as $n - 2$ rather than $n - 1$ (in 1-indexed notation).
-/

public section

namespace Papers.arxiv_2511_16638

open PaperLib

section WitnessMatrices

/-- Underlying $n \times n$ matrix `A` from Section 3 (lines 268–273) with interior entries
`A_{i, j} = f_{i+1, n}(e_{j+1, n})` (`0 < i, j < n - 1`) and zero outer boundary. -/
def witnessAMatrix {n : ℕ} {F : Type*} [CommRing F] (_hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
      coordCol f i
        (Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.2.2.1, h.2.2.2⟩))
    else 0

theorem witnessAMatrix_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    witnessAMatrix hn f =
      Matrix.of fun i j ↦
        if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
          coordCol f i (Matrix.heisenbergColUnit
            (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.2.2.1, h.2.2.2⟩))
        else 0 := by
  unfold witnessAMatrix; rfl

/-- The outer-boundary-zero witness `A ∈ 𝒞_n(F)` (`outerZeroSubmodule n F`) from Section 3. -/
def witnessA {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) : outerZeroSubmodule n F :=
  ⟨witnessAMatrix hn f, mem_outerZeroSubmodule_iff.mpr <|
    isOuterBoundaryZero_iff.mpr fun i j _ ↦ by
      simp only [witnessAMatrix_def, Matrix.of_apply, dite_eq_right_iff]
      intro h; omega⟩

@[simp, grind =] theorem coe_witnessA {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    (witnessA hn f : Matrix (Fin n) (Fin n) F) = witnessAMatrix hn f := by
  unfold witnessA; rfl

/-- Underlying $n \times n$ matrix `B` from Section 3 (lines 278–283) with interior entries
`B_{i, j} = f_{1, n - i}(e_{j+1, n})` (`0 < i, j < n - 1`) and zero outer boundary. -/
def witnessBMatrix {n : ℕ} {F : Type*} [CommRing F] (_hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
      coordRow f (Fin.rev i)
        (Matrix.heisenbergColUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.2.2.1, h.2.2.2⟩))
    else 0

theorem witnessBMatrix_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    witnessBMatrix hn f =
      Matrix.of fun i j ↦
        if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
          coordRow f (Fin.rev i) (Matrix.heisenbergColUnit
            (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.2.2.1, h.2.2.2⟩))
        else 0 := by
  unfold witnessBMatrix; rfl

/-- `witnessBMatrix hn f` belongs to `hollowSkewPersymSubmodule n F` (`𝒫_n(F)`) whenever `f` is
a linear commuting map. -/
theorem witnessBMatrix_mem_hollowSkewPersym {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    witnessBMatrix hn f ∈ hollowSkewPersymSubmodule n F := by
  rw [mem_hollowSkewPersymSubmodule_iff, isHollowSkewPersymmetric_iff, isOuterBoundaryZero_iff,
    Matrix.isSkewPersymmetric_iff, Matrix.isAntidiagHollow_iff]
  refine ⟨fun i j _ ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [witnessBMatrix_def, Matrix.of_apply, dite_eq_right_iff]; intro h; omega
  · simp only [witnessBMatrix_def, Matrix.of_apply]
    have hi := i.isLt; have hj := j.isLt
    split_ifs with h1 h2 h2
    · rw [Fin.rev_rev]
      exact coordRow_eCol_skew hf
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h1.2.2.1, h1.2.2.2⟩)
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          ⟨by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega⟩)
    · exfalso; simp only [Fin.val_rev] at h2; omega
    · exfalso; simp only [Fin.val_rev] at h2; omega
    · exact neg_zero.symm
  · simp only [witnessBMatrix_def, Matrix.of_apply]
    have hi := i.isLt
    split_ifs with h1
    · exact coordRow_eCol_eq_zero hf
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          ⟨by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega⟩)
    · rfl

/-- The hollow skew-persymmetric witness `B ∈ 𝒫_n(F)` (`hollowSkewPersymSubmodule n F`) from
Section 3. -/
def witnessB {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    hollowSkewPersymSubmodule n F :=
  ⟨witnessBMatrix hn f, witnessBMatrix_mem_hollowSkewPersym hn hf⟩

@[simp, grind =] theorem coe_witnessB {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    (witnessB hn hf : Matrix (Fin n) (Fin n) F) = witnessBMatrix hn f := by
  unfold witnessB; rfl

/-- Underlying $n \times n$ matrix `C` from Section 3 (lines 289–294) with interior entries
`C_{i, j} = f_{n - j, n}(e_{1, i+1})` (`0 < i, j < n - 1`) and zero outer boundary. -/
def witnessCMatrix {n : ℕ} {F : Type*} [CommRing F] (_hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
      coordCol f (Fin.rev j)
        (Matrix.heisenbergRowUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.1, h.2.1⟩))
    else 0

theorem witnessCMatrix_def {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    witnessCMatrix hn f =
      Matrix.of fun i j ↦
        if h : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1 ∧ j.1 + 1 < n then
          coordCol f (Fin.rev j)
            (Matrix.heisenbergRowUnit (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h.1, h.2.1⟩))
        else 0 := by
  unfold witnessCMatrix; rfl

/-- `witnessCMatrix hn f` belongs to `hollowSkewPersymSubmodule n F` (`𝒫_n(F)`) whenever `f` is
a linear commuting map. -/
theorem witnessCMatrix_mem_hollowSkewPersym {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    witnessCMatrix hn f ∈ hollowSkewPersymSubmodule n F := by
  rw [mem_hollowSkewPersymSubmodule_iff, isHollowSkewPersymmetric_iff, isOuterBoundaryZero_iff,
    Matrix.isSkewPersymmetric_iff, Matrix.isAntidiagHollow_iff]
  refine ⟨fun i j _ ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [witnessCMatrix_def, Matrix.of_apply, dite_eq_right_iff]; intro h; omega
  · simp only [witnessCMatrix_def, Matrix.of_apply]
    have hi := i.isLt; have hj := j.isLt
    split_ifs with h1 h2 h2
    · rw [Fin.rev_rev]
      exact coordCol_eRow_skew hf
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h1.1, h1.2.1⟩)
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr
          ⟨by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega⟩)
    · exfalso; simp only [Fin.val_rev] at h2; omega
    · exfalso; simp only [Fin.val_rev] at h2; omega
    · exact neg_zero.symm
  · simp only [witnessCMatrix_def, Matrix.of_apply]
    have hi := i.isLt
    split_ifs with h1
    · rw [Fin.rev_rev]
      exact coordCol_eRow_eq_zero hf
        (Matrix.mem_heisenbergInteriorFinset_iff.mpr ⟨h1.1, h1.2.1⟩)
    · rfl

/-- The hollow skew-persymmetric witness `C ∈ 𝒫_n(F)` (`hollowSkewPersymSubmodule n F`) from
Section 3. -/
def witnessC {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    hollowSkewPersymSubmodule n F :=
  ⟨witnessCMatrix hn f, witnessCMatrix_mem_hollowSkewPersym hn hf⟩

@[simp, grind =] theorem coe_witnessC {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    (witnessC hn hf : Matrix (Fin n) (Fin n) F) = witnessCMatrix hn f := by
  unfold witnessC; rfl

/-- The `F`-linear central component `ζ(X) = f_{1, n}(X) • e_{1, n}` (`3 ≤ n`) from Section 3
(line 262). -/
def witnessZeta {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →ₗ[F]
      NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F) :=
  (Matrix.centerHeisenbergLinearEquiv (by omega : 2 ≤ n)).toLinearMap.comp
    (coordRow f ⟨n - 1, by omega⟩)

@[simp, grind =] theorem coe_witnessZeta_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (X : Matrix.heisenbergSubalgebra n F) :
    (witnessZeta hn f X : Matrix.heisenbergSubalgebra n F) =
      coordRow f ⟨n - 1, by omega⟩ X • Matrix.heisenbergCornerUnit (by omega : 2 ≤ n) := by
  unfold witnessZeta
  simp [Matrix.coe_centerHeisenbergLinearEquiv_apply, Matrix.heisenbergCornerHom_apply]

end WitnessMatrices

section IntermediateDecomposition

/-- The `F`-linear map `α(X)` from Section 3 (lines 245–250). -/
def decompAlpha {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ j.1 *
          coordCol f j.1 (Matrix.heisenbergColUnit i.2)) • Matrix.heisenbergRowUnit i.2) +
    (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
        coordRow f j.1 (Matrix.heisenbergRowUnit i.2) *
          (X : Matrix (Fin n) (Fin n) F) j.1 ⟨n - 1, by omega⟩) • Matrix.heisenbergColUnit i.2)
  map_add' X Y := by
    simp only [NonUnitalSubalgebra.coe_add, Matrix.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib, add_smul]
    abel
  map_smul' r X := by
    simp only [NonUnitalSubalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_smul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem decompAlpha_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (X : Matrix.heisenbergSubalgebra n F) :
    decompAlpha hn f X =
      (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ j.1 *
            coordCol f j.1 (Matrix.heisenbergColUnit i.2)) • Matrix.heisenbergRowUnit i.2) +
      (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          coordRow f j.1 (Matrix.heisenbergRowUnit i.2) *
            (X : Matrix (Fin n) (Fin n) F) j.1 ⟨n - 1, by omega⟩) •
          Matrix.heisenbergColUnit i.2) := by
  unfold decompAlpha; rfl

/-- The `F`-linear map `β(X)` from Section 3 (lines 251–254). -/
def decompBeta {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
        coordRow f j.1 (Matrix.heisenbergColUnit i.2) *
          (X : Matrix (Fin n) (Fin n) F) j.1 ⟨n - 1, by omega⟩) • Matrix.heisenbergRowUnit i.2
  map_add' X Y := by
    simp only [NonUnitalSubalgebra.coe_add, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib, add_smul]
  map_smul' r X := by
    simp only [NonUnitalSubalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem decompBeta_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (X : Matrix.heisenbergSubalgebra n F) :
    decompBeta hn f X =
      ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          coordRow f j.1 (Matrix.heisenbergColUnit i.2) *
            (X : Matrix (Fin n) (Fin n) F) j.1 ⟨n - 1, by omega⟩) •
          Matrix.heisenbergRowUnit i.2 := by
  unfold decompBeta; rfl

/-- The `F`-linear map `γ(X)` from Section 3 (lines 255–260). -/
def decompGamma {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) :
    Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F where
  toFun X :=
    ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ j.1 *
          coordCol f j.1 (Matrix.heisenbergRowUnit i.2)) • Matrix.heisenbergColUnit i.2
  map_add' X Y := by
    simp only [NonUnitalSubalgebra.coe_add, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, add_smul]
  map_smul' r X := by
    simp only [NonUnitalSubalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem decompGamma_apply {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    (f : Module.End F (Matrix.heisenbergSubalgebra n F)) (X : Matrix.heisenbergSubalgebra n F) :
    decompGamma hn f X =
      ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ j.1 *
            coordCol f j.1 (Matrix.heisenbergRowUnit i.2)) •
          Matrix.heisenbergColUnit i.2 := by
  unfold decompGamma; rfl

/-- Section 3 decomposition identity (line 244):
`f(X) = α(X) - β(X) - γ(X) + ζ(X)` for every `F`-linear commuting map `f` on `ℋ_n(F)`. -/
theorem apply_eq_decompAlpha_sub_beta_sub_gamma_add_zeta {n : ℕ} {F : Type*} [CommRing F]
    (hn : 3 ≤ n) {f : Module.End F (Matrix.heisenbergSubalgebra n F)}
    (hf : NonAssocRing.IsCommutingMap f) (X : Matrix.heisenbergSubalgebra n F) :
    f X = decompAlpha hn f X - decompBeta hn f X - decompGamma hn f X +
      (witnessZeta hn f X : Matrix.heisenbergSubalgebra n F) := by
  rw [apply_eq_sum_coord (by omega : 2 ≤ n) f X]
  have hrow : (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      coordRow f i.1 X • Matrix.heisenbergRowUnit i.2) =
      (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) ⟨0, by omega⟩ j.1 *
            coordCol f j.1 (Matrix.heisenbergColUnit i.2)) •
        Matrix.heisenbergRowUnit i.2) - decompBeta hn f X := by
    rw [decompBeta_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordRow_apply_eq_sum hf i.2 X, ← Finset.sum_attach (Matrix.heisenbergInteriorFinset n),
      Finset.sum_sub_distrib, sub_smul]
  have hcol : (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
      coordCol f i.1 X • Matrix.heisenbergColUnit i.2) =
      (∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          coordRow f j.1 (Matrix.heisenbergRowUnit i.2) *
            (X : Matrix (Fin n) (Fin n) F) j.1 ⟨n - 1, by omega⟩) •
        Matrix.heisenbergColUnit i.2) - decompGamma hn f X := by
    rw [decompGamma_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordCol_apply_eq_sum hf i.2 X, ← Finset.sum_attach (Matrix.heisenbergInteriorFinset n),
      Finset.sum_sub_distrib, sub_smul]
  rw [hrow, hcol, decompAlpha_apply, coe_witnessZeta_apply]
  abel

/-- Section 3 anti-commutator identity (lines 273–275): `{X, A} = α(X)` for every `F`-linear
commuting map `f` on `ℋ_n(F)`. -/
theorem anticommutator_witnessA_eq_decompAlpha {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    (X : Matrix.heisenbergSubalgebra n F) :
    Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1 =
      (decompAlpha hn f X).1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hmem : Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1 ∈
      Matrix.heisenbergSubalgebra n F :=
    Matrix.mem_heisenbergSubalgebra_iff.mpr <|
      anticommutator_outerZero (Matrix.mem_heisenbergSubalgebra_iff.mp X.2)
        (mem_outerZeroSubmodule_iff.mp (witnessA hn f).2)
  have halpha_sub : decompAlpha hn f X =
      ⟨Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1, hmem⟩ := by
    rw [heisenbergAlgebra_ext_iff (by omega : 2 ≤ n)]
    have hc1 : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
            coordCol f j.1 (Matrix.heisenbergColUnit i.2)) •
        Matrix.heisenbergRowUnit i.2 : Matrix.heisenbergSubalgebra n F) :
          Matrix (Fin n) (Fin n) F) =
        ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
              coordCol f j.1 (Matrix.heisenbergColUnit i.2)) •
          Matrix.single z0 i.1 (1 : F) := by
      change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergRowUnit, z0]
    have hc2 : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          coordRow f j.1 (Matrix.heisenbergRowUnit i.2) *
            (X : Matrix (Fin n) (Fin n) F) j.1 zn) •
        Matrix.heisenbergColUnit i.2 : Matrix.heisenbergSubalgebra n F) :
          Matrix (Fin n) (Fin n) F) =
        ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            coordRow f j.1 (Matrix.heisenbergRowUnit i.2) *
              (X : Matrix (Fin n) (Fin n) F) j.1 zn) •
          Matrix.single i.1 zn (1 : F) := by
      change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergColUnit, zn]
    have hX := Matrix.mem_heisenbergSubalgebra_iff.mp X.2
    have hA := mem_outerZeroSubmodule_iff.mp (witnessA hn f).2
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompAlpha hn f X).1 z0 i =
        (Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1) z0 i
      rw [Ring.anticommutator_def, coe_witnessA]
      have hAX : (witnessAMatrix hn f * (X : Matrix (Fin n) (Fin n) F)) z0 i = 0 :=
        outerZero_mul_eq_zero hX hA fun ⟨h, _, _⟩ ↦ by simp [z0] at h
      rw [Matrix.add_apply, hAX, add_zero, Matrix.mul_apply,
        ← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · rw [← Finset.sum_attach (Matrix.heisenbergInteriorFinset n)]
        change ((decompAlpha hn f X : Matrix.heisenbergSubalgebra n F).1) z0 i = _
        rw [decompAlpha_apply, NonUnitalSubalgebra.coe_add, hc1, hc2]
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
                coordCol f j.1 (Matrix.heisenbergColUnit x.2)) *
            Matrix.single z0 x.1 (1 : F) z0 i) =
            ∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
                coordCol f j.1 (Matrix.heisenbergColUnit hi) := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro x _ hx
            rw [Matrix.single_apply_of_col_ne _ _ (fun h ↦ hx (Subtype.ext h)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
        have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              coordRow f j.1 (Matrix.heisenbergRowUnit x.2) *
                (X : Matrix (Fin n) (Fin n) F) j.1 zn) *
            Matrix.single x.1 zn (1 : F) z0 i) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [Matrix.single_apply_of_row_ne (fun h ↦
              ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)),
              mul_zero]
        rw [hs1, hs2, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj' := Matrix.mem_heisenbergInteriorFinset_iff.mp j.2
        simp only [witnessAMatrix_def, Matrix.of_apply]
        have hcond : 0 < j.1.1 ∧ j.1.1 + 1 < n ∧ 0 < i.1 ∧ i.1 + 1 < n :=
          ⟨hj'.1, hj'.2, hi'.1, hi'.2⟩
        simp only [hcond, and_self, ↓reduceDIte]
      · intro k _ hk; rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        simp only [witnessAMatrix_def, Matrix.of_apply]
        have hnot : ¬(0 < k.1 ∧ k.1 + 1 < n ∧ 0 < i.1 ∧ i.1 + 1 < n) := by omega
        simp [hnot]
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompAlpha hn f X).1 i zn =
        (Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1) i zn
      rw [Ring.anticommutator_def, coe_witnessA]
      have hXA : ((X : Matrix (Fin n) (Fin n) F) * witnessAMatrix hn f) i zn = 0 :=
        mul_outerZero_eq_zero hX hA fun ⟨_, _, h⟩ ↦ by simp [zn] at h; omega
      rw [Matrix.add_apply, hXA, zero_add, Matrix.mul_apply,
        ← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · rw [← Finset.sum_attach (Matrix.heisenbergInteriorFinset n)]
        change ((decompAlpha hn f X : Matrix.heisenbergSubalgebra n F).1) i zn = _
        rw [decompAlpha_apply, NonUnitalSubalgebra.coe_add, hc1, hc2]
        simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        have hiz : z0 ≠ i := fun h ↦ ne_of_lt hi'.1 (congrArg Fin.val h)
        have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
                coordCol f j.1 (Matrix.heisenbergColUnit x.2)) *
            Matrix.single z0 x.1 (1 : F) i zn) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by rw [Matrix.single_apply_of_row_ne hiz, mul_zero]
        have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              coordRow f j.1 (Matrix.heisenbergRowUnit x.2) *
                (X : Matrix (Fin n) (Fin n) F) j.1 zn) *
            Matrix.single x.1 zn (1 : F) i zn) =
            ∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
              coordRow f j.1 (Matrix.heisenbergRowUnit hi) *
                (X : Matrix (Fin n) (Fin n) F) j.1 zn := by
          rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro x _ hx
            rw [Matrix.single_apply_of_row_ne (fun h ↦ hx (Subtype.ext h)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
        rw [hs1, hs2, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj' := Matrix.mem_heisenbergInteriorFinset_iff.mp j.2
        simp only [witnessAMatrix_def, Matrix.of_apply]
        have hcond : 0 < i.1 ∧ i.1 + 1 < n ∧ 0 < j.1.1 ∧ j.1.1 + 1 < n :=
          ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩
        simp only [hcond, and_self, ↓reduceDIte]
        rw [coordRow_eRow_eq_coordCol_eCol hf hi j.2]
      · intro k _ hk; rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        simp only [witnessAMatrix_def, Matrix.of_apply]
        have hnot : ¬(0 < i.1 ∧ i.1 + 1 < n ∧ 0 < k.1 ∧ k.1 + 1 < n) := by omega
        simp [hnot]
    · change (decompAlpha hn f X).1 z0 zn =
        (Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1) z0 zn
      rw [Ring.anticommutator_def, coe_witnessA]
      have hXA : ((X : Matrix (Fin n) (Fin n) F) * witnessAMatrix hn f) z0 zn = 0 :=
        mul_outerZero_eq_zero hX hA fun ⟨_, _, h⟩ ↦ by simp [zn] at h; omega
      have hAX : (witnessAMatrix hn f * (X : Matrix (Fin n) (Fin n) F)) z0 zn = 0 :=
        outerZero_mul_eq_zero hX hA fun ⟨h, _, _⟩ ↦ by simp [z0] at h
      rw [Matrix.add_apply, hXA, hAX, add_zero]
      change ((decompAlpha hn f X : Matrix.heisenbergSubalgebra n F).1) z0 zn = 0
      rw [decompAlpha_apply, NonUnitalSubalgebra.coe_add, hc1, hc2]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hs1 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
              coordCol f j.1 (Matrix.heisenbergColUnit x.2)) *
          Matrix.single z0 x.1 (1 : F) z0 zn) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hxn : x.1 ≠ zn := fun h ↦ by
            have := (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).2
            have hv := congrArg Fin.val h; simp [zn] at hv; omega
          rw [Matrix.single_apply_of_col_ne _ _ hxn, mul_zero]
      have hs2 : (∑ x ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            coordRow f j.1 (Matrix.heisenbergRowUnit x.2) *
              (X : Matrix (Fin n) (Fin n) F) j.1 zn) *
          Matrix.single x.1 zn (1 : F) z0 zn) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [Matrix.single_apply_of_row_ne (fun h ↦
            ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)),
            mul_zero]
      rw [hs1, hs2, add_zero]
  exact (congrArg Subtype.val halpha_sub).symm

/-- Section 3 identity (line 283): `X^\tau * B = β(X)` for every `F`-linear commuting map `f` on
`ℋ_n(F)`. -/
theorem antiTranspose_mul_witnessB_eq_decompBeta {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    (X : Matrix.heisenbergSubalgebra n F) :
    (X : Matrix (Fin n) (Fin n) F).antitranspose * (witnessB hn hf).1 =
      (decompBeta hn f X).1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hXt := (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
  have hB := (isHollowSkewPersymmetric_iff.mp
    (mem_hollowSkewPersymSubmodule_iff.mp (witnessB hn hf).2)).1
  have hbeta_sub : decompBeta hn f X =
      ⟨(X : Matrix (Fin n) (Fin n) F).antitranspose * (witnessB hn hf).1,
        Matrix.mem_heisenbergSubalgebra_iff.mpr (mul_outerZero hXt hB)⟩ := by
    rw [heisenbergAlgebra_ext_iff (by omega : 2 ≤ n)]
    have hc : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          coordRow f j.1 (Matrix.heisenbergColUnit i.2) *
            (X : Matrix (Fin n) (Fin n) F) j.1 zn) •
        Matrix.heisenbergRowUnit i.2 : Matrix.heisenbergSubalgebra n F) :
          Matrix (Fin n) (Fin n) F) =
        ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            coordRow f j.1 (Matrix.heisenbergColUnit i.2) *
              (X : Matrix (Fin n) (Fin n) F) j.1 zn) •
          Matrix.single z0 i.1 (1 : F) := by
      change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergRowUnit, z0]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompBeta hn f X).1 z0 i =
        ((X : Matrix (Fin n) (Fin n) F).antitranspose * witnessBMatrix hn f) z0 i
      rw [Matrix.mul_apply,
        ← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · have hrev : (∑ k ∈ Matrix.heisenbergInteriorFinset n,
            (X : Matrix (Fin n) (Fin n) F).antitranspose z0 k * witnessBMatrix hn f k i) =
            ∑ k ∈ Matrix.heisenbergInteriorFinset n,
              (X : Matrix (Fin n) (Fin n) F).antitranspose z0 (Fin.rev k) *
                witnessBMatrix hn f (Fin.rev k) i := by
          refine Finset.sum_bij (fun k _ ↦ Fin.rev k)
            (fun _ hk ↦ Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk)
            (fun _ _ _ _ hab ↦ Fin.rev_injective hab)
            (fun k hk ↦ ⟨Fin.rev k, Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk,
              Fin.rev_rev k⟩)
            (fun k _ ↦ by rw [Fin.rev_rev])
        rw [hrev, ← Finset.sum_attach (Matrix.heisenbergInteriorFinset n)]
        change ((decompBeta hn f X : Matrix.heisenbergSubalgebra n F).1) z0 i = _
        rw [decompBeta_apply, hc]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp only [Matrix.single_apply_same, mul_one]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj' := Matrix.mem_heisenbergInteriorFinset_iff.mp j.2
          have hrev0 : Fin.rev z0 = zn := Fin.ext (by simp [Fin.val_rev, z0, zn])
          simp only [Matrix.antitranspose_apply, Fin.rev_rev, hrev0, witnessBMatrix_def,
            Matrix.of_apply]
          have hcond :
              0 < (Fin.rev j.1).1 ∧ (Fin.rev j.1).1 + 1 < n ∧ 0 < i.1 ∧ i.1 + 1 < n := by
            simp only [Fin.val_rev]; omega
          simp only [hcond, and_self, ↓reduceDIte]
          exact mul_comm (coordRow f j.1 (Matrix.heisenbergColUnit hi))
            ((X : Matrix (Fin n) (Fin n) F) j.1 zn)
        · intro x _ hx
          rw [Matrix.single_apply_of_col_ne _ _ (fun h ↦ hx (Subtype.ext h)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      · intro k _ hk; rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        simp only [witnessBMatrix_def, Matrix.of_apply]
        have hnot : ¬(0 < k.1 ∧ k.1 + 1 < n ∧ 0 < i.1 ∧ i.1 + 1 < n) := by omega
        simp [hnot]
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompBeta hn f X).1 i zn =
        ((X : Matrix (Fin n) (Fin n) F).antitranspose * witnessBMatrix hn f) i zn
      have hXB : ((X : Matrix (Fin n) (Fin n) F).antitranspose * witnessBMatrix hn f) i zn = 0 :=
        mul_outerZero_eq_zero hXt hB fun ⟨h, _, _⟩ ↦ by omega
      rw [hXB]
      change ((decompBeta hn f X : Matrix.heisenbergSubalgebra n F).1) i zn = 0
      rw [decompBeta_apply, hc]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne (fun h ↦
        ne_of_gt hi'.1 (congrArg Fin.val h.symm)), mul_zero]
    · change (decompBeta hn f X).1 z0 zn =
        ((X : Matrix (Fin n) (Fin n) F).antitranspose * witnessBMatrix hn f) z0 zn
      have hXB :
          ((X : Matrix (Fin n) (Fin n) F).antitranspose * witnessBMatrix hn f) z0 zn = 0 :=
        mul_outerZero_eq_zero hXt hB fun ⟨_, _, h⟩ ↦ by simp [zn] at h; omega
      rw [hXB]
      change ((decompBeta hn f X : Matrix.heisenbergSubalgebra n F).1) z0 zn = 0
      rw [decompBeta_apply, hc]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hxn : x.1 ≠ zn := fun h ↦ by
        have := (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).2
        have hv := congrArg Fin.val h; simp [zn] at hv; omega
      rw [Matrix.single_apply_of_col_ne _ _ hxn, mul_zero]
  exact (congrArg Subtype.val hbeta_sub).symm

/-- Section 3 identity (line 294): `C * X^\tau = γ(X)` for every `F`-linear commuting map `f` on
`ℋ_n(F)`. -/
theorem witnessC_mul_antiTranspose_eq_decompGamma {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    (X : Matrix.heisenbergSubalgebra n F) :
    (witnessC hn hf).1 * (X : Matrix (Fin n) (Fin n) F).antitranspose =
      (decompGamma hn f X).1 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let zn : Fin n := ⟨n - 1, by omega⟩
  have hXt := (Matrix.mem_heisenbergSubalgebra_iff.mp X.2).antitranspose
  have hC := (isHollowSkewPersymmetric_iff.mp
    (mem_hollowSkewPersymSubmodule_iff.mp (witnessC hn hf).2)).1
  have hgamma_sub : decompGamma hn f X =
      ⟨(witnessC hn hf).1 * (X : Matrix (Fin n) (Fin n) F).antitranspose,
        Matrix.mem_heisenbergSubalgebra_iff.mpr (outerZero_mul hXt hC)⟩ := by
    rw [heisenbergAlgebra_ext_iff (by omega : 2 ≤ n)]
    have hc : ((∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
        (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
            coordCol f j.1 (Matrix.heisenbergRowUnit i.2)) •
        Matrix.heisenbergColUnit i.2 : Matrix.heisenbergSubalgebra n F) :
          Matrix (Fin n) (Fin n) F) =
        ∑ i ∈ (Matrix.heisenbergInteriorFinset n).attach,
          (∑ j ∈ (Matrix.heisenbergInteriorFinset n).attach,
            (X : Matrix (Fin n) (Fin n) F) z0 j.1 *
              coordCol f j.1 (Matrix.heisenbergRowUnit i.2)) •
          Matrix.single i.1 zn (1 : F) := by
      change (Matrix.heisenbergSubalgebra n F).toSubmodule.subtype _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.coe_heisenbergColUnit, zn]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompGamma hn f X).1 z0 i =
        (witnessCMatrix hn f * (X : Matrix (Fin n) (Fin n) F).antitranspose) z0 i
      have hCX : (witnessCMatrix hn f * (X : Matrix (Fin n) (Fin n) F).antitranspose) z0 i = 0 :=
        outerZero_mul_eq_zero hXt hC fun ⟨_, _, h⟩ ↦ by omega
      rw [hCX]
      change ((decompGamma hn f X : Matrix.heisenbergSubalgebra n F).1) z0 i = 0
      rw [decompGamma_apply, hc]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne (fun h ↦
        ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)), mul_zero]
    · have hi' := Matrix.mem_heisenbergInteriorFinset_iff.mp hi
      change (decompGamma hn f X).1 i zn =
        (witnessCMatrix hn f * (X : Matrix (Fin n) (Fin n) F).antitranspose) i zn
      rw [Matrix.mul_apply,
        ← Finset.sum_subset (Finset.subset_univ (Matrix.heisenbergInteriorFinset n))]
      · have hrev : (∑ k ∈ Matrix.heisenbergInteriorFinset n,
            witnessCMatrix hn f i k * (X : Matrix (Fin n) (Fin n) F).antitranspose k zn) =
            ∑ k ∈ Matrix.heisenbergInteriorFinset n,
              witnessCMatrix hn f i (Fin.rev k) *
                (X : Matrix (Fin n) (Fin n) F).antitranspose (Fin.rev k) zn := by
          refine Finset.sum_bij (fun k _ ↦ Fin.rev k)
            (fun _ hk ↦ Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk)
            (fun _ _ _ _ hab ↦ Fin.rev_injective hab)
            (fun k hk ↦ ⟨Fin.rev k, Matrix.rev_mem_heisenbergInteriorFinset_iff.mpr hk,
              Fin.rev_rev k⟩)
            (fun k _ ↦ by rw [Fin.rev_rev])
        rw [hrev, ← Finset.sum_attach (Matrix.heisenbergInteriorFinset n)]
        change ((decompGamma hn f X : Matrix.heisenbergSubalgebra n F).1) i zn = _
        rw [decompGamma_apply, hc]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp only [Matrix.single_apply_same, mul_one]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj' := Matrix.mem_heisenbergInteriorFinset_iff.mp j.2
          have hrevn : Fin.rev zn = z0 := Fin.ext (by simp [Fin.val_rev, z0, zn]; omega)
          simp only [Matrix.antitranspose_apply, Fin.rev_rev, hrevn, witnessCMatrix_def,
            Matrix.of_apply]
          have hcond :
              0 < i.1 ∧ i.1 + 1 < n ∧ 0 < (Fin.rev j.1).1 ∧ (Fin.rev j.1).1 + 1 < n := by
            simp only [Fin.val_rev]; omega
          simp only [hcond, and_self, ↓reduceDIte]
          exact mul_comm ((X : Matrix (Fin n) (Fin n) F) z0 j.1)
            (coordCol f j.1 (Matrix.heisenbergRowUnit hi))
        · intro x _ hx; rw [Matrix.single_apply_of_row_ne (fun h ↦ hx (Subtype.ext h)), mul_zero]
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      · intro k _ hk; rw [Matrix.mem_heisenbergInteriorFinset_iff] at hk
        simp only [witnessCMatrix_def, Matrix.of_apply]
        have hnot : ¬(0 < i.1 ∧ i.1 + 1 < n ∧ 0 < k.1 ∧ k.1 + 1 < n) := by omega
        simp [hnot]
    · change (decompGamma hn f X).1 z0 zn =
        (witnessCMatrix hn f * (X : Matrix (Fin n) (Fin n) F).antitranspose) z0 zn
      have hCX :
          (witnessCMatrix hn f * (X : Matrix (Fin n) (Fin n) F).antitranspose) z0 zn = 0 :=
        outerZero_mul_eq_zero hXt hC fun ⟨h, _, _⟩ ↦ by simp [z0] at h
      rw [hCX]
      change ((decompGamma hn f X : Matrix.heisenbergSubalgebra n F).1) z0 zn = 0
      rw [decompGamma_apply, hc]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Matrix.single_apply_of_row_ne (fun h ↦
        ne_of_gt (Matrix.mem_heisenbergInteriorFinset_iff.mp x.2).1 (congrArg Fin.val h)), mul_zero]
  exact (congrArg Subtype.val hgamma_sub).symm

end IntermediateDecomposition

section MainTheorem

/-- Signed decomposition identity from Section 3 (line 299):
`f(X) = {X, A} - X^\tau * B - C * X^\tau + ζ(X)` for every `F`-linear commuting map `f` on
`ℋ_n(F)` (`3 ≤ n`). -/
theorem apply_eq_signed_witnesses {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f)
    (X : Matrix.heisenbergSubalgebra n F) :
    (f X).1 = Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) (witnessA hn f).1 -
      (X : Matrix (Fin n) (Fin n) F).antitranspose * (witnessB hn hf).1 -
      (witnessC hn hf).1 * (X : Matrix (Fin n) (Fin n) F).antitranspose +
      (witnessZeta hn f X : Matrix.heisenbergSubalgebra n F).1 := by
  have h := congrArg Subtype.val (apply_eq_decompAlpha_sub_beta_sub_gamma_add_zeta hn hf X)
  change (f X).1 = (decompAlpha hn f X).1 - (decompBeta hn f X).1 - (decompGamma hn f X).1 +
    (witnessZeta hn f X : Matrix.heisenbergSubalgebra n F).1 at h
  rw [h, anticommutator_witnessA_eq_decompAlpha hn hf X,
    antiTranspose_mul_witnessB_eq_decompBeta hn hf X,
    witnessC_mul_antiTranspose_eq_decompGamma hn hf X]

/-- Explicit decomposition of `f` as `heisenbergModelMap (witnessA hn f) (-witnessB hn hf)
(-witnessC hn hf) (witnessZeta hn f)` for any `F`-linear commuting map `f` on `ℋ_n(F)`
(`3 ≤ n`). -/
theorem apply_eq_heisenbergModelMap_witnesses {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    f = heisenbergModelMap (witnessA hn f) (-(witnessB hn hf)) (-(witnessC hn hf))
      (witnessZeta hn f) := by
  ext X i j
  have h := congrFun (congrFun (apply_eq_signed_witnesses hn hf X) i) j
  rw [coe_heisenbergModelMap_apply, h]
  simp only [Submodule.coe_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.neg_apply, mul_neg, neg_mul]
  ring

/-- **Theorem 1.2** over an arbitrary commutative ring `F` (`3 ≤ n`): every
`F`-linear commuting map `f` on `ℋ_n(F)` has the form
`f(X) = {X, A} + X^\tau * B + C * X^\tau + ζ(X)` with `A ∈ 𝒞_n(F)`, `B, C ∈ 𝒫_n(F)`, and
`F`-linear (in particular additive) `ζ : ℋ_n(F) →ₗ[F] Z(ℋ_n(F))`. -/
theorem exists_heisenbergModelMap_of_isCommutingMap {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} (hf : NonAssocRing.IsCommutingMap f) :
    ∃ (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
      (ζ : Matrix.heisenbergSubalgebra n F →ₗ[F]
        NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
      f = heisenbergModelMap A B C ζ :=
  ⟨witnessA hn f, -(witnessB hn hf), -(witnessC hn hf), witnessZeta hn f,
    apply_eq_heisenbergModelMap_witnesses hn hf⟩

/-- **Theorem 1.2** over an arbitrary field `F` and `n ≥ 3` (generalizing the
paper's characteristic-zero assumption; see `exists_heisenbergModelMap_of_isCommutingMap` for
arbitrary commutative rings). -/
theorem theorem_1_2_heisenberg_commuting_maps {n : ℕ} {F : Type*} [Field F]
    (hn : 3 ≤ n) {f : Matrix.heisenbergSubalgebra n F →ₗ[F] Matrix.heisenbergSubalgebra n F}
    (hf : NonAssocRing.IsCommutingMap f) :
    ∃ (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
      (ζ : Matrix.heisenbergSubalgebra n F →+
        NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
      ∀ X : Matrix.heisenbergSubalgebra n F,
        (f X : Matrix (Fin n) (Fin n) F) =
          Ring.anticommutator (X : Matrix (Fin n) (Fin n) F) A.1 +
            (X : Matrix (Fin n) (Fin n) F).antitranspose * B.1 +
            C.1 * (X : Matrix (Fin n) (Fin n) F).antitranspose +
            (ζ X).1.1 := by
  rcases exists_heisenbergModelMap_of_isCommutingMap hn hf with ⟨A, B, C, ζ, rfl⟩
  exact ⟨A, B, C, ζ.toAddMonoidHom, fun X ↦ coe_heisenbergModelMap_apply A B C ζ X⟩

/-- Complete characterization of `F`-linear commuting maps on `Matrix.heisenbergSubalgebra n F`
(`3 ≤ n`): `NonAssocRing.IsCommutingMap f` if and only if `f = heisenbergModelMap A B C ζ` for some
`A ∈ 𝒞_n(F)`, `B, C ∈ 𝒫_n(F)`, and `F`-linear `ζ : ℋ_n(F) →ₗ[F] Z(ℋ_n(F))`. -/
theorem isCommutingMap_heisenberg_iff_exists_model {n : ℕ} {F : Type*} [CommRing F] (hn : 3 ≤ n)
    {f : Module.End F (Matrix.heisenbergSubalgebra n F)} :
    NonAssocRing.IsCommutingMap f ↔
      ∃ (A : outerZeroSubmodule n F) (B C : hollowSkewPersymSubmodule n F)
        (ζ : Matrix.heisenbergSubalgebra n F →ₗ[F]
          NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra n F)),
        f = heisenbergModelMap A B C ζ :=
  ⟨exists_heisenbergModelMap_of_isCommutingMap hn, fun ⟨A, B, C, ζ, h⟩ ↦
    h ▸ isCommutingMap_heisenbergModelMap A B C ζ⟩

/-- Dimension `n = 3` collapse to standard form: on the 3-dimensional Heisenberg algebra
`Matrix.heisenbergSubalgebra 3 F`, an `F`-linear map is commuting if and only if it has linear
standard form `f(X) = c • X + μ(X)`. -/
theorem isCommutingMap_heisenberg_three_iff_hasLinearStandardForm {F : Type*} [CommRing F]
    {f : Module.End F (Matrix.heisenbergSubalgebra 3 F)} :
    NonAssocRing.IsCommutingMap f ↔ HasLinearStandardForm f := by
  refine ⟨fun hf ↦ ?_, HasLinearStandardForm.isCommutingMap⟩
  rcases exists_heisenbergModelMap_of_isCommutingMap (by decide : 3 ≤ 3) hf with
    ⟨A, B, C, ζ, rfl⟩
  have hB : B = 0 := by
    have hmem : (B : Matrix (Fin 3) (Fin 3) F) ∈ (⊥ : Submodule F (Matrix (Fin 3) (Fin 3) F)) :=
      hollowSkewPersymSubmodule_three_eq_bot (F := F) ▸ B.2
    exact Subtype.ext ((Submodule.mem_bot F).mp hmem)
  have hC : C = 0 := by
    have hmem : (C : Matrix (Fin 3) (Fin 3) F) ∈ (⊥ : Submodule F (Matrix (Fin 3) (Fin 3) F)) :=
      hollowSkewPersymSubmodule_three_eq_bot (F := F) ▸ C.2
    exact Subtype.ext ((Submodule.mem_bot F).mp hmem)
  subst hB; subst hC
  let c : F := A.1 1 1
  rw [hasLinearStandardForm_iff]
  refine ⟨c, {
    toFun := fun X ↦
      ⟨(ζ X : Matrix.heisenbergSubalgebra 3 F) -
          (c * (X : Matrix (Fin 3) (Fin 3) F) 0 2) •
            Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3),
        (NonUnitalSubalgebra.center F (Matrix.heisenbergSubalgebra 3 F)).sub_mem (ζ X).2
          ((Matrix.mem_center_heisenbergSubalgebra_iff (by decide : 2 ≤ 3)).mpr fun k hk ↦ by
            have hk' := Matrix.mem_heisenbergInteriorFinset_iff.mp hk
            have hk1 : k = 1 := Fin.ext (by simp; omega)
            subst hk1
            simp [Matrix.coe_heisenbergCornerUnit])⟩
    map_add' := fun X Y ↦ Subtype.ext <| by
      change (ζ (X + Y) : Matrix.heisenbergSubalgebra 3 F) -
          (c * (X.1 + Y.1) 0 2) • Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3) =
        ((ζ X : Matrix.heisenbergSubalgebra 3 F) -
            (c * X.1 0 2) • Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3)) +
          ((ζ Y : Matrix.heisenbergSubalgebra 3 F) -
            (c * Y.1 0 2) • Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3))
      simp only [map_add, NonUnitalSubalgebra.coe_add, Matrix.add_apply, mul_add, add_smul]
      abel
    map_smul' := fun r X ↦ Subtype.ext <| by
      change (ζ (r • X) : Matrix.heisenbergSubalgebra 3 F) -
          (c * (r • X.1) 0 2) • Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3) =
        r • ((ζ X : Matrix.heisenbergSubalgebra 3 F) -
          (c * X.1 0 2) • Matrix.heisenbergCornerUnit (by decide : 2 ≤ 3))
      simp only [map_smul, NonUnitalSubalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul,
        smul_sub, smul_smul]
      ring_nf }, fun X ↦ ?_⟩
  rw [heisenbergAlgebra_ext_iff (by decide : 2 ≤ 3)]
  have hA_bd : ∀ i j : Fin 3, (i.1 = 0 ∨ i.1 = 2 ∨ j.1 = 0 ∨ j.1 = 2) → A.1 i j = 0 :=
    fun i j h ↦ (isOuterBoundaryZero_iff.mp (mem_outerZeroSubmodule_iff.mp A.2)) i j (by omega)
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · have hi1 : i = 1 := by
      have := Matrix.mem_heisenbergInteriorFinset_iff.mp hi; fin_cases i <;> simp at this ⊢
    subst hi1
    simp only [coe_heisenbergModelMap_apply, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_smul, LinearMap.coe_mk, AddHom.coe_mk,
      Ring.anticommutator_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, c]
    norm_num
    rw [hA_bd 0 0 (by decide), hA_bd 0 1 (by decide), hA_bd 0 2 (by decide),
      hA_bd 2 1 (by decide)]
    ring
  · have hi1 : i = 1 := by
      have := Matrix.mem_heisenbergInteriorFinset_iff.mp hi; fin_cases i <;> simp at this ⊢
    subst hi1
    simp only [coe_heisenbergModelMap_apply, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_smul, LinearMap.coe_mk, AddHom.coe_mk,
      Ring.anticommutator_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, c]
    norm_num
    rw [hA_bd 0 2 (by decide), hA_bd 1 0 (by decide), hA_bd 1 2 (by decide),
      hA_bd 2 2 (by decide)]
    ring
  · simp only [coe_heisenbergModelMap_apply, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_sub, NonUnitalSubalgebra.coe_smul, LinearMap.coe_mk, AddHom.coe_mk,
      Ring.anticommutator_def, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.coe_heisenbergCornerUnit, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, c]
    norm_num
    rw [hA_bd 0 0 (by decide), hA_bd 0 1 (by decide), hA_bd 0 2 (by decide),
      hA_bd 1 2 (by decide), hA_bd 2 2 (by decide)]
    ring

/-- Failure of standard form (and of Ko–Liu form) in dimension `4 ≤ n` over any nontrivial
commutative ring `F`: there exists an `F`-linear commuting map on `Matrix.heisenbergSubalgebra n F`
that neither has linear standard form nor aligns with the Ko–Liu form. -/
theorem exists_linearCommutingMap_heisenberg_not_standardForm {n : ℕ} {F : Type*} [CommRing F]
    [Nontrivial F] (hn : 4 ≤ n) :
    ∃ f : Module.End F (Matrix.heisenbergSubalgebra n F),
      NonAssocRing.IsCommutingMap f ∧
        ¬HasLinearStandardForm f ∧
        ¬HasLinearHeisenbergKoLiuForm (by omega : 3 ≤ n) f := by
  have hn3 : 3 ≤ n := by omega
  let a : Fin (n - 1) → F := fun k ↦ if k.1 = 0 then 1 else 0
  refine ⟨example22Map hn3 a, isCommutingMap_example22Map hn3 a, ?_, ?_⟩
  · rw [hasLinearStandardForm_example22Map_iff hn3 a]
    intro h
    have h1 := h ⟨1, by omega⟩ (by simp; omega)
    simp [a] at h1
  · rw [hasLinearHeisenbergKoLiuForm_example22Map_iff hn3 a]
    intro h
    have h1 := h ⟨1, by omega⟩ (by simp; omega)
    simp [a] at h1

end MainTheorem

end Papers.arxiv_2511_16638
end
