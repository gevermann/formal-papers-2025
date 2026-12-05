module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Ye and Yisheng Song,
   "Positive Definiteness and Stability of Interval Tensors", arXiv:2509.11540 (v1),
   https://arxiv.org/abs/2509.11540v1. Original paper copyright (c) 2025 Li Ye and Yisheng Song,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.Gershgorin
public import Mathlib.Algebra.Order.Interval.Basic

/-!
# Interval Tensors, Auxiliary Sign Tensors, and Hurwitz Stability Definitions

Core definitions, preliminary spectral lemmas, and algebraic interfaces for Li Ye and Yisheng Song,
"Positive Definiteness and Stability of Interval Tensors", `arXiv:2509.11540v1`.

Real order-`m`, dimension-`n` interval tensors `[\underline{\mathcal{A}}, \overline{\mathcal{A}}]`
are modeled canonically as `IntervalTensor m n := NonemptyInterval (CubicTensor m n ℝ)` under the
entrywise partial order, supporting Mathlib's `SetLike` membership (`A ∈ I`) and interval negation
(`-I`, with `NonemptyInterval.fst_neg` and `NonemptyInterval.snd_neg`). All paper-specific
definitions and theorems reside in `namespace Papers.arxiv_2509_11540`.

## Main declarations

* Carrier, center, radius, membership & negation:
  `Papers.arxiv_2509_11540.IntervalTensor`, `Papers.arxiv_2509_11540.center`,
  `Papers.arxiv_2509_11540.radius`, `Papers.arxiv_2509_11540.radius_nonneg`,
  `Papers.arxiv_2509_11540.fst_eq_center_sub_radius`,
  `Papers.arxiv_2509_11540.snd_eq_center_add_radius`, `Papers.arxiv_2509_11540.ofCenterRadius`,
  `Papers.arxiv_2509_11540.ofCenterRadius_center_radius`, `Papers.arxiv_2509_11540.center_mem`,
  `Papers.arxiv_2509_11540.fst_mem`, `Papers.arxiv_2509_11540.snd_mem`,
  `Papers.arxiv_2509_11540.mem_iff_abs_sub_center_le_radius`, `Papers.arxiv_2509_11540.mem_neg_iff`,
  `Papers.arxiv_2509_11540.center_neg`, `Papers.arxiv_2509_11540.radius_neg`.
* Symmetry & symmetrization of interval tensors:
  `Papers.arxiv_2509_11540.IsSymmetricTensor`,
  `Papers.arxiv_2509_11540.isSymmetricTensor_iff_endpoints`,
  `Papers.arxiv_2509_11540.symmetrizeInterval`, `Papers.arxiv_2509_11540.fst_symmetrizeInterval`,
  `snd_symmetrizeInterval`, `center_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.radius_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isSymmetricTensor_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.symmetrize_mem_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isSymmetricTensor_iff_eq_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isSymmetricTensor_iff_coe_eq_symmetrizeInterval`.
* Interval positive (semi-)definiteness and preliminary spectral lemmas:
  `Papers.arxiv_2509_11540.IsIntervalPosSemidef`, `Papers.arxiv_2509_11540.IsIntervalPosDef`,
  `Papers.arxiv_2509_11540.isPosDef_iff_forall_isHEigenvalue_pos_and_minHEigenvalue_pos`,
  `Papers.arxiv_2509_11540.isPosSemidef_iff_forall_isHEigenvalue_nonneg_and_minHEigenvalue_nonneg`,
  `Papers.arxiv_2509_11540.isPosDef_iff_forall_isZEigenvalue_pos_and_minZEigenvalue_pos`,
  `Papers.arxiv_2509_11540.isPosSemidef_iff_forall_isZEigenvalue_nonneg_and_minZEigenvalue_nonneg`,
  `Papers.arxiv_2509_11540.mem_iUnion_gershgorinClosedBall_of_isComplexEigenvalue`,
  `Papers.arxiv_2509_11540.mem_iUnion_gershgorinDisk_mode_of_isComplexEigenvalue`.
* Sign set `Y`, diagonal matrix `T_z`, sign vector, and auxiliary vertex tensors:
  `Papers.arxiv_2509_11540.signSet`, `Papers.arxiv_2509_11540.signFinset`,
  `Papers.arxiv_2509_11540.signVec`, `Papers.arxiv_2509_11540.signDiag`,
  `Papers.arxiv_2509_11540.allModeMatrixProd_signDiag_apply`, `Papers.arxiv_2509_11540.auxTensor`,
  `Papers.arxiv_2509_11540.auxTensor_mem`, `Papers.arxiv_2509_11540.auxTensor_neg_sign_of_even`,
  `Papers.arxiv_2509_11540.auxTensor_symmetrizeInterval`, `Papers.arxiv_2509_11540.tildeAuxTensor`,
  `Papers.arxiv_2509_11540.tildeAuxTensor_mem`,
  `Papers.arxiv_2509_11540.tildeAuxTensor_neg_sign_of_even`,
  `Papers.arxiv_2509_11540.neg_tildeAuxTensor_eq_auxTensor_neg`.
* Hurwitz stability predicates:
  `Papers.arxiv_2509_11540.IsHurwitzStable`, `Papers.arxiv_2509_11540.IsZHurwitzStable`,
  `IsIntervalHurwitzStable`, `IsIntervalZHurwitzStable`.

## Source correspondence

* `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`):
  - Section 2 preliminaries (interval tensors, center $\mathcal{A}^c$, radius $\Delta$, symmetric
    interval tensors, symmetrization $\mathcal{A}_s^I$, Remark 2.1):
    `Papers.arxiv_2509_11540.IntervalTensor`, `Papers.arxiv_2509_11540.center`,
    `Papers.arxiv_2509_11540.radius`, `Papers.arxiv_2509_11540.ofCenterRadius`,
    `Papers.arxiv_2509_11540.IsSymmetricTensor`, `Papers.arxiv_2509_11540.symmetrizeInterval`,
    `Papers.arxiv_2509_11540.symmetrize_mem_symmetrizeInterval`,
    `Papers.arxiv_2509_11540.isSymmetricTensor_iff_eq_symmetrizeInterval`,
    `Papers.arxiv_2509_11540.isSymmetricTensor_iff_coe_eq_symmetrizeInterval`.
  - Definition 2.1: `CubicTensor.IsPosSemidef`, `CubicTensor.IsPosDef`,
    `Papers.arxiv_2509_11540.IsIntervalPosSemidef`, `Papers.arxiv_2509_11540.IsIntervalPosDef`.
  - Definition 2.2 and Definition 2.3:
    `CubicTensor.IsComplexEigenpair`, `CubicTensor.IsComplexEigenvalue`,
    `CubicTensor.IsHEigenpair`, `CubicTensor.IsHEigenvalue`, `CubicTensor.IsEEigenpair`,
    `CubicTensor.IsEEigenvalue`, `CubicTensor.IsZEigenpair`, `CubicTensor.IsZEigenvalue`.
  - Lemma 2.1:
    `Papers.arxiv_2509_11540.isPosDef_iff_forall_isHEigenvalue_pos_and_minHEigenvalue_pos`,
    `isPosSemidef_iff_forall_isHEigenvalue_nonneg_and_minHEigenvalue_nonneg`,
    `Papers.arxiv_2509_11540.isPosDef_iff_forall_isZEigenvalue_pos_and_minZEigenvalue_pos`,
    `isPosSemidef_iff_forall_isZEigenvalue_nonneg_and_minZEigenvalue_nonneg`.
  - Lemma 2.2:
    `Papers.arxiv_2509_11540.mem_iUnion_gershgorinClosedBall_of_isComplexEigenvalue`,
    `Papers.arxiv_2509_11540.mem_iUnion_gershgorinDisk_mode_of_isComplexEigenvalue`.
  - Section 3 sign set $Y$, diagonal matrix $T_z$, sign vector $\mathrm{sgn}(x)$, and auxiliary
    tensors $\mathcal{A}^z$: `Papers.arxiv_2509_11540.signSet`,
    `Papers.arxiv_2509_11540.signFinset`, `Papers.arxiv_2509_11540.signVec`,
    `Papers.arxiv_2509_11540.signDiag`, `Papers.arxiv_2509_11540.auxTensor`.
  - Section 4 Hurwitz stability and dual auxiliary tensors $\widetilde{\mathcal{A}}^z$:
    `Papers.arxiv_2509_11540.IsHurwitzStable`, `Papers.arxiv_2509_11540.IsZHurwitzStable`,
    `Papers.arxiv_2509_11540.IsIntervalHurwitzStable`,
    `Papers.arxiv_2509_11540.IsIntervalZHurwitzStable`, `Papers.arxiv_2509_11540.tildeAuxTensor`,
    `Papers.arxiv_2509_11540.neg_tildeAuxTensor_eq_auxTensor_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2509_11540

open scoped Matrix
open CubicTensor

/-! ### Section 1: Interval tensor carrier and preliminary spectral lemmas -/

/-- An order-`m`, dimension-`n` real interval tensor `[\underline{A}, \overline{A}]`, modeled
canonically as a nonempty order interval `NonemptyInterval (CubicTensor m n ℝ)` under the entrywise
partial order. -/
abbrev IntervalTensor (m n : ℕ) := NonemptyInterval (CubicTensor m n ℝ)

section SpectralPreliminaries
variable {m n : ℕ}

/-- Bundled H-eigenvalue characterization of positive definiteness for even-order (`2 ≤ m`)
symmetric real cubic tensors in positive dimension (`0 < n`): `A` is positive definite iff all its
H-eigenvalues are strictly positive, which is equivalent to `0 < A.minHEigenvalue`. -/
theorem isPosDef_iff_forall_isHEigenvalue_pos_and_minHEigenvalue_pos
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (A.IsPosDef ↔ ∀ lam : ℝ, A.IsHEigenvalue lam → 0 < lam) ∧
      ((∀ lam : ℝ, A.IsHEigenvalue lam → 0 < lam) ↔ 0 < A.minHEigenvalue) :=
  ⟨isPosDef_iff_forall_isHEigenvalue_pos hm_even hm hn hA,
    (isPosDef_iff_forall_isHEigenvalue_pos hm_even hm hn hA).symm.trans
      (isPosDef_iff_minHEigenvalue_pos hm_even hm hn hA)⟩

/-- Bundled H-eigenvalue characterization of positive semidefiniteness for even-order (`2 ≤ m`)
symmetric real cubic tensors in positive dimension (`0 < n`): `A` is positive semidefinite iff all
its H-eigenvalues are nonnegative, which is equivalent to `0 ≤ A.minHEigenvalue`. -/
theorem isPosSemidef_iff_forall_isHEigenvalue_nonneg_and_minHEigenvalue_nonneg
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (A.IsPosSemidef ↔ ∀ lam : ℝ, A.IsHEigenvalue lam → 0 ≤ lam) ∧
      ((∀ lam : ℝ, A.IsHEigenvalue lam → 0 ≤ lam) ↔ 0 ≤ A.minHEigenvalue) :=
  ⟨isPosSemidef_iff_forall_isHEigenvalue_nonneg hm_even hm hn hA,
    (isPosSemidef_iff_forall_isHEigenvalue_nonneg hm_even hm hn hA).symm.trans
      (isPosSemidef_iff_minHEigenvalue_nonneg hm_even hm hn hA)⟩

/-- Bundled Z-eigenvalue characterization of positive definiteness for even-order (`2 ≤ m`)
symmetric real cubic tensors in positive dimension (`0 < n`): `A` is positive definite iff all its
Z-eigenvalues are strictly positive, which is equivalent to `0 < A.minZEigenvalue`. -/
theorem isPosDef_iff_forall_isZEigenvalue_pos_and_minZEigenvalue_pos
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (A.IsPosDef ↔ ∀ lam : ℝ, A.IsZEigenvalue lam → 0 < lam) ∧
      ((∀ lam : ℝ, A.IsZEigenvalue lam → 0 < lam) ↔ 0 < A.minZEigenvalue) :=
  ⟨isPosDef_iff_forall_isZEigenvalue_pos hm_even hm hn hA,
    (isPosDef_iff_forall_isZEigenvalue_pos hm_even hm hn hA).symm.trans
      (isPosDef_iff_minZEigenvalue_pos hm_even hm hn hA)⟩

/-- Bundled Z-eigenvalue characterization of positive semidefiniteness for even-order (`2 ≤ m`)
symmetric real cubic tensors in positive dimension (`0 < n`): `A` is positive semidefinite iff all
its Z-eigenvalues are nonnegative, which is equivalent to `0 ≤ A.minZEigenvalue`. -/
theorem isPosSemidef_iff_forall_isZEigenvalue_nonneg_and_minZEigenvalue_nonneg
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    (A.IsPosSemidef ↔ ∀ lam : ℝ, A.IsZEigenvalue lam → 0 ≤ lam) ∧
      ((∀ lam : ℝ, A.IsZEigenvalue lam → 0 ≤ lam) ↔ 0 ≤ A.minZEigenvalue) :=
  ⟨isPosSemidef_iff_forall_isZEigenvalue_nonneg hm_even hm hn hA,
    (isPosSemidef_iff_forall_isZEigenvalue_nonneg hm_even hm hn hA).symm.trans
      (isPosSemidef_iff_minZEigenvalue_nonneg hm_even hm hn hA)⟩

/-- Every complex eigenvalue of a real cubic tensor `A` of positive order `0 < m` lies in the union
of the `n` closed Gershgorin disks in `ℂ` centered at the diagonal entries `A (fun _ ↦ i)` with
radii `A.offDiagSliceSum i`. -/
theorem mem_iUnion_gershgorinClosedBall_of_isComplexEigenvalue (hm : 0 < m)
    {A : CubicTensor m n ℝ} {lam : ℂ} (hlam : A.IsComplexEigenvalue lam) :
    lam ∈ ⋃ i : Fin n, Metric.closedBall (A (fun _ ↦ i) : ℂ) (A.offDiagSliceSum i) := by
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_offDiagSliceSum hm hlam
  exact Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩

/-- For a symmetric real cubic tensor `A`, the `i`-th off-diagonal absolute-value slice sum along
any mode `k : Fin m` equals `A.offDiagSliceSum i`. -/
theorem sum_abs_offDiag_mode_eq_offDiagSliceSum {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (k : Fin m) (i : Fin n) :
    (∑ idx : Fin m → Fin n, if idx k = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0) =
      A.offDiagSliceSum i := by
  have hm : 0 < m := k.pos
  let π : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ k
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [offDiagSliceSum_of_pos hm, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hk : (e idx) k = idx ⟨0, hm⟩ := by simp [e, π]
  have hconst : (e idx = fun _ ↦ i) ↔ (idx = fun _ ↦ i) :=
    ⟨fun h ↦ funext fun j ↦ by simpa [e] using congrFun h (π.symm j),
      fun h ↦ funext fun j ↦ by simpa [e] using congrFun h (π j)⟩
  have hcond : ((e idx) k = i ∧ e idx ≠ fun _ ↦ i) ↔ (idx ⟨0, hm⟩ = i ∧ idx ≠ fun _ ↦ i) := by
    rw [hk, ne_eq, ne_eq, hconst]
  simp only [hcond]
  split_ifs
  · exact congrArg abs ((isSymmetric_iff A).mp hA π idx)
  · rfl

/-- Symmetric Gershgorin disk union inclusion along an arbitrary mode `k : Fin m`: for symmetric
`A`, every complex eigenvalue lies in the union of closed disks centered at `A (fun _ ↦ i)` with
mode-`k` off-diagonal absolute-value slice sum radii. -/
theorem mem_iUnion_gershgorinDisk_mode_of_isComplexEigenvalue
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (k : Fin m) {lam : ℂ}
    (hlam : A.IsComplexEigenvalue lam) :
    lam ∈ ⋃ i : Fin n, Metric.closedBall (A (fun _ ↦ i) : ℂ)
      (∑ idx : Fin m → Fin n, if idx k = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0) := by
  simp_rw [sum_abs_offDiag_mode_eq_offDiagSliceSum hA k]
  exact mem_iUnion_gershgorinClosedBall_of_isComplexEigenvalue k.pos hlam

end SpectralPreliminaries

/-! ### Section 2: Sign set `Y`, sign vector, and diagonal sign matrix `T_z` -/

section SignSet
variable {m n : ℕ}

/-- The sign hypercube `Y = {z : Fin n → ℝ | ∀ j, |z j| = 1}` of `±1`-valued vectors in `ℝⁿ`. -/
def signSet (n : ℕ) : Set (Fin n → ℝ) := {z | ∀ j : Fin n, |z j| = 1}
theorem signSet_def (n : ℕ) : signSet n = {z : Fin n → ℝ | ∀ j : Fin n, |z j| = 1} := rfl
@[simp, grind =] theorem mem_signSet_iff {z : Fin n → ℝ} :
    z ∈ signSet n ↔ ∀ j : Fin n, |z j| = 1 := Iff.rfl

/-- A vector belongs to `signSet n` iff every coordinate is `1` or `-1`. -/
theorem mem_signSet_iff_eq_one_or_neg_one {z : Fin n → ℝ} :
    z ∈ signSet n ↔ ∀ j : Fin n, z j = 1 ∨ z j = -1 := by
  simp only [mem_signSet_iff, abs_eq (zero_le_one' ℝ)]

/-- The all-ones vector `(1, …, 1)` belongs to `signSet n`. -/
theorem ones_mem_signSet (n : ℕ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ signSet n := fun _ ↦ abs_one

/-- `signSet n` is nonempty for every dimension `n`. -/
theorem nonempty_signSet (n : ℕ) : (signSet n).Nonempty := ⟨fun _ ↦ 1, ones_mem_signSet n⟩

/-- `signSet n` is closed under negation. -/
theorem neg_mem_signSet {z : Fin n → ℝ} (hz : z ∈ signSet n) : -z ∈ signSet n :=
  fun j ↦ by simp only [Pi.neg_apply, abs_neg, hz j]

/-- Negation invariance of membership in `signSet n`. -/
theorem neg_mem_signSet_iff {z : Fin n → ℝ} : -z ∈ signSet n ↔ z ∈ signSet n :=
  ⟨fun h ↦ neg_neg z ▸ neg_mem_signSet h, neg_mem_signSet⟩

/-- Every coordinate of `z ∈ signSet n` squares to `1`. -/
theorem mul_self_of_mem_signSet {z : Fin n → ℝ} (hz : z ∈ signSet n) (j : Fin n) :
    z j * z j = 1 := by rw [← abs_mul_abs_self, hz j, mul_one]

/-- For `z ∈ signSet n` and any multi-index `idx : Fin m → Fin n`, `|∏ k, z (idx k)| = 1`. -/
theorem abs_prod_eq_one_of_mem_signSet {z : Fin n → ℝ} (hz : z ∈ signSet n)
    (idx : Fin m → Fin n) : |∏ k : Fin m, z (idx k)| = 1 := by
  rw [Finset.abs_prod]; exact Finset.prod_eq_one fun k _ ↦ hz (idx k)

/-- For `z ∈ signSet n` and any multi-index `idx : Fin m → Fin n`, `∏ k, z (idx k)` is `1` or
`-1`. -/
theorem prod_mem_one_or_neg_one_of_mem_signSet {z : Fin n → ℝ} (hz : z ∈ signSet n)
    (idx : Fin m → Fin n) :
    (∏ k : Fin m, z (idx k)) = 1 ∨ (∏ k : Fin m, z (idx k)) = -1 :=
  (abs_eq (zero_le_one' ℝ)).mp (abs_prod_eq_one_of_mem_signSet hz idx)

/-- Finite set enumerating all `2 ^ n` sign vectors in `signSet n`. -/
noncomputable def signFinset (n : ℕ) : Finset (Fin n → ℝ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.cons (1 : ℝ) {-1} (by norm_num)
theorem signFinset_def (n : ℕ) :
    signFinset n = Fintype.piFinset fun _ : Fin n ↦ Finset.cons (1 : ℝ) {-1} (by norm_num) := rfl
@[simp, grind =] theorem mem_signFinset_iff {z : Fin n → ℝ} :
    z ∈ signFinset n ↔ z ∈ signSet n := by
  rw [signFinset_def, Fintype.mem_piFinset, mem_signSet_iff_eq_one_or_neg_one]
  simp only [Finset.mem_cons, Finset.mem_singleton]

/-- Coercing `signFinset n` to a `Set` recovers `signSet n`. -/
@[simp, norm_cast] theorem coe_signFinset (n : ℕ) :
    (signFinset n : Set (Fin n → ℝ)) = signSet n := by
  ext z; simp only [Finset.mem_coe, mem_signFinset_iff]

/-- The cardinality of `signFinset n` is `2 ^ n`. -/
@[simp] theorem card_signFinset (n : ℕ) : (signFinset n).card = 2 ^ n := by
  rw [signFinset_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_cons,
    Finset.card_singleton, Finset.card_univ, Fintype.card_fin]

/-- `signFinset n` is nonempty for every dimension `n`. -/
theorem nonempty_signFinset (n : ℕ) : (signFinset n).Nonempty :=
  ⟨fun _ ↦ 1, mem_signFinset_iff.mpr (ones_mem_signSet n)⟩

/-- `signSet n` is finite. -/
theorem finite_signSet (n : ℕ) : (signSet n).Finite := by
  rw [← coe_signFinset]; exact (signFinset n).finite_toSet

/-- Entrywise sign vector `fun i ↦ if 0 ≤ x i then 1 else -1` associated with `x : Fin n → ℝ`. -/
noncomputable def signVec (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ if 0 ≤ x i then 1 else -1
theorem signVec_def (x : Fin n → ℝ) : signVec x = fun i ↦ if 0 ≤ x i then 1 else -1 := rfl
@[simp, grind =] theorem signVec_apply (x : Fin n → ℝ) (i : Fin n) :
    signVec x i = if 0 ≤ x i then 1 else -1 := rfl

/-- For every vector `x : Fin n → ℝ`, `signVec x` belongs to `signSet n`. -/
theorem signVec_mem_signSet (x : Fin n → ℝ) : signVec x ∈ signSet n := by
  intro i; rw [signVec_apply]; split_ifs <;> simp

/-- For every vector `x : Fin n → ℝ`, `signVec x` belongs to `signFinset n`. -/
theorem signVec_mem_signFinset (x : Fin n → ℝ) : signVec x ∈ signFinset n :=
  mem_signFinset_iff.mpr (signVec_mem_signSet x)

/-- Multiplying `signVec x i` by `x i` yields `|x i|`. -/
theorem signVec_mul_self (x : Fin n → ℝ) (i : Fin n) : signVec x i * x i = |x i| := by
  rw [signVec_apply]; split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [neg_one_mul, abs_of_neg h]

/-- Multiplying `x i` by `signVec x i` yields `|x i|`. -/
theorem mul_signVec_self (x : Fin n → ℝ) (i : Fin n) : x i * signVec x i = |x i| := by
  rw [mul_comm, signVec_mul_self]

/-- Multiplying the modewise product of `signVec x` by the modewise product of `x` yields the
modewise product of `|x|`. -/
theorem prod_signVec_mul_prod (x : Fin n → ℝ) (idx : Fin m → Fin n) :
    (∏ k : Fin m, signVec x (idx k)) * (∏ k : Fin m, x (idx k)) = ∏ k : Fin m, |x (idx k)| := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ signVec_mul_self x (idx k)

/-- The `n × n` diagonal matrix `T_z = Matrix.diagonal z` with diagonal entries `z`. -/
def signDiag (z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal z
theorem signDiag_def (z : Fin n → ℝ) : signDiag z = Matrix.diagonal z := rfl
@[simp, grind =] theorem signDiag_apply (z : Fin n → ℝ) (i j : Fin n) :
    signDiag z i j = if i = j then z i else 0 := rfl
@[simp] theorem signDiag_transpose (z : Fin n → ℝ) : (signDiag z)ᵀ = signDiag z :=
  Matrix.diagonal_transpose z
@[simp] theorem signDiag_neg (z : Fin n → ℝ) : signDiag (-z) = -signDiag z :=
  (Matrix.diagonal_neg z).symm

/-- For `z ∈ signSet n`, `signDiag z` is involutory (`signDiag z * signDiag z = 1`). -/
theorem signDiag_mul_self_of_mem_signSet {z : Fin n → ℝ} (hz : z ∈ signSet n) :
    signDiag z * signDiag z = 1 := by
  rw [signDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j; exact mul_self_of_mem_signSet hz j

/-- Simultaneous all-mode multiplication of `A` by `signDiag z` scales entry `idx` by
`∏ k, z (idx k)`. -/
theorem allModeMatrixProd_signDiag_apply (A : CubicTensor m n ℝ)
    (z : Fin n → ℝ) (idx : Fin m → Fin n) :
    (A.allModeMatrixProd (signDiag z)) idx = A idx * ∏ k : Fin m, z (idx k) := by
  rw [allModeMatrixProd_apply, Finset.sum_eq_single idx]
  · congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp [signDiag_apply]
  · intro jdx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [signDiag_apply, hk]), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

/-- For even order `m`, negating `z` leaves `A.allModeMatrixProd (signDiag z)` unchanged. -/
theorem allModeMatrixProd_signDiag_neg_of_even (hm : Even m) (A : CubicTensor m n ℝ)
    (z : Fin n → ℝ) :
    A.allModeMatrixProd (signDiag (-z)) = A.allModeMatrixProd (signDiag z) := by
  funext idx
  simp only [allModeMatrixProd_signDiag_apply, Pi.neg_apply]
  simp_rw [← neg_one_mul (a := z _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hm.neg_one_pow, one_mul]

/-- For odd order `m`, negating `z` negates `A.allModeMatrixProd (signDiag z)`. -/
theorem allModeMatrixProd_signDiag_neg_of_odd (hm : Odd m) (A : CubicTensor m n ℝ)
    (z : Fin n → ℝ) :
    A.allModeMatrixProd (signDiag (-z)) = -A.allModeMatrixProd (signDiag z) := by
  funext idx
  simp only [Pi.neg_apply, allModeMatrixProd_signDiag_apply]
  simp_rw [← neg_one_mul (a := z _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hm.neg_one_pow]
  ring

end SignSet

/-! ### Section 3: Hurwitz stability of real cubic tensors -/

section HurwitzTensor
variable {m n : ℕ}

/-- A real cubic tensor `A` is Hurwitz stable if every complex E-eigenvalue of `A` has strictly
negative real part (`lam.re < 0`). -/
def IsHurwitzStable (A : CubicTensor m n ℝ) : Prop :=
  ∀ lam : ℂ, A.IsEEigenvalue lam → lam.re < 0
theorem isHurwitzStable_def (A : CubicTensor m n ℝ) :
    IsHurwitzStable A = (∀ lam : ℂ, A.IsEEigenvalue lam → lam.re < 0) := rfl
@[simp, grind =] theorem isHurwitzStable_iff (A : CubicTensor m n ℝ) :
    IsHurwitzStable A ↔ ∀ lam : ℂ, A.IsEEigenvalue lam → lam.re < 0 := Iff.rfl

/-- A real cubic tensor `A` is Z-Hurwitz stable if every real Z-eigenvalue of `A` is strictly
negative (`lam < 0`). -/
def IsZHurwitzStable (A : CubicTensor m n ℝ) : Prop :=
  ∀ lam : ℝ, A.IsZEigenvalue lam → lam < 0
theorem isZHurwitzStable_def (A : CubicTensor m n ℝ) :
    IsZHurwitzStable A = (∀ lam : ℝ, A.IsZEigenvalue lam → lam < 0) := rfl
@[simp, grind =] theorem isZHurwitzStable_iff (A : CubicTensor m n ℝ) :
    IsZHurwitzStable A ↔ ∀ lam : ℝ, A.IsZEigenvalue lam → lam < 0 := Iff.rfl

/-- Every Hurwitz stable cubic tensor is Z-Hurwitz stable, since real Z-eigenvalues embed into
complex E-eigenvalues. -/
theorem IsHurwitzStable.isZHurwitzStable {A : CubicTensor m n ℝ} (hA : IsHurwitzStable A) :
    IsZHurwitzStable A := fun lam hlam ↦ by
  simpa only [Complex.ofReal_re] using hA (lam : ℂ) hlam.isEEigenvalue

/-- For an even-order (`2 ≤ m`) symmetric real cubic tensor in positive dimension (`0 < n`),
`A` is Z-Hurwitz stable iff `-A` is positive definite. -/
theorem isZHurwitzStable_iff_isPosDef_neg (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    IsZHurwitzStable A ↔ (-A).IsPosDef := by
  rw [isZHurwitzStable_iff,
    isPosDef_iff_forall_isZEigenvalue_pos hm_even hm hn (isSymmetric_neg hA)]
  simp only [isZEigenvalue_neg_iff]
  exact ⟨fun h lam hlam ↦ neg_lt_zero.mp (h (-lam) hlam),
    fun h lam hlam ↦ neg_pos.mp (h (-lam) (by simpa only [neg_neg] using hlam))⟩

/-- For an even-order (`2 ≤ m`) symmetric real cubic tensor in positive dimension (`0 < n`),
`A` is Z-Hurwitz stable iff `A.maxZEigenvalue < 0`. -/
theorem isZHurwitzStable_iff_maxZEigenvalue_neg (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    IsZHurwitzStable A ↔ A.maxZEigenvalue < 0 := by
  rw [isZHurwitzStable_iff_isPosDef_neg hm_even hm hn hA,
    isPosDef_iff_minZEigenvalue_pos hm_even hm hn (isSymmetric_neg hA), minZEigenvalue_neg,
    neg_pos]

end HurwitzTensor

/-! ### Section 4: Center, radius, membership, and negation of interval tensors -/

section CenterRadius
variable {m n : ℕ}

/-- Center tensor `(1 / 2) • (I.fst + I.snd)` of an interval tensor `I`. -/
noncomputable def center (I : IntervalTensor m n) : CubicTensor m n ℝ :=
  (2 : ℝ)⁻¹ • (I.fst + I.snd)
theorem center_def (I : IntervalTensor m n) : center I = (2 : ℝ)⁻¹ • (I.fst + I.snd) := rfl
@[simp, grind =] theorem center_apply (I : IntervalTensor m n) (idx : Fin m → Fin n) :
    center I idx = (2 : ℝ)⁻¹ * (I.fst idx + I.snd idx) := rfl

/-- Nonnegative radius tensor `(1 / 2) • (I.snd - I.fst)` of an interval tensor `I`. -/
noncomputable def radius (I : IntervalTensor m n) : CubicTensor m n ℝ :=
  (2 : ℝ)⁻¹ • (I.snd - I.fst)
theorem radius_def (I : IntervalTensor m n) : radius I = (2 : ℝ)⁻¹ • (I.snd - I.fst) := rfl
@[simp, grind =] theorem radius_apply (I : IntervalTensor m n) (idx : Fin m → Fin n) :
    radius I idx = (2 : ℝ)⁻¹ * (I.snd idx - I.fst idx) := rfl

/-- Every entry of the radius tensor `radius I` is nonnegative. -/
theorem radius_apply_nonneg (I : IntervalTensor m n) (idx : Fin m → Fin n) :
    0 ≤ radius I idx := by
  rw [radius_apply]; have hle : I.fst idx ≤ I.snd idx := I.fst_le_snd idx; linarith

/-- The radius tensor `radius I` is entrywise nonnegative (`0 ≤ radius I`). -/
theorem radius_nonneg (I : IntervalTensor m n) : 0 ≤ radius I := radius_apply_nonneg I

/-- Lower endpoint decomposition `I.fst = center I - radius I`. -/
theorem fst_eq_center_sub_radius (I : IntervalTensor m n) : I.fst = center I - radius I := by
  funext idx; simp only [Pi.sub_apply, center_apply, radius_apply]; ring

/-- Upper endpoint decomposition `I.snd = center I + radius I`. -/
theorem snd_eq_center_add_radius (I : IntervalTensor m n) : I.snd = center I + radius I := by
  funext idx; simp only [Pi.add_apply, center_apply, radius_apply]; ring

/-- Construct the interval tensor `[Ac - Δ, Ac + Δ]` from center `Ac` and nonnegative radius
`Δ`. -/
def ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) : IntervalTensor m n :=
  ⟨(Ac - Δ, Ac + Δ), fun idx ↦ by
    have h : 0 ≤ Δ idx := hΔ idx
    simp only [Pi.sub_apply, Pi.add_apply]; linarith⟩

theorem ofCenterRadius_def (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    ofCenterRadius Ac Δ hΔ =
      ⟨(Ac - Δ, Ac + Δ), fun idx ↦ by
        have h : 0 ≤ Δ idx := hΔ idx
        simp only [Pi.sub_apply, Pi.add_apply]; linarith⟩ := rfl

@[simp, grind =] theorem fst_ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    (ofCenterRadius Ac Δ hΔ).fst = Ac - Δ := rfl
@[simp, grind =] theorem snd_ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    (ofCenterRadius Ac Δ hΔ).snd = Ac + Δ := rfl

@[simp, grind =] theorem center_ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    center (ofCenterRadius Ac Δ hΔ) = Ac := by
  funext idx
  simp only [center_apply, fst_ofCenterRadius, snd_ofCenterRadius, Pi.sub_apply, Pi.add_apply]
  ring

@[simp, grind =] theorem radius_ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    radius (ofCenterRadius Ac Δ hΔ) = Δ := by
  funext idx
  simp only [radius_apply, fst_ofCenterRadius, snd_ofCenterRadius, Pi.sub_apply, Pi.add_apply]
  ring

/-- Reconstructing an interval tensor from its own center and radius yields `I`. -/
@[simp] theorem ofCenterRadius_center_radius (I : IntervalTensor m n) :
    ofCenterRadius (center I) (radius I) (radius_nonneg I) = I :=
  NonemptyInterval.ext
    (Prod.ext (fst_eq_center_sub_radius I).symm (snd_eq_center_add_radius I).symm)

/-- The lower endpoint `I.fst` belongs to `I`. -/
theorem fst_mem (I : IntervalTensor m n) : I.fst ∈ I := ⟨le_rfl, I.fst_le_snd⟩

/-- The upper endpoint `I.snd` belongs to `I`. -/
theorem snd_mem (I : IntervalTensor m n) : I.snd ∈ I := ⟨I.fst_le_snd, le_rfl⟩

/-- The center tensor `center I` belongs to `I`. -/
theorem center_mem (I : IntervalTensor m n) : center I ∈ I := by
  rw [NonemptyInterval.mem_def]
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;>
    { have hle : I.fst idx ≤ I.snd idx := I.fst_le_snd idx; rw [center_apply]; linarith }

/-- Entrywise characterization of membership in an interval tensor `I`: `A ∈ I` iff
`|A idx - center I idx| ≤ radius I idx` for every multi-index `idx`. -/
theorem mem_iff_abs_sub_center_le_radius {I : IntervalTensor m n} {A : CubicTensor m n ℝ} :
    A ∈ I ↔ ∀ idx : Fin m → Fin n, |A idx - center I idx| ≤ radius I idx := by
  rw [NonemptyInterval.mem_def]
  constructor
  · rintro ⟨h1, h2⟩ idx
    have hl : I.fst idx ≤ A idx := h1 idx
    have hu : A idx ≤ I.snd idx := h2 idx
    rw [fst_eq_center_sub_radius, Pi.sub_apply] at hl
    rw [snd_eq_center_add_radius, Pi.add_apply] at hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · have hi := abs_le.mp (h idx); rw [fst_eq_center_sub_radius, Pi.sub_apply]; linarith
    · have hi := abs_le.mp (h idx); rw [snd_eq_center_add_radius, Pi.add_apply]; linarith

/-- Entrywise membership criterion for `ofCenterRadius Ac Δ hΔ`. -/
theorem mem_ofCenterRadius_iff {Ac Δ A : CubicTensor m n ℝ} {hΔ : 0 ≤ Δ} :
    A ∈ ofCenterRadius Ac Δ hΔ ↔ ∀ idx : Fin m → Fin n, |A idx - Ac idx| ≤ Δ idx := by
  rw [mem_iff_abs_sub_center_le_radius, center_ofCenterRadius, radius_ofCenterRadius]

/-- Membership in the negated interval tensor `-I`: `A ∈ -I ↔ -A ∈ I`. -/
@[simp, grind =] theorem mem_neg_iff {I : IntervalTensor m n} {A : CubicTensor m n ℝ} :
    A ∈ -I ↔ -A ∈ I := by
  rw [NonemptyInterval.mem_def, NonemptyInterval.mem_def, NonemptyInterval.fst_neg,
    NonemptyInterval.snd_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_neg.mp h2, neg_le.mp h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨neg_le.mpr h2, le_neg.mpr h1⟩⟩

/-- Center of the negated interval tensor: `center (-I) = -center I`. -/
@[simp, grind =] theorem center_neg (I : IntervalTensor m n) : center (-I) = -center I := by
  funext idx
  simp only [center_apply, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg, Pi.neg_apply]
  ring

/-- Radius of the negated interval tensor: `radius (-I) = radius I`. -/
@[simp, grind =] theorem radius_neg (I : IntervalTensor m n) : radius (-I) = radius I := by
  funext idx
  simp only [radius_apply, NonemptyInterval.fst_neg, NonemptyInterval.snd_neg, Pi.neg_apply]
  ring

/-- Negating `ofCenterRadius Ac Δ hΔ` negates the center and preserves the radius. -/
@[simp] theorem neg_ofCenterRadius (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    -(ofCenterRadius Ac Δ hΔ) = ofCenterRadius (-Ac) Δ hΔ := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_) <;>
    { funext idx
      simp only [NonemptyInterval.fst_neg, NonemptyInterval.snd_neg, fst_ofCenterRadius,
        snd_ofCenterRadius, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
      ring }

end CenterRadius

/-! ### Section 5: Symmetry and symmetrization of interval tensors -/

section Symmetry
variable {m n : ℕ}

/-- An interval tensor `I` is symmetric if both `center I` and `radius I` are symmetric cubic
tensors. -/
def IsSymmetricTensor (I : IntervalTensor m n) : Prop :=
  (center I).IsSymmetric ∧ (radius I).IsSymmetric
theorem isSymmetricTensor_def (I : IntervalTensor m n) :
    IsSymmetricTensor I = ((center I).IsSymmetric ∧ (radius I).IsSymmetric) := rfl
@[simp, grind =] theorem isSymmetricTensor_iff (I : IntervalTensor m n) :
    IsSymmetricTensor I ↔ (center I).IsSymmetric ∧ (radius I).IsSymmetric := Iff.rfl

/-- The center of a symmetric interval tensor is symmetric. -/
theorem IsSymmetricTensor.isSymmetric_center {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) : (center I).IsSymmetric := hI.1

/-- The radius of a symmetric interval tensor is symmetric. -/
theorem IsSymmetricTensor.isSymmetric_radius {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) : (radius I).IsSymmetric := hI.2

/-- An interval tensor is symmetric iff both its lower and upper endpoints are symmetric cubic
tensors. -/
theorem isSymmetricTensor_iff_endpoints (I : IntervalTensor m n) :
    IsSymmetricTensor I ↔ I.fst.IsSymmetric ∧ I.snd.IsSymmetric := by
  rw [isSymmetricTensor_iff]
  constructor
  · rintro ⟨hc, hr⟩
    rw [fst_eq_center_sub_radius I, snd_eq_center_add_radius I]
    exact ⟨isSymmetric_sub hc hr, isSymmetric_add hc hr⟩
  · rintro ⟨hf, hs⟩
    rw [center_def, radius_def]
    exact ⟨isSymmetric_smul _ (isSymmetric_add hf hs),
      isSymmetric_smul _ (isSymmetric_sub hs hf)⟩

/-- The lower endpoint of a symmetric interval tensor is symmetric. -/
theorem IsSymmetricTensor.isSymmetric_fst {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) : I.fst.IsSymmetric := ((isSymmetricTensor_iff_endpoints I).mp hI).1

/-- The upper endpoint of a symmetric interval tensor is symmetric. -/
theorem IsSymmetricTensor.isSymmetric_snd {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) : I.snd.IsSymmetric := ((isSymmetricTensor_iff_endpoints I).mp hI).2

/-- Negating a symmetric interval tensor preserves symmetry. -/
theorem IsSymmetricTensor.neg {I : IntervalTensor m n} (hI : IsSymmetricTensor I) :
    IsSymmetricTensor (-I) := by
  rw [isSymmetricTensor_iff, center_neg, radius_neg]; exact ⟨isSymmetric_neg hI.1, hI.2⟩

/-- Symmetry of `-I` is equivalent to symmetry of `I`. -/
theorem isSymmetricTensor_neg_iff (I : IntervalTensor m n) :
    IsSymmetricTensor (-I) ↔ IsSymmetricTensor I :=
  ⟨fun h ↦ neg_neg I ▸ h.neg, IsSymmetricTensor.neg⟩

/-- `ofCenterRadius Ac Δ hΔ` is symmetric iff both `Ac` and `Δ` are symmetric. -/
theorem isSymmetricTensor_ofCenterRadius_iff (Ac Δ : CubicTensor m n ℝ) (hΔ : 0 ≤ Δ) :
    IsSymmetricTensor (ofCenterRadius Ac Δ hΔ) ↔ Ac.IsSymmetric ∧ Δ.IsSymmetric := by
  rw [isSymmetricTensor_iff, center_ofCenterRadius, radius_ofCenterRadius]

/-- Associated symmetric interval tensor `[(center I).symmetrize - (radius I).symmetrize,
(center I).symmetrize + (radius I).symmetrize]` of an interval tensor `I`. -/
noncomputable def symmetrizeInterval (I : IntervalTensor m n) : IntervalTensor m n :=
  ofCenterRadius (center I).symmetrize (radius I).symmetrize
    (by simpa only [symmetrize_zero] using symmetrize_mono (radius_nonneg I))

theorem symmetrizeInterval_def (I : IntervalTensor m n) :
    symmetrizeInterval I =
      ofCenterRadius (center I).symmetrize (radius I).symmetrize
        (by simpa only [symmetrize_zero] using symmetrize_mono (radius_nonneg I)) := rfl

/-- The lower endpoint of `symmetrizeInterval I` equals `I.fst.symmetrize`. -/
@[simp, grind =] theorem fst_symmetrizeInterval (I : IntervalTensor m n) :
    (symmetrizeInterval I).fst = I.fst.symmetrize := by
  rw [symmetrizeInterval_def, fst_ofCenterRadius, ← symmetrize_sub, ← fst_eq_center_sub_radius]

/-- The upper endpoint of `symmetrizeInterval I` equals `I.snd.symmetrize`. -/
@[simp, grind =] theorem snd_symmetrizeInterval (I : IntervalTensor m n) :
    (symmetrizeInterval I).snd = I.snd.symmetrize := by
  rw [symmetrizeInterval_def, snd_ofCenterRadius, ← symmetrize_add, ← snd_eq_center_add_radius]

/-- The center of `symmetrizeInterval I` equals `(center I).symmetrize`. -/
@[simp, grind =] theorem center_symmetrizeInterval (I : IntervalTensor m n) :
    center (symmetrizeInterval I) = (center I).symmetrize := by
  rw [symmetrizeInterval_def, center_ofCenterRadius]

/-- The radius of `symmetrizeInterval I` equals `(radius I).symmetrize`. -/
@[simp, grind =] theorem radius_symmetrizeInterval (I : IntervalTensor m n) :
    radius (symmetrizeInterval I) = (radius I).symmetrize := by
  rw [symmetrizeInterval_def, radius_ofCenterRadius]

/-- For every interval tensor `I`, `symmetrizeInterval I` is symmetric. -/
theorem isSymmetricTensor_symmetrizeInterval (I : IntervalTensor m n) :
    IsSymmetricTensor (symmetrizeInterval I) := by
  rw [isSymmetricTensor_iff, center_symmetrizeInterval, radius_symmetrizeInterval]
  exact ⟨isSymmetric_symmetrize (center I), isSymmetric_symmetrize (radius I)⟩

/-- If `A ∈ I`, then its symmetrization `A.symmetrize` belongs to `symmetrizeInterval I`. -/
theorem symmetrize_mem_symmetrizeInterval {I : IntervalTensor m n} {A : CubicTensor m n ℝ}
    (hA : A ∈ I) : A.symmetrize ∈ symmetrizeInterval I := by
  rw [NonemptyInterval.mem_def, fst_symmetrizeInterval, snd_symmetrizeInterval]
  exact ⟨symmetrize_mono hA.1, symmetrize_mono hA.2⟩

/-- Symmetrizing an already-symmetric interval tensor leaves it unchanged. -/
theorem IsSymmetricTensor.symmetrizeInterval_eq {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) : symmetrizeInterval I = I := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_)
  · rw [fst_symmetrizeInterval, hI.isSymmetric_fst.symmetrize_eq]
  · rw [snd_symmetrizeInterval, hI.isSymmetric_snd.symmetrize_eq]

@[simp] theorem symmetrizeInterval_idem (I : IntervalTensor m n) :
    symmetrizeInterval (symmetrizeInterval I) = symmetrizeInterval I :=
  (isSymmetricTensor_symmetrizeInterval I).symmetrizeInterval_eq

/-- An interval tensor `I` is symmetric iff `I = symmetrizeInterval I`. -/
theorem isSymmetricTensor_iff_eq_symmetrizeInterval (I : IntervalTensor m n) :
    IsSymmetricTensor I ↔ I = symmetrizeInterval I :=
  ⟨fun hI ↦ hI.symmetrizeInterval_eq.symm, fun h ↦ h ▸ isSymmetricTensor_symmetrizeInterval I⟩

/-- An interval tensor `I` is symmetric iff `I` and `symmetrizeInterval I` coincide as sets of
cubic tensors. -/
theorem isSymmetricTensor_iff_coe_eq_symmetrizeInterval (I : IntervalTensor m n) :
    IsSymmetricTensor I ↔
      (I : Set (CubicTensor m n ℝ)) = (symmetrizeInterval I : Set (CubicTensor m n ℝ)) := by
  rw [SetLike.coe_set_eq, isSymmetricTensor_iff_eq_symmetrizeInterval]

/-- Symmetrization of interval tensors commutes with interval negation. -/
theorem symmetrizeInterval_neg (I : IntervalTensor m n) :
    symmetrizeInterval (-I) = -symmetrizeInterval I := by
  refine NonemptyInterval.ext (Prod.ext ?_ ?_)
  · rw [fst_symmetrizeInterval, NonemptyInterval.fst_neg, NonemptyInterval.fst_neg,
      snd_symmetrizeInterval, symmetrize_neg]
  · rw [snd_symmetrizeInterval, NonemptyInterval.snd_neg, NonemptyInterval.snd_neg,
      fst_symmetrizeInterval, symmetrize_neg]

end Symmetry

/-! ### Section 6: Interval positive (semi-)definiteness and Hurwitz stability -/

section IntervalPredicates
variable {m n : ℕ}

/-- An interval tensor `I` is positive semidefinite if every `A ∈ I` is positive semidefinite. -/
def IsIntervalPosSemidef (I : IntervalTensor m n) : Prop := ∀ A ∈ I, A.IsPosSemidef
theorem isIntervalPosSemidef_def (I : IntervalTensor m n) :
    IsIntervalPosSemidef I = (∀ A ∈ I, A.IsPosSemidef) := rfl
@[simp, grind =] theorem isIntervalPosSemidef_iff (I : IntervalTensor m n) :
    IsIntervalPosSemidef I ↔ ∀ A ∈ I, A.IsPosSemidef := Iff.rfl

/-- An interval tensor `I` is positive definite if every `A ∈ I` is positive definite. -/
def IsIntervalPosDef (I : IntervalTensor m n) : Prop := ∀ A ∈ I, A.IsPosDef
theorem isIntervalPosDef_def (I : IntervalTensor m n) :
    IsIntervalPosDef I = (∀ A ∈ I, A.IsPosDef) := rfl
@[simp, grind =] theorem isIntervalPosDef_iff (I : IntervalTensor m n) :
    IsIntervalPosDef I ↔ ∀ A ∈ I, A.IsPosDef := Iff.rfl

/-- Every positive definite interval tensor of positive order `0 < m` is positive semidefinite. -/
theorem IsIntervalPosDef.isIntervalPosSemidef (hm : 0 < m) {I : IntervalTensor m n}
    (hI : IsIntervalPosDef I) : IsIntervalPosSemidef I := fun A hA ↦ (hI A hA).isPosSemidef hm

/-- Sub-intervals of a positive semidefinite interval tensor are positive semidefinite. -/
theorem IsIntervalPosSemidef.mono {I J : IntervalTensor m n} (hJI : J ≤ I)
    (hI : IsIntervalPosSemidef I) : IsIntervalPosSemidef J :=
  fun A hA ↦ hI A (NonemptyInterval.coe_subset_coe.mpr hJI hA)

/-- Sub-intervals of a positive definite interval tensor are positive definite. -/
theorem IsIntervalPosDef.mono {I J : IntervalTensor m n} (hJI : J ≤ I)
    (hI : IsIntervalPosDef I) : IsIntervalPosDef J :=
  fun A hA ↦ hI A (NonemptyInterval.coe_subset_coe.mpr hJI hA)

/-- A singleton interval tensor `pure A` is positive semidefinite iff `A` is positive
semidefinite. -/
theorem isIntervalPosSemidef_pure_iff (A : CubicTensor m n ℝ) :
    IsIntervalPosSemidef (NonemptyInterval.pure A) ↔ A.IsPosSemidef := by
  simp only [isIntervalPosSemidef_iff, NonemptyInterval.mem_pure, forall_eq]

/-- A singleton interval tensor `pure A` is positive definite iff `A` is positive definite. -/
theorem isIntervalPosDef_pure_iff (A : CubicTensor m n ℝ) :
    IsIntervalPosDef (NonemptyInterval.pure A) ↔ A.IsPosDef := by
  simp only [isIntervalPosDef_iff, NonemptyInterval.mem_pure, forall_eq]

/-- An interval tensor `I` is Hurwitz stable if every `A ∈ I` is Hurwitz stable. -/
def IsIntervalHurwitzStable (I : IntervalTensor m n) : Prop := ∀ A ∈ I, IsHurwitzStable A
theorem isIntervalHurwitzStable_def (I : IntervalTensor m n) :
    IsIntervalHurwitzStable I = (∀ A ∈ I, IsHurwitzStable A) := rfl
@[simp, grind =] theorem isIntervalHurwitzStable_iff (I : IntervalTensor m n) :
    IsIntervalHurwitzStable I ↔ ∀ A ∈ I, IsHurwitzStable A := Iff.rfl

/-- An interval tensor `I` is Z-Hurwitz stable if every `A ∈ I` is Z-Hurwitz stable. -/
def IsIntervalZHurwitzStable (I : IntervalTensor m n) : Prop := ∀ A ∈ I, IsZHurwitzStable A
theorem isIntervalZHurwitzStable_def (I : IntervalTensor m n) :
    IsIntervalZHurwitzStable I = (∀ A ∈ I, IsZHurwitzStable A) := rfl
@[simp, grind =] theorem isIntervalZHurwitzStable_iff (I : IntervalTensor m n) :
    IsIntervalZHurwitzStable I ↔ ∀ A ∈ I, IsZHurwitzStable A := Iff.rfl

/-- Every Hurwitz stable interval tensor is Z-Hurwitz stable. -/
theorem IsIntervalHurwitzStable.isIntervalZHurwitzStable {I : IntervalTensor m n}
    (hI : IsIntervalHurwitzStable I) : IsIntervalZHurwitzStable I :=
  fun A hA ↦ (hI A hA).isZHurwitzStable

/-- Sub-intervals of a Hurwitz stable interval tensor are Hurwitz stable. -/
theorem IsIntervalHurwitzStable.mono {I J : IntervalTensor m n} (hJI : J ≤ I)
    (hI : IsIntervalHurwitzStable I) : IsIntervalHurwitzStable J :=
  fun A hA ↦ hI A (NonemptyInterval.coe_subset_coe.mpr hJI hA)

/-- Sub-intervals of a Z-Hurwitz stable interval tensor are Z-Hurwitz stable. -/
theorem IsIntervalZHurwitzStable.mono {I J : IntervalTensor m n} (hJI : J ≤ I)
    (hI : IsIntervalZHurwitzStable I) : IsIntervalZHurwitzStable J :=
  fun A hA ↦ hI A (NonemptyInterval.coe_subset_coe.mpr hJI hA)

/-- A singleton interval tensor `pure A` is Hurwitz stable iff `A` is Hurwitz stable. -/
theorem isIntervalHurwitzStable_pure_iff (A : CubicTensor m n ℝ) :
    IsIntervalHurwitzStable (NonemptyInterval.pure A) ↔ IsHurwitzStable A := by
  simp only [isIntervalHurwitzStable_iff, NonemptyInterval.mem_pure, forall_eq]

/-- A singleton interval tensor `pure A` is Z-Hurwitz stable iff `A` is Z-Hurwitz stable. -/
theorem isIntervalZHurwitzStable_pure_iff (A : CubicTensor m n ℝ) :
    IsIntervalZHurwitzStable (NonemptyInterval.pure A) ↔ IsZHurwitzStable A := by
  simp only [isIntervalZHurwitzStable_iff, NonemptyInterval.mem_pure, forall_eq]

end IntervalPredicates

/-! ### Section 7: Auxiliary vertex tensors `A^z` and `Ã^z` -/

section AuxTensors
variable {m n : ℕ}

/-- Auxiliary vertex tensor `center I - (radius I) ×_1 T_z ×_2 ⋯ ×_m T_z` associated with an
interval tensor `I` and sign vector `z : Fin n → ℝ`. -/
noncomputable def auxTensor (I : IntervalTensor m n) (z : Fin n → ℝ) : CubicTensor m n ℝ :=
  center I - (radius I).allModeMatrixProd (signDiag z)
theorem auxTensor_def (I : IntervalTensor m n) (z : Fin n → ℝ) :
    auxTensor I z = center I - (radius I).allModeMatrixProd (signDiag z) := rfl
@[simp, grind =] theorem auxTensor_apply (I : IntervalTensor m n) (z : Fin n → ℝ)
    (idx : Fin m → Fin n) :
    auxTensor I z idx = center I idx - radius I idx * ∏ k : Fin m, z (idx k) := by
  rw [auxTensor_def, Pi.sub_apply, allModeMatrixProd_signDiag_apply]

/-- When `∏ k, z (idx k) = 1`, `auxTensor I z idx = center I idx - radius I idx`. -/
theorem auxTensor_apply_of_prod_eq_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = 1) :
    auxTensor I z idx = center I idx - radius I idx := by
  rw [auxTensor_apply, hprod, mul_one]

/-- When `∏ k, z (idx k) = 1`, `auxTensor I z idx` coincides with the lower endpoint `I.fst idx`. -/
theorem auxTensor_apply_eq_fst_of_prod_eq_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = 1) :
    auxTensor I z idx = I.fst idx := by
  rw [auxTensor_apply_of_prod_eq_one I hprod, fst_eq_center_sub_radius I, Pi.sub_apply]

/-- When `∏ k, z (idx k) = -1`, `auxTensor I z idx = center I idx + radius I idx`. -/
theorem auxTensor_apply_of_prod_eq_neg_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = -1) :
    auxTensor I z idx = center I idx + radius I idx := by
  rw [auxTensor_apply, hprod]; ring

/-- When `∏ k, z (idx k) = -1`, `auxTensor I z idx` coincides with the upper endpoint
`I.snd idx`. -/
theorem auxTensor_apply_eq_snd_of_prod_eq_neg_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = -1) :
    auxTensor I z idx = I.snd idx := by
  rw [auxTensor_apply_of_prod_eq_neg_one I hprod, snd_eq_center_add_radius I, Pi.add_apply]

/-- For `z ∈ signSet n`, each entry of `auxTensor I z` equals either `I.fst idx` or `I.snd idx`. -/
theorem auxTensor_apply_eq_fst_or_snd (I : IntervalTensor m n) {z : Fin n → ℝ}
    (hz : z ∈ signSet n) (idx : Fin m → Fin n) :
    auxTensor I z idx = I.fst idx ∨ auxTensor I z idx = I.snd idx := by
  rcases prod_mem_one_or_neg_one_of_mem_signSet hz idx with hp | hp
  · exact Or.inl (auxTensor_apply_eq_fst_of_prod_eq_one I hp)
  · exact Or.inr (auxTensor_apply_eq_snd_of_prod_eq_neg_one I hp)

/-- For every `z ∈ signSet n`, the auxiliary tensor `auxTensor I z` belongs to `I`. -/
theorem auxTensor_mem (I : IntervalTensor m n) {z : Fin n → ℝ} (hz : z ∈ signSet n) :
    auxTensor I z ∈ I := by
  rw [mem_iff_abs_sub_center_le_radius]; intro idx
  have hsub : auxTensor I z idx - center I idx = -(radius I idx * ∏ k : Fin m, z (idx k)) := by
    rw [auxTensor_apply]; ring
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (radius_apply_nonneg I idx),
    abs_prod_eq_one_of_mem_signSet hz idx, mul_one]

/-- For even order `m`, `auxTensor I (-z) = auxTensor I z`. -/
theorem auxTensor_neg_sign_of_even (hm : Even m) (I : IntervalTensor m n) (z : Fin n → ℝ) :
    auxTensor I (-z) = auxTensor I z := by
  rw [auxTensor_def, auxTensor_def, allModeMatrixProd_signDiag_neg_of_even hm]

/-- If `I` is a symmetric interval tensor, then `auxTensor I z` is symmetric for every `z`. -/
theorem IsSymmetricTensor.isSymmetric_auxTensor {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) (z : Fin n → ℝ) : (auxTensor I z).IsSymmetric :=
  isSymmetric_sub hI.1 (hI.2.allModeMatrixProd (signDiag z))

/-- Auxiliary tensor formation commutes with interval symmetrization:
`auxTensor (symmetrizeInterval I) z = (auxTensor I z).symmetrize`. -/
theorem auxTensor_symmetrizeInterval (I : IntervalTensor m n) (z : Fin n → ℝ) :
    auxTensor (symmetrizeInterval I) z = (auxTensor I z).symmetrize := by
  rw [auxTensor_def, auxTensor_def, symmetrize_sub, center_symmetrizeInterval,
    radius_symmetrizeInterval, allModeMatrixProd_symmetrize]

/-- Exact homogeneous-form identity at `z = signVec x`, subtracting
`∑ idx, radius I idx * ∏ k, |x (idx k)|` from `(center I).homogForm x`. -/
theorem homogForm_auxTensor_signVec (I : IntervalTensor m n) (x : Fin n → ℝ) :
    (auxTensor I (signVec x)).homogForm x =
      (center I).homogForm x - ∑ idx : Fin m → Fin n, radius I idx * ∏ k : Fin m, |x (idx k)| := by
  rw [auxTensor_def, homogForm_sub]; congr 1; rw [homogForm_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [allModeMatrixProd_signDiag_apply, mul_assoc, prod_signVec_mul_prod]

/-- Dual auxiliary vertex tensor `center I + (radius I) ×_1 T_z ×_2 ⋯ ×_m T_z` associated with an
interval tensor `I` and sign vector `z : Fin n → ℝ`. -/
noncomputable def tildeAuxTensor (I : IntervalTensor m n) (z : Fin n → ℝ) : CubicTensor m n ℝ :=
  center I + (radius I).allModeMatrixProd (signDiag z)
theorem tildeAuxTensor_def (I : IntervalTensor m n) (z : Fin n → ℝ) :
    tildeAuxTensor I z = center I + (radius I).allModeMatrixProd (signDiag z) := rfl
@[simp, grind =] theorem tildeAuxTensor_apply (I : IntervalTensor m n) (z : Fin n → ℝ)
    (idx : Fin m → Fin n) :
    tildeAuxTensor I z idx = center I idx + radius I idx * ∏ k : Fin m, z (idx k) := by
  rw [tildeAuxTensor_def, Pi.add_apply, allModeMatrixProd_signDiag_apply]

/-- When `∏ k, z (idx k) = 1`, `tildeAuxTensor I z idx = center I idx + radius I idx`. -/
theorem tildeAuxTensor_apply_of_prod_eq_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = 1) :
    tildeAuxTensor I z idx = center I idx + radius I idx := by
  rw [tildeAuxTensor_apply, hprod, mul_one]

/-- When `∏ k, z (idx k) = 1`, `tildeAuxTensor I z idx` coincides with `I.snd idx`. -/
theorem tildeAuxTensor_apply_eq_snd_of_prod_eq_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = 1) :
    tildeAuxTensor I z idx = I.snd idx := by
  rw [tildeAuxTensor_apply_of_prod_eq_one I hprod, snd_eq_center_add_radius I, Pi.add_apply]

/-- When `∏ k, z (idx k) = -1`, `tildeAuxTensor I z idx = center I idx - radius I idx`. -/
theorem tildeAuxTensor_apply_of_prod_eq_neg_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = -1) :
    tildeAuxTensor I z idx = center I idx - radius I idx := by
  rw [tildeAuxTensor_apply, hprod]; ring

/-- When `∏ k, z (idx k) = -1`, `tildeAuxTensor I z idx` coincides with `I.fst idx`. -/
theorem tildeAuxTensor_apply_eq_fst_of_prod_eq_neg_one (I : IntervalTensor m n) {z : Fin n → ℝ}
    {idx : Fin m → Fin n} (hprod : ∏ k : Fin m, z (idx k) = -1) :
    tildeAuxTensor I z idx = I.fst idx := by
  rw [tildeAuxTensor_apply_of_prod_eq_neg_one I hprod, fst_eq_center_sub_radius I, Pi.sub_apply]

/-- Negating `tildeAuxTensor I z` yields the auxiliary tensor `auxTensor (-I) z` of `-I`. -/
theorem neg_tildeAuxTensor_eq_auxTensor_neg (I : IntervalTensor m n) (z : Fin n → ℝ) :
    -(tildeAuxTensor I z) = auxTensor (-I) z := by
  funext idx
  simp only [Pi.neg_apply, tildeAuxTensor_apply, auxTensor_apply, center_neg, radius_neg]; ring

/-- Negating `auxTensor I z` yields the dual auxiliary tensor `tildeAuxTensor (-I) z` of `-I`. -/
theorem neg_auxTensor_eq_tildeAuxTensor_neg (I : IntervalTensor m n) (z : Fin n → ℝ) :
    -(auxTensor I z) = tildeAuxTensor (-I) z := by
  funext idx
  simp only [Pi.neg_apply, auxTensor_apply, tildeAuxTensor_apply, center_neg, radius_neg]; ring

/-- For odd order `m`, `tildeAuxTensor I z = auxTensor I (-z)`. -/
theorem tildeAuxTensor_eq_auxTensor_neg_sign_of_odd (hm : Odd m) (I : IntervalTensor m n)
    (z : Fin n → ℝ) : tildeAuxTensor I z = auxTensor I (-z) := by
  rw [tildeAuxTensor_def, auxTensor_def, allModeMatrixProd_signDiag_neg_of_odd hm, sub_neg_eq_add]

/-- For every `z ∈ signSet n`, the dual auxiliary tensor `tildeAuxTensor I z` belongs to `I`. -/
theorem tildeAuxTensor_mem (I : IntervalTensor m n) {z : Fin n → ℝ} (hz : z ∈ signSet n) :
    tildeAuxTensor I z ∈ I := by
  rw [mem_iff_abs_sub_center_le_radius]; intro idx
  rw [tildeAuxTensor_apply, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (radius_apply_nonneg I idx), abs_prod_eq_one_of_mem_signSet hz idx, mul_one]

/-- For even order `m`, `tildeAuxTensor I (-z) = tildeAuxTensor I z`. -/
theorem tildeAuxTensor_neg_sign_of_even (hm : Even m) (I : IntervalTensor m n) (z : Fin n → ℝ) :
    tildeAuxTensor I (-z) = tildeAuxTensor I z := by
  rw [tildeAuxTensor_def, tildeAuxTensor_def, allModeMatrixProd_signDiag_neg_of_even hm]

/-- If `I` is a symmetric interval tensor, then `tildeAuxTensor I z` is symmetric for every `z`. -/
theorem IsSymmetricTensor.isSymmetric_tildeAuxTensor {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) (z : Fin n → ℝ) : (tildeAuxTensor I z).IsSymmetric :=
  isSymmetric_add hI.1 (hI.2.allModeMatrixProd (signDiag z))

/-- Dual auxiliary tensor formation commutes with interval symmetrization:
`tildeAuxTensor (symmetrizeInterval I) z = (tildeAuxTensor I z).symmetrize`. -/
theorem tildeAuxTensor_symmetrizeInterval (I : IntervalTensor m n) (z : Fin n → ℝ) :
    tildeAuxTensor (symmetrizeInterval I) z = (tildeAuxTensor I z).symmetrize := by
  rw [tildeAuxTensor_def, tildeAuxTensor_def, symmetrize_add, center_symmetrizeInterval,
    radius_symmetrizeInterval, allModeMatrixProd_symmetrize]

end AuxTensors

end Papers.arxiv_2509_11540
