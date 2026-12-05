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

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2509_11540.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Positive Definiteness of Interval Tensors via Auxiliary Sign Tensors

Complete formalization of Section 3 ("Positive definiteness of interval tensors") of Li Ye and
Yisheng Song, "Positive Definiteness and Stability of Interval Tensors", `arXiv:2509.11540v1`.
All paper-specific declarations reside in `namespace Papers.arxiv_2509_11540`.

For an order-`m`, dimension-`n` compact convex set of real cubic tensors `C`, slice-positive
(semi-)definiteness of `C` is equivalent to slice-positive (semi-)definiteness of its extreme-point
set `C.extremePoints ℝ`. Specializing `C` to an interval tensor `I : IntervalTensor m n` identifies
its extreme points with the vertex set `vertexSet I` of cardinality at most `2 ^ (n ^ m)` (and
equal to `2 ^ (n ^ m)` when `I.fst < I.snd` entrywise). Introducing the Rayleigh quotient minimum
functional `rayleighMin A = sInf {A x^m / ∑ i, x_i^m | x ≠ 0}` for even `m ≥ 2` and positive
dimension `n ≥ 1` reduces positive (semi-)definiteness of `I` (and equivalently of its
symmetrization `symmetrizeInterval I`) to checking the auxiliary vertex tensors `auxTensor I z` for
`z ∈ signSet n`, and by sign-negation invariance in even order to checking only the `2 ^ (n - 1)`
sign vectors in `halfSignSet n hn`.

## Main declarations

* Slice completion and extreme-point reduction:
  `Papers.arxiv_2509_11540.sliceCompletion`, `Papers.arxiv_2509_11540.IsSlicePosDef`,
  `IsSlicePosSemidef`, `isSlicePosDef_iff_extremePoints`,
  `Papers.arxiv_2509_11540.isSlicePosSemidef_iff_extremePoints`.
* Interval vertex set, extreme-point identification, and vertex characterization:
  `Papers.arxiv_2509_11540.vertexSet`, `Papers.arxiv_2509_11540.auxTensor_mem_vertexSet`,
  `Papers.arxiv_2509_11540.tildeAuxTensor_mem_vertexSet`,
  `Papers.arxiv_2509_11540.extremePoints_coe_eq_vertexSet`,
  `Papers.arxiv_2509_11540.sliceCompletion_coe_eq`,
  `Papers.arxiv_2509_11540.sliceCompletion_vertexSet_eq`,
  `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_vertexSet`,
  `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_vertexSet`.
* Vertex and auxiliary-tensor cardinalities and half sign hypercube:
  `Papers.arxiv_2509_11540.halfSignSet`, `Papers.arxiv_2509_11540.natCard_signSet`,
  `Papers.arxiv_2509_11540.natCard_halfSignSet`, `Papers.arxiv_2509_11540.natCard_vertexSet_le`,
  `Papers.arxiv_2509_11540.natCard_vertexSet_eq_of_lt`,
  `Papers.arxiv_2509_11540.image_auxTensor_signSet_eq_halfSignSet`,
  `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_le`,
  `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_eq`.
* Rayleigh quotient minimum `g(A)` and its variational/spectral properties:
  `Papers.arxiv_2509_11540.rayleighMin`, `Papers.arxiv_2509_11540.rayleighMin_eq_sInf_lpUnitSphere`,
  `isLeast_rayleighMin`, `rayleighMin_mul_sum_pow_le`,
  `Papers.arxiv_2509_11540.isPosDef_iff_rayleighMin_pos`,
  `Papers.arxiv_2509_11540.isPosSemidef_iff_rayleighMin_nonneg`,
  `Papers.arxiv_2509_11540.rayleighMin_eq_symmetrize`,
  `Papers.arxiv_2509_11540.rayleighMin_eq_minHEigenvalue`,
  `Papers.arxiv_2509_11540.rayleighMin_add_ge`,
  `Papers.arxiv_2509_11540.abs_rayleighMin_add_sub_le_hSpectralRadius`,
  `Papers.arxiv_2509_11540.continuous_rayleighMin`,
  `Papers.arxiv_2509_11540.homogForm_auxTensor_signVec_le`,
  `Papers.arxiv_2509_11540.exists_mem_signSet_isLeast_rayleighMin`,
  `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_auxTensor`,
  `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_symmetrizeInterval`.
* Auxiliary-tensor characterizations of interval positive (semi-)definiteness:
  `Papers.arxiv_2509_11540.isIntervalPosDef_iff_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_auxTensor`,
  `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_halfSignSet`,
  `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_symmetrizeInterval`,
  `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_auxTensor`,
  `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_halfSignSet`,
  `tfae_isIntervalPosDef`, `tfae_isIntervalPosSemidef`,
  and the 4th-order 2-dimensional witness `Papers.arxiv_2509_11540.posDefIntervalWitness`.

## Source correspondence

* `Positive-Definite-Interval_0914.tex` (`arXiv:2509.11540v1`),
  Section 3:
  - Lemma 3.1 (slice-positive-(semi-)definiteness via extreme points):
    `Papers.arxiv_2509_11540.sliceCompletion`, `Papers.arxiv_2509_11540.IsSlicePosDef`,
    `Papers.arxiv_2509_11540.IsSlicePosSemidef`,
    `Papers.arxiv_2509_11540.isSlicePosDef_iff_extremePoints`,
    `Papers.arxiv_2509_11540.isSlicePosSemidef_iff_extremePoints`.
  - Corollary 3.1 (vertex set $\mathcal{E}$ characterization and $2^{n^m}$ /
    $2^{n-1}$ cardinality bounds):
    `Papers.arxiv_2509_11540.vertexSet`, `Papers.arxiv_2509_11540.extremePoints_coe_eq_vertexSet`,
    `Papers.arxiv_2509_11540.sliceCompletion_coe_eq`,
    `Papers.arxiv_2509_11540.sliceCompletion_vertexSet_eq`,
    `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_vertexSet`,
    `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_vertexSet`,
    `Papers.arxiv_2509_11540.natCard_vertexSet_le`,
    `Papers.arxiv_2509_11540.natCard_vertexSet_eq_of_lt`,
    `Papers.arxiv_2509_11540.halfSignSet`, `Papers.arxiv_2509_11540.natCard_halfSignSet`,
    `Papers.arxiv_2509_11540.image_auxTensor_signSet_eq_halfSignSet`,
    `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_le`,
    `Papers.arxiv_2509_11540.natCard_image_auxTensor_signSet_eq`.
  - Eq. (3) (Rayleigh quotient minimum $g(\mathcal{A})$):
    `rayleighMin`, `rayleighMin_eq_sInf_lpUnitSphere`,
    `isLeast_rayleighMin`, `rayleighMin_mul_sum_pow_le`,
    `Papers.arxiv_2509_11540.isPosDef_iff_rayleighMin_pos`,
    `Papers.arxiv_2509_11540.isPosSemidef_iff_rayleighMin_nonneg`.
  - Theorem 3.1 (properties $(\mathrm{i})$–$(\mathrm{vi})$ of $g$):
    `Papers.arxiv_2509_11540.rayleighMin_eq_symmetrize`,
    `Papers.arxiv_2509_11540.rayleighMin_eq_minHEigenvalue`,
    `Papers.arxiv_2509_11540.rayleighMin_add_ge`,
    `Papers.arxiv_2509_11540.abs_rayleighMin_add_sub_le_hSpectralRadius`,
    `Papers.arxiv_2509_11540.continuous_rayleighMin`,
    `Papers.arxiv_2509_11540.homogForm_auxTensor_signVec_le`,
    `Papers.arxiv_2509_11540.exists_mem_signSet_isLeast_rayleighMin`,
    `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_auxTensor`,
    `Papers.arxiv_2509_11540.sInf_rayleighMin_coe_eq_symmetrizeInterval`.
  - Theorem 3.2 (equivalence of positive (semi-)definiteness of $\mathcal{A}^I$,
    $\mathcal{A}_s^I$, and all $\mathcal{A}^z$):
    `Papers.arxiv_2509_11540.isIntervalPosDef_iff_symmetrizeInterval`,
    `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_auxTensor`,
    `Papers.arxiv_2509_11540.isIntervalPosDef_iff_forall_halfSignSet`,
    `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_symmetrizeInterval`,
    `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_auxTensor`,
    `Papers.arxiv_2509_11540.isIntervalPosSemidef_iff_forall_halfSignSet`,
    `Papers.arxiv_2509_11540.tfae_isIntervalPosDef`,
    `Papers.arxiv_2509_11540.tfae_isIntervalPosSemidef`.
-/

@[expose] public section

namespace Papers.arxiv_2509_11540

open scoped Matrix
open CubicTensor

/-! ### Section 1: Slice completion, extreme points, and half sign hypercube -/

section SliceCompletion
variable {m n : ℕ}

/-- Mode-`0` slice completion $\hat{\mathcal{C}}$ of a set `C` of order-`m`, dimension-`n` real
cubic tensors (`0 < m`): the set of all tensors `A` each of whose `n` mode-`0` slices agrees with
the corresponding slice of some tensor `B ∈ C`. -/
def sliceCompletion (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) : Set (CubicTensor m n ℝ) :=
  {A | ∀ i : Fin n, ∃ B ∈ C, ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A idx = B idx}
theorem sliceCompletion_def (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    sliceCompletion hm C =
      {A | ∀ i : Fin n, ∃ B ∈ C, ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A idx = B idx} := rfl
@[simp, grind =] theorem mem_sliceCompletion_iff {hm : 0 < m} {C : Set (CubicTensor m n ℝ)}
    {A : CubicTensor m n ℝ} :
    A ∈ sliceCompletion hm C ↔
      ∀ i : Fin n, ∃ B ∈ C, ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A idx = B idx := Iff.rfl

/-- Every set of tensors is contained in its slice completion. -/
theorem subset_sliceCompletion (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    C ⊆ sliceCompletion hm C := fun B hB _ ↦ ⟨B, hB, fun _ _ ↦ rfl⟩

/-- Slice completion is monotone with respect to set inclusion. -/
theorem sliceCompletion_mono (hm : 0 < m) {C₁ C₂ : Set (CubicTensor m n ℝ)} (h : C₁ ⊆ C₂) :
    sliceCompletion hm C₁ ⊆ sliceCompletion hm C₂ :=
  fun _ hA i ↦ let ⟨B, hB, hAB⟩ := hA i; ⟨B, h hB, hAB⟩

/-- A set `C` of real cubic tensors of positive order `0 < m` has the slice-positive-definite
property if every tensor in `sliceCompletion hm C` is positive definite. -/
def IsSlicePosDef (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) : Prop :=
  ∀ A ∈ sliceCompletion hm C, A.IsPosDef
theorem isSlicePosDef_def (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    IsSlicePosDef hm C = (∀ A ∈ sliceCompletion hm C, A.IsPosDef) := rfl
@[simp, grind =] theorem isSlicePosDef_iff (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    IsSlicePosDef hm C ↔ ∀ A ∈ sliceCompletion hm C, A.IsPosDef := Iff.rfl

/-- A set `C` of real cubic tensors of positive order `0 < m` has the slice-positive-semidefinite
property if every tensor in `sliceCompletion hm C` is positive semidefinite. -/
def IsSlicePosSemidef (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) : Prop :=
  ∀ A ∈ sliceCompletion hm C, A.IsPosSemidef
theorem isSlicePosSemidef_def (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    IsSlicePosSemidef hm C = (∀ A ∈ sliceCompletion hm C, A.IsPosSemidef) := rfl
@[simp, grind =] theorem isSlicePosSemidef_iff (hm : 0 < m) (C : Set (CubicTensor m n ℝ)) :
    IsSlicePosSemidef hm C ↔ ∀ A ∈ sliceCompletion hm C, A.IsPosSemidef := Iff.rfl

/-- Every slice-positive-definite tensor set is slice-positive-semidefinite. -/
theorem IsSlicePosDef.isSlicePosSemidef {hm : 0 < m} {C : Set (CubicTensor m n ℝ)}
    (hC : IsSlicePosDef hm C) : IsSlicePosSemidef hm C := fun A hA ↦ (hC A hA).isPosSemidef hm
/-- Every tensor belonging to a slice-positive-definite set is positive definite. -/
theorem IsSlicePosDef.forall_mem {hm : 0 < m} {C : Set (CubicTensor m n ℝ)}
    (hC : IsSlicePosDef hm C) {A : CubicTensor m n ℝ} (hA : A ∈ C) : A.IsPosDef :=
  hC A (subset_sliceCompletion hm C hA)
/-- Every tensor belonging to a slice-positive-semidefinite set is positive semidefinite. -/
theorem IsSlicePosSemidef.forall_mem {hm : 0 < m} {C : Set (CubicTensor m n ℝ)}
    (hC : IsSlicePosSemidef hm C) {A : CubicTensor m n ℝ} (hA : A ∈ C) : A.IsPosSemidef :=
  hC A (subset_sliceCompletion hm C hA)

private lemma vecContract_congr_slice (hm : 0 < m) {A B : CubicTensor m n ℝ} {i : Fin n}
    (hAB : ∀ idx : Fin m → Fin n, idx ⟨0, hm⟩ = i → A idx = B idx) (x : Fin n → ℝ) :
    A.vecContract x i = B.vecContract x i := by
  rw [vecContract_apply_of_pos hm, vecContract_apply_of_pos hm]
  exact Finset.sum_congr rfl fun idx _ ↦ by split_ifs with h0 <;> [rw [hAB idx h0]; rfl]

private noncomputable def negSliceContractCLM (hm : 0 < m) (x : Fin n → ℝ) (i : Fin n) :
    CubicTensor m n ℝ →L[ℝ] ℝ :=
  ∑ idx : Fin m → Fin n,
    (if idx ⟨0, hm⟩ = i then -(x i * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k)) else 0) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m → Fin n ↦ ℝ) idx

private lemma negSliceContractCLM_apply (hm : 0 < m) (x : Fin n → ℝ) (i : Fin n)
    (B : CubicTensor m n ℝ) :
    negSliceContractCLM hm x i B = -(x i * B.vecContract x i) := by
  simp only [negSliceContractCLM, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, vecContract_apply_of_pos hm, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  split_ifs <;> ring

private lemma exists_mem_sliceCompletion_extremePoints_homogForm_le (hm : 0 < m)
    {C : Set (CubicTensor m n ℝ)} (hK : IsCompact C) (hC : Convex ℝ C)
    {A : CubicTensor m n ℝ} (hA : A ∈ sliceCompletion hm C) (x : Fin n → ℝ) :
    ∃ E ∈ sliceCompletion hm (C.extremePoints ℝ), E.homogForm x ≤ A.homogForm x := by
  have hex (i : Fin n) :
      ∃ Ei ∈ C.extremePoints ℝ, x i * Ei.vecContract x i ≤ x i * A.vecContract x i := by
    obtain ⟨Bi, hBi, hABi⟩ := hA i
    let ℓ : CubicTensor m n ℝ →L[ℝ] ℝ := negSliceContractCLM hm x i
    let F : Set (CubicTensor m n ℝ) := {y ∈ C | ∀ w ∈ C, ℓ w ≤ ℓ y}
    have hExp : IsExposed ℝ C F := fun _ ↦ ⟨ℓ, rfl⟩
    obtain ⟨Mi, hMiC, hMiMax⟩ := hK.exists_isMaxOn ⟨Bi, hBi⟩ ℓ.continuous.continuousOn
    have hF_ne : F.Nonempty := ⟨Mi, hMiC, fun w hw ↦ hMiMax hw⟩
    have hKM : closure (convexHull ℝ (F.extremePoints ℝ)) = F :=
      closure_convexHull_extremePoints (hExp.isCompact hK) (hExp.convex hC)
    rw [← hKM, closure_nonempty_iff, convexHull_nonempty_iff] at hF_ne
    obtain ⟨Ei, hEiF⟩ := hF_ne
    have hEiC : Ei ∈ C.extremePoints ℝ := hExp.isExtreme.extremePoints_subset_extremePoints hEiF
    have hle : ℓ Bi ≤ ℓ Ei := hEiF.1.2 Bi hBi
    simp only [ℓ, negSliceContractCLM_apply, neg_le_neg_iff] at hle
    rw [← vecContract_congr_slice hm hABi x] at hle
    exact ⟨Ei, hEiC, hle⟩
  choose Efn hEfn_ext hEfn_le using hex
  let E : CubicTensor m n ℝ := fun idx ↦ Efn (idx ⟨0, hm⟩) idx
  refine ⟨E, fun i ↦ ⟨Efn i, hEfn_ext i, fun idx hidx ↦ by dsimp only [E]; rw [hidx]⟩, ?_⟩
  rw [← dotProduct_vecContract hm E x, ← dotProduct_vecContract hm A x]
  simp only [dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hslice : E.vecContract x i = (Efn i).vecContract x i :=
    vecContract_congr_slice hm (fun idx hidx ↦ by dsimp only [E]; rw [hidx]) x
  rw [hslice]
  exact hEfn_le i

/-- A compact convex set `C` of real cubic tensors of positive order `0 < m` is
slice-positive-definite if and only if its set of extreme points `C.extremePoints ℝ` is
slice-positive-definite. -/
theorem isSlicePosDef_iff_extremePoints (hm : 0 < m) {C : Set (CubicTensor m n ℝ)}
    (hK : IsCompact C) (hC : Convex ℝ C) :
    IsSlicePosDef hm C ↔ IsSlicePosDef hm (C.extremePoints ℝ) := by
  refine ⟨fun h E hE ↦ h E (sliceCompletion_mono hm extremePoints_subset hE), fun h A hA x hx ↦ ?_⟩
  obtain ⟨E, hE, hle⟩ := exists_mem_sliceCompletion_extremePoints_homogForm_le hm hK hC hA x
  exact lt_of_lt_of_le (h E hE x hx) hle

/-- A compact convex set `C` of real cubic tensors of positive order `0 < m` is
slice-positive-semidefinite if and only if its set of extreme points `C.extremePoints ℝ` is
slice-positive-semidefinite. -/
theorem isSlicePosSemidef_iff_extremePoints (hm : 0 < m) {C : Set (CubicTensor m n ℝ)}
    (hK : IsCompact C) (hC : Convex ℝ C) :
    IsSlicePosSemidef hm C ↔ IsSlicePosSemidef hm (C.extremePoints ℝ) := by
  refine ⟨fun h E hE ↦ h E (sliceCompletion_mono hm extremePoints_subset hE), fun h A hA x ↦ ?_⟩
  obtain ⟨E, hE, hle⟩ := exists_mem_sliceCompletion_extremePoints_homogForm_le hm hK hC hA x
  exact le_trans (h E hE x) hle

end SliceCompletion

section HalfSignSet
variable {n : ℕ}

/-- The half sign hypercube `{z ∈ signSet n | z ⟨0, hn⟩ = 1}` fixing the first coordinate to `+1`,
representing the `2 ^ (n - 1)` antipodal classes of `signSet n` under `z ↦ -z`. -/
def halfSignSet (n : ℕ) (hn : 0 < n) : Set (Fin n → ℝ) := {z ∈ signSet n | z ⟨0, hn⟩ = 1}
theorem halfSignSet_def (n : ℕ) (hn : 0 < n) :
    halfSignSet n hn = {z ∈ signSet n | z ⟨0, hn⟩ = 1} := rfl
@[simp, grind =] theorem mem_halfSignSet_iff {hn : 0 < n} {z : Fin n → ℝ} :
    z ∈ halfSignSet n hn ↔ z ∈ signSet n ∧ z ⟨0, hn⟩ = 1 := Iff.rfl
/-- `halfSignSet n hn` is a subset of `signSet n`. -/
theorem halfSignSet_subset_signSet (n : ℕ) (hn : 0 < n) : halfSignSet n hn ⊆ signSet n :=
  fun _ h ↦ h.1
/-- `halfSignSet n hn` is finite. -/
theorem finite_halfSignSet (hn : 0 < n) : (halfSignSet n hn).Finite :=
  (finite_signSet n).subset (halfSignSet_subset_signSet n hn)
/-- The all-ones vector belongs to `halfSignSet n hn`. -/
theorem ones_mem_halfSignSet (hn : 0 < n) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ halfSignSet n hn :=
  ⟨ones_mem_signSet n, rfl⟩
/-- `halfSignSet n hn` is nonempty whenever `0 < n`. -/
theorem nonempty_halfSignSet (hn : 0 < n) : (halfSignSet n hn).Nonempty :=
  ⟨fun _ ↦ 1, ones_mem_halfSignSet hn⟩
/-- The `Nat.card` cardinality of `signSet n` is `2 ^ n`. -/
theorem natCard_signSet (n : ℕ) : Nat.card (signSet n) = 2 ^ n := by
  rw [← coe_signFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_signFinset]

/-- The `Nat.card` cardinality of `halfSignSet n hn` is `2 ^ (n - 1)`. -/
theorem natCard_halfSignSet (hn : 0 < n) : Nat.card (halfSignSet n hn) = 2 ^ (n - 1) := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase ⟨0, hn⟩
  let e : halfSignSet n hn ≃ (s → Bool) :=
    { toFun := fun z j ↦ decide (z.1 j.1 = 1)
      invFun := fun b ↦
        ⟨fun j ↦ if hj : j = ⟨0, hn⟩ then 1 else
            if b ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ then 1 else -1, by
          refine ⟨mem_signSet_iff_eq_one_or_neg_one.mpr fun j ↦ ?_, by simp⟩
          by_cases hj : j = ⟨0, hn⟩
          · simp [hj]
          · simp only [hj, ↓reduceDIte]
            cases b ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ <;> simp⟩
      left_inv := fun ⟨z, hz, hz0⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [hz0]
        · simp only [hj, ↓reduceDIte]
          rcases mem_signSet_iff_eq_one_or_neg_one.mp hz j with h1 | hm1
          · simp [h1]
          · simp [hm1, show (-1 : ℝ) ≠ 1 by norm_num]
      right_inv := fun b ↦ funext fun ⟨j, hj⟩ ↦ by
        have hj0 : j ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hj).1
        simp only [hj0, ↓reduceDIte]
        cases b ⟨j, hj⟩ <;> simp [show (-1 : ℝ) ≠ 1 by norm_num] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

end HalfSignSet

/-! ### Section 2: Vertex set, extreme points, and auxiliary-tensor cardinalities -/

section VertexSet
variable {m n : ℕ}

/-- The vertex set $\mathcal{E}$ of an interval tensor `I`, consisting of all tensors `A` whose
every entry equals either the lower endpoint `I.fst idx` or the upper endpoint `I.snd idx`. -/
def vertexSet (I : IntervalTensor m n) : Set (CubicTensor m n ℝ) :=
  {A | ∀ idx : Fin m → Fin n, A idx = I.fst idx ∨ A idx = I.snd idx}
theorem vertexSet_def (I : IntervalTensor m n) :
    vertexSet I = {A | ∀ idx : Fin m → Fin n, A idx = I.fst idx ∨ A idx = I.snd idx} := rfl
@[simp, grind =] theorem mem_vertexSet_iff {I : IntervalTensor m n} {A : CubicTensor m n ℝ} :
    A ∈ vertexSet I ↔ ∀ idx : Fin m → Fin n, A idx = I.fst idx ∨ A idx = I.snd idx := Iff.rfl

/-- Every vertex tensor in `vertexSet I` belongs to the interval tensor `I`. -/
theorem vertexSet_subset_coe (I : IntervalTensor m n) :
    vertexSet I ⊆ (I : Set (CubicTensor m n ℝ)) := by
  intro A hA
  rw [SetLike.mem_coe, NonemptyInterval.mem_def]
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
  · rcases hA idx with h | h
    · exact h.ge
    · rw [h]; exact I.fst_le_snd idx
  · rcases hA idx with h | h
    · rw [h]; exact I.fst_le_snd idx
    · exact h.le

/-- The lower endpoint `I.fst` belongs to `vertexSet I`. -/
theorem fst_mem_vertexSet (I : IntervalTensor m n) : I.fst ∈ vertexSet I := fun _ ↦ Or.inl rfl
/-- The upper endpoint `I.snd` belongs to `vertexSet I`. -/
theorem snd_mem_vertexSet (I : IntervalTensor m n) : I.snd ∈ vertexSet I := fun _ ↦ Or.inr rfl

/-- For every sign vector `z ∈ signSet n`, the auxiliary tensor `auxTensor I z` belongs to
`vertexSet I`. -/
theorem auxTensor_mem_vertexSet (I : IntervalTensor m n) {z : Fin n → ℝ} (hz : z ∈ signSet n) :
    auxTensor I z ∈ vertexSet I :=
  fun idx ↦ auxTensor_apply_eq_fst_or_snd I hz idx

/-- For every sign vector `z ∈ signSet n`, the dual auxiliary tensor `tildeAuxTensor I z` belongs
to `vertexSet I`. -/
theorem tildeAuxTensor_mem_vertexSet (I : IntervalTensor m n) {z : Fin n → ℝ}
    (hz : z ∈ signSet n) : tildeAuxTensor I z ∈ vertexSet I := by
  intro idx
  rcases prod_mem_one_or_neg_one_of_mem_signSet hz idx with hp | hp
  · exact Or.inr (tildeAuxTensor_apply_eq_snd_of_prod_eq_one I hp)
  · exact Or.inl (tildeAuxTensor_apply_eq_fst_of_prod_eq_neg_one I hp)

/-- The set of real extreme points of an interval tensor `I` coincides with its vertex set
`vertexSet I`. -/
theorem extremePoints_coe_eq_vertexSet (I : IntervalTensor m n) :
    (I : Set (CubicTensor m n ℝ)).extremePoints ℝ = vertexSet I := by
  rw [NonemptyInterval.coe_def]
  change (Set.Icc I.fst I.snd).extremePoints ℝ = vertexSet I
  rw [← Set.pi_univ_Icc I.fst I.snd, extremePoints_pi]
  ext A
  simp only [Set.mem_univ_pi, mem_vertexSet_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [Set.extremePoints_Icc (I.fst_le_snd idx), Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every interval tensor of positive order `0 < m` is closed under mode-`0` slice completion. -/
theorem sliceCompletion_coe_eq (hm : 0 < m) (I : IntervalTensor m n) :
    sliceCompletion hm (I : Set (CubicTensor m n ℝ)) =
      (I : Set (CubicTensor m n ℝ)) := by
  refine Set.Subset.antisymm (fun A hA ↦ ?_) (subset_sliceCompletion hm _)
  rw [SetLike.mem_coe, NonemptyInterval.mem_def]
  have hcoord (idx : Fin m → Fin n) : I.fst idx ≤ A idx ∧ A idx ≤ I.snd idx := by
    obtain ⟨B, hB, hAB⟩ := hA (idx ⟨0, hm⟩)
    rw [SetLike.mem_coe, NonemptyInterval.mem_def] at hB
    rw [hAB idx rfl]
    exact ⟨hB.1 idx, hB.2 idx⟩
  exact ⟨fun idx ↦ (hcoord idx).1, fun idx ↦ (hcoord idx).2⟩

/-- The vertex set `vertexSet I` of an interval tensor of positive order `0 < m` is closed under
mode-`0` slice completion. -/
theorem sliceCompletion_vertexSet_eq (hm : 0 < m) (I : IntervalTensor m n) :
    sliceCompletion hm (vertexSet I) = vertexSet I := by
  refine Set.Subset.antisymm (fun A hA idx ↦ ?_) (subset_sliceCompletion hm _)
  obtain ⟨B, hB, hAB⟩ := hA (idx ⟨0, hm⟩)
  rw [hAB idx rfl]
  exact hB idx

/-- Every tensor in `vertexSet I` is positive definite if and only if the interval tensor `I`
(`0 < m`) is positive definite. -/
theorem isIntervalPosDef_iff_forall_vertexSet (hm : 0 < m) (I : IntervalTensor m n) :
    (∀ A ∈ vertexSet I, A.IsPosDef) ↔ IsIntervalPosDef I := by
  have hK : IsCompact (I : Set (CubicTensor m n ℝ)) := by
    rw [NonemptyInterval.coe_def]; exact isCompact_Icc
  have hC : Convex ℝ (I : Set (CubicTensor m n ℝ)) := by
    rw [NonemptyInterval.coe_def]; exact convex_Icc _ _
  have hlep := (isSlicePosDef_iff_extremePoints hm hK hC).symm
  rw [extremePoints_coe_eq_vertexSet, isSlicePosDef_iff,
    sliceCompletion_vertexSet_eq hm I, isSlicePosDef_iff,
    sliceCompletion_coe_eq hm I] at hlep
  exact hlep

/-- Every tensor in `vertexSet I` is positive semidefinite if and only if the interval tensor `I`
(`0 < m`) is positive semidefinite. -/
theorem isIntervalPosSemidef_iff_forall_vertexSet (hm : 0 < m) (I : IntervalTensor m n) :
    (∀ A ∈ vertexSet I, A.IsPosSemidef) ↔ IsIntervalPosSemidef I := by
  have hK : IsCompact (I : Set (CubicTensor m n ℝ)) := by
    rw [NonemptyInterval.coe_def]; exact isCompact_Icc
  have hC : Convex ℝ (I : Set (CubicTensor m n ℝ)) := by
    rw [NonemptyInterval.coe_def]; exact convex_Icc _ _
  have hlep := (isSlicePosSemidef_iff_extremePoints hm hK hC).symm
  rw [extremePoints_coe_eq_vertexSet, isSlicePosSemidef_iff,
    sliceCompletion_vertexSet_eq hm I, isSlicePosSemidef_iff,
    sliceCompletion_coe_eq hm I] at hlep
  exact hlep

private lemma card_idx_bool_eq (m n : ℕ) :
    Nat.card ((Fin m → Fin n) → Bool) = 2 ^ (n ^ m) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private lemma vertexToBool_injective [DecidableEq ℝ] (I : IntervalTensor m n) :
    Function.Injective
      (fun (A : vertexSet I) (idx : Fin m → Fin n) ↦ decide (A.1 idx = I.fst idx)) := by
  intro ⟨A, hA⟩ ⟨B, hB⟩ h
  refine Subtype.ext (funext fun idx ↦ ?_)
  have hidx := congrFun h idx
  simp only [decide_eq_decide] at hidx
  by_cases hAf : A idx = I.fst idx
  · exact hAf.trans (hidx.mp hAf).symm
  · have hAs : A idx = I.snd idx := (hA idx).resolve_left hAf
    have hBf : B idx ≠ I.fst idx := mt hidx.mpr hAf
    have hBs : B idx = I.snd idx := (hB idx).resolve_left hBf
    exact hAs.trans hBs.symm

/-- The vertex set `vertexSet I` of an order-`m`, dimension-`n` interval tensor has at most
`2 ^ (n ^ m)` elements. -/
theorem natCard_vertexSet_le (I : IntervalTensor m n) :
    Nat.card (vertexSet I) ≤ 2 ^ (n ^ m) := by
  classical
  rw [← card_idx_bool_eq m n]
  exact Nat.card_le_card_of_injective
    (fun (A : vertexSet I) (idx : Fin m → Fin n) ↦ decide (A.1 idx = I.fst idx))
    (vertexToBool_injective I)

/-- When `I.fst idx < I.snd idx` for every multi-index `idx`, the vertex set `vertexSet I` has
exact cardinality `2 ^ (n ^ m)`. -/
theorem natCard_vertexSet_eq_of_lt {I : IntervalTensor m n}
    (hlt : ∀ idx : Fin m → Fin n, I.fst idx < I.snd idx) :
    Nat.card (vertexSet I) = 2 ^ (n ^ m) := by
  classical
  let f : vertexSet I → ((Fin m → Fin n) → Bool) :=
    fun A idx ↦ decide (A.1 idx = I.fst idx)
  have hsurj : Function.Surjective f := fun b ↦ by
    refine ⟨⟨fun idx ↦ if b idx then I.fst idx else I.snd idx, fun idx ↦ ?_⟩, funext fun idx ↦ ?_⟩
    · by_cases hb : b idx <;> simp [hb]
    · dsimp only [f]
      by_cases hb : b idx = true
      · simp [hb]
      · simp [Bool.eq_false_iff.mpr hb, (hlt idx).ne']
  rw [← card_idx_bool_eq m n]
  exact Nat.card_congr (Equiv.ofBijective f ⟨vertexToBool_injective I, hsurj⟩)

/-- For even order `m` and positive dimension `0 < n`, the image of `signSet n` under `auxTensor I`
coincides with the image of `halfSignSet n hn`. -/
theorem image_auxTensor_signSet_eq_halfSignSet (hm : Even m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    auxTensor I '' signSet n = auxTensor I '' halfSignSet n hn := by
  refine Set.Subset.antisymm ?_ (Set.image_mono (halfSignSet_subset_signSet n hn))
  rintro _ ⟨z, hz, rfl⟩
  rcases mem_signSet_iff_eq_one_or_neg_one.mp hz ⟨0, hn⟩ with h1 | hm1
  · exact ⟨z, ⟨hz, h1⟩, rfl⟩
  · refine ⟨-z, ⟨neg_mem_signSet hz, ?_⟩, auxTensor_neg_sign_of_even hm I z⟩
    simp only [Pi.neg_apply, hm1, neg_neg]

/-- For even order `m` and positive dimension `0 < n`, there are at most `2 ^ (n - 1)` distinct
auxiliary tensors `auxTensor I z` as `z` ranges over `signSet n`. -/
theorem natCard_image_auxTensor_signSet_le (hm : Even m) (hn : 0 < n) (I : IntervalTensor m n) :
    Nat.card (auxTensor I '' signSet n) ≤ 2 ^ (n - 1) := by
  rw [image_auxTensor_signSet_eq_halfSignSet hm hn I, ← natCard_halfSignSet hn]
  have : Finite (halfSignSet n hn) := (finite_halfSignSet hn).to_subtype
  exact Nat.card_le_card_of_surjective
    (fun z : halfSignSet n hn ↦ ⟨auxTensor I z.1, z.1, z.2, rfl⟩)
    (fun ⟨_, z, hz, heq⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext heq⟩)

/-- For even order `m ≥ 2`, positive dimension `0 < n`, and strictly positive radius `0 < radius I`
entrywise, there are exactly `2 ^ (n - 1)` distinct auxiliary tensors `auxTensor I z` for
`z ∈ signSet n`. -/
theorem natCard_image_auxTensor_signSet_eq (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {I : IntervalTensor m n} (hΔ : ∀ idx : Fin m → Fin n, 0 < radius I idx) :
    Nat.card (auxTensor I '' signSet n) = 2 ^ (n - 1) := by
  rw [image_auxTensor_signSet_eq_halfSignSet hm_even hn I, ← natCard_halfSignSet hn]
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  have hinj : Set.InjOn (auxTensor I) (halfSignSet n hn) := by
    intro z hz w hw hzw
    funext j
    let idx : Fin m → Fin n := fun k ↦ if k = ⟨0, hm0⟩ then j else ⟨0, hn⟩
    have hprod {v : Fin n → ℝ} (hv0 : v ⟨0, hn⟩ = 1) : ∏ k : Fin m, v (idx k) = v j := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ v (idx k)) (Finset.mem_univ ⟨0, hm0⟩)]
      have hrest : ∏ k ∈ Finset.univ.erase ⟨0, hm0⟩, v (idx k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [idx, (Finset.mem_erase.mp hk).1, hv0]
      simp [idx, hrest]
    have heval := congrFun hzw idx
    rw [auxTensor_apply, auxTensor_apply, hprod hz.2, hprod hw.2] at heval
    exact mul_left_cancel₀ (hΔ idx).ne' (by linarith)
  exact (Nat.card_congr (Equiv.Set.imageOfInjOn (auxTensor I) (halfSignSet n hn) hinj)).symm

end VertexSet

/-! ### Section 3: Rayleigh quotient minimum `g(A)` and its spectral/variational properties -/

section RayleighMin
variable {m n : ℕ}

/-- The Rayleigh quotient minimum functional
`g(A) = sInf {q : ℝ | ∃ x ≠ 0, q = A.homogForm x / ∑ i, x i ^ m}` on real cubic tensors. -/
noncomputable def rayleighMin (A : CubicTensor m n ℝ) : ℝ :=
  sInf {q : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ q = A.homogForm x / ∑ i : Fin n, x i ^ m}
theorem rayleighMin_def (A : CubicTensor m n ℝ) :
    rayleighMin A =
      sInf {q : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ q = A.homogForm x / ∑ i : Fin n, x i ^ m} := rfl

private lemma sum_pow_pos_of_even_ne_zero (hm_even : Even m) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin n, x i ^ m := by
  have ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  exact Finset.sum_pos' (fun j _ ↦ hm_even.pow_nonneg (x j))
    ⟨i, Finset.mem_univ i, hm_even.pow_pos hi⟩

private lemma rayleighQuotientSet_eq_image_lpUnitSphere (hm_even : Even m) (hm0 : 0 < m)
    (A : CubicTensor m n ℝ) :
    {q : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ q = A.homogForm x / ∑ i : Fin n, x i ^ m} =
      A.homogForm '' lpUnitSphere m n := by
  ext q; constructor
  · rintro ⟨x, hx, rfl⟩
    have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even_ne_zero hm_even hx
    let r : ℝ := (∑ i : Fin n, x i ^ m) ^ ((m : ℝ)⁻¹)
    have hr_pow : r ^ m = ∑ i : Fin n, x i ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0.ne'), Real.rpow_one]
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [mem_lpUnitSphere_iff]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, hr_pow]
      exact inv_mul_cancel₀ hs.ne'
    · rw [homogForm_smul, inv_pow, hr_pow, div_eq_inv_mul]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ne_zero_of_mem_lpUnitSphere hm0 hx, by rw [mem_lpUnitSphere_iff.mp hx, div_one]⟩

/-- For even order `m ≥ 2` and positive dimension `0 < n`, `rayleighMin A` is the minimum element
of the nonzero Rayleigh quotient set `{A.homogForm x / ∑ i, x i ^ m | x ≠ 0}`. -/
theorem isLeast_rayleighMin (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    IsLeast {q : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ q = A.homogForm x / ∑ i : Fin n, x i ^ m}
      (rayleighMin A) := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  obtain ⟨x, hx, hmin⟩ := (isCompact_lpUnitSphere hm_even hm0 n).exists_isMinOn
    (nonempty_lpUnitSphere hm0 hn) (continuous_homogForm A).continuousOn
  have hleast : IsLeast (A.homogForm '' lpUnitSphere m n) (A.homogForm x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  rw [rayleighMin_def, rayleighQuotientSet_eq_image_lpUnitSphere hm_even hm0 A, hleast.csInf_eq]
  exact hleast

/-- For even order `m ≥ 2` and positive dimension `0 < n`, `rayleighMin A` equals the infimum of
`A.homogForm` on the `ℓₘ` unit sphere `lpUnitSphere m n`. -/
theorem rayleighMin_eq_sInf_lpUnitSphere (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    rayleighMin A = sInf (A.homogForm '' lpUnitSphere m n) := by
  have hleast := isLeast_rayleighMin hm_even hm hn A
  rw [rayleighQuotientSet_eq_image_lpUnitSphere hm_even (Nat.zero_lt_two.trans_le hm) A] at hleast
  exact hleast.csInf_eq.symm

/-- Global homogeneous lower bound: `rayleighMin A * ∑ i, x i ^ m ≤ A.homogForm x` for every
`x : Fin n → ℝ` when `m ≥ 2` is even and `0 < n`. -/
theorem rayleighMin_mul_sum_pow_le (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    rayleighMin A * (∑ i : Fin n, x i ^ m) ≤ A.homogForm x := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  by_cases hx : x = 0
  · subst hx; rw [homogForm_zero hm0 A]
    simp only [Pi.zero_apply, zero_pow hm0.ne', Finset.sum_const_zero, mul_zero, le_rfl]
  · have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even_ne_zero hm_even hx
    exact (le_div_iff₀ hs).mp ((isLeast_rayleighMin hm_even hm hn A).2 ⟨x, hx, rfl⟩)

/-- A general (not necessarily symmetric) real cubic tensor `A` of even order `m ≥ 2` in positive
dimension `0 < n` is positive definite if and only if `0 < rayleighMin A`. -/
theorem isPosDef_iff_rayleighMin_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) : A.IsPosDef ↔ 0 < rayleighMin A := by
  rw [isPosDef_iff]; constructor
  · intro hpos; rcases (isLeast_rayleighMin hm_even hm hn A).1 with ⟨x, hx, hq⟩
    exact hq ▸ div_pos (hpos x hx) (sum_pow_pos_of_even_ne_zero hm_even hx)
  · exact fun hmin x hx ↦ lt_of_lt_of_le (mul_pos hmin (sum_pow_pos_of_even_ne_zero hm_even hx))
      (rayleighMin_mul_sum_pow_le hm_even hm hn A x)

/-- A general (not necessarily symmetric) real cubic tensor `A` of even order `m ≥ 2` in positive
dimension `0 < n` is positive semidefinite if and only if `0 ≤ rayleighMin A`. -/
theorem isPosSemidef_iff_rayleighMin_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) : A.IsPosSemidef ↔ 0 ≤ rayleighMin A := by
  rw [isPosSemidef_iff]; constructor
  · intro hnn; rcases (isLeast_rayleighMin hm_even hm hn A).1 with ⟨x, hx, hq⟩
    exact hq ▸ div_nonneg (hnn x) (sum_pow_pos_of_even_ne_zero hm_even hx).le
  · intro hmin x
    by_cases hx : x = 0
    · subst hx; rw [homogForm_zero (Nat.zero_lt_two.trans_le hm)]
    · exact le_trans (mul_nonneg hmin (sum_pow_pos_of_even_ne_zero hm_even hx).le)
        (rayleighMin_mul_sum_pow_le hm_even hm hn A x)

/-- Symmetrization invariance of the Rayleigh quotient minimum:
`rayleighMin A = rayleighMin A.symmetrize` for every real cubic tensor `A`. -/
theorem rayleighMin_eq_symmetrize (A : CubicTensor m n ℝ) :
    rayleighMin A = rayleighMin A.symmetrize := by
  simp only [rayleighMin_def, homogForm_symmetrize]

/-- For a symmetric real cubic tensor `A` of even order `m ≥ 2` in positive dimension `0 < n`,
`rayleighMin A` equals its minimum H-eigenvalue `A.minHEigenvalue`. -/
theorem rayleighMin_eq_minHEigenvalue (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : rayleighMin A = A.minHEigenvalue := by
  rw [rayleighMin_eq_sInf_lpUnitSphere hm_even hm hn A,
    minHEigenvalue_eq_sInf_lpUnitSphere hm_even hm hn hA]

/-- For any real cubic tensor `A` of even order `m ≥ 2` in positive dimension `0 < n`,
`rayleighMin A` equals `A.symmetrize.minHEigenvalue`. -/
theorem rayleighMin_eq_minHEigenvalue_symmetrize (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A : CubicTensor m n ℝ) :
    rayleighMin A = A.symmetrize.minHEigenvalue := by
  rw [rayleighMin_eq_symmetrize,
    rayleighMin_eq_minHEigenvalue hm_even hm hn (isSymmetric_symmetrize A)]

/-- Superadditivity of the Rayleigh quotient minimum for even order `m ≥ 2` and `0 < n`:
`rayleighMin A + rayleighMin D ≤ rayleighMin (A + D)`. -/
theorem rayleighMin_add_ge (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A D : CubicTensor m n ℝ) :
    rayleighMin A + rayleighMin D ≤ rayleighMin (A + D) := by
  rcases (isLeast_rayleighMin hm_even hm hn (A + D)).1 with ⟨x, hx, hq⟩
  have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even_ne_zero hm_even hx
  rw [hq, le_div_iff₀ hs, add_mul, homogForm_add]
  exact add_le_add (rayleighMin_mul_sum_pow_le hm_even hm hn A x)
    (rayleighMin_mul_sum_pow_le hm_even hm hn D x)

/-- Perturbation bound for the Rayleigh quotient minimum in terms of the H-spectral radius of the
symmetrized perturbation (`Even m`, `2 ≤ m`, `0 < n`):
`|rayleighMin (A + D) - rayleighMin A| ≤ D.symmetrize.hSpectralRadius`. -/
theorem abs_rayleighMin_add_sub_le_hSpectralRadius (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (A D : CubicTensor m n ℝ) :
    |rayleighMin (A + D) - rayleighMin A| ≤ D.symmetrize.hSpectralRadius := by
  have h1 : rayleighMin A + rayleighMin D ≤ rayleighMin (A + D) :=
    rayleighMin_add_ge hm_even hm hn A D
  have h2 : rayleighMin (A + D) + rayleighMin (-D) ≤ rayleighMin A := by
    simpa only [add_neg_cancel_right] using rayleighMin_add_ge hm_even hm hn (A + D) (-D)
  have hD : rayleighMin D = D.symmetrize.minHEigenvalue :=
    rayleighMin_eq_minHEigenvalue_symmetrize hm_even hm hn D
  have hnegD : rayleighMin (-D) = -D.symmetrize.maxHEigenvalue := by
    rw [rayleighMin_eq_minHEigenvalue_symmetrize hm_even hm hn (-D), symmetrize_neg,
      minHEigenvalue_neg]
  rw [hD] at h1
  rw [hnegD] at h2
  rw [hSpectralRadius_eq_max hm_even hm hn (isSymmetric_symmetrize D)]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le D.symmetrize.minHEigenvalue,
      le_max_left |D.symmetrize.minHEigenvalue| |D.symmetrize.maxHEigenvalue|]
  · linarith [le_abs_self D.symmetrize.maxHEigenvalue,
      le_max_right |D.symmetrize.minHEigenvalue| |D.symmetrize.maxHEigenvalue|]

/-- The Rayleigh quotient minimum functional `rayleighMin` is continuous on `CubicTensor m n ℝ`
whenever `m ≥ 2` is even and `0 < n`. -/
theorem continuous_rayleighMin (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) :
    Continuous (rayleighMin (m := m) (n := n)) := by
  rw [continuous_iff_continuousAt]; intro A; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let φ : CubicTensor m n ℝ → ℝ := fun B ↦ ∑ idx : Fin m → Fin n, |(B - A).symmetrize idx|
  have hφ_cont : Continuous φ := by simp only [φ, symmetrize_apply, Pi.sub_apply]; fun_prop
  have hφ_zero : φ A = 0 := by simp [φ]
  have hφ_tendsto : Filter.Tendsto φ (nhds A) (nhds 0) := hφ_zero ▸ hφ_cont.continuousAt
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun B ↦ ?_) hφ_tendsto
  rw [Real.norm_eq_abs]
  have hpert := abs_rayleighMin_add_sub_le_hSpectralRadius hm_even hm hn A (B - A)
  rw [add_sub_cancel] at hpert
  exact hpert.trans (hSpectralRadius_le_sum_abs (Nat.zero_lt_two.trans_le hm) (B - A).symmetrize)

/-- Pointwise homogeneous-form lower bound over an interval tensor `I`: for any `A ∈ I` and vector
`x : Fin n → ℝ`, `(auxTensor I (signVec x)).homogForm x ≤ A.homogForm x`. -/
theorem homogForm_auxTensor_signVec_le {I : IntervalTensor m n} {A : CubicTensor m n ℝ}
    (hA : A ∈ I) (x : Fin n → ℝ) :
    (auxTensor I (signVec x)).homogForm x ≤ A.homogForm x := by
  rw [homogForm_auxTensor_signVec I x, sub_le_iff_le_add]
  have hbound : (center I).homogForm x - A.homogForm x ≤
      ∑ idx : Fin m → Fin n, radius I idx * ∏ k : Fin m, |x (idx k)| := by
    rw [← homogForm_sub, homogForm_def]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    calc (center I - A) idx * ∏ k : Fin m, x (idx k)
        ≤ |(center I - A) idx * ∏ k : Fin m, x (idx k)| := le_abs_self _
      _ = |A idx - center I idx| * ∏ k : Fin m, |x (idx k)| := by
          rw [Pi.sub_apply, abs_mul, abs_sub_comm, Finset.abs_prod]
      _ ≤ radius I idx * ∏ k : Fin m, |x (idx k)| :=
          mul_le_mul_of_nonneg_right (mem_iff_abs_sub_center_le_radius.mp hA idx)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  linarith

/-- For every `A ∈ I` (`Even m`, `2 ≤ m`, `0 < n`), some sign vector `z ∈ signSet n` satisfies
`rayleighMin (auxTensor I z) ≤ rayleighMin A`. -/
theorem exists_mem_signSet_rayleighMin_auxTensor_le (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {I : IntervalTensor m n} {A : CubicTensor m n ℝ} (hA : A ∈ I) :
    ∃ z ∈ signSet n, rayleighMin (auxTensor I z) ≤ rayleighMin A := by
  rcases (isLeast_rayleighMin hm_even hm hn A).1 with ⟨x, hx, hq⟩
  have hs : 0 < ∑ i : Fin n, x i ^ m := sum_pow_pos_of_even_ne_zero hm_even hx
  refine ⟨signVec x, signVec_mem_signSet x, ?_⟩
  calc rayleighMin (auxTensor I (signVec x))
      ≤ (auxTensor I (signVec x)).homogForm x / ∑ i : Fin n, x i ^ m :=
        (isLeast_rayleighMin hm_even hm hn (auxTensor I (signVec x))).2 ⟨x, hx, rfl⟩
    _ ≤ A.homogForm x / ∑ i : Fin n, x i ^ m :=
        div_le_div_of_nonneg_right (homogForm_auxTensor_signVec_le hA x) hs.le
    _ = rayleighMin A := hq.symm

/-- Attainment of the minimum Rayleigh quotient over an interval tensor `I` (`Even m`, `2 ≤ m`,
`0 < n`) at an auxiliary vertex tensor `auxTensor I z` for some `z ∈ signSet n`. -/
theorem exists_mem_signSet_isLeast_rayleighMin (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    ∃ z ∈ signSet n,
      IsLeast (rayleighMin '' (I : Set (CubicTensor m n ℝ))) (rayleighMin (auxTensor I z)) ∧
        IsLeast ((fun w ↦ rayleighMin (auxTensor I w)) '' signSet n)
          (rayleighMin (auxTensor I z)) := by
  obtain ⟨z, hz_fin, hz_min⟩ := Finset.exists_min_image (signFinset n)
    (fun w ↦ rayleighMin (auxTensor I w)) (nonempty_signFinset n)
  have hz : z ∈ signSet n := mem_signFinset_iff.mp hz_fin
  have hmin_sign : ∀ w ∈ signSet n, rayleighMin (auxTensor I z) ≤ rayleighMin (auxTensor I w) :=
    fun w hw ↦ hz_min w (mem_signFinset_iff.mpr hw)
  refine ⟨z, hz, ⟨⟨auxTensor I z, auxTensor_mem I hz, rfl⟩, ?_⟩,
    ⟨⟨z, hz, rfl⟩, ?_⟩⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨w, hw, hle⟩ := exists_mem_signSet_rayleighMin_auxTensor_le hm_even hm hn hA
    exact (hmin_sign w hw).trans hle
  · rintro _ ⟨w, hw, rfl⟩
    exact hmin_sign w hw

/-- For every interval tensor `I` of even order `m ≥ 2` in positive dimension `0 < n`, the minimum
of `rayleighMin` over `I` equals the minimum of `rayleighMin (auxTensor I z)` over
`z ∈ signSet n`. -/
theorem sInf_rayleighMin_coe_eq_auxTensor (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ))) =
      sInf ((fun z ↦ rayleighMin (auxTensor I z)) '' signSet n) := by
  obtain ⟨_, _, h1, h2⟩ := exists_mem_signSet_isLeast_rayleighMin hm_even hm hn I
  exact h1.csInf_eq.trans h2.csInf_eq.symm

/-- For every interval tensor `I` of even order `m ≥ 2` in positive dimension `0 < n`, the minimum
of `rayleighMin` over `I` coincides with the minimum of `rayleighMin` over its associated symmetric
interval tensor `symmetrizeInterval I`. -/
theorem sInf_rayleighMin_coe_eq_symmetrizeInterval (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ))) =
      sInf (rayleighMin '' (symmetrizeInterval I : Set (CubicTensor m n ℝ))) := by
  rw [sInf_rayleighMin_coe_eq_auxTensor hm_even hm hn I,
    sInf_rayleighMin_coe_eq_auxTensor hm_even hm hn (symmetrizeInterval I)]
  refine congrArg sInf (congrArg (· '' signSet n) (funext fun z ↦ ?_))
  rw [auxTensor_symmetrizeInterval I z, ← rayleighMin_eq_symmetrize]

end RayleighMin

/-! ### Section 4: Characterizations of interval positive (semi-)definiteness and witnesses -/

section Characterizations
variable {m n : ℕ}

/-- An interval tensor `I` of even order `m ≥ 2` in positive dimension `0 < n` is positive definite
if and only if `0 < sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ)))`. -/
theorem isIntervalPosDef_iff_sInf_rayleighMin_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    IsIntervalPosDef I ↔ 0 < sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ))) := by
  obtain ⟨z, hz, hLeastI, _⟩ := exists_mem_signSet_isLeast_rayleighMin hm_even hm hn I
  rw [hLeastI.csInf_eq, isIntervalPosDef_iff]
  exact ⟨fun hI ↦ (isPosDef_iff_rayleighMin_pos hm_even hm hn _).mp (hI _ (auxTensor_mem I hz)),
    fun hpos A hA ↦ (isPosDef_iff_rayleighMin_pos hm_even hm hn A).mpr
      (lt_of_lt_of_le hpos (hLeastI.2 ⟨A, hA, rfl⟩))⟩

/-- An interval tensor `I` of even order `m ≥ 2` in positive dimension `0 < n` is positive
semidefinite if and only if `0 ≤ sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ)))`. -/
theorem isIntervalPosSemidef_iff_sInf_rayleighMin_nonneg (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) (I : IntervalTensor m n) :
    IsIntervalPosSemidef I ↔ 0 ≤ sInf (rayleighMin '' (I : Set (CubicTensor m n ℝ))) := by
  obtain ⟨z, hz, hLeastI, _⟩ := exists_mem_signSet_isLeast_rayleighMin hm_even hm hn I
  rw [hLeastI.csInf_eq, isIntervalPosSemidef_iff]
  exact ⟨fun hI ↦
      (isPosSemidef_iff_rayleighMin_nonneg hm_even hm hn _).mp (hI _ (auxTensor_mem I hz)),
    fun hnn A hA ↦ (isPosSemidef_iff_rayleighMin_nonneg hm_even hm hn A).mpr
      (le_trans hnn (hLeastI.2 ⟨A, hA, rfl⟩))⟩

/-- An interval tensor `I` (`Even m`, `2 ≤ m`, `0 < n`) is positive definite if and only if its
associated symmetric interval tensor `symmetrizeInterval I` is positive definite. -/
theorem isIntervalPosDef_iff_symmetrizeInterval (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    IsIntervalPosDef I ↔ IsIntervalPosDef (symmetrizeInterval I) := by
  rw [isIntervalPosDef_iff_sInf_rayleighMin_pos hm_even hm hn I,
    isIntervalPosDef_iff_sInf_rayleighMin_pos hm_even hm hn (symmetrizeInterval I),
    sInf_rayleighMin_coe_eq_symmetrizeInterval hm_even hm hn I]

/-- An interval tensor `I` (`Even m`, `2 ≤ m`, `0 < n`) is positive definite if and only if every
auxiliary vertex tensor `auxTensor I z` (`z ∈ signSet n`) is positive definite. -/
@[grind =] theorem isIntervalPosDef_iff_forall_auxTensor (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) (I : IntervalTensor m n) :
    IsIntervalPosDef I ↔ ∀ z ∈ signSet n, (auxTensor I z).IsPosDef := by
  refine ⟨fun hI z hz ↦ hI (auxTensor I z) (auxTensor_mem I hz), fun hall ↦ ?_⟩
  obtain ⟨z, hz, hLeastI, _⟩ := exists_mem_signSet_isLeast_rayleighMin hm_even hm hn I
  rw [isIntervalPosDef_iff_sInf_rayleighMin_pos hm_even hm hn I, hLeastI.csInf_eq]
  exact (isPosDef_iff_rayleighMin_pos hm_even hm hn _).mp (hall z hz)

/-- `2 ^ (n - 1)`-tensor criterion for interval positive definiteness (`Even m`, `2 ≤ m`, `0 < n`):
`I` is positive definite if and only if `(auxTensor I z).IsPosDef` for all
`z ∈ halfSignSet n hn`. -/
theorem isIntervalPosDef_iff_forall_halfSignSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    IsIntervalPosDef I ↔ ∀ z ∈ halfSignSet n hn, (auxTensor I z).IsPosDef := by
  rw [isIntervalPosDef_iff_forall_auxTensor hm_even hm hn I]
  refine ⟨fun h z hz ↦ h z (halfSignSet_subset_signSet n hn hz), fun h z hz ↦ ?_⟩
  have hmem : auxTensor I z ∈ auxTensor I '' halfSignSet n hn :=
    image_auxTensor_signSet_eq_halfSignSet hm_even hn I ▸ ⟨z, hz, rfl⟩
  rcases hmem with ⟨w, hw, hwz⟩; exact hwz ▸ h w hw

/-- An interval tensor `I` (`Even m`, `2 ≤ m`, `0 < n`) is positive semidefinite if and only if its
associated symmetric interval tensor `symmetrizeInterval I` is positive semidefinite. -/
theorem isIntervalPosSemidef_iff_symmetrizeInterval (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    IsIntervalPosSemidef I ↔ IsIntervalPosSemidef (symmetrizeInterval I) := by
  rw [isIntervalPosSemidef_iff_sInf_rayleighMin_nonneg hm_even hm hn I,
    isIntervalPosSemidef_iff_sInf_rayleighMin_nonneg hm_even hm hn (symmetrizeInterval I),
    sInf_rayleighMin_coe_eq_symmetrizeInterval hm_even hm hn I]

/-- An interval tensor `I` (`Even m`, `2 ≤ m`, `0 < n`) is positive semidefinite if and only if
every auxiliary vertex tensor `auxTensor I z` (`z ∈ signSet n`) is positive semidefinite. -/
@[grind =] theorem isIntervalPosSemidef_iff_forall_auxTensor (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) (I : IntervalTensor m n) :
    IsIntervalPosSemidef I ↔ ∀ z ∈ signSet n, (auxTensor I z).IsPosSemidef := by
  refine ⟨fun hI z hz ↦ hI (auxTensor I z) (auxTensor_mem I hz), fun hall ↦ ?_⟩
  obtain ⟨z, hz, hLeastI, _⟩ := exists_mem_signSet_isLeast_rayleighMin hm_even hm hn I
  rw [isIntervalPosSemidef_iff_sInf_rayleighMin_nonneg hm_even hm hn I, hLeastI.csInf_eq]
  exact (isPosSemidef_iff_rayleighMin_nonneg hm_even hm hn _).mp (hall z hz)

/-- `2 ^ (n - 1)`-tensor criterion for interval positive semidefiniteness (`Even m`, `2 ≤ m`,
`0 < n`): `I` is positive semidefinite if and only if `(auxTensor I z).IsPosSemidef` for all
`z ∈ halfSignSet n hn`. -/
theorem isIntervalPosSemidef_iff_forall_halfSignSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    IsIntervalPosSemidef I ↔ ∀ z ∈ halfSignSet n hn, (auxTensor I z).IsPosSemidef := by
  rw [isIntervalPosSemidef_iff_forall_auxTensor hm_even hm hn I]
  refine ⟨fun h z hz ↦ h z (halfSignSet_subset_signSet n hn hz), fun h z hz ↦ ?_⟩
  have hmem : auxTensor I z ∈ auxTensor I '' halfSignSet n hn :=
    image_auxTensor_signSet_eq_halfSignSet hm_even hn I ▸ ⟨z, hz, rfl⟩
  rcases hmem with ⟨w, hw, hwz⟩; exact hwz ▸ h w hw

/-- Three-way equivalence for interval positive definiteness (`Even m`, `2 ≤ m`, `0 < n`) between
`IsIntervalPosDef I`, `IsIntervalPosDef (symmetrizeInterval I)`, and positive definiteness of all
auxiliary tensors `auxTensor I z` (`z ∈ signSet n`). -/
theorem tfae_isIntervalPosDef (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    [IsIntervalPosDef I, IsIntervalPosDef (symmetrizeInterval I),
      ∀ z ∈ signSet n, (auxTensor I z).IsPosDef].TFAE := by
  have h12 := isIntervalPosDef_iff_symmetrizeInterval hm_even hm hn I
  have h13 := isIntervalPosDef_iff_forall_auxTensor hm_even hm hn I
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto

/-- Three-way equivalence for interval positive semidefiniteness (`Even m`, `2 ≤ m`, `0 < n`)
between `IsIntervalPosSemidef I`, `IsIntervalPosSemidef (symmetrizeInterval I)`, and positive
semidefiniteness of all auxiliary tensors `auxTensor I z` (`z ∈ signSet n`). -/
theorem tfae_isIntervalPosSemidef (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    (I : IntervalTensor m n) :
    [IsIntervalPosSemidef I, IsIntervalPosSemidef (symmetrizeInterval I),
      ∀ z ∈ signSet n, (auxTensor I z).IsPosSemidef].TFAE := by
  have h12 := isIntervalPosSemidef_iff_symmetrizeInterval hm_even hm hn I
  have h13 := isIntervalPosSemidef_iff_forall_auxTensor hm_even hm hn I
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto

/-- Spectral criterion for symmetric interval tensors (`Even m`, `2 ≤ m`, `0 < n`): `I` is positive
definite iff `0 < (auxTensor I z).minHEigenvalue` for all `z ∈ halfSignSet n hn`. -/
theorem IsSymmetricTensor.isIntervalPosDef_iff_forall_halfSignSet_minHEigenvalue_pos
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) :
    IsIntervalPosDef I ↔
      ∀ z ∈ halfSignSet n hn, 0 < (auxTensor I z).minHEigenvalue := by
  rw [isIntervalPosDef_iff_forall_halfSignSet hm_even hm hn I]
  refine forall₂_congr fun z _ ↦ ?_
  exact isPosDef_iff_minHEigenvalue_pos hm_even hm hn (hI.isSymmetric_auxTensor z)

/-- Spectral criterion for symmetric interval tensors (`Even m`, `2 ≤ m`, `0 < n`): `I` is positive
semidefinite iff `0 ≤ (auxTensor I z).minHEigenvalue` for all `z ∈ halfSignSet n hn`. -/
theorem IsSymmetricTensor.isIntervalPosSemidef_iff_forall_halfSignSet_minHEigenvalue_nonneg
    (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n) {I : IntervalTensor m n}
    (hI : IsSymmetricTensor I) :
    IsIntervalPosSemidef I ↔
      ∀ z ∈ halfSignSet n hn, 0 ≤ (auxTensor I z).minHEigenvalue := by
  rw [isIntervalPosSemidef_iff_forall_halfSignSet hm_even hm hn I]
  refine forall₂_congr fun z _ ↦ ?_
  exact isPosSemidef_iff_minHEigenvalue_nonneg hm_even hm hn (hI.isSymmetric_auxTensor z)

end Characterizations

/-! ### Section 5: Non-degenerate 4th-order 2-dimensional positive definite witness -/

section Witness

/-- Concrete non-singleton 4th-order, 2-dimensional interval tensor centered at `identity 4 2` with
uniform entrywise radius `1 / 16`. -/
noncomputable def posDefIntervalWitness : IntervalTensor 4 2 :=
  ofCenterRadius (identity 4 2) (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ by norm_num)
theorem posDefIntervalWitness_def :
    posDefIntervalWitness =
      ofCenterRadius (identity 4 2) (fun _ ↦ (1 / 16 : ℝ)) (fun _ ↦ by norm_num) := rfl

/-- Every entry of the radius of `posDefIntervalWitness` is strictly positive. -/
theorem radius_pos_posDefIntervalWitness (idx : Fin 4 → Fin 2) :
    0 < radius posDefIntervalWitness idx := by
  rw [posDefIntervalWitness_def, radius_ofCenterRadius]; norm_num
/-- Every entry of `posDefIntervalWitness.fst` is strictly less than the corresponding entry of
`posDefIntervalWitness.snd`. -/
theorem fst_lt_snd_posDefIntervalWitness (idx : Fin 4 → Fin 2) :
    posDefIntervalWitness.fst idx < posDefIntervalWitness.snd idx := by
  rw [posDefIntervalWitness_def, fst_ofCenterRadius, snd_ofCenterRadius, Pi.sub_apply, Pi.add_apply]
  linarith
/-- `posDefIntervalWitness` is a genuine non-singleton interval tensor (`fst ≠ snd`). -/
theorem fst_ne_snd_posDefIntervalWitness :
    posDefIntervalWitness.fst ≠ posDefIntervalWitness.snd := fun h ↦
  (fst_lt_snd_posDefIntervalWitness (fun _ ↦ 0)).ne (congrFun h (fun _ ↦ 0))
/-- The vertex set of `posDefIntervalWitness` has `2 ^ (2 ^ 4) = 65536` extreme tensors. -/
theorem natCard_vertexSet_posDefIntervalWitness :
    Nat.card (vertexSet posDefIntervalWitness) = 65536 := by
  rw [natCard_vertexSet_eq_of_lt fst_lt_snd_posDefIntervalWitness]; norm_num
/-- `posDefIntervalWitness` has only `2 ^ (2 - 1) = 2` distinct auxiliary sign tensors. -/
theorem natCard_image_auxTensor_posDefIntervalWitness :
    Nat.card (auxTensor posDefIntervalWitness '' signSet 2) = 2 := by
  rw [natCard_image_auxTensor_signSet_eq (by decide) (by decide) (by decide)
    radius_pos_posDefIntervalWitness]; norm_num

private lemma homogForm_const_four_two (c : ℝ) (y : Fin 2 → ℝ) :
    homogForm (fun _ : Fin 4 → Fin 2 ↦ c) y = c * (y 0 + y 1) ^ 4 := by
  rw [homogForm_def, ← Finset.mul_sum]; congr 1
  have hprod : (∏ _k : Fin 4, ∑ j : Fin 2, y j) =
      ∑ idx : Fin 4 → Fin 2, ∏ k : Fin 4, y (idx k) := by
    simpa [Fintype.piFinset_univ] using Fintype.prod_sum fun (_ : Fin 4) (j : Fin 2) ↦ y j
  rw [← hprod, Fin.sum_univ_two, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Verification that the non-singleton 4th-order interval tensor `posDefIntervalWitness` is
positive definite by checking the `2` auxiliary tensors indexed by `halfSignSet 2`. -/
theorem isIntervalPosDef_posDefIntervalWitness :
    IsIntervalPosDef posDefIntervalWitness := by
  rw [isIntervalPosDef_iff_forall_halfSignSet (by decide) (by decide) (by decide)]
  intro z hz; rw [isPosDef_iff]; intro x hx
  rw [auxTensor_def, posDefIntervalWitness_def, center_ofCenterRadius, radius_ofCenterRadius,
    homogForm_sub, identity_def, homogForm_diagonal (by decide), Fin.sum_univ_two,
    one_mul, one_mul, homogForm_allModeMatrixProd, homogForm_const_four_two]
  set y : Fin 2 → ℝ := (signDiag z)ᵀ *ᵥ x with hy_def
  have hy_coord (i : Fin 2) : y i = z i * x i := by
    rw [hy_def, signDiag_transpose, signDiag_def, Matrix.mulVec_diagonal]
  have hy_pow (i : Fin 2) : y i ^ 4 = x i ^ 4 := by
    rw [hy_coord, mul_pow]
    have hz2 : z i ^ 2 = 1 := by rw [sq, mul_self_of_mem_signSet hz.1 i]
    have hz4 : z i ^ 4 = 1 := by calc
      z i ^ 4 = (z i ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hz2]; norm_num
    rw [hz4, one_mul]
  have hquartic : (y 0 + y 1) ^ 4 ≤ 8 * (x 0 ^ 4 + x 1 ^ 4) := by
    rw [← hy_pow 0, ← hy_pow 1]
    linarith [sq_nonneg ((y 0 - y 1) ^ 2), sq_nonneg (y 0 ^ 2 - y 1 ^ 2),
      show 8 * (y 0 ^ 4 + y 1 ^ 4) - (y 0 + y 1) ^ 4 =
        ((y 0 - y 1) ^ 2) ^ 2 + 6 * (y 0 ^ 2 - y 1 ^ 2) ^ 2 by ring]
  have hsum_pos : 0 < x 0 ^ 4 + x 1 ^ 4 := by
    have h := sum_pow_pos_of_even_ne_zero (m := 4) (by decide) hx
    rwa [Fin.sum_univ_two] at h
  linarith

end Witness

end Papers.arxiv_2509_11540
