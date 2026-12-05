module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Bhardwaj, "Tensor tomography for a
   set of generalized V-line transforms in $\mathbb{R}^2$", arXiv:2502.05128,
   https://arxiv.org/abs/2502.05128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.PlanarProjection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.GroupTheory.Perm.Sign

/-!
# Foundations for Generalized V-Line Tensor Tomography in $\mathbb{R}^2$

This module formalizes the foundational objects and integral operators for tensor tomography of
generalized V-line transforms in the Euclidean plane:
1. Symmetric $m$-tensors `SymmetricTensor m` on $\mathbb{R}^2$, equipped with algebraic and normed
   space structures, transposition-based smart constructor `SymmetricTensor.ofSwap`, component
   extraction `SymmetricTensor.comp`, Frobenius/Einstein inner product `SymmetricTensor.frobInner`,
   symmetrized mixed products `SymmetricTensor.mixedSymProd`, and the contraction identity
   `SymmetricTensor.frobInner_mixedSymProd`.
2. Smooth compactly supported fields on open disks `IsSmoothCompactInDisk R`, with
   support-vanishing, strict-radius shrinkage, disk monotonicity, and continuous linear
   post-composition lemmas.
3. Broken-ray geometry in $\mathbb{R}^2$: boundary entry point `circlePoint`, inward radial and
   normal unit vectors `inwardRadial` and `inwardRadialPerp`, scattered unit vectors `scatteredDir`
   and `scatteredDirPerp`, and the broken-ray locus `brokenRaySet`.
4. Generalized V-line transforms (`mixedVLineTransform`, `longitudinalVLineTransform`,
   `transverseVLineTransform`), straight-line tensor ray transforms (`mixedRayTransform`,
   `longitudinalRayTransform`, `transverseRayTransform`), the scalar Radon transform
   `scalarRadonTransform` with its bridge to `MeasureTheory.planarRadonTransform`, and a
   non-degeneracy witness `exists_nondegenerate_symmetricTensor2_witness`.

## Source correspondence

From `main.tex` (Section 2.1):
- Symmetric $m$-tensor space $S^m(\mathbb{R}^2)$, Frobenius inner product, and symmetric powers
  $\mathbf{u}^m$ and $(\mathbf{u}^\perp)^k \mathbf{u}^{m-k}$: `SymmetricTensor`,
  `SymmetricTensor.ofSwap`, `SymmetricTensor.comp`, `SymmetricTensor.frobInner`, `mixedDirVec`,
  `SymmetricTensor.mixedSymProd`, `SymmetricTensor.symPow`,
  `SymmetricTensor.frobInner_mixedSymProd`.
- Smooth compactly supported tensor fields $C_0^\infty(\mathbb{D}_R; S^m(\mathbb{R}^2))$:
  `IsSmoothCompactInDisk`, `eq_zero_of_norm_ge_of_isSmoothCompactInDisk`,
  `exists_radius_lt_of_isSmoothCompactInDisk`, `isSmoothCompactInDisk_mono`,
  `isSmoothCompactInDisk_comp`.
- Broken-ray geometry $BR(\phi, d)$ and unit frames $\mathbf{x}_\phi, \mathbf{u}_\phi,
  \mathbf{u}_\phi^\perp, \mathbf{v}_\phi, \mathbf{v}_\phi^\perp$: `circlePoint`, `inwardRadial`,
  `inwardRadialPerp`, `scatteredDir`, `scatteredDirPerp`, `brokenRaySet`.
- Longitudinal, transverse, and mixed V-line transforms $\mathcal{L}, \mathcal{T},
  \mathcal{M}^{(k)}$: `longitudinalVLineTransform`, `transverseVLineTransform`,
  `mixedVLineTransform`, and the $k = 0, m$ reduction identities.
- Longitudinal, transverse, and mixed ray transforms $\mathcal{I}, \mathcal{J}, \mathcal{K}^{(k)}$
  and scalar Radon transform $\mathcal{R}$: `rayUnitNormal`, `rayUnitTangent`,
  `longitudinalRayTransform`, `transverseRayTransform`, `mixedRayTransform`, `scalarRadonTransform`,
  `scalarRadonTransform_eq_planarRadonTransform`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2502_05128

section SymmetricTensors

/-- A symmetric $m$-tensor on $\mathbb{R}^2$, represented as a permutation-invariant continuous
$m$-multilinear real-valued functional on `EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure SymmetricTensor (m : ℕ) where
  /-- The underlying continuous multilinear functional on $(\mathbb{R}^2)^m$. -/
  toContinuousMultilinearMap :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ
  /-- Invariance under arbitrary permutations of the $m$ vector arguments. -/
  symm : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin 2)),
    toContinuousMultilinearMap (v ∘ σ) = toContinuousMultilinearMap v

namespace SymmetricTensor

variable {m : ℕ}

instance instFunLike :
    FunLike (SymmetricTensor m) (Fin m → EuclideanSpace ℝ (Fin 2)) ℝ where
  coe T := T.toContinuousMultilinearMap
  coe_injective T S h := by
    cases T
    cases S
    congr
    exact ContinuousMultilinearMap.ext (congrFun h)

/-- Function-extensionality for symmetric $m$-tensors. -/
theorem ext_apply {T S : SymmetricTensor m} (h : ∀ v, T v = S v) : T = S :=
  DFunLike.ext T S h

/-- Injectivity of coercion to `ContinuousMultilinearMap`. -/
theorem toContinuousMultilinearMap_injective :
    Function.Injective (toContinuousMultilinearMap : SymmetricTensor m → _) :=
  fun _ _ h ↦ SymmetricTensor.ext h

@[simp]
theorem coe_toContinuousMultilinearMap (T : SymmetricTensor m) :
    (T.toContinuousMultilinearMap : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ) = T :=
  rfl

@[simp]
theorem coe_mk (f : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
    (hf : ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → EuclideanSpace ℝ (Fin 2)), f (v ∘ σ) = f v) :
    (mk f hf : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ) = f :=
  rfl

/-- Permutation invariance of evaluation of a symmetric $m$-tensor. -/
theorem apply_perm (T : SymmetricTensor m) (σ : Equiv.Perm (Fin m))
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) : T (v ∘ σ) = T v :=
  T.symm σ v

instance instZero : Zero (SymmetricTensor m) where
  zero := ⟨0, fun _ _ ↦ rfl⟩

@[simp]
theorem zero_apply (v : Fin m → EuclideanSpace ℝ (Fin 2)) : (0 : SymmetricTensor m) v = 0 :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_zero :
    (0 : SymmetricTensor m).toContinuousMultilinearMap = 0 :=
  rfl

instance instAdd : Add (SymmetricTensor m) where
  add T S :=
    ⟨T.toContinuousMultilinearMap + S.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.add_apply]
      rw [T.symm σ v, S.symm σ v]⟩

@[simp]
theorem add_apply (T S : SymmetricTensor m) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (T + S) v = T v + S v :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_add (T S : SymmetricTensor m) :
    (T + S).toContinuousMultilinearMap =
      T.toContinuousMultilinearMap + S.toContinuousMultilinearMap :=
  rfl

instance instNeg : Neg (SymmetricTensor m) where
  neg T :=
    ⟨-T.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.neg_apply]
      rw [T.symm σ v]⟩

@[simp]
theorem neg_apply (T : SymmetricTensor m) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (-T) v = -T v :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_neg (T : SymmetricTensor m) :
    (-T).toContinuousMultilinearMap = -T.toContinuousMultilinearMap :=
  rfl

instance instSub : Sub (SymmetricTensor m) where
  sub T S :=
    ⟨T.toContinuousMultilinearMap - S.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.sub_apply]
      rw [T.symm σ v, S.symm σ v]⟩

@[simp]
theorem sub_apply (T S : SymmetricTensor m) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (T - S) v = T v - S v :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_sub (T S : SymmetricTensor m) :
    (T - S).toContinuousMultilinearMap =
      T.toContinuousMultilinearMap - S.toContinuousMultilinearMap :=
  rfl

instance instSMulNat : SMul ℕ (SymmetricTensor m) where
  smul n T :=
    ⟨n • T.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.smul_apply]
      rw [T.symm σ v]⟩

instance instSMulInt : SMul ℤ (SymmetricTensor m) where
  smul z T :=
    ⟨z • T.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.smul_apply]
      rw [T.symm σ v]⟩

instance instSMulReal : SMul ℝ (SymmetricTensor m) where
  smul c T :=
    ⟨c • T.toContinuousMultilinearMap, fun σ v ↦ by
      simp only [_root_.smul_apply]
      rw [T.symm σ v]⟩

@[simp]
theorem smul_apply (c : ℝ) (T : SymmetricTensor m) (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (c • T) v = c * T v :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_smul (c : ℝ) (T : SymmetricTensor m) :
    (c • T).toContinuousMultilinearMap = c • T.toContinuousMultilinearMap :=
  rfl

instance instAddCommGroup : AddCommGroup (SymmetricTensor m) :=
  { toContinuousMultilinearMap_injective.addCommGroup
      toContinuousMultilinearMap rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    add := (· + ·)
    zero := 0
    neg := Neg.neg
    sub := Sub.sub
    nsmul := (· • ·)
    zsmul := (· • ·) }

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → SymmetricTensor m)
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-- Additive homomorphism embedding `SymmetricTensor m` into `ContinuousMultilinearMap`. -/
def toContinuousMultilinearMapAddHom :
    SymmetricTensor m →+
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ where
  toFun := toContinuousMultilinearMap
  map_zero' := rfl
  map_add' _ _ := rfl

instance instModule : Module ℝ (SymmetricTensor m) :=
  { toContinuousMultilinearMap_injective.module ℝ toContinuousMultilinearMapAddHom
      (fun _ _ ↦ rfl) with
    smul := (· • ·) }

/-- Linear embedding of `SymmetricTensor m` into `ContinuousMultilinearMap`. -/
def toContinuousMultilinearMapLinearMap :
    SymmetricTensor m →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ where
  toFun := toContinuousMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (SymmetricTensor m) where
  toPseudoMetricSpace := .induced toContinuousMultilinearMap inferInstance
  __ := SeminormedAddCommGroup.induced _ _ toContinuousMultilinearMapAddHom
  norm T := ‖T.toContinuousMultilinearMap‖

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SymmetricTensor m) :=
  NormedAddCommGroup.ofSeparation fun _ hT ↦
    toContinuousMultilinearMap_injective <| norm_eq_zero.mp hT

instance instNormedSpace : NormedSpace ℝ (SymmetricTensor m) where
  norm_smul_le c T := norm_smul_le c T.toContinuousMultilinearMap

@[simp]
theorem norm_toContinuousMultilinearMap (T : SymmetricTensor m) :
    ‖T.toContinuousMultilinearMap‖ = ‖T‖ :=
  rfl

/-- Smart constructor building a `SymmetricTensor m` from a continuous multilinear map that is
invariant under all transpositions `Equiv.swap i j`. -/
def ofSwap
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
    (hswap : ∀ (i j : Fin m) (v : Fin m → EuclideanSpace ℝ (Fin 2)),
      f (v ∘ Equiv.swap i j) = f v) :
    SymmetricTensor m where
  toContinuousMultilinearMap := f
  symm σ := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro v; rfl
    | swap_mul τ i j _ ih =>
      intro v
      change f (v ∘ (Equiv.swap i j ∘ τ)) = f v
      rw [← Function.comp_assoc, ih, hswap]

/-- Component extraction $T_{i_1 \cdots i_m}$ of a symmetric $m$-tensor relative to the standard
orthonormal basis of $\mathbb{R}^2$. -/
noncomputable def comp (T : SymmetricTensor m) (idx : Fin m → Fin 2) : ℝ :=
  T (fun k ↦ EuclideanSpace.single (idx k) (1 : ℝ))

lemma comp_def (T : SymmetricTensor m) :
    T.comp = fun idx : Fin m → Fin 2 ↦ T (fun k ↦ EuclideanSpace.single (idx k) (1 : ℝ)) := rfl

@[simp low, grind =]
theorem comp_apply (T : SymmetricTensor m) (idx : Fin m → Fin 2) :
    T.comp idx = T (fun k ↦ EuclideanSpace.single (idx k) (1 : ℝ)) := rfl

theorem comp_perm (T : SymmetricTensor m) (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin 2) :
    T.comp (idx ∘ σ) = T.comp idx :=
  T.symm σ (fun k ↦ EuclideanSpace.single (idx k) (1 : ℝ))

@[simp]
theorem comp_zero (idx : Fin m → Fin 2) : (0 : SymmetricTensor m).comp idx = 0 := rfl

@[simp]
theorem comp_add (T S : SymmetricTensor m) (idx : Fin m → Fin 2) :
    (T + S).comp idx = T.comp idx + S.comp idx := rfl

@[simp]
theorem comp_neg (T : SymmetricTensor m) (idx : Fin m → Fin 2) :
    (-T).comp idx = -T.comp idx := rfl

@[simp]
theorem comp_sub (T S : SymmetricTensor m) (idx : Fin m → Fin 2) :
    (T - S).comp idx = T.comp idx - S.comp idx := rfl

@[simp]
theorem comp_smul (c : ℝ) (T : SymmetricTensor m) (idx : Fin m → Fin 2) :
    (c • T).comp idx = c * T.comp idx := rfl

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = ∑ i : Fin 2, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; fin_cases j <;> simp [EuclideanSpace.single]

/-- Expansion of $T(w_1, \dots, w_m)$ in terms of standard basis components of $T$ and $w_j$. -/
theorem apply_eq_sum_comp (T : SymmetricTensor m)
    (w : Fin m → EuclideanSpace ℝ (Fin 2)) :
    T w = ∑ idx : Fin m → Fin 2, (∏ j : Fin m, w j (idx j)) * T.comp idx := by
  have hw : w = fun j ↦ ∑ i : Fin 2, w j i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun j ↦ euclideanSpace_eq_sum_single (w j)
  conv_lhs => rw [hw, ← coe_toContinuousMultilinearMap T, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

/-- Two symmetric $m$-tensors with equal standard-basis components are equal. -/
theorem ext_comp {T S : SymmetricTensor m} (h : ∀ idx : Fin m → Fin 2, T.comp idx = S.comp idx) :
    T = S := by
  refine ext_apply fun w ↦ ?_
  rw [T.apply_eq_sum_comp w, S.apply_eq_sum_comp w]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [h idx]

/-- The Frobenius (Einstein) inner product $\langle T, S \rangle =
\sum_{i_1,\dots,i_m \in \{1,2\}} T_{i_1 \cdots i_m} S_{i_1 \cdots i_m}$ on $S^m(\mathbb{R}^2)$. -/
noncomputable def frobInner (T S : SymmetricTensor m) : ℝ :=
  ∑ idx : Fin m → Fin 2, T.comp idx * S.comp idx

lemma frobInner_def (T : SymmetricTensor m) :
    T.frobInner = fun S : SymmetricTensor m ↦ ∑ idx : Fin m → Fin 2, T.comp idx * S.comp idx := rfl

@[simp low, grind =]
theorem frobInner_apply (T S : SymmetricTensor m) :
    T.frobInner S = ∑ idx : Fin m → Fin 2, T.comp idx * S.comp idx := rfl

theorem frobInner_comm (T S : SymmetricTensor m) : T.frobInner S = S.frobInner T := by
  simp only [frobInner_apply, mul_comm]

@[simp]
theorem frobInner_zero_left (S : SymmetricTensor m) : (0 : SymmetricTensor m).frobInner S = 0 := by
  simp [frobInner_apply]

@[simp]
theorem frobInner_zero_right (T : SymmetricTensor m) : T.frobInner 0 = 0 := by
  simp [frobInner_apply]

theorem frobInner_add_left (T₁ T₂ S : SymmetricTensor m) :
    (T₁ + T₂).frobInner S = T₁.frobInner S + T₂.frobInner S := by
  simp only [frobInner_apply, comp_add, add_mul, Finset.sum_add_distrib]

theorem frobInner_add_right (T S₁ S₂ : SymmetricTensor m) :
    T.frobInner (S₁ + S₂) = T.frobInner S₁ + T.frobInner S₂ := by
  simp only [frobInner_apply, comp_add, mul_add, Finset.sum_add_distrib]

theorem frobInner_smul_left (c : ℝ) (T S : SymmetricTensor m) :
    (c • T).frobInner S = c * T.frobInner S := by
  simp only [frobInner_apply, comp_smul, mul_assoc, Finset.mul_sum]

theorem frobInner_smul_right (c : ℝ) (T S : SymmetricTensor m) :
    T.frobInner (c • S) = c * T.frobInner S := by
  simp only [frobInner_apply, comp_smul, mul_left_comm, Finset.mul_sum]

theorem frobInner_self_nonneg (T : SymmetricTensor m) : 0 ≤ T.frobInner T :=
  Finset.sum_nonneg fun idx _ ↦ mul_self_nonneg (T.comp idx)

end SymmetricTensor

/-- The $m$-tuple of vectors $(\mathbf{u}^\perp, \dots, \mathbf{u}^\perp, \mathbf{u}, \dots,
\mathbf{u})$ having `perp` in the first $k$ coordinates and `u` in the remaining coordinates. -/
def mixedDirVec (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ) :
    Fin m → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ if (j : ℕ) < k then perp else u

lemma mixedDirVec_def (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ) :
    mixedDirVec u perp m k = fun j : Fin m ↦ if (j : ℕ) < k then perp else u := rfl

@[simp low, grind =]
theorem mixedDirVec_apply (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ) (j : Fin m) :
    mixedDirVec u perp m k j = if (j : ℕ) < k then perp else u := rfl

@[simp]
theorem mixedDirVec_zero (u perp : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    mixedDirVec u perp m 0 = fun _ ↦ u := by
  ext j; simp

@[simp]
theorem mixedDirVec_self (u perp : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    mixedDirVec u perp m m = fun _ ↦ perp := by
  ext j; simp [j.isLt]

namespace SymmetricTensor

private lemma inner_single_one (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inner ℝ u (EuclideanSpace.single i (1 : ℝ)) = u i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [EuclideanSpace.single]

/-- The symmetrized mixed tensor product $(\mathbf{u}^\perp)^k \mathbf{u}^{m-k} \in
S^m(\mathbb{R}^2)$, defined by averaging the rank-one tensor product of `mixedDirVec u perp m k`
over all permutations of `Fin m`. -/
noncomputable def mixedSymProd (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ) :
    SymmetricTensor m where
  toContinuousMultilinearMap :=
    ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
        fun j ↦ innerSL ℝ (mixedDirVec u perp m k j)).domDomCongr σ
  symm τ v := by
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl

lemma mixedSymProd_def (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ) :
    (mixedSymProd u perp m k).toContinuousMultilinearMap =
      ((Nat.factorial m : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m),
        ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin m) ℝ).compContinuousLinearMap
          fun j ↦ innerSL ℝ (mixedDirVec u perp m k j)).domDomCongr σ := rfl

@[simp low, grind =]
theorem mixedSymProd_apply (u perp : EuclideanSpace ℝ (Fin 2)) (m k : ℕ)
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    mixedSymProd u perp m k v =
      (Nat.factorial m : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin m),
          ∏ j : Fin m, inner ℝ (mixedDirVec u perp m k j) (v (σ j)) := by
  rw [← coe_toContinuousMultilinearMap (mixedSymProd u perp m k), mixedSymProd_def,
    _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  rfl

/-- The $m$-th symmetric tensor power $\mathbf{u}^m \in S^m(\mathbb{R}^2)$. -/
noncomputable def symPow (u : EuclideanSpace ℝ (Fin 2)) (m : ℕ) : SymmetricTensor m :=
  mixedSymProd u u m 0

lemma symPow_def (u : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    symPow u m = mixedSymProd u u m 0 := rfl

@[simp, grind =]
theorem symPow_apply (u : EuclideanSpace ℝ (Fin 2)) (m : ℕ)
    (v : Fin m → EuclideanSpace ℝ (Fin 2)) :
    symPow u m v = ∏ j : Fin m, inner ℝ u (v j) := by
  rw [symPow_def, mixedSymProd_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∏ j : Fin m, inner ℝ (mixedDirVec u u m 0 j) (v (σ j))) =
        ∏ j : Fin m, inner ℝ u (v j) := fun σ ↦ by
    simp only [mixedDirVec_zero]
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) _

@[simp]
theorem mixedSymProd_zero_eq_symPow (u perp : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    mixedSymProd u perp m 0 = symPow u m := by
  refine ext_apply fun v ↦ ?_
  simp only [mixedSymProd_apply, symPow_def, mixedDirVec_zero]

@[simp]
theorem mixedSymProd_self_eq_symPow (u perp : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    mixedSymProd u perp m m = symPow perp m := by
  refine ext_apply fun v ↦ ?_
  simp only [mixedSymProd_apply, symPow_def, mixedDirVec_self, mixedDirVec_zero]

/-- Einstein contraction of a symmetric $m$-tensor $T$ against the symmetrized mixed product
$(\mathbf{u}^\perp)^k \mathbf{u}^{m-k}$ equals direct multilinear evaluation
$T(\mathbf{u}^\perp, \dots, \mathbf{u}^\perp, \mathbf{u}, \dots, \mathbf{u})$. -/
theorem frobInner_mixedSymProd {m : ℕ} (T : SymmetricTensor m)
    (u perp : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    T.frobInner (mixedSymProd u perp m k) = T (mixedDirVec u perp m k) := by
  let w := mixedDirVec u perp m k
  have hcomp : ∀ idx : Fin m → Fin 2,
      (mixedSymProd u perp m k).comp idx =
        (Nat.factorial m : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, w (σ j) (idx j) := by
    intro idx
    rw [comp_apply, mixedSymProd_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv σ _ _ fun j ↦ ?_
    rw [inner_single_one]
    simp [w]
  rw [frobInner_apply]
  simp_rw [hcomp, Finset.mul_sum, mul_left_comm (T.comp _) ((Nat.factorial m : ℝ)⁻¹)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      (∑ idx : Fin m → Fin 2, T.comp idx * ∏ j : Fin m, w (σ j) (idx j)) = T w := by
    intro σ
    have hsum : (∑ idx : Fin m → Fin 2, T.comp idx * ∏ j : Fin m, w (σ j) (idx j)) =
        T (w ∘ σ) := by
      rw [T.apply_eq_sum_comp (w ∘ σ)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [mul_comm]
      rfl
    rw [hsum]
    exact T.apply_perm σ w
  rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) _

@[simp]
theorem frobInner_symPow {m : ℕ} (T : SymmetricTensor m) (u : EuclideanSpace ℝ (Fin 2)) :
    T.frobInner (symPow u m) = T (fun _ ↦ u) := by
  rw [symPow_def, frobInner_mixedSymProd, mixedDirVec_zero]

end SymmetricTensor

end SymmetricTensors

section SmoothCompactInDisk

/-- Smooth ($C^\infty$) maps on $\mathbb{R}^2$ whose topological support is compact and contained
in the open disk $\mathbb{D}_R = \{x \in \mathbb{R}^2 : \|x\| < R\}$. -/
def IsSmoothCompactInDisk (R : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R

lemma isSmoothCompactInDisk_def (R : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    IsSmoothCompactInDisk R f ↔
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := Iff.rfl

/-- Any field supported in $\mathbb{D}_R$ vanishes at every point with $\|x\| \ge R$. -/
theorem eq_zero_of_norm_ge_of_isSmoothCompactInDisk {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IsSmoothCompactInDisk R f) {x : EuclideanSpace ℝ (Fin 2)} (hx : R ≤ ‖x‖) :
    f x = 0 := by
  by_contra hne
  have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
    hf.2.2 (subset_tsupport f hne)
  rw [mem_ball_zero_iff] at hmem
  linarith

/-- Any field in $C_0^\infty(\mathbb{D}_R; E)$ for $R > 0$ vanishes outside a strictly smaller
closed disk of radius $R_0 \in (0, R)$. -/
theorem exists_radius_lt_of_isSmoothCompactInDisk {R : ℝ} (hR : 0 < R) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IsSmoothCompactInDisk R f) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < R ∧ ∀ x : EuclideanSpace ℝ (Fin 2), R₀ ≤ ‖x‖ → f x = 0 := by
  by_cases hne : (tsupport f).Nonempty
  · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      hf.2.1.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < R := mem_ball_zero_iff.mp (hf.2.2 hx₀_mem)
    let m : ℝ := max ‖x₀‖ (R / 2)
    have hm_pos : 0 < m := lt_of_lt_of_le (half_pos hR) (le_max_right _ _)
    have hm_lt : m < R := max_lt hx₀_lt (half_lt_self hR)
    refine ⟨(m + R) / 2, by linarith, by linarith, fun x hx ↦ ?_⟩
    by_contra hfx
    have hx_le : ‖x‖ ≤ ‖x₀‖ := hx₀_max (subset_tsupport f hfx)
    have hx₀_le_m : ‖x₀‖ ≤ m := le_max_left _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, half_pos hR, half_lt_self hR, fun x _ ↦ ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    simp [hne]

/-- Monotonicity of `IsSmoothCompactInDisk` with respect to the disk radius. -/
theorem isSmoothCompactInDisk_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : IsSmoothCompactInDisk R₁ f) :
    IsSmoothCompactInDisk R₂ f :=
  ⟨hf.1, hf.2.1, hf.2.2.trans (Metric.ball_subset_ball hR)⟩

/-- Preservation of `IsSmoothCompactInDisk` under post-composition with a continuous linear map. -/
theorem isSmoothCompactInDisk_comp {R : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : IsSmoothCompactInDisk R f) (L : E →L[ℝ] F) :
    IsSmoothCompactInDisk R (L ∘ f) :=
  ⟨L.contDiff.comp hf.1, hf.2.1.comp_left L.map_zero,
    (tsupport_comp_subset L.map_zero f).trans hf.2.2⟩

/-- Scalar multiplication of a smooth compactly supported scalar function by a constant vector
yields a smooth compactly supported vector-valued function in the same disk. -/
theorem isSmoothCompactInDisk_smul_const {R : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : IsSmoothCompactInDisk R φ) (v : E) :
    IsSmoothCompactInDisk R (fun x ↦ φ x • v) :=
  ⟨hφ.1.smul contDiff_const, hφ.2.1.smul_right,
    (tsupport_smul_subset_left φ (fun _ ↦ v)).trans hφ.2.2⟩

end SmoothCompactInDisk

section BrokenRayGeometry

/-- Boundary entry point $\mathbf{x}_\phi = (R \cos \phi, R \sin \phi)$ on the circle of radius
$R$ at polar angle $\phi$. -/
noncomputable def circlePoint (R φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[R * Real.cos φ, R * Real.sin φ]

lemma circlePoint_def (R : ℝ) :
    circlePoint R = fun φ : ℝ ↦ !₂[R * Real.cos φ, R * Real.sin φ] := rfl

lemma circlePoint_eq (R φ : ℝ) :
    circlePoint R φ = !₂[R * Real.cos φ, R * Real.sin φ] := rfl

@[simp, grind =]
theorem circlePoint_zero (R φ : ℝ) : circlePoint R φ 0 = R * Real.cos φ := rfl

@[simp, grind =]
theorem circlePoint_one (R φ : ℝ) : circlePoint R φ 1 = R * Real.sin φ := rfl

/-- Inward radial unit vector $\mathbf{u}_\phi = -(\cos \phi, \sin \phi)$. -/
noncomputable def inwardRadial (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.cos φ, -Real.sin φ]

lemma inwardRadial_def :
    inwardRadial = fun φ : ℝ ↦ !₂[-Real.cos φ, -Real.sin φ] := rfl

lemma inwardRadial_eq (φ : ℝ) :
    inwardRadial φ = !₂[-Real.cos φ, -Real.sin φ] := rfl

@[simp, grind =]
theorem inwardRadial_zero (φ : ℝ) : inwardRadial φ 0 = -Real.cos φ := rfl

@[simp, grind =]
theorem inwardRadial_one (φ : ℝ) : inwardRadial φ 1 = -Real.sin φ := rfl

/-- Unit normal vector $\mathbf{u}_\phi^\perp = (\sin \phi, -\cos \phi)$ obtained by rotating
$\mathbf{u}_\phi$ counterclockwise by $\pi / 2$. -/
noncomputable def inwardRadialPerp (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin φ, -Real.cos φ]

lemma inwardRadialPerp_def :
    inwardRadialPerp = fun φ : ℝ ↦ !₂[Real.sin φ, -Real.cos φ] := rfl

lemma inwardRadialPerp_eq (φ : ℝ) :
    inwardRadialPerp φ = !₂[Real.sin φ, -Real.cos φ] := rfl

@[simp, grind =]
theorem inwardRadialPerp_zero (φ : ℝ) : inwardRadialPerp φ 0 = Real.sin φ := rfl

@[simp, grind =]
theorem inwardRadialPerp_one (φ : ℝ) : inwardRadialPerp φ 1 = -Real.cos φ := rfl

/-- Scattered ray unit direction $\mathbf{v}_\phi = -(\cos(\theta + \phi), \sin(\theta + \phi)) =
\mathbf{u}_{\phi + \theta}$. -/
noncomputable def scatteredDir (θ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  inwardRadial (φ + θ)

lemma scatteredDir_def (θ : ℝ) :
    scatteredDir θ = fun φ : ℝ ↦ inwardRadial (φ + θ) := rfl

lemma scatteredDir_eq (θ φ : ℝ) :
    scatteredDir θ φ = !₂[-Real.cos (θ + φ), -Real.sin (θ + φ)] := by
  ext i; fin_cases i <;> simp [scatteredDir, add_comm]

@[simp, grind =]
theorem scatteredDir_zero (θ φ : ℝ) : scatteredDir θ φ 0 = -Real.cos (φ + θ) := rfl

@[simp, grind =]
theorem scatteredDir_one (θ φ : ℝ) : scatteredDir θ φ 1 = -Real.sin (φ + θ) := rfl

/-- Unit normal vector $\mathbf{v}_\phi^\perp = (\sin(\theta + \phi), -\cos(\theta + \phi)) =
\mathbf{u}_{\phi + \theta}^\perp$ to the scattered ray. -/
noncomputable def scatteredDirPerp (θ φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  inwardRadialPerp (φ + θ)

lemma scatteredDirPerp_def (θ : ℝ) :
    scatteredDirPerp θ = fun φ : ℝ ↦ inwardRadialPerp (φ + θ) := rfl

lemma scatteredDirPerp_eq (θ φ : ℝ) :
    scatteredDirPerp θ φ = !₂[Real.sin (θ + φ), -Real.cos (θ + φ)] := by
  ext i; fin_cases i <;> simp [scatteredDirPerp, add_comm]

@[simp, grind =]
theorem scatteredDirPerp_zero (θ φ : ℝ) : scatteredDirPerp θ φ 0 = Real.sin (φ + θ) := rfl

@[simp, grind =]
theorem scatteredDirPerp_one (θ φ : ℝ) : scatteredDirPerp θ φ 1 = -Real.cos (φ + θ) := rfl

theorem norm_sq_inwardRadial (φ : ℝ) : ‖inwardRadial φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

@[simp]
theorem norm_inwardRadial (φ : ℝ) : ‖inwardRadial φ‖ = 1 := by
  have h := norm_sq_inwardRadial φ
  nlinarith [norm_nonneg (inwardRadial φ)]

theorem norm_sq_inwardRadialPerp (φ : ℝ) : ‖inwardRadialPerp φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sin_sq_add_cos_sq]

@[simp]
theorem norm_inwardRadialPerp (φ : ℝ) : ‖inwardRadialPerp φ‖ = 1 := by
  have h := norm_sq_inwardRadialPerp φ
  nlinarith [norm_nonneg (inwardRadialPerp φ)]

@[simp]
theorem inner_inwardRadial_inwardRadialPerp (φ : ℝ) :
    inner ℝ (inwardRadial φ) (inwardRadialPerp φ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

theorem norm_sq_scatteredDir (θ φ : ℝ) : ‖scatteredDir θ φ‖ ^ 2 = 1 :=
  norm_sq_inwardRadial (φ + θ)

@[simp]
theorem norm_scatteredDir (θ φ : ℝ) : ‖scatteredDir θ φ‖ = 1 :=
  norm_inwardRadial (φ + θ)

theorem norm_sq_scatteredDirPerp (θ φ : ℝ) : ‖scatteredDirPerp θ φ‖ ^ 2 = 1 :=
  norm_sq_inwardRadialPerp (φ + θ)

@[simp]
theorem norm_scatteredDirPerp (θ φ : ℝ) : ‖scatteredDirPerp θ φ‖ = 1 :=
  norm_inwardRadialPerp (φ + θ)

@[simp]
theorem inner_scatteredDir_scatteredDirPerp (θ φ : ℝ) :
    inner ℝ (scatteredDir θ φ) (scatteredDirPerp θ φ) = 0 :=
  inner_inwardRadial_inwardRadialPerp (φ + θ)

theorem norm_sq_circlePoint (R φ : ℝ) : ‖circlePoint R φ‖ ^ 2 = R ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [circlePoint_zero, circlePoint_one]
  linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ

theorem norm_circlePoint (R φ : ℝ) : ‖circlePoint R φ‖ = |R| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg R), norm_sq_circlePoint, sq_abs]

theorem circlePoint_add_pi (R φ : ℝ) : circlePoint R (φ + Real.pi) = -circlePoint R φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem circlePoint_add_two_pi (R φ : ℝ) :
    circlePoint R (φ + 2 * Real.pi) = circlePoint R φ := by
  ext i; fin_cases i <;> simp

theorem inwardRadial_add_pi (φ : ℝ) : inwardRadial (φ + Real.pi) = -inwardRadial φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem inwardRadial_add_two_pi (φ : ℝ) : inwardRadial (φ + 2 * Real.pi) = inwardRadial φ := by
  ext i; fin_cases i <;> simp

theorem inwardRadialPerp_add_pi (φ : ℝ) :
    inwardRadialPerp (φ + Real.pi) = -inwardRadialPerp φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem inwardRadialPerp_add_two_pi (φ : ℝ) :
    inwardRadialPerp (φ + 2 * Real.pi) = inwardRadialPerp φ := by
  ext i; fin_cases i <;> simp

theorem scatteredDir_add_pi (θ φ : ℝ) :
    scatteredDir θ (φ + Real.pi) = -scatteredDir θ φ := by
  simp only [scatteredDir, add_right_comm φ Real.pi θ, inwardRadial_add_pi]

theorem scatteredDir_add_two_pi (θ φ : ℝ) :
    scatteredDir θ (φ + 2 * Real.pi) = scatteredDir θ φ := by
  simp only [scatteredDir, add_right_comm φ (2 * Real.pi) θ, inwardRadial_add_two_pi]

theorem scatteredDirPerp_add_pi (θ φ : ℝ) :
    scatteredDirPerp θ (φ + Real.pi) = -scatteredDirPerp θ φ := by
  simp only [scatteredDirPerp, add_right_comm φ Real.pi θ, inwardRadialPerp_add_pi]

theorem scatteredDirPerp_add_two_pi (θ φ : ℝ) :
    scatteredDirPerp θ (φ + 2 * Real.pi) = scatteredDirPerp θ φ := by
  simp only [scatteredDirPerp, add_right_comm φ (2 * Real.pi) θ, inwardRadialPerp_add_two_pi]

/-- Diameter reflection identity $\mathbf{x}_{\phi + \pi} + 2R\,\mathbf{u}_{\phi + \pi} =
\mathbf{x}_\phi$. -/
theorem circlePoint_add_pi_add_two_mul_inwardRadial (R φ : ℝ) :
    circlePoint R (φ + Real.pi) + (2 * R) • inwardRadial (φ + Real.pi) = circlePoint R φ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- The broken ray $BR(\phi, d)$ emanating from $\mathbf{x}_\phi$ along $\mathbf{u}_\phi$ for
distance $d$ and scattering into direction $\mathbf{v}_\phi$. -/
def brokenRaySet (R θ φ d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) d, x = circlePoint R φ + t • inwardRadial φ} ∪
    {x | ∃ s ∈ Set.Ici (0 : ℝ),
      x = circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ}

lemma brokenRaySet_def (R θ φ d : ℝ) :
    brokenRaySet R θ φ d =
      {x | ∃ t ∈ Set.Icc (0 : ℝ) d, x = circlePoint R φ + t • inwardRadial φ} ∪
        {x | ∃ s ∈ Set.Ici (0 : ℝ),
          x = circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ} := rfl

@[simp, grind =]
theorem mem_brokenRaySet_iff (R θ φ d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ brokenRaySet R θ φ d ↔
      (∃ t ∈ Set.Icc (0 : ℝ) d, x = circlePoint R φ + t • inwardRadial φ) ∨
        (∃ s ∈ Set.Ici (0 : ℝ),
          x = circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ) := Iff.rfl

theorem brokenRaySet_add_two_pi (R θ φ d : ℝ) :
    brokenRaySet R θ (φ + 2 * Real.pi) d = brokenRaySet R θ φ d := by
  simp only [brokenRaySet, circlePoint_add_two_pi, inwardRadial_add_two_pi,
    scatteredDir_add_two_pi]

end BrokenRayGeometry

section IntegralTransforms

/-- The mixed V-line transform $\mathcal{M}^{(k)} \mathbf{f}(\phi, d)$ of a symmetric $m$-tensor
field $\mathbf{f}$ along the broken ray $BR(\phi, d)$ with scattering angle $\theta$. -/
noncomputable def mixedVLineTransform {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..d,
    (f (circlePoint R φ + s • inwardRadial φ)).frobInner
      (SymmetricTensor.mixedSymProd (inwardRadial φ) (inwardRadialPerp φ) m k)) +
  ∫ s in Set.Ioi (0 : ℝ),
    (f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)).frobInner
      (SymmetricTensor.mixedSymProd (scatteredDir θ φ) (scatteredDirPerp θ φ) m k)

lemma mixedVLineTransform_def {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ : ℝ) :
    mixedVLineTransform R θ k f φ = fun d : ℝ ↦
      (∫ s in (0 : ℝ)..d,
        (f (circlePoint R φ + s • inwardRadial φ)).frobInner
          (SymmetricTensor.mixedSymProd (inwardRadial φ) (inwardRadialPerp φ) m k)) +
      ∫ s in Set.Ioi (0 : ℝ),
        (f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)).frobInner
          (SymmetricTensor.mixedSymProd (scatteredDir θ φ) (scatteredDirPerp θ φ) m k) := rfl

@[simp low, grind =]
theorem mixedVLineTransform_apply {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    mixedVLineTransform R θ k f φ d =
      (∫ s in (0 : ℝ)..d,
        (f (circlePoint R φ + s • inwardRadial φ)).frobInner
          (SymmetricTensor.mixedSymProd (inwardRadial φ) (inwardRadialPerp φ) m k)) +
      ∫ s in Set.Ioi (0 : ℝ),
        (f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)).frobInner
          (SymmetricTensor.mixedSymProd (scatteredDir θ φ) (scatteredDirPerp θ φ) m k) := rfl

/-- Direct multilinear evaluation formula for `mixedVLineTransform`. -/
theorem mixedVLineTransform_eq_eval {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    mixedVLineTransform R θ k f φ d =
      (∫ s in (0 : ℝ)..d,
        f (circlePoint R φ + s • inwardRadial φ)
          (mixedDirVec (inwardRadial φ) (inwardRadialPerp φ) m k)) +
      ∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (mixedDirVec (scatteredDir θ φ) (scatteredDirPerp θ φ) m k) := by
  simp_rw [mixedVLineTransform_apply, SymmetricTensor.frobInner_mixedSymProd]

theorem mixedVLineTransform_add_two_pi {m : ℕ} (R θ : ℝ) (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    mixedVLineTransform R θ k f (φ + 2 * Real.pi) d = mixedVLineTransform R θ k f φ d := by
  simp only [mixedVLineTransform_apply, circlePoint_add_two_pi, inwardRadial_add_two_pi,
    inwardRadialPerp_add_two_pi, scatteredDir_add_two_pi, scatteredDirPerp_add_two_pi]

/-- The longitudinal V-line transform $\mathcal{L}\mathbf{f}(\phi, d)$ of a symmetric $m$-tensor
field $\mathbf{f}$. -/
noncomputable def longitudinalVLineTransform {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) : ℝ :=
  mixedVLineTransform R θ 0 f φ d

lemma longitudinalVLineTransform_def {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ : ℝ) :
    longitudinalVLineTransform R θ f φ = fun d : ℝ ↦ mixedVLineTransform R θ 0 f φ d := rfl

@[simp low, grind =]
theorem longitudinalVLineTransform_apply {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    longitudinalVLineTransform R θ f φ d = mixedVLineTransform R θ 0 f φ d := rfl

theorem longitudinalVLineTransform_eq_mixedVLineTransform_zero {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    longitudinalVLineTransform R θ f φ d = mixedVLineTransform R θ 0 f φ d := rfl

theorem longitudinalVLineTransform_eq_symPow {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    longitudinalVLineTransform R θ f φ d =
      (∫ s in (0 : ℝ)..d,
        (f (circlePoint R φ + s • inwardRadial φ)).frobInner
          (SymmetricTensor.symPow (inwardRadial φ) m)) +
      ∫ s in Set.Ioi (0 : ℝ),
        (f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)).frobInner
          (SymmetricTensor.symPow (scatteredDir θ φ) m) := by
  simp only [longitudinalVLineTransform_apply, mixedVLineTransform_apply,
    SymmetricTensor.mixedSymProd_zero_eq_symPow]

theorem longitudinalVLineTransform_eq_integral {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    longitudinalVLineTransform R θ f φ d =
      (∫ s in (0 : ℝ)..d,
        f (circlePoint R φ + s • inwardRadial φ) (fun _ ↦ inwardRadial φ)) +
      ∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDir θ φ) := by
  simp_rw [longitudinalVLineTransform_eq_symPow, SymmetricTensor.frobInner_symPow]

theorem longitudinalVLineTransform_add_two_pi {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    longitudinalVLineTransform R θ f (φ + 2 * Real.pi) d =
      longitudinalVLineTransform R θ f φ d :=
  mixedVLineTransform_add_two_pi R θ 0 f φ d

/-- The transverse V-line transform $\mathcal{T}\mathbf{f}(\phi, d)$ of a symmetric $m$-tensor
field $\mathbf{f}$. -/
noncomputable def transverseVLineTransform {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) : ℝ :=
  mixedVLineTransform R θ m f φ d

lemma transverseVLineTransform_def {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ : ℝ) :
    transverseVLineTransform R θ f φ = fun d : ℝ ↦ mixedVLineTransform R θ m f φ d := rfl

@[simp low, grind =]
theorem transverseVLineTransform_apply {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    transverseVLineTransform R θ f φ d = mixedVLineTransform R θ m f φ d := rfl

theorem transverseVLineTransform_eq_mixedVLineTransform_self {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    transverseVLineTransform R θ f φ d = mixedVLineTransform R θ m f φ d := rfl

theorem transverseVLineTransform_eq_symPow {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    transverseVLineTransform R θ f φ d =
      (∫ s in (0 : ℝ)..d,
        (f (circlePoint R φ + s • inwardRadial φ)).frobInner
          (SymmetricTensor.symPow (inwardRadialPerp φ) m)) +
      ∫ s in Set.Ioi (0 : ℝ),
        (f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)).frobInner
          (SymmetricTensor.symPow (scatteredDirPerp θ φ) m) := by
  simp only [transverseVLineTransform_apply, mixedVLineTransform_apply,
    SymmetricTensor.mixedSymProd_self_eq_symPow]

theorem transverseVLineTransform_eq_integral {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    transverseVLineTransform R θ f φ d =
      (∫ s in (0 : ℝ)..d,
        f (circlePoint R φ + s • inwardRadial φ) (fun _ ↦ inwardRadialPerp φ)) +
      ∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint R φ + d • inwardRadial φ + s • scatteredDir θ φ)
          (fun _ ↦ scatteredDirPerp θ φ) := by
  simp_rw [transverseVLineTransform_eq_symPow, SymmetricTensor.frobInner_symPow]

theorem transverseVLineTransform_add_two_pi {m : ℕ} (R θ : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (φ d : ℝ) :
    transverseVLineTransform R θ f (φ + 2 * Real.pi) d =
      transverseVLineTransform R θ f φ d :=
  mixedVLineTransform_add_two_pi R θ m f φ d

/-- Unit normal vector $\mathbf{w}(\psi) = (\cos \psi, \sin \psi)$ to the straight line
$L(\psi, p)$. -/
noncomputable def rayUnitNormal (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos ψ, Real.sin ψ]

lemma rayUnitNormal_def :
    rayUnitNormal = fun ψ : ℝ ↦ !₂[Real.cos ψ, Real.sin ψ] := rfl

lemma rayUnitNormal_eq (ψ : ℝ) :
    rayUnitNormal ψ = !₂[Real.cos ψ, Real.sin ψ] := rfl

@[simp, grind =]
theorem rayUnitNormal_zero (ψ : ℝ) : rayUnitNormal ψ 0 = Real.cos ψ := rfl

@[simp, grind =]
theorem rayUnitNormal_one (ψ : ℝ) : rayUnitNormal ψ 1 = Real.sin ψ := rfl

/-- Unit tangent vector $\mathbf{w}^\perp(\psi) = (-\sin \psi, \cos \psi)$ along the straight
line $L(\psi, p)$. -/
noncomputable def rayUnitTangent (ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin ψ, Real.cos ψ]

lemma rayUnitTangent_def :
    rayUnitTangent = fun ψ : ℝ ↦ !₂[-Real.sin ψ, Real.cos ψ] := rfl

lemma rayUnitTangent_eq (ψ : ℝ) :
    rayUnitTangent ψ = !₂[-Real.sin ψ, Real.cos ψ] := rfl

@[simp, grind =]
theorem rayUnitTangent_zero (ψ : ℝ) : rayUnitTangent ψ 0 = -Real.sin ψ := rfl

@[simp, grind =]
theorem rayUnitTangent_one (ψ : ℝ) : rayUnitTangent ψ 1 = Real.cos ψ := rfl

theorem norm_sq_rayUnitNormal (ψ : ℝ) : ‖rayUnitNormal ψ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

@[simp]
theorem norm_rayUnitNormal (ψ : ℝ) : ‖rayUnitNormal ψ‖ = 1 := by
  have h := norm_sq_rayUnitNormal ψ
  nlinarith [norm_nonneg (rayUnitNormal ψ)]

theorem norm_sq_rayUnitTangent (ψ : ℝ) : ‖rayUnitTangent ψ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [Real.sin_sq_add_cos_sq]

@[simp]
theorem norm_rayUnitTangent (ψ : ℝ) : ‖rayUnitTangent ψ‖ = 1 := by
  have h := norm_sq_rayUnitTangent ψ
  nlinarith [norm_nonneg (rayUnitTangent ψ)]

@[simp]
theorem inner_rayUnitNormal_rayUnitTangent (ψ : ℝ) :
    inner ℝ (rayUnitNormal ψ) (rayUnitTangent ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp
  ring

theorem rayUnitNormal_add_pi (ψ : ℝ) : rayUnitNormal (ψ + Real.pi) = -rayUnitNormal ψ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem rayUnitNormal_add_two_pi (ψ : ℝ) :
    rayUnitNormal (ψ + 2 * Real.pi) = rayUnitNormal ψ := by
  ext i; fin_cases i <;> simp

theorem rayUnitTangent_add_pi (ψ : ℝ) : rayUnitTangent (ψ + Real.pi) = -rayUnitTangent ψ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

theorem rayUnitTangent_add_two_pi (ψ : ℝ) :
    rayUnitTangent (ψ + 2 * Real.pi) = rayUnitTangent ψ := by
  ext i; fin_cases i <;> simp

/-- The mixed ray transform $\mathcal{K}^{(k)} \mathbf{f}(\psi, p) = \int_{\mathbb{R}}
\langle \mathbf{f}(p \mathbf{w} + s \mathbf{w}^\perp), \mathbf{w}^k (\mathbf{w}^\perp)^{m-k}
\rangle\,ds$ along the line $L(\psi, p)$. -/
noncomputable def mixedRayTransform {m : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) : ℝ :=
  ∫ s : ℝ,
    (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).frobInner
      (SymmetricTensor.mixedSymProd (rayUnitTangent ψ) (rayUnitNormal ψ) m k)

lemma mixedRayTransform_def {m : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ : ℝ) :
    mixedRayTransform k f ψ = fun p : ℝ ↦
      ∫ s : ℝ,
        (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).frobInner
          (SymmetricTensor.mixedSymProd (rayUnitTangent ψ) (rayUnitNormal ψ) m k) := rfl

@[simp low, grind =]
theorem mixedRayTransform_apply {m : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    mixedRayTransform k f ψ p =
      ∫ s : ℝ,
        (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).frobInner
          (SymmetricTensor.mixedSymProd (rayUnitTangent ψ) (rayUnitNormal ψ) m k) := rfl

theorem mixedRayTransform_eq_eval {m : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    mixedRayTransform k f ψ p =
      ∫ s : ℝ,
        f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)
          (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k) := by
  simp_rw [mixedRayTransform_apply, SymmetricTensor.frobInner_mixedSymProd]

theorem mixedRayTransform_add_two_pi {m : ℕ} (k : ℕ)
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    mixedRayTransform k f (ψ + 2 * Real.pi) p = mixedRayTransform k f ψ p := by
  simp only [mixedRayTransform_apply, rayUnitNormal_add_two_pi, rayUnitTangent_add_two_pi]

/-- The longitudinal ray transform $\mathcal{I}\mathbf{f}(\psi, p) = \int_{\mathbb{R}}
\langle \mathbf{f}(p \mathbf{w} + s \mathbf{w}^\perp), (\mathbf{w}^\perp)^m \rangle\,ds$. -/
noncomputable def longitudinalRayTransform {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) : ℝ :=
  mixedRayTransform 0 f ψ p

lemma longitudinalRayTransform_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ : ℝ) :
    longitudinalRayTransform f ψ = fun p : ℝ ↦ mixedRayTransform 0 f ψ p := rfl

@[simp low, grind =]
theorem longitudinalRayTransform_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    longitudinalRayTransform f ψ p = mixedRayTransform 0 f ψ p := rfl

theorem longitudinalRayTransform_eq_mixedRayTransform_zero {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    longitudinalRayTransform f ψ p = mixedRayTransform 0 f ψ p := rfl

theorem longitudinalRayTransform_eq_symPow {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    longitudinalRayTransform f ψ p =
      ∫ s : ℝ,
        (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).frobInner
          (SymmetricTensor.symPow (rayUnitTangent ψ) m) := by
  simp only [longitudinalRayTransform_apply, mixedRayTransform_apply,
    SymmetricTensor.mixedSymProd_zero_eq_symPow]

theorem longitudinalRayTransform_eq_integral {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    longitudinalRayTransform f ψ p =
      ∫ s : ℝ, f (p • rayUnitNormal ψ + s • rayUnitTangent ψ) (fun _ ↦ rayUnitTangent ψ) := by
  simp_rw [longitudinalRayTransform_eq_symPow, SymmetricTensor.frobInner_symPow]

/-- The transverse ray transform $\mathcal{J}\mathbf{f}(\psi, p) = \int_{\mathbb{R}}
\langle \mathbf{f}(p \mathbf{w} + s \mathbf{w}^\perp), \mathbf{w}^m \rangle\,ds$. -/
noncomputable def transverseRayTransform {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) : ℝ :=
  mixedRayTransform m f ψ p

lemma transverseRayTransform_def {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ : ℝ) :
    transverseRayTransform f ψ = fun p : ℝ ↦ mixedRayTransform m f ψ p := rfl

@[simp low, grind =]
theorem transverseRayTransform_apply {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    transverseRayTransform f ψ p = mixedRayTransform m f ψ p := rfl

theorem transverseRayTransform_eq_mixedRayTransform_self {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    transverseRayTransform f ψ p = mixedRayTransform m f ψ p := rfl

theorem transverseRayTransform_eq_symPow {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    transverseRayTransform f ψ p =
      ∫ s : ℝ,
        (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).frobInner
          (SymmetricTensor.symPow (rayUnitNormal ψ) m) := by
  simp only [transverseRayTransform_apply, mixedRayTransform_apply,
    SymmetricTensor.mixedSymProd_self_eq_symPow]

theorem transverseRayTransform_eq_integral {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m) (ψ p : ℝ) :
    transverseRayTransform f ψ p =
      ∫ s : ℝ, f (p • rayUnitNormal ψ + s • rayUnitTangent ψ) (fun _ ↦ rayUnitNormal ψ) := by
  simp_rw [transverseRayTransform_eq_symPow, SymmetricTensor.frobInner_symPow]

/-- The scalar Radon transform $\mathcal{R} g(\psi, p) = \int_{\mathbb{R}}
g(p \mathbf{w} + s \mathbf{w}^\perp)\,ds$ on $\mathbb{R}^2$. -/
noncomputable def scalarRadonTransform (g : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ p : ℝ) : ℝ :=
  ∫ s : ℝ, g (p • rayUnitNormal ψ + s • rayUnitTangent ψ)

lemma scalarRadonTransform_def (g : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ : ℝ) :
    scalarRadonTransform g ψ =
      fun p : ℝ ↦ ∫ s : ℝ, g (p • rayUnitNormal ψ + s • rayUnitTangent ψ) := rfl

@[simp low, grind =]
theorem scalarRadonTransform_apply (g : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ p : ℝ) :
    scalarRadonTransform g ψ p = ∫ s : ℝ, g (p • rayUnitNormal ψ + s • rayUnitTangent ψ) := rfl

theorem scalarRadonTransform_add_two_pi (g : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ p : ℝ) :
    scalarRadonTransform g (ψ + 2 * Real.pi) p = scalarRadonTransform g ψ p := by
  simp only [scalarRadonTransform_apply, rayUnitNormal_add_two_pi, rayUnitTangent_add_two_pi]

/-- Bridge identifying `scalarRadonTransform` on `EuclideanSpace ℝ (Fin 2)` with
`MeasureTheory.planarRadonTransform` on `ℝ × ℝ`. -/
theorem scalarRadonTransform_eq_planarRadonTransform
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (ψ p : ℝ) :
    scalarRadonTransform g ψ p =
      MeasureTheory.planarRadonTransform
        (fun xy : ℝ × ℝ ↦ g (WithLp.toLp 2 ![xy.1, xy.2])) ψ p := by
  rw [scalarRadonTransform_apply, MeasureTheory.planarRadonTransform_apply]
  congr 1; ext s; congr 1; ext i
  fin_cases i <;> simp [sub_eq_add_neg]

private lemma integral_Ioc_one_eq (a b : ℝ) (hab : a ≤ b) :
    (∫ _ in Set.Ioc a b, (1 : ℝ)) = b - a := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.Measure.real,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Non-vacuity witness demonstrating that `SymmetricTensor 2`, `IsSmoothCompactInDisk`,
`mixedVLineTransform`, and `mixedRayTransform` are simultaneously non-degenerate on concrete
anisotropic symmetric $2$-tensors supported in the open unit disk. -/
theorem exists_nondegenerate_symmetricTensor2_witness :
    ∃ (T₀ : SymmetricTensor 2) (f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2),
      T₀.comp ![0, 0] = 2 ∧
      T₀.comp ![0, 1] = 1 ∧
      T₀.comp ![1, 0] = 1 ∧
      T₀.comp ![1, 1] = 3 ∧
      IsSmoothCompactInDisk 1 f ∧
      mixedVLineTransform 1 (Real.pi / 4) 1 f 0 1 ≠ 0 ∧
      mixedRayTransform 1 f 0 0 ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let T₀ : SymmetricTensor 2 :=
    (2 : ℝ) • SymmetricTensor.symPow e₀ 2 +
      (2 : ℝ) • SymmetricTensor.mixedSymProd e₀ e₁ 2 1 +
      (3 : ℝ) • SymmetricTensor.symPow e₁ 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have he₀ : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ e₀ x = x 0 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have he₁ : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ e₁ x = x 1 := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.single]
  have hT₀_eval : ∀ u v : EuclideanSpace ℝ (Fin 2),
      T₀ ![u, v] = 2 * (u 0 * v 0) + (u 1 * v 0 + u 0 * v 1) + 3 * (u 1 * v 1) := by
    intro u v
    simp only [T₀, SymmetricTensor.add_apply, SymmetricTensor.smul_apply,
      SymmetricTensor.symPow_apply, SymmetricTensor.mixedSymProd_apply, huniv,
      Finset.sum_pair hne_swap, Fin.prod_univ_two, mixedDirVec_apply]
    simp [he₀, he₁]
    ring
  have hsingle : ∀ a b : Fin 2,
      (fun k : Fin 2 ↦ EuclideanSpace.single (![a, b] k : Fin 2) (1 : ℝ)) =
        ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] := fun a b ↦ by
    ext k j; fin_cases k <;> rfl
  have hc00 : T₀.comp ![0, 0] = 2 := by
    rw [SymmetricTensor.comp_apply, hsingle, hT₀_eval]; simp
  have hc01 : T₀.comp ![0, 1] = 1 := by
    rw [SymmetricTensor.comp_apply, hsingle, hT₀_eval]; simp
  have hc10 : T₀.comp ![1, 0] = 1 := by
    rw [SymmetricTensor.comp_apply, hsingle, hT₀_eval]; simp
  have hc11 : T₀.comp ![1, 1] = 3 := by
    rw [SymmetricTensor.comp_apply, hsingle, hT₀_eval]; simp
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hrIn : b.rIn = 1 / 4 := rfl
  have hrOut : b.rOut = 1 / 2 := rfl
  have hb_disk : IsSmoothCompactInDisk 1 (b : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    ⟨b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ Metric.closedBall_subset_ball (by norm_num)⟩
  let f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor 2 := fun x ↦ b x • T₀
  have hf_disk : IsSmoothCompactInDisk 1 f := isSmoothCompactInDisk_smul_const hb_disk T₀
  have hvline : mixedVLineTransform 1 (Real.pi / 4) 1 f 0 1 ≠ 0 := by
    rw [mixedVLineTransform_eq_eval]
    have hdir1 : mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) 2 1 =
        ![inwardRadialPerp 0, inwardRadial 0] := by ext k j; fin_cases k <;> rfl
    have hdir2 : mixedDirVec (scatteredDir (Real.pi / 4) 0)
        (scatteredDirPerp (Real.pi / 4) 0) 2 1 =
        ![scatteredDirPerp (Real.pi / 4) 0, scatteredDir (Real.pi / 4) 0] := by
      ext k j; fin_cases k <;> rfl
    have hval1 : T₀ (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) 2 1) = 1 := by
      rw [hdir1, hT₀_eval]; simp
    have hval2 : T₀ (mixedDirVec (scatteredDir (Real.pi / 4) 0)
        (scatteredDirPerp (Real.pi / 4) 0) 2 1) = 1 / 2 := by
      rw [hdir2, hT₀_eval]
      simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
      ring_nf
      norm_num
    have hint2 : 0 ≤ ∫ s in Set.Ioi (0 : ℝ),
        f (circlePoint 1 0 + (1 : ℝ) • inwardRadial 0 + s • scatteredDir (Real.pi / 4) 0)
          (mixedDirVec (scatteredDir (Real.pi / 4) 0)
            (scatteredDirPerp (Real.pi / 4) 0) 2 1) := by
      refine MeasureTheory.integral_nonneg fun s ↦ ?_
      change 0 ≤ b _ * T₀ _
      rw [hval2]
      exact mul_nonneg b.nonneg (by norm_num)
    let g₁ : ℝ → ℝ := fun s ↦ b (circlePoint 1 0 + s • inwardRadial 0)
    have hg₁_eq : (∫ s in (0 : ℝ)..1,
        f (circlePoint 1 0 + s • inwardRadial 0)
          (mixedDirVec (inwardRadial 0) (inwardRadialPerp 0) 2 1)) =
        ∫ s in Set.Ioc (0 : ℝ) 1, g₁ s := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      change b (circlePoint 1 0 + s • inwardRadial 0) * T₀ _ = g₁ s
      rw [hval1, mul_one]
    have hg₁_int : MeasureTheory.IntegrableOn g₁ (Set.Ioc (0 : ℝ) 1) :=
      (b.continuous.comp (continuous_const.add (continuous_id.smul
        continuous_const))).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hg₁_one : ∀ s ∈ Set.Ioc (3 / 4 : ℝ) 1, g₁ s = 1 := fun s hs ↦ by
      apply b.one_of_mem_closedBall
      have hpt : circlePoint 1 0 + s • inwardRadial 0 = (1 - s) • rayUnitNormal 0 := by
        ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rw [mem_closedBall_zero_iff, hpt, norm_smul, Real.norm_eq_abs, norm_rayUnitNormal,
        mul_one, abs_le, hrIn]
      constructor <;> linarith [hs.1, hs.2]
    have hmono : (∫ s in Set.Ioc (3 / 4 : ℝ) 1, g₁ s) ≤
        ∫ s in Set.Ioc (0 : ℝ) 1, g₁ s :=
      MeasureTheory.setIntegral_mono_set hg₁_int
        (Filter.Eventually.of_forall fun s ↦ b.nonneg)
        (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_left (by norm_num)))
    have hconst : (∫ s in Set.Ioc (3 / 4 : ℝ) 1, g₁ s) = 1 / 4 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg₁_one,
        integral_Ioc_one_eq _ _ (by norm_num)]
      norm_num
    linarith
  have hray : mixedRayTransform 1 f 0 0 ≠ 0 := by
    rw [mixedRayTransform_eq_eval]
    have hdir : mixedDirVec (rayUnitTangent 0) (rayUnitNormal 0) 2 1 =
        ![rayUnitNormal 0, rayUnitTangent 0] := by ext k j; fin_cases k <;> rfl
    have hval : T₀ (mixedDirVec (rayUnitTangent 0) (rayUnitNormal 0) 2 1) = 1 := by
      rw [hdir, hT₀_eval]; simp
    let g₂ : ℝ → ℝ := fun s ↦ b ((0 : ℝ) • rayUnitNormal 0 + s • rayUnitTangent 0)
    have hg₂_eq : (∫ s : ℝ,
        f ((0 : ℝ) • rayUnitNormal 0 + s • rayUnitTangent 0)
          (mixedDirVec (rayUnitTangent 0) (rayUnitNormal 0) 2 1)) =
        ∫ s : ℝ, g₂ s := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      change b ((0 : ℝ) • rayUnitNormal 0 + s • rayUnitTangent 0) * T₀ _ = g₂ s
      rw [hval, mul_one]
    have hg₂_supp : HasCompactSupport g₂ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
        fun s hs ↦ ?_
      by_contra hmem
      apply Function.mem_support.mp hs
      apply b.zero_of_le_dist
      rw [dist_zero_right, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, norm_rayUnitTangent,
        mul_one, hrOut]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hlt | hgt
      · linarith [neg_le_abs s]
      · linarith [le_abs_self s]
    have hg₂_int : MeasureTheory.Integrable g₂ :=
      (b.continuous.comp (continuous_const.add (continuous_id.smul
        continuous_const))).integrable_of_hasCompactSupport hg₂_supp
    have hg₂_one : ∀ s ∈ Set.Ioc (-1 / 4 : ℝ) (1 / 4), g₂ s = 1 := fun s hs ↦ by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, zero_smul, zero_add, norm_smul, Real.norm_eq_abs,
        norm_rayUnitTangent, mul_one, abs_le, hrIn]
      constructor <;> linarith [hs.1, hs.2]
    have hle : (∫ s in Set.Ioc (-1 / 4 : ℝ) (1 / 4), g₂ s) ≤ ∫ s : ℝ, g₂ s :=
      MeasureTheory.setIntegral_le_integral hg₂_int
        (Filter.Eventually.of_forall fun s ↦ b.nonneg)
    have hconst : (∫ s in Set.Ioc (-1 / 4 : ℝ) (1 / 4), g₂ s) = 1 / 2 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hg₂_one,
        integral_Ioc_one_eq _ _ (by norm_num)]
      norm_num
    linarith
  exact ⟨T₀, f, hc00, hc01, hc10, hc11, hf_disk, hvline, hray⟩

end IntegralTransforms

end Papers.arxiv_2502_05128
