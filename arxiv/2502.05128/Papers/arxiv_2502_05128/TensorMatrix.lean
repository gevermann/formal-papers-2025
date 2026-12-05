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

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2502_05128.VLineToRay

/-!
# Involutive Frame Matrix and Scalar Radon System for Symmetric $m$-Tensors

This module formalizes the reduction of straight-line tensor ray transforms
$\mathcal{K}^{(k)}\mathbf{f}(\psi, p)$ to componentwise scalar Radon transforms
$\mathcal{R}(f_{i_1 \cdots i_m})(\psi, p)$ via the $(m+1) \times (m+1)$ orthogonal-reflection
matrix $A(\psi)$ satisfying $A(\psi)^2 = I_{m+1}$ under standard Lean axioms:

1. **Standard multi-index representatives**: `stdMultiIdx`, `countOnesMultiIdx`,
   `SymmetricTensor.comp_eq_stdMultiIdx`, and tensor assembly `assembleSymmetricTensor` /
   `assembleSymmetricTensor_eq_of_comp`.
2. **Orthogonal ray reflection and matrix $A(\psi)$**: `rayReflection`,
   `rayReflection_comp_self`, `tensorMatrixA`, and the involution theorem
   `tensorMatrixA_mul_self` ($A(\psi)^2 = I_{m+1}$).
3. **Decoupled linear system $Y = A(\psi) X$ and inversion $X = A(\psi) Y$**:
   `mixedRayTransform_eq_sum_tensorMatrixA` and `scalarRadonTransform_comp_eq_sum_tensorMatrixA`.

## Source correspondence

From `main.tex` (Section 3, equation (24) and matrix displays):
- Multi-index reduction and assembly: `stdMultiIdx`, `countOnesMultiIdx`,
  `SymmetricTensor.comp_eq_stdMultiIdx`, `assembleSymmetricTensor`,
  `assembleSymmetricTensor_eq_of_comp`.
- Frame matrix $A(\psi)$ and $A(\psi)^2 = I_{m+1}$: `rayReflection`, `rayReflection_comp_self`,
  `tensorMatrixA`, `tensorMatrixA_mul_self`.
- Linear system $Y = A(\psi) X$ and $X = A(\psi) Y$: `mixedRayTransform_eq_sum_tensorMatrixA`,
  `scalarRadonTransform_comp_eq_sum_tensorMatrixA`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05128

section InvolutiveTensorMatrix

/-- Canonical representative multi-index in $\{0, 1\}^m$ having $j$ entries equal to $1$ (in the
first $j$ coordinates) and $m - j$ entries equal to $0$. -/
def stdMultiIdx (m : ℕ) (j : Fin (m + 1)) : Fin m → Fin 2 :=
  fun r ↦ if (r : ℕ) < (j : ℕ) then 1 else 0

lemma stdMultiIdx_def (m : ℕ) (j : Fin (m + 1)) :
    stdMultiIdx m j = fun r : Fin m ↦ if (r : ℕ) < (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem stdMultiIdx_apply (m : ℕ) (j : Fin (m + 1)) (r : Fin m) :
    stdMultiIdx m j r = if (r : ℕ) < (j : ℕ) then 1 else 0 := rfl

/-- Number of entries equal to $1$ in a binary multi-index `idx : Fin m → Fin 2`, valued in
`Fin (m + 1)`. -/
def countOnesMultiIdx {m : ℕ} (idx : Fin m → Fin 2) : Fin (m + 1) :=
  ⟨(Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans_eq
      (Fintype.card_fin m))⟩

lemma countOnesMultiIdx_def {m : ℕ} :
    (countOnesMultiIdx : (Fin m → Fin 2) → Fin (m + 1)) =
      fun idx ↦ ⟨(Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans_eq
          (Fintype.card_fin m))⟩ := rfl

@[simp, grind =]
theorem countOnesMultiIdx_apply {m : ℕ} (idx : Fin m → Fin 2) :
    (countOnesMultiIdx idx : ℕ) =
      (Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card := rfl

theorem countOnesMultiIdx_stdMultiIdx (m : ℕ) (j : Fin (m + 1)) :
    countOnesMultiIdx (stdMultiIdx m j) = j := by
  ext
  rw [countOnesMultiIdx_apply]
  have hfilt : Finset.univ.filter (fun r : Fin m ↦ stdMultiIdx m j r = 1) =
      Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (j : ℕ)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, stdMultiIdx_apply]
    by_cases h : (r : ℕ) < (j : ℕ) <;> simp [h]
  rw [hfilt, card_filter_lt_eq (Nat.lt_succ_iff.mp j.isLt)]

/-- Every component `T.comp idx` of a symmetric $m$-tensor equals `T.comp (stdMultiIdx m j)` where
$j$ is the multiplicity of index $1$ in `idx`. -/
theorem SymmetricTensor.comp_eq_stdMultiIdx {m : ℕ} (T : SymmetricTensor m)
    (idx : Fin m → Fin 2) :
    T.comp idx = T.comp (stdMultiIdx m (countOnesMultiIdx idx)) := by
  classical
  let j : Fin (m + 1) := countOnesMultiIdx idx
  let idx' : Fin m → Fin 2 := stdMultiIdx m j
  let S₁ : Finset (Fin m) := Finset.univ.filter (fun r ↦ idx r = 1)
  let S₀ : Finset (Fin m) := Finset.univ.filter (fun r ↦ idx r = 0)
  let T₁ : Finset (Fin m) := Finset.univ.filter (fun r ↦ idx' r = 1)
  let T₀ : Finset (Fin m) := Finset.univ.filter (fun r ↦ idx' r = 0)
  have hcard1 : T₁.card = S₁.card := by
    change (countOnesMultiIdx idx' : ℕ) = S₁.card
    rw [show idx' = stdMultiIdx m j from rfl, countOnesMultiIdx_stdMultiIdx]
    rfl
  have hneg_eq : ∀ g : Fin m → Fin 2,
      Finset.univ.filter (fun r : Fin m ↦ ¬ g r = 1) =
        Finset.univ.filter (fun r : Fin m ↦ g r = 0) := fun g ↦ by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨g r, rfl⟩ with h | h <;> simp [h]
  have hpartS : S₁.card + S₀.card = m := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun r ↦ idx r = 1)
    rw [hneg_eq idx, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hpartT : T₁.card + T₀.card = m := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun r ↦ idx' r = 1)
    rw [hneg_eq idx', Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let e₁ : T₁ ≃ S₁ := Fintype.equivOfCardEq (by simp [hcard1])
  let e₀ : T₀ ≃ S₀ := Fintype.equivOfCardEq (by simp; omega)
  have memT₀ : ∀ {r : Fin m}, r ∉ T₁ → r ∈ T₀ := fun {r} hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne : idx' r ≠ 1 := fun h1 ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      rcases Fin.exists_fin_two.mp ⟨idx' r, rfl⟩ with h | h
      · exact h
      · exact False.elim (hne h)⟩
  have memS₀ : ∀ {r : Fin m}, r ∉ S₁ → r ∈ S₀ := fun {r} hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hne : idx r ≠ 1 := fun h1 ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      rcases Fin.exists_fin_two.mp ⟨idx r, rfl⟩ with h | h
      · exact h
      · exact False.elim (hne h)⟩
  let toFun : Fin m → Fin m := fun r ↦
    if hr : r ∈ T₁ then (e₁ ⟨r, hr⟩).1 else (e₀ ⟨r, memT₀ hr⟩).1
  let invFun : Fin m → Fin m := fun r ↦
    if hr : r ∈ S₁ then (e₁.symm ⟨r, hr⟩).1 else (e₀.symm ⟨r, memS₀ hr⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun r ↦ by
    dsimp only [toFun, invFun]
    split_ifs with hr1 hr2 hr2
    · exact congrArg Subtype.val (e₁.symm_apply_apply _)
    · exact False.elim (hr2 (e₁ ⟨r, hr1⟩).2)
    · have h1 := (Finset.mem_filter.mp hr2).2
      have h0 := (Finset.mem_filter.mp (e₀ ⟨r, memT₀ hr1⟩).2).2
      omega
    · exact congrArg Subtype.val (e₀.symm_apply_apply _)
  have hright : Function.RightInverse invFun toFun := fun r ↦ by
    dsimp only [toFun, invFun]
    split_ifs with hr1 hr2 hr2
    · exact congrArg Subtype.val (e₁.apply_symm_apply _)
    · exact False.elim (hr2 (e₁.symm ⟨r, hr1⟩).2)
    · have h1 := (Finset.mem_filter.mp hr2).2
      have h0 := (Finset.mem_filter.mp (e₀.symm ⟨r, memS₀ hr1⟩).2).2
      omega
    · exact congrArg Subtype.val (e₀.apply_symm_apply _)
  let σ : Equiv.Perm (Fin m) := ⟨toFun, invFun, hleft, hright⟩
  have hcomp_eq : idx ∘ σ = idx' := by
    funext r
    change idx (toFun r) = idx' r
    dsimp only [toFun]
    split_ifs with hr
    · rw [(Finset.mem_filter.mp (e₁ ⟨r, hr⟩).2).2, (Finset.mem_filter.mp hr).2]
    · rw [(Finset.mem_filter.mp (e₀ ⟨r, memT₀ hr⟩).2).2, (Finset.mem_filter.mp (memT₀ hr)).2]
  change T.comp idx = T.comp idx'
  rw [← hcomp_eq, T.comp_perm σ idx]

/-- Involutive orthogonal reflection on $\mathbb{R}^2$ mapping the first standard basis vector
$\mathbf{e}_0 \mapsto \mathbf{w}^\perp(\psi)$ and the second standard basis vector
$\mathbf{e}_1 \mapsto \mathbf{w}(\psi)$. -/
noncomputable def rayReflection (ψ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring }

lemma rayReflection_def (ψ : ℝ) :
    (rayReflection ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun v ↦ v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ := rfl

@[simp, grind =]
theorem rayReflection_apply (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rayReflection ψ v = v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ := rfl

theorem rayReflection_single_zero (ψ : ℝ) :
    rayReflection ψ (EuclideanSpace.single 0 (1 : ℝ)) = rayUnitTangent ψ := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem rayReflection_single_one (ψ : ℝ) :
    rayReflection ψ (EuclideanSpace.single 1 (1 : ℝ)) = rayUnitNormal ψ := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

theorem rayReflection_apply_apply (ψ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rayReflection ψ (rayReflection ψ v) = v := by
  ext i
  fin_cases i
  · change ((v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ) 0) * (rayUnitTangent ψ 0) +
        ((v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ) 1) * (rayUnitNormal ψ 0) = v 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rayUnitTangent_zero,
      rayUnitTangent_one, rayUnitNormal_zero, rayUnitNormal_one]
    linear_combination (v 0) * Real.cos_sq_add_sin_sq ψ
  · change ((v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ) 0) * (rayUnitTangent ψ 1) +
        ((v 0 • rayUnitTangent ψ + v 1 • rayUnitNormal ψ) 1) * (rayUnitNormal ψ 1) = v 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rayUnitTangent_zero,
      rayUnitTangent_one, rayUnitNormal_zero, rayUnitNormal_one]
    linear_combination (v 1) * Real.cos_sq_add_sin_sq ψ

/-- `rayReflection ψ` is an involution: $Q(\psi)^2 = I$. -/
theorem rayReflection_comp_self (ψ : ℝ) :
    rayReflection ψ ∘L rayReflection ψ = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v ↦ rayReflection_apply_apply ψ v

private noncomputable def pullbackRayReflection {m : ℕ} (ψ : ℝ) (T : SymmetricTensor m) :
    SymmetricTensor m where
  toContinuousMultilinearMap :=
    T.toContinuousMultilinearMap.compContinuousLinearMap (fun _ ↦ rayReflection ψ)
  symm σ v := by
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      SymmetricTensor.coe_toContinuousMultilinearMap]
    exact T.symm σ (fun r ↦ rayReflection ψ (v r))

private lemma pullbackRayReflection_pullbackRayReflection {m : ℕ} (ψ : ℝ) (T : SymmetricTensor m) :
    pullbackRayReflection ψ (pullbackRayReflection ψ T) = T := by
  refine SymmetricTensor.ext_apply fun v ↦ ?_
  change T (fun r ↦ rayReflection ψ (rayReflection ψ (v r))) = T v
  simp_rw [rayReflection_apply_apply]

/-- The $(m + 1) \times (m + 1)$ frame-transformation matrix $A(\psi)$ relating the mixed ray
transforms $Y_k = \mathcal{K}^{(k)}\mathbf{f}(\psi, p)$ to the Radon transforms of the standard
multi-index tensor components $X_j = \mathcal{R}(f_{\mathrm{stdMultiIdx}(m, j)})(\psi, p)$. -/
noncomputable def tensorMatrixA (m : ℕ) (ψ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun k j : Fin (m + 1) ↦
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin m → Fin 2 ↦
        (Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card = (j : ℕ)),
      ∏ r : Fin m, mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k r (idx r)

lemma tensorMatrixA_def (m : ℕ) (ψ : ℝ) :
    tensorMatrixA m ψ = Matrix.of fun k j : Fin (m + 1) ↦
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin m → Fin 2 ↦
          (Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card = (j : ℕ)),
        ∏ r : Fin m, mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k r (idx r) := rfl

@[simp, grind =]
theorem tensorMatrixA_apply (m : ℕ) (ψ : ℝ) (k j : Fin (m + 1)) :
    tensorMatrixA m ψ k j =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin m → Fin 2 ↦
          (Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card = (j : ℕ)),
        ∏ r : Fin m, mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k r (idx r) := rfl

private lemma eval_mixedDirVec_ray_eq_sum_tensorMatrixA {m : ℕ} (T : SymmetricTensor m)
    (ψ : ℝ) (k : Fin (m + 1)) :
    T (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m (k : ℕ)) =
      ∑ j : Fin (m + 1), tensorMatrixA m ψ k j * T.comp (stdMultiIdx m j) := by
  rw [T.apply_eq_sum_comp]
  have hterm : ∀ idx : Fin m → Fin 2,
      (∏ r : Fin m, mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k r (idx r)) *
          T.comp idx =
        (∏ r : Fin m, mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k r (idx r)) *
          T.comp (stdMultiIdx m (countOnesMultiIdx idx)) := fun idx ↦ by
    rw [SymmetricTensor.comp_eq_stdMultiIdx T idx]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := countOnesMultiIdx) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : (Finset.univ.filter fun idx : Fin m → Fin 2 ↦ countOnesMultiIdx idx = j) =
      Finset.univ.filter fun idx : Fin m → Fin 2 ↦
        (Finset.univ.filter (fun r : Fin m ↦ idx r = 1)).card = (j : ℕ) := by
    ext idx; simp [countOnesMultiIdx_apply, Fin.ext_iff]
  rw [hfilt, tensorMatrixA_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hj : countOnesMultiIdx idx = j :=
    Fin.ext (by simpa [countOnesMultiIdx_apply] using (Finset.mem_filter.mp hidx).2)
  rw [hj]

private lemma pullbackRayReflection_comp_stdMultiIdx {m : ℕ} (ψ : ℝ)
    (T : SymmetricTensor m) (k : Fin (m + 1)) :
    (pullbackRayReflection ψ T).comp (stdMultiIdx m k) =
      ∑ j : Fin (m + 1), tensorMatrixA m ψ k j * T.comp (stdMultiIdx m j) := by
  have hvec : (fun r : Fin m ↦ rayReflection ψ (EuclideanSpace.single (stdMultiIdx m k r) 1)) =
      mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k := by
    ext r i
    simp only [stdMultiIdx_apply, mixedDirVec_apply]
    split_ifs
    · rw [rayReflection_single_one]
    · rw [rayReflection_single_zero]
  have heval : (pullbackRayReflection ψ T).comp (stdMultiIdx m k) =
      T (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m k) := by
    rw [SymmetricTensor.comp_apply]
    change T (fun r ↦ rayReflection ψ (EuclideanSpace.single (stdMultiIdx m k r) 1)) = _
    rw [hvec]
  rw [heval, eval_mixedDirVec_ray_eq_sum_tensorMatrixA]

private lemma exists_stdMultiIdx_basis_tensor (m : ℕ) (i : Fin (m + 1)) :
    ∃ B : SymmetricTensor m, ∀ j : Fin (m + 1),
      B.comp (stdMultiIdx m j) = if i = j then 1 else 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let E : SymmetricTensor m := SymmetricTensor.mixedSymProd e₀ e₁ m (i : ℕ)
  have h00 : inner ℝ e₀ e₀ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, EuclideanSpace.single]
  have h11 : inner ℝ e₁ e₁ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₁, EuclideanSpace.single]
  have h01 : inner ℝ e₀ e₁ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, e₁, EuclideanSpace.single]
  have h10 : inner ℝ e₁ e₀ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₀, e₁, EuclideanSpace.single]
  have hE_eval : ∀ j : Fin (m + 1),
      E.comp (stdMultiIdx m j) =
        (Nat.factorial m : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin m), ∏ r : Fin m,
            if ((r : ℕ) < (i : ℕ) ↔ ((σ r : ℕ) < (j : ℕ))) then (1 : ℝ) else 0 := by
    intro j
    rw [SymmetricTensor.comp_apply, SymmetricTensor.mixedSymProd_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [mixedDirVec_apply, stdMultiIdx_apply]
    by_cases hi : (r : ℕ) < (i : ℕ) <;> by_cases hj : (σ r : ℕ) < (j : ℕ)
    · simp only [hi, hj, iff_self, ↓reduceIte]; exact h11
    · simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte]; exact h10
    · simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte]; exact h01
    · simp only [hi, hj, iff_self, ↓reduceIte]; exact h00
  have hE_ne : ∀ j : Fin (m + 1), i ≠ j → E.comp (stdMultiIdx m j) = 0 := by
    intro j hij
    rw [hE_eval]
    have hterm : ∀ σ : Equiv.Perm (Fin m),
        (∏ r : Fin m,
          if ((r : ℕ) < (i : ℕ) ↔ ((σ r : ℕ) < (j : ℕ))) then (1 : ℝ) else 0) = 0 := by
      intro σ
      by_contra hnz
      change (∏ r : Fin m, _) ≠ 0 at hnz
      rw [Finset.prod_ne_zero_iff] at hnz
      have hbij : (Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (i : ℕ))).card =
          (Finset.univ.filter (fun r : Fin m ↦ (r : ℕ) < (j : ℕ))).card := by
        refine Finset.card_bij (fun r _ ↦ σ r) ?_ ?_ ?_
        · intro r hr_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hr := hnz r (Finset.mem_univ r)
          by_contra hlt
          have hnot : ¬ ((r : ℕ) < (i : ℕ) ↔ ((σ r : ℕ) < (j : ℕ))) :=
            fun hiff ↦ hlt (hiff.mp (Finset.mem_filter.mp hr_mem).2)
          simp [hnot] at hr
        · intro r₁ _ r₂ _ h; exact σ.injective h
        · intro s hs_mem
          refine ⟨σ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply s⟩
          have hr := hnz (σ.symm s) (Finset.mem_univ _)
          by_contra hlt
          have hnot : ¬ (((σ.symm s : Fin m) : ℕ) < (i : ℕ) ↔ ((s : ℕ) < (j : ℕ))) := by
            intro hiff
            exact hlt (hiff.mpr (by simpa using (Finset.mem_filter.mp hs_mem).2))
          simp [hnot] at hr
      rw [card_filter_lt_eq (Nat.lt_succ_iff.mp i.isLt),
        card_filter_lt_eq (Nat.lt_succ_iff.mp j.isLt)] at hbij
      exact hij (Fin.ext hbij)
    simp [hterm]
  have hE_pos : 0 < E.comp (stdMultiIdx m i) := by
    rw [hE_eval]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))) ?_
    refine Finset.sum_pos' (fun σ _ ↦ Finset.prod_nonneg fun r _ ↦ by split_ifs <;> norm_num)
      ⟨1, Finset.mem_univ 1, ?_⟩
    simp
  refine ⟨(E.comp (stdMultiIdx m i))⁻¹ • E, fun j ↦ ?_⟩
  rw [SymmetricTensor.comp_smul]
  split_ifs with hij
  · subst hij; exact inv_mul_cancel₀ hE_pos.ne'
  · rw [hE_ne j hij, mul_zero]

/-- The frame-transformation matrix $A(\psi)$ is an involution: $A(\psi)^2 = I_{m+1}$. -/
theorem tensorMatrixA_mul_self (m : ℕ) (ψ : ℝ) :
    tensorMatrixA m ψ * tensorMatrixA m ψ = 1 := by
  ext k i
  obtain ⟨B, hB⟩ := exists_stdMultiIdx_basis_tensor m i
  have h1 := pullbackRayReflection_comp_stdMultiIdx ψ (pullbackRayReflection ψ B) k
  rw [pullbackRayReflection_pullbackRayReflection] at h1
  simp_rw [pullbackRayReflection_comp_stdMultiIdx ψ B] at h1
  have hsum : (∑ j : Fin (m + 1),
      tensorMatrixA m ψ k j * ∑ l : Fin (m + 1), tensorMatrixA m ψ j l * B.comp (stdMultiIdx m l)) =
      (tensorMatrixA m ψ * tensorMatrixA m ψ) k i := by
    simp [hB, Matrix.mul_apply]
  rw [hsum, hB k] at h1
  simpa [Matrix.one_apply, eq_comm] using h1.symm

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i)) :
    (∫ x : ℝ, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x : ℝ, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hg a (Finset.mem_insert_self a s)
    have hg' : ∀ i ∈ s, MeasureTheory.Integrable (g i) :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hs_int : MeasureTheory.Integrable (fun x : ℝ ↦ ∑ i ∈ s, g i x) := by
      clear ha ha_int ih hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb ih' =>
        simp only [Finset.sum_insert hb]
        exact (hg' b (Finset.mem_insert_self b t)).add
          (ih' fun i hi ↦ hg' i (Finset.mem_insert_of_mem hi))
    rw [MeasureTheory.integral_add ha_int hs_int, ih hg']

/-- Linear system $Y = A(\psi) X$ expressing the mixed ray transforms
$\mathcal{K}^{(k)}\mathbf{f}(\psi, p)$ in terms of the scalar Radon transforms of the standard
multi-index components of $\mathbf{f}$. -/
theorem mixedRayTransform_eq_sum_tensorMatrixA {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (k : Fin (m + 1)) (ψ p : ℝ) :
    mixedRayTransform (k : ℕ) f ψ p =
      ∑ j : Fin (m + 1), tensorMatrixA m ψ k j *
        scalarRadonTransform (fun x ↦ (f x).comp (stdMultiIdx m j)) ψ p := by
  rw [mixedRayTransform_eq_eval]
  have hpt : ∀ s : ℝ,
      f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)
        (mixedDirVec (rayUnitTangent ψ) (rayUnitNormal ψ) m (k : ℕ)) =
      ∑ j : Fin (m + 1), tensorMatrixA m ψ k j *
        (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).comp (stdMultiIdx m j) := fun s ↦
    eval_mixedDirVec_ray_eq_sum_tensorMatrixA
      (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)) ψ k
  simp_rw [hpt]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      MeasureTheory.Integrable (fun s : ℝ ↦
        tensorMatrixA m ψ k j *
          (f (p • rayUnitNormal ψ + s • rayUnitTangent ψ)).comp (stdMultiIdx m j)) :=
    fun j _ ↦ (integrable_rayLine_comp hf_cont hf_supp ψ p (stdMultiIdx m j)).const_mul _
  rw [integral_finset_sum' Finset.univ _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, scalarRadonTransform_apply]

/-- Inverted linear system $X = A(\psi) Y$ recovering the scalar Radon transform of every standard
multi-index component of $\mathbf{f}$ from its mixed ray transforms. -/
theorem scalarRadonTransform_comp_eq_sum_tensorMatrixA {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → SymmetricTensor m}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (k : Fin (m + 1)) (ψ p : ℝ) :
    scalarRadonTransform (fun x ↦ (f x).comp (stdMultiIdx m k)) ψ p =
      ∑ j : Fin (m + 1), tensorMatrixA m ψ k j * mixedRayTransform (j : ℕ) f ψ p := by
  simp_rw [mixedRayTransform_eq_sum_tensorMatrixA hf_cont hf_supp]
  let X : Fin (m + 1) → ℝ := fun l ↦
    scalarRadonTransform (fun x ↦ (f x).comp (stdMultiIdx m l)) ψ p
  have hmul : (∑ j : Fin (m + 1), tensorMatrixA m ψ k j * ∑ l : Fin (m + 1),
      tensorMatrixA m ψ j l * X l) =
      (tensorMatrixA m ψ * tensorMatrixA m ψ).mulVec X k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hmul, tensorMatrixA_mul_self, Matrix.one_mulVec]

/-- Assembles a `SymmetricTensor m` from its $m + 1$ standard multi-index components
$c_0, \dots, c_m \in \mathbb{R}$. -/
noncomputable def assembleSymmetricTensor (m : ℕ) (c : Fin (m + 1) → ℝ) :
    SymmetricTensor m where
  toContinuousMultilinearMap :=
    ∑ idx : Fin m → Fin 2,
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
        (c (countOnesMultiIdx idx))).compContinuousLinearMap
          (fun r : Fin m ↦ PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) (idx r))
  symm σ w := by
    simp only [sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, PiLp.proj_apply, smul_eq_mul]
    let e : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      { toFun := fun idx ↦ idx ∘ σ.symm
        invFun := fun idx ↦ idx ∘ σ
        left_inv := fun idx ↦ by ext r; simp
        right_inv := fun idx ↦ by ext r; simp }
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have hcnt : countOnesMultiIdx (idx ∘ σ.symm) = countOnesMultiIdx idx := by
      ext
      simp only [countOnesMultiIdx_apply, Function.comp_apply]
      refine Finset.card_bij (fun r _ ↦ σ.symm r) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h
        exact σ.symm.injective h
      · intro s hs
        exact ⟨σ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hs).2⟩, by simp⟩
    have hprod : (∏ r : Fin m, w (σ r) (idx r)) = ∏ r : Fin m, w r (e idx r) := by
      refine Fintype.prod_equiv σ _ _ fun r ↦ ?_
      simp [e]
    dsimp [e] at hprod ⊢
    rw [hcnt, hprod]

lemma assembleSymmetricTensor_def (m : ℕ) (c : Fin (m + 1) → ℝ) :
    (assembleSymmetricTensor m c).toContinuousMultilinearMap =
      ∑ idx : Fin m → Fin 2,
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
          (c (countOnesMultiIdx idx))).compContinuousLinearMap
            (fun r : Fin m ↦ PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) (idx r)) := rfl

@[simp, grind =]
theorem assembleSymmetricTensor_apply (m : ℕ) (c : Fin (m + 1) → ℝ)
    (w : Fin m → EuclideanSpace ℝ (Fin 2)) :
    assembleSymmetricTensor m c w =
      ∑ idx : Fin m → Fin 2, (∏ r : Fin m, w r (idx r)) * c (countOnesMultiIdx idx) := by
  rw [← SymmetricTensor.coe_toContinuousMultilinearMap (assembleSymmetricTensor m c),
    assembleSymmetricTensor_def]
  simp [smul_eq_mul]

theorem assembleSymmetricTensor_comp (m : ℕ) (c : Fin (m + 1) → ℝ)
    (idx₀ : Fin m → Fin 2) :
    (assembleSymmetricTensor m c).comp idx₀ = c (countOnesMultiIdx idx₀) := by
  rw [SymmetricTensor.comp_apply, assembleSymmetricTensor_apply]
  have hterm : ∀ idx : Fin m → Fin 2,
      (∏ r : Fin m, (EuclideanSpace.single (idx₀ r) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (idx r)) *
          c (countOnesMultiIdx idx) =
        if idx = idx₀ then c (countOnesMultiIdx idx₀) else 0 := by
    intro idx
    by_cases h : idx = idx₀
    · subst h
      have h1 : (∏ r : Fin m,
          (EuclideanSpace.single (idx r) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (idx r)) = 1 :=
        Finset.prod_eq_one fun r _ ↦ by simp [EuclideanSpace.single]
      rw [ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl)), h1, one_mul]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq))]
      obtain ⟨r, hr⟩ : ∃ r : Fin m, idx r ≠ idx₀ r := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      have h0 : (∏ r : Fin m,
          (EuclideanSpace.single (idx₀ r) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (idx r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [EuclideanSpace.single, hr])
      rw [h0, zero_mul]
  calc
    ∑ idx : Fin m → Fin 2,
        (∏ r : Fin m,
          (EuclideanSpace.single (idx₀ r) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) (idx r)) *
            c (countOnesMultiIdx idx)
      = ∑ idx : Fin m → Fin 2, if idx = idx₀ then c (countOnesMultiIdx idx₀) else 0 :=
        Finset.sum_congr rfl fun idx _ ↦ hterm idx
    _ = c (countOnesMultiIdx idx₀) := by simp

theorem assembleSymmetricTensor_eq_of_comp {m : ℕ} (T : SymmetricTensor m) :
    assembleSymmetricTensor m (fun k ↦ T.comp (stdMultiIdx m k)) = T := by
  refine SymmetricTensor.ext_comp fun idx ↦ ?_
  rw [assembleSymmetricTensor_comp]
  exact (SymmetricTensor.comp_eq_stdMultiIdx T idx).symm

end InvolutiveTensorMatrix

end Papers.arxiv_2502_05128
