module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sombuddha Bhattacharyya, Tuhin Mondal,
   Suman Kumar Sahoo, "The Momentum Light Ray Transform", arXiv:2510.18450v1,
   https://arxiv.org/abs/2510.18450v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18450.Defs

/-!
# Basic Symmetric Tensor Algebra, Contractions, and Linearity

This module provides the foundational algebraic and continuity infrastructure for symmetric
tensors on `EuclideanSpace ℝ (Fin d)` and `Spacetime n`: standard basis expansion in
`tensorComp`, symmetry characterization `tensorComp_sym_iff`, continuous linear map wrappers and
symmetry preservation for `contractLast`, `tensorSlice`, `symProd`, `symProdSub`, `contractPair`,
`JOp`, `JOpSub`, `contractDelta`, and `symProdDelta`, and explicit basis formulas for `JOp` and
`contractDelta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_18450

open MeasureTheory Set
open scoped InnerProductSpace

section BasisAndSymmetry

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]

/-- Basis expansion of a multilinear form on `EuclideanSpace ℝ (Fin d)` in standard coordinates. -/
theorem tensor_apply_eq_sum_tensorComp {d m : ℕ}
    (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ)
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    T v = ∑ idx : Fin m → Fin d, (∏ j, (v j (idx j) : ℂ)) * tensorComp T idx := by
  have hv : v = fun j ↦ ∑ i : Fin d, v j i • EuclideanSpace.single i (1 : ℝ) :=
    funext fun j ↦ euclideanSpace_eq_sum_single (v j)
  conv_lhs => rw [hv]
  rw [T.map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [T.map_smul_univ, Complex.real_smul, Complex.ofReal_prod]
  simp only [tensorComp_apply]

@[simp]
theorem tensorComp_zero {d m : ℕ} :
    tensorComp (0 : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) = 0 := by
  ext idx; simp

@[simp]
theorem tensorComp_add {d m : ℕ}
    (T₁ T₂ : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorComp (T₁ + T₂) = tensorComp T₁ + tensorComp T₂ := by
  ext idx; simp

@[simp]
theorem tensorComp_smul {d m : ℕ} (a : ℂ)
    (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    tensorComp (a • T) = a • tensorComp T := by
  ext idx; simp

/-- Two multilinear forms on `EuclideanSpace ℝ (Fin d)` agree iff their basis components do. -/
theorem tensorComp_ext {d m : ℕ}
    {T₁ T₂ : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ}
    (h : tensorComp T₁ = tensorComp T₂) : T₁ = T₂ := by
  ext v
  rw [tensor_apply_eq_sum_tensorComp T₁ v, tensor_apply_eq_sum_tensorComp T₂ v, h]

theorem tensorComp_eq_zero_iff {d m : ℕ}
    (T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :
    T = 0 ↔ tensorComp T = 0 := by
  constructor
  · rintro rfl; simp
  · intro h; exact tensorComp_ext (h.trans tensorComp_zero.symm)

/-- Symmetry of a multilinear form in terms of its standard basis components. -/
theorem tensorComp_sym_iff {d m : ℕ}
    {T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ} :
    T ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) m ↔
      ∀ (σ : Equiv.Perm (Fin m)) (idx : Fin m → Fin d),
        tensorComp T (idx ∘ σ) = tensorComp T idx := by
  rw [mem_symmetricTensorSpace_iff]
  constructor
  · intro hT σ idx
    rw [tensorComp_apply, tensorComp_apply]
    exact hT σ (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))
  · intro h σ v
    rw [tensor_apply_eq_sum_tensorComp T (v ∘ σ), tensor_apply_eq_sum_tensorComp T v]
    let e : (Fin m → Fin d) ≃ (Fin m → Fin d) :=
      { toFun := fun idx j ↦ idx (σ⁻¹ j)
        invFun := fun idx j ↦ idx (σ j)
        left_inv := fun idx ↦ funext fun j ↦ by simp
        right_inv := fun idx ↦ funext fun j ↦ by simp }
    refine Fintype.sum_equiv e _ _ fun idx ↦ ?_
    have he : e idx = fun j ↦ idx (σ⁻¹ j) := rfl
    have hidx : idx = (e idx) ∘ σ := by
      ext j; simp [he]
    rw [← h σ (e idx), ← hidx]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun j ↦ ?_
    simp [he]

private lemma exists_perm_comp_eq_of_fiber_card {α β : Type*} [Fintype α]
    [DecidableEq β] (f g : α → β)
    (hcard : ∀ y : β, Fintype.card { i : α // f i = y } = Fintype.card { j : α // g j = y }) :
    ∃ σ : Equiv.Perm α, f = g ∘ σ := by
  classical
  let φ : (y : β) → { i : α // f i = y } ≃ { j : α // g j = y } :=
    fun y ↦ Fintype.equivOfCardEq (hcard y)
  let σ : Equiv.Perm α :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨σ, funext fun i ↦ ?_⟩
  change f i = g ((φ (f i)) ⟨i, rfl⟩).1
  exact ((φ (f i)) ⟨i, rfl⟩).2.symm

/-- Symmetric tensors assign equal components to index tuples with matching fiber cardinalities. -/
theorem tensorComp_eq_of_fiber_card {d m : ℕ}
    {T : (EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) m)
    {idx₁ idx₂ : Fin m → Fin d}
    (hcard : ∀ y : Fin d,
      (Finset.univ.filter fun i ↦ idx₁ i = y).card =
        (Finset.univ.filter fun j ↦ idx₂ j = y).card) :
    tensorComp T idx₁ = tensorComp T idx₂ := by
  have hcard' : ∀ y : Fin d,
      Fintype.card { i : Fin m // idx₁ i = y } = Fintype.card { j : Fin m // idx₂ j = y } := by
    intro y
    simpa [Fintype.card_subtype] using hcard y
  rcases exists_perm_comp_eq_of_fiber_card idx₁ idx₂ hcard' with ⟨σ, rfl⟩
  exact tensorComp_sym_iff.mp hT σ idx₂

/-- Symmetric tensors evaluate equally on input tuples with matching fiber cardinalities. -/
theorem sym_apply_eq_of_fiber_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {m : ℕ} {T : E [×m]→L[ℝ] ℂ} (hT : T ∈ SymmetricTensorSpace E m)
    {v₁ v₂ : Fin m → E}
    (hcard : ∀ y : E,
      (Finset.univ.filter fun i ↦ v₁ i = y).card =
        (Finset.univ.filter fun j ↦ v₂ j = y).card) :
    T v₁ = T v₂ := by
  have hcard' : ∀ y : E,
      Fintype.card { i : Fin m // v₁ i = y } = Fintype.card { j : Fin m // v₂ j = y } := by
    intro y
    simpa [Fintype.card_subtype] using hcard y
  rcases exists_perm_comp_eq_of_fiber_card v₁ v₂ hcard' with ⟨σ, hσ⟩
  rw [hσ]
  exact (mem_symmetricTensorSpace_iff.mp hT) σ v₂

theorem contractLast_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (w : E) :
    contractLast (0 : E [×(m + 1)]→L[ℝ] ℂ) w = 0 := by
  ext v; simp

theorem contractLast_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (T₁ T₂ : E [×(m + 1)]→L[ℝ] ℂ) (w : E) :
    contractLast (T₁ + T₂) w = contractLast T₁ w + contractLast T₂ w := by
  ext v; simp

theorem contractLast_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (a : ℂ) (T : E [×(m + 1)]→L[ℝ] ℂ) (w : E) :
    contractLast (a • T) w = a • contractLast T w := by
  ext v; simp

/-- Continuous `ℂ`-linear map version of `contractLast`. -/
def contractLastCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (w : E) :
    (E [×(m + 1)]→L[ℝ] ℂ) →L[ℂ] (E [×m]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ contractLast T w
      map_add' := fun T₁ T₂ ↦ contractLast_add T₁ T₂ w
      map_smul' := fun a T ↦ contractLast_smul a T w }
    ‖w‖
    (fun T ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [contractLast_apply]
      refine (T.le_opNorm (Fin.snoc v w)).trans_eq ?_
      simp [Fin.prod_univ_castSucc]
      ring)

@[simp]
theorem contractLastCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (w : E) (T : E [×(m + 1)]→L[ℝ] ℂ) :
    contractLastCLM w T = contractLast T w := by
  simp [contractLastCLM]

private def permSnoc {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun j ↦ Fin.castSucc (σ j))
  invFun := Fin.lastCases (Fin.last m) (fun j ↦ Fin.castSucc (σ⁻¹ j))
  left_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv i := Fin.lastCases (by simp) (fun j ↦ by simp) i

theorem contractLast_mem_symmetricTensorSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {T : E [×(m + 1)]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace E (m + 1)) (w : E) :
    contractLast T w ∈ SymmetricTensorSpace E m := by
  rw [mem_symmetricTensorSpace_iff] at hT ⊢
  intro σ v
  rw [contractLast_apply, contractLast_apply]
  have hcomp : Fin.snoc (v ∘ σ) w = Fin.snoc v w ∘ permSnoc σ := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [permSnoc]
    · intro j; simp [permSnoc]
  rw [hcomp]
  exact hT (permSnoc σ) (Fin.snoc v w)

theorem tensorSlice_mem_symmetricTensorSpace {d m : ℕ}
    {T : (EuclideanSpace ℝ (Fin d)) [×(m + 1)]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) (m + 1)) (p : Fin d) :
    tensorSlice T p ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) m := by
  rw [tensorSlice_def]
  exact contractLast_mem_symmetricTensorSpace hT _

theorem symProd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) :
    symProd v (0 : E [×m]→L[ℝ] ℂ) = 0 := by
  ext x; simp

theorem symProd_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (u₁ u₂ : E [×m]→L[ℝ] ℂ) :
    symProd v (u₁ + u₂) = symProd v u₁ + symProd v u₂ := by
  ext x
  simp [add_mul, Finset.sum_add_distrib, mul_add]

theorem symProd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (v : E [×2]→L[ℝ] ℂ) (a : ℂ) (u : E [×m]→L[ℝ] ℂ) :
    symProd v (a • u) = a • symProd v u := by
  ext x
  simp only [symProd_apply, smul_apply, smul_eq_mul]
  have h1 : ∀ π : Equiv.Perm (Fin (m + 2)),
      (a * u fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j))) =
        a * (u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j)))) :=
    fun π ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

/-- Continuous `ℂ`-linear map version of `symProd v`. -/
def symProdCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (v : E [×2]→L[ℝ] ℂ) :
    (E [×m]→L[ℝ] ℂ) →L[ℂ] (E [×(m + 2)]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := symProd v
      map_add' := symProd_add v
      map_smul' := symProd_smul v }
    ‖v‖
    (fun u ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [symProd_apply, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm : ∀ π : Equiv.Perm (Fin (m + 2)),
          ‖u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j)))‖ ≤
            ‖u‖ * ‖v‖ * ∏ i : Fin (m + 2), ‖x i‖ := by
        intro π
        rw [norm_mul]
        have hu := u.le_opNorm (fun j ↦ x (π (Fin.castAdd 2 j)))
        have hv := v.le_opNorm (fun j ↦ x (π (Fin.natAdd m j)))
        have hprod : (∏ j : Fin m, ‖x (π (Fin.castAdd 2 j))‖) *
            (∏ j : Fin 2, ‖x (π (Fin.natAdd m j))‖) = ∏ i : Fin (m + 2), ‖x i‖ := by
          rw [← Fin.prod_univ_add (fun i ↦ ‖x (π i)‖)]
          exact Fintype.prod_equiv π _ _ fun _ ↦ rfl
        calc
          ‖u _‖ * ‖v _‖ ≤ (‖u‖ * ∏ j, ‖x (π (Fin.castAdd 2 j))‖) *
              (‖v‖ * ∏ j, ‖x (π (Fin.natAdd m j))‖) :=
            mul_le_mul hu hv (norm_nonneg _) (by positivity)
          _ = ‖u‖ * ‖v‖ * ((∏ j, ‖x (π (Fin.castAdd 2 j))‖) *
              (∏ j, ‖x (π (Fin.natAdd m j))‖)) := by ring
          _ = ‖u‖ * ‖v‖ * ∏ i, ‖x i‖ := by rw [hprod]
      have hsum : ‖∑ π : Equiv.Perm (Fin (m + 2)),
          u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j)))‖ ≤
          (Nat.factorial (m + 2) : ℝ) * (‖u‖ * ‖v‖ * ∏ i, ‖x i‖) := by
        calc
          _ ≤ ∑ _π : Equiv.Perm (Fin (m + 2)), ‖u‖ * ‖v‖ * ∏ i, ‖x i‖ :=
            norm_sum_le_of_le _ fun π _ ↦ hterm π
          _ = (Nat.factorial (m + 2) : ℝ) * (‖u‖ * ‖v‖ * ∏ i, ‖x i‖) := by
            simp [Finset.sum_const, Fintype.card_perm]
      have hfac : (0 : ℝ) < Nat.factorial (m + 2) := by positivity
      calc
        ((Nat.factorial (m + 2) : ℝ)⁻¹ *
            ‖∑ π : Equiv.Perm (Fin (m + 2)),
              u (fun j ↦ x (π (Fin.castAdd 2 j))) * v (fun j ↦ x (π (Fin.natAdd m j)))‖)
          ≤ (Nat.factorial (m + 2) : ℝ)⁻¹ *
              ((Nat.factorial (m + 2) : ℝ) * (‖u‖ * ‖v‖ * ∏ i, ‖x i‖)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ‖v‖ * ‖u‖ * ∏ i, ‖x i‖ := by
          field_simp [hfac.ne'])

@[simp]
theorem symProdCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) :
    symProdCLM m v u = symProd v u := by
  simp [symProdCLM]

theorem symProd_mem_symmetricTensorSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (v : E [×2]→L[ℝ] ℂ) (u : E [×m]→L[ℝ] ℂ) :
    symProd v u ∈ SymmetricTensorSpace E (m + 2) := by
  rw [mem_symmetricTensorSpace_iff]
  intro σ x
  simp only [symProd_apply]
  congr 1
  refine Finset.sum_bij (fun π _ ↦ σ * π) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro π₁ _ π₂ _ h
    exact mul_left_cancel h
  · intro π _
    exact ⟨σ⁻¹ * π, Finset.mem_univ _, by simp⟩
  · intro π _
    rfl

/-- Continuous `ℂ`-linear map version of `ContinuousMultilinearMap.domDomCongr`. -/
def domDomCongrCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} (e : Fin m ≃ Fin k) :
    (E [×m]→L[ℝ] ℂ) →L[ℂ] (E [×k]→L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMultilinearMap.domDomCongr e
      map_add' := fun T₁ T₂ ↦ by ext v; simp
      map_smul' := fun a T ↦ by ext v; simp }
    1
    (fun T ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ContinuousMultilinearMap.domDomCongr_apply]
      calc
        ‖T (fun i ↦ v (e i))‖ ≤ ‖T‖ * ∏ i : Fin m, ‖v (e i)‖ := T.le_opNorm _
        _ = ‖T‖ * ∏ j : Fin k, ‖v j‖ := by
          congr 1
          exact Fintype.prod_equiv e _ _ fun _ ↦ rfl)

@[simp]
theorem domDomCongrCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k m : ℕ} (e : Fin m ≃ Fin k) (T : E [×m]→L[ℝ] ℂ) :
    domDomCongrCLM e T = T.domDomCongr e := by
  simp [domDomCongrCLM]

/-- `ContinuousMultilinearMap.domDomCongr` preserves `SymmetricTensorSpace`. -/
theorem domDomCongr_mem_symmetricTensorSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k m : ℕ} (e : Fin m ≃ Fin k) {T : E [×m]→L[ℝ] ℂ}
    (hT : T ∈ SymmetricTensorSpace E m) :
    T.domDomCongr e ∈ SymmetricTensorSpace E k := by
  rw [mem_symmetricTensorSpace_iff] at hT ⊢
  intro σ v
  rw [ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply]
  let σ' : Equiv.Perm (Fin m) := e.trans (σ.trans e.symm)
  have hcomp : (fun i ↦ v (σ (e i))) = (fun i ↦ v (e i)) ∘ σ' := by
    ext i; simp [σ']
  change T (fun i ↦ v (σ (e i))) = T (fun i ↦ v (e i))
  rw [hcomp]
  exact hT σ' (fun i ↦ v (e i))

theorem symProdSub_mem_symmetricTensorSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) (v : E [×2]→L[ℝ] ℂ) (u : E [×(m - 2)]→L[ℝ] ℂ) :
    symProdSub hm v u ∈ SymmetricTensorSpace E m := by
  rw [symProdSub_def]
  exact domDomCongr_mem_symmetricTensorSpace _ (symProd_mem_symmetricTensorSpace v u)

theorem contractPair_zero {d m : ℕ}
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ) :
    contractPair v (0 : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) = 0 := by
  ext x; simp

theorem contractPair_add {d m : ℕ}
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (u₁ u₂ : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) :
    contractPair v (u₁ + u₂) = contractPair v u₁ + contractPair v u₂ := by
  ext x
  simp [mul_add, Finset.sum_add_distrib]

theorem contractPair_smul {d m : ℕ}
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (a : ℂ) (u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) :
    contractPair v (a • u) = a • contractPair v u := by
  ext x
  simp only [contractPair_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Continuous `ℂ`-linear map version of `contractPair v`. -/
def contractPairCLM {d : ℕ} (m : ℕ)
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ) :
    ((EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) →L[ℂ]
      ((EuclideanSpace ℝ (Fin d)) [×m]→L[ℝ] ℂ) :=
  ∑ a : Fin d, ∑ b : Fin d,
    v ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] •
      (contractLastCLM (EuclideanSpace.single a (1 : ℝ))).comp
        (contractLastCLM (EuclideanSpace.single b (1 : ℝ)))

@[simp]
theorem contractPairCLM_apply {d : ℕ} (m : ℕ)
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    (u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ) :
    contractPairCLM m v u = contractPair v u := by
  ext x
  simp [contractPairCLM, contractPair_def]

theorem contractPair_mem_symmetricTensorSpace {d m : ℕ}
    (v : (EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℂ)
    {u : (EuclideanSpace ℝ (Fin d)) [×(m + 2)]→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) (m + 2)) :
    contractPair v u ∈ SymmetricTensorSpace (EuclideanSpace ℝ (Fin d)) m := by
  rw [contractPair_def]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  refine Submodule.smul_mem _ _ ?_
  exact contractLast_mem_symmetricTensorSpace (contractLast_mem_symmetricTensorSpace hu _) _

theorem JOp_zero (n : ℕ) (c : ℝ) (m : ℕ) :
    JOp n c m 0 = 0 := by
  rw [JOp_def]; exact contractPair_zero _

theorem JOp_add (n : ℕ) (c : ℝ) (m : ℕ) (u₁ u₂ : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOp n c m (u₁ + u₂) = JOp n c m u₁ + JOp n c m u₂ := by
  rw [JOp_def, JOp_def, JOp_def]; exact contractPair_add _ u₁ u₂

theorem JOp_smul (n : ℕ) (c : ℝ) (m : ℕ) (a : ℂ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOp n c m (a • u) = a • JOp n c m u := by
  rw [JOp_def, JOp_def]; exact contractPair_smul _ a u

/-- Continuous `ℂ`-linear map version of `JOp`. -/
def JOpCLM (n : ℕ) (c : ℝ) (m : ℕ) :
    ((Spacetime n) [×(m + 2)]→L[ℝ] ℂ) →L[ℂ] ((Spacetime n) [×m]→L[ℝ] ℂ) :=
  contractPairCLM m (minkowskiTensor n c)

@[simp]
theorem JOpCLM_apply (n : ℕ) (c : ℝ) (m : ℕ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOpCLM n c m u = JOp n c m u := by
  rw [JOpCLM, JOp_def]
  exact contractPairCLM_apply m (minkowskiTensor n c) u

theorem JOp_mem_symmetricTensorSpace (n : ℕ) (c : ℝ) (m : ℕ)
    {u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace (Spacetime n) (m + 2)) :
    JOp n c m u ∈ SymmetricTensorSpace (Spacetime n) m := by
  rw [JOp_def]; exact contractPair_mem_symmetricTensorSpace _ hu

/-- Cast `JOp` to accept rank `m` when `2 ≤ m`, matching `J : S^m → S^(m-2)`. -/
def JOpSub (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (u : (Spacetime n) [×m]→L[ℝ] ℂ) : (Spacetime n) [×(m - 2)]→L[ℝ] ℂ :=
  JOp n c (m - 2)
    (ContinuousMultilinearMap.domDomCongr (finCongr (by omega : m = m - 2 + 2)) u)

lemma JOpSub_def (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (u : (Spacetime n) [×m]→L[ℝ] ℂ) :
    JOpSub n c hm u =
      JOp n c (m - 2)
        (ContinuousMultilinearMap.domDomCongr (finCongr (by omega : m = m - 2 + 2)) u) := by
  rw [JOpSub]

@[simp]
theorem JOpSub_apply (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m)
    (u : (Spacetime n) [×m]→L[ℝ] ℂ) (x : Fin (m - 2) → Spacetime n) :
    JOpSub n c hm u x =
      JOp n c (m - 2)
        (ContinuousMultilinearMap.domDomCongr (finCongr (by omega : m = m - 2 + 2)) u) x := by
  rw [JOpSub_def]

theorem JOpSub_add_two (n : ℕ) (c : ℝ) (m : ℕ)
    (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOpSub n c (by omega : 2 ≤ m + 2) u = JOp n c m u := by
  rw [JOpSub_def]
  ext x
  simp

theorem JOpSub_mem_symmetricTensorSpace (n : ℕ) (c : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {u : (Spacetime n) [×m]→L[ℝ] ℂ} (hu : u ∈ SymmetricTensorSpace (Spacetime n) m) :
    JOpSub n c hm u ∈ SymmetricTensorSpace (Spacetime n) (m - 2) := by
  rw [JOpSub_def]
  exact JOp_mem_symmetricTensorSpace n c (m - 2) (domDomCongr_mem_symmetricTensorSpace _ hu)

theorem contractDelta_zero {n m : ℕ} :
    contractDelta (0 : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) = 0 := by
  rw [contractDelta_def]; exact contractPair_zero _

theorem contractDelta_add {n m : ℕ} (u₁ u₂ : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) :
    contractDelta (u₁ + u₂) = contractDelta u₁ + contractDelta u₂ := by
  rw [contractDelta_def, contractDelta_def, contractDelta_def]; exact contractPair_add _ u₁ u₂

theorem contractDelta_smul {n m : ℕ} (a : ℂ) (u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) :
    contractDelta (a • u) = a • contractDelta u := by
  rw [contractDelta_def, contractDelta_def]; exact contractPair_smul _ a u

theorem contractDelta_mem_symmetricTensorSpace {n m : ℕ}
    {u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ}
    (hu : u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2)) :
    contractDelta u ∈ SymmetricTensorSpace (SpaceVec n) m := by
  rw [contractDelta_def]; exact contractPair_mem_symmetricTensorSpace _ hu

theorem symProdDelta_zero {n m : ℕ} :
    symProdDelta (0 : (SpaceVec n) [×m]→L[ℝ] ℂ) = 0 := by
  rw [symProdDelta_def]; exact symProd_zero _

theorem symProdDelta_add {n m : ℕ} (u₁ u₂ : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    symProdDelta (u₁ + u₂) = symProdDelta u₁ + symProdDelta u₂ := by
  rw [symProdDelta_def, symProdDelta_def, symProdDelta_def]; exact symProd_add _ u₁ u₂

theorem symProdDelta_smul {n m : ℕ} (a : ℂ) (u : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    symProdDelta (a • u) = a • symProdDelta u := by
  rw [symProdDelta_def, symProdDelta_def]; exact symProd_smul _ a u

theorem symProdDelta_mem_symmetricTensorSpace {n m : ℕ}
    (u : (SpaceVec n) [×m]→L[ℝ] ℂ) :
    symProdDelta u ∈ SymmetricTensorSpace (SpaceVec n) (m + 2) := by
  rw [symProdDelta_def]; exact symProd_mem_symmetricTensorSpace _ u

/-- Standard basis evaluation of the Minkowski metric tensor `minkowskiTensor n c`. -/
theorem minkowskiTensor_basis {n : ℕ} (c : ℝ) (a b : Fin (n + 1)) :
    minkowskiTensor n c ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] =
      if a = b then (if a = 0 then -((c : ℂ) ^ 2) else 1) else 0 := by
  rw [minkowskiTensor_apply]
  refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
  · simp [EuclideanSpace.single]
  · intro q
    simp [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
  · intro p
    simp [EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff]
  · intro p q
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.single,
      PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    have hp0 : (0 : Fin (n + 1)) ≠ p.succ := by simp [Fin.ext_iff]
    have hq0 : (0 : Fin (n + 1)) ≠ q.succ := by simp [Fin.ext_iff]
    simp only [hp0, hq0, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_add]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single p] <;> simp
    · simp only [Ne.symm hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hip : i = p
      · subst hip; simp [hpq]
      · simp [hip]

/-- Standard basis evaluation of the spatial Kronecker tensor `euclideanDelta n`. -/
theorem euclideanDelta_basis {n : ℕ} (a b : Fin n) :
    euclideanDelta n ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] =
      if a = b then 1 else 0 := by
  rw [euclideanDelta_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.single, PiLp.single_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a] <;> simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = a
    · subst hia; simp [hab]
    · simp [hia]

theorem snoc_single_eq {d m : ℕ} (idx : Fin m → Fin d) (a : Fin d) :
    Fin.snoc (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))
      (EuclideanSpace.single a (1 : ℝ)) =
      fun j ↦ EuclideanSpace.single (Fin.snoc (α := fun _ ↦ Fin d) idx a j) (1 : ℝ) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro k; simp

theorem JOp_tensorComp_apply (n : ℕ) (c : ℝ) (m : ℕ)
    (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) (idx : Fin m → Fin (n + 1)) :
    tensorComp (JOp n c m u) idx =
      -((c : ℂ) ^ 2) * tensorComp u (Fin.snoc (Fin.snoc idx 0) 0) +
        ∑ p : Fin n, tensorComp u (Fin.snoc (Fin.snoc idx (Fin.succ p)) (Fin.succ p)) := by
  rw [tensorComp_apply, JOp_apply, contractPair_apply]
  simp_rw [snoc_single_eq, ← tensorComp_apply, minkowskiTensor_basis]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp [Fin.ext_iff]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, Fin.succ_inj]

theorem contractDelta_tensorComp_apply {n m : ℕ}
    (u : (SpaceVec n) [×(m + 2)]→L[ℝ] ℂ) (idx : Fin m → Fin n) :
    tensorComp (contractDelta u) idx =
      ∑ p : Fin n, tensorComp u (Fin.snoc (Fin.snoc idx p) p) := by
  rw [tensorComp_apply, contractDelta_apply, contractPair_apply]
  simp_rw [snoc_single_eq, ← tensorComp_apply, euclideanDelta_basis]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

theorem JOp_eq_contractPair_one (n m : ℕ) (u : (Spacetime n) [×(m + 2)]→L[ℝ] ℂ) :
    JOp n 1 m u = contractPair (minkowskiTensor n 1) u :=
  JOp_def n 1 m u

theorem JOp_ne_contractPair_inv :
    JOp 2 2 0 ≠ contractPair (minkowskiTensor 2 (1 / 2)) := by
  intro h
  have h1 := congrArg (fun f ↦ tensorComp (f (minkowskiTensor 2 1)) ![]) h
  rw [JOp_tensorComp_apply] at h1
  have h2 : tensorComp (contractPair (minkowskiTensor 2 (1 / 2)) (minkowskiTensor 2 1)) ![] =
      -((1 / 2 : ℂ) ^ 2) * (-1) + 2 := by
    rw [tensorComp_apply, contractPair_apply]
    simp_rw [snoc_single_eq, ← tensorComp_apply, minkowskiTensor_basis]
    simp [tensorComp_apply, minkowskiTensor_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  rw [h2] at h1
  simp [tensorComp_apply, minkowskiTensor_apply, EuclideanSpace.single, PiLp.single_apply,
    Fin.sum_univ_two] at h1
  norm_num at h1

end BasisAndSymmetry

end Papers.arxiv_2510_18450
