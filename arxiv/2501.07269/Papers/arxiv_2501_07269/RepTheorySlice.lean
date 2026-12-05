module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Petr, Pavel Turek, "The wreath matrix",
   arXiv:2501.07269, https://arxiv.org/abs/2501.07269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07269.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Data.ZMod.FinEquiv

import Mathlib.Tactic.Linarith

/-!
# Symmetric Group Action on Johnson Slice Modules `V_l`

This module defines the complex Johnson slice modules `V_l = ℂ[Johnson.Slice (ZMod n) l]`
and the canonical upward inclusion and downward sum intertwiners from Section 3 (`main.tex:269-278`)
of Jan Petr and Pavel Turek, *The wreath matrix* (`arXiv:2501.07269`).

## Main declarations

* `permFinEquivZMod`: canonical group isomorphism `Equiv.Perm (Fin n) ≃* Equiv.Perm (ZMod n)`.
* `sliceBasis`, `sliceBasisVec`, `sliceRepZMod`, `sliceRep`: canonical basis and `S_n`-module
  structure on `V_l`.
* `upSumMap`, `inclMap`, `inclIntertwining`, `downSumMap`: incidence maps `V_l → V_{l'}` and
  `V_{l'} → V_l`, equivariance, composition `inclMap_comp`, adjointness, injectivity
  (`inclMap_injective` for `2 * l' ≤ n`), and orthogonal complementation
  `disjoint_ker_downSumMap_range_inclMap`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2501_07269

/-! ### 1. Johnson Slice Modules `V_l` and Incidence Maps -/

/-- Canonical group isomorphism `Equiv.Perm (Fin n) ≃* Equiv.Perm (ZMod n)` via `ZMod.finEquiv`. -/
noncomputable def permFinEquivZMod (n : ℕ) [NeZero n] :
    Equiv.Perm (Fin n) ≃* Equiv.Perm (ZMod n) :=
  (ZMod.finEquiv n).toEquiv.permCongrHom

theorem permFinEquivZMod_apply {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permFinEquivZMod n σ (ZMod.finEquiv n j) = ZMod.finEquiv n (σ j) := by
  rw [permFinEquivZMod, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
  exact congrArg (ZMod.finEquiv n) (congrArg σ (Equiv.symm_apply_apply (ZMod.finEquiv n).toEquiv j))

/-- Canonical basis of the complex Johnson slice module `V_l = ℂ[Johnson.Slice (ZMod n) l]`. -/
noncomputable abbrev sliceBasis (n l : ℕ) :
    Module.Basis (Johnson.Slice (ZMod n) l) ℂ
      (MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :=
  MonoidAlgebra.basis (Johnson.Slice (ZMod n) l) ℂ

/-- Standard basis vector `v_A` in `V_l`. -/
noncomputable def sliceBasisVec (n l : ℕ) (A : Johnson.Slice (ZMod n) l) :
    MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l) :=
  MonoidAlgebra.single A 1

theorem sliceBasisVec_def (n l : ℕ) (A : Johnson.Slice (ZMod n) l) :
    sliceBasisVec n l A = MonoidAlgebra.single A 1 := (rfl)

theorem sliceBasis_apply (n l : ℕ) (A : Johnson.Slice (ZMod n) l) :
    sliceBasis n l A = sliceBasisVec n l A := (rfl)

/-- Action of `Equiv.Perm (ZMod n)` on `V_l = ℂ[Johnson.Slice (ZMod n) l]`. -/
noncomputable def sliceRepZMod (n l : ℕ) :
    Representation ℂ (Equiv.Perm (ZMod n))
      (MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) where
  toFun π := MonoidAlgebra.mapDomainLinearMap ℂ ℂ (permSlice π)
  map_one' := (sliceBasis n l).ext fun A ↦ by simp
  map_mul' τ π := (sliceBasis n l).ext fun A ↦ by simp

@[simp]
theorem sliceRepZMod_apply_single (n l : ℕ) (π : Equiv.Perm (ZMod n))
    (A : Johnson.Slice (ZMod n) l) (c : ℂ) :
    sliceRepZMod n l π (MonoidAlgebra.single A c) = MonoidAlgebra.single (permSlice π A) c := by
  simp [sliceRepZMod]

/-- Representation of `Equiv.Perm (Fin n)` on `V_l` transported via `permFinEquivZMod`. -/
noncomputable def sliceRep (n l : ℕ) [NeZero n] :
    Representation ℂ (Equiv.Perm (Fin n))
      (MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :=
  (sliceRepZMod n l).comp (permFinEquivZMod n).toMonoidHom

@[simp]
theorem sliceRep_apply_single (n l : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (A : Johnson.Slice (ZMod n) l) (c : ℂ) :
    sliceRep n l σ (MonoidAlgebra.single A c) =
      MonoidAlgebra.single (permSlice (permFinEquivZMod n σ) A) c :=
  sliceRepZMod_apply_single n l (permFinEquivZMod n σ) A c

theorem finrank_sliceModule (n l : ℕ) [NeZero n] :
    Module.finrank ℂ (MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) = n.choose l := by
  rw [Module.finrank_eq_card_basis (sliceBasis n l), Johnson.card_slice, ZMod.card]

/-- Unnormalized upward incidence map `v_A ↦ ∑_{A ⊆ B} v_B` from `V_l` to `V_{l'}`. -/
noncomputable def upSumMap (n l l' : ℕ) [NeZero n] :
    MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l) →ₗ[ℂ]
      MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l') :=
  (sliceBasis n l).constr ℂ fun A ↦
    ∑ B : Johnson.Slice (ZMod n) l', if A.1 ⊆ B.1 then sliceBasisVec n l' B else 0

@[simp]
theorem upSumMap_apply_single (n l l' : ℕ) [NeZero n] (A : Johnson.Slice (ZMod n) l) :
    upSumMap n l l' (sliceBasisVec n l A) =
      ∑ B : Johnson.Slice (ZMod n) l', if A.1 ⊆ B.1 then sliceBasisVec n l' B else 0 := by
  rw [upSumMap, ← sliceBasis_apply, Module.Basis.constr_basis]

theorem upSumMap_coeff (n l l' : ℕ) [NeZero n] (f : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l))
    (B : Johnson.Slice (ZMod n) l') :
    (upSumMap n l l' f).coeff B =
      ∑ A : Johnson.Slice (ZMod n) l, if A.1 ⊆ B.1 then f.coeff A else 0 := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> simp
  | single A c =>
    have hsm : MonoidAlgebra.single A c = c • sliceBasisVec n l A := by simp [sliceBasisVec_def]
    rw [hsm, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, upSumMap_apply_single,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single B (fun C _ hC ↦ by split_ifs <;> simp [sliceBasisVec_def, hC])
      (by simp)]
    rw [Finset.sum_eq_single A]
    · by_cases hAB : A.1 ⊆ B.1 <;> simp [hAB, sliceBasisVec_def]
    · intro C _ hC; simp [sliceBasisVec_def, hC]
    · simp

/-- Normalized inclusion map `V_l → V_{l'}` given by `v_A ↦ C(n-l, l'-l)⁻¹ ∑_{A ⊆ B} v_B`. -/
noncomputable def inclMap (n l l' : ℕ) [NeZero n] :
    MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l) →ₗ[ℂ]
      MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l') :=
  (((n - l).choose (l' - l) : ℂ)⁻¹) • upSumMap n l l'

theorem inclMap_def (n l l' : ℕ) [NeZero n] :
    inclMap n l l' = (((n - l).choose (l' - l) : ℂ)⁻¹) • upSumMap n l l' := (rfl)

theorem inclMap_apply_single (n l l' : ℕ) [NeZero n] (A : Johnson.Slice (ZMod n) l) :
    inclMap n l l' (sliceBasisVec n l A) =
      (((n - l).choose (l' - l) : ℂ)⁻¹) •
        ∑ B : Johnson.Slice (ZMod n) l', if A.1 ⊆ B.1 then sliceBasisVec n l' B else 0 := by
  simp [inclMap_def]

/-- Downward incidence map `v_B ↦ ∑_{A ⊆ B} v_A` from `V_{l'}` to `V_l`. -/
noncomputable def downSumMap (n l' l : ℕ) [NeZero n] :
    MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l') →ₗ[ℂ]
      MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l) :=
  (sliceBasis n l').constr ℂ fun B ↦
    ∑ A : Johnson.Slice (ZMod n) l, if A.1 ⊆ B.1 then sliceBasisVec n l A else 0

@[simp]
theorem downSumMap_apply_single (n l' l : ℕ) [NeZero n] (B : Johnson.Slice (ZMod n) l') :
    downSumMap n l' l (sliceBasisVec n l' B) =
      ∑ A : Johnson.Slice (ZMod n) l, if A.1 ⊆ B.1 then sliceBasisVec n l A else 0 := by
  rw [downSumMap, ← sliceBasis_apply, Module.Basis.constr_basis]

theorem downSumMap_coeff (n l' l : ℕ) [NeZero n]
    (g : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l'))
    (A : Johnson.Slice (ZMod n) l) :
    (downSumMap n l' l g).coeff A =
      ∑ B : Johnson.Slice (ZMod n) l', if A.1 ⊆ B.1 then g.coeff B else 0 := by
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs <;> simp
  | single B c =>
    have hsm : MonoidAlgebra.single B c = c • sliceBasisVec n l' B := by simp [sliceBasisVec_def]
    rw [hsm, map_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, downSumMap_apply_single,
      MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single A (fun C _ hC ↦ by split_ifs <;> simp [sliceBasisVec_def, hC])
      (by simp)]
    rw [Finset.sum_eq_single B]
    · by_cases hAB : A.1 ⊆ B.1 <;> simp [hAB, sliceBasisVec_def]
    · intro C _ hC; simp [sliceBasisVec_def, hC]
    · simp

private def permSliceEquiv {α : Type*} {l : ℕ} (π : Equiv.Perm α) :
    Johnson.Slice α l ≃ Johnson.Slice α l where
  toFun := permSlice π
  invFun := permSlice π⁻¹
  left_inv A := by simp [← permSlice_mul]
  right_inv A := by simp [← permSlice_mul]

private lemma permSlice_subset_iff {α : Type*} {l l' : ℕ} (π : Equiv.Perm α)
    (A : Johnson.Slice α l) (B : Johnson.Slice α l') :
    (permSlice π A).1 ⊆ (permSlice π B).1 ↔ A.1 ⊆ B.1 := by
  simp only [permSlice_val, Finset.map_subset_map]

theorem upSumMap_equivariant_zmod (n l l' : ℕ) [NeZero n] (π : Equiv.Perm (ZMod n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    upSumMap n l l' (sliceRepZMod n l π v) = sliceRepZMod n l' π (upSumMap n l l' v) := by
  have hcomp : upSumMap n l l' ∘ₗ sliceRepZMod n l π = sliceRepZMod n l' π ∘ₗ upSumMap n l l' := by
    apply (sliceBasis n l).ext
    intro A
    simp only [LinearMap.comp_apply, sliceBasis_apply, sliceBasisVec_def,
      sliceRepZMod_apply_single]
    change upSumMap n l l' (sliceBasisVec n l (permSlice π A)) =
      sliceRepZMod n l' π (upSumMap n l l' (sliceBasisVec n l A))
    rw [upSumMap_apply_single, upSumMap_apply_single, map_sum]
    simp_rw [apply_ite (sliceRepZMod n l' π), map_zero]
    refine (Fintype.sum_equiv (permSliceEquiv π)
      (fun B ↦ if A.1 ⊆ B.1 then sliceRepZMod n l' π (sliceBasisVec n l' B) else 0)
      (fun B ↦ if (permSlice π A).1 ⊆ B.1 then sliceBasisVec n l' B else 0)
      fun B ↦ ?_).symm
    have hsub : (permSlice π A).1 ⊆ (permSliceEquiv π B).1 ↔ A.1 ⊆ B.1 :=
      permSlice_subset_iff π A B
    by_cases hAB : A.1 ⊆ B.1
    · rw [ite_eq_left hAB, ite_eq_left (hsub.mpr hAB), sliceBasisVec_def,
        sliceRepZMod_apply_single]; rfl
    · rw [ite_eq_right hAB, ite_eq_right (fun h ↦ hAB (hsub.mp h))]
  exact congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) hcomp

theorem upSumMap_equivariant (n l l' : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    upSumMap n l l' (sliceRep n l σ v) = sliceRep n l' σ (upSumMap n l l' v) :=
  upSumMap_equivariant_zmod n l l' (permFinEquivZMod n σ) v

theorem inclMap_equivariant (n l l' : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    inclMap n l l' (sliceRep n l σ v) = sliceRep n l' σ (inclMap n l l' v) := by
  simp [inclMap_def, upSumMap_equivariant]

/-- `inclMap n l l'` as a `Representation.IntertwiningMap`. -/
noncomputable def inclIntertwining (n l l' : ℕ) [NeZero n] :
    Representation.IntertwiningMap (sliceRep n l) (sliceRep n l') where
  toLinearMap := inclMap n l l'
  isIntertwining' σ := LinearMap.ext fun v ↦ inclMap_equivariant n l l' σ v

@[simp]
theorem inclIntertwining_apply (n l l' : ℕ) [NeZero n]
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    inclIntertwining n l l' v = inclMap n l l' v := (rfl)

theorem downSumMap_equivariant (n l' l : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
    (v : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l')) :
    downSumMap n l' l (sliceRep n l' σ v) = sliceRep n l σ (downSumMap n l' l v) := by
  have hcomp : downSumMap n l' l ∘ₗ sliceRep n l' σ = sliceRep n l σ ∘ₗ downSumMap n l' l := by
    apply (sliceBasis n l').ext
    intro B
    simp only [LinearMap.comp_apply, sliceBasis_apply, sliceBasisVec_def,
      sliceRep_apply_single]
    change downSumMap n l' l (sliceBasisVec n l' (permSlice (permFinEquivZMod n σ) B)) =
      sliceRep n l σ (downSumMap n l' l (sliceBasisVec n l' B))
    rw [downSumMap_apply_single, downSumMap_apply_single, map_sum]
    simp_rw [apply_ite (sliceRep n l σ), map_zero]
    refine (Fintype.sum_equiv (permSliceEquiv (permFinEquivZMod n σ))
      (fun A ↦ if A.1 ⊆ B.1 then sliceRep n l σ (sliceBasisVec n l A) else 0)
      (fun A ↦ if A.1 ⊆ (permSlice (permFinEquivZMod n σ) B).1 then sliceBasisVec n l A else 0)
      fun A ↦ ?_).symm
    have hsub : (permSliceEquiv (permFinEquivZMod n σ) A).1 ⊆
        (permSlice (permFinEquivZMod n σ) B).1 ↔ A.1 ⊆ B.1 :=
      permSlice_subset_iff (permFinEquivZMod n σ) A B
    by_cases hAB : A.1 ⊆ B.1
    · rw [ite_eq_left hAB, ite_eq_left (hsub.mpr hAB), sliceBasisVec_def,
        sliceRep_apply_single]; rfl
    · rw [ite_eq_right hAB, ite_eq_right (fun h ↦ hAB (hsub.mp h))]
  exact congrArg (fun f : _ →ₗ[ℂ] _ ↦ f v) hcomp

theorem upSumMap_comp {n l m l' : ℕ} [NeZero n] (hlm : l ≤ m) :
    upSumMap n m l' ∘ₗ upSumMap n l m =
      ((l' - l).choose (m - l) : ℂ) • upSumMap n l l' := by
  apply (sliceBasis n l).ext
  intro A
  ext C
  simp only [LinearMap.comp_apply, sliceBasis_apply, LinearMap.smul_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, upSumMap_coeff]
  have hLHS :
      (∑ B : Johnson.Slice (ZMod n) m,
        if B.1 ⊆ C.1 then
          ∑ A₁ : Johnson.Slice (ZMod n) l,
            if A₁.1 ⊆ B.1 then (sliceBasisVec n l A).coeff A₁ else 0
        else 0) =
        ∑ B : Johnson.Slice (ZMod n) m,
          if A.1 ⊆ B.1 ∧ B.1 ⊆ C.1 then (1 : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.sum_eq_single A
      (fun X _ hX ↦ by split_ifs <;> simp [sliceBasisVec_def, hX]) (by simp)]
    by_cases hAC : A.1 ⊆ B.1 <;> by_cases hBC : B.1 ⊆ C.1 <;> simp [hAC, hBC, sliceBasisVec_def]
  have hRHS :
      (∑ A₁ : Johnson.Slice (ZMod n) l,
        if A₁.1 ⊆ C.1 then (sliceBasisVec n l A).coeff A₁ else 0) =
        if A.1 ⊆ C.1 then 1 else 0 := by
    rw [Finset.sum_eq_single A
      (fun X _ hX ↦ by split_ifs <;> simp [sliceBasisVec_def, hX]) (by simp)]
    simp [sliceBasisVec_def]
  rw [hLHS, hRHS, Finset.sum_boole]
  by_cases hAC : A.1 ⊆ C.1
  · have hcard := Johnson.card_slice_filter_subset (U := C.1) (S := A.1) hAC m
    rw [A.2, C.2] at hcard
    simp only [hlm, ↓reduceIte] at hcard
    rw [ite_eq_left hAC, mul_one, hcard]
  · have hempty : (Finset.univ.filter fun B : Johnson.Slice (ZMod n) m ↦
        A.1 ⊆ B.1 ∧ B.1 ⊆ C.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ hB
      exact hAC (hB.1.trans hB.2)
    simp [hAC, hempty]

theorem inclMap_comp {n l m l' : ℕ} [NeZero n] (hlm : l ≤ m) (hml' : m ≤ l') (hl'n : l' ≤ n) :
    inclMap n m l' ∘ₗ inclMap n l m = inclMap n l l' := by
  have h1 : (n - l).choose (l' - l) * (l' - l).choose (m - l) =
      (n - l).choose (m - l) * (n - m).choose (l' - m) := by
    have hm := Nat.choose_mul (n := n - l) (k := l' - l) (s := m - l) (by omega)
    rwa [show n - l - (m - l) = n - m by omega, show l' - l - (m - l) = l' - m by omega] at hm
  have hc1 : ((n - l).choose (l' - l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc2 : ((n - l).choose (m - l) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hc3 : ((n - m).choose (l' - m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h1ℂ : ((n - l).choose (l' - l) : ℂ) * ((l' - l).choose (m - l) : ℂ) =
      ((n - l).choose (m - l) : ℂ) * ((n - m).choose (l' - m) : ℂ) := by exact_mod_cast h1
  apply (sliceBasis n l).ext
  intro A
  simp only [LinearMap.comp_apply, inclMap_def, LinearMap.smul_apply, map_smul,
    ← LinearMap.comp_apply (f := upSumMap n m l'), upSumMap_comp hlm]
  rw [smul_smul, smul_smul, mul_assoc]
  congr 1
  field_simp [hc1, hc2, hc3]
  rw [mul_comm, h1ℂ]

theorem inclMap_self (n l : ℕ) [NeZero n] : inclMap n l l = LinearMap.id := by
  apply (sliceBasis n l).ext
  intro A
  simp only [inclMap_def, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, inv_one, one_smul,
    sliceBasis_apply, upSumMap_apply_single, LinearMap.id_apply]
  rw [Finset.sum_eq_single A]
  · simp
  · intro C _ hCA
    split_ifs with hsub
    · exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.2, C.2]))) hCA.symm
    · rfl
  · simp

theorem upSumMap_adjoint_downSumMap (n l l' : ℕ) [NeZero n]
    (f : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l))
    (g : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l')) :
    ∑ B : Johnson.Slice (ZMod n) l', star ((upSumMap n l l' f).coeff B) * g.coeff B =
      ∑ A : Johnson.Slice (ZMod n) l, star (f.coeff A) * (downSumMap n l' l g).coeff A := by
  classical
  simp only [upSumMap_coeff, downSumMap_coeff, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  split_ifs <;> simp

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  simpa [mul_comm] using Complex.mul_conj z

private lemma sum_star_mul_sum_eq {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [∀ x y, Decidable (R x y)] (f : α → ℂ) :
    ∑ y : β, star (∑ x : α, if R x y then f x else 0) * (∑ x : α, if R x y then f x else 0) =
      ∑ x₁ : α, ∑ x₂ : α, star (f x₁) * f x₂ *
        ((#(Finset.univ.filter fun y : β ↦ R x₁ y ∧ R x₂ y) : ℕ) : ℂ) := by
  calc
    ∑ y : β, star (∑ x : α, if R x y then f x else 0) * (∑ x : α, if R x y then f x else 0)
      = ∑ y : β, ∑ x₁ : α, ∑ x₂ : α,
          star (if R x₁ y then f x₁ else 0) * (if R x₂ y then f x₂ else 0) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ x₁ : α, ∑ x₂ : α, ∑ y : β,
          if R x₁ y ∧ R x₂ y then star (f x₁) * f x₂ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h1 : R x₁ y <;> by_cases h2 : R x₂ y <;> simp [h1, h2]
    _ = _ := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma union_card_ne_of_ne {α : Type*} [DecidableEq α] {l : ℕ}
    {A₁ A₂ : Johnson.Slice α l} (h : A₁ ≠ A₂) : #(A₁.1 ∪ A₂.1) ≠ l := by
  intro hcard
  have h1 : A₁.1 = A₁.1 ∪ A₂.1 :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [A₁.2, hcard])
  have h2 : A₂.1 = A₁.1 ∪ A₂.1 :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [A₂.2, hcard])
  exact h (Subtype.ext (h1.trans h2.symm))

private lemma sum_normSq_upSumMap_succ (n l : ℕ) [NeZero n] (hl : l + 1 ≤ n)
    (f : MonoidAlgebra ℂ (Johnson.Slice (ZMod n) l)) :
    (∑ B : Johnson.Slice (ZMod n) (l + 1),
        Complex.normSq ((upSumMap n l (l + 1) f).coeff B)) -
      (if 1 ≤ l then
        ∑ S : Johnson.Slice (ZMod n) (l - 1),
          Complex.normSq ((downSumMap n l (l - 1) f).coeff S)
      else 0) =
      ((n : ℝ) - 2 * (l : ℝ)) *
        ∑ A : Johnson.Slice (ZMod n) l, Complex.normSq (f.coeff A) := by
  have hup_c :
      ∑ B : Johnson.Slice (ZMod n) (l + 1),
        star ((upSumMap n l (l + 1) f).coeff B) * (upSumMap n l (l + 1) f).coeff B =
      ∑ A₁ : Johnson.Slice (ZMod n) l, ∑ A₂ : Johnson.Slice (ZMod n) l,
        star (f.coeff A₁) * f.coeff A₂ *
          ((#(Finset.univ.filter fun B : Johnson.Slice (ZMod n) (l + 1) ↦
            A₁.1 ⊆ B.1 ∧ A₂.1 ⊆ B.1) : ℕ) : ℂ) := by
    simp only [upSumMap_coeff]
    convert sum_star_mul_sum_eq (fun (A : Johnson.Slice (ZMod n) l)
      (B : Johnson.Slice (ZMod n) (l + 1)) ↦ A.1 ⊆ B.1) f.coeff
  have hup_card : ∀ A₁ A₂ : Johnson.Slice (ZMod n) l,
      #(Finset.univ.filter fun B : Johnson.Slice (ZMod n) (l + 1) ↦
          A₁.1 ⊆ B.1 ∧ A₂.1 ⊆ B.1) =
        if A₁ = A₂ then n - l
        else if #(A₁.1 ∪ A₂.1) = l + 1 then 1 else 0 := by
    intro A₁ A₂
    have hfilt : (Finset.univ.filter fun B : Johnson.Slice (ZMod n) (l + 1) ↦
        A₁.1 ⊆ B.1 ∧ A₂.1 ⊆ B.1) =
        Finset.univ.filter fun B : Johnson.Slice (ZMod n) (l + 1) ↦
          (A₁.1 ∪ A₂.1) ⊆ B.1 ∧ B.1 ⊆ Finset.univ := by
      ext B; simp [Finset.union_subset_iff]
    rw [hfilt, Johnson.card_slice_filter_subset (Finset.subset_univ _), Finset.card_univ,
      ZMod.card]
    by_cases hEq : A₁ = A₂
    · subst hEq; rw [Finset.union_idempotent, A₁.2]; simp [show l ≤ l + 1 by omega]
    · have hne := union_card_ne_of_ne hEq
      have hge : l ≤ #(A₁.1 ∪ A₂.1) := by
        simpa [A₁.2] using Finset.card_le_card (Finset.subset_union_left (s₁ := A₁.1) (s₂ := A₂.1))
      by_cases hUnion : #(A₁.1 ∪ A₂.1) = l + 1
      · simp [hEq, hUnion]
      · have hgt : ¬ (#(A₁.1 ∪ A₂.1) ≤ l + 1) := by omega
        simp [hEq, hUnion, hgt]
  by_cases hl0 : 1 ≤ l
  · rw [ite_eq_left hl0]
    have hdown_c :
        ∑ S : Johnson.Slice (ZMod n) (l - 1),
          star ((downSumMap n l (l - 1) f).coeff S) * (downSumMap n l (l - 1) f).coeff S =
        ∑ A₁ : Johnson.Slice (ZMod n) l, ∑ A₂ : Johnson.Slice (ZMod n) l,
          star (f.coeff A₁) * f.coeff A₂ *
            ((#(Finset.univ.filter fun S : Johnson.Slice (ZMod n) (l - 1) ↦
              S.1 ⊆ A₁.1 ∧ S.1 ⊆ A₂.1) : ℕ) : ℂ) := by
      simp only [downSumMap_coeff]
      convert sum_star_mul_sum_eq (fun (A : Johnson.Slice (ZMod n) l)
        (S : Johnson.Slice (ZMod n) (l - 1)) ↦ S.1 ⊆ A.1) f.coeff
    have hdown_card : ∀ A₁ A₂ : Johnson.Slice (ZMod n) l,
        #(Finset.univ.filter fun S : Johnson.Slice (ZMod n) (l - 1) ↦
            S.1 ⊆ A₁.1 ∧ S.1 ⊆ A₂.1) =
          if A₁ = A₂ then l
          else if #(A₁.1 ∪ A₂.1) = l + 1 then 1 else 0 := by
      intro A₁ A₂
      have hcard_ui := Finset.card_union_add_card_inter A₁.1 A₂.1
      rw [A₁.2, A₂.2] at hcard_ui
      have hbij : #(Finset.univ.filter fun S : Johnson.Slice (ZMod n) (l - 1) ↦
          S.1 ⊆ A₁.1 ∧ S.1 ⊆ A₂.1) = #((A₁.1 ∩ A₂.1).powersetCard (l - 1)) := by
        refine Finset.card_bij (fun S _ ↦ S.1)
          (fun S hS ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_inter (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2, S.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun S hS ↦ by
            rw [Finset.mem_powersetCard] at hS
            exact ⟨⟨S, hS.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.subset_inter_iff.mp hS.1⟩, rfl⟩
      rw [hbij, Finset.card_powersetCard]
      by_cases hEq : A₁ = A₂
      · subst hEq
        rw [ite_eq_left rfl, Finset.inter_self, A₁.2]
        conv_rhs => rw [← Nat.choose_one_right l]
        exact Nat.choose_symm hl0
      · rw [ite_eq_right hEq]
        by_cases hUnion : #(A₁.1 ∪ A₂.1) = l + 1
        · rw [ite_eq_left hUnion, show #(A₁.1 ∩ A₂.1) = l - 1 by omega, Nat.choose_self]
        · rw [ite_eq_right hUnion]
          have hne := union_card_ne_of_ne hEq
          have hge : l ≤ #(A₁.1 ∪ A₂.1) := by
            simpa [A₁.2] using
              Finset.card_le_card (Finset.subset_union_left (s₁ := A₁.1) (s₂ := A₂.1))
          exact Nat.choose_eq_zero_of_lt (by omega)
    have hdiff_c :
        (∑ B : Johnson.Slice (ZMod n) (l + 1),
          star ((upSumMap n l (l + 1) f).coeff B) * (upSumMap n l (l + 1) f).coeff B) -
        (∑ S : Johnson.Slice (ZMod n) (l - 1),
          star ((downSumMap n l (l - 1) f).coeff S) * (downSumMap n l (l - 1) f).coeff S) =
        (((n : ℂ) - 2 * (l : ℂ)) *
          ∑ A : Johnson.Slice (ZMod n) l, star (f.coeff A) * f.coeff A) := by
      rw [hup_c, hdown_c, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single A₁]
      · rw [hup_card A₁ A₁, hdown_card A₁ A₁, ite_eq_left rfl, ite_eq_left rfl,
          Nat.cast_sub (by omega)]
        ring
      · intro A₂ _ hA₂
        rw [hup_card A₁ A₂, hdown_card A₁ A₂, ite_eq_right hA₂.symm, ite_eq_right hA₂.symm]
        split_ifs <;> simp
      · simp
    simp_rw [star_mul_self_eq_normSq] at hdiff_c
    exact_mod_cast hdiff_c
  · have hlz : l = 0 := by omega
    subst hlz
    rw [ite_eq_right hl0, sub_zero]
    have hdiff_c :
        ∑ B : Johnson.Slice (ZMod n) 1,
          star ((upSumMap n 0 1 f).coeff B) * (upSumMap n 0 1 f).coeff B =
        ((n : ℂ) * ∑ A : Johnson.Slice (ZMod n) 0, star (f.coeff A) * f.coeff A) := by
      rw [hup_c]
      let A₀ : Johnson.Slice (ZMod n) 0 := ⟨∅, rfl⟩
      have huniq : ∀ A : Johnson.Slice (ZMod n) 0, A = A₀ := fun A ↦
        Subtype.ext (Finset.card_eq_zero.mp A.2)
      rw [Finset.sum_eq_single A₀ (fun A _ hA ↦ absurd (huniq A) hA) (by simp),
        Finset.sum_eq_single A₀ (fun A _ hA ↦ absurd (huniq A) hA) (by simp),
        Finset.sum_eq_single A₀ (fun A _ hA ↦ absurd (huniq A) hA) (by simp)]
      rw [hup_card A₀ A₀, ite_eq_left rfl, Nat.sub_zero]; ring
    simp_rw [star_mul_self_eq_normSq] at hdiff_c
    have hreal : ∑ B : Johnson.Slice (ZMod n) 1,
        Complex.normSq ((upSumMap n 0 1 f).coeff B) =
        (n : ℝ) * ∑ A : Johnson.Slice (ZMod n) 0, Complex.normSq (f.coeff A) := by
      exact_mod_cast hdiff_c
    simpa using hreal

theorem upSumMap_succ_injective {n l : ℕ} [NeZero n] (hl : 2 * l < n) :
    Function.Injective (upSumMap n l (l + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hnorm := sum_normSq_upSumMap_succ n l (by omega) f
  simp only [hf, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Complex.normSq_zero,
    Finset.sum_const_zero, zero_sub] at hnorm
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * (l : ℝ) := by
    have : (2 * l : ℝ) < n := by exact_mod_cast hl
    linarith
  have hsum_le : ∑ A : Johnson.Slice (ZMod n) l, Complex.normSq (f.coeff A) ≤ 0 := by
    have hle' : ((n : ℝ) - 2 * (l : ℝ)) *
        ∑ A : Johnson.Slice (ZMod n) l, Complex.normSq (f.coeff A) ≤ 0 := by
      rw [← hnorm]
      by_cases hl0 : 1 ≤ l
      · rw [ite_eq_left hl0, neg_nonpos]
        exact Finset.sum_nonneg fun (S : Johnson.Slice (ZMod n) (l - 1)) _ ↦
          Complex.normSq_nonneg _
      · rw [ite_eq_right hl0, neg_zero]
    nlinarith
  have hsum_zero : ∑ A : Johnson.Slice (ZMod n) l, Complex.normSq (f.coeff A) = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  ext A
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum_zero
      A (Finset.mem_univ A))

theorem inclMap_injective {n l l' : ℕ} [NeZero n] (hll' : l ≤ l') (hl' : 2 * l' ≤ n) :
    Function.Injective (inclMap n l l') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hll'
  induction d with
  | zero => simp [inclMap_self, Function.injective_id]
  | succ d ih =>
    have hc : ((n - (l + d) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : Function.Injective (inclMap n (l + d) (l + d + 1)) := by
      intro x y hxy
      apply upSumMap_succ_injective (by omega : 2 * (l + d) < n)
      have hsm := congrArg (((n - (l + d) : ℕ) : ℂ) • ·) hxy
      simpa [inclMap_def, Nat.add_sub_cancel_left, smul_smul, hc] using hsm
    rw [show l + (d + 1) = (l + d) + 1 by omega,
      ← inclMap_comp (by omega : l ≤ l + d) (by omega : l + d ≤ l + d + 1) (by omega)]
    exact hstep.comp (ih (by omega) (by omega))

theorem disjoint_ker_downSumMap_range_inclMap {n l : ℕ} [NeZero n] (hl1 : 1 ≤ l)
    (hl : 2 * l ≤ n) :
    Disjoint (LinearMap.ker (downSumMap n l (l - 1)))
      (LinearMap.range (inclMap n (l - 1) l)) := by
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y, rfl⟩
  rw [LinearMap.mem_ker] at hx
  have hadj := upSumMap_adjoint_downSumMap n (l - 1) l y (inclMap n (l - 1) l y)
  rw [hx] at hadj
  simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero, Finset.sum_const_zero] at hadj
  have hc : ((n - (l - 1)).choose 1 : ℂ) ≠ 0 := by
    simp only [Nat.choose_one_right, ne_eq, Nat.cast_eq_zero]; omega
  have hup : (((n - (l - 1)).choose 1 : ℂ)) • inclMap n (l - 1) l y = upSumMap n (l - 1) l y := by
    rw [inclMap_def, Nat.sub_sub_self hl1, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  rw [← hup] at hadj
  have hadj' : ((n - (l - 1)).choose 1 : ℂ) *
      ∑ B : Johnson.Slice (ZMod n) l,
        star ((inclMap n (l - 1) l y).coeff B) * (inclMap n (l - 1) l y).coeff B = 0 := by
    simpa [Finset.mul_sum, mul_assoc] using hadj
  have hsum := (mul_eq_zero.mp hadj').resolve_left hc
  simp_rw [star_mul_self_eq_normSq] at hsum
  have hsum_real : ∑ B : Johnson.Slice (ZMod n) l,
      Complex.normSq ((inclMap n (l - 1) l y).coeff B) = 0 := by
    exact_mod_cast hsum
  ext B
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum_real
      B (Finset.mem_univ B))

end Papers.arxiv_2501_07269
