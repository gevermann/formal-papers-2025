module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.FamilyTProps

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Almost Abelian Evolution Algebras and Section 5 Example

Formalization of the shared linear-algebra helpers, the 3-dimensional non-Lie-like dually
atomistic example, and the characterization of almost basic abelian evolution algebras from
Section 5 of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for evolution algebras*,
`arXiv:2507.01935v1`.

## Main declarations

- **Linear-algebra and subalgebra helpers**: `finiteDimensional_ofMatrix`, `equiv_ofMatrix_eq`,
  `exists_ker_eq_of_codim_one`, `exists_codim_one_submodule_of_notMem`, `codim_span_basis_filter`,
  `codim_ker_eq_one_of_surjective`, `isMaximalSubalgebra_of_codim_one`, `spanSqZeroSubalg`,
  `kerSubalg`.
- **3-dimensional non-Lie-like example**: `exSec5Matrix`, `exSec5Matrix_def`,
  `exSec5Matrix_apply`, `exSec5_isDuallyAtomistic`, `exSec5_not_isAbelian`,
  `exSec5_not_isAlmostAbelian`, `exSec5_not_isSemisimple`.
- **Almost basic abelian evolution algebras**: `IsAlmostBasicAbelian`, `isAlmostBasicAbelian_def`,
  `isAlmostBasicAbelian_iff`, `IsAlmostBasicAbelian.isAlmostAbelian`,
  `isAlmostBasicAbelian_iff_codim_annihilator_eq_one`, `prop_char_aa` (`prop:char_aa`).

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  - Example L671–735: `exSec5Matrix`, `exSec5_isDuallyAtomistic`, `exSec5_not_isAbelian`,
    `exSec5_not_isAlmostAbelian`, `exSec5_not_isSemisimple`.
  - Definition L756–758: `IsAlmostBasicAbelian`,
    `isAlmostBasicAbelian_iff_codim_annihilator_eq_one`.
  -  (L760–768): `prop_char_aa`.

## Formalization Notes

None in this module (using standard Lean axioms).
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 0. Shared linear-algebra helpers -/

section MatrixHelpers

variable {K : Type*} [Field K]

/-- An evolution algebra `OfMatrix ω` indexed by a finite type is finite-dimensional over `K`. -/
theorem finiteDimensional_ofMatrix {ι : Type*} [Finite ι] (ω : Matrix ι ι K) :
    FiniteDimensional K (OfMatrix ω) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact (ofMatrixEquiv ω).symm.finiteDimensional

/-- Equal structure matrices define isomorphic `OfMatrix` evolution algebras. -/
def equiv_ofMatrix_eq {n : ℕ} {ω₁ ω₂ : Matrix (Fin n) (Fin n) K} (h : ω₁ = ω₂) :
    OfMatrix ω₁ ≃ₙₐ[K] OfMatrix ω₂ := by
  subst h
  exact NonUnitalAlgEquiv.refl K _

end MatrixHelpers

section ModuleHelpers

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- A codimension-one submodule of a finite-dimensional vector space is the kernel of a nonzero
linear functional. -/
theorem exists_ker_eq_of_codim_one [FiniteDimensional K A] {W : Submodule K A}
    (hcodim : Module.finrank K (A ⧸ W) = 1) :
    ∃ φ : A →ₗ[K] K, LinearMap.ker φ = W ∧ φ ≠ 0 := by
  let e : (A ⧸ W) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by rw [hcodim, Module.finrank_self])
  refine ⟨e.toLinearMap.comp W.mkQ, ?_, fun h0 ↦ ?_⟩
  · ext x; simp
  · obtain ⟨q, hq⟩ := e.surjective 1
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    have hx : (e.toLinearMap.comp W.mkQ) x = 1 := hq
    rw [h0] at hx; exact zero_ne_one hx

/-- Any vector outside a submodule `W` can be separated from `W` by a codimension-one submodule
containing `W`. -/
theorem exists_codim_one_submodule_of_notMem {W : Submodule K A} {y : A} (hy : y ∉ W) :
    ∃ V : Submodule K A, W ≤ V ∧ y ∉ V ∧ Module.finrank K (A ⧸ V) = 1 := by
  let q : A ⧸ W := W.mkQ y
  have hq0 : q ≠ 0 := fun h0 ↦ hy ((Submodule.Quotient.mk_eq_zero W).mp h0)
  let L : Submodule K (A ⧸ W) := Submodule.span K ({q} : Set (A ⧸ W))
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let V : Submodule K A := C.comap W.mkQ
  have hker : LinearMap.ker (C.mkQ.comp W.mkQ) = V := by
    ext x; simp [V, Submodule.Quotient.mk_eq_zero]
  let e := (Submodule.quotEquivOfEq V _ hker.symm).trans
    ((LinearMap.quotKerEquivOfSurjective (C.mkQ.comp W.mkQ)
      (C.mkQ_surjective.comp W.mkQ_surjective)).trans
      (Submodule.quotientEquivOfIsCompl C L hC.symm))
  refine ⟨V, fun w hw ↦ ?_, fun hyC ↦ ?_, by rw [e.finrank_eq]; exact finrank_span_singleton hq0⟩
  · change W.mkQ w ∈ C
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw]; exact C.zero_mem
  · have hinf : q ∈ L ⊓ C := ⟨Submodule.subset_span (Set.mem_singleton q), hyC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hinf; exact hq0 hinf

/-- The codimension of the span of a filtered subset of a finite basis equals the number of
excluded basis indices. -/
theorem codim_span_basis_filter {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K A) (P : ι → Prop) [DecidablePred P] :
    Module.finrank K (A ⧸ Submodule.span K (b '' {i : ι | P i})) =
      (Finset.univ.filter fun i ↦ ¬ P i).card := by
  classical
  let S : Finset ι := Finset.univ.filter fun i ↦ ¬ P i
  let ψ : A →ₗ[K] (S → K) :=
    { toFun := fun x j ↦ b.repr x j.1
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by ext j; simp }
  have hker : LinearMap.ker ψ = Submodule.span K (b '' {i : ι | P i}) := by
    ext x
    rw [LinearMap.mem_ker, mem_span_image_iff_support_subset]
    refine ⟨fun hx i hi ↦ ?_, fun hx ↦ ?_⟩
    · by_contra hPi
      exact (mem_support_iff.mp hi) (congrFun hx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        hPi⟩⟩)
    · ext ⟨j, hj⟩
      by_contra hnz
      exact (Finset.mem_filter.mp hj).2 (hx (mem_support_iff.mpr hnz))
  have hsurj : Function.Surjective ψ := fun f ↦ ⟨∑ j : S, f j • b j.1, by
    ext ⟨r, hr⟩
    change b.repr (∑ j : S, f j • b j.1) r = f ⟨r, hr⟩
    rw [← b.coord_apply, map_sum, Finset.sum_eq_single ⟨r, hr⟩]
    · simp [Module.Basis.coord_apply]
    · intro j _ hjr
      have hne : j.1 ≠ r := fun h ↦ hjr (Subtype.ext h)
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hsurj)
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- The kernel of a surjective linear functional into `K` has codimension one. -/
theorem codim_ker_eq_one_of_surjective (φ : A →ₗ[K] K) (hsurj : Function.Surjective φ) :
    Module.finrank K (A ⧸ LinearMap.ker φ) = 1 := by
  rw [(LinearMap.quotKerEquivOfSurjective φ hsurj).finrank_eq, Module.finrank_self]

end ModuleHelpers

section AlgebraHelpers

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- Every codimension-one subalgebra of a finite-dimensional algebra is maximal. -/
theorem isMaximalSubalgebra_of_codim_one [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] {M : NonUnitalSubalgebra K A}
    (hcodim : Module.finrank K (A ⧸ M.toSubmodule) = 1) : IsMaximalSubalgebra M := by
  rw [isMaximalSubalgebra_iff]
  have hsum := Submodule.finrank_quotient_add_finrank M.toSubmodule
  rw [hcodim] at hsum
  refine ⟨fun htop ↦ ?_, fun S hMS ↦ ?_⟩
  · have hMtop : M.toSubmodule = ⊤ := congrArg NonUnitalSubalgebra.toSubmodule htop
    rw [hMtop, finrank_top] at hsum; omega
  · have hlt : M.toSubmodule < S.toSubmodule :=
      lt_of_le_of_ne hMS.le fun h ↦ hMS.ne (NonUnitalSubalgebra.toSubmodule_injective h)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_le S.toSubmodule
    exact NonUnitalSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq (by omega))

/-- The subalgebra spanned by a single square-zero element `v`. -/
def spanSqZeroSubalg [IsScalarTower K A A] [SMulCommClass K A A]
    (v : A) (hvv : v * v = 0) : NonUnitalSubalgebra K A :=
  { Submodule.span K ({v} : Set A) with
    mul_mem' := fun hx hy ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [smul_mul_smul_comm, hvv, smul_zero]; exact Submodule.zero_mem _ }

/-- Underlying submodule of `spanSqZeroSubalg`. -/
@[simp, grind =] theorem toSubmodule_spanSqZeroSubalg [IsScalarTower K A A] [SMulCommClass K A A]
    (v : A) (hvv : v * v = 0) :
    (spanSqZeroSubalg (K := K) v hvv).toSubmodule = Submodule.span K ({v} : Set A) := by
  rfl

/-- Membership characterization of `spanSqZeroSubalg`. -/
@[simp, grind =] theorem mem_spanSqZeroSubalg_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (v : A) (hvv : v * v = 0) (x : A) :
    x ∈ spanSqZeroSubalg (K := K) v hvv ↔ x ∈ Submodule.span K ({v} : Set A) := by
  rfl

/-- The kernel of a linear functional closed under multiplication, viewed as a subalgebra. -/
def kerSubalg (φ : A →ₗ[K] K)
    (hmul : ∀ x y, φ x = 0 → φ y = 0 → φ (x * y) = 0) : NonUnitalSubalgebra K A :=
  { LinearMap.ker φ with mul_mem' := fun hx hy ↦ hmul _ _ hx hy }

/-- Underlying submodule of `kerSubalg`. -/
@[simp, grind =] theorem toSubmodule_kerSubalg
    (φ : A →ₗ[K] K) (hmul : ∀ x y, φ x = 0 → φ y = 0 → φ (x * y) = 0) :
    (kerSubalg φ hmul).toSubmodule = LinearMap.ker φ := by
  rfl

/-- Membership characterization of `kerSubalg`. -/
@[simp, grind =] theorem mem_kerSubalg_iff
    (φ : A →ₗ[K] K) (hmul : ∀ x y, φ x = 0 → φ y = 0 → φ (x * y) = 0) (x : A) :
    x ∈ kerSubalg φ hmul ↔ φ x = 0 := by
  rfl

end AlgebraHelpers

/-! ### 1. Three-dimensional dually atomistic example (`L671–735`) -/

section ExSec5

/-- Structure matrix of the 3-dimensional dually atomistic example:
`e₀² = e₀`, `e₁² = e₁`, `e₂² = (1/4) e₀ + (1/4) e₁ + e₂`. -/
def exSec5Matrix (K : Type*) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(4 : K)⁻¹, (4 : K)⁻¹, 1]]

/-- Unfolding characterization of `exSec5Matrix`. -/
theorem exSec5Matrix_def (K : Type*) [Field K] :
    exSec5Matrix K = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![(4 : K)⁻¹, (4 : K)⁻¹, 1]] := by
  rfl

/-- Entrywise evaluation of `exSec5Matrix`. -/
@[simp, grind =] theorem exSec5Matrix_apply (K : Type*) [Field K] (i j : Fin 3) :
    exSec5Matrix K i j = ![![1, 0, 0], ![0, 1, 0], ![(4 : K)⁻¹, (4 : K)⁻¹, 1]] i j := by
  rfl

variable {K : Type*} [Field K]

private lemma exSec5_mul_zero (x y : OfMatrix (exSec5Matrix K)) :
    (x * y) 0 = x 0 * y 0 + (4 : K)⁻¹ * (x 2 * y 2) := by
  rw [ofMatrix_mul_apply]; simp [Fin.sum_univ_three]

private lemma exSec5_mul_one (x y : OfMatrix (exSec5Matrix K)) :
    (x * y) 1 = x 1 * y 1 + (4 : K)⁻¹ * (x 2 * y 2) := by
  rw [ofMatrix_mul_apply]; simp [Fin.sum_univ_three]

private lemma exSec5_mul_two (x y : OfMatrix (exSec5Matrix K)) :
    (x * y) 2 = x 2 * y 2 := by
  rw [ofMatrix_mul_apply]; simp [Fin.sum_univ_three]

/-- When `2 ≠ 0` in `K`, the 3-dimensional evolution algebra `OfMatrix (exSec5Matrix K)` is
dually atomistic. -/
theorem exSec5_isDuallyAtomistic (h2 : (2 : K) ≠ 0) :
    IsDuallyAtomistic K (OfMatrix (exSec5Matrix K)) := by
  let A := OfMatrix (exSec5Matrix K)
  let : FiniteDimensional K A := finiteDimensional_ofMatrix (exSec5Matrix K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h4inv : (4 : K)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  let φ₁ : A →ₗ[K] K :=
    { toFun := fun x ↦ x 2
      map_add' := fun x y ↦ ofMatrix_add_apply _ x y 2
      map_smul' := fun r x ↦ by dsimp only [A]; rw [ofMatrix_smul_apply]; rfl }
  let φ₂ : A →ₗ[K] K :=
    { toFun := fun x ↦ 2 * x 1 - x 2
      map_add' := fun x y ↦ by dsimp only [A]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [A, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let φ₃ : A →ₗ[K] K :=
    { toFun := fun x ↦ 2 * x 0 - x 2
      map_add' := fun x y ↦ by dsimp only [A]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [A, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let φ₄ : A →ₗ[K] K :=
    { toFun := fun x ↦ x 0 - x 1
      map_add' := fun x y ↦ by dsimp only [A]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [A, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  let M₁ := kerSubalg φ₁ fun x y hx _ ↦ by
    have hx' : x 2 = 0 := hx
    change (x * y) 2 = 0; rw [exSec5_mul_two, hx', zero_mul]
  let M₂ := kerSubalg φ₂ fun x y hx hy ↦ by
    have hx' : x 2 = 2 * x 1 := (sub_eq_zero.mp hx).symm
    have hy' : y 2 = 2 * y 1 := (sub_eq_zero.mp hy).symm
    change 2 * (x * y) 1 - (x * y) 2 = 0
    rw [exSec5_mul_one, exSec5_mul_two, hx', hy']
    calc 2 * (x 1 * y 1 + (4 : K)⁻¹ * (2 * x 1 * (2 * y 1))) - 2 * x 1 * (2 * y 1)
        = (2 * ((4 : K)⁻¹ * 4) - 2) * (x 1 * y 1) := by ring
      _ = 0 := by rw [h4inv]; ring
  let M₃ := kerSubalg φ₃ fun x y hx hy ↦ by
    have hx' : x 2 = 2 * x 0 := (sub_eq_zero.mp hx).symm
    have hy' : y 2 = 2 * y 0 := (sub_eq_zero.mp hy).symm
    change 2 * (x * y) 0 - (x * y) 2 = 0
    rw [exSec5_mul_zero, exSec5_mul_two, hx', hy']
    calc 2 * (x 0 * y 0 + (4 : K)⁻¹ * (2 * x 0 * (2 * y 0))) - 2 * x 0 * (2 * y 0)
        = (2 * ((4 : K)⁻¹ * 4) - 2) * (x 0 * y 0) := by ring
      _ = 0 := by rw [h4inv]; ring
  let M₄ := kerSubalg φ₄ fun x y hx hy ↦ by
    have hx' : x 0 = x 1 := sub_eq_zero.mp hx
    have hy' : y 0 = y 1 := sub_eq_zero.mp hy
    change (x * y) 0 - (x * y) 1 = 0
    rw [exSec5_mul_zero, exSec5_mul_one, hx', hy', sub_self]
  have hM₁ : IsMaximalSubalgebra M₁ := isMaximalSubalgebra_of_codim_one
    (codim_ker_eq_one_of_surjective φ₁ fun c ↦ ⟨c • stdBasis (exSec5Matrix K) 2, by
      rw [map_smul, smul_eq_mul]
      change c * stdBasis (exSec5Matrix K) 2 2 = c
      simp [stdBasis_apply]⟩)
  have hM₂ : IsMaximalSubalgebra M₂ := isMaximalSubalgebra_of_codim_one
    (codim_ker_eq_one_of_surjective φ₂ fun c ↦ ⟨(-c) • stdBasis (exSec5Matrix K) 2, by
      rw [map_smul, smul_eq_mul]
      change (-c) * (2 * stdBasis (exSec5Matrix K) 2 1 - stdBasis (exSec5Matrix K) 2 2) = c
      simp [stdBasis_apply]⟩)
  have hM₃ : IsMaximalSubalgebra M₃ := isMaximalSubalgebra_of_codim_one
    (codim_ker_eq_one_of_surjective φ₃ fun c ↦ ⟨(-c) • stdBasis (exSec5Matrix K) 2, by
      rw [map_smul, smul_eq_mul]
      change (-c) * (2 * stdBasis (exSec5Matrix K) 2 0 - stdBasis (exSec5Matrix K) 2 2) = c
      simp [stdBasis_apply]⟩)
  have hM₄ : IsMaximalSubalgebra M₄ := isMaximalSubalgebra_of_codim_one
    (codim_ker_eq_one_of_surjective φ₄ fun c ↦ ⟨c • stdBasis (exSec5Matrix K) 0, by
      rw [map_smul, smul_eq_mul]
      change c * (stdBasis (exSec5Matrix K) 0 0 - stdBasis (exSec5Matrix K) 0 1) = c
      simp [stdBasis_apply]⟩)
  have hdimA : Module.finrank K A = 3 := by rw [finrank_ofMatrix, Fintype.card_fin]
  rw [isDuallyAtomistic_def]
  intro U hU
  have hU_lt : Module.finrank K U.toSubmodule < Module.finrank K A :=
    Submodule.finrank_lt fun htop ↦ hU (NonUnitalSubalgebra.toSubmodule_injective htop)
  have hcases : Module.finrank K U.toSubmodule = 0 ∨
      Module.finrank K U.toSubmodule = 1 ∨ Module.finrank K U.toSubmodule = 2 := by omega
  rcases hcases with h0 | h1 | h2dim
  · refine ⟨{M₁, M₂, M₃}, by rintro M (rfl | rfl | rfl) <;> assumption, ?_⟩
    have hUbot : U = ⊥ :=
      NonUnitalSubalgebra.toSubmodule_injective
        (by rw [NonUnitalAlgebra.toSubmodule_bot]; exact Submodule.finrank_eq_zero.mp h0)
    rw [hUbot]
    refine le_antisymm bot_le fun x hx ↦ ?_
    have hx1 : x 2 = 0 := (sInf_le (Set.mem_insert M₁ _)) hx
    have hx2 : 2 * x 1 - x 2 = 0 := (sInf_le (Set.mem_insert_of_mem _ (Set.mem_insert M₂ _))) hx
    have hx3 : 2 * x 0 - x 2 = 0 :=
      (sInf_le (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton M₃)))) hx
    rw [hx1, sub_zero] at hx2 hx3
    have h0x : x 0 = 0 := (mul_eq_zero.mp hx3).resolve_left h2
    have h1x : x 1 = 0 := (mul_eq_zero.mp hx2).resolve_left h2
    rw [NonUnitalAlgebra.mem_bot]
    funext i; rw [ofMatrix_zero_apply]; fin_cases i <;> assumption
  · obtain ⟨v, hvU, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (p := U.toSubmodule) fun hbot ↦ by
        rw [hbot, finrank_bot] at h1; omega
    have hspU : Submodule.span K ({v} : Set A) = U.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
        (by rw [h1, finrank_span_singleton hv0])
    have hpair : ∀ (M N : NonUnitalSubalgebra K A), IsMaximalSubalgebra M →
        IsMaximalSubalgebra N → v ∈ M → v ∈ N → (∀ x, x ∈ M → x ∈ N → ∃ r : K, x = r • v) →
        ∃ S : Set (NonUnitalSubalgebra K A), (∀ P ∈ S, IsMaximalSubalgebra P) ∧ U = sInf S := by
      intro M N hM hN hvM hvN hsub
      refine ⟨{M, N}, by rintro P (rfl | rfl) <;> assumption, le_antisymm ?_ ?_⟩
      · refine le_sInf ?_
        rintro P (rfl | rfl) x hx
        · change x ∈ P.toSubmodule
          have hx' : x ∈ U.toSubmodule := hx
          rw [← hspU] at hx'
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx'
          exact P.smul_mem r hvM
        · change x ∈ P.toSubmodule
          have hx' : x ∈ U.toSubmodule := hx
          rw [← hspU] at hx'
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx'
          exact P.smul_mem r hvN
      · intro x hx
        obtain ⟨r, rfl⟩ := hsub x (sInf_le (Set.mem_insert M _) hx)
          (sInf_le (Set.mem_insert_of_mem _ (Set.mem_singleton N)) hx)
        exact U.smul_mem r hvU
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by rw [hspU]; exact U.mul_mem hvU hvU)
    have hc0 : c * v 0 = v 0 * v 0 + (4 : K)⁻¹ * (v 2 * v 2) := by
      have := congrFun hc 0
      change (c • v) 0 = (v * v) 0 at this
      rw [ofMatrix_smul_apply, exSec5_mul_zero] at this; exact this
    have hc1 : c * v 1 = v 1 * v 1 + (4 : K)⁻¹ * (v 2 * v 2) := by
      have := congrFun hc 1
      change (c • v) 1 = (v * v) 1 at this
      rw [ofMatrix_smul_apply, exSec5_mul_one] at this; exact this
    have hc2 : c * v 2 = v 2 * v 2 := by
      have := congrFun hc 2
      change (c • v) 2 = (v * v) 2 at this
      rw [ofMatrix_smul_apply, exSec5_mul_two] at this; exact this
    by_cases hv2 : v 2 = 0
    · by_cases hv0' : v 0 = 0
      · have hv1' : v 1 ≠ 0 := fun h1' ↦ hv0 (funext fun i ↦ by
          rw [ofMatrix_zero_apply]; fin_cases i <;> assumption)
        refine hpair M₁ M₃ hM₁ hM₃ hv2 (by change 2 * v 0 - v 2 = 0; rw [hv0', hv2]; ring)
          fun x hx1 hx3 ↦ ⟨x 1 / v 1, funext fun i ↦ ?_⟩
        have h2x : x 2 = 0 := hx1
        have h0x : x 0 = 0 := by
          have h : 2 * x 0 - x 2 = 0 := hx3; rw [h2x, sub_zero] at h
          exact (mul_eq_zero.mp h).resolve_left h2
        rw [ofMatrix_smul_apply]
        fin_cases i
        · change x 0 = (x 1 / v 1) * v 0; rw [h0x, hv0', mul_zero]
        · change x 1 = (x 1 / v 1) * v 1; exact (div_mul_cancel₀ _ hv1').symm
        · change x 2 = (x 1 / v 1) * v 2; rw [h2x, hv2, mul_zero]
      · by_cases hv1' : v 1 = 0
        · refine hpair M₁ M₂ hM₁ hM₂ hv2 (by change 2 * v 1 - v 2 = 0; rw [hv1', hv2]; ring)
            fun x hx1 hx2 ↦ ⟨x 0 / v 0, funext fun i ↦ ?_⟩
          have h2x : x 2 = 0 := hx1
          have h1x : x 1 = 0 := by
            have h : 2 * x 1 - x 2 = 0 := hx2; rw [h2x, sub_zero] at h
            exact (mul_eq_zero.mp h).resolve_left h2
          rw [ofMatrix_smul_apply]
          fin_cases i
          · change x 0 = (x 0 / v 0) * v 0; exact (div_mul_cancel₀ _ hv0').symm
          · change x 1 = (x 0 / v 0) * v 1; rw [h1x, hv1', mul_zero]
          · change x 2 = (x 0 / v 0) * v 2; rw [h2x, hv2, mul_zero]
        · have hv01 : v 0 = v 1 := by
            rw [hv2, zero_mul, mul_zero, add_zero] at hc0 hc1
            exact (mul_right_cancel₀ hv0' hc0).symm.trans (mul_right_cancel₀ hv1' hc1)
          refine hpair M₁ M₄ hM₁ hM₄ hv2 (by change v 0 - v 1 = 0; rw [hv01, sub_self])
            fun x hx1 hx4 ↦ ⟨x 0 / v 0, funext fun i ↦ ?_⟩
          have h2x : x 2 = 0 := hx1
          have hx01 : x 0 = x 1 := sub_eq_zero.mp hx4
          rw [ofMatrix_smul_apply]
          fin_cases i
          · change x 0 = (x 0 / v 0) * v 0; exact (div_mul_cancel₀ _ hv0').symm
          · change x 1 = (x 0 / v 0) * v 1; rw [← hx01, ← hv01, div_mul_cancel₀ _ hv0']
          · change x 2 = (x 0 / v 0) * v 2; rw [h2x, hv2, mul_zero]
    · have hcv2 : c = v 2 := mul_right_cancel₀ hv2 hc2
      have h2v0 : 2 * v 0 - v 2 = 0 := mul_self_eq_zero.mp <| by
        have h := congrArg (fun t ↦ 4 * t) hc0; rw [hcv2] at h
        calc (2 * v 0 - v 2) * (2 * v 0 - v 2)
            = 4 * (v 0 * v 0 + (4 : K)⁻¹ * (v 2 * v 2)) - 4 * (v 2 * v 0) +
                (1 - (4 : K)⁻¹ * 4) * (v 2 * v 2) := by ring
          _ = 0 := by rw [← h, h4inv]; ring
      have h2v1 : 2 * v 1 - v 2 = 0 := mul_self_eq_zero.mp <| by
        have h := congrArg (fun t ↦ 4 * t) hc1; rw [hcv2] at h
        calc (2 * v 1 - v 2) * (2 * v 1 - v 2)
            = 4 * (v 1 * v 1 + (4 : K)⁻¹ * (v 2 * v 2)) - 4 * (v 2 * v 1) +
                (1 - (4 : K)⁻¹ * 4) * (v 2 * v 2) := by ring
          _ = 0 := by rw [← h, h4inv]; ring
      refine hpair M₂ M₃ hM₂ hM₃ h2v1 h2v0 fun x hx2 hx3 ↦ ⟨x 2 / v 2, funext fun i ↦ ?_⟩
      rw [ofMatrix_smul_apply]
      fin_cases i
      · change x 0 = (x 2 / v 2) * v 0; apply mul_left_cancel₀ h2
        calc 2 * x 0 = x 2 := sub_eq_zero.mp hx3
          _ = (x 2 / v 2) * v 2 := (div_mul_cancel₀ _ hv2).symm
          _ = (x 2 / v 2) * (2 * v 0) := by rw [← sub_eq_zero.mp h2v0]
          _ = 2 * ((x 2 / v 2) * v 0) := by ring
      · change x 1 = (x 2 / v 2) * v 1; apply mul_left_cancel₀ h2
        calc 2 * x 1 = x 2 := sub_eq_zero.mp hx2
          _ = (x 2 / v 2) * v 2 := (div_mul_cancel₀ _ hv2).symm
          _ = (x 2 / v 2) * (2 * v 1) := by rw [← sub_eq_zero.mp h2v1]
          _ = 2 * ((x 2 / v 2) * v 1) := by ring
      · change x 2 = (x 2 / v 2) * v 2; exact (div_mul_cancel₀ _ hv2).symm
  · have hcodim : Module.finrank K (A ⧸ U.toSubmodule) = 1 := by
      have hsum := Submodule.finrank_quotient_add_finrank U.toSubmodule
      change Module.finrank K (A ⧸ U.toSubmodule) + Module.finrank K U.toSubmodule =
        Module.finrank K A at hsum
      rw [hdimA, h2dim] at hsum; omega
    exact ⟨{U}, fun M hM ↦ by rw [Set.mem_singleton_iff.mp hM]; exact
      isMaximalSubalgebra_of_codim_one hcodim, by simp⟩

/-- The 3-dimensional example `OfMatrix (exSec5Matrix K)` is not abelian. -/
theorem exSec5_not_isAbelian : ¬ IsAbelian K (OfMatrix (exSec5Matrix K)) := by
  rw [isAbelian_iff_mul_eq_zero]
  intro h
  have h0 := congrFun (h (stdBasis (exSec5Matrix K) 0) (stdBasis (exSec5Matrix K) 0)) 0
  rw [exSec5_mul_zero, ofMatrix_zero_apply] at h0
  simp [stdBasis_apply] at h0

/-- The 3-dimensional example `OfMatrix (exSec5Matrix K)` is not almost abelian (every abelian
ideal is zero). -/
theorem exSec5_not_isAlmostAbelian : ¬ IsAlmostAbelian K (OfMatrix (exSec5Matrix K)) := by
  let : FiniteDimensional K (OfMatrix (exSec5Matrix K)) :=
    finiteDimensional_ofMatrix (exSec5Matrix K)
  rintro ⟨_, I, hIab, hcodim⟩
  have hIbot : I.toSubmodule = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hxx : x * x = 0 := hIab x hx x hx
    have hx2 : x 2 = 0 := mul_self_eq_zero.mp <| by
      have h := congrFun hxx 2; rw [exSec5_mul_two, ofMatrix_zero_apply] at h; exact h
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp <| by
      have h := congrFun hxx 0
      rw [exSec5_mul_zero, ofMatrix_zero_apply, hx2, mul_zero, mul_zero, add_zero] at h; exact h
    have hx1 : x 1 = 0 := mul_self_eq_zero.mp <| by
      have h := congrFun hxx 1
      rw [exSec5_mul_one, ofMatrix_zero_apply, hx2, mul_zero, mul_zero, add_zero] at h; exact h
    change x = 0; funext i; rw [ofMatrix_zero_apply]; fin_cases i <;> assumption
  have hsum := Submodule.finrank_quotient_add_finrank I.toSubmodule
  rw [hcodim, hIbot, finrank_bot, finrank_ofMatrix, Fintype.card_fin] at hsum; omega

/-- When `2 ≠ 0` in `K`, `OfMatrix (exSec5Matrix K)` is not semisimple (it is indecomposable and
not simple). -/
theorem exSec5_not_isSemisimple (h2 : (2 : K) ≠ 0) :
    ¬ IsSemisimple K (OfMatrix (exSec5Matrix K)) := by
  let A := OfMatrix (exSec5Matrix K)
  let e := stdBasis (exSec5Matrix K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hnt : Nontrivial A := ⟨⟨e 0, 0, fun h ↦ by
    have := congrFun h 0; rw [ofMatrix_zero_apply] at this; simp [e, stdBasis_apply] at this⟩⟩
  have hproper_le : ∀ I : Ideal K A, I < ⊤ → ∀ x ∈ I, x 2 = 0 := by
    intro I hIlt x hx; by_contra hx2
    have he2sq : e 2 * e 2 ∈ I := by
      have hmul : x * e 2 = x 2 • (e 2 * e 2) :=
        (isNaturalBasis_stdBasis _).mul_basis_eq_smul_mul_self x 2
      have hmem : x 2 • (e 2 * e 2) ∈ I := hmul ▸ I.mul_mem_right hx (e 2)
      simpa [inv_smul_smul₀ hx2] using I.smul_mem (x 2)⁻¹ hmem
    have he0 : e 0 ∈ I := by
      have hmul : (e 2 * e 2) * e 0 = (4 : K)⁻¹ • e 0 := by
        funext j; fin_cases j
        · change ((e 2 * e 2) * e 0) 0 = ((4 : K)⁻¹ • e 0) 0
          rw [ofMatrix_smul_apply, exSec5_mul_zero, exSec5_mul_zero, exSec5_mul_two]
          simp [e, stdBasis_apply]
        · change ((e 2 * e 2) * e 0) 1 = ((4 : K)⁻¹ • e 0) 1
          rw [ofMatrix_smul_apply, exSec5_mul_one, exSec5_mul_one, exSec5_mul_two]
          simp [e, stdBasis_apply]
        · change ((e 2 * e 2) * e 0) 2 = ((4 : K)⁻¹ • e 0) 2
          rw [ofMatrix_smul_apply, exSec5_mul_two, exSec5_mul_two]
          simp [e, stdBasis_apply]
      have hmem : (4 : K)⁻¹ • e 0 ∈ I := hmul ▸ I.mul_mem_right he2sq (e 0)
      have hsmul := I.smul_mem ((4 : K)⁻¹)⁻¹ hmem
      rwa [inv_smul_smul₀ (inv_ne_zero h4)] at hsmul
    have he1 : e 1 ∈ I := by
      have hmul : (e 2 * e 2) * e 1 = (4 : K)⁻¹ • e 1 := by
        funext j; fin_cases j
        · change ((e 2 * e 2) * e 1) 0 = ((4 : K)⁻¹ • e 1) 0
          rw [ofMatrix_smul_apply, exSec5_mul_zero, exSec5_mul_zero, exSec5_mul_two]
          simp [e, stdBasis_apply]
        · change ((e 2 * e 2) * e 1) 1 = ((4 : K)⁻¹ • e 1) 1
          rw [ofMatrix_smul_apply, exSec5_mul_one, exSec5_mul_one, exSec5_mul_two]
          simp [e, stdBasis_apply]
        · change ((e 2 * e 2) * e 1) 2 = ((4 : K)⁻¹ • e 1) 2
          rw [ofMatrix_smul_apply, exSec5_mul_two, exSec5_mul_two]
          simp [e, stdBasis_apply]
      have hmem : (4 : K)⁻¹ • e 1 ∈ I := hmul ▸ I.mul_mem_right he2sq (e 1)
      have hsmul := I.smul_mem ((4 : K)⁻¹)⁻¹ hmem
      rwa [inv_smul_smul₀ (inv_ne_zero h4)] at hsmul
    have he2 : e 2 ∈ I := by
      have heq : e 2 = e 2 * e 2 - (4 : K)⁻¹ • e 0 - (4 : K)⁻¹ • e 1 := by
        funext j; fin_cases j
        · change e 2 0 = (e 2 * e 2 - (4 : K)⁻¹ • e 0 - (4 : K)⁻¹ • e 1) 0
          rw [ofMatrix_sub_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
            exSec5_mul_zero]
          simp [e, stdBasis_apply]
        · change e 2 1 = (e 2 * e 2 - (4 : K)⁻¹ • e 0 - (4 : K)⁻¹ • e 1) 1
          rw [ofMatrix_sub_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
            exSec5_mul_one]
          simp [e, stdBasis_apply]
        · change e 2 2 = (e 2 * e 2 - (4 : K)⁻¹ • e 0 - (4 : K)⁻¹ • e 1) 2
          rw [ofMatrix_sub_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
            exSec5_mul_two]
          simp [e, stdBasis_apply]
      rw [heq]
      exact I.toSubmodule.sub_mem (I.toSubmodule.sub_mem he2sq (I.smul_mem _ he0))
        (I.smul_mem _ he1)
    exact hIlt.ne (Ideal.toSubmodule_injective (by
      rw [Ideal.toSubmodule_top, eq_top_iff, ← e.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption))
  have hind : IsIndecomposable K A := by
    rw [isIndecomposable_iff]; intro htop
    let φ : A →ₗ[K] K :=
      { toFun := fun x ↦ x 2, map_add' := fun x y ↦ ofMatrix_add_apply _ x y 2,
        map_smul' := fun r x ↦ by dsimp only [A]; rw [ofMatrix_smul_apply]; rfl }
    have hle : (⨆ (I : Ideal K A) (_ : I < ⊤), I).toSubmodule ≤ LinearMap.ker φ := by
      rw [Ideal.toSubmodule_iSup]; refine iSup_le fun I ↦ ?_
      rw [Ideal.toSubmodule_iSup]; exact iSup_le fun hI x hx ↦ hproper_le I hI x hx
    have h0 : φ (e 2) = 0 := hle (by rw [htop, Ideal.toSubmodule_top]; exact Submodule.mem_top)
    simp [φ, e, stdBasis_apply] at h0
  have hns : ¬ IsSimple K A := by
    intro hs
    have hmul_e0 : ∀ a : A, ∀ c : K, a * (c • e 0) = (c * a 0) • e 0 := fun a c ↦ by
      funext j; fin_cases j
      · change (a * (c • e 0)) 0 = ((c * a 0) • e 0) 0
        rw [exSec5_mul_zero, ofMatrix_smul_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
        simp [e, stdBasis_apply]; ring
      · change (a * (c • e 0)) 1 = ((c * a 0) • e 0) 1
        rw [exSec5_mul_one, ofMatrix_smul_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
        simp [e, stdBasis_apply]
      · change (a * (c • e 0)) 2 = ((c * a 0) • e 0) 2
        rw [exSec5_mul_two, ofMatrix_smul_apply, ofMatrix_smul_apply]
        simp [e, stdBasis_apply]
    let J : Ideal K A := Ideal.ofMulMem (Submodule.span K ({e 0} : Set A))
      (fun a _ hx ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        exact Submodule.mem_span_singleton.mpr ⟨c * a 0, (hmul_e0 a c).symm⟩)
      (fun _ hx a ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [(isNaturalBasis_stdBasis _).comm]
        exact Submodule.mem_span_singleton.mpr ⟨c * a 0, (hmul_e0 a c).symm⟩)
    rcases ((isSimple_iff K A).mp hs).2 J.toSubmodule J.2 with hbot | htop
    · have he0J : e 0 ∈ (⊥ : Submodule K A) := hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      have he00 : e 0 = (0 : A) := (Submodule.mem_bot K).mp he0J
      have h0 := congrFun he00 0
      change e 0 0 = (0 : A) 0 at h0
      rw [ofMatrix_zero_apply] at h0; simp [e, stdBasis_apply] at h0
    · have he1J : e 1 ∈ Submodule.span K ({e 0} : Set A) := by
        change e 1 ∈ J.toSubmodule; rw [htop]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he1J
      have h1 := congrFun hc 1; rw [ofMatrix_smul_apply] at h1; simp [e, stdBasis_apply] at h1
  exact IsSemisimple.not_of_isIndecomposable hnt hind hns

end ExSec5

/-! ### 2. Almost basic abelian algebras and Proposition `prop:char_aa` (`L756–768`) -/

section AlmostBasicAbelian

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- An evolution algebra with natural basis `b` is *almost basic abelian* if it is non-abelian and
admits an abelian basic ideal of codimension one (equivalently, its annihilator has codimension
one). -/
def IsAlmostBasicAbelian {ι : Type*} (b : Module.Basis ι K A) : Prop :=
  ¬ IsAbelian K A ∧ ∃ I : Ideal K A,
    IsBasicIdeal b I ∧ (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧
      Module.finrank K (A ⧸ I.toSubmodule) = 1

/-- Unfolding characterization of `IsAlmostBasicAbelian`. -/
theorem isAlmostBasicAbelian_def {ι : Type*} (b : Module.Basis ι K A) :
    IsAlmostBasicAbelian b =
      (¬ IsAbelian K A ∧ ∃ I : Ideal K A,
        IsBasicIdeal b I ∧ (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧
          Module.finrank K (A ⧸ I.toSubmodule) = 1) := by
  rfl

/-- Logical characterization of `IsAlmostBasicAbelian`. -/
@[simp, grind =] theorem isAlmostBasicAbelian_iff {ι : Type*} (b : Module.Basis ι K A) :
    IsAlmostBasicAbelian b ↔
      ¬ IsAbelian K A ∧ ∃ I : Ideal K A,
        IsBasicIdeal b I ∧ (∀ x ∈ I, ∀ y ∈ I, x * y = 0) ∧
          Module.finrank K (A ⧸ I.toSubmodule) = 1 :=
  Iff.rfl

/-- Every almost basic abelian evolution algebra is almost abelian. -/
theorem IsAlmostBasicAbelian.isAlmostAbelian {ι : Type*} {b : Module.Basis ι K A}
    (h : IsAlmostBasicAbelian b) : IsAlmostAbelian K A :=
  ⟨h.1, let ⟨I, _, hIab, hcod⟩ := h.2; ⟨I, hIab, hcod⟩⟩

/-- A finite-dimensional evolution algebra with natural basis `b` is almost basic abelian iff its
annihilator has codimension one. -/
theorem isAlmostBasicAbelian_iff_codim_annihilator_eq_one
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    IsAlmostBasicAbelian b ↔ Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) = 1 := by
  constructor
  · rintro ⟨hnotab, I, hIbas, hIab, hcod⟩
    obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hIbas
    have hIle : I.toSubmodule ≤ (annihilatorIdeal K A).toSubmodule := by
      rw [hS, toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
        Submodule.span_le]
      rintro _ ⟨i, hiS, rfl⟩
      have hbi : b i ∈ I := by
        rw [← Ideal.mem_toSubmodule, hS]; exact Submodule.subset_span ⟨i, hiS, rfl⟩
      exact Submodule.subset_span ⟨i, hIab (b i) hbi (b i) hbi, rfl⟩
    have hann_ne : (annihilatorIdeal K A).toSubmodule ≠ ⊤ := fun htop ↦ hnotab <|
      (isAbelian_iff_mul_eq_zero K A).mpr fun x y ↦ (mem_annihilator_iff.mp (by
        rw [← toSubmodule_annihilatorIdeal, htop]; exact Submodule.mem_top) y).1
    have hsumI := Submodule.finrank_quotient_add_finrank I.toSubmodule
    have hsumA := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K A).toSubmodule
    have hle := Submodule.finrank_mono hIle
    have hlt := Submodule.finrank_lt hann_ne
    omega
  · intro hcod
    have hnotab : ¬ IsAbelian K A := fun hab ↦ by
      have htop : (annihilatorIdeal K A).toSubmodule = ⊤ := by
        rw [eq_top_iff, toSubmodule_annihilatorIdeal]
        intro x _; rw [mem_annihilator_iff]
        exact fun y ↦ ⟨hab.mul_eq_zero x y, hab.mul_eq_zero y x⟩
      have hsum := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K A).toSubmodule
      rw [hcod, htop, finrank_top] at hsum; omega
    exact ⟨hnotab, annihilatorIdeal K A, isBasicIdeal_annihilatorIdeal b hb,
      isAbelian_annihilatorIdeal, hcod⟩

/-- Every finite-dimensional almost abelian evolution algebra is either almost basic abelian,
nilpotent, or lies in the family `𝒯_K` with annihilator of codimension two. -/
theorem prop_char_aa [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (h : IsAlmostAbelian K A) :
    IsAlmostBasicAbelian b ∨ NonAssocAlgebra.IsNilpotent K A ∨
      (IsFamilyT K A ∧ Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) = 2) := by
  classical
  let : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  rcases h with ⟨hnotab, I, hIab, hcod⟩
  obtain ⟨φ, hker, hφne⟩ := exists_ker_eq_of_codim_one hcod
  have hmemI : ∀ x : A, x ∈ I ↔ φ x = 0 := fun x ↦ by
    change x ∈ I.toSubmodule ↔ _; rw [← hker, LinearMap.mem_ker]
  let S : Finset ι := Finset.univ.filter fun i ↦ φ (b i) ≠ 0
  have hφ0 : ∀ i : ι, i ∉ S → φ (b i) = 0 := fun i hi ↦ by
    by_contra hnz; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
  have hS_pos : 1 ≤ S.card := Finset.one_le_card.mpr <| by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hφne (b.ext fun i ↦ hφ0 i (by rw [hne]; exact Finset.notMem_empty i))
  by_cases hS1 : S.card = 1
  · left
    obtain ⟨k, hkS⟩ := Finset.card_eq_one.mp hS1
    have hk_mem : k ∈ S := hkS ▸ Finset.mem_singleton_self k
    have hφk : φ (b k) ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hI_eq : I.toSubmodule = Submodule.span K (b '' {i : ι | i ≠ k}) := by
      ext x; rw [mem_span_image_iff_support_subset]; change x ∈ I ↔ _; rw [hmemI]
      have hφx : φ x = b.repr x k * φ (b k) := by
        conv_lhs => rw [← sum_support_smul_basis b x]
        rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
        by_cases hk : k ∈ support b x
        · rw [Finset.sum_eq_single k]
          · intro i _ hik; rw [hφ0 i (by rw [hkS, Finset.mem_singleton]; exact hik), mul_zero]
          · intro h'; exact absurd hk h'
        · have h0 : b.repr x k = 0 := by by_contra hnz; exact hk (mem_support_iff.mpr hnz)
          rw [h0, zero_mul]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [hφ0 i (by rw [hkS, Finset.mem_singleton]; exact fun heq ↦ hk (heq ▸ hi)), mul_zero]
      rw [hφx, mul_eq_zero, or_iff_left hφk]
      exact ⟨fun h0 i hi heq ↦ (mem_support_iff.mp hi) (heq ▸ h0),
        fun hsub ↦ by by_contra hnz; exact hsub (mem_support_iff.mpr hnz) rfl⟩
    exact ⟨hnotab, I, (isBasicIdeal_iff_eq_span_image b hb I).mpr ⟨{i | i ≠ k}, hI_eq⟩, hIab, hcod⟩
  · by_cases hS3 : 3 ≤ S.card
    · exfalso; apply hnotab; rw [isAbelian_iff_mul_eq_zero]
      have hall0 : ∀ i : ι, b i * b i = 0 := fun i ↦ by
        by_cases hiS : i ∈ S
        · have hcard : 1 < (S.erase i).card := by rw [Finset.card_erase_of_mem hiS]; omega
          obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp hcard
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          have hφj : φ (b j) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
          have hφl : φ (b l) ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
          let u₁ := φ (b j) • b i - φ (b i) • b j
          let u₂ := φ (b l) • b i - φ (b i) • b l
          have hu₁ : u₁ ∈ I :=
            (hmemI _).mpr (by simp only [u₁, map_sub, map_smul, smul_eq_mul]; ring)
          have hu₂ : u₂ ∈ I :=
            (hmemI _).mpr (by simp only [u₂, map_sub, map_smul, smul_eq_mul]; ring)
          have hprod : u₁ * u₂ = (φ (b j) * φ (b l)) • (b i * b i) := by
            simp only [u₁, u₂, sub_mul, mul_sub, smul_mul_smul_comm]
            rw [hb i l hli.symm, hb j i hji, hb j l hjl, smul_zero, smul_zero, smul_zero,
              sub_zero, sub_zero, sub_zero]
          exact (smul_eq_zero.mp (hprod ▸ hIab u₁ hu₁ u₂ hu₂)).resolve_left (mul_ne_zero hφj hφl)
        · exact hIab _ ((hmemI _).mpr (hφ0 i hiS)) _ ((hmemI _).mpr (hφ0 i hiS))
      intro x y; rw [hb.mul_eq_sum_support]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hall0 i, smul_zero]
    · obtain ⟨p, k, hpk, hSpk⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
      have hpS : p ∈ S := hSpk ▸ Finset.mem_insert_self p {k}
      have hkS : k ∈ S := hSpk ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
      have hφp : φ (b p) ≠ 0 := (Finset.mem_filter.mp hpS).2
      have hφk : φ (b k) ≠ 0 := (Finset.mem_filter.mp hkS).2
      have hother : ∀ i : ι, i ≠ p → i ≠ k → b i * b i = 0 := fun i hip hik ↦
        have hbi : b i ∈ I := (hmemI _).mpr (hφ0 i (by rw [hSpk]; simp [hip, hik]))
        hIab _ hbi _ hbi
      let v : A := φ (b k) • b p - φ (b p) • b k
      have hvI : v ∈ I := (hmemI v).mpr (by simp only [v, map_sub, map_smul, smul_eq_mul]; ring)
      let u : A := b p * b p
      let r_k : K := -(φ (b k) * φ (b k)) / (φ (b p) * φ (b p))
      have hbk_eq : b k * b k = r_k • u := by
        have hvv : (φ (b k) * φ (b k)) • u + (φ (b p) * φ (b p)) • (b k * b k) = 0 := by
          have h1 : v * v = (φ (b k) * φ (b k)) • u + (φ (b p) * φ (b p)) • (b k * b k) := by
            simp only [v, u, sub_mul, mul_sub, smul_mul_smul_comm, hb p k hpk, hb k p hpk.symm,
              smul_zero, sub_zero, zero_sub, sub_neg_eq_add]
          exact h1 ▸ hIab v hvI v hvI
        have h1 : (φ (b p) * φ (b p)) • (b k * b k) = (-(φ (b k) * φ (b k))) • u :=
          (eq_neg_of_add_eq_zero_right hvv).trans (neg_smul _ u).symm
        have hpp0 : φ (b p) * φ (b p) ≠ 0 := mul_ne_zero hφp hφp
        have h2 := congrArg (fun z : A ↦ (φ (b p) * φ (b p))⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hpp0, one_smul, smul_smul] at h2
        rw [h2]; congr 1; simp only [r_k, div_eq_inv_mul]
      have hu0 : u ≠ 0 := fun h0 ↦ hnotab <| (isAbelian_iff_mul_eq_zero K A).mpr fun x y ↦ by
        rw [hb.mul_eq_sum_support]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hip : i = p
        · rw [hip]; change _ • u = 0; rw [h0, smul_zero]
        · by_cases hik : i = k
          · rw [hik, hbk_eq, h0, smul_zero, smul_zero]
          · rw [hother i hip hik, smul_zero]
      have hrk0 : r_k ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hφk hφk)) (mul_ne_zero hφp hφp)
      have hbk0 : b k * b k ≠ 0 := by rw [hbk_eq]; exact smul_ne_zero hrk0 hu0
      have huI : u ∈ I := by
        have hmul : v * b p = φ (b k) • u := by
          simp only [v, u, sub_mul, smul_mul_assoc, hb k p hpk.symm, smul_zero, sub_zero]
        have hmem : φ (b k) • u ∈ I := hmul ▸ I.mul_mem_right hvI (b p)
        simpa [inv_smul_smul₀ hφk] using I.smul_mem (φ (b k))⁻¹ hmem
      have hsq_eq : squareSubmodule K A = Submodule.span K ({u} : Set A) := by
        rw [squareSubmodule_eq_span_mul_self (R := K) b hb]
        refine le_antisymm (Submodule.span_le.mpr ?_)
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨p, rfl⟩)))
        rintro _ ⟨i, rfl⟩
        by_cases hip : i = p
        · rw [hip]; exact Submodule.subset_span (Set.mem_singleton u)
        · by_cases hik : i = k
          · rw [hik]; change b k * b k ∈ _; rw [hbk_eq]
            exact Submodule.smul_mem _ r_k (Submodule.subset_span (Set.mem_singleton u))
          · change b i * b i ∈ _; rw [hother i hip hik]; exact Submodule.zero_mem _
      by_cases hu_ann : u ∈ annihilator K A
      · right; left; refine ⟨3, by omega, ?_⟩
        rw [lowerPower_eq_iSup K A (by omega), eq_bot_iff]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
        · rw [show 3 - 1 = 2 by rfl, lowerPower_two, lowerPower_one, hsq_eq, mulSubmodule_le_iff]
          intro y _ x hx; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [mul_smul_comm, (mem_annihilator_iff.mp hu_ann y).2, smul_zero, Submodule.mem_bot]
        · rw [show 3 - 2 = 1 by rfl, lowerPower_two, lowerPower_one, hsq_eq, mulSubmodule_le_iff]
          intro x hx y _; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [smul_mul_assoc, (mem_annihilator_iff.mp hu_ann y).1, smul_zero, Submodule.mem_bot]
      · right; right
        have hsolv : NonAssocAlgebra.IsSolvable K A := ⟨2, by
          rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, hsq_eq,
            eq_bot_iff, mulSubmodule_le_iff]
          intro x hx y hy
          rcases Submodule.mem_span_singleton.mp hx with ⟨c₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨c₂, rfl⟩
          rw [smul_mul_smul_comm, hIab u huI u huI, smul_zero, Submodule.mem_bot]⟩
        have hnotnilp : ¬ NonAssocAlgebra.IsNilpotent K A := by
          rw [mem_annihilator_iff_support_subset K A b hb] at hu_ann; push Not at hu_ann
          obtain ⟨i₀, hi₀_supp, hi₀_sq⟩ := hu_ann
          have hi₀_pk : i₀ = p ∨ i₀ = k := by
            by_contra hnot; push Not at hnot; exact hi₀_sq (hother i₀ hnot.1 hnot.2)
          obtain ⟨c₀, hc₀0, hbi₀⟩ : ∃ c₀ : K, c₀ ≠ 0 ∧ b i₀ * b i₀ = c₀ • u := by
            rcases hi₀_pk with rfl | rfl
            · exact ⟨1, one_ne_zero, by simp [u]⟩
            · exact ⟨r_k, hrk0, hbk_eq⟩
          intro hnilp; obtain ⟨m, hm1, hm⟩ := hnilp.isRightNilpotent
          have hu_rp : ∀ r ≥ 1, u ∈ rightPower K A r := fun r hr ↦ by
            induction r with
            | zero => omega
            | succ r ih =>
              rcases r with _ | r
              · rw [rightPower_one]; exact Submodule.mem_top
              · rw [rightPower_succ K A (by omega)]
                have hmul : u * b i₀ = (b.repr u i₀ * c₀) • u := by
                  rw [hb.mul_basis_eq_smul_mul_self u i₀, hbi₀, smul_smul]
                have hcoeff0 := mul_ne_zero (mem_support_iff.mp hi₀_supp) hc₀0
                have hmem : (b.repr u i₀ * c₀) • u ∈
                    mulSubmodule K (rightPower K A (r + 1)) ⊤ :=
                  hmul ▸ mul_mem_mulSubmodule (ih (by omega)) Submodule.mem_top
                have hsmul := Submodule.smul_mem _ (b.repr u i₀ * c₀)⁻¹ hmem
                rwa [inv_smul_smul₀ hcoeff0] at hsmul
          have hbot := hu_rp m hm1; rw [hm, Submodule.mem_bot] at hbot; exact hu0 hbot
        have hcod2 : Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) = 2 := by
          rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
            codim_span_basis_filter b (fun i ↦ b i * b i = 0)]
          have hfilt : Finset.univ.filter (fun i : ι ↦ ¬ b i * b i = 0) = {p, k} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            refine ⟨fun hne ↦ ?_, ?_⟩
            · by_contra hnot; push Not at hnot; exact hne (hother i hnot.1 hnot.2)
            · rintro (rfl | rfl) <;> assumption
          rw [hfilt, Finset.card_pair hpk]
        have hT : IsFamilyT K A := by
          rw [isFamilyT_def]
          refine ⟨IsEvolutionAlgebra.of_basis b hb, hsolv, hnotnilp, ?_⟩
          rw [hsq_eq]
          exact finrank_span_singleton hu0
        exact ⟨hT, hcod2⟩

end AlmostBasicAbelian

end Papers.arxiv_2507_01935
