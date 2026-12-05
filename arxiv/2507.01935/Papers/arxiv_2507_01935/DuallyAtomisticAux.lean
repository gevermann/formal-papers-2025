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

public import Papers.arxiv_2507_01935.AlmostAbelian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 Auxiliary Results for Dually Atomistic Evolution Algebras

Formalization of the Section 5 classification of almost basic abelian evolution algebras and the
technical maximal-subalgebra lemmas of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory
for evolution algebras*, `arXiv:2507.01935v1`, supporting the main classification in
`DuallyAtomistic.lean`.

## Main declarations

- **Classification of almost basic abelian algebras**: `en1Matrix`, `en1Matrix_def`,
  `en1Matrix_apply`, `en2Matrix`, `en2Matrix_def`, `en2Matrix_apply`, `isDuallyAtomistic_en1`,
  `not_isDuallyAtomistic_en2`, `en1_not_equiv_en2`, `en1_not_equiv_tk2`, `prop_dually`,
  `prop_dually_of_isDuallyAtomistic` (`prop:dually`).
- **Technical maximal-subalgebra lemmas**: `tk2ZeroLam`, `tk2ZeroLam_def`, `tk2ZeroLam_apply`,
  `tk2ZeroMatrix`, `tk2ZeroMatrix_def`, `tk2ZeroMatrix_apply`, `tk2ZeroSpecialMax`,
  `mem_tk2ZeroSpecialMax_iff`, `lem_max_sub` (`lem:max_sub`),
  `not_isDuallyAtomistic_tk2Zero_of_three_le`, `lem_special_case` (`lem:special_case`),
  `not_isDuallyAtomistic_tk2_prod`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  -  (L771–791): `en1Matrix`, `en2Matrix`, `isDuallyAtomistic_en1`,
    `not_isDuallyAtomistic_en2`, `en1_not_equiv_en2`, `en1_not_equiv_tk2`, `prop_dually`,
    `prop_dually_of_isDuallyAtomistic`.
  -  (L795–800): `tk2ZeroLam`, `tk2ZeroMatrix`, `tk2ZeroSpecialMax`,
    `lem_max_sub`, `not_isDuallyAtomistic_tk2Zero_of_three_le`.
  -  (L801–818): `lem_special_case`, `not_isDuallyAtomistic_tk2_prod`.

## Formalization Notes

None in this module (using standard Lean axioms).
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Classification of almost basic abelian algebras (`prop:dually`, `L771–791`) -/

section PropDually

/-- Structure matrix of `ℰ_{n,1}`: `e₀² = e₀`, `eᵢ² = 0` for `i > 0`. -/
def en1Matrix (n : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- Unfolding characterization of `en1Matrix`. -/
theorem en1Matrix_def (n : ℕ) (K : Type*) [Zero K] [One K] :
    en1Matrix n K = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `en1Matrix`. -/
@[simp, grind =] theorem en1Matrix_apply (n : ℕ) (K : Type*) [Zero K] [One K] (i j : Fin n) :
    en1Matrix n K i j = if i.val = 0 ∧ j.val = 0 then 1 else 0 := by
  rfl

/-- Structure matrix of `ℰ_{n,2}`: `e₀² = e₁`, `eᵢ² = 0` for `i > 0`. -/
def en2Matrix (n : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0

/-- Unfolding characterization of `en2Matrix`. -/
theorem en2Matrix_def (n : ℕ) (K : Type*) [Zero K] [One K] :
    en2Matrix n K = Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `en2Matrix`. -/
@[simp, grind =] theorem en2Matrix_apply (n : ℕ) (K : Type*) [Zero K] [One K] (i j : Fin n) :
    en2Matrix n K i j = if i.val = 0 ∧ j.val = 1 then 1 else 0 := by
  rfl

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma en1_mul_eq {n : ℕ} (hn : 1 ≤ n) (x y : OfMatrix (en1Matrix n K)) :
    x * y = (x ⟨0, hn⟩ * y ⟨0, hn⟩) • stdBasis (en1Matrix n K) ⟨0, hn⟩ := by
  let z0 : Fin n := ⟨0, hn⟩
  funext j
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, Finset.sum_eq_single z0]
  · by_cases hj : j.val = 0
    · rw [show j = z0 from Fin.ext hj]; simp [z0, stdBasis_apply]
    · have hne : j ≠ ⟨0, hn⟩ := fun h ↦ hj (congrArg Fin.val h)
      simp [z0, hj, stdBasis_apply, hne]
  · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma en2_mul_eq {n : ℕ} (hn : 2 ≤ n) (x y : OfMatrix (en2Matrix n K)) :
    x * y = (x ⟨0, by omega⟩ * y ⟨0, by omega⟩) • stdBasis (en2Matrix n K) ⟨1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  funext j
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, Finset.sum_eq_single z0]
  · by_cases hj : j.val = 1
    · rw [show j = z1 from Fin.ext hj]; simp [z0, z1, stdBasis_apply]
    · have hne : j ≠ ⟨1, by omega⟩ := fun h ↦ hj (congrArg Fin.val h)
      simp [z0, hj, stdBasis_apply, hne]
  · intro i _ hi; have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For `1 ≤ n`, `ℰ_{n,1}` is dually atomistic. -/
theorem isDuallyAtomistic_en1 {n : ℕ} (hn : 1 ≤ n) :
    IsDuallyAtomistic K (OfMatrix (en1Matrix n K)) := by
  let B := OfMatrix (en1Matrix n K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (en1Matrix n K)
  let e₀ : B := stdBasis (en1Matrix n K) ⟨0, hn⟩
  let φ₀ : B →ₗ[K] K :=
    { toFun := fun x ↦ x ⟨0, hn⟩
      map_add' := fun x y ↦ ofMatrix_add_apply _ x y _
      map_smul' := fun r x ↦ by dsimp only [B]; rw [ofMatrix_smul_apply]; rfl }
  have hsub_e0 : ∀ V : Submodule K B, e₀ ∈ V → ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V :=
    fun V he0 x _ y _ ↦ by rw [en1_mul_eq hn]; exact V.smul_mem _ he0
  rw [isDuallyAtomistic_iff]
  intro U _
  refine le_antisymm ?_ (le_sInf fun M hM ↦ hM.2)
  intro y hy; by_contra hyU
  by_cases he0U : e₀ ∈ U
  · obtain ⟨V, hUV, hyV, hcod⟩ := exists_codim_one_submodule_of_notMem (W := U.toSubmodule) hyU
    let M : NonUnitalSubalgebra K B :=
      { V with mul_mem' := fun hx hy' ↦ hsub_e0 V (hUV he0U) _ hx _ hy' }
    exact hyV (sInf_le (show M ∈ {M | IsMaximalSubalgebra M ∧ U ≤ M} from
      ⟨isMaximalSubalgebra_of_codim_one hcod, hUV⟩) hy)
  · have hUker : U.toSubmodule ≤ LinearMap.ker φ₀ := fun x hxU ↦ by
      by_contra hx0
      have hmem : (x ⟨0, hn⟩ * x ⟨0, hn⟩) • e₀ ∈ U := by
        rw [← en1_mul_eq hn]; exact U.mul_mem hxU hxU
      have hx0' : x ⟨0, hn⟩ ≠ 0 := hx0
      have hsmul := U.smul_mem (x ⟨0, hn⟩ * x ⟨0, hn⟩)⁻¹ hmem
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hx0' hx0'), one_smul] at hsmul
      exact he0U hsmul
    by_cases hy0 : φ₀ y = 0
    · let U' : Submodule K B := U.toSubmodule ⊔ Submodule.span K ({e₀} : Set B)
      have hyU' : y ∉ U' := fun hmem ↦ by
        rcases Submodule.mem_sup.mp hmem with ⟨u, huU, z, hz, rfl⟩
        rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
        have hc : c = 0 := by
          have h1 : φ₀ (u + c • e₀) = 0 := hy0
          rw [map_add, map_smul, hUker huU, zero_add] at h1
          simpa [φ₀, e₀, stdBasis_apply] using h1
        rw [hc, zero_smul, add_zero] at hyU; exact hyU huU
      obtain ⟨V, hUV, hyV, hcod⟩ := exists_codim_one_submodule_of_notMem (W := U') hyU'
      have he0V : e₀ ∈ V :=
        hUV (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      let M : NonUnitalSubalgebra K B :=
        { V with mul_mem' := fun hx hy' ↦ hsub_e0 V he0V _ hx _ hy' }
      exact hyV (sInf_le (show M ∈ {M | IsMaximalSubalgebra M ∧ U ≤ M} from
        ⟨isMaximalSubalgebra_of_codim_one hcod, fun x hx ↦ hUV (Submodule.mem_sup_left hx)⟩) hy)
    · let M : NonUnitalSubalgebra K B :=
        kerSubalg φ₀ fun x _ hx _ ↦ by
          have hx0 : x ⟨0, hn⟩ = 0 := hx
          change (x * _) ⟨0, hn⟩ = 0
          rw [en1_mul_eq hn, hx0, zero_mul, zero_smul, ofMatrix_zero_apply]
      have hMmax : IsMaximalSubalgebra M := isMaximalSubalgebra_of_codim_one (by
        rw [toSubmodule_kerSubalg]
        exact codim_ker_eq_one_of_surjective φ₀ fun c ↦ ⟨c • e₀, by
          change (c • e₀) ⟨0, hn⟩ = c
          rw [ofMatrix_smul_apply]; simp [e₀, stdBasis_apply]⟩)
      have hUM : U ≤ M := fun x hx ↦ (mem_kerSubalg_iff ..).mpr (hUker hx)
      exact hy0 ((mem_kerSubalg_iff ..).mp
        (sInf_le (show M ∈ {M | IsMaximalSubalgebra M ∧ U ≤ M} from ⟨hMmax, hUM⟩) hy))

/-- For `2 ≤ n`, `ℰ_{n,2}` is nilpotent with nonzero square, hence not dually atomistic. -/
theorem not_isDuallyAtomistic_en2 {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsDuallyAtomistic K (OfMatrix (en2Matrix n K)) := by
  let B := OfMatrix (en2Matrix n K)
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let e₀ : B := stdBasis (en2Matrix n K) z0
  let e₁ : B := stdBasis (en2Matrix n K) z1
  have hnilp : NonAssocAlgebra.IsNilpotent K B := by
    refine ⟨3, by omega, ?_⟩
    rw [lowerPower_eq_iSup K B (by omega), eq_bot_iff]
    refine iSup₂_le fun i hi ↦ ?_
    simp only [Finset.mem_Ico] at hi
    have hmul0 : ∀ x ∈ squareSubmodule K B, ∀ y : B, x * y = 0 ∧ y * x = 0 := fun x hx y ↦ by
      have hx0 : x z0 = 0 := by
        refine Submodule.span_induction (p := fun z _ ↦ z z0 = 0) ?_ (ofMatrix_zero_apply _ z0)
          (fun a b _ _ ha hb ↦ by rw [ofMatrix_add_apply, ha, hb, add_zero])
          (fun r a _ ha ↦ by rw [ofMatrix_smul_apply, ha, mul_zero]) hx
        rintro _ ⟨a, _, c, _, rfl⟩
        rw [en2_mul_eq hn, ofMatrix_smul_apply, stdBasis_apply]
        simp [z0]
      constructor <;> (rw [en2_mul_eq hn]; simp [z0, hx0])
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rw [show 3 - 1 = 2 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
      intro y _ x hx; rw [(hmul0 x hx y).2, Submodule.mem_bot]
    · rw [show 3 - 2 = 1 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
      intro x hx y _; rw [(hmul0 x hx y).1, Submodule.mem_bot]
  have hnt : Nontrivial B := ⟨⟨e₀, 0, fun h ↦ by
    have := congrFun h z0; rw [ofMatrix_zero_apply] at this; simp [e₀, stdBasis_apply] at this⟩⟩
  intro hd
  have hFbot : (frattiniSubalgebra K B).toSubmodule = ⊥ := by
    rw [hd.frattiniSubalgebra_eq_bot hnt, eq_bot_iff]
    let z : NonUnitalSubalgebra K B :=
      { (⊥ : Submodule K B) with
        mul_mem' := fun {a _} ha _ ↦ by
          have ha0 : a = 0 := ha; change a * _ = 0; rw [ha0, zero_mul] }
    exact fun x hx ↦ (bot_le : (⊥ : NonUnitalSubalgebra K B) ≤ z) hx
  rw [frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent hnilp] at hFbot
  have he1_sq : e₁ ∈ squareSubmodule K B := by
    have h : e₀ * e₀ = e₁ := by rw [en2_mul_eq hn]; simp [e₀, e₁, z0, z1, stdBasis_apply]
    exact h ▸ mul_mem_squareSubmodule e₀ e₀
  rw [hFbot, Submodule.mem_bot] at he1_sq
  have h1 := congrFun he1_sq z1; rw [ofMatrix_zero_apply] at h1; simp [e₁, stdBasis_apply] at h1

/-- For `2 ≤ n`, `ℰ_{n,1}` and `ℰ_{n,2}` are non-isomorphic. -/
theorem en1_not_equiv_en2 {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (OfMatrix (en1Matrix n K) ≃ₙₐ[K] OfMatrix (en2Matrix n K)) :=
  ⟨fun e ↦ not_isDuallyAtomistic_en2 hn
    ((isDuallyAtomistic_congr e).mp (isDuallyAtomistic_en1 (by omega)))⟩

/-- For every `n`, `ℰ_{n,1}` and `ℰ_2(1, -1)` are non-isomorphic. -/
theorem en1_not_equiv_tk2 {n : ℕ} :
    IsEmpty (OfMatrix (en1Matrix n K) ≃ₙₐ[K] OfMatrix (tk2Matrix K)) := by
  refine ⟨fun e ↦ ?_⟩
  have hn2 : n = 2 := by
    have h := (toLinearEquiv e).finrank_eq
    rw [finrank_ofMatrix, finrank_ofMatrix, Fintype.card_fin, Fintype.card_fin] at h; exact h
  subst hn2
  let b1 := stdBasis (en1Matrix 2 K)
  have he1_ann : b1 1 ∈ annihilator K (OfMatrix (en1Matrix 2 K)) :=
    (mem_annihilator_iff).mpr fun y ↦
      ⟨by rw [en1_mul_eq (by omega)]; simp [b1, stdBasis_apply],
       by rw [en1_mul_eq (by omega)]; simp [b1, stdBasis_apply]⟩
  have him_ann : e (b1 1) ∈ annihilator K (OfMatrix (tk2Matrix K)) :=
    (mem_annihilator_iff).mpr fun y ↦ by
      obtain ⟨y', hy'⟩ := e.surjective y
      have hy'' : e y' = y := hy'
      rw [← hy'']
      exact ⟨by rw [← map_mul, (mem_annihilator_iff.mp he1_ann y').1, map_zero],
        by rw [← map_mul, (mem_annihilator_iff.mp he1_ann y').2, map_zero]⟩
  have htk_bot : annihilator K (OfMatrix (tk2Matrix K)) = ⊥ := by
    rw [annihilator_eq_span_mul_self_eq_zero K _ (stdBasis (tk2Matrix K))
      (isNaturalBasis_stdBasis _), eq_bot_iff, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩; exfalso
    have h0 := congrFun hi 0
    rw [stdBasis_mul_self, ofMatrix_zero_apply] at h0
    fin_cases i <;> simp [tk2Matrix_apply] at h0
  rw [htk_bot, Submodule.mem_bot] at him_ann
  have h0 := congrFun (e.injective (him_ann.trans e.map_zero.symm)) 1
  rw [ofMatrix_zero_apply] at h0; simp [b1, stdBasis_apply] at h0

/-- Every `n`-dimensional almost basic abelian evolution algebra is isomorphic to `ℰ_{n,1}` or
`ℰ_{n,2}`. -/
theorem prop_dually [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {n : ℕ} (hdim : Module.finrank K A = n) {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (h : IsAlmostBasicAbelian b) :
    (1 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K))) ∨
      (2 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (en2Matrix n K))) := by
  classical
  let : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = n := by have := Module.finrank_eq_card_basis b; omega
  have hcod : (Finset.univ.filter fun i : ι ↦ ¬ b i * b i = 0).card = 1 := by
    have h1 := (isAlmostBasicAbelian_iff_codim_annihilator_eq_one b hb).mp h
    rwa [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
      codim_span_basis_filter b (fun i ↦ b i * b i = 0)] at h1
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcod
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : ι ↦ ¬ b i * b i = 0 :=
    hi₀_eq ▸ Finset.mem_singleton_self i₀
  have hi₀_sq : b i₀ * b i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hother : ∀ i : ι, i ≠ i₀ → b i * b i = 0 := fun i hi ↦ by
    by_contra hnz
    have hmem : i ∈ ({i₀} : Finset ι) :=
      hi₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
    exact hi (Finset.mem_singleton.mp hmem)
  have hmul_all : ∀ y z : A, y * z = (b.repr y i₀ * b.repr z i₀) • (b i₀ * b i₀) := fun y z ↦ by
    rw [hb.mul_eq_sum_support]
    by_cases hmem : i₀ ∈ support b y
    · rw [Finset.sum_eq_single i₀]
      · intro i _ hi; rw [hother i hi, smul_zero]
      · intro h'; exact absurd hmem h'
    · have h0 : b.repr y i₀ = 0 := by by_contra hnz; exact hmem (mem_support_iff.mpr hnz)
      rw [h0, zero_mul, zero_smul]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hother i (fun heq ↦ hmem (heq ▸ hi)), smul_zero]
  have hn1 : 1 ≤ n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨i₀⟩
  let z0 : Fin n := ⟨0, hn1⟩
  have : Nonempty (Fin n) := ⟨z0⟩
  let α : K := b.repr (b i₀ * b i₀) i₀
  by_cases hα : α ≠ 0
  · left; refine ⟨hn1, ?_⟩
    let σ₀ : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    let σ : Fin n ≃ ι := (Equiv.swap z0 (σ₀.symm i₀)).trans σ₀
    have hσ0 : σ z0 = i₀ := by simp [σ]
    let x : A := (α⁻¹ * α⁻¹) • (b i₀ * b i₀)
    have hx_coord : b.repr x i₀ = α⁻¹ := by
      simp only [x, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, α]
      rw [mul_assoc, inv_mul_cancel₀ hα, mul_one]
    have hxx : x * x = x := by rw [hmul_all x x, hx_coord]
    let f : Fin n → A := fun j ↦ if j.val = 0 then x else b (σ j)
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hc0 : c z0 = 0 := by
        have h0 := congrArg (fun z : A ↦ b.coord i₀ z) hc
        rw [map_zero, map_sum, Finset.sum_eq_single z0] at h0
        · simp only [f, z0, ↓reduceIte, map_smul, smul_eq_mul, Module.Basis.coord_apply,
            hx_coord] at h0
          exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hα)
        · intro r _ hr
          have hr0 : r.val ≠ 0 := fun h' ↦ hr (Fin.ext h')
          have hσr : σ r ≠ i₀ := fun h' ↦ hr (σ.injective (h'.trans hσ0.symm))
          simp [f, hr0, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne' hσr]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      by_cases hj0 : j.val = 0
      · exact (Fin.ext hj0 : j = z0) ▸ hc0
      · have hjc := congrArg (fun z : A ↦ b.coord (σ j) z) hc
        rw [map_zero, map_sum, Finset.sum_eq_single j] at hjc
        · simpa [f, hj0, Module.Basis.coord_apply] using hjc
        · intro r _ hrj
          by_cases hr0 : r.val = 0
          · rw [show r = z0 from Fin.ext hr0, hc0, zero_smul, map_zero]
          · simp [f, hr0, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne' fun h' ↦ hrj (σ.injective h')]
        · intro h'; exact absurd (Finset.mem_univ _) h'
    let c := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    have hc_apply : ∀ j : Fin n, c j = f j := fun j ↦ by simp [c]
    have hcoord0 : ∀ j : Fin n, j.val ≠ 0 → b.repr (f j) i₀ = 0 := fun j hj0 ↦ by
      have hσj : σ j ≠ i₀ := fun h' ↦ hj0 (congrArg Fin.val (σ.injective (h'.trans hσ0.symm)))
      simp [f, hj0, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hσj]
    have hc_nat : IsNaturalBasis c := fun j₁ j₂ hne ↦ by
      rw [hc_apply j₁, hc_apply j₂, hmul_all]
      by_cases hj1 : j₁.val = 0
      · rw [hcoord0 j₂ (fun h' ↦ hne (Fin.ext (hj1.trans h'.symm))), mul_zero, zero_smul]
      · rw [hcoord0 j₁ hj1, zero_mul, zero_smul]
    have hM : structureMatrix c = en1Matrix n K := by
      ext i j; rw [structureMatrix_apply, en1Matrix_apply]
      by_cases hi : i.val = 0
      · rw [show i = z0 from Fin.ext hi, show c z0 * c z0 = c z0 by simp [hc_apply, f, z0, hxx],
          Module.Basis.repr_self]
        by_cases hj : j.val = 0
        · rw [show j = z0 from Fin.ext hj]; simp [z0]
        · simp [z0, hj, Finsupp.single_eq_of_ne'
            (show (⟨0, hn1⟩ : Fin n) ≠ j from fun h' ↦ hj (congrArg Fin.val h').symm)]
      · rw [show c i * c i = 0 by rw [hc_apply, hmul_all, hcoord0 i hi, zero_mul, zero_smul],
          map_zero, Finsupp.coe_zero, Pi.zero_apply]; simp [hi]
    exact ⟨(equivOfMatrix c hc_nat).trans (equiv_ofMatrix_eq hM)⟩
  · push Not at hα; right
    obtain ⟨i₁, hi₁_supp⟩ := (support_nonempty_iff (b := b) (x := b i₀ * b i₀)).mpr hi₀_sq
    have hβ : b.repr (b i₀ * b i₀) i₁ ≠ 0 := mem_support_iff.mp hi₁_supp
    have hi₀₁ : i₀ ≠ i₁ := fun heq ↦ hβ (heq ▸ hα)
    have hn2 : 2 ≤ n := by
      rw [← hcard]; have := Finset.card_le_card (Finset.subset_univ ({i₀, i₁} : Finset ι))
      rwa [Finset.card_pair hi₀₁] at this
    refine ⟨hn2, ?_⟩
    let z1 : Fin n := ⟨1, hn2⟩
    let σ₀ : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
    let σ₁ : Fin n ≃ ι := (Equiv.swap z0 (σ₀.symm i₀)).trans σ₀
    have hσ₁0 : σ₁ z0 = i₀ := by simp [σ₁]
    have hne_01 : σ₁.symm i₁ ≠ z0 := fun h' ↦ hi₀₁ (hσ₁0.symm.trans (by
      rw [← h', σ₁.apply_symm_apply]))
    let σ : Fin n ≃ ι := (Equiv.swap z1 (σ₁.symm i₁)).trans σ₁
    have hσ0 : σ z0 = i₀ := by
      simp only [σ, Equiv.trans_apply]
      have h01 : z0 ≠ z1 := fun h' ↦ by
        have := congrArg Fin.val h'; dsimp only [z0, z1] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h01 hne_01.symm, hσ₁0]
    have hσ1 : σ z1 = i₁ := by simp [σ]
    let f : Fin n → A := fun j ↦
      if j.val = 0 then b i₀ else if j.val = 1 then b i₀ * b i₀ else b (σ j)
    have hcoord0 : ∀ j : Fin n, j.val ≠ 0 → b.repr (f j) i₀ = 0 := fun j hj0 ↦ by
      by_cases hj1 : j.val = 1
      · simp only [f, hj1, ↓reduceIte]; exact hα
      · have hσj : σ j ≠ i₀ := fun h' ↦ hj0 (congrArg Fin.val (σ.injective (h'.trans hσ0.symm)))
        simp [f, hj0, hj1, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hσj]
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hc0 : c z0 = 0 := by
        have h0 := congrArg (fun z : A ↦ b.coord i₀ z) hc
        rw [map_zero, map_sum, Finset.sum_eq_single z0] at h0
        · simpa [f, z0, Module.Basis.coord_apply] using h0
        · intro r _ hr
          simp [Module.Basis.coord_apply, hcoord0 r (fun h' ↦ hr (Fin.ext h'))]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hc1 : c z1 = 0 := by
        have h1 := congrArg (fun z : A ↦ b.coord i₁ z) hc
        rw [map_zero, map_sum, Finset.sum_eq_single z1] at h1
        · simp only [f, z1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_smul, smul_eq_mul,
            Module.Basis.coord_apply] at h1
          exact (mul_eq_zero.mp h1).resolve_right hβ
        · intro r _ hr
          by_cases hr0 : r.val = 0
          · rw [show r = z0 from Fin.ext hr0, hc0, zero_smul, map_zero]
          · have hr1 : r.val ≠ 1 := fun h' ↦ hr (Fin.ext h')
            have hσr : σ r ≠ i₁ := fun h' ↦ hr (σ.injective (h'.trans hσ1.symm))
            simp [f, hr0, hr1, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne' hσr]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      by_cases hj0 : j.val = 0
      · exact (Fin.ext hj0 : j = z0) ▸ hc0
      · by_cases hj1 : j.val = 1
        · exact (Fin.ext hj1 : j = z1) ▸ hc1
        · have hjc := congrArg (fun z : A ↦ b.coord (σ j) z) hc
          rw [map_zero, map_sum, Finset.sum_eq_single j] at hjc
          · simpa [f, hj0, hj1, Module.Basis.coord_apply] using hjc
          · intro r _ hrj
            by_cases hr0 : r.val = 0
            · rw [show r = z0 from Fin.ext hr0, hc0, zero_smul, map_zero]
            · by_cases hr1 : r.val = 1
              · rw [show r = z1 from Fin.ext hr1, hc1, zero_smul, map_zero]
              · simp [f, hr0, hr1, Module.Basis.coord_apply, Module.Basis.repr_self,
                  Finsupp.single_eq_of_ne' fun h' ↦ hrj (σ.injective h')]
          · intro h'; exact absurd (Finset.mem_univ _) h'
    let c := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hdim])
    have hc_apply : ∀ j : Fin n, c j = f j := fun j ↦ by simp [c]
    have hc_nat : IsNaturalBasis c := fun j₁ j₂ hne ↦ by
      rw [hc_apply j₁, hc_apply j₂, hmul_all]
      by_cases hj1 : j₁.val = 0
      · rw [hcoord0 j₂ (fun h' ↦ hne (Fin.ext (hj1.trans h'.symm))), mul_zero, zero_smul]
      · rw [hcoord0 j₁ hj1, zero_mul, zero_smul]
    have hM : structureMatrix c = en2Matrix n K := by
      ext i j; rw [structureMatrix_apply, en2Matrix_apply]
      by_cases hi : i.val = 0
      · rw [show i = z0 from Fin.ext hi,
          show c z0 * c z0 = c z1 by simp [hc_apply, f, z0, z1], Module.Basis.repr_self]
        by_cases hj : j.val = 1
        · rw [show j = z1 from Fin.ext hj]; simp [z0, z1]
        · simp [z0, hj, Finsupp.single_eq_of_ne'
            (show z1 ≠ j from fun h' ↦ hj (congrArg Fin.val h').symm)]
      · rw [show c i * c i = 0 by rw [hc_apply, hmul_all, hcoord0 i hi, zero_mul, zero_smul],
          map_zero, Finsupp.coe_zero, Pi.zero_apply]; simp [hi]
    exact ⟨(equivOfMatrix c hc_nat).trans (equiv_ofMatrix_eq hM)⟩

/-- Every `n`-dimensional dually atomistic almost basic abelian evolution algebra is isomorphic to
`ℰ_{n,1}`. -/
theorem prop_dually_of_isDuallyAtomistic [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] {n : ℕ} (hdim : Module.finrank K A = n) {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (h : IsAlmostBasicAbelian b)
    (hd : IsDuallyAtomistic K A) :
    1 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (en1Matrix n K)) := by
  rcases prop_dually hdim b hb h with h1 | ⟨hn2, ⟨e⟩⟩
  · exact h1
  · exact absurd ((isDuallyAtomistic_congr e).mp hd) (not_isDuallyAtomistic_en2 hn2)

end PropDually

/-! ### 2. Lemma `lem:max_sub` (`L795–800`) and `tk2ZeroMatrix` -/

section LemMaxSub

/-- Parameter vector `(1, -1, 0, ..., 0)` of length `n` defining `ℰ_2(1, -1, 0, ..., 0)`. -/
def tk2ZeroLam (n : ℕ) (K : Type*) [Ring K] : Fin n → K :=
  fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0

/-- Unfolding characterization of `tk2ZeroLam`. -/
theorem tk2ZeroLam_def (n : ℕ) (K : Type*) [Ring K] :
    tk2ZeroLam n K = fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `tk2ZeroLam`. -/
@[simp, grind =] theorem tk2ZeroLam_apply (n : ℕ) (K : Type*) [Ring K] (i : Fin n) :
    tk2ZeroLam n K i = if i.val = 0 then 1 else if i.val = 1 then -1 else 0 := by
  rfl

/-- Structure matrix of `ℰ_2(1, -1, 0, ..., 0)` (`tkMatrix 2 (tk2ZeroLam n K)`). -/
def tk2ZeroMatrix (n : ℕ) (K : Type*) [Ring K] : Matrix (Fin n) (Fin n) K :=
  tkMatrix 2 (tk2ZeroLam n K)

/-- Unfolding characterization of `tk2ZeroMatrix`. -/
theorem tk2ZeroMatrix_def (n : ℕ) (K : Type*) [Ring K] :
    tk2ZeroMatrix n K = tkMatrix 2 (tk2ZeroLam n K) := by
  rfl

/-- Entrywise evaluation of `tk2ZeroMatrix`. -/
@[simp, grind =] theorem tk2ZeroMatrix_apply (n : ℕ) (K : Type*) [Ring K] (i j : Fin n) :
    tk2ZeroMatrix n K i j = if j.val < 2 then tk2ZeroLam n K i else 0 := by
  simp [tk2ZeroMatrix]

private lemma tk2Zero_mul_eq {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (x y : OfMatrix (tk2ZeroMatrix n K)) :
    x * y = (x ⟨0, by omega⟩ * y ⟨0, by omega⟩ - x ⟨1, by omega⟩ * y ⟨1, by omega⟩) •
      (stdBasis (tk2ZeroMatrix n K) ⟨0, by omega⟩ +
        stdBasis (tk2ZeroMatrix n K) ⟨1, by omega⟩) := by
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega
  funext j
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, ofMatrix_add_apply]
  have hsum : (∑ i : Fin n, tk2ZeroMatrix n K i j * (x i * y i)) =
      ∑ i ∈ ({z0, z1} : Finset (Fin n)), tk2ZeroMatrix n K i j * (x i * y i) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
    have hi1 : i.val ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
    simp [tk2ZeroMatrix_apply, tk2ZeroLam_apply, hi0, hi1]
  rw [hsum, Finset.sum_pair h01]
  by_cases hj0 : j.val = 0
  · rw [show j = z0 from Fin.ext hj0]; simp [z0, z1, h01, stdBasis_apply]; ring
  · by_cases hj1 : j.val = 1
    · rw [show j = z1 from Fin.ext hj1]; simp [z0, z1, h01.symm, stdBasis_apply]; ring
    · have hj2 : ¬ j.val < 2 := by omega
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
      simp [hj2, stdBasis_apply, hne0, hne1]

/-- The unique maximal subalgebra `span {e₀ - e₁, e₂, ..., e_{n-1}}` of `ℰ_2(1, -1, 0, ..., 0)`
missing `e₀ + e₁`, realized as `ker (x ↦ x 0 + x 1)`. -/
def tk2ZeroSpecialMax (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K] :
    NonUnitalSubalgebra K (OfMatrix (tk2ZeroMatrix n K)) where
  carrier := {x | x ⟨0, by omega⟩ + x ⟨1, by omega⟩ = 0}
  add_mem' {x y} hx hy := by
    change (x + y) ⟨0, by omega⟩ + (x + y) ⟨1, by omega⟩ = 0
    have hx' : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ = 0 := hx
    have hy' : y ⟨0, by omega⟩ + y ⟨1, by omega⟩ = 0 := hy
    rw [ofMatrix_add_apply, ofMatrix_add_apply]
    calc x ⟨0, _⟩ + y ⟨0, _⟩ + (x ⟨1, _⟩ + y ⟨1, _⟩)
        = (x ⟨0, _⟩ + x ⟨1, _⟩) + (y ⟨0, _⟩ + y ⟨1, _⟩) := by ring
      _ = 0 := by rw [hx', hy', add_zero]
  zero_mem' := by change (0 : OfMatrix _) _ + (0 : OfMatrix _) _ = 0; simp [ofMatrix_zero_apply]
  smul_mem' r {x} hx := by
    change (r • x) ⟨0, by omega⟩ + (r • x) ⟨1, by omega⟩ = 0
    have hx' : x ⟨0, by omega⟩ + x ⟨1, by omega⟩ = 0 := hx
    rw [ofMatrix_smul_apply, ofMatrix_smul_apply, ← mul_add, hx', mul_zero]
  mul_mem' {x y} hx hy := by
    have hx' : x ⟨1, by omega⟩ = -x ⟨0, by omega⟩ := eq_neg_of_add_eq_zero_right hx
    have hy' : y ⟨1, by omega⟩ = -y ⟨0, by omega⟩ := eq_neg_of_add_eq_zero_right hy
    have hxy : x * y = 0 := by rw [tk2Zero_mul_eq hn, hx', hy']; simp
    change (x * y) ⟨0, by omega⟩ + (x * y) ⟨1, by omega⟩ = 0
    rw [hxy, ofMatrix_zero_apply, ofMatrix_zero_apply, add_zero]

/-- Membership characterization of `tk2ZeroSpecialMax`. -/
@[simp, grind =] theorem mem_tk2ZeroSpecialMax_iff (n : ℕ) (hn : 2 ≤ n) (K : Type*) [Field K]
    (x : OfMatrix (tk2ZeroMatrix n K)) :
    x ∈ tk2ZeroSpecialMax n hn K ↔ x ⟨0, by omega⟩ + x ⟨1, by omega⟩ = 0 :=
  Iff.rfl

variable {K : Type*} [Field K]

/-- For `2 ≠ 0` in `K` and `2 ≤ n`, `tk2ZeroSpecialMax n hn K` is the unique maximal subalgebra
of `ℰ_2(1, -1, 0, ..., 0)` not containing `e₀ + e₁`. -/
theorem lem_max_sub (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsMaximalSubalgebra (tk2ZeroSpecialMax n hn K) ∧
      (stdBasis (tk2ZeroMatrix n K) ⟨0, by omega⟩ +
        stdBasis (tk2ZeroMatrix n K) ⟨1, by omega⟩ ∉ tk2ZeroSpecialMax n hn K) ∧
      ∀ M : NonUnitalSubalgebra K (OfMatrix (tk2ZeroMatrix n K)),
        IsMaximalSubalgebra M →
        (stdBasis (tk2ZeroMatrix n K) ⟨0, by omega⟩ +
          stdBasis (tk2ZeroMatrix n K) ⟨1, by omega⟩ ∉ M) →
        M = tk2ZeroSpecialMax n hn K := by
  let B := OfMatrix (tk2ZeroMatrix n K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2ZeroMatrix n K)
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega
  let e := stdBasis (tk2ZeroMatrix n K)
  let u : B := e z0 + e z1
  let ψ : B →ₗ[K] K :=
    { toFun := fun x ↦ x z0 + x z1
      map_add' := fun x y ↦ by dsimp only [B]; rw [ofMatrix_add_apply, ofMatrix_add_apply]; ring
      map_smul' := fun r x ↦ by
        dsimp only [B, RingHom.id_apply]
        rw [ofMatrix_smul_apply, ofMatrix_smul_apply, smul_eq_mul]; ring }
  have hmax : IsMaximalSubalgebra (tk2ZeroSpecialMax n hn K) :=
    isMaximalSubalgebra_of_codim_one (codim_ker_eq_one_of_surjective ψ fun c ↦ ⟨c • e z0, by
      change (c • e z0) z0 + (c • e z0) z1 = c
      rw [ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [e, stdBasis_apply, h01.symm]⟩)
  have hu_not : u ∉ tk2ZeroSpecialMax n hn K := by
    rw [mem_tk2ZeroSpecialMax_iff]
    change u z0 + u z1 ≠ 0
    dsimp only [u]
    rw [ofMatrix_add_apply, ofMatrix_add_apply]
    simp only [e, stdBasis_apply, ↓reduceIte, h01, h01.symm, add_zero, zero_add, one_add_one_eq_two]
    exact h2
  refine ⟨hmax, hu_not, fun M hM huM ↦ ?_⟩
  have hT : IsFamilyT K B := isFamilyT_ofMatrix_tkMatrix 2 (by omega) hn (tk2ZeroLam n K)
    (by simp [Fin.sum_univ_two, tk2ZeroLam_apply]) ⟨0, one_ne_zero⟩
  obtain ⟨φ, hker, _⟩ :=
    exists_ker_eq_of_codim_one (hT.isSupersolvable.codim_eq_one_of_isMaximal hM)
  have hmemM : ∀ x : B, x ∈ M ↔ φ x = 0 := fun x ↦ by
    change x ∈ M.toSubmodule ↔ _; rw [← hker, LinearMap.mem_ker]
  have hφu : φ u ≠ 0 := fun h0 ↦ huM ((hmemM u).mpr h0)
  have hφu_eq : φ u = φ (e z0) + φ (e z1) := map_add φ _ _
  have hφ_ge2 : ∀ i : Fin n, 2 ≤ i.val → φ (e i) = 0 := fun i hi ↦ by
    let w : B := φ (e i) • e z0 - φ (e z0) • e i
    have hwM : w ∈ M := (hmemM w).mpr (by simp only [w, map_sub, map_smul, smul_eq_mul]; ring)
    have hi0 : z0 ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [z0] at this; omega
    have hi1 : z1 ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [z1] at this; omega
    have hww : w * w = (φ (e i) * φ (e i)) • u := by
      rw [tk2Zero_mul_eq hn]; congr 1
      change w z0 * w z0 - w z1 * w z1 = φ (e i) * φ (e i)
      dsimp only [w]
      rw [ofMatrix_sub_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
        ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [e, stdBasis_apply, hi0, hi1, h01.symm]
    have h0 : φ (w * w) = 0 := (hmemM _).mp (M.mul_mem hwM hwM)
    rw [hww, map_smul, smul_eq_mul] at h0
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hφu)
  have hφ01 : φ (e z0) = φ (e z1) := by
    let v : B := φ (e z1) • e z0 - φ (e z0) • e z1
    have hvM : v ∈ M := (hmemM v).mpr (by simp only [v, map_sub, map_smul, smul_eq_mul]; ring)
    have hvv : v * v = (φ (e z1) * φ (e z1) - φ (e z0) * φ (e z0)) • u := by
      rw [tk2Zero_mul_eq hn]; congr 1
      change v z0 * v z0 - v z1 * v z1 = φ (e z1) * φ (e z1) - φ (e z0) * φ (e z0)
      dsimp only [v]
      rw [ofMatrix_sub_apply, ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
        ofMatrix_smul_apply, ofMatrix_smul_apply]
      simp [e, stdBasis_apply, h01, h01.symm]
    have h0 : φ (v * v) = 0 := (hmemM _).mp (M.mul_mem hvM hvM)
    rw [hvv, map_smul, smul_eq_mul] at h0
    have hdiff := (mul_eq_zero.mp h0).resolve_right hφu
    have hfac : (φ (e z1) - φ (e z0)) * (φ (e z0) + φ (e z1)) = 0 := by
      calc (φ (e z1) - φ (e z0)) * (φ (e z0) + φ (e z1))
          = φ (e z1) * φ (e z1) - φ (e z0) * φ (e z0) := by ring
        _ = 0 := hdiff
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (hφu_eq ▸ hφu))).symm
  have hφ0ne : φ (e z0) ≠ 0 := fun h0 ↦ hφu (by rw [hφu_eq, ← hφ01, h0, add_zero])
  ext x; rw [hmemM x, mem_tk2ZeroSpecialMax_iff]
  have hφx : φ x = (x z0 + x z1) * φ (e z0) := by
    have hx_sum : x = ∑ i : Fin n, x i • e i := funext fun j ↦ by
      rw [ofMatrix_sum_apply, Finset.sum_eq_single j]
      · dsimp only [B, e]; rw [ofMatrix_smul_apply]; simp [stdBasis_apply]
      · intro i _ hij; dsimp only [B, e]; rw [ofMatrix_smul_apply]; simp [stdBasis_apply, hij.symm]
      · intro h'; exact absurd (Finset.mem_univ j) h'
    conv_lhs => rw [hx_sum]
    rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
    have hsub : (∑ i : Fin n, x i * φ (e i)) =
        ∑ i ∈ ({z0, z1} : Finset (Fin n)), x i * φ (e i) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.val ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
      have h1 : i.val ≠ 1 := fun h ↦ hi.2 (Fin.ext h)
      rw [hφ_ge2 i (by omega), mul_zero]
    rw [hsub, Finset.sum_pair h01, ← hφ01, ← add_mul]
  rw [hφx, mul_eq_zero, or_iff_left hφ0ne]

/-- Immediate corollary of `lem_max_sub`: for `2 ≠ 0` and `3 ≤ n`, `ℰ_2(1, -1, 0, ..., 0)` is not
dually atomistic. -/
theorem not_isDuallyAtomistic_tk2Zero_of_three_le (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsDuallyAtomistic K (OfMatrix (tk2ZeroMatrix n K)) := by
  let B := OfMatrix (tk2ZeroMatrix n K)
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  let z2 : Fin n := ⟨2, by omega⟩
  have h01 : z0 ≠ z1 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega
  have h02 : z0 ≠ z2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z0, z2] at this; omega
  have h12 : z1 ≠ z2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [z1, z2] at this; omega
  let e := stdBasis (tk2ZeroMatrix n K)
  let u : B := e z0 + e z1
  let v : B := u + e z2
  have hv0 : v z0 = 1 := by
    dsimp only [B, v, u]; rw [ofMatrix_add_apply, ofMatrix_add_apply]
    simp [e, stdBasis_apply, h01, h02]
  have hv1 : v z1 = 1 := by
    dsimp only [B, v, u]; rw [ofMatrix_add_apply, ofMatrix_add_apply]
    simp [e, stdBasis_apply, h01.symm, h12]
  have hv2 : v z2 = 1 := by
    dsimp only [B, v, u]; rw [ofMatrix_add_apply, ofMatrix_add_apply]
    simp [e, stdBasis_apply, h02.symm, h12.symm]
  have hu0 : u z0 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [e, stdBasis_apply, h01]
  have hu1 : u z1 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [e, stdBasis_apply, h01.symm]
  have hu2 : u z2 = 0 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [e, stdBasis_apply, h02.symm, h12.symm]
  have hvv : v * v = 0 := by rw [tk2Zero_mul_eq (by omega)]; simp [z0, z1, hv0, hv1]
  have huu : u * u = 0 := by rw [tk2Zero_mul_eq (by omega)]; simp [z0, z1, hu0, hu1]
  let U := spanSqZeroSubalg (K := K) v hvv
  let V := spanSqZeroSubalg (K := K) u huu
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
    have hvne : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 z0; rw [hv0, ofMatrix_zero_apply] at this; exact one_ne_zero this
    have hdimU : Module.finrank K U.toSubmodule = 1 := by
      rw [toSubmodule_spanSqZeroSubalg]; exact finrank_span_singleton hvne
    have htopSub : (⊤ : NonUnitalSubalgebra K B).toSubmodule = ⊤ := by ext x; simp
    rw [congrArg NonUnitalSubalgebra.toSubmodule htop, htopSub, finrank_top, finrank_ofMatrix,
      Fintype.card_fin] at hdimU; omega
  intro hd
  obtain ⟨S, hSmax, hUsInf⟩ := (isDuallyAtomistic_def K B ▸ hd) U hU_ne_top
  have hVle : V ≤ U := by
    rw [hUsInf]; refine le_sInf fun M hMS ↦ ?_
    have hUM : U ≤ M := hUsInf ▸ sInf_le hMS
    have huM : u ∈ M := by
      by_contra huM'
      have hMeq := (lem_max_sub h2 (by omega : 2 ≤ n)).2.2 M (hSmax M hMS) huM'
      have hvU : v ∈ U :=
        (mem_spanSqZeroSubalg_iff ..).mpr (Submodule.subset_span (Set.mem_singleton v))
      have hvM : v ∈ tk2ZeroSpecialMax n (by omega) K := hMeq ▸ hUM hvU
      rw [mem_tk2ZeroSpecialMax_iff] at hvM
      change v z0 + v z1 = 0 at hvM; rw [hv0, hv1, one_add_one_eq_two] at hvM
      exact h2 hvM
    intro x hx
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show u ∈ M.toSubmodule from huM))
      ((mem_spanSqZeroSubalg_iff ..).mp hx)
  have huV : u ∈ V :=
    (mem_spanSqZeroSubalg_iff ..).mpr (Submodule.subset_span (Set.mem_singleton u))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_spanSqZeroSubalg_iff ..).mp (hVle huV))
  have hc2 := congrFun hc z2; rw [ofMatrix_smul_apply, hv2, mul_one, hu2] at hc2
  have hc0 := congrFun hc z0; rw [ofMatrix_smul_apply, hc2, zero_mul, hu0] at hc0
  exact zero_ne_one hc0

end LemMaxSub

/-! ### 3. Lemma `lem:special_case` (`L801–818`) -/

section LemSpecialCase

variable {K : Type*} [Field K]

private lemma isRelativeSupersolvable_prod_bot {A B : Type*} [NonUnitalNonAssocRing A]
    [Module K A] [NonUnitalNonAssocRing B] [Module K B] (hA : IsSupersolvable K A) :
    IsRelativeSupersolvable K
      (Ideal.ofMulMem ((⊤ : Submodule K A).prod (⊥ : Submodule K B))
        (fun a x hy ↦ Submodule.mem_prod.mpr ⟨trivial, by
          change a.2 * x.2 = 0; rw [show x.2 = 0 from (Submodule.mem_prod.mp hy).2, mul_zero]⟩)
        (fun x hx a ↦ Submodule.mem_prod.mpr ⟨trivial, by
          change x.2 * a.2 = 0; rw [show x.2 =
            0 from (Submodule.mem_prod.mp hx).2, zero_mul]⟩)) := by
  have : FiniteDimensional K A := hA.finiteDimensional
  rw [isSupersolvable_iff_isRelativeSupersolvable_top, isRelativeSupersolvable_def] at hA
  rcases hA with ⟨_, r, c, hc0, hclast, hmono, hdim⟩
  let lift : Ideal K A → Ideal K (A × B) := fun I ↦
    Ideal.ofMulMem (I.toSubmodule.prod (⊥ : Submodule K B))
      (fun a x hx ↦ Submodule.mem_prod.mpr
        ⟨I.mul_mem_left a.1 (Submodule.mem_prod.mp hx).1, by
          change a.2 * x.2 = 0; rw [show x.2 = 0 from (Submodule.mem_prod.mp hx).2, mul_zero]⟩)
      (fun x hx a ↦ Submodule.mem_prod.mpr
        ⟨I.mul_mem_right (Submodule.mem_prod.mp hx).1 a.1, by
          change x.2 * a.2 = 0; rw [show x.2 = 0 from (Submodule.mem_prod.mp hx).2, zero_mul]⟩)
  have hdim_lift : ∀ I : Ideal K A,
      Module.finrank K (lift I).toSubmodule = Module.finrank K I.toSubmodule := fun I ↦
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩
        invFun := fun a ↦ ⟨(a.1, 0), Submodule.mem_prod.mpr ⟨a.2, rfl⟩⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
          have hb0 : b = 0 := (Submodule.mem_prod.mp h).2; subst hb0; rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [isRelativeSupersolvable_def]
  refine ⟨?_, r, fun i ↦ lift (c i), Ideal.toSubmodule_injective (by simp [lift, hc0]),
    Ideal.toSubmodule_injective (by
      dsimp only [lift]
      rw [Ideal.toSubmodule_ofMulMem, Ideal.toSubmodule_ofMulMem, hclast]; simp),
    fun i j hij x hx ↦ Submodule.mem_prod.mpr
      ⟨hmono hij (Submodule.mem_prod.mp hx).1, (Submodule.mem_prod.mp hx).2⟩,
    fun i ↦ by rw [hdim_lift (c i), hdim i]⟩
  have he : (lift ⊤).toSubmodule ≃ₗ[K] A :=
    { toFun := fun x ↦ x.1.1, invFun := fun a ↦ ⟨(a, 0), ⟨trivial, rfl⟩⟩,
      left_inv := fun ⟨⟨a, b⟩, ⟨_, hb⟩⟩ ↦ by have hb0 : b = 0 := hb; subst hb0; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact he.symm.finiteDimensional

private lemma isSupersolvable_prod {A B : Type*} [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] (hA : IsSupersolvable K A) (hB : IsSupersolvable K B) :
    IsSupersolvable K (A × B) := by
  let I₁ : Ideal K (A × B) :=
    Ideal.ofMulMem ((⊤ : Submodule K A).prod (⊥ : Submodule K B))
      (fun a x hy ↦ ⟨trivial, by change a.2 * x.2 = 0; rw [show x.2 = 0 from hy.2, mul_zero]⟩)
      (fun x hx a ↦ ⟨trivial, by change x.2 * a.2 = 0; rw [show x.2 = 0 from hx.2, zero_mul]⟩)
  let swap : (B × A) ≃ₙₐ[K] (A × B) :=
    { toFun := fun p ↦ (p.2, p.1), invFun := fun p ↦ (p.2, p.1), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let I₂₀ : Ideal K (B × A) :=
    Ideal.ofMulMem ((⊤ : Submodule K B).prod (⊥ : Submodule K A))
      (fun a x hy ↦ ⟨trivial, by change a.2 * x.2 = 0; rw [show x.2 = 0 from hy.2, mul_zero]⟩)
      (fun x hx a ↦ ⟨trivial, by change x.2 * a.2 = 0; rw [show x.2 = 0 from hx.2, zero_mul]⟩)
  let I₂ := I₂₀.mapOfSurjective (f := swap.toNonUnitalAlgHom) swap.surjective
  have hsup : I₁ ⊔ I₂ = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, b⟩ _
    have hadd : (a, b) = (a, (0 : B)) + ((0 : A), b) := by ext <;> simp
    rw [hadd]
    exact (I₁ ⊔ I₂).add_mem (le_sup_left (a := I₁) (b := I₂) ⟨trivial, rfl⟩)
      (le_sup_right (a := I₁) (b :=
        I₂) (Ideal.mem_mapOfSurjective.mpr ⟨(b, 0), ⟨trivial, rfl⟩, rfl⟩))
  rw [isSupersolvable_iff_isRelativeSupersolvable_top, ← hsup]
  exact (isRelativeSupersolvable_prod_bot hA).sup
    ((isRelativeSupersolvable_prod_bot hB).mapOfSurjective swap.surjective)

private lemma tk2_mul_eq (x y : OfMatrix (tk2Matrix K)) :
    x * y = (x 0 * y 0 - x 1 * y 1) • (stdBasis (tk2Matrix K) 0 + stdBasis (tk2Matrix K) 1) := by
  funext j
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, ofMatrix_add_apply]
  fin_cases j <;> simp [Fin.sum_univ_two, tk2Matrix_apply, stdBasis_apply] <;> ring

/-- In `ℰ_2(1, -1) × ℰ_2(1, -1)`, every maximal subalgebra containing `(e₀ + e₁, e₀ + e₁)`
contains the entire square `(ℰ_2(1, -1) × ℰ_2(1, -1))²`. -/
theorem lem_special_case
    (M : NonUnitalSubalgebra K (OfMatrix (tk2Matrix K) × OfMatrix (tk2Matrix K)))
    (hM : IsMaximalSubalgebra M)
    (hw : (stdBasis (tk2Matrix K) 0 + stdBasis (tk2Matrix K) 1,
           stdBasis (tk2Matrix K) 0 + stdBasis (tk2Matrix K) 1) ∈ M) :
    squareSubmodule K (OfMatrix (tk2Matrix K) × OfMatrix (tk2Matrix K)) ≤ M.toSubmodule := by
  let B := OfMatrix (tk2Matrix K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2Matrix K)
  let e₀ : B := stdBasis (tk2Matrix K) 0
  let e₁ : B := stdBasis (tk2Matrix K) 1
  let u : B := e₀ + e₁
  have hss : IsSupersolvable K (B × B) :=
    isSupersolvable_prod isFamilyT_ofMatrix_tk2Matrix.isSupersolvable
      isFamilyT_ofMatrix_tk2Matrix.isSupersolvable
  obtain ⟨φ, hker, _⟩ := exists_ker_eq_of_codim_one (hss.codim_eq_one_of_isMaximal hM)
  have hmemM : ∀ x : B × B, x ∈ M ↔ φ x = 0 := fun x ↦ by
    change x ∈ M.toSubmodule ↔ _; rw [← hker, LinearMap.mem_ker]
  let a₃ : K := φ (0, e₀)
  let a₄ : K := φ (0, e₁)
  let v : B × B := (0, a₄ • e₀ - a₃ • e₁)
  have hvM : v ∈ M := (hmemM v).mpr (by
    have hv_eq : v = a₄ • ((0 : B), e₀) - a₃ • ((0 : B), e₁) := by ext <;> simp [v]
    rw [hv_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  have hu0 : u 0 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [e₀, e₁, stdBasis_apply]
  have hu1 : u 1 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [e₀, e₁, stdBasis_apply]
  have hwv : (u, u) * v = (a₄ + a₃) • ((0 : B), u) := by
    apply Prod.ext
    · simp [v]
    · funext i
      change (u * (a₄ • e₀ - a₃ • e₁)) i = ((a₄ + a₃) • u) i
      rw [tk2_mul_eq, ofMatrix_smul_apply, ofMatrix_smul_apply]
      have h0 : (a₄ • e₀ - a₃ • e₁) 0 = a₄ := by
        dsimp only [B]; rw [ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
        simp [e₀, e₁, stdBasis_apply]
      have h1 : (a₄ • e₀ - a₃ • e₁) 1 = -a₃ := by
        dsimp only [B]; rw [ofMatrix_sub_apply, ofMatrix_smul_apply, ofMatrix_smul_apply]
        simp [e₀, e₁, stdBasis_apply]
      rw [hu0, hu1, h0, h1]; ring
  have h0 : φ ((u, u) * v) = 0 := (hmemM _).mp (M.mul_mem hw hvM)
  have hφ0u : φ ((0 : B), u) = a₃ + a₄ := by
    have hsplit : ((0 : B), u) = ((0 : B), e₀) + ((0 : B), e₁) := by ext <;> simp [u]
    rw [hsplit, map_add]
  rw [hwv, map_smul, smul_eq_mul, hφ0u] at h0
  have ha34 : a₃ + a₄ = 0 := mul_self_eq_zero.mp (by rw [← h0]; ring)
  have h0uM : ((0 : B), u) ∈ M := (hmemM _).mpr (hφ0u.trans ha34)
  have hu0M : (u, (0 : B)) ∈ M := by
    have heq : (u, (0 : B)) = (u, u) - ((0 : B), u) := by ext <;> simp
    rw [heq]; exact M.sub_mem hw h0uM
  rw [squareSubmodule_def, mulSubmodule_le_iff]
  rintro ⟨x₁, x₂⟩ _ ⟨y₁, y₂⟩ _
  have hprod : (x₁, x₂) * (y₁, y₂) =
      (x₁ 0 * y₁ 0 - x₁ 1 * y₁ 1) • (u, (0 : B)) +
        (x₂ 0 * y₂ 0 - x₂ 1 * y₂ 1) • ((0 : B), u) := by
    apply Prod.ext
    · change x₁ * y₁ = (x₁ 0 * y₁ 0 - x₁ 1 * y₁ 1) • u + _ • 0
      rw [smul_zero, add_zero, tk2_mul_eq]
    · change x₂ * y₂ = _ • 0 + (x₂ 0 * y₂ 0 - x₂ 1 * y₂ 1) • u
      rw [smul_zero, zero_add, tk2_mul_eq]
  rw [hprod]; exact M.add_mem (M.smul_mem _ hu0M) (M.smul_mem _ h0uM)

/-- Corollary of `lem_special_case`: `ℰ_2(1, -1) × ℰ_2(1, -1)` is not dually atomistic. -/
theorem not_isDuallyAtomistic_tk2_prod :
    ¬ IsDuallyAtomistic K (OfMatrix (tk2Matrix K) × OfMatrix (tk2Matrix K)) := by
  let B := OfMatrix (tk2Matrix K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2Matrix K)
  let u : B := stdBasis (tk2Matrix K) 0 + stdBasis (tk2Matrix K) 1
  let w : B × B := (u, u)
  have hu0 : u 0 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [stdBasis_apply]
  have hu1 : u 1 = 1 := by
    dsimp only [B, u]; rw [ofMatrix_add_apply]; simp [stdBasis_apply]
  have huu : u * u = 0 := by rw [tk2_mul_eq, hu0, hu1]; simp
  let U := spanSqZeroSubalg (K := K) w (Prod.ext huu huu)
  let V := spanSqZeroSubalg (K := K) (u, (0 : B)) (Prod.ext huu (mul_zero 0))
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ by
    have hwne : w ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg Prod.fst h0) 0
      change u 0 = (0 : B) 0 at this
      rw [hu0, ofMatrix_zero_apply] at this; exact one_ne_zero this
    have hdimU : Module.finrank K U.toSubmodule = 1 := by
      rw [toSubmodule_spanSqZeroSubalg]; exact finrank_span_singleton hwne
    have htopSub : (⊤ : NonUnitalSubalgebra K (B × B)).toSubmodule = ⊤ := by ext x; simp
    rw [congrArg NonUnitalSubalgebra.toSubmodule htop, htopSub, finrank_top, Module.finrank_prod,
      finrank_ofMatrix, Fintype.card_fin] at hdimU; omega
  intro hd
  obtain ⟨S, hSmax, hUsInf⟩ := (isDuallyAtomistic_def K (B × B) ▸ hd) U hU_ne_top
  have hu0_sq : (u, (0 : B)) ∈ squareSubmodule K (B × B) := by
    have heq : (stdBasis (tk2Matrix K) 0, (0 : B)) * (stdBasis (tk2Matrix K) 0, (0 : B)) =
        (u, (0 : B)) :=
      Prod.ext (by
        change stdBasis (tk2Matrix K) 0 * stdBasis (tk2Matrix K) 0 = u
        rw [tk2_mul_eq]; simp [u, stdBasis_apply]) (mul_zero 0)
    exact heq ▸ mul_mem_squareSubmodule _ _
  have hVle : V ≤ U := by
    rw [hUsInf]; refine le_sInf fun M hMS ↦ ?_
    have hUM : U ≤ M := hUsInf ▸ sInf_le hMS
    have hwU : w ∈ U :=
      (mem_spanSqZeroSubalg_iff ..).mpr (Submodule.subset_span (Set.mem_singleton w))
    have hu0M : (u, (0 : B)) ∈ M := lem_special_case M (hSmax M hMS) (hUM hwU) hu0_sq
    intro x hx
    exact Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (show (u, (0 : B)) ∈ M.toSubmodule from hu0M))
      ((mem_spanSqZeroSubalg_iff ..).mp hx)
  have hu0V : (u, (0 : B)) ∈ V :=
    (mem_spanSqZeroSubalg_iff ..).mpr (Submodule.subset_span (Set.mem_singleton (u, (0 : B))))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mem_spanSqZeroSubalg_iff ..).mp (hVle hu0V))
  have hc2 := congrFun (congrArg Prod.snd hc) 0
  change (c • u) 0 = (0 : B) 0 at hc2
  rw [ofMatrix_smul_apply, hu0, mul_one, ofMatrix_zero_apply] at hc2
  have hc1 := congrFun (congrArg Prod.fst hc) 0
  change (c • u) 0 = u 0 at hc1
  rw [ofMatrix_smul_apply, hc2, zero_mul, hu0] at hc1
  exact zero_ne_one hc1

end LemSpecialCase

end Papers.arxiv_2507_01935
