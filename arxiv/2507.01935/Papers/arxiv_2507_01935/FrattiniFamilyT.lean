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

public import Papers.arxiv_2507_01935.NilradicalFamilyT
public import Papers.arxiv_2507_01935.BasicNilradical
public import Papers.arxiv_2507_01935.DuallyAtomisticAux

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Frattini Theory in Family `𝒯_K` and `φ`-Free Basic Nilradical

Formalization of Section 4 results (`eq:def_asoc1`, the `Asoc₁` remark, `th:nilrad_abelian`, and
`th:phi-free1` part (i)) of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for
evolution algebras*, `arXiv:2507.01935v1`. All results are proved under standard Lean axioms.

## Main declarations

- **One-dimensional abelian socle decomposition (`eq:def_asoc1`)**:
  `isTwoSidedIdealSubmodule_map_squareSubmodule_of_isBasicIdeal`, `basicSquareIdeal`,
  `toSubmodule_basicSquareIdeal`, `eq_def_asoc1`,
  `rem_oneDimAbelianSocle_isRelativeSupersolvable`,
  `oneDimAbelianSocle_eq_abelianSocle_of_isFamilyT`.
- **Splitting and Frattini characterization in `𝒯_K` (`th:nilrad_abelian`)**: `SplitsOverIdeal`,
  `splitsOverIdeal_def`, `splitsOverIdeal_iff`, `th_nilrad_abelian_otherwise`, `th_nilrad_abelian`.
- **Basic nilradical of `φ`-free evolution algebras (`th:phi-free1` part (i))**:
  `th_phi_free1_basic`.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. One-dimensional abelian socle decomposition -/

section OneDimAbelianSocleDecomposition

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma map_squareSubmodule_eq_mulSubmodule (I : Ideal K A) :
    (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) =
      mulSubmodule K I.toSubmodule I.toSubmodule :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr <| squareSubmodule_def K I ▸ mulSubmodule_le_iff.mpr
      fun x _ y _ ↦ mul_mem_mulSubmodule x.2 y.2)
    (mulSubmodule_le_iff.mpr fun x hx y hy ↦
      Submodule.mem_map.mpr ⟨⟨x, hx⟩ * ⟨y, hy⟩, mul_mem_squareSubmodule _ _, rfl⟩)

/-- For any basic ideal `I` of an evolution algebra, the image of `I²` in `A` is a two-sided
ideal submodule of `A`. -/
theorem isTwoSidedIdealSubmodule_map_squareSubmodule_of_isBasicIdeal
    [IsScalarTower K A A] [SMulCommClass K A A] {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {I : Ideal K A} (hIb : IsBasicIdeal b I) :
    IsTwoSidedIdealSubmodule K ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype)) := by
  rw [map_squareSubmodule_eq_mulSubmodule]
  exact isTwoSidedIdealSubmodule_mulSubmodule_of_isBasicIdeal b hb hIb

/-- The square `I²` of a basic ideal `I` packaged as a two-sided `K`-algebra ideal of `A`. -/
def basicSquareIdeal [IsScalarTower K A A] [SMulCommClass K A A] {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (I : Ideal K A) (hIb : IsBasicIdeal b I) : Ideal K A :=
  Ideal.ofMulMem ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype))
    (isTwoSidedIdealSubmodule_map_squareSubmodule_of_isBasicIdeal b hb hIb).1
    (isTwoSidedIdealSubmodule_map_squareSubmodule_of_isBasicIdeal b hb hIb).2

@[simp, grind =] theorem toSubmodule_basicSquareIdeal
    [IsScalarTower K A A] [SMulCommClass K A A] {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (I : Ideal K A) (hIb : IsBasicIdeal b I) :
    (basicSquareIdeal b hb I hIb).toSubmodule =
      (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) := by
  rw [basicSquareIdeal]; exact Ideal.toSubmodule_ofMulMem _ _ _

private lemma isAbelian_square_of_isFamilyT [FiniteDimensional K A] (hT : IsFamilyT K A) :
    ∀ x ∈ squareSubmodule K A, ∀ y ∈ squareSubmodule K A, x * y = 0 := by
  obtain ⟨_, ⟨m, hm⟩, _, hsq1⟩ := (isFamilyT_iff K A).mp hT
  have hder2 : derivedSeries K A 2 = ⊥ := by
    by_contra hne
    have hle : derivedSeries K A 2 ≤ squareSubmodule K A := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, mulSubmodule_le_iff]
      exact fun x _ y _ ↦ mul_mem_squareSubmodule x y
    have heq : derivedSeries K A 2 = squareSubmodule K A := Submodule.eq_of_le_of_finrank_le hle
      (by have h1 := Submodule.one_le_finrank_iff.mpr hne; rw [hsq1]; omega)
    have hall : ∀ k ≥ 1, derivedSeries K A k = squareSubmodule K A := fun k hk ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k
        · exact derivedSeries_one K A
        · rw [derivedSeries_succ, ih (by omega),
            show mulSubmodule K (squareSubmodule K A) (squareSubmodule K A) = derivedSeries K A 2 by
              rw [derivedSeries_succ, derivedSeries_one], heq]
    rcases m with _ | m
    · have hsq : squareSubmodule K A = ⊥ := le_bot_iff.mp (hm ▸ derivedSeries_zero K A ▸ le_top)
      rw [hsq, finrank_bot] at hsq1; omega
    · rw [← hall (m + 1) (by omega), hm, finrank_bot] at hsq1; omega
  intro x hx y hy
  have hmem : x * y ∈ derivedSeries K A 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, derivedSeries_succ, derivedSeries_one]
    exact mul_mem_mulSubmodule hx hy
  rwa [hder2, Submodule.mem_bot] at hmem

private lemma span_singleton_le_oneDimAbelianSocle
    (u : A) (hu0 : u ≠ 0) (hu_ab : ∀ c₁ c₂ : K, (c₁ • u) * (c₂ • u) = 0)
    (hL : ∀ a : A, ∀ c : K, a * (c • u) ∈ Submodule.span K ({u} : Set A) ∧
      (c • u) * a ∈ Submodule.span K ({u} : Set A)) :
    u ∈ oneDimAbelianSocle K A := by
  let L : Ideal K A := Ideal.ofMulMem (Submodule.span K ({u} : Set A))
    (fun a _ hx ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact (hL a c).1)
    (fun _ hx a ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact (hL a c).2)
  have hL_sub : L.toSubmodule = Submodule.span K ({u} : Set A) := Ideal.toSubmodule_ofMulMem _ _ _
  have hL_le : L ≤ oneDimAbelianSocle K A := le_sSup ⟨fun x hx y hy ↦ by
    change x ∈ L.toSubmodule at hx; change y ∈ L.toSubmodule at hy; rw [hL_sub] at hx hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c₂, rfl⟩; exact hu_ab c₁ c₂,
    by rw [hL_sub]; exact finrank_span_singleton hu0⟩
  exact hL_le (by change u ∈ L.toSubmodule; rw [hL_sub]; exact Submodule.subset_span rfl)

private lemma annihilatorIdeal_le_oneDimAbelianSocle [IsScalarTower K A A] [SMulCommClass K A A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    annihilatorIdeal K A ≤ oneDimAbelianSocle K A := by
  change (annihilatorIdeal K A).toSubmodule ≤ (oneDimAbelianSocle K A).toSubmodule
  rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
    Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩; rw [Set.mem_ofPred_eq] at hi
  have hbi_ann : b i ∈ annihilator K A := (mem_annihilator_iff).mpr fun y ↦
    have h1 : y * b i = 0 := by rw [hb.mul_basis_eq_smul_mul_self, hi, smul_zero]
    ⟨hb.comm (b i) y ▸ h1, h1⟩
  refine span_singleton_le_oneDimAbelianSocle (b i) (b.ne_zero i)
    (fun _ _ ↦ by rw [smul_mul_assoc, ((mem_annihilator_iff).mp hbi_ann _).1, smul_zero])
    fun a c ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ((mem_annihilator_iff).mp hbi_ann a).2,
    ((mem_annihilator_iff).mp hbi_ann a).1, smul_zero]
  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- In a finite-dimensional evolution `K`-algebra `A` with natural basis `b`, the
one-dimensional abelian socle `Asoc₁(A)` equals the supremum of `I²` over all basic ideals `I`
belonging to `𝒯_K`, joined with `ann(A)`. -/
theorem eq_def_asoc1 [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    oneDimAbelianSocle K A =
      (⨆ (I : Ideal K A) (hI : IsBasicIdeal b I ∧ IsFamilyT K I),
        basicSquareIdeal b hb I hI.1) ⊔ annihilatorIdeal K A := by
  refine le_antisymm ?_ (sup_le ?_ (annihilatorIdeal_le_oneDimAbelianSocle b hb))
  · refine sSup_le fun L ⟨hLab, hLdim⟩ ↦ ?_
    rcases prop_ab_ideals b hb L hLdim hLab with hL_ann | ⟨J, hJb, hJT, hL_sq⟩
    · exact hL_ann.trans le_sup_right
    · have hLJ : L ≤ basicSquareIdeal b hb J hJb := by
        change L.toSubmodule ≤ (basicSquareIdeal b hb J hJb).toSubmodule
        rw [toSubmodule_basicSquareIdeal, hL_sq]
      exact le_trans (le_iSup_of_le J (le_iSup_of_le ⟨hJb, hJT⟩ hLJ)) le_sup_left
  · refine iSup_le fun I ↦ iSup_le fun ⟨hIb, hIT⟩ ↦ ?_
    have : FiniteDimensional K I.toSubmodule := inferInstance
    refine le_sSup ⟨fun x hx y hy ↦ ?_, ?_⟩
    · change x ∈ (basicSquareIdeal b hb I hIb).toSubmodule at hx
      change y ∈ (basicSquareIdeal b hb I hIb).toSubmodule at hy
      rw [toSubmodule_basicSquareIdeal, Submodule.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
      exact congrArg (Ideal.homToLinearMap I.subtype)
        (isAbelian_square_of_isFamilyT hIT x' hx' y' hy')
    · rw [toSubmodule_basicSquareIdeal]
      change Module.finrank K ((squareSubmodule K I).map I.toSubmodule.subtype) = 1
      rw [Submodule.finrank_map_subtype_eq]; exact ((isFamilyT_iff K I).mp hIT).2.2.2

/-- In any finite-dimensional algebra, the one-dimensional abelian socle `Asoc₁(A)` is
`A`-supersolvable. -/
theorem rem_oneDimAbelianSocle_isRelativeSupersolvable [FiniteDimensional K A] :
    IsRelativeSupersolvable K (oneDimAbelianSocle K A) :=
  isRelativeSupersolvable_oneDimAbelianSocle

/-- For any finite-dimensional algebra `A ∈ 𝒯_K`, the one-dimensional abelian socle `Asoc₁(A)`
coincides with the abelian socle `Asoc(A)`. -/
theorem oneDimAbelianSocle_eq_abelianSocle_of_isFamilyT [FiniteDimensional K A]
    (hT : IsFamilyT K A) : oneDimAbelianSocle K A = abelianSocle K A :=
  oneDimAbelianSocle_eq_abelianSocle_of_isSupersolvable hT.isSupersolvable

end OneDimAbelianSocleDecomposition

/-! ### 2. Splitting over an ideal and Frattini characterization in `𝒯_K` -/

section FrattiniCharacterization

/-- A non-unital `K`-algebra `A` splits over a two-sided ideal `I` if there exists a non-unital
subalgebra `U` of `A` complementing `I` as a `K`-submodule (`A = U ⊕ I`). -/
def SplitsOverIdeal (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (I : Ideal K A) : Prop :=
  ∃ U : NonUnitalSubalgebra K A, IsCompl U.toSubmodule I.toSubmodule

/-- Unfolding characterization of `SplitsOverIdeal`. -/
theorem splitsOverIdeal_def (K : Type*) {A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    (I : Ideal K A) :
    SplitsOverIdeal K I = (∃ U : NonUnitalSubalgebra K A, IsCompl U.toSubmodule I.toSubmodule) := by
  simp only [SplitsOverIdeal]

@[simp, grind =] theorem splitsOverIdeal_iff (K : Type*) {A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] (I : Ideal K A) :
    SplitsOverIdeal K I ↔ ∃ U : NonUnitalSubalgebra K A, IsCompl U.toSubmodule I.toSubmodule := by
  simp only [SplitsOverIdeal]

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma sum_fin_eq_add_of_ge_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → M) (hf : ∀ i : Fin n, 2 ≤ i.val → f i = 0) :
    (∑ i : Fin n, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have hsub : (∑ i : Fin n, f i) = ∑ i ∈ ({z0, z1} : Finset (Fin n)), f i := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i (by
      by_contra hlt; rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1
      · exact hi.1 (Fin.ext h0)
      · exact hi.2 (Fin.ext h1))
  rw [hsub, Finset.sum_pair (Fin.ne_of_val_ne (by dsimp [z0, z1]; omega))]

private lemma splitsOverIdeal_congr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (I : Ideal K A) :
    SplitsOverIdeal K I ↔
      SplitsOverIdeal K (I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) := by
  let eL : A ≃ₗ[K] B := toLinearEquiv e
  have hI_map : (I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective).toSubmodule =
      I.toSubmodule.map eL.toLinearMap := rfl
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U.map e.toNonUnitalAlgHom,
    hI_map ▸ (Submodule.orderIsoMapComap eL).isCompl_iff.mp hU⟩,
    fun ⟨V, hV⟩ ↦ ⟨V.comap e.toNonUnitalAlgHom, ?_⟩⟩
  rw [show (V.comap e.toNonUnitalAlgHom).toSubmodule = V.toSubmodule.comap eL.toLinearMap from rfl,
    show I.toSubmodule = (I.mapOfSurjective (f :=
      e.toNonUnitalAlgHom) e.surjective).toSubmodule.comap
      eL.toLinearMap by rw [hI_map, Submodule.comap_map_eq_of_injective eL.injective]]
  exact (Submodule.orderIsoMapComap eL).symm.isCompl_iff.mp hV

private lemma abelianSocle_mapOfSurjective {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    (abelianSocle K A).mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective =
      abelianSocle K B := by
  let f : A →ₙₐ[K] B := e.toNonUnitalAlgHom; let hf : Function.Surjective f := e.surjective
  let iso : Ideal K A ≃o Ideal K B :=
    { toFun := fun J ↦ J.mapOfSurjective hf, invFun := fun J ↦ J.comap f
      left_inv := fun J ↦ Ideal.toSubmodule_injective (by
        simpa [Ideal.toSubmodule_comap, Ideal.toSubmodule_mapOfSurjective] using
          Submodule.comap_map_eq_of_injective e.injective (p := J.toSubmodule))
      right_inv := fun J ↦ Ideal.toSubmodule_injective (by
        simpa [Ideal.toSubmodule_comap, Ideal.toSubmodule_mapOfSurjective] using
          Submodule.map_comap_eq_of_surjective hf (p := J.toSubmodule))
      map_rel_iff' := fun {J₁ J₂} ↦ by
        change (J₁.mapOfSurjective hf ≤ J₂.mapOfSurjective hf) ↔ J₁ ≤ J₂
        rw [← Ideal.toSubmodule_le_toSubmodule, ← Ideal.toSubmodule_le_toSubmodule,
          Ideal.toSubmodule_mapOfSurjective, Ideal.toSubmodule_mapOfSurjective]
        exact Submodule.map_le_map_iff_of_injective (show Function.Injective
          (Ideal.homToLinearMap f) from e.injective) J₁.toSubmodule J₂.toSubmodule }
  have hmin : ∀ M : Ideal K A, IsMinimalAbelianIdeal K M ↔ IsMinimalAbelianIdeal K (iso M) :=
    fun M ↦ and_congr
      ⟨fun hM u hu v hv ↦ by
        obtain ⟨x, hx, rfl⟩ := (Ideal.mem_mapOfSurjective (f := f) (hf := hf)).mp hu
        obtain ⟨y, hy, rfl⟩ := (Ideal.mem_mapOfSurjective (f := f) (hf := hf)).mp hv
        rw [← map_mul f, hM x hx y hy, map_zero],
       fun hM' x hx y hy ↦ e.injective <| by
        change f (x * y) = f 0; rw [map_mul f, map_zero]
        exact hM' (f x) ((Ideal.mem_mapOfSurjective (f := f) (hf := hf)).mpr ⟨x, hx, rfl⟩)
          (f y) ((Ideal.mem_mapOfSurjective (f := f) (hf := hf)).mpr ⟨y, hy, rfl⟩)⟩
      (iso.isAtom_iff M).symm
  change iso (abelianSocle K A) = abelianSocle K B
  rw [abelianSocle_def, abelianSocle_def, map_sSup]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨M, hM, rfl⟩; exact le_sSup ((hmin M).mp hM)
  · intro J hJ
    exact le_sSup ⟨iso.symm J, (hmin (iso.symm J)).mpr ((iso.apply_symm_apply J).symm ▸ hJ),
      iso.apply_symm_apply J⟩

private lemma tk2Zero_mul_eq {n : ℕ} (hn : 2 ≤ n) (x y : OfMatrix (tk2ZeroMatrix n K)) :
    x * y = (x ⟨0, by omega⟩ * y ⟨0, by omega⟩ - x ⟨1, by omega⟩ * y ⟨1, by omega⟩) •
      (stdBasis (tk2ZeroMatrix n K) ⟨0, by omega⟩ +
        stdBasis (tk2ZeroMatrix n K) ⟨1, by omega⟩) := by
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := Fin.ne_of_val_ne Nat.zero_ne_one
  funext j
  rw [ofMatrix_mul_apply, ofMatrix_smul_apply, ofMatrix_add_apply,
    sum_fin_eq_add_of_ge_two hn _ fun i hi ↦ by
      simp [tk2ZeroMatrix_apply, tk2ZeroLam_apply, show i.val ≠ 0 by omega,
        show i.val ≠ 1 by omega]]
  by_cases hj0 : j.val = 0
  · rw [show j = z0 from Fin.ext hj0]; simp [z0, z1, h01, stdBasis_apply]; ring
  · by_cases hj1 : j.val = 1
    · rw [show j = z1 from Fin.ext hj1]; simp [z0, z1, h01.symm, stdBasis_apply]; ring
    · have hj2 : ¬ j.val < 2 := by omega
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
      have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
      simp [tk2ZeroMatrix_apply, hj2, stdBasis_apply, hne0, hne1]

private lemma tk2Zero_isFamilyT {n : ℕ} (hn : 2 ≤ n) :
    IsFamilyT K (OfMatrix (tk2ZeroMatrix n K)) := by
  rw [show tk2ZeroMatrix n K = tkMatrix 2 (tk2ZeroLam n K) from tk2ZeroMatrix_def n K]
  exact isFamilyT_ofMatrix_tkMatrix 2 (by omega) hn (tk2ZeroLam n K)
    (by simp [Fin.sum_univ_two, tk2ZeroLam_apply]) ⟨0, by simp [tk2ZeroLam_apply]⟩

private lemma tk2Zero_u_props {n : ℕ} (hn : 2 ≤ n) :
    let B := OfMatrix (tk2ZeroMatrix n K); let b := stdBasis (tk2ZeroMatrix n K)
    let u : B := b ⟨0, by omega⟩ + b ⟨1, by omega⟩
    u ⟨0, by omega⟩ = 1 ∧ u ⟨1, by omega⟩ = 1 ∧ u ≠ 0 ∧ u * u = 0 := by
  intro B b u
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  have huz0 : u ⟨0, by omega⟩ = 1 := by
    dsimp only [B, u, b]; rw [ofMatrix_add_apply]; simp [stdBasis_apply, h01]
  have huz1 : u ⟨1, by omega⟩ = 1 := by
    dsimp only [B, u, b]; rw [ofMatrix_add_apply]; simp [stdBasis_apply, h01.symm]
  refine ⟨huz0, huz1, fun h0 ↦ one_ne_zero (huz0 ▸ congrFun h0 ⟨0, by omega⟩),
    by rw [tk2Zero_mul_eq hn u u, huz0, huz1]; simp⟩

private lemma tk2Zero_u_mem_abelianSocle {n : ℕ} (hn : 2 ≤ n) :
    let B := OfMatrix (tk2ZeroMatrix n K); let b := stdBasis (tk2ZeroMatrix n K)
    b ⟨0, by omega⟩ + b ⟨1, by omega⟩ ∈ abelianSocle K B := by
  intro B b
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2ZeroMatrix n K)
  let u : B := b ⟨0, by omega⟩ + b ⟨1, by omega⟩
  obtain ⟨_, _, hu0, hu_sq⟩ := tk2Zero_u_props (K := K) hn
  rw [← oneDimAbelianSocle_eq_abelianSocle_of_isFamilyT (tk2Zero_isFamilyT hn)]
  refine span_singleton_le_oneDimAbelianSocle u hu0
    (fun _ _ ↦ by rw [smul_mul_smul_comm, hu_sq, smul_zero]) fun a c ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, tk2Zero_mul_eq hn a u, tk2Zero_mul_eq hn u a,
    smul_smul, smul_smul]
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span rfl),
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩

private lemma tkMatrix_u_ne_zero {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (lam : Fin n → K) :
    (∑ r : Fin n, if r.val < k then stdBasis (ι := Fin n) (R := K) (tkMatrix k lam) r else 0) ≠
      0 := fun h0 ↦ by
  have hz : (∑ r : Fin n, if r.val < k then stdBasis (tkMatrix k lam) r else 0 :
      OfMatrix (tkMatrix k lam)) ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
  rw [ofMatrix_sum_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)] at hz
  · simp [show 0 < k by omega, stdBasis_apply] at hz
  · intro r _ hr
    by_cases hrk : r.val < k <;> [simp [hrk, stdBasis_apply, hr.symm]; (simp [hrk]; rfl)]
  · intro hr; exact absurd (Finset.mem_univ _) hr

private lemma finrank_quotient_annihilator_ofMatrix_tkMatrix {n k : ℕ}
    (hk2 : 2 ≤ k) (hk : k ≤ n) (lam : Fin n → K) [DecidablePred fun j : Fin n ↦ lam j ≠ 0] :
    Module.finrank K
        (OfMatrix (tkMatrix k lam) ⧸ (annihilatorIdeal K (OfMatrix (tkMatrix k lam))).toSubmodule) =
      (Finset.univ.filter fun j : Fin n ↦ lam j ≠ 0).card := by
  classical
  let B := OfMatrix (tkMatrix k lam); let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hb := isNaturalBasis_stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  have hann : (annihilatorIdeal K B).toSubmodule =
      Submodule.span K (b '' {i : Fin n | lam i = 0}) := by
    rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K B b hb]
    congr 1; ext _; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ ⟨i, ?_, heq⟩,
      fun ⟨i, hi, heq⟩ ↦ ⟨i, by rw [stdBasis_mul_self_tkMatrix, hi, zero_smul], heq⟩⟩
    by_contra hnz; rw [stdBasis_mul_self_tkMatrix] at hi
    exact tkMatrix_u_ne_zero (by omega) hk lam ((smul_eq_zero.mp hi).resolve_left hnz)
  rw [hann, codim_span_basis_filter b (fun i : Fin n ↦ lam i = 0)]
  congr 1; ext j; simp

private lemma tkMatrix_eq_tk2Zero_of_codim_two {n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n)
    (lam : Fin n → K) (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0)
    (hpos : ∀ j : Fin k, lam (Fin.castLE hk j) ≠ 0)
    (hcod : Module.finrank K
      (OfMatrix (tkMatrix k lam) ⧸ (annihilatorIdeal K (OfMatrix (tkMatrix k lam))).toSubmodule) =
      2) :
    Nonempty (OfMatrix (tkMatrix k lam) ≃ₙₐ[K] OfMatrix (tk2ZeroMatrix n K)) := by
  classical
  have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ lam j ≠ 0).card = 2 := by
    rw [← finrank_quotient_annihilator_ofMatrix_tkMatrix hk2 hk lam, hcod]
  have hsub : Finset.univ.image (Fin.castLE hk) ⊆
      Finset.univ.filter (fun j : Fin n ↦ lam j ≠ 0) := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos r⟩
  have hk_eq : k = 2 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin,
      hcard_eq] at hle
    omega
  subst hk_eq
  have hset_eq : Finset.univ.image (Fin.castLE hk) =
      Finset.univ.filter (fun j : Fin n ↦ lam j ≠ 0) :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin,
        hcard_eq])
  have hzero_ge2 : ∀ i : Fin n, 2 ≤ i.val → lam i = 0 := fun i hi ↦ by
    by_contra hnz
    have hmem : i ∈ Finset.univ.image (Fin.castLE hk) := by
      rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    obtain ⟨r, _, hri⟩ := Finset.mem_image.mp hmem
    have hrv : r.val = i.val := congrArg Fin.val hri; omega
  let B := OfMatrix (tkMatrix 2 lam); let b := stdBasis (ι := Fin n) (R := K) (tkMatrix 2 lam)
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have hlam0 : lam z0 ≠ 0 := hpos ⟨0, by omega⟩
  have hlam1 : lam z1 = -lam z0 := by
    rw [Fin.sum_univ_two] at hsum; exact eq_neg_of_add_eq_zero_right hsum
  let c : Module.Basis (Fin n) K B :=
    b.unitsSMul (fun _ ↦ Units.mk0 (lam z0)⁻¹ (inv_ne_zero hlam0))
  have hc_apply : ∀ i : Fin n, c i = (lam z0)⁻¹ • b i := fun i ↦ by
    simp [c, Module.Basis.unitsSMul_apply]
  have hc_nat : IsNaturalBasis c := fun i j hij ↦ by
    rw [hc_apply i, hc_apply j, smul_mul_smul_comm, isNaturalBasis_stdBasis _ i j hij, smul_zero]
  have hmat : structureMatrix c = tk2ZeroMatrix n K := by
    ext i j; rw [structureMatrix_apply, tk2ZeroMatrix_apply]
    have hmul : c i * c i = tk2ZeroLam n K i • (c z0 + c z1) := by
      rw [hc_apply i, hc_apply z0, hc_apply z1, smul_mul_smul_comm, stdBasis_mul_self_tkMatrix,
        sum_fin_eq_add_of_ge_two hk _ (fun r hr ↦ by simp [show ¬ r.val < 2 by omega]), ← smul_add,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp only [z0]; omega))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by dsimp only [z1]; omega)))]
      by_cases hi0 : i.val = 0
      · rw [show i = z0 from Fin.ext hi0, tk2ZeroLam_apply]; simp only [z0, ↓reduceIte, one_smul]
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hlam0, mul_one]
      · by_cases hi1 : i.val = 1
        · rw [show i = z1 from Fin.ext hi1, hlam1, tk2ZeroLam_apply]
          simp only [z1, ↓reduceIte, one_ne_zero, neg_one_smul]
          rw [smul_smul, ← neg_smul]; congr 1; field_simp [hlam0]
        · rw [hzero_ge2 i (by omega)]; simp [tk2ZeroLam_apply, hi0, hi1]
    have h0j : (z0 = j ↔ j.val = 0) := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
    have h1j : (z1 = j ↔ j.val = 1) := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
    rw [hmul, map_smul, map_add, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply,
      Module.Basis.repr_self, Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [h0j, h1j]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · by_cases hj1 : j.val = 1
      · simp [hj1]
      · simp [hj0, hj1, show ¬ j.val < 2 by omega]
  exact ⟨(equivOfMatrix c hc_nat).trans (equiv_ofMatrix_eq hmat)⟩

private lemma tk2Zero_splitsOver_abelianSocle (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    SplitsOverIdeal K (abelianSocle K (OfMatrix (tk2ZeroMatrix n K))) := by
  let B := OfMatrix (tk2ZeroMatrix n K)
  let : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2ZeroMatrix n K)
  let b := stdBasis (tk2ZeroMatrix n K); let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩; have h01 : z0 ≠ z1 := Fin.ne_of_val_ne Nat.zero_ne_one
  let v : B := b z0 - b z1; let u : B := b z0 + b z1
  obtain ⟨huz0, huz1, _, _⟩ := tk2Zero_u_props (K := K) hn
  have hv0 : v z0 = 1 := by
    dsimp only [B, v, b]; rw [ofMatrix_sub_apply]; simp [stdBasis_apply, h01]
  have hv1 : v z1 = -1 := by
    dsimp only [B, v, b]; rw [ofMatrix_sub_apply]; simp [stdBasis_apply, h01.symm]
  have hvv : v * v = 0 := by rw [tk2Zero_mul_eq hn v v, hv0, hv1]; simp
  let U : NonUnitalSubalgebra K B := spanSqZeroSubalg (K := K) v hvv
  have hu_mem_soc : u ∈ abelianSocle K B := tk2Zero_u_mem_abelianSocle hn
  have hge2_mem_soc : ∀ i : Fin n, 2 ≤ i.val → b i ∈ abelianSocle K B := fun i hi ↦ by
    rw [← oneDimAbelianSocle_eq_abelianSocle_of_isFamilyT (tk2Zero_isFamilyT hn)]
    refine annihilatorIdeal_le_oneDimAbelianSocle (K := K) (A := B) b (isNaturalBasis_stdBasis _) ?_
    rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
      annihilator_eq_span_mul_self_eq_zero K B b (isNaturalBasis_stdBasis _)]
    refine Submodule.subset_span ⟨i, funext fun j ↦ ?_, rfl⟩
    rw [stdBasis_mul_self, tk2ZeroMatrix_apply, tk2ZeroLam_apply]
    simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]; rfl
  refine ⟨U, isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxU, hxS⟩
    rcases Submodule.mem_span_singleton.mp (by simpa [U] using hxU) with ⟨c, rfl⟩
    have hmul0 : (c • v) * u = 0 := isAbelian_abelianSocle (c • v) hxS u hu_mem_soc
    have hprod : ((c • v) * u) z0 = (2 : K) * c := by
      rw [tk2Zero_mul_eq hn, ofMatrix_smul_apply, ofMatrix_add_apply,
        ofMatrix_smul_apply, ofMatrix_smul_apply, hv0, hv1]
      change (c * 1 * (u z0) - c * -1 * (u z1)) * (b z0 z0 + b z1 z0) = (2 : K) * c
      rw [show u z0 = 1 from huz0, show u z1 = 1 from huz1]
      dsimp only [B, b]; simp only [stdBasis_apply, ↓reduceIte, h01]; ring
    have hc0 : c = 0 := (mul_eq_zero.mp (by rw [← hprod, hmul0]; rfl)).resolve_left h2
    rw [hc0, zero_smul]; exact Submodule.zero_mem _
  · rw [codisjoint_iff, eq_top_iff, ← (stdBasis (tk2ZeroMatrix n K)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hv_mem : v ∈ U.toSubmodule := by
      rw [toSubmodule_spanSqZeroSubalg]; exact Submodule.subset_span rfl
    by_cases hi0 : i.val = 0
    · rw [show i = z0 from Fin.ext hi0, show b z0 = (2 : K)⁻¹ • v + (2 : K)⁻¹ • u by
        funext j; dsimp only [B, v, u]
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply, ofMatrix_sub_apply,
          ofMatrix_add_apply]; field_simp [h2]; ring]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (U.toSubmodule.smul_mem _ hv_mem))
        (Submodule.mem_sup_right ((abelianSocle K B).toSubmodule.smul_mem _ hu_mem_soc))
    · by_cases hi1 : i.val = 1
      · rw [show i = z1 from Fin.ext hi1, show b z1 = -((2 : K)⁻¹ • v) + (2 : K)⁻¹ • u by
          funext j; dsimp only [B, v, u]
          rw [ofMatrix_add_apply, ofMatrix_neg_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
            ofMatrix_sub_apply, ofMatrix_add_apply]; field_simp [h2]; ring]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (U.toSubmodule.neg_mem (U.toSubmodule.smul_mem _ hv_mem)))
          (Submodule.mem_sup_right ((abelianSocle K B).toSubmodule.smul_mem _ hu_mem_soc))
      · exact Submodule.mem_sup_right (hge2_mem_soc i (by omega))

private lemma exists_ideal_compl_of_le_abelianSocle [FiniteDimensional K A]
    {L : Ideal K A} (hL : L ≤ abelianSocle K A) :
    ∃ J : Ideal K A, J ≤ abelianSocle K A ∧ L ⊓ J = ⊥ ∧ L ⊔ J = abelianSocle K A := by
  let F : Set ℕ := (fun J : Ideal K A ↦ Module.finrank K J.toSubmodule) ''
    {J | J ≤ abelianSocle K A ∧ L ⊓ J = ⊥}
  have hFbd : BddAbove F := ⟨Module.finrank K A, fun _ ⟨J, _, heq⟩ ↦
    heq ▸ Submodule.finrank_le J.toSubmodule⟩
  obtain ⟨J, ⟨hJsoc, hLJ⟩, hJrank⟩ := Nat.sSup_mem (s := F) ⟨_, ⊥, ⟨bot_le, inf_bot_eq L⟩, rfl⟩ hFbd
  refine ⟨J, hJsoc, hLJ, le_antisymm (sup_le hL hJsoc) ?_⟩
  by_contra hnot
  have hnot_all : ¬ ∀ M : Ideal K A, IsMinimalAbelianIdeal K M → M ≤ L ⊔ J := fun hall ↦
    hnot (sSup_le hall)
  push Not at hnot_all; obtain ⟨M, ⟨hMab, hMat⟩, hM_not⟩ := hnot_all
  have hM_disj : M ⊓ (L ⊔ J) = ⊥ :=
    (hMat.le_iff.mp inf_le_left).resolve_right fun heq ↦ hM_not (heq ▸ inf_le_right)
  have hLJ' : L ⊓ (J ⊔ M) = ⊥ := by
    rw [← le_bot_iff]; intro u ⟨huL, huJM⟩
    rcases Submodule.mem_sup.mp huJM with ⟨j, hjJ, m, hmM, hu_eq⟩
    have hm0 : m = 0 := by
      have hm_in : m ∈ M ⊓ (L ⊔ J) := ⟨hmM, eq_sub_of_add_eq' hu_eq ▸
        sub_mem ((le_sup_left : L ≤ L ⊔ J) huL) ((le_sup_right : J ≤ L ⊔ J) hjJ)⟩
      rw [hM_disj] at hm_in; exact hm_in
    have hin : u ∈ L ⊓ J := ⟨huL, (by rw [← hu_eq, hm0, add_zero] : u = j) ▸ hjJ⟩
    rw [hLJ] at hin; exact hin
  have hrk_lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (show J ≤
    J ⊔ M from le_sup_left) fun heq ↦ hM_not (((show M ≤ J ⊔ M from le_sup_right).trans
      (show J ⊔ M ≤ J from heq.symm.le)).trans (show J ≤ L ⊔ J from le_sup_right)))
  have hrk_le : Module.finrank K (J ⊔ M).toSubmodule ≤ Module.finrank K J.toSubmodule := by
    dsimp only at hJrank; rw [hJrank]
    exact le_csSup hFbd ⟨J ⊔ M, ⟨sup_le hJsoc (le_sSup ⟨hMab, hMat⟩), hLJ'⟩, rfl⟩
  omega

private lemma frattini_eq_bot_of_splitsOver_abelianSocle [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hT : IsFamilyT K A) (hsplit : SplitsOverIdeal K (abelianSocle K A)) :
    frattiniSubalgebra K A = ⊥ ∧ frattiniIdeal K A = ⊥ := by
  obtain ⟨U, hcompl⟩ := hsplit
  have hsq_le : squareIdeal K A ≤ abelianSocle K A := by
    rw [← oneDimAbelianSocle_eq_abelianSocle_of_isFamilyT hT]
    exact le_sSup ⟨fun x hx y hy ↦ isAbelian_square_of_isFamilyT hT x
      (squareIdeal_def K A ▸ hx) y (squareIdeal_def K A ▸ hy),
      by rw [squareIdeal_def]; exact ((isFamilyT_iff K A).mp hT).2.2.2⟩
  obtain ⟨J, hJsoc, hLJ, hLJ_top⟩ := exists_ideal_compl_of_le_abelianSocle hsq_le
  let M₀ : Submodule K A := U.toSubmodule ⊔ J.toSubmodule
  let M : NonUnitalSubalgebra K A := M₀.toNonUnitalSubalgebra fun x y hx hy ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, j₁, hj₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, j₂, hj₂, rfl⟩
    rw [add_mul, mul_add, mul_add]
    exact Submodule.mem_sup.mpr ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, u₁ * j₂ + (j₁ * u₂ + j₁ * j₂),
      J.add_mem (J.mul_mem_left u₁ hj₂)
        (J.add_mem (J.mul_mem_right hj₁ u₂) (J.mul_mem_right hj₁ j₂)), by simp [add_assoc]⟩
  have hML_compl : IsCompl M₀ (squareIdeal K A).toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxM hxL ↦ ?_, ?_⟩
    · rcases Submodule.mem_sup.mp hxM with ⟨u, huU, j, hjJ, rfl⟩
      have hu_soc : u ∈ (abelianSocle K A).toSubmodule := (add_sub_cancel_right u j) ▸
        (abelianSocle K A).toSubmodule.sub_mem (hsq_le hxL) (hJsoc hjJ)
      have hu0 : u = 0 := (Submodule.mem_bot K).mp (hcompl.disjoint.le_bot ⟨huU, hu_soc⟩)
      rw [hu0, zero_add] at hxL ⊢
      have hin : j ∈ squareIdeal K A ⊓ J := ⟨hxL, hjJ⟩; rw [hLJ] at hin; exact hin
    · rw [codisjoint_iff, eq_top_iff, ← hcompl.sup_eq_top]
      refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [show (abelianSocle K A).toSubmodule = (squareIdeal K A).toSubmodule ⊔ J.toSubmodule by
        rw [← hLJ_top, Ideal.toSubmodule_sup], sup_comm]
      exact sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hM_max : IsMaximalSubalgebra M := isMaximalSubalgebra_of_codim_one
    ((Submodule.quotientEquivOfIsCompl M₀ (squareIdeal K A).toSubmodule hML_compl).finrank_eq.trans
      (by rw [squareIdeal_def]; exact ((isFamilyT_iff K A).mp hT).2.2.2))
  have hF_bot : frattiniSubalgebra K A = ⊥ := NonUnitalSubalgebra.toSubmodule_injective <| by
    rw [NonUnitalAlgebra.toSubmodule_bot, ← le_bot_iff, ← hML_compl.inf_eq_bot]
    exact le_inf (frattiniSubalgebra_le_of_isMaximal hM_max)
      (squareIdeal_def K A ▸ frattiniSubalgebra_le_squareSubmodule)
  exact ⟨hF_bot, Ideal.toSubmodule_injective (by
    rw [Ideal.toSubmodule_bot, ← le_bot_iff, ← NonUnitalAlgebra.toSubmodule_bot, ← hF_bot]
    exact frattiniIdeal_toNonUnitalSubalgebra_le K A)⟩

private lemma ideal_mul_le_frattini_of_isNilpotent [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] {N J : Ideal K A} (hN : NonAssocAlgebra.IsNilpotent K N)
    (hJ : J.toSubmodule = mulSubmodule K N.toSubmodule N.toSubmodule) :
    J.toNonUnitalSubalgebra ≤ frattiniSubalgebra K A ∧ J ≤ frattiniIdeal K A := by
  have hFN : (frattiniSubalgebra K N).toSubmodule = squareSubmodule K N :=
    frattiniSubalgebra_eq_squareSubmodule_of_isNilpotent hN
  refine lem_frat1 N.toNonUnitalSubalgebra J fun z hz ↦ ?_
  have hz_mul : z ∈ mulSubmodule K N.toSubmodule N.toSubmodule := hJ ▸ hz
  rw [← map_squareSubmodule_eq_mulSubmodule N, Submodule.mem_map] at hz_mul
  obtain ⟨w, hw_sq, hwz⟩ := hz_mul
  exact NonUnitalSubalgebra.mem_map.mpr
    ⟨w, show w ∈ (frattiniSubalgebra K N).toSubmodule from hFN ▸ hw_sq, hwz⟩

private lemma exists_nilradical_mul_ne_zero_ofMatrix {n k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ n)
    (lam : Fin n → K) (hsum : ∑ j : Fin k, lam (Fin.castLE hk j) = 0)
    (hpos : ∀ j : Fin k, lam (Fin.castLE hk j) ≠ 0)
    (hne2 : Module.finrank K
      (OfMatrix (tkMatrix k lam) ⧸ (annihilatorIdeal K (OfMatrix (tkMatrix k lam))).toSubmodule) ≠
      2) :
    ∃ x ∈ nilradical K (OfMatrix (tkMatrix k lam)),
      ∃ y ∈ nilradical K (OfMatrix (tkMatrix k lam)), x * y ≠ 0 := by
  classical
  let B := OfMatrix (tkMatrix k lam); let b := stdBasis (ι := Fin n) (R := K) (tkMatrix k lam)
  let u : B := ∑ r : Fin n, if r.val < k then b r else 0
  have hu0 : u ≠ 0 := tkMatrix_u_ne_zero (by omega) hk lam
  let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hlam0 : lam z0 ≠ 0 := hpos ⟨0, by omega⟩; have hlam1 : lam z1 ≠ 0 := hpos ⟨1, by omega⟩
  have hnil_eq : (nilradical K B).toSubmodule = tkNilradicalSubmodule k hk lam :=
    (th_nilrad_dim1_ofMatrix k hk2 hk lam hsum hpos).2.1
  have hsp := tkNilradicalSubmodule_eq_span k (by omega) hk lam hlam0
  by_cases hk3 : 3 ≤ k
  · let z2 : Fin n := ⟨2, by omega⟩; have hlam2 : lam z2 ≠ 0 := hpos ⟨2, by omega⟩
    have h02 : z0 ≠ z2 := Fin.ne_of_val_ne (by dsimp [z0, z2]; omega)
    have h12 : z1 ≠ z2 := Fin.ne_of_val_ne (by dsimp [z1, z2]; omega)
    let x : B := lam z1 • b z0 - lam z0 • b z1; let y : B := lam z2 • b z0 - lam z0 • b z2
    have hxy_eq : x * y = (lam z1 * lam z2 * lam z0) • u := by
      dsimp only [x, y]
      rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, (isNaturalBasis_stdBasis _).comm (b z0) (b z2),
        isNaturalBasis_stdBasis _ z2 z0 h02.symm, isNaturalBasis_stdBasis _ z1 z0 h01.symm,
        isNaturalBasis_stdBasis _ z1 z2 h12, smul_zero, smul_zero, smul_zero, sub_zero, sub_zero,
        stdBasis_mul_self_tkMatrix, smul_smul, sub_zero]
    exact ⟨x, show x ∈ (nilradical K B).toSubmodule by
        rw [hnil_eq, hsp]; exact Submodule.subset_span (Or.inl ⟨z1, le_rfl, hk2, rfl⟩),
      y, show y ∈ (nilradical K B).toSubmodule by
        rw [hnil_eq, hsp]; exact Submodule.subset_span (Or.inl ⟨z2, by dsimp only [z2]; omega, hk3,
          rfl⟩),
      hxy_eq ▸ smul_ne_zero (mul_ne_zero (mul_ne_zero hlam1 hlam2) hlam0) hu0⟩
  · have hk_eq : k = 2 := by omega
    subst hk_eq
    have hcard_ne2 : (Finset.univ.filter fun j : Fin n ↦ lam j ≠ 0).card ≠ 2 := by
      rwa [← finrank_quotient_annihilator_ofMatrix_tkMatrix hk2 hk lam]
    have hex_ge2 : ∃ j : Fin n, 2 ≤ j.val ∧ lam j ≠ 0 := by
      by_contra hnot; push Not at hnot
      have hset : Finset.univ.filter (fun j : Fin n ↦ lam j ≠ 0) = ({z0, z1} : Finset (Fin n)) :=
        Finset.Subset.antisymm
          (fun j hj ↦ by
            have hjlt : j.val < 2 := by
              by_contra h2; exact (Finset.mem_filter.mp hj).2 (hnot j (by omega))
            rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
            · rw [show j = z0 from Fin.ext h0]; exact Finset.mem_insert_self z0 _
            · rw [show j = z1 from Fin.ext h1]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z1))
          (fun j hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩)
      exact hcard_ne2 (by rw [hset, Finset.card_pair h01])
    obtain ⟨j, hj2, hlamj⟩ := hex_ge2
    have hbj_nil : b j ∈ nilradical K B := by
      change b j ∈ (nilradical K B).toSubmodule; rw [hnil_eq, hsp]
      exact Submodule.subset_span (Or.inr ⟨j, hj2, rfl⟩)
    exact ⟨b j, hbj_nil, b j, hbj_nil,
      by rw [stdBasis_mul_self_tkMatrix]; exact smul_ne_zero hlamj hu0⟩

private lemma codim_annihilator_congr [IsScalarTower K A A] [SMulCommClass K A A]
    {B : Type*} [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) =
      Module.finrank K (B ⧸ (annihilatorIdeal K B).toSubmodule) := by
  let eL : A ≃ₗ[K] B := toLinearEquiv e
  have hann : (annihilatorIdeal K A).toSubmodule.map eL.toLinearMap =
      (annihilatorIdeal K B).toSubmodule := by
    ext y; obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Submodule.mem_map, toSubmodule_annihilatorIdeal, mem_annihilator_iff,
      LinearEquiv.coe_coe]
    refine ⟨fun ⟨x', hx', hxx'⟩ b ↦ ?_, fun hx ↦ ⟨x, fun a ↦ ?_, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := e.surjective b
      have hx'eq : x' = x := e.injective hxx'; subst hx'eq
      change e x' * e a = 0 ∧ e a * e x' = 0
      rw [← map_mul e, ← map_mul e, (hx' a).1, (hx' a).2, map_zero]; exact ⟨rfl, rfl⟩
    · have h1 := (hx (e a)).1; have h2 := (hx (e a)).2
      change e x * e a = 0 at h1; change e a * e x = 0 at h2; rw [← map_mul e] at h1 h2
      exact ⟨e.injective (h1.trans (map_zero e).symm), e.injective (h2.trans (map_zero e).symm)⟩
  exact (Submodule.Quotient.equiv _ _ eL hann).finrank_eq

private lemma exists_nilradical_mul_ne_zero_of_ne_two [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hT : IsFamilyT K A)
    (hne2 : Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) ≠ 2) :
    ∃ x ∈ nilradical K A, ∃ y ∈ nilradical K A, x * y ≠ 0 := by
  obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters hT
  obtain ⟨x, hx, y, hy, hxy0⟩ := exists_nilradical_mul_ne_zero_ofMatrix hk2 hk lam hsum hpos
    (by rwa [← codim_annihilator_congr e])
  have hmap : (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap =
      (nilradical K (OfMatrix (tkMatrix k lam))).toSubmodule := by
    rw [← nilradical_map e (th_nilrad_dim1 hT)]; rfl
  have hx' : x ∈ (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap := hmap ▸ hx
  have hy' : y ∈ (nilradical K A).toSubmodule.map (toLinearEquiv e).toLinearMap := hmap ▸ hy
  rcases Submodule.mem_map.mp hx' with ⟨a, ha, hax⟩
  rcases Submodule.mem_map.mp hy' with ⟨c, hc, hcy⟩
  refine ⟨a, ha, c, hc, fun h0 ↦ hxy0 ?_⟩
  have h1 : e (a * c) = e 0 := congrArg e h0
  rw [map_mul e, show e a = x from hax, show e c = y from hcy, map_zero] at h1; exact h1

/-- For a finite-dimensional evolution algebra `A ∈ 𝒯_K` whose annihilator does not have
codimension `2`, the Frattini subalgebra, Frattini ideal, and square of the nilradical all
coincide with `A²`. -/
theorem th_nilrad_abelian_otherwise [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hT : IsFamilyT K A)
    (hne2 : Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) ≠ 2) :
    (frattiniSubalgebra K A).toSubmodule = squareSubmodule K A ∧
      frattiniIdeal K A = squareIdeal K A ∧
      mulSubmodule K (nilradical K A).toSubmodule (nilradical K A).toSubmodule =
        squareSubmodule K A := by
  obtain ⟨x, hxA, y, hyA, hmulA_ne0⟩ := exists_nilradical_mul_ne_zero_of_ne_two hT hne2
  let N := nilradical K A
  have hsq1 : Module.finrank K (squareSubmodule K A) = 1 := ((isFamilyT_iff K A).mp hT).2.2.2
  have hmul_eq_sq : mulSubmodule K N.toSubmodule N.toSubmodule = squareSubmodule K A := by
    refine Submodule.eq_of_le_of_finrank_le
      (mulSubmodule_le_iff.mpr fun a _ b _ ↦ mul_mem_squareSubmodule a b) ?_
    rw [hsq1, ← finrank_span_singleton (K := K) hmulA_ne0]
    exact Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mul_mem_mulSubmodule hxA hyA)))
  have hfrat1 := ideal_mul_le_frattini_of_isNilpotent
    ((isMaximalNilpotentIdeal_iff K A N).mp
      (isMaximalNilpotentIdeal_nilradical (th_nilrad_dim1 hT))).1
    ((squareIdeal_def K A).trans hmul_eq_sq.symm)
  have hF_eq : (frattiniSubalgebra K A).toSubmodule = squareSubmodule K A :=
    le_antisymm frattiniSubalgebra_le_squareSubmodule (by rw [← squareIdeal_def]; exact hfrat1.1)
  have hphi_eq : frattiniIdeal K A = squareIdeal K A :=
    le_antisymm (fun z hz ↦ by
      rw [mem_squareIdeal_iff, ← hF_eq]; exact frattiniIdeal_toNonUnitalSubalgebra_le K A hz)
      hfrat1.2
  exact ⟨hF_eq, hphi_eq, hmul_eq_sq⟩

/-- For a finite-dimensional evolution algebra `A ∈ 𝒯_K` over a field `K` with `(2 : K) ≠ 0`,
the following are equivalent:
1. `codim(ann(A)) = 2`;
2. `A` is isomorphic to `ℰ_2(1, -1, 0, ..., 0)`;
3. `A` splits over its abelian socle `Asoc(A)`;
4. `F(A) = ⊥ ∧ φ(A) = ⊥`;
5. `nil(A)` is abelian. -/
theorem th_nilrad_abelian [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hT : IsFamilyT K A) (h2 : (2 : K) ≠ 0) :
    List.TFAE
      [ Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) = 2,
        ∃ (n : ℕ), 2 ≤ n ∧ Nonempty (A ≃ₙₐ[K] OfMatrix (tk2ZeroMatrix n K)),
        SplitsOverIdeal K (abelianSocle K A),
        frattiniSubalgebra K A = ⊥ ∧ frattiniIdeal K A = ⊥,
        ∀ x ∈ nilradical K A, ∀ y ∈ nilradical K A, x * y = 0 ] := by
  tfae_have 1 → 2 := by
    intro hcod
    obtain ⟨n, k, hk2, hk, lam, hsum, hpos, ⟨e⟩⟩ := prop_T_parameters hT
    obtain ⟨e'⟩ := tkMatrix_eq_tk2Zero_of_codim_two hk2 hk lam hsum hpos
      (by rwa [← codim_annihilator_congr e])
    exact ⟨n, by omega, ⟨e.trans e'⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨n, hn, ⟨e⟩⟩
    have hsplit_B : SplitsOverIdeal K (abelianSocle K (OfMatrix (tk2ZeroMatrix n K))) :=
      tk2Zero_splitsOver_abelianSocle h2 hn
    rw [← abelianSocle_mapOfSurjective e] at hsplit_B
    exact (splitsOverIdeal_congr e (abelianSocle K A)).mpr hsplit_B
  tfae_have 3 → 4 := frattini_eq_bot_of_splitsOver_abelianSocle hT
  tfae_have 4 → 5 := by
    rintro ⟨_, hphi⟩
    let N := nilradical K A
    by_cases hmul_bot : mulSubmodule K N.toSubmodule N.toSubmodule = ⊥
    · exact fun x hx y hy ↦ (Submodule.mem_bot K).mp (hmul_bot ▸ mul_mem_mulSubmodule hx hy)
    · exfalso
      have hsq1 : Module.finrank K (squareSubmodule K A) = 1 := ((isFamilyT_iff K A).mp hT).2.2.2
      have hmul_eq : mulSubmodule K N.toSubmodule N.toSubmodule = squareSubmodule K A :=
        Submodule.eq_of_le_of_finrank_le
          (mulSubmodule_le_iff.mpr fun x _ y _ ↦ mul_mem_squareSubmodule x y)
          (by have h1 := Submodule.one_le_finrank_iff.mpr hmul_bot; rw [hsq1]; omega)
      have hsq_le_phi := (ideal_mul_le_frattini_of_isNilpotent
        ((isMaximalNilpotentIdeal_iff K A N).mp
          (isMaximalNilpotentIdeal_nilradical (th_nilrad_dim1 hT))).1
        ((squareIdeal_def K A).trans hmul_eq.symm)).2
      rw [hphi, le_bot_iff] at hsq_le_phi
      have hsq_bot : squareSubmodule K A = ⊥ := by
        rw [← squareIdeal_def, hsq_le_phi, Ideal.toSubmodule_bot]
      rw [hsq_bot, finrank_bot] at hsq1; omega
  tfae_have 5 → 1 := by
    intro hnil_ab; by_contra hne2
    obtain ⟨x, hxA, y, hyA, hmul0⟩ := exists_nilradical_mul_ne_zero_of_ne_two hT hne2
    exact hmul0 (hnil_ab x hxA y hyA)
  tfae_finish

end FrattiniCharacterization

/-! ### 3. Basic nilradical of `φ`-free evolution algebras -/

section PhiFreeBasicNilradical

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- For any finite-dimensional `φ`-free evolution algebra `A`, its basic nilradical coincides
with its annihilator `bnil(A) = ann(A)`. -/
theorem th_phi_free1_basic [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A)
    (hphi : IsPhiFree K A) : basicNilradical K A = annihilatorIdeal K A := by
  obtain ⟨ι, b, hb⟩ := hEvo
  have hann_le : annihilatorIdeal K A ≤ basicNilradical K A :=
    le_basicNilradical_of_isBasic_of_isNilpotent b hb (isBasicIdeal_annihilatorIdeal b hb)
      ⟨2, by omega, by
        rw [lowerPower_two, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
        intro x _ y _; rw [Submodule.mem_bot]
        exact Subtype.ext ((mem_annihilatorIdeal_iff K A).mp x.2 y.1).1⟩
  refine le_antisymm ?_ hann_le
  let B := basicNilradical K A
  have hB_sq_ideal : IsTwoSidedIdealSubmodule K (mulSubmodule K B.toSubmodule B.toSubmodule) :=
    basicNilradical_square_isTwoSidedIdeal ⟨ι, b, hb⟩
  let B2 : Ideal K A :=
    Ideal.ofMulMem (mulSubmodule K B.toSubmodule B.toSubmodule) hB_sq_ideal.1 hB_sq_ideal.2
  have hB2_le_phi : B2 ≤ frattiniIdeal K A :=
    (ideal_mul_le_frattini_of_isNilpotent isNilpotent_basicNilradical
      (Ideal.toSubmodule_ofMulMem _ _ _)).2
  rw [(isPhiFree_iff K A).mp hphi, le_bot_iff] at hB2_le_phi
  have hB_ab : ∀ x ∈ B, ∀ y ∈ B, x * y = 0 := fun x hx y hy ↦ by
    have hmem : x * y ∈ B2 := mul_mem_mulSubmodule hx hy
    rw [hB2_le_phi] at hmem; exact hmem
  obtain ⟨S, hS⟩ :=
    (isBasicIdeal_iff_eq_span_image b hb B).mp (isBasicIdeal_basicNilradical b hb)
  change B.toSubmodule ≤ (annihilatorIdeal K A).toSubmodule
  rw [hS, toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
    Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  have hbi_B : b i ∈ B := by
    change b i ∈ B.toSubmodule; rw [hS]; exact Submodule.subset_span ⟨i, hi, rfl⟩
  exact Submodule.subset_span ⟨i, hB_ab (b i) hbi_B (b i) hbi_B, rfl⟩

end PhiFreeBasicNilradical

end Papers.arxiv_2507_01935
