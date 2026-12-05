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

public import Papers.arxiv_2507_01935.SupersolvableNilradical

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Frattini Theory of Evolution Algebras

Formalization of the main Frattini theorems in Section 4 (`th:phi-free1`, `prop:snil_ab`, and
`th:equiv_frat`) of Manuel Ladra and Andrés Pérez-Rodríguez, *A Frattini theory for evolution
algebras*, `arXiv:2507.01935v1`, together with the direct-product splitting corollary
`equiv_pi_tk2_prod_ann_of_split`. All results are proved under standard Lean axioms.

## Main declarations

- **Theorem `th:phi-free1`**: `th_phi_free1` (both `bnil(E) = ann(E)` and `snil(E) = Asoc₁(E)`
  when `snil(E)²` is an ideal of a `φ`-free evolution algebra).
- **Proposition `prop:snil_ab`**: `prop_snil_ab` (`snil(E) = Asoc₁(E)` iff `snil(E)² = 0` and
  `snil(E) = N¹(E)`).
- **Direct-product splitting corollary**: `equiv_pi_tk2_prod_ann_of_split`.
- **Theorem `th:equiv_frat`**: `th_equiv_frat` (four-way equivalence under
  `supp(snil(E)) = supp(E)`).

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  -  (L539–563): `th_phi_free1`.
  -  (L567–576): `prop_snil_ab`.
  -  (L615–663): `th_equiv_frat`, `equiv_pi_tk2_prod_ann_of_split`.

## Formalization Notes

None in these results.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Theorem `th:phi-free1` -/

section PhiFreeOne

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma map_squareSubmodule_eq_mulSubmodule (I : Ideal K A) :
    (squareSubmodule K I).map (Ideal.homToLinearMap I.subtype) =
      mulSubmodule K I.toSubmodule I.toSubmodule :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr <| squareSubmodule_def K I ▸ mulSubmodule_le_iff.mpr
      fun x _ y _ ↦ mul_mem_mulSubmodule x.2 y.2)
    (mulSubmodule_le_iff.mpr fun x hx y hy ↦
      Submodule.mem_map.mpr ⟨⟨x, hx⟩ * ⟨y, hy⟩, mul_mem_squareSubmodule _ _, rfl⟩)

variable [IsScalarTower K A A] [SMulCommClass K A A]

private lemma ideal_mul_le_frattini_of_isNilpotent [FiniteDimensional K A] {N J : Ideal K A}
    (hN : NonAssocAlgebra.IsNilpotent K N)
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

/-- **Theorem `th:phi-free1`** (`frattini_evolution.tex:539-563`): in a finite-dimensional
`φ`-free evolution algebra `A`, (i) `bnil(A) = ann(A)`, and (ii) if `snil(A)²` is a two-sided
ideal of `A`, then `snil(A) = Asoc₁(A)`. -/
theorem th_phi_free1 [FiniteDimensional K A] (hEvo : IsEvolutionAlgebra K A)
    (hphi : IsPhiFree K A) :
    basicNilradical K A = annihilatorIdeal K A ∧
      (IsTwoSidedIdealSubmodule K
          (mulSubmodule K (supersolvableNilradical K A).toSubmodule
            (supersolvableNilradical K A).toSubmodule) →
        supersolvableNilradical K A = oneDimAbelianSocle K A) := by
  refine ⟨th_phi_free1_basic hEvo hphi, fun hsq_ideal ↦ ?_⟩
  let S := supersolvableNilradical K A
  let S2 : Ideal K A := Ideal.ofMulMem
    (mulSubmodule K S.toSubmodule S.toSubmodule) hsq_ideal.1 hsq_ideal.2
  have hS2_le_phi : S2 ≤ frattiniIdeal K A :=
    (ideal_mul_le_frattini_of_isNilpotent (isNilpotent_supersolvableNilradical hEvo)
      (Ideal.toSubmodule_ofMulMem _ _ _)).2
  rw [(isPhiFree_iff K A).mp hphi, le_bot_iff] at hS2_le_phi
  have hS_ab : ∀ x ∈ S, ∀ y ∈ S, x * y = 0 := fun x hx y hy ↦ by
    have hmem : x * y ∈ S2 := mul_mem_mulSubmodule hx hy
    rw [hS2_le_phi] at hmem; exact hmem
  obtain ⟨U, hcompl⟩ := lem_frat2 (oneDimAbelianSocle K A) isAbelian_oneDimAbelianSocle
    (by rw [(isPhiFree_iff K A).mp hphi, bot_inf_eq])
  let J₀ : Submodule K A := U.toSubmodule ⊓ S.toSubmodule
  have hJ_ideal : IsTwoSidedIdealSubmodule K J₀ := by
    have hasoc_le : oneDimAbelianSocle K A ≤ S := oneDimAbelianSocle_le_supersolvableNilradical
    refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
    · rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : a ∈ _) with
        ⟨u, huU, v, hvA, rfl⟩
      rw [add_mul, hS_ab v (hasoc_le hvA) x hx.2, add_zero]
      exact ⟨U.mul_mem huU hx.1, S.mul_mem_left u hx.2⟩
    · rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : a ∈ _) with
        ⟨u, huU, v, hvA, rfl⟩
      rw [mul_add, hS_ab x hx.2 v (hasoc_le hvA), add_zero]
      exact ⟨U.mul_mem hx.1 huU, S.mul_mem_right hx.2 u⟩
  let J : Ideal K A := Ideal.ofMulMem J₀ hJ_ideal.1 hJ_ideal.2
  have hJ_toSub : J.toSubmodule = J₀ := Ideal.toSubmodule_ofMulMem _ _ _
  have hJ_bot : J = ⊥ := by
    by_contra hne
    have hJ_rel : IsRelativeSupersolvable K J :=
      (isRelativeSupersolvable_supersolvableNilradical hEvo).of_le fun x hx ↦
        (show x ∈ J₀ from hJ_toSub ▸ hx).2
    obtain ⟨L, hLJ, hLdim⟩ := hJ_rel.exists_oneDim_ideal hne
    have hLab : ∀ x ∈ L, ∀ y ∈ L, x * y = 0 := fun x hx y hy ↦
      hS_ab x (show x ∈ J₀ from hJ_toSub ▸ hLJ hx).2 y (show y ∈ J₀ from hJ_toSub ▸ hLJ hy).2
    have hL_bot : L.toSubmodule ≤ ⊥ := hcompl.inf_eq_bot ▸ le_inf
      (fun x hx ↦ (show x ∈ J₀ from hJ_toSub ▸ hLJ hx).1)
      (le_sSup ⟨hLab, hLdim⟩ : L ≤ oneDimAbelianSocle K A)
    have h0 : Module.finrank K L.toSubmodule = 0 := by rw [le_bot_iff.mp hL_bot, finrank_bot]
    omega
  refine le_antisymm (fun x hxS ↦ ?_) oneDimAbelianSocle_le_supersolvableNilradical
  rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ _) with
    ⟨u, huU, v, hvA, rfl⟩
  have huJ : u ∈ J := by
    rw [← Ideal.mem_toSubmodule, hJ_toSub]
    have huS : u ∈ S := by
      simpa only [add_sub_cancel_right] using
        sub_mem hxS (oneDimAbelianSocle_le_supersolvableNilradical hvA)
    exact ⟨huU, huS⟩
  rw [hJ_bot, NonAssocAlgebra.Ideal.mem_bot] at huJ
  rw [huJ, zero_add]; exact hvA

end PhiFreeOne

/-! ### 2. Proposition `prop:snil_ab` -/

section PropSnilAb

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private lemma nilradical_eq_square_sup_ann_of_codim_two [FiniteDimensional K A]
    (hT : IsFamilyT K A)
    (hcod : Module.finrank K (A ⧸ (annihilatorIdeal K A).toSubmodule) = 2) :
    nilradical K A = squareIdeal K A ⊔ annihilatorIdeal K A := by
  have hsq_le : squareIdeal K A ≤ nilradical K A :=
    lem_lem1 hT (isMaximalNilpotentIdeal_nilradical (th_nilrad_dim1 hT))
  have hann_le : annihilatorIdeal K A ≤ nilradical K A := fun x hx ↦ by
    rw [← Ideal.mem_toSubmodule, ← lem_annvsnilrad hT, mem_annOfSquareSubmodule_iff]
    exact fun y _ ↦ (mem_annihilatorIdeal_iff K A).mp hx y
  have hsq1 : Module.finrank K (squareIdeal K A).toSubmodule = 1 := by
    rw [squareIdeal_def]; exact ((isFamilyT_iff K A).mp hT).2.2.2
  have hdisj : (squareIdeal K A).toSubmodule ⊓ (annihilatorIdeal K A).toSubmodule = ⊥ := by
    by_contra hne
    have hinf_pos : 1 ≤ Module.finrank K
        ((squareIdeal K A).toSubmodule ⊓ (annihilatorIdeal K A).toSubmodule : Submodule K A) :=
      Submodule.one_le_finrank_iff.mpr hne
    have hinf_eq : (squareIdeal K A).toSubmodule ⊓ (annihilatorIdeal K A).toSubmodule =
        (squareIdeal K A).toSubmodule :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    have hsq_ann : squareIdeal K A ≤ annihilatorIdeal K A := fun x hx ↦
      (hinf_eq.symm ▸ (show x ∈ (squareIdeal K A).toSubmodule from hx)).2
    have hnilp : NonAssocAlgebra.IsNilpotent K A := by
      refine ⟨3, by omega, ?_⟩
      rw [lowerPower_eq_iSup K A (by omega), eq_bot_iff]
      refine iSup₂_le fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
      · rw [show 3 - 1 = 2 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
        intro a _ x hx
        rw [((mem_annihilatorIdeal_iff K A).mp (hsq_ann (mem_squareIdeal_iff.mpr hx)) a).2,
          Submodule.mem_bot]
      · rw [show 3 - 2 = 1 by rfl, lowerPower_two, lowerPower_one, mulSubmodule_le_iff]
        intro x hx a _
        rw [((mem_annihilatorIdeal_iff K A).mp (hsq_ann (mem_squareIdeal_iff.mpr hx)) a).1,
          Submodule.mem_bot]
    exact ((isFamilyT_iff K A).mp hT).2.2.1 hnilp
  have hfin_ann := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K A).toSubmodule
  have hfin_nil := Submodule.finrank_quotient_add_finrank (nilradical K A).toSubmodule
  have hcod_nil := finrank_quotient_nilradical_of_isFamilyT hT
  have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq
    (squareIdeal K A).toSubmodule (annihilatorIdeal K A).toSubmodule
  rw [hdisj, finrank_bot, add_zero, hsq1] at hfin_sup
  refine Ideal.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Ideal.toSubmodule_sup]; exact sup_le hsq_le hann_le
  · rw [Ideal.toSubmodule_sup]; omega

private lemma mapBasicSubideal_annihilator_le (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {I : Ideal K A} (hIb : IsBasicIdeal b I) :
    mapBasicSubideal b hb hIb (annihilatorIdeal K I) ≤ annihilatorIdeal K A := by
  obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hIb
  intro x hx
  rcases (mem_mapBasicSubideal_iff b hb hIb _).mp hx with ⟨y, hy_ann, rfl⟩
  rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
    mem_annihilator_iff_support_subset K A b hb]
  intro i hi
  have hiS : i ∈ S := (mem_span_image_iff_support_subset b S y.1).mp (hS ▸ y.2) hi
  have hbiI : b i ∈ I := by
    rw [← Ideal.mem_toSubmodule, hS]; exact Submodule.subset_span ⟨i, hiS, rfl⟩
  have hmul0 : y.1 * b i = 0 :=
    congrArg Subtype.val ((mem_annihilatorIdeal_iff K I).mp hy_ann ⟨b i, hbiI⟩).1
  rw [hb.mul_basis_eq_smul_mul_self] at hmul0
  exact (smul_eq_zero.mp hmul0).resolve_left (mem_support_iff.mp hi)

private lemma mapBasicSubideal_nilradical_le_asoc1_of_codim_two [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {I : Ideal K A}
    (hIb : IsBasicIdeal b I) (hIT : IsFamilyT K I)
    (hcod : Module.finrank K (I ⧸ (annihilatorIdeal K I).toSubmodule) = 2) :
    mapBasicSubideal b hb hIb (nilradical K I) ≤ oneDimAbelianSocle K A := by
  have : FiniteDimensional K I := inferInstanceAs (FiniteDimensional K I.toSubmodule)
  rw [nilradical_eq_square_sup_ann_of_codim_two hIT hcod]
  intro x hx
  rcases (mem_mapBasicSubideal_iff b hb hIb _).mp hx with ⟨y, hy, rfl⟩
  change y ∈ (squareIdeal K I).toSubmodule ⊔ (annihilatorIdeal K I).toSubmodule at hy
  rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  have h1 : (y₁ : A) ∈ oneDimAbelianSocle K A := by
    rw [eq_def_asoc1 b hb]
    have hle : basicSquareIdeal b hb I hIb ≤
        (⨆ (J : Ideal K A) (hJ : IsBasicIdeal b J ∧ IsFamilyT K J),
          basicSquareIdeal b hb J hJ.1) ⊔ annihilatorIdeal K A :=
      le_trans (le_iSup₂ (f := fun (J : Ideal K A) (hJ : IsBasicIdeal b J ∧ IsFamilyT K J) ↦
        basicSquareIdeal b hb J hJ.1) I ⟨hIb, hIT⟩) le_sup_left
    exact hle (by
      rw [← Ideal.mem_toSubmodule, toSubmodule_basicSquareIdeal]
      exact Submodule.mem_map.mpr ⟨y₁, hy₁, rfl⟩)
  have h2 : (y₂ : A) ∈ oneDimAbelianSocle K A := by
    have hle : annihilatorIdeal K A ≤ oneDimAbelianSocle K A := by
      rw [eq_def_asoc1 b hb]; exact le_sup_right
    exact hle (mapBasicSubideal_annihilator_le b hb hIb
      ((mem_mapBasicSubideal_iff b hb hIb _).mpr ⟨y₂, hy₂, rfl⟩))
  exact (oneDimAbelianSocle K A).add_mem h1 h2

/-- **Proposition `prop:snil_ab`** (`frattini_evolution.tex:567-576`): in a finite-dimensional
evolution algebra `A` over a field with `(2 : K) ≠ 0`, `snil(A) = Asoc₁(A)` holds if and only if
`snil(A)` is abelian and `snil(A) = N¹(A)`. -/
theorem prop_snil_ab [FiniteDimensional K A] (h2 : (2 : K) ≠ 0)
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    supersolvableNilradical K A = oneDimAbelianSocle K A ↔
      (∀ x ∈ supersolvableNilradical K A, ∀ y ∈ supersolvableNilradical K A, x * y = 0) ∧
        supersolvableNilradical K A = supersolvableSeries b 1 := by
  have : Finite ι := Module.Finite.finite_basis b
  constructor
  · intro hEq
    refine ⟨fun x hx y hy ↦ isAbelian_oneDimAbelianSocle x (hEq ▸ hx) y (hEq ▸ hy), ?_⟩
    exact le_antisymm (hEq ▸ oneDimAbelianSocle_le_supersolvableSeries_one b hb)
      (supersolvableSeries_le_supersolvableNilradical b hb 1)
  · rintro ⟨hab, hN1⟩
    refine le_antisymm ?_ oneDimAbelianSocle_le_supersolvableNilradical
    rw [hN1, eq_def_n1_repaired b hb]
    refine sup_le (iSup₂_le fun I ⟨hIb, hIT, hsupp⟩ ↦ ?_) ?_
    · have : FiniteDimensional K I := inferInstanceAs (FiniteDimensional K I.toSubmodule)
      have hle_snil : mapBasicSubideal b hb hIb (nilradical K I) ≤ supersolvableNilradical K A := by
        rw [hN1, eq_def_n1_repaired b hb]
        exact le_trans (le_iSup₂ (f := fun (J : Ideal K A)
          (hJ : IsBasicIdeal b J ∧ IsFamilyT K J ∧
            submoduleSupport b J.toSubmodule =
              submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype))) ↦
            mapBasicSubideal b hb hJ.1 (nilradical K J)) I ⟨hIb, hIT, hsupp⟩) le_sup_left
      have hnil_ab : ∀ x ∈ nilradical K I, ∀ y ∈ nilradical K I, x * y = 0 := fun x hx y hy ↦
        Subtype.ext <| hab x.1
          (hle_snil ((mem_mapBasicSubideal_iff b hb hIb _).mpr ⟨x, hx, rfl⟩))
          y.1 (hle_snil ((mem_mapBasicSubideal_iff b hb hIb _).mpr ⟨y, hy, rfl⟩))
      have hcod : Module.finrank K (I ⧸ (annihilatorIdeal K I).toSubmodule) = 2 :=
        ((th_nilrad_abelian hIT h2).out 5 1).mp hnil_ab
      exact mapBasicSubideal_nilradical_le_asoc1_of_codim_two b hb hIb hIT hcod
    · rw [eq_def_asoc1 b hb]; exact le_sup_right

end PropSnilAb

/-! ### 3. Direct-product splitting and `φ`-freeness of `Fin m → E_2(1, -1)` -/

section ProductSplittingAndPhiFree

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- If `A` splits as `Ksub ⊕ ann(A)` with `Ksub ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K))`, then
`A` is isomorphic as a non-unital `K`-algebra to `(Fin m → OfMatrix (tk2Matrix K)) × ann(A)`. -/
theorem equiv_pi_tk2_prod_ann_of_split {Ksub : NonUnitalSubalgebra K A} {m : ℕ}
    (hcompl : IsCompl Ksub.toSubmodule (annihilatorIdeal K A).toSubmodule)
    (he : Nonempty (Ksub ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K)))) :
    Nonempty (A ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K)) × (annihilatorIdeal K A)) := by
  obtain ⟨eK⟩ := he
  let eLin : (Ksub.toSubmodule × (annihilatorIdeal K A).toSubmodule) ≃ₗ[K] A :=
    Submodule.prodEquivOfIsCompl Ksub.toSubmodule (annihilatorIdeal K A).toSubmodule hcompl
  let eProd : (Ksub × annihilatorIdeal K A) ≃ₙₐ[K] A :=
    { toFun := fun p ↦ (p.1 : A) + (p.2 : A)
      invFun := fun a ↦ let p := eLin.symm a; (⟨p.1.1, p.1.2⟩, ⟨p.2.1, p.2.2⟩)
      left_inv := fun ⟨⟨k, hk⟩, ⟨z, hz⟩⟩ ↦ by
        have h := eLin.symm_apply_apply (⟨k, hk⟩, ⟨z, hz⟩)
        exact Prod.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) h))
          (Subtype.ext (congrArg (fun q ↦ q.2.1) h))
      right_inv := fun a ↦ eLin.apply_symm_apply a
      map_add' := fun p q ↦ by
        change (p.1 : A) + (q.1 : A) + ((p.2 : A) + (q.2 : A)) =
          (p.1 : A) + (p.2 : A) + ((q.1 : A) + (q.2 : A)); abel
      map_smul' := fun r p ↦ by
        change r • (p.1 : A) + r • (p.2 : A) = r • ((p.1 : A) + (p.2 : A)); rw [smul_add]
      map_mul' := fun p q ↦ by
        have h1 : (p.1 : A) * (q.2 : A) = 0 := ((mem_annihilatorIdeal_iff K A).mp q.2.2 p.1.1).2
        have h2 : (p.2 : A) * (q.1 : A) = 0 := ((mem_annihilatorIdeal_iff K A).mp p.2.2 q.1.1).1
        have h3 : (p.2 : A) * (q.2 : A) = 0 := ((mem_annihilatorIdeal_iff K A).mp p.2.2 q.2.1).1
        change ((p.1 : A) * (q.1 : A)) + ((p.2 : A) * (q.2 : A)) =
          ((p.1 : A) + (p.2 : A)) * ((q.1 : A) + (q.2 : A))
        rw [add_mul, mul_add, mul_add, h1, h2, h3, add_zero, add_zero, add_zero] }
  let eLift : (Ksub × annihilatorIdeal K A) ≃ₙₐ[K]
      ((Fin m → OfMatrix (tk2Matrix K)) × annihilatorIdeal K A) :=
    { toFun := fun p ↦ (eK p.1, p.2)
      invFun := fun p ↦ (eK.symm p.1, p.2)
      left_inv := fun p ↦ Prod.ext (eK.symm_apply_apply p.1) rfl
      right_inv := fun p ↦ Prod.ext (eK.apply_symm_apply p.1) rfl
      map_add' := fun p q ↦ Prod.ext (map_add eK p.1 q.1) rfl
      map_smul' := fun r p ↦ Prod.ext (map_smul eK r p.1) rfl
      map_mul' := fun p q ↦ Prod.ext (map_mul eK p.1 q.1) rfl }
  exact ⟨eProd.symm.trans eLift⟩

private lemma tk2Matrix_eq_tk2ZeroMatrix_two :
    tk2Matrix K = tk2ZeroMatrix 2 K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tk2Matrix_apply, tk2ZeroMatrix_apply,
    tk2ZeroLam_apply]

private lemma isPhiFree_ofMatrix_tk2Matrix (h2 : (2 : K) ≠ 0) :
    IsPhiFree K (OfMatrix (tk2Matrix K)) := by
  have : FiniteDimensional K (OfMatrix (tk2Matrix K)) := finiteDimensional_ofMatrix (tk2Matrix K)
  have hT : IsFamilyT K (OfMatrix (tk2Matrix K)) := isFamilyT_ofMatrix_tk2Matrix
  have h2_prop : ∃ n, 2 ≤ n ∧
      Nonempty (OfMatrix (tk2Matrix K) ≃ₙₐ[K] OfMatrix (tk2ZeroMatrix n K)) :=
    ⟨2, le_rfl, ⟨equiv_ofMatrix_eq tk2Matrix_eq_tk2ZeroMatrix_two⟩⟩
  have h2to4 : frattiniSubalgebra K (OfMatrix (tk2Matrix K)) = ⊥ ∧
      frattiniIdeal K (OfMatrix (tk2Matrix K)) = ⊥ :=
    ((th_nilrad_abelian hT h2).out 2 4).mp h2_prop
  exact (isPhiFree_iff K _).mpr h2to4.2

private lemma isPhiFree_pi_fin {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] (hB : IsPhiFree K B) (m : ℕ) :
    IsPhiFree K (Fin m → B) := by
  induction m with
  | zero =>
    exact IsAbelian.isPhiFree ((isAbelian_iff_mul_eq_zero K _).mpr fun _ _ ↦ funext fun i ↦ i.elim0)
  | succ m ih =>
    let e : (Fin (m + 1) → B) ≃ₙₐ[K] (B × (Fin m → B)) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
    exact (isPhiFree_congr e).mpr (hB.prod ih)

private lemma isNilpotent_mapOfSurjective {B C : Type*} [NonUnitalNonAssocRing B] [Module K B]
    [NonUnitalNonAssocRing C] [Module K C] {f : B →ₙₐ[K] C} (hf : Function.Surjective f)
    {I : Ideal K B} (hI : NonAssocAlgebra.IsNilpotent K I) :
    NonAssocAlgebra.IsNilpotent K (I.mapOfSurjective hf) := by
  let g : I →ₙₐ[K] (I.mapOfSurjective hf) :=
    { toFun := fun x ↦ ⟨f x.1, Ideal.mem_mapOfSurjective.mpr ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero f), map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f r x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
  have hg_surj : Function.Surjective g := fun ⟨_, hy⟩ ↦ by
    rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hpow : ∀ k ≥ 1,
      lowerPower K (I.mapOfSurjective hf) k ≤ (lowerPower K I k).map (Ideal.homToLinearMap g) := by
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · omega
      · rw [lowerPower_one, lowerPower_one]; intro y _
        obtain ⟨x, rfl⟩ := hg_surj y; exact Submodule.mem_map.mpr ⟨x, Submodule.mem_top, rfl⟩
      · rw [lowerPower_eq_iSup K _ (by omega)]; refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro u hu v hv
        rcases Submodule.mem_map.mp (ih i hi.2 hi.1 hu) with ⟨x, hx, rfl⟩
        rcases Submodule.mem_map.mp (ih (k + 2 - i) (by omega) (by omega) hv) with ⟨y, hy, rfl⟩
        refine Submodule.mem_map.mpr ⟨x * y, ?_, map_mul g x y⟩
        rw [show k + 2 = i + (k + 2 - i) by omega]; exact mul_mem_lowerPower hi.1 (by omega) hx hy
  obtain ⟨k, hk1, hk_bot⟩ := hI
  exact ⟨k, hk1, le_bot_iff.mp <| (hpow k hk1).trans (by rw [hk_bot, Submodule.map_bot])⟩

private lemma isAbelian_of_isNilpotent_of_equiv_pi_tk2_prod_ann (h2 : (2 : K) ≠ 0) {m : ℕ}
    (e : A ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K)) × (annihilatorIdeal K A))
    {I : Ideal K A} (hI : NonAssocAlgebra.IsNilpotent K I) :
    ∀ x ∈ I, ∀ y ∈ I, x * y = 0 := by
  let B := OfMatrix (tk2Matrix K)
  have : FiniteDimensional K B := finiteDimensional_ofMatrix (tk2Matrix K)
  have hT_B : IsFamilyT K B := isFamilyT_ofMatrix_tk2Matrix
  have h2_prop : ∃ n, 2 ≤ n ∧ Nonempty (B ≃ₙₐ[K] OfMatrix (tk2ZeroMatrix n K)) :=
    ⟨2, le_rfl, ⟨equiv_ofMatrix_eq tk2Matrix_eq_tk2ZeroMatrix_two⟩⟩
  have hnil_B_ab : ∀ u ∈ nilradical K B, ∀ v ∈ nilradical K B, u * v = 0 :=
    ((th_nilrad_abelian hT_B h2).out 2 5).mp h2_prop
  intro x hx y hy; apply e.injective
  change e (x * y) = e 0; rw [map_mul e, map_zero]
  refine Prod.ext (funext fun p ↦ ?_) ?_
  · let π : A →ₙₐ[K] B :=
      { toFun := fun a ↦ (e a).1 p, map_zero' := by simp, map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
    have hπ_surj : Function.Surjective π := fun b ↦ by
      classical
      refine ⟨e.symm (Pi.single p b, 0), ?_⟩
      change (e (e.symm (Pi.single p b, 0))).1 p = b; rw [e.apply_symm_apply]; simp
    have hIp_le : I.mapOfSurjective hπ_surj ≤ nilradical K B :=
      le_nilradical_of_isNilpotent (th_nilrad_dim1 hT_B) (isNilpotent_mapOfSurjective hπ_surj hI)
    exact hnil_B_ab (π x) (hIp_le (Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩))
      (π y) (hIp_le (Ideal.mem_mapOfSurjective.mpr ⟨y, hy, rfl⟩))
  · exact Subtype.ext ((mem_annihilatorIdeal_iff K A).mp (e x).2.2 (e y).2.1).1

end ProductSplittingAndPhiFree

/-! ### 4. Block decomposition of `supportIdeal b hb (Asoc₁(A))` and Theorem `th:equiv_frat` -/

section EquivFrat

variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma exists_oneDimAbelian_mem_support_of_mem_supp_asoc1 [Finite ι]
    (b : Module.Basis ι K A) {i : ι}
    (hi : i ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule) :
    ∃ L : Ideal K A, (∀ x ∈ L, ∀ y ∈ L, x * y = 0) ∧ Module.finrank K L.toSubmodule = 1 ∧
      ∃ v ∈ L, i ∈ support b v := by
  obtain ⟨x, hx, hxi⟩ := mem_submoduleSupport_iff.mp hi
  by_contra hno; push Not at hno
  have hle : (oneDimAbelianSocle K A).toSubmodule ≤ LinearMap.ker (b.coord i) := by
    rw [oneDimAbelianSocle_def, Ideal.toSubmodule_sSup]
    refine iSup₂_le fun L ⟨hLab, hLdim⟩ v hv ↦ ?_
    rw [LinearMap.mem_ker, Module.Basis.coord_apply]; by_contra hnz
    exact hno L hLab hLdim v hv (mem_support_iff.mpr hnz)
  exact (mem_support_iff.mp hxi) (LinearMap.mem_ker.mp (hle hx))

variable [IsScalarTower K A A] [SMulCommClass K A A]

private lemma mul_self_mem_asoc1_of_mem_supp_asoc1 [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {i : ι}
    (hi : i ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule) :
    b i * b i ∈ oneDimAbelianSocle K A := by
  obtain ⟨v, hv, hvi⟩ := mem_submoduleSupport_iff.mp hi
  have hmul : b.repr v i • (b i * b i) ∈ oneDimAbelianSocle K A :=
    hb.mul_basis_eq_smul_mul_self v i ▸ (oneDimAbelianSocle K A).mul_mem_right hv (b i)
  simpa [inv_smul_smul₀ (mem_support_iff.mp hvi)] using
    (oneDimAbelianSocle K A).smul_mem (b.repr v i)⁻¹ hmul

private lemma supportIdeal_asoc1_mul_mem [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {x y : A}
    (hx : x ∈ supportIdeal b hb (oneDimAbelianSocle K A))
    (_hy : y ∈ supportIdeal b hb (oneDimAbelianSocle K A)) :
    x * y ∈ oneDimAbelianSocle K A := by
  rw [hb.mul_eq_sum_support]
  refine (oneDimAbelianSocle K A).toSubmodule.sum_mem fun i hi ↦
    (oneDimAbelianSocle K A).smul_mem _ (mul_self_mem_asoc1_of_mem_supp_asoc1 b hb ?_)
  exact (mem_span_image_iff_support_subset b _ x).mp (toSubmodule_supportIdeal b hb _ ▸ hx) hi

private lemma self_mem_support_mul_self_of_mem_supp_asoc1 [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {i : ι}
    (hi : i ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule)
    (hisq : b i * b i ≠ 0) :
    i ∈ support b (b i * b i) ∧
      ∃ L : Ideal K A, (∀ x ∈ L, ∀ y ∈ L, x * y = 0) ∧ Module.finrank K L.toSubmodule = 1 ∧
        L.toSubmodule = K ∙ (b i * b i) := by
  obtain ⟨L, hLab, hLdim, v, hvL, hvi⟩ := exists_oneDimAbelian_mem_support_of_mem_supp_asoc1 b hi
  have hsqL : b i * b i ∈ L := by
    have hmul : b.repr v i • (b i * b i) ∈ L :=
      hb.mul_basis_eq_smul_mul_self v i ▸ L.mul_mem_right hvL (b i)
    simpa [inv_smul_smul₀ (mem_support_iff.mp hvi)] using L.smul_mem (b.repr v i)⁻¹ hmul
  have hL_eq : L.toSubmodule = K ∙ (b i * b i) :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hsqL))
      (by rw [finrank_span_singleton hisq, hLdim])).symm
  rcases Submodule.mem_span_singleton.mp (hL_eq ▸ (show v ∈ L.toSubmodule from hvL)) with ⟨c, rfl⟩
  exact ⟨support_smul_subset b c (b i * b i) hvi, L, hLab, hLdim, hL_eq⟩

private lemma basicIdeal_natBasis_and_codim_ann [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {J : Ideal K A} {S : Finset ι}
    [DecidablePred fun r : ι ↦ b r * b r ≠ 0]
    (hJ : J.toSubmodule = Submodule.span K (b '' (S : Set ι))) :
    IsEvolutionAlgebra K J ∧
      Module.finrank K (J ⧸ (annihilatorIdeal K J).toSubmodule) =
        (S.filter (fun r ↦ b r * b r ≠ 0)).card := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional K J := inferInstanceAs (FiniteDimensional K J.toSubmodule)
  have hmem : ∀ r : S, b r.1 ∈ J := fun r ↦ by
    rw [← Ideal.mem_toSubmodule, hJ]; exact Submodule.subset_span ⟨r.1, r.2, rfl⟩
  let c_fun : S → J := fun r ↦ ⟨b r.1, hmem r⟩
  have hli : LinearIndependent K c_fun :=
    LinearIndependent.of_comp (Ideal.homToLinearMap J.subtype)
      (b.linearIndependent.comp (Subtype.val : S → ι) Subtype.val_injective)
  have hsp : ⊤ ≤ Submodule.span K (Set.range c_fun) := by
    rintro ⟨x, hx⟩ _
    have haux : ∀ y ∈ Submodule.span K (b '' (S : Set ι)),
        ∃ hy : y ∈ J, (⟨y, hy⟩ : J) ∈ Submodule.span K (Set.range c_fun) := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ h => rcases h with ⟨r, hr, rfl⟩; exact ⟨hmem ⟨r, hr⟩, Submodule.subset_span ⟨⟨r, hr⟩,
        rfl⟩⟩
      | zero => exact ⟨J.zero_mem, Submodule.zero_mem _⟩
      | add _ _ _ _ ha hb' => exact ⟨J.add_mem ha.1 hb'.1, Submodule.add_mem _ ha.2 hb'.2⟩
      | smul s _ _ ha => exact ⟨J.smul_mem s ha.1, Submodule.smul_mem _ s ha.2⟩
    exact (haux x (hJ ▸ hx)).2
  let c : Module.Basis S K J := Module.Basis.mk hli hsp
  have hc_apply : ∀ r : S, (c r : A) = b r.1 := fun r ↦ by simp [c, c_fun]
  have hc_nat : IsNaturalBasis c := fun r₁ r₂ hne ↦ Subtype.ext <| by
    change (c r₁ : A) * (c r₂ : A) =
      0; rw [hc_apply, hc_apply]; exact hb r₁.1 r₂.1 (Subtype.coe_ne_coe.mpr hne)
  have hann_c : (annihilatorIdeal K J).toSubmodule =
      Submodule.span K (c '' {r : S | b r.1 * b r.1 = 0}) := by
    rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K J c hc_nat]
    congr 1; ext _; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨r, hr, heq⟩ ↦ ⟨r, ?_, heq⟩, fun ⟨r, hr, heq⟩ ↦ ⟨r, ?_, heq⟩⟩
    · have h0 := congrArg Subtype.val hr; change (c r : A) * (c r : A) =
      0 at h0; rwa [hc_apply] at h0
    · exact Subtype.ext (by change (c r : A) * (c r : A) = 0; rw [hc_apply]; exact hr)
  refine ⟨IsEvolutionAlgebra.of_basis c hc_nat, ?_⟩
  rw [hann_c, codim_span_basis_filter c (fun r : S ↦ b r.1 * b r.1 = 0)]
  rw [@Finset.filter_congr_decidable S Finset.univ (fun r ↦ ¬b r.1 * b r.1 = 0) _
    (fun r ↦ ‹DecidablePred fun r : ι ↦ b r * b r ≠ 0› r.1)]
  refine Finset.card_bij (fun r _ ↦ r.1)
    (fun r hr ↦ by rw [Finset.mem_filter] at hr ⊢; exact ⟨r.2, hr.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩

private lemma codim_ann_eq_two_of_splitsOver_asoc1 [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsplit : SplitsOverIdeal K (oneDimAbelianSocle K A))
    {J : Ideal K A} (hJb : IsBasicIdeal b J) (hJT : IsFamilyT K J)
    (hsuppJ : submoduleSupport b J.toSubmodule =
      submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype))) :
    Module.finrank K (J ⧸ (annihilatorIdeal K J).toSubmodule) = 2 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional K J := inferInstanceAs (FiniteDimensional K J.toSubmodule)
  obtain ⟨U, hcompl⟩ := (splitsOverIdeal_iff K _).mp hsplit
  let I := supportIdeal b hb (oneDimAbelianSocle K A)
  let S₁ := submoduleSupport b (oneDimAbelianSocle K A).toSubmodule
  have hsq_dim : Module.finrank K ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) =
    1 := by
    have hfin := (Submodule.equivMapOfInjective (Ideal.homToLinearMap J.subtype)
      J.subtype_injective (squareSubmodule K J)).finrank_eq
    rw [← hfin, ((isFamilyT_iff K J).mp hJT).2.2.2]
  have hsq_ne : (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) ≠ ⊥ := fun hbot ↦ by
    have h0 := hbot ▸ finrank_bot K A; rw [hsq_dim] at h0; omega
  obtain ⟨w, hw_sq, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsq_ne
  have hsq_span : (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) = K ∙ w :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_sq))
      (by rw [hsq_dim, finrank_span_singleton hw0])).symm
  have hsupp_J : submoduleSupport b J.toSubmodule = support b w := by
    rw [hsuppJ, hsq_span]; ext r; simp only [mem_submoduleSupport_iff]
    refine ⟨fun ⟨x, hx, hxr⟩ ↦ ?_, fun hwr ↦ ⟨w, Submodule.subset_span (Set.mem_singleton w), hwr⟩⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; exact support_smul_subset b c w hxr
  have hJ_span : J.toSubmodule = Submodule.span K (b '' (support b w : Set ι)) := by
    rw [isBasicIdeal_iff_eq_supportIdeal b hb J] at hJb; rw [hJb, toSubmodule_supportIdeal, hsupp_J]
  have hw_asoc : w ∈ oneDimAbelianSocle K A := by
    rw [eq_def_asoc1 b hb]
    have hle : basicSquareIdeal b hb J hJb ≤
        (⨆ (J' : Ideal K A) (hJ' : IsBasicIdeal b J' ∧ IsFamilyT K J'),
          basicSquareIdeal b hb J' hJ'.1) ⊔ annihilatorIdeal K A :=
      le_trans (le_iSup₂ (f := fun (J' : Ideal K A) (hJ' : IsBasicIdeal b J' ∧ IsFamilyT K J') ↦
        basicSquareIdeal b hb J' hJ'.1) J ⟨hJb, hJT⟩) le_sup_left
    exact hle (by rw [← Ideal.mem_toSubmodule, toSubmodule_basicSquareIdeal]; exact hw_sq)
  have hsw_sub : support b w ⊆ S₁ := fun r hr ↦ mem_submoduleSupport_iff.mpr ⟨w, hw_asoc, hr⟩
  let S_J : Finset ι := (support b w).filter (fun r ↦ b r * b r ≠ 0)
  have hbr_sq : ∀ r : S_J, ∃ α : K, α ≠ 0 ∧ b r.1 * b r.1 = α • w := fun r ↦ by
    have hbrJ : b r.1 ∈ J := by
      rw [← Ideal.mem_toSubmodule, hJ_span]
      exact Submodule.subset_span ⟨r.1, (Finset.mem_filter.mp r.2).1, rfl⟩
    have hmem : b r.1 * b r.1 ∈ K ∙ w := hsq_span ▸
      Submodule.mem_map.mpr
        ⟨(⟨b r.1, hbrJ⟩ : J) * (⟨b r.1, hbrJ⟩ : J), mul_mem_squareSubmodule _ _, rfl⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    exact ⟨α, fun h0 ↦ (Finset.mem_filter.mp r.2).2 (by rw [← hα, h0, zero_smul]), hα.symm⟩
  choose α hα_ne hα_eq using hbr_sq
  let Ψ : A →ₗ[K] (S_J → K) :=
    { toFun := fun x r ↦ b.repr x r.1, map_add' := fun _ _ ↦ funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
  let wQ : S_J → K := Ψ w
  let B : (S_J → K) → (S_J → K) → K := fun f g ↦ ∑ r : S_J, α r * f r * g r
  have hΨ_other : ∀ i ∈ S₁, i ∉ S_J → Ψ (b i * b i) = 0 := fun i hiS₁ hiSJ ↦ by
    funext r; change b.repr (b i * b i) r.1 = 0; by_contra hnz
    have hisq : b i * b i ≠ 0 := fun h0 ↦ hnz (by rw [h0, map_zero, Finsupp.zero_apply])
    obtain ⟨hi_supp, L, _, hLdim, hL_eq⟩ :=
      self_mem_support_mul_self_of_mem_supp_asoc1 b hb hiS₁ hisq
    have hbi_L : b i * b i ∈ L := by
      rw [← Ideal.mem_toSubmodule, hL_eq]; exact Submodule.subset_span rfl
    have hbr_L : b r.1 * b r.1 ∈ L := by
      have hmul := hb.mul_basis_eq_smul_mul_self (b i * b i) r.1 ▸ L.mul_mem_right hbi_L (b r.1)
      simpa [inv_smul_smul₀ hnz] using L.smul_mem (b.repr (b i * b i) r.1)⁻¹ hmul
    have hw_L : w ∈ L := by
      rw [hα_eq r] at hbr_L; simpa [inv_smul_smul₀ (hα_ne r)] using L.smul_mem (α r)⁻¹ hbr_L
    have hL_w : L.toSubmodule = K ∙ w :=
      (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_L))
        (by rw [finrank_span_singleton hw0, hLdim])).symm
    rcases Submodule.mem_span_singleton.mp (hL_w ▸ (show b i * b i ∈ L.toSubmodule from hbi_L)) with
      ⟨c, hc⟩
    exact hiSJ (Finset.mem_filter.mpr ⟨support_smul_subset b c w (hc ▸ hi_supp), hisq⟩)
  have hΨ_mul : ∀ x ∈ I, ∀ y ∈ I, Ψ (x * y) = B (Ψ x) (Ψ y) • wQ := fun x hxI y _ ↦ by
    have hx_sub : support b x ⊆ S₁ :=
      (mem_span_image_iff_support_subset b _ x).mp (toSubmodule_supportIdeal b hb _ ▸ hxI)
    rw [hb.mul_eq_sum_support, map_sum, Finset.sum_subset hx_sub fun i _ hi ↦ by
      rw [show b.repr x i =
        0 from not_not.mp (mem_support_iff.not.mp hi), zero_mul, zero_smul, map_zero]]
    rw [(Finset.sum_subset (fun r hr ↦ hsw_sub (Finset.mem_filter.mp hr).1) fun i hiS₁ hiSJ ↦ by
      rw [map_smul, hΨ_other i hiS₁ hiSJ, smul_zero]).symm, ← Finset.sum_attach S_J]
    dsimp only [B]; rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun r _ ↦ (by
      rw [hα_eq r, map_smul, map_smul, smul_smul]; congr 1
      change b.repr x r.1 * b.repr y r.1 * α r = α r * b.repr x r.1 * b.repr y r.1; ring)
  have hSJ_nonempty : S_J.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ r ∈ support b w, b r * b r = 0 := fun r hr ↦ by
      by_contra hnz; exact Finset.notMem_empty r (hemp ▸ Finset.mem_filter.mpr ⟨hr, hnz⟩)
    refine ((isFamilyT_iff K J).mp hJT).2.2.1 ⟨2, by omega, ?_⟩
    rw [lowerPower_two, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
    intro x _ y _; rw [Submodule.mem_bot]; apply Subtype.ext; change x.1 * y.1 = 0
    rw [hb.mul_eq_sum_support]; refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [hall0 r ((mem_span_image_iff_support_subset b _ x.1).mp (hJ_span ▸ x.2) hr), smul_zero]
  have hwQ_ne : wQ ≠ 0 := fun h0 ↦ by
    obtain ⟨r₀, hr₀⟩ := hSJ_nonempty
    exact (mem_support_iff.mp (Finset.mem_filter.mp hr₀).1) (congrFun h0 ⟨r₀, hr₀⟩)
  let U_I : Submodule K A := U.toSubmodule ⊓ I.toSubmodule
  let V : Submodule K (S_J → K) := U_I.map Ψ
  have hV_iso : ∀ f ∈ V, ∀ g ∈ V, B f g = 0 := fun f hf g hg ↦ by
    rcases Submodule.mem_map.mp hf with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hg with ⟨y, hy, rfl⟩
    have hxy0 : x * y = 0 := (Submodule.mem_bot K).mp <|
      hcompl.inf_eq_bot ▸ ⟨U.mul_mem hx.1 hy.1, supportIdeal_asoc1_mul_mem b hb hx.2 hy.2⟩
    exact (smul_eq_zero.mp (by rw [← hΨ_mul x hx.2 y hy.2, hxy0, map_zero])).resolve_right hwQ_ne
  have hasoc_map : (oneDimAbelianSocle K A).toSubmodule.map Ψ ≤ K ∙ wQ := by
    rw [Submodule.map_le_iff_le_comap, oneDimAbelianSocle_def, Ideal.toSubmodule_sSup]
    refine iSup₂_le fun L ⟨_, hLdim⟩ v hv ↦ ?_
    by_cases hLw : L.toSubmodule = K ∙ w
    · rcases Submodule.mem_span_singleton.mp (hLw ▸ hv) with ⟨c, rfl⟩
      rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · have h0 : Ψ v = 0 := funext fun r ↦ by
        change b.repr v r.1 = 0; by_contra hnz
        have hbr_L : b r.1 * b r.1 ∈ L := by
          have hmul := hb.mul_basis_eq_smul_mul_self v r.1 ▸ L.mul_mem_right hv (b r.1)
          simpa [inv_smul_smul₀ hnz] using L.smul_mem (b.repr v r.1)⁻¹ hmul
        have hw_L : w ∈ L := by
          rw [hα_eq r] at hbr_L; simpa [inv_smul_smul₀ (hα_ne r)] using L.smul_mem (α r)⁻¹ hbr_L
        exact hLw (Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_L))
          (by rw [finrank_span_singleton hw0, hLdim])).symm
      rw [Submodule.mem_comap, h0]; exact Submodule.zero_mem _
  have hUI_sup : U_I ⊔ (oneDimAbelianSocle K A).toSubmodule = I.toSubmodule := by
    refine le_antisymm (sup_le inf_le_right (le_supportIdeal b hb (oneDimAbelianSocle K A)))
      fun x hxI ↦ ?_
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ _) with
      ⟨u, huU, v, hvA, rfl⟩
    refine Submodule.mem_sup.mpr ⟨u, ⟨huU, show u ∈ I.toSubmodule from ?_⟩, v, hvA, rfl⟩
    simpa only [add_sub_cancel_right] using
      I.toSubmodule.sub_mem hxI (le_supportIdeal b hb (oneDimAbelianSocle K A) hvA)
  have hV_sup_top : V ⊔ (K ∙ wQ) = ⊤ := by
    rw [eq_top_iff]; intro f _
    have hf_I : (∑ r : S_J, f r • b r.1) ∈ I.toSubmodule :=
      I.toSubmodule.sum_mem fun r _ ↦ I.toSubmodule.smul_mem _ <| by
        rw [toSubmodule_supportIdeal]; exact Submodule.subset_span ⟨r.1,
          hsw_sub (Finset.mem_filter.mp r.2).1, rfl⟩
    have hΨf : Ψ (∑ r : S_J, f r • b r.1) = f := funext fun r ↦ by
      change b.repr (∑ s : S_J, f s • b s.1) r.1 = f r
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [Subtype.coe_ne_coe.mpr hsr]
      · intro h; exact (h (Finset.mem_univ r)).elim
    rcases Submodule.mem_sup.mp (hUI_sup ▸ hf_I) with ⟨u, hu, v, hv, huv⟩
    rw [← hΨf, ← huv, map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨u, hu, rfl⟩))
      (Submodule.mem_sup_right (hasoc_map (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)))
  let T : V →ₗ[K] K :=
    { toFun := fun f ↦ B f.1 wQ
      map_add' := fun f g ↦ by
        dsimp only [B]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ (by simp only [Submodule.coe_add, Pi.add_apply]; ring)
      map_smul' := fun c f ↦ by
        dsimp only [B, RingHom.id_apply]; rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ (by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring) }
  have hT_inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun f hf0 ↦ by
    have hB_all : ∀ g : S_J → K, B f.1 g = 0 := fun g ↦ by
      rcases Submodule.mem_sup.mp (hV_sup_top ▸ Submodule.mem_top : g ∈ _) with ⟨v, hv, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have hlin : B f.1 (v + c • wQ) = B f.1 v + c * B f.1 wQ := by
        dsimp only [B]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ (by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      rw [hlin, hV_iso f.1 f.2 v hv, show B f.1 wQ = 0 from hf0, mul_zero, add_zero]
    ext r; have hr0 := hB_all (Pi.single r (1 : K)); dsimp only [B] at hr0
    rw [Finset.sum_eq_single r] at hr0
    · simp only [Pi.single_eq_same,
      mul_one] at hr0; exact (mul_eq_zero.mp hr0).resolve_left (hα_ne r)
    · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
    · intro h; exact (h (Finset.mem_univ r)).elim
  have hV_dim : Module.finrank K V ≤ 1 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hT_inj; rwa [Module.finrank_self] at hle
  have hSJ_le2 : S_J.card ≤ 2 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (K ∙ wQ)
    rw [hV_sup_top, finrank_top, Module.finrank_pi, Fintype.card_coe,
      finrank_span_singleton hwQ_ne] at h1
    omega
  have hSJ_ge2 : 2 ≤ S_J.card := by
    by_contra hlt; obtain ⟨r₀, hr₀⟩ := hSJ_nonempty
    obtain ⟨r₁, hr₁_eq⟩ := Finset.card_eq_one.mp
      (show S_J.card = 1 by have := Finset.card_pos.mpr ⟨r₀, hr₀⟩; omega)
    have hBw0 : B wQ wQ = 0 := (smul_eq_zero.mp (by
      rw [← hΨ_mul w (le_supportIdeal b hb _ hw_asoc) w (le_supportIdeal b hb _ hw_asoc),
        isAbelian_oneDimAbelianSocle w hw_asoc w hw_asoc, map_zero])).resolve_right hwQ_ne
    have hsingle : B wQ wQ = α ⟨r₁, hr₁_eq ▸ Finset.mem_singleton_self r₁⟩ *
        wQ ⟨r₁, hr₁_eq ▸ Finset.mem_singleton_self r₁⟩ * wQ ⟨r₁,
          hr₁_eq ▸ Finset.mem_singleton_self r₁⟩ := by
      dsimp only [B]; rw [Finset.sum_eq_single ⟨r₁, hr₁_eq ▸ Finset.mem_singleton_self r₁⟩]
      · intro s _ hs; exact absurd (Subtype.ext (Finset.mem_singleton.mp (hr₁_eq ▸ s.2))) hs
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsingle] at hBw0
    have hw1 : wQ ⟨r₁, hr₁_eq ▸ Finset.mem_singleton_self r₁⟩ ≠ 0 :=
      mem_support_iff.mp (Finset.mem_filter.mp (hr₁_eq ▸ Finset.mem_singleton_self r₁)).1
    exact mul_ne_zero (mul_ne_zero (hα_ne _) hw1) hw1 hBw0
  rw [(basicIdeal_natBasis_and_codim_ann b hb hJ_span).2]
  exact le_antisymm hSJ_le2 hSJ_ge2

private lemma exists_basic_familyT_of_mem_supp_asoc1 [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {i : ι}
    (hi : i ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule)
    (hisq : b i * b i ≠ 0) :
    ∃ J : Ideal K A, IsBasicIdeal b J ∧ IsFamilyT K J ∧
      J.toSubmodule = Submodule.span K (b '' (support b (b i * b i) : Set ι)) ∧
      submoduleSupport b J.toSubmodule =
        submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) ∧
      (∀ r ∈ support b (b i * b i), ∃ c : K, b r * b r = c • (b i * b i)) ∧
      (b i * b i) * (b i * b i) = 0 := by
  classical
  let w := b i * b i
  obtain ⟨hi_w, L, hLab, _, hL_eq⟩ := self_mem_support_mul_self_of_mem_supp_asoc1 b hb hi hisq
  have hw_L : w ∈ L := by rw [← Ideal.mem_toSubmodule, hL_eq]; exact Submodule.subset_span rfl
  have hw_ww : w * w = 0 := hLab w hw_L w hw_L
  have hbr_mul : ∀ r ∈ support b w, ∃ c : K, b r * b r = c • w := fun r hr ↦ by
    have hbr_L : b r * b r ∈ L := by
      have hmul := hb.mul_basis_eq_smul_mul_self w r ▸ L.mul_mem_right hw_L (b r)
      simpa [inv_smul_smul₀ (mem_support_iff.mp hr)] using L.smul_mem (b.repr w r)⁻¹ hmul
    rcases Submodule.mem_span_singleton.mp
        (hL_eq ▸ (show b r * b r ∈ L.toSubmodule from hbr_L)) with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  have hR : IsRightIdealSubmodule K (Submodule.span K (b '' (support b w : Set ι))) :=
    fun x hx _ ↦ by
    rw [hb.mul_eq_sum_support]; refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨c, hc⟩ := hbr_mul r ((mem_span_image_iff_support_subset b _ x).mp hx hr)
    rw [hc]
    exact Submodule.smul_mem _ c ((mem_span_image_iff_support_subset b _ w).mpr fun _ h ↦ h)
  have h2s := (hb.isTwoSidedIdealSubmodule_iff_isRightIdealSubmodule).mpr hR
  let J : Ideal K A := Ideal.ofMulMem (Submodule.span K (b '' (support b w : Set ι))) h2s.1 h2s.2
  have hJ_sub : J.toSubmodule = Submodule.span K (b '' (support b w : Set ι)) :=
    Ideal.toSubmodule_ofMulMem _ _ _
  have hJb : IsBasicIdeal b J :=
    (isBasicIdeal_iff_eq_span_image b hb J).mpr ⟨(support b w : Set ι), hJ_sub⟩
  have hbi_J : b i ∈ J := by
    rw [← Ideal.mem_toSubmodule, hJ_sub]; exact Submodule.subset_span ⟨i, hi_w, rfl⟩
  have hw_J : w ∈ J := by
    rw [← Ideal.mem_toSubmodule,
      hJ_sub]; exact (mem_span_image_iff_support_subset b _ w).mpr fun _ h ↦ h
  have hsq_eq : squareSubmodule K J = K ∙ (⟨w, hw_J⟩ : J) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (mul_mem_squareSubmodule (⟨b i, hbi_J⟩ : J) ⟨b i, hbi_J⟩)))
    rw [squareSubmodule_def, mulSubmodule_le_iff]; rintro ⟨x, hx⟩ _ ⟨y, _⟩ _
    have hxy : x * y ∈ K ∙ w := by
      rw [hb.mul_eq_sum_support]; refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
      obtain ⟨c, hc⟩ := hbr_mul r ((mem_span_image_iff_support_subset b _ x).mp (hJ_sub ▸ hx) hr)
      rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    rcases Submodule.mem_span_singleton.mp hxy with ⟨c, hc⟩
    exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩
  have hwJ_ne : (⟨w, hw_J⟩ : J) ≠ 0 := fun h0 ↦ hisq (congrArg Subtype.val h0)
  have hT_J : IsFamilyT K J := (isFamilyT_iff K J).mpr
    ⟨(basicIdeal_natBasis_and_codim_ann b hb hJ_sub).1,
     ⟨2, by
       rw [show (2 : ℕ) =
         1 + 1 by rfl, derivedSeries_succ, derivedSeries_one, eq_bot_iff, mulSubmodule_le_iff]
       intro x hx y hy; rw [hsq_eq, Submodule.mem_span_singleton] at hx hy
       rcases hx with ⟨_, rfl⟩; rcases hy with ⟨_, rfl⟩
       rw [smul_mul_smul_comm, show (⟨w, hw_J⟩ : J) * ⟨w, hw_J⟩ = 0 from Subtype.ext hw_ww,
         smul_zero, Submodule.mem_bot]⟩,
     fun hnil ↦ by
       obtain ⟨m, hm1, hm_bot⟩ := hnil.isRightNilpotent
       have hmul_w : (⟨w, hw_J⟩ : J) * ⟨b i, hbi_J⟩ = b.repr w i • ⟨w, hw_J⟩ :=
         Subtype.ext (hb.mul_basis_eq_smul_mul_self w i)
       have hmem_rp : ∀ r ≥ 1, (⟨w, hw_J⟩ : J) ∈ rightPower K J r := fun r hr ↦ by
         induction r with
         | zero => omega
         | succ r ih =>
           rcases r with _ | r
           · rw [rightPower_one]; exact Submodule.mem_top
           · rw [rightPower_succ K J (by omega)]
             have h1 : b.repr w i • (⟨w, hw_J⟩ : J) ∈ mulSubmodule K (rightPower K J (r + 1)) ⊤ :=
               hmul_w ▸ mul_mem_mulSubmodule (ih (by omega)) (Submodule.mem_top (x :=
                 (⟨b i, hbi_J⟩ : J)))
             have h2 := (mulSubmodule K (rightPower K J (r + 1)) ⊤).smul_mem (b.repr w i)⁻¹ h1
             rwa [smul_smul, inv_mul_cancel₀ (mem_support_iff.mp hi_w), one_smul] at h2
       exact hwJ_ne ((Submodule.mem_bot K).mp (hm_bot ▸ hmem_rp m hm1)),
     by rw [hsq_eq]; exact finrank_span_singleton hwJ_ne⟩
  have hsupp_eq : submoduleSupport b J.toSubmodule =
      submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) := by
    have hmap_sq : (squareSubmodule K J).map (Ideal.homToLinearMap J.subtype) = K ∙ w := by
      rw [hsq_eq, Submodule.map_span, Set.image_singleton]; rfl
    rw [hmap_sq]; ext r; simp only [mem_submoduleSupport_iff]
    refine ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨w, Submodule.subset_span rfl,
        (mem_span_image_iff_support_subset b _ x).mp (hJ_sub ▸ hx) hxr⟩, ?_⟩
    rintro ⟨x, hx, hxr⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨t, rfl⟩
    exact ⟨w, hw_J, support_smul_subset b t w hxr⟩
  exact ⟨J, hJb, hT_J, hJ_sub, hsupp_eq, hbr_mul, hw_ww⟩

private lemma exists_tk2_block_pair [Finite ι] [FiniteDimensional K A] [DecidableEq ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) [DecidablePred fun r : ι ↦ b r * b r ≠ 0]
    {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (hi₀S₁ : i₀ ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule)
    (hi₁S₁ : i₁ ∈ submoduleSupport b (oneDimAbelianSocle K A).toSubmodule)
    (hi₀sq : b i₀ * b i₀ ≠ 0) (hi₁sq : b i₁ * b i₁ ≠ 0)
    (hfilt : (support b (b i₀ * b i₀)).filter (fun r ↦ b r * b r ≠ 0) = {i₀, i₁}) :
    ∃ (f₀ f₁ : A),
      f₀ ∈ supportIdeal b hb (oneDimAbelianSocle K A) ∧
      f₁ ∈ supportIdeal b hb (oneDimAbelianSocle K A) ∧
      (∀ r : ι, b r * b r ≠ 0 → r ≠ i₀ → r ≠ i₁ →
        b.repr f₀ r = 0 ∧ b.repr f₁ r = 0 ∧ f₀ * b r = 0 ∧ f₁ * b r = 0) ∧
      b.repr f₀ i₀ ≠ 0 ∧ b.repr f₀ i₁ = 0 ∧ b.repr f₁ i₀ = 0 ∧ b.repr f₁ i₁ ≠ 0 ∧
      b i₀ ∈ Submodule.span K ({f₀, f₁} : Set A) ⊔ (annihilatorIdeal K A).toSubmodule ∧
      b i₁ ∈ Submodule.span K ({f₀, f₁} : Set A) ⊔ (annihilatorIdeal K A).toSubmodule ∧
      f₀ * f₀ = f₀ + f₁ ∧ f₁ * f₁ = -(f₀ + f₁) ∧ f₀ * f₁ = 0 ∧ f₁ * f₀ = 0 := by
  classical
  let w := b i₀ * b i₀
  obtain ⟨_, _, _, _, _, hbr_mul, hw_ww⟩ := exists_basic_familyT_of_mem_supp_asoc1 b hb hi₀S₁ hi₀sq
  have hi₀_w : i₀ ∈ support b w :=
    (Finset.mem_filter.mp (hfilt.symm ▸ Finset.mem_insert_self i₀ _)).1
  have hi₁_w : i₁ ∈ support b w :=
    (Finset.mem_filter.mp (hfilt.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁))).1
  let c₀ := b.repr w i₀; let c₁ := b.repr w i₁
  have hc₀ : c₀ ≠ 0 := mem_support_iff.mp hi₀_w; have hc₁ : c₁ ≠ 0 := mem_support_iff.mp hi₁_w
  obtain ⟨α₁, hα₁_eq⟩ := hbr_mul i₁ hi₁_w
  let z : A := ∑ r ∈ (support b w).filter (fun r ↦ b r * b r = 0), b.repr w r • b r
  have hz_ann : z ∈ annihilatorIdeal K A :=
    (annihilatorIdeal K A).toSubmodule.sum_mem fun r hr ↦ (annihilatorIdeal K A).smul_mem _ <| by
      rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
        annihilator_eq_span_mul_self_eq_zero K A b hb]
      exact Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩
  have hza : ∀ x : A, z * x = 0 ∧ x * z = 0 := fun x ↦ (mem_annihilatorIdeal_iff K A).mp hz_ann x
  have hw_decomp : w = c₀ • b i₀ + c₁ • b i₁ + z := by
    rw [← sum_support_smul_basis b w, ← Finset.sum_filter_add_sum_filter_not (support b w)
      (fun r ↦ b r * b r ≠ 0)]
    have h2 : (support b w).filter (fun r ↦ ¬ b r * b r ≠ 0) =
        (support b w).filter (fun r ↦ b r * b r = 0) := by ext r; simp
    rw [hfilt, Finset.sum_pair hne, h2]
  have hcoeff_rel : c₀ * c₀ + c₁ * c₁ * α₁ = 0 := by
    have h1 : w * w = (c₀ * c₀ + c₁ * c₁ * α₁) • w := by
      conv_lhs => rw [hw_decomp]
      rw [add_mul, (hza _).1, add_zero, mul_add, (hza _).2, add_zero,
        add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, hb i₀ i₁ hne, hb i₁ i₀ hne.symm, smul_zero, smul_zero, add_zero,
        zero_add, hα₁_eq, smul_smul, ← add_smul]
    exact (smul_eq_zero.mp (h1.symm.trans hw_ww)).resolve_right hi₀sq
  let f₀ : A := (c₀ * c₀)⁻¹ • (c₀ • b i₀ + z); let f₁ : A := (c₀ * c₀)⁻¹ • (c₁ • b i₁)
  have hf01_sum : f₀ + f₁ = (c₀ * c₀)⁻¹ • w := by
    dsimp only [f₀, f₁]; rw [← smul_add, hw_decomp]; congr 1; abel
  have hf0_sq : f₀ * f₀ = f₀ + f₁ := by
    rw [hf01_sum]; dsimp only [f₀]
    rw [smul_mul_smul_comm, add_mul, (hza _).1, add_zero, mul_add, (hza _).2, add_zero,
      smul_mul_smul_comm, smul_smul]; congr 1; field_simp [hc₀]
  have hf1_sq : f₁ * f₁ = -(f₀ + f₁) := by
    rw [hf01_sum, ← neg_smul]; dsimp only [f₁]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hα₁_eq, smul_smul, smul_smul]; congr 1
    have hneg : c₁ * c₁ * α₁ = -(c₀ * c₀) := eq_neg_of_add_eq_zero_right hcoeff_rel
    calc (c₀ * c₀)⁻¹ * (c₀ * c₀)⁻¹ * (c₁ * c₁) * α₁
        = (c₀ * c₀)⁻¹ * (c₀ * c₀)⁻¹ * (c₁ * c₁ * α₁) := by ring
      _ = (c₀ * c₀)⁻¹ * (c₀ * c₀)⁻¹ * -(c₀ * c₀) := by rw [hneg]
      _ = -(c₀ * c₀)⁻¹ := by field_simp [hc₀]
  have hf01 : f₀ * f₁ = 0 := by
    dsimp only [f₀, f₁]; rw [smul_mul_smul_comm, add_mul, smul_mul_smul_comm, hb i₀ i₁ hne,
      smul_zero, (hza _).1, add_zero, smul_zero]
  have hz_repr : ∀ r : ι, b r * b r ≠ 0 → b.repr z r = 0 := fun r hr ↦ by
    dsimp only [z]; rw [map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun s hs ↦ by
      simp [Module.Basis.repr_self, show s ≠ r from fun h ↦ hr (h ▸ (Finset.mem_filter.mp hs).2)]
  have hbi0_I : b i₀ ∈ supportIdeal b hb (oneDimAbelianSocle K A) := by
    rw [← Ideal.mem_toSubmodule, toSubmodule_supportIdeal]; exact Submodule.subset_span ⟨i₀, hi₀S₁,
      rfl⟩
  have hbi1_I : b i₁ ∈ supportIdeal b hb (oneDimAbelianSocle K A) := by
    rw [← Ideal.mem_toSubmodule, toSubmodule_supportIdeal]; exact Submodule.subset_span ⟨i₁, hi₁S₁,
      rfl⟩
  have hann_le : annihilatorIdeal K A ≤ oneDimAbelianSocle K A := by
    rw [eq_def_asoc1 b hb]; exact le_sup_right
  have hz_I : z ∈ supportIdeal b hb (oneDimAbelianSocle K A) :=
    le_supportIdeal b hb _ (hann_le hz_ann)
  refine ⟨f₀, f₁,
    (supportIdeal b hb _).smul_mem _ ((supportIdeal b hb _).add_mem
      ((supportIdeal b hb _).smul_mem _ hbi0_I) hz_I),
    (supportIdeal b hb _).smul_mem _ ((supportIdeal b hb _).smul_mem _ hbi1_I),
    fun r hrsq hr0 hr1 ↦ ⟨by dsimp only [f₀]; simp [hr0.symm, hz_repr r hrsq],
      by dsimp only [f₁]; simp [hr1.symm],
      by dsimp only [f₀]; rw [smul_mul_assoc, add_mul, smul_mul_assoc, hb i₀ r hr0.symm,
        smul_zero, (hza _).1, add_zero, smul_zero],
      by dsimp only [f₁]; rw [smul_mul_assoc, smul_mul_assoc, hb i₁ r hr1.symm, smul_zero,
        smul_zero]⟩,
    by dsimp only [f₀]; simp [hz_repr i₀ hi₀sq, hc₀],
    by dsimp only [f₀]; simp [hne, hz_repr i₁ hi₁sq],
    by dsimp only [f₁]; simp [hne.symm],
    by dsimp only [f₁]; simp [hc₀, hc₁], ?_, ?_, hf0_sq, hf1_sq, hf01, hb.comm f₁ f₀ ▸ hf01⟩
  · have hbi0_eq : b i₀ = c₀ • f₀ + -(c₀⁻¹ • z) := by
      dsimp only [f₀]; rw [smul_smul, smul_add, smul_smul,
        show c₀ * (c₀ * c₀)⁻¹ * c₀ = 1 by field_simp [hc₀], one_smul,
        show c₀ * (c₀ * c₀)⁻¹ = c₀⁻¹ by field_simp [hc₀], add_neg_cancel_right]
    rw [hbi0_eq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ c₀
        (Submodule.subset_span (Set.mem_insert f₀ _))))
      (Submodule.mem_sup_right ((annihilatorIdeal K A).toSubmodule.neg_mem
        ((annihilatorIdeal K A).smul_mem _ hz_ann)))
  · have hbi1_eq : b i₁ = (c₁⁻¹ * (c₀ * c₀)) • f₁ := by
      dsimp only [f₁]; rw [smul_smul, smul_smul,
        show c₁⁻¹ * (c₀ * c₀) * (c₀ * c₀)⁻¹ * c₁ = 1 by field_simp [hc₀, hc₁], one_smul]
    rw [hbi1_eq]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem f₀ (Set.mem_singleton f₁))))

private lemma exists_tk2_blocks_of_codim_two [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hcod_all : ∀ J : Ideal K A, IsBasicIdeal b J → IsFamilyT K J →
      submoduleSupport b J.toSubmodule =
        submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) →
      Module.finrank K (J ⧸ (annihilatorIdeal K J).toSubmodule) = 2) :
    ∃ (Ksub : NonUnitalSubalgebra K A) (m : ℕ),
      2 * m ≤ Module.finrank K A ∧
      Ksub.toSubmodule ⊓ (annihilatorIdeal K A).toSubmodule = ⊥ ∧
      Ksub.toSubmodule ⊔ (annihilatorIdeal K A).toSubmodule =
        (supportIdeal b hb (oneDimAbelianSocle K A)).toSubmodule ∧
      Nonempty (Ksub ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let S₁ : Finset ι := submoduleSupport b (oneDimAbelianSocle K A).toSubmodule
  let S_na : Finset ι := S₁.filter (fun i ↦ b i * b i ≠ 0)
  let T : ι → Finset ι := fun i ↦ (support b (b i * b i)).filter (fun r ↦ b r * b r ≠ 0)
  have hT_sub : ∀ i ∈ S_na, T i ⊆ S_na := fun i hi r hr ↦ Finset.mem_filter.mpr
    ⟨mem_submoduleSupport_iff.mpr ⟨b i * b i, mul_self_mem_asoc1_of_mem_supp_asoc1 b hb
      (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hr).1⟩, (Finset.mem_filter.mp hr).2⟩
  have hT_self : ∀ i ∈ S_na, i ∈ T i := fun i hi ↦ Finset.mem_filter.mpr
    ⟨(self_mem_support_mul_self_of_mem_supp_asoc1 b hb (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2).1, (Finset.mem_filter.mp hi).2⟩
  have hT_eq_of_mem : ∀ i ∈ S_na, ∀ j ∈ T i, T j = T i := fun i hi j hj ↦ by
    obtain ⟨_, _, _, _, _, hbr_mul, _⟩ := exists_basic_familyT_of_mem_supp_asoc1 b hb
      (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    obtain ⟨c, hc⟩ := hbr_mul j (Finset.mem_filter.mp hj).1
    have hc0 : c ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hj).2 (by rw [hc, h0, zero_smul])
    dsimp only [T]; rw [hc, support_smul b hc0]
  have hT_disj : ∀ i₁ ∈ S_na, ∀ i₂ ∈ S_na, T i₁ = T i₂ ∨ Disjoint (T i₁) (T i₂) :=
    fun i₁ hi₁ i₂ hi₂ ↦ by
    by_cases hd : Disjoint (T i₁) (T i₂)
    · exact Or.inr hd
    · left; obtain ⟨r, hr₁, hr₂⟩ := Finset.not_disjoint_iff.mp hd
      exact (hT_eq_of_mem i₁ hi₁ r hr₁).symm.trans (hT_eq_of_mem i₂ hi₂ r hr₂)
  have hT_card2 : ∀ i ∈ S_na, (T i).card = 2 := fun i hi ↦ by
    obtain ⟨J, hJb, hJT, hJ_sub, hsuppJ, _, _⟩ := exists_basic_familyT_of_mem_supp_asoc1 b hb
      (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    exact (basicIdeal_natBasis_and_codim_ann b hb hJ_sub).2.symm.trans (hcod_all J hJb hJT hsuppJ)
  let Classes : Finset (Finset ι) := S_na.image T
  let m : ℕ := Classes.card
  let eC : Fin m ≃ Classes := (Finset.equivFin Classes).symm
  have hblock : ∀ p : Fin m, ∃ (i₀ i₁ : ι) (f₀ f₁ : A),
      i₀ ∈ (eC p).1 ∧ i₁ ∈ (eC p).1 ∧ (eC p).1 = {i₀, i₁} ∧
      f₀ ∈ supportIdeal b hb (oneDimAbelianSocle K A) ∧
      f₁ ∈ supportIdeal b hb (oneDimAbelianSocle K A) ∧
      (∀ r : ι, b r * b r ≠ 0 → r ≠ i₀ → r ≠ i₁ →
        b.repr f₀ r = 0 ∧ b.repr f₁ r = 0 ∧ f₀ * b r = 0 ∧ f₁ * b r = 0) ∧
      b.repr f₀ i₀ ≠ 0 ∧ b.repr f₀ i₁ = 0 ∧ b.repr f₁ i₀ = 0 ∧ b.repr f₁ i₁ ≠ 0 ∧
      b i₀ ∈ Submodule.span K ({f₀, f₁} : Set A) ⊔ (annihilatorIdeal K A).toSubmodule ∧
      b i₁ ∈ Submodule.span K ({f₀, f₁} : Set A) ⊔ (annihilatorIdeal K A).toSubmodule ∧
      f₀ * f₀ = f₀ + f₁ ∧ f₁ * f₁ = -(f₀ + f₁) ∧ f₀ * f₁ = 0 ∧ f₁ * f₀ = 0 := fun p ↦ by
    obtain ⟨i_rep, hi_rep, hT_rep⟩ := Finset.mem_image.mp (eC p).2
    obtain ⟨i₀, i₁, hne, hpair⟩ := Finset.card_eq_two.mp (hT_rep ▸ hT_card2 i_rep hi_rep)
    have hi₀_mem : i₀ ∈ (eC p).1 := hpair ▸ Finset.mem_insert_self i₀ _
    have hi₁_mem : i₁ ∈ (eC p).1 := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₁)
    have hi₀_na : i₀ ∈ S_na := hT_sub i_rep hi_rep (hT_rep ▸ hi₀_mem)
    have hi₁_na : i₁ ∈ S_na := hT_sub i_rep hi_rep (hT_rep ▸ hi₁_mem)
    have hfilt : T i₀ = {i₀, i₁} :=
      ((hT_eq_of_mem i_rep hi_rep i₀ (hT_rep ▸ hi₀_mem)).trans hT_rep).trans hpair
    obtain ⟨f₀, f₁, hf⟩ := exists_tk2_block_pair b hb hne (Finset.mem_filter.mp hi₀_na).1
      (Finset.mem_filter.mp hi₁_na).1 (Finset.mem_filter.mp hi₀_na).2
      (Finset.mem_filter.mp hi₁_na).2 hfilt
    exact ⟨i₀, i₁, f₀, f₁, hi₀_mem, hi₁_mem, hpair, hf⟩
  choose i₀ i₁ f₀ f₁ hi₀_mem hi₁_mem hpair hf₀_I hf₁_I hother hrepr00 hrepr01 hrepr10 hrepr11
    hbi0_span hbi1_span hf0_sq hf1_sq hf01 hf10 using hblock
  have hdisj_ne : ∀ p q : Fin m, p ≠ q → Disjoint (eC p).1 (eC q).1 := fun p q hpq ↦ by
    obtain ⟨ip, hip, hTp⟩ := Finset.mem_image.mp (eC p).2
    obtain ⟨iq, hiq, hTq⟩ := Finset.mem_image.mp (eC q).2
    have hneC : T ip ≠ T iq :=
      fun h ↦ hpq (eC.injective (Subtype.ext (hTp.symm.trans (h.trans hTq))))
    rw [← hTp, ← hTq]; exact (hT_disj ip hip iq hiq).resolve_left hneC
  have horth : ∀ p q : Fin m, p ≠ q →
      f₀ p * f₀ q = 0 ∧ f₀ p * f₁ q = 0 ∧ f₁ p * f₀ q = 0 ∧ f₁ p * f₁ q = 0 := fun p q hpq ↦ by
    have hdisj := hdisj_ne p q hpq
    have hmul0 : ∀ (a c : A),
        (∀ r : ι, b r * b r ≠ 0 → r ≠ i₀ p → r ≠ i₁ p → a * b r = 0) →
        (∀ r : ι, b r * b r ≠ 0 → r ≠ i₀ q → r ≠ i₁ q → b.repr c r = 0) →
        a * c = 0 := fun a c ha hc ↦ by
      rw [hb.comm, hb.mul_eq_sum_support]; refine Finset.sum_eq_zero fun r hr ↦ ?_
      by_cases hrsq : b r * b r = 0
      · rw [hrsq, smul_zero]
      · by_cases hrq : r ∈ (eC q).1
        · have hrp : r ∉ (eC p).1 := Finset.disjoint_right.mp hdisj hrq
          have h0 : b.repr a r • (b r * b r) = 0 := by
            rw [← hb.mul_basis_eq_smul_mul_self a r]
            exact ha r hrsq (fun h ↦ hrp (h ▸ hi₀_mem p)) (fun h ↦ hrp (h ▸ hi₁_mem p))
          rw [mul_smul, h0, smul_zero]
        · exact absurd (hc r hrsq (fun h ↦ hrq (h ▸ hi₀_mem q)) (fun h ↦ hrq (h ▸ hi₁_mem q)))
            (mem_support_iff.mp hr)
    exact ⟨hmul0 (f₀ p) (f₀ q) (fun r h1 h2 h3 ↦ (hother p r h1 h2 h3).2.2.1)
        (fun r h1 h2 h3 ↦ (hother q r h1 h2 h3).1),
      hmul0 (f₀ p) (f₁ q) (fun r h1 h2 h3 ↦ (hother p r h1 h2 h3).2.2.1)
        (fun r h1 h2 h3 ↦ (hother q r h1 h2 h3).2.1),
      hmul0 (f₁ p) (f₀ q) (fun r h1 h2 h3 ↦ (hother p r h1 h2 h3).2.2.2)
        (fun r h1 h2 h3 ↦ (hother q r h1 h2 h3).1),
      hmul0 (f₁ p) (f₁ q) (fun r h1 h2 h3 ↦ (hother p r h1 h2 h3).2.2.2)
        (fun r h1 h2 h3 ↦ (hother q r h1 h2 h3).2.1)⟩
  let Φ : (Fin m → OfMatrix (tk2Matrix K)) →ₙₐ[K] A :=
    { toFun := fun g ↦ ∑ p : Fin m, (g p 0 • f₀ p + g p 1 • f₁ p)
      map_zero' := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        change (0 : OfMatrix (tk2Matrix K)) 0 • f₀ p + (0 : OfMatrix (tk2Matrix K)) 1 • f₁ p = 0
        rw [ofMatrix_zero_apply, ofMatrix_zero_apply, zero_smul, zero_smul, add_zero]
      map_add' := fun g h ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by
          simp only [Pi.add_apply, ofMatrix_add_apply, add_smul]; abel
      map_smul' := fun r g ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Pi.smul_apply, ofMatrix_smul_apply, smul_add, smul_smul]; rfl
      map_mul' := fun g h ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single p]
        · rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
            smul_mul_smul_comm, hf0_sq p, hf1_sq p, hf01 p, hf10 p, smul_zero, smul_zero, add_zero,
            zero_add, smul_neg, ← sub_eq_add_neg, ← sub_smul]
          have h0 : (g * h) p 0 = g p 0 * h p 0 - g p 1 * h p 1 := by
            change (g p * h p) 0 = _; rw [ofMatrix_mul_apply, Fin.sum_univ_two]
            simp [tk2Matrix_apply]; ring
          have h1 : (g * h) p 1 = g p 0 * h p 0 - g p 1 * h p 1 := by
            change (g p * h p) 1 = _; rw [ofMatrix_mul_apply, Fin.sum_univ_two]
            simp [tk2Matrix_apply]; ring
          rw [h0, h1, smul_add]
        · intro q _ hqp
          obtain ⟨h00, h01, h10, h11⟩ := horth p q hqp.symm
          rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
            smul_mul_smul_comm, h00, h01, h10, h11, smul_zero, smul_zero, smul_zero, smul_zero,
            add_zero, add_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim }
  have hi_sq : ∀ p : Fin m, b (i₀ p) * b (i₀ p) ≠ 0 ∧ b (i₁ p) * b (i₁ p) ≠ 0 := fun p ↦ by
    obtain ⟨ip, hip, hTp⟩ := Finset.mem_image.mp (eC p).2
    exact ⟨(Finset.mem_filter.mp (hT_sub ip hip (hTp ▸ hi₀_mem p))).2,
      (Finset.mem_filter.mp (hT_sub ip hip (hTp ▸ hi₁_mem p))).2⟩
  have hΦ_repr : ∀ (g : Fin m → OfMatrix (tk2Matrix K)) (p : Fin m),
      b.repr (Φ g) (i₀ p) = g p 0 * b.repr (f₀ p) (i₀ p) ∧
      b.repr (Φ g) (i₁ p) = g p 1 * b.repr (f₁ p) (i₁ p) := fun g p ↦ by
    constructor
    · change b.repr (∑ q : Fin m, (g q 0 • f₀ q + g q 1 • f₁ q)) (i₀ p) = _
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single p]
      · simp [hrepr10 p]
      · intro q _ hqp
        have hrq : i₀ p ∉ (eC q).1 := Finset.disjoint_left.mp (hdisj_ne p q hqp.symm) (hi₀_mem p)
        have h := hother q (i₀ p) (hi_sq p).1 (fun h ↦ hrq (h ▸ hi₀_mem q))
          (fun h ↦ hrq (h ▸ hi₁_mem q))
        simp [h.1, h.2.1]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    · change b.repr (∑ q : Fin m, (g q 0 • f₀ q + g q 1 • f₁ q)) (i₁ p) = _
      rw [map_sum, Finset.sum_apply', Finset.sum_eq_single p]
      · simp [hrepr01 p]
      · intro q _ hqp
        have hrq : i₁ p ∉ (eC q).1 := Finset.disjoint_left.mp (hdisj_ne p q hqp.symm) (hi₁_mem p)
        have h := hother q (i₁ p) (hi_sq p).2 (fun h ↦ hrq (h ▸ hi₀_mem q))
          (fun h ↦ hrq (h ▸ hi₁_mem q))
        simp [h.1, h.2.1]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
  have hΦ_inj : Function.Injective Φ := fun g₁ g₂ hEq ↦ by
    have h0 : Φ (g₁ - g₂) = 0 := by rw [map_sub, hEq, sub_self]
    funext p j
    have ⟨h0p, h1p⟩ := hΦ_repr (g₁ - g₂) p; rw [h0, map_zero, Finsupp.zero_apply] at h0p h1p
    fin_cases j
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h0p.symm).resolve_right (hrepr00 p))
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1p.symm).resolve_right (hrepr11 p))
  let Ksub : NonUnitalSubalgebra K A := Φ.range
  let invΦ : Ksub → (Fin m → OfMatrix (tk2Matrix K)) := fun x ↦ x.2.choose
  have hinv_spec : ∀ x : Ksub, Φ (invΦ x) = x.1 := fun x ↦ x.2.choose_spec
  let eK : Ksub ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K)) :=
    { toFun := invΦ, invFun := fun g ↦ ⟨Φ g, ⟨g, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext (hinv_spec x)
      right_inv := fun g ↦ hΦ_inj (hinv_spec ⟨Φ g, ⟨g, rfl⟩⟩)
      map_add' := fun x y ↦ hΦ_inj (by rw [hinv_spec, map_add, hinv_spec, hinv_spec]; rfl)
      map_smul' := fun r x ↦ hΦ_inj (by rw [hinv_spec, map_smul, hinv_spec]; rfl)
      map_mul' := fun x y ↦ hΦ_inj (by rw [hinv_spec, map_mul, hinv_spec, hinv_spec]; rfl) }
  have h2m : 2 * m ≤ Module.finrank K A := by
    have : ∀ _ : Fin m, FiniteDimensional K (OfMatrix (tk2Matrix K)) :=
      fun _ ↦ finiteDimensional_ofMatrix (tk2Matrix K)
    have h1 := (toLinearEquiv eK).finrank_eq
    have h2 : Module.finrank K (Fin m → OfMatrix (tk2Matrix K)) = 2 * m := by
      rw [Module.finrank_pi_fintype]; simp [finrank_ofMatrix, mul_comm]
    rw [h2] at h1; exact h1 ▸ Submodule.finrank_le Ksub.toSubmodule
  have hK_disj : Ksub.toSubmodule ⊓ (annihilatorIdeal K A).toSubmodule = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨⟨g, rfl⟩, hxA⟩
    have hsupp_sub := (mem_annihilator_iff_support_subset K A b hb).mp
      (toSubmodule_annihilatorIdeal K A ▸ hxA)
    have hg0 : g = 0 := by
      funext p j; have ⟨h0p, h1p⟩ := hΦ_repr g p
      fin_cases j
      · have hr0 : b.repr (Φ g) (i₀ p) = 0 := by
          by_contra hnz; exact (hi_sq p).1 (hsupp_sub (i₀ p) (mem_support_iff.mpr hnz))
        rw [hr0] at h0p; exact (mul_eq_zero.mp h0p.symm).resolve_right (hrepr00 p)
      · have hr1 : b.repr (Φ g) (i₁ p) = 0 := by
          by_contra hnz; exact (hi_sq p).2 (hsupp_sub (i₁ p) (mem_support_iff.mpr hnz))
        rw [hr1] at h1p; exact (mul_eq_zero.mp h1p.symm).resolve_right (hrepr11 p)
    rw [hg0, map_zero]; exact Submodule.zero_mem _
  have hK_le_I : Ksub.toSubmodule ≤ (supportIdeal b hb (oneDimAbelianSocle K A)).toSubmodule := by
    rintro _ ⟨g, rfl⟩
    change (∑ p : Fin m, (g p 0 • f₀ p + g p 1 • f₁ p)) ∈
      (supportIdeal b hb (oneDimAbelianSocle K A)).toSubmodule
    exact (supportIdeal b hb _).toSubmodule.sum_mem fun p _ ↦ (supportIdeal b hb _).add_mem
      ((supportIdeal b hb _).smul_mem _ (hf₀_I p)) ((supportIdeal b hb _).smul_mem _ (hf₁_I p))
  have hK_sup_I : Ksub.toSubmodule ⊔ (annihilatorIdeal K A).toSubmodule =
      (supportIdeal b hb (oneDimAbelianSocle K A)).toSubmodule := by
    have hann_le_I : (annihilatorIdeal K A).toSubmodule ≤
        (supportIdeal b hb (oneDimAbelianSocle K A)).toSubmodule :=
      le_supportIdeal b hb (oneDimAbelianSocle K A) |>.trans'
        (by rw [eq_def_asoc1 b hb]; exact le_sup_right)
    refine le_antisymm (sup_le hK_le_I hann_le_I) ?_
    rw [toSubmodule_supportIdeal, Submodule.span_le]; rintro _ ⟨i, hiS₁, rfl⟩
    by_cases hisq : b i * b i = 0
    · refine Submodule.mem_sup_right ?_
      rw [toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb]
      exact Submodule.subset_span ⟨i, hisq, rfl⟩
    · have hi_na : i ∈ S_na := Finset.mem_filter.mpr ⟨hiS₁, hisq⟩
      let p : Fin m := eC.symm ⟨T i, Finset.mem_image_of_mem T hi_na⟩
      have hi_mem : i ∈ ({i₀ p, i₁ p} : Finset ι) := by
        rw [← hpair p, congrArg Subtype.val (eC.apply_symm_apply _)]; exact hT_self i hi_na
      have hf_K : ∀ j : Fin 2, (if j = 0 then f₀ p else f₁ p) ∈ Ksub.toSubmodule := fun j ↦ by
        let g : Fin m → OfMatrix (tk2Matrix K) :=
          Pi.single (M := fun _ : Fin m ↦ OfMatrix (tk2Matrix K)) p (stdBasis (tk2Matrix K) j)
        refine ⟨g, ?_⟩
        change (∑ q : Fin m, (g q 0 • f₀ q + g q 1 • f₁ q)) = _
        rw [Finset.sum_eq_single p]
        · fin_cases j <;> simp [g, stdBasis_apply]
        · intro q _ hqp
          have h0 : g q = 0 := Pi.single_eq_of_ne hqp _
          rw [h0, ofMatrix_zero_apply, ofMatrix_zero_apply, zero_smul, zero_smul, add_zero]
        · intro hp; exact (hp (Finset.mem_univ p)).elim
      have hspan_le : Submodule.span K ({f₀ p, f₁ p} : Set A) ≤ Ksub.toSubmodule :=
        Submodule.span_le.mpr (by rintro _ (rfl | rfl); exacts [hf_K 0, hf_K 1])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
      rcases hi_mem with h | h
      · rw [h]; exact sup_le_sup_right hspan_le _ (hbi0_span p)
      · rw [h]; exact sup_le_sup_right hspan_le _ (hbi1_span p)
  exact ⟨Ksub, m, h2m, hK_disj, hK_sup_I, ⟨eK⟩⟩

private lemma supportIdeal_asoc1_eq_top_of_splitsOver [Finite ι] [FiniteDimensional K A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsupp : submoduleSupport b (supersolvableNilradical K A).toSubmodule =
      submoduleSupport b (⊤ : Submodule K A))
    (hsplit : SplitsOverIdeal K (oneDimAbelianSocle K A))
    (hN1_eq : supersolvableSeries b 1 = oneDimAbelianSocle K A) :
    supportIdeal b hb (oneDimAbelianSocle K A) = ⊤ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨U, hcompl⟩ := (splitsOverIdeal_iff K _).mp hsplit
  let S₁ := submoduleSupport b (oneDimAbelianSocle K A).toSubmodule
  let I := supportIdeal b hb (oneDimAbelianSocle K A)
  have hdecom : ∀ i : ι, ∃ u ∈ U, ∃ w ∈ oneDimAbelianSocle K A, u = b i + w := fun i ↦ by
    rcases Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top : b i ∈ _) with
      ⟨u, huU, s, hsA, hbi⟩
    exact ⟨u, huU, -s, neg_mem hsA, by rw [← hbi]; abel⟩
  choose u huU w hwA hu_eq using hdecom
  by_contra hI_ne
  by_cases hCaseA : ∃ k : ι, k ∉ S₁ ∧ w k ∉ annihilatorIdeal K A
  · obtain ⟨k, hkS₁, hwk_ann⟩ := hCaseA
    have hex_r : ∃ r ∈ support b (w k), b r * b r ≠ 0 := by
      by_contra hno; push Not at hno; apply hwk_ann
      rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
        mem_annihilator_iff_support_subset K A b hb]; exact hno
    obtain ⟨r, hr_wk, hr_sq⟩ := hex_r
    have hrS₁ : r ∈ S₁ := mem_submoduleSupport_iff.mpr ⟨w k, hwA k, hr_wk⟩
    have hur_I : u r ∈ I := by
      rw [hu_eq r]; refine I.add_mem ?_ (le_supportIdeal b hb (oneDimAbelianSocle K A) (hwA r))
      rw [← Ideal.mem_toSubmodule, toSubmodule_supportIdeal]; exact Submodule.subset_span ⟨r, hrS₁,
        rfl⟩
    have hur_bk : u r * b k = 0 := by
      have hsub : support b (u r) ⊆ S₁ :=
        (mem_span_image_iff_support_subset b _ (u r)).mp (toSubmodule_supportIdeal b hb _ ▸ hur_I)
      refine hb.mul_eq_zero_of_disjoint_support ?_
      rw [support_basis]; exact Finset.disjoint_singleton_right.mpr fun h ↦ hkS₁ (hsub h)
    have hprod_eq : u r * u k = b.repr (w k) r • (b r * b r) := by
      calc u r * u k = u r * (b k + w k) := by rw [hu_eq k]
        _ = u r * b k + u r * w k := mul_add _ _ _
        _ = (b r + w r) * w k := by rw [hur_bk, zero_add, hu_eq r]
        _ = b r * w k + w r * w k := add_mul _ _ _
        _ = b r * w k := by rw [isAbelian_oneDimAbelianSocle _ (hwA r) _ (hwA k), add_zero]
        _ = b.repr (w k) r • (b r * b r) := by rw [hb.comm, hb.mul_basis_eq_smul_mul_self]
    have hprod0 : u r * u k = 0 := (Submodule.mem_bot K).mp (hcompl.inf_eq_bot ▸
      ⟨U.mul_mem (huU r) (huU k), hprod_eq ▸ (oneDimAbelianSocle K A).smul_mem _
        (mul_self_mem_asoc1_of_mem_supp_asoc1 b hb hrS₁)⟩)
    rw [hprod_eq] at hprod0
    exact hr_sq ((smul_eq_zero.mp hprod0).resolve_left (mem_support_iff.mp hr_wk))
  · push Not at hCaseA
    have hN1_lt_N2 : supersolvableSeries b 1 < supersolvableSeries b 2 := by
      refine lt_of_le_of_ne (supersolvableSeries_mono b (by omega)) fun heq ↦ hI_ne ?_
      obtain ⟨r, hr1, hstab⟩ := exists_supersolvableSeries_stabilizes b
      have hsnil_eq : supersolvableNilradical K A = oneDimAbelianSocle K A := by
        rw [supersolvableNilradical_eq_supersolvableSeries_of_stabilizes b hb
          (hstab (r + 1) (Nat.le_succ r)), supersolvableSeries_eq_of_succ_eq b heq r hr1, hN1_eq]
      rw [eq_top_iff]; intro x _
      rw [← Ideal.mem_toSubmodule, toSubmodule_supportIdeal, ← hsnil_eq, hsupp]
      exact (mem_span_image_iff_support_subset b _ x).mpr fun i hi ↦
        mem_submoduleSupport_iff.mpr ⟨x, Submodule.mem_top, hi⟩
    have hex_gen : ∃ v : A, IsStepGenerator b (supersolvableSeries b 1) v := by
      by_contra hno; push Not at hno; apply hN1_lt_N2.ne
      have hemp : {J : Ideal K A | ∃ (v : A) (hv : IsStepGenerator b (supersolvableSeries b 1) v),
          J = stepIdeal b (supersolvableSeries b 1) v hv} = ∅ := by
        ext J; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨v, hv, _⟩; exact hno v hv
      conv_rhs => rw [show (2 : ℕ) = 1 + 1 by rfl, supersolvableSeries_succ, supersolvableStep_def,
        hemp, sSup_empty, sup_bot_eq]
    obtain ⟨v, hv⟩ := hex_gen
    have hdisj_v : ∀ r ∈ support b v, r ∉ S₁ := fun r hr hrS₁ ↦
      Finset.disjoint_left.mp hv.disjoint_support hr (hN1_eq.symm ▸ hrS₁)
    have hwi_ann : ∀ r ∈ support b v, w r ∈ annihilatorIdeal K A := fun r hr ↦
      hCaseA r (hdisj_v r hr)
    have hur_mul : ∀ r ∈ support b v, u r * u r = b r * b r := fun r hr ↦ by
      have hwa := (mem_annihilatorIdeal_iff K A).mp (hwi_ann r hr)
      rw [hu_eq r, add_mul, (hwa _).1, add_zero, mul_add, (hwa _).2, add_zero]
    by_cases hann : (supersolvableSeries b 1).mkQ v ∈ annihilator K (A ⧸ supersolvableSeries b 1)
    · have hv0 : v ≠ 0 := fun h0 ↦
        ((isStepGenerator_iff b _ v).mp hv).1 (h0 ▸ (supersolvableSeries b 1).zero_mem)
      obtain ⟨k, hk_v⟩ := (support_nonempty_iff (b := b)).mpr hv0
      have hbk0 : b k * b k = 0 := (Submodule.mem_bot K).mp (hcompl.inf_eq_bot ▸
        ⟨hur_mul k hk_v ▸ U.mul_mem (huU k) (huU k),
         hN1_eq ▸ (stepIdeal_eq_span_of_mem_ann b hb _ v hv hann).1 k hk_v⟩)
      have hbk_asoc : b k ∈ oneDimAbelianSocle K A := by
        have hle : annihilatorIdeal K A ≤ oneDimAbelianSocle K A := by
          rw [eq_def_asoc1 b hb]; exact le_sup_right
        refine hle ?_; rw [← Ideal.mem_toSubmodule, toSubmodule_annihilatorIdeal,
          annihilator_eq_span_mul_self_eq_zero K A b hb]
        exact Submodule.subset_span ⟨k, hbk0, rfl⟩
      exact hdisj_v k hk_v (mem_submoduleSupport_iff.mpr ⟨b k, hbk_asoc, by simp⟩)
    · let N₁ := supersolvableSeries b 1
      let vU : A := ∑ r ∈ support b v, b.repr v r • u r
      let zv : A := ∑ r ∈ support b v, b.repr v r • w r
      have hvU_U : vU ∈ U := U.toSubmodule.sum_mem fun r _ ↦ U.smul_mem _ (huU r)
      have hzv_ann : zv ∈ annihilatorIdeal K A :=
        (annihilatorIdeal K A).toSubmodule.sum_mem fun r hr ↦
          (annihilatorIdeal K A).smul_mem _ (hwi_ann r hr)
      have hvU_eq : vU = v + zv := by
        dsimp only [vU, zv]
        calc (∑ r ∈ support b v, b.repr v r • u r)
            = ∑ r ∈ support b v, (b.repr v r • b r + b.repr v r • w r) :=
              Finset.sum_congr rfl fun r _ ↦ by rw [hu_eq r, smul_add]
          _ = v + ∑ r ∈ support b v, b.repr v r • w r := by
              rw [Finset.sum_add_distrib, sum_support_smul_basis b v]
      have hzv_mul : ∀ a : A, zv * a = 0 ∧ a * zv = 0 := fun a ↦
        (mem_annihilatorIdeal_iff K A).mp hzv_ann a
      have hvv0 : v * v = 0 := by
        have hvU_sq : vU * vU = v * v := by
          rw [hvU_eq, add_mul, (hzv_mul _).1, add_zero, mul_add, (hzv_mul _).2, add_zero]
        exact (Submodule.mem_bot K).mp (hcompl.inf_eq_bot ▸
          ⟨hvU_sq ▸ U.mul_mem hvU_U hvU_U, hN1_eq ▸ ((isStepGenerator_iff b N₁ v).mp hv).2.1⟩)
      have hbr_mod : ∀ r : support b v, ∃ (t : K) (m : A), m ∈ N₁ ∧ b r.1 * b r.1 = t • v + m :=
        fun r ↦ isStepGenerator_mul_eq_smul_add_mod hv hb (Submodule.subset_span ⟨r.1, r.2,
          rfl⟩) (b r.1)
      choose t m hmN hbr_eq using hbr_mod
      have hex_k0 : ∃ k₀ ∈ support b v, N₁.mkQ (b k₀ * b k₀) ≠ 0 := by
        by_contra hno; push Not at hno; apply hann; rw [mem_annihilator_iff]; intro a
        obtain ⟨y, rfl⟩ := N₁.mkQ_surjective a
        have hmw : N₁.mkQ v * N₁.mkQ y = 0 := by
          rw [← map_mul N₁.mkQ, Ideal.mkQ_eq_zero_iff, hb.mul_eq_sum_support]
          exact N₁.toSubmodule.sum_mem fun r hr ↦
            N₁.smul_mem _ (Ideal.mkQ_eq_zero_iff.mp (hno r hr))
        exact ⟨hmw, by rw [← map_mul N₁.mkQ, hb.comm, map_mul, hmw]⟩
      obtain ⟨k₀, hk₀_v, hk₀_ne⟩ := hex_k0
      let r₀ : support b v := ⟨k₀, hk₀_v⟩
      have ht₀_ne : t r₀ ≠ 0 := fun h0 ↦ hk₀_ne <| by
        rw [hbr_eq r₀, h0, zero_smul, zero_add]; exact Ideal.mkQ_eq_zero_iff.mpr (hmN r₀)
      let x₀ : A := b k₀ * b k₀
      have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hk₀_ne (by dsimp only [x₀] at h0; rw [h0, map_zero])
      have hx₀_U : x₀ ∈ U :=
        show b k₀ * b k₀ ∈ U from hur_mul k₀ hk₀_v ▸ U.mul_mem (huU k₀) (huU k₀)
      have hx₀_eq : x₀ = t r₀ • vU := by
        have hdiff_asoc : x₀ - t r₀ • vU ∈ oneDimAbelianSocle K A := by
          rw [show x₀ - t r₀ • vU = m r₀ - t r₀ • zv by
            dsimp only [x₀]; rw [hbr_eq r₀, hvU_eq, smul_add]; abel]
          have hann_le : annihilatorIdeal K A ≤ oneDimAbelianSocle K A := by
            rw [eq_def_asoc1 b hb]; exact le_sup_right
          exact sub_mem (hN1_eq ▸ hmN r₀) ((oneDimAbelianSocle K A).smul_mem _ (hann_le hzv_ann))
        exact sub_eq_zero.mp ((Submodule.mem_bot K).mp
          (hcompl.inf_eq_bot ▸ ⟨U.sub_mem hx₀_U (U.smul_mem _ hvU_U), hdiff_asoc⟩))
      have hbr_prop : ∀ r : support b v, b r.1 * b r.1 = ((t r₀)⁻¹ * t r) • x₀ := fun r ↦ by
        let lam_r := b.repr v r.1 * t r; let lam_0 := b.repr v k₀ * t r₀
        let d : A := lam_r • u k₀ - lam_0 • u r.1
        have hvd_eq : vU * d =
            (lam_r * b.repr v k₀) • (b k₀ * b k₀) - (lam_0 * b.repr v r.1) • (b r.1 * b r.1) := by
          have hwk₀ := (mem_annihilatorIdeal_iff K A).mp (hwi_ann k₀ hk₀_v)
          have hwr := (mem_annihilatorIdeal_iff K A).mp (hwi_ann r.1 r.2)
          dsimp only [d]
          rw [hvU_eq, add_mul, (hzv_mul _).1, add_zero, mul_sub, mul_smul_comm, mul_smul_comm,
            hu_eq k₀, hu_eq r.1, mul_add, mul_add, (hwk₀ v).2, (hwr v).2, add_zero, add_zero,
            hb.mul_basis_eq_smul_mul_self v k₀, hb.mul_basis_eq_smul_mul_self v r.1, smul_smul,
              smul_smul]
        have hvd_asoc : vU * d ∈ oneDimAbelianSocle K A := by
          rw [hvd_eq, hbr_eq r₀, hbr_eq r, smul_add, smul_add, smul_smul, smul_smul,
            show lam_r * b.repr v k₀ * t r₀ =
              lam_0 * b.repr v r.1 * t r by dsimp only [lam_r, lam_0]; ring,
            add_sub_add_left_eq_sub]
          exact sub_mem ((oneDimAbelianSocle K A).smul_mem _ (hN1_eq ▸ hmN r₀))
            ((oneDimAbelianSocle K A).smul_mem _ (hN1_eq ▸ hmN r))
        have hvd0 : vU * d = 0 := (Submodule.mem_bot K).mp (hcompl.inf_eq_bot ▸
          ⟨U.mul_mem hvU_U (U.sub_mem (U.smul_mem _ (huU k₀)) (U.smul_mem _ (huU r.1))), hvd_asoc⟩)
        rw [hvd_eq, sub_eq_zero] at hvd0
        have hne_vr : b.repr v r.1 * b.repr v k₀ ≠ 0 :=
          mul_ne_zero (mem_support_iff.mp r.2) (mem_support_iff.mp hk₀_v)
        have hstep : ((b.repr v r.1 * b.repr v k₀) * t r) • x₀ =
            ((b.repr v r.1 * b.repr v k₀) * t r₀) • (b r.1 * b r.1) := by
          dsimp only [x₀, lam_r, lam_0] at hvd0 ⊢; convert hvd0 using 2 <;> ring
        have hstep2 : t r • x₀ = t r₀ • (b r.1 * b r.1) := by
          have h := congrArg ((b.repr v r.1 * b.repr v k₀)⁻¹ • ·) hstep
          rw [smul_smul, smul_smul, inv_mul_cancel_left₀ hne_vr, inv_mul_cancel_left₀ hne_vr] at h
          exact h
        have h := congrArg ((t r₀)⁻¹ • ·) hstep2.symm
        rw [smul_smul, smul_smul, inv_mul_cancel₀ ht₀_ne, one_smul] at h
        exact h
      have hx₀_sq : x₀ * x₀ = 0 := by
        rw [hx₀_eq, smul_mul_smul_comm, hvU_eq, add_mul, (hzv_mul _).1, add_zero, mul_add,
          (hzv_mul _).2, add_zero, hvv0, smul_zero]
      have hx₀_ideal : ∀ a : A, x₀ * a ∈ K ∙ x₀ := fun a ↦ by
        have hxa : x₀ * a = t r₀ • ∑ r ∈ (support b v).attach,
            (b.repr v r.1 * b.repr a r.1) • (b r.1 * b r.1) := by
          rw [hx₀_eq, hvU_eq, smul_add, add_mul, smul_mul_assoc, smul_mul_assoc,
            (hzv_mul a).1, smul_zero, add_zero, hb.mul_eq_sum_support,
            ← Finset.sum_attach (support b v)]
        rw [hxa]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ ?_)
        rw [hbr_prop r, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      let L : Ideal K A := Ideal.ofMulMem (K ∙ x₀)
        (fun a _ hx ↦ by
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [mul_smul_comm, hb.comm]; exact Submodule.smul_mem _ c (hx₀_ideal a))
        (fun _ hx a ↦ by
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hx₀_ideal a))
      have hL_asoc : L ≤ oneDimAbelianSocle K A := le_sSup
        ⟨fun x hx y hy ↦ by
          change x ∈ K ∙ x₀ at hx; change y ∈ K ∙ x₀ at hy
          rcases Submodule.mem_span_singleton.mp hx with ⟨c₁, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨c₂, rfl⟩
          rw [smul_mul_smul_comm, hx₀_sq, smul_zero],
         by change Module.finrank K (K ∙ x₀) = 1; exact finrank_span_singleton hx₀_ne⟩
      exact hx₀_ne ((Submodule.mem_bot K).mp
        (hcompl.inf_eq_bot ▸ ⟨hx₀_U, hL_asoc (Submodule.subset_span (Set.mem_singleton x₀))⟩))

/-- **Theorem `th:equiv_frat`** (`frattini_evolution.tex:615-663`): for a finite-dimensional
evolution algebra `A` over a field `K` with `(2 : K) ≠ 0` and natural basis `b` satisfying
`supp(snil(A)) = supp(A)`, the following four assertions are equivalent:
1. `A` is `φ`-free (`IsPhiFree K A`);
2. `A` splits over `Asoc₁(A)` (`SplitsOverIdeal K (oneDimAbelianSocle K A)`);
3. `A` splits over `ann(A)` with a complement isomorphic to `(Fin m → E_2(1, -1))`
   (`2 * m ≤ dim A`);
4. `snil(A)` is abelian and `snil(A) = N¹(A)`. -/
theorem th_equiv_frat [Finite ι] [FiniteDimensional K A] (h2 : (2 : K) ≠ 0)
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hsupp : submoduleSupport b (supersolvableNilradical K A).toSubmodule =
      submoduleSupport b (⊤ : Submodule K A)) :
    List.TFAE
      [ IsPhiFree K A,
        SplitsOverIdeal K (oneDimAbelianSocle K A),
        ∃ (Ksub : NonUnitalSubalgebra K A) (m : ℕ),
          2 * m ≤ Module.finrank K A ∧
          IsCompl Ksub.toSubmodule (annihilatorIdeal K A).toSubmodule ∧
          Nonempty (Ksub ≃ₙₐ[K] (Fin m → OfMatrix (tk2Matrix K))),
        (∀ x ∈ supersolvableNilradical K A, ∀ y ∈ supersolvableNilradical K A, x * y = 0) ∧
          supersolvableNilradical K A = supersolvableSeries b 1 ] := by
  tfae_have 1 → 2 := fun hphi ↦
    (splitsOverIdeal_iff K _).mpr <|
      lem_frat2 (oneDimAbelianSocle K A) isAbelian_oneDimAbelianSocle
        (by rw [(isPhiFree_iff K A).mp hphi, bot_inf_eq])
  tfae_have 2 → 3 := fun hsplit ↦ by
    have hcod_all : ∀ J : Ideal K A, IsBasicIdeal b J → IsFamilyT K J →
        submoduleSupport b J.toSubmodule =
          submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) →
        Module.finrank K (J ⧸ (annihilatorIdeal K J).toSubmodule) = 2 :=
      fun _ hJb hJT hsuppJ ↦ codim_ann_eq_two_of_splitsOver_asoc1 b hb hsplit hJb hJT hsuppJ
    have hN1_eq : supersolvableSeries b 1 = oneDimAbelianSocle K A := by
      refine le_antisymm ?_ (oneDimAbelianSocle_le_supersolvableSeries_one b hb)
      rw [eq_def_n1_repaired b hb]
      refine sup_le (iSup₂_le fun J ⟨hJb, hJT, hsuppJ⟩ ↦
          mapBasicSubideal_nilradical_le_asoc1_of_codim_two b hb hJb hJT
            (hcod_all J hJb hJT hsuppJ)) ?_
      rw [eq_def_asoc1 b hb]; exact le_sup_right
    have hI_top : supportIdeal b hb (oneDimAbelianSocle K A) = ⊤ :=
      supportIdeal_asoc1_eq_top_of_splitsOver b hb hsupp hsplit hN1_eq
    obtain ⟨Ksub, m, h2m, hdisj, hsup, he⟩ := exists_tk2_blocks_of_codim_two b hb hcod_all
    rw [hI_top, Ideal.toSubmodule_top] at hsup
    exact ⟨Ksub, m, h2m, isCompl_iff.mpr ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hsup⟩, he⟩
  tfae_have 3 → 1 := by
    rintro ⟨Ksub, m, _, hcompl, he⟩
    obtain ⟨e⟩ := equiv_pi_tk2_prod_ann_of_split hcompl he
    have hann_ab : NonAssocAlgebra.IsAbelian K (annihilatorIdeal K A) :=
      (isAbelian_iff_mul_eq_zero K _).mpr fun x y ↦
        Subtype.ext ((mem_annihilatorIdeal_iff K A).mp x.2 y.1).1
    exact (isPhiFree_congr e).mpr
      ((isPhiFree_pi_fin (isPhiFree_ofMatrix_tk2Matrix h2) m).prod hann_ab.isPhiFree)
  tfae_have 3 → 4 := by
    rintro ⟨Ksub, m, _, hcompl, he⟩
    obtain ⟨e⟩ := equiv_pi_tk2_prod_ann_of_split hcompl he
    have hann_ab : NonAssocAlgebra.IsAbelian K (annihilatorIdeal K A) :=
      (isAbelian_iff_mul_eq_zero K _).mpr fun x y ↦
        Subtype.ext ((mem_annihilatorIdeal_iff K A).mp x.2 y.1).1
    have hphi : IsPhiFree K A := (isPhiFree_congr e).mpr
      ((isPhiFree_pi_fin (isPhiFree_ofMatrix_tk2Matrix h2) m).prod hann_ab.isPhiFree)
    have hEvo : IsEvolutionAlgebra K A := IsEvolutionAlgebra.of_basis b hb
    have hsnil_ab : ∀ x ∈ supersolvableNilradical K A, ∀ y ∈ supersolvableNilradical K A,
        x * y = 0 :=
      isAbelian_of_isNilpotent_of_equiv_pi_tk2_prod_ann h2 e
        (isNilpotent_supersolvableNilradical hEvo)
    have hmul_bot : mulSubmodule K (supersolvableNilradical K A).toSubmodule
        (supersolvableNilradical K A).toSubmodule = ⊥ :=
      le_bot_iff.mp (mulSubmodule_le_iff.mpr fun x hx y hy ↦ (Submodule.mem_bot K).mpr
        (hsnil_ab x hx y hy))
    have hsnil_asoc : supersolvableNilradical K A = oneDimAbelianSocle K A :=
      (th_phi_free1 hEvo hphi).2 (hmul_bot ▸
        ⟨fun _ _ hx ↦ by rw [(Submodule.mem_bot K).mp hx, mul_zero]; exact Submodule.zero_mem _,
         fun _ hx _ ↦ by rw [(Submodule.mem_bot K).mp hx, zero_mul]; exact Submodule.zero_mem _⟩)
    exact (prop_snil_ab h2 b hb).mp hsnil_asoc
  tfae_have 4 → 3 := fun h4 ↦ by
    have hsnil_asoc : supersolvableNilradical K A = oneDimAbelianSocle K A :=
      (prop_snil_ab h2 b hb).mpr h4
    have hcod_all : ∀ J : Ideal K A, IsBasicIdeal b J → IsFamilyT K J →
        submoduleSupport b J.toSubmodule =
          submoduleSupport b ((squareSubmodule K J).map (Ideal.homToLinearMap J.subtype)) →
        Module.finrank K (J ⧸ (annihilatorIdeal K J).toSubmodule) = 2 := by
      intro J hJb hJT hsuppJ
      have : FiniteDimensional K J := inferInstanceAs (FiniteDimensional K J.toSubmodule)
      have hle_snil : mapBasicSubideal b hb hJb (nilradical K J) ≤ supersolvableNilradical K A := by
        rw [h4.2, eq_def_n1_repaired b hb]
        exact le_trans (le_iSup₂ (f := fun (I : Ideal K A)
          (hI : IsBasicIdeal b I ∧ IsFamilyT K I ∧
            submoduleSupport b I.toSubmodule =
              submoduleSupport b ((squareSubmodule K I).map (Ideal.homToLinearMap I.subtype))) ↦
            mapBasicSubideal b hb hI.1 (nilradical K I)) J ⟨hJb, hJT, hsuppJ⟩) le_sup_left
      have hnil_ab : ∀ x ∈ nilradical K J, ∀ y ∈ nilradical K J, x * y = 0 := fun x hx y hy ↦
        Subtype.ext <| h4.1 x.1
          (hle_snil ((mem_mapBasicSubideal_iff b hb hJb _).mpr ⟨x, hx, rfl⟩))
          y.1 (hle_snil ((mem_mapBasicSubideal_iff b hb hJb _).mpr ⟨y, hy, rfl⟩))
      exact ((th_nilrad_abelian hJT h2).out 5 1).mp hnil_ab
    have hI_top : supportIdeal b hb (oneDimAbelianSocle K A) = ⊤ := by
      rw [eq_top_iff]; intro x _
      rw [← Ideal.mem_toSubmodule, toSubmodule_supportIdeal, ← hsnil_asoc, hsupp]
      exact (mem_span_image_iff_support_subset b _ x).mpr fun i hi ↦
        mem_submoduleSupport_iff.mpr ⟨x, Submodule.mem_top, hi⟩
    obtain ⟨Ksub, m, h2m, hdisj, hsup, he⟩ := exists_tk2_blocks_of_codim_two b hb hcod_all
    rw [hI_top, Ideal.toSubmodule_top] at hsup
    exact ⟨Ksub, m, h2m, isCompl_iff.mpr ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr hsup⟩, he⟩
  tfae_finish

end EquivFrat

end Papers.arxiv_2507_01935
