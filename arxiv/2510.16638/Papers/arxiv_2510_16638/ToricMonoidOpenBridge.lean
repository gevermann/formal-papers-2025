module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import PaperLib.AlgebraicGeometry.Toric.OrbitClosure
public import Papers.arxiv_2510_16638.Defs
public import Papers.arxiv_2510_16638.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.SemidirectProduct
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Basic

import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# Open-Immersion, Hopf-Algebra, and Toric Grading Bridges

Open-immersion, Hopf-algebra, and toric grading bridges supporting Section 5 of Nistiuk and
Zaitseva, *Root monoids and active algebraic groups* (`arXiv:2510.16638`), using standard Lean
axioms.

## Main declarations

- `injective_of_isOpenImmersion_specMap`, `exists_isLocalization_away_of_isOpenImmersion_toricRing`
- `coordHopfEquiv`, `coordHopf_counit_tmul`, `coordHopf_comul_one_tmul`,
  `coordHopf_comul_tmul_one`, `coordHopf_bialgEquiv_of_equiv`, `gaSemidirectAction`,
  `gaSemidirectAction_hom_ι`, `gaSemidirectAction_weight`, `gaSemidirectCoord_counit_tmul`,
  `gaSemidirectCoord_comul_one_tmul`, `gaSemidirectCoord_comul_ι_tmul_one`
- `semidirectCoordHopfEquivToricRing`, `semidirectCoordHopfEquivToricRing_comul`,
  `semidirectCoordHopfEquivToricRing_counit`
- `stdLatticeMap`, `stdIntegralLattice`, `stdOrthantFaceCone`, `stdOrthantFaceCone_isRegularCone`,
  `stdOrthantFaceRayEquiv`, `stdOrthantFacePerpEquiv`, `stdDualRayA`, `stdDualRayB`,
  `gaSemidirectCoordEquivStdToricRing`, `gaSemidirectCoordEquivStdToricRing_comul`,
  `subalgebra_graded_and_comul_of_bialgHom`, `semidirectAction_iso_gaSemidirectAction`
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.Toric
open scoped TensorProduct

namespace Papers.arxiv_2510_16638

universe u v w

/-! ### Part 1: Open-Immersion and Localization Bridge -/

section OpenImmersionBridge

private theorem charMonomial_sum {K N V α : Type*} [CommSemiring K] [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (s : Finset α) (f : α → dualSemigroup hi τ) :
    charMonomial K (∑ x ∈ s, f x) = ∏ x ∈ s, charMonomial K (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, charMonomial_add, ih]

/-- If $\mathrm{Spec}\,f : \mathrm{Spec}\,S \to \mathrm{Spec}\,R$ is an open immersion, $R$ is a
domain, and $S$ is nontrivial, then $f : R \to S$ is injective. -/
theorem injective_of_isOpenImmersion_specMap {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [Nontrivial S] (f : R →+* S)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom f))) : Function.Injective f := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  have hq : Spec.map (CommRingCat.ofHom f) ⟨m, hm.isPrime⟩ ∈
      Set.range (Spec.map (CommRingCat.ofHom f)) := ⟨⟨m, hm.isPrime⟩, rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hqr, hrU⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open
      hq (IsOpenImmersion.isOpen_range (Spec.map (CommRingCat.ofHom f)))
  have hr0 : r ≠ 0 := fun h0 =>
    (hqr : r ∉ (Spec.map (CommRingCat.ofHom f) ⟨m, hm.isPrime⟩).asIdeal) (h0 ▸ Ideal.zero_mem _)
  have hbot : (⊥ : Ideal R).IsPrime :=
    ⟨by simp, fun {a b} hab => by simpa [Ideal.mem_bot] using hab⟩
  obtain ⟨p, hp⟩ := hrU (show (⟨⊥, hbot⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen r
    from by change r ∉ (⊥ : Ideal R); simpa [Ideal.mem_bot] using hr0)
  rw [injective_iff_map_eq_zero]; intro x hx
  have hcomap : Ideal.comap f p.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal hp
  have hxmem : x ∈ Ideal.comap f p.asIdeal := by rw [Ideal.mem_comap, hx]; exact p.asIdeal.zero_mem
  rw [hcomap, Ideal.mem_bot] at hxmem; exact hxmem

private theorem toricRing_isDomain {K N V : Type*} [Field K] [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (τ : PointedCone ℝ V) :
    IsDomain (ToricRing K hi τ) := by
  have hprime : (⊥ : Ideal (ToricRing K hi τ)).IsPrime := by
    rw [← orbitIdeal_bot K hi τ]; exact orbitIdeal_isPrime K hi bot_le
  have _ : Nontrivial (ToricRing K hi τ) := ⟨⟨0, 1, fun h01 =>
    hprime.ne_top (Ideal.eq_top_of_isUnit_mem ⊥ (h01 ▸ Ideal.zero_mem ⊥) isUnit_one)⟩⟩
  have _ : NoZeroDivisors (ToricRing K hi τ) := ⟨fun {a b} hab => by
    simpa [Ideal.mem_bot] using hprime.mem_or_mem (show a * b ∈ (⊥ : Ideal _) from hab)⟩
  exact NoZeroDivisors.to_isDomain _

private theorem toricRing_mul_charMonomial_coeff {K N V : Type*} [CommRing K] [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
    (s : ToricRing K hi τ) (v u : dualSemigroup hi τ) :
    (s * charMonomial K u).coeff (v + u) = s.coeff v := by
  classical
  rw [charMonomial_def, AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single v]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; simp
  · intro w _ hne; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp [show w + u ≠ v + u from fun h => hne (add_right_cancel h)]
  · intro hv; simp [Finsupp.notMem_support_iff.mp hv]

/-- If $A \subseteq K[S_\tau]$ is a $\mathbb{T}$-graded $K$-subalgebra whose spectrum inclusion
$\mathrm{Spec}\,K[S_\tau] \to \mathrm{Spec}\,A$ is an open immersion, then $K[S_\tau]$ is the
principal localization of $A$ away from some character monomial $\chi^w \in A$. -/
theorem exists_isLocalization_away_of_isOpenImmersion_toricRing {K N V : Type*} [Field K]
    [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) {τ : PointedCone ℝ V} (hτ : IsToricCone i τ)
    (A : Subalgebra K (ToricRing K hi τ))
    (hgrad : ∀ f ∈ A, ∀ u : dualSemigroup hi τ, AddMonoidAlgebra.single u (f.coeff u) ∈ A)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom A.val.toRingHom))) :
    ∃ (w : dualSemigroup hi τ) (hw : charMonomial K w ∈ A),
      IsLocalization.Away (⟨charMonomial K w, hw⟩ : A) (ToricRing K hi τ) := by
  classical
  have _ : IsDomain (ToricRing K hi τ) := toricRing_isDomain hi τ
  let S := ToricRing K hi τ; let f : A →+* S := A.val.toRingHom
  let p : PrimeSpectrum S := ⟨orbitIdeal K hi τ τ, orbitIdeal_isPrime K hi le_rfl⟩
  let q : PrimeSpectrum A := PrimeSpectrum.comap f p
  have _ : p.asIdeal.IsPrime := p.isPrime; have _ : q.asIdeal.IsPrime := q.isPrime
  let stalkA := (Spec.structureSheaf A).presheaf.stalk q
  let stalkS := (Spec.structureSheaf S).presheaf.stalk p
  have _ : IsIso (Scheme.Hom.stalkMap (Spec.map (CommRingCat.ofHom f)) p) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (Spec.map (CommRingCat.ofHom f)) p
  let g : stalkA →+* stalkS := (Scheme.Hom.stalkMap (Spec.map (CommRingCat.ofHom f)) p).hom
  have hsurj : Function.Surjective g :=
    (ConcreteCategory.bijective_of_isIso
      (Scheme.Hom.stalkMap (Spec.map (CommRingCat.ofHom f)) p)).2
  let _ : Algebra A stalkA := StructureSheaf.stalkAlgebra A q
  let _ : Algebra S stalkS := StructureSheaf.stalkAlgebra S p
  have _ : IsLocalization.AtPrime stalkA q.asIdeal := StructureSheaf.IsLocalization.to_stalk A q
  have _ : IsLocalization.AtPrime stalkS p.asIdeal := StructureSheaf.IsLocalization.to_stalk S p
  have hstep : ∀ u : dualSemigroup hi τ,
      ∃ v : dualSemigroupPerp hi τ τ, charMonomial K v.1 ∈ A ∧ charMonomial K (v.1 + u) ∈ A := by
    intro u; obtain ⟨x, hx⟩ := hsurj (algebraMap S stalkS (charMonomial K u))
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj q.asIdeal.primeCompl x
    have hcomm : ∀ z : A, g (algebraMap A stalkA z) = algebraMap S stalkS (f z) :=
      stalkMap_toStalk_apply (CommRingCat.ofHom f) p
    have hmul : algebraMap S stalkS (charMonomial K u * f s.1) = algebraMap S stalkS (f a) := by
      have h1 := congrArg g hxs; rw [map_mul g, hx, hcomm s.1, hcomm a, ← map_mul] at h1; exact h1
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists p.asIdeal.primeCompl stalkS).mp hmul
    have ht0 : t.1 ≠ 0 := fun h0 => t.2 (h0.symm ▸ p.asIdeal.zero_mem)
    have heq : s.1.1 * charMonomial K u = a.1 := by
      simpa [f, mul_comm] using mul_left_cancel₀ ht0 ht
    have hs_not : s.1.1 ∉ orbitIdeal K hi τ τ := s.2
    rw [mem_orbitIdeal_iff K hi le_rfl] at hs_not; push Not at hs_not; obtain ⟨v, hv⟩ := hs_not
    refine ⟨v, ?_, ?_⟩
    · simpa [charMonomial_def, AddMonoidAlgebra.smul_single, inv_mul_cancel₀ hv] using
        A.smul_mem (hgrad s.1.1 s.1.2 v.1) (s.1.1.coeff v.1)⁻¹
    · have h1 := hgrad a.1 a.2 (v.1 + u); rw [← heq, toricRing_mul_charMonomial_coeff] at h1
      simpa [charMonomial_def, AddMonoidAlgebra.smul_single, inv_mul_cancel₀ hv] using
        A.smul_mem h1 (s.1.1.coeff v.1)⁻¹
  choose v hv_mem hvu_mem using hstep; obtain ⟨S₀, hS₀⟩ := hτ.rational.fg_dualSemigroup hi
  let wPerp : dualSemigroupPerp hi τ τ := ∑ u ∈ S₀, v u; let w : dualSemigroup hi τ := wPerp.1
  have hw_eq : w = ∑ u ∈ S₀, (v u).1 := map_sum (dualSemigroupPerp hi τ τ).subtype v S₀
  have hw : charMonomial K w ∈ A := by
    rw [hw_eq, charMonomial_sum]; exact A.prod_mem fun u _ => hv_mem u
  have hclear_mon : ∀ u, ∃ n : ℕ, charMonomial K w ^ n * charMonomial K u ∈ A := fun u =>
    AddSubsemigroup.closure_induction (fun x hx => ⟨1, by
      rw [pow_one, ← charMonomial_add,
        show w + x = (∑ u' ∈ S₀.erase x, (v u').1) + ((v x).1 + x) by
          rw [hw_eq, ← Finset.add_sum_erase S₀ (fun t => (v t).1) hx]; abel,
        charMonomial_add, charMonomial_sum]
      exact A.mul_mem (A.prod_mem fun u' _ => hv_mem u') (hvu_mem x)⟩)
      (fun x y _ _ ⟨nx, hnx⟩ ⟨ny, hny⟩ => ⟨nx + ny, by
        rw [pow_add, charMonomial_add, show charMonomial K w ^ nx * charMonomial K w ^ ny *
            (charMonomial K x * charMonomial K y) = (charMonomial K w ^ nx * charMonomial K x) *
              (charMonomial K w ^ ny * charMonomial K y) by ring]
        exact A.mul_mem hnx hny⟩)
      (show u ∈ AddSubsemigroup.closure (S₀ : Set (dualSemigroup hi τ)) by rw [hS₀]; trivial)
  have hclear : ∀ x : S, ∃ n : ℕ, charMonomial K w ^ n * x ∈ A := toricRing_induction_linear
    ⟨0, by simp [A.zero_mem]⟩
    (fun a b ⟨na, hna⟩ ⟨nb, hnb⟩ => ⟨na + nb, by
      rw [mul_add, pow_add, show charMonomial K w ^ na * charMonomial K w ^ nb * a =
          charMonomial K w ^ nb * (charMonomial K w ^ na * a) by ring,
        show charMonomial K w ^ na * charMonomial K w ^ nb * b =
          charMonomial K w ^ na * (charMonomial K w ^ nb * b) by ring]
      exact A.add_mem (A.mul_mem (A.pow_mem hw nb) hna) (A.mul_mem (A.pow_mem hw na) hnb)⟩)
    (fun u c => let ⟨n, hn⟩ := hclear_mon u; ⟨n, by
      rw [show AddMonoidAlgebra.single u c = c • charMonomial K u by
        simp [charMonomial_def, AddMonoidAlgebra.smul_single], mul_smul_comm]
      exact A.smul_mem hn c⟩)
  have hw_unit : IsUnit (charMonomial K w) := by
    have hneg : -w.1 ∈ dualSemigroup hi τ := (mem_dualSemigroup hi _).mpr fun y hy => by
      rw [map_neg, LinearMap.neg_apply, mem_dualSemigroupPerp_iff.mp wPerp.2 y hy, neg_zero]
    refine isUnit_iff_exists_inv.mpr ⟨charMonomial K ⟨-w.1, hneg⟩, ?_⟩
    rw [← charMonomial_add, show w + ⟨-w.1, hneg⟩ = 0 from by ext n; simp, charMonomial_zero]
  refine ⟨w, hw, IsLocalization'.mk ⟨fun ⟨_, n, h⟩ => h ▸ hw_unit.pow n, fun x =>
    let ⟨n, hn⟩ := hclear x; ⟨⟨⟨charMonomial K w ^ n * x, hn⟩, ⟨⟨charMonomial K w, hw⟩ ^ n, n,
      rfl⟩⟩, by change x * charMonomial K w ^ n = charMonomial K w ^ n * x; ring⟩,
    fun hab => ⟨1, by simpa using Subtype.ext hab⟩⟩⟩

end OpenImmersionBridge

/-! ### Part 2: Canonical Semidirect Hopf Algebra -/

section CanonicalSemidirectHopf

open TauCeti.CommHopfAlgCat TauCeti.GrpObj.Action
open scoped CategoryTheory.MonObj

/-- Transparent $K$-algebra equivalence $(H \otimes_K T) \simeq_K A.\mathrm{coordinateHopfAlgebra}$
identifying pure tensors with elements of the coordinate Hopf algebra of a group-object action. -/
@[expose] noncomputable def coordHopfEquiv {K : Type u} [Field K] {H T : CommHopfAlgCat.{u} K}
    (A : TauCeti.GrpObj.Action T.grpObj H.grpObj) : (H ⊗[K] T) ≃ₐ[K] A.coordinateHopfAlgebra :=
  AlgEquiv.refl

private theorem comul_eq_conv_mul {K : Type u} [Field K] (H : CommHopfAlgCat.{u} K) (x : H) :
    Coalgebra.comul (R := K) x =
      (WithConv.toConv (Algebra.TensorProduct.includeLeft : H →ₐ[K] H ⊗[K] H) *
        WithConv.toConv (Algebra.TensorProduct.includeRight : H →ₐ[K] H ⊗[K] H)).ofConv x :=
  (LinearMap.congr_fun (show (Algebra.TensorProduct.lmul' K).toLinearMap.comp (TensorProduct.map
      (Algebra.TensorProduct.includeLeft : H →ₐ[K] H ⊗[K] H).toLinearMap
      (Algebra.TensorProduct.includeRight : H →ₐ[K] H ⊗[K] H).toLinearMap) = LinearMap.id from
    TensorProduct.ext' fun _ _ => by simp) (Coalgebra.comul (R := K) x)).symm

private theorem lift_unop_hom {K : Type u} [CommRing K] {A B C : CommAlgCat.{u} K}
    (f : Opposite.op C ⟶ Opposite.op A) (g : Opposite.op C ⟶ Opposite.op B) :
    (CartesianMonoidalCategory.lift f g).unop.hom =
      Algebra.TensorProduct.lift f.unop.hom g.unop.hom (fun _ _ => Commute.all _ _) := by
  apply Algebra.TensorProduct.ext'; intro a b
  have h1 : (CartesianMonoidalCategory.lift f g).unop.hom (a ⊗ₜ[K] 1) = f.unop.hom a :=
    congrArg (fun m => m.unop.hom a) (CartesianMonoidalCategory.lift_fst f g)
  have h2 : (CartesianMonoidalCategory.lift f g).unop.hom (1 ⊗ₜ[K] b) = g.unop.hom b :=
    congrArg (fun m => m.unop.hom b) (CartesianMonoidalCategory.lift_snd f g)
  change (CartesianMonoidalCategory.lift f g).unop.hom (a ⊗ₜ[K] b) = f.unop.hom a * g.unop.hom b
  rw [← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, h1, h2]; simp

section ActionFormulas
variable {K : Type u} [Field K] {H T : CommHopfAlgCat.{u} K}
variable (A : TauCeti.GrpObj.Action T.grpObj H.grpObj)

private theorem coordHopf_eval_left (X : (CommAlgCat K)ᵒᵖ)
    (p : WithConv (A.coordinateHopfAlgebra →ₐ[K] X.unop)) (h : H) :
    (grpObjPointsMulEquiv H X
      ((A.pointMulEquiv X) ((grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p)).left).ofConv
        h = p.ofConv (coordHopfEquiv A (h ⊗ₜ[K] (1 : T))) := by
  let m : X ⟶ MonoidalCategoryStruct.tensorObj H.grpObj T.grpObj :=
    (grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p
  change (grpObjPointsMulEquiv H X ((A.pointMulEquiv X) m).left).ofConv h = _
  rw [grpObjPointsMulEquiv_apply, pointMulEquiv_left, unop_comp, WithConv.ofConv_toConv,
    CommAlgCat.hom_comp, AlgHom.comp_apply,
    show m.unop.hom = p.ofConv by
      change ((grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p).unop.hom = _
      rw [grpObjPointsMulEquiv_symm_apply]; rfl]; rfl

private theorem coordHopf_eval_right (X : (CommAlgCat K)ᵒᵖ)
    (p : WithConv (A.coordinateHopfAlgebra →ₐ[K] X.unop)) (t : T) :
    (grpObjPointsMulEquiv T X
      ((A.pointMulEquiv X) ((grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p)).right).ofConv
        t = p.ofConv (coordHopfEquiv A ((1 : H) ⊗ₜ[K] t)) := by
  let m : X ⟶ MonoidalCategoryStruct.tensorObj H.grpObj T.grpObj :=
    (grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p
  change (grpObjPointsMulEquiv T X ((A.pointMulEquiv X) m).right).ofConv t = _
  rw [grpObjPointsMulEquiv_apply, pointMulEquiv_right, unop_comp, WithConv.ofConv_toConv,
    CommAlgCat.hom_comp, AlgHom.comp_apply,
    show m.unop.hom = p.ofConv by
      change ((grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm p).unop.hom = _
      rw [grpObjPointsMulEquiv_symm_apply]; rfl]; rfl

private theorem coordHopf_inr_tmul_one (h : H) :
    A.coordinateInr.hom (coordHopfEquiv A (h ⊗ₜ[K] (1 : T))) =
      algebraMap K T (Coalgebra.counit (R := K) h) := by
  let L : CommAlgCat K := .of K T; let g : WithConv (T →ₐ[K] L) := .toConv (.id K T)
  have h1 := congrArg (fun p => (grpObjPointsMulEquiv H (.op L) p.left).ofConv h)
    (A.pointMulEquiv_mapDomain_coordinateInr L g)
  change (grpObjPointsMulEquiv H (.op L) ((A.pointMulEquiv (.op L))
      ((grpObjPointsMulEquiv A.coordinateHopfAlgebra (.op L)).symm
        (A.coordinateInr.hom.mapDomain g))).left).ofConv h =
    (grpObjPointsMulEquiv H (.op L) 1).ofConv h at h1
  rw [coordHopf_eval_left, map_one, BialgHom.mapDomain_apply] at h1; exact h1

private theorem coordHopf_inr_one_tmul (t : T) :
    A.coordinateInr.hom (coordHopfEquiv A ((1 : H) ⊗ₜ[K] t)) = t := by
  let L : CommAlgCat K := .of K T; let g : WithConv (T →ₐ[K] L) := .toConv (.id K T)
  have h1 := congrArg (fun p => (grpObjPointsMulEquiv T (.op L) p.right).ofConv t)
    (A.pointMulEquiv_mapDomain_coordinateInr L g)
  change (grpObjPointsMulEquiv T (.op L) ((A.pointMulEquiv (.op L))
      ((grpObjPointsMulEquiv A.coordinateHopfAlgebra (.op L)).symm
        (A.coordinateInr.hom.mapDomain g))).right).ofConv t =
    (grpObjPointsMulEquiv T (.op L) ((grpObjPointsMulEquiv T (.op L)).symm g)).ofConv t at h1
  rw [coordHopf_eval_right, MulEquiv.apply_symm_apply, BialgHom.mapDomain_apply] at h1; exact h1

/-- Explicit counit formula on the coordinate Hopf algebra of any group-object action:
$\varepsilon(h \otimes t) = \varepsilon_H(h) \varepsilon_T(t)$. -/
theorem coordHopf_counit_tmul (h : H) (t : T) :
    Coalgebra.counit (R := K) (A := A.coordinateHopfAlgebra) (coordHopfEquiv A (h ⊗ₜ[K] t)) =
      Coalgebra.counit (R := K) h * Coalgebra.counit (R := K) t := by
  let X : (CommAlgCat K)ᵒᵖ := .op (.of K K)
  let e := (grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm.trans (A.pointMulEquiv X)
  have h1L : (1 : WithConv (A.coordinateHopfAlgebra →ₐ[K] K)).ofConv
      (coordHopfEquiv A (h ⊗ₜ[K] (1 : T))) = Coalgebra.counit (R := K) h := by
    rw [← coordHopf_eval_left A X 1 h]; change (grpObjPointsMulEquiv H X (e 1).left).ofConv h = _
    rw [map_one e]; change (grpObjPointsMulEquiv H X 1).ofConv h = _; rw [map_one]; rfl
  have h1R : (1 : WithConv (A.coordinateHopfAlgebra →ₐ[K] K)).ofConv
      (coordHopfEquiv A ((1 : H) ⊗ₜ[K] t)) = Coalgebra.counit (R := K) t := by
    rw [← coordHopf_eval_right A X 1 t]; change (grpObjPointsMulEquiv T X (e 1).right).ofConv t = _
    rw [map_one e]; change (grpObjPointsMulEquiv T X 1).ofConv t = _; rw [map_one]; rfl
  change (1 : WithConv (A.coordinateHopfAlgebra →ₐ[K] K)).ofConv (coordHopfEquiv A (h ⊗ₜ[K] t)) = _
  rw [show coordHopfEquiv A (h ⊗ₜ[K] t) = coordHopfEquiv A (h ⊗ₜ[K] (1 : T)) *
      coordHopfEquiv A ((1 : H) ⊗ₜ[K] t) by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, h1L, h1R]

/-- Explicit comultiplication formula on the right factor $1 \otimes t$ of the coordinate Hopf
algebra of a group-object action. -/
theorem coordHopf_comul_one_tmul (t : T) :
    Coalgebra.comul (R := K) (A := A.coordinateHopfAlgebra) (coordHopfEquiv A ((1 : H) ⊗ₜ[K] t)) =
      TensorProduct.map
        ((coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeRight).toLinearMap
        ((coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeRight).toLinearMap
        (Coalgebra.comul (R := K) t) := by
  let B := A.coordinateHopfAlgebra ⊗[K] A.coordinateHopfAlgebra
  let X : (CommAlgCat K)ᵒᵖ := .op (.of K B)
  let e := (grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm.trans (A.pointMulEquiv X)
  let pL : WithConv (A.coordinateHopfAlgebra →ₐ[K] B) := .toConv Algebra.TensorProduct.includeLeft
  let pR : WithConv (A.coordinateHopfAlgebra →ₐ[K] B) := .toConv Algebra.TensorProduct.includeRight
  have hconv := congrArg (fun m => (grpObjPointsMulEquiv T X m).ofConv t)
    (show (e (pL * pR)).right = (e pL).right * (e pR).right by rw [map_mul]; rfl)
  rw [map_mul (grpObjPointsMulEquiv T X)] at hconv
  rw [comul_eq_conv_mul A.coordinateHopfAlgebra, ← coordHopf_eval_right A X (pL * pR) t]
  change (grpObjPointsMulEquiv T X (e (pL * pR)).right).ofConv t = _; rw [hconv]
  let incR : T →ₐ[K] A.coordinateHopfAlgebra :=
    (coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeRight
  let jL : T →ₐ[K] B := (Algebra.TensorProduct.includeLeft : A.coordinateHopfAlgebra →ₐ[K] B).comp
    incR
  let jR : T →ₐ[K] B := (Algebra.TensorProduct.includeRight : A.coordinateHopfAlgebra →ₐ[K] B).comp
    incR
  change (Algebra.TensorProduct.lmul' K).toLinearMap (TensorProduct.map
      (grpObjPointsMulEquiv T X (e pL).right).ofConv.toLinearMap
      (grpObjPointsMulEquiv T X (e pR).right).ofConv.toLinearMap (Coalgebra.comul (R := K) t)) = _
  rw [show (grpObjPointsMulEquiv T X (e pL).right).ofConv = jL from
        AlgHom.ext fun x => coordHopf_eval_right A X pL x,
      show (grpObjPointsMulEquiv T X (e pR).right).ofConv = jR from
        AlgHom.ext fun x => coordHopf_eval_right A X pR x]
  exact LinearMap.congr_fun (show (Algebra.TensorProduct.lmul' K).toLinearMap ∘ₗ
      TensorProduct.map jL.toLinearMap jR.toLinearMap =
      TensorProduct.map incR.toLinearMap incR.toLinearMap from
    TensorProduct.ext' fun a b => by
      change (incR a ⊗ₜ[K] 1) * (1 ⊗ₜ[K] incR b) = incR a ⊗ₜ[K] incR b; simp)
    (Coalgebra.comul (R := K) t)

/-- Explicit comultiplication formula on the left factor $h \otimes 1$ of the coordinate Hopf
algebra of a group-object action. -/
theorem coordHopf_comul_tmul_one (h : H) :
    let B := A.coordinateHopfAlgebra ⊗[K] A.coordinateHopfAlgebra
    let jL : H →ₐ[K] B := Algebra.TensorProduct.includeLeft.comp
      ((coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeLeft)
    let jT : T →ₐ[K] B := Algebra.TensorProduct.includeLeft.comp
      ((coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeRight)
    let jR : H →ₐ[K] B := Algebra.TensorProduct.includeRight.comp
      ((coordHopfEquiv A).toAlgHom.comp Algebra.TensorProduct.includeLeft)
    let actMap : H →ₐ[K] B :=
      (Algebra.TensorProduct.lift jT jR (fun _ _ => Commute.all _ _)).comp A.hom.unop.hom
    Coalgebra.comul (R := K) (A := A.coordinateHopfAlgebra) (coordHopfEquiv A (h ⊗ₜ[K] (1 : T))) =
      (Algebra.TensorProduct.lmul' K).toLinearMap
        (TensorProduct.map jL.toLinearMap actMap.toLinearMap (Coalgebra.comul (R := K) h)) := by
  intro B jL jT jR actMap
  let X : (CommAlgCat K)ᵒᵖ := .op (.of K B)
  let e := (grpObjPointsMulEquiv A.coordinateHopfAlgebra X).symm.trans (A.pointMulEquiv X)
  let pL : WithConv (A.coordinateHopfAlgebra →ₐ[K] B) := .toConv Algebra.TensorProduct.includeLeft
  let pR : WithConv (A.coordinateHopfAlgebra →ₐ[K] B) := .toConv Algebra.TensorProduct.includeRight
  have hconv := congrArg (fun m => (grpObjPointsMulEquiv H X m).ofConv h)
    (show (e (pL * pR)).left = (e pL).left * A.act (e pL).right (e pR).left by
      rw [map_mul, SemidirectProduct.mul_left, toMulAutHom_apply])
  rw [map_mul (grpObjPointsMulEquiv H X)] at hconv
  rw [comul_eq_conv_mul A.coordinateHopfAlgebra, ← coordHopf_eval_left A X (pL * pR) h]
  change (grpObjPointsMulEquiv H X (e (pL * pR)).left).ofConv h = _; rw [hconv]
  have hact_eq : (grpObjPointsMulEquiv H X (A.act (e pL).right (e pR).left)).ofConv = actMap := by
    rw [grpObjPointsMulEquiv_apply, act_def, unop_comp]
    change (CartesianMonoidalCategory.lift (e pL).right (e pR).left).unop.hom.comp A.hom.unop.hom =
      _
    rw [lift_unop_hom,
      show (e pL).right.unop.hom = jT from AlgHom.ext fun x => by
        have := coordHopf_eval_right A X pL x; rw [grpObjPointsMulEquiv_apply] at this; exact this,
      show (e pR).left.unop.hom = jR from AlgHom.ext fun x => by
        have := coordHopf_eval_left A X pR x; rw [grpObjPointsMulEquiv_apply] at this; exact this]
  change (Algebra.TensorProduct.lmul' K).toLinearMap (TensorProduct.map
      (grpObjPointsMulEquiv H X (e pL).left).ofConv.toLinearMap
      (grpObjPointsMulEquiv H X (A.act (e pL).right (e pR).left)).ofConv.toLinearMap
      (Coalgebra.comul (R := K) h)) = _
  rw [show (grpObjPointsMulEquiv H X (e pL).left).ofConv = jL from
    AlgHom.ext fun x => coordHopf_eval_left A X pL x, hact_eq]

end ActionFormulas

/-- Functoriality of `TauCeti.GrpObj.Action.coordinateHopfAlgebra`: bialgebra isomorphisms on
factors that intertwine the action induce a bialgebra isomorphism of coordinate Hopf algebras. -/
noncomputable def coordHopf_bialgEquiv_of_equiv {K : Type u} [Field K]
    {H₁ H₂ T₁ T₂ : CommHopfAlgCat.{u} K}
    (A₁ : TauCeti.GrpObj.Action T₁.grpObj H₁.grpObj)
    (A₂ : TauCeti.GrpObj.Action T₂.grpObj H₂.grpObj)
    (eH : H₁ ≃ₐc[K] H₂) (eT : T₁ ≃ₐc[K] T₂)
    (hact : ∀ h : H₁,
      Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eH.toAlgEquiv.toAlgHom (A₁.hom.unop.hom h) =
        A₂.hom.unop.hom (eH h)) :
    A₁.coordinateHopfAlgebra ≃ₐc[K] A₂.coordinateHopfAlgebra := by
  let eAlg : A₁.coordinateHopfAlgebra ≃ₐ[K] A₂.coordinateHopfAlgebra :=
    (coordHopfEquiv A₁).symm.trans
      ((Algebra.TensorProduct.congr eH.toAlgEquiv eT.toAlgEquiv).trans (coordHopfEquiv A₂))
  have heAlg : ∀ (h : H₁) (t : T₁), eAlg (coordHopfEquiv A₁ (h ⊗ₜ[K] t)) =
      coordHopfEquiv A₂ (eH h ⊗ₜ[K] eT t) := fun _ _ => rfl
  refine BialgEquiv.ofAlgEquiv eAlg (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_)
  · obtain ⟨y, rfl⟩ := (coordHopfEquiv A₁).surjective x
    exact DFunLike.congr_fun
      (show (Bialgebra.counitAlgHom K A₂.coordinateHopfAlgebra).comp
            (eAlg.toAlgHom.comp (coordHopfEquiv A₁).toAlgHom) =
          (Bialgebra.counitAlgHom K A₁.coordinateHopfAlgebra).comp (coordHopfEquiv A₁).toAlgHom from
        Algebra.TensorProduct.ext' fun h t => by
          change Coalgebra.counit (R := K) (eAlg (coordHopfEquiv A₁ (h ⊗ₜ[K] t))) =
            Coalgebra.counit (R := K) (coordHopfEquiv A₁ (h ⊗ₜ[K] t))
          rw [heAlg, coordHopf_counit_tmul A₂, coordHopf_counit_tmul A₁,
            CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]) y
  · obtain ⟨y, rfl⟩ := (coordHopfEquiv A₁).surjective x
    refine DFunLike.congr_fun
      (show (Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom).comp
            ((Bialgebra.comulAlgHom K A₁.coordinateHopfAlgebra).comp (coordHopfEquiv A₁).toAlgHom) =
          (Bialgebra.comulAlgHom K A₂.coordinateHopfAlgebra).comp
            (eAlg.toAlgHom.comp (coordHopfEquiv A₁).toAlgHom) from
        Algebra.TensorProduct.ext' fun h t => ?_) y
    change Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom
        (Coalgebra.comul (R := K) (coordHopfEquiv A₁ (h ⊗ₜ[K] t))) =
      Coalgebra.comul (R := K) (eAlg (coordHopfEquiv A₁ (h ⊗ₜ[K] t)))
    rw [show coordHopfEquiv A₁ (h ⊗ₜ[K] t) = coordHopfEquiv A₁ (h ⊗ₜ[K] (1 : T₁)) *
        coordHopfEquiv A₁ ((1 : H₁) ⊗ₜ[K] t) by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
      Bialgebra.comul_mul, map_mul, map_mul, Bialgebra.comul_mul]
    congr 1
    · have hcomH : Coalgebra.comul (R := K) (eH h) =
          TensorProduct.map eH.toLinearMap eH.toLinearMap (Coalgebra.comul (R := K) h) :=
        (LinearMap.congr_fun (CoalgHomClass.map_comp_comul eH) h).symm
      rw [heAlg, map_one, coordHopf_comul_tmul_one A₁ h, coordHopf_comul_tmul_one A₂ (eH h), hcomH]
      let iL₁ := (coordHopfEquiv A₁).toAlgHom.comp Algebra.TensorProduct.includeLeft
      let iR₁ := (coordHopfEquiv A₁).toAlgHom.comp Algebra.TensorProduct.includeRight
      let iL₂ := (coordHopfEquiv A₂).toAlgHom.comp Algebra.TensorProduct.includeLeft
      let iR₂ := (coordHopfEquiv A₂).toAlgHom.comp Algebra.TensorProduct.includeRight
      set B₁ := A₁.coordinateHopfAlgebra ⊗[K] A₁.coordinateHopfAlgebra
      set B₂ := A₂.coordinateHopfAlgebra ⊗[K] A₂.coordinateHopfAlgebra
      let jL₁ : H₁ →ₐ[K] B₁ := Algebra.TensorProduct.includeLeft.comp iL₁
      let jT₁ : T₁ →ₐ[K] B₁ := Algebra.TensorProduct.includeLeft.comp iR₁
      let jR₁ : H₁ →ₐ[K] B₁ := Algebra.TensorProduct.includeRight.comp iL₁
      let jL₂ : H₂ →ₐ[K] B₂ := Algebra.TensorProduct.includeLeft.comp iL₂
      let jT₂ : T₂ →ₐ[K] B₂ := Algebra.TensorProduct.includeLeft.comp iR₂
      let jR₂ : H₂ →ₐ[K] B₂ := Algebra.TensorProduct.includeRight.comp iL₂
      let act₁ := (Algebra.TensorProduct.lift jT₁ jR₁ (fun _ _ => .all _ _)).comp A₁.hom.unop.hom
      let act₂ := (Algebra.TensorProduct.lift jT₂ jR₂ (fun _ _ => .all _ _)).comp A₂.hom.unop.hom
      have hcomp_act : ∀ b : H₁,
          Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom (act₁ b) = act₂ (eH b) :=
            fun b => by
        change Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom
            (Algebra.TensorProduct.lift jT₁ jR₁ (fun _ _ => .all _ _) (A₁.hom.unop.hom b)) =
          Algebra.TensorProduct.lift jT₂ jR₂ (fun _ _ => .all _ _) (A₂.hom.unop.hom (eH b))
        rw [← hact b]
        exact DFunLike.congr_fun (show (Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom).comp
            (Algebra.TensorProduct.lift jT₁ jR₁ (fun _ _ => .all _ _)) =
            (Algebra.TensorProduct.lift jT₂ jR₂ (fun _ _ => .all _ _)).comp
              (Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eH.toAlgEquiv.toAlgHom) from
          Algebra.TensorProduct.ext' fun _ _ => by
            simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul,
              Algebra.TensorProduct.map_tmul, jT₁, jR₁, jT₂, jR₂, iL₁, iR₁, iL₂, iR₂,
              Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
              AlgEquiv.toAlgHom_apply, map_mul, heAlg, map_one]; rfl) (A₁.hom.unop.hom b)
      exact LinearMap.congr_fun
        (show (Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom).toLinearMap ∘ₗ
            (Algebra.TensorProduct.lmul' K).toLinearMap ∘ₗ
              TensorProduct.map jL₁.toLinearMap act₁.toLinearMap =
            (Algebra.TensorProduct.lmul' K).toLinearMap ∘ₗ
              TensorProduct.map jL₂.toLinearMap act₂.toLinearMap ∘ₗ
                TensorProduct.map eH.toLinearMap eH.toLinearMap from
          TensorProduct.ext' fun a b => by
            change Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom (jL₁ a * act₁ b) =
              jL₂ (eH a) * act₂ (eH b)
            rw [map_mul, hcomp_act]; simp [jL₁, jL₂, iL₁, iL₂, heAlg]) (Coalgebra.comul (R := K) h)
    · have hcomT : Coalgebra.comul (R := K) (eT t) =
          TensorProduct.map eT.toLinearMap eT.toLinearMap (Coalgebra.comul (R := K) t) :=
        (LinearMap.congr_fun (CoalgHomClass.map_comp_comul eT) t).symm
      rw [heAlg, map_one, coordHopf_comul_one_tmul A₁ t, coordHopf_comul_one_tmul A₂ (eT t), hcomT]
      let iR₁ := (coordHopfEquiv A₁).toAlgHom.comp Algebra.TensorProduct.includeRight
      let iR₂ := (coordHopfEquiv A₂).toAlgHom.comp Algebra.TensorProduct.includeRight
      exact LinearMap.congr_fun
        (show (Algebra.TensorProduct.map eAlg.toAlgHom eAlg.toAlgHom).toLinearMap ∘ₗ
            TensorProduct.map iR₁.toLinearMap iR₁.toLinearMap =
            TensorProduct.map iR₂.toLinearMap iR₂.toLinearMap ∘ₗ
              TensorProduct.map eT.toLinearMap eT.toLinearMap from
          TensorProduct.ext' fun a b => by
            change eAlg (coordHopfEquiv A₁ (1 ⊗ₜ[K] a)) ⊗ₜ[K]
                eAlg (coordHopfEquiv A₁ (1 ⊗ₜ[K] b)) =
              coordHopfEquiv A₂ (1 ⊗ₜ[K] eT a) ⊗ₜ[K] coordHopfEquiv A₂ (1 ⊗ₜ[K] eT b)
            rw [heAlg, heAlg, map_one]) (Coalgebra.comul (R := K) t)

private theorem grpObj_mul_apply {K : Type u} [Field K] {H : CommHopfAlgCat.{u} K}
    {X : (CommAlgCat K)ᵒᵖ} (p q : X ⟶ H.grpObj) (x : H) :
    (p * q).unop.hom x =
      (Algebra.TensorProduct.lmul' K).toLinearMap
        (TensorProduct.map p.unop.hom.toLinearMap q.unop.hom.toLinearMap
          (Coalgebra.comul (R := K) x)) := by
  have hev := congrArg (fun f => f.ofConv x) (map_mul (grpObjPointsMulEquiv H X) p q)
  rw [grpObjPointsMulEquiv_apply, grpObjPointsMulEquiv_apply, grpObjPointsMulEquiv_apply] at hev
  exact hev

/-- The canonical diagonal torus action of $T = \mathrm{Spec}\,K[M]$ on
$U = \mathbb{G}_a^I = \mathrm{Spec}\,\mathrm{Sym}_K(K^I)$ with character weights
$\chi : I \to M$, sending $x_r \mapsto \chi_r \otimes x_r$ on coordinate rings. -/
noncomputable def gaSemidirectAction (K : Type (max u v w)) [Field K]
    (I : Type v) [Fintype I] (M : Type w) [AddCommGroup M] (χ : I → M) :
    TauCeti.GrpObj.Action
      (CommHopfAlgCat.grpObj (CommHopfAlgCat.of K (MonoidAlgebra K (Multiplicative M))))
      (CommHopfAlgCat.grpObj (CommHopfAlgCat.of K (SymmetricAlgebra K (I → K)))) := by
  classical
  let T := CommHopfAlgCat.of K (MonoidAlgebra K (Multiplicative M))
  let U := CommHopfAlgCat.of K (SymmetricAlgebra K (I → K))
  let Iι : I → SymmetricAlgebra K (I → K) := fun r => SymmetricAlgebra.ι K (I → K) (Pi.single r 1)
  let Ts : M → MonoidAlgebra K (Multiplicative M) := fun m =>
    MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)
  let coactAlg : SymmetricAlgebra K (I → K) →ₐ[K]
      (MonoidAlgebra K (Multiplicative M) ⊗[K] SymmetricAlgebra K (I → K)) :=
    SymmetricAlgebra.lift ((Pi.basisFun K I).constr K fun r => Ts (χ r) ⊗ₜ[K] Iι r)
  have hcoact : ∀ r : I, coactAlg (Iι r) = Ts (χ r) ⊗ₜ[K] Iι r := fun r => by
    change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K (I → K) (Pi.basisFun K I r)) = _
    simp [Pi.basisFun_apply]
  refine { hom := (CommAlgCat.ofHom coactAlg).op, one_act := ?_, mul_act := ?_, act_mul := ?_ }
  · intro X n; apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext; apply (Pi.basisFun K I).ext; intro r
    change ((CartesianMonoidalCategory.lift (1 : X ⟶ T.grpObj) n).unop.hom.comp coactAlg) (Iι r) =
      n.unop.hom (Iι r)
    rw [AlgHom.comp_apply, hcoact, lift_unop_hom, Algebra.TensorProduct.lift_tmul,
      show (1 : X ⟶ T.grpObj).unop.hom (Ts (χ r)) = 1 by
        have hev := congrArg (fun p => p.ofConv (Ts (χ r))) (map_one (grpObjPointsMulEquiv T X))
        rw [grpObjPointsMulEquiv_apply] at hev; rw [hev]
        change algebraMap K X.unop (Coalgebra.counit (R := K) (Ts (χ r))) = 1
        simp [Ts], one_mul]
  · intro X g h n; apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext; apply (Pi.basisFun K I).ext; intro r
    change ((CartesianMonoidalCategory.lift (g * h) n).unop.hom.comp coactAlg) (Iι r) =
      ((CartesianMonoidalCategory.lift g
          (CartesianMonoidalCategory.lift h n ≫ (CommAlgCat.ofHom coactAlg).op)).unop.hom.comp
            coactAlg) (Iι r)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hcoact, lift_unop_hom, lift_unop_hom,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      grpObj_mul_apply (H := T),
      show Coalgebra.comul (R := K) (Ts (χ r)) = Ts (χ r) ⊗ₜ[K] Ts (χ r) from
        MonoidAlgebra.comul_single _ _,
      show (CartesianMonoidalCategory.lift h n ≫ (CommAlgCat.ofHom coactAlg).op).unop.hom (Iι r) =
          h.unop.hom (Ts (χ r)) * n.unop.hom (Iι r) by
        change (CartesianMonoidalCategory.lift h n).unop.hom (coactAlg (Iι r)) = _
        rw [hcoact, lift_unop_hom, Algebra.TensorProduct.lift_tmul]]
    simp [mul_assoc]
  · intro X g n m; apply Quiver.Hom.unop_inj; apply CommAlgCat.hom_ext
    apply SymmetricAlgebra.algHom_ext; apply (Pi.basisFun K I).ext; intro r
    change (CartesianMonoidalCategory.lift g (n * m)).unop.hom (coactAlg (Iι r)) =
      (CartesianMonoidalCategory.lift g n ≫ (CommAlgCat.ofHom coactAlg).op *
          CartesianMonoidalCategory.lift g m ≫ (CommAlgCat.ofHom coactAlg).op).unop.hom (Iι r)
    rw [grpObj_mul_apply (H := U), SymmetricAlgebra.comul_ι]
    simp only [map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.lmul'_apply_tmul, map_one, mul_one, one_mul]
    change (CartesianMonoidalCategory.lift g (n * m)).unop.hom (coactAlg (Iι r)) =
      (CartesianMonoidalCategory.lift g n).unop.hom (coactAlg (Iι r)) +
      (CartesianMonoidalCategory.lift g m).unop.hom (coactAlg (Iι r))
    rw [hcoact, lift_unop_hom, lift_unop_hom, lift_unop_hom, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      grpObj_mul_apply (H := U), SymmetricAlgebra.comul_ι]; simp [Iι, mul_add]

section GASemidirectAPI
variable (K : Type (max u v w)) [Field K] (I : Type v) [Fintype I]
variable (M : Type w) [AddCommGroup M] (χ : I → M)

/-- Action of `gaSemidirectAction` on coordinate generators $\iota(e_r) \in \mathrm{Sym}(K^I)$. -/
theorem gaSemidirectAction_hom_ι [DecidableEq I] (r : I) :
    (gaSemidirectAction.{u, v, w} K I M χ).hom.unop.hom
        (SymmetricAlgebra.ι K (I → K) (Pi.single r (1 : K))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (χ r)) (1 : K) ⊗ₜ[K]
        SymmetricAlgebra.ι K (I → K) (Pi.single r (1 : K)) := by
  have h : Pi.single r (1 : K) = Pi.basisFun K I r := by
    ext i; by_cases hi : i = r <;> simp [Pi.basisFun_apply, hi]
  rw [h]; change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K (I → K) (Pi.basisFun K I r)) = _
  simp only [SymmetricAlgebra.lift_ι_apply, Module.Basis.constr_basis]; congr 2

/-- Weight formula for `gaSemidirectAction` under `SymmetricAlgebra.equivMvPolynomial`. -/
theorem gaSemidirectAction_weight (r : I) :
    let eU : SymmetricAlgebra K (I → K) ≃ₐ[K] MvPolynomial I K :=
      SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K I)
    Algebra.TensorProduct.map eU.toAlgHom (AlgHom.id K _)
        (((Algebra.TensorProduct.comm K _ _).toAlgHom.comp
          (gaSemidirectAction.{u, v, w} K I M χ).hom.unop.hom) (eU.symm (MvPolynomial.X r))) =
      MvPolynomial.X r ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd (χ r)) (1 : K) := by
  classical
  intro eU; rw [SymmetricAlgebra.equivMvPolynomial_symm_X]
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
  have hb : Pi.basisFun K I r = Pi.single r (1 : K) := Pi.basisFun_apply K I r
  rw [hb, gaSemidirectAction_hom_ι, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, AlgHom.id_apply, ← hb,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- Explicit counit formula on `(gaSemidirectAction K I M χ).coordinateHopfAlgebra`. -/
theorem gaSemidirectCoord_counit_tmul
    (h : SymmetricAlgebra K (I → K)) (t : MonoidAlgebra K (Multiplicative M)) :
    Coalgebra.counit (R := K) (A := (gaSemidirectAction.{u, v, w} K I M χ).coordinateHopfAlgebra)
        (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ) (h ⊗ₜ[K] t)) =
      Coalgebra.counit (R := K) h * Coalgebra.counit (R := K) t :=
  coordHopf_counit_tmul (gaSemidirectAction.{u, v, w} K I M χ) h t

/-- Explicit comultiplication on torus characters $1 \otimes \chi^m$. -/
theorem gaSemidirectCoord_comul_one_tmul (m : M) :
    let A := gaSemidirectAction.{u, v, w} K I M χ
    Coalgebra.comul (R := K) (A := A.coordinateHopfAlgebra)
        (coordHopfEquiv A ((1 : SymmetricAlgebra K (I → K)) ⊗ₜ[K]
          MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K))) =
      coordHopfEquiv A ((1 : SymmetricAlgebra K (I → K)) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)) ⊗ₜ[K]
      coordHopfEquiv A ((1 : SymmetricAlgebra K (I → K)) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)) := by
  intro A; rw [coordHopf_comul_one_tmul, MonoidAlgebra.comul_single]; simp

/-- Explicit comultiplication on unipotent coordinate generators $\iota(e_r) \otimes 1$. -/
theorem gaSemidirectCoord_comul_ι_tmul_one [DecidableEq I] (r : I) :
    let A := gaSemidirectAction.{u, v, w} K I M χ
    Coalgebra.comul (R := K) (A := A.coordinateHopfAlgebra)
        (coordHopfEquiv A (SymmetricAlgebra.ι K (I → K) (Pi.single r (1 : K)) ⊗ₜ[K]
          (1 : MonoidAlgebra K (Multiplicative M)))) =
      coordHopfEquiv A (SymmetricAlgebra.ι K (I → K) (Pi.single r (1 : K)) ⊗ₜ[K]
        (1 : MonoidAlgebra K (Multiplicative M))) ⊗ₜ[K] (1 : A.coordinateHopfAlgebra) +
      coordHopfEquiv A ((1 : SymmetricAlgebra K (I → K)) ⊗ₜ[K]
        MonoidAlgebra.single (Multiplicative.ofAdd (χ r)) (1 : K)) ⊗ₜ[K]
      coordHopfEquiv A (SymmetricAlgebra.ι K (I → K) (Pi.single r (1 : K)) ⊗ₜ[K]
        (1 : MonoidAlgebra K (Multiplicative M))) := by
  intro A; rw [coordHopf_comul_tmul_one, SymmetricAlgebra.comul_ι]
  simp only [A, map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, AlgEquiv.toAlgHom_apply, map_one,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]
  rw [gaSemidirectAction_hom_ι, Algebra.TensorProduct.lift_tmul]
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end GASemidirectAPI
end CanonicalSemidirectHopf

/-! ### Part 2b: Toric Hopf Algebra Identification -/

section ToricHopfIdentification

section PerpPartLemmas

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable {hi : IsIntegralLattice i} {τ : PointedCone ℝ V} {hτ : IsToricCone i τ}
variable [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
variable (ha : IsDualRaySection hi hτ a)

private theorem perpPart_add_eq (u v : dualSemigroup hi τ) :
    perpPart ha (u + v) = perpPart ha u + perpPart ha v := by
  have hsum : (∑ ρ : ToricRay τ, ((u + v).1 (primitiveGenerator hi hτ ρ)).toNat • a ρ) =
      (∑ ρ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ) +
      (∑ ρ, (v.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ρ _ => ?_
    have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
    have hv0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ v.1).mp v.2 ρ
    rw [show ((u + v).1 (primitiveGenerator hi hτ ρ)).toNat =
        (u.1 (primitiveGenerator hi hτ ρ)).toNat + (v.1 (primitiveGenerator hi hτ ρ)).toNat by
      change (u.1 _ + v.1 _).toNat = _; omega, add_nsmul]
  let rU := ∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ
  let rV := ∑ ρ : ToricRay τ, (v.1 (primitiveGenerator hi hτ ρ)).toNat • a ρ
  have h := (dualSemigroup_decompose ha (u + v)).symm.trans
    (congrArg₂ (· + ·) (dualSemigroup_decompose ha u) (dualSemigroup_decompose ha v))
  rw [hsum] at h
  have hcancel : (⟨(perpPart ha (u + v)).1, conePerpLattice_mem_dualSemigroup _⟩ :
      dualSemigroup hi τ) + (rU + rV) =
      (⟨(perpPart ha u).1, conePerpLattice_mem_dualSemigroup _⟩ +
        ⟨(perpPart ha v).1, conePerpLattice_mem_dualSemigroup _⟩) + (rU + rV) :=
    h.trans (by abel)
  exact Subtype.ext (congrArg (Subtype.val : dualSemigroup hi τ → _) (add_right_cancel hcancel))

private theorem perpPart_zero_eq : perpPart ha 0 = 0 := by
  have h := perpPart_add_eq ha 0 0; rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem perpPart_mem_perp_eq (m : conePerpLattice hi hτ) :
    perpPart ha ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ = m := by
  have h := dualSemigroup_decompose ha ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩
  rw [Finset.sum_eq_zero fun ρ _ => by rw [mem_conePerpLattice_iff.mp m.2 ρ]; simp, add_zero] at h
  exact Subtype.ext (congrArg (Subtype.val : dualSemigroup hi τ → _) h.symm)

private theorem perpPart_section_eq (ρ : ToricRay τ) : perpPart ha (a ρ) = 0 := by
  classical
  have ha' := (isDualRaySection_iff (hi := hi) (hτ := hτ)).mp ha
  have h := dualSemigroup_decompose ha (a ρ)
  rw [Finset.sum_eq_single ρ (fun ρ' _ hne => by simp [ha'.2 ρ ρ' hne])
      (fun hm => absurd (Finset.mem_univ ρ) hm), ha'.1 ρ, Int.toNat_one, one_nsmul] at h
  have hcancel : (⟨(perpPart ha (a ρ)).1, conePerpLattice_mem_dualSemigroup _⟩ :
      dualSemigroup hi τ) + a ρ = 0 + a ρ := h.symm.trans (zero_add _).symm
  exact Subtype.ext (congrArg (Subtype.val : dualSemigroup hi τ → _) (add_right_cancel hcancel))

end PerpPartLemmas

section SemidirectAux

variable (K : Type (max u v w)) [Field K]
variable {N I : Type v} {V M : Type w} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
variable [Fintype I] [AddCommGroup M] {i : N →+ V} {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
variable (hτ : IsToricCone i τ) [Fintype (ToricRay τ)] {a : ToricRay τ → dualSemigroup hi τ}
variable (ha : IsDualRaySection hi hτ a) (eI : ToricRay τ ≃ I) (eM : conePerpLattice hi hτ ≃+ M)
variable (χ : I → M)

private theorem gaCoord_algHom_ext {R : Type*} [CommSemiring R] [Algebra K R] [DecidableEq I]
    {f g : (gaSemidirectAction.{u, v, w} K I M χ).coordinateHopfAlgebra →ₐ[K] R}
    (hU : ∀ j : I,
      f (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          (SymmetricAlgebra.ι K (I → K) (Pi.single j (1 : K)) ⊗ₜ[K] 1)) =
      g (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          (SymmetricAlgebra.ι K (I → K) (Pi.single j (1 : K)) ⊗ₜ[K] 1)))
    (hT : ∀ m : M,
      f (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          (1 ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K))) =
      g (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          (1 ⊗ₜ[K] MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)))) : f = g := by
  let A := gaSemidirectAction.{u, v, w} K I M χ
  have hEq : f.comp (coordHopfEquiv A).toAlgHom = g.comp (coordHopfEquiv A).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply SymmetricAlgebra.algHom_ext; apply (Pi.basisFun K I).ext; intro j
      simpa [Pi.basisFun_apply] using hU j
    · refine MonoidAlgebra.algHom_ext (fun m => ?_) (by ext)
      rw [show m = Multiplicative.ofAdd (Multiplicative.toAdd m) from (ofAdd_toAdd m).symm]
      exact hT (Multiplicative.toAdd m)
  apply AlgHom.ext; intro x; obtain ⟨y, rfl⟩ := (coordHopfEquiv A).surjective x
  exact DFunLike.congr_fun hEq y

private noncomputable def semidirectCoordEquivAux :
    (gaSemidirectAction.{u, v, w} K I M χ).coordinateHopfAlgebra ≃ₐ[K] ToricRing K hi τ := by
  classical
  have ha' := (isDualRaySection_iff (hi := hi) (hτ := hτ)).mp ha
  let A := gaSemidirectAction.{u, v, w} K I M χ
  let Iι : I → SymmetricAlgebra K (I → K) := fun j => SymmetricAlgebra.ι K (I → K) (Pi.single j 1)
  let Ts : M → MonoidAlgebra K (Multiplicative M) := fun m =>
    MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K)
  let toU : SymmetricAlgebra K (I → K) →ₐ[K] ToricRing K hi τ :=
    SymmetricAlgebra.lift ((Pi.basisFun K I).constr K fun j => charMonomial K (a (eI.symm j)))
  let toT : MonoidAlgebra K (Multiplicative M) →ₐ[K] ToricRing K hi τ :=
    MonoidAlgebra.lift K (ToricRing K hi τ) (Multiplicative M)
      { toFun := fun m => let m' := eM.symm (Multiplicative.toAdd m)
          charMonomial K ⟨m'.1, conePerpLattice_mem_dualSemigroup m'⟩
        map_one' := by
          rw [← charMonomial_zero]; exact congrArg (charMonomial K) (Subtype.ext (by simp))
        map_mul' := fun m₁ m₂ => by
          rw [← charMonomial_add]; apply congrArg (charMonomial K); apply Subtype.ext
          change (eM.symm (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)).1 =
            (eM.symm (Multiplicative.toAdd m₁)).1 + (eM.symm (Multiplicative.toAdd m₂)).1
          rw [map_add]; rfl }
  let fwd : A.coordinateHopfAlgebra →ₐ[K] ToricRing K hi τ :=
    (Algebra.TensorProduct.lift toU toT (fun _ _ => .all _ _)).comp (coordHopfEquiv A).symm.toAlgHom
  let bwd : ToricRing K hi τ →ₐ[K] A.coordinateHopfAlgebra :=
    AddMonoidAlgebra.lift K A.coordinateHopfAlgebra (dualSemigroup hi τ)
      { toFun := fun u => let u' := Multiplicative.toAdd u
          coordHopfEquiv A ((∏ ρ, Iι (eI ρ) ^ (u'.1 (primitiveGenerator hi hτ ρ)).toNat) ⊗ₜ[K]
            Ts (eM (perpPart ha u')))
        map_one' := by
          change coordHopfEquiv A ((∏ ρ, Iι (eI ρ) ^ ((0 : N →+ ℤ) _).toNat) ⊗ₜ[K]
            Ts (eM (perpPart ha 0))) = 1
          rw [perpPart_zero_eq ha, map_zero]
          simp [Ts, ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
        map_mul' := fun u v => by
          let u' := Multiplicative.toAdd u; let v' := Multiplicative.toAdd v
          change coordHopfEquiv A ((∏ ρ, Iι (eI ρ) ^ ((u' +
            v').1 (primitiveGenerator hi hτ ρ)).toNat)
            ⊗ₜ[K] Ts (eM (perpPart ha (u' + v')))) = coordHopfEquiv A _ * coordHopfEquiv A _
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
            mul_one, ← ofAdd_add, ← map_add eM, ← perpPart_add_eq ha u' v',
            ← Finset.prod_mul_distrib]
          congr 2; refine Finset.prod_congr rfl fun ρ _ => ?_
          have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ u'.1).mp u'.2 ρ
          have hv0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ v'.1).mp v'.2 ρ
          rw [show ((u' + v').1 (primitiveGenerator hi hτ ρ)).toNat =
              (u'.1 (primitiveGenerator hi hτ ρ)).toNat + (v'.1 (primitiveGenerator hi hτ ρ)).toNat
            by change (u'.1 _ + v'.1 _).toNat = _; omega, pow_add] }
  have htoU : ∀ j : I, toU (Iι j) = charMonomial K (a (eI.symm j)) := fun j => by
    change SymmetricAlgebra.lift _ (SymmetricAlgebra.ι K (I → K) (Pi.basisFun K I j)) = _
    simp [Pi.basisFun_apply]
  have htoT : ∀ m : M, toT (Ts m) =
      charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ := fun _ => by
    simp [toT, Ts]
  have hbwd : ∀ u, bwd (charMonomial K u) = coordHopfEquiv A
      ((∏ ρ, Iι (eI ρ) ^ (u.1 (primitiveGenerator hi hτ ρ)).toNat) ⊗ₜ[K] Ts (eM (perpPart ha u))) :=
    fun _ => by simp [bwd, charMonomial_def]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ (gaCoord_algHom_ext K χ (fun j => ?_) (fun m => ?_))
  · apply toricRing_algHom_ext; intro u; rw [AlgHom.comp_apply, AlgHom.id_apply, hbwd]
    simp only [fwd, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply,
      Algebra.TensorProduct.lift_tmul, map_prod, map_pow, htoU, htoT,
      Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    conv_rhs => rw [dualSemigroup_decompose ha u]
    rw [charMonomial_add, charMonomial_sum, mul_comm]
    congr 1; refine Finset.prod_congr rfl fun ρ _ => (charMonomial_nsmul K _ _).symm
  · change bwd (fwd (coordHopfEquiv A (Iι j ⊗ₜ[K] 1))) = coordHopfEquiv A (Iι j ⊗ₜ[K] 1)
    rw [show fwd (coordHopfEquiv A (Iι j ⊗ₜ[K] 1)) = charMonomial K (a (eI.symm j)) by
        simp [fwd, htoU], hbwd, perpPart_section_eq ha _, map_zero,
      Finset.prod_eq_single (eI.symm j) (fun _ _ hne => by simp [ha'.2 (eI.symm j) _ hne])
        (fun hm => absurd (Finset.mem_univ _) hm)]
    simp [Iι, Ts, ha'.1 _, Equiv.apply_symm_apply, ← MonoidAlgebra.one_def]
  · change bwd (fwd (coordHopfEquiv A (1 ⊗ₜ[K] Ts m))) = coordHopfEquiv A (1 ⊗ₜ[K] Ts m)
    rw [show fwd (coordHopfEquiv A (1 ⊗ₜ[K] Ts m)) =
        charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ by
        simp [fwd, htoT], hbwd, perpPart_mem_perp_eq ha _, AddEquiv.apply_symm_apply,
      Finset.prod_eq_one fun ρ _ => by rw [mem_conePerpLattice_iff.mp (eM.symm m).2 ρ]; simp]

private theorem semidirectCoordEquivAux_one_tmul (m : M) :
    semidirectCoordEquivAux.{u, v, w} K hτ ha eI eM χ
        (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          ((1 : SymmetricAlgebra K (I → K)) ⊗ₜ[K]
            MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : K))) =
      charMonomial K ⟨(eM.symm m).1, conePerpLattice_mem_dualSemigroup (eM.symm m)⟩ := by
  classical
  simp [semidirectCoordEquivAux]

private theorem semidirectCoordEquivAux_ι_tmul_one [DecidableEq I] (j : I) :
    semidirectCoordEquivAux.{u, v, w} K hτ ha eI eM χ
        (coordHopfEquiv (gaSemidirectAction.{u, v, w} K I M χ)
          (SymmetricAlgebra.ι K (I → K) (Pi.single j (1 : K)) ⊗ₜ[K]
            (1 : MonoidAlgebra K (Multiplicative M)))) = charMonomial K (a (eI.symm j)) := by
  have h : Pi.single j (1 : K) = Pi.basisFun K I j := by
    ext r; by_cases hr : r = j <;> simp [Pi.basisFun_apply, hr]
  rw [h]; simp [semidirectCoordEquivAux]

private theorem semidirectCoordEquivAux_comul {b : ToricRay τ → dualSemigroup hi τ}
    (hb : IsDualRaySection hi hτ b)
    (hχ : ∀ ρ : ToricRay τ,
      eM ⟨(a ρ).1 - (b ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩ = χ (eI ρ)) :
    let e := semidirectCoordEquivAux.{u, v, w} K hτ ha eI eM χ
    (semidirectComulAlgHom K hτ ha hb).comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
        (Bialgebra.comulAlgHom K (gaSemidirectAction.{u, v, w} K I M χ).coordinateHopfAlgebra) := by
  classical
  intro e; refine gaCoord_algHom_ext K χ (fun j => ?_) (fun m => ?_)
  · change semidirectComulAlgHom K hτ ha hb (e _) =
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := K) _)
    rw [semidirectCoordEquivAux_ι_tmul_one, semidirectComulAlgHom_section,
      gaSemidirectCoord_comul_ι_tmul_one, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    change _ = e _ ⊗ₜ[K] e 1 + e _ ⊗ₜ[K] e _
    rw [map_one, semidirectCoordEquivAux_ι_tmul_one, semidirectCoordEquivAux_one_tmul]
    congr 2; congr 1
    have hχ' := hχ (eI.symm j); rw [Equiv.apply_symm_apply] at hχ'
    have hsymm : eM.symm (χ j) = ⟨(a (eI.symm j)).1 - (b (eI.symm j)).1,
        alpha_sub_beta_mem_perp hτ ha hb (eI.symm j)⟩ := by rw [← hχ', AddEquiv.symm_apply_apply]
    exact Subtype.ext (congrArg (fun x : conePerpLattice hi hτ => x.1) hsymm.symm)
  · change semidirectComulAlgHom K hτ ha hb (e _) =
      Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := K) _)
    rw [semidirectCoordEquivAux_one_tmul, semidirectComulAlgHom_mem_perp,
      gaSemidirectCoord_comul_one_tmul, Algebra.TensorProduct.map_tmul]
    change _ = e _ ⊗ₜ[K] e _; rw [semidirectCoordEquivAux_one_tmul]

private theorem semidirectCoordEquivAux_counit :
    let e := semidirectCoordEquivAux.{u, v, w} K hτ ha eI eM χ
    (distinguishedPoint K hi τ τ le_rfl).comp e.toAlgHom =
      Bialgebra.counitAlgHom K (gaSemidirectAction.{u, v, w} K I M χ).coordinateHopfAlgebra := by
  classical
  intro e; have ha' := (isDualRaySection_iff (hi := hi) (hτ := hτ)).mp ha
  refine gaCoord_algHom_ext K χ (fun j => ?_) (fun m => ?_)
  · simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.counitAlgHom_apply]
    rw [semidirectCoordEquivAux_ι_tmul_one, gaSemidirectCoord_counit_tmul,
      SymmetricAlgebra.counit_ι, zero_mul]
    exact distinguishedPoint_charMonomial_of_notMem le_rfl fun hmem => by
      have h0 := (mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ)
        (a (eI.symm j))).mp hmem (eI.symm j)
      rw [ha'.1 _] at h0; omega
  · simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.counitAlgHom_apply]
    rw [semidirectCoordEquivAux_one_tmul, gaSemidirectCoord_counit_tmul, Bialgebra.counit_one,
      MonoidAlgebra.counit_single, Bialgebra.counit_one, mul_one]
    exact distinguishedPoint_charMonomial_of_mem le_rfl
      ((mem_dualSemigroupPerp_iff_forall_ray hτ (PointedCone.IsFaceOf.refl τ) _).mpr
        (mem_conePerpLattice_iff.mp (eM.symm m).2))

end SemidirectAux

section SemidirectPublic

variable (K : Type (max u v)) [Field K] {N V : Type v} [AddCommGroup N] [AddCommGroup V]
variable [Module ℝ V] {i : N →+ V} {hi : IsIntegralLattice i} {τ : PointedCone ℝ V}
variable (hτ : IsToricCone i τ) [Fintype (ToricRay τ)] {a b : ToricRay τ → dualSemigroup hi τ}
variable (ha : IsDualRaySection hi hτ a) (hb : IsDualRaySection hi hτ b)

/-- Explicit $K$-algebra isomorphism identifying the coordinate Hopf algebra of
$\mathbb{G}_a^{\mathrm{Ray}(\tau)} \rtimes_{\overline{\chi}} T$ with $K[S_\tau]$. -/
noncomputable def semidirectCoordHopfEquivToricRing :
    let χ : ToricRay τ → conePerpLattice hi hτ := fun ρ =>
      ⟨(a ρ).1 - (b ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩
    (gaSemidirectAction.{u, v, v} K (ToricRay τ) (conePerpLattice hi hτ) χ).coordinateHopfAlgebra
      ≃ₐ[K] ToricRing K hi τ :=
  semidirectCoordEquivAux.{u, v, v} K hτ ha (Equiv.refl _) (AddEquiv.refl _)
    (fun ρ => ⟨(a ρ).1 - (b ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩)

/-- `semidirectCoordHopfEquivToricRing` intertwines comul with `semidirectComulAlgHom`. -/
theorem semidirectCoordHopfEquivToricRing_comul :
    let χ : ToricRay τ → conePerpLattice hi hτ := fun ρ =>
      ⟨(a ρ).1 - (b ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩
    let e := semidirectCoordHopfEquivToricRing.{u, v} K hτ ha hb
    (semidirectComulAlgHom K hτ ha hb).comp e.toAlgHom =
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp
        (Bialgebra.comulAlgHom K (gaSemidirectAction.{u, v, v} K (ToricRay τ)
          (conePerpLattice hi hτ) χ).coordinateHopfAlgebra) :=
  semidirectCoordEquivAux_comul.{u, v, v} K hτ ha (Equiv.refl _) (AddEquiv.refl _) _ hb
    (fun _ => rfl)

/-- `semidirectCoordHopfEquivToricRing` intertwines counit with `distinguishedPoint`. -/
theorem semidirectCoordHopfEquivToricRing_counit :
    let χ : ToricRay τ → conePerpLattice hi hτ := fun ρ =>
      ⟨(a ρ).1 - (b ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩
    let e := semidirectCoordHopfEquivToricRing.{u, v} K hτ ha hb
    (distinguishedPoint K hi τ τ le_rfl).comp e.toAlgHom =
      Bialgebra.counitAlgHom K (gaSemidirectAction.{u, v, v} K (ToricRay τ)
        (conePerpLattice hi hτ) χ).coordinateHopfAlgebra :=
  semidirectCoordEquivAux_counit.{u, v, v} K hτ ha (Equiv.refl _) (AddEquiv.refl _) _

end SemidirectPublic
end ToricHopfIdentification

/-! ### Part 3: Standard Orthant Face Cone & Automatic $\mathbb{T}$-Grading -/

section StdOrthantBridge

private theorem castAdd_ne_natAdd {k r : ℕ} (j : Fin k) (s : Fin r) :
    Fin.castAdd r j ≠ Fin.natAdd k s := fun h => by have := congrArg Fin.val h; simp at this; omega
private theorem castAdd_ne_of_ne {k r : ℕ} {j₁ j₂ : Fin k} (h : j₁ ≠ j₂) :
    Fin.castAdd r j₁ ≠ Fin.castAdd r j₂ := fun e => h (Fin.ext (by simpa using congrArg Fin.val e))
private theorem natAdd_ne_of_ne {k r : ℕ} {s₁ s₂ : Fin r} (h : s₁ ≠ s₂) :
    Fin.natAdd k s₁ ≠ Fin.natAdd k s₂ := fun e => h (Fin.ext (by
      have := congrArg Fin.val e; simp at this; omega))

/-- The canonical lattice embedding $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$. -/
def stdLatticeMap (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := (Int.castAddHom ℝ).compLeft (Fin n)
/-- The canonical lattice $\mathbb{Z}^n \hookrightarrow \mathbb{R}^n$ is an integral lattice. -/
theorem stdIntegralLattice (n : ℕ) : IsIntegralLattice (stdLatticeMap n) :=
  isIntegralLattice_intCast n
/-- The standard $k$-dimensional orthant face cone $\tau_{k,r} \subseteq \mathbb{R}^{k+r}$. -/
noncomputable def stdOrthantFaceCone (k r : ℕ) : PointedCone ℝ (Fin (k + r) → ℝ) :=
  PointedCone.hull ℝ
    (Set.range fun j : Fin k => (Pi.single (Fin.castAdd r j) (1 : ℝ) : Fin (k + r) → ℝ))

private theorem mem_stdOrthantFaceCone_iff (k r : ℕ) (v : Fin (k + r) → ℝ) :
    v ∈ stdOrthantFaceCone k r ↔
      (∀ j : Fin k, 0 ≤ v (Fin.castAdd r j)) ∧ (∀ s : Fin r, v (Fin.natAdd k s) = 0) := by
  constructor
  · intro hv
    let C : PointedCone ℝ (Fin (k + r) → ℝ) :=
      { carrier := {w | (∀ j : Fin k, 0 ≤ w (Fin.castAdd r j)) ∧
          (∀ s : Fin r, w (Fin.natAdd k s) = 0)}
        add_mem' := fun ha hb =>
          ⟨fun j => add_nonneg (ha.1 j) (hb.1 j), fun s => by simp [ha.2 s, hb.2 s]⟩
        zero_mem' := ⟨fun _ => le_rfl, fun _ => rfl⟩
        smul_mem' := fun c {_} ha => ⟨fun j => mul_nonneg c.2 (ha.1 j),
          fun s => by change (c : ℝ) * _ = 0; rw [ha.2 s, mul_zero]⟩ }
    exact (show stdOrthantFaceCone k r ≤ C by
      dsimp only [stdOrthantFaceCone]; rw [PointedCone.hull, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      refine ⟨fun j' => ?_, fun s => by simp [Pi.single_eq_of_ne (castAdd_ne_natAdd j s).symm]⟩
      by_cases h : j' = j; · subst h; simp
      · simp [Pi.single_eq_of_ne (castAdd_ne_of_ne h)]) hv
  · rintro ⟨hnonneg, hzero⟩
    rw [show v = ∑ j : Fin k, (⟨v (Fin.castAdd r j), hnonneg j⟩ : NNReal) •
        (Pi.single (Fin.castAdd r j) (1 : ℝ) : Fin (k + r) → ℝ) by
      ext t; refine Fin.addCases (fun j => ?_) (fun s => ?_) t
      · simp only [Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single j
          (fun _ _ hne => by simp [Pi.single_eq_of_ne (castAdd_ne_of_ne hne.symm)])
          (fun hm => absurd (Finset.mem_univ j) hm)]; simp
      · simp only [Finset.sum_apply, Pi.smul_apply, hzero s]
        exact (Finset.sum_eq_zero fun j _ => by
          simp [Pi.single_eq_of_ne (castAdd_ne_natAdd j s).symm]).symm]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨j, rfl⟩)

/-- `stdOrthantFaceCone k r` is a regular toric cone in $\mathbb{R}^{k+r}$ with respect to
`stdLatticeMap (k + r)`. -/
theorem stdOrthantFaceCone_isRegularCone (k r : ℕ) :
    IsRegularCone (stdLatticeMap (k + r)) (stdOrthantFaceCone k r) := by
  let b := Pi.basisFun ℤ (Fin (k + r)); let hi := stdIntegralLattice (k + r)
  let σfull : PointedCone ℝ (Fin (k + r) → ℝ) :=
    PointedCone.hull ℝ (Set.range fun t : Fin (k + r) => stdLatticeMap (k + r) (b t))
  have hmem_full : ∀ v : Fin (k + r) → ℝ, v ∈ σfull ↔ ∀ t : Fin (k + r), 0 ≤ v t := fun v => by
    constructor
    · intro hv
      let C : PointedCone ℝ (Fin (k + r) → ℝ) :=
        { carrier := {w | ∀ t, 0 ≤ w t}, add_mem' := fun ha hb t => add_nonneg (ha t) (hb t)
          zero_mem' := fun _ => le_rfl, smul_mem' := fun c {_} ha t => mul_nonneg c.2 (ha t) }
      exact (show σfull ≤ C by
        dsimp only [σfull]; rw [PointedCone.hull, Submodule.span_le]; rintro _ ⟨t, rfl⟩ t'
        by_cases h : t' = t; · subst h; simp [stdLatticeMap, b]
        · simp [stdLatticeMap, b, Pi.single_eq_of_ne h]) hv
    · intro hv
      rw [show v = ∑ t : Fin (k + r), (⟨v t, hv t⟩ : NNReal) • stdLatticeMap (k + r) (b t) by
        ext t; simp only [Finset.sum_apply, Pi.smul_apply]
        rw [Finset.sum_eq_single t (fun _ _ hne => by simp [stdLatticeMap, b, Pi.single_eq_of_ne
          hne.symm]) (fun hm => absurd (Finset.mem_univ t) hm)]; simp [stdLatticeMap, b]]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨t, rfl⟩)
  exact ((Fan.isRegular_iff.mp (Fan.isRegular_affineSpace b hi)) σfull
    ((Fan.mem_affineSpace_cones b hi).mpr (PointedCone.IsFaceOf.refl _))).of_isFaceOf
    (PointedCone.IsFaceOf.mk
      (fun v hv => (hmem_full v).mpr fun t => by
        rw [mem_stdOrthantFaceCone_iff] at hv
        exact Fin.addCases (fun j => hv.1 j) (fun s => by rw [hv.2 s]) t)
      (fun {x y a} hx hy ha hxy => by
        rw [hmem_full] at hx hy; rw [mem_stdOrthantFaceCone_iff] at hxy ⊢
        exact ⟨fun j => hx (Fin.castAdd r j), fun s => by
          have hsum : a * x (Fin.natAdd k s) + y (Fin.natAdd k s) = 0 := hxy.2 s
          have hx0 := hx (Fin.natAdd k s); have hy0 := hy (Fin.natAdd k s); nlinarith⟩))

private noncomputable def stdOrthantRay (k r : ℕ) (j : Fin k) :
    ToricRay (stdOrthantFaceCone k r) := by
  let e : Fin (k + r) → ℝ := Pi.single (Fin.castAdd r j) (1 : ℝ)
  have he_ne : e ≠ 0 := fun h0 => by have := congrFun h0 (Fin.castAdd r j); simp [e] at this
  refine ⟨⟨ℝ ∙₊ e, PointedCone.IsFaceOf.mk
      (by
        rw [PointedCone.hull, Submodule.span_le]; rintro _ rfl
        exact PointedCone.subset_hull ⟨j, rfl⟩)
      (fun {x y a} hx hy ha hxy => by
        rw [mem_stdOrthantFaceCone_iff] at hx hy; rw [PointedCone.mem_hull_singleton] at hxy ⊢
        rcases hxy with ⟨c, _, hceq⟩; refine ⟨x (Fin.castAdd r j), hx.1 j, ?_⟩
        ext t; refine Fin.addCases (fun j' => ?_) (fun s => ?_) t
        · by_cases h : j' = j; · subst h; simp [e]
          · have hsum := congrFun hceq (Fin.castAdd r j')
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, e,
              Pi.single_eq_of_ne (castAdd_ne_of_ne h), mul_zero] at hsum ⊢
            have hx0 := hx.1 j'; have hy0 := hy.1 j'; nlinarith
        · simp [e, Pi.single_eq_of_ne (castAdd_ne_natAdd j s).symm, hx.2 s])⟩, ?_⟩
  rw [show Submodule.span ℝ ((ℝ ∙₊ e : PointedCone ℝ (Fin (k + r) → ℝ)) : Set _) =
      Submodule.span ℝ ({e} : Set (Fin (k + r) → ℝ)) from
    le_antisymm (Submodule.span_le.mpr fun _ hx =>
      let ⟨c, _, hc⟩ := (PointedCone.mem_hull_singleton (R := ℝ)).mp hx
      hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
      (Submodule.span_mono (by rintro _ rfl; exact PointedCone.subset_hull rfl)),
    finrank_span_singleton he_ne]

private theorem stdOrthantRay_primGen (k r : ℕ) (j : Fin k) :
    primitiveGenerator (stdIntegralLattice (k + r))
        (stdOrthantFaceCone_isRegularCone k r).toIsToricCone (stdOrthantRay k r j) =
      Pi.single (Fin.castAdd r j) (1 : ℤ) := by
  symm; refine IsPrimitiveGenerator.eq_primitiveGenerator ?_ _ _; rw [isPrimitiveGenerator_iff]
  refine ⟨?_, TauCeti.isPrimitive_def.mpr ⟨LinearMap.proj (Fin.castAdd r j), by simp⟩⟩
  change stdLatticeMap (k + r) (Pi.single (Fin.castAdd r j) (1 : ℤ)) ∈
    (ℝ ∙₊ (Pi.single (Fin.castAdd r j) (1 : ℝ) : Fin (k + r) → ℝ))
  rw [show stdLatticeMap (k + r) (Pi.single (Fin.castAdd r j) (1 : ℤ)) =
      (Pi.single (Fin.castAdd r j) (1 : ℝ) : Fin (k + r) → ℝ) by
    ext t; by_cases h : t = Fin.castAdd r j <;> simp [stdLatticeMap, h]]
  exact PointedCone.subset_hull rfl

/-- Canonical bijection between the rays of `stdOrthantFaceCone k r` and `Fin k`. -/
noncomputable def stdOrthantFaceRayEquiv (k r : ℕ) : ToricRay (stdOrthantFaceCone k r) ≃ Fin k := by
  classical
  refine (Equiv.ofBijective (stdOrthantRay k r) ⟨fun j₁ j₂ h => ?_, fun ρ => ?_⟩).symm
  · rcases (PointedCone.mem_hull_singleton (R := ℝ)).mp (show (Pi.single (Fin.castAdd r j₁)
        (1 : ℝ) : Fin (k + r) → ℝ) ∈ (stdOrthantRay k r j₂).toPointedCone by
      rw [← h]; exact PointedCone.subset_hull rfl) with ⟨_, _, hc⟩
    by_contra hne; have hval := congrFun hc (Fin.castAdd r j₁)
    simp [Pi.single_eq_of_ne (castAdd_ne_of_ne hne)] at hval
  · have hsal : (ρ.toPointedCone : ConvexCone ℝ (Fin (k + r) → ℝ)).Salient :=
      fun x hx hx0 hnx => (stdOrthantFaceCone_isRegularCone k r).salient
        x (ρ.1.2.le hx) hx0 (ρ.1.2.le hnx)
    obtain ⟨v, hvρ, hv0⟩ : ∃ v : Fin (k + r) → ℝ, v ∈ ρ ∧ v ≠ 0 := by
      by_contra hall; push Not at hall
      have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (SetLike.coe ρ.toPointedCone)) := by
        rw [ρ.2]; exact Nat.one_pos
      have hbot : Submodule.span ℝ (SetLike.coe ρ.toPointedCone) = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ hx => hall _ hx
      rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
    have hvcone := (mem_stdOrthantFaceCone_iff k r v).mp (ρ.1.2.le hvρ)
    obtain ⟨j, hjpos⟩ : ∃ j : Fin k, 0 < v (Fin.castAdd r j) := by
      by_contra hall; push Not at hall; apply hv0; ext t
      exact Fin.addCases (fun j => le_antisymm (hall j) (hvcone.1 j)) (fun s => hvcone.2 s) t
    let ej : Fin (k + r) → ℝ := Pi.single (Fin.castAdd r j) (1 : ℝ)
    have h2cone : v - v (Fin.castAdd r j) • ej ∈ stdOrthantFaceCone k r := by
      rw [mem_stdOrthantFaceCone_iff]
      refine ⟨fun j' => ?_, fun s => by
        simp [ej, Pi.single_eq_of_ne (castAdd_ne_natAdd j s).symm, hvcone.2 s]⟩
      by_cases h : j' = j; · subst h; simp [ej]
      · simp [ej, Pi.single_eq_of_ne (castAdd_ne_of_ne h), hvcone.1 j']
    have hejρ : ej ∈ ρ := ρ.1.2.mem_of_smul_add_mem (PointedCone.subset_hull ⟨j, rfl⟩) h2cone
      hjpos (show v (Fin.castAdd r j) • ej + (v - v (Fin.castAdd r j) • ej) ∈ ρ.toPointedCone by
        rw [add_sub_cancel]; exact hvρ)
    have hej_ne : ej ≠ 0 := fun h0 => by have := congrFun h0 (Fin.castAdd r j); simp [ej] at this
    exact ⟨j, Subtype.ext (PointedCone.Face.ext fun x =>
      SetLike.ext_iff.mp (ρ.eq_hull_singleton hsal hejρ hej_ne).symm x)⟩

/-- `Fintype` instance on `ToricRay (stdOrthantFaceCone k r)`. -/
noncomputable instance instFintypeToricRayStdOrthantFaceCone (k r : ℕ) :
    Fintype (ToricRay (stdOrthantFaceCone k r)) :=
  Fintype.ofEquiv (Fin k) (stdOrthantFaceRayEquiv k r).symm

theorem primitiveGenerator_stdOrthantFaceRayEquiv (k r : ℕ)
    (ρ : ToricRay (stdOrthantFaceCone k r)) :
    primitiveGenerator (stdIntegralLattice (k + r))
        (stdOrthantFaceCone_isRegularCone k r).toIsToricCone ρ =
      Pi.single (Fin.castAdd r (stdOrthantFaceRayEquiv k r ρ)) (1 : ℤ) := by
  have hρ : ρ = stdOrthantRay k r (stdOrthantFaceRayEquiv k r ρ) :=
    ((stdOrthantFaceRayEquiv k r).symm_apply_apply ρ).symm
  conv_lhs => rw [hρ]; exact stdOrthantRay_primGen k r (stdOrthantFaceRayEquiv k r ρ)

/-- Canonical additive equivalence $M(\tau_{k,r}) \simeq_+ \mathbb{Z}^r$. -/
noncomputable def stdOrthantFacePerpEquiv (k r : ℕ) :
    conePerpLattice (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone ≃+ (Fin r → ℤ) where
  toFun m s := m.1 (Pi.single (Fin.natAdd k s) (1 : ℤ))
  invFun v :=
    ⟨{ toFun := fun n => ∑ s : Fin r, v s * n (Fin.natAdd k s)
       map_zero' := by simp, map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] }, by
      rw [mem_conePerpLattice_iff]; intro ρ; rw [primitiveGenerator_stdOrthantFaceRayEquiv]
      change (∑ s : Fin r, v s *
          (Pi.single (Fin.castAdd r (stdOrthantFaceRayEquiv k r ρ)) (1 : ℤ) : Fin (k + r) → ℤ)
            (Fin.natAdd k s)) = 0
      exact Finset.sum_eq_zero fun s _ => by simp [Pi.single_eq_of_ne (castAdd_ne_natAdd _ s).symm]⟩
  map_add' _ _ := funext fun _ => rfl
  left_inv m := by
    apply Subtype.ext; apply AddMonoidHom.ext; intro n
    change (∑ s : Fin r, m.1 (Pi.single (Fin.natAdd k s) 1) * n (Fin.natAdd k s)) = m.1 n
    have hn : n = ∑ t : Fin (k + r), n t • (Pi.single t (1 : ℤ) : Fin (k + r) → ℤ) := by
      ext t; simp only [Finset.sum_apply, zsmul_eq_mul]
      rw [Finset.sum_eq_single t (fun _ _ hne => by simp [Pi.single_eq_of_ne hne.symm])
        (fun hm => absurd (Finset.mem_univ t) hm)]; simp
    conv_rhs => rw [hn, map_sum, Fin.sum_univ_add]
    have hzero : (∑ j : Fin k,
        m.1 (n (Fin.castAdd r j) • (Pi.single (Fin.castAdd r j) (1 : ℤ) : Fin (k + r) → ℤ))) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [map_zsmul]; let ρ := (stdOrthantFaceRayEquiv k r).symm j
        rw [show (Pi.single (Fin.castAdd r j) (1 : ℤ) : Fin (k + r) → ℤ) =
            primitiveGenerator (stdIntegralLattice (k + r))
              (stdOrthantFaceCone_isRegularCone k r).toIsToricCone ρ by
          rw [primitiveGenerator_stdOrthantFaceRayEquiv]; simp [ρ],
          mem_conePerpLattice_iff.mp m.2 ρ, smul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun s _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]; rfl
  right_inv v := funext fun s => by
    change (∑ s' : Fin r, v s' *
      (Pi.single (Fin.natAdd k s) (1 : ℤ) : Fin (k + r) → ℤ) (Fin.natAdd k s')) = v s
    rw [Finset.sum_eq_single s (fun _ _ hne => by simp [Pi.single_eq_of_ne (natAdd_ne_of_ne hne)])
      (fun hm => absurd (Finset.mem_univ s) hm)]; simp

/-- Second standard dual ray section $b_\rho(n) = n_j - \langle \chi_j, n_{\mathrm{tail}} \rangle$
on `stdOrthantFaceCone k r`, satisfying $a_\rho - b_\rho = (0, \chi_j)$. -/
noncomputable def stdDualRayB (k r : ℕ) (χ : Fin k → (Fin r → ℤ))
    (ρ : ToricRay (stdOrthantFaceCone k r)) :
    dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r) :=
  ⟨{ toFun := fun n => n (Fin.castAdd r (stdOrthantFaceRayEquiv k r ρ)) -
       ∑ s : Fin r, χ (stdOrthantFaceRayEquiv k r ρ) s * n (Fin.natAdd k s)
     map_zero' := by simp
     map_add' := fun a b => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring },
   (mem_dualSemigroup_iff_primitiveGenerator (stdIntegralLattice (k + r))
     (stdOrthantFaceCone_isRegularCone k r).toIsToricCone _).mpr fun ρ' => by
     rw [primitiveGenerator_stdOrthantFaceRayEquiv]
     change (Pi.single (Fin.castAdd r (stdOrthantFaceRayEquiv k r ρ')) (1 : ℤ) : Fin (k + r) → ℤ)
         (Fin.castAdd r (stdOrthantFaceRayEquiv k r ρ)) - _ ≥ 0
     rw [Finset.sum_eq_zero fun s _ => by simp [Pi.single_eq_of_ne (castAdd_ne_natAdd _ s).symm],
       sub_zero]
     by_cases h : stdOrthantFaceRayEquiv k r ρ = stdOrthantFaceRayEquiv k r ρ'
     · simp [h]
     · simp [Pi.single_eq_of_ne (castAdd_ne_of_ne h)]⟩

theorem stdDualRayB_isDual (k r : ℕ) (χ : Fin k → (Fin r → ℤ)) :
    IsDualRaySection (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone (stdDualRayB k r χ) :=
  (isDualRaySection_iff (hi := stdIntegralLattice (k + r))
    (hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone)).mpr
    ⟨fun ρ => by
        change (primitiveGenerator (stdIntegralLattice (k + r))
          (stdOrthantFaceCone_isRegularCone k r).toIsToricCone ρ) _ - _ = 1
        rw [primitiveGenerator_stdOrthantFaceRayEquiv,
          Finset.sum_eq_zero fun s _ => by simp [Pi.single_eq_of_ne (castAdd_ne_natAdd _ s).symm],
          sub_zero]; simp,
     fun ρ ρ' hne => by
        change (primitiveGenerator (stdIntegralLattice (k + r))
          (stdOrthantFaceCone_isRegularCone k r).toIsToricCone ρ') _ - _ = 0
        rw [primitiveGenerator_stdOrthantFaceRayEquiv,
          Finset.sum_eq_zero fun s _ => by simp [Pi.single_eq_of_ne (castAdd_ne_natAdd _ s).symm],
          sub_zero, Pi.single_eq_of_ne
            (castAdd_ne_of_ne ((stdOrthantFaceRayEquiv k r).injective.ne hne.symm))]⟩

/-- First standard dual ray section $a_\rho(n) = n_j$ on `stdOrthantFaceCone k r`. -/
noncomputable def stdDualRayA (k r : ℕ) (ρ : ToricRay (stdOrthantFaceCone k r)) :
    dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r) := stdDualRayB k r 0 ρ

theorem stdDualRayA_isDual (k r : ℕ) :
    IsDualRaySection (stdIntegralLattice (k + r))
      (stdOrthantFaceCone_isRegularCone k r).toIsToricCone (stdDualRayA k r) :=
  stdDualRayB_isDual k r 0

/-- Under `stdOrthantFacePerpEquiv`, the difference `stdDualRayA - stdDualRayB` equals `χ`. -/
theorem stdDualRay_diff_perpEquiv (k r : ℕ) (χ : Fin k → (Fin r → ℤ))
    (ρ : ToricRay (stdOrthantFaceCone k r)) :
    let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
    stdOrthantFacePerpEquiv k r
      ⟨(stdDualRayA k r ρ).1 - (stdDualRayB k r χ ρ).1,
        alpha_sub_beta_mem_perp hτ (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ) ρ⟩ =
      χ (stdOrthantFaceRayEquiv k r ρ) := by
  ext s
  change ((Pi.single (Fin.natAdd k s) (1 : ℤ) : Fin (k + r) → ℤ) _ -
    ∑ s' : Fin r, (0 : ℤ) * (Pi.single (Fin.natAdd k s) (1 : ℤ) : Fin (k + r) → ℤ)
      (Fin.natAdd k s')) -
    ((Pi.single (Fin.natAdd k s) (1 : ℤ) : Fin (k + r) → ℤ) _ -
      ∑ s' : Fin r, χ (stdOrthantFaceRayEquiv k r ρ) s' *
        (Pi.single (Fin.natAdd k s) (1 : ℤ) : Fin (k + r) → ℤ) (Fin.natAdd k s')) = _
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, sub_sub_cancel]
  rw [Finset.sum_eq_single s (fun _ _ hne => by simp [Pi.single_eq_of_ne (natAdd_ne_of_ne hne)])
    (fun hm => absurd (Finset.mem_univ s) hm)]; simp

/-- Explicit $K$-algebra equivalence between `(gaSemidirectAction K (Fin k) (Fin r → ℤ)
χ).coordinateHopfAlgebra` and `ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)`.
-/
noncomputable def gaSemidirectCoordEquivStdToricRing (K : Type u) [Field K] (k r : ℕ)
    (χ : Fin k → (Fin r → ℤ)) :
    (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).coordinateHopfAlgebra ≃ₐ[K]
      ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r) :=
  semidirectCoordEquivAux.{u, 0, 0} K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
    (stdDualRayA_isDual k r) (stdOrthantFaceRayEquiv k r) (stdOrthantFacePerpEquiv k r) χ

/-- `gaSemidirectCoordEquivStdToricRing` intertwines the Hopf comultiplication with
`semidirectComulAlgHom` on `stdOrthantFaceCone k r`. -/
theorem gaSemidirectCoordEquivStdToricRing_comul (K : Type u) [Field K] (k r : ℕ)
    (χ : Fin k → (Fin r → ℤ)) :
    let eH := gaSemidirectCoordEquivStdToricRing K k r χ
    (semidirectComulAlgHom K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
        (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ)).comp eH.toAlgHom =
      (Algebra.TensorProduct.map eH.toAlgHom eH.toAlgHom).comp
        (Bialgebra.comulAlgHom K
          (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).coordinateHopfAlgebra) :=
  semidirectCoordEquivAux_comul.{u, 0, 0} K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
    (stdDualRayA_isDual k r) (stdOrthantFaceRayEquiv k r) (stdOrthantFacePerpEquiv k r) χ
    (stdDualRayB_isDual k r χ) (stdDualRay_diff_perpEquiv k r χ)

private noncomputable def monoidCoeffLM {K G : Type*} [CommSemiring K] (g : G) :
    MonoidAlgebra K G →ₗ[K] K where
  toFun p := p.coeff g
  map_add' p q := DFunLike.congr_fun (MonoidAlgebra.coeff_add p q) g
  map_smul' c p := by simp [MonoidAlgebra.coeff_smul]

private noncomputable def tensorMiddleEval {K B M : Type*} [CommSemiring K] [AddCommMonoid B]
    [Module K B] [AddCommMonoid M] [Module K M] (fL fR : B →ₗ[K] K) :
    B ⊗[K] (M ⊗[K] B) →ₗ[K] M :=
  (TensorProduct.lid K M).toLinearMap ∘ₗ
    TensorProduct.map fL ((TensorProduct.rid K M).toLinearMap ∘ₗ TensorProduct.map .id fR)

private theorem tensorMiddleEval_comp_map {K B₁ B₂ M₁ M₂ : Type*} [CommSemiring K]
    [AddCommMonoid B₁] [Module K B₁] [AddCommMonoid B₂] [Module K B₂]
    [AddCommMonoid M₁] [Module K M₁] [AddCommMonoid M₂] [Module K M₂]
    (fL fR : B₂ →ₗ[K] K) (gB : B₁ →ₗ[K] B₂) (gM : M₁ →ₗ[K] M₂) :
    (tensorMiddleEval fL fR).comp (TensorProduct.map gB (TensorProduct.map gM gB)) =
      gM.comp (tensorMiddleEval (fL.comp gB) (fR.comp gB)) :=
  TensorProduct.ext' fun b₁ t => TensorProduct.inductionOn (motive := fun t =>
      (tensorMiddleEval fL fR) (gB b₁ ⊗ₜ[K] (TensorProduct.map gM gB) t) =
        gM ((tensorMiddleEval (fL.comp gB) (fR.comp gB)) (b₁ ⊗ₜ[K] t)))
    t (fun _ _ => by simp [tensorMiddleEval])
    (fun _ _ hx hy => by simp only [TensorProduct.tmul_add, map_add, hx, hy])

/-- **Automatic $\mathbb{T}$-grading and comultiplication closure**: for any bialgebra map
$\varphi : A \to H_{\overline{\chi}}$ into $\mathbb{G}_a^k \rtimes_{\overline{\chi}} T$ with
$\mathbb{Z}$-linearly independent weights $\chi$, the transported image $A' \le K[S_{\tau_{k,r}}]$
is $\mathbb{T}$-graded and closed under `semidirectComulAlgHom`. -/
theorem subalgebra_graded_and_comul_of_bialgHom {K : Type u} [Field K] {k r : ℕ}
    {χ : Fin k → (Fin r → ℤ)} (hχ : LinearIndependent ℤ χ)
    {A : Type u} [CommRing A] [Bialgebra K A]
    (φ : A →ₐc[K] (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).coordinateHopfAlgebra) :
    let eH := gaSemidirectCoordEquivStdToricRing K k r χ
    let A' : Subalgebra K (ToricRing K (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r)) :=
      (eH.toAlgHom.comp φ.toAlgHom).range
    (∀ f ∈ A', ∀ u : dualSemigroup (stdIntegralLattice (k + r)) (stdOrthantFaceCone k r),
      AddMonoidAlgebra.single u (f.coeff u) ∈ A') ∧
    (∀ f ∈ A',
      semidirectComulAlgHom K (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
        (stdDualRayA_isDual k r) (stdDualRayB_isDual k r χ) f ∈
          (Algebra.TensorProduct.map A'.val A'.val).range) := by
  classical
  intro eH A'
  let hi := stdIntegralLattice (k + r); let τ := stdOrthantFaceCone k r
  let hτ := (stdOrthantFaceCone_isRegularCone k r).toIsToricCone
  let ha := stdDualRayA_isDual k r; let hb := stdDualRayB_isDual k r χ
  let act := gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ
  let T := CommHopfAlgCat.of K (MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
  let Ts : (Fin r → ℤ) → T := fun v => MonoidAlgebra.single (Multiplicative.ofAdd v) (1 : K)
  let π : act.coordinateHopfAlgebra →ₐc[K] T := act.coordinateInr.hom
  let πS : ToricRing K hi τ →ₐ[K] T := π.toAlgHom.comp eH.symm.toAlgHom
  let ΔS := semidirectComulAlgHom K hτ ha hb
  let coact3 : ToricRing K hi τ →ₐ[K] T ⊗[K] (ToricRing K hi τ ⊗[K] T) :=
    (Algebra.TensorProduct.map πS (Algebra.TensorProduct.map (.id K _) πS)).comp
      ((Algebra.TensorProduct.map (.id K _) ΔS).comp ΔS)
  have hπS_perp : ∀ m : conePerpLattice hi hτ,
      πS (charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩) =
        Ts (stdOrthantFacePerpEquiv k r m) := fun m => by
    rw [show charMonomial K ⟨m.1, conePerpLattice_mem_dualSemigroup m⟩ =
        eH (coordHopfEquiv act ((1 : SymmetricAlgebra K (Fin k → K)) ⊗ₜ[K]
          Ts (stdOrthantFacePerpEquiv k r m))) by
      rw [show eH _ = _ from semidirectCoordEquivAux_one_tmul K hτ ha
        (stdOrthantFaceRayEquiv k r) (stdOrthantFacePerpEquiv k r) χ _]
      congr 1; apply Subtype.ext
      exact (congrArg (fun x : conePerpLattice hi hτ => x.1) (AddEquiv.symm_apply_apply _ m)).symm]
    change π (eH.symm (eH _)) =
      _; rw [AlgEquiv.symm_apply_apply]; exact coordHopf_inr_one_tmul act _
  have hπS_ray : ∀ ρ : ToricRay τ, πS (charMonomial K (stdDualRayA k r ρ)) = 0 := fun ρ => by
    let j := stdOrthantFaceRayEquiv k r ρ
    rw [show charMonomial K (stdDualRayA k r ρ) = eH (coordHopfEquiv act
        (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j 1) ⊗ₜ[K] (1 : T))) by
      rw [show eH _ = _ from semidirectCoordEquivAux_ι_tmul_one K hτ ha
        (stdOrthantFaceRayEquiv k r) (stdOrthantFacePerpEquiv k r) χ j, Equiv.symm_apply_apply]]
    change π (eH.symm (eH _)) = _; rw [AlgEquiv.symm_apply_apply, coordHopf_inr_tmul_one act,
      SymmetricAlgebra.counit_ι, map_zero]
  let wtL : dualSemigroup hi τ → (Fin r → ℤ) := fun u =>
    stdOrthantFacePerpEquiv k r (perpPart ha u) +
      ∑ j : Fin k, u.1 (Pi.single (Fin.castAdd r j) 1) • χ j
  let wtR : dualSemigroup hi τ → (Fin r → ℤ) := fun u => stdOrthantFacePerpEquiv k r (perpPart ha u)
  have hcoact3_char : ∀ u,
      coact3 (charMonomial K u) = Ts (wtL u) ⊗ₜ[K] (charMonomial K u ⊗ₜ[K] Ts (wtR u)) :=
        fun u => by
    have hcoact_ray : ∀ ρ, coact3 (charMonomial K (stdDualRayA k r ρ)) =
        Ts (χ (stdOrthantFaceRayEquiv k r ρ)) ⊗ₜ[K]
          (charMonomial K (stdDualRayA k r ρ) ⊗ₜ[K] (1 : T)) := fun ρ => by
      let χρ : conePerpLattice hi hτ :=
        ⟨(stdDualRayA k r ρ).1 - (stdDualRayB k r χ ρ).1, alpha_sub_beta_mem_perp hτ ha hb ρ⟩
      simp only [coact3, ΔS, AlgHom.comp_apply, semidirectComulAlgHom_section, map_add,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, hπS_ray, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, zero_add, add_zero]
      exact congrArg (· ⊗ₜ[K] _) (by rw [hπS_perp χρ, stdDualRay_diff_perpEquiv])
    have hmulT : ∀ (a b : Fin r → ℤ) (x y : dualSemigroup hi τ) (t : T),
        (Ts a ⊗ₜ[K] (charMonomial K x ⊗ₜ[K] t)) * (Ts b ⊗ₜ[K] (charMonomial K y ⊗ₜ[K] (1 : T))) =
          Ts (a + b) ⊗ₜ[K] (charMonomial K (x + y) ⊗ₜ[K] t) := fun a b x y t => by
      dsimp only [Ts]
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add, ← charMonomial_add, mul_one]
    have hcoact_pow : ∀ (ρ : ToricRay τ) (n : ℕ), coact3 (charMonomial K (n • stdDualRayA k r ρ)) =
        Ts (n • χ (stdOrthantFaceRayEquiv k r ρ)) ⊗ₜ[K]
          (charMonomial K (n • stdDualRayA k r ρ) ⊗ₜ[K] (1 : T)) := fun ρ n => by
      induction n with
      | zero => simp [Ts, ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
      | succ n ih =>
        rw [succ_nsmul, succ_nsmul, charMonomial_add, map_mul, ih, hcoact_ray, hmulT,
          charMonomial_add]
    have hprod_coact : ∀ s : Finset (ToricRay τ),
        coact3 (charMonomial K (∑ ρ ∈ s, (u.1 (primitiveGenerator hi hτ ρ)).toNat •
            stdDualRayA k r ρ)) =
          Ts (∑ ρ ∈ s, (u.1 (primitiveGenerator hi hτ ρ)).toNat • χ (stdOrthantFaceRayEquiv k r ρ))
            ⊗ₜ[K] (charMonomial K (∑ ρ ∈ s, (u.1 (primitiveGenerator hi hτ ρ)).toNat •
              stdDualRayA k r ρ) ⊗ₜ[K] (1 : T)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [Ts, ← MonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def]
      | @insert ρ s hρ ih =>
        rw [Finset.sum_insert hρ, Finset.sum_insert hρ, charMonomial_add, map_mul, hcoact_pow, ih,
          hmulT, charMonomial_add]
    conv_lhs => rw [dualSemigroup_decompose ha u]
    rw [charMonomial_add, map_mul, hprod_coact,
      show coact3 (charMonomial K ⟨(perpPart ha u).1,
            conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩) =
          Ts (wtR u) ⊗ₜ[K] (charMonomial K ⟨(perpPart ha u).1,
            conePerpLattice_mem_dualSemigroup (perpPart ha u)⟩ ⊗ₜ[K] Ts (wtR u)) by
        simp only [coact3, ΔS, AlgHom.comp_apply, semidirectComulAlgHom_mem_perp,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hπS_perp, wtR],
      hmulT, ← dualSemigroup_decompose ha u,
      show (∑ ρ : ToricRay τ, (u.1 (primitiveGenerator hi hτ ρ)).toNat •
            χ (stdOrthantFaceRayEquiv k r ρ)) =
          ∑ j : Fin k, u.1 (Pi.single (Fin.castAdd r j) 1) • χ j by
        rw [← (stdOrthantFaceRayEquiv k r).sum_comp]; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hu0 := (mem_dualSemigroup_iff_primitiveGenerator hi hτ u.1).mp u.2 ρ
        rw [primitiveGenerator_stdOrthantFaceRayEquiv] at hu0 ⊢
        rw [← natCast_zsmul, Int.toNat_of_nonneg hu0]]
  have hwt_inj : Function.Injective (fun u => (wtL u, wtR u)) := fun u₁ u₂ h => by
    rcases Prod.mk.inj h with ⟨hL, hR⟩
    have hsum_χ : (∑ j : Fin k, u₁.1 (Pi.single (Fin.castAdd r j) 1) • χ j) =
        ∑ j : Fin k, u₂.1 (Pi.single (Fin.castAdd r j) 1) • χ j := by
      have h1 : wtR u₁ + ∑ j : Fin k, u₁.1 (Pi.single (Fin.castAdd r j) 1) • χ j =
          wtR u₂ + ∑ j : Fin k, u₂.1 (Pi.single (Fin.castAdd r j) 1) • χ j := hL
      rw [hR] at h1; exact add_left_cancel h1
    have hsub0 : ∑ j : Fin k, (u₁.1 (Pi.single (Fin.castAdd r j) 1) -
        u₂.1 (Pi.single (Fin.castAdd r j) 1)) • χ j = 0 := by
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hsum_χ, sub_self]
    rw [dualSemigroup_decompose ha u₁, dualSemigroup_decompose ha u₂,
      (stdOrthantFacePerpEquiv k r).injective hR]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => by
      rw [primitiveGenerator_stdOrthantFaceRayEquiv,
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hχ _ hsub0 _)]
  let j : A →ₐ[K] ToricRing K hi τ := eH.toAlgHom.comp φ.toAlgHom
  have hcomul_φ : ∀ a : A, ΔS (j a) = Algebra.TensorProduct.map j j (Coalgebra.comul (R := K) a) :=
    fun a => by
      have h1 := DFunLike.congr_fun (gaSemidirectCoordEquivStdToricRing_comul K k r χ) (φ a)
      have h2 : Coalgebra.comul (R := K) (φ a) =
          TensorProduct.map φ.toLinearMap φ.toLinearMap (Coalgebra.comul (R := K) a) :=
        (LinearMap.congr_fun (CoalgHomClass.map_comp_comul φ) a).symm
      change ΔS (eH (φ a)) = _
      rw [show ΔS (eH (φ a)) = Algebra.TensorProduct.map eH.toAlgHom eH.toAlgHom
          (Coalgebra.comul (R := K) (φ a)) from h1, h2]
      exact LinearMap.congr_fun
        (show (Algebra.TensorProduct.map eH.toAlgHom eH.toAlgHom).toLinearMap ∘ₗ
            TensorProduct.map φ.toLinearMap φ.toLinearMap =
            (Algebra.TensorProduct.map j j).toLinearMap from TensorProduct.ext' fun _ _ => rfl) _
  constructor
  · rintro f ⟨a, rfl⟩ u₀
    let evalL : T →ₗ[K] K := monoidCoeffLM (Multiplicative.ofAdd (wtL u₀))
    let evalR : T →ₗ[K] K := monoidCoeffLM (Multiplicative.ofAdd (wtR u₀))
    let projS := tensorMiddleEval (M := ToricRing K hi τ) evalL evalR
    have hproj_single : ∀ u, projS (coact3 (charMonomial K u)) =
        if u = u₀ then charMonomial K u else 0 := fun u => by
      rw [hcoact3_char u]
      simp only [projS, tensorMiddleEval, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.lid_tmul, LinearMap.id_apply,
        smul_smul]
      change ((Ts (wtL u)).coeff (Multiplicative.ofAdd (wtL u₀)) *
        (Ts (wtR u)).coeff (Multiplicative.ofAdd (wtR u₀))) • charMonomial K u = _
      by_cases hu : u = u₀
      · subst hu; simp [Ts]
      · rcases (not_and_or.mp fun hall => hu (hwt_inj (Prod.ext hall.1 hall.2))) with hL | hR
        · simp [Ts, show Multiplicative.ofAdd (wtL u) ≠ Multiplicative.ofAdd (wtL u₀) from
            fun heq => hL (Multiplicative.ofAdd.injective heq), hu]
        · simp [Ts, show Multiplicative.ofAdd (wtR u) ≠ Multiplicative.ofAdd (wtR u₀) from
            fun heq => hR (Multiplicative.ofAdd.injective heq), hu]
    have hproj_eq : projS (coact3 (j a)) = AddMonoidAlgebra.single u₀ ((j a).coeff u₀) :=
      toricRing_induction_linear
        (P := fun x => projS (coact3 x) = AddMonoidAlgebra.single u₀ (x.coeff u₀))
        (by simp) (fun _ _ hx hy => by simp [map_add, hx, hy])
        (fun u c => by
          rw [show AddMonoidAlgebra.single u c = c • charMonomial K u by
            simp [charMonomial_def, AddMonoidAlgebra.smul_single], map_smul, map_smul, hproj_single]
          by_cases hu : u = u₀
          · subst hu; simp [charMonomial_def, AddMonoidAlgebra.smul_single]
          · simp [hu, charMonomial_def, Ne.symm hu]) (j a)
    have hcoact3_j : coact3 (j a) =
        TensorProduct.map (πS.comp j).toLinearMap
          (TensorProduct.map j.toLinearMap (πS.comp j).toLinearMap)
          (LinearMap.lTensor A (Coalgebra.comul (R := K) (A := A))
            (Coalgebra.comul (R := K) a)) := by
      change (Algebra.TensorProduct.map πS (Algebra.TensorProduct.map (.id K _) πS))
          ((Algebra.TensorProduct.map (.id K _) ΔS) (ΔS (j a))) = _
      rw [hcomul_φ a]
      exact LinearMap.congr_fun
        (show ((Algebra.TensorProduct.map πS (Algebra.TensorProduct.map (.id K _) πS)).comp
              ((Algebra.TensorProduct.map (.id K _) ΔS).comp
                (Algebra.TensorProduct.map j j))).toLinearMap =
            TensorProduct.map (πS.comp j).toLinearMap
              (TensorProduct.map j.toLinearMap (πS.comp j).toLinearMap) ∘ₗ
              LinearMap.lTensor A (Coalgebra.comul (R := K) (A := A)) from
          TensorProduct.ext' fun x y => by
            change πS (j x) ⊗ₜ[K] (Algebra.TensorProduct.map (.id K _) πS) (ΔS (j y)) =
              πS (j x) ⊗ₜ[K] (TensorProduct.map j.toLinearMap (πS.comp j).toLinearMap)
                (Coalgebra.comul (R := K) y)
            rw [hcomul_φ y]; congr 1
            exact LinearMap.congr_fun (show (Algebra.TensorProduct.map (.id K _) πS).toLinearMap ∘ₗ
                (Algebra.TensorProduct.map j j).toLinearMap =
                TensorProduct.map j.toLinearMap (πS.comp j).toLinearMap from
              TensorProduct.ext' fun _ _ => rfl) (Coalgebra.comul (R := K) y))
        (Coalgebra.comul (R := K) a)
    refine ⟨tensorMiddleEval (evalL.comp (πS.comp j).toLinearMap)
        (evalR.comp (πS.comp j).toLinearMap)
        (LinearMap.lTensor A (Coalgebra.comul (R := K) (A := A)) (Coalgebra.comul (R := K) a)), ?_⟩
    change j _ = AddMonoidAlgebra.single u₀ ((j a).coeff u₀); rw [← hproj_eq, hcoact3_j]
    exact (LinearMap.congr_fun (tensorMiddleEval_comp_map evalL evalR
      (πS.comp j).toLinearMap j.toLinearMap) _).symm
  · rintro f ⟨a, rfl⟩
    refine ⟨Algebra.TensorProduct.map j.rangeRestrict j.rangeRestrict (Coalgebra.comul (R := K) a),
      ?_⟩
    change ((Algebra.TensorProduct.map A'.val A'.val).comp
        (Algebra.TensorProduct.map j.rangeRestrict j.rangeRestrict))
      (Coalgebra.comul (R := K) a) = ΔS (j a)
    rw [← Algebra.TensorProduct.map_comp]; exact (hcomul_φ a).symm

/-- **Universal semidirect isomorphism**: any semidirect action of a torus $T \cong
\mathrm{Spec}\,K[\mathbb{Z}^r]$ on a vector group $U \cong \mathrm{Spec}\,\mathrm{Sym}(K^k)$
acting on coordinate generators with weights $\chi : \mathrm{Fin}\,k \to \mathbb{Z}^r$ has
coordinate Hopf algebra isomorphic (as a bialgebra) to
`(gaSemidirectAction K (Fin k) (Fin r → ℤ) χ).coordinateHopfAlgebra`. -/
noncomputable def semidirectAction_iso_gaSemidirectAction {K : Type u} [Field K] {k r : ℕ}
    {U T : CommHopfAlgCat.{u} K}
    (act : TauCeti.GrpObj.Action T.grpObj U.grpObj)
    (eU : U ≃ₐc[K] SymmetricAlgebra K (Fin k → K))
    (eT : T ≃ₐc[K] MonoidAlgebra K (Multiplicative (Fin r → ℤ)))
    (χ : Fin k → (Fin r → ℤ))
    (hwt : ∀ j : Fin k,
      act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) =
        eT.symm (MonoidAlgebra.single (Multiplicative.ofAdd (χ j)) (1 : K)) ⊗ₜ[K]
          eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.single j (1 : K)))) :
    act.coordinateHopfAlgebra ≃ₐc[K]
      (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).coordinateHopfAlgebra := by
  refine coordHopf_bialgEquiv_of_equiv act
    (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ) eU eT fun u => ?_
  obtain ⟨v, rfl⟩ := eU.symm.surjective u
  exact DFunLike.congr_fun
    (show (Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eU.toAlgEquiv.toAlgHom).comp
          (act.hom.unop.hom.comp eU.symm.toAlgEquiv.toAlgHom) =
        (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).hom.unop.hom.comp
          (eU.toAlgEquiv.toAlgHom.comp eU.symm.toAlgEquiv.toAlgHom) by
      apply SymmetricAlgebra.algHom_ext; apply (Pi.basisFun K (Fin k)).ext; intro j
      change Algebra.TensorProduct.map eT.toAlgEquiv.toAlgHom eU.toAlgEquiv.toAlgHom
          (act.hom.unop.hom (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.basisFun K (Fin k) j))))
        = (gaSemidirectAction.{u, 0, 0} K (Fin k) (Fin r → ℤ) χ).hom.unop.hom
          (eU (eU.symm (SymmetricAlgebra.ι K (Fin k → K) (Pi.basisFun K (Fin k) j))))
      rw [Pi.basisFun_apply, hwt j, Algebra.TensorProduct.map_tmul]
      change eT (eT.symm _) ⊗ₜ[K] eU (eU.symm _) = _
      rw [BialgEquiv.apply_symm_apply, BialgEquiv.apply_symm_apply, gaSemidirectAction_hom_ι]) v

end StdOrthantBridge

end Papers.arxiv_2510_16638
