module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morton E. Harris, "A Classification of the
   Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in
   Finite Group Modular Representation Theory", arXiv:2501.17197 (v5),
   https://arxiv.org/abs/2501.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Papers.arxiv_2501_17197.Defs

/-!
# Finite-Field Descent, Property (1), and Theorem 2

This module formalizes finite-subfield arithmetic and finite-field descent results from Morton E.
Harris, *A Classification of the Isomorphism Types of Indecomposable and Simple Modules that
Refines the Green Theory in Finite Group Modular Representation Theory* (`arXiv:2501.17197v5`):

- Finiteness and cardinality of the prime subfield `primeSubfield Φ`, Property (1)
  (`finite_subfield_closure_of_isAlgebraic`), closure of finite subfields under join
  (`finite_sup_of_finite`), and Galois properties of finite subfields and algebraic closures
  (`isGalois_of_finite_fields`, `isGalois_of_finite_subfields`,
  `isGalois_of_finite_subfield_algClosure`).
- Faithfulness of `repBaseChange` over fields, reflection of indecomposability
  (`indecomposable_of_indecomposable_repBaseChange`), finite-subfield descent of relatively
  projective representations (`exists_finite_subfield_descent_of_isRelProjective`), and
  **Theorem 2** (`theorem2_finite_field_descent_rep`, `theorem2_finite_field_descent`).
- Finite-subfield descent of retracts (`exists_finite_subfield_retract_descent`) and isomorphisms
  (`exists_finite_subfield_iso_descent`) between base-changed finite-dimensional representations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Prime subfield, Property (1), and Galois extensions of finite subfields -/

section PrimeSubfieldAndGalois

/-- The canonical ring isomorphism `ZMod p ≃+* primeSubfield Φ` for a field `Φ` of prime
characteristic `p`. -/
def zmodEquivPrimeSubfield {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime] [CharP Φ p] :
    ZMod p ≃+* primeSubfield Φ := by
  let f : ZMod p →+* Φ := ZMod.castHom (m := p) dvd_rfl Φ
  have hrange : f.fieldRange = primeSubfield Φ := ZMod.fieldRange_castHom_eq_bot p
  let g : ZMod p →+* primeSubfield Φ :=
    { toFun := fun x ↦ ⟨f x, hrange ▸ ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y ↦ Subtype.ext (map_add f x y) }
  refine RingEquiv.ofBijective g ⟨fun x y h ↦ f.injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨a, ha⟩
  rw [← hrange] at ha
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x, Subtype.ext rfl⟩

/-- The prime subfield `F = primeSubfield Φ` of a characteristic-`p` field is finite. -/
theorem finite_primeSubfield {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime] [CharP Φ p] :
    Finite (primeSubfield Φ) :=
  Finite.of_equiv (ZMod p) (zmodEquivPrimeSubfield (Φ := Φ) p).toEquiv

/-- The prime subfield `F = primeSubfield Φ` of a characteristic-`p` field has order `p`. -/
theorem natCard_primeSubfield {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime] [CharP Φ p] :
    Nat.card (primeSubfield Φ) = p := by
  rw [← Nat.card_congr (zmodEquivPrimeSubfield (Φ := Φ) p).toEquiv, Nat.card_zmod]

/-- The prime subfield lies in `Delta Φ`. -/
theorem primeSubfield_mem_delta {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime] [CharP Φ p] :
    primeSubfield Φ ∈ Delta Φ :=
  finite_primeSubfield p

/-- **Property (1)** of Harris (`arXiv:2501.17197v5`): if `Φ` is algebraic over its prime subfield
`F` of prime order `p`, then every finitely generated subfield `Subfield.closure s` of `Φ` is
finite. -/
theorem finite_subfield_closure_of_isAlgebraic {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime]
    [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ] {s : Set Φ} (hs : s.Finite) :
    Finite (Subfield.closure s) := by
  have _ : Finite (primeSubfield Φ) := finite_primeSubfield p
  have _ : Finite s := hs.to_subtype
  let E : IntermediateField (primeSubfield Φ) Φ := IntermediateField.adjoin (primeSubfield Φ) s
  have _ : FiniteDimensional (primeSubfield Φ) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := primeSubfield Φ) x).isIntegral
  have _ : Finite E := Module.finite_of_finite (primeSubfield Φ)
  have hle : Subfield.closure s ≤ E.toSubfield :=
    Subfield.closure_le.mpr (IntermediateField.subset_adjoin (primeSubfield Φ) s)
  exact Finite.of_injective (Subfield.inclusion hle) (Subfield.inclusion hle).injective

/-- Under the algebraic assumption over the prime subfield, the join of two finite subfields of
`Φ` is finite. -/
theorem finite_sup_of_finite {Φ : Type u} [Field Φ] (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (K L : Subfield Φ) [Finite K] [Finite L] :
    Finite (K ⊔ L : Subfield Φ) := by
  have hs : ((K : Set Φ) ∪ (L : Set Φ)).Finite :=
    Set.Finite.union (Set.toFinite (K : Set Φ)) (Set.toFinite (L : Set Φ))
  have _ : Finite (Subfield.closure ((K : Set Φ) ∪ (L : Set Φ))) :=
    finite_subfield_closure_of_isAlgebraic p hs
  have hle : K ⊔ L ≤ Subfield.closure ((K : Set Φ) ∪ (L : Set Φ)) :=
    sup_le (Set.subset_union_left.trans Subfield.subset_closure)
      (Set.subset_union_right.trans Subfield.subset_closure)
  exact Finite.of_injective (Subfield.inclusion hle) (Subfield.inclusion hle).injective

/-- Every extension of finite fields is Galois. -/
theorem isGalois_of_finite_fields {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] : IsGalois K L := by
  have _ : FiniteDimensional K L := Module.Finite.of_finite
  let _ : Fintype K := Fintype.ofFinite K
  have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L
  have hcard : Nat.card (L ≃ₐ[K] L) = Module.finrank K L := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  exact IsGalois.of_card_aut_eq_finrank (F := K) (E := L) hcard

/-- Any inclusion `K ≤ L` with `L` a finite subfield of `Φ` is a finite-dimensional field
extension. -/
theorem finiteDimensional_of_finite_subfields {Φ : Type u} [Field Φ] {K L : Subfield Φ}
    [Finite L] (hKL : K ≤ L) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    FiniteDimensional K L := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  exact Module.Finite.of_finite

/-- Any inclusion `K ≤ L` of finite subfields of `Φ` is a Galois extension. -/
theorem isGalois_of_finite_subfields {Φ : Type u} [Field Φ] {K L : Subfield Φ}
    [Finite K] [Finite L] (hKL : K ≤ L) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    IsGalois K L := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  exact isGalois_of_finite_fields

/-- An algebraic closure `Φ` of its prime subfield is Galois over every finite subfield `K ≤ Φ`. -/
theorem isGalois_of_finite_subfield_algClosure {Φ : Type u} [Field Φ]
    [IsAlgClosure (primeSubfield Φ) Φ] (K : Subfield Φ) [Finite K] :
    IsGalois K Φ := by
  have _ : IsAlgClosed Φ := IsAlgClosure.isAlgClosed (primeSubfield Φ)
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  have hbot : primeSubfield Φ ≤ K := bot_le
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion hbot).toAlgebra
  have _ : IsScalarTower (primeSubfield Φ) K Φ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsAlgebraic K Φ :=
    ⟨fun x ↦ ((Algebra.IsAlgebraic.isAlgebraic (R := primeSubfield Φ) x).isIntegral.tower_top
      (A := K)).isAlgebraic⟩
  have _ : PerfectField K := PerfectField.ofFinite
  have _ : Algebra.IsSeparable K Φ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Normal K Φ := ⟨fun x ↦ IsAlgClosed.splits ((minpoly K x).map (algebraMap K Φ))⟩
  exact ⟨⟩

end PrimeSubfieldAndGalois

/-! ### Base change faithfulness, relative projectivity, and Theorem 2 -/

section BaseChangeAndTheorem2

/-- Base change along a field extension preserves relative `Q`-projectivity. -/
private lemma isRelProjective_repBaseChange_aux {K L G : Type u} [Field K] [Field L] [Group G]
    [Algebra K L] {Q : Subgroup G} {Y : Rep.{u} K G} (hQ : Y.IsRelProjective Q) :
    ((repBaseChange L).obj Y).IsRelProjective Q := by
  obtain ⟨A, i, r, hir⟩ := Rep.isRelProjective_iff_exists_retract_ind.mp hQ
  refine Rep.isRelProjective_iff_exists_retract_ind.mpr
    ⟨(repBaseChange L).obj A,
     (repBaseChange L).map i ≫ (repBaseChangeIndIso Q.subtype A).inv,
     (repBaseChangeIndIso Q.subtype A).hom ≫ (repBaseChange L).map r, ?_⟩
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, hir,
    CategoryTheory.Functor.map_id]

private lemma tmul_one_injective {K L : Type u} [Field K] [Field L] [Algebra K L]
    {V : Type u} [AddCommGroup V] [Module K V] :
    Function.Injective (fun v : V ↦ (1 : L) ⊗ₜ[K] v) := by
  obtain ⟨s, hs⟩ := Submodule.exists_isCompl (Submodule.span K ({(1 : L)} : Set L))
  let p1 : L →ₗ[K] Submodule.span K ({(1 : L)} : Set L) := Submodule.projectionOnto _ s hs
  let e1 : K ≃ₗ[K] Submodule.span K ({(1 : L)} : Set L) :=
    LinearEquiv.toSpanNonzeroSingleton K L (1 : L) one_ne_zero
  let ψ : L →ₗ[K] K := e1.symm.toLinearMap.comp p1
  have hψ1 : ψ 1 = 1 := by
    have hmem : (1 : L) ∈ Submodule.span K ({(1 : L)} : Set L) :=
      Submodule.subset_span (Set.mem_singleton 1)
    have hp1 : p1 1 = ⟨1, hmem⟩ := Submodule.projectionOnto_apply_left hs ⟨1, hmem⟩
    have he1 : e1 1 = ⟨1, hmem⟩ := by ext; simp [e1]
    change e1.symm (p1 1) = 1
    rw [hp1, ← he1]
    exact e1.symm_apply_apply 1
  let eval : L ⊗[K] V →ₗ[K] V := TensorProduct.lift (LinearMap.lsmul K V |>.comp ψ)
  intro v₁ v₂ h
  simpa [eval, hψ1] using congrArg eval h

/-- Over a field extension, `repBaseChange L` is faithful on morphisms. -/
theorem repBaseChange_map_injective {K L G : Type u} [Field K] [Field L] [Group G] [Algebra K L]
    {V W : Rep.{u} K G} :
    Function.Injective ((repBaseChange (K := K) (G := G) L).map : (V ⟶ W) → _) := by
  intro f₁ f₂ h
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
  have hv := congrArg (fun φ : (repBaseChange L).obj V ⟶ (repBaseChange L).obj W ↦
    φ.hom ((1 : L) ⊗ₜ[K] v)) h
  rw [repBaseChange_map_tmul, repBaseChange_map_tmul] at hv
  exact tmul_one_injective hv

/-- If `L ⊗[K] Y` is indecomposable in `Rep L G`, then `Y` is indecomposable in `Rep K G`. -/
theorem indecomposable_of_indecomposable_repBaseChange {K L G : Type u} [Field K] [Field L]
    [Group G] [Algebra K L] {Y : Rep.{u} K G}
    (h : Indecomposable ((repBaseChange L).obj Y)) : Indecomposable Y := by
  have ⟨hnotZero, hidem⟩ := TauCeti.indecomposable_iff_idempotent_eq_zero_or_id.mp h
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id
    (fun hY0 ↦ hnotZero ((repBaseChange L).map_isZero hY0)) fun e he ↦ ?_
  have he' : (repBaseChange L).map e ≫ (repBaseChange L).map e = (repBaseChange L).map e := by
    rw [← CategoryTheory.Functor.map_comp, he]
  rcases hidem ((repBaseChange L).map e) he' with h0 | h1
  · exact Or.inl (repBaseChange_map_injective
      (h0.trans (CategoryTheory.Functor.map_zero (repBaseChange L) Y Y).symm))
  · exact Or.inr (repBaseChange_map_injective
      (h1.trans (CategoryTheory.Functor.map_id (repBaseChange L) Y).symm))

/-- **Finite-field descent of relatively projective representations**: if `Φ` is algebraic over its
prime subfield of prime order `p`, `J ≤ Φ`, `X : Rep J G` is finite-dimensional and relatively
`Q`-projective, then `X` descends to a finite-dimensional relatively `Q`-projective representation
`Y : Rep K G` over a finite subfield `K ≤ J`. -/
theorem exists_finite_subfield_descent_of_isRelProjective {Φ G : Type u} [Field Φ] [Group G]
    [Finite G] (p : ℕ) [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (J : Subfield Φ) (X : Rep.{u} J G) [Module.Finite J X] (Q : Subgroup G)
    (hQ : X.IsRelProjective Q) :
    ∃ (K : Subfield Φ) (hKJ : K ≤ J), Finite K ∧
      ∃ (Y : Rep.{u} K G), Module.Finite K Y ∧ Y.IsRelProjective Q ∧
        let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
        Nonempty ((repBaseChange J).obj Y ≅ X) := by
  classical
  let n : ℕ := Module.finrank J X.V
  let b : Module.Basis (Fin n) J X.V := Module.finBasis J X.V
  obtain ⟨φ, hφ⟩ := Rep.isRelProjective_iff_exists_relTrace_eq_id.mp hQ
  let S₁ : Set Φ := Set.range fun t : G × Fin n × Fin n ↦
    ((b.repr (X.ρ t.1 (b t.2.2)) t.2.1 : J) : Φ)
  let S₂ : Set Φ := Set.range fun t : Fin n × Fin n ↦
    ((b.repr (φ.hom (b t.2)) t.1 : J) : Φ)
  have hS_fin : (S₁ ∪ S₂).Finite := (Set.finite_range _).union (Set.finite_range _)
  let K : Subfield Φ := Subfield.closure (S₁ ∪ S₂)
  have hK_fin : Finite K := finite_subfield_closure_of_isAlgebraic p hS_fin
  have hKJ : K ≤ J := Subfield.closure_le.mpr <| by
    rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact (b.repr (X.ρ t.1 (b t.2.2)) t.2.1).2
    · exact (b.repr (φ.hom (b t.2)) t.1).2
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  let emb : (Fin n → K) → X.V := fun v ↦ ∑ j : Fin n, algebraMap K J (v j) • b j
  have hemb_add (v w : Fin n → K) : emb (v + w) = emb v + emb w := by
    simp [emb, map_add, add_smul, Finset.sum_add_distrib]
  have hemb_sum (s : Finset (G ⧸ Q)) (f : (G ⧸ Q) → (Fin n → K)) :
      emb (∑ x ∈ s, f x) = ∑ x ∈ s, emb (f x) := by
    induction s using Finset.induction with
    | empty => simp [emb]
    | @insert x s hx ih => simp [Finset.sum_insert hx, hemb_add, ih]
  have hemb_smul (r : K) (v : Fin n → K) : emb (r • v) = algebraMap K J r • emb v := by
    simp [emb, map_mul, mul_smul, Finset.smul_sum]
  have hemb_coord (v : Fin n → K) (j : Fin n) : b.repr (emb v) j = algebraMap K J (v j) := by
    simp [emb, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply, Algebra.smul_def]
  have hemb_inj : Function.Injective emb := by
    intro v w h
    funext i
    exact (algebraMap K J).injective (by rw [← hemb_coord v i, ← hemb_coord w i, h])
  let matLin (m : Fin n → Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v i ↦ ∑ j : Fin n, m i j * v j
      map_add' := fun v w ↦ by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hemb_mat (f : X.V →ₗ[J] X.V) (m : Fin n → Fin n → K)
      (hm : ∀ i j, algebraMap K J (m i j) = b.repr (f (b j)) i) (v : Fin n → K) :
      emb (matLin m v) = f (emb v) := by
    calc emb (matLin m v)
        = ∑ i : Fin n, (∑ j : Fin n, algebraMap K J (m i j) * algebraMap K J (v j)) • b i := by
          simp [emb, matLin, map_sum, map_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, (algebraMap K J (v j) * b.repr (f (b j)) i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hm, mul_comm]
      _ = ∑ j : Fin n, algebraMap K J (v j) • (∑ i : Fin n, b.repr (f (b j)) i • b i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      _ = ∑ j : Fin n, algebraMap K J (v j) • f (b j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [b.sum_repr]
      _ = f (emb v) := by simp [emb, map_sum, map_smul]
  let a : G → Fin n → Fin n → K := fun g i j ↦
    ⟨((b.repr (X.ρ g (b j)) i : J) : Φ), Subfield.subset_closure (Or.inl ⟨(g, i, j), rfl⟩)⟩
  let c : Fin n → Fin n → K := fun i j ↦
    ⟨((b.repr (φ.hom (b j)) i : J) : Φ), Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩)⟩
  have hemb_ρ (g : G) (v : Fin n → K) : emb (matLin (a g) v) = X.ρ g (emb v) :=
    hemb_mat (X.ρ g) (a g) (fun _ _ ↦ Subtype.ext rfl) v
  have hemb_φ (v : Fin n → K) : emb (matLin c v) = φ.hom (emb v) :=
    hemb_mat φ.hom.toLinearMap c (fun _ _ ↦ Subtype.ext rfl) v
  let ρK : Representation K G (Fin n → K) :=
    { toFun := fun g ↦ matLin (a g)
      map_one' := LinearMap.ext fun v ↦ hemb_inj (by rw [hemb_ρ]; simp)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun v ↦ hemb_inj (by
        rw [mul_apply_eq_comp, hemb_ρ, hemb_ρ, hemb_ρ, map_mul, mul_apply_eq_comp]) }
  let Y : Rep.{u} K G := Rep.of ρK
  let φK : Rep.res Q.subtype Y ⟶ Rep.res Q.subtype Y :=
    Rep.ofHom (X := Rep.res Q.subtype Y) (Y := Rep.res Q.subtype Y)
      { toLinearMap := matLin c
        isIntertwining' := fun q ↦ LinearMap.ext fun v ↦ hemb_inj (by
          change emb (matLin c (matLin (a (q : G)) v)) = emb (matLin (a (q : G)) (matLin c v))
          rw [hemb_φ, hemb_ρ, hemb_ρ, hemb_φ]
          exact congrFun (congrArg DFunLike.coe (φ.hom.isIntertwining' q)) (emb v)) }
  have hY_rel : Y.IsRelProjective Q := by
    refine Rep.isRelProjective_iff_exists_relTrace_eq_id.mpr ⟨φK, ?_⟩
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ hemb_inj ?_))
    let _ := Q.fintypeQuotientOfFiniteIndex
    have htrY : (Rep.relTrace Q φK).hom v =
        ∑ q : G ⧸ Q, Y.ρ q.out (φK.hom (Y.ρ (q.out : G)⁻¹ v)) := Rep.relTrace_def Q φK v
    have htrX : (Rep.relTrace Q φ).hom (emb v) =
        ∑ q : G ⧸ Q, X.ρ q.out (φ.hom (X.ρ (q.out : G)⁻¹ (emb v))) := Rep.relTrace_def Q φ (emb v)
    change emb ((Rep.relTrace Q φK).hom v) = emb v
    rw [htrY, hemb_sum]
    calc ∑ q : G ⧸ Q, emb (Y.ρ q.out (φK.hom (Y.ρ (q.out : G)⁻¹ v)))
        = ∑ q : G ⧸ Q, X.ρ q.out (φ.hom (X.ρ (q.out : G)⁻¹ (emb v))) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          change emb (matLin (a q.out) (matLin c (matLin (a (q.out : G)⁻¹) v))) = _
          rw [hemb_ρ, hemb_φ, hemb_ρ]
      _ = (Rep.relTrace Q φ).hom (emb v) := htrX.symm
      _ = emb v := by rw [hφ]; rfl
  let embHom : Y ⟶ (repRestrictScalars K).obj X :=
    Rep.ofHom (X := Y) (Y := (repRestrictScalars K).obj X)
      { toFun := fun v ↦ (⟨emb v⟩ : ResCarrier K J X.V)
        map_add' := fun v w ↦ ResCarrier.ext (hemb_add v w)
        map_smul' := fun r v ↦ ResCarrier.ext (hemb_smul r v)
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ ResCarrier.ext (hemb_ρ g v) }
  let fwd : (repBaseChange J).obj Y ⟶ X := repBaseChangeLiftHom embHom
  let fwdLin : (J ⊗[K] (Fin n → K)) →ₗ[J] X.V := fwd.hom.toLinearMap
  let invLin : X.V →ₗ[J] (J ⊗[K] (Fin n → K)) :=
    { toFun := fun x ↦ ∑ j : Fin n, (b.repr x j) ⊗ₜ[K] Pi.single j (1 : K)
      map_add' := fun x y ↦ by
        simp only [map_add, Finsupp.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  have hleft : invLin.comp fwdLin = LinearMap.id := by
    apply LinearMap.ext
    intro (x : J ⊗[K] (Fin n → K))
    induction x using TensorProduct.inductionOn with
    | tmul r v =>
      change invLin (fwd.hom (r ⊗ₜ[K] v)) = r ⊗ₜ[K] v
      rw [repBaseChangeLiftHom_tmul]
      change invLin (r • emb v) = r ⊗ₜ[K] v
      rw [map_smul]
      have hv_eq : v = ∑ j : Fin n, v j • Pi.single j (1 : K) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      calc r • invLin (emb v)
          = ∑ j : Fin n, (r * algebraMap K J (v j)) ⊗ₜ[K] Pi.single j (1 : K) := by
            simp only [invLin, LinearMap.coe_mk, AddHom.coe_mk, hemb_coord, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [TensorProduct.smul_tmul', smul_eq_mul]
        _ = ∑ j : Fin n, r ⊗ₜ[K] (v j • Pi.single j (1 : K)) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        _ = r ⊗ₜ[K] (∑ j : Fin n, v j • Pi.single j (1 : K)) :=
            (TensorProduct.tmul_sum r _ _).symm
        _ = r ⊗ₜ[K] v := by rw [← hv_eq]
    | add x y hx hy =>
      change invLin (fwdLin (x + y)) = x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  have hright : fwdLin.comp invLin = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change fwdLin (∑ j : Fin n, b.repr x j ⊗ₜ[K] Pi.single j (1 : K)) = x
    rw [map_sum]
    calc ∑ j : Fin n, fwdLin (b.repr x j ⊗ₜ[K] Pi.single j (1 : K))
        = ∑ j : Fin n, b.repr x j • emb (Pi.single j (1 : K)) :=
          Finset.sum_congr rfl fun j _ ↦
            repBaseChangeLiftHom_tmul embHom (b.repr x j) (Pi.single j (1 : K))
      _ = ∑ j : Fin n, b.repr x j • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (b.repr x j • ·) ?_
          change ∑ i : Fin n, algebraMap K J ((Pi.single j (1 : K) : Fin n → K) i) • b i = b j
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
      _ = x := b.sum_repr x
  let eIso : (repBaseChange J).obj Y ≅ X :=
    Rep.mkIso
      { toLinearEquiv := LinearEquiv.ofLinearMap fwdLin invLin hright hleft
        isIntertwining' := fwd.hom.isIntertwining' }
  exact ⟨K, hKJ, hK_fin, Y, inferInstanceAs (Module.Finite K (Fin n → K)), hY_rel, ⟨eIso⟩⟩

/-- **Theorem 2** of Harris (`arXiv:2501.17197v5`), representation form: if `J ≤ Φ` and
`X : Rep J G` is a finite-dimensional indecomposable representation with Green vertex `Q`, then
there exist a finite subfield `K ≤ J` and a finite-dimensional indecomposable `Y : Rep K G` with
Green vertex `Q` such that `J ⊗[K] Y ≅ X`. -/
theorem theorem2_finite_field_descent_rep {Φ G : Type u} [Field Φ] [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (J : Subfield Φ) (X : Rep.{u} J G) [Module.Finite J X] (Q : Subgroup G)
    (hQ : X.IsGreenVertex Q) :
    ∃ (K : Subfield Φ) (hKJ : K ≤ J), Finite K ∧
      ∃ (Y : Rep.{u} K G), Module.Finite K Y ∧ Y.IsGreenVertex Q ∧
        let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
        Nonempty ((repBaseChange J).obj Y ≅ X) := by
  obtain ⟨K, hKJ, hK_fin, Y, hY_fin, hY_rel, ⟨eIso⟩⟩ :=
    exists_finite_subfield_descent_of_isRelProjective p J X Q hQ.isRelProjective
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  have hY_ind : Indecomposable Y :=
    indecomposable_of_indecomposable_repBaseChange (hQ.indecomposable.of_iso eIso.symm)
  obtain ⟨P, hPQ, hP⟩ := Rep.exists_isGreenVertex_le Q hY_ind hY_rel
  have hX_relP : X.IsRelProjective P :=
    (isRelProjective_repBaseChange_aux hP.isRelProjective).of_iso eIso
  have hPeqQ : P = Q := hQ.eq_of_le_of_isRelProjective hPQ hX_relP
  exact ⟨K, hKJ, hK_fin, Y, hY_fin, hPeqQ ▸ hP, ⟨eIso⟩⟩

/-- **Theorem 2** of Harris (`arXiv:2501.17197v5`), `FI(Ω(G))` / `ITI` form: if `J ≤ Φ` and
`X ∈ ITI(JG)` has Green vertex `Q`, then there exist a finite subfield `K ≤ J` and `Y ∈ ITI(KG)`
such that `(K, Y) ∈ FI(Ω(G))`, `Q` is a Green vertex of `Y`, and `J ⊗[K] Y ≅ X`. -/
theorem theorem2_finite_field_descent {Φ G : Type u} [Field Φ] [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (J : Subfield Φ) (X : ITI J G) (Q : Subgroup G) (hQ : X.IsGreenVertex Q) :
    ∃ (K : Subfield Φ) (hKJ : K ≤ J) (Y : ITI K G),
      (⟨K, Y⟩ : IΩ Φ G) ∈ FIΩ Φ G ∧ Y.IsGreenVertex Q ∧
        let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
        Nonempty ((repBaseChange J).obj Y.rep ≅ X.rep) := by
  obtain ⟨K, hKJ, hK_fin, Y, hY_fin, hY_vtx, ⟨eIso⟩⟩ :=
    theorem2_finite_field_descent_rep p J X.rep Q hQ
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  let Ycls : ITI K G := ITI.mk Y hY_vtx.indecomposable
  obtain ⟨eRep⟩ := ITI.rep_iso_of_mk hY_vtx.indecomposable
  refine ⟨K, hKJ, Ycls, hK_fin, (ITI.isGreenVertex_mk_iff hY_vtx.indecomposable).mpr hY_vtx, ?_⟩
  exact ⟨(repBaseChange J).mapIso eRep ≪≫ eIso⟩

end BaseChangeAndTheorem2

/-! ### Finite-subfield descent of morphisms, retracts, and isomorphisms -/

section MorphismRetractIsoDescent

/-- Canonical additive map `L ⊗[K] U →+ J ⊗[K] U` induced by subfield inclusions `K ≤ L ≤ J`. -/
private def baseChangeSubfieldInclusion {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J) (U : Rep.{u} K G) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
    (L ⊗[K] U.V) →+ (J ⊗[K] U.V) :=
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
  have _ : IsScalarTower K L J := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  (LinearMap.rTensor U.V (IsScalarTower.toAlgHom K L J).toLinearMap).toAddMonoidHom

private lemma baseChangeSubfieldInclusion_tmul {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J) (U : Rep.{u} K G) (a : L) (u : U.V) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
    let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
    baseChangeSubfieldInclusion hKL hLJ U (a ⊗ₜ[K] u) = algebraMap L J a ⊗ₜ[K] u :=
  rfl

private lemma baseChangeSubfieldInclusion_smul {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J) (U : Rep.{u} K G)
    (a : L) (x : let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra; L ⊗[K] U.V) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
    let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
    baseChangeSubfieldInclusion hKL hLJ U (a • x) =
      algebraMap L J a • baseChangeSubfieldInclusion hKL hLJ U x := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
  dsimp only
  induction x using TensorProduct.inductionOn with
  | tmul b u =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, baseChangeSubfieldInclusion_tmul,
      baseChangeSubfieldInclusion_tmul, map_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma baseChangeSubfieldInclusion_ρ {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J) (U : Rep.{u} K G) (g : G)
    (x : let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra; L ⊗[K] U.V) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
    baseChangeSubfieldInclusion hKL hLJ U ((Representation.baseChange L U.ρ g) x) =
      (Representation.baseChange J U.ρ g) (baseChangeSubfieldInclusion hKL hLJ U x) := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
  dsimp only
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    rw [Representation.baseChange_apply, LinearMap.baseChange_tmul,
      baseChangeSubfieldInclusion_tmul, baseChangeSubfieldInclusion_tmul,
      Representation.baseChange_apply, LinearMap.baseChange_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

private lemma baseChangeSubfieldInclusion_injective {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J) (U : Rep.{u} K G) [Module.Finite K U] :
    Function.Injective (baseChangeSubfieldInclusion hKL hLJ U) := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
  let bU : Module.Basis (Fin (Module.finrank K U.V)) K U.V := Module.finBasis K U.V
  let bUL := bU.baseChange L
  let bUJ := bU.baseChange J
  have hbasis (j : Fin (Module.finrank K U.V)) :
      baseChangeSubfieldInclusion hKL hLJ U (bUL j) = bUJ j := by
    rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
      baseChangeSubfieldInclusion_tmul, map_one]
  have hcoord (x : L ⊗[K] U.V) (i : Fin (Module.finrank K U.V)) :
      bUJ.repr (baseChangeSubfieldInclusion hKL hLJ U x) i = algebraMap L J (bUL.repr x i) := by
    rw [← bUL.sum_repr x, map_sum, map_sum]
    change (Finsupp.lapply (R := J) i)
      (∑ j, bUJ.repr (baseChangeSubfieldInclusion hKL hLJ U ((bUL.repr x j) • bUL j))) = _
    rw [map_sum]
    have hterm (j : Fin (Module.finrank K U.V)) :
        (Finsupp.lapply (R := J) i)
          (bUJ.repr (baseChangeSubfieldInclusion hKL hLJ U ((bUL.repr x j) • bUL j))) =
          if j = i then algebraMap L J (bUL.repr x j) else 0 := by
      change bUJ.repr (baseChangeSubfieldInclusion hKL hLJ U ((bUL.repr x j) • bUL j)) i = _
      rw [baseChangeSubfieldInclusion_smul, map_smul, hbasis, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> simp
    simp [hterm]
  intro x y hxy
  apply bUL.repr.injective
  refine Finsupp.ext fun i ↦ (algebraMap L J).injective ?_
  rw [← hcoord x i, ← hcoord y i, hxy]

/-- Descend a morphism `f : J ⊗[K] V ⟶ J ⊗[K] W` to `L ⊗[K] V ⟶ L ⊗[K] W` when all matrix entries
of `f` with respect to finite `K`-bases of `V` and `W` lie in `L`. -/
private lemma exists_hom_descent_of_mem {Φ G : Type u} [Field Φ] [Group G]
    {K L J : Subfield Φ} (hKL : K ≤ L) (hLJ : L ≤ J)
    {V W : Rep.{u} K G} [Module.Finite K W]
    (bV : Module.Basis (Fin (Module.finrank K V.V)) K V.V)
    (bW : Module.Basis (Fin (Module.finrank K W.V)) K W.V)
    (f : let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
      (repBaseChange J).obj V ⟶ (repBaseChange J).obj W)
    (hmem : ∀ i j,
      let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
      (((bW.baseChange J).repr (f.hom ((1 : J) ⊗ₜ[K] bV j)) i : J) : Φ) ∈ L) :
    let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
    ∃ fL : (repBaseChange L).obj V ⟶ (repBaseChange L).obj W,
      ∀ x : L ⊗[K] V.V,
        baseChangeSubfieldInclusion hKL hLJ W (fL.hom x) =
          f.hom (baseChangeSubfieldInclusion hKL hLJ V x) := by
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  let _ : Algebra L J := (Subfield.inclusion hLJ).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion (hKL.trans hLJ)).toAlgebra
  let bVL := bV.baseChange L
  let bWL := bW.baseChange L
  let bWJ := bW.baseChange J
  let fLin : (J ⊗[K] V.V) →ₗ[J] (J ⊗[K] W.V) := f.hom.toLinearMap
  let coeffs (i : Fin (Module.finrank K W.V)) (j : Fin (Module.finrank K V.V)) : L :=
    ⟨((bWJ.repr (fLin ((1 : J) ⊗ₜ[K] bV j)) i : J) : Φ), hmem i j⟩
  have hcoeffs (i j) : algebraMap L J (coeffs i j) = bWJ.repr (fLin ((1 : J) ⊗ₜ[K] bV j)) i :=
    Subtype.ext rfl
  let fL_lin : (L ⊗[K] V.V) →ₗ[L] (L ⊗[K] W.V) :=
    bVL.constr L fun j ↦ ∑ i : Fin (Module.finrank K W.V), coeffs i j • bWL i
  have hcomm (x : L ⊗[K] V.V) :
      baseChangeSubfieldInclusion hKL hLJ W (fL_lin x) =
        fLin (baseChangeSubfieldInclusion hKL hLJ V x) := by
    rw [← bVL.sum_repr x, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, baseChangeSubfieldInclusion_smul, baseChangeSubfieldInclusion_smul, map_smul]
    congr 1
    simp only [fL_lin, Module.Basis.constr_basis, map_sum, baseChangeSubfieldInclusion_smul,
      hcoeffs]
    have hbasisW (i : Fin (Module.finrank K W.V)) :
        baseChangeSubfieldInclusion hKL hLJ W (bWL i) = bWJ i := by
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply,
        baseChangeSubfieldInclusion_tmul, map_one]
    have hbasisV : baseChangeSubfieldInclusion hKL hLJ V (bVL j) = (1 : J) ⊗ₜ[K] bV j := by
      rw [Module.Basis.baseChange_apply, baseChangeSubfieldInclusion_tmul, map_one]
    simp_rw [hbasisW]
    rw [hbasisV, bWJ.sum_repr]
  let fL : (repBaseChange L).obj V ⟶ (repBaseChange L).obj W :=
    Rep.ofHom (X := (repBaseChange L).obj V) (Y := (repBaseChange L).obj W)
      { toLinearMap := fL_lin
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : L ⊗[K] V.V) ↦
          baseChangeSubfieldInclusion_injective hKL hLJ W (by
            change baseChangeSubfieldInclusion hKL hLJ W
                (fL_lin ((Representation.baseChange L V.ρ g) x)) =
              baseChangeSubfieldInclusion hKL hLJ W
                ((Representation.baseChange L W.ρ g) (fL_lin x))
            rw [hcomm, baseChangeSubfieldInclusion_ρ, baseChangeSubfieldInclusion_ρ, hcomm]
            exact congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g))
              (baseChangeSubfieldInclusion hKL hLJ V x)) }
  exact ⟨fL, hcomm⟩

/-- Descend a pair of morphisms `f : J ⊗[K] V ⟶ J ⊗[K] W` and `g : J ⊗[K] W ⟶ J ⊗[K] V` to a
common finite subfield `L` with `K ≤ L ≤ J`, preserving identity compositions. -/
private lemma exists_hom_pair_descent {Φ G : Type u} [Field Φ] [Group G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (K J : Subfield Φ) (hKJ : K ≤ J) [Finite K]
    (V W : Rep.{u} K G) [Module.Finite K V] [Module.Finite K W]
    (f : let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
      (repBaseChange J).obj V ⟶ (repBaseChange J).obj W)
    (g : let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
      (repBaseChange J).obj W ⟶ (repBaseChange J).obj V) :
    ∃ (L : Subfield Φ) (hKL : K ≤ L), L ≤ J ∧ Finite L ∧
      let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
      ∃ (fL : (repBaseChange L).obj V ⟶ (repBaseChange L).obj W)
        (gL : (repBaseChange L).obj W ⟶ (repBaseChange L).obj V),
        ((let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
          f ≫ g = 𝟙 ((repBaseChange J).obj V)) → fL ≫ gL = 𝟙 ((repBaseChange L).obj V)) ∧
        ((let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
          g ≫ f = 𝟙 ((repBaseChange J).obj W)) → gL ≫ fL = 𝟙 ((repBaseChange L).obj W)) := by
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  let bV : Module.Basis (Fin (Module.finrank K V.V)) K V.V := Module.finBasis K V.V
  let bW : Module.Basis (Fin (Module.finrank K W.V)) K W.V := Module.finBasis K W.V
  let S₁ : Set Φ := Set.range fun t : Fin (Module.finrank K W.V) × Fin (Module.finrank K V.V) ↦
    (((bW.baseChange J).repr (f.hom ((1 : J) ⊗ₜ[K] bV t.2)) t.1 : J) : Φ)
  let S₂ : Set Φ := Set.range fun t : Fin (Module.finrank K V.V) × Fin (Module.finrank K W.V) ↦
    (((bV.baseChange J).repr (g.hom ((1 : J) ⊗ₜ[K] bW t.2)) t.1 : J) : Φ)
  have _ : Finite (Subfield.closure (S₁ ∪ S₂)) :=
    finite_subfield_closure_of_isAlgebraic p ((Set.finite_range _).union (Set.finite_range _))
  let L : Subfield Φ := K ⊔ Subfield.closure (S₁ ∪ S₂)
  have hKL : K ≤ L := le_sup_left
  have hCL : Subfield.closure (S₁ ∪ S₂) ≤ L := le_sup_right
  have hLJ : L ≤ J := sup_le hKJ <| Subfield.closure_le.mpr <| by
    rintro x (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ((bW.baseChange J).repr (f.hom ((1 : J) ⊗ₜ[K] bV t.2)) t.1).2
    · exact ((bV.baseChange J).repr (g.hom ((1 : J) ⊗ₜ[K] bW t.2)) t.1).2
  have hL_fin : Finite L := finite_sup_of_finite p K (Subfield.closure (S₁ ∪ S₂))
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  obtain ⟨fL, hfL⟩ := exists_hom_descent_of_mem hKL hLJ bV bW f fun i j ↦
    hCL (Subfield.subset_closure (Or.inl ⟨(i, j), rfl⟩))
  obtain ⟨gL, hgL⟩ := exists_hom_descent_of_mem hKL hLJ bW bV g fun i j ↦
    hCL (Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
  refine ⟨L, hKL, hLJ, hL_fin, fL, gL, ?_, ?_⟩
  · intro hfg
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (x : L ⊗[K] V.V) ↦
      baseChangeSubfieldInclusion_injective hKL hLJ V ?_))
    exact (hgL (fL.hom x)).trans ((congrArg g.hom (hfL x)).trans
      (congrArg (fun φ : (repBaseChange J).obj V ⟶ (repBaseChange J).obj V ↦
        φ.hom (baseChangeSubfieldInclusion hKL hLJ V x)) hfg))
  · intro hgf
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (y : L ⊗[K] W.V) ↦
      baseChangeSubfieldInclusion_injective hKL hLJ W ?_))
    exact (hfL (gL.hom y)).trans ((congrArg f.hom (hgL y)).trans
      (congrArg (fun φ : (repBaseChange J).obj W ⟶ (repBaseChange J).obj W ↦
        φ.hom (baseChangeSubfieldInclusion hKL hLJ W y)) hgf))

/-- **Finite-subfield descent of retracts**: if `K ≤ J ≤ Φ` with `K` finite, `V, W : Rep K G` are
finite-dimensional, and `J ⊗[K] V` is a retract of `J ⊗[K] W`, then there exists a finite subfield
`L` with `K ≤ L ≤ J` such that `L ⊗[K] V` is already a retract of `L ⊗[K] W`. -/
theorem exists_finite_subfield_retract_descent {Φ G : Type u} [Field Φ] [Group G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (K J : Subfield Φ) (hKJ : K ≤ J) [Finite K]
    (V W : Rep.{u} K G) [Module.Finite K V] [Module.Finite K W]
    (hr : let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
      Nonempty (Retract ((repBaseChange J).obj V) ((repBaseChange J).obj W))) :
    ∃ (L : Subfield Φ) (hKL : K ≤ L), L ≤ J ∧ Finite L ∧
      let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
      Nonempty (Retract ((repBaseChange L).obj V) ((repBaseChange L).obj W)) := by
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  obtain ⟨r⟩ := hr
  obtain ⟨L, hKL, hLJ, hL_fin, iL, rL, hret, _⟩ :=
    exists_hom_pair_descent p K J hKJ V W r.i r.r
  exact ⟨L, hKL, hLJ, hL_fin, ⟨⟨iL, rL, hret r.retract⟩⟩⟩

/-- **Finite-subfield descent of isomorphisms**: if `K₁, K₂ ≤ J ≤ Φ` are finite subfields and
`V₁ : Rep K₁ G`, `V₂ : Rep K₂ G` are finite-dimensional representations that become isomorphic over
`J`, then there exists a finite subfield `M` with `K₁ ≤ M`, `K₂ ≤ M`, `M ≤ J` over which `V₁` and
`V₂` are already isomorphic. -/
theorem exists_finite_subfield_iso_descent {Φ G : Type u} [Field Φ] [Group G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (K₁ K₂ J : Subfield Φ) [Finite K₁] [Finite K₂] (h₁ : K₁ ≤ J) (h₂ : K₂ ≤ J)
    (V₁ : Rep.{u} K₁ G) [Module.Finite K₁ V₁] (V₂ : Rep.{u} K₂ G) [Module.Finite K₂ V₂]
    (he : let _ : Algebra K₁ J := (Subfield.inclusion h₁).toAlgebra
      let _ : Algebra K₂ J := (Subfield.inclusion h₂).toAlgebra
      Nonempty ((repBaseChange J).obj V₁ ≅ (repBaseChange J).obj V₂)) :
    ∃ (M : Subfield Φ) (h₁M : K₁ ≤ M) (h₂M : K₂ ≤ M), M ≤ J ∧ Finite M ∧
      let _ : Algebra K₁ M := (Subfield.inclusion h₁M).toAlgebra
      let _ : Algebra K₂ M := (Subfield.inclusion h₂M).toAlgebra
      Nonempty ((repBaseChange M).obj V₁ ≅ (repBaseChange M).obj V₂) := by
  let _ : Algebra K₁ J := (Subfield.inclusion h₁).toAlgebra
  let _ : Algebra K₂ J := (Subfield.inclusion h₂).toAlgebra
  obtain ⟨e⟩ := he
  let K : Subfield Φ := K₁ ⊔ K₂
  have h₁K : K₁ ≤ K := le_sup_left
  have h₂K : K₂ ≤ K := le_sup_right
  have hKJ : K ≤ J := sup_le h₁ h₂
  have _ : Finite K := finite_sup_of_finite p K₁ K₂
  let _ : Algebra K₁ K := (Subfield.inclusion h₁K).toAlgebra
  let _ : Algebra K₂ K := (Subfield.inclusion h₂K).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  have _ : IsScalarTower K₁ K J := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₂ K J := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let W₁ : Rep.{u} K G := (repBaseChange K).obj V₁
  let W₂ : Rep.{u} K G := (repBaseChange K).obj V₂
  let eW : (repBaseChange J).obj W₁ ≅ (repBaseChange J).obj W₂ :=
    repBaseChangeCompIso V₁ ≪≫ e ≪≫ (repBaseChangeCompIso V₂).symm
  obtain ⟨M, hKM, hMJ, hM_fin, fM, gM, hfg, hgf⟩ :=
    exists_hom_pair_descent p K J hKJ W₁ W₂ eW.hom eW.inv
  let _ : Algebra K M := (Subfield.inclusion hKM).toAlgebra
  have h₁M : K₁ ≤ M := h₁K.trans hKM
  have h₂M : K₂ ≤ M := h₂K.trans hKM
  let _ : Algebra K₁ M := (Subfield.inclusion h₁M).toAlgebra
  let _ : Algebra K₂ M := (Subfield.inclusion h₂M).toAlgebra
  have _ : IsScalarTower K₁ K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K₂ K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eM : (repBaseChange M).obj V₁ ≅ (repBaseChange M).obj V₂ :=
    (repBaseChangeCompIso V₁).symm ≪≫ ⟨fM, gM, hfg eW.hom_inv_id, hgf eW.inv_hom_id⟩ ≪≫
      repBaseChangeCompIso V₂
  exact ⟨M, h₁M, h₂M, hMJ, hM_fin, ⟨eM⟩⟩

end MorphismRetractIsoDescent

end

end Papers.arxiv_2501_17197
