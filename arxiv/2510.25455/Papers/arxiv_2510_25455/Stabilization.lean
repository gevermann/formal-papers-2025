module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Petukhov, "Countable separation
   property for associative algebras", arXiv:2510.25455, https://arxiv.org/abs/2510.25455.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Papers.arxiv_2510_25455.Defs

import PaperLib.Algebra.FreeAlgebra.Primitive
import PaperLib.RingTheory.SimpleModule.CountableEnd
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Stabilization Lemma, Main E-CSP Theorem, and Bell's Countable Subalgebra

Formalizes `L:stab`, Theorem 1 (`T:stab`), the Quillen–Dixmier–Schur and countably generated
`ℂ`-algebra corollaries (`TStabArx.tex:56–57`), and Jason Bell's countable subfield and
subalgebra construction from A. Petukhov's *Countable separation property for associative algebras*,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2510_25455

open scoped TensorProduct

universe u v w w' t

private lemma exists_ne_zero_mem_of_ne_bot' {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra! h
  exact hI (by ext x; simpa only [TwoSidedIdeal.mem_bot] using ⟨h x, fun hx ↦ hx ▸ I.zero_mem⟩)

private lemma tmul_central {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {Ktilde : Type w} [Field Ktilde] [Algebra K Ktilde] (c : Ktilde) (Y : A ⊗[K] Ktilde) :
    Y * ((1 : A) ⊗ₜ[K] c) = ((1 : A) ⊗ₜ[K] c) * Y := by
  induction Y with
  | tmul _ b => simp [mul_comm b c] | add _ _ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂]

private lemma tmul_one_ne_zero {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde] {v : A} (hv : v ≠ 0) :
    v ⊗ₜ[K] (1 : Ktilde) ≠ 0 := by
  obtain ⟨f, hfv, -⟩ :=
    Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K A)) (v := v) (by simp [hv])
  exact fun h0 ↦ hfv ((map_eq_zero_iff (algebraMap K Ktilde)
    (algebraMap K Ktilde).injective).mp <| by
    simpa [Algebra.smul_def] using congrArg
      (fun z : A ⊗[K] Ktilde ↦ TensorProduct.lid K Ktilde (f.rTensor Ktilde z)) h0)

private lemma module_transport_props {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module S M] [IsSimpleModule S M] (hAnn : Module.annihilator S M = ⊥) (e : R ≃+* S) :
    let _ : Module R M := Module.compHom M e.toRingHom
    IsSimpleModule R M ∧ Module.annihilator R M = ⊥ := by
  let _ : Module R M := Module.compHom M e.toRingHom
  let lId : M →ₛₗ[e.toRingHom] M := { AddMonoidHom.id M with map_smul' := fun _ _ ↦ rfl }
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  refine ⟨(lId.isSimpleModule_iff_of_bijective Function.bijective_id).mpr ‹_›, eq_bot_iff.mpr ?_⟩
  intro x hx; rw [Ideal.mem_bot]; apply e.injective
  simpa [hAnn] using show e x ∈ Module.annihilator S M from
    Module.mem_annihilator.mpr fun m ↦ (Module.mem_annihilator.mp hx) m

private lemma rid_transport {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {M : Type w'} [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M) :
    let e : A ⊗[K] K ≃ₐ[K] A := Algebra.TensorProduct.rid K K A
    let _ : Module (A ⊗[K] K) M := Module.compHom M e.toRingHom
    IsSimpleModule (A ⊗[K] K) M ∧ Module.annihilator (A ⊗[K] K) M = ⊥ ∧
      @HasScalarEnd K (A ⊗[K] K) M _ _ Algebra.TensorProduct.rightAlgebra _ _ := by
  let e : A ⊗[K] K ≃ₐ[K] A := Algebra.TensorProduct.rid K K A
  let _ : Module (A ⊗[K] K) M := Module.compHom M e.toRingHom
  obtain ⟨hS, hA⟩ := module_transport_props hAnn e.toRingEquiv
  refine ⟨hS, hA, (@hasScalarEnd_iff K (A ⊗[K] K) M _ _
    Algebra.TensorProduct.rightAlgebra _ _).mpr fun f ↦ ?_⟩
  have ha (a : A) (x : M) : (a ⊗ₜ[K] (1 : K)) • x = a • x := by change e _ • x = _; simp [e]
  obtain ⟨c, hc⟩ := (hasScalarEnd_iff.mp hScalar)
    { toFun := f, map_add' := f.map_add, map_smul' := fun a m ↦ by
        change f (a • m) = a • f m; rw [← ha a m, ← ha a (f m), f.map_smul] }
  exact ⟨c, fun m ↦ by
    change f m = e ((1 : A) ⊗ₜ[K] c) • m
    simpa [e, Algebra.algebraMap_eq_smul_one] using hc m⟩

/-! ### 1. Exhaustion of Countable-Dimensional Algebras -/

/-- Any `K`-algebra `A` of at most countable `K`-dimension admits a monotone exhaustion by
finite-dimensional `K`-subspaces containing `1`. -/
theorem exists_finiteDimensional_exhaustion (K : Type v) (A : Type u) [Field K] [Ring A]
    [Algebra K A] (hRank : Module.rank K A ≤ Cardinal.aleph0) :
    ∃ L : ℕ → Submodule K A, Monotone L ∧ (∀ n, FiniteDimensional K (L n)) ∧
      (∀ n, (1 : A) ∈ L n) ∧ (∀ a : A, ∃ n, a ∈ L n) := by
  classical
  let ι := Module.Free.ChooseBasisIndex K A; let b := Module.Free.chooseBasis K A
  have : Countable ι :=
    Cardinal.mk_le_aleph0_iff.mp ((Module.Free.rank_eq_card_chooseBasisIndex K A).symm ▸ hRank)
  let S : Set A := insert (1 : A) (Set.range b)
  have : Countable S := ((Set.countable_range b).insert 1).to_subtype
  obtain ⟨e, he⟩ := @exists_surjective_nat S ⟨⟨1, Set.mem_insert 1 _⟩⟩ _
  let L : ℕ → Submodule K A :=
    fun n ↦ Submodule.span K (insert (1 : A) ((fun k ↦ (e k : A)) '' ↑(Finset.range n)))
  refine ⟨L, fun _ _ hmn ↦ Submodule.span_mono (Set.insert_subset_insert
      (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hmn)))),
    fun n ↦ FiniteDimensional.span_of_finite K
      (((Finset.finite_toSet (Finset.range n)).image (fun k ↦ (e k : A))).insert 1),
    fun _ ↦ Submodule.subset_span (Set.mem_insert 1 _), fun a ↦ ?_⟩
  have hmem (i : ι) : ∃ k : ℕ, (e k : A) = b i :=
    let ⟨k, hk⟩ := he ⟨b i, Set.mem_insert_of_mem _ ⟨i, rfl⟩⟩; ⟨k, congrArg Subtype.val hk⟩
  choose k hk using hmem
  refine ⟨(b.repr a).support.sup k + 1,
    b.linearCombination_repr a ▸ Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _
        ⟨k i, by simp [Nat.lt_succ_of_le (Finset.le_sup hi)], hk i⟩))⟩

/-- Variant of `exists_finiteDimensional_exhaustion` recording `L n ≠ ⊥` when `[Nontrivial A]`. -/
theorem exists_finiteDimensional_exhaustion_ne_bot (K : Type v) (A : Type u) [Field K] [Ring A]
    [Algebra K A] [Nontrivial A] (hRank : Module.rank K A ≤ Cardinal.aleph0) :
    ∃ L : ℕ → Submodule K A, Monotone L ∧ (∀ n, FiniteDimensional K (L n)) ∧
      (∀ n, L n ≠ ⊥) ∧ (∀ a : A, ∃ n, a ∈ L n) :=
  let ⟨L, hMono, hFin, hOne, hCov⟩ := exists_finiteDimensional_exhaustion K A hRank
  ⟨L, hMono, hFin, fun n hBot ↦ one_ne_zero
    (by have h1 := hOne n; rwa [hBot, Submodule.mem_bot] at h1), hCov⟩

/-- Every element of `A ⊗[K] Ktilde` eventually lies in `(L n).subtype.rTensor Ktilde`. -/
theorem exists_mem_range_rTensor_of_exhaustion {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {L : ℕ → Submodule K A} (hMono : Monotone L) (hCov : ∀ a : A, ∃ n, a ∈ L n)
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde] (z : A ⊗[K] Ktilde) :
    ∃ N : ℕ, ∀ n ≥ N, z ∈ LinearMap.range ((L n).subtype.rTensor Ktilde) := by
  obtain ⟨m, b, c, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  choose idx hidx using fun j : Fin m ↦ hCov (b j)
  refine ⟨Finset.univ.sup idx, fun n hn ↦ ⟨∑ j : Fin m,
    ⟨b j, hMono (le_trans (Finset.le_sup (Finset.mem_univ j)) hn) (hidx j)⟩ ⊗ₜ[K] c j,
    by simp only [map_sum, LinearMap.rTensor_tmul, Submodule.coe_subtype]⟩⟩

/-! ### 2. Ideal Variety, Commutator Vanishing Contradiction, and Key Separation Lemma -/

/-- `InVar K A V Ktilde I` means `I` meets the image of `V ⊗[K] Ktilde` nontrivially. -/
def InVar (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (V : Submodule K A) (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (I : TwoSidedIdeal (A ⊗[K] Ktilde)) : Prop :=
  ∃ z ∈ I, z ≠ 0 ∧ z ∈ LinearMap.range (V.subtype.rTensor Ktilde)

section StabilizationLemma
variable {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]

/-- Definitional expansion of `InVar`. -/
theorem inVar_def {V : Submodule K A} {Ktilde : Type w} [Field Ktilde] [Algebra K Ktilde]
    {I : TwoSidedIdeal (A ⊗[K] Ktilde)} :
    InVar K A V Ktilde I ↔ ∃ z ∈ I, z ≠ 0 ∧ z ∈ LinearMap.range (V.subtype.rTensor Ktilde) :=
  Iff.rfl

/-- Simp characterization of `InVar`. -/
@[simp]
theorem inVar_iff {V : Submodule K A} {Ktilde : Type w} [Field Ktilde] [Algebra K Ktilde]
    {I : TwoSidedIdeal (A ⊗[K] Ktilde)} :
    InVar K A V Ktilde I ↔ ∃ z ∈ I, z ≠ 0 ∧ z ∈ LinearMap.range (V.subtype.rTensor Ktilde) :=
  Iff.rfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Commutator vanishing contradiction: a subspace `V ≤ A` with `2 ≤ finrank K V` and
nonzero `v ∈ V` cannot satisfy `w * x * v = v * x * w` for all `x ∈ A` and `w ∈ V`. -/
theorem commutator_vanishing_contradiction (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M)
    {V : Submodule K A} (hVdim : 2 ≤ Module.finrank K V)
    {v : A} (hv : v ∈ V) (hv0 : v ≠ 0)
    (hcomm : ∀ (x : A), ∀ w ∈ V, w * x * v - v * x * w = 0) : False := by
  classical
  obtain ⟨w₀, hw₀V, hw₀not⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle ↦ absurd
    (le_trans hVdim ((Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hv0)))
    (by decide)
  let v' : A ⊗[K] Ktilde := v ⊗ₜ[K] (1 : Ktilde)
  obtain ⟨m, hvm⟩ : ∃ m : M, v' • m ≠ 0 := by
    by_contra! h; exact tmul_one_ne_zero Ktilde hv0
      (by rw [← Ideal.mem_bot, ← hAnn]; exact Module.mem_annihilator.mpr h)
  let w : A := if (w₀ ⊗ₜ[K] (1 : Ktilde)) • m = 0 then w₀ + v else w₀
  have hwV : w ∈ V := by dsimp only [w]; split_ifs <;> [exact V.add_mem hw₀V hv; exact hw₀V]
  have hwnot : w ∉ K ∙ v := fun h ↦ hw₀not <| by
    dsimp only [w] at h; split_ifs at h
    exacts [by simpa using (K ∙ v).sub_mem h (Submodule.subset_span rfl), h]
  let w' : A ⊗[K] Ktilde := w ⊗ₜ[K] (1 : Ktilde)
  have hwm : w' • m ≠ 0 := by
    dsimp only [w', w]; split_ifs with h0
    exacts [by rwa [TensorProduct.add_tmul, add_smul, h0, zero_add], h0]
  have hcomm_ext (X : A ⊗[K] Ktilde) : w' * X * v' = v' * X * w' := by
    induction X with
    | tmul x _ => simp [w', v', sub_eq_zero.mp (hcomm x w hwV)]
    | add _ _ hX hY => simp [mul_add, add_mul, hX, hY]
  let R := A ⊗[K] Ktilde; let D := Module.End R M
  have hw_span : w' • m ∈ Submodule.span D {v' • m} := by
    by_contra hns
    have hvnw : v' • m ∉ Submodule.span D {w' • m} := fun hm ↦
      let ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hm
      have hd0 : d ≠ 0 := fun h0 ↦ hvm (by rw [← hd, h0, zero_smul])
      hns (Submodule.mem_span_singleton.mpr
        ⟨d⁻¹, by rw [← hd, smul_smul, inv_mul_cancel₀ hd0, one_smul]⟩)
    obtain ⟨g, hgp, hgv⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[D] M) hvnw m
    have hgw : g (w' • m) = 0 := by
      simpa using congrArg (fun f : _ →ₗ[D] M ↦ f ⟨w' • m, Submodule.subset_span rfl⟩) hgp
    obtain ⟨X, hX⟩ := jacobson_density (R := R) (M := M) g {v' • m, w' • m}
    have h1 : w' • m = (w' * X * v') • m := by
      simp only [mul_smul, mul_assoc]; rw [← hX (v' • m) (by simp), hgv]
    exact hwm (by
      rw [h1, hcomm_ext X]; simp only [mul_smul, mul_assoc]
      rw [← hX (w' • m) (by simp), hgw, smul_zero])
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hw_span
  obtain ⟨c, hc⟩ := (hasScalarEnd_iff.mp hScalar) f
  have hf_eq : w' • m = ((1 : A) ⊗ₜ[K] c) • (v' • m) := hf.symm.trans (hc (v' • m))
  have hall (m' : M) : (w' - ((1 : A) ⊗ₜ[K] c) * v') • m' = 0 := by
    obtain ⟨X, hXm⟩ := IsSimpleModule.toSpanSingleton_surjective R hvm m'
    rw [sub_smul, mul_smul, sub_eq_zero]
    calc w' • m' = (w' * X * v') • m := by rw [← hXm]; simp only [mul_smul, mul_assoc]; rfl
      _ = (v' * X * ((1 : A) ⊗ₜ[K] c)) • (v' • m) := by
        rw [hcomm_ext X, mul_smul, hf_eq, ← mul_smul]
      _ = ((1 : A) ⊗ₜ[K] c) • (v' • m') := by
        rw [mul_assoc v', tmul_central c X, ← mul_assoc v', tmul_central c v', ← hXm]
        simp only [mul_smul, mul_assoc]; rfl
  have heq : w ⊗ₜ[K] (1 : Ktilde) = v ⊗ₜ[K] c := by
    have hm : w' = ((1 : A) ⊗ₜ[K] c) * v' :=
      sub_eq_zero.mp <| Ideal.mem_bot.mp <| hAnn ▸ Module.mem_annihilator.mpr hall
    simpa [w', v', Algebra.TensorProduct.tmul_mul_tmul] using hm
  obtain ⟨φ₀, hφw, hφker⟩ := Submodule.exists_le_ker_of_notMem hwnot
  exact hφw <| by
    simpa [LinearMap.mem_ker.mp (hφker (Submodule.subset_span rfl)),
      Algebra.smul_def, map_eq_zero_iff _ (algebraMap K Ktilde).injective] using
      congrArg (fun z ↦ TensorProduct.lid K Ktilde (φ₀.rTensor Ktilde z)) heq

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Key separation lemma (`L:stab`) in the `T:stab`(b) setting, uniform across every field
extension `K' : Type t` of `K`. -/
theorem stabilization_lemma (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M)
    (V : Submodule K A) [FiniteDimensional K V] (hVne : V ≠ ⊥) :
    ∃ l : List A, l.length ≤ Module.finrank K V ∧ (∀ a ∈ l, a ≠ 0) ∧
      ∀ (K' : Type t) [Field K'] [Algebra K K'] (I : TwoSidedIdeal (A ⊗[K] K')),
        InVar K A V K' I → ∃ a ∈ l, a ⊗ₜ[K] (1 : K') ∈ I := by
  generalize hVdim : Module.finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    have hPos : 0 < Module.finrank K V := Submodule.one_le_finrank_iff.mpr hVne
    obtain ⟨v, hv, hv0⟩ := V.ne_bot_iff.mp hVne
    rcases Nat.lt_or_eq_of_le (hVdim ▸ hPos) with hge2 | hd1
    · by_cases hcomm : ∀ (x : A), ∀ w ∈ V, w * x * v - v * x * w = 0
      · exact (commutator_vanishing_contradiction Ktilde M hAnn hScalar
          (hVdim ▸ hge2) hv hv0 hcomm).elim
      · push Not at hcomm; obtain ⟨x, w₀, hw₀V, hφne⟩ := hcomm
        let φ : V →ₗ[K] A :=
          { toFun := fun u ↦ u.1 * x * v - v * x * u.1
            map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, add_mul, mul_add]; abel
            map_smul' := fun _ _ ↦ by simp [smul_sub] }
        let V₁ := (LinearMap.ker φ).map V.subtype; let V₂ := LinearMap.range φ
        have hV₁_ne : V₁ ≠ ⊥ := V₁.ne_bot_iff.mpr ⟨v, ⟨⟨v, hv⟩, by simp [φ], rfl⟩, hv0⟩
        have hV₂_ne : V₂ ≠ ⊥ := V₂.ne_bot_iff.mpr ⟨φ ⟨w₀, hw₀V⟩, ⟨⟨w₀, hw₀V⟩, rfl⟩, hφne⟩
        let e₁ := Submodule.equivMapOfInjective V.subtype V.subtype_injective (LinearMap.ker φ)
        have : FiniteDimensional K V₁ := Module.Finite.equiv e₁
        have : FiniteDimensional K V₂ := Module.Finite.range φ
        have hdim : Module.finrank K V₂ + Module.finrank K V₁ = d :=
          (e₁.finrank_eq ▸ LinearMap.finrank_range_add_finrank_ker φ).trans hVdim
        have ⟨hP₁, hP₂⟩ : 0 < Module.finrank K V₁ ∧ 0 < Module.finrank K V₂ :=
          ⟨Submodule.one_le_finrank_iff.mpr hV₁_ne, Submodule.one_le_finrank_iff.mpr hV₂_ne⟩
        obtain ⟨l₁, _, hl₁nz, hl₁sep⟩ := ih _ (by omega) V₁ hV₁_ne rfl
        obtain ⟨l₂, _, hl₂nz, hl₂sep⟩ := ih _ (by omega) V₂ hV₂_ne rfl
        refine ⟨l₁ ++ l₂, by simp only [List.length_append]; omega,
          fun a ha ↦ (List.mem_append.mp ha).elim (hl₁nz a) (hl₂nz a),
          fun K' _ _ I ⟨z, hzI, hz0, u, hu⟩ ↦ ?_⟩
        let zφ : A ⊗[K] K' := (φ.rTensor K') u
        have hlin (u' : V ⊗[K] K') : (φ.rTensor K') u' = (V.subtype.rTensor K' u') *
            (x ⊗ₜ[K] (1 : K')) * (v ⊗ₜ[K] (1 : K')) -
              (v ⊗ₜ[K] (1 : K')) * (x ⊗ₜ[K] (1 : K')) * (V.subtype.rTensor K' u') := by
          induction u' with
          | tmul _ _ => simp [← TensorProduct.sub_tmul]; rfl
          | add _ _ h₁ h₂ => simp only [map_add, add_mul, mul_add, h₁, h₂]; abel
        have hzφI : zφ ∈ I := (by simpa [zφ, hu] using hlin u : zφ = _).symm ▸
          I.sub_mem (I.mul_mem_right _ _ (I.mul_mem_right _ _ hzI)) (I.mul_mem_left _ _ hzI)
        by_cases hzφ0 : zφ = 0
        · have : Module.Flat K K' := Module.Flat.of_free
          obtain ⟨u₁, hu₁⟩ := (Module.Flat.rTensor_exact K' (f := (LinearMap.ker φ).subtype)
            (g := φ) (fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩) u).mp
            (by simpa [zφ] using hzφ0)
          have hc : V₁.subtype ∘ₗ e₁.toLinearMap = V.subtype ∘ₗ (LinearMap.ker φ).subtype := rfl
          obtain ⟨a, ha₁, haI⟩ := hl₁sep K' I ⟨z, hzI, hz0, (e₁.toLinearMap.rTensor K') u₁,
            by rw [← LinearMap.rTensor_comp_apply, hc, LinearMap.rTensor_comp_apply, hu₁, hu]⟩
          exact ⟨a, List.mem_append_left l₂ ha₁, haI⟩
        · obtain ⟨a, ha₂, haI⟩ := hl₂sep K' I
            ⟨zφ, hzφI, hzφ0, by rw [← LinearMap.rTensor_range]; exact ⟨u, rfl⟩⟩
          exact ⟨a, List.mem_append_right l₁ ha₂, haI⟩
    · refine ⟨[v], by simp [← hd1], by simp [hv0], fun K' _ _ I ⟨z, hzI, hz0, u, hu⟩ ↦ ?_⟩
      have hu_eq : ∃ k' : K', u = ⟨v, hv⟩ ⊗ₜ[K] k' := by
        have hvsub : (⟨v, hv⟩ : V) ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
        clear hu; induction u with
        | tmul y k' =>
          obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hVdim.trans hd1.symm) hvsub y
          exact ⟨c • k', by rw [← hc, TensorProduct.smul_tmul]⟩
        | add _ _ h₁ h₂ =>
          obtain ⟨k₁, rfl⟩ := h₁; obtain ⟨k₂, rfl⟩ := h₂
          exact ⟨k₁ + k₂, (TensorProduct.tmul_add _ _ _).symm⟩
      obtain ⟨k', rfl⟩ := hu_eq; have hz_eq : z = v ⊗ₜ[K] k' := by simpa using hu.symm
      have hk'0 : k' ≠ 0 := fun hk0 ↦ hz0 (by rw [hz_eq, hk0, TensorProduct.tmul_zero])
      exact ⟨v, by simp, by
        simpa [hz_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hk'0] using
          I.mul_mem_right z ((1 : A) ⊗ₜ[K] k'⁻¹) hzI⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Indexed `Fin (Module.finrank K V) → A` form of the key separation lemma (`L:stab`). -/
theorem stabilization_lemma_fin (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M)
    (V : Submodule K A) [FiniteDimensional K V] (hVne : V ≠ ⊥) :
    ∃ a : Fin (Module.finrank K V) → A, (∀ i, a i ≠ 0) ∧
      ∀ (K' : Type t) [Field K'] [Algebra K K'] (I : TwoSidedIdeal (A ⊗[K] K')),
        InVar K A V K' I → ∃ i, (a i) ⊗ₜ[K] (1 : K') ∈ I :=
  let ⟨v, _, hv0⟩ := V.ne_bot_iff.mp hVne
  let ⟨l, hlen, hnz, hsep⟩ := stabilization_lemma Ktilde M hAnn hScalar V hVne
  let a : Fin (Module.finrank K V) → A := fun i ↦ if h : i.1 < l.length then l[i.1]'h else v
  ⟨a, fun i ↦ (by dsimp [a]; split_ifs with hi; exacts [hnz _ (List.getElem_mem hi), hv0]),
    fun K' _ _ I hIn ↦
      let ⟨_, hxl, hxI⟩ := hsep K' I hIn; let ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxl
      ⟨⟨j, lt_of_lt_of_le hj hlen⟩, by simpa [a, hj, hxj] using hxI⟩⟩

/-- Specialization of `stabilization_lemma` to an `A`-module `M` (`T:stab`(a) setup). -/
theorem stabilization_lemma_self (M : Type w') [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M)
    (V : Submodule K A) [FiniteDimensional K V] (hVne : V ≠ ⊥) :
    ∃ l : List A, l.length ≤ Module.finrank K V ∧ (∀ a ∈ l, a ≠ 0) ∧
      ∀ (K' : Type t) [Field K'] [Algebra K K'] (I : TwoSidedIdeal (A ⊗[K] K')),
        InVar K A V K' I → ∃ a ∈ l, a ⊗ₜ[K] (1 : K') ∈ I :=
  let _ : Module (A ⊗[K] K) M := Module.compHom M (Algebra.TensorProduct.rid K K A).toRingHom
  let ⟨_, hA, hSc⟩ := rid_transport hAnn hScalar
  stabilization_lemma K M hA hSc V hVne

end StabilizationLemma

/-! ### 3. Theorem 1 (`T:stab`) and the Scalar Endomorphism Remark -/

section Theorem1
variable {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Theorem 1(b)** (`T:stab`(b), intended form with `Hom_{A ⊗ Ktilde}(M, M) = Ktilde`):
countable-dimensional `A` with faithful simple `(A ⊗[K] Ktilde)`-module `M` satisfies E-CSP. -/
theorem theorem_1_b (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M) : HasECSP K A := by
  have : Nontrivial A := ⟨⟨1, 0, fun h10 ↦
    let ⟨m, hm⟩ := @exists_ne M (IsSimpleModule.nontrivial (A ⊗[K] Ktilde) M) 0
    hm (by rw [← one_smul (A ⊗[K] Ktilde) m, show (1 : A ⊗[K] Ktilde) = 0 from by
      change (1 : A) ⊗ₜ[K] (1 : Ktilde) = 0; simp [h10], zero_smul])⟩⟩
  obtain ⟨L, hMono, _, hNeBot, hCov⟩ := exists_finiteDimensional_exhaustion_ne_bot K A hRank
  choose f hf0 hfsep using fun n ↦
    stabilization_lemma_fin.{u, v, w, w', v} Ktilde M hAnn hScalar (L n) (hNeBot n)
  have hPos (n : ℕ) : 0 < Module.finrank K (L n) := Submodule.one_le_finrank_iff.mpr (hNeBot n)
  let a : ℕ → A := fun k ↦
    let p := Nat.unpair k; f p.1 ⟨p.2 % Module.finrank K (L p.1), Nat.mod_lt p.2 (hPos p.1)⟩
  refine hasECSP_def.mpr ⟨a, isESeparating_def.mpr ⟨fun k ↦ hf0 _ _, fun K' _ _ I hI ↦ ?_⟩⟩
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot' hI
  obtain ⟨N, hN⟩ := exists_mem_range_rTensor_of_exhaustion hMono hCov K' z
  obtain ⟨i, hi⟩ := hfsep N K' I ⟨z, hzI, hz0, hN N le_rfl⟩
  have hrec (p : ℕ × ℕ) (hp : p = (N, i.1)) : f p.1 ⟨p.2 % Module.finrank K (L p.1),
      Nat.mod_lt p.2 (hPos p.1)⟩ = f N i := by subst hp; simp [Nat.mod_eq_of_lt i.2]
  exact ⟨Nat.pair N i.1, by
    rwa [show a (Nat.pair N i.1) = f N i from hrec _ (Nat.unpair_pair N i.1)]⟩

/-- **Theorem 1(a)** (`T:stab`(a)): countable-dimensional `A` with faithful simple `A`-module `M`
satisfying `Hom_A(M, M) = K` satisfies E-CSP over `K`. -/
theorem theorem_1_a (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M) : HasECSP K A :=
  let _ : Module (A ⊗[K] K) M := Module.compHom M (Algebra.TensorProduct.rid K K A).toRingHom
  let ⟨_, hA, hSc⟩ := rid_transport hAnn hScalar
  theorem_1_b hRank K M hA hSc

/-- Universe-polymorphic sequence extraction from `theorem_1_a`. -/
theorem theorem_1_a_seq (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M) :
    ∃ a : ℕ → A, IsESeparating K A a ∧
      ∀ (K' : Type t) [Field K'] [Algebra K K'] (I : TwoSidedIdeal (A ⊗[K] K')),
        I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : K') ∈ I :=
  let ⟨a, ha⟩ := hasECSP_def.mp (theorem_1_a hRank M hAnn hScalar)
  ⟨a, ha, fun K' _ _ I hI ↦ ha.forall_universe K' I hI⟩

/-- Literal `T:stab`(b) with `HasScalarEnd K (A ⊗[K] Ktilde) M`, deduced from `theorem_1_b`. -/
theorem theorem_1_b_literal (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd K (A ⊗[K] Ktilde) M) : HasECSP K A := by
  refine theorem_1_b hRank Ktilde M hAnn ((@hasScalarEnd_iff Ktilde (A ⊗[K] Ktilde) M _ _
    Algebra.TensorProduct.rightAlgebra _ _).mpr fun f ↦ ?_)
  obtain ⟨k, hk⟩ := (hasScalarEnd_iff.mp hScalar) f
  exact ⟨algebraMap K Ktilde k, fun m ↦ by
    rw [hk m, Algebra.TensorProduct.algebraMap_apply']; rfl⟩

/-- If `K →+* Ktilde` is not surjective, no nontrivial `(A ⊗[K] Ktilde)`-module `M` satisfies
`HasScalarEnd K (A ⊗[K] Ktilde) M`. -/
theorem not_hasScalarEnd_of_proper_extension (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (hNotSurj : ¬ Function.Surjective (algebraMap K Ktilde))
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [Nontrivial M] :
    ¬ HasScalarEnd K (A ⊗[K] Ktilde) M := by
  intro hScalar
  obtain ⟨c, hc⟩ : ∃ c : Ktilde, ∀ k : K, algebraMap K Ktilde k ≠ c := by
    by_contra! h; exact hNotSurj h
  let f : Module.End (A ⊗[K] Ktilde) M :=
    { toFun := fun m ↦ ((1 : A) ⊗ₜ[K] c) • m, map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun X m ↦ by simp only [RingHom.id_apply, ← mul_smul, tmul_central c X] }
  obtain ⟨k, hk⟩ := (hasScalarEnd_iff.mp hScalar) f; obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hsub : ((1 : A) ⊗ₜ[K] (c - algebraMap K Ktilde k)) • m = 0 := by
    have hk' := hk m
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Algebra.TensorProduct.algebraMap_apply'] at hk'
    rw [TensorProduct.tmul_sub, sub_smul, hk', sub_self]
  have h1 : (((1 : A) ⊗ₜ[K] (c - algebraMap K Ktilde k)⁻¹) *
      ((1 : A) ⊗ₜ[K] (c - algebraMap K Ktilde k))) • m = m := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (hc k)))]; exact one_smul _ _
  exact hm (by rw [← h1, mul_smul, hsub, smul_zero])

end Theorem1

/-! ### 4. Non-Vacuity Witness for Theorem 1 -/

/-- Non-vacuity witness for `theorem_1_a` on `Module.End ℚ (Fin 2 → ℚ)` acting on `Fin 2 → ℚ`. -/
theorem non_vacuity_theorem_1 :
    (∃ x y : Module.End ℚ (Fin 2 → ℚ), x * y ≠ y * x) ∧
      Module.rank ℚ (Module.End ℚ (Fin 2 → ℚ)) ≤ Cardinal.aleph0 ∧
      IsSimpleModule (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ∧
      Module.annihilator (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) = ⊥ ∧
      HasScalarEnd ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ∧
      HasECSP ℚ (Module.End ℚ (Fin 2 → ℚ)) := by
  let e₀ : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
  let mk (k : Fin 2) (w : Fin 2 → ℚ) : Module.End ℚ (Fin 2 → ℚ) :=
    ⟨⟨fun v ↦ v k • w, fun _ _ ↦ by simp [add_smul]⟩, fun _ _ ↦ by simp [smul_smul]⟩
  have mk_apply (k : Fin 2) (w v : Fin 2 → ℚ) : mk k w v = v k • w := rfl
  have hNoncomm : ∃ x y : Module.End ℚ (Fin 2 → ℚ), x * y ≠ y * x :=
    ⟨mk 1 e₀, mk 0 (fun i ↦ if i = 1 then 1 else 0), fun h ↦ by
      have hv := congrArg (fun f : Module.End ℚ (Fin 2 → ℚ) ↦ f e₀ 0) h
      simp [mul_apply_eq_comp, mk_apply, e₀] at hv⟩
  have hRank : Module.rank ℚ (Module.End ℚ (Fin 2 → ℚ)) ≤ Cardinal.aleph0 :=
    le_of_lt (Module.rank_lt_aleph0 ℚ _)
  have hAnn : Module.annihilator (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) = ⊥ :=
    eq_bot_iff.mpr fun _ hf ↦ LinearMap.ext fun m ↦ (Module.mem_annihilator.mp hf) m
  have hScalar : HasScalarEnd ℚ (Module.End ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) := by
    rw [hasScalarEnd_iff]; intro f
    have hfe₀_1 : (f e₀) 1 = 0 := by
      have h1 := congrArg (fun v : Fin 2 → ℚ ↦ v 1) (f.map_smul (mk 0 e₀) e₀)
      rw [show (mk 0 e₀) • e₀ = e₀ from by simp [mk_apply, e₀]] at h1
      change f e₀ 1 = mk 0 e₀ (f e₀) 1 at h1; rw [mk_apply] at h1; simpa [e₀] using h1
    have hfe₀ : f e₀ = ((f e₀) 0) • e₀ := by
      ext i; fin_cases i
      · change f e₀ 0 = (f e₀ 0 • e₀) 0; simp [e₀]
      · change f e₀ 1 = (f e₀ 0 • e₀) 1; rw [hfe₀_1]; simp [e₀]
    refine ⟨(f e₀) 0, fun m ↦ ?_⟩
    have hcomm := f.map_smul (mk 0 m) e₀; have hm : (mk 0 m) e₀ = m := by simp [mk_apply, e₀]
    change f ((mk 0 m) e₀) = (mk 0 m) (f e₀) at hcomm
    rwa [hm, hfe₀, map_smul, hm] at hcomm
  exact ⟨hNoncomm, hRank, inferInstance, hAnn, hScalar, theorem_1_a hRank _ hAnn hScalar⟩

/-! ### 4a. Quillen–Dixmier–Schur and `ℂ`-Algebra Corollaries (`TStabArx.tex:56–57`) -/

section QuillenDixmierCorollaries

/-- Over an uncountable algebraically closed field `K`, any simple `A`-module `M` over a
countable-dimensional `K`-algebra `A` has `HasScalarEnd K A M` (`TStabArx.tex:56`). -/
theorem hasScalarEnd_of_isAlgClosed_uncountable {K : Type v} {A : Type u}
    [Field K] [IsAlgClosed K] [Uncountable K] [Ring A] [Algebra K A]
    (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    HasScalarEnd K A M := by
  let _ : Module K M := Module.compHom M (algebraMap K A)
  have _ : IsScalarTower K A M :=
    ⟨fun c a m ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  refine hasScalarEnd_iff.mpr fun f ↦ ?_
  obtain ⟨c, hc⟩ := IsSimpleModule.exists_smul_eq_of_rank_le_aleph0 hRank f
  exact ⟨c, fun m ↦ by simpa using congrArg (fun g : Module.End A M ↦ g m) hc⟩

/-- Every countable-dimensional primitive algebra over an uncountable algebraically closed field
`K` satisfies E-CSP over `K` (`TStabArx.tex:56`). -/
theorem theorem_1_a_of_isAlgClosed_uncountable {K : Type v} {A : Type u}
    [Field K] [IsAlgClosed K] [Uncountable K] [Ring A] [Algebra K A]
    (hRank : Module.rank K A ≤ Cardinal.aleph0)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) : HasECSP K A :=
  theorem_1_a hRank M hAnn (hasScalarEnd_of_isAlgClosed_uncountable hRank M)

/-- A `K`-algebra generated by an at most countable subset `S : Set A` has `K`-rank `≤ ℵ₀`. -/
theorem rank_le_aleph0_of_algebra_adjoin_eq_top {K : Type v} {A : Type u}
    [Field K] [Ring A] [Algebra K A] {S : Set A} (hS : S.Countable)
    (hTop : Algebra.adjoin K S = ⊤) : Module.rank K A ≤ Cardinal.aleph0 := by
  have : Countable S := hS.to_subtype
  let φ : FreeAlgebra K S →ₐ[K] A := FreeAlgebra.lift K (Subtype.val : S → A)
  have hSurj : Function.Surjective φ := fun a ↦ by
    have ha : a ∈ Algebra.adjoin K S := hTop ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact ⟨FreeAlgebra.ι K ⟨x, hx⟩, by simp [φ]⟩
    | algebraMap r => exact ⟨algebraMap K _ r, AlgHom.commutes φ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u + v, map_add φ u v⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy; exact ⟨u * v, map_mul φ u v⟩
  have hLift : Cardinal.lift.{max v u, u} (Module.rank K A) ≤
      Cardinal.lift.{u, max v u} (Module.rank K (FreeAlgebra K S)) :=
    LinearMap.lift_rank_le_of_surjective φ.toLinearMap hSurj
  have hFA : Cardinal.lift.{u, max v u} (Module.rank K (FreeAlgebra K S)) ≤
      Cardinal.lift.{u, max v u} Cardinal.aleph0 :=
    Cardinal.lift_le.mpr FreeAlgebra.rank_le_aleph0_of_countable
  exact Cardinal.lift_le.{max v u, u}.mp
    (hLift.trans (hFA.trans_eq (by simp only [Cardinal.lift_aleph0])))

/-- Any countably generated primitive `ℂ`-algebra `A` is countable-dimensional, satisfies
`HasScalarEnd ℂ A M` for every faithful simple `A`-module `M`, and satisfies E-CSP over `ℂ`
(`TStabArx.tex:57`). -/
theorem complex_primitive_of_countable_adjoin {A : Type u} [Ring A] [Algebra ℂ A]
    {S : Set A} (hS : S.Countable) (hTop : Algebra.adjoin ℂ S = ⊤)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) :
    Module.rank ℂ A ≤ Cardinal.aleph0 ∧ HasScalarEnd ℂ A M ∧ HasECSP ℂ A := by
  have : Uncountable ℂ :=
    Cardinal.aleph0_lt_mk_iff.mp (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  have hRank : Module.rank ℂ A ≤ Cardinal.aleph0 := rank_le_aleph0_of_algebra_adjoin_eq_top hS hTop
  exact ⟨hRank, hasScalarEnd_of_isAlgClosed_uncountable hRank M,
    theorem_1_a_of_isAlgClosed_uncountable hRank M hAnn⟩

/-- Primitivity formulation (`TauCeti` `(⊥ : Ideal A).IsPrimitive`) of the countably generated
`ℂ`-algebra corollary (`TStabArx.tex:57`). -/
theorem hasECSP_complex_of_isPrimitive_of_countable_adjoin {A : Type u} [Ring A] [Algebra ℂ A]
    {S : Set A} (hS : S.Countable) (hTop : Algebra.adjoin ℂ S = ⊤)
    (hPrim : (⊥ : Ideal A).IsPrimitive) : HasECSP ℂ A := by
  obtain ⟨M, _, _, _, hAnn⟩ := (isPrimitive_bot_iff_exists_simple_module A).mp hPrim
  exact (complex_primitive_of_countable_adjoin hS hTop M hAnn).2.2

end QuillenDixmierCorollaries

/-! ### 5. Jason Bell's Countable Subfield and Subalgebra Construction -/

private lemma countable_subfield_closure {K : Type v} [Field K] {s : Set K} (hs : s.Countable) :
    Countable (Subfield.closure s) := by
  let step (T : Set K) : Set K := insert 1 T ∪ Set.image2 (· + ·) T T ∪
    Neg.neg '' T ∪ Set.image2 (· * ·) T T ∪ Inv.inv '' T
  let F : ℕ → Set K := Nat.rec s (fun _ ↦ step)
  have hMono : Monotone F :=
    monotone_nat_of_le_succ fun _ _ hx ↦ .inl (.inl (.inl (.inl (.inr hx))))
  have hCnt : ∀ n, (F n).Countable := Nat.rec hs fun _ ih ↦ ((((ih.insert 1).union
    (ih.image2 ih _)).union (ih.image _)).union (ih.image2 ih _)).union (ih.image _)
  have hS {m x} (hx : x ∈ step (F m)) : x ∈ ⋃ k, F k := Set.mem_iUnion.mpr ⟨m + 1, hx⟩
  have pair {x y} (hx : x ∈ ⋃ k, F k) (hy : y ∈ ⋃ k, F k) : ∃ n, x ∈ F n ∧ y ∈ F n :=
    let ⟨m, hm⟩ := Set.mem_iUnion.mp hx; let ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    ⟨max m n, hMono (le_max_left _ _) hm, hMono (le_max_right _ _) hn⟩
  refine ((Set.countable_iUnion hCnt).mono fun x hx ↦ ?_).to_subtype
  induction hx using Subfield.closure_induction with
  | mem _ hy => exact Set.mem_iUnion.mpr ⟨0, hy⟩
  | one => exact hS (m := 0) (.inl (.inl (.inl (.inl (.inl rfl)))))
  | neg _ _ h => exact let ⟨_, hm⟩ := Set.mem_iUnion.mp h; hS (.inl (.inl (.inr ⟨_, hm, rfl⟩)))
  | inv _ _ h => exact let ⟨_, hm⟩ := Set.mem_iUnion.mp h; hS (.inr ⟨_, hm, rfl⟩)
  | add _ _ _ _ h₁ h₂ =>
    exact let ⟨_, hm, hn⟩ := pair h₁ h₂; hS (.inl (.inl (.inl (.inr ⟨_, hm, _, hn, rfl⟩))))
  | mul _ _ _ _ h₁ h₂ => exact let ⟨_, hm, hn⟩ := pair h₁ h₂; hS (.inl (.inr ⟨_, hm, _, hn, rfl⟩))

/-- Jason Bell's countable subfield `bellSubfield K A b` generated by the structure constants and
unit coordinates of a basis `b`. -/
noncomputable def bellSubfield (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A]
    {ι : Type*} (b : Module.Basis ι K A) : Subfield K :=
  Subfield.closure (Set.range (fun p : ι × ι × ι ↦ b.repr (b p.1 * b p.2.1) p.2.2) ∪
    Set.range (fun k : ι ↦ b.repr 1 k))

/-- Scoped algebra structure on `A` over `bellSubfield K A b`, reusing `Subfield.instModule`. -/
noncomputable scoped instance instAlgebraBellSubfield (K : Type v) (A : Type u) [Field K] [Ring A]
    [Algebra K A] {ι : Type*} (b : Module.Basis ι K A) : Algebra (bellSubfield K A b) A where
  algebraMap := (algebraMap K A).comp (bellSubfield K A b).subtype
  commutes' r x := Algebra.commutes (r : K) x
  smul_def' r x := by change (r : K) • x = algebraMap K A (r : K) * x; exact Algebra.smul_def _ x

/-- Every structure constant `b.repr (b i * b j) k` lies in `bellSubfield K A b`. -/
theorem structureConstant_mem_bellSubfield {K : Type v} {A : Type u} [Field K] [Ring A]
    [Algebra K A] {ι : Type*} (b : Module.Basis ι K A) (i j k : ι) :
    b.repr (b i * b j) k ∈ bellSubfield K A b :=
  Subfield.subset_closure (Or.inl ⟨(i, j, k), rfl⟩)

/-- Every unit coordinate `b.repr 1 k` lies in `bellSubfield K A b`. -/
theorem unitCoeff_mem_bellSubfield {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {ι : Type*} (b : Module.Basis ι K A) (k : ι) :
    b.repr 1 k ∈ bellSubfield K A b := Subfield.subset_closure (Or.inr ⟨k, rfl⟩)

/-- If `ι` is countable, then `bellSubfield K A b` is countable. -/
theorem countable_bellSubfield {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A]
    {ι : Type*} [Countable ι] (b : Module.Basis ι K A) : Countable (bellSubfield K A b) :=
  countable_subfield_closure ((Set.countable_range _).union (Set.countable_range _))

/-- Jason Bell's subalgebra `bellSubalgebra K A b` over `bellSubfield K A b`, spanned by `b`. -/
noncomputable def bellSubalgebra (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A]
    {ι : Type*} (b : Module.Basis ι K A) : Subalgebra (bellSubfield K A b) A :=
  let F := bellSubfield K A b; let S₀ : Submodule F A := Submodule.span F (Set.range b)
  have h1 : (1 : A) ∈ S₀ := b.linearCombination_repr 1 ▸ S₀.sum_mem fun k _ ↦ S₀.smul_mem
    (⟨b.repr 1 k, unitCoeff_mem_bellSubfield b k⟩ : F) (Submodule.subset_span ⟨k, rfl⟩)
  { carrier := S₀, zero_mem' := S₀.zero_mem, one_mem' := h1, add_mem' := S₀.add_mem
    mul_mem' := fun {x y} hx hy ↦ by
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem _ _ hx hy =>
        obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
        exact b.linearCombination_repr (b i * b j) ▸ S₀.sum_mem fun k _ ↦ S₀.smul_mem
          (⟨b.repr (b i * b j) k, structureConstant_mem_bellSubfield b i j k⟩ : F)
          (Submodule.subset_span ⟨k, rfl⟩)
      | zero_left | zero_right => simp
      | add_left _ _ _ _ _ _ h₁ h₂ => simp only [add_mul]; exact S₀.add_mem h₁ h₂
      | add_right _ _ _ _ _ _ h₁ h₂ => simp only [mul_add]; exact S₀.add_mem h₁ h₂
      | smul_left r _ _ _ _ h => simp only [smul_mul_assoc]; exact S₀.smul_mem r h
      | smul_right r _ _ _ _ h => simp only [mul_smul_comm]; exact S₀.smul_mem r h
    algebraMap_mem' := fun r ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact S₀.smul_mem r h1 }

@[instance_reducible]
private noncomputable def bellExtensionAlgebra (K : Type v) [Field K] (F : Subfield K)
    (K' : Type t) [Field K'] [Algebra K K'] : Algebra F K' where
  algebraMap := (algebraMap K K').comp F.subtype
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by change (r : K) • x = algebraMap K K' (r : K) * x; exact Algebra.smul_def _ x

section BellLemmas
variable {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A] {ι : Type*}

/-- The `bellSubfield K A b`-submodule of `bellSubalgebra K A b` is `span F (range b)`. -/
theorem bellSubalgebra_toSubmodule (b : Module.Basis ι K A) :
    (bellSubalgebra K A b).toSubmodule = Submodule.span (bellSubfield K A b) (Set.range b) := by
  ext x; rfl

/-- Every basis element `b i` lies in `bellSubalgebra K A b`. -/
theorem basis_mem_bellSubalgebra (b : Module.Basis ι K A) (i : ι) :
    b i ∈ bellSubalgebra K A b := Submodule.subset_span ⟨i, rfl⟩

/-- If `ι` is countable, then `bellSubalgebra K A b` is countable. -/
theorem countable_bellSubalgebra [Countable ι] (b : Module.Basis ι K A) :
    Countable (bellSubalgebra K A b) :=
  let _ := countable_bellSubfield b; inferInstanceAs (Countable (Submodule.span _ _))

private noncomputable def bellTensorExtEquiv (b : Module.Basis ι K A) (K' : Type t)
    [Field K'] [Algebra K K'] :
    let _ : Algebra (bellSubfield K A b) K' := bellExtensionAlgebra K (bellSubfield K A b) K'
    (bellSubalgebra K A b) ⊗[bellSubfield K A b] K' ≃ₐ[bellSubfield K A b] A ⊗[K] K' := by
  let F := bellSubfield K A b; let A₀ := bellSubalgebra K A b
  let _ : Algebra F K' := bellExtensionAlgebra K F K'
  let Φ : A₀ ⊗[F] K' →ₐ[F] A ⊗[K] K' := Algebra.TensorProduct.lift
    ⟨Algebra.TensorProduct.includeLeftRingHom.comp A₀.val.toRingHom, fun _ ↦ rfl⟩
    { toRingHom := Algebra.TensorProduct.includeRight.toRingHom, commutes' := fun r ↦ by
        change (1 : A) ⊗ₜ[K] algebraMap K K' (r : K) = (algebraMap K A (r : K)) ⊗ₜ[K] (1 : K')
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul] }
    (fun _ _ ↦ by simp [Commute, SemiconjBy])
  let _ : Algebra K' (A₀ ⊗[F] K') := Algebra.TensorProduct.rightAlgebra
  let _ : Module K (A₀ ⊗[F] K') := Module.compHom (A₀ ⊗[F] K') (algebraMap K K')
  let g : A →ₗ[K] A₀ ⊗[F] K' :=
    b.constr K (fun i ↦ (⟨b i, basis_mem_bellSubalgebra b i⟩ : A₀) ⊗ₜ[F] (1 : K'))
  have hKsmul (k : K) (z : A₀ ⊗[F] K') : k • z = ((1 : A₀) ⊗ₜ[F] algebraMap K K' k) * z := rfl
  have hg_sub (y : A) (hy : y ∈ Submodule.span F (Set.range b)) :
      g y = (⟨y, hy⟩ : A₀) ⊗ₜ[F] (1 : K') := by
    induction hy using Submodule.span_induction with
    | mem _ hy' => obtain ⟨i, rfl⟩ := hy'; exact b.constr_basis K _ i
    | zero => change g 0 = (0 : A₀) ⊗ₜ[F] (1 : K'); simp
    | add _ _ _ _ h₁ h₂ => simp only [map_add, h₁, h₂, ← TensorProduct.add_tmul]; rfl
    | smul r y hy' h₁ =>
      change g ((r : K) • y) = (r • ⟨y, hy'⟩) ⊗ₜ[F] (1 : K')
      rw [g.map_smul, h₁, hKsmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        show algebraMap K K' (r : K) = r • (1 : K') from by
          change algebraMap F K' r = _; simp [Algebra.smul_def], TensorProduct.smul_tmul]
  let Ψ : A ⊗[K] K' →ₗ[K] A₀ ⊗[F] K' := TensorProduct.lift <|
    LinearMap.mk₂ K (fun a (c : K') ↦ ((1 : A₀) ⊗ₜ[F] c) * g a)
      (fun _ _ _ ↦ by simp [mul_add])
      (fun k a c ↦ by simp only [g.map_smul, hKsmul, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm c (algebraMap K K' k)])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, add_mul])
      (fun k a c ↦ by simp only [Algebra.smul_def, hKsmul, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul])
  have hleft (z : A₀ ⊗[F] K') : Ψ (Φ z) = z := by
    induction z with
    | tmul x c => simp [Φ, Ψ, hg_sub x.1 x.2]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  have hright (w : A ⊗[K] K') : Φ (Ψ w) = w := by
    induction w with
    | tmul a c =>
      rw [show a = ∑ i ∈ (b.repr a).support, b.repr a i • b i from
        (b.linearCombination_repr a).symm, TensorProduct.sum_tmul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul]
      change Φ (((1 : A₀) ⊗ₜ[F] (b.repr a i • c)) * g (b i)) = b i ⊗ₜ[K] (b.repr a i • c)
      rw [b.constr_basis K _ i, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]; simp [Φ]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  exact AlgEquiv.ofBijective Φ
    ⟨fun z₁ z₂ h ↦ by rw [← hleft z₁, ← hleft z₂, h], fun w ↦ ⟨Ψ w, hright w⟩⟩

private lemma bellTensorExtEquiv_tmul (b : Module.Basis ι K A) (K' : Type t)
    [Field K'] [Algebra K K'] (x : bellSubalgebra K A b) (c : K') :
    let _ : Algebra (bellSubfield K A b) K' := bellExtensionAlgebra K (bellSubfield K A b) K'
    bellTensorExtEquiv b K' (x ⊗ₜ[bellSubfield K A b] c) = (x : A) ⊗ₜ[K] c := by
  simp [bellTensorExtEquiv]

end BellLemmas

/-- Canonical algebra equivalence
`(bellSubalgebra K A b) ⊗[bellSubfield K A b] K ≃ₐ[bellSubfield K A b] A`. -/
noncomputable def bellTensorEquiv (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A]
    {ι : Type*} (b : Module.Basis ι K A) :
    (bellSubalgebra K A b) ⊗[bellSubfield K A b] K ≃ₐ[bellSubfield K A b] A :=
  (bellTensorExtEquiv b K).trans ((Algebra.TensorProduct.rid K K A).restrictScalars _)

section BellSeparation
variable {K : Type v} {A : Type u} [Field K] [Ring A] [Algebra K A] {ι : Type*}

/-- Evaluation of `bellTensorEquiv` on a simple tensor `x ⊗ₜ c`. -/
@[simp]
theorem bellTensorEquiv_apply_tmul (b : Module.Basis ι K A) (x : bellSubalgebra K A b) (c : K) :
    bellTensorEquiv K A b (x ⊗ₜ[bellSubfield K A b] c) = c • (x : A) := by
  change Algebra.TensorProduct.rid K K A (bellTensorExtEquiv b K (x ⊗ₜ c)) = c • (x : A)
  rw [bellTensorExtEquiv_tmul, Algebra.TensorProduct.rid_tmul]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Compatibility of `bellTensorEquiv` with `K`-scalar multiplication under `rightAlgebra`. -/
theorem bellTensorEquiv_smul (b : Module.Basis ι K A) (c : K)
    (z : (bellSubalgebra K A b) ⊗[bellSubfield K A b] K) :
    bellTensorEquiv K A b (c • z) = c • bellTensorEquiv K A b z := by
  induction z with
  | tmul x k => simp [show c • (x ⊗ₜ[bellSubfield K A b] k) = x ⊗ₜ[bellSubfield K A b] (c * k)
    from by change ((1 : _) ⊗ₜ c) * _ = _; simp, mul_smul]
  | add _ _ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Under `theorem_1_b`, `bellSubalgebra K A b` satisfies E-CSP over `bellSubfield K A b`. -/
theorem hasECSP_bellSubalgebra_of_theorem_1_b [Countable ι] (b : Module.Basis ι K A)
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M) :
    HasECSP (bellSubfield K A b) (bellSubalgebra K A b) := by
  let F := bellSubfield K A b; let A₀ := bellSubalgebra K A b
  have hRank : Module.rank F A₀ ≤ Cardinal.aleph0 :=
    (rank_le_card F A₀).trans (Cardinal.mk_le_aleph0_iff.mpr (countable_bellSubalgebra b))
  let _ : Algebra F Ktilde := bellExtensionAlgebra K F Ktilde
  let e : A₀ ⊗[F] Ktilde ≃ₐ[F] A ⊗[K] Ktilde := bellTensorExtEquiv b Ktilde
  let _ : Module (A₀ ⊗[F] Ktilde) M := Module.compHom M e.toRingHom
  obtain ⟨_, hAnn'⟩ := module_transport_props hAnn e.toRingEquiv
  refine theorem_1_b hRank Ktilde M hAnn' (hasScalarEnd_iff.mpr fun f ↦ ?_)
  obtain ⟨c, hc⟩ := (hasScalarEnd_iff.mp hScalar)
    { toFun := f, map_add' := f.map_add, map_smul' := fun X m ↦ by
        have h1 := f.map_smul (e.symm X) m
        change f (e (e.symm X) • m) = e (e.symm X) • f m at h1; simpa using h1 }
  exact ⟨c, fun m ↦ by
    change f m = e ((1 : A₀) ⊗ₜ[F] c) • m; rw [bellTensorExtEquiv_tmul]; exact hc m⟩

/-- Under `theorem_1_a`, `bellSubalgebra K A b` satisfies E-CSP over `bellSubfield K A b`. -/
theorem hasECSP_bellSubalgebra_of_theorem_1 [Countable ι] (b : Module.Basis ι K A)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M) :
    HasECSP (bellSubfield K A b) (bellSubalgebra K A b) :=
  let _ : Module (A ⊗[K] K) M := Module.compHom M (Algebra.TensorProduct.rid K K A).toRingHom
  let ⟨_, hA, hSc⟩ := rid_transport hAnn hScalar
  hasECSP_bellSubalgebra_of_theorem_1_b b K M hA hSc

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Any surjection `e : ℕ → {x : bellSubalgebra K A b // x ≠ 0}` yields an E-separating
sequence `fun i ↦ (e i : A)` for `A` over `K` under the hypotheses of `theorem_1_b`. -/
theorem isESeparating_bellSubalgebra_seq_b [Countable ι] (b : Module.Basis ι K A)
    (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (M : Type w') [AddCommGroup M] [Module (A ⊗[K] Ktilde) M] [IsSimpleModule (A ⊗[K] Ktilde) M]
    (hAnn : Module.annihilator (A ⊗[K] Ktilde) M = ⊥)
    (hScalar : HasScalarEnd Ktilde (A ⊗[K] Ktilde) M)
    (e : ℕ → {x : bellSubalgebra K A b // x ≠ 0}) (he : Function.Surjective e) :
    IsESeparating K A (fun i ↦ ((e i : bellSubalgebra K A b) : A)) := by
  let F := bellSubfield K A b; let A₀ := bellSubalgebra K A b
  obtain ⟨c, hc0, hcI⟩ := hasECSP_iff.mp
    (hasECSP_bellSubalgebra_of_theorem_1_b b Ktilde M hAnn hScalar)
  refine isESeparating_def.mpr ⟨fun i h ↦ (e i).2 (Subtype.ext h), fun K' _ _ I hI ↦ ?_⟩
  let _ : Algebra F K' := bellExtensionAlgebra K F K'
  let θ : A₀ ⊗[F] K' ≃ₐ[F] A ⊗[K] K' := bellTensorExtEquiv b K'
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot' hI
  let J : TwoSidedIdeal (A₀ ⊗[F] K') := I.comap θ.toRingHom
  have hJ : J ≠ ⊥ := fun h ↦ hz0 (by
    have h1 : θ.symm z ∈ J := by simpa [J, TwoSidedIdeal.mem_comap] using hzI
    rw [h, TwoSidedIdeal.mem_bot] at h1; simpa using congrArg θ h1)
  obtain ⟨j, hj⟩ := hcI K' J hJ; obtain ⟨i, hi⟩ := he ⟨c j, hc0 j⟩
  exact ⟨i, by
    rw [congrArg (fun x : {x : A₀ // x ≠ 0} ↦ ((x : A₀) : A)) hi, ← bellTensorExtEquiv_tmul b K']
    simpa [J, TwoSidedIdeal.mem_comap] using hj⟩

/-- Any surjection `e : ℕ → {x : bellSubalgebra K A b // x ≠ 0}` yields an E-separating
sequence `fun i ↦ (e i : A)` for `A` over `K` under the hypotheses of `theorem_1_a`. -/
theorem isESeparating_bellSubalgebra_seq [Countable ι] (b : Module.Basis ι K A)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M)
    (e : ℕ → {x : bellSubalgebra K A b // x ≠ 0}) (he : Function.Surjective e) :
    IsESeparating K A (fun i ↦ ((e i : bellSubalgebra K A b) : A)) :=
  let _ : Module (A ⊗[K] K) M := Module.compHom M (Algebra.TensorProduct.rid K K A).toRingHom
  let ⟨_, hA, hSc⟩ := rid_transport hAnn hScalar
  isESeparating_bellSubalgebra_seq_b b K M hA hSc e he

/-- Under the hypotheses of `theorem_1_a`, every nonzero two-sided ideal of `A` contains a nonzero
element of `bellSubalgebra K A b`. -/
theorem bellSubalgebra_separates_ideal [Countable ι] (b : Module.Basis ι K A)
    (M : Type w) [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    (hAnn : Module.annihilator A M = ⊥) (hScalar : HasScalarEnd K A M)
    (I : TwoSidedIdeal A) (hI : I ≠ ⊥) : ∃ x ∈ bellSubalgebra K A b, x ≠ 0 ∧ x ∈ I := by
  let _ : Countable (bellSubalgebra K A b) := countable_bellSubalgebra b
  obtain ⟨e, he⟩ := @exists_surjective_nat {x : bellSubalgebra K A b // x ≠ 0} ⟨⟨1, fun h ↦
    let ⟨m, hm⟩ := @exists_ne M (IsSimpleModule.nontrivial A M) 0
    hm (by rw [← one_smul A m, show (1 : A) = 0 from congrArg Subtype.val h, zero_smul])⟩⟩ _
  obtain ⟨i, hi⟩ := (isSeparating_def.mp
    (isESeparating_bellSubalgebra_seq b M hAnn hScalar e he).isSeparating).2 I hI
  exact ⟨(e i : bellSubalgebra K A b), (e i).1.2, fun h0 ↦ (e i).2 (Subtype.ext h0), hi⟩

end BellSeparation

end Papers.arxiv_2510_25455
