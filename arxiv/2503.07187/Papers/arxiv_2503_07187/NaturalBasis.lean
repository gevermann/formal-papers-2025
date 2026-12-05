module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Regular evolution algebras are closed under subalgebras", arXiv:2503.07187v1,
   https://arxiv.org/abs/2503.07187v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

import PaperLib.Algebra.EvolutionAlgebra.Automorphism

/-!
# Natural Bases of Subalgebras of Perfect Evolution Algebras

Characteristic-free proof that every non-unital subalgebra of a finite-dimensional perfect
(regular) evolution algebra over an arbitrary field admits a natural basis, together with its
pairwise-disjoint-support basis corollary and the canonical generator decomposition of
codimension-one subalgebras.

## Main declarations

- **Pivot echelon basis of a submodule** (`Papers.arxiv_2503_07187`):
  - `exists_pivot_basis_submodule`: every submodule `W` of a finite-dimensional vector space with
    ambient basis `b` admits a pivot embedding `σ : Fin (Module.finrank K W) ↪ ι` and a basis `c`
    whose `σ`-coordinates form the identity matrix.
- **Natural bases of subalgebras of perfect evolution algebras** (`Papers.arxiv_2503_07187`):
  - `exists_isNaturalBasis_subalgebra_of_isPerfect`: relative to any finite natural basis of a
    perfect evolution algebra `A`, every subalgebra `U` admits a natural basis indexed by
    `Fin (Module.finrank K U)`.
  - `isEvolutionAlgebra_subalgebra_of_isPerfect`: every subalgebra of a finite-dimensional perfect
    evolution algebra over a field is itself an evolution algebra.
  - `exists_basis_pairwise_disjoint_support_of_isPerfect`: every subalgebra `U` of a perfect
    evolution algebra with finite natural basis `b` admits a natural basis whose vectors have
    pairwise disjoint `b`-supports.
- **Canonical form of codimension-one subalgebras** (`Papers.arxiv_2503_07187`):
  - `exists_span_diff_pair_union_singleton_of_finrank_add_one`: any codimension-one subalgebra of a
    perfect evolution algebra of dimension at least `2` equals the span of `b i` (`i ≠ p, q`)
    together with a nonzero vector `v ∈ span {b p, b q}` for distinct indices `p ≠ q`.
  - `exists_lt_span_diff_pair_union_singleton_of_finrank_add_one`: linearly ordered refinement
    with `p < q`.
  - `exists_span_diff_pair_union_singleton_of_ne_bot`: ambient-dimension-free form for any nonzero
    codimension-one subalgebra (`U ≠ ⊥`).
  - `not_exists_codimOne_pair_dim_one_rat`: disproof of the `n = 1`, `U = ⊥` edge case on
    `OfMatrix (diagMatrix (Fin 1) ℚ)`.

## Source correspondence

- `main.tex`:
  - Theorem 2 (lines 170–185): `exists_pivot_basis_submodule`,
    `exists_isNaturalBasis_subalgebra_of_isPerfect`, `isEvolutionAlgebra_subalgebra_of_isPerfect`.
  - Corollary 4 (lines 192–197): `exists_basis_pairwise_disjoint_support_of_isPerfect`.
  - Codimension-one canonical form (Equation (2), lines 199–203):
    `exists_span_diff_pair_union_singleton_of_finrank_add_one`,
    `exists_lt_span_diff_pair_union_singleton_of_finrank_add_one`,
    `exists_span_diff_pair_union_singleton_of_ne_bot`,
    `not_exists_codimOne_pair_dim_one_rat`. See `README.md` (Note 2) for the `n = 1`, `U = ⊥`
    degenerate boundary.
-/

@[expose] public section

namespace Papers.arxiv_2503_07187

open EvolutionAlgebra

/-! ### 1. Reduced-echelon pivot basis of a submodule -/

private lemma exists_pivot_basis_submodule_aux
    {ι K A : Type*} [Finite ι] [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) :
    ∀ (d : ℕ) (W : Submodule K A), Module.finrank K W = d →
      ∃ (σ : Fin d ↪ ι) (c : Module.Basis (Fin d) K W),
        (∀ r : Fin d, b.repr (c r : A) (σ r) = 1) ∧
        ∀ r s : Fin d, s ≠ r → b.repr (c r : A) (σ s) = 0 := by
  have : FiniteDimensional K A := Module.Finite.of_basis b
  intro d
  induction d with
  | zero =>
    intro W hd
    have hli : LinearIndependent K (Fin.elim0 : Fin 0 → W) := linearIndependent_empty_type
    refine ⟨⟨Fin.elim0, fun r ↦ r.elim0⟩,
      basisOfLinearIndependentOfCardEqFinrank' Fin.elim0 hli (by simp [hd]),
      fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | succ d ih =>
    intro W hd
    have hW_ne : W ≠ ⊥ := by
      rintro rfl
      simp at hd
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    obtain ⟨p, hp⟩ := (support_nonempty_iff (b := b)).mpr hw₀_ne
    have hp0 : b.repr w₀ p ≠ 0 := mem_support_iff.mp hp
    let u₀ : A := (b.repr w₀ p)⁻¹ • w₀
    have hu₀W : u₀ ∈ W := W.smul_mem _ hw₀W
    have hu₀_p : b.repr u₀ p = 1 := by
      simp only [u₀, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp0]
    let φ : W →ₗ[K] K := (b.coord p).comp W.subtype
    have hφ_apply : ∀ x : W, φ x = b.repr (x : A) p := fun _ ↦ rfl
    have hφ_surj : Function.Surjective φ := fun k ↦
      ⟨k • ⟨u₀, hu₀W⟩, by simp [hφ_apply, hu₀_p]⟩
    have hrange : Module.finrank K (LinearMap.range φ) = 1 := by
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self]
    let W' : Submodule K A := (LinearMap.ker φ).map W.subtype
    have hd' : Module.finrank K W' = d := by
      have hmap : Module.finrank K W' = Module.finrank K (LinearMap.ker φ) :=
        (Submodule.equivMapOfInjective W.subtype W.subtype_injective
          (LinearMap.ker φ)).finrank_eq.symm
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      omega
    obtain ⟨σ', c', hc'_diag, hc'_off⟩ := ih W' hd'
    have hc'_memW : ∀ r : Fin d, (c' r : A) ∈ W := fun r ↦ by
      rcases Submodule.mem_map.mp (c' r).2 with ⟨y, _, hy⟩
      exact hy ▸ y.2
    have hc'_p : ∀ r : Fin d, b.repr (c' r : A) p = 0 := fun r ↦ by
      rcases Submodule.mem_map.mp (c' r).2 with ⟨y, hy_ker, hy⟩
      rw [← hy]
      exact LinearMap.mem_ker.mp hy_ker
    have hσ'_ne_p : ∀ r : Fin d, σ' r ≠ p := fun r hEq ↦ by
      have h1 := hc'_diag r
      rw [hEq, hc'_p r] at h1
      exact zero_ne_one h1
    let u_top : A := u₀ - ∑ r : Fin d, b.repr u₀ (σ' r) • (c' r : A)
    have hu_topW : u_top ∈ W :=
      W.sub_mem hu₀W (W.sum_mem fun r _ ↦ W.smul_mem _ (hc'_memW r))
    have hu_top_p : b.repr u_top p = 1 := by
      rw [← b.coord_apply, map_sub, map_sum]
      simp only [b.coord_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hu₀_p,
        hc'_p, mul_zero, Finset.sum_const_zero, sub_zero]
    have hu_top_σ' : ∀ s : Fin d, b.repr u_top (σ' s) = 0 := fun s ↦ by
      rw [← b.coord_apply, map_sub, map_sum]
      simp only [b.coord_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s]
      · rw [hc'_diag s, mul_one, sub_self]
      · intro r _ hrs
        rw [hc'_off r s hrs.symm, mul_zero]
      · intro hs
        exact (hs (Finset.mem_univ s)).elim
    let σ_fun : Fin (d + 1) → ι := Fin.cons p σ'
    have hσ_inj : Function.Injective σ_fun := by
      intro i j
      refine Fin.cases ?_ (fun r₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) j <;> intro hij
      · rfl
      · exact (hσ'_ne_p r₂ hij.symm).elim
      · exact (hσ'_ne_p r₁ hij).elim
      · exact congrArg Fin.succ (σ'.injective hij)
    let v_fun : Fin (d + 1) → W :=
      Fin.cons ⟨u_top, hu_topW⟩ (fun r ↦ ⟨(c' r : A), hc'_memW r⟩)
    have hdiag : ∀ i : Fin (d + 1), b.repr (v_fun i : A) (σ_fun i) = 1 :=
      Fin.cases hu_top_p hc'_diag
    have hoff : ∀ i j : Fin (d + 1), j ≠ i → b.repr (v_fun i : A) (σ_fun j) = 0 := by
      intro i j
      refine Fin.cases ?_ (fun r₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) j <;> intro hji
      · exact (hji rfl).elim
      · exact hu_top_σ' r₂
      · exact hc'_p r₁
      · exact hc'_off r₁ r₂ fun hEq ↦ hji (congrArg Fin.succ hEq)
    have hli : LinearIndependent K v_fun := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have hcoord := congrArg ((b.coord (σ_fun j)).comp W.subtype) hg
      rw [map_sum, map_zero] at hcoord
      simp only [map_smul, LinearMap.comp_apply, Submodule.coe_subtype, b.coord_apply,
        smul_eq_mul] at hcoord
      rw [Finset.sum_eq_single j] at hcoord
      · simpa [hdiag j] using hcoord
      · intro i _ hij
        rw [hoff i j hij.symm, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    let c : Module.Basis (Fin (d + 1)) K W :=
      basisOfLinearIndependentOfCardEqFinrank' v_fun hli (by simp [hd])
    refine ⟨⟨σ_fun, hσ_inj⟩, c, fun i ↦ ?_, fun i j hji ↦ ?_⟩
    · simpa [c] using hdiag i
    · simpa [c] using hoff i j hji

/-- Given a finite `K`-basis `b` of `A` and any subspace `W : Submodule K A`, there exist a pivot
embedding `σ : Fin (Module.finrank K W) ↪ ι` and a `K`-basis `c` of `W` such that
`b.repr (c r) (σ r) = 1` and `b.repr (c r) (σ s) = 0` for `s ≠ r`. -/
theorem exists_pivot_basis_submodule
    {ι K A : Type*} [Finite ι] [Field K] [AddCommGroup A] [Module K A]
    (b : Module.Basis ι K A) (W : Submodule K A) :
    ∃ (σ : Fin (Module.finrank K W) ↪ ι) (c : Module.Basis (Fin (Module.finrank K W)) K W),
      (∀ r : Fin (Module.finrank K W), b.repr (c r : A) (σ r) = 1) ∧
      ∀ r s : Fin (Module.finrank K W), s ≠ r → b.repr (c r : A) (σ s) = 0 :=
  exists_pivot_basis_submodule_aux b (Module.finrank K W) W rfl

/-! ### 2. Natural bases of subalgebras of perfect evolution algebras -/

private lemma mul_eq_sum_univ_of_isNaturalBasis
    {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (x y : A) :
    x * y = ∑ i : ι, (b.repr x i * b.repr y i) • (b i * b i) := by
  classical
  rw [hb.mul_eq_sum_support]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
  rw [show b.repr x i = 0 from not_not.mp (mem_support_iff.not.mp hni), zero_mul, zero_smul]

private lemma sum_smul_mul_eq_sum_univ
    {ι κ K A : Type*} [Fintype ι] [Fintype κ] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {b : Module.Basis ι K A} (hb : IsNaturalBasis b) (α : κ → K) (x y : κ → A) :
    ∑ r : κ, α r • (x r * y r) =
      ∑ i : ι, (∑ r : κ, α r * (b.repr (x r) i * b.repr (y r) i)) • (b i * b i) := by
  have h1 : ∑ r : κ, α r • (x r * y r) =
      ∑ r : κ, ∑ i : ι, (α r * (b.repr (x r) i * b.repr (y r) i)) • (b i * b i) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [mul_eq_sum_univ_of_isNaturalBasis hb (x r) (y r), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul ..
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_smul ..).symm

private lemma exists_pivot_isNaturalBasis_subalgebra_of_isPerfect
    {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (U : NonUnitalSubalgebra K A) :
    ∃ (σ : Fin (Module.finrank K U) ↪ ι) (c : Module.Basis (Fin (Module.finrank K U)) K U),
      IsNaturalBasis c ∧
      (∀ r : Fin (Module.finrank K U), b.repr (c r : A) (σ r) = 1) ∧
      ∀ r s : Fin (Module.finrank K U), s ≠ r → b.repr (c r : A) (σ s) = 0 := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional K A := Module.Finite.of_basis b
  have : FiniteDimensional K U := Module.Finite.equiv U.toSubmoduleEquiv
  obtain ⟨σ₀, c₀, hdiag₀, hoff₀⟩ := exists_pivot_basis_submodule b U.toSubmodule
  let e : Fin (Module.finrank K U.toSubmodule) ≃ Fin (Module.finrank K U) :=
    finCongr U.toSubmoduleEquiv.finrank_eq
  let σ : Fin (Module.finrank K U) ↪ ι := e.symm.toEmbedding.trans σ₀
  let c : Module.Basis (Fin (Module.finrank K U)) K U :=
    (c₀.reindex e).map U.toSubmoduleEquiv
  have hc_coe : ∀ r : Fin (Module.finrank K U), (c r : A) = (c₀ (e.symm r) : A) := fun r ↦ by
    simp only [c, Module.Basis.map_apply, Module.Basis.reindex_apply]
    rfl
  have hdiag : ∀ r : Fin (Module.finrank K U), b.repr (c r : A) (σ r) = 1 := fun r ↦ by
    rw [hc_coe]; exact hdiag₀ (e.symm r)
  have hoff : ∀ r s : Fin (Module.finrank K U), s ≠ r → b.repr (c r : A) (σ s) = 0 :=
    fun r s hsr ↦ by
      rw [hc_coe]; exact hoff₀ (e.symm r) (e.symm s) (e.symm.injective.ne hsr)
  have hli_sq : LinearIndependent K (fun i : ι ↦ b i * b i) :=
    linearIndependent_mul_self_of_isPerfect b hb hperf
  have hpivot_sum : ∀ (α : Fin (Module.finrank K U) → K) (s : Fin (Module.finrank K U)),
      ∑ r : Fin (Module.finrank K U),
        α r * (b.repr (c r : A) (σ s) * b.repr (c r : A) (σ s)) = α s := fun α s ↦ by
    rw [Finset.sum_eq_single s]
    · rw [hdiag s, mul_one, mul_one]
    · intro r _ hrs
      rw [hoff r s hrs.symm, mul_zero, mul_zero]
    · intro hs
      exact (hs (Finset.mem_univ s)).elim
  let ιU : U →ₙₐ[K] A := NonUnitalSubalgebraClass.subtype U
  have hli_csq : LinearIndependent K (fun r : Fin (Module.finrank K U) ↦ c r * c r) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα s
    have hαA : ∑ i : ι,
        (∑ r : Fin (Module.finrank K U),
          α r * (b.repr (c r : A) i * b.repr (c r : A) i)) • (b i * b i) = 0 := by
      have hval : ∑ r : Fin (Module.finrank K U), α r • ((c r : A) * (c r : A)) = 0 := by
        have h := congrArg ιU hα
        rw [map_sum, map_zero] at h
        simp only [map_smul, map_mul] at h
        exact h
      rwa [sum_smul_mul_eq_sum_univ hb α (fun r ↦ (c r : A)) (fun r ↦ (c r : A))] at hval
    have h0 := Fintype.linearIndependent_iff.mp hli_sq _ hαA (σ s)
    rwa [hpivot_sum α s] at h0
  let csqBasis : Module.Basis (Fin (Module.finrank K U)) K U :=
    basisOfLinearIndependentOfCardEqFinrank'
      (fun r ↦ c r * c r) hli_csq (Fintype.card_fin _)
  refine ⟨σ, c, (isNaturalBasis_iff c).mpr fun k l hkl ↦ ?_, hdiag, hoff⟩
  let α : Fin (Module.finrank K U) → K := fun r ↦ csqBasis.repr (c k * c l) r
  have hexp : ∑ r : Fin (Module.finrank K U), α r • (c r * c r) = c k * c l := by
    simpa [csqBasis, α] using csqBasis.sum_repr (c k * c l)
  have hdiff : ∑ i : ι,
      ((∑ r : Fin (Module.finrank K U),
          α r * (b.repr (c r : A) i * b.repr (c r : A) i)) -
        b.repr (c k : A) i * b.repr (c l : A) i) • (b i * b i) = 0 := by
    have hsub : ∑ r : Fin (Module.finrank K U), α r • ((c r : A) * (c r : A)) -
        (c k : A) * (c l : A) = 0 := by
      have h := congrArg ιU hexp
      rw [map_sum, map_mul] at h
      simp only [map_smul, map_mul] at h
      exact sub_eq_zero.mpr h
    rw [← hsub, sum_smul_mul_eq_sum_univ hb α (fun r ↦ (c r : A)) (fun r ↦ (c r : A)),
      mul_eq_sum_univ_of_isNaturalBasis hb (c k : A) (c l : A), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_smul ..
  have hα_zero : ∀ s : Fin (Module.finrank K U), α s = 0 := fun s ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hli_sq _ hdiff (σ s)
    have hkl_piv : b.repr (c k : A) (σ s) * b.repr (c l : A) (σ s) = 0 := by
      by_cases hsk : s = k
      · subst hsk
        rw [hoff l s hkl, mul_zero]
      · rw [hoff k s hsk, zero_mul]
    rw [hpivot_sum α s, hkl_piv, sub_zero] at h0
    exact h0
  rw [← hexp]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [hα_zero r, zero_smul]

/-- In a finite-dimensional perfect evolution algebra over an arbitrary field `K` with natural
basis `b`, every non-unital subalgebra `U` admits a natural basis indexed by
`Fin (Module.finrank K U)`. -/
theorem exists_isNaturalBasis_subalgebra_of_isPerfect
    {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (U : NonUnitalSubalgebra K A) :
    ∃ c : Module.Basis (Fin (Module.finrank K U)) K U, IsNaturalBasis c := by
  obtain ⟨_, c, hc, _, _⟩ := exists_pivot_isNaturalBasis_subalgebra_of_isPerfect b hb hperf U
  exact ⟨c, hc⟩

/-- Every non-unital subalgebra of a finite-dimensional perfect evolution algebra over a field is
itself an evolution algebra. -/
theorem isEvolutionAlgebra_subalgebra_of_isPerfect
    {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hevo : IsEvolutionAlgebra K A) (hperf : NonAssocAlgebra.IsPerfect K A)
    (U : NonUnitalSubalgebra K A) :
    IsEvolutionAlgebra K U := by
  rcases (isEvolutionAlgebra_iff_exists_basis).mp hevo with ⟨s, b, hb⟩
  have : Finite s := Module.Finite.finite_basis b
  obtain ⟨c, hc⟩ := exists_isNaturalBasis_subalgebra_of_isPerfect b hb hperf U
  exact IsEvolutionAlgebra.of_basis c hc

/-! ### 3. Disjoint-support basis corollary -/

/-- Every non-unital subalgebra `U` of a finite-dimensional perfect evolution algebra with natural
basis `b` admits a natural basis whose elements have pairwise disjoint `b`-supports. -/
theorem exists_basis_pairwise_disjoint_support_of_isPerfect
    {ι K A : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (U : NonUnitalSubalgebra K A) :
    ∃ c : Module.Basis (Fin (Module.finrank K U)) K U,
      IsNaturalBasis c ∧ Pairwise (Function.onFun Disjoint fun r ↦ support b (c r : A)) := by
  obtain ⟨c, hc⟩ := exists_isNaturalBasis_subalgebra_of_isPerfect b hb hperf U
  refine ⟨c, hc, fun r s hrs ↦ (mul_eq_zero_iff_disjoint_support b hb hperf).mp ?_⟩
  exact congrArg (Subtype.val : U → A) ((isNaturalBasis_iff c).mp hc r s hrs)

/-! ### 4. Canonical form of codimension-one subalgebras -/

/-- Any codimension-one non-unital subalgebra `U` of a finite-dimensional perfect evolution algebra
of dimension at least `2` with natural basis `b` is spanned by `{b i | i ≠ p ∧ i ≠ q} ∪ {v}` for
distinct indices `p ≠ q` and a nonzero vector `v ∈ Submodule.span K {b p, b q}`. -/
theorem exists_span_diff_pair_union_singleton_of_finrank_add_one
    {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι)
    {U : NonUnitalSubalgebra K A} (hdim : Module.finrank K U + 1 = Fintype.card ι) :
    ∃ (p q : ι) (v : A), p ≠ q ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
      U.toSubmodule = Submodule.span K ((b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v}) := by
  classical
  obtain ⟨σ, c, hc, hdiag, hoff⟩ :=
    exists_pivot_isNaturalBasis_subalgebra_of_isPerfect b hb hperf U
  let pivSet : Finset ι := Finset.univ.map σ
  have hpiv_card : pivSet.card = Module.finrank K U := by
    simp [pivSet]
  have hsdiff_card : (Finset.univ \ pivSet).card = 1 := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hpiv_card, ← hdim]
    omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hq_not_piv : ∀ r : Fin (Module.finrank K U), σ r ≠ q := fun r hEq ↦ by
    have hq_mem : q ∈ Finset.univ \ pivSet := hq_eq ▸ Finset.mem_singleton_self q
    exact (Finset.mem_sdiff.mp hq_mem).2 (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hEq⟩)
  have hi_cases : ∀ i : ι, i = q ∨ ∃ r : Fin (Module.finrank K U), σ r = i := fun i ↦ by
    by_cases hi : i ∈ pivSet
    · rcases Finset.mem_map.mp hi with ⟨r, _, hr⟩
      exact Or.inr ⟨r, hr⟩
    · have hi_sdiff : i ∈ Finset.univ \ pivSet := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hq_eq, Finset.mem_singleton] at hi_sdiff
      exact Or.inl hi_sdiff
  have hc_decomp : ∀ r : Fin (Module.finrank K U),
      (c r : A) = b (σ r) + b.repr (c r : A) q • b q := fun r ↦ by
    apply b.repr.injective
    ext i
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hi_cases i with rfl | ⟨s, rfl⟩
    · rw [Finsupp.single_eq_of_ne' (hq_not_piv r), Finsupp.single_eq_same, mul_one, zero_add]
    · rw [Finsupp.single_eq_of_ne (hq_not_piv s), mul_zero, add_zero]
      by_cases hsr : s = r
      · subst hsr
        rw [hdiag s, Finsupp.single_eq_same]
      · rw [hoff r s hsr, Finsupp.single_eq_of_ne (σ.injective.ne hsr)]
  have hq_orthog : ∀ r s : Fin (Module.finrank K U), r ≠ s →
      b.repr (c r : A) q = 0 ∨ b.repr (c s : A) q = 0 := fun r s hrs ↦ by
    have hmul0 : (c r : A) * (c s : A) = 0 :=
      congrArg (Subtype.val : U → A) ((isNaturalBasis_iff c).mp hc r s hrs)
    exact disjoint_support_iff.mp ((mul_eq_zero_iff_disjoint_support b hb hperf).mp hmul0) q
  have hm_pos : 0 < Module.finrank K U := by omega
  have hex_r₀ : ∃ r₀ : Fin (Module.finrank K U),
      ∀ r : Fin (Module.finrank K U), r ≠ r₀ → b.repr (c r : A) q = 0 := by
    by_cases hex : ∃ r₀ : Fin (Module.finrank K U), b.repr (c r₀ : A) q ≠ 0
    · obtain ⟨r₀, hr₀⟩ := hex
      exact ⟨r₀, fun r hr ↦ (hq_orthog r r₀ hr).resolve_right hr₀⟩
    · push Not at hex
      exact ⟨⟨0, hm_pos⟩, fun r _ ↦ hex r⟩
  obtain ⟨r₀, hr₀_zero⟩ := hex_r₀
  have hc_other : ∀ r : Fin (Module.finrank K U), r ≠ r₀ → (c r : A) = b (σ r) := fun r hr ↦ by
    rw [hc_decomp r, hr₀_zero r hr, zero_smul, add_zero]
  let p : ι := σ r₀
  let v : A := (c r₀ : A)
  have hpq : p ≠ q := hq_not_piv r₀
  have hv_span : v ∈ Submodule.span K {b p, b q} := by
    rw [show v = b p + b.repr (c r₀ : A) q • b q from hc_decomp r₀]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := hdiag r₀
    rw [show (c r₀ : A) = 0 from hv0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hset : (b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v} =
      Set.range (fun r : Fin (Module.finrank K U) ↦ (c r : A)) := by
    ext x
    simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Set.mem_range]
    constructor
    · rintro (⟨i, ⟨hip, hiq⟩, rfl⟩ | rfl)
      · rcases hi_cases i with rfl | ⟨r, rfl⟩
        · exact (hiq rfl).elim
        · have hrr₀ : r ≠ r₀ := fun hEq ↦ hip (congrArg σ hEq)
          exact ⟨r, hc_other r hrr₀⟩
      · exact ⟨r₀, rfl⟩
    · rintro ⟨r, rfl⟩
      by_cases hrr₀ : r = r₀
      · subst hrr₀
        exact Or.inr rfl
      · exact Or.inl ⟨σ r, ⟨σ.injective.ne hrr₀, hq_not_piv r⟩, (hc_other r hrr₀).symm⟩
  refine ⟨p, q, v, hpq, hv_span, hv_ne, ?_⟩
  rw [hset]
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · let ιU : U →ₙₐ[K] A := NonUnitalSubalgebraClass.subtype U
    have hu : x = ∑ r : Fin (Module.finrank K U), c.repr ⟨x, hx⟩ r • (c r : A) := by
      have h := congrArg ιU (c.sum_repr ⟨x, hx⟩).symm
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    rw [hu]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩
    exact (c r).2

/-- Linearly ordered version of `exists_span_diff_pair_union_singleton_of_finrank_add_one`: when the
natural basis index type `ι` carries a linear order, the pair `(p, q)` may be chosen with
`p < q`. -/
theorem exists_lt_span_diff_pair_union_singleton_of_finrank_add_one
    {ι K A : Type*} [Fintype ι] [LinearOrder ι] [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι)
    {U : NonUnitalSubalgebra K A} (hdim : Module.finrank K U + 1 = Fintype.card ι) :
    ∃ (p q : ι) (v : A), p < q ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
      U.toSubmodule = Submodule.span K ((b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v}) := by
  obtain ⟨p, q, v, hpq, hv_span, hv_ne, hU⟩ :=
    exists_span_diff_pair_union_singleton_of_finrank_add_one b hb hperf hcard hdim
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ⟨p, q, v, hlt, hv_span, hv_ne, hU⟩
  · refine ⟨q, p, v, hgt, ?_, hv_ne, ?_⟩
    · rwa [Set.pair_comm]
    · have hset : {i : ι | i ≠ q ∧ i ≠ p} = {i : ι | i ≠ p ∧ i ≠ q} := by
        ext i; exact and_comm
      rwa [hset]

/-- Any nonzero codimension-one non-unital subalgebra `U` of a finite-dimensional perfect evolution
algebra with natural basis `b` is spanned by `{b i | i ≠ p ∧ i ≠ q} ∪ {v}` for distinct indices
`p ≠ q` and a nonzero vector `v ∈ Submodule.span K {b p, b q}` (with no ambient dimension
hypothesis). -/
theorem exists_span_diff_pair_union_singleton_of_ne_bot
    {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) {U : NonUnitalSubalgebra K A}
    (hU0 : U ≠ ⊥) (hdim : Module.finrank K U + 1 = Fintype.card ι) :
    ∃ (p q : ι) (v : A), p ≠ q ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
      U.toSubmodule = Submodule.span K ((b '' {i : ι | i ≠ p ∧ i ≠ q}) ∪ {v}) := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have hsub_ne : U.toSubmodule ≠ ⊥ := fun h ↦
    hU0 (NonUnitalSubalgebra.toSubmodule_injective
      (h.trans NonUnitalAlgebra.toSubmodule_bot.symm))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
  have hpos : 1 ≤ Module.finrank K U := by
    rw [← U.toSubmoduleEquiv.finrank_eq, ← finrank_span_singleton (K := K) hu0]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem u _).mpr hu)
  exact exists_span_diff_pair_union_singleton_of_finrank_add_one b hb hperf (by omega) hdim

/-- Disproof of the `n = 1`, `U = ⊥` edge case of Equation (2) on `OfMatrix (diagMatrix (Fin 1) ℚ)`:
the algebra is perfect and `⊥` has codimension one (`finrank ℚ ⊥ + 1 = card (Fin 1)`), yet no
distinct pair of indices `p ≠ q` in `Fin 1` exists. -/
theorem not_exists_codimOne_pair_dim_one_rat :
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix (diagMatrix (Fin 1) ℚ)) ∧
      Module.finrank ℚ
          (⊥ : NonUnitalSubalgebra ℚ (OfMatrix (diagMatrix (Fin 1) ℚ))) + 1 =
        Fintype.card (Fin 1) ∧
      ¬ ∃ p q : Fin 1, p ≠ q := by
  let U : NonUnitalSubalgebra ℚ (OfMatrix (diagMatrix (Fin 1) ℚ)) := ⊥
  refine ⟨isPerfect_ofMatrix_diagMatrix, ?_, ?_⟩
  · rw [← U.toSubmoduleEquiv.finrank_eq, NonUnitalAlgebra.toSubmodule_bot, finrank_bot,
      Fintype.card_fin]
  · rintro ⟨p, q, hpq⟩
    exact hpq (Subsingleton.elim p q)

end Papers.arxiv_2503_07187
