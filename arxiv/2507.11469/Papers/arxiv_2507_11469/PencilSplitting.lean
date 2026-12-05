module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Harman, "The permutation dimension of
   the Klein 4-group", arXiv:2507.11469, https://arxiv.org/abs/2507.11469, DOI:
   https://doi.org/10.1007/s10468-026-10424-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11469.Duality
public import Papers.arxiv_2507_11469.IndecIrredundancy
public import TauCeti.RingTheory.KrullSchmidt.DirectSum
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Splitting and Kronecker Pencil Reduction for Indecomposable `k[V₄]`-Modules

This module establishes the first half of the classification of finite-dimensional indecomposable
`k[V₄]`-modules in characteristic `2` (Section 2.B, Theorem 2.2 `\label{thm:class}` of Henry Harman,
*"The permutation dimension of the Klein 4-group"*, `arXiv:2507.11469`):

1. `IsClassifiedIndec`: the 6-way classification predicate covering `k[G]`, `k`, `M_{2n+1}`,
   `W_{2n+1}`, `E_{f,n}`, and `E_{∞,n}` (`n ≥ 1`, `f` monic irreducible), together with transport
   along `k[G]`-linear equivalences and indecomposability.
2. Case 1 (`ab ≠ 0`): any indecomposable module not annihilated by `ab` is isomorphic to `k[G]`.
3. `kleinImageSpace` (`S = im(a) + im(b)`) and Case 2 (`ab = 0`, `S < K`): any indecomposable
   module annihilated by `ab` with strict inclusion `im(a) + im(b) < ker(a) ∩ ker(b)` is trivial.
4. Kronecker pencil operators `(V, S, A, B)` when `ab = 0` and `S = K`, Case 3a (`A` bijective
   yields `E_{f,n}` via PID structure theory and `AEval'`), and the duality reduction when
   `dim_k V < dim_k S`.

## Main declarations

- `Papers.arxiv_2507_11469.IsClassifiedIndec`,
  `Papers.arxiv_2507_11469.IsClassifiedIndec.of_linearEquiv`,
  `Papers.arxiv_2507_11469.IsClassifiedIndec.isIndecomposableModule`.
- `Papers.arxiv_2507_11469.regMod_equiv_of_ab_ne_zero`.
- `Papers.arxiv_2507_11469.kleinImageSpace`, `Papers.arxiv_2507_11469.mem_kleinImageSpace`,
  `Papers.arxiv_2507_11469.kleinImageSpace_le_kleinSocle`.
- `Papers.arxiv_2507_11469.trivialMod_equiv_of_image_lt_socle`.
- `Papers.arxiv_2507_11469.pencilA`, `Papers.arxiv_2507_11469.pencilB`,
  `Papers.arxiv_2507_11469.pencilA_inf_ker_pencilB`,
  `Papers.arxiv_2507_11469.pencilA_sup_range_pencilB`.
- `Papers.arxiv_2507_11469.ePolyMod_of_bijective_pencilA`,
  `Papers.arxiv_2507_11469.dualMod_pencil_of_finrank_lt`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.B, Theorem 2.2 (`thm:class`): Cases 1, 2,
  and 3a and the dual reduction of the Kronecker pencil classification.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped DirectSum MonoidAlgebra

section Helpers

/-- Any finite-dimensional `k[G]`-module is Noetherian over `k[G]`. -/
lemma isNoetherian_of_finiteDimensional {k G M : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] : IsNoetherian k[G] M :=
  isNoetherian_of_tower k (IsNoetherian.iff_fg.mpr inferInstance)

/-- Any finite-dimensional `k[G]`-module is Artinian over `k[G]`. -/
lemma isArtinian_of_finiteDimensional {k G M : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] : IsArtinian k[G] M :=
  let e : M ≃ₗ[k] (Fin (Module.finrank k M) → k) := (Module.finBasis k M).equivFun
  isArtinian_of_tower k ((LinearEquiv.isArtinian_iff e).mpr inferInstance)

/-- If `x ∉ S` for a `k`-subspace `S ≤ E`, there exists a linear functional vanishing on `S`
taking value `1` at `x`. -/
lemma exists_linearForm_vanishing_on {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (S : Submodule k E) {x : E} (hx : x ∉ S) :
    ∃ f : E →ₗ[k] k, (∀ s ∈ S, f s = 0) ∧ f x = 1 := by
  let xbar : E ⧸ S := S.mkQ x
  have hxbar : xbar ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let L : Submodule k (E ⧸ S) := Submodule.span k {xbar}
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  let xL : L := ⟨xbar, Submodule.mem_span_singleton_self xbar⟩
  let g : k →ₗ[k] L := LinearMap.toSpanSingleton k L xL
  have hg_bij : Function.Bijective g := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have h' := congrArg (fun z : L ↦ (z : E ⧸ S)) h
      simp only [g, LinearMap.toSpanSingleton_apply, SetLike.val_smul, xL] at h'
      rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h'
      exact sub_eq_zero.mp (h'.resolve_right hxbar)
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨c, Subtype.ext hc⟩
  let eL : L ≃ₗ[k] k := (LinearEquiv.ofBijective g hg_bij).symm
  let f : E →ₗ[k] k := eL.toLinearMap ∘ₗ L.projectionOnto C hLC ∘ₗ S.mkQ
  refine ⟨f, fun s hs ↦ ?_, ?_⟩
  · simp [f, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs]
  · have hproj : L.projectionOnto C hLC xbar = xL :=
      Submodule.projectionOnto_apply_of_mem_left hLC (Submodule.mem_span_singleton_self xbar)
    have hxL : eL xL = 1 := by
      apply eL.symm.injective
      rw [eL.symm_apply_apply]
      simp [eL, g]
    change eL (L.projectionOnto C hLC xbar) = 1
    rw [hproj, hxL]

end Helpers

section ClassificationPredicate

/-- A `k[G]`-module satisfies `IsClassifiedIndec` if it is isomorphic to one of the standard
indecomposable representatives `k[G]`, `k`, `M_{2n+1}`, `W_{2n+1}`, `E_{f,n}`, or `E_{∞,n}`. -/
def IsClassifiedIndec (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] RegMod k G) ∨
  Nonempty (M ≃ₗ[k[G]] TrivialMod k G) ∨
  (∃ n : ℕ, 1 ≤ n ∧ Nonempty (M ≃ₗ[k[G]] MMod k hσ hτ hστ n)) ∨
  (∃ n : ℕ, 1 ≤ n ∧ Nonempty (M ≃ₗ[k[G]] WMod k hσ hτ hστ n)) ∨
  (∃ f : k[X], f.Monic ∧ Irreducible f ∧
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty (M ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n)) ∨
  (∃ n : ℕ, 1 ≤ n ∧ Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ n))

lemma IsClassifiedIndec.of_linearEquiv {k : Type*} {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {M N : Type*} [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N]
    (e : M ≃ₗ[k[G]] N) (hM : IsClassifiedIndec k hσ hτ hστ M) :
    IsClassifiedIndec k hσ hτ hστ N := by
  rcases hM with h | h | ⟨n, hn, ⟨h⟩⟩ | ⟨n, hn, ⟨h⟩⟩ | ⟨f, hf, hfi, n, hn, ⟨h⟩⟩ |
      ⟨n, hn, ⟨h⟩⟩
  · obtain ⟨h⟩ := h
    exact Or.inl ⟨e.symm.trans h⟩
  · obtain ⟨h⟩ := h
    exact Or.inr (Or.inl ⟨e.symm.trans h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans h⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans h⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, hfi, n, hn, ⟨e.symm.trans h⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn, ⟨e.symm.trans h⟩⟩))))

/-- Every module appearing in the classification list is indecomposable. -/
theorem IsClassifiedIndec.isIndecomposableModule {k : Type*} {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {M : Type*} [AddCommGroup M] [Module k[G] M]
    (hM : IsClassifiedIndec k hσ hτ hστ M) :
    TauCeti.IsIndecomposableModule k[G] M := by
  rcases hM with h | h | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨f, _, hfi, n, hn, ⟨e⟩⟩ |
      ⟨n, hn, ⟨e⟩⟩
  · obtain ⟨e⟩ := h
    exact (regMod_indecomposable k G).of_linearEquiv e.symm
  · obtain ⟨e⟩ := h
    exact (trivialMod_indecomposable k G).of_linearEquiv e.symm
  · exact (mMod_indecomposable k hσ hτ hστ hn).of_linearEquiv e.symm
  · exact (wMod_indecomposable k hσ hτ hστ hn).of_linearEquiv e.symm
  · exact (ePolyMod_indecomposable k hσ hτ hστ hfi hn).of_linearEquiv e.symm
  · exact (eInfMod_indecomposable k hσ hτ hστ hn).of_linearEquiv e.symm

end ClassificationPredicate

section CaseOne

/-- **Case 1 (`ab ≠ 0`)**: an indecomposable `k[G]`-module on which `ab` acts nontrivially is
isomorphic to the regular module `k[G]`. -/
theorem regMod_equiv_of_ab_ne_zero {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k[G] M] (hM : TauCeti.IsIndecomposableModule k[G] M)
    (hm : ∃ m : M, (aGen k σ * bGen k τ) • m ≠ 0) :
    Nonempty (M ≃ₗ[k[G]] RegMod k G) := by
  obtain ⟨m, hm0⟩ := hm
  let ι : RegMod k G →ₗ[k[G]] M := LinearMap.toSpanSingleton k[G] M m
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    have hle : Ideal.span {aGen k σ * bGen k τ} ≤ LinearMap.ker ι :=
      klein_socle_le_of_ne_zero k hσ hτ hστ hker
    have hab_mem : aGen k σ * bGen k τ ∈ LinearMap.ker ι :=
      hle (Ideal.subset_span (Set.mem_singleton _))
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hab_mem
    exact hm0 hab_mem
  have hinj_self : Module.Injective k[G] (RegMod k G) := klein_moduleInjective_self k
  obtain ⟨r, hr⟩ := Module.Injective.extension_property k[G] (RegMod k G) (RegMod k G) M
    ι hinj LinearMap.id
  have hbij_comp : Function.Bijective (r ∘ₗ ι) := by
    rw [hr]
    exact Function.bijective_id
  have hbij : Function.Bijective ι := hM.bijective_of_bijective_comp hbij_comp
  exact ⟨(LinearEquiv.ofBijective ι hbij).symm⟩

end CaseOne

section ImageAndSocle

/-- The `k`-subspace `im(a) + im(b)` of a `k[G]`-module `M`. -/
noncomputable def kleinImageSpace (k : Type*) {G : Type*} [Field k] [Group G] (σ τ : G)
    (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    Submodule k M :=
  LinearMap.range (aActionMap k σ M) ⊔ LinearMap.range (bActionMap k τ M)

@[simp]
lemma mem_kleinImageSpace {k : Type*} {G : Type*} [Field k] [Group G] {σ τ : G}
    {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (x : M) :
    x ∈ kleinImageSpace k σ τ M ↔ ∃ u v : M, aGen k σ • u + bGen k τ • v = x := by
  rw [kleinImageSpace, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨aGen k σ • u, ⟨u, rfl⟩, bGen k τ • v, ⟨v, rfl⟩, rfl⟩

/-- When `ab • M = 0`, `im(a) + im(b) ≤ ker(a) ∩ ker(b)`. -/
lemma kleinImageSpace_le_kleinSocle {k : Type*} {G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0) :
    kleinImageSpace k σ τ M ≤ kleinSocle k σ τ M := by
  intro x hx
  obtain ⟨u, v, rfl⟩ := (mem_kleinImageSpace x).mp hx
  rw [mem_kleinSocle]
  constructor
  · rw [smul_add, ← mul_smul, aGen_sq, zero_smul, zero_add, ← mul_smul, hab v]
  · rw [smul_add, ← mul_smul, ← aGen_mul_bGen_comm, hab u, zero_add, ← mul_smul, bGen_sq,
      zero_smul]

end ImageAndSocle

section CaseTwo

/-- **Case 2 (`ab = 0` and `im(a) + im(b) < ker(a) ∩ ker(b)`)**: such an indecomposable module
is isomorphic to the trivial module `k`. -/
theorem trivialMod_equiv_of_image_lt_socle {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : TauCeti.IsIndecomposableModule k[G] M)
    (hlt : kleinImageSpace k σ τ M < kleinSocle k σ τ M) :
    Nonempty (M ≃ₗ[k[G]] TrivialMod k G) := by
  obtain ⟨x, hxK, hxS⟩ := IsConcreteLE.exists_of_lt hlt
  rw [mem_kleinSocle] at hxK
  obtain ⟨f, hfS, hfx⟩ := exists_linearForm_vanishing_on (kleinImageSpace k σ τ M) hxS
  let eT := trivialModEquiv k G
  let ι₀ : TrivialMod k G →ₗ[k] M := LinearMap.toSpanSingleton k M x ∘ₗ eT.toLinearMap
  let ι : TrivialMod k G →ₗ[k[G]] M :=
    linearMapKG_of_aGen_bGen k hσ hτ hστ ι₀
      (fun t ↦ by simp [ι₀, trivialMod_aGen_smul, smul_algebra_smul_comm, hxK.1])
      (fun t ↦ by simp [ι₀, trivialMod_bGen_smul, smul_algebra_smul_comm, hxK.2])
  let r₀ : M →ₗ[k] TrivialMod k G := eT.symm.toLinearMap ∘ₗ f
  let r : M →ₗ[k[G]] TrivialMod k G :=
    linearMapKG_of_aGen_bGen k hσ hτ hστ r₀
      (fun m ↦ by
        have hmem : aGen k σ • m ∈ kleinImageSpace k σ τ M :=
          (mem_kleinImageSpace _).mpr ⟨m, 0, by simp⟩
        simp [r₀, hfS _ hmem, trivialMod_aGen_smul])
      (fun m ↦ by
        have hmem : bGen k τ • m ∈ kleinImageSpace k σ τ M :=
          (mem_kleinImageSpace _).mpr ⟨0, m, by simp⟩
        simp [r₀, hfS _ hmem, trivialMod_bGen_smul])
  have hcomp : r ∘ₗ ι = LinearMap.id := by
    apply LinearMap.ext
    intro t
    simp only [LinearMap.comp_apply, LinearMap.id_apply, r, ι, linearMapKG_of_aGen_bGen_apply,
      r₀, ι₀, LinearEquiv.coe_coe, LinearMap.toSpanSingleton_apply]
    rw [map_smul, hfx, smul_eq_mul, mul_one, eT.symm_apply_apply]
  have hbij_comp : Function.Bijective (r ∘ₗ ι) := by
    rw [hcomp]
    exact Function.bijective_id
  have hnt : Nontrivial (TrivialMod k G) :=
    ⟨⟨eT.symm 1, 0, fun h ↦ one_ne_zero ((eT.symm.injective (h.trans (map_zero _).symm)))⟩⟩
  have hbij : Function.Bijective ι := hM.bijective_of_bijective_comp hbij_comp
  exact ⟨(LinearEquiv.ofBijective ι hbij).symm⟩

end CaseTwo

section PencilOperators

/-- The restriction `A : V →ₗ[k] S` of `aGen k σ • ·` when `V` complements `S = im(a) + im(b)`. -/
noncomputable def pencilA (k : Type*) {G : Type*} [Field k] [Group G] (σ τ : G)
    (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {V : Submodule k M} (_hVS : IsCompl V (kleinImageSpace k σ τ M)) :
    V →ₗ[k] kleinImageSpace k σ τ M where
  toFun v := ⟨aGen k σ • v.1, (mem_kleinImageSpace _).mpr ⟨v.1, 0, by simp⟩⟩
  map_add' u v := Subtype.ext (smul_add _ _ _)
  map_smul' c v := Subtype.ext (smul_algebra_smul_comm c (aGen k σ) v.1)

/-- The restriction `B : V →ₗ[k] S` of `bGen k τ • ·` when `V` complements `S = im(a) + im(b)`. -/
noncomputable def pencilB (k : Type*) {G : Type*} [Field k] [Group G] (σ τ : G)
    (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {V : Submodule k M} (_hVS : IsCompl V (kleinImageSpace k σ τ M)) :
    V →ₗ[k] kleinImageSpace k σ τ M where
  toFun v := ⟨bGen k τ • v.1, (mem_kleinImageSpace _).mpr ⟨0, v.1, by simp⟩⟩
  map_add' u v := Subtype.ext (smul_add _ _ _)
  map_smul' c v := Subtype.ext (smul_algebra_smul_comm c (bGen k τ) v.1)

variable {k G : Type*} [Field k] [Group G] {σ τ : G}
  {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

@[simp]
lemma pencilA_apply {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M)) (v : V) :
    ((pencilA k σ τ M hVS v : kleinImageSpace k σ τ M) : M) = aGen k σ • v.1 := rfl

@[simp]
lemma pencilB_apply {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M)) (v : V) :
    ((pencilB k σ τ M hVS v : kleinImageSpace k σ τ M) : M) = bGen k τ • v.1 := rfl

/-- When `im(a) + im(b) = ker(a) ∩ ker(b)`, `ker A ∩ ker B = ⊥`. -/
lemma pencilA_inf_ker_pencilB {V : Submodule k M}
    (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M) :
    LinearMap.ker (pencilA k σ τ M hVS) ⊓ LinearMap.ker (pencilB k σ τ M hVS) = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨hvA, hvB⟩
  have hvA' : aGen k σ • v.1 = 0 := congrArg Subtype.val hvA
  have hvB' : bGen k τ • v.1 = 0 := congrArg Subtype.val hvB
  have hvS : v.1 ∈ kleinImageSpace k σ τ M := by
    rw [hSK, mem_kleinSocle]
    exact ⟨hvA', hvB'⟩
  have hv0 : v.1 = 0 := hVS.disjoint.le_bot ⟨v.2, hvS⟩
  exact Subtype.ext hv0

/-- When `im(a) + im(b) = ker(a) ∩ ker(b)`, `range A ⊔ range B = ⊤`. -/
lemma pencilA_sup_range_pencilB {V : Submodule k M}
    (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M) :
    LinearMap.range (pencilA k σ τ M hVS) ⊔ LinearMap.range (pencilB k σ τ M hVS) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨s, hs⟩ _
  obtain ⟨u, w, huw⟩ := (mem_kleinImageSpace s).mp hs
  let eVS := Submodule.prodEquivOfIsCompl V (kleinImageSpace k σ τ M) hVS
  obtain ⟨⟨uV, uS⟩, hu_eq⟩ := eVS.surjective u
  obtain ⟨⟨wV, wS⟩, hw_eq⟩ := eVS.surjective w
  have huS : uS.1 ∈ kleinSocle k σ τ M := hSK ▸ uS.2
  have hwS : wS.1 ∈ kleinSocle k σ τ M := hSK ▸ wS.2
  have ha_u : aGen k σ • u = aGen k σ • uV.1 := by
    rw [← hu_eq, Submodule.coe_prodEquivOfIsCompl', smul_add,
      ((mem_kleinSocle σ τ _).mp huS).1, add_zero]
  have hb_w : bGen k τ • w = bGen k τ • wV.1 := by
    rw [← hw_eq, Submodule.coe_prodEquivOfIsCompl', smul_add,
      ((mem_kleinSocle σ τ _).mp hwS).2, add_zero]
  have hsum : pencilA k σ τ M hVS uV + pencilB k σ τ M hVS wV = ⟨s, hs⟩ := by
    apply Subtype.ext
    change aGen k σ • uV.1 + bGen k τ • wV.1 = s
    rw [← ha_u, ← hb_w, huw]
  rw [← hsum]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨uV, rfl⟩)
    (Submodule.mem_sup_right ⟨wV, rfl⟩)

/-- Action of `aGen k σ` across `V × S ≃ₗ[k] M` when `S = K`. -/
lemma pencil_aGen_smul {V : Submodule k M}
    (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (v : V) (s : kleinImageSpace k σ τ M) :
    aGen k σ • (v.1 + s.1) = (pencilA k σ τ M hVS v : M) := by
  have hs : s.1 ∈ kleinSocle k σ τ M := hSK ▸ s.2
  rw [smul_add, ((mem_kleinSocle σ τ _).mp hs).1, add_zero, pencilA_apply]

/-- Action of `bGen k τ` across `V × S ≃ₗ[k] M` when `S = K`. -/
lemma pencil_bGen_smul {V : Submodule k M}
    (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (v : V) (s : kleinImageSpace k σ τ M) :
    bGen k τ • (v.1 + s.1) = (pencilB k σ τ M hVS v : M) := by
  have hs : s.1 ∈ kleinSocle k σ τ M := hSK ▸ s.2
  rw [smul_add, ((mem_kleinSocle σ τ _).mp hs).2, add_zero, pencilB_apply]

end PencilOperators

section CaseThreeA

private noncomputable def directSumFilterEquiv {R : Type*} [Semiring R] {ι : Type*}
    [DecidableEq ι] {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (P : ι → Prop) [DecidablePred P] (hsub : ∀ i, ¬ P i → Subsingleton (N i)) :
    (⨁ i : ι, N i) ≃ₗ[R] (⨁ i : {i : ι // P i}, N i.1) :=
  let toF : (⨁ i : ι, N i) →ₗ[R] (⨁ i : {i : ι // P i}, N i.1) :=
    DirectSum.toModule R ι _ fun i ↦
      if h : P i then DirectSum.lof R {i : ι // P i} (fun i ↦ N i.1) ⟨i, h⟩ else 0
  let invF : (⨁ i : {i : ι // P i}, N i.1) →ₗ[R] (⨁ i : ι, N i) :=
    DirectSum.toModule R {i : ι // P i} _ fun i ↦ DirectSum.lof R ι N i.1
  LinearEquiv.ofLinearMap toF invF
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, DirectSum.toModule_lof]
      split_ifs with h
      · rfl
      · exact False.elim (h i.2))
    (by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro y
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, DirectSum.toModule_lof]
      split_ifs with h
      · rw [DirectSum.toModule_lof]
      · have : Subsingleton (N i) := hsub i h
        rw [Subsingleton.elim y 0]
        simp)

private noncomputable def directSumProdEquiv {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {N₁ N₂ : ι → Type*} [∀ i, AddCommMonoid (N₁ i)] [∀ i, Module R (N₁ i)]
    [∀ i, AddCommMonoid (N₂ i)] [∀ i, Module R (N₂ i)] :
    ((⨁ i : ι, N₁ i) × (⨁ i : ι, N₂ i)) ≃ₗ[R] (⨁ i : ι, N₁ i × N₂ i) :=
  let toF : ((⨁ i : ι, N₁ i) × (⨁ i : ι, N₂ i)) →ₗ[R] (⨁ i : ι, N₁ i × N₂ i) :=
    LinearMap.coprod
      (DirectSum.toModule R ι _ fun i ↦
        (DirectSum.lof R ι (fun i ↦ N₁ i × N₂ i) i).comp (LinearMap.inl R (N₁ i) (N₂ i)))
      (DirectSum.toModule R ι _ fun i ↦
        (DirectSum.lof R ι (fun i ↦ N₁ i × N₂ i) i).comp (LinearMap.inr R (N₁ i) (N₂ i)))
  let invF : (⨁ i : ι, N₁ i × N₂ i) →ₗ[R] ((⨁ i : ι, N₁ i) × (⨁ i : ι, N₂ i)) :=
    LinearMap.prod
      (DirectSum.toModule R ι _ fun i ↦
        (DirectSum.lof R ι N₁ i).comp (LinearMap.fst R (N₁ i) (N₂ i)))
      (DirectSum.toModule R ι _ fun i ↦
        (DirectSum.lof R ι N₂ i).comp (LinearMap.snd R (N₁ i) (N₂ i)))
  { toFun := toF
    invFun := invF
    map_add' := toF.map_add
    map_smul' := toF.map_smul
    left_inv := fun ⟨x, y⟩ ↦ by
      have h1 : (invF ∘ₗ toF) ∘ₗ LinearMap.inl R (⨁ i, N₁ i) (⨁ i, N₂ i) =
          LinearMap.inl R (⨁ i, N₁ i) (⨁ i, N₂ i) := by
        apply DirectSum.linearMap_ext
        intro i
        apply LinearMap.ext
        intro a
        simp [toF, invF]
      have h2 : (invF ∘ₗ toF) ∘ₗ LinearMap.inr R (⨁ i, N₁ i) (⨁ i, N₂ i) =
          LinearMap.inr R (⨁ i, N₁ i) (⨁ i, N₂ i) := by
        apply DirectSum.linearMap_ext
        intro i
        apply LinearMap.ext
        intro b
        simp [toF, invF]
      have hxy : (x, y) =
          LinearMap.inl R (⨁ i, N₁ i) (⨁ i, N₂ i) x +
          LinearMap.inr R (⨁ i, N₁ i) (⨁ i, N₂ i) y := by
        ext <;> simp
      change (invF ∘ₗ toF) (x, y) = (x, y)
      conv_lhs => rw [hxy, map_add]
      have hx := LinearMap.congr_fun h1 x
      have hy := LinearMap.congr_fun h2 y
      simp only [LinearMap.comp_apply] at hx hy ⊢
      rw [hx, hy, ← hxy]
    right_inv := fun z ↦ by
      change (toF ∘ₗ invF) z = z
      have hr : toF ∘ₗ invF = LinearMap.id := by
        apply DirectSum.linearMap_ext
        intro i
        apply LinearMap.ext
        rintro ⟨a, b⟩
        simp [toF, invF, ← map_add]
      rw [hr, LinearMap.id_apply] }

private lemma directSumProdEquiv_lof_inl {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {N₁ N₂ : ι → Type*} [∀ i, AddCommMonoid (N₁ i)] [∀ i, Module R (N₁ i)]
    [∀ i, AddCommMonoid (N₂ i)] [∀ i, Module R (N₂ i)] (i : ι) (a : N₁ i) :
    (directSumProdEquiv : ((⨁ j, N₁ j) × (⨁ j, N₂ j)) ≃ₗ[R] (⨁ j, N₁ j × N₂ j))
      (DirectSum.lof R ι N₁ i a, 0) =
      DirectSum.lof R ι (fun j ↦ N₁ j × N₂ j) i (a, 0) := by
  simp [directSumProdEquiv]

private lemma directSumProdEquiv_lof_inr {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    {N₁ N₂ : ι → Type*} [∀ i, AddCommMonoid (N₁ i)] [∀ i, Module R (N₁ i)]
    [∀ i, AddCommMonoid (N₂ i)] [∀ i, Module R (N₂ i)] (i : ι) (b : N₂ i) :
    (directSumProdEquiv : ((⨁ j, N₁ j) × (⨁ j, N₂ j)) ≃ₗ[R] (⨁ j, N₁ j × N₂ j))
      (0, DirectSum.lof R ι N₂ i b) =
      DirectSum.lof R ι (fun j ↦ N₁ j × N₂ j) i (0, b) := by
  simp [directSumProdEquiv]

/-- **Case 3a (`A` bijective)**: if `ab = 0`, `S = K`, and `A : V →ₗ[k] S` is bijective, then
`M` is isomorphic to `E_{f,n}` for a monic irreducible `f ∈ k[X]` and `n ≥ 1`. -/
theorem ePolyMod_of_bijective_pencilA {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (hA : Function.Bijective (pencilA k σ τ M hVS)) :
    ∃ f : k[X], f.Monic ∧ Irreducible f ∧
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (M ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  classical
  let S := kleinImageSpace k σ τ M
  let eA : V ≃ₗ[k] S := LinearEquiv.ofBijective (pencilA k σ τ M hVS) hA
  let T : V →ₗ[k] V := eA.symm.toLinearMap ∘ₗ pencilB k σ τ M hVS
  have htor : Module.IsTorsion k[X] (Module.AEval' T) := by
    intro x
    have hint : IsIntegral k T := (Algebra.IsIntegral.of_finite k (Module.End k V)).isIntegral T
    obtain ⟨p, hp_monic, hp_eval⟩ := hint
    refine ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp_monic.ne_zero⟩, ?_⟩
    apply (Module.AEval'.of T).symm.injective
    change (Module.AEval'.of T).symm (p • x) = _
    rw [Module.AEval.of_symm_smul, Polynomial.aeval_def, hp_eval, zero_smul, map_zero]
  obtain ⟨ι, hι_fin, p, hp_irr, e, ⟨hds⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := k[X]) (M := Module.AEval' T) htor
  let ι' := {i : ι // 0 < e i}
  let f : ι' → k[X] := fun i ↦ _root_.normalize (p i.1)
  have hf_monic : ∀ i : ι', (f i).Monic := fun i ↦
    monic_normalize (hp_irr i.1).ne_zero
  have hf_irr : ∀ i : ι', Irreducible (f i) := fun i ↦
    (Associated.irreducible_iff (normalize_associated (p i.1))).mpr (hp_irr i.1)
  have hsub_zero : ∀ i : ι, ¬ (0 < e i) → Subsingleton (k[X] ⧸ (k[X] ∙ p i ^ e i)) := by
    intro i hi
    have he0 : e i = 0 := Nat.eq_zero_of_not_pos hi
    rw [he0, pow_zero]
    exact Submodule.Quotient.subsingleton_iff.mpr
      (Submodule.eq_top_iff'.mpr fun q ↦ Submodule.mem_span_singleton.mpr ⟨q, by simp⟩)
  let e_filt : (⨁ i : ι, k[X] ⧸ (k[X] ∙ p i ^ e i)) ≃ₗ[k[X]]
      (⨁ i : ι', k[X] ⧸ (k[X] ∙ p i.1 ^ e i.1)) :=
    directSumFilterEquiv (fun i ↦ 0 < e i) hsub_zero
  have hspan_eq : ∀ i : ι', (k[X] ∙ p i.1 ^ e i.1) = (k[X] ∙ f i ^ e i.1) := by
    intro i
    apply Ideal.span_singleton_eq_span_singleton.mpr
    obtain ⟨u, hu⟩ := (normalize_associated (p i.1)).symm
    refine ⟨u ^ e i.1, ?_⟩
    rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
  let e_norm : (⨁ i : ι', k[X] ⧸ (k[X] ∙ p i.1 ^ e i.1)) ≃ₗ[k[X]]
      (⨁ i : ι', k[X] ⧸ (k[X] ∙ f i ^ e i.1)) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ Submodule.quotEquivOfEq _ _ (hspan_eq i)
  let e_adj : (⨁ i : ι', k[X] ⧸ (k[X] ∙ f i ^ e i.1)) ≃ₗ[k]
      (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ Polynomial.quotientSpanEquivAdjoinRoot (f i ^ e i.1)
  let e_kX : Module.AEval' T ≃ₗ[k[X]] (⨁ i : ι', k[X] ⧸ (k[X] ∙ f i ^ e i.1)) :=
    hds.trans (e_filt.trans e_norm)
  let φ : V ≃ₗ[k] (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) :=
    (Module.AEval'.of T).trans ((e_kX.restrictScalars k).trans e_adj)
  let mulRoot : (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) →ₗ[k]
      (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) :=
    DirectSum.toModule k ι' _ fun i ↦
      (DirectSum.lof k ι' (fun j ↦ AdjoinRoot (f j ^ e j.1)) i).comp
        (LinearMap.mulLeft k (AdjoinRoot.root (f i ^ e i.1)))
  have hφ_T : ∀ v : V, φ (T v) = mulRoot (φ v) := by
    intro v
    have hX : e_kX (Module.AEval'.of T (T v)) =
        (Polynomial.X : k[X]) • e_kX (Module.AEval'.of T v) := by
      rw [← Module.AEval'.X_smul_of, map_smul]
    have he_adj_of : ∀ (i : ι') (y : k[X] ⧸ (k[X] ∙ f i ^ e i.1)),
        e_adj (DirectSum.of (fun j ↦ k[X] ⧸ (k[X] ∙ f j ^ e j.1)) i y) =
          DirectSum.of (fun j ↦ AdjoinRoot (f j ^ e j.1)) i
            (Polynomial.quotientSpanEquivAdjoinRoot (f i ^ e i.1) y) :=
      fun i y ↦ DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
    have hX' : e_adj ((Polynomial.X : k[X]) • e_kX (Module.AEval'.of T v)) =
        mulRoot (e_adj (e_kX (Module.AEval'.of T v))) := by
      let z := e_kX (Module.AEval'.of T v)
      change e_adj ((Polynomial.X : k[X]) • z) = mulRoot (e_adj z)
      induction z using DirectSum.induction_on with
      | zero => simp
      | of i y =>
        rw [← DirectSum.lof_eq_of k[X], ← map_smul, DirectSum.lof_eq_of, he_adj_of,
          DirectSum.lof_eq_of, he_adj_of,
          Polynomial.quotientSpanEquivAdjoinRoot_smul, AdjoinRoot.mk_X,
          ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
        simp [mulRoot]
      | add a b ha hb => rw [smul_add, map_add, map_add, map_add, ha, hb]
    simpa [φ, hX] using hX'
  let eVS : M ≃ₗ[k] (V × S) := (Submodule.prodEquivOfIsCompl V S hVS).symm
  let eVV : (V × S) ≃ₗ[k] (V × V) := (LinearEquiv.refl k V).prodCongr eA.symm
  let eDS : (V × V) ≃ₗ[k]
      ((⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1))) :=
    φ.prodCongr φ
  let eProd : ((⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1))) ≃ₗ[k]
      (⨁ i : ι', AdjoinRoot (f i ^ e i.1) × AdjoinRoot (f i ^ e i.1)) :=
    directSumProdEquiv
  let eRep : (⨁ i : ι', AdjoinRoot (f i ^ e i.1) × AdjoinRoot (f i ^ e i.1)) ≃ₗ[k]
      (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
    DFinsupp.mapRange.linearEquiv fun i ↦ (ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm
  let Ψk : M ≃ₗ[k] (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
    eVS.trans (eVV.trans (eDS.trans (eProd.trans eRep)))
  have ha_ePoly : ∀ (i : ι') (p : AdjoinRoot (f i ^ e i.1) × AdjoinRoot (f i ^ e i.1)),
      aGen k σ • ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm p) =
        (ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm (ePolyAOp k (f i) (e i.1) p) :=
    fun i p ↦ mkKleinRep_aGen_smul k hσ hτ hστ (ePolyAOp k (f i) (e i.1))
      (ePolyBOp k (f i) (e i.1)) (ePolyAOp_comp_ePolyAOp k (f i) (e i.1))
      (ePolyBOp_comp_ePolyBOp k (f i) (e i.1)) (ePolyAOp_comm_ePolyBOp k (f i) (e i.1)) p
  have hb_ePoly : ∀ (i : ι') (p : AdjoinRoot (f i ^ e i.1) × AdjoinRoot (f i ^ e i.1)),
      bGen k τ • ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm p) =
        (ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm (ePolyBOp k (f i) (e i.1) p) :=
    fun i p ↦ mkKleinRep_bGen_smul k hσ hτ hστ (ePolyAOp k (f i) (e i.1))
      (ePolyBOp k (f i) (e i.1)) (ePolyAOp_comp_ePolyAOp k (f i) (e i.1))
      (ePolyBOp_comp_ePolyBOp k (f i) (e i.1)) (ePolyAOp_comm_ePolyBOp k (f i) (e i.1)) p
  have h_eRep_eProd_lof_inl : ∀ (i : ι') (r : AdjoinRoot (f i ^ e i.1)),
      eRep (eProd (DirectSum.lof k ι' _ i r, 0)) =
        DirectSum.lof k ι' _ i
          ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm (r, 0)) :=
    fun i r ↦ by
      change eRep (directSumProdEquiv (DirectSum.lof k ι' _ i r, 0)) = _
      rw [directSumProdEquiv_lof_inl, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
  have h_eRep_eProd_lof_inr : ∀ (i : ι') (r : AdjoinRoot (f i ^ e i.1)),
      eRep (eProd (0, DirectSum.lof k ι' _ i r)) =
        DirectSum.lof k ι' _ i
          ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm (0, r)) :=
    fun i r ↦ by
      change eRep (directSumProdEquiv (0, DirectSum.lof k ι' _ i r)) = _
      rw [directSumProdEquiv_lof_inr, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
  have ha_dir : ∀ x y : ⨁ i : ι', AdjoinRoot (f i ^ e i.1),
      aGen k σ • eRep (eProd (x, y)) = eRep (eProd (0, x)) := by
    let L₁ : (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) →ₗ[k]
        (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
      aActionMap k σ _ ∘ₗ eRep.toLinearMap ∘ₗ eProd.toLinearMap
    let L₂ : (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) →ₗ[k]
        (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
      eRep.toLinearMap ∘ₗ eProd.toLinearMap ∘ₗ
        LinearMap.inr k _ _ ∘ₗ LinearMap.fst k _ _
    have hL₁ : L₁ ∘ₗ LinearMap.inl k _ _ = L₂ ∘ₗ LinearMap.inl k _ _ := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro r
      simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe,
        aActionMap_apply, LinearMap.fst_apply, LinearMap.inr_apply, h_eRep_eProd_lof_inl,
        h_eRep_eProd_lof_inr]
      rw [DirectSum.lof_eq_of, ← DirectSum.lof_eq_of k[G], ← map_smul,
        DirectSum.lof_eq_of, ha_ePoly, ePolyAOp_apply, DirectSum.lof_eq_of]
    have hL₂ : L₁ ∘ₗ LinearMap.inr k _ _ = L₂ ∘ₗ LinearMap.inr k _ _ := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro r
      simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
        aActionMap_apply, LinearMap.fst_apply, map_zero, h_eRep_eProd_lof_inr]
      rw [DirectSum.lof_eq_of, ← DirectSum.lof_eq_of k[G], ← map_smul,
        DirectSum.lof_eq_of, ha_ePoly, ePolyAOp_apply]
      change DirectSum.of (fun i ↦ EPolyMod k hσ hτ hστ (f i) (e i.1)) i
          ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm 0) = 0
      rw [map_zero, map_zero]
    intro x y
    have hxy : (x, y) = LinearMap.inl k _ _ x + LinearMap.inr k _ _ y := by ext <;> simp
    change L₁ (x, y) = L₂ (x, y)
    rw [hxy, map_add, map_add]
    have hx := LinearMap.congr_fun hL₁ x
    have hy := LinearMap.congr_fun hL₂ y
    simp only [LinearMap.comp_apply] at hx hy
    rw [hx, hy]
  have hb_dir : ∀ x y : ⨁ i : ι', AdjoinRoot (f i ^ e i.1),
      bGen k τ • eRep (eProd (x, y)) = eRep (eProd (0, mulRoot x)) := by
    let L₁ : (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) →ₗ[k]
        (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
      bActionMap k τ _ ∘ₗ eRep.toLinearMap ∘ₗ eProd.toLinearMap
    let L₂ : (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) × (⨁ i : ι', AdjoinRoot (f i ^ e i.1)) →ₗ[k]
        (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
      eRep.toLinearMap ∘ₗ eProd.toLinearMap ∘ₗ
        LinearMap.inr k _ _ ∘ₗ mulRoot ∘ₗ LinearMap.fst k _ _
    have hL₁ : L₁ ∘ₗ LinearMap.inl k _ _ = L₂ ∘ₗ LinearMap.inl k _ _ := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro r
      simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe,
        bActionMap_apply, LinearMap.fst_apply, LinearMap.inr_apply, h_eRep_eProd_lof_inl,
        mulRoot, DirectSum.toModule_lof, LinearMap.mulLeft_apply, h_eRep_eProd_lof_inr]
      rw [DirectSum.lof_eq_of, ← DirectSum.lof_eq_of k[G], ← map_smul,
        DirectSum.lof_eq_of, hb_ePoly, ePolyBOp_apply, DirectSum.lof_eq_of]
    have hL₂ : L₁ ∘ₗ LinearMap.inr k _ _ = L₂ ∘ₗ LinearMap.inr k _ _ := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro r
      simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
        bActionMap_apply, LinearMap.fst_apply, map_zero, h_eRep_eProd_lof_inr]
      rw [DirectSum.lof_eq_of, ← DirectSum.lof_eq_of k[G], ← map_smul,
        DirectSum.lof_eq_of, hb_ePoly, ePolyBOp_apply]
      dsimp only
      rw [mul_zero]
      change DirectSum.of (fun i ↦ EPolyMod k hσ hτ hστ (f i) (e i.1)) i
          ((ePolyModRep k hσ hτ hστ (f i) (e i.1)).asModuleEquiv.symm 0) = 0
      rw [map_zero, map_zero]
    intro x y
    have hxy : (x, y) = LinearMap.inl k _ _ x + LinearMap.inr k _ _ y := by ext <;> simp
    change L₁ (x, y) = L₂ (x, y)
    rw [hxy, map_add, map_add]
    have hx := LinearMap.congr_fun hL₁ x
    have hy := LinearMap.congr_fun hL₂ y
    simp only [LinearMap.comp_apply] at hx hy
    rw [hx, hy]
  have ha_step : ∀ m : M, Ψk (aGen k σ • m) = aGen k σ • Ψk m := by
    intro m
    obtain ⟨⟨v, s⟩, rfl⟩ := eVS.symm.surjective m
    have hsm : eVS.symm (v, s) = v.1 + s.1 := rfl
    rw [hsm, pencil_aGen_smul hVS hSK v s]
    have hm1 : eVS (pencilA k σ τ M hVS v : M) = (0, pencilA k σ τ M hVS v) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right V S hVS (pencilA k σ τ M hVS v)
    have hm2 : eVS (v.1 + s.1) = (v, s) := eVS.apply_symm_apply (v, s)
    simp only [Ψk, LinearEquiv.trans_apply, hm1, hm2, eVV, eDS, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, map_zero]
    have heA : eA.symm (pencilA k σ τ M hVS v) = v := eA.symm_apply_apply v
    rw [heA, ha_dir]
  have hb_step : ∀ m : M, Ψk (bGen k τ • m) = bGen k τ • Ψk m := by
    intro m
    obtain ⟨⟨v, s⟩, rfl⟩ := eVS.symm.surjective m
    have hsm : eVS.symm (v, s) = v.1 + s.1 := rfl
    rw [hsm, pencil_bGen_smul hVS hSK v s]
    have hm1 : eVS (pencilB k σ τ M hVS v : M) = (0, pencilB k σ τ M hVS v) :=
      Submodule.prodEquivOfIsCompl_symm_apply_right V S hVS (pencilB k σ τ M hVS v)
    have hm2 : eVS (v.1 + s.1) = (v, s) := eVS.apply_symm_apply (v, s)
    simp only [Ψk, LinearEquiv.trans_apply, hm1, hm2, eVV, eDS, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply, map_zero]
    have hT : eA.symm (pencilB k σ τ M hVS v) = T v := rfl
    rw [hT, hφ_T v, hb_dir]
  let Ψ : M →ₗ[k[G]] (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
    linearMapKG_of_aGen_bGen k hσ hτ hστ Ψk.toLinearMap ha_step hb_step
  have hΨ_bij : Function.Bijective Ψ := Ψk.bijective
  let eKG : M ≃ₗ[k[G]] (⨁ i : ι', EPolyMod k hσ hτ hστ (f i) (e i.1)) :=
    LinearEquiv.ofBijective Ψ hΨ_bij
  obtain ⟨i, ⟨hi⟩⟩ := hM.exists_nonempty_linearEquiv_of_directSum eKG
  exact ⟨f i, hf_monic i, hf_irr i, e i.1, i.2, ⟨hi⟩⟩

end CaseThreeA

section DualReduction

/-- If `ab • M = 0`, then `ab • M* = 0`. -/
lemma dualMod_ab_eq_zero {k G M : Type*} [Field k] [Group G] [IsKleinFour G] {σ τ : G}
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0) (q : DualMod k G M) :
    (aGen k σ * bGen k τ) • q = 0 := by
  apply (dualModEquiv k G M).injective
  ext m
  rw [mul_smul, dualMod_aGen_smul, dualMod_bGen_smul, ← mul_smul, ← aGen_mul_bGen_comm,
    hab m, map_zero, map_zero, LinearMap.zero_apply]

/-- If `ab • M = 0` and `im(a) + im(b) = ker(a) ∩ ker(b)` on `M`, the same equality holds on
`DualMod k G M`. -/
lemma dualMod_kleinImageSpace_eq_kleinSocle {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0)
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M) :
    kleinImageSpace k σ τ (DualMod k G M) = kleinSocle k σ τ (DualMod k G M) := by
  apply le_antisymm (kleinImageSpace_le_kleinSocle (dualMod_ab_eq_zero hab))
  intro q hq
  rw [mem_kleinSocle] at hq
  let φ : M →ₗ[k] k := dualModEquiv k G M q
  let Ψ : M →ₗ[k] M × M := LinearMap.prod (aActionMap k σ M) (bActionMap k τ M)
  have hker : LinearMap.ker Ψ ≤ LinearMap.ker φ := by
    intro m hm
    rw [LinearMap.mem_ker] at hm
    have hm' : aGen k σ • m = 0 ∧ bGen k τ • m = 0 := by
      simpa [Ψ] using hm
    have hmK : m ∈ kleinSocle k σ τ M := (mem_kleinSocle σ τ m).mpr hm'
    have hmS : m ∈ kleinImageSpace k σ τ M := hSK ▸ hmK
    obtain ⟨u, v, huv⟩ := (mem_kleinImageSpace m).mp hmS
    rw [LinearMap.mem_ker, ← huv]
    change (dualModEquiv k G M q) (aGen k σ • u + bGen k τ • v) = 0
    rw [map_add, ← dualMod_aGen_smul, ← dualMod_bGen_smul, hq.1, hq.2]
    simp
  let φbar : (M ⧸ LinearMap.ker Ψ) →ₗ[k] k := (LinearMap.ker Ψ).liftQ φ hker
  let ψ₀ : LinearMap.range Ψ →ₗ[k] k := φbar ∘ₗ Ψ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range Ψ)
  let ψ : (M × M) →ₗ[k] k := ψ₀ ∘ₗ (LinearMap.range Ψ).projectionOnto C hC
  have hψΨ : ∀ m : M, ψ (Ψ m) = φ m := by
    intro m
    have hproj : (LinearMap.range Ψ).projectionOnto C hC (Ψ m) = ⟨Ψ m, ⟨m, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hC ⟨m, rfl⟩
    have hquot : Ψ.quotKerEquivRange.symm ⟨Ψ m, ⟨m, rfl⟩⟩ = Submodule.Quotient.mk m := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [ψ, ψ₀, LinearMap.comp_apply, LinearEquiv.coe_coe, hproj, hquot]
    rfl
  let q₁ : DualMod k G M := (dualModEquiv k G M).symm (ψ ∘ₗ LinearMap.inl k M M)
  let q₂ : DualMod k G M := (dualModEquiv k G M).symm (ψ ∘ₗ LinearMap.inr k M M)
  refine (mem_kleinImageSpace q).mpr ⟨q₁, q₂, ?_⟩
  apply (dualModEquiv k G M).injective
  ext m
  rw [map_add, LinearMap.add_apply, dualMod_aGen_smul, dualMod_bGen_smul]
  simp only [q₁, q₂, LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.inl_apply,
    LinearMap.inr_apply]
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hψΨ m

/-- Under `V ⊕ S = M`, the dual socle `K(M*)` has dimension equal to `dim_k V`. -/
lemma dualMod_kleinSocle_finrank {k G M : Type*} [Field k] [Group G] [IsKleinFour G]
    {σ τ : G} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {V : Submodule k M}
    (hVS : IsCompl V (kleinImageSpace k σ τ M)) :
    Module.finrank k (kleinSocle k σ τ (DualMod k G M)) = Module.finrank k V := by
  let S := kleinImageSpace k σ τ M
  let e : kleinSocle k σ τ (DualMod k G M) ≃ₗ[k] Module.Dual k V :=
    { toFun := fun q ↦ (dualModEquiv k G M q.1).comp V.subtype
      invFun := fun g ↦
        ⟨(dualModEquiv k G M).symm (g.comp (V.projectionOnto S hVS)), by
          rw [mem_kleinSocle]
          constructor
          · apply (dualModEquiv k G M).injective
            ext m
            rw [dualMod_aGen_smul, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
              LinearMap.comp_apply]
            have hm : aGen k σ • m ∈ S := (mem_kleinImageSpace _).mpr ⟨m, 0, by simp⟩
            rw [(Submodule.projectionOnto_apply_eq_zero_iff hVS).mpr hm, map_zero]
          · apply (dualModEquiv k G M).injective
            ext m
            rw [dualMod_bGen_smul, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply,
              LinearMap.comp_apply]
            have hm : bGen k τ • m ∈ S := (mem_kleinImageSpace _).mpr ⟨0, m, by simp⟩
            rw [(Submodule.projectionOnto_apply_eq_zero_iff hVS).mpr hm, map_zero]⟩
      left_inv := fun q ↦ by
        apply Subtype.ext
        apply (dualModEquiv k G M).injective
        ext m
        simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        let eVS := Submodule.prodEquivOfIsCompl V S hVS
        obtain ⟨⟨v, s⟩, rfl⟩ := eVS.surjective m
        change dualModEquiv k G M q.1 (V.projectionOnto S hVS (v.1 + s.1) : M) =
          dualModEquiv k G M q.1 (v.1 + s.1)
        have hproj : V.projectionOnto S hVS (v.1 + s.1) = v := by
          rw [map_add, Submodule.projectionOnto_apply_left,
            (Submodule.projectionOnto_apply_eq_zero_iff hVS).mpr s.2, add_zero]
        have hs0 : dualModEquiv k G M q.1 s.1 = 0 := by
          obtain ⟨u, w, huw⟩ := (mem_kleinImageSpace s.1).mp s.2
          rw [← huw, map_add, ← dualMod_aGen_smul, ← dualMod_bGen_smul, q.2.1, q.2.2]
          simp
        rw [hproj, map_add, hs0, add_zero]
      right_inv := fun g ↦ by
        ext v
        simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [Submodule.projectionOnto_apply_left]
      map_add' := fun q₁ q₂ ↦ by ext v; simp
      map_smul' := fun c q ↦ by ext v; simp }
  exact e.finrank_eq.trans Subspace.dual_finrank_eq

/-- **Dual reduction for `dim_k V < dim_k S`**: if `ab = 0`, `S = K`, and `dim_k V < dim_k S`,
then on `DualMod k G M` we still have `ab = 0` and `S(M*) = K(M*)`, and for every complement
`V*` of `S(M*)`, `dim_k S(M*) = dim_k V < dim_k S = dim_k V*`, forcing `ker A(M*) ≠ ⊥`. -/
theorem dualMod_pencil_of_finrank_lt {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] [FiniteDimensional k M]
    (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (hlt : Module.finrank k V < Module.finrank k (kleinImageSpace k σ τ M))
    {Vstar : Submodule k (DualMod k G M)}
    (hVSstar : IsCompl Vstar (kleinImageSpace k σ τ (DualMod k G M))) :
    (∀ q : DualMod k G M, (aGen k σ * bGen k τ) • q = 0) ∧
    kleinImageSpace k σ τ (DualMod k G M) = kleinSocle k σ τ (DualMod k G M) ∧
    Module.finrank k (kleinImageSpace k σ τ (DualMod k G M)) = Module.finrank k V ∧
    Module.finrank k Vstar = Module.finrank k (kleinImageSpace k σ τ M) ∧
    LinearMap.ker (pencilA k σ τ (DualMod k G M) hVSstar) ≠ ⊥ := by
  have hab_star : ∀ q : DualMod k G M, (aGen k σ * bGen k τ) • q = 0 := dualMod_ab_eq_zero hab
  have hSK_star : kleinImageSpace k σ τ (DualMod k G M) = kleinSocle k σ τ (DualMod k G M) :=
    dualMod_kleinImageSpace_eq_kleinSocle hab hSK
  have hdim_soc : Module.finrank k (kleinSocle k σ τ (DualMod k G M)) = Module.finrank k V :=
    dualMod_kleinSocle_finrank hVS
  have hdim_Sstar :
      Module.finrank k (kleinImageSpace k σ τ (DualMod k G M)) = Module.finrank k V := by
    rwa [hSK_star]
  have hdim_M : Module.finrank k V + Module.finrank k (kleinImageSpace k σ τ M) =
      Module.finrank k M := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl V _ hVS).finrank_eq]
  have hdim_Mstar : Module.finrank k Vstar +
      Module.finrank k (kleinImageSpace k σ τ (DualMod k G M)) =
      Module.finrank k (DualMod k G M) := by
    rw [← Module.finrank_prod, (Submodule.prodEquivOfIsCompl Vstar _ hVSstar).finrank_eq]
  rw [dualMod_finrank, hdim_Sstar] at hdim_Mstar
  have hdim_Vstar : Module.finrank k Vstar = Module.finrank k (kleinImageSpace k σ τ M) := by
    omega
  have hker : LinearMap.ker (pencilA k σ τ (DualMod k G M) hVSstar) ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (pencilA k σ τ (DualMod k G M) hVSstar) :=
      LinearMap.ker_eq_bot.mp hbot
    have hfd : FiniteDimensional k (DualMod k G M) :=
      (dualModEquiv k G M).symm.finiteDimensional
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  exact ⟨hab_star, hSK_star, hdim_Sstar, hdim_Vstar, hker⟩

end DualReduction

end Papers.arxiv_2507_11469
