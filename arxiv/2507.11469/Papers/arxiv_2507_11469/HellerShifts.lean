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

public import Papers.arxiv_2507_11469.IndecIrredundancy
public import PaperLib.RingTheory.Artinian.Semiartinian.Basic
public import TauCeti.Algebra.Module.Projective.Top
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Heller Shifts, Nakayama's Lemma, and Head Criterion for `k[V₄]`-Modules

Formalizes Section 2.D of Henry Harman, *"The permutation dimension of the
Klein 4-group"* (`arXiv:2507.11469`): Recollection 2.5 (`IsEssentialSurjection`, projective covers,
`HellerShift`), Proposition 2.6 (`prop:nak`), Proposition 2.7 (`prop:esshd`), socle-in-radical for
non-trivial indecomposables (Section 4.C), and explicit Heller shifts on
`RegMod`, `TrivialMod`, `MMod`, `WMod`, `EPolyMod`, and `EInfMod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section EssentialSurjections

/-- A `k[G]`-linear surjection `φ : M →ₗ[k[G]] N` is **essential** if no proper submodule of `M`
maps onto all of `N` (Recollection 2.5). -/
def IsEssentialSurjection {k G M N : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] [AddCommGroup N] [Module k[G] N] (φ : M →ₗ[k[G]] N) : Prop :=
  Function.Surjective φ ∧ ∀ M' : Submodule k[G] M, M' < ⊤ → Submodule.map φ M' < ⊤

variable {k G M N Q : Type*} [Field k] [Group G] [AddCommGroup M] [Module k[G] M]
  [AddCommGroup N] [Module k[G] N] [AddCommGroup Q] [Module k[G] Q]

/-- Definitional characterization of `IsEssentialSurjection`. -/
lemma isEssentialSurjection_def (φ : M →ₗ[k[G]] N) : IsEssentialSurjection φ ↔
    Function.Surjective φ ∧ ∀ M' : Submodule k[G] M, M' < ⊤ → Submodule.map φ M' < ⊤ := Iff.rfl

/-- A `k[G]`-linear map is an essential surjection iff it is surjective with superfluous kernel. -/
theorem isEssentialSurjection_iff_isSuperfluous_ker (φ : M →ₗ[k[G]] N) :
    IsEssentialSurjection φ ↔ Function.Surjective φ ∧ TauCeti.IsSuperfluous (LinearMap.ker φ) := by
  refine ⟨fun ⟨hs, he⟩ ↦ ⟨hs, TauCeti.isSuperfluous_iff.mpr fun K hK ↦ by_contra fun hne ↦ ?_⟩,
    fun ⟨hs, hsup⟩ ↦ ⟨hs, fun M' hM' ↦ lt_top_iff_ne_top.mpr fun hm ↦ hM'.ne <|
      hsup.eq_top_of_sup_eq_top
        (by rw [sup_comm, ← Submodule.comap_map_eq, hm, Submodule.comap_top])⟩⟩
  have hmap : Submodule.map φ (LinearMap.ker φ ⊔ K) = ⊤ := by
    rw [hK, Submodule.map_top, LinearMap.range_eq_top.mpr hs]
  rw [Submodule.map_sup, LinearMap.le_ker_iff_map.mp le_rfl, bot_sup_eq] at hmap
  exact (he K (lt_top_iff_ne_top.mpr hne)).ne hmap

/-- A `k[G]`-linear map is a projective cover iff its source is projective and it is an essential
surjection (Recollection 2.5). -/
theorem isProjectiveCover_iff_essential {P : Type*} [AddCommGroup P] [Module k[G] P]
    (φ : P →ₗ[k[G]] M) :
    TauCeti.IsProjectiveCover φ ↔ Module.Projective k[G] P ∧ IsEssentialSurjection φ := by
  rw [isEssentialSurjection_iff_isSuperfluous_ker]
  exact ⟨fun h ↦ ⟨h.projective, h.surjective, h.isSuperfluous_ker⟩,
    fun ⟨hp, hs, hsup⟩ ↦ ⟨hp, hs, hsup⟩⟩

/-- Composition of essential surjections is an essential surjection. -/
theorem IsEssentialSurjection.comp {ψ : N →ₗ[k[G]] Q} {φ : M →ₗ[k[G]] N}
    (hψ : IsEssentialSurjection ψ) (hφ : IsEssentialSurjection φ) :
    IsEssentialSurjection (ψ ∘ₗ φ) :=
  ⟨hψ.1.comp hφ.1, fun M' hM' ↦ by rw [Submodule.map_comp]; exact hψ.2 _ (hφ.2 M' hM')⟩

private lemma isEssentialSurjection_of_comp_surjective {ψ : N →ₗ[k[G]] Q} {φ : M →ₗ[k[G]] N}
    (hcomp : IsEssentialSurjection (ψ ∘ₗ φ)) (hφ : Function.Surjective φ) :
    IsEssentialSurjection ψ := by
  refine ⟨fun q ↦ let ⟨m, hm⟩ := hcomp.1 q; ⟨φ m, hm⟩, fun N' hN' ↦ ?_⟩
  have hcomap : N'.comap φ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hN'.ne <| by
    rw [← Submodule.map_comap_eq_of_surjective hφ N', htop, Submodule.map_top,
      LinearMap.range_eq_top.mpr hφ]
  have hmap := hcomp.2 (N'.comap φ) hcomap
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_surjective hφ N'] at hmap

end EssentialSurjections

section RadicalAndHead

/-- The Jacobson radical `rad(M) = Module.jacobson k[G] M` of a `k[G]`-module `M`. -/
noncomputable abbrev kleinRad (k G M : Type*) [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] : Submodule k[G] M := Module.jacobson k[G] M

/-- The head `hd(M) = M ⧸ rad(M)` of a `k[G]`-module `M`. -/
noncomputable abbrev kleinHead (k G M : Type*) [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] := M ⧸ kleinRad k G M

/-- Over `k[G]` with `G` a Klein 4-group, `kleinRad k G M = Ring.jacobson k[G] • ⊤`. -/
theorem kleinRad_eq_jacobson_smul_top (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] :
    kleinRad k G M = Ring.jacobson k[G] • (⊤ : Submodule k[G] M) :=
  let _ : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  PaperLib.Module.jacobson_eq_jacobson_smul_top

private lemma aGen_mem_jacobson (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] (σ : G) : aGen k σ ∈ Ring.jacobson k[G] := by
  by_cases hσ : σ = 1
  · subst hσ; rw [aGen_def, ← MonoidAlgebra.one_def, monoidAlgebra_add_self]; exact zero_mem _
  · obtain ⟨σ₀, τ₀, hσ₀, hτ₀, hστ₀⟩ := klein_exists_gens (G := G)
    by_cases h1 : σ = σ₀
    · rw [klein_jacobson_eq k hσ hτ₀ (h1 ▸ hστ₀)]; exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [klein_jacobson_eq k hσ hσ₀ h1]; exact Ideal.subset_span (Set.mem_insert _ _)

/-- For every `σ : G` and `x : M`, `aGen k σ • x` lies in `kleinRad k G M`. -/
lemma aGen_smul_mem_kleinRad (k : Type*) {G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] (σ : G) (x : M) :
    aGen k σ • x ∈ kleinRad k G M :=
  kleinRad_eq_jacobson_smul_top k G M ▸
    Submodule.smul_mem_smul (aGen_mem_jacobson k σ) Submodule.mem_top

/-- For every `τ : G` and `x : M`, `bGen k τ • x` lies in `kleinRad k G M`. -/
lemma bGen_smul_mem_kleinRad (k : Type*) {G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] (τ : G) (x : M) :
    bGen k τ • x ∈ kleinRad k G M := by
  rw [bGen_def, ← aGen_def]; exact aGen_smul_mem_kleinRad k τ x

/-- The generator `aGen k σ` annihilates `kleinHead k G M`. -/
@[simp] lemma kleinHead_aGen_smul (k : Type*) {G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] (σ : G) (x : kleinHead k G M) :
    aGen k σ • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact aGen_smul_mem_kleinRad k σ y

/-- The generator `bGen k τ` annihilates `kleinHead k G M`. -/
@[simp] lemma kleinHead_bGen_smul (k : Type*) {G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] (τ : G) (x : kleinHead k G M) :
    bGen k τ • x = 0 := by
  rw [bGen_def, ← aGen_def]; exact kleinHead_aGen_smul k τ x

/-- The head `kleinHead k G M` of any `k[G]`-module `M` is semisimple. -/
theorem isSemisimpleModule_kleinHead (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : IsSemisimpleModule k[G] (kleinHead k G M) := by
  have : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  have := TauCeti.isSemisimpleModule_quotient_jacobson_smul_top k[G] M
  exact IsSemisimpleModule.congr ((kleinRad k G M).quotEquivOfEq
    (Ring.jacobson k[G] • ⊤) (kleinRad_eq_jacobson_smul_top k G M))

/-- Nakayama's lemma for the radical quotient: `M ↠ hd(M)` is an essential surjection for any
`k[G]`-module `M` (Proposition 2.6, `prop:nak`). -/
theorem kleinHeadMkQ_isEssentialSurjection (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : IsEssentialSurjection (kleinRad k G M).mkQ := by
  have : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  refine (isEssentialSurjection_iff_isSuperfluous_ker _).mpr ⟨Submodule.mkQ_surjective _, ?_⟩
  rw [Submodule.ker_mkQ, kleinRad_eq_jacobson_smul_top]
  exact TauCeti.isSuperfluous_smul_top_of_isNilpotent IsSemiprimaryRing.isNilpotent

/-- The induced `k[G]`-linear map `hd(M) →ₗ[k[G]] hd(N)` on heads for `φ : M →ₗ[k[G]] N`. -/
noncomputable def headMap {k G M N : Type*} [Field k] [Group G] [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N] (φ : M →ₗ[k[G]] N) :
    kleinHead k G M →ₗ[k[G]] kleinHead k G N :=
  Submodule.mapQ (kleinRad k G M) (kleinRad k G N) φ (Module.le_comap_jacobson φ)

@[simp] lemma headMap_mk {k G M N : Type*} [Field k] [Group G] [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N] (φ : M →ₗ[k[G]] N) (x : M) :
    headMap φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ x) := rfl

lemma headMap_comp_mkQ {k G M N : Type*} [Field k] [Group G] [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N] (φ : M →ₗ[k[G]] N) :
    headMap φ ∘ₗ (kleinRad k G M).mkQ = (kleinRad k G N).mkQ ∘ₗ φ := rfl

/-- Head criterion for essential surjections: `φ : M →ₗ[k[G]] N` is an essential surjection iff
`headMap φ : hd(M) →ₗ[k[G]] hd(N)` is bijective (Proposition 2.7, `prop:esshd`). -/
theorem isEssentialSurjection_iff_bijective_headMap {k G M N : Type*} [Field k] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N]
    (φ : M →ₗ[k[G]] N) : IsEssentialSurjection φ ↔ Function.Bijective (headMap φ) := by
  have hnakM := kleinHeadMkQ_isEssentialSurjection k G M
  have hnakN := kleinHeadMkQ_isEssentialSurjection k G N
  refine ⟨fun hφ ↦ ?_, fun hbij ↦ ?_⟩
  · have hcomp : IsEssentialSurjection (headMap φ ∘ₗ (kleinRad k G M).mkQ) := by
      rw [headMap_comp_mkQ]; exact hnakN.comp hφ
    have hheadEss := isEssentialSurjection_of_comp_surjective hcomp (Submodule.mkQ_surjective _)
    have hsupKer := ((isEssentialSurjection_iff_isSuperfluous_ker (headMap φ)).mp hheadEss).2
    have := isSemisimpleModule_kleinHead k G M
    obtain ⟨_, hcompl⟩ := exists_isCompl (LinearMap.ker (headMap φ))
    exact ⟨LinearMap.ker_eq_bot.mp (hsupKer.eq_bot_of_isCompl hcompl), hheadEss.1⟩
  · have hsupN := ((isEssentialSurjection_iff_isSuperfluous_ker _).mp hnakN).2
    have hsupM := ((isEssentialSurjection_iff_isSuperfluous_ker _).mp hnakM).2
    refine ⟨hsupN.surjective_of_surjective_comp
      (by rw [← headMap_comp_mkQ]; exact hbij.2.comp (Submodule.mkQ_surjective _)),
      fun M' hM' ↦ lt_top_iff_ne_top.mpr fun hmap ↦ hM'.ne ?_⟩
    have htop1 : Submodule.map (headMap φ ∘ₗ (kleinRad k G M).mkQ) M' = ⊤ := by
      rw [headMap_comp_mkQ, Submodule.map_comp, hmap, Submodule.map_top,
        LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
    have htop2 : Submodule.map (kleinRad k G M).mkQ M' = ⊤ := top_unique fun y _ ↦ by
      have hy : headMap φ y ∈ Submodule.map (headMap φ) (Submodule.map (kleinRad k G M).mkQ M') :=
        by rw [← Submodule.map_comp, htop1]; exact Submodule.mem_top
      obtain ⟨_, hz, hzy⟩ := hy; exact hbij.1 hzy ▸ hz
    have hs : Function.Surjective ((kleinRad k G M).mkQ ∘ₗ M'.subtype) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype, htop2]
    rw [← Submodule.range_subtype M',
      LinearMap.range_eq_top.mpr (hsupM.surjective_of_surjective_comp hs)]

/-- Dimension criterion for essential surjections: if `M, N` are finite-dimensional over `k` and
`φ : M →ₗ[k[G]] N` is surjective, then `φ` is essential iff `dim_k hd(M) = dim_k hd(N)`
(Proposition 2.7, `prop:esshd`). -/
theorem isEssentialSurjection_iff_finrank_head_eq {k G M N : Type*} [Field k] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] [FiniteDimensional k N] {φ : M →ₗ[k[G]] N}
    (hφ : Function.Surjective φ) : IsEssentialSurjection φ ↔
      Module.finrank k (kleinHead k G M) = Module.finrank k (kleinHead k G N) := by
  have hheadSurj : Function.Surjective ((headMap φ).restrictScalars k) := fun y ↦ by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y; obtain ⟨m, rfl⟩ := hφ n
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  rw [isEssentialSurjection_iff_bijective_headMap]
  refine ⟨fun hbij ↦ ((LinearEquiv.ofBijective (headMap φ) hbij).restrictScalars k).finrank_eq,
    fun hfin ↦ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (headMap φ).restrictScalars k) hfin).mpr hheadSurj, hheadSurj⟩⟩

/-- Any element of `ker(a) ∩ ker(b)` in an indecomposable `k[G]`-module not isomorphic to the
trivial module lies in the Jacobson radical `kleinRad k G M`. -/
theorem kleinSocle_le_kleinRad_of_isIndecomposable {k G M : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (hIndec : TauCeti.IsIndecomposableModule k[G] M)
    (hNotTriv : ¬ Nonempty (M ≃ₗ[k[G]] TrivialMod k G)) :
    ∀ x : M, aGen k σ • x = 0 → bGen k τ • x = 0 → x ∈ kleinRad k G M := by
  intro x ha hb; by_contra hx
  rw [kleinRad, Module.jacobson, Submodule.mem_sInf] at hx; push Not at hx
  obtain ⟨P, hP, hxP⟩ := hx
  have hx0 : x ≠ 0 := fun h0 ↦ hxP (h0 ▸ P.zero_mem)
  let S : Submodule k[G] M := Submodule.span k[G] {x}
  have hS_eq : ∀ y ∈ S, ∃ c : k, y = c • x := fun y hy ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ r
    exact ⟨c 0, by
      simp only [add_smul, smul_assoc, one_smul, ha, smul_zero, hb, mul_smul, add_zero]⟩
  have hcompl : IsCompl S P := ⟨Submodule.disjoint_def.mpr fun y hyS hyP ↦ by
    obtain ⟨c, rfl⟩ := hS_eq y hyS
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd ((show x = (c⁻¹ • (1 : k[G])) • (c • x) by
        rw [smul_assoc, one_smul, inv_smul_smul₀ hc]) ▸ P.smul_mem _ hyP) hxP,
    codisjoint_iff.mpr (hP.2 (S ⊔ P) (lt_of_le_of_ne le_sup_right fun heq ↦
      hxP (heq ▸ Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton x)))))⟩
  have hPbot : P = ⊥ := (hIndec.eq_bot_or_eq_bot hcompl).resolve_left fun hSbot ↦
    hx0 ((Submodule.mem_bot k[G]).mp (hSbot ▸ Submodule.subset_span (Set.mem_singleton x)))
  have hCoatBot : IsCoatom (⊥ : Submodule k[G] M) := hPbot ▸ hP
  have : Nontrivial M := ⟨⟨x, 0, hx0⟩⟩
  exact hNotTriv ((klein_isSimpleModule_iff_trivial k).mp ((isSimpleModule_iff k[G] M).mpr
    ⟨fun Q ↦ (eq_or_lt_of_le (bot_le : ⊥ ≤ Q)).imp Eq.symm (hCoatBot.2 Q)⟩))

/-- The head of the trivial `k[G]`-module has `k`-dimension `1`. -/
lemma kleinHead_finrank_trivialMod (k G : Type*) [Field k] [Group G] :
    Module.finrank k (kleinHead k G (TrivialMod k G)) = 1 := by
  have : IsSimpleModule k[G] (TrivialMod k G) := klein_isSimpleModule_trivial k
  exact ((Submodule.quotEquivOfEqBot _ (IsSimpleModule.jacobson_eq_bot k[G] _)).restrictScalars
    k).finrank_eq.trans (trivialMod_finrank k G)

private lemma kleinAugMap_surjective (k G : Type*) [Field k] [Group G] :
    Function.Surjective (kleinAugMap k (G := G)) := fun y ↦ by
  refine ⟨algebraMap k k[G] (trivialModEquiv k G y), ?_⟩
  apply (Representation.trivial k G k).asModuleEquiv.injective
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, map_smul,
    kleinAugMap_one, smul_eq_mul, mul_one]; rfl

/-- The head of the regular `k[G]`-module has `k`-dimension `1`. -/
lemma kleinHead_finrank_regMod (k G : Type*) [Field k] [CharP k 2] [Group G] [IsKleinFour G] :
    Module.finrank k (kleinHead k G (RegMod k G)) = 1 := by
  have : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  have : Nontrivial (TrivialMod k G) := (klein_isSimpleModule_trivial k).nontrivial
  have : IsSimpleModule k[G] (TrivialMod k G) := klein_isSimpleModule_trivial k
  have heHead : kleinHead k G (RegMod k G) ≃ₗ[k[G]] TrivialMod k G :=
    (Submodule.quotEquivOfEq _ _ (kleinRad_eq_jacobson_smul_top k G (RegMod k G))).trans
      ((regMod_indecomposable k G).quotientJacobsonEquivOfSurjective
        (TrivialMod k G) (kleinAugMap k) (kleinAugMap_surjective k G))
  exact (heHead.restrictScalars k).finrank_eq.trans (trivialMod_finrank k G)

end RadicalAndHead

section HellerOperator

lemma exists_projCoverSubmodule (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : ∃ P : Submodule k[G] (M →₀ k[G]),
      TauCeti.IsProjectiveCover (Finsupp.linearCombination k[G] id ∘ₗ P.subtype) :=
  let _ : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  TauCeti.exists_isProjectiveCover k[G] M

/-- Chosen projective cover submodule of `M →₀ k[G]` for a `k[G]`-module `M`. -/
noncomputable def projCoverSubmodule (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : Submodule k[G] (M →₀ k[G]) :=
  Classical.choose (exists_projCoverSubmodule k G M)

/-- Canonical projective cover object of a `k[G]`-module `M`. -/
@[ext] structure ProjCoverObj (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] where
  /-- Underlying element in `projCoverSubmodule k G M`. -/
  val : projCoverSubmodule k G M

section ProjCoverInstances
variable {k G M : Type*} [Field k] [Group G] [IsKleinFour G] [AddCommGroup M] [Module k[G] M]
noncomputable instance instAddCommGroupProjCoverObj : AddCommGroup (ProjCoverObj k G M) :=
  Equiv.addCommGroup ⟨ProjCoverObj.val, ProjCoverObj.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable instance instModuleKGProjCoverObj : Module k[G] (ProjCoverObj k G M) :=
  AddEquiv.module k[G]
    ⟨⟨ProjCoverObj.val, ProjCoverObj.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
noncomputable instance instModuleKProjCoverObj : Module k (ProjCoverObj k G M) :=
  Module.compHom (ProjCoverObj k G M) (algebraMap k k[G])
instance instIsScalarTowerProjCoverObj : IsScalarTower k k[G] (ProjCoverObj k G M) where
  smul_assoc c r x := by
    change (c • r) • x = (algebraMap k k[G] c) • (r • x); rw [Algebra.smul_def, mul_smul]
end ProjCoverInstances

/-- Equivalence between `ProjCoverObj k G M` and `projCoverSubmodule k G M`. -/
noncomputable def projCoverSubmoduleEquiv (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : ProjCoverObj k G M ≃ₗ[k[G]] projCoverSubmodule k G M where
  toFun := ProjCoverObj.val; invFun := ProjCoverObj.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The canonical projective cover map `ProjCoverObj k G M →ₗ[k[G]] M`. -/
noncomputable def projCoverMap (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : ProjCoverObj k G M →ₗ[k[G]] M :=
  (Finsupp.linearCombination k[G] id ∘ₗ (projCoverSubmodule k G M).subtype) ∘ₗ
    (projCoverSubmoduleEquiv k G M).toLinearMap

/-- `projCoverMap k G M` is a projective cover of `M`. -/
theorem projCoverMap_isProjectiveCover (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : TauCeti.IsProjectiveCover (projCoverMap k G M) := by
  have hspec := Classical.choose_spec (exists_projCoverSubmodule k G M)
  have hproj : Module.Projective k[G] (projCoverSubmodule k G M) := hspec.projective
  refine ⟨Module.Projective.of_equiv (projCoverSubmoduleEquiv k G M).symm,
    hspec.surjective.comp (projCoverSubmoduleEquiv k G M).surjective, ?_⟩
  change TauCeti.IsSuperfluous (LinearMap.ker ((Finsupp.linearCombination k[G] id ∘ₗ
    (projCoverSubmodule k G M).subtype) ∘ₗ (projCoverSubmoduleEquiv k G M).toLinearMap))
  rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm]
  exact (TauCeti.isSuperfluous_map_equiv_iff (projCoverSubmoduleEquiv k G M).symm).mpr
    hspec.isSuperfluous_ker

instance instModuleProjectiveProjCoverObj (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] : Module.Projective k[G] (ProjCoverObj k G M) :=
  (projCoverMap_isProjectiveCover k G M).projective

instance instFiniteDimensionalProjCoverObj (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] : FiniteDimensional k (ProjCoverObj k G M) := by
  have : Module.Finite k[G] M := Module.Finite.of_restrictScalars_finite k k[G] M
  have : Module.Finite k[G] (ProjCoverObj k G M) := (projCoverMap_isProjectiveCover k G M).finite
  have : Finite G := IsKleinFour.instFinite
  have : FiniteDimensional k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  exact Module.Finite.trans k[G] (ProjCoverObj k G M)

/-- The **Heller shift** `Ω(M)` of a `k[G]`-module `M`: kernel of its projective cover
(Recollection 2.5). -/
@[ext] structure HellerShift (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] where
  /-- Underlying element of `LinearMap.ker (projCoverMap k G M)`. -/
  val : LinearMap.ker (projCoverMap k G M)

section HellerInstances
variable {k G M : Type*} [Field k] [Group G] [IsKleinFour G] [AddCommGroup M] [Module k[G] M]
noncomputable instance instAddCommGroupHellerShift : AddCommGroup (HellerShift k G M) :=
  Equiv.addCommGroup ⟨HellerShift.val, HellerShift.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable instance instModuleKGHellerShift : Module k[G] (HellerShift k G M) :=
  AddEquiv.module k[G]
    ⟨⟨HellerShift.val, HellerShift.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
noncomputable instance instModuleKHellerShift : Module k (HellerShift k G M) :=
  Module.compHom (HellerShift k G M) (algebraMap k k[G])
instance instIsScalarTowerHellerShift : IsScalarTower k k[G] (HellerShift k G M) where
  smul_assoc c r x := by
    change (c • r) • x = (algebraMap k k[G] c) • (r • x); rw [Algebra.smul_def, mul_smul]
instance instFiniteDimensionalHellerShift [Module k M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] : FiniteDimensional k (HellerShift k G M) :=
  Module.Finite.of_injective
    ({ toFun := fun x ↦ x.val.1, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : HellerShift k G M →ₗ[k] ProjCoverObj k G M)
    fun _ _ h ↦ HellerShift.ext (Subtype.ext h)
end HellerInstances

/-- Canonical `k[G]`-linear equivalence `HellerShift k G M ≃ₗ[k[G]] ker (projCoverMap k G M)`. -/
noncomputable def hellerShiftEquivKer (k G M : Type*) [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] :
    HellerShift k G M ≃ₗ[k[G]] LinearMap.ker (projCoverMap k G M) where
  toFun := HellerShift.val; invFun := HellerShift.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Well-definedness of `Ω`: kernel of any projective cover of `M` is isomorphic to `Ω(M)`
(Recollection 2.5). -/
theorem hellerShift_equiv_ker_of_isProjectiveCover {k G M P : Type*} [Field k] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] [AddCommGroup P] [Module k[G] P]
    {f : P →ₗ[k[G]] M} (hf : TauCeti.IsProjectiveCover f) :
    Nonempty (LinearMap.ker f ≃ₗ[k[G]] HellerShift k G M) := by
  obtain ⟨e⟩ := hf.nonempty_linearEquiv_ker (projCoverMap_isProjectiveCover k G M)
  exact ⟨e.trans (hellerShiftEquivKer k G M).symm⟩

/-- Every projective `k[G]`-module has vanishing Heller shift (Recollection 2.5). -/
theorem hellerShift_subsingleton_of_projective {k G M : Type*} [Field k] [Group G]
    [IsKleinFour G] [AddCommGroup M] [Module k[G] M] (hP : Module.Projective k[G] M) :
    Subsingleton (HellerShift k G M) := by
  obtain ⟨e⟩ := hellerShift_equiv_ker_of_isProjectiveCover
    (TauCeti.isProjectiveCover_id (R := k[G]) (M := M))
  have : Subsingleton (LinearMap.ker (LinearMap.id : M →ₗ[k[G]] M)) := by
    rw [LinearMap.ker_id]; infer_instance
  exact e.symm.injective.subsingleton

/-- Additivity of the Heller operator: `Ω(M × N) ≃ Ω(M) × Ω(N)` (Recollection 2.5). -/
theorem hellerShift_prod {k G M N : Type*} [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N] :
    Nonempty (HellerShift k G (M × N) ≃ₗ[k[G]] HellerShift k G M × HellerShift k G N) := by
  have hfM := projCoverMap_isProjectiveCover k G M
  have hfN := projCoverMap_isProjectiveCover k G N
  let f := (projCoverMap k G M).prodMap (projCoverMap k G N)
  have hker : LinearMap.ker f =
      (LinearMap.ker (projCoverMap k G M)).map (LinearMap.inl k[G] _ _) ⊔
        (LinearMap.ker (projCoverMap k G N)).map (LinearMap.inr k[G] _ _) := by
    ext ⟨x, y⟩
    simp only [f, LinearMap.mem_ker, LinearMap.prodMap_apply, Prod.mk_eq_zero,
      Submodule.mem_sup, Submodule.mem_map, LinearMap.inl_apply, LinearMap.inr_apply]
    refine ⟨fun ⟨hx, hy⟩ ↦ ⟨(x, 0), ⟨x, hx, rfl⟩, (0, y), ⟨y, hy, rfl⟩, by simp⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hxy⟩ ↦
        ⟨(by simpa using congrArg Prod.fst hxy) ▸ ha, (by simpa using congrArg Prod.snd hxy) ▸ hb⟩⟩
  have hfCov : TauCeti.IsProjectiveCover f :=
    ⟨inferInstance, hfM.surjective.prodMap hfN.surjective, by
      rw [hker, TauCeti.isSuperfluous_sup_iff]
      exact ⟨hfM.isSuperfluous_ker.map _, hfN.isSuperfluous_ker.map _⟩⟩
  obtain ⟨eH⟩ := hellerShift_equiv_ker_of_isProjectiveCover hfCov
  let eKer : LinearMap.ker f ≃ₗ[k[G]]
      LinearMap.ker (projCoverMap k G M) × LinearMap.ker (projCoverMap k G N) :=
    { toFun := fun z ↦ (⟨z.1.1, (Prod.mk_eq_zero.mp z.2).1⟩, ⟨z.1.2, (Prod.mk_eq_zero.mp z.2).2⟩)
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨eH.symm.trans (eKer.trans
    (LinearEquiv.prodCongr (hellerShiftEquivKer k G M).symm (hellerShiftEquivKer k G N).symm))⟩

/-- Invariance of the Heller shift under `k[G]`-linear equivalence. -/
theorem hellerShift_congr {k G M N : Type*} [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N] (e : M ≃ₗ[k[G]] N) :
    Nonempty (HellerShift k G M ≃ₗ[k[G]] HellerShift k G N) := by
  have hcN := projCoverMap_isProjectiveCover k G N
  let f : ProjCoverObj k G N →ₗ[k[G]] M := e.symm.toLinearMap ∘ₗ projCoverMap k G N
  have hker : LinearMap.ker f = LinearMap.ker (projCoverMap k G N) := by
    rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr e.symm.injective, Submodule.comap_bot]
  have hfCov : TauCeti.IsProjectiveCover f :=
    ⟨inferInstance, e.symm.surjective.comp hcN.surjective, hker ▸ hcN.isSuperfluous_ker⟩
  obtain ⟨eH⟩ := hellerShift_equiv_ker_of_isProjectiveCover hfCov
  exact ⟨eH.symm.trans ((LinearEquiv.ofEq _ _ hker).trans (hellerShiftEquivKer k G N).symm)⟩

end HellerOperator

section ExplicitHellerShifts

private lemma finrank_fin_kG (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] (r : ℕ) : Module.finrank k (Fin r → k[G]) = 4 * r := by
  have : Finite G := IsKleinFour.instFinite
  have : FiniteDimensional k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    klein_finrank_eq_four]; omega

private lemma isProjectiveCover_fin_pi_of_ker_le {k G M : Type*} {r : ℕ}
    [Field k] [Group G] [IsKleinFour G] [AddCommGroup M] [Module k[G] M]
    (f : (Fin r → k[G]) →ₗ[k[G]] M) (hsurj : Function.Surjective f)
    (hker : ∀ x ∈ LinearMap.ker f, ∀ i : Fin r, x i ∈ Ring.jacobson k[G]) :
    TauCeti.IsProjectiveCover f := by
  have : IsArtinianRing k[G] := klein_isArtinianRing k (G := G)
  refine ⟨inferInstance, hsurj, (TauCeti.isSuperfluous_smul_top_of_isNilpotent
    IsSemiprimaryRing.isNilpotent).mono fun x hx ↦ ?_⟩
  rw [show x = ∑ i : Fin r, x i • Pi.single i (1 : k[G]) from
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hker x hx i) Submodule.mem_top

private lemma hellerShift_equiv_of_isProjectiveCover_inj_finrank {k G P M Target : Type*}
    [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P] [FiniteDimensional k P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M]
    [AddCommGroup Target] [Module k Target] [Module k[G] Target] [IsScalarTower k k[G] Target]
    [FiniteDimensional k Target] {f : P →ₗ[k[G]] M} (hf : TauCeti.IsProjectiveCover f)
    (g : Target →ₗ[k[G]] P) (hg_inj : Function.Injective g) (hfg : ∀ x, f (g x) = 0)
    (hdim : Module.finrank k Target + Module.finrank k M = Module.finrank k P) :
    Nonempty (HellerShift k G M ≃ₗ[k[G]] Target) := by
  obtain ⟨eH⟩ := hellerShift_equiv_ker_of_isProjectiveCover hf
  let φ : Target →ₗ[k[G]] HellerShift k G M := eH.toLinearMap ∘ₗ g.codRestrict (LinearMap.ker f) hfg
  have hφ_inj : Function.Injective φ :=
    eH.injective.comp fun _ _ h ↦ hg_inj (congrArg Subtype.val h)
  let ι : HellerShift k G M →ₗ[k[G]] P := (LinearMap.ker f).subtype ∘ₗ eH.symm.toLinearMap
  have hrange : LinearMap.range (ι.restrictScalars k) = LinearMap.ker (f.restrictScalars k) := by
    ext y; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (eH.symm z).2, fun hy ↦ ⟨eH ⟨y, hy⟩, by simp [ι]⟩⟩
  let eKer := (LinearEquiv.ofInjective (ι.restrictScalars k)
    (Subtype.val_injective.comp eH.symm.injective)).trans (LinearEquiv.ofEq _ _ hrange)
  have hrnF := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars k)
  have hrf : LinearMap.range (f.restrictScalars k) = ⊤ := LinearMap.range_eq_top.mpr hf.surjective
  rw [hrf, finrank_top, ← eKer.finrank_eq] at hrnF
  exact ⟨(LinearEquiv.ofBijective φ ⟨hφ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.restrictScalars k)
      (by omega)).mp hφ_inj⟩).symm⟩

private noncomputable def finLinComb {k G M : Type*} {r : ℕ} [Field k] [Group G]
    [AddCommGroup M] [Module k[G] M] (u : Fin r → M) : (Fin r → k[G]) →ₗ[k[G]] M where
  toFun x := ∑ i : Fin r, x i • u i
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, mul_smul]

private def funPrecomp (k : Type*) {α β : Type*} [Field k] (φ : α → β) :
    (β → k) →ₗ[k] (α → k) where
  toFun f i := f (φ i); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma prod_sum_piSingle {k : Type*} [Field k] {a b : ℕ} (p : (Fin a → k) × (Fin b → k)) :
    (∑ i : Fin a, p.1 i • (Pi.single i (1 : k), (0 : Fin b → k))) +
      (∑ j : Fin b, p.2 j • ((0 : Fin a → k), Pi.single j (1 : k))) = p := by
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

private lemma aGen_smul_radElt (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] (σ τ : G) (α β γ : k) :
    aGen k σ • (α • aGen k σ + β • bGen k τ + γ • (aGen k σ * bGen k τ)) =
      β • (aGen k σ * bGen k τ) := by
  simp only [smul_eq_mul, mul_add, mul_smul_comm]
  rw [aGen_sq, smul_zero, zero_add, ← mul_assoc, aGen_sq, zero_mul, smul_zero, add_zero]

private lemma bGen_smul_radElt (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] (σ τ : G) (α β γ : k) :
    bGen k τ • (α • aGen k σ + β • bGen k τ + γ • (aGen k σ * bGen k τ)) =
      α • (aGen k σ * bGen k τ) := by
  simp only [smul_eq_mul, mul_add, mul_smul_comm]
  rw [bGen_sq, smul_zero, add_zero, aGen_mul_bGen_comm k σ τ, ← mul_assoc, bGen_sq, zero_mul,
    smul_zero, add_zero, ← aGen_mul_bGen_comm]

private lemma radElt_eq_zero_iff (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) (α β γ : k) :
    α • aGen k σ + β • bGen k τ + γ • (aGen k σ * bGen k τ) = 0 ↔ α = 0 ∧ β = 0 ∧ γ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩
  have hz := (klein_basis_decomp k hσ hτ hστ (0 : k[G])).unique (y₁ := fun _ ↦ 0) (by simp)
    (y₂ := ![0, α, β, γ]) (by simpa [add_assoc] using h.symm)
  exact ⟨(congrFun hz 1).symm, (congrFun hz 2).symm, (congrFun hz 3).symm⟩

private lemma hellerShift_of_fin_cover {k G M Target U : Type*} {r : ℕ}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M]
    [AddCommGroup Target] [Module k Target] [Module k[G] Target] [IsScalarTower k k[G] Target]
    [FiniteDimensional k Target] [AddCommGroup U] [Module k U]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (u : Fin r → M) (hsurj : Function.Surjective (finLinComb (k := k) (G := G) u))
    (π : M →ₗ[k] U) (hπa : ∀ m : M, π (aGen k σ • m) = 0)
    (hπb : ∀ m : M, π (bGen k τ • m) = 0) (hπlin : LinearIndependent k (fun i ↦ π (u i)))
    (c₁ c₂ c₃ : Target →ₗ[k] (Fin r → k))
    (ha : ∀ y i, c₁ (aGen k σ • y) i = 0 ∧ c₂ (aGen k σ • y) i = 0 ∧ c₃ (aGen k σ • y) i = c₂ y i)
    (hb : ∀ y i, c₁ (bGen k τ • y) i = 0 ∧ c₂ (bGen k τ • y) i = 0 ∧ c₃ (bGen k τ • y) i = c₁ y i)
    (hinj : ∀ y, (∀ i, c₁ y i = 0 ∧ c₂ y i = 0 ∧ c₃ y i = 0) → y = 0)
    (hfg : ∀ y, ∑ i : Fin r,
      (c₁ y i • aGen k σ + c₂ y i • bGen k τ + c₃ y i • (aGen k σ * bGen k τ)) • u i = 0)
    (hdim : Module.finrank k Target + Module.finrank k M = 4 * r) :
    Nonempty (HellerShift k G M ≃ₗ[k[G]] Target) := by
  have : Finite G := IsKleinFour.instFinite
  have : FiniteDimensional k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  have hf_cov : TauCeti.IsProjectiveCover (finLinComb (k := k) (G := G) u) := by
    refine isProjectiveCover_fin_pi_of_ker_le _ hsurj fun x hx i ↦ ?_
    choose c hc using fun j : Fin r ↦ (klein_basis_decomp k hσ hτ hστ (x j)).exists
    have hsum : ∑ j : Fin r, c j 0 • π (u j) = 0 := by
      have h0 : π (∑ j : Fin r, x j • u j) = 0 := by
        change π (finLinComb (k := k) (G := G) u x) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
      rw [map_sum] at h0; refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
      rw [hc j]; simp only [add_smul, smul_assoc, one_smul, map_add, map_smul, mul_smul, hπa, hπb,
        smul_zero, add_zero]
    rw [klein_jacobson_eq k hσ hτ hστ, klein_jacobson_ideal_mem_iff k hσ hτ hστ]
    refine ⟨c i 1, c i 2, c i 3, ?_⟩
    rw [hc i, Fintype.linearIndependent_iff.mp hπlin (fun j ↦ c j 0) hsum i, zero_smul, zero_add]
  let g : Target →ₗ[k[G]] (Fin r → k[G]) := linearMapKG_of_aGen_bGen k hσ hτ hστ
    { toFun := fun y i ↦ c₁ y i • aGen k σ + c₂ y i • bGen k τ + c₃ y i • (aGen k σ * bGen k τ)
      map_add' := fun _ _ ↦ by funext i; simp only [map_add, Pi.add_apply, add_smul]; ac_rfl
      map_smul' := fun _ _ ↦ by
        funext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_add, smul_assoc] }
    (fun y ↦ funext fun i ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      (ha y i).1, (ha y i).2.1, (ha y i).2.2, zero_smul, zero_add, aGen_smul_radElt])
    (fun y ↦ funext fun i ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      (hb y i).1, (hb y i).2.1, (hb y i).2.2, zero_smul, zero_add, bGen_smul_radElt])
  have hg_inj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun y hy ↦
    hinj y fun i ↦ (radElt_eq_zero_iff k hσ hτ hστ _ _ _).mp (congrFun hy i)
  exact hellerShift_equiv_of_isProjectiveCover_inj_finrank hf_cov g hg_inj
    hfg (hdim.trans (finrank_fin_kG k r).symm)

/-- The Heller shift of the regular module `k[G]` is zero. -/
theorem hellerShift_regMod (k G : Type*) [Field k] [Group G] [IsKleinFour G] :
    Subsingleton (HellerShift k G (RegMod k G)) :=
  hellerShift_subsingleton_of_projective inferInstance

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

private lemma mkKlein_aGen_eq {V : Type*} [AddCommGroup V] [Module k V] (A B : V →ₗ[k] V)
    (hA2 : A ∘ₗ A = 0) (hB2 : B ∘ₗ B = 0) (hAB : A ∘ₗ B = B ∘ₗ A)
    (x : (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModule) :
    (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv (aGen k σ • x) =
      A ((mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv x) := by
  let ρ := mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB
  have h := congrArg ρ.asModuleEquiv
    (mkKleinRep_aGen_smul k hσ hτ hστ A B hA2 hB2 hAB (ρ.asModuleEquiv x))
  rwa [ρ.asModuleEquiv.symm_apply_apply, ρ.asModuleEquiv.apply_symm_apply] at h

private lemma mkKlein_bGen_eq {V : Type*} [AddCommGroup V] [Module k V] (A B : V →ₗ[k] V)
    (hA2 : A ∘ₗ A = 0) (hB2 : B ∘ₗ B = 0) (hAB : A ∘ₗ B = B ∘ₗ A)
    (x : (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModule) :
    (mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv (bGen k τ • x) =
      B ((mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB).asModuleEquiv x) := by
  let ρ := mkKleinRep k hσ hτ hστ A B hA2 hB2 hAB
  have h := congrArg ρ.asModuleEquiv
    (mkKleinRep_bGen_smul k hσ hτ hστ A B hA2 hB2 hAB (ρ.asModuleEquiv x))
  rwa [ρ.asModuleEquiv.symm_apply_apply, ρ.asModuleEquiv.apply_symm_apply] at h

private lemma mMod_aGen_eq {n : ℕ} (x : MMod k hσ hτ hστ n) :
    (mModRep k hσ hτ hστ n).asModuleEquiv (aGen k σ • x) =
      (0, Fin.snoc ((mModRep k hσ hτ hστ n).asModuleEquiv x).1 0) :=
  mkKlein_aGen_eq k hσ hτ hστ (mAOp k n) (mBOp k n) _ _ _ x

private lemma mMod_bGen_eq {n : ℕ} (x : MMod k hσ hτ hστ n) :
    (mModRep k hσ hτ hστ n).asModuleEquiv (bGen k τ • x) =
      (0, Fin.cons 0 ((mModRep k hσ hτ hστ n).asModuleEquiv x).1) :=
  mkKlein_bGen_eq k hσ hτ hστ (mAOp k n) (mBOp k n) _ _ _ x

private lemma wMod_aGen_eq {n : ℕ} (x : WMod k hσ hτ hστ n) :
    (wModRep k hσ hτ hστ n).asModuleEquiv (aGen k σ • x) =
      (0, fun j ↦ ((wModRep k hσ hτ hστ n).asModuleEquiv x).1 j.succ) :=
  mkKlein_aGen_eq k hσ hτ hστ (wAOp k n) (wBOp k n) _ _ _ x

private lemma wMod_bGen_eq {n : ℕ} (x : WMod k hσ hτ hστ n) :
    (wModRep k hσ hτ hστ n).asModuleEquiv (bGen k τ • x) =
      (0, fun j ↦ ((wModRep k hσ hτ hστ n).asModuleEquiv x).1 j.castSucc) :=
  mkKlein_bGen_eq k hσ hτ hστ (wAOp k n) (wBOp k n) _ _ _ x

private lemma ePolyMod_aGen_eq {f : k[X]} {n : ℕ} (x : EPolyMod k hσ hτ hστ f n) :
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (aGen k σ • x) =
      (0, ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv x).1) :=
  mkKlein_aGen_eq k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n) _ _ _ x

private lemma ePolyMod_bGen_eq {f : k[X]} {n : ℕ} (x : EPolyMod k hσ hτ hστ f n) :
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (bGen k τ • x) =
      (0, AdjoinRoot.root (f ^ n) * ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv x).1) :=
  mkKlein_bGen_eq k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n) _ _ _ x

private lemma mModRep_mU {n : ℕ} (i : Fin n) : (mModRep k hσ hτ hστ n).asModuleEquiv
    (mU k hσ hτ hστ i) = (Pi.single i 1, 0) :=
  (mModRep k hσ hτ hστ n).asModuleEquiv.apply_symm_apply _
private lemma mModRep_mV {n : ℕ} (j : Fin (n + 1)) : (mModRep k hσ hτ hστ n).asModuleEquiv
    (mV k hσ hτ hστ j) = (0, Pi.single j 1) :=
  (mModRep k hσ hτ hστ n).asModuleEquiv.apply_symm_apply _
private lemma wModRep_wU {n : ℕ} (i : Fin (n + 1)) : (wModRep k hσ hτ hστ n).asModuleEquiv
    (wU k hσ hτ hστ i) = (Pi.single i 1, 0) :=
  (wModRep k hσ hτ hστ n).asModuleEquiv.apply_symm_apply _
private lemma wModRep_wV {n : ℕ} (j : Fin n) : (wModRep k hσ hτ hστ n).asModuleEquiv
    (wV k hσ hτ hστ j) = (0, Pi.single j 1) :=
  (wModRep k hσ hτ hστ n).asModuleEquiv.apply_symm_apply _
private lemma ePolyModRep_ePolyU {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (ePolyU k hσ hτ hστ i) =
      (AdjoinRoot.root (f ^ n) ^ i.val, 0) :=
  (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.apply_symm_apply _
private lemma ePolyModRep_ePolyV {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (ePolyV k hσ hτ hστ i) =
      (0, AdjoinRoot.root (f ^ n) ^ i.val) :=
  (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.apply_symm_apply _

/-- `Ω(M₃) ≃ k` (Heller-shift lemma). -/
theorem hellerShift_mMod_one :
    Nonempty (HellerShift k G (MMod k hσ hτ hστ 1) ≃ₗ[k[G]] TrivialMod k G) := by
  let π : MMod k hσ hτ hστ 1 →ₗ[k] (Fin 1 → k) :=
    LinearMap.fst k _ _ ∘ₗ (mModRep k hσ hτ hστ 1).asModuleEquiv.toLinearMap
  have hpi : (fun i : Fin 1 ↦ π (mU k hσ hτ hστ i)) = Pi.basisFun k (Fin 1) := funext fun i ↦ by
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mModRep_mU,
      LinearMap.fst_apply, Pi.basisFun_apply]
  let c₃ : TrivialMod k G →ₗ[k] (Fin 1 → k) := funPrecomp k (fun _ : Fin 1 ↦ ()) ∘ₗ
    { toFun := fun y _ ↦ trivialModEquiv k G y
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  refine hellerShift_of_fin_cover hσ hτ hστ (mU k hσ hτ hστ) (fun z ↦ ?_) π
    (fun m ↦ congrArg Prod.fst (mMod_aGen_eq k hσ hτ hστ m))
    (fun m ↦ congrArg Prod.fst (mMod_bGen_eq k hσ hτ hστ m))
    (hpi ▸ (Pi.basisFun k (Fin 1)).linearIndependent)
    0 0 c₃ (fun y _ ↦ by simp [c₃, funPrecomp, trivialMod_aGen_smul])
    (fun y _ ↦ by simp [c₃, funPrecomp, trivialMod_bGen_smul])
    (fun y hy ↦ (trivialModEquiv k G).injective (by simpa [c₃, funPrecomp] using (hy 0).2.2))
    (fun y ↦ by simp [Finset.univ_unique, smul_assoc, mMod_ab_eq_zero])
    (by rw [trivialMod_finrank, mMod_finrank])
  let p := (mModRep k hσ hτ hστ 1).asModuleEquiv z
  refine ⟨fun _ ↦ p.1 0 • 1 + p.2 0 • aGen k σ + p.2 1 • bGen k τ, ?_⟩
  have hsmul : finLinComb (k := k) (G := G) (mU k hσ hτ hστ)
      (fun _ ↦ p.1 0 • 1 + p.2 0 • aGen k σ + p.2 1 • bGen k τ) =
      p.1 0 • mU k hσ hτ hστ (0 : Fin 1) + p.2 0 • mV k hσ hτ hστ (0 : Fin 2) +
        p.2 1 • mV k hσ hτ hστ (1 : Fin 2) := by
    simp only [finLinComb, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, add_smul, smul_assoc, one_smul, mMod_aGen_u,
      mMod_bGen_u]; rfl
  rw [hsmul]; apply (mModRep k hσ hτ hστ 1).asModuleEquiv.injective
  simp only [map_add, map_smul, mModRep_mU, mModRep_mV]
  have hp : (∑ i : Fin 1, p.1 i • (Pi.single i (1 : k), (0 : Fin 2 → k))) +
      (∑ j : Fin 2, p.2 j • ((0 : Fin 1 → k), Pi.single j (1 : k))) = p :=
    prod_sum_piSingle p
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue] at hp
  rw [← add_assoc] at hp; exact hp

/-- `Ω(k) ≃ W₃` (Heller-shift lemma). -/
theorem hellerShift_trivialMod :
    Nonempty (HellerShift k G (TrivialMod k G) ≃ₗ[k[G]] WMod k hσ hτ hστ 1) := by
  let u : Fin 1 → TrivialMod k G := fun _ ↦ (trivialModEquiv k G).symm 1
  let π : TrivialMod k G →ₗ[k] k := (trivialModEquiv k G).toLinearMap
  have hpi : ∀ i : Fin 1, π (u i) = 1 := fun _ ↦ (trivialModEquiv k G).apply_symm_apply 1
  let fst := LinearMap.fst k (Fin 2 → k) (Fin 1 → k) ∘ₗ
    (wModRep k hσ hτ hστ 1).asModuleEquiv.toLinearMap
  let snd := LinearMap.snd k (Fin 2 → k) (Fin 1 → k) ∘ₗ
    (wModRep k hσ hτ hστ 1).asModuleEquiv.toLinearMap
  refine hellerShift_of_fin_cover hσ hτ hστ u (fun z ↦ ?_) π
    (fun m ↦ by rw [LinearEquiv.coe_toLinearMap, trivialMod_aGen_smul, map_zero])
    (fun m ↦ by rw [LinearEquiv.coe_toLinearMap, trivialMod_bGen_smul, map_zero])
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ by fin_cases i; simpa [hpi] using hc)
    (funPrecomp k (fun _ : Fin 1 ↦ (0 : Fin 2)) ∘ₗ fst)
    (funPrecomp k (fun _ : Fin 1 ↦ (1 : Fin 2)) ∘ₗ fst) snd
    (fun y i ↦ by fin_cases i; simp only [fst, snd, funPrecomp, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply,
      LinearMap.snd_apply, wMod_aGen_eq]; exact ⟨rfl, rfl, rfl⟩)
    (fun y i ↦ by fin_cases i; simp only [fst, snd, funPrecomp, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply,
      LinearMap.snd_apply, wMod_bGen_eq]; exact ⟨rfl, rfl, rfl⟩)
    (fun y hy ↦ (wModRep k hσ hτ hστ 1).asModuleEquiv.injective <| by
      rw [map_zero]; have h0 := hy 0
      ext i <;> fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2])
    (fun y ↦ by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, add_smul,
      smul_assoc, trivialMod_aGen_smul, trivialMod_bGen_smul, trivialMod_ab_eq_zero, smul_zero,
      add_zero])
    (by rw [wMod_finrank, trivialMod_finrank])
  refine ⟨fun _ ↦ algebraMap k k[G] (trivialModEquiv k G z), (trivialModEquiv k G).injective ?_⟩
  simp only [finLinComb, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, algebraMap_smul, u, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- `Ω(W_{2n+1}) ≃ W_{2n+3}` for `n ≥ 1` (Heller-shift lemma). -/
theorem hellerShift_wMod {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (HellerShift k G (WMod k hσ hτ hστ n) ≃ₗ[k[G]] WMod k hσ hτ hστ (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let π : WMod k hσ hτ hστ (m + 1) →ₗ[k] (Fin (m + 2) → k) :=
    LinearMap.fst k _ _ ∘ₗ (wModRep k hσ hτ hστ (m + 1)).asModuleEquiv.toLinearMap
  have hpi : (fun i : Fin (m + 2) ↦ π (wU k hσ hτ hστ i)) = Pi.basisFun k (Fin (m + 2)) :=
    funext fun i ↦ by simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      wModRep_wU, LinearMap.fst_apply, Pi.basisFun_apply]
  let fst := LinearMap.fst k (Fin (m + 3) → k) (Fin (m + 2) → k) ∘ₗ
    (wModRep k hσ hτ hστ (m + 2)).asModuleEquiv.toLinearMap
  let snd := LinearMap.snd k (Fin (m + 3) → k) (Fin (m + 2) → k) ∘ₗ
    (wModRep k hσ hτ hστ (m + 2)).asModuleEquiv.toLinearMap
  let c₁ := funPrecomp k (Fin.castSucc : Fin (m + 2) → Fin (m + 3)) ∘ₗ fst
  let c₂ := funPrecomp k (Fin.succ : Fin (m + 2) → Fin (m + 3)) ∘ₗ fst
  refine hellerShift_of_fin_cover hσ hτ hστ (wU k hσ hτ hστ) (fun z ↦ ?_) π
    (fun y ↦ congrArg Prod.fst (wMod_aGen_eq k hσ hτ hστ y))
    (fun y ↦ congrArg Prod.fst (wMod_bGen_eq k hσ hτ hστ y))
    (hpi ▸ (Pi.basisFun k (Fin (m + 2))).linearIndependent) c₁ c₂ snd
    (fun y i ↦ by
      simp only [c₁, c₂, fst, snd, funPrecomp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, wMod_aGen_eq]
      exact ⟨rfl, rfl, rfl⟩)
    (fun y i ↦ by
      simp only [c₁, c₂, fst, snd, funPrecomp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, wMod_bGen_eq]
      exact ⟨rfl, rfl, rfl⟩)
    (fun y hy ↦ (wModRep k hσ hτ hστ (m + 2)).asModuleEquiv.injective <| by
      rw [map_zero]; exact Prod.ext
        (funext <| Fin.lastCases (hy (Fin.last (m + 1))).2.1 (fun j ↦ (hy j).1))
        (funext fun i ↦ (hy i).2.2))
    (fun y ↦ ?_) (by rw [wMod_finrank, wMod_finrank]; omega)
  · let p := (wModRep k hσ hτ hστ (m + 1)).asModuleEquiv z
    refine ⟨fun i ↦ p.1 i • 1 + Fin.cases (0 : k[G]) (fun j ↦ p.2 j • aGen k σ) i, ?_⟩
    have hsmul : finLinComb (k := k) (G := G) (wU k hσ hτ hστ)
        (fun i ↦ p.1 i • 1 + Fin.cases (0 : k[G]) (fun j ↦ p.2 j • aGen k σ) i) =
        ∑ i : Fin (m + 2), p.1 i • wU k hσ hτ hστ i +
          ∑ j : Fin (m + 1), p.2 j • wV k hσ hτ hστ j := by
      simp only [finLinComb, LinearMap.coe_mk, AddHom.coe_mk, add_smul, Finset.sum_add_distrib,
        smul_assoc, one_smul]
      conv_lhs => arg 2; rw [Fin.sum_univ_succ]
      simp [smul_assoc]
    rw [hsmul]; apply (wModRep k hσ hτ hστ (m + 1)).asModuleEquiv.injective
    simp only [map_add, map_sum, map_smul, wModRep_wU, wModRep_wV]; exact prod_sum_piSingle p
  · simp only [c₁, c₂, fst, snd, funPrecomp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, add_smul,
      Finset.sum_add_distrib, smul_assoc, wMod_ab_eq_zero, smul_zero, add_zero]
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
    simp only [wMod_aGen_u_zero, smul_zero, zero_add, wMod_aGen_u_succ, wMod_bGen_u_last,
      wMod_bGen_u_castSucc, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ charTwo_add_self_smul k _

/-- `Ω(M_{2n+1}) ≃ M_{2n-1}` for `n ≥ 2` (Heller-shift lemma). -/
theorem hellerShift_mMod {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (HellerShift k G (MMod k hσ hτ hστ n) ≃ₗ[k[G]] MMod k hσ hτ hστ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let π : MMod k hσ hτ hστ (m + 1) →ₗ[k] (Fin (m + 1) → k) :=
    LinearMap.fst k _ _ ∘ₗ (mModRep k hσ hτ hστ (m + 1)).asModuleEquiv.toLinearMap
  have hpi : (fun i : Fin (m + 1) ↦ π (mU k hσ hτ hστ i)) = Pi.basisFun k (Fin (m + 1)) :=
    funext fun i ↦ by simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      mModRep_mU, LinearMap.fst_apply, Pi.basisFun_apply]
  let fst := LinearMap.fst k (Fin m → k) (Fin (m + 1) → k) ∘ₗ
    (mModRep k hσ hτ hστ m).asModuleEquiv.toLinearMap
  let snd := LinearMap.snd k (Fin m → k) (Fin (m + 1) → k) ∘ₗ
    (mModRep k hσ hτ hστ m).asModuleEquiv.toLinearMap
  let consZ : (Fin m → k) →ₗ[k] (Fin (m + 1) → k) :=
    { toFun := fun f ↦ Fin.cons (0 : k) f
      map_add' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.cases <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.cases <;> simp }
  let snocZ : (Fin m → k) →ₗ[k] (Fin (m + 1) → k) :=
    { toFun := fun f ↦ Fin.snoc f (0 : k)
      map_add' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by cases i using Fin.lastCases <;> simp }
  refine hellerShift_of_fin_cover hσ hτ hστ (mU k hσ hτ hστ) (fun z ↦ ?_) π
    (fun y ↦ congrArg Prod.fst (mMod_aGen_eq k hσ hτ hστ y))
    (fun y ↦ congrArg Prod.fst (mMod_bGen_eq k hσ hτ hστ y))
    (hpi ▸ (Pi.basisFun k (Fin (m + 1))).linearIndependent) (consZ ∘ₗ fst) (snocZ ∘ₗ fst) snd
    (fun y i ↦ by
      simp only [consZ, snocZ, fst, snd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, mMod_aGen_eq, LinearMap.fst_apply, LinearMap.snd_apply]
      refine ⟨by cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply], by cases i using Fin.lastCases <;> simp only [Fin.snoc_last,
        Fin.snoc_castSucc, Pi.zero_apply], trivial⟩)
    (fun y i ↦ by
      simp only [consZ, snocZ, fst, snd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, mMod_bGen_eq, LinearMap.fst_apply, LinearMap.snd_apply]
      refine ⟨by cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ,
        Pi.zero_apply], by cases i using Fin.lastCases <;> simp only [Fin.snoc_last,
        Fin.snoc_castSucc, Pi.zero_apply], trivial⟩)
    (fun y hy ↦ (mModRep k hσ hτ hστ m).asModuleEquiv.injective <| by
      rw [map_zero]; refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ (hy i).2.2)
      simpa only [consZ, fst, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.fst_apply, Prod.fst_zero, Pi.zero_apply, Fin.cons_succ] using
        (hy i.succ).1)
    (fun y ↦ ?_) (by rw [mMod_finrank, mMod_finrank]; omega)
  · let p := (mModRep k hσ hτ hστ (m + 1)).asModuleEquiv z
    refine ⟨fun i ↦ p.1 i • 1 + p.2 i.castSucc • aGen k σ +
        Fin.lastCases (p.2 (Fin.last (m + 1)) • bGen k τ) 0 i, ?_⟩
    have hsmul : finLinComb (k := k) (G := G) (mU k hσ hτ hστ)
        (fun i ↦ p.1 i • 1 + p.2 i.castSucc • aGen k σ +
          Fin.lastCases (p.2 (Fin.last (m + 1)) • bGen k τ) 0 i) =
        ∑ i : Fin (m + 1), p.1 i • mU k hσ hτ hστ i +
          (∑ i : Fin (m + 1), p.2 i.castSucc • mV k hσ hτ hστ i.castSucc +
            p.2 (Fin.last (m + 1)) • mV k hσ hτ hστ (Fin.last (m + 1))) := by
      simp only [finLinComb, LinearMap.coe_mk, AddHom.coe_mk, add_smul, Finset.sum_add_distrib,
        smul_assoc, one_smul, mMod_aGen_u, add_assoc]
      congr 2; rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc,
        Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, smul_assoc, mMod_bGen_u,
        Fin.succ_last]
    rw [hsmul]; apply (mModRep k hσ hτ hστ (m + 1)).asModuleEquiv.injective
    simp only [map_add, map_sum, map_smul, mModRep_mU, mModRep_mV]
    rw [← Fin.sum_univ_castSucc (f := fun j : Fin (m + 2) ↦
      p.2 j • ((0 : Fin (m + 1) → k), Pi.single j (1 : k)))]
    exact prod_sum_piSingle p
  · simp only [consZ, snocZ, fst, snd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, add_smul,
      Finset.sum_add_distrib, smul_assoc, mMod_ab_eq_zero, smul_zero, add_zero, mMod_aGen_u,
      mMod_bGen_u]
    have hS1 : (∑ i : Fin (m + 1),
        Fin.cons (α := fun _ ↦ k) 0 ((mModRep k hσ hτ hστ m).asModuleEquiv y).1 i •
          mV k hσ hτ hστ i.castSucc) = ∑ j : Fin m,
        ((mModRep k hσ hτ hστ m).asModuleEquiv y).1 j • mV k hσ hτ hστ j.succ.castSucc := by
      rw [Fin.sum_univ_succ, Fin.cons_zero, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.cons_succ]
    have hS2 : (∑ i : Fin (m + 1),
        Fin.snoc (α := fun _ ↦ k) ((mModRep k hσ hτ hστ m).asModuleEquiv y).1 0 i •
          mV k hσ hτ hστ i.succ) = ∑ j : Fin m,
        ((mModRep k hσ hτ hστ m).asModuleEquiv y).1 j • mV k hσ hτ hστ j.succ.castSucc := by
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.snoc_castSucc, show j.castSucc.succ = j.succ.castSucc from Fin.ext (by simp)]
    rw [hS1, hS2, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ charTwo_add_self_smul k _

/-- `Ω(E_{f,n}) ≃ E_{f,n}` for monic `f` with `(f ^ n).natDegree > 0` (Heller-shift lemma). -/
theorem hellerShift_ePolyMod {f : k[X]} (hf : f.Monic) {n : ℕ} (hdeg : 0 < (f ^ n).natDegree) :
    Nonempty (HellerShift k G (EPolyMod k hσ hτ hστ f n) ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  let pb := AdjoinRoot.powerBasis (Polynomial.ne_zero_of_natDegree_gt hdeg)
  have : Module.Finite k (AdjoinRoot (f ^ n)) := pb.finite
  let m := (f ^ n).natDegree
  let B : Module.Basis (Fin m) k (AdjoinRoot (f ^ n)) := pb.basis
  have hBi : ∀ i : Fin m, B i = AdjoinRoot.root (f ^ n) ^ i.val := fun i ↦ pb.basis_eq_pow i
  let fst := LinearMap.fst k (AdjoinRoot (f ^ n)) (AdjoinRoot (f ^ n)) ∘ₗ
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.toLinearMap
  let snd := LinearMap.snd k (AdjoinRoot (f ^ n)) (AdjoinRoot (f ^ n)) ∘ₗ
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.toLinearMap
  have hpi : (fun i : Fin m ↦ fst (ePolyU k hσ hτ hστ i)) = B := funext fun i ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ePolyModRep_ePolyU, hBi i]; rfl
  let c₁ := B.equivFun.toLinearMap ∘ₗ LinearMap.mulLeft k (AdjoinRoot.root (f ^ n)) ∘ₗ fst
  let c₂ := B.equivFun.toLinearMap ∘ₗ fst
  let c₃ := B.equivFun.toLinearMap ∘ₗ snd
  refine hellerShift_of_fin_cover hσ hτ hστ (ePolyU k hσ hτ hστ) (fun z ↦ ?_) fst
    (fun y ↦ congrArg Prod.fst (ePolyMod_aGen_eq k hσ hτ hστ y))
    (fun y ↦ congrArg Prod.fst (ePolyMod_bGen_eq k hσ hτ hστ y))
    (hpi ▸ B.linearIndependent) c₁ c₂ c₃
    (fun y i ↦ by simp only [c₁, c₂, c₃, fst, snd, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, ePolyMod_aGen_eq, LinearMap.fst_apply, LinearMap.snd_apply,
      map_zero, Pi.zero_apply, true_and])
    (fun y i ↦ by simp only [c₁, c₂, c₃, fst, snd, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, ePolyMod_bGen_eq, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.mulLeft_apply, map_zero, Pi.zero_apply, true_and])
    (fun y hy ↦ (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.injective <| by
      rw [map_zero]; exact Prod.ext
        (B.equivFun.injective (funext fun i ↦ (hy i).2.1.trans (by simp)))
        (B.equivFun.injective (funext fun i ↦ (hy i).2.2.trans (by simp))))
    (fun y ↦ ?_) (by rw [ePolyMod_finrank k hσ hτ hστ hf n, hf.natDegree_pow n]; omega)
  · let p := (ePolyModRep k hσ hτ hστ f n).asModuleEquiv z
    refine ⟨fun i ↦ B.repr p.1 i • 1 + B.repr p.2 i • aGen k σ, ?_⟩
    have hsmul : finLinComb (k := k) (G := G) (ePolyU k hσ hτ hστ)
        (fun i ↦ B.repr p.1 i • 1 + B.repr p.2 i • aGen k σ) =
        ∑ i : Fin m, B.repr p.1 i • ePolyU k hσ hτ hστ i +
          ∑ i : Fin m, B.repr p.2 i • ePolyV k hσ hτ hστ i := by
      simp only [finLinComb, LinearMap.coe_mk, AddHom.coe_mk, add_smul, Finset.sum_add_distrib,
        smul_assoc, one_smul, ePolyMod_aGen_u]; rfl
    rw [hsmul]; apply (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.injective
    simp only [map_add, map_sum, map_smul, ePolyModRep_ePolyU, ePolyModRep_ePolyV]
    ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero, ← hBi, B.sum_repr, p]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
        zero_add, ← hBi, B.sum_repr, p]
  · simp only [c₁, c₂, c₃, fst, snd, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.mulLeft_apply,
      Module.Basis.equivFun_apply, add_smul, Finset.sum_add_distrib, smul_assoc,
      ePolyMod_ab_eq_zero, smul_zero, add_zero, ePolyMod_aGen_u]
    apply (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.injective
    simp only [map_add, map_sum, map_smul, map_zero]
    let p1 := ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv y).1
    have heV : ∀ i : Fin m,
        (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (ePolyV k hσ hτ hστ i) = (0, B i) :=
      fun i ↦ by rw [ePolyModRep_ePolyV, hBi i]
    have hbU : ∀ i : Fin m,
        (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (bGen k τ • ePolyU k hσ hτ hστ i) =
          (0, AdjoinRoot.root (f ^ n) * B i) := fun i ↦ by
      rw [ePolyMod_bGen_eq, ePolyModRep_ePolyU, hBi i]
    have hT1 : (∑ i : Fin m, B.repr (AdjoinRoot.root (f ^ n) * p1) i •
        (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (ePolyV k hσ hτ hστ i)) =
        (0, AdjoinRoot.root (f ^ n) * p1) := by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum, heV, Prod.smul_fst, Prod.smul_snd, smul_zero,
        Finset.sum_const_zero, B.sum_repr]
    have hT2 : (∑ i : Fin m, B.repr p1 i •
        (ePolyModRep k hσ hτ hστ f n).asModuleEquiv (bGen k τ • ePolyU k hσ hτ hστ i)) =
        (0, AdjoinRoot.root (f ^ n) * p1) := by
      ext
      · simp only [Prod.fst_sum, hbU, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
      · simp only [Prod.snd_sum, hbU, Prod.smul_snd, ← mul_smul_comm, ← Finset.mul_sum, B.sum_repr]
    rw [hT1, hT2]; exact charTwo_add_self_smul k _

/-- `Ω(E_{∞,n}) ≃ E_{∞,n}` for `n ≥ 1` (Heller-shift lemma). -/
theorem hellerShift_eInfMod {n : ℕ} (hn : 1 ≤ n) :
    Nonempty (HellerShift k G (EInfMod k hσ hτ hστ n) ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  let e := eInfLinearEquivEPoly k hσ hτ hστ n
  obtain ⟨h1⟩ := hellerShift_congr e
  obtain ⟨h2⟩ := hellerShift_ePolyMod k hτ hσ hστ.symm Polynomial.monic_X (n := n)
    (by rw [Polynomial.natDegree_X_pow]; omega)
  exact ⟨h1.trans (h2.trans e.symm)⟩

end ExplicitHellerShifts

end Papers.arxiv_2507_11469
