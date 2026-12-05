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

public import Papers.arxiv_2507_11469.Cokernels
public import Papers.arxiv_2507_11469.EssentialAndSnake
public import Papers.arxiv_2507_11469.GlobalDimBound

/-!
# Minimality of Dimension-Two Resolutions and Main Classification Theorem

Formalizes Section 4.C (`\label{sec:dim2}`, Part 2, lines 2192–2269), Theorem 3.7
(`\label{thm:glppdim}`, lines 1700–1703), the full equivalence of Theorem 3.1, and Theorem 1.2
(`\label{thm:main}`, lines 196–212) of Henry Harman,
*"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`):

- **Exclusion and short-exact helpers**: `not_isPfSubIndec_{mMod,wMod,ePolyMod_ne,
  ePolyMod_ge_two,eInfMod_ge_two}`, `isPfSubIndec_of_injective`,
  `quotient_range_equiv_of_shortExact`, `false_of_mem_range_lof_ne`, and
  `quotient_wMod_of_directSum`.
- **Minimality theorems (Theorems 4.16–4.19)**: `thm_ppdim2_mMod`, `thm_ppdim2_ePolyMod_ne`,
  `thm_ppdim2_ePolyMod_X`, `thm_ppdim2_ePolyMod_X_add_one`, `thm_ppdim2_eInfMod`, and
  `thm_ppdim2_wMod`.
- **Global and indecomposable classifications**: `thm_glppdim` (`globalPpdim k G = 2`),
  `IndecIndex.ppdim_eq_iff`, `ppdim_eq_one_iff_isDimOneIndec` (Theorem 3.1),
  `thm_main` (Theorem 1.2), and `rem_open_no_dim_two` (closing remark, lines 2263–2269).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra DirectSum

universe u v w

section HelperLemmas

private lemma poly_X_add_one_props (k : Type*) [Field k] :
    (Polynomial.X + 1 : k[X]).Monic ∧ Irreducible (Polynomial.X + 1 : k[X]) ∧
      (Polynomial.X + 1 : k[X]).natDegree = 1 := by
  rw [← Polynomial.C_1]
  exact ⟨Polynomial.monic_X_add_C 1,
    Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1),
    Polynomial.natDegree_X_add_C 1⟩

private lemma lof_injective (R : Type*) [Semiring R] {ι : Type*} [DecidableEq ι] (S : ι → Type*)
    [∀ i, AddCommMonoid (S i)] [∀ i, Module R (S i)] (i : ι) :
    Function.Injective (DirectSum.lof R ι S i) := fun _ _ hxy ↦ by
  simpa [DirectSum.component.lof_self] using congrArg (DirectSum.component R ι S i) hxy

private lemma ppdim_eq_two_of_le_two {k : Type u} {G : Type v} {M : Type w}
    [Field k] [Group G] [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hle : ppdim k G M ≤ 2) (h0 : ¬ IsPermModule k G M) (h1 : ppdim k G M ≠ 1) :
    ppdim k G M = 2 := by
  have hfin : ppdim k G M ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
  have hcoe : ((ppdim k G M).toNat : ℕ∞) = ppdim k G M := ENat.natCast_toNat hfin
  have hle_nat : (ppdim k G M).toNat ≤ 2 := by exact_mod_cast hcoe.symm ▸ hle
  have hne0 : (ppdim k G M).toNat ≠ 0 := fun hz ↦
    h0 (ppdim_eq_zero_iff.mp (by rw [← hcoe, hz, Nat.cast_zero]))
  have hne1 : (ppdim k G M).toNat ≠ 1 := fun ho ↦
    h1 (by rw [← hcoe, ho, Nat.cast_one])
  have heq2 : (ppdim k G M).toNat = 2 := by omega
  rw [← hcoe, heq2]
  rfl

/-- If `0 → P →[ι] X →[π] N → 0` is exact at `X` with `π` surjective, then `X ⧸ range(ι)` is
`R`-linearly equivalent to `N`. -/
theorem quotient_range_equiv_of_shortExact {R P X N : Type*} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X] [AddCommGroup N] [Module R N]
    {ι : P →ₗ[R] X} {π : X →ₗ[R] N} (hex : Function.Exact ι π) (hπ : Function.Surjective π) :
    Nonempty ((X ⧸ LinearMap.range ι) ≃ₗ[R] N) :=
  ⟨(Submodule.quotEquivOfEq (LinearMap.range ι) (LinearMap.ker π)
    hex.linearMap_ker_eq.symm).trans (π.quotKerEquivOfSurjective hπ)⟩

/-- Disjointness of distinct summands along an injective map `ιP : (⨁ i : Fin r, S i) →ₗ[R] X`: no
nonzero vector `v₀ : X` can lie simultaneously in the images of two distinct summands `a ≠ b`. -/
theorem false_of_mem_range_lof_ne {R X : Type*} [Semiring R] [AddCommMonoid X] [Module R X]
    {r : ℕ} {S : Fin r → Type*} [∀ i, AddCommMonoid (S i)] [∀ i, Module R (S i)]
    {ιP : (⨁ i : Fin r, S i) →ₗ[R] X} (hιP : Function.Injective ιP)
    {a b : Fin r} (hab : a ≠ b) {v₀ : X} (hv₀ : v₀ ≠ 0)
    (ha : v₀ ∈ LinearMap.range (ιP ∘ₗ DirectSum.lof R (Fin r) S a))
    (hb : v₀ ∈ LinearMap.range (ιP ∘ₗ DirectSum.lof R (Fin r) S b)) : False := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  have hxy : DirectSum.lof R (Fin r) S a x = DirectSum.lof R (Fin r) S b y :=
    hιP (hx.trans hy.symm)
  have hx0 : x = 0 := by
    have hc := congrArg (DirectSum.component R (Fin r) S a) hxy
    simpa [DirectSum.component.lof_self, DirectSum.component.of, hab.symm] using hc
  exact hv₀ (by rw [← hx, LinearMap.comp_apply, hx0, map_zero, map_zero])

/-- Reusable bridge from Theorem 4.8 (`thm_pfsub_indec`): any indecomposable `k[V₄]`-module `N`
admitting an injective `k[G]`-linear map into a projective-free permutation module `Q` satisfies
`IsPfSubIndec`. -/
theorem isPfSubIndec_of_injective {k G N Q : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup N] [Module k[G] N]
    [AddCommGroup Q] [Module k Q] [Module k[G] Q] [IsScalarTower k k[G] Q]
    (hIndec : TauCeti.IsIndecomposableModule k[G] N)
    (hPerm : IsPermModule k G Q) (hPF : IsProjFree k G Q)
    {ιQ : N →ₗ[k[G]] Q} (hιQ : Function.Injective ιQ) :
    IsPfSubIndec k hσ hτ hστ N := by
  let e : N ≃ₗ[k[G]] LinearMap.range ιQ := LinearEquiv.ofInjective ιQ hιQ
  exact (thm_pfsub_indec hσ hτ hστ hPerm hPF (LinearMap.range ιQ)
    (hIndec.of_linearEquiv e)).of_linearEquiv e.symm

section Exclusions

variable (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- `M_{2n+1}` for `n ≥ 3` cannot embed as an indecomposable submodule into a projective-free
permutation module (Theorem 4.8). -/
theorem not_isPfSubIndec_mMod {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsPfSubIndec k hσ hτ hστ (MMod k hσ hτ hστ n) := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_mMod k hσ hτ hστ (by omega) ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ Polynomial.monic_X n 1 ⟨e⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ (poly_X_add_one_props k).1 n 1 ⟨e⟩,
    mMod_not_equiv_eInfMod k hσ hτ hστ n 1 ⟨e⟩,
    mMod_not_equiv_mMod_of_ne k hσ hτ hστ (by omega : n ≠ 1) ⟨e⟩,
    mMod_not_equiv_mMod_of_ne k hσ hτ hστ (by omega : n ≠ 2) ⟨e⟩]

/-- `W_{2n+1}` for `n ≥ 1` cannot embed as an indecomposable submodule into a projective-free
permutation module (Theorem 4.8). -/
theorem not_isPfSubIndec_wMod {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsPfSubIndec k hσ hτ hστ (WMod k hσ hτ hστ n) := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_wMod k hσ hτ hστ hn ⟨e.symm⟩,
    wMod_not_equiv_ePolyMod k hσ hτ hστ Polynomial.monic_X n 1 ⟨e⟩,
    wMod_not_equiv_ePolyMod k hσ hτ hστ (poly_X_add_one_props k).1 n 1 ⟨e⟩,
    wMod_not_equiv_eInfMod k hσ hτ hστ n 1 ⟨e⟩,
    mMod_not_equiv_wMod k hσ hτ hστ (Or.inr hn) ⟨e.symm⟩,
    mMod_not_equiv_wMod k hσ hτ hστ (Or.inr hn) ⟨e.symm⟩]

/-- `E_{f,n}` for `n ≥ 1` and monic irreducible `f ∉ {X, X + 1}` cannot embed into a
projective-free permutation module (Theorem 4.8). -/
theorem not_isPfSubIndec_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsPfSubIndec k hσ hτ hστ (EPolyMod k hσ hτ hστ f n) := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_ePolyMod k hσ hτ hστ hf n ⟨e.symm⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hf_irr hn
      Polynomial.monic_X Polynomial.irreducible_X le_rfl (fun h ↦ hfx (Prod.mk.inj h).1) ⟨e⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hf_irr hn
      (poly_X_add_one_props k).1 (poly_X_add_one_props k).2.1 le_rfl
      (fun h ↦ hfx1 (Prod.mk.inj h).1) ⟨e⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ le_rfl f n ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ hf 1 n ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ hf 2 n ⟨e.symm⟩]

/-- `E_{f,n}` for `n ≥ 2` and monic irreducible `f` cannot embed into a projective-free permutation
module (Theorem 4.8). -/
theorem not_isPfSubIndec_ePolyMod_ge_two {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPfSubIndec k hσ hτ hστ (EPolyMod k hσ hτ hστ f n) := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_ePolyMod k hσ hτ hστ hf n ⟨e.symm⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hf_irr (by omega)
      Polynomial.monic_X Polynomial.irreducible_X le_rfl
      (fun h ↦ by have := (Prod.mk.inj h).2; omega) ⟨e⟩,
    ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf hf_irr (by omega)
      (poly_X_add_one_props k).1 (poly_X_add_one_props k).2.1 le_rfl
      (fun h ↦ by have := (Prod.mk.inj h).2; omega) ⟨e⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ le_rfl f n ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ hf 1 n ⟨e.symm⟩,
    mMod_not_equiv_ePolyMod k hσ hτ hστ hf 2 n ⟨e.symm⟩]

/-- `E_{∞,n}` for `n ≥ 2` cannot embed into a projective-free permutation module (Theorem 4.8). -/
theorem not_isPfSubIndec_eInfMod_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPfSubIndec k hσ hτ hστ (EInfMod k hσ hτ hστ n) := by
  rintro (h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
  exacts [trivialMod_not_equiv_eInfMod k hσ hτ hστ n ⟨e.symm⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ (by omega) Polynomial.X 1 ⟨e⟩,
    eInfMod_not_equiv_ePolyMod k hσ hτ hστ (by omega) (Polynomial.X + 1) 1 ⟨e⟩,
    eInfMod_not_equiv_eInfMod_of_ne k hσ hτ hστ (by omega : n ≠ 1) ⟨e⟩,
    mMod_not_equiv_eInfMod k hσ hτ hστ 1 n ⟨e.symm⟩,
    mMod_not_equiv_eInfMod k hσ hτ hστ 2 n ⟨e.symm⟩]

private lemma not_isPermModule_of_not_isPfSubIndec {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] (hInd : TauCeti.IsIndecomposableModule k[G] M)
    (hPf : ¬ IsPfSubIndec k hσ hτ hστ M) (hReg : ¬ Nonempty (RegMod k G ≃ₗ[k[G]] M)) :
    ¬ IsPermModule k G M :=
  not_isPermModule_of_not_isDimZeroIndec hInd fun h0 ↦ by
    rcases h0 with h | h | h | h | h
    exacts [hPf (Or.inl h), hPf (Or.inr (Or.inl h)), hPf (Or.inr (Or.inr (Or.inl h))),
      hPf (Or.inr (Or.inr (Or.inr (Or.inl h)))),
      let ⟨e⟩ := h; hReg ⟨e.symm⟩]

private lemma not_isPermModule_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsPermModule k G (EPolyMod k hσ hτ hστ f n) :=
  not_isPermModule_of_not_isPfSubIndec k hσ hτ hστ
    (ePolyMod_indecomposable k hσ hτ hστ hf_irr hn)
    (not_isPfSubIndec_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 hn)
    (regMod_not_equiv_ePolyMod k hσ hτ hστ f n)

private lemma not_isPermModule_ePolyMod_ge_two {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPermModule k G (EPolyMod k hσ hτ hστ f n) :=
  not_isPermModule_of_not_isPfSubIndec k hσ hτ hστ
    (ePolyMod_indecomposable k hσ hτ hστ hf_irr (by omega))
    (not_isPfSubIndec_ePolyMod_ge_two k hσ hτ hστ hf hf_irr hn)
    (regMod_not_equiv_ePolyMod k hσ hτ hστ f n)

private lemma not_isPermModule_eInfMod_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPermModule k G (EInfMod k hσ hτ hστ n) :=
  not_isPermModule_of_not_isPfSubIndec k hσ hτ hστ
    (eInfMod_indecomposable k hσ hτ hστ (by omega))
    (not_isPfSubIndec_eInfMod_ge_two k hσ hτ hστ hn)
    (regMod_not_equiv_eInfMod k hσ hτ hστ n)

end Exclusions

/-- Transport Corollary 4.15 (`cor_SES`) along `eH : Ω(M) ≃ₗ[k[G]] H`: any indecomposable `M` with
`ppdim(M) = 1` produces an injective map `ι : (⨁ i : Fin r, S i) →ₗ[k[G]] H` from
`{E_t, E_{t+1}, E_∞}` summands whose cokernel `H ⧸ range(ι)` embeds into a projective-free
permutation module (so any indecomposable `K` isomorphic to `H ⧸ range(ι)` satisfies
`IsPfSubIndec`). -/
private lemma cor_SES_transport {k : Type u} {G : Type v} {M H : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup H] [Module k[G] H]
    (hIndec : TauCeti.IsIndecomposableModule k[G] M) (hM : ppdim k G M = 1)
    (eH : HellerShift k G M ≃ₗ[k[G]] H) :
    ∃ (r : ℕ) (S : Fin r → Type u) (_ : ∀ i, AddCommGroup (S i))
      (_ : ∀ i, Module k[G] (S i)) (ι : (⨁ i : Fin r, S i) →ₗ[k[G]] H),
      (∀ i, IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ (S i)) ∧
      Function.Injective ι ∧
      (∀ (K : Type u) [AddCommGroup K] [Module k[G] K],
        TauCeti.IsIndecomposableModule k[G] K →
        Nonempty ((H ⧸ LinearMap.range ι) ≃ₗ[k[G]] K) →
        IsPfSubIndec k hσ hτ hστ K) := by
  obtain ⟨r, S, _, _, _, _, N, _, _, _, _, Q, _, _, _, _, ιP, πN, jQ,
    hS, hQPerm, hQPF, hιP, hex, hπN, hjQ⟩ := cor_SES hσ hτ hστ hIndec hM
  let ι : (⨁ i : Fin r, S i) →ₗ[k[G]] H := eH.toLinearMap ∘ₗ ιP
  let π : H →ₗ[k[G]] N := πN ∘ₗ eH.symm.toLinearMap
  have hex' : Function.Exact ι π := fun y ↦ by
    change πN (eH.symm y) = 0 ↔ ∃ z, eH (ιP z) = y
    rw [hex (eH.symm y)]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [hz, eH.apply_symm_apply]⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, eH.symm_apply_apply]⟩⟩
  obtain ⟨eC⟩ := quotient_range_equiv_of_shortExact hex' (hπN.comp eH.symm.surjective)
  refine ⟨r, S, inferInstance, inferInstance, ι, hS, eH.injective.comp hιP,
    fun K _ _ hIndK ⟨eK⟩ ↦ ?_⟩
  exact isPfSubIndec_of_injective hσ hτ hστ hIndK hQPerm hQPF
    (ιQ := (jQ ∘ₗ eC.toLinearMap) ∘ₗ eK.symm.toLinearMap)
    ((hjQ.comp eC.injective).comp eK.symm.injective)

private lemma range_eq_bot_of_fin_zero {R H : Type*} [Ring R] [AddCommGroup H] [Module R H]
    {S : Fin 0 → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    (ι : (⨁ i : Fin 0, S i) →ₗ[R] H) : LinearMap.range ι = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨z, hz⟩ ↦ by
    have hz0 : z = 0 := DirectSum.ext_iff.mpr fun i ↦ i.elim0
    rw [← hz, hz0, map_zero, Submodule.mem_bot]

end HelperLemmas

section MinimalityTheorems

variable (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- **Theorem 4.18 (`thm:ppdim2M`)**: For every `n ≥ 4`, `ppdim(M_{2n+1}) = 2`. -/
theorem thm_ppdim2_mMod {n : ℕ} (hn : 4 ≤ n) :
    ppdim k G (MMod k hσ hτ hστ n) = 2 := by
  refine ppdim_eq_two_of_le_two (prop_ppdimM k hσ hτ hστ hn)
    (not_isPermModule_mMod k hσ hτ hστ (by omega)) fun h1 ↦ ?_
  obtain ⟨eH⟩ := hellerShift_mMod k hσ hτ hστ (n := n) (by omega)
  obtain ⟨r, S, _, _, ι, hS, hι, hQuot⟩ :=
    cor_SES_transport hσ hτ hστ (mMod_indecomposable k hσ hτ hστ (by omega)) h1 eH
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact not_isPfSubIndec_mMod k hσ hτ hστ (n := n - 1) (by omega)
      (hQuot _ (mMod_indecomposable k hσ hτ hστ (by omega))
        ⟨Submodule.quotEquivOfEqBot _ (range_eq_bot_of_fin_zero ι)⟩)
  · let ψ := ι ∘ₗ DirectSum.lof k[G] (Fin r) S ⟨0, hr⟩
    have hψ : Function.Injective ψ := hι.comp (lof_injective k[G] S ⟨0, hr⟩)
    rcases hS ⟨0, hr⟩ with h | h | h <;> obtain ⟨e⟩ := h
    exacts [not_injective_et_mMod k hσ hτ hστ (n - 1) ⟨ψ ∘ₗ e.symm.toLinearMap,
        hψ.comp e.symm.injective⟩,
      not_injective_et1_mMod k hσ hτ hστ (n - 1) ⟨ψ ∘ₗ e.symm.toLinearMap,
        hψ.comp e.symm.injective⟩,
      not_injective_einf_mMod k hσ hτ hστ (n - 1) ⟨ψ ∘ₗ e.symm.toLinearMap,
        hψ.comp e.symm.injective⟩]

/-- **Theorem 4.19**: For `n ≥ 1` and monic irreducible `f ∈ k[X]` with `f ≠ X` and `f ≠ X + 1`,
`ppdim(E_{f,n}) = 2`. -/
theorem thm_ppdim2_ePolyMod_ne {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    (hfx : f ≠ Polynomial.X) (hfx1 : f ≠ Polynomial.X + 1) {n : ℕ} (hn : 1 ≤ n) :
    ppdim k G (EPolyMod k hσ hτ hστ f n) = 2 := by
  refine ppdim_eq_two_of_le_two (prop_ppdimE_poly k hσ hτ hστ hf hf_irr hn)
    (not_isPermModule_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 hn) fun h1 ↦ ?_
  have hdeg : 0 < (f ^ n).natDegree := by
    rw [hf.natDegree_pow]; exact Nat.mul_pos hn hf_irr.natDegree_pos
  obtain ⟨eH⟩ := hellerShift_ePolyMod k hσ hτ hστ hf hdeg
  obtain ⟨r, S, _, _, ι, hS, hι, hQuot⟩ :=
    cor_SES_transport hσ hτ hστ (ePolyMod_indecomposable k hσ hτ hστ hf_irr hn) h1 eH
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact not_isPfSubIndec_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 hn
      (hQuot _ (ePolyMod_indecomposable k hσ hτ hστ hf_irr hn)
        ⟨Submodule.quotEquivOfEqBot _ (range_eq_bot_of_fin_zero ι)⟩)
  · let ψ := ι ∘ₗ DirectSum.lof k[G] (Fin r) S ⟨0, hr⟩
    have hψ : Function.Injective ψ := hι.comp (lof_injective k[G] S ⟨0, hr⟩)
    rcases hS ⟨0, hr⟩ with h | h | h <;> obtain ⟨e⟩ := h
    exacts [not_injective_et_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 n
        ⟨ψ ∘ₗ e.symm.toLinearMap, hψ.comp e.symm.injective⟩,
      not_injective_et1_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 n
        ⟨ψ ∘ₗ e.symm.toLinearMap, hψ.comp e.symm.injective⟩,
      not_injective_einf_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 n
        ⟨ψ ∘ₗ e.symm.toLinearMap, hψ.comp e.symm.injective⟩]

/-- Common elimination pattern for Theorem 4.18 (`f ∈ {X, X + 1, ∞}`, `n ≥ 3`). -/
private lemma not_ppdim_eq_one_of_unique_socle_coker {H A K : Type u}
    [AddCommGroup H] [Module k H] [Module k[G] H] [IsScalarTower k k[G] H]
    [AddCommGroup A] [Module k[G] A] [AddCommGroup K] [Module k[G] K]
    (hIndecH : TauCeti.IsIndecomposableModule k[G] H)
    (hIndecK : TauCeti.IsIndecomposableModule k[G] K)
    (hNotPfH : ¬ IsPfSubIndec k hσ hτ hστ H) (hNotPfK : ¬ IsPfSubIndec k hσ hτ hστ K)
    (heH : Nonempty (HellerShift k G H ≃ₗ[k[G]] H))
    (hOnlyA : ∀ {B : Type u} [AddCommGroup B] [Module k[G] B],
      IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ B →
      (∃ φ : B →ₗ[k[G]] H, Function.Injective φ) → Nonempty (B ≃ₗ[k[G]] A))
    {v₀ : H}
    (hSocle : ∀ φ : A →ₗ[k[G]] H, Function.Injective φ → v₀ ∈ LinearMap.range φ ∧ v₀ ≠ 0)
    (hCoker : ∀ φ : A →ₗ[k[G]] H, Function.Injective φ →
      Nonempty ((H ⧸ LinearMap.range φ) ≃ₗ[k[G]] K)) :
    ppdim k G H ≠ 1 := fun h1 ↦ by
  obtain ⟨eH⟩ := heH
  obtain ⟨r, S, _, _, ι, hS, hι, hQuot⟩ := cor_SES_transport hσ hτ hστ hIndecH h1 eH
  rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr2
  · exact hNotPfH (hQuot H hIndecH
      ⟨Submodule.quotEquivOfEqBot _ (range_eq_bot_of_fin_zero ι)⟩)
  · let i₀ : Fin 1 := 0
    have hinj0 : Function.Injective (ι ∘ₗ DirectSum.lof k[G] (Fin 1) S i₀) :=
      hι.comp (lof_injective k[G] S i₀)
    obtain ⟨eA⟩ := hOnlyA (hS i₀) ⟨_, hinj0⟩
    let φ : A →ₗ[k[G]] H := (ι ∘ₗ DirectSum.lof k[G] (Fin 1) S i₀) ∘ₗ eA.symm.toLinearMap
    have hφ : Function.Injective φ := hinj0.comp eA.symm.injective
    have hrange : LinearMap.range φ = LinearMap.range ι := by
      refine le_antisymm (fun _ ⟨a, ha⟩ ↦ ⟨DirectSum.lof k[G] (Fin 1) S i₀ (eA.symm a), ha⟩) ?_
      rintro _ ⟨z, rfl⟩
      have hz : z = DirectSum.lof k[G] (Fin 1) S i₀
          (DirectSum.component k[G] (Fin 1) S i₀ z) := by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of j y =>
          obtain rfl : j = i₀ := Subsingleton.elim j i₀
          change DirectSum.lof k[G] (Fin 1) S i₀ y = DirectSum.lof k[G] (Fin 1) S i₀
            (DirectSum.component k[G] (Fin 1) S i₀ (DirectSum.lof k[G] (Fin 1) S i₀ y))
          rw [DirectSum.component.lof_self]
        | add _ _ h1 h2 => rw [map_add, map_add, ← h1, ← h2]
      exact ⟨eA (DirectSum.component k[G] (Fin 1) S i₀ z), by
        change ι (DirectSum.lof k[G] (Fin 1) S i₀ (eA.symm _)) = ι z
        rw [eA.symm_apply_apply, ← hz]⟩
    obtain ⟨eK⟩ := hCoker φ hφ
    exact hNotPfK (hQuot K hIndecK ⟨(Submodule.quotEquivOfEq _ _ hrange.symm).trans eK⟩)
  · let a : Fin r := ⟨0, by omega⟩
    let b : Fin r := ⟨1, by omega⟩
    have hab : a ≠ b := fun h ↦ by simpa using congrArg Fin.val h
    have hinja : Function.Injective (ι ∘ₗ DirectSum.lof k[G] (Fin r) S a) :=
      hι.comp (lof_injective k[G] S a)
    have hinjb : Function.Injective (ι ∘ₗ DirectSum.lof k[G] (Fin r) S b) :=
      hι.comp (lof_injective k[G] S b)
    obtain ⟨ea⟩ := hOnlyA (hS a) ⟨_, hinja⟩
    obtain ⟨eb⟩ := hOnlyA (hS b) ⟨_, hinjb⟩
    obtain ⟨⟨xa, hxa⟩, hv₀⟩ :=
      hSocle ((ι ∘ₗ DirectSum.lof k[G] (Fin r) S a) ∘ₗ ea.symm.toLinearMap)
        (hinja.comp ea.symm.injective)
    obtain ⟨⟨xb, hxb⟩, -⟩ :=
      hSocle ((ι ∘ₗ DirectSum.lof k[G] (Fin r) S b) ∘ₗ eb.symm.toLinearMap)
        (hinjb.comp eb.symm.injective)
    exact false_of_mem_range_lof_ne hι hab hv₀ ⟨ea.symm xa, hxa⟩ ⟨eb.symm xb, hxb⟩

/-- **Theorem 4.18 (`f = X` case)**: For every `n ≥ 3`, `ppdim(E_{t,n}) = 2`. -/
theorem thm_ppdim2_ePolyMod_X {n : ℕ} (hn : 3 ≤ n) :
    ppdim k G (EPolyMod k hσ hτ hστ Polynomial.X n) = 2 := by
  refine ppdim_eq_two_of_le_two
    (prop_ppdimE_poly k hσ hτ hστ Polynomial.monic_X Polynomial.irreducible_X (by omega))
    (not_isPermModule_ePolyMod_ge_two k hσ hτ hστ Polynomial.monic_X Polynomial.irreducible_X
      (by omega)) ?_
  refine not_ppdim_eq_one_of_unique_socle_coker k hσ hτ hστ
    (ePolyMod_indecomposable k hσ hτ hστ Polynomial.irreducible_X (by omega))
    (ePolyMod_indecomposable k hσ hτ hστ Polynomial.irreducible_X (by omega))
    (not_isPfSubIndec_ePolyMod_ge_two k hσ hτ hστ Polynomial.monic_X Polynomial.irreducible_X
      (by omega))
    (not_isPfSubIndec_ePolyMod_ge_two k hσ hτ hστ Polynomial.monic_X Polynomial.irreducible_X
      (by omega))
    (hellerShift_ePolyMod k hσ hτ hστ Polynomial.monic_X
      (by rw [Polynomial.natDegree_X_pow]; omega))
    (fun hB ⟨φ, hφ⟩ ↦ by
      rcases hB with h | h | h
      · exact h
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_et1_et k hσ hτ hστ n)
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_einf_et k hσ hτ hστ n))
    (et_injective_mem_range_ePolyMod k hσ hτ hστ (by omega))
    (coker_et_ePolyMod k hσ hτ hστ (by omega))

/-- **Theorem 4.18 (`f = X + 1` case)**: For every `n ≥ 3`, `ppdim(E_{(t+1),n}) = 2`. -/
theorem thm_ppdim2_ePolyMod_X_add_one {n : ℕ} (hn : 3 ≤ n) :
    ppdim k G (EPolyMod k hσ hτ hστ (Polynomial.X + 1) n) = 2 := by
  obtain ⟨hm, hi, hd⟩ := poly_X_add_one_props k
  have hdeg : ((Polynomial.X + 1 : k[X]) ^ n).natDegree = n := by rw [hm.natDegree_pow, hd, mul_one]
  refine ppdim_eq_two_of_le_two (prop_ppdimE_poly k hσ hτ hστ hm hi (by omega))
    (not_isPermModule_ePolyMod_ge_two k hσ hτ hστ hm hi (by omega)) ?_
  refine not_ppdim_eq_one_of_unique_socle_coker k hσ hτ hστ
    (ePolyMod_indecomposable k hσ hτ hστ hi (by omega))
    (ePolyMod_indecomposable k hσ hτ hστ hi (by omega))
    (not_isPfSubIndec_ePolyMod_ge_two k hσ hτ hστ hm hi (by omega))
    (not_isPfSubIndec_ePolyMod_ge_two k hσ hτ hστ hm hi (by omega))
    (hellerShift_ePolyMod k hσ hτ hστ hm (by omega))
    (fun hB ⟨φ, hφ⟩ ↦ by
      rcases hB with h | h | h
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_et_et1 k hσ hτ hστ n)
      · exact h
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_einf_et1 k hσ hτ hστ n))
    (et1_injective_mem_range_ePolyMod k hσ hτ hστ (by omega))
    (coker_et1_ePolyMod k hσ hτ hστ (by omega))

/-- **Theorem 4.18 (`f = ∞` case)**: For every `n ≥ 3`, `ppdim(E_{∞,n}) = 2`. -/
theorem thm_ppdim2_eInfMod {n : ℕ} (hn : 3 ≤ n) :
    ppdim k G (EInfMod k hσ hτ hστ n) = 2 := by
  refine ppdim_eq_two_of_le_two (ppdim_eInfMod_le_two k hσ hτ hστ (by omega))
    (not_isPermModule_eInfMod_ge_two k hσ hτ hστ (by omega)) ?_
  refine not_ppdim_eq_one_of_unique_socle_coker k hσ hτ hστ
    (eInfMod_indecomposable k hσ hτ hστ (by omega))
    (eInfMod_indecomposable k hσ hτ hστ (by omega))
    (not_isPfSubIndec_eInfMod_ge_two k hσ hτ hστ (by omega))
    (not_isPfSubIndec_eInfMod_ge_two k hσ hτ hστ (by omega))
    (hellerShift_eInfMod k hσ hτ hστ (by omega))
    (fun hB ⟨φ, hφ⟩ ↦ by
      rcases hB with h | h | h
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_et_einf k hσ hτ hστ n)
      · obtain ⟨e⟩ := h
        exact absurd ⟨φ ∘ₗ e.symm.toLinearMap, hφ.comp e.symm.injective⟩
          (not_injective_et1_einf k hσ hτ hστ n)
      · exact h)
    (einf_injective_mem_range_eInfMod k hσ hτ hστ (by omega))
    (coker_einf_eInfMod k hσ hτ hστ (by omega))

private lemma coker_single_wMod {B : Type u} [AddCommGroup B] [Module k[G] B]
    (hB : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ B) {m : ℕ} (hm : 2 ≤ m)
    {φ : B →ₗ[k[G]] WMod k hσ hτ hστ m} (hφ : Function.Injective φ) :
    Nonempty ((WMod k hσ hτ hστ m ⧸ LinearMap.range φ) ≃ₗ[k[G]] WMod k hσ hτ hστ (m - 1)) := by
  have hrange : ∀ {C : Type u} [AddCommGroup C] [Module k[G] C] (e : B ≃ₗ[k[G]] C),
      LinearMap.range (φ ∘ₗ e.symm.toLinearMap) = LinearMap.range φ := fun e ↦
    le_antisymm (fun _ ⟨c, hc⟩ ↦ ⟨e.symm c, hc⟩)
      (fun _ ⟨b, hb⟩ ↦ ⟨e b, by change φ (e.symm (e b)) = _; rw [e.symm_apply_apply, hb]⟩)
  rcases hB with h | h | h <;> obtain ⟨e⟩ := h
  · obtain ⟨eC⟩ := coker_et_wMod k hσ hτ hστ hm (φ ∘ₗ e.symm.toLinearMap) (hφ.comp e.symm.injective)
    exact ⟨(Submodule.quotEquivOfEq (LinearMap.range φ) _ (hrange e).symm).trans eC⟩
  · obtain ⟨eC⟩ := coker_et1_wMod k hσ hτ hστ hm (φ ∘ₗ e.symm.toLinearMap)
      (hφ.comp e.symm.injective)
    exact ⟨(Submodule.quotEquivOfEq (LinearMap.range φ) _ (hrange e).symm).trans eC⟩
  · obtain ⟨eC⟩ := coker_einf_wMod k hσ hτ hστ hm (φ ∘ₗ e.symm.toLinearMap)
      (hφ.comp e.symm.injective)
    exact ⟨(Submodule.quotEquivOfEq (LinearMap.range φ) _ (hrange e).symm).trans eC⟩

/-- Inductive quotient identification for Theorem 4.19: for any `s + 1 ≤ m` and any injective map
`ι : (⨁ i : Fin s, T i) →ₗ[k[G]] W_{2m+1}` whose summands belong to `{E_t, E_{t+1}, E_∞}`, the
quotient `W_{2m+1} ⧸ range(ι)` is isomorphic to `W_{2(m-s)+1}`. -/
theorem quotient_wMod_of_directSum :
    ∀ (s m : ℕ) (_ : s + 1 ≤ m) (T : Fin s → Type u)
      [∀ i, AddCommGroup (T i)] [∀ i, Module k[G] (T i)]
      (_ : ∀ i, IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ (T i))
      (ι : (⨁ i : Fin s, T i) →ₗ[k[G]] WMod k hσ hτ hστ m) (_ : Function.Injective ι),
      Nonempty ((WMod k hσ hτ hστ m ⧸ LinearMap.range ι) ≃ₗ[k[G]]
        WMod k hσ hτ hστ (m - s))
  | 0, m, _, _, _, _, _, ι, _ => by
    rw [Nat.sub_zero]
    exact ⟨Submodule.quotEquivOfEqBot _ (range_eq_bot_of_fin_zero ι)⟩
  | s + 1, m, hsm, T, _, _, hT, ι, hι => by
    let X := WMod k hσ hτ hστ m
    let Y := WMod k hσ hτ hστ (m - 1)
    let φ₀ : T 0 →ₗ[k[G]] X := ι ∘ₗ DirectSum.lof k[G] (Fin (s + 1)) T 0
    have hφ₀ : Function.Injective φ₀ := hι.comp (lof_injective k[G] T 0)
    let A : Submodule k[G] X := LinearMap.range φ₀
    obtain ⟨e₁⟩ := coker_single_wMod k hσ hτ hστ (hT 0) (m := m) (by omega) hφ₀
    let T' : Fin s → Type u := fun j ↦ T j.succ
    let headProj : (⨁ i : Fin (s + 1), T i) →ₗ[k[G]] T 0 :=
      DirectSum.toModule k[G] (Fin (s + 1)) _ (Fin.cases LinearMap.id fun _ ↦ 0)
    let tailMap : (⨁ j : Fin s, T' j) →ₗ[k[G]] ⨁ i : Fin (s + 1), T i :=
      DirectSum.toModule k[G] (Fin s) _ fun j ↦ DirectSum.lof k[G] (Fin (s + 1)) T j.succ
    let tailProj : (⨁ i : Fin (s + 1), T i) →ₗ[k[G]] ⨁ j : Fin s, T' j :=
      DirectSum.toModule k[G] (Fin (s + 1)) _
        (Fin.cases (0 : T 0 →ₗ[k[G]] ⨁ j : Fin s, T' j)
          fun j ↦ DirectSum.lof k[G] (Fin s) T' j)
    have hpt : ∀ z : ⨁ j : Fin s, T' j, tailProj (tailMap z) = z := fun z ↦ by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of j y =>
        change tailProj (tailMap (DirectSum.lof k[G] (Fin s) T' j y)) =
          DirectSum.lof k[G] (Fin s) T' j y
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof, Fin.cases_succ]
      | add _ _ h1 h2 => simp [map_add, h1, h2]
    have hsplit : ∀ w : ⨁ i : Fin (s + 1), T i,
        DirectSum.lof k[G] (Fin (s + 1)) T 0 (headProj w) + tailMap (tailProj w) = w := fun w ↦ by
      induction w using DirectSum.induction_on with
      | zero => simp
      | of i y =>
        let l := DirectSum.lof k[G] (Fin (s + 1)) T
        change l 0 (headProj (l i y)) + tailMap (tailProj (l i y)) = l i y
        cases i using Fin.cases with
        | zero =>
          dsimp [l, headProj, tailProj]
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof, Fin.cases_zero, Fin.cases_zero,
            LinearMap.id_apply, LinearMap.zero_apply, map_zero, add_zero]
        | succ j =>
          dsimp [l, headProj, tailProj, tailMap]
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof, Fin.cases_succ, Fin.cases_succ,
            LinearMap.zero_apply, map_zero, zero_add, DirectSum.toModule_lof]
      | add _ _ h1 h2 =>
        simp only [map_add]
        rw [add_add_add_comm, h1, h2]
    let q : X →ₗ[k[G]] Y := e₁.toLinearMap ∘ₗ A.mkQ
    let ι' : (⨁ j : Fin s, T' j) →ₗ[k[G]] Y := q ∘ₗ ι ∘ₗ tailMap
    have hι' : Function.Injective ι' := (injective_iff_map_eq_zero ι').mpr fun z hz ↦ by
      have hmem : ι (tailMap z) ∈ A :=
        (Submodule.Quotient.mk_eq_zero A).mp (e₁.map_eq_zero_iff.mp hz)
      obtain ⟨x0, hx0⟩ := hmem
      have heq : DirectSum.lof k[G] (Fin (s + 1)) T 0 x0 = tailMap z := hι hx0
      have hp0 : tailProj (DirectSum.lof k[G] (Fin (s + 1)) T 0 x0) = 0 := by
        rw [DirectSum.toModule_lof, Fin.cases_zero, LinearMap.zero_apply]
      rw [← hpt z, ← heq, hp0]
    let πc : X →ₗ[k[G]] (Y ⧸ LinearMap.range ι') := (LinearMap.range ι').mkQ ∘ₗ q
    have hπc_surj : Function.Surjective πc :=
      (Submodule.mkQ_surjective _).comp (e₁.surjective.comp (Submodule.mkQ_surjective A))
    have hker : LinearMap.ker πc = LinearMap.range ι := by
      ext x
      change (LinearMap.range ι').mkQ (q x) = 0 ↔ x ∈ LinearMap.range ι
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨z, hz⟩
        have hq0 : q (x - ι (tailMap z)) = 0 := by rw [map_sub, sub_eq_zero]; exact hz.symm
        obtain ⟨x0, hx0⟩ : x - ι (tailMap z) ∈ A :=
          (Submodule.Quotient.mk_eq_zero A).mp (e₁.map_eq_zero_iff.mp hq0)
        refine ⟨DirectSum.lof k[G] (Fin (s + 1)) T 0 x0 + tailMap z, ?_⟩
        rw [map_add, show ι (DirectSum.lof k[G] (Fin (s + 1)) T 0 x0) = x - ι (tailMap z)
          from hx0, sub_add_cancel]
      · rintro ⟨w, rfl⟩
        refine ⟨tailProj w, ?_⟩
        have hw : ι w - ι (tailMap (tailProj w)) = φ₀ (headProj w) := by
          change ι w - ι (tailMap (tailProj w)) =
            ι (DirectSum.lof k[G] (Fin (s + 1)) T 0 (headProj w))
          rw [← map_sub]
          exact congrArg ι (sub_eq_of_eq_add (hsplit w).symm)
        have hq0 : q (ι w - ι (tailMap (tailProj w))) = 0 := by
          change e₁ (A.mkQ _) = 0
          rw [hw, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr ⟨_, rfl⟩, map_zero]
        exact (sub_eq_zero.mp (by rwa [map_sub] at hq0)).symm
    have eStep : (X ⧸ LinearMap.range ι) ≃ₗ[k[G]] (Y ⧸ LinearMap.range ι') :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (πc.quotKerEquivOfSurjective hπc_surj)
    obtain ⟨eIH⟩ := quotient_wMod_of_directSum s (m - 1) (by omega) T' (fun j ↦ hT j.succ) ι' hι'
    have hsub : m - 1 - s = m - (s + 1) := by omega
    exact ⟨eStep.trans (hsub ▸ eIH)⟩

/-- **Theorem 4.19**: For every `n ≥ 3`, `ppdim(W_{2n+1}) = 2`. -/
theorem thm_ppdim2_wMod {n : ℕ} (hn : 3 ≤ n) :
    ppdim k G (WMod k hσ hτ hστ n) = 2 := by
  refine ppdim_eq_two_of_le_two (prop_ppdimW k hσ hτ hστ hn)
    (not_isPermModule_wMod k hσ hτ hστ (by omega)) fun h1 ↦ ?_
  obtain ⟨eH⟩ := hellerShift_wMod k hσ hτ hστ (n := n) (by omega)
  obtain ⟨r, S, _, _, ι, hS, hι, hQuot⟩ :=
    cor_SES_transport hσ hτ hστ (wMod_indecomposable k hσ hτ hστ (by omega)) h1 eH
  let vSoc : Fin 3 → WMod k hσ hτ hστ (n + 1)
    | 0 => wV k hσ hτ hστ ⟨n, by omega⟩
    | 1 => ∑ j : Fin (n + 1), wV k hσ hτ hστ j
    | 2 => wV k hσ hτ hστ ⟨0, by omega⟩
  have hex_tag : ∀ i : Fin r, ∃ t : Fin 3,
      vSoc t ≠ 0 ∧ vSoc t ∈ LinearMap.range (ι ∘ₗ DirectSum.lof k[G] (Fin r) S i) := fun i ↦ by
    let ψ := ι ∘ₗ DirectSum.lof k[G] (Fin r) S i
    have hψ : Function.Injective ψ := hι.comp (lof_injective k[G] S i)
    rcases hS i with h | h | h <;> obtain ⟨e⟩ := h
    · obtain ⟨⟨x, hx⟩, hv⟩ := et_injective_mem_range_wMod k hσ hτ hστ (n := n + 1) (by omega)
        (ψ ∘ₗ e.symm.toLinearMap) (hψ.comp e.symm.injective)
      exact ⟨0, hv, e.symm x, hx⟩
    · obtain ⟨⟨x, hx⟩, hv⟩ := et1_injective_mem_range_wMod k hσ hτ hστ
        (ψ ∘ₗ e.symm.toLinearMap) (hψ.comp e.symm.injective)
      exact ⟨1, hv, e.symm x, hx⟩
    · obtain ⟨⟨x, hx⟩, hv⟩ := einf_injective_mem_range_wMod k hσ hτ hστ (n := n + 1) (by omega)
        (ψ ∘ₗ e.symm.toLinearMap) (hψ.comp e.symm.injective)
      exact ⟨2, hv, e.symm x, hx⟩
  choose tag htag using hex_tag
  have htag_inj : Function.Injective tag := fun a b htab ↦ by_contra fun hab ↦
    false_of_mem_range_lof_ne hι hab (htag a).1 (htag a).2 (htab ▸ (htag b).2)
  have hr_le : r ≤ 3 := by simpa using Fintype.card_le_of_injective tag htag_inj
  obtain ⟨eW⟩ := quotient_wMod_of_directSum k hσ hτ hστ r (n + 1) (by omega) S hS ι hι
  exact not_isPfSubIndec_wMod k hσ hτ hστ (n := n + 1 - r) (by omega)
    (hQuot _ (wMod_indecomposable k hσ hτ hστ (by omega)) ⟨eW⟩)

end MinimalityTheorems

section MainTheoremsAndOpenRemark

/-- **Theorem 3.7 (`thm:glppdim`)**: For any field `k` of characteristic `2` and any Klein 4-group
`G`, the global `p`-permutation dimension of `G` over `k` equals `2`. -/
theorem thm_glppdim (k : Type u) (G : Type v) [Field k] [CharP k 2] [Group G] [IsKleinFour G] :
    globalPpdim k G = 2 := by
  refine le_antisymm (globalPpdim_le_two k G) ?_
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  let _ : FiniteDimensional k (MMod k hσ hτ hστ 4) :=
    Module.Finite.of_basis (mBasis k hσ hτ hστ 4)
  calc (2 : ℕ∞) = ppdim k G (MMod k hσ hτ hστ 4) :=
        (thm_ppdim2_mMod k hσ hτ hστ (n := 4) le_rfl).symm
    _ ≤ globalPpdim k G := ppdim_le_globalPpdim (MMod k hσ hτ hστ 4)

/-- Predicate on `IndecIndex k` selecting the five indecomposable permutation module indices
`{k[G], k, E_t, E_{t+1}, E_∞}` (Theorem 1.2, Theorem 2.10). -/
def IndecIndex.IsDimZero {k : Type u} [Field k] : IndecIndex k → Prop
  | .reg => True
  | .triv => True
  | .ePoly f _ _ n _ => (f = Polynomial.X ∨ f = Polynomial.X + 1) ∧ n = 1
  | .eInf n _ => n = 1
  | _ => False

/-- Predicate on `IndecIndex k` selecting the eight indecomposable dimension-one module indices
`{M₃, M₅, M₇, W₃, W₅, E_{t,2}, E_{(t+1),2}, E_{∞,2}}` (Theorem 1.2, Theorem 3.1). -/
def IndecIndex.IsDimOne {k : Type u} [Field k] : IndecIndex k → Prop
  | .m n _ => n ≤ 3
  | .w n _ => n ≤ 2
  | .ePoly f _ _ n _ => (f = Polynomial.X ∨ f = Polynomial.X + 1) ∧ n = 2
  | .eInf n _ => n = 2
  | _ => False

theorem IndecIndex.not_isDimZero_and_isDimOne {k : Type u} [Field k] (idx : IndecIndex k) :
    ¬ (idx.IsDimZero ∧ idx.IsDimOne) := by
  rintro ⟨h0, h1⟩
  cases idx <;> simp_all [IndecIndex.IsDimZero, IndecIndex.IsDimOne]

section IndecIndexPpdim

variable (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

lemma IndecIndex.IsDimZero.isDimZeroIndec {idx : IndecIndex k} (h : idx.IsDimZero) :
    IsDimZeroIndec k hσ hτ hστ (idx.mod k hσ hτ hστ) := by
  match idx with
  | .reg => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨LinearEquiv.refl k[G] _⟩)))
  | .triv => exact Or.inl ⟨ULift.moduleEquiv⟩
  | .ePoly _ _ _ _ _ =>
    rcases h with ⟨rfl | rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨ULift.moduleEquiv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩))
  | .eInf _ _ =>
    obtain rfl : _ = 1 := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩)))
  | .m _ _ | .w _ _ => exact h.elim

lemma IndecIndex.IsDimOne.isDimOneIndec {idx : IndecIndex k} (h : idx.IsDimOne) :
    IsDimOneIndec k hσ hτ hστ (idx.mod k hσ hτ hστ) := by
  match idx with
  | .m n hn =>
    have hn3 : n ≤ 3 := h
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · exact Or.inl ⟨ULift.moduleEquiv⟩
    · exact Or.inr (Or.inl ⟨ULift.moduleEquiv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩))
  | .w n hn =>
    have hn2 : n ≤ 2 := h
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩))))
  | .ePoly _ _ _ _ _ =>
    rcases h with ⟨rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ULift.moduleEquiv⟩))))))
  | .eInf _ _ =>
    obtain rfl : _ = 2 := h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ULift.moduleEquiv⟩))))))
  | .reg | .triv => exact h.elim

theorem IndecIndex.ppdim_eq_two_of_not {idx : IndecIndex k}
    (h0 : ¬ idx.IsDimZero) (h1 : ¬ idx.IsDimOne) :
    ppdim k G (idx.mod k hσ hτ hστ) = 2 := by
  match idx with
  | .reg => exact absurd trivial h0
  | .triv => exact absurd trivial h0
  | .m n _ =>
    have hn4 : 4 ≤ n := by simp only [IndecIndex.IsDimOne] at h1; omega
    rw [ppdim_eq_of_linearEquiv (ULift.moduleEquiv : ULift.{v} (MMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact thm_ppdim2_mMod k hσ hτ hστ hn4
  | .w n _ =>
    have hn3 : 3 ≤ n := by simp only [IndecIndex.IsDimOne] at h1; omega
    rw [ppdim_eq_of_linearEquiv (ULift.moduleEquiv : ULift.{v} (WMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact thm_ppdim2_wMod k hσ hτ hστ hn3
  | .ePoly f hf hf_irr n hn =>
    rw [ppdim_eq_of_linearEquiv
      (ULift.moduleEquiv : ULift.{v} (EPolyMod k hσ hτ hστ f n) ≃ₗ[k[G]] _)]
    by_cases hfx : f = Polynomial.X
    · subst hfx
      have hn1 : n ≠ 1 := fun h ↦ h0 ⟨Or.inl rfl, h⟩
      have hn2 : n ≠ 2 := fun h ↦ h1 ⟨Or.inl rfl, h⟩
      exact thm_ppdim2_ePolyMod_X k hσ hτ hστ (by omega)
    · by_cases hfx1 : f = Polynomial.X + 1
      · subst hfx1
        have hn1 : n ≠ 1 := fun h ↦ h0 ⟨Or.inr rfl, h⟩
        have hn2 : n ≠ 2 := fun h ↦ h1 ⟨Or.inr rfl, h⟩
        exact thm_ppdim2_ePolyMod_X_add_one k hσ hτ hστ (by omega)
      · exact thm_ppdim2_ePolyMod_ne k hσ hτ hστ hf hf_irr hfx hfx1 hn
  | .eInf n hn =>
    have hn1 : n ≠ 1 := h0
    have hn2 : n ≠ 2 := h1
    rw [ppdim_eq_of_linearEquiv (ULift.moduleEquiv : ULift.{v} (EInfMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact thm_ppdim2_eInfMod k hσ hτ hστ (by omega)

/-- Complete `ppdim` characterization on `IndecIndex k` (Theorem 1.2). -/
theorem IndecIndex.ppdim_eq_iff (idx : IndecIndex k) :
    (ppdim k G (idx.mod k hσ hτ hστ) = 0 ↔ idx.IsDimZero) ∧
    (ppdim k G (idx.mod k hσ hτ hστ) = 1 ↔ idx.IsDimOne) ∧
    (ppdim k G (idx.mod k hσ hτ hστ) = 2 ↔ ¬ idx.IsDimZero ∧ ¬ idx.IsDimOne) := by
  have hz : idx.IsDimZero → ppdim k G (idx.mod k hσ hτ hστ) = 0 := fun h ↦
    (h.isDimZeroIndec k hσ hτ hστ).ppdim_eq_zero k hσ hτ hστ
  have ho : idx.IsDimOne → ppdim k G (idx.mod k hσ hτ hστ) = 1 := fun h ↦
    (h.isDimOneIndec k hσ hτ hστ).ppdim_eq_one k hσ hτ hστ
  have ht : ¬ idx.IsDimZero → ¬ idx.IsDimOne → ppdim k G (idx.mod k hσ hτ hστ) = 2 :=
    IndecIndex.ppdim_eq_two_of_not k hσ hτ hστ
  refine ⟨⟨fun hp ↦ by_contra fun hn0 ↦ ?_, hz⟩,
    ⟨fun hp ↦ by_contra fun hn1 ↦ ?_, ho⟩,
    ⟨fun hp ↦ ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩, fun ⟨hn0, hn1⟩ ↦ ht hn0 hn1⟩⟩
  · by_cases h1 : idx.IsDimOne
    · rw [ho h1] at hp; exact absurd hp (by decide)
    · rw [ht hn0 h1] at hp; exact absurd hp (by decide)
  · by_cases h0 : idx.IsDimZero
    · rw [hz h0] at hp; exact absurd hp (by decide)
    · rw [ht h0 hn1] at hp; exact absurd hp (by decide)
  · rw [hz h0] at hp; exact absurd hp (by decide)
  · rw [ho h1] at hp; exact absurd hp (by decide)

theorem IndecIndex.isDimZero_iff_isDimZeroIndec (idx : IndecIndex k) :
    idx.IsDimZero ↔ IsDimZeroIndec k hσ hτ hστ (idx.mod k hσ hτ hστ) :=
  ⟨fun h ↦ h.isDimZeroIndec k hσ hτ hστ, fun h ↦
    (IndecIndex.ppdim_eq_iff k hσ hτ hστ idx).1.mp (h.ppdim_eq_zero k hσ hτ hστ)⟩

theorem IndecIndex.isDimOne_iff_isDimOneIndec (idx : IndecIndex k) :
    idx.IsDimOne ↔ IsDimOneIndec k hσ hτ hστ (idx.mod k hσ hτ hστ) :=
  ⟨fun h ↦ h.isDimOneIndec k hσ hτ hστ, fun h ↦
    (IndecIndex.ppdim_eq_iff k hσ hτ hστ idx).2.1.mp (h.ppdim_eq_one k hσ hτ hστ)⟩

end IndecIndexPpdim

/-- **Theorem 3.1 (`thm:dim1`, full equivalence)**: A `k[V₄]`-module `M` is indecomposable with
permutation dimension `1` if and only if `M` is isomorphic to one of `M₃`, `M₅`, `M₇`, `W₃`, `W₅`,
`E_{t,2}`, `E_{(t+1),2}`, or `E_{∞,2}`. -/
theorem ppdim_eq_one_iff_isDimOneIndec {k : Type u} {G : Type v} {M : Type w}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    (TauCeti.IsIndecomposableModule k[G] M ∧ ppdim k G M = 1) ↔
      IsDimOneIndec k hσ hτ hστ M := by
  refine ⟨fun ⟨hIndec, h1⟩ ↦ ?_, fun h ↦
    ⟨h.isIndecomposableModule k hσ hτ hστ, h.ppdim_eq_one k hσ hτ hστ⟩⟩
  have hle : ppdim k G M ≤ (1 : ℕ) := by rw [h1]; exact le_rfl
  obtain ⟨P, _, _, _, _, φ, hP, hsurj, -⟩ := (ppdim_le_iff_hasPermDimLE 1).mp hle
  let _ : FiniteDimensional k P := hP.finiteDimensional
  let _ : FiniteDimensional k M := Module.Finite.of_surjective (φ.restrictScalars k) hsurj
  obtain ⟨idx, ⟨e⟩, -⟩ := thm_class_complete_irredundant hσ hτ hστ hIndec
  have hidx1 : ppdim k G (idx.mod k hσ hτ hστ) = 1 :=
    (ppdim_eq_of_linearEquiv e).symm.trans h1
  have hOne : idx.IsDimOne := (IndecIndex.ppdim_eq_iff k hσ hτ hστ idx).2.1.mp hidx1
  exact (hOne.isDimOneIndec k hσ hτ hστ).of_linearEquiv k hσ hτ hστ e.symm

/-- Three-way `ppdim` classification for any finite-dimensional indecomposable `k[V₄]`-module `N`
(Theorem 1.2 `thm:main`). -/
theorem ppdim_indec_classification {k : Type u} {G : Type v} {N : Type w}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    [FiniteDimensional k N] (hN : TauCeti.IsIndecomposableModule k[G] N) :
    (ppdim k G N = 0 ↔ IsDimZeroIndec k hσ hτ hστ N) ∧
    (ppdim k G N = 1 ↔ IsDimOneIndec k hσ hτ hστ N) ∧
    (ppdim k G N = 2 ↔ ¬ IsDimZeroIndec k hσ hτ hστ N ∧ ¬ IsDimOneIndec k hσ hτ hστ N) := by
  obtain ⟨idx, ⟨e⟩, -⟩ := thm_class_complete_irredundant hσ hτ hστ hN
  have hp : ppdim k G N = ppdim k G (idx.mod k hσ hτ hστ) := ppdim_eq_of_linearEquiv e
  have h0 : IsDimZeroIndec k hσ hτ hστ N ↔ idx.IsDimZero :=
    ⟨fun h ↦ (IndecIndex.isDimZero_iff_isDimZeroIndec k hσ hτ hστ idx).mpr
      (h.of_linearEquiv k hσ hτ hστ e),
     fun h ↦ (h.isDimZeroIndec k hσ hτ hστ).of_linearEquiv k hσ hτ hστ e.symm⟩
  have h1 : IsDimOneIndec k hσ hτ hστ N ↔ idx.IsDimOne :=
    ⟨fun h ↦ (IndecIndex.isDimOne_iff_isDimOneIndec k hσ hτ hστ idx).mpr
      (h.of_linearEquiv k hσ hτ hστ e),
     fun h ↦ (h.isDimOneIndec k hσ hτ hστ).of_linearEquiv k hσ hτ hστ e.symm⟩
  rw [hp, h0, h1]
  exact IndecIndex.ppdim_eq_iff k hσ hτ hστ idx

/-- Every finite-dimensional indecomposable `k[V₄]`-module has permutation dimension `0`, `1`, or
`2`. -/
theorem ppdim_indec_trichotomy {k : Type u} {G : Type v} {N : Type w}
    [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    [FiniteDimensional k N] (hN : TauCeti.IsIndecomposableModule k[G] N) :
    ppdim k G N = 0 ∨ ppdim k G N = 1 ∨ ppdim k G N = 2 := by
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  obtain ⟨hc0, hc1, hc2⟩ := ppdim_indec_classification hσ hτ hστ hN
  by_cases h0 : IsDimZeroIndec k hσ hτ hστ N
  · exact Or.inl (hc0.mpr h0)
  · by_cases h1 : IsDimOneIndec k hσ hτ hστ N
    · exact Or.inr (Or.inl (hc1.mpr h1))
    · exact Or.inr (Or.inr (hc2.mpr ⟨h0, h1⟩))

/-- **Theorem 1.2 (`thm:main`)**: Let `k` be a field of characteristic `2` and `G` a Klein 4-group
with distinct non-identity elements `σ, τ`. Then `globalPpdim k G = 2`, and for every
finite-dimensional indecomposable `k[G]`-module `N`:
- `ppdim k G N = 0` iff `N ∈ {k, E_t, E_{t+1}, E_∞, k[G]}`;
- `ppdim k G N = 1` iff `N ∈ {M₃, M₅, M₇, W₃, W₅, E_{t,2}, E_{(t+1),2}, E_{∞,2}}`;
- `ppdim k G N = 2` otherwise. -/
theorem thm_main (k : Type u) (G : Type v) [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    globalPpdim k G = 2 ∧
    ∀ (N : Type w) [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
      [FiniteDimensional k N], TauCeti.IsIndecomposableModule k[G] N →
      (ppdim k G N = 0 ↔ IsDimZeroIndec k hσ hτ hστ N) ∧
      (ppdim k G N = 1 ↔ IsDimOneIndec k hσ hτ hστ N) ∧
      (ppdim k G N = 2 ↔ ¬ IsDimZeroIndec k hσ hτ hστ N ∧ ¬ IsDimOneIndec k hσ hτ hστ N) :=
  ⟨thm_glppdim k G, fun _ _ _ _ _ _ hN ↦ ppdim_indec_classification hσ hτ hστ hN⟩

/-- **Closing Remark (Section 4.C, lines 2263–2269)**: For a finite direct sum `⨁ i, N i` of
finite-dimensional indecomposable `k[V₄]`-modules none of which has permutation dimension `2`, we
have `ppdim(⨁ i, N i) = 1 ↔ ∃ i, ppdim(N i) = 1`, and the direct-sum upper bound is an equality
`ppdim(⨁ i, N i) = ⨆ i, ppdim(N i)`. -/
theorem rem_open_no_dim_two {k : Type u} {G : Type v} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, Module k[G] (N i)]
    [∀ i, IsScalarTower k k[G] (N i)] [∀ i, FiniteDimensional k (N i)]
    (hIndec : ∀ i, TauCeti.IsIndecomposableModule k[G] (N i))
    (hNoTwo : ∀ i, ppdim k G (N i) ≠ 2) :
    (ppdim k G (⨁ i, N i) = 1 ↔ ∃ i, ppdim k G (N i) = 1) ∧
    ppdim k G (⨁ i, N i) = ⨆ i, ppdim k G (N i) := by
  classical
  have hor : ∀ i, ppdim k G (N i) = 0 ∨ ppdim k G (N i) = 1 := fun i ↦ by
    rcases ppdim_indec_trichotomy (hIndec i) with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h (hNoTwo i)]
  by_cases hex : ∃ i, ppdim k G (N i) = 1
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsup : (⨆ i, ppdim k G (N i)) = 1 := le_antisymm
      (iSup_le fun i ↦ (hor i).elim (fun h ↦ by rw [h]; exact zero_le) (fun h ↦ by rw [h]))
      (hi₀ ▸ le_iSup (fun i ↦ ppdim k G (N i)) i₀)
    have hle : ppdim k G (⨁ i, N i) ≤ 1 := ppdim_directSum_le.trans_eq hsup
    have hne0 : ppdim k G (⨁ i, N i) ≠ 0 := fun h0 ↦ by
      have hPerm := (ppdim_eq_zero_iff.mp h0).of_retract
        (DirectSum.lof k[G] ι N i₀) (DirectSum.component k[G] ι N i₀)
        (LinearMap.ext fun x ↦ by simp)
      have hz0 : ppdim k G (N i₀) = 0 := ppdim_eq_zero_iff.mpr hPerm
      rw [hi₀] at hz0
      exact one_ne_zero hz0
    have hfin : ppdim k G (⨁ i, N i) ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
    have hcoe : ((ppdim k G (⨁ i, N i)).toNat : ℕ∞) = ppdim k G (⨁ i, N i) :=
      ENat.natCast_toNat hfin
    have hle_nat : (ppdim k G (⨁ i, N i)).toNat ≤ 1 := by exact_mod_cast hcoe.symm ▸ hle
    have hne0_nat : (ppdim k G (⨁ i, N i)).toNat ≠ 0 := fun hz ↦
      hne0 (by rw [← hcoe, hz, Nat.cast_zero])
    have heq1 : ppdim k G (⨁ i, N i) = 1 := by
      rw [← hcoe, show (ppdim k G (⨁ i, N i)).toNat = 1 by omega, Nat.cast_one]
    exact ⟨⟨fun _ ↦ ⟨i₀, hi₀⟩, fun _ ↦ heq1⟩, heq1.trans hsup.symm⟩
  · have hz : ∀ i, ppdim k G (N i) = 0 := fun i ↦
      (hor i).resolve_right fun h1 ↦ hex ⟨i, h1⟩
    have hsup : (⨆ i, ppdim k G (N i)) = 0 :=
      le_antisymm (iSup_le fun i ↦ (hz i).le) zero_le
    have heq0 : ppdim k G (⨁ i, N i) = 0 :=
      nonpos_iff_eq_zero.mp (ppdim_directSum_le.trans_eq hsup)
    exact ⟨⟨fun h1 ↦ absurd (heq0.symm.trans h1) (by decide), fun h ↦ absurd h hex⟩,
      heq0.trans hsup.symm⟩

end MainTheoremsAndOpenRemark

end Papers.arxiv_2507_11469
