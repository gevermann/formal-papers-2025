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

public import Papers.arxiv_2507_11469.HellerShifts
public import Papers.arxiv_2507_11469.ProjFreeSubmodules
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Essential Permutation Surjections and Heller-Shift Exact Sequences

Formalizes Section 4.C (`\label{sec:dim2}`, Part 1, lines 2097–2190) of Henry Harman,
*"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`):

- Principally generated structure and head dimensions of indecomposable permutation `k[V₄]`-modules
  and their finite direct sums (`IsDimZeroIndec.exists_generator`,
  `kleinHead_equiv_trivialMod_of_isDimZeroIndec`, `kleinHead_finrank_of_isDimZeroIndec`,
  `kleinHead_prod`, `kleinHead_finrank_directSum_dim0`).
- **Lemma 4.13 (`lem:essPerm`, `lem_essPerm`)**: every `k[V₄]`-module `M` with `ppdim(M) = 1` admits
  an essential surjection `ψ : P' ↠ M` from a permutation module `P'` whose kernel embeds into a
  projective-free permutation module.
- **Lemma 4.14 (`lem:snake`, `lem_snake`)**: every essential surjection `φ : M' ↠ M` of
  `k[V₄]`-modules induces a short exact sequence `0 → Ω(M') → Ω(M) → ker(φ) → 0`.
- **Corollary 4.15 (`cor:SES`, `cor_SES`)**: for an indecomposable `k[V₄]`-module `M` with
  `ppdim(M) = 1`, `Ω(M)` sits in a short exact sequence `0 → P → Ω(M) → N → 0` where `N` embeds
  into a projective-free permutation module and `P` is a direct sum of summands among
  `{E_t, E_{t+1}, E_∞}` (`IsNonTrivProjFreeDimZeroIndec`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra DirectSum

universe u v w

section HeadsAndGenerators

private lemma eMod_degOne_exists_generator (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) :
    ∃ w : EMod k hσ hτ hστ f, ∀ x : EMod k hσ hτ hστ f, ∃ r : k[G], r • w = x := by
  have h1 : (f ^ 1).natDegree = 1 := by rw [pow_one, hdeg]
  have h0 : 0 < (f ^ 1).natDegree := by rw [h1]; exact zero_lt_one
  let i₀ : Fin (f ^ 1).natDegree := ⟨0, h0⟩
  let B := ePolyBasis k hσ hτ hστ hf 1
  refine ⟨ePolyU k hσ hτ hστ i₀, fun x ↦ ?_⟩
  let c₀ : k := B.repr x (Sum.inl i₀)
  let c₁ : k := B.repr x (Sum.inr i₀)
  refine ⟨c₀ • (1 : k[G]) + c₁ • aGen k σ, ?_⟩
  rw [add_smul, smul_assoc, one_smul, smul_assoc, ePolyMod_aGen_u]
  conv_rhs => rw [← B.sum_repr x, Fintype.sum_sum_type]
  have hu : (∑ i : Fin (f ^ 1).natDegree, B.repr x (Sum.inl i) • B (Sum.inl i)) =
      c₀ • ePolyU k hσ hτ hστ i₀ := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; omega)) hi)
      (fun hc ↦ absurd (Finset.mem_univ _) hc), ePolyBasis_inl]
  have hv : (∑ i : Fin (f ^ 1).natDegree, B.repr x (Sum.inr i) • B (Sum.inr i)) =
      c₁ • ePolyV k hσ hτ hστ i₀ := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; omega)) hi)
      (fun hc ↦ absurd (Finset.mem_univ _) hc), ePolyBasis_inr]
  rw [hu, hv]

private lemma exists_generator_of_equiv {R P Q : Type*} [Semiring R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (e : P ≃ₗ[R] Q) (hQ : ∃ w : Q, ∀ y : Q, ∃ r : R, r • w = y) :
    ∃ w : P, ∀ x : P, ∃ r : R, r • w = x :=
  let ⟨w, hw⟩ := hQ
  ⟨e.symm w, fun x ↦ let ⟨r, hr⟩ := hw (e x); ⟨r, by rw [← map_smul, hr, e.symm_apply_apply]⟩⟩

/-- Every indecomposable permutation `k[V₄]`-module is cyclic (principally generated over `k[V₄]`,
proof of Lemma 4.13 `lem:essPerm`). -/
theorem IsDimZeroIndec.exists_generator {k G P : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup P] [Module k[G] P] (hP : IsDimZeroIndec k hσ hτ hστ P) :
    ∃ w : P, ∀ x : P, ∃ r : k[G], r • w = x := by
  rcases hP with h | h | h | h | h <;> obtain ⟨e⟩ := h
  · refine exists_generator_of_equiv e ⟨(trivialModEquiv k G).symm 1, fun y ↦
      ⟨algebraMap k k[G] (trivialModEquiv k G y), (trivialModEquiv k G).injective ?_⟩⟩
    rw [algebraMap_smul, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  · exact exists_generator_of_equiv e (eMod_degOne_exists_generator k hσ hτ hστ Polynomial.monic_X
      Polynomial.natDegree_X)
  · have hm : (Polynomial.X + 1 : k[X]).Monic := by
      rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
    have hd : (Polynomial.X + 1 : k[X]).natDegree = 1 := by
      rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
    exact exists_generator_of_equiv e (eMod_degOne_exists_generator k hσ hτ hστ hm hd)
  · exact exists_generator_of_equiv (e.trans (eInfLinearEquivEPoly k hσ hτ hστ 1))
      (eMod_degOne_exists_generator k hτ hσ hστ.symm Polynomial.monic_X Polynomial.natDegree_X)
  · exact exists_generator_of_equiv e ⟨(1 : RegMod k G), fun y ↦
      ⟨y, show y • (1 : RegMod k G) = y from mul_one y⟩⟩

/-- Every `k[G]`-linear equivalence induces a `k[G]`-linear equivalence on heads. -/
noncomputable def headEquiv {k G M N : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k[G] M] [AddCommGroup N] [Module k[G] N] (e : M ≃ₗ[k[G]] N) :
    kleinHead k G M ≃ₗ[k[G]] kleinHead k G N where
  toFun := headMap e.toLinearMap
  invFun := headMap e.symm.toLinearMap
  left_inv z := by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp
  right_inv z := by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp
  map_add' := (headMap e.toLinearMap).map_add
  map_smul' := (headMap e.toLinearMap).map_smul

/-- The head of any indecomposable permutation `k[V₄]`-module has `k`-dimension `1` (first paragraph
of the proof of Lemma 4.13 `lem:essPerm`). -/
theorem kleinHead_finrank_of_isDimZeroIndec {k G P : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hP : IsDimZeroIndec k hσ hτ hστ P) :
    Module.finrank k (kleinHead k G P) = 1 := by
  obtain ⟨w, hw⟩ := hP.exists_generator
  have hsurj : Function.Surjective ((headMap (homFromReg k (G := G) w)).restrictScalars k) :=
    fun z ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨r, rfl⟩ := hw x
      exact ⟨Submodule.Quotient.mk r, rfl⟩
  have : Finite G := IsKleinFour.instFinite
  have : FiniteDimensional k (RegMod k G) := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  have : FiniteDimensional k P := (hP.isPermModule k hσ hτ hστ).finiteDimensional
  have hle : Module.finrank k (kleinHead k G P) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq (kleinHead_finrank_regMod k G)
  have hntP : Nontrivial P :=
    (TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isCompl.mp
      (hP.isIndecomposableModule k hσ hτ hστ)).1
  have hlt : Submodule.map (kleinRad k G P).mkQ (⊥ : Submodule k[G] P) < ⊤ :=
    (kleinHeadMkQ_isEssentialSurjection k G P).2 ⊥ bot_lt_top
  rw [Submodule.map_bot] at hlt
  obtain ⟨z, _, hz0⟩ := IsConcreteLE.exists_of_lt hlt
  have : Nontrivial (kleinHead k G P) := ⟨⟨z, 0, fun h ↦ hz0 (h ▸ zero_mem _)⟩⟩
  have hpos : 0 < Module.finrank k (kleinHead k G P) := Module.finrank_pos
  omega

/-- The head of any indecomposable permutation `k[V₄]`-module is isomorphic to the trivial module
`k` (first sentence of the proof of Lemma 4.13 `lem:essPerm`). -/
theorem kleinHead_equiv_trivialMod_of_isDimZeroIndec {k G P : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    (hP : IsDimZeroIndec k hσ hτ hστ P) :
    Nonempty (kleinHead k G P ≃ₗ[k[G]] TrivialMod k G) := by
  have hfin : Module.finrank k (kleinHead k G P) = 1 := kleinHead_finrank_of_isDimZeroIndec hP
  have hnt : Nontrivial (kleinHead k G P) := Module.nontrivial_of_finrank_eq_succ hfin
  have : FiniteDimensional k P := (hP.isPermModule k hσ hτ hστ).finiteDimensional
  have hsimp : IsSimpleModule k[G] (kleinHead k G P) :=
    (isSimpleModule_iff k[G] _).mpr ⟨fun S ↦ by
      rcases eq_or_ne S ⊥ with rfl | hne
      · exact Or.inl rfl
      · right
        have hntS : Nontrivial (S.restrictScalars k) :=
          Submodule.nontrivial_iff_ne_bot.mpr fun hb ↦
            hne ((Submodule.restrictScalars_inj k k[G] (kleinHead k G P)).mp hb)
        have hposS : 0 < Module.finrank k (S.restrictScalars k) := Module.finrank_pos
        have hleS : Module.finrank k (S.restrictScalars k) ≤ 1 :=
          (Submodule.finrank_le (S.restrictScalars k)).trans_eq hfin
        exact (Submodule.restrictScalars_inj k k[G] (kleinHead k G P)).mp
          (Submodule.eq_top_of_finrank_eq ((by omega) :
            Module.finrank k (S.restrictScalars k) = Module.finrank k (kleinHead k G P)))⟩
  exact (klein_isSimpleModule_iff_trivial k).mp hsimp

/-- Canonical `k[G]`-linear equivalence `hd(M × N) ≃ₗ[k[G]] hd(M) × hd(N)`. -/
noncomputable def kleinHeadProdEquiv {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N] :
    kleinHead k G (M × N) ≃ₗ[k[G]] kleinHead k G M × kleinHead k G N :=
  let fwd : kleinHead k G (M × N) →ₗ[k[G]] kleinHead k G M × kleinHead k G N :=
    (headMap (LinearMap.fst k[G] M N)).prod (headMap (LinearMap.snd k[G] M N))
  let bwd : kleinHead k G M × kleinHead k G N →ₗ[k[G]] kleinHead k G (M × N) :=
    headMap (LinearMap.inl k[G] M N) ∘ₗ LinearMap.fst k[G] _ _ +
      headMap (LinearMap.inr k[G] M N) ∘ₗ LinearMap.snd k[G] _ _
  { toFun := fwd
    invFun := bwd
    left_inv := fun z ↦ by
      obtain ⟨⟨m, n⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      simp [fwd, bwd, ← Submodule.Quotient.mk_add]
    right_inv := fun ⟨zm, zn⟩ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ zm
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ zn
      simp [fwd, bwd, ← Submodule.Quotient.mk_add]
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul }

/-- Additivity of `kleinHead` over binary products. -/
theorem kleinHead_prod {k G M N : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k[G] M] [AddCommGroup N] [Module k[G] N] :
    Nonempty (kleinHead k G (M × N) ≃ₗ[k[G]] kleinHead k G M × kleinHead k G N) :=
  ⟨kleinHeadProdEquiv⟩

private lemma kleinHead_finrank_fin_pi {k G : Type*} [Field k] [Group G] :
    ∀ {n : ℕ} (P : Fin n → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
      [∀ i, Module k[G] (P i)] [∀ i, IsScalarTower k k[G] (P i)]
      [∀ i, FiniteDimensional k (P i)],
      Module.finrank k (kleinHead k G (∀ i : Fin n, P i)) =
        ∑ i : Fin n, Module.finrank k (kleinHead k G (P i))
  | 0, P, _, _, _, _, _ => by
    have : Subsingleton (∀ i : Fin 0, P i) := ⟨fun a b ↦ funext fun i ↦ i.elim0⟩
    simp [Module.finrank_zero_of_subsingleton]
  | n + 1, P, _, _, _, _, _ => by
    let e : (∀ i : Fin (n + 1), P i) ≃ₗ[k[G]]
        (∀ i : Fin n, P i.castSucc) × P (Fin.last n) :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last n))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun ⟨f, x⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [(((headEquiv e).trans kleinHeadProdEquiv).restrictScalars k).finrank_eq,
      Module.finrank_prod, kleinHead_finrank_fin_pi (fun i : Fin n ↦ P i.castSucc),
      Fin.sum_univ_castSucc]

/-- The `k`-dimension of the head of a finite direct sum of indecomposable permutation
`k[V₄]`-modules equals the number of summands (proof of Lemma 4.13 `lem:essPerm`). -/
theorem kleinHead_finrank_directSum_dim0 {k G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {n : ℕ} {P : Fin n → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    [∀ i, Module k[G] (P i)] [∀ i, IsScalarTower k k[G] (P i)]
    (hP : ∀ i : Fin n, IsDimZeroIndec k hσ hτ hστ (P i)) :
    Module.finrank k (kleinHead k G (⨁ i : Fin n, P i)) = n := by
  classical
  have : ∀ i, FiniteDimensional k (P i) :=
    fun i ↦ ((hP i).isPermModule k hσ hτ hστ).finiteDimensional
  rw [((headEquiv (DirectSum.linearEquivFunOnFintype k[G] (Fin n) P)).restrictScalars k).finrank_eq,
    kleinHead_finrank_fin_pi P]
  simp [fun i ↦ kleinHead_finrank_of_isDimZeroIndec (hP i)]

end HeadsAndGenerators

section EssentialPermLemma

/-- **Lemma 4.13 (`lem:essPerm`)**: Let `M` be a `k[V₄]`-module with `ppdim(M) = 1`. Then there
exists an essential surjection `ψ : P' ↠ M` such that `P'` is a permutation module and `ker(ψ)`
embeds as a submodule into a projective-free permutation module `Q`. -/
theorem lem_essPerm {k : Type u} {G : Type v} {M : Type w} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hM : ppdim k G M = 1) :
    ∃ (P' : Type u) (_ : AddCommGroup P') (_ : Module k P') (_ : Module k[G] P')
      (_ : IsScalarTower k k[G] P') (ψ : P' →ₗ[k[G]] M)
      (Q : Type u) (_ : AddCommGroup Q) (_ : Module k Q) (_ : Module k[G] Q)
      (_ : IsScalarTower k k[G] Q) (ι : LinearMap.ker ψ →ₗ[k[G]] Q),
      IsPermModule k G P' ∧ IsEssentialSurjection ψ ∧
      IsPermModule k G Q ∧ IsProjFree k G Q ∧ Function.Injective ι := by
  classical
  have hle : ppdim k G M ≤ (1 : ℕ) := by rw [hM]; exact le_rfl
  obtain ⟨P, _, _, _, _, φ, hP, hφ_surj, hKer⟩ := (ppdim_le_iff_hasPermDimLE 1).mp hle
  let _ : FiniteDimensional k P := hP.finiteDimensional
  let _ : FiniteDimensional k M := Module.Finite.of_surjective (φ.restrictScalars k) hφ_surj
  obtain ⟨Kpf, Kproj, hCompl, hKpfPerm, hKpfPF, hKprojProj⟩ := exists_projFree_perm_compl hKer
  have hKprojInj : Module.Injective k[G] Kproj :=
    (klein_moduleProjective_iff_moduleInjective Kproj).mp hKprojProj
  let j : Kproj →ₗ[k[G]] P := (LinearMap.ker φ).subtype ∘ₗ Kproj.subtype
  have hj_inj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨r, hr⟩ := hKprojInj.out j hj_inj LinearMap.id
  let P₀ : Submodule k[G] P := LinearMap.ker r
  let p₀ : P →ₗ[k[G]] P₀ :=
    (LinearMap.id - j ∘ₗ r).codRestrict P₀ fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        map_sub, hr (r x), LinearMap.id_apply, sub_self]
  have hp₀_id : p₀.comp P₀.subtype = LinearMap.id := LinearMap.ext fun y ↦ Subtype.ext <| by
    change y.1 - j (r y.1) = y.1
    rw [LinearMap.mem_ker.mp y.2, map_zero, sub_zero]
  have hP₀Perm : IsPermModule k G P₀ := hP.of_retract P₀.subtype p₀ hp₀_id
  let φ₀ : P₀ →ₗ[k[G]] M := φ ∘ₗ P₀.subtype
  have hφ₀_surj : Function.Surjective φ₀ := fun m ↦ by
    obtain ⟨x, rfl⟩ := hφ_surj m
    refine ⟨p₀ x, ?_⟩
    change φ (x - j (r x)) = φ x
    rw [map_sub, show φ (j (r x)) = 0 from (r x : LinearMap.ker φ).2, sub_zero]
  let kerInc₀ : LinearMap.ker φ₀ →ₗ[k[G]] LinearMap.ker φ :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toKpf : LinearMap.ker φ₀ →ₗ[k[G]] Kpf :=
    LinearMap.fst k[G] Kpf Kproj ∘ₗ (Kpf.prodEquivOfIsCompl Kproj hCompl).symm.toLinearMap ∘ₗ
      kerInc₀
  have htoKpf_inj : Function.Injective toKpf := (injective_iff_map_eq_zero toKpf).mpr fun z hz ↦ by
    have hmem : kerInc₀ z ∈ Kproj :=
      (Kpf.prodEquivOfIsCompl_symm_apply_fst_eq_zero Kproj hCompl).mp hz
    let kz : Kproj := ⟨kerInc₀ z, hmem⟩
    have hjz : j kz = z.1.1 := rfl
    have hkz0 : kz = 0 := by
      calc kz = r (j kz) := (hr kz).symm
        _ = r z.1.1 := congrArg r hjz
        _ = 0 := LinearMap.mem_ker.mp z.1.2
    have hz0 : z.1.1 = 0 := hjz.symm.trans (by rw [hkz0, map_zero])
    exact Subtype.ext (Subtype.ext hz0)
  let _ : FiniteDimensional k P₀ := hP₀Perm.finiteDimensional
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  obtain ⟨n, Pi, _, _, _, _, hPi, ⟨eDS⟩⟩ := (isPermModule_iff_directSum_dim0 k hσ hτ hστ).mp hP₀Perm
  choose w hw using fun i : Fin n ↦ (hPi i).exists_generator
  let v : Fin n → kleinHead k G M := fun i ↦
    (kleinRad k G M).mkQ (φ₀ (eDS.symm (DirectSum.lof k[G] (Fin n) Pi i (w i))))
  have hspan_v : Submodule.span k (Set.range v) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨p₀_m, rfl⟩ := hφ₀_surj m
    rw [← eDS.symm_apply_apply p₀_m]
    change (kleinRad k G M).mkQ (φ₀ (eDS.symm (eDS p₀_m))) ∈ Submodule.span k (Set.range v)
    induction eDS p₀_m using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      obtain ⟨ry, rfl⟩ := hw i y
      change (kleinRad k G M).mkQ (φ₀ (eDS.symm (DirectSum.lof k[G] (Fin n) Pi i (ry • w i)))) ∈ _
      have hsmul : (kleinRad k G M).mkQ (φ₀ (eDS.symm (DirectSum.lof k[G] (Fin n) Pi i
          (ry • w i)))) = ry • v i := by
        rw [LinearMap.map_smul, map_smul, map_smul, map_smul]
      rw [hsmul]
      obtain ⟨c, rfl, -⟩ := klein_basis_decomp k hσ hτ hστ ry
      have hrad : (c 0 • (1 : k[G]) + c 1 • aGen k σ + c 2 • bGen k τ +
          c 3 • (aGen k σ * bGen k τ)) • v i = c 0 • v i := by
        simp [add_smul, smul_assoc, mul_smul]
      rw [hrad]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    | add _ _ h1 h2 =>
      simp only [map_add]
      exact Submodule.add_mem _ h1 h2
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent k (Set.range v)
  choose idx hidx using fun x : b ↦ hb_sub x.2
  have hidx_inj : Function.Injective idx := fun x y hxy ↦
    Subtype.ext ((hidx x).symm.trans ((congrArg v hxy).trans (hidx y)))
  let _ : Finite b := Finite.of_injective idx hidx_inj
  let _ : Fintype b := Fintype.ofFinite b
  let m := Fintype.card b
  let eFin : Fin m ≃ b := (Fintype.equivFin b).symm
  let f : Fin m → Fin n := idx ∘ eFin
  have hf_inj : Function.Injective f := hidx_inj.comp eFin.injective
  have hvf : v ∘ f = Subtype.val ∘ eFin := funext fun j ↦ hidx (eFin j)
  have hvf_span : Submodule.span k (Set.range (v ∘ f)) = ⊤ := by
    rw [hvf, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe_subtype,
      Set.ofPred_mem_eq, hb_span, hspan_v]
  let B_head : Module.Basis (Fin m) k (kleinHead k G M) :=
    Module.Basis.mk (hvf ▸ hb_li.comp eFin eFin.injective) (le_of_eq hvf_span.symm)
  have hfinM : Module.finrank k (kleinHead k G M) = m :=
    (Module.finrank_eq_card_basis B_head).trans (Fintype.card_fin m)
  let P' : Type u := ⨁ j : Fin m, Pi (f j)
  have hP'Perm : IsPermModule k G P' :=
    isPermModule_of_directSum_dim0 k hσ hτ hστ (fun j ↦ hPi (f j)) (LinearEquiv.refl k[G] P')
  let _ : FiniteDimensional k P' := hP'Perm.finiteDimensional
  let dsMap : P' →ₗ[k[G]] ⨁ i : Fin n, Pi i :=
    DirectSum.toModule k[G] (Fin m) _ fun j ↦ DirectSum.lof k[G] (Fin n) Pi (f j)
  let incDS : P' →ₗ[k[G]] P₀ := eDS.symm.toLinearMap ∘ₗ dsMap
  have hcomp_ds : ∀ (x : P') (j : Fin m),
      DirectSum.component k[G] (Fin n) Pi (f j) (dsMap x) =
        DirectSum.component k[G] (Fin m) (fun j' ↦ Pi (f j')) j x := by
    intro x j
    induction x using DirectSum.induction_on with
    | zero => simp
    | of j' y =>
      change DirectSum.component k[G] (Fin n) Pi (f j)
          (dsMap (DirectSum.lof k[G] (Fin m) (fun j' ↦ Pi (f j')) j' y)) =
        DirectSum.component k[G] (Fin m) (fun j' ↦ Pi (f j')) j
          (DirectSum.lof k[G] (Fin m) (fun j' ↦ Pi (f j')) j' y)
      rw [DirectSum.toModule_lof]
      by_cases h : j' = j
      · subst h; simp [DirectSum.component.lof_self]
      · have hfj : f j' ≠ f j := fun heq ↦ h (hf_inj heq)
        simp [DirectSum.component.of, h, hfj]
    | add _ _ h1 h2 => simp [map_add, h1, h2]
  have hincDS_inj : Function.Injective incDS :=
    eDS.symm.injective.comp ((injective_iff_map_eq_zero dsMap).mpr fun x hx ↦
      DirectSum.ext_iff.mpr fun j ↦ by
        change DirectSum.component k[G] (Fin m) (fun j' ↦ Pi (f j')) j x = 0
        rw [← hcomp_ds x j, hx, map_zero])
  let ψ : P' →ₗ[k[G]] M := φ₀ ∘ₗ incDS
  have hmap_top : Submodule.map (kleinRad k G M).mkQ (LinearMap.range ψ) = ⊤ := by
    suffices hres : (Submodule.map (kleinRad k G M).mkQ (LinearMap.range ψ)).restrictScalars k =
        ⊤ from (Submodule.restrictScalars_inj k k[G] (kleinHead k G M)).mp hres
    rw [eq_top_iff, ← hvf_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨ψ (DirectSum.lof k[G] (Fin m) (fun j ↦ Pi (f j)) j (w (f j))), ⟨_, rfl⟩, ?_⟩
    change (kleinRad k G M).mkQ (φ₀ (eDS.symm (dsMap
        (DirectSum.lof k[G] (Fin m) (fun j ↦ Pi (f j)) j (w (f j)))))) = v (f j)
    rw [DirectSum.toModule_lof]
  have hψ_surj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    exact ((kleinHeadMkQ_isEssentialSurjection k G M).2 _ (lt_top_iff_ne_top.mpr hne)).ne hmap_top
  have hψ_ess : IsEssentialSurjection ψ := by
    rw [isEssentialSurjection_iff_finrank_head_eq hψ_surj, hfinM]
    exact kleinHead_finrank_directSum_dim0 (fun j ↦ hPi (f j))
  let kerMap : LinearMap.ker ψ →ₗ[k[G]] LinearMap.ker φ₀ :=
    { toFun := fun z ↦ ⟨incDS z.1, z.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add incDS _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul incDS _ _) }
  have hkerMap_inj : Function.Injective kerMap :=
    fun _ _ h ↦ Subtype.ext (hincDS_inj (congrArg Subtype.val h))
  exact ⟨P', inferInstance, inferInstance, inferInstance, inferInstance, ψ,
    Kpf, inferInstance, inferInstance, inferInstance, inferInstance, toKpf ∘ₗ kerMap,
    hP'Perm, hψ_ess, hKpfPerm, hKpfPF, htoKpf_inj.comp hkerMap_inj⟩

end EssentialPermLemma

section SnakeLemma

/-- Composing a projective cover of `M'` with an essential surjection `φ : M' ↠ M` yields a
projective cover of `M` (proof of Lemma 4.14 `lem:snake`). -/
theorem isProjectiveCover_comp_of_isEssentialSurjection {k G M' M : Type*} [Field k]
    [Group G] [IsKleinFour G] [AddCommGroup M'] [Module k[G] M']
    [AddCommGroup M] [Module k[G] M] {φ : M' →ₗ[k[G]] M} (hφ : IsEssentialSurjection φ) :
    TauCeti.IsProjectiveCover (φ ∘ₗ projCoverMap k G M') := by
  obtain ⟨hproj, hess⟩ := (isProjectiveCover_iff_essential (projCoverMap k G M')).mp
    (projCoverMap_isProjectiveCover k G M')
  exact (isProjectiveCover_iff_essential _).mpr ⟨hproj, hφ.comp hess⟩

/-- **Lemma 4.14 (`lem:snake`)**: Let `φ : M' ↠ M` be an essential surjection of `k[V₄]`-modules.
Then there exists a short exact sequence `0 → Ω(M') → Ω(M) → ker(φ) → 0`. -/
theorem lem_snake {k G M' M : Type*} [Field k] [Group G] [IsKleinFour G]
    [AddCommGroup M'] [Module k[G] M'] [AddCommGroup M] [Module k[G] M]
    {φ : M' →ₗ[k[G]] M} (hφ : IsEssentialSurjection φ) :
    ∃ (ι : HellerShift k G M' →ₗ[k[G]] HellerShift k G M)
      (π : HellerShift k G M →ₗ[k[G]] LinearMap.ker φ),
      Function.Injective ι ∧ Function.Exact ι π ∧ Function.Surjective π := by
  let ψ := projCoverMap k G M'
  obtain ⟨eM⟩ := hellerShift_equiv_ker_of_isProjectiveCover
    (isProjectiveCover_comp_of_isEssentialSurjection hφ)
  let eM' := hellerShiftEquivKer k G M'
  let inc : LinearMap.ker ψ →ₗ[k[G]] LinearMap.ker (φ ∘ₗ ψ) :=
    { toFun := fun x ↦ ⟨x.1, by simp [LinearMap.mem_ker.mp x.2]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let pr : LinearMap.ker (φ ∘ₗ ψ) →ₗ[k[G]] LinearMap.ker φ :=
    { toFun := fun x ↦ ⟨ψ x.1, x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul ψ _ _) }
  have hinc_inj : Function.Injective inc := fun x₁ x₂ h ↦
    Subtype.ext (congrArg (Subtype.val : LinearMap.ker (φ ∘ₗ ψ) → _) h)
  have hpr_surj : Function.Surjective pr := fun ⟨y, hy⟩ ↦ by
    obtain ⟨p, rfl⟩ := (projCoverMap_isProjectiveCover k G M').surjective y
    exact ⟨⟨p, hy⟩, rfl⟩
  refine ⟨eM.toLinearMap ∘ₗ inc ∘ₗ eM'.toLinearMap, pr ∘ₗ eM.symm.toLinearMap,
    eM.injective.comp (hinc_inj.comp eM'.injective), fun w ↦ ?_,
    hpr_surj.comp eM.symm.surjective⟩
  change pr (eM.symm w) = 0 ↔ ∃ u, eM (inc (eM' u)) = w
  rw [Subtype.ext_iff]
  change ψ (eM.symm w).1 = 0 ↔ _
  exact ⟨fun hw ↦ ⟨eM'.symm ⟨(eM.symm w).1, hw⟩, by simp [inc]⟩,
    fun ⟨u, hu⟩ ↦ by rw [← hu, eM.symm_apply_apply]; exact (eM' u).2⟩

end SnakeLemma

section ShortExactCorollary

/-- Predicate characterizing the three 2-dimensional non-trivial projective-free indecomposable
permutation `k[V₄]`-modules `{E_t, E_{t+1}, E_∞}` (Corollary 4.15 `cor:SES`). -/
def IsNonTrivProjFreeDimZeroIndec (k : Type*) {G : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ Polynomial.X) ∨
  Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ (Polynomial.X + 1)) ∨
  Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ 1)

section NonTrivProjFreeProps
variable {k G M N : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} [AddCommGroup M] [Module k[G] M]

lemma IsNonTrivProjFreeDimZeroIndec.of_linearEquiv [AddCommGroup N] [Module k[G] N]
    (hM : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ M) (e : M ≃ₗ[k[G]] N) :
    IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ N := by
  rcases hM with h | h | h <;> obtain ⟨e'⟩ := h
  exacts [Or.inl ⟨e.symm.trans e'⟩, Or.inr (Or.inl ⟨e.symm.trans e'⟩),
    Or.inr (Or.inr ⟨e.symm.trans e'⟩)]

lemma IsNonTrivProjFreeDimZeroIndec.isProjFreeDimZeroIndec
    (hM : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ M) :
    IsProjFreeDimZeroIndec k hσ hτ hστ M :=
  Or.inr hM

theorem IsNonTrivProjFreeDimZeroIndec.isPermModule [Module k M] [IsScalarTower k k[G] M]
    (hM : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ M) : IsPermModule k G M :=
  hM.isProjFreeDimZeroIndec.isPermModule

theorem IsNonTrivProjFreeDimZeroIndec.isIndecomposableModule
    (hM : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ M) :
    TauCeti.IsIndecomposableModule k[G] M :=
  hM.isProjFreeDimZeroIndec.isIndecomposableModule

/-- Each of `{E_t, E_{t+1}, E_∞}` is fixed up to isomorphism by the Heller shift `Ω` (proof of
Corollary 4.15 `cor:SES`). -/
theorem IsNonTrivProjFreeDimZeroIndec.hellerShift_equiv
    (hM : IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ M) :
    Nonempty (HellerShift k G M ≃ₗ[k[G]] M) := by
  rcases hM with h | h | h <;> obtain ⟨e⟩ := h
  · obtain ⟨e₁⟩ := hellerShift_congr e
    obtain ⟨e₀⟩ := hellerShift_ePolyMod k hσ hτ hστ Polynomial.monic_X (n := 1) (by simp)
    exact ⟨e₁.trans (e₀.trans e.symm)⟩
  · obtain ⟨e₁⟩ := hellerShift_congr e
    have hm : (Polynomial.X + 1 : k[X]).Monic := by
      rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
    have hd : 0 < ((Polynomial.X + 1 : k[X]) ^ 1).natDegree := by
      rw [pow_one, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]; exact zero_lt_one
    obtain ⟨e₀⟩ := hellerShift_ePolyMod k hσ hτ hστ hm hd
    exact ⟨e₁.trans (e₀.trans e.symm)⟩
  · obtain ⟨e₁⟩ := hellerShift_congr e
    obtain ⟨e₀⟩ := hellerShift_eInfMod k hσ hτ hστ (n := 1) le_rfl
    exact ⟨e₁.trans (e₀.trans e.symm)⟩

end NonTrivProjFreeProps

private lemma hellerShift_fin_pi {k G : Type*} [Field k] [Group G] [IsKleinFour G] :
    ∀ {m : ℕ} (P : Fin m → Type*) [∀ j, AddCommGroup (P j)] [∀ j, Module k[G] (P j)],
      Nonempty (HellerShift k G (∀ j : Fin m, P j) ≃ₗ[k[G]] ∀ j : Fin m, HellerShift k G (P j))
  | 0, P, _, _ => by
    have : Subsingleton (∀ j : Fin 0, P j) := ⟨fun a b ↦ funext fun j ↦ j.elim0⟩
    have : Subsingleton (∀ j : Fin 0, HellerShift k G (P j)) :=
      ⟨fun a b ↦ funext fun j ↦ j.elim0⟩
    have hproj : Module.Projective k[G] (∀ j : Fin 0, P j) :=
      Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → k[G]) _)
    have : Subsingleton (HellerShift k G (∀ j : Fin 0, P j)) :=
      hellerShift_subsingleton_of_projective hproj
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | m + 1, P, _, _ => by
    let e : (∀ j : Fin (m + 1), P j) ≃ₗ[k[G]]
        (∀ j : Fin m, P j.castSucc) × P (Fin.last m) :=
      { toFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ funext fun j ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
        right_inv := fun ⟨f, x⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eH : ((∀ j : Fin m, HellerShift k G (P j.castSucc)) × HellerShift k G (P (Fin.last m)))
        ≃ₗ[k[G]] (∀ j : Fin (m + 1), HellerShift k G (P j)) :=
      { toFun := fun p ↦ Fin.snoc (α := fun j ↦ HellerShift k G (P j)) p.1 p.2
        invFun := fun f ↦ (fun j ↦ f j.castSucc, f (Fin.last m))
        left_inv := fun ⟨f, x⟩ ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
        right_inv := fun f ↦ funext fun j ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
        map_add' := fun ⟨f₁, x₁⟩ ⟨f₂, x₂⟩ ↦ funext fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
        map_smul' := fun r ⟨f, x⟩ ↦ funext fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp }
    obtain ⟨e₁⟩ := hellerShift_congr e
    obtain ⟨e₂⟩ := hellerShift_prod (k := k) (G := G)
      (M := ∀ j : Fin m, P j.castSucc) (N := P (Fin.last m))
    obtain ⟨e₃⟩ := hellerShift_fin_pi (k := k) (G := G) (fun j : Fin m ↦ P j.castSucc)
    exact ⟨e₁.trans (e₂.trans ((LinearEquiv.prodCongr e₃ (LinearEquiv.refl _ _)).trans eH))⟩

/-- Additivity of the Heller shift over finite direct sums of `k[V₄]`-modules. -/
theorem hellerShift_directSum {k G ι : Type*} [Field k] [Group G] [IsKleinFour G] [Finite ι]
    (P : ι → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k[G] (P i)] :
    Nonempty (HellerShift k G (⨁ i, P i) ≃ₗ[k[G]] ⨁ i, HellerShift k G (P i)) := by
  classical
  cases nonempty_fintype ι
  let eFin := Fintype.equivFin ι
  let e₁ : (⨁ i, P i) ≃ₗ[k[G]] ∀ j : Fin (Fintype.card ι), P (eFin.symm j) :=
    (DirectSum.linearEquivFunOnFintype k[G] ι P).trans
      (LinearEquiv.piCongrLeft k[G] P eFin.symm).symm
  let e₂ : (∀ j : Fin (Fintype.card ι), HellerShift k G (P (eFin.symm j))) ≃ₗ[k[G]]
      ⨁ i, HellerShift k G (P i) :=
    (LinearEquiv.piCongrLeft k[G] (fun i ↦ HellerShift k G (P i)) eFin.symm).trans
      (DirectSum.linearEquivFunOnFintype k[G] ι (fun i ↦ HellerShift k G (P i))).symm
  obtain ⟨ec⟩ := hellerShift_congr e₁
  obtain ⟨ep⟩ := hellerShift_fin_pi (k := k) (G := G) (fun j ↦ P (eFin.symm j))
  exact ⟨ec.trans (ep.trans e₂)⟩

/-- **Corollary 4.15 (`cor:SES`)**: Let `M` be an indecomposable `k[V₄]`-module with
`ppdim(M) = 1`. Then there exists a short exact sequence `0 → ⨁ i, S i → Ω(M) → N → 0` where `N`
embeds into a projective-free permutation module `Q` and every summand `S i` is isomorphic to one
of `E_t`, `E_{t+1}`, or `E_∞`. -/
theorem cor_SES {k : Type u} {G : Type v} {M : Type w} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hIndec : TauCeti.IsIndecomposableModule k[G] M) (hM : ppdim k G M = 1) :
    ∃ (r : ℕ) (S : Fin r → Type u) (_ : ∀ i, AddCommGroup (S i))
      (_ : ∀ i, Module k (S i)) (_ : ∀ i, Module k[G] (S i))
      (_ : ∀ i, IsScalarTower k k[G] (S i))
      (N : Type u) (_ : AddCommGroup N) (_ : Module k N) (_ : Module k[G] N)
      (_ : IsScalarTower k k[G] N)
      (Q : Type u) (_ : AddCommGroup Q) (_ : Module k Q) (_ : Module k[G] Q)
      (_ : IsScalarTower k k[G] Q)
      (ιP : (⨁ i, S i) →ₗ[k[G]] HellerShift k G M)
      (πN : HellerShift k G M →ₗ[k[G]] N)
      (ιQ : N →ₗ[k[G]] Q),
      (∀ i, IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ (S i)) ∧
      IsPermModule k G Q ∧ IsProjFree k G Q ∧
      Function.Injective ιP ∧ Function.Exact ιP πN ∧ Function.Surjective πN ∧
      Function.Injective ιQ := by
  classical
  obtain ⟨P', _, _, _, _, ψ, Q, _, _, _, _, ιQ, hP'Perm, hψ, hQPerm, hQPF, hιQ⟩ :=
    lem_essPerm hM
  obtain ⟨ι, πN, hι, hex, hπN⟩ := lem_snake hψ
  let _ : FiniteDimensional k P' := hP'Perm.finiteDimensional
  obtain ⟨m, Pj, _, _, _, _, hPj, ⟨eDS⟩⟩ := (isPermModule_iff_directSum_dim0 k hσ hτ hστ).mp hP'Perm
  have hNotTrivM : ¬ Nonempty (M ≃ₗ[k[G]] TrivialMod k G) := fun ⟨eT⟩ ↦ by
    have h0 : ppdim k G M = 0 := (ppdim_eq_of_linearEquiv eT).trans (ppdim_trivial_eq_zero k)
    rw [hM] at h0; exact (one_ne_zero (α := ℕ∞)) h0
  have hNoTrivSummand : ∀ j : Fin m, ¬ Nonempty (Pj j ≃ₗ[k[G]] TrivialMod k G) :=
    fun j ⟨ej⟩ ↦ by
      let t₁ : TrivialMod k G := (trivialModEquiv k G).symm 1
      have ht₁_ne : t₁ ≠ 0 := fun h0 ↦
        (one_ne_zero (α := k)) (by simpa [t₁] using congrArg (trivialModEquiv k G) h0)
      let incj : TrivialMod k G →ₗ[k[G]] P' :=
        eDS.symm.toLinearMap ∘ₗ DirectSum.lof k[G] (Fin m) Pj j ∘ₗ ej.symm.toLinearMap
      let retj : P' →ₗ[k[G]] TrivialMod k G :=
        ej.toLinearMap ∘ₗ DirectSum.component k[G] (Fin m) Pj j ∘ₗ eDS.toLinearMap
      have hri : retj (incj t₁) = t₁ := by simp [incj, retj, DirectSum.component.lof_self]
      have : IsSimpleModule k[G] (TrivialMod k G) := klein_isSimpleModule_trivial k
      have hradT : kleinRad k G (TrivialMod k G) = ⊥ :=
        IsSimpleModule.jacobson_eq_bot k[G] (TrivialMod k G)
      have hx₀_not_rad : incj t₁ ∉ kleinRad k G P' := fun hmem ↦
        ht₁_ne (hri.symm.trans ((Submodule.mem_bot k[G]).mp
          (hradT ▸ Module.le_comap_jacobson retj hmem)))
      have hmk_ne : (kleinRad k G P').mkQ (incj t₁) ≠ 0 :=
        fun h0 ↦ hx₀_not_rad ((Submodule.Quotient.mk_eq_zero _).mp h0)
      have haψ : aGen k σ • ψ (incj t₁) = 0 := by
        rw [← ψ.map_smul, ← incj.map_smul, trivialMod_aGen_smul, map_zero, map_zero]
      have hbψ : bGen k τ • ψ (incj t₁) = 0 := by
        rw [← ψ.map_smul, ← incj.map_smul, trivialMod_bGen_smul, map_zero, map_zero]
      have hψ_rad : ψ (incj t₁) ∈ kleinRad k G M :=
        kleinSocle_le_kleinRad_of_isIndecomposable hσ hτ hστ hIndec hNotTrivM _ haψ hbψ
      have hhead0 : headMap ψ ((kleinRad k G P').mkQ (incj t₁)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hψ_rad
      exact hmk_ne (((isEssentialSurjection_iff_bijective_headMap ψ).mp hψ).1
        (hhead0.trans (map_zero _).symm))
  let keep : Fin m → Prop := fun j ↦ IsNonTrivProjFreeDimZeroIndec k hσ hτ hστ (Pj j)
  have hSubOrKeep : ∀ j : Fin m, ¬ keep j → Subsingleton (HellerShift k G (Pj j)) :=
    fun j hnk ↦ by
      rcases hPj j with hT | hEt | hEt1 | hEinf | hReg
      · exact absurd hT (hNoTrivSummand j)
      · exact absurd (Or.inl hEt) hnk
      · exact absurd (Or.inr (Or.inl hEt1)) hnk
      · exact absurd (Or.inr (Or.inr hEinf)) hnk
      · obtain ⟨eReg⟩ := hReg
        exact hellerShift_subsingleton_of_projective (Module.Projective.of_equiv eReg.symm)
  let A := { j : Fin m // keep j }
  let r := Fintype.card A
  let eFin : A ≃ Fin r := Fintype.equivFin A
  let S : Fin r → Type u := fun i ↦ Pj (eFin.symm i).1
  let fwdW : (⨁ a : A, HellerShift k G (Pj a.1)) →ₗ[k[G]] ⨁ j : Fin m, HellerShift k G (Pj j) :=
    DirectSum.toModule k[G] A _ fun a ↦
      DirectSum.lof k[G] (Fin m) (fun j ↦ HellerShift k G (Pj j)) a.1
  let bwdW : (⨁ j : Fin m, HellerShift k G (Pj j)) →ₗ[k[G]] ⨁ a : A, HellerShift k G (Pj a.1) :=
    DirectSum.toModule k[G] (Fin m) _ fun j ↦
      if hj : keep j then
        DirectSum.lof k[G] A (fun a ↦ HellerShift k G (Pj a.1)) ⟨j, hj⟩
      else 0
  have hbfW : bwdW.comp fwdW = LinearMap.id :=
    DirectSum.linearMap_ext k[G] fun a ↦ LinearMap.ext fun w ↦ by
      simp [fwdW, bwdW, a.2]; rfl
  have hfbW : fwdW.comp bwdW = LinearMap.id :=
    DirectSum.linearMap_ext k[G] fun j ↦ LinearMap.ext fun w ↦ by
      by_cases hj : keep j
      · simp [fwdW, bwdW, hj]
      · have : Subsingleton (HellerShift k G (Pj j)) := hSubOrKeep j hj
        rw [Subsingleton.elim w 0, map_zero, map_zero]
  let eW : (⨁ a : A, HellerShift k G (Pj a.1)) ≃ₗ[k[G]] ⨁ j : Fin m, HellerShift k G (Pj j) :=
    { toFun := fwdW
      invFun := bwdW
      left_inv := fun x ↦ LinearMap.congr_fun hbfW x
      right_inv := fun y ↦ LinearMap.congr_fun hfbW y
      map_add' := fwdW.map_add
      map_smul' := fwdW.map_smul }
  obtain ⟨eH_P'⟩ := hellerShift_congr eDS
  obtain ⟨eH_DS⟩ := hellerShift_directSum (k := k) (G := G) Pj
  let eA : (⨁ a : A, Pj a.1) ≃ₗ[k[G]] ⨁ a : A, HellerShift k G (Pj a.1) :=
    DFinsupp.mapRange.linearEquiv fun a : A ↦ a.2.hellerShift_equiv.some.symm
  let eP : (⨁ i : Fin r, S i) ≃ₗ[k[G]] HellerShift k G P' :=
    (DirectSum.lequivCongrLeft k[G] eFin).symm.trans
      (eA.trans (eW.trans (eH_DS.symm.trans eH_P'.symm)))
  refine ⟨r, S, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.ker ψ, inferInstance, inferInstance, inferInstance, inferInstance,
    Q, inferInstance, inferInstance, inferInstance, inferInstance,
    ι ∘ₗ eP.toLinearMap, πN, ιQ, fun i ↦ (eFin.symm i).2, hQPerm, hQPF,
    hι.comp eP.injective, fun x ↦ ?_, hπN, hιQ⟩
  change πN x = 0 ↔ ∃ z, ι (eP z) = x
  rw [hex x]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨eP.symm y, by simpa using hy⟩, fun ⟨z, hz⟩ ↦ ⟨eP z, hz⟩⟩

end ShortExactCorollary

end Papers.arxiv_2507_11469
