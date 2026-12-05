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

public import Papers.arxiv_2507_11469.PencilSplitting
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kronecker Pencils, Classification (`thm:class`), and Krull–Schmidt Decomposition

Completes Section 2.B (`\label{sec:class}`, Theorem 2.2 `\label{thm:class}`) of Henry Harman,
*"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`), plus finite-dim
Krull–Schmidt: unit criteria (`wMod_end_bijective_of_coord_ne_zero`,
`eInfMod_end_bijective_of_coord_ne_zero`), Case 3b (`IsWChain`, `IsPreEInfChain`), Case 3c via
duality, `klein_isClassifiedIndec_of_isIndecomposable`, `IndecIndex`/`IndecIndex.mod`,
`thm_class_complete_irredundant`, and `klein_finiteDim_directSum_indec`. Errata: None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped DirectSum MonoidAlgebra

section EndomorphismCriteria

private lemma end_bijective_of_rep_split {k G X I J : Type*} [Field k] [Group G]
    [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
    [Finite I] [Finite J] (e : X ≃ₗ[k] ((I → k) × (J → k)))
    (hX : TauCeti.IsIndecomposableModule k[G] X) (F : Module.End k[G] X) (i₀ : I) (u₀ : X)
    (hu₀_one : (e u₀).1 i₀ = 1) (hu₀_zero : ∀ i ≠ i₀, (e u₀).1 i = 0)
    (hFS : ∀ s : X, (e s).1 = 0 → (e (F s)).1 = 0)
    (hc : (e (F u₀)).1 i₀ ≠ 0) (hzero : ∀ i ≠ i₀, (e (F u₀)).1 i = 0) :
    Function.Bijective F := by
  let c : k := (e (F u₀)).1 i₀; let s₀ : X := F u₀ - c • u₀
  let S : Submodule k X := LinearMap.ker (LinearMap.fst k _ _ ∘ₗ e.toLinearMap)
  have hs₀ : s₀ ∈ S := by
    rw [LinearMap.mem_ker]; change (e (F u₀ - c • u₀)).1 = 0
    rw [map_sub, map_smul, Prod.fst_sub, Prod.smul_fst]; ext i
    by_cases hi : i = i₀
    · subst hi; simp [c, hu₀_one]
    · simp [hu₀_zero i hi, hzero i hi]
  have hpow : ∀ m : ℕ, ∃ s ∈ S, (F ^ m) u₀ = c ^ m • u₀ + s := fun m ↦ by
    induction m with
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | succ m ih =>
      obtain ⟨s, hs, hpm⟩ := ih
      refine ⟨c ^ m • s₀ + F s, S.add_mem (S.smul_mem _ hs₀) (hFS s hs), ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hpm, map_add, F.map_smul_of_tower,
        show F u₀ = c • u₀ + s₀ from (add_sub_cancel _ _).symm, smul_add, smul_smul,
        ← pow_succ, add_assoc]
  let φ : X →ₗ[k] k := LinearMap.proj i₀ ∘ₗ LinearMap.fst k _ _ ∘ₗ e.toLinearMap
  have h_not_nil : ¬ IsNilpotent F := fun ⟨m, hm⟩ ↦ by
    obtain ⟨s, hs, hpm⟩ := hpow m
    have h1 := congrArg φ (hpm.symm.trans (by rw [hm, LinearMap.zero_apply]))
    rw [map_add, map_smul, show φ u₀ = 1 from hu₀_one, show φ s = 0 from congrFun hs i₀,
      add_zero, smul_eq_mul, mul_one, map_zero] at h1
    exact pow_ne_zero m hc h1
  let _ : FiniteDimensional k X := e.symm.finiteDimensional
  let _ : IsNoetherian k[G] X := isNoetherian_of_finiteDimensional
  let _ : IsArtinian k[G] X := isArtinian_of_finiteDimensional
  exact (hX.isNilpotent_or_bijective F).resolve_left h_not_nil

private lemma asModuleEquiv_smul {k G E X : Type*} [Field k] [Group G] [AddCommGroup E]
    [Module k E] [AddCommGroup X] [Module k X] [Module k[G] X] (e : X ≃ₗ[k] E) (g : k[G])
    (op : E →ₗ[k] E) (h : ∀ p, g • e.symm p = e.symm (op p)) (x : X) :
    e (g • x) = op (e x) := by
  conv_lhs => rw [← e.symm_apply_apply x, h]; exact e.apply_symm_apply _

section ModHelpers
variable {k G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} {r : ℕ}
private lemma wMod_aGen_smul_symm (p : (Fin (r + 1) → k) × (Fin r → k)) :
    aGen k σ • ((wModRep k hσ hτ hστ r).asModuleEquiv.symm p) =
      (wModRep k hσ hτ hστ r).asModuleEquiv.symm (wAOp k r p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (wAOp k r) (wBOp k r) (wAOp_comp_wAOp k r)
    (wBOp_comp_wBOp k r) (wAOp_comm_wBOp k r) p
private lemma wMod_bGen_smul_symm (p : (Fin (r + 1) → k) × (Fin r → k)) :
    bGen k τ • ((wModRep k hσ hτ hστ r).asModuleEquiv.symm p) =
      (wModRep k hσ hτ hστ r).asModuleEquiv.symm (wBOp k r p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (wAOp k r) (wBOp k r) (wAOp_comp_wAOp k r)
    (wBOp_comp_wBOp k r) (wAOp_comm_wBOp k r) p
private lemma wMod_asModuleEquiv_wU (i : Fin (r + 1)) :
    (wModRep k hσ hτ hστ r).asModuleEquiv (wU k hσ hτ hστ i) = (Pi.single i 1, 0) :=
  (wModRep k hσ hτ hστ r).asModuleEquiv.apply_symm_apply _
private lemma eInfMod_aGen_smul_symm (p : (Fin r → k) × (Fin r → k)) :
    aGen k σ • ((eInfModRep k hσ hτ hστ r).asModuleEquiv.symm p) =
      (eInfModRep k hσ hτ hστ r).asModuleEquiv.symm (eInfAOp k r p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (eInfAOp k r) (eInfBOp k r) (eInfAOp_comp_eInfAOp k r)
    (eInfBOp_comp_eInfBOp k r) (eInfAOp_comm_eInfBOp k r) p
private lemma eInfMod_bGen_smul_symm (p : (Fin r → k) × (Fin r → k)) :
    bGen k τ • ((eInfModRep k hσ hτ hστ r).asModuleEquiv.symm p) =
      (eInfModRep k hσ hτ hστ r).asModuleEquiv.symm (eInfBOp k r p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (eInfAOp k r) (eInfBOp k r) (eInfAOp_comp_eInfAOp k r)
    (eInfBOp_comp_eInfBOp k r) (eInfAOp_comm_eInfBOp k r) p
private lemma eInfMod_asModuleEquiv_eInfU (i : Fin r) :
    (eInfModRep k hσ hτ hστ r).asModuleEquiv (eInfU k hσ hτ hστ i) = (Pi.single i 1, 0) :=
  (eInfModRep k hσ hτ hστ r).asModuleEquiv.apply_symm_apply _
end ModHelpers

/-- An endomorphism of `W_{2r+1}` (`r ≥ 1`) whose `(0, 0)`-entry on `u₀` is nonzero is
bijective. -/
theorem wMod_end_bijective_of_coord_ne_zero {k G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} {r : ℕ} (hr : 1 ≤ r)
    (F : Module.End k[G] (WMod k hσ hτ hστ r))
    (hc : ((wModRep k hσ hτ hστ r).asModuleEquiv (F (wU k hσ hτ hστ (0 : Fin (r + 1))))).1 0 ≠ 0) :
    Function.Bijective F := by
  classical
  let eW := (wModRep k hσ hτ hστ r).asModuleEquiv
  refine end_bijective_of_rep_split (G := G) eW (wMod_indecomposable k hσ hτ hστ hr) F 0
    (wU k hσ hτ hστ 0)
    (by rw [wMod_asModuleEquiv_wU]; dsimp only; rw [Pi.single_eq_same])
    (fun i hi ↦ by rw [wMod_asModuleEquiv_wU]; dsimp only; rw [Pi.single_eq_of_ne hi])
    (fun s hs ↦ by
      have hk := (wMod_ker_a_inf_ker_b (k := k) (hσ := hσ) (hτ := hτ) (hστ := hστ) hr s).mpr hs
      exact (wMod_ker_a_inf_ker_b (k := k) (hσ := hσ) (hτ := hτ) (hστ := hστ) hr (F s)).mp
        ⟨by rw [← map_smul, hk.1, map_zero], by rw [← map_smul, hk.2, map_zero]⟩)
    hc (fun i hi ↦ by
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hi; subst hj
      have h0 := congrArg (fun x ↦ (eW x).2 j) (show aGen k σ •
        F (wU k hσ hτ hστ (0 : Fin (r + 1))) = 0 by rw [← map_smul, wMod_aGen_u_zero, map_zero])
      rwa [asModuleEquiv_smul eW _ _ wMod_aGen_smul_symm, wAOp_apply, map_zero,
        Prod.snd_zero] at h0)

/-- An endomorphism of `E_{∞,r}` (`r ≥ 1`) whose `(r-1, r-1)`-entry on `u_{r-1}` is nonzero is
bijective. -/
theorem eInfMod_end_bijective_of_coord_ne_zero {k G : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ} {r : ℕ} (hr : 1 ≤ r)
    (F : Module.End k[G] (EInfMod k hσ hτ hστ r))
    (hd : ((eInfModRep k hσ hτ hστ r).asModuleEquiv
      (F (eInfU k hσ hτ hστ ⟨r - 1, Nat.sub_lt hr one_pos⟩))).1
      ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ 0) :
    Function.Bijective F := by
  classical
  let eE := (eInfModRep k hσ hτ hστ r).asModuleEquiv
  let C : Fin r → Fin r → k := fun i ↦ (eE (F (eInfU k hσ hτ hστ i))).1
  have hC_zero_gt : ∀ j : Fin r, 0 < j.val → C ⟨0, hr⟩ j = 0 := fun j hj ↦ by
    have h1 := congrArg (fun x ↦ (eE x).2 ⟨j.val - 1, by omega⟩) (show aGen k σ •
      F (eInfU k hσ hτ hστ ⟨0, hr⟩) = 0 by
      rw [← map_smul, eInfMod_aGen_u_zero k hσ hτ hστ hr, map_zero])
    rw [asModuleEquiv_smul eE _ _ eInfMod_aGen_smul_symm, eInfAOp_apply, map_zero,
      Prod.snd_zero] at h1
    dsimp only at h1; split_ifs at h1 with hlt
    · rwa [show (⟨j.val - 1 + 1, hlt⟩ : Fin r) = j from Fin.ext (by dsimp; omega)] at h1
    · omega
  have hC_step : ∀ (t j : ℕ) (ht : t + 1 < r) (hj : j + 1 < r),
      C ⟨t, by omega⟩ ⟨j, by omega⟩ = C ⟨t + 1, ht⟩ ⟨j + 1, hj⟩ := fun t j ht hj ↦ by
    have h1 := congrArg (fun x ↦ (eE x).2 ⟨j, by omega⟩) (by
      rw [← map_smul, ← map_smul, eInfMod_bGen_u, eInfMod_aGen_u_succ] :
      bGen k τ • F (eInfU k hσ hτ hστ ⟨t, by omega⟩) =
        aGen k σ • F (eInfU k hσ hτ hστ ⟨t + 1, ht⟩))
    rw [asModuleEquiv_smul eE _ _ eInfMod_bGen_smul_symm,
      asModuleEquiv_smul eE _ _ eInfMod_aGen_smul_symm, eInfBOp_apply, eInfAOp_apply] at h1
    dsimp only at h1; split_ifs at h1; exact h1
  have hC_diag : ∀ (m : ℕ) (hm : m < r), C ⟨0, hr⟩ ⟨0, hr⟩ = C ⟨m, hm⟩ ⟨m, hm⟩ :=
    Nat.rec (fun _ ↦ rfl) fun m ih hm ↦ (ih (by omega)).trans (hC_step m m hm hm)
  refine end_bijective_of_rep_split (G := G) eE (eInfMod_indecomposable k hσ hτ hστ hr) F ⟨0, hr⟩
    (eInfU k hσ hτ hστ ⟨0, hr⟩)
    (by rw [eInfMod_asModuleEquiv_eInfU]; dsimp only; rw [Pi.single_eq_same])
    (fun i hi ↦ by rw [eInfMod_asModuleEquiv_eInfU]; dsimp only; rw [Pi.single_eq_of_ne hi])
    (fun s hs ↦ by
      have hb0 : bGen k τ • s = 0 := eE.injective (by
        rw [asModuleEquiv_smul eE _ _ eInfMod_bGen_smul_symm, eInfBOp_apply, hs, map_zero]; rfl)
      have h1 := congrArg (fun x ↦ (eE x).2)
        (by rw [← map_smul, hb0, map_zero] : bGen k τ • F s = 0)
      rwa [asModuleEquiv_smul eE _ _ eInfMod_bGen_smul_symm, eInfBOp_apply, map_zero,
        Prod.snd_zero] at h1)
    (by change C ⟨0, hr⟩ ⟨0, hr⟩ ≠ 0; rwa [hC_diag (r - 1) (Nat.sub_lt hr one_pos)])
    (fun j hj ↦ hC_zero_gt j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)))

end EndomorphismCriteria

section PencilMaps

private def pairSumMap {k M I J : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Fintype I] [Fintype J] (u : I → M) (s : J → M) : ((I → k) × (J → k)) →ₗ[k] M :=
  ⟨⟨fun p ↦ (∑ i : I, p.1 i • u i) + (∑ j : J, p.2 j • s j), fun _ _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel⟩,
    fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add, RingHom.id_apply]⟩

private lemma pairSumMap_zero_fst {k M I J : Type*} [Field k] [AddCommGroup M] [Module k M]
    [Fintype I] [Fintype J] (u : I → M) (s : J → M) (q : J → k) :
    pairSumMap u s (0, q) = ∑ j : J, q j • s j := by simp [pairSumMap]

private lemma pairSumMap_smul_left {k G M I J : Type*} [Field k] [Group G]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [Fintype I] [Fintype J] (g : k[G]) (u : I → M) (s : J → M)
    (hs : ∀ j, g • s j = 0) (p : (I → k) × (J → k)) :
    g • pairSumMap u s p = ∑ i : I, p.1 i • (g • u i) := by
  simp only [pairSumMap, LinearMap.coe_mk, AddHom.coe_mk, smul_add, Finset.smul_sum]
  have hz : ∑ j : J, g • (p.2 j • s j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [smul_algebra_smul_comm, hs j, smul_zero]
  rw [hz, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ smul_algebra_smul_comm _ _ _

private noncomputable def pencil_kg_map_of_ops {k G M X E : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup X] [Module k X] [Module k[G] X] [IsScalarTower k k[G] X]
    [AddCommGroup E] [Module k E] (e : X ≃ₗ[k] E) (Aop Bop : E →ₗ[k] E)
    (haX : ∀ p, aGen k σ • e.symm p = e.symm (Aop p))
    (hbX : ∀ p, bGen k τ • e.symm p = e.symm (Bop p))
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (ψ₀ : (V × kleinImageSpace k σ τ M) →ₗ[k] E)
    (ha : ∀ v s, ψ₀ (0, pencilA k σ τ M hVS v) = Aop (ψ₀ (v, s)))
    (hb : ∀ v s, ψ₀ (0, pencilB k σ τ M hVS v) = Bop (ψ₀ (v, s))) :
    {ψ : M →ₗ[k[G]] X // ∀ v : V, e (ψ v.1) = ψ₀ (v, 0)} :=
  let eVS := (Submodule.prodEquivOfIsCompl V (kleinImageSpace k σ τ M) hVS).symm
  let ψ_k : M →ₗ[k] X := e.symm.toLinearMap ∘ₗ ψ₀ ∘ₗ eVS.toLinearMap
  have hact (g : k[G]) (op : E →ₗ[k] E) (P : V →ₗ[k] kleinImageSpace k σ τ M)
      (hgX : ∀ p, g • e.symm p = e.symm (op p))
      (hgM : ∀ (v : V) (s : kleinImageSpace k σ τ M), g • (v.1 + s.1) = (P v).1)
      (hψop : ∀ v s, ψ₀ (0, P v) = op (ψ₀ (v, s))) (m : M) : ψ_k (g • m) = g • ψ_k m := by
    obtain ⟨⟨v, s⟩, rfl⟩ := eVS.symm.surjective m
    have hm1 := Submodule.prodEquivOfIsCompl_symm_apply_right V _ hVS (P v)
    have hm2 : eVS (v.1 + s.1) = (v, s) := eVS.apply_symm_apply (v, s)
    rw [show eVS.symm (v, s) = v.1 + s.1 from rfl, hgM v s]
    simp only [ψ_k, LinearMap.comp_apply, LinearEquiv.coe_coe]; rw [hm2, hm1, hgX, hψop v s]
  let ψ := linearMapKG_of_aGen_bGen k hσ hτ hστ ψ_k
    (hact (aGen k σ) Aop (pencilA k σ τ M hVS) haX (pencil_aGen_smul hVS hSK) ha)
    (hact (bGen k τ) Bop (pencilB k σ τ M hVS) hbX (pencil_bGen_smul hVS hSK) hb)
  ⟨ψ, fun v ↦ by dsimp only [ψ]; rw [linearMapKG_of_aGen_bGen_apply]; simp [ψ_k, eVS]⟩

end PencilMaps

section CaseThreeBW

/-- A `W`-chain of length `r ≥ 1` for a pencil `(A, B)`: `u₀ ≠ 0`, `A u₀ = 0`,
`B u_j = A u_{j+1}` for `0 ≤ j < r`, and `B u_r = 0`. -/
def IsWChain {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) (r : ℕ) (u : Fin (r + 1) → V) : Prop :=
  1 ≤ r ∧ u 0 ≠ 0 ∧ A (u 0) = 0 ∧ (∀ j : Fin r, B (u j.castSucc) = A (u j.succ)) ∧
    B (u (Fin.last r)) = 0

/-- **Case 3b-W**: if `ab = 0`, `S = K`, and the pencil `(A, B)` admits a `W`-chain, then an
indecomposable `M` is isomorphic to `W_{2r+1}` for some `r ≥ 1`. -/
theorem wMod_equiv_of_isWChain {k G M : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (hM : TauCeti.IsIndecomposableModule k[G] M)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (hW : ∃ r : ℕ, ∃ u : Fin (r + 1) → V,
      IsWChain (pencilA k σ τ M hVS) (pencilB k σ τ M hVS) r u) :
    ∃ r : ℕ, 1 ≤ r ∧ Nonempty (M ≃ₗ[k[G]] WMod k hσ hτ hστ r) := by
  classical
  let S := kleinImageSpace k σ τ M; let A := pencilA k σ τ M hVS; let B := pencilB k σ τ M hVS
  let r : ℕ := Nat.find hW
  have hr_min : ∀ r' < r, ¬ ∃ u : Fin (r' + 1) → V, IsWChain A B r' u :=
    fun _ hr' ↦ Nat.find_min hW hr'
  obtain ⟨u, hr, hu0, hAu0, hAB, hBur⟩ := Nat.find_spec hW
  let Φ : (Fin (r - 1) → V) →ₗ[k] (Fin r → S) :=
    ⟨⟨fun w j ↦ (if hj : j.val < r - 1 then A (w ⟨j.val, hj⟩) else 0) -
        (if hj0 : 0 < j.val then B (w ⟨j.val - 1, by omega⟩) else 0),
      fun _ _ ↦ funext fun j ↦ by dsimp; split_ifs <;> simp [map_add] <;> abel⟩,
      fun _ _ ↦ funext fun j ↦ by dsimp; split_ifs <;> simp [map_smul, smul_sub]⟩
  have h_not_mem : Pi.single (⟨0, hr⟩ : Fin r) (B (u 0)) ∉ LinearMap.range Φ := by
    rintro ⟨w, hw⟩
    by_cases hr1 : r = 1
    · have hk : u 0 ∈ LinearMap.ker A ⊓ LinearMap.ker B :=
        ⟨hAu0, by simpa [Φ, hr1] using (congrFun hw ⟨0, hr⟩).symm⟩
      rw [pencilA_inf_ker_pencilB hVS hSK] at hk; exact hu0 hk
    · let u' : Fin ((r - 1) + 1) → V := Fin.cases (u 0) w
      refine hr_min (r - 1) (by omega) ⟨u', by omega, by simpa [u'] using hu0,
        by simpa [u'] using hAu0, fun j ↦ ?_, ?_⟩
      · by_cases hj0 : j.val = 0
        · have h0 := congrFun hw ⟨0, hr⟩
          rw [show (Φ w) ⟨0, hr⟩ = A (w ⟨0, by omega⟩) by simp [Φ, show 0 < r - 1 by omega],
            Pi.single_eq_same] at h0
          rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
          simpa [u', Fin.cases_zero, Fin.cases_succ] using h0.symm
        · obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = m + 1 := ⟨j.val - 1, by omega⟩
          have hlt_m : m + 1 < r - 1 := by omega
          have h0 := congrFun hw ⟨m + 1, by omega⟩
          rw [show (Φ w) ⟨m + 1, by omega⟩ = A (w ⟨m + 1, hlt_m⟩) - B (w ⟨m, by omega⟩) by
            simp [Φ, hlt_m], Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr (by dsimp; omega))] at h0
          rw [show j.castSucc = (⟨m, by omega⟩ : Fin (r - 1)).succ from Fin.ext (by simp [hm]),
            show j.succ = (⟨m + 1, hlt_m⟩ : Fin (r - 1)).succ from Fin.ext (by simp [hm])]
          simpa [u', Fin.cases_succ] using (sub_eq_zero.mp h0).symm
      · have h0 := congrFun hw ⟨r - 1, by omega⟩
        have hΦ_last : (Φ w) ⟨r - 1, by omega⟩ = - B (w ⟨r - 2, by omega⟩) := by
          simp [Φ, show 0 < r - 1 by omega, show (⟨r - 1 - 1, by omega⟩ : Fin (r - 1)) =
            ⟨r - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
        rw [hΦ_last, Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr (by dsimp; omega)), neg_eq_zero] at h0
        simpa [u', Fin.cases_succ, show Fin.last (r - 1) = (⟨r - 2, by omega⟩ :
          Fin (r - 1)).succ from Fin.ext (by simp; omega)] using h0
  obtain ⟨L, hL_van, hL_one⟩ := exists_linearForm_vanishing_on (LinearMap.range Φ) h_not_mem
  let g : Fin r → S →ₗ[k] k := fun j ↦ L.comp (LinearMap.single k (fun _ : Fin r ↦ S) j)
  have hg_one : g ⟨0, hr⟩ (B (u 0)) = 1 := by simpa [g] using hL_one
  have hg_rel : ∀ (t : ℕ) (ht : t + 1 < r) (v : V),
      g ⟨t, by omega⟩ (A v) = g ⟨t + 1, ht⟩ (B v) := fun t ht v ↦ by
    have ht_sub : t < r - 1 := by omega
    have ht_r : t < r := by omega
    have hΦ : Φ (Pi.single (⟨t, ht_sub⟩ : Fin (r - 1)) v : Fin (r - 1) → V) =
        Pi.single ⟨t, ht_r⟩ (A v) - Pi.single ⟨t + 1, ht⟩ (B v) := by
      funext j; simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]; congr 1
      · split_ifs with hj <;> by_cases hjt : j.val = t
        · rw [show (⟨j.val, hj⟩ : Fin (r - 1)) = ⟨t, ht_sub⟩ from Fin.ext hjt,
            show j = ⟨t, ht_r⟩ from Fin.ext hjt, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr hjt), map_zero,
            Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr hjt)]
        · omega
        · rw [Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr hjt)]
      · split_ifs with hj0 <;> by_cases hjts : j.val = t + 1
        · rw [show (⟨j.val - 1, by omega⟩ : Fin (r - 1)) = ⟨t, ht_sub⟩ from
            Fin.ext (by dsimp; omega), show j = ⟨t + 1, ht⟩ from Fin.ext hjts,
            Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr (by dsimp; omega)), map_zero,
            Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr hjts)]
        · omega
        · rw [Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr hjts)]
    have h0 := hL_van _ ⟨Pi.single ⟨t, ht_sub⟩ v, rfl⟩
    rw [hΦ, map_sub] at h0; simpa [g] using sub_eq_zero.mp h0
  let ι₀ := pairSumMap (k := k) (fun i : Fin (r + 1) ↦ (u i).1)
    (fun j : Fin r ↦ (B (u j.castSucc)).1)
  let eW := (wModRep k hσ hτ hστ r).asModuleEquiv
  let ι_k : WMod k hσ hτ hστ r →ₗ[k] M := ι₀ ∘ₗ eW.toLinearMap
  have hS_a : ∀ s : S, aGen k σ • s.1 = 0 := fun s ↦ ((mem_kleinSocle σ τ s.1).mp (hSK ▸ s.2)).1
  have hS_b : ∀ s : S, bGen k τ • s.1 = 0 := fun s ↦ ((mem_kleinSocle σ τ s.1).mp (hSK ▸ s.2)).2
  have hι_a : ∀ x : WMod k hσ hτ hστ r, ι_k (aGen k σ • x) = aGen k σ • ι_k x := fun x ↦ by
    change ι₀ (eW (aGen k σ • x)) = aGen k σ • ι₀ (eW x); dsimp only [ι₀]
    rw [asModuleEquiv_smul eW _ _ wMod_aGen_smul_symm, wAOp_apply, pairSumMap_zero_fst,
      pairSumMap_smul_left (aGen k σ) _ _ (fun j : Fin r ↦ hS_a (B (u j.castSucc))),
      Fin.sum_univ_succ, show aGen k σ • (u 0).1 = (A (u 0) : M) from rfl,
      hAu0, ZeroMemClass.coe_zero, smul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show aGen k σ • (u j.succ).1 = (A (u j.succ) : M) from rfl, ← hAB j]
  have hι_b : ∀ x : WMod k hσ hτ hστ r, ι_k (bGen k τ • x) = bGen k τ • ι_k x := fun x ↦ by
    change ι₀ (eW (bGen k τ • x)) = bGen k τ • ι₀ (eW x); dsimp only [ι₀]
    rw [asModuleEquiv_smul eW _ _ wMod_bGen_smul_symm, wBOp_apply, pairSumMap_zero_fst,
      pairSumMap_smul_left (bGen k τ) _ _ (fun j : Fin r ↦ hS_b (B (u j.castSucc))),
      Fin.sum_univ_castSucc, show bGen k τ • (u (Fin.last r)).1 = (B (u (Fin.last r)) : M)
        from rfl, hBur, ZeroMemClass.coe_zero, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  let ι : WMod k hσ hτ hστ r →ₗ[k[G]] M := linearMapKG_of_aGen_bGen k hσ hτ hστ ι_k hι_a hι_b
  let ψ₀ : (V × S) →ₗ[k] ((Fin (r + 1) → k) × (Fin r → k)) :=
    ⟨⟨fun ⟨v, s⟩ ↦ (Fin.cases (g ⟨0, hr⟩ (B v)) (fun j : Fin r ↦ g j (A v)), fun j ↦ g j s),
      fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (funext (Fin.cases (by simp [map_add])
        (fun _ ↦ by simp [map_add]))) (funext fun _ ↦ by simp [map_add])⟩,
      fun _ ⟨_, _⟩ ↦ Prod.ext (funext (Fin.cases (by simp [map_smul])
        (fun _ ↦ by simp [map_smul]))) (funext fun _ ↦ by simp [map_smul])⟩
  have hψa : ∀ v s, ψ₀ (0, A v) = wAOp k r (ψ₀ (v, s)) := fun v s ↦ by
    ext i <;> [exact Fin.cases (by simp [ψ₀]) (fun _ ↦ by simp [ψ₀]) i; rfl]
  have hψb : ∀ v s, ψ₀ (0, B v) = wBOp k r (ψ₀ (v, s)) := fun v s ↦ by
    ext j; · exact Fin.cases (by simp [ψ₀]) (fun _ ↦ by simp [ψ₀]) j
    · dsimp only [wBOp_apply, ψ₀, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hj0 : j.val = 0
      · rw [show j = ⟨0, hr⟩ from Fin.ext hj0]; rfl
      · obtain ⟨t, ht⟩ : ∃ t : ℕ, j.val = t + 1 := ⟨j.val - 1, by omega⟩
        rw [show j = ⟨t + 1, by omega⟩ from Fin.ext ht, show (⟨t + 1, by omega⟩ : Fin r).castSucc
          = (⟨t, by omega⟩ : Fin r).succ from Fin.ext (by simp), Fin.cases_succ]
        exact (hg_rel t (by omega) v).symm
  obtain ⟨ψ, hψ_left⟩ := pencil_kg_map_of_ops hσ hτ hστ eW (wAOp k r) (wBOp k r)
    wMod_aGen_smul_symm wMod_bGen_smul_symm hVS hSK ψ₀ hψa hψb
  have hcoord : (eW ((ψ ∘ₗ ι) (wU k hσ hτ hστ (0 : Fin (r + 1))))).1 0 ≠ 0 := by
    have hι_u0 : ι (wU k hσ hτ hστ (0 : Fin (r + 1))) = (u 0).1 := by
      change ι₀ (eW (wU k hσ hτ hστ (0 : Fin (r + 1)))) = (u 0).1
      rw [wMod_asModuleEquiv_wU]; simp [ι₀, pairSumMap]
    rw [LinearMap.comp_apply, hι_u0, hψ_left]
    simp only [ψ₀, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero, hg_one]; exact one_ne_zero
  have _ : Nontrivial (WMod k hσ hτ hστ r) := (wMod_indecomposable k hσ hτ hστ hr).nontrivial
  exact ⟨r, hr, ⟨(LinearEquiv.ofBijective ι (hM.bijective_of_bijective_comp
    (wMod_end_bijective_of_coord_ne_zero hr (ψ ∘ₗ ι) hcoord))).symm⟩⟩

end CaseThreeBW

section CaseThreeBEInf

/-- A pre-`E_{∞,r}` chain of length `r ≥ 1` for a pencil `(A, B)`: `u₀ ≠ 0`, `A u₀ = 0`, and
`B u_i = A u_{i+1}` for `0 ≤ i + 1 < r`. -/
def IsPreEInfChain {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) (r : ℕ) (u : Fin r → V) : Prop :=
  ∃ hr : 1 ≤ r, u ⟨0, hr⟩ ≠ 0 ∧ A (u ⟨0, hr⟩) = 0 ∧
    ∀ i : ℕ, (hi : i + 1 < r) → B (u ⟨i, Nat.lt_of_succ_lt hi⟩) = A (u ⟨i + 1, hi⟩)

private lemma linearIndependent_of_isPreEInfChain {k V S : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup S] [Module k S] {A B : V →ₗ[k] S}
    (hker : LinearMap.ker A ⊓ LinearMap.ker B = ⊥)
    (hnoW : ¬ ∃ m : ℕ, ∃ w : Fin (m + 1) → V, IsWChain A B m w)
    {r : ℕ} {u : Fin r → V} (hu : IsPreEInfChain A B r u) : LinearIndependent k u := by
  classical
  obtain ⟨hr, hu0, hAu0, hAB⟩ := hu
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hnz; push Not at hnz
  let Snz := Finset.univ.filter fun i : Fin r ↦ c i ≠ 0
  have hSnz : Snz.Nonempty := let ⟨i, hi⟩ := hnz; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let mfin : Fin r := Snz.max' hSnz; let m : ℕ := mfin.val
  have hcm : c mfin ≠ 0 := (Finset.mem_filter.mp (Snz.max'_mem hSnz)).2
  have hgt0 : ∀ i : Fin r, m < i.val → c i = 0 := fun i hi ↦ by_contra fun hci ↦
    absurd (Snz.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩)) (not_le_of_gt hi)
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have h0 : c ⟨0, hr⟩ • u ⟨0, hr⟩ = 0 := by
      rw [← hc]; symm; exact Finset.sum_eq_single (⟨0, hr⟩ : Fin r) (fun i _ hne ↦ by
        rw [hgt0 i (by have := Fin.ext_iff.ne.mp hne; dsimp at this; omega), zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    exact hu0 ((smul_eq_zero.mp h0).resolve_left ((show mfin = ⟨0, hr⟩ from Fin.ext hm0) ▸ hcm))
  · obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
    have hsum_trunc : ∑ j : Fin (m' + 2), c ⟨j.val, by omega⟩ • u ⟨j.val, by omega⟩ = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun i : Fin r ↦ m' + 1 < i.val) (f := fun i ↦ c i • u i), Finset.sum_eq_zero
        (fun i hi ↦ by rw [Finset.mem_filter] at hi; rw [hgt0 i (by omega), zero_smul]),
        zero_add] at hc
      rw [← hc]; exact Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
        (fun i hi ↦ ⟨⟨i.val, Nat.lt_succ_of_le (not_lt.mp (Finset.mem_filter.mp hi).2)⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [Fin.sum_univ_castSucc, show (⟨(Fin.last (m' + 1)).val, by omega⟩ : Fin r) = mfin from
      Fin.ext (by simp [m, hm'])] at hsum_trunc
    let d : Fin (m' + 1) → k := fun j ↦ - (c mfin)⁻¹ * c ⟨j.val, by omega⟩
    have hu_eq : u mfin = ∑ j : Fin (m' + 1), d j • u ⟨j.val, by omega⟩ := by
      have hsc := congrArg ((c mfin)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum_trunc)
      rw [smul_smul, inv_mul_cancel₀ hcm, one_smul, smul_neg, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at hsc
      exact hsc.trans (Finset.sum_congr rfl fun j _ ↦ by
        simp only [d, Fin.val_castSucc]; rw [smul_smul, ← neg_smul, neg_mul])
    let w : Fin (m' + 1) → V := fun t ↦ u ⟨t.val, by omega⟩ -
      ∑ j : Fin t.val, d ⟨m' + 1 - t.val + j.val, by omega⟩ • u ⟨j.val, by omega⟩
    have hw0 : w 0 = u ⟨0, hr⟩ := sub_eq_self.mpr (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j)
    have hAw0 : A (w 0) = 0 := hw0.symm ▸ hAu0; have hw_nz : w 0 ≠ 0 := hw0.symm ▸ hu0
    have hw_rel : ∀ t : Fin m', B (w t.castSucc) = A (w t.succ) := fun t ↦ by
      have hAt : A (w t.succ) = B (u ⟨t.val, by omega⟩) -
          ∑ j : Fin t.val, d ⟨m' + 1 - t.val + j.val, by omega⟩ • B (u ⟨j.val, by omega⟩) := by
        dsimp only [w]; rw [map_sub, map_sum]
        change A (u ⟨t.val + 1, by omega⟩) - ∑ j : Fin (t.val + 1),
            A (d ⟨m' + 1 - (t.val + 1) + j.val, by omega⟩ • u ⟨j.val, by omega⟩) = _
        rw [Fin.sum_univ_succ, map_smul, show (⟨(0 : Fin (t.val + 1)).val, by omega⟩ : Fin r) =
          ⟨0, hr⟩ from rfl, hAu0, smul_zero, zero_add, hAB t.val (by omega)]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, show (⟨m' + 1 - (t.val + 1) + j.succ.val, by omega⟩ : Fin (m' + 1)) =
            ⟨m' + 1 - t.val + j.val, by omega⟩ from Fin.ext (by simp; omega),
            congrArg u (Fin.ext (Fin.val_succ j) :
              (⟨j.succ.val, by omega⟩ : Fin r) = ⟨j.val + 1, by omega⟩), ← hAB j.val (by omega)]
      rw [hAt]; simp [w, map_sub, map_sum, map_smul]
    have hw_last : B (w (Fin.last m')) = 0 := by
      have hAu : A (u mfin) = ∑ j : Fin m', d j.succ • B (u ⟨j.val, by omega⟩) := by
        rw [hu_eq, map_sum, Fin.sum_univ_succ, map_smul, show (⟨(0 : Fin (m' + 1)).val,
          by omega⟩ : Fin r) = ⟨0, hr⟩ from rfl, hAu0, smul_zero, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hAB j.val (by omega)]; rfl
      have hBm : B (u ⟨m', by omega⟩) = A (u mfin) := by
        rw [← show (⟨m' + 1, by omega⟩ : Fin r) = mfin from Fin.ext (by simp [m, hm'])]
        exact hAB m' (by omega)
      simp only [w, Fin.val_last, map_sub, map_sum, map_smul, hBm, hAu, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (⟨m' + 1 - m' + j.val, by omega⟩ : Fin (m' + 1)) = j.succ from
          Fin.ext (by simp; omega)]
    rcases Nat.eq_zero_or_pos m' with hm'0 | hm'pos
    · subst hm'0; have hk : w 0 ∈ LinearMap.ker A ⊓ LinearMap.ker B := ⟨hAw0, hw_last⟩
      rw [hker] at hk; exact hw_nz hk
    · exact hnoW ⟨m', w, hm'pos, hw_nz, hAw0, hw_rel, hw_last⟩

private noncomputable def chainSubspace {k V S : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) : ℕ → Submodule k V
  | 0 => ⊥ | n + 1 => (Submodule.map B (chainSubspace A B n)).comap A

private lemma mem_chainSubspace_succ {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] {A B : V →ₗ[k] S} :
    ∀ (m : ℕ) {v : V}, v ∈ chainSubspace A B (m + 1) →
      ∃ c : Fin (m + 1) → V, A (c 0) = 0 ∧
        (∀ i : Fin m, B (c i.castSucc) = A (c i.succ)) ∧ c (Fin.last m) = v := by
  intro m; induction m with
  | zero => intro v hv; exact ⟨fun _ ↦ v, by simpa [chainSubspace] using hv, Fin.elim0, rfl⟩
  | succ m ih =>
    intro v hv; obtain ⟨v', hv', hBv'⟩ := hv; obtain ⟨c', hc'0, hc'rel, hc'last⟩ := ih hv'
    refine ⟨Fin.snoc c' v, ?_, ?_, Fin.snoc_last _ _⟩
    · rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc]
      exact hc'0
    · exact Fin.lastCases
        (by rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hc'last]; exact hBv')
        (fun j ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hc'rel j)

private noncomputable def stepDownForm {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) (j : ℕ) (g_next : S →ₗ[k] k)
    (hg_next : ∀ s ∈ Submodule.map B (chainSubspace A B (j + 1)), g_next s = 0) :
    {g : S →ₗ[k] k // (∀ v : V, g (A v) = g_next (B v)) ∧
      (∀ s ∈ Submodule.map B (chainSubspace A B j), g s = 0)} :=
  let π : (V × chainSubspace A B j) →ₗ[k] S := ⟨⟨fun p ↦ A p.1 + B p.2.1,
    fun _ _ ↦ by simp [map_add, add_add_add_comm]⟩, fun _ _ ↦ by simp [map_smul, smul_add]⟩
  let F₀ : (V × chainSubspace A B j) →ₗ[k] k :=
    ⟨⟨fun p ↦ g_next (B p.1), fun _ _ ↦ by simp [map_add]⟩, fun _ _ ↦ by simp [map_smul]⟩
  have hker : LinearMap.ker π ≤ LinearMap.ker F₀ := fun ⟨v, w⟩ hw ↦ by
    rw [LinearMap.mem_ker] at hw ⊢
    exact hg_next (B v) ⟨v, ⟨-w.1, Submodule.neg_mem _ w.2,
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hw : A v = B (-w.1)).symm⟩, rfl⟩
  let C : Submodule k S := Classical.choose (Submodule.exists_isCompl (LinearMap.range π))
  have hC : IsCompl (LinearMap.range π) C :=
    Classical.choose_spec (Submodule.exists_isCompl (LinearMap.range π))
  let g : S →ₗ[k] k := (LinearMap.ker π).liftQ F₀ hker ∘ₗ π.quotKerEquivRange.symm.toLinearMap ∘ₗ
    (LinearMap.range π).projectionOnto C hC
  have hg_pi : ∀ p : V × chainSubspace A B j, g (π p) = g_next (B p.1) := fun p ↦ by
    have hproj := Submodule.projectionOnto_apply_of_mem_left hC (⟨p, rfl⟩ : π p ∈ LinearMap.range π)
    have hquot : π.quotKerEquivRange.symm ⟨π p, ⟨p, rfl⟩⟩ = Submodule.Quotient.mk p := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, hproj, hquot]; rfl
  ⟨g, fun v ↦ by simpa [π] using hg_pi (v, 0),
    fun s ⟨w, hw, hws⟩ ↦ by rw [← hws]; simpa [π] using hg_pi (0, ⟨w, hw⟩)⟩

private noncomputable def gBackAux {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) (r : ℕ) (g₀ : S →ₗ[k] k)
    (hg₀_mem : ∀ s ∈ Submodule.map B (chainSubspace A B (r - 1)), g₀ s = 0) :
    (m : ℕ) →
      {g : S →ₗ[k] k // m < r → ∀ s ∈ Submodule.map B (chainSubspace A B (r - 1 - m)), g s = 0}
  | 0 => ⟨g₀, fun _ ↦ hg₀_mem⟩
  | m + 1 => if hm : m + 1 < r then
      let prev := gBackAux A B r g₀ hg₀_mem m
      let res := stepDownForm A B (r - 1 - (m + 1)) prev.1 (by
        rw [show r - 1 - (m + 1) + 1 = r - 1 - m by omega]; exact prev.2 (by omega))
      ⟨res.1, fun _ ↦ res.2.2⟩
    else ⟨0, fun h ↦ absurd h hm⟩

private lemma gBackAux_step {k V S : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup S] [Module k S] (A B : V →ₗ[k] S) (r : ℕ) (g₀ : S →ₗ[k] k)
    (hg₀_mem : ∀ s ∈ Submodule.map B (chainSubspace A B (r - 1)), g₀ s = 0)
    (m : ℕ) (hm : m + 1 < r) (v : V) :
    (gBackAux A B r g₀ hg₀_mem (m + 1)).1 (A v) = (gBackAux A B r g₀ hg₀_mem m).1 (B v) := by
  let prev := gBackAux A B r g₀ hg₀_mem m
  let res := stepDownForm A B (r - 1 - (m + 1)) prev.1 (by
    rw [show r - 1 - (m + 1) + 1 = r - 1 - m by omega]; exact prev.2 (by omega))
  have h1 : gBackAux A B r g₀ hg₀_mem (m + 1) =
      if hm' : m + 1 < r then ⟨res.1, fun _ ↦ res.2.2⟩ else ⟨0, fun h ↦ absurd h hm'⟩ := rfl
  rw [h1]; split_ifs; exact res.2.1 v

/-- **Case 3b-E∞**: if `ab = 0`, `S = K`, `ker A ≠ ⊥`, and the pencil `(A, B)` has no `W`-chains,
then an indecomposable finite-dimensional `M` is isomorphic to `E_{∞,r}` for some `r ≥ 1`. -/
theorem eInfMod_equiv_of_no_wChain {k G M : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (hkerA : LinearMap.ker (pencilA k σ τ M hVS) ≠ ⊥)
    (hnoW : ¬ ∃ r : ℕ, ∃ u : Fin (r + 1) → V,
      IsWChain (pencilA k σ τ M hVS) (pencilB k σ τ M hVS) r u) :
    ∃ r : ℕ, 1 ≤ r ∧ Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ r) := by
  classical
  let S := kleinImageSpace k σ τ M; let A := pencilA k σ τ M hVS; let B := pencilB k σ τ M hVS
  have hker_inf : LinearMap.ker A ⊓ LinearMap.ker B = ⊥ := pencilA_inf_ker_pencilB hVS hSK
  obtain ⟨u₀, hu₀_ker, hu₀_nz⟩ := (LinearMap.ker A).ne_bot_iff.mp hkerA
  have hbound : ∃ n : ℕ, ¬ ∃ u : Fin (n + 1) → V, IsPreEInfChain A B (n + 1) u := by
    refine ⟨Module.finrank k V, fun ⟨u, hu⟩ ↦ ?_⟩
    have hle := (linearIndependent_of_isPreEInfChain hker_inf hnoW hu).fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  let r : ℕ := Nat.find hbound
  have hr_spec : ¬ ∃ u : Fin (r + 1) → V, IsPreEInfChain A B (r + 1) u := Nat.find_spec hbound
  have hr : 1 ≤ r := by
    by_contra h0; rw [show r = 0 by omega] at hr_spec
    exact hr_spec ⟨fun _ ↦ u₀, le_rfl, hu₀_nz, hu₀_ker, fun _ hi ↦ absurd hi (by omega)⟩
  obtain ⟨u, _, hu0, hAu0, hAB⟩ : ∃ u : Fin r → V, IsPreEInfChain A B r u := by
    have hmin := Nat.find_min hbound (by omega : r - 1 < r); push Not at hmin
    rwa [← show r - 1 + 1 = r by omega]
  have h_not_mem : B (u ⟨r - 1, Nat.sub_lt hr one_pos⟩) ∉
      LinearMap.range A ⊔ Submodule.map B (chainSubspace A B (r - 1)) := by
    rintro hmem; obtain ⟨_, ⟨w, rfl⟩, _, ⟨v, hv, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hmem
    by_cases hr1 : r = 1
    · have hv0 : v = 0 := by rwa [show r - 1 = 0 by omega] at hv
      rw [hv0, map_zero, add_zero] at hsum
      refine hr_spec ⟨fun i ↦ if i.val = 0 then u ⟨0, hr⟩ else w, by omega,
        by simp [hu0], by simp [hAu0], fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [show (⟨0, hr⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩ from
        Fin.ext (by dsimp; omega)] using hsum.symm
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, r - 1 = m + 1 := ⟨r - 2, by omega⟩
      obtain ⟨c, hc0, hcrel, hclast⟩ := mem_chainSubspace_succ m (hm ▸ hv)
      let u' : Fin (r + 1) → V := fun i ↦ if hi0 : i.val = 0 then u ⟨0, hr⟩
        else if hil : i.val < r then u ⟨i.val, hil⟩ - c ⟨i.val - 1, by omega⟩ else w
      have hu'0 : u' ⟨0, by omega⟩ = u ⟨0, hr⟩ := by simp [u']
      have hu'_mid : ∀ j (hj0 : 0 < j) (hjr : j < r),
          u' ⟨j, by omega⟩ = u ⟨j, hjr⟩ - c ⟨j - 1, by omega⟩ := fun j hj0 hjr ↦ by
        simp [u', Nat.ne_of_gt hj0, hjr]
      refine hr_spec ⟨u', by omega, hu'0.symm ▸ hu0, by rw [hu'0, hAu0], fun i hi ↦ ?_⟩
      by_cases hi0 : i = 0
      · subst hi0; rw [show (⟨0, Nat.lt_of_succ_lt hi⟩ : Fin (r + 1)) = ⟨0, by omega⟩ from rfl,
          hu'0, show (⟨0 + 1, hi⟩ : Fin (r + 1)) = ⟨1, by omega⟩ from rfl, hu'_mid 1 zero_lt_one
          (by omega), map_sub, show (⟨1 - 1, by omega⟩ : Fin (m + 1)) = 0 from rfl, hc0, sub_zero]
        exact hAB 0 (by omega)
      · rw [show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (r + 1)) = ⟨i, by omega⟩ from rfl,
          hu'_mid i (Nat.pos_of_ne_zero hi0) (by omega)]
        by_cases hil : i + 1 < r
        · rw [show (⟨i + 1, hi⟩ : Fin (r + 1)) = ⟨i + 1, by omega⟩ from rfl,
            hu'_mid (i + 1) (by omega) hil, map_sub, map_sub, congrArg c (Fin.ext
              (Nat.add_sub_cancel i 1) : (⟨i + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩)]
          have hc_rel := hcrel ⟨i - 1, by omega⟩
          rw [show (⟨i - 1, by omega⟩ : Fin m).castSucc = ⟨i - 1, by omega⟩ from rfl,
            show (⟨i - 1, by omega⟩ : Fin m).succ = ⟨i, by omega⟩ from
              Fin.ext (by simp; omega)] at hc_rel
          rw [hAB i hil, hc_rel]
        · rw [show u' ⟨i + 1, hi⟩ = w by simp [u', show ¬ i + 1 < r by omega], map_sub,
            (congrArg c (Fin.ext (by dsimp; omega) :
              (⟨i - 1, by omega⟩ : Fin (m + 1)) = Fin.last m)).trans hclast,
            congrArg u (Fin.ext (by dsimp; omega) :
              (⟨i, by omega⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hr one_pos⟩), ← hsum,
            add_sub_cancel_right]
  obtain ⟨g₀, hg₀_van, hg₀_one⟩ := exists_linearForm_vanishing_on
    (LinearMap.range A ⊔ Submodule.map B (chainSubspace A B (r - 1))) h_not_mem
  have hg₀_mem : ∀ s ∈ Submodule.map B (chainSubspace A B (r - 1)), g₀ s = 0 := fun s hs ↦
    hg₀_van s (Submodule.mem_sup_right hs)
  let g : Fin r → S →ₗ[k] k := fun i ↦ (gBackAux A B r g₀ hg₀_mem (r - 1 - i.val)).1
  have hg_last : g ⟨r - 1, Nat.sub_lt hr one_pos⟩ = g₀ := by
    change (gBackAux A B r g₀ hg₀_mem (r - 1 - (r - 1))).1 = g₀; rw [Nat.sub_self]; rfl
  have hg_last_A : ∀ v : V, g ⟨r - 1, Nat.sub_lt hr one_pos⟩ (A v) = 0 := fun v ↦ by
    rw [hg_last]; exact hg₀_van (A v) (Submodule.mem_sup_left ⟨v, rfl⟩)
  have hg_last_one : g ⟨r - 1, Nat.sub_lt hr one_pos⟩ (B (u ⟨r - 1, Nat.sub_lt hr one_pos⟩)) = 1 :=
    hg_last.symm ▸ hg₀_one
  have hg_step : ∀ (i : ℕ) (hi : i + 1 < r) (v : V),
      g ⟨i, by omega⟩ (A v) = g ⟨i + 1, hi⟩ (B v) := fun i hi v ↦ by
    let m : ℕ := r - 1 - (i + 1)
    change (gBackAux A B r g₀ hg₀_mem (r - 1 - i)).1 (A v) = (gBackAux A B r g₀ hg₀_mem m).1 (B v)
    rw [← show m + 1 = r - 1 - i by omega]; exact gBackAux_step A B r g₀ hg₀_mem m (by omega) v
  let ι₀ := pairSumMap (k := k) (fun i : Fin r ↦ (u i).1) (fun i : Fin r ↦ (B (u i)).1)
  let eE := (eInfModRep k hσ hτ hστ r).asModuleEquiv
  let ι_k : EInfMod k hσ hτ hστ r →ₗ[k] M := ι₀ ∘ₗ eE.toLinearMap
  have hS_a : ∀ s : S, aGen k σ • s.1 = 0 := fun s ↦ ((mem_kleinSocle σ τ s.1).mp (hSK ▸ s.2)).1
  have hS_b : ∀ s : S, bGen k τ • s.1 = 0 := fun s ↦ ((mem_kleinSocle σ τ s.1).mp (hSK ▸ s.2)).2
  have hι_a : ∀ x : EInfMod k hσ hτ hστ r, ι_k (aGen k σ • x) = aGen k σ • ι_k x := fun x ↦ by
    change ι₀ (eE (aGen k σ • x)) = aGen k σ • ι₀ (eE x); dsimp only [ι₀]
    rw [asModuleEquiv_smul eE _ _ eInfMod_aGen_smul_symm, eInfAOp_apply, pairSumMap_zero_fst,
      pairSumMap_smul_left (aGen k σ) _ _ (fun i ↦ hS_a (B (u i)))]
    let eFin : Fin r ≃ Fin ((r - 1) + 1) := finCongr (Nat.sub_add_cancel hr).symm
    rw [← Equiv.sum_comp eFin.symm]; conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [← Equiv.sum_comp eFin.symm, Fin.sum_univ_succ]
    have hlast : (if h : (eFin.symm (Fin.last (r - 1))).val + 1 < r then
        (eE x).1 ⟨(eFin.symm (Fin.last (r - 1))).val + 1, h⟩ else 0) •
        (B (u (eFin.symm (Fin.last (r - 1))))).1 = 0 := by
      split_ifs with h; { change (r - 1) + 1 < r at h; omega }; rw [zero_smul]
    rw [hlast, add_zero, show aGen k σ • (u (eFin.symm 0)).1 = (A (u ⟨0, hr⟩) : M) from rfl,
      hAu0, ZeroMemClass.coe_zero, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_val : (eFin.symm j.castSucc).val = j.val := rfl
    have hjs : eFin.symm j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
    split_ifs with hjt; swap; { exact absurd (by rw [hj_val]; omega) hjt }
    rw [show (⟨(eFin.symm j.castSucc).val + 1, hjt⟩ : Fin r) = ⟨j.val + 1, by omega⟩ from
      Fin.ext (congrArg (· + 1) hj_val), show eFin.symm j.castSucc = ⟨j.val, by omega⟩ from
      Fin.ext hj_val, show aGen k σ • (u (eFin.symm j.succ)).1 =
      (A (u ⟨j.val + 1, by omega⟩) : M) by rw [hjs]; rfl, ← hAB j.val (by omega), hjs]
  have hι_b : ∀ x : EInfMod k hσ hτ hστ r, ι_k (bGen k τ • x) = bGen k τ • ι_k x := fun x ↦ by
    change ι₀ (eE (bGen k τ • x)) = bGen k τ • ι₀ (eE x); dsimp only [ι₀]
    rw [asModuleEquiv_smul eE _ _ eInfMod_bGen_smul_symm, eInfBOp_apply, pairSumMap_zero_fst,
      pairSumMap_smul_left (bGen k τ) _ _ (fun i ↦ hS_b (B (u i)))]; rfl
  let ι : EInfMod k hσ hτ hστ r →ₗ[k[G]] M := linearMapKG_of_aGen_bGen k hσ hτ hστ ι_k hι_a hι_b
  let ψ₀ : (V × S) →ₗ[k] ((Fin r → k) × (Fin r → k)) :=
    ⟨⟨fun ⟨v, s⟩ ↦ (fun i ↦ g i (B v), fun i ↦ g i s), fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp⟩,
      fun _ ⟨_, _⟩ ↦ by ext <;> simp⟩
  have hψa : ∀ v s, ψ₀ (0, A v) = eInfAOp k r (ψ₀ (v, s)) := fun v s ↦ by
    ext i; · simp [ψ₀]
    · simp only [eInfAOp_apply, ψ₀, LinearMap.coe_mk, AddHom.coe_mk, map_zero]; split_ifs with hi
      · exact (hg_step i.val hi v).trans rfl
      · rw [show i = ⟨r - 1, Nat.sub_lt hr one_pos⟩ from Fin.ext (by have := i.isLt; dsimp; omega),
          hg_last_A v]
  have hψb : ∀ v s, ψ₀ (0, B v) = eInfBOp k r (ψ₀ (v, s)) := fun v s ↦ by ext i <;> simp [ψ₀]
  obtain ⟨ψ, hψ_left⟩ := pencil_kg_map_of_ops hσ hτ hστ eE (eInfAOp k r) (eInfBOp k r)
    eInfMod_aGen_smul_symm eInfMod_bGen_smul_symm hVS hSK ψ₀ hψa hψb
  have hcoord : (eE ((ψ ∘ₗ ι) (eInfU k hσ hτ hστ ⟨r - 1, Nat.sub_lt hr one_pos⟩))).1
      ⟨r - 1, Nat.sub_lt hr one_pos⟩ ≠ 0 := by
    have hι_ulast : ι (eInfU k hσ hτ hστ ⟨r - 1, Nat.sub_lt hr one_pos⟩) =
        (u ⟨r - 1, Nat.sub_lt hr one_pos⟩).1 := by
      change ι₀ (eE (eInfU k hσ hτ hστ ⟨r - 1, Nat.sub_lt hr one_pos⟩)) = _
      rw [eInfMod_asModuleEquiv_eInfU]; simp [ι₀, pairSumMap]
    rw [LinearMap.comp_apply, hι_ulast, hψ_left]
    simp only [ψ₀, LinearMap.coe_mk, AddHom.coe_mk, hg_last_one]; exact one_ne_zero
  have _ : Nontrivial (EInfMod k hσ hτ hστ r) := (eInfMod_indecomposable k hσ hτ hστ hr).nontrivial
  exact ⟨r, hr, ⟨(LinearEquiv.ofBijective ι (hM.bijective_of_bijective_comp
    (eInfMod_end_bijective_of_coord_ne_zero hr (ψ ∘ₗ ι) hcoord))).symm⟩⟩

end CaseThreeBEInf

section CaseThreeCAndClassification

private lemma caseThreeB_of_ker_ne_bot {k G M : Type*} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M)
    (hkerA : LinearMap.ker (pencilA k σ τ M hVS) ≠ ⊥) :
    (∃ r : ℕ, 1 ≤ r ∧ Nonempty (M ≃ₗ[k[G]] WMod k hσ hτ hστ r)) ∨
    (∃ r : ℕ, 1 ≤ r ∧ Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ r)) := by
  classical
  exact if hW : ∃ r : ℕ, ∃ u : Fin (r + 1) → V,
      IsWChain (pencilA k σ τ M hVS) (pencilB k σ τ M hVS) r u
    then Or.inl (wMod_equiv_of_isWChain hσ hτ hστ hM hVS hSK hW)
    else Or.inr (eInfMod_equiv_of_no_wChain hσ hτ hστ hM hVS hSK hkerA hW)

/-- **Case 3 (`ab = 0` and `im(a) + im(b) = ker(a) ∩ ker(b)`)**: an indecomposable
finite-dimensional `k[G]`-module is isomorphic to `E_{f,n}`, `W_{2n+1}`, `M_{2n+1}`, or
`E_{∞,n}`. -/
theorem caseThree_of_pencil {k G M : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M)
    (hab : ∀ m : M, (aGen k σ * bGen k τ) • m = 0)
    {V : Submodule k M} (hVS : IsCompl V (kleinImageSpace k σ τ M))
    (hSK : kleinImageSpace k σ τ M = kleinSocle k σ τ M) :
    IsClassifiedIndec k hσ hτ hστ M := by
  by_cases hA : Function.Bijective (pencilA k σ τ M hVS)
  · obtain ⟨f, hf, hfi, n, hn, h⟩ := ePolyMod_of_bijective_pencilA hσ hτ hστ hM hVS hSK hA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, hfi, n, hn, h⟩))))
  · by_cases hkerA : LinearMap.ker (pencilA k σ τ M hVS) = ⊥
    · have hinjA : Function.Injective (pencilA k σ τ M hVS) := LinearMap.ker_eq_bot.mp hkerA
      have hne : Module.finrank k V ≠ Module.finrank k (kleinImageSpace k σ τ M) := fun heq ↦
        hA ⟨hinjA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinjA⟩
      obtain ⟨Vstar, hVSstar⟩ := Submodule.exists_isCompl (kleinImageSpace k σ τ (DualMod k G M))
      obtain ⟨_, hSK_star, _, _, hker_star⟩ := dualMod_pencil_of_finrank_lt hab hVS hSK
        (lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinjA) hne) hVSstar.symm
      let _ : FiniteDimensional k (DualMod k G M) := (dualModEquiv k G M).symm.finiteDimensional
      rcases caseThreeB_of_ker_ne_bot hσ hτ hστ ((isIndecomposableModule_dual_iff k G M).mpr hM)
          hVSstar.symm hSK_star hker_star with ⟨r, hr, ⟨eW⟩⟩ | ⟨r, hr, ⟨eE⟩⟩
      · obtain ⟨eWM⟩ := dualMod_wMod k hσ hτ hστ r
        exact Or.inr (Or.inr (Or.inl ⟨r, hr,
          ⟨(dualDualEquiv k G M).trans ((dualMapEquiv eW.symm).trans eWM)⟩⟩))
      · obtain ⟨eEE⟩ := dualMod_eInfMod k hσ hτ hστ r
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr,
          ⟨(dualDualEquiv k G M).trans ((dualMapEquiv eE.symm).trans eEE)⟩⟩))))
    · rcases caseThreeB_of_ker_ne_bot hσ hτ hστ hM hVS hSK hkerA with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hr, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hr, h⟩))))

/-- **Completeness of the classification (`thm:class`)**: every finite-dimensional indecomposable
`k[V₄]`-module in characteristic `2` is isomorphic to one of `k[G]`, `k`, `M_{2n+1}`, `W_{2n+1}`,
`E_{f,n}`, or `E_{∞,n}`. -/
theorem klein_isClassifiedIndec_of_isIndecomposable {k G M : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M) :
    IsClassifiedIndec k hσ hτ hστ M := by
  by_cases hab : ∃ m : M, (aGen k σ * bGen k τ) • m ≠ 0
  · exact Or.inl (regMod_equiv_of_ab_ne_zero hσ hτ hστ hM hab)
  · push Not at hab; have hle := kleinImageSpace_le_kleinSocle hab
    by_cases hlt : kleinImageSpace k σ τ M < kleinSocle k σ τ M
    · exact Or.inr (Or.inl (trivialMod_equiv_of_image_lt_socle hσ hτ hστ hM hlt))
    · obtain ⟨V, hVS⟩ := Submodule.exists_isCompl (kleinImageSpace k σ τ M)
      exact caseThree_of_pencil hσ hτ hστ hM hab hVS.symm (eq_of_le_of_not_lt hle hlt)

universe u v

/-- Canonical index type parametrizing the complete, irredundant list of finite-dimensional
indecomposable `k[V₄]`-modules in characteristic `2`. -/
inductive IndecIndex (k : Type u) [Field k] where
  | reg | triv | m (n : ℕ) (hn : 1 ≤ n) | w (n : ℕ) (hn : 1 ≤ n)
  | ePoly (f : k[X]) (hf : f.Monic) (hf_irr : Irreducible f) (n : ℕ) (hn : 1 ≤ n)
  | eInf (n : ℕ) (hn : 1 ≤ n)

/-- The canonical `k[G]`-module representative indexed by `idx : IndecIndex k` (universe-lifted
to `Type (max u v)` so all summands live in a uniform universe). -/
abbrev IndecIndex.mod (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
    {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) (idx : IndecIndex k) : Type (max u v) :=
  match idx with
  | .reg => RegMod k G | .triv => ULift.{v} (TrivialMod k G)
  | .m n _ => ULift.{v} (MMod k hσ hτ hστ n) | .w n _ => ULift.{v} (WMod k hσ hτ hστ n)
  | .ePoly f _ _ n _ => ULift.{v} (EPolyMod k hσ hτ hστ f n)
  | .eInf n _ => ULift.{v} (EInfMod k hσ hτ hστ n)

noncomputable instance instAddCommGroupIndecIndexMod {k : Type u} {G : Type v} [Field k]
    [CharP k 2] [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    (idx : IndecIndex k) : AddCommGroup (idx.mod k hσ hτ hστ) := match idx with
  | .reg | .triv | .m _ _ | .w _ _ | .ePoly _ _ _ _ _ | .eInf _ _ => inferInstance
noncomputable instance instModuleKIndecIndexMod {k : Type u} {G : Type v} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    (idx : IndecIndex k) : Module k (idx.mod k hσ hτ hστ) := match idx with
  | .reg | .triv | .m _ _ | .w _ _ | .ePoly _ _ _ _ _ | .eInf _ _ => inferInstance
noncomputable instance instModuleKGIndecIndexMod {k : Type u} {G : Type v} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    (idx : IndecIndex k) : Module k[G] (idx.mod k hσ hτ hστ) := match idx with
  | .reg | .triv | .m _ _ | .w _ _ | .ePoly _ _ _ _ _ | .eInf _ _ => inferInstance
noncomputable instance instIsScalarTowerIndecIndexMod {k : Type u} {G : Type v} [Field k]
    [CharP k 2] [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    (idx : IndecIndex k) : IsScalarTower k k[G] (idx.mod k hσ hτ hστ) := match idx with
  | .reg | .triv | .m _ _ | .w _ _ | .ePoly _ _ _ _ _ | .eInf _ _ => inferInstance

private def IndecIndex.ord {k : Type u} [Field k] : IndecIndex k → ℕ
  | .reg => 0 | .triv => 1 | .m _ _ => 2 | .w _ _ => 3 | .ePoly _ _ _ _ _ => 4 | .eInf _ _ => 5

private lemma not_equiv_symm {R A B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (h : ¬ Nonempty (A ≃ₗ[R] B)) : ¬ Nonempty (B ≃ₗ[R] A) :=
  fun ⟨e⟩ ↦ h ⟨e.symm⟩

private lemma not_equiv_ulift {R : Type*} {A B : Type u} [Semiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] (h : ¬ Nonempty (A ≃ₗ[R] B)) :
    ¬ Nonempty (ULift.{v} A ≃ₗ[R] ULift.{v} B) :=
  fun ⟨e⟩ ↦ h ⟨ULift.moduleEquiv.symm.trans (e.trans ULift.moduleEquiv)⟩

private lemma not_equiv_uliftR {R : Type*} {A : Type (max u v)} {B : Type u} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] (h : ¬ Nonempty (A ≃ₗ[R] B)) :
    ¬ Nonempty (A ≃ₗ[R] ULift.{v} B) := fun ⟨e⟩ ↦ h ⟨e.trans ULift.moduleEquiv⟩

private lemma IndecIndex.mod_not_equiv_of_ord_le {k : Type u} {G : Type v} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {idx₁ idx₂ : IndecIndex k} (hord : idx₁.ord ≤ idx₂.ord) (hne : idx₁ ≠ idx₂) :
    ¬ Nonempty (idx₁.mod k hσ hτ hστ ≃ₗ[k[G]] idx₂.mod k hσ hτ hστ) := by
  match idx₁, idx₂ with
  | .reg, .reg | .triv, .triv => exact (hne rfl).elim
  | .reg, .triv => exact not_equiv_uliftR (not_equiv_symm (trivialMod_not_equiv_regMod k))
  | .reg, .m n _ => exact not_equiv_uliftR (regMod_not_equiv_mMod k hσ hτ hστ n)
  | .reg, .w n _ => exact not_equiv_uliftR (regMod_not_equiv_wMod k hσ hτ hστ n)
  | .reg, .ePoly f _ _ n _ => exact not_equiv_uliftR (regMod_not_equiv_ePolyMod k hσ hτ hστ f n)
  | .reg, .eInf n _ => exact not_equiv_uliftR (regMod_not_equiv_eInfMod k hσ hτ hστ n)
  | .triv, .m n hn => exact not_equiv_ulift (trivialMod_not_equiv_mMod k hσ hτ hστ hn)
  | .triv, .w n hn => exact not_equiv_ulift (trivialMod_not_equiv_wMod k hσ hτ hστ hn)
  | .triv, .ePoly f hf _ n _ =>
    exact not_equiv_ulift (trivialMod_not_equiv_ePolyMod k hσ hτ hστ hf n)
  | .triv, .eInf n _ => exact not_equiv_ulift (trivialMod_not_equiv_eInfMod k hσ hτ hστ n)
  | .m n₁ _, .m n₂ _ =>
    exact not_equiv_ulift (mMod_not_equiv_mMod_of_ne k hσ hτ hστ fun h ↦ hne (by subst h; rfl))
  | .m _ hn₁, .w _ _ => exact not_equiv_ulift (mMod_not_equiv_wMod k hσ hτ hστ (Or.inl hn₁))
  | .m n₁ _, .ePoly f hf _ n₂ _ =>
    exact not_equiv_ulift (mMod_not_equiv_ePolyMod k hσ hτ hστ hf n₁ n₂)
  | .m n₁ _, .eInf n₂ _ => exact not_equiv_ulift (mMod_not_equiv_eInfMod k hσ hτ hστ n₁ n₂)
  | .w n₁ _, .w n₂ _ =>
    exact not_equiv_ulift (wMod_not_equiv_wMod_of_ne k hσ hτ hστ fun h ↦ hne (by subst h; rfl))
  | .w n₁ _, .ePoly f hf _ n₂ _ =>
    exact not_equiv_ulift (wMod_not_equiv_ePolyMod k hσ hτ hστ hf n₁ n₂)
  | .w n₁ _, .eInf n₂ _ => exact not_equiv_ulift (wMod_not_equiv_eInfMod k hσ hτ hστ n₁ n₂)
  | .ePoly f₁ hf₁ hfi₁ n₁ hn₁, .ePoly f₂ hf₂ hfi₂ n₂ hn₂ =>
    refine not_equiv_ulift
      (ePolyMod_not_equiv_ePolyMod_of_ne k hσ hτ hστ hf₁ hfi₁ hn₁ hf₂ hfi₂ hn₂ fun h ↦ ?_)
    obtain ⟨hf, hn⟩ := Prod.mk.inj h; subst hf hn; exact hne rfl
  | .ePoly f₁ _ _ n₁ _, .eInf n₂ hn₂ =>
    exact not_equiv_ulift (not_equiv_symm (eInfMod_not_equiv_ePolyMod k hσ hτ hστ hn₂ f₁ n₁))
  | .eInf n₁ _, .eInf n₂ _ =>
    exact not_equiv_ulift
      (eInfMod_not_equiv_eInfMod_of_ne k hσ hτ hστ fun h ↦ hne (by subst h; rfl))
  | .triv, .reg | .m _ _, .reg | .m _ _, .triv | .w _ _, .reg | .w _ _, .triv | .w _ _, .m _ _
  | .ePoly _ _ _ _ _, .reg | .ePoly _ _ _ _ _, .triv | .ePoly _ _ _ _ _, .m _ _
  | .ePoly _ _ _ _ _, .w _ _ | .eInf _ _, .reg | .eInf _ _, .triv | .eInf _ _, .m _ _
  | .eInf _ _, .w _ _ | .eInf _ _, .ePoly _ _ _ _ _ => exact absurd hord (by simp [IndecIndex.ord])

/-- Distinct indices in `IndecIndex k` produce pairwise non-isomorphic `k[G]`-modules. -/
theorem IndecIndex.mod_not_equiv_of_ne {k : Type u} {G : Type v} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} {hσ : σ ≠ 1} {hτ : τ ≠ 1} {hστ : σ ≠ τ}
    {idx₁ idx₂ : IndecIndex k} (hne : idx₁ ≠ idx₂) :
    ¬ Nonempty (idx₁.mod k hσ hτ hστ ≃ₗ[k[G]] idx₂.mod k hσ hτ hστ) := by
  rcases Nat.le_total idx₁.ord idx₂.ord with h | h
  · exact IndecIndex.mod_not_equiv_of_ord_le h hne
  · exact not_equiv_symm (IndecIndex.mod_not_equiv_of_ord_le h (Ne.symm hne))

/-- **Theorem 2.2 (`thm:class`, complete and irredundant classification)**: every finite-dimensional
indecomposable `k[G]`-module over a field `k` of characteristic `2` is isomorphic to `idx.mod` for
a unique index `idx : IndecIndex k`. -/
theorem thm_class_complete_irredundant {k : Type u} {G : Type v} {M : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] (hM : TauCeti.IsIndecomposableModule k[G] M) :
    ∃! idx : IndecIndex k, Nonempty (M ≃ₗ[k[G]] idx.mod k hσ hτ hστ) := by
  obtain ⟨idx, ⟨e⟩⟩ : ∃ idx : IndecIndex k, Nonempty (M ≃ₗ[k[G]] idx.mod k hσ hτ hστ) := by
    rcases klein_isClassifiedIndec_of_isIndecomposable hσ hτ hστ hM with
      h | h | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨f, hf, hfi, n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩
    · obtain ⟨e⟩ := h; exact ⟨.reg, ⟨e⟩⟩
    · obtain ⟨e⟩ := h; exact ⟨.triv, ⟨e.trans ULift.moduleEquiv.symm⟩⟩
    · exact ⟨.m n hn, ⟨e.trans ULift.moduleEquiv.symm⟩⟩
    · exact ⟨.w n hn, ⟨e.trans ULift.moduleEquiv.symm⟩⟩
    · exact ⟨.ePoly f hf hfi n hn, ⟨e.trans ULift.moduleEquiv.symm⟩⟩
    · exact ⟨.eInf n hn, ⟨e.trans ULift.moduleEquiv.symm⟩⟩
  refine ⟨idx, ⟨e⟩, fun idx' ⟨e'⟩ ↦ by_contra fun hne ↦
    IndecIndex.mod_not_equiv_of_ne (k := k) (G := G) (σ := σ) (τ := τ) (hσ := hσ)
      (hτ := hτ) (hστ := hστ) hne ⟨e'.symm.trans e⟩⟩

/-- **Finite-dimensional Krull–Schmidt decomposition**: every finite-dimensional `k[G]`-module
over a field `k` of characteristic `2` is isomorphic to a finite direct sum of classified
indecomposable modules `(f i).mod`. -/
theorem klein_finiteDim_directSum_indec {k : Type u} {G : Type v} {M : Type*} [Field k] [CharP k 2]
    [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [FiniteDimensional k M] :
    ∃ (n : ℕ) (f : Fin n → IndecIndex k),
      Nonempty (M ≃ₗ[k[G]] ⨁ i : Fin n, (f i).mod k hσ hτ hστ) := by
  classical
  let _ : IsArtinian k[G] M := isArtinian_of_finiteDimensional
  obtain ⟨s, hs, ⟨eDS⟩⟩ := TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := k[G])
    (M := M)
  let eFin : ↥s ≃ Fin s.card := s.equivFin
  have hind : ∀ i : Fin s.card,
      ∃ idx : IndecIndex k, Nonempty (↥(eFin.symm i).1 ≃ₗ[k[G]] idx.mod k hσ hτ hστ) := by
    intro i; let N : Submodule k[G] M := (eFin.symm i).1
    let _ : FiniteDimensional k N :=
      Module.Finite.of_injective (N.subtype.restrictScalars k) Subtype.val_injective
    obtain ⟨idx, hex, _⟩ := thm_class_complete_irredundant hσ hτ hστ (hs N (eFin.symm i).2)
    exact ⟨idx, hex⟩
  choose f hf using hind
  exact ⟨s.card, f, ⟨eDS.trans ((DirectSum.lequivCongrLeft k[G] eFin).trans
    (DFinsupp.mapRange.linearEquiv fun i ↦ (hf i).some))⟩⟩

end CaseThreeCAndClassification

end Papers.arxiv_2507_11469
