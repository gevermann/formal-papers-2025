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

public import Papers.arxiv_2507_11469.Indecomposables
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Even-Dimensional Non-Projective Indecomposable Modules `E_{f,n}` and `E_{∞,n}`

This module formalizes the even-dimensional non-projective indecomposable `k[V₄]`-modules
`E_{f,n}` (for monic irreducible `f ∈ k[t]`, `n ≥ 1`) and `E_{∞,n}` (`n ≥ 1`) from Section 2.B
of Henry Harman, *"The permutation dimension of the Klein 4-group"*
(`arXiv:2507.11469`), together with their bases, `a`/`b`-actions, and indecomposability.

## Main declarations

- `Papers.arxiv_2507_11469.EPolyMod`, `Papers.arxiv_2507_11469.EMod`,
  `Papers.arxiv_2507_11469.EInfMod`.
- `Papers.arxiv_2507_11469.ePolyU`, `Papers.arxiv_2507_11469.ePolyV`,
  `Papers.arxiv_2507_11469.ePolyBasis`, `Papers.arxiv_2507_11469.ePolyMod_finrank`.
- `Papers.arxiv_2507_11469.eInfU`, `Papers.arxiv_2507_11469.eInfV`,
  `Papers.arxiv_2507_11469.eInfBasis`, `Papers.arxiv_2507_11469.eInfMod_finrank`.
- `Papers.arxiv_2507_11469.ePolyMod_indecomposable`,
  `Papers.arxiv_2507_11469.eInfLinearEquivEPoly`,
  `Papers.arxiv_2507_11469.eInfMod_indecomposable`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.B: `E_{f,n}` and `E_{∞,n}` constructions,
  diagrams, actions, and indecomposability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section EFamily

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- Linear operator representing `a = σ + 1` on `AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)`. -/
noncomputable def ePolyAOp (f : k[X]) (n : ℕ) :
    (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) →ₗ[k]
      (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) where
  toFun p := (0, p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

omit [CharP k 2] in
@[simp]
lemma ePolyAOp_apply (f : k[X]) (n : ℕ) (p : AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :
    ePolyAOp k f n p = (0, p.1) := rfl

/-- Linear operator representing `b = τ + 1` on `AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)`. -/
noncomputable def ePolyBOp (f : k[X]) (n : ℕ) :
    (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) →ₗ[k]
      (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) where
  toFun p := (0, AdjoinRoot.root (f ^ n) * p.1)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' c p := by
    ext
    · simp
    · dsimp
      rw [mul_smul_comm]

omit [CharP k 2] in
@[simp]
lemma ePolyBOp_apply (f : k[X]) (n : ℕ) (p : AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :
    ePolyBOp k f n p = (0, AdjoinRoot.root (f ^ n) * p.1) := rfl

omit [CharP k 2] in
lemma ePolyAOp_comp_ePolyAOp (f : k[X]) (n : ℕ) :
    ePolyAOp k f n ∘ₗ ePolyAOp k f n = 0 := by
  apply LinearMap.ext; intro p
  ext <;> simp [ePolyAOp_apply]

omit [CharP k 2] in
lemma ePolyBOp_comp_ePolyBOp (f : k[X]) (n : ℕ) :
    ePolyBOp k f n ∘ₗ ePolyBOp k f n = 0 := by
  apply LinearMap.ext; intro p
  ext <;> simp [ePolyBOp_apply]

omit [CharP k 2] in
lemma ePolyAOp_comm_ePolyBOp (f : k[X]) (n : ℕ) :
    ePolyAOp k f n ∘ₗ ePolyBOp k f n = ePolyBOp k f n ∘ₗ ePolyAOp k f n := by
  apply LinearMap.ext; intro p
  ext <;> simp [ePolyAOp_apply, ePolyBOp_apply]

/-- The `k[G]`-representation for `E_{f,n}`. -/
noncomputable def ePolyModRep (f : k[X]) (n : ℕ) :
    Representation k G (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :=
  mkKleinRep k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n)
    (ePolyAOp_comp_ePolyAOp k f n) (ePolyBOp_comp_ePolyBOp k f n)
    (ePolyAOp_comm_ePolyBOp k f n)

/-- The `k[G]`-module `E_{f,n}`. -/
abbrev EPolyMod (f : k[X]) (n : ℕ) := (ePolyModRep k hσ hτ hστ f n).asModule

/-- The `k[G]`-module `E_f := E_{f,1}`. -/
abbrev EMod (f : k[X]) := EPolyMod k hσ hτ hστ f 1

/-- Upper basis element `u_i` (`i : Fin (f ^ n).natDegree`) of `E_{f,n}`. -/
noncomputable def ePolyU {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    EPolyMod k hσ hτ hστ f n :=
  (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (AdjoinRoot.root (f ^ n) ^ i.val, 0)

/-- Lower basis element `v_i` (`i : Fin (f ^ n).natDegree`) of `E_{f,n}`. -/
noncomputable def ePolyV {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    EPolyMod k hσ hτ hστ f n :=
  (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (0, AdjoinRoot.root (f ^ n) ^ i.val)

private lemma ePolyModRep_aGen_smul (f : k[X]) (n : ℕ)
    (p : AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :
    aGen k σ • ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm p) =
      (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (ePolyAOp k f n p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n)
    (ePolyAOp_comp_ePolyAOp k f n) (ePolyBOp_comp_ePolyBOp k f n)
    (ePolyAOp_comm_ePolyBOp k f n) p

private lemma ePolyModRep_bGen_smul (f : k[X]) (n : ℕ)
    (p : AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :
    bGen k τ • ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm p) =
      (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (ePolyBOp k f n p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n)
    (ePolyAOp_comp_ePolyAOp k f n) (ePolyBOp_comp_ePolyBOp k f n)
    (ePolyAOp_comm_ePolyBOp k f n) p

lemma ePolyMod_finrank {f : k[X]} (hf : f.Monic) (n : ℕ) :
    Module.finrank k (EPolyMod k hσ hτ hστ f n) = 2 * (n * f.natDegree) := by
  have hfn : (f ^ n).Monic := hf.pow n
  let _ : Module.Finite k (AdjoinRoot (f ^ n)) := hfn.finite_adjoinRoot
  rw [(ePolyModRep k hσ hτ hστ f n).asModuleEquiv.finrank_eq, Module.finrank_prod]
  have hdim : Module.finrank k (AdjoinRoot (f ^ n)) = n * f.natDegree := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hfn).basis, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim, hf.natDegree_pow]
  rw [hdim]
  omega

/-- Standard `k`-basis `{u_0,...,u_{m-1}} ∪ {v_0,...,v_{m-1}}` of `E_{f,n}`. -/
noncomputable def ePolyBasis {f : k[X]} (hf : f.Monic) (n : ℕ) :
    Module.Basis (Fin (f ^ n).natDegree ⊕ Fin (f ^ n).natDegree) k
      (EPolyMod k hσ hτ hστ f n) :=
  ((AdjoinRoot.powerBasis' (hf.pow n)).basis.prod
    (AdjoinRoot.powerBasis' (hf.pow n)).basis).map
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm

@[simp]
lemma ePolyBasis_inl {f : k[X]} (hf : f.Monic) (n : ℕ) (i : Fin (f ^ n).natDegree) :
    ePolyBasis k hσ hτ hστ hf n (Sum.inl i) = ePolyU k hσ hτ hστ i := by
  dsimp only [ePolyBasis, ePolyU]
  let B := AdjoinRoot.powerBasis' (hf.pow n)
  let i' : Fin B.dim := i
  change ((B.basis.prod B.basis).map (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm)
      (Sum.inl i') =
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (AdjoinRoot.root (f ^ n) ^ i.val, 0)
  rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
    LinearMap.inl_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]

@[simp]
lemma ePolyBasis_inr {f : k[X]} (hf : f.Monic) (n : ℕ) (i : Fin (f ^ n).natDegree) :
    ePolyBasis k hσ hτ hστ hf n (Sum.inr i) = ePolyV k hσ hτ hστ i := by
  dsimp only [ePolyBasis, ePolyV]
  let B := AdjoinRoot.powerBasis' (hf.pow n)
  let i' : Fin B.dim := i
  change ((B.basis.prod B.basis).map (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm)
      (Sum.inr i') =
    (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (0, AdjoinRoot.root (f ^ n) ^ i.val)
  rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
    LinearMap.inr_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]

@[simp]
lemma ePolyMod_aGen_u {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    aGen k σ • ePolyU k hσ hτ hστ i = ePolyV k hσ hτ hστ i := by
  dsimp [ePolyU, ePolyV]
  rw [ePolyModRep_aGen_smul]
  rfl

lemma ePolyMod_bGen_u_lt {f : k[X]} {n : ℕ} {i : Fin (f ^ n).natDegree}
    (hi : i.val + 1 < (f ^ n).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ i = ePolyV k hσ hτ hστ ⟨i.val + 1, hi⟩ := by
  dsimp [ePolyU, ePolyV]
  rw [ePolyModRep_bGen_smul]
  congr 1
  ext <;> simp [ePolyBOp_apply, pow_succ']

lemma ePolyMod_bGen_u_last {f : k[X]} (hf : f.Monic) {n : ℕ}
    (hm : 0 < (f ^ n).natDegree) :
    bGen k τ • ePolyU k hσ hτ hστ ⟨(f ^ n).natDegree - 1, Nat.sub_lt hm zero_lt_one⟩ =
      ∑ i : Fin (f ^ n).natDegree,
        (f ^ n).coeff i.val • ePolyV k hσ hτ hστ i := by
  have hfn : (f ^ n).Monic := hf.pow n
  have hroot : AdjoinRoot.root (f ^ n) ^ (f ^ n).natDegree =
      ∑ i : Fin (f ^ n).natDegree,
        (f ^ n).coeff i.val • AdjoinRoot.root (f ^ n) ^ i.val := by
    have hev : Polynomial.aeval (AdjoinRoot.root (f ^ n)) (f ^ n) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have hpoly : f ^ n = Polynomial.X ^ (f ^ n).natDegree +
        ∑ i : Fin (f ^ n).natDegree,
          Polynomial.C ((f ^ n).coeff i.val) * Polynomial.X ^ i.val := by
      conv_lhs =>
        rw [Polynomial.as_sum_range_C_mul_X_pow (f ^ n),
          Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, hfn.coeff_natDegree,
          Polynomial.C_1, one_mul, add_comm]
    have hev' := congrArg (Polynomial.aeval (AdjoinRoot.root (f ^ n))) hpoly
    rw [hev, map_add, map_pow, Polynomial.aeval_X, map_sum] at hev'
    have hsum : ∑ i : Fin (f ^ n).natDegree,
        Polynomial.aeval (AdjoinRoot.root (f ^ n))
          (Polynomial.C ((f ^ n).coeff i.val) * Polynomial.X ^ i.val) =
        ∑ i : Fin (f ^ n).natDegree,
          (f ^ n).coeff i.val • AdjoinRoot.root (f ^ n) ^ i.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Algebra.smul_def]
    rw [hsum] at hev'
    have hadd : ∀ x : AdjoinRoot (f ^ n), x + x = 0 := fun x ↦ by
      rw [← one_smul k x, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]
    let S := ∑ i : Fin (f ^ n).natDegree, (f ^ n).coeff i.val • AdjoinRoot.root (f ^ n) ^ i.val
    calc AdjoinRoot.root (f ^ n) ^ (f ^ n).natDegree
        = AdjoinRoot.root (f ^ n) ^ (f ^ n).natDegree + (S + S) := by rw [hadd S, add_zero]
      _ = (AdjoinRoot.root (f ^ n) ^ (f ^ n).natDegree + S) + S := (add_assoc _ _ _).symm
      _ = S := by rw [← hev', zero_add]
  dsimp [ePolyU, ePolyV]
  rw [ePolyModRep_bGen_smul]
  have hpow : AdjoinRoot.root (f ^ n) *
      AdjoinRoot.root (f ^ n) ^ ((f ^ n).natDegree - 1) =
      AdjoinRoot.root (f ^ n) ^ (f ^ n).natDegree := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [ePolyBOp_apply]
  dsimp
  rw [hpow, hroot]
  have hprod : ((0 : AdjoinRoot (f ^ n)),
      ∑ i : Fin (f ^ n).natDegree, (f ^ n).coeff i.val • AdjoinRoot.root (f ^ n) ^ i.val) =
      ∑ i : Fin (f ^ n).natDegree,
        (f ^ n).coeff i.val • ((0 : AdjoinRoot (f ^ n)), AdjoinRoot.root (f ^ n) ^ i.val) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      simp
  rw [hprod, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

@[simp]
lemma ePolyMod_aGen_v {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    aGen k σ • ePolyV k hσ hτ hστ i = 0 := by
  dsimp [ePolyV]
  rw [ePolyModRep_aGen_smul]
  rw [show ePolyAOp k f n (0, AdjoinRoot.root (f ^ n) ^ i.val) = 0 by simp [ePolyAOp_apply]]
  exact map_zero _

@[simp]
lemma ePolyMod_bGen_v {f : k[X]} {n : ℕ} (i : Fin (f ^ n).natDegree) :
    bGen k τ • ePolyV k hσ hτ hστ i = 0 := by
  dsimp [ePolyV]
  rw [ePolyModRep_bGen_smul]
  rw [show ePolyBOp k f n (0, AdjoinRoot.root (f ^ n) ^ i.val) = 0 by simp [ePolyBOp_apply]]
  exact map_zero _

lemma ePolyMod_ab_eq_zero (f : k[X]) (n : ℕ) (x : EPolyMod k hσ hτ hστ f n) :
    (aGen k σ * bGen k τ) • x = 0 := by
  let ρ := ePolyModRep k hσ hτ hστ f n
  rw [mul_smul, ← ρ.asModuleEquiv.symm_apply_apply x]
  rw [ePolyModRep_bGen_smul, ePolyModRep_aGen_smul]
  have h0 : ePolyAOp k f n (ePolyBOp k f n (ρ.asModuleEquiv x)) = 0 :=
    Prod.ext rfl rfl
  rw [h0, map_zero]

lemma ePolyMod_ker_a_le_ker_b (f : k[X]) (n : ℕ) (x : EPolyMod k hσ hτ hστ f n) :
    aGen k σ • x = 0 → bGen k τ • x = 0 := by
  intro ha
  let ρ := ePolyModRep k hσ hτ hστ f n
  have hx : x = ρ.asModuleEquiv.symm (ρ.asModuleEquiv x) :=
    (ρ.asModuleEquiv.symm_apply_apply x).symm
  rw [hx, ePolyModRep_aGen_smul] at ha
  have h1 : (ρ.asModuleEquiv x).1 = 0 := by
    have ha' := congrArg (fun z ↦ (ρ.asModuleEquiv z).2) ha
    rw [LinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero, ePolyAOp_apply] at ha'
    exact ha'
  rw [hx, ePolyModRep_bGen_smul]
  apply ρ.asModuleEquiv.injective
  rw [LinearEquiv.apply_symm_apply, map_zero, ePolyBOp_apply, h1]
  exact Prod.ext rfl (mul_zero _)

lemma ePolyMod_ker_a_eq_range_a (f : k[X]) (n : ℕ) (x : EPolyMod k hσ hτ hστ f n) :
    aGen k σ • x = 0 ↔ ∃ y : EPolyMod k hσ hτ hστ f n, aGen k σ • y = x := by
  let ρ := ePolyModRep k hσ hτ hστ f n
  have hx : x = ρ.asModuleEquiv.symm (ρ.asModuleEquiv x) :=
    (ρ.asModuleEquiv.symm_apply_apply x).symm
  constructor
  · intro ha
    rw [hx, ePolyModRep_aGen_smul] at ha
    have h1 : (ρ.asModuleEquiv x).1 = 0 := by
      have ha' := congrArg (fun z ↦ (ρ.asModuleEquiv z).2) ha
      rw [LinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero, ePolyAOp_apply] at ha'
      exact ha'
    refine ⟨ρ.asModuleEquiv.symm ((ρ.asModuleEquiv x).2, 0), ?_⟩
    rw [ePolyModRep_aGen_smul]
    apply ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext h1.symm rfl
  · rintro ⟨y, rfl⟩
    rw [← mul_smul, aGen_sq, zero_smul]

omit [CharP k 2] in
private lemma isLocalRing_adjoinRoot_irreducible_pow {f : k[X]} (hf : Irreducible f)
    {n : ℕ} (hn : 1 ≤ n) : IsLocalRing (AdjoinRoot (f ^ n)) := by
  have hdeg : 0 < f.natDegree := by
    by_contra h0
    have hle : f.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hle
    obtain ⟨c, rfl⟩ := hle
    have hc : c ≠ 0 := fun h ↦ by simp [h] at hf
    exact hf.not_isUnit (isUnit_C.mpr hc.isUnit)
  have hfdeg : 0 < (f ^ n).natDegree := by
    rw [Polynomial.natDegree_pow]
    exact Nat.mul_pos hn hdeg
  have hnt : Nontrivial (AdjoinRoot (f ^ n)) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    rw [← map_one (AdjoinRoot.mk (f ^ n)), AdjoinRoot.mk_eq_zero] at h
    have hle := Polynomial.natDegree_le_of_dvd h one_ne_zero
    simp only [Polynomial.natDegree_one] at hle
    omega
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih p =>
  by_cases hfdvd : f ∣ p
  · right
    have hnil : IsNilpotent (AdjoinRoot.mk (f ^ n) p) := by
      refine ⟨n, ?_⟩
      rw [← map_pow, AdjoinRoot.mk_eq_zero]
      exact pow_dvd_pow_of_dvd hfdvd n
    exact hnil.isUnit_one_sub
  · left
    have hcop : IsCoprime (f ^ n) p := (hf.coprime_iff_not_dvd.mpr hfdvd).pow_left
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨⟨AdjoinRoot.mk (f ^ n) p, AdjoinRoot.mk (f ^ n) b, ?_, ?_⟩, rfl⟩
    · calc AdjoinRoot.mk (f ^ n) p * AdjoinRoot.mk (f ^ n) b
          = AdjoinRoot.mk (f ^ n) (a * (f ^ n) + b * p) := by
            rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, mul_comm]
        _ = 1 := by rw [hab, map_one]
    · calc AdjoinRoot.mk (f ^ n) b * AdjoinRoot.mk (f ^ n) p
          = AdjoinRoot.mk (f ^ n) (a * (f ^ n) + b * p) := by
            rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add]
        _ = 1 := by rw [hab, map_one]

private theorem ePolyMod_end_structure (f : k[X]) (n : ℕ)
    (F : Module.End k[G] (EPolyMod k hσ hτ hστ f n)) :
    let R := AdjoinRoot (f ^ n)
    let F₀ := (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.toLinearMap ∘ₗ
      F.restrictScalars k ∘ₗ (ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm.toLinearMap
    ∃ c : R, (∀ u, (F₀ (u, 0)).1 = c * u) ∧ (∀ v, F₀ (0, v) = (0, c * v)) := by
  intro R F₀
  let ρ := ePolyModRep k hσ hτ hστ f n
  have hFA : ∀ p, F₀ (ePolyAOp k f n p) = ePolyAOp k f n (F₀ p) := fun p ↦ by
    dsimp only [F₀]
    change (ePolyModRep k hσ hτ hστ f n).asModuleEquiv
        (F ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (ePolyAOp k f n p))) =
      ePolyAOp k f n (F₀ p)
    rw [← ePolyModRep_aGen_smul k hσ hτ hστ f n p, F.map_smul]
    have hs := ePolyModRep_aGen_smul k hσ hτ hστ f n
      ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv
        (F ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    rfl
  have hFB : ∀ p, F₀ (ePolyBOp k f n p) = ePolyBOp k f n (F₀ p) := fun p ↦ by
    dsimp only [F₀]
    change (ePolyModRep k hσ hτ hστ f n).asModuleEquiv
        (F ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm (ePolyBOp k f n p))) =
      ePolyBOp k f n (F₀ p)
    rw [← ePolyModRep_bGen_smul k hσ hτ hστ f n p, F.map_smul]
    have hs := ePolyModRep_bGen_smul k hσ hτ hστ f n
      ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv
        (F ((ePolyModRep k hσ hτ hστ f n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
    rfl
  let φ : R →ₗ[k] R :=
    { toFun := fun u ↦ (F₀ (u, 0)).1
      map_add' := fun u₁ u₂ ↦ by
        rw [show (u₁ + u₂, (0 : R)) = (u₁, 0) + (u₂, 0) by ext <;> simp,
          map_add, Prod.fst_add]
      map_smul' := fun r u ↦ by
        rw [show (r • u, (0 : R)) = r • (u, 0) by ext <;> simp, map_smul]
        rfl }
  have hF0v : ∀ v : R, F₀ (0, v) = (0, φ v) := fun v ↦ by
    have h := hFA (v, 0)
    simpa [ePolyAOp_apply, φ] using h
  have hφ_root : ∀ u : R, φ (AdjoinRoot.root (f ^ n) * u) = AdjoinRoot.root (f ^ n) * φ u :=
    fun u ↦ by
      have h := congrArg Prod.snd (hFB (u, 0))
      rw [ePolyBOp_apply, hF0v] at h
      exact h
  have hφ_mul := AdjoinRoot.eq_mulRight_of_root_mul hφ_root
  refine ⟨φ 1, fun u ↦ ?_, fun v ↦ ?_⟩
  · change φ u = φ 1 * u
    rw [mul_comm]
    exact LinearMap.congr_fun hφ_mul u
  · rw [hF0v v]
    congr 1
    rw [mul_comm]
    exact LinearMap.congr_fun hφ_mul v

theorem ePolyMod_indecomposable {f : k[X]} (hf : Irreducible f) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsIndecomposableModule k[G] (EPolyMod k hσ hτ hστ f n) := by
  let _ : IsLocalRing (AdjoinRoot (f ^ n)) := isLocalRing_adjoinRoot_irreducible_pow k hf hn
  let ρ := ePolyModRep k hσ hτ hστ f n
  have hnt : Nontrivial (EPolyMod k hσ hτ hστ f n) :=
    ⟨⟨ρ.asModuleEquiv.symm (1, 0), 0, fun h ↦ by
      have h' := congrArg (fun x ↦ (ρ.asModuleEquiv x).1) h
      rw [LinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero] at h'
      exact one_ne_zero h'⟩⟩
  let π : Module.End k[G] (EPolyMod k hσ hτ hστ f n) →+* AdjoinRoot (f ^ n) :=
    { toFun := fun F ↦ (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (1, 0)))).1
      map_one' := by rw [one_apply_eq_self, LinearEquiv.apply_symm_apply]
      map_zero' := by simp only [LinearMap.zero_apply, map_zero, Prod.fst_zero]
      map_add' := fun F₁ F₂ ↦ by rw [LinearMap.add_apply, map_add, Prod.fst_add]
      map_mul' := fun F₁ F₂ ↦ by
        obtain ⟨c₁, hc₁u, hc₁v⟩ := ePolyMod_end_structure k hσ hτ hστ f n F₁
        obtain ⟨c₂, hc₂u, hc₂v⟩ := ePolyMod_end_structure k hσ hτ hστ f n F₂
        let F₁₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₁.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        let F₂₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₂.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        have hF₂ : (ρ.asModuleEquiv (F₂ (ρ.asModuleEquiv.symm (1, 0)))).1 = c₂ := by
          simpa using hc₂u 1
        have hF₁ : (ρ.asModuleEquiv (F₁ (ρ.asModuleEquiv.symm (1, 0)))).1 = c₁ := by
          simpa using hc₁u 1
        have hsplit : F₂₀ (1, 0) = (c₂, 0) + (0, (F₂₀ (1, 0)).2) := by
          refine Prod.ext ?_ (by simp)
          change (F₂₀ (1, 0)).1 = c₂ + 0
          rw [add_zero]
          exact (hc₂u 1).trans (mul_one c₂)
        have h12 : (ρ.asModuleEquiv ((F₁ * F₂) (ρ.asModuleEquiv.symm (1, 0)))).1 = c₁ * c₂ := by
          change (F₁₀ (F₂₀ (1, 0))).1 = c₁ * c₂
          rw [hsplit, map_add, Prod.fst_add, hc₁v,
            show ((0 : AdjoinRoot (f ^ n)), c₁ * (F₂₀ (1, 0)).2).1 = 0 from rfl, add_zero,
            hc₁u c₂]
        rw [h12, hF₁, hF₂] }
  have hsurj : Function.Surjective π := fun c ↦ by
    let fc : (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) →ₗ[k]
        (AdjoinRoot (f ^ n) × AdjoinRoot (f ^ n)) :=
      { toFun := fun p ↦ (c * p.1, c * p.2)
        map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
        map_smul' := fun r _ ↦ by ext <;> simp }
    let F : EPolyMod k hσ hτ hστ f n →ₗ[k[G]] EPolyMod k hσ hτ hστ f n :=
      linearMapKG_of_aGen_bGen k hσ hτ hστ
        (ρ.asModuleEquiv.symm.toLinearMap ∘ₗ fc ∘ₗ ρ.asModuleEquiv.toLinearMap)
        (fun m ↦ by
          have hm : m = ρ.asModuleEquiv.symm (ρ.asModuleEquiv m) :=
            (ρ.asModuleEquiv.symm_apply_apply m).symm
          conv_lhs => rw [hm]
          conv_rhs => rw [hm]
          dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ρ]
          rw [ePolyModRep_aGen_smul, LinearEquiv.apply_symm_apply, ePolyModRep_aGen_smul]
          congr 1
          dsimp only [fc, ePolyAOp_apply]
          exact Prod.ext (mul_zero c) rfl)
        (fun m ↦ by
          have hm : m = ρ.asModuleEquiv.symm (ρ.asModuleEquiv m) :=
            (ρ.asModuleEquiv.symm_apply_apply m).symm
          conv_lhs => rw [hm]
          conv_rhs => rw [hm]
          dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ρ]
          rw [ePolyModRep_bGen_smul, LinearEquiv.apply_symm_apply, ePolyModRep_bGen_smul]
          congr 1
          dsimp only [fc, ePolyBOp_apply]
          exact Prod.ext (mul_zero c) (mul_left_comm c _ _))
    refine ⟨F, ?_⟩
    change (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (1, 0)))).1 = c
    dsimp only [F]
    rw [linearMapKG_of_aGen_bGen_apply]
    dsimp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, ρ, fc]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact mul_one c
  have hker : ∀ F : Module.End k[G] (EPolyMod k hσ hτ hστ f n), π F = 0 → IsNilpotent F := by
    intro F hF
    obtain ⟨c, hcu, hcv⟩ := ePolyMod_end_structure k hσ hτ hστ f n F
    have hc0 : c = 0 := by
      have h1 := hcu 1
      change (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (1, 0)))).1 = c * 1 at h1
      simpa [π] using h1.symm.trans hF
    refine ⟨2, ?_⟩
    ext x
    rw [sq, mul_apply_eq_comp, LinearMap.zero_apply]
    let p := ρ.asModuleEquiv x
    apply ρ.asModuleEquiv.injective
    rw [map_zero]
    let F₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
      F.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
    change F₀ (F₀ p) = 0
    have hF₀_split : F₀ p = (0, (F₀ (p.1, 0)).2) := by
      have hfst : (F₀ (p.1, 0)).1 = 0 := by rw [hcu p.1, hc0, zero_mul]
      have hsnd : F₀ (0, p.2) = 0 := by rw [hcv p.2, hc0, zero_mul, Prod.mk_zero_zero]
      calc F₀ p = F₀ ((p.1, 0) + (0, p.2)) := by rw [Prod.mk_add_mk, add_zero, zero_add]
        _ = F₀ (p.1, 0) + F₀ (0, p.2) := map_add _ _ _
        _ = F₀ (p.1, 0) := by rw [hsnd, add_zero]
        _ = (0, (F₀ (p.1, 0)).2) := Prod.ext hfst rfl
    rw [hF₀_split, hcv, hc0, zero_mul, Prod.mk_zero_zero]
  have _ : IsLocalRing (Module.End k[G] (EPolyMod k hσ hτ hστ f n)) :=
    isLocalRing_of_surjective_nilpotent_ker π hsurj hker
  exact TauCeti.isIndecomposableModule_of_isLocalRing_end

/-- Linear operator representing `a = σ + 1` on the carrier of `E_{∞,n}`. -/
def eInfAOp (n : ℕ) :
    ((Fin n → k) × (Fin n → k)) →ₗ[k] ((Fin n → k) × (Fin n → k)) where
  toFun p := (0, fun j ↦ if h : j.val + 1 < n then p.1 ⟨j.val + 1, h⟩ else 0)
  map_add' _ _ := by
    ext r
    · simp
    · dsimp
      split_ifs <;> simp
  map_smul' c _ := by
    ext r
    · simp
    · dsimp
      split_ifs <;> simp

omit [CharP k 2] in
@[simp]
lemma eInfAOp_apply (n : ℕ) (p : (Fin n → k) × (Fin n → k)) :
    eInfAOp k n p = (0, fun j ↦ if h : j.val + 1 < n then p.1 ⟨j.val + 1, h⟩ else 0) := rfl

/-- Linear operator representing `b = τ + 1` on the carrier of `E_{∞,n}`. -/
def eInfBOp (n : ℕ) :
    ((Fin n → k) × (Fin n → k)) →ₗ[k] ((Fin n → k) × (Fin n → k)) where
  toFun p := (0, p.1)
  map_add' _ _ := by ext r <;> simp
  map_smul' _ _ := by ext r <;> simp

omit [CharP k 2] in
@[simp]
lemma eInfBOp_apply (n : ℕ) (p : (Fin n → k) × (Fin n → k)) :
    eInfBOp k n p = (0, p.1) := rfl

omit [CharP k 2] in
lemma eInfAOp_comp_eInfAOp (n : ℕ) : eInfAOp k n ∘ₗ eInfAOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext r <;> simp [eInfAOp_apply]

omit [CharP k 2] in
lemma eInfBOp_comp_eInfBOp (n : ℕ) : eInfBOp k n ∘ₗ eInfBOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext r <;> simp [eInfBOp_apply]

omit [CharP k 2] in
lemma eInfAOp_comm_eInfBOp (n : ℕ) :
    eInfAOp k n ∘ₗ eInfBOp k n = eInfBOp k n ∘ₗ eInfAOp k n := by
  apply LinearMap.ext; intro p
  ext r <;> simp [eInfAOp_apply, eInfBOp_apply]

/-- The `k[G]`-representation for `E_{∞,n}` (`n ≥ 1`). -/
noncomputable def eInfModRep (n : ℕ) :
    Representation k G ((Fin n → k) × (Fin n → k)) :=
  mkKleinRep k hσ hτ hστ (eInfAOp k n) (eInfBOp k n)
    (eInfAOp_comp_eInfAOp k n) (eInfBOp_comp_eInfBOp k n) (eInfAOp_comm_eInfBOp k n)

/-- The `k[G]`-module `E_{∞,n}` of dimension `2n`. -/
abbrev EInfMod (n : ℕ) := (eInfModRep k hσ hτ hστ n).asModule

/-- Upper basis element `u_i` (`i : Fin n`) of `E_{∞,n}`. -/
noncomputable def eInfU {n : ℕ} (i : Fin n) : EInfMod k hσ hτ hστ n :=
  (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm (Pi.single i 1, 0)

/-- Lower basis element `v_i` (`i : Fin n`) of `E_{∞,n}`. -/
noncomputable def eInfV {n : ℕ} (i : Fin n) : EInfMod k hσ hτ hστ n :=
  (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm (0, Pi.single i 1)

private lemma eInfModRep_aGen_smul (n : ℕ) (p : (Fin n → k) × (Fin n → k)) :
    aGen k σ • ((eInfModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm (eInfAOp k n p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (eInfAOp k n) (eInfBOp k n)
    (eInfAOp_comp_eInfAOp k n) (eInfBOp_comp_eInfBOp k n) (eInfAOp_comm_eInfBOp k n) p

private lemma eInfModRep_bGen_smul (n : ℕ) (p : (Fin n → k) × (Fin n → k)) :
    bGen k τ • ((eInfModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm (eInfBOp k n p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (eInfAOp k n) (eInfBOp k n)
    (eInfAOp_comp_eInfAOp k n) (eInfBOp_comp_eInfBOp k n) (eInfAOp_comm_eInfBOp k n) p

lemma eInfMod_finrank (n : ℕ) : Module.finrank k (EInfMod k hσ hτ hστ n) = 2 * n := by
  rw [(eInfModRep k hσ hτ hστ n).asModuleEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- Standard `k`-basis `{u_0,...,u_{n-1}} ∪ {v_0,...,v_{n-1}}` of `E_{∞,n}`. -/
noncomputable def eInfBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) k (EInfMod k hσ hτ hστ n) :=
  ((Pi.basisFun k (Fin n)).prod (Pi.basisFun k (Fin n))).map
    (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm

@[simp]
lemma eInfBasis_inl (n : ℕ) (i : Fin n) :
    eInfBasis k hσ hτ hστ n (Sum.inl i) = eInfU k hσ hτ hστ i := by
  dsimp [eInfBasis, eInfU]
  congr 1
  ext r
  · simp [Pi.single_apply]
  · simp

@[simp]
lemma eInfBasis_inr (n : ℕ) (i : Fin n) :
    eInfBasis k hσ hτ hστ n (Sum.inr i) = eInfV k hσ hτ hστ i := by
  dsimp [eInfBasis, eInfV]
  congr 1
  ext r
  · simp
  · simp [Pi.single_apply]

@[simp]
lemma eInfMod_aGen_u_zero {n : ℕ} (hn : 0 < n) :
    aGen k σ • eInfU k hσ hτ hστ ⟨0, hn⟩ = 0 := by
  dsimp [eInfU]
  rw [eInfModRep_aGen_smul]
  rw [show (0 : EInfMod k hσ hτ hστ n) = (eInfModRep k hσ hτ hστ n).asModuleEquiv.symm 0
    from (map_zero _).symm]
  congr 1
  refine Prod.ext rfl (funext fun r ↦ ?_)
  rw [eInfAOp_apply]
  dsimp
  split_ifs with hr
  · have hne : (⟨r.val + 1, hr⟩ : Fin n) ≠ ⟨0, hn⟩ :=
      Fin.ext_iff.ne.mpr (by dsimp; omega)
    exact Pi.single_eq_of_ne hne (1 : k)
  · rfl

@[simp]
lemma eInfMod_aGen_u_succ {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    aGen k σ • eInfU k hσ hτ hστ ⟨i + 1, hi⟩ = eInfV k hσ hτ hστ ⟨i, by omega⟩ := by
  dsimp [eInfU, eInfV]
  rw [eInfModRep_aGen_smul]
  congr 1
  refine Prod.ext rfl (funext fun r ↦ ?_)
  rw [eInfAOp_apply]
  dsimp
  split_ifs with hr
  · by_cases h : r.val = i
    · have hr1 : (⟨r.val + 1, hr⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext (by simp [h])
      have hr2 : r = ⟨i, by omega⟩ := Fin.ext h
      rw [hr1, hr2, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun hc ↦ h (by simpa using congrArg Fin.val hc)),
        Pi.single_eq_of_ne (fun hc ↦ h (by
          have := congrArg Fin.val hc
          simp only at this
          omega))]
  · rw [Pi.single_eq_of_ne]
    intro hc
    have := congrArg Fin.val hc
    exact hr (by simp at this; omega)

@[simp]
lemma eInfMod_bGen_u {n : ℕ} (i : Fin n) :
    bGen k τ • eInfU k hσ hτ hστ i = eInfV k hσ hτ hστ i := by
  dsimp [eInfU, eInfV]
  rw [eInfModRep_bGen_smul, eInfBOp_apply]

@[simp]
lemma eInfMod_aGen_v {n : ℕ} (i : Fin n) : aGen k σ • eInfV k hσ hτ hστ i = 0 := by
  dsimp [eInfV]
  rw [eInfModRep_aGen_smul]
  rw [show eInfAOp k n (0, Pi.single i 1) = 0 from
    Prod.ext rfl (funext fun _ ↦ by simp [eInfAOp_apply])]
  exact map_zero _

@[simp]
lemma eInfMod_bGen_v {n : ℕ} (i : Fin n) : bGen k τ • eInfV k hσ hτ hστ i = 0 := by
  dsimp [eInfV]
  rw [eInfModRep_bGen_smul]
  rw [show eInfBOp k n (0, Pi.single i 1) = 0 from Prod.ext rfl rfl]
  exact map_zero _

lemma eInfMod_ab_eq_zero (n : ℕ) (x : EInfMod k hσ hτ hστ n) :
    (aGen k σ * bGen k τ) • x = 0 := by
  let ρ := eInfModRep k hσ hτ hστ n
  rw [mul_smul, ← ρ.asModuleEquiv.symm_apply_apply x]
  rw [eInfModRep_bGen_smul, eInfModRep_aGen_smul]
  have h0 : eInfAOp k n (eInfBOp k n (ρ.asModuleEquiv x)) = 0 := by
    rw [eInfBOp_apply, eInfAOp_apply]
    exact Prod.ext rfl (funext fun r ↦ by simp)
  rw [h0, map_zero]

lemma eInfMod_not_ker_a_le_ker_b {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ x : EInfMod k hσ hτ hστ n, aGen k σ • x = 0 → bGen k τ • x = 0 := by
  intro h
  have h0 := h (eInfU k hσ hτ hστ ⟨0, hn⟩) (eInfMod_aGen_u_zero k hσ hτ hστ hn)
  rw [eInfMod_bGen_u] at h0
  have h1 := congrArg (fun z ↦ ((eInfModRep k hσ hτ hστ n).asModuleEquiv z).2 ⟨0, hn⟩) h0
  dsimp [eInfV] at h1
  rw [LinearEquiv.apply_symm_apply, map_zero] at h1
  exfalso
  simp at h1

/-- Reversing indices identifies `E_{∞,n}(σ, τ)` with `E_{t,n}(τ, σ)`. -/
noncomputable def eInfLinearEquivEPoly (n : ℕ) :
    EInfMod k hσ hτ hστ n ≃ₗ[k[G]] EPolyMod k hτ hσ hστ.symm Polynomial.X n := by
  let R := AdjoinRoot (Polynomial.X ^ n : k[X])
  let B := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow n : (Polynomial.X ^ n : k[X]).Monic)
  let eFin : Fin n ≃ Fin B.dim :=
    finCongr (by rw [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow])
  let revFin : Fin n ≃ Fin n := Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev
  have hval : ∀ i : Fin n, (eFin i.rev).val = n - 1 - i.val := fun i ↦ by
    change i.rev.val = n - 1 - i.val
    rw [Fin.val_rev]
    omega
  let revEquiv : (Fin n → k) ≃ₗ[k] R :=
    { toFun := fun u ↦ ∑ i : Fin n, u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val)
      invFun := fun r i ↦ B.basis.repr r (eFin i.rev)
      left_inv := fun u ↦ by
        ext j
        have hpow : ∀ i : Fin n, AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val) =
            B.basis (eFin i.rev) := fun i ↦ by
          rw [B.basis_eq_pow, AdjoinRoot.powerBasis'_gen, hval i]
        change (B.basis.repr
            (∑ i : Fin n, u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val)))
          (eFin j.rev) = u j
        rw [map_sum, Finsupp.finsetSum_apply]
        simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · rw [hpow j, B.basis.repr_self, Finsupp.single_eq_same, mul_one]
        · intro i _ hij
          rw [hpow i, B.basis.repr_self,
            Finsupp.single_eq_of_ne (fun h ↦ hij (Fin.rev_injective (eFin.injective h.symm))),
            mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      right_inv := fun r ↦ by
        have hsum := B.basis.sum_repr r
        have hrw : (∑ i : Fin n, B.basis.repr r (eFin i.rev) •
            AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val)) =
            ∑ j : Fin B.dim, B.basis.repr r j • B.basis j := by
          refine Fintype.sum_equiv (revFin.trans eFin) _ _ fun i ↦ ?_
          rw [B.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
          simp only [Equiv.trans_apply, revFin, Equiv.coe_fn_mk]
          rw [hval i]
        change (∑ i : Fin n, B.basis.repr r (eFin i.rev) •
            AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val)) = r
        rw [hrw]
        exact hsum
      map_add' := fun u₁ u₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  let prodEq : ((Fin n → k) × (Fin n → k)) ≃ₗ[k] (R × R) := revEquiv.prodCongr revEquiv
  let ρ₁ := eInfModRep k hσ hτ hστ n
  let ρ₂ := ePolyModRep k hτ hσ hστ.symm Polynomial.X n
  let lin : EInfMod k hσ hτ hστ n ≃ₗ[k] EPolyMod k hτ hσ hστ.symm Polynomial.X n :=
    ρ₁.asModuleEquiv.trans (prodEq.trans ρ₂.asModuleEquiv.symm)
  have hroot_shift : ∀ u : Fin n → k,
      revEquiv (fun j ↦ if h : j.val + 1 < n then u ⟨j.val + 1, h⟩ else 0) =
        AdjoinRoot.root (Polynomial.X ^ n) * revEquiv u := by
    intro u
    change (∑ j : Fin n, (if h : j.val + 1 < n then u ⟨j.val + 1, h⟩ else 0) •
        AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - j.val)) =
      AdjoinRoot.root (Polynomial.X ^ n) *
        (∑ i : Fin n, u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val))
    rw [Finset.mul_sum]
    have hl : (∑ j : Fin n, (if h : j.val + 1 < n then u ⟨j.val + 1, h⟩ else 0) •
        AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - j.val)) =
        ∑ i : Fin n, if 0 < i.val then
          u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - i.val) else (0 : R) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_smul, add_zero,
          Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.zero_lt_succ, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : j.val + 1 < m + 1 := by omega
        simp [hj]
        rfl
    have hr : (∑ i : Fin n, AdjoinRoot.root (Polynomial.X ^ n) *
        (u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - 1 - i.val))) =
        ∑ i : Fin n, if 0 < i.val then
          u i • AdjoinRoot.root (Polynomial.X ^ n) ^ (n - i.val) else (0 : R) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul_comm, ← pow_succ']
      by_cases hi : 0 < i.val
      · simp only [hi, ↓reduceIte]
        have hexp : n - 1 - i.val + 1 = n - i.val := by omega
        rw [hexp]
      · simp only [hi, ↓reduceIte]
        have hi0 : i.val = 0 := by omega
        have hn0 : 0 < n := i.pos
        have hexp : n - 1 - i.val + 1 = n := by omega
        rw [hexp, show AdjoinRoot.root (Polynomial.X ^ n : k[X]) ^ n = (0 : R) from by
          rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self], smul_zero]
    exact hl.trans hr.symm
  let fwd := linearMapKG_of_aGen_bGen k hσ hτ hστ lin.toLinearMap
    (fun m ↦ by
      have hm : m = ρ₁.asModuleEquiv.symm (ρ₁.asModuleEquiv m) :=
        (ρ₁.asModuleEquiv.symm_apply_apply m).symm
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      dsimp only [LinearEquiv.coe_toLinearMap, lin, LinearEquiv.trans_apply]
      rw [eInfModRep_aGen_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change ρ₂.asModuleEquiv.symm (prodEq (eInfAOp k n (ρ₁.asModuleEquiv m))) =
        bGen k σ • ρ₂.asModuleEquiv.symm (prodEq (ρ₁.asModuleEquiv m))
      rw [ePolyModRep_bGen_smul]
      congr 1
      refine Prod.ext (map_zero revEquiv) ?_
      exact hroot_shift _)
    (fun m ↦ by
      have hm : m = ρ₁.asModuleEquiv.symm (ρ₁.asModuleEquiv m) :=
        (ρ₁.asModuleEquiv.symm_apply_apply m).symm
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      dsimp only [LinearEquiv.coe_toLinearMap, lin, LinearEquiv.trans_apply]
      rw [eInfModRep_bGen_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change ρ₂.asModuleEquiv.symm (prodEq (eInfBOp k n (ρ₁.asModuleEquiv m))) =
        aGen k τ • ρ₂.asModuleEquiv.symm (prodEq (ρ₁.asModuleEquiv m))
      rw [ePolyModRep_aGen_smul]
      congr 1
      exact Prod.ext (map_zero revEquiv) rfl)
  exact
    { toFun := fwd
      invFun := lin.symm
      left_inv := lin.left_inv
      right_inv := lin.right_inv
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul }

theorem eInfMod_indecomposable {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsIndecomposableModule k[G] (EInfMod k hσ hτ hστ n) := by
  exact (ePolyMod_indecomposable k hτ hσ hστ.symm (f := Polynomial.X)
    (Polynomial.irreducible_X) hn).of_linearEquiv
    (eInfLinearEquivEPoly k hσ hτ hστ n).symm

end EFamily

end Papers.arxiv_2507_11469
