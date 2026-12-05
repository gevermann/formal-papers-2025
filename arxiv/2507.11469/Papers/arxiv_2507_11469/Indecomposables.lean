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

public import Papers.arxiv_2507_11469.KleinAlgebra
public import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Odd-Dimensional Indecomposable Modules `k`, `k[G]`, and `M_{2n+1}`

This module formalizes the trivial module `k`, the regular module `k[G]`, and the `M`-shaped odd
indecomposable modules `M_{2n+1}` (`n ≥ 1`) of Section 2.B of Henry Harman,
*"The permutation dimension of the Klein 4-group"* (`arXiv:2507.11469`), together with the local
endomorphism-ring criterion used to prove indecomposability.

## Main declarations

- `Papers.arxiv_2507_11469.isLocalRing_of_surjective_nilpotent_ker`.
- `Papers.arxiv_2507_11469.kleinSocle`.
- `Papers.arxiv_2507_11469.TrivialMod`, `Papers.arxiv_2507_11469.RegMod`,
  `Papers.arxiv_2507_11469.MMod`.
- `Papers.arxiv_2507_11469.mU`, `Papers.arxiv_2507_11469.mV`,
  `Papers.arxiv_2507_11469.mBasis`, `Papers.arxiv_2507_11469.mMod_finrank`.
- `Papers.arxiv_2507_11469.trivialMod_indecomposable`,
  `Papers.arxiv_2507_11469.regMod_indecomposable`,
  `Papers.arxiv_2507_11469.mMod_indecomposable`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.B: trivial, regular, and `M_{2n+1}`
  constructions, diagrams, `a`/`b`-actions, and indecomposability.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open scoped MonoidAlgebra

section EndLocalHelper

/-- If `π : R →+* S` is surjective onto a local ring `S` with nilpotent kernel, then `R` is
local (assuming `R` is nontrivial). -/
lemma isLocalRing_of_surjective_nilpotent_ker {R S : Type*} [Ring R] [Ring S] [Nontrivial R]
    [IsLocalRing S] (π : R →+* S) (hsurj : Function.Surjective π)
    (hker : ∀ x : R, π x = 0 → IsNilpotent x) : IsLocalRing R := by
  have isUnit_of_isUnit_map : ∀ a : R, IsUnit (π a) → IsUnit a := by
    intro a ha
    obtain ⟨u, hu⟩ := ha
    obtain ⟨b, hb⟩ := hsurj (u⁻¹ : Sˣ)
    have h1ab : π (1 - a * b) = 0 := by
      rw [map_sub, map_one, map_mul, ← hu, hb, Units.mul_inv, sub_self]
    have h1ba : π (1 - b * a) = 0 := by
      rw [map_sub, map_one, map_mul, ← hu, hb, Units.inv_mul, sub_self]
    have hab_unit : IsUnit (a * b) := by
      have h := (hker (1 - a * b) h1ab).isUnit_one_sub
      rwa [sub_sub_cancel] at h
    have hba_unit : IsUnit (b * a) := by
      have h := (hker (1 - b * a) h1ba).isUnit_one_sub
      rwa [sub_sub_cancel] at h
    exact ⟨⟨a, b * hab_unit.unit⁻¹.1,
      by
        rw [← mul_assoc]
        simp,
      by
        have hr := hab_unit.unit.mul_inv
        have hba_eq : (b * a) * (b * (hab_unit.unit⁻¹ : Rˣ)) =
            b * ((a * b) * (hab_unit.unit⁻¹ : Rˣ)) := by simp only [mul_assoc]
        rw [show (a * b) * (hab_unit.unit⁻¹ : Rˣ) = 1 from by simp, mul_one] at hba_eq
        calc (b * (hab_unit.unit⁻¹ : Rˣ)) * a
            = (hba_unit.unit⁻¹ : Rˣ) * (b * a) * (b * (hab_unit.unit⁻¹ : Rˣ)) * a := by
              have hinv : (hba_unit.unit⁻¹ : Rˣ) * (b * a) = 1 := by simp
              rw [hinv, one_mul]
          _ = (hba_unit.unit⁻¹ : Rˣ) * ((b * a) * (b * (hab_unit.unit⁻¹ : Rˣ))) * a := by
              simp only [mul_assoc]
          _ = (hba_unit.unit⁻¹ : Rˣ) * b * a := by rw [hba_eq, mul_assoc]
          _ = 1 := by
              rw [mul_assoc]
              simp⟩, rfl⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (π a) with h | h
  · exact Or.inl (isUnit_of_isUnit_map a h)
  · rw [← map_one π, ← map_sub π] at h
    exact Or.inr (isUnit_of_isUnit_map (1 - a) h)

/-- The `k`-subspace `ker(a) ∩ ker(b)` of a `k[G]`-module `M`. -/
def kleinSocle (k : Type*) {G : Type*} [Field k] [Group G] (σ τ : G)
    (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] :
    Submodule k M where
  carrier := {x | aGen k σ • x = 0 ∧ bGen k τ • x = 0}
  zero_mem' := ⟨smul_zero _, smul_zero _⟩
  add_mem' hx hy := ⟨by rw [smul_add, hx.1, hy.1, add_zero],
    by rw [smul_add, hx.2, hy.2, add_zero]⟩
  smul_mem' c _ hx := ⟨by rw [smul_algebra_smul_comm, hx.1, smul_zero],
    by rw [smul_algebra_smul_comm, hx.2, smul_zero]⟩

@[simp]
lemma mem_kleinSocle {k : Type*} {G : Type*} [Field k] [Group G] (σ τ : G)
    {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (x : M) : x ∈ kleinSocle k σ τ M ↔ aGen k σ • x = 0 ∧ bGen k τ • x = 0 := Iff.rfl

end EndLocalHelper

section BasicFamilies

variable (k G : Type*) [Field k] [Group G]

/-- The trivial `k[G]`-module `k`. -/
abbrev TrivialMod := (Representation.trivial k G k).asModule

/-- The regular `k[G]`-module `k[G]`. -/
abbrev RegMod := k[G]

lemma trivialMod_finrank : Module.finrank k (TrivialMod k G) = 1 :=
  (Representation.trivial k G k).asModuleEquiv.finrank_eq.trans (Module.finrank_self k)

omit [Field k] [Group G] in
/-- The `k`-vector space isomorphism `TrivialMod k G ≃ₗ[k] k`. -/
noncomputable def trivialModEquiv : TrivialMod k G ≃ₗ[k] k :=
  (Representation.trivial k G k).asModuleEquiv

section SimpleRegular

variable [CharP k 2] [IsKleinFour G]

omit [IsKleinFour G] in
@[simp]
lemma trivialMod_aGen_smul (σ : G) (x : TrivialMod k G) : aGen k σ • x = 0 := by
  apply (Representation.trivial k G k).asModuleEquiv.injective
  rw [aGen_def, add_smul, one_smul, map_add, ← MonoidAlgebra.of_apply,
    Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
    Representation.trivial_apply, map_zero]
  exact charTwo_add_self_smul k ((Representation.trivial k G k).asModuleEquiv x)

omit [IsKleinFour G] in
@[simp]
lemma trivialMod_bGen_smul (τ : G) (x : TrivialMod k G) : bGen k τ • x = 0 :=
  trivialMod_aGen_smul k G τ x

lemma regMod_finrank : Module.finrank k (RegMod k G) = 4 :=
  klein_finrank_eq_four k

omit [CharP k 2] [IsKleinFour G] in
theorem trivialMod_indecomposable :
    TauCeti.IsIndecomposableModule k[G] (TrivialMod k G) :=
  let _ := klein_isSimpleModule_trivial k (G := G)
  TauCeti.IsSimpleModule.isIndecomposableModule

theorem regMod_indecomposable :
    TauCeti.IsIndecomposableModule k[G] (RegMod k G) :=
  let _ := klein_isLocalRing k (G := G)
  TauCeti.isIndecomposableModule_self k[G]

omit [IsKleinFour G] in
lemma trivialMod_ab_eq_zero (σ τ : G) (x : TrivialMod k G) :
    (aGen k σ * bGen k τ) • x = 0 := by
  rw [mul_smul, trivialMod_bGen_smul, smul_zero]

omit [CharP k 2] in
lemma regMod_ab_ne_zero {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) :
    (aGen k σ * bGen k τ) • (1 : RegMod k G) ≠ 0 := by
  rw [smul_eq_mul, mul_one]
  exact aGen_mul_bGen_ne_zero k hσ hτ hστ

end SimpleRegular

end BasicFamilies

section MFamily

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- Linear operator representing `a = σ + 1` on the carrier of `M_{2n+1}`. -/
def mAOp (n : ℕ) :
    ((Fin n → k) × (Fin (n + 1) → k)) →ₗ[k] ((Fin n → k) × (Fin (n + 1) → k)) where
  toFun p := (0, Fin.snoc p.1 0)
  map_add' p q := by
    ext i
    · simp
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    · simp
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Linear operator representing `b = τ + 1` on the carrier of `M_{2n+1}`. -/
def mBOp (n : ℕ) :
    ((Fin n → k) × (Fin (n + 1) → k)) →ₗ[k] ((Fin n → k) × (Fin (n + 1) → k)) where
  toFun p := (0, Fin.cons 0 p.1)
  map_add' p q := by
    ext i
    · simp
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by
    ext i
    · simp
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

omit [CharP k 2] in
lemma mAOp_comp_mAOp (n : ℕ) : mAOp k n ∘ₗ mAOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext i
  · simp [mAOp]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [mAOp]

omit [CharP k 2] in
lemma mBOp_comp_mBOp (n : ℕ) : mBOp k n ∘ₗ mBOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext i
  · simp [mBOp]
  · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [mBOp]

omit [CharP k 2] in
lemma mAOp_comp_mBOp (n : ℕ) : mAOp k n ∘ₗ mBOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext i
  · simp [mAOp, mBOp]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [mAOp, mBOp]

omit [CharP k 2] in
lemma mBOp_comp_mAOp (n : ℕ) : mBOp k n ∘ₗ mAOp k n = 0 := by
  apply LinearMap.ext; intro p
  ext i
  · simp [mAOp, mBOp]
  · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [mAOp, mBOp]

omit [CharP k 2] in
lemma mAOp_comm_mBOp (n : ℕ) : mAOp k n ∘ₗ mBOp k n = mBOp k n ∘ₗ mAOp k n := by
  rw [mAOp_comp_mBOp, mBOp_comp_mAOp]

/-- The `k[G]`-representation for `M_{2n+1}` (`n ≥ 1`). -/
noncomputable def mModRep (n : ℕ) :
    Representation k G ((Fin n → k) × (Fin (n + 1) → k)) :=
  mkKleinRep k hσ hτ hστ (mAOp k n) (mBOp k n)
    (mAOp_comp_mAOp k n) (mBOp_comp_mBOp k n) (mAOp_comm_mBOp k n)

/-- The `k[G]`-module `M_{2n+1}` of dimension `2n + 1`. -/
abbrev MMod (n : ℕ) := (mModRep k hσ hτ hστ n).asModule

/-- Upper basis element `u_i` (`i : Fin n`) of `M_{2n+1}`. -/
noncomputable def mU {n : ℕ} (i : Fin n) : MMod k hσ hτ hστ n :=
  (mModRep k hσ hτ hστ n).asModuleEquiv.symm (Pi.single i 1, 0)

/-- Lower basis element `v_j` (`j : Fin (n + 1)`) of `M_{2n+1}`. -/
noncomputable def mV {n : ℕ} (j : Fin (n + 1)) : MMod k hσ hτ hστ n :=
  (mModRep k hσ hτ hστ n).asModuleEquiv.symm (0, Pi.single j 1)

private lemma mModRep_aGen_smul (n : ℕ) (p : (Fin n → k) × (Fin (n + 1) → k)) :
    aGen k σ • ((mModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (mModRep k hσ hτ hστ n).asModuleEquiv.symm (mAOp k n p) :=
  mkKleinRep_aGen_smul k hσ hτ hστ (mAOp k n) (mBOp k n)
    (mAOp_comp_mAOp k n) (mBOp_comp_mBOp k n) (mAOp_comm_mBOp k n) p

private lemma mModRep_bGen_smul (n : ℕ) (p : (Fin n → k) × (Fin (n + 1) → k)) :
    bGen k τ • ((mModRep k hσ hτ hστ n).asModuleEquiv.symm p) =
      (mModRep k hσ hτ hστ n).asModuleEquiv.symm (mBOp k n p) :=
  mkKleinRep_bGen_smul k hσ hτ hστ (mAOp k n) (mBOp k n)
    (mAOp_comp_mAOp k n) (mBOp_comp_mBOp k n) (mAOp_comm_mBOp k n) p

lemma mMod_finrank (n : ℕ) : Module.finrank k (MMod k hσ hτ hστ n) = 2 * n + 1 := by
  rw [(mModRep k hσ hτ hστ n).asModuleEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Standard `k`-basis `{u_1,...,u_n} ∪ {v_0,...,v_n}` of `M_{2n+1}`. -/
noncomputable def mBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin (n + 1)) k (MMod k hσ hτ hστ n) :=
  ((Pi.basisFun k (Fin n)).prod (Pi.basisFun k (Fin (n + 1)))).map
    (mModRep k hσ hτ hστ n).asModuleEquiv.symm

@[simp]
lemma mBasis_inl (n : ℕ) (i : Fin n) :
    mBasis k hσ hτ hστ n (Sum.inl i) = mU k hσ hτ hστ i := by
  dsimp [mBasis, mU]
  congr 1
  ext r
  · simp [Pi.single_apply]
  · simp

@[simp]
lemma mBasis_inr (n : ℕ) (j : Fin (n + 1)) :
    mBasis k hσ hτ hστ n (Sum.inr j) = mV k hσ hτ hστ j := by
  dsimp [mBasis, mV]
  congr 1
  ext r
  · simp
  · simp [Pi.single_apply]

@[simp]
lemma mMod_aGen_u {n : ℕ} (i : Fin n) :
    aGen k σ • mU k hσ hτ hστ i = mV k hσ hτ hστ i.castSucc := by
  dsimp [mU, mV]
  rw [mModRep_aGen_smul]
  congr 1
  ext r
  · simp [mAOp]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) r
    · simp [mAOp, Fin.castSucc_ne_last]
    · simp only [mAOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hc ↦ h (Fin.castSucc_injective _ hc))]

@[simp]
lemma mMod_bGen_u {n : ℕ} (i : Fin n) :
    bGen k τ • mU k hσ hτ hστ i = mV k hσ hτ hστ i.succ := by
  dsimp [mU, mV]
  rw [mModRep_bGen_smul]
  congr 1
  ext r
  · simp [mBOp]
  · refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp [mBOp]
    · simp only [mBOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hc ↦ h (Fin.succ_injective _ hc))]

@[simp]
lemma mMod_aGen_v {n : ℕ} (j : Fin (n + 1)) :
    aGen k σ • mV k hσ hτ hστ j = 0 := by
  dsimp [mV]
  rw [mModRep_aGen_smul]
  rw [show mAOp k n (0, Pi.single j 1) = 0 by
    ext i
    · simp [mAOp]
    · refine Fin.lastCases ?_ (fun r ↦ ?_) i <;> simp [mAOp]]
  exact map_zero _

@[simp]
lemma mMod_bGen_v {n : ℕ} (j : Fin (n + 1)) :
    bGen k τ • mV k hσ hτ hστ j = 0 := by
  dsimp [mV]
  rw [mModRep_bGen_smul]
  rw [show mBOp k n (0, Pi.single j 1) = 0 by
    ext i
    · simp [mBOp]
    · refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp [mBOp]]
  exact map_zero _

lemma mMod_ab_eq_zero (n : ℕ) (x : MMod k hσ hτ hστ n) :
    (aGen k σ * bGen k τ) • x = 0 := by
  let ρ := mModRep k hσ hτ hστ n
  rw [mul_smul, ← ρ.asModuleEquiv.symm_apply_apply x]
  rw [mModRep_bGen_smul, mModRep_aGen_smul]
  have h0 : mAOp k n (mBOp k n (ρ.asModuleEquiv x)) = 0 :=
    LinearMap.congr_fun (mAOp_comp_mBOp k n) (ρ.asModuleEquiv x)
  rw [h0, map_zero]

lemma mMod_ker_a_inf_ker_b (n : ℕ) :
    ∀ x : MMod k hσ hτ hστ n,
      (aGen k σ • x = 0 ∧ bGen k τ • x = 0) ↔
        ((mModRep k hσ hτ hστ n).asModuleEquiv x).1 = 0 := by
  intro x
  let ρ := mModRep k hσ hτ hστ n
  have hx : x = ρ.asModuleEquiv.symm (ρ.asModuleEquiv x) :=
    (ρ.asModuleEquiv.symm_apply_apply x).symm
  conv_lhs => rw [hx, mModRep_aGen_smul, mModRep_bGen_smul]
  simp only [LinearEquiv.map_eq_zero_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mAOp, mBOp,
    LinearMap.coe_mk, AddHom.coe_mk, true_and]
  constructor
  · rintro ⟨ha, _⟩
    ext i
    simpa using congrFun ha i.castSucc
  · intro h1
    rw [h1]
    exact ⟨funext fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp,
      funext fun i ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp⟩

lemma mMod_socle_finrank (n : ℕ) :
    Module.finrank k (kleinSocle k σ τ (MMod k hσ hτ hστ n)) = n + 1 := by
  let e : kleinSocle k σ τ (MMod k hσ hτ hστ n) ≃ₗ[k] (Fin (n + 1) → k) :=
    { toFun := fun x ↦ ((mModRep k hσ hτ hστ n).asModuleEquiv x.1).2
      invFun := fun v ↦ ⟨(mModRep k hσ hτ hστ n).asModuleEquiv.symm (0, v),
        (mMod_ker_a_inf_ker_b k hσ hτ hστ n _).mpr (by rw [LinearEquiv.apply_symm_apply])⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h1 := (mMod_ker_a_inf_ker_b k hσ hτ hστ n x.1).mp x.2
        apply (mModRep k hσ hτ hστ n).asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext h1.symm rfl
      right_inv := fun v ↦ by dsimp; rw [LinearEquiv.apply_symm_apply]
      map_add' := fun x y ↦ by dsimp; rw [map_add, Prod.snd_add]
      map_smul' := fun c x ↦ by dsimp; rw [map_smul, Prod.smul_snd] }
  exact e.finrank_eq.trans (by simp)

/-- Every `k[G]`-endomorphism of `M_{2n+1}` (`n ≥ 1`) acts as a scalar on `M_{2n+1} / rad`. -/
private theorem mMod_end_structure {n : ℕ} (hn : 1 ≤ n)
    (F : Module.End k[G] (MMod k hσ hτ hστ n)) :
    let F₀ := (mModRep k hσ hτ hστ n).asModuleEquiv.toLinearMap ∘ₗ
      F.restrictScalars k ∘ₗ (mModRep k hσ hτ hστ n).asModuleEquiv.symm.toLinearMap
    ∃ c : k, (∀ u, (F₀ (u, 0)).1 = c • u) ∧ (∀ v, F₀ (0, v) = (0, c • v)) := by
  intro F₀
  let ρ := mModRep k hσ hτ hστ n
  have hFA : ∀ p, F₀ (mAOp k n p) = mAOp k n (F₀ p) := fun p ↦ by
    dsimp [F₀]
    rw [← mModRep_aGen_smul k hσ hτ hστ n p, F.map_smul]
    have hs := mModRep_aGen_smul k hσ hτ hστ n
      ((mModRep k hσ hτ hστ n).asModuleEquiv
        (F ((mModRep k hσ hτ hστ n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
  have hFB : ∀ p, F₀ (mBOp k n p) = mBOp k n (F₀ p) := fun p ↦ by
    dsimp [F₀]
    rw [← mModRep_bGen_smul k hσ hτ hστ n p, F.map_smul]
    have hs := mModRep_bGen_smul k hσ hτ hστ n
      ((mModRep k hσ hτ hστ n).asModuleEquiv
        (F ((mModRep k hσ hτ hστ n).asModuleEquiv.symm p)))
    rw [LinearEquiv.symm_apply_apply] at hs
    rw [hs, LinearEquiv.apply_symm_apply]
  have hF0_fst : ∀ v : Fin (n + 1) → k, (F₀ (0, v)).1 = 0 := by
    intro v
    have hsingle : ∀ j : Fin (n + 1), (F₀ (0, Pi.single j 1)).1 = 0 := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · let i₀ : Fin n := ⟨n - 1, by omega⟩
        have hlast : (0, Pi.single (Fin.last n) (1 : k)) = mBOp k n (Pi.single i₀ 1, 0) := by
          ext r
          · rfl
          · refine Fin.cases ?_ (fun s ↦ ?_) r
            · have hne : Fin.last n ≠ (0 : Fin (n + 1)) :=
                Fin.ext_iff.ne.mpr (by simp; omega)
              simp [mBOp, Pi.single_eq_of_ne hne.symm]
            · simp only [mBOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
              have hlast_eq : Fin.last n = i₀.succ := Fin.ext (by simp [i₀]; omega)
              rw [hlast_eq]
              by_cases hs : s = i₀
              · subst hs; simp
              · simp [Pi.single_eq_of_ne hs,
                  Pi.single_eq_of_ne (fun hc ↦ hs (Fin.succ_injective _ hc))]
        rw [hlast, hFB]
        rfl
      · have hcast : (0, Pi.single i.castSucc (1 : k)) = mAOp k n (Pi.single i 1, 0) := by
          ext r
          · rfl
          · refine Fin.lastCases ?_ (fun s ↦ ?_) r
            · simp [mAOp, Fin.castSucc_ne_last]
            · simp only [mAOp, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
              by_cases hs : s = i
              · subst hs; simp
              · simp [Pi.single_eq_of_ne hs,
                  Pi.single_eq_of_ne (fun hc ↦ hs (Fin.castSucc_injective _ hc))]
        rw [hcast, hFA]
        rfl
    have hv : (0, v) = ∑ j : Fin (n + 1), v j • ((0 : Fin n → k), Pi.single j (1 : k)) := by
      ext r
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, Prod.fst_sum]
    ext i
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, Prod.smul_fst, hsingle j, smul_zero, Pi.zero_apply]
  let φ : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := fun u ↦ (F₀ (u, 0)).1
      map_add' := fun u₁ u₂ ↦ by
        rw [show (u₁ + u₂, (0 : Fin (n + 1) → k)) = (u₁, 0) + (u₂, 0) by ext <;> simp,
          map_add, Prod.fst_add]
      map_smul' := fun r u ↦ by
        rw [show (r • u, (0 : Fin (n + 1) → k)) = r • (u, 0) by ext <;> simp,
          map_smul]
        rfl }
  let ψ : (Fin (n + 1) → k) →ₗ[k] (Fin (n + 1) → k) :=
    { toFun := fun v ↦ (F₀ (0, v)).2
      map_add' := fun v₁ v₂ ↦ by
        rw [show ((0 : Fin n → k), v₁ + v₂) = (0, v₁) + (0, v₂) by ext <;> simp,
          map_add, Prod.snd_add]
      map_smul' := fun r v ↦ by
        rw [show ((0 : Fin n → k), r • v) = r • (0, v) by ext <;> simp,
          map_smul]
        rfl }
  have hψA : ∀ u, ψ (Fin.snoc u 0) = Fin.snoc (φ u) 0 := fun u ↦ by
    change (F₀ (mAOp k n (u, 0))).2 = (mAOp k n (F₀ (u, 0))).2
    rw [hFA]
  have hψB : ∀ u, ψ (Fin.cons 0 u) = Fin.cons 0 (φ u) := fun u ↦ by
    change (F₀ (mBOp k n (u, 0))).2 = (mBOp k n (F₀ (u, 0))).2
    rw [hFB]
  have hsnoc_eq : ∀ (j : ℕ) (hj : j + 1 < n),
      Fin.snoc (Pi.single (⟨j + 1, hj⟩ : Fin n) (1 : k) : Fin n → k) 0 =
        Fin.cons (α := fun _ ↦ k) 0 (Pi.single (⟨j, by omega⟩ : Fin n) (1 : k)) := by
    intro j hj
    ext r
    refine Fin.cases ?_ (fun s ↦ ?_) r
    · have h0 : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, ← h0, Fin.cons_zero, Pi.single_eq_of_ne]
      intro h
      have := congrArg Fin.val h
      simp at this
    · simp only [Fin.cons_succ]
      by_cases hs : s.val + 1 < n
      · have hs' : s.succ = (⟨s.val + 1, hs⟩ : Fin n).castSucc := rfl
        rw [hs', Fin.snoc_castSucc]
        by_cases hje : s.val = j
        · have h1 : (⟨s.val + 1, hs⟩ : Fin n) = ⟨j + 1, hj⟩ := Fin.ext (by simp [hje])
          have h2 : s = ⟨j, by omega⟩ := Fin.ext hje
          rw [h1, h2]
          simp
        · rw [Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr (by simp; omega)),
            Pi.single_eq_of_ne (Fin.ext_iff.ne.mpr (by simp; omega))]
      · have hsl : s.val = n - 1 := by omega
        have hs_last : s.succ = Fin.last n := Fin.ext (by simp [hsl]; omega)
        rw [hs_last, Fin.snoc_last, Eq.comm, Pi.single_eq_of_ne]
        intro h
        have := congrArg Fin.val h
        simp only at this
        omega
  let c : Fin n → Fin n → k := fun i j ↦ φ (Pi.single j 1) i
  have hc_step : ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
      c ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = c ⟨i, by omega⟩ ⟨j, by omega⟩ := by
    intro i j hi hj
    have hsnoc := hsnoc_eq j hj
    have hcalc : Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0 =
        Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
      calc Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0
          = ψ (Fin.snoc (Pi.single (⟨j + 1, hj⟩ : Fin n) 1) 0) := (hψA _).symm
        _ = ψ (Fin.cons (α := fun _ ↦ k) 0 (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
              rw [hsnoc]
        _ = Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := hψB _
    have heq := congrFun hcalc (⟨i + 1, by omega⟩ : Fin (n + 1))
    have h1 : (⟨i + 1, by omega⟩ : Fin (n + 1)) = (⟨i + 1, hi⟩ : Fin n).castSucc := rfl
    have h2 : (⟨i + 1, by omega⟩ : Fin (n + 1)) = (⟨i, by omega⟩ : Fin n).succ := rfl
    conv_lhs at heq => rw [h1, Fin.snoc_castSucc]
    conv_rhs at heq => rw [h2, Fin.cons_succ]
    exact heq
  have hc_top : ∀ (j : ℕ) (hj : j + 1 < n), c ⟨0, by omega⟩ ⟨j + 1, hj⟩ = 0 := by
    intro j hj
    have hsnoc := hsnoc_eq j hj
    have hcalc : Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0 =
        Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
      calc Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0
          = ψ (Fin.snoc (Pi.single (⟨j + 1, hj⟩ : Fin n) 1) 0) := (hψA _).symm
        _ = ψ (Fin.cons (α := fun _ ↦ k) 0 (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
              rw [hsnoc]
        _ = Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := hψB _
    have heq := congrFun hcalc 0
    have h1 : (0 : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).castSucc := rfl
    conv_lhs at heq => rw [h1, Fin.snoc_castSucc]
    simpa using heq
  have hc_bot : ∀ (j : ℕ) (hj : j + 1 < n), c ⟨n - 1, by omega⟩ ⟨j, by omega⟩ = 0 := by
    intro j hj
    have hsnoc := hsnoc_eq j hj
    have hcalc : Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0 =
        Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
      calc Fin.snoc (φ (Pi.single (⟨j + 1, hj⟩ : Fin n) 1)) 0
          = ψ (Fin.snoc (Pi.single (⟨j + 1, hj⟩ : Fin n) 1) 0) := (hψA _).symm
        _ = ψ (Fin.cons (α := fun _ ↦ k) 0 (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := by
              rw [hsnoc]
        _ = Fin.cons (α := fun _ ↦ k) 0 (φ (Pi.single (⟨j, by omega⟩ : Fin n) 1)) := hψB _
    have heq := congrFun hcalc (Fin.last n)
    have h2 : Fin.last n = (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    conv_rhs at heq => rw [h2, Fin.cons_succ]
    simpa using heq.symm
  let c₀ : k := c ⟨0, by omega⟩ ⟨0, by omega⟩
  have hc_diag : ∀ (i : ℕ) (hi : i < n), c ⟨i, hi⟩ ⟨i, hi⟩ = c₀ := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hc_step i i hi hi]
      exact ih (by omega)
  have hc_upper : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), i < j → c ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro i
    induction i with
    | zero =>
      intro j _ hj hij
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      exact hc_top j' hj
    | succ i ih =>
      intro j hi hj hij
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hc_step i j' hi hj]
      exact ih j' (by omega) (by omega) (by omega)
  have hc_lower : ∀ (d i j : ℕ) (hi : i < n) (hj : j < n),
      n - 1 - i = d → j < i → c ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro i j hi hj hd hji
      have hieq : (⟨i, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hieq]
      exact hc_bot j (by omega)
    | succ d ih =>
      intro i j hi hj hd hji
      have hi1 : i + 1 < n := by omega
      have hj1 : j + 1 < n := by omega
      rw [← hc_step i j hi1 hj1]
      exact ih (i + 1) (j + 1) hi1 hj1 (by omega) (by omega)
  have hφ : ∀ u, φ u = c₀ • u := by
    intro u
    have hu : u = ∑ j : Fin n, u j • Pi.single j (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    ext i
    conv_lhs => rw [hu, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have := hc_diag i.val i.isLt
      change u i * c i i = c₀ * u i
      rw [Fin.eta] at this
      rw [this, mul_comm]
    · intro j _ hji
      change u j * c i j = 0
      rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji'
      · have h0 := hc_upper i.val j.val i.isLt j.isLt hij
        rw [Fin.eta, Fin.eta] at h0
        rw [h0, mul_zero]
      · exact absurd (Fin.ext hij.symm) hji
      · have h0 := hc_lower (n - 1 - i.val) i.val j.val i.isLt j.isLt rfl hji'
        rw [Fin.eta, Fin.eta] at h0
        rw [h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine ⟨c₀, hφ, fun v ↦ ?_⟩
  have hψ : ψ v = c₀ • v := by
    have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : k) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hsingle : ∀ j : Fin (n + 1), ψ (Pi.single j 1) = c₀ • Pi.single j 1 := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · let i₀ : Fin n := ⟨n - 1, by omega⟩
        have hcons : Fin.cons (α := fun _ ↦ k) 0 (Pi.single i₀ (1 : k)) =
            (Pi.single (Fin.last n) (1 : k) : Fin (n + 1) → k) := by
          ext r
          refine Fin.cases ?_ (fun s ↦ ?_) r
          · have hne : Fin.last n ≠ (0 : Fin (n + 1)) :=
              Fin.ext_iff.ne.mpr (by simp; omega)
            simp [Pi.single_eq_of_ne hne.symm]
          · have hlast_eq : Fin.last n = i₀.succ := Fin.ext (by simp [i₀]; omega)
            rw [hlast_eq]
            by_cases hs : s = i₀
            · subst hs; simp
            · simp [Pi.single_eq_of_ne hs,
                Pi.single_eq_of_ne (fun hc ↦ hs (Fin.succ_injective _ hc))]
        rw [← hcons, hψB, hφ]
        ext r
        refine Fin.cases ?_ (fun s ↦ ?_) r <;> simp
      · have hsnoc : Fin.snoc (Pi.single i (1 : k) : Fin n → k) 0 =
            (Pi.single i.castSucc (1 : k) : Fin (n + 1) → k) := by
          ext r
          refine Fin.lastCases ?_ (fun s ↦ ?_) r
          · simp [Fin.castSucc_ne_last]
          · simp only [Fin.snoc_castSucc]
            by_cases hs : s = i
            · subst hs; simp
            · simp [Pi.single_eq_of_ne hs,
                Pi.single_eq_of_ne (fun hc ↦ hs (Fin.castSucc_injective _ hc))]
        rw [← hsnoc, hψA, hφ]
        ext r
        refine Fin.lastCases ?_ (fun s ↦ ?_) r <;> simp
    conv_lhs => rw [hv, map_sum]
    conv_rhs => rw [hv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hsingle j, smul_comm]
  ext r
  · exact congrFun (hF0_fst v) r
  · exact congrFun hψ r

theorem mMod_indecomposable {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.IsIndecomposableModule k[G] (MMod k hσ hτ hστ n) := by
  let ρ := mModRep k hσ hτ hστ n
  have hnt : Nontrivial (MMod k hσ hτ hστ n) :=
    ⟨⟨mV k hσ hτ hστ 0, 0, fun h ↦ by
      have h' := congrArg (fun x ↦ (ρ.asModuleEquiv x).2 0) h
      dsimp [mV, ρ] at h'
      rw [LinearEquiv.apply_symm_apply, map_zero] at h'
      exfalso; simp at h'⟩⟩
  let u₀ : Fin n → k := Pi.single ⟨0, by omega⟩ 1
  let π : Module.End k[G] (MMod k hσ hτ hστ n) →+* k :=
    { toFun := fun F ↦ (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (u₀, 0)))).1 ⟨0, by omega⟩
      map_one' := by
        rw [one_apply_eq_self, LinearEquiv.apply_symm_apply]
        simp [u₀]
      map_zero' := by simp only [LinearMap.zero_apply, map_zero, Prod.fst_zero, Pi.zero_apply]
      map_add' := fun F₁ F₂ ↦ by rw [LinearMap.add_apply, map_add, Prod.fst_add, Pi.add_apply]
      map_mul' := fun F₁ F₂ ↦ by
        obtain ⟨c₁, hc₁u, hc₁v⟩ := mMod_end_structure k hσ hτ hστ hn F₁
        obtain ⟨c₂, hc₂u, hc₂v⟩ := mMod_end_structure k hσ hτ hστ hn F₂
        let F₁₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₁.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        let F₂₀ := ρ.asModuleEquiv.toLinearMap ∘ₗ
          F₂.restrictScalars k ∘ₗ ρ.asModuleEquiv.symm.toLinearMap
        have hF₂ : (ρ.asModuleEquiv (F₂ (ρ.asModuleEquiv.symm (u₀, 0)))).1 ⟨0, by omega⟩ = c₂ := by
          have := congrFun (hc₂u u₀) ⟨0, by omega⟩
          simpa [u₀] using this
        have hF₁ : (ρ.asModuleEquiv (F₁ (ρ.asModuleEquiv.symm (u₀, 0)))).1 ⟨0, by omega⟩ = c₁ := by
          have := congrFun (hc₁u u₀) ⟨0, by omega⟩
          simpa [u₀] using this
        have hsplit : F₂₀ (u₀, 0) = (c₂ • u₀, 0) + (0, (F₂₀ (u₀, 0)).2) := by
          ext i
          · change (F₂₀ (u₀, 0)).1 i = c₂ * u₀ i + 0
            rw [add_zero]
            exact congrFun (hc₂u u₀) i
          · simp
        have h12 : (ρ.asModuleEquiv ((F₁ * F₂) (ρ.asModuleEquiv.symm (u₀, 0)))).1 ⟨0, by omega⟩ =
            c₁ * c₂ := by
          change (F₁₀ (F₂₀ (u₀, 0))).1 ⟨0, by omega⟩ = c₁ * c₂
          rw [hsplit, map_add, Prod.fst_add, hc₁v,
            show ((0 : Fin n → k), c₁ • (F₂₀ (u₀, 0)).2).1 = 0 from rfl, add_zero,
            show (c₂ • u₀, (0 : Fin (n + 1) → k)) = c₂ • (u₀, 0) by ext <;> simp,
            map_smul, show (c₂ • F₁₀ (u₀, 0)).1 = c₂ • (F₁₀ (u₀, 0)).1 from rfl, hc₁u u₀]
          simp [u₀, mul_comm]
        rw [h12, hF₁, hF₂] }
  have hsurj : Function.Surjective π := fun c ↦
    ⟨c • 1, by
      change (ρ.asModuleEquiv ((c • (1 : Module.End k[G] _)) (ρ.asModuleEquiv.symm (u₀, 0)))).1
        ⟨0, by omega⟩ = c
      rw [LinearMap.smul_apply, one_apply_eq_self, map_smul, LinearEquiv.apply_symm_apply]
      simp [u₀]⟩
  have hker : ∀ F : Module.End k[G] (MMod k hσ hτ hστ n), π F = 0 → IsNilpotent F := by
    intro F hF
    obtain ⟨c, hcu, hcv⟩ := mMod_end_structure k hσ hτ hστ hn F
    have hc0 : c = 0 := by
      have h1 := congrFun (hcu u₀) ⟨0, by omega⟩
      change (ρ.asModuleEquiv (F (ρ.asModuleEquiv.symm (u₀, 0)))).1 ⟨0, by omega⟩ =
        c * u₀ ⟨0, by omega⟩ at h1
      simpa [u₀, π] using h1.symm.trans hF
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
      have hfst : (F₀ (p.1, 0)).1 = 0 := by rw [hcu p.1, hc0, zero_smul]
      have hsnd : F₀ (0, p.2) = 0 := by rw [hcv p.2, hc0, zero_smul, Prod.mk_zero_zero]
      calc F₀ p = F₀ ((p.1, 0) + (0, p.2)) := by rw [Prod.mk_add_mk, add_zero, zero_add]
        _ = F₀ (p.1, 0) + F₀ (0, p.2) := map_add _ _ _
        _ = F₀ (p.1, 0) := by rw [hsnd, add_zero]
        _ = (0, (F₀ (p.1, 0)).2) := Prod.ext hfst rfl
    rw [hF₀_split, hcv, hc0, zero_smul, Prod.mk_zero_zero]
  have _ : IsLocalRing (Module.End k[G] (MMod k hσ hτ hστ n)) :=
    isLocalRing_of_surjective_nilpotent_ker π hsurj hker
  exact TauCeti.isIndecomposableModule_of_isLocalRing_end

end MFamily

end Papers.arxiv_2507_11469
