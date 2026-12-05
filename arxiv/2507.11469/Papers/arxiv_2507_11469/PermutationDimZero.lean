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
public import TauCeti.RingTheory.KrullSchmidt.DirectSum
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Dimension-Zero Permutation Modules and Hom-Specification Criteria

Formalization of Section 2.E (`\label{sec:dim0}`: basis relabelling `θ = 1_k`; `w = u_0, x = v_0`;
`w = u_0, y = v_0`; `w = 1_k, x = a, y = b, z = ab`, and Theorem 2.10 `thm:dim0`) and Section 3.A
hom-specification criteria (lines 611–617) of Henry Harman, *"The permutation dimension of the Klein
4-group"* (`arXiv:2507.11469`).
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial DirectSum
open scoped MonoidAlgebra

universe w

section HomReg

variable (k : Type*) {G : Type*} [Field k] [Group G] {M : Type*} [AddCommGroup M] [Module k[G] M]

/-- Any `m : M` uniquely defines `RegMod k G →ₗ[k[G]] M` sending `w = 1 ↦ m` and
`(x, y, z) = (a, b, ab) ↦ (a • m, b • m, ab • m)` (Section 2.E, Section 3.A). -/
noncomputable def homFromReg (m : M) : RegMod k G →ₗ[k[G]] M := LinearMap.toSpanSingleton k[G] M m

@[simp] lemma homFromReg_apply (m : M) (r : RegMod k G) : homFromReg k m r = r • m := rfl
lemma homFromReg_apply_one (m : M) : homFromReg k m (1 : RegMod k G) = m := by simp
lemma homFromReg_apply_aGen (σ : G) (m : M) : homFromReg k m (aGen k σ) = aGen k σ • m := rfl
lemma homFromReg_apply_bGen (τ : G) (m : M) : homFromReg k m (bGen k τ) = bGen k τ • m := rfl
lemma homFromReg_apply_ab (σ τ : G) (m : M) :
    homFromReg k m (aGen k σ * bGen k τ) = (aGen k σ * bGen k τ) • m := rfl
theorem homFromReg_ext {φ ψ : RegMod k G →ₗ[k[G]] M}
    (h : φ (1 : RegMod k G) = ψ (1 : RegMod k G)) : φ = ψ := LinearMap.ext_ring h
theorem homFromReg_unique (m : M) : ∃! φ : RegMod k G →ₗ[k[G]] M, φ (1 : RegMod k G) = m :=
  ⟨homFromReg k m, homFromReg_apply_one k m,
    fun _ hφ ↦ homFromReg_ext k (hφ.trans (homFromReg_apply_one k m).symm)⟩

end HomReg

section HomCriteria

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

lemma eMod_degOne_bGen_u {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) :
    bGen k τ • ePolyU k hσ hτ hστ (⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩ :
        Fin (f ^ 1).natDegree) =
      f.coeff 0 • ePolyV k hσ hτ hστ ⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩ := by
  have h1 : (f ^ 1).natDegree = 1 := by rw [pow_one, hdeg]
  have h0 : 0 < (f ^ 1).natDegree := by rw [h1]; exact zero_lt_one
  have h := ePolyMod_bGen_u_last k hσ hτ hστ hf (n := 1) h0
  have hidx : (⟨(f ^ 1).natDegree - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin (f ^ 1).natDegree) =
      ⟨0, h0⟩ := Fin.ext (by change (f ^ 1).natDegree - 1 = 0; rw [h1])
  have hc0 : (f ^ 1).coeff 0 = f.coeff 0 := by rw [pow_one]
  have hsum : (∑ i : Fin (f ^ 1).natDegree, (f ^ 1).coeff i.val • ePolyV k hσ hτ hστ i) =
      f.coeff 0 • ePolyV k hσ hτ hστ ⟨0, h0⟩ := by
    rw [Finset.sum_eq_single ⟨0, h0⟩ (fun i _ hi ↦ absurd (Fin.ext (by have := i.isLt; omega)) hi)
      (fun hc ↦ absurd (Finset.mem_univ _) hc)]
    exact congrArg (· • ePolyV k hσ hτ hστ ⟨0, h0⟩) hc0
  rw [hidx, hsum] at h; exact h

@[simp] lemma eMod_X_bGen_u : bGen k τ •
    ePolyU k hσ hτ hστ (⟨0, by simp⟩ : Fin ((Polynomial.X : k[X]) ^ 1).natDegree) = 0 := by
  simpa using eMod_degOne_bGen_u k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X
@[simp] lemma eMod_X_add_one_bGen_u :
    bGen k τ • ePolyU k hσ hτ hστ (⟨0, by simp⟩ : Fin ((Polynomial.X + 1 : k[X]) ^ 1).natDegree) =
      ePolyV k hσ hτ hστ ⟨0, by simp⟩ := by
  have hm : (Polynomial.X + 1 : k[X]).Monic := by rw [← Polynomial.C_1]; exact monic_X_add_C 1
  have hd : (Polynomial.X + 1 : k[X]).natDegree = 1 := by
    rw [← Polynomial.C_1]; exact natDegree_X_add_C 1
  simpa using eMod_degOne_bGen_u k hσ hτ hστ hm hd
lemma eMod_X_add_one_abSum_u : (aGen k σ + bGen k τ) •
    ePolyU k hσ hτ hστ (⟨0, by simp⟩ : Fin ((Polynomial.X + 1 : k[X]) ^ 1).natDegree) = 0 := by
  rw [add_smul, ePolyMod_aGen_u, eMod_X_add_one_bGen_u]; exact charTwo_add_self_smul k _

section HomTarget

variable {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]

/-- Construct `TrivialMod k G →ₗ[k[G]] M` sending `θ = 1_k ↦ m` iff `a • m = b • m = 0` (§3.A). -/
noncomputable def homFromTrivial (m : M) (ha : aGen k σ • m = 0) (hb : bGen k τ • m = 0) :
    TrivialMod k G →ₗ[k[G]] M :=
  linearMapKG_of_aGen_bGen k hσ hτ hστ ((trivialModEquiv k G).toLinearMap.smulRight m)
    (fun _ ↦ by simp [trivialMod_aGen_smul, smul_algebra_smul_comm, ha])
    (fun _ ↦ by simp [trivialMod_bGen_smul, smul_algebra_smul_comm, hb])
@[simp] lemma homFromTrivial_apply (m : M) (ha : aGen k σ • m = 0) (hb : bGen k τ • m = 0)
    (x : TrivialMod k G) : homFromTrivial k hσ hτ hστ m ha hb x = trivialModEquiv k G x • m := rfl
lemma homFromTrivial_apply_gen (m : M) (ha : aGen k σ • m = 0) (hb : bGen k τ • m = 0) :
    homFromTrivial k hσ hτ hστ m ha hb ((trivialModEquiv k G).symm 1) = m := by
  rw [homFromTrivial_apply, LinearEquiv.apply_symm_apply, one_smul]
omit [CharP k 2] [IsKleinFour G] hσ hτ hστ in
theorem homFromTrivial_ext {φ ψ : TrivialMod k G →ₗ[k[G]] M}
    (h : φ ((trivialModEquiv k G).symm 1) = ψ ((trivialModEquiv k G).symm 1)) : φ = ψ := by
  ext1 x; have hx : x = (trivialModEquiv k G x) • (trivialModEquiv k G).symm 1 :=
    (trivialModEquiv k G).injective (by simp)
  rw [hx, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, h]
include hσ hτ hστ in
theorem homFromTrivial_iff (m : M) :
    (∃ φ : TrivialMod k G →ₗ[k[G]] M, φ ((trivialModEquiv k G).symm 1) = m) ↔
      (aGen k σ • m = 0 ∧ bGen k τ • m = 0) :=
  ⟨fun ⟨φ, h⟩ ↦ ⟨by rw [← h, ← φ.map_smul, trivialMod_aGen_smul, map_zero],
      by rw [← h, ← φ.map_smul, trivialMod_bGen_smul, map_zero]⟩,
   fun ⟨ha, hb⟩ ↦ ⟨homFromTrivial k hσ hτ hστ m ha hb, homFromTrivial_apply_gen _ _ _ _ _ _ _⟩⟩

/-- Construct `E_f →ₗ[k[G]] M` for monic degree-`1` `f` when `b • m = f.coeff 0 • (a • m)`. -/
noncomputable def homFromDegOne {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1)
    (m : M) (hb : bGen k τ • m = f.coeff 0 • (aGen k σ • m)) : EMod k hσ hτ hστ f →ₗ[k[G]] M :=
  let B := ePolyBasis k hσ hτ hστ hf 1
  let fMap : EMod k hσ hτ hστ f →ₗ[k] M :=
    B.constr k (Sum.elim (fun _ ↦ m) (fun _ ↦ aGen k σ • m))
  have h1 : (f ^ 1).natDegree = 1 := by rw [pow_one, hdeg]
  have h0 : 0 < (f ^ 1).natDegree := by rw [h1]; exact zero_lt_one
  have hfu : fMap (ePolyU k hσ hτ hστ ⟨0, h0⟩) = m := by
    dsimp only [fMap]; rw [← ePolyBasis_inl k hσ hτ hστ hf 1, Module.Basis.constr_basis]; rfl
  have hfv : fMap (ePolyV k hσ hτ hστ ⟨0, h0⟩) = aGen k σ • m := by
    dsimp only [fMap]; rw [← ePolyBasis_inr k hσ hτ hστ hf 1, Module.Basis.constr_basis]; rfl
  have haEq : fMap ∘ₗ aActionMap k σ (EMod k hσ hτ hστ f) = aActionMap k σ M ∘ₗ fMap :=
    B.ext fun x ↦ by
      rcases x with i | i <;> have hi : i = ⟨0, h0⟩ := Fin.ext (by have := i.isLt; omega) <;>
        subst hi <;> simp [B, ePolyMod_aGen_u, ePolyMod_aGen_v, hfu, hfv, ← mul_smul, aGen_sq]
  have hbEq : fMap ∘ₗ bActionMap k τ (EMod k hσ hτ hστ f) = bActionMap k τ M ∘ₗ fMap :=
    B.ext fun x ↦ by
      rcases x with i | i <;> have hi : i = ⟨0, h0⟩ := Fin.ext (by have := i.isLt; omega) <;>
        subst hi
      · simp [B, eMod_degOne_bGen_u k hσ hτ hστ hf hdeg, hfu, hfv, hb]
      · simp only [LinearMap.coe_comp, Function.comp_apply, B, ePolyBasis_inr, bActionMap_apply,
          ePolyMod_bGen_v, map_zero, hfv]
        rw [← mul_smul, ← aGen_mul_bGen_comm, mul_smul, hb, smul_algebra_smul_comm, ← mul_smul,
          aGen_sq, zero_smul, smul_zero]
  linearMapKG_of_aGen_bGen k hσ hτ hστ fMap
    (fun z ↦ LinearMap.congr_fun haEq z) (fun z ↦ LinearMap.congr_fun hbEq z)
lemma homFromDegOne_apply_u {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) (m : M)
    (hb : bGen k τ • m = f.coeff 0 • (aGen k σ • m)) : homFromDegOne k hσ hτ hστ hf hdeg m hb
      (ePolyU k hσ hτ hστ ⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩) = m := by
  change ((ePolyBasis k hσ hτ hστ hf 1).constr k _) (ePolyU k hσ hτ hστ _) = m
  rw [← ePolyBasis_inl k hσ hτ hστ hf 1, Module.Basis.constr_basis]; rfl
lemma homFromDegOne_apply_v {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) (m : M)
    (hb : bGen k τ • m = f.coeff 0 • (aGen k σ • m)) : homFromDegOne k hσ hτ hστ hf hdeg m hb
      (ePolyV k hσ hτ hστ ⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩) = aGen k σ • m := by
  change ((ePolyBasis k hσ hτ hστ hf 1).constr k _) (ePolyV k hσ hτ hστ _) = aGen k σ • m
  rw [← ePolyBasis_inr k hσ hτ hστ hf 1, Module.Basis.constr_basis]; rfl
lemma homFromDegOne_ext {f : k[X]} (hf : f.Monic) (hdeg : f.natDegree = 1)
    {φ ψ : EMod k hσ hτ hστ f →ₗ[k[G]] M}
    (h : φ (ePolyU k hσ hτ hστ ⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩) =
      ψ (ePolyU k hσ hτ hστ ⟨0, by rw [pow_one, hdeg]; exact zero_lt_one⟩)) : φ = ψ := by
  have h1 : (f ^ 1).natDegree = 1 := by rw [pow_one, hdeg]
  have h0 : 0 < (f ^ 1).natDegree := by rw [h1]; exact zero_lt_one
  have hres : φ.restrictScalars k = ψ.restrictScalars k := (ePolyBasis k hσ hτ hστ hf 1).ext
    fun x ↦ by
      rcases x with i | i <;> have hi : i = ⟨0, h0⟩ := Fin.ext (by have := i.isLt; omega) <;>
        subst hi
      · simpa using h
      · simp only [LinearMap.restrictScalars_apply, ePolyBasis_inr]
        rw [← ePolyMod_aGen_u k hσ hτ hστ ⟨0, h0⟩, φ.map_smul, ψ.map_smul, h]
  ext1 x; exact LinearMap.congr_fun hres x

/-- Construct `E_t →ₗ[k[G]] M` sending `w = u_0 ↦ m` (and `x = v_0 ↦ a • m`) iff `b • m = 0`
(Section 2.E, Section 3.A(i)). -/
noncomputable def homFromEt (m : M) (hb : bGen k τ • m = 0) :
    EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] M :=
  homFromDegOne k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X m (by simpa using hb)
@[simp] lemma homFromEt_apply_u (m : M) (hb : bGen k τ • m = 0) :
    homFromEt k hσ hτ hστ m hb (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = m :=
  homFromDegOne_apply_u k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X m _
@[simp] lemma homFromEt_apply_v (m : M) (hb : bGen k τ • m = 0) :
    homFromEt k hσ hτ hστ m hb (ePolyV k hσ hτ hστ ⟨0, by simp⟩) = aGen k σ • m :=
  homFromDegOne_apply_v k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X m _
theorem homFromEt_ext {φ ψ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] M}
    (h : φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = ψ (ePolyU k hσ hτ hστ ⟨0, by simp⟩)) : φ = ψ :=
  homFromDegOne_ext k hσ hτ hστ Polynomial.monic_X Polynomial.natDegree_X h
theorem homFromEt_iff (m : M) : (∃ φ : EMod k hσ hτ hστ Polynomial.X →ₗ[k[G]] M,
    φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = m) ↔ bGen k τ • m = 0 :=
  ⟨fun ⟨φ, h⟩ ↦ by rw [← h, ← φ.map_smul, eMod_X_bGen_u, map_zero],
   fun hb ↦ ⟨homFromEt k hσ hτ hστ m hb, homFromEt_apply_u k hσ hτ hστ m hb⟩⟩

/-- Construct `E_{t+1} →ₗ[k[G]] M` sending `w = u_0 ↦ m` (and `x = v_0 ↦ a • m`) iff
`(a + b) • m = 0` (Section 2.E, Section 3.A(ii)). -/
noncomputable def homFromEt1 (m : M) (hab : (aGen k σ + bGen k τ) • m = 0) :
    EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] M :=
  homFromDegOne k hσ hτ hστ (by rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1)
    (by rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1) m (by
      have h0 : aGen k σ • m + bGen k τ • m = 0 := by rwa [add_smul] at hab
      simpa using (add_left_cancel (a := aGen k σ • m) (by rw [h0, charTwo_add_self_smul k])).symm)
@[simp] lemma homFromEt1_apply_u (m : M) (hab : (aGen k σ + bGen k τ) • m = 0) :
    homFromEt1 k hσ hτ hστ m hab (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = m :=
  homFromDegOne_apply_u k hσ hτ hστ _ _ m _
@[simp] lemma homFromEt1_apply_v (m : M) (hab : (aGen k σ + bGen k τ) • m = 0) :
    homFromEt1 k hσ hτ hστ m hab (ePolyV k hσ hτ hστ ⟨0, by simp⟩) = aGen k σ • m :=
  homFromDegOne_apply_v k hσ hτ hστ _ _ m _
theorem homFromEt1_ext {φ ψ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] M}
    (h : φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = ψ (ePolyU k hσ hτ hστ ⟨0, by simp⟩)) : φ = ψ :=
  homFromDegOne_ext k hσ hτ hστ (by rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1)
    (by rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1) h
theorem homFromEt1_iff (m : M) : (∃ φ : EMod k hσ hτ hστ (Polynomial.X + 1) →ₗ[k[G]] M,
    φ (ePolyU k hσ hτ hστ ⟨0, by simp⟩) = m) ↔ (aGen k σ + bGen k τ) • m = 0 :=
  ⟨fun ⟨φ, h⟩ ↦ by rw [← h, ← φ.map_smul, eMod_X_add_one_abSum_u, map_zero],
   fun hab ↦ ⟨homFromEt1 k hσ hτ hστ m hab, homFromEt1_apply_u k hσ hτ hστ m hab⟩⟩

/-- Construct `E_∞ →ₗ[k[G]] M` sending `w = u_0 ↦ m` (and `y = v_0 ↦ b • m`) iff `a • m = 0`
(Section 2.E, Section 3.A(iii)). -/
noncomputable def homFromEInf (m : M) (ha : aGen k σ • m = 0) :
    EInfMod k hσ hτ hστ 1 →ₗ[k[G]] M :=
  let B := eInfBasis k hσ hτ hστ 1
  let f : EInfMod k hσ hτ hστ 1 →ₗ[k] M :=
    B.constr k (Sum.elim (fun _ ↦ m) (fun _ ↦ bGen k τ • m))
  have hfu : f (eInfU k hσ hτ hστ 0) = m := by
    dsimp only [f]; rw [← eInfBasis_inl k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
  have hfv : f (eInfV k hσ hτ hστ 0) = bGen k τ • m := by
    dsimp only [f]; rw [← eInfBasis_inr k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
  have haEq : f ∘ₗ aActionMap k σ (EInfMod k hσ hτ hστ 1) = aActionMap k σ M ∘ₗ f := B.ext fun x ↦
    by rcases x with i | i <;> fin_cases i
       · simp only [LinearMap.coe_comp, Function.comp_apply, B, eInfBasis_inl, aActionMap_apply]
         rw [eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, map_zero]
         change 0 = aGen k σ • f (eInfU k hσ hτ hστ 0); rw [hfu, ha]
       · simp only [LinearMap.coe_comp, Function.comp_apply, B, eInfBasis_inr, Fin.zero_eta,
           aActionMap_apply, eInfMod_aGen_v, map_zero, hfv]
         rw [← mul_smul, aGen_mul_bGen_comm, mul_smul, ha, smul_zero]
  have hbEq : f ∘ₗ bActionMap k τ (EInfMod k hσ hτ hστ 1) = bActionMap k τ M ∘ₗ f := B.ext fun x ↦
    by rcases x with i | i <;> fin_cases i <;>
         simp [B, eInfMod_bGen_u, eInfMod_bGen_v, hfu, hfv, ← mul_smul, bGen_sq]
  linearMapKG_of_aGen_bGen k hσ hτ hστ f
    (fun z ↦ LinearMap.congr_fun haEq z) (fun z ↦ LinearMap.congr_fun hbEq z)
@[simp] lemma homFromEInf_apply_u (m : M) (ha : aGen k σ • m = 0) :
    homFromEInf k hσ hτ hστ m ha (eInfU k hσ hτ hστ 0) = m := by
  change ((eInfBasis k hσ hτ hστ 1).constr k _) (eInfU k hσ hτ hστ 0) = m
  rw [← eInfBasis_inl k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
@[simp] lemma homFromEInf_apply_v (m : M) (ha : aGen k σ • m = 0) :
    homFromEInf k hσ hτ hστ m ha (eInfV k hσ hτ hστ 0) = bGen k τ • m := by
  change ((eInfBasis k hσ hτ hστ 1).constr k _) (eInfV k hσ hτ hστ 0) = bGen k τ • m
  rw [← eInfBasis_inr k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
theorem homFromEInf_ext {φ ψ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] M}
    (h : φ (eInfU k hσ hτ hστ 0) = ψ (eInfU k hσ hτ hστ 0)) : φ = ψ := by
  have hres : φ.restrictScalars k = ψ.restrictScalars k := (eInfBasis k hσ hτ hστ 1).ext fun x ↦ by
    rcases x with i | i <;> fin_cases i
    · simpa using h
    · simp only [LinearMap.restrictScalars_apply, eInfBasis_inr, Fin.zero_eta]
      rw [← eInfMod_bGen_u k hσ hτ hστ 0, φ.map_smul, ψ.map_smul, h]
  ext1 x; exact LinearMap.congr_fun hres x
theorem homFromEInf_iff (m : M) : (∃ φ : EInfMod k hσ hτ hστ 1 →ₗ[k[G]] M,
    φ (eInfU k hσ hτ hστ 0) = m) ↔ aGen k σ • m = 0 :=
  ⟨fun ⟨φ, h⟩ ↦ by rw [← h, ← φ.map_smul, ← Fin.zero_eta,
      eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one, map_zero],
   fun ha ↦ ⟨homFromEInf k hσ hτ hστ m ha, homFromEInf_apply_u k hσ hτ hστ m ha⟩⟩

end HomTarget

end HomCriteria

section SubgroupClassification

/-- Exhaustive 5-way membership case split for any subgroup `H ≤ G` with respect to generators
`σ, τ : G` (`⟨σ, τ⟩`, `⟨τ⟩`, `⟨σ⟩`, `⟨σ * τ⟩`, `⟨1⟩`). -/
lemma subgroup_klein_classify {G : Type*} [Group G] (σ τ : G) (H : Subgroup G) :
    (σ ∈ H ∧ τ ∈ H) ∨ (σ ∉ H ∧ τ ∈ H) ∨ (σ ∈ H ∧ τ ∉ H) ∨
      (σ ∉ H ∧ τ ∉ H ∧ σ * τ ∈ H) ∨ (σ ∉ H ∧ τ ∉ H ∧ σ * τ ∉ H) := by
  by_cases h1 : σ ∈ H <;> by_cases h2 : τ ∈ H <;> by_cases h3 : σ * τ ∈ H <;> tauto

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {x g : G} (hx : x * x = 1) :
    g ∈ Subgroup.zpowers x ↔ g = 1 ∨ g = x := by
  constructor
  · rintro ⟨n, rfl⟩; change x ^ n = 1 ∨ x ^ n = x
    induction n using Int.induction_on with
    | zero => exact Or.inl (zpow_zero x)
    | succ i ih => rw [zpow_add, zpow_one]; rcases ih with h | h <;> simp [h, hx]
    | pred i ih =>
      rw [zpow_sub, zpow_one, inv_eq_of_mul_eq_one_left hx]; rcases ih with h | h <;> simp [h, hx]
  · rintro (rfl | hg); exacts [Subgroup.one_mem _, hg ▸ Subgroup.mem_zpowers x]

private lemma not_mem_zpowers_of_ne {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (h1 : y ≠ 1)
    (hy : y ≠ x) : y ∉ Subgroup.zpowers x := fun hs ↦ by
  rcases (mem_zpowers_iff_of_sq_eq_one hx).mp hs with h | h <;> [exact h1 h; exact hy h]

section SubgroupsExplicit

variable {G : Type*} [Group G] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

private lemma subgroup_eq_zpowers_of_mem {H : Subgroup G} {x : G} (hx : x ∈ H)
    (hmem : ∀ g ∈ H, g = 1 ∨ g = x) : H = Subgroup.zpowers x := by
  ext g; rw [mem_zpowers_iff_of_sq_eq_one (klein_sq x)]
  exact ⟨hmem g, by rintro (rfl | rfl); exacts [H.one_mem, hx]⟩
include hσ hτ hστ
lemma subgroup_eq_top_of_mem {H : Subgroup G} (h1 : σ ∈ H) (h2 : τ ∈ H) : H = ⊤ := by
  rw [eq_top_iff]; intro g _; rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
  exacts [H.one_mem, h1, h2, H.mul_mem h1 h2]
lemma subgroup_eq_zpowers_tau_of_mem {H : Subgroup G} (h1 : σ ∉ H) (h2 : τ ∈ H) :
    H = Subgroup.zpowers τ := subgroup_eq_zpowers_of_mem h2 fun g hg ↦ by
  rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, absurd hg h1, Or.inr rfl,
    absurd (by simpa [mul_assoc, klein_sq] using H.mul_mem hg h2) h1]
lemma subgroup_eq_zpowers_sigma_of_mem {H : Subgroup G} (h1 : σ ∈ H) (h2 : τ ∉ H) :
    H = Subgroup.zpowers σ := subgroup_eq_zpowers_of_mem h1 fun g hg ↦ by
  rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl, absurd hg h2,
    absurd (by simpa [klein_mul_comm σ τ, mul_assoc, klein_sq] using H.mul_mem hg h1) h2]
lemma subgroup_eq_zpowers_mul_of_mem {H : Subgroup G} (h1 : σ ∉ H) (h2 : τ ∉ H)
    (h3 : σ * τ ∈ H) : H = Subgroup.zpowers (σ * τ) := subgroup_eq_zpowers_of_mem h3 fun g hg ↦ by
  rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
  exacts [Or.inl rfl, absurd hg h1, absurd hg h2, Or.inr rfl]
lemma subgroup_eq_bot_of_not_mem {H : Subgroup G} (h1 : σ ∉ H) (h2 : τ ∉ H)
    (h3 : σ * τ ∉ H) : H = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
  exacts [rfl, absurd hg h1, absurd hg h2, absurd hg h3]

end SubgroupsExplicit

section CosetIdentifications

variable (k G : Type*) [Field k] [Group G]

/-- Canonical `k`-basis element `x` in the permutation module `k[X]`. -/
noncomputable def cosetGen {X : Type*} [MulAction G X] (x : X) :
    (Representation.ofMulAction k G X).asModule :=
  (Representation.ofMulAction k G X).asModuleEquiv.symm (MonoidAlgebra.single x (1 : k))
/-- Canonical `k`-basis of `(Representation.ofMulAction k G X).asModule` indexed by `X`. -/
noncomputable def ofMulActionBasis (X : Type*) [MulAction G X] :
    Module.Basis X k (Representation.ofMulAction k G X).asModule := Finsupp.basisSingleOne.map
  ((Representation.ofMulAction k G X).asModuleEquiv.trans (MonoidAlgebra.coeffLinearEquiv k)).symm
lemma ofMulActionBasis_apply {X : Type*} [MulAction G X] (x : X) :
    ofMulActionBasis k G X x = cosetGen k G x := rfl
lemma cosetGen_single_smul {X : Type*} [MulAction G X] (g : G) (x : X) :
    MonoidAlgebra.single g (1 : k) • cosetGen k G x = cosetGen k G (g • x) := by
  apply (Representation.ofMulAction k G X).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
  dsimp only [cosetGen]
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Representation.ofMulAction_single]
lemma cosetGen_aGen_smul {X : Type*} [MulAction G X] (σ : G) (x : X) :
    aGen k σ • cosetGen k G x = cosetGen k G (σ • x) + cosetGen k G x := by
  rw [aGen_def, add_smul, one_smul, cosetGen_single_smul]
lemma cosetGen_bGen_smul {X : Type*} [MulAction G X] (τ : G) (x : X) :
    bGen k τ • cosetGen k G x = cosetGen k G (τ • x) + cosetGen k G x := by
  rw [bGen_def, add_smul, one_smul, cosetGen_single_smul]
lemma ofMulAction_kg_ext {X : Type*} [MulAction G X]
    {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    {f g : (Representation.ofMulAction k G X).asModule →ₗ[k[G]] M}
    (h : ∀ x : X, f (cosetGen k G x) = g (cosetGen k G x)) : f = g := by
  have hres : f.restrictScalars k = g.restrictScalars k :=
    (ofMulActionBasis k G X).ext fun x ↦ by simpa [ofMulActionBasis_apply] using h x
  ext1 m; exact LinearMap.congr_fun hres m

/-- Lift an equivariant map `X → M` to a `k[G]`-linear map out of `k[X]`. -/
noncomputable def ofMulActionLift [CharP k 2] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1)
    (hστ : σ ≠ τ) {X : Type*} [MulAction G X] {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] (φ : X → M)
    (hφa : ∀ x : X, φ (σ • x) + φ x = aGen k σ • φ x)
    (hφb : ∀ x : X, φ (τ • x) + φ x = bGen k τ • φ x) :
    (Representation.ofMulAction k G X).asModule →ₗ[k[G]] M :=
  let B := ofMulActionBasis k G X
  let fk : (Representation.ofMulAction k G X).asModule →ₗ[k] M := B.constr k φ
  have hf : ∀ y : X, fk (cosetGen k G y) = φ y := fun y ↦ by
    dsimp only [fk]; rw [← ofMulActionBasis_apply k G y, Module.Basis.constr_basis]
  have haEq : fk ∘ₗ aActionMap k σ _ = aActionMap k σ M ∘ₗ fk :=
    B.ext fun x ↦ by simp [B, ofMulActionBasis_apply, cosetGen_aGen_smul, hf, hφa]
  have hbEq : fk ∘ₗ bActionMap k τ _ = bActionMap k τ M ∘ₗ fk :=
    B.ext fun x ↦ by simp [B, ofMulActionBasis_apply, cosetGen_bGen_smul, hf, hφb]
  linearMapKG_of_aGen_bGen k hσ hτ hστ fk
    (fun m ↦ LinearMap.congr_fun haEq m) (fun m ↦ LinearMap.congr_fun hbEq m)
lemma ofMulActionLift_cosetGen [CharP k 2] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1)
    (hστ : σ ≠ τ) {X : Type*} [MulAction G X] {M : Type*} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] (φ : X → M)
    (hφa : ∀ x : X, φ (σ • x) + φ x = aGen k σ • φ x)
    (hφb : ∀ x : X, φ (τ • x) + φ x = bGen k τ • φ x) (x : X) :
    ofMulActionLift k G hσ hτ hστ φ hφa hφb (cosetGen k G x) = φ x := by
  change ((ofMulActionBasis k G X).constr k φ) (cosetGen k G x) = φ x
  rw [← ofMulActionBasis_apply k G x, Module.Basis.constr_basis]

variable {G}
lemma quotient_smul_eq_of_mem {H : Subgroup G} {g : G} (hg : ∀ x : G, x⁻¹ * g * x ∈ H)
    (q : G ⧸ H) : g • q = q := by
  induction q using QuotientGroup.induction_on with | _ x =>
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
  simpa [mul_assoc] using H.inv_mem (hg x)

variable [CharP k 2] [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

omit [IsKleinFour G] in
lemma twoCoset_swap_cond {X M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [DecidableEq X] [MulAction G X] {q₀ q₁ : X} (hne : q₁ ≠ q₀) (hq : ∀ q : X, q = q₀ ∨ q = q₁)
    {g : G} (hg0 : g • q₀ = q₁) (hg1 : g • q₁ = q₀) {r : k[G]} {u v : M}
    (hru : r • u = v) (hrv : r • v = 0) (q : X) :
    (if g • q = q₀ then u else u + v) + (if q = q₀ then u else u + v) =
      r • (if q = q₀ then u else u + v) := by
  rcases hq q with rfl | rfl
  · simp only [hg0, hne, ite_true, ite_false, hru]
    rw [add_assoc, add_comm v u, ← add_assoc, charTwo_add_self_smul k, zero_add]
  · simp only [hg1, hne, ite_true, ite_false, smul_add, hru, hrv, add_zero]
    rw [← add_assoc, charTwo_add_self_smul k, zero_add]

omit [IsKleinFour G] in
lemma twoCoset_fix_cond {X M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [DecidableEq X] [MulAction G X] {q₀ : X} {g : G} (hg : ∀ q : X, g • q = q)
    {r : k[G]} {u v : M} (hru : r • u = 0) (hrv : r • v = 0) (q : X) :
    (if g • q = q₀ then u else u + v) + (if q = q₀ then u else u + v) =
      r • (if q = q₀ then u else u + v) := by
  rw [hg, charTwo_add_self_smul k]; split_ifs <;> simp [smul_add, hru, hrv]

lemma twoCoset_quotient_spec {H : Subgroup G} {g₁ : G} (hg₁ : g₁ ∉ H)
    (hcases : ∀ g : G, g ∈ H ∨ g * g₁ ∈ H) :
    let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let q₁ : G ⧸ H := (g₁ : G)
    q₁ ≠ q₀ ∧ (∀ q : G ⧸ H, q = q₀ ∨ q = q₁) ∧ g₁ • q₀ = q₁ ∧ g₁ • q₁ = q₀ := by
  refine ⟨fun h ↦ hg₁ (by simpa [QuotientGroup.eq, IsKleinFour.inv_eq_self] using h),
    fun q ↦ ?_, by rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one],
    by rw [MulAction.Quotient.smul_mk, smul_eq_mul, klein_sq]⟩
  induction q using QuotientGroup.induction_on with | _ g =>
  rcases hcases g with h | h
  · exact Or.inl (by rw [QuotientGroup.eq]; simpa using H.inv_mem h)
  · exact Or.inr (by rw [QuotientGroup.eq, IsKleinFour.inv_eq_self]; exact h)

/-- Equivalence between a two-coset module `k[G / H]` and a 2-dimensional `k[G]`-module `M`. -/
noncomputable def twoCosetPermEquiv {H : Subgroup G} {M : Type*} [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [DecidableEq (G ⧸ H)]
    (q₁ : G ⧸ H) (hne : q₁ ≠ ((1 : G) : G ⧸ H))
    (hq_cases : ∀ q : G ⧸ H, q = ((1 : G) : G ⧸ H) ∨ q = q₁) (u v : M)
    (hφa : ∀ q : G ⧸ H, (if σ • q = ((1 : G) : G ⧸ H) then u else u + v) +
        (if q = ((1 : G) : G ⧸ H) then u else u + v) =
      aGen k σ • (if q = ((1 : G) : G ⧸ H) then u else u + v))
    (hφb : ∀ q : G ⧸ H, (if τ • q = ((1 : G) : G ⧸ H) then u else u + v) +
        (if q = ((1 : G) : G ⧸ H) then u else u + v) =
      bGen k τ • (if q = ((1 : G) : G ⧸ H) then u else u + v))
    (bwd : M →ₗ[k[G]] (Representation.ofMulAction k G (G ⧸ H)).asModule)
    (hbwd_u : bwd u = cosetGen k G ((1 : G) : G ⧸ H)) (hbwd_uv : bwd (u + v) = cosetGen k G q₁)
    (hext : ∀ f g : M →ₗ[k[G]] M, f u = g u → f = g) :
    (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]] M :=
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let φ : (G ⧸ H) → M := fun q ↦ if q = q₀ then u else u + v
  let fwd := ofMulActionLift k G hσ hτ hστ φ hφa hφb
  have hfwd : ∀ q, fwd (cosetGen k G q) = φ q := ofMulActionLift_cosetGen k G hσ hτ hστ φ hφa hφb
  { toFun := fwd, invFun := bwd
    left_inv := fun m ↦ LinearMap.congr_fun (ofMulAction_kg_ext k G (f := bwd.comp fwd)
      (g := LinearMap.id) fun q ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, hfwd]
        rcases hq_cases q with rfl | rfl
        · simpa only [φ, q₀, ite_true] using hbwd_u
        · simpa only [φ, q₀, hne, ite_false] using hbwd_uv) m
    right_inv := fun x ↦ LinearMap.congr_fun (hext (fwd.comp bwd) LinearMap.id (by
      rw [LinearMap.comp_apply, LinearMap.id_apply, hbwd_u, hfwd]; simp [φ, q₀])) x
    map_add' := fwd.map_add, map_smul' := fwd.map_smul }

/-- Coset permutation module identification for `H = ⟨σ, τ⟩`: `k[G / H] ≃ₗ[k[G]] k`
(Theorem 2.10 `thm:dim0`). -/
noncomputable def quotientOfMemBothEquiv (H : Subgroup G) (h1 : σ ∈ H) (h2 : τ ∈ H) :
    (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]] TrivialMod k G :=
  have htop : H = ⊤ := subgroup_eq_top_of_mem hσ hτ hστ h1 h2
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H)
  have hq : ∀ q : G ⧸ H, q = q₀ := fun q ↦ by
    induction q using QuotientGroup.induction_on with | _ g => rw [QuotientGroup.eq]; simp [htop]
  let fwd := ofMulActionLift k G hσ hτ hστ (fun _ ↦ (trivialModEquiv k G).symm 1)
    (fun _ ↦ by rw [charTwo_add_self_smul k, trivialMod_aGen_smul])
    (fun _ ↦ by rw [charTwo_add_self_smul k, trivialMod_bGen_smul])
  have ha0 : aGen k σ • cosetGen k G q₀ = 0 := by
    rw [cosetGen_aGen_smul, quotient_smul_eq_of_mem (fun _ ↦ by simp [htop]),
      charTwo_add_self_smul k]
  have hb0 : bGen k τ • cosetGen k G q₀ = 0 := by
    rw [cosetGen_bGen_smul, quotient_smul_eq_of_mem (fun _ ↦ by simp [htop]),
      charTwo_add_self_smul k]
  let bwd := homFromTrivial k hσ hτ hστ (cosetGen k G q₀) ha0 hb0
  have hfwd : ∀ q, fwd (cosetGen k G q) = (trivialModEquiv k G).symm 1 :=
    ofMulActionLift_cosetGen _ _ _ _ _ _ _ _
  have hbwd : bwd ((trivialModEquiv k G).symm 1) = cosetGen k G q₀ :=
    homFromTrivial_apply_gen k hσ hτ hστ _ ha0 hb0
  { toFun := fwd, invFun := bwd
    left_inv := fun m ↦ LinearMap.congr_fun (ofMulAction_kg_ext k G (f := bwd.comp fwd)
      (g := LinearMap.id) fun q ↦ by
        rw [LinearMap.comp_apply, LinearMap.id_apply, hq q, hfwd, hbwd]) m
    right_inv := fun x ↦ LinearMap.congr_fun (homFromTrivial_ext k (φ := fwd.comp bwd)
      (ψ := LinearMap.id) (by rw [LinearMap.comp_apply, LinearMap.id_apply, hbwd, hfwd])) x
    map_add' := fwd.map_add, map_smul' := fwd.map_smul }

/-- Coset permutation module identification for `H = ⟨τ⟩`: `k[G / H] ≃ₗ[k[G]] E_t`
(Theorem 2.10 `thm:dim0`, sending `e⟨τ⟩ ↦ w` and `(σ + e)⟨τ⟩ ↦ x`). -/
noncomputable def quotientOfNotMemSigmaMemTauEquiv (H : Subgroup G) (h1 : σ ∉ H) (h2 : τ ∈ H) :
    (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]]
      EMod k hσ hτ hστ Polynomial.X := by
  classical
  obtain ⟨hne, hq_cases, hσ0, hσ1⟩ := twoCoset_quotient_spec h1 fun g ↦ by
    rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
    exacts [Or.inl H.one_mem, Or.inr (by simp [klein_sq]), Or.inl h2,
      Or.inr (by simpa [klein_mul_comm σ τ, mul_assoc, klein_sq] using h2)]
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let qσ : G ⧸ H := (σ : G)
  have hτf : ∀ q : G ⧸ H, τ • q = q := quotient_smul_eq_of_mem fun x ↦ by
    rw [klein_mul_comm x⁻¹ τ, mul_assoc, inv_mul_cancel, mul_one]; exact h2
  have hb0 : bGen k τ • cosetGen k G q₀ = 0 := by
    rw [cosetGen_bGen_smul, hτf, charTwo_add_self_smul k]
  refine twoCosetPermEquiv k hσ hτ hστ qσ hne hq_cases (ePolyU k hσ hτ hστ ⟨0, by simp⟩)
    (ePolyV k hσ hτ hστ ⟨0, by simp⟩) (twoCoset_swap_cond k hne hq_cases hσ0 hσ1
      (ePolyMod_aGen_u k hσ hτ hστ _) (ePolyMod_aGen_v k hσ hτ hστ _))
    (twoCoset_fix_cond k hτf (eMod_X_bGen_u k hσ hτ hστ) (ePolyMod_bGen_v k hσ hτ hστ _))
    (homFromEt k hσ hτ hστ (cosetGen k G q₀) hb0) (homFromEt_apply_u k hσ hτ hστ _ hb0)
    (by rw [map_add, homFromEt_apply_u, homFromEt_apply_v, cosetGen_aGen_smul, hσ0,
      add_comm (cosetGen k G qσ), ← add_assoc, charTwo_add_self_smul k, zero_add])
    (fun _ _ h ↦ homFromEt_ext k hσ hτ hστ h)

/-- Coset permutation module identification for `H = ⟨σ⟩`: `k[G / H] ≃ₗ[k[G]] E_∞`
(Theorem 2.10 `thm:dim0`, sending `e⟨σ⟩ ↦ w` and `(τ + e)⟨σ⟩ ↦ y`). -/
noncomputable def quotientOfMemSigmaNotMemTauEquiv (H : Subgroup G) (h1 : σ ∈ H) (h2 : τ ∉ H) :
    (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]] EInfMod k hσ hτ hστ 1 := by
  classical
  obtain ⟨hne, hq_cases, hτ0, hτ1⟩ := twoCoset_quotient_spec h2 fun g ↦ by
    rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
    exacts [Or.inl H.one_mem, Or.inl h1, Or.inr (by simp [klein_sq]),
      Or.inr (by simpa [mul_assoc, klein_sq] using h1)]
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let qτ : G ⧸ H := (τ : G)
  have hσf : ∀ q : G ⧸ H, σ • q = q := quotient_smul_eq_of_mem fun x ↦ by
    rw [klein_mul_comm x⁻¹ σ, mul_assoc, inv_mul_cancel, mul_one]; exact h1
  have ha0 : aGen k σ • cosetGen k G q₀ = 0 := by
    rw [cosetGen_aGen_smul, hσf, charTwo_add_self_smul k]
  refine twoCosetPermEquiv k hσ hτ hστ qτ hne hq_cases (eInfU k hσ hτ hστ 0) (eInfV k hσ hτ hστ 0)
    (twoCoset_fix_cond k hσf (by simpa using eInfMod_aGen_u_zero k hσ hτ hστ zero_lt_one)
      (eInfMod_aGen_v k hσ hτ hστ 0)) (twoCoset_swap_cond k hne hq_cases hτ0 hτ1
      (eInfMod_bGen_u k hσ hτ hστ 0) (eInfMod_bGen_v k hσ hτ hστ 0))
    (homFromEInf k hσ hτ hστ (cosetGen k G q₀) ha0) (homFromEInf_apply_u k hσ hτ hστ _ ha0)
    (by rw [map_add, homFromEInf_apply_u, homFromEInf_apply_v, cosetGen_bGen_smul, hτ0,
      add_comm (cosetGen k G qτ), ← add_assoc, charTwo_add_self_smul k, zero_add])
    (fun _ _ h ↦ homFromEInf_ext k hσ hτ hστ h)

/-- Coset permutation module identification for `H = ⟨στ⟩`: `k[G / H] ≃ₗ[k[G]] E_{t+1}`
(Theorem 2.10 `thm:dim0`, sending `e⟨στ⟩ ↦ w` and `(σ + e)⟨στ⟩ ↦ x`). -/
noncomputable def quotientOfMemMulEquiv (H : Subgroup G) (h1 : σ ∉ H) (h3 : σ * τ ∈ H) :
    (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]]
      EMod k hσ hτ hστ (Polynomial.X + 1) := by
  classical
  obtain ⟨hne, hq_cases, hσ0, hσ1⟩ := twoCoset_quotient_spec h1 fun g ↦ by
    rcases klein_elems σ τ hσ hτ hστ g with rfl | rfl | rfl | rfl
    exacts [Or.inl H.one_mem, Or.inr (by simp [klein_sq]),
      Or.inr (by rw [klein_mul_comm]; exact h3), Or.inl h3]
  let q₀ : G ⧸ H := ((1 : G) : G ⧸ H); let qσ : G ⧸ H := (σ : G)
  have hτ0 : τ • q₀ = qσ := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq,
      IsKleinFour.inv_eq_self, klein_mul_comm]; exact h3
  have hτ1 : τ • qσ = q₀ := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, klein_mul_comm, QuotientGroup.eq]
    simpa using H.inv_mem h3
  have hab0 : (aGen k σ + bGen k τ) • cosetGen k G q₀ = 0 := by
    rw [add_smul, cosetGen_aGen_smul, cosetGen_bGen_smul, hσ0, hτ0, charTwo_add_self_smul k]
  refine twoCosetPermEquiv k hσ hτ hστ qσ hne hq_cases (ePolyU k hσ hτ hστ ⟨0, by simp⟩)
    (ePolyV k hσ hτ hστ ⟨0, by simp⟩) (twoCoset_swap_cond k hne hq_cases hσ0 hσ1
      (ePolyMod_aGen_u k hσ hτ hστ _) (ePolyMod_aGen_v k hσ hτ hστ _))
    (twoCoset_swap_cond k hne hq_cases hτ0 hτ1 (eMod_X_add_one_bGen_u k hσ hτ hστ)
      (ePolyMod_bGen_v k hσ hτ hστ _))
    (homFromEt1 k hσ hτ hστ (cosetGen k G q₀) hab0) (homFromEt1_apply_u k hσ hτ hστ _ hab0)
    (by rw [map_add, homFromEt1_apply_u, homFromEt1_apply_v, cosetGen_aGen_smul, hσ0,
      add_comm (cosetGen k G qσ), ← add_assoc, charTwo_add_self_smul k, zero_add])
    (fun _ _ h ↦ homFromEt1_ext k hσ hτ hστ h)

/-- Coset permutation module identification for `H = ⟨1⟩`: `k[G / H] ≃ₗ[k[G]] k[G]`
(Theorem 2.10 `thm:dim0`). -/
noncomputable def quotientOfNotMemAllEquiv (H : Subgroup G) (h1 : σ ∉ H) (h2 : τ ∉ H)
    (h3 : σ * τ ∉ H) : (Representation.ofMulAction k G (G ⧸ H)).asModule ≃ₗ[k[G]] RegMod k G := by
  have hbot : H = ⊥ := subgroup_eq_bot_of_not_mem hσ hτ hστ h1 h2 h3
  let eQ : (G ⧸ H) ≃ G := (Subgroup.quotientEquivOfEq hbot).trans QuotientGroup.quotientBot.toEquiv
  have heQ_mk : ∀ g : G, eQ (g : G ⧸ H) = g := fun _ ↦ rfl
  have heQ_smul : ∀ (g : G) (q : G ⧸ H), eQ (g • q) = g * eQ q := fun g q ↦ by
    induction q using QuotientGroup.induction_on with | _ x =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, heQ_mk, heQ_mk]
  let fwd := ofMulActionLift k G hσ hτ hστ (fun q : G ⧸ H ↦ MonoidAlgebra.single (eQ q) (1 : k))
    (fun q ↦ by rw [heQ_smul, aGen_def, add_smul, one_smul, smul_eq_mul,
      MonoidAlgebra.single_mul_single, mul_one])
    (fun q ↦ by rw [heQ_smul, bGen_def, add_smul, one_smul, smul_eq_mul,
      MonoidAlgebra.single_mul_single, mul_one])
  let bwd : RegMod k G →ₗ[k[G]] (Representation.ofMulAction k G (G ⧸ H)).asModule :=
    homFromReg k (cosetGen k G ((1 : G) : G ⧸ H))
  have hfwd : ∀ q, fwd (cosetGen k G q) = MonoidAlgebra.single (eQ q) (1 : k) :=
    ofMulActionLift_cosetGen k G hσ hτ hστ _ _ _
  have hbwd : bwd (1 : RegMod k G) = cosetGen k G ((1 : G) : G ⧸ H) := homFromReg_apply_one k _
  exact
    { toFun := fwd, invFun := bwd, map_add' := fwd.map_add, map_smul' := fwd.map_smul
      left_inv := fun m ↦ LinearMap.congr_fun (ofMulAction_kg_ext k G (f := bwd.comp fwd)
        (g := LinearMap.id) fun q ↦ by
          rw [LinearMap.comp_apply, LinearMap.id_apply, hfwd]
          induction q using QuotientGroup.induction_on with | _ g =>
          rw [homFromReg_apply, heQ_mk, cosetGen_single_smul, MulAction.Quotient.smul_mk,
            smul_eq_mul, mul_one]) m
      right_inv := fun x ↦ LinearMap.congr_fun (homFromReg_ext k (φ := fwd.comp bwd)
        (ψ := LinearMap.id) (by rw [LinearMap.comp_apply, LinearMap.id_apply, hbwd, hfwd, heQ_mk,
          ← MonoidAlgebra.one_def])) x }

theorem isPermModule_eMod_X : IsPermModule k G (EMod k hσ hτ hστ Polynomial.X) :=
  let _ : Finite G := IsKleinFour.instFinite
  (isPermModule_ofMulAction_of_finite (k := k) (G := G) (G ⧸ Subgroup.zpowers τ)).of_linearEquiv
    (quotientOfNotMemSigmaMemTauEquiv k hσ hτ hστ _
      (not_mem_zpowers_of_ne (klein_sq τ) hσ hστ) (Subgroup.mem_zpowers τ))
theorem isPermModule_eInfMod_one : IsPermModule k G (EInfMod k hσ hτ hστ 1) :=
  let _ : Finite G := IsKleinFour.instFinite
  (isPermModule_ofMulAction_of_finite (k := k) (G := G) (G ⧸ Subgroup.zpowers σ)).of_linearEquiv
    (quotientOfMemSigmaNotMemTauEquiv k hσ hτ hστ _ (Subgroup.mem_zpowers σ)
      (not_mem_zpowers_of_ne (klein_sq σ) hτ hστ.symm))
theorem isPermModule_eMod_X_add_one : IsPermModule k G (EMod k hσ hτ hστ (Polynomial.X + 1)) :=
  let _ : Finite G := IsKleinFour.instFinite; let hne := klein_mul_ne_one hσ hτ hστ
  (isPermModule_ofMulAction_of_finite (k := k) (G := G)
    (G ⧸ Subgroup.zpowers (σ * τ))).of_linearEquiv (quotientOfMemMulEquiv k hσ hτ hστ _
      (not_mem_zpowers_of_ne (klein_sq (σ * τ)) hσ hne.2.1.symm) (Subgroup.mem_zpowers (σ * τ)))

omit [CharP k 2] [IsKleinFour G] in
theorem ppdim_trivial_eq_zero : ppdim k G (TrivialMod k G) = 0 :=
  ppdim_eq_zero_iff.mpr isPermModule_trivial
theorem ppdim_eMod_X_eq_zero : ppdim k G (EMod k hσ hτ hστ Polynomial.X) = 0 :=
  ppdim_eq_zero_iff.mpr (isPermModule_eMod_X k hσ hτ hστ)
theorem ppdim_eMod_X_add_one_eq_zero : ppdim k G (EMod k hσ hτ hστ (Polynomial.X + 1)) = 0 :=
  ppdim_eq_zero_iff.mpr (isPermModule_eMod_X_add_one k hσ hτ hστ)
theorem ppdim_eInfMod_one_eq_zero : ppdim k G (EInfMod k hσ hτ hστ 1) = 0 :=
  ppdim_eq_zero_iff.mpr (isPermModule_eInfMod_one k hσ hτ hστ)
omit [CharP k 2] in
theorem ppdim_regular_eq_zero : ppdim k G (RegMod k G) = 0 :=
  let _ : Finite G := IsKleinFour.instFinite; ppdim_eq_zero_iff.mpr isPermModule_regular

end CosetIdentifications

end SubgroupClassification

section OrbitDecompositionAndDimZero

/-- Orbit decomposition of any permutation module `(Representation.ofMulAction k G X).asModule`
into an external direct sum of coset modules `k[G / Stab(ω.out)]`. -/
noncomputable def ofMulActionOrbitEquiv (k : Type*) {G : Type*} [Field k] [Group G] (X : Type*)
    [MulAction G X] : (Representation.ofMulAction k G X).asModule ≃ₗ[k[G]]
      ⨁ ω : Quotient (MulAction.orbitRel G X),
        (Representation.ofMulAction k G (G ⧸ MulAction.stabilizer G ω.out)).asModule := by
  classical
  let Ω := Quotient (MulAction.orbitRel G X)
  let H : Ω → Subgroup G := fun ω ↦ MulAction.stabilizer G ω.out
  let OrbitMod : Ω → Type _ := fun ω ↦ (Representation.ofMulAction k G (G ⧸ H ω)).asModule
  let eOrb := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X
  let e2 : (X →₀ k) ≃ₗ[k] ((Σ ω : Ω, G ⧸ H ω) →₀ k) := Finsupp.domLCongr eOrb
  let eComp : ∀ ω : Ω, ((G ⧸ H ω) →₀ k) ≃ₗ[k] OrbitMod ω := fun ω ↦
    (MonoidAlgebra.coeffLinearEquiv k).symm.trans
      (Representation.ofMulAction k G (G ⧸ H ω)).asModuleEquiv.symm
  let lin : (Representation.ofMulAction k G X).asModule ≃ₗ[k] ⨁ ω : Ω, OrbitMod ω :=
    ((Representation.ofMulAction k G X).asModuleEquiv.trans
      (MonoidAlgebra.coeffLinearEquiv k)).trans
      (e2.trans ((sigmaFinsuppLequivDFinsupp k).trans (DFinsupp.mapRange.linearEquiv eComp)))
  have heOrb_symm_smul : ∀ (g : G) (ω : Ω) (q : G ⧸ H ω),
      eOrb.symm ⟨ω, g • q⟩ = g • eOrb.symm ⟨ω, q⟩ := fun g ω q ↦ by
    induction q using QuotientGroup.induction_on with | _ h =>
    change ((MulAction.orbitEquivQuotientStabilizer G ω.out).symm (g • (h : G ⧸ H ω)) : X) =
      g • ((MulAction.orbitEquivQuotientStabilizer G ω.out).symm (h : G ⧸ H ω) : X)
    rw [MulAction.Quotient.smul_coe, MulAction.orbitEquivQuotientStabilizer_symm_apply,
      MulAction.orbitEquivQuotientStabilizer_symm_apply, smul_eq_mul, mul_smul]
  have heOrb_smul : ∀ (g : G) (x : X), eOrb (g • x) = ⟨(eOrb x).1, g • (eOrb x).2⟩ :=
    fun g x ↦ eOrb.symm.injective (by
      rw [eOrb.symm_apply_apply, heOrb_symm_smul]; congr 1; exact (eOrb.symm_apply_apply x).symm)
  have hlin_coset : ∀ x : X, lin (cosetGen k G x) =
      DirectSum.lof k[G] Ω OrbitMod (eOrb x).1 (cosetGen k G (eOrb x).2) := fun x ↦ by
    dsimp [lin, cosetGen]; rw [LinearEquiv.apply_symm_apply]
    change DFinsupp.mapRange (fun ω ↦ eComp ω) (fun ω ↦ map_zero _)
      (sigmaFinsuppEquivDFinsupp (e2 (Finsupp.single x (1 : k)))) = _
    rw [show e2 (Finsupp.single x (1 : k)) = Finsupp.single (eOrb x) (1 : k) from
      Finsupp.domLCongr_single eOrb x (1 : k), sigmaFinsuppEquivDFinsupp_single,
      DFinsupp.mapRange_single]; rfl
  have hgroup : ∀ (g : G) (v : (Representation.ofMulAction k G X).asModule),
      lin (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • lin v := by
    intro g v
    let actL : Module.End k (Representation.ofMulAction k G X).asModule :=
      ⟨⟨(MonoidAlgebra.single g (1 : k) • ·), smul_add _⟩, fun c _ ↦ smul_algebra_smul_comm c _ _⟩
    let actR : Module.End k (⨁ ω : Ω, OrbitMod ω) :=
      ⟨⟨(MonoidAlgebra.single g (1 : k) • ·), smul_add _⟩, fun c _ ↦ smul_algebra_smul_comm c _ _⟩
    have hact : lin.toLinearMap ∘ₗ actL = actR ∘ₗ lin.toLinearMap :=
      (ofMulActionBasis k G X).ext fun x ↦ by
        simp only [ofMulActionBasis_apply]
        change lin (MonoidAlgebra.single g (1 : k) • cosetGen k G x) =
          MonoidAlgebra.single g (1 : k) • lin (cosetGen k G x)
        rw [cosetGen_single_smul, hlin_coset (g • x), hlin_coset x,
          ← LinearMap.map_smul (DirectSum.lof k[G] Ω OrbitMod (eOrb x).1), cosetGen_single_smul]
        exact congrArg (fun p : Σ ω : Ω, G ⧸ H ω ↦
          DirectSum.lof k[G] Ω OrbitMod p.1 (cosetGen k G p.2)) (heOrb_smul g x)
    exact LinearMap.congr_fun hact v
  let fwd := linearMapKG_of_groupEquiv lin.toLinearMap hgroup
  exact
    { toFun := fwd, invFun := lin.symm, left_inv := lin.left_inv, right_inv := lin.right_inv
      map_add' := fwd.map_add, map_smul' := fwd.map_smul }

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-- Predicate characterizing the five isomorphism classes `{k, E_t, E_{t+1}, E_∞, k[G]}` of
indecomposable permutation `k[V_4]`-modules (Theorem 2.10 `thm:dim0`). -/
def IsDimZeroIndec (M : Type*) [AddCommGroup M] [Module k[G] M] : Prop :=
  Nonempty (M ≃ₗ[k[G]] TrivialMod k G) ∨ Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ Polynomial.X) ∨
  Nonempty (M ≃ₗ[k[G]] EMod k hσ hτ hστ (Polynomial.X + 1)) ∨
  Nonempty (M ≃ₗ[k[G]] EInfMod k hσ hτ hστ 1) ∨ Nonempty (M ≃ₗ[k[G]] RegMod k G)

lemma IsDimZeroIndec.of_linearEquiv {M N : Type*} [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N] (hM : IsDimZeroIndec k hσ hτ hστ M) (e : M ≃ₗ[k[G]] N) :
    IsDimZeroIndec k hσ hτ hστ N := by
  rcases hM with h | h | h | h | h <;> obtain ⟨h'⟩ := h
  exacts [Or.inl ⟨e.symm.trans h'⟩, Or.inr (Or.inl ⟨e.symm.trans h'⟩),
    Or.inr (Or.inr (Or.inl ⟨e.symm.trans h'⟩)),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨e.symm.trans h'⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨e.symm.trans h'⟩)))]

theorem IsDimZeroIndec.isPermModule {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hM : IsDimZeroIndec k hσ hτ hστ M) : IsPermModule k G M := by
  let _ : Finite G := IsKleinFour.instFinite
  rcases hM with h | h | h | h | h <;> obtain ⟨e⟩ := h
  exacts [isPermModule_trivial.of_linearEquiv e.symm,
    (isPermModule_eMod_X k hσ hτ hστ).of_linearEquiv e.symm,
    (isPermModule_eMod_X_add_one k hσ hτ hστ).of_linearEquiv e.symm,
    (isPermModule_eInfMod_one k hσ hτ hστ).of_linearEquiv e.symm,
    isPermModule_regular.of_linearEquiv e.symm]

theorem IsDimZeroIndec.isIndecomposableModule {M : Type*} [AddCommGroup M] [Module k[G] M]
    (hM : IsDimZeroIndec k hσ hτ hστ M) : TauCeti.IsIndecomposableModule k[G] M := by
  rcases hM with h | h | h | h | h <;> obtain ⟨e⟩ := h
  exacts [(trivialMod_indecomposable k G).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ Polynomial.irreducible_X le_rfl).of_linearEquiv e.symm,
    (ePolyMod_indecomposable k hσ hτ hστ
      (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1))
      le_rfl).of_linearEquiv e.symm,
    (eInfMod_indecomposable k hσ hτ hστ le_rfl).of_linearEquiv e.symm,
    (regMod_indecomposable k G).of_linearEquiv e.symm]

theorem IsDimZeroIndec.ppdim_eq_zero {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (hM : IsDimZeroIndec k hσ hτ hστ M) : ppdim k G M = 0 :=
  ppdim_eq_zero_iff.mpr (hM.isPermModule k hσ hτ hστ)

theorem quotient_asModule_isDimZeroIndec (H : Subgroup G) :
    IsDimZeroIndec k hσ hτ hστ (Representation.ofMulAction k G (G ⧸ H)).asModule := by
  rcases subgroup_klein_classify σ τ H with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, h3⟩
  exacts [Or.inl ⟨quotientOfMemBothEquiv k hσ hτ hστ H h1 h2⟩,
    Or.inr (Or.inl ⟨quotientOfNotMemSigmaMemTauEquiv k hσ hτ hστ H h1 h2⟩),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨quotientOfMemSigmaNotMemTauEquiv k hσ hτ hστ H h1 h2⟩))),
    Or.inr (Or.inr (Or.inl ⟨quotientOfMemMulEquiv k hσ hτ hστ H h1 h3⟩)),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨quotientOfNotMemAllEquiv k hσ hτ hστ H h1 h2 h3⟩)))]

/-- Any finite `G`-set permutation module `k[X]` splits as a direct sum of indecomposable modules
satisfying `IsDimZeroIndec` (Theorem 2.10 `thm:dim0`). -/
theorem ofMulAction_finite_decomp (X : Type*) [MulAction G X] [Finite X] :
    let Ω := Quotient (MulAction.orbitRel G X)
    let N : Ω → Type _ := fun ω ↦
      (Representation.ofMulAction k G (G ⧸ MulAction.stabilizer G ω.out)).asModule
    Finite Ω ∧ (∀ ω, IsDimZeroIndec k hσ hτ hστ (N ω)) ∧
      Nonempty ((Representation.ofMulAction k G X).asModule ≃ₗ[k[G]] ⨁ ω, N ω) :=
  ⟨Quotient.finite _, fun _ ↦ quotient_asModule_isDimZeroIndec k hσ hτ hστ _,
    ⟨ofMulActionOrbitEquiv k X⟩⟩

/-- **Theorem 2.10 (`thm:dim0`)**: A `k[V_4]`-module is an indecomposable permutation module if and
only if it is isomorphic to one of `k`, `E_t`, `E_{t+1}`, `E_∞`, or `k[V_4]`. -/
theorem dim0_classification {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] :
    (IsPermModule k G M ∧ TauCeti.IsIndecomposableModule k[G] M) ↔
      IsDimZeroIndec k hσ hτ hστ M := by
  refine ⟨fun ⟨hPerm, hIndec⟩ ↦ ?_, fun h ↦
    ⟨h.isPermModule k hσ hτ hστ, h.isIndecomposableModule k hσ hτ hστ⟩⟩
  obtain ⟨n, act, i, r, hcomp⟩ := klein_isPermModule_iff_retract.mp hPerm
  let _ : MulAction G (Fin n) := act; let P := (Representation.ofMulAction k G (Fin n)).asModule
  have hinj : Function.Injective i := fun x y hxy ↦ (LinearMap.congr_fun hcomp x).symm.trans
    ((congrArg r hxy).trans (LinearMap.congr_fun hcomp y))
  let M' := LinearMap.range i; let K' := LinearMap.ker r
  have heM : M ≃ₗ[k[G]] M' := LinearEquiv.ofInjective i hinj
  let eMK : P ≃ₗ[k[G]] M' × K' :=
    { toFun := fun p ↦ (⟨i (r p), r p, rfl⟩, ⟨p - i (r p), by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hcomp, LinearMap.id_apply,
          sub_self]⟩)
      invFun := fun pk ↦ pk.1.1 + pk.2.1, left_inv := fun _ ↦ add_sub_cancel _ _
      right_inv := fun ⟨⟨_, m, rfl⟩, ⟨y, hy⟩⟩ ↦ by
        have hrim : r (i m) = m := LinearMap.congr_fun hcomp m
        ext <;> simp [hrim, LinearMap.mem_ker.mp hy]
      map_add' := fun _ _ ↦ by ext <;> simp [map_add, sub_add_sub_comm]
      map_smul' := fun _ _ ↦ by ext <;> simp [map_smul, smul_sub] }
  let _ : FiniteDimensional k P :=
    (isPermModule_ofMulAction_of_finite (k := k) (G := G) (Fin n)).finiteDimensional
  let _ : FiniteDimensional k K' :=
    Module.Finite.of_injective (K'.subtype.restrictScalars k) Subtype.val_injective
  let _ : IsArtinian k[G] K' := isArtinian_of_tower k (inferInstance : IsArtinian k K')
  obtain ⟨s, hsIndec, ⟨eK⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := k[G]) (M := K')
  let Q : Option s → Type _ := fun | none => M' | some j => (j.1 : Submodule k[G] K')
  let _ : ∀ o, AddCommGroup (Q o) := fun | none => inferInstance | some _ => inferInstance
  let _ : ∀ o, Module k[G] (Q o) := fun | none => inferInstance | some _ => inferInstance
  let ePQ : P ≃ₗ[k[G]] ⨁ o, Q o := eMK.trans ((LinearEquiv.prodCongr (LinearEquiv.refl k[G] M')
    eK).trans (DirectSum.lequivProdDirectSum k[G] (α := Q)).symm)
  let _ : IsNoetherian k[G] P := isNoetherian_of_tower k (inferInstance : IsNoetherian k P)
  let _ : IsArtinian k[G] P := isArtinian_of_tower k (inferInstance : IsArtinian k P)
  obtain ⟨_, hMatch⟩ := TauCeti.exists_equiv_linearEquiv_of_directSum ePQ
    (ofMulActionOrbitEquiv k (Fin n))
    (fun o ↦ match o with | none => hIndec.of_linearEquiv heM | some j => hsIndec j.1 j.2)
    (fun _ ↦ (quotient_asModule_isDimZeroIndec k hσ hτ hστ _).isIndecomposableModule k hσ hτ hστ)
  obtain ⟨eMO⟩ := hMatch none
  exact (quotient_asModule_isDimZeroIndec k hσ hτ hστ _).of_linearEquiv k hσ hτ hστ
    (heM.trans eMO).symm

theorem isPermModule_of_directSum_dim0 {ι : Type*} [Finite ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)] [∀ i, Module k[G] (N i)]
    [∀ i, IsScalarTower k k[G] (N i)] (hN : ∀ i, IsDimZeroIndec k hσ hτ hστ (N i))
    {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (e : M ≃ₗ[k[G]] ⨁ i, N i) : IsPermModule k G M := by
  classical
  cases nonempty_fintype ι
  exact (IsPermModule.pi fun i ↦ (hN i).isPermModule k hσ hτ hστ).of_linearEquiv
    (e.trans (DirectSum.linearEquivFunOnFintype k[G] ι N)).symm

/-- A finite-dimensional `k[V_4]`-module `M` is a permutation module iff it is `k[G]`-linearly
equivalent to a finite direct sum of `{k, E_t, E_{t+1}, E_∞, k[V_4]}` (Theorem 2.10). -/
theorem isPermModule_iff_directSum_dim0 {M : Type w} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M] :
    IsPermModule k G M ↔
      ∃ (n : ℕ) (N : Fin n → Type w) (_ : ∀ i, AddCommGroup (N i))
        (_ : ∀ i, Module k (N i)) (_ : ∀ i, Module k[G] (N i))
        (_ : ∀ i, IsScalarTower k k[G] (N i)),
        (∀ i, IsDimZeroIndec k hσ hτ hστ (N i)) ∧ Nonempty (M ≃ₗ[k[G]] ⨁ i, N i) := by
  classical
  refine ⟨fun hPerm ↦ ?_, fun ⟨_, _, _, _, _, _, hN, ⟨e⟩⟩ ↦
    isPermModule_of_directSum_dim0 k hσ hτ hστ hN e⟩
  let _ : IsArtinian k[G] M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
  obtain ⟨s, hsIndec, ⟨eDS⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := k[G]) (M := M)
  let eFin : s ≃ Fin s.card := s.equivFin
  let N : Fin s.card → Type w := fun i ↦ ((eFin.symm i).1 : Submodule k[G] M)
  refine ⟨s.card, N, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun i ↦ (dim0_classification k hσ hτ hστ).mp ⟨hPerm.of_retract
      (eDS.symm.toLinearMap.comp (DirectSum.lof k[G] s (fun j ↦ (j.1 : Submodule k[G] M)) _))
      ((DirectSum.component k[G] s (fun j ↦ (j.1 : Submodule k[G] M)) _).comp eDS.toLinearMap)
      (by ext x; simp [DirectSum.component.lof_self]), hsIndec (eFin.symm i).1 (eFin.symm i).2⟩,
    ⟨eDS.trans (DirectSum.lequivCongrLeft k[G] eFin)⟩⟩

/-- A finite-dimensional `k[V_4]`-module `M` satisfies `ppdim M = 0` iff it decomposes as a finite
direct sum of `{k, E_t, E_{t+1}, E_∞, k[V_4]}`. -/
theorem ppdim_eq_zero_iff_directSum_dim0 {M : Type w} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [FiniteDimensional k M] :
    ppdim k G M = 0 ↔
      ∃ (n : ℕ) (N : Fin n → Type w) (_ : ∀ i, AddCommGroup (N i))
        (_ : ∀ i, Module k (N i)) (_ : ∀ i, Module k[G] (N i))
        (_ : ∀ i, IsScalarTower k k[G] (N i)),
        (∀ i, IsDimZeroIndec k hσ hτ hστ (N i)) ∧ Nonempty (M ≃ₗ[k[G]] ⨁ i, N i) :=
  ppdim_eq_zero_iff.trans (isPermModule_iff_directSum_dim0 k hσ hτ hστ)

end OrbitDecompositionAndDimZero

end Papers.arxiv_2507_11469
