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

public import Papers.arxiv_2507_11469.DimensionOneResolutions
public import Papers.arxiv_2507_11469.PencilsAndClassification
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Global Permutation Dimension Upper Bound (`ppdim_k(V₄) ≤ 2`)

This module formalizes Section 3.B of Henry Harman, *"The permutation
dimension of the Klein 4-group"* (`arXiv:2507.11469`). It extends the Remark 3.2 direct-sum bound
to `DirectSum` (`ppdim_directSum_le`), proves the Remark 3.3 kernel-splicing bound
(`ppdim_le_add_one_of_surjective_perm`, `ppdim_le_two_of_shortExact`), constructs explicit
length-`2` permutation resolutions for all remaining indecomposables (`M_{2n+1}`, `W_{2n+1}`,
`E_{f,n}`, and `E_{∞,n}` in Propositions 3.4–3.6), and deduces `globalPpdim k G ≤ 2` via the
Krull–Schmidt decomposition `klein_finiteDim_directSum_indec`. All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. Source
errata: None.

## Main declarations

- `Papers.arxiv_2507_11469.ppdim_directSum_le`,
  `Papers.arxiv_2507_11469.ppdim_pi_wMod_one_le`,
  `Papers.arxiv_2507_11469.ppdim_directSum_wMod_one_le`.
- `Papers.arxiv_2507_11469.ppdim_le_add_one_of_surjective_perm`,
  `Papers.arxiv_2507_11469.ppdim_le_two_of_surjective_perm`,
  `Papers.arxiv_2507_11469.ppdim_le_two_of_shortExact`.
- `Papers.arxiv_2507_11469.homFromWOne`, `Papers.arxiv_2507_11469.homFromPiWOne`,
  `Papers.arxiv_2507_11469.homFromPiTrivial`,
  `Papers.arxiv_2507_11469.injective_homFromPiWOne_of_reg`.
- `Papers.arxiv_2507_11469.mModGeneralIncl`, `Papers.arxiv_2507_11469.mModGeneralProj`,
  `Papers.arxiv_2507_11469.mModGeneral_shortExact`,
  `Papers.arxiv_2507_11469.ppdim_mMod_le_two_of_pos`,
  `Papers.arxiv_2507_11469.prop_ppdimM`.
- `Papers.arxiv_2507_11469.wModGeneralIncl`, `Papers.arxiv_2507_11469.wModGeneralProj`,
  `Papers.arxiv_2507_11469.wModGeneral_shortExact`,
  `Papers.arxiv_2507_11469.ppdim_wMod_le_two_of_pos`,
  `Papers.arxiv_2507_11469.prop_ppdimW`.
- `Papers.arxiv_2507_11469.ePolyGeneralIncl`, `Papers.arxiv_2507_11469.ePolyGeneralProj`,
  `Papers.arxiv_2507_11469.ePolyGeneral_shortExact`,
  `Papers.arxiv_2507_11469.ppdim_ePolyMod_le_two`,
  `Papers.arxiv_2507_11469.prop_ppdimE_poly`.
- `Papers.arxiv_2507_11469.eInfGeneralIncl`, `Papers.arxiv_2507_11469.eInfGeneralProj`,
  `Papers.arxiv_2507_11469.eInfGeneral_shortExact`,
  `Papers.arxiv_2507_11469.ppdim_eInfMod_le_two`.
- `Papers.arxiv_2507_11469.ppdim_indecIndex_le_two`,
  `Papers.arxiv_2507_11469.globalPpdim_le_two`.

## Source correspondence

- `Klein_ppdim.tex`, Section 3.B: Remark 3.2 (`rem:ppdimsum`), Remark 3.3
  (`rem:dim1ker`), Proposition 3.4 (`prop:ppdimM`), Proposition 3.5 (`prop:ppdimW`),
  Proposition 3.6 (`prop:ppdimE`), and global upper bound `ppdim_k(V₄) ≤ 2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra DirectSum

universe u v

section DirectSumAndKernelSplicing

/-- **Remark 3.2 (`rem:ppdimsum`)**: the `p`-permutation dimension of a finite direct sum of
`k[G]`-modules is at most the supremum of the `p`-permutation dimensions of its summands. -/
theorem ppdim_directSum_le {k : Type u} {G : Type v} [Field k] [Group G] {ι : Type*} [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module k[G] (M i)]
    [∀ i, IsScalarTower k k[G] (M i)] :
    ppdim k G (⨁ i : ι, M i) ≤ ⨆ i, ppdim k G (M i) := by
  classical
  cases nonempty_fintype ι
  rw [ppdim_eq_of_linearEquiv (DirectSum.linearEquivFunOnFintype k[G] ι M)]
  exact ppdim_pi_le

/-- Any finite product of copies of `W₃` has permutation dimension at most `1`. -/
theorem ppdim_pi_wMod_one_le (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) {m : ℕ} :
    ppdim k G (Fin m → WMod k hσ hτ hστ 1) ≤ 1 :=
  le_trans ppdim_pi_le (iSup_le fun _ ↦ (ppdim_wMod_one k hσ hτ hστ).le)

/-- Any finite direct sum of copies of `W₃` has permutation dimension at most `1`. -/
theorem ppdim_directSum_wMod_one_le (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ) {m : ℕ} :
    ppdim k G (⨁ _ : Fin m, WMod k hσ hτ hστ 1) ≤ 1 :=
  le_trans ppdim_directSum_le (iSup_le fun _ ↦ (ppdim_wMod_one k hσ hτ hστ).le)

/-- **Remark 3.3 (`rem:dim1ker`)**: if `φ : P ↠ N` is a surjection from a `p`-permutation module `P`
whose kernel satisfies `ppdim(ker φ) ≤ m`, then `ppdim(N) ≤ m + 1`. -/
theorem ppdim_le_add_one_of_surjective_perm {k : Type u} {G : Type v} [Field k] [Group G]
    {m : ℕ} {P N : Type*} [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (φ : P →ₗ[k[G]] N) (hP : IsPermModule k G P) (hφ : Function.Surjective φ)
    (hker : ppdim k G (LinearMap.ker φ) ≤ m) :
    ppdim k G N ≤ m + 1 := by
  rw [← Nat.cast_one, ← Nat.cast_add, ppdim_le_iff_hasPermDimLE (m + 1)]
  let S := shrinkPermObj P hP
  let _ := S.addCommGroup; let _ := S.moduleK; let _ := S.moduleKG; let _ := S.scalarTower
  refine ⟨S.obj, inferInstance, inferInstance, inferInstance, inferInstance,
    φ ∘ₗ S.equiv.symm.toLinearMap, hP.of_linearEquiv S.equiv, hφ.comp S.equiv.symm.surjective, ?_⟩
  let eK : LinearMap.ker φ ≃ₗ[k[G]] LinearMap.ker (φ ∘ₗ S.equiv.symm.toLinearMap) :=
    { toFun := fun x ↦ ⟨S.equiv x.1, by simp [LinearMap.mem_ker.mp x.2]⟩
      invFun := fun y ↦ ⟨S.equiv.symm y.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (S.equiv.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (S.equiv.apply_symm_apply _)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (S.equiv.map_add x₁.1 x₂.1)
      map_smul' := fun r x ↦ Subtype.ext (S.equiv.map_smul r x.1) }
  have hk : HasPermDimLE k G m (LinearMap.ker (φ ∘ₗ S.equiv.symm.toLinearMap)) :=
    (ppdim_le_iff_hasPermDimLE m).mp ((ppdim_eq_of_linearEquiv eK).symm.trans_le hker)
  cases m with
  | zero => exact hk
  | succ _ => exact hk

/-- If `φ : P ↠ N` is a surjection from a `p`-permutation module `P` with `ppdim(ker φ) ≤ 1`,
then `ppdim(N) ≤ 2` (Remark 3.3). -/
theorem ppdim_le_two_of_surjective_perm {k : Type u} {G : Type v} [Field k] [Group G]
    {P N : Type*} [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (φ : P →ₗ[k[G]] N) (hP : IsPermModule k G P) (hφ : Function.Surjective φ)
    (hker : ppdim k G (LinearMap.ker φ) ≤ 1) :
    ppdim k G N ≤ 2 :=
  (ppdim_le_add_one_of_surjective_perm (m := 1) φ hP hφ hker).trans_eq
    (by norm_num)

/-- A short exact sequence `0 → K → P → N → 0` with `P` `p`-permutation and `ppdim(K) ≤ 1`
gives `ppdim(N) ≤ 2` (Remark 3.3). -/
theorem ppdim_le_two_of_shortExact {k : Type u} {G : Type v} [Field k] [Group G]
    {K P N : Type*} [AddCommGroup K] [Module k K] [Module k[G] K] [IsScalarTower k k[G] K]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    {ι : K →ₗ[k[G]] P} {φ : P →ₗ[k[G]] N}
    (hι : Function.Injective ι) (hex : Function.Exact ι φ) (hφ : Function.Surjective φ)
    (hP : IsPermModule k G P) (hK : ppdim k G K ≤ 1) :
    ppdim k G N ≤ 2 := by
  have eK : K ≃ₗ[k[G]] LinearMap.ker φ :=
    (LinearEquiv.ofInjective ι hι).trans (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)
  exact ppdim_le_two_of_surjective_perm φ hP hφ
    ((ppdim_eq_of_linearEquiv eK).symm.trans_le hK)

end DirectSumAndKernelSplicing

section HomWOneAndHelpers

variable (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

include hσ hτ hστ in
private lemma klein_smul_eq_zero_iff {c₁ c₂ c₃ : k} :
    c₁ • aGen k σ + c₂ • bGen k τ + c₃ • (aGen k σ * bGen k τ) = 0 ↔
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by simp [h1, h2, h3]⟩
  let B := kleinBasis k hσ hτ hστ
  have hsum : (∑ i : Fin 4, (![0, c₁, c₂, c₃] i) • B i) = 0 := by
    rw [Fin.sum_univ_four]; simpa [B, kleinBasis_apply, add_assoc] using h
  have hlin := Fintype.linearIndependent_iff.mp B.linearIndependent ![0, c₁, c₂, c₃] hsum
  exact ⟨hlin 1, hlin 2, hlin 3⟩

private lemma wMod_one_decomp (w : WMod k hσ hτ hστ 1) :
    ∃ c₀ c₁ c₂ : k,
      w = c₀ • wU k hσ hτ hστ (0 : Fin 2) + c₁ • wU k hσ hτ hστ 1 +
        c₂ • wV k hσ hτ hστ 0 := by
  let B := wBasis k hσ hτ hστ 1
  refine ⟨B.repr w (Sum.inl 0), B.repr w (Sum.inl 1), B.repr w (Sum.inr 0), ?_⟩
  conv_lhs => rw [← B.sum_repr w]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  dsimp only [B]; simp [add_assoc]

/-- Construct a `k[G]`-linear map `W₃ →ₗ[k[G]] M` sending `u₀ ↦ m₀`, `u₁ ↦ m₁`, `v₀ ↦ b • m₀`
from `m₀, m₁ : M` satisfying `a • m₀ = 0`, `b • m₁ = 0`, and `b • m₀ = a • m₁`. -/
noncomputable def homFromWOne {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (m₀ m₁ : M) (ha0 : aGen k σ • m₀ = 0)
    (hb1 : bGen k τ • m₁ = 0) (heq : bGen k τ • m₀ = aGen k σ • m₁) :
    WMod k hσ hτ hστ 1 →ₗ[k[G]] M :=
  let B := wBasis k hσ hτ hστ 1
  let f : WMod k hσ hτ hστ 1 →ₗ[k] M :=
    B.constr k (Sum.elim (Fin.cases m₀ (fun _ ↦ m₁)) (fun _ ↦ bGen k τ • m₀))
  have hfu0 : f (wU k hσ hτ hστ (0 : Fin 2)) = m₀ := by
    dsimp only [f]; rw [← wBasis_inl k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
  have hfu1 : f (wU k hσ hτ hστ (1 : Fin 2)) = m₁ := by
    dsimp only [f]; rw [← wBasis_inl k hσ hτ hστ 1 1, Module.Basis.constr_basis]; rfl
  have hfv0 : f (wV k hσ hτ hστ (0 : Fin 1)) = bGen k τ • m₀ := by
    dsimp only [f]; rw [← wBasis_inr k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl
  have haEq : f ∘ₗ aActionMap k σ (WMod k hσ hτ hστ 1) = aActionMap k σ M ∘ₗ f :=
    B.ext fun x ↦ by
      rcases x with i | i <;> fin_cases i
      · simp [B, hfu0, ha0]
      · simp only [LinearMap.coe_comp, Function.comp_apply, aActionMap_apply, B, wBasis_inl]
        change f (aGen k σ • wU k hσ hτ hστ (0 : Fin 1).succ) = aGen k σ • f (wU k hσ hτ hστ 1)
        rw [wMod_aGen_u_succ, hfv0, hfu1, heq]
      · simp only [LinearMap.coe_comp, Function.comp_apply, B, wBasis_inr, Fin.zero_eta,
          aActionMap_apply, wMod_aGen_v, map_zero, hfv0]
        rw [heq, ← mul_smul, aGen_sq, zero_smul]
  have hbEq : f ∘ₗ bActionMap k τ (WMod k hσ hτ hστ 1) = bActionMap k τ M ∘ₗ f :=
    B.ext fun x ↦ by
      rcases x with i | i <;> fin_cases i
      · simp only [LinearMap.coe_comp, Function.comp_apply, bActionMap_apply, B, wBasis_inl]
        change f (bGen k τ • wU k hσ hτ hστ (0 : Fin 1).castSucc) = bGen k τ • f (wU k hσ hτ hστ 0)
        rw [wMod_bGen_u_castSucc, hfv0, hfu0]
      · simp only [LinearMap.coe_comp, Function.comp_apply, bActionMap_apply, B, wBasis_inl]
        change f (bGen k τ • wU k hσ hτ hστ (Fin.last 1)) = bGen k τ • f (wU k hσ hτ hστ 1)
        rw [wMod_bGen_u_last, map_zero, hfu1, hb1]
      · simp only [LinearMap.coe_comp, Function.comp_apply, B, wBasis_inr, Fin.zero_eta,
          bActionMap_apply, wMod_bGen_v, map_zero, hfv0]
        rw [← mul_smul, bGen_sq, zero_smul]
  linearMapKG_of_aGen_bGen k hσ hτ hστ f
    (fun z ↦ LinearMap.congr_fun haEq z) (fun z ↦ LinearMap.congr_fun hbEq z)

@[simp]
lemma homFromWOne_apply_u0 {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (m₀ m₁ : M) (ha0 : aGen k σ • m₀ = 0)
    (hb1 : bGen k τ • m₁ = 0) (heq : bGen k τ • m₀ = aGen k σ • m₁) :
    homFromWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq (wU k hσ hτ hστ (0 : Fin 2)) = m₀ := by
  change ((wBasis k hσ hτ hστ 1).constr k _) (wU k hσ hτ hστ 0) = m₀
  rw [← wBasis_inl k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl

@[simp]
lemma homFromWOne_apply_u1 {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (m₀ m₁ : M) (ha0 : aGen k σ • m₀ = 0)
    (hb1 : bGen k τ • m₁ = 0) (heq : bGen k τ • m₀ = aGen k σ • m₁) :
    homFromWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq (wU k hσ hτ hστ (1 : Fin 2)) = m₁ := by
  change ((wBasis k hσ hτ hστ 1).constr k _) (wU k hσ hτ hστ 1) = m₁
  rw [← wBasis_inl k hσ hτ hστ 1 1, Module.Basis.constr_basis]; rfl

@[simp]
lemma homFromWOne_apply_v0 {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (m₀ m₁ : M) (ha0 : aGen k σ • m₀ = 0)
    (hb1 : bGen k τ • m₁ = 0) (heq : bGen k τ • m₀ = aGen k σ • m₁) :
    homFromWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq (wV k hσ hτ hστ (0 : Fin 1)) = bGen k τ • m₀ := by
  change ((wBasis k hσ hτ hστ 1).constr k _) (wV k hσ hτ hστ 0) = bGen k τ • m₀
  rw [← wBasis_inr k hσ hτ hστ 1 0, Module.Basis.constr_basis]; rfl

/-- Extensionality for `k[G]`-linear maps out of `W₃` on the generators `u₀` and `u₁`. -/
theorem homFromWOne_ext {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {φ ψ : WMod k hσ hτ hστ 1 →ₗ[k[G]] M}
    (h0 : φ (wU k hσ hτ hστ (0 : Fin 2)) = ψ (wU k hσ hτ hστ (0 : Fin 2)))
    (h1 : φ (wU k hσ hτ hστ (1 : Fin 2)) = ψ (wU k hσ hτ hστ (1 : Fin 2))) : φ = ψ := by
  have hres : φ.restrictScalars k = ψ.restrictScalars k := (wBasis k hσ hτ hστ 1).ext fun x ↦ by
    rcases x with i | i <;> fin_cases i
    · simpa using h0
    · simpa using h1
    · simp only [LinearMap.restrictScalars_apply, wBasis_inr, Fin.zero_eta]
      rw [← wMod_bGen_u_castSucc k hσ hτ hστ (0 : Fin 1), φ.map_smul, ψ.map_smul]
      exact congrArg (bGen k τ • ·) h0
  ext1 x; exact LinearMap.congr_fun hres x

/-- Construct `(Fin m → W₃) →ₗ[k[G]] M` from images `m₀ i, m₁ i` of each copy's generators. -/
noncomputable def homFromPiWOne {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {m : ℕ} (m₀ m₁ : Fin m → M)
    (ha0 : ∀ i, aGen k σ • m₀ i = 0) (hb1 : ∀ i, bGen k τ • m₁ i = 0)
    (heq : ∀ i, bGen k τ • m₀ i = aGen k σ • m₁ i) :
    (Fin m → WMod k hσ hτ hστ 1) →ₗ[k[G]] M :=
  ∑ i : Fin m, (homFromWOne k hσ hτ hστ (m₀ i) (m₁ i) (ha0 i) (hb1 i) (heq i)).comp
    (LinearMap.proj i)

lemma homFromPiWOne_apply {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {m : ℕ} (m₀ m₁ : Fin m → M)
    (ha0 : ∀ i, aGen k σ • m₀ i = 0) (hb1 : ∀ i, bGen k τ • m₁ i = 0)
    (heq : ∀ i, bGen k τ • m₀ i = aGen k σ • m₁ i) (w : Fin m → WMod k hσ hτ hστ 1) :
    homFromPiWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq w =
      ∑ i : Fin m, homFromWOne k hσ hτ hστ (m₀ i) (m₁ i) (ha0 i) (hb1 i) (heq i) (w i) := by
  simp [homFromPiWOne]

@[simp]
lemma homFromPiWOne_single {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {m : ℕ} (m₀ m₁ : Fin m → M)
    (ha0 : ∀ i, aGen k σ • m₀ i = 0) (hb1 : ∀ i, bGen k τ • m₁ i = 0)
    (heq : ∀ i, bGen k τ • m₀ i = aGen k σ • m₁ i) (i : Fin m) (x : WMod k hσ hτ hστ 1) :
    homFromPiWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq (Pi.single i x) =
      homFromWOne k hσ hτ hστ (m₀ i) (m₁ i) (ha0 i) (hb1 i) (heq i) x := by
  rw [homFromPiWOne_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Construct `(Fin r → k) →ₗ[k[G]] M` from `k[G]`-fixed images `m j` of each copy's
generator. -/
noncomputable def homFromPiTrivial {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {r : ℕ} (m : Fin r → M) (ha : ∀ j, aGen k σ • m j = 0)
    (hb : ∀ j, bGen k τ • m j = 0) : (Fin r → TrivialMod k G) →ₗ[k[G]] M :=
  ∑ j : Fin r, (homFromTrivial k hσ hτ hστ (m j) (ha j) (hb j)).comp (LinearMap.proj j)

lemma homFromPiTrivial_apply {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {r : ℕ} (m : Fin r → M) (ha : ∀ j, aGen k σ • m j = 0)
    (hb : ∀ j, bGen k τ • m j = 0) (x : Fin r → TrivialMod k G) :
    homFromPiTrivial k hσ hτ hστ m ha hb x =
      ∑ j : Fin r, trivialModEquiv k G (x j) • m j := by
  simp [homFromPiTrivial]

@[simp]
lemma homFromPiTrivial_single {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {r : ℕ} (m : Fin r → M) (ha : ∀ j, aGen k σ • m j = 0)
    (hb : ∀ j, bGen k τ • m j = 0) (j : Fin r) (c : TrivialMod k G) :
    homFromPiTrivial k hσ hτ hστ m ha hb (Pi.single j c) = trivialModEquiv k G c • m j := by
  rw [homFromPiTrivial_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hij; rw [Pi.single_eq_of_ne hij, map_zero, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Uniform injectivity criterion for `(Fin m → W₃) →ₗ[k[G]] P`: if a `k[G]`-linear projection
`π : P →ₗ[k[G]] (Fin m → k[G])` sends each `i`-th generator pair `(m₀ i, m₁ i)` to
`(Pi.single i a, Pi.single i b)`, then `homFromPiWOne` is injective. -/
theorem injective_homFromPiWOne_of_reg {P : Type*} [AddCommGroup P] [Module k P]
    [Module k[G] P] [IsScalarTower k k[G] P] {m : ℕ}
    (m₀ m₁ : Fin m → P) (ha0 : ∀ i, aGen k σ • m₀ i = 0)
    (hb1 : ∀ i, bGen k τ • m₁ i = 0) (heq : ∀ i, bGen k τ • m₀ i = aGen k σ • m₁ i)
    (π : P →ₗ[k[G]] (Fin m → RegMod k G))
    (hπ0 : ∀ i, π (m₀ i) = Pi.single i (aGen k σ))
    (hπ1 : ∀ i, π (m₁ i) = Pi.single i (bGen k τ)) :
    Function.Injective (homFromPiWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  ext i
  obtain ⟨c₀, c₁, c₂, hwi⟩ := wMod_one_decomp k hσ hτ hστ (w i)
  have hpi : (π (homFromPiWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq w)) i = 0 := by
    rw [hw, map_zero, Pi.zero_apply]
  rw [homFromPiWOne_apply, map_sum, Finset.sum_apply] at hpi
  have hterm : ∀ j : Fin m,
      (π (homFromWOne k hσ hτ hστ (m₀ j) (m₁ j) (ha0 j) (hb1 j) (heq j) (w j))) i =
        if j = i then (c₀ • aGen k σ + c₁ • bGen k τ + c₂ • (aGen k σ * bGen k τ))
        else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [hwi, map_add, LinearMap.map_smul_of_tower, map_smul, homFromWOne_apply_u0,
        homFromWOne_apply_u1, homFromWOne_apply_v0, hπ0 j, hπ1 j, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, ← aGen_mul_bGen_comm, ↓reduceIte]
    · obtain ⟨d₀, d₁, d₂, hwj⟩ := wMod_one_decomp k hσ hτ hστ (w j)
      simp only [hwj, map_add, LinearMap.map_smul_of_tower, map_smul, homFromWOne_apply_u0,
        homFromWOne_apply_u1, homFromWOne_apply_v0, hπ0 j, hπ1 j, Pi.add_apply, Pi.smul_apply,
        Pi.single_eq_of_ne (Ne.symm hji), smul_zero, add_zero, hji, ↓reduceIte]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpi
  obtain ⟨hc0, hc1, hc2⟩ := (klein_smul_eq_zero_iff k hσ hτ hστ).mp hpi
  simp [hwi, hc0, hc1, hc2]

private lemma homFromPiWOne_comp_eq_zero {P M : Type*} [AddCommGroup P] [Module k P]
    [Module k[G] P] [IsScalarTower k k[G] P] [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] {m : ℕ} {m₀ m₁ : Fin m → P}
    {ha0 : ∀ i, aGen k σ • m₀ i = 0} {hb1 : ∀ i, bGen k τ • m₁ i = 0}
    {heq : ∀ i, bGen k τ • m₀ i = aGen k σ • m₁ i} {φ : P →ₗ[k[G]] M}
    (h0 : ∀ i, φ (m₀ i) = 0) (h1 : ∀ i, φ (m₁ i) = 0) :
    φ.comp (homFromPiWOne k hσ hτ hστ m₀ m₁ ha0 hb1 heq) = 0 := by
  apply LinearMap.ext; intro w
  rw [LinearMap.comp_apply, homFromPiWOne_apply, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hwi : φ.comp (homFromWOne k hσ hτ hστ (m₀ i) (m₁ i) (ha0 i) (hb1 i) (heq i)) = 0 := by
    apply homFromWOne_ext k hσ hτ hστ <;> simp [h0 i, h1 i]
  exact LinearMap.congr_fun hwi (w i)

omit [CharP k 2] [IsKleinFour G] in
private lemma surjective_of_basis_mem_range {P M ι : Type*} [Finite ι]
    [AddCommGroup P] [Module k P] [Module k[G] P] [IsScalarTower k k[G] P]
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    (φ : P →ₗ[k[G]] M) (B : Module.Basis ι k M) (h : ∀ i, ∃ p : P, φ p = B i) :
    Function.Surjective φ := fun m ↦ by
  let _ := Fintype.ofFinite ι; rw [← B.sum_repr m]
  exact Submodule.sum_mem (LinearMap.range (φ.restrictScalars k)) fun i _ ↦ by
    obtain ⟨p, hp⟩ := h i
    exact ⟨(B.repr m i) • p, by
      rw [LinearMap.restrictScalars_apply, LinearMap.map_smul_of_tower, hp]⟩

omit [IsKleinFour G] in
/-- Action of `aGen k σ` annihilates every vector in `Fin r → TrivialMod k G`. -/
lemma pi_trivialMod_aGen_smul {r : ℕ} (v : Fin r → TrivialMod k G) :
    aGen k σ • v = 0 := funext fun j ↦ trivialMod_aGen_smul k G σ (v j)

omit [IsKleinFour G] in
/-- Action of `bGen k τ` annihilates every vector in `Fin r → TrivialMod k G`. -/
lemma pi_trivialMod_bGen_smul {r : ℕ} (v : Fin r → TrivialMod k G) :
    bGen k τ • v = 0 := funext fun j ↦ trivialMod_bGen_smul k G τ (v j)

/-- Action of `aGen k σ` annihilates `Pi.single i (aGen k σ)` in `Fin m → RegMod k G`. -/
lemma aGen_smul_pi_single_aGen {m : ℕ} (i : Fin m) :
    aGen k σ • (Pi.single i (aGen k σ) : Fin m → RegMod k G) = 0 := by
  ext j; by_cases h : j = i <;> simp [h, smul_eq_mul, aGen_sq]

/-- Action of `bGen k τ` annihilates `Pi.single i (bGen k τ)` in `Fin m → RegMod k G`. -/
lemma bGen_smul_pi_single_bGen {m : ℕ} (i : Fin m) :
    bGen k τ • (Pi.single i (bGen k τ) : Fin m → RegMod k G) = 0 := by
  ext j; by_cases h : j = i <;> simp [h, smul_eq_mul, bGen_sq]

omit [CharP k 2] in
/-- Compatibility `b • (single i a) = a • (single i b)` in `Fin m → RegMod k G`. -/
lemma bGen_smul_pi_single_aGen_eq {m : ℕ} (i : Fin m) :
    bGen k τ • (Pi.single i (aGen k σ) : Fin m → RegMod k G) =
      aGen k σ • (Pi.single i (bGen k τ) : Fin m → RegMod k G) := by
  ext j; by_cases h : j = i <;> simp [h, smul_eq_mul, aGen_mul_bGen_comm]

omit [CharP k 2] in
private lemma isPermModule_finPi_trivial_prod_reg (r s : ℕ) :
    IsPermModule k G ((Fin r → TrivialMod k G) × (Fin s → RegMod k G)) :=
  let _ := IsKleinFour.instFinite (G := G)
  (IsPermModule.pi fun _ ↦ isPermModule_trivial).prod
    (IsPermModule.pi fun _ ↦ isPermModule_regular)

omit [CharP k 2] in
private lemma isPermModule_finPi_reg_prod_trivial (r s : ℕ) :
    IsPermModule k G ((Fin r → RegMod k G) × (Fin s → TrivialMod k G)) :=
  let _ := IsKleinFour.instFinite (G := G)
  (IsPermModule.pi fun _ ↦ isPermModule_regular).prod
    (IsPermModule.pi fun _ ↦ isPermModule_trivial)

omit [CharP k 2] in
private lemma fd_finPi_trivial_prod_reg (r s : ℕ) :
    FiniteDimensional k ((Fin r → TrivialMod k G) × (Fin s → RegMod k G)) :=
  (isPermModule_finPi_trivial_prod_reg k r s).finiteDimensional

omit [CharP k 2] in
private lemma fd_finPi_reg_prod_trivial (r s : ℕ) :
    FiniteDimensional k ((Fin r → RegMod k G) × (Fin s → TrivialMod k G)) :=
  (isPermModule_finPi_reg_prod_trivial k r s).finiteDimensional

private lemma finrank_finPi_trivial_prod_reg (r s : ℕ) :
    Module.finrank k ((Fin r → TrivialMod k G) × (Fin s → RegMod k G)) = r + 4 * s := by
  let _ : FiniteDimensional k (TrivialMod k G) := isPermModule_trivial.finiteDimensional
  let _ : FiniteDimensional k (RegMod k G) :=
    (let _ := IsKleinFour.instFinite (G := G); isPermModule_regular.finiteDimensional)
  rw [Module.finrank_prod, Module.finrank_pi_fintype k, Module.finrank_pi_fintype k,
    trivialMod_finrank, regMod_finrank]
  simp [mul_comm]

private lemma finrank_finPi_reg_prod_trivial (r s : ℕ) :
    Module.finrank k ((Fin r → RegMod k G) × (Fin s → TrivialMod k G)) = 4 * r + s := by
  let _ : FiniteDimensional k (TrivialMod k G) := isPermModule_trivial.finiteDimensional
  let _ : FiniteDimensional k (RegMod k G) :=
    (let _ := IsKleinFour.instFinite (G := G); isPermModule_regular.finiteDimensional)
  rw [Module.finrank_prod, Module.finrank_pi_fintype k, Module.finrank_pi_fintype k,
    regMod_finrank, trivialMod_finrank]
  simp [mul_comm]

private lemma finrank_finPi_wOne (r : ℕ) :
    Module.finrank k (Fin r → WMod k hσ hτ hστ 1) = 3 * r := by
  let _ : FiniteDimensional k (WMod k hσ hτ hστ 1) :=
    Module.Finite.of_basis (wBasis k hσ hτ hστ 1)
  rw [Module.finrank_pi_fintype k, wMod_finrank]
  simp [mul_comm]

end HomWOneAndHelpers

section RemainingIndecomposables

variable (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

/-! ### Proposition 3.4 (`prop:ppdimM`): `0 → W₃^n → k^(n+1) ⊕ (kV₄)^n → M_{2n+1} → 0` -/

/-- Inclusion `W₃^n → k^(n+1) × (kV₄)^n` for `M_{2n+1}` (Proposition 3.4). -/
noncomputable def mModGeneralIncl (n : ℕ) :
    (Fin n → WMod k hσ hτ hστ 1) →ₗ[k[G]]
      ((Fin (n + 1) → TrivialMod k G) × (Fin n → RegMod k G)) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  homFromPiWOne k hσ hτ hστ
    (fun i ↦ (Pi.single i.castSucc θ, Pi.single i (aGen k σ)))
    (fun i ↦ (Pi.single i.succ θ, Pi.single i (bGen k τ)))
    (fun i ↦ Prod.ext (pi_trivialMod_aGen_smul k _) (aGen_smul_pi_single_aGen k i))
    (fun i ↦ Prod.ext (pi_trivialMod_bGen_smul k _) (bGen_smul_pi_single_bGen k i))
    (fun i ↦ Prod.ext
      ((pi_trivialMod_bGen_smul k _).trans (pi_trivialMod_aGen_smul k _).symm)
      (bGen_smul_pi_single_aGen_eq k i))

/-- Surjection `k^(n+1) × (kV₄)^n → M_{2n+1}` sending `θ_j ↦ v_j` and `w_i ↦ u_i`. -/
noncomputable def mModGeneralProj (n : ℕ) :
    ((Fin (n + 1) → TrivialMod k G) × (Fin n → RegMod k G)) →ₗ[k[G]] MMod k hσ hτ hστ n :=
  (homFromPiTrivial k hσ hτ hστ (mV k hσ hτ hστ)
    (mMod_aGen_v k hσ hτ hστ) (mMod_bGen_v k hσ hτ hστ)).coprod
    (homFromPiReg (mU k hσ hτ hστ))

/-- Short exact sequence `0 → W₃^n → k^(n+1) × (kV₄)^n → M_{2n+1} → 0` for `n ≥ 1`. -/
theorem mModGeneral_shortExact (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (mModGeneralIncl k hσ hτ hστ n) ∧
    Function.Exact (mModGeneralIncl k hσ hτ hστ n) (mModGeneralProj k hσ hτ hστ n) ∧
    Function.Surjective (mModGeneralProj k hσ hτ hστ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let _ := fd_finPi_trivial_prod_reg k (G := G) (m + 1 + 1) (m + 1)
  have hinj : Function.Injective (mModGeneralIncl k hσ hτ hστ (m + 1)) :=
    injective_homFromPiWOne_of_reg k hσ hτ hστ _ _ _ _ _
      (LinearMap.snd k[G] _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  have hsurj : Function.Surjective (mModGeneralProj k hσ hτ hστ (m + 1)) :=
    surjective_of_basis_mem_range k _ (mBasis k hσ hτ hστ (m + 1)) fun
      | Sum.inl i => ⟨(0, Pi.single i 1), by simp [mModGeneralProj]⟩
      | Sum.inr j => ⟨(Pi.single j θ, 0), by simp [mModGeneralProj, θ]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine homFromPiWOne_comp_eq_zero k hσ hτ hστ (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [mModGeneralProj, LinearMap.coprod_apply, homFromPiTrivial_single,
        LinearEquiv.apply_symm_apply, one_smul, homFromPiReg_single, mMod_aGen_u]
      exact charTwo_add_self_smul k _
    · simp only [mModGeneralProj, LinearMap.coprod_apply, homFromPiTrivial_single,
        LinearEquiv.apply_symm_apply, one_smul, homFromPiReg_single, mMod_bGen_u]
      exact charTwo_add_self_smul k _
  · rw [finrank_finPi_wOne, mMod_finrank, finrank_finPi_trivial_prod_reg]; omega

/-- For every `n ≥ 1`, `ppdim(M_{2n+1}) ≤ 2`. -/
theorem ppdim_mMod_le_two_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ppdim k G (MMod k hσ hτ hστ n) ≤ 2 := by
  have hses := mModGeneral_shortExact k hσ hτ hστ n hn
  exact ppdim_le_two_of_shortExact hses.1 hses.2.1 hses.2.2
    (isPermModule_finPi_trivial_prod_reg k (n + 1) n) (ppdim_pi_wMod_one_le k hσ hτ hστ)

/-- **Proposition 3.4 (`prop:ppdimM`)**: for each `n ≥ 4`, `ppdim(M_{2n+1}) ≤ 2`. -/
theorem prop_ppdimM {n : ℕ} (hn : 4 ≤ n) : ppdim k G (MMod k hσ hτ hστ n) ≤ 2 :=
  ppdim_mMod_le_two_of_pos k hσ hτ hστ (by omega)

/-! ### Proposition 3.5 (`prop:ppdimW`): `0 → W₃^(n+1) → k^n ⊕ (kV₄)^(n+1) → W_{2n+1} → 0` -/

/-- Inclusion `W₃^(n+1) → k^n × (kV₄)^(n+1)` for `W_{2n+1}` (Proposition 3.5). -/
noncomputable def wModGeneralIncl (n : ℕ) :
    (Fin (n + 1) → WMod k hσ hτ hστ 1) →ₗ[k[G]]
      ((Fin n → TrivialMod k G) × (Fin (n + 1) → RegMod k G)) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  homFromPiWOne k hσ hτ hστ
    (fun i ↦ (if h : 0 < i.val then Pi.single ⟨i.val - 1, by omega⟩ θ else 0,
      Pi.single i (aGen k σ)))
    (fun i ↦ (if h : i.val < n then Pi.single ⟨i.val, h⟩ θ else 0,
      Pi.single i (bGen k τ)))
    (fun i ↦ Prod.ext (pi_trivialMod_aGen_smul k _) (aGen_smul_pi_single_aGen k i))
    (fun i ↦ Prod.ext (pi_trivialMod_bGen_smul k _) (bGen_smul_pi_single_bGen k i))
    (fun i ↦ Prod.ext
      ((pi_trivialMod_bGen_smul k _).trans (pi_trivialMod_aGen_smul k _).symm)
      (bGen_smul_pi_single_aGen_eq k i))

/-- Surjection `k^n × (kV₄)^(n+1) → W_{2n+1}` sending `θ_j ↦ v_j` and `w_i ↦ u_i`. -/
noncomputable def wModGeneralProj (n : ℕ) :
    ((Fin n → TrivialMod k G) × (Fin (n + 1) → RegMod k G)) →ₗ[k[G]] WMod k hσ hτ hστ n :=
  (homFromPiTrivial k hσ hτ hστ (wV k hσ hτ hστ)
    (wMod_aGen_v k hσ hτ hστ) (wMod_bGen_v k hσ hτ hστ)).coprod
    (homFromPiReg (wU k hσ hτ hστ))

/-- Short exact sequence `0 → W₃^(n+1) → k^n × (kV₄)^(n+1) → W_{2n+1} → 0` for `n ≥ 1`. -/
theorem wModGeneral_shortExact (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (wModGeneralIncl k hσ hτ hστ n) ∧
    Function.Exact (wModGeneralIncl k hσ hτ hστ n) (wModGeneralProj k hσ hτ hστ n) ∧
    Function.Surjective (wModGeneralProj k hσ hτ hστ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let _ := fd_finPi_trivial_prod_reg k (G := G) (m + 1) (m + 1 + 1)
  have hinj : Function.Injective (wModGeneralIncl k hσ hτ hστ (m + 1)) :=
    injective_homFromPiWOne_of_reg k hσ hτ hστ _ _ _ _ _
      (LinearMap.snd k[G] _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  have hsurj : Function.Surjective (wModGeneralProj k hσ hτ hστ (m + 1)) :=
    surjective_of_basis_mem_range k _ (wBasis k hσ hτ hστ (m + 1)) fun
      | Sum.inl i => ⟨(0, Pi.single i 1), by simp [wModGeneralProj]⟩
      | Sum.inr j => ⟨(Pi.single j θ, 0), by simp [wModGeneralProj, θ]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine homFromPiWOne_comp_eq_zero k hσ hτ hστ (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [wModGeneralProj, LinearMap.coprod_apply, homFromPiReg_single]
      split_ifs with h0
      · let j : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        have hj : j.succ = i := Fin.ext (by dsimp [j]; omega)
        simp only [homFromPiTrivial_single, LinearEquiv.apply_symm_apply, one_smul]
        conv_lhs => arg 2; rw [← hj]
        rw [wMod_aGen_u_succ]; exact charTwo_add_self_smul k _
      · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
        simp only [map_zero, zero_add, hi0, wMod_aGen_u_zero]
    · simp only [wModGeneralProj, LinearMap.coprod_apply, homFromPiReg_single]
      split_ifs with hlt
      · let j : Fin (m + 1) := ⟨i.val, hlt⟩
        have hj : j.castSucc = i := Fin.ext rfl
        simp only [homFromPiTrivial_single, LinearEquiv.apply_symm_apply, one_smul]
        conv_lhs => arg 2; rw [← hj]
        rw [wMod_bGen_u_castSucc]; exact charTwo_add_self_smul k _
      · have hil : i = Fin.last (m + 1) := Fin.ext (by have := i.isLt; dsimp; omega)
        simp only [map_zero, zero_add, hil, wMod_bGen_u_last]
  · rw [finrank_finPi_wOne, wMod_finrank, finrank_finPi_trivial_prod_reg]; omega

/-- For every `n ≥ 1`, `ppdim(W_{2n+1}) ≤ 2`. -/
theorem ppdim_wMod_le_two_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ppdim k G (WMod k hσ hτ hστ n) ≤ 2 := by
  have hses := wModGeneral_shortExact k hσ hτ hστ n hn
  exact ppdim_le_two_of_shortExact hses.1 hses.2.1 hses.2.2
    (isPermModule_finPi_trivial_prod_reg k n (n + 1)) (ppdim_pi_wMod_one_le k hσ hτ hστ)

/-- **Proposition 3.5 (`prop:ppdimW`)**: for each `n ≥ 3`, `ppdim(W_{2n+1}) ≤ 2`. -/
theorem prop_ppdimW {n : ℕ} (hn : 3 ≤ n) : ppdim k G (WMod k hσ hτ hστ n) ≤ 2 :=
  ppdim_wMod_le_two_of_pos k hσ hτ hστ (by omega)

/-! ### Proposition 3.6 (`prop:ppdimE`, polynomial case):
`0 → W₃^m → k^m ⊕ (kV₄)^m → E_{f,n} → 0` -/

/-- Inclusion `W₃^m → k^m × (kV₄)^m` (`m = (f^n).natDegree`) for `E_{f,n}` (Proposition 3.6). -/
noncomputable def ePolyGeneralIncl (f : k[X]) (n : ℕ) :
    (Fin (f ^ n).natDegree → WMod k hσ hτ hστ 1) →ₗ[k[G]]
      ((Fin (f ^ n).natDegree → TrivialMod k G) × (Fin (f ^ n).natDegree → RegMod k G)) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  let m := (f ^ n).natDegree
  homFromPiWOne k hσ hτ hστ
    (fun i ↦ (Pi.single i θ, Pi.single i (aGen k σ)))
    (fun i ↦ (if h : i.val + 1 < m then Pi.single ⟨i.val + 1, h⟩ θ
      else fun j ↦ ((f ^ n).coeff j.val) • θ, Pi.single i (bGen k τ)))
    (fun i ↦ Prod.ext (pi_trivialMod_aGen_smul k _) (aGen_smul_pi_single_aGen k i))
    (fun i ↦ Prod.ext (pi_trivialMod_bGen_smul k _) (bGen_smul_pi_single_bGen k i))
    (fun i ↦ Prod.ext
      ((pi_trivialMod_bGen_smul k _).trans (pi_trivialMod_aGen_smul k _).symm)
      (bGen_smul_pi_single_aGen_eq k i))

/-- Surjection `k^m × (kV₄)^m → E_{f,n}` sending `θ_i ↦ v_i` and `w_i ↦ u_i`. -/
noncomputable def ePolyGeneralProj (f : k[X]) (n : ℕ) :
    ((Fin (f ^ n).natDegree → TrivialMod k G) × (Fin (f ^ n).natDegree → RegMod k G)) →ₗ[k[G]]
      EPolyMod k hσ hτ hστ f n :=
  (homFromPiTrivial k hσ hτ hστ (ePolyV k hσ hτ hστ)
    (ePolyMod_aGen_v k hσ hτ hστ) (ePolyMod_bGen_v k hσ hτ hστ)).coprod
    (homFromPiReg (ePolyU k hσ hτ hστ))

/-- Short exact sequence `0 → W₃^m → k^m × (kV₄)^m → E_{f,n} → 0` for monic `f` with
`0 < f.natDegree` and `n ≥ 1`. -/
theorem ePolyGeneral_shortExact {f : k[X]} (hf : f.Monic) (hf_pos : 0 < f.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (ePolyGeneralIncl k hσ hτ hστ f n) ∧
    Function.Exact (ePolyGeneralIncl k hσ hτ hστ f n) (ePolyGeneralProj k hσ hτ hστ f n) ∧
    Function.Surjective (ePolyGeneralProj k hσ hτ hστ f n) := by
  have hm : 0 < (f ^ n).natDegree := by rw [hf.natDegree_pow]; exact Nat.mul_pos hn hf_pos
  let _ := fd_finPi_trivial_prod_reg k (G := G) (f ^ n).natDegree (f ^ n).natDegree
  have hinj : Function.Injective (ePolyGeneralIncl k hσ hτ hστ f n) :=
    injective_homFromPiWOne_of_reg k hσ hτ hστ _ _ _ _ _
      (LinearMap.snd k[G] _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  have hsurj : Function.Surjective (ePolyGeneralProj k hσ hτ hστ f n) :=
    surjective_of_basis_mem_range k _ (ePolyBasis k hσ hτ hστ hf n) fun
      | Sum.inl i => ⟨(0, Pi.single i 1), by simp [ePolyGeneralProj]⟩
      | Sum.inr j => ⟨(Pi.single j θ, 0), by simp [ePolyGeneralProj, θ]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine homFromPiWOne_comp_eq_zero k hσ hτ hστ (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [ePolyGeneralProj, LinearMap.coprod_apply, homFromPiTrivial_single,
        LinearEquiv.apply_symm_apply, one_smul, homFromPiReg_single, ePolyMod_aGen_u]
      exact charTwo_add_self_smul k _
    · simp only [ePolyGeneralProj, LinearMap.coprod_apply, homFromPiReg_single]
      split_ifs with hlt
      · simp only [homFromPiTrivial_single, LinearEquiv.apply_symm_apply, one_smul]
        rw [ePolyMod_bGen_u_lt k hσ hτ hστ hlt]; exact charTwo_add_self_smul k _
      · have hil : i = ⟨(f ^ n).natDegree - 1, Nat.sub_lt hm zero_lt_one⟩ :=
          Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hil, ePolyMod_bGen_u_last k hσ hτ hστ hf hm, homFromPiTrivial_apply]
        have hsum : (∑ j : Fin (f ^ n).natDegree,
            trivialModEquiv k G (((f ^ n).coeff j.val) • θ) • ePolyV k hσ hτ hστ j) =
            ∑ j : Fin (f ^ n).natDegree, (f ^ n).coeff j.val • ePolyV k hσ hτ hστ j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [θ]
        rw [hsum]; exact charTwo_add_self_smul k _
  · rw [finrank_finPi_wOne, ePolyMod_finrank k hσ hτ hστ hf n,
      finrank_finPi_trivial_prod_reg, hf.natDegree_pow]; omega

/-- For monic `f` of positive degree and `n ≥ 1`, `ppdim(E_{f,n}) ≤ 2`. -/
theorem ppdim_ePolyMod_le_two {f : k[X]} (hf : f.Monic) (hf_pos : 0 < f.natDegree)
    {n : ℕ} (hn : 1 ≤ n) : ppdim k G (EPolyMod k hσ hτ hστ f n) ≤ 2 := by
  have hses := ePolyGeneral_shortExact k hσ hτ hστ hf hf_pos hn
  exact ppdim_le_two_of_shortExact hses.1 hses.2.1 hses.2.2
    (isPermModule_finPi_trivial_prod_reg k (f ^ n).natDegree (f ^ n).natDegree)
    (ppdim_pi_wMod_one_le k hσ hτ hστ)

/-- **Proposition 3.6 (`prop:ppdimE`, polynomial case)**: for `f ∈ k[t]` monic irreducible and
`n ≥ 1`, `ppdim(E_{f,n}) ≤ 2`. -/
theorem prop_ppdimE_poly {f : k[X]} (hf : f.Monic) (hf_irr : Irreducible f)
    {n : ℕ} (hn : 1 ≤ n) : ppdim k G (EPolyMod k hσ hτ hστ f n) ≤ 2 :=
  ppdim_ePolyMod_le_two k hσ hτ hστ hf hf_irr.natDegree_pos hn

/-! ### Proposition 3.6 (`prop:ppdimE`, `∞` case): `0 → W₃^n → (kV₄)^n ⊕ k^n → E_{∞,n} → 0` -/

/-- Inclusion `W₃^n → (kV₄)^n × k^n` for `E_{∞,n}` (Proposition 3.6, `∞` case). -/
noncomputable def eInfGeneralIncl (n : ℕ) :
    (Fin n → WMod k hσ hτ hστ 1) →ₗ[k[G]]
      ((Fin n → RegMod k G) × (Fin n → TrivialMod k G)) :=
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  homFromPiWOne k hσ hτ hστ
    (fun i ↦ (Pi.single i (aGen k σ),
      if h : 0 < i.val then Pi.single ⟨i.val - 1, by omega⟩ θ else 0))
    (fun i ↦ (Pi.single i (bGen k τ), Pi.single i θ))
    (fun i ↦ Prod.ext (aGen_smul_pi_single_aGen k i) (pi_trivialMod_aGen_smul k _))
    (fun i ↦ Prod.ext (bGen_smul_pi_single_bGen k i) (pi_trivialMod_bGen_smul k _))
    (fun i ↦ Prod.ext (bGen_smul_pi_single_aGen_eq k i)
      ((pi_trivialMod_bGen_smul k _).trans (pi_trivialMod_aGen_smul k _).symm))

/-- Surjection `(kV₄)^n × k^n → E_{∞,n}` sending `w_i ↦ u_i` and `θ_i ↦ v_i`. -/
noncomputable def eInfGeneralProj (n : ℕ) :
    ((Fin n → RegMod k G) × (Fin n → TrivialMod k G)) →ₗ[k[G]] EInfMod k hσ hτ hστ n :=
  (homFromPiReg (eInfU k hσ hτ hστ)).coprod
    (homFromPiTrivial k hσ hτ hστ (eInfV k hσ hτ hστ)
      (eInfMod_aGen_v k hσ hτ hστ) (eInfMod_bGen_v k hσ hτ hστ))

/-- Short exact sequence `0 → W₃^n → (kV₄)^n × k^n → E_{∞,n} → 0` for `n ≥ 1`. -/
theorem eInfGeneral_shortExact (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (eInfGeneralIncl k hσ hτ hστ n) ∧
    Function.Exact (eInfGeneralIncl k hσ hτ hστ n) (eInfGeneralProj k hσ hτ hστ n) ∧
    Function.Surjective (eInfGeneralProj k hσ hτ hστ n) := by
  let _ := fd_finPi_reg_prod_trivial k (G := G) n n
  have hinj : Function.Injective (eInfGeneralIncl k hσ hτ hστ n) :=
    injective_homFromPiWOne_of_reg k hσ hτ hστ _ _ _ _ _
      (LinearMap.fst k[G] _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  let θ : TrivialMod k G := (trivialModEquiv k G).symm 1
  have hsurj : Function.Surjective (eInfGeneralProj k hσ hτ hστ n) :=
    surjective_of_basis_mem_range k _ (eInfBasis k hσ hτ hστ n) fun
      | Sum.inl i => ⟨(Pi.single i 1, 0), by simp [eInfGeneralProj]⟩
      | Sum.inr i => ⟨(0, Pi.single i θ), by simp [eInfGeneralProj, θ]⟩
  refine ⟨hinj, exact_of_inj_comp_finrank hinj hsurj ?_ ?_, hsurj⟩
  · refine homFromPiWOne_comp_eq_zero k hσ hτ hστ (fun i ↦ ?_) (fun i ↦ ?_)
    · simp only [eInfGeneralProj, LinearMap.coprod_apply, homFromPiReg_single]
      split_ifs with h0
      · have hi : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [homFromPiTrivial_single, LinearEquiv.apply_symm_apply, one_smul]
        conv_lhs => arg 1; rw [hi, eInfMod_aGen_u_succ]
        exact charTwo_add_self_smul k _
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
        simp only [map_zero, add_zero, hi0, eInfMod_aGen_u_zero]
    · simp only [eInfGeneralProj, LinearMap.coprod_apply, homFromPiReg_single, eInfMod_bGen_u,
        homFromPiTrivial_single, LinearEquiv.apply_symm_apply, one_smul]
      exact charTwo_add_self_smul k _
  · rw [finrank_finPi_wOne, eInfMod_finrank, finrank_finPi_reg_prod_trivial]; omega

/-- **Proposition 3.6 (`prop:ppdimE`, `∞` case)**: for each `n ≥ 1`, `ppdim(E_{∞,n}) ≤ 2`. -/
theorem ppdim_eInfMod_le_two {n : ℕ} (hn : 1 ≤ n) :
    ppdim k G (EInfMod k hσ hτ hστ n) ≤ 2 := by
  have hses := eInfGeneral_shortExact k hσ hτ hστ n hn
  exact ppdim_le_two_of_shortExact hses.1 hses.2.1 hses.2.2
    (isPermModule_finPi_reg_prod_trivial k n n) (ppdim_pi_wMod_one_le k hσ hτ hστ)

end RemainingIndecomposables

section GlobalUpperBound

/-- Every classified indecomposable `k[V₄]`-module has permutation dimension at most `2`. -/
theorem ppdim_indecIndex_le_two (k : Type u) {G : Type v} [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)
    (idx : IndecIndex k) : ppdim k G (idx.mod k hσ hτ hστ) ≤ 2 := by
  match idx with
  | .reg => rw [ppdim_regular_eq_zero]; exact zero_le
  | .triv =>
    rw [ppdim_eq_of_linearEquiv (ULift.moduleEquiv : ULift.{v} (TrivialMod k G) ≃ₗ[k[G]] _),
      ppdim_trivial_eq_zero]
    exact zero_le
  | .m n hn =>
    rw [ppdim_eq_of_linearEquiv
      (ULift.moduleEquiv : ULift.{v} (MMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact ppdim_mMod_le_two_of_pos k hσ hτ hστ hn
  | .w n hn =>
    rw [ppdim_eq_of_linearEquiv
      (ULift.moduleEquiv : ULift.{v} (WMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact ppdim_wMod_le_two_of_pos k hσ hτ hστ hn
  | .ePoly f hf hf_irr n hn =>
    rw [ppdim_eq_of_linearEquiv
      (ULift.moduleEquiv : ULift.{v} (EPolyMod k hσ hτ hστ f n) ≃ₗ[k[G]] _)]
    exact prop_ppdimE_poly k hσ hτ hστ hf hf_irr hn
  | .eInf n hn =>
    rw [ppdim_eq_of_linearEquiv
      (ULift.moduleEquiv : ULift.{v} (EInfMod k hσ hτ hστ n) ≃ₗ[k[G]] _)]
    exact ppdim_eInfMod_le_two k hσ hτ hστ hn

/-- **Global upper bound (Section 3.B)**: for any field `k` of characteristic `2` and any
Klein 4-group `G`, `globalPpdim k G ≤ 2`. -/
theorem globalPpdim_le_two (k : Type u) (G : Type v) [Field k] [CharP k 2] [Group G]
    [IsKleinFour G] : globalPpdim k G ≤ 2 := by
  rw [globalPpdim_le_iff]
  intro M _ _ _ _ _
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := klein_exists_gens (G := G)
  obtain ⟨n, f, ⟨eDS⟩⟩ := klein_finiteDim_directSum_indec (k := k) (M := M) hσ hτ hστ
  rw [ppdim_eq_of_linearEquiv eDS]
  exact le_trans ppdim_directSum_le
    (iSup_le fun i ↦ ppdim_indecIndex_le_two k hσ hτ hστ (f i))

end GlobalUpperBound

end Papers.arxiv_2507_11469
