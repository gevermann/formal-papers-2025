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

public import Papers.arxiv_2507_11469.EvenIndecomposables
public import Papers.arxiv_2507_11469.WIndecomposables
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Pairwise Non-Isomorphism (Irredundancy) of Indecomposable `k[V₄]`-Modules

This module proves that the list of indecomposable `k[V₄]`-modules from Section 2.B
(`\label{sec:class}`, Theorem 2.2 `thm:class`) of Henry Harman, *"The permutation dimension of the
Klein 4-group"* (`arXiv:2507.11469`) is irredundant: no two distinct representatives among `k`,
`k[G]`, `M_{2n+1}`, `W_{2n+1}`, `E_{f,n}`, and `E_{∞,n}` (`n ≥ 1`, `f` monic irreducible) are
isomorphic.

## Main declarations

- `Papers.arxiv_2507_11469.aActionMap`, `Papers.arxiv_2507_11469.bActionMap`,
  `Papers.arxiv_2507_11469.abSumActionMap`.
- `Papers.arxiv_2507_11469.pencilQuotOp` and
  `Papers.arxiv_2507_11469.pencilQuotOp_aeval_eq_zero_iff_ePoly`.
- Complete pairwise non-isomorphism theorems separating all six indecomposable families and their
  parameters `(f, n)`.

## Source correspondence

- `Klein_ppdim.tex`, Section 2.B: irredundancy in Theorem 2.2 (`thm:class`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_11469

open Polynomial
open scoped MonoidAlgebra

section ActionMaps

variable (k : Type*) {G : Type*} [Field k] [Group G]

/-- The `k`-linear operator `x ↦ aGen k σ • x` on a `k[G]`-module `M`. -/
noncomputable def aActionMap (σ : G) (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : M →ₗ[k] M where
  toFun x := aGen k σ • x
  map_add' := smul_add _
  map_smul' c x := smul_algebra_smul_comm c (aGen k σ) x

@[simp]
lemma aActionMap_apply (σ : G) {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (x : M) : aActionMap k σ M x = aGen k σ • x := rfl

/-- The `k`-linear operator `x ↦ bGen k τ • x` on a `k[G]`-module `M`. -/
noncomputable def bActionMap (τ : G) (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : M →ₗ[k] M where
  toFun x := bGen k τ • x
  map_add' := smul_add _
  map_smul' c x := smul_algebra_smul_comm c (bGen k τ) x

@[simp]
lemma bActionMap_apply (τ : G) {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (x : M) : bActionMap k τ M x = bGen k τ • x := rfl

/-- The `k`-linear operator `x ↦ (aGen k σ + bGen k τ) • x` on a `k[G]`-module `M`. -/
noncomputable def abSumActionMap (σ τ : G) (M : Type*) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : M →ₗ[k] M :=
  aActionMap k σ M + bActionMap k τ M

@[simp]
lemma abSumActionMap_apply (σ τ : G) {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (x : M) :
    abSumActionMap k σ τ M x = (aGen k σ + bGen k τ) • x := by
  simp [abSumActionMap, add_smul]

end ActionMaps

section Irredundancy

variable (k : Type*) {G : Type*} [Field k] [CharP k 2] [Group G] [IsKleinFour G]
  {σ τ : G} (hσ : σ ≠ 1) (hτ : τ ≠ 1) (hστ : σ ≠ τ)

omit [CharP k 2] [IsKleinFour G] in
private lemma socle_finrank_eq_of_linearEquiv {M N : Type*}
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (e : M ≃ₗ[k[G]] N) :
    Module.finrank k (kleinSocle k σ τ M) = Module.finrank k (kleinSocle k σ τ N) := by
  let eS : kleinSocle k σ τ M ≃ₗ[k] kleinSocle k σ τ N :=
    { toFun := fun x ↦ ⟨e x.1,
        by rw [← map_smul, x.2.1, map_zero],
        by rw [← map_smul, x.2.2, map_zero]⟩
      invFun := fun y ↦ ⟨e.symm y.1,
        by rw [← map_smul, y.2.1, map_zero],
        by rw [← map_smul, y.2.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun c x ↦ Subtype.ext ((e.restrictScalars k).map_smul c x.1) }
  exact eS.finrank_eq

omit [CharP k 2] [IsKleinFour G] in
private lemma ab_eq_zero_transport {M N : Type*}
    [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N]
    (e : M ≃ₗ[k[G]] N) (hM : ∀ x : M, (aGen k σ * bGen k τ) • x = 0)
    (y : N) : (aGen k σ * bGen k τ) • y = 0 := by
  have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
  rw [hy, ← map_smul, hM (e.symm y), map_zero]

omit [CharP k 2] [IsKleinFour G] in
private lemma ker_a_le_ker_b_transport {M N : Type*}
    [AddCommGroup M] [Module k[G] M]
    [AddCommGroup N] [Module k[G] N]
    (e : M ≃ₗ[k[G]] N) (hM : ∀ x : M, aGen k σ • x = 0 → bGen k τ • x = 0)
    (y : N) (ha : aGen k σ • y = 0) : bGen k τ • y = 0 := by
  have hx : aGen k σ • e.symm y = 0 := by
    rw [← map_smul, ha, map_zero]
  have hb := hM (e.symm y) hx
  have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
  rw [hy, ← map_smul, hb, map_zero]

/-- Induced endomorphism `b / a` on `M / ker a` when `ker a = range a` and `ab • M = 0`. -/
noncomputable def pencilQuotOp {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M]
    (hkr : ∀ x : M, aGen k σ • x = 0 ↔ ∃ y : M, aGen k σ • y = x)
    (hab : ∀ x : M, (aGen k σ * bGen k τ) • x = 0) :
    (M ⧸ LinearMap.ker (aActionMap k σ M)) →ₗ[k] (M ⧸ LinearMap.ker (aActionMap k σ M)) :=
  let aMap := aActionMap k σ M
  let bMap := bActionMap k τ M
  let bRange : M →ₗ[k] LinearMap.range aMap :=
    bMap.codRestrict (LinearMap.range aMap) fun x ↦ by
      have ha : aGen k σ • (bGen k τ • x) = 0 := by rw [← mul_smul]; exact hab x
      exact (hkr (bGen k τ • x)).mp ha
  let bQuot : (M ⧸ LinearMap.ker aMap) →ₗ[k] LinearMap.range aMap :=
    (LinearMap.ker aMap).liftQ bRange fun x hx ↦ by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (hkr x).mp hx
      change bGen k τ • x = 0
      rw [← hy, ← mul_smul]
      have hxy := hab y
      rwa [aGen_mul_bGen_comm] at hxy
  aMap.quotKerEquivRange.symm.toLinearMap ∘ₗ bQuot

omit [CharP k 2] in
private lemma pencilQuotOp_mk_eq_mk_iff {M : Type*} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M]
    (hkr : ∀ x : M, aGen k σ • x = 0 ↔ ∃ y : M, aGen k σ • y = x)
    (hab : ∀ x : M, (aGen k σ * bGen k τ) • x = 0) (x y : M) :
    pencilQuotOp k (σ := σ) (τ := τ) hkr hab (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk y ↔
      bGen k τ • x = aGen k σ • y := by
  let aMap := aActionMap k σ M
  change aMap.quotKerEquivRange.symm _ = Submodule.Quotient.mk y ↔ _
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff, Submodule.liftQ_apply,
    LinearMap.codRestrict_apply, LinearMap.quotKerEquivRange_apply_mk]
  rfl

omit [CharP k 2] in
private lemma pencilQuotOp_conj {M N : Type*}
    [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [AddCommGroup N] [Module k N] [Module k[G] N] [IsScalarTower k k[G] N]
    (hkrM : ∀ x : M, aGen k σ • x = 0 ↔ ∃ y : M, aGen k σ • y = x)
    (habM : ∀ x : M, (aGen k σ * bGen k τ) • x = 0)
    (hkrN : ∀ x : N, aGen k σ • x = 0 ↔ ∃ y : N, aGen k σ • y = x)
    (habN : ∀ x : N, (aGen k σ * bGen k τ) • x = 0)
    (e : M ≃ₗ[k[G]] N) (p : k[X]) :
    Polynomial.aeval (pencilQuotOp k (σ := σ) (τ := τ) hkrM habM) p = 0 ↔
      Polynomial.aeval (pencilQuotOp k (σ := σ) (τ := τ) hkrN habN) p = 0 := by
  let aM := aActionMap k σ M
  let aN := aActionMap k σ N
  have hle : LinearMap.ker aM ≤ (LinearMap.ker aN).comap (e.restrictScalars k).toLinearMap := by
    intro x hx
    change aGen k σ • e x = 0
    rw [← map_smul]
    have hax : aGen k σ • x = 0 := hx
    rw [hax, map_zero]
  have hle' : LinearMap.ker aN ≤
      (LinearMap.ker aM).comap (e.symm.restrictScalars k).toLinearMap := by
    intro y hy
    change aGen k σ • e.symm y = 0
    rw [← map_smul]
    have hay : aGen k σ • y = 0 := hy
    rw [hay, map_zero]
  let qF := Submodule.mapQ (LinearMap.ker aM) (LinearMap.ker aN)
    (e.restrictScalars k).toLinearMap hle
  let qB := Submodule.mapQ (LinearMap.ker aN) (LinearMap.ker aM)
    (e.symm.restrictScalars k).toLinearMap hle'
  let qE : (M ⧸ LinearMap.ker aM) ≃ₗ[k] (N ⧸ LinearMap.ker aN) :=
    { toLinearMap := qF
      invFun := qB
      left_inv := fun z ↦ by
        induction z using Submodule.Quotient.induction_on with | H x =>
        change qB (qF (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
        simp [qB, qF]
      right_inv := fun z ↦ by
        induction z using Submodule.Quotient.induction_on with | H y =>
        change qF (qB (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y
        simp [qB, qF] }
  let PM := pencilQuotOp k (σ := σ) (τ := τ) hkrM habM
  let PN := pencilQuotOp k (σ := σ) (τ := τ) hkrN habN
  have hconj : qE.toLinearMap ∘ₗ PM = PN ∘ₗ qE.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with | H x =>
    have hsurj : ∃ y : M, PM (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (PM (Submodule.Quotient.mk x))
      exact ⟨y, hy.symm⟩
    obtain ⟨y, hy⟩ := hsurj
    have hxy := (pencilQuotOp_mk_eq_mk_iff k hkrM habM x y).mp hy
    have hexy : bGen k τ • e x = aGen k σ • e y := by
      rw [← map_smul, ← map_smul, hxy]
    have hyN := (pencilQuotOp_mk_eq_mk_iff k hkrN habN (e x) (e y)).mpr hexy
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    change qF (PM (Submodule.Quotient.mk x)) = PN (qF (Submodule.Quotient.mk x))
    rw [hy, Submodule.mapQ_apply, Submodule.mapQ_apply]
    exact hyN.symm
  have hpow : ∀ n : ℕ, qE.toLinearMap ∘ₗ (PM ^ n : Module.End k _) =
      (PN ^ n : Module.End k _) ∘ₗ qE.toLinearMap := by
    intro n
    induction n with
    | zero => apply LinearMap.ext; intro z; simp [qE]
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hconj, ← LinearMap.comp_assoc]
  have halg : ∀ c : k, qE.toLinearMap ∘ₗ (algebraMap k (Module.End k _) c) =
      (algebraMap k (Module.End k _) c) ∘ₗ qE.toLinearMap := fun c ↦ by
    apply LinearMap.ext; intro z; simp [Module.algebraMap_end_apply]
  have haeval : qE.toLinearMap ∘ₗ Polynomial.aeval PM p =
      Polynomial.aeval PN p ∘ₗ qE.toLinearMap := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, hp₁, hp₂]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      change qE.toLinearMap ∘ₗ ((algebraMap k (Module.End k _) c) * PM ^ n) =
        ((algebraMap k (Module.End k _) c) * PN ^ n) ∘ₗ qE.toLinearMap
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, halg c,
        LinearMap.comp_assoc, hpow n, ← LinearMap.comp_assoc]
  constructor
  · intro hp
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := qE.surjective w
    have h1 := LinearMap.congr_fun haeval z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1
    rw [hp, LinearMap.zero_apply, map_zero] at h1
    simpa using h1.symm
  · intro hp
    apply LinearMap.ext
    intro z
    have h1 := LinearMap.congr_fun haeval z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1
    rw [hp, LinearMap.zero_apply] at h1
    exact qE.injective (h1.trans (map_zero _).symm)

private lemma pencilQuotOp_aeval_eq_zero_iff_ePoly {f : k[X]} {n : ℕ} (p : k[X]) :
    Polynomial.aeval
      (pencilQuotOp k (σ := σ) (τ := τ)
        (ePolyMod_ker_a_eq_range_a k hσ hτ hστ f n)
        (ePolyMod_ab_eq_zero k hσ hτ hστ f n)) p = 0 ↔
      f ^ n ∣ p := by
  let R := AdjoinRoot (f ^ n)
  let M := EPolyMod k hσ hτ hστ f n
  let ρ := ePolyModRep k hσ hτ hστ f n
  let aMap := aActionMap k σ M
  let P := pencilQuotOp k (σ := σ) (τ := τ)
    (ePolyMod_ker_a_eq_range_a k hσ hτ hστ f n)
    (ePolyMod_ab_eq_zero k hσ hτ hστ f n)
  let q : R →ₗ[k] (M ⧸ LinearMap.ker aMap) :=
    { toFun := fun r ↦ Submodule.Quotient.mk (ρ.asModuleEquiv.symm (r, 0))
      map_add' := fun r₁ r₂ ↦ by
        rw [show (r₁ + r₂, (0 : R)) = (r₁, 0) + (r₂, 0) by ext <;> simp, map_add]
        rfl
      map_smul' := fun c r ↦ by
        rw [show (c • r, (0 : R)) = c • (r, 0) by ext <;> simp, map_smul]
        rfl }
  have ha_smul : ∀ v : R × R, aGen k σ • ρ.asModuleEquiv.symm v =
      ρ.asModuleEquiv.symm (ePolyAOp k f n v) :=
    mkKleinRep_aGen_smul k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n)
      (ePolyAOp_comp_ePolyAOp k f n) (ePolyBOp_comp_ePolyBOp k f n)
      (ePolyAOp_comm_ePolyBOp k f n)
  have hb_smul : ∀ v : R × R, bGen k τ • ρ.asModuleEquiv.symm v =
      ρ.asModuleEquiv.symm (ePolyBOp k f n v) :=
    mkKleinRep_bGen_smul k hσ hτ hστ (ePolyAOp k f n) (ePolyBOp k f n)
      (ePolyAOp_comp_ePolyAOp k f n) (ePolyBOp_comp_ePolyBOp k f n)
      (ePolyAOp_comm_ePolyBOp k f n)
  have hq_zero : ∀ r : R, q r = 0 ↔ r = 0 := fun r ↦ by
    change Submodule.Quotient.mk (ρ.asModuleEquiv.symm (r, 0)) = 0 ↔ r = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    change aGen k σ • ρ.asModuleEquiv.symm (r, 0) = 0 ↔ r = 0
    rw [ha_smul, LinearEquiv.map_eq_zero_iff]
    constructor
    · intro h
      have := congrArg Prod.snd h
      simpa [ePolyAOp_apply] using this
    · intro hr
      subst hr
      simp [ePolyAOp_apply]
  have hq_surj : Function.Surjective q := fun z ↦ by
    induction z using Submodule.Quotient.induction_on with | H x =>
    let p₀ := ρ.asModuleEquiv x
    refine ⟨p₀.1, (Submodule.Quotient.eq _).2 ?_⟩
    rw [LinearMap.mem_ker]
    change aGen k σ • (ρ.asModuleEquiv.symm (p₀.1, 0) - x) = 0
    rw [smul_sub, sub_eq_zero]
    have hx : x = ρ.asModuleEquiv.symm p₀ := (ρ.asModuleEquiv.symm_apply_apply x).symm
    conv_rhs => rw [hx]
    rw [ha_smul, ha_smul]
    congr 1
  have hq_step : ∀ r : R, P (q r) = q (AdjoinRoot.root (f ^ n) * r) := fun r ↦ by
    change P (Submodule.Quotient.mk (ρ.asModuleEquiv.symm (r, 0))) =
      Submodule.Quotient.mk (ρ.asModuleEquiv.symm (AdjoinRoot.root (f ^ n) * r, 0))
    rw [pencilQuotOp_mk_eq_mk_iff, hb_smul, ha_smul]
    congr 1
  have hq_pow : ∀ (m : ℕ) (r : R), (P ^ m) (q r) = q (AdjoinRoot.root (f ^ n) ^ m * r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      rw [pow_succ', mul_apply_eq_comp, ih, hq_step, ← mul_assoc, ← pow_succ']
  have hq_aeval : ∀ (qpoly : k[X]) (r : R),
      Polynomial.aeval P qpoly (q r) =
        q (Polynomial.aeval (AdjoinRoot.root (f ^ n)) qpoly * r) := by
    intro qpoly
    induction qpoly using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro r
      simp only [map_add, LinearMap.add_apply, add_mul, hp₁, hp₂]
    | monomial m c =>
      intro r
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      change (algebraMap k (Module.End k (M ⧸ LinearMap.ker aMap)) c * P ^ m) (q r) =
        q (algebraMap k R c * AdjoinRoot.root (f ^ n) ^ m * r)
      rw [mul_apply_eq_comp, hq_pow m r, Module.algebraMap_end_apply, ← map_smul,
        Algebra.smul_def, mul_assoc]
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  constructor
  · intro hP
    have h0 := LinearMap.congr_fun hP (q 1)
    rw [LinearMap.zero_apply, hq_aeval p 1, mul_one, hq_zero] at h0
    exact h0
  · intro haev
    apply LinearMap.ext
    intro z
    obtain ⟨r, rfl⟩ := hq_surj z
    rw [LinearMap.zero_apply, hq_aeval p r, haev, zero_mul, map_zero]

theorem trivialMod_not_equiv_regMod :
    ¬ Nonempty (TrivialMod k G ≃ₗ[k[G]] RegMod k G) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [trivialMod_finrank, regMod_finrank k] at h
  omega

theorem trivialMod_not_equiv_mMod {n : ℕ} (hn : 1 ≤ n) :
    ¬ Nonempty (TrivialMod k G ≃ₗ[k[G]] MMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [trivialMod_finrank, mMod_finrank k hσ hτ hστ n] at h
  omega

theorem trivialMod_not_equiv_wMod {n : ℕ} (hn : 1 ≤ n) :
    ¬ Nonempty (TrivialMod k G ≃ₗ[k[G]] WMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [trivialMod_finrank, wMod_finrank k hσ hτ hστ n] at h
  omega

theorem trivialMod_not_equiv_ePolyMod {f : k[X]} (hf : f.Monic) (n : ℕ) :
    ¬ Nonempty (TrivialMod k G ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [trivialMod_finrank, ePolyMod_finrank k hσ hτ hστ hf n] at h
  omega

theorem trivialMod_not_equiv_eInfMod (n : ℕ) :
    ¬ Nonempty (TrivialMod k G ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [trivialMod_finrank, eInfMod_finrank k hσ hτ hστ n] at h
  omega

theorem regMod_not_equiv_mMod (n : ℕ) :
    ¬ Nonempty (RegMod k G ≃ₗ[k[G]] MMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [regMod_finrank k, mMod_finrank k hσ hτ hστ n] at h
  omega

theorem regMod_not_equiv_wMod (n : ℕ) :
    ¬ Nonempty (RegMod k G ≃ₗ[k[G]] WMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [regMod_finrank k, wMod_finrank k hσ hτ hστ n] at h
  omega

theorem regMod_not_equiv_ePolyMod (f : k[X]) (n : ℕ) :
    ¬ Nonempty (RegMod k G ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  rintro ⟨e⟩
  have h0 := ab_eq_zero_transport k e.symm (ePolyMod_ab_eq_zero k hσ hτ hστ f n) 1
  exact regMod_ab_ne_zero k G hσ hτ hστ h0

theorem regMod_not_equiv_eInfMod (n : ℕ) :
    ¬ Nonempty (RegMod k G ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h0 := ab_eq_zero_transport k e.symm (eInfMod_ab_eq_zero k hσ hτ hστ n) 1
  exact regMod_ab_ne_zero k G hσ hτ hστ h0

theorem mMod_not_equiv_mMod_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ Nonempty (MMod k hσ hτ hστ m ≃ₗ[k[G]] MMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [mMod_finrank, mMod_finrank] at h
  omega

theorem wMod_not_equiv_wMod_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ Nonempty (WMod k hσ hτ hστ m ≃ₗ[k[G]] WMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [wMod_finrank, wMod_finrank] at h
  omega

theorem mMod_not_equiv_wMod {m n : ℕ} (h1 : 1 ≤ m ∨ 1 ≤ n) :
    ¬ Nonempty (MMod k hσ hτ hστ m ≃ₗ[k[G]] WMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have hdim := (e.restrictScalars k).finrank_eq
  rw [mMod_finrank, wMod_finrank] at hdim
  have hmn : m = n := by omega
  subst hmn
  have hm : 1 ≤ m := h1.elim id id
  have hsoc := socle_finrank_eq_of_linearEquiv k (σ := σ) (τ := τ) e
  rw [mMod_socle_finrank, wMod_socle_finrank k hσ hτ hστ hm] at hsoc
  omega

theorem mMod_not_equiv_ePolyMod {f : k[X]} (hf : f.Monic) (m n : ℕ) :
    ¬ Nonempty (MMod k hσ hτ hστ m ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [mMod_finrank, ePolyMod_finrank k hσ hτ hστ hf n] at h
  omega

theorem mMod_not_equiv_eInfMod (m n : ℕ) :
    ¬ Nonempty (MMod k hσ hτ hστ m ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [mMod_finrank, eInfMod_finrank] at h
  omega

theorem wMod_not_equiv_ePolyMod {f : k[X]} (hf : f.Monic) (m n : ℕ) :
    ¬ Nonempty (WMod k hσ hτ hστ m ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [wMod_finrank, ePolyMod_finrank k hσ hτ hστ hf n] at h
  omega

theorem wMod_not_equiv_eInfMod (m n : ℕ) :
    ¬ Nonempty (WMod k hσ hτ hστ m ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [wMod_finrank, eInfMod_finrank] at h
  omega

theorem eInfMod_not_equiv_eInfMod_of_ne {m n : ℕ} (hne : m ≠ n) :
    ¬ Nonempty (EInfMod k hσ hτ hστ m ≃ₗ[k[G]] EInfMod k hσ hτ hστ n) := by
  rintro ⟨e⟩
  have h := (e.restrictScalars k).finrank_eq
  rw [eInfMod_finrank, eInfMod_finrank] at h
  omega

theorem eInfMod_not_equiv_ePolyMod {m : ℕ} (hm : 1 ≤ m) (f : k[X]) (n : ℕ) :
    ¬ Nonempty (EInfMod k hσ hτ hστ m ≃ₗ[k[G]] EPolyMod k hσ hτ hστ f n) := by
  rintro ⟨e⟩
  exact eInfMod_not_ker_a_le_ker_b k hσ hτ hστ hm
    (ker_a_le_ker_b_transport k e.symm (ePolyMod_ker_a_le_ker_b k hσ hτ hστ f n))

theorem ePolyMod_not_equiv_ePolyMod_of_ne {f g : k[X]}
    (hf : f.Monic) (hfi : Irreducible f) {m : ℕ} (hm : 1 ≤ m)
    (hg : g.Monic) (hgi : Irreducible g) {n : ℕ} (hn : 1 ≤ n)
    (hne : (f, m) ≠ (g, n)) :
    ¬ Nonempty (EPolyMod k hσ hτ hστ f m ≃ₗ[k[G]] EPolyMod k hσ hτ hστ g n) := by
  rintro ⟨e⟩
  have hdiv : ∀ p : k[X], f ^ m ∣ p ↔ g ^ n ∣ p := fun p ↦ by
    rw [← pencilQuotOp_aeval_eq_zero_iff_ePoly k hσ hτ hστ p,
      ← pencilQuotOp_aeval_eq_zero_iff_ePoly k hσ hτ hστ p]
    exact pencilQuotOp_conj k
      (ePolyMod_ker_a_eq_range_a k hσ hτ hστ f m) (ePolyMod_ab_eq_zero k hσ hτ hστ f m)
      (ePolyMod_ker_a_eq_range_a k hσ hτ hστ g n) (ePolyMod_ab_eq_zero k hσ hτ hστ g n) e p
  have hassoc : Associated (f ^ m) (g ^ n) :=
    associated_of_dvd_dvd ((hdiv (g ^ n)).mpr dvd_rfl) ((hdiv (f ^ m)).mp dvd_rfl)
  have hpow : f ^ m = g ^ n := Polynomial.eq_of_monic_of_associated (hf.pow m) (hg.pow n) hassoc
  have hfdvdg : f ∣ g := by
    have h1 : f ∣ g ^ n := (dvd_pow_self f (by omega : m ≠ 0)).trans hpow.dvd
    exact hfi.prime.dvd_of_dvd_pow h1
  have hgdvdf : g ∣ f := by
    have h1 : g ∣ f ^ m := (dvd_pow_self g (by omega : n ≠ 0)).trans hpow.symm.dvd
    exact hgi.prime.dvd_of_dvd_pow h1
  have hfgeq : f = g :=
    Polynomial.eq_of_monic_of_associated hf hg (associated_of_dvd_dvd hfdvdg hgdvdf)
  subst hfgeq
  have hdeg0 : 0 < f.natDegree := by
    by_contra h0
    have hle : f.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hle
    obtain ⟨c, rfl⟩ := hle
    have hc1 : c = 1 := Polynomial.leadingCoeff_C c ▸ hf
    subst hc1
    exact hfi.not_isUnit (by simp)
  have hdeq := congrArg Polynomial.natDegree hpow
  rw [hf.natDegree_pow, hf.natDegree_pow] at hdeq
  have hmneq : m = n := Nat.eq_of_mul_eq_mul_right hdeg0 hdeq
  exact hne (by simp [hmneq])

end Irredundancy

end Papers.arxiv_2507_11469
