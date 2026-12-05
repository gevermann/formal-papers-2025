module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
public import Papers.arxiv_2511_15113.IntegrableCalculus

/-!
# Automorphism-Twisted Bimodules, Integrable Calculi, and Dual-Basis Criteria

This module formalizes under standard Lean axioms left-automorphism-twisted bimodules
(`TwistedBimodule`), integrable differential calculi (`DifferentialCalculus.IntegrableData`,
`DifferentialCalculus.IsIntegrable`), automatic flatness of divergences on integrable calculi, and
the Brzeziński–Sitarz dual-basis projectivity and integrability criteria
(`projective_forms_right_of_dualBasis`, `projective_forms_left_of_dualBasis`,
`integrableData_of_dualBasis`, `isIntegrable_and_projective_of_dualBasis`).

## Main declarations

- `Papers.arxiv_2511_15113.TwistedBimodule`: left-automorphism twist `${}^\nu M` of a bimodule.
- `Papers.arxiv_2511_15113.DifferentialCalculus.IntegrableData`,
  `Papers.arxiv_2511_15113.DifferentialCalculus.IsIntegrable`: Hodge-type duality data between
  differential forms and twisted integral forms, canonical integrating volume form, and flatness.
- `Papers.arxiv_2511_15113.projective_forms_right_of_dualBasis`,
  `Papers.arxiv_2511_15113.projective_forms_left_of_dualBasis`,
  `Papers.arxiv_2511_15113.integrableData_of_dualBasis`,
  `Papers.arxiv_2511_15113.isIntegrable_and_projective_of_dualBasis`: dual-basis criteria for
  finitely generated projective forms and integrability.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`), Section 2.1 (lines 264–440):
  - Twisted bimodules and integrable differential calculi (lines 264–303): `TwistedBimodule`,
    `DifferentialCalculus.IntegrableData`, `DifferentialCalculus.IsIntegrable`.
  - Proposition 2.5 (Brzeziński–Sitarz Lemmas 2.6 and 2.7): `projective_forms_right_of_dualBasis`,
    `projective_forms_right_of_integrableData`, `integrableData_of_dualBasis`,
    `isIntegrable_and_projective_of_dualBasis`.
-/

public section

open MulOpposite

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
universe u v w

/-! ### 1. Automorphism-twisted bimodules -/

section TwistedBimodule

/-- Left-automorphism twist `${}^\nu M` of a module `M` along an algebra automorphism
`ν : A ≃ₐ[k] A`, retaining the underlying carrier and right `A`-action while twisting the left
`A`-action via `a • x = ν a • x` under standard Lean axioms. -/
structure TwistedBimodule {k : Type u} {A : Type v} [CommSemiring k] [Semiring A] [Algebra k A]
    (ν : A ≃ₐ[k] A) (M : Type w) : Type w where
  /-- Underlying element of `M`. -/
  val : M

namespace TwistedBimodule

variable {k : Type u} {A : Type v} [CommSemiring k] [Semiring A] [Algebra k A]
  {ν : A ≃ₐ[k] A} {M : Type w}

@[ext] theorem ext {x y : TwistedBimodule ν M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance instSubsingleton [Subsingleton M] : Subsingleton (TwistedBimodule ν M) :=
  ⟨fun x y ↦ ext (Subsingleton.elim x.val y.val)⟩

section AddCommGroup
variable [AddCommGroup M]

instance instAddCommGroup : AddCommGroup (TwistedBimodule ν M) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _); add_comm _ _ := ext (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

@[simp] theorem zero_val : (0 : TwistedBimodule ν M).val = 0 := by rfl
@[simp] theorem add_val (x y : TwistedBimodule ν M) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : TwistedBimodule ν M) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : TwistedBimodule ν M) : (x - y).val = x.val - y.val := by rfl

@[simp] theorem sum_val {ι : Type*} (s : Finset ι) (f : ι → TwistedBimodule ν M) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi hs => rw [Finset.sum_insert hi, add_val, hs, Finset.sum_insert hi]

instance instModuleLeft [Module A M] : Module A (TwistedBimodule ν M) where
  smul a x := ⟨ν a • x.val⟩
  one_smul x := ext <| by change ν 1 • x.val = x.val; rw [map_one, one_smul]
  mul_smul a b x := ext <| by change ν (a * b) • x.val = ν a • (ν b • x.val); rw [map_mul, mul_smul]
  smul_zero a := ext (smul_zero (ν a)); smul_add a x y := ext (smul_add (ν a) x.val y.val)
  add_smul a b x := ext <| by
    change ν (a + b) • x.val = ν a • x.val + ν b • x.val; rw [map_add, add_smul]
  zero_smul x := ext <| by change ν 0 • x.val = 0; rw [map_zero, zero_smul]

@[simp] theorem smul_left_val [Module A M] (a : A) (x : TwistedBimodule ν M) :
    (a • x).val = ν a • x.val := by rfl

instance instModuleRight [Module Aᵐᵒᵖ M] : Module Aᵐᵒᵖ (TwistedBimodule ν M) where
  smul b x := ⟨b • x.val⟩; one_smul x := ext (one_smul Aᵐᵒᵖ x.val)
  mul_smul b₁ b₂ x := ext (mul_smul b₁ b₂ x.val); smul_zero b := ext (smul_zero b)
  smul_add b x y := ext (smul_add b x.val y.val); add_smul b₁ b₂ x := ext (add_smul b₁ b₂ x.val)
  zero_smul x := ext (zero_smul Aᵐᵒᵖ x.val)

@[simp] theorem smul_right_val [Module Aᵐᵒᵖ M] (b : A) (x : TwistedBimodule ν M) :
    (op b • x).val = op b • x.val := by rfl

/-- Base `k`-module structure on `TwistedBimodule ν M` pulled back along `algebraMap k A` for
diamond-free agreement with `instModuleLeft` at `A = k`. -/
instance instModuleBase [Module A M] : Module k (TwistedBimodule ν M) :=
  Module.compHom (TwistedBimodule ν M) (algebraMap k A)

@[simp] theorem smul_base_val [Module k M] [Module A M] [IsScalarTower k A M]
    (c : k) (x : TwistedBimodule ν M) : (c • x).val = c • x.val := by
  change ν (algebraMap k A c) • x.val = c • x.val; rw [ν.commutes, algebraMap_smul]

instance instIsScalarTowerLeft [Module A M] : IsScalarTower k A (TwistedBimodule ν M) :=
  ⟨fun c a x ↦ by change (c • a) • x = algebraMap k A c • (a • x); rw [Algebra.smul_def, mul_smul]⟩

instance instIsScalarTowerRight [Module k M] [Module A M] [IsScalarTower k A M]
    [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M] : IsScalarTower k Aᵐᵒᵖ (TwistedBimodule ν M) :=
  ⟨fun c b x ↦ ext <| by
    rw [smul_base_val]; change (c • b) • x.val = c • (b • x.val); exact smul_assoc c b x.val⟩

instance instSMulCommClassBimodule [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    SMulCommClass A Aᵐᵒᵖ (TwistedBimodule ν M) :=
  ⟨fun a b x ↦ ext (smul_comm (ν a) b x.val)⟩

instance instSMulCommClassBaseLeft [Module A M] : SMulCommClass k A (TwistedBimodule ν M) :=
  ⟨fun c a x ↦ by
    change algebraMap k A c • (a • x) = a • (algebraMap k A c • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]⟩

instance instSMulCommClassBaseRight [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] :
    SMulCommClass k Aᵐᵒᵖ (TwistedBimodule ν M) :=
  ⟨fun c b x ↦ smul_comm (algebraMap k A c) b x⟩

end AddCommGroup
end TwistedBimodule
end TwistedBimodule

/-! ### 2. Integrable differential calculi and integrating volume forms -/

namespace DifferentialCalculus

section Integrable
variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]

@[simp] private lemma integralForms_mk_apply {C : DifferentialCalculus k A} {m : ℕ}
    (f : C.Forms m →ₗ[Aᵐᵒᵖ] A) (ω : C.Forms m) : (⟨f⟩ : C.IntegralForms m) ω = f ω := rfl

private lemma integralForms_subsingleton (C : DifferentialCalculus k A) {m : ℕ}
    [Subsingleton (C.Forms m)] : Subsingleton (C.IntegralForms m) :=
  ⟨fun _ _ ↦ IntegralForms.ext fun ω ↦ by rw [Subsingleton.elim ω 0]; simp⟩

private lemma integralFormsCast_trans (C : DifferentialCalculus k A) {l m n : ℕ}
    (h₁ : l = m) (h₂ : m = n) (ϕ : C.IntegralForms l) :
    C.integralFormsCast h₂ (C.integralFormsCast h₁ ϕ) = C.integralFormsCast (h₁.trans h₂) ϕ := by
  subst h₁; subst h₂; simp

private lemma integralFormsCast_extend (C : DifferentialCalculus k A) (nabla : C.Divergence)
    {m m' : ℕ} (hm : m = m') (ϕ : C.IntegralForms (m + 1)) :
    C.integralFormsCast hm (nabla.extend m ϕ) =
      nabla.extend m' (C.integralFormsCast (congrArg (· + 1) hm) ϕ) := by
  subst hm; simp

private lemma smul_unitIntegralForm_eq_op_smul (C : DifferentialCalculus k A) (a : A) :
    a • C.unitIntegralForm = op a • C.unitIntegralForm := by
  ext ω; rw [IntegralForms.smul_left_apply, IntegralForms.smul_right_apply]
  have hω : ω = C.formsZeroEquiv (C.formsZeroEquiv.symm ω) :=
    (C.formsZeroEquiv.apply_symm_apply ω).symm
  conv_rhs => rw [hω, ← C.formsZeroEquiv_smul_left, C.unitIntegralForm_formsZeroEquiv]
  conv_lhs => rw [hω, C.unitIntegralForm_formsZeroEquiv]

/-- Bundled integrability data on a differential calculus `C` in dimension `n`: a divergence
`nabla`, an algebra automorphism `ν : A ≃ₐ[k] A`, and `A`-bimodule isomorphisms
`Θ_{k'} : Ω^{k'}(A) ≃ {}^\nu ℐ_{n - k'} A` for `0 ≤ k' ≤ n` intertwining `d` with `nabla` under
standard Lean axioms. -/
structure IntegrableData (C : DifferentialCalculus k A) (n : ℕ) where
  /-- Underlying divergence on `1`-integral forms. -/
  nabla : C.Divergence
  /-- Twisting `k`-algebra automorphism `ν` on `A`. -/
  ν : A ≃ₐ[k] A
  /-- Hodge-type `A`-bimodule duality isomorphisms in degrees `0 ≤ k' ≤ n`. -/
  Θ : ∀ k' : ℕ, k' ≤ n →
    BimoduleEquiv k A (C.Forms k') (TwistedBimodule ν (C.IntegralForms (n - k')))
  /-- Commutativity of `Θ` with the exterior differential `d` and extended divergence `nabla`. -/
  comm : ∀ (k' : ℕ) (hk : k' + 1 ≤ n) (η : C.Forms k'),
    (Θ (k' + 1) hk (C.diff k' η)).val =
      nabla.extend (n - (k' + 1))
        (C.integralFormsCast (by omega) (Θ k' (Nat.le_of_succ_le hk) η).val)

namespace IntegrableData
variable {C : DifferentialCalculus k A} {n : ℕ}

/-- Compatibility of `D.Θ` with degree-equality casts on forms and integral forms. -/
theorem Θ_formsCast (D : C.IntegrableData n) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (h : k₁ = k₂) (η : C.Forms k₁) :
    (D.Θ k₂ hk₂ (C.formsCast h η)).val =
      C.integralFormsCast (congrArg (n - ·) h) (D.Θ k₁ hk₁ η).val := by subst h; simp

/-- The divergence underlying an integrable `n`-dimensional differential calculus is
automatically flat (`nabla ∘ nabla₁ = 0`), so `(ℐ A, nabla)` forms a chain complex. -/
theorem isFlat (D : C.IntegrableData n) (hdim : C.HasDimension n) : D.nabla.IsFlat := by
  rw [Divergence.isFlat_iff]; ext ψ; simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases lt_or_ge n 2 with hn | hn
  · have : Subsingleton (C.Forms 2) := (C.hasDimension_iff.mp hdim).2 2 hn
    have : Subsingleton (C.IntegralForms 2) := C.integralForms_subsingleton
    rw [Subsingleton.elim ψ 0, map_zero, map_zero]
  · let k' : ℕ := n - 2
    let η : C.Forms k' := (D.Θ k' (by omega)).symm ⟨C.integralFormsCast (by omega) ψ⟩
    have hc1 := D.comm k' (by omega) η
    rw [show (D.Θ k' (by omega) η).val = C.integralFormsCast (by omega : 2 = n - k') ψ by simp [η],
      C.integralFormsCast_trans,
      (C.integralFormsCast_extend D.nabla (by omega : 1 = n - (k' + 1)) ψ).symm] at hc1
    have hc2 := D.comm (k' + 1) (by omega) (C.diff k' η)
    rw [C.diff_diff, map_zero, TwistedBimodule.zero_val, hc1, C.integralFormsCast_trans,
      (C.integralFormsCast_extend D.nabla (by omega : 0 = n - (k' + 1 + 1))
        (D.nabla.extend 1 ψ)).symm] at hc2
    have heval := congrArg (fun ϕ : C.IntegralForms (n - (k' + 1 + 1)) ↦
      ϕ (C.formsCast (by omega : 0 = n - (k' + 1 + 1)) (C.formsZeroEquiv 1))) hc2.symm
    rwa [IntegralForms.zero_apply, C.integralFormsCast_apply, C.formsCast_formsCast,
      C.formsCast_rfl, Divergence.extend_zero_formsZeroEquiv_one] at heval

/-- Rightmost-square commutativity identity (`1 ≤ n`) equating evaluation of `Θ_n (d η)` at `1`
with `nabla (Θ_{n - 1} η)`. -/
theorem comm_top (D : C.IntegrableData n) (hn : 1 ≤ n) (η : C.Forms (n - 1)) :
    (D.Θ n le_rfl (C.formsCast (Nat.sub_add_cancel hn) (C.diff (n - 1) η))).val
        (C.formsCast (Nat.sub_self n).symm (C.formsZeroEquiv 1)) =
      D.nabla (C.integralFormsCast (Nat.sub_sub_self hn)
        (D.Θ (n - 1) (Nat.sub_le n 1) η).val) := by
  let ϕ₁ : C.IntegralForms 1 :=
    C.integralFormsCast (Nat.sub_sub_self hn) (D.Θ (n - 1) (Nat.sub_le n 1) η).val
  rw [D.Θ_formsCast (by omega) le_rfl (Nat.sub_add_cancel hn), D.comm (n - 1) (by omega) η,
    show C.integralFormsCast (by omega : n - (n - 1) = n - (n - 1 + 1) + 1)
        (D.Θ (n - 1) (Nat.sub_le n 1) η).val =
      C.integralFormsCast (by omega : 1 = n - (n - 1 + 1) + 1) ϕ₁ by
      simp [ϕ₁, C.integralFormsCast_trans],
    (C.integralFormsCast_extend D.nabla (by omega : 0 = n - (n - 1 + 1)) ϕ₁).symm,
    C.integralFormsCast_trans, C.integralFormsCast_apply, C.formsCast_formsCast, C.formsCast_rfl,
    Divergence.extend_zero_formsZeroEquiv_one]

/-- Canonical integrating volume form `ω = Θ_n⁻¹(1) ∈ Ωⁿ(A)` associated with `D`. -/
noncomputable def integratingVolumeForm (D : C.IntegrableData n) : C.Forms n :=
  (D.Θ n le_rfl).symm ⟨C.integralFormsCast (Nat.sub_self n).symm C.unitIntegralForm⟩

@[simp] theorem Θ_integratingVolumeForm (D : C.IntegrableData n) :
    D.Θ n le_rfl D.integratingVolumeForm =
      ⟨C.integralFormsCast (Nat.sub_self n).symm C.unitIntegralForm⟩ :=
  (D.Θ n le_rfl).apply_symm_apply _

/-- The integrating form `D.integratingVolumeForm` of any integrability datum `D` is a volume
form on `C`. -/
theorem isVolumeForm_integratingVolumeForm (D : C.IntegrableData n) :
    C.IsVolumeForm D.integratingVolumeForm := by
  rw [C.isVolumeForm_iff]
  let u : TwistedBimodule D.ν (C.IntegralForms (n - n)) :=
    ⟨C.integralFormsCast (Nat.sub_self n).symm C.unitIntegralForm⟩
  have hRightU : Function.Bijective (fun a : A ↦ op a • u) := by
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
    · have hval := congrArg (fun z : TwistedBimodule D.ν (C.IntegralForms (n - n)) ↦
        z.val (C.formsCast (Nat.sub_self n).symm (C.formsZeroEquiv 1))) hab
      rw [TwistedBimodule.smul_right_val, TwistedBimodule.smul_right_val,
        ← C.integralFormsCast_smul_right, ← C.integralFormsCast_smul_right,
        ← C.smul_unitIntegralForm_eq_op_smul, ← C.smul_unitIntegralForm_eq_op_smul] at hval
      simpa [u] using hval
    · let a : A := C.integralFormsZeroEquiv (C.integralFormsCast (Nat.sub_self n) x.val)
      refine ⟨a, TwistedBimodule.ext ?_⟩
      rw [TwistedBimodule.smul_right_val, ← C.integralFormsCast_smul_right,
        ← C.smul_unitIntegralForm_eq_op_smul, ← C.integralFormsZeroEquiv_symm_apply a]
      dsimp only [a]; rw [LinearEquiv.symm_apply_apply, C.integralFormsCast_trans,
        C.integralFormsCast_rfl]
  have hLeftU : Function.Bijective (fun a : A ↦ a • u) := by
    rw [show (fun a : A ↦ a • u) = (fun b : A ↦ op b • u) ∘ D.ν from funext fun a ↦
      TwistedBimodule.ext <| by
        rw [TwistedBimodule.smul_left_val, Function.comp_apply, TwistedBimodule.smul_right_val,
          ← C.integralFormsCast_smul_left, ← C.integralFormsCast_smul_right,
          C.smul_unitIntegralForm_eq_op_smul]]
    exact hRightU.comp D.ν.bijective
  rw [show (fun a : A ↦ op a • D.integratingVolumeForm) =
        (D.Θ n le_rfl).symm ∘ (fun a : A ↦ op a • u)
      from funext fun a ↦ by simp [integratingVolumeForm, u],
    show (fun a : A ↦ a • D.integratingVolumeForm) = (D.Θ n le_rfl).symm ∘ (fun a : A ↦ a • u)
      from funext fun a ↦ by simp [integratingVolumeForm, u]]
  exact ⟨(EquivLike.bijective (D.Θ n le_rfl).symm).comp hRightU,
    (EquivLike.bijective (D.Θ n le_rfl).symm).comp hLeftU⟩

/-- Evaluation of `D.Θ n` at `1` recovers the right volume projection `π_ω` of
`D.integratingVolumeForm`. -/
theorem Θ_top_apply_one (D : C.IntegrableData n) (η : C.Forms n) :
    (D.Θ n le_rfl η).val (C.formsCast (Nat.sub_self n).symm (C.formsZeroEquiv 1)) =
      C.volumeRightProj D.isVolumeForm_integratingVolumeForm η := by
  conv_lhs => rw [← C.op_volumeRightProj_smul D.isVolumeForm_integratingVolumeForm η]
  rw [BimoduleEquiv.map_smul_right, Θ_integratingVolumeForm, TwistedBimodule.smul_right_val,
    ← C.integralFormsCast_smul_right, ← C.smul_unitIntegralForm_eq_op_smul]; simp

/-- The Nakayama volume automorphism `ν_ω` of `D.integratingVolumeForm` equals `D.ν`. -/
@[simp] theorem volumeAut_integratingVolumeForm (D : C.IntegrableData n) :
    C.volumeAut D.isVolumeForm_integratingVolumeForm = D.ν := by
  ext a; refine C.volumeAut_eq_of_smul_eq D.isVolumeForm_integratingVolumeForm ?_
  apply (EquivLike.bijective (D.Θ n le_rfl)).1
  rw [BimoduleEquiv.map_smul_left, BimoduleEquiv.map_smul_right, Θ_integratingVolumeForm]
  exact TwistedBimodule.ext <| by
    rw [TwistedBimodule.smul_left_val, TwistedBimodule.smul_right_val,
      ← C.integralFormsCast_smul_left, ← C.integralFormsCast_smul_right,
      C.smul_unitIntegralForm_eq_op_smul]

end IntegrableData

/-- An `n`-dimensional differential calculus `C` is integrable if it admits bundled
`IntegrableData` in degree `n`. -/
def IsIntegrable (C : DifferentialCalculus k A) (n : ℕ) : Prop := Nonempty (C.IntegrableData n)

theorem isIntegrable_def (C : DifferentialCalculus k A) (n : ℕ) :
    C.IsIntegrable n = Nonempty (C.IntegrableData n) := by rfl

@[simp, grind =] theorem isIntegrable_iff {C : DifferentialCalculus k A} {n : ℕ} :
    C.IsIntegrable n ↔ Nonempty (C.IntegrableData n) := by rfl

end Integrable
end DifferentialCalculus

/-! ### 3. Dual-basis criteria for projectivity and integrability -/

section DualBasis

open DifferentialCalculus

variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]

private def opSelfLinearEquiv (R : Type*) [Semiring R] : Rᵐᵒᵖ ≃ₗ[Rᵐᵒᵖ] R :=
  { toFun := MulOpposite.unop, invFun := op, left_inv := op_unop, right_inv := unop_op,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma finite_and_projective_of_subsingleton (R : Type*) {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Subsingleton M] :
    Module.Finite R M ∧ Module.Projective R M :=
  ⟨inferInstance, Module.Projective.of_split (0 : M →ₗ[R] Fin 0 → R)
    (0 : (Fin 0 → R) →ₗ[R] M) (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

/-- **Right dual-basis projectivity criterion**: if `ω` is a volume form in degree `n` and `Ω^{k'}`
(`k' ≤ n`) admits finite dual families `ωFam : ι → Ω^{k'}` and `ωBarFam : ι → Ω^{n - k'}`
recovering every `ω' ∈ Ω^{k'}` via `ω' = ∑ i, ωFam i · π_ω(ωBarFam i ∧ ω')`, then `Ω^{k'}` is a
finitely generated projective right `A`-module under standard Lean axioms. -/
theorem projective_forms_right_of_dualBasis (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) {ι : Type*} [Fintype ι]
    (ωFam : ι → C.Forms k') (ωBarFam : ι → C.Forms (n - k'))
    (hdual : ∀ ω' : C.Forms k', ω' = ∑ i, op (C.volumeRightProj hω
      (C.formsCast (Nat.sub_add_cancel hk) (C.wedge (ωBarFam i) ω'))) • ωFam i) :
    Module.Finite Aᵐᵒᵖ (C.Forms k') ∧ Module.Projective Aᵐᵒᵖ (C.Forms k') := by
  classical
  let iMap : C.Forms k' →ₗ[Aᵐᵒᵖ] ι → Aᵐᵒᵖ :=
    { toFun := fun ω' i ↦ op (C.volumeRightProj hω
        (C.formsCast (Nat.sub_add_cancel hk) (C.wedge (ωBarFam i) ω')))
      map_add' := fun _ _ ↦ funext fun i ↦ by rw [C.wedge_add_right, map_add, map_add, op_add]; rfl
      map_smul' := fun r ω' ↦ funext fun i ↦ by
        induction r using MulOpposite.rec' with
        | h c =>
          rw [RingHom.id_apply, Pi.smul_apply, C.wedge_op_smul, C.formsCast_smul_right,
            LinearEquiv.map_smul]; change op (C.volumeRightProj hω _ * c) = _; rw [op_mul]; rfl }
  let sMap : (ι → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] C.Forms k' :=
    { toFun := fun f ↦ ∑ i, f i • ωFam i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hsplit : sMap.comp iMap = LinearMap.id := LinearMap.ext fun ω' ↦ (hdual ω').symm
  have : Module.Projective Aᵐᵒᵖ (ι → Aᵐᵒᵖ) :=
    Module.Projective.of_basis (Module.Basis.ofEquivFun (LinearEquiv.refl Aᵐᵒᵖ (ι → Aᵐᵒᵖ)))
  exact ⟨Module.Finite.of_surjective sMap
      (Function.RightInverse.surjective (fun ω' ↦ LinearMap.congr_fun hsplit ω')),
    Module.Projective.of_split iMap sMap hsplit⟩

/-- Right dual-basis projectivity specialized to an integrability datum `D` and its canonical
integrating volume form `D.integratingVolumeForm`. -/
theorem projective_forms_right_of_integrableData {C : DifferentialCalculus k A} {n k' : ℕ}
    (D : C.IntegrableData n) (hk : k' ≤ n) {ι : Type*} [Fintype ι]
    (ωFam : ι → C.Forms k') (ωBarFam : ι → C.Forms (n - k'))
    (hdual : ∀ ω' : C.Forms k',
      ω' = ∑ i, op (C.volumeRightProj D.isVolumeForm_integratingVolumeForm
        (C.formsCast (Nat.sub_add_cancel hk) (C.wedge (ωBarFam i) ω'))) • ωFam i) :
    Module.Finite Aᵐᵒᵖ (C.Forms k') ∧ Module.Projective Aᵐᵒᵖ (C.Forms k') :=
  projective_forms_right_of_dualBasis C hk D.isVolumeForm_integratingVolumeForm ωFam ωBarFam hdual

/-- Left dual-basis projectivity criterion for `Ω^{k'}` with respect to a volume form `ω`. -/
theorem projective_forms_left_of_dualBasis (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) {ι : Type*} [Fintype ι]
    (uFam : ι → C.Forms (n - k')) (vFam : ι → C.Forms k')
    (hdual : ∀ ω' : C.Forms k', ω' = ∑ j, ((C.volumeAut hω).symm
      (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk) (C.wedge ω' (uFam j))))) •
        vFam j) :
    Module.Finite A (C.Forms k') ∧ Module.Projective A (C.Forms k') := by
  classical
  let iMap : C.Forms k' →ₗ[A] ι → A :=
    { toFun := fun ω' j ↦ (C.volumeAut hω).symm
        (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk) (C.wedge ω' (uFam j))))
      map_add' := fun _ _ ↦ funext fun j ↦ by
        rw [C.wedge_add_left, map_add, map_add, map_add, Pi.add_apply]
      map_smul' := fun a ω' ↦ funext fun j ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, C.smul_wedge, C.formsCast_smul_left,
          C.volumeRightProj_smul_left, map_mul, AlgEquiv.symm_apply_apply] }
  let sMap : (ι → A) →ₗ[A] C.Forms k' :=
    { toFun := fun f ↦ ∑ j, f j • vFam j
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hsplit : sMap.comp iMap = LinearMap.id := LinearMap.ext fun ω' ↦ (hdual ω').symm
  have : Module.Projective A (ι → A) :=
    Module.Projective.of_basis (Module.Basis.ofEquivFun (LinearEquiv.refl A (ι → A)))
  exact ⟨Module.Finite.of_surjective sMap
      (Function.RightInverse.surjective (fun ω' ↦ LinearMap.congr_fun hsplit ω')),
    Module.Projective.of_split iMap sMap hsplit⟩

private noncomputable def leftWedgeIntegralForm (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) (η : C.Forms k') :
    C.IntegralForms (n - k') where
  toRightLinearMap :=
    { toFun := fun ξ ↦ C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk) (C.wedge η ξ))
      map_add' := fun _ _ ↦ by rw [C.wedge_add_right, map_add, map_add]
      map_smul' := fun r _ ↦ by
        induction r using MulOpposite.rec' with
        | h _ => rw [RingHom.id_apply, C.wedge_op_smul, C.formsCast_smul_right,
            LinearEquiv.map_smul] }

@[simp] private lemma leftWedgeIntegralForm_apply (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) (η : C.Forms k')
    (ξ : C.Forms (n - k')) :
    leftWedgeIntegralForm C hk hω η ξ =
      C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk) (C.wedge η ξ)) := by rfl

private lemma leftWedgeIntegralForm_sum (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) {J : Type*} (s : Finset J)
    (a : J → A) (f : J → C.Forms k') (ξ : C.Forms (n - k')) :
    leftWedgeIntegralForm C hk hω (∑ j ∈ s, a j • f j) ξ =
      ∑ j ∈ s, C.volumeAut hω (a j) * leftWedgeIntegralForm C hk hω (f j) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]; simp only [leftWedgeIntegralForm_apply] at ih ⊢
    rw [C.wedge_add_left, map_add, map_add, C.smul_wedge, C.formsCast_smul_left,
      C.volumeRightProj_smul_left, ih, Finset.sum_insert hj]

private noncomputable def signedLeftWedgeLinearMap (C : DifferentialCalculus k A) {n k' : ℕ}
    (hk : k' ≤ n) {ω : C.Forms n} (hω : C.IsVolumeForm ω) :
    C.Forms k' →ₗ[k] TwistedBimodule (C.volumeAut hω) (C.IntegralForms (n - k')) where
  toFun η := ⟨(-1 : k) ^ ((n - 1) * (n - k')) • leftWedgeIntegralForm C hk hω η⟩
  map_add' _ _ := TwistedBimodule.ext <| IntegralForms.ext fun _ ↦ by
    simp [C.wedge_add_left, smul_add]
  map_smul' c _ := TwistedBimodule.ext <| IntegralForms.ext fun _ ↦ by
    rw [RingHom.id_apply, TwistedBimodule.smul_base_val]
    simp [C.smul_base_wedge, C.volumeRightProj_smul_base, smul_comm ((-1 : k) ^ _) c]

section DualBasisFamily

variable {C : DifferentialCalculus k A} {n : ℕ} {ω : C.Forms n} (hω : C.IsVolumeForm ω)
  {ι : ℕ → Type*} [∀ m, Fintype (ι m)]
  (ωFam : ∀ m, ι m → C.Forms m) (ωBarFam : ∀ m, ι m → C.Forms (n - m))

private abbrev HasRightDualBasis : Prop :=
  ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ i : ι k',
    op (C.volumeRightProj hω (C.formsCast (Nat.sub_add_cancel hk.le)
      (C.wedge (ωBarFam k' i) ω'))) • ωFam k' i

private abbrev HasLeftDualBasis : Prop :=
  ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ j : ι (n - k'),
    ((C.volumeAut hω).symm (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk.le)
      (C.wedge ω' (ωFam (n - k') j))))) • C.formsCast (Nat.sub_sub_self hk.le)
        (ωBarFam (n - k') j)

private noncomputable def signedLeftWedgeEquiv
    (hRight : HasRightDualBasis hω ωFam ωBarFam) (hLeft : HasLeftDualBasis hω ωFam ωBarFam)
    (k' : ℕ) (hk : k' ≤ n) :
    BimoduleEquiv k A (C.Forms k')
      (TwistedBimodule (C.volumeAut hω) (C.IntegralForms (n - k'))) := by
  let s : k := (-1 : k) ^ ((n - 1) * (n - k'))
  have hs2 : s * s = 1 := by dsimp only [s]; rw [← pow_add, ← two_mul, pow_mul]; simp
  have hbijBase : Function.Bijective (leftWedgeIntegralForm C hk hω) := by
    rcases eq_zero_or_pos k' with rfl | hk1
    · let inv0 : C.IntegralForms n → C.Forms 0 :=
        fun ϕ ↦ C.formsZeroEquiv ((C.volumeAut hω).symm (ϕ ω))
      refine Function.bijective_iff_has_inverse.mpr ⟨inv0, fun η ↦ ?_, fun ϕ ↦ ?_⟩
      · have hw : C.formsCast (Nat.add_sub_of_le hk) (C.wedge η ω) =
            (C.formsZeroEquiv.symm η) • ω := Forms.ext (by simp)
        dsimp only [inv0]; rw [leftWedgeIntegralForm_apply, hw, C.volumeRightProj_smul_left,
          C.volumeRightProj_self, mul_one, AlgEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      · ext ξ
        have hw : C.formsCast (Nat.add_sub_of_le hk) (C.wedge (inv0 ϕ) ξ) =
            ((C.volumeAut hω).symm (ϕ ω)) • ξ := Forms.ext (by simp [inv0])
        conv_rhs => rw [← C.op_volumeRightProj_smul hω ξ, IntegralForms.map_op_smul]
        rw [leftWedgeIntegralForm_apply, hw, C.volumeRightProj_smul_left, AlgEquiv.apply_symm_apply]
    · rcases eq_or_lt_of_le hk with rfl | hkn
      · let e1 : C.Forms (k' - k') := C.formsCast (Nat.sub_self k').symm (C.formsZeroEquiv 1)
        let invTop : C.IntegralForms (k' - k') → C.Forms k' := fun ϕ ↦ op (ϕ e1) • ω
        refine Function.bijective_iff_has_inverse.mpr ⟨invTop, fun η ↦ ?_, fun ϕ ↦ ?_⟩
        · have hw : C.formsCast (Nat.add_sub_of_le hk) (C.wedge η e1) = η :=
            Forms.ext (by simp [e1])
          dsimp only [invTop]; rw [leftWedgeIntegralForm_apply, hw, C.op_volumeRightProj_smul]
        · ext ξ
          let b : A := C.formsZeroEquiv.symm (C.formsCast (Nat.sub_self k') ξ)
          have hξ : ξ = op b • e1 := Forms.ext (by simp [e1, b])
          have hw : C.formsCast (Nat.add_sub_of_le hk) (C.wedge (invTop ϕ) ξ) =
              op (ϕ e1 * b) • ω := Forms.ext <| by
            dsimp only [invTop, b]
            rw [C.formsCast_val, C.wedge_val, Forms.smul_right_val, Forms.smul_right_val,
              map_mul C.ι, C.ι_formsZeroEquiv_symm, C.formsCast_val, mul_assoc]
          conv_rhs => rw [hξ, IntegralForms.map_op_smul]
          rw [leftWedgeIntegralForm_apply, hw, C.volumeRightProj_op_smul]
      · let invMid : C.IntegralForms (n - k') → C.Forms k' := fun ϕ ↦
          ∑ j : ι (n - k'), ((C.volumeAut hω).symm (ϕ (ωFam (n - k') j))) •
            C.formsCast (Nat.sub_sub_self hkn.le) (ωBarFam (n - k') j)
        refine Function.bijective_iff_has_inverse.mpr ⟨invMid, fun η ↦ (hLeft k' hk1 hkn η).symm,
          fun ϕ ↦ ?_⟩
        ext ξ; rw [leftWedgeIntegralForm_sum]
        conv_rhs => rw [hRight (n - k') (by omega) (by omega) ξ, IntegralForms.map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [AlgEquiv.apply_symm_apply, IntegralForms.map_op_smul, leftWedgeIntegralForm_apply]
        exact congrArg (ϕ (ωFam (n - k') j) * ·)
          (congrArg (C.volumeRightProj hω) (Forms.ext (by simp)))
  have hbij : Function.Bijective (signedLeftWedgeLinearMap C hk hω) := by
    refine ⟨fun η₁ η₂ h ↦ hbijBase.1 ?_, fun y ↦ ?_⟩
    · have hval := congrArg (fun z : TwistedBimodule _ _ ↦ s • z.val) h
      simpa [signedLeftWedgeLinearMap, s, ← mul_smul, hs2] using hval
    · obtain ⟨η, hη⟩ := hbijBase.2 (s • y.val)
      exact ⟨η, TwistedBimodule.ext <| by
        change s • leftWedgeIntegralForm C hk hω η = y.val; rw [hη, ← mul_smul, hs2, one_smul]⟩
  exact
    { toLinearEquiv := LinearEquiv.ofBijective (signedLeftWedgeLinearMap C hk hω) hbij
      map_smul_left' := fun a η ↦ TwistedBimodule.ext <| IntegralForms.ext fun _ ↦ by
        rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
          TwistedBimodule.smul_left_val]
        simp only [signedLeftWedgeLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
          IntegralForms.smul_base_apply, IntegralForms.smul_left_apply, leftWedgeIntegralForm_apply,
          C.smul_wedge, C.formsCast_smul_left, C.volumeRightProj_smul_left]
        exact (mul_smul_comm _ _ _).symm
      map_smul_right' := fun b η ↦ TwistedBimodule.ext <| IntegralForms.ext fun _ ↦ by
        rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
          TwistedBimodule.smul_right_val]
        simp [signedLeftWedgeLinearMap, C.op_smul_wedge] }

@[simp] private lemma signedLeftWedgeEquiv_val
    (hRight : HasRightDualBasis hω ωFam ωBarFam) (hLeft : HasLeftDualBasis hω ωFam ωBarFam)
    (k' : ℕ) (hk : k' ≤ n) (η : C.Forms k') :
    (signedLeftWedgeEquiv hω ωFam ωBarFam hRight hLeft k' hk η).val =
      (-1 : k) ^ ((n - 1) * (n - k')) • leftWedgeIntegralForm C hk hω η := by rfl

/-- **Dual-basis integrability construction**: given an `n`-dimensional differential calculus `C`
with volume form `ω` and dual families `(ωFam, ωBarFam)` in intermediate degrees `1 ≤ k' < n`,
constructs canonical `C.IntegrableData n` with twisting automorphism `C.volumeAut hω` and
integrating volume form `ω` under standard Lean axioms. -/
noncomputable def integrableData_of_dualBasis (hdim : C.HasDimension n)
    (hRight : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ i : ι k',
      op (C.volumeRightProj hω (C.formsCast (Nat.sub_add_cancel hk.le)
        (C.wedge (ωBarFam k' i) ω'))) • ωFam k' i)
    (hLeft : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ j : ι (n - k'),
      ((C.volumeAut hω).symm (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk.le)
        (C.wedge ω' (ωFam (n - k') j))))) • C.formsCast (Nat.sub_sub_self hk.le)
          (ωBarFam (n - k') j)) :
    C.IntegrableData n :=
  let Θ := signedLeftWedgeEquiv hω ωFam ωBarFam hRight hLeft
  let pre (hn : n ≠ 0) : C.IntegralForms 1 →ₗ[k] C.Forms (n - 1) :=
    { toFun := fun ϕ ↦ (Θ (n - 1) (by omega)).symm ⟨C.integralFormsCast (by omega) ϕ⟩
      map_add' := fun ϕ ψ ↦ by
        rw [show (⟨C.integralFormsCast (by omega) (ϕ + ψ)⟩ :
              TwistedBimodule (C.volumeAut hω) (C.IntegralForms (n - (n - 1)))) =
            ⟨C.integralFormsCast (by omega) ϕ⟩ + ⟨C.integralFormsCast (by omega) ψ⟩ from
          TwistedBimodule.ext (map_add _ ϕ ψ), map_add]
      map_smul' := fun c ϕ ↦ by
        rw [RingHom.id_apply, show (⟨C.integralFormsCast (by omega) (c • ϕ)⟩ :
              TwistedBimodule (C.volumeAut hω) (C.IntegralForms (n - (n - 1)))) =
            c • ⟨C.integralFormsCast (by omega) ϕ⟩ from
          TwistedBimodule.ext (by rw [TwistedBimodule.smul_base_val, LinearEquiv.map_smul]),
          map_smul] }
  let nablaPos (hn : n ≠ 0) : C.Divergence :=
    { toLinearMap :=
        { toFun := fun ϕ ↦
            C.volumeRightProj hω (C.formsCast (by omega) (C.diff (n - 1) (pre hn ϕ)))
          map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add, map_add]
          map_smul' := fun _ _ ↦ by
            rw [RingHom.id_apply, map_smul, map_smul, map_smul, C.volumeRightProj_smul_base] }
      leibniz := fun ϕ a ↦ by
        have hpre_op : pre hn (op a • ϕ) = op a • pre hn ϕ :=
          (Θ (n - 1) (by omega)).toLinearEquiv.injective <| by
            simp only [BimoduleEquiv.coe_toLinearEquiv, BimoduleEquiv.map_smul_right, pre,
              LinearMap.coe_mk, AddHom.coe_mk, BimoduleEquiv.apply_symm_apply]
            exact TwistedBimodule.ext (C.integralFormsCast_smul_right _ a ϕ)
        have hΘ_pre : (Θ (n - 1) (by omega) (pre hn ϕ)).val =
            C.integralFormsCast (by omega) ϕ := by simp [pre]
        change C.volumeRightProj hω
          (C.formsCast (by omega) (C.diff (n - 1) (pre hn (op a • ϕ)))) =
          C.volumeRightProj hω (C.formsCast (by omega) (C.diff (n - 1) (pre hn ϕ))) * a +
            ϕ (C.diff 0 (C.formsZeroEquiv a))
        rw [hpre_op, C.diff_op_smul, map_add, map_add, C.formsCast_smul_right,
          LinearEquiv.map_smul, LinearEquiv.map_smul, C.volumeRightProj_smul_base]
        congr 1
        have hval := congrArg (fun ψ : C.IntegralForms (n - (n - 1)) ↦
          ψ (C.formsCast (by omega) (C.diff 0 (C.formsZeroEquiv a)))) hΘ_pre
        have hexp : (n - 1) * (n - (n - 1)) = n - 1 := by
          rw [show n - (n - 1) = 1 by omega, mul_one]
        simp only [Θ, signedLeftWedgeEquiv_val, hexp, IntegralForms.smul_base_apply,
          leftWedgeIntegralForm_apply, C.integralFormsCast_apply, C.formsCast_formsCast,
          C.formsCast_rfl] at hval
        exact (congrArg (fun x : A ↦ (-1 : k) ^ (n - 1) • x)
          (congrArg (C.volumeRightProj hω) (Forms.ext (by simp)))).trans hval }
  { nabla := if hn : n = 0 then
        { toLinearMap := 0
          leibniz := fun _ a ↦ by
            have h0 : C.diff 0 (C.formsZeroEquiv a) = 0 :=
              ((C.hasDimension_iff.mp hdim).2 1 (by omega)).elim _ 0
            simp [h0] }
      else nablaPos hn
    ν := C.volumeAut hω
    Θ := Θ
    comm := fun k' hk η ↦ by
      have hn : n ≠ 0 := by omega
      rw [dite_eq_right_of_eq_false (eq_false hn)]; ext ξ
      let m : ℕ := n - (k' + 1)
      let Φ : C.IntegralForms (m + 1) :=
        C.integralFormsCast (by omega) (Θ k' (Nat.le_of_succ_le hk) η).val
      change (Θ (k' + 1) hk (C.diff k' η)).val ξ = (nablaPos hn).extend m Φ ξ
      rw [Divergence.extend_apply]
      have hpre_contract : pre hn (C.contractForms Φ ξ) =
          (-1 : k) ^ ((n - 1) * m) • C.formsCast (by omega) (C.wedge η ξ) := by
        apply (Θ (n - 1) (by omega)).toLinearEquiv.injective
        simp only [BimoduleEquiv.coe_toLinearEquiv, pre, LinearMap.coe_mk, AddHom.coe_mk,
          BimoduleEquiv.apply_symm_apply, map_smul]
        ext ζ
        simp only [TwistedBimodule.smul_base_val, IntegralForms.smul_base_apply,
          C.integralFormsCast_apply, C.contractForms_apply, Φ, Θ, signedLeftWedgeEquiv_val,
          leftWedgeIntegralForm_apply, ← mul_smul]
        have hexp : (n - 1) * (n - k') = (n - 1) * m + (n - 1) * (n - (n - 1)) := by
          rw [show n - k' = m + 1 by omega, show n - (n - 1) = 1 by omega, mul_add, mul_one]
        rw [hexp, pow_add (-1 : k)]
        exact congrArg
          (fun x : A ↦ ((-1 : k) ^ ((n - 1) * m) * (-1 : k) ^ ((n - 1) * (n - (n - 1)))) • x)
          (congrArg (C.volumeRightProj hω) (Forms.ext (by simp [mul_assoc])))
      have hdiff_cast : C.formsCast (by omega : n - 1 + 1 = n)
          (C.diff (n - 1) (C.formsCast (by omega : k' + m = n - 1) (C.wedge η ξ))) =
          C.formsCast (by omega : k' + m + 1 = n) (C.diff (k' + m) (C.wedge η ξ)) :=
        Forms.ext (by simp)
      have hnabla_eval : nablaPos hn (C.contractForms Φ ξ) =
          (-1 : k) ^ ((n - 1) * m) •
            C.volumeRightProj hω (C.formsCast (by omega) (C.wedge (C.diff k' η) ξ)) +
          ((-1 : k) ^ ((n - 1) * m) * (-1 : k) ^ k') •
            C.volumeRightProj hω (C.formsCast (by omega) (C.wedge η (C.diff m ξ))) := by
        change C.volumeRightProj hω
          (C.formsCast (by omega) (C.diff (n - 1) (pre hn (C.contractForms Φ ξ)))) = _
        rw [hpre_contract, map_smul, map_smul, C.volumeRightProj_smul_base, hdiff_cast,
          C.diff_wedge, map_add, map_add, map_smul, C.volumeRightProj_smul_base,
          C.formsCast_formsCast, smul_add, ← mul_smul]
      have hΦ_diff : (-1 : k) ^ (m + 1) • Φ (C.diff m ξ) =
          ((-1 : k) ^ (m + 1) * (-1 : k) ^ ((n - 1) * (n - k'))) •
            C.volumeRightProj hω (C.formsCast (by omega) (C.wedge η (C.diff m ξ))) := by
        simp only [Φ, C.integralFormsCast_apply, Θ, signedLeftWedgeEquiv_val,
          IntegralForms.smul_base_apply, leftWedgeIntegralForm_apply, ← mul_smul]
        exact congrArg (fun x : A ↦ _ • x) (congrArg (C.volumeRightProj hω) (Forms.ext (by simp)))
      have hcancel : (-1 : k) ^ ((n - 1) * m) * (-1 : k) ^ k' +
          (-1 : k) ^ (m + 1) * (-1 : k) ^ ((n - 1) * (n - k')) = 0 := by
        rw [← pow_add, ← pow_add]
        have hexp : m + 1 + (n - 1) * (n - k') = ((n - 1) * m + k') + (m + m + 1) := by
          rw [show n - 1 = k' + m by omega, show n - k' = m + 1 by omega]; ring
        have hm21 : (-1 : k) ^ (m + m + 1) = -1 := by
          rw [pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        rw [hexp, pow_add (-1 : k) ((n - 1) * m + k') (m + m + 1), hm21, mul_neg, mul_one,
          add_neg_cancel]
      rw [hnabla_eval, hΦ_diff, add_assoc, ← add_smul, hcancel, zero_smul, add_zero]
      simp [Θ, m] }

@[simp] theorem integrableData_of_dualBasis_ν (hdim : C.HasDimension n)
    (hRight : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ i : ι k',
      op (C.volumeRightProj hω (C.formsCast (Nat.sub_add_cancel hk.le)
        (C.wedge (ωBarFam k' i) ω'))) • ωFam k' i)
    (hLeft : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ j : ι (n - k'),
      ((C.volumeAut hω).symm (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk.le)
        (C.wedge ω' (ωFam (n - k') j))))) • C.formsCast (Nat.sub_sub_self hk.le)
          (ωBarFam (n - k') j)) :
    (integrableData_of_dualBasis hω ωFam ωBarFam hdim hRight hLeft).ν = C.volumeAut hω := by rfl

@[simp] theorem integrableData_of_dualBasis_integratingVolumeForm (hdim : C.HasDimension n)
    (hRight : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ i : ι k',
      op (C.volumeRightProj hω (C.formsCast (Nat.sub_add_cancel hk.le)
        (C.wedge (ωBarFam k' i) ω'))) • ωFam k' i)
    (hLeft : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ j : ι (n - k'),
      ((C.volumeAut hω).symm (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk.le)
        (C.wedge ω' (ωFam (n - k') j))))) • C.formsCast (Nat.sub_sub_self hk.le)
          (ωBarFam (n - k') j)) :
    (integrableData_of_dualBasis hω ωFam ωBarFam hdim hRight hLeft).integratingVolumeForm = ω := by
  let D := integrableData_of_dualBasis hω ωFam ωBarFam hdim hRight hLeft
  apply (EquivLike.bijective (D.Θ n le_rfl)).1; rw [D.Θ_integratingVolumeForm]; symm; ext ξ
  change (signedLeftWedgeEquiv hω ωFam ωBarFam hRight hLeft n le_rfl ω).val ξ =
    C.integralFormsCast (Nat.sub_self n).symm C.unitIntegralForm ξ
  simp only [signedLeftWedgeEquiv_val, Nat.sub_self, mul_zero, pow_zero, one_smul,
    leftWedgeIntegralForm_apply, C.integralFormsCast_apply]
  let b : A := C.formsZeroEquiv.symm (C.formsCast (Nat.sub_self n) ξ)
  rw [show C.formsCast (Nat.add_sub_of_le le_rfl) (C.wedge ω ξ) = op b • ω from
        Forms.ext (by simp [b]),
      C.volumeRightProj_op_smul,
      show C.formsCast (Nat.sub_self n) ξ = C.formsZeroEquiv b from
        (C.formsZeroEquiv.apply_symm_apply _).symm,
      C.unitIntegralForm_formsZeroEquiv]

/-- **Brzeziński–Sitarz dual-basis integrability and projectivity theorem**: an `n`-dimensional
differential calculus admitting a volume form `ω` and dual families `(ωFam, ωBarFam)` in degrees
`1 ≤ k' < n` is integrable, and `Ω^{k'}(A)` is finitely generated and projective as both a left
and a right `A`-module in every degree `k' : ℕ` under standard Lean axioms. -/
theorem isIntegrable_and_projective_of_dualBasis (hdim : C.HasDimension n)
    (hRight : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ i : ι k',
      op (C.volumeRightProj hω (C.formsCast (Nat.sub_add_cancel hk.le)
        (C.wedge (ωBarFam k' i) ω'))) • ωFam k' i)
    (hLeft : ∀ (k' : ℕ) (_ : 1 ≤ k') (hk : k' < n) (ω' : C.Forms k'), ω' = ∑ j : ι (n - k'),
      ((C.volumeAut hω).symm (C.volumeRightProj hω (C.formsCast (Nat.add_sub_of_le hk.le)
        (C.wedge ω' (ωFam (n - k') j))))) • C.formsCast (Nat.sub_sub_self hk.le)
          (ωBarFam (n - k') j)) :
    C.IsIntegrable n ∧
      ∀ k' : ℕ,
        Module.Finite A (C.Forms k') ∧ Module.Projective A (C.Forms k') ∧
          Module.Finite Aᵐᵒᵖ (C.Forms k') ∧ Module.Projective Aᵐᵒᵖ (C.Forms k') := by
  refine ⟨⟨integrableData_of_dualBasis hω ωFam ωBarFam hdim hRight hLeft⟩, fun k' ↦ ?_⟩
  rcases lt_or_ge n k' with hnk | hkn
  · have : Subsingleton (C.Forms k') := (C.hasDimension_iff.mp hdim).2 k' hnk
    obtain ⟨hfL, hpL⟩ := finite_and_projective_of_subsingleton A (M := C.Forms k')
    obtain ⟨hfR, hpR⟩ := finite_and_projective_of_subsingleton Aᵐᵒᵖ (M := C.Forms k')
    exact ⟨hfL, hpL, hfR, hpR⟩
  · rcases eq_zero_or_pos k' with rfl | hk1
    · let eL := C.formsZeroBimoduleEquiv.toLeftLinearEquiv
      let eR := (opSelfLinearEquiv A).trans C.formsZeroBimoduleEquiv.toRightLinearEquiv
      exact ⟨Module.Finite.equiv eL, Module.Projective.of_equiv' eL,
        Module.Finite.equiv eR, Module.Projective.of_equiv' eR⟩
    · rcases eq_or_lt_of_le hkn with rfl | hklt
      · let eL := (C.volumeLeftProj hω).symm
        let eR := (opSelfLinearEquiv A).trans (C.volumeRightProj hω).symm
        exact ⟨Module.Finite.equiv eL, Module.Projective.of_equiv' eL,
          Module.Finite.equiv eR, Module.Projective.of_equiv' eR⟩
      · obtain ⟨hfR, hpR⟩ := projective_forms_right_of_dualBasis C hkn hω
          (ωFam k') (ωBarFam k') (hRight k' hk1 hklt)
        obtain ⟨hfL, hpL⟩ := projective_forms_left_of_dualBasis C hkn hω
          (ωFam (n - k')) (fun j ↦ C.formsCast (Nat.sub_sub_self hklt.le) (ωBarFam (n - k') j))
          (hLeft k' hk1 hklt)
        exact ⟨hfL, hpL, hfR, hpR⟩

end DualBasisFamily
end DualBasis


end Papers.arxiv_2511_15113
