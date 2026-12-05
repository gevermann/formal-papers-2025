module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.FormOperator
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Mathlib.Analysis.InnerProductSpace.Completion

import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Analysis.Semigroups.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Closable Nonnegative Forms, Square-Root Domain, Friedrichs Comparison, and Unitary Conjugation

Abstract Hilbert-space engine for a closable nonnegative Hermitian sesquilinear form `q₀` defined
on a dense submodule `D₀ ≤ H`:

1. **Pre-Hilbert core, completion embedding, and closed form**: `FormCore`, `FormSpace`,
   `formCoreIncl`, `formEmbed`, `denseRange_formEmbed`, `injective_formEmbed`, `closedForm`, and
   `closedForm_shifted_coercive`.
2. **Kato operator, half-power domain, uniqueness, Friedrichs comparison, and kernel**:
   `closableFormOp`, `closableFormSemigroup`, `mem_rpow_half_closableFormOp_domain_iff`,
   `norm_sq_rpow_half_closableFormOp`, `inner_rpow_half_closableFormOp`,
   `eq_closableFormOp_of_rpow_half`, `friedrichsExtension_eq_closableFormOp`, and
   `ker_closableFormOp_eq`.
3. **Unitary conjugation and subordinate closable linear maps**:
   `formSpaceEquivOfLinearIsometryEquiv`, `unitaryConj_closableFormOp`,
   `realSpectralPVM_unitaryConj_closableFormOp`,
   `mem_resolventSet_unitaryConj_closableFormOp_iff`,
   `resolvent_unitaryConj_closableFormOp`, `closableFormSemigroup_unitaryConj`,
   `isClosable_of_adjoint`, `closure_domain_le_of_form_le`, `norm_sq_closure_le_of_form_le`, and
   `norm_sq_rpow_half_eq_add_norm_sq_closure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Pre-Hilbert core, completion embedding, and closed form -/

section FormCompletion

private theorem re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  simpa only [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

/-- Pre-Hilbert core equipping `D₀` with the form inner product `q₀ u v + ⟪u, v⟫_ℂ`. -/
@[ext]
structure FormCore {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) where
  /-- Underlying vector in `D₀`. -/
  val : D₀

section CoreInstances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D₀ : Submodule ℂ H} {q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ}
  {hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u}
  {hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re}

instance : AddCommGroup (FormCore q₀ hq₀_herm hq₀_nonneg) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := FormCore.ext (add_assoc _ _ _)
  zero_add _ := FormCore.ext (zero_add _)
  add_zero _ := FormCore.ext (add_zero _)
  add_comm _ _ := FormCore.ext (add_comm _ _)
  neg_add_cancel _ := FormCore.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := FormCore.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := FormCore.ext (zero_nsmul _)
  nsmul_succ _ _ := FormCore.ext (succ_nsmul _ _)
  zsmul_zero' _ := FormCore.ext (zero_zsmul _)
  zsmul_succ' _ _ := FormCore.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := FormCore.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ (FormCore q₀ hq₀_herm hq₀_nonneg) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := FormCore.ext (one_smul _ _)
  mul_smul _ _ _ := FormCore.ext (mul_smul _ _ _)
  smul_zero _ := FormCore.ext (smul_zero _)
  smul_add _ _ _ := FormCore.ext (smul_add _ _ _)
  add_smul _ _ _ := FormCore.ext (add_smul _ _ _)
  zero_smul _ := FormCore.ext (zero_smul _ _)

@[simp] theorem FormCore.val_zero : (0 : FormCore q₀ hq₀_herm hq₀_nonneg).val = 0 := rfl
@[simp] theorem FormCore.val_add (u v : FormCore q₀ hq₀_herm hq₀_nonneg) :
    (u + v).val = u.val + v.val := rfl
@[simp] theorem FormCore.val_sub (u v : FormCore q₀ hq₀_herm hq₀_nonneg) :
    (u - v).val = u.val - v.val := rfl
@[simp] theorem FormCore.val_neg (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    (-u).val = -u.val := rfl
@[simp] theorem FormCore.val_smul (c : ℂ) (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    (c • u).val = c • u.val := rfl

/-- `InnerProductSpace.Core ℂ` structure on `FormCore` with `q₀ u v + ⟪u, v⟫_ℂ`. -/
@[expose, instance_reducible]
def FormCore.innerCore (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) :
    InnerProductSpace.Core ℂ (FormCore q₀ hq₀_herm hq₀_nonneg) where
  inner u v := q₀ u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℂ
  conj_inner_symm u v := by
    change conj (q₀ v.val u.val + ⟪(v.val : H), (u.val : H)⟫_ℂ) =
      q₀ u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℂ
    rw [map_add, hq₀_herm, inner_conj_symm]
  re_inner_nonneg u := by
    change 0 ≤ (q₀ u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℂ).re
    rw [Complex.add_re, re_inner_self]
    exact add_nonneg (hq₀_nonneg u.val) (sq_nonneg _)
  add_left u v w := by
    change q₀ (u.val + v.val) w.val + ⟪(u.val : H) + (v.val : H), (w.val : H)⟫_ℂ =
      (q₀ u.val w.val + ⟪(u.val : H), (w.val : H)⟫_ℂ) +
        (q₀ v.val w.val + ⟪(v.val : H), (w.val : H)⟫_ℂ)
    rw [map_add, LinearMap.add_apply, inner_add_left]; ring
  smul_left u v c := by
    change q₀ (c • u.val) v.val + ⟪c • (u.val : H), (v.val : H)⟫_ℂ =
      conj c * (q₀ u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℂ)
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, inner_smul_left]; ring
  definite u hu := by
    have hre : (q₀ u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℂ).re = 0 := by
      rw [hu, Complex.zero_re]
    rw [Complex.add_re, re_inner_self] at hre
    have hsq : ‖(u.val : H)‖ ^ 2 ≤ 0 := by linarith [hq₀_nonneg u.val]
    have hn : ‖(u.val : H)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (u.val : H)]) (norm_nonneg _)
    exact FormCore.ext (Subtype.ext (norm_eq_zero.mp hn))

instance : NormedAddCommGroup (FormCore q₀ hq₀_herm hq₀_nonneg) :=
  (FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).toNormedAddCommGroup

instance : InnerProductSpace ℂ (FormCore q₀ hq₀_herm hq₀_nonneg) :=
  let _ := FormCore.innerCore q₀ hq₀_herm hq₀_nonneg
  { toInner := (FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      have hnn : 0 ≤ ((FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).inner u u).re := by
        change 0 ≤ (q₀ u.val u.val + ⟪(u.val : H), (u.val : H)⟫_ℂ).re
        rw [Complex.add_re, re_inner_self]
        exact add_nonneg (hq₀_nonneg u.val) (sq_nonneg _)
      exact Real.sq_sqrt hnn
    conj_inner_symm := (FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).conj_inner_symm
    add_left := (FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).add_left
    smul_left := (FormCore.innerCore q₀ hq₀_herm hq₀_nonneg).smul_left }

@[simp]
theorem FormCore.inner_eq (u v : FormCore q₀ hq₀_herm hq₀_nonneg) :
    ⟪u, v⟫_ℂ = q₀ u.val v.val + ⟪(u.val : H), (v.val : H)⟫_ℂ := rfl

theorem FormCore.norm_sq_eq (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    ‖u‖ ^ 2 = (q₀ u.val u.val).re + ‖(u.val : H)‖ ^ 2 := by
  rw [← re_inner_self u, FormCore.inner_eq, Complex.add_re, re_inner_self]

theorem FormCore.coe_norm_le (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    ‖(u.val : H)‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [FormCore.norm_sq_eq]; linarith [hq₀_nonneg u.val]

private theorem im_self_eq_zero (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u) (u : D₀) :
    (q₀ u u).im = 0 :=
  Complex.conj_eq_iff_im.mp (hq₀_herm u u)

/-- Hilbert completion `FormSpace` of the pre-Hilbert form core `FormCore`. -/
abbrev FormSpace (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) : Type _ :=
  UniformSpace.Completion (FormCore q₀ hq₀_herm hq₀_nonneg)

/-- Canonical contractive inclusion `FormCore →L[ℂ] H`. -/
@[expose]
def formCoreIncl (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) :
    FormCore q₀ hq₀_herm hq₀_nonneg →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun u ↦ by rw [one_mul]; exact FormCore.coe_norm_le u)

theorem formCoreIncl_def :
    formCoreIncl q₀ hq₀_herm hq₀_nonneg = LinearMap.mkContinuous
      { toFun := fun u : FormCore q₀ hq₀_herm hq₀_nonneg ↦ (u.val : H)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun u ↦ by rw [one_mul]; exact FormCore.coe_norm_le u) := rfl

@[simp]
theorem formCoreIncl_apply (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    formCoreIncl q₀ hq₀_herm hq₀_nonneg u = (u.val : H) := rfl

variable [CompleteSpace H]

/-- Continuous extension `formEmbed : FormSpace →L[ℂ] H` of `formCoreIncl`. -/
@[expose]
def formEmbed (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) :
    FormSpace q₀ hq₀_herm hq₀_nonneg →L[ℂ] H :=
  (formCoreIncl q₀ hq₀_herm hq₀_nonneg).fromCompletion

theorem formEmbed_def :
    formEmbed q₀ hq₀_herm hq₀_nonneg =
      (formCoreIncl q₀ hq₀_herm hq₀_nonneg).fromCompletion := rfl

@[simp]
theorem formEmbed_coe (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    formEmbed q₀ hq₀_herm hq₀_nonneg (u : FormSpace q₀ hq₀_herm hq₀_nonneg) = (u.val : H) :=
  ContinuousLinearMap.fromCompletion_apply_coe (formCoreIncl q₀ hq₀_herm hq₀_nonneg) u

theorem norm_formEmbed_le : ‖formEmbed q₀ hq₀_herm hq₀_nonneg‖ ≤ 1 := by
  rw [formEmbed_def, ContinuousLinearMap.norm_fromCompletion, formCoreIncl_def]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_formEmbed_apply_le (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    ‖formEmbed q₀ hq₀_herm hq₀_nonneg x‖ ≤ ‖x‖ :=
  ((formEmbed q₀ hq₀_herm hq₀_nonneg).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) norm_formEmbed_le)

/-- Density of `D₀` implies `formEmbed` has dense range in `H`. -/
theorem denseRange_formEmbed (hD₀ : Dense (D₀ : Set H)) :
    DenseRange (formEmbed q₀ hq₀_herm hq₀_nonneg) := by
  refine hD₀.mono fun y hy ↦ ⟨((⟨⟨y, hy⟩⟩ : FormCore q₀ hq₀_herm hq₀_nonneg) :
    FormSpace q₀ hq₀_herm hq₀_nonneg), ?_⟩
  rw [formEmbed_coe]

/-- Closability of `q₀` implies `formEmbed` is injective on `FormSpace`. -/
theorem injective_formEmbed
    (hq₀_closable : ∀ f : ℕ → D₀,
      Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
      Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
        (atTop ×ˢ atTop) (nhds 0) →
      Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0)) :
    Function.Injective (formEmbed q₀ hq₀_herm hq₀_nonneg) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hxcl : x ∈ _root_.closure (Set.range (fun u : FormCore q₀ hq₀_herm hq₀_nonneg ↦
      (u : FormSpace q₀ hq₀_herm hq₀_nonneg))) :=
    UniformSpace.Completion.denseRange_coe x
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp hxcl
  choose u hu using hs_mem
  have hu_lim : Tendsto (fun j ↦ (u j : FormSpace q₀ hq₀_herm hq₀_nonneg)) atTop (nhds x) :=
    hs_lim.congr fun j ↦ (hu j).symm
  let f : ℕ → D₀ := fun j ↦ (u j).val
  have hf0 : Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) := by
    have h1 := (formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.continuousAt.tendsto.comp hu_lim
    rw [hx] at h1
    exact h1.congr fun j ↦ by simp only [Function.comp_apply, formEmbed_coe, f]
  have hnorm_diff : Tendsto (fun p : ℕ × ℕ ↦
      ‖(u p.1 : FormSpace q₀ hq₀_herm hq₀_nonneg) -
        (u p.2 : FormSpace q₀ hq₀_herm hq₀_nonneg)‖ ^ 2) (atTop ×ˢ atTop) (nhds 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
      (((hu_lim.comp tendsto_fst).sub (hu_lim.comp tendsto_snd)).norm).pow 2
  have hre_diff : Tendsto (fun p : ℕ × ℕ ↦ (q₀ (f p.1 - f p.2) (f p.1 - f p.2)).re)
      (atTop ×ˢ atTop) (nhds 0) := by
    refine squeeze_zero (fun p ↦ hq₀_nonneg _) (fun p ↦ ?_) hnorm_diff
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hfq : Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hre_diff
    rw [Complex.ofReal_zero] at hc
    exact hc.congr fun p ↦ Complex.ext (Complex.ofReal_re _)
      (by rw [Complex.ofReal_im, im_self_eq_zero hq₀_herm])
  have hq0_re : Tendsto (fun j ↦ (q₀ (f j) (f j)).re) atTop (nhds 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hq₀_closable f hf0 hfq)
    rwa [Complex.zero_re] at h
  have hnorm_zero : Tendsto (fun j ↦ ‖(u j : FormSpace q₀ hq₀_herm hq₀_nonneg)‖ ^ 2)
      atTop (nhds 0) := by
    have hsum := hq0_re.add ((hf0.norm).pow 2)
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsum
    exact hsum.congr fun j ↦ by rw [UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique ((hu_lim.norm).pow 2) hnorm_zero))

/-- Closed extension `closedForm : FormSpace →L⋆[ℂ] FormSpace →L[ℂ] ℂ` defined by
`⟪x, y⟫_ℂ - ⟪formEmbed x, formEmbed y⟫_ℂ`. -/
@[expose]
def closedForm (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re) :
    FormSpace q₀ hq₀_herm hq₀_nonneg →L⋆[ℂ] FormSpace q₀ hq₀_herm hq₀_nonneg →L[ℂ] ℂ :=
  ContinuousLinearMap.toSesqForm (ContinuousLinearMap.id ℂ (FormSpace q₀ hq₀_herm hq₀_nonneg)) -
    (ContinuousLinearMap.toSesqForm (formEmbed q₀ hq₀_herm hq₀_nonneg)).comp
      (formEmbed q₀ hq₀_herm hq₀_nonneg)

theorem closedForm_def :
    closedForm q₀ hq₀_herm hq₀_nonneg =
      ContinuousLinearMap.toSesqForm
          (ContinuousLinearMap.id ℂ (FormSpace q₀ hq₀_herm hq₀_nonneg)) -
        (ContinuousLinearMap.toSesqForm (formEmbed q₀ hq₀_herm hq₀_nonneg)).comp
          (formEmbed q₀ hq₀_herm hq₀_nonneg) := rfl

@[simp]
theorem closedForm_apply (x y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    closedForm q₀ hq₀_herm hq₀_nonneg x y =
      ⟪x, y⟫_ℂ - ⟪formEmbed q₀ hq₀_herm hq₀_nonneg x,
        formEmbed q₀ hq₀_herm hq₀_nonneg y⟫_ℂ := by
  simp only [closedForm_def, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, ContinuousLinearMap.id_apply, innerSL_apply_apply]

theorem closedForm_coe (u v : FormCore q₀ hq₀_herm hq₀_nonneg) :
    closedForm q₀ hq₀_herm hq₀_nonneg (u : FormSpace q₀ hq₀_herm hq₀_nonneg)
      (v : FormSpace q₀ hq₀_herm hq₀_nonneg) = q₀ u.val v.val := by
  rw [closedForm_apply, formEmbed_coe, formEmbed_coe, UniformSpace.Completion.inner_coe,
    FormCore.inner_eq, add_sub_cancel_right]

theorem closedForm_herm (x y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    conj (closedForm q₀ hq₀_herm hq₀_nonneg x y) = closedForm q₀ hq₀_herm hq₀_nonneg y x := by
  simp only [closedForm_apply, map_sub, inner_conj_symm]

theorem closedForm_nonneg (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    0 ≤ (closedForm q₀ hq₀_herm hq₀_nonneg x x).re := by
  rw [closedForm_apply, Complex.sub_re, re_inner_self, re_inner_self, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_formEmbed_apply_le x) 2

theorem shiftedForm_closedForm_one_apply (x y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    MagneticSchrodinger.shiftedForm (formEmbed q₀ hq₀_herm hq₀_nonneg)
      (closedForm q₀ hq₀_herm hq₀_nonneg) 1 x y = ⟪x, y⟫_ℂ := by
  rw [MagneticSchrodinger.shiftedForm_apply, closedForm_apply, Complex.ofReal_one, one_mul,
    sub_add_cancel]

theorem closedForm_shifted_coercive (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    1 * ‖x‖ ^ 2 ≤ (MagneticSchrodinger.shiftedForm (formEmbed q₀ hq₀_herm hq₀_nonneg)
      (closedForm q₀ hq₀_herm hq₀_nonneg) 1 x x).re := by
  rw [shiftedForm_closedForm_one_apply, one_mul, re_inner_self]

theorem norm_sq_formSpace_eq (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    ‖x‖ ^ 2 = (closedForm q₀ hq₀_herm hq₀_nonneg x x).re +
      ‖formEmbed q₀ hq₀_herm hq₀_nonneg x‖ ^ 2 := by
  rw [closedForm_apply, Complex.sub_re, re_inner_self, re_inner_self, sub_add_cancel]

end CoreInstances

end FormCompletion

/-! ### 2. Kato operator, half-power characterization, uniqueness, Friedrichs comparison -/

section ClosableFormOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
  (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
  (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
  (hD₀ : Dense (D₀ : Set H))
  (hq₀_closable : ∀ f : ℕ → D₀,
    Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
    Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0) →
    Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))

/-- Shift coercivity bound for `closedForm` with shift `1` on `FormSpace`. -/
theorem closedForm_shift_bound :
    ∃ α > 0, ∀ x : FormSpace q₀ hq₀_herm hq₀_nonneg,
      α * ‖x‖ ^ 2 ≤ (closedForm q₀ hq₀_herm hq₀_nonneg x x).re +
        ‖formEmbed q₀ hq₀_herm hq₀_nonneg x‖ ^ 2 :=
  ⟨1, one_pos, fun x ↦ by rw [one_mul, norm_sq_formSpace_eq]⟩

/-- Self-adjoint nonnegative Kato operator associated with a closable form `q₀` on `D₀`. -/
@[expose]
def closableFormOp : H →ₗ.[ℂ] H :=
  MagneticSchrodinger.formOperator (formEmbed q₀ hq₀_herm hq₀_nonneg)
    (closedForm q₀ hq₀_herm hq₀_nonneg)
    (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)

theorem closableFormOp_def :
    closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable =
      MagneticSchrodinger.formOperator (formEmbed q₀ hq₀_herm hq₀_nonneg)
        (closedForm q₀ hq₀_herm hq₀_nonneg)
        (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀) := rfl

theorem isSelfAdjoint_closableFormOp :
    IsSelfAdjoint (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable) :=
  MagneticSchrodinger.isSelfAdjoint_formOperator
    (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)
    closedForm_herm closedForm_nonneg (closedForm_shift_bound q₀ hq₀_herm hq₀_nonneg)

theorem isNonnegative_closableFormOp :
    (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).IsNonnegative :=
  MagneticSchrodinger.formOperator_nonneg _ _ closedForm_nonneg

theorem dense_closableFormOp_domain :
    Dense ((closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).domain : Set H) :=
  (isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).dense_domain

/-- Contraction semigroup generated by `-closableFormOp`. -/
@[expose]
def closableFormSemigroup (t : ℝ≥0) : H →L[ℂ] H :=
  MagneticSchrodinger.formSemigroup (formEmbed q₀ hq₀_herm hq₀_nonneg)
    (closedForm q₀ hq₀_herm hq₀_nonneg)
    (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)
    closedForm_herm closedForm_nonneg (closedForm_shift_bound q₀ hq₀_herm hq₀_nonneg) t

theorem closableFormSemigroup_def (t : ℝ≥0) :
    closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t =
      MagneticSchrodinger.formSemigroup (formEmbed q₀ hq₀_herm hq₀_nonneg)
        (closedForm q₀ hq₀_herm hq₀_nonneg)
        (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)
        closedForm_herm closedForm_nonneg (closedForm_shift_bound q₀ hq₀_herm hq₀_nonneg) t := rfl

@[simp]
theorem closableFormSemigroup_zero :
    closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable 0 =
      ContinuousLinearMap.id ℂ H :=
  MagneticSchrodinger.formSemigroup_zero ..

@[simp]
theorem closableFormSemigroup_add (s t : ℝ≥0) :
    closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable (s + t) =
      (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable s).comp
        (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t) :=
  MagneticSchrodinger.formSemigroup_add ..

theorem norm_closableFormSemigroup_le_one (t : ℝ≥0) :
    ‖closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t‖ ≤ 1 :=
  MagneticSchrodinger.norm_formSemigroup_le_one ..

theorem continuous_closableFormSemigroup_apply (u₀ : H) :
    Continuous (fun t : ℝ≥0 ↦
      closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t u₀) :=
  MagneticSchrodinger.continuous_formSemigroup_apply ..

theorem closableFormSemigroup_mem_domain (t : ℝ≥0) {u₀ : H}
    (hu₀ : u₀ ∈ (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).domain) :
    closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t u₀ ∈
      (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).domain := by
  rw [closableFormSemigroup_def, closableFormOp_def]
  exact MagneticSchrodinger.formSemigroup_mem_domain
    (hu₀ := by rwa [← closableFormOp_def]) ..

theorem closableFormSemigroup_generator (u₀ y : H) :
    HasDerivWithinAt (fun s : ℝ ↦
        closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable s.toNNReal u₀)
        y (Set.Ici 0) 0 ↔
      ∃ hu₀ : u₀ ∈ (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).domain,
        -closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable ⟨u₀, hu₀⟩ = y :=
  MagneticSchrodinger.formSemigroup_generator ..

private lemma pvm_diag_proj (P : TauCeti.ProjValMeasure ℝ H) {B : Set ℝ}
    (hB : MeasurableSet B) (x : H) :
    P.diag (P.proj B hB x) = (P.diag x).restrict B := by
  refine Measure.ext fun C hC ↦ ?_
  rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C B hC hB,
    P.enorm_sq_proj_apply, Measure.restrict_apply hC]

private lemma proj_Icc_sdiff (P : TauCeti.ProjValMeasure ℝ H) {m n : ℕ} (hmn : m ≤ n) :
    P.proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc -
        P.proj (Set.Icc (-(m : ℝ)) m) measurableSet_Icc =
      P.proj (Set.Icc (-(n : ℝ)) n \ Set.Icc (-(m : ℝ)) m)
        (measurableSet_Icc.diff measurableSet_Icc) := by
  have hsub : Set.Icc (-(m : ℝ)) m ⊆ Set.Icc (-(n : ℝ)) n := fun r hr ↦ by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [← P.integral_indicator measurableSet_Icc, ← P.integral_indicator measurableSet_Icc,
    ← P.integral_indicator (measurableSet_Icc.diff measurableSet_Icc), ← map_sub]
  congr 1; ext r
  by_cases hn : r ∈ Set.Icc (-(n : ℝ)) n <;> by_cases hm : r ∈ Set.Icc (-(m : ℝ)) m
  · simp [hn, hm, Set.mem_sdiff]
  · simp [hn, hm, Set.mem_sdiff]
  · exact absurd (hsub hm) hn
  · simp [hn, hm, Set.mem_sdiff]

private theorem tendsto_integral_compl_Icc_rpow_half {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) {u : H} (hu : u ∈ (B.rpow hB hB_nn (1 / 2)).domain) :
    Tendsto (fun m : ℕ ↦ ∫ r : ℝ,
        (Set.Icc (-(m : ℝ)) m)ᶜ.indicator (fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2) r
          ∂((B.spectralPVM hB).diag u)) atTop (nhds 0) := by
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun m : ℕ ↦
      (Set.Icc (-(m : ℝ)) m)ᶜ.indicator (fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2))
    (f := fun _ : ℝ ↦ (0 : ℝ))
    (bound := fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2)
    (μ := (B.spectralPVM hB).diag u)
    (fun m ↦ (((LinearPMap.measurable_max_zero_rpow (1 / 2)).pow_const 2).indicator
      measurableSet_Icc.compl).aestronglyMeasurable)
    ((LinearPMap.mem_rpow_domain_iff hB hB_nn (1 / 2) u).mp hu)
    (fun m ↦ Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) r)]
      by_cases hr : r ∈ (Set.Icc (-(m : ℝ)) m)ᶜ <;> simp [hr, sq_nonneg])
    (Eventually.of_forall fun r ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge |r|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hmem : r ∈ Set.Icc (-(m : ℝ)) m := abs_le.mp (hN.trans (Nat.cast_le.mpr hm))
      simp [hmem])

private def toSesqLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q : E →L⋆[ℂ] E →L[ℂ] ℂ) : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ where
  toFun u := (q u : E →ₗ[ℂ] ℂ)
  map_add' u v := by ext w; simp
  map_smul' c u := by ext w; simp

omit [CompleteSpace H] in
private theorem polarize_norm_sq_eq {E : Type*} [AddCommGroup E] [Module ℂ E]
    (B : E →ₗ[ℂ] H) (Q : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hQ_herm : ∀ u v : E, conj (Q u v) = Q v u)
    (hnorm : ∀ u : E, ‖B u‖ ^ 2 = (Q u u).re) (u v : E) :
    ⟪B u, B v⟫_ℂ = Q u v := by
  have hre : ∀ a b : E, (⟪B a, B b⟫_ℂ).re = (Q a b).re := fun a b ↦ by
    have hB_add : ‖B a + B b‖ ^ 2 = ‖B a‖ ^ 2 + 2 * (⟪B a, B b⟫_ℂ).re + ‖B b‖ ^ 2 := by
      rw [← re_inner_self (B a + B b), inner_add_left, inner_add_right, inner_add_right,
        ← inner_conj_symm (B a) (B b)]
      simp only [Complex.add_re, Complex.conj_re, re_inner_self]; ring
    have hB_sub : ‖B a - B b‖ ^ 2 = ‖B a‖ ^ 2 - 2 * (⟪B a, B b⟫_ℂ).re + ‖B b‖ ^ 2 := by
      rw [← re_inner_self (B a - B b), inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_conj_symm (B a) (B b)]
      simp only [Complex.sub_re, Complex.conj_re, re_inner_self]; ring
    have hQ_add : (Q (a + b) (a + b)).re = (Q a a).re + 2 * (Q a b).re + (Q b b).re := by
      simp only [map_add, LinearMap.add_apply]
      rw [← hQ_herm a b]; simp only [Complex.add_re, Complex.conj_re]; ring
    have hQ_sub : (Q (a - b) (a - b)).re = (Q a a).re - 2 * (Q a b).re + (Q b b).re := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [← hQ_herm a b]; simp only [Complex.sub_re, Complex.conj_re]; ring
    have ha := hnorm (a + b); have hs := hnorm (a - b)
    rw [map_add] at ha; rw [map_sub] at hs; linarith
  have him := hre u (Complex.I • v)
  simp only [map_smul, inner_smul_right, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub] at him
  exact Complex.ext (hre u v) (by linarith)

private theorem norm_sq_rpow_half_closableFormOp_of_domain
    {u : (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).domain}
    {x : FormSpace q₀ hq₀_herm hq₀_nonneg}
    (hx : formEmbed q₀ hq₀_herm hq₀_nonneg x = (u : H)) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    ∃ hu' : (u : H) ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hu'⟩‖ ^ 2 =
        (closedForm q₀ hq₀_herm hq₀_nonneg x x).re := by
  intro A hA hA_nn
  have h1 : (u : H) ∈ (A.rpow hA hA_nn 1).domain := by
    rw [LinearPMap.rpow_one hA hA_nn]; exact u.2
  have hu' : (u : H) ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le hA hA_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num) h1
  refine ⟨hu', ?_⟩
  have hhalf := LinearPMap.norm_sq_rpow_half_eq_re_inner hA hA_nn zero_lt_one ⟨(u : H), h1⟩
  have hrpow1 : A.rpow hA hA_nn 1 ⟨(u : H), h1⟩ = A u :=
    (LinearPMap.ext_iff.mp (LinearPMap.rpow_one hA hA_nn)).2 (hf := h1) (hg := u.2)
  rw [hhalf, hrpow1, ← hx]
  exact congrArg Complex.re (MagneticSchrodinger.inner_formOperator_apply
    (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀) u hx x)

private theorem formSpace_rpow_half_aux (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    ∃ hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩‖ ^ 2 =
        (closedForm q₀ hq₀_herm hq₀_nonneg x x).re := by
  intro A hA hA_nn
  set ι := formEmbed q₀ hq₀_herm hq₀_nonneg
  set q := closedForm q₀ hq₀_herm hq₀_nonneg
  set hι_inj := injective_formEmbed hq₀_closable
  set hι_dense := denseRange_formEmbed hD₀
  set hq_shift := closedForm_shift_bound q₀ hq₀_herm hq₀_nonneg
  let W : Submodule ℂ (FormSpace q₀ hq₀_herm hq₀_nonneg) :=
    Submodule.span ℂ (Set.range
      (MagneticSchrodinger.formResolventV ι q closedForm_herm closedForm_nonneg hq_shift
        1 one_pos))
  have hW_dense : Dense (W : Set (FormSpace q₀ hq₀_herm hq₀_nonneg)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro v hv
    have horth : ∀ F : H, ⟪ι v, F⟫_ℂ = 0 := fun F ↦ by
      let w := MagneticSchrodinger.formResolventV ι q closedForm_herm closedForm_nonneg
        hq_shift 1 one_pos F
      have hvw : ⟪v, w⟫_ℂ = 0 := (Submodule.mem_orthogonal' W v).mp hv w
        (Submodule.subset_span ⟨F, rfl⟩)
      have happly := MagneticSchrodinger.apply_formResolventV closedForm_herm closedForm_nonneg
        hq_shift 1 one_pos F v
      have heq : q v w + ((1 : ℝ) : ℂ) * ⟪ι v, ι w⟫_ℂ = ⟪v, w⟫_ℂ := by
        simpa only [← MagneticSchrodinger.shiftedForm_apply] using
          shiftedForm_closedForm_one_apply v w
      rw [heq, hvw] at happly; exact happly.symm
    exact hι_inj ((inner_self_eq_zero.mp (horth (ι v))).trans (map_zero ι).symm)
  have hW_dom : ∀ w ∈ W, ι w ∈ A.domain := fun w hw ↦ by
    have hle : W ≤ A.domain.comap ι.toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨F, rfl⟩
      exact MagneticSchrodinger.formResolvent_mem_domain
        closedForm_herm closedForm_nonneg hq_shift 1 one_pos hι_inj hι_dense F
    exact hle hw
  obtain ⟨w, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp (hW_dense x)
  have hdom_w (n : ℕ) : ι (w n) ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le hA hA_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
      (by rw [LinearPMap.rpow_one hA hA_nn]; exact hW_dom (w n) (hw_mem n))
  have hnorm_w (m n : ℕ) :
      ‖A.rpow hA hA_nn (1 / 2) ⟨ι (w m), hdom_w m⟩ -
        A.rpow hA hA_nn (1 / 2) ⟨ι (w n), hdom_w n⟩‖ ≤ ‖w m - w n‖ := by
    have hd : ι (w m - w n) ∈ A.domain := by
      rw [map_sub]; exact A.domain.sub_mem (hW_dom _ (hw_mem m)) (hW_dom _ (hw_mem n))
    obtain ⟨hdr, hnq⟩ := norm_sq_rpow_half_closableFormOp_of_domain q₀ hq₀_herm hq₀_nonneg
      hD₀ hq₀_closable (u := ⟨_, hd⟩) rfl
    have hse : A.rpow hA hA_nn (1 / 2) ⟨ι (w m), hdom_w m⟩ -
        A.rpow hA hA_nn (1 / 2) ⟨ι (w n), hdom_w n⟩ =
        A.rpow hA hA_nn (1 / 2) ⟨ι (w m - w n), hdr⟩ := by
      have hs : (⟨ι (w m - w n), hdr⟩ : (A.rpow hA hA_nn (1 / 2)).domain) =
          ⟨ι (w m), hdom_w m⟩ - ⟨ι (w n), hdom_w n⟩ := Subtype.ext (map_sub ι _ _)
      rw [hs, (A.rpow hA hA_nn (1 / 2)).map_sub]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hse, hnq, norm_sq_formSpace_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hcauchy_Aw : CauchySeq (fun n ↦ A.rpow hA hA_nn (1 / 2) ⟨ι (w n), hdom_w n⟩) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw_lim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact (hnorm_w m n).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy_Aw
  have hι_w : Tendsto (fun n ↦ ι (w n)) atTop (nhds (ι x)) :=
    ι.continuous.continuousAt.tendsto.comp hw_lim
  have hmem_graph : (ι x, z) ∈ (A.rpow hA hA_nn (1 / 2)).graph :=
    (LinearPMap.isSelfAdjoint_rpow hA hA_nn (1 / 2)).isClosed.mem_of_tendsto
      (hι_w.prodMk_nhds hz) (Eventually.of_forall fun n ↦
        (A.rpow hA hA_nn (1 / 2)).mem_graph_iff.mpr ⟨⟨ι (w n), hdom_w n⟩, rfl, rfl⟩)
  obtain ⟨⟨y', hy'⟩, hy_eq, hz_eq⟩ := (A.rpow hA hA_nn (1 / 2)).mem_graph_iff.mp hmem_graph
  dsimp only at hy_eq hz_eq
  have hx' : ι x ∈ (A.rpow hA hA_nn (1 / 2)).domain := hy_eq ▸ hy'
  refine ⟨hx', ?_⟩
  have hAz : A.rpow hA hA_nn (1 / 2) ⟨ι x, hx'⟩ = z := by
    rw [← hz_eq]; exact congrArg (A.rpow hA hA_nn (1 / 2)) (Subtype.ext hy_eq.symm)
  have hlim1 : Tendsto (fun n ↦ ‖A.rpow hA hA_nn (1 / 2) ⟨ι (w n), hdom_w n⟩‖ ^ 2)
      atTop (nhds (‖A.rpow hA hA_nn (1 / 2) ⟨ι x, hx'⟩‖ ^ 2)) := by
    rw [hAz]; exact (hz.norm).pow 2
  have hlim2 : Tendsto (fun n ↦ (q (w n) (w n)).re) atTop (nhds (q x x).re) := by
    have h := (hw_lim.norm.pow 2).sub
      (((ι.continuous.continuousAt.tendsto.comp hw_lim).norm).pow 2)
    rw [norm_sq_formSpace_eq x, add_sub_cancel_right] at h
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, norm_sq_formSpace_eq (w n), add_sub_cancel_right]
  have heq_n (n : ℕ) : ‖A.rpow hA hA_nn (1 / 2) ⟨ι (w n), hdom_w n⟩‖ ^ 2 = (q (w n) (w n)).re :=
    (norm_sq_rpow_half_closableFormOp_of_domain q₀ hq₀_herm hq₀_nonneg
      hD₀ hq₀_closable (u := ⟨ι (w n), hW_dom (w n) (hw_mem n)⟩) rfl).2
  exact tendsto_nhds_unique (hlim1.congr fun n ↦ heq_n n) hlim2

/-- **Half-power domain characterization**: `dom(A^{1/2})` equals `Set.range formEmbed`. -/
theorem mem_rpow_half_closableFormOp_domain_iff (u : H) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    u ∈ (A.rpow hA hA_nn (1 / 2)).domain ↔ u ∈ Set.range (formEmbed q₀ hq₀_herm hq₀_nonneg) := by
  intro A hA hA_nn
  set ι := formEmbed q₀ hq₀_herm hq₀_nonneg
  constructor
  · intro hu
    set P := A.spectralPVM hA
    let S : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) n
    have hS : ∀ n, MeasurableSet (S n) := fun _ ↦ measurableSet_Icc
    have hy_mem (n : ℕ) : P.proj (S n) (hS n) u ∈ A.domain :=
      LinearPMap.spectralProj_Icc_mem_domain hA n u
    have hex (n : ℕ) : ∃ x : FormSpace q₀ hq₀_herm hq₀_nonneg, ι x = P.proj (S n) (hS n) u := by
      obtain ⟨x, hx, _⟩ := MagneticSchrodinger.exists_preimage_formOperator
        (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)
        ⟨P.proj (S n) (hS n) u, hy_mem n⟩
      exact ⟨x, hx⟩
    choose x hx using hex
    have hlim_y : Tendsto (fun n : ℕ ↦ P.proj (S n) (hS n) u) atTop (nhds u) :=
      LinearPMap.tendsto_spectralProj_Icc hA u
    have htail := tendsto_integral_compl_Icc_rpow_half hA hA_nn hu
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hlim_y.cauchySeq (ε / Real.sqrt 2)
        (div_pos hε (Real.sqrt_pos.mpr zero_lt_two))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail (ε ^ 2 / 2)
        (div_pos (sq_pos_of_pos hε) zero_lt_two)
      refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
      wlog hmn : m ≤ n generalizing n m
      · rw [dist_comm]; exact this m hm n hn (le_of_not_ge hmn)
      have hdiff_dom : P.proj (S n) (hS n) u - P.proj (S m) (hS m) u ∈ A.domain :=
        A.domain.sub_mem (hy_mem n) (hy_mem m)
      have hdiff_eq : ι (x n - x m) = P.proj (S n) (hS n) u - P.proj (S m) (hS m) u := by
        rw [map_sub, hx n, hx m]
      obtain ⟨hdiff_r, hnorm_q⟩ :=
        norm_sq_rpow_half_closableFormOp_of_domain q₀ hq₀_herm hq₀_nonneg
          hD₀ hq₀_closable (u := ⟨_, hdiff_dom⟩) hdiff_eq
      have hproj_eq : P.proj (S n) (hS n) u - P.proj (S m) (hS m) u =
          P.proj (S n \ S m) ((hS n).diff (hS m)) u := by
        simpa using congrArg (fun T : H →L[ℂ] H ↦ T u) (proj_Icc_sdiff P hmn)
      have hrpow_le : ‖A.rpow hA hA_nn (1 / 2) ⟨_, hdiff_r⟩‖ ^ 2 ≤
          ∫ r : ℝ, (S m)ᶜ.indicator (fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2) r
            ∂(P.diag u) := by
        rw [LinearPMap.norm_sq_rpow_apply]
        change ∫ r : ℝ, ((max r 0) ^ (1 / 2 : ℝ)) ^ 2
            ∂(P.diag (P.proj (S n) (hS n) u - P.proj (S m) (hS m) u)) ≤ _
        rw [hproj_eq, pvm_diag_proj P ((hS n).diff (hS m)) u,
          ← MeasureTheory.integral_indicator ((hS n).diff (hS m))]
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
          (((LinearPMap.mem_rpow_domain_iff hA hA_nn (1 / 2) u).mp hu).indicator (hS m).compl)
          (Eventually.of_forall fun r ↦ ?_)
        by_cases hrm : r ∈ S m
        · simp [Set.mem_sdiff, hrm]
        · by_cases hrn : r ∈ S n <;> simp [Set.mem_sdiff, hrm, hrn, sq_nonneg]
      have htail_bd : ∫ r : ℝ, (S m)ᶜ.indicator (fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2) r
          ∂(P.diag u) < ε ^ 2 / 2 := by
        have hm2 := hN₂ m (le_trans (le_max_right N₁ N₂) hm)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)] at hm2
        exact hm2
      have hynm : ‖P.proj (S n) (hS n) u - P.proj (S m) (hS m) u‖ ^ 2 < ε ^ 2 / 2 := by
        have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn) m (le_trans (le_max_left N₁ N₂) hm)
        rw [dist_eq_norm] at h1
        have hsq := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
        rwa [div_pow, Real.sq_sqrt zero_le_two] at hsq
      rw [dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
      rw [norm_sq_formSpace_eq, ← hnorm_q, hdiff_eq]
      change ‖A.rpow hA hA_nn (1 / 2) ⟨_, hdiff_r⟩‖ ^ 2 +
          ‖P.proj (S n) (hS n) u - P.proj (S m) (hS m) u‖ ^ 2 < ε ^ 2
      linarith
    obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    exact ⟨x_lim, tendsto_nhds_unique ((ι.continuous.continuousAt.tendsto.comp hx_lim).congr
      fun n ↦ hx n) hlim_y⟩
  · rintro ⟨x, rfl⟩
    exact (formSpace_rpow_half_aux q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x).1

theorem norm_sq_rpow_half_closableFormOp (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    have hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
        (formEmbed q₀ hq₀_herm hq₀_nonneg x)).mpr ⟨x, rfl⟩
    ‖A.rpow hA hA_nn (1 / 2) ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩‖ ^ 2 =
      (closedForm q₀ hq₀_herm hq₀_nonneg x x).re :=
  (formSpace_rpow_half_aux q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x).2

private def pmapRestrictLM {E : Type*} [AddCommGroup E] [Module ℂ E]
    (T : H →ₗ.[ℂ] H) (f : E →ₗ[ℂ] H) (hf : ∀ x : E, f x ∈ T.domain) : E →ₗ[ℂ] H where
  toFun x := T ⟨f x, hf x⟩
  map_add' x y := by
    have h : (⟨f (x + y), hf (x + y)⟩ : T.domain) = ⟨f x, hf x⟩ + ⟨f y, hf y⟩ :=
      Subtype.ext (map_add f x y)
    rw [h, T.map_add]
  map_smul' c x := by
    have h : (⟨f (c • x), hf (c • x)⟩ : T.domain) = c • ⟨f x, hf x⟩ :=
      Subtype.ext (map_smul f c x)
    rw [h, T.map_smul]; rfl

theorem inner_rpow_half_closableFormOp (x y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    have hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
        _).mpr ⟨x, rfl⟩
    have hy : formEmbed q₀ hq₀_herm hq₀_nonneg y ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
        _).mpr ⟨y, rfl⟩
    ⟪A.rpow hA hA_nn (1 / 2) ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩,
      A.rpow hA hA_nn (1 / 2) ⟨formEmbed q₀ hq₀_herm hq₀_nonneg y, hy⟩⟫_ℂ =
      closedForm q₀ hq₀_herm hq₀_nonneg x y := by
  intro A hA hA_nn hx hy
  let domMem (v : FormSpace q₀ hq₀_herm hq₀_nonneg) :
      formEmbed q₀ hq₀_herm hq₀_nonneg v ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
    (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable _).mpr
      ⟨v, rfl⟩
  let B := pmapRestrictLM (A.rpow hA hA_nn (1 / 2))
    (formEmbed q₀ hq₀_herm hq₀_nonneg).toLinearMap domMem
  exact polarize_norm_sq_eq B (toSesqLM (closedForm q₀ hq₀_herm hq₀_nonneg))
    (fun u v ↦ closedForm_herm u v)
    (norm_sq_rpow_half_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable) x y

private theorem eq_closableFormOp_of_form_eq {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hstep : ∀ y : L.domain, ∃ x : FormSpace q₀ hq₀_herm hq₀_nonneg,
      formEmbed q₀ hq₀_herm hq₀_nonneg x = (y : H) ∧
      ∀ v : FormSpace q₀ hq₀_herm hq₀_nonneg,
        closedForm q₀ hq₀_herm hq₀_nonneg v x =
          ⟪formEmbed q₀ hq₀_herm hq₀_nonneg v, L y⟫_ℂ) :
    L = closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable := by
  refine hL.eq_of_le (isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable)
    ⟨fun y hy ↦ ?_, fun y z hyz ↦ ?_⟩
  · obtain ⟨x, hx, hf⟩ := hstep ⟨y, hy⟩; exact ⟨x, hx, L ⟨y, hy⟩, hf⟩
  · obtain ⟨x, hx, hf⟩ := hstep y
    exact (MagneticSchrodinger.formOperator_apply_eq
      (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀)
      z (hx.trans hyz) hf).symm

/-- **Uniqueness of the nonnegative self-adjoint operator representing a closed form via its
square root**. -/
theorem eq_closableFormOp_of_rpow_half {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L)
    (hL_nn : L.IsNonnegative)
    (hdom : (L.rpow hL hL_nn (1 / 2)).domain = Set.range (formEmbed q₀ hq₀_herm hq₀_nonneg))
    (hnorm : ∀ x : FormSpace q₀ hq₀_herm hq₀_nonneg,
      ‖L.rpow hL hL_nn (1 / 2)
        ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x,
          (Set.ext_iff.mp hdom (formEmbed q₀ hq₀_herm hq₀_nonneg x)).mpr ⟨x, rfl⟩⟩‖ ^ 2 =
        (closedForm q₀ hq₀_herm hq₀_nonneg x x).re) :
    L = closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable := by
  set ι := formEmbed q₀ hq₀_herm hq₀_nonneg
  have domL (v : FormSpace q₀ hq₀_herm hq₀_nonneg) :
      ι v ∈ (L.rpow hL hL_nn (1 / 2)).domain := (Set.ext_iff.mp hdom (ι v)).mpr ⟨v, rfl⟩
  let BL := pmapRestrictLM (L.rpow hL hL_nn (1 / 2)) ι.toLinearMap domL
  have hBL_inner : ∀ x y : FormSpace q₀ hq₀_herm hq₀_nonneg,
      ⟪BL x, BL y⟫_ℂ = closedForm q₀ hq₀_herm hq₀_nonneg x y :=
    polarize_norm_sq_eq BL (toSesqLM (closedForm q₀ hq₀_herm hq₀_nonneg))
      (fun u v ↦ closedForm_herm u v) hnorm
  have domL_sub (a : L.domain) : (a : H) ∈ (L.rpow hL hL_nn (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le hL hL_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
      (by rw [LinearPMap.rpow_one hL hL_nn]; exact a.2)
  let B_dom := pmapRestrictLM (L.rpow hL hL_nn (1 / 2)) L.domain.subtype domL_sub
  let Q_dom : L.domain →ₗ⋆[ℂ] L.domain →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦
        { toFun := fun b ↦ ⟪(a : H), L b⟫_ℂ
          map_add' := fun _ _ ↦ by rw [L.map_add, inner_add_right]
          map_smul' := fun _ _ ↦ by simp [L.map_smul] }
      map_add' := fun _ _ ↦ by ext b; exact inner_add_left _ _ _
      map_smul' := fun _ _ ↦ by ext b; simp [mul_comm] }
  have hQ_herm : ∀ a b : L.domain, conj (Q_dom a b) = Q_dom b a := fun a b ↦ by
    change conj ⟪(a : H), L b⟫_ℂ = ⟪(b : H), L a⟫_ℂ
    rw [inner_conj_symm]; exact hL.isFormalAdjoint b a
  have hB_dom_norm : ∀ a : L.domain, ‖B_dom a‖ ^ 2 = (Q_dom a a).re := fun a ↦ by
    have h1 : (a : H) ∈ (L.rpow hL hL_nn 1).domain := by
      rw [LinearPMap.rpow_one hL hL_nn]; exact a.2
    have hhalf := LinearPMap.norm_sq_rpow_half_eq_re_inner hL hL_nn zero_lt_one ⟨(a : H), h1⟩
    have hr1 : L.rpow hL hL_nn 1 ⟨(a : H), h1⟩ = L a :=
      (LinearPMap.ext_iff.mp (LinearPMap.rpow_one hL hL_nn)).2 (hf := h1) (hg := a.2)
    change ‖L.rpow hL hL_nn (1 / 2) ⟨(a : H), domL_sub a⟩‖ ^ 2 = (⟪(a : H), L a⟫_ℂ).re
    rw [hhalf, hr1]
  have hdom_inner := polarize_norm_sq_eq B_dom Q_dom hQ_herm hB_dom_norm
  refine eq_closableFormOp_of_form_eq q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable hL fun y ↦ ?_
  obtain ⟨x, hx⟩ := (Set.ext_iff.mp hdom (y : H)).mp (domL_sub y)
  refine ⟨x, hx, fun v ↦ ?_⟩
  set P := L.spectralPVM hL
  let w : ℕ → H := fun n ↦ P.proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc (ι v)
  have hw_dom (n : ℕ) : w n ∈ L.domain := LinearPMap.spectralProj_Icc_mem_domain hL n (ι v)
  have hw_lim : Tendsto w atTop (nhds (ι v)) := LinearPMap.tendsto_spectralProj_Icc hL (ι v)
  have hdiff_lim : Tendsto (fun n ↦ B_dom ⟨w n, hw_dom n⟩) atTop (nhds (BL v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ‖BL v - B_dom ⟨w n, hw_dom n⟩‖ ^ 2) atTop (nhds 0) := by
      refine (tendsto_integral_compl_Icc_rpow_half hL hL_nn (domL v)).congr fun n ↦ ?_
      have hdiff_mem : ι v - w n ∈ (L.rpow hL hL_nn (1 / 2)).domain :=
        (L.rpow hL hL_nn (1 / 2)).domain.sub_mem (domL v) (domL_sub ⟨w n, hw_dom n⟩)
      have hsub : BL v - B_dom ⟨w n, hw_dom n⟩ =
          L.rpow hL hL_nn (1 / 2) ⟨ι v - w n, hdiff_mem⟩ := by
        have hs : (⟨ι v - w n, hdiff_mem⟩ : (L.rpow hL hL_nn (1 / 2)).domain) =
            ⟨ι v, domL v⟩ - ⟨w n, domL_sub ⟨w n, hw_dom n⟩⟩ := Subtype.ext rfl
        rw [hs, (L.rpow hL hL_nn (1 / 2)).map_sub]; rfl
      have hcompl : ι v - w n =
          P.proj (Set.Icc (-(n : ℝ)) n)ᶜ measurableSet_Icc.compl (ι v) := by
        change ι v - P.proj (Set.Icc (-(n : ℝ)) n) measurableSet_Icc (ι v) = _
        rw [P.proj_compl _ measurableSet_Icc, sub_apply, ContinuousLinearMap.id_apply]
      rw [hsub, LinearPMap.norm_sq_rpow_apply]
      dsimp only
      rw [hcompl, pvm_diag_proj P measurableSet_Icc.compl (ι v),
        ← MeasureTheory.integral_indicator measurableSet_Icc.compl]
    have hnorm : Tendsto (fun n ↦ ‖BL v - B_dom ⟨w n, hw_dom n⟩‖) atTop (nhds 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
    exact hnorm.congr fun n ↦ norm_sub_rev _ _
  have hBx : BL x = B_dom y := congrArg (L.rpow hL hL_nn (1 / 2)) (Subtype.ext hx)
  have hL_eq : ⟪BL v, BL x⟫_ℂ = ⟪ι v, L y⟫_ℂ := by
    refine tendsto_nhds_unique ((hdiff_lim.inner tendsto_const_nhds).congr fun n ↦ ?_)
      (hw_lim.inner tendsto_const_nhds)
    rw [hBx]; exact hdom_inner ⟨w n, hw_dom n⟩ y
  rw [← hBL_inner v x, hL_eq]

end ClosableFormOperator

section FormOperatorComparison

theorem isFormalAdjoint_of_form_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    {T : H →ₗ.[ℂ] H} (hT_dom : T.domain = D₀)
    (hT_form : ∀ u v : D₀, ⟪(u : H), T ⟨(v : H), hT_dom ▸ v.2⟩⟫_ℂ = q₀ u v) :
    T.IsFormalAdjoint T := fun x y ↦ by
  let u : D₀ := ⟨(x : H), hT_dom ▸ x.2⟩
  let v : D₀ := ⟨(y : H), hT_dom ▸ y.2⟩
  have h1 : ⟪(y : H), T x⟫_ℂ = q₀ v u := by
    simpa [u, v] using hT_form v u
  have h2 : ⟪(x : H), T y⟫_ℂ = q₀ u v := by
    simpa [u, v] using hT_form u v
  rw [← inner_conj_symm (T x) (y : H), h1, hq₀_herm, h2]

theorem isNonnegative_of_form_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
    {T : H →ₗ.[ℂ] H} (hT_dom : T.domain = D₀)
    (hT_form : ∀ u v : D₀, ⟪(u : H), T ⟨(v : H), hT_dom ▸ v.2⟩⟫_ℂ = q₀ u v) :
    T.IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro x
  let u : D₀ := ⟨(x : H), hT_dom ▸ x.2⟩
  have h1 : ⟪(x : H), T x⟫_ℂ = q₀ u u := by simpa [u] using hT_form u u
  rw [h1]; exact hq₀_nonneg u

end FormOperatorComparison

section ClosableFormOperatorComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
  (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
  (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
  (hD₀ : Dense (D₀ : Set H))
  (hq₀_closable : ∀ f : ℕ → D₀,
    Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
    Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0) →
    Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))

/-- **Comparison with the Friedrichs extension**: if `T` on `D₀` represents `q₀`, then
`T.friedrichsExtension = closableFormOp`. -/
theorem friedrichsExtension_eq_closableFormOp {T : H →ₗ.[ℂ] H} (hT_dom : T.domain = D₀)
    (hT_form : ∀ u v : D₀, ⟪(u : H), T ⟨(v : H), hT_dom ▸ v.2⟩⟫_ℂ = q₀ u v) :
    T.friedrichsExtension (isFormalAdjoint_of_form_eq q₀ hq₀_herm hT_dom hT_form)
      (isNonnegative_of_form_eq q₀ hq₀_nonneg hT_dom hT_form) =
      closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable := by
  have hT_dense : Dense (T.domain : Set H) := by rwa [hT_dom]
  have hT_sym := isFormalAdjoint_of_form_eq q₀ hq₀_herm hT_dom hT_form
  have hT_nn := isNonnegative_of_form_eq q₀ hq₀_nonneg hT_dom hT_form
  let TF := T.friedrichsExtension hT_sym hT_nn
  have hTF_sa := LinearPMap.isSelfAdjoint_friedrichsExtension T hT_dense hT_sym hT_nn
  have hTF_sym := LinearPMap.isFormalAdjoint_friedrichsExtension T hT_dense hT_sym hT_nn
  have hT_le_TF := LinearPMap.le_friedrichsExtension T hT_dense hT_sym hT_nn
  set ι := formEmbed q₀ hq₀_herm hq₀_nonneg
  refine eq_closableFormOp_of_form_eq q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable hTF_sa fun y ↦ ?_
  obtain ⟨x, hx_lim, _, hcauchy⟩ :=
    LinearPMap.exists_seq_tendsto_energy_friedrichsExtension T hT_dense hT_sym hT_nn y
  let u : ℕ → FormCore q₀ hq₀_herm hq₀_nonneg := fun n ↦ ⟨⟨(x n : H), hT_dom ▸ (x n).2⟩⟩
  have hcauchy_u : CauchySeq (fun n ↦ (u n : FormSpace q₀ hq₀_herm hq₀_nonneg)) := by
    refine (cauchySeq_iff_tendsto_dist_atTop_0).mpr ?_
    rw [← Filter.prod_atTop_atTop_eq]
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hcauchy
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun p ↦ ?_
    rw [Function.comp_apply, dist_eq_norm]
    conv_rhs =>
      rw [← Real.sqrt_sq (norm_nonneg _), ← UniformSpace.Completion.coe_sub,
        UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
    have hre : (q₀ (u p.1 - u p.2).val (u p.1 - u p.2).val).re =
        (⟪((x p.1 - x p.2 : T.domain) : H), T (x p.1 - x p.2)⟫_ℂ).re := by
      have hsub : (u p.1 - u p.2).val =
          ⟨((x p.1 - x p.2 : T.domain) : H), hT_dom ▸ (x p.1 - x p.2).2⟩ := Subtype.ext rfl
      rw [hsub, ← hT_form ⟨((x p.1 - x p.2 : T.domain) : H), hT_dom ▸ (x p.1 - x p.2).2⟩
        ⟨((x p.1 - x p.2 : T.domain) : H), hT_dom ▸ (x p.1 - x p.2).2⟩]
    rw [hre, RCLike.re_to_complex, sub_zero, one_mul]
    rfl
  obtain ⟨e, he_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have he_eq : ι e = (y : H) := tendsto_nhds_unique
    ((ι.continuous.continuousAt.tendsto.comp he_lim).congr fun n ↦ formEmbed_coe (u n)) hx_lim
  refine ⟨e, he_eq, fun w ↦ ?_⟩
  have hcore : ∀ v : FormCore q₀ hq₀_herm hq₀_nonneg,
      closedForm q₀ hq₀_herm hq₀_nonneg (v : FormSpace q₀ hq₀_herm hq₀_nonneg) e =
        ⟪ι (v : FormSpace q₀ hq₀_herm hq₀_nonneg), TF y⟫_ℂ := fun v ↦ by
    have hlim1 : Tendsto (fun n ↦ closedForm q₀ hq₀_herm hq₀_nonneg
        (v : FormSpace q₀ hq₀_herm hq₀_nonneg) (u n : FormSpace q₀ hq₀_herm hq₀_nonneg))
        atTop (nhds (closedForm q₀ hq₀_herm hq₀_nonneg
          (v : FormSpace q₀ hq₀_herm hq₀_nonneg) e)) :=
      (closedForm q₀ hq₀_herm hq₀_nonneg
        (v : FormSpace q₀ hq₀_herm hq₀_nonneg)).continuous.continuousAt.tendsto.comp he_lim
    have hvT : (v.val : H) ∈ T.domain := hT_dom ▸ v.val.2
    have hlim2 : Tendsto (fun n ↦ ⟪(v.val : H), T (x n)⟫_ℂ) atTop
        (nhds ⟪(v.val : H), TF y⟫_ℂ) := by
      have heq_n (n : ℕ) : ⟪(v.val : H), T (x n)⟫_ℂ =
          ⟪T ⟨(v.val : H), hvT⟩, (x n : H)⟫_ℂ := (hT_sym ⟨(v.val : H), hvT⟩ (x n)).symm
      have hlim_H : Tendsto (fun n ↦ ⟪T ⟨(v.val : H), hvT⟩, (x n : H)⟫_ℂ) atTop
          (nhds ⟪T ⟨(v.val : H), hvT⟩, (y : H)⟫_ℂ) := tendsto_const_nhds.inner hx_lim
      have hTFv : T ⟨(v.val : H), hvT⟩ = TF ⟨(v.val : H), hT_le_TF.1 hvT⟩ := hT_le_TF.2 rfl
      have heq_y : ⟪T ⟨(v.val : H), hvT⟩, (y : H)⟫_ℂ = ⟪(v.val : H), TF y⟫_ℂ := by
        rw [hTFv]; exact hTF_sym ⟨(v.val : H), hT_le_TF.1 hvT⟩ y
      rw [heq_y] at hlim_H
      exact hlim_H.congr fun n ↦ (heq_n n).symm
    have hlim1' : Tendsto (fun n ↦ ⟪(v.val : H), T (x n)⟫_ℂ) atTop
        (nhds (closedForm q₀ hq₀_herm hq₀_nonneg
          (v : FormSpace q₀ hq₀_herm hq₀_nonneg) e)) := by
      refine hlim1.congr fun n ↦ ?_
      rw [closedForm_coe]
      exact (hT_form v.val (u n).val).symm.trans
        (congrArg (inner ℂ (v.val : H)) (congrArg T (Subtype.ext rfl)))
    dsimp only [ι]; rw [formEmbed_coe]
    exact tendsto_nhds_unique hlim1' hlim2
  have hcontL : Continuous (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦
      closedForm q₀ hq₀_herm hq₀_nonneg z e) := by
    have : (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦
        closedForm q₀ hq₀_herm hq₀_nonneg z e) =
        (fun z ↦ ⟪z, e⟫_ℂ - ⟪ι z, ι e⟫_ℂ) := funext fun z ↦ closedForm_apply z e
    rw [this]
    exact (continuous_id.inner continuous_const).sub (ι.continuous.inner continuous_const)
  have hcontR : Continuous (fun z : FormSpace q₀ hq₀_herm hq₀_nonneg ↦ ⟪ι z, TF y⟫_ℂ) :=
    ι.continuous.inner continuous_const
  exact congrFun (UniformSpace.Completion.ext hcontL hcontR hcore) w

/-- **Kernel equality**: `ker (closableFormOp) = ker ((closableFormOp).rpow _ _ (1/2))`. -/
theorem ker_closableFormOp_eq :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    A.ker = (A.rpow hA hA_nn (1 / 2)).ker := by
  intro A hA hA_nn
  rw [LinearPMap.ker_eq_ker_supportProj hA hA_nn,
    LinearPMap.ker_eq_ker_supportProj (LinearPMap.isSelfAdjoint_rpow hA hA_nn (1 / 2))
      (LinearPMap.isNonnegative_rpow hA hA_nn (1 / 2)),
    LinearPMap.supportProj_rpow hA hA_nn (by norm_num)]

end ClosableFormOperatorComparison

/-! ### 3. Unitary conjugation and subordinate closable linear maps -/

section UnitaryConjugation

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  (U : H ≃ₗᵢ[ℂ] H')
  {D₀ : Submodule ℂ H} (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
  (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
  (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
  {D₀' : Submodule ℂ H'} (q₀' : D₀' →ₗ⋆[ℂ] D₀' →ₗ[ℂ] ℂ)
  (hq₀'_herm : ∀ u v : D₀', conj (q₀' u v) = q₀' v u)
  (hq₀'_nonneg : ∀ u : D₀', 0 ≤ (q₀' u u).re)
  (hD₀_map : ∀ u : H, u ∈ D₀ ↔ U u ∈ D₀')
  (hq_map : ∀ u v : D₀,
    q₀' ⟨U (u : H), (hD₀_map u.1).mp u.2⟩ ⟨U (v : H), (hD₀_map v.1).mp v.2⟩ = q₀ u v)

/-- Unitary equivalence between pre-Hilbert form cores induced by `U : H ≃ₗᵢ[ℂ] H'`. -/
@[expose]
def formCoreEquivOfLinearIsometryEquiv :
    FormCore q₀ hq₀_herm hq₀_nonneg ≃ₗᵢ[ℂ] FormCore q₀' hq₀'_herm hq₀'_nonneg where
  toFun u := ⟨⟨U (u.val : H), (hD₀_map u.val.1).mp u.val.2⟩⟩
  invFun v := ⟨⟨U.symm (v.val : H'),
    (hD₀_map (U.symm v.val.1)).mpr
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using v.val.2)⟩⟩
  left_inv u := FormCore.ext (Subtype.ext (U.symm_apply_apply _))
  right_inv v := FormCore.ext (Subtype.ext (U.apply_symm_apply _))
  map_add' _ _ := FormCore.ext (Subtype.ext (U.map_add _ _))
  map_smul' _ _ := FormCore.ext (Subtype.ext (U.map_smul _ _))
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [FormCore.norm_sq_eq, FormCore.norm_sq_eq]
    change (q₀' ⟨U (u.val : H), _⟩ ⟨U (u.val : H), _⟩).re + ‖U (u.val : H)‖ ^ 2 =
      (q₀ u.val u.val).re + ‖(u.val : H)‖ ^ 2
    rw [hq_map, U.norm_map]

@[simp]
theorem formCoreEquivOfLinearIsometryEquiv_apply (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    ((formCoreEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
      hD₀_map hq_map u).val : H') = U (u.val : H) := rfl

/-- Unitary equivalence between Hilbert form completions induced by `U : H ≃ₗᵢ[ℂ] H'`. -/
def formSpaceEquivOfLinearIsometryEquiv :
    FormSpace q₀ hq₀_herm hq₀_nonneg ≃ₗᵢ[ℂ] FormSpace q₀' hq₀'_herm hq₀'_nonneg :=
  (formCoreEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map).completion

@[simp]
theorem formSpaceEquivOfLinearIsometryEquiv_coe (u : FormCore q₀ hq₀_herm hq₀_nonneg) :
    formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
      hD₀_map hq_map (u : FormSpace q₀ hq₀_herm hq₀_nonneg) =
      (formCoreEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
        hD₀_map hq_map u : FormSpace q₀' hq₀'_herm hq₀'_nonneg) :=
  LinearIsometryEquiv.completion_apply_coe _ u

section CompleteConjugation

variable [CompleteSpace H] [CompleteSpace H']

theorem formEmbed_formSpaceEquivOfLinearIsometryEquiv
    (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    formEmbed q₀' hq₀'_herm hq₀'_nonneg
        (formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
          hD₀_map hq_map x) =
      U (formEmbed q₀ hq₀_herm hq₀_nonneg x) := by
  let e := formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((formEmbed q₀' hq₀'_herm hq₀'_nonneg).continuous.comp e.continuous)
      (U.continuous.comp (formEmbed q₀ hq₀_herm hq₀_nonneg).continuous)) fun u ↦ ?_
  change formEmbed q₀' hq₀'_herm hq₀'_nonneg (e (u : FormSpace q₀ hq₀_herm hq₀_nonneg)) =
    U (formEmbed q₀ hq₀_herm hq₀_nonneg (u : FormSpace q₀ hq₀_herm hq₀_nonneg))
  rw [formSpaceEquivOfLinearIsometryEquiv_coe, formEmbed_coe, formEmbed_coe,
    formCoreEquivOfLinearIsometryEquiv_apply]

theorem closedForm_formSpaceEquivOfLinearIsometryEquiv
    (x y : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    closedForm q₀' hq₀'_herm hq₀'_nonneg
        (formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
          hD₀_map hq_map x)
        (formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
          hD₀_map hq_map y) =
      closedForm q₀ hq₀_herm hq₀_nonneg x y := by
  rw [closedForm_apply, closedForm_apply,
    formEmbed_formSpaceEquivOfLinearIsometryEquiv,
    formEmbed_formSpaceEquivOfLinearIsometryEquiv,
    LinearIsometryEquiv.inner_map_map, U.inner_map_map]

variable (hD₀ : Dense (D₀ : Set H))
  (hq₀_closable : ∀ f : ℕ → D₀,
    Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
    Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0) →
    Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))
  (hD₀' : Dense (D₀' : Set H'))
  (hq₀'_closable : ∀ f : ℕ → D₀',
    Tendsto (fun j ↦ (f j : H')) atTop (nhds 0) →
    Tendsto (fun p : ℕ × ℕ ↦ q₀' (f p.1 - f p.2) (f p.1 - f p.2))
      (atTop ×ˢ atTop) (nhds 0) →
    Tendsto (fun j ↦ q₀' (f j) (f j)) atTop (nhds 0))

include hD₀_map hq_map in
/-- Unitary conjugation of `closableFormOp` by a form-preserving `U : H ≃ₗᵢ[ℂ] H'`. -/
theorem unitaryConj_closableFormOp :
    LinearPMap.unitaryConj U (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable) =
      closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable := by
  set A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  set e := formSpaceEquivOfLinearIsometryEquiv U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map
  have hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  refine eq_closableFormOp_of_form_eq q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable
    (LinearPMap.isSelfAdjoint_unitaryConj hA) fun y ↦ ?_
  have hy : U.symm (y : H') ∈ A.domain := (LinearPMap.mem_unitaryConj_domain_iff).mp y.2
  obtain ⟨x, hx, hf⟩ := MagneticSchrodinger.exists_preimage_formOperator
    (injective_formEmbed hq₀_closable) (denseRange_formEmbed hD₀) ⟨U.symm (y : H'), hy⟩
  refine ⟨e x, ?_, fun v' ↦ ?_⟩
  · rw [formEmbed_formSpaceEquivOfLinearIsometryEquiv, hx, U.apply_symm_apply]
  · have hv' : v' = e (e.symm v') := (e.apply_symm_apply v').symm
    rw [hv', closedForm_formSpaceEquivOfLinearIsometryEquiv,
      formEmbed_formSpaceEquivOfLinearIsometryEquiv, LinearPMap.unitaryConj_apply,
      U.inner_map_map]
    exact hf (e.symm v')

include hD₀_map hq_map in
theorem realSpectralPVM_unitaryConj_closableFormOp :
    (closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable).realSpectralPVM
        (isSelfAdjoint_closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable) =
      ((closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).realSpectralPVM
        (isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable)).unitaryConj
        U := by
  have heq := unitaryConj_closableFormOp U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map hD₀ hq₀_closable hD₀' hq₀'_closable
  have h0 := LinearPMap.realSpectralPVM_unitaryConj U
    (isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable)
  simpa only [heq] using h0

include U hD₀_map hq_map in
theorem mem_resolventSet_unitaryConj_closableFormOp_iff (z : ℂ) :
    z ∈ (closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable).resolventSet ↔
      z ∈ (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).resolventSet := by
  rw [← unitaryConj_closableFormOp U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map hD₀ hq₀_closable hD₀' hq₀'_closable]
  exact LinearPMap.mem_resolventSet_unitaryConj_iff U _ z

include hD₀_map hq_map in
theorem resolvent_unitaryConj_closableFormOp {z : ℂ}
    (hz : z ∈ (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).resolventSet) :
    (closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable).resolvent z =
      (U : H →L[ℂ] H') ∘L
        (closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).resolvent z ∘L
        (U.symm : H' →L[ℂ] H) := by
  rw [← unitaryConj_closableFormOp U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
    hD₀_map hq_map hD₀ hq₀_closable hD₀' hq₀'_closable]
  exact LinearPMap.resolvent_unitaryConj U hz

private def realFormSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup H where
  toFun t := (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t).restrictScalars ℝ
  map_zero' := by ext x; simp
  map_add' s t := by ext x; simp
  continuousAt_zero' x := (continuous_closableFormSemigroup_apply q₀ hq₀_herm hq₀_nonneg hD₀
    hq₀_closable x).continuousAt

private theorem realFormSemigroup_generator :
    (realFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).generator =
      (-closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable).restrictScalars ℝ := by
  let S := realFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  have hsl : ∀ x y : H,
      Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds y) ↔
      HasDerivWithinAt (fun s : ℝ ↦
        closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable s.toNNReal x)
        y (Set.Ici 0) 0 := fun x y ↦ by
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
    refine Filter.tendsto_congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [slope_def_module, sub_zero, one_div, Real.toNNReal_zero,
      closableFormSemigroup_zero, ContinuousLinearMap.id_apply]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    rfl
  have hdom : S.generator.domain = ((-A).restrictScalars ℝ).domain := by
    ext x
    rw [S.generator_domain, S.mem_domain_iff_tendsto, LinearPMap.mem_restrictScalars_domain]
    constructor
    · rintro ⟨y, hy⟩
      exact ((closableFormSemigroup_generator q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x y).mp
        ((hsl x y).mp hy)).1
    · intro hx
      refine ⟨-A ⟨x, hx⟩, (hsl x (-A ⟨x, hx⟩)).mpr
        ((closableFormSemigroup_generator q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x _).mpr
          ⟨hx, rfl⟩)⟩
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  have hxA : x ∈ A.domain := (LinearPMap.mem_restrictScalars_domain ℝ (-A)).mp hx2
  have htend : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-A ⟨x, hxA⟩)) :=
    (hsl x (-A ⟨x, hxA⟩)).mpr
      ((closableFormSemigroup_generator q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x _).mpr
        ⟨hxA, rfl⟩)
  change S.generator ⟨x, hx1⟩ = ((-A).restrictScalars ℝ) ⟨x, hx2⟩
  rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
  exact S.generator_eq_of_tendsto (S.generator_domain ▸ hx1) htend

include hD₀_map hq_map in
/-- Unitary conjugation intertwines the contraction semigroups of closable forms. -/
theorem closableFormSemigroup_unitaryConj (t : ℝ≥0) (y : H') :
    U (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t (U.symm y)) =
      closableFormSemigroup q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable t y := by
  let S := realFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  let S' := realFormSemigroup q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable
  let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  let A' := closableFormOp q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable
  have heq_op : LinearPMap.unitaryConj U A = A' :=
    unitaryConj_closableFormOp U q₀ hq₀_herm hq₀_nonneg q₀' hq₀'_herm hq₀'_nonneg
      hD₀_map hq_map hD₀ hq₀_closable hD₀' hq₀'_closable
  have hgen : S.generator = (-A).restrictScalars ℝ :=
    realFormSemigroup_generator q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
  have hgen' : S'.generator = (-A').restrictScalars ℝ :=
    realFormSemigroup_generator q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable
  let U_real : H →L[ℝ] H' := U.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hon : ∀ x : A.domain,
      U (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t (x : H)) =
        closableFormSemigroup q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable t (U (x : H)) := by
    intro x
    have hxS : (x : H) ∈ S.domain := by
      rw [← S.generator_domain, hgen, LinearPMap.mem_restrictScalars_domain]; exact x.2
    obtain ⟨_, v', hv'_cont, hv'⟩ :=
      (TauCeti.Semigroups.isClassicalSolution_iff.mp
        (S.isClassicalSolution_realOperator ⟨(x : H), hxS⟩))
    let u : ℝ → H' := fun r ↦ U (S.realOperator r (x : H))
    let u' : ℝ → H' := fun r ↦ U (v' r)
    have hcl : TauCeti.Semigroups.IsClassicalSolution S'.generator (U (x : H)) u := by
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨by simp [u], u', U.continuous.comp_continuousOn hv'_cont, fun r hr ↦ ?_⟩
      obtain ⟨hmem, hderiv, heqv⟩ := hv' r hr
      have hmemA : S.realOperator r (x : H) ∈ A.domain := by
        rwa [hgen, LinearPMap.mem_restrictScalars_domain] at hmem
      have hmemU : u r ∈ (LinearPMap.unitaryConj U A).domain :=
        LinearPMap.mem_unitaryConj_domain_iff.mpr (by simpa [u] using hmemA)
      have hmemA' : u r ∈ A'.domain := heq_op ▸ hmemU
      have hmemS' : u r ∈ S'.generator.domain := by
        rw [hgen', LinearPMap.mem_restrictScalars_domain]; exact hmemA'
      refine ⟨hmemS', U_real.hasFDerivAt.comp_hasDerivWithinAt r hderiv, ?_⟩
      change U (v' r) = S'.generator ⟨u r, hmemS'⟩
      have h1 : v' r = -A ⟨S.realOperator r (x : H), hmemA⟩ := by
        rw [heqv]; exact LinearPMap.congr_fun_restrictScalars ℝ hgen hmem hmemA
      have h2 : S'.generator ⟨u r, hmemS'⟩ = -A' ⟨u r, hmemA'⟩ :=
        LinearPMap.congr_fun_restrictScalars ℝ hgen' hmemS' hmemA'
      have hconj : (LinearPMap.unitaryConj U A) ⟨u r, hmemU⟩ = A' ⟨u r, hmemA'⟩ := by
        apply (LinearPMap.ext_iff.mp heq_op).2
      rw [h1, h2, map_neg U, neg_inj, ← hconj]
      exact (LinearPMap.unitaryConj_apply_map U A ⟨S.realOperator r (x : H), hmemA⟩).symm
    have heq_t := hcl.eq_realOperator (NNReal.coe_nonneg t)
    dsimp only [u] at heq_t
    rw [S.realOperator_coe, S'.realOperator_coe] at heq_t
    exact heq_t
  let F₁ : H →L[ℂ] H' :=
    (U : H →L[ℂ] H').comp (closableFormSemigroup q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable t)
  let F₂ : H →L[ℂ] H' :=
    (closableFormSemigroup q₀' hq₀'_herm hq₀'_nonneg hD₀' hq₀'_closable t).comp (U : H →L[ℂ] H')
  have hagree : F₁ = F₂ := ContinuousLinearMap.ext fun z ↦
    congrFun (F₁.continuous.ext_on (dense_closableFormOp_domain q₀ hq₀_herm hq₀_nonneg hD₀
      hq₀_closable) F₂.continuous fun w hw ↦ hon ⟨w, hw⟩) z
  exact (congrArg (fun T : H →L[ℂ] H' ↦ T (U.symm y)) hagree).trans (by simp [F₂])

end CompleteConjugation

end UnitaryConjugation

section SubordinateClosableMaps

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D₀ : Submodule ℂ H}

omit [CompleteSpace H] in
/-- A linear map `T : D₀ →ₗ[ℂ] K` admitting a densely defined formal adjoint `S : D₂ →ₗ[ℂ] H`
yields a closable partial linear map `H →ₗ.[ℂ] K`. -/
theorem isClosable_of_adjoint {D₂ : Submodule ℂ K} (hD₂ : Dense (D₂ : Set K))
    (T : D₀ →ₗ[ℂ] K) (S : D₂ →ₗ[ℂ] H)
    (hadj : ∀ (u : D₀) (g : D₂), ⟪T u, (g : K)⟫_ℂ = ⟪(u : H), S g⟫_ℂ) :
    ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).IsClosable :=
  LinearPMap.IsFormalAdjoint.isClosable
    (T := ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K))
    (S := ({ domain := D₂, toFun := S } : K →ₗ.[ℂ] H))
    (fun u g ↦ hadj u g) hD₂

private theorem formSpace_seq_tendsto_closure
    {q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ}
    {hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u}
    {hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re}
    (T : D₀ →ₗ[ℂ] K) (hT_cl : ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).IsClosable)
    (hT_le : ∀ u : D₀, ‖T u‖ ^ 2 ≤ (q₀ u u).re)
    {x : FormSpace q₀ hq₀_herm hq₀_nonneg} {u : ℕ → FormCore q₀ hq₀_herm hq₀_nonneg}
    (hu : Tendsto (fun n ↦ (u n : FormSpace q₀ hq₀_herm hq₀_nonneg)) atTop (nhds x)) :
    ∃ hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈
        ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure.domain,
      Tendsto (fun n ↦ T (u n).val) atTop
        (nhds (({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure
          ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩)) := by
  let T_op : H →ₗ.[ℂ] K := { domain := D₀, toFun := T }
  have hnorm_diff : Tendsto (fun p : ℕ × ℕ ↦ ‖T (u p.1).val - T (u p.2).val‖ ^ 2)
      (atTop ×ˢ atTop) (nhds 0) := by
    have hdiff_u : Tendsto (fun p : ℕ × ℕ ↦
        ‖(u p.1 : FormSpace q₀ hq₀_herm hq₀_nonneg) -
          (u p.2 : FormSpace q₀ hq₀_herm hq₀_nonneg)‖ ^ 2) (atTop ×ˢ atTop) (nhds 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, zero_pow two_ne_zero] using
        (((hu.comp tendsto_fst).sub (hu.comp tendsto_snd)).norm).pow 2
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) hdiff_u
    rw [← map_sub, ← FormCore.val_sub, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq]
    exact (hT_le _).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hcauchy : CauchySeq (fun n ↦ T (u n).val) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_
    rw [← Filter.prod_atTop_atTop_eq]
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm_diff
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun p ↦ by
      rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hH_lim : Tendsto (fun n ↦ ((u n).val : H)) atTop
      (nhds (formEmbed q₀ hq₀_herm hq₀_nonneg x)) :=
    ((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.continuousAt.tendsto.comp hu).congr
      fun n ↦ formEmbed_coe (u n)
  have hgr : (formEmbed q₀ hq₀_herm hq₀_nonneg x, w) ∈ T_op.closure.graph := by
    rw [← SetLike.mem_coe, ← hT_cl.graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto (hH_lim.prodMk_nhds hw)
      (Eventually.of_forall fun n ↦ T_op.mem_graph_iff.mpr ⟨(u n).val, rfl, rfl⟩)
  obtain ⟨⟨y, hy⟩, hy_eq, hw_eq⟩ := T_op.closure.mem_graph_iff.mp hgr
  dsimp only at hy_eq hw_eq
  have hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈ T_op.closure.domain := hy_eq ▸ hy
  refine ⟨hx, ?_⟩
  have heq : T_op.closure ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩ = w := by
    rw [← hw_eq]; exact congrArg T_op.closure (Subtype.ext hy_eq.symm)
  rwa [heq]

private theorem exists_seq_formCore_tendsto {q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ}
    {hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u}
    {hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re}
    (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    ∃ v : ℕ → FormCore q₀ hq₀_herm hq₀_nonneg,
      Tendsto (fun n ↦ (v n : FormSpace q₀ hq₀_herm hq₀_nonneg)) atTop (nhds x) ∧
      Tendsto (fun n ↦ (q₀ (v n).val (v n).val).re) atTop
        (nhds (closedForm q₀ hq₀_herm hq₀_nonneg x x).re) := by
  obtain ⟨s, hs_mem, hs_lim⟩ := mem_closure_iff_seq_limit.mp
    (UniformSpace.Completion.denseRange_coe x)
  choose v hv using hs_mem
  have hv_lim : Tendsto (fun n ↦ (v n : FormSpace q₀ hq₀_herm hq₀_nonneg)) atTop (nhds x) :=
    hs_lim.congr fun n ↦ (hv n).symm
  refine ⟨v, hv_lim, ?_⟩
  have h := (hv_lim.norm.pow 2).sub
    ((((formEmbed q₀ hq₀_herm hq₀_nonneg).continuous.continuousAt.tendsto.comp
      hv_lim).norm).pow 2)
  rw [norm_sq_formSpace_eq x, add_sub_cancel_right] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, UniformSpace.Completion.norm_coe, FormCore.norm_sq_eq,
    formEmbed_coe, add_sub_cancel_right]

/-- Domain inclusion `dom(A^{1/2}) ≤ dom(T.closure)` and norm bound for a subordinate closable
linear map `T`. -/
theorem closure_domain_le_of_form_le (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
    (hD₀ : Dense (D₀ : Set H))
    (hq₀_closable : ∀ f : ℕ → D₀,
      Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
      Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
        (atTop ×ˢ atTop) (nhds 0) →
      Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))
    (T : D₀ →ₗ[ℂ] K) (hT_cl : ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).IsClosable)
    (hT_le : ∀ u : D₀, ‖T u‖ ^ 2 ≤ (q₀ u u).re) :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    (A.rpow hA hA_nn (1 / 2)).domain ≤
      ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure.domain := by
  intro A hA hA_nn u hu
  obtain ⟨x, rfl⟩ :=
    (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable u).mp hu
  obtain ⟨_, hv_lim, _⟩ := exists_seq_formCore_tendsto x
  exact (formSpace_seq_tendsto_closure T hT_cl hT_le hv_lim).1

theorem norm_sq_closure_le_of_form_le (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
    (T : D₀ →ₗ[ℂ] K) (hT_cl : ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).IsClosable)
    (hT_le : ∀ u : D₀, ‖T u‖ ^ 2 ≤ (q₀ u u).re) (x : FormSpace q₀ hq₀_herm hq₀_nonneg) :
    ∃ hx : formEmbed q₀ hq₀_herm hq₀_nonneg x ∈
        ({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure.domain,
      ‖({ domain := D₀, toFun := T } : H →ₗ.[ℂ] K).closure
          ⟨formEmbed q₀ hq₀_herm hq₀_nonneg x, hx⟩‖ ^ 2 ≤
        (closedForm q₀ hq₀_herm hq₀_nonneg x x).re := by
  obtain ⟨_, hv_lim, hq_lim⟩ := exists_seq_formCore_tendsto x
  obtain ⟨hx, hTw⟩ := formSpace_seq_tendsto_closure T hT_cl hT_le hv_lim
  exact ⟨hx, le_of_tendsto_of_tendsto ((hTw.norm).pow 2) hq_lim
    (Eventually.of_forall fun _ ↦ hT_le _)⟩

/-- Exact two-term form norm identity for `q₀ u u = ‖T₁ u‖^2 + ‖T₂ u‖^2`. -/
theorem norm_sq_rpow_half_eq_add_norm_sq_closure
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (q₀ : D₀ →ₗ⋆[ℂ] D₀ →ₗ[ℂ] ℂ)
    (hq₀_herm : ∀ u v : D₀, conj (q₀ u v) = q₀ v u)
    (hq₀_nonneg : ∀ u : D₀, 0 ≤ (q₀ u u).re)
    (hD₀ : Dense (D₀ : Set H))
    (hq₀_closable : ∀ f : ℕ → D₀,
      Tendsto (fun j ↦ (f j : H)) atTop (nhds 0) →
      Tendsto (fun p : ℕ × ℕ ↦ q₀ (f p.1 - f p.2) (f p.1 - f p.2))
        (atTop ×ˢ atTop) (nhds 0) →
      Tendsto (fun j ↦ q₀ (f j) (f j)) atTop (nhds 0))
    (T₁ : D₀ →ₗ[ℂ] K₁) (hT₁_cl : ({ domain := D₀, toFun := T₁ } : H →ₗ.[ℂ] K₁).IsClosable)
    (T₂ : D₀ →ₗ[ℂ] K₂) (hT₂_cl : ({ domain := D₀, toFun := T₂ } : H →ₗ.[ℂ] K₂).IsClosable)
    (hq_eq : ∀ u : D₀, (q₀ u u).re = ‖T₁ u‖ ^ 2 + ‖T₂ u‖ ^ 2)
    {u : H} :
    let A := closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA := isSelfAdjoint_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    let hA_nn := isNonnegative_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable
    ∀ hu : u ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ∃ (hu₁ : u ∈ ({ domain := D₀, toFun := T₁ } : H →ₗ.[ℂ] K₁).closure.domain)
        (hu₂ : u ∈ ({ domain := D₀, toFun := T₂ } : H →ₗ.[ℂ] K₂).closure.domain),
        ‖A.rpow hA hA_nn (1 / 2) ⟨u, hu⟩‖ ^ 2 =
          ‖({ domain := D₀, toFun := T₁ } : H →ₗ.[ℂ] K₁).closure ⟨u, hu₁⟩‖ ^ 2 +
            ‖({ domain := D₀, toFun := T₂ } : H →ₗ.[ℂ] K₂).closure ⟨u, hu₂⟩‖ ^ 2 := by
  intro A hA hA_nn hu
  obtain ⟨x, rfl⟩ :=
    (mem_rpow_half_closableFormOp_domain_iff q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable u).mp hu
  obtain ⟨v, hv_lim, hq_lim⟩ := exists_seq_formCore_tendsto x
  have hT₁_le : ∀ w : D₀, ‖T₁ w‖ ^ 2 ≤ (q₀ w w).re := fun w ↦ by
    rw [hq_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hT₂_le : ∀ w : D₀, ‖T₂ w‖ ^ 2 ≤ (q₀ w w).re := fun w ↦ by
    rw [hq_eq]; exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨hu₁, hlim₁⟩ := formSpace_seq_tendsto_closure T₁ hT₁_cl hT₁_le hv_lim
  obtain ⟨hu₂, hlim₂⟩ := formSpace_seq_tendsto_closure T₂ hT₂_cl hT₂_le hv_lim
  refine ⟨hu₁, hu₂, ?_⟩
  rw [norm_sq_rpow_half_closableFormOp q₀ hq₀_herm hq₀_nonneg hD₀ hq₀_closable x]
  have hsum_lim := ((hlim₁.norm).pow 2).add ((hlim₂.norm).pow 2)
  exact tendsto_nhds_unique hq_lim (hsum_lim.congr fun n ↦ (hq_eq (v n).val).symm)

end SubordinateClosableMaps

end Papers.arxiv_2510_15546

end
