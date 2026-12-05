module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Puchert, Marcel Schmidt, "Nonlinear
   resistance forms", arXiv:2507.03426v1, https://arxiv.org/abs/2507.03426. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2507_03426.Defs

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Lower Semicontinuity, Reflexivity, and Completeness of Modular Topologies

Formalization of Section 2.2 of *Nonlinear resistance forms* by Simon Puchert and Marcel Schmidt
(`arXiv:2507.03426v1`), proved under standard Lean axioms.

## Source correspondence

Read against `25_nonlinear_resistance_forms_2.tex`
(`arXiv:2507.03426v1`), Section 2.2 (lines 704--880): Lemma 2.10, Lemma 2.11, Theorem 2.12,
Remark 2.13, Theorem 2.14 (`\label{theorem:two imply the third}`), and Remark 2.15.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_03426

open Filter Set Topology
open scoped ENNReal NNReal Uniformity

private lemma lsc_le_liminf {α ι : Type*} [TopologicalSpace α] {f : α → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {l : Filter ι} {u : ι → α} {x : α} (hu : Tendsto u l (𝓝 x)) :
    f x ≤ liminf (fun i ↦ f (u i)) l := by
  rcases eq_or_neBot l with rfl | _; · simp
  exact le_of_forall_lt_imp_le_of_dense fun a ha ↦ Filter.le_liminf_of_le (by isBoundedDefault)
    (Eventually.mono (hu ((hf.isOpen_preimage a).mem_nhds ha)) fun _ h ↦ h.le)

private lemma add_mem_modularCone_of_sub_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : V → ℝ≥0∞} (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) {x : V}
    (a : hρ.modularConeSubmodule hsym) {R : ℝ≥0∞} (hR : R < ⊤)
    (hle : Convex.luxemburgFunctional ρ (x - (a : V)) ≤ R) :
    x ∈ hρ.modularConeSubmodule hsym := by
  simpa [sub_add_cancel] using (hρ.modularConeSubmodule hsym).add_mem
    ((hρ.mem_modularConeSubmodule hsym).mpr
      ((hρ.luxemburgFunctional_lt_top_iff _).mp (hle.trans_lt hR))) a.2

/-! ### 1. Reflexivity via Local Completion and Norm/Weak Lower Semicontinuity -/

section ReflexivityAndWeakLSC

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ρ : V → ℝ≥0∞}

private def localCompletionLiftDual (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (φ : StrongDual ℝ (hρ.LuxemburgModule hsym)) :
    StrongDual ℝ (hρ.luxemburgSeminorm hsym).LocalCompletion :=
  (hρ.luxemburgSeminorm hsym).localCompletionLift
    (φ.toLinearMap.comp (hρ.toLuxemburgModule hsym).toLinearMap) ‖φ‖ fun y ↦ by
      rw [hρ.luxemburgSeminorm_apply hsym, ← hρ.coe_toLuxemburgModule hsym y,
        ← hρ.norm_luxemburgModule]; exact φ.le_opNorm _

private lemma localCompletionLiftDual_apply (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (φ : StrongDual ℝ (hρ.LuxemburgModule hsym))
    (y : hρ.modularConeSubmodule hsym) :
    localCompletionLiftDual hρ hsym φ ((hρ.luxemburgSeminorm hsym).toLocalCompletion y) =
      φ (hρ.toLuxemburgModule hsym y) :=
  (hρ.luxemburgSeminorm hsym).localCompletionLift_apply_toLocalCompletion _ ‖φ‖ _ y

/-- A symmetric grounded convex modular functional $\varrho$ is reflexive if and only if the
canonical bidual evaluation map of its local Luxemburg Banach completion
`(hρ.luxemburgSeminorm hsym).LocalCompletion` is surjective. -/
theorem isReflexiveModular_iff_surjective_inclusionInDoubleDual
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    IsReflexiveModular hρ hsym ↔ Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (hρ.luxemburgSeminorm hsym).LocalCompletion) := by
  let E₀ := hρ.LuxemburgModule hsym; let p := hρ.luxemburgSeminorm hsym; let Eb := p.LocalCompletion
  let j : E₀ →L[ℝ] Eb := LinearMap.mkContinuous
    (p.toLocalCompletion.comp (hρ.toLuxemburgModule hsym).symm.toLinearMap) 1 fun x ↦ by
      rw [one_mul]; change ‖p.toLocalCompletion ((hρ.toLuxemburgModule hsym).symm x)‖ ≤ ‖x‖
      rw [Seminorm.norm_toLocalCompletion, hρ.luxemburgSeminorm_apply hsym, hρ.norm_luxemburgModule]
      rfl
  have hj (y : hρ.modularConeSubmodule hsym) :
      j (hρ.toLuxemburgModule hsym y) = p.toLocalCompletion y := by
    change p.toLocalCompletion
      ((hρ.toLuxemburgModule hsym).symm (hρ.toLuxemburgModule hsym y)) = _
    rw [LinearEquiv.symm_apply_apply]
  let eDual : StrongDual ℝ Eb ≃L[ℝ] StrongDual ℝ E₀ := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.precomp ℝ j) (LinearMap.mkContinuous
      { toFun := localCompletionLiftDual hρ hsym
        map_add' := fun φ₁ φ₂ ↦ (p.localCompletionLift_unique _ _ _ fun y ↦ by
          change (localCompletionLiftDual hρ hsym φ₁ + localCompletionLiftDual hρ hsym φ₂)
            (p.toLocalCompletion y) = _; rw [add_apply, localCompletionLiftDual_apply,
              localCompletionLiftDual_apply]; rfl).symm
        map_smul' := fun c φ ↦ (p.localCompletionLift_unique _ _ _ fun y ↦ by
          change (c • localCompletionLiftDual hρ hsym φ) (p.toLocalCompletion y) = _
          rw [smul_apply, localCompletionLiftDual_apply]; rfl).symm } 1 fun φ ↦ by
      rw [one_mul]; change ‖localCompletionLiftDual hρ hsym φ‖ ≤ ‖φ‖
      exact p.norm_localCompletionLift_le _ ‖φ‖ (norm_nonneg φ) _)
    (fun ψ ↦ by change localCompletionLiftDual hρ hsym _ = ψ; exact
      (p.localCompletionLift_unique _ _ _ fun y ↦ congrArg ψ (hj y).symm).symm)
    fun φ ↦ by ext x; obtain ⟨y, rfl⟩ := (hρ.toLuxemburgModule hsym).surjective x; change
      localCompletionLiftDual hρ hsym φ (j (hρ.toLuxemburgModule hsym y)) = _; rw [hj,
        localCompletionLiftDual_apply]
  let eB : StrongDual ℝ (StrongDual ℝ Eb) ≃L[ℝ] StrongDual ℝ (StrongDual ℝ E₀) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.precomp ℝ eDual.symm.toContinuousLinearMap)
      (ContinuousLinearMap.precomp ℝ eDual.toContinuousLinearMap)
      (fun Φ ↦ by ext χ; exact congrArg Φ (eDual.left_inv χ))
      fun Ψ ↦ by ext φ; exact congrArg Ψ (eDual.right_inv φ)
  have hcomm (x : E₀) : eB (NormedSpace.inclusionInDoubleDual ℝ Eb (j x)) =
      NormedSpace.inclusionInDoubleDual ℝ E₀ x := by
    ext φ; change NormedSpace.inclusionInDoubleDual ℝ Eb (j x) (eDual.symm φ) = φ x
    rw [NormedSpace.dual_def]; exact congrArg (fun f : StrongDual ℝ E₀ ↦ f x)
      (eDual.apply_symm_apply φ)
  have hrange : eB '' Set.range (NormedSpace.inclusionInDoubleDual ℝ Eb ∘ j) =
      Set.range (NormedSpace.inclusionInDoubleDual ℝ E₀) := Set.ext fun Ψ ↦
    ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (hcomm x).symm⟩,
     by rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, hcomm x⟩⟩
  rw [isReflexiveModular_iff]; refine ⟨fun hdense ↦ ?_, fun hsurj ↦ ?_⟩
  · have hdense' : DenseRange (NormedSpace.inclusionInDoubleDual ℝ Eb ∘ j) := fun Φ ↦ by
      rw [DenseRange, ← hrange] at hdense
      have hmem : eB.toHomeomorph Φ ∈ closure (eB.toHomeomorph '' _) := hdense (eB Φ)
      rw [← eB.toHomeomorph.image_closure] at hmem; obtain ⟨_, _, hΨeq⟩ := hmem
      rwa [← eB.injective hΨeq]
    rw [← Set.range_eq_univ, ← (show IsClosed (Set.range (NormedSpace.inclusionInDoubleDual ℝ Eb))
      from (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ)
        (E := Eb)).isometry.isUniformInducing.isComplete_range.isClosed).closure_eq]
    exact (hdense'.mono (Set.range_comp_subset_range _ _)).closure_eq
  · have hc := (hsurj.denseRange.comp
      (p.denseRange_toLocalCompletion.mono (by rintro _ ⟨y, rfl⟩; exact
        ⟨hρ.toLuxemburgModule hsym y, hj y⟩))
      (NormedSpace.inclusionInDoubleDual ℝ Eb).continuous).closure_range
    rw [DenseRange, ← hrange]; intro Ψ; change Ψ ∈ closure (eB.toHomeomorph '' _)
    rw [← eB.toHomeomorph.image_closure, hc, Set.image_univ_of_surjective
      eB.toHomeomorph.surjective]; trivial

/-- For any $C \in [0, \infty]$, the sublevel set $\{y \in M(\varrho) \mid \varrho(y) \le C\}$
is convex in `hρ.LuxemburgModule hsym`. -/
theorem convex_setOf_luxemburgModule_le (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (C : ℝ≥0∞) :
    Convex ℝ {y : hρ.LuxemburgModule hsym | ρ (y : V) ≤ C} := fun _ hx _ hy _ _ ha hb hab ↦
  (hρ.convex_combo ha hb hab).trans ((add_le_add (mul_le_mul_of_nonneg_left hx bot_le)
    (mul_le_mul_of_nonneg_left hy bot_le)).trans_eq (by
      rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]))

/-- If $\varrho$ is radially left-continuous, then every sublevel set
$\{y \in M(\varrho) \mid \varrho(y) \le C\}$ is closed in `hρ.LuxemburgModule hsym`. -/
theorem isClosed_setOf_luxemburgModule_le (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hlc : Convex.IsLeftContinuous ρ) (C : ℝ≥0∞) :
    IsClosed {y : hρ.LuxemburgModule hsym | ρ (y : V) ≤ C} := by
  rcases eq_or_ne C ⊤ with rfl | hCtop; · simp
  refine isClosed_iff_forall_filter.mpr fun x l _ hle hx ↦ ?_
  have hne : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot 1
  refine le_of_tendsto_of_tendsto ((Convex.isLeftContinuous_iff ρ).mp hlc (x : V)) (by
    simpa using ((ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 1)
      (Or.inr hCtop)).add ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id :
        Continuous fun θ : ℝ ↦ 1 - θ)).tendsto 1)).mono_left nhdsWithin_le_nhds)
    (Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun θ ⟨hθ0, hθ1⟩ ↦ ?_)
  obtain ⟨y, hy_b, hy_c⟩ := Filter.Eventually.exists (Filter.inter_mem
    (hx (Metric.ball_mem_nhds x (div_pos (sub_pos.mpr hθ1) hθ0))) (le_principal_iff.mp hle))
  let z : hρ.LuxemburgModule hsym := (θ / (1 - θ)) • (x - y)
  have hρz : ρ (z : V) ≤ 1 := (hρ.le_one_iff_luxemburgFunctional_le_one hlc (z : V)).mpr (by
    have hfin := (hρ.luxemburgFunctional_lt_top_iff _).mpr (hρ.coe_luxemburgModule_mem hsym z)
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_one, ← hρ.norm_luxemburgModule hsym z,
      norm_smul, Real.norm_of_nonneg (div_nonneg hθ0.le (sub_pos.mpr hθ1).le)]
    exact ENNReal.ofReal_le_ofReal ((mul_lt_mul_of_pos_left (by simpa [dist_eq_norm,
      norm_sub_rev] using hy_b) (div_pos hθ0 (sub_pos.mpr hθ1))).trans_eq
        (by field_simp [hθ0.ne', (sub_pos.mpr hθ1).ne'])).le)
  have hid : θ • (x : V) = θ • (y : V) + (1 - θ) • (z : V) := by
    change θ • (x : V) = θ • (y : V) + (1 - θ) • ((θ / (1 - θ)) • ((x : V) - (y : V)))
    rw [smul_smul, mul_div_cancel₀ _ (sub_pos.mpr hθ1).ne']; module
  simpa [hid] using (hρ.convex_combo hθ0.le (sub_pos.mpr hθ1).le (by ring)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hy_c bot_le) (mul_le_mul_of_nonneg_left hρz bot_le))

/-- When $\varrho$ is radially left-continuous, $\varrho$ is lower semicontinuous with respect to
the Luxemburg seminorm topology on `hρ.LuxemburgModule hsym`. -/
theorem lowerSemicontinuous_luxemburgModule (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hlc : Convex.IsLeftContinuous ρ) :
    LowerSemicontinuous (fun y : hρ.LuxemburgModule hsym ↦ ρ (y : V)) :=
  lowerSemicontinuous_iff_isClosed_preimage.mpr (isClosed_setOf_luxemburgModule_le hρ hsym hlc)

private lemma weak_mem_of_convex_isClosed {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {l : Filter ι} {u : ι → E} {x : E} {s : Set E} (hs_conv : Convex ℝ s)
    (hs_cl : IsClosed s) (hweak : ∀ φ : E →L[ℝ] ℝ, Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x)))
    (hfreq : ∃ᶠ i in l, u i ∈ s) : x ∈ s := by
  by_contra hnot; obtain ⟨φ, _, hxt, hsep⟩ := geometric_hahn_banach_point_closed hs_conv hs_cl hnot
  obtain ⟨i, hi1, hi2⟩ := (((hweak φ).eventually (Iio_mem_nhds hxt)).and_frequently hfreq).exists
  exact lt_irrefl (φ (u i)) (hi1.trans (hsep (u i) hi2))

/-- Weak lower semicontinuity of $\varrho$ on `(M(ρ), ‖·‖_L)` when $\varrho$ is radially
left-continuous. -/
theorem le_liminf_of_weak_tendsto (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlc : Convex.IsLeftContinuous ρ) {ι : Type*} {l : Filter ι}
    {u : ι → hρ.LuxemburgModule hsym} {x : hρ.LuxemburgModule hsym}
    (hweak : ∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ, Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x))) :
    ρ (x : V) ≤ liminf (fun i ↦ ρ (u i : V)) l := by
  rcases eq_or_neBot l with rfl | _; · simp
  by_contra! hlt; obtain ⟨C, hlim, hxC⟩ := exists_between hlt
  exact hxC.not_ge (weak_mem_of_convex_isClosed (convex_setOf_luxemburgModule_le hρ hsym C)
    (isClosed_setOf_luxemburgModule_le hρ hsym hlc C) hweak
    ((Filter.frequently_lt_of_liminf_lt (h := hlim)).mono fun _ h ↦ h.le))

/-- Weak lower semicontinuity of the seminorm on a real seminormed space in threshold form. -/
theorem norm_le_of_weak_tendsto_of_frequently_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} {u : ι → E} {x : E} {C : ℝ}
    (hweak : ∀ φ : E →L[ℝ] ℝ, Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x)))
    (hfreq : ∃ᶠ i in l, ‖u i‖ ≤ C) : ‖x‖ ≤ C := by
  simpa [Metric.mem_closedBall, dist_zero_right] using weak_mem_of_convex_isClosed
    (convex_closedBall (0 : E) C) Metric.isClosed_closedBall hweak
    (hfreq.mono fun i hi ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hi)

/-- Weak lower semicontinuity of the Luxemburg functional on `(M(ρ), ‖·‖_L)`. -/
theorem luxemburgFunctional_le_liminf_of_weak_tendsto (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) {ι : Type*} {l : Filter ι}
    {u : ι → hρ.LuxemburgModule hsym} {x : hρ.LuxemburgModule hsym}
    (hweak : ∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ, Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x))) :
    Convex.luxemburgFunctional ρ (x : V) ≤
      liminf (fun i ↦ Convex.luxemburgFunctional ρ (u i : V)) l := by
  rcases eq_or_neBot l with rfl | _; · simp
  by_contra! hlt; obtain ⟨C, hlim, hxC⟩ := exists_between hlt
  have hle := norm_le_of_weak_tendsto_of_frequently_le hweak
    ((Filter.frequently_lt_of_liminf_lt (h := hlim)).mono fun i hi ↦ by
      rw [hρ.norm_luxemburgModule hsym]; exact ENNReal.toReal_mono hxC.ne_top hi.le)
  have hfin := (hρ.luxemburgFunctional_lt_top_iff _).mpr (hρ.coe_luxemburgModule_mem hsym x)
  rw [hρ.norm_luxemburgModule hsym, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_toReal hxC.ne_top] at hle; exact hxC.not_ge hle

end ReflexivityAndWeakLSC

/-! ### 2. Lemma 2.10: Weak Convergence of Bounded Ambiently Convergent Nets -/

section WeakConvergenceLemma

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [LocallyConvexSpace ℝ V] [T2Space V] {ρ : V → ℝ≥0∞}

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyConvexSpace ℝ V] [T2Space V] in
private lemma luxemburgFunctional_sub_le_of_liminf {ι : Type*} {l : Filter ι} [NeBot l]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    {u : ι → hρ.modularConeSubmodule hsym} {x : V} {a : hρ.modularConeSubmodule hsym} {ε : ℝ}
    (hlim : Convex.luxemburgFunctional ρ (x - (a : V)) ≤
      liminf (fun i ↦ Convex.luxemburgFunctional ρ ((u i : V) - (a : V))) l)
    (hev : ∀ᶠ i in l, ‖hρ.toLuxemburgModule hsym (u i - a)‖ ≤ ε) :
    Convex.luxemburgFunctional ρ (x - (a : V)) ≤ ENNReal.ofReal ε := by
  refine hlim.trans (Filter.liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [hev] with i hi; rw [hρ.norm_luxemburgModule hsym, hρ.coe_toLuxemburgModule] at hi
  have hfin : Convex.luxemburgFunctional ρ ((u i : V) - (a : V)) < ⊤ :=
    (hρ.luxemburgFunctional_lt_top_iff _).mpr ((hρ.mem_modularConeSubmodule hsym).mp (u i - a).2)
  change Convex.luxemburgFunctional ρ ((u i : V) - (a : V)) ≤ ENNReal.ofReal ε
  rw [← ENNReal.ofReal_toReal hfin.ne]; exact ENNReal.ofReal_le_ofReal hi

private lemma weak_tendsto_ultrafilter_of_bounded (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hrefl : IsReflexiveModular hρ hsym)
    (h_alt : LowerSemicontinuous (Convex.luxemburgFunctional ρ) ∨
      CompleteSpace (FormDomainModule hρ hsym))
    {ι : Type*} (𝒰 : Ultrafilter ι) {u : ι → hρ.modularConeSubmodule hsym} {x : V} {C : ℝ}
    (hC : ∀ᶠ i in (𝒰 : Filter ι), ‖hρ.toLuxemburgModule hsym (u i)‖ ≤ C)
    (hx_lim : Tendsto (fun i ↦ (u i : V)) (𝒰 : Filter ι) (𝓝 x)) :
    ∃ hx : x ∈ hρ.modularConeSubmodule hsym,
      ∀ ψ : (hρ.luxemburgSeminorm hsym).LocalCompletion →L[ℝ] ℝ,
        Tendsto (fun i ↦ ψ ((hρ.luxemburgSeminorm hsym).toLocalCompletion (u i)))
          (𝒰 : Filter ι) (𝓝 (ψ ((hρ.luxemburgSeminorm hsym).toLocalCompletion ⟨x, hx⟩))) := by
  let p := hρ.luxemburgSeminorm hsym; let Eb := p.LocalCompletion; let j := p.toLocalCompletion
  have hj_norm (y) : ‖j y‖ = ‖hρ.toLuxemburgModule hsym y‖ := by
    rw [Seminorm.norm_toLocalCompletion, hρ.luxemburgSeminorm_apply hsym,
      hρ.norm_luxemburgModule, hρ.coe_toLuxemburgModule]
  obtain ⟨wbar, _, hwbar⟩ := (NormedSpace.isCompact_closure_of_isBounded ℝ Eb
    (toWeakSpace ℝ Eb '' Metric.closedBall (0 : Eb) C)
    (by rw [(toWeakSpace ℝ Eb).injective.preimage_image]; exact Metric.isBounded_closedBall)
    fun φ _ ↦ let ⟨w, hw⟩ := (isReflexiveModular_iff_surjective_inclusionInDoubleDual
      hρ hsym).mp hrefl (WeakDual.toStrongDual φ)
      ⟨toWeakSpace ℝ Eb w, WeakDual.toStrongDual.injective hw⟩).ultrafilter_le_nhds
    (𝒰.map (fun i ↦ toWeakSpace ℝ Eb (j (u i)))) (le_principal_iff.mpr (mem_map.mpr
      (hC.mono fun i hi ↦ subset_closure ⟨j (u i), by simpa [hj_norm] using hi, rfl⟩)))
  let xbar : Eb := (toWeakSpace ℝ Eb).symm wbar
  have hweak_xbar (ψ : Eb →L[ℝ] ℝ) : Tendsto (fun i ↦ ψ (j (u i))) 𝒰 (𝓝 (ψ xbar)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ Eb).flip ψ).tendsto wbar).comp hwbar
  let κ := {q : (Set ι)ᵒᵈ × ℕ // OrderDual.ofDual q.1 ∈ (𝒰 : Filter ι)}
  have hκ_dir : IsDirected κ (· ≤ ·) := ⟨fun q₁ q₂ ↦ ⟨⟨(OrderDual.toDual
    (OrderDual.ofDual q₁.1.1 ∩ OrderDual.ofDual q₂.1.1), max q₁.1.2 q₂.1.2), inter_mem q₁.2 q₂.2⟩,
    ⟨inter_subset_left, le_max_left _ _⟩, ⟨inter_subset_right, le_max_right _ _⟩⟩⟩
  have hκ_ne : Nonempty κ := ⟨⟨(OrderDual.toDual Set.univ, 0), univ_mem⟩⟩
  choose z hz_hull hz_norm using fun q : κ ↦ show
      ∃ z ∈ convexHull ℝ (u '' OrderDual.ofDual q.1.1), ‖j z - xbar‖ < 1 / ((q.1.2 : ℝ) + 1) by
    have hcl := weak_mem_of_convex_isClosed (convex_convexHull ℝ (j '' (u '' OrderDual.ofDual
      q.1.1))).closure isClosed_closure hweak_xbar (Eventually.frequently (Eventually.mono q.2
        fun i hi ↦ subset_closure (subset_convexHull ℝ _ ⟨u i, ⟨i, hi, rfl⟩, rfl⟩)))
    rw [← LinearMap.image_convexHull] at hcl; obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp hcl (1 / ((q.1.2 : ℝ) + 1)) (by positivity)
    exact ⟨z, hz, by simpa [dist_eq_norm, norm_sub_rev] using hd⟩
  have hz_bar : Tendsto (fun q : κ ↦ j (z q)) atTop (𝓝 xbar) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine eventually_atTop.mpr ⟨⟨(OrderDual.toDual Set.univ, N), univ_mem⟩, fun q hq ↦ ?_⟩
      rw [dist_eq_norm]; exact (hz_norm q).trans ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hq.2 1)).trans_lt hN)
  have hz_V : Tendsto (fun q : κ ↦ (z q : V)) atTop (𝓝 x) :=
    tendsto_iff_forall_eventually_mem.mpr fun W hW ↦ by
      obtain ⟨U, ⟨hU0, hUconv⟩, hUW⟩ := (LocallyConvexSpace.convex_basis_zero ℝ V).mem_iff.mp
        ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW))
      refine eventually_atTop.mpr ⟨⟨(OrderDual.toDual ((fun i ↦ (u i : V) - x) ⁻¹' U), 0),
        hx_lim ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (by simpa using hU0))⟩, fun q hq ↦ ?_⟩
      obtain ⟨v, hvU, hvx⟩ := convexHull_min (by rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact
        ⟨(u i : V) - x, hq.1 hi, by simp⟩) (hUconv.vadd x) ((LinearMap.image_convexHull
          (hρ.modularConeSubmodule hsym).subtype _).subset ⟨z q, hz_hull q, rfl⟩)
      exact (show x + v = (z q : V) from hvx) ▸ hUW hvU
  suffices h : ∃ hx : x ∈ hρ.modularConeSubmodule hsym, j ⟨x, hx⟩ = xbar from ⟨h.1, fun ψ ↦ by
    change Tendsto (fun i ↦ ψ (j (u i))) 𝒰 (𝓝 (ψ (j ⟨x, h.1⟩))); simpa [h.2] using hweak_xbar ψ⟩
  rcases h_alt with hlscL | hcompE
  · have hsub_bd (ε : ℝ) (hε : 0 < ε) : ∃ K : κ, ∀ q ≥ K,
        Convex.luxemburgFunctional ρ (x - (z q : V)) ≤ ENNReal.ofReal ε := by
      obtain ⟨S, hS, hSball⟩ := (Metric.cauchy_iff.mp hz_bar.cauchy_map).2 ε hε
      obtain ⟨K, hK⟩ := mem_atTop_sets.mp (mem_map.mp hS)
      exact ⟨K, fun q₁ hq₁ ↦ luxemburgFunctional_sub_le_of_liminf hρ hsym
        (lsc_le_liminf hlscL (hz_V.sub tendsto_const_nhds)) ((eventually_ge_atTop K).mono
          fun q₂ hq₂ ↦ (show ‖hρ.toLuxemburgModule hsym (z q₂ - z q₁)‖ =
            dist (j (z q₂)) (j (z q₁)) by rw [dist_eq_norm, ← map_sub, hj_norm]) ▸
            (hSball _ (hK q₂ hq₂) _ (hK q₁ hq₁)).le)⟩
    obtain ⟨K₀, hK₀⟩ := hsub_bd 1 zero_lt_one
    refine ⟨add_mem_modularCone_of_sub_le hρ hsym (z K₀) ENNReal.ofReal_lt_top (hK₀ K₀ le_rfl),
      tendsto_nhds_unique (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) hz_bar⟩
    obtain ⟨K₁, hK₁⟩ := hsub_bd (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨K₁, fun q₁ hq₁ ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev, ← map_sub, Seminorm.norm_toLocalCompletion,
      hρ.luxemburgSeminorm_apply hsym]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hK₁ q₁ hq₁)).trans_lt (by linarith)
  · let zhat : κ → FormDomainModule hρ hsym := fun q ↦ toFormDomainModule hρ hsym (z q)
    have hcV : @Cauchy V (IsTopologicalAddGroup.rightUniformSpace V)
        (Filter.map (formDomainToAmbientCLM hρ hsym) (Filter.map zhat atTop)) := by
      rw [Filter.map_map, show formDomainToAmbientCLM hρ hsym ∘ zhat = fun q ↦ (z q : V) from
        funext fun q ↦ by simp [zhat]]
      let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V; exact hz_V.cauchy_map
    have hcL : Cauchy (Filter.map (formDomainToLuxemburgCLM hρ hsym) (Filter.map zhat atTop)) := by
      rw [Filter.map_map]; refine Metric.cauchy_iff.mpr ⟨map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨S, hS, hSball⟩ := (Metric.cauchy_iff.mp hz_bar.cauchy_map).2 ε hε
      obtain ⟨K₁, hK₁⟩ := mem_atTop_sets.mp (mem_map.mp hS)
      refine ⟨_, image_mem_map (eventually_ge_atTop K₁), fun _ ⟨q₁, hq₁, h1⟩ _ ⟨q₂, hq₂, h2⟩ ↦ ?_⟩
      rw [← h1, ← h2, dist_eq_norm]; dsimp only [Function.comp_def]
      rw [← map_sub, norm_formDomainToLuxemburgCLM, show ((zhat q₁ - zhat q₂ :
        FormDomainModule hρ hsym) : V) = ((z q₁ - z q₂ : hρ.modularConeSubmodule hsym) : V) from by
          rw [← formDomainToAmbientCLM_apply, map_sub, formDomainToAmbientCLM_apply,
            formDomainToAmbientCLM_apply]; simp [zhat],
        ← hρ.coe_toLuxemburgModule, ← hρ.norm_luxemburgModule, ← hj_norm, map_sub, ← dist_eq_norm]
      exact hSball _ (hK₁ q₁ hq₁) _ (hK₁ q₂ hq₂)
    obtain ⟨xhat, hxhat⟩ := hcompE.complete ((cauchy_formDomainModule_iff hρ hsym _).mpr ⟨hcV, hcL⟩)
    have hxhat_lim := (tendsto_formDomainModule_iff hρ hsym).mp hxhat
    have hx_eq : x = (xhat : V) := tendsto_nhds_unique hz_V (by simpa [zhat] using hxhat_lim.1)
    refine ⟨hx_eq ▸ xhat.toModular.2, tendsto_nhds_unique (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
      hz_bar⟩
    filter_upwards [(Metric.tendsto_nhds.mp hxhat_lim.2) ε hε] with q hq
    rw [dist_eq_norm, ← map_sub, Seminorm.norm_toLocalCompletion, hρ.luxemburgSeminorm_apply hsym,
      show ((z q - ⟨x, hx_eq ▸ xhat.toModular.2⟩ : hρ.modularConeSubmodule hsym) : V) =
        ((zhat q - xhat : FormDomainModule hρ hsym) : V) from by
          change (z q : V) - x = (zhat q : V) - (xhat : V); simp [zhat, hx_eq],
      ← norm_formDomainToLuxemburgCLM, map_sub, ← dist_eq_norm]; exact hq

/-- **Lemma 2.10** (net-in-`M(ρ)` form): if $\varrho$ is symmetric and reflexive, and either
`Convex.luxemburgFunctional ρ` is lower semicontinuous on $V$ or `FormDomainModule hρ hsym` is
complete, then every Luxemburg-bounded net in $M(\varrho)$ converging in $V$ to $x \in V$ satisfies
$x \in M(\varrho)$ and converges weakly to $x$ in $(M(\varrho), \|\cdot\|_L)$. -/
theorem weak_tendsto_of_bounded_tendsto (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hrefl : IsReflexiveModular hρ hsym)
    (h_alt : LowerSemicontinuous (Convex.luxemburgFunctional ρ) ∨
      CompleteSpace (FormDomainModule hρ hsym))
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → hρ.modularConeSubmodule hsym} {x : V}
    (hbd : ∃ C : ℝ, ∀ᶠ i in l, ‖hρ.toLuxemburgModule hsym (u i)‖ ≤ C)
    (hx_lim : Tendsto (fun i ↦ (u i : V)) l (𝓝 x)) :
    ∃ hx : x ∈ hρ.modularConeSubmodule hsym,
      ∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ,
        Tendsto (fun i ↦ φ (hρ.toLuxemburgModule hsym (u i))) l
          (𝓝 (φ (hρ.toLuxemburgModule hsym ⟨x, hx⟩))) := by
  obtain ⟨C, hC⟩ := hbd
  refine ⟨(weak_tendsto_ultrafilter_of_bounded hρ hsym hrefl h_alt (Ultrafilter.of l)
    ((Ultrafilter.of_le l) hC) (hx_lim.mono_left (Ultrafilter.of_le l))).1, fun φ ↦ ?_⟩
  simp_rw [fun y ↦ (localCompletionLiftDual_apply hρ hsym φ y).symm]; rw [tendsto_iff_ultrafilter]
  exact fun 𝒰 h𝒰 ↦ (weak_tendsto_ultrafilter_of_bounded hρ hsym hrefl
    h_alt 𝒰 (h𝒰 hC) (hx_lim.mono_left h𝒰)).2 (localCompletionLiftDual hρ hsym φ)

private lemma weak_ambient_aux {ι : Type*} {l : Filter ι} [NeBot l]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym)
    (h_alt : LowerSemicontinuous (Convex.luxemburgFunctional ρ) ∨
      CompleteSpace (FormDomainModule hρ hsym))
    {u : ι → V} {x : V} {R : ℝ≥0∞} (hRtop : R < ⊤)
    (hcone : ∀ᶠ i in l, u i ∈ Convex.modularCone ρ)
    (hbd : ∀ᶠ i in l, Convex.luxemburgFunctional ρ (u i) ≤ R) (hx_lim : Tendsto u l (𝓝 x)) :
    ∃ (u' : ι → hρ.modularConeSubmodule hsym) (hx : x ∈ hρ.modularConeSubmodule hsym),
      (∀ᶠ i in l, (u' i : V) = u i) ∧ ∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ,
        Tendsto (fun i ↦ φ (hρ.toLuxemburgModule hsym (u' i))) l
          (𝓝 (φ (hρ.toLuxemburgModule hsym ⟨x, hx⟩))) := by
  classical
  let u' : ι → hρ.modularConeSubmodule hsym := fun i ↦
    if hu : u i ∈ Convex.modularCone ρ then ⟨u i, (hρ.mem_modularConeSubmodule hsym).mpr hu⟩ else 0
  have hu_eq : ∀ᶠ i in l, (u' i : V) = u i := hcone.mono fun i hi ↦ by simp [u', hi]
  obtain ⟨hx, hweak⟩ := weak_tendsto_of_bounded_tendsto hρ hsym hrefl h_alt
    ⟨R.toReal, (hcone.and hbd).mono fun i ⟨hi, hRi⟩ ↦ by
      simp only [u', dite_eq_left hi, hρ.norm_luxemburgModule hsym, hρ.coe_toLuxemburgModule]
      exact ENNReal.toReal_mono hRtop.ne hRi⟩ (hx_lim.congr' (hu_eq.mono fun _ h ↦ h.symm))
  exact ⟨u', hx, hu_eq, hweak⟩

/-- **Lemma 2.10** (ambient-net form): a Luxemburg-bounded net in $V$ eventually in $M(\varrho)$
and converging in $V$ to $x \in V$ satisfies $x \in M(\varrho)$ and converges weakly in
$(M(\varrho), \|\cdot\|_L)$. -/
theorem weak_tendsto_of_ambient_bounded_tendsto (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hrefl : IsReflexiveModular hρ hsym)
    (h_alt : LowerSemicontinuous (Convex.luxemburgFunctional ρ) ∨
      CompleteSpace (FormDomainModule hρ hsym))
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι → V} {x : V}
    (hcone : ∀ᶠ i in l, u i ∈ Convex.modularCone ρ)
    (hbd : ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ᶠ i in l, Convex.luxemburgFunctional ρ (u i) ≤ R)
    (hx_lim : Tendsto u l (𝓝 x)) :
    ∃ hx : x ∈ Convex.modularCone ρ,
      ∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ,
        Tendsto (fun i ↦ by
          classical
          exact if hu : u i ∈ Convex.modularCone ρ then
            φ (hρ.toLuxemburgModule hsym ⟨u i, (hρ.mem_modularConeSubmodule hsym).mpr hu⟩)
          else 0) l
          (𝓝 (φ (hρ.toLuxemburgModule hsym ⟨x, (hρ.mem_modularConeSubmodule hsym).mpr hx⟩))) := by
  classical
  obtain ⟨R, hRtop, hR⟩ := hbd
  obtain ⟨u', hx, hu_eq, hweak⟩ := weak_ambient_aux hρ hsym hrefl h_alt hRtop hcone hR hx_lim
  refine ⟨(hρ.mem_modularConeSubmodule hsym).mp hx, fun φ ↦ (hweak φ).congr' ?_⟩
  filter_upwards [hcone, hu_eq] with i hi hueq
  simp only [dite_eq_left hi]; congr 2; exact Subtype.ext hueq

end WeakConvergenceLemma

/-! ### 3. Lemma 2.11: Characterization of Lower Semicontinuity -/

section EquivalenceOfLowerSemicontinuity

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {ρ : V → ℝ≥0∞}

private lemma weak_sublevel_closed [IsTopologicalAddGroup V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym)
    (h_alt : LowerSemicontinuous (Convex.luxemburgFunctional ρ) ∨
      CompleteSpace (FormDomainModule hρ hsym))
    {f : V → ℝ≥0∞} (hf_bd : ∀ C : ℝ≥0∞, C ≠ ⊤ → ∃ R < ⊤, ∀ y, f y ≤ C →
      Convex.luxemburgFunctional ρ y ≤ R)
    (hf_weak : ∀ (C : ℝ≥0∞) (u : V → hρ.modularConeSubmodule hsym)
      (x : hρ.modularConeSubmodule hsym) (𝒰 : Ultrafilter V),
      (∀ φ : hρ.LuxemburgModule hsym →L[ℝ] ℝ,
        Tendsto (fun y ↦ φ (hρ.toLuxemburgModule hsym (u y))) (𝒰 : Filter V)
          (𝓝 (φ (hρ.toLuxemburgModule hsym x)))) →
      (∀ᶠ y in (𝒰 : Filter V), f (u y : V) ≤ C) → f (x : V) ≤ C) :
    LowerSemicontinuous f := lowerSemicontinuous_iff_isClosed_preimage.mpr fun C ↦ by
  rcases eq_or_ne C ⊤ with rfl | hCtop; · simp
  refine isClosed_iff_ultrafilter.mpr fun x 𝒰 hx hmem ↦ ?_
  obtain ⟨R, hRtop, hR⟩ := hf_bd C hCtop
  obtain ⟨u, hxcone, hu_eq, hweak⟩ := weak_ambient_aux hρ hsym hrefl h_alt hRtop
    (Filter.Eventually.mono hmem fun y hy ↦ (hρ.luxemburgFunctional_lt_top_iff y).mp
      ((hR y hy).trans_lt hRtop)) (Filter.Eventually.mono hmem hR) (tendsto_id.mono_left hx)
  exact hf_weak C u ⟨x, hxcone⟩ 𝒰 hweak
    (by filter_upwards [hu_eq, hmem] with y hy hyC; simpa [hy] using hyC)

/-- Non-reflexive direction `(i) ⇒ (ii)` of Lemma 2.11: lower semicontinuity of $\varrho$
implies radial left-continuity and lower semicontinuity of `Convex.luxemburgFunctional ρ` on $V$. -/
theorem lowerSemicontinuous_luxemburgFunctional_of_lowerSemicontinuous [ContinuousSMul ℝ V]
    (hρ : Convex.IsGroundedConvex ρ) (hlsc : LowerSemicontinuous ρ) :
    LowerSemicontinuous (Convex.luxemburgFunctional ρ) := by
  have hlc := hρ.isLeftContinuous_of_lowerSemicontinuous hlsc
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  have hclosed_pos (r : ℝ) (hr : 0 < r) :
      IsClosed (Convex.luxemburgFunctional ρ ⁻¹' Iic (ENNReal.ofReal r)) :=
    (show Convex.luxemburgFunctional ρ ⁻¹' Iic (ENNReal.ofReal r) =
      (fun x : V ↦ r⁻¹ • x) ⁻¹' (ρ ⁻¹' Iic 1) from by
        ext x; simp only [mem_preimage, mem_Iic]
        rw [hρ.le_one_iff_luxemburgFunctional_le_one hlc,
          hρ.luxemburgFunctional_smul x (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr]
        simpa [inv_inv, mul_one] using (ENNReal.mul_le_iff_le_inv
          (a := Convex.luxemburgFunctional ρ x) (b := 1) (r := (ENNReal.ofReal r)⁻¹)
          (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne')).symm) ▸
      (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc 1).preimage (continuous_const_smul r⁻¹)
  intro R; rcases eq_or_ne R ⊤ with rfl | hRtop; · simp
  rcases eq_or_lt_of_le (bot_le : 0 ≤ R) with rfl | hRpos
  · exact (by
      ext x; simp only [mem_preimage, mem_Iic, mem_iInter, bot_eq_zero, nonpos_iff_eq_zero]
      exact ⟨fun h _ ↦ h ▸ bot_le, fun h ↦ le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa [Function.comp_def, one_div] using
          (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
        (.of_forall h)) bot_le⟩ : Convex.luxemburgFunctional ρ ⁻¹' Iic (⊥ : ℝ≥0∞) =
        ⋂ n : ℕ, Convex.luxemburgFunctional ρ ⁻¹' Iic (ENNReal.ofReal (1 / ((n : ℝ) + 1)))) ▸
      isClosed_iInter fun n ↦ hclosed_pos (1 / ((n : ℝ) + 1)) (by positivity)
  · simpa [ENNReal.ofReal_toReal hRtop] using
      hclosed_pos R.toReal (ENNReal.toReal_pos hRpos.ne' hRtop)

/-- **Lemma 2.11**: when $\varrho$ is symmetric and reflexive on a Hausdorff locally convex space
$V$, $\varrho$ is lower semicontinuous on $V$ if and only if $\varrho$ is radially left-continuous
and `Convex.luxemburgFunctional ρ` is lower semicontinuous on $V$. -/
theorem lowerSemicontinuous_iff_isLeftContinuous_and_luxemburgFunctional
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym) :
    LowerSemicontinuous ρ ↔
      Convex.IsLeftContinuous ρ ∧ LowerSemicontinuous (Convex.luxemburgFunctional ρ) :=
  ⟨fun hlsc ↦ ⟨hρ.isLeftContinuous_of_lowerSemicontinuous hlsc,
    lowerSemicontinuous_luxemburgFunctional_of_lowerSemicontinuous hρ hlsc⟩, fun ⟨hlc, hlscL⟩ ↦
    weak_sublevel_closed hρ hsym hrefl (Or.inl hlscL)
      (fun C hCtop ↦ ⟨1 + C, (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hCtop⟩).lt_top,
        fun y hy ↦ (hρ.luxemburgFunctional_le_one_add y).trans (add_le_add_right hy 1)⟩)
      fun C u x 𝒰 hweak hmem ↦ (le_liminf_of_weak_tendsto hρ hsym hlc hweak).trans
        (Filter.liminf_le_of_frequently_le hmem.frequently)⟩

end EquivalenceOfLowerSemicontinuity

/-! ### 4. Theorem 2.12: Lower Semicontinuity vs. Completeness of the Form Topology -/

section LowerSemicontinuityVsCompleteness

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V]
  {ρ : V → ℝ≥0∞}

private lemma formDomain_limit_of_ambient_cauchy {ι : Type*} {l : Filter ι} [NeBot l]
    [CompleteSpace V] (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    {u : ι → FormDomainModule hρ hsym}
    (hcauchy_V : @Cauchy V (IsTopologicalAddGroup.rightUniformSpace V)
      (Filter.map (fun i ↦ (u i : V)) l))
    (hcauchy_L : Cauchy (Filter.map (fun i ↦ formDomainToLuxemburgCLM hρ hsym (u i)) l))
    (hlsc_sub : ∀ (x : V) (a : FormDomainModule hρ hsym),
      Tendsto (fun i ↦ (u i : V)) l (𝓝 x) →
      Convex.luxemburgFunctional ρ (x - (a : V)) ≤
        liminf (fun i ↦ Convex.luxemburgFunctional ρ ((u i : V) - (a : V))) l) :
    ∃ xhat : FormDomainModule hρ hsym, Tendsto u l (𝓝 xhat) := by
  obtain ⟨x, hx_lim⟩ := CompleteSpace.complete (by convert hcauchy_V; exact
    IsUniformAddGroup.rightUniformSpace_eq.symm : Cauchy (Filter.map (fun i ↦ (u i : V)) l))
  have hdiff (ε : ℝ) (hε : 0 < ε) : ∃ T ∈ l, ∀ a ∈ T,
      Convex.luxemburgFunctional ρ (x - (u a : V)) ≤ ENNReal.ofReal ε := by
    obtain ⟨S, hS, hSball⟩ := (Metric.cauchy_iff.mp hcauchy_L).2 ε hε
    refine ⟨(fun i ↦ formDomainToLuxemburgCLM hρ hsym (u i)) ⁻¹' S, hS, fun a ha ↦
      luxemburgFunctional_sub_le_of_liminf hρ hsym (u := fun i ↦ (u i).toModular)
        (a := (u a).toModular) (hlsc_sub x (u a) hx_lim) (eventually_of_mem hS fun b hb ↦ ?_)⟩
    have hd := (hSball _ hb _ ha).le
    rw [dist_eq_norm, ← map_sub, norm_formDomainToLuxemburgCLM,
      show ((u b - u a : FormDomainModule hρ hsym) : V) = ((u b).toModular - (u a).toModular).1
        from by simp [← formDomainToAmbientCLM_apply],
      ← hρ.coe_toLuxemburgModule, ← hρ.norm_luxemburgModule] at hd; exact hd
  obtain ⟨T₁, hT₁, hT₁_le⟩ := hdiff 1 zero_lt_one; obtain ⟨a₀, ha₀⟩ := ‹NeBot l›.nonempty_of_mem hT₁
  let xhat := toFormDomainModule hρ hsym ⟨x, add_mem_modularCone_of_sub_le hρ hsym
    (u a₀).toModular ENNReal.ofReal_lt_top (hT₁_le a₀ ha₀)⟩
  have hxhat_coe : (xhat : V) = x := coe_toFormDomainModule hρ hsym _
  refine ⟨xhat, (tendsto_formDomainModule_iff hρ hsym).mpr ⟨hxhat_coe.symm ▸ hx_lim,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩⟩
  obtain ⟨T, hT, hT_le⟩ := hdiff (ε / 2) (by positivity); filter_upwards [hT] with b hb
  rw [dist_comm, dist_eq_norm, ← map_sub, norm_formDomainToLuxemburgCLM,
    show ((xhat - u b : FormDomainModule hρ hsym) : V) = x - (u b : V) from by
      rw [← formDomainToAmbientCLM_apply, map_sub, formDomainToAmbientCLM_apply,
        formDomainToAmbientCLM_apply, hxhat_coe]]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hT_le b hb)).trans_lt (by linarith)

/-- Completeness of `FormDomainModule` from completeness of $V$ and lower semicontinuity of
`Convex.luxemburgFunctional ρ` (no reflexivity required). -/
theorem completeSpace_formDomainModule_of_lsc_luxemburg [CompleteSpace V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlscL : LowerSemicontinuous (Convex.luxemburgFunctional ρ)) :
    CompleteSpace (FormDomainModule hρ hsym) := ⟨fun {l} hl ↦ by
  have _ : NeBot l := hl.1; have hpair := (cauchy_formDomainModule_iff hρ hsym l).mp hl
  exact formDomain_limit_of_ambient_cauchy hρ hsym (u := id) (Filter.map_congr (.of_forall
    fun i ↦ (formDomainToAmbientCLM_apply hρ hsym i).symm) ▸ hpair.1) hpair.2 fun _ _ hx_lim ↦
    lsc_le_liminf hlscL (hx_lim.sub tendsto_const_nhds)⟩

/-- **Remark 2.13** (no reflexivity required): if $V$ is complete and $\varrho$ is
lower semicontinuous on $V$, then `FormDomainModule hρ hsym` is complete and $\varrho$ is radially
left-continuous. -/
theorem completeSpace_and_isLeftContinuous_of_lowerSemicontinuous [CompleteSpace V]
    [ContinuousSMul ℝ V] (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hlsc : LowerSemicontinuous ρ) :
    CompleteSpace (FormDomainModule hρ hsym) ∧ Convex.IsLeftContinuous ρ :=
  ⟨completeSpace_formDomainModule_of_lsc_luxemburg hρ hsym
    (lowerSemicontinuous_luxemburgFunctional_of_lowerSemicontinuous hρ hlsc),
   hρ.isLeftContinuous_of_lowerSemicontinuous hlsc⟩

/-- **Theorem 2.12** (`(i) ⇔ (ii)`): for a symmetric reflexive modular $\varrho$ on a complete
Hausdorff locally convex space $V$, $\varrho$ is lower semicontinuous if and only if
`FormDomainModule hρ hsym` is complete and $\varrho$ is radially left-continuous. -/
theorem lowerSemicontinuous_iff_completeSpace_and_isLeftContinuous [CompleteSpace V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym) :
    LowerSemicontinuous ρ ↔
      CompleteSpace (FormDomainModule hρ hsym) ∧ Convex.IsLeftContinuous ρ :=
  ⟨completeSpace_and_isLeftContinuous_of_lowerSemicontinuous hρ hsym, fun ⟨hcomp, hlc⟩ ↦
    (lowerSemicontinuous_iff_isLeftContinuous_and_luxemburgFunctional hρ hsym hrefl).mpr
      ⟨hlc, weak_sublevel_closed hρ hsym hrefl (Or.inr hcomp)
        (fun C hCtop ↦ ⟨C, hCtop.lt_top, fun _ hy ↦ hy⟩) fun _ _ _ _ hweak hmem ↦
          (luxemburgFunctional_le_liminf_of_weak_tendsto hρ hsym hweak).trans
            (Filter.liminf_le_of_frequently_le hmem.frequently)⟩⟩

omit [IsUniformAddGroup V] in
private lemma isLeftContinuous_of_seqLowerSemicontinuous [ContinuousSMul ℝ V]
    (hρ : Convex.IsGroundedConvex ρ) (hseq : SeqLowerSemicontinuous ρ) :
    Convex.IsLeftContinuous ρ := (Convex.isLeftContinuous_iff ρ).mpr fun x ↦ tendsto_order.mpr
  ⟨fun a ha ↦ by
    by_contra hnot
    have hle (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : ρ (r • x) ≤ a := by
      by_contra! hgt; apply hnot; filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
      exact hgt.trans_le (hρ.mono_smul x hr0.le hs.1.le)
    have hr : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • x) atTop (𝓝 x) := by
      simpa [sub_zero, one_smul] using (tendsto_const_nhds (x := (1 : ℝ)).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
          tendsto_const_nhds))).smul (tendsto_const_nhds (x := x))
    exact absurd (ha.trans_le (((seqLowerSemicontinuous_iff ρ).mp hseq _ x hr).trans
      (Filter.liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n ↦
        hle _ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)
          (sub_lt_self 1 (by positivity))))))) (lt_irrefl a),
   fun _ hc ↦ Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
     (by simpa using hρ.mono_smul x hr.1.le hr.2.le : ρ (r • x) ≤ ρ x).trans_lt hc⟩

omit [IsUniformAddGroup V] in
private lemma seqLowerSemicontinuous_luxemburgFunctional_of_seqLowerSemicontinuous
    [ContinuousSMul ℝ V] (hρ : Convex.IsGroundedConvex ρ) (hseq : SeqLowerSemicontinuous ρ) :
    SeqLowerSemicontinuous (Convex.luxemburgFunctional ρ) :=
  (seqLowerSemicontinuous_iff _).mpr fun u x hu ↦ by
    by_contra! hlt; obtain ⟨R, hlim, hxR⟩ := exists_between hlt
    obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop
      ((Filter.frequently_lt_of_liminf_lt (h := hlim)).mono fun _ h ↦ h.le)
    refine absurd (le_of_forall_gt_imp_ge_of_dense fun T hRT ↦ ?_) hxR.not_ge
    obtain ⟨s, _, hsT⟩ := ENNReal.lt_iff_exists_real_btwn.mp hRT
    have hs : 0 < s := by
      by_contra! hle0; rw [ENNReal.ofReal_of_nonpos hle0] at hsT; exact absurd hsT.1 not_lt_zero
    have hρ_le (n : ℕ) : ρ (s⁻¹ • u (φ n)) ≤ 1 := by
      have hlt' : Convex.luxemburgFunctional ρ (u (φ n)) < ENNReal.ofReal s :=
        (hφ_le n).trans_lt hsT.1
      rw [Convex.luxemburgFunctional_apply, sInf_lt_iff] at hlt'
      obtain ⟨_, ⟨c, hc0, rfl, hcx⟩, hcs⟩ := hlt'
      exact (hρ.mono_smul _ (inv_pos.mpr hs).le ((inv_lt_inv₀ hs hc0).mpr
        ((ENNReal.ofReal_lt_ofReal_iff hs).mp hcs)).le).trans hcx
    exact (Convex.luxemburgFunctional_le_ofReal hs (((seqLowerSemicontinuous_iff ρ).mp hseq _ _
      (tendsto_const_nhds.smul (hu.comp hφ_mono.tendsto_atTop))).trans
        (Filter.liminf_le_of_frequently_le (Eventually.of_forall hρ_le).frequently))).trans hsT.2.le

/-- **Theorem 2.12** (`(i) ⇔ (iii)` under first-countability of `FormDomainModule`): when
`FormDomainModule hρ hsym` is first-countable, lower semicontinuity and sequential lower
semicontinuity of $\varrho$ coincide. -/
theorem lowerSemicontinuous_iff_seqLowerSemicontinuous_of_firstCountable [CompleteSpace V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym) [FirstCountableTopology (FormDomainModule hρ hsym)] :
    LowerSemicontinuous ρ ↔ SeqLowerSemicontinuous ρ := by
  refine ⟨fun hlsc ↦ (seqLowerSemicontinuous_iff ρ).mpr fun _ _ hu ↦ lsc_le_liminf hlsc hu,
    fun hseq ↦ (lowerSemicontinuous_iff_completeSpace_and_isLeftContinuous hρ hsym hrefl).mpr
      ⟨?_, isLeftContinuous_of_seqLowerSemicontinuous hρ hseq⟩⟩
  have hcg : (𝓤 (FormDomainModule hρ hsym)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpair := (cauchy_formDomainModule_iff hρ hsym (Filter.map u atTop)).mp hu
  exact formDomain_limit_of_ambient_cauchy hρ hsym (u := u) ((show Filter.map (fun n ↦
    (u n : V)) atTop = Filter.map (formDomainToAmbientCLM hρ hsym) (Filter.map u atTop) by
      rw [Filter.map_map]; exact Filter.map_congr (.of_forall fun n ↦
        (formDomainToAmbientCLM_apply hρ hsym (u n)).symm)) ▸ hpair.1)
    ((Filter.map_map).symm ▸ hpair.2) fun _ _ hx_lim ↦ (seqLowerSemicontinuous_iff _).mp
      (seqLowerSemicontinuous_luxemburgFunctional_of_seqLowerSemicontinuous hρ hseq) _ _
      (hx_lim.sub tendsto_const_nhds)

/-- **Theorem 2.12** (`(i) ⇔ (iii)` under metrizability of `FormDomainModule`). -/
theorem lowerSemicontinuous_iff_seqLowerSemicontinuous_of_metrizableSpace [CompleteSpace V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym)
    [TopologicalSpace.MetrizableSpace (FormDomainModule hρ hsym)] :
    LowerSemicontinuous ρ ↔ SeqLowerSemicontinuous ρ :=
  lowerSemicontinuous_iff_seqLowerSemicontinuous_of_firstCountable hρ hsym hrefl

end LowerSemicontinuityVsCompleteness

/-! ### 5. Theorem 2.14 and Remark 2.15: Three-Imply-Third for Quotient Continuity -/

section TwoImplyThird

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [UniformSpace V] [IsUniformAddGroup V]
  {ρ : V → ℝ≥0∞}

/-- Canonical continuous linear quotient map from `FormDomainModule hρ hsym` onto
`LuxemburgQuotient hρ hsym`. -/
def formDomainToQuotientCLM (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x) :
    FormDomainModule hρ hsym →L[ℝ] LuxemburgQuotient hρ hsym :=
  let f := (mkLuxemburgQuotient hρ hsym).comp (toFormDomainModule hρ hsym).symm.toLinearMap
  { toLinearMap := f, cont := continuous_of_continuousAt_zero f (by
      rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
      filter_upwards [(formDomainToLuxemburgCLM hρ hsym).continuous.continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : hρ.LuxemburgModule hsym) hε)] with z hz
      simpa [f, Metric.mem_ball, dist_zero_right, norm_mkLuxemburgQuotient,
        norm_formDomainToLuxemburgCLM] using hz) }

/-- Evaluation formula for `formDomainToQuotientCLM`. -/
@[simp, grind =]
theorem formDomainToQuotientCLM_apply (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    formDomainToQuotientCLM hρ hsym x = mkLuxemburgQuotient hρ hsym x.toModular := by
  change (mkLuxemburgQuotient hρ hsym) ((toFormDomainModule hρ hsym).symm x) = _
  rw [toModular_symm_toFormDomainModule]

/-- Norm identity `‖formDomainToQuotientCLM x‖ = ‖formDomainToLuxemburgCLM x‖`. -/
@[grind =]
theorem norm_formDomainToQuotientCLM (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    ‖formDomainToQuotientCLM hρ hsym x‖ = ‖formDomainToLuxemburgCLM hρ hsym x‖ := by
  rw [formDomainToQuotientCLM_apply, norm_mkLuxemburgQuotient, norm_formDomainToLuxemburgCLM]

/-- Surjectivity of `formDomainToQuotientCLM`. -/
theorem surjective_formDomainToQuotientCLM (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) : Function.Surjective (formDomainToQuotientCLM hρ hsym) :=
  (surjective_mkLuxemburgQuotient hρ hsym).comp (toFormDomainModule hρ hsym).symm.surjective

/-- Compatibility of `luxemburgQuotientToAmbient` with `formDomainToQuotientCLM`. -/
theorem luxemburgQuotientToAmbient_comp_formDomainToQuotientCLM (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (x : FormDomainModule hρ hsym) :
    luxemburgQuotientToAmbient hρ hsym (formDomainToQuotientCLM hρ hsym x) =
      Submodule.Quotient.mk (x : V) := by
  rw [formDomainToQuotientCLM_apply]; exact luxemburgQuotientToAmbient_mk hρ hsym x.toModular

private lemma toFormDomain_quotient_eq (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) {x : V} {y : hρ.modularConeSubmodule hsym}
    (hxy : x - (y : V) ∈ luxemburgKernelSubmodule hρ hsym) :
    ∃ xhat : FormDomainModule hρ hsym, (xhat : V) = x ∧
      formDomainToQuotientCLM hρ hsym xhat = mkLuxemburgQuotient hρ hsym y := by
  let xhat := toFormDomainModule hρ hsym ⟨x, (show x = (x - (y : V)) + (y : V) by abel) ▸
    (hρ.modularConeSubmodule hsym).add_mem
      (luxemburgKernelSubmodule_le_modularCone hρ hsym hxy) y.2⟩
  have hx : (xhat : V) = x := coe_toFormDomainModule hρ hsym _
  refine ⟨xhat, hx, sub_eq_zero.mp ?_⟩
  rw [formDomainToQuotientCLM_apply, ← map_sub, mkLuxemburgQuotient_eq_zero_iff]
  change Convex.luxemburgFunctional ρ (xhat.toModular.1 - y.1) = 0
  exact (mem_luxemburgKernelSubmodule_iff hρ hsym _).mp
    (hx.symm ▸ hxy : xhat.toModular.1 - y.1 ∈ luxemburgKernelSubmodule hρ hsym)

/-- **Remark 2.15(a)** (`(i) & (ii) ⇒ (iii)`, no reflexivity needed): under lower semicontinuity
of $\varrho$, continuity of `luxemburgQuotientToAmbient`, and first-countability of
`FormDomainModule`, `LuxemburgQuotient hρ hsym` is complete and $\varrho$ is radially
left-continuous. -/
theorem completeSpace_luxemburgQuotient_of_lsc_of_continuous [CompleteSpace V]
    [ContinuousSMul ℝ V] (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    [FirstCountableTopology (FormDomainModule hρ hsym)] (hlsc : LowerSemicontinuous ρ)
    (hcont_emb : Continuous (luxemburgQuotientToAmbient hρ hsym)) :
    CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ := by
  have hcomp_E := (completeSpace_and_isLeftContinuous_of_lowerSemicontinuous hρ hsym hlsc).1
  refine ⟨UniformSpace.complete_of_cauchySeq_tendsto fun w hw ↦ ?_,
    hρ.isLeftContinuous_of_lowerSemicontinuous hlsc⟩
  let E := FormDomainModule hρ hsym; let q := formDomainToQuotientCLM hρ hsym
  let K := luxemburgKernelSubmodule hρ hsym
  choose u hu_eq using fun n ↦ surjective_formDomainToQuotientCLM hρ hsym (w n)
  obtain ⟨W, hW_basis, hW_add⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  have hf₀_le : comap (formDomainToAmbientCLM hρ hsym) (𝓝 0) ⊓
      comap (formDomainToLuxemburgCLM hρ hsym) (𝓝 0) ≤ 𝓝 (0 : E) := by
    rw [← tendsto_id', tendsto_formDomainModule_iff]
    refine ⟨?_, by simpa using (tendsto_comap.mono_left inf_le_right :
      Tendsto (formDomainToLuxemburgCLM hρ hsym) _ (𝓝 0))⟩
    rw [← formDomainToAmbientCLM_apply hρ hsym 0, map_zero]
    exact Tendsto.congr (formDomainToAmbientCLM_apply hρ hsym) (tendsto_comap.mono_left inf_le_left)
  choose N_of hN_of using fun k : ℕ ↦ show
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∃ d ∈ W (k + 1), q d = w m - w n by
    obtain ⟨S₁, hS₁, S₂, hS₂, hS_eq⟩ := mem_inf_iff.mp (hf₀_le (hW_basis.mem_of_mem trivial))
    obtain ⟨U, hU, hU_sub⟩ := mem_comap.mp hS₁; obtain ⟨V_L, hVL, hVL_sub⟩ := mem_comap.mp hS₂
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hVL
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw ε hε
    obtain ⟨U₀, hU₀, hN₂⟩ := (tendsto_prod_self_iff.mp (by
      simpa only [Function.comp_def, map_zero] using (hcont_emb.tendsto 0).comp
        ((IsUniformAddGroup.cauchy_map_iff_tendsto atTop w).mp hw).2 :
      Tendsto (fun p : ℕ × ℕ ↦ luxemburgQuotientToAmbient hρ hsym (w p.1 - w p.2))
        (atTop ×ˢ atTop) (𝓝 0))) (K.mkQ '' U) (by simpa using (K.isOpenMap_mkQ).image_mem_nhds hU)
    obtain ⟨N₂, hN₂_sub⟩ := mem_atTop_sets.mp hU₀; refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    obtain ⟨v, hvU, hvq⟩ := hN₂ m n (hN₂_sub m ((le_max_right N₁ N₂).trans hm))
      (hN₂_sub n ((le_max_right N₁ N₂).trans hn))
    obtain ⟨d, hd_coe, hqd⟩ := toFormDomain_quotient_eq hρ hsym (x := v)
      (y := (u m - u n).toModular) (by
        rw [← Submodule.Quotient.eq K]; change K.mkQ v = _
        rw [hvq, ← hu_eq m, ← hu_eq n, ← map_sub]
        exact luxemburgQuotientToAmbient_comp_formDomainToQuotientCLM hρ hsym (u m - u n))
    rw [← formDomainToQuotientCLM_apply, map_sub, hu_eq m, hu_eq n] at hqd
    refine ⟨d, hS_eq ▸ ⟨hU_sub (by simpa [hd_coe] using hvU), hVL_sub (hε_sub (by
      rw [Metric.mem_ball, dist_zero_right, ← norm_formDomainToQuotientCLM, hqd, ← dist_eq_norm]
      exact hN₁ m ((le_max_left N₁ N₂).trans hm) n ((le_max_left N₁ N₂).trans hn)))⟩, hqd⟩
  let φ : ℕ → ℕ := Nat.rec (N_of 0) fun k prev ↦ max (prev + 1) (N_of (k + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hφ_ge (k) : N_of k ≤ φ k := by
    cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  choose d hd_mem hd_q using fun k ↦ hN_of k (φ (k + 1))
    ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le) (φ k) (hφ_ge k)
  let y : ℕ → E := Nat.rec (u (φ 0)) fun k prev ↦ prev + d k
  have hy_mem : ∀ t m : ℕ, y (m + t) - y m ∈ W m := fun t ↦ by
    induction t with
    | zero => intro m; simpa using mem_of_mem_nhds (hW_basis.mem_of_mem trivial)
    | succ t ih =>
      intro m; rw [show y (m + (t + 1)) - y m = (y ((m + 1) + t) - y (m + 1)) + d m by
        simp only [show m + (t + 1) = (m + 1) + t by omega, y]; abel]
      exact hW_add m (Set.add_mem_add (ih (m + 1)) (hd_mem m))
  obtain ⟨y_lim, hy_lim⟩ := hcomp_E.complete (show CauchySeq y by
    change Cauchy (Filter.map y atTop)
    rw [IsUniformAddGroup.cauchy_map_iff_tendsto, tendsto_prod_self_iff]
    refine ⟨atTop_neBot, fun U_nhds hU_nhds ↦ ?_⟩
    have hsub : (fun p : E × E ↦ p.1 - p.2) ⁻¹' U_nhds ∈ 𝓝 ((0 : E), (0 : E)) :=
      (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
    rw [nhds_prod_eq] at hsub; obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := mem_prod_iff.mp hsub
    obtain ⟨k₁, hk₁⟩ := hW_basis.toHasBasis.mem_iff.mp hV₁
    obtain ⟨k₂, hk₂⟩ := hW_basis.toHasBasis.mem_iff.mp hV₂
    refine ⟨Set.Ici (max k₁ k₂), eventually_ge_atTop _, fun m n hm hn ↦ ?_⟩
    exact (show y m - y n = (y m - y (max k₁ k₂)) - (y n - y (max k₁ k₂)) by abel) ▸ hV_sub
      (mk_mem_prod (hk₁.2 (hW_basis.antitone (le_max_left k₁ k₂)
          (Nat.add_sub_cancel' hm ▸ hy_mem (m - max k₁ k₂) (max k₁ k₂))))
        (hk₂.2 (hW_basis.antitone (le_max_right k₁ k₂)
          (Nat.add_sub_cancel' hn ▸ hy_mem (n - max k₁ k₂) (max k₁ k₂))))))
  have hy_q (k) : q (y k) = w (φ k) := by
    induction k with | zero => exact hu_eq (φ 0) | succ k ih => simp [y, map_add, ih, hd_q k]
  exact ⟨q y_lim, tendsto_nhds_of_cauchySeq_of_subseq hw hφ_strict.tendsto_atTop
    (((q.continuous.tendsto y_lim).comp hy_lim).congr hy_q)⟩

/-- **Remark 2.15(b)** (`(i) & (iii) ⇒ (ii)`, no reflexivity needed): under lower semicontinuity
of $\varrho$, completeness of `LuxemburgQuotient hρ hsym`, and first-countability of
`FormDomainModule`, $\ker \|\cdot\|_L$ is closed in $V$ and `luxemburgQuotientToAmbient` is
continuous. -/
theorem continuous_luxemburgQuotientToAmbient_of_lsc_of_complete [CompleteSpace V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    [FirstCountableTopology (FormDomainModule hρ hsym)]
    (hlsc : LowerSemicontinuous ρ) (hcompQ : CompleteSpace (LuxemburgQuotient hρ hsym)) :
    IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
      Continuous (luxemburgQuotientToAmbient hρ hsym) := by
  have hlscL := lowerSemicontinuous_luxemburgFunctional_of_lowerSemicontinuous hρ hlsc
  have _ := completeSpace_formDomainModule_of_lsc_luxemburg hρ hsym hlscL
  have _ : PolynormableSpace ℝ (FormDomainModule hρ hsym) := LocallyConvexSpace.toPolynormableSpace
  have _ : WebbedSpace ℝ (FormDomainModule hρ hsym) :=
    WebbedSpace.of_complete_firstCountable_polynormable
  have hq_quot := ((formDomainToQuotientCLM hρ hsym).isOpenMap_of_webbedSpace
    (surjective_formDomainToQuotientCLM hρ hsym)).isQuotientMap
    (formDomainToQuotientCLM hρ hsym).continuous (surjective_formDomainToQuotientCLM hρ hsym)
  refine ⟨(show (luxemburgKernelSubmodule hρ hsym : Set V) = Convex.luxemburgFunctional ρ ⁻¹' Iic 0
      by ext x; simp [mem_luxemburgKernelSubmodule_iff, nonpos_iff_eq_zero]) ▸
      lowerSemicontinuous_iff_isClosed_preimage.mp hlscL 0, hq_quot.continuous_iff.mpr ?_⟩
  exact (funext fun x ↦ (luxemburgQuotientToAmbient_comp_formDomainToQuotientCLM hρ hsym x).trans
    (congrArg (luxemburgKernelSubmodule hρ hsym).mkQ
      (formDomainToAmbientCLM_apply hρ hsym x).symm) :
    luxemburgQuotientToAmbient hρ hsym ∘ formDomainToQuotientCLM hρ hsym =
      (luxemburgKernelSubmodule hρ hsym).mkQ ∘ formDomainToAmbientCLM hρ hsym) ▸
    (Submodule.continuous_mkQ _).comp (formDomainToAmbientCLM hρ hsym).continuous

/-- **Remark 2.15(c)** (`(ii) & (iii) ⇒ (i)`, no first-countability/metrizability needed): for
a symmetric reflexive modular $\varrho$ on a complete Hausdorff locally convex space $V$, closedness
of $\ker \|\cdot\|_L$, continuity of `luxemburgQuotientToAmbient`, completeness of
`LuxemburgQuotient`, and radial left-continuity imply lower semicontinuity of $\varrho$. -/
theorem lowerSemicontinuous_of_quotient_of_complete [CompleteSpace V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym)
    (hclosedK : IsClosed (luxemburgKernelSubmodule hρ hsym : Set V))
    (hcont_emb : Continuous (luxemburgQuotientToAmbient hρ hsym))
    (hcompQ : CompleteSpace (LuxemburgQuotient hρ hsym)) (hlc : Convex.IsLeftContinuous ρ) :
    LowerSemicontinuous ρ := by
  rw [lowerSemicontinuous_iff_completeSpace_and_isLeftContinuous hρ hsym hrefl]
  refine ⟨⟨fun {l} hl ↦ ?_⟩, hlc⟩; have hlne : NeBot l := hl.1
  obtain ⟨x, hx_lim⟩ := CompleteSpace.complete (by
    convert ((cauchy_formDomainModule_iff hρ hsym l).mp hl).1
    exact IsUniformAddGroup.rightUniformSpace_eq.symm :
      Cauchy (l.map (formDomainToAmbientCLM hρ hsym)))
  have hx_tend : Tendsto (fun z : FormDomainModule hρ hsym ↦ (z : V)) l (𝓝 x) :=
    Tendsto.congr (formDomainToAmbientCLM_apply hρ hsym) hx_lim
  let q := formDomainToQuotientCLM hρ hsym; let K := luxemburgKernelSubmodule hρ hsym
  obtain ⟨w, hw_lim⟩ := hcompQ.complete (hl.map q.uniformContinuous)
  obtain ⟨y, hy⟩ := surjective_mkLuxemburgQuotient hρ hsym w
  have : T3Space (V ⧸ K) := Submodule.t3_quotient_of_isClosed (S := K)
  obtain ⟨xhat, hxhat_coe, hqx⟩ := toFormDomain_quotient_eq hρ hsym (x := x) (y := y)
    ((Submodule.Quotient.eq K).mp (tendsto_nhds_unique (((Submodule.continuous_mkQ K).tendsto
      x).comp hx_tend) (by
        rw [show (⇑K.mkQ ∘ fun z : FormDomainModule hρ hsym ↦ (z : V)) =
            luxemburgQuotientToAmbient hρ hsym ∘ q from
          funext fun z ↦ (luxemburgQuotientToAmbient_comp_formDomainToQuotientCLM hρ hsym z).symm,
          show Submodule.Quotient.mk y.1 = luxemburgQuotientToAmbient hρ hsym w by
            rw [← hy, luxemburgQuotientToAmbient_mk]]
        exact (hcont_emb.tendsto w).comp hw_lim)))
  rw [hy] at hqx
  refine ⟨xhat, (tendsto_formDomainModule_iff hρ hsym).mpr ⟨hxhat_coe.symm ▸ hx_tend,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩⟩
  filter_upwards [(Metric.tendsto_nhds.mp hw_lim) ε hε] with z hz
  rw [dist_eq_norm, ← map_sub, ← norm_formDomainToQuotientCLM, map_sub, hqx, ← dist_eq_norm]
  exact hz

/-- **Theorem 2.14**: when $\varrho$ is symmetric and reflexive, $V$ is complete, and
`FormDomainModule hρ hsym` is first-countable, any two of the following three conditions imply the
third: (i) lower semicontinuity of $\varrho$; (ii) closedness of $\ker \|\cdot\|_L$ and continuity
of `luxemburgQuotientToAmbient`; (iii) completeness of `LuxemburgQuotient` and radial
left-continuity of $\varrho$. -/
theorem two_imply_third [CompleteSpace V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V]
    (hρ : Convex.IsGroundedConvex ρ) (hsym : ∀ x, ρ (-x) = ρ x)
    (hrefl : IsReflexiveModular hρ hsym) [FirstCountableTopology (FormDomainModule hρ hsym)] :
    (LowerSemicontinuous ρ →
      (IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) →
      CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) ∧
    (LowerSemicontinuous ρ →
      (CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) →
      IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) ∧
    ((IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) →
      (CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) →
      LowerSemicontinuous ρ) :=
  ⟨fun h1 h2 ↦ completeSpace_luxemburgQuotient_of_lsc_of_continuous hρ hsym h1 h2.2,
   fun h1 h3 ↦ continuous_luxemburgQuotientToAmbient_of_lsc_of_complete hρ hsym h1 h3.1,
   fun h2 h3 ↦ lowerSemicontinuous_of_quotient_of_complete hρ hsym hrefl h2.1 h2.2 h3.1 h3.2⟩

/-- **Theorem 2.14** (metrizable sequential variant): statement of Theorem 2.14 using
`SeqLowerSemicontinuous ρ` in condition `(i)` when `FormDomainModule hρ hsym` is metrizable. -/
theorem two_imply_third_of_metrizableSpace [CompleteSpace V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] (hρ : Convex.IsGroundedConvex ρ)
    (hsym : ∀ x, ρ (-x) = ρ x) (hrefl : IsReflexiveModular hρ hsym)
    [TopologicalSpace.MetrizableSpace (FormDomainModule hρ hsym)] :
    (SeqLowerSemicontinuous ρ →
      (IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) →
      CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) ∧
    (SeqLowerSemicontinuous ρ →
      (CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) →
      IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) ∧
    ((IsClosed (luxemburgKernelSubmodule hρ hsym : Set V) ∧
        Continuous (luxemburgQuotientToAmbient hρ hsym)) →
      (CompleteSpace (LuxemburgQuotient hρ hsym) ∧ Convex.IsLeftContinuous ρ) →
      SeqLowerSemicontinuous ρ) := by
  have heq := lowerSemicontinuous_iff_seqLowerSemicontinuous_of_metrizableSpace hρ hsym hrefl
  have hmain := two_imply_third hρ hsym hrefl
  exact ⟨fun h1 h2 ↦ hmain.1 (heq.mpr h1) h2, fun h1 h3 ↦ hmain.2.1 (heq.mpr h1) h3,
    fun h2 h3 ↦ heq.mp (hmain.2.2 h2 h3)⟩

end TwoImplyThird

end Papers.arxiv_2507_03426
