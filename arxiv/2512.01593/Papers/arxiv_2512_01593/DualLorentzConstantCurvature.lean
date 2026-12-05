module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın, Nursemin Çavdar,
   Mahmut Ergüt, "Constant curvature curves in dual affine and dual Lorentz-Minkowski planes",
   arXiv:2512.01593, https://arxiv.org/abs/2512.01593. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01593.DualLorentzCurves

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant Curvature Curves in the Dual Lorentz-Minkowski Plane ($\mathbb{D}_1^2$)

Formalization of the second part of Section 4 of Aydın, Çavdar, and Ergüt (`arXiv:2512.01593`),
covering curves in $\mathbb{D}_1^2$ (`Fin 2 → DualNumber ℝ`) whose dual curvature is purely real
(`κ_γ = κ_α ≠ 0`), the non-isometry between real and dual parts of an arc-length curve, the
complete classification of spacelike and timelike curves with nonzero constant dual curvature, and
counterexamples documenting the source discrepancies in Corollary `\label{k=k}`, Theorem
`\label{lclass}`,
and the concluding timelike remark.

## Main declarations

* `dualLorentzCurvature_pure_real_ne_zero_iff`: equivalence between purely real nonzero dual
  curvature and `κ_γ = inl κ_α` with `κ_α ≠ 0`.
* `cor_k_eq_k_spacelike`, `cor_k_eq_k_timelike`, `cor_k_eq_k_spacelike_signed`,
  `cor_k_eq_k_timelike_signed`, `cor_k_eq_k_spacelike_integral`, `cor_k_eq_k_timelike_integral`,
  `erratum_k_eq_k_negative_m`: Corollary `\label{k=k}` in both derivative and explicit
  `intervalIntegral` forms under principal (`θ' = κ_α > 0`, `m ≠ 0`) and signed (`θ' ≠ 0`, `m > 0`)
  hyperbolic-angle conventions, plus the proof-step counterexample for `θ' > 0 ∧ m > 0`.
* `no_lorentzIso_real_to_dual_of_arcLength`: no Lorentzian isometry maps the real part of a
  dual arc-length curve to its dual part or conversely.
* `spacelikeConstModelAlpha`, `spacelikeConstModelBeta`, `timelikeConstModelAlpha`,
  `timelikeConstModelBeta`: canonical spacelike and timelike constant-curvature models.
* `thm_lclass_repaired`, `remark_lclass_timelike_repaired`: repaired classifications of spacelike
  and timelike curves with constant dual curvature `(r_α, m)` (`0 < r_α`).
* `erratum_lclass_nonneg_real_curvature`, `erratum_lclass_spacelike_reciprocal_curvature`,
  `erratum_lclass_timelike_reciprocal_curvature`: counterexamples showing `r_α ≥ 0` is necessary
  and that the printed source formulas at `r_α = 2` yield curvature `(1 / 2, 1) ≠ (2, 1)`.

## Source correspondence

* `dualcurves.tex`: Section 4, Corollary `\label{k=k}`
  (lines 486--521), non-isometry remark (lines 523--524), Theorem `\label{lclass}`
  (lines 527--557), and timelike Remark (lines 559--570).

## Formalization Notes

* The statement of Corollary `\label{k=k}` holds verbatim with `m > 0` under the signed hyperbolic
  angle `|θ'| = κ_α > 0` (`cor_k_eq_k_spacelike_integral`, `cor_k_eq_k_timelike_integral`). The
  discrepancy lies in the proof (lines 504, 515--518), which fixes the principal angle
  `θ' = κ_α > 0` while restricting to `m > 0` (`erratum_k_eq_k_negative_m`); under `θ' = κ_α > 0`,
  `m` can have either sign (`cor_k_eq_k_spacelike`, `cor_k_eq_k_timelike`).
* In Theorem `\label{lclass}` and the timelike Remark, `r_α` must be positive
  (`erratum_lclass_nonneg_real_curvature`) and appears reciprocally (`r_α⁻¹`, `r_α * s`) rather
  than multiplicatively (`r_α`, `s / r_α`) (`erratum_lclass_spacelike_reciprocal_curvature`,
  `erratum_lclass_timelike_reciprocal_curvature`). See `README.md#formalization-notes`.
-/

public section

open Set DualNumber TrivSqZeroExt
open scoped Matrix Topology

namespace Papers.arxiv_2512_01593

/-! ### 1. Shared Derivative, Invariant, and Hyperbolic-Frame Helpers -/

private lemma deriv_deriv_congr_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI_open : IsOpen I) {f g : ℝ → E} (hfg : ∀ s ∈ I, f s = g s)
    {s : ℝ} (hs : s ∈ I) :
    deriv f s = deriv g s ∧ deriv (deriv f) s = deriv (deriv g) s := by
  have hev1 : f =ᶠ[𝓝 s] g := Filter.eventually_of_mem (hI_open.mem_nhds hs) hfg
  have hev2 : deriv f =ᶠ[𝓝 s] deriv g :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs) fun r hr ↦
      have h : f =ᶠ[𝓝 r] g := Filter.eventually_of_mem (hI_open.mem_nhds hr) hfg
      h.deriv_eq
  exact ⟨hev1.deriv_eq, hev2.deriv_eq⟩

private lemma deriv_mul_const_left (a s : ℝ) : deriv (fun t : ℝ ↦ a * t) s = a :=
  (by simpa using (hasDerivAt_id s).const_mul a : HasDerivAt (fun t : ℝ ↦ a * t) a s).deriv

private lemma deriv_affine_real (a b s : ℝ) : deriv (fun t : ℝ ↦ a * t + b) s = a :=
  (by simpa using ((hasDerivAt_id s).const_mul a).add_const b :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a s).deriv

private lemma dualVecReal_comp_dualLorentzIso (L : LorentzIso)
    (γ : ℝ → Fin 2 → DualNumber ℝ) :
    dualVecReal ∘ (dualLorentzIso L ∘ γ) = L ∘ (dualVecReal ∘ γ) :=
  funext fun t ↦ dualVecReal_dualLorentzIso L (γ t)

private lemma deriv_deriv_real_ne_zero_of_lorentzPrincipalCurv_ne_zero
    {α : ℝ → Fin 2 → ℝ} {s : ℝ} (hκ : lorentzPrincipalCurv α s ≠ 0) :
    deriv (deriv α) s ≠ 0 := by
  intro h0
  apply hκ
  rw [lorentzPrincipalCurv_def, h0, lorentzInner_zero_left, abs_zero, Real.sqrt_zero]

private lemma deriv_deriv_real_ne_zero_of_dualLorentzCurvature_fst_ne_zero
    {δ : ℝ} {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hγ2 : ContDiffAt ℝ 2 γ s)
    (hκ : (dualLorentzCurvature δ γ s).fst ≠ 0) :
    deriv (deriv (dualVecReal ∘ γ)) s ≠ 0 := by
  intro h0
  apply hκ
  rw [dualLorentzCurvature_def, fst_dualSqrt, fst_mul, fst_inl, fst_dualMinkowski,
    ← (deriv_dualVec_comp_eq hγ2).1, h0]
  change Real.sqrt (-δ * lorentzInner 0 0) = 0
  rw [lorentzInner_zero_left, mul_zero, Real.sqrt_zero]

private lemma dualVecDual_deriv_comp_dualLorentzIso (L : LorentzIso)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hβ : DifferentiableAt ℝ (dualVecDual ∘ γ) s) :
    deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
      L.linear *ᵥ deriv (dualVecDual ∘ γ) s := by
  have hfun : dualVecDual ∘ (dualLorentzIso L ∘ γ) =
      LorentzIso.ofLinear L.linear L.isLorentz ∘ (dualVecDual ∘ γ) := by
    funext t; simp
  rw [hfun, (LorentzIso.ofLinear L.linear L.isLorentz).deriv_comp hβ, LorentzIso.ofLinear_linear]

private lemma dual_normal_coeff_lorentzIso_comp (L : LorentzIso)
    {γ : ℝ → Fin 2 → DualNumber ℝ} {s : ℝ} (hγ2 : ContDiffAt ℝ 2 γ s) :
    lorentzInner (deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s)
      (lorentzPrincipalNormal (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s) =
      lorentzInner (deriv (dualVecDual ∘ γ) s)
        (lorentzPrincipalNormal (dualVecReal ∘ γ) s) := by
  have hcd := contDiffAt_dualVec_iff.mp hγ2
  have hβ1 : DifferentiableAt ℝ (dualVecDual ∘ γ) s :=
    (hcd.2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  rw [dualVecDual_deriv_comp_dualLorentzIso L hβ1, dualVecReal_comp_dualLorentzIso L γ,
    lorentzPrincipalNormal_lorentzIso_comp L hcd.1, L.lorentzInner_linear_mulVec]

private lemma mulVec_ne_zero_of_isLorentzLinearIso (L : LorentzIso) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) : L.linear *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have h1 := congrArg (L.symm.linear *ᵥ ·) h0
  rwa [L.symm_linear_mulVec, Matrix.mulVec_zero] at h1

private lemma lorentzInner_cosh_sinh_self (t : ℝ) :
    lorentzInner ![Real.cosh t, Real.sinh t] ![Real.cosh t, Real.sinh t] = 1 := by
  have hcs := Real.cosh_sq_sub_sinh_sq t
  rw [sq, sq] at hcs
  simpa [lorentzInner_apply] using hcs

private lemma lorentzInner_sinh_cosh_self (t : ℝ) :
    lorentzInner ![Real.sinh t, Real.cosh t] ![Real.sinh t, Real.cosh t] = -1 := by
  have hcs := Real.cosh_sq_sub_sinh_sq t
  rw [sq, sq] at hcs
  simp only [lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

private lemma lorentzInner_cosh_sinh_ortho (t : ℝ) :
    lorentzInner ![Real.cosh t, Real.sinh t] ![Real.sinh t, Real.cosh t] = 0 := by
  simp only [lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma spacelike_hyperbolic_angle_derivs {I : Set ℝ} (hI_open : IsOpen I)
    {α : ℝ → Fin 2 → ℝ} {θ : ℝ → ℝ} (hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s)
    (hα' : ∀ s ∈ I, deriv α s = ![Real.cosh (θ s), Real.sinh (θ s)]) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv α) s = deriv θ s • ![Real.sinh (θ s), Real.cosh (θ s)] ∧
      lorentzPrincipalCurv α s = |deriv θ s| ∧
      (deriv θ s ≠ 0 → deriv (deriv α) s ≠ 0 ∧
        lorentzPrincipalNormal α s =
          (|deriv θ s|⁻¹ * deriv θ s) • ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
      (0 < deriv θ s →
        lorentzPrincipalNormal α s = ![Real.sinh (θ s), Real.cosh (θ s)]) := by
  have hdθ := ((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt
  have hd_cs : HasDerivAt (fun r ↦ ![Real.cosh (θ r), Real.sinh (θ r)])
      (deriv θ s • ![Real.sinh (θ s), Real.cosh (θ s)]) s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · simpa [mul_comm] using hdθ.cosh
    · simpa [mul_comm] using hdθ.sinh
  have hdd : deriv (deriv α) s = deriv θ s • ![Real.sinh (θ s), Real.cosh (θ s)] :=
    (hd_cs.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) hα')).deriv
  have hκ : lorentzPrincipalCurv α s = |deriv θ s| := by
    rw [lorentzPrincipalCurv_def, hdd, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_sinh_cosh_self, show deriv θ s * (deriv θ s * -1) = -(deriv θ s ^ 2) by ring,
      abs_neg, abs_sq, Real.sqrt_sq_eq_abs]
  refine ⟨hdd, hκ, fun hne ↦ ⟨?_, ?_⟩, fun hpos ↦ ?_⟩
  · exact deriv_deriv_real_ne_zero_of_lorentzPrincipalCurv_ne_zero
      (by rw [hκ]; exact abs_ne_zero.mpr hne)
  · rw [lorentzPrincipalNormal_def, hκ, hdd, smul_smul]
  · rw [lorentzPrincipalNormal_def, hκ, abs_of_pos hpos, hdd, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]

private lemma timelike_hyperbolic_angle_derivs {I : Set ℝ} (hI_open : IsOpen I)
    {α : ℝ → Fin 2 → ℝ} {θ : ℝ → ℝ} (hθ_cd : ∀ s ∈ I, ContDiffAt ℝ 1 θ s)
    (hα' : ∀ s ∈ I, deriv α s = ![Real.sinh (θ s), Real.cosh (θ s)]) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv α) s = deriv θ s • ![Real.cosh (θ s), Real.sinh (θ s)] ∧
      lorentzPrincipalCurv α s = |deriv θ s| ∧
      (deriv θ s ≠ 0 → deriv (deriv α) s ≠ 0 ∧
        lorentzPrincipalNormal α s =
          (|deriv θ s|⁻¹ * deriv θ s) • ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
      (0 < deriv θ s →
        lorentzPrincipalNormal α s = ![Real.cosh (θ s), Real.sinh (θ s)]) := by
  have hdθ := ((hθ_cd s hs).differentiableAt one_ne_zero).hasDerivAt
  have hd_sc : HasDerivAt (fun r ↦ ![Real.sinh (θ r), Real.cosh (θ r)])
      (deriv θ s • ![Real.cosh (θ s), Real.sinh (θ s)]) s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · simpa [mul_comm] using hdθ.sinh
    · simpa [mul_comm] using hdθ.cosh
  have hdd : deriv (deriv α) s = deriv θ s • ![Real.cosh (θ s), Real.sinh (θ s)] :=
    (hd_sc.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) hα')).deriv
  have hκ : lorentzPrincipalCurv α s = |deriv θ s| := by
    rw [lorentzPrincipalCurv_def, hdd, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_cosh_sinh_self, mul_one, ← sq, abs_sq, Real.sqrt_sq_eq_abs]
  refine ⟨hdd, hκ, fun hne ↦ ⟨?_, ?_⟩, fun hpos ↦ ?_⟩
  · exact deriv_deriv_real_ne_zero_of_lorentzPrincipalCurv_ne_zero
      (by rw [hκ]; exact abs_ne_zero.mpr hne)
  · rw [lorentzPrincipalNormal_def, hκ, hdd, smul_smul]
  · rw [lorentzPrincipalNormal_def, hκ, abs_of_pos hpos, hdd, smul_smul,
      inv_mul_cancel₀ hpos.ne', one_smul]

private lemma dual_beta_deriv_affine_of_const_snd {δ : ℝ} {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (harc : IsDualLorentzArcLengthOn δ γ I) (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s)
    (hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0) {m : ℝ}
    (hsnd : ∀ s ∈ I, (dualLorentzCurvature δ γ s).snd = m) (L : LorentzIso) :
    ∃ n : ℝ, ∀ s ∈ I,
      deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
        (m * s + n) • lorentzPrincipalNormal (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  let γ' := dualLorentzIso L ∘ γ
  have harc' : IsDualLorentzArcLengthOn δ γ' I := harc.comp_dualLorentzIso L
  have hγ'3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ' s :=
    fun s hs ↦ dualLorentzIso_contDiffAt_comp L (hγ3 s hs)
  have hα'2 : ∀ s ∈ I, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s :=
    fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ3 s hs).of_le h2le3)).1
  have hα''_iso : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ')) s ≠ 0 := fun s hs ↦ by
    rw [dualVecReal_comp_dualLorentzIso L γ, L.deriv_deriv_comp (hα'2 s hs)]
    exact mulVec_ne_zero_of_isLorentzLinearIso L (hα'' s hs)
  obtain ⟨hf_cd, hβ'_eq, -, -, hκ'_eq⟩ :=
    dual_beta_normal_coeff_of_arcLength hI_open harc' hγ'3 hα''_iso
  let f : ℝ → ℝ := fun s ↦ -δ * lorentzInner (deriv (dualVecDual ∘ γ') s)
    (lorentzPrincipalNormal (dualVecReal ∘ γ') s)
  have hf_der : ∀ s ∈ I, deriv f s = m := fun s hs ↦ by
    have hinv := dualLorentzCurvature_comp_dualLorentzIso L δ ((hγ3 s hs).of_le h2le3)
    have h1 := congrArg TrivSqZeroExt.snd (hκ'_eq s hs)
    change (dualLorentzCurvature δ γ' s).snd = deriv f s at h1
    rw [hinv, hsnd s hs] at h1
    exact h1.symm
  obtain ⟨s₀, hs₀⟩ := hI_ne
  refine ⟨f s₀ - m * s₀, fun s hs ↦ ?_⟩
  have hconst : f s - m * s = f s₀ - m * s₀ :=
    eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv (f := fun t ↦ f t - m * t)
      (fun t ht ↦ by
        have hdt := ((hf_cd t ht).differentiableAt one_ne_zero).hasDerivAt
        have hdm : HasDerivAt (fun x : ℝ ↦ m * x) m t := by
          simpa using (hasDerivAt_id t).const_mul m
        exact (hdt.sub hdm).congr_deriv (by rw [hf_der t ht, sub_self])) hs hs₀
  have hfs : f s = m * s + (f s₀ - m * s₀) := by linarith
  simpa [f, hfs] using hβ'_eq s hs

private lemma dual_beta_eq_of_hasDerivAt_model {I : Set ℝ} (hI_ne : I.Nonempty)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {β model0 : ℝ → Fin 2 → ℝ}
    (hβ : ∀ s ∈ I, DifferentiableAt ℝ β s)
    (hder : ∀ s ∈ I, HasDerivAt model0 (deriv β s) s) :
    ∃ β₀ : Fin 2 → ℝ, ∀ s ∈ I, β s = model0 s + β₀ := by
  obtain ⟨s₀, hs₀⟩ := hI_ne
  refine ⟨β s₀ - model0 s₀, fun s hs ↦ ?_⟩
  have hdiff : ∀ t ∈ I, HasDerivAt (fun x ↦ β x - (model0 x + (β s₀ - model0 s₀))) 0 t :=
    fun t ht ↦ ((hβ t ht).hasDerivAt.sub ((hder t ht).add_const _)).congr_deriv (sub_self _)
  have hconst := eq_of_hasDerivAt_zero_on_open_convex hI_open hI_conv hdiff hs hs₀
  rw [add_sub_cancel, sub_self] at hconst
  exact sub_eq_zero.mp hconst

private lemma cor_k_eq_k_spacelike_of_angle {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn 1 γ I)
    (hγ2 : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ)
    (hθ : ∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0)
    (hα' : ∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
      ![Real.cosh (θ s), Real.sinh (θ s)])
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
      m • ![Real.sinh (θ s), Real.cosh (θ s)]) :
    ∀ s ∈ I, dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
      lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0 := by
  let γ' := dualLorentzIso L ∘ γ
  have harc' : IsDualLorentzArcLengthOn 1 γ' I := harc.comp_dualLorentzIso L
  have hreal := dualVecReal_comp_dualLorentzIso L γ
  intro s hs
  have hα_cd2 : ContDiffAt ℝ 2 (dualVecReal ∘ γ) s := (contDiffAt_dualVec_iff.mp (hγ2 s hs)).1
  have hang := spacelike_hyperbolic_angle_derivs hI_open (fun r hr ↦ (hθ r hr).1) hα' hs
  have hne := (hθ s hs).2
  have hα''_iso : deriv (deriv (dualVecReal ∘ γ')) s ≠ 0 := (hang.2.2.1 hne).1
  have hN_iso := (hang.2.2.1 hne).2
  have hdθ := (((hθ s hs).1).differentiableAt one_ne_zero).hasDerivAt
  have hβ''_hd : HasDerivAt (fun r ↦ m • ![Real.sinh (θ r), Real.cosh (θ r)])
      ((m * deriv θ s) • ![Real.cosh (θ s), Real.sinh (θ s)]) s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · simpa [mul_comm, mul_left_comm, mul_assoc] using hdθ.sinh.const_mul m
    · simpa [mul_comm, mul_left_comm, mul_assoc] using hdθ.cosh.const_mul m
  have hβ'' : deriv (deriv (dualVecDual ∘ γ')) s =
      (m * deriv θ s) • ![Real.cosh (θ s), Real.sinh (θ s)] :=
    (hβ''_hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) hβ')).deriv
  have horth : lorentzInner (deriv (deriv (dualVecDual ∘ γ')) s)
      (lorentzPrincipalNormal (dualVecReal ∘ γ') s) = 0 := by
    rw [hβ'', hN_iso, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_cosh_sinh_ortho, mul_zero, mul_zero]
  have hpure := (dualLorentzCurvature_pure_real_iff hI_open harc' hs
    (dualLorentzIso_contDiffAt_comp L (hγ2 s hs)) hα''_iso).1.mpr horth
  rw [dualLorentzCurvature_comp_dualLorentzIso L 1 (hγ2 s hs), hreal,
    lorentzPrincipalCurv_lorentzIso_comp L hα_cd2] at hpure
  refine ⟨hpure, ?_⟩
  rw [← lorentzPrincipalCurv_lorentzIso_comp L hα_cd2, ← hreal, hang.2.1]
  exact abs_ne_zero.mpr hne

private lemma cor_k_eq_k_timelike_of_angle {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn (-1) γ I)
    (hγ2 : ∀ s ∈ I, ContDiffAt ℝ 2 γ s) (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ)
    (hθ : ∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0)
    (hα' : ∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
      ![Real.sinh (θ s), Real.cosh (θ s)])
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
      m • ![Real.cosh (θ s), Real.sinh (θ s)]) :
    ∀ s ∈ I, dualLorentzCurvature (-1) γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
      lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0 := by
  let γ' := dualLorentzIso L ∘ γ
  have harc' : IsDualLorentzArcLengthOn (-1) γ' I := harc.comp_dualLorentzIso L
  have hreal := dualVecReal_comp_dualLorentzIso L γ
  intro s hs
  have hα_cd2 : ContDiffAt ℝ 2 (dualVecReal ∘ γ) s := (contDiffAt_dualVec_iff.mp (hγ2 s hs)).1
  have hang := timelike_hyperbolic_angle_derivs hI_open (fun r hr ↦ (hθ r hr).1) hα' hs
  have hne := (hθ s hs).2
  have hα''_iso : deriv (deriv (dualVecReal ∘ γ')) s ≠ 0 := (hang.2.2.1 hne).1
  have hN_iso := (hang.2.2.1 hne).2
  have hdθ := (((hθ s hs).1).differentiableAt one_ne_zero).hasDerivAt
  have hβ''_hd : HasDerivAt (fun r ↦ m • ![Real.cosh (θ r), Real.sinh (θ r)])
      ((m * deriv θ s) • ![Real.sinh (θ s), Real.cosh (θ s)]) s := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp
    · simpa [mul_comm, mul_left_comm, mul_assoc] using hdθ.cosh.const_mul m
    · simpa [mul_comm, mul_left_comm, mul_assoc] using hdθ.sinh.const_mul m
  have hβ'' : deriv (deriv (dualVecDual ∘ γ')) s =
      (m * deriv θ s) • ![Real.sinh (θ s), Real.cosh (θ s)] :=
    (hβ''_hd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs) hβ')).deriv
  have horth : lorentzInner (deriv (deriv (dualVecDual ∘ γ')) s)
      (lorentzPrincipalNormal (dualVecReal ∘ γ') s) = 0 := by
    rw [hβ'', hN_iso, lorentzInner_smul_left, lorentzInner_smul_right,
      lorentzInner_comm, lorentzInner_cosh_sinh_ortho, mul_zero, mul_zero]
  have hpure := (dualLorentzCurvature_pure_real_iff hI_open harc' hs
    (dualLorentzIso_contDiffAt_comp L (hγ2 s hs)) hα''_iso).1.mpr horth
  rw [dualLorentzCurvature_comp_dualLorentzIso L (-1) (hγ2 s hs), hreal,
    lorentzPrincipalCurv_lorentzIso_comp L hα_cd2] at hpure
  refine ⟨hpure, ?_⟩
  rw [← lorentzPrincipalCurv_lorentzIso_comp L hα_cd2, ← hreal, hang.2.1]
  exact abs_ne_zero.mpr hne

/-! ### 2. Purely Real Dual Curvature and Corollary `\label{k=k}` -/

/-- A dual arc-length curve `γ` has purely real nonzero curvature `(κ_γ s).snd = 0 ∧ κ_γ s ≠ 0`
if and only if `κ_γ s = inl (κ_α s)` and `κ_α s ≠ 0` (`dualcurves.tex`, line 521). -/
theorem dualLorentzCurvature_pure_real_ne_zero_iff {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn δ γ I) {s : ℝ} (hs : s ∈ I)
    (hγ2 : ContDiffAt ℝ 2 γ s) :
    ((dualLorentzCurvature δ γ s).snd = 0 ∧ dualLorentzCurvature δ γ s ≠ 0) ↔
      (dualLorentzCurvature δ γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) := by
  constructor
  · rintro ⟨hsnd, hne⟩
    have hfst : (dualLorentzCurvature δ γ s).fst ≠ 0 := by
      intro h0
      exact hne (by ext <;> simp [h0, hsnd])
    have hα'' := deriv_deriv_real_ne_zero_of_dualLorentzCurvature_fst_ne_zero hγ2 hfst
    have hk := (prop_ltnk hI_open harc hs hγ2 hα'').2.2
    have hfst_eq : (dualLorentzCurvature δ γ s).fst = lorentzPrincipalCurv (dualVecReal ∘ γ) s :=
      congrArg TrivSqZeroExt.fst hk
    refine ⟨?_, hfst_eq ▸ hfst⟩
    ext
    · rw [hfst_eq, fst_inl]
    · rw [hsnd, snd_inl]
  · rintro ⟨heq, hne⟩
    refine ⟨by rw [heq, snd_inl], fun h0 ↦ hne ?_⟩
    have hfst := congrArg TrivSqZeroExt.fst (heq.symm.trans h0)
    simpa only [fst_inl, fst_zero] using hfst

/-- **Corollary `\label{k=k}` (spacelike case, principal angle `θ' = κ_α > 0`)**:
A `C^3` spacelike arc-length curve `γ` with `β' ≠ 0` on a nonempty open convex `I` satisfies
`κ_γ = inl κ_α` and `κ_α ≠ 0` on `I` if and only if, up to a Lorentzian isometry `L`,
`α'(s) = (cosh θ(s), sinh θ(s))` and `β'(s) = m (sinh θ(s), cosh θ(s))` with `θ' > 0` and
nonzero constant `m ≠ 0`. -/
theorem cor_k_eq_k_spacelike {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn 1 γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ),
        m ≠ 0 ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ 0 < deriv θ s) ∧
          (∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
            ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
          (∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
            m • ![Real.sinh (θ s), Real.cosh (θ s)]) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · intro hκ
    have hcomp := (isDualLorentzArcLengthOn_iff_components 1 γ I).mp harc
    have hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s :=
      fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ3 s hs).of_le h2le3)).1
    have hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0 :=
      fun s hs ↦ deriv_deriv_real_ne_zero_of_lorentzPrincipalCurv_ne_zero (hκ s hs).2
    obtain ⟨L, θ, hθ_cd, hα_eq, hθ'⟩ :=
      spacelike_unitSpeed_integration hI_ne hI_open hI_conv hcomp.1 hα2 hα''
    rw [← dualVecReal_comp_dualLorentzIso L γ] at hα_eq
    obtain ⟨m, hm_eq⟩ := dual_beta_deriv_affine_of_const_snd hI_ne hI_open hI_conv harc hγ3 hα''
      (m := 0) (fun s hs ↦ by rw [(hκ s hs).1, snd_inl]) L
    have hθ_pos : ∀ s ∈ I, 0 < deriv θ s := fun s hs ↦ by
      rw [hθ' s hs]
      exact lorentzPrincipalCurv_pos hI_open hcomp.1 hs (hα2 s hs) (hα'' s hs)
    have hβ_eq : ∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
        m • ![Real.sinh (θ s), Real.cosh (θ s)] := fun s hs ↦ by
      have hang := spacelike_hyperbolic_angle_derivs hI_open hθ_cd hα_eq hs
      have h1 := hm_eq s hs
      rw [zero_mul, zero_add] at h1
      exact h1.trans (by rw [hang.2.2.2 (hθ_pos s hs)])
    obtain ⟨s₀, hs₀⟩ := hI_ne
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hβ1 : DifferentiableAt ℝ (dualVecDual ∘ γ) s₀ :=
        ((contDiffAt_dualVec_iff.mp ((hγ3 s₀ hs₀).of_le h1le3)).2).differentiableAt one_ne_zero
      have h0 := hβ_eq s₀ hs₀
      rw [hm0, zero_smul, dualVecDual_deriv_comp_dualLorentzIso L hβ1] at h0
      exact mulVec_ne_zero_of_isLorentzLinearIso L (hβ' s₀ hs₀) h0
    exact ⟨L, θ, m, hm_ne, fun s hs ↦ ⟨hθ_cd s hs, hθ_pos s hs⟩, hα_eq, hβ_eq⟩
  · rintro ⟨L, θ, m, -, hθ, hα', hβ'⟩
    exact cor_k_eq_k_spacelike_of_angle hI_open harc (fun s hs ↦ (hγ3 s hs).of_le h2le3)
      L θ m (fun s hs ↦ ⟨(hθ s hs).1, (hθ s hs).2.ne'⟩) hα' hβ'

/-- **Corollary `\label{k=k}` (timelike case, principal angle `θ' = κ_α > 0`)**:
A `C^3` timelike arc-length curve `γ` with `β' ≠ 0` on a nonempty open convex `I` satisfies
`κ_γ = inl κ_α` and `κ_α ≠ 0` on `I` if and only if, up to a Lorentzian isometry `L`,
`α'(s) = (sinh θ(s), cosh θ(s))` and `β'(s) = m (cosh θ(s), sinh θ(s))` with `θ' > 0` and
nonzero constant `m ≠ 0`. -/
theorem cor_k_eq_k_timelike {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn (-1) γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature (-1) γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ),
        m ≠ 0 ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ 0 < deriv θ s) ∧
          (∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
            ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
          (∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
            m • ![Real.cosh (θ s), Real.sinh (θ s)]) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · intro hκ
    have hcomp := (isDualLorentzArcLengthOn_iff_components (-1) γ I).mp harc
    have hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s :=
      fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ3 s hs).of_le h2le3)).1
    have hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0 :=
      fun s hs ↦ deriv_deriv_real_ne_zero_of_lorentzPrincipalCurv_ne_zero (hκ s hs).2
    obtain ⟨L, θ, hθ_cd, hα_eq, hθ'⟩ :=
      timelike_unitSpeed_integration hI_ne hI_open hI_conv hcomp.1 hα2 hα''
    rw [← dualVecReal_comp_dualLorentzIso L γ] at hα_eq
    obtain ⟨m, hm_eq⟩ := dual_beta_deriv_affine_of_const_snd hI_ne hI_open hI_conv harc hγ3 hα''
      (m := 0) (fun s hs ↦ by rw [(hκ s hs).1, snd_inl]) L
    have hθ_pos : ∀ s ∈ I, 0 < deriv θ s := fun s hs ↦ by
      rw [hθ' s hs]
      exact lorentzPrincipalCurv_pos hI_open hcomp.1 hs (hα2 s hs) (hα'' s hs)
    have hβ_eq : ∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
        m • ![Real.cosh (θ s), Real.sinh (θ s)] := fun s hs ↦ by
      have hang := timelike_hyperbolic_angle_derivs hI_open hθ_cd hα_eq hs
      have h1 := hm_eq s hs
      rw [zero_mul, zero_add] at h1
      exact h1.trans (by rw [hang.2.2.2 (hθ_pos s hs)])
    obtain ⟨s₀, hs₀⟩ := hI_ne
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hβ1 : DifferentiableAt ℝ (dualVecDual ∘ γ) s₀ :=
        ((contDiffAt_dualVec_iff.mp ((hγ3 s₀ hs₀).of_le h1le3)).2).differentiableAt one_ne_zero
      have h0 := hβ_eq s₀ hs₀
      rw [hm0, zero_smul, dualVecDual_deriv_comp_dualLorentzIso L hβ1] at h0
      exact mulVec_ne_zero_of_isLorentzLinearIso L (hβ' s₀ hs₀) h0
    exact ⟨L, θ, m, hm_ne, fun s hs ↦ ⟨hθ_cd s hs, hθ_pos s hs⟩, hα_eq, hβ_eq⟩
  · rintro ⟨L, θ, m, -, hθ, hα', hβ'⟩
    exact cor_k_eq_k_timelike_of_angle hI_open harc (fun s hs ↦ (hγ3 s hs).of_le h2le3)
      L θ m (fun s hs ↦ ⟨(hθ s hs).1, (hθ s hs).2.ne'⟩) hα' hβ'

/-- **Corollary `\label{k=k}` (spacelike case, signed angle `θ' ≠ 0`)**:
Allowing the orientation-reversing reflection `diag(1, -1)` (which negates both `θ` and `m`)
achieves `0 < m` in an exact equivalence when `0 < θ'` is relaxed to `θ' ≠ 0`. -/
theorem cor_k_eq_k_spacelike_signed {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn 1 γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ),
        0 < m ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0) ∧
          (∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
            ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
          (∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
            m • ![Real.sinh (θ s), Real.cosh (θ s)]) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · intro hκ
    obtain ⟨L, θ, m, hm_ne, hθ, hα_eq, hβ_eq⟩ :=
      (cor_k_eq_k_spacelike hI_ne hI_open hI_conv hγ3 harc hβ').mp hκ
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · let R := LorentzIso.ofLinear lorentzMetricMat isLorentzLinearIso_lorentzMetricMat
      refine ⟨R.comp L, -θ, -m, neg_pos.mpr hm_neg, fun s hs ↦ ⟨(hθ s hs).1.neg, ?_⟩,
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hd : deriv (-θ) s = -deriv θ s :=
          (((hθ s hs).1.differentiableAt one_ne_zero).hasDerivAt.neg).deriv
        rw [hd]; exact neg_ne_zero.mpr (hθ s hs).2.ne'
      · have hcomp : dualVecReal ∘ (dualLorentzIso (R.comp L) ∘ γ) =
            R ∘ (dualVecReal ∘ (dualLorentzIso L ∘ γ)) := by
          funext t; simp [dualLorentzIso_comp]
        have hd1 : DifferentiableAt ℝ (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s :=
          ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L (hγ3 s hs)).of_le
            h1le3)).1).differentiableAt one_ne_zero
        rw [hcomp, R.deriv_comp hd1, hα_eq s hs]
        ext i; fin_cases i <;> simp [R]
      · have hcomp : dualVecDual ∘ (dualLorentzIso (R.comp L) ∘ γ) =
            dualVecDual ∘ (dualLorentzIso R ∘ (dualLorentzIso L ∘ γ)) := by
          funext t; simp [dualLorentzIso_comp]
        have hd1 : DifferentiableAt ℝ (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s :=
          ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L (hγ3 s hs)).of_le
            h1le3)).2).differentiableAt one_ne_zero
        rw [hcomp, dualVecDual_deriv_comp_dualLorentzIso R hd1, hβ_eq s hs]
        ext i; fin_cases i <;> simp [R]
    · exact ⟨L, θ, m, hm_pos, fun s hs ↦ ⟨(hθ s hs).1, (hθ s hs).2.ne'⟩, hα_eq, hβ_eq⟩
  · rintro ⟨L, θ, m, -, hθ, hα', hβ'⟩
    exact cor_k_eq_k_spacelike_of_angle hI_open harc (fun s hs ↦ (hγ3 s hs).of_le h2le3)
      L θ m hθ hα' hβ'

/-- **Corollary `\label{k=k}` (timelike case, signed angle `θ' ≠ 0`)**:
Allowing the orientation-reversing reflection `diag(-1, 1)` (which negates both `θ` and `m`)
achieves `0 < m` in an exact equivalence when `0 < θ'` is relaxed to `θ' ≠ 0`. -/
theorem cor_k_eq_k_timelike_signed {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn (-1) γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature (-1) γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ),
        0 < m ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0) ∧
          (∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
            ![Real.sinh (θ s), Real.cosh (θ s)]) ∧
          (∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
            m • ![Real.cosh (θ s), Real.sinh (θ s)]) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · intro hκ
    obtain ⟨L, θ, m, hm_ne, hθ, hα_eq, hβ_eq⟩ :=
      (cor_k_eq_k_timelike hI_ne hI_open hI_conv hγ3 harc hβ').mp hκ
    rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
    · let S := LorentzIso.ofLinear (-lorentzMetricMat) isLorentzLinearIso_lorentzMetricMat.neg
      refine ⟨S.comp L, -θ, -m, neg_pos.mpr hm_neg, fun s hs ↦ ⟨(hθ s hs).1.neg, ?_⟩,
        fun s hs ↦ ?_, fun s hs ↦ ?_⟩
      · have hd : deriv (-θ) s = -deriv θ s :=
          (((hθ s hs).1.differentiableAt one_ne_zero).hasDerivAt.neg).deriv
        rw [hd]; exact neg_ne_zero.mpr (hθ s hs).2.ne'
      · have hcomp : dualVecReal ∘ (dualLorentzIso (S.comp L) ∘ γ) =
            S ∘ (dualVecReal ∘ (dualLorentzIso L ∘ γ)) := by
          funext t; simp [dualLorentzIso_comp]
        have hd1 : DifferentiableAt ℝ (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s :=
          ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L (hγ3 s hs)).of_le
            h1le3)).1).differentiableAt one_ne_zero
        rw [hcomp, S.deriv_comp hd1, hα_eq s hs]
        ext i; fin_cases i <;> simp [S, Matrix.neg_mulVec]
      · have hcomp : dualVecDual ∘ (dualLorentzIso (S.comp L) ∘ γ) =
            dualVecDual ∘ (dualLorentzIso S ∘ (dualLorentzIso L ∘ γ)) := by
          funext t; simp [dualLorentzIso_comp]
        have hd1 : DifferentiableAt ℝ (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s :=
          ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L (hγ3 s hs)).of_le
            h1le3)).2).differentiableAt one_ne_zero
        rw [hcomp, dualVecDual_deriv_comp_dualLorentzIso S hd1, hβ_eq s hs]
        ext i; fin_cases i <;> simp [S, Matrix.neg_mulVec]
    · exact ⟨L, θ, m, hm_pos, fun s hs ↦ ⟨(hθ s hs).1, (hθ s hs).2.ne'⟩, hα_eq, hβ_eq⟩
  · rintro ⟨L, θ, m, -, hθ, hα', hβ'⟩
    exact cor_k_eq_k_timelike_of_angle hI_open harc (fun s hs ↦ (hγ3 s hs).of_le h2le3)
      L θ m hθ hα' hβ'

private lemma dual_integral_equiv_of_deriv {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ1 : ∀ s ∈ I, ContDiffAt ℝ 1 γ s) {g₀ g₁ h₀ h₁ : ℝ → ℝ}
    (hg₀ : ContinuousOn g₀ I) (hg₁ : ContinuousOn g₁ I)
    (hh₀ : ContinuousOn h₀ I) (hh₁ : ContinuousOn h₁ I) (m : ℝ) :
    (∃ L : LorentzIso,
      (∀ s ∈ I, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s = ![g₀ s, g₁ s]) ∧
      (∀ s ∈ I, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s = m • ![h₀ s, h₁ s])) ↔
    ∃ (L : LorentzIso) (β₀ : Fin 2 → ℝ), ∀ s ∈ I,
      dualLorentzIso L (γ s) =
        dualVecMk ![∫ u in s₀..s, g₀ u, ∫ u in s₀..s, g₁ u]
          (m • ![∫ u in s₀..s, h₀ u, ∫ u in s₀..s, h₁ u] + β₀) := by
  have hint_eq : ∀ {f q : ℝ → ℝ}, (∀ s ∈ I, DifferentiableAt ℝ f s) → ContinuousOn q I →
      (∀ s ∈ I, deriv f s = q s) → ∀ s ∈ I, f s - f s₀ = ∫ u in s₀..s, q u :=
    fun {f} {q} hf hq hder s hs ↦ by
      have hsub := hI_conv.ordConnected.uIcc_subset hs₀ hs
      have hint : IntervalIntegrable q MeasureTheory.volume s₀ s :=
        (hq.mono hsub).intervalIntegrable
      have hhd : ∀ u ∈ Set.uIcc s₀ s, HasDerivAt f (q u) u := fun u hu ↦
        hder u (hsub hu) ▸ (hf u (hsub hu)).hasDerivAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hhd hint).symm
  have hderiv_int : ∀ {q : ℝ → ℝ}, ContinuousOn q I → ∀ s ∈ I,
      HasDerivAt (fun t ↦ ∫ u in s₀..t, q u) (q s) s := fun {q} hq s hs ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hq.mono (hI_conv.ordConnected.uIcc_subset hs₀ hs)).intervalIntegrable)
      (hq.stronglyMeasurableAtFilter hI_open s hs)
      ((hq s hs).continuousAt (hI_open.mem_nhds hs))
  constructor
  · rintro ⟨L₀, hα', hβ'⟩
    let L := (LorentzIso.ofTrans (-(L₀ (dualVecReal (γ s₀))))).comp L₀
    let β₀ : Fin 2 → ℝ := dualVecDual (dualLorentzIso L₀ (γ s₀))
    have hL_real : ∀ s, dualVecReal (dualLorentzIso L (γ s)) =
        dualVecReal (dualLorentzIso L₀ (γ s)) - dualVecReal (dualLorentzIso L₀ (γ s₀)) :=
      fun s ↦ by
        simp only [L, dualVecReal_dualLorentzIso, LorentzIso.comp_apply, LorentzIso.ofTrans_apply]
        abel
    have hL_dual : ∀ s, dualVecDual (dualLorentzIso L (γ s)) =
        dualVecDual (dualLorentzIso L₀ (γ s)) := fun s ↦ by
      simp only [L, dualVecDual_dualLorentzIso, LorentzIso.comp_linear,
        LorentzIso.ofTrans_linear, Matrix.one_mul]
    have hdiff_r : ∀ t ∈ I, DifferentiableAt ℝ (dualVecReal ∘ (dualLorentzIso L₀ ∘ γ)) t :=
      fun t ht ↦ ((contDiffAt_dualVec_iff.mp (dualLorentzIso_contDiffAt_comp L₀ (hγ1 t ht))).1
        ).differentiableAt one_ne_zero
    have hdiff_d : ∀ t ∈ I, DifferentiableAt ℝ (dualVecDual ∘ (dualLorentzIso L₀ ∘ γ)) t :=
      fun t ht ↦ ((contDiffAt_dualVec_iff.mp (dualLorentzIso_contDiffAt_comp L₀ (hγ1 t ht))).2
        ).differentiableAt one_ne_zero
    refine ⟨L, β₀, fun s hs ↦ ?_⟩
    rw [← dualVecMk_real_dual (dualLorentzIso L (γ s))]
    refine congrArg₂ dualVecMk ?_ ?_
    · rw [hL_real s]
      ext i; fin_cases i
      · exact hint_eq (fun t ht ↦ differentiableAt_pi.mp (hdiff_r t ht) 0) hg₀
          (fun t ht ↦ by
            have h0 := (hasDerivAt_pi.mp (hdiff_r t ht).hasDerivAt 0).deriv
            simpa [hα' t ht] using h0) s hs
      · exact hint_eq (fun t ht ↦ differentiableAt_pi.mp (hdiff_r t ht) 1) hg₁
          (fun t ht ↦ by
            have h1 := (hasDerivAt_pi.mp (hdiff_r t ht).hasDerivAt 1).deriv
            simpa [hα' t ht] using h1) s hs
    · rw [hL_dual s]
      ext i; fin_cases i
      · have h0 := hint_eq (q := fun u ↦ m * h₀ u)
          (fun t ht ↦ differentiableAt_pi.mp (hdiff_d t ht) 0)
          (continuousOn_const.mul hh₀)
          (fun t ht ↦ by
            have hd := (hasDerivAt_pi.mp (hdiff_d t ht).hasDerivAt 0).deriv
            simpa [hβ' t ht] using hd) s hs
        rw [intervalIntegral.integral_const_mul] at h0
        dsimp only [Function.comp_apply] at h0
        change dualVecDual (dualLorentzIso L₀ (γ s)) 0 =
          m * (∫ u in s₀..s, h₀ u) + β₀ 0
        exact eq_add_of_sub_eq h0
      · have h1 := hint_eq (q := fun u ↦ m * h₁ u)
          (fun t ht ↦ differentiableAt_pi.mp (hdiff_d t ht) 1)
          (continuousOn_const.mul hh₁)
          (fun t ht ↦ by
            have hd := (hasDerivAt_pi.mp (hdiff_d t ht).hasDerivAt 1).deriv
            simpa [hβ' t ht] using hd) s hs
        rw [intervalIntegral.integral_const_mul] at h1
        dsimp only [Function.comp_apply] at h1
        change dualVecDual (dualLorentzIso L₀ (γ s)) 1 =
          m * (∫ u in s₀..s, h₁ u) + β₀ 1
        exact eq_add_of_sub_eq h1
  · rintro ⟨L, β₀, heq⟩
    refine ⟨L, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · have hreal_eq : ∀ t ∈ I, (dualVecReal ∘ (dualLorentzIso L ∘ γ)) t =
          ![∫ u in s₀..t, g₀ u, ∫ u in s₀..t, g₁ u] := fun t ht ↦ by
        simp only [Function.comp_apply, heq t ht, dualVecReal_dualVecMk]
      have hhd : HasDerivAt (fun t ↦ ![∫ u in s₀..t, g₀ u, ∫ u in s₀..t, g₁ u])
          ![g₀ s, g₁ s] s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        exacts [hderiv_int hg₀ s hs, hderiv_int hg₁ s hs]
      exact (hhd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs)
        hreal_eq)).deriv
    · have hdual_eq : ∀ t ∈ I, (dualVecDual ∘ (dualLorentzIso L ∘ γ)) t =
          m • ![∫ u in s₀..t, h₀ u, ∫ u in s₀..t, h₁ u] + β₀ := fun t ht ↦ by
        simp only [Function.comp_apply, heq t ht, dualVecDual_dualVecMk]
      have hhd : HasDerivAt (fun t ↦ m • ![∫ u in s₀..t, h₀ u, ∫ u in s₀..t, h₁ u] + β₀)
          (m • ![h₀ s, h₁ s]) s := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · simpa using ((hderiv_int hh₀ s hs).const_mul m).add_const (β₀ 0)
        · simpa using ((hderiv_int hh₁ s hs).const_mul m).add_const (β₀ 1)
      exact (hhd.congr_of_eventuallyEq (Filter.eventually_of_mem (hI_open.mem_nhds hs)
        hdual_eq)).deriv

/-- **Corollary `\label{k=k}` (spacelike integrated form, signed angle `θ' ≠ 0`, `0 < m`)**
(`dualcurves.tex`, lines 486--499):
For any basepoint `s₀ ∈ I` on open convex `I`, a `C^3` spacelike arc-length curve `γ` with `β' ≠ 0`
satisfies `κ_γ = inl κ_α` and `κ_α ≠ 0` on `I` if and only if, up to a Lorentzian isometry `L` and
dual translation constant `β₀`, `γ` admits the exact integral parametrization
`γ(s) = (∫_{s₀}^s cosh θ, ∫_{s₀}^s sinh θ) + ε (m (∫_{s₀}^s sinh θ, ∫_{s₀}^s cosh θ) + β₀)`
with `m > 0` and `|θ'| = κ_α > 0`. -/
theorem cor_k_eq_k_spacelike_integral {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn 1 γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ) (β₀ : Fin 2 → ℝ),
        0 < m ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0) ∧
          ∀ s ∈ I, dualLorentzIso L (γ s) =
            dualVecMk ![∫ u in s₀..s, Real.cosh (θ u), ∫ u in s₀..s, Real.sinh (θ u)]
              (m • ![∫ u in s₀..s, Real.sinh (θ u), ∫ u in s₀..s, Real.cosh (θ u)] + β₀) := by
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  rw [cor_k_eq_k_spacelike_signed ⟨s₀, hs₀⟩ hI_open hI_conv hγ3 harc hβ']
  constructor
  · rintro ⟨L, θ, m, hm, hθ, hα', hβ'⟩
    have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ s hs).1.continuousAt.continuousWithinAt
    obtain ⟨L', β₀, heq⟩ := (dual_integral_equiv_of_deriv hI_open hI_conv hs₀
      (fun s hs ↦ (hγ3 s hs).of_le h1le3) (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont) m).mp ⟨L, hα', hβ'⟩
    exact ⟨L', θ, m, β₀, hm, hθ, heq⟩
  · rintro ⟨L, θ, m, β₀, hm, hθ, heq⟩
    have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ s hs).1.continuousAt.continuousWithinAt
    obtain ⟨L', hα', hβ'⟩ := (dual_integral_equiv_of_deriv hI_open hI_conv hs₀
      (fun s hs ↦ (hγ3 s hs).of_le h1le3) (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont) m).mpr ⟨L, β₀, heq⟩
    exact ⟨L', θ, m, hm, hθ, hα', hβ'⟩

/-- **Corollary `\label{k=k}` (timelike integrated form, signed angle `θ' ≠ 0`, `0 < m`)**
(`dualcurves.tex`, lines 486--499):
For any basepoint `s₀ ∈ I` on open convex `I`, a `C^3` timelike arc-length curve `γ` with `β' ≠ 0`
satisfies `κ_γ = inl κ_α` and `κ_α ≠ 0` on `I` if and only if, up to a Lorentzian isometry `L` and
dual translation constant `β₀`, `γ` admits the exact integral parametrization
`γ(s) = (∫_{s₀}^s sinh θ, ∫_{s₀}^s cosh θ) + ε (m (∫_{s₀}^s cosh θ, ∫_{s₀}^s sinh θ) + β₀)`
with `m > 0` and `|θ'| = κ_α > 0`. -/
theorem cor_k_eq_k_timelike_integral {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) (harc : IsDualLorentzArcLengthOn (-1) γ I)
    (hβ' : ∀ s ∈ I, deriv (dualVecDual ∘ γ) s ≠ 0) :
    (∀ s ∈ I, dualLorentzCurvature (-1) γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s ≠ 0) ↔
      ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ) (β₀ : Fin 2 → ℝ),
        0 < m ∧ (∀ s ∈ I, ContDiffAt ℝ 1 θ s ∧ deriv θ s ≠ 0) ∧
          ∀ s ∈ I, dualLorentzIso L (γ s) =
            dualVecMk ![∫ u in s₀..s, Real.sinh (θ u), ∫ u in s₀..s, Real.cosh (θ u)]
              (m • ![∫ u in s₀..s, Real.cosh (θ u), ∫ u in s₀..s, Real.sinh (θ u)] + β₀) := by
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  rw [cor_k_eq_k_timelike_signed ⟨s₀, hs₀⟩ hI_open hI_conv hγ3 harc hβ']
  constructor
  · rintro ⟨L, θ, m, hm, hθ, hα', hβ'⟩
    have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ s hs).1.continuousAt.continuousWithinAt
    obtain ⟨L', β₀, heq⟩ := (dual_integral_equiv_of_deriv hI_open hI_conv hs₀
      (fun s hs ↦ (hγ3 s hs).of_le h1le3) (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont) m).mp ⟨L, hα', hβ'⟩
    exact ⟨L', θ, m, β₀, hm, hθ, heq⟩
  · rintro ⟨L, θ, m, β₀, hm, hθ, heq⟩
    have hθ_cont : ContinuousOn θ I := fun s hs ↦ (hθ s hs).1.continuousAt.continuousWithinAt
    obtain ⟨L', hα', hβ'⟩ := (dual_integral_equiv_of_deriv hI_open hI_conv hs₀
      (fun s hs ↦ (hγ3 s hs).of_le h1le3) (Real.continuous_sinh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_cosh.comp_continuousOn hθ_cont)
      (Real.continuous_sinh.comp_continuousOn hθ_cont) m).mpr ⟨L, β₀, heq⟩
    exact ⟨L', θ, m, hm, hθ, hα', hβ'⟩

/-- **Proof-step counterexample for Corollary `\label{k=k}` (`dualcurves.tex`, lines 504 & 518)**:
The smooth spacelike arc-length curve
`γ(s) = (sinh s, cosh s) + ε (-cosh s, -sinh s)` satisfies `β' ≠ 0` and `κ_γ = κ_α = 1`, yet admits
no Lorentzian isometry `L`, angle `θ` with `θ' > 0`, and positive constant `m > 0` putting `γ` into
the principal-angle normal form of the proof of Corollary `\label{k=k}`, because `-⟨β', N_α⟩ = -1`
is strictly invariant under `LorentzIso`. (Relaxing `θ' > 0` to `θ' ≠ 0` does achieve `m > 0`, as
proved in `cor_k_eq_k_spacelike_integral`.) -/
theorem erratum_k_eq_k_negative_m :
    let γ : ℝ → Fin 2 → DualNumber ℝ := fun s ↦
      dualVecMk ![Real.sinh s, Real.cosh s] ![-Real.cosh s, -Real.sinh s]
    ContDiff ℝ ⊤ γ ∧
      IsDualLorentzArcLengthOn 1 γ univ ∧
      (∀ s : ℝ, deriv (dualVecDual ∘ γ) s ≠ 0) ∧
      (∀ s : ℝ, dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s = 1) ∧
      ¬ ∃ (L : LorentzIso) (θ : ℝ → ℝ) (m : ℝ),
        0 < m ∧ (∀ s : ℝ, ContDiffAt ℝ 1 θ s ∧ 0 < deriv θ s) ∧
          (∀ s : ℝ, deriv (dualVecReal ∘ (dualLorentzIso L ∘ γ)) s =
            ![Real.cosh (θ s), Real.sinh (θ s)]) ∧
          (∀ s : ℝ, deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) s =
            m • ![Real.sinh (θ s), Real.cosh (θ s)]) := by
  intro γ
  have hα_cd : ContDiff ℝ ⊤ (dualVecReal ∘ γ) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [Real.contDiff_sinh, Real.contDiff_cosh]
  have hβ_cd : ContDiff ℝ ⊤ (dualVecDual ∘ γ) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i; exacts [Real.contDiff_cosh.neg, Real.contDiff_sinh.neg]
  have hγ_cd : ContDiff ℝ ⊤ γ :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      contDiffAt_dualVec_iff.mpr ⟨hα_cd.contDiffAt, hβ_cd.contDiffAt⟩
  have hα_d : ∀ s : ℝ, HasDerivAt (dualVecReal ∘ γ) ![Real.cosh s, Real.sinh s] s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact Real.hasDerivAt_sinh s
    · exact Real.hasDerivAt_cosh s
  have hβ_d : ∀ s : ℝ, HasDerivAt (dualVecDual ∘ γ) ![-Real.sinh s, -Real.cosh s] s := fun s ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact (Real.hasDerivAt_cosh s).neg
    · exact (Real.hasDerivAt_sinh s).neg
  have hα'_eq : ∀ s : ℝ, deriv (dualVecReal ∘ γ) s = ![Real.cosh s, Real.sinh s] :=
    fun s ↦ (hα_d s).deriv
  have hβ'_eq : ∀ s : ℝ, deriv (dualVecDual ∘ γ) s = (-1 : ℝ) • ![Real.sinh s, Real.cosh s] :=
    fun s ↦ by rw [(hβ_d s).deriv]; ext i; fin_cases i <;> simp
  have harc : IsDualLorentzArcLengthOn 1 γ univ := by
    rw [isDualLorentzArcLengthOn_iff_components]
    refine ⟨⟨Or.inl rfl, fun s _ ↦ ⟨hα_cd.contDiffAt.of_le le_top, ?_⟩⟩,
      fun s _ ↦ ⟨hβ_cd.contDiffAt.of_le le_top, ?_⟩⟩
    · rw [hα'_eq s, lorentzInner_cosh_sinh_self]
    · rw [hα'_eq s, hβ'_eq s, lorentzInner_smul_right, lorentzInner_cosh_sinh_ortho, mul_zero]
  have hβ'_ne : ∀ s : ℝ, deriv (dualVecDual ∘ γ) s ≠ 0 := fun s h0 ↦ by
    have h1 := congrFun h0 1
    rw [hβ'_eq s] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Pi.zero_apply, neg_mul,
      one_mul, neg_eq_zero] at h1
    exact (Real.cosh_pos s).ne' h1
  have hang_id : ∀ s : ℝ, deriv (deriv (dualVecReal ∘ γ)) s = ![Real.sinh s, Real.cosh s] ∧
      lorentzPrincipalCurv (dualVecReal ∘ γ) s = 1 ∧
      lorentzPrincipalNormal (dualVecReal ∘ γ) s = ![Real.sinh s, Real.cosh s] := fun s ↦ by
    have h := spacelike_hyperbolic_angle_derivs isOpen_univ (θ := id)
      (fun _ _ ↦ contDiffAt_id) (fun r _ ↦ hα'_eq r) (mem_univ s)
    rw [(hasDerivAt_id s).deriv] at h
    exact ⟨by simpa using h.1, by simpa using h.2.1, h.2.2.2 zero_lt_one⟩
  have hcurv : ∀ s : ℝ,
      dualLorentzCurvature 1 γ s = inl (lorentzPrincipalCurv (dualVecReal ∘ γ) s) ∧
        lorentzPrincipalCurv (dualVecReal ∘ γ) s = 1 := fun s ↦ by
    have hcurv_id := cor_k_eq_k_spacelike_of_angle isOpen_univ harc
      (fun r _ ↦ hγ_cd.contDiffAt.of_le le_top) LorentzIso.id id (-1)
      (fun r _ ↦ ⟨contDiffAt_id, by rw [(hasDerivAt_id r).deriv]; exact one_ne_zero⟩)
      (fun r _ ↦ by
        have hid : dualVecReal ∘ (dualLorentzIso LorentzIso.id ∘ γ) = dualVecReal ∘ γ := by
          funext t; simp
        rw [hid, hα'_eq r]; rfl)
      (fun r _ ↦ by
        have hid : dualVecDual ∘ (dualLorentzIso LorentzIso.id ∘ γ) = dualVecDual ∘ γ := by
          funext t; simp
        rw [hid, hβ'_eq r]; rfl)
      s (mem_univ s)
    exact ⟨hcurv_id.1, (hang_id s).2.1⟩
  refine ⟨hγ_cd, harc, hβ'_ne, hcurv, ?_⟩
  rintro ⟨L, θ, m, hm_pos, hθ, hαL, hβL⟩
  have hinv := dual_normal_coeff_lorentzIso_comp L (hγ_cd.contDiffAt.of_le le_top (x := (0 : ℝ)))
  have hangL := spacelike_hyperbolic_angle_derivs isOpen_univ (fun r _ ↦ (hθ r).1)
    (fun r _ ↦ hαL r) (mem_univ (0 : ℝ))
  have hlhs : lorentzInner (deriv (dualVecDual ∘ (dualLorentzIso L ∘ γ)) 0)
      (lorentzPrincipalNormal (dualVecReal ∘ (dualLorentzIso L ∘ γ)) 0) = -m := by
    rw [hβL 0, hangL.2.2.2 (hθ 0).2, lorentzInner_smul_left, lorentzInner_sinh_cosh_self]; ring
  have hrhs : lorentzInner (deriv (dualVecDual ∘ γ) 0)
      (lorentzPrincipalNormal (dualVecReal ∘ γ) 0) = 1 := by
    rw [hβ'_eq 0, (hang_id 0).2.2, lorentzInner_smul_left, lorentzInner_sinh_cosh_self]; ring
  rw [hlhs, hrhs] at hinv
  linarith

/-! ### 3. Non-Isometry Between Real and Dual Parts (`dualcurves.tex`, lines 523--524) -/

/-- Along an arc-length parametrized curve `γ` in $\mathbb{D}_1^2$ on an open set `I`, if
`β'(s₀) ≠ 0` at some `s₀ ∈ I`, then `α'(s₀)` and `β'(s₀)` have opposite causal characters, so no
Lorentzian isometry `L : LorentzIso` can map `α` to `β` or `β` to `α` on `I`. -/
theorem no_lorentzIso_real_to_dual_of_arcLength {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ : ℝ → Fin 2 → DualNumber ℝ} (harc : IsDualLorentzArcLengthOn δ γ I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) (hβ' : deriv (dualVecDual ∘ γ) s₀ ≠ 0) :
    (¬ ∃ L : LorentzIso, ∀ s ∈ I, L (dualVecReal (γ s)) = dualVecDual (γ s)) ∧
      (¬ ∃ L : LorentzIso, ∀ s ∈ I, L (dualVecDual (γ s)) = dualVecReal (γ s)) := by
  let α := dualVecReal ∘ γ
  let β := dualVecDual ∘ γ
  have hcomp := (isDualLorentzArcLengthOn_iff_components δ γ I).mp harc
  have hα_diff : DifferentiableAt ℝ α s₀ := (hcomp.1.2 s₀ hs₀).1.differentiableAt one_ne_zero
  have hβ_diff : DifferentiableAt ℝ β s₀ := (hcomp.2 s₀ hs₀).1.differentiableAt one_ne_zero
  have hα_norm : lorentzInner (deriv α s₀) (deriv α s₀) = δ := (hcomp.1.2 s₀ hs₀).2
  have horth : lorentzInner (deriv α s₀) (deriv β s₀) = 0 := (hcomp.2 s₀ hs₀).2
  have hne : lorentzInner (deriv α s₀) (deriv α s₀) ≠ lorentzInner (deriv β s₀) (deriv β s₀) := by
    rcases ((isDualLorentzArcLengthOn_iff δ γ I).mp harc).1 with rfl | rfl
    · have hsp : IsSpacelikeVec (deriv α s₀) := by rw [isSpacelikeVec_iff, hα_norm]; norm_num
      have htm := hsp.isTimelikeVec_of_lorentzInner_eq_zero horth hβ'
      rw [isTimelikeVec_iff] at htm; linarith
    · have htm : IsTimelikeVec (deriv α s₀) := by rw [isTimelikeVec_iff, hα_norm]; norm_num
      have hsp := htm.isSpacelikeVec_of_lorentzInner_eq_zero horth hβ'
      rw [isSpacelikeVec_iff] at hsp; linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨L, hL⟩
    have hev : L ∘ α =ᶠ[𝓝 s₀] β := Filter.eventually_of_mem (hI_open.mem_nhds hs₀) hL
    have hd : deriv (L ∘ α) s₀ = deriv β s₀ := hev.deriv_eq
    rw [L.deriv_comp hα_diff] at hd
    exact hne (by rw [← hd, L.lorentzInner_linear_mulVec])
  · rintro ⟨L, hL⟩
    have hev : L ∘ β =ᶠ[𝓝 s₀] α := Filter.eventually_of_mem (hI_open.mem_nhds hs₀) hL
    have hd : deriv (L ∘ β) s₀ = deriv α s₀ := hev.deriv_eq
    rw [L.deriv_comp hβ_diff] at hd
    exact hne (by rw [← hd, L.lorentzInner_linear_mulVec])

/-! ### 4. Constant-Curvature Models, Theorem `\label{lclass}`, and Timelike Remark -/

/-- Canonical real part `r⁻¹ • (sinh (r s), cosh (r s))` of a constant-curvature spacelike curve
with principal curvature `r > 0`. -/
noncomputable def spacelikeConstModelAlpha (r s : ℝ) : Fin 2 → ℝ :=
  r⁻¹ • ![Real.sinh (r * s), Real.cosh (r * s)]

/-- Unfolding identity for `spacelikeConstModelAlpha`. -/
theorem spacelikeConstModelAlpha_def (r s : ℝ) :
    spacelikeConstModelAlpha r s = r⁻¹ • ![Real.sinh (r * s), Real.cosh (r * s)] := by rfl

/-- Canonical dual part of a constant-curvature spacelike curve with dual curvature `(r, m)`
(`r > 0`), affine parameter `n`, and constant offset `β₀`. -/
noncomputable def spacelikeConstModelBeta (r m n : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![-(m / r ^ 2) * Real.sinh (r * s) + (m * s + n) / r * Real.cosh (r * s),
    -(m / r ^ 2) * Real.cosh (r * s) + (m * s + n) / r * Real.sinh (r * s)] + β₀

/-- Unfolding identity for `spacelikeConstModelBeta`. -/
theorem spacelikeConstModelBeta_def (r m n : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    spacelikeConstModelBeta r m n β₀ s =
      ![-(m / r ^ 2) * Real.sinh (r * s) + (m * s + n) / r * Real.cosh (r * s),
        -(m / r ^ 2) * Real.cosh (r * s) + (m * s + n) / r * Real.sinh (r * s)] + β₀ := by rfl

/-- Canonical real part `r⁻¹ • (cosh (r s), sinh (r s))` of a constant-curvature timelike curve
with principal curvature `r > 0`. -/
noncomputable def timelikeConstModelAlpha (r s : ℝ) : Fin 2 → ℝ :=
  r⁻¹ • ![Real.cosh (r * s), Real.sinh (r * s)]

/-- Unfolding identity for `timelikeConstModelAlpha`. -/
theorem timelikeConstModelAlpha_def (r s : ℝ) :
    timelikeConstModelAlpha r s = r⁻¹ • ![Real.cosh (r * s), Real.sinh (r * s)] := by rfl

/-- Canonical dual part of a constant-curvature timelike curve with dual curvature `(r, m)`
(`r > 0`), affine parameter `n`, and constant offset `β₀`. -/
noncomputable def timelikeConstModelBeta (r m n : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![-(m / r ^ 2) * Real.cosh (r * s) + (m * s + n) / r * Real.sinh (r * s),
    -(m / r ^ 2) * Real.sinh (r * s) + (m * s + n) / r * Real.cosh (r * s)] + β₀

/-- Unfolding identity for `timelikeConstModelBeta`. -/
theorem timelikeConstModelBeta_def (r m n : ℝ) (β₀ : Fin 2 → ℝ) (s : ℝ) :
    timelikeConstModelBeta r m n β₀ s =
      ![-(m / r ^ 2) * Real.cosh (r * s) + (m * s + n) / r * Real.sinh (r * s),
        -(m / r ^ 2) * Real.sinh (r * s) + (m * s + n) / r * Real.cosh (r * s)] + β₀ := by rfl

private lemma contDiff_beta_sc (r m n c : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ -(m / r ^ 2) * Real.sinh (r * t) +
      (m * t + n) / r * Real.cosh (r * t) + c) := by
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ r * t) := contDiff_const.mul contDiff_id
  have haff : ContDiff ℝ ⊤ (fun t : ℝ ↦ (m * t + n) / r) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).div_const r
  exact ((contDiff_const.mul (Real.contDiff_sinh.comp hlin)).add
    (haff.mul (Real.contDiff_cosh.comp hlin))).add contDiff_const

private lemma contDiff_beta_cs (r m n c : ℝ) :
    ContDiff ℝ ⊤ (fun t ↦ -(m / r ^ 2) * Real.cosh (r * t) +
      (m * t + n) / r * Real.sinh (r * t) + c) := by
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ r * t) := contDiff_const.mul contDiff_id
  have haff : ContDiff ℝ ⊤ (fun t : ℝ ↦ (m * t + n) / r) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).div_const r
  exact ((contDiff_const.mul (Real.contDiff_cosh.comp hlin)).add
    (haff.mul (Real.contDiff_sinh.comp hlin))).add contDiff_const

private lemma hasDerivAt_beta_sc {r : ℝ} (hr : r ≠ 0) (m n c s : ℝ) :
    HasDerivAt (fun t ↦ -(m / r ^ 2) * Real.sinh (r * t) +
      (m * t + n) / r * Real.cosh (r * t) + c) ((m * s + n) * Real.sinh (r * s)) s := by
  have harg : HasDerivAt (fun t : ℝ ↦ r * t) r s := by simpa using (hasDerivAt_id s).const_mul r
  have h1 : HasDerivAt (fun t : ℝ ↦ -(m / r ^ 2) * Real.sinh (r * t))
      (-(m / r ^ 2) * (Real.cosh (r * s) * r)) s :=
    ((Real.hasDerivAt_sinh (r * s)).comp s harg).const_mul (-(m / r ^ 2))
  have haff : HasDerivAt (fun t : ℝ ↦ (m * t + n) / r) (m / r) s :=
    (by simpa using ((hasDerivAt_id s).const_mul m).add_const n :
      HasDerivAt (fun t : ℝ ↦ m * t + n) m s).div_const r
  have h2 := haff.mul ((Real.hasDerivAt_cosh (r * s)).comp s harg)
  refine ((h1.add h2).add_const c).congr_deriv ?_
  dsimp only [Function.comp_apply]; field_simp [hr]; ring

private lemma hasDerivAt_beta_cs {r : ℝ} (hr : r ≠ 0) (m n c s : ℝ) :
    HasDerivAt (fun t ↦ -(m / r ^ 2) * Real.cosh (r * t) +
      (m * t + n) / r * Real.sinh (r * t) + c) ((m * s + n) * Real.cosh (r * s)) s := by
  have harg : HasDerivAt (fun t : ℝ ↦ r * t) r s := by simpa using (hasDerivAt_id s).const_mul r
  have h1 : HasDerivAt (fun t : ℝ ↦ -(m / r ^ 2) * Real.cosh (r * t))
      (-(m / r ^ 2) * (Real.sinh (r * s) * r)) s :=
    ((Real.hasDerivAt_cosh (r * s)).comp s harg).const_mul (-(m / r ^ 2))
  have haff : HasDerivAt (fun t : ℝ ↦ (m * t + n) / r) (m / r) s :=
    (by simpa using ((hasDerivAt_id s).const_mul m).add_const n :
      HasDerivAt (fun t : ℝ ↦ m * t + n) m s).div_const r
  have h2 := haff.mul ((Real.hasDerivAt_sinh (r * s)).comp s harg)
  refine ((h1.add h2).add_const c).congr_deriv ?_
  dsimp only [Function.comp_apply]; field_simp [hr]; ring

private lemma hasDerivAt_spacelikeConstModelAlpha {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    HasDerivAt (spacelikeConstModelAlpha r) ![Real.cosh (r * s), Real.sinh (r * s)] s := by
  have harg : HasDerivAt (fun t : ℝ ↦ r * t) r s := by simpa using (hasDerivAt_id s).const_mul r
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [spacelikeConstModelAlpha] using
      (((Real.hasDerivAt_sinh (r * s)).comp s harg).const_mul r⁻¹).congr_deriv
        (by field_simp [hr])
  · simpa [spacelikeConstModelAlpha] using
      (((Real.hasDerivAt_cosh (r * s)).comp s harg).const_mul r⁻¹).congr_deriv
        (by field_simp [hr])

private lemma hasDerivAt_timelikeConstModelAlpha {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    HasDerivAt (timelikeConstModelAlpha r) ![Real.sinh (r * s), Real.cosh (r * s)] s := by
  have harg : HasDerivAt (fun t : ℝ ↦ r * t) r s := by simpa using (hasDerivAt_id s).const_mul r
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [timelikeConstModelAlpha] using
      (((Real.hasDerivAt_cosh (r * s)).comp s harg).const_mul r⁻¹).congr_deriv
        (by field_simp [hr])
  · simpa [timelikeConstModelAlpha] using
      (((Real.hasDerivAt_sinh (r * s)).comp s harg).const_mul r⁻¹).congr_deriv
        (by field_simp [hr])

private lemma hasDerivAt_spacelikeConstModelBeta {r : ℝ} (hr : r ≠ 0) (m n : ℝ)
    (β₀ : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (spacelikeConstModelBeta r m n β₀)
      ((m * s + n) • ![Real.sinh (r * s), Real.cosh (r * s)]) s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [spacelikeConstModelBeta] using hasDerivAt_beta_sc hr m n (β₀ 0) s
  · simpa [spacelikeConstModelBeta] using hasDerivAt_beta_cs hr m n (β₀ 1) s

private lemma hasDerivAt_timelikeConstModelBeta {r : ℝ} (hr : r ≠ 0) (m n : ℝ)
    (β₀ : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (timelikeConstModelBeta r m n β₀)
      ((m * s + n) • ![Real.cosh (r * s), Real.sinh (r * s)]) s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [timelikeConstModelBeta] using hasDerivAt_beta_cs hr m n (β₀ 0) s
  · simpa [timelikeConstModelBeta] using hasDerivAt_beta_sc hr m n (β₀ 1) s

private lemma spacelikeConstModel_arcLength_and_curv {r : ℝ} (hr : 0 < r) (m n : ℝ)
    (β₀ : Fin 2 → ℝ) :
    let model : ℝ → Fin 2 → DualNumber ℝ := fun s ↦
      dualVecMk (spacelikeConstModelAlpha r s) (spacelikeConstModelBeta r m n β₀ s)
    ContDiff ℝ ⊤ model ∧
      IsDualLorentzArcLengthOn 1 model univ ∧
      ∀ s : ℝ, dualLorentzCurvature 1 model s = (r, m) := by
  intro model
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ r * t) := contDiff_const.mul contDiff_id
  have hα_cd : ContDiff ℝ ⊤ (spacelikeConstModelAlpha r) := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_sinh.comp hlin)
    · exact contDiff_const.mul (Real.contDiff_cosh.comp hlin)
  have hβ_cd : ContDiff ℝ ⊤ (spacelikeConstModelBeta r m n β₀) := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_beta_sc r m n (β₀ 0)
    · exact contDiff_beta_cs r m n (β₀ 1)
  have hcd : ContDiff ℝ ⊤ model := contDiff_iff_contDiffAt.mpr fun s ↦
    contDiffAt_dualVec_iff.mpr ⟨hα_cd.contDiffAt, hβ_cd.contDiffAt⟩
  have hα'_eq : ∀ s : ℝ, deriv (dualVecReal ∘ model) s = ![Real.cosh (r * s), Real.sinh (r * s)] :=
    fun s ↦ (hasDerivAt_spacelikeConstModelAlpha hr.ne' s).deriv
  have hβ'_eq : ∀ s : ℝ, deriv (dualVecDual ∘ model) s =
      (m * s + n) • ![Real.sinh (r * s), Real.cosh (r * s)] :=
    fun s ↦ (hasDerivAt_spacelikeConstModelBeta hr.ne' m n β₀ s).deriv
  have harc : IsDualLorentzArcLengthOn 1 model univ := by
    rw [isDualLorentzArcLengthOn_iff_components]
    refine ⟨⟨Or.inl rfl, fun s _ ↦ ⟨hα_cd.contDiffAt.of_le le_top, ?_⟩⟩,
      fun s _ ↦ ⟨hβ_cd.contDiffAt.of_le le_top, ?_⟩⟩
    · rw [hα'_eq s, lorentzInner_cosh_sinh_self]
    · rw [hα'_eq s, hβ'_eq s, lorentzInner_smul_right, lorentzInner_cosh_sinh_ortho, mul_zero]
  have hang : ∀ s : ℝ, deriv (deriv (dualVecReal ∘ model)) s ≠ 0 ∧
      lorentzPrincipalCurv (dualVecReal ∘ model) s = r ∧
      lorentzPrincipalNormal (dualVecReal ∘ model) s = ![Real.sinh (r * s), Real.cosh (r * s)] := by
    intro s
    have h := spacelike_hyperbolic_angle_derivs isOpen_univ (θ := fun t ↦ r * t)
      (fun _ _ ↦ hlin.contDiffAt.of_le le_top) (fun t _ ↦ hα'_eq t) (mem_univ s)
    rw [deriv_mul_const_left] at h
    exact ⟨(h.2.2.1 hr.ne').1, by rw [h.2.1, abs_of_pos hr], h.2.2.2 hr⟩
  obtain ⟨-, -, -, -, hκ_eq⟩ := dual_beta_normal_coeff_of_arcLength isOpen_univ harc
    (fun s _ ↦ hcd.contDiffAt.of_le le_top) (fun s _ ↦ (hang s).1)
  have hf_eq : (fun s : ℝ ↦ -(1 : ℝ) * lorentzInner (deriv (dualVecDual ∘ model) s)
      (lorentzPrincipalNormal (dualVecReal ∘ model) s)) = fun s : ℝ ↦ m * s + n := funext fun s ↦ by
    rw [hβ'_eq s, (hang s).2.2, lorentzInner_smul_left, lorentzInner_sinh_cosh_self]; ring
  refine ⟨hcd, harc, fun s ↦ ?_⟩
  have h1 := hκ_eq s (mem_univ s)
  rw [(hang s).2.1, hf_eq, deriv_affine_real] at h1
  exact h1

private lemma timelikeConstModel_arcLength_and_curv {r : ℝ} (hr : 0 < r) (m n : ℝ)
    (β₀ : Fin 2 → ℝ) :
    let model : ℝ → Fin 2 → DualNumber ℝ := fun s ↦
      dualVecMk (timelikeConstModelAlpha r s) (timelikeConstModelBeta r m n β₀ s)
    ContDiff ℝ ⊤ model ∧
      IsDualLorentzArcLengthOn (-1) model univ ∧
      ∀ s : ℝ, dualLorentzCurvature (-1) model s = (r, m) := by
  intro model
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ r * t) := contDiff_const.mul contDiff_id
  have hα_cd : ContDiff ℝ ⊤ (timelikeConstModelAlpha r) := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_const.mul (Real.contDiff_cosh.comp hlin)
    · exact contDiff_const.mul (Real.contDiff_sinh.comp hlin)
  have hβ_cd : ContDiff ℝ ⊤ (timelikeConstModelBeta r m n β₀) := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiff_beta_cs r m n (β₀ 0)
    · exact contDiff_beta_sc r m n (β₀ 1)
  have hcd : ContDiff ℝ ⊤ model := contDiff_iff_contDiffAt.mpr fun s ↦
    contDiffAt_dualVec_iff.mpr ⟨hα_cd.contDiffAt, hβ_cd.contDiffAt⟩
  have hα'_eq : ∀ s : ℝ, deriv (dualVecReal ∘ model) s = ![Real.sinh (r * s), Real.cosh (r * s)] :=
    fun s ↦ (hasDerivAt_timelikeConstModelAlpha hr.ne' s).deriv
  have hβ'_eq : ∀ s : ℝ, deriv (dualVecDual ∘ model) s =
      (m * s + n) • ![Real.cosh (r * s), Real.sinh (r * s)] :=
    fun s ↦ (hasDerivAt_timelikeConstModelBeta hr.ne' m n β₀ s).deriv
  have harc : IsDualLorentzArcLengthOn (-1) model univ := by
    rw [isDualLorentzArcLengthOn_iff_components]
    refine ⟨⟨Or.inr rfl, fun s _ ↦ ⟨hα_cd.contDiffAt.of_le le_top, ?_⟩⟩,
      fun s _ ↦ ⟨hβ_cd.contDiffAt.of_le le_top, ?_⟩⟩
    · rw [hα'_eq s, lorentzInner_sinh_cosh_self]
    · rw [hα'_eq s, hβ'_eq s, lorentzInner_smul_right, lorentzInner_comm,
        lorentzInner_cosh_sinh_ortho, mul_zero]
  have hang : ∀ s : ℝ, deriv (deriv (dualVecReal ∘ model)) s ≠ 0 ∧
      lorentzPrincipalCurv (dualVecReal ∘ model) s = r ∧
      lorentzPrincipalNormal (dualVecReal ∘ model) s = ![Real.cosh (r * s), Real.sinh (r * s)] := by
    intro s
    have h := timelike_hyperbolic_angle_derivs isOpen_univ (θ := fun t ↦ r * t)
      (fun _ _ ↦ hlin.contDiffAt.of_le le_top) (fun t _ ↦ hα'_eq t) (mem_univ s)
    rw [deriv_mul_const_left] at h
    exact ⟨(h.2.2.1 hr.ne').1, by rw [h.2.1, abs_of_pos hr], h.2.2.2 hr⟩
  obtain ⟨-, -, -, -, hκ_eq⟩ := dual_beta_normal_coeff_of_arcLength isOpen_univ harc
    (fun s _ ↦ hcd.contDiffAt.of_le le_top) (fun s _ ↦ (hang s).1)
  have hf_eq : (fun s : ℝ ↦ -(-1 : ℝ) * lorentzInner (deriv (dualVecDual ∘ model) s)
      (lorentzPrincipalNormal (dualVecReal ∘ model) s)) = fun s : ℝ ↦ m * s + n := funext fun s ↦ by
    rw [hβ'_eq s, (hang s).2.2, lorentzInner_smul_left, lorentzInner_cosh_sinh_self]; ring
  refine ⟨hcd, harc, fun s ↦ ?_⟩
  have h1 := hκ_eq s (mem_univ s)
  rw [(hang s).2.1, hf_eq, deriv_affine_real] at h1
  exact h1

private lemma arcLength_and_curv_of_eq_model_on_open {δ : ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    {γ model : ℝ → Fin 2 → DualNumber ℝ} (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s)
    (L : LorentzIso) (heq : ∀ s ∈ I, dualLorentzIso L (γ s) = model s)
    (hmodel_arc : IsDualLorentzArcLengthOn δ model univ) {r_α m : ℝ}
    (hmodel_curv : ∀ s : ℝ, dualLorentzCurvature δ model s = (r_α, m)) :
    IsDualLorentzArcLengthOn δ γ I ∧ ∀ s ∈ I, dualLorentzCurvature δ γ s = (r_α, m) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  let γ' := dualLorentzIso L ∘ γ
  have hγ'arc : IsDualLorentzArcLengthOn δ γ' I := by
    rw [isDualLorentzArcLengthOn_iff]
    have hm := (isDualLorentzArcLengthOn_iff δ model univ).mp hmodel_arc
    refine ⟨hm.1, fun s hs ↦ ⟨(dualLorentzIso_contDiffAt_comp L (hγ3 s hs)).of_le h1le3, ?_⟩⟩
    have hd := (deriv_deriv_congr_on_open hI_open (f := γ') heq hs).1
    rw [hd]
    exact (hm.2 s (mem_univ s)).2
  refine ⟨(isDualLorentzArcLengthOn_comp_dualLorentzIso_iff L).mp hγ'arc, fun s hs ↦ ?_⟩
  have hdd := (deriv_deriv_congr_on_open hI_open (f := γ') heq hs).2
  have h1 : dualLorentzCurvature δ γ s = dualLorentzCurvature δ γ' s :=
    (dualLorentzCurvature_comp_dualLorentzIso L δ ((hγ3 s hs).of_le h2le3)).symm
  have h2 : dualLorentzCurvature δ γ' s = dualLorentzCurvature δ model s := by
    rw [dualLorentzCurvature_def, dualLorentzCurvature_def, hdd]
  exact (h1.trans h2).trans (hmodel_curv s)

/-- **Repaired Theorem `\label{lclass}` (`dualcurves.tex`, lines 527--557)**:
A `C^3` curve `γ` on a nonempty open convex `I` is a spacelike arc-length curve with constant dual
curvature `(r_α, m)` (`0 < r_α`) if and only if, up to a Lorentzian isometry `L`,
`γ(s) = spacelikeConstModelAlpha r_α s + ε spacelikeConstModelBeta r_α m n β₀ s`. -/
theorem thm_lclass_repaired {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) {r_α : ℝ} (hr : 0 < r_α) (m : ℝ) :
    (IsDualLorentzArcLengthOn 1 γ I ∧ ∀ s ∈ I, dualLorentzCurvature 1 γ s = (r_α, m)) ↔
      ∃ (L : LorentzIso) (n : ℝ) (β₀ : Fin 2 → ℝ),
        ∀ s ∈ I, dualLorentzIso L (γ s) =
          dualVecMk (spacelikeConstModelAlpha r_α s) (spacelikeConstModelBeta r_α m n β₀ s) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · rintro ⟨harc, hκ⟩
    have hcomp := (isDualLorentzArcLengthOn_iff_components 1 γ I).mp harc
    have hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s :=
      fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ3 s hs).of_le h2le3)).1
    have hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0 := fun s hs ↦
      deriv_deriv_real_ne_zero_of_dualLorentzCurvature_fst_ne_zero ((hγ3 s hs).of_le h2le3)
        (by rw [hκ s hs]; exact hr.ne')
    have hκα : ∀ s ∈ I, lorentzPrincipalCurv (dualVecReal ∘ γ) s = r_α := fun s hs ↦ by
      have hk := (prop_ltnk hI_open harc hs ((hγ3 s hs).of_le h2le3) (hα'' s hs)).2.2
      exact congrArg TrivSqZeroExt.fst (hk.symm.trans (hκ s hs))
    obtain ⟨L, hLα⟩ :=
      spacelike_const_curvature_model hI_ne hI_open hI_conv hcomp.1 hα2 hα'' hr hκα
    obtain ⟨n, hn⟩ := dual_beta_deriv_affine_of_const_snd hI_ne hI_open hI_conv harc hγ3 hα''
      (m := m) (fun s hs ↦ by rw [hκ s hs]; rfl) L
    let γ' := dualLorentzIso L ∘ γ
    have hLα' : ∀ s ∈ I, (dualVecReal ∘ γ') s = spacelikeConstModelAlpha r_α s := fun s hs ↦ by
      change dualVecReal (dualLorentzIso L (γ s)) = _
      rw [dualVecReal_dualLorentzIso]; exact hLα s hs
    have hα'_eq : ∀ s ∈ I, deriv (dualVecReal ∘ γ') s =
        ![Real.cosh (r_α * s), Real.sinh (r_α * s)] := fun s hs ↦
      (deriv_deriv_congr_on_open hI_open hLα' hs).1.trans
        (hasDerivAt_spacelikeConstModelAlpha hr.ne' s).deriv
    have hN_eq : ∀ s ∈ I, lorentzPrincipalNormal (dualVecReal ∘ γ') s =
        ![Real.sinh (r_α * s), Real.cosh (r_α * s)] := fun s hs ↦ by
      have h := spacelike_hyperbolic_angle_derivs hI_open (θ := fun t ↦ r_α * t)
        (fun _ _ ↦ contDiffAt_const.mul contDiffAt_id) hα'_eq hs
      rw [deriv_mul_const_left] at h
      exact h.2.2.2 hr
    obtain ⟨β₀, hβ_eq⟩ := dual_beta_eq_of_hasDerivAt_model hI_ne hI_open hI_conv
      (β := dualVecDual ∘ γ') (model0 := spacelikeConstModelBeta r_α m n 0)
      (fun t ht ↦ ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L
        (hγ3 t ht)).of_le h1le3)).2).differentiableAt one_ne_zero)
      (fun t ht ↦ by
        rw [hn t ht, hN_eq t ht]; exact hasDerivAt_spacelikeConstModelBeta hr.ne' m n 0 t)
    refine ⟨L, n, β₀, fun s hs ↦ ?_⟩
    rw [← dualVecMk_real_dual (dualLorentzIso L (γ s))]
    refine congrArg₂ dualVecMk (hLα' s hs) ?_
    exact (hβ_eq s hs).trans
      (by rw [spacelikeConstModelBeta_def, spacelikeConstModelBeta_def, add_zero])
  · rintro ⟨L, n, β₀, heq⟩
    have hmod := spacelikeConstModel_arcLength_and_curv hr m n β₀
    exact arcLength_and_curv_of_eq_model_on_open hI_open hγ3 L heq hmod.2.1 hmod.2.2

/-- **Repaired Timelike Remark (`dualcurves.tex`, lines 559--570)**:
A `C^3` curve `γ` on a nonempty open convex `I` is a timelike arc-length curve with constant dual
curvature `(r_α, m)` (`0 < r_α`) if and only if, up to a Lorentzian isometry `L`,
`γ(s) = timelikeConstModelAlpha r_α s + ε timelikeConstModelBeta r_α m n β₀ s`. -/
theorem remark_lclass_timelike_repaired {I : Set ℝ} (hI_ne : I.Nonempty) (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {γ : ℝ → Fin 2 → DualNumber ℝ}
    (hγ3 : ∀ s ∈ I, ContDiffAt ℝ 3 γ s) {r_α : ℝ} (hr : 0 < r_α) (m : ℝ) :
    (IsDualLorentzArcLengthOn (-1) γ I ∧ ∀ s ∈ I, dualLorentzCurvature (-1) γ s = (r_α, m)) ↔
      ∃ (L : LorentzIso) (n : ℝ) (β₀ : Fin 2 → ℝ),
        ∀ s ∈ I, dualLorentzIso L (γ s) =
          dualVecMk (timelikeConstModelAlpha r_α s) (timelikeConstModelBeta r_α m n β₀ s) := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h1le3 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  constructor
  · rintro ⟨harc, hκ⟩
    have hcomp := (isDualLorentzArcLengthOn_iff_components (-1) γ I).mp harc
    have hα2 : ∀ s ∈ I, ContDiffAt ℝ 2 (dualVecReal ∘ γ) s :=
      fun s hs ↦ (contDiffAt_dualVec_iff.mp ((hγ3 s hs).of_le h2le3)).1
    have hα'' : ∀ s ∈ I, deriv (deriv (dualVecReal ∘ γ)) s ≠ 0 := fun s hs ↦
      deriv_deriv_real_ne_zero_of_dualLorentzCurvature_fst_ne_zero ((hγ3 s hs).of_le h2le3)
        (by rw [hκ s hs]; exact hr.ne')
    have hκα : ∀ s ∈ I, lorentzPrincipalCurv (dualVecReal ∘ γ) s = r_α := fun s hs ↦ by
      have hk := (prop_ltnk hI_open harc hs ((hγ3 s hs).of_le h2le3) (hα'' s hs)).2.2
      exact congrArg TrivSqZeroExt.fst (hk.symm.trans (hκ s hs))
    obtain ⟨L, hLα⟩ :=
      timelike_const_curvature_model hI_ne hI_open hI_conv hcomp.1 hα2 hα'' hr hκα
    obtain ⟨n, hn⟩ := dual_beta_deriv_affine_of_const_snd hI_ne hI_open hI_conv harc hγ3 hα''
      (m := m) (fun s hs ↦ by rw [hκ s hs]; rfl) L
    let γ' := dualLorentzIso L ∘ γ
    have hLα' : ∀ s ∈ I, (dualVecReal ∘ γ') s = timelikeConstModelAlpha r_α s := fun s hs ↦ by
      change dualVecReal (dualLorentzIso L (γ s)) = _
      rw [dualVecReal_dualLorentzIso]; exact hLα s hs
    have hα'_eq : ∀ s ∈ I, deriv (dualVecReal ∘ γ') s =
        ![Real.sinh (r_α * s), Real.cosh (r_α * s)] := fun s hs ↦
      (deriv_deriv_congr_on_open hI_open hLα' hs).1.trans
        (hasDerivAt_timelikeConstModelAlpha hr.ne' s).deriv
    have hN_eq : ∀ s ∈ I, lorentzPrincipalNormal (dualVecReal ∘ γ') s =
        ![Real.cosh (r_α * s), Real.sinh (r_α * s)] := fun s hs ↦ by
      have h := timelike_hyperbolic_angle_derivs hI_open (θ := fun t ↦ r_α * t)
        (fun _ _ ↦ contDiffAt_const.mul contDiffAt_id) hα'_eq hs
      rw [deriv_mul_const_left] at h
      exact h.2.2.2 hr
    obtain ⟨β₀, hβ_eq⟩ := dual_beta_eq_of_hasDerivAt_model hI_ne hI_open hI_conv
      (β := dualVecDual ∘ γ') (model0 := timelikeConstModelBeta r_α m n 0)
      (fun t ht ↦ ((contDiffAt_dualVec_iff.mp ((dualLorentzIso_contDiffAt_comp L
        (hγ3 t ht)).of_le h1le3)).2).differentiableAt one_ne_zero)
      (fun t ht ↦ by
        rw [hn t ht, hN_eq t ht]; exact hasDerivAt_timelikeConstModelBeta hr.ne' m n 0 t)
    refine ⟨L, n, β₀, fun s hs ↦ ?_⟩
    rw [← dualVecMk_real_dual (dualLorentzIso L (γ s))]
    refine congrArg₂ dualVecMk (hLα' s hs) ?_
    exact (hβ_eq s hs).trans
      (by rw [timelikeConstModelBeta_def, timelikeConstModelBeta_def, add_zero])
  · rintro ⟨L, n, β₀, heq⟩
    have hmod := timelikeConstModel_arcLength_and_curv hr m n β₀
    exact arcLength_and_curv_of_eq_model_on_open hI_open hγ3 L heq hmod.2.1 hmod.2.2

/-! ### 5. Constant-Curvature Source Discrepancy Counterexamples -/

/-- **Erratum for Theorem `\label{lclass}` and Timelike Remark (`dualcurves.tex`, line 528)**:
The real part of `dualLorentzCurvature` is always nonnegative (`Real.sqrt_nonneg`), so no curve
can have constant dual curvature `(r_α, m)` with `r_α < 0`. -/
theorem erratum_lclass_nonneg_real_curvature (δ : ℝ) (γ : ℝ → Fin 2 → DualNumber ℝ) (s : ℝ) :
    0 ≤ (dualLorentzCurvature δ γ s).fst ∧
      ∀ r_α m : ℝ, r_α < 0 → dualLorentzCurvature δ γ s ≠ (r_α, m) := by
  have hnn : 0 ≤ (dualLorentzCurvature δ γ s).fst := by
    rw [dualLorentzCurvature_def, fst_dualSqrt]
    exact Real.sqrt_nonneg _
  refine ⟨hnn, fun r_α m hr h0 ↦ ?_⟩
  have hfst := congrArg TrivSqZeroExt.fst h0
  change (dualLorentzCurvature δ γ s).fst = r_α at hfst
  linarith

/-- **Erratum counterexample for Theorem `\label{lclass}` (`dualcurves.tex`, lines 530--537)**:
Evaluating the printed spacelike formula at `r_α = 2, m = 1, n = 0, β₀ = 0` yields a smooth
spacelike arc-length curve on `ℝ` with constant dual curvature `(1 / 2, 1) ≠ (2, 1)`. -/
theorem erratum_lclass_spacelike_reciprocal_curvature :
    let γ : ℝ → Fin 2 → DualNumber ℝ := fun s ↦
      dualVecMk (2 • ![Real.sinh (s / 2), Real.cosh (s / 2)])
        ![-4 * Real.sinh (s / 2) + 2 * s * Real.cosh (s / 2),
          -4 * Real.cosh (s / 2) + 2 * s * Real.sinh (s / 2)]
    ContDiff ℝ ⊤ γ ∧
      IsDualLorentzArcLengthOn 1 γ univ ∧
      ∀ s : ℝ, dualLorentzCurvature 1 γ s = (1 / 2, 1) ∧
        dualLorentzCurvature 1 γ s ≠ (2, 1) := by
  intro γ
  have hγ_eq : γ = fun s ↦
      dualVecMk (spacelikeConstModelAlpha (1 / 2) s) (spacelikeConstModelBeta (1 / 2) 1 0 0 s) := by
    funext s
    refine congrArg₂ dualVecMk ?_ ?_
    · ext i; fin_cases i <;> simp [spacelikeConstModelAlpha, div_eq_mul_inv, mul_comm]
    · ext i; fin_cases i <;>
        (dsimp [spacelikeConstModelBeta]; rw [show (1 / 2 : ℝ) * s = s / 2 by ring]; ring)
  rw [hγ_eq]
  have hmod := spacelikeConstModel_arcLength_and_curv (r := 1 / 2) (by norm_num) 1 0 0
  refine ⟨hmod.1, hmod.2.1, fun s ↦ ⟨hmod.2.2 s, fun h0 ↦ ?_⟩⟩
  have hfst := congrArg TrivSqZeroExt.fst ((hmod.2.2 s).symm.trans h0)
  change (1 / 2 : ℝ) = 2 at hfst
  norm_num at hfst

/-- **Erratum counterexample for the Timelike Remark (`dualcurves.tex`, lines 562--568)**:
Evaluating the printed timelike formula at `r_α = 2, m = 1, n = 0, β₀ = 0` yields a smooth
timelike arc-length curve on `ℝ` with constant dual curvature `(1 / 2, 1) ≠ (2, 1)`. -/
theorem erratum_lclass_timelike_reciprocal_curvature :
    let γ : ℝ → Fin 2 → DualNumber ℝ := fun s ↦
      dualVecMk (2 • ![Real.cosh (s / 2), Real.sinh (s / 2)])
        ![-4 * Real.cosh (s / 2) + 2 * s * Real.sinh (s / 2),
          -4 * Real.sinh (s / 2) + 2 * s * Real.cosh (s / 2)]
    ContDiff ℝ ⊤ γ ∧
      IsDualLorentzArcLengthOn (-1) γ univ ∧
      ∀ s : ℝ, dualLorentzCurvature (-1) γ s = (1 / 2, 1) ∧
        dualLorentzCurvature (-1) γ s ≠ (2, 1) := by
  intro γ
  have hγ_eq : γ = fun s ↦
      dualVecMk (timelikeConstModelAlpha (1 / 2) s) (timelikeConstModelBeta (1 / 2) 1 0 0 s) := by
    funext s
    refine congrArg₂ dualVecMk ?_ ?_
    · ext i; fin_cases i <;> simp [timelikeConstModelAlpha, div_eq_mul_inv, mul_comm]
    · ext i; fin_cases i <;>
        (dsimp [timelikeConstModelBeta]; rw [show (1 / 2 : ℝ) * s = s / 2 by ring]; ring)
  rw [hγ_eq]
  have hmod := timelikeConstModel_arcLength_and_curv (r := 1 / 2) (by norm_num) 1 0 0
  refine ⟨hmod.1, hmod.2.1, fun s ↦ ⟨hmod.2.2 s, fun h0 ↦ ?_⟩⟩
  have hfst := congrArg TrivSqZeroExt.fst ((hmod.2.2 s).symm.trans h0)
  change (1 / 2 : ℝ) = 2 at hfst
  norm_num at hfst

end Papers.arxiv_2512_01593
