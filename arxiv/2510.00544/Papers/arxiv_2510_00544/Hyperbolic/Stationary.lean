module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Antonio Bueno, Rafael
   López, "Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$",
   arXiv:2510.00544, https://arxiv.org/abs/2510.00544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00544.Hyperbolic.Geometry
public import Papers.arxiv_2510_00544.Variational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Hyperbolic Stationary Curves and Symmetries

Formalizes Section 2.1 of `arXiv:2510.00544v1`: variational `α`-stationarity for `hypEnergy`
under intrinsic fixed-endpoint `C^2` variations in `HypPlane`, smooth polar lifting away from
`hypNorthPole`, coordinate and geometric curvature characterizations of stationarity,
Lorentz-linear extension of hyperbolic isometries, classification of isometries fixing
`hypNorthPole` into rotations and reflections, and invariance of hyperbolic energy and stationarity
under these symmetries.

## Main declarations

- `IsHyperbolicStationaryOn`, `isHyperbolicStationaryOn_def`, `IsHyperbolicStationary`,
  `isHyperbolicStationary_def`, `isHyperbolicStationaryOn_imp_polar`, `exists_hypPsi_lift`
- `isHyperbolicStationaryOn_hypPsi_iff_coord`, `isHyperbolicStationaryOn_iff_curvature`,
  `isHyperbolicStationary_iff_curvature`
- `hypRotate`, `hypRotate_def`, `val_hypRotate`, `hypRotate_hypPsi`, `hypRotate_northPole`,
  `hypReflect`, `hypReflect_def`, `val_hypReflect`, `hypReflect_hypPsi`, `hypReflect_northPole`
- `isometry_eq_lorentzLinear`, `isometry_fixing_northPole_eq_rotate_or_reflect`,
  `isometry_fixing_northPole_preserves_energy`,
  `isometry_fixing_northPole_preserves_stationaryOn`,
  `isometry_fixing_northPole_preserves_stationary`, `hypRotate_preserves_energy`,
  `hypRotate_preserves_stationaryOn`, `hypRotate_preserves_stationary`,
  `hypReflect_preserves_energy`, `hypReflect_preserves_stationaryOn`,
  `hypReflect_preserves_stationary`

## Source correspondence

Read against `stationary-curves-s2h2-submission.tex`
(`arXiv:2510.00544v1`):
- Section 2.1, Proposition `h-p` (`\eqref{el-h22}`):
  `isHyperbolicStationaryOn_hypPsi_iff_coord`.
- Section 2.1, Proposition `h-p1` (`\eqref{el-h2}`):
  `isHyperbolicStationaryOn_iff_curvature`, `isHyperbolicStationary_iff_curvature`.
- Section 2.1, Remark `h-rem` (isometries fixing the north pole): `hypRotate`, `hypReflect`,
  `isometry_fixing_northPole_eq_rotate_or_reflect`,
  `isometry_fixing_northPole_preserves_energy`,
  `isometry_fixing_northPole_preserves_stationaryOn`,
  `isometry_fixing_northPole_preserves_stationary`, `hypRotate_preserves_*`,
  `hypReflect_preserves_*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00544

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Interval

/-! ### Ambient Lorentz helpers and interval continuity lemmas -/

private lemma lorentzSpace_ext {p q : LorentzSpace}
    (h1 : p.1 = q.1) (h20 : p.2 0 = q.2 0) (h21 : p.2 1 = q.2 1) : p = q :=
  Prod.ext h1 (by ext i; fin_cases i <;> assumption)

private lemma lorentzForm_plane (p q : LorentzSpace) :
    TauCeti.lorentzForm p q = p.2 0 * q.2 0 + p.2 1 * q.2 1 - p.1 * q.1 := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma continuousAt_coord {X : Type*} [TopologicalSpace X] {f : X → LorentzSpace} {t : X}
    (hf : ContinuousAt f t) (i : Fin 2) : ContinuousAt (fun s ↦ (f s).2 i) t :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp continuous_snd).continuousAt.comp hf

private lemma continuousAt_lorentzForm {X : Type*} [TopologicalSpace X] {f g : X → LorentzSpace}
    {t : X} (hf : ContinuousAt f t) (hg : ContinuousAt g t) :
    ContinuousAt (fun s ↦ TauCeti.lorentzForm (f s) (g s)) t := by
  simp_rw [lorentzForm_plane]
  exact (((continuousAt_coord hf 0).mul (continuousAt_coord hg 0)).add
    ((continuousAt_coord hf 1).mul (continuousAt_coord hg 1))).sub (hf.fst.mul hg.fst)

private lemma continuousAt_lorentzCross {f g : ℝ → LorentzSpace} {t : ℝ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) :
    ContinuousAt (fun s ↦ TauCeti.Hyperboloid.lorentzCross (f s) (g s)) t := by
  simp_rw [TauCeti.Hyperboloid.lorentzCross_def]
  refine (((continuousAt_coord hf 0).mul (continuousAt_coord hg 1)).sub
    ((continuousAt_coord hf 1).mul (continuousAt_coord hg 0))).neg.prodMk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousAt.comp <| continuousAt_pi.mpr fun i ↦
      ?_)
  fin_cases i
  · exact ((continuousAt_coord hf 1).mul hg.fst).sub (hf.fst.mul (continuousAt_coord hg 1))
  · exact (hf.fst.mul (continuousAt_coord hg 0)).sub ((continuousAt_coord hf 0).mul hg.fst)

private lemma deriv_data_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t := by
  obtain ⟨f', ⟨s, hs, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  exact ⟨Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).differentiableAt,
    ((hf'.differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hs fun y hy ↦ (hff' y hy).hasDerivAt.deriv)⟩

private lemma deriv_eq_of_eq_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : ℝ → E} {a b : ℝ} (hab : a < b) (heq : ∀ s ∈ Set.Icc a b, f₁ s = f₂ s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (h1 : DifferentiableAt ℝ f₁ t)
    (h2 : DifferentiableAt ℝ f₂ t) : deriv f₁ t = deriv f₂ t := by
  have hud := uniqueDiffOn_Icc hab t ht
  exact (h1.hasDerivAt.hasDerivWithinAt.derivWithin hud).symm.trans
    ((h2.hasDerivAt.hasDerivWithinAt.congr heq (heq t ht)).derivWithin hud)

private lemma hasDerivAt_fst_of_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {ε t : ℝ} (hf : DifferentiableAt ℝ f (ε, t)) :
    HasDerivAt (fun s ↦ f (s, t)) (fderiv ℝ f (ε, t) (1, 0)) ε :=
  hf.hasFDerivAt.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε t))

private lemma hasDerivAt_snd_of_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {ε t : ℝ} (hf : DifferentiableAt ℝ f (ε, t)) :
    HasDerivAt (fun s ↦ f (ε, s)) (fderiv ℝ f (ε, t) (0, 1)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t ε).prodMk (hasDerivAt_id t))

private lemma contDiffAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} {m n : ℕ∞ω} (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n)
    (v : ℝ × ℝ) : ContDiffAt ℝ m (fun q ↦ fderiv ℝ f q v) p :=
  (ContinuousLinearMap.apply ℝ E v).contDiff.contDiffAt.comp p (hf.fderiv_right hmn)

private lemma hasDerivAt_fderiv_fst {f : ℝ × ℝ → ℝ} {ε t : ℝ} (hf : ContDiffAt ℝ 2 f (ε, t))
    (v : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ f (s, t) v) (fderiv ℝ (fderiv ℝ f) (ε, t) (1, 0) v) ε := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (ε, t) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  simpa using (hasDerivAt_fst_of_diff hd).clm_apply (hasDerivAt_const ε v)

private lemma hasDerivAt_fderiv_snd {f : ℝ × ℝ → ℝ} {ε t : ℝ} (hf : ContDiffAt ℝ 2 f (ε, t))
    (v : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ f (ε, s) v) (fderiv ℝ (fderiv ℝ f) (ε, t) (0, 1) v) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (ε, t) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  simpa using (hasDerivAt_snd_of_diff hd).clm_apply (hasDerivAt_const t v)

private lemma hasDerivAt_mixed_symm {f : ℝ × ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f (0, t)) :
    HasDerivAt (fun s ↦ fderiv ℝ f (0, s) (1, 0))
      (fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1)) t := by
  have hsymm : fderiv ℝ (fderiv ℝ f) (0, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [← hsymm]
  exact hasDerivAt_fderiv_snd hf (1, 0)

private lemma continuousOn_Icc_eq_of_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hfg : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∀ t ∈ Set.Icc a b, f t = g t := fun t ht ↦
  have : (𝓝[Set.Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ht)
  tendsto_nhds_unique ((hf t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (((hg t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hfg s hs).symm))

private lemma const_on_Icc_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ Set.Ioo a b, deriv f x = 0) : ∀ x ∈ Set.Icc a b, f x = f ((a + b) / 2) := by
  refine continuousOn_Icc_eq_of_Ioo hab hf continuousOn_const fun x hx ↦ ?_
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hle := Convex.norm_image_sub_le_of_norm_deriv_le (C := 0) hd
    (fun y hy ↦ by simp [hz y hy]) (convex_Ioo a b) hmid hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle

/-! ### Section 1: Variational stationarity, polar lifting, and curvature characterizations -/

/-- Variational `α`-stationarity of a regular `C^2` curve `γ : ℝ → HypPlane` avoiding
`hypNorthPole` on `[a, b]` with respect to fixed-endpoint `C^2` variations in `HypPlane`. -/
def IsHyperbolicStationaryOn (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) : Prop :=
  a < b ∧ (∀ t ∈ Set.Icc a b, γ t ≠ hypNorthPole) ∧
    (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
    (∀ t ∈ Set.Icc a b, 0 < hypSpeed γ t) ∧
    (∀ Γ : ℝ → ℝ → HypPlane,
      (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) (0, t)) →
      (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) →
      (∀ ε, Γ ε a = γ a) →
      (∀ ε, Γ ε b = γ b) →
      HasDerivAt (fun ε ↦ hypEnergy α (Γ ε) a b) 0 0)

/-- Definitional unfolding of `IsHyperbolicStationaryOn`. -/
theorem isHyperbolicStationaryOn_def (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    IsHyperbolicStationaryOn α γ a b ↔
      a < b ∧ (∀ t ∈ Set.Icc a b, γ t ≠ hypNorthPole) ∧
        (∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
        (∀ t ∈ Set.Icc a b, 0 < hypSpeed γ t) ∧
        (∀ Γ : ℝ → ℝ → HypPlane,
          (∀ t ∈ Set.Icc a b,
            ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) (0, t)) →
          (∀ t ∈ Set.Icc a b, Γ 0 t = γ t) →
          (∀ ε, Γ ε a = γ a) →
          (∀ ε, Γ ε b = γ b) →
          HasDerivAt (fun ε ↦ hypEnergy α (Γ ε) a b) 0 0) := Iff.rfl

/-- Variational `α`-stationarity of a regular `C^2` curve `γ : ℝ → HypPlane` avoiding
`hypNorthPole` on an interval `I`. -/
def IsHyperbolicStationary (α : ℝ) (γ : ℝ → HypPlane) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, γ t ≠ hypNorthPole) ∧
    (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
    (∀ t ∈ I, 0 < hypSpeed γ t) ∧
    (∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → IsHyperbolicStationaryOn α γ a b)

/-- Definitional unfolding of `IsHyperbolicStationary`. -/
theorem isHyperbolicStationary_def (α : ℝ) (γ : ℝ → HypPlane) (I : Set ℝ) :
    IsHyperbolicStationary α γ I ↔ (∀ t ∈ I, γ t ≠ hypNorthPole) ∧
      (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) ∧
      (∀ t ∈ I, 0 < hypSpeed γ t) ∧
      (∀ a b : ℝ, a < b → Set.Icc a b ⊆ I → IsHyperbolicStationaryOn α γ a b) := Iff.rfl

private lemma continuousAt_hypSpeed_of_contDiffAt {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) : ContinuousAt (hypSpeed γ) t := by
  have hc := (hγ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).continuousAt
  rw [show hypSpeed γ = fun s ↦ Real.sqrt (TauCeti.lorentzForm
    (deriv (fun r ↦ (γ r).toHyperboloid.1) s) (deriv (fun r ↦ (γ r).toHyperboloid.1) s))
    from funext (hypSpeed_def γ)]
  exact (continuousAt_lorentzForm hc hc).sqrt

private lemma continuousAt_hypInwardNormal_and_hypCurvature {γ : ℝ → HypPlane} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) (hs : 0 < hypSpeed γ t) :
    ContinuousAt (hypInwardNormal γ) t ∧ ContinuousAt (hypCurvature γ) t := by
  have hp1 := hγ.derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hp2 := (hp1.derivWithin (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt
  have hsp := continuousAt_hypSpeed_of_contDiffAt hγ
  have hin : ContinuousAt (hypInwardNormal γ) t := by
    rw [show hypInwardNormal γ = fun s ↦ -((hypSpeed γ s)⁻¹ •
      TauCeti.Hyperboloid.lorentzCross (deriv (fun r ↦ (γ r).toHyperboloid.1) s)
        (γ s).toHyperboloid.1) from funext fun s ↦ (by rw [hypInwardNormal_def, hypNormal_def])]
    exact ((hsp.inv₀ hs.ne').smul (continuousAt_lorentzCross hp1.continuousAt hγ.continuousAt)).neg
  refine ⟨hin, ?_⟩
  rw [show hypCurvature γ = fun s ↦ TauCeti.lorentzForm
    (deriv (deriv (fun r ↦ (γ r).toHyperboloid.1)) s) (hypInwardNormal γ s) / hypSpeed γ s ^ 2
    from funext (hypCurvature_def γ)]
  exact (continuousAt_lorentzForm hp2 hin).div (hsp.pow 2) (pow_ne_zero 2 hs.ne')

private lemma hypCurve_congr_Icc {γ₁ γ₂ : ℝ → HypPlane} {a b : ℝ} (hab : a < b)
    (hγ : ∀ t ∈ Set.Icc a b, γ₁ t = γ₂ t)
    (h1 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ₁ s).toHyperboloid.1) t)
    (h2 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ₂ s).toHyperboloid.1) t)
    (hs1 : ∀ t ∈ Set.Icc a b, 0 < hypSpeed γ₁ t) :
    ∀ t ∈ Set.Icc a b, hypSpeed γ₁ t = hypSpeed γ₂ t ∧
      hypInwardNormal γ₁ t = hypInwardNormal γ₂ t ∧ hypCurvature γ₁ t = hypCurvature γ₂ t := by
  have hev : ∀ t ∈ Set.Ioo a b, (fun s ↦ (γ₁ s).toHyperboloid.1) =ᶠ[𝓝 t]
      (fun s ↦ (γ₂ s).toHyperboloid.1) := fun t ht ↦
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) (hγ s (Ioo_subset_Icc_self hs))
  have hsp_eq := continuousOn_Icc_eq_of_Ioo hab
    (fun t ht ↦ (continuousAt_hypSpeed_of_contDiffAt (h1 t ht)).continuousWithinAt)
    (fun t ht ↦ (continuousAt_hypSpeed_of_contDiffAt (h2 t ht)).continuousWithinAt)
    fun t ht ↦ by simp only [hypSpeed_def, (hev t ht).deriv_eq]
  have hs2 : ∀ t ∈ Set.Icc a b, 0 < hypSpeed γ₂ t := fun t ht ↦ hsp_eq t ht ▸ hs1 t ht
  have hin_eq := continuousOn_Icc_eq_of_Ioo hab
    (fun t ht ↦ (continuousAt_hypInwardNormal_and_hypCurvature (h1 t ht)
      (hs1 t ht)).1.continuousWithinAt)
    (fun t ht ↦ (continuousAt_hypInwardNormal_and_hypCurvature (h2 t ht)
      (hs2 t ht)).1.continuousWithinAt)
    fun t ht ↦ by simp only [hypInwardNormal_def, hypNormal_def, hypSpeed_def, (hev t ht).deriv_eq,
      hγ t (Ioo_subset_Icc_self ht)]
  have hcurv_eq := continuousOn_Icc_eq_of_Ioo hab
    (fun t ht ↦ (continuousAt_hypInwardNormal_and_hypCurvature (h1 t ht)
      (hs1 t ht)).2.continuousWithinAt)
    (fun t ht ↦ (continuousAt_hypInwardNormal_and_hypCurvature (h2 t ht)
      (hs2 t ht)).2.continuousWithinAt)
    fun t ht ↦ by
      have hd : deriv (fun s ↦ (γ₁ s).toHyperboloid.1) =ᶠ[𝓝 t]
          deriv (fun s ↦ (γ₂ s).toHyperboloid.1) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ (hev s hs).deriv_eq
      simp only [hypCurvature_def, hd.deriv_eq, hin_eq t (Ioo_subset_Icc_self ht),
        hsp_eq t (Ioo_subset_Icc_self ht)]
  exact fun t ht ↦ ⟨hsp_eq t ht, hin_eq t ht, hcurv_eq t ht⟩

private lemma ang_integral_lift {x y : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) {t₀ v₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hx : ∀ t ∈ I, ContDiffAt ℝ 2 x t) (hy : ∀ t ∈ I, ContDiffAt ℝ 2 y t)
    (hsq : ∀ t ∈ I, x t ^ 2 + y t ^ 2 = 1) (hv₀ : Real.cos v₀ = x t₀ ∧ Real.sin v₀ = y t₀) :
    let v : ℝ → ℝ := fun s ↦ v₀ + ∫ τ in t₀..s, (x τ * deriv y τ - y τ * deriv x τ)
    (∀ t ∈ I, ContDiffAt ℝ 2 v t) ∧ (∀ t ∈ I, Real.cos (v t) = x t ∧ Real.sin (v t) = y t) := by
  intro v
  let f : ℝ → ℝ := fun s ↦ x s * deriv y s - y s * deriv x s
  have hf_c1 : ∀ t ∈ I, ContDiffAt ℝ 1 f t := fun t ht ↦
    (((hx t ht).of_le (by decide)).mul
      ((hy t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).sub
      (((hy t ht).of_le (by decide)).mul
        ((hx t ht).derivWithin (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)))
  have hv_deriv_at : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, HasDerivAt v (f s) s := fun t ht ↦ by
    obtain ⟨f', ⟨U, hU, hUf⟩, -⟩ := contDiffAt_succ_iff_hasFDerivAt.mp (hf_c1 t ht)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs ↦ ?_
    have hf_cont : ContinuousOn f I := fun r hr ↦ (hf_c1 r hr).continuousAt.continuousWithinAt
    have hint0 : IntervalIntegrable f volume t₀ t :=
      (hf_cont.mono (hI.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
    have hf_ball : ContinuousOn f (Metric.ball t δ) :=
      fun r hr ↦ (hUf r (hball hr)).differentiableAt.continuousAt.continuousWithinAt
    have hint1 : IntervalIntegrable f volume t s :=
      (hf_ball.mono ((convex_ball t δ).ordConnected.uIcc_subset
        (Metric.mem_ball_self hδ) hs)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right (hint0.trans hint1)
      (hf_ball.stronglyMeasurableAtFilter isOpen_ball s hs)
      (hUf s (hball hs)).differentiableAt.continuousAt).const_add v₀
  have hv_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 v t := fun t ht ↦
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun s ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (f s),
        Filter.eventually_iff_exists_mem.mp <| (hv_deriv_at t ht).mono fun s hs ↦ by
          convert hs.hasFDerivAt using 1; ext; simp,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt
          (n := 1).comp t (hf_c1 t ht)⟩
  refine ⟨hv_c2, ?_⟩
  let g : ℝ → ℝ := fun s ↦ x s * Real.cos (v s) + y s * Real.sin (v s)
  have hg0 : g t₀ = 1 := by
    dsimp only [g]; rw [show v t₀ = v₀ by simp [v], hv₀.1, hv₀.2]; linarith [hsq t₀ ht₀]
  have hg_eq : ∀ t ∈ I, g t = 1 := fun t ht ↦ by
    rcases eq_or_ne t t₀ with rfl | hne
    · exact hg0
    have hsub := hI.ordConnected.uIcc_subset ht₀ ht
    have hg_cont : ∀ a b, Set.Icc a b ⊆ I → ContinuousOn g (Set.Icc a b) := fun a b hab s hs ↦
      (((hx s (hab hs)).continuousAt.mul (Real.continuous_cos.continuousAt.comp
        (hv_c2 s (hab hs)).continuousAt)).add ((hy s (hab hs)).continuousAt.mul
        (Real.continuous_sin.continuousAt.comp
          (hv_c2 s (hab hs)).continuousAt))).continuousWithinAt
    have hg_deriv : ∀ a b, Set.Icc a b ⊆ I → ∀ s ∈ Set.Ioo a b, HasDerivAt g 0 s :=
      fun a b hab s hs ↦ by
        have hsI := hab (Ioo_subset_Icc_self hs)
        have hnhds := mem_of_superset (Ioo_mem_nhds hs.1 hs.2) (Ioo_subset_Icc_self.trans hab)
        have hx' := ((hx s hsI).differentiableAt (by decide)).hasDerivAt
        have hy' := ((hy s hsI).differentiableAt (by decide)).hasDerivAt
        have hxy_d : deriv x s * x s + deriv y s * y s = 0 := by
          have h1 := ((hx'.pow 2).add (hy'.pow 2)).deriv
          have hconst1 : (x ^ 2 + y ^ 2) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem hnhds fun r hr ↦ hsq r hr
          rw [hconst1.deriv_eq, deriv_const] at h1; norm_num at h1; linarith
        have hdg := (hx'.mul ((Real.hasDerivAt_cos (v s)).comp s
          (hv_deriv_at s hsI).self_of_nhds)).add
          (hy'.mul ((Real.hasDerivAt_sin (v s)).comp s (hv_deriv_at s hsI).self_of_nhds))
        refine hdg.congr_deriv ?_; dsimp only [f]
        calc deriv x s * Real.cos (v s) + x s * (-Real.sin (v s) *
                (x s * deriv y s - y s * deriv x s)) +
              (deriv y s * Real.sin (v s) + y s * (Real.cos (v s) *
                (x s * deriv y s - y s * deriv x s)))
            = Real.cos (v s) * deriv x s * (x s ^ 2 + y s ^ 2) +
              Real.sin (v s) * deriv y s * (x s ^ 2 + y s ^ 2) +
              (x s * (-Real.sin (v s) * (x s * deriv y s - y s * deriv x s)) +
                y s * (Real.cos (v s) * (x s * deriv y s - y s * deriv x s))) := by
                rw [hsq s hsI]; ring
          _ = (Real.cos (v s) * x s + Real.sin (v s) * y s) *
              (deriv x s * x s + deriv y s * y s) := by ring
          _ = 0 := by rw [hxy_d, mul_zero]
    rw [← hg0]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs' : Set.Icc t t₀ ⊆ I := uIcc_of_ge hlt.le ▸ hsub
      have hc := const_on_Icc_of_deriv_eq_zero hlt (hg_cont t t₀ hs')
        (fun s hs ↦ (hg_deriv t t₀ hs' s hs).differentiableAt)
        (fun s hs ↦ (hg_deriv t t₀ hs' s hs).deriv)
      exact (hc t (left_mem_Icc.mpr hlt.le)).trans (hc t₀ (right_mem_Icc.mpr hlt.le)).symm
    · have hs' : Set.Icc t₀ t ⊆ I := uIcc_of_le hgt.le ▸ hsub
      have hc := const_on_Icc_of_deriv_eq_zero hgt (hg_cont t₀ t hs')
        (fun s hs ↦ (hg_deriv t₀ t hs' s hs).differentiableAt)
        (fun s hs ↦ (hg_deriv t₀ t hs' s hs).deriv)
      exact (hc t (right_mem_Icc.mpr hgt.le)).trans (hc t₀ (left_mem_Icc.mpr hgt.le)).symm
  intro t ht
  have hsq' : (x t - Real.cos (v t)) ^ 2 + (y t - Real.sin (v t)) ^ 2 = 0 := by
    calc _ = (x t ^ 2 + y t ^ 2) + (Real.cos (v t) ^ 2 + Real.sin (v t) ^ 2) - 2 * g t := by
          dsimp only [g]; ring
      _ = 0 := by rw [hsq t ht, Real.cos_sq_add_sin_sq, hg_eq t ht]; ring
  exact ⟨by nlinarith [sq_nonneg (y t - Real.sin (v t))],
    by nlinarith [sq_nonneg (x t - Real.cos (v t))]⟩

/-- Smooth `C^2` polar lifting: any `C^2` curve `γ : ℝ → HypPlane` avoiding `hypNorthPole` on a
convex interval `I` (`t₀ ∈ I`) admits `C^2` functions `u v : ℝ → ℝ` on `I` with `0 < u t` and
`γ t = hypPsi (u t) (v t)`. -/
theorem exists_hypPsi_lift {γ : ℝ → HypPlane} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) (hN : ∀ t ∈ I, γ t ≠ hypNorthPole)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :
    ∃ u v : ℝ → ℝ, (∀ t ∈ I, ContDiffAt ℝ 2 u t) ∧ (∀ t ∈ I, ContDiffAt ℝ 2 v t) ∧
      (∀ t ∈ I, 0 < u t ∧ γ t = hypPsi (u t) (v t)) := by
  let z : ℝ → ℝ := fun s ↦ (γ s).toHyperboloid.1.1
  let u : ℝ → ℝ := fun s ↦ Real.arcosh (z s)
  let x : ℝ → ℝ := fun s ↦ (γ s).toHyperboloid.1.2 0 / Real.sinh (u s)
  let y : ℝ → ℝ := fun s ↦ (γ s).toHyperboloid.1.2 1 / Real.sinh (u s)
  let v₀ : ℝ := Complex.arg ⟨x t₀, y t₀⟩
  let v : ℝ → ℝ := fun s ↦ v₀ + ∫ τ in t₀..s, (x τ * deriv y τ - y τ * deriv x τ)
  have hz_gt : ∀ t ∈ I, 1 < z t := fun t ht ↦ by
    have hcosh : z t = Real.cosh (dist (γ t) hypNorthPole) := by
      change (γ t).toHyperboloid.1.1 = _
      rw [hypNorthPole_def, TauCeti.HyperboloidSpace.cosh_dist_origin_right]
    rw [hcosh]; exact Real.one_lt_cosh.mpr (dist_pos.mpr (hN t ht)).ne'
  have hu_pos : ∀ t ∈ I, 0 < u t := fun t ht ↦ Real.arcosh_pos (hz_gt t ht)
  have hu_c2 : ∀ t ∈ I, ContDiffAt ℝ 2 u t := fun t ht ↦
    (Real.contDiffAt_arcosh (hz_gt t ht)).comp t
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contDiffAt (n := 2).comp
        t (hγ t ht))
  have hsinh_ne : ∀ t ∈ I, Real.sinh (u t) ≠ 0 := fun t ht ↦
    (Real.sinh_pos_iff.mpr (hu_pos t ht)).ne'
  have hcoord_c2 : ∀ (i : Fin 2) (t : ℝ), t ∈ I →
      ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1.2 i / Real.sinh (u s)) t := fun i t ht ↦
    (((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt
        (n := 2)).comp t
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contDiffAt (n := 2).comp
        t (hγ t ht))).div (Real.contDiff_sinh.contDiffAt (n := 2).comp t (hu_c2 t ht))
      (hsinh_ne t ht)
  have hxy_sq : ∀ t ∈ I, x t ^ 2 + y t ^ 2 = 1 := fun t ht ↦ by
    have htime := (γ t).time_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at htime
    simp only [Real.norm_eq_abs, sq_abs] at htime
    have hcosh : Real.cosh (u t) = z t := Real.cosh_arcosh (hz_gt t ht).le
    have hsh := hsinh_ne t ht; have hcs := Real.cosh_sq_sub_sinh_sq (u t)
    dsimp only [x, y, z] at *; rw [hcosh] at hcs; field_simp [hsh]; linarith
  have hv₀_eq : Real.cos v₀ = x t₀ ∧ Real.sin v₀ = y t₀ := by
    let c₀ : ℂ := ⟨x t₀, y t₀⟩
    have hc₀ : ‖c₀‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, show c₀.re * c₀.re + c₀.im * c₀.im = 1 from
        by dsimp only [c₀]; linarith [hxy_sq t₀ ht₀], Real.sqrt_one]
    exact ⟨by simpa [c₀, hc₀, v₀] using Complex.norm_mul_cos_arg c₀,
      by simpa [c₀, hc₀, v₀] using Complex.norm_mul_sin_arg c₀⟩
  obtain ⟨hv_c2, htrig⟩ := ang_integral_lift hI ht₀ (hcoord_c2 0) (hcoord_c2 1) hxy_sq hv₀_eq
  refine ⟨u, v, hu_c2, hv_c2, fun t ht ↦ ⟨hu_pos t ht, TauCeti.HyperboloidSpace.ext ?_⟩⟩
  rw [val_hypPsi]; have hsh := hsinh_ne t ht
  exact lorentzSpace_ext (Real.cosh_arcosh (hz_gt t ht).le).symm
    (by rw [hypPsiVec_snd_zero, (htrig t ht).1]; dsimp only [x]; field_simp [hsh])
    (by rw [hypPsiVec_snd_one, (htrig t ht).2]; dsimp only [y]; field_simp [hsh])

private lemma polarCurvatureBracket_hypPsi_iff {α : ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hu_pos : 0 < u t) (hsp : 0 < hypSpeed (fun s ↦ hypPsi (u s) (v s)) t)
    (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    polarCurvatureBracket α Real.sinh Real.cosh (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0 ↔
      hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
        -α * (deriv v t * Real.sinh (u t)) /
          (u t * hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) := by
  obtain ⟨hu₁, hu₂⟩ := deriv_data_of_contDiffAt hu
  obtain ⟨hv₁, hv₂⟩ := deriv_data_of_contDiffAt hv
  rw [polarCurvatureBracket_def, hypCurvature_eq_coord hu₁ hu₂ hv₁ hv₂]
  set R := hypSpeed (fun s ↦ hypPsi (u s) (v s)) t
  have hRsq : R ^ 2 = deriv u t ^ 2 + Real.sinh (u t) ^ 2 * deriv v t ^ 2 := by
    rw [show R = hypSpeed (fun s ↦ hypPsi (u s) (v s)) t from rfl,
      hypSpeed_hypPsi hu₁.self_of_nhds hv₁.self_of_nhds]
    exact Real.sq_sqrt (by positivity)
  have hu_ne : u t ≠ 0 := hu_pos.ne'; have hR_ne : R ≠ 0 := hsp.ne'
  rw [← hRsq]; constructor
  · intro h
    have h1 : α * Real.sinh (u t) * deriv v t * R ^ 2 =
        -(u t * (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 *
          Real.sinh (u t) ^ 2) + Real.sinh (u t) * (deriv u t * deriv (deriv v) t -
          deriv (deriv u) t * deriv v t))) := by linear_combination h
    rw [div_eq_div_iff (pow_ne_zero 3 hR_ne) (mul_ne_zero hu_ne hR_ne)]
    calc (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 *
          Real.sinh (u t) ^ 2) + Real.sinh (u t) * (deriv u t * deriv (deriv v) t -
          deriv (deriv u) t * deriv v t)) * (u t * R)
        = -((-(u t * (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + deriv v t ^ 2 *
            Real.sinh (u t) ^ 2) + Real.sinh (u t) * (deriv u t * deriv (deriv v) t -
            deriv (deriv u) t * deriv v t)))) * R) := by ring
      _ = -(α * Real.sinh (u t) * deriv v t * R ^ 2 * R) := by rw [← h1]
      _ = -α * (deriv v t * Real.sinh (u t)) * R ^ 3 := by ring
  · intro h
    rw [div_eq_div_iff (pow_ne_zero 3 hR_ne) (mul_ne_zero hu_ne hR_ne)] at h
    exact (mul_eq_zero.mp (by linear_combination h : R * (α * Real.sinh (u t) * deriv v t *
      R ^ 2 + u t * (deriv v t * Real.cosh (u t) * (2 * deriv u t ^ 2 + Real.sinh (u t) ^ 2 *
        deriv v t ^ 2) + Real.sinh (u t) * (deriv u t * deriv (deriv v) t -
        deriv (deriv u) t * deriv v t))) = 0)).resolve_left hR_ne

private lemma polarSpeedSq_hypPsi_pos {u v : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t)
    (hsp : 0 < hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) :
    0 < polarSpeedSq Real.sinh (u t) (deriv u t) (deriv v t) := by
  rw [polarSpeedSq_def]; have h := hypSpeed_hypPsi hu hv
  by_contra hle; push Not at hle
  rw [le_antisymm hle (by positivity), Real.sqrt_zero] at h; linarith

/-- Intrinsic hyperbolic stationarity implies polar-coordinate stationarity for every `C^2` polar
lift `(u, v)` of `γ` on `[a, b]` with `u > 0`. -/
theorem isHyperbolicStationaryOn_imp_polar {α a b : ℝ} {γ : ℝ → HypPlane}
    (hstat : IsHyperbolicStationaryOn α γ a b) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (huv : ∀ t ∈ Set.Icc a b, 0 < u t ∧ γ t = hypPsi (u t) (v t)) :
    IsPolarStationary α Real.sinh u v a b := by
  obtain ⟨hab, -, -, -, hvar⟩ := hstat
  intro η ζ hη hζ hηa hηb hζa hζb
  let Γ : ℝ → ℝ → HypPlane := fun ε t ↦ hypPsi (u t + ε * η t) (v t + ε * ζ t)
  have hΓ_c2 : ∀ t ∈ Set.Icc a b,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) (0, t) := fun t ht ↦ by
    have h1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u p.2 + p.1 * η p.2) (0, t) :=
      ((hu t ht).comp (0, t) contDiffAt_snd).add
        (contDiffAt_fst.mul ((hη.contDiffAt (n := 2)).comp (0, t) contDiffAt_snd))
    have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ v p.2 + p.1 * ζ p.2) (0, t) :=
      ((hv t ht).comp (0, t) contDiffAt_snd).add
        (contDiffAt_fst.mul ((hζ.contDiffAt (n := 2)).comp (0, t) contDiffAt_snd))
    exact ((contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2)).comp (0, t) (h1.prodMk h2)
  have hΓ_deriv : HasDerivAt (fun ε ↦ hypEnergy α (Γ ε) a b) 0 0 :=
    hvar Γ hΓ_c2
      (fun t ht ↦ by simp [Γ, (huv t ht).2])
      (fun ε ↦ by simp [Γ, hηa, hζa, (huv a (left_mem_Icc.mpr hab.le)).2])
      (fun ε ↦ by simp [Γ, hηb, hζb, (huv b (right_mem_Icc.mpr hab.le)).2])
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuous.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (η a)) (hM a (left_mem_Icc.mpr hab.le))
  have hm_pos : 0 < u t₀ := (huv t₀ ht₀).1
  set δ : ℝ := u t₀ / (M + 1)
  have hδ_pos : 0 < δ := div_pos hm_pos (by linarith)
  refine hΓ_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have huε_pos : ∀ t ∈ Set.Icc a b, 0 < u t + ε * η t := fun t ht ↦ by
    have hη_le : |η t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
    have hmul : |ε * η t| < u t₀ := by
      rw [abs_mul]
      calc |ε| * |η t| ≤ |ε| * M := mul_le_mul_of_nonneg_left hη_le (abs_nonneg ε)
        _ ≤ |ε| * (M + 1) := by nlinarith [abs_nonneg ε]
        _ < δ * (M + 1) := mul_lt_mul_of_pos_right hε (by linarith)
        _ = u t₀ := div_mul_cancel₀ (u t₀) (by linarith)
    have hle : u t₀ ≤ u t := hmin ht
    linarith [(abs_lt.mp hmul).1]
  have hdu : DifferentiableOn ℝ (fun t ↦ u t + ε * η t) (Set.Icc a b) := fun t ht ↦
    (((hu t ht).differentiableAt (by decide)).add
      ((hη.differentiable (by decide) t).const_mul ε)).differentiableWithinAt
  have hdv : DifferentiableOn ℝ (fun t ↦ v t + ε * ζ t) (Set.Icc a b) := fun t ht ↦
    (((hv t ht).differentiableAt (by decide)).add
      ((hζ.differentiable (by decide) t).const_mul ε)).differentiableWithinAt
  have heq := hypEnergy_eq_coord (α := α) hab.le (Γ ε) (fun _ _ ↦ rfl) hdu hdv huε_pos
  simpa [polarEnergy_def, polarLagrangian_def, polarSpeedSq_def] using heq.symm

private lemma exists_tube_of_variation {γ : ℝ → HypPlane} {Γ : ℝ → ℝ → HypPlane} {a b : ℝ}
    (hab : a < b) (hN : ∀ t ∈ Set.Icc a b, γ t ≠ hypNorthPole)
    (hγ : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < hypSpeed γ t)
    (hΓ : ∀ t ∈ Set.Icc a b,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) (0, t))
    (hΓ0 : ∀ t ∈ Set.Icc a b, Γ 0 t = γ t) :
    ∃ δ > 0, ∃ O : Set ℝ, IsOpen O ∧ Set.Icc a b ⊆ O ∧
      ∀ p ∈ Set.Ioo (-δ) δ ×ˢ O,
        ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (Γ q.1 q.2).toHyperboloid.1) p ∧
        1 < ((Γ p.1 p.2).toHyperboloid.1).1 ∧
        0 < hypSpeed (Γ p.1) p.2 := by
  let G : ℝ × ℝ → LorentzSpace := fun p ↦ (Γ p.1 p.2).toHyperboloid.1
  have hΓ0_c2 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (Γ 0 s).toHyperboloid.1) t :=
    fun t ht ↦ (hΓ t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hsp0 : ∀ t ∈ Set.Icc a b, hypSpeed (Γ 0) t = hypSpeed γ t := fun t ht ↦
    (hypCurve_congr_Icc hab hΓ0 hΓ0_c2 hγ (fun s hs ↦
      (hypCurve_congr_Icc hab (fun r hr ↦ (hΓ0 r hr).symm) hγ hΓ0_c2 hreg s hs).1 ▸ hreg s hs)
      t ht).1
  let W : Set (ℝ × ℝ) := {q | ContDiffAt ℝ 2 G q ∧ 1 < (G q).1 ∧
    0 < TauCeti.lorentzForm (fderiv ℝ G q (0, 1)) (fderiv ℝ G q (0, 1))}
  have hsub : ({(0 : ℝ)} ×ˢ Set.Icc a b) ⊆ interior W := by
    rintro ⟨ε, t⟩ ⟨hε0, ht⟩; rcases mem_singleton_iff.mp hε0 with rfl
    rw [mem_interior_iff_mem_nhds]
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), t), ContDiffAt ℝ 2 G q := (hΓ t ht).eventually (by decide)
    have hgt1 : 1 < (G (0, t)).1 := by
      have hcosh : (γ t).toHyperboloid.1.1 = Real.cosh (dist (γ t) hypNorthPole) := by
        rw [hypNorthPole_def, TauCeti.HyperboloidSpace.cosh_dist_origin_right]
      change 1 < (Γ 0 t).toHyperboloid.1.1
      rw [hΓ0 t ht, hcosh]; exact Real.one_lt_cosh.mpr (dist_pos.mpr (hN t ht)).ne'
    have h2 : ∀ᶠ q in 𝓝 ((0 : ℝ), t), 1 < (G q).1 :=
      (hΓ t ht).continuousAt.fst.eventually (lt_mem_nhds hgt1)
    have hvel0 : deriv (fun s ↦ (Γ 0 s).toHyperboloid.1) t = fderiv ℝ G (0, t) (0, 1) :=
      (hasDerivAt_snd_of_diff ((hΓ t ht).differentiableAt (by decide))).deriv
    have hlf0 : 0 < TauCeti.lorentzForm (fderiv ℝ G (0, t) (0, 1)) (fderiv ℝ G (0, t) (0, 1)) := by
      have hpos : 0 < hypSpeed (Γ 0) t := hsp0 t ht ▸ hreg t ht
      rw [hypSpeed_def, hvel0] at hpos
      by_contra hle; push Not at hle
      rw [Real.sqrt_eq_zero_of_nonpos hle] at hpos; linarith
    have hfd_c : ContinuousAt (fun q ↦ fderiv ℝ G q (0, 1)) (0, t) :=
      (contDiffAt_fderiv_apply (hΓ t ht) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) (0, 1)).continuousAt
    have h3 : ∀ᶠ q in 𝓝 ((0 : ℝ), t),
        0 < TauCeti.lorentzForm (fderiv ℝ G q (0, 1)) (fderiv ℝ G q (0, 1)) :=
      (continuousAt_lorentzForm hfd_c hfd_c).eventually (lt_mem_nhds hlf0)
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  obtain ⟨U, O, hUo, hOo, h0U, hsubO, hUO⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ))) isCompact_Icc isOpen_interior hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo 0 (h0U rfl)
  refine ⟨δ, hδ, O, hOo, hsubO, fun p hp ↦ ?_⟩
  have hmem : p ∈ W := interior_subset (hUO ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hp.1), hp.2⟩)
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  have hdv : deriv (fun s ↦ (Γ p.1 s).toHyperboloid.1) p.2 = fderiv ℝ G p (0, 1) :=
    (hasDerivAt_snd_of_diff (hmem.1.differentiableAt (by decide))).deriv
  rw [hypSpeed_def, hdv]; exact Real.sqrt_pos.mpr hmem.2.2

private lemma hasDerivAt_hypEnergy_of_polarCurvatureBracket_eq_zero
    {α a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t)
    (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < hypSpeed (fun s ↦ hypPsi (u s) (v s)) t)
    (hbr : ∀ t ∈ Set.Icc a b,
      polarCurvatureBracket α Real.sinh Real.cosh (u t) (deriv u t) (deriv (deriv u) t)
        (deriv v t) (deriv (deriv v) t) = 0)
    (Γ : ℝ → ℝ → HypPlane)
    (hΓ : ∀ t ∈ Set.Icc a b,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) (0, t))
    (hΓ0 : ∀ t ∈ Set.Icc a b, Γ 0 t = hypPsi (u t) (v t))
    (hΓa : ∀ ε, Γ ε a = hypPsi (u a) (v a))
    (hΓb : ∀ ε, Γ ε b = hypPsi (u b) (v b)) :
    HasDerivAt (fun ε ↦ hypEnergy α (Γ ε) a b) 0 0 := by
  let γ : ℝ → HypPlane := fun s ↦ hypPsi (u s) (v s)
  have hγ_c2 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t :=
    fun t ht ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      ((hu t ht).prodMk (hv t ht))
  obtain ⟨δ, hδ, O, hOo, hsubO, htube⟩ := exists_tube_of_variation hab
    (fun t ht ↦ hypPsi_eq_northPole_iff.not.mpr (hu_pos t ht).ne') hγ_c2 hreg hΓ hΓ0
  let G : ℝ × ℝ → LorentzSpace := fun p ↦ (Γ p.1 p.2).toHyperboloid.1
  let Zf : ℝ × ℝ → ℝ := fun p ↦ (G p).1
  let Uf : ℝ × ℝ → ℝ := fun p ↦ Real.arcosh (Zf p)
  let Xf : ℝ × ℝ → ℝ := fun p ↦ (G p).2 0 / Real.sinh (Uf p)
  let Yf : ℝ × ℝ → ℝ := fun p ↦ (G p).2 1 / Real.sinh (Uf p)
  let Ff : ℝ × ℝ → ℝ := fun p ↦ Xf p * fderiv ℝ Yf p (0, 1) - Yf p * fderiv ℝ Xf p (0, 1)
  let U : ℝ → ℝ → ℝ := fun ε t ↦ Uf (ε, t)
  let V : ℝ → ℝ → ℝ := fun ε t ↦ v a + ∫ τ in a..t, Ff (ε, τ)
  let U_ε : ℝ → ℝ → ℝ := fun ε t ↦ fderiv ℝ Uf (ε, t) (1, 0)
  let Ut_ε : ℝ → ℝ → ℝ := fun ε t ↦ fderiv ℝ (fderiv ℝ Uf) (ε, t) (1, 0) (0, 1)
  let Vt_ε : ℝ → ℝ → ℝ := fun ε t ↦ fderiv ℝ Ff (ε, t) (1, 0)
  let η : ℝ → ℝ := fun t ↦ U_ε 0 t
  let ζ : ℝ → ℝ := fun t ↦ ∫ τ in a..t, Vt_ε 0 τ
  let S : Set (ℝ × ℝ) := Set.Ioo (-δ) δ ×ˢ O
  have hS_sub : Set.Ioo (-δ) δ ×ˢ Set.Icc a b ⊆ S := Set.prod_mono Subset.rfl hsubO
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hU_pos_S : ∀ p ∈ S, 0 < Uf p := fun p hp ↦ Real.arcosh_pos (htube p hp).2.1
  have hZf_c2 : ∀ p ∈ S, ContDiffAt ℝ 2 Zf p := fun p hp ↦
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contDiffAt.comp p
      (htube p hp).1
  have hUf_c2 : ∀ p ∈ S, ContDiffAt ℝ 2 Uf p := fun p hp ↦
    (Real.contDiffAt_arcosh (htube p hp).2.1 : ContDiffAt ℝ 2 Real.arcosh (Zf p)).comp p
      (hZf_c2 p hp)
  have hcoord_c2 : ∀ (i : Fin 2) (p : ℝ × ℝ), p ∈ S →
      ContDiffAt ℝ 2 (fun q ↦ (G q).2 i / Real.sinh (Uf q)) p := fun i p hp ↦
    (((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt
        (n := 2)).comp p
      (((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contDiffAt
        (n := 2)).comp p (htube p hp).1)).div
      (Real.contDiff_sinh.contDiffAt (n := 2).comp p (hUf_c2 p hp))
      (Real.sinh_pos_iff.mpr (hU_pos_S p hp)).ne'
  have hXf_c2 : ∀ p ∈ S, ContDiffAt ℝ 2 Xf p := hcoord_c2 0
  have hYf_c2 : ∀ p ∈ S, ContDiffAt ℝ 2 Yf p := hcoord_c2 1
  have hFf_c1 : ∀ p ∈ S, ContDiffAt ℝ 1 Ff p := fun p hp ↦
    (((hXf_c2 p hp).of_le (by decide)).mul
      (contDiffAt_fderiv_apply (hYf_c2 p hp) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) (0, 1))).sub
      (((hYf_c2 p hp).of_le (by decide)).mul
        (contDiffAt_fderiv_apply (hXf_c2 p hp) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) (0, 1)))
  have hUt_eq : ∀ p ∈ S, deriv (U p.1) p.2 = fderiv ℝ Uf p (0, 1) := fun p hp ↦
    (hasDerivAt_snd_of_diff ((hUf_c2 p hp).differentiableAt (by decide))).deriv
  have hF_eq_deriv : ∀ p ∈ S, Ff p = Xf p * deriv (fun s ↦ Yf (p.1, s)) p.2 -
      Yf p * deriv (fun s ↦ Xf (p.1, s)) p.2 := fun p hp ↦ by
    rw [(hasDerivAt_snd_of_diff ((hYf_c2 p hp).differentiableAt (by decide))).deriv,
      (hasDerivAt_snd_of_diff ((hXf_c2 p hp).differentiableAt (by decide))).deriv]
  have hV_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, HasDerivAt (V ε) (Ff (ε, t)) t :=
    fun ε hε t ht ↦ by
      have hFc : ContinuousOn (fun τ ↦ Ff (ε, τ)) O := fun τ hτ ↦
        ((hFf_c1 (ε, τ) ⟨hε, hτ⟩).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      have hint : IntervalIntegrable (fun τ ↦ Ff (ε, τ)) volume a t :=
        (hFc.mono ((convex_Icc a b).ordConnected.uIcc_subset (left_mem_Icc.mpr hab.le) ht |>.trans
          hsubO)).intervalIntegrable
      exact (intervalIntegral.integral_hasDerivAt_right hint
        (hFc.stronglyMeasurableAtFilter hOo t (hsubO ht))
        ((hFf_c1 (ε, t) ⟨hε, hsubO ht⟩).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id))).const_add (v a)
  have hVt_eq : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, deriv (V ε) t = Ff (ε, t) :=
    fun ε hε t ht ↦ (hV_deriv ε hε t ht).deriv
  have hXY_sq : ∀ p ∈ S, Xf p ^ 2 + Yf p ^ 2 = 1 := fun p hp ↦ by
    have htime := (Γ p.1 p.2).time_sq
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at htime
    simp only [Real.norm_eq_abs, sq_abs] at htime
    have hcosh : Real.cosh (Uf p) = (G p).1 := Real.cosh_arcosh (htube p hp).2.1.le
    have hsh : Real.sinh (Uf p) ≠ 0 := (Real.sinh_pos_iff.mpr (hU_pos_S p hp)).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (Uf p)
    dsimp only [Xf, Yf, G] at *; rw [hcosh] at hcs; field_simp [hsh]; linarith
  have hmatch : ∀ {ε t : ℝ}, t ∈ Set.Icc a b → Γ ε t = hypPsi (u t) (v t) →
      U ε t = u t ∧ Xf (ε, t) = Real.cos (v t) ∧ Yf (ε, t) = Real.sin (v t) := by
    intro ε t ht hΓeq
    have hut : 0 < u t := hu_pos t ht
    have hGeq : (Γ ε t).toHyperboloid.1 = hypPsiVec (u t) (v t) :=
      (congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) hΓeq).trans (val_hypPsi (u t) (v t))
    have hZeq : Zf (ε, t) = Real.cosh (u t) := by
      change (Γ ε t).toHyperboloid.1.1 = Real.cosh (u t)
      rw [hGeq, hypPsiVec_fst]
    have hUeq : U ε t = u t := by
      dsimp only [U, Uf]; rw [hZeq, Real.arcosh_cosh hut.le]
    have hsh : Real.sinh (u t) ≠ 0 := (Real.sinh_pos_iff.mpr hut).ne'
    refine ⟨hUeq, ?_, ?_⟩
    · dsimp only [Xf, G]; rw [show Uf (ε, t) = u t from hUeq, hGeq, hypPsiVec_snd_zero]
      exact mul_div_cancel_left₀ _ hsh
    · dsimp only [Yf, G]; rw [show Uf (ε, t) = u t from hUeq, hGeq, hypPsiVec_snd_one]
      exact mul_div_cancel_left₀ _ hsh
  have htrig_ε : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      Real.cos (V ε t) = Xf (ε, t) ∧ Real.sin (V ε t) = Yf (ε, t) := fun ε hε t ht ↦ by
    have hVeq : V ε t = v a + ∫ τ in a..t, (Xf (ε, τ) * deriv (fun s ↦ Yf (ε, s)) τ -
        Yf (ε, τ) * deriv (fun s ↦ Xf (ε, s)) τ) := by
      dsimp only [V]; congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦
        hF_eq_deriv (ε, τ) ⟨hε, hsubO ((convex_Icc a b).ordConnected.uIcc_subset
          (left_mem_Icc.mpr hab.le) ht hτ)⟩
    rw [hVeq]
    have ha_m := hmatch (left_mem_Icc.mpr hab.le) (hΓa ε)
    exact (ang_integral_lift (convex_Icc a b) (left_mem_Icc.mpr hab.le)
      (fun s hs ↦ (hXf_c2 (ε, s) ⟨hε, hsubO hs⟩).comp s (contDiffAt_const.prodMk contDiffAt_id))
      (fun s hs ↦ (hYf_c2 (ε, s) ⟨hε, hsubO hs⟩).comp s (contDiffAt_const.prodMk contDiffAt_id))
      (fun s hs ↦ hXY_sq (ε, s) ⟨hε, hsubO hs⟩) ⟨ha_m.2.1.symm, ha_m.2.2.symm⟩).2 t ht
  have hΓ_eq_psi : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b, Γ ε t = hypPsi (U ε t) (V ε t) :=
    fun ε hε t ht ↦ TauCeti.HyperboloidSpace.ext <| by
      rw [val_hypPsi]
      have hp : (ε, t) ∈ S := ⟨hε, hsubO ht⟩
      have hsh : Real.sinh (U ε t) ≠ 0 := (Real.sinh_pos_iff.mpr (hU_pos_S _ hp)).ne'
      exact lorentzSpace_ext (Real.cosh_arcosh (htube _ hp).2.1.le).symm
        (by rw [hypPsiVec_snd_zero, (htrig_ε ε hε t ht).1]; dsimp only [Xf, U, G]
            exact (mul_div_cancel₀ _ hsh).symm)
        (by rw [hypPsiVec_snd_one, (htrig_ε ε hε t ht).2]; dsimp only [Yf, U, G]
            exact (mul_div_cancel₀ _ hsh).symm)
  have hU0 : ∀ t ∈ Set.Icc a b, U 0 t = u t := fun t ht ↦ (hmatch ht (hΓ0 t ht)).1
  have hUt0 : ∀ t ∈ Set.Icc a b, deriv (U 0) t = deriv u t := fun t ht ↦
    deriv_eq_of_eq_on_Icc hab hU0 ht
      (((hUf_c2 (0, t) ⟨h0_mem, hsubO ht⟩).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide))
      ((hu t ht).differentiableAt (by decide))
  have hVt0 : ∀ t ∈ Set.Icc a b, deriv (V 0) t = deriv v t := fun t ht ↦ by
    have hv' := ((hv t ht).differentiableAt (by decide)).hasDerivAt
    have hdX0 : deriv (fun s ↦ Xf (0, s)) t = -Real.sin (v t) * deriv v t := by
      rw [deriv_eq_of_eq_on_Icc hab (fun s hs ↦ (hmatch hs (hΓ0 s hs)).2.1) ht
        (((hXf_c2 (0, t) ⟨h0_mem, hsubO ht⟩).comp t
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide))
        ((Real.hasDerivAt_cos (v t)).comp t hv').differentiableAt]
      exact ((Real.hasDerivAt_cos (v t)).comp t hv').deriv
    have hdY0 : deriv (fun s ↦ Yf (0, s)) t = Real.cos (v t) * deriv v t := by
      rw [deriv_eq_of_eq_on_Icc hab (fun s hs ↦ (hmatch hs (hΓ0 s hs)).2.2) ht
        (((hYf_c2 (0, t) ⟨h0_mem, hsubO ht⟩).comp t
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide))
        ((Real.hasDerivAt_sin (v t)).comp t hv').differentiableAt]
      exact ((Real.hasDerivAt_sin (v t)).comp t hv').deriv
    rw [hVt_eq 0 h0_mem t ht, hF_eq_deriv (0, t) ⟨h0_mem, hsubO ht⟩,
      (hmatch ht (hΓ0 t ht)).2.1, (hmatch ht (hΓ0 t ht)).2.2, hdX0, hdY0]
    linear_combination deriv v t * Real.cos_sq_add_sin_sq (v t)
  have hreg_ε : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      0 < polarSpeedSq Real.sinh (U ε t) (deriv (U ε) t) (deriv (V ε) t) := fun ε hε t ht ↦ by
    have hdu : DifferentiableAt ℝ (U ε) t :=
      ((hUf_c2 (ε, t) ⟨hε, hsubO ht⟩).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have hdv : DifferentiableAt ℝ (V ε) t := (hV_deriv ε hε t ht).differentiableAt
    have hsp_eq : hypSpeed (fun s ↦ hypPsi (U ε s) (V ε s)) t = hypSpeed (Γ ε) t := by
      rw [hypSpeed_def, hypSpeed_def, deriv_eq_of_eq_on_Icc hab
        (fun s hs ↦ congrArg (fun p : HypPlane ↦ p.toHyperboloid.1) (hΓ_eq_psi ε hε s hs).symm) ht
        (hasDerivAt_hypPsiVec_comp hdu hdv).differentiableAt
        (((htube (ε, t) ⟨hε, hsubO ht⟩).1.comp t
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide))]
    exact polarSpeedSq_hypPsi_pos hdu hdv (hsp_eq.symm ▸ (htube (ε, t) ⟨hε, hsubO ht⟩).2.2)
  have hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    fun p hp ↦ (hUf_c2 p (hS_sub hp)).continuousAt.continuousWithinAt
  have hUt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (U p.1) p.2)
      (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ fderiv ℝ Uf p (0, 1))
      (fun p hp ↦ (contDiffAt_fderiv_apply (hUf_c2 p (hS_sub hp))
        (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) (0, 1)).continuousAt.continuousWithinAt)
      fun p hp ↦ hUt_eq p (hS_sub hp)
  have hVt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (V p.1) p.2)
      (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    ContinuousOn.congr (f := Ff)
      (fun p hp ↦ (hFf_c1 p (hS_sub hp)).continuousAt.continuousWithinAt)
      fun p hp ↦ hVt_eq p.1 hp.1 p.2 hp.2
  have hUε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    fun p hp ↦ (contDiffAt_fderiv_apply (hUf_c2 p (hS_sub hp))
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) (1, 0)).continuousAt.continuousWithinAt
  have hUtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ut_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    fun p hp ↦ (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) (1, 0)).continuous)).continuousAt.comp
      (((hUf_c2 p (hS_sub hp)).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).fderiv_right
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt).continuousWithinAt
  have hVtε_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Vt_ε p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) :=
    fun p hp ↦ (contDiffAt_fderiv_apply (hFf_c1 p (hS_sub hp))
      (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) (1, 0)).continuousAt.continuousWithinAt
  have hU_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ U s t) (U_ε ε t) ε := fun ε hε t ht ↦
    hasDerivAt_fst_of_diff ((hUf_c2 (ε, t) ⟨hε, hsubO ht⟩).differentiableAt (by decide))
  have hUt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (U s) t) (Ut_ε ε t) ε := fun ε hε t ht ↦
    (hasDerivAt_fderiv_fst (hUf_c2 (ε, t) ⟨hε, hsubO ht⟩) (0, 1)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hε.1 hε.2) fun s hs ↦ hUt_eq (s, t) ⟨hs, hsubO ht⟩)
  have hVt_deriv : ∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ deriv (V s) t) (Vt_ε ε t) ε := fun ε hε t ht ↦
    (hasDerivAt_fst_of_diff ((hFf_c1 (ε, t) ⟨hε, hsubO ht⟩).differentiableAt
      one_ne_zero)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hε.1 hε.2) fun s hs ↦ hVt_eq s hs t ht)
  have hη_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt η (Ut_ε 0 t) (Set.Icc a b) t := fun t ht ↦
    (hasDerivAt_mixed_symm (hUf_c2 (0, t) ⟨h0_mem, hsubO ht⟩)).hasDerivWithinAt
  have hζ_deriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt ζ (Vt_ε 0 t) (Set.Icc a b) t := fun t ht ↦ by
    have hVc : ContinuousOn (Vt_ε 0) O := fun τ hτ ↦
      ((contDiffAt_fderiv_apply (hFf_c1 (0, τ) ⟨h0_mem, hτ⟩)
        (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1) (1, 0)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have hint : IntervalIntegrable (Vt_ε 0) volume a t :=
      (hVc.mono ((convex_Icc a b).ordConnected.uIcc_subset (left_mem_Icc.mpr hab.le) ht |>.trans
        hsubO)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hVc.stronglyMeasurableAtFilter hOo t (hsubO ht))
      (hVc.continuousAt (hOo.mem_nhds (hsubO ht)))).hasDerivWithinAt
  have hη_end : ∀ {t : ℝ}, t ∈ Set.Icc a b → (∀ ε, Γ ε t = hypPsi (u t) (v t)) → η t = 0 :=
    fun ht hfix ↦ (hU_deriv 0 h0_mem _ ht).unique
      ((hasDerivAt_const (0 : ℝ) (u _)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun s _ ↦
          (hmatch ht (hfix s)).1))
  have hζb : ζ b = 0 := by
    set r₀ : ℝ := δ / 2; have hr₀ : 0 < r₀ := half_pos hδ
    have hcb : ∀ ε ∈ Metric.closedBall (0 : ℝ) r₀, ε ∈ Set.Ioo (-δ) δ := fun ε hε ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hε
      rcases abs_le.mp hε with ⟨h1, h2⟩
      exact ⟨by dsimp only [r₀] at h1; linarith, by dsimp only [r₀] at h2; linarith⟩
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) r₀).prod
      isCompact_Icc).exists_bound_of_continuousOn (hVtε_cont.mono (Set.prod_mono hcb Subset.rfl))
    have hF_c : ∀ ε ∈ Metric.ball (0 : ℝ) r₀, ContinuousOn (fun τ ↦ Ff (ε, τ)) (Set.Icc a b) :=
      fun ε hε ↦ (hVt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ ↦ ⟨hcb ε (Metric.ball_subset_closedBall hε), hτ⟩)).congr
        fun τ hτ ↦ (hVt_eq ε (hcb ε (Metric.ball_subset_closedBall hε)) τ hτ).symm
    have hVtε0_c : ContinuousOn (Vt_ε 0) (Set.Icc a b) :=
      hVtε_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨h0_mem, hτ⟩
    have hVb : HasDerivAt (fun ε ↦ V ε b) (ζ b) 0 :=
      (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := a) (b := b) (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) r₀)
        (F := fun ε τ ↦ Ff (ε, τ)) (F' := Vt_ε) (bound := fun _ ↦ M)
        (Metric.ball_mem_nhds 0 hr₀)
        (eventually_nhds_iff.mpr ⟨Metric.ball 0 r₀, fun ε hε ↦ by
          rw [uIoc_of_le hab.le]
          exact ((hF_c ε hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc,
          Metric.isOpen_ball, Metric.mem_ball_self hr₀⟩)
        ((hF_c 0 (Metric.mem_ball_self hr₀)).intervalIntegrable_of_Icc hab.le)
        (by rw [uIoc_of_le hab.le]
            exact (hVtε0_c.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (Filter.Eventually.of_forall fun τ hτ ε hε ↦ by
          rw [uIoc_of_le hab.le] at hτ
          exact hM (ε, τ) ⟨Metric.ball_subset_closedBall hε, Ioc_subset_Icc_self hτ⟩)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun τ hτ ε hε ↦ by
          rw [uIoc_of_le hab.le] at hτ
          exact hasDerivAt_fst_of_diff
            ((hFf_c1 (ε, τ) ⟨hcb ε (Metric.ball_subset_closedBall hε),
              hsubO (Ioc_subset_Icc_self hτ)⟩).differentiableAt one_ne_zero))).2.const_add (v a)
    have hcos_d : -Real.sin (V 0 b) * ζ b = 0 := by
      have hc1 : HasDerivAt (fun ε ↦ Real.cos (V ε b)) (-Real.sin (V 0 b) * ζ b) 0 := hVb.cos
      have hc2 : HasDerivAt (fun _ : ℝ ↦ Real.cos (v b)) 0 0 := hasDerivAt_const 0 (Real.cos (v b))
      exact hc1.unique (hc2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦ by
          change Real.cos (V ε b) = Real.cos (v b)
          exact ((htrig_ε ε hε b (right_mem_Icc.mpr hab.le)).1).trans
            (hmatch (right_mem_Icc.mpr hab.le) (hΓb ε)).2.1))
    have hsin_d : Real.cos (V 0 b) * ζ b = 0 := by
      have hs1 : HasDerivAt (fun ε ↦ Real.sin (V ε b)) (Real.cos (V 0 b) * ζ b) 0 := hVb.sin
      have hs2 : HasDerivAt (fun _ : ℝ ↦ Real.sin (v b)) 0 0 := hasDerivAt_const 0 (Real.sin (v b))
      exact hs1.unique (hs2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦ by
          change Real.sin (V ε b) = Real.sin (v b)
          exact ((htrig_ε ε hε b (right_mem_Icc.mpr hab.le)).2).trans
            (hmatch (right_mem_Icc.mpr hab.le) (hΓb ε)).2.2))
    have hsq1 : (Real.cos (V 0 b) ^ 2 + Real.sin (V 0 b) ^ 2) * ζ b = 0 := by
      calc (Real.cos (V 0 b) ^ 2 + Real.sin (V 0 b) ^ 2) * ζ b
          = Real.cos (V 0 b) * (Real.cos (V 0 b) * ζ b) -
              Real.sin (V 0 b) * (-Real.sin (V 0 b) * ζ b) := by ring
        _ = 0 := by rw [hsin_d, hcos_d]; ring
    simpa [Real.cos_sq_add_sin_sq] using hsq1
  have hpol_d := hasDerivAt_polarEnergy_of_polarCurvatureBracket_eq_zero α hab hδ Real.contDiff_sinh
    (fun x ↦ Real.hasDerivAt_sinh x) hu hv hu_pos
    (fun t ht ↦ polarSpeedSq_hypPsi_pos ((hu t ht).differentiableAt (by decide))
      ((hv t ht).differentiableAt (by decide)) (hreg t ht))
    hbr hU0 hUt0 hVt0 (fun ε hε t ht ↦ hU_pos_S (ε, t) ⟨hε, hsubO ht⟩) hreg_ε
    hU_cont hUt_cont hVt_cont hUε_cont hUtε_cont hVtε_cont hU_deriv hUt_deriv hVt_deriv
    (fun _ _ ↦ rfl) hη_deriv hζ_deriv (hη_end (left_mem_Icc.mpr hab.le) hΓa)
    (hη_end (right_mem_Icc.mpr hab.le) hΓb) intervalIntegral.integral_same hζb
  refine hpol_d.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with ε hε
  have hdu : DifferentiableOn ℝ (U ε) (Set.Icc a b) := fun t ht ↦
    (((hUf_c2 (ε, t) ⟨hε, hsubO ht⟩).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)).differentiableWithinAt
  have hdv : DifferentiableOn ℝ (V ε) (Set.Icc a b) := fun t ht ↦
    (hV_deriv ε hε t ht).differentiableAt.differentiableWithinAt
  have heq := hypEnergy_eq_coord (α := α) hab.le (Γ ε) (hΓ_eq_psi ε hε) hdu hdv
    (fun t ht ↦ hU_pos_S (ε, t) ⟨hε, hsubO ht⟩)
  simpa [polarEnergy_def, polarLagrangian_def, polarSpeedSq_def] using heq

/-- Coordinate curvature characterization of `α`-stationarity for a polar-parametrized curve
`s ↦ hypPsi (u s) (v s)` on a compact interval `[a, b]`. -/
theorem isHyperbolicStationaryOn_hypPsi_iff_coord {α a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 u t) (hv : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 v t)
    (hu_pos : ∀ t ∈ Set.Icc a b, 0 < u t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) :
    IsHyperbolicStationaryOn α (fun s ↦ hypPsi (u s) (v s)) a b ↔
      ∀ t ∈ Set.Icc a b, hypCurvature (fun s ↦ hypPsi (u s) (v s)) t =
        -α * (deriv v t * Real.sinh (u t)) /
          (u t * hypSpeed (fun s ↦ hypPsi (u s) (v s)) t) := by
  let γ : ℝ → HypPlane := fun s ↦ hypPsi (u s) (v s)
  have hγ_c2 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t :=
    fun t ht ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      ((hu t ht).prodMk (hv t ht))
  have hpol : IsPolarStationary α Real.sinh u v a b ↔ ∀ t ∈ Set.Icc a b,
      hypCurvature γ t = -α * (deriv v t * Real.sinh (u t)) / (u t * hypSpeed γ t) := by
    rw [isPolarStationary_iff_polarCurvatureBracket α hab Real.contDiff_sinh
      (fun x ↦ Real.hasDerivAt_sinh x) hu hv hu_pos
      (fun t ht ↦ Real.sinh_pos_iff.mpr (hu_pos t ht))
      (fun t ht ↦ polarSpeedSq_hypPsi_pos ((hu t ht).differentiableAt (by decide))
        ((hv t ht).differentiableAt (by decide)) (hreg t ht))]
    exact forall₂_congr fun t ht ↦
      polarCurvatureBracket_hypPsi_iff (hu_pos t ht) (hreg t ht) (hu t ht) (hv t ht)
  constructor
  · intro hstat
    exact hpol.mp (isHyperbolicStationaryOn_imp_polar hstat hu hv fun t ht ↦ ⟨hu_pos t ht, rfl⟩)
  · intro hcurv; rw [isHyperbolicStationaryOn_def]
    have hbr : ∀ t ∈ Set.Icc a b,
        polarCurvatureBracket α Real.sinh Real.cosh (u t) (deriv u t) (deriv (deriv u) t)
          (deriv v t) (deriv (deriv v) t) = 0 := fun t ht ↦
      (polarCurvatureBracket_hypPsi_iff (hu_pos t ht) (hreg t ht) (hu t ht) (hv t ht)).mpr
        (hcurv t ht)
    exact ⟨hab, fun t ht ↦ hypPsi_eq_northPole_iff.not.mpr (hu_pos t ht).ne', hγ_c2, hreg,
      fun Γ hΓ hΓ0 hΓa hΓb ↦
        hasDerivAt_hypEnergy_of_polarCurvatureBracket_eq_zero hab hu hv hu_pos hreg hbr
          Γ hΓ hΓ0 hΓa hΓb⟩

/-- Geometric curvature characterization on a compact interval: a regular `C^2` curve `γ` avoiding
`hypNorthPole` is `α`-stationary on `[a, b]` iff
`hypCurvature γ t = α * ⟨hypInwardNormal γ t, hypRayTangent (γ t)⟩_{-1} / dist (γ t) hypNorthPole`
for all `t ∈ [a, b]`. -/
theorem isHyperbolicStationaryOn_iff_curvature {α : ℝ} {γ : ℝ → HypPlane} {a b : ℝ} (hab : a < b)
    (hN : ∀ t ∈ Set.Icc a b, γ t ≠ hypNorthPole)
    (hγ : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ Set.Icc a b, 0 < hypSpeed γ t) :
    IsHyperbolicStationaryOn α γ a b ↔ ∀ t ∈ Set.Icc a b, hypCurvature γ t =
      α * TauCeti.lorentzForm (hypInwardNormal γ t) (hypRayTangent (γ t)) /
        dist (γ t) hypNorthPole := by
  obtain ⟨u, v, hu, hv, hlift⟩ :=
    exists_hypPsi_lift (convex_Icc a b) (left_mem_Icc.mpr hab.le) hN hγ
  let γ' : ℝ → HypPlane := fun s ↦ hypPsi (u s) (v s)
  have hγ'_c2 : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 2 (fun s ↦ (γ' s).toHyperboloid.1) t :=
    fun t ht ↦ (contDiff_hypPsiVec.of_le le_top).contDiffAt (n := 2).comp t
      ((hu t ht).prodMk (hv t ht))
  have hcongr := hypCurve_congr_Icc hab (fun t ht ↦ (hlift t ht).2) hγ hγ'_c2 hreg
  have hreg' : ∀ t ∈ Set.Icc a b, 0 < hypSpeed γ' t := fun t ht ↦ (hcongr t ht).1 ▸ hreg t ht
  have ha_eq : γ a = γ' a := (hlift a (left_mem_Icc.mpr hab.le)).2
  have hb_eq : γ b = γ' b := (hlift b (right_mem_Icc.mpr hab.le)).2
  have hstat_eq : IsHyperbolicStationaryOn α γ a b ↔ IsHyperbolicStationaryOn α γ' a b := by
    rw [isHyperbolicStationaryOn_def, isHyperbolicStationaryOn_def]; constructor
    · rintro ⟨-, -, -, -, h⟩
      exact ⟨hab, fun t ht ↦ hypPsi_eq_northPole_iff.not.mpr (hlift t ht).1.ne', hγ'_c2, hreg',
        fun Γ hΓ hΓ0 hΓa hΓb ↦ h Γ hΓ (fun t ht ↦ (hΓ0 t ht).trans (hlift t ht).2.symm)
          (fun ε ↦ (hΓa ε).trans ha_eq.symm) (fun ε ↦ (hΓb ε).trans hb_eq.symm)⟩
    · rintro ⟨-, -, -, -, h⟩
      exact ⟨hab, hN, hγ, hreg, fun Γ hΓ hΓ0 hΓa hΓb ↦ h Γ hΓ
        (fun t ht ↦ (hΓ0 t ht).trans (hlift t ht).2)
        (fun ε ↦ (hΓa ε).trans ha_eq) (fun ε ↦ (hΓb ε).trans hb_eq)⟩
  rw [hstat_eq, isHyperbolicStationaryOn_hypPsi_iff_coord hab hu hv (fun t ht ↦ (hlift t ht).1)
    hreg']
  refine forall₂_congr fun t ht ↦ ?_
  rw [← hypCurvature_eq_stationary_iff_coord (hlift t ht).1
    ((hu t ht).differentiableAt (by decide)) ((hv t ht).differentiableAt (by decide))]
  simp only [← (hlift t ht).2, (hcongr t ht).2.1, (hcongr t ht).2.2]

/-- Geometric curvature characterization on any nondegenerate convex interval `I`: a regular `C^2`
curve `γ` avoiding `hypNorthPole` satisfies `IsHyperbolicStationary α γ I` iff
`hypCurvature γ t = α * ⟨hypInwardNormal γ t, hypRayTangent (γ t)⟩_{-1} / dist (γ t) hypNorthPole`
for all `t ∈ I`. -/
theorem isHyperbolicStationary_iff_curvature {α : ℝ} {γ : ℝ → HypPlane} {I : Set ℝ}
    (hI : Convex ℝ I) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) (hsub₀ : Set.Icc a₀ b₀ ⊆ I)
    (hN : ∀ t ∈ I, γ t ≠ hypNorthPole)
    (hγ : ∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t)
    (hreg : ∀ t ∈ I, 0 < hypSpeed γ t) :
    IsHyperbolicStationary α γ I ↔ ∀ t ∈ I, hypCurvature γ t =
      α * TauCeti.lorentzForm (hypInwardNormal γ t) (hypRayTangent (γ t)) /
        dist (γ t) hypNorthPole := by
  rw [isHyperbolicStationary_def]; constructor
  · rintro ⟨-, -, -, hOn⟩ t ht
    rcases le_or_gt t a₀ with hta | hat
    · have htb := hta.trans_lt hab₀
      have hsub : Set.Icc t b₀ ⊆ I :=
        uIcc_of_le htb.le ▸ hI.ordConnected.uIcc_subset ht (hsub₀ (right_mem_Icc.mpr hab₀.le))
      exact (isHyperbolicStationaryOn_iff_curvature htb (fun s hs ↦ hN s (hsub hs))
        (fun s hs ↦ hγ s (hsub hs)) (fun s hs ↦ hreg s (hsub hs))).mp (hOn t b₀ htb hsub) t
        (left_mem_Icc.mpr htb.le)
    · have hab' := lt_max_of_lt_left (c := t) hab₀
      have hmax : max b₀ t ∈ I := by
        rcases max_choice b₀ t with h | h <;> rw [h]
        · exact hsub₀ (right_mem_Icc.mpr hab₀.le)
        · exact ht
      have hsub : Set.Icc a₀ (max b₀ t) ⊆ I :=
        uIcc_of_le hab'.le ▸ hI.ordConnected.uIcc_subset (hsub₀ (left_mem_Icc.mpr hab₀.le)) hmax
      exact (isHyperbolicStationaryOn_iff_curvature hab' (fun s hs ↦ hN s (hsub hs))
        (fun s hs ↦ hγ s (hsub hs)) (fun s hs ↦ hreg s (hsub hs))).mp (hOn a₀ (max b₀ t) hab' hsub)
        t ⟨hat.le, le_max_right b₀ t⟩
  · intro hcurv
    exact ⟨hN, hγ, hreg, fun a b hab hsub ↦ (isHyperbolicStationaryOn_iff_curvature hab
      (fun s hs ↦ hN s (hsub hs)) (fun s hs ↦ hγ s (hsub hs)) (fun s hs ↦ hreg s (hsub hs))).mpr
      fun s hs ↦ hcurv s (hsub hs)⟩

/-! ### Section 2: Hyperbolic isometry symmetries fixing the north pole -/

/-- Hyperbolic rotation by angle `θ` around `hypNorthPole`. -/
noncomputable def hypRotate (θ : ℝ) : HypPlane ≃ᵢ HypPlane :=
  let L (φ : ℝ) : LorentzSpace →L[ℝ] LorentzSpace :=
    { toFun := fun p ↦ (p.1, !₂[Real.cos φ * p.2 0 - Real.sin φ * p.2 1,
        Real.sin φ * p.2 0 + Real.cos φ * p.2 1])
      map_add' := fun p q ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp <;> ring)
      map_smul' := fun r p ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp <;> ring)
      cont := continuous_fst.prodMk <| (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
        continuous_pi fun i ↦ by fin_cases i <;> fun_prop }
  have hnorm : ∀ (φ : ℝ) (p : LorentzSpace), ‖(L φ p).2‖ ^ 2 = ‖p.2‖ ^ 2 := fun φ p ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linear_combination (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.cos_sq_add_sin_sq φ
  have hq : ∀ (φ : ℝ) (p : LorentzSpace),
      TauCeti.minkowskiNormSq (L φ p) = TauCeti.minkowskiNormSq p := fun φ p ↦ by
    rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, hnorm φ p]; rfl
  have hfc : ∀ φ : ℝ, MapsTo (L φ) (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2))) := fun φ p hp ↦ by
    rw [TauCeti.mem_futureCone] at hp ⊢
    have h : ‖(L φ p).2‖ = ‖p.2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg p.2), hnorm φ p]
    rw [h]; exact hp
  { toFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := L θ) (hq θ) (hfc θ)
    invFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := L (-θ)) (hq (-θ)) (hfc (-θ))
    left_inv := fun p ↦ TauCeti.HyperboloidSpace.ext <| by
      rw [TauCeti.HyperboloidSpace.val_lorentzIsometry,
        TauCeti.HyperboloidSpace.val_lorentzIsometry]
      refine Prod.ext rfl (by
        ext i; fin_cases i
        · simp [L, Real.cos_neg, Real.sin_neg]
          linear_combination p.toHyperboloid.1.2 0 * Real.cos_sq_add_sin_sq θ
        · simp [L, Real.cos_neg, Real.sin_neg]
          linear_combination p.toHyperboloid.1.2 1 * Real.cos_sq_add_sin_sq θ)
    right_inv := fun p ↦ TauCeti.HyperboloidSpace.ext <| by
      rw [TauCeti.HyperboloidSpace.val_lorentzIsometry,
        TauCeti.HyperboloidSpace.val_lorentzIsometry]
      refine Prod.ext rfl (by
        ext i; fin_cases i
        · simp [L, Real.cos_neg, Real.sin_neg]
          linear_combination p.toHyperboloid.1.2 0 * Real.cos_sq_add_sin_sq θ
        · simp [L, Real.cos_neg, Real.sin_neg]
          linear_combination p.toHyperboloid.1.2 1 * Real.cos_sq_add_sin_sq θ)
    isometry_toFun := TauCeti.HyperboloidSpace.isometry_lorentzIsometry (hq θ) (hfc θ) }

/-- Definitional coordinate characterization of `hypRotate`. -/
theorem hypRotate_def (θ : ℝ) (p : HypPlane) :
    ((hypRotate θ p).toHyperboloid : LorentzSpace) = (p.toHyperboloid.1.1,
      !₂[Real.cos θ * p.toHyperboloid.1.2 0 - Real.sin θ * p.toHyperboloid.1.2 1,
        Real.sin θ * p.toHyperboloid.1.2 0 + Real.cos θ * p.toHyperboloid.1.2 1]) := by
  unfold hypRotate; exact TauCeti.HyperboloidSpace.val_lorentzIsometry _ _ p

/-- Ambient coordinate action of `hypRotate θ`. -/
@[simp, grind =] theorem val_hypRotate (θ : ℝ) (p : HypPlane) :
    ((hypRotate θ p).toHyperboloid : LorentzSpace) = (p.toHyperboloid.1.1,
      !₂[Real.cos θ * p.toHyperboloid.1.2 0 - Real.sin θ * p.toHyperboloid.1.2 1,
        Real.sin θ * p.toHyperboloid.1.2 0 + Real.cos θ * p.toHyperboloid.1.2 1]) :=
  hypRotate_def θ p

/-- Action of `hypRotate θ` in polar coordinates: `hypRotate θ (hypPsi u v) = hypPsi u (v + θ)`. -/
@[simp, grind =] theorem hypRotate_hypPsi (θ u v : ℝ) :
    hypRotate θ (hypPsi u v) = hypPsi u (v + θ) := by
  apply TauCeti.HyperboloidSpace.ext; rw [val_hypRotate, val_hypPsi, val_hypPsi]
  exact lorentzSpace_ext rfl (by simp [Real.cos_add]; ring) (by simp [Real.sin_add]; ring)

/-- `hypRotate θ` fixes `hypNorthPole`. -/
@[simp, grind =] theorem hypRotate_northPole (θ : ℝ) :
    hypRotate θ hypNorthPole = hypNorthPole := by
  conv_lhs => rw [← hypPsi_zero 0]
  rw [hypRotate_hypPsi, hypPsi_zero]

/-- Hyperbolic reflection across the geodesic ray at angle `θ` through `hypNorthPole`. -/
noncomputable def hypReflect (θ : ℝ) : HypPlane ≃ᵢ HypPlane :=
  let L : LorentzSpace →L[ℝ] LorentzSpace :=
    { toFun := fun p ↦ (p.1, !₂[Real.cos (2 * θ) * p.2 0 + Real.sin (2 * θ) * p.2 1,
        Real.sin (2 * θ) * p.2 0 - Real.cos (2 * θ) * p.2 1])
      map_add' := fun p q ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp <;> ring)
      map_smul' := fun r p ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp <;> ring)
      cont := continuous_fst.prodMk <| (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
        continuous_pi fun i ↦ by fin_cases i <;> fun_prop }
  have hnorm : ∀ p : LorentzSpace, ‖(L p).2‖ ^ 2 = ‖p.2‖ ^ 2 := fun p ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linear_combination (p.2 0 ^ 2 + p.2 1 ^ 2) * Real.cos_sq_add_sin_sq (2 * θ)
  have hq : ∀ p : LorentzSpace, TauCeti.minkowskiNormSq (L p) = TauCeti.minkowskiNormSq p :=
    fun p ↦ by rw [TauCeti.minkowskiNormSq_def, TauCeti.minkowskiNormSq_def, hnorm p]; rfl
  have hfc : MapsTo L (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2)))
      (TauCeti.futureCone (EuclideanSpace ℝ (Fin 2))) := fun p hp ↦ by
    rw [TauCeti.mem_futureCone] at hp ⊢
    have h : ‖(L p).2‖ = ‖p.2‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg p.2), hnorm p]
    rw [h]; exact hp
  have hinv : ∀ p : HypPlane,
      TauCeti.HyperboloidSpace.lorentzIsometry (L := L) hq hfc
        (TauCeti.HyperboloidSpace.lorentzIsometry (L := L) hq hfc p) = p := fun p ↦
    TauCeti.HyperboloidSpace.ext <| by
      rw [TauCeti.HyperboloidSpace.val_lorentzIsometry,
        TauCeti.HyperboloidSpace.val_lorentzIsometry]
      refine Prod.ext rfl (by
        ext i; fin_cases i
        · simp [L]
          linear_combination p.toHyperboloid.1.2 0 * Real.cos_sq_add_sin_sq (2 * θ)
        · simp [L]
          linear_combination p.toHyperboloid.1.2 1 * Real.cos_sq_add_sin_sq (2 * θ))
  { toFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := L) hq hfc
    invFun := TauCeti.HyperboloidSpace.lorentzIsometry (L := L) hq hfc
    left_inv := hinv
    right_inv := hinv
    isometry_toFun := TauCeti.HyperboloidSpace.isometry_lorentzIsometry hq hfc }

/-- Definitional coordinate characterization of `hypReflect`. -/
theorem hypReflect_def (θ : ℝ) (p : HypPlane) :
    ((hypReflect θ p).toHyperboloid : LorentzSpace) = (p.toHyperboloid.1.1,
      !₂[Real.cos (2 * θ) * p.toHyperboloid.1.2 0 + Real.sin (2 * θ) * p.toHyperboloid.1.2 1,
        Real.sin (2 * θ) * p.toHyperboloid.1.2 0 - Real.cos (2 * θ) * p.toHyperboloid.1.2 1]) := by
  unfold hypReflect; exact TauCeti.HyperboloidSpace.val_lorentzIsometry _ _ p

/-- Ambient coordinate action of `hypReflect θ`. -/
@[simp, grind =] theorem val_hypReflect (θ : ℝ) (p : HypPlane) :
    ((hypReflect θ p).toHyperboloid : LorentzSpace) = (p.toHyperboloid.1.1,
      !₂[Real.cos (2 * θ) * p.toHyperboloid.1.2 0 + Real.sin (2 * θ) * p.toHyperboloid.1.2 1,
        Real.sin (2 * θ) * p.toHyperboloid.1.2 0 - Real.cos (2 * θ) * p.toHyperboloid.1.2 1]) :=
  hypReflect_def θ p

/-- Action of `hypReflect θ` in polar coordinates:
`hypReflect θ (hypPsi u v) = hypPsi u (2 * θ - v)`. -/
@[simp, grind =] theorem hypReflect_hypPsi (θ u v : ℝ) :
    hypReflect θ (hypPsi u v) = hypPsi u (2 * θ - v) := by
  apply TauCeti.HyperboloidSpace.ext; rw [val_hypReflect, val_hypPsi, val_hypPsi]
  exact lorentzSpace_ext rfl (by simp [Real.cos_sub]; ring) (by simp [Real.sin_sub]; ring)

/-- `hypReflect θ` fixes `hypNorthPole`. -/
@[simp, grind =] theorem hypReflect_northPole (θ : ℝ) :
    hypReflect θ hypNorthPole = hypNorthPole := by
  conv_lhs => rw [← hypPsi_zero 0]
  rw [hypReflect_hypPsi, hypPsi_zero]

/-- Every isometry `T : HypPlane ≃ᵢ HypPlane` extends to a Lorentz-form-preserving continuous
linear equivalence `L : LorentzSpace ≃L[ℝ] LorentzSpace` on the ambient Lorentz space. -/
theorem isometry_eq_lorentzLinear (T : HypPlane ≃ᵢ HypPlane) :
    ∃ L : LorentzSpace ≃L[ℝ] LorentzSpace,
      (∀ u v : LorentzSpace, TauCeti.lorentzForm (L u) (L v) = TauCeti.lorentzForm u v) ∧
      (∀ p : HypPlane, (T p).toHyperboloid.1 = L p.toHyperboloid.1) := by
  let p₀ : HypPlane := hypNorthPole; let p₁ : HypPlane := hypPsi (Real.arsinh 1) 0
  let p₂ : HypPlane := hypPsi (Real.arsinh 1) (Real.pi / 2)
  have hp0 : p₀.toHyperboloid.1 = (1, 0) := val_hypNorthPole
  have hp1 : p₁.toHyperboloid.1 = (Real.sqrt 2, !₂[1, 0]) := by
    simp [p₁, val_hypPsi, hypPsiVec_def, Real.cosh_arsinh]; norm_num
  have hp2 : p₂.toHyperboloid.1 = (Real.sqrt 2, !₂[0, 1]) := by
    simp [p₂, val_hypPsi, hypPsiVec_def, Real.cosh_arsinh]; norm_num
  let L0 : LorentzSpace →L[ℝ] LorentzSpace :=
    { toFun := fun q ↦ (q.1 - Real.sqrt 2 * (q.2 0 + q.2 1)) • (T p₀).toHyperboloid.1 +
        q.2 0 • (T p₁).toHyperboloid.1 + q.2 1 • (T p₂).toHyperboloid.1
      map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; module
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        module
      cont := by fun_prop }
  have hL_basis : L0 p₀.toHyperboloid.1 = (T p₀).toHyperboloid.1 ∧
      L0 p₁.toHyperboloid.1 = (T p₁).toHyperboloid.1 ∧
      L0 p₂.toHyperboloid.1 = (T p₂).toHyperboloid.1 :=
    ⟨by rw [hp0]; simp [L0], by rw [hp1]; simp [L0], by rw [hp2]; simp [L0]⟩
  have hdecomp : ∀ q : LorentzSpace,
      q = (q.1 - Real.sqrt 2 * (q.2 0 + q.2 1)) • p₀.toHyperboloid.1 +
        q.2 0 • p₁.toHyperboloid.1 + q.2 1 • p₂.toHyperboloid.1 := fun q ↦ by
    rw [hp0, hp1, hp2]; exact lorentzSpace_ext (by simp; ring) (by simp) (by simp)
  have hform_T : ∀ a b : HypPlane, TauCeti.lorentzForm (T a).toHyperboloid.1
      (T b).toHyperboloid.1 = TauCeti.lorentzForm a.toHyperboloid.1 b.toHyperboloid.1 :=
    fun a b ↦ by
      have h1 := TauCeti.HyperboloidSpace.cosh_dist (T a) (T b)
      have h2 := TauCeti.HyperboloidSpace.cosh_dist a b; rw [T.dist_eq] at h1; linarith
  have hL_form : ∀ u v : LorentzSpace, TauCeti.lorentzForm (L0 u) (L0 v) =
      TauCeti.lorentzForm u v := fun u v ↦ by
    conv_lhs => rw [hdecomp u, hdecomp v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hL_basis.1, hL_basis.2.1, hL_basis.2.2, hform_T]
    conv_rhs => rw [hdecomp u, hdecomp v]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hnondeg : ∀ w : LorentzSpace, (∀ v : LorentzSpace, TauCeti.lorentzForm w v = 0) → w = 0 :=
    fun w hw ↦ by
      have h := hw (-w.1, w.2); rw [lorentzForm_plane] at h; simp only at h
      have hsum : w.1 ^ 2 + w.2 0 ^ 2 + w.2 1 ^ 2 = 0 := by linear_combination h
      have s0 : 0 ≤ w.1 ^ 2 := sq_nonneg w.1
      have s1 : 0 ≤ w.2 0 ^ 2 := sq_nonneg (w.2 0)
      have s2 : 0 ≤ w.2 1 ^ 2 := sq_nonneg (w.2 1)
      exact lorentzSpace_ext (sq_eq_zero_iff.mp (by linarith))
        (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith))
  have hinj : Function.Injective L0.toLinearMap := fun u v huv ↦ by
    rw [← sub_eq_zero]; apply hnondeg (u - v); intro y
    have hsub : L0 (u - v) = 0 := by change L0.toLinearMap (u - v) = 0; rw [map_sub, huv, sub_self]
    have h := hL_form (u - v) y; rw [hsub, map_zero, zero_apply] at h; exact h.symm
  have hsurj := L0.toLinearMap.surjective_of_injective hinj
  refine ⟨(LinearEquiv.ofBijective L0.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    hL_form, fun p ↦ ?_⟩
  obtain ⟨u, hu⟩ := hsurj ((T p).toHyperboloid.1 - L0 p.toHyperboloid.1)
  have hu0 : u = 0 := by
    apply hnondeg u; intro v; rw [hdecomp v]
    have hb : ∀ q : HypPlane, L0 q.toHyperboloid.1 = (T q).toHyperboloid.1 →
        TauCeti.lorentzForm u q.toHyperboloid.1 = 0 := fun q hq ↦ by
      have h1 := hL_form u q.toHyperboloid.1
      have hu' : L0 u = (T p).toHyperboloid.1 - L0 p.toHyperboloid.1 := hu
      rw [hu', map_sub, sub_apply, hL_form, hq, hform_T p q, sub_self] at h1; exact h1.symm
    simp only [map_add, map_smul, smul_eq_mul, hb p₀ hL_basis.1, hb p₁ hL_basis.2.1,
      hb p₂ hL_basis.2.2, mul_zero, add_zero]
  have hdiff0 : (T p).toHyperboloid.1 - L0 p.toHyperboloid.1 = 0 := by
    change L0.toLinearMap u = _ at hu; rw [← hu, hu0, map_zero]
  exact sub_eq_zero.mp hdiff0

private lemma ortho_second_col {c s x y : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hxy : x ^ 2 + y ^ 2 = 1)
    (horth : c * x + s * y = 0) : (x = -s ∧ y = c) ∨ (x = s ∧ y = -c) := by
  have hx_sq : x ^ 2 = s ^ 2 := by
    calc x ^ 2 = (c ^ 2 + s ^ 2) * x ^ 2 := by rw [hcs, one_mul]
      _ = (c * x) ^ 2 + s ^ 2 * x ^ 2 := by ring
      _ = (-s * y) ^ 2 + s ^ 2 * x ^ 2 := by rw [(by linarith : c * x = -s * y)]
      _ = s ^ 2 := by linear_combination s ^ 2 * hxy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with hx | hx
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hx] at hxy; linarith : y ^ 2 = c ^ 2) with hy | hy
    · have h2sc : 2 * s * c = 0 := by rw [hx, hy] at horth; linarith
      rcases mul_eq_zero.mp h2sc with h2s | hc0
      · have hs0 : s = 0 := (mul_eq_zero.mp h2s).resolve_left two_ne_zero
        exact Or.inl ⟨by simp [hx, hs0], hy⟩
      · exact Or.inr ⟨hx, by simp [hy, hc0]⟩
    · exact Or.inr ⟨hx, hy⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (by rw [hx, neg_sq] at hxy; linarith : y ^ 2 = c ^ 2) with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · have h2sc : 2 * s * c = 0 := by rw [hx, hy] at horth; linarith
      rcases mul_eq_zero.mp h2sc with h2s | hc0
      · have hs0 : s = 0 := (mul_eq_zero.mp h2s).resolve_left two_ne_zero
        exact Or.inr ⟨by simp [hx, hs0], hy⟩
      · exact Or.inl ⟨hx, by simp [hy, hc0]⟩

/-- Classification of isometries of `HypPlane` fixing `hypNorthPole`: every
`T : HypPlane ≃ᵢ HypPlane` with `T hypNorthPole = hypNorthPole` is either `hypRotate θ` or
`hypReflect θ`. -/
theorem isometry_fixing_northPole_eq_rotate_or_reflect {T : HypPlane ≃ᵢ HypPlane}
    (hT : T hypNorthPole = hypNorthPole) :
    (∃ θ : ℝ, T = hypRotate θ) ∨ (∃ θ : ℝ, T = hypReflect θ) := by
  obtain ⟨L, hL_form, hL_T⟩ := isometry_eq_lorentzLinear T
  have h10 : L (1, 0) = (1, 0) := by rw [← val_hypNorthPole, ← hL_T hypNorthPole, hT]
  let w₁ : LorentzSpace := L (0, !₂[1, 0]); let w₂ : LorentzSpace := L (0, !₂[0, 1])
  have hw1_fst : w₁.1 = 0 := by
    have h := hL_form (0, !₂[1, 0]) (1, 0); rw [h10, lorentzForm_plane, lorentzForm_plane] at h
    simpa [w₁] using h.symm
  have hw2_fst : w₂.1 = 0 := by
    have h := hL_form (0, !₂[0, 1]) (1, 0); rw [h10, lorentzForm_plane, lorentzForm_plane] at h
    simpa [w₂] using h.symm
  have hw1_sq : w₁.2 0 ^ 2 + w₁.2 1 ^ 2 = 1 := by
    have h := hL_form (0, !₂[1, 0]) (0, !₂[1, 0])
    rw [lorentzForm_plane, lorentzForm_plane, hw1_fst] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero] at h; linarith
  have hw2_sq : w₂.2 0 ^ 2 + w₂.2 1 ^ 2 = 1 := by
    have h := hL_form (0, !₂[0, 1]) (0, !₂[0, 1])
    rw [lorentzForm_plane, lorentzForm_plane, hw2_fst] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero] at h; linarith
  have hw12 : w₁.2 0 * w₂.2 0 + w₁.2 1 * w₂.2 1 = 0 := by
    have h := hL_form (0, !₂[1, 0]) (0, !₂[0, 1])
    rw [lorentzForm_plane, lorentzForm_plane, hw1_fst, hw2_fst] at h; simpa [w₁, w₂] using h
  let c : ℂ := ⟨w₁.2 0, w₁.2 1⟩
  have hc : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, show c.re * c.re + c.im * c.im = 1 from
      by dsimp only [c]; linarith, Real.sqrt_one]
  set θ : ℝ := Complex.arg c
  have hcos : w₁.2 0 = Real.cos θ := by simpa [c, hc, θ] using (Complex.norm_mul_cos_arg c).symm
  have hsin : w₁.2 1 = Real.sin θ := by simpa [c, hc, θ] using (Complex.norm_mul_sin_arg c).symm
  have hL_decomp : ∀ q : LorentzSpace, L q = q.1 • (1, 0) + q.2 0 • w₁ + q.2 1 • w₂ := fun q ↦ by
    have hq : q = q.1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
        q.2 0 • (0, !₂[1, 0]) + q.2 1 • (0, !₂[0, 1]) :=
      lorentzSpace_ext (by simp) (by simp) (by simp)
    conv_lhs => rw [hq]; simp only [map_add, map_smul, h10, w₁, w₂]
  rw [hcos, hsin] at hw12
  rcases ortho_second_col (Real.cos_sq_add_sin_sq θ) hw2_sq hw12 with ⟨hw20, hw21⟩ | ⟨hw20, hw21⟩
  · left; refine ⟨θ, IsometryEquiv.ext fun p ↦ TauCeti.HyperboloidSpace.ext ?_⟩
    rw [hL_T p, hL_decomp p.toHyperboloid.1, val_hypRotate]
    refine lorentzSpace_ext (by simp [hw1_fst, hw2_fst]) ?_ ?_
    · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, mul_zero, zero_add, hcos, hw20, Matrix.cons_val_zero]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, mul_zero, zero_add, hsin, hw21, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  · right; refine ⟨θ / 2, IsometryEquiv.ext fun p ↦ TauCeti.HyperboloidSpace.ext ?_⟩
    rw [hL_T p, hL_decomp p.toHyperboloid.1, val_hypReflect]
    refine lorentzSpace_ext (by simp [hw1_fst, hw2_fst]) ?_ ?_
    · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, mul_zero, zero_add, hcos, hw20, Matrix.cons_val_zero]
      rw [show 2 * (θ / 2) = θ by ring]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul, mul_zero, zero_add, hsin, hw21, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show 2 * (θ / 2) = θ by ring]; ring

/-- Any isometry `T : HypPlane ≃ᵢ HypPlane` fixing `hypNorthPole` preserves distance to
`hypNorthPole`, curve speed `hypSpeed`, and the energy functional `hypEnergy`. -/
theorem isometry_fixing_northPole_preserves_energy {T : HypPlane ≃ᵢ HypPlane}
    (hT : T hypNorthPole = hypNorthPole) (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    (∀ p : HypPlane, dist (T p) hypNorthPole = dist p hypNorthPole) ∧
      (∀ t : ℝ, hypSpeed (T ∘ γ) t = hypSpeed γ t) ∧
      hypEnergy α (T ∘ γ) a b = hypEnergy α γ a b := by
  have hdist : ∀ p : HypPlane, dist (T p) hypNorthPole = dist p hypNorthPole := fun p ↦ by
    conv_lhs => rw [← hT, T.dist_eq]
  obtain ⟨L, hL_form, hL_T⟩ := isometry_eq_lorentzLinear T
  have hspeed : ∀ t : ℝ, hypSpeed (T ∘ γ) t = hypSpeed γ t := fun t ↦ by
    have hcomp : (fun s ↦ (T (γ s)).toHyperboloid.1) =
        (L : LorentzSpace →L[ℝ] LorentzSpace) ∘ fun s ↦ (γ s).toHyperboloid.1 :=
      funext fun s ↦ hL_T (γ s)
    rw [hypSpeed_def, hypSpeed_def]
    change Real.sqrt (TauCeti.lorentzForm (deriv (fun s ↦ (T (γ s)).toHyperboloid.1) t)
      (deriv (fun s ↦ (T (γ s)).toHyperboloid.1) t)) = _
    rw [hcomp]
    by_cases hd : DifferentiableAt ℝ (fun s ↦ (γ s).toHyperboloid.1) t
    · rw [((L : LorentzSpace →L[ℝ] LorentzSpace).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv]
      exact congrArg Real.sqrt (hL_form _ _)
    · have hnd : ¬ DifferentiableAt ℝ
          ((L : LorentzSpace →L[ℝ] LorentzSpace) ∘ fun s ↦ (γ s).toHyperboloid.1) t := fun h ↦ by
        have h' := (L.symm : LorentzSpace →L[ℝ] LorentzSpace).hasFDerivAt.comp_hasDerivAt t
          h.hasDerivAt
        rw [show ((L.symm : LorentzSpace →L[ℝ] LorentzSpace) ∘
          (L : LorentzSpace →L[ℝ] LorentzSpace) ∘ fun s ↦ (γ s).toHyperboloid.1) =
          fun s ↦ (γ s).toHyperboloid.1 from funext fun s ↦ L.symm_apply_apply _] at h'
        exact hd h'.differentiableAt
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
  refine ⟨hdist, hspeed, ?_⟩
  rw [hypEnergy_def, hypEnergy_def]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [Function.comp_apply, hdist, hspeed]

private lemma comp_lorentzLinear_contDiffAt_iff (L : LorentzSpace ≃L[ℝ] LorentzSpace)
    {γ₁ γ₂ : ℝ → HypPlane} (hL : ∀ p, (γ₁ p).toHyperboloid.1 = L (γ₂ p).toHyperboloid.1) (t : ℝ) :
    ContDiffAt ℝ 2 (fun s ↦ (γ₁ s).toHyperboloid.1) t ↔
      ContDiffAt ℝ 2 (fun s ↦ (γ₂ s).toHyperboloid.1) t := by
  constructor
  · intro h
    have h' := ((L.symm : LorentzSpace →L[ℝ] LorentzSpace).contDiff.contDiffAt (n := 2)).comp t h
    have heq : (⇑(L.symm : LorentzSpace →L[ℝ] LorentzSpace) ∘
        fun s ↦ (γ₁ s).toHyperboloid.1) = fun s ↦ (γ₂ s).toHyperboloid.1 :=
      funext fun s ↦ by dsimp; rw [hL s]; exact L.symm_apply_apply _
    rwa [heq] at h'
  · intro h
    have h' := ((L : LorentzSpace →L[ℝ] LorentzSpace).contDiff.contDiffAt (n := 2)).comp t h
    have heq : (⇑(L : LorentzSpace →L[ℝ] LorentzSpace) ∘
        fun s ↦ (γ₂ s).toHyperboloid.1) = fun s ↦ (γ₁ s).toHyperboloid.1 :=
      funext fun s ↦ (hL s).symm
    rwa [heq] at h'

private lemma isometry_fixing_northPole_imp_stationaryOn {T : HypPlane ≃ᵢ HypPlane}
    (hT : T hypNorthPole = hypNorthPole) {α a b : ℝ} {γ : ℝ → HypPlane}
    (hstat : IsHyperbolicStationaryOn α γ a b) :
    IsHyperbolicStationaryOn α (T ∘ γ) a b := by
  obtain ⟨hab, hN, hγ, hreg, hvar⟩ := hstat
  obtain ⟨hdist, hspeed, _⟩ := isometry_fixing_northPole_preserves_energy hT α γ a b
  obtain ⟨L, -, hL_T⟩ := isometry_eq_lorentzLinear T
  have hL_symm : ∀ p : HypPlane, (T.symm p).toHyperboloid.1 = L.symm p.toHyperboloid.1 := fun p ↦ by
    apply L.injective; rw [L.apply_symm_apply, ← hL_T, T.apply_symm_apply]
  refine ⟨hab, fun t ht ↦ by rw [← dist_pos, Function.comp_apply, hdist, dist_pos]; exact hN t ht,
    fun t ht ↦ (comp_lorentzLinear_contDiffAt_iff L (fun s ↦ hL_T (γ s)) t).mpr (hγ t ht),
    fun t ht ↦ by rw [hspeed t]; exact hreg t ht, fun Γ hΓ hΓ0 hΓa hΓb ↦ ?_⟩
  let Γ' : ℝ → ℝ → HypPlane := fun ε t ↦ T.symm (Γ ε t)
  have hΓ'_c2 : ∀ t ∈ Set.Icc a b,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Γ' p.1 p.2).toHyperboloid.1) (0, t) := fun t ht ↦ by
    have h' := ((L.symm : LorentzSpace →L[ℝ] LorentzSpace).contDiff.contDiffAt (n := 2)).comp
      (0, t) (hΓ t ht)
    rwa [show (⇑(L.symm : LorentzSpace →L[ℝ] LorentzSpace) ∘
        fun p : ℝ × ℝ ↦ (Γ p.1 p.2).toHyperboloid.1) =
        fun p : ℝ × ℝ ↦ (Γ' p.1 p.2).toHyperboloid.1 from
      funext fun p ↦ (hL_symm (Γ p.1 p.2)).symm] at h'
  have hderiv := hvar Γ' hΓ'_c2
    (fun t ht ↦ by simp [Γ', hΓ0 t ht])
    (fun ε ↦ by simp [Γ', hΓa ε])
    (fun ε ↦ by simp [Γ', hΓb ε])
  refine hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  have hcomp : Γ ε = T ∘ Γ' ε := funext fun t ↦ by simp [Γ']
  dsimp only
  rw [hcomp, (isometry_fixing_northPole_preserves_energy hT α (Γ' ε) a b).2.2]

/-- Any isometry `T : HypPlane ≃ᵢ HypPlane` fixing `hypNorthPole` preserves
`IsHyperbolicStationaryOn`. -/
theorem isometry_fixing_northPole_preserves_stationaryOn {T : HypPlane ≃ᵢ HypPlane}
    (hT : T hypNorthPole = hypNorthPole) (α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    IsHyperbolicStationaryOn α (T ∘ γ) a b ↔ IsHyperbolicStationaryOn α γ a b := by
  have hTsymm : T.symm hypNorthPole = hypNorthPole := by
    apply T.injective; rw [T.apply_symm_apply, hT]
  refine ⟨fun h ↦ ?_, isometry_fixing_northPole_imp_stationaryOn hT⟩
  have h' := isometry_fixing_northPole_imp_stationaryOn hTsymm h
  rwa [show T.symm ∘ (T ∘ γ) = γ from funext fun t ↦ T.symm_apply_apply (γ t)] at h'

/-- Any isometry `T : HypPlane ≃ᵢ HypPlane` fixing `hypNorthPole` preserves
`IsHyperbolicStationary`. -/
theorem isometry_fixing_northPole_preserves_stationary {T : HypPlane ≃ᵢ HypPlane}
    (hT : T hypNorthPole = hypNorthPole) (α : ℝ) (γ : ℝ → HypPlane) (I : Set ℝ) :
    IsHyperbolicStationary α (T ∘ γ) I ↔ IsHyperbolicStationary α γ I := by
  obtain ⟨hdist, hspeed, _⟩ := isometry_fixing_northPole_preserves_energy hT α γ 0 1
  obtain ⟨L, -, hL_T⟩ := isometry_eq_lorentzLinear T
  have hN : (∀ t ∈ I, (T ∘ γ) t ≠ hypNorthPole) ↔ (∀ t ∈ I, γ t ≠ hypNorthPole) :=
    forall₂_congr fun t _ ↦ by rw [← dist_pos, ← dist_pos, Function.comp_apply, hdist]
  have hC2 : (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ ((T ∘ γ) s).toHyperboloid.1) t) ↔
      (∀ t ∈ I, ContDiffAt ℝ 2 (fun s ↦ (γ s).toHyperboloid.1) t) :=
    forall₂_congr fun t _ ↦ comp_lorentzLinear_contDiffAt_iff L (fun s ↦ hL_T (γ s)) t
  rw [isHyperbolicStationary_def, isHyperbolicStationary_def]
  simp only [hN, hC2, hspeed, isometry_fixing_northPole_preserves_stationaryOn hT]

/-- `hypRotate θ` preserves distance to `hypNorthPole`, `hypSpeed`, and `hypEnergy`. -/
theorem hypRotate_preserves_energy (θ α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    (∀ p : HypPlane, dist (hypRotate θ p) hypNorthPole = dist p hypNorthPole) ∧
      (∀ t : ℝ, hypSpeed (hypRotate θ ∘ γ) t = hypSpeed γ t) ∧
      hypEnergy α (hypRotate θ ∘ γ) a b = hypEnergy α γ a b :=
  isometry_fixing_northPole_preserves_energy (hypRotate_northPole θ) α γ a b

/-- `hypRotate θ` preserves `IsHyperbolicStationaryOn`. -/
theorem hypRotate_preserves_stationaryOn (θ α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    IsHyperbolicStationaryOn α (hypRotate θ ∘ γ) a b ↔ IsHyperbolicStationaryOn α γ a b :=
  isometry_fixing_northPole_preserves_stationaryOn (hypRotate_northPole θ) α γ a b

/-- `hypRotate θ` preserves `IsHyperbolicStationary`. -/
theorem hypRotate_preserves_stationary (θ α : ℝ) (γ : ℝ → HypPlane) (I : Set ℝ) :
    IsHyperbolicStationary α (hypRotate θ ∘ γ) I ↔ IsHyperbolicStationary α γ I :=
  isometry_fixing_northPole_preserves_stationary (hypRotate_northPole θ) α γ I

/-- `hypReflect θ` preserves distance to `hypNorthPole`, `hypSpeed`, and `hypEnergy`. -/
theorem hypReflect_preserves_energy (θ α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    (∀ p : HypPlane, dist (hypReflect θ p) hypNorthPole = dist p hypNorthPole) ∧
      (∀ t : ℝ, hypSpeed (hypReflect θ ∘ γ) t = hypSpeed γ t) ∧
      hypEnergy α (hypReflect θ ∘ γ) a b = hypEnergy α γ a b :=
  isometry_fixing_northPole_preserves_energy (hypReflect_northPole θ) α γ a b

/-- `hypReflect θ` preserves `IsHyperbolicStationaryOn`. -/
theorem hypReflect_preserves_stationaryOn (θ α : ℝ) (γ : ℝ → HypPlane) (a b : ℝ) :
    IsHyperbolicStationaryOn α (hypReflect θ ∘ γ) a b ↔ IsHyperbolicStationaryOn α γ a b :=
  isometry_fixing_northPole_preserves_stationaryOn (hypReflect_northPole θ) α γ a b

/-- `hypReflect θ` preserves `IsHyperbolicStationary`. -/
theorem hypReflect_preserves_stationary (θ α : ℝ) (γ : ℝ → HypPlane) (I : Set ℝ) :
    IsHyperbolicStationary α (hypReflect θ ∘ γ) I ↔ IsHyperbolicStationary α γ I :=
  isometry_fixing_northPole_preserves_stationary (hypReflect_northPole θ) α γ I

end Papers.arxiv_2510_00544
