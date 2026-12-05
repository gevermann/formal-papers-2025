module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import PaperLib.Probability.Cdf.Basic
public import Papers.arxiv_2509_05039.CharacteristicError

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv

/-!
# Positivity Breakdown and Burgers Shock Failure

Formalization of the inviscid positivity breakdown results of Section 3 (,
lines 299–358) of Qian Huang and Christian Rohde, *Numerical approximations to statistical
conservation laws for scalar hyperbolic equations* (`arXiv:2509.05039`,
`SPP_scalar.tex`). The stochastic Fokker–Planck positivity
breakdown (, lines 359–366) lives in `StochasticPositivityBreakdown.lean`, and
characteristic realizability criteria (, lines 368–435) live in
`CharacteristicRealizability.lean`.

## Main declarations

* Inviscid breakdown (`thm:nonpos`, `cor:nonpos`):
  `inviscidCharCDF`, `IsInviscidTransportOn`, `isInviscidTransportOn_inviscidCharCDF`,
  `eq_inviscidCharCDF_of_isInviscidTransportOn`, `invCharCDF1D`,
  `isScalarCDFTransportOn_invCharCDF1D`, `eq_invCharCDF1D_of_isScalarCDFTransportOn`,
  `thm_nonpos_euclid`, `thm_nonpos_1D`, `cor_nonpos`, `cor_nonpos_convex_neg_branch_vacuous`,
  `cor_nonpos_nonconvex_neg_branch_active`.
* Burgers shock breakdown (`ex:nonpos`, `eq:G1`, `eq:FS0_case1`): `gaussianSineInitCDF`,
  `isCdf_gaussianSineInitCDF`, `FS0Case1`, `fS0Case1`, `hasDerivAt_FS0Case1`,
  `isScalarCDFTransportOn_FS0Case1`, `fS0Case1_nonneg_of_le_one`, `fS0Case1_neg_of_one_lt`,
  `laxOleinikCanonicalSol_burgersFlux_eq`, `laxOleinikCanonicalSol_sin_add_const_galilean`,
  `ex_nonpos_burgers_shock_breakdown`.

## Source correspondence & notes

* `SPP_scalar.tex`, Section 3 (, lines 299–358).
* Note on `cor:nonpos` (`line 324`): the source states convexity of $g$ alongside
  $g''(v) \neq 0$ and splits into $g'' > 0$ and $g'' < 0$ branches; formalized without convexity
  together with the convex-vacuity witness `cor_nonpos_convex_neg_branch_vacuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory TauCeti.PDE
open scoped Topology ContDiff

/-! ### 0. Shared Calculus & Interval-Integral Helpers -/

private lemma contDiff_one_deriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by simpa only [one_add_one_eq_two] using
    (hg : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g))).2.2

private lemma diff_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) : Differentiable ℝ (deriv g) :=
  (contDiff_one_deriv' hg).differentiable (by simp)

private lemma cont_deriv2 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : Continuous (deriv (deriv g)) :=
  (contDiff_one_deriv' hg).continuous_deriv le_rfl

private lemma eq_of_hasDerivAt_zero {φ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn φ (Icc 0 t)) (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt φ 0 τ) :
    φ t = φ 0 := by
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht hcont hderiv
  have hz : (φ t - φ 0) / (t - 0) = 0 := hs.symm
  rw [div_eq_zero_iff] at hz; linarith [hz.resolve_right (sub_ne_zero.mpr ht.ne')]

private lemma hasDerivAt_int_right {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in a..r, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private lemma hasDerivAt_int_left {f : ℝ → ℝ} (hf : Continuous f) (t b : ℝ) :
    HasDerivAt (fun r ↦ ∫ s in r..b, f s) (-f t) t :=
  intervalIntegral.integral_hasDerivAt_left
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private lemma hasDerivAt_int_left_on {f : ℝ → ℝ} {t τ : ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hτ : τ ∈ Ioo 0 t) : HasDerivAt (fun r ↦ ∫ s in r..t, f s) (-f τ) τ :=
  intervalIntegral.integral_hasDerivAt_left
    ((hf.mono (uIcc_of_le hτ.2.le ▸ Icc_subset_Icc_left hτ.1.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
    ((hf.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hτ.1 hτ.2))

private lemma hasDerivAt_int_right_on {f : ℝ → ℝ} {t τ : ℝ} (hf : ContinuousOn f (Icc 0 t))
    (hτ : τ ∈ Ioo 0 t) : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, f s) (f τ) τ :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (uIcc_of_le hτ.1.le ▸ Icc_subset_Icc_right hτ.2.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
    ((hf.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hτ.1 hτ.2))

private lemma hasDerivAt_int_deriv_param {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {f : ℝ → ℝ}
    (hf : Continuous f) (t w : ℝ) :
    HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..t, deriv g (z + f s))
      (∫ s in (0 : ℝ)..t, deriv (deriv g) (w + f s)) w := by
  have hg'_c : Continuous (deriv g) := (contDiff_one_deriv' hg).continuous
  obtain ⟨_, _, hmax⟩ := (isCompact_Icc (a := min (0 : ℝ) t) (b := max (0 : ℝ) t)).prod
    (isCompact_Icc (a := w - 1) (b := w + 1)) |>.exists_isMaxOn
    ⟨(0, w), ⟨min_le_left _ _, le_max_left _ _⟩, ⟨by linarith, by linarith⟩⟩
    ((cont_deriv2 hg).comp (continuous_snd.add (hf.comp continuous_fst))).norm.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith : w - 1 < w) (by linarith : w < w + 1))
    (Eventually.of_forall fun _ ↦ (hg'_c.comp (continuous_const.add hf)).aestronglyMeasurable)
    ((hg'_c.comp (continuous_const.add hf)).intervalIntegrable _ _)
    ((cont_deriv2 hg).comp (continuous_const.add hf)).aestronglyMeasurable
    (Eventually.of_forall fun s hs z hz ↦ hmax (a := (s, z))
      ⟨uIoc_subset_uIcc hs, ⟨hz.1.le, hz.2.le⟩⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ z _ ↦ by
      simpa [Function.comp_def] using
        (((contDiff_one_deriv' hg).differentiable (by simp) _).hasDerivAt).comp z
          ((hasDerivAt_id z).add_const (f s)))).2

private lemma deriv_nonneg_iff_mono {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∀ v, 0 ≤ deriv f v) ↔ Monotone f :=
  ⟨monotone_of_deriv_nonneg hf, fun hm v ↦ ge_of_tendsto ((hf v).hasDerivAt.tendsto_slope
    |>.mono_left (nhdsWithin_mono v fun _ (h : _ ∈ Ioi v) ↦ h.ne')) (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ∈ Ioi v)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hm hw.le)) (sub_pos.mpr hw).le)⟩

/-! ### 1. Inviscid Monotonicity Breakdown (`thm:nonpos` & `cor:nonpos`) -/

section InviscidNonpos

/-- Explicit $d$-D inviscid characteristic solution $F_{S0}(t, x, v) = G(x - t g'(v), v)$
of . -/
@[expose] def inviscidCharCDF {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    ℝ :=
  G (x - t • deriv g v, v)

@[simp, grind =]
lemma inviscidCharCDF_apply {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    inviscidCharCDF g G t x v = G (x - t • deriv g v, v) := rfl

/-- Classical solution predicate for  on $[0, T] \times \mathbb{R}^d
\times \mathbb{R}$. -/
@[expose] def IsInviscidTransportOn {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (T : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ x v, F 0 x v = G (x, v)) ∧
    ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x v,
      DifferentiableAt ℝ (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F q.1 q.2.1 q.2.2)
        (t, (x, v)) ∧
      deriv (fun u ↦ F u x v) t + fderiv ℝ (fun y ↦ F t y v) x (deriv g v) = 0

private lemma fderiv_prod_fst_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {x : X} {v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) (u : X) :
    fderiv ℝ G (x, v) (u, 0) = fderiv ℝ (fun y ↦ G (y, v)) x u := by
  have hmap : DifferentiableAt ℝ (fun y : X ↦ (y, v)) x :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) v)
  have hx := hG.comp x hmap
  have hd : HasFDerivAt (fun y : X ↦ (y, v)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  simpa [Function.comp_def] using
    congrArg (fun L : X →L[ℝ] ℝ ↦ L u) ((hG.hasFDerivAt.comp x hd).unique hx.hasFDerivAt)

private lemma fderiv_prod_fst_one {G : ℝ × ℝ → ℝ} {x v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (1, 0) = deriv (fun y ↦ G (y, v)) x := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x v))).deriv).symm

private lemma fderiv_prod_snd_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {x : X} {v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (0, 1) = deriv (fun w ↦ G (x, w)) v := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt v
    (HasDerivAt.prodMk (hasDerivAt_const v x) (hasDerivAt_id v))).deriv).symm

private lemma fderiv3_dt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ → ℝ} {t : ℝ} {x : X} {v : ℝ}
    (hF : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v))) :
    fderiv ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) (1, (0, 0)) =
      deriv (fun u ↦ F u x v) t :=
  (hF.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (x, v)))).deriv.symm

private lemma fderiv3_dx {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ → X → ℝ → ℝ} {t : ℝ} {x : X} {v : ℝ}
    (hF : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v))) (u : X) :
    fderiv ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) (0, (u, 0)) =
      fderiv ℝ (fun y ↦ F t y v) x u := by
  have hd : HasFDerivAt (fun y : X ↦ (t, (y, v)))
      ((ContinuousLinearMap.inr ℝ ℝ (X × ℝ)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) v x))).congr_fderiv
      (by ext w <;> rfl)
  have hcomp := hF.hasFDerivAt.comp x hd
  simpa [Function.comp_def] using
    congrArg (fun L : X →L[ℝ] ℝ ↦ L u) (hcomp.unique hcomp.differentiableAt.hasFDerivAt)

private lemma inviscid_backwards_unique {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {T : ℝ} {F : ℝ → X → ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 T) (x : X) (v : ℝ)
    (vx : X) (h0 : F 0 (x - t • vx) v = G (x - t • vx, v))
    (hcont : ContinuousOn (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (Icc 0 T ×ˢ univ))
    (hpde : ∀ τ ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, (x - (t - τ) • vx, v)) ∧
      deriv (fun u ↦ F u (x - (t - τ) • vx) v) τ +
        fderiv ℝ (fun y ↦ F τ y v) (x - (t - τ) • vx) vx = 0) :
    F t x v = G (x - t • vx, v) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using h0
  let γ : ℝ → X := fun τ ↦ x - (t - τ) • vx; let φ : ℝ → ℝ := fun τ ↦ F τ (γ τ) v
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    hcont.comp (continuousOn_id.prodMk ((by fun_prop : Continuous γ).continuousOn.prodMk
      continuousOn_const)) fun τ hτ ↦ ⟨⟨hτ.1, hτ.2.trans ht.2⟩, mem_univ _⟩
  have hφ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt φ 0 τ := fun τ hτ ↦ by
    obtain ⟨hdiff, hp⟩ := hpde τ ⟨hτ.1, hτ.2.trans_le ht.2⟩
    have hγ_d : HasDerivAt γ vx τ :=
      ((hasDerivAt_const τ x).sub (((hasDerivAt_const τ t).sub
        (hasDerivAt_id τ)).smul_const vx)).congr_deriv (by simp)
    have hvec : ((1 : ℝ), (vx, (0 : ℝ))) = (1, (0, 0)) + (0, (vx, 0)) := by ext <;> simp
    refine (hdiff.hasFDerivAt.comp_hasDerivAt τ
      (HasDerivAt.prodMk (hasDerivAt_id τ)
        (HasDerivAt.prodMk hγ_d (hasDerivAt_const τ v)))).congr_deriv ?_
    rw [hvec, map_add, fderiv3_dt hdiff, fderiv3_dx hdiff vx, hp]
  simpa [φ, γ, h0] using eq_of_hasDerivAt_zero ht_pos hφ_cont hφ_deriv

/-- `inviscidCharCDF g G` satisfies `IsInviscidTransportOn g G T`. -/
theorem isInviscidTransportOn_inviscidCharCDF {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (T : ℝ)
    (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G) :
    IsInviscidTransportOn g G T (inviscidCharCDF g G) := by
  have hF : Differentiable ℝ
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ inviscidCharCDF g G q.1 q.2.1 q.2.2) :=
    fun q ↦ (hG _).comp q (DifferentiableAt.prodMk
      ((differentiableAt_fst.comp q differentiableAt_snd).sub
        (differentiableAt_fst.smul (((diff_deriv hg) _).comp q
          (differentiableAt_snd.comp q differentiableAt_snd))))
      (differentiableAt_snd.comp q differentiableAt_snd))
  refine ⟨fun x v ↦ by simp, hF.continuous.continuousOn, fun t _ x v ↦ ⟨hF _, ?_⟩⟩
  let p₀ : EuclideanSpace ℝ (Fin d) × ℝ := (x - t • deriv g v, v)
  have hdt : deriv (fun u ↦ inviscidCharCDF g G u x v) t =
      fderiv ℝ G p₀ (0 - (1 : ℝ) • deriv g v, 0) :=
    ((hG p₀).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const (deriv g v)))
      (hasDerivAt_const t v))).deriv
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - t • deriv g v, v))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
    (((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (t • deriv g v) x)).prodMk
      (hasFDerivAt_const v x)).congr_fderiv (by ext w <;> simp)
  have hdx' : fderiv ℝ (fun y ↦ inviscidCharCDF g G t y v) x =
      (fderiv ℝ G p₀).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :=
    ((hG p₀).hasFDerivAt.comp x hlin).fderiv
  have heq : (0 - (1 : ℝ) • deriv g v, (0 : ℝ)) =
      -(ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ (deriv g v)) := by ext <;> simp
  rw [hdt, hdx', ContinuousLinearMap.comp_apply, heq, map_neg, neg_add_cancel]

/-- Uniqueness for `IsInviscidTransportOn`. -/
theorem eq_inviscidCharCDF_of_isInviscidTransportOn {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {T : ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hF : IsInviscidTransportOn g G T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    F t x v = inviscidCharCDF g G t x v :=
  inviscid_backwards_unique ht x v (deriv g v) (hF.1 _ v) hF.2.1 fun τ hτ ↦ hF.2.2 τ hτ _ v

/-- Explicit 1D inviscid characteristic solution $F_{S0}(t, x, v) = G(x - t g'(v), v)$. -/
@[expose] def invCharCDF1D (g : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (t x v : ℝ) : ℝ :=
  G (x - t * deriv g v, v)

@[simp, grind =]
lemma invCharCDF1D_apply (g : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (t x v : ℝ) :
    invCharCDF1D g G t x v = G (x - t * deriv g v, v) := rfl

/-- `invCharCDF1D g G` solves `IsScalarCDFTransportOn g (fun _ _ ↦ 0) G T`. -/
theorem isScalarCDFTransportOn_invCharCDF1D {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ} (T : ℝ)
    (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G) :
    IsScalarCDFTransportOn g (fun _ _ ↦ 0) G T (invCharCDF1D g G) := by
  have hF : Differentiable ℝ (fun q : ℝ × (ℝ × ℝ) ↦ invCharCDF1D g G q.1 q.2.1 q.2.2) :=
    fun q ↦ (hG _).comp q (DifferentiableAt.prodMk
      ((differentiableAt_fst.comp q differentiableAt_snd).sub
        (differentiableAt_fst.mul (((diff_deriv hg) _).comp q
          (differentiableAt_snd.comp q differentiableAt_snd))))
      (differentiableAt_snd.comp q differentiableAt_snd))
  refine ⟨fun x v ↦ by simp, hF.continuous.continuousOn, fun t _ x v ↦ ⟨hF _, ?_⟩⟩
  let p₀ : ℝ × ℝ := (x - t * deriv g v, v)
  have hdt : deriv (fun u ↦ invCharCDF1D g G u x v) t =
      fderiv ℝ G p₀ (0 - 1 * deriv g v, 0) :=
    ((hG p₀).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk
      ((hasDerivAt_const t x).sub ((hasDerivAt_id t).mul_const (deriv g v)))
      (hasDerivAt_const t v))).deriv
  have hdx : deriv (fun y ↦ invCharCDF1D g G t y v) x = fderiv ℝ G p₀ (1, 0) :=
    ((hG p₀).hasFDerivAt.comp_hasDerivAt x (HasDerivAt.prodMk
      ((hasDerivAt_id x).sub_const (t * deriv g v)) (hasDerivAt_const x v))).deriv
  rw [hdt, hdx, zero_mul, add_zero, show (0 - 1 * deriv g v, (0 : ℝ)) =
    -(deriv g v • ((1 : ℝ), (0 : ℝ))) by ext <;> simp, map_neg, map_smul, smul_eq_mul,
    neg_add_cancel]

/-- Uniqueness for 1D inviscid solutions of `IsScalarCDFTransportOn g (fun _ _ ↦ 0) G T`. -/
theorem eq_invCharCDF1D_of_isScalarCDFTransportOn {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ} {T : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} (hF : IsScalarCDFTransportOn g (fun _ _ ↦ 0) G T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    F t x v = invCharCDF1D g G t x v := by
  refine inviscid_backwards_unique ht x v (deriv g v) (hF.1 _ v) hF.2.1 fun τ hτ ↦ ?_
  obtain ⟨hdiff, hpde⟩ := hF.2.2 τ hτ (x - (t - τ) * deriv g v) v
  have hmap : DifferentiableAt ℝ (fun y : ℝ ↦ (τ, (y, v))) (x - (t - τ) * deriv g v) :=
    (differentiableAt_const (𝕜 := ℝ) τ).prodMk
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) v))
  have hdx : DifferentiableAt ℝ (fun y ↦ F τ y v) (x - (t - τ) * deriv g v) :=
    DifferentiableAt.comp (g := fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2)
      (x - (t - τ) * deriv g v) hdiff hmap
  have hfd : fderiv ℝ (fun y ↦ F τ y v) (x - (t - τ) * deriv g v) (deriv g v) =
      deriv g v * deriv (fun y ↦ F τ y v) (x - (t - τ) * deriv g v) := by
    simp [smul_eq_mul]
  simp only [smul_eq_mul, zero_mul, add_zero] at hpde ⊢
  exact ⟨hdiff, by rwa [hfd]⟩

/-- Velocity derivative of `inviscidCharCDF g G`. -/
theorem hasDerivAt_inviscidCharCDF_vel {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    HasDerivAt (fun w ↦ inviscidCharCDF g G t x w)
      (-t * fderiv ℝ (fun y ↦ G (y, v)) (x - t • deriv g v) (deriv (deriv g) v) +
        deriv (fun w ↦ G (x - t • deriv g v, w)) v) v := by
  have hg_d : HasDerivAt (fun w ↦ x - t • deriv g w) (-(t • deriv (deriv g) v)) v :=
    ((hasDerivAt_const v x).sub ((diff_deriv hg v).hasDerivAt.const_smul t)).congr_deriv (by simp)
  have hvec : (-(t • deriv (deriv g) v), (1 : ℝ)) =
      (-t) • (deriv (deriv g) v, (0 : ℝ)) + ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ)) := by
    ext <;> simp
  refine ((hG (x - t • deriv g v, v)).hasFDerivAt.comp_hasDerivAt
    (f := fun w ↦ (x - t • deriv g w, w)) v
    (HasDerivAt.prodMk hg_d (hasDerivAt_id v))).congr_deriv ?_
  rw [hvec, map_add, map_smul, smul_eq_mul, fderiv_prod_fst_apply (hG (x - t • deriv g v, v)),
    fderiv_prod_snd_one (hG (x - t • deriv g v, v))]

/-- Velocity derivative of 1D `invCharCDF1D g G`. -/
theorem hasDerivAt_invCharCDF1D_vel {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G) (t x v : ℝ) :
    HasDerivAt (fun w ↦ invCharCDF1D g G t x w)
      (-t * deriv (deriv g) v * deriv (fun y ↦ G (y, v)) (x - t * deriv g v) +
        deriv (fun w ↦ G (x - t * deriv g v, w)) v) v := by
  have hg_d : HasDerivAt (fun w ↦ x - t * deriv g w) (-(t * deriv (deriv g) v)) v :=
    ((hasDerivAt_const v x).sub ((diff_deriv hg v).hasDerivAt.const_mul t)).congr_deriv (by ring)
  have hvec : (-(t * deriv (deriv g) v), (1 : ℝ)) =
      (-t * deriv (deriv g) v) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  refine ((hG (x - t * deriv g v, v)).hasFDerivAt.comp_hasDerivAt
    (f := fun w ↦ (x - t * deriv g w, w)) v
    (HasDerivAt.prodMk hg_d (hasDerivAt_id v))).congr_deriv ?_
  rw [hvec, map_add, map_smul, smul_eq_mul, fderiv_prod_fst_one (hG (x - t * deriv g v, v)),
    fderiv_prod_snd_one (hG (x - t * deriv g v, v))]

private lemma thm_nonpos_core {X : Type*} [AddGroup X] [SMul ℝ X] {F : ℝ → X → ℝ → ℝ}
    {D Gv : X → ℝ → ℝ} {vel : ℝ → X}
    (hF_diff : ∀ t x, Differentiable ℝ (fun w ↦ F t x w))
    (hF_dv : ∀ t x v, deriv (fun w ↦ F t x w) v = -t * D (x - t • vel v) v + Gv (x - t • vel v) v)
    (hGv : ∀ x v, 0 ≤ Gv x v) :
    ((∀ t ≥ 0, ∀ x v, 0 ≤ deriv (fun w ↦ F t x w) v) ↔
      (∀ t ≥ 0, ∀ x, Monotone (F t x))) ∧
      ((∀ t ≥ 0, ∀ x, Monotone (F t x)) ↔ (∀ x v, D x v ≤ 0)) := by
  have hm_iff : (∀ t ≥ 0, ∀ x v, 0 ≤ deriv (fun w ↦ F t x w) v) ↔
      (∀ t ≥ 0, ∀ x, Monotone (F t x)) :=
    ⟨fun h t ht x ↦ (deriv_nonneg_iff_mono (hF_diff t x)).mp (h t ht x),
     fun hm t ht x ↦ (deriv_nonneg_iff_mono (hF_diff t x)).mpr (hm t ht x)⟩
  refine ⟨hm_iff, ⟨fun hm x₀ v₀ ↦ ?_, fun hle ↦ hm_iff.mp fun t ht x v ↦ ?_⟩⟩
  · by_contra hpos; push Not at hpos
    let t := Gv x₀ v₀ / D x₀ v₀ + 1
    have ht : 0 < t := add_pos_of_nonneg_of_pos (div_nonneg (hGv x₀ v₀) hpos.le) zero_lt_one
    have hd := hF_dv t (x₀ + t • vel v₀) v₀
    rw [add_sub_cancel_right, neg_mul, show t * D x₀ v₀ = Gv x₀ v₀ + D x₀ v₀ by
      dsimp [t]; rw [add_mul, div_mul_cancel₀ _ hpos.ne']; ring] at hd
    exact (not_lt.mpr (hm_iff.mpr hm t ht.le _ v₀)) (by linarith)
  · rw [hF_dv t x v]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hle (x - t • vel v) v), hGv (x - t • vel v) v]

/-- **Theorem (, $d$-dimensional)**: for $g \in C^2$ and $G \in C^1$ with
$\partial_v G \ge 0$, $\partial_v F_{S0} \ge 0$ everywhere for $t \ge 0$ iff $F_{S0}(t, x, \cdot)$
is monotone for all $t \ge 0, x$, and monotonicity holds for all $t \ge 0, x$ iff
$g''(v) \cdot \nabla_x G \le 0$. -/
theorem thm_nonpos_euclid {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G)
    (hGv : ∀ x v, 0 ≤ deriv (fun w ↦ G (x, w)) v) :
    ((∀ t ≥ 0, ∀ x v, 0 ≤ deriv (fun w ↦ inviscidCharCDF g G t x w) v) ↔
      (∀ t ≥ 0, ∀ x, Monotone (inviscidCharCDF g G t x))) ∧
      ((∀ t ≥ 0, ∀ x, Monotone (inviscidCharCDF g G t x)) ↔
        (∀ x v, fderiv ℝ (fun y ↦ G (y, v)) x (deriv (deriv g) v) ≤ 0)) :=
  thm_nonpos_core (fun t x w ↦ (hasDerivAt_inviscidCharCDF_vel hg hG t x w).differentiableAt)
    (fun t x v ↦ (hasDerivAt_inviscidCharCDF_vel hg hG t x v).deriv) hGv

/-- **Theorem (, 1D)**: for $g \in C^2$ and $G \in C^1$ with
$\partial_v G \ge 0$, $\partial_v F_{S0} \ge 0$ for all $t \ge 0, x, v$ iff $F_{S0}(t, x, \cdot)$
is monotone for all $t \ge 0, x$, and monotonicity holds for all $t \ge 0, x$ iff
$g''(v) \partial_x G(x, v) \le 0$ for all $(x, v)$. -/
theorem thm_nonpos_1D {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G)
    (hGv : ∀ x v, 0 ≤ deriv (fun w ↦ G (x, w)) v) :
    ((∀ t ≥ 0, ∀ x v, 0 ≤ deriv (fun w ↦ invCharCDF1D g G t x w) v) ↔
      (∀ t ≥ 0, ∀ x, Monotone (invCharCDF1D g G t x))) ∧
      ((∀ t ≥ 0, ∀ x, Monotone (invCharCDF1D g G t x)) ↔
        (∀ x v, deriv (deriv g) v * deriv (fun y ↦ G (y, v)) x ≤ 0)) :=
  thm_nonpos_core (fun t x w ↦ (hasDerivAt_invCharCDF1D_vel hg hG t x w).differentiableAt)
    (fun t x v ↦ by rw [(hasDerivAt_invCharCDF1D_vel hg hG t x v).deriv, smul_eq_mul]; ring) hGv

/-- **Corollary (, generalized without contradictory convexity)**:
for 1D $g \in C^2$ with $g''(v) \neq 0$, monotonicity in $v$ of $F_{S0}$ holds iff
$\partial_x G \le 0$ where $g''(v) > 0$ and $\partial_x G \ge 0$ where $g''(v) < 0$. -/
theorem cor_nonpos {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hG : Differentiable ℝ G)
    (hGv : ∀ x v, 0 ≤ deriv (fun w ↦ G (x, w)) v) (hg_ne : ∀ v, deriv (deriv g) v ≠ 0) :
    (∀ t ≥ 0, ∀ x, Monotone (invCharCDF1D g G t x)) ↔
      ∀ x v, (0 < deriv (deriv g) v → deriv (fun y ↦ G (y, v)) x ≤ 0) ∧
        (deriv (deriv g) v < 0 → 0 ≤ deriv (fun y ↦ G (y, v)) x) := by
  have hsign : (∀ x v, deriv (deriv g) v * deriv (fun y ↦ G (y, v)) x ≤ 0) ↔
      ∀ x v, (0 < deriv (deriv g) v → deriv (fun y ↦ G (y, v)) x ≤ 0) ∧
        (deriv (deriv g) v < 0 → 0 ≤ deriv (fun y ↦ G (y, v)) x) :=
    ⟨fun h x v ↦ ⟨fun hp ↦ nonpos_of_mul_nonpos_right (h x v) hp, fun hn ↦ by
      by_contra hlt; push Not at hlt; exact (mul_pos_of_neg_of_neg hn hlt).not_ge (h x v)⟩,
     fun hbr x v ↦ by
       rcases lt_or_gt_of_ne (hg_ne v) with hn | hp
       · exact mul_nonpos_of_nonpos_of_nonneg hn.le ((hbr x v).2 hn)
       · exact mul_nonpos_of_nonneg_of_nonpos hp.le ((hbr x v).1 hp)⟩
  exact (thm_nonpos_1D hg hG hGv).2.trans hsign

/-- **Erratum witness (`cor:nonpos`, `line 324`)**: if $g \in C^2$ is convex on $\mathbb{R}$,
then $g''(v) \ge 0$ everywhere, so the $g''(v) < 0$ branch is vacuous. -/
theorem cor_nonpos_convex_neg_branch_vacuous {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hconv : ConvexOn ℝ univ g) :
    (∀ v, 0 ≤ deriv (deriv g) v) ∧ ¬ ∃ v, deriv (deriv g) v < 0 := by
  have hnn : ∀ v, 0 ≤ deriv (deriv g) v := (deriv_nonneg_iff_mono (diff_deriv hg)).mpr
    (fun a b hab ↦ hconv.monotoneOn_deriv (fun x _ ↦ hg.differentiable (by simp) x)
      (mem_univ a) (mem_univ b) hab)
  exact ⟨hnn, fun ⟨v, hv⟩ ↦ (hnn v).not_gt hv⟩

/-- **Active witness for the non-convex `g'' < 0` branch of `cor_nonpos`**: $g(v) = -v^2 / 2$
and $G(x, v) = \Phi(v + x)$ preserve CDFs for all $t \ge 0, x$. -/
theorem cor_nonpos_nonconvex_neg_branch_active :
    let g : ℝ → ℝ := fun v ↦ -(v ^ 2) / 2
    let G : ℝ × ℝ → ℝ := fun p ↦ cdf (gaussianReal 0 1) (p.2 + p.1)
    (∀ v, deriv (deriv g) v = -1) ∧
      (∀ x v, 0 < deriv (fun y ↦ G (y, v)) x) ∧
      ∀ t ≥ 0, ∀ x, Monotone (invCharCDF1D g G t x) ∧ IsCdf (invCharCDF1D g G t x) := by
  intro g G
  have hg' : deriv g = fun v ↦ -v := funext fun v ↦
    ((((hasDerivAt_pow 2 v).neg).div_const 2).congr_deriv (by ring)).deriv
  refine ⟨fun v ↦ by rw [hg']; exact ((hasDerivAt_id v).neg).deriv,
    fun x v ↦ ?_, fun t ht x ↦ ?_⟩
  · have hGx := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (v + x)).comp x
      ((hasDerivAt_id x).const_add v)
    dsimp only [G]
    change 0 < deriv ((cdf (gaussianReal 0 1)) ∘ HAdd.hAdd v) x
    rw [hGx.deriv, mul_one]
    exact gaussianPDFReal_pos 0 1 _ one_ne_zero
  · have hlin : invCharCDF1D g G t x = fun v ↦ cdf (gaussianReal 0 1) ((v - (-x / (1 + t))) /
        (1 + t)⁻¹) := funext fun v ↦ by
      rw [invCharCDF1D_apply, hg']; dsimp only [G]; congr 1
      have h1t : 1 + t ≠ 0 := by linarith
      field_simp; ring
    rw [hlin]
    have hcdf := (isCdf_cdf (gaussianReal 0 1)).comp_sub_div (-x / (1 + t))
      (inv_pos.mpr (by linarith : 0 < 1 + t))
    exact ⟨hcdf.monotone, hcdf⟩

end InviscidNonpos

/-! ### 2. 1D Burgers Shock Positivity Breakdown (`ex:nonpos`, `eq:G1`, `eq:FS0_case1`) -/

section BurgersShockBreakdown

/-- Initial Gaussian–sine CDF $G(x, v) = \Phi((v - \sin x) / \sigma)$. -/
@[expose] def gaussianSineInitCDF (σ x v : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((v - Real.sin x) / σ)

@[simp, grind =]
lemma gaussianSineInitCDF_apply (σ x v : ℝ) :
    gaussianSineInitCDF σ x v = cdf (gaussianReal 0 1) ((v - Real.sin x) / σ) := rfl

/-- For $\sigma > 0$, `gaussianSineInitCDF σ x` is a valid CDF for every $x \in \mathbb{R}$. -/
theorem isCdf_gaussianSineInitCDF {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    IsCdf (gaussianSineInitCDF σ x) :=
  (isCdf_cdf (gaussianReal 0 1)).comp_sub_div (Real.sin x) hσ

/-- Explicit inviscid Burgers characteristic CDF $F_{S0}(t, x, v)$. -/
@[expose] def FS0Case1 (σ t x v : ℝ) : ℝ :=
  invCharCDF1D burgersFlux (fun p ↦ gaussianSineInitCDF σ p.1 p.2) t x v

/-- Exact density $f_{S0}(t, x, v) = \partial_v F_{S0}(t, x, v)$. -/
@[expose] def fS0Case1 (σ t x v : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((v - Real.sin (x - v * t)) ^ 2 / (2 * σ ^ 2))) *
    (1 + t * Real.cos (x - v * t))

theorem FS0Case1_eq (σ t x v : ℝ) :
    FS0Case1 σ t x v = cdf (gaussianReal 0 1) ((v - Real.sin (x - v * t)) / σ) := by
  simp [FS0Case1, deriv_burgersFlux, mul_comm]

/-- `FS0Case1` has $v$-derivative `fS0Case1` everywhere (`eq:FS0_case1`). -/
theorem hasDerivAt_FS0Case1 {σ : ℝ} (_hσ : 0 < σ) (t x v : ℝ) :
    HasDerivAt (FS0Case1 σ t x) (fS0Case1 σ t x v) v := by
  rw [funext (FS0Case1_eq σ t x)]
  have hg_lin : HasDerivAt (fun w : ℝ ↦ x - w * t) (-t) v :=
    ((hasDerivAt_const v x).sub ((hasDerivAt_id v).mul_const t)).congr_deriv (by ring)
  have hs : HasDerivAt (fun w ↦ Real.sin (x - w * t)) (Real.cos (x - v * t) * (-t)) v :=
    (Real.hasDerivAt_sin (x - v * t)).comp (h := fun w ↦ x - w * t) v hg_lin
  have hinner : HasDerivAt (fun w ↦ (w - Real.sin (x - w * t)) / σ)
      ((1 + t * Real.cos (x - v * t)) / σ) v :=
    (((hasDerivAt_id v).sub hs).div_const σ).congr_deriv (by ring)
  have hcomp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
    ((v - Real.sin (x - v * t)) / σ)).comp v hinner
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hcomp
  refine hcomp.congr_deriv ?_
  rw [show ((v - Real.sin (x - v * t)) / σ) ^ 2 / 2 =
    (v - Real.sin (x - v * t)) ^ 2 / (2 * σ ^ 2) by ring, fS0Case1, mul_inv]; ring

private lemma contDiff_burgersFlux : ContDiff ℝ 2 burgersFlux := by
  rw [funext burgersFlux_apply]; fun_prop

/-- `FS0Case1` solves the inviscid transport equation (`eq:F_eq_noeps`) on $[0, T] \times
\mathbb{R}^2$. -/
theorem isScalarCDFTransportOn_FS0Case1 {σ : ℝ} (_hσ : 0 < σ) (T : ℝ) :
    IsScalarCDFTransportOn burgersFlux (fun _ _ ↦ 0)
      (fun p ↦ gaussianSineInitCDF σ p.1 p.2) T (FS0Case1 σ) :=
  isScalarCDFTransportOn_invCharCDF1D T contDiff_burgersFlux
    fun p ↦ ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((p.2 - Real.sin p.1) / σ)).differentiableAt).comp p (by fun_prop)

/-- For $0 \le t \le 1$, $f_{S0} \ge 0$ everywhere. -/
theorem fS0Case1_nonneg_of_le_one {σ t : ℝ} (hσ : 0 < σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x v : ℝ) :
    0 ≤ fS0Case1 σ t x v := by
  have hlin : 0 ≤ 1 + t * Real.cos (x - v * t) := by nlinarith [Real.neg_one_le_cos (x - v * t)]
  dsimp only [fS0Case1]; positivity

/-- For $t > 1$ and any $x \in \mathbb{R}$, $f_{S0}$ is strictly negative at $v = (x - \pi) / t$,
so `FS0Case1 σ t x` fails to be a CDF (`eq:FS0_case1`). -/
theorem fS0Case1_neg_of_one_lt {σ t : ℝ} (hσ : 0 < σ) (ht : 1 < t) (x : ℝ) :
    fS0Case1 σ t x ((x - Real.pi) / t) < 0 ∧ ¬ IsCdf (FS0Case1 σ t x) := by
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have harg : x - ((x - Real.pi) / t) * t = Real.pi := by field_simp; ring
  have hf_neg : fS0Case1 σ t x ((x - Real.pi) / t) < 0 := by
    rw [fS0Case1, harg, Real.cos_pi]
    have hpre : 0 < (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(((x - Real.pi) / t - Real.sin Real.pi) ^ 2 / (2 * σ ^ 2))) := by positivity
    nlinarith
  refine ⟨hf_neg, fun hcdf ↦ hf_neg.not_ge ?_⟩
  rw [← (hasDerivAt_FS0Case1 hσ t x ((x - Real.pi) / t)).deriv]
  exact (deriv_nonneg_iff_mono fun w ↦
    (hasDerivAt_FS0Case1 hσ t x w).differentiableAt).mpr hcdf.monotone _

private lemma burgers_ft_spec {R : ℝ} (hR : 0 < R) :
    let ft := modifiedSuperlinearFlux burgersFlux R
    ContDiff ℝ 1 ft ∧ StrictConvexOn ℝ univ ft ∧
      Tendsto (deriv ft) atTop atTop ∧ Tendsto (deriv ft) atBot atBot :=
  ⟨(contDiff_modifiedSuperlinearFlux contDiff_burgersFlux hR).of_le (by norm_num),
    strictConvexOn_modifiedSuperlinearFlux contDiff_burgersFlux strictConvexOn_burgersFlux hR,
    tendsto_deriv_modifiedSuperlinearFlux_atTop contDiff_burgersFlux strictConvexOn_burgersFlux hR,
    tendsto_deriv_modifiedSuperlinearFlux_atBot contDiff_burgersFlux strictConvexOn_burgersFlux hR⟩

private lemma burgersFlux_coerc (C v : ℝ) : (C + 1) * |v| - (C + 1) ^ 2 / 2 ≤ burgersFlux v := by
  rw [burgersFlux_apply, ← sq_abs v]; nlinarith [sq_nonneg (|v| - (C + 1))]

private lemma scalarLegendre_modified_le_burgers {R w : ℝ} :
    scalarLegendre (modifiedSuperlinearFlux burgersFlux R) w ≤ burgersFlux w := by
  set u := scalarFluxDerivInv (modifiedSuperlinearFlux burgersFlux R) w
  have hd2 : ∀ z, deriv (deriv burgersFlux) z = 1 := fun z ↦ by
    rw [show deriv burgersFlux = id from funext deriv_burgersFlux]; simp
  have hbm : burgersFlux u ≤ modifiedSuperlinearFlux burgersFlux R u := by
    rw [modifiedSuperlinearFlux_def]
    split_ifs with h1 h2
    · have := pow_pos (by linarith : 0 < -(u + R)) 3
      rw [burgersFlux_apply, burgersFlux_apply, deriv_burgersFlux, hd2]; linarith
    · exact le_rfl
    · have := pow_pos (by linarith : 0 < u - R) 3
      rw [burgersFlux_apply, burgersFlux_apply, deriv_burgersFlux, hd2]; linarith
  rw [scalarLegendre_apply, burgersFlux_apply]; rw [burgersFlux_apply] at hbm
  nlinarith [sq_nonneg (w - u)]

private lemma scalarLegendre_modified_eq_burgers_of_mem {R w : ℝ} (hR : 0 < R)
    (hw : w ∈ Icc (-R) R) :
    scalarLegendre (modifiedSuperlinearFlux burgersFlux R) w = burgersFlux w ∧
      deriv (scalarLegendre (modifiedSuperlinearFlux burgersFlux R)) w = w := by
  obtain ⟨hft1, hft_sc, hft_Top, hft_Bot⟩ := burgers_ft_spec hR
  have hdw : deriv (modifiedSuperlinearFlux burgersFlux R) w = w := by
    rw [deriv_modifiedSuperlinearFlux_eq_of_mem_Icc contDiff_burgersFlux hR hw, deriv_burgersFlux]
  have hinv : scalarFluxDerivInv (modifiedSuperlinearFlux burgersFlux R) w = w := by
    simpa [hdw] using scalarFluxDerivInv_deriv hft1 hft_sc w
  exact ⟨by rw [scalarLegendre_apply, hinv, modifiedSuperlinearFlux_eq_of_mem_Icc hw,
      burgersFlux_apply]; ring,
    by rw [deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot w, hinv]⟩

/-- Identification of `laxOleinikCanonicalSol burgersFlux M u₀` with
`laxOleinikSol burgersFlux U₀` when `|u₀| ≤ M` a.e. -/
theorem laxOleinikCanonicalSol_burgersFlux_eq {M : ℝ} {u₀ : ℝ → ℝ} (hM : 0 ≤ M)
    (hu₀_loc : LocallyIntegrable u₀ volume) (hu₀_bd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U₀ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, u₀ s
    laxOleinikCanonicalSol burgersFlux M u₀ t x = laxOleinikSol burgersFlux U₀ t x ∧
      laxOleinikArgmin (scalarLegendre (modifiedSuperlinearFlux burgersFlux (max M 0 + 1)))
        U₀ t x = laxOleinikArgmin burgersFlux U₀ t x := by
  intro U₀
  rw [laxOleinikCanonicalSol_of_pos ht]
  let R : ℝ := max M 0 + 1; have hR : 0 < R := by dsimp [R]; positivity
  let ft := modifiedSuperlinearFlux burgersFlux R; let L := scalarLegendre ft
  obtain ⟨hft1, hft_sc, hft_Top, hft_Bot⟩ := burgers_ft_spec hR
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hft1 hft_sc hft_Top hft_Bot
  have hU₀ : LipschitzWith ⟨M, hM⟩ U₀ := lipschitzWith_primitive_of_ae_abs_le hM hu₀_loc hu₀_bd
  obtain ⟨C, hC⟩ := exists_linear_le_scalarLegendre hft1 hft_sc hft_Top hft_Bot (M + 1)
  have hG_le : ∀ y, laxOleinikFunctional L U₀ t x y ≤ laxOleinikFunctional burgersFlux U₀ t x y :=
    fun y ↦ by
      have hmul := mul_le_mul_of_nonneg_left
        (scalarLegendre_modified_le_burgers (R := R) (w := (x - y) / t)) ht.le
      rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply]
      dsimp only [L, ft]
      linarith
  have hmem_vel : ∀ y ∈ laxOleinikArgmin L U₀ t x, (x - y) / t ∈ Icc (-R) R := fun y hy ↦ by
    have hbd : |deriv L ((x - y) / t)| ≤ M :=
      abs_deriv_le_of_mem_laxOleinikArgmin hL1 hU₀ hC ht hy
    rw [deriv_scalarLegendre hft1 hft_sc hft_Top hft_Bot] at hbd
    have hu_mem : scalarFluxDerivInv ft ((x - y) / t) ∈ Icc (-R) R :=
      abs_le.mp (hbd.trans (by dsimp [R]; linarith [le_max_left M 0]))
    rwa [(deriv_scalarFluxDerivInv hft1 hft_Top hft_Bot _).symm.trans
      ((deriv_modifiedSuperlinearFlux_eq_of_mem_Icc contDiff_burgersFlux hR hu_mem).trans
        (deriv_burgersFlux _))]
  have hval_eq : laxOleinikValue L U₀ t x = laxOleinikValue burgersFlux U₀ t x := by
    refine le_antisymm (le_ciInf fun y ↦ (laxOleinikValue_le hU₀ hC ht x y).trans (hG_le y)) ?_
    let yStar := laxOleinikMinArg L U₀ t x
    have hyStar := laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x
    have hLeq := (scalarLegendre_modified_eq_burgers_of_mem hR (hmem_vel yStar hyStar)).1
    have hfun_eq : laxOleinikFunctional L U₀ t x yStar =
        laxOleinikFunctional burgersFlux U₀ t x yStar := by
      rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply]
      dsimp only [L, ft]
      rw [hLeq]
    rw [← mem_laxOleinikArgmin_iff.mp hyStar, hfun_eq]
    exact laxOleinikValue_le hU₀ (burgersFlux_coerc M) ht x yStar
  have harg_eq : laxOleinikArgmin L U₀ t x = laxOleinikArgmin burgersFlux U₀ t x := by
    ext y; simp only [mem_laxOleinikArgmin_iff, hval_eq]; constructor
    · intro hy
      have hyL : y ∈ laxOleinikArgmin L U₀ t x :=
        mem_laxOleinikArgmin_iff.mpr (hy.trans hval_eq.symm)
      have hLeq := (scalarLegendre_modified_eq_burgers_of_mem hR (hmem_vel y hyL)).1
      rw [laxOleinikFunctional_apply] at hy ⊢
      dsimp only [L, ft] at hy
      rwa [hLeq] at hy
    · intro hy
      exact le_antisymm (hy ▸ hG_le y) (hval_eq ▸ laxOleinikValue_le hU₀ hC ht x y)
  refine ⟨?_, harg_eq⟩
  rw [laxOleinikSol_apply, laxOleinikSol_apply, (scalarLegendre_modified_eq_burgers_of_mem hR
    (hmem_vel _ (laxOleinikMinArg_mem hL1.continuous hU₀ hC ht x))).2,
    laxOleinikMinArg_def, laxOleinikMinArg_def, harg_eq, deriv_burgersFlux]

private lemma integral_sin_eq (y : ℝ) : ∫ s in (0 : ℝ)..y, Real.sin s = 1 - Real.cos y := by
  rw [integral_sin, Real.cos_zero]

private lemma burgersSin_lip : LipschitzWith 1 (fun y : ℝ ↦ 1 - Real.cos y) := by
  have h := lipschitzWith_primitive_of_ae_abs_le zero_le_one
    Real.continuous_sin.locallyIntegrable (Eventually.of_forall Real.abs_sin_le_one)
  rwa [funext integral_sin_eq] at h

/-- Exact Galilean shift identity for the Lax–Oleinik Burgers solution with initial datum
$\sin x + \xi$: $u(t, x, \xi) = u(t, x - \xi t, 0) + \xi$. -/
theorem laxOleinikCanonicalSol_sin_add_const_galilean {M : ℝ} (ξ : ℝ) (hM : 1 + |ξ| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    laxOleinikCanonicalSol burgersFlux M (fun y ↦ Real.sin y + ξ) t x =
      laxOleinikCanonicalSol burgersFlux 1 Real.sin t (x - ξ * t) + ξ := by
  have hM0 : 0 ≤ M := by linarith [abs_nonneg ξ]
  have hbd_ξ : ∀ᵐ y ∂volume, |Real.sin y + ξ| ≤ M := Eventually.of_forall fun y ↦
    (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one y])
  have hU_ξ : (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, (Real.sin s + ξ)) =
      fun y ↦ (1 - Real.cos y) + ξ * y := funext fun y ↦ by
    rw [intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable _ _)
      intervalIntegrable_const, integral_sin_eq, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]; ring
  rw [(laxOleinikCanonicalSol_burgersFlux_eq hM0
      (by fun_prop : Continuous fun y ↦ Real.sin y + ξ).locallyIntegrable hbd_ξ ht x).1,
    (laxOleinikCanonicalSol_burgersFlux_eq zero_le_one Real.continuous_sin.locallyIntegrable
      (Eventually.of_forall Real.abs_sin_le_one) ht (x - ξ * t)).1, hU_ξ, funext integral_sin_eq]
  let U₀ : ℝ → ℝ := fun y ↦ 1 - Real.cos y; let Uξ : ℝ → ℝ := fun y ↦ U₀ y + ξ * y
  have hshift : ∀ y, laxOleinikFunctional burgersFlux Uξ t x y =
      laxOleinikFunctional burgersFlux U₀ t (x - ξ * t) y + (ξ * x - t * ξ ^ 2 / 2) := fun y ↦ by
    simp only [laxOleinikFunctional_apply, burgersFlux_apply, Uξ]
    have htne : t ≠ 0 := ht.ne'; field_simp; ring
  have hUξ_lip : LipschitzWith ⟨1 + |ξ|, by positivity⟩ Uξ := by
    have h := lipschitzWith_primitive_of_ae_abs_le (by positivity : 0 ≤ 1 + |ξ|)
      (by fun_prop : Continuous fun y ↦ Real.sin y + ξ).locallyIntegrable
      (Eventually.of_forall fun y ↦ (abs_add_le _ _).trans (by
        linarith [Real.abs_sin_le_one y]))
    simpa only [Uξ, hU_ξ] using h
  have harg : laxOleinikArgmin burgersFlux Uξ t x =
      laxOleinikArgmin burgersFlux U₀ t (x - ξ * t) := by
    ext y; simp only [mem_laxOleinikArgmin_iff]; constructor <;> intro hy
    · refine le_antisymm (le_ciInf fun z ↦ ?_)
        (laxOleinikValue_le burgersSin_lip (burgersFlux_coerc 1) ht (x - ξ * t) y)
      linarith [hy ▸ laxOleinikValue_le hUξ_lip (burgersFlux_coerc (1 + |ξ|)) ht x z,
        hshift y, hshift z]
    · refine le_antisymm (le_ciInf fun z ↦ ?_)
        (laxOleinikValue_le hUξ_lip (burgersFlux_coerc (1 + |ξ|)) ht x y)
      linarith [hy ▸ laxOleinikValue_le burgersSin_lip (burgersFlux_coerc 1) ht (x - ξ * t) z,
        hshift y, hshift z]
  rw [laxOleinikSol_apply, laxOleinikSol_apply, deriv_burgersFlux, deriv_burgersFlux,
    laxOleinikMinArg_def, laxOleinikMinArg_def, harg]
  have htne : t ≠ 0 := ht.ne'; field_simp; ring

private lemma burgersSin_pi_not_mem_argmin {t : ℝ} (ht : 1 < t) :
    Real.pi ∉ laxOleinikArgmin burgersFlux (fun y ↦ 1 - Real.cos y) t Real.pi := by
  have hpos_t : 0 < t := zero_lt_one.trans ht
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp Real.continuous_cos.continuousAt
    (1 - 1 / t) (sub_pos.mpr ((div_lt_one hpos_t).mpr ht))
  let ψ : ℝ → ℝ := fun h ↦ (1 - Real.cos h) - h ^ 2 / (2 * t)
  let ψ' : ℝ → ℝ := fun h ↦ Real.sin h - h / t
  have hψd : ∀ h, HasDerivAt ψ (ψ' h) h := fun h ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (2 * t)) (h / t) h := by
      convert ((hasDerivAt_pow 2 h).div_const (2 * t)) using 1
      have htne : t ≠ 0 := hpos_t.ne'; field_simp; ring
    convert ((hasDerivAt_const h 1).sub (Real.hasDerivAt_cos h)).sub hp using 1
    ring
  have hψ'd : ∀ h, HasDerivAt ψ' (Real.cos h - 1 / t) h := fun h ↦
    (Real.hasDerivAt_sin h).sub ((hasDerivAt_id h).div_const t) |>.congr_deriv (by ring)
  have hψ'_mono : StrictMonoOn ψ' (Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
      (fun _ _ ↦ (hψ'd _).continuousAt.continuousWithinAt) fun h hh ↦ by
        rw [interior_Icc] at hh; rw [(hψ'd h).deriv]
        have h1 := hδ (show dist h 0 < δ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hh.1.le]; linarith [hh.2])
        rw [Real.dist_eq, Real.cos_zero] at h1; linarith [(abs_lt.mp h1).1]
  have hψ_mono : StrictMonoOn ψ (Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
      (fun _ _ ↦ (hψd _).continuousAt.continuousWithinAt) fun h hh ↦ by
        rw [interior_Icc] at hh; rw [(hψd h).deriv]
        simpa [ψ'] using hψ'_mono ⟨le_rfl, (half_pos hδ_pos).le⟩ ⟨hh.1.le, hh.2.le⟩ hh.1
  intro hmem
  have hle := hmem.symm ▸ laxOleinikValue_le burgersSin_lip (burgersFlux_coerc 1)
    hpos_t Real.pi (Real.pi + δ / 2)
  rw [laxOleinikFunctional_apply, laxOleinikFunctional_apply, burgersFlux_apply,
    burgersFlux_apply, Real.cos_pi, add_comm Real.pi, Real.cos_add_pi] at hle
  have htne : t ≠ 0 := hpos_t.ne'
  simp only [sub_self, zero_div, zero_pow two_ne_zero, mul_zero, add_zero] at hle
  rw [show t * (1 / 2 * ((Real.pi - (δ / 2 + Real.pi)) / t) ^ 2) = (δ / 2) ^ 2 / (2 * t) by
    field_simp; ring] at hle
  have hψ_pos : 0 < ψ (δ / 2) := by
    simpa [ψ] using hψ_mono ⟨le_rfl, (half_pos hδ_pos).le⟩ ⟨(half_pos hδ_pos).le, le_rfl⟩
      (half_pos hδ_pos)
  dsimp only [ψ] at hψ_pos; linarith

private lemma laxOleinikMinArg_tendsto_left_right {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    let U₀ : ℝ → ℝ := fun y ↦ 1 - Real.cos y
    Tendsto (laxOleinikMinArg burgersFlux U₀ t) (𝓝[<] x₀)
      (𝓝 (laxOleinikMinArg burgersFlux U₀ t x₀)) ∧
    Tendsto (laxOleinikMinArg burgersFlux U₀ t) (𝓝[>] x₀)
      (𝓝 (laxOleinikMaxArg burgersFlux U₀ t x₀)) := by
  intro U₀
  have hU₀ := burgersSin_lip; have hC := burgersFlux_coerc 1
  have hLc := contDiff_burgersFlux.continuous; have hLsc := strictConvexOn_burgersFlux
  have hmono := monotone_laxOleinikMinArg hLc hLsc hU₀ hC ht
  have hU_cont : ContinuousAt (fun q : ℝ × ℝ ↦ laxOleinikValue burgersFlux U₀ q.1 q.2) (t, x₀) :=
    (continuousOn_laxOleinikValue hLc hU₀ hC).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  let y_ := laxOleinikMinArg burgersFlux U₀ t
  have hsubseq : ∀ (xSeq : ℕ → ℝ), Tendsto xSeq atTop (𝓝 x₀) → (∀ k, |xSeq k - x₀| ≤ 1) →
      ∃ z ∈ laxOleinikArgmin burgersFlux U₀ t x₀,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ y_ (xSeq (ψ k))) atTop (𝓝 z) := by
    intro xSeq hxSeq hbd1
    let R := |x₀| + 1 + t * (burgersFlux 0 + 2)
    obtain ⟨z, _, ψ, hψ_mono, hz_lim⟩ :=
      (isCompact_Icc (a := -R) (b := R)).tendsto_subseq (x := fun k ↦ y_ (xSeq k)) fun k ↦ by
        have hrad := (laxOleinikArgmin_compact_nonempty hLc hU₀ hC ht (xSeq k)).2.2 _
          (laxOleinikMinArg_mem hLc hU₀ hC ht (xSeq k))
        have hxk : |xSeq k| ≤ |x₀| + 1 := by
          have := abs_sub_abs_le_abs_sub (xSeq k) x₀; linarith [hbd1 k]
        have htri : |y_ (xSeq k)| - |xSeq k| ≤ |xSeq k - y_ (xSeq k)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        exact abs_le.mp (by dsimp [R]; linarith)
    have hx_sub := hxSeq.comp hψ_mono.tendsto_atTop
    have hG_eq : ∀ k, laxOleinikFunctional burgersFlux U₀ t (xSeq (ψ k)) (y_ (xSeq (ψ k))) =
        laxOleinikValue burgersFlux U₀ t (xSeq (ψ k)) := fun k ↦
      laxOleinikMinArg_mem hLc hU₀ hC ht (xSeq (ψ k))
    have hz_mem : z ∈ laxOleinikArgmin burgersFlux U₀ t x₀ := by
      rw [mem_laxOleinikArgmin_iff, laxOleinikFunctional_apply]
      have hlim1 : Tendsto (fun k ↦ U₀ (y_ (xSeq (ψ k))) +
          t * burgersFlux ((xSeq (ψ k) - y_ (xSeq (ψ k))) / t)) atTop
          (𝓝 (U₀ z + t * burgersFlux ((x₀ - z) / t))) :=
        ((hU₀.continuous.tendsto z).comp hz_lim).add
          ((tendsto_const_nhds (x := t)).mul
            ((hLc.tendsto _).comp ((hx_sub.sub hz_lim).div_const t)))
      have hlim2 : Tendsto (fun k ↦ laxOleinikValue burgersFlux U₀ t (xSeq (ψ k))) atTop
          (𝓝 (laxOleinikValue burgersFlux U₀ t x₀)) :=
        hU_cont.tendsto.comp ((tendsto_const_nhds (x := t)).prodMk_nhds hx_sub)
      simp_rw [← laxOleinikFunctional_apply, hG_eq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    exact ⟨z, hz_mem, ψ, hψ_mono, hz_lim⟩
  have htend_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hinv_le1 : ∀ k : ℕ, |((k : ℝ) + 1)⁻¹| ≤ 1 := fun k ↦ by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨?_, ?_⟩
  · let L := sSup (y_ '' Iio x₀)
    obtain ⟨z, hz_mem, ψ, _, hz_lim⟩ := hsubseq (fun k ↦ x₀ - ((k : ℝ) + 1)⁻¹)
      (by simpa [sub_zero] using tendsto_const_nhds.sub htend_inv)
      (fun k ↦ by simpa [abs_neg] using hinv_le1 k)
    have hz_le : z ≤ L := le_of_tendsto hz_lim (Eventually.of_forall fun k ↦
      le_csSup (hmono.map_bddAbove bddAbove_Iio) ⟨x₀ - ((ψ k : ℝ) + 1)⁻¹,
        sub_lt_self x₀ (by positivity : (0 : ℝ) < ((ψ k : ℝ) + 1)⁻¹), rfl⟩)
    have hL_le : L ≤ y_ x₀ := csSup_le (Set.nonempty_Iio.image _) fun w ⟨x, hx, hwx⟩ ↦
      hwx ▸ hmono hx.le
    have hL_eq : sSup (y_ '' Iio x₀) = y_ x₀ :=
      le_antisymm hL_le ((laxOleinikMinArg_le_of_mem hLc hU₀ hC ht hz_mem).1.trans hz_le)
    have htLT := hmono.tendsto_nhdsLT x₀
    rw [hL_eq] at htLT
    exact htLT
  · let R := sInf (y_ '' Ioi x₀)
    obtain ⟨z, hz_mem, ψ, _, hz_lim⟩ := hsubseq (fun k ↦ x₀ + ((k : ℝ) + 1)⁻¹)
      (by simpa [add_zero] using tendsto_const_nhds.add htend_inv)
      (fun k ↦ by simpa [add_sub_cancel_left] using hinv_le1 k)
    have hR_le_z : R ≤ z := ge_of_tendsto hz_lim (Eventually.of_forall fun k ↦
      csInf_le (hmono.map_bddBelow bddBelow_Ioi) ⟨x₀ + ((ψ k : ℝ) + 1)⁻¹,
        lt_add_of_pos_right x₀ (by positivity : (0 : ℝ) < ((ψ k : ℝ) + 1)⁻¹), rfl⟩)
    have hR_ge : laxOleinikMaxArg burgersFlux U₀ t x₀ ≤ R :=
      le_csInf (Set.nonempty_Ioi.image _) fun w ⟨x, hx, hwx⟩ ↦
        hwx ▸ laxOleinikMaxArg_le_laxOleinikMinArg_of_lt hLc hLsc hU₀ hC ht hx
    have hR_eq : sInf (y_ '' Ioi x₀) = laxOleinikMaxArg burgersFlux U₀ t x₀ :=
      le_antisymm (hR_le_z.trans (laxOleinikMinArg_le_of_mem hLc hU₀ hC ht hz_mem).2) hR_ge
    have htGT := hmono.tendsto_nhdsGT x₀
    rw [hR_eq] at htGT
    exact htGT

/-- **Shock breakdown (, `lines 349–354`)**: for $t > 1$ and $u_0(x, \xi) =
\sin x + \xi$, the entropy solution $u(t, x, 0)$ has a strict downward shock jump at $x = \pi$
from $v_s > 0$ to $-v_s$, while $\xi \mapsto u(t, \pi, \xi)$ jumps upward across $\xi = 0$,
omitting $(-v_s, v_s)$ completely and making characteristics non-injective. -/
theorem ex_nonpos_burgers_shock_breakdown {t : ℝ} (ht : 1 < t) :
    let U₀ : ℝ → ℝ := fun y ↦ 1 - Real.cos y
    let y_ := laxOleinikMinArg burgersFlux U₀ t Real.pi
    let yMax := laxOleinikMaxArg burgersFlux U₀ t Real.pi
    let v_s : ℝ := (Real.pi - y_) / t
    let uLO : ℝ → ℝ → ℝ → ℝ :=
      fun ξ s x ↦ laxOleinikCanonicalSol burgersFlux (1 + |ξ|) (fun y ↦ Real.sin y + ξ) s x
    0 < v_s ∧
      yMax = 2 * Real.pi - y_ ∧
      Tendsto (uLO 0 t) (𝓝[<] Real.pi) (𝓝 v_s) ∧
      Tendsto (uLO 0 t) (𝓝[>] Real.pi) (𝓝 (-v_s)) ∧
      (∀ ξ < 0, uLO ξ t Real.pi ≤ -v_s) ∧
      (∀ ξ ≥ 0, v_s ≤ uLO ξ t Real.pi) ∧
      Tendsto (fun ξ ↦ uLO ξ t Real.pi) (𝓝[<] 0) (𝓝 (-v_s)) ∧
      Tendsto (fun ξ ↦ uLO ξ t Real.pi) (𝓝[>] 0) (𝓝 v_s) ∧
      {ξ : ℝ | uLO ξ t Real.pi ∈ Ioo (-v_s) v_s} = ∅ ∧
      ∀ ξ : ℝ, ¬ Function.Injective (charMap (fun θ ↦ Real.sin θ + ξ) t) := by
  intro U₀ y_ yMax v_s uLO
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have hU₀ := burgersSin_lip; have hC := burgersFlux_coerc 1
  have hLc := contDiff_burgersFlux.continuous; have hLsc := strictConvexOn_burgersFlux
  have hsymm : ∀ y, y ∈ laxOleinikArgmin burgersFlux U₀ t Real.pi ↔
      2 * Real.pi - y ∈ laxOleinikArgmin burgersFlux U₀ t Real.pi := fun y ↦ by
    simp only [mem_laxOleinikArgmin_iff, laxOleinikFunctional_apply, burgersFlux_apply, U₀,
      Real.cos_two_pi_sub]
    rw [show (Real.pi - (2 * Real.pi - y)) / t = -((Real.pi - y) / t) by ring, neg_sq]
  have hyMax_eq : yMax = 2 * Real.pi - y_ := le_antisymm
    (by have h := (laxOleinikMinArg_le_of_mem hLc hU₀ hC ht_pos
          ((hsymm _).mp (laxOleinikMaxArg_mem hLc hU₀ hC ht_pos Real.pi))).1; linarith)
    ((laxOleinikMinArg_le_of_mem hLc hU₀ hC ht_pos
      ((hsymm y_).mp (laxOleinikMinArg_mem hLc hU₀ hC ht_pos Real.pi))).2)
  have hy_lt : y_ < Real.pi := lt_of_le_of_ne
    (by linarith [laxOleinikMinArg_le_laxOleinikMaxArg hLc hU₀ hC ht_pos Real.pi, hyMax_eq])
    fun h ↦ by
      have hm : y_ ∈ laxOleinikArgmin burgersFlux U₀ t Real.pi :=
        laxOleinikMinArg_mem hLc hU₀ hC ht_pos Real.pi
      rw [h] at hm
      exact burgersSin_pi_not_mem_argmin ht hm
  have hu0_eq : ∀ x, uLO 0 t x = (x - laxOleinikMinArg burgersFlux U₀ t x) / t := fun x ↦ by
    dsimp [uLO]; simp only [abs_zero, add_zero]
    rw [(laxOleinikCanonicalSol_burgersFlux_eq zero_le_one Real.continuous_sin.locallyIntegrable
      (Eventually.of_forall Real.abs_sin_le_one) ht_pos x).1, funext integral_sin_eq,
      laxOleinikSol_apply, deriv_burgersFlux]
  obtain ⟨hL_lim, hR_lim⟩ := laxOleinikMinArg_tendsto_left_right ht_pos Real.pi
  have hu0_L : Tendsto (uLO 0 t) (𝓝[<] Real.pi) (𝓝 v_s) := by
    rw [funext hu0_eq]; exact ((tendsto_id.mono_left nhdsWithin_le_nhds).sub hL_lim).div_const t
  have hu0_R : Tendsto (uLO 0 t) (𝓝[>] Real.pi) (𝓝 (-v_s)) := by
    rw [funext hu0_eq, show -v_s = (Real.pi - yMax) / t by dsimp [v_s]; rw [hyMax_eq]; ring]
    exact ((tendsto_id.mono_left nhdsWithin_le_nhds).sub hR_lim).div_const t
  have huξ_eq : ∀ ξ, uLO ξ t Real.pi =
      (Real.pi - laxOleinikMinArg burgersFlux U₀ t (Real.pi - ξ * t)) / t := fun ξ ↦ by
    have hgal := laxOleinikCanonicalSol_sin_add_const_galilean
      (M := 1 + |ξ|) ξ le_rfl ht_pos Real.pi
    have h0 : laxOleinikCanonicalSol burgersFlux 1 Real.sin t (Real.pi - ξ * t) =
        uLO 0 t (Real.pi - ξ * t) := by dsimp [uLO]; simp
    dsimp [uLO]; rw [hgal, h0, hu0_eq]; have htne : t ≠ 0 := ht_pos.ne'; field_simp; ring
  have hle_neg : ∀ ξ < 0, uLO ξ t Real.pi ≤ -v_s := fun ξ hξ ↦ by
    rw [huξ_eq ξ, show -v_s = (Real.pi - yMax) / t by dsimp [v_s]; rw [hyMax_eq]; ring]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (laxOleinikMaxArg_le_laxOleinikMinArg_of_lt
      hLc hLsc hU₀ hC ht_pos (by nlinarith)) Real.pi) ht_pos.le
  have hge_nonneg : ∀ ξ ≥ 0, v_s ≤ uLO ξ t Real.pi := fun ξ hξ ↦ by
    rw [huξ_eq ξ]; dsimp [v_s]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (monotone_laxOleinikMinArg hLc hLsc hU₀ hC
      ht_pos (by nlinarith)) Real.pi) ht_pos.le
  have hgal_pi : (fun ξ ↦ uLO ξ t Real.pi) = fun ξ ↦ uLO 0 t (Real.pi - ξ * t) + ξ := funext fun ξ ↦
    by dsimp [uLO]; simpa using laxOleinikCanonicalSol_sin_add_const_galilean ξ le_rfl ht_pos _
  have hsub0 : Tendsto (fun ξ ↦ Real.pi - ξ * t) (𝓝[<] 0) (𝓝[>] Real.pi) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun ξ ↦ Real.pi - ξ * t) ?_ ?_
    · have ht_0 : Tendsto id (𝓝[<] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
      simpa [zero_mul, sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub (ht_0.mul_const t)
    · filter_upwards [self_mem_nhdsWithin] with ξ (hξ : ξ < 0)
      change Real.pi < Real.pi - ξ * t
      nlinarith [ht_pos, hξ]
  have hsub1 : Tendsto (fun ξ ↦ Real.pi - ξ * t) (𝓝[>] 0) (𝓝[<] Real.pi) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun ξ ↦ Real.pi - ξ * t) ?_ ?_
    · have ht_0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
      simpa [zero_mul, sub_zero] using (tendsto_const_nhds (x := Real.pi)).sub (ht_0.mul_const t)
    · filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
      change Real.pi - ξ * t < Real.pi
      nlinarith [ht_pos, hξ]
  refine ⟨div_pos (sub_pos.mpr hy_lt) ht_pos, hyMax_eq, hu0_L, hu0_R, hle_neg, hge_nonneg,
    by rw [hgal_pi]; simpa [add_zero] using
      (hu0_R.comp hsub0).add (tendsto_id.mono_left nhdsWithin_le_nhds),
    by rw [hgal_pi]; simpa [add_zero] using
      (hu0_L.comp hsub1).add (tendsto_id.mono_left nhdsWithin_le_nhds),
    eq_empty_of_forall_notMem fun ξ h ↦ ?_,
    fun ξ ↦ not_injective_charMap_sin_add_const ξ ht⟩
  rcases lt_or_ge ξ 0 with hlt | hge
  · exact h.1.not_ge (hle_neg ξ hlt)
  · exact h.2.not_ge (hge_nonneg ξ hge)

end BurgersShockBreakdown

end Papers.arxiv_2509_05039

end
