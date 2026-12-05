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

public import Papers.arxiv_2509_05039.StochasticPositivityBreakdown

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Characteristic Realizability Criteria for Transported CDFs

Formalization of the characteristic realizability analysis ( (i)–(ii),
, , Section 3 lines 368–416) of Qian Huang and
Christian Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic
equations* (`arXiv:2509.05039`, `SPP_scalar.tex`). The purely
time-dependent drift analysis (`charVel1D`–`remark_timeDrift_iff`,  (iii),
, and Remark `lines 432–434`) lives in `TimeDriftRealizability.lean`.

## Main declarations

* `Papers.arxiv_2509_05039.prop_special_i_homogeneous`: infinitely many linear drifts
  $m_\kappa(t, x, v) = -\kappa v$ ($\kappa > 0$) preserve `IsCdf` in the spatially homogeneous
  $d$-dimensional setting ( (i)).
* `Papers.arxiv_2509_05039.prop_special_i_burgers`: infinitely many viscous Burgers drifts
  $m_\epsilon(t, x, v) = -\epsilon e^{-\epsilon t} \sin x + v e^{-\epsilon t} \cos x$
  ($\epsilon > 0$) preserve `IsCdf` for the Gaussian–sine initial datum
  ( (i)).
* `Papers.arxiv_2509_05039.prop_special_i_inhomogeneous`,
  `Papers.arxiv_2509_05039.prop_special_i_inhomogeneous_1D`: general spatially inhomogeneous
  $d$-dimensional and 1D `IsScalarCDFTransportOn` constructions for Proposition 3.5(i)
  ( (i)) via $F_\kappa(t, x, v) = G(x, v + \kappa t)$ ($\kappa > 0$) for any
  differentiable initial CDF $G$ satisfying $0 < \partial_v G$.
* `Papers.arxiv_2509_05039.contDiff_prop_special_i_drift`,
  `Papers.arxiv_2509_05039.contDiff_prop_special_i_drift_1D`: global $C^1$ regularity of the
  constructed drift $m_\kappa$ whenever $g \in C^2$, $G \in C^2$, and $0 < \partial_v G$,
  justifying characteristic system well-posedness.
* `Papers.arxiv_2509_05039.prop_special_i_degenerate_counterexample`: sharpness of
  $0 < \partial_v G$ for $C^1$ characteristic flows: for `GSt1D` ($C^\infty$,
  $\partial_v G_{st}(x, 0) = 0$) and Burgers flux $g(v) = v^2 / 2$, every $C^1$ drift $m$ with
  uniformly bounded spatial Fréchet derivative produces negative $\partial_v F(t, 0, 0)$ and
  violates `IsCdf` for small $t > 0$.
* `Papers.arxiv_2509_05039.prop_special_ii_deriv_flow_eq`,
  `Papers.arxiv_2509_05039.prop_special_ii_growth_bounds`,
  `Papers.arxiv_2509_05039.nonautTransportSol_spatiallyHomog_eq`,
  `Papers.arxiv_2509_05039.prop_special_ii_isCdf`: variational flow derivative
  , backward Grönwall growth bounds, and CDF preservation under
  $|m(t, v)| \le C(t)(1 + |v|)$ with $C \in L^1([0, T])$ ( (ii)).

## Source correspondence

* `SPP_scalar.tex`, Section 3 (, lines 368–416).
* For  (i) (`line 373`), requiring $C^1$ characteristic drift regularity
  makes strict positivity $0 < \partial_v G$ sharp (`prop_special_i_degenerate_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory TauCeti.PDE
open scoped Topology ContDiff

/-! ### 0. Shared Calculus Helpers -/

private lemma contDiff_one_deriv'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.mp (by simpa only [one_add_one_eq_two] using
    (hg : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g))).2.2

private lemma deriv_nonneg_iff_mono' {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    (∀ v, 0 ≤ deriv f v) ↔ Monotone f :=
  ⟨monotone_of_deriv_nonneg hf, fun hm v ↦ ge_of_tendsto ((hf v).hasDerivAt.tendsto_slope
    |>.mono_left (nhdsWithin_mono v fun _ (h : _ ∈ Ioi v) ↦ h.ne')) (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ∈ Ioi v)
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hm hw.le)) (sub_pos.mpr hw).le)⟩

private lemma fderiv_prod_fst_one' {G : ℝ × ℝ → ℝ} {x v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (1, 0) = deriv (fun y ↦ G (y, v)) x := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x v))).deriv).symm

private lemma fderiv_prod_snd_one' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {x : X} {v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) :
    fderiv ℝ G (x, v) (0, 1) = deriv (fun w ↦ G (x, w)) v := by
  simpa [Function.comp_def] using ((hG.hasFDerivAt.comp_hasDerivAt v
    (HasDerivAt.prodMk (hasDerivAt_const v x) (hasDerivAt_id v))).deriv).symm

private lemma fderiv_prod_fst_apply' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} {x : X} {v : ℝ} (hG : DifferentiableAt ℝ G (x, v)) (u : X) :
    fderiv ℝ G (x, v) (u, 0) = fderiv ℝ (fun y ↦ G (y, v)) x u := by
  have hmap : DifferentiableAt ℝ (fun y : X ↦ (y, v)) x :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (𝕜 := ℝ) v)
  have hx := hG.comp x hmap
  have hd : HasFDerivAt (fun y : X ↦ (y, v)) (ContinuousLinearMap.inl ℝ X ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  simpa [Function.comp_def] using
    congrArg (fun L : X →L[ℝ] ℝ ↦ L u) ((hG.hasFDerivAt.comp x hd).unique hx.hasFDerivAt)

private lemma contDiff_burgersFlux' : ContDiff ℝ 2 burgersFlux := by
  rw [funext burgersFlux_apply]; fun_prop

private lemma deriv_deriv_burgersFlux (v : ℝ) : deriv (deriv burgersFlux) v = 1 := by
  rw [show deriv burgersFlux = id from funext deriv_burgersFlux]; simp

/-! ### 1. Realizability Criteria (`prop:special` (i)–(ii)) -/

section RealizabilityCriteria

/-- **Proposition ( (i), spatially homogeneous $d$-D)**: for any $g \in C^2$
and $G_0 \in C^1$ with `IsCdf G₀`, infinitely many distinct linear drifts $m_\kappa(t, x, v) =
-\kappa v$ ($\kappa > 0$) preserve `IsCdf (F_κ t x)`. -/
theorem prop_special_i_homogeneous {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} {G₀ : ℝ → ℝ}
    (hG₀ : IsCdf G₀) (hG₀_diff : Differentiable ℝ G₀) :
    let m : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun κ _ _ v ↦ -κ * v
    let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun κ t _ v ↦ G₀ (Real.exp (κ * t) * v)
    Set.Infinite (Set.range fun κ : {κ : ℝ // 0 < κ} ↦ m κ.1) ∧
      ∀ κ > 0, (∀ x v, F κ 0 x v = G₀ v) ∧
        (∀ t x v, deriv (fun s ↦ F κ s x v) t +
          fderiv ℝ (fun y ↦ F κ t y v) x (deriv g v) +
          m κ t x v * deriv (fun w ↦ F κ t x w) v = 0) ∧
        ∀ t x, IsCdf (F κ t x) := by
  intro m F
  refine ⟨(Set.infinite_range_of_injective
      fun (a b : ℕ) (h : m ((a : ℝ) + 1) = m ((b : ℝ) + 1)) ↦ by
        have := congrFun (congrFun (congrFun h 0) 0) 1
        dsimp [m] at this
        exact Nat.cast_injective (R := ℝ) (by linarith : (a : ℝ) = b)).mono
      (Set.range_subset_iff.mpr fun n : ℕ ↦ ⟨⟨(n : ℝ) + 1, by positivity⟩, rfl⟩),
    fun κ hκ ↦ ⟨fun x v ↦ by simp [F], fun t x v ↦ ?_, fun t x ↦ ?_⟩⟩
  · have hdt : deriv (fun s ↦ F κ s x v) t =
        deriv G₀ (Real.exp (κ * t) * v) * (Real.exp (κ * t) * κ * v) :=
      (((hG₀_diff _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul κ).exp.mul_const v)).congr_deriv (by simp)).deriv
    have hdv : deriv (fun w ↦ F κ t x w) v =
        deriv G₀ (Real.exp (κ * t) * v) * Real.exp (κ * t) :=
      (((hG₀_diff _).hasDerivAt.comp v
        ((hasDerivAt_id v).const_mul (Real.exp (κ * t)))).congr_deriv (by simp)).deriv
    have hfx : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ F κ t y v) x = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (G₀ (Real.exp (κ * t) * v)) x).fderiv
    rw [hfx, zero_apply, hdt, hdv]
    dsimp only [m]; ring
  · have hlin : F κ t x = fun v ↦ G₀ ((v - 0) / Real.exp (-(κ * t))) := by
      ext v; dsimp [F]; rw [sub_zero, Real.exp_neg, div_inv_eq_mul, mul_comm]
    rw [hlin]; exact hG₀.comp_sub_div 0 (Real.exp_pos _)

/-- **Proposition ( (i), 1D Burgers Gaussian–sine family)**: for the initial
datum `gaussianSineInitCDF σ` ($\sigma > 0$), infinitely many distinct viscous drifts
$m_\epsilon(t, (x, v)) = -\epsilon e^{-\epsilon t} \sin x + v e^{-\epsilon t} \cos x$
($\epsilon > 0$) solve `IsScalarCDFTransportOn burgersFlux` and preserve `IsCdf (F_ε t x)`. -/
theorem prop_special_i_burgers {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    let G : ℝ × ℝ → ℝ := fun p ↦ gaussianSineInitCDF σ p.1 p.2
    let m : ℝ → ℝ → ℝ × ℝ → ℝ := fun ε t p ↦
      -ε * Real.exp (-ε * t) * Real.sin p.1 + p.2 * Real.exp (-ε * t) * Real.cos p.1
    let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun ε t x v ↦
      cdf (gaussianReal 0 1) ((v - Real.exp (-ε * t) * Real.sin x) / σ)
    Set.Infinite (Set.range fun ε : {ε : ℝ // 0 < ε} ↦ m ε.1) ∧
      ∀ ε > 0, IsScalarCDFTransportOn burgersFlux (m ε) G T (F ε) ∧
        ∀ t x, IsCdf (F ε t x) := by
  intro G m F
  refine ⟨(Set.infinite_range_of_injective
      fun (a b : ℕ) (h : m ((a : ℝ) + 1) = m ((b : ℝ) + 1)) ↦ by
        have := congrFun (congrFun h 0) (Real.pi / 2, 0)
        dsimp [m] at this
        simp only [mul_zero, Real.exp_zero, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
          add_zero, neg_inj] at this
        exact Nat.cast_injective (R := ℝ) (by linarith : (a : ℝ) = b)).mono
      (Set.range_subset_iff.mpr fun n : ℕ ↦ ⟨⟨(n : ℝ) + 1, by positivity⟩, rfl⟩),
    fun ε hε ↦ ⟨?_, fun t x ↦ (isCdf_cdf (gaussianReal 0 1)).comp_sub_div _ hσ⟩⟩
  have hF_diff : Differentiable ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F ε q.1 q.2.1 q.2.2) := fun q ↦
    ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((q.2.2 - Real.exp (-ε * q.1) * Real.sin q.2.1) / σ)).differentiableAt).comp q
      (by fun_prop)
  refine ⟨fun x v ↦ by simp [F, G], hF_diff.continuous.continuousOn,
    fun t _ x v ↦ ⟨hF_diff _, ?_⟩⟩
  let z := (v - Real.exp (-ε * t) * Real.sin x) / σ
  have hdt : deriv (fun u ↦ F ε u x v) t =
      gaussianPDFReal 0 1 z * (ε * Real.exp (-ε * t) * Real.sin x / σ) :=
    (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp t
      (((hasDerivAt_const t v).sub (((hasDerivAt_id t).const_mul (-ε)).exp.mul_const
        (Real.sin x))).div_const σ)).congr_deriv (by simp only [id_eq]; ring)).deriv
  have hdx : deriv (fun y ↦ F ε t y v) x =
      gaussianPDFReal 0 1 z * (-Real.exp (-ε * t) * Real.cos x / σ) :=
    (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp x
      (((hasDerivAt_const x v).sub ((Real.hasDerivAt_sin x).const_mul
        (Real.exp (-ε * t)))).div_const σ)).congr_deriv (by ring)).deriv
  have hdv : deriv (fun w ↦ F ε t x w) v = gaussianPDFReal 0 1 z * (1 / σ) :=
    (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).comp v
      (((hasDerivAt_id v).sub_const (Real.exp (-ε * t) * Real.sin x)).div_const σ)).congr_deriv
      (by ring)).deriv
  rw [hdt, hdx, hdv, deriv_burgersFlux]; dsimp only [m]; ring

private lemma prop_special_i_shift_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} (hG : ∀ x, IsCdf (fun v ↦ G (x, v))) (hG_diff : Differentiable ℝ G)
    (κ t : ℝ) (x : X) (v : ℝ) :
    DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ G (q.2.1, q.2.2 + κ * q.1)) (t, (x, v)) ∧
      deriv (fun s ↦ G (x, v + κ * s)) t = deriv (fun w ↦ G (x, w)) (v + κ * t) * κ ∧
      deriv (fun w ↦ G (x, w + κ * t)) v = deriv (fun w ↦ G (x, w)) (v + κ * t) ∧
      IsCdf (fun w ↦ G (x, w + κ * t)) := by
  have harg : DifferentiableAt ℝ (fun q : ℝ × (X × ℝ) ↦ (q.2.1, q.2.2 + κ * q.1)) (t, (x, v)) :=
    ((differentiableAt_fst (𝕜 := ℝ)).comp (t, (x, v))
      (differentiableAt_snd (𝕜 := ℝ))).prodMk
      (((differentiableAt_snd (𝕜 := ℝ)).comp (t, (x, v))
        (differentiableAt_snd (𝕜 := ℝ))).add
        ((differentiableAt_const (𝕜 := ℝ) κ).mul (differentiableAt_fst (𝕜 := ℝ))))
  have hGw : HasDerivAt (fun w ↦ G (x, w)) (deriv (fun w ↦ G (x, w)) (v + κ * t)) (v + κ * t) :=
    ((hG_diff (x, v + κ * t)).comp (v + κ * t)
      ((differentiableAt_const (𝕜 := ℝ) x).prodMk (differentiableAt_id (𝕜 := ℝ)))).hasDerivAt
  have hlin : (fun w ↦ G (x, w + κ * t)) = fun w ↦ G (x, (w - (-κ * t)) / 1) :=
    funext fun w ↦ congrArg (fun z ↦ G (x, z)) (by rw [div_one]; ring)
  have hd1 : HasDerivAt (fun s ↦ G (x, v + κ * s))
      (deriv (fun w ↦ G (x, w)) (v + κ * t) * κ) t := by
    have hinner : HasDerivAt (fun s ↦ v + κ * s) κ t := by
      simpa [mul_one] using (hasDerivAt_const t v).fun_add ((hasDerivAt_id t).const_mul κ)
    simpa [Function.comp_def] using hGw.comp t hinner
  have hd2 : HasDerivAt (fun w ↦ G (x, w + κ * t))
      (deriv (fun w ↦ G (x, w)) (v + κ * t)) v := by
    simpa [Function.comp_def] using hGw.comp v ((hasDerivAt_id v).add_const (κ * t))
  exact ⟨(hG_diff (x, v + κ * t)).comp (t, (x, v)) harg, hd1.deriv, hd2.deriv,
    hlin ▸ (hG x).comp_sub_div (-κ * t) one_pos⟩

/-- **Proposition ( (i), general spatially inhomogeneous $d$-D)**: for any
flux $g : \mathbb{R} \to \mathbb{R}^d$ and differentiable initial datum $G(x, v)$ with
`IsCdf (G (x, ·))` and $\partial_v G > 0$ everywhere, infinitely many drifts $m_\kappa$ ($\kappa >
0$) yield solutions $F_\kappa(t, x, v) = G(x, v + \kappa t)$ preserving `IsCdf (F_κ t x)`. -/
theorem prop_special_i_inhomogeneous {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hG : ∀ x, IsCdf (fun v ↦ G (x, v)))
    (hG_diff : Differentiable ℝ G) (hGv_pos : ∀ x v, 0 < deriv (fun w ↦ G (x, w)) v) :
    let m : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun κ t x v ↦
      -κ - fderiv ℝ (fun y ↦ G (y, v + κ * t)) x (deriv g v) /
        deriv (fun w ↦ G (x, w)) (v + κ * t)
    let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun κ t x v ↦ G (x, v + κ * t)
    Set.Infinite (Set.range fun κ : {κ : ℝ // 0 < κ} ↦ m κ.1) ∧
      ∀ κ > 0, (∀ x v, F κ 0 x v = G (x, v)) ∧
        (∀ t x v,
          DifferentiableAt ℝ
            (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ F κ q.1 q.2.1 q.2.2) (t, (x, v)) ∧
          deriv (fun s ↦ F κ s x v) t + fderiv ℝ (fun y ↦ F κ t y v) x (deriv g v) +
            m κ t x v * deriv (fun w ↦ F κ t x w) v = 0) ∧
        ∀ t x, IsCdf (F κ t x) := by
  intro m F
  refine ⟨(Set.infinite_range_of_injective
      fun (a b : ℕ) (h : m ((a : ℝ) + 1) = m ((b : ℝ) + 1)) ↦ by
        have := congrFun (congrFun (congrFun h 0) 0) 0
        dsimp [m] at this; simp only [mul_zero, add_zero] at this
        exact Nat.cast_injective (R := ℝ) (by linarith : (a : ℝ) = b)).mono
      (Set.range_subset_iff.mpr fun n : ℕ ↦ ⟨⟨(n : ℝ) + 1, by positivity⟩, rfl⟩),
    fun κ _ ↦ ⟨fun x v ↦ by simp [F], fun t x v ↦ ?_,
      fun t x ↦ (prop_special_i_shift_aux hG hG_diff κ t x 0).2.2.2⟩⟩
  obtain ⟨hd, hdt, hdv, _⟩ := prop_special_i_shift_aux hG hG_diff κ t x v
  refine ⟨hd, ?_⟩
  rw [hdt, hdv]
  change deriv (fun w ↦ G (x, w)) (v + κ * t) * κ +
    fderiv ℝ (fun y ↦ G (y, v + κ * t)) x (deriv g v) +
    (-κ - fderiv ℝ (fun y ↦ G (y, v + κ * t)) x (deriv g v) /
      deriv (fun w ↦ G (x, w)) (v + κ * t)) * deriv (fun w ↦ G (x, w)) (v + κ * t) = 0
  rw [sub_mul, div_mul_cancel₀ _ (hGv_pos x (v + κ * t)).ne']; ring

/-- **Proposition ( (i), general spatially inhomogeneous 1D)**: for any flux
$g : \mathbb{R} \to \mathbb{R}$ and differentiable initial datum $G(x, v)$ with `IsCdf (G (x, ·))`
and $\partial_v G > 0$ everywhere, infinitely many drifts $m_\kappa$ ($\kappa > 0$) solve
`IsScalarCDFTransportOn g (m κ) G T (F κ)` and preserve `IsCdf (F κ t x)`. -/
theorem prop_special_i_inhomogeneous_1D {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ∀ x, IsCdf (fun v ↦ G (x, v))) (hG_diff : Differentiable ℝ G)
    (hGv_pos : ∀ x v, 0 < deriv (fun w ↦ G (x, w)) v) (T : ℝ) :
    let m : ℝ → ℝ → ℝ × ℝ → ℝ := fun κ t p ↦
      -κ - deriv g p.2 * deriv (fun y ↦ G (y, p.2 + κ * t)) p.1 /
        deriv (fun w ↦ G (p.1, w)) (p.2 + κ * t)
    let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun κ t x v ↦ G (x, v + κ * t)
    Set.Infinite (Set.range fun κ : {κ : ℝ // 0 < κ} ↦ m κ.1) ∧
      ∀ κ > 0, IsScalarCDFTransportOn g (m κ) G T (F κ) ∧ ∀ t x, IsCdf (F κ t x) := by
  intro m F
  refine ⟨(Set.infinite_range_of_injective
      fun (a b : ℕ) (h : m ((a : ℝ) + 1) = m ((b : ℝ) + 1)) ↦ by
        have := congrFun (congrFun h 0) (0, 0)
        dsimp [m] at this; simp only [mul_zero, add_zero] at this
        exact Nat.cast_injective (R := ℝ) (by linarith : (a : ℝ) = b)).mono
      (Set.range_subset_iff.mpr fun n : ℕ ↦ ⟨⟨(n : ℝ) + 1, by positivity⟩, rfl⟩),
    fun κ _ ↦ ⟨⟨fun x v ↦ by simp [F],
      (show Differentiable ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F κ q.1 q.2.1 q.2.2) from
        fun q ↦ (prop_special_i_shift_aux hG hG_diff κ q.1 q.2.1 q.2.2).1).continuous.continuousOn,
      fun t _ x v ↦ ?_⟩, fun t x ↦ (prop_special_i_shift_aux hG hG_diff κ t x 0).2.2.2⟩⟩
  obtain ⟨hd, hdt, hdv, _⟩ := prop_special_i_shift_aux hG hG_diff κ t x v
  refine ⟨hd, ?_⟩
  rw [hdt, hdv]
  change deriv (fun w ↦ G (x, w)) (v + κ * t) * κ +
    deriv g v * deriv (fun y ↦ G (y, v + κ * t)) x +
    (-κ - deriv g v * deriv (fun y ↦ G (y, v + κ * t)) x /
      deriv (fun w ↦ G (x, w)) (v + κ * t)) * deriv (fun w ↦ G (x, w)) (v + κ * t) = 0
  rw [sub_mul, div_mul_cancel₀ _ (hGv_pos x (v + κ * t)).ne']; ring

private lemma contDiff_prop_special_i_den {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G : X × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (κ : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × (X × ℝ) ↦ deriv (fun w ↦ G (q.2.1, w)) (q.2.2 + κ * q.1)) := by
  have harg : ContDiff ℝ 1 (fun q : ℝ × (X × ℝ) ↦ (q.2.1, q.2.2 + κ * q.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_const.mul contDiff_fst))
  rw [show (fun q : ℝ × (X × ℝ) ↦ deriv (fun w ↦ G (q.2.1, w)) (q.2.2 + κ * q.1)) =
      fun q ↦ fderiv ℝ G (q.2.1, q.2.2 + κ * q.1) ((0 : X), (1 : ℝ)) from
    funext fun q ↦ (fderiv_prod_snd_one' (hG.differentiable (by simp) _)).symm]
  exact ((hG.fderiv_right (m := 1) (by norm_num)).comp harg).clm_apply
    (contDiff_const (c := ((0 : X), (1 : ℝ))))

/-- **Well-posedness regularity for Proposition ( (i), $d$-D)**: whenever
$g \in C^2$, $G \in C^2$, and $\partial_v G > 0$ everywhere, the drift $m_\kappa$ constructed in
`prop_special_i_inhomogeneous` is $C^1$ everywhere on $\mathbb{R} \times \mathbb{R}^d \times
\mathbb{R}$. -/
theorem contDiff_prop_special_i_drift {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hG : ContDiff ℝ 2 G)
    (hGv_pos : ∀ x v, 0 < deriv (fun w ↦ G (x, w)) v) (κ : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      -κ - fderiv ℝ (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1 (deriv g q.2.2) /
        deriv (fun w ↦ G (q.2.1, w)) (q.2.2 + κ * q.1)) := by
  have harg : ContDiff ℝ 1 (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      (q.2.1, q.2.2 + κ * q.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_const.mul contDiff_fst))
  have hnum : ContDiff ℝ 1 (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
      fderiv ℝ (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1 (deriv g q.2.2)) := by
    rw [show (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
        fderiv ℝ (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1 (deriv g q.2.2)) =
        fun q ↦ fderiv ℝ G (q.2.1, q.2.2 + κ * q.1) (deriv g q.2.2, (0 : ℝ)) from
      funext fun q ↦ (fderiv_prod_fst_apply' (hG.differentiable (by simp) _) _).symm]
    exact ((hG.fderiv_right (m := 1) (by norm_num)).comp harg).clm_apply
      (((contDiff_one_deriv'' hg).comp (contDiff_snd.comp contDiff_snd)).prodMk contDiff_const)
  exact (contDiff_const (c := -κ)).sub
    (hnum.div (contDiff_prop_special_i_den hG κ) fun q ↦ (hGv_pos q.2.1 (q.2.2 + κ * q.1)).ne')

/-- **Well-posedness regularity for Proposition ( (i), 1D)**: whenever
$g \in C^2$, $G \in C^2$, and $\partial_v G > 0$ everywhere, the 1D drift $m_\kappa$ constructed
in `prop_special_i_inhomogeneous_1D` is $C^1$ everywhere on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem contDiff_prop_special_i_drift_1D {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hG : ContDiff ℝ 2 G)
    (hGv_pos : ∀ x v, 0 < deriv (fun w ↦ G (x, w)) v) (κ : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      -κ - deriv g q.2.2 * deriv (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1 /
        deriv (fun w ↦ G (q.2.1, w)) (q.2.2 + κ * q.1)) := by
  have harg : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ (q.2.1, q.2.2 + κ * q.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add (contDiff_const.mul contDiff_fst))
  have hGx : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      deriv (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1) := by
    rw [show (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun y ↦ G (y, q.2.2 + κ * q.1)) q.2.1) =
        fun q ↦ fderiv ℝ G (q.2.1, q.2.2 + κ * q.1) ((1 : ℝ), (0 : ℝ)) from
      funext fun q ↦ (fderiv_prod_fst_one' (hG.differentiable (by simp) _)).symm]
    exact ((hG.fderiv_right (m := 1) (by norm_num)).comp harg).clm_apply
      (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))
  exact (contDiff_const (c := -κ)).sub
    ((((contDiff_one_deriv'' hg).comp (contDiff_snd.comp contDiff_snd)).mul hGx).div
      (contDiff_prop_special_i_den hG κ) fun q ↦ (hGv_pos q.2.1 (q.2.2 + κ * q.1)).ne')

private lemma gronwallBound_zero_le' {K ε τ : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε τ ≤ ε * τ * Real.exp (K * τ) := by
  unfold gronwallBound; split_ifs with hK0
  · simp [hK0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(K * τ)))
      (Real.exp_pos (K * τ)).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    calc 0 * Real.exp (K * τ) + ε / K * (Real.exp (K * τ) - 1)
      _ = ε / K * (Real.exp (K * τ) - 1) := by ring
      _ ≤ ε / K * (K * τ * Real.exp (K * τ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hKpos.le)
      _ = ε * τ * Real.exp (K * τ) := by field_simp

private lemma charFieldProd_burgers_regularity {m : ℝ → ℝ × ℝ → ℝ} {T L_m : ℝ} (hT : 0 ≤ T)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m) :
    ContinuousOn (Function.uncurry (charFieldProd burgersFlux m)) (Icc 0 T ×ˢ univ) ∧
    (∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (charFieldProd burgersFlux m τ)) ∧
    (∀ k : ℕ, (k : ℕ∞) ≤ 1 → ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (charFieldProd burgersFlux m q.1) q.2)
      (Icc 0 T ×ˢ univ)) ∧
    (∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ,
      ‖charFieldProd burgersFlux m τ p - charFieldProd burgersFlux m τ q‖ ≤
        (1 + L_m) * ‖p - q‖) := by
  have hLm : 0 ≤ L_m := (norm_nonneg (fderiv ℝ (m 0) (0, 0))).trans (hm_lip 0 ⟨le_rfl, hT⟩ (0, 0))
  have hV_eq : ∀ τ, charFieldProd burgersFlux m τ = fun p : ℝ × ℝ ↦ (p.2, m τ p) := fun τ ↦
    funext fun p ↦ by simp [charFieldProd_apply, deriv_burgersFlux]
  have hV_cont : ContinuousOn (Function.uncurry (charFieldProd burgersFlux m))
      (Icc 0 T ×ˢ univ) := by
    rw [show Function.uncurry (charFieldProd burgersFlux m) =
        fun q : ℝ × (ℝ × ℝ) ↦ (q.2.2, Function.uncurry m q) from
      funext fun q ↦ by simp [Function.uncurry, charFieldProd_apply, deriv_burgersFlux]]
    exact (continuous_snd.comp continuous_snd).continuousOn.prodMk hm_cont
  have hV_fd_cont : ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (charFieldProd burgersFlux m q.1) q.2)
      (Icc 0 T ×ˢ univ) := by
    refine ((continuousOn_const (c := (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ))).add (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous.comp_continuousOn hm_fderiv_cont)).congr
      fun q hq ↦ ?_
    have hprod : HasFDerivAt (charFieldProd burgersFlux m q.1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ (m q.1) q.2)) q.2 := by
      rw [hV_eq q.1]
      exact (hasFDerivAt_snd (𝕜 := ℝ)).prodMk
        ((hm_smooth q.1 hq.1).differentiable (by simp) q.2).hasFDerivAt
    rw [hprod.fderiv]; exact ContinuousLinearMap.ext fun w ↦ Prod.ext (by simp) (by simp)
  refine ⟨hV_cont, fun τ hτ ↦ by rw [hV_eq τ]; exact contDiff_snd.prodMk (hm_smooth τ hτ),
    fun k hk ↦ ?_, fun τ hτ p q ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk : k ≤ 1) with rfl | rfl
    · rw [show (fun q : ℝ × (ℝ × ℝ) ↦
            iteratedFDeriv ℝ 0 (charFieldProd burgersFlux m q.1) q.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
            Function.uncurry (charFieldProd burgersFlux m) from funext fun _ ↦ rfl]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hV_cont
    · rw [show (fun q : ℝ × (ℝ × ℝ) ↦
            iteratedFDeriv ℝ 1 (charFieldProd burgersFlux m q.1) q.2) =
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
            (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (charFieldProd burgersFlux m q.1) q.2) from
          funext fun _ ↦ ContinuousMultilinearMap.ext fun _ ↦ by simp [iteratedFDeriv_one_apply]]
      exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hV_fd_cont
  · have hm_diff := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hm_smooth τ hτ).differentiable (by simp) z) (fun z _ ↦ hm_lip τ hτ z)
      (mem_univ q) (mem_univ p)
    have hv : |p.2 - q.2| ≤ ‖p - q‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
    rw [hV_eq τ, Prod.norm_def]
    exact max_le (by change |p.2 - q.2| ≤ (1 + L_m) * ‖p - q‖; nlinarith [norm_nonneg (p - q)])
      (hm_diff.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

private lemma deriv_GSt1D_space (x v : ℝ) :
    deriv (fun y ↦ GSt1D y v) x = (Real.cos x / 4) *
      (cdf (gaussianReal 0 1) (v ^ 5 + 1) - cdf (gaussianReal 0 1) (v ^ 5 - 1)) := by
  have hd := (((hasDerivAt_const x (1 / 2 : ℝ)).sub
    ((Real.hasDerivAt_sin x).div_const 4)).mul_const (cdf (gaussianReal 0 1) (v ^ 5 - 1))).add
    (((hasDerivAt_const x (1 / 2 : ℝ)).add ((Real.hasDerivAt_sin x).div_const 4)).mul_const
      (cdf (gaussianReal 0 1) (v ^ 5 + 1)))
  rw [show (fun y ↦ GSt1D y v) = ((fun y : ℝ ↦ ((fun _ : ℝ ↦ (1 / 2 : ℝ)) -
      fun w ↦ Real.sin w / 4) y * cdf (gaussianReal 0 1) (v ^ 5 - 1)) + fun y : ℝ ↦
      ((fun _ : ℝ ↦ (1 / 2 : ℝ)) + fun w ↦ Real.sin w / 4) y *
        cdf (gaussianReal 0 1) (v ^ 5 + 1)) from rfl, hd.deriv]
  ring

private lemma deriv_GSt1D_vel_le (x v : ℝ) :
    0 ≤ deriv (fun w ↦ GSt1D x w) v ∧ deriv (fun w ↦ GSt1D x w) v ≤ 10 * v ^ 4 := by
  let R : ℝ := (1 / 2 - Real.sin x / 4) * gaussianPDFReal 0 1 (v ^ 5 - 1) +
    (1 / 2 + Real.sin x / 4) * gaussianPDFReal 0 1 (v ^ 5 + 1)
  have hdv_eq : deriv (fun w ↦ GSt1D x w) v = 5 * v ^ 4 * R :=
    ((((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (v ^ 5 - 1)).comp v
      ((hasDerivAt_pow 5 v).sub_const 1)).const_mul (1 / 2 - Real.sin x / 4)).add
      (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (v ^ 5 + 1)).comp v
        ((hasDerivAt_pow 5 v).add_const 1)).const_mul (1 / 2 + Real.sin x / 4))
      |>.congr_deriv (by dsimp [R]; ring)).deriv
  have hpdf_le1 : ∀ z : ℝ, gaussianPDFReal 0 1 z ≤ 1 := fun z ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact (mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])))
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])) (Real.exp_pos _).le zero_le_one
      ).trans_eq (one_mul 1)
  have hR_nn : 0 ≤ R := add_nonneg
    (mul_nonneg (by linarith [Real.sin_le_one x]) (gaussianPDFReal_nonneg 0 1 _))
    (mul_nonneg (by linarith [Real.neg_one_le_sin x]) (gaussianPDFReal_nonneg 0 1 _))
  have hR_le : R ≤ 2 := by
    have h1 := (mul_le_mul (by linarith [Real.neg_one_le_sin x] : 1 / 2 - Real.sin x / 4 ≤ 1)
      (hpdf_le1 (v ^ 5 - 1)) (gaussianPDFReal_nonneg 0 1 _) zero_le_one).trans_eq (one_mul 1)
    have h2 := (mul_le_mul (by linarith [Real.sin_le_one x] : 1 / 2 + Real.sin x / 4 ≤ 1)
      (hpdf_le1 (v ^ 5 + 1)) (gaussianPDFReal_nonneg 0 1 _) zero_le_one).trans_eq (one_mul 1)
    dsimp only [R]; linarith
  rw [hdv_eq]
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by ring)⟩

private lemma burgers_flow_bounds {m : ℝ → ℝ × ℝ → ℝ} {T L_m M : ℝ} (hT : 0 < T)
    (hLm : 0 ≤ L_m) (hM : 0 ≤ M)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m)
    (hm0 : ∀ τ ∈ Icc 0 T, |m τ (0, 0)| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ht_small : L_m * Real.exp ((1 + L_m) * T) * t ≤ 1 / 2) :
    let V_f := charFieldProd burgersFlux m
    Differentiable ℝ (fun w ↦ ODE.nonautFlow V_f 0 T t (0, w) 0) ∧
      ‖ODE.nonautFlow V_f 0 T t (0, 0) 0‖ ≤ M * Real.exp ((1 + L_m) * T) * t ∧
      (deriv (fun w ↦ ODE.nonautFlow V_f 0 T t (0, w) 0) 0).1 ≤ -(t / 2) ∧
      (deriv (fun w ↦ ODE.nonautFlow V_f 0 T t (0, w) 0) 0).2 ≤ Real.exp ((1 + L_m) * T) := by
  intro V_f
  obtain ⟨hVf_cont, hVf_cd, hVf_iter, hVf_lip⟩ :=
    charFieldProd_burgers_regularity hT.le hm_cont hm_smooth hm_fderiv_cont hm_lip
  have hV_eq : ∀ τ, V_f τ = fun p : ℝ × ℝ ↦ (p.2, m τ p) := fun τ ↦
    funext fun p ↦ by simp [V_f, charFieldProd_apply, deriv_burgersFlux]
  let E_T : ℝ := Real.exp ((1 + L_m) * T)
  let P_full : ℝ × ℝ → C(Icc (0 : ℝ) T, ℝ × ℝ) := fun p ↦
    ⟨fun τ : Icc (0 : ℝ) T ↦ ODE.nonautFlow V_f 0 T t p τ,
      (ODE.continuousOn_nonautFlow ht hVf_cont hVf_lip p).comp_continuous continuous_subtype_val
        fun τ ↦ τ.2⟩
  have hP_full_cd : ContDiff ℝ 1 P_full := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht
    hVf_cont (by simpa using hVf_cd) (by simpa using hVf_iter) hVf_lip
  let P : ℝ → C(Icc (0 : ℝ) T, ℝ × ℝ) := fun w ↦ P_full (0, w)
  have hP_cd : ContDiff ℝ 1 P := hP_full_cd.comp (contDiff_const.prodMk contDiff_id)
  let Φ : ℝ → ℝ → ℝ × ℝ := fun τ w ↦ ODE.nonautFlow V_f 0 T t (0, w) τ
  have hΦ_diff : ∀ τ ∈ Icc 0 T, ∀ w, HasDerivAt (Φ τ) (deriv (Φ τ) w) w := fun τ hτ w ↦
    (((ContinuousMap.evalCLM ℝ (⟨τ, hτ⟩ : Icc (0 : ℝ) T) :
      C(Icc (0 : ℝ) T, ℝ × ℝ) →L[ℝ] ℝ × ℝ).contDiff.comp hP_cd).differentiable
        (by simp) w).hasDerivAt
  let u : ℝ → ℝ × ℝ := fun τ ↦ deriv (Φ τ) 0
  have hu_cont : ContinuousOn u (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr <|
    (fderiv ℝ P 0 (1 : ℝ)).continuous.congr fun τ ↦
      ((ContinuousMap.evalCLM ℝ τ : C(Icc (0 : ℝ) T, ℝ × ℝ) →L[ℝ] ℝ × ℝ).hasFDerivAt.comp_hasDerivAt
        0 ((hP_cd.differentiable (by simp) 0).hasDerivAt)).deriv.symm
  have hderiv_Φ_le : ∀ s ∈ Icc 0 T, ∀ w, ‖deriv (Φ s) w‖ ≤ E_T := fun s hs w ↦ by
    have hΨ_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ ODE.nonautFlow V_f 0 T t p s) (0, w) :=
      ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (0 : ℝ) T) :
        C(Icc (0 : ℝ) T, ℝ × ℝ) →L[ℝ] ℝ × ℝ).contDiff.comp hP_full_cd).differentiable
          (by simp) (0, w)
    have hchain := hΨ_diff.hasFDerivAt.comp_hasDerivAt w
      ((hasDerivAt_const w (0 : ℝ)).prodMk (hasDerivAt_id w))
    have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by rw [Prod.norm_def]; norm_num
    rw [show deriv (Φ s) w = fderiv ℝ (fun p ↦ ODE.nonautFlow V_f 0 T t p s) (0, w) (0, 1) from
      hchain.deriv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [h01, mul_one]
      exact (ODE.norm_fderiv_nonautFlow_le ht hs hVf_cont hVf_lip (0, w)).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1, ht.2],
          by linarith [hs.2, ht.1]⟩) (by linarith))))
  have hγ_le : ‖Φ 0 0‖ ≤ M * E_T * t := by
    let F₂ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun τ p ↦ V_f τ p - V_f τ (0, 0)
    have hF₂_cont : ContinuousOn (Function.uncurry F₂) (Icc 0 T ×ˢ univ) := hVf_cont.sub
      (hVf_cont.comp (continuous_fst.prodMk (continuous_const (y := ((0 : ℝ), (0 : ℝ))))
        ).continuousOn fun q hq ↦ ⟨hq.1, mem_univ _⟩)
    have hF₂_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, ‖F₂ τ p - F₂ τ q‖ ≤ (1 + L_m) * ‖p - q‖ :=
      fun τ hτ p q ↦ by
        rw [show F₂ τ p - F₂ τ q = V_f τ p - V_f τ q by dsimp [F₂]; abel]
        exact hVf_lip τ hτ p q
    have hF₂_zero : ODE.nonautFlow F₂ 0 T t (0, 0) 0 = (0, 0) :=
      ((ODE.eq_nonautFlow_of_hasDerivAt ht hF₂_cont hF₂_lip (γ := fun _ ↦ (0, 0))
        continuousOn_const rfl fun τ _ ↦ by
          simpa [F₂] using hasDerivAt_const τ ((0 : ℝ), (0 : ℝ))) ⟨le_rfl, hT.le⟩).symm
    have hdist := ODE.dist_nonautFlow_le ht ⟨le_rfl, hT.le⟩ hVf_cont hVf_lip hF₂_cont hF₂_lip
      (fun τ hτ p ↦ by
        rw [show V_f τ p - F₂ τ p = V_f τ (0, 0) by dsimp [F₂]; abel, hV_eq τ, Prod.norm_def]
        simpa [Real.norm_eq_abs] using hm0 τ hτ) (0, 0) (0, 0)
    rw [hF₂_zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right, dist_self, zero_sub,
      abs_neg, abs_of_nonneg ht.1] at hdist
    exact (hdist.trans (gronwallBound_zero_le' (by linarith) hM)).trans (by
      rw [mul_assoc, mul_comm t (Real.exp ((1 + L_m) * t)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith))) hM) ht.1)
  have hcont_pair : ∀ τ ∈ Icc 0 T,
      ContinuousOn (fun s ↦ ((u s).2, fderiv ℝ (m s) (Φ s 0) (u s))) (uIcc t τ) := fun τ hτ ↦
    (continuous_snd.comp_continuousOn (hu_cont.mono (uIcc_subset_Icc ht hτ))).prodMk
      ((hm_fderiv_cont.comp ((continuousOn_id (s := uIcc t τ)).prodMk
        ((ODE.continuousOn_nonautFlow ht hVf_cont hVf_lip (0, 0)).mono (uIcc_subset_Icc ht hτ)))
        fun s hs ↦ ⟨uIcc_subset_Icc ht hτ hs, mem_univ _⟩).clm_apply
        (hu_cont.mono (uIcc_subset_Icc ht hτ)))
  have hu_int : ∀ τ ∈ Icc 0 T,
      u τ = (0, 1) + ∫ s in t..τ, ((u s).2, fderiv ℝ (m s) (Φ s 0) (u s)) := fun τ hτ ↦ by
    have hcont_F : ∀ w, ContinuousOn (fun s ↦ V_f s (Φ s w)) (uIcc t τ) := fun w ↦
      hVf_cont.comp ((continuousOn_id (s := uIcc t τ)).prodMk
        ((ODE.continuousOn_nonautFlow ht hVf_cont hVf_lip (0, w)).mono (uIcc_subset_Icc ht hτ)))
        fun s hs ↦ ⟨uIcc_subset_Icc ht hτ hs, mem_univ _⟩
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun w s ↦ V_f s (Φ s w))
      (F' := fun w s ↦ ((deriv (Φ s) w).2, fderiv ℝ (m s) (Φ s w) (deriv (Φ s) w)))
      (bound := fun _ ↦ max E_T (L_m * E_T))
      (Ioo_mem_nhds (by linarith : (-1 : ℝ) < 0) (by linarith : (0 : ℝ) < 1))
      (Eventually.of_forall fun w ↦
        ((hcont_F w).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (hcont_F 0).intervalIntegrable
      (((hcont_pair τ hτ).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun s hs w _ ↦ by
        have hs0 : s ∈ Icc 0 T := uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hs)
        have h1 : |(deriv (Φ s) w).2| ≤ E_T :=
          (Real.norm_eq_abs _ ▸ norm_snd_le (deriv (Φ s) w)).trans (hderiv_Φ_le s hs0 w)
        have h2 : |fderiv ℝ (m s) (Φ s w) (deriv (Φ s) w)| ≤ L_m * E_T :=
          (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hm_lip s hs0 (Φ s w)) (hderiv_Φ_le s hs0 w) (norm_nonneg _) hLm)
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _)))
      intervalIntegrable_const (Eventually.of_forall fun s hs w _ ↦ by
        have hs0 : s ∈ Icc 0 T := uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hs)
        have hdΦ := hΦ_diff s hs0 w
        rw [show (fun z ↦ V_f s (Φ s z)) = fun z ↦ ((Φ s z).2, m s (Φ s z)) from
          funext fun z ↦ by rw [hV_eq s]]
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt w hdΦ).prodMk
          (((hm_smooth s hs0).differentiable (by simp) (Φ s w)).hasFDerivAt.comp_hasDerivAt
            w hdΦ))).2
    exact ((((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).add
      hleib).congr_of_eventuallyEq (Eventually.of_forall fun w ↦
        ODE.nonautFlow_eq_integral ht hVf_cont hVf_lip (0, w) hτ)).deriv
  have heta_ge : ∀ τ ∈ Icc 0 t, (1 / 2 : ℝ) ≤ (u τ).2 := fun τ hτ ↦ by
    have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
    have heq := congrArg Prod.snd (hu_int τ hτT)
    change (u τ).2 = 1 + (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (∫ s in t..τ, ((u s).2, fderiv ℝ (m s) (Φ s 0) (u s))) at heq
    rw [← (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm
      (hcont_pair τ hτT).intervalIntegrable] at heq
    change (u τ).2 = 1 + ∫ s in t..τ, fderiv ℝ (m s) (Φ s 0) (u s) at heq
    have hbd : ‖∫ s in t..τ, fderiv ℝ (m s) (Φ s 0) (u s)‖ ≤ L_m * E_T * t :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (C := L_m * E_T) fun s hs ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hm_lip s (uIcc_subset_Icc ht hτT (uIoc_subset_uIcc hs)) _)
            (hderiv_Φ_le s (uIcc_subset_Icc ht hτT (uIoc_subset_uIcc hs)) 0)
            (norm_nonneg _) hLm)).trans
        (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (sub_nonpos.mpr hτ.2)]; linarith [hτ.1])
          (mul_nonneg hLm (Real.exp_pos _).le))
    rw [Real.norm_eq_abs] at hbd; linarith [(abs_le.mp hbd).1]
  have hxi_le : (u 0).1 ≤ -(t / 2) := by
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have heq := congrArg Prod.fst (hu_int 0 h0T)
    change (u 0).1 = 0 + (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (∫ s in t..0, ((u s).2, fderiv ℝ (m s) (Φ s 0) (u s))) at heq
    rw [← (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm
      (hcont_pair 0 h0T).intervalIntegrable, zero_add] at heq
    change (u 0).1 = ∫ s in t..0, (u s).2 at heq
    rw [intervalIntegral.integral_symm 0 t] at heq
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1 intervalIntegrable_const
      ((continuous_snd.comp_continuousOn (hu_cont.mono
        (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))).intervalIntegrable)
      heta_ge
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    dsimp only [Function.comp_def] at hmono
    linarith
  exact ⟨fun w ↦ (hΦ_diff 0 ⟨le_rfl, hT.le⟩ w).differentiableAt, hγ_le, hxi_le,
    (le_abs_self (u 0).2).trans
      ((Real.norm_eq_abs _ ▸ norm_snd_le (u 0)).trans (hderiv_Φ_le 0 ⟨le_rfl, hT.le⟩ 0))⟩

/-- **Sharpness of $\partial_v G > 0$ in Proposition ( (i))**: for the
smooth initial CDF `GSt1D` ($C^\infty$, $\partial_v G_{st}(x, 0) = 0$, $\partial_x G_{st}(0, 0) >
0$) and Burgers flux $g(v) = v^2 / 2$, **no** $C^1$ drift $m : \mathbb{R} \to \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$ with uniformly bounded spatial Fréchet derivative on $[0, T] \times
\mathbb{R}^2$ preserves `IsCdf` along `nonautTransportSol burgersFlux m G T` for small $t > 0$.
-/
theorem prop_special_i_degenerate_counterexample {m : ℝ → ℝ × ℝ → ℝ} {T L_m : ℝ} (hT : 0 < T)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m) :
    let G : ℝ × ℝ → ℝ := Function.uncurry GSt1D
    ContDiff ℝ ∞ G ∧ (∀ x, IsCdf (GSt1D x)) ∧
      IsScalarCDFTransportOn burgersFlux m G T (nonautTransportSol burgersFlux m G T) ∧
      ∃ t₁ ∈ Ioo 0 T, ∀ t ∈ Ioo 0 t₁,
        deriv (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) 0 < 0 ∧
          ¬ IsCdf (nonautTransportSol burgersFlux m G T t 0) := by
  intro G
  obtain ⟨hG_cd, hcdf_x, _, _, _, _, hdx_0, _, _⟩ :=
    rem_pos_st_inviscid_witness contDiff_burgersFlux'
      (by rw [deriv_deriv_burgersFlux]; exact zero_lt_one)
  have hG_diff : Differentiable ℝ G := hG_cd.differentiable (by simp)
  have hLm : 0 ≤ L_m :=
    (norm_nonneg (fderiv ℝ (m 0) (0, 0))).trans (hm_lip 0 ⟨le_rfl, hT.le⟩ (0, 0))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun τ : ℝ ↦ Function.uncurry m (τ, ((0 : ℝ), (0 : ℝ))))
    (hm_cont.comp (continuous_id.prodMk
      (continuous_const : Continuous fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ)))).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hm0 : ∀ τ ∈ Icc 0 T, |m τ (0, 0)| ≤ M := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hM₀ τ hτ).trans (le_max_left _ _)
  have hΦ_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
  have hdx_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ GSt1D y p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ GSt1D y p.2) p.1) = fun p ↦ (Real.cos p.1 / 4) *
        (cdf (gaussianReal 0 1) (p.2 ^ 5 + 1) - cdf (gaussianReal 0 1) (p.2 ^ 5 - 1)) from
      funext fun p ↦ deriv_GSt1D_space p.1 p.2]
    exact ((Real.continuous_cos.comp continuous_fst).div_const 4).mul
      ((hΦ_cont.comp ((continuous_snd.pow 5).add continuous_const)).sub
        (hΦ_cont.comp ((continuous_snd.pow 5).sub continuous_const)))
  let c₀ : ℝ := deriv (fun y ↦ GSt1D y 0) 0
  have hc₀_pos : 0 < c₀ := hdx_0
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp
    ((hdx_cont.tendsto (0, 0)).eventually (Ioi_mem_nhds (half_lt_self hc₀_pos)))
  let E_T : ℝ := Real.exp ((1 + L_m) * T)
  have hET_pos : 0 < E_T := Real.exp_pos _
  let B : ℝ := M * E_T
  have hB_nn : 0 ≤ B := mul_nonneg hM hET_pos.le
  let t₁ : ℝ := min (T / 2) (min (1 / (2 * (L_m * E_T + 1)))
    (min (δ₁ / (2 * (B + 1))) (min 1 (c₀ / (8 * (10 * E_T * B ^ 4 + 1))))))
  refine ⟨hG_cd, hcdf_x, isScalarCDFTransportOn_nonautTransportSol hT.le contDiff_burgersFlux'
      (fun v ↦ by rw [deriv_deriv_burgersFlux]) hm_cont hm_smooth hm_fderiv_cont hm_lip
      hG_diff,
    t₁, ⟨by positivity, (min_le_left _ _).trans_lt (half_lt_self hT)⟩, fun t ht ↦ ?_⟩
  have ht_icc : t ∈ Icc 0 T :=
    ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le.trans (half_le_self hT.le)⟩
  have ht_lm : t ≤ 1 / (2 * (L_m * E_T + 1)) :=
    ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_small : L_m * E_T * t ≤ 1 / 2 :=
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) ht_lm ht.1.le (by positivity)).trans_eq
      (by have hden : L_m * E_T + 1 ≠ 0 := by positivity
          field_simp)
  obtain ⟨hsol_diff, hγ_le, hu₁_le, hu₂_le⟩ := burgers_flow_bounds hT hLm hM hm_cont hm_smooth
    hm_fderiv_cont hm_lip hm0 ht_icc ht_small
  let p₀ := ODE.nonautFlow (charFieldProd burgersFlux m) 0 T t (0, 0) 0
  let u₀ := deriv (fun w ↦ ODE.nonautFlow (charFieldProd burgersFlux m) 0 T t (0, w) 0) 0
  have hp₀_ball : dist p₀ (0, 0) < δ₁ := by
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, dist_zero_right]
    have hdel : t < δ₁ / (2 * (B + 1)) :=
      ht.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hlt := hγ_le.trans_lt ((by nlinarith [ht.1.le] : M * E_T * t ≤ (B + 1) * t).trans_lt
      (mul_lt_mul_of_pos_left hdel (by positivity)))
    linarith [show (B + 1) * (δ₁ / (2 * (B + 1))) = δ₁ / 2 by
      have hden : B + 1 ≠ 0 := by positivity
      field_simp]
  have hdx_ge : c₀ / 2 ≤ deriv (fun y ↦ GSt1D y p₀.2) p₀.1 := (hball hp₀_ball).le
  have hF_deriv : HasDerivAt (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w)
      (fderiv ℝ G p₀ u₀) 0 := by
    rw [show (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) =
        fun w ↦ G (ODE.nonautFlow (charFieldProd burgersFlux m) 0 T t (0, w) 0) from
      funext fun w ↦ nonautTransportSol_apply burgersFlux m G T t 0 w]
    exact (hG_diff p₀).hasFDerivAt.comp_hasDerivAt
      (f := fun w ↦ ODE.nonautFlow (charFieldProd burgersFlux m) 0 T t (0, w) 0) 0
      (hsol_diff 0).hasDerivAt
  have hd_eq : deriv (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) 0 =
      u₀.1 * deriv (fun y ↦ GSt1D y p₀.2) p₀.1 + u₀.2 * deriv (fun w ↦ GSt1D p₀.1 w) p₀.2 := by
    rw [hF_deriv.deriv]
    conv_lhs => arg 2; rw [show u₀ = u₀.1 • ((1 : ℝ), (0 : ℝ)) + u₀.2 • ((0 : ℝ), (1 : ℝ)) from
      by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      show p₀ = (p₀.1, p₀.2) from rfl,
      fderiv_prod_fst_one' (hG_diff (p₀.1, p₀.2)), fderiv_prod_snd_one' (hG_diff (p₀.1, p₀.2))]
    rfl
  have hterm1 : u₀.1 * deriv (fun y ↦ GSt1D y p₀.2) p₀.1 ≤ -(c₀ / 4) * t :=
    (mul_le_mul_of_nonneg_right hu₁_le (by linarith)).trans (by nlinarith [ht.1.le, hdx_ge])
  obtain ⟨hdv_nn, hdv_le⟩ := deriv_GSt1D_vel_le p₀.1 p₀.2
  have hp2_4 : p₀.2 ^ 4 ≤ B ^ 4 * t ^ 4 := by
    have hp2_sq : p₀.2 ^ 2 ≤ (B * t) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hB_nn ht.1.le)]
      exact (Real.norm_eq_abs _ ▸ norm_snd_le p₀).trans hγ_le)
    nlinarith [sq_nonneg p₀.2, sq_nonneg (B * t)]
  have ht_le1 : t ≤ 1 := ht.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have ht_c0 : t ≤ c₀ / (8 * (10 * E_T * B ^ 4 + 1)) := ht.2.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have ht_cube : t ^ 3 ≤ t := by
    have : t ^ 2 ≤ t := by nlinarith [ht.1.le]
    nlinarith [ht.1.le]
  have hcoeff_lt : 10 * E_T * B ^ 4 * t ^ 3 ≤ c₀ / 8 :=
    (mul_le_mul_of_nonneg_left ht_cube (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.1.le).trans
        ((mul_le_mul_of_nonneg_left ht_c0 (by positivity)).trans_eq
          (by have hden : 10 * E_T * B ^ 4 + 1 ≠ 0 := by positivity
              field_simp)))
  have hterm2 : u₀.2 * deriv (fun w ↦ GSt1D p₀.1 w) p₀.2 ≤ (c₀ / 8) * t :=
    calc u₀.2 * deriv (fun w ↦ GSt1D p₀.1 w) p₀.2
        ≤ E_T * (10 * p₀.2 ^ 4) := mul_le_mul hu₂_le hdv_le hdv_nn hET_pos.le
      _ ≤ E_T * (10 * (B ^ 4 * t ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2_4 (by norm_num)) hET_pos.le
      _ = (10 * E_T * B ^ 4 * t ^ 3) * t := by ring
      _ ≤ (c₀ / 8) * t := mul_le_mul_of_nonneg_right hcoeff_lt ht.1.le
  have hneg : deriv (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) 0 < 0 := by
    rw [hd_eq]; nlinarith [ht.1, hterm1, hterm2]
  refine ⟨hneg, fun hcdf ↦ hneg.not_ge ?_⟩
  have hF_diff_w : Differentiable ℝ (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) := by
    rw [show (fun w ↦ nonautTransportSol burgersFlux m G T t 0 w) =
        fun w ↦ G (ODE.nonautFlow (charFieldProd burgersFlux m) 0 T t (0, w) 0) from
      funext fun w ↦ nonautTransportSol_apply burgersFlux m G T t 0 w]
    exact hG_diff.comp hsol_diff
  exact (deriv_nonneg_iff_mono' hF_diff_w).mpr hcdf.monotone 0

private lemma lipschitz_of_norm_deriv_le {m : ℝ → ℝ → ℝ} {T L_m : ℝ}
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ v, ‖deriv (m τ) v‖ ≤ L_m) :
    ∀ τ ∈ Icc 0 T, ∀ x y : ℝ, ‖m τ x - m τ y‖ ≤ L_m * ‖x - y‖ := fun τ hτ x y ↦
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hm_smooth τ hτ).differentiable (by simp) z)
    (fun z _ ↦ by simpa [norm_deriv_eq_norm_fderiv] using hm_lip τ hτ z) (mem_univ y) (mem_univ x)

/-- **Proposition ( (ii), variational derivative `eq:charc_v`)**: for
spatially homogeneous $m(t, v)$ ($C^1$ in $v$, uniformly Lipschitz), the backward velocity flow
$V(\tau; t, v)$ satisfies $\partial_v V(0; t, v) =
\exp(-\int_0^t \partial_v m(\tau, V(\tau))\,d\tau) > 0$. -/
theorem prop_special_ii_deriv_flow_eq {m : ℝ → ℝ → ℝ} {T L_m : ℝ} (hT : 0 ≤ T)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_deriv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (m q.1) q.2) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ v, ‖deriv (m τ) v‖ ≤ L_m)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : ℝ) :
    let V : ℝ → ℝ := ODE.nonautFlow m 0 T t v
    HasDerivAt (fun w ↦ ODE.nonautFlow m 0 T t w 0)
      (Real.exp (-∫ τ in (0 : ℝ)..t, deriv (m τ) (V τ))) v ∧
      0 < deriv (fun w ↦ ODE.nonautFlow m 0 T t w 0) v := by
  intro V
  have hLm : 0 ≤ L_m := (norm_nonneg (deriv (m 0) 0)).trans (hm_lip 0 ⟨le_rfl, hT⟩ 0)
  have hm_lip' := lipschitz_of_norm_deriv_le hm_smooth hm_lip
  have hm_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k (m p.1) p.2)
        (Icc 0 T ×ˢ univ) := fun k hk ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk : k ≤ 1) with rfl | rfl
    · exact (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm.continuous.comp_continuousOn hm_cont
    · rw [show (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ 1 (m p.1) p.2) =
        fun p : ℝ × ℝ ↦ deriv (m p.1) p.2 •
          (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm (ContinuousLinearMap.id ℝ ℝ) from
        funext fun p ↦ ContinuousMultilinearMap.ext fun _ ↦ by
          simp [iteratedFDeriv_one_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]]
      exact hm_deriv_cont.smul continuousOn_const
  let P : ℝ → C(Icc (0 : ℝ) T, ℝ) := fun w ↦ ⟨fun τ : Icc (0 : ℝ) T ↦ ODE.nonautFlow m 0 T t w τ,
    (ODE.continuousOn_nonautFlow ht hm_cont hm_lip' w).comp_continuous continuous_subtype_val
      fun τ ↦ τ.2⟩
  have hP_cd : ContDiff ℝ 1 P := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht hm_cont
    (by simpa using hm_smooth) (by simpa using hm_iter) hm_lip'
  let Φ : ℝ → ℝ → ℝ := fun τ w ↦ ODE.nonautFlow m 0 T t w τ
  have hΦ_diff : ∀ τ ∈ Icc 0 T, ∀ w, HasDerivAt (Φ τ) (deriv (Φ τ) w) w := fun τ hτ w ↦
    (((ContinuousMap.evalCLM ℝ (⟨τ, hτ⟩ : Icc (0 : ℝ) T) :
      C(Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ).contDiff.comp hP_cd).differentiable (by simp) w).hasDerivAt
  have heval_eq : ∀ w τ (hτ : τ ∈ Icc 0 T),
      deriv (Φ τ) w = fderiv ℝ P w (1 : ℝ) ⟨τ, hτ⟩ := fun w τ hτ ↦
    ((ContinuousMap.evalCLM ℝ (⟨τ, hτ⟩ : Icc (0 : ℝ) T) :
      C(Icc (0 : ℝ) T, ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt w
      ((hP_cd.differentiable (by simp) w).hasDerivAt)).deriv
  let u : ℝ → ℝ := fun τ ↦ deriv (Φ τ) v
  have hu_cont : ContinuousOn u (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr <|
    (fderiv ℝ P v (1 : ℝ)).continuous.congr fun τ ↦ (heval_eq v τ.1 τ.2).symm
  have hu_int : ∀ τ ∈ Icc 0 T, u τ = 1 + ∫ s in t..τ, deriv (m s) (V s) * u s := fun τ hτ ↦ by
    have hcont_F : ∀ w, ContinuousOn (fun s ↦ m s (Φ s w)) (uIcc t τ) := fun w ↦
      hm_cont.comp ((continuousOn_id (s := uIcc t τ)).prodMk
        ((ODE.continuousOn_nonautFlow ht hm_cont hm_lip' w).mono (uIcc_subset_Icc ht hτ)))
        fun s hs ↦ ⟨uIcc_subset_Icc ht hτ hs, mem_univ _⟩
    have hcont_F' : ContinuousOn (fun s ↦ deriv (m s) (Φ s v) * deriv (Φ s) v) (uIcc t τ) :=
      (hm_deriv_cont.comp ((continuousOn_id (s := uIcc t τ)).prodMk
        ((ODE.continuousOn_nonautFlow ht hm_cont hm_lip' v).mono (uIcc_subset_Icc ht hτ)))
        fun s hs ↦ ⟨uIcc_subset_Icc ht hτ hs, mem_univ _⟩).mul
        (hu_cont.mono (uIcc_subset_Icc ht hτ))
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w s ↦ m s (Φ s w))
      (F' := fun w s ↦ deriv (m s) (Φ s w) * deriv (Φ s) w)
      (Ioo_mem_nhds (by linarith : v - 1 < v) (by linarith : v < v + 1))
      (Eventually.of_forall fun w ↦
        ((hcont_F w).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (hcont_F v).intervalIntegrable
      ((hcont_F'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun s hs w _ ↦ by
        have hs0 : s ∈ Icc 0 T := uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hs)
        have h2 : |deriv (Φ s) w| ≤ Real.exp (L_m * T) := by
          have hf := ODE.norm_fderiv_nonautFlow_le ht hs0 hm_cont hm_lip' w
          rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at hf
          exact hf.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨by linarith [hs0.1, ht.2], by linarith [hs0.2, ht.1]⟩) hLm))
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul (hm_lip s hs0 (Φ s w)) h2 (abs_nonneg _) hLm)
      intervalIntegrable_const (μ := volume) (Eventually.of_forall fun s hs w _ ↦
        ((hm_smooth s (uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hs))).differentiable (by simp) _
          |>.hasDerivAt).comp w (hΦ_diff s (uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hs)) w))).2
    have hcongr : ∀ w, Φ τ w = w + ∫ s in t..τ, m s (Φ s w) := fun w ↦
      ODE.nonautFlow_eq_integral ht hm_cont hm_lip' w hτ
    simpa [u, V] using (((hasDerivAt_id v).add hleib).congr_of_eventuallyEq
      (Eventually.of_forall hcongr)).deriv
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hu0 : u 0 = 1 := by simpa using hu_int 0 ht
    have hd0 : HasDerivAt (fun w ↦ ODE.nonautFlow m 0 T 0 w 0)
        (Real.exp (-∫ τ in (0 : ℝ)..0, deriv (m τ) (V τ))) v := by
      simpa [u, Φ, hu0] using hΦ_diff 0 ht v
    exact ⟨hd0, by rw [hd0.deriv]; exact Real.exp_pos _⟩
  · have hdm_cont : ContinuousOn (fun s ↦ deriv (m s) (V s)) (Icc 0 t) :=
      hm_deriv_cont.comp ((continuousOn_id (s := Icc 0 t)).prodMk
        ((ODE.continuousOn_nonautFlow ht hm_cont hm_lip' v).mono (Icc_subset_Icc_right ht.2)))
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ _⟩
    have hg_cont : ContinuousOn (fun s ↦ deriv (m s) (V s) * u s) (Icc 0 t) :=
      hdm_cont.mul (hu_cont.mono (Icc_subset_Icc_right ht.2))
    let I_fn : ℝ → ℝ := fun τ ↦ ∫ s in τ..t, deriv (m s) (V s)
    have hI_cont : ContinuousOn I_fn (Icc 0 t) :=
      uIcc_of_le ht_pos.le ▸ intervalIntegral.continuousOn_primitive_interval_left
        (uIcc_of_le ht_pos.le ▸ hdm_cont.integrableOn_Icc)
    have hI_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt I_fn (-deriv (m τ) (V τ)) τ := fun τ hτ ↦
      intervalIntegral.integral_hasDerivAt_left
        ((hdm_cont.mono (uIcc_of_le hτ.2.le ▸ Icc_subset_Icc_left hτ.1.le)).intervalIntegrable)
        ((hdm_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
        ((hdm_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
    have hu_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt u (deriv (m τ) (V τ) * u τ) τ := fun τ hτ ↦ by
      have hd := intervalIntegral.integral_hasDerivAt_right (a := t)
        ((hg_cont.mono
          (uIcc_subset_Icc ⟨ht_pos.le, le_rfl⟩ (Ioo_subset_Icc_self hτ))).intervalIntegrable)
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
        ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
      refine ((hasDerivAt_const τ 1).add hd).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Icc_mem_nhds hτ.1 hτ.2) fun r hr ↦ ?_) |>.congr_deriv (by ring)
      exact hu_int r ⟨hr.1, hr.2.trans ht.2⟩
    let J : ℝ → ℝ := fun τ ↦ u τ * Real.exp (I_fn τ)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope J (fun _ ↦ 0) ht_pos
      ((hu_cont.mono (Icc_subset_Icc_right ht.2)).mul
        (Real.continuous_exp.comp_continuousOn hI_cont))
      fun τ hτ ↦ ((hu_deriv τ hτ).mul (hI_deriv τ hτ).exp).congr_deriv (by ring)
    have hzero : (J t - J 0) / (t - 0) = 0 := hslope.symm
    rw [div_eq_zero_iff] at hzero
    have hJt0 : J t = J 0 := by linarith [hzero.resolve_right (sub_ne_zero.mpr ht_pos.ne')]
    have hu0_eq : u 0 = Real.exp (-I_fn 0) := by
      dsimp only [J] at hJt0
      rw [show u t = 1 by simpa using hu_int t ht, show I_fn t = 0 by simp [I_fn],
        Real.exp_zero, mul_one] at hJt0
      rw [Real.exp_neg, eq_inv_of_mul_eq_one_left hJt0.symm]
    exact ⟨hu0_eq ▸ hΦ_diff 0 ⟨le_rfl, hT⟩ v, by
      rw [show deriv (fun w ↦ ODE.nonautFlow m 0 T t w 0) v = u 0 from rfl, hu0_eq]
      exact Real.exp_pos _⟩

/-- **Proposition ( (ii), Grönwall growth bounds, `lines 414–424`)**: if
$|m(\tau, y)| \le C(\tau)(1 + |y|)$ on $[0, t]$ with $\int_0^t C(s)\,ds \le M$, then for
$v \ge e^M$ we have $(v + 1)e^{-M} - 1 \le V(0; t, v)$ and for $v \le -e^M$ we have
$V(0; t, v) \le (v - 1)e^{-M} + 1$. -/
theorem prop_special_ii_growth_bounds {m : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {t M v : ℝ}
    (ht : 0 ≤ t) (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 t ×ˢ univ))
    (hC_nn : ∀ s ∈ Icc 0 t, 0 ≤ C s) (hC_int : IntervalIntegrable C volume 0 t)
    (hCM : ∫ s in (0 : ℝ)..t, C s ≤ M)
    (hm_bd : ∀ τ ∈ Icc 0 t, ∀ y, |m τ y| ≤ C τ * (1 + |y|))
    {V : ℝ → ℝ} (hV_cont : ContinuousOn V (Icc 0 t)) (hVt : V t = v)
    (hV_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt V (m τ (V τ)) τ) :
    (Real.exp M ≤ v → (v + 1) * Real.exp (-M) - 1 ≤ V 0) ∧
      (v ≤ -Real.exp M → V 0 ≤ (v - 1) * Real.exp (-M) + 1) := by
  have htr_cont : ContinuousOn (fun r : ℝ ↦ t - r) (Icc 0 t) :=
    (by fun_prop : Continuous fun r : ℝ ↦ t - r).continuousOn
  have hmap : MapsTo (fun r : ℝ ↦ t - r) (Icc 0 t) (Icc 0 t) := fun r hr ↦
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h_upper : ∀ {m₁ : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {w : ℝ},
      ContinuousOn (Function.uncurry m₁) (Icc 0 t ×ˢ univ) →
      (∀ τ ∈ Icc 0 t, ∀ z, |m₁ τ z| ≤ C τ * (1 + |z|)) →
      ContinuousOn y (Icc 0 t) → y 0 = w →
      (∀ r ∈ Ioo 0 t, HasDerivAt y (-m₁ (t - r) (y r)) r) →
      Real.exp M ≤ w → (w + 1) * Real.exp (-M) - 1 ≤ y t := by
    intro m₁ y w hm₁_cont hm₁_bd hy_cont hy0 hy_d hw
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hy0]; have hM0 : 0 ≤ M := by simpa using hCM
      have : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos M]
    have hw_pos : 0 < w := (Real.exp_pos M).trans_le hw
    have hm_y_cont : ContinuousOn (fun r ↦ -m₁ (t - r) (y r)) (Icc 0 t) :=
      (hm₁_cont.comp (htr_cont.prodMk hy_cont) fun r hr ↦ ⟨hmap hr, mem_univ _⟩).neg
    let g_log : ℝ → ℝ := fun r ↦ -m₁ (t - r) (y r) / (1 + y r)
    have hlog_bd : ∀ {b : ℝ}, b ∈ Icc 0 t → (∀ r ∈ Icc 0 b, 0 ≤ y r) →
        (∀ r ∈ Ioo 0 b, 0 < y r) → -M ≤ Real.log (1 + y b) - Real.log (1 + w) :=
      fun {b} hb hy_nn hy_pos ↦ by
        have hg_cont : ContinuousOn g_log (Icc 0 b) :=
          (hm_y_cont.mono (Icc_subset_Icc_right hb.2)).div
            (continuousOn_const.add (hy_cont.mono (Icc_subset_Icc_right hb.2)))
            fun r hr ↦ by dsimp; linarith [hy_nn r hr]
        have hlog_eq : Real.log (1 + y b) - Real.log (1 + w) = ∫ r in (0 : ℝ)..b, g_log r := by
          rw [← hy0]; symm
          have hlog_cont : ContinuousOn (fun r ↦ Real.log (1 + y r)) (Icc 0 b) :=
            (continuousOn_const.add (hy_cont.mono (Icc_subset_Icc_right hb.2))).log
              fun r hr ↦ by dsimp; linarith [hy_nn r hr]
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 hlog_cont
            (fun r hr ↦ ?_) (uIcc_of_le hb.1 ▸ hg_cont).intervalIntegrable
          have hy_1 : 0 < 1 + y r := by linarith [hy_pos r hr]
          exact ((hy_d r ⟨hr.1, hr.2.trans_le hb.2⟩).const_add 1).log hy_1.ne'
        have h1 : ∀ r ∈ Icc 0 b, -C (t - r) ≤ g_log r := fun r hr ↦ by
          have hbd := hm₁_bd (t - r) ⟨by linarith [hr.2, hb.2], by linarith [hr.1]⟩ (y r)
          rw [abs_of_nonneg (hy_nn r hr)] at hbd
          have hhi := (abs_le.mp hbd).2
          dsimp only [g_log]; rw [le_div_iff₀ (by linarith [hy_nn r hr])]; linarith
        have hC_sub : IntervalIntegrable (fun r ↦ -C (t - r)) volume 0 b := by
          have h0 : IntervalIntegrable (fun r ↦ C (t - r)) volume 0 t := by
            simpa using (hC_int.comp_sub_left t).symm
          exact (h0.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht_pos.le ▸ hb))).neg
        have hmono := intervalIntegral.integral_mono_on hb.1 hC_sub
          (uIcc_of_le hb.1 ▸ hg_cont).intervalIntegrable h1
        have hneg_int : ∫ r in (0 : ℝ)..b, -C (t - r) = -∫ s in (t - b)..t, C s := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left C t, sub_zero]
        have hset : ∫ s in (t - b)..t, C s ≤ ∫ s in (0 : ℝ)..t, C s := by
          rw [intervalIntegral.integral_of_le (by linarith [hb.1]),
            intervalIntegral.integral_of_le ht_pos.le]
          exact setIntegral_mono_set hC_int.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
            (Eventually.of_forall fun s hs ↦ hC_nn s ⟨hs.1.le, hs.2⟩))
            (Filter.Eventually.of_forall fun s hs ↦ ⟨by linarith [hs.1, hb.2], hs.2⟩)
        linarith
    have hpos_all : ∀ r ∈ Icc 0 t, 0 < y r := by
      by_contra hnot; push Not at hnot
      obtain ⟨r₁, hr₁, hy₁⟩ := hnot
      have hS_cl : IsClosed (Icc 0 r₁ ∩ y ⁻¹' Iic 0) :=
        (hy_cont.mono (Icc_subset_Icc_right hr₁.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      obtain ⟨r₀, ⟨⟨hr₀0, hr₀r₁⟩, hy₀_le⟩, hr₀_min⟩ :=
        (isCompact_Icc.of_isClosed_subset hS_cl inter_subset_left).exists_isMinOn
          ⟨r₁, ⟨hr₁.1, le_rfl⟩, hy₁⟩ continuousOn_id
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀0 fun h ↦ by
        rw [h] at hy0; change y r₀ ≤ 0 at hy₀_le; linarith
      have hpos_ioo : ∀ r ∈ Ioo 0 r₀, 0 < y r := fun r hr ↦ by
        by_contra hle; push Not at hle
        have hle' : r₀ ≤ r := hr₀_min ⟨⟨hr.1.le, hr.2.le.trans hr₀r₁⟩, hle⟩
        linarith [hr.2]
      have hy_r₀ : y r₀ = 0 := le_antisymm hy₀_le
        (continuousWithinAt_const.closure_le
          (by rw [closure_Ioo hr₀_pos.ne]; exact ⟨hr₀0, le_rfl⟩)
          ((hy_cont r₀ ⟨hr₀0, hr₀r₁.trans hr₁.2⟩).mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hr₀r₁.trans hr₁.2))))
          fun r hr ↦ (hpos_ioo r hr).le)
      have hb_in := hlog_bd ⟨hr₀0, hr₀r₁.trans hr₁.2⟩
        (fun r hr ↦ by
          rcases eq_or_lt_of_le hr.1 with rfl | h1; · rw [hy0]; exact hw_pos.le
          rcases eq_or_lt_of_le hr.2 with rfl | h2; · rw [hy_r₀]
          exact (hpos_ioo r ⟨h1, h2⟩).le) hpos_ioo
      have hlogw : M < Real.log (1 + w) := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        exact hw.trans_lt (lt_add_of_pos_left _ zero_lt_one)
      rw [hy_r₀, add_zero, Real.log_one] at hb_in; linarith
    have hlog_ineq : Real.log (Real.exp (-M) * (1 + w)) ≤ Real.log (1 + y t) := by
      rw [Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp]
      linarith [hlog_bd ⟨ht_pos.le, le_rfl⟩ (fun r hr ↦ (hpos_all r hr).le)
        (fun r hr ↦ hpos_all r (Ioo_subset_Icc_self hr))]
    have hexp := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_log (mul_pos (Real.exp_pos _) (by linarith)),
      Real.exp_log (by linarith [hpos_all t ⟨ht_pos.le, le_rfl⟩])] at hexp
    linarith
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have h := h_upper (m₁ := m) (y := fun r ↦ V (t - r)) (w := v) hm_cont hm_bd
      (hV_cont.comp htr_cont hmap) (by simp [hVt])
      (fun r hr ↦ by
        simpa [Function.comp_def] using
          ((hV_deriv (t - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).comp r
            ((hasDerivAt_const r t).sub (hasDerivAt_id r))).congr_deriv (by ring))
      hw
    simpa only [sub_self] using h
  · let m' : ℝ → ℝ → ℝ := fun τ z ↦ -m τ (-z)
    have hm'_cont : ContinuousOn (Function.uncurry m') (Icc 0 t ×ˢ univ) :=
      (hm_cont.comp (by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, -q.2)) (Icc 0 t ×ˢ univ))
        fun q hq ↦ ⟨hq.1, mem_univ _⟩).neg
    have h := h_upper (m₁ := m') (y := fun r ↦ -V (t - r)) (w := -v) hm'_cont
      (fun τ hτ z ↦ by simpa [m', abs_neg] using hm_bd τ hτ (-z))
      (hV_cont.comp htr_cont hmap).neg (by simp [hVt])
      (fun r hr ↦ by
        have hd : HasDerivAt (fun r ↦ V (t - r)) (-m (t - r) (V (t - r))) r :=
          ((hV_deriv (t - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).comp r
            ((hasDerivAt_const r t).sub (hasDerivAt_id r))).congr_deriv (by ring)
        have hd' : HasDerivAt (fun r ↦ -V (t - r)) (-(-m (t - r) (V (t - r)))) r :=
          ((hasDerivAt_neg (V (t - r))).comp r hd).congr_deriv (by ring)
        simpa [m'] using hd')
      (by linarith)
    simp only [sub_self] at h; linarith

/-- Reduction of `nonautTransportSol` in the spatially homogeneous case $m(t, x, v) = m(t, v)$,
$G(x, v) = G(v)$ to the 1D velocity flow $F(t, x, v) = G(V(0; t, v))$. -/
theorem nonautTransportSol_spatiallyHomog_eq {g : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    {T C L_m : ℝ} (hT : 0 ≤ T) (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ v w, ‖m τ v - m τ w‖ ≤ L_m * ‖v - w‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    nonautTransportSol g (fun τ p ↦ m τ p.2) (fun p ↦ G p.2) T t x v =
      G (ODE.nonautFlow m 0 T t v 0) := by
  have hC : 0 ≤ C := (norm_nonneg (deriv (deriv g) 0)).trans (hg_bound 0)
  have hLm : 0 ≤ L_m := by
    simpa using (norm_nonneg (m 0 1 - m 0 0)).trans (hm_lip 0 ⟨le_rfl, hT⟩ 1 0)
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv'' hg
  let V_f := charFieldProd g (fun τ p ↦ m τ p.2)
  have hVf_cont : ContinuousOn (Function.uncurry V_f) (Icc 0 T ×ˢ univ) :=
    (hg'_cd.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn.prodMk
      (hm_cont.comp (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2.2)).continuousOn
        fun q hq ↦ ⟨hq.1, mem_univ _⟩)
  have hVf_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, ‖V_f τ p - V_f τ q‖ ≤ (C + L_m) * ‖p - q‖ :=
    fun τ hτ p q ↦ by
      have hg_lip : |deriv g p.2 - deriv g q.2| ≤ C * |p.2 - q.2| := by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ ↦ hg'_cd.differentiable (by simp) z)
          (fun z _ ↦ by simpa [norm_deriv_eq_norm_fderiv] using hg_bound z)
          (mem_univ q.2) (mem_univ p.2)
      have hv : |p.2 - q.2| ≤ ‖p - q‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (p - q)
      have hm_lip_abs : |m τ p.2 - m τ q.2| ≤ L_m * |p.2 - q.2| := by
        simpa [Real.norm_eq_abs] using hm_lip τ hτ p.2 q.2
      rw [Prod.norm_def]
      exact max_le (by change |deriv g p.2 - deriv g q.2| ≤ _; nlinarith [norm_nonneg (p - q)])
        (by rw [Real.norm_eq_abs]; exact hm_lip_abs.trans (by nlinarith [norm_nonneg (p - q)]))
  let V : ℝ → ℝ := ODE.nonautFlow m 0 T t v
  have hV_cont : ContinuousOn V (Icc 0 T) := ODE.continuousOn_nonautFlow ht hm_cont hm_lip v
  have hgV_cont : ContinuousOn (fun s ↦ deriv g (V s)) (Icc 0 T) :=
    hg'_cd.continuous.comp_continuousOn hV_cont
  let F_int : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, deriv g (V s)
  have hF_int_cont : ContinuousOn F_int (Icc 0 T) :=
    uIcc_of_le hT ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hT ▸ hgV_cont.integrableOn_Icc)
  have h_sub_eq : ∀ τ ∈ Icc 0 T, ∫ s in τ..t, deriv g (V s) = F_int t - F_int τ := fun τ hτ ↦ by
    have h1 : IntervalIntegrable (fun s ↦ deriv g (V s)) volume 0 τ :=
      (hgV_cont.mono (uIcc_subset_Icc ⟨le_rfl, hT⟩ hτ)).intervalIntegrable
    have h2 : IntervalIntegrable (fun s ↦ deriv g (V s)) volume τ t :=
      (hgV_cont.mono (uIcc_subset_Icc hτ ht)).intervalIntegrable
    dsimp only [F_int]
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  let γ : ℝ → ℝ × ℝ := fun τ ↦ (x - ∫ s in τ..t, deriv g (V s), V τ)
  have hγ_fst_cont : ContinuousOn (fun τ ↦ x - ∫ s in τ..t, deriv g (V s)) (Icc 0 T) :=
    (continuousOn_const.sub (continuousOn_const.sub hF_int_cont)).congr
      fun τ hτ ↦ by dsimp; rw [h_sub_eq τ hτ]
  have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := (x, v)) ht hVf_cont hVf_lip
    (hγ_fst_cont.prodMk hV_cont)
    (Prod.ext (by dsimp [γ]; simp) (ODE.nonautFlow_init m ht v))
    (fun τ hτ ↦ HasDerivAt.prodMk (((hasDerivAt_const τ x).sub
      (intervalIntegral.integral_hasDerivAt_left
        ((hgV_cont.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hτ) ht)).intervalIntegrable)
        ((hgV_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
        ((hgV_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hτ.1 hτ.2)))).congr_deriv
      (by ring)) (ODE.hasDerivAt_nonautFlow (b := T) ht hm_cont hm_lip v hτ)) ⟨le_rfl, hT⟩
  rw [nonautTransportSol_apply, ← heq]

/-- **Proposition ( (ii))**: in the spatially homogeneous case with
$|m(t, v)| \le C(t)(1 + |v|)$ and $C \in L^1([0, T])$, both $v \mapsto G(V(0; t, v))$ and
`nonautTransportSol g (fun τ p ↦ m τ p.2) (fun p ↦ G p.2) T t x` remain valid CDFs for all
$t \in [0, T]$. -/
theorem prop_special_ii_isCdf {g : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {G : ℝ → ℝ}
    {T C_g L_m : ℝ} (hT : 0 ≤ T) (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v, ‖deriv (deriv g) v‖ ≤ C_g)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_deriv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (m q.1) q.2) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ v, ‖deriv (m τ) v‖ ≤ L_m)
    (hC_nn : ∀ s ∈ Icc 0 T, 0 ≤ C s) (hC_int : IntervalIntegrable C volume 0 T)
    (hm_bd : ∀ τ ∈ Icc 0 T, ∀ v, |m τ v| ≤ C τ * (1 + |v|))
    (hG : IsCdf G) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    IsCdf (fun v ↦ G (ODE.nonautFlow m 0 T t v 0)) ∧
      IsCdf (nonautTransportSol g (fun τ p ↦ m τ p.2) (fun p ↦ G p.2) T t x) := by
  have hm_lip' := lipschitz_of_norm_deriv_le hm_smooth hm_lip
  let φ : ℝ → ℝ := fun v ↦ ODE.nonautFlow m 0 T t v 0
  have hφ_d : ∀ v, HasDerivAt φ (deriv φ v) v ∧ 0 < deriv φ v := fun v ↦ by
    obtain ⟨hd, hp⟩ := prop_special_ii_deriv_flow_eq hT hm_cont hm_smooth hm_deriv_cont hm_lip ht v
    exact ⟨hd.deriv ▸ hd, hp⟩
  have hφ_mono : Monotone φ := monotone_of_deriv_nonneg
    (fun v ↦ (hφ_d v).1.differentiableAt) (fun v ↦ (hφ_d v).2.le)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun v ↦ (hφ_d v).1.continuousAt
  let M : ℝ := ∫ s in (0 : ℝ)..t, C s
  have hgb := fun v ↦ prop_special_ii_growth_bounds ht.1
    (hm_cont.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl))
    (fun s hs ↦ hC_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    (hC_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ ht))) le_rfl
    (fun τ hτ y ↦ hm_bd τ ⟨hτ.1, hτ.2.trans ht.2⟩ y)
    ((ODE.continuousOn_nonautFlow ht hm_cont hm_lip' v).mono (Icc_subset_Icc_right ht.2))
    (ODE.nonautFlow_init m ht v)
    (fun τ hτ ↦ ODE.hasDerivAt_nonautFlow ht hm_cont hm_lip' v ⟨hτ.1, hτ.2.trans_le ht.2⟩)
  have hφ_top : Tendsto φ atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.mono (eventually_ge_atTop (Real.exp M))
      fun v hv ↦ le_trans (by simp [M, sub_eq_add_neg]) ((hgb v).1 hv))
      (tendsto_atTop_add_const_right _ (-1)
        ((tendsto_atTop_add_const_right _ 1 tendsto_id).atTop_mul_const (Real.exp_pos (-M))))
  have hφ_bot : Tendsto φ atBot atBot :=
    tendsto_atBot_mono' _ (Eventually.mono (eventually_le_atBot (-Real.exp M))
      fun v hv ↦ ((hgb v).2 hv).trans (by simp [M, sub_eq_add_neg]))
      (tendsto_atBot_add_const_right _ 1
        ((tendsto_atBot_add_const_right _ (-1) tendsto_id).atBot_mul_const (Real.exp_pos (-M))))
  have hcdf1 : IsCdf (fun v ↦ G (φ v)) := ⟨hG.monotone.comp hφ_mono,
    fun v ↦ (hG.continuousWithinAt_Ici (φ v)).comp hφ_cont.continuousAt.continuousWithinAt
      (fun _ hw ↦ hφ_mono hw),
    hG.tendsto_atBot.comp hφ_bot, hG.tendsto_atTop.comp hφ_top⟩
  refine ⟨hcdf1, ?_⟩
  rwa [show nonautTransportSol g (fun τ p ↦ m τ p.2) (fun p ↦ G p.2) T t x =
      fun v ↦ G (φ v) from
    funext fun v ↦ nonautTransportSol_spatiallyHomog_eq hT hg hg_bound hm_cont hm_lip' ht x v]

end RealizabilityCriteria

end Papers.arxiv_2509_05039

end
