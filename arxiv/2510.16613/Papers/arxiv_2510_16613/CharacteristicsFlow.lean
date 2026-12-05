module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Evgeniy V. Chizhonkov, "A
   sufficient condition for the existence of smooth solutions of the relativistic cold plasma
   equations on any given time interval", arXiv:2510.16613 (v1),
   https://arxiv.org/abs/2510.16613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16613.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# PDE Reductions and Global Characteristic Flow (`arXiv:2510.16613`)

Section 2 PDE reductions (3D relativistic Maxwell–Euler system `\eqref{base1}` to 1D dimensional
`\eqref{3gl2}`, dimensionless density system `\eqref{3gl3}`, and density-eliminated system
`\eqref{u1}` via `\eqref{3gl4}`) together with the global characteristic flow `\eqref{char1}` and
its uniqueness theorem.
-/

namespace Papers.arxiv_2510_16613

public section

noncomputable section

open IncompressibleNavierStokes (Vec3 spatialDiv vecCurl spatialConvection)
open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient Interval RealInnerProductSpace Topology

/-! ### Section 2: PDE Reductions -/

private lemma planarVel1D_contDiff (prm : ColdPlasma3DParams) :
    ContDiff ℝ ∞ (planarVel1D prm) := by
  have hmc : prm.m * prm.c ≠ 0 := mul_ne_zero prm.hm.ne' prm.hc.ne'
  have hpos : ∀ x : ℝ, 1 + x ^ 2 / (prm.m * prm.c) ^ 2 ≠ 0 := fun x ↦ by
    have : 0 ≤ x ^ 2 / (prm.m * prm.c) ^ 2 := by positivity
    linarith
  have hlor : ContDiff ℝ ∞ (planarLorentz1D prm) := by
    have heq : planarLorentz1D prm = fun x ↦ Real.sqrt (1 + x ^ 2 / (prm.m * prm.c) ^ 2) := by
      ext x; rw [planarLorentz1D_apply]
    rw [heq]
    exact (contDiff_const.add ((contDiff_id.pow 2).div_const _)).sqrt hpos
  have heq : planarVel1D prm = fun x ↦ x / (prm.m * planarLorentz1D prm x) := by
    ext x; rw [planarVel1D_apply]
  rw [heq]
  exact contDiff_id.div (contDiff_const.mul hlor) fun x ↦
    mul_ne_zero prm.hm.ne' (planarLorentz1D_pos prm x).ne'

private lemma lorentzFactor3D_planar (prm : ColdPlasma3DParams) (a : ℝ) :
    lorentzFactor3D prm (WithLp.toLp 2 ![a, 0, 0]) = planarLorentz1D prm a := by
  rw [lorentzFactor3D_apply, planarLorentz1D_apply]
  congr 2
  have hnorm : ‖(WithLp.toLp 2 ![a, 0, 0] : Vec3)‖ ^ 2 = a ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

private lemma velocity3D_planar_zero (prm : ColdPlasma3DParams) (a : ℝ) :
    velocity3D prm (WithLp.toLp 2 ![a, 0, 0]) 0 = planarVel1D prm a := by
  rw [velocity3D_apply, PiLp.smul_apply, smul_eq_mul, lorentzFactor3D_planar, planarVel1D_apply]
  simp [div_eq_inv_mul, mul_comm]

private lemma velocity3D_planar_one (prm : ColdPlasma3DParams) (a : ℝ) :
    velocity3D prm (WithLp.toLp 2 ![a, 0, 0]) 1 = 0 := by
  rw [velocity3D_apply, PiLp.smul_apply, smul_eq_mul]; simp

private lemma velocity3D_planar_two (prm : ColdPlasma3DParams) (a : ℝ) :
    velocity3D prm (WithLp.toLp 2 ![a, 0, 0]) 2 = 0 := by
  rw [velocity3D_apply, PiLp.smul_apply, smul_eq_mul]; simp

private lemma fderiv_coord_dir_zero {f : Vec3 → ℝ} {x v : Vec3} (hf : DifferentiableAt ℝ f x)
    (hdep : ∀ s : ℝ, f (x + s • v) = f x) :
    fderiv ℝ f x v = 0 := by
  have hc : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    convert hf.hasFDerivAt; simp
  have hline : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 :=
    hfd.comp_hasDerivAt 0 hc
  have hconst : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) 0 0 := by
    simpa only [hdep] using hasDerivAt_const (0 : ℝ) (f x)
  exact hline.unique hconst

private lemma fderiv_coord_single0 {f : Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (x 0))
    (hfg : ∀ y : Vec3, f y = g (y 0)) :
    fderiv ℝ f x (EuclideanSpace.single 0 1) = deriv g (x 0) := by
  have hc : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 0 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1) := by
    convert hf.hasFDerivAt; simp
  have h1 : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single 0 1))
      (fderiv ℝ f x (EuclideanSpace.single 0 1)) 0 :=
    hfd.comp_hasDerivAt 0 hc
  have h2 : HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single 0 1)) (deriv g (x 0)) 0 := by
    have heq : (fun s : ℝ ↦ f (x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
        fun s : ℝ ↦ g (x 0 + s) := by
      ext s; rw [hfg]; congr 1; simp
    rw [heq]
    have hgd : HasDerivAt g (deriv g (x 0)) (x 0 + 0) := by
      rw [add_zero]; exact hg.hasDerivAt
    have hc2 : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    exact (hgd.comp 0 hc2).congr_deriv (mul_one _)
  exact h1.unique h2

/-- Reduction of a planar 3D relativistic cold plasma solution (`\eqref{base1}`) to the 1D
dimensional system (`\eqref{3gl2}`). -/
theorem isPlanar1DPlasmaDimSol_of_isRelColdPlasma3DSol
    {prm : ColdPlasma3DParams} {I : Set ℝ}
    {n : ℝ → Vec3 → ℝ} {p E B : ℝ → Vec3 → Vec3}
    {n1 px Ex : ℝ → ℝ → ℝ} {B1 : ℝ → ℝ → Vec3}
    (hsol : IsRelColdPlasma3DSol prm I univ n p E B)
    (hn : ∀ t x, n t x = n1 t (x 0))
    (hp : ∀ t x, p t x = WithLp.toLp 2 ![px t (x 0), 0, 0])
    (hE : ∀ t x, E t x 0 = Ex t (x 0))
    (hB : ∀ t x, B t x = B1 t (x 0)) :
    IsPlanar1DPlasmaDimSol prm I univ n1 px Ex := by
  rw [isPlanar1DPlasmaDimSol_iff]
  intro t ht x₀ _
  let x : Vec3 := x₀ • EuclideanSpace.single 0 1
  have hx0 : x 0 = x₀ := by simp [x]
  obtain ⟨hnt, hnx, hpt, hpx, hEt, -, -, hBx, hcont, hmom, hamp, -, -⟩ :=
    (isRelColdPlasma3DSol_iff.mp hsol) t ht x (mem_univ x)
  have hslice_line : HasDerivAt (fun y : ℝ ↦ y • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 0 1) x₀ := by
    simpa using (hasDerivAt_id x₀).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hn1_t : DifferentiableAt ℝ (fun s ↦ n1 s x₀) t := by
    simpa only [hn, hx0] using hnt
  have hn1_x : DifferentiableAt ℝ (n1 t) x₀ := by
    have hcomp : (fun y : ℝ ↦ n t (y • EuclideanSpace.single 0 1)) = n1 t := by
      ext y; rw [hn]; simp
    rw [← hcomp]
    exact hnx.comp x₀ hslice_line.differentiableAt
  have hpx_t : DifferentiableAt ℝ (fun s ↦ px s x₀) t := by
    have hproj : (fun s ↦ (p s x) 0) = fun s ↦ px s x₀ := by
      ext s; rw [hp, hx0]; rfl
    rw [← hproj]
    exact (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp t hpt
  have hpx_x : DifferentiableAt ℝ (px t) x₀ := by
    have hcomp : (fun y : ℝ ↦ (p t (y • EuclideanSpace.single 0 1)) 0) = px t := by
      ext y; rw [hp]; simp
    rw [← hcomp]
    exact ((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hpx).comp
      x₀ hslice_line.differentiableAt
  have hEx_t : DifferentiableAt ℝ (fun s ↦ Ex s x₀) t := by
    have hproj : (fun s ↦ (E s x) 0) = fun s ↦ Ex s x₀ := by
      ext s; rw [hE, hx0]
    rw [← hproj]
    exact (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp t hEt
  refine ⟨hn1_t, hn1_x, hpx_t, hpx_x, hEx_t, ?_, ?_, ?_⟩
  · have hnt_eq : deriv (fun s ↦ n s x) t = deriv (fun s ↦ n1 s x₀) t := by
      congr 1; ext s; rw [hn, hx0]
    have hflux_diff : DifferentiableAt ℝ (fun y ↦ n1 t y * planarVel1D prm (px t y)) x₀ :=
      hn1_x.mul (((planarVel1D_contDiff prm).differentiable (by simp) _).comp x₀ hpx_x)
    have hv_eq : ∀ y : Vec3, n t y • velocity3D prm (p t y) =
        WithLp.toLp 2 ![n1 t (y 0) * planarVel1D prm (px t (y 0)), 0, 0] := fun y ↦ by
      rw [hn, hp]
      ext i; fin_cases i
      · change n1 t (y 0) * velocity3D prm (WithLp.toLp 2 ![px t (y 0), 0, 0]) 0 =
          n1 t (y 0) * planarVel1D prm (px t (y 0))
        rw [velocity3D_planar_zero]
      · change n1 t (y 0) * velocity3D prm (WithLp.toLp 2 ![px t (y 0), 0, 0]) 1 = 0
        rw [velocity3D_planar_one, mul_zero]
      · change n1 t (y 0) * velocity3D prm (WithLp.toLp 2 ![px t (y 0), 0, 0]) 2 = 0
        rw [velocity3D_planar_two, mul_zero]
    have hdiv0 : fderiv ℝ (fun y ↦ (n t y • velocity3D prm (p t y)) 0) x
        (EuclideanSpace.single 0 1) = deriv (fun y ↦ n1 t y * planarVel1D prm (px t y)) x₀ := by
      have hfd : DifferentiableAt ℝ (fun y ↦ (n t y • velocity3D prm (p t y)) 0) x := by
        have : (fun y ↦ (n t y • velocity3D prm (p t y)) 0) =
            fun y ↦ n1 t (y 0) * planarVel1D prm (px t (y 0)) := by
          ext y; rw [hv_eq]; rfl
        rw [this]
        have hy0 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 0) x :=
          (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt
        exact ((hx0 ▸ hn1_x).comp x hy0).mul
          (((planarVel1D_contDiff prm).differentiable (by simp) _).comp x
            ((hx0 ▸ hpx_x).comp x hy0))
      rw [← hx0]
      exact fderiv_coord_single0 hfd (hx0 ▸ hflux_diff) fun y ↦ by rw [hv_eq]; rfl
    have hdiv1 : fderiv ℝ (fun y ↦ (n t y • velocity3D prm (p t y)) 1) x
        (EuclideanSpace.single 1 1) = 0 := by
      have : (fun y ↦ (n t y • velocity3D prm (p t y)) 1) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [hv_eq]; rfl
      rw [this]; simp
    have hdiv2 : fderiv ℝ (fun y ↦ (n t y • velocity3D prm (p t y)) 2) x
        (EuclideanSpace.single 2 1) = 0 := by
      have : (fun y ↦ (n t y • velocity3D prm (p t y)) 2) = fun _ ↦ (0 : ℝ) := by
        ext y; rw [hv_eq]; rfl
      rw [this]; simp
    rw [IncompressibleNavierStokes.spatialDiv_apply, Fin.sum_univ_three] at hcont
    rw [hnt_eq, hdiv0, hdiv1, hdiv2, add_zero, add_zero] at hcont
    exact hcont
  · have h0 := congr_arg (fun v : Vec3 ↦ v 0) hmom
    have hp_deriv : deriv (fun s ↦ p s x) t 0 = deriv (fun s ↦ px s x₀) t := by
      have h1 : HasDerivAt (fun s ↦ (p s x) 0) (deriv (fun s ↦ p s x) t 0) t :=
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          hpt.hasDerivAt
      have heq : (fun s ↦ (p s x) 0) = fun s ↦ px s x₀ := by
        ext s; rw [hp, hx0]; rfl
      rw [heq] at h1
      exact h1.deriv.symm
    have hconv0 : spatialConvection (fun y ↦ velocity3D prm (p t y)) (p t) x 0 =
        planarVel1D prm (px t x₀) * deriv (px t) x₀ := by
      rw [IncompressibleNavierStokes.spatialConvection_apply, PiLp.inner_apply, Fin.sum_univ_three]
      have hv1 : velocity3D prm (p t x) 1 = 0 := by rw [hp]; exact velocity3D_planar_one _ _
      have hv2 : velocity3D prm (p t x) 2 = 0 := by rw [hp]; exact velocity3D_planar_two _ _
      have hv0 : velocity3D prm (p t x) 0 = planarVel1D prm (px t x₀) := by
        rw [hp, hx0]; exact velocity3D_planar_zero _ _
      have hgrad0 : ∇ (fun y ↦ p t y 0) x 0 = deriv (px t) x₀ := by
        have hinner : ∇ (fun y ↦ p t y 0) x 0 =
            ⟪∇ (fun y ↦ p t y 0) x, EuclideanSpace.single 0 1⟫ := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
        rw [hinner, inner_gradient_left, ← hx0]
        exact fderiv_coord_single0
          ((EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hpx)
          (hx0 ▸ hpx_x) (fun y ↦ by rw [hp]; rfl)
      simp only [RCLike.inner_apply, conj_trivial, hv0, hv1, hv2, zero_mul, add_zero,
        hgrad0, mul_comm]
    have hcross0 : crossProduct3D (velocity3D prm (p t x)) (B t x) 0 = 0 := by
      rw [crossProduct3D_apply_zero, hp, velocity3D_planar_one,
        velocity3D_planar_two]
      ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hE, hx0, hcross0, mul_zero,
      add_zero] at h0
    rw [hp_deriv, hconv0] at h0
    exact h0
  · have h0 := congr_arg (fun v : Vec3 ↦ v 0) hamp
    have hE_deriv : deriv (fun s ↦ E s x) t 0 = deriv (fun s ↦ Ex s x₀) t := by
      have h1 : HasDerivAt (fun s ↦ (E s x) 0) (deriv (fun s ↦ E s x) t 0) t :=
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          hEt.hasDerivAt
      have heq : (fun s ↦ (E s x) 0) = fun s ↦ Ex s x₀ := by ext s; rw [hE, hx0]
      rw [heq] at h1
      exact h1.deriv.symm
    have hcurl0 : vecCurl (B t) x 0 = 0 := by
      rw [IncompressibleNavierStokes.vecCurl_apply, IncompressibleNavierStokes.curlIndexPair_zero]
      have hB2 : DifferentiableAt ℝ (fun y ↦ B t y 2) x :=
        (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hBx
      have hB1 : DifferentiableAt ℝ (fun y ↦ B t y 1) x :=
        (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).differentiableAt.comp x hBx
      rw [fderiv_coord_dir_zero hB2 (fun s ↦ by
          rw [hB, hB]; exact congrArg (fun z ↦ B1 t z 2) (by simp)),
        fderiv_coord_dir_zero hB1 (fun s ↦ by
          rw [hB, hB]; exact congrArg (fun z ↦ B1 t z 1) (by simp)), sub_zero]
    have hv0 : velocity3D prm (p t x) 0 = planarVel1D prm (px t x₀) := by
      rw [hp, hx0]; exact velocity3D_planar_zero _ _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcurl0, add_zero, hE_deriv, hn, hx0,
      hv0] at h0
    have hc0 : prm.c ≠ 0 := prm.hc.ne'
    calc deriv (fun s ↦ Ex s x₀) t
      _ = prm.c * (prm.c⁻¹ * deriv (fun s ↦ Ex s x₀) t) := by field_simp
      _ = prm.c * (-(4 * Real.pi * prm.e / prm.c) * (n1 t x₀ * planarVel1D prm (px t x₀))) := by
          rw [h0]
      _ = -4 * Real.pi * prm.e * n1 t x₀ * planarVel1D prm (px t x₀) := by field_simp

private lemma differentiableAt_scale_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (g : ℝ → ℝ) (t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ a * g (b * s)) t ↔ DifferentiableAt ℝ g (b * t) := by
  constructor
  · intro h
    have hcomp : g = (fun y : ℝ ↦ a⁻¹ * (a * g (b * (b⁻¹ * y)))) := by
      ext y; field_simp
    rw [hcomp]
    have h0 : b⁻¹ * (b * t) = t := by field_simp
    have h1 : DifferentiableAt ℝ (fun y : ℝ ↦ a * g (b * (b⁻¹ * y))) (b * t) :=
      (h0 ▸ h).comp (b * t) (differentiableAt_id.const_mul b⁻¹)
    exact h1.const_mul a⁻¹
  · intro h
    exact (h.comp t (differentiableAt_id.const_mul b)).const_mul a

private lemma deriv_scale {a b : ℝ} (g : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ a * g (b * s)) t = a * b * deriv g (b * t) := by
  by_cases hg : DifferentiableAt ℝ g (b * t)
  · have hd : HasDerivAt (fun s ↦ a * g (b * s)) (a * (deriv g (b * t) * b)) t :=
      (hg.hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul b)).const_mul a
    rw [hd.deriv]; ring
  · by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ a * g (b * s)) t :=
          fun h ↦ hg ((differentiableAt_scale_iff ha hb g t).mp h)
        rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma plasmaFreq_sq {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm) :
    plasmaFreq sc ^ 2 = 4 * Real.pi * prm.e ^ 2 * sc.n₀ / prm.m := by
  rw [plasmaFreq_apply, Real.sq_sqrt]
  have hm := prm.hm.le; have hn := sc.hn₀.le; positivity

private lemma planarLorentz1D_scale {prm : ColdPlasma3DParams} (P : ℝ) :
    planarLorentz1D prm (prm.m * prm.c * P) = relGamma P := by
  rw [planarLorentz1D_apply, relGamma_apply]
  have hm : prm.m ≠ 0 := prm.hm.ne'
  have hc : prm.c ≠ 0 := prm.hc.ne'
  congr 1; field_simp

private lemma planarVel1D_scale {prm : ColdPlasma3DParams} (P : ℝ) :
    planarVel1D prm (prm.m * prm.c * P) = prm.c * relVel P := by
  rw [planarVel1D_apply, planarLorentz1D_scale, relVel_apply, relGamma_apply]
  have hm : prm.m ≠ 0 := prm.hm.ne'
  field_simp

/-- Equivalence between the 1D dimensional plasma system (`\eqref{3gl2}`) and the dimensionless
system with density (`\eqref{3gl3}`). -/
theorem isDimlessDensityPlasmaSol_iff_isPlanar1DPlasmaDimSol
    {prm : ColdPlasma3DParams} (sc : DimlessPlasmaScale prm)
    {n px Ex : ℝ → ℝ → ℝ} {N P E : ℝ × ℝ → ℝ}
    (hn : ∀ t x, n t x = sc.n₀ * N (plasmaFreq sc * t, plasmaWaveNumber sc * x))
    (hpx : ∀ t x, px t x = prm.m * prm.c * P (plasmaFreq sc * t, plasmaWaveNumber sc * x))
    (hEx : ∀ t x, Ex t x = -(prm.m * prm.c * plasmaFreq sc / prm.e) *
      E (plasmaFreq sc * t, plasmaWaveNumber sc * x)) :
    IsPlanar1DPlasmaDimSol prm univ univ n px Ex ↔
      IsDimlessDensityPlasmaSol univ univ N P E := by
  rw [isPlanar1DPlasmaDimSol_iff, isDimlessDensityPlasmaSol_iff]
  set ωp := plasmaFreq sc
  set kp := plasmaWaveNumber sc
  have hω : 0 < ωp := plasmaFreq_pos sc
  have hk : 0 < kp := plasmaWaveNumber_pos sc
  have hck : prm.c * kp = ωp := by
    simp only [kp, plasmaWaveNumber_apply, ωp]; exact mul_div_cancel₀ _ prm.hc.ne'
  have hm : prm.m ≠ 0 := prm.hm.ne'
  have hc : prm.c ≠ 0 := prm.hc.ne'
  have he : prm.e ≠ 0 := prm.he.ne
  have hn₀ : sc.n₀ ≠ 0 := sc.hn₀.ne'
  have hEcoeff : -(prm.m * prm.c * ωp / prm.e) ≠ 0 := by
    apply neg_ne_zero.mpr; exact div_ne_zero (mul_ne_zero (mul_ne_zero hm hc) hω.ne') he
  have hmc : prm.m * prm.c ≠ 0 := mul_ne_zero hm hc
  have hpt : ∀ (t x : ℝ),
      (DifferentiableAt ℝ (fun s ↦ n s x) t ∧ DifferentiableAt ℝ (n t) x ∧
      DifferentiableAt ℝ (fun s ↦ px s x) t ∧ DifferentiableAt ℝ (px t) x ∧
      DifferentiableAt ℝ (fun s ↦ Ex s x) t ∧
      deriv (fun s ↦ n s x) t + deriv (fun y ↦ n t y * planarVel1D prm (px t y)) x = 0 ∧
      deriv (fun s ↦ px s x) t + planarVel1D prm (px t x) * deriv (px t) x = prm.e * Ex t x ∧
      deriv (fun s ↦ Ex s x) t = -4 * Real.pi * prm.e * n t x * planarVel1D prm (px t x)) ↔
      (DifferentiableAt ℝ (fun s ↦ N (s, kp * x)) (ωp * t) ∧
      DifferentiableAt ℝ (fun y ↦ N (ωp * t, y)) (kp * x) ∧
      DifferentiableAt ℝ (fun s ↦ P (s, kp * x)) (ωp * t) ∧
      DifferentiableAt ℝ (fun y ↦ P (ωp * t, y)) (kp * x) ∧
      DifferentiableAt ℝ (fun s ↦ E (s, kp * x)) (ωp * t) ∧
      deriv (fun s ↦ N (s, kp * x)) (ωp * t) +
        deriv (fun y ↦ N (ωp * t, y) * relVel (P (ωp * t, y))) (kp * x) = 0 ∧
      deriv (fun s ↦ P (s, kp * x)) (ωp * t) + E (ωp * t, kp * x) +
        relVel (P (ωp * t, kp * x)) * deriv (fun y ↦ P (ωp * t, y)) (kp * x) = 0 ∧
      deriv (fun s ↦ E (s, kp * x)) (ωp * t) =
        N (ωp * t, kp * x) * relVel (P (ωp * t, kp * x))) := by
    intro t x
    have hN_t : (fun s ↦ n s x) = fun s ↦ sc.n₀ * N (ωp * s, kp * x) := by ext s; exact hn s x
    have hN_x : n t = fun y ↦ sc.n₀ * N (ωp * t, kp * y) := by ext y; exact hn t y
    have hP_t : (fun s ↦ px s x) = fun s ↦ prm.m * prm.c * P (ωp * s, kp * x) := by
      ext s; exact hpx s x
    have hP_x : px t = fun y ↦ prm.m * prm.c * P (ωp * t, kp * y) := by ext y; exact hpx t y
    have hE_t : (fun s ↦ Ex s x) = fun s ↦ -(prm.m * prm.c * ωp / prm.e) * E (ωp * s, kp * x) :=
      by ext s; exact hEx s x
    have hflux_eq : (fun y ↦ n t y * planarVel1D prm (px t y)) =
        fun y ↦ (sc.n₀ * prm.c) * (N (ωp * t, kp * y) * relVel (P (ωp * t, kp * y))) := by
      ext y; rw [hn t y, hpx t y, planarVel1D_scale]; ring
    rw [hflux_eq, hN_t, hN_x, hP_t, hP_x, hE_t]
    dsimp only
    rw [hEx t x, planarVel1D_scale]
    rw [differentiableAt_scale_iff hn₀ hω.ne' (fun s ↦ N (s, kp * x)) t,
      differentiableAt_scale_iff hn₀ hk.ne' (fun y ↦ N (ωp * t, y)) x,
      differentiableAt_scale_iff hmc hω.ne' (fun s ↦ P (s, kp * x)) t,
      differentiableAt_scale_iff hmc hk.ne' (fun y ↦ P (ωp * t, y)) x,
      differentiableAt_scale_iff hEcoeff hω.ne' (fun s ↦ E (s, kp * x)) t]
    rw [deriv_scale (fun s ↦ N (s, kp * x)) t,
      deriv_scale (fun y ↦ N (ωp * t, y) * relVel (P (ωp * t, y))) x,
      deriv_scale (fun s ↦ P (s, kp * x)) t, deriv_scale (fun y ↦ P (ωp * t, y)) x,
      deriv_scale (fun s ↦ E (s, kp * x)) t]
    have hω2 := plasmaFreq_sq sc
    have h1 : (sc.n₀ * ωp * deriv (fun s ↦ N (s, kp * x)) (ωp * t) +
        sc.n₀ * prm.c * kp * deriv (fun y ↦ N (ωp * t, y) * relVel (P (ωp * t, y))) (kp * x) =
        0) ↔ (deriv (fun s ↦ N (s, kp * x)) (ωp * t) +
        deriv (fun y ↦ N (ωp * t, y) * relVel (P (ωp * t, y))) (kp * x) = 0) := by
      have hfac : sc.n₀ * prm.c * kp = sc.n₀ * ωp := by rw [mul_assoc, hck]
      rw [hfac, ← mul_add, mul_eq_zero]
      exact or_iff_right (mul_ne_zero hn₀ hω.ne')
    have h2 : (prm.m * prm.c * ωp * deriv (fun s ↦ P (s, kp * x)) (ωp * t) +
        prm.c * relVel (P (ωp * t, kp * x)) *
          (prm.m * prm.c * kp * deriv (fun y ↦ P (ωp * t, y)) (kp * x)) =
        prm.e * (-(prm.m * prm.c * ωp / prm.e) * E (ωp * t, kp * x))) ↔
        (deriv (fun s ↦ P (s, kp * x)) (ωp * t) + E (ωp * t, kp * x) +
          relVel (P (ωp * t, kp * x)) * deriv (fun y ↦ P (ωp * t, y)) (kp * x) = 0) := by
      have hlhs : prm.m * prm.c * ωp * deriv (fun s ↦ P (s, kp * x)) (ωp * t) +
          prm.c * relVel (P (ωp * t, kp * x)) *
            (prm.m * prm.c * kp * deriv (fun y ↦ P (ωp * t, y)) (kp * x)) =
          prm.m * prm.c * ωp * (deriv (fun s ↦ P (s, kp * x)) (ωp * t) +
            relVel (P (ωp * t, kp * x)) * deriv (fun y ↦ P (ωp * t, y)) (kp * x)) := by
        calc _ = prm.m * prm.c * ωp * deriv (fun s ↦ P (s, kp * x)) (ωp * t) +
            prm.m * prm.c * (prm.c * kp) *
              (relVel (P (ωp * t, kp * x)) * deriv (fun y ↦ P (ωp * t, y)) (kp * x)) := by ring
          _ = _ := by rw [hck]; ring
      have hrhs : prm.e * (-(prm.m * prm.c * ωp / prm.e) * E (ωp * t, kp * x)) =
          -(prm.m * prm.c * ωp * E (ωp * t, kp * x)) := by field_simp
      rw [hlhs, hrhs, eq_neg_iff_add_eq_zero, ← mul_add, mul_eq_zero]
      simpa [add_assoc, add_comm, add_left_comm] using
        (or_iff_right (mul_ne_zero hmc hω.ne') : (prm.m * prm.c * ωp = 0 ∨ _) ↔ _)
    have h3 : (-(prm.m * prm.c * ωp / prm.e) * ωp * deriv (fun s ↦ E (s, kp * x)) (ωp * t) =
        -4 * Real.pi * prm.e * (sc.n₀ * N (ωp * t, kp * x)) *
          (prm.c * relVel (P (ωp * t, kp * x)))) ↔
        (deriv (fun s ↦ E (s, kp * x)) (ωp * t) =
          N (ωp * t, kp * x) * relVel (P (ωp * t, kp * x))) := by
      have hpre : -(prm.m * prm.c * ωp / prm.e) * ωp =
          -4 * Real.pi * prm.e * sc.n₀ * prm.c := by
        calc -(prm.m * prm.c * ωp / prm.e) * ωp
          _ = -(prm.m * prm.c * ωp ^ 2 / prm.e) := by ring
          _ = -(prm.m * prm.c * (4 * Real.pi * prm.e ^ 2 * sc.n₀ / prm.m) / prm.e) := by
              rw [hω2]
          _ = -4 * Real.pi * prm.e * sc.n₀ * prm.c := by field_simp
      have hrhs : -4 * Real.pi * prm.e * (sc.n₀ * N (ωp * t, kp * x)) *
          (prm.c * relVel (P (ωp * t, kp * x))) =
          (-4 * Real.pi * prm.e * sc.n₀ * prm.c) *
            (N (ωp * t, kp * x) * relVel (P (ωp * t, kp * x))) := by ring
      rw [hpre, hrhs]
      have hnz : (-4 * Real.pi * prm.e * sc.n₀ * prm.c) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ he) hn₀) hc
        exact mul_ne_zero (by norm_num) Real.pi_pos.ne'
      exact ⟨fun h ↦ mul_left_cancel₀ hnz h, fun h ↦ by rw [h]⟩
    rw [h1, h2, h3]
  constructor
  · intro h θ _ ρ _
    simpa [mul_div_cancel₀ _ hω.ne', mul_div_cancel₀ _ hk.ne'] using
      (hpt (θ / ωp) (ρ / kp)).mp (h (θ / ωp) (mem_univ _) (ρ / kp) (mem_univ _))
  · intro h t _ x _
    exact (hpt t x).mpr (h (ωp * t) (mem_univ _) (kp * x) (mem_univ _))

/-- Algebraic density recovery `N = 1 - ∂_ρ E` (`\eqref{3gl4}`) from the dimensionless density
system on an open convex time interval `I` containing `0`. -/
theorem isClassicalDensityRelation_of_isDimlessDensityPlasmaSol
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {N P E : ℝ × ℝ → ℝ} (hsol : IsDimlessDensityPlasmaSol I univ N P E)
    (hE : ContDiffOn ℝ 2 E (I ×ˢ univ))
    (hN : ContDiffOn ℝ 1 N (I ×ˢ univ))
    (hinit : ∀ ρ : ℝ, N (0, ρ) = 1 - deriv (fun y ↦ E (0, y)) ρ) :
    IsClassicalDensityRelation I univ N E := by
  have hsol' := isDimlessDensityPlasmaSol_iff.mp hsol
  have hΩ : IsOpen (I ×ˢ (univ : Set ℝ)) := hI_open.prod isOpen_univ
  have hSndE : ContDiffOn ℝ 1 (partialSnd E) (I ×ˢ univ) := hE.partialSnd hΩ
  let g : ℝ × ℝ → ℝ := fun q ↦ N q + partialSnd E q - 1
  have hg_cd : ContDiffOn ℝ 1 g (I ×ˢ univ) := (hN.add hSndE).sub contDiffOn_const
  have hg_zero : ∀ θ ∈ I, ∀ ρ : ℝ, partialFst g (θ, ρ) = 0 := by
    intro θ hθ ρ
    have hp : (θ, ρ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hθ, mem_univ ρ⟩
    have hN_fst := hN.differentiableAt_fst hΩ le_rfl hp
    have hE_fst := hSndE.differentiableAt_fst hΩ le_rfl hp
    have hg_eq : partialFst g (θ, ρ) = partialFst N (θ, ρ) + partialFst (partialSnd E) (θ, ρ) := by
      simp only [g]
      rw [partialFst_sub (hN_fst.add hE_fst) (differentiableAt_const _),
        partialFst_add hN_fst hE_fst, partialFst_const, sub_zero]
    have hamp : EqOn (partialFst E) (fun q ↦ N q * relVel (P q)) (I ×ˢ univ) := by
      rintro ⟨s, y⟩ ⟨hs, _⟩
      exact (hsol' s hs y (mem_univ y)).2.2.2.2.2.2.2
    have hschwarz : partialFst (partialSnd E) (θ, ρ) =
        partialSnd (fun q ↦ N q * relVel (P q)) (θ, ρ) := by
      rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hE hp,
        partialSnd_congrOn hΩ hp hamp]
    have hcont := (hsol' θ hθ ρ (mem_univ ρ)).2.2.2.2.2.1
    rw [hg_eq, hschwarz]
    exact hcont
  rw [isClassicalDensityRelation_iff]
  intro θ hθ ρ _
  have hEdiff : DifferentiableAt ℝ (fun y ↦ E (θ, y)) ρ :=
    hE.differentiableAt_snd hΩ (by norm_num) (p := (θ, ρ)) ⟨hθ, mem_univ ρ⟩
  have hconst : g (θ, ρ) = g (0, ρ) := by
    refine hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected (f := fun s ↦ g (s, ρ)) ?_ ?_
      hθ h0
    · intro s hs
      exact (hg_cd.differentiableAt_fst hΩ le_rfl (p := (s, ρ))
        ⟨hs, mem_univ ρ⟩).differentiableWithinAt
    · intro s hs
      exact hg_zero s hs ρ
  have hg0 : g (0, ρ) = 0 := by
    simp only [g, partialSnd_def, hinit ρ]; ring
  rw [hg0] at hconst
  refine ⟨hEdiff, ?_⟩
  simp only [g, partialSnd_def] at hconst
  linarith

/-- Reduction of the dimensionless density system (`\eqref{3gl3}`) to the density-eliminated
1D system (`\eqref{u1}`) on an open convex time interval `I` containing `0`. -/
theorem isColdPlasma1DSolOn_of_isDimlessDensityPlasmaSol
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {N P E : ℝ × ℝ → ℝ} (hsol : IsDimlessDensityPlasmaSol I univ N P E)
    (hP : ContDiffOn ℝ 1 P (I ×ˢ univ)) (hE : ContDiffOn ℝ 2 E (I ×ˢ univ))
    (hN : ContDiffOn ℝ 1 N (I ×ˢ univ))
    (hinit : ∀ ρ : ℝ, N (0, ρ) = 1 - deriv (fun y ↦ E (0, y)) ρ) :
    IsColdPlasma1DSolOn I P E := by
  have hsol' := isDimlessDensityPlasmaSol_iff.mp hsol
  have hrel := isClassicalDensityRelation_iff.mp
    (isClassicalDensityRelation_of_isDimlessDensityPlasmaSol hI_open hI_conv h0 hsol hE hN hinit)
  rw [isColdPlasma1DSolOn_iff]
  refine ⟨hP, hE.of_le (by norm_num), fun θ hθ ρ ↦ ?_⟩
  obtain ⟨_, _, hPt, hPx, hEt, _, hmom, hamp⟩ := hsol' θ hθ ρ (mem_univ ρ)
  obtain ⟨hEx, hNE⟩ := hrel θ hθ ρ (mem_univ ρ)
  refine ⟨hPt, hPx, hEt, hEx, by linarith, ?_⟩
  rw [hamp, hNE]
  ring

/-- Converse: a `C¹` solution `(P, E)` to `\eqref{u1}` with `E ∈ C²` defines a solution to
`\eqref{3gl3}` via `N = 1 - ∂_ρ E`. -/
theorem isDimlessDensityPlasmaSol_of_isColdPlasma1DSolOn
    {I : Set ℝ} (hI_open : IsOpen I) {N P E : ℝ × ℝ → ℝ}
    (hsol : IsColdPlasma1DSolOn I P E) (hE : ContDiffOn ℝ 2 E (I ×ˢ univ))
    (hN : ∀ θ ∈ I, ∀ ρ : ℝ, N (θ, ρ) = 1 - deriv (fun y ↦ E (θ, y)) ρ) :
    IsDimlessDensityPlasmaSol I univ N P E := by
  have hsol' := isColdPlasma1DSolOn_iff.mp hsol
  have hΩ : IsOpen (I ×ˢ (univ : Set ℝ)) := hI_open.prod isOpen_univ
  have hSndE : ContDiffOn ℝ 1 (partialSnd E) (I ×ˢ univ) := hE.partialSnd hΩ
  let N₀ : ℝ × ℝ → ℝ := fun q ↦ 1 - partialSnd E q
  have hN₀_cd : ContDiffOn ℝ 1 N₀ (I ×ˢ univ) := contDiffOn_const.sub hSndE
  have hNeq : EqOn N N₀ (I ×ˢ univ) := fun ⟨θ, ρ⟩ ⟨hθ, _⟩ ↦ hN θ hθ ρ
  rw [isDimlessDensityPlasmaSol_iff]
  intro θ hθ ρ _
  have hp : (θ, ρ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hθ, mem_univ ρ⟩
  obtain ⟨hPt, hPx, hEt, _, hmom, hamp⟩ := hsol'.2.2 θ hθ ρ
  have hNt_ev : (fun s ↦ N (s, ρ)) =ᶠ[𝓝 θ] fun s ↦ N₀ (s, ρ) := by
    filter_upwards [hI_open.mem_nhds hθ] with s hs
    exact hNeq ⟨hs, mem_univ ρ⟩
  have hNx_eq : (fun y ↦ N (θ, y)) = fun y ↦ N₀ (θ, y) := by
    ext y; exact hNeq ⟨hθ, mem_univ y⟩
  have hN₀_t := hN₀_cd.differentiableAt_fst hΩ le_rfl hp
  have hN₀_x := hN₀_cd.differentiableAt_snd hΩ le_rfl hp
  have hNt : DifferentiableAt ℝ (fun s ↦ N (s, ρ)) θ := hNt_ev.differentiableAt_iff.mpr hN₀_t
  have hNx : DifferentiableAt ℝ (fun y ↦ N (θ, y)) ρ := hNx_eq ▸ hN₀_x
  have hamp_eq : ∀ q ∈ I ×ˢ (univ : Set ℝ), partialFst E q = N q * relVel (P q) := by
    rintro ⟨s, y⟩ ⟨hs, _⟩
    have hE_eq := (hsol'.2.2 s hs y).2.2.2.2.2
    rw [partialFst_def]
    dsimp only
    rw [hN s hs y]
    linarith
  have hcont : deriv (fun s ↦ N (s, ρ)) θ +
      deriv (fun y ↦ N (θ, y) * relVel (P (θ, y))) ρ = 0 := by
    have h1 : deriv (fun s ↦ N (s, ρ)) θ = -partialFst (partialSnd E) (θ, ρ) := by
      rw [hNt_ev.deriv_eq]
      change partialFst N₀ (θ, ρ) = _
      simp only [N₀]
      rw [partialFst_sub (differentiableAt_const _) (hSndE.differentiableAt_fst hΩ le_rfl hp),
        partialFst_const, zero_sub]
    have h2 : deriv (fun y ↦ N (θ, y) * relVel (P (θ, y))) ρ =
        partialSnd (partialFst E) (θ, ρ) := by
      change partialSnd (fun q ↦ N q * relVel (P q)) (θ, ρ) = _
      rw [partialSnd_congrOn hΩ hp (fun q hq ↦ (hamp_eq q hq).symm)]
    rw [h1, h2, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hE hp, neg_add_cancel]
  have hamp' : deriv (fun s ↦ E (s, ρ)) θ = N (θ, ρ) * relVel (P (θ, ρ)) := by
    simpa [partialFst_def] using hamp_eq (θ, ρ) hp
  refine ⟨hNt, hNx, hPt, hPx, hEt, hcont, by linarith, hamp'⟩

/-! ### Global Characteristic Flow (`\eqref{char1}`) -/

theorem contDiff_relGamma : ContDiff ℝ ∞ relGamma := by
  have heq : relGamma = fun P ↦ Real.sqrt (1 + P ^ 2) := by
    ext P; rw [relGamma_apply]
  rw [heq]
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun P ↦ by positivity

theorem hasDerivAt_relGamma (P : ℝ) : HasDerivAt relGamma (relVel P) P := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).const_add (1 : ℝ)
  have hsqrt := h1.sqrt (by positivity)
  have hgr : (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) = relGamma := by
    ext x; rw [relGamma_apply]
  rw [hgr] at hsqrt
  convert hsqrt using 1
  rw [relVel_apply]
  have hs : Real.sqrt (1 + P ^ 2) ≠ 0 := by
    have := relGamma_pos P; rw [relGamma_apply] at this; exact this.ne'
  field_simp

theorem deriv_relGamma (P : ℝ) : deriv relGamma P = relVel P :=
  (hasDerivAt_relGamma P).deriv

theorem contDiff_relVel : ContDiff ℝ ∞ relVel := by
  have heq : relVel = fun P ↦ P / relGamma P := by
    ext P; rw [relVel_apply, relGamma_apply]
  rw [heq]
  exact contDiff_id.div contDiff_relGamma fun P ↦ (relGamma_pos P).ne'

theorem hasDerivAt_relVel (P : ℝ) : HasDerivAt relVel (plasmaK P) P := by
  have hdiv := (hasDerivAt_id P).div (hasDerivAt_relGamma P) (relGamma_pos P).ne'
  have hrv : (id / relGamma) = relVel := by
    ext x; simp [relVel_apply, relGamma_apply]
  rw [hrv] at hdiv
  convert hdiv using 1
  dsimp [id]
  rw [plasmaK_apply, relVel_apply, relGamma_apply]
  have hsq : Real.sqrt (1 + P ^ 2) ^ 2 = 1 + P ^ 2 := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (1 + P ^ 2) ≠ 0 := by
    have := relGamma_pos P; rw [relGamma_apply] at this; exact this.ne'
  have hp : 1 + P ^ 2 ≠ 0 := by positivity
  calc ((1 + P ^ 2) * Real.sqrt (1 + P ^ 2))⁻¹
    _ = ((Real.sqrt (1 + P ^ 2) ^ 2 - P ^ 2) / Real.sqrt (1 + P ^ 2)) / (1 + P ^ 2) := by
        rw [hsq]; field_simp; ring
    _ = (1 * Real.sqrt (1 + P ^ 2) - P * (P / Real.sqrt (1 + P ^ 2))) /
          Real.sqrt (1 + P ^ 2) ^ 2 := by
        field_simp; rw [hsq]

theorem deriv_relVel (P : ℝ) : deriv relVel P = plasmaK P :=
  (hasDerivAt_relVel P).deriv

theorem abs_relVel_lt_one (P : ℝ) : |relVel P| < 1 := by
  have hpos : 0 < Real.sqrt (1 + P ^ 2) := by
    have := relGamma_pos P; rwa [relGamma_apply] at this
  rw [relVel_apply, abs_div, abs_of_pos hpos, div_lt_one hpos]
  have hsq : |P| ^ 2 < Real.sqrt (1 + P ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]; linarith
  exact (sq_lt_sq₀ (abs_nonneg P) hpos.le).mp hsq

theorem abs_relVel_le_one (P : ℝ) : |relVel P| ≤ 1 :=
  (abs_relVel_lt_one P).le

theorem norm_relVel_sub_le (P₁ P₂ : ℝ) : ‖relVel P₁ - relVel P₂‖ ≤ ‖P₁ - P₂‖ := by
  have hbound : ∀ x ∈ univ, ‖plasmaK x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.norm_of_nonneg (plasmaK_pos x).le]
    exact plasmaK_le_one x
  simpa only [one_mul] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hasDerivAt_relVel x).hasDerivWithinAt) hbound (mem_univ P₂) (mem_univ P₁)

theorem hasFDerivAt_charRHS (t : ℝ) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (charRHS t)
      ((-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((plasmaK x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (plasmaK x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) x := by
  have hfn : charRHS t = fun y : ℝ × ℝ × ℝ ↦ (-y.2.1, relVel y.1, relVel y.1) := by
    funext ⟨P, E, ρ⟩; rw [charRHS_apply]
  rw [hfn]
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ -y.2.1)
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.neg
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ relVel y.1)
      (plasmaK x.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x := by
    have hcomp := (hasDerivAt_relVel x.1).hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
    change HasFDerivAt (relVel ∘ Prod.fst) _ x
    convert hcomp
    exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  exact h1.prodMk (h2.prodMk h2)

theorem fderiv_charRHS_apply (t : ℝ) (P E ρ pBar eBar q : ℝ) :
    fderiv ℝ (charRHS t) (P, E, ρ) (pBar, eBar, q) =
      (-eBar, plasmaK P * pBar, plasmaK P * pBar) := by
  rw [(hasFDerivAt_charRHS t (P, E, ρ)).fderiv]
  simp

theorem norm_charRHS_sub_le (t : ℝ) (x y : ℝ × ℝ × ℝ) :
    ‖charRHS t x - charRHS t y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul]
  rcases x with ⟨P₁, E₁, ρ₁⟩
  rcases y with ⟨P₂, E₂, ρ₂⟩
  rw [charRHS_apply, charRHS_apply]
  change max ‖-E₁ - -E₂‖ (max ‖relVel P₁ - relVel P₂‖ ‖relVel P₁ - relVel P₂‖) ≤
    max ‖P₁ - P₂‖ (max ‖E₁ - E₂‖ ‖ρ₁ - ρ₂‖)
  have h1 : ‖-E₁ - -E₂‖ = ‖E₁ - E₂‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]; congr 1; ring
  have h2 : ‖relVel P₁ - relVel P₂‖ ≤ ‖P₁ - P₂‖ := norm_relVel_sub_le P₁ P₂
  rw [h1, max_self]
  exact max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans h2 (le_max_left _ _))

theorem contDiff_charRHS (t : ℝ) : ContDiff ℝ ∞ (charRHS t) := by
  have hfn : charRHS t = fun x : ℝ × ℝ × ℝ ↦ (-x.2.1, relVel x.1, relVel x.1) := by
    funext ⟨P, E, ρ⟩; rw [charRHS_apply]
  rw [hfn]
  exact (contDiff_fst.comp contDiff_snd).neg.prodMk
    ((contDiff_relVel.comp contDiff_fst).prodMk (contDiff_relVel.comp contDiff_fst))

theorem continuous_uncurry_charRHS : Continuous (Function.uncurry charRHS) := by
  have heq : Function.uncurry charRHS = fun p : ℝ × (ℝ × ℝ × ℝ) ↦ charRHS 0 p.2 := by
    funext ⟨t, P, E, ρ⟩; simp [Function.uncurry, charRHS_apply]
  rw [heq]
  exact ((contDiff_charRHS 0).continuous).comp continuous_snd

theorem continuous_iteratedFDeriv_charRHS (k : ℕ) :
    Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ iteratedFDeriv ℝ k (charRHS p.1) p.2) := by
  have heq : (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ iteratedFDeriv ℝ k (charRHS p.1) p.2) =
      fun p ↦ iteratedFDeriv ℝ k (charRHS 0) p.2 := by
    funext p
    have hc : charRHS p.1 = charRHS 0 := by
      funext ⟨P, E, ρ⟩; simp [charRHS_apply]
    rw [hc]
  rw [heq]
  exact ((contDiff_charRHS 0).continuous_iteratedFDeriv (by simp)).comp continuous_snd

theorem norm_fderiv_charRHS_le (t : ℝ) (x : ℝ × ℝ × ℝ) :
    ‖fderiv ℝ (charRHS t) x‖ ≤ 1 := by
  rw [(hasFDerivAt_charRHS t x).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have hK : |plasmaK x.1| ≤ 1 := by
    rw [abs_of_pos (plasmaK_pos _)]; exact plasmaK_le_one _
  simp only [ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    smul_apply, smul_eq_mul]
  change max ‖-v.2.1‖ (max ‖plasmaK x.1 * v.1‖ ‖plasmaK x.1 * v.1‖) ≤
    max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖)
  rw [norm_neg, max_self, norm_mul, Real.norm_eq_abs]
  have hm : |plasmaK x.1| * ‖v.1‖ ≤ ‖v.1‖ := by
    simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg v.1)
  exact max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hm (le_max_left _ _))

/-- Global characteristic state `(P(θ), E(θ), ρ(θ))` solving `\eqref{char1}` from `(P₀, E₀, ρ₀)`. -/
def charStatePt (P₀ E₀ ρ₀ θ : ℝ) : ℝ × ℝ × ℝ :=
  ODE.nonautFlowGlobal charRHS 0 (P₀, E₀, ρ₀) θ

theorem charStatePt_def (P₀ E₀ ρ₀ θ : ℝ) :
    charStatePt P₀ E₀ ρ₀ θ = ODE.nonautFlowGlobal charRHS 0 (P₀, E₀, ρ₀) θ := by rfl

@[simp]
theorem charStatePt_zero (P₀ E₀ ρ₀ : ℝ) :
    charStatePt P₀ E₀ ρ₀ 0 = (P₀, E₀, ρ₀) := by
  rw [charStatePt_def]
  exact ODE.nonautFlowGlobal_init charRHS 0 (P₀, E₀, ρ₀)

/-- Pointwise characteristic momentum `P(θ; P₀, E₀)`. -/
def charPPt (P₀ E₀ θ : ℝ) : ℝ := (charStatePt P₀ E₀ 0 θ).1

theorem charPPt_def (P₀ E₀ θ : ℝ) : charPPt P₀ E₀ θ = (charStatePt P₀ E₀ 0 θ).1 := by rfl

@[simp]
theorem charPPt_zero (P₀ E₀ : ℝ) : charPPt P₀ E₀ 0 = P₀ := by
  rw [charPPt_def, charStatePt_zero]

/-- Pointwise characteristic electric field `E(θ; P₀, E₀)`. -/
def charEPt (P₀ E₀ θ : ℝ) : ℝ := (charStatePt P₀ E₀ 0 θ).2.1

theorem charEPt_def (P₀ E₀ θ : ℝ) : charEPt P₀ E₀ θ = (charStatePt P₀ E₀ 0 θ).2.1 := by rfl

@[simp]
theorem charEPt_zero (P₀ E₀ : ℝ) : charEPt P₀ E₀ 0 = E₀ := by
  rw [charEPt_def, charStatePt_zero]

/-- Pointwise characteristic position `ρ(θ; P₀, E₀, ρ₀)`. -/
def charRhoPt (P₀ E₀ ρ₀ θ : ℝ) : ℝ := (charStatePt P₀ E₀ ρ₀ θ).2.2

theorem charRhoPt_def (P₀ E₀ ρ₀ θ : ℝ) :
    charRhoPt P₀ E₀ ρ₀ θ = (charStatePt P₀ E₀ ρ₀ θ).2.2 := by rfl

@[simp]
theorem charRhoPt_zero (P₀ E₀ ρ₀ : ℝ) : charRhoPt P₀ E₀ ρ₀ 0 = ρ₀ := by
  rw [charRhoPt_def, charStatePt_zero]

/-- Characteristic momentum field `P(θ, ρ₀)` evaluated along initial data `(P₀, E₀)`. -/
def charP (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ := charPPt (P₀ ρ₀) (E₀ ρ₀) θ

theorem charP_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charP P₀ E₀ θ ρ₀ = charPPt (P₀ ρ₀) (E₀ ρ₀) θ := by rfl

@[simp]
theorem charP_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charP P₀ E₀ θ ρ₀ = charPPt (P₀ ρ₀) (E₀ ρ₀) θ := by rfl

theorem charP_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) : charP P₀ E₀ 0 ρ₀ = P₀ ρ₀ := by simp

/-- Characteristic electric field `E(θ, ρ₀)` evaluated along initial data `(P₀, E₀)`. -/
def charE (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ := charEPt (P₀ ρ₀) (E₀ ρ₀) θ

theorem charE_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charE P₀ E₀ θ ρ₀ = charEPt (P₀ ρ₀) (E₀ ρ₀) θ := by rfl

@[simp]
theorem charE_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charE P₀ E₀ θ ρ₀ = charEPt (P₀ ρ₀) (E₀ ρ₀) θ := by rfl

theorem charE_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) : charE P₀ E₀ 0 ρ₀ = E₀ ρ₀ := by simp

/-- Characteristic coordinate `ρ(θ, ρ₀)` evaluated along initial data `(P₀, E₀)`. -/
def charRho (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) : ℝ := charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ

theorem charRho_def (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charRho P₀ E₀ θ ρ₀ = charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ := by rfl

@[simp]
theorem charRho_apply (P₀ E₀ : ℝ → ℝ) (θ ρ₀ : ℝ) :
    charRho P₀ E₀ θ ρ₀ = charRhoPt (P₀ ρ₀) (E₀ ρ₀) ρ₀ θ := by rfl

theorem charRho_zero (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) : charRho P₀ E₀ 0 ρ₀ = ρ₀ := by simp

theorem hasDerivAt_charStatePt (P₀ E₀ ρ₀ θ : ℝ) :
    HasDerivAt (charStatePt P₀ E₀ ρ₀) (charRHS θ (charStatePt P₀ E₀ ρ₀ θ)) θ := by
  have heq : charStatePt P₀ E₀ ρ₀ = ODE.nonautFlowGlobal charRHS 0 (P₀, E₀, ρ₀) := by
    funext s; rw [charStatePt_def]
  rw [heq]
  exact ODE.hasDerivAt_nonautFlowGlobal continuous_uncurry_charRHS
    (fun t x y ↦ norm_charRHS_sub_le t x y) 0 (P₀, E₀, ρ₀) θ

theorem charStatePt_eq (P₀ E₀ ρ₀ θ : ℝ) :
    charStatePt P₀ E₀ ρ₀ θ =
      (charPPt P₀ E₀ θ, charEPt P₀ E₀ θ, charRhoPt P₀ E₀ 0 θ + ρ₀) := by
  let γ : ℝ → ℝ × ℝ × ℝ := fun s ↦ (charPPt P₀ E₀ s, charEPt P₀ E₀ s, charRhoPt P₀ E₀ 0 s + ρ₀)
  have h0 : γ 0 = (P₀, E₀, ρ₀) := by simp [γ]
  have hderiv : ∀ s : ℝ, HasDerivAt γ (charRHS s (γ s)) s := fun s ↦ by
    have hs := hasDerivAt_charStatePt P₀ E₀ 0 s
    have hp_eq : charPPt P₀ E₀ = fun r ↦ (charStatePt P₀ E₀ 0 r).1 := by
      funext r; rw [charPPt_def]
    have he_eq : charEPt P₀ E₀ = fun r ↦ (charStatePt P₀ E₀ 0 r).2.1 := by
      funext r; rw [charEPt_def]
    have hr_eq : (fun r ↦ charRhoPt P₀ E₀ 0 r + ρ₀) = fun r ↦ (charStatePt P₀ E₀ 0 r).2.2 + ρ₀ :=
      by funext r; rw [charRhoPt_def]
    have h1 : HasDerivAt (charPPt P₀ E₀) (-(charStatePt P₀ E₀ 0 s).2.1) s := by
      rw [hp_eq]
      have hpr := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hs
      rw [charRHS_def] at hpr; exact hpr
    have h2 : HasDerivAt (charEPt P₀ E₀) (relVel (charStatePt P₀ E₀ 0 s).1) s := by
      rw [he_eq]
      have hpr := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
      rw [charRHS_def] at hpr; exact hpr
    have h3 : HasDerivAt (fun r ↦ charRhoPt P₀ E₀ 0 r + ρ₀)
        (relVel (charStatePt P₀ E₀ 0 s).1) s := by
      rw [hr_eq]
      have hpr := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs).add_const ρ₀
      rw [charRHS_def] at hpr; exact hpr
    have hprod := h1.prodMk (h2.prodMk h3)
    have hrhs : charRHS s (γ s) =
        (-(charStatePt P₀ E₀ 0 s).2.1, relVel (charStatePt P₀ E₀ 0 s).1,
          relVel (charStatePt P₀ E₀ 0 s).1) := by
      dsimp [γ]; rw [charRHS_apply, charPPt_def, charEPt_def]
    rw [hrhs]
    exact hprod
  have heq := (ODE.eq_nonautFlowGlobal_of_hasDerivAt continuous_uncurry_charRHS
    (fun t x y ↦ norm_charRHS_sub_le t x y) h0 hderiv θ).symm
  rw [← charStatePt_def] at heq
  exact heq

theorem charStatePt_fst (P₀ E₀ ρ₀ θ : ℝ) :
    (charStatePt P₀ E₀ ρ₀ θ).1 = charPPt P₀ E₀ θ := by
  rw [charStatePt_eq]

theorem charStatePt_snd_fst (P₀ E₀ ρ₀ θ : ℝ) :
    (charStatePt P₀ E₀ ρ₀ θ).2.1 = charEPt P₀ E₀ θ := by
  rw [charStatePt_eq]

theorem charRhoPt_eq_add (P₀ E₀ ρ₀ θ : ℝ) :
    charRhoPt P₀ E₀ ρ₀ θ = charRhoPt P₀ E₀ 0 θ + ρ₀ := by
  rw [charRhoPt_def, charStatePt_eq]

theorem hasDerivAt_charPPt (P₀ E₀ θ : ℝ) :
    HasDerivAt (charPPt P₀ E₀) (-charEPt P₀ E₀ θ) θ := by
  have hp_eq : charPPt P₀ E₀ = fun r ↦ (charStatePt P₀ E₀ 0 r).1 := by
    funext r; rw [charPPt_def]
  rw [hp_eq]
  have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_charStatePt P₀ E₀ 0 θ)
  rw [charRHS_def, ← charEPt_def] at h
  exact h

theorem hasDerivAt_charEPt (P₀ E₀ θ : ℝ) :
    HasDerivAt (charEPt P₀ E₀) (relVel (charPPt P₀ E₀ θ)) θ := by
  have he_eq : charEPt P₀ E₀ = fun r ↦ (charStatePt P₀ E₀ 0 r).2.1 := by
    funext r; rw [charEPt_def]
  rw [he_eq]
  have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_charStatePt P₀ E₀ 0 θ)
  rw [charRHS_def, ← charPPt_def] at h
  exact h

theorem hasDerivAt_charRhoPt (P₀ E₀ ρ₀ θ : ℝ) :
    HasDerivAt (charRhoPt P₀ E₀ ρ₀) (relVel (charPPt P₀ E₀ θ)) θ := by
  have hr_eq : charRhoPt P₀ E₀ ρ₀ = fun r ↦ (charStatePt P₀ E₀ ρ₀ r).2.2 := by
    funext r; rw [charRhoPt_def]
  rw [hr_eq]
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_charStatePt P₀ E₀ ρ₀ θ)
  rw [charRHS_def, charStatePt_fst] at h
  exact h

theorem isCharSolOn_charPt (P₀ E₀ ρ₀ : ℝ) :
    IsCharSolOn univ (charPPt P₀ E₀) (charEPt P₀ E₀) (charRhoPt P₀ E₀ ρ₀) := by
  rw [isCharSolOn_iff]
  intro θ _
  exact ⟨(hasDerivAt_charPPt P₀ E₀ θ).hasDerivWithinAt,
    (hasDerivAt_charEPt P₀ E₀ θ).hasDerivWithinAt,
    (hasDerivAt_charRhoPt P₀ E₀ ρ₀ θ).hasDerivWithinAt⟩

theorem isCharSolOn_char (P₀ E₀ : ℝ → ℝ) (ρ₀ : ℝ) :
    IsCharSolOn univ (fun θ ↦ charP P₀ E₀ θ ρ₀) (fun θ ↦ charE P₀ E₀ θ ρ₀)
      (fun θ ↦ charRho P₀ E₀ θ ρ₀) :=
  isCharSolOn_charPt (P₀ ρ₀) (E₀ ρ₀) ρ₀

end

end

end Papers.arxiv_2510_16613
