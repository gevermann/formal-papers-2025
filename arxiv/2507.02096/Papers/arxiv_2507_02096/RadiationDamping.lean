module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.CapacitancePotential
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.LeftRight
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Wronskian Radiation Damping and Nonexistence of Nonzero Real Resonances

Wronskian monotonicity identity and uniqueness theorem proving that the open coupled Helmholtz
system `IsCoupledResonanceSolution` admits no nontrivial
piecewise-$C^2$ solution with $\mathrm{Re}\,\omega \ne 0$ and $\mathrm{Im}\,\omega \ge 0$,
and in particular no nonzero real resonant frequencies, for Section 2.1
of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing edge and bulk localisation in
non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `coupledResonance_eq_zero_of_re_ne_zero_im_nonneg`: Wronskian radiation-damping theorem ruling out
  nontrivial piecewise-$C^2$ modes with $\mathrm{Re}\,\omega \ne 0$ and
  $\mathrm{Im}\,\omega \ge 0$.
- `real_nonzero_resonance_trivial`: specializing to real nonzero frequencies
  $\omega \in \mathbb{R} \setminus \{0\}$, proving $u = 0$.

## Source correspondence

- `\label{eq:coupled ods}` and `\label{thm:gauge}` (`main.tex:136-146`, `main.tex:175-178`):
  Section 2.1.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2507_02096

/-! ### Wronskian Radiation Damping and Nonexistence of Nonzero Real Resonances -/

private lemma im_star_mul_mul_self (z u : ℂ) :
    (starRingEnd ℂ u * (z * u)).im = z.im * ‖u‖ ^ 2 := by
  have hnorm : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linear_combination z.im * hnorm

private lemma continuousOn_extend_Ioo {E : Type*} [TopologicalSpace E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} {la lb : E} (hf : ContinuousOn f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) (𝓝 la)) (hb : Tendsto f (𝓝[<] b) (𝓝 lb)) :
    ContinuousOn (fun x ↦ if x ≤ a then la else if b ≤ x then lb else f x) (Icc a b) := by
  set g := fun x ↦ if x ≤ a then la else if b ≤ x then lb else f x
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hxa | hxa
  · have hgx : g x = la := by simp [g, ← hxa]
    rw [ContinuousWithinAt, hgx, Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVo, haV, hVU⟩ := mem_nhdsWithin.mp (ha hU)
    refine mem_nhdsWithin.mpr
      ⟨V ∩ Iio b, hVo.inter isOpen_Iio, ⟨hxa ▸ haV, hxa ▸ hab⟩, fun y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hy.2.1 with hya | hya
    · have hgy : g y = la := by simp [g, ← hya]
      change g y ∈ U
      rw [hgy]
      exact mem_of_mem_nhds hU
    · have hgy : g y = f y := by simp [g, not_le.mpr hya, not_le.mpr hy.1.2]
      change g y ∈ U
      rw [hgy]
      exact hVU ⟨hy.1.1, hya⟩
  · rcases eq_or_lt_of_le hx.2 with hxb | hxb
    · have hgx : g x = lb := by simp [g, hxb, not_le.mpr hab]
      rw [ContinuousWithinAt, hgx, Filter.tendsto_def]
      intro U hU
      obtain ⟨V, hVo, hbV, hVU⟩ := mem_nhdsWithin.mp (hb hU)
      refine mem_nhdsWithin.mpr
        ⟨V ∩ Ioi a, hVo.inter isOpen_Ioi, ⟨hxb.symm ▸ hbV, hxa⟩, fun y hy ↦ ?_⟩
      rcases eq_or_lt_of_le hy.2.2 with hyb | hyb
      · have hgy : g y = lb := by simp [g, hyb, not_le.mpr hab]
        change g y ∈ U
        rw [hgy]
        exact mem_of_mem_nhds hU
      · have hgy : g y = f y := by simp [g, not_le.mpr hy.1.2, not_le.mpr hyb]
        change g y ∈ U
        rw [hgy]
        exact hVU ⟨hy.1.1, hyb⟩
    · have hcont : ContinuousAt f x := (hf x ⟨hxa, hxb⟩).continuousAt (Ioo_mem_nhds hxa hxb)
      refine (hcont.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hxa hxb] with y hy
      simp [g, not_le.mpr hy.1, not_le.mpr hy.2]

private lemma wronskian_step_on_Ioo {a b gamma v_loc : ℝ} (hab : a < b) (_hv_ne : v_loc ≠ 0)
    {omega : ℂ} (him : 0 ≤ omega.im) {u : ℝ → ℂ} {du_a du_b : ℂ}
    (hu_cont : Continuous u) (hu_reg : ContDiffOn ℝ 2 u (Ioo a b))
    (hode : ∀ x ∈ Ioo a b,
      deriv (deriv u) x + (gamma : ℂ) * deriv u x + (omega ^ 2 / (v_loc : ℂ) ^ 2) * u x = 0)
    (hdua : Tendsto (deriv u) (𝓝[>] a) (𝓝 du_a))
    (hdub : Tendsto (deriv u) (𝓝[<] b) (𝓝 du_b)) :
    Real.exp (-gamma * (b - a)) * (-omega.re * (starRingEnd ℂ (u a) * du_a).im) ≤
      -omega.re * (starRingEnd ℂ (u b) * du_b).im := by
  let raw : ℝ → ℂ := fun x ↦ if x ≤ a then du_a else if b ≤ x then du_b else deriv u x
  let Phi : ℝ → ℝ := fun x ↦
    Real.exp (gamma * (x - a)) * (-omega.re * (starRingEnd ℂ (u x) * raw x).im)
  have hdu_cont : ContinuousOn (deriv u) (Ioo a b) := fun x hx ↦
    ((hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt_deriv_two).continuousAt
      |>.continuousWithinAt
  have hPhi_cont : ContinuousOn Phi (Icc a b) := by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
    exact Complex.continuous_im.comp_continuousOn
      ((Complex.continuous_conj.comp hu_cont).continuousOn.mul
        (continuousOn_extend_Ioo hab hdu_cont hdua hdub))
  have hPhi_deriv : ∀ x ∈ Ioo a b,
      HasDerivAt Phi
        (Real.exp (gamma * (x - a)) * (2 * omega.re ^ 2 * omega.im / v_loc ^ 2 * ‖u x‖ ^ 2)) x := by
    intro x hx
    let Phi_in : ℝ → ℝ := fun y ↦
      Real.exp (gamma * (y - a)) * (-omega.re * (starRingEnd ℂ (u y) * deriv u y).im)
    have heq : Phi =ᶠ[𝓝 x] Phi_in := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp [Phi, Phi_in, raw, not_le.mpr hy.1, not_le.mpr hy.2]
    have hcx : ContDiffAt ℝ 2 u x := hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)
    have hu1 : HasDerivAt u (deriv u x) x := (hcx.differentiableAt (by norm_num)).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
      hcx.differentiableAt_deriv_two.hasDerivAt
    have hconj : HasDerivAt (fun y ↦ starRingEnd ℂ (u y)) (starRingEnd ℂ (deriv u x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hu1
    have him_d : HasDerivAt (fun y ↦ (starRingEnd ℂ (u y) * deriv u y).im)
        (starRingEnd ℂ (deriv u x) * deriv u x + starRingEnd ℂ (u x) * deriv (deriv u) x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hconj.mul hu2)
    have hexp_d : HasDerivAt (fun y ↦ Real.exp (gamma * (y - a)))
        (Real.exp (gamma * (x - a)) * gamma) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).sub_const a).const_mul gamma).exp
    have hd_raw := hexp_d.mul (him_d.const_mul (-omega.re))
    have hdd : deriv (deriv u) x =
        -(gamma : ℂ) * deriv u x + (-(omega ^ 2 / (v_loc : ℂ) ^ 2)) * u x := by
      linear_combination hode x hx
    have him_eval :
        (starRingEnd ℂ (deriv u x) * deriv u x + starRingEnd ℂ (u x) * deriv (deriv u) x).im =
          -gamma * (starRingEnd ℂ (u x) * deriv u x).im -
            (2 * omega.re * omega.im / v_loc ^ 2) * ‖u x‖ ^ 2 := by
      have hself : (starRingEnd ℂ (deriv u x) * deriv u x).im = 0 := by
        simp [Complex.mul_im]; ring
      have hsq_im : (-(omega ^ 2 / (v_loc : ℂ) ^ 2)).im =
          -(2 * omega.re * omega.im / v_loc ^ 2) := by
        have hv2 : ((v_loc : ℂ) ^ 2) = ((v_loc ^ 2 : ℝ) : ℂ) := by norm_cast
        rw [hv2, Complex.neg_im, Complex.div_ofReal_im]; simp [sq, Complex.mul_im]; ring
      rw [hdd, mul_add, Complex.add_im, hself, zero_add, Complex.add_im]
      have hg_im : (starRingEnd ℂ (u x) * (-(gamma : ℂ) * deriv u x)).im =
          -gamma * (starRingEnd ℂ (u x) * deriv u x).im := by simp [Complex.mul_im]; ring
      rw [hg_im, im_star_mul_mul_self (-(omega ^ 2 / (v_loc : ℂ) ^ 2)) (u x), hsq_im]; ring
    refine (hd_raw.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [him_eval]; ring
  have hmono : MonotoneOn Phi (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hPhi_cont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (hPhi_deriv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hPhi_deriv x hx).deriv]
      exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (div_nonneg (by positivity) (sq_nonneg v_loc)) (sq_nonneg _))
  have hle := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hPa : Phi a = -omega.re * (starRingEnd ℂ (u a) * du_a).im := by simp [Phi, raw]
  have hPb : Phi b =
      Real.exp (gamma * (b - a)) * (-omega.re * (starRingEnd ℂ (u b) * du_b).im) := by
    simp [Phi, raw, not_le.mpr hab]
  rw [hPa, hPb] at hle
  have hexp_cancel : Real.exp (-gamma * (b - a)) * Real.exp (gamma * (b - a)) = 1 := by
    rw [← Real.exp_add, show -gamma * (b - a) + gamma * (b - a) = 0 by ring, Real.exp_zero]
  calc Real.exp (-gamma * (b - a)) * (-omega.re * (starRingEnd ℂ (u a) * du_a).im)
      ≤ Real.exp (-gamma * (b - a)) *
          (Real.exp (gamma * (b - a)) * (-omega.re * (starRingEnd ℂ (u b) * du_b).im)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = (Real.exp (-gamma * (b - a)) * Real.exp (gamma * (b - a))) *
          (-omega.re * (starRingEnd ℂ (u b) * du_b).im) := (mul_assoc _ _ _).symm
    _ = -omega.re * (starRingEnd ℂ (u b) * du_b).im := by rw [hexp_cancel, one_mul]

private lemma ode2_eq_zero_on_Icc {a b : ℝ} (hab : a < b) {gamma q : ℂ} {u : ℝ → ℂ} {du_b : ℂ}
    (hu_cont : Continuous u) (hu_reg : ContDiffOn ℝ 2 u (Ioo a b))
    (hode : ∀ x ∈ Ioo a b, deriv (deriv u) x + gamma * deriv u x + q * u x = 0)
    (hua : u a = 0) (hdua : Tendsto (deriv u) (𝓝[>] a) (𝓝 0))
    (hdub : Tendsto (deriv u) (𝓝[<] b) (𝓝 du_b)) :
    (∀ x ∈ Icc a b, u x = 0) ∧ du_b = 0 := by
  let g : ℝ → ℂ × ℂ := fun x ↦
    (u x, if x ≤ a then 0 else if b ≤ x then du_b else deriv u x)
  let g' : ℝ → ℂ × ℂ := fun x ↦ (deriv u x, -(gamma * deriv u x + q * u x))
  have hdu_cont : ContinuousOn (deriv u) (Ioo a b) := fun x hx ↦
    ((hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)).differentiableAt_deriv_two).continuousAt
      |>.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu_cont.continuousOn.prodMk (continuousOn_extend_Ioo hab hdu_cont hdua hdub)
  have hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hcx : ContDiffAt ℝ 2 u x := hu_reg.contDiffAt (Ioo_mem_nhds hx.1 hx.2)
    have hu1 : HasDerivAt u (deriv u x) x := (hcx.differentiableAt (by norm_num)).hasDerivAt
    have hu2 : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
      hcx.differentiableAt_deriv_two.hasDerivAt
    have hdd : deriv (deriv u) x = -(gamma * deriv u x + q * u x) := by
      linear_combination hode x hx
    have hg_eq : g =ᶠ[𝓝 x] fun y ↦ (u y, deriv u y) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      simp [g, not_le.mpr hy.1, not_le.mpr hy.2]
    exact (HasDerivAt.prodMk hu1 (hdd ▸ hu2)).congr_of_eventuallyEq hg_eq
  have hinit : ‖g a‖ ≤ 0 := by simp [g, hua]
  let K : ℝ := 1 + ‖gamma‖ + ‖q‖
  have hbound : ∀ x ∈ Ioo a b, ‖g' x‖ ≤ K * ‖g x‖ + 0 := by
    intro x hx
    have h1 : ‖u x‖ ≤ ‖g x‖ := norm_fst_le (g x)
    have h2 : ‖deriv u x‖ ≤ ‖g x‖ := by
      have hgx2 : (g x).2 = deriv u x := by simp [g, not_le.mpr hx.1, not_le.mpr hx.2]
      rw [← hgx2]
      exact norm_snd_le (g x)
    rw [add_zero, Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖deriv u x‖ ≤ 1 * ‖g x‖ := by linarith
        _ ≤ K * ‖g x‖ := mul_le_mul_of_nonneg_right
            (by dsimp [K]; linarith [norm_nonneg gamma, norm_nonneg q]) (norm_nonneg _)
    · calc ‖-(gamma * deriv u x + q * u x)‖
          = ‖gamma * deriv u x + q * u x‖ := norm_neg _
        _ ≤ ‖gamma * deriv u x‖ + ‖q * u x‖ := norm_add_le _ _
        _ = ‖gamma‖ * ‖deriv u x‖ + ‖q‖ * ‖u x‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖gamma‖ * ‖g x‖ + ‖q‖ * ‖g x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        _ ≤ K * ‖g x‖ := by dsimp [K]; nlinarith [norm_nonneg (g x)]
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (left_mem_Icc.mpr hab.le) hg_cont hg_deriv hinit hbound
  have hg_zero : ∀ x ∈ Icc a b, g x = 0 := fun x hx ↦ by
    have hle := hgron x hx
    rw [gronwallBound_ε0_δ0] at hle
    exact norm_le_zero_iff.mp hle
  refine ⟨fun x hx ↦ congrArg Prod.fst (hg_zero x hx), ?_⟩
  have hb := congrArg Prod.snd (hg_zero b (right_mem_Icc.mpr hab.le))
  simpa [g, not_le.mpr hab] using hb

private lemma exp_ray_eq_zero_of_lt {a₀ : ℝ} {c_coef : ℂ} {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_diff : ∀ x < a₀, DifferentiableAt ℝ u x)
    (hode : ∀ x < a₀, deriv u x + c_coef * u x = 0) (hua : u a₀ = 0) :
    ∀ x ≤ a₀, u x = 0 := by
  let f : ℝ → ℂ := fun x ↦ u x * Complex.exp (c_coef * ((x : ℂ) - (a₀ : ℂ)))
  have hf_diff : DifferentiableOn ℝ f (Iio a₀) := fun x hx ↦ by
    have hexp : DifferentiableAt ℝ (fun y : ℝ ↦ Complex.exp (c_coef * ((y : ℂ) - (a₀ : ℂ)))) x :=
      ((Complex.ofRealCLM.differentiableAt.sub_const (a₀ : ℂ)).const_mul c_coef).cexp
    exact ((hu_diff x hx).mul hexp).differentiableWithinAt
  have hf_const : ∀ x ∈ Iio a₀, f x = f (a₀ - 1) := by
    intro x hx
    refine (convex_Iio a₀).is_const_of_fderivWithin_eq_zero hf_diff (fun y hy ↦ ?_) hx (by simp)
    have hu_d : HasDerivAt u (deriv u y) y := (hu_diff y hy).hasDerivAt
    have hlin_d : HasDerivAt (fun z : ℝ ↦ c_coef * ((z : ℂ) - (a₀ : ℂ))) c_coef y := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub_const (a₀ : ℂ)).const_mul c_coef
    have hd : HasDerivAt f
        ((deriv u y + c_coef * u y) * Complex.exp (c_coef * ((y : ℂ) - (a₀ : ℂ)))) y := by
      convert hu_d.mul hlin_d.cexp using 1; ring
    rw [hode y hy, zero_mul] at hd
    rw [fderivWithin_eq_fderiv (isOpen_Iio.uniqueDiffWithinAt hy) hd.differentiableAt]
    ext1; simp [hd.deriv]
  have hf_cont : Continuous f :=
    hu_cont.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)))
  have hfa₀ : f a₀ = f (a₀ - 1) := by
    have hcl : a₀ ∈ closure (Iio a₀) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
    exact closure_minimal (fun y hy ↦ hf_const y hy) (isClosed_eq hf_cont continuous_const) hcl
  have hc0 : f (a₀ - 1) = 0 := by simpa [f, hua] using hfa₀.symm
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact hua
  · exact (mul_eq_zero.mp ((hf_const x hlt).trans hc0)).resolve_right (Complex.exp_ne_zero _)

private lemma exp_ray_eq_zero_of_gt {b₀ : ℝ} {c_coef : ℂ} {u : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_diff : ∀ x > b₀, DifferentiableAt ℝ u x)
    (hode : ∀ x > b₀, deriv u x - c_coef * u x = 0) (hub : u b₀ = 0) :
    ∀ x ≥ b₀, u x = 0 := by
  have href : ∀ y ≤ -b₀, u (-y) = 0 := by
    refine exp_ray_eq_zero_of_lt (c_coef := c_coef) (hu_cont.comp continuous_neg)
      (fun y hy ↦ (hu_diff (-y) (by linarith)).comp y differentiableAt_id.neg) (fun y hy ↦ ?_)
      (by simpa using hub)
    have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
    have hcomp : HasDerivAt (fun z ↦ u (-z)) (-deriv u (-y)) y := by
      simpa [Function.comp_def, neg_one_smul] using
        ((hu_diff (-y) (by linarith)).hasDerivAt).scomp y hneg
    rw [hcomp.deriv]; linear_combination -(hode (-y) (by linarith))
  intro x hx
  simpa using href (-x) (by linarith)

/-- Wronskian radiation-damping theorem: for any frequency $\omega \in \mathbb{C}$ with
$\mathrm{Re}\,\omega \ne 0$ and $\mathrm{Im}\,\omega \ge 0$, every solution of
`IsCoupledResonanceSolution` vanishes identically. -/
theorem coupledResonance_eq_zero_of_re_ne_zero_im_nonneg {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) {v delta : ℝ} (hv : 0 < v) (hdelta : 0 < delta)
    {omega : ℂ} (hre : omega.re ≠ 0) (him : 0 ≤ omega.im) {u : ℝ → ℂ}
    (hsol : IsCoupledResonanceSolution hN c v delta omega u) :
    u = 0 := by
  rcases (isCoupledResonanceSolution_def hN c v delta omega u).mp hsol with
    ⟨hreg, hres_ode, hbg_ode, hu_cont, hjumpL, hjumpR, hradL, hradR⟩
  choose duL hduL_left hduL_right using hjumpL
  choose duR hduR_right hduR_left using hjumpR
  set i0 : Fin N := ⟨0, hN⟩
  set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set a0 := c.leftEndpoint i0
  set blast := c.rightEndpoint ilast
  have hreg_res : ∀ i : Fin N, ContDiffOn ℝ 2 u (Ioo (c.leftEndpoint i) (c.rightEndpoint i)) := by
    intro i; refine hreg.mono fun x hx ↦ Or.inl ?_
    rw [c.domain_def, mem_iUnion]; exact ⟨i, by rwa [c.resonatorInterval_def]⟩
  have hreg_gap : ∀ (m : ℕ) (hm : m + 1 < N),
      ContDiffOn ℝ 2 u
        (Ioo (c.rightEndpoint ⟨m, Nat.lt_of_succ_lt hm⟩) (c.leftEndpoint ⟨m + 1, hm⟩)) := by
    intro m hm; refine hreg.mono fun x hx ↦ Or.inr ?_
    exact (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨⟨m, by omega⟩, hx⟩))
  have hduL0 : duL i0 = -Complex.I * (omega / (v : ℂ)) * u a0 := by
    have hlim : Tendsto (deriv u) (𝓝[<] a0) (𝓝 (-Complex.I * (omega / (v : ℂ)) * u a0)) := by
      refine (Tendsto.const_mul (-Complex.I * (omega / (v : ℂ)))
        (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      linear_combination -(hradL x hx)
    exact tendsto_nhds_unique (hduL_left i0) hlim
  have hduRlast : duR ilast = Complex.I * (omega / (v : ℂ)) * u blast := by
    have hlim : Tendsto (deriv u) (𝓝[>] blast) (𝓝 (Complex.I * (omega / (v : ℂ)) * u blast)) := by
      refine (Tendsto.const_mul (Complex.I * (omega / (v : ℂ)))
        (hu_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hrad := hradR x hx
      linear_combination -hrad
    exact tendsto_nhds_unique (hduR_right ilast) hlim
  let psiAt : ℂ → ℝ → ℝ := fun du x₀ ↦ -omega.re * (starRingEnd ℂ (u x₀) * du).im
  have hpsi_res : ∀ i : Fin N,
      Real.exp (-c.gamma i * c.ell i) * psiAt (duL i) (c.leftEndpoint i) ≤
        psiAt (duR i) (c.rightEndpoint i) := by
    intro i
    have hstep := wronskian_step_on_Ioo (c.leftEndpoint_lt_rightEndpoint i) (c.speed_pos i).ne'
      him hu_cont (hreg_res i) (fun x hx ↦ hres_ode i x (by rwa [c.resonatorInterval_def]))
      (hduL_right i) (hduR_left i)
    have hlen : c.rightEndpoint i - c.leftEndpoint i = c.ell i := by
      rw [c.rightEndpoint_def]; ring
    have hscale : ∀ (du : ℂ) (x₀ : ℝ),
        -omega.re * (starRingEnd ℂ (u x₀) * ((delta : ℂ) * du)).im = delta * psiAt du x₀ := by
      intro du x₀; dsimp [psiAt]; simp [Complex.mul_im]; ring
    rw [hlen, hscale, hscale] at hstep
    have hstep' : delta * (Real.exp (-c.gamma i * c.ell i) * psiAt (duL i) (c.leftEndpoint i)) ≤
        delta * psiAt (duR i) (c.rightEndpoint i) := by linarith
    exact le_of_mul_le_mul_left hstep' hdelta
  have hpsi_gap : ∀ (m : ℕ) (hm : m + 1 < N),
      psiAt (duR ⟨m, Nat.lt_of_succ_lt hm⟩) (c.rightEndpoint ⟨m, Nat.lt_of_succ_lt hm⟩) ≤
        psiAt (duL ⟨m + 1, hm⟩) (c.leftEndpoint ⟨m + 1, hm⟩) := by
    intro m hm
    have hstep := wronskian_step_on_Ioo (gamma := 0) (c.rightEndpoint_lt_leftEndpoint_succ m hm)
      hv.ne' him hu_cont (hreg_gap m hm)
      (fun x hx ↦ by
        have hxc : x ∈ (closure c.domain)ᶜ :=
          (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨⟨m, by omega⟩, hx⟩))
        simpa using hbg_ode x hxc)
      (hduR_right ⟨m, Nat.lt_of_succ_lt hm⟩) (hduL_left ⟨m + 1, hm⟩)
    simpa [psiAt] using hstep
  have hchain_psi : ∀ (m : ℕ) (hm : m < N),
      ∃ p > 0, p * psiAt (duL i0) a0 ≤ psiAt (duR ⟨m, hm⟩) (c.rightEndpoint ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact ⟨Real.exp (-c.gamma i0 * c.ell i0), Real.exp_pos _, hpsi_res i0⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp, hle_m⟩ := ih (Nat.lt_of_succ_lt hm)
      let e_next := Real.exp (-c.gamma ⟨m + 1, hm⟩ * c.ell ⟨m + 1, hm⟩)
      refine ⟨e_next * p, mul_pos (Real.exp_pos _) hp, ?_⟩
      calc (e_next * p) * psiAt (duL i0) a0
          = e_next * (p * psiAt (duL i0) a0) := mul_assoc _ _ _
        _ ≤ e_next * psiAt (duR ⟨m, Nat.lt_of_succ_lt hm⟩)
              (c.rightEndpoint ⟨m, Nat.lt_of_succ_lt hm⟩) :=
            mul_le_mul_of_nonneg_left hle_m (Real.exp_nonneg _)
        _ ≤ e_next * psiAt (duL ⟨m + 1, hm⟩) (c.leftEndpoint ⟨m + 1, hm⟩) :=
            mul_le_mul_of_nonneg_left (hpsi_gap m hm) (Real.exp_nonneg _)
        _ ≤ psiAt (duR ⟨m + 1, hm⟩) (c.rightEndpoint ⟨m + 1, hm⟩) := hpsi_res ⟨m + 1, hm⟩
  obtain ⟨p_tot, hp_tot, hpsi_tot⟩ := hchain_psi (N - 1) (Nat.sub_lt hN zero_lt_one)
  have hpsi0_val : psiAt (duL i0) a0 = (omega.re ^ 2 / v) * ‖u a0‖ ^ 2 := by
    dsimp [psiAt]
    rw [hduL0, im_star_mul_mul_self (-Complex.I * (omega / (v : ℂ))) (u a0)]
    have him0 : (-Complex.I * (omega / (v : ℂ))).im = -(omega.re / v) := by
      have hdiv : (omega / (v : ℂ)).re = omega.re / v := by simp [Complex.div_ofReal_re]
      simp [Complex.mul_im, hdiv]
    rw [him0]; ring
  have hpsilast_val : psiAt (duR ilast) blast = -((omega.re ^ 2 / v) * ‖u blast‖ ^ 2) := by
    dsimp [psiAt]
    rw [hduRlast, im_star_mul_mul_self (Complex.I * (omega / (v : ℂ))) (u blast)]
    have himl : (Complex.I * (omega / (v : ℂ))).im = omega.re / v := by
      have hdiv : (omega / (v : ℂ)).re = omega.re / v := by simp [Complex.div_ofReal_re]
      simp [Complex.mul_im, hdiv]
    rw [himl]; ring
  have hua0_zero : u a0 = 0 := by
    change p_tot * psiAt (duL i0) a0 ≤ psiAt (duR ilast) blast at hpsi_tot
    rw [hpsi0_val, hpsilast_val] at hpsi_tot
    have hc_pos : 0 < p_tot * (omega.re ^ 2 / v) :=
      mul_pos hp_tot (div_pos (sq_pos_of_ne_zero hre) hv)
    have hnonpos : p_tot * (omega.re ^ 2 / v) * ‖u a0‖ ^ 2 ≤ 0 := by
      have hrhs : -((omega.re ^ 2 / v) * ‖u blast‖ ^ 2) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (div_nonneg (sq_nonneg _) hv.le) (sq_nonneg _))
      linarith
    have hsq0 : ‖u a0‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hnonpos hc_pos
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u a0)])
  have hduL0_zero : duL i0 = 0 := by rw [hduL0, hua0_zero, mul_zero]
  have hprop_zero : ∀ (m : ℕ) (hm : m < N),
      u (c.leftEndpoint ⟨m, hm⟩) = 0 ∧ duL ⟨m, hm⟩ = 0 ∧
      (∀ x ∈ Icc (c.leftEndpoint ⟨m, hm⟩) (c.rightEndpoint ⟨m, hm⟩), u x = 0) ∧
      duR ⟨m, hm⟩ = 0 ∧
      (∀ hm1 : m + 1 < N,
        ∀ x ∈ Icc (c.rightEndpoint ⟨m, hm⟩) (c.leftEndpoint ⟨m + 1, hm1⟩), u x = 0) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hres0 := ode2_eq_zero_on_Icc (c.leftEndpoint_lt_rightEndpoint i0) hu_cont (hreg_res i0)
        (fun x hx ↦ hres_ode i0 x (by rwa [c.resonatorInterval_def])) hua0_zero
        (by simpa [hduL0_zero] using hduL_right i0) (hduR_left i0)
      have hduR0 : duR i0 = 0 :=
        (mul_eq_zero.mp hres0.2).resolve_left (Complex.ofReal_ne_zero.mpr hdelta.ne')
      refine ⟨hua0_zero, hduL0_zero, hres0.1, hduR0, fun hm1 ↦ ?_⟩
      exact (ode2_eq_zero_on_Icc (gamma := 0) (c.rightEndpoint_lt_leftEndpoint_succ 0 hm1) hu_cont
        (hreg_gap 0 hm1)
        (fun x hx ↦ by
          have hxc :=
            (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨⟨0, by omega⟩, hx⟩))
          simpa using hbg_ode x hxc)
        (hres0.1 _ (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint i0).le))
        (by simpa [hduR0] using hduR_right i0) (hduL_left ⟨1, hm1⟩)).1
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_lt hm
      rcases ih hm_lt with ⟨_, _, hIcc_m, hduR_m, hgap_m⟩
      have hgap_full := ode2_eq_zero_on_Icc (gamma := 0)
        (c.rightEndpoint_lt_leftEndpoint_succ m hm) hu_cont (hreg_gap m hm)
        (fun x hx ↦ by
          have hxc :=
            (mem_compl_closure_domain_iff hN c x).mpr (Or.inr (Or.inr ⟨⟨m, by omega⟩, hx⟩))
          simpa using hbg_ode x hxc)
        (hIcc_m _ (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le))
        (by simpa [hduR_m] using hduR_right ⟨m, hm_lt⟩) (hduL_left ⟨m + 1, hm⟩)
      have hua_succ : u (c.leftEndpoint ⟨m + 1, hm⟩) = 0 :=
        hgap_full.1 _ (right_mem_Icc.mpr (c.rightEndpoint_lt_leftEndpoint_succ m hm).le)
      have hres_succ := ode2_eq_zero_on_Icc (c.leftEndpoint_lt_rightEndpoint ⟨m + 1, hm⟩) hu_cont
        (hreg_res ⟨m + 1, hm⟩)
        (fun x hx ↦ hres_ode ⟨m + 1, hm⟩ x (by rwa [c.resonatorInterval_def])) hua_succ
        (by simpa [hgap_full.2] using hduL_right ⟨m + 1, hm⟩) (hduR_left ⟨m + 1, hm⟩)
      have hduR_succ : duR ⟨m + 1, hm⟩ = 0 :=
        (mul_eq_zero.mp hres_succ.2).resolve_left (Complex.ofReal_ne_zero.mpr hdelta.ne')
      refine ⟨hua_succ, hgap_full.2, hres_succ.1, hduR_succ, fun hm2 ↦ ?_⟩
      exact (ode2_eq_zero_on_Icc (gamma := 0) (c.rightEndpoint_lt_leftEndpoint_succ (m + 1) hm2)
        hu_cont (hreg_gap (m + 1) hm2)
        (fun x hx ↦ by
          have hxc := (mem_compl_closure_domain_iff hN c x).mpr
            (Or.inr (Or.inr ⟨⟨m + 1, by omega⟩, hx⟩))
          simpa using hbg_ode x hxc)
        (hres_succ.1 _ (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le))
        (by simpa [hduR_succ] using hduR_right ⟨m + 1, hm⟩) (hduL_left ⟨m + 2, hm2⟩)).1
  ext x
  by_cases hx_cl : x ∈ closure c.domain
  · rw [closure_domain_eq, mem_iUnion] at hx_cl
    rcases hx_cl with ⟨i, hxi⟩
    exact (hprop_zero i i.2).2.2.1 x hxi
  · rcases (mem_compl_closure_domain_iff hN c x).mp hx_cl with hlt | hgt | ⟨r, hr⟩
    · refine exp_ray_eq_zero_of_lt hu_cont (fun y hy ↦ ?_) hradL hua0_zero x hlt.le
      have hy_mem : y ∈ c.domain ∪ (closure c.domain)ᶜ :=
        Or.inr ((mem_compl_closure_domain_iff hN c y).mpr (Or.inl hy))
      exact (hreg.contDiffAt ((isOpen_domain c).union isClosed_closure.isOpen_compl
        |>.mem_nhds hy_mem)).differentiableAt (by norm_num)
    · have hub_last : u blast = 0 :=
        (hprop_zero (N - 1) (Nat.sub_lt hN zero_lt_one)).2.2.1 blast
          (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint ilast).le)
      refine exp_ray_eq_zero_of_gt hu_cont (fun y hy ↦ ?_) hradR hub_last x hgt.le
      have hy_mem : y ∈ c.domain ∪ (closure c.domain)ᶜ :=
        Or.inr ((mem_compl_closure_domain_iff hN c y).mpr (Or.inr (Or.inl hy)))
      exact (hreg.contDiffAt ((isOpen_domain c).union isClosed_closure.isOpen_compl
        |>.mem_nhds hy_mem)).differentiableAt (by norm_num)
    · exact (hprop_zero r (by have := r.2; omega)).2.2.2.2 (by have := r.2; omega) x
        ⟨hr.1.le, hr.2.le⟩

/-- Nonexistence of nontrivial solutions of `IsCoupledResonanceSolution` at any nonzero real
frequency $\omega = w \in \mathbb{R} \setminus \{0\}$ (including for chains with nonzero gauge
potential $\gamma \ne 0$). -/
theorem real_nonzero_resonance_trivial {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    {v delta w : ℝ} (hv : 0 < v) (hdelta : 0 < delta) (hw : w ≠ 0) {u : ℝ → ℂ}
    (hsol : IsCoupledResonanceSolution hN c v delta (w : ℂ) u) :
    u = 0 :=
  coupledResonance_eq_zero_of_re_ne_zero_im_nonneg hN c hv hdelta (by simpa using hw)
    (by simp) hsol


end Papers.arxiv_2507_02096
