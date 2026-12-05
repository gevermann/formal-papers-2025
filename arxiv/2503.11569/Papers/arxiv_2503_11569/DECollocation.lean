module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.DERegularity
public import Papers.arxiv_2503_11569.DiscreteOps
public import Papers.arxiv_2503_11569.SincApproxErrors
public import Papers.arxiv_2503_11569.SincQuadIndefErrors

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Double-Exponential Sinc-Collocation Method and Convergence Analysis

This module formalizes the complete convergence analysis of the double-exponential (DE)
Sinc-collocation method for second-kind Volterra–Fredholm integral equations from Sections 4.2,
6.5, 6.6, and 6.7 of Okayama (`arXiv:2503.11569v3`) under standard Lean axioms, lifted faithfully
to the DE Riemann surface `StripClosure d` ($\psi^{\mathrm{DE}}(\mathscr{D}_d)$) without
introducing any inverse of `Sinc.deTransform` on the complex strip.

## Main declarations

* `Papers.arxiv_2503_11569.deStepSize_tendsto_zero`: vanishing of `deStepSize d α N` as
  $N \to \infty$.
* `Papers.arxiv_2503_11569.norm_complexIndefBasis_le_openStrip_de`: uniform strip bound on
  `Sinc.complexIndefBasis j h` over `Quadrature.openStrip d`.
* `Papers.arxiv_2503_11569.opNorm_volterra_sub_de_comp_volterraDE_le`,
  `Papers.arxiv_2503_11569.opNorm_volterra_sub_de_comp_fredholmDE_le`,
  `Papers.arxiv_2503_11569.opNorm_fredholm_sub_de_comp_volterraDE_le`,
  `Papers.arxiv_2503_11569.opNorm_fredholm_sub_de_comp_fredholmDE_le`, and
  `Papers.arxiv_2503_11569.deNystrom_operator_norm_tendsto`: all four operator-norm
  convergence terms and total perturbation decay.
* `Papers.arxiv_2503_11569.deNystrom_error_le`: asymptotic unique solvability and error bound
  for the DE-Nyström equation.
* `Papers.arxiv_2503_11569.deCollocation_system_equiv` and
  `Papers.arxiv_2503_11569.deNystrom_collocation_equiv`: equivalences among the DE-Nyström
  equation, the projected DE-collocation equation, and the linear system.
* `Papers.arxiv_2503_11569.deSincCollocation_convergence`: main DE-Sinc collocation
  invertibility and double-exponential convergence theorem.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Lemma 6.12 (`\label{lem:operator-norm-converge-DE}`, Section 6.6, lines 1770–1868):
  `opNorm_volterra_sub_de_comp_volterraDE_le`, `opNorm_volterra_sub_de_comp_fredholmDE_le`,
  `opNorm_fredholm_sub_de_comp_volterraDE_le`, `opNorm_fredholm_sub_de_comp_fredholmDE_le`,
  `deNystrom_operator_norm_tendsto`.
* Theorem 6.13 (`\label{thm:error-DE-Nystroem}`, Section 6.6, lines 1873–1934):
  `deNystrom_error_le`.
* Propositions 6.14 and 6.15 (`\label{prop:DE-collocation-system}`, Section 6.7, lines 1943–1965):
  `deCollocation_system_equiv`, `deNystrom_collocation_equiv`.
* Theorem 4.2 (`\label{thm:DE-Sinc-collocation}`, Section 4.2, lines 1065–1088):
  `deSincCollocation_convergence`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 4.2 (line 1079), the display for
$\mathcal{K}_N^{\mathrm{DE}}$ prints `k_1` where `k_2` is intended; as in `DiscreteOps.lean`,
all DE Fredholm operators and proofs here consistently use `k_2`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2503_11569

/-! ### 1. Step-Size Asymptotics, Strip Bounds, and Pullback Error Helpers -/

private noncomputable abbrev dePulledIndef {a b : ℝ} (hab : a < b) (j : ℤ) {h : ℝ} (hh : 0 < h) :
    C(Set.Icc a b, ℂ) :=
  Sinc.pulledIndefSincC ℂ hab (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)
    (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
    (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) j hh

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    calc Real.log y = Real.log (Real.sqrt y ^ 2) := by rw [Real.sq_sqrt hy.le]
      _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
  linarith

private lemma eventually_deStepSize_valid {d α : ℝ} (hd0 : 0 < d) (hα0 : 0 < α) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 1 < 2 * d * N / α := by
  refine (eventually_ge_atTop 1).and ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (α / (2 * d))
  refine eventually_atTop.mpr ⟨M, fun N hN ↦ ?_⟩
  have hN' : α / (2 * d) < (N : ℝ) := hM.trans_le (by exact_mod_cast hN)
  rw [one_lt_div hα0]; rw [div_lt_iff₀ (by positivity)] at hN'; linarith

/-- The double-exponential step size `deStepSize d α N = log(2 d N / α) / N` tends to `0` as
`N → ∞` for any `d > 0` and `α > 0`. -/
theorem deStepSize_tendsto_zero {d α : ℝ} (hd0 : 0 < d) (hα0 : 0 < α) :
    Tendsto (fun N : ℕ ↦ deStepSize d α N) atTop (𝓝 0) := by
  have hdom : Tendsto (fun N : ℕ ↦ (2 * Real.sqrt (2 * d / α)) / Real.sqrt N) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
        (le_max_left b 0).trans <| by
          rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt hx⟩).comp
        tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsqrt
  have hN_ev := eventually_deStepSize_valid hd0 hα0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (hN_ev.mono fun N ⟨hN, hlog⟩ ↦ (deStepSize_pos hN hlog).le)
    (hN_ev.mono fun N ⟨hN, hlog⟩ ↦ ?_)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (2 * d * N / α) = Real.sqrt (2 * d / α) * Real.sqrt N := by
    rw [show 2 * d * N / α = (2 * d / α) * N by ring, Real.sqrt_mul (by positivity)]
  rw [deStepSize_def]
  calc Real.log (2 * d * N / α) / N
      ≤ (2 * Real.sqrt (2 * d * N / α)) / N :=
        div_le_div_of_nonneg_right (log_le_two_sqrt (by positivity)) hNpos.le
    _ = (2 * Real.sqrt (2 * d / α)) / Real.sqrt N := by
        rw [hsq]
        have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
        field_simp [(Real.sqrt_pos.mpr hNpos).ne', hNpos.ne']; linarith [hsqN]

private lemma log_mul_deStepSize_le {d α : ℝ} (hd0 : 0 < d) (hα0 : 0 < α) {N : ℕ}
    (hN : 1 ≤ N) (hlog : 1 < 2 * d * N / α) :
    Real.log ((N : ℝ) + 1) * deStepSize d α N ≤ 4 * Real.sqrt 2 * Real.sqrt (2 * d / α) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt 2 * Real.sqrt N := by
    calc Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := log_le_two_sqrt (by positivity)
      _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
      _ = 2 * Real.sqrt 2 * Real.sqrt N := by rw [Real.sqrt_mul zero_le_two]; ring
  have h2 : Real.log (2 * d * N / α) ≤ 2 * Real.sqrt (2 * d / α) * Real.sqrt N := by
    calc Real.log (2 * d * N / α)
        ≤ 2 * Real.sqrt (2 * d * N / α) := log_le_two_sqrt (by positivity)
      _ = 2 * Real.sqrt (2 * d / α) * Real.sqrt N := by
        rw [show 2 * d * N / α = (2 * d / α) * N by ring, Real.sqrt_mul (by positivity)]; ring
  rw [deStepSize_def]
  have hmul := mul_le_mul h1 h2 (Real.log_pos hlog).le (by positivity)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  calc Real.log ((N : ℝ) + 1) * (Real.log (2 * d * N / α) / N)
      = (Real.log ((N : ℝ) + 1) * Real.log (2 * d * N / α)) / N := by ring
    _ ≤ ((2 * Real.sqrt 2 * Real.sqrt N) * (2 * Real.sqrt (2 * d / α) * Real.sqrt N)) / N :=
        div_le_div_of_nonneg_right hmul hNpos.le
    _ = 4 * Real.sqrt 2 * Real.sqrt (2 * d / α) := by
        have hrew : (2 * Real.sqrt 2 * Real.sqrt N) * (2 * Real.sqrt (2 * d / α) * Real.sqrt N) =
            (4 * Real.sqrt 2 * Real.sqrt (2 * d / α)) * (Real.sqrt N * Real.sqrt N) := by ring
        rw [hrew, hsq, mul_div_cancel_right₀ _ hNpos.ne']

private lemma sinh_mul_exp_neg_le_half (u : ℝ) : Real.sinh u * Real.exp (-u) ≤ 1 / 2 := by
  have h : Real.sinh u * Real.exp (-u) = (1 - Real.exp (-2 * u)) / 2 := by
    rw [Real.sinh_eq, div_mul_eq_mul_div, sub_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring_nf; rw [Real.exp_zero]
  linarith [Real.exp_pos (-2 * u)]

private lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  have h2 := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u] : u ≤ Real.exp u)
    (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  exact (le_div_iff₀ hu).mpr (by rwa [mul_comm])

private lemma id_le_sinh_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh x - 1) x := fun x ↦
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
    fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
  simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu

private lemma sinh_div_mono {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (h : u₁ ≤ u₂) :
    Real.sinh u₁ / u₁ ≤ Real.sinh u₂ / u₂ := by
  have hnum : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := fun u hu ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t)
        (x * Real.sinh x) x := fun x ↦ by
      have h' := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      convert h' using 1; ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [(hd x).deriv]; exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
    simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ Real.sinh t / t)
      ((Real.cosh x * x - Real.sinh x) / x ^ 2) x := fun x hx ↦ by
    have h' := (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) (ne_of_gt hx)
    convert h' using 1; ring
  have hm := monotoneOn_of_deriv_nonneg (f := fun t : ℝ ↦ Real.sinh t / t) (convex_Ioi (0 : ℝ))
    (Real.continuous_sinh.continuousOn.div continuousOn_id fun _ hx ↦ ne_of_gt hx)
    (fun x hx ↦ (hd x (by simpa [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hx0 : 0 < x := by simpa [interior_Ioi] using hx
      rw [(hd x hx0).deriv]; exact div_nonneg (by linarith [hnum x hx0.le]) (sq_nonneg x)
  exact hm hu₁ (hu₁.trans_le h) h

/-- Uniform complex-strip upper bound for the indefinite Sinc basis function
`Sinc.complexIndefBasis j h` across `ζ ∈ Quadrature.openStrip d`. -/
theorem norm_complexIndefBasis_le_openStrip_de {d h : ℝ} (hd0 : 0 < d) (hh : 0 < h)
    (j : ℤ) {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    ‖Sinc.complexIndefBasis j h ζ‖ ≤
      (5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h) := by
  have hrhs_eq : (5 * h / Real.pi) * (Real.sinh (Real.pi * d / h) / (Real.pi * d / h)) =
      (5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h) := by
    field_simp [Real.pi_ne_zero, hd0.ne', hh.ne']
  rw [← hrhs_eq]
  by_cases him : ζ.im = 0
  · have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hζ_eq, Sinc.complexIndefBasis_ofReal, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (11 / 10 : ℝ) * h ≤ (5 * h / Real.pi) * 1 := by
      rw [mul_one, show 5 * h / Real.pi = (5 / Real.pi) * h by ring]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    have h2 : (1 : ℝ) ≤ Real.sinh (Real.pi * d / h) / (Real.pi * d / h) :=
      (one_le_div (by positivity)).mpr (id_le_sinh_nonneg (by positivity))
    exact (Sinc.abs_indefBasis_le hh.le j ζ.re).trans
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · rw [(Complex.re_add_im ζ).symm]
    refine (Sinc.norm_complexIndefBasis_add_mul_I_le hh him j ζ.re).trans ?_
    have hlt : |ζ.im| < d := Quadrature.mem_openStrip_iff.mp hζ
    exact mul_le_mul_of_nonneg_left
      (sinh_div_mono (div_pos (mul_pos Real.pi_pos (abs_pos.mpr him)) hh)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt.le Real.pi_pos.le) hh.le))
      (by positivity)

private lemma deDeriv_le_alpha {a b α : ℝ} (hab : a < b) (hα1 : α ≤ 1) (x : ℝ) :
    Sinc.deDeriv a b x ≤
      Real.pi * (b - a) * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hps : 0 ≤ Real.pi * |Real.sinh x| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  exact (Sinc.deDeriv_le hab x).trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma exists_norm_deComplexDeriv_le_alpha {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ C_d > 0, ∀ {a b α : ℝ}, a < b → α ≤ 1 → ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d →
      ‖Sinc.deComplexDeriv a b ζ‖ ≤ Real.pi * C_d ^ 2 * (b - a) * Real.cosh ζ.re *
        Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|) := by
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  refine ⟨C_d, hCd, fun {a b α} hab hα1 {ζ} hζ ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hps : 0 ≤ Real.pi * Real.cos d * |Real.sinh ζ.re| := by positivity
  exact (hdec hab (Quadrature.openStrip_subset_closedStrip d hζ)).2.2.2.2.trans <|
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma differentiableOn_deComplexDeriv (a b : ℝ) {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    DifferentiableOn ℂ (Sinc.deComplexDeriv a b) (Quadrature.openStrip d) := by
  rw [funext (Sinc.deComplexDeriv_def a b)]
  refine DifferentiableOn.div
    ((differentiableOn_const _).mul Complex.differentiable_cosh.differentiableOn)
    ((by fun_prop : Differentiable ℂ fun ζ ↦
      (4 : ℂ) * Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) ^ 2).differentiableOn)
    fun ζ hζ ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2
      (Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hζ)))

private lemma de_pullback_of_continuous_bdd {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {F : ℝ → ℂ} (hF_cont : ContinuousOn F (Set.Ioo a b))
    (hF_bd : ∀ s ∈ Set.Ioo a b, ‖F s‖ ≤ M) :
    (∫ s in a..b, F s) = ∫ x : ℝ, F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ) ∧
      ∀ t ∈ Set.Ioo a b, (∫ s in a..t, F s) =
        ∫ x in Set.Iic (Sinc.deInv a b t), F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ) := by
  let f : ℂ → ℂ := fun z ↦ F z.re
  have hf_int : IntervalIntegrable (fun s : ℝ ↦ f (s : ℂ)) volume a b :=
    intervalIntegrable_of_endpoint_rpow hab zero_lt_one hM hF_cont fun s hs ↦ by
      simpa [f] using hF_bd s hs
  have hpull_cont : Continuous (fun x : ℝ ↦ F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ)) :=
    (hF_cont.comp_continuous (Sinc.continuous_deReal a b) (Sinc.deReal_mem_Ioo hab)).mul
      (Complex.continuous_ofReal.comp (continuous_deDeriv a b))
  have hpull_int : Integrable (fun x : ℝ ↦ f (Sinc.deReal a b x : ℂ) * (Sinc.deDeriv a b x : ℂ)) :=
    ((Sinc.integrable_deDeriv hab).const_mul M).mono' hpull_cont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [show f (Sinc.deReal a b x : ℂ) = F (Sinc.deReal a b x) from rfl, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (Sinc.deDeriv_pos hab x).le]
        exact mul_le_mul_of_nonneg_right (hF_bd _ (Sinc.deReal_mem_Ioo hab x))
          (Sinc.deDeriv_pos hab x).le)
  simpa [f] using pullback_intervalIntegrals_eq hab (Sinc.hasDerivAt_deReal a b)
    (continuous_deDeriv a b) (Sinc.deReal_mem_Ioo hab) (fun _ ht ↦ Sinc.deReal_deInv hab ht)
    (Sinc.tendsto_deReal_atBot a b) (Sinc.tendsto_deReal_atTop a b) hF_cont hf_int hpull_int

private lemma de_quad_error_of_envelope {α d : ℝ} (hα0 : 0 < α) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b M K K₀ : ℝ} {F : ℝ → ℂ} {Φ : ℂ → ℂ},
      a < b → 0 ≤ M → 0 ≤ K → 0 ≤ K₀ →
      ContinuousOn F (Set.Ioo a b) → (∀ s ∈ Set.Ioo a b, ‖F s‖ ≤ M) →
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) →
      (∀ x : ℝ, Φ (x : ℂ) = F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ)) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) →
      (∀ x : ℝ, ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
        ‖(∫ s in a..b, F s) -
            (deStepSize d α N : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              F (Sinc.deReal a b (j * deStepSize d α N)) *
                (Sinc.deDeriv a b (j * deStepSize d α N) : ℂ)‖ ≤
          (K + K₀) * C * Real.exp (-2 * Real.pi * d / deStepSize d α N) := by
  obtain ⟨C, hC, hquad⟩ := deQuadrature_error_of_strip_envelope hα0 hd0 hdπ
  refine ⟨C, hC, fun {a b M K K₀ F Φ} hab hM hK hK₀ hF_cont hF_bd hΦ_diff hΦ_real
      hstrip hreal N hN hlog ↦ ?_⟩
  set h := deStepSize d α N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  rw [(de_pullback_of_continuous_bdd hab hM hF_cont hF_bd).1]
  have h1 := hquad hK hK₀ hΦ_diff hstrip hreal N hN hlog
  have hsum : ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ ((j : ℂ) * (h : ℂ)) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F (Sinc.deReal a b ((j : ℝ) * h)) * (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, hΦ_real]
  have hexp : -2 * Real.pi * d * N / Real.log (2 * d * N / α) = -2 * Real.pi * d / h := by
    dsimp [h]; rw [deStepSize_def]; field_simp [hNpos.ne', hlog_pos.ne']
  change ‖(∫ x : ℝ, Φ x) - (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h)‖ ≤ _ at h1
  rwa [show (fun x : ℝ ↦ Φ (x : ℂ)) = fun x : ℝ ↦
      F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ) from funext hΦ_real, hsum, hexp] at h1

private lemma de_indef_error_of_envelope_all_t {α d : ℝ} (hα0 : 0 < α) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ C > 0, ∀ {a b M K K₀ : ℝ} {F : ℝ → ℂ} {Φ : ℂ → ℂ} (hab : a < b),
      0 ≤ M → 0 ≤ K → 0 ≤ K₀ →
      ContinuousOn F (Set.Ioo a b) → (∀ s ∈ Set.Ioo a b, ‖F s‖ ≤ M) →
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) →
      (∀ x : ℝ, Φ (x : ℂ) = F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ)) →
      (∀ ζ ∈ Quadrature.openStrip d,
        ‖Φ ζ‖ ≤ K * Real.cosh ζ.re * Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) →
      (∀ x : ℝ, ‖Φ x‖ ≤ K₀ * Real.cosh x * Real.exp (-Real.pi * α * |Real.sinh x|)) →
      ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α → ∀ hh : 0 < deStepSize d α N, ∀ t : Set.Icc a b,
        ‖(∫ s in a..(t : ℝ), F s) -
            ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
              F (Sinc.deReal a b (j * deStepSize d α N)) *
                (Sinc.deDeriv a b (j * deStepSize d α N) : ℂ) *
                dePulledIndef hab j hh t‖ ≤
          (K + K₀) * C * deStepSize d α N * Real.exp (-Real.pi * d / deStepSize d α N) := by
  obtain ⟨C_q, hCq, hquad⟩ := de_quad_error_of_envelope hα0 hd0 hdπ
  obtain ⟨C_i, hCi, hind⟩ := deIndef_error_of_strip_envelope hα0 hd0 hdπ
  set C_tot : ℝ := max (C_q / (Real.pi * d)) C_i
  refine ⟨C_tot, lt_of_lt_of_le hCi (le_max_right _ _), fun {a b M K K₀ F Φ} hab hM hK hK₀ hF_cont
      hF_bd hΦ_diff hΦ_real hstrip hreal N hN hlog hh ⟨t, ht⟩ ↦ ?_⟩
  set h := deStepSize d α N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · simpa [dePulledIndef, Sinc.pulledIndefSincC_apply_left] using (by positivity :
      0 ≤ (K + K₀) * C_tot * h * Real.exp (-Real.pi * d / h))
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · have hp_val : ∀ j : ℤ, dePulledIndef hab j hh ⟨t, ht⟩ = (h : ℂ) := fun j ↦ by
      rw [show (⟨t, ht⟩ : Set.Icc a b) = ⟨b, hab.le, le_rfl⟩ from Subtype.ext htb_eq]
      exact Sinc.pulledIndefSincC_apply_right ..
    simp_rw [hp_val]; rw [htb_eq, show ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F (Sinc.deReal a b (j * h)) * (Sinc.deDeriv a b (j * h) : ℂ) * (h : ℂ) =
      (h : ℂ) * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F (Sinc.deReal a b (j * h)) * (Sinc.deDeriv a b (j * h) : ℂ) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    set u : ℝ := Real.pi * d / h
    have hexp_split : Real.exp (-2 * Real.pi * d / h) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    have hq := hquad hab hM hK hK₀ hF_cont hF_bd hΦ_diff hΦ_real hstrip hreal N hN hlog
    rw [hexp_split] at hq
    refine hq.trans ?_
    calc (K + K₀) * C_q * (Real.exp (-u) * Real.exp (-u))
        ≤ (K + K₀) * C_q * ((1 / u) * Real.exp (-u)) := by
          gcongr; exact exp_neg_le_inv (by positivity)
      _ = (K + K₀) * (C_q / (Real.pi * d)) * h * Real.exp (-Real.pi * d / h) := by
          dsimp [u]; rw [show -(Real.pi * d / h) = -Real.pi * d / h by ring]
          field_simp [Real.pi_ne_zero, hd0.ne', hh.ne']
      _ ≤ (K + K₀) * C_tot * h * Real.exp (-Real.pi * d / h) := by
          have : C_q / (Real.pi * d) ≤ C_tot := le_max_left _ _; gcongr
  · rw [(de_pullback_of_continuous_bdd hab hM hF_cont hF_bd).2 t ⟨hta, htb⟩]
    rw [show ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        F (Sinc.deReal a b (j * h)) * (Sinc.deDeriv a b (j * h) : ℂ) *
          dePulledIndef hab j hh ⟨t, ht⟩ =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        Φ ((j : ℂ) * (h : ℂ)) * (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ) from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [dePulledIndef, Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ ⟨hta, htb⟩,
          show (j : ℂ) * (h : ℂ) = (((j : ℝ) * h : ℝ) : ℂ) by push_cast; rfl, hΦ_real]; rfl]
    have h1 := hind hK hK₀ hΦ_diff hstrip hreal N hN hlog (Sinc.deInv a b t)
    have hexp : -Real.pi * d * N / Real.log (2 * d * N / α) = -Real.pi * d / h := by
      dsimp [h]; rw [deStepSize_def]; field_simp [hNpos.ne', hlog_pos.ne']
    change ‖(∫ u in Set.Iic (Sinc.deInv a b t), Φ u) -
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, Φ (j * h) * (Sinc.indefBasis j h (Sinc.deInv a b t) : ℂ)‖ ≤
        _ at h1
    rw [show (fun x : ℝ ↦ Φ (x : ℂ)) = fun x : ℝ ↦
      F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ) from funext hΦ_real,
      ← deStepSize_def d α N, hexp] at h1
    exact h1.trans (by have : C_i ≤ C_tot := le_max_right _ _; gcongr)

/-! ### 2. Operator-Norm Convergence of the Four DE-Nyström Perturbation Terms -/

private lemma deDeriv_step_sum_uniform {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hd0 : 0 < d)
    {N : ℕ} (hN : 1 ≤ N) (hlog : 1 < 2 * d * N / α) :
    deStepSize d α N * ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      Sinc.deDeriv a b ((j : ℝ) * deStepSize d α N) ≤
      (b - a) + Real.pi * (2 * d / α) * (b - a) / 4 := by
  have hh := deStepSize_pos hN hlog
  have hh_le := (deTailExp_le hα0 hd0 hN hlog).1
  have hba : 0 < b - a := sub_pos.mpr hab
  refine (Sinc.deDeriv_step_sum_le hab hh N).trans ?_
  have : Real.pi * deStepSize d α N * (b - a) / 4 ≤ Real.pi * (2 * d / α) * (b - a) / 4 := by gcongr
  linarith

private lemma opNorm_comp_volterraDE_le_of_basis {a b : ℝ} (hab : a < b) {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (L : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ))
    {E : ℝ} (hE : 0 ≤ E)
    (hbasis : ∀ i : Finset.Icc (-(N : ℤ)) N, ∃ G : C(Set.Icc a b, ℂ),
      (∀ s : Set.Icc a b, G s = k (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h)) *
        dePulledIndef hab (i : ℤ) hh s) ∧ ‖L G‖ ≤ E) :
    ‖L.comp (volterraDECLM hab k hk N hh)‖ ≤
      (∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h)) * E := by
  choose G hG_eq hG_bd using hbasis
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h) :=
    Finset.sum_nonneg fun _ _ ↦ (Sinc.deDeriv_pos hab _).le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum_nn hE) fun f ↦ ?_
  have hVN : volterraDECLM hab k hk N hh f = ∑ i : Finset.Icc (-(N : ℤ)) N,
      (f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i) *
        (Sinc.deDeriv a b ((i : ℤ) * h) : ℂ)) • G i := by
    ext s; simp only [volterraDECLM_apply, discreteVolterraCLM_def, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, hG_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ContinuousLinearMap.comp_apply, hVN, map_sum]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun i : Finset.Icc (-(N : ℤ)) N ↦
      Sinc.deDeriv a b ((i : ℝ) * h) * (E * ‖f‖)) fun i _ ↦ ?_).trans_eq ?_
  · rw [map_smul, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Sinc.deDeriv_pos hab _).le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _)
      (Sinc.deDeriv_pos hab _).le) (hG_bd i) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (Sinc.deDeriv_pos hab _).le)).trans_eq (by ring)
  · rw [← Finset.sum_mul, Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
      (fun i : ℤ ↦ Sinc.deDeriv a b ((i : ℝ) * h))]; ring

private lemma opNorm_comp_fredholmDE_le_of_basis {a b : ℝ} (hab : a < b) {k : ℂ → ℂ → ℂ}
    (hk : ContinuousOn (Function.uncurry k)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (L : C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ))
    {E : ℝ} (hE : 0 ≤ E)
    (hbasis : ∀ i : Finset.Icc (-(N : ℤ)) N, ∃ G : C(Set.Icc a b, ℂ),
      (∀ s : Set.Icc a b, G s = k (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h))) ∧ ‖L G‖ ≤ E) :
    ‖L.comp (fredholmDECLM hab k hk N h)‖ ≤
      (h * ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h)) * E := by
  choose G hG_eq hG_bd using hbasis
  have hsum_nn : 0 ≤ h * ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h) :=
    mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ (Sinc.deDeriv_pos hab _).le)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum_nn hE) fun f ↦ ?_
  have hKN : fredholmDECLM hab k hk N h f = ∑ i : Finset.Icc (-(N : ℤ)) N,
      ((h : ℂ) * f (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i) *
        (Sinc.deDeriv a b ((i : ℤ) * h) : ℂ)) • G i := by
    ext s; simp only [fredholmDECLM_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, hG_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [ContinuousLinearMap.comp_apply, hKN, map_sum]
  refine (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum (g := fun i : Finset.Icc (-(N : ℤ)) N ↦
      Sinc.deDeriv a b ((i : ℝ) * h) * (h * E * ‖f‖)) fun i _ ↦ ?_).trans_eq ?_
  · rw [map_smul, norm_smul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (Sinc.deDeriv_pos hab _).le]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm f _) hh.le) (Sinc.deDeriv_pos hab _).le)
      (hG_bd i) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (Sinc.deDeriv_pos hab _).le)).trans_eq
      (by ring)
  · rw [← Finset.sum_mul, Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
      (fun i : ℤ ↦ Sinc.deDeriv a b ((i : ℝ) * h))]; ring

private lemma restrictDEKernel_deReal_right {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    (k : StripClosure d → StripClosure d → ℂ) (t : Set.Icc a b) (x : ℝ) :
    restrictDEKernel a b d hab hd0 k (t : ℝ) (Sinc.deReal a b x) =
      stripEval (fun q ↦ k (deRealEmbed a b d hab hd0 t) q) (x : ℂ) := by
  have hx := Sinc.deReal_mem_Ioo hab x
  have hmem : (x : ℂ) ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hd0
  rw [restrictDEKernel_eq hab hd0 k t ⟨Sinc.deReal a b x, hx.1.le, hx.2.le⟩,
    deRealEmbed_Ioo a b d hab hd0 hx, Sinc.deInv_deReal hab, stripEval_of_mem _ hmem]

private lemma restrictDEKernel_deReal_left {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    (k : StripClosure d → StripClosure d → ℂ) (x : ℝ) (w : Set.Icc a b) :
    restrictDEKernel a b d hab hd0 k (Sinc.deReal a b x) (w : ℝ) =
      stripEval (fun p ↦ k p (deRealEmbed a b d hab hd0 w)) (x : ℂ) := by
  have hx := Sinc.deReal_mem_Ioo hab x
  have hmem : (x : ℂ) ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hd0
  rw [restrictDEKernel_eq hab hd0 k ⟨Sinc.deReal a b x, hx.1.le, hx.2.le⟩ w,
    deRealEmbed_Ioo a b d hab hd0 hx, Sinc.deInv_deReal hab, stripEval_of_mem _ hmem]

private lemma de_pullback_kernel_diff {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    {kA kB : StripClosure d → StripClosure d → ℂ}
    (hkA : IsUniformDEKernelHC d kA) (hkB : IsUniformDEKernelHC d kB)
    {t : Set.Icc a b} {w : ℝ} (hw : w ∈ Set.Icc a b) :
    DifferentiableOn ℂ
      (fun ζ ↦ stripEval (fun q ↦ kA (deRealEmbed a b d hab hd0.le t) q) ζ *
        stripEval (fun p ↦ kB p (deRealEmbed a b d hab hd0.le ⟨w, hw⟩)) ζ)
      (Quadrature.openStrip d) :=
  (hkA.isMemStripHC_right _).differentiableOn.mul (hkB.isMemStripHC_left _).differentiableOn

private lemma continuousMap_kernel_left {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k)
    {w : ℝ} (hw : w ∈ Set.Icc a b) :
    Continuous (fun s : Set.Icc a b ↦
      restrictDEKernel a b d hab hd0 k (s : ℝ) (w : ℂ)) := by
  have h_eq : (fun s : Set.Icc a b ↦ restrictDEKernel a b d hab hd0 k (s : ℝ) (w : ℂ)) =
      fun s ↦ k (deRealEmbed a b d hab hd0 s) (deRealEmbed a b d hab hd0 ⟨w, hw⟩) :=
    funext fun s ↦ by simpa using restrictDEKernel_eq hab hd0 k s ⟨w, hw⟩
  rw [h_eq]
  exact (hk.isMemStripHC_left _).continuous.comp (continuous_deRealEmbed hab hd0)

private lemma de_env_kernel_prod_indef {a b α d KA KB C_d h : ℝ} (hab : a < b) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) (hKA0 : 0 ≤ KA) (hKB0 : 0 ≤ KB) (hh : 0 < h)
    {kA kB : StripClosure d → StripClosure d → ℂ}
    (hkA : IsUniformDEKernelHC d kA) (hkB : IsUniformDEKernelHC d kB)
    (hKA : ∀ p q : StripClosure d, ‖kA p q‖ ≤ KA)
    (hKB : ∀ p q : StripClosure d, ‖kB p q‖ ≤ KB)
    (hdec : ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d → ‖Sinc.deComplexDeriv a b ζ‖ ≤
      Real.pi * C_d ^ 2 * (b - a) * Real.cosh ζ.re *
        Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|))
    (i : ℤ) (t : Set.Icc a b) :
    let w := Sinc.deReal a b ((i : ℝ) * h)
    let hw : w ∈ Set.Icc a b := ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩
    let kA_r := restrictDEKernel a b d hab hd0.le kA
    let kB_r := restrictDEKernel a b d hab hd0.le kB
    let Gi : C(Set.Icc a b, ℂ) := ⟨fun s ↦ kB_r (s : ℝ) w * dePulledIndef hab i hh s,
      (continuousMap_kernel_left hab hd0.le hkB hw).mul (dePulledIndef hab i hh).continuous⟩
    let F : ℝ → ℂ := fun s ↦ kA_r (t : ℝ) s * Gi (Set.projIcc a b hab.le s)
    let Φ : ℂ → ℂ := fun ζ ↦
      stripEval (fun q ↦ kA (deRealEmbed a b d hab hd0.le t) q) ζ *
        stripEval (fun p ↦ kB p (deRealEmbed a b d hab hd0.le ⟨w, hw⟩)) ζ *
        Sinc.complexIndefBasis i h ζ * Sinc.deComplexDeriv a b ζ
    ContinuousOn F (Set.Ioo a b) ∧ (∀ s ∈ Set.Ioo a b, ‖F s‖ ≤ KA * KB * ((11 / 10) * h)) ∧
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) ∧
      (∀ x : ℝ, Φ x = F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ)) ∧
      (∀ ζ ∈ Quadrature.openStrip d, ‖Φ ζ‖ ≤
        (KA * KB * ((5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h)) *
          (Real.pi * C_d ^ 2 * (b - a))) * Real.cosh ζ.re *
          Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) ∧
      (∀ x : ℝ, ‖Φ x‖ ≤ (KA * KB * ((11 / 10) * h) * (Real.pi * (b - a))) * Real.cosh x *
        Real.exp (-Real.pi * α * |Real.sinh x|)) := by
  intro w hw kA_r kB_r Gi F Φ
  have hsinh0 : 0 ≤ Real.sinh (Real.pi * d / h) := Real.sinh_nonneg_iff.mpr (by positivity)
  refine ⟨?_, fun s hs ↦ ?_, ?_, fun x ↦ ?_, fun ζ hζ ↦ ?_, fun x ↦ ?_⟩
  · have hA_cont : ContinuousOn (fun s : ℝ ↦ kA_r (t : ℝ) s) (Set.Icc a b) := by
      have hk_prod := hkA.continuousOn_restrictDEKernel hab hd0.le
      exact hk_prod.comp (continuous_const.prodMk Complex.continuous_ofReal).continuousOn
        fun s hs ↦ ⟨⟨(t : ℝ), t.2, rfl⟩, ⟨s, hs, rfl⟩⟩
    exact (hA_cont.mul (Gi.continuous.comp continuous_projIcc).continuousOn).mono
      Set.Ioo_subset_Icc_self
  · have hsIcc := Set.Ioo_subset_Icc_self hs
    dsimp [F, Gi]; rw [Set.projIcc_of_mem hab.le hsIcc, norm_mul, norm_mul]
    have hJ := (ContinuousMap.norm_coe_le_norm (dePulledIndef hab i hh) ⟨s, hsIcc⟩).trans
      (Sinc.norm_pulledIndefSincC_le ℂ hab _ _ _ _ _ _ i hh)
    have hA_le : ‖kA_r (t : ℝ) (s : ℂ)‖ ≤ KA := by
      dsimp only [kA_r]; rw [restrictDEKernel_eq hab hd0.le kA t ⟨s, hsIcc⟩]; exact hKA _ _
    have hB_le : ‖kB_r (s : ℝ) (w : ℂ)‖ ≤ KB := by
      dsimp only [kB_r]; rw [restrictDEKernel_eq hab hd0.le kB ⟨s, hsIcc⟩ ⟨w, hw⟩]; exact hKB _ _
    exact (mul_le_mul hA_le (mul_le_mul hB_le hJ (norm_nonneg _) hKB0)
      (by positivity) hKA0).trans_eq (by ring)
  · exact ((de_pullback_kernel_diff hab hd0 hkA hkB hw).mul
      (Sinc.differentiable_complexIndefBasis i h).differentiableOn).mul
      (differentiableOn_deComplexDeriv a b hd0 hdπ)
  · have hx := Sinc.deReal_mem_Ioo hab x
    dsimp [Φ, F, Gi, dePulledIndef, kA_r, kB_r]
    rw [Set.projIcc_of_mem hab.le ⟨hx.1.le, hx.2.le⟩,
      ← restrictDEKernel_deReal_right hab hd0.le kA t x,
      ← restrictDEKernel_deReal_left hab hd0.le kB x ⟨w, hw⟩,
      Sinc.deComplexDeriv_ofReal, Sinc.complexIndefBasis_ofReal,
      Sinc.pulledIndefSincC_apply_Ioo _ _ _ _ _ _ _ _ _ _ hx, Sinc.deInv_deReal hab]
    simp only [mul_assoc]; rfl
  · have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
    dsimp [Φ]; simp only [norm_mul, stripEval_of_mem _ hζ_cl]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (hKA _ _) (hKB _ _) (norm_nonneg _) hKA0)
      (norm_complexIndefBasis_le_openStrip_de hd0 hh i hζ) (norm_nonneg _) (by positivity))
      (hdec hζ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hx_cl : (x : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal, Sinc.complexIndefBasis_ofReal]
    simp only [norm_mul, stripEval_of_mem _ hx_cl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Sinc.deDeriv_pos hab x)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (hKA _ _) (hKB _ _) (norm_nonneg _) hKA0)
      (Sinc.abs_indefBasis_le hh.le i x) (abs_nonneg _) (by positivity))
      (deDeriv_le_alpha hab hα1 x) (Sinc.deDeriv_pos hab x).le (by positivity)).trans_eq (by ring)

private lemma de_env_kernel_prod {a b α d KA KB C_d : ℝ} (hab : a < b) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) (hKA0 : 0 ≤ KA) (hKB0 : 0 ≤ KB)
    {kA kB : StripClosure d → StripClosure d → ℂ}
    (hkA : IsUniformDEKernelHC d kA) (hkB : IsUniformDEKernelHC d kB)
    (hKA : ∀ p q : StripClosure d, ‖kA p q‖ ≤ KA)
    (hKB : ∀ p q : StripClosure d, ‖kB p q‖ ≤ KB)
    (hdec : ∀ {ζ : ℂ}, ζ ∈ Quadrature.openStrip d → ‖Sinc.deComplexDeriv a b ζ‖ ≤
      Real.pi * C_d ^ 2 * (b - a) * Real.cosh ζ.re *
        Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|))
    {w : ℝ} (hw : w ∈ Set.Icc a b) (t : Set.Icc a b) :
    let kA_r := restrictDEKernel a b d hab hd0.le kA
    let kB_r := restrictDEKernel a b d hab hd0.le kB
    let F : ℝ → ℂ := fun s ↦ kA_r (t : ℝ) s * kB_r s (w : ℂ)
    let Φ : ℂ → ℂ := fun ζ ↦
      stripEval (fun q ↦ kA (deRealEmbed a b d hab hd0.le t) q) ζ *
        stripEval (fun p ↦ kB p (deRealEmbed a b d hab hd0.le ⟨w, hw⟩)) ζ *
        Sinc.deComplexDeriv a b ζ
    ContinuousOn F (Set.Ioo a b) ∧ (∀ s ∈ Set.Ioo a b, ‖F s‖ ≤ KA * KB) ∧
      DifferentiableOn ℂ Φ (Quadrature.openStrip d) ∧
      (∀ x : ℝ, Φ x = F (Sinc.deReal a b x) * (Sinc.deDeriv a b x : ℂ)) ∧
      (∀ ζ ∈ Quadrature.openStrip d, ‖Φ ζ‖ ≤ (KA * KB * (Real.pi * C_d ^ 2 * (b - a))) *
        Real.cosh ζ.re * Real.exp (-Real.pi * α * Real.cos d * |Real.sinh ζ.re|)) ∧
      (∀ x : ℝ, ‖Φ x‖ ≤ (KA * KB * (Real.pi * (b - a))) * Real.cosh x *
        Real.exp (-Real.pi * α * |Real.sinh x|)) := by
  intro kA_r kB_r F Φ
  refine ⟨?_, fun s hs ↦ ?_, ?_, fun x ↦ ?_, fun ζ hζ ↦ ?_, fun x ↦ ?_⟩
  · have hA_cont : ContinuousOn (fun s : ℝ ↦ kA_r (t : ℝ) s) (Set.Icc a b) :=
      (hkA.continuousOn_restrictDEKernel hab hd0.le).comp
        (continuous_const.prodMk Complex.continuous_ofReal).continuousOn
        fun s hs ↦ ⟨⟨(t : ℝ), t.2, rfl⟩, ⟨s, hs, rfl⟩⟩
    have hB_cont : ContinuousOn (fun s : ℝ ↦ kB_r s (w : ℂ)) (Set.Icc a b) :=
      (hkB.continuousOn_restrictDEKernel hab hd0.le).comp
        (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨⟨s, hs, rfl⟩, ⟨w, hw, rfl⟩⟩
    exact (hA_cont.mul hB_cont).mono Set.Ioo_subset_Icc_self
  · have hsIcc := Set.Ioo_subset_Icc_self hs
    dsimp [F, kA_r, kB_r]; rw [norm_mul,
      restrictDEKernel_eq hab hd0.le kA t ⟨s, hsIcc⟩,
      restrictDEKernel_eq hab hd0.le kB ⟨s, hsIcc⟩ ⟨w, hw⟩]
    exact mul_le_mul (hKA _ _) (hKB _ _) (norm_nonneg _) hKA0
  · exact (de_pullback_kernel_diff hab hd0 hkA hkB hw).mul
      (differentiableOn_deComplexDeriv a b hd0 hdπ)
  · dsimp [Φ, F]
    rw [← restrictDEKernel_deReal_right hab hd0.le kA t x,
      ← restrictDEKernel_deReal_left hab hd0.le kB x ⟨w, hw⟩, Sinc.deComplexDeriv_ofReal]
  · have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
    dsimp [Φ]; simp only [norm_mul, stripEval_of_mem _ hζ_cl]
    exact (mul_le_mul (mul_le_mul (hKA _ _) (hKB _ _) (norm_nonneg _) hKA0)
      (hdec hζ) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · have hx_cl : (x : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    dsimp [Φ]; rw [Sinc.deComplexDeriv_ofReal]
    simp only [norm_mul, stripEval_of_mem _ hx_cl, Complex.norm_real,
      Real.norm_of_nonneg (Sinc.deDeriv_pos hab x).le]
    exact (mul_le_mul (mul_le_mul (hKA _ _) (hKB _ _) (norm_nonneg _) hKA0)
      (deDeriv_le_alpha hab hα1 x) (Sinc.deDeriv_pos hab x).le (by positivity)).trans_eq (by ring)

/-- Operator-norm bound for
$(\mathcal{V} - \mathcal{V}_N^{\mathrm{DE}}) \mathcal{V}_N^{\mathrm{DE}}$
showing $O(h^2 + h)$ decay as $h = \log(2 d N / \alpha) / N \to 0$. -/
theorem opNorm_volterra_sub_de_comp_volterraDE_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ : StripClosure d → StripClosure d → ℂ} (hk₁ : IsUniformDEKernelHC d k₁) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ∀ hh : 0 < h,
        ‖(volterraOpIcc a b hab.le k₁' hk₁' - volterraDECLM hab k₁' hk₁' N hh).comp
            (volterraDECLM hab k₁' hk₁' N hh)‖ ≤ C * (h ^ 2 + h) := by
  intro k₁' hk₁'
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hd0
  obtain ⟨C_d, hCd, hdec⟩ := exists_norm_deComplexDeriv_le_alpha hd0 hdπ
  obtain ⟨C_ind, hCind, hind⟩ := de_indef_error_of_envelope_all_t hα0 hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  set S₁ : ℝ := (b - a) + Real.pi * (2 * d / α) * (b - a) / 4
  set A₁ : ℝ := K₁ * K₁ * (5 / (Real.pi ^ 2 * d)) * (Real.pi * C_d ^ 2 * (b - a)) / 2
  set A₂ : ℝ := K₁ * K₁ * (11 / 10) * (Real.pi * (b - a))
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  set C_tot : ℝ := S₁ * C_ind * max A₁ A₂ + 1
  refine ⟨C_tot, by dsimp [C_tot, S₁]; positivity, fun N hN hlog hh ↦ ?_⟩
  set h := deStepSize d α N
  have hsinh0 : 0 ≤ Real.sinh (Real.pi * d / h) := Real.sinh_nonneg_iff.mpr (by positivity)
  set K_s : ℝ := K₁ * K₁ * ((5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h)) *
    (Real.pi * C_d ^ 2 * (b - a))
  set K_r : ℝ := K₁ * K₁ * ((11 / 10) * h) * (Real.pi * (b - a))
  set E : ℝ := (K_s + K_r) * C_ind * h * Real.exp (-Real.pi * d / h)
  have hE0 : 0 ≤ E := by dsimp [E, K_s, K_r]; positivity
  have hbase := opNorm_comp_volterraDE_le_of_basis hab hk₁' N hh
    (volterraOpIcc a b hab.le k₁' hk₁' - volterraDECLM hab k₁' hk₁' N hh) hE0 fun i ↦ by
    have hi_icc : Sinc.deReal a b ((i : ℤ) * h) ∈ Set.Icc a b :=
      ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩
    let Gi : C(Set.Icc a b, ℂ) :=
      ⟨fun s ↦ k₁' (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h)) * dePulledIndef hab (i : ℤ) hh s,
        (continuousMap_kernel_left hab hd0.le hk₁ hi_icc).mul (dePulledIndef hab _ hh).continuous⟩
    refine ⟨Gi, fun _ ↦ rfl, (ContinuousMap.norm_le _ hE0).mpr fun t ↦ ?_⟩
    obtain ⟨hFc, hFb, hΦd, hΦr, hΦs, hΦx⟩ := de_env_kernel_prod_indef hab hα1 hd0 hdπ hK₁0 hK₁0 hh
      hk₁ hk₁ hK₁ hK₁ (fun hζ ↦ hdec hab hα1 hζ) (i : ℤ) t
    rw [sub_apply, ContinuousMap.sub_apply, volterraOpIcc_apply, volterraDECLM_apply,
      discreteVolterraCLM_def, show ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          Gi (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
          (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) * dePulledIndef hab (j : ℤ) hh t =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₁' (t : ℝ) (Sinc.deReal a b ((j : ℝ) * h)) *
          Gi (Set.projIcc a b hab.le (Sinc.deReal a b ((j : ℝ) * h)))) *
          (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) * dePulledIndef hab j hh t from by
      refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
      rw [Sinc.genSincNode_def, Set.projIcc_of_mem hab.le
        ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩]]
    exact hind hab (by positivity) (by positivity) (by positivity)
      hFc hFb hΦd hΦr hΦs hΦx N hN hlog hh t
  have hstep : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h) ≤ S₁ / h :=
    (le_div_iff₀' hh).mpr (deDeriv_step_sum_uniform hab hα0 hd0 hN hlog)
  have hKs_bd : K_s * Real.exp (-Real.pi * d / h) ≤ A₁ * h ^ 2 := by
    have hsh := sinh_mul_exp_neg_le_half (Real.pi * d / h)
    rw [show -(Real.pi * d / h) = -Real.pi * d / h by ring] at hsh
    rw [show K_s * Real.exp (-Real.pi * d / h) =
        (2 * A₁ * h ^ 2) * (Real.sinh (Real.pi * d / h) * Real.exp (-Real.pi * d / h)) by
      dsimp [K_s, A₁]; ring]
    exact (mul_le_mul_of_nonneg_left hsh (by positivity)).trans_eq (by ring)
  have hKr_bd : K_r * Real.exp (-Real.pi * d / h) ≤ A₂ * h := by
    have hexp1 : Real.exp (-Real.pi * d / h) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring]
      linarith [show 0 < Real.pi * d / h by positivity])
    rw [show K_r * Real.exp (-Real.pi * d / h) = (A₂ * h) * Real.exp (-Real.pi * d / h) by
      dsimp [K_r, A₂]; ring]
    exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (mul_one _)
  have hcomb : (K_s + K_r) * Real.exp (-Real.pi * d / h) ≤ max A₁ A₂ * (h ^ 2 + h) := by
    rw [add_mul, mul_add]
    exact add_le_add (hKs_bd.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (sq_nonneg h)))
      (hKr_bd.trans (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hh.le))
  refine hbase.trans <| (mul_le_mul_of_nonneg_right hstep hE0).trans ?_
  have hS₁ : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have hCtot : S₁ * C_ind * max A₁ A₂ ≤ C_tot := by dsimp [C_tot]; linarith
  calc (S₁ / h) * E = S₁ * C_ind * ((K_s + K_r) * Real.exp (-Real.pi * d / h)) := by
        dsimp [E]; field_simp [hh.ne']
    _ ≤ (S₁ * C_ind * max A₁ A₂) * (h ^ 2 + h) := by
        calc _ ≤ S₁ * C_ind * (max A₁ A₂ * (h ^ 2 + h)) := by gcongr
          _ = _ := by ring
    _ ≤ C_tot * (h ^ 2 + h) := by gcongr

/-- Operator-norm bound for
$(\mathcal{V} - \mathcal{V}_N^{\mathrm{DE}}) \mathcal{K}_N^{\mathrm{DE}}$ with double-exponential
rate $(\log(2 d N / \alpha) / N) e^{-\pi d N / \log(2 d N / \alpha)}$. -/
theorem opNorm_volterra_sub_de_comp_fredholmDE_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ∀ hh : 0 < h,
        ‖(volterraOpIcc a b hab.le k₁' hk₁' - volterraDECLM hab k₁' hk₁' N hh).comp
            (fredholmDECLM hab k₂' hk₂' N h)‖ ≤ C * h * Real.exp (-Real.pi * d / h) := by
  intro k₁' k₂' hk₁' hk₂'
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hd0
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hd0
  obtain ⟨C_d, hCd, hdec⟩ := exists_norm_deComplexDeriv_le_alpha hd0 hdπ
  obtain ⟨C_ind, hCind, hind⟩ := de_indef_error_of_envelope_all_t hα0 hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  set S₁ : ℝ := (b - a) + Real.pi * (2 * d / α) * (b - a) / 4
  set K_s : ℝ := K₁ * K₂ * (Real.pi * C_d ^ 2 * (b - a))
  set K_r : ℝ := K₁ * K₂ * (Real.pi * (b - a))
  set C_tot : ℝ := S₁ * (K_s + K_r) * C_ind + 1
  refine ⟨C_tot, by dsimp [C_tot, S₁, K_s, K_r]; positivity, fun N hN hlog hh ↦ ?_⟩
  set h := deStepSize d α N
  set E : ℝ := (K_s + K_r) * C_ind * h * Real.exp (-Real.pi * d / h)
  have hE0 : 0 ≤ E := by dsimp [E, K_s, K_r]; positivity
  have hbase := opNorm_comp_fredholmDE_le_of_basis hab hk₂' N hh
    (volterraOpIcc a b hab.le k₁' hk₁' - volterraDECLM hab k₁' hk₁' N hh) hE0 fun i ↦ by
    have hi_icc : Sinc.deReal a b ((i : ℤ) * h) ∈ Set.Icc a b :=
      ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩
    let Gi : C(Set.Icc a b, ℂ) :=
      ⟨fun s ↦ k₂' (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h)),
        continuousMap_kernel_left hab hd0.le hk₂ hi_icc⟩
    refine ⟨Gi, fun _ ↦ rfl, (ContinuousMap.norm_le _ hE0).mpr fun t ↦ ?_⟩
    obtain ⟨hFc, hFb, hΦd, hΦr, hΦs, hΦx⟩ := de_env_kernel_prod hab hα1 hd0 hdπ hK₁0 hK₂0
      hk₁ hk₂ hK₁ hK₂ (fun hζ ↦ hdec hab hα1 hζ) hi_icc t
    rw [sub_apply, ContinuousMap.sub_apply,
      volterraOpIcc_apply_of_eqOn hab.le hk₁'
        (g := fun s ↦ k₂' s (Sinc.deReal a b ((i : ℤ) * h))) (fun _ ↦ rfl) t,
      volterraDECLM_apply, discreteVolterraCLM_def,
      show ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₁' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          Gi (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
          (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) * dePulledIndef hab (j : ℤ) hh t =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₁' (t : ℝ) (Sinc.deReal a b ((j : ℝ) * h)) *
          k₂' (Sinc.deReal a b ((j : ℝ) * h)) (Sinc.deReal a b ((i : ℤ) * h))) *
          (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) * dePulledIndef hab j hh t from by
      refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
      simp only [Gi, ContinuousMap.coe_mk, Sinc.genSincNode_val]]
    exact hind hab (by positivity) (by positivity) (by positivity)
      hFc hFb hΦd hΦr hΦs hΦx N hN hlog hh t
  refine hbase.trans <| (mul_le_mul_of_nonneg_right
    (deDeriv_step_sum_uniform hab hα0 hd0 hN hlog) hE0).trans ?_
  have hCtot : S₁ * (K_s + K_r) * C_ind ≤ C_tot := by dsimp [C_tot]; linarith
  rw [show S₁ * E = (S₁ * (K_s + K_r) * C_ind) * h * Real.exp (-Real.pi * d / h) by
    dsimp [E]; ring]
  gcongr

/-- Operator-norm bound for
$(\mathcal{K} - \mathcal{K}_N^{\mathrm{DE}}) \mathcal{V}_N^{\mathrm{DE}}$
with double-exponential rate $(\log(2 d N / \alpha) / N) e^{-\pi d N / \log(2 d N / \alpha)}$. -/
theorem opNorm_fredholm_sub_de_comp_volterraDE_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ∀ hh : 0 < h,
        ‖(fredholmOpIcc a b hab.le k₂' hk₂' - fredholmDECLM hab k₂' hk₂' N h).comp
            (volterraDECLM hab k₁' hk₁' N hh)‖ ≤ C * h * Real.exp (-Real.pi * d / h) := by
  intro k₁' k₂' hk₁' hk₂'
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hd0
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hd0
  obtain ⟨C_d, hCd, hdec⟩ := exists_norm_deComplexDeriv_le_alpha hd0 hdπ
  obtain ⟨C_q, hCq, hquad⟩ := de_quad_error_of_envelope hα0 hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  set S₁ : ℝ := (b - a) + Real.pi * (2 * d / α) * (b - a) / 4
  set B₁ : ℝ := K₂ * K₁ * (5 / (Real.pi ^ 2 * d)) * (Real.pi * C_d ^ 2 * (b - a)) / 2
  set B₂ : ℝ := K₂ * K₁ * (11 / 10) * (Real.pi * (b - a)) / (Real.pi * d)
  set C_tot : ℝ := S₁ * C_q * (B₁ + B₂) + 1
  refine ⟨C_tot, by dsimp [C_tot, S₁, B₁, B₂]; positivity, fun N hN hlog hh ↦ ?_⟩
  set h := deStepSize d α N
  have hsinh0 : 0 ≤ Real.sinh (Real.pi * d / h) := Real.sinh_nonneg_iff.mpr (by positivity)
  set K_s : ℝ := K₂ * K₁ * ((5 * h ^ 2 / (Real.pi ^ 2 * d)) * Real.sinh (Real.pi * d / h)) *
    (Real.pi * C_d ^ 2 * (b - a))
  set K_r : ℝ := K₂ * K₁ * ((11 / 10) * h) * (Real.pi * (b - a))
  set E : ℝ := (K_s + K_r) * C_q * Real.exp (-2 * Real.pi * d / h)
  have hE0 : 0 ≤ E := by dsimp [E, K_s, K_r]; positivity
  have hbase := opNorm_comp_volterraDE_le_of_basis hab hk₁' N hh
    (fredholmOpIcc a b hab.le k₂' hk₂' - fredholmDECLM hab k₂' hk₂' N h) hE0 fun i ↦ by
    have hi_icc : Sinc.deReal a b ((i : ℤ) * h) ∈ Set.Icc a b :=
      ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩
    let Gi : C(Set.Icc a b, ℂ) :=
      ⟨fun s ↦ k₁' (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h)) * dePulledIndef hab (i : ℤ) hh s,
        (continuousMap_kernel_left hab hd0.le hk₁ hi_icc).mul (dePulledIndef hab _ hh).continuous⟩
    refine ⟨Gi, fun _ ↦ rfl, (ContinuousMap.norm_le _ hE0).mpr fun t ↦ ?_⟩
    obtain ⟨hFc, hFb, hΦd, hΦr, hΦs, hΦx⟩ := de_env_kernel_prod_indef hab hα1 hd0 hdπ hK₂0 hK₁0 hh
      hk₂ hk₁ hK₂ hK₁ (fun hζ ↦ hdec hab hα1 hζ) (i : ℤ) t
    rw [sub_apply, ContinuousMap.sub_apply, fredholmOpIcc_apply, fredholmDECLM_apply,
      show ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          Gi (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
          (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₂' (t : ℝ) (Sinc.deReal a b ((j : ℝ) * h)) *
          Gi (Set.projIcc a b hab.le (Sinc.deReal a b ((j : ℝ) * h)))) *
          (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) from by
      refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
      rw [Sinc.genSincNode_def, Set.projIcc_of_mem hab.le
        ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩]]
    exact hquad hab (by positivity) (by positivity) (by positivity)
      hFc hFb hΦd hΦr hΦs hΦx N hN hlog
  have hstep : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, Sinc.deDeriv a b ((i : ℝ) * h) ≤ S₁ / h :=
    (le_div_iff₀' hh).mpr (deDeriv_step_sum_uniform hab hα0 hd0 hN hlog)
  have hexp_split : Real.exp (-2 * Real.pi * d / h) =
      Real.exp (-Real.pi * d / h) * Real.exp (-Real.pi * d / h) := by
    rw [← Real.exp_add]; congr 1; ring
  have hKs_bd : (1 / h) * K_s * Real.exp (-2 * Real.pi * d / h) ≤
      B₁ * h * Real.exp (-Real.pi * d / h) := by
    have hsh := sinh_mul_exp_neg_le_half (Real.pi * d / h)
    rw [show -(Real.pi * d / h) = -Real.pi * d / h by ring] at hsh
    rw [hexp_split]
    have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
    calc (1 / h) * K_s * (Real.exp (-Real.pi * d / h) * Real.exp (-Real.pi * d / h))
        = (2 * B₁ * h) * (Real.sinh (Real.pi * d / h) * Real.exp (-Real.pi * d / h)) *
            Real.exp (-Real.pi * d / h) := by dsimp [K_s, B₁]; field_simp [hh.ne']
      _ ≤ (2 * B₁ * h) * (1 / 2) * Real.exp (-Real.pi * d / h) := by gcongr
      _ = B₁ * h * Real.exp (-Real.pi * d / h) := by ring
  have hKr_bd : (1 / h) * K_r * Real.exp (-2 * Real.pi * d / h) ≤
      B₂ * h * Real.exp (-Real.pi * d / h) := by
    have hinv := exp_neg_le_inv (u := Real.pi * d / h) (by positivity)
    rw [show -(Real.pi * d / h) = -Real.pi * d / h by ring] at hinv
    rw [hexp_split]
    calc (1 / h) * K_r * (Real.exp (-Real.pi * d / h) * Real.exp (-Real.pi * d / h))
        = (K₂ * K₁ * (11 / 10) * (Real.pi * (b - a))) *
            (Real.exp (-Real.pi * d / h) * Real.exp (-Real.pi * d / h)) := by
          dsimp [K_r]; field_simp [hh.ne']
      _ ≤ (K₂ * K₁ * (11 / 10) * (Real.pi * (b - a))) *
            ((1 / (Real.pi * d / h)) * Real.exp (-Real.pi * d / h)) := by gcongr
      _ = B₂ * h * Real.exp (-Real.pi * d / h) := by
          dsimp [B₂]; field_simp [Real.pi_ne_zero, hd0.ne', hh.ne']
  refine hbase.trans <| (mul_le_mul_of_nonneg_right hstep hE0).trans ?_
  have hS₁ : 0 ≤ S₁ := by dsimp [S₁]; positivity
  have hCtot : S₁ * C_q * (B₁ + B₂) ≤ C_tot := by dsimp [C_tot]; linarith
  calc (S₁ / h) * E = S₁ * C_q * ((1 / h) * K_s * Real.exp (-2 * Real.pi * d / h) +
          (1 / h) * K_r * Real.exp (-2 * Real.pi * d / h)) := by dsimp [E]; ring
    _ ≤ (S₁ * C_q * (B₁ + B₂)) * h * Real.exp (-Real.pi * d / h) := by
        calc _ ≤ S₁ * C_q * (B₁ * h * Real.exp (-Real.pi * d / h) +
                B₂ * h * Real.exp (-Real.pi * d / h)) := by gcongr
          _ = _ := by ring
    _ ≤ C_tot * h * Real.exp (-Real.pi * d / h) := by gcongr

/-- Operator-norm bound for
$(\mathcal{K} - \mathcal{K}_N^{\mathrm{DE}}) \mathcal{K}_N^{\mathrm{DE}}$
with double-exponential convergence rate $e^{-2 \pi d N / \log(2 d N / \alpha)}$. -/
theorem opNorm_fredholm_sub_de_comp_fredholmDE_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₂ : StripClosure d → StripClosure d → ℂ} (hk₂ : IsUniformDEKernelHC d k₂) :
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → 1 < 2 * d * N / α →
      let h := deStepSize d α N
      ‖(fredholmOpIcc a b hab.le k₂' hk₂' - fredholmDECLM hab k₂' hk₂' N h).comp
          (fredholmDECLM hab k₂' hk₂' N h)‖ ≤ C * Real.exp (-2 * Real.pi * d / h) := by
  intro k₂' hk₂'
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hd0
  obtain ⟨C_d, hCd, hdec⟩ := exists_norm_deComplexDeriv_le_alpha hd0 hdπ
  obtain ⟨C_q, hCq, hquad⟩ := de_quad_error_of_envelope hα0 hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  set S₁ : ℝ := (b - a) + Real.pi * (2 * d / α) * (b - a) / 4
  set K_s : ℝ := K₂ * K₂ * (Real.pi * C_d ^ 2 * (b - a))
  set K_r : ℝ := K₂ * K₂ * (Real.pi * (b - a))
  set C_tot : ℝ := S₁ * (K_s + K_r) * C_q + 1
  refine ⟨C_tot, by dsimp [C_tot, S₁, K_s, K_r]; positivity, fun N hN hlog ↦ ?_⟩
  set h := deStepSize d α N
  have hh : 0 < h := deStepSize_pos hN hlog
  set E : ℝ := (K_s + K_r) * C_q * Real.exp (-2 * Real.pi * d / h)
  have hE0 : 0 ≤ E := by dsimp [E, K_s, K_r]; positivity
  have hbase := opNorm_comp_fredholmDE_le_of_basis hab hk₂' N hh
    (fredholmOpIcc a b hab.le k₂' hk₂' - fredholmDECLM hab k₂' hk₂' N h) hE0 fun i ↦ by
    have hi_icc : Sinc.deReal a b ((i : ℤ) * h) ∈ Set.Icc a b :=
      ⟨(Sinc.deReal_mem_Ioo hab _).1.le, (Sinc.deReal_mem_Ioo hab _).2.le⟩
    let Gi : C(Set.Icc a b, ℂ) :=
      ⟨fun s ↦ k₂' (s : ℝ) (Sinc.deReal a b ((i : ℤ) * h)),
        continuousMap_kernel_left hab hd0.le hk₂ hi_icc⟩
    refine ⟨Gi, fun _ ↦ rfl, (ContinuousMap.norm_le _ hE0).mpr fun t ↦ ?_⟩
    obtain ⟨hFc, hFb, hΦd, hΦr, hΦs, hΦx⟩ := de_env_kernel_prod hab hα1 hd0 hdπ hK₂0 hK₂0
      hk₂ hk₂ hK₂ hK₂ (fun hζ ↦ hdec hab hα1 hζ) hi_icc t
    rw [sub_apply, ContinuousMap.sub_apply,
      fredholmOpIcc_apply_of_eqOn hab.le hk₂'
        (g := fun s ↦ k₂' s (Sinc.deReal a b ((i : ℤ) * h))) (fun _ ↦ rfl) t,
      fredholmDECLM_apply,
      show ∑ j : Finset.Icc (-(N : ℤ)) N,
        k₂' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          Gi (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
          (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (k₂' (t : ℝ) (Sinc.deReal a b ((j : ℝ) * h)) *
          k₂' (Sinc.deReal a b ((j : ℝ) * h)) (Sinc.deReal a b ((i : ℤ) * h))) *
          (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) from by
      refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
      simp only [Gi, ContinuousMap.coe_mk, Sinc.genSincNode_val]]
    exact hquad hab (by positivity) (by positivity) (by positivity)
      hFc hFb hΦd hΦr hΦs hΦx N hN hlog
  refine hbase.trans <| (mul_le_mul_of_nonneg_right
    (deDeriv_step_sum_uniform hab hα0 hd0 hN hlog) hE0).trans ?_
  have hCtot : S₁ * (K_s + K_r) * C_q ≤ C_tot := by dsimp [C_tot]; linarith
  rw [show S₁ * E = (S₁ * (K_s + K_r) * C_q) * Real.exp (-2 * Real.pi * d / h) by dsimp [E]; ring]
  gcongr

/-- Operator-norm convergence
$\|(\mathcal{V} + \mathcal{K} - (\mathcal{V}_N^{\mathrm{DE}} + \mathcal{K}_N^{\mathrm{DE}}))
(\mathcal{V}_N^{\mathrm{DE}} + \mathcal{K}_N^{\mathrm{DE}})\| \to 0$ as $N \to \infty$ under
the DE step-size rule $h = \log(2 d N / \alpha) / N$. -/
theorem deNystrom_operator_norm_tendsto {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    let X := volterraOpIcc a b hab.le k₁' hk₁' + fredholmOpIcc a b hab.le k₂' hk₂'
    let Xn : ℕ → C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) := fun N ↦
      if hh : 0 < deStepSize d α N then
        volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N (deStepSize d α N)
      else 0
    Tendsto (fun N : ℕ ↦ ‖(X - Xn N).comp (Xn N)‖) atTop (𝓝 0) := by
  intro k₁' k₂' hk₁' hk₂' X Xn
  obtain ⟨C₁, hC₁, h1⟩ := opNorm_volterra_sub_de_comp_volterraDE_le hab hα0 hα1 hd0 hdπ hk₁
  obtain ⟨C₂, hC₂, h2⟩ := opNorm_volterra_sub_de_comp_fredholmDE_le hab hα0 hα1 hd0 hdπ hk₁ hk₂
  obtain ⟨C₃, hC₃, h3⟩ := opNorm_fredholm_sub_de_comp_volterraDE_le hab hα0 hα1 hd0 hdπ hk₁ hk₂
  obtain ⟨C₄, hC₄, h4⟩ := opNorm_fredholm_sub_de_comp_fredholmDE_le hab hα0 hα1 hd0 hdπ hk₂
  set B : ℝ := C₁ + C₂ + C₃ + C₄ / (2 * Real.pi * d)
  have ht_h := deStepSize_tendsto_zero hd0 hα0
  have ht_dom :
      Tendsto (fun N : ℕ ↦ B * (deStepSize d α N ^ 2 + deStepSize d α N)) atTop (𝓝 0) := by
    simpa [zero_pow, add_zero, mul_zero] using ((ht_h.pow 2).add ht_h).const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_dom
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_deStepSize_valid hd0 hα0).mono fun N ⟨hN, hlog⟩ ↦ ?_)
  set h := deStepSize d α N
  have hh : 0 < h := deStepSize_pos hN hlog
  have hXn : Xn N = volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N h := by
    dsimp [Xn]; split_ifs with h'
    · rfl
    · exact (h' hh).elim
  rw [hXn]
  set V := volterraOpIcc a b hab.le k₁' hk₁'; set K := fredholmOpIcc a b hab.le k₂' hk₂'
  set VN := volterraDECLM hab k₁' hk₁' N hh; set KN := fredholmDECLM hab k₂' hk₂' N h
  have hexp : (X - (VN + KN)).comp (VN + KN) =
      ((V - VN).comp VN + (V - VN).comp KN) + ((K - KN).comp VN + (K - KN).comp KN) := by
    ext f t; dsimp [X]
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, map_add,
      ContinuousMap.add_apply, ContinuousMap.sub_apply]; ring
  rw [hexp]
  have htri : ‖((V - VN).comp VN + (V - VN).comp KN) + ((K - KN).comp VN + (K - KN).comp KN)‖ ≤
      ‖(V - VN).comp VN‖ + ‖(V - VN).comp KN‖ + ‖(K - KN).comp VN‖ + ‖(K - KN).comp KN‖ :=
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans_eq (by ring)
  have b1 := h1 N hN hlog hh
  have hexp1 : Real.exp (-Real.pi * d / h) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring]
    linarith [show 0 < Real.pi * d / h by positivity])
  have b2 : ‖(V - VN).comp KN‖ ≤ C₂ * h :=
    (h2 N hN hlog hh).trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (mul_one _))
  have b3 : ‖(K - KN).comp VN‖ ≤ C₃ * h :=
    (h3 N hN hlog hh).trans ((mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans_eq (mul_one _))
  have b4 : ‖(K - KN).comp KN‖ ≤ (C₄ / (2 * Real.pi * d)) * h := by
    have hinv := exp_neg_le_inv (u := 2 * Real.pi * d / h) (by positivity)
    rw [show -(2 * Real.pi * d / h) = -2 * Real.pi * d / h by ring] at hinv
    exact (h4 N hN hlog).trans ((mul_le_mul_of_nonneg_left hinv hC₄.le).trans_eq
      (by field_simp [Real.pi_ne_zero, hd0.ne', hh.ne']))
  have : 0 ≤ (C₂ + C₃ + C₄ / (2 * Real.pi * d)) * h ^ 2 := by positivity
  have : C₁ * (h ^ 2 + h) + C₂ * h + C₃ * h + (C₄ / (2 * Real.pi * d)) * h ≤ B * (h ^ 2 + h) := by
    dsimp [B]; linarith
  linarith

/-! ### 3. DE-Nyström Unique Solvability and Error Bound -/

private lemma exists_rpow_const_de {a b α d : ℝ} (hab : a < b) (hα1 : α ≤ 1) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) :
    ∃ R > 0, ∀ ζ ∈ Quadrature.openStrip d,
      1 ≤ R * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
        ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1) := by
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  set r : ℝ := C_d * (b - a)
  have hr : 0 < r := mul_pos hCd (sub_pos.mpr hab)
  refine ⟨r ^ (2 * (1 - α)), Real.rpow_pos_of_pos hr _, fun ζ hζ ↦ ?_⟩
  have hζ_cl := Quadrature.openStrip_subset_closedStrip d hζ
  have hmem : Sinc.deTransform a b ζ ∈ Sinc.deDomain a b d := by
    rw [Sinc.deDomain_def]; exact Set.mem_image_of_mem _ hζ
  have hza_pos : 0 < ‖Sinc.deTransform a b ζ - a‖ :=
    norm_sub_pos_iff.mpr fun heq ↦ Sinc.left_notMem_deDomain hab hd0 hdπ (heq ▸ hmem)
  have hzb_pos : 0 < ‖(b : ℂ) - Sinc.deTransform a b ζ‖ :=
    norm_sub_pos_iff.mpr fun heq ↦ Sinc.right_notMem_deDomain hab hd0 hdπ (heq.symm ▸ hmem)
  have h1 := Real.rpow_le_rpow_of_nonpos hza_pos (hdec hab hζ_cl).1 (z := α - 1) (by linarith)
  have h2 := Real.rpow_le_rpow_of_nonpos hzb_pos (hdec hab hζ_cl).2.1 (z := α - 1) (by linarith)
  calc (1 : ℝ) = r ^ (2 * (1 - α)) * (r ^ (α - 1) * r ^ (α - 1)) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr,
          show 2 * (1 - α) + (α - 1 + (α - 1)) = 0 by ring, Real.rpow_zero]
    _ ≤ r ^ (2 * (1 - α)) *
          (‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
            ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hza_pos.le _))
          (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

private lemma intervalIntegral_restrictDEKernel_eq_pullback {a b d : ℝ} (hab : a < b) (hd0 : 0 < d)
    (k : StripClosure d → StripClosure d → ℂ) (u_hc : StripHCSpace d) (t : Set.Icc a b)
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    (∫ s in a..c, restrictDEKernel a b d hab hd0.le k (t : ℝ) s *
        restrictDEIccCLM hab hd0.le u_hc (Set.projIcc a b hab.le s)) =
      ∫ s in a..c,
        stripEval (fun q ↦ k (deRealEmbed a b d hab hd0.le t) q) (Sinc.deInv a b s : ℂ) *
          stripEval ⇑u_hc.1 (Sinc.deInv a b s : ℂ) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hnot : ∀ᵐ s ∂volume, s ∉ ({a, b} : Set ℝ) :=
    ((Set.finite_singleton a).union (Set.finite_singleton b)).countable.ae_notMem volume
  filter_upwards [hnot] with s hs_not hsu
  have hsIcc : s ∈ Set.Icc a b :=
    Set.uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hc (Set.uIoc_subset_uIcc hsu)
  have hne_a : s ≠ a := fun h ↦ hs_not (by simp [h])
  have hne_b : s ≠ b := fun h ↦ hs_not (by simp [h])
  have hs_ioo : s ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hsIcc.1 hne_a.symm, lt_of_le_of_ne hsIcc.2 hne_b⟩
  have hmem : (Sinc.deInv a b s : ℂ) ∈ Quadrature.closedStrip d := by
    simpa [Quadrature.mem_closedStrip_iff] using hd0.le
  rw [Set.projIcc_of_mem hab.le hsIcc, restrictDEKernel_eq hab hd0.le k t ⟨s, hsIcc⟩,
    restrictDEIccCLM_apply, deRealEmbed_Ioo a b d hab hd0.le hs_ioo,
    stripEval_of_mem _ hmem, stripEval_of_mem _ hmem]

/-- Asymptotic unique solvability and error bound for the DE-Nyström equation
$(I - \mathcal{V}_N^{\mathrm{DE}} - \mathcal{K}_N^{\mathrm{DE}}) w = g$: for all sufficiently
large $N$, the discrete Nyström equation has a unique solution $w \in C([a, b], \mathbb{C})$
with $\|u - w\|_{C([a,b])} \le C (\log(2 d N / \alpha) / N) e^{-\pi d N / \log(2 d N / \alpha)}$. -/
theorem deNystrom_error_le {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0)
    (g_hc : StripHCSpace d) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    let g_icc := restrictDEIccCLM hab hd0.le g_hc
    let u_icc := restrictDEIccCLM hab hd0.le
      ((oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj).symm g_hc)
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 1 < 2 * d * N₀ / α ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := deStepSize d α N
      ∀ hh : 0 < h,
        let Kn := volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N h
        (∃! w : C(Set.Icc a b, ℂ), w - Kn w = g_icc) ∧
          ∀ w : C(Set.Icc a b, ℂ), w - Kn w = g_icc →
            ‖u_icc - w‖ ≤ C * (Real.log (2 * d * N / α) / N) *
              Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  intro k₁' k₂' hk₁' hk₂' g_icc u_icc
  set u_hc : StripHCSpace d := (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj).symm g_hc
  set X := volterraOpIcc a b hab.le k₁' hk₁' + fredholmOpIcc a b hab.le k₂' hk₂'
  let Xn : ℕ → C(Set.Icc a b, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) := fun N ↦
    if hh : 0 < deStepSize d α N then
      volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N (deStepSize d α N)
    else 0
  have hXn_comp : ∀ N, IsCompactOperator (Xn N) := fun N ↦ by
    dsimp [Xn]; split_ifs with hh
    · exact isCompactOperator_volterraDECLM_add_fredholmDECLM hab k₁' k₂' hk₁' hk₂' N hh
    · exact isCompactOperator_zero
  obtain ⟨K₁, hK₁0, hK₁⟩ := hk₁.exists_norm_le hd0
  obtain ⟨K₂, hK₂0, hK₂⟩ := hk₂.exists_norm_le hd0
  have hba : 0 < b - a := sub_pos.mpr hab
  have hN_ev := eventually_deStepSize_valid hd0 hα0
  have hXn_bdd : ∃ B : ℝ, ∀ᶠ N in atTop, ‖Xn N‖ ≤ B := by
    refine ⟨(11 / 10 * K₁ + K₂) * ((b - a) + Real.pi * (2 * d / α) * (b - a) / 4),
      hN_ev.mono fun N ⟨hN, hlog⟩ ↦ ?_⟩
    have hh := deStepSize_pos hN hlog
    have hle := (deTailExp_le hα0 hd0 hN hlog).1
    dsimp [Xn]; rw [show (if hh' : 0 < deStepSize d α N then _ else 0) =
      volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N (deStepSize d α N) from by
        split_ifs; rfl]
    refine (opNorm_volterraDECLM_add_fredholmDECLM_le hab k₁' k₂' hk₁' hk₂' N hh
      (fun t ht s hs ↦ by
        dsimp only [k₁']; rw [restrictDEKernel_eq hab hd0.le k₁ ⟨t, ht⟩ ⟨s, hs⟩]; exact hK₁ _ _)
      (fun t ht s hs ↦ by
        dsimp only [k₂']; rw [restrictDEKernel_eq hab hd0.le k₂ ⟨t, ht⟩ ⟨s, hs⟩]
        exact hK₂ _ _)).trans ?_
    have : (b - a) + Real.pi * deStepSize d α N * (b - a) / 4 ≤
        (b - a) + Real.pi * (2 * d / α) * (b - a) / 4 := by gcongr
    exact mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨N₁, hN₁, C_inv, hCinv, hatk⟩ := ContinuousLinearMap.exists_atkinsonPerturbation_of_tendsto
    (oneSubVFIECLE hab.le hk₁' hk₂' hinj)
    (oneSubVFIECLE_toContinuousLinearMap hab.le hk₁' hk₂' hinj)
    hXn_comp (deNystrom_operator_norm_tendsto hab hα0 hα1 hd0 hdπ hk₁ hk₂) hXn_bdd
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hN_ev
  set N₀ : ℕ := max N₁ M₀
  obtain ⟨C_ind, hCind, hind⟩ := deIndef_error_uniform_le hα0 hd0 hdπ
  obtain ⟨C_q, hCq, hquad⟩ := deQuadrature_error_le hα0 hd0 hdπ
  obtain ⟨R, hR, hR_bd⟩ := exists_rpow_const_de hab hα1 hd0 hdπ
  have hL_pt : ∀ {k : StripClosure d → StripClosure d → ℂ} {K : ℝ}, 0 ≤ K →
      (∀ p q : StripClosure d, ‖k p q‖ ≤ K) →
      ∀ t : Set.Icc a b, ∀ ζ ∈ Quadrature.openStrip d,
        ‖stripEval (fun q ↦ k (deRealEmbed a b d hab hd0.le t) q) ζ *
            stripEval ⇑u_hc.1 ζ‖ ≤
          (K * ‖u_hc‖ * R) * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
            ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1) :=
    fun {k K} hK0 hK t ζ hζ ↦ by
      have hζc := Quadrature.openStrip_subset_closedStrip d hζ
      rw [norm_mul, stripEval_of_mem _ hζc]
      calc ‖k (deRealEmbed a b d hab hd0.le t) (.pt ⟨ζ, hζc⟩)‖ *
              ‖stripEval ⇑u_hc.1 ζ‖
          ≤ (K * ‖u_hc‖) * 1 := by
            rw [mul_one]
            exact mul_le_mul (hK _ _) (norm_stripEval_le u_hc ζ) (norm_nonneg _) hK0
        _ ≤ (K * ‖u_hc‖) * (R * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
              ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hR_bd ζ hζ) (by positivity)
        _ = (K * ‖u_hc‖ * R) * ‖Sinc.deTransform a b ζ - a‖ ^ (α - 1) *
              ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ (α - 1) := by ring
  have hu_sol : u_icc - X u_icc = g_icc := by
    have hu_hc_eq : u_hc - volterraStripCLM hab hd0 hdπ hk₁ u_hc -
        fredholmStripCLM hab hd0 hdπ hk₂ u_hc = g_hc := by
      have := (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj).apply_symm_apply g_hc
      rwa [oneSubVFIEStripCLEOfIcc_apply] at this
    exact isVFIESolutionIcc_iff.mp
      (restrictDEIccCLM_eq_unique_vfie_icc hab hd0 hdπ hk₁ hk₂ hinj hu_hc_eq).1
  set L₁ : ℝ := K₁ * ‖u_hc‖ * R; set L₂ : ℝ := K₂ * ‖u_hc‖ * R
  have hba_rpow : 0 ≤ (b - a) ^ (2 * α - 1) := Real.rpow_nonneg hba.le _
  set C_res : ℝ := L₁ * (b - a) ^ (2 * α - 1) * C_ind +
    L₂ * (b - a) ^ (2 * α - 1) * C_q / (Real.pi * d)
  refine ⟨N₀, hN₁.trans (le_max_left _ _), (hM₀ N₀ (le_max_right _ _)).2, C_inv * C_res + 1,
    by dsimp [C_res, L₁, L₂]; positivity, fun N hN hh ↦ ?_⟩
  have hN1 : 1 ≤ N := (hN₁.trans (le_max_left _ _)).trans hN
  have hlog : 1 < 2 * d * N / α := (hM₀ N ((le_max_right _ _).trans hN)).2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (2 * d * N / α) := Real.log_pos hlog
  set h := deStepSize d α N
  set Kn := volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N h
  have hXn_eq : Xn N = Kn := by dsimp [Xn, Kn, h]; split_ifs; rfl
  obtain ⟨eN, heN, _, hsol⟩ := hatk N ((le_max_left N₁ M₀).trans hN)
  obtain ⟨huniq, hbound⟩ := hsol g_icc u_icc hu_sol
  rw [hXn_eq] at huniq hbound heN
  refine ⟨huniq, fun w hw ↦ ?_⟩
  have hw_eq : w = eN.symm g_icc := huniq.unique hw <| by
    have h1 := DFunLike.congr_fun heN (eN.symm g_icc)
    simpa using h1.symm.trans (eN.apply_symm_apply g_icc)
  rw [hw_eq]
  have hnode_eq : ∀ (k : StripClosure d → StripClosure d → ℂ) (t : Set.Icc a b)
      (j : Finset.Icc (-(N : ℤ)) N),
      restrictDEKernel a b d hab hd0.le k (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
          u_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) =
        stripEval (fun q ↦ k (deRealEmbed a b d hab hd0.le t) q) (((j : ℤ) * h : ℝ) : ℂ) *
          stripEval ⇑u_hc.1 (((j : ℤ) * h : ℝ) : ℂ) := fun k t j ↦ by
    have hj_ioo := Sinc.deReal_mem_Ioo hab ((j : ℤ) * h)
    have hj_mem : (((j : ℤ) * h : ℝ) : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    rw [Sinc.genSincNode_def]
    have h1 := restrictDEKernel_deReal_right hab hd0.le k t ((j : ℤ) * h)
    have h2 : u_icc ⟨Sinc.deReal a b ((j : ℤ) * h), hj_ioo.1.le, hj_ioo.2.le⟩ =
        stripEval ⇑u_hc.1 (((j : ℤ) * h : ℝ) : ℂ) := by
      dsimp [u_icc]
      rw [restrictDEIccCLM_apply, deRealEmbed_Ioo a b d hab hd0.le hj_ioo,
        Sinc.deInv_deReal hab, stripEval_of_mem _ hj_mem]
    rw [h1, h2]
  have hres_le : ‖(X - Kn) u_icc‖ ≤ C_res * (Real.log (2 * d * N / α) / N) *
      Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    rw [ContinuousMap.norm_le _ (by dsimp [C_res, L₁, L₂]; positivity)]
    intro t
    rw [show ((X - Kn) u_icc) t =
        (volterraOpIcc a b hab.le k₁' hk₁' u_icc t - volterraDECLM hab k₁' hk₁' N hh u_icc t) +
          (fredholmOpIcc a b hab.le k₂' hk₂' u_icc t - fredholmDECLM hab k₂' hk₂' N h u_icc t) from
      by dsimp [X, Kn]; simp only [sub_apply, add_apply, ContinuousMap.sub_apply,
        ContinuousMap.add_apply]; ring]
    have hv_err : ‖volterraOpIcc a b hab.le k₁' hk₁' u_icc t -
        volterraDECLM hab k₁' hk₁' N hh u_icc t‖ ≤
        L₁ * (b - a) ^ (2 * α - 1) * C_ind * (Real.log (2 * d * N / α) / N) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
      rw [volterraOpIcc_apply, intervalIntegral_restrictDEKernel_eq_pullback hab hd0 k₁ u_hc t t.2,
        volterraDECLM_apply, discreteVolterraCLM_def,
        show ∑ j : Finset.Icc (-(N : ℤ)) N,
          k₁' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
            u_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
            (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) * dePulledIndef hab (j : ℤ) hh t =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (stripEval (fun q ↦ k₁ (deRealEmbed a b d hab hd0.le t) q) (((j : ℝ) * h : ℝ) : ℂ) *
            stripEval ⇑u_hc.1 (((j : ℝ) * h : ℝ) : ℂ)) *
            (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) * dePulledIndef hab j hh t from by
        refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
        dsimp only [k₁']; rw [hnode_eq k₁ t j]]
      exact hind hab (by dsimp [L₁]; positivity)
        ((hk₁.isMemStripHC_right _).differentiableOn.mul (isMemStripHC_coe u_hc).differentiableOn)
        (hL_pt hK₁0 hK₁ t) N hN1 hlog hh t
    have hk_err : ‖fredholmOpIcc a b hab.le k₂' hk₂' u_icc t -
        fredholmDECLM hab k₂' hk₂' N h u_icc t‖ ≤
        (L₂ * (b - a) ^ (2 * α - 1) * C_q / (Real.pi * d)) *
          (Real.log (2 * d * N / α) / N) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
      rw [fredholmOpIcc_apply, intervalIntegral_restrictDEKernel_eq_pullback hab hd0 k₂ u_hc t
        ⟨hab.le, le_rfl⟩, fredholmDECLM_apply,
        show ∑ j : Finset.Icc (-(N : ℤ)) N,
          k₂' (t : ℝ) (Sinc.deReal a b ((j : ℤ) * h)) *
            u_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h j) *
            (Sinc.deDeriv a b ((j : ℤ) * h) : ℂ) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (stripEval (fun q ↦ k₂ (deRealEmbed a b d hab hd0.le t) q) (((j : ℝ) * h : ℝ) : ℂ) *
            stripEval ⇑u_hc.1 (((j : ℝ) * h : ℝ) : ℂ)) *
            (Sinc.deDeriv a b ((j : ℝ) * h) : ℂ) from by
        refine (Fintype.sum_congr _ _ fun j ↦ ?_).trans (Finset.sum_coe_sort _ _)
        dsimp only [k₂']; rw [hnode_eq k₂ t j]]
      have hq := hquad hab (by dsimp [L₂]; positivity)
        ((hk₂.isMemStripHC_right _).differentiableOn.mul (isMemStripHC_coe u_hc).differentiableOn)
        (hL_pt hK₂0 hK₂ t) N hN1 hlog
      have hsplit : Real.exp (-2 * Real.pi * d * N / Real.log (2 * d * N / α)) =
          Real.exp (-(Real.pi * d * N / Real.log (2 * d * N / α))) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv := exp_neg_le_inv (u := Real.pi * d * N / Real.log (2 * d * N / α)) (by positivity)
      rw [one_div, inv_div] at hinv
      refine hq.trans ?_
      rw [hsplit, show L₂ * (b - a) ^ (2 * α - 1) * C_q *
          (Real.exp (-(Real.pi * d * N / Real.log (2 * d * N / α))) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α))) =
          (L₂ * (b - a) ^ (2 * α - 1) * C_q) *
            Real.exp (-(Real.pi * d * N / Real.log (2 * d * N / α))) *
            Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by dsimp [L₂]; positivity))
        (Real.exp_pos _).le).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add hv_err hk_err).trans_eq (by dsimp [C_res]; ring))
  have h1 : ‖u_icc - eN.symm g_icc‖ ≤ (C_inv * C_res) * (Real.log (2 * d * N / α) / N) *
      Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) :=
    (hbound.trans (mul_le_mul_of_nonneg_left hres_le hCinv.le)).trans_eq (by ring)
  exact h1.trans (by
    have : C_inv * C_res ≤ C_inv * C_res + 1 := by linarith
    gcongr)

/-! ### 4. Equivalence of DE-Nyström, Projected Collocation, and Matrix Systems -/

/-- Equivalence between unique solvability of the projected DE-collocation equation, unique
solvability of the DE-collocation linear system, and invertibility of
$I_n - V_n^{\mathrm{DE}} - K_n^{\mathrm{DE}}$, with reconstruction $v = v_N^{\mathrm{DE}}$. -/
theorem deCollocation_system_equiv {a b : ℝ} (hab : a < b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (g : C(Set.Icc a b, ℂ)) :
    let P := projDECLM hab N hh
    let Kn := volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h
    let A := volterraDEMatrix a b k₁ N h + fredholmDEMatrix a b k₂ N h
    let g_vec : Finset.Icc (-(N : ℤ)) N → ℂ := fun i ↦
      g (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i)
    ((∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔
      (∃! c : Finset.Icc (-(N : ℤ)) N → ℂ, (1 - A) *ᵥ c = g_vec)) ∧
    ((∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔ IsUnit (1 - A)) ∧
    (∀ (v : C(Set.Icc a b, ℂ)) (c : Finset.Icc (-(N : ℤ)) N → ℂ),
      IsUnit (1 - A) → v - P (Kn v) = P g → (1 - A) *ᵥ c = g_vec → v = vDEApprox hab N hh c) := by
  intro P Kn A g_vec
  have hiff : (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g) ↔ IsUnit (1 - A) := by
    simpa [P, Kn, A, projDECLM_def] using deCollocation_iff_isUnit_matrix hab k₁ k₂ hk₁ hk₂ N hh g
  refine ⟨hiff.trans (Matrix.existsUnique_mulVec_iff_isUnit g_vec).symm, hiff,
    fun v c hA hv hc ↦ ?_⟩
  have hc_eq : c = (1 - A)⁻¹ *ᵥ g_vec :=
    (Matrix.mulVec_eq_iff_eq_nonsing_inv_mulVec hA c g_vec).mp hc
  have hrec := (deNystrom_iff_deCollocation_and_eq hab k₁ k₂ hk₁ hk₂ N hh g).2.2 hA
  have hv_card : vDEApprox hab N hh c - P (Kn (vDEApprox hab N hh c)) = P g := by
    dsimp only [P]; rw [hc_eq, vDEApprox_def, projDECLM_def]; exact hrec.1.1
  exact (hiff.mpr hA).unique hv hv_card

/-- Equivalence between unique solvability of the DE-Nyström equation and the projected
DE-collocation equation, together with the identities $v = \mathcal{P}_N^{\mathrm{DE}} w$ and
$w = g + (\mathcal{V}_N^{\mathrm{DE}} + \mathcal{K}_N^{\mathrm{DE}}) v$. -/
theorem deNystrom_collocation_equiv {a b : ℝ} (hab : a < b) {k₁ k₂ : ℂ → ℂ → ℂ}
    (hk₁ : ContinuousOn (Function.uncurry k₁)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (hk₂ : ContinuousOn (Function.uncurry k₂)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)))
    (N : ℕ) {h : ℝ} (hh : 0 < h) (g : C(Set.Icc a b, ℂ)) :
    let P := projDECLM hab N hh
    let Kn := volterraDECLM hab k₁ hk₁ N hh + fredholmDECLM hab k₂ hk₂ N h
    ((∃! w : C(Set.Icc a b, ℂ), w - Kn w = g) ↔
      (∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g)) ∧
    (∀ (w v : C(Set.Icc a b, ℂ)), (∃! w' : C(Set.Icc a b, ℂ), w' - Kn w' = g) →
      w - Kn w = g → v - P (Kn v) = P g → v = P w ∧ w = g + Kn v) := by
  intro P Kn
  have hPK : Kn.comp P = Kn := by
    dsimp [P, Kn]; rw [projDECLM_def, volterraDECLM_def, fredholmDECLM_def]
    exact discreteNystrom_comp_genSincProjectorCLM hab (Sinc.continuous_deReal a b)
      (Sinc.deReal_mem_Ioo hab) (fun _ ↦ Sinc.deReal_deInv hab) (Sinc.deInv_deReal hab)
      (Sinc.tendsto_deInv_nhdsGT hab) (Sinc.tendsto_deInv_nhdsLT hab) (Sinc.deDeriv a b)
      k₁ k₂ hk₁ hk₂ N hh
  exact ⟨ContinuousLinearMap.existsUnique_sub_eq_iff_collocation hPK g,
    fun _ _ huniq hw hv ↦
      ContinuousLinearMap.collocation_eq_proj_and_nystrom_eq_of_existsUnique hPK huniq hw hv⟩

/-! ### 5. Main DE-Sinc Collocation Convergence Theorem -/

/-- Main DE-Sinc collocation convergence theorem: under uniform $\mathbf{HC}$ and left
$\mathbf{M}_\alpha$ regularity on `StripClosure d` ($0 < \alpha \le 1$, $0 < d < \pi / 2$)
and trivial homogeneous kernel on $C([a, b], \mathbb{C})$, the Volterra–Fredholm equation has a
unique solution $u \in \mathbf{M}_\alpha(\psi^{\mathrm{DE}}(\mathcal{D}_d))$, and for all
sufficiently large $N$ with $h = \log(2 d N / \alpha) / N$, the collocation matrix
$I_n - V_n^{\mathrm{DE}} - K_n^{\mathrm{DE}}$ is invertible and the synthesized DE-Sinc
approximation satisfies
$\|u - v_N^{\mathrm{DE}}\|_{C([a,b])} \le C e^{-\pi d N / \log(2 d N / \alpha)}$. -/
theorem deSincCollocation_convergence {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k₁ k₂ : StripClosure d → StripClosure d → ℂ}
    (hk₁ : IsUniformDEKernelHC d k₁) (hk₂ : IsUniformDEKernelHC d k₂)
    (hk₁_α : IsUniformLeftDEMAlpha a b α d k₁)
    (hk₂_α : IsUniformLeftDEMAlpha a b α d k₂)
    {g : StripClosure d → ℂ} (hg : IsMemDEMAlpha a b α d g)
    (hinj : ∀ f : C(Set.Icc a b, ℂ),
      f - (volterraOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₁)
              (hk₁.continuousOn_restrictDEKernel hab hd0.le) +
            fredholmOpIcc a b hab.le (restrictDEKernel a b d hab hd0.le k₂)
              (hk₂.continuousOn_restrictDEKernel hab hd0.le)) f = 0 → f = 0) :
    let k₁' := restrictDEKernel a b d hab hd0.le k₁
    let k₂' := restrictDEKernel a b d hab hd0.le k₂
    let hk₁' := hk₁.continuousOn_restrictDEKernel hab hd0.le
    let hk₂' := hk₂.continuousOn_restrictDEKernel hab hd0.le
    let g_icc := restrictStripToIcc hab hd0.le hg.isMemStripHC.continuous
    ∃ (u_icc : C(Set.Icc a b, ℂ)) (u_hc : StripHCSpace d),
      (IsVFIESolutionIcc a b hab.le k₁' k₂' hk₁' hk₂' g_icc u_icc ∧
        ∀ u' : C(Set.Icc a b, ℂ),
          IsVFIESolutionIcc a b hab.le k₁' k₂' hk₁' hk₂' g_icc u' → u' = u_icc) ∧
      u_hc.MemDEMAlpha a b α ∧ restrictDEIccCLM hab hd0.le u_hc = u_icc ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ 1 < 2 * d * N₀ / α ∧ ∃ C > 0, ∀ N ≥ N₀,
        let h := deStepSize d α N
        ∀ hh : 0 < h,
          let A := volterraDEMatrix a b k₁' N h + fredholmDEMatrix a b k₂' N h
          IsUnit (1 - A) ∧
            ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
              (1 - A) *ᵥ c =
                  (fun i ↦ g_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo hab) N h i)) →
                ‖u_icc - vDEApprox hab N hh c‖ ≤
                  C * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
  intro k₁' k₂' hk₁' hk₂' g_icc
  set g_hc : StripHCSpace d := mkStripHCSpace hd0 hg.isMemStripHC
  have hg_rest : restrictDEIccCLM hab hd0.le g_hc = g_icc := by
    ext t; rw [restrictDEIccCLM_apply, restrictStripToIcc_apply, mkStripHCSpace_apply]
  have hg_malpha : g_hc.MemDEMAlpha a b α :=
    (mkStripHCSpace_memDEMAlpha_iff hd0 hg.isMemStripHC).mpr hg
  set u_hc : StripHCSpace d := (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj).symm g_hc
  have hu_hc_eq : u_hc - volterraStripCLM hab hd0 hdπ hk₁ u_hc -
      fredholmStripCLM hab hd0 hdπ hk₂ u_hc = g_hc := by
    have := (oneSubVFIEStripCLEOfIcc hab hd0 hdπ hk₁ hk₂ hinj).apply_symm_apply g_hc
    rwa [oneSubVFIEStripCLEOfIcc_apply] at this
  have hu_malpha : u_hc.MemDEMAlpha a b α :=
    memDEMAlpha_of_vfie_strip_eq hα0 hα1 hab hd0 hdπ hk₁ hk₂ hk₁_α hk₂_α hg_malpha hu_hc_eq
  set u_icc : C(Set.Icc a b, ℂ) := restrictDEIccCLM hab hd0.le u_hc
  have hu_icc_sol : IsVFIESolutionIcc a b hab.le k₁' k₂' hk₁' hk₂' g_icc u_icc := by
    rw [← hg_rest]
    exact (restrictDEIccCLM_eq_unique_vfie_icc hab hd0 hdπ hk₁ hk₂ hinj hu_hc_eq).1
  have hu_icc_uniq : ∀ u' : C(Set.Icc a b, ℂ),
      IsVFIESolutionIcc a b hab.le k₁' k₂' hk₁' hk₂' g_icc u' → u' = u_icc := by
    obtain ⟨_, _, huniq⟩ := existsUnique_vfie_icc hab.le hk₁' hk₂' hinj g_icc
    exact fun u' hu' ↦ (huniq u' hu').trans (huniq u_icc hu_icc_sol).symm
  have hu_dem : IsMemDEMAlpha a b α d ⇑u_hc.1 :=
    u_hc.memDEMAlpha_iff_isMemDEMAlpha.mp hu_malpha
  have hu_rest_eq : restrictStripToIcc hab hd0.le hu_dem.isMemStripHC.continuous = u_icc := by
    ext t; rw [restrictStripToIcc_apply, restrictDEIccCLM_apply]
  obtain ⟨C_p, hCp, hproj⟩ := norm_sub_projDECLM_le hab hα0 hα1 hd0 hdπ hu_dem
  obtain ⟨C_leb, hCleb, hleb⟩ := exists_opNorm_projDECLM_le_log
  obtain ⟨N₀, hN₀, hN₀_log, C_n, hCn, hnyst⟩ :=
    deNystrom_error_le hab hα0 hα1 hd0 hdπ hk₁ hk₂ hinj g_hc
  set M_log : ℝ := 4 * Real.sqrt 2 * Real.sqrt (2 * d / α)
  set C_tot : ℝ := C_p + C_leb * C_n * M_log
  refine ⟨u_icc, u_hc, ⟨hu_icc_sol, hu_icc_uniq⟩, hu_malpha, rfl,
    N₀, hN₀, hN₀_log, C_tot, by positivity, fun N hN hh ↦ ?_⟩
  set h := deStepSize d α N
  set Kn := volterraDECLM hab k₁' hk₁' N hh + fredholmDECLM hab k₂' hk₂' N h
  set P := projDECLM hab N hh
  set A := volterraDEMatrix a b k₁' N h + fredholmDEMatrix a b k₂' N h
  have hN1 : 1 ≤ N := hN₀.trans hN
  have hlog : 1 < 2 * d * N / α :=
    hN₀_log.trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)) hα0.le)
  have hny := hnyst N hN hh; rw [hg_rest] at hny
  obtain ⟨huniq_w, herr_w⟩ := hny
  have heq_nc := deNystrom_collocation_equiv hab hk₁' hk₂' N hh g_icc
  have heq_cs := deCollocation_system_equiv hab hk₁' hk₂' N hh g_icc
  have huniq_v : ∃! v : C(Set.Icc a b, ℂ), v - P (Kn v) = P g_icc := heq_nc.1.mp huniq_w
  have hA : IsUnit (1 - A) := heq_cs.2.1.mp huniq_v
  refine ⟨hA, fun c hc ↦ ?_⟩
  obtain ⟨v, hv, _⟩ := huniq_v
  obtain ⟨w, hw⟩ := huniq_w.exists
  have hvp : v = P w := (heq_nc.2 w v huniq_w hw hv).1
  have htri : ‖u_icc - vDEApprox hab N hh c‖ ≤ ‖u_icc - P u_icc‖ + ‖P‖ * ‖u_icc - w‖ := by
    rw [← heq_cs.2.2 v c hA hv hc]
    exact ContinuousLinearMap.norm_sub_collocation_le P u_icc hvp
  have hp1 : ‖u_icc - P u_icc‖ ≤ C_p * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    simpa [hu_rest_eq, P, h] using hproj N hN1 hlog hh
  have hp2 : ‖P‖ ≤ C_leb * Real.log ((N : ℝ) + 1) := hleb hab hN1 hh
  have hp3 := herr_w w hw
  have hmlog : Real.log ((N : ℝ) + 1) * (Real.log (2 * d * N / α) / N) ≤ M_log := by
    rw [← deStepSize_def d α N]; exact log_mul_deStepSize_le hd0 hα0 hN1 hlog
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hprod : ‖P‖ * ‖u_icc - w‖ ≤
      C_leb * C_n * M_log * Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) := by
    have hmul := mul_le_mul hp2 hp3 (norm_nonneg _) (by positivity)
    rw [show (C_leb * Real.log ((N : ℝ) + 1)) * (C_n * (Real.log (2 * d * N / α) / N) *
        Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α))) =
        C_leb * C_n * (Real.log ((N : ℝ) + 1) * (Real.log (2 * d * N / α) / N)) *
          Real.exp (-Real.pi * d * N / Real.log (2 * d * N / α)) by ring] at hmul
    exact hmul.trans (by gcongr)
  exact (htri.trans (add_le_add hp1 hprod)).trans_eq (by dsimp [C_tot]; ring)

end Papers.arxiv_2503_11569
