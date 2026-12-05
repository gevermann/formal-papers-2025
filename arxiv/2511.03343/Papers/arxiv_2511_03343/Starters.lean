module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Walsken, Matthias Ehrhardt, Pavel
   Petrov, "A Spectral Split-Step Padé Method for Guided Wave Propagation", arXiv:2511.03343
   (v1), https://arxiv.org/abs/2511.03343. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Initial Conditions (Starters) for Guided Wave Propagation

Lean 4 formalization of the initial-condition starters from Daniel Walsken, Matthias Ehrhardt, and
Pavel Petrov, *A Spectral Split-Step Padé Method for Guided Wave Propagation* (`arXiv:2511.03343v1`,
<https://arxiv.org/abs/2511.03343>). All proofs rely only on standard Lean axioms.

## Main declarations

- **Normal-Mode Sturm–Liouville Problem and Modal Starter**:
  - `Papers.«arxiv-2511.03343».IsSturmLiouvilleDirichletMode`: depth Sturm–Liouville eigenvalue
    problem on $[0, H]$ with homogeneous Dirichlet boundary conditions.
  - `Papers.«arxiv-2511.03343».isovelModeFun`,
    `Papers.«arxiv-2511.03343».isovelModeWavenumber`,
    `Papers.«arxiv-2511.03343».isovelModeWavenumber_pos`,
    `Papers.«arxiv-2511.03343».isSturmLiouvilleDirichletMode_isovelModeFun`,
    `Papers.«arxiv-2511.03343».integral_isovelModeFun_mul`: exact $L^2(0, H)$-orthonormal Dirichlet
    eigenmodes for an isovelocity waveguide.
  - `Papers.«arxiv-2511.03343».normalModeStarter`,
    `Papers.«arxiv-2511.03343».normalModeStarter_zero_bc`,
    `Papers.«arxiv-2511.03343».normalModeStarter_zero_bc_of_modes`: finite modal point-source
    starter and preservation of homogeneous Dirichlet boundary conditions.
- **Greene's Source Starter**:
  - `Papers.«arxiv-2511.03343».greeneStarter`,
    `Papers.«arxiv-2511.03343».greeneStarter_symm`,
    `Papers.«arxiv-2511.03343».greeneStarter_self`,
    `Papers.«arxiv-2511.03343».contDiff_greeneStarter`,
    `Papers.«arxiv-2511.03343».greeneStarter_eq_zero_iff`,
    `Papers.«arxiv-2511.03343».memLp_greeneStarter`: symmetry, peak value, smoothness, exact zero
    locus, and $L^2(\mathbb{R})$ integrability.

## Source correspondence

- Section 3.2 (normal-mode starter, Sturm–Liouville problem, and Greene's source
  `\label{eq:Greene}`): `IsSturmLiouvilleDirichletMode`, `isovelModeFun`, `isovelModeWavenumber`,
  `normalModeStarter`, and `greeneStarter`.

## Formalization notes

- Section 3.2 (Sturm–Liouville eigenvalue equation): the paper writes
  $\partial_z^2 \Psi_m + [k^2(z) + \kappa^2] \Psi_m = 0$; standard separation of variables for
  $\partial_r^2 u + \partial_z^2 u + k^2(z) u = 0$ with $u(r, z) = e^{i \kappa r} \Psi(z)$
  gives $\partial_z^2 \Psi_m + [k^2(z) - \kappa^2] \Psi_m = 0$, formalized in
  `IsSturmLiouvilleDirichletMode`.
- Section 3.2 (`\label{eq:Greene}`): the Gaussian exponent is printed as
  $-k^2 (z - z_s) / 3.0512$ without squaring $(z - z_s)$ and without the subscript on $k_0$;
  `greeneStarter` formalizes the standard quadratic-exponent Greene starter
  $\sqrt{k_0}\,[1.4467 - 0.4201\,k_0^2 (z - z_s)^2]\,\exp(-k_0^2 (z - z_s)^2 / 3.0512)$, which
  is symmetric about $z_s$ and square-integrable on $\mathbb{R}$.
-/

public section

namespace Papers.arxiv_2511_03343

open scoped ContDiff

/-! ### Normal-Mode Sturm–Liouville Problem and Modal Starter -/

/-- The homogeneous Dirichlet Sturm–Liouville eigenvalue condition on `[0, H]`: `ψ` is `C^2`,
vanishes at `z = 0` and `z = H`, and satisfies `ψ'' + (k(z)^2 - κ^2) * ψ = 0` on `Set.Icc 0 H`. -/
def IsSturmLiouvilleDirichletMode (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) : Prop :=
  ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
    ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 - κ ^ 2) * ψ z = 0

/-- Unfolding equation for `IsSturmLiouvilleDirichletMode`. -/
theorem isSturmLiouvilleDirichletMode_def (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) :
    IsSturmLiouvilleDirichletMode H k ψ κ =
      (ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
        ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 - κ ^ 2) * ψ z = 0) := by
  rfl

@[simp, grind =]
theorem isSturmLiouvilleDirichletMode_iff (H : ℝ) (k : ℝ → ℂ) (ψ : ℝ → ℂ) (κ : ℂ) :
    IsSturmLiouvilleDirichletMode H k ψ κ ↔
      ContDiff ℝ 2 ψ ∧ ψ 0 = 0 ∧ ψ H = 0 ∧
        ∀ z ∈ Set.Icc 0 H, iteratedDeriv 2 ψ z + (k z ^ 2 - κ ^ 2) * ψ z = 0 :=
  Iff.rfl

/-- Exact `L^2(0, H)`-normalized `m`-th Dirichlet sine eigenmode
`\sqrt(2 / H) * \sin((m + 1) * \pi * z / H)` on `[0, H]`. -/
noncomputable def isovelModeFun (H : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H)

/-- Function-level unfolding equation for `isovelModeFun`. -/
theorem isovelModeFun_def (H : ℝ) (m : ℕ) :
    isovelModeFun H m =
      fun z ↦ Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) := by
  rfl

@[simp, grind =]
theorem isovelModeFun_apply (H : ℝ) (m : ℕ) (z : ℝ) :
    isovelModeFun H m z = Real.sqrt (2 / H) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * z / H) := by
  rfl

/-- The isovelocity Dirichlet mode vanishes at `z = 0`. -/
theorem isovelModeFun_zero (H : ℝ) (m : ℕ) : isovelModeFun H m 0 = 0 := by
  simp

/-- The isovelocity Dirichlet mode vanishes at `z = H` whenever `H ≠ 0`. -/
theorem isovelModeFun_end {H : ℝ} (hH : H ≠ 0) (m : ℕ) : isovelModeFun H m H = 0 := by
  rw [isovelModeFun_apply, mul_div_cancel_right₀ _ hH, Real.sin_nat_mul_pi, mul_zero]

/-- Every isovelocity Dirichlet mode is infinitely differentiable on `ℝ`. -/
theorem contDiff_isovelModeFun (H : ℝ) (m : ℕ) : ContDiff ℝ ∞ (isovelModeFun H m) := by
  have hfun :
      isovelModeFun H m =
        fun z ↦ Real.sqrt (2 / H) * Real.sin ((((m + 1 : ℕ) : ℝ) * Real.pi / H) * z) := by
    ext z
    rw [isovelModeFun_apply]
    ring_nf
  rw [hfun]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Horizontal modal wavenumber `\sqrt(k_0^2 - ((m + 1) * \pi / H)^2)` of the `m`-th mode in
an isovelocity waveguide of depth `H` and reference wavenumber `k_0`. -/
noncomputable def isovelModeWavenumber (k₀ H : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2)

/-- Function-level unfolding equation for `isovelModeWavenumber`. -/
theorem isovelModeWavenumber_def (k₀ H : ℝ) :
    isovelModeWavenumber k₀ H =
      fun m ↦ Real.sqrt (k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2) := by
  rfl

@[simp, grind =]
theorem isovelModeWavenumber_apply (k₀ H : ℝ) (m : ℕ) :
    isovelModeWavenumber k₀ H m = Real.sqrt (k₀ ^ 2 - (((m + 1 : ℕ) : ℝ) * Real.pi / H) ^ 2) := by
  rfl

/-- Propagating isovelocity modes have strictly positive horizontal wavenumber when
`(m + 1) * \pi / H < k_0` and `0 < H`. -/
theorem isovelModeWavenumber_pos {k₀ H : ℝ} {m : ℕ} (hH : 0 < H)
    (hm : ((m + 1 : ℕ) : ℝ) * Real.pi / H < k₀) :
    0 < isovelModeWavenumber k₀ H m := by
  rw [isovelModeWavenumber_apply, Real.sqrt_pos, sub_pos]
  have ha_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.pi / H := by positivity
  nlinarith

/-- Every propagating or cutoff isovelocity mode `isovelModeFun H m` solves the Dirichlet
Sturm–Liouville problem with constant `k₀` and eigenvalue `isovelModeWavenumber k₀ H m`. -/
theorem isSturmLiouvilleDirichletMode_isovelModeFun {k₀ H : ℝ} {m : ℕ} (hH : 0 < H)
    (hm : ((m + 1 : ℕ) : ℝ) * Real.pi / H ≤ k₀) :
    IsSturmLiouvilleDirichletMode H (fun _ ↦ (k₀ : ℂ)) (fun z ↦ (isovelModeFun H m z : ℂ))
      (isovelModeWavenumber k₀ H m : ℂ) := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  let c : ℝ := Real.sqrt (2 / H)
  have hc_cd : ContDiff ℝ ∞ (fun z ↦ (isovelModeFun H m z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_isovelModeFun H m)
  have h0 : (isovelModeFun H m 0 : ℂ) = 0 := by
    rw [isovelModeFun_zero, Complex.ofReal_zero]
  have hEnd : (isovelModeFun H m H : ℂ) = 0 := by
    rw [isovelModeFun_end hH.ne', Complex.ofReal_zero]
  have hd1 : ∀ z : ℝ,
      HasDerivAt (fun x ↦ (isovelModeFun H m x : ℂ))
        ((c * a * Real.cos (a * z) : ℝ) : ℂ) z := by
    intro z
    have hz : HasDerivAt (fun x ↦ a * x) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hsin : HasDerivAt (fun x ↦ c * Real.sin (a * x)) (c * (Real.cos (a * z) * a)) z :=
      ((Real.hasDerivAt_sin (a * z)).comp z hz).const_mul c
    have hfun : (fun x ↦ c * Real.sin (a * x)) = isovelModeFun H m := by
      ext x
      rw [isovelModeFun_apply]
      simp only [c, a]
      ring_nf
    rw [hfun] at hsin
    have hmul : c * (Real.cos (a * z) * a) = c * a * Real.cos (a * z) := by ring
    rw [hmul] at hsin
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hsin
  have hderiv1 :
      deriv (fun x ↦ (isovelModeFun H m x : ℂ)) =
        fun z ↦ ((c * a * Real.cos (a * z) : ℝ) : ℂ) :=
    funext fun z ↦ (hd1 z).deriv
  have hd2 : ∀ z : ℝ,
      HasDerivAt (fun x ↦ ((c * a * Real.cos (a * x) : ℝ) : ℂ))
        ((-(a ^ 2) * isovelModeFun H m z : ℝ) : ℂ) z := by
    intro z
    have hz : HasDerivAt (fun x ↦ a * x) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    have hcos :
        HasDerivAt (fun x ↦ c * a * Real.cos (a * x))
          (c * a * (-Real.sin (a * z) * a)) z :=
      ((Real.hasDerivAt_cos (a * z)).comp z hz).const_mul (c * a)
    have hval : c * a * (-Real.sin (a * z) * a) = -(a ^ 2) * isovelModeFun H m z := by
      rw [isovelModeFun_apply]
      simp only [c, a]
      ring_nf
    rw [hval] at hcos
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hcos
  have hκsq : 0 ≤ k₀ ^ 2 - a ^ 2 := by
    have ha_nonneg : 0 ≤ a := by positivity
    nlinarith
  refine ⟨hc_cd.of_le (by simp), h0, hEnd, fun z _ ↦ ?_⟩
  have hiter :
      iteratedDeriv 2 (fun x ↦ (isovelModeFun H m x : ℂ)) z =
        ((-(a ^ 2) * isovelModeFun H m z : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hderiv1]
    exact (hd2 z).deriv
  rw [hiter]
  have hreal_sq : (isovelModeWavenumber k₀ H m) ^ 2 = k₀ ^ 2 - a ^ 2 := by
    rw [isovelModeWavenumber_apply, Real.sq_sqrt hκsq]
  have hC_sq : (isovelModeWavenumber k₀ H m : ℂ) ^ 2 = (k₀ : ℂ) ^ 2 - (a : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, hreal_sq, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  rw [hC_sq]
  push_cast
  ring

/-- `L^2(0, H)` orthonormality of the exact isovelocity Dirichlet eigenmodes. -/
theorem integral_isovelModeFun_mul {H : ℝ} (hH : 0 < H) (m n : ℕ) :
    ∫ z in (0 : ℝ)..H, isovelModeFun H m z * isovelModeFun H n z = if m = n then 1 else 0 := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ) * Real.pi / H
  let b : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / H
  have ha_ne : a ≠ 0 := by positivity
  have hsqrt : Real.sqrt (2 / H) * Real.sqrt (2 / H) = 2 / H := Real.mul_self_sqrt (by positivity)
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    have hfun :
        (fun z ↦ isovelModeFun H m z * isovelModeFun H m z) =
          fun z ↦ (2 / H) * Real.sin (a * z) ^ 2 := by
      ext z
      calc
        isovelModeFun H m z * isovelModeFun H m z
            = (Real.sqrt (2 / H) * Real.sqrt (2 / H)) *
                (Real.sin (a * z) * Real.sin (a * z)) := by
              rw [isovelModeFun_apply]
              simp only [a]
              ring_nf
        _ = (2 / H) * Real.sin (a * z) ^ 2 := by rw [hsqrt, sq]
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u ^ 2) ha_ne]
    have ha0 : a * 0 = 0 := mul_zero a
    have haH : a * H = ((m + 1 : ℕ) : ℝ) * Real.pi := div_mul_cancel₀ _ hH.ne'
    rw [ha0, haH, integral_sin_sq, Real.sin_zero, Real.sin_nat_mul_pi]
    simp only [zero_mul, sub_zero, zero_add, smul_eq_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [a]
    field_simp [hH.ne', Real.pi_ne_zero, hm_ne]
  · simp only [hmn, ↓reduceIte]
    have hfun :
        (fun z ↦ isovelModeFun H m z * isovelModeFun H n z) =
          fun z ↦ (1 / H) * (Real.cos ((a - b) * z) - Real.cos ((a + b) * z)) := by
      ext z
      have htrig := Real.two_mul_sin_mul_sin (a * z) (b * z)
      have hsub : a * z - b * z = (a - b) * z := by ring
      have hadd : a * z + b * z = (a + b) * z := by ring
      rw [hsub, hadd] at htrig
      calc
        isovelModeFun H m z * isovelModeFun H n z
            = (Real.sqrt (2 / H) * Real.sqrt (2 / H)) *
                (Real.sin (a * z) * Real.sin (b * z)) := by
              rw [isovelModeFun_apply, isovelModeFun_apply]
              simp only [a, b]
              ring_nf
        _ = (2 / H) * (Real.sin (a * z) * Real.sin (b * z)) := by rw [hsqrt]
        _ = (1 / H) * (2 * Real.sin (a * z) * Real.sin (b * z)) := by ring
        _ = (1 / H) * (Real.cos ((a - b) * z) - Real.cos ((a + b) * z)) := by rw [htrig]
    have hc_int : ∀ c : ℝ, c ≠ 0 →
        ∫ z in (0 : ℝ)..H, Real.cos (c * z) = c⁻¹ * Real.sin (c * H) := by
      intro c hc
      rw [intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero, integral_cos,
        Real.sin_zero, sub_zero, smul_eq_mul]
    have hab_sub : a - b ≠ 0 := by
      intro h
      have h' : ((m + 1 : ℕ) : ℝ) * Real.pi / H = ((n + 1 : ℕ) : ℝ) * Real.pi / H :=
        sub_eq_zero.mp h
      have h'' : ((m + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        have := congrArg (fun x ↦ x * H / Real.pi) h'
        simpa [hH.ne', Real.pi_ne_zero] using this
      exact hmn (Nat.succ.inj (Nat.cast_injective h''))
    have hab_add : a + b ≠ 0 := by positivity
    have hint1 : IntervalIntegrable (fun z ↦ Real.cos ((a - b) * z)) MeasureTheory.volume 0 H :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 H
    have hint2 : IntervalIntegrable (fun z ↦ Real.cos ((a + b) * z)) MeasureTheory.volume 0 H :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 H
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      hc_int (a - b) hab_sub, hc_int (a + b) hab_add]
    have hsin1 : Real.sin ((a - b) * H) = 0 := by
      have harg : (a - b) * H = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi := by
        simp only [a, b, Int.cast_sub, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
        field_simp [hH.ne']
        ring
      rw [harg, Real.sin_int_mul_pi]
    have hsin2 : Real.sin ((a + b) * H) = 0 := by
      have harg : (a + b) * H = ((m + n + 2 : ℕ) : ℝ) * Real.pi := by
        simp only [a, b, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hH.ne']
        ring
      rw [harg, Real.sin_nat_mul_pi]
    rw [hsin1, hsin2]
    simp

/-- Finite normal-mode point-source starter
`\sqrt(2 * \pi) * \sum_{m < M} (\Psi_m(z_s) * \Psi_m(z)) / \sqrt(\kappa_m)`
for a source at depth `z_s`. -/
noncomputable def normalModeStarter (M : ℕ) (Ψ : ℕ → ℝ → ℂ) (κ : ℕ → ℂ) (z_s z : ℝ) : ℂ :=
  Complex.ofReal (Real.sqrt (2 * Real.pi)) *
    ∑ m ∈ Finset.range M, (Ψ m z_s * Ψ m z) / Complex.sqrt (κ m)

/-- Function-level unfolding equation for `normalModeStarter`. -/
theorem normalModeStarter_def (M : ℕ) (Ψ : ℕ → ℝ → ℂ) (κ : ℕ → ℂ) (z_s : ℝ) :
    normalModeStarter M Ψ κ z_s =
      fun z ↦ Complex.ofReal (Real.sqrt (2 * Real.pi)) *
        ∑ m ∈ Finset.range M, (Ψ m z_s * Ψ m z) / Complex.sqrt (κ m) := by
  rfl

@[simp, grind =]
theorem normalModeStarter_apply (M : ℕ) (Ψ : ℕ → ℝ → ℂ) (κ : ℕ → ℂ) (z_s z : ℝ) :
    normalModeStarter M Ψ κ z_s z =
      Complex.ofReal (Real.sqrt (2 * Real.pi)) *
        ∑ m ∈ Finset.range M, (Ψ m z_s * Ψ m z) / Complex.sqrt (κ m) := by
  rfl

/-- If each mode `Ψ m` satisfies homogeneous Dirichlet boundary conditions at `0` and `H`, then
so does the finite modal starter `normalModeStarter`. -/
theorem normalModeStarter_zero_bc {M : ℕ} {Ψ : ℕ → ℝ → ℂ} {κ : ℕ → ℂ} {H z_s : ℝ}
    (hbc : ∀ m ∈ Finset.range M, Ψ m 0 = 0 ∧ Ψ m H = 0) :
    normalModeStarter M Ψ κ z_s 0 = 0 ∧ normalModeStarter M Ψ κ z_s H = 0 := by
  constructor
  · simp only [normalModeStarter_apply]
    rw [Finset.sum_eq_zero, mul_zero]
    intro m hm
    rw [(hbc m hm).1, mul_zero, zero_div]
  · simp only [normalModeStarter_apply]
    rw [Finset.sum_eq_zero, mul_zero]
    intro m hm
    rw [(hbc m hm).2, mul_zero, zero_div]

/-- A finite modal starter built from Dirichlet Sturm–Liouville modes satisfies the homogeneous
Dirichlet boundary conditions at `0` and `H`. -/
theorem normalModeStarter_zero_bc_of_modes {M : ℕ} {Ψ : ℕ → ℝ → ℂ} {κ : ℕ → ℂ} {k : ℝ → ℂ}
    {H z_s : ℝ} (hmodes : ∀ m ∈ Finset.range M, IsSturmLiouvilleDirichletMode H k (Ψ m) (κ m)) :
    normalModeStarter M Ψ κ z_s 0 = 0 ∧ normalModeStarter M Ψ κ z_s H = 0 :=
  normalModeStarter_zero_bc fun m hm ↦
    ⟨(isSturmLiouvilleDirichletMode_iff H k (Ψ m) (κ m)).mp (hmodes m hm) |>.2.1,
     (isSturmLiouvilleDirichletMode_iff H k (Ψ m) (κ m)).mp (hmodes m hm) |>.2.2.1⟩

/-! ### Greene's Source Starter -/

/-- Greene's analytical wide-angle Gaussian source starter
`\sqrt(k_0) * (1.4467 - 0.4201 * k_0^2 * (z - z_s)^2) * \exp(-k_0^2 * (z - z_s)^2 / 3.0512)`
with reference wavenumber `k_0` and source depth `z_s`. -/
noncomputable def greeneStarter (k₀ z_s z : ℝ) : ℝ :=
  Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
    Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512)

/-- Function-level unfolding equation for `greeneStarter`. -/
theorem greeneStarter_def (k₀ z_s : ℝ) :
    greeneStarter k₀ z_s =
      fun z ↦ Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
        Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512) := by
  rfl

@[simp, grind =]
theorem greeneStarter_apply (k₀ z_s z : ℝ) :
    greeneStarter k₀ z_s z =
      Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2) *
        Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512) := by
  rfl

/-- Symmetry of Greene's starter about the source depth `z_s`. -/
theorem greeneStarter_symm (k₀ z_s δ : ℝ) :
    greeneStarter k₀ z_s (z_s - δ) = greeneStarter k₀ z_s (z_s + δ) := by
  simp only [greeneStarter_apply]
  ring_nf

/-- Value of Greene's starter at the source depth `z = z_s`. -/
theorem greeneStarter_self (k₀ z_s : ℝ) :
    greeneStarter k₀ z_s z_s = 1.4467 * Real.sqrt k₀ := by
  simp only [greeneStarter_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, zero_div, Real.exp_zero, mul_one]
  ring

/-- Greene's starter is infinitely differentiable on `ℝ`. -/
theorem contDiff_greeneStarter (k₀ z_s : ℝ) : ContDiff ℝ ∞ (greeneStarter k₀ z_s) := by
  rw [greeneStarter_def]
  have hpoly : ContDiff ℝ ∞ (fun z : ℝ ↦
      Real.sqrt k₀ * (1.4467 - 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2)) :=
    contDiff_const.mul
      (contDiff_const.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))
  have hexp : ContDiff ℝ ∞ (fun z : ℝ ↦ Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512)) :=
    Real.contDiff_exp.comp
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)).div_const _)
  exact hpoly.mul hexp

/-- For `0 < k_0`, Greene's starter vanishes precisely when
`(z - z_s)^2 = 1.4467 / (0.4201 * k_0^2)`. -/
theorem greeneStarter_eq_zero_iff {k₀ : ℝ} (hk₀ : 0 < k₀) (z_s z : ℝ) :
    greeneStarter k₀ z_s z = 0 ↔ (z - z_s) ^ 2 = 1.4467 / (0.4201 * k₀ ^ 2) := by
  rw [greeneStarter_apply, mul_eq_zero, mul_eq_zero]
  have hsqrt : Real.sqrt k₀ ≠ 0 := (Real.sqrt_pos.mpr hk₀).ne'
  have hexp : Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512) ≠ 0 := Real.exp_ne_zero _
  have hden : 0.4201 * k₀ ^ 2 ≠ 0 := by positivity
  simp only [hsqrt, false_or, hexp, or_false]
  constructor
  · intro h
    have h1 : 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2 = 1.4467 := by linarith
    exact (eq_div_iff hden).mpr (by linarith)
  · intro h
    have h1 : 0.4201 * k₀ ^ 2 * (z - z_s) ^ 2 = 1.4467 := by
      rw [mul_comm, h, div_mul_cancel₀ _ hden]
    linarith

/-- For nonzero reference wavenumber `k_0 ≠ 0`, Greene's starter is square-integrable on `ℝ`. -/
theorem memLp_greeneStarter {k₀ : ℝ} (hk₀ : k₀ ≠ 0) (z_s : ℝ) :
    MeasureTheory.MemLp (greeneStarter k₀ z_s) 2 MeasureTheory.volume := by
  refine (MeasureTheory.memLp_two_iff_integrable_sq
    (contDiff_greeneStarter k₀ z_s).continuous.aestronglyMeasurable).2 ?_
  let b : ℝ := 2 * k₀ ^ 2 / 3.0512
  have hb : 0 < b := by
    have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
    positivity
  let g : ℝ → ℝ := fun u ↦
    (Real.sqrt k₀ ^ 2 * 1.4467 ^ 2) * (u ^ (0 : ℝ) * Real.exp (-b * u ^ 2)) -
      (2 * Real.sqrt k₀ ^ 2 * 1.4467 * 0.4201 * k₀ ^ 2) * (u ^ (2 : ℝ) * Real.exp (-b * u ^ 2)) +
      (Real.sqrt k₀ ^ 2 * (0.4201 * k₀ ^ 2) ^ 2) * (u ^ (4 : ℝ) * Real.exp (-b * u ^ 2))
  have hg_int : MeasureTheory.Integrable g MeasureTheory.volume := by
    have h0 : MeasureTheory.Integrable (fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-b * u ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num)
    have h2 : MeasureTheory.Integrable (fun u : ℝ ↦ u ^ (2 : ℝ) * Real.exp (-b * u ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num)
    have h4 : MeasureTheory.Integrable (fun u : ℝ ↦ u ^ (4 : ℝ) * Real.exp (-b * u ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num)
    exact ((h0.const_mul _).sub (h2.const_mul _)).add (h4.const_mul _)
  have hshift : MeasureTheory.Integrable (fun z ↦ g (z - z_s)) MeasureTheory.volume :=
    hg_int.comp_sub_right z_s
  refine hshift.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  have hexp_sq :
      Real.exp (-k₀ ^ 2 * (z - z_s) ^ 2 / 3.0512) ^ 2 = Real.exp (-b * (z - z_s) ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [b]
    ring
  have hrpow0 : (z - z_s) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have hrpow2 : (z - z_s) ^ (2 : ℝ) = (z - z_s) ^ 2 := by simp
  have hrpow4 : (z - z_s) ^ (4 : ℝ) = (z - z_s) ^ 4 := by simp
  dsimp only [g]
  rw [hrpow0, hrpow2, hrpow4, greeneStarter_apply, mul_pow, mul_pow, hexp_sq]
  ring

end Papers.arxiv_2511_03343
