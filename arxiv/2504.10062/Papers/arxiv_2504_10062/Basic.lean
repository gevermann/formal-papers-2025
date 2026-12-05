module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.BestApproximant

/-!
# Sections 1–2: Unitary Best Approximation, Phase Error, and Convergence

This module formalizes Sections 1 and 2 (`prop:convergence` and `prop:aprxandphaseerr`) of
Tobias Jawecki, *"Computing the unitary best approximant to the exponential function"*
(`arXiv:2504.10062`), using the canonical imaginary-axis unitary rational carrier
`RatFunc.unitaryRatSet` and canonical selector `RatFunc.unitaryBestApproximant`.

## Source correspondence

`manuscript.tex`:
* Eq. `(1.1)`–`(1.2)` & `(2.3a)`–`(2.3c)`: `Papers.arxiv_2504_10062.IsUnitaryBestApproximant`,
  `Papers.arxiv_2504_10062.unitaryBestApproximant_submaximal`,
  `Papers.arxiv_2504_10062.unitaryBestApproximant_equiosc_and_interp`.
* Remark `\label{rmk:approxww}`: `Papers.arxiv_2504_10062.rmk_approxww`.
* Eq. `(2.1)`–`(2.2)` & Remark `\label{eq:phaseerrangle}`:
  `Papers.arxiv_2504_10062.norm_sub_exp_le_two`,
  `Papers.arxiv_2504_10062.phaseFun_existsUnique`,
  `Papers.arxiv_2504_10062.eq_phaseerrangle`,
  `Papers.arxiv_2504_10062.phaseFun_nonunique_const_two_pi`,
  `Papers.arxiv_2504_10062.phaseFun_nonunique_at_error_eq_two`.
* Proposition `\label{prop:convergence}`: `Papers.arxiv_2504_10062.prop_convergence`.
* Proposition `\label{prop:aprxandphaseerr}`: `Papers.arxiv_2504_10062.prop_aprxandphaseerr_lt`,
  `Papers.arxiv_2504_10062.prop_aprxandphaseerr_localMaxOn`,
  `Papers.arxiv_2504_10062.prop_aprxandphaseerr_localMax`.

## Formalization Notes

* Line 250 (`prop:aprxandphaseerr`): the literal claim that local extrema of the phase error
  `g(x) - ω x` produce local maxima of the approximation error `|r(ix) - exp(iωx)|` fails at a
  positive local minimum of `g(x) - ω x`; the repaired exact criterion uses local maxima of the
  absolute phase error `|g(x) - ω x|` (`prop_aprxandphaseerr_localMaxOn` and
  `prop_aprxandphaseerr_localMax`). Counterexample formalized in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Real

/-! ### Unitary Best Approximation and Equioscillation Characterization -/

/-- A rational function `r` is a unitary best `(n, n)`-approximant at frequency `ω` if
`r ∈ RatFunc.unitaryRatSet n` minimizes `RatFunc.imagUniformError ω`. -/
def IsUnitaryBestApproximant (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) : Prop :=
  r ∈ RatFunc.unitaryRatSet n ∧ RatFunc.imagUniformError ω r = RatFunc.unitaryBestError n ω

@[simp]
theorem isUnitaryBestApproximant_iff (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) :
    IsUnitaryBestApproximant n ω r ↔
      r ∈ RatFunc.unitaryRatSet n ∧ RatFunc.imagUniformError ω r = RatFunc.unitaryBestError n ω :=
  Iff.rfl

/-- Every unitary rational function has pointwise error at most `2` on the imaginary axis. -/
theorem norm_sub_exp_le_two {r : RatFunc ℂ} (hr : r.IsImagUnitary) (ω x : ℝ) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ ≤ 2 := by
  have h1 : ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ = 1 := hr.norm_eval_imag x
  have h2 : ‖Complex.exp (Complex.I * ω * x)‖ = 1 := by
    rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖
      ≤ ‖r.eval (RingHom.id ℂ) (Complex.I * x)‖ + ‖Complex.exp (Complex.I * ω * x)‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [h1, h2]; norm_num

/-- For `0 ≤ ω < (n + 1) * π`, the unitary best approximant has sub-maximal error `< 2`. -/
theorem unitaryBestApproximant_submaximal {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) < 2 := by
  rw [RatFunc.imagUniformError_unitaryBestApproximant]
  exact RatFunc.unitaryBestError_lt_two hω0 hω_lt

/-- **Unitary best approximant characterization** (Equations `(1.2)` and `(2.3a)`–`(2.3c)`): for
`ω ∈ (0, (n + 1)π)`, `r̃ = RatFunc.unitaryBestApproximant n ω` is the unique non-degenerate unitary
best approximant, with endpoints `η_0 = -1`, `η_{2n+1} = 1`, alternating equioscillating phase
error, exact attainment locus `Set.range η` for the uniform approximation error, and interlaced
exponential interpolation nodes `x_j ∈ (η_j, η_{j+1})`. -/
theorem unitaryBestApproximant_equiosc_and_interp (n : ℕ) {ω : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) :
    let rBest := RatFunc.unitaryBestApproximant n ω
    IsUnitaryBestApproximant n ω rBest ∧
    ¬ RatFunc.IsDegenerateOfDeg n rBest ∧
    RatFunc.imagUniformError ω rBest < 2 ∧
    (∀ r', IsUnitaryBestApproximant n ω r' → r' = rBest) ∧
    ∃ (η : Fin (2 * n + 2) → ℝ) (x : Fin (2 * n + 1) → ℝ),
      StrictMono η ∧
      η 0 = -1 ∧
      η (Fin.last (2 * n + 1)) = 1 ∧
      (∀ j : Fin (2 * n + 2),
        RatFunc.phaseFun rBest (η j) - ω * η j =
          (-1 : ℝ) ^ (j : ℕ) * RatFunc.maxPhaseError ω rBest) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        ‖rBest.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖ =
          RatFunc.imagUniformError ω rBest ↔ t ∈ Set.range η) ∧
      (∀ j : Fin (2 * n + 1),
        η j.castSucc < x j ∧ x j < η j.succ ∧
        rBest.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) := by
  intro rBest
  have hrBest : rBest ∈ RatFunc.unitaryRatSet n :=
    RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω
  have huBest : rBest.IsImagUnitary := RatFunc.unitaryBestApproximant_isImagUnitary n ω
  have hlt : RatFunc.imagUniformError ω rBest < 2 := unitaryBestApproximant_submaximal hω0.le hω_lt
  obtain ⟨η, heq⟩ := RatFunc.unitaryBestApproximant_equioscillating n hω0 hω_lt
  obtain ⟨x, hx_inter, hx_int⟩ := heq.exists_interp_nodes hω0 huBest
  have hmono : StrictMono η := by
    have h := heq
    rw [RatFunc.isUnitaryPhaseEquioscillating_def] at h
    exact h.1
  have hvals : ∀ j : Fin (2 * n + 2),
      RatFunc.phaseFun rBest (η j) - ω * η j =
        (-1 : ℝ) ^ (j : ℕ) * RatFunc.maxPhaseError ω rBest := by
    have h := heq
    rw [RatFunc.isUnitaryPhaseEquioscillating_def] at h
    exact h.2.2
  refine ⟨⟨hrBest, RatFunc.imagUniformError_unitaryBestApproximant n ω⟩,
    RatFunc.unitaryBestApproximant_not_isDegenerateOfDeg n hω0 hω_lt, hlt,
    fun r' hr' ↦ RatFunc.unitaryBestApproximant_eq_of_minimizer hω0.le hω_lt hr'.1 hr'.2,
    η, x, hmono, heq.first_eq_neg_one hω0 hrBest, heq.last_eq_one hω0 hrBest, hvals, ?_,
    fun j ↦ ⟨(hx_inter j).1, (hx_inter j).2, hx_int j⟩⟩
  intro t ht
  rw [huBest.norm_sub_exp_eq_two_mul_sin_abs_phase hlt ht,
    huBest.imagUniformError_eq_two_mul_sin_maxPhaseError hlt]
  have ht_mem : |RatFunc.phaseFun rBest t - ω * t| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, abs_nonneg (RatFunc.phaseFun rBest t - ω * t)],
      by linarith [huBest.abs_phaseFun_sub_lt_pi hlt ht]⟩
  have hM_mem : RatFunc.maxPhaseError ω rBest / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, RatFunc.maxPhaseError_nonneg ω rBest],
      by linarith [huBest.maxPhaseError_lt_pi hlt]⟩
  rw [← heq.abs_phaseError_eq_iff_mem_range hω0 hrBest ht]
  constructor
  · intro hsin
    have hsin' : Real.sin (|RatFunc.phaseFun rBest t - ω * t| / 2) =
        Real.sin (RatFunc.maxPhaseError ω rBest / 2) := by linarith
    have hdiv := Real.strictMonoOn_sin.injOn ht_mem hM_mem hsin'
    linarith
  · intro he
    rw [he]

/-! ### Frequency Rescaling (`rmk:approxww`) and Phase Error Properties -/

/-- **Remark `rmk:approxww`**: rescaling `rHat(z) = r̃(z / ω)` maps the best approximation problem
on `i[-1, 1]` for `exp (ω ·)` equivalently onto `i[-ω, ω]` for `exp (·)`. -/
theorem rmk_approxww {n : ℕ} {ω : ℝ} (hω : 0 < ω) :
    let rHat := RatFunc.scaleReal ω⁻¹ (RatFunc.unitaryBestApproximant n ω)
    rHat ∈ RatFunc.unitaryRatSet n ∧
    sSup ((fun x : ℝ ↦
      ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
        Set.Icc (-ω) ω) =
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ∧
    ∀ r ∈ RatFunc.unitaryRatSet n,
      sSup ((fun x : ℝ ↦
        ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω) ω) ≤
      sSup ((fun x : ℝ ↦
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω) ω) := by
  intro rHat
  set rBest := RatFunc.unitaryBestApproximant n ω
  have hrBest : rBest ∈ RatFunc.unitaryRatSet n :=
    RatFunc.unitaryBestApproximant_mem_unitaryRatSet n ω
  have huBest : rBest.IsImagUnitary := RatFunc.unitaryBestApproximant_isImagUnitary n ω
  have hrHat : rHat ∈ RatFunc.unitaryRatSet n := RatFunc.scaleReal_mem_unitaryRatSet ω⁻¹ hrBest
  have himg_eq :
      (fun x : ℝ ↦ ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
        Set.Icc (-ω) ω =
      (fun t : ℝ ↦ ‖rBest.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖) ''
        Set.Icc (-1 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x / ω, ⟨(le_div_iff₀ hω).mpr (by linarith [hx.1]),
        (div_le_iff₀ hω).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp [rHat]
      rw [RatFunc.scaleReal_eval_imag huBest x]
      have h1 : ω⁻¹ * x = x / ω := by field_simp [hω.ne']
      have h2 : Complex.I * (ω : ℂ) * ((x / ω : ℝ) : ℂ) = Complex.I * (x : ℂ) := by
        push_cast; field_simp [hω.ne']
      rw [h1, h2]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ω * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
      dsimp [rHat]
      rw [RatFunc.scaleReal_eval_imag huBest (ω * t)]
      have h1 : ω⁻¹ * (ω * t) = t := by field_simp [hω.ne']
      have h2 : Complex.I * ((ω * t : ℝ) : ℂ) = Complex.I * (ω : ℂ) * (t : ℂ) := by
        push_cast; ring
      rw [h1, h2]
  have hsup_eq :
      sSup ((fun x : ℝ ↦
        ‖rHat.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω) ω) =
        RatFunc.imagUniformError ω rBest := by
    rw [himg_eq, RatFunc.imagUniformError_def]
  refine ⟨hrHat, hsup_eq, fun r hr ↦ ?_⟩
  rw [hsup_eq]
  have hu := (RatFunc.mem_unitaryRatSet_iff.mp hr).2.2
  set s := RatFunc.scaleReal ω r
  have hs : s ∈ RatFunc.unitaryRatSet n := RatFunc.scaleReal_mem_unitaryRatSet ω hr
  have himg_r :
      (fun t : ℝ ↦ ‖s.eval (RingHom.id ℂ) (Complex.I * t) - Complex.exp (Complex.I * ω * t)‖) ''
          Set.Icc (-1 : ℝ) 1 =
      (fun x : ℝ ↦ ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
        Set.Icc (-ω) ω := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ω * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩
      dsimp [s]
      rw [RatFunc.scaleReal_eval_imag hu t,
        show Complex.I * ((ω * t : ℝ) : ℂ) = Complex.I * (ω : ℂ) * (t : ℂ) by push_cast; ring]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x / ω, ⟨(le_div_iff₀ hω).mpr (by linarith [hx.1]),
        (div_le_iff₀ hω).mpr (by linarith [hx.2])⟩, ?_⟩
      dsimp [s]
      rw [RatFunc.scaleReal_eval_imag hu (x / ω)]
      have h1 : ω * (x / ω) = x := by field_simp [hω.ne']
      have h2 : Complex.I * (ω : ℂ) * ((x / ω : ℝ) : ℂ) = Complex.I * (x : ℂ) := by
        push_cast; field_simp [hω.ne']
      rw [h1, h2]
  have hs_sup :
      sSup ((fun x : ℝ ↦
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * x)‖) ''
          Set.Icc (-ω) ω) =
        RatFunc.imagUniformError ω s := by
    rw [← himg_r, RatFunc.imagUniformError_def]
  rw [hs_sup, RatFunc.imagUniformError_unitaryBestApproximant]
  exact RatFunc.unitaryBestError_le_imagUniformError hs

/-- Existence and uniqueness of the continuous phase function `g` with `|g(x) - ω x| < π` on
`[-1, 1]` whenever `imagUniformError ω r < 2` (`eq:phaseerrdef`). -/
theorem phaseFun_existsUnique {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : RatFunc.imagUniformError ω r < 2) :
    ∃! g : ℝ → ℝ, Continuous g ∧
      (∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi) :=
  hr.existsUnique_phaseFun hlt

/-- **Remark `eq:phaseerrangle`**: when `imagUniformError ω r < 2`, the phase error lies in
`(-π, π)` and equals `Complex.arg (r(ix) / exp(iωx))` on `[-1, 1]`. -/
theorem eq_phaseerrangle {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : RatFunc.imagUniformError ω r < 2) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    RatFunc.phaseFun r x - ω * x =
      Complex.arg (r.eval (RingHom.id ℂ) (Complex.I * x) / Complex.exp (Complex.I * ω * x)) ∧
    RatFunc.phaseFun r x - ω * x ∈ Set.Ioo (-Real.pi) Real.pi :=
  ⟨hr.phaseFun_sub_eq_arg hlt hx, abs_lt.mp (hr.abs_phaseFun_sub_lt_pi hlt hx)⟩

private lemma continuous_eq_const_of_exp_I_mul_eq_one {f : ℝ → ℝ} (hf : Continuous f)
    (hexp : ∀ t : ℝ, Complex.exp (Complex.I * f t) = 1) (x : ℝ) : f x = f 0 := by
  have h2pi : ∀ t : ℝ, ∃ k : ℤ, f t = 2 * Real.pi * k := fun t ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp t)
    rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring] at hk
    exact ⟨k, Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk)⟩
  have hno : ∀ t : ℝ, f t ≠ f 0 + Real.pi ∧ f t ≠ f 0 - Real.pi := fun t ↦ by
    constructor <;> intro heq
    · have h1 := hexp t
      rw [heq, Complex.ofReal_add, mul_add, Complex.exp_add, hexp 0, one_mul,
        mul_comm Complex.I, Complex.exp_pi_mul_I] at h1
      norm_num at h1
    · have h1 := hexp t
      rw [heq, Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp 0, one_div,
        mul_comm Complex.I, Complex.exp_pi_mul_I] at h1
      norm_num at h1
  have hlt : f x < f 0 + Real.pi := by
    by_contra! hge
    obtain ⟨t, _, ht⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], hge⟩))
    exact (hno t).1 ht
  have hgt : f 0 - Real.pi < f x := by
    by_contra! hle
    obtain ⟨t, _, ht⟩ := intermediate_value_uIcc (a := 0) (b := x) hf.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hle, by linarith [Real.pi_pos]⟩))
    exact (hno t).2 ht
  obtain ⟨kx, hkx⟩ := h2pi x
  obtain ⟨k0, hk0⟩ := h2pi 0
  have hdiff : f x - f 0 = 2 * Real.pi * (kx - k0 : ℤ) := by rw [hkx, hk0]; push_cast; ring
  have hzero : (kx - k0 : ℤ) = 0 := by
    by_contra hnz
    have habs : (1 : ℝ) ≤ |(kx - k0 : ℤ)| := by exact_mod_cast Int.one_le_abs hnz
    have hbd : 2 * Real.pi ≤ |f x - f 0| := by
      rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos]
      simpa using mul_le_mul_of_nonneg_left habs (by positivity)
    have hlt_pi : |f x - f 0| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith [Real.pi_pos]
  have h0' : f x - f 0 = 0 := by rw [hdiff, hzero, Int.cast_zero, mul_zero]
  linarith

/-- Any two continuous phase lifts of the same imaginary-axis unitary function differ by a
constant integer multiple of `2 * π`. -/
theorem phaseFun_nonunique_const_two_pi {r : RatFunc ℂ} {g₁ g₂ : ℝ → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁ : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g₁ x))
    (hg₂ : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g₂ x)) :
    ∃ k : ℤ, ∀ x : ℝ, g₂ x = g₁ x + 2 * Real.pi * k := by
  have hexp : ∀ t : ℝ, Complex.exp (Complex.I * ((g₂ t - g₁ t : ℝ) : ℂ)) = 1 := fun t ↦ by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, ← hg₁ t, ← hg₂ t,
      div_self (by rw [hg₁ t]; exact Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp 0)
  rw [show (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
    Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) by push_cast; ring] at hk
  have hk0 : g₂ 0 - g₁ 0 = 2 * Real.pi * k :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk)
  refine ⟨k, fun x ↦ ?_⟩
  have hconst := continuous_eq_const_of_exp_I_mul_eq_one (hg₂_cont.sub hg₁_cont) hexp x
  change g₂ x - g₁ x = g₂ 0 - g₁ 0 at hconst
  linarith

/-- At maximal error `‖r - exp(ω·)‖ = 2`, the phase lift is only determined up to an integer
multiple of `2 * π` (witnessed by `r = -1 ∈ unitaryRatSet n` at `ω = 0` with constant lifts
`g₁ ≡ π` and `g₂ ≡ -π`). -/
theorem phaseFun_nonunique_at_error_eq_two (n : ℕ) :
    let r : RatFunc ℂ := -1
    r ∈ RatFunc.unitaryRatSet n ∧
    RatFunc.imagUniformError 0 r = 2 ∧
    ∃ g₁ g₂ : ℝ → ℝ,
      Continuous g₁ ∧ Continuous g₂ ∧
      (∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g₁ x)) ∧
      (∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = Complex.exp (Complex.I * g₂ x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g₁ x - 0 * x| ≤ Real.pi) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g₂ x - 0 * x| ≤ Real.pi) ∧
      ∀ x : ℝ, g₁ x - g₂ x = 2 * Real.pi := by
  intro r
  have hr_eq : r = RatFunc.C (-1 : ℂ) := by simp [r]
  have hr_mem : r ∈ RatFunc.unitaryRatSet n := by
    rw [hr_eq]
    exact RatFunc.C_mem_unitaryRatSet (by norm_num) n
  have hr_u : r.IsImagUnitary := (RatFunc.mem_unitaryRatSet_iff.mp hr_mem).2.2
  have hev : ∀ x : ℝ, r.eval (RingHom.id ℂ) (Complex.I * x) = -1 := fun x ↦ by
    rw [hr_eq, RatFunc.eval_C, RingHom.id_apply]
  have herr : RatFunc.imagUniformError 0 r = 2 := by
    refine le_antisymm (hr_u.imagUniformError_le_two 0) ?_
    have h0 := hr_u.norm_sub_exp_le_imagUniformError (ω := 0) (x := 0) (by norm_num)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    rw [hr_eq, RatFunc.eval_C, RingHom.id_apply] at h0
    norm_num at h0
    exact h0
  refine ⟨hr_mem, herr, (fun _ ↦ Real.pi), (fun _ ↦ -Real.pi), continuous_const,
    continuous_const, fun x ↦ ?_, fun x ↦ ?_, fun _ _ ↦ by simp [abs_of_pos Real.pi_pos],
    fun _ _ ↦ by simp [abs_of_pos Real.pi_pos], fun _ ↦ by ring⟩
  · rw [hev x, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  · rw [hev x, Complex.ofReal_neg, mul_neg, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]

/-! ### Proposition `prop:convergence` and Proposition `prop:aprxandphaseerr` -/

/-- **Proposition `prop:convergence`**: if `r_j ∈ unitaryRatSet n` and
`imagUniformError ω (r j) → imagUniformError ω r̃`, then
`imagUniformDist (r j) r̃ → 0` for `0 < ω < (n + 1) * π`. -/
theorem prop_convergence {n : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi)
    {r : ℕ → RatFunc ℂ} (hr_mem : ∀ j, r j ∈ RatFunc.unitaryRatSet n)
    (htend : Filter.Tendsto (fun j ↦ RatFunc.imagUniformError ω (r j)) Filter.atTop
      (nhds (RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω)))) :
    Filter.Tendsto (fun j ↦ RatFunc.imagUniformDist (r j) (RatFunc.unitaryBestApproximant n ω))
      Filter.atTop (nhds 0) := by
  rw [RatFunc.imagUniformError_unitaryBestApproximant] at htend
  exact RatFunc.tendsto_imagUniformDist_unitaryBestApproximant hω0.le hω_lt hr_mem htend

/-- **Proposition `prop:aprxandphaseerr` (pointwise equivalence `(2.4a) ↔ (2.4b)`)**: for
sub-maximal unitary rational functions `r₁, r₂` on `[-1, 1]`, approximation errors satisfy strict
inequality iff the absolute phase errors do. -/
theorem prop_aprxandphaseerr_lt {ω : ℝ} {r₁ r₂ : RatFunc ℂ}
    (hu₁ : r₁.IsImagUnitary) (hu₂ : r₂.IsImagUnitary)
    (hlt₁ : RatFunc.imagUniformError ω r₁ < 2) (hlt₂ : RatFunc.imagUniformError ω r₂ < 2)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (-1 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (-1 : ℝ) 1) :
    ‖r₁.eval (RingHom.id ℂ) (Complex.I * x₁) - Complex.exp (Complex.I * ω * x₁)‖ <
      ‖r₂.eval (RingHom.id ℂ) (Complex.I * x₂) - Complex.exp (Complex.I * ω * x₂)‖ ↔
      |RatFunc.phaseFun r₁ x₁ - ω * x₁| < |RatFunc.phaseFun r₂ x₂ - ω * x₂| := by
  rw [hu₁.norm_sub_exp_eq_two_mul_sin_abs_phase hlt₁ hx₁,
    hu₂.norm_sub_exp_eq_two_mul_sin_abs_phase hlt₂ hx₂]
  have hm₁ : |RatFunc.phaseFun r₁ x₁ - ω * x₁| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, abs_nonneg (RatFunc.phaseFun r₁ x₁ - ω * x₁)],
      by linarith [hu₁.abs_phaseFun_sub_lt_pi hlt₁ hx₁]⟩
  have hm₂ : |RatFunc.phaseFun r₂ x₂ - ω * x₂| / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, abs_nonneg (RatFunc.phaseFun r₂ x₂ - ω * x₂)],
      by linarith [hu₂.abs_phaseFun_sub_lt_pi hlt₂ hx₂]⟩
  constructor
  · intro hsin
    have h1 : Real.sin (|RatFunc.phaseFun r₁ x₁ - ω * x₁| / 2) <
        Real.sin (|RatFunc.phaseFun r₂ x₂ - ω * x₂| / 2) := by linarith
    have h2 := (Real.strictMonoOn_sin.lt_iff_lt hm₁ hm₂).mp h1
    linarith
  · intro hlt
    exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin hm₁ hm₂ (by linarith)) (by norm_num)

/-- **Repaired local-maximum correspondence on `[-1, 1]` (`prop:aprxandphaseerr`, L250)**: for
`‖r - exp(ω·)‖ < 2` and `x₀ ∈ [-1, 1]`, the approximation error attains a local maximum on
`[-1, 1]` at `x₀` if and only if the **absolute** phase error `|g(x) - ω x|` attains a local
maximum on `[-1, 1]` at `x₀`. -/
theorem prop_aprxandphaseerr_localMaxOn {ω : ℝ} {r : RatFunc ℂ}
    (hu : r.IsImagUnitary) (hlt : RatFunc.imagUniformError ω r < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) :
    IsLocalMaxOn (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖)
      (Set.Icc (-1 : ℝ) 1) x₀ ↔
    IsLocalMaxOn (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) (Set.Icc (-1 : ℝ) 1) x₀ := by
  have hle_iff : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖ ≤
        ‖r.eval (RingHom.id ℂ) (Complex.I * x₀) - Complex.exp (Complex.I * ω * x₀)‖ ↔
      |RatFunc.phaseFun r x - ω * x| ≤ |RatFunc.phaseFun r x₀ - ω * x₀| := fun x hx ↦ by
    rw [← not_lt, prop_aprxandphaseerr_lt hu hu hlt hlt hx₀ hx, not_lt]
  constructor
  · intro hmax
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
    filter_upwards [hmax] with y hy hy_mem
    exact (hle_iff y hy_mem).mp (hy hy_mem)
  · intro hmax
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff] at hmax ⊢
    filter_upwards [hmax] with y hy hy_mem
    exact (hle_iff y hy_mem).mpr (hy hy_mem)

/-- **Repaired interior local-maximum correspondence (`prop:aprxandphaseerr`, L250)**: at any
interior point `x₀ ∈ (-1, 1)` when `‖r - exp(ω·)‖ < 2`, `IsLocalMax` of the approximation error
is equivalent to `IsLocalMax` of `|phaseFun r x - ω * x|`. -/
theorem prop_aprxandphaseerr_localMax {ω : ℝ} {r : RatFunc ℂ}
    (hu : r.IsImagUnitary) (hlt : RatFunc.imagUniformError ω r < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    IsLocalMax (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ ↔
    IsLocalMax (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) x₀ := by
  have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds x₀ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀) Set.Ioo_subset_Icc_self
  have h1 : IsLocalMax (fun x : ℝ ↦
      ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖) x₀ ↔
      IsLocalMaxOn (fun x : ℝ ↦
        ‖r.eval (RingHom.id ℂ) (Complex.I * x) - Complex.exp (Complex.I * ω * x)‖)
        (Set.Icc (-1 : ℝ) 1) x₀ :=
    ⟨fun h ↦ h.isLocalMaxOn _, fun h ↦ h.isLocalMax hnhds⟩
  have h2 : IsLocalMax (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) x₀ ↔
      IsLocalMaxOn (fun x : ℝ ↦ |RatFunc.phaseFun r x - ω * x|) (Set.Icc (-1 : ℝ) 1) x₀ :=
    ⟨fun h ↦ h.isLocalMaxOn _, fun h ↦ h.isLocalMax hnhds⟩
  rw [h1, h2]
  exact prop_aprxandphaseerr_localMaxOn hu hlt ⟨hx₀.1.le, hx₀.2.le⟩

end Papers.arxiv_2504_10062
