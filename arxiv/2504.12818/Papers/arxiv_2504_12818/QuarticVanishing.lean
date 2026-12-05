module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12818.Defs
public import Papers.arxiv_2504_12818.MathApproach

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vanishing of the Unrenormalized Quartic Partition Function

Section 2 (`34_eng.tex:318-359`, Lemma 4) of A. V. Ivanov's *An etude on a renormalization*
(`arXiv:2504.12818`), under standard Lean axioms.

We prove the zero-coupling identity `Z_n(0, β) = 1` (`Z(0, β) = 1`), the Hubbard–Stratonovich
Gaussian integral transformation relating `Z_n(λ, β)` to `Φ_n(s, β)`, uniform-in-`n` bounds on
the derivatives of `f_n`, `g_n(s) - s c_n`, and `h_n`, integration by parts yielding the `1 / c_n`
decay estimate, and the vanishing theorem `Z(λ, β) = 0` for `λ > 0` when `β ∈ B_2 \ B_1`.

## Main declarations

- `Papers.arxiv_2504_12818.zFin_zero_lam`, `Papers.arxiv_2504_12818.tendsto_zFin_zero_lam`,
  `Papers.arxiv_2504_12818.zLim_zero_lam`: zero-coupling evaluations `Z_n(0, β) = 1` and
  `Z(0, β) = 1`.
- `Papers.arxiv_2504_12818.zFin_eq_hubbard_stratonovich`: Hubbard–Stratonovich integral
  transform between `Z_n(λ, β)` and `Φ_n(s, β)`.
- `Papers.arxiv_2504_12818.cPartial`, `Papers.arxiv_2504_12818.hAux`: partial harmonic sum
  `c_n` and auxiliary oscillatory integrand `h_n`.
- `Papers.arxiv_2504_12818.abs_deriv_fFin_le`, `Papers.arxiv_2504_12818.abs_deriv_phase_le`,
  `Papers.arxiv_2504_12818.norm_deriv_hAux_le`: uniform-in-`n` derivative bounds.
- `Papers.arxiv_2504_12818.zFin_eq_ibp`, `Papers.arxiv_2504_12818.abs_zFin_le`: integration by
  parts formula and `O(1 / c_n)` upper bound for `|Z_n(λ, β)|`.
- `Papers.arxiv_2504_12818.tendsto_zFin_eq_zero_of_pos`,
  `Papers.arxiv_2504_12818.zLim_eq_zero_of_pos`, `Papers.arxiv_2504_12818.zLim_one_ne_one`:
  vanishing of `Z(λ, β)` for `λ > 0` and `β ∈ B_2 \ B_1`.

## Source correspondence & errata

- `34_eng.tex:318-359` (`\label{34-l-4}`, `\eqref{34-20}`, `\eqref{34-23}`–`\eqref{34-18}`).
- Source Lemma 4 (`34_eng.tex:319,358`) writes `Z(1, β) = 1` as a typographical slip for
  `Z(0, β) = 1`; `zLim_zero_lam` establishes `Z(0, β) = 1` while `zLim_one_ne_one` records
  `Z(1, β) = 0 ≠ 1`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex

/-! ## Zero-coupling partition function -/

/-- At zero coupling `λ = 0`, every finite-dimensional Gaussian partition function equals `1`. -/
theorem zFin_zero_lam (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : zFin n 0 β = 1 := by
  rw [zFin_def]
  have hprod : (fun a : Fin n → ℝ ↦
      (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
        Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 - 0 * (∑ j : Fin n, (a j) ^ 2) ^ 2)) =
      fun a : Fin n → ℝ ↦
        ∏ j : Fin n, ((Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * (a j) ^ 2)) := by
    ext a
    rw [zero_mul, sub_zero, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring_nf
  have hpi := integral_fintype_prod_volume_eq_prod
    (fun (j : Fin n) (x : ℝ) ↦ (Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * x ^ 2))
  rw [hprod, hpi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [integral_const_mul, integral_gaussian (β j.1)]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (div_pos Real.pi_pos (hβ j.1))).ne'

/-- Convergence of `zFin n 0 β` to `1` as `n → ∞` for any positive spectrum `β`. -/
theorem tendsto_zFin_zero_lam {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    Tendsto (fun n ↦ zFin n 0 β) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun n ↦ (zFin_zero_lam n hβ).symm

/-- Limiting zero-coupling partition function `Z(0, β) = 1`. -/
theorem zLim_zero_lam {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : zLim 0 β = 1 := by
  rw [zLim_def]
  exact (tendsto_zFin_zero_lam hβ).limUnder_eq

/-! ## Hubbard–Stratonovich integral representation -/

private lemma phiFin_eq_fintype_integral (n : ℕ) (s : ℝ) (β : ℕ → ℝ) :
    phiFin n s β = ∫ a : Fin n → ℝ, ∏ j : Fin n,
      (((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(β j.1 : ℂ) * (a j : ℂ) ^ 2 + Complex.I * (s : ℂ) * (a j : ℂ) ^ 2)) := by
  have hpi := integral_fintype_prod_volume_eq_prod (fun (j : Fin n) (x : ℝ) ↦
    ((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j.1 : ℂ) * (x : ℂ) ^ 2 + Complex.I * (s : ℂ) * (x : ℂ) ^ 2))
  rw [phiFin_def, phiFinC_def, ← Fin.prod_univ_eq_prod_range, hpi]

/-- Hubbard–Stratonovich integral transformation relating `Z_n(λ, β)` and `Φ_n(s, β)`. -/
theorem zFin_eq_hubbard_stratonovich (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    (zFin n lam β : ℂ) = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiFin n s β := by
  let K : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ)))
  let F : ℝ → (Fin n → ℝ) → ℂ := fun s a ↦ K s * ∏ j : Fin n,
    (((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j.1 : ℂ) * (a j : ℂ) ^ 2 + Complex.I * (s : ℂ) * (a j : ℂ) ^ 2))
  have hK_int : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / (4 * lam))) := by
    have hb : (0 : ℝ) < (4 * lam)⁻¹ := inv_pos.mpr (by positivity)
    exact (integrable_exp_neg_mul_sq hb).congr
      (Filter.Eventually.of_forall fun s ↦ by ring_nf)
  have hG_int : Integrable (fun a : Fin n → ℝ ↦
      ∏ j : Fin n, ((Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * (a j) ^ 2))) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun (j : Fin n) ↦
      (integrable_exp_neg_mul_sq (hβ j.1)).const_mul _
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hK_int.mul_prod hG_int).mono' ?_ (Filter.Eventually.of_forall fun ⟨s, a⟩ ↦ ?_)
    · dsimp only [Function.uncurry, F, K]
      fun_prop
    · dsimp only [Function.uncurry, F, K]
      rw [norm_mul, norm_prod]
      have hK_norm : ‖Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ)))‖ =
          Real.exp (-s ^ 2 / (4 * lam)) := by
        have hre : (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))).re = -s ^ 2 / (4 * lam) := by
          rw [show -(s : ℂ) ^ 2 / (4 * (lam : ℂ)) = ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by
            push_cast; ring, ofReal_re]
        rw [Complex.norm_exp, hre]
      have hprod_norm : (∏ j : Fin n, ‖((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(β j.1 : ℂ) * (a j : ℂ) ^ 2 + Complex.I * (s : ℂ) * (a j : ℂ) ^ 2)‖) =
          ∏ j : Fin n, ((Real.sqrt (Real.pi / β j.1))⁻¹ * Real.exp (-β j.1 * (a j) ^ 2)) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Complex.norm_exp]
        have hre : (-(β j.1 : ℂ) * (a j : ℂ) ^ 2 + Complex.I * (s : ℂ) * (a j : ℂ) ^ 2).re =
            -β j.1 * (a j) ^ 2 := by
          rw [add_re, show -(β j.1 : ℂ) * (a j : ℂ) ^ 2 = ((-β j.1 * (a j) ^ 2 : ℝ) : ℂ) by
            push_cast; ring, ofReal_re, show Complex.I * (s : ℂ) * (a j : ℂ) ^ 2 =
              ((s * (a j) ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_I_re,
            ofReal_im, neg_zero, add_zero]
        rw [hre]
      rw [hK_norm, hprod_norm]
  have hs_side : ∫ s : ℝ, K s * phiFin n s β = ∫ s : ℝ, ∫ a : Fin n → ℝ, F s a := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [F]
    rw [phiFin_eq_fintype_integral, integral_const_mul]
  rw [show (∫ s : ℝ, Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiFin n s β) =
      ∫ s : ℝ, K s * phiFin n s β from rfl, hs_side, integral_integral_swap hF_int]
  have ha_side : ∀ a : Fin n → ℝ, ∫ s : ℝ, F s a =
      (((4 * Real.pi * lam) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
          Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 - lam * (∑ j : Fin n, (a j) ^ 2) ^ 2) : ℝ) :
            ℂ) := by
    intro a
    let u : ℝ := ∑ j : Fin n, (a j) ^ 2
    let C : ℂ := (∏ j : Fin n, ((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹) *
      Complex.exp (-∑ j : Fin n, (β j.1 : ℂ) * (a j : ℂ) ^ 2)
    have hF_eq : (fun s : ℝ ↦ F s a) = fun s : ℝ ↦ C *
        (Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) *
          Complex.exp (-((4 * (lam : ℂ))⁻¹) * (s : ℂ) ^ 2)) := by
      ext s
      dsimp only [F, K, C, u]
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, mul_left_comm,
        mul_assoc (∏ j : Fin n, ((Real.sqrt (Real.pi / β j.1) : ℝ) : ℂ)⁻¹)]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.mul_sum]
      field_simp [hlam.ne']
      ring
    rw [hF_eq, integral_const_mul]
    have hbre : (0 : ℝ) < ((4 * (lam : ℂ))⁻¹).re := by
      rw [show (4 * (lam : ℂ))⁻¹ = (((4 * lam)⁻¹ : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      positivity
    rw [fourierIntegral_gaussian hbre (u : ℂ)]
    have hpi : ((Real.pi : ℂ) / (4 * (lam : ℂ))⁻¹) ^ ((1 : ℂ) / 2) =
        (((4 * Real.pi * lam) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / (4 * (lam : ℂ))⁻¹ = ((4 * Real.pi * lam : ℝ) : ℂ) by
        rw [div_inv_eq_mul]; push_cast; ring,
        show (1 : ℂ) / 2 = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← ofReal_cpow (by positivity : 0 ≤ 4 * Real.pi * lam)]
    have hexp : Complex.exp (-(u : ℂ) ^ 2 / (4 * (4 * (lam : ℂ))⁻¹)) =
        Complex.exp (-(lam : ℂ) * (u : ℂ) ^ 2) := by
      congr 1
      field_simp [hlam.ne']
    rw [hpi, hexp]
    dsimp only [C, u]
    rw [mul_assoc (∏ j, _), mul_left_comm (Complex.exp _), ← mul_assoc (∏ j, _),
      ← Complex.exp_add,
      show -(∑ j : Fin n, (β j.1 : ℂ) * (a j : ℂ) ^ 2) +
          -(lam : ℂ) * ((∑ j : Fin n, (a j) ^ 2 : ℝ) : ℂ) ^ 2 =
        (((-∑ j : Fin n, β j.1 * (a j) ^ 2 - lam * (∑ j : Fin n, (a j) ^ 2) ^ 2 : ℝ) : ℂ)) by
        push_cast; ring,
      ← ofReal_exp]
    simp_rw [← ofReal_inv, ← ofReal_prod]
    rw [← ofReal_mul, ← ofReal_mul, ← ofReal_mul]
    congr 1
    ring
  simp_rw [ha_side, integral_const_mul]
  rw [← mul_assoc, ← ofReal_mul, ← Real.rpow_add (by positivity : 0 < 4 * Real.pi * lam),
    show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num, Real.rpow_zero, ofReal_one, one_mul,
    integral_complex_ofReal, zFin_def]

/-! ## Auxiliary oscillatory function and derivative bounds -/

/-- Partial harmonic spectral sum `c_n = ∑_{j=0}^{n-1} β_j⁻¹`. -/
noncomputable def cPartial (n : ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (β j)⁻¹

lemma cPartial_def (n : ℕ) (β : ℕ → ℝ) :
    cPartial n β = ∑ j ∈ Finset.range n, (β j)⁻¹ := by rfl

@[simp]
lemma cPartial_zero (β : ℕ → ℝ) : cPartial 0 β = 0 := by
  simp [cPartial_def]

lemma cPartial_succ (n : ℕ) (β : ℕ → ℝ) :
    cPartial (n + 1) β = cPartial n β + (β n)⁻¹ := by
  simp [cPartial_def, Finset.sum_range_succ]

private lemma cPartial_pos {n : ℕ} (hn : 1 ≤ n) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    0 < cPartial n β := by
  rw [cPartial_def]
  exact Finset.sum_pos' (fun j _ ↦ inv_nonneg.mpr (hβ j).le)
    ⟨0, Finset.mem_range.mpr hn, inv_pos.mpr (hβ 0)⟩

private lemma tendsto_cPartial_atTop {β : ℕ → ℝ} (hβ2 : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    Tendsto (fun n ↦ cPartial n β) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  have hnot : ¬ ∀ n : ℕ, cPartial n β ≤ M := by
    intro hle
    apply hβ1
    rw [inBClass_iff]
    refine ⟨hβ2.pos,
      summable_of_sum_range_le (c := M) (fun j ↦ by simp [(hβ2.pos j).le]) fun n ↦ ?_⟩
    simpa [cPartial_def, pow_one] using hle n
  push Not at hnot
  obtain ⟨N, hN⟩ := hnot
  refine ⟨N, fun n hn ↦ hN.le.trans ?_⟩
  rw [cPartial_def, cPartial_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    fun j _ _ ↦ inv_nonneg.mpr (hβ2.pos j).le

/-- Auxiliary damped oscillatory integrand `h_n(s)` for integration by parts. -/
noncomputable def hAux (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) (s : ℝ) : ℂ :=
  ((Real.sqrt (4 * Real.pi * lam) : ℝ) : ℂ)⁻¹ *
    (Real.exp (-s ^ 2 / (4 * lam)) : ℂ) *
    (fFin n s β : ℂ) *
    Complex.exp (Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2)

lemma hAux_def (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) (s : ℝ) :
    hAux n lam β s = ((Real.sqrt (4 * Real.pi * lam) : ℝ) : ℂ)⁻¹ *
      (Real.exp (-s ^ 2 / (4 * lam)) : ℂ) *
      (fFin n s β : ℂ) *
      Complex.exp (Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2) := by rfl

private lemma hAux_mul_cexp (n : ℕ) {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : ∀ j, 0 < β j) (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) * hAux n lam β s =
      (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) * phiFin n s β := by
  rw [hAux_def, ← ofReal_inv, phiFin_eq_fFin_mul_cexp_gFin n s hβ]
  have hsqrt : (Real.sqrt (4 * Real.pi * lam))⁻¹ =
      (4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  rw [hsqrt, ofReal_exp, show (-(s : ℂ) ^ 2 / (4 * (lam : ℂ))) =
    ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) by push_cast; ring]
  calc Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
        ((((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) * (fFin n s β : ℂ) *
          Complex.exp (Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2))
      = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) * (fFin n s β : ℂ) *
          (Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
            Complex.exp (Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2)) := by
          ring
    _ = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) * (fFin n s β : ℂ) *
          Complex.exp (Complex.I * (gFin n s β : ℂ) / 2) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
    _ = (((4 * Real.pi * lam) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp ((-s ^ 2 / (4 * lam) : ℝ) : ℂ) *
          ((fFin n s β : ℂ) * Complex.exp (Complex.I * (gFin n s β : ℂ) / 2)) := by
          ring

private lemma hasDerivAt_fFin_term {bj : ℝ} (hbj : 0 < bj) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2 / bj ^ 2) ^ (-(1 : ℝ) / 4))
      (-(s / 2) * bj⁻¹ ^ 2 * (1 + s ^ 2 / bj ^ 2) ^ (-(5 : ℝ) / 4)) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / bj ^ 2) (2 * s / bj ^ 2) s := by
    simpa using ((hasDerivAt_pow 2 s).div_const (bj ^ 2)).const_add 1
  have hne : 1 + s ^ 2 / bj ^ 2 ≠ 0 := by positivity
  convert (h1.rpow_const (Or.inl hne)).congr_deriv ?_ using 1
  rw [show (-(1 : ℝ) / 4 - 1 : ℝ) = -(5 : ℝ) / 4 by norm_num]
  ring

private lemma hasDerivAt_fFin (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fFin n t β)
      (∑ j ∈ Finset.range n,
        (∏ k ∈ (Finset.range n).erase j, (1 + s ^ 2 / (β k) ^ 2) ^ (-(1 : ℝ) / 4)) *
          (-(s / 2) * (β j)⁻¹ ^ 2 * (1 + s ^ 2 / (β j) ^ 2) ^ (-(5 : ℝ) / 4))) s := by
  have hfn : (fun t : ℝ ↦ fFin n t β) =
      ∏ j ∈ Finset.range n, (fun t : ℝ ↦ (1 + t ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4)) := by
    ext t
    simp [fFin_def]
  rw [hfn]
  simpa only [smul_eq_mul] using
    HasDerivAt.finsetProd (fun j _ ↦ hasDerivAt_fFin_term (hβ j) s)

private lemma differentiableAt_fFin (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (s : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ fFin n t β) s :=
  (hasDerivAt_fFin n hβ s).differentiableAt

private lemma abs_deriv_fFin_le_sum (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    |deriv (fun t ↦ fFin n t β) s| ≤ |s| * (∑ j ∈ Finset.range n, (β j)⁻¹ ^ 2) / 2 := by
  rw [(hasDerivAt_fFin n hβ s).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      |(∏ k ∈ (Finset.range n).erase j, (1 + s ^ 2 / (β k) ^ 2) ^ (-(1 : ℝ) / 4)) *
        (-(s / 2) * (β j)⁻¹ ^ 2 * (1 + s ^ 2 / (β j) ^ 2) ^ (-(5 : ℝ) / 4))| ≤
        |s| / 2 * (β j)⁻¹ ^ 2 := by
    intro j _
    have hprod_nn : 0 ≤ ∏ k ∈ (Finset.range n).erase j,
        (1 + s ^ 2 / (β k) ^ 2) ^ (-(1 : ℝ) / 4) :=
      Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hprod_le : ∏ k ∈ (Finset.range n).erase j,
        (1 + s ^ 2 / (β k) ^ 2) ^ (-(1 : ℝ) / 4) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun k _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (by positivity)) (by norm_num)
    have hrpow_nn : 0 ≤ (1 + s ^ 2 / (β j) ^ 2) ^ (-(5 : ℝ) / 4) :=
      Real.rpow_nonneg (by positivity) _
    have hrpow_le : (1 + s ^ 2 / (β j) ^ 2) ^ (-(5 : ℝ) / 4) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hprod_nn, abs_of_nonneg hrpow_nn,
      abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (β j)⁻¹)]
    calc (∏ k ∈ (Finset.range n).erase j, (1 + s ^ 2 / (β k) ^ 2) ^ (-(1 : ℝ) / 4)) *
          (|s| / 2 * (β j)⁻¹ ^ 2 * (1 + s ^ 2 / (β j) ^ 2) ^ (-(5 : ℝ) / 4))
        ≤ 1 * (|s| / 2 * (β j)⁻¹ ^ 2 * 1) := by gcongr
      _ = |s| / 2 * (β j)⁻¹ ^ 2 := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

/-- Uniform-in-`n` derivative bound `|f_n'(s)| ≤ |s| b_2(β) / 2`. -/
theorem abs_deriv_fFin_le (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    |deriv (fun t ↦ fFin n t β) s| ≤ |s| * bSum 2 β / 2 := by
  refine (abs_deriv_fFin_le_sum n s hβ.pos).trans ?_
  rw [bSum_def]
  have hsum := hβ.summable.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity
  gcongr

private lemma hasDerivAt_phase_term {bj : ℝ} (hbj : 0 < bj) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.arctan (t / bj) - t * bj⁻¹)
      (-(s ^ 2 * bj⁻¹ ^ 3) / (1 + s ^ 2 / bj ^ 2)) s := by
  have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / bj))
      ((1 + (s / bj) ^ 2)⁻¹ * bj⁻¹) s := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (hasDerivAt_arctan' (s / bj)).comp s (hasDerivAt_mul_const bj⁻¹)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * bj⁻¹) bj⁻¹ s := hasDerivAt_mul_const bj⁻¹
  refine (harctan.sub hlin).congr_deriv ?_
  have hden : 1 + s ^ 2 / bj ^ 2 ≠ 0 := by positivity
  rw [div_pow]
  field_simp [hbj.ne', hden]
  ring

private lemma hasDerivAt_phase (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gFin n t β - t * cPartial n β)
      (∑ j ∈ Finset.range n, -(s ^ 2 * (β j)⁻¹ ^ 3) / (1 + s ^ 2 / (β j) ^ 2)) s := by
  have hfun : (fun t : ℝ ↦ gFin n t β - t * cPartial n β) =
      ∑ j ∈ Finset.range n, (fun t : ℝ ↦ Real.arctan (t / β j) - t * (β j)⁻¹) := by
    ext t
    simp [gFin_def, cPartial_def, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hfun]
  exact HasDerivAt.sum fun j _ ↦ hasDerivAt_phase_term (hβ j) s

private lemma differentiableAt_phase (n : ℕ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (s : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦ gFin n t β - t * cPartial n β) s :=
  (hasDerivAt_phase n hβ s).differentiableAt

private lemma abs_deriv_phase_le_sum (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    |(1 / 2 : ℝ) * deriv (fun t ↦ gFin n t β - t * cPartial n β) s| ≤
      s ^ 2 * (∑ j ∈ Finset.range n, (β j)⁻¹ ^ 3) / 2 := by
  rw [(hasDerivAt_phase n hβ s).deriv, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      |(1 / 2 : ℝ) * (-(s ^ 2 * (β j)⁻¹ ^ 3) / (1 + s ^ 2 / (β j) ^ 2))| ≤
        s ^ 2 * (β j)⁻¹ ^ 3 / 2 := by
    intro j _
    have hbj := (hβ j).le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ s ^ 2 * (β j)⁻¹ ^ 3),
      abs_of_pos (by positivity : 0 < 1 + s ^ 2 / (β j) ^ 2)]
    calc (1 / 2 : ℝ) * (s ^ 2 * (β j)⁻¹ ^ 3 / (1 + s ^ 2 / (β j) ^ 2))
        ≤ (1 / 2 : ℝ) * (s ^ 2 * (β j)⁻¹ ^ 3 / 1) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ = s ^ 2 * (β j)⁻¹ ^ 3 / 2 := by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Uniform-in-`n` phase-derivative bound `|(1/2) (g_n(s) - s c_n)'| ≤ s^2 b_2(β) / (2 μ(β))`. -/
theorem abs_deriv_phase_le (n : ℕ) (s : ℝ) {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    |(1 / 2 : ℝ) * deriv (fun t ↦ gFin n t β - t * cPartial n β) s| ≤
      s ^ 2 * bSum 2 β / (2 * specMin β) := by
  refine (abs_deriv_phase_le_sum n s hβ.pos).trans ?_
  have hμ := specMin_pos hβ
  have hcube : ∑ j ∈ Finset.range n, (β j)⁻¹ ^ 3 ≤
      (specMin β)⁻¹ * ∑ j ∈ Finset.range n, (β j)⁻¹ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinv : (β j)⁻¹ ≤ (specMin β)⁻¹ := inv_anti₀ hμ (specMin_le hβ j)
    calc (β j)⁻¹ ^ 3 = (β j)⁻¹ * (β j)⁻¹ ^ 2 := by ring
      _ ≤ (specMin β)⁻¹ * (β j)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hsum : ∑ j ∈ Finset.range n, (β j)⁻¹ ^ 2 ≤ bSum 2 β := by
    rw [bSum_def]
    exact hβ.summable.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity
  calc s ^ 2 * (∑ j ∈ Finset.range n, (β j)⁻¹ ^ 3) / 2
      ≤ s ^ 2 * ((specMin β)⁻¹ * ∑ j ∈ Finset.range n, (β j)⁻¹ ^ 2) / 2 := by gcongr
    _ ≤ s ^ 2 * ((specMin β)⁻¹ * bSum 2 β) / 2 := by gcongr
    _ = s ^ 2 * bSum 2 β / (2 * specMin β) := by ring

private lemma hasDerivAt_hAux (n : ℕ) (lam : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (s : ℝ) :
    let C : ℝ := (Real.sqrt (4 * Real.pi * lam))⁻¹
    let E : ℝ := Real.exp (-s ^ 2 / (4 * lam))
    let F : ℝ := fFin n s β
    let dF : ℝ := deriv (fun t ↦ fFin n t β) s
    let G : ℝ := (gFin n s β - s * cPartial n β) / 2
    let dG : ℝ := (1 / 2 : ℝ) * deriv (fun t ↦ gFin n t β - t * cPartial n β) s
    HasDerivAt (hAux n lam β)
      (((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (G : ℂ)) +
        ((C * E * F : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (G : ℂ)) * (Complex.I * (dG : ℂ)))) s := by
  intro C E F dF G dG
  have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (4 * lam)))
      ((-s / (2 * lam)) * E) s := by
    have hpow : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (4 * lam)) (-s / (2 * lam)) s := by
      refine (((hasDerivAt_pow 2 s).neg).div_const (4 * lam)).congr_deriv ?_
      ring
    simpa [E, mul_comm] using hpow.exp
  have hF : HasDerivAt (fun t : ℝ ↦ fFin n t β) dF s :=
    (differentiableAt_fFin n hβ s).hasDerivAt
  have hEF : HasDerivAt (fun t : ℝ ↦ C * Real.exp (-t ^ 2 / (4 * lam)) * fFin n t β)
      (C * ((-s / (2 * lam)) * E * F + E * dF)) s := by
    simpa [C, E, F, dF, mul_assoc, mul_add] using ((hE.const_mul C).fun_mul hF)
  have hG : HasDerivAt (fun t : ℝ ↦ (gFin n t β - t * cPartial n β) / 2) dG s := by
    simpa only [div_eq_mul_inv, one_div] using
      ((differentiableAt_phase n hβ s).hasDerivAt.mul_const (2 : ℝ)⁻¹).congr_deriv (by
        simp [dG, mul_comm])
  have hcexp : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((gFin n t β - t * cPartial n β : ℝ) : ℂ) / 2))
      (Complex.exp (Complex.I * (G : ℂ)) * (Complex.I * (dG : ℂ))) s := by
    have harg : HasDerivAt
        (fun t : ℝ ↦ Complex.I * ((gFin n t β - t * cPartial n β : ℝ) : ℂ) / 2)
        (Complex.I * (dG : ℂ)) s := by
      have harg_eq : (fun t : ℝ ↦ Complex.I * ((gFin n t β - t * cPartial n β : ℝ) : ℂ) / 2) =
          fun t : ℝ ↦ Complex.I * (((gFin n t β - t * cPartial n β) / 2 : ℝ) : ℂ) := by
        ext t
        push_cast
        ring
      rw [harg_eq]
      exact (hG.ofReal_comp).const_mul Complex.I
    simpa only [G, ofReal_div, ofReal_ofNat, mul_div_assoc] using harg.cexp
  have hfun : hAux n lam β = fun t : ℝ ↦
      ((C * Real.exp (-t ^ 2 / (4 * lam)) * fFin n t β : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((gFin n t β - t * cPartial n β : ℝ) : ℂ) / 2) := by
    ext t
    simp only [hAux_def, C, ← ofReal_inv, ← ofReal_mul, mul_assoc]
  rw [hfun]
  refine ((hEF.ofReal_comp).fun_mul hcexp).congr_deriv ?_
  rw [show Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2 = Complex.I * (G : ℂ) by
    dsimp only [G]; push_cast; ring]

private lemma norm_deriv_hAux_le_of_bounds (n : ℕ) {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : ∀ j, 0 < β j) (s : ℝ) {B₁ B₂ : ℝ}
    (hB₁ : |deriv (fun t ↦ fFin n t β) s| ≤ B₁)
    (hB₂ : |(1 / 2 : ℝ) * deriv (fun t ↦ gFin n t β - t * cPartial n β) s| ≤ B₂) :
    ‖deriv (hAux n lam β) s‖ ≤
      (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
        (|s| / (2 * lam) + B₁ + B₂) := by
  let C : ℝ := (Real.sqrt (4 * Real.pi * lam))⁻¹
  let E : ℝ := Real.exp (-s ^ 2 / (4 * lam))
  let F : ℝ := fFin n s β
  let dF : ℝ := deriv (fun t ↦ fFin n t β) s
  let G : ℝ := (gFin n s β - s * cPartial n β) / 2
  let dG : ℝ := (1 / 2 : ℝ) * deriv (fun t ↦ gFin n t β - t * cPartial n β) s
  have hderiv := (hasDerivAt_hAux n lam hβ s).deriv
  have hfact : ((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (G : ℂ)) +
      ((C * E * F : ℝ) : ℂ) * (Complex.exp (Complex.I * (G : ℂ)) * (Complex.I * (dG : ℂ))) =
      (((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ) +
        Complex.I * ((C * E * F * dG : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (G : ℂ)) := by
    push_cast
    ring
  rw [hderiv, hfact, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  have hC_nn : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hF_nn : 0 ≤ F := (fFin_pos n s β).le
  have hF_le : F ≤ 1 := by
    dsimp only [F]
    rw [fFin_def]
    exact Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun j _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have h1 : ‖((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ)‖ ≤
      C * E * (|s| / (2 * lam) + B₁) := by
    rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC_nn, mul_assoc C E]
    refine mul_le_mul_of_nonneg_left ?_ hC_nn
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hE_nn, abs_of_nonneg hF_nn,
      abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * lam)]
    calc |s| / (2 * lam) * E * F + E * |dF|
        ≤ |s| / (2 * lam) * E * 1 + E * B₁ := by gcongr
      _ = E * (|s| / (2 * lam) + B₁) := by ring
  have h2 : ‖Complex.I * ((C * E * F * dG : ℝ) : ℂ)‖ ≤ C * E * B₂ := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      show C * E * F * dG = (C * E) * (F * dG) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hC_nn hE_nn), abs_mul, abs_of_nonneg hF_nn]
    calc C * E * (F * |dG|) ≤ C * E * (1 * B₂) := by gcongr
      _ = C * E * B₂ := by ring
  calc ‖((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ) +
        Complex.I * ((C * E * F * dG : ℝ) : ℂ)‖
      ≤ ‖((C * ((-s / (2 * lam)) * E * F + E * dF) : ℝ) : ℂ)‖ +
        ‖Complex.I * ((C * E * F * dG : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ C * E * (|s| / (2 * lam) + B₁) + C * E * B₂ := add_le_add h1 h2
    _ = C * E * (|s| / (2 * lam) + B₁ + B₂) := by ring

/-- Uniform-in-`n` norm bound on `deriv (hAux n lam β) s`. -/
theorem norm_deriv_hAux_le (n : ℕ) {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ : InBClass 2 β) (s : ℝ) :
    ‖deriv (hAux n lam β) s‖ ≤
      (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
        (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β)) :=
  norm_deriv_hAux_le_of_bounds n hlam hβ.pos s (abs_deriv_fFin_le n s hβ)
    (abs_deriv_phase_le n s hβ)

/-! ## Integration by parts and vanishing of the quartic limit -/

private lemma integrable_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun s : ℝ ↦ |s| * Real.exp (-b * s ^ 2)) := by
  have h := (integrable_mul_exp_neg_mul_sq hb).norm
  refine h.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-b * s ^ 2)) := by
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)

private lemma integrable_weighted_gaussian {lam c₁ c₂ : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
      (|s| / (2 * lam) + |s| * c₁ + s ^ 2 * c₂)) := by
  have hb : (0 : ℝ) < (4 * lam)⁻¹ := inv_pos.mpr (by positivity)
  have h1 : Integrable (fun s : ℝ ↦ |s| * Real.exp (-s ^ 2 / (4 * lam))) :=
    (integrable_abs_mul_exp_neg_mul_sq hb).congr
      (Filter.Eventually.of_forall fun s ↦ by ring_nf)
  have h2 : Integrable (fun s : ℝ ↦ s ^ 2 * Real.exp (-s ^ 2 / (4 * lam))) :=
    (integrable_sq_mul_exp_neg_mul_sq hb).congr
      (Filter.Eventually.of_forall fun s ↦ by ring_nf)
  have hsum := ((h1.const_mul (2 * lam)⁻¹).add (h1.const_mul c₁)).add (h2.const_mul c₂)
  refine (hsum.const_mul (Real.sqrt (4 * Real.pi * lam))⁻¹).congr
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Integration by parts representation of `Z_n(λ, β)` for `1 ≤ n`. -/
theorem zFin_eq_ibp {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) :
    (zFin n lam β : ℂ) = -(2 / (Complex.I * (cPartial n β : ℂ))) *
      ∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
        deriv (hAux n lam β) s := by
  let c : ℝ := cPartial n β
  let u : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * (s : ℂ) * (c : ℂ) / 2)
  let u' : ℝ → ℂ := fun s ↦ (Complex.I * (c : ℂ) / 2) * u s
  let v : ℝ → ℂ := hAux n lam β
  let v' : ℝ → ℂ := deriv (hAux n lam β)
  have hc_pos : 0 < c := cPartial_pos hn hβ
  have hu : ∀ s, HasDerivAt u (u' s) s := fun s ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (c : ℂ) / 2)
        (Complex.I * (c : ℂ) / 2) s := by
      have harg_eq : (fun t : ℝ ↦ Complex.I * (t : ℂ) * (c : ℂ) / 2) =
          fun t : ℝ ↦ (((c / 2 : ℝ) : ℂ) * Complex.I) * (t : ℂ) := by
        ext t
        push_cast
        ring
      rw [harg_eq]
      refine ((hasDerivAt_id' s).ofReal_comp.const_mul
        (((c / 2 : ℝ) : ℂ) * Complex.I)).congr_deriv ?_
      push_cast
      ring
    simpa only [u, u', mul_comm] using harg.cexp
  have hv : ∀ s, HasDerivAt v (v' s) s := fun s ↦
    (hasDerivAt_hAux n lam hβ s).differentiableAt.hasDerivAt
  have hgauss : Integrable (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * lam))⁻¹ *
      Real.exp (-s ^ 2 / (4 * lam))) := by
    have hb : (0 : ℝ) < (4 * lam)⁻¹ := inv_pos.mpr (by positivity)
    exact ((integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (4 * Real.pi * lam))⁻¹).congr
      (Filter.Eventually.of_forall fun s ↦ by ring_nf)
  have huv : Integrable (u * v) := by
    have hm : AEStronglyMeasurable (fun s : ℝ ↦ u s * v s) volume := by
      have hfcont : Continuous (fun s : ℝ ↦ fFin n s β) := by
        simp_rw [fFin_def]
        exact continuous_finsetProd _ fun j _ ↦
          ((continuous_const.add ((continuous_pow 2).div_const _)).rpow_const
            fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 2 / (β j) ^ 2).ne')
      have hgcont : Continuous (fun s : ℝ ↦ gFin n s β - s * cPartial n β) := by
        simp_rw [gFin_def]
        exact (continuous_finsetSum _ fun j _ ↦
          Real.continuous_arctan.comp (continuous_id.div_const _)).sub
          (continuous_id.mul continuous_const)
      have hv_eq : v = fun s : ℝ ↦ ((Real.sqrt (4 * Real.pi * lam) : ℝ) : ℂ)⁻¹ *
          (Real.exp (-s ^ 2 / (4 * lam)) : ℂ) * (fFin n s β : ℂ) *
          Complex.exp (Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2) :=
        funext fun s ↦ hAux_def n lam β s
      rw [hv_eq]
      refine (Continuous.mul (Complex.continuous_exp.comp (by fun_prop)) ?_).aestronglyMeasurable
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (by fun_prop)))).mul
        (Complex.continuous_ofReal.comp hfcont)).mul
        (Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp hgcont).const_mul
          Complex.I).div_const 2))
    refine hgauss.mono' hm (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.mul_apply, u, v]
    rw [hAux_def, norm_mul, show Complex.I * (s : ℂ) * (c : ℂ) / 2 =
        Complex.I * ((s * c / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul, norm_mul,
      show Complex.I * ((gFin n s β - s * cPartial n β : ℝ) : ℂ) / 2 =
        Complex.I * (((gFin n s β - s * cPartial n β) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one, norm_inv, norm_real, norm_real, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (fFin_pos n s β).le]
    refine mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_pos _).le) ?_
    rw [fFin_def]
    exact Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun j _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by norm_num)
  have hu'v : Integrable (u' * v) := by
    exact (huv.const_mul (Complex.I * (c : ℂ) / 2)).congr
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [Pi.mul_apply, u']; ring)
  have huv' : Integrable (u * v') := by
    have hbd_fn : Integrable (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * lam))⁻¹ *
        Real.exp (-s ^ 2 / (4 * lam)) * (|s| / (2 * lam) +
          |s| * ((∑ j ∈ Finset.range n, (β j)⁻¹ ^ 2) / 2) +
          s ^ 2 * ((∑ j ∈ Finset.range n, (β j)⁻¹ ^ 3) / 2))) :=
      integrable_weighted_gaussian hlam
    have hm : AEStronglyMeasurable (u * v') volume := by
      have hu_cont : Continuous u := Complex.continuous_exp.comp (by fun_prop)
      have hm_lim : Measurable v' := measurable_deriv v
      exact hu_cont.aestronglyMeasurable.mul hm_lim.aestronglyMeasurable
    refine hbd_fn.mono' hm (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Pi.mul_apply, u, v']
    rw [norm_mul, show Complex.I * (s : ℂ) * (c : ℂ) / 2 =
        Complex.I * ((s * c / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, one_mul]
    have hbound := norm_deriv_hAux_le_of_bounds n hlam hβ s
      (abs_deriv_fFin_le_sum n s hβ) (abs_deriv_phase_le_sum n s hβ)
    refine hbound.trans_eq ?_
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ ↦ hu s) (fun s _ ↦ hv s) huv' hu'v huv
  have h1 : (zFin n lam β : ℂ) = ∫ s : ℝ, u s * v s := by
    rw [zFin_eq_hubbard_stratonovich n hlam hβ, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [u, v]
      rw [← mul_assoc, ← hAux_mul_cexp n hlam hβ s])
  have h2 : ∫ s : ℝ, u' s * v s = (Complex.I * (c : ℂ) / 2) * ∫ s : ℝ, u s * v s := by
    dsimp only [u']
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
  dsimp only [u, v'] at hibp
  rw [h2, ← h1] at hibp
  calc (zFin n lam β : ℂ)
      = -(2 / (Complex.I * (c : ℂ))) * (-((Complex.I * (c : ℂ) / 2) * (zFin n lam β : ℂ))) := by
          field_simp [ofReal_ne_zero.mpr hc_pos.ne', Complex.I_ne_zero]
    _ = -(2 / (Complex.I * (c : ℂ))) * ∫ s : ℝ, u s * v' s := by
          rw [← hibp]

/-- Uniform-in-`n` `O(1 / c_n)` bound on `|Z_n(λ, β)|` for `1 ≤ n`, `λ > 0`, and `β ∈ B_2`. -/
theorem abs_zFin_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {β : ℕ → ℝ} (hβ : InBClass 2 β) :
    |zFin n lam β| ≤ (2 / cPartial n β) *
      ∫ s : ℝ, (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
        (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β)) := by
  have hc_pos : 0 < cPartial n β := cPartial_pos hn hβ.pos
  have hibp := zFin_eq_ibp hn hlam hβ.pos
  have hnorm_lhs : ‖(zFin n lam β : ℂ)‖ = |zFin n lam β| := by
    rw [norm_real, Real.norm_eq_abs]
  have hnorm_pref : ‖-(2 / (Complex.I * (cPartial n β : ℂ)))‖ = 2 / cPartial n β := by
    rw [norm_neg, norm_div, norm_mul, norm_I, one_mul, Complex.norm_ofNat, norm_real,
      Real.norm_eq_abs, abs_of_pos hc_pos]
  have hbd_int : Integrable (fun s : ℝ ↦ (Real.sqrt (4 * Real.pi * lam))⁻¹ *
      Real.exp (-s ^ 2 / (4 * lam)) *
        (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β))) := by
    simpa only [mul_div_assoc] using integrable_weighted_gaussian hlam
  have hderiv_int : Integrable (fun s : ℝ ↦ ‖deriv (hAux n lam β) s‖) := by
    refine hbd_int.mono' (measurable_deriv (hAux n lam β)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_deriv_hAux_le n hlam hβ s
  have hint_le : ‖∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
        deriv (hAux n lam β) s‖ ≤
      ∫ s : ℝ, (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
        (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_eq : (fun s : ℝ ↦ ‖Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
          deriv (hAux n lam β) s‖) = fun s : ℝ ↦ ‖deriv (hAux n lam β) s‖ := by
      ext s
      rw [norm_mul, show Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2 =
          Complex.I * ((s * cPartial n β / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, one_mul]
    rw [hnorm_eq]
    exact integral_mono hderiv_int hbd_int fun s ↦ norm_deriv_hAux_le n hlam hβ s
  calc |zFin n lam β| = ‖(zFin n lam β : ℂ)‖ := hnorm_lhs.symm
    _ = ‖-(2 / (Complex.I * (cPartial n β : ℂ)))‖ *
          ‖∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (cPartial n β : ℂ) / 2) *
            deriv (hAux n lam β) s‖ := by rw [hibp, norm_mul]
    _ ≤ (2 / cPartial n β) * ∫ s : ℝ, (Real.sqrt (4 * Real.pi * lam))⁻¹ *
          Real.exp (-s ^ 2 / (4 * lam)) *
          (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β)) := by
          rw [hnorm_pref]
          exact mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_two hc_pos.le)

/-- For `β ∈ B_2 \ B_1` and `λ > 0`, `Z_n(λ, β) → 0` as `n → ∞`. -/
theorem tendsto_zFin_eq_zero_of_pos {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ2 : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    Tendsto (fun n ↦ zFin n lam β) atTop (𝓝 0) := by
  let I : ℝ := ∫ s : ℝ, (Real.sqrt (4 * Real.pi * lam))⁻¹ * Real.exp (-s ^ 2 / (4 * lam)) *
    (|s| / (2 * lam) + |s| * bSum 2 β / 2 + s ^ 2 * bSum 2 β / (2 * specMin β))
  have hbound_tendsto : Tendsto (fun n ↦ (2 / cPartial n β) * I) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (2 : ℝ) / cPartial n β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_cPartial_atTop hβ2 hβ1)
    simpa only [zero_mul] using h0.mul_const I
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simp_rw [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact abs_zFin_le hn hlam hβ2

/-- For `β ∈ B_2 \ B_1` and `λ > 0`, the unrenormalized quartic partition function vanishes
(`Z(λ, β) = 0`). -/
theorem zLim_eq_zero_of_pos {lam : ℝ} (hlam : 0 < lam) {β : ℕ → ℝ}
    (hβ2 : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    zLim lam β = 0 := by
  rw [zLim_def]
  exact (tendsto_zFin_eq_zero_of_pos hlam hβ2 hβ1).limUnder_eq

/-- For `β ∈ B_2 \ B_1`, `Z(1, β) = 0 ≠ 1`. -/
theorem zLim_one_ne_one {β : ℕ → ℝ} (hβ2 : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    zLim 1 β ≠ 1 := by
  rw [zLim_eq_zero_of_pos one_pos hβ2 hβ1]
  exact zero_ne_one

end Papers.arxiv_2504_12818
