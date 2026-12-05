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

public import Papers.arxiv_2504_12818.QuarticRenorm
public import Papers.arxiv_2504_12818.FormalSeriesRenorm
public import Papers.arxiv_2504_12818.DirichletBallSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.PDE.GreenFunction.Ball
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Statement Discrepancies, Counterexamples, and Repairs

Formal counterexamples and sharp repairs under standard Lean axioms for the statement
discrepancies in A. V. Ivanov's *An etude on a renormalization* (`arXiv:2504.12818`, DOI
`10.1142/S0219025725500092`):

1. **Lemma 4** (`34-l-4`, `34_eng.tex:319,358`): `Z(1, β) = 1` vs `Z(0, β) = 1`.
2. **Theorem 2** (`34-t-2`, `34_eng.tex:377,379,381-382`): omitted coupling `λ` in `β_r(Λ)` and
   `N(Λ)` exponent, and factor-of-2 prefactor `(π λ)^{-1/2}` vs `(4 π λ)^{-1/2}`.
3. **Example 2 & Definition 7** (`34-e-8`, `34_eng.tex:246`; `34-d-5`, `34_eng.tex:261`):
   discontinuity of `1_{[0, a]}` (repaired by `(1 + x^2)⁻¹`) and `s ≠ 0` guard in shift divergence.
4. **Example 1** (`34-e-7`, `34_eng.tex:140-141`): missing closing cyclic Green factor `G(x_k, x_1)`
   refuted on the 3D unit ball `B³` via `4π/45 ≠ b₂(β) ≤ 7/36`, and repaired via the cyclic trace
   identity `∫_{B^k} ∏ G(x_m, x_{m+1}) = b_k(β)`.
5. **Remark 2** (`34-r-1`, `34_eng.tex:121`): sign slip `β_j - Im(s)` vs `β_j + Im(s)`.

## Source correspondence

`34_eng.tex:120-144,235-262,318-385`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex
open scoped NNReal ENNReal

/-! ## Lemma 4 (`34-l-4`): `Z(1, β) = 0 ≠ 1` vs `Z(0, β) = 1` -/

/-- No sequence `β ∈ B_2 \ B_1` can satisfy both `∀ λ > 0, Z(λ, β) = 0` and `Z(1, β) = 1`. -/
theorem lemma_4_inconsistent {β : ℕ → ℝ} (hβ2 : InBClass 2 β) (hβ1 : ¬ InBClass 1 β) :
    ¬ ((∀ lam : ℝ, 0 < lam → zLim lam β = 0) ∧ zLim 1 β = 1) := by
  rintro ⟨_, h1⟩
  exact zLim_one_ne_one hβ2 hβ1 h1

/-- Concrete `harmonicSpectrum ∈ B_2 \ B_1` witness for Lemma 4 (`Z(1, β) = 0 ≠ 1`,
repaired at `Z(0, β) = 1`). -/
theorem lemma_4_harmonic_witness :
    InBClass 2 harmonicSpectrum ∧ ¬ InBClass 1 harmonicSpectrum ∧
      zLim 1 harmonicSpectrum = 0 ∧ zLim 1 harmonicSpectrum ≠ 1 ∧ zLim 0 harmonicSpectrum = 1 :=
  ⟨harmonicSpectrum_inB2, harmonicSpectrum_not_inB1,
    zLim_eq_zero_of_pos one_pos harmonicSpectrum_inB2 harmonicSpectrum_not_inB1,
    zLim_one_ne_one harmonicSpectrum_inB2 harmonicSpectrum_not_inB1,
    zLim_zero_lam harmonicSpectrum_inB2.pos⟩

/-! ## Theorem 2 (`34-t-2`): scaling `λ` in `N(Λ)`, `β_r(Λ)`, and prefactor `(4 π λ)^{-1/2}` -/

/-- For `λ ≠ 1` and `r(Λ) + θ ≠ 0`, `renormMult` differs strictly from the unscaled exponent
`exp (-(r(Λ) + θ)^2 / 4)` in `34_eng.tex:377` (`34-31`). -/
theorem renormMult_ne_unscaled {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) (R : RegularizingData β)
    {lam θ Λ : ℝ} (hlam : lam ≠ 1) (hr : R.r Λ + θ ≠ 0)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < R.ρ x) (hΛ : Summable (invRegBeta β R.ρ Λ))
    (hne : ∀ j, betaRenorm β R lam θ Λ j ≠ 0) :
    renormMult lam β R θ Λ ≠ Complex.exp (-((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) *
      ∏' j : ℕ, ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2) := by
  intro heq
  have hnz := (tendsto_renormMultFin hβ R lam θ hpos hΛ hne).2
  let P : ℂ :=
    ∏' j : ℕ, ((regBeta β R.ρ Λ j : ℂ) / (betaRenorm β R lam θ Λ j : ℂ)) ^ ((1 : ℂ) / 2)
  have hP_ne : P ≠ 0 := by
    intro hp0
    apply hnz
    rw [renormMult_def]; change Complex.exp _ * P = 0; rw [hp0, mul_zero]
  have hnorm : ‖renormMult lam β R θ Λ‖ =
      ‖Complex.exp (-((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) * P‖ := congrArg norm heq
  rw [renormMult_def] at hnorm
  change ‖Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) * P‖ =
    ‖Complex.exp (-((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4) * P‖ at hnorm
  rw [norm_mul, norm_mul] at hnorm
  have hexp_eq : ‖Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4)‖ =
      ‖Complex.exp (-((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4)‖ :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hP_ne) hnorm
  have hL : ‖Complex.exp (-(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4)‖ =
      Real.exp (-lam * (R.r Λ + θ) ^ 2 / 4) := by
    rw [show -(lam : ℂ) * ((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4 =
      ((-lam * (R.r Λ + θ) ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp, ofReal_re]
  have hR : ‖Complex.exp (-((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4)‖ =
      Real.exp (-(R.r Λ + θ) ^ 2 / 4) := by
    rw [show -((R.r Λ : ℂ) + (θ : ℂ)) ^ 2 / 4 =
      ((-(R.r Λ + θ) ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp, ofReal_re]
  rw [hL, hR] at hexp_eq
  have harg := Real.exp_injective hexp_eq
  have hsq : (R.r Λ + θ) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  exact hlam (mul_right_cancel₀ hsq (by linarith))

/-- Concrete witness for the `λ`-scaling typo in `betaRenorm` and factor-of-2 prefactor typo in
`zRenorm` on `harmonicSpectrum` (`34_eng.tex:379,381-382`). -/
theorem theorem_2_harmonic_witness (Λ : ℝ)
    (hr : (canonicalRegularizingData harmonicSpectrum_inB2 harmonicSpectrum_not_inB1).r Λ + 1 ≠ 0) :
    betaRenorm harmonicSpectrum
      (canonicalRegularizingData harmonicSpectrum_inB2 harmonicSpectrum_not_inB1) 2 1 Λ 0 ≠
      regBeta harmonicSpectrum
        (canonicalRegularizingData harmonicSpectrum_inB2 harmonicSpectrum_not_inB1).ρ Λ 0 -
        ((canonicalRegularizingData harmonicSpectrum_inB2 harmonicSpectrum_not_inB1).r Λ + 1) ∧
    ∃ θ : ℝ, (Real.sqrt (Real.pi * 1))⁻¹ * ∫ s : ℝ,
      Real.exp (-s ^ 2 / (4 * 1)) * fLim s harmonicSpectrum *
        Real.cos (s * θ / 2 + gRenorm s harmonicSpectrum 0 / 2) ≠
      zRenorm 1 harmonicSpectrum 0 θ :=
  ⟨betaRenorm_ne_unscaled _ (by norm_num) hr 0,
    zRenorm_ne_uncorrected_prefactor one_pos harmonicSpectrum_inB2 0⟩

/-! ## Example 2 (`34-e-8`) & Definition 7 (`34-d-5`) -/

/-- No `RegularizingData β` can have `ρ = (Set.Icc 0 a).indicator 1` for `a ≥ 0` (`34-e-8`). -/
theorem example_2_indicator_not_regularizing (β : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (R : RegularizingData β) :
    R.ρ ≠ (Set.Icc (0 : ℝ) a).indicator (fun _ ↦ (1 : ℝ)) := by
  intro h
  exact indicator_Icc_not_continuousOn ha (h ▸ R.continuousOn_ρ)

/-- Non-vacuity of `RegularizingData harmonicSpectrum` via `(1 + x^2)⁻¹` repairing `34-e-8`. -/
theorem example_2_canonical_harmonic_nonempty : Nonempty (RegularizingData harmonicSpectrum) :=
  ⟨canonicalRegularizingData harmonicSpectrum_inB2 harmonicSpectrum_not_inB1⟩

/-- If `h Λ` is continuous at `0` and `h Λ s → 0` as `s → 0`, then `h Λ 0 = 0` so `|h Λ 0|`
cannot tend to `+∞` as `Λ → +∞` (explaining the `s ≠ 0` guard in `IsAdmissibleRenormShift`,
`34-d-5`). -/
theorem def_7_shift_at_zero_contradiction (h : ℝ → ℝ → ℝ)
    (hcont : ∀ Λ : ℝ, ContinuousAt (h Λ) 0) (hlim : ∀ Λ : ℝ, Tendsto (h Λ) (𝓝 0) (𝓝 0)) :
    (∀ Λ : ℝ, h Λ 0 = 0) ∧ ¬ Tendsto (fun Λ : ℝ ↦ |h Λ 0|) atTop atTop := by
  have hz : ∀ Λ : ℝ, h Λ 0 = 0 := fun Λ ↦ tendsto_nhds_unique (hcont Λ).tendsto (hlim Λ)
  refine ⟨hz, fun ht ↦ ?_⟩
  obtain ⟨Λ, hΛ⟩ := Filter.eventually_atTop.mp (ht (Ioi_mem_atTop 1))
  have h1 := hΛ Λ le_rfl
  rw [Set.mem_Ioi] at h1
  dsimp only at h1
  rw [hz Λ, abs_zero] at h1
  linarith

/-! ## Remark 2 (`34-r-1`): sign of `Im(s)` in spectral shift -/

/-- Counterexample to the sign slip `β_j - Im(s)` in `34_eng.tex:121` (`34-r-1`): for
`β = harmonicSpectrum` (`μ(β) = 1`) and `s = 2 * I`, `-μ(β) < Im(s)` holds while `β_0 - Im(s) < 0`
and `∀ j, 0 < β_j + Im(s)`. -/
theorem remark_2_sign_counterexample :
    let s : ℂ := (2 : ℂ) * Complex.I;
    -specMin harmonicSpectrum < s.im ∧ harmonicSpectrum 0 - s.im < 0 ∧
      ∀ j : ℕ, 0 < harmonicSpectrum j + s.im := by
  have hmin : specMin harmonicSpectrum = 1 := by
    have h0 : harmonicSpectrum 0 = 1 := by simp
    exact le_antisymm ((specMin_le harmonicSpectrum_inB2 0).trans_eq h0) <| by
      obtain ⟨j₀, _, heq⟩ := exists_isLeast_specMin harmonicSpectrum_inB2
      rw [heq]; simp [harmonicSpectrum_apply]
  refine ⟨by simp [hmin]; norm_num, by simp, fun j ↦ ?_⟩
  have hp : 0 < harmonicSpectrum j := harmonicSpectrum_inB2.pos j
  have him : ((2 : ℂ) * Complex.I).im = 2 := by norm_num
  rw [him]
  positivity

/-- Sharp repair of `34-r-1` (`34_eng.tex:121`): for `-specMin β < s.im`, absorbing `Im(s)` shifts
the spectrum to `β_j + s.im` (not `β_j - s.im`) with prefactor `∏ √(β_j / (β_j + s.im))`. -/
theorem phiFinC_shift_im (n : ℕ) {k : ℕ} {β : ℕ → ℝ} (hβ : InBClass k β) {s : ℂ}
    (hs : -specMin β < s.im) :
    phiFinC n s β = (∏ j ∈ Finset.range n,
        ((Real.sqrt (β j / (β j + s.im)) : ℝ) : ℂ)) *
      phiFin n s.re (fun j ↦ β j + s.im) := by
  have hpos (j : ℕ) : 0 < β j + s.im := by linarith [specMin_le hβ j]
  rw [phiFinC_eq_prod_cpow n hβ hs, phiFin_eq_prod_cpow n s.re hpos, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbj := hβ.pos j
  have hbm := hpos j
  let r : ℝ := (β j + s.im) / β j
  have hr : 0 < r := div_pos hbm hbj
  let w : ℂ := 1 - Complex.I * (s.re : ℂ) / ((β j + s.im : ℝ) : ℂ)
  have hw_re : 0 < w.re := by
    dsimp [w]
    rw [mul_div_assoc, ← ofReal_div, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    norm_num
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, zero_re] at hw_re; exact hw_re.false
  have hmul : (1 : ℂ) - Complex.I * s / (β j : ℂ) = (r : ℂ) * w := by
    dsimp [r, w]
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast
    have hbjc : (β j : ℂ) ≠ 0 := ofReal_ne_zero.mpr hbj.ne'
    have hbmc : (β j : ℂ) + (s.im : ℂ) ≠ 0 := by
      rw [← ofReal_add]; exact ofReal_ne_zero.mpr hbm.ne'
    field_simp [hbjc, hbmc]
    ring_nf
    simp [Complex.I_sq]
  rw [hmul]
  have hlog : Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) + Complex.log w :=
    log_ofReal_mul hr hw_ne
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw_ne), hlog, add_mul,
    Complex.exp_add, ← cpow_def_of_ne_zero hw_ne, show (Real.log r : ℂ) * (-(1 : ℂ) / 2) =
      ((Real.log r * (-(1 : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    show Real.exp (Real.log r * (-(1 : ℝ) / 2)) = Real.sqrt (β j / (β j + s.im)) by
      rw [← Real.rpow_def_of_pos hr, Real.sqrt_eq_rpow,
        show β j / (β j + s.im) = r⁻¹ by dsimp [r]; rw [inv_div],
        inv_rpow hr.le, ← Real.rpow_neg hr.le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring]]

/-! ## Example 1 (`34-e-7`): missing closing cyclic Green factor `G(x_k, x_1)` -/

section

open TauCeti TauCeti.PDE
open scoped InnerProductSpace RealInnerProductSpace Laplacian

private lemma volume_real_unitBall_three :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma contDiff_paraboloid_three :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - ‖x‖ ^ 2) / 6) := by
  have hsq : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ :=
      funext fun x ↦ (real_inner_self_eq_norm_sq x).symm
    rw [heq]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  exact (contDiff_const.sub hsq).div_const 6

private lemma laplacian_paraboloid_three (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((1 - ‖y‖ ^ 2) / 6 : ℝ)) x = (-1 : ℝ) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (1 - ‖y‖ ^ 2) / 6
  let f₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ (1 / 6 : ℝ)
  let f₂ : EuclideanSpace ℝ (Fin 3) → ℝ := (1 / 6 : ℝ) • fun y ↦ ‖y‖ ^ 2
  have heq : f = f₁ - f₂ := by
    ext y; dsimp only [f, f₁, f₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsq_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
    have h : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
    rw [h]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  have hf1 : ContDiffAt ℝ 2 f₁ x := contDiff_const.contDiffAt
  have hf2 : ContDiffAt ℝ 2 f₂ x := (hsq_cd.const_smul (1 / 6 : ℝ)).contDiffAt
  change Δ f x = (-1 : ℝ)
  rw [heq, ContDiffAt.laplacian_sub hf1 hf2]
  have h1 : Δ f₁ x = 0 := by simp [f₁, InnerProductSpace.laplacian_const]
  have h2 : Δ f₂ x = 1 := by
    rw [InnerProductSpace.laplacian_smul (1 / 6 : ℝ) hsq_cd.contDiffAt,
      TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]
    norm_num
  rw [h1, h2]
  norm_num

/-- On the 3D unit ball `B³`, the unclosed double integral of the actual Dirichlet Green's
kernel `unitBallGreenKernel 3` evaluates explicitly to `4π / 45` (`34_eng.tex:140-141`). -/
theorem example_1_B3_unclosed_integral :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        unitBallGreenKernel 3 x y = 4 * Real.pi / 45 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let Ω := unitBallOpens 3
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hν_ne : ν Set.univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top.ne
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hfinΩ : IsFiniteMeasure (volume.restrict (Ω : Set E)) := hfin
  let oneLp : Lp ℝ 2 ν := indicatorConstLp 2 MeasurableSet.univ hν_ne (1 : ℝ)
  let w : E → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) / 6
  have hw_cd : ContDiff ℝ 2 w := contDiff_paraboloid_three
  have hw_bdry : ∀ x ∈ frontier (Ω : Set E), w x = 0 := by
    intro x hx
    rw [coe_unitBallOpens, frontier_ball (0 : E) one_ne_zero, Metric.mem_sphere,
      dist_zero_right] at hx
    dsimp only [w]
    rw [hx, one_pow, sub_self, zero_div]
  have hΔ_eq : -Δ w = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
    dsimp only [Pi.neg_apply]; rw [laplacian_paraboloid_three x, neg_neg]
  have hΔ_mem : MemLp (Δ w) 2 (volume.restrict (Ω : Set E)) := by
    have hfun : Δ w = fun _ ↦ (-1 : ℝ) := funext laplacian_paraboloid_three
    rw [hfun]
    exact memLp_const (-1 : ℝ)
  obtain ⟨u, hu_val, hu_sol⟩ :=
    TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
      (Omega := Ω) Metric.isBounded_ball hw_cd.contDiffOn hw_cd.continuous.continuousOn
      hw_bdry hΔ_mem
  have hrhs_lp : hΔ_mem.neg.toLp (-Δ w) = oneLp := by
    refine Lp.ext ?_
    filter_upwards [hΔ_mem.neg.coeFn_toLp, indicatorConstLp_coeFn (p := 2)
      (hs := MeasurableSet.univ) (hμs := hν_ne) (c := (1 : ℝ))] with x hx1 hx2
    rw [hx1, hx2, hΔ_eq, Set.indicator_univ]
  rw [hrhs_lp] at hu_sol
  obtain ⟨hcoeff, hcoercive⟩ :=
    TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (Omega := Ω) Metric.isBounded_ball
  have hueq : u = TauCeti.PDE.weakSolutionDirichlet hcoeff hcoercive oneLp :=
    TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoercive hu_sol
  have hop_eq : unitBallGreenOp 3 (by decide) oneLp = W1p.value (u : W1p volume Ω 2) := by
    rw [unitBallGreenOp_eq_dirichletSolutionOperator (by decide) hcoeff hcoercive,
      TauCeti.PDE.dirichletSolutionOperator_apply, ← hueq]
  have hres := volume_restrict_closedBall_eq_ball (n := 3) (by decide)
  have hinner_eq : ∫ x in Metric.closedBall (0 : E) 1, ∫ y in Metric.closedBall (0 : E) 1,
      unitBallGreenKernel 3 x y = ⟪oneLp, unitBallGreenOp 3 (by decide) oneLp⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ hν_ne
      (unitBallGreenOp 3 (by decide) oneLp)]
    simp_rw [hres]
    have hset : ∫ x in Set.univ, (unitBallGreenOp 3 (by decide) oneLp) x ∂ν =
        ∫ x in Metric.ball (0 : E) 1, (unitBallGreenOp 3 (by decide) oneLp) x := setIntegral_univ
    rw [hset]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitBallGreenOp (by decide : 2 ≤ 3) oneLp] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ) (hμs := hν_ne)
      (c := (1 : ℝ))] with y hy
    rw [hy, Set.indicator_univ, mul_one]
  rw [hinner_eq, hop_eq, L2.inner_indicatorConstLp_one MeasurableSet.univ hν_ne]
  have hu_int : ∫ x in Set.univ, W1p.value (u : W1p volume Ω 2) x ∂ν =
      ∫ x in Metric.ball (0 : E) 1, w x := by
    rw [setIntegral_univ]
    exact integral_congr_ae hu_val
  rw [hu_int]
  have hi0 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (Metric.ball 0 1) volume :=
    integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
  have hi2 : IntegrableOn (fun x : E ↦ ‖x‖ ^ (2 : ℝ)) (Metric.ball 0 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hsub_eq : (fun x : E ↦ w x) = fun x : E ↦ (1 / 6 : ℝ) * (1 : ℝ) -
      (1 / 6 : ℝ) * ‖x‖ ^ (2 : ℝ) := funext fun x ↦ by
    dsimp only [w]; rw [Real.rpow_two]; ring
  rw [hsub_eq, integral_sub (hi0.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, Measure.real_def,
    show ((volume (Metric.ball (0 : E) 1)).toReal) = volume.real (Metric.ball (0 : E) 1) from rfl,
    volume_real_unitBall_three, smul_eq_mul, mul_one]
  have hball2 := TauCeti.integral_norm_rpow_ball
    (E := E) (mu := volume) (s := 2) (by rw [finrank_euclideanSpace_fin]; norm_num)
    zero_le_one
  rw [finrank_euclideanSpace_fin, volume_real_unitBall_three, one_rpow] at hball2
  rw [hball2]
  ring

private lemma unitBallGreenKernel_three_le {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (hxy : x ≠ y) :
    0 ≤ unitBallGreenKernel 3 x y ∧
      unitBallGreenKernel 3 x y ≤ (4 * Real.pi)⁻¹ * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) := by
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  refine ⟨(unitBallGreenKernel_pos (by decide) hx' hy' hxy).le, ?_⟩
  rw [unitBallGreenKernel_of_ne_two (by decide), TauCeti.ballGreenKernel_def,
    TauCeti.newtonianKernel_three, norm_sub_rev y x, TauCeti.ballGreenCorrector_def,
    volume_real_unitBall_three]
  have hQ_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 := by
    apply TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hcs : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x y)).1
  have hQ_le : ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 ≤ (1 + ‖x‖) ^ 2 := by
    have hxy_prod : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [sq_nonneg ‖x‖]
    have h2 : -2 * ⟪x, y⟫_ℝ ≤ 2 * ‖x‖ := by
      have : ‖x‖ * ‖y‖ ≤ ‖x‖ := by nlinarith [norm_nonneg x]
      linarith
    nlinarith
  have hpow : ((1 + ‖x‖) ^ 2) ^ ((2 - (3 : ℝ)) / 2) ≤
      (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (3 : ℝ)) / 2) :=
    Real.rpow_le_rpow_of_nonpos hQ_pos hQ_le (by norm_num)
  have h1x_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hlhs : ((1 + ‖x‖) ^ 2) ^ ((2 - (3 : ℝ)) / 2) = (1 + ‖x‖)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]
    norm_num
    exact Real.rpow_neg_one (1 + ‖x‖)
  rw [hlhs] at hpow
  have hc_eq : (((3 : ℝ) * ((3 : ℝ) - 2) * (4 * Real.pi / 3))⁻¹) = (4 * Real.pi)⁻¹ := by
    have : (3 : ℝ) * ((3 : ℝ) - 2) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
    rw [this]
  simp only [Nat.cast_ofNat]
  rw [hc_eq]
  have hcorr : (4 * Real.pi)⁻¹ * (1 + ‖x‖)⁻¹ ≤
      (4 * Real.pi)⁻¹ * (‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1) ^ ((2 - (3 : ℝ)) / 2) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  have hnewt : (4 * Real.pi * ‖x - y‖)⁻¹ = (4 * Real.pi)⁻¹ * ‖x - y‖⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  rw [hnewt]
  linarith

private lemma integral_ball_three_inv_sub_sq {x : EuclideanSpace ℝ (Fin 3)}
    (_hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2)
      (Metric.ball x (1 + ‖x‖)) volume ∧
    ∫ y in Metric.ball x (1 + ‖x‖),
        (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2 =
      (1 + ‖x‖) / (12 * Real.pi) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let R : ℝ := 1 + ‖x‖
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg x]
  have hm2 : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-2 : ℝ)) (Metric.ball x R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) x
  have hm1 : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-1 : ℝ)) (Metric.ball x R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) x
  have h0 : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (0 : ℝ)) (Metric.ball x R) volume :=
    TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) x
  have hexpand (y : E) : (‖x - y‖⁻¹ - R⁻¹) ^ 2 =
      ‖x - y‖ ^ (-2 : ℝ) - 2 * R⁻¹ * ‖x - y‖ ^ (-1 : ℝ) + R⁻¹ ^ 2 * ‖x - y‖ ^ (0 : ℝ) := by
    have hneg1 : ‖x - y‖⁻¹ = ‖x - y‖ ^ (-1 : ℝ) := (Real.rpow_neg_one ‖x - y‖).symm
    have hneg2 : ‖x - y‖⁻¹ ^ 2 = ‖x - y‖ ^ (-2 : ℝ) := by
      rw [hneg1, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [Real.rpow_zero]
    calc (‖x - y‖⁻¹ - R⁻¹) ^ 2 = ‖x - y‖⁻¹ ^ 2 - 2 * R⁻¹ * ‖x - y‖⁻¹ + R⁻¹ ^ 2 * 1 := by ring
      _ = ‖x - y‖ ^ (-2 : ℝ) - 2 * R⁻¹ * ‖x - y‖ ^ (-1 : ℝ) + R⁻¹ ^ 2 * 1 := by
          rw [hneg2, ← hneg1]
  have hm21 : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (-2 : ℝ) - 2 * R⁻¹ * ‖x - y‖ ^ (-1 : ℝ))
      (Metric.ball x R) volume := hm2.sub (hm1.const_mul _)
  have hint_inner : IntegrableOn (fun y : E ↦
      ‖x - y‖ ^ (-2 : ℝ) - 2 * R⁻¹ * ‖x - y‖ ^ (-1 : ℝ) + R⁻¹ ^ 2 * ‖x - y‖ ^ (0 : ℝ))
      (Metric.ball x R) volume :=
    hm21.add (h0.const_mul _)
  have hint : IntegrableOn (fun y : E ↦ (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - R⁻¹) ^ 2)
      (Metric.ball x R) volume :=
    (hint_inner.const_mul ((4 * Real.pi)⁻¹ ^ 2)).congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [hexpand y])
  refine ⟨hint, ?_⟩
  have h_ae : (fun y : E ↦ (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - R⁻¹) ^ 2) =
      fun y : E ↦ (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖ ^ (-2 : ℝ) -
        2 * R⁻¹ * ‖x - y‖ ^ (-1 : ℝ) + R⁻¹ ^ 2 * ‖x - y‖ ^ (0 : ℝ)) :=
    funext fun y ↦ by rw [hexpand y]
  rw [h_ae, integral_const_mul, integral_add hm21 (h0.const_mul _),
    integral_sub hm2 (hm1.const_mul _), integral_const_mul, integral_const_mul]
  have hi2 := TauCeti.integral_norm_sub_rpow_ball (E := E) (mu := volume) (s := -2)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hR_pos.le x
  have hi1 := TauCeti.integral_norm_sub_rpow_ball (E := E) (mu := volume) (s := -1)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hR_pos.le x
  have hi0 := TauCeti.integral_norm_sub_rpow_ball (E := E) (mu := volume) (s := 0)
    (by rw [finrank_euclideanSpace_fin]; norm_num) hR_pos.le x
  rw [finrank_euclideanSpace_fin, volume_real_unitBall_three] at hi2 hi1 hi0
  rw [hi2, hi1, hi0]
  have h32 : (3 : ℝ) + -2 = 1 := by norm_num
  have h31 : (3 : ℝ) + -1 = 2 := by norm_num
  have h30 : (3 : ℝ) + 0 = 3 := by norm_num
  simp only [Nat.cast_ofNat]
  rw [h32, h31, h30, Real.rpow_one, show (R ^ (2 : ℝ)) = R ^ 2 from Real.rpow_two R,
    show (R ^ (3 : ℝ)) = R ^ 3 from by norm_cast]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hR_pos.ne']
  ring

/-- Rigorous Hilbert–Schmidt upper bound `b_2(β) ≤ 7 / 36` for the 3D unit-ball Dirichlet
Laplacian spectrum (`34_eng.tex:142-143`). -/
theorem example_1_B3_bSum_two_le :
    bSum 2 (unitBallEigenvalues 3 (by decide)) ≤ 7 / 36 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hfin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hres := volume_restrict_closedBall_eq_ball (n := 3) (by decide)
  have hcyc := unitBall_cyclic_trace_eq_bSum (n := 3) (k := 2) (Or.inr rfl) le_rfl
  rw [← hcyc]
  let S : Set (Fin 2 → E) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : E) 1
  have hvol_res : (volume : Measure (Fin 2 → E)).restrict S = Measure.pi fun _ : Fin 2 ↦ ν := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    congr 1; funext _; exact hres
  have hrew : (fun p : Fin 2 → E ↦ ∏ m : Fin 2, unitBallGreenKernel 3 (p m) (p (cycleNext m))) =
      fun p : Fin 2 → E ↦ (unitBallGreenKernel 3 (p 0) (p 1)) ^ 2 := by
    ext p
    rw [Fin.prod_univ_two]
    have hc0 : cycleNext (0 : Fin 2) = 1 := by ext; simp [cycleNext_def]
    have hc1 : cycleNext (1 : Fin 2) = 0 := by ext; simp [cycleNext_def]
    rw [hc0, hc1, unitBallGreenKernel_comm 3 (p 1) (p 0), sq]
  change ∫ p in S, ∏ m : Fin 2, unitBallGreenKernel 3 (p m) (p (cycleNext m)) ≤ 7 / 36
  rw [hvol_res, hrew]
  let mp := MeasureTheory.measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)
  have hpi2 : (fun p : Fin 2 → E ↦ (unitBallGreenKernel 3 (p 0) (p 1)) ^ 2) =
      fun p ↦ (fun q : E × E ↦ (unitBallGreenKernel 3 q.1 q.2) ^ 2)
        ((MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ E) p) := rfl
  rw [hpi2, mp.integral_comp' (fun q : E × E ↦ (unitBallGreenKernel 3 q.1 q.2) ^ 2)]
  have hmem2 := unitBallGreenKernel_memLp_two_prod (n := 3) (Or.inr rfl)
  have hsq_int : Integrable (fun p : E × E ↦ (unitBallGreenKernel 3 p.1 p.2) ^ 2)
      (ν.prod ν) := hmem2.integrable_sq
  rw [integral_prod _ hsq_int]
  have hslice_int : ∀ᵐ x ∂ν, Integrable (fun y : E ↦ (unitBallGreenKernel 3 x y) ^ 2) ν :=
    hsq_int.prod_right_ae
  have hinner_le : ∀ᵐ x ∂ν, (∫ y : E, (unitBallGreenKernel 3 x y) ^ 2 ∂ν) ≤
      (1 + ‖x‖) / (12 * Real.pi) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hslice_int] with x hx hy_int
    have hne_x : ∀ᵐ y ∂ν, x ≠ y := by
      have hsing : ν {x} = 0 :=
        le_zero_iff.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
      filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy using Ne.symm hy
    have hpt : (fun y : E ↦ (unitBallGreenKernel 3 x y) ^ 2) ≤ᵐ[ν]
        fun y : E ↦ (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_ball, hne_x] with y hy hxy
      obtain ⟨hnn, hbd⟩ := unitBallGreenKernel_three_le hx hy hxy
      exact (pow_le_pow_left₀ hnn hbd 2).trans_eq (mul_pow _ _ 2)
    obtain ⟨hint_R, hint_R_eq⟩ := integral_ball_three_inv_sub_sq hx
    have hsub_ball : Metric.ball (0 : E) 1 ⊆ Metric.ball x (1 + ‖x‖) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ < 1 + ‖x‖ := by linarith
    have hint_ball : Integrable (fun y : E ↦
        (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2) ν :=
      hint_R.mono_set hsub_ball
    calc ∫ y : E, (unitBallGreenKernel 3 x y) ^ 2 ∂ν
      _ ≤ ∫ y : E, (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2 ∂ν :=
          integral_mono_ae hy_int hint_ball hpt
      _ ≤ ∫ y in Metric.ball x (1 + ‖x‖),
            (4 * Real.pi)⁻¹ ^ 2 * (‖x - y‖⁻¹ - (1 + ‖x‖)⁻¹) ^ 2 :=
          setIntegral_mono_set hint_R (ae_of_all _ fun y ↦ by positivity)
            (ae_of_all _ hsub_ball)
      _ = (1 + ‖x‖) / (12 * Real.pi) := hint_R_eq
  have hlhs_int : Integrable (fun x : E ↦ ∫ y : E, (unitBallGreenKernel 3 x y) ^ 2 ∂ν) ν :=
    hsq_int.integral_prod_left
  have hi0 : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (Metric.ball 0 1) volume :=
    integrableOn_const Metric.isBounded_ball.measure_lt_top.ne
  have hi1 : IntegrableOn (fun x : E ↦ ‖x‖ ^ (1 : ℝ)) (Metric.ball 0 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hrhs_int : Integrable (fun x : E ↦ (1 + ‖x‖) / (12 * Real.pi)) ν := by
    have heq : (fun x : E ↦ (1 + ‖x‖) / (12 * Real.pi)) =
        fun x : E ↦ (12 * Real.pi)⁻¹ * ((1 : ℝ) + ‖x‖ ^ (1 : ℝ)) := funext fun x ↦ by
      rw [Real.rpow_one]; ring
    rw [heq]
    exact (hi0.add hi1).const_mul _
  calc ∫ x : E, ∫ y : E, (unitBallGreenKernel 3 x y) ^ 2 ∂ν ∂ν
    _ ≤ ∫ x : E, (1 + ‖x‖) / (12 * Real.pi) ∂ν :=
        integral_mono_ae hlhs_int hrhs_int hinner_le
    _ = (12 * Real.pi)⁻¹ *
          ((∫ _ in Metric.ball (0 : E) 1, (1 : ℝ)) +
            ∫ x in Metric.ball (0 : E) 1, ‖x‖ ^ (1 : ℝ)) := by
        have heq : (fun x : E ↦ (1 + ‖x‖) / (12 * Real.pi)) =
            fun x : E ↦ (12 * Real.pi)⁻¹ * ((1 : ℝ) + ‖x‖ ^ (1 : ℝ)) := funext fun x ↦ by
          rw [Real.rpow_one]; ring
        change ∫ x in Metric.ball (0 : E) 1, (1 + ‖x‖) / (12 * Real.pi) = _
        rw [heq, integral_const_mul, integral_add hi0 hi1]
    _ = 7 / 36 := by
        rw [setIntegral_const, Measure.real_def,
          show (volume (Metric.ball (0 : E) 1)).toReal = volume.real (Metric.ball (0 : E) 1) from
            rfl,
          smul_eq_mul, mul_one]
        have hb1 := TauCeti.integral_norm_rpow_ball (E := E) (mu := volume) (s := 1)
          (by rw [finrank_euclideanSpace_fin]; norm_num) zero_le_one
        rw [finrank_euclideanSpace_fin, volume_real_unitBall_three, one_rpow] at hb1
        rw [hb1, volume_real_unitBall_three]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring

/-- Counterexample to the unclosed trace formula in `Example 1` (`34-e-7`,
`34_eng.tex:140-141`): on `B³` (`n = 3, k = 2`), the actual Dirichlet Green's kernel satisfies
`∫_{B³} ∫_{B³} G(x, y) = 4π / 45 > 7 / 36 ≥ b_2(β)`. -/
theorem example_1_unclosed_counterexample :
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        unitBallGreenKernel 3 x y ≠
      bSum 2 (unitBallEigenvalues 3 (by decide)) := by
  have h1 := example_1_B3_unclosed_integral
  have h2 := example_1_B3_bSum_two_le
  have hpi : 3 < Real.pi := Real.pi_gt_three
  linarith

/-- Repaired cyclic Green-function trace identity for `Example 1` (`34-e-7`) in dimensions
`n = 2, 3` and every cycle length `k ≥ 2`: adding the closing factor `G(x_{k-1}, x_0)` gives
`∫_{B^k} ∏ G(x_m, x_{m+1}) = b_k(β)`. -/
theorem example_1_cyclic_trace_repair {n k : ℕ} (hn : n = 2 ∨ n = 3) (hk : 2 ≤ k) :
    ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∏ m : Fin k, unitBallGreenKernel n (x m) (x (cycleNext m)) =
        bSum k (unitBallEigenvalues n (by omega)) :=
  unitBall_cyclic_trace_eq_bSum hn hk

end

end Papers.arxiv_2504_12818
