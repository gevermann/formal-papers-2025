module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, "Spectral
   parameter power series for Zakharov-Shabat direct and inverse scattering problems",
   arXiv:2505.02169 (v1), https://arxiv.org/abs/2505.02169, DOI:
   https://doi.org/10.1002/mma.11205. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02169.SchrodingerSPPS
public import Papers.arxiv_2505_02169.SolitonPoeschlTeller

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Zakharov-Shabat Jost SPPS Representations, Tail Estimates, and Potential Recovery

Formalization of Section 3.3 of Vladislav V. Kravchenko, *Spectral parameter power series for
Zakharov-Shabat direct and inverse scattering problems* (`arXiv:2505.02169v1`), under standard Lean
axioms, together with three source-erratum repairs and counterexamples on `qEx2 2`:

1. `L_{1,1}(ℝ)` Faddeev membership of `zsPot1 q` and `zsPot2 q`, ZS SPPS coefficients
   `zsRightSPPSCoeff` (`a_n = a_{1,n}`) and `zsLeftSPPSCoeff` (`b_n = b_{1,n}`), and `(592)`.
2. Theorem `Th SPPS for ZS` (`(623)–(639)`): Cayley-disk series representations for `φ₁, φ₂, ψ₁`,
   and `ψ₂`, `ℓ²` summability, `TauCeti.HardySpace` (`H²(𝔻)`) membership and Cayley evaluations,
   and `ρ = i / 2` formulas `(753)–(760)`.
3. Theorem `Th estimates` (`(669)–(688)`): upper-half-plane remainder estimates (Erratum 1 repair:
   `|e^{-i ρ x}| = exp (+Im ρ · x)` for `φ₁, φ₂`), real-line `L²(ℝ)` bounds and convergence to `0`,
   plus `erratum1_counterexample` on `qEx2 2` at `x = 1`, `N = 0`.
4. Theorem `Th q from b0 and a0` (`(713)–(731)`): guarded recovery formulas `(713)–(720)` and
   `(724)–(731)`, globally nonvanishing recovery dividing by `(1 + Re b₀)² + (Im b₀)²` and
   `(1 + Re a₀)² + (Im a₀)²`, and `erratum2_counterexample` / `erratum3_counterexample` on
   `qEx2 2` at `x = 0`.
-/

public section

namespace Papers.arxiv_2505_02169

open MeasureTheory Filter Set Complex Finset
open scoped ENNReal Topology

/-! ### 0. Shared shift maps, shifted Levin kernels, and Cayley algebraic helpers -/

private def shiftAddEquiv (x : ℝ) : ℝ ≃ᵐ ℝ where
  toFun u := x + u
  invFun t := t - x
  left_inv u := by simp
  right_inv t := by simp
  measurable_toFun := measurable_const.add measurable_id
  measurable_invFun := measurable_id.sub measurable_const

private def shiftSubEquiv (x : ℝ) : ℝ ≃ᵐ ℝ where
  toFun u := x - u
  invFun t := x - t
  left_inv u := by simp
  right_inv t := by simp
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

private lemma measurePreserving_shiftAdd (x : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ x + u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Ioi x)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ x + u) volume volume :=
    ⟨measurable_const.add measurable_id, map_add_left_eq_self volume x⟩
  have hpre : (fun u : ℝ ↦ x + u) ⁻¹' Ioi x = Ioi (0 : ℝ) := by ext u; simp
  rw [← hpre]; exact hmp.restrict_preimage_emb (shiftAddEquiv x).measurableEmbedding (Ioi x)

private lemma measurePreserving_shiftSub (x : ℝ) :
    MeasurePreserving (fun u : ℝ ↦ x - u) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Iio x)) := by
  have hpre : (fun u : ℝ ↦ x - u) ⁻¹' Iio x = Ioi (0 : ℝ) := by ext u; simp
  rw [← hpre]
  exact (Measure.measurePreserving_sub_left volume x).restrict_preimage_emb
    (shiftSubEquiv x).measurableEmbedding (Iio x)

private noncomputable def zsShiftLeftKer (Q : ℝ → ℂ) (x u : ℝ) : ℂ :=
  ODE.levinKernelLeft Q x (x - u)

private noncomputable def zsShiftRightKer (Q : ℝ → ℂ) (x u : ℝ) : ℂ :=
  ODE.levinKernelRight Q x (x + u)

private lemma zsShiftLeftKer_eq (Q : ℝ → ℂ) (x : ℝ) :
    zsShiftLeftKer Q x = fun u ↦ ODE.levinKernelLeft Q x (x - u) := rfl

private lemma zsShiftRightKer_eq (Q : ℝ → ℂ) (x : ℝ) :
    zsShiftRightKer Q x = fun u ↦ ODE.levinKernelRight Q x (x + u) := rfl

private lemma memLp_zsShiftLeftKer {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    MemLp (zsShiftLeftKer Q x) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (hQ.memLp_two_levinKernelLeft_Iio x).comp_measurePreserving (measurePreserving_shiftSub x)

private lemma integrableOn_zsShiftLeftKer {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    IntegrableOn (zsShiftLeftKer Q x) (Ioi (0 : ℝ)) volume :=
  ((measurePreserving_shiftSub x).integrable_comp_emb
    (shiftSubEquiv x).measurableEmbedding).mpr (hQ.integrableOn_levinKernelLeft_Iio x)

private lemma memLp_zsShiftRightKer {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    MemLp (zsShiftRightKer Q x) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (hQ.memLp_two_levinKernelRight_Ioi x).comp_measurePreserving (measurePreserving_shiftAdd x)

private lemma integrableOn_zsShiftRightKer {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) :
    IntegrableOn (zsShiftRightKer Q x) (Ioi (0 : ℝ)) volume :=
  ((measurePreserving_shiftAdd x).integrable_comp_emb
    (shiftAddEquiv x).measurableEmbedding).mpr (hQ.integrableOn_levinKernelRight_Ioi x)

private lemma ofReal_re_eq (z : ℂ) : (z.re : ℂ) = (1 / 2 : ℂ) * (z + star z) :=
  Complex.ext (by simp; ring) (by simp)

private lemma ofReal_im_eq (z : ℂ) : (z.im : ℂ) = (-Complex.I / 2 : ℂ) * (z - star z) :=
  Complex.ext (by simp; ring) (by simp)

private lemma summable_cayley_star {f : ℕ → ℂ} {z : ℂ}
    (h : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n * f n) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n * star (f n) :=
  Summable.of_norm (h.norm.congr fun n ↦ by simp)

private lemma tsum_re_cayley_eq {f : ℕ → ℂ} {z : ℂ}
    (h : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n * f n) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((f n).re : ℂ)) =
      (1 / 2 : ℂ) * ((∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * f n) +
        ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * star (f n)) := by
  rw [← h.tsum_add (summable_cayley_star h), ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [ofReal_re_eq]; ring

private lemma tsum_im_cayley_eq {f : ℕ → ℂ} {z : ℂ}
    (h : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n * f n) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * ((f n).im : ℂ)) =
      (-Complex.I / 2 : ℂ) * ((∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * f n) -
        ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n * star (f n)) := by
  rw [← h.tsum_sub (summable_cayley_star h), ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [ofReal_im_eq]; ring

private lemma sum_re_cayley_eq (c : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((c n).re : ℂ)) =
      (1 / 2 : ℂ) * ((∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * c n) +
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * star (c n)) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [ofReal_re_eq]; ring

private lemma sum_im_cayley_eq (c : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * ((c n).im : ℂ)) =
      (-Complex.I / 2 : ℂ) * ((∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * c n) -
        ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * star (c n)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [ofReal_im_eq]; ring

/-! ### 1. `L_{1,1}(ℝ)` Faddeev membership and ZS SPPS coefficients `(592)` -/

/-- Under `IsPiecewiseC1Real q` and `L_{1,1}(ℝ)` moment conditions on `q²` and `q'`, the first
reduced Schrödinger potential `q₁ = -i q' - q²` belongs to `ODE.IsFaddeevPotential`. -/
theorem isFaddeevPotential_zsPot1 {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    ODE.IsFaddeevPotential (zsPot1 q) := by
  have hpot_meas : Measurable (zsPot1 q) := by
    rw [zsPot1_def]
    exact (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_deriv q))).neg.sub
      ((Complex.continuous_ofReal.measurable.comp hq_pc1.continuous.measurable).pow_const 2)
  have hwt_meas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + |x|) * ‖zsPot1 q x‖) volume :=
    ((continuous_const.add continuous_abs).measurable.mul hpot_meas.norm).aestronglyMeasurable
  refine ODE.isFaddeevPotential_iff.mpr ⟨hpot_meas.aestronglyMeasurable,
    (hqp.add hsq).mono' hwt_meas (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  have hbound : ‖zsPot1 q x‖ ≤ |deriv q x| + (q x) ^ 2 := by
    rw [zsPot1_apply]
    exact (norm_sub_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_eq_abs])
  rw [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  calc (1 + |x|) * ‖zsPot1 q x‖
      ≤ (1 + |x|) * (|deriv q x| + (q x) ^ 2) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 + |x|) * |deriv q x| + (1 + |x|) * (q x) ^ 2 := by ring

/-- Under `IsPiecewiseC1Real q` and `L_{1,1}(ℝ)` moment conditions on `q²` and `q'`, the second
reduced Schrödinger potential `q₂ = i q' - q²` belongs to `ODE.IsFaddeevPotential`. -/
theorem isFaddeevPotential_zsPot2 {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) :
    ODE.IsFaddeevPotential (zsPot2 q) := by
  have h := (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp).star
  simpa only [show (fun x ↦ star (zsPot1 q x)) = zsPot2 q from
    funext fun x ↦ (zsPot2_eq_star_zsPot1 q x).symm] using h

/-- Right Zakharov-Shabat SPPS coefficient `a_n(x) = a_{1,n}(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def zsRightSPPSCoeff (q : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℂ :=
  schrRightSPPSCoeff (zsPot1 q) x n
theorem zsRightSPPSCoeff_def :
    zsRightSPPSCoeff = fun q x n ↦ schrRightSPPSCoeff (zsPot1 q) x n := by rfl
@[simp] theorem zsRightSPPSCoeff_apply (q : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    zsRightSPPSCoeff q x n = schrRightSPPSCoeff (zsPot1 q) x n := by rfl

/-- Left Zakharov-Shabat SPPS coefficient `b_n(x) = b_{1,n}(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def zsLeftSPPSCoeff (q : ℝ → ℝ) (x : ℝ) (n : ℕ) : ℂ :=
  schrLeftSPPSCoeff (zsPot1 q) x n
theorem zsLeftSPPSCoeff_def :
    zsLeftSPPSCoeff = fun q x n ↦ schrLeftSPPSCoeff (zsPot1 q) x n := by rfl
@[simp] theorem zsLeftSPPSCoeff_apply (q : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    zsLeftSPPSCoeff q x n = schrLeftSPPSCoeff (zsPot1 q) x n := by rfl

/-- Conjugation identity `(592)`: `a_{2,n}(x) = star (a_n(x))`. -/
theorem schrRightSPPSCoeff_zsPot2 (q : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    schrRightSPPSCoeff (zsPot2 q) x n = star (zsRightSPPSCoeff q x n) := by
  rw [schrRightSPPSCoeff_apply, zsRightSPPSCoeff_apply, schrRightSPPSCoeff_apply]
  have hker : (fun u : ℝ ↦ ODE.levinKernelRight (zsPot2 q) x (x + u)) =
      fun u : ℝ ↦ star (ODE.levinKernelRight (zsPot1 q) x (x + u)) := funext fun u ↦ by
    rw [show zsPot2 q = fun s ↦ star (zsPot1 q s) from funext (zsPot2_eq_star_zsPot1 q),
      ODE.levinKernelRight_star]
  rw [hker, Polynomial.laguerreExpCoeff_star]

/-- Conjugation identity `(592)`: `b_{2,n}(x) = star (b_n(x))`. -/
theorem schrLeftSPPSCoeff_zsPot2 (q : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    schrLeftSPPSCoeff (zsPot2 q) x n = star (zsLeftSPPSCoeff q x n) := by
  rw [schrLeftSPPSCoeff_apply, zsLeftSPPSCoeff_apply, schrLeftSPPSCoeff_apply]
  have hker : (fun u : ℝ ↦ ODE.levinKernelLeft (zsPot2 q) x (x - u)) =
      fun u : ℝ ↦ star (ODE.levinKernelLeft (zsPot1 q) x (x - u)) := funext fun u ↦ by
    rw [show zsPot2 q = fun s ↦ star (zsPot1 q s) from funext (zsPot2_eq_star_zsPot1 q),
      ODE.levinKernelLeft_star]
  rw [hker, Polynomial.laguerreExpCoeff_star]

/-! ### 2. Theorem `Th SPPS for ZS`: Cayley series, `H²(𝔻)` membership, and `ρ = i / 2` -/

/-- Square-summability `∑' n, ‖a_n(x)‖² < ∞`. -/
theorem summable_norm_zsRightSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖zsRightSPPSCoeff q x n‖ ^ 2) :=
  summable_norm_schrRightSPPSCoeff_sq (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x

/-- Square-summability `∑' n, ‖b_n(x)‖² < ∞`. -/
theorem summable_norm_zsLeftSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ ‖zsLeftSPPSCoeff q x n‖ ^ 2) :=
  summable_norm_schrLeftSPPSCoeff_sq (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x

private lemma norm_re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_right (mul_self_nonneg z.im)

private lemma norm_im_sq_le_norm_sq (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq]
  exact le_add_of_nonneg_left (mul_self_nonneg z.re)

/-- Square-summability `∑' n, (Re a_n(x))² < ∞`. -/
theorem summable_re_zsRightSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ (zsRightSPPSCoeff q x n).re ^ 2) :=
  (summable_norm_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_re_sq_le_norm_sq _)

/-- Square-summability `∑' n, (Im a_n(x))² < ∞`. -/
theorem summable_im_zsRightSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ (zsRightSPPSCoeff q x n).im ^ 2) :=
  (summable_norm_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_im_sq_le_norm_sq _)

/-- Square-summability `∑' n, (Re b_n(x))² < ∞`. -/
theorem summable_re_zsLeftSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ (zsLeftSPPSCoeff q x n).re ^ 2) :=
  (summable_norm_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_re_sq_le_norm_sq _)

/-- Square-summability `∑' n, (Im b_n(x))² < ∞`. -/
theorem summable_im_zsLeftSPPSCoeff_sq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Summable (fun n : ℕ ↦ (zsLeftSPPSCoeff q x n).im ^ 2) :=
  (summable_norm_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) (fun _ ↦ norm_im_sq_le_norm_sq _)

private lemma summable_cayley_zsLeft {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      zsLeftSPPSCoeff q x n) := by
  simp_rw [zsLeftSPPSCoeff_apply, schrLeftSPPSCoeff_apply]
  exact Complex.summable_cayley_mul_laguerreExpCoeff
    (memLp_zsShiftLeftKer (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x) hρ

private lemma summable_cayley_zsRight {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      zsRightSPPSCoeff q x n) := by
  simp_rw [zsRightSPPSCoeff_apply, schrRightSPPSCoeff_apply]
  exact Complex.summable_cayley_mul_laguerreExpCoeff
    (memLp_zsShiftRightKer (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x) hρ

private lemma zsU_L_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    zsU_L q ρ x = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * zsLeftSPPSCoeff q x n) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  rw [congrFun (zsU_L_eq_jostLeft hq_pc1 (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp)
    hQ1 hρ.le) x, jostLeft_eq_cayley_tsum hQ1 hρ x]
  simp_rw [zsLeftSPPSCoeff_apply]

private lemma zsV_L_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    zsV_L q ρ x = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * star (zsLeftSPPSCoeff q x n)) := by
  rw [congrFun (zsV_L_eq_jostLeft hq_pc1 (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp)
    (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) hρ.le) x,
    jostLeft_eq_cayley_tsum (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) hρ x]
  simp_rw [schrLeftSPPSCoeff_zsPot2]

private lemma zsU_R_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    zsU_R q ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * zsRightSPPSCoeff q x n) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  rw [congrFun (zsU_R_eq_jostRight hq_pc1 (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp)
    hQ1 hρ.le) x, jostRight_eq_cayley_tsum hQ1 hρ x]
  simp_rw [zsRightSPPSCoeff_apply]

private lemma zsV_R_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    zsV_R q ρ x = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * star (zsRightSPPSCoeff q x n)) := by
  rw [congrFun (zsV_R_eq_jostRight hq_pc1 (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp)
    (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) hρ.le) x,
    jostRight_eq_cayley_tsum (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) hρ x]
  simp_rw [schrRightSPPSCoeff_zsPot2]

/-- SPPS representation `(623)` of `φ₁(ρ, x)` on `0 < Im ρ`. -/
theorem zsJostPhi_fst_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    (zsJostPhi q ρ x).1 = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) := by
  rw [zsJostPhi_fst_eq, zsU_L_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsV_L_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    tsum_re_cayley_eq (summable_cayley_zsLeft hq_pc1 hsq hqp hρ x)]; ring

/-- SPPS representation `(629)` of `φ₂(ρ, x)` on `0 < Im ρ`. -/
theorem zsJostPhi_snd_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    (zsJostPhi q ρ x).2 = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      ((Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) := by
  rw [zsJostPhi_snd_eq, zsU_L_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsV_L_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    tsum_im_cayley_eq (summable_cayley_zsLeft hq_pc1 hsq hqp hρ x)]; ring

/-- SPPS representation `(634)` of `ψ₁(ρ, x)` on `0 < Im ρ`. -/
theorem zsJostPsi_fst_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    (zsJostPsi q ρ x).1 = -Complex.exp (Complex.I * ρ * (x : ℂ)) *
      ((Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by
  rw [zsJostPsi_fst_eq, zsU_R_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsV_R_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    tsum_im_cayley_eq (summable_cayley_zsRight hq_pc1 hsq hqp hρ x)]; ring

/-- SPPS representation `(639)` of `ψ₂(ρ, x)` on `0 < Im ρ`. -/
theorem zsJostPsi_snd_eq_cayley_tsum {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    (zsJostPsi q ρ x).2 = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑' n : ℕ,
        (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) := by
  rw [zsJostPsi_snd_eq, zsU_R_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zsV_R_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    tsum_re_cayley_eq (summable_cayley_zsRight hq_pc1 hsq hqp hρ x)]; ring

/-- Hardy space `H²(𝔻)` membership for the factor `φ₁(ρ, x) e^{i ρ x}`. -/
theorem isInUnitDiskHardy_zsPhi1_spps {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1
      (fun n ↦ ((zsLeftSPPSCoeff q x n).re : ℂ)) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          summable_re_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement _ _ _

/-- Hardy space `H²(𝔻)` membership for the factor `φ₂(ρ, x) e^{i ρ x}`. -/
theorem isInUnitDiskHardy_zsPhi2_spps {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt (Complex.sppsHardyElement 0
      (fun n ↦ ((zsLeftSPPSCoeff q x n).im : ℂ)) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          summable_im_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement _ _ _

/-- Hardy space `H²(𝔻)` membership for the factor `ψ₁(ρ, x) e^{-i ρ x}`. -/
theorem isInUnitDiskHardy_zsPsi1_spps {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt (Complex.sppsHardyElement 0
      (fun n ↦ -((zsRightSPPSCoeff q x n).im : ℂ)) (by
        simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          summable_im_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement _ _ _

/-- Hardy space `H²(𝔻)` membership for the factor `ψ₂(ρ, x) e^{-i ρ x}`. -/
theorem isInUnitDiskHardy_zsPsi2_spps {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Complex.IsInUnitDiskHardy (Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1
      (fun n ↦ ((zsRightSPPSCoeff q x n).re : ℂ)) (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
          summable_re_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x))) :=
  Complex.isInUnitDiskHardy_sppsHardyElement _ _ _

private lemma hardySpaceDiskExt_spps_eval (c₀ : ℂ) (f : ℕ → ℂ)
    (hf : Summable fun n : ℕ ↦ ‖f n‖ ^ 2) {ρ : ℂ} (hρ : 0 < ρ.im) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement c₀ f hf)
        (Complex.cayleyUpperToDisk ρ) =
      c₀ + (Complex.cayleyUpperToDisk ρ + 1) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * f n := by
  have hz := Complex.mem_openUnitDisk_iff.mpr (Complex.norm_cayleyUpperToDisk_lt_one hρ)
  rw [Complex.hardySpaceDiskExt_of_mem_openUnitDisk _ hz,
    Complex.diskFunction_sppsHardyElement _ _ _ hz]

/-- Cayley disk evaluation matching `φ₁(ρ, x) e^{i ρ x}` on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_zsPhi1_spps_cayley {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1
        (fun n ↦ ((zsLeftSPPSCoeff q x n).re : ℂ)) (by
          simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
            summable_re_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x))
        (Complex.cayleyUpperToDisk ρ) =
      (zsJostPhi q ρ x).1 * Complex.exp (Complex.I * ρ * (x : ℂ)) := by
  rw [hardySpaceDiskExt_spps_eval _ _ _ hρ, zsJostPhi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp

/-- Cayley disk evaluation matching `φ₂(ρ, x) e^{i ρ x}` on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_zsPhi2_spps_cayley {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 0
        (fun n ↦ ((zsLeftSPPSCoeff q x n).im : ℂ)) (by
          simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
            summable_im_zsLeftSPPSCoeff_sq hq_pc1 hsq hqp x))
        (Complex.cayleyUpperToDisk ρ) =
      (zsJostPhi q ρ x).2 * Complex.exp (Complex.I * ρ * (x : ℂ)) := by
  rw [hardySpaceDiskExt_spps_eval _ _ _ hρ, zsJostPhi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zero_add, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp

/-- Cayley disk evaluation matching `ψ₁(ρ, x) e^{-i ρ x}` on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_zsPsi1_spps_cayley {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 0
        (fun n ↦ -((zsRightSPPSCoeff q x n).im : ℂ)) (by
          simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
            summable_im_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x))
        (Complex.cayleyUpperToDisk ρ) =
      (zsJostPsi q ρ x).1 * Complex.exp (-Complex.I * ρ * (x : ℂ)) := by
  have hts : (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
        (-((zsRightSPPSCoeff q x n).im : ℂ))) = -∑' n : ℕ, (-1 : ℂ) ^ n *
      (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ) := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ by ring
  have hexp : Complex.exp (Complex.I * ρ * (x : ℂ)) *
      Complex.exp (-Complex.I * ρ * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
  rw [hardySpaceDiskExt_spps_eval _ _ _ hρ, zsJostPsi_fst_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    zero_add, hts]
  linear_combination (Complex.cayleyUpperToDisk ρ + 1) *
    (∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      ((zsRightSPPSCoeff q x n).im : ℂ)) * hexp

/-- Cayley disk evaluation matching `ψ₂(ρ, x) e^{-i ρ x}` on `0 < Im ρ`. -/
theorem hardySpaceDiskExt_zsPsi2_spps_cayley {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) :
    Complex.hardySpaceDiskExt (Complex.sppsHardyElement 1
        (fun n ↦ ((zsRightSPPSCoeff q x n).re : ℂ)) (by
          simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
            summable_re_zsRightSPPSCoeff_sq hq_pc1 hsq hqp x))
        (Complex.cayleyUpperToDisk ρ) =
      (zsJostPsi q ρ x).2 * Complex.exp (-Complex.I * ρ * (x : ℂ)) := by
  rw [hardySpaceDiskExt_spps_eval _ _ _ hρ, zsJostPsi_snd_eq_cayley_tsum hq_pc1 hsq hqp hρ x,
    mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; simp

/-- Exact values `(753)–(755)` of `φ(i/2, x)` in terms of `b₀(x) = zsLeftSPPSCoeff q x 0`. -/
theorem zsJostPhi_half_I_eq_b0 {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    (zsJostPhi q (Complex.I / 2) x).1 =
        Complex.exp ((x : ℂ) / 2) * (1 + ((zsLeftSPPSCoeff q x 0).re : ℂ)) ∧
      (zsJostPhi q (Complex.I / 2) x).2 =
        Complex.exp ((x : ℂ) / 2) * ((zsLeftSPPSCoeff q x 0).im : ℂ) := by
  have h1 := zsJostPhi_fst_eq_cayley_tsum hq_pc1 hsq hqp (ρ := Complex.I / 2) (by simp) x
  have h2 := zsJostPhi_snd_eq_cayley_tsum hq_pc1 hsq hqp (ρ := Complex.I / 2) (by simp) x
  have hexp : -Complex.I * (Complex.I / 2) * (x : ℂ) = (x : ℂ) / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.cayleyUpperToDisk_I_div_two, tsum_eq_single 0 (fun n hn ↦ by simp [hn])] at h1 h2
  simp only [zero_add, pow_zero, one_mul, mul_one, hexp] at h1 h2; exact ⟨h1, h2⟩

/-- Exact values `(758)–(760)` of `ψ(i/2, x)` in terms of `a₀(x) = zsRightSPPSCoeff q x 0`. -/
theorem zsJostPsi_half_I_eq_a0 {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    (zsJostPsi q (Complex.I / 2) x).1 =
        -Complex.exp (-(x : ℂ) / 2) * ((zsRightSPPSCoeff q x 0).im : ℂ) ∧
      (zsJostPsi q (Complex.I / 2) x).2 =
        Complex.exp (-(x : ℂ) / 2) * (1 + ((zsRightSPPSCoeff q x 0).re : ℂ)) := by
  have h1 := zsJostPsi_fst_eq_cayley_tsum hq_pc1 hsq hqp (ρ := Complex.I / 2) (by simp) x
  have h2 := zsJostPsi_snd_eq_cayley_tsum hq_pc1 hsq hqp (ρ := Complex.I / 2) (by simp) x
  have hexp : Complex.I * (Complex.I / 2) * (x : ℂ) = -(x : ℂ) / 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.cayleyUpperToDisk_I_div_two, tsum_eq_single 0 (fun n hn ↦ by simp [hn])] at h1 h2
  simp only [zero_add, pow_zero, one_mul, mul_one, hexp] at h1 h2; exact ⟨h1, h2⟩

/-! ### 3. Partial sums, Theorem `Th estimates`, and Erratum 1 -/

/-- `N`-th partial sum `φ_{1,N}(ρ, x)` summing indices `n = 0, …, N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPhi1PartialSum (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ρ * (x : ℂ)) * (1 + (Complex.cayleyUpperToDisk ρ + 1) *
    ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      ((zsLeftSPPSCoeff q x n).re : ℂ))
theorem zsPhi1PartialSum_def : zsPhi1PartialSum = fun q (x : ℝ) N ρ ↦
    Complex.exp (-Complex.I * ρ * (x : ℂ)) * (1 + (Complex.cayleyUpperToDisk ρ + 1) *
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
        ((zsLeftSPPSCoeff q x n).re : ℂ)) := by rfl
@[simp] theorem zsPhi1PartialSum_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    zsPhi1PartialSum q x N ρ = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
        (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q x n).re : ℂ)) := by rfl

/-- `N`-th partial sum `φ_{2,N}(ρ, x)` summing indices `n = 0, …, N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPhi2PartialSum (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  Complex.exp (-Complex.I * ρ * (x : ℂ)) * ((Complex.cayleyUpperToDisk ρ + 1) *
    ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      ((zsLeftSPPSCoeff q x n).im : ℂ))
theorem zsPhi2PartialSum_def : zsPhi2PartialSum = fun q (x : ℝ) N ρ ↦
    Complex.exp (-Complex.I * ρ * (x : ℂ)) * ((Complex.cayleyUpperToDisk ρ + 1) *
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
        ((zsLeftSPPSCoeff q x n).im : ℂ)) := by rfl
@[simp] theorem zsPhi2PartialSum_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    zsPhi2PartialSum q x N ρ = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      ((Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
        (Complex.cayleyUpperToDisk ρ) ^ n * ((zsLeftSPPSCoeff q x n).im : ℂ)) := by rfl

/-- `N`-th partial sum `ψ_{1,N}(ρ, x)` summing indices `n = 0, …, N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPsi1PartialSum (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  -Complex.exp (Complex.I * ρ * (x : ℂ)) * ((Complex.cayleyUpperToDisk ρ + 1) *
    ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      ((zsRightSPPSCoeff q x n).im : ℂ))
theorem zsPsi1PartialSum_def : zsPsi1PartialSum = fun q (x : ℝ) N ρ ↦
    -Complex.exp (Complex.I * ρ * (x : ℂ)) * ((Complex.cayleyUpperToDisk ρ + 1) *
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
        ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl
@[simp] theorem zsPsi1PartialSum_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    zsPsi1PartialSum q x N ρ = -Complex.exp (Complex.I * ρ * (x : ℂ)) *
      ((Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
        (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q x n).im : ℂ)) := by rfl

/-- `N`-th partial sum `ψ_{2,N}(ρ, x)` summing indices `n = 0, …, N`. -/
@[nolint defsWithUnderscore]
noncomputable def zsPsi2PartialSum (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  Complex.exp (Complex.I * ρ * (x : ℂ)) * (1 + (Complex.cayleyUpperToDisk ρ + 1) *
    ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
      ((zsRightSPPSCoeff q x n).re : ℂ))
theorem zsPsi2PartialSum_def : zsPsi2PartialSum = fun q (x : ℝ) N ρ ↦
    Complex.exp (Complex.I * ρ * (x : ℂ)) * (1 + (Complex.cayleyUpperToDisk ρ + 1) *
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n *
        ((zsRightSPPSCoeff q x n).re : ℂ)) := by rfl
@[simp] theorem zsPsi2PartialSum_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    zsPsi2PartialSum q x N ρ = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
        (Complex.cayleyUpperToDisk ρ) ^ n * ((zsRightSPPSCoeff q x n).re : ℂ)) := by rfl

/-- Left `ℓ²` tail remainder `(674)`: `ε_N(x) = (∑_{n=N+1}^∞ |b_n(x)|²)^{1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def zsLeftSPPSTailNorm (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (∑' k : ℕ, ‖zsLeftSPPSCoeff q x (N + 1 + k)‖ ^ 2)
theorem zsLeftSPPSTailNorm_def : zsLeftSPPSTailNorm = fun q x N ↦
    Real.sqrt (∑' k : ℕ, ‖zsLeftSPPSCoeff q x (N + 1 + k)‖ ^ 2) := by rfl
@[simp] theorem zsLeftSPPSTailNorm_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : zsLeftSPPSTailNorm q x N =
    Real.sqrt (∑' k : ℕ, ‖zsLeftSPPSCoeff q x (N + 1 + k)‖ ^ 2) := by rfl
theorem zsLeftSPPSTailNorm_nonneg (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : 0 ≤ zsLeftSPPSTailNorm q x N :=
  Real.sqrt_nonneg _

/-- Right `ℓ²` tail remainder: `(∑_{n=N+1}^∞ |a_n(x)|²)^{1/2}`. -/
@[nolint defsWithUnderscore]
noncomputable def zsRightSPPSTailNorm (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (∑' k : ℕ, ‖zsRightSPPSCoeff q x (N + 1 + k)‖ ^ 2)
theorem zsRightSPPSTailNorm_def : zsRightSPPSTailNorm = fun q x N ↦
    Real.sqrt (∑' k : ℕ, ‖zsRightSPPSCoeff q x (N + 1 + k)‖ ^ 2) := by rfl
@[simp] theorem zsRightSPPSTailNorm_apply (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : zsRightSPPSTailNorm q x N =
    Real.sqrt (∑' k : ℕ, ‖zsRightSPPSCoeff q x (N + 1 + k)‖ ^ 2) := by rfl
theorem zsRightSPPSTailNorm_nonneg (q : ℝ → ℝ) (x : ℝ) (N : ℕ) : 0 ≤ zsRightSPPSTailNorm q x N :=
  Real.sqrt_nonneg _

private noncomputable def schrLeftRem (Q : ℝ → ℂ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  ODE.jostLeft Q ρ x - Complex.exp (-Complex.I * ρ * (x : ℂ)) *
    (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * schrLeftSPPSCoeff Q x n)

private noncomputable def schrRightRem (Q : ℝ → ℂ) (x : ℝ) (N : ℕ) (ρ : ℂ) : ℂ :=
  ODE.jostRight Q ρ x - Complex.exp (Complex.I * ρ * (x : ℂ)) *
    (1 + (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (Complex.cayleyUpperToDisk ρ) ^ n * schrRightSPPSCoeff Q x n)

private lemma schrLeftRem_eq (Q : ℝ → ℂ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    schrLeftRem Q x N ρ = Complex.exp (-Complex.I * ρ * (x : ℂ)) *
      ((∫ u in Ioi (0 : ℝ), zsShiftLeftKer Q x u * Complex.exp (Complex.I * ρ * (u : ℂ))) -
        (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk ρ) ^ n *
            Polynomial.laguerreExpCoeff (zsShiftLeftKer Q x) n) := by
  have hint :
      (∫ t in Iio x, ODE.levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ))) =
        Complex.exp (-Complex.I * ρ * (x : ℂ)) * ∫ u in Ioi (0 : ℝ),
          zsShiftLeftKer Q x u * Complex.exp (Complex.I * ρ * (u : ℂ)) := by
    rw [← (measurePreserving_shiftSub x).integral_comp (shiftSubEquiv x).measurableEmbedding
      (fun t ↦ ODE.levinKernelLeft Q x t * Complex.exp (-Complex.I * ρ * (t : ℂ))),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [zsShiftLeftKer, show -Complex.I * ρ * ((x - u : ℝ) : ℂ) = -Complex.I * ρ * (x : ℂ) +
      Complex.I * ρ * (u : ℂ) by push_cast; ring, Complex.exp_add]; ring
  rw [schrLeftRem, ODE.jostLeft_eq_levin, hint]
  simp only [schrLeftSPPSCoeff_apply, zsShiftLeftKer_eq]; ring

private lemma schrRightRem_eq (Q : ℝ → ℂ) (x : ℝ) (N : ℕ) (ρ : ℂ) :
    schrRightRem Q x N ρ = Complex.exp (Complex.I * ρ * (x : ℂ)) *
      ((∫ u in Ioi (0 : ℝ), zsShiftRightKer Q x u * Complex.exp (Complex.I * ρ * (u : ℂ))) -
        (Complex.cayleyUpperToDisk ρ + 1) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n *
          (Complex.cayleyUpperToDisk ρ) ^ n *
            Polynomial.laguerreExpCoeff (zsShiftRightKer Q x) n) := by
  have hint :
      (∫ t in Ioi x, ODE.levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))) =
        Complex.exp (Complex.I * ρ * (x : ℂ)) * ∫ u in Ioi (0 : ℝ),
          zsShiftRightKer Q x u * Complex.exp (Complex.I * ρ * (u : ℂ)) := by
    rw [← (measurePreserving_shiftAdd x).integral_comp (shiftAddEquiv x).measurableEmbedding
      (fun t ↦ ODE.levinKernelRight Q x t * Complex.exp (Complex.I * ρ * (t : ℂ))),
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [zsShiftRightKer, show Complex.I * ρ * ((x + u : ℝ) : ℂ) = Complex.I * ρ * (x : ℂ) +
      Complex.I * ρ * (u : ℂ) by push_cast; ring, Complex.exp_add]; ring
  rw [schrRightRem, ODE.jostRight_apply, hint]
  simp only [schrRightSPPSCoeff_apply, zsShiftRightKer_eq]; ring

private lemma sum_star_zsLeft (q : ℝ → ℝ) (x : ℝ) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * star (zsLeftSPPSCoeff q x n)) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * schrLeftSPPSCoeff (zsPot2 q) x n :=
  Finset.sum_congr rfl fun n _ ↦ by rw [schrLeftSPPSCoeff_zsPot2]

private lemma sum_star_zsRight (q : ℝ → ℝ) (x : ℝ) (z : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * star (zsRightSPPSCoeff q x n)) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * z ^ n * schrRightSPPSCoeff (zsPot2 q) x n :=
  Finset.sum_congr rfl fun n _ ↦ by rw [schrRightSPPSCoeff_zsPot2]

private lemma zsPhi1_sub_partialSum_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) (N : ℕ) :
    (zsJostPhi q ρ x).1 - zsPhi1PartialSum q x N ρ =
      (1 / 2 : ℂ) * (schrLeftRem (zsPot1 q) x N ρ + schrLeftRem (zsPot2 q) x N ρ) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hsum := sum_re_cayley_eq (zsLeftSPPSCoeff q x) (Complex.cayleyUpperToDisk ρ) N
  rw [sum_star_zsLeft] at hsum
  rw [zsJostPhi_fst_eq, congrFun (zsU_L_eq_jostLeft hq_pc1 hq_int hQ1 hρ) x,
    congrFun (zsV_L_eq_jostLeft hq_pc1 hq_int hQ1 hρ) x, zsPhi1PartialSum_apply, hsum]
  simp only [zsLeftSPPSCoeff_apply, schrLeftRem]; ring

private lemma zsPhi2_sub_partialSum_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) (N : ℕ) :
    (zsJostPhi q ρ x).2 - zsPhi2PartialSum q x N ρ =
      (-Complex.I / 2 : ℂ) * (schrLeftRem (zsPot1 q) x N ρ - schrLeftRem (zsPot2 q) x N ρ) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hsum := sum_im_cayley_eq (zsLeftSPPSCoeff q x) (Complex.cayleyUpperToDisk ρ) N
  rw [sum_star_zsLeft] at hsum
  rw [zsJostPhi_snd_eq, congrFun (zsU_L_eq_jostLeft hq_pc1 hq_int hQ1 hρ) x,
    congrFun (zsV_L_eq_jostLeft hq_pc1 hq_int hQ1 hρ) x, zsPhi2PartialSum_apply, hsum]
  simp only [zsLeftSPPSCoeff_apply, schrLeftRem]; ring

private lemma zsPsi1_sub_partialSum_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) (N : ℕ) :
    (zsJostPsi q ρ x).1 - zsPsi1PartialSum q x N ρ =
      (Complex.I / 2 : ℂ) * (schrRightRem (zsPot1 q) x N ρ - schrRightRem (zsPot2 q) x N ρ) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hsum := sum_im_cayley_eq (zsRightSPPSCoeff q x) (Complex.cayleyUpperToDisk ρ) N
  rw [sum_star_zsRight] at hsum
  rw [zsJostPsi_fst_eq, congrFun (zsU_R_eq_jostRight hq_pc1 hq_int hQ1 hρ) x,
    congrFun (zsV_R_eq_jostRight hq_pc1 hq_int hQ1 hρ) x, zsPsi1PartialSum_apply, hsum]
  simp only [zsRightSPPSCoeff_apply, schrRightRem]; ring

private lemma zsPsi2_sub_partialSum_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 ≤ ρ.im) (x : ℝ) (N : ℕ) :
    (zsJostPsi q ρ x).2 - zsPsi2PartialSum q x N ρ =
      (1 / 2 : ℂ) * (schrRightRem (zsPot1 q) x N ρ + schrRightRem (zsPot2 q) x N ρ) := by
  have hQ1 := isFaddeevPotential_zsPot1 hq_pc1 hsq hqp
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  have hsum := sum_re_cayley_eq (zsRightSPPSCoeff q x) (Complex.cayleyUpperToDisk ρ) N
  rw [sum_star_zsRight] at hsum
  rw [zsJostPsi_snd_eq, congrFun (zsU_R_eq_jostRight hq_pc1 hq_int hQ1 hρ) x,
    congrFun (zsV_R_eq_jostRight hq_pc1 hq_int hQ1 hρ) x, zsPsi2PartialSum_apply, hsum]
  simp only [zsRightSPPSCoeff_apply, schrRightRem]; ring

private lemma norm_schrLeftRem_le {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖schrLeftRem Q x N ρ‖ ≤ Real.sqrt (∑' k : ℕ, ‖schrLeftSPPSCoeff Q x (N + 1 + k)‖ ^ 2) *
      (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [schrLeftRem_eq, norm_mul, Complex.norm_exp,
    show (-Complex.I * ρ * (x : ℂ)).re = ρ.im * x by simp [Complex.mul_re]]
  have hle := Complex.norm_integral_mul_exp_sub_partialSum_le (memLp_zsShiftLeftKer hQ x) N hρ
  calc Real.exp (ρ.im * x) * _ ≤ Real.exp (ρ.im * x) * (Real.sqrt (∑' k : ℕ,
        ‖Polynomial.laguerreExpCoeff (zsShiftLeftKer Q x) (N + 1 + k)‖ ^ 2) /
          Real.sqrt (2 * ρ.im)) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.sqrt (∑' k : ℕ, ‖schrLeftSPPSCoeff Q x (N + 1 + k)‖ ^ 2) *
          (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
        simp only [schrLeftSPPSCoeff_apply, zsShiftLeftKer_eq]; ring

private lemma norm_schrRightRem_le {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖schrRightRem Q x N ρ‖ ≤ Real.sqrt (∑' k : ℕ, ‖schrRightSPPSCoeff Q x (N + 1 + k)‖ ^ 2) *
      (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [schrRightRem_eq, norm_mul, Complex.norm_exp,
    show (Complex.I * ρ * (x : ℂ)).re = -ρ.im * x by simp [Complex.mul_re]]
  have hle := Complex.norm_integral_mul_exp_sub_partialSum_le (memLp_zsShiftRightKer hQ x) N hρ
  calc Real.exp (-ρ.im * x) * _ ≤ Real.exp (-ρ.im * x) * (Real.sqrt (∑' k : ℕ,
        ‖Polynomial.laguerreExpCoeff (zsShiftRightKer Q x) (N + 1 + k)‖ ^ 2) /
          Real.sqrt (2 * ρ.im)) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.sqrt (∑' k : ℕ, ‖schrRightSPPSCoeff Q x (N + 1 + k)‖ ^ 2) *
          (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
        simp only [schrRightSPPSCoeff_apply, zsShiftRightKer_eq]; ring

private lemma tail_sq_zsPot2_left (q : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    (∑' k : ℕ, ‖schrLeftSPPSCoeff (zsPot2 q) x (N + 1 + k)‖ ^ 2) =
      ∑' k : ℕ, ‖zsLeftSPPSCoeff q x (N + 1 + k)‖ ^ 2 :=
  tsum_congr fun k ↦ by rw [schrLeftSPPSCoeff_zsPot2, norm_star]

private lemma tail_sq_zsPot2_right (q : ℝ → ℝ) (x : ℝ) (N : ℕ) :
    (∑' k : ℕ, ‖schrRightSPPSCoeff (zsPot2 q) x (N + 1 + k)‖ ^ 2) =
      ∑' k : ℕ, ‖zsRightSPPSCoeff q x (N + 1 + k)‖ ^ 2 :=
  tsum_congr fun k ↦ by rw [schrRightSPPSCoeff_zsPot2, norm_star]

private lemma norm_half_add_le {c a b : ℂ} {A : ℝ} (hc : ‖c‖ = (1 / 2 : ℝ))
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) : ‖c * (a + b)‖ ≤ A := by
  rw [norm_mul, hc]; linarith [norm_add_le a b]

private lemma norm_half_sub_le {c a b : ℂ} {A : ℝ} (hc : ‖c‖ = (1 / 2 : ℝ))
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) : ‖c * (a - b)‖ ≤ A := by
  rw [norm_mul, hc]; linarith [norm_sub_le a b]

private lemma norm_schrLeftRem_zs_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖schrLeftRem (zsPot1 q) x N ρ‖ ≤
        zsLeftSPPSTailNorm q x N * (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) ∧
      ‖schrLeftRem (zsPot2 q) x N ρ‖ ≤
        zsLeftSPPSTailNorm q x N * (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  have h1 := norm_schrLeftRem_le (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) hρ x N
  have h2 := norm_schrLeftRem_le (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) hρ x N
  simp_rw [← zsLeftSPPSCoeff_apply] at h1; rw [← zsLeftSPPSTailNorm_apply] at h1
  rw [tail_sq_zsPot2_left, ← zsLeftSPPSTailNorm_apply] at h2
  exact ⟨h1, h2⟩

private lemma norm_schrRightRem_zs_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖schrRightRem (zsPot1 q) x N ρ‖ ≤
        zsRightSPPSTailNorm q x N * (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) ∧
      ‖schrRightRem (zsPot2 q) x N ρ‖ ≤
        zsRightSPPSTailNorm q x N * (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  have h1 := norm_schrRightRem_le (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) hρ x N
  have h2 := norm_schrRightRem_le (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) hρ x N
  simp_rw [← zsRightSPPSCoeff_apply] at h1; rw [← zsRightSPPSTailNorm_apply] at h1
  rw [tail_sq_zsPot2_right, ← zsRightSPPSTailNorm_apply] at h2
  exact ⟨h1, h2⟩

/-- Amended Theorem `Th estimates` Part (1) for `φ₁` (`Erratum 1` repaired):
`‖φ₁(ρ, x) - φ_{1,N}(ρ, x)‖ ≤ ε_N(x) · exp (+Im ρ · x) / √(2 Im ρ)`. -/
theorem norm_zsJostPhi_fst_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖(zsJostPhi q ρ x).1 - zsPhi1PartialSum q x N ρ‖ ≤
      zsLeftSPPSTailNorm q x N * (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [zsPhi1_sub_partialSum_eq hq_pc1 hsq hqp hρ.le]
  obtain ⟨h1, h2⟩ := norm_schrLeftRem_zs_le hq_pc1 hsq hqp hρ x N
  exact norm_half_add_le (by norm_num) h1 h2

/-- Amended Theorem `Th estimates` Part (1) for `φ₂` (`Erratum 1` repaired):
`‖φ₂(ρ, x) - φ_{2,N}(ρ, x)‖ ≤ ε_N(x) · exp (+Im ρ · x) / √(2 Im ρ)`. -/
theorem norm_zsJostPhi_snd_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖(zsJostPhi q ρ x).2 - zsPhi2PartialSum q x N ρ‖ ≤
      zsLeftSPPSTailNorm q x N * (Real.exp (ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [zsPhi2_sub_partialSum_eq hq_pc1 hsq hqp hρ.le]
  obtain ⟨h1, h2⟩ := norm_schrLeftRem_zs_le hq_pc1 hsq hqp hρ x N
  exact norm_half_sub_le (by simp) h1 h2

/-- Theorem `Th estimates` Part (1) for `ψ₁`:
`‖ψ₁(ρ, x) - ψ_{1,N}(ρ, x)‖ ≤ ε_N^R(x) · exp (-Im ρ · x) / √(2 Im ρ)`. -/
theorem norm_zsJostPsi_fst_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖(zsJostPsi q ρ x).1 - zsPsi1PartialSum q x N ρ‖ ≤
      zsRightSPPSTailNorm q x N * (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [zsPsi1_sub_partialSum_eq hq_pc1 hsq hqp hρ.le]
  obtain ⟨h1, h2⟩ := norm_schrRightRem_zs_le hq_pc1 hsq hqp hρ x N
  exact norm_half_sub_le (by simp) h1 h2

/-- Theorem `Th estimates` Part (1) for `ψ₂`:
`‖ψ₂(ρ, x) - ψ_{2,N}(ρ, x)‖ ≤ ε_N^R(x) · exp (-Im ρ · x) / √(2 Im ρ)`. -/
theorem norm_zsJostPsi_snd_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume)
    {ρ : ℂ} (hρ : 0 < ρ.im) (x : ℝ) (N : ℕ) :
    ‖(zsJostPsi q ρ x).2 - zsPsi2PartialSum q x N ρ‖ ≤
      zsRightSPPSTailNorm q x N * (Real.exp (-ρ.im * x) / Real.sqrt (2 * ρ.im)) := by
  rw [zsPsi2_sub_partialSum_eq hq_pc1 hsq hqp hρ.le]
  obtain ⟨h1, h2⟩ := norm_schrRightRem_zs_le hq_pc1 hsq hqp hρ x N
  exact norm_half_add_le (by norm_num) h1 h2

private lemma eLpNorm_eq_of_eq_exp_mul {f g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume)
    (c : ℝ) (hfg : ∀ r : ℝ, f r = Complex.exp (Complex.I * (c : ℂ) * (r : ℂ)) * g r) :
    eLpNorm f 2 volume = eLpNorm g 2 volume := by
  have heq : f = fun r : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (r : ℂ)) * g r := funext hfg
  have hf : AEStronglyMeasurable f volume := heq ▸ (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul hg
  refine eLpNorm_congr_norm_ae hf hg (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [hfg r, norm_mul, Complex.norm_exp, show (Complex.I * (c : ℂ) * (r : ℂ)).re = 0 by simp,
    Real.exp_zero, one_mul]

private lemma eLpNorm_schrLeftRem_eq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ schrLeftRem Q x N (r : ℂ)) 2 volume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
        Real.sqrt (∑' k : ℕ, ‖schrLeftSPPSCoeff Q x (N + 1 + k)‖ ^ 2)) := by
  have hmem := Complex.memLp_real_sub_partialSum (memLp_zsShiftLeftKer hQ x)
    (integrableOn_zsShiftLeftKer hQ x) N
  rw [eLpNorm_eq_of_eq_exp_mul hmem.aestronglyMeasurable (-x) (fun r ↦ by
      rw [schrLeftRem_eq]; congr 2; push_cast; ring),
    Complex.eLpNorm_real_sub_partialSum_eq (memLp_zsShiftLeftKer hQ x)
      (integrableOn_zsShiftLeftKer hQ x) N]
  simp only [schrLeftSPPSCoeff_apply, zsShiftLeftKer_eq]

private lemma eLpNorm_schrRightRem_eq {Q : ℝ → ℂ} (hQ : ODE.IsFaddeevPotential Q) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ schrRightRem Q x N (r : ℂ)) 2 volume =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) *
        Real.sqrt (∑' k : ℕ, ‖schrRightSPPSCoeff Q x (N + 1 + k)‖ ^ 2)) := by
  have hmem := Complex.memLp_real_sub_partialSum (memLp_zsShiftRightKer hQ x)
    (integrableOn_zsShiftRightKer hQ x) N
  rw [eLpNorm_eq_of_eq_exp_mul hmem.aestronglyMeasurable x (fun r ↦ by
      rw [schrRightRem_eq]; congr 2; ring),
    Complex.eLpNorm_real_sub_partialSum_eq (memLp_zsShiftRightKer hQ x)
      (integrableOn_zsShiftRightKer hQ x) N]
  simp only [schrRightSPPSCoeff_apply, zsShiftRightKer_eq]

private lemma eLpNorm_half_comb_le {f f₁ f₂ : ℝ → ℂ} (c : ℂ) (hc : ‖c‖ = (1 / 2 : ℝ))
    {A : ℝ} (hA : 0 ≤ A) (he₁ : eLpNorm f₁ 2 volume = ENNReal.ofReal A)
    (he₂ : eLpNorm f₂ 2 volume = ENNReal.ofReal A) (hf : ∀ r : ℝ, f r = c * (f₁ r + f₂ r)) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal A := by
  have heq : f = fun r : ℝ ↦ c * (f₁ r + f₂ r) := funext hf
  have hc_en : ‖c‖ₑ = ENNReal.ofReal (1 / 2 : ℝ) := (ofReal_norm c).symm.trans (by rw [hc])
  calc eLpNorm f 2 volume
      = ‖c‖ₑ * eLpNorm (f₁ + f₂) 2 volume := by rw [heq]; exact eLpNorm_const_smul c _ 2 volume
    _ ≤ ‖c‖ₑ * (eLpNorm f₁ 2 volume + eLpNorm f₂ 2 volume) :=
        mul_le_mul_of_nonneg_left (eLpNorm_add_le (by norm_num)) bot_le
    _ = ENNReal.ofReal A := by
        rw [hc_en, he₁, he₂, ← ENNReal.ofReal_add hA hA, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma eLpNorm_schrLeftRem_zs_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ schrLeftRem (zsPot1 q) x N (r : ℂ)) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsLeftSPPSTailNorm q x N) ∧
      eLpNorm (fun r : ℝ ↦ schrLeftRem (zsPot2 q) x N (r : ℂ)) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsLeftSPPSTailNorm q x N) := by
  have h1 := eLpNorm_schrLeftRem_eq (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x N
  have h2 := eLpNorm_schrLeftRem_eq (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) x N
  simp_rw [← zsLeftSPPSCoeff_apply] at h1; rw [← zsLeftSPPSTailNorm_apply] at h1
  rw [tail_sq_zsPot2_left, ← zsLeftSPPSTailNorm_apply] at h2; exact ⟨h1, h2⟩

private lemma eLpNorm_schrRightRem_zs_eq {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ schrRightRem (zsPot1 q) x N (r : ℂ)) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsRightSPPSTailNorm q x N) ∧
      eLpNorm (fun r : ℝ ↦ schrRightRem (zsPot2 q) x N (r : ℂ)) 2 volume =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsRightSPPSTailNorm q x N) := by
  have h1 := eLpNorm_schrRightRem_eq (isFaddeevPotential_zsPot1 hq_pc1 hsq hqp) x N
  have h2 := eLpNorm_schrRightRem_eq (isFaddeevPotential_zsPot2 hq_pc1 hsq hqp) x N
  simp_rw [← zsRightSPPSCoeff_apply] at h1; rw [← zsRightSPPSTailNorm_apply] at h1
  rw [tail_sq_zsPot2_right, ← zsRightSPPSTailNorm_apply] at h2; exact ⟨h1, h2⟩

/-- Theorem `Th estimates` Part (2) (`(681)`): `‖φ₁(·, x) - φ_{1,N}(·, x)‖_{L²(ℝ)} ≤ √(2π) ε_N(x)`.
-/
theorem eLpNorm_zsJostPhi_fst_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).1 - zsPhi1PartialSum q x N (r : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsLeftSPPSTailNorm q x N) := by
  obtain ⟨h1, h2⟩ := eLpNorm_schrLeftRem_zs_eq hq_pc1 hsq hqp x N
  exact eLpNorm_half_comb_le (1 / 2 : ℂ) (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (zsLeftSPPSTailNorm_nonneg q x N)) h1 h2
    fun r ↦ zsPhi1_sub_partialSum_eq hq_pc1 hsq hqp (by simp) x N

/-- Theorem `Th estimates` Part (2) for `φ₂`: `‖φ₂(·, x) - φ_{2,N}(·, x)‖_{L²(ℝ)} ≤ √(2π) ε_N(x)`.
-/
theorem eLpNorm_zsJostPhi_snd_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).2 - zsPhi2PartialSum q x N (r : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsLeftSPPSTailNorm q x N) := by
  obtain ⟨h1, h2⟩ := eLpNorm_schrLeftRem_zs_eq hq_pc1 hsq hqp x N
  exact eLpNorm_half_comb_le (-Complex.I / 2 : ℂ) (by simp)
    (mul_nonneg (Real.sqrt_nonneg _) (zsLeftSPPSTailNorm_nonneg q x N)) h1
    ((eLpNorm_neg _ _ _).trans h2)
    fun r ↦ by rw [zsPhi2_sub_partialSum_eq hq_pc1 hsq hqp (by simp) x N, sub_eq_add_neg]; rfl

/-- Theorem `Th estimates` Part (2) for `ψ₁`:
`‖ψ₁(·, x) - ψ_{1,N}(·, x)‖_{L²(ℝ)} ≤ √(2π) ε_N^R(x)`. -/
theorem eLpNorm_zsJostPsi_fst_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsRightSPPSTailNorm q x N) := by
  obtain ⟨h1, h2⟩ := eLpNorm_schrRightRem_zs_eq hq_pc1 hsq hqp x N
  exact eLpNorm_half_comb_le (Complex.I / 2 : ℂ) (by simp)
    (mul_nonneg (Real.sqrt_nonneg _) (zsRightSPPSTailNorm_nonneg q x N)) h1
    ((eLpNorm_neg _ _ _).trans h2)
    fun r ↦ by rw [zsPsi1_sub_partialSum_eq hq_pc1 hsq hqp (by simp) x N, sub_eq_add_neg]; rfl

/-- Theorem `Th estimates` Part (2) for `ψ₂`:
`‖ψ₂(·, x) - ψ_{2,N}(·, x)‖_{L²(ℝ)} ≤ √(2π) ε_N^R(x)`. -/
theorem eLpNorm_zsJostPsi_snd_sub_partialSum_le {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) (N : ℕ) :
    eLpNorm (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) * zsRightSPPSTailNorm q x N) := by
  obtain ⟨h1, h2⟩ := eLpNorm_schrRightRem_zs_eq hq_pc1 hsq hqp x N
  exact eLpNorm_half_comb_le (1 / 2 : ℂ) (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (zsRightSPPSTailNorm_nonneg q x N)) h1 h2
    fun r ↦ zsPsi2_sub_partialSum_eq hq_pc1 hsq hqp (by simp) x N

private lemma tendsto_tailNorm_of_coeff (c : ℕ → ℂ) :
    Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * Real.sqrt (∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2)))
      atTop (𝓝 0) := by
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖c (N + 1 + k)‖ ^ 2) atTop (𝓝 0) :=
    ((tendsto_sum_nat_add (fun n ↦ ‖c n‖ ^ 2)).comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ tsum_congr fun k ↦ by rw [Nat.add_comm]
  simpa only [ENNReal.ofReal_zero, mul_zero, Real.sqrt_zero] using
    ENNReal.tendsto_ofReal (htail.sqrt.const_mul (Real.sqrt (2 * Real.pi)))

/-- `L²(ℝ)` convergence `‖φ₁(·, x) - φ_{1,N}(·, x)‖_{L²(ℝ)} → 0` as `N → ∞`. -/
theorem tendsto_zsPhi1PartialSum_eLpNorm {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm
        (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).1 - zsPhi1PartialSum q x N (r : ℂ)) 2 volume)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tailNorm_of_coeff (zsLeftSPPSCoeff q x)) (fun _ ↦ bot_le)
    (eLpNorm_zsJostPhi_fst_sub_partialSum_le hq_pc1 hsq hqp x)

/-- `L²(ℝ)` convergence `‖φ₂(·, x) - φ_{2,N}(·, x)‖_{L²(ℝ)} → 0` as `N → ∞`. -/
theorem tendsto_zsPhi2PartialSum_eLpNorm {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm
        (fun r : ℝ ↦ (zsJostPhi q (r : ℂ) x).2 - zsPhi2PartialSum q x N (r : ℂ)) 2 volume)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tailNorm_of_coeff (zsLeftSPPSCoeff q x)) (fun _ ↦ bot_le)
    (eLpNorm_zsJostPhi_snd_sub_partialSum_le hq_pc1 hsq hqp x)

/-- `L²(ℝ)` convergence `‖ψ₁(·, x) - ψ_{1,N}(·, x)‖_{L²(ℝ)} → 0` as `N → ∞`. -/
theorem tendsto_zsPsi1PartialSum_eLpNorm {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm
        (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).1 - zsPsi1PartialSum q x N (r : ℂ)) 2 volume)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tailNorm_of_coeff (zsRightSPPSCoeff q x)) (fun _ ↦ bot_le)
    (eLpNorm_zsJostPsi_fst_sub_partialSum_le hq_pc1 hsq hqp x)

/-- `L²(ℝ)` convergence `‖ψ₂(·, x) - ψ_{2,N}(·, x)‖_{L²(ℝ)} → 0` as `N → ∞`. -/
theorem tendsto_zsPsi2PartialSum_eLpNorm {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    Tendsto (fun N : ℕ ↦ eLpNorm
        (fun r : ℝ ↦ (zsJostPsi q (r : ℂ) x).2 - zsPsi2PartialSum q x N (r : ℂ)) 2 volume)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tailNorm_of_coeff (zsRightSPPSCoeff q x)) (fun _ ↦ bot_le)
    (eLpNorm_zsJostPsi_snd_sub_partialSum_le hq_pc1 hsq hqp x)

/-- **Erratum 1 counterexample**: for the Section 6 Example 2 potential `qEx2 2` at `x = 1` and
`N = 0`, the unamended paper inequality `(669)` with `exp (-ρ.im * x)` fails along `ρ = k * I`. -/
theorem erratum1_counterexample :
    ¬ ∀ ρ : ℂ, 0 < ρ.im →
      ‖(zsJostPhi (qEx2 2) ρ 1).1 - zsPhi1PartialSum (qEx2 2) 1 0 ρ‖ ≤
        zsLeftSPPSTailNorm (qEx2 2) 1 0 * (Real.exp (-ρ.im * 1) / Real.sqrt (2 * ρ.im)) := by
  intro hbad
  set h₁ : ℝ := (1 + Real.tanh 1) / 2
  have hh₁_pos : 0 < h₁ := by dsimp only [h₁]; linarith [(abs_lt.mp (Real.abs_tanh_lt_one 1)).1]
  have hb0_re : (zsLeftSPPSCoeff (qEx2 2) 1 0).re = -4 * h₁ + 3 * h₁ ^ 2 := by
    have hspec := (zsJostPhi_half_I_eq_b0 (isPiecewiseC1Real_qEx2 2)
      (integrable_moment_sq_qEx2 zero_lt_two) (integrable_moment_deriv_qEx2 zero_lt_two) 1).1
    rw [zsJostPhi_qEx2_two_half_I 1, Prod.smul_fst, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hspec
    have hre := congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _) hspec)
    rw [← Complex.ofReal_pow] at hre
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    dsimp only [h₁]; linarith
  set ε₀ : ℝ := zsLeftSPPSTailNorm (qEx2 2) 1 0
  set c : ℝ := 3 / 16 * h₁ ^ 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 2 (ε₀ / c))
  have hk2 : (2 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
  have hk_ε : ε₀ < c * (k : ℝ) :=
    ((div_lt_iff₀ hc_pos).mp (lt_of_le_of_lt (le_max_right _ _) hk_gt)).trans_eq (mul_comm _ _)
  let ρ : ℂ := (k : ℂ) * Complex.I
  have hρ_im : ρ.im = (k : ℝ) := by simp [ρ]
  have hρ_pos : 0 < ρ.im := by rw [hρ_im]; linarith
  have hineq := hbad ρ hρ_pos
  have hrhs_le : ε₀ * (Real.exp (-ρ.im * 1) / Real.sqrt (2 * ρ.im)) ≤ ε₀ := by
    rw [hρ_im, mul_one]
    refine mul_le_of_le_one_right (zsLeftSPPSTailNorm_nonneg _ _ _)
      ((div_le_one (by positivity)).mpr ((Real.exp_le_one_iff.mpr (by linarith)).trans
        (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith))))
  have hlhs_eval : ‖(zsJostPhi (qEx2 2) ρ 1).1 - zsPhi1PartialSum (qEx2 2) 1 0 ρ‖ =
      Real.exp (k : ℝ) * (3 * h₁ ^ 2 * ((k : ℝ) - 1 / 2) /
        (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) := by
    have hphi := congrArg Prod.fst (zsJostPhi_qEx2_two hρ_pos.le 1)
    simp only [Prod.smul_fst, smul_eq_mul] at hphi
    have h12 : (1 / 2 : ℂ) - Complex.I * ρ = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by
      dsimp only [ρ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have h32 : (3 / 2 : ℂ) - Complex.I * ρ = (((k : ℝ) + 3 / 2 : ℝ) : ℂ) := by
      dsimp only [ρ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hexp_arg : -Complex.I * ρ * ((1 : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      dsimp only [ρ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hps : zsPhi1PartialSum (qEx2 2) 1 0 ρ =
        Complex.exp ((k : ℝ) : ℂ) *
          (1 + (((k : ℝ) + 1 / 2 : ℝ) : ℂ)⁻¹ * ((-4 * h₁ + 3 * h₁ ^ 2 : ℝ) : ℂ)) := by
      rw [zsPhi1PartialSum_apply, zero_add, Finset.range_one, Finset.sum_singleton,
        Complex.cayleyUpperToDisk_add_one hρ_pos.le, hexp_arg, h12, hb0_re]
      simp only [pow_zero, one_mul]
    rw [hphi, hps, hexp_arg, h12, h32, ← mul_sub, norm_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1
    have halg_real : (1 - 4 * h₁ / ((k : ℝ) + 1 / 2) +
          6 * h₁ ^ 2 / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) -
        (1 + ((k : ℝ) + 1 / 2)⁻¹ * (-4 * h₁ + 3 * h₁ ^ 2)) =
        -(3 * h₁ ^ 2 * ((k : ℝ) - 1 / 2) / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) := by
      field_simp [show (k : ℝ) + 1 / 2 ≠ 0 by linarith, show (k : ℝ) + 3 / 2 ≠ 0 by linarith]; ring
    have halg : (1 - 4 * (h₁ : ℂ) / (((k : ℝ) + 1 / 2 : ℝ) : ℂ) +
          6 * (h₁ : ℂ) ^ 2 / ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (((k : ℝ) + 3 / 2 : ℝ) : ℂ))) -
        (1 + (((k : ℝ) + 1 / 2 : ℝ) : ℂ)⁻¹ * ((-4 * h₁ + 3 * h₁ ^ 2 : ℝ) : ℂ)) =
        ((-(3 * h₁ ^ 2 * ((k : ℝ) - 1 / 2) / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) : ℝ) :
          ℂ) := by
      have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) halg_real
      push_cast at hcast ⊢; exact hcast
    rw [halg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity [show 0 ≤ (k : ℝ) - 1 / 2 by linarith])]
  have hexp_sq : (k : ℝ) ^ 2 / 2 ≤ Real.exp (k : ℝ) := by
    calc (k : ℝ) ^ 2 / 2 = (k : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) := by norm_num
      _ ≤ Real.exp (k : ℝ) := Real.pow_div_factorial_le_exp (k : ℝ) (by linarith) 2
  have hfrac_low : 1 / (8 * (k : ℝ)) ≤
      ((k : ℝ) - 1 / 2) / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hlhs_low : c * (k : ℝ) ≤
      ‖(zsJostPhi (qEx2 2) ρ 1).1 - zsPhi1PartialSum (qEx2 2) 1 0 ρ‖ := by
    rw [hlhs_eval]
    have hstep : 3 * h₁ ^ 2 * (1 / (8 * (k : ℝ))) ≤
        3 * h₁ ^ 2 * ((k : ℝ) - 1 / 2) / (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac_low (by positivity)
    calc c * (k : ℝ) = ((k : ℝ) ^ 2 / 2) * (3 * h₁ ^ 2 * (1 / (8 * (k : ℝ)))) := by
          dsimp only [c]; field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
      _ ≤ Real.exp (k : ℝ) * (3 * h₁ ^ 2 * ((k : ℝ) - 1 / 2) /
          (((k : ℝ) + 1 / 2) * ((k : ℝ) + 3 / 2))) :=
          mul_le_mul hexp_sq hstep (by positivity) (Real.exp_pos _).le
  linarith

/-! ### 4. Theorem `Th q from b0 and a0` (`(713)–(731)`) and Errata 2 & 3 -/

private lemma exp_neg_half_mul_exp_half (x : ℝ) : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
  rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]

private lemma exp_half_mul_exp_neg_half (x : ℝ) : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
  rw [mul_comm, exp_neg_half_mul_exp_half]

private lemma hasDerivAt_exp_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) ((1 / 2) * Real.exp (x / 2)) x :=
  (((hasDerivAt_id x).div_const 2).exp).congr_deriv (by simp [div_eq_mul_inv, mul_comm])

private lemma hasDerivAt_exp_neg_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) ((-1 / 2) * Real.exp (-x / 2)) x :=
  ((((hasDerivAt_id x).neg).div_const 2).exp).congr_deriv
    (by simp [div_eq_mul_inv, mul_comm, neg_mul])

private lemma isZSSolution_half_I_real {q : ℝ → ℝ} {n : ℝ → ℂ × ℂ}
    (hn : IsZSSolution q (Complex.I / 2) n) (x : ℝ) :
    HasDerivAt (fun t ↦ (n t).1.re) ((1 / 2 : ℝ) * (n x).1.re + q x * (n x).2.re) x ∧
      HasDerivAt (fun t ↦ (n t).2.re) (-(1 / 2 : ℝ) * (n x).2.re - q x * (n x).1.re) x := by
  have h12 : -Complex.I * (Complex.I / 2) = ((1 / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have h12' : Complex.I * (Complex.I / 2) = ((-1 / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hsol := isZSSolution_iff.mp hn x; rw [h12, h12'] at hsol
  refine ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsol.1).congr_deriv ?_,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsol.2).congr_deriv ?_⟩ <;>
  · simp only [Complex.reCLM_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_div]

private lemma zsJostPhi_half_I_re {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (t : ℝ) :
    (zsJostPhi q (Complex.I / 2) t).1.re = Real.exp (t / 2) * (1 + (zsLeftSPPSCoeff q t 0).re) ∧
      (zsJostPhi q (Complex.I / 2) t).2.re = Real.exp (t / 2) * (zsLeftSPPSCoeff q t 0).im := by
  have h := zsJostPhi_half_I_eq_b0 hq_pc1 hsq hqp t
  have h1 := congrArg Complex.re h.1; have h2 := congrArg Complex.re h.2
  rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at h1 h2
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im, mul_zero, zero_mul, sub_zero] at h1 h2; exact ⟨h1, h2⟩

private lemma zsJostPsi_half_I_re {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (t : ℝ) :
    (zsJostPsi q (Complex.I / 2) t).1.re = -Real.exp (-t / 2) * (zsRightSPPSCoeff q t 0).im ∧
      (zsJostPsi q (Complex.I / 2) t).2.re =
        Real.exp (-t / 2) * (1 + (zsRightSPPSCoeff q t 0).re) := by
  have h := zsJostPsi_half_I_eq_a0 hq_pc1 hsq hqp t
  have h1 := congrArg Complex.re h.1; have h2 := congrArg Complex.re h.2
  rw [show -(t : ℂ) / 2 = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp] at h1 h2
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, mul_zero, zero_mul, neg_zero,
    sub_zero] at h1 h2; exact ⟨h1, h2⟩

/-- Differentiability of `Re b₀(x)` with `(Re b₀)'(x) = q(x) · Im b₀(x)`. -/
theorem hasDerivAt_re_zsLeftSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (zsLeftSPPSCoeff q t 0).re)
      (q x * (zsLeftSPPSCoeff q x 0).im) x := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  rw [show (fun t : ℝ ↦ (zsLeftSPPSCoeff q t 0).re) = fun t : ℝ ↦
      Real.exp (-t / 2) * (zsJostPhi q (Complex.I / 2) t).1.re - 1 from funext fun t ↦ by
    rw [(zsJostPhi_half_I_re hq_pc1 hsq hqp t).1, ← mul_assoc, exp_neg_half_mul_exp_half,
      one_mul, add_sub_cancel_left]]
  refine (((hasDerivAt_exp_neg_half x).mul (isZSSolution_half_I_real
    (isZSSolution_zsJostPhi hq_pc1.continuous hq_int (by simp)) x).1).sub_const 1).congr_deriv ?_
  rw [(zsJostPhi_half_I_re hq_pc1 hsq hqp x).1, (zsJostPhi_half_I_re hq_pc1 hsq hqp x).2]
  linear_combination q x * (zsLeftSPPSCoeff q x 0).im * exp_neg_half_mul_exp_half x

/-- Differentiability of `Im b₀(x)` with `(Im b₀)'(x) = -Im b₀(x) - q(x) · (1 + Re b₀(x))`. -/
theorem hasDerivAt_im_zsLeftSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (zsLeftSPPSCoeff q t 0).im)
      (-(zsLeftSPPSCoeff q x 0).im - q x * (1 + (zsLeftSPPSCoeff q x 0).re)) x := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  rw [show (fun t : ℝ ↦ (zsLeftSPPSCoeff q t 0).im) =
      fun t : ℝ ↦ Real.exp (-t / 2) * (zsJostPhi q (Complex.I / 2) t).2.re from funext fun t ↦ by
    rw [(zsJostPhi_half_I_re hq_pc1 hsq hqp t).2, ← mul_assoc, exp_neg_half_mul_exp_half, one_mul]]
  refine ((hasDerivAt_exp_neg_half x).mul (isZSSolution_half_I_real
    (isZSSolution_zsJostPhi hq_pc1.continuous hq_int (by simp)) x).2).congr_deriv ?_
  rw [(zsJostPhi_half_I_re hq_pc1 hsq hqp x).1, (zsJostPhi_half_I_re hq_pc1 hsq hqp x).2]
  linear_combination (-(zsLeftSPPSCoeff q x 0).im - q x * (1 + (zsLeftSPPSCoeff q x 0).re)) *
    exp_neg_half_mul_exp_half x

/-- Differentiability of `b₀(x) = zsLeftSPPSCoeff q x 0`. -/
theorem hasDerivAt_zsLeftSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ zsLeftSPPSCoeff q t 0)
      ((q x * (zsLeftSPPSCoeff q x 0).im : ℝ) +
        Complex.I * (-(zsLeftSPPSCoeff q x 0).im - q x * (1 + (zsLeftSPPSCoeff q x 0).re))) x := by
  have hre := (hasDerivAt_re_zsLeftSPPSCoeff_zero hq_pc1 hsq hqp x).ofReal_comp
  have him := ((hasDerivAt_im_zsLeftSPPSCoeff_zero hq_pc1 hsq hqp x).ofReal_comp).const_mul
    Complex.I
  exact ((hre.add him).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp; rw [mul_comm Complex.I, Complex.re_add_im])).congr_deriv (by push_cast; ring)

/-- Differentiability of `Re a₀(x)` with `(Re a₀)'(x) = q(x) · Im a₀(x)`. -/
theorem hasDerivAt_re_zsRightSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (zsRightSPPSCoeff q t 0).re)
      (q x * (zsRightSPPSCoeff q x 0).im) x := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  rw [show (fun t : ℝ ↦ (zsRightSPPSCoeff q t 0).re) =
      fun t : ℝ ↦ Real.exp (t / 2) * (zsJostPsi q (Complex.I / 2) t).2.re - 1 from funext fun t ↦ by
    rw [(zsJostPsi_half_I_re hq_pc1 hsq hqp t).2, ← mul_assoc, exp_half_mul_exp_neg_half,
      one_mul, add_sub_cancel_left]]
  refine (((hasDerivAt_exp_half x).mul (isZSSolution_half_I_real
    (isZSSolution_zsJostPsi hq_pc1.continuous hq_int (by simp)) x).2).sub_const 1).congr_deriv ?_
  rw [(zsJostPsi_half_I_re hq_pc1 hsq hqp x).1, (zsJostPsi_half_I_re hq_pc1 hsq hqp x).2]
  linear_combination q x * (zsRightSPPSCoeff q x 0).im * exp_half_mul_exp_neg_half x

/-- Differentiability of `Im a₀(x)` with `(Im a₀)'(x) = Im a₀(x) - q(x) · (1 + Re a₀(x))`. -/
theorem hasDerivAt_im_zsRightSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (zsRightSPPSCoeff q t 0).im)
      ((zsRightSPPSCoeff q x 0).im - q x * (1 + (zsRightSPPSCoeff q x 0).re)) x := by
  have hq_int := hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp
  rw [show (fun t : ℝ ↦ (zsRightSPPSCoeff q t 0).im) =
      fun t : ℝ ↦ -Real.exp (t / 2) * (zsJostPsi q (Complex.I / 2) t).1.re from funext fun t ↦ by
    rw [(zsJostPsi_half_I_re hq_pc1 hsq hqp t).1]
    simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc, exp_half_mul_exp_neg_half, one_mul]]
  have hexp_neg : HasDerivAt (fun t : ℝ ↦ -Real.exp (t / 2)) (-(1 / 2 * Real.exp (x / 2))) x :=
    (hasDerivAt_exp_half x).neg
  refine (hexp_neg.mul (isZSSolution_half_I_real
    (isZSSolution_zsJostPsi hq_pc1.continuous hq_int (by simp)) x).1).congr_deriv ?_
  rw [(zsJostPsi_half_I_re hq_pc1 hsq hqp x).1, (zsJostPsi_half_I_re hq_pc1 hsq hqp x).2]
  linear_combination ((zsRightSPPSCoeff q x 0).im - q x * (1 + (zsRightSPPSCoeff q x 0).re)) *
    exp_half_mul_exp_neg_half x

/-- Differentiability of `a₀(x) = zsRightSPPSCoeff q x 0`. -/
theorem hasDerivAt_zsRightSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ zsRightSPPSCoeff q t 0)
      ((q x * (zsRightSPPSCoeff q x 0).im : ℝ) +
        Complex.I * ((zsRightSPPSCoeff q x 0).im - q x * (1 + (zsRightSPPSCoeff q x 0).re))) x := by
  have hre := (hasDerivAt_re_zsRightSPPSCoeff_zero hq_pc1 hsq hqp x).ofReal_comp
  have him := ((hasDerivAt_im_zsRightSPPSCoeff_zero hq_pc1 hsq hqp x).ofReal_comp).const_mul
    Complex.I
  exact ((hre.add him).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
    dsimp; rw [mul_comm Complex.I, Complex.re_add_im])).congr_deriv (by push_cast; ring)

private lemma deriv_zsLeftSPPSCoeff_zero_re_im {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    (deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).re = q x * (zsLeftSPPSCoeff q x 0).im ∧
      (deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).im =
        -(zsLeftSPPSCoeff q x 0).im - q x * (1 + (zsLeftSPPSCoeff q x 0).re) := by
  have hd := (hasDerivAt_zsLeftSPPSCoeff_zero hq_pc1 hsq hqp x).deriv; rw [hd]; simp

private lemma deriv_zsRightSPPSCoeff_zero_re_im {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    (deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).re = q x * (zsRightSPPSCoeff q x 0).im ∧
      (deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).im =
        (zsRightSPPSCoeff q x 0).im - q x * (1 + (zsRightSPPSCoeff q x 0).re) := by
  have hd := (hasDerivAt_zsRightSPPSCoeff_zero hq_pc1 hsq hqp x).deriv; rw [hd]; simp

/-- Guarded recovery formula `(719)` for `q(x)` from `b₀(x)` when `Im b₀(x) - Re b₀(x) - 1 ≠ 0`. -/
theorem q_eq_of_zsLeftSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) {x : ℝ}
    (hb : (zsLeftSPPSCoeff q x 0).im - (zsLeftSPPSCoeff q x 0).re - 1 ≠ 0) :
    ((1 / 2 : ℝ) * (1 + (zsLeftSPPSCoeff q x 0).re + (zsLeftSPPSCoeff q x 0).im) +
        (deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).re +
        (deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).im) /
      ((zsLeftSPPSCoeff q x 0).im - (zsLeftSPPSCoeff q x 0).re - 1) + 1 / 2 = q x := by
  obtain ⟨hre, him⟩ := deriv_zsLeftSPPSCoeff_zero_re_im hq_pc1 hsq hqp x
  rw [hre, him]; field_simp [hb]; ring

/-- Guarded recovery formula `(713)` for `q(x)` from `(e^{x/2}(1 + Re b₀(x) + Im b₀(x)))'`
when `Im b₀(x) - Re b₀(x) - 1 ≠ 0`. -/
theorem q_eq_of_zsLeftSPPSCoeff_zero_deriv {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) {x : ℝ}
    (hb : (zsLeftSPPSCoeff q x 0).im - (zsLeftSPPSCoeff q x 0).re - 1 ≠ 0) :
    deriv (fun t : ℝ ↦ Real.exp (t / 2) *
        (1 + (zsLeftSPPSCoeff q t 0).re + (zsLeftSPPSCoeff q t 0).im)) x /
      (Real.exp (x / 2) * ((zsLeftSPPSCoeff q x 0).im - (zsLeftSPPSCoeff q x 0).re - 1)) +
      1 / 2 = q x := by
  have hd_sum := ((hasDerivAt_const x (1 : ℝ)).add
    (hasDerivAt_re_zsLeftSPPSCoeff_zero hq_pc1 hsq hqp x)).add
    (hasDerivAt_im_zsLeftSPPSCoeff_zero hq_pc1 hsq hqp x)
  rw [zero_add] at hd_sum
  have hd_prod : HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2) *
      (1 + (zsLeftSPPSCoeff q t 0).re + (zsLeftSPPSCoeff q t 0).im))
      ((1 / 2 * Real.exp (x / 2)) * (1 + (zsLeftSPPSCoeff q x 0).re + (zsLeftSPPSCoeff q x 0).im) +
        Real.exp (x / 2) * (q x * (zsLeftSPPSCoeff q x 0).im +
          (-(zsLeftSPPSCoeff q x 0).im - q x * (1 + (zsLeftSPPSCoeff q x 0).re)))) x :=
    (hasDerivAt_exp_half x).mul hd_sum
  rw [hd_prod.deriv]; field_simp [hb, (Real.exp_pos (x / 2)).ne']; ring

/-- Guarded recovery formula `(730)` for `q(x)` from `a₀(x)` when `1 + Re a₀(x) + Im a₀(x) ≠ 0`. -/
theorem q_eq_of_zsRightSPPSCoeff_zero {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) {x : ℝ}
    (ha : 1 + (zsRightSPPSCoeff q x 0).re + (zsRightSPPSCoeff q x 0).im ≠ 0) :
    (-(1 / 2 : ℝ) * (1 + (zsRightSPPSCoeff q x 0).re - (zsRightSPPSCoeff q x 0).im) +
        (deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).re -
        (deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).im) /
      (1 + (zsRightSPPSCoeff q x 0).re + (zsRightSPPSCoeff q x 0).im) + 1 / 2 = q x := by
  obtain ⟨hre, him⟩ := deriv_zsRightSPPSCoeff_zero_re_im hq_pc1 hsq hqp x
  rw [hre, him]; field_simp [ha]; ring

/-- Guarded recovery formula `(724)` for `q(x)` from `(e^{-x/2}(1 + Re a₀(x) - Im a₀(x)))'`
when `1 + Re a₀(x) + Im a₀(x) ≠ 0`. -/
theorem q_eq_of_zsRightSPPSCoeff_zero_deriv {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) {x : ℝ}
    (ha : 1 + (zsRightSPPSCoeff q x 0).re + (zsRightSPPSCoeff q x 0).im ≠ 0) :
    deriv (fun t : ℝ ↦ Real.exp (-t / 2) *
        (1 + (zsRightSPPSCoeff q t 0).re - (zsRightSPPSCoeff q t 0).im)) x /
      (Real.exp (-x / 2) * (1 + (zsRightSPPSCoeff q x 0).re + (zsRightSPPSCoeff q x 0).im)) +
      1 / 2 = q x := by
  have hd_sub := ((hasDerivAt_const x (1 : ℝ)).add
    (hasDerivAt_re_zsRightSPPSCoeff_zero hq_pc1 hsq hqp x)).sub
    (hasDerivAt_im_zsRightSPPSCoeff_zero hq_pc1 hsq hqp x)
  rw [zero_add] at hd_sub
  have hd_prod : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2) *
      (1 + (zsRightSPPSCoeff q t 0).re - (zsRightSPPSCoeff q t 0).im))
      ((-1 / 2 * Real.exp (-x / 2)) *
          (1 + (zsRightSPPSCoeff q x 0).re - (zsRightSPPSCoeff q x 0).im) +
        Real.exp (-x / 2) * (q x * (zsRightSPPSCoeff q x 0).im -
          ((zsRightSPPSCoeff q x 0).im - q x * (1 + (zsRightSPPSCoeff q x 0).re)))) x :=
    (hasDerivAt_exp_neg_half x).mul hd_sub
  rw [hd_prod.deriv]; field_simp [ha, (Real.exp_pos (-x / 2)).ne']; ring

private lemma eq_zero_of_sq_add_sq_le_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Global positivity `(1 + Re b₀(x))² + (Im b₀(x))² > 0` for all `x ∈ ℝ`. -/
theorem one_add_re_zsLeftSPPSCoeff_zero_sq_add_im_sq_pos {q : ℝ → ℝ}
    (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    0 < (1 + (zsLeftSPPSCoeff q x 0).re) ^ 2 + (zsLeftSPPSCoeff q x 0).im ^ 2 := by
  by_contra hle; push Not at hle
  obtain ⟨h1, h2⟩ := eq_zero_of_sq_add_sq_le_zero hle
  have hpair := zsJostPhi_half_I_eq_b0 hq_pc1 hsq hqp x
  refine zsJostPhi_half_I_ne_zero hq_pc1.continuous
    (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp) x (Prod.ext ?_ ?_)
  · rw [hpair.1, show (1 : ℂ) + ((zsLeftSPPSCoeff q x 0).re : ℂ) = 0 by exact_mod_cast h1,
      mul_zero]
  · rw [hpair.2, h2, Complex.ofReal_zero, mul_zero]

/-- Global positivity `(1 + Re a₀(x))² + (Im a₀(x))² > 0` for all `x ∈ ℝ`. -/
theorem one_add_re_zsRightSPPSCoeff_zero_sq_add_im_sq_pos {q : ℝ → ℝ}
    (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    0 < (1 + (zsRightSPPSCoeff q x 0).re) ^ 2 + (zsRightSPPSCoeff q x 0).im ^ 2 := by
  by_contra hle; push Not at hle
  obtain ⟨h1, h2⟩ := eq_zero_of_sq_add_sq_le_zero hle
  have hpair := zsJostPsi_half_I_eq_a0 hq_pc1 hsq hqp x
  refine zsJostPsi_half_I_ne_zero hq_pc1.continuous
    (hq_pc1.integrable_of_sq_and_deriv_moment hsq hqp) x (Prod.ext ?_ ?_)
  · rw [hpair.1, h2, Complex.ofReal_zero, mul_zero]
  · rw [hpair.2, show (1 : ℂ) + ((zsRightSPPSCoeff q x 0).re : ℂ) = 0 by exact_mod_cast h1,
      mul_zero]

/-- Globally nonvanishing potential recovery from `b₀` (valid for all `x ∈ ℝ`, with no singularity
hypothesis). -/
theorem q_eq_of_zsLeftSPPSCoeff_zero_global {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    ((zsLeftSPPSCoeff q x 0).im * (deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).re -
        (1 + (zsLeftSPPSCoeff q x 0).re) *
          ((deriv (fun t ↦ zsLeftSPPSCoeff q t 0) x).im + (zsLeftSPPSCoeff q x 0).im)) /
      ((1 + (zsLeftSPPSCoeff q x 0).re) ^ 2 + (zsLeftSPPSCoeff q x 0).im ^ 2) = q x := by
  obtain ⟨hre, him⟩ := deriv_zsLeftSPPSCoeff_zero_re_im hq_pc1 hsq hqp x
  have hden := (one_add_re_zsLeftSPPSCoeff_zero_sq_add_im_sq_pos hq_pc1 hsq hqp x).ne'
  rw [hre, him]; field_simp [hden]; ring

/-- Globally nonvanishing potential recovery from `a₀` (valid for all `x ∈ ℝ`, with no singularity
hypothesis). -/
theorem q_eq_of_zsRightSPPSCoeff_zero_global {q : ℝ → ℝ} (hq_pc1 : IsPiecewiseC1Real q)
    (hsq : Integrable (fun x : ℝ ↦ (1 + |x|) * (q x) ^ 2) volume)
    (hqp : Integrable (fun x : ℝ ↦ (1 + |x|) * |deriv q x|) volume) (x : ℝ) :
    ((zsRightSPPSCoeff q x 0).im * (deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).re -
        (1 + (zsRightSPPSCoeff q x 0).re) *
          ((deriv (fun t ↦ zsRightSPPSCoeff q t 0) x).im - (zsRightSPPSCoeff q x 0).im)) /
      ((1 + (zsRightSPPSCoeff q x 0).re) ^ 2 + (zsRightSPPSCoeff q x 0).im ^ 2) = q x := by
  obtain ⟨hre, him⟩ := deriv_zsRightSPPSCoeff_zero_re_im hq_pc1 hsq hqp x
  have hden := (one_add_re_zsRightSPPSCoeff_zero_sq_add_im_sq_pos hq_pc1 hsq hqp x).ne'
  rw [hre, him]; field_simp [hden]; ring

/-- **Erratum 2 counterexample**: for the Section 6 Example 2 potential `qEx2 2` at `x = 0`, the
denominator `Im b₀(0) - Re b₀(0) - 1` vanishes, and both unguarded formulas `(713)` and `(719)`
evaluate to `1 / 2 ≠ 2 = qEx2 2 0`. -/
theorem erratum2_counterexample :
    (zsLeftSPPSCoeff (qEx2 2) 0 0).im - (zsLeftSPPSCoeff (qEx2 2) 0 0).re - 1 = 0 ∧
      deriv (fun t : ℝ ↦ Real.exp (t / 2) *
          (1 + (zsLeftSPPSCoeff (qEx2 2) t 0).re + (zsLeftSPPSCoeff (qEx2 2) t 0).im)) 0 /
        (Real.exp (0 / 2) * ((zsLeftSPPSCoeff (qEx2 2) 0 0).im -
          (zsLeftSPPSCoeff (qEx2 2) 0 0).re - 1)) + 1 / 2 = 1 / 2 ∧
      ((1 / 2 : ℝ) * (1 + (zsLeftSPPSCoeff (qEx2 2) 0 0).re + (zsLeftSPPSCoeff (qEx2 2) 0 0).im) +
          (deriv (fun t ↦ zsLeftSPPSCoeff (qEx2 2) t 0) 0).re +
          (deriv (fun t ↦ zsLeftSPPSCoeff (qEx2 2) t 0) 0).im) /
        ((zsLeftSPPSCoeff (qEx2 2) 0 0).im - (zsLeftSPPSCoeff (qEx2 2) 0 0).re - 1) + 1 / 2 =
        1 / 2 ∧
      (1 / 2 : ℝ) ≠ qEx2 2 0 := by
  have hpair := zsJostPhi_half_I_eq_b0 (isPiecewiseC1Real_qEx2 2)
    (integrable_moment_sq_qEx2 zero_lt_two) (integrable_moment_deriv_qEx2 zero_lt_two) 0
  rw [zsJostPhi_qEx2_two_half_I_zero] at hpair
  have hr := congrArg Complex.re hpair.1; have hi := congrArg Complex.re hpair.2
  simp only [Complex.ofReal_zero, zero_div, Complex.exp_zero, one_mul, Complex.add_re,
    Complex.one_re, Complex.ofReal_re, Complex.neg_re, Complex.div_ofNat_re] at hr hi
  have hden : (zsLeftSPPSCoeff (qEx2 2) 0 0).im - (zsLeftSPPSCoeff (qEx2 2) 0 0).re - 1 = 0 := by
    linarith
  have hq0 : qEx2 2 0 = 2 := by simp [qEx2_apply]
  exact ⟨hden, by rw [hden, mul_zero, div_zero, zero_add], by rw [hden, div_zero, zero_add],
    by rw [hq0]; norm_num⟩

/-- **Erratum 3 counterexample**: for the Section 6 Example 2 potential `qEx2 2` at `x = 0`, the
denominator `1 + Re a₀(0) + Im a₀(0)` vanishes, and both unguarded formulas `(724)` and `(730)`
evaluate to `1 / 2 ≠ 2 = qEx2 2 0`. -/
theorem erratum3_counterexample :
    1 + (zsRightSPPSCoeff (qEx2 2) 0 0).re + (zsRightSPPSCoeff (qEx2 2) 0 0).im = 0 ∧
      deriv (fun t : ℝ ↦ Real.exp (-t / 2) *
          (1 + (zsRightSPPSCoeff (qEx2 2) t 0).re - (zsRightSPPSCoeff (qEx2 2) t 0).im)) 0 /
        (Real.exp (-0 / 2) * (1 + (zsRightSPPSCoeff (qEx2 2) 0 0).re +
          (zsRightSPPSCoeff (qEx2 2) 0 0).im)) + 1 / 2 = 1 / 2 ∧
      (-(1 / 2 : ℝ) * (1 + (zsRightSPPSCoeff (qEx2 2) 0 0).re -
            (zsRightSPPSCoeff (qEx2 2) 0 0).im) +
          (deriv (fun t ↦ zsRightSPPSCoeff (qEx2 2) t 0) 0).re -
          (deriv (fun t ↦ zsRightSPPSCoeff (qEx2 2) t 0) 0).im) /
        (1 + (zsRightSPPSCoeff (qEx2 2) 0 0).re + (zsRightSPPSCoeff (qEx2 2) 0 0).im) + 1 / 2 =
        1 / 2 ∧
      (1 / 2 : ℝ) ≠ qEx2 2 0 := by
  have hpair := zsJostPsi_half_I_eq_a0 (isPiecewiseC1Real_qEx2 2)
    (integrable_moment_sq_qEx2 zero_lt_two) (integrable_moment_deriv_qEx2 zero_lt_two) 0
  have heven : (fun s : ℝ ↦ qEx2 2 (-s)) = qEx2 2 := funext fun s ↦ by
    simp [qEx2_apply, Real.cosh_neg]
  have hpsi0 : zsJostPsi (qEx2 2) (Complex.I / 2) 0 = (-(1 / 4 : ℂ), -(1 / 4 : ℂ)) := by
    rw [zsJostPsi_apply, heven, neg_zero, zsJostPhi_qEx2_two_half_I_zero]
  rw [hpsi0] at hpair
  have hr := congrArg Complex.re hpair.2; have hi := congrArg Complex.re hpair.1
  simp only [Complex.ofReal_zero, neg_zero, zero_div, Complex.exp_zero, neg_mul, one_mul,
    Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re,
    Complex.div_ofNat_re] at hr hi
  have hden : 1 + (zsRightSPPSCoeff (qEx2 2) 0 0).re + (zsRightSPPSCoeff (qEx2 2) 0 0).im = 0 := by
    linarith
  have hq0 : qEx2 2 0 = 2 := by simp [qEx2_apply]
  exact ⟨hden, by rw [hden, mul_zero, div_zero, zero_add], by rw [hden, div_zero, zero_add],
    by rw [hq0]; norm_num⟩

end Papers.arxiv_2505_02169
