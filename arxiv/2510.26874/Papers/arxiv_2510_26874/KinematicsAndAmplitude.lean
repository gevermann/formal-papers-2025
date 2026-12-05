module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# KMOC Formalism, Five-Point Kinematics, and Tree-Level Amplitudes

Formalizes Sections 2 and 3.1 (`Sections/KMOC.tex` and `Sections/waveform_tree.tex`) of
arXiv:2510.26874v1:
- Unitary KMOC expectation-value difference, `S = 1 + i T` decomposition, stationary-phase
  Gaussian, and oscillatory Fresnel limit (`Section 2.1`);
- Mostly-minus Minkowski kinematics built on `TauCeti.lorentzForm` and `TauCeti.hyperboloid`,
  null-timelike orthogonality, on-shell momentum invariants, and longitudinal/transverse
  splitting (`Sections 2.2, 3.1`);
- Five-point tree amplitude tensor structures, unitarity cuts (`q₁² = 0`, `q₂² = 0`) connecting
  `classicalTree3Pt` and `classicalComptonNonFact`, `y` vs. `γ` & `L120` erratum, longitudinal
  Gram-determinant Jacobian reduction, and total-derivative IBP vanishing (`Section 3.1`).
  The Schwinger-parameterized transverse Fourier integral family `I(n₁, n₂, n₃)` (`masterJ₁`–
  `masterJ₆`) is formalized in `Papers.arxiv_2510_26874.TransverseFourierIntegrals`.
-/

namespace Papers.arxiv_2510_26874

open scoped InnerProductSpace RealInnerProductSpace Topology
open Complex Filter MeasureTheory Set

public section

/-! ## Section 2.1: KMOC Expectation Value and S-Matrix Decomposition -/

/-- KMOC expectation-value difference (`eq:expectation_value`): on a complex Hilbert space, for
an operator `S` satisfying `S† S = 1` (note `KMOC.tex:34` prints `S S† = 1`, whereas algebraically
`S† [O, S] = S† O S - (S† S) O` uses `S† S = 1`, which holds for a unitary `S`-matrix),
`⟨S ψ | O (S ψ)⟩ - ⟨ψ | O ψ⟩ = ⟨ψ | S† [O, S] ψ⟩`. -/
theorem kmoc_expectation_eq_commutator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S O : H →L[ℂ] H) (hS : S.adjoint.comp S = ContinuousLinearMap.id ℂ H)
    (ψ : H) :
    ⟪S ψ, O (S ψ)⟫_ℂ - ⟪ψ, O ψ⟫_ℂ =
      ⟪ψ, (S.adjoint.comp (O.comp S - S.comp O)) ψ⟫_ℂ := by
  have h1 : ⟪S ψ, O (S ψ)⟫_ℂ = ⟪ψ, S.adjoint (O (S ψ))⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right S ψ (O (S ψ))).symm
  have h2 : S.adjoint (S (O ψ)) = O ψ :=
    congr_fun (congr_arg DFunLike.coe hS) (O ψ)
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub, h2, inner_sub_right]

/-- `S = 1 + i T` decomposition of the KMOC commutator `S† [O, S]` (`eq:frequencydomain`):
if `S = 1 + i T` and `S† = 1 - i T†`, then `S† [O, S] = i [O, T] + T† [O, T]`, splitting into the
linear-in-`T` five-point term and the quadratic-in-`T` cut term. -/
theorem kmoc_sMatrix_commutator_expansion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T O : H →L[ℂ] H) :
    let S : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + Complex.I • T
    S.adjoint.comp (O.comp S - S.comp O) =
      Complex.I • (O.comp T - T.comp O) + T.adjoint.comp (O.comp T - T.comp O) := by
  intro S
  have hS_adj : S.adjoint = ContinuousLinearMap.id ℂ H - Complex.I • T.adjoint := by
    dsimp only [S]
    change star (1 + Complex.I • T) = 1 - Complex.I • star T
    rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hcomm : O.comp S - S.comp O = Complex.I • (O.comp T - T.comp O) := by
    ext ψ
    dsimp only [S]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, smul_sub]
    abel
  rw [hS_adj, hcomm]
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, map_sub, map_smul, smul_sub, smul_smul, Complex.I_mul_I]
  module

/-- Unitarity optical-theorem identity for `S = 1 + i T`: `S† S = 1` is equivalent to
`i (T - T†) + T† T = 0` (`KMOC.tex:188`). -/
theorem kmoc_unitarity_optical_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    let S : H →L[ℂ] H := ContinuousLinearMap.id ℂ H + Complex.I • T
    S.adjoint.comp S = ContinuousLinearMap.id ℂ H ↔
      Complex.I • (T - T.adjoint) + T.adjoint.comp T = 0 := by
  intro S
  have hS_adj : S.adjoint = ContinuousLinearMap.id ℂ H - Complex.I • T.adjoint := by
    dsimp only [S]
    change star (1 + Complex.I • T) = 1 - Complex.I • star T
    rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hexp : S.adjoint.comp S - ContinuousLinearMap.id ℂ H =
      Complex.I • (T - T.adjoint) + T.adjoint.comp T := by
    rw [hS_adj]
    ext ψ
    dsimp only [S]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, smul_apply, map_add, map_smul, smul_sub, smul_smul,
      Complex.I_mul_I]
    module
  constructor
  · intro h
    rw [← hexp, h, sub_self]
  · intro h
    rw [← sub_eq_zero, hexp, h]

/-- Stationary-phase Gaussian integral on the `(D-2)`-dimensional transverse angular space
(`KMOC.tex:167`): for any complex damping `α` with `0 < α.re`,
`∫ u : EuclideanSpace ℝ (Fin d), cexp (-α * ‖u‖^2) = (π / α) ^ (d / 2)`. -/
theorem kmoc_stationary_phase_gaussian {d : ℕ} {α : ℂ} (hα : 0 < α.re) :
    ∫ u : EuclideanSpace ℝ (Fin d), Complex.exp (-α * (‖u‖ ^ 2 : ℂ)) =
      (Real.pi / α) ^ ((d : ℂ) / 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) hα
  simpa [finrank_euclideanSpace_fin] using h

/-- Stationary-phase Fresnel limit (`KMOC.tex:167`, `eq:LipsMassless`): taking the damping
`δ → 0⁺` in `α = δ + i ω r / 2` yields `exp (-i π d / 4) * (2 π / (ω r)) ^ (d / 2)` for
`0 < ω * r`. -/
theorem kmoc_stationary_phase_fresnel {d : ℕ} {ω r : ℝ} (hωr : 0 < ω * r) :
    Tendsto
      (fun δ : ℝ ↦ ∫ u : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((δ : ℂ) + Complex.I * ((ω * r / 2 : ℝ) : ℂ)) * (‖u‖ ^ 2 : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.exp (-Complex.I * Real.pi * (d : ℂ) / 4) *
        ((2 * Real.pi / (ω * r) : ℝ) : ℂ) ^ ((d : ℂ) / 2))) := by
  let c : ℝ := ω * r / 2
  let r₀ : ℝ := 2 * Real.pi / (ω * r)
  have hc : 0 < c := half_pos hωr
  have hr₀ : 0 < r₀ := by positivity
  have hc_ne : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
  let L : ℂ := (Real.pi : ℂ) / (Complex.I * (c : ℂ))
  have hL_eq : L = (-Complex.I) * (r₀ : ℂ) := by
    have hcr : c * r₀ = Real.pi := by dsimp [c, r₀]; field_simp; exact div_self hωr.ne'
    rw [show L = (Real.pi : ℂ) / (Complex.I * (c : ℂ)) from rfl, div_eq_iff hc_ne, ← hcr]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hL_slit : L ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, hL_eq]
    right
    simpa using hr₀.ne'
  have hpow_lim : Tendsto (fun δ : ℝ ↦ ((Real.pi : ℂ) /
        ((δ : ℂ) + Complex.I * (c : ℂ))) ^ ((d : ℂ) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (L ^ ((d : ℂ) / 2))) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z ^ ((d : ℂ) / 2)) L :=
      ((hasDerivAt_id L).cpow_const hL_slit).continuousAt
    have harg : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ) / ((δ : ℂ) + Complex.I * (c : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have h0 : (0 : ℂ) + Complex.I * (c : ℂ) ≠ 0 := by simpa using hc_ne
      have hca : ContinuousAt (fun δ : ℝ ↦ (Real.pi : ℂ) / ((δ : ℂ) + Complex.I * (c : ℂ))) 0 :=
        continuousAt_const.div (Complex.continuous_ofReal.continuousAt.add continuousAt_const) h0
      simpa [L] using hca.tendsto.mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp harg
  have hL_pow : L ^ ((d : ℂ) / 2) = Complex.exp (-Complex.I * Real.pi * (d : ℂ) / 4) *
      (r₀ : ℂ) ^ ((d : ℂ) / 2) := by
    have hne : L ≠ 0 := Complex.slitPlane_ne_zero hL_slit
    have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    have harg_r0 : Complex.arg (r₀ : ℂ) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr₀.le, rfl⟩
    have harg : Complex.arg (-Complex.I) + Complex.arg (r₀ : ℂ) ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_neg_I, harg_r0, add_zero]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hr₀C, hL_eq,
      Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hr₀C harg, Complex.log_neg_I,
      ← Complex.ofReal_log hr₀.le, add_mul, Complex.exp_add]
    congr 2; ring
  rw [hL_pow] at hpow_lim
  refine hpow_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  have hre : 0 < ((δ : ℂ) + Complex.I * (c : ℂ)).re := by simpa using hδ
  exact (kmoc_stationary_phase_gaussian hre).symm

/-! ## Section 2.2: Mostly-Minus Minkowski Kinematics via `TauCeti.lorentzForm` -/

section Kinematics

/-! ### Mostly-Minus Minkowski Algebra -/

section MinkDot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mostly-minus Minkowski inner product `(+, -, ..., -)` on `ℝ × E`, obtained directly by
negating `TauCeti.lorentzForm`. -/
noncomputable def minkDot (u v : ℝ × E) : ℝ := -TauCeti.lorentzForm u v

theorem minkDot_def (u v : ℝ × E) : minkDot u v = -TauCeti.lorentzForm u v := by
  unfold minkDot; rfl

theorem minkDot_apply (u v : ℝ × E) : minkDot u v = u.1 * v.1 - ⟪u.2, v.2⟫_ℝ := by
  rw [minkDot_def, TauCeti.lorentzForm_apply]
  ring

theorem minkDot_comm (u v : ℝ × E) : minkDot u v = minkDot v u := by
  simp only [minkDot_apply, real_inner_comm]
  ring

@[simp]
theorem minkDot_add_left (u v w : ℝ × E) :
    minkDot (u + v) w = minkDot u w + minkDot v w := by
  simp only [minkDot_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

@[simp]
theorem minkDot_add_right (u v w : ℝ × E) :
    minkDot u (v + w) = minkDot u v + minkDot u w := by
  simp only [minkDot_apply, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

@[simp]
theorem minkDot_sub_left (u v w : ℝ × E) :
    minkDot (u - v) w = minkDot u w - minkDot v w := by
  simp only [minkDot_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

@[simp]
theorem minkDot_sub_right (u v w : ℝ × E) :
    minkDot u (v - w) = minkDot u v - minkDot u w := by
  simp only [minkDot_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

@[simp]
theorem minkDot_smul_left (c : ℝ) (u v : ℝ × E) :
    minkDot (c • u) v = c * minkDot u v := by
  simp only [minkDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

@[simp]
theorem minkDot_smul_right (c : ℝ) (u v : ℝ × E) :
    minkDot u (c • v) = c * minkDot u v := by
  simp only [minkDot_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_right]
  ring

@[simp]
theorem minkDot_zero_left (v : ℝ × E) : minkDot (0 : ℝ × E) v = 0 := by
  simp [minkDot_apply]

@[simp]
theorem minkDot_zero_right (u : ℝ × E) : minkDot u (0 : ℝ × E) = 0 := by
  simp [minkDot_apply]

/-- Minkowski norm squared `v² = v · v` in mostly-minus signature (`= TauCeti.minkowskiNormSq`). -/
theorem minkDot_self_eq_minkowskiNormSq (v : ℝ × E) :
    minkDot v v = TauCeti.minkowskiNormSq v := by
  rw [minkDot_apply, TauCeti.minkowskiNormSq_def, real_inner_self_eq_norm_sq, sq]
  ring

/-- Null-timelike orthogonality (`waveform_tree.tex:105-107`): if `u` is timelike (`u² > 0`),
`k` is null (`k² = 0`), and `u · k = 0`, then necessarily `k = 0`. -/
theorem null_orthog_timelike_eq_zero {u k : ℝ × E} (hu : 0 < TauCeti.minkowskiNormSq u)
    (hk : TauCeti.minkowskiNormSq k = 0) (huk : minkDot u k = 0) : k = 0 := by
  rw [TauCeti.minkowskiNormSq_def] at hu hk
  rw [minkDot_apply] at huk
  have hk_norm : k.1 ^ 2 = ‖k.2‖ ^ 2 := sub_eq_zero.mp hk
  have hu_lt : ‖u.2‖ < |u.1| := by
    have hsq : ‖u.2‖ ^ 2 < |u.1| ^ 2 := by
      rw [sq_abs]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hk2_zero : k.2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖k.2‖ := norm_pos_iff.mpr hne
    have hcs : |⟪u.2, k.2⟫_ℝ| ≤ ‖u.2‖ * ‖k.2‖ := abs_real_inner_le_norm u.2 k.2
    have hprod : u.1 * k.1 = ⟪u.2, k.2⟫_ℝ := sub_eq_zero.mp huk
    have h_abs : |u.1| * |k.1| = |⟪u.2, k.2⟫_ℝ| := by rw [← abs_mul, hprod]
    have hk1_abs : |k.1| = ‖k.2‖ := by
      have hsq : |k.1| ^ 2 = ‖k.2‖ ^ 2 := by rw [sq_abs, hk_norm]
      exact (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    rw [hk1_abs] at h_abs
    have hle : |u.1| * ‖k.2‖ ≤ ‖u.2‖ * ‖k.2‖ := h_abs ▸ hcs
    have hle2 : |u.1| ≤ ‖u.2‖ := le_of_mul_le_mul_right hle hpos
    linarith
  have hk1_zero : k.1 = 0 := by
    simp only [hk2_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      at hk_norm
    exact sq_eq_zero_iff.mp hk_norm
  exact Prod.ext hk1_zero hk2_zero

/-- Orthogonality to a timelike vector forces spacelikeness (`KMOC.tex`, `waveform_tree.tex:216`):
if `u² > 0` and `u · v = 0`, then `v² ≤ 0`. -/
theorem orthog_timelike_spacelike {u v : ℝ × E} (hu : 0 < TauCeti.minkowskiNormSq u)
    (huv : minkDot u v = 0) : TauCeti.minkowskiNormSq v ≤ 0 := by
  rw [TauCeti.minkowskiNormSq_def] at hu ⊢
  rw [minkDot_apply] at huv
  have hu_lt : ‖u.2‖ ^ 2 < u.1 ^ 2 := by linarith
  have hu1_ne : u.1 ≠ 0 := by
    intro h0
    rw [h0] at hu_lt
    nlinarith [sq_nonneg ‖u.2‖]
  have hv1 : v.1 = ⟪u.2, v.2⟫_ℝ / u.1 := by
    have hmul : u.1 * v.1 = ⟪u.2, v.2⟫_ℝ := sub_eq_zero.mp huv
    exact eq_div_iff hu1_ne |>.mpr (by linarith)
  have hcs : ⟪u.2, v.2⟫_ℝ ^ 2 ≤ ‖u.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm u.2 v.2
    have h2 : |⟪u.2, v.2⟫_ℝ| ^ 2 ≤ (‖u.2‖ * ‖v.2‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith
  have hu1_sq_pos : 0 < u.1 ^ 2 := sq_pos_of_ne_zero hu1_ne
  rw [hv1, div_pow, sub_nonpos, div_le_iff₀ hu1_sq_pos]
  nlinarith [sq_nonneg ‖v.2‖]

/-- Two distinct future-directed unit 4-velocities `u₁, u₂ ∈ hyperboloid E` satisfy `u₁ · u₂ > 1`
(`KMOC.tex:323, 336`, `γ > 1`). -/
theorem relVelocity_gt_one {u₁ u₂ : ℝ × E} (hu₁ : u₁ ∈ TauCeti.hyperboloid E)
    (hu₂ : u₂ ∈ TauCeti.hyperboloid E) (hne : u₁ ≠ u₂) : 1 < minkDot u₁ u₂ := by
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def] at hu₁ hu₂
  have ht₁ : u₁.1 ^ 2 = 1 + ‖u₁.2‖ ^ 2 := by linarith
  have ht₂ : u₂.1 ^ 2 = 1 + ‖u₂.2‖ ^ 2 := by linarith
  have hinner : ⟪u₁.2, u₂.2⟫_ℝ ≤ ‖u₁.2‖ * ‖u₂.2‖ := real_inner_le_norm u₁.2 u₂.2
  have hprod_sq : (u₁.1 * u₂.1) ^ 2 = (1 + ‖u₁.2‖ * ‖u₂.2‖) ^ 2 + (‖u₁.2‖ - ‖u₂.2‖) ^ 2 := by
    calc (u₁.1 * u₂.1) ^ 2
        = u₁.1 ^ 2 * u₂.1 ^ 2 := by ring
      _ = (1 + ‖u₁.2‖ ^ 2) * (1 + ‖u₂.2‖ ^ 2) := by rw [ht₁, ht₂]
      _ = (1 + ‖u₁.2‖ * ‖u₂.2‖) ^ 2 + (‖u₁.2‖ - ‖u₂.2‖) ^ 2 := by ring
  have hpos1 : 0 ≤ u₁.1 * u₂.1 := mul_nonneg (le_of_lt hu₁.1) (le_of_lt hu₂.1)
  have hpos2 : 0 ≤ 1 + ‖u₁.2‖ * ‖u₂.2‖ := by positivity
  have hge : 1 + ‖u₁.2‖ * ‖u₂.2‖ ≤ u₁.1 * u₂.1 := by
    have hsq : (1 + ‖u₁.2‖ * ‖u₂.2‖) ^ 2 ≤ (u₁.1 * u₂.1) ^ 2 := by
      linarith [sq_nonneg (‖u₁.2‖ - ‖u₂.2‖)]
    exact (sq_le_sq₀ hpos2 hpos1).mp hsq
  rw [minkDot_apply]
  by_contra hnot
  push Not at hnot
  have heq_dot : 1 + ‖u₁.2‖ * ‖u₂.2‖ = u₁.1 * u₂.1 := by linarith
  have heq_inner : ⟪u₁.2, u₂.2⟫_ℝ = ‖u₁.2‖ * ‖u₂.2‖ := by linarith
  have heq_norm : ‖u₁.2‖ = ‖u₂.2‖ := by
    have h0 : (‖u₁.2‖ - ‖u₂.2‖) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hsub_sq : ‖u₁.2 - u₂.2‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, heq_inner, heq_norm]
    ring
  have hu2_eq : u₁.2 = u₂.2 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  have hu1_eq : u₁.1 = u₂.1 := by
    have hsq : u₁.1 ^ 2 = u₂.1 ^ 2 := by rw [ht₁, ht₂, hu2_eq]
    exact (sq_eq_sq₀ (le_of_lt hu₁.1) (le_of_lt hu₂.1)).mp hsq
  exact hne (Prod.ext hu1_eq hu2_eq)

end MinkDot

/-- Momentum-space five-point kinematics (`KMOC.tex:295-325`, Fig. 1). -/
structure MomentumKinematics (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- First incoming classical 4-velocity. -/
  u₁ : ℝ × E
  /-- Second incoming classical 4-velocity. -/
  u₂ : ℝ × E
  /-- First momentum mismatch `q₁`. -/
  q₁ : ℝ × E
  /-- Second momentum mismatch `q₂`. -/
  q₂ : ℝ × E
  /-- Emitted graviton momentum `k = q₁ + q₂`. -/
  k : ℝ × E
  /-- `u₁` lies on the unit future hyperboloid. -/
  hu₁ : u₁ ∈ TauCeti.hyperboloid E
  /-- `u₂` lies on the unit future hyperboloid. -/
  hu₂ : u₂ ∈ TauCeti.hyperboloid E
  /-- Distinct velocities (`γ > 1`). -/
  hu_ne : u₁ ≠ u₂
  /-- Momentum conservation `k = q₁ + q₂`. -/
  hk_eq : k = q₁ + q₂
  /-- Graviton mass-shell condition `k² = 0`. -/
  hk_null : TauCeti.minkowskiNormSq k = 0
  /-- On-shell delta constraint `u₁ · q₁ = 0`. -/
  hu₁q₁ : minkDot u₁ q₁ = 0
  /-- On-shell delta constraint `u₂ · q₂ = 0`. -/
  hu₂q₂ : minkDot u₂ q₂ = 0

/-- Relative Lorentz factor `γ = u₁ · u₂` (`KMOC.tex:317`). -/
noncomputable def MomentumKinematics.gamma {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : MomentumKinematics E) : ℝ := minkDot K.u₁ K.u₂

theorem MomentumKinematics.gamma_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : MomentumKinematics E) : K.gamma = minkDot K.u₁ K.u₂ := by
  unfold MomentumKinematics.gamma; rfl

theorem MomentumKinematics.one_lt_gamma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : MomentumKinematics E) : 1 < K.gamma :=
  relVelocity_gt_one K.hu₁ K.hu₂ K.hu_ne

/-- `q₁ · q₂ = -(q₁² + q₂²) / 2` from `k = q₁ + q₂` and `k² = 0` (`KMOC.tex:318`). -/
theorem MomentumKinematics.q1_dot_q2_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : MomentumKinematics E) :
    minkDot K.q₁ K.q₂ = -(TauCeti.minkowskiNormSq K.q₁ + TauCeti.minkowskiNormSq K.q₂) / 2 := by
  have h := K.hk_null
  rw [← minkDot_self_eq_minkowskiNormSq, K.hk_eq, minkDot_add_left, minkDot_add_right,
    minkDot_add_right, minkDot_comm K.q₂ K.q₁, minkDot_self_eq_minkowskiNormSq,
    minkDot_self_eq_minkowskiNormSq] at h
  linarith

/-- Energy variables `w₁ = u₁ · q₂ = u₁ · k` and `w₂ = u₂ · q₁ = u₂ · k` (`KMOC.tex:317`). -/
theorem MomentumKinematics.u1_dot_k_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : MomentumKinematics E) : minkDot K.u₁ K.k = minkDot K.u₁ K.q₂ := by
  rw [K.hk_eq, minkDot_add_right, K.hu₁q₁, zero_add]

theorem MomentumKinematics.u2_dot_k_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : MomentumKinematics E) : minkDot K.u₂ K.k = minkDot K.u₂ K.q₁ := by
  rw [K.hk_eq, minkDot_add_right, K.hu₂q₂, add_zero]

/-- Concrete rational inhabitant of `MomentumKinematics (EuclideanSpace ℝ (Fin 3))` satisfying
every momentum-space physical-region inequality (`KMOC.tex:317-324`). -/
noncomputable def momentumKinematicsExample : MomentumKinematics (EuclideanSpace ℝ (Fin 3)) where
  u₁ := (1, 0)
  u₂ := (5 / 4, WithLp.toLp 2 ![3 / 4, 0, 0])
  q₁ := (0, WithLp.toLp 2 ![-5, 3, 0])
  q₂ := (3, WithLp.toLp 2 ![5, 0, 0])
  k := (3, WithLp.toLp 2 ![0, 3, 0])
  hu₁ := TauCeti.mem_hyperboloid.mpr ⟨one_pos, by
    rw [TauCeti.minkowskiNormSq_def]; norm_num⟩
  hu₂ := TauCeti.mem_hyperboloid.mpr ⟨by norm_num, by
    rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]; norm_num⟩
  hu_ne := fun h ↦ by
    have h0 := congrArg Prod.fst h
    dsimp only at h0
    norm_num at h0
  hk_eq := Prod.ext (by norm_num) (by
    ext i; fin_cases i <;> simp)
  hk_null := by
    rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  hu₁q₁ := by rw [minkDot_apply]; simp
  hu₂q₂ := by
    rw [minkDot_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply, conj_trivial]; norm_num

/-- Non-vacuity and physical-region joint satisfiability of `MomentumKinematics` (`eq:kinematics1`):
`γ = 5/4 > 1`, `w₁ = 3 > 0`, `w₂ = 15/4 > 0`, `q₁² = -34 < 0`, and `q₂² = -16 < 0`. -/
theorem momentumKinematics_nonempty :
    Nonempty (MomentumKinematics (EuclideanSpace ℝ (Fin 3))) ∧
      1 < momentumKinematicsExample.gamma ∧
      0 < minkDot momentumKinematicsExample.u₁ momentumKinematicsExample.k ∧
      0 < minkDot momentumKinematicsExample.u₂ momentumKinematicsExample.k ∧
      TauCeti.minkowskiNormSq momentumKinematicsExample.q₁ < 0 ∧
      TauCeti.minkowskiNormSq momentumKinematicsExample.q₂ < 0 := by
  refine ⟨⟨momentumKinematicsExample⟩, momentumKinematicsExample.one_lt_gamma, ?_, ?_, ?_, ?_⟩
  · rw [minkDot_apply]; simp [momentumKinematicsExample]
  · rw [minkDot_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp [momentumKinematicsExample, RCLike.inner_apply, conj_trivial]
  · rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq]
    simp [momentumKinematicsExample, Fin.sum_univ_three]; norm_num
  · rw [TauCeti.minkowskiNormSq_def, EuclideanSpace.norm_sq_eq]
    simp [momentumKinematicsExample, Fin.sum_univ_three]; norm_num

/-- Shifted classical momenta `p̄ᵢ = mᵢ uᵢ + qᵢ / 2` (`KMOC.tex:305-307`) satisfy
`p̄ᵢ² = mᵢ² + qᵢ² / 4` when `uᵢ · qᵢ = 0`. -/
theorem shifted_momentum_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u q : ℝ × E} {m : ℝ} (hu : TauCeti.minkowskiNormSq u = 1)
    (huq : minkDot u q = 0) :
    TauCeti.minkowskiNormSq (m • u + (1 / 2 : ℝ) • q) =
      m ^ 2 + TauCeti.minkowskiNormSq q / 4 := by
  rw [← minkDot_self_eq_minkowskiNormSq]
  simp only [minkDot_add_left, minkDot_add_right, minkDot_smul_left, minkDot_smul_right]
  rw [minkDot_comm q u, huq, minkDot_self_eq_minkowskiNormSq, minkDot_self_eq_minkowskiNormSq, hu]
  ring

/-- Impact-parameter space kinematics for the frequency-domain waveform (`KMOC.tex:327-337`). -/
structure WaveformKinematics (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- First incoming 4-velocity. -/
  u₁ : ℝ × E
  /-- Second incoming 4-velocity. -/
  u₂ : ℝ × E
  /-- Null emitted graviton momentum `k`. -/
  k : ℝ × E
  /-- Spacelike impact parameter `b = b₁ - b₂`. -/
  b : ℝ × E
  /-- `u₁` lies on the unit future hyperboloid. -/
  hu₁ : u₁ ∈ TauCeti.hyperboloid E
  /-- `u₂` lies on the unit future hyperboloid. -/
  hu₂ : u₂ ∈ TauCeti.hyperboloid E
  /-- Distinct velocities (`γ > 1`). -/
  hu_ne : u₁ ≠ u₂
  /-- Null graviton momentum `k² = 0`. -/
  hk_null : TauCeti.minkowskiNormSq k = 0
  /-- `u₁ · b = 0`. -/
  hu₁b : minkDot u₁ b = 0
  /-- `u₂ · b = 0`. -/
  hu₂b : minkDot u₂ b = 0
  /-- Spacelike impact parameter `b² < 0`. -/
  hb_spacelike : TauCeti.minkowskiNormSq b < 0
  /-- Positive comoving frequency `w₁ = u₁ · k > 0`. -/
  hw₁_pos : 0 < minkDot u₁ k
  /-- Positive comoving frequency `w₂ = u₂ · k > 0`. -/
  hw₂_pos : 0 < minkDot u₂ k

/-- Relative Lorentz factor `γ = u₁ · u₂` (`> 1`). -/
noncomputable def WaveformKinematics.gamma {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ := minkDot K.u₁ K.u₂

/-- First comoving graviton frequency `w₁ = u₁ · k`. -/
noncomputable def WaveformKinematics.w₁ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ := minkDot K.u₁ K.k

/-- Second comoving graviton frequency `w₂ = u₂ · k`. -/
noncomputable def WaveformKinematics.w₂ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ := minkDot K.u₂ K.k

/-- Positive impact-parameter magnitude `|b| = √(-b²)` (`KMOC.tex:48`, `waveform_tree.tex:153`). -/
noncomputable def WaveformKinematics.bMag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ :=
  Real.sqrt (-TauCeti.minkowskiNormSq K.b)

theorem WaveformKinematics.gamma_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.gamma = minkDot K.u₁ K.u₂ := by
  unfold WaveformKinematics.gamma; rfl

theorem WaveformKinematics.w₁_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.w₁ = minkDot K.u₁ K.k := by
  unfold WaveformKinematics.w₁; rfl

theorem WaveformKinematics.w₂_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.w₂ = minkDot K.u₂ K.k := by
  unfold WaveformKinematics.w₂; rfl

theorem WaveformKinematics.bMag_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.bMag = Real.sqrt (-TauCeti.minkowskiNormSq K.b) := by
  unfold WaveformKinematics.bMag; rfl

theorem WaveformKinematics.one_lt_gamma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : 1 < K.gamma :=
  relVelocity_gt_one K.hu₁ K.hu₂ K.hu_ne

theorem WaveformKinematics.bMag_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : 0 < K.bMag :=
  Real.sqrt_pos.mpr (neg_pos.mpr K.hb_spacelike)

theorem WaveformKinematics.bMag_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.bMag ^ 2 = -TauCeti.minkowskiNormSq K.b :=
  Real.sq_sqrt (neg_pos.mpr K.hb_spacelike).le

/-- Unit spacelike impact parameter `b̂ = b / √(-b²)` satisfying `b̂² = -1` (`eq:newkin`). -/
noncomputable def WaveformKinematics.bHat {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ × E := (K.bMag)⁻¹ • K.b

theorem WaveformKinematics.bHat_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : K.bHat = (K.bMag)⁻¹ • K.b := by
  unfold WaveformKinematics.bHat; rfl

theorem WaveformKinematics.bHat_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) : TauCeti.minkowskiNormSq K.bHat = -1 := by
  rw [WaveformKinematics.bHat_def, TauCeti.minkowskiNormSq_smul, inv_pow, K.bMag_sq]
  have hne : TauCeti.minkowskiNormSq K.b ≠ 0 := ne_of_lt K.hb_spacelike
  field_simp

/-! ## Section 3.1: Longitudinal/Transverse Decomposition and Five-Point Amplitude -/

section LongitudinalSplit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First longitudinal coefficient `x₁(v)` onto the `{u₁, u₂}` plane (`waveform_tree.tex:168`). -/
noncomputable def longCoeff₁ (u₁ u₂ v : ℝ × E) : ℝ :=
  (minkDot u₁ v - minkDot u₁ u₂ * minkDot u₂ v) / (1 - minkDot u₁ u₂ ^ 2)

/-- Second longitudinal coefficient `x₂(v)` onto the `{u₁, u₂}` plane (`waveform_tree.tex:168`). -/
noncomputable def longCoeff₂ (u₁ u₂ v : ℝ × E) : ℝ :=
  (minkDot u₂ v - minkDot u₁ u₂ * minkDot u₁ v) / (1 - minkDot u₁ u₂ ^ 2)

/-- Longitudinal projection `v_∥ = x₁(v) u₁ + x₂(v) u₂` (`waveform_tree.tex:168`). -/
noncomputable def longitudinalPart (u₁ u₂ v : ℝ × E) : ℝ × E :=
  longCoeff₁ u₁ u₂ v • u₁ + longCoeff₂ u₁ u₂ v • u₂

/-- Transverse projection `v_⊥ = v - v_∥` orthogonal to `{u₁, u₂}` (`waveform_tree.tex:154`). -/
noncomputable def transversePart (u₁ u₂ v : ℝ × E) : ℝ × E := v - longitudinalPart u₁ u₂ v

theorem longitudinalPart_def (u₁ u₂ v : ℝ × E) :
    longitudinalPart u₁ u₂ v = longCoeff₁ u₁ u₂ v • u₁ + longCoeff₂ u₁ u₂ v • u₂ := by
  unfold longitudinalPart; rfl

theorem transversePart_def (u₁ u₂ v : ℝ × E) :
    transversePart u₁ u₂ v = v - longitudinalPart u₁ u₂ v := by
  unfold transversePart; rfl

theorem minkDot_u1_longitudinalPart {u₁ u₂ v : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hgam : 1 < minkDot u₁ u₂) :
    minkDot u₁ (longitudinalPart u₁ u₂ v) = minkDot u₁ v := by
  have hden : 1 - minkDot u₁ u₂ ^ 2 ≠ 0 := by nlinarith
  rw [longitudinalPart_def, minkDot_add_right, minkDot_smul_right, minkDot_smul_right,
    minkDot_self_eq_minkowskiNormSq, hu₁, longCoeff₁, longCoeff₂]
  field_simp [hden]
  ring

theorem minkDot_u2_longitudinalPart {u₁ u₂ v : ℝ × E}
    (hu₂ : TauCeti.minkowskiNormSq u₂ = 1) (hgam : 1 < minkDot u₁ u₂) :
    minkDot u₂ (longitudinalPart u₁ u₂ v) = minkDot u₂ v := by
  have hden : 1 - minkDot u₁ u₂ ^ 2 ≠ 0 := by nlinarith
  rw [longitudinalPart_def, minkDot_add_right, minkDot_smul_right, minkDot_smul_right,
    minkDot_comm u₂ u₁, minkDot_self_eq_minkowskiNormSq, hu₂, longCoeff₁, longCoeff₂]
  field_simp [hden]
  ring

theorem minkDot_u1_transversePart {u₁ u₂ v : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hgam : 1 < minkDot u₁ u₂) :
    minkDot u₁ (transversePart u₁ u₂ v) = 0 := by
  rw [transversePart_def, minkDot_sub_right, minkDot_u1_longitudinalPart hu₁ hgam, sub_self]

theorem minkDot_u2_transversePart {u₁ u₂ v : ℝ × E}
    (hu₂ : TauCeti.minkowskiNormSq u₂ = 1) (hgam : 1 < minkDot u₁ u₂) :
    minkDot u₂ (transversePart u₁ u₂ v) = 0 := by
  rw [transversePart_def, minkDot_sub_right, minkDot_u2_longitudinalPart hu₂ hgam, sub_self]

/-- Every transverse vector `v_⊥` is spacelike (`q_⊥² ≤ 0`, `eq:BOLDQ`). -/
theorem transversePart_spacelike {u₁ u₂ v : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hgam : 1 < minkDot u₁ u₂) :
    TauCeti.minkowskiNormSq (transversePart u₁ u₂ v) ≤ 0 := by
  have hpos : 0 < TauCeti.minkowskiNormSq u₁ := by rw [hu₁]; exact one_pos
  exact orthog_timelike_spacelike hpos (minkDot_u1_transversePart hu₁ hgam)

theorem minkDot_longitudinal_transverse {u₁ u₂ v w : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hu₂ : TauCeti.minkowskiNormSq u₂ = 1)
    (hgam : 1 < minkDot u₁ u₂) :
    minkDot (longitudinalPart u₁ u₂ v) (transversePart u₁ u₂ w) = 0 := by
  rw [longitudinalPart_def, minkDot_add_left, minkDot_smul_left, minkDot_smul_left,
    minkDot_u1_transversePart hu₁ hgam, minkDot_u2_transversePart hu₂ hgam]
  ring

/-- `transversePart` splits any Minkowski norm squared orthogonally as `v² = v_∥² + v_⊥²`. -/
theorem minkowskiNormSq_eq_longitudinal_add_transverse {u₁ u₂ v : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hu₂ : TauCeti.minkowskiNormSq u₂ = 1)
    (hgam : 1 < minkDot u₁ u₂) :
    TauCeti.minkowskiNormSq v =
      TauCeti.minkowskiNormSq (longitudinalPart u₁ u₂ v) +
        TauCeti.minkowskiNormSq (transversePart u₁ u₂ v) := by
  have hsplit : v = longitudinalPart u₁ u₂ v + transversePart u₁ u₂ v := by
    rw [transversePart_def]
    abel
  conv_lhs => rw [hsplit]
  rw [← minkDot_self_eq_minkowskiNormSq, minkDot_add_left, minkDot_add_right, minkDot_add_right,
    minkDot_comm (transversePart u₁ u₂ v), minkDot_longitudinal_transverse hu₁ hu₂ hgam,
    minkDot_self_eq_minkowskiNormSq, minkDot_self_eq_minkowskiNormSq]
  ring

end LongitudinalSplit

/-- First dimensionless rescaled energy `ŵ₁ = |b| w₁ / √(γ² - 1)` (`eq:newkin`). -/
noncomputable def WaveformKinematics.wHat₁ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ :=
  K.bMag * K.w₁ / Real.sqrt (K.gamma ^ 2 - 1)

/-- Second dimensionless rescaled energy `ŵ₂ = |b| w₂ / √(γ² - 1)` (`eq:newkin`). -/
noncomputable def WaveformKinematics.wHat₂ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) : ℝ :=
  K.bMag * K.w₂ / Real.sqrt (K.gamma ^ 2 - 1)

theorem WaveformKinematics.wHat₁_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) :
    K.wHat₁ = K.bMag * K.w₁ / Real.sqrt (K.gamma ^ 2 - 1) := by
  unfold WaveformKinematics.wHat₁; rfl

theorem WaveformKinematics.wHat₂_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) :
    K.wHat₂ = K.bMag * K.w₂ / Real.sqrt (K.gamma ^ 2 - 1) := by
  unfold WaveformKinematics.wHat₂; rfl

/-- Transverse dimensionless graviton norm squared (`eq:newkin`):
`k_⊥² = ŵ₁² + ŵ₂² - 2 γ ŵ₁ ŵ₂` for `k_⊥ = |b| (k - k_∥)`. -/
theorem WaveformKinematics.kPerp_normSq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : WaveformKinematics E) :
    TauCeti.minkowskiNormSq (K.bMag • transversePart K.u₁ K.u₂ K.k) =
      K.wHat₁ ^ 2 + K.wHat₂ ^ 2 - 2 * K.gamma * K.wHat₁ * K.wHat₂ := by
  have hu₁ := (TauCeti.mem_hyperboloid.mp K.hu₁).2
  have hu₂ := (TauCeti.mem_hyperboloid.mp K.hu₂).2
  have hgam : 1 < K.gamma := K.one_lt_gamma
  have hsplit := minkowskiNormSq_eq_longitudinal_add_transverse hu₁ hu₂ hgam (v := K.k)
  rw [K.hk_null] at hsplit
  have hk_perp : TauCeti.minkowskiNormSq (transversePart K.u₁ K.u₂ K.k) =
      -TauCeti.minkowskiNormSq (longitudinalPart K.u₁ K.u₂ K.k) := by linarith
  have hlong_sq : TauCeti.minkowskiNormSq (longitudinalPart K.u₁ K.u₂ K.k) =
      (K.w₁ ^ 2 + K.w₂ ^ 2 - 2 * K.gamma * K.w₁ * K.w₂) / (1 - K.gamma ^ 2) := by
    rw [← minkDot_self_eq_minkowskiNormSq, longitudinalPart_def]
    simp only [minkDot_add_left, minkDot_add_right, minkDot_smul_left, minkDot_smul_right]
    simp only [minkDot_self_eq_minkowskiNormSq, hu₁, hu₂, minkDot_comm K.u₂ K.u₁, longCoeff₁,
      longCoeff₂]
    have hden : 1 - K.gamma ^ 2 ≠ 0 := by nlinarith
    simp only [← WaveformKinematics.gamma_def, ← WaveformKinematics.w₁_def,
      ← WaveformKinematics.w₂_def]
    field_simp [hden]
    ring
  rw [TauCeti.minkowskiNormSq_smul, hk_perp, hlong_sq, WaveformKinematics.wHat₁,
    WaveformKinematics.wHat₂]
  have hgp : 0 < K.gamma ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (K.gamma ^ 2 - 1) ^ 2 = K.gamma ^ 2 - 1 := Real.sq_sqrt hgp.le
  have hne : K.gamma ^ 2 - 1 ≠ 0 := ne_of_gt hgp
  have h1m : 1 - K.gamma ^ 2 = -(K.gamma ^ 2 - 1) := by ring
  rw [h1m]
  field_simp [hne]
  rw [hsq]

/-- Complexified mostly-minus Minkowski inner product on `Fin 4 → ℂ`
(`waveform_tree.tex:75-124`). -/
def minkDotC (u v : Fin 4 → ℂ) : ℂ :=
  u 0 * v 0 - (u 1 * v 1 + u 2 * v 2 + u 3 * v 3)

theorem minkDotC_def (u v : Fin 4 → ℂ) :
    minkDotC u v = u 0 * v 0 - (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by
  unfold minkDotC; rfl

theorem minkDotC_comm (u v : Fin 4 → ℂ) : minkDotC u v = minkDotC v u := by
  unfold minkDotC
  ring

@[simp] theorem minkDotC_add_left (u v w : Fin 4 → ℂ) :
    minkDotC (u + v) w = minkDotC u w + minkDotC v w := by
  simp only [minkDotC_def, Pi.add_apply]; ring

@[simp] theorem minkDotC_add_right (u v w : Fin 4 → ℂ) :
    minkDotC u (v + w) = minkDotC u v + minkDotC u w := by
  simp only [minkDotC_def, Pi.add_apply]; ring

@[simp] theorem minkDotC_sub_left (u v w : Fin 4 → ℂ) :
    minkDotC (u - v) w = minkDotC u w - minkDotC v w := by
  simp only [minkDotC_def, Pi.sub_apply]; ring

@[simp] theorem minkDotC_sub_right (u v w : Fin 4 → ℂ) :
    minkDotC u (v - w) = minkDotC u v - minkDotC u w := by
  simp only [minkDotC_def, Pi.sub_apply]; ring

@[simp] theorem minkDotC_smul_left (c : ℂ) (u v : Fin 4 → ℂ) :
    minkDotC (c • u) v = c * minkDotC u v := by
  simp only [minkDotC_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem minkDotC_smul_right (c : ℂ) (u v : Fin 4 → ℂ) :
    minkDotC u (c • v) = c * minkDotC u v := by
  simp only [minkDotC_def, Pi.smul_apply, smul_eq_mul]; ring

@[simp] theorem minkDotC_neg_left (u v : Fin 4 → ℂ) :
    minkDotC (-u) v = -minkDotC u v := by
  simp only [minkDotC_def, Pi.neg_apply]; ring

@[simp] theorem minkDotC_neg_right (u v : Fin 4 → ℂ) :
    minkDotC u (-v) = -minkDotC u v := by
  simp only [minkDotC_def, Pi.neg_apply]; ring

/-- Linearized graviton field-strength contraction `u · F_k · v` where `F_k^{μν} = k^{[μ} ε_k^{ν]}`
(`waveform_tree.tex:82`). Using antisymmetrization `k^[μ ε^ν] = (k^μ ε^ν - k^ν ε^μ) / 2` gives
`(u·k)(ε·v) - (u·ε)(k·v)` (with normalization factor 1 vs 1/2 absorbed in overall amplitude). -/
def fieldStrengthContract (k epsV u v : Fin 4 → ℂ) : ℂ :=
  minkDotC u k * minkDotC epsV v - minkDotC u epsV * minkDotC k v

theorem fieldStrengthContract_def (k epsV u v : Fin 4 → ℂ) :
    fieldStrengthContract k epsV u v =
      minkDotC u k * minkDotC epsV v - minkDotC u epsV * minkDotC k v := by
  unfold fieldStrengthContract; rfl

theorem fieldStrengthContract_antisymm (k epsV u v : Fin 4 → ℂ) :
    fieldStrengthContract k epsV u v = -fieldStrengthContract k epsV v u := by
  unfold fieldStrengthContract
  rw [minkDotC_comm u k, minkDotC_comm epsV v, minkDotC_comm u epsV, minkDotC_comm k v]
  ring

/-- Classical tensor structure basis `T` (`eq:Tdef`, `waveform_tree.tex:75-80`). -/
def classicalTensorBasis (u₁ u₂ b k epsV : Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![ fieldStrengthContract k epsV u₁ u₂ ^ 2,
     fieldStrengthContract k epsV u₁ u₂ * fieldStrengthContract k epsV b u₁,
     fieldStrengthContract k epsV b u₁ ^ 2 ]

theorem classicalTensorBasis_def (u₁ u₂ b k epsV : Fin 4 → ℂ) :
    classicalTensorBasis u₁ u₂ b k epsV =
      ![ fieldStrengthContract k epsV u₁ u₂ ^ 2,
         fieldStrengthContract k epsV u₁ u₂ * fieldStrengthContract k epsV b u₁,
         fieldStrengthContract k epsV b u₁ ^ 2 ] := by
  unfold classicalTensorBasis; rfl

/-- Three-point classical amplitude (`eq:tree_classical_3pts`). -/
def classicalTree3Pt (kappa m : ℂ) (epsV u : Fin 4 → ℂ) : ℂ :=
  kappa * m ^ 2 * minkDotC epsV u ^ 2

/-- Classical gravitational Compton non-factorizable piece
(`eq:tree_classical_compton`, 2nd term). -/
noncomputable def classicalComptonNonFact (kappa m : ℂ) (k₁ eps₁ k₂ eps₂ u : Fin 4 → ℂ)
    (qSq : ℂ) : ℂ :=
  -kappa ^ 2 * m ^ 2 *
    (minkDotC u k₁ * (minkDotC eps₁ k₂ * minkDotC eps₂ u - minkDotC eps₁ eps₂ * minkDotC k₂ u) -
     minkDotC u eps₁ * (minkDotC k₁ k₂ * minkDotC eps₂ u - minkDotC k₁ eps₂ * minkDotC k₂ u)) ^ 2 /
    (minkDotC k₁ u ^ 2 * qSq)

/-- Symmetric-traceless de Donder graviton polarization sum contraction
`((A · B)^2 - (1 / (D_s - 2)) * A^2 * B^2)` (`waveform_tree.tex:128-129`). -/
noncomputable def deDonderGlue (D_s : ℂ) (A B : Fin 4 → ℂ) : ℂ :=
  minkDotC A B ^ 2 - (1 / (D_s - 2)) * minkDotC A A * minkDotC B B

/-- Vector factor `V` contracting the internal polarization `ε_q` in the leg-1 Compton block
`classicalComptonNonFact` on the `q₂² = 0` cut (`waveform_tree.tex:25`). -/
def comptonCutVec1 (u₁ k epsK q₁ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  minkDotC u₁ k • (minkDotC u₁ k • epsK - minkDotC u₁ epsK • k) -
    fieldStrengthContract k epsK q₁ u₁ • u₁

/-- Vector factor `W` contracting the internal polarization `ε_q` in the leg-2 Compton block
`classicalComptonNonFact` on the `q₁² = 0` cut (`waveform_tree.tex:28`). -/
def comptonCutVec2 (u₂ k epsK q₁ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  minkDotC u₂ k • (minkDotC u₂ k • epsK - minkDotC u₂ epsK • k) +
    fieldStrengthContract k epsK q₁ u₂ • u₂

/-- Ward identity and vector factorization of the leg-1 Compton / leg-2 3-point `q₂² = 0` cut
(`eq:cuts`, `eq:tree_classical_3pts`, `eq:tree_classical_compton`). -/
theorem classicalComptonNonFact_cut1_eq {kappa m₁ m₂ q₁Sq : ℂ} {u₁ u₂ q₁ q₂ k epsK epsQ : Fin 4 → ℂ}
    (hk_eq : k = q₁ + q₂) (hk_null : minkDotC k k = 0) (hke : minkDotC k epsK = 0)
    (hu₁q₁ : minkDotC u₁ q₁ = 0) :
    let V := comptonCutVec1 u₁ k epsK q₁
    minkDotC V q₂ = 0 ∧
      classicalComptonNonFact kappa m₁ k epsK (-q₂) epsQ u₁ q₁Sq *
          classicalTree3Pt kappa m₂ epsQ u₂ =
        -(m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * minkDotC u₁ k ^ 2)) *
          (minkDotC V epsQ ^ 2 * minkDotC u₂ epsQ ^ 2) := by
  intro V
  have hq2 : q₂ = k - q₁ := by rw [hk_eq]; ext i; simp
  have hV_q2 : minkDotC V q₂ = 0 := by
    dsimp only [V, comptonCutVec1]
    rw [hq2]
    simp only [fieldStrengthContract_def, minkDotC_sub_left, minkDotC_sub_right, minkDotC_smul_left,
      minkDotC_comm q₁ k, minkDotC_comm k u₁, minkDotC_comm epsK u₁, minkDotC_comm q₁ epsK,
      minkDotC_comm epsK k, hk_null, hke, hu₁q₁]
    ring
  have hnum : minkDotC u₁ k *
      (minkDotC epsK (-q₂) * minkDotC epsQ u₁ - minkDotC epsK epsQ * minkDotC (-q₂) u₁) -
      minkDotC u₁ epsK *
      (minkDotC k (-q₂) * minkDotC epsQ u₁ - minkDotC k epsQ * minkDotC (-q₂) u₁) =
      minkDotC V epsQ := by
    dsimp only [V, comptonCutVec1]
    rw [hq2]
    simp only [fieldStrengthContract_def, minkDotC_neg_left, minkDotC_neg_right, minkDotC_sub_left,
      minkDotC_sub_right, minkDotC_smul_left, minkDotC_comm q₁ k, minkDotC_comm k u₁,
      minkDotC_comm epsK u₁, minkDotC_comm q₁ epsK, minkDotC_comm epsK k, minkDotC_comm q₁ u₁,
      minkDotC_comm epsQ u₁, hk_null, hke, hu₁q₁]
    ring
  refine ⟨hV_q2, ?_⟩
  rw [classicalComptonNonFact, classicalTree3Pt, hnum, minkDotC_comm k u₁, minkDotC_comm epsQ u₂]
  ring

/-- Ward identity and vector factorization of the leg-1 3-point / leg-2 Compton `q₁² = 0` cut
(`eq:cuts`, `eq:tree_classical_3pts`, `eq:tree_classical_compton`). -/
theorem classicalComptonNonFact_cut2_eq {kappa m₁ m₂ q₂Sq : ℂ} {u₁ u₂ q₁ q₂ k epsK epsQ : Fin 4 → ℂ}
    (hk_eq : k = q₁ + q₂) (hk_null : minkDotC k k = 0) (hke : minkDotC k epsK = 0)
    (hu₂q₂ : minkDotC u₂ q₂ = 0) :
    let W := comptonCutVec2 u₂ k epsK q₁
    minkDotC W q₁ = 0 ∧
      classicalTree3Pt kappa m₁ epsQ u₁ *
          classicalComptonNonFact kappa m₂ k epsK (-q₁) epsQ u₂ q₂Sq =
        -(m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₂Sq * minkDotC u₂ k ^ 2)) *
          (minkDotC W epsQ ^ 2 * minkDotC u₁ epsQ ^ 2) := by
  intro W
  have hq1 : q₁ = k - q₂ := by rw [hk_eq]; ext i; simp
  have hW_q1 : minkDotC W q₁ = 0 := by
    dsimp only [W, comptonCutVec2]
    rw [hq1]
    simp only [fieldStrengthContract_def, minkDotC_add_left, minkDotC_sub_left, minkDotC_sub_right,
      minkDotC_smul_left, minkDotC_comm k u₂, minkDotC_comm epsK u₂, minkDotC_comm epsK k,
      minkDotC_comm q₂ k, minkDotC_comm q₂ epsK, hk_null, hke, hu₂q₂]
    ring
  have hnum : minkDotC u₂ k *
      (minkDotC epsK (-q₁) * minkDotC epsQ u₂ - minkDotC epsK epsQ * minkDotC (-q₁) u₂) -
      minkDotC u₂ epsK *
      (minkDotC k (-q₁) * minkDotC epsQ u₂ - minkDotC k epsQ * minkDotC (-q₁) u₂) =
      minkDotC W epsQ := by
    dsimp only [W, comptonCutVec2]
    rw [hq1]
    simp only [fieldStrengthContract_def, minkDotC_neg_left, minkDotC_neg_right, minkDotC_add_left,
      minkDotC_sub_left, minkDotC_sub_right, minkDotC_smul_left, minkDotC_comm k u₂,
      minkDotC_comm epsK u₂, minkDotC_comm q₂ u₂, minkDotC_comm epsK k, minkDotC_comm q₂ k,
      minkDotC_comm q₂ epsK, minkDotC_comm epsQ u₂, hk_null, hke, hu₂q₂]
    ring
  refine ⟨hW_q1, ?_⟩
  rw [classicalComptonNonFact, classicalTree3Pt, hnum, minkDotC_comm k u₂, minkDotC_comm epsQ u₁]
  ring

/-- Polynomial numerator `[...]` of the classical tree-level five-point amplitude integrand
(`eq:tree_integrand_complete`, `waveform_tree.tex:116-124`), repairing both `y ↦ γ` and the missing
factor of `γ` on `q₂Sq` inside the second term (`L120`). -/
noncomputable def treeFivePtNumer (D_s : ℂ) (u₁ u₂ q₁ k epsK : Fin 4 → ℂ)
    (q₂Sq w₁ w₂ γ : ℂ) : ℂ :=
  let fu₁ := fieldStrengthContract k epsK q₁ u₁
  let fu₂ := fieldStrengthContract k epsK u₁ u₂
  let tr := 1 / (D_s - 2)
  fu₁ ^ 2 * (γ ^ 2 - tr)
    + (fu₁ * fu₂ / w₂) * (-γ * (q₂Sq * γ + 2 * w₁ * w₂) + q₂Sq * tr)
    + (fu₂ ^ 2 / (4 * w₂ ^ 2)) * ((q₂Sq * γ + 2 * w₁ * w₂) ^ 2 - q₂Sq ^ 2 * tr)

/-- Complete classical tree-level five-point amplitude integrand (`eq:tree_integrand_complete`,
`waveform_tree.tex:113-124`), repairing `y ↦ γ` (`L117, L120, L123`) and `-γ (q₂² γ + 2 w₁ w₂)`
(`L120`). -/
noncomputable def treeFivePtAmplitude (kappa m₁ m₂ D_s : ℂ) (u₁ u₂ q₁ k epsK : Fin 4 → ℂ)
    (q₁Sq q₂Sq w₁ w₂ γ : ℂ) : ℂ :=
  (m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * q₂Sq * w₁ ^ 2)) *
    treeFivePtNumer D_s u₁ u₂ q₁ k epsK q₂Sq w₁ w₂ γ

/-- Verbatim printed formula at `eq:tree_integrand_complete` (`waveform_tree.tex:113-124`), with
unpaired symbol `y` and `-y (q₂² + 2 w₁ w₂)` at `L120`. -/
noncomputable def treeFivePtAmplitudePrinted (kappa m₁ m₂ D_s : ℂ)
    (u₁ u₂ q₁ k epsK : Fin 4 → ℂ) (q₁Sq q₂Sq w₁ w₂ y : ℂ) : ℂ :=
  let fu₁ := fieldStrengthContract k epsK q₁ u₁
  let fu₂ := fieldStrengthContract k epsK u₁ u₂
  let tr := 1 / (D_s - 2)
  (m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * q₂Sq * w₁ ^ 2)) *
    ( fu₁ ^ 2 * (y ^ 2 - tr)
    + (fu₁ * fu₂ / w₂) * (-y * (q₂Sq + 2 * w₁ * w₂) + q₂Sq * tr)
    + (fu₂ ^ 2 / (4 * w₂ ^ 2)) * ((q₂Sq * y + 2 * w₁ * w₂) ^ 2 - q₂Sq ^ 2 * tr) )

/-- Generalized-unitarity `q₂² = 0` cut matching (`eq:cuts` -> `eq:tree_integrand_complete`): the
de Donder polarization sum of `comptonCutVec1` and `u₂` equals `treeFivePtNumer` at `q₂Sq = 0` and
gives the exact `q₂² = 0` pole residue of `treeFivePtAmplitude`. -/
theorem treeFivePtAmplitude_q2_cut_eq {kappa m₁ m₂ D_s q₁Sq w₁ w₂ γ : ℂ}
    {u₁ u₂ q₁ k epsK : Fin 4 → ℂ}
    (hu₁ : minkDotC u₁ u₁ = 1) (hu₂ : minkDotC u₂ u₂ = 1)
    (hk_null : minkDotC k k = 0) (hke : minkDotC k epsK = 0) (heps : minkDotC epsK epsK = 0)
    (hgam : γ = minkDotC u₁ u₂) (hw₁ : w₁ = minkDotC u₁ k)
    (hq₁Sq : q₁Sq ≠ 0) (hw₁_ne : w₁ ≠ 0) (hw₂_ne : w₂ ≠ 0) :
    deDonderGlue D_s (comptonCutVec1 u₁ k epsK q₁) u₂ =
        treeFivePtNumer D_s u₁ u₂ q₁ k epsK 0 w₁ w₂ γ ∧
      Tendsto (fun q₂Sq : ℂ ↦
          q₂Sq * treeFivePtAmplitude kappa m₁ m₂ D_s u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ)
        (𝓝[≠] 0)
        (𝓝 ((m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * w₁ ^ 2)) *
          deDonderGlue D_s (comptonCutVec1 u₁ k epsK q₁) u₂)) := by
  have hnum : deDonderGlue D_s (comptonCutVec1 u₁ k epsK q₁) u₂ =
      treeFivePtNumer D_s u₁ u₂ q₁ k epsK 0 w₁ w₂ γ := by
    rw [deDonderGlue, comptonCutVec1, treeFivePtNumer]
    simp only [fieldStrengthContract_def, minkDotC_sub_left, minkDotC_sub_right, minkDotC_smul_left,
      minkDotC_smul_right, minkDotC_comm epsK k, minkDotC_comm k u₁, minkDotC_comm epsK u₁, hu₁,
      hu₂, hk_null, hke, heps, hgam, hw₁]
    field_simp [hw₂_ne]
    ring
  refine ⟨hnum, ?_⟩
  have hcongr : ∀ᶠ q₂Sq in 𝓝[≠] (0 : ℂ),
      q₂Sq * treeFivePtAmplitude kappa m₁ m₂ D_s u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ =
        (m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * w₁ ^ 2)) *
          treeFivePtNumer D_s u₁ u₂ q₁ k epsK q₂Sq w₁ w₂ γ := by
    filter_upwards [self_mem_nhdsWithin] with q₂Sq (hq2 : q₂Sq ≠ 0)
    rw [treeFivePtAmplitude]
    field_simp [hq₁Sq, hq2, hw₁_ne]
  have hcont : Continuous fun q₂Sq : ℂ ↦ (m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₁Sq * w₁ ^ 2)) *
      treeFivePtNumer D_s u₁ u₂ q₁ k epsK q₂Sq w₁ w₂ γ := by
    unfold treeFivePtNumer; fun_prop
  rw [hnum]
  exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (hcongr.mono fun _ h ↦ h.symm)

/-- Generalized-unitarity `q₁² = 0` cut matching (`eq:cuts` -> `eq:tree_integrand_complete`): using
the Plücker relation `w₁ (q₁ · F_k · u₂) = w₂ (q₁ · F_k · u₁) - (q₂² / 2) (u₁ · F_k · u₂)`, the
de Donder gluing of `comptonCutVec2` and `u₁` matches the `q₁² = 0` residue of
`treeFivePtAmplitude`. -/
theorem treeFivePtAmplitude_q1_cut_eq {kappa m₁ m₂ D_s q₂Sq w₁ w₂ γ : ℂ}
    {u₁ u₂ q₁ q₂ k epsK : Fin 4 → ℂ}
    (hu₁ : minkDotC u₁ u₁ = 1) (hu₂ : minkDotC u₂ u₂ = 1)
    (hk_eq : k = q₁ + q₂) (hk_null : minkDotC k k = 0)
    (hke : minkDotC k epsK = 0) (heps : minkDotC epsK epsK = 0)
    (hq₁_null : minkDotC q₁ q₁ = 0) (hq₂_eq : q₂Sq = minkDotC q₂ q₂)
    (hgam : γ = minkDotC u₁ u₂) (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k)
    (hq₂Sq : q₂Sq ≠ 0) (hw₁_ne : w₁ ≠ 0) (hw₂_ne : w₂ ≠ 0) :
    (w₁ / w₂) ^ 2 * deDonderGlue D_s (comptonCutVec2 u₂ k epsK q₁) u₁ =
        treeFivePtNumer D_s u₁ u₂ q₁ k epsK q₂Sq w₁ w₂ γ ∧
      Tendsto (fun q₁Sq : ℂ ↦
          q₁Sq * treeFivePtAmplitude kappa m₁ m₂ D_s u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ)
        (𝓝[≠] 0)
        (𝓝 ((m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₂Sq * w₂ ^ 2)) *
          deDonderGlue D_s (comptonCutVec2 u₂ k epsK q₁) u₁)) := by
  have hkq1 : minkDotC q₁ k = -q₂Sq / 2 := by
    have hq2 : q₂ = k - q₁ := by rw [hk_eq]; ext i; simp
    have hk_sub := hq₂_eq
    rw [hq2, minkDotC_sub_left, minkDotC_sub_right, minkDotC_sub_right, hk_null, hq₁_null,
      minkDotC_comm k q₁] at hk_sub
    linear_combination hk_sub / 2
  have hplucker : w₁ * fieldStrengthContract k epsK q₁ u₂ =
      w₂ * fieldStrengthContract k epsK q₁ u₁ -
        (q₂Sq / 2) * fieldStrengthContract k epsK u₁ u₂ := by
    rw [fieldStrengthContract_def, fieldStrengthContract_def, fieldStrengthContract_def,
      hkq1, minkDotC_comm k u₂, minkDotC_comm k u₁, minkDotC_comm u₁ epsK, ← hw₁, ← hw₂]
    ring
  have hW_u1 : minkDotC (comptonCutVec2 u₂ k epsK q₁) u₁ =
      γ * fieldStrengthContract k epsK q₁ u₂ - w₂ * fieldStrengthContract k epsK u₁ u₂ := by
    rw [comptonCutVec2]
    simp only [fieldStrengthContract_def, minkDotC_add_left, minkDotC_smul_left, minkDotC_sub_left,
      minkDotC_comm u₂ u₁, minkDotC_comm k u₁, minkDotC_comm k u₂, minkDotC_comm u₁ epsK,
      minkDotC_comm epsK u₂, ← hgam, ← hw₂]
    ring
  have hW_sq : minkDotC (comptonCutVec2 u₂ k epsK q₁) (comptonCutVec2 u₂ k epsK q₁) =
      fieldStrengthContract k epsK q₁ u₂ ^ 2 := by
    rw [comptonCutVec2]
    simp only [minkDotC_add_left, minkDotC_add_right, minkDotC_sub_left, minkDotC_sub_right,
      minkDotC_smul_left, minkDotC_smul_right, minkDotC_comm u₂ epsK, minkDotC_comm u₂ k,
      minkDotC_comm epsK k, hu₂, hk_null, hke, heps]
    ring
  have hnum : (w₁ / w₂) ^ 2 * deDonderGlue D_s (comptonCutVec2 u₂ k epsK q₁) u₁ =
      treeFivePtNumer D_s u₁ u₂ q₁ k epsK q₂Sq w₁ w₂ γ := by
    rw [deDonderGlue, hW_u1, hW_sq, hu₁, mul_one]
    have hf12 : fieldStrengthContract k epsK q₁ u₂ =
        (w₂ * fieldStrengthContract k epsK q₁ u₁ -
          (q₂Sq / 2) * fieldStrengthContract k epsK u₁ u₂) / w₁ :=
      (eq_div_iff hw₁_ne).mpr (by rw [mul_comm]; exact hplucker)
    rw [hf12, treeFivePtNumer]
    field_simp [hw₁_ne, hw₂_ne]
    ring
  refine ⟨hnum, ?_⟩
  have hcongr2 : ∀ᶠ q₁Sq in 𝓝[≠] (0 : ℂ),
      q₁Sq * treeFivePtAmplitude kappa m₁ m₂ D_s u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ =
        (m₁ ^ 2 * m₂ ^ 2 * kappa ^ 3 / (q₂Sq * w₂ ^ 2)) *
          deDonderGlue D_s (comptonCutVec2 u₂ k epsK q₁) u₁ := by
    filter_upwards [self_mem_nhdsWithin] with q₁Sq (hq1 : q₁Sq ≠ 0)
    rw [treeFivePtAmplitude, ← hnum]
    field_simp [hq1, hq₂Sq, hw₁_ne, hw₂_ne]
  exact tendsto_const_nhds.congr' (hcongr2.mono fun _ h ↦ h.symm)

/-- On-shell `q₁² = 0` erratum verification for `eq:tree_integrand_complete`
(`waveform_tree.tex:117, 120, 123`, Case 1): on genuine on-shell unitarity-cut kinematics
(`u₁² = u₂² = 1`, `k² = k·ε_k = ε_k² = 0`, `q₁² = 0`, `u₁·q₁ = u₂·q₂ = 0`, `γ = 5/4`),
`treeFivePtAmplitude` matches the unitarity cut residue, whereas the verbatim printed expression
`treeFivePtAmplitudePrinted` violates the `q₁² = 0` cut both for a distinct symbol `y = 2` and even
at `y = γ = 5/4` because `L120` dropped the factor `y` multiplying `q₂²`. -/
theorem treeFivePtAmplitude_y_erratum_counterexample :
    let u₁ : Fin 4 → ℂ := ![1, 0, 0, 0]
    let u₂ : Fin 4 → ℂ := ![5 / 4, 3 / 4, 0, 0]
    let k : Fin 4 → ℂ := ![1, 0, 3 / 5, 4 / 5]
    let q₁ : Fin 4 → ℂ := ![0, -5 / 3, 0, 5 / 3 * Complex.I]
    let q₂ : Fin 4 → ℂ := k - q₁
    let epsK : Fin 4 → ℂ := ![0, 1, 4 / 5 * Complex.I, -3 / 5 * Complex.I]
    let q₂Sq := minkDotC q₂ q₂
    let w₁ := minkDotC u₁ k
    let w₂ := minkDotC u₂ k
    let γ := minkDotC u₁ u₂
    minkDotC u₁ u₁ = 1 ∧ minkDotC u₂ u₂ = 1 ∧ minkDotC k k = 0 ∧
      minkDotC k epsK = 0 ∧ minkDotC epsK epsK = 0 ∧ minkDotC q₁ q₁ = 0 ∧
      minkDotC u₁ q₁ = 0 ∧ minkDotC u₂ q₂ = 0 ∧ γ = 5 / 4 ∧ q₂Sq = 8 / 3 * Complex.I ∧
      Tendsto (fun q₁Sq : ℂ ↦
          q₁Sq * treeFivePtAmplitude 1 1 1 4 u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ)
        (𝓝[≠] 0)
        (𝓝 ((1 / (q₂Sq * w₂ ^ 2)) * deDonderGlue 4 (comptonCutVec2 u₂ k epsK q₁) u₁)) ∧
      (∀ q₁Sq ≠ 0,
        q₁Sq * treeFivePtAmplitudePrinted 1 1 1 4 u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ 2 ≠
          (1 / (q₂Sq * w₂ ^ 2)) * deDonderGlue 4 (comptonCutVec2 u₂ k epsK q₁) u₁) ∧
      (∀ q₁Sq ≠ 0,
        q₁Sq * treeFivePtAmplitudePrinted 1 1 1 4 u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ ≠
          (1 / (q₂Sq * w₂ ^ 2)) * deDonderGlue 4 (comptonCutVec2 u₂ k epsK q₁) u₁) := by
  intro u₁ u₂ k q₁ q₂ epsK q₂Sq w₁ w₂ γ
  have hu₁ : minkDotC u₁ u₁ = 1 := by simp [u₁, minkDotC]
  have hu₂ : minkDotC u₂ u₂ = 1 := by simp [u₂, minkDotC]; norm_num
  have hk0 : minkDotC k k = 0 := by simp [k, minkDotC]; norm_num
  have hke : minkDotC k epsK = 0 := by simp [k, epsK, minkDotC]; ring
  have heps : minkDotC epsK epsK = 0 := by
    simp [epsK, minkDotC]; ring_nf; simp [Complex.I_sq]
  have hq₁0 : minkDotC q₁ q₁ = 0 := by
    simp [q₁, minkDotC]; ring_nf; simp [Complex.I_sq]
  have hu₁q₁ : minkDotC u₁ q₁ = 0 := by simp [u₁, q₁, minkDotC]
  have hu₂q₂ : minkDotC u₂ q₂ = 0 := by simp [u₂, k, q₁, q₂, minkDotC]; norm_num
  have hgam : γ = 5 / 4 := by simp [γ, u₁, u₂, minkDotC]
  have hq₂Sq : q₂Sq = 8 / 3 * Complex.I := by
    simp [q₂Sq, q₂, k, q₁, minkDotC]; ring_nf; simp [Complex.I_sq]
  have hw₁ : w₁ = 1 := by simp [w₁, u₁, k, minkDotC]
  have hw₂ : w₂ = 5 / 4 := by simp [w₂, u₂, k, minkDotC]
  have hcut := (treeFivePtAmplitude_q1_cut_eq (kappa := 1) (m₁ := 1) (m₂ := 1) (D_s := 4)
    (q₂Sq := q₂Sq) (w₁ := w₁) (w₂ := w₂) (γ := γ) hu₁ hu₂
    (by ext i; fin_cases i <;> simp [k, q₁, q₂]) hk0 hke heps hq₁0 rfl rfl rfl rfl
    (by rw [hq₂Sq]; simp [Complex.I_ne_zero]) (by rw [hw₁]; exact one_ne_zero)
    (by rw [hw₂]; norm_num)).2
  simp only [one_pow, mul_one] at hcut
  have hglue : (1 / (q₂Sq * w₂ ^ 2)) * deDonderGlue 4 (comptonCutVec2 u₂ k epsK q₁) u₁ =
      (11 : ℂ) / 80 + 3223 / 9600 * Complex.I := by
    rw [hq₂Sq, hw₂]
    apply Complex.ext
    · simp [deDonderGlue, comptonCutVec2, fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC,
        sq]
      norm_num
    · simp [deDonderGlue, comptonCutVec2, fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC,
        sq]
      norm_num
  have hq1_cancel (q₁Sq : ℂ) (hq₁Sq : q₁Sq ≠ 0) (X : ℂ) :
      q₁Sq * (((1 : ℂ) ^ 2 * 1 ^ 2 * 1 ^ 3 / (q₁Sq * q₂Sq * w₁ ^ 2)) * X) =
        (1 / (q₂Sq * w₁ ^ 2)) * X := by
    have hq2_ne : q₂Sq ≠ 0 := by rw [hq₂Sq]; simp [Complex.I_ne_zero]
    have hw1_ne : w₁ ≠ 0 := by rw [hw₁]; exact one_ne_zero
    field_simp [hq₁Sq, hq2_ne, hw1_ne]
  refine ⟨hu₁, hu₂, hk0, hke, heps, hq₁0, hu₁q₁, hu₂q₂, hgam, hq₂Sq, hcut, ?_, ?_⟩
  · intro q₁Sq hq₁Sq heq
    rw [hglue] at heq
    have hval : q₁Sq *
        treeFivePtAmplitudePrinted 1 1 1 4 u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ 2 =
        (3 : ℂ) / 10 + 7639 / 9600 * Complex.I := by
      rw [treeFivePtAmplitudePrinted, hq1_cancel q₁Sq hq₁Sq, hq₂Sq, hw₁, hw₂]
      apply Complex.ext
      · simp [fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC, sq,
          Complex.div_re, Complex.div_im, Complex.normSq_apply]
        norm_num
      · simp [fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC, sq,
          Complex.div_re, Complex.div_im, Complex.normSq_apply]
        norm_num
    rw [hval] at heq
    have hre := congrArg Complex.re heq
    norm_num at hre
  · intro q₁Sq hq₁Sq heq
    rw [hglue] at heq
    have hval : q₁Sq *
        treeFivePtAmplitudePrinted 1 1 1 4 u₁ u₂ q₁ k epsK q₁Sq q₂Sq w₁ w₂ γ =
        (21 : ℂ) / 80 + 3223 / 9600 * Complex.I := by
      rw [treeFivePtAmplitudePrinted, hq1_cancel q₁Sq hq₁Sq, hq₂Sq, hw₁, hw₂, hgam]
      apply Complex.ext
      · simp [fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC, sq,
          Complex.div_re, Complex.div_im, Complex.normSq_apply]
        norm_num
      · simp [fieldStrengthContract, u₁, u₂, q₁, k, epsK, minkDotC, sq,
          Complex.div_re, Complex.div_im, Complex.normSq_apply]
        norm_num
    rw [hval] at heq
    have hre := congrArg Complex.re heq
    norm_num at hre

/-! ## Section 3.1–3.2: Longitudinal Gram Reduction and Total-Derivative IBP Vanishing -/

section LongitudinalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minkowski-orthonormal longitudinal basis `{e₀, e₁}` of `span {u₁, u₂}`
(`waveform_tree.tex:168`): `e₀ = u₁` (timelike unit) and `e₁ = (u₂ - γ u₁) / √(γ² - 1)`
(spacelike unit orthogonal to `u₁`). -/
noncomputable def longOrthoE₀ (u₁ : ℝ × E) : ℝ × E := u₁

/-- Second Minkowski-orthonormal longitudinal basis vector `e₁ = (u₂ - γ u₁) / √(γ² - 1)`
(`waveform_tree.tex:168`), spacelike unit orthogonal to `u₁`. -/
noncomputable def longOrthoE₁ (u₁ u₂ : ℝ × E) : ℝ × E :=
  (Real.sqrt (minkDot u₁ u₂ ^ 2 - 1))⁻¹ • (u₂ - minkDot u₁ u₂ • u₁)

theorem longOrtho_orthonormal {u₁ u₂ : ℝ × E} (hu₁ : TauCeti.minkowskiNormSq u₁ = 1)
    (hu₂ : TauCeti.minkowskiNormSq u₂ = 1) (hgam : 1 < minkDot u₁ u₂) :
    TauCeti.minkowskiNormSq (longOrthoE₀ u₁) = 1 ∧
    TauCeti.minkowskiNormSq (longOrthoE₁ u₁ u₂) = -1 ∧
    minkDot (longOrthoE₀ u₁) (longOrthoE₁ u₁ u₂) = 0 := by
  have hgp : 0 < minkDot u₁ u₂ ^ 2 - 1 := by nlinarith
  have hsq : Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) ^ 2 = minkDot u₁ u₂ ^ 2 - 1 :=
    Real.sq_sqrt hgp.le
  have hne : minkDot u₁ u₂ ^ 2 - 1 ≠ 0 := ne_of_gt hgp
  refine ⟨hu₁, ?_, ?_⟩
  · rw [longOrthoE₁, TauCeti.minkowskiNormSq_smul, inv_pow, hsq, ← minkDot_self_eq_minkowskiNormSq]
    simp only [minkDot_sub_left, minkDot_sub_right, minkDot_smul_left, minkDot_smul_right]
    simp only [minkDot_comm u₂ u₁, minkDot_self_eq_minkowskiNormSq, hu₁, hu₂]
    field_simp [hne]
    ring
  · rw [longOrthoE₀, longOrthoE₁]
    simp only [minkDot_smul_right, minkDot_sub_right, minkDot_self_eq_minkowskiNormSq, hu₁]
    ring

/-- Longitudinal delta constraint solution (`waveform_tree.tex:171-186`): in the orthonormal basis
`(y₀, y₁)`, `u₁ · (y₀ e₀ + y₁ e₁) = 0` and `u₂ · (y₀ e₀ + y₁ e₁ - k) = 0` uniquely fix
`y₀ = 0` and `y₁ = -w₂ / √(γ² - 1)`, with Jacobian `√(γ² - 1)` and propagator shifts
`q_∥² = -(w₂ / √(γ² - 1))²` and `(q_∥ - k_∥)² = -(w₁ / √(γ² - 1))²`. -/
theorem longitudinal_delta_reduction {u₁ u₂ k : ℝ × E}
    (hu₁ : TauCeti.minkowskiNormSq u₁ = 1) (hu₂ : TauCeti.minkowskiNormSq u₂ = 1)
    (hgam : 1 < minkDot u₁ u₂) (y₀ y₁ : ℝ)
    (hq₁ : minkDot u₁ (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂) = 0)
    (hq₂ : minkDot u₂ (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂ - k) = 0) :
    let γ := minkDot u₁ u₂
    let s := Real.sqrt (γ ^ 2 - 1)
    let w₁ := minkDot u₁ k
    let w₂ := minkDot u₂ k
    y₀ = 0 ∧ y₁ = -w₂ / s ∧
    TauCeti.minkowskiNormSq (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂) = -(w₂ / s) ^ 2 ∧
    TauCeti.minkowskiNormSq
        (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂ - longitudinalPart u₁ u₂ k) =
      -(w₁ / s) ^ 2 := by
  intro γ s w₁ w₂
  have hgp : 0 < γ ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hgp
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsq : s ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hgp.le
  obtain ⟨_, he1, he01⟩ := longOrtho_orthonormal hu₁ hu₂ hgam
  have hy0 : y₀ = 0 := by
    have hu1_e0 : minkDot u₁ (longOrthoE₀ u₁) = 1 := by
      rw [longOrthoE₀, minkDot_self_eq_minkowskiNormSq, hu₁]
    have hu1_e1 : minkDot u₁ (longOrthoE₁ u₁ u₂) = 0 := he01
    rw [minkDot_add_right, minkDot_smul_right, minkDot_smul_right, hu1_e0, hu1_e1] at hq₁
    linarith
  have hu2_e1 : minkDot u₂ (longOrthoE₁ u₁ u₂) = -s := by
    rw [longOrthoE₁]
    simp only [minkDot_smul_right, minkDot_sub_right, minkDot_self_eq_minkowskiNormSq, hu₂,
      minkDot_comm u₂ u₁]
    change s⁻¹ * (1 - γ * γ) = -s
    have h1g : 1 - γ * γ = -(s ^ 2) := by rw [hsq]; ring
    rw [h1g]
    field_simp [hs_ne]
  have hy1 : y₁ = -w₂ / s := by
    rw [hy0, zero_smul, zero_add, minkDot_sub_right, minkDot_smul_right, hu2_e1] at hq₂
    change y₁ * (-s) - w₂ = 0 at hq₂
    field_simp [hs_ne]
    linarith
  have hqpar : TauCeti.minkowskiNormSq (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂) =
      -(w₂ / s) ^ 2 := by
    rw [hy0, zero_smul, zero_add, TauCeti.minkowskiNormSq_smul, he1, hy1]
    ring
  have hq_sub_k : TauCeti.minkowskiNormSq
      (y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂ - longitudinalPart u₁ u₂ k) =
      -(w₁ / s) ^ 2 := by
    have hk_e : longitudinalPart u₁ u₂ k =
        w₁ • longOrthoE₀ u₁ + ((γ * w₁ - w₂) / s) • longOrthoE₁ u₁ u₂ := by
      rw [longitudinalPart_def, longCoeff₁, longCoeff₂, longOrthoE₀, longOrthoE₁]
      change ((w₁ - γ * w₂) / (1 - γ ^ 2)) • u₁ + ((w₂ - γ * w₁) / (1 - γ ^ 2)) • u₂ =
        w₁ • u₁ + ((γ * w₁ - w₂) / s) • (s⁻¹ • (u₂ - γ • u₁))
      have hc1 : (w₁ - γ * w₂) / (1 - γ ^ 2) =
          w₁ - ((γ * w₁ - w₂) / s) * (s⁻¹ * γ) := by
        have hden : 1 - γ ^ 2 = -(s ^ 2) := by rw [hsq]; ring
        rw [hden]
        field_simp [hs_ne]
        rw [hsq]
        ring
      have hc2 : (w₂ - γ * w₁) / (1 - γ ^ 2) = ((γ * w₁ - w₂) / s) * s⁻¹ := by
        have hden : 1 - γ ^ 2 = -(s ^ 2) := by rw [hsq]; ring
        rw [hden]
        field_simp [hs_ne]
        ring
      rw [hc1, hc2]
      module
    have h1 : y₀ • longOrthoE₀ u₁ + y₁ • longOrthoE₁ u₁ u₂ - longitudinalPart u₁ u₂ k =
        (-w₁) • longOrthoE₀ u₁ + (-(γ * w₁ / s)) • longOrthoE₁ u₁ u₂ := by
      have hsc : (-w₂ / s) - (γ * w₁ - w₂) / s = -(γ * w₁ / s) := by
        field_simp [hs_ne]
        ring
      rw [hy0, zero_smul, zero_add, hy1, hk_e, ← hsc]
      module
    rw [h1, ← minkDot_self_eq_minkowskiNormSq]
    simp only [minkDot_add_left, minkDot_add_right, minkDot_smul_left, minkDot_smul_right]
    rw [minkDot_comm (longOrthoE₁ u₁ u₂) (longOrthoE₀ u₁), he01]
    rw [minkDot_self_eq_minkowskiNormSq, minkDot_self_eq_minkowskiNormSq, longOrthoE₀, hu₁, he1]
    have hsq' : γ ^ 2 - 1 = s ^ 2 := hsq.symm
    field_simp [hs_ne]
    nlinarith [hsq']
  exact ⟨hy0, hy1, hqpar, hq_sub_k⟩

/-- The Gram Jacobian matrix mapping orthonormal `(y₀, y₁)` to `(u₁ · q_∥, u₂ · q_∥)` has
determinant `-√(γ² - 1)`, explaining the `1 / √(γ² - 1)` prefactor in `eq:newFam`. -/
theorem longitudinal_gram_jacobian {u₁ u₂ : ℝ × E} (hu₁ : TauCeti.minkowskiNormSq u₁ = 1)
    (hu₂ : TauCeti.minkowskiNormSq u₂ = 1) (hgam : 1 < minkDot u₁ u₂) :
    Matrix.det !![minkDot u₁ (longOrthoE₀ u₁), minkDot u₁ (longOrthoE₁ u₁ u₂);
                  minkDot u₂ (longOrthoE₀ u₁), minkDot u₂ (longOrthoE₁ u₁ u₂)] =
      -Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) := by
  have hgp : 0 < minkDot u₁ u₂ ^ 2 - 1 := by nlinarith
  have hs_ne : Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hgp)
  have hsq : Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) ^ 2 = minkDot u₁ u₂ ^ 2 - 1 :=
    Real.sq_sqrt hgp.le
  obtain ⟨_, _, he01⟩ := longOrtho_orthonormal hu₁ hu₂ hgam
  have h10 : minkDot u₁ (longOrthoE₀ u₁) = 1 := by
    rw [longOrthoE₀, minkDot_self_eq_minkowskiNormSq, hu₁]
  have h11 : minkDot u₁ (longOrthoE₁ u₁ u₂) = 0 := he01
  have h21 : minkDot u₂ (longOrthoE₁ u₁ u₂) = -Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) := by
    rw [longOrthoE₁]
    simp only [minkDot_smul_right, minkDot_sub_right, minkDot_self_eq_minkowskiNormSq, hu₂,
      minkDot_comm u₂ u₁]
    have h1g : 1 - minkDot u₁ u₂ * minkDot u₁ u₂ =
        -(Real.sqrt (minkDot u₁ u₂ ^ 2 - 1) ^ 2) := by rw [hsq]; ring
    rw [h1g]
    field_simp [hs_ne]
  rw [Matrix.det_fin_two, h10, h11, h21]
  simp

end LongitudinalBasis

/-- General IBP vanishing principle (`waveform_tree.tex:222-232`): the directional derivative along
`v` of a differentiable integrable function on `EuclideanSpace ℝ (Fin d)` whose directional
derivative is also integrable integrates to zero. -/
theorem transverse_ibp_zero {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℂ)
    (hF_diff : Differentiable ℝ F) (hF_int : Integrable F)
    (v : EuclideanSpace ℝ (Fin d)) (hv_int : Integrable (fun q ↦ fderiv ℝ F q v)) :
    ∫ q : EuclideanSpace ℝ (Fin d), fderiv ℝ F q v = 0 := by
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := F) (g := fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) (v := v)
    (by simpa using hv_int)
    (by simp)
    (by simpa using hF_int)
    (fun x _ ↦ hF_diff x)
    (fun x _ ↦ differentiableAt_const 1)
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) x v = 0 := fun x ↦ by simp
  simp_rw [hzero, mul_zero, integral_zero, mul_one] at hibp
  exact neg_eq_zero.mp hibp.symm

end Kinematics

end

end Papers.arxiv_2510_26874
