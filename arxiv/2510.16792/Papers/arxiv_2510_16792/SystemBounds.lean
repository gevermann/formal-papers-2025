module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2510_16792.SystemModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Measure.Count

/-!
# Section II Analytical Bounds, Probabilistic MSE Derivation, and Extended Gram Matrix Criterion

Analytical supplements to `Papers.arxiv_2510_16792.SystemModel` for Section II of Zhi Gu and
Wai Ho Mow, *Non-Orthogonal Pilot Sequence Design for Multi-Cells Interference Networks*
(`arXiv:2510.16792v1`), proved under standard Lean axioms.

## Main declarations

- `frobNormSq_eq_frobenius_norm_sq`: identifies `frobNormSq M` with `‖M‖ ^ 2` under
  `Matrix.Norms.Frobenius`.
- `IsSecondOrderChannelNoiseModel`, `lsMSE_eq_integral_error_sq`,
  `lsMSE_statistical_model_nonvacuous`: Bochner-integral derivation of Eq. (5) and finite
  probability space witnessing joint non-vacuity.
- `twoCellExtendedWelchBound_le_etsc`: two-cell extended Welch bound (Eq. (19)) for
  $0 < K \le \tau$ and $0 \le \beta \le 1$.
- `extendedGramMatrix_posSemidef_of_sqrt_posSemidef`,
  `extendedGramMatrix_not_posSemidef_counterexample`: PSD criterion for $\mathbf{G_B}$ and
  counterexample on $\mathbf{B}_2$.

## Source correspondence

- Section II notation (`Manuscript_v6.tex`, L145–157): `frobNormSq_eq_frobenius_norm_sq`.
- Section II-B, Eq. (5) (`\label{equation_MSEjk}`, L210–219): `IsSecondOrderChannelNoiseModel`,
  `lsMSE_eq_integral_error_sq`, `lsMSE_statistical_model_nonvacuous`.
- Section II-B, Eq. (10) (`\label{equation_GB}`, L229–240):
  `extendedGramMatrix_posSemidef_of_sqrt_posSemidef`,
  `extendedGramMatrix_not_posSemidef_counterexample`.
- Section II-C, Eq. (19) (L307–317): `twoCellExtendedWelchBound_le_etsc`.

## Formalization notes

- Section II-B (`Manuscript_v6.tex`, L229–240) claims $\mathbf{G_B}$ is PSD for every interference
  matrix $\mathbf{B}$. This holds when $[\sqrt{\beta_{i,j}}]$ is PSD
  (`extendedGramMatrix_posSemidef_of_sqrt_posSemidef`), but fails on the Section V-B matrix
  $\mathbf{B}_2$ (`extendedGramMatrix_not_posSemidef_counterexample`).
-/

public section

namespace Papers.arxiv_2510_16792

open Complex MeasureTheory
open scoped BigOperators Matrix ComplexOrder ENNReal

/-! ### Section 1: Canonical Frobenius Norm Bridge -/

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm `frobNormSq` coincides with `‖M‖ ^ 2` under Mathlib's canonical
Frobenius matrix norm `Matrix.Norms.Frobenius`. -/
theorem frobNormSq_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    frobNormSq M = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, frobNormSq_def]
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrpow : (∑ i : m, ∑ j : n, ‖M i j‖ ^ (2 : ℝ)) = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Real.rpow_two _
  rw [hrpow, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]; norm_num

/-! ### Section 2: Probabilistic Expectation Derivation of Least-Squares MSE -/

/-- Second-order statistical model for the uplink training phase at base station $j$: channel
coefficients have integrable orthonormal pairwise products, training noise has integrable spatially
white pairwise products of variance $\sigma^2$, and channel-noise cross-products are integrable and
uncorrelated. -/
def IsSecondOrderChannelNoiseModel {Ω : Type*} [MeasurableSpace Ω] {J K τ : ℕ}
    (μ : Measure Ω) (h : Ω → Fin J → Fin J → Fin K → ℂ) (nPilot : Ω → Fin J → Fin τ → ℂ)
    (σSq : ℝ) (j : Fin J) : Prop :=
  (∀ j₁ n₁ j₂ n₂, Integrable (fun ω ↦ h ω j j₁ n₁ * star (h ω j j₂ n₂)) μ) ∧
  (∀ j₁ n₁ j₂ n₂,
    ∫ ω, h ω j j₁ n₁ * star (h ω j j₂ n₂) ∂μ = if j₁ = j₂ ∧ n₁ = n₂ then 1 else 0) ∧
  (∀ t₁ t₂, Integrable (fun ω ↦ nPilot ω j t₁ * star (nPilot ω j t₂)) μ) ∧
  (∀ t₁ t₂,
    ∫ ω, nPilot ω j t₁ * star (nPilot ω j t₂) ∂μ = if t₁ = t₂ then (σSq : ℂ) else 0) ∧
  (∀ jBar n t, Integrable (fun ω ↦ h ω j jBar n * star (nPilot ω j t)) μ) ∧
  (∀ jBar n t, ∫ ω, h ω j jBar n * star (nPilot ω j t) ∂μ = 0)

/-- Characterization of `IsSecondOrderChannelNoiseModel` by its six integrability and second-order
moment conditions. -/
@[simp]
theorem isSecondOrderChannelNoiseModel_iff {Ω : Type*} [MeasurableSpace Ω] {J K τ : ℕ}
    (μ : Measure Ω) (h : Ω → Fin J → Fin J → Fin K → ℂ) (nPilot : Ω → Fin J → Fin τ → ℂ)
    (σSq : ℝ) (j : Fin J) :
    IsSecondOrderChannelNoiseModel μ h nPilot σSq j ↔
      (∀ j₁ n₁ j₂ n₂, Integrable (fun ω ↦ h ω j j₁ n₁ * star (h ω j j₂ n₂)) μ) ∧
      (∀ j₁ n₁ j₂ n₂,
        ∫ ω, h ω j j₁ n₁ * star (h ω j j₂ n₂) ∂μ = if j₁ = j₂ ∧ n₁ = n₂ then 1 else 0) ∧
      (∀ t₁ t₂, Integrable (fun ω ↦ nPilot ω j t₁ * star (nPilot ω j t₂)) μ) ∧
      (∀ t₁ t₂,
        ∫ ω, nPilot ω j t₁ * star (nPilot ω j t₂) ∂μ = if t₁ = t₂ then (σSq : ℂ) else 0) ∧
      (∀ jBar n t, Integrable (fun ω ↦ h ω j jBar n * star (nPilot ω j t)) μ) ∧
      (∀ jBar n t, ∫ ω, h ω j jBar n * star (nPilot ω j t) ∂μ = 0) :=
  Iff.rfl

private theorem integral_finset_sum_and_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private theorem integral_sum_mul_star_sum {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] {μ : Measure Ω} (a : α → ℂ) (b : α → Ω → ℂ) (c : β → ℂ) (d : β → Ω → ℂ)
    (hint : ∀ i j, Integrable (fun ω ↦ b i ω * star (d j ω)) μ) :
    Integrable (fun ω ↦ (∑ i, a i * b i ω) * star (∑ j, c j * d j ω)) μ ∧
      ∫ ω, (∑ i, a i * b i ω) * star (∑ j, c j * d j ω) ∂μ =
        ∑ i, ∑ j, (a i * star (c j)) * ∫ ω, b i ω * star (d j ω) ∂μ := by
  have heq : ∀ ω, (∑ i, a i * b i ω) * star (∑ j, c j * d j ω) =
      ∑ i, ∑ j, (a i * star (c j)) * (b i ω * star (d j ω)) := fun ω ↦ by
    rw [star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul]; ring
  simp_rw [heq]
  have hinner : ∀ i, Integrable (fun ω ↦ ∑ j, (a i * star (c j)) * (b i ω * star (d j ω))) μ ∧
      ∫ ω, (∑ j, (a i * star (c j)) * (b i ω * star (d j ω))) ∂μ =
        ∑ j, (a i * star (c j)) * ∫ ω, b i ω * star (d j ω) ∂μ := fun i ↦ by
    obtain ⟨hi, he⟩ := integral_finset_sum_and_integrable Finset.univ _
      fun j _ ↦ (hint i j).const_mul _
    exact ⟨hi, he.trans (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _)⟩
  obtain ⟨htot, heq'⟩ := integral_finset_sum_and_integrable Finset.univ _ fun i _ ↦ (hinner i).1
  exact ⟨htot, heq'.trans (Finset.sum_congr rfl fun i _ ↦ (hinner i).2)⟩

/-- Probabilistic Bochner-integral derivation of the least-squares channel estimation MSE:
under unit-energy pilot sequence $\mathbf{s}_{j,k}$, $\beta_{j,j} = 1$, nonnegative interference
factors $\beta_{j,\bar{j}} \ge 0$, and the second-order channel-noise statistical model,
$$\mathbb{E}\!\left[\|h_{j,j,k} - \hat{h}_{j,j,k}^{\mathrm{LS}}\|^2\right] =
\Psi_{j,k} + \Upsilon_{j,k} + \sigma^2.$$ -/
theorem lsMSE_eq_integral_error_sq {Ω : Type*} [MeasurableSpace Ω] {J K τ : ℕ}
    (μ : Measure Ω) (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ)
    (h : Ω → Fin J → Fin J → Fin K → ℂ) (nPilot : Ω → Fin J → Fin τ → ℂ)
    (σSq : ℝ) (j : Fin J) (k : Fin K)
    (hs : IsUnitEnergySeq (userSeq S j k)) (hBdiag : B j j = 1) (hBnn : ∀ jBar, 0 ≤ B j jBar)
    (hstat : IsSecondOrderChannelNoiseModel μ h nPilot σSq j) :
    ∫ ω, ‖h ω j j k - lsChannelEstimate S (receivedPilotSignal S B (h ω) (nPilot ω)) j k‖ ^ 2 ∂μ =
      lsMSE S B σSq j k := by
  rcases hstat with ⟨hhInt, hhCov, hnInt, hnCov, hhnInt, hhnCov⟩
  let coeff : Fin J × Fin K → ℂ := fun p ↦
    if p.1 = j then
      if p.2 = k then 0 else star (seqInner (userSeq S j k) (userSeq S j p.2))
    else (Real.sqrt (B j p.1) : ℂ) * star (seqInner (userSeq S j k) (userSeq S p.1 p.2))
  let X : Ω → ℂ := fun ω ↦ ∑ p : Fin J × Fin K, coeff p * h ω j p.1 p.2
  let Y : Ω → ℂ := fun ω ↦ ∑ t : Fin τ, star (userSeq S j k t) * nPilot ω j t
  have herr : ∀ ω, lsChannelEstimate S (receivedPilotSignal S B (h ω) (nPilot ω)) j k - h ω j j k =
      X ω + Y ω := fun ω ↦ by
    rw [lsChannelEstimate_sub_true_channel S B (h ω) (nPilot ω) j k hs hBdiag]
    congr 1; dsimp only [X]
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [coeff, ↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_erase.mp hn).1, mul_comm]
    · refine Finset.sum_congr rfl fun jBar hjBar ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [coeff, (Finset.mem_erase.mp hjBar).1, ↓reduceIte]; ring
  have hnorm : ∀ ω,
      ‖h ω j j k - lsChannelEstimate S (receivedPilotSignal S B (h ω) (nPilot ω)) j k‖ ^ 2 =
        Complex.reCLM ((X ω + Y ω) * star (X ω + Y ω)) := fun ω ↦ by
    rw [norm_sub_rev, herr ω, Complex.reCLM_apply, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hnorm]
  obtain ⟨hXX_int, hXX_val⟩ := integral_sum_mul_star_sum coeff (fun p ω ↦ h ω j p.1 p.2)
    coeff (fun q ω ↦ h ω j q.1 q.2) fun p q ↦ hhInt p.1 p.2 q.1 q.2
  obtain ⟨hXY_int, hXY_val⟩ := integral_sum_mul_star_sum coeff (fun p ω ↦ h ω j p.1 p.2)
    (fun t ↦ star (userSeq S j k t)) (fun t ω ↦ nPilot ω j t) fun p t ↦ hhnInt p.1 p.2 t
  obtain ⟨hYY_int, hYY_val⟩ := integral_sum_mul_star_sum (fun t ↦ star (userSeq S j k t))
    (fun t ω ↦ nPilot ω j t) (fun t ↦ star (userSeq S j k t)) (fun t ω ↦ nPilot ω j t) hnInt
  have hYX_rew : (fun ω ↦ Y ω * star (X ω)) =
      fun ω ↦ Complex.conjCLE.toContinuousLinearMap (X ω * star (Y ω)) := by
    ext ω; simp [mul_comm]
  have hYX_int : Integrable (fun ω ↦ Y ω * star (X ω)) μ :=
    hYX_rew ▸ Complex.conjCLE.toContinuousLinearMap.integrable_comp hXY_int
  have h12_int : Integrable (fun ω ↦ X ω * star (X ω) + X ω * star (Y ω)) μ := hXX_int.add hXY_int
  have h123_int : Integrable (fun ω ↦ X ω * star (X ω) + X ω * star (Y ω) + Y ω * star (X ω)) μ :=
    h12_int.add hYX_int
  have hexpand : ∀ ω, (X ω + Y ω) * star (X ω + Y ω) =
      X ω * star (X ω) + X ω * star (Y ω) + Y ω * star (X ω) + Y ω * star (Y ω) := fun ω ↦ by
    rw [star_add]; ring
  have htot_int : Integrable (fun ω ↦ (X ω + Y ω) * star (X ω + Y ω)) μ := by
    simp_rw [hexpand]; exact h123_int.add hYY_int
  rw [Complex.reCLM.integral_comp_comm htot_int, Complex.reCLM_apply]
  have hint_XX : ∫ ω, X ω * star (X ω) ∂μ = ∑ p : Fin J × Fin K, (‖coeff p‖ ^ 2 : ℂ) := by
    rw [hXX_val]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hinner : ∀ q : Fin J × Fin K,
        (coeff p * star (coeff q)) * ∫ ω, h ω j p.1 p.2 * star (h ω j q.1 q.2) ∂μ =
          if q = p then (‖coeff p‖ ^ 2 : ℂ) else 0 := fun q ↦ by
      rw [hhCov p.1 p.2 q.1 q.2]
      by_cases hqp : q = p
      · subst hqp; simp only [and_self, ↓reduceIte, mul_one, Complex.star_def, Complex.mul_conj']
      · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun hp ↦ hqp (Prod.ext hp.1.symm hp.2.symm)
        simp only [hne, ↓reduceIte, mul_zero, hqp]
    simp_rw [hinner]; simp
  have hint_XY : ∫ ω, X ω * star (Y ω) ∂μ = 0 := by
    rw [hXY_val]
    exact Finset.sum_eq_zero fun p _ ↦
      Finset.sum_eq_zero fun t _ ↦ by rw [hhnCov p.1 p.2 t, mul_zero]
  have hint_YX : ∫ ω, Y ω * star (X ω) ∂μ = 0 := by
    rw [hYX_rew, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hXY_int,
      hint_XY, map_zero]
  have hint_YY : ∫ ω, Y ω * star (Y ω) ∂μ = (σSq : ℂ) := by
    rw [hYY_val]
    have hrow : ∀ t₁ : Fin τ,
        (∑ t₂ : Fin τ, (star (userSeq S j k t₁) * star (star (userSeq S j k t₂))) *
          ∫ ω, nPilot ω j t₁ * star (nPilot ω j t₂) ∂μ) =
          (‖userSeq S j k t₁‖ ^ 2 : ℂ) * (σSq : ℂ) := fun t₁ ↦ by
      have hterm : ∀ t₂ : Fin τ,
          (star (userSeq S j k t₁) * star (star (userSeq S j k t₂))) *
            ∫ ω, nPilot ω j t₁ * star (nPilot ω j t₂) ∂μ =
            if t₂ = t₁ then (‖userSeq S j k t₁‖ ^ 2 : ℂ) * (σSq : ℂ) else 0 := fun t₂ ↦ by
        rw [hnCov t₁ t₂]
        by_cases hEq : t₂ = t₁
        · subst hEq; rw [star_star, Complex.star_def, Complex.conj_mul']; simp
        · simp only [Ne.symm hEq, ↓reduceIte, mul_zero, hEq]
      simp_rw [hterm]; simp
    simp_rw [hrow, ← Finset.sum_mul]
    have hsum : (∑ t₁ : Fin τ, (‖userSeq S j k t₁‖ ^ 2 : ℂ)) = (seqNormSq (userSeq S j k) : ℂ) := by
      rw [seqNormSq_def]; push_cast; rfl
    rw [hsum, hs, ofReal_one, one_mul]
  have hint_tot : ∫ ω, (X ω + Y ω) * star (X ω + Y ω) ∂μ =
      ((∑ p : Fin J × Fin K, ‖coeff p‖ ^ 2 : ℝ) : ℂ) + (σSq : ℂ) := by
    simp_rw [hexpand]
    rw [integral_add h123_int hYY_int, integral_add h12_int hYX_int, integral_add hXX_int hXY_int,
      hint_XX, hint_XY, hint_YX, hint_YY, add_zero, add_zero]
    push_cast; rfl
  rw [hint_tot, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, lsMSE_def]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · rw [intraCellInterference_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [coeff, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    exact Finset.sum_congr rfl fun n hn ↦ by
      simp only [(Finset.mem_erase.mp hn).1, ↓reduceIte, norm_star]
  · rw [interCellInterference_def]
    refine Finset.sum_congr rfl fun jBar hjBar ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [coeff, (Finset.mem_erase.mp hjBar).1, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow, Real.sq_sqrt (hBnn jBar)]

private def rademacherVal (b : Bool) : ℂ := if b then 1 else -1

private theorem sum_eq_zero_of_neg_invol {α : Type*} [Fintype α] (e : α ≃ α)
    (f : α → ℂ) (hf : ∀ x, f (e x) = -f x) : ∑ x : α, f x = 0 := by
  have h1 : ∑ x : α, f (e x) = ∑ x : α, f x := Equiv.sum_comp e f
  have h2 : ∑ x : α, f (e x) = -∑ x : α, f x := by simp_rw [hf, Finset.sum_neg_distrib]
  have h3 : (2 : ℂ) * ∑ x : α, f x = 0 := by linear_combination h2 - h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private def flipBool {α : Type*} [DecidableEq α] (a : α) : (α → Bool) ≃ (α → Bool) where
  toFun g := Function.update g a (!(g a))
  invFun g := Function.update g a (!(g a))
  left_inv g := by ext x; by_cases hx : x = a <;> simp [hx]
  right_inv g := by ext x; by_cases hx : x = a <;> simp [hx]

/-- Joint non-vacuity of the probabilistic second-order channel-noise statistical model: for every
$J, K, \tau \in \mathbb{N}$, base station $j \in \mathrm{Fin}\,J$, and nonnegative noise variance
$\sigma^2 \ge 0$, there exists a genuine finite probability space carrying random channel
coefficients and additive training noise that jointly satisfy `IsProbabilityMeasure` and
`IsSecondOrderChannelNoiseModel`. -/
theorem lsMSE_statistical_model_nonvacuous {J K τ : ℕ} (j : Fin J) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧
      ∃ (h : Ω → Fin J → Fin J → Fin K → ℂ) (nPilot : Ω → Fin J → Fin τ → ℂ),
        IsSecondOrderChannelNoiseModel μ h nPilot σSq j := by
  let Ω := (Fin J × Fin K → Bool) × (Fin τ → Bool)
  let _ : MeasurableSpace Ω := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have hcard_ne : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hcard_neC : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let μ : Measure Ω := ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _)⟩
  have hint_eq : ∀ f : Ω → ℂ, ∫ ω, f ω ∂μ = ((Fintype.card Ω : ℂ)⁻¹) * ∑ ω : Ω, f ω := fun f ↦ by
    simp only [μ, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      integral_count, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hrad_sq : ∀ b : Bool, rademacherVal b * star (rademacherVal b) = 1 :=
    fun b ↦ by cases b <;> simp [rademacherVal]
  have hrad_not : ∀ b : Bool, rademacherVal (!b) = -rademacherVal b :=
    fun b ↦ by cases b <;> simp [rademacherVal]
  let h : Ω → Fin J → Fin J → Fin K → ℂ := fun ω _ jBar n ↦ rademacherVal (ω.1 (jBar, n))
  let nPilot : Ω → Fin J → Fin τ → ℂ :=
    fun ω _ t ↦ (Real.sqrt σSq : ℂ) * rademacherVal (ω.2 t)
  refine ⟨Ω, ⊤, μ, hprob, h, nPilot, ?_⟩
  rw [isSecondOrderChannelNoiseModel_iff]
  refine ⟨fun _ _ _ _ ↦ Integrable.of_finite, ?_, fun _ _ ↦ Integrable.of_finite, ?_,
    fun _ _ _ ↦ Integrable.of_finite, ?_⟩
  · intro j₁ n₁ j₂ n₂; rw [hint_eq]
    by_cases hEq : j₁ = j₂ ∧ n₁ = n₂
    · rcases hEq with ⟨rfl, rfl⟩; simp_rw [h, hrad_sq]; simp
    · simp only [hEq, ↓reduceIte]
      have hpair : (j₂, n₂) ≠ (j₁, n₁) := fun hp ↦
        hEq ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      rw [sum_eq_zero_of_neg_invol ((flipBool (j₁, n₁)).prodCongr (Equiv.refl _)) _ fun ω ↦ by
        simp [h, flipBool, hpair, hrad_not], mul_zero]
  · intro t₁ t₂; rw [hint_eq]
    by_cases hEq : t₁ = t₂
    · subst hEq
      have hsq : (Real.sqrt σSq : ℂ) * (Real.sqrt σSq : ℂ) = (σSq : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hσ
      have hterm : ∀ ω : Ω, nPilot ω j t₁ * star (nPilot ω j t₁) = (σSq : ℂ) := fun ω ↦ by
        dsimp only [nPilot]
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        linear_combination (rademacherVal (ω.2 t₁) * star (rademacherVal (ω.2 t₁))) * hsq +
          (σSq : ℂ) * hrad_sq (ω.2 t₁)
      simp_rw [hterm]
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard_neC, one_mul]
    · simp only [hEq, ↓reduceIte]
      rw [sum_eq_zero_of_neg_invol ((Equiv.refl _).prodCongr (flipBool t₁)) _ fun ω ↦ by
        simp [nPilot, flipBool, Ne.symm hEq, hrad_not], mul_zero]
  · intro jBar n t; rw [hint_eq]
    rw [sum_eq_zero_of_neg_invol ((flipBool (jBar, n)).prodCongr (Equiv.refl _)) _ fun ω ↦ by
      simp [h, nPilot, flipBool, hrad_not], mul_zero]

/-! ### Section 3: Two-Cell Extended Welch Bound -/

private noncomputable def twoCellQuadForm {τ : ℕ} (β : ℝ)
    (X Y : Matrix (Fin τ) (Fin τ) ℂ) : ℝ :=
  (1 - β) * (frobNormSq X + frobNormSq Y) + β * frobNormSq (X + Y)

private theorem twoCellQuadForm_nonneg {τ : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (X Y : Matrix (Fin τ) (Fin τ) ℂ) : 0 ≤ twoCellQuadForm β X Y :=
  add_nonneg
    (mul_nonneg (sub_nonneg.mpr hβ₁) (add_nonneg (frobNormSq_nonneg X) (frobNormSq_nonneg Y)))
    (mul_nonneg hβ₀ (frobNormSq_nonneg (X + Y)))

private theorem ofReal_twoCellQuadForm {τ : ℕ} (β : ℝ) {X Y : Matrix (Fin τ) (Fin τ) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (twoCellQuadForm β X Y : ℂ) = (X * X).trace + (Y * Y).trace + 2 * (β : ℂ) * (X * Y).trace := by
  unfold twoCellQuadForm
  have hf : ∀ {Z : Matrix (Fin τ) (Fin τ) ℂ}, Z.IsHermitian → (frobNormSq Z : ℂ) = (Z * Z).trace :=
    fun hZ ↦ by rw [frobNormSq_eq_trace_conjTranspose_mul_self, hZ.eq]
  have hfXY : (frobNormSq (X + Y) : ℂ) = (X * X).trace + (Y * Y).trace + 2 * (X * Y).trace := by
    rw [hf (hX.add hY)]
    have hmul : (X + Y) * (X + Y) = X * X + X * Y + Y * X + Y * Y := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm Y X]; ring
  push_cast; rw [hf hX, hf hY, hfXY]; ring

private theorem twoCellQuadForm_sub_smul {τ : ℕ} (β t : ℝ)
    {X Y U V : Matrix (Fin τ) (Fin τ) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hU : U.IsHermitian) (hV : V.IsHermitian)
    {K : ℕ} (hXU : (X * (U + (β : ℂ) • V)).trace = (K : ℂ))
    (hYV : (Y * (V + (β : ℂ) • U)).trace = (K : ℂ)) :
    twoCellQuadForm β (X - (t : ℂ) • U) (Y - (t : ℂ) • V) =
      twoCellQuadForm β X Y - 4 * (K : ℝ) * t + t ^ 2 * twoCellQuadForm β U V := by
  have hsub : ∀ {A Z : Matrix (Fin τ) (Fin τ) ℂ}, A.IsHermitian → Z.IsHermitian →
      (A - (t : ℂ) • Z).IsHermitian := fun hA hZ ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, hZ.eq,
      Complex.star_def, Complex.conj_ofReal]
  apply Complex.ofReal_inj.mp
  rw [ofReal_twoCellQuadForm β (hsub hX hU) (hsub hY hV)]; push_cast
  rw [ofReal_twoCellQuadForm β hX hY, ofReal_twoCellQuadForm β hU hV]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm U X, Matrix.trace_mul_comm V Y, Matrix.trace_mul_comm U Y]
  simp only [Matrix.mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    at hXU hYV
  linear_combination -2 * (t : ℂ) * hXU - 2 * (t : ℂ) * hYV

private theorem frobNormSq_conjTranspose_mul_eq_trace_gram {K τ : ℕ}
    (M N : Matrix (Fin τ) (Fin K) ℂ) :
    (frobNormSq (Mᴴ * N) : ℂ) = ((M * Mᴴ) * (N * Nᴴ)).trace := by
  rw [frobNormSq_eq_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Nᴴ, Matrix.trace_mul_comm Nᴴ]
  simp only [Matrix.mul_assoc]

private theorem exists_range_projection {K τ : ℕ} (M : Matrix (Fin τ) (Fin K) ℂ) :
    ∃ P : Matrix (Fin τ) (Fin τ) ℂ,
      P.IsHermitian ∧ P * P = P ∧ (M * Mᴴ) * P = M * Mᴴ ∧ (P.trace).re ≤ (K : ℝ) := by
  let A : Matrix (Fin τ) (Fin τ) ℂ := M * Mᴴ
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let U : Matrix (Fin τ) (Fin τ) ℂ := hA.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * Matrix.diagonal (fun m ↦ (hA.eigenvalues m : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hA.spectral_theorem
  have hmul_diag : ∀ a b : Fin τ → ℂ,
      (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
        U * Matrix.diagonal (fun m ↦ a m * b m) * Uᴴ := fun a b ↦ by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal a), Matrix.diagonal_mul_diagonal]
  let d : Fin τ → ℂ := fun m ↦ if hA.eigenvalues m = 0 then 0 else 1
  let P : Matrix (Fin τ) (Fin τ) ℂ := U * Matrix.diagonal d * Uᴴ
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian]; dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, ← Matrix.mul_assoc U]
    exact congrArg (fun v ↦ U * Matrix.diagonal v * Uᴴ) (funext fun m ↦ by
      simp only [Pi.star_apply, d]; split_ifs <;> simp)
  have hP_idem : P * P = P := by
    rw [hmul_diag]
    exact congrArg (fun v ↦ U * Matrix.diagonal v * Uᴴ) (funext fun m ↦ by
      simp only [d]; split_ifs <;> simp)
  have hAP : A * P = A := by
    rw [hspec, hmul_diag]
    exact congrArg (fun v ↦ U * Matrix.diagonal v * Uᴴ) (funext fun m ↦ by
      simp only [d]; split_ifs with hm <;> simp [hm])
  have hPtr : (P.trace).re ≤ (K : ℝ) := by
    let S_nz : Finset (Fin τ) := Finset.univ.filter (fun m ↦ hA.eigenvalues m ≠ 0)
    have htr_eq : P.trace = (S_nz.card : ℂ) := by
      calc (U * Matrix.diagonal d * Uᴴ).trace = ((Uᴴ * U) * Matrix.diagonal d).trace := by
            rw [Matrix.trace_mul_comm _ Uᴴ, Matrix.mul_assoc]
        _ = ∑ m : Fin τ, (if hA.eigenvalues m ≠ 0 then (1 : ℂ) else 0) := by
            rw [hUhU, Matrix.one_mul, Matrix.trace_diagonal]
            exact Finset.sum_congr rfl fun m _ ↦ by
              dsimp only [d]; by_cases h0 : hA.eigenvalues m = 0 <;> simp [h0]
        _ = (S_nz.card : ℂ) := by rw [Finset.sum_boole]
    rw [htr_eq, Complex.natCast_re]
    have hAU : A * U = U * Matrix.diagonal (fun m ↦ (hA.eigenvalues m : ℂ)) := by
      simpa [Matrix.mul_assoc, hUhU] using congrArg (· * U) hspec
    have hmem : ∀ m : S_nz, (fun t ↦ U t m.1) ∈ LinearMap.range M.mulVecLin := fun m ↦ by
      have hm_neC : (hA.eigenvalues m.1 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp m.2).2
      let v : Fin τ → ℂ := fun t ↦ U t m.1
      have hAv : A *ᵥ v = (hA.eigenvalues m.1 : ℂ) • v := by
        ext t; have hcol := congrArg (fun X : Matrix (Fin τ) (Fin τ) ℂ ↦ X t m.1) hAU
        rw [Matrix.mul_diagonal, Matrix.mul_apply] at hcol
        simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hcol
      refine ⟨(hA.eigenvalues m.1 : ℂ)⁻¹ • (Mᴴ *ᵥ v), ?_⟩
      change M *ᵥ ((hA.eigenvalues m.1 : ℂ)⁻¹ • (Mᴴ *ᵥ v)) = v
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      change (hA.eigenvalues m.1 : ℂ)⁻¹ • (A *ᵥ v) = v
      rw [hAv, smul_smul, inv_mul_cancel₀ hm_neC, one_smul]
    have hli : LinearIndependent ℂ (fun m : S_nz ↦ (⟨fun t ↦ U t m.1, hmem m⟩ :
        LinearMap.range M.mulVecLin)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg m
      have hval : ∑ x : S_nz, g x • (fun t ↦ U t x.1) = 0 := by simpa using congrArg Subtype.val hg
      let c : Fin τ → ℂ := fun i ↦ if hi : i ∈ S_nz then g ⟨i, hi⟩ else 0
      have hUc : U *ᵥ c = 0 := by
        ext t; have ht := congrFun hval t
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
          ← Finset.sum_subset (Finset.subset_univ S_nz) (fun i _ hi ↦ by
            simp [c, dite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]),
          ← Finset.sum_coe_sort S_nz (fun i ↦ U t i * c i)]
        exact (Finset.sum_congr rfl fun x _ ↦ by simp [c, mul_comm]).trans ht
      have hc0 : c = 0 := by
        rw [← Matrix.one_mulVec c, ← hUhU, ← Matrix.mulVec_mulVec, hUc, Matrix.mulVec_zero]
      simpa [c, dite_eq_left_iff.mpr (fun h ↦ (h m.2).elim)] using congrFun hc0 m.1
    exact_mod_cast (by
      simpa [Fintype.card_coe] using hli.fintype_card_le_finrank.trans
        ((LinearMap.finrank_range_le M.mulVecLin).trans_eq (Module.finrank_fin_fun ℂ)) :
      S_nz.card ≤ K)
  exact ⟨P, hP_herm, hP_idem, hAP, hPtr⟩

private theorem trace_one_sub_proj_mul_re_nonneg {τ : ℕ} {P₀ P₁ : Matrix (Fin τ) (Fin τ) ℂ}
    (hP₀ : P₀.IsHermitian) (hP₁ : P₁.IsHermitian) (hI₀ : P₀ * P₀ = P₀) (hI₁ : P₁ * P₁ = P₁) :
    (P₀.trace).re + (P₁.trace).re - (τ : ℝ) ≤ ((P₀ * P₁).trace).re := by
  let Q₀ : Matrix (Fin τ) (Fin τ) ℂ := 1 - P₀
  let Q₁ : Matrix (Fin τ) (Fin τ) ℂ := 1 - P₁
  have hQh : ∀ {P : Matrix (Fin τ) (Fin τ) ℂ}, P.IsHermitian → (1 - P)ᴴ = 1 - P :=
    fun hP ↦ by simp [Matrix.conjTranspose_sub, hP.eq]
  have hQi : ∀ {P : Matrix (Fin τ) (Fin τ) ℂ}, P * P = P → (1 - P) * (1 - P) = 1 - P := fun hI ↦ by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hI]; abel
  have htr_frob : (Q₀ * Q₁).trace = (frobNormSq (Q₀ * Q₁) : ℂ) := by
    rw [frobNormSq_eq_trace_conjTranspose_mul_self, Matrix.conjTranspose_mul, hQh hP₀, hQh hP₁]
    calc (Q₀ * Q₁).trace = ((Q₀ * Q₀) * (Q₁ * Q₁)).trace := by rw [hQi hI₀, hQi hI₁]
      _ = ((Q₀ * (Q₁ * Q₁)) * Q₀).trace := by rw [Matrix.mul_assoc Q₀, Matrix.trace_mul_comm Q₀]
      _ = ((Q₀ * Q₁) * (Q₁ * Q₀)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Q₁ * Q₀) * (Q₀ * Q₁)).trace := Matrix.trace_mul_comm (Q₀ * Q₁) (Q₁ * Q₀)
  have htr_exp : (Q₀ * Q₁).trace = (τ : ℂ) - P₀.trace - P₁.trace + (P₀ * P₁).trace := by
    have hmul : Q₀ * Q₁ = 1 - P₀ - P₁ + P₀ * P₁ := by
      simp only [Q₀, Q₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin]
  have hnn : 0 ≤ ((Q₀ * Q₁).trace).re := by
    rw [htr_frob, Complex.ofReal_re]; exact frobNormSq_nonneg _
  rw [htr_exp, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.natCast_re] at hnn; linarith

/-- Two-cell extended Welch bound: for $J = 2$ cells, $0 < K \le \tau$, interference factor
$\beta \in [0, 1]$, and any unit-energy pilot sequence set $\mathcal{S}$,
$$\frac{2K^2(1 + \beta)}{K + \beta(\tau - K)} \le
\mathrm{ETSC}\!\left(\mathcal{S}, \begin{bmatrix} 1 & \beta \\ \beta & 1 \end{bmatrix}\right).$$ -/
theorem twoCellExtendedWelchBound_le_etsc {K τ : ℕ} (hK : 0 < K) (hKτ : K ≤ τ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (S : PilotSeqSet 2 K τ)
    (hS : IsUnitEnergyPilotSet S) :
    twoCellExtendedWelchBound K τ β ≤ etsc S (Matrix.equicorr (Fin 2) β) := by
  let A₀ : Matrix (Fin τ) (Fin τ) ℂ := S 0 * (S 0)ᴴ
  let A₁ : Matrix (Fin τ) (Fin τ) ℂ := S 1 * (S 1)ᴴ
  have hA_herm : ∀ i : Fin 2, (S i * (S i)ᴴ).IsHermitian := fun i ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htrA : ∀ i : Fin 2, (S i * (S i)ᴴ).trace = (K : ℂ) := fun i ↦ by
    rw [Matrix.trace_mul_comm, Matrix.trace]; simp [Matrix.diag_apply, hS.diag_eq_one i]
  have hetsc_eq : etsc S (Matrix.equicorr (Fin 2) β) = twoCellQuadForm β A₀ A₁ := by
    have hBnn : ∀ i j : Fin 2, 0 ≤ Matrix.equicorr (Fin 2) β i j := fun i j ↦ by
      rw [Matrix.equicorr_apply]; split_ifs <;> linarith
    apply Complex.ofReal_inj.mp
    rw [etsc_eq_sum_frobNormSq S hBnn, ofReal_twoCellQuadForm β (hA_herm 0) (hA_herm 1)]
    simp only [Fin.sum_univ_two, Matrix.equicorr_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero, one_mul]
    push_cast
    rw [frobNormSq_conjTranspose_mul_eq_trace_gram (S 0) (S 0),
      frobNormSq_conjTranspose_mul_eq_trace_gram (S 0) (S 1),
      frobNormSq_conjTranspose_mul_eq_trace_gram (S 1) (S 0),
      frobNormSq_conjTranspose_mul_eq_trace_gram (S 1) (S 1), Matrix.trace_mul_comm A₁ A₀]; ring
  obtain ⟨P₀, hP₀_h, hP₀_i, hA₀P₀, htrP₀⟩ := exists_range_projection (S 0)
  obtain ⟨P₁, hP₁_h, hP₁_i, hA₁P₁, htrP₁⟩ := exists_range_projection (S 1)
  have htrP₀P₁ := trace_one_sub_proj_mul_re_nonneg hP₀_h hP₁_h hP₀_i hP₁_i
  have h1β_pos : 0 < 1 + β := by linarith
  have h1β_neC : ((1 + β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1β_pos.ne'
  let c : ℂ := ((1 + β : ℝ) : ℂ)⁻¹
  let Z₀ : Matrix (Fin τ) (Fin τ) ℂ := c • ((β : ℂ) • 1 + P₀ - (β : ℂ) • P₁)
  let Z₁ : Matrix (Fin τ) (Fin τ) ℂ := c • ((β : ℂ) • 1 + P₁ - (β : ℂ) • P₀)
  have hZ_herm : ∀ {P Q : Matrix (Fin τ) (Fin τ) ℂ}, P.IsHermitian → Q.IsHermitian →
      (c • ((β : ℂ) • 1 + P - (β : ℂ) • Q)).IsHermitian := fun hP hQ ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hP.eq, hQ.eq]
    simp only [c, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hlin : ∀ P Q : Matrix (Fin τ) (Fin τ) ℂ,
      c • ((β : ℂ) • 1 + P - (β : ℂ) • Q) + (β : ℂ) • (c • ((β : ℂ) • 1 + Q - (β : ℂ) • P)) =
        (β : ℂ) • 1 + (1 - (β : ℂ)) • P := fun P Q ↦ by
    have hinv : c * (1 + (β : ℂ)) = 1 := by
      have hcast : (1 + (β : ℂ)) = ((1 + β : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, inv_mul_cancel₀ h1β_neC]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination
      ((β : ℂ) * (1 : Matrix (Fin τ) (Fin τ) ℂ) i j + (1 - (β : ℂ)) * P i j) * hinv
  have hAZ : ∀ {A P : Matrix (Fin τ) (Fin τ) ℂ}, A.trace = (K : ℂ) → A * P = A →
      (A * ((β : ℂ) • 1 + (1 - (β : ℂ)) • P)).trace = (K : ℂ) := fun htr hAP ↦ by
    rw [Matrix.mul_add, mul_smul_comm, mul_smul_comm, Matrix.mul_one, hAP, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htr]; ring
  have hQZ_id : (1 + β) * twoCellQuadForm β Z₀ Z₁ =
      2 * β ^ 2 * (τ : ℝ) + (1 + β - 2 * β ^ 2) * ((P₀.trace).re + (P₁.trace).re) -
        2 * β * (1 - β) * ((P₀ * P₁).trace).re := by
    have hterm : ∀ {P Q : Matrix (Fin τ) (Fin τ) ℂ}, P * P = P →
        ((1 + β : ℝ) : ℂ) * ((c • ((β : ℂ) • 1 + P - (β : ℂ) • Q)) *
          ((β : ℂ) • 1 + (1 - (β : ℂ)) • P)).trace =
          (β : ℂ) ^ 2 * (τ : ℂ) + (1 + (β : ℂ) - (β : ℂ) ^ 2) * P.trace -
            (β : ℂ) ^ 2 * Q.trace - (β : ℂ) * (1 - (β : ℂ)) * (Q * P).trace := fun hPi ↦ by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ h1β_neC, one_smul]
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
        Matrix.one_mul, Matrix.mul_one, hPi, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
    have hC : ((1 + β : ℝ) : ℂ) * (twoCellQuadForm β Z₀ Z₁ : ℂ) =
        ((2 * β ^ 2 * (τ : ℝ) : ℝ) : ℂ) +
          ((1 + β - 2 * β ^ 2 : ℝ) : ℂ) * (P₀.trace + P₁.trace) -
          ((2 * β * (1 - β) : ℝ) : ℂ) * (P₀ * P₁).trace := by
      rw [ofReal_twoCellQuadForm β (hZ_herm hP₀_h hP₁_h) (hZ_herm hP₁_h hP₀_h)]
      have hsplit : (Z₀ * Z₀).trace + (Z₁ * Z₁).trace + 2 * (β : ℂ) * (Z₀ * Z₁).trace =
          (Z₀ * (Z₀ + (β : ℂ) • Z₁)).trace + (Z₁ * (Z₁ + (β : ℂ) • Z₀)).trace := by
        rw [Matrix.mul_add, Matrix.mul_add, mul_smul_comm (β : ℂ) Z₀ Z₁,
          mul_smul_comm (β : ℂ) Z₁ Z₀, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm Z₁ Z₀]; ring
      rw [hsplit, hlin P₀ P₁, hlin P₁ P₀, mul_add, hterm hP₀_i, hterm hP₁_i,
        Matrix.trace_mul_comm P₁ P₀]
      push_cast; ring
    have hre := congrArg Complex.re hC
    simp only [← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] at hre
    exact hre
  let D : ℝ := (K : ℝ) + β * ((τ : ℝ) - (K : ℝ))
  have hD_pos : 0 < D := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hτK : 0 ≤ (τ : ℝ) - (K : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hKτ)
    dsimp only [D]; nlinarith
  have hQZ_le : twoCellQuadForm β Z₀ Z₁ ≤ 2 * D / (1 + β) := by
    rw [le_div_iff₀ h1β_pos, mul_comm (twoCellQuadForm β Z₀ Z₁), hQZ_id]
    have hcoef : 0 ≤ 2 * β * (1 - β) := by nlinarith
    dsimp only [D]; nlinarith [mul_le_mul_of_nonneg_left htrP₀P₁ hcoef]
  let t : ℝ := (K : ℝ) * (1 + β) / D
  have hnonneg : 0 ≤ twoCellQuadForm β A₀ A₁ - 4 * (K : ℝ) * t + t ^ 2 * twoCellQuadForm β Z₀ Z₁ :=
    twoCellQuadForm_sub_smul β t (hA_herm 0) (hA_herm 1) (hZ_herm hP₀_h hP₁_h) (hZ_herm hP₁_h hP₀_h)
      (hlin P₀ P₁ ▸ hAZ (htrA 0) hA₀P₀) (hlin P₁ P₀ ▸ hAZ (htrA 1) hA₁P₁) ▸
      twoCellQuadForm_nonneg hβ₀ hβ₁ _ _
  have hbound : 4 * (K : ℝ) * t - t ^ 2 * (2 * D / (1 + β)) ≤ twoCellQuadForm β A₀ A₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hQZ_le (sq_nonneg t)]
  have hlhs : 4 * (K : ℝ) * t - t ^ 2 * (2 * D / (1 + β)) = twoCellExtendedWelchBound K τ β := by
    have hwb : twoCellExtendedWelchBound K τ β =
        2 * (K : ℝ) ^ 2 * (1 + β) / ((K : ℝ) + β * ((τ : ℝ) - (K : ℝ))) := rfl
    rw [hwb]; dsimp only [t, D]
    have hD_ne : (K : ℝ) + β * ((τ : ℝ) - (K : ℝ)) ≠ 0 := hD_pos.ne'
    have h1β_ne : 1 + β ≠ 0 := h1β_pos.ne'
    field_simp [hD_ne, h1β_ne]; ring
  rw [hetsc_eq, ← hlhs]; exact hbound

/-! ### Section 4: Extended Gram Matrix PSD Criterion and Counterexample -/

private theorem posSemidef_map_ofReal {J : ℕ} {M : Matrix (Fin J) (Fin J) ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofReal).PosSemidef := by
  let U : Matrix (Fin J) (Fin J) ℝ := hM.isHermitian.eigenvectorUnitary
  let d : Fin J → ℝ := fun i ↦ Real.sqrt (hM.isHermitian.eigenvalues i)
  let B : Matrix (Fin J) (Fin J) ℝ := Matrix.diagonal d * Uᴴ
  have hspec : M = U * Matrix.diagonal hM.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hM.isHermitian.spectral_theorem
  have hM_eq : M = Bᴴ * B := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (star d)),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc U, hspec]
    exact congrArg (fun v ↦ U * Matrix.diagonal v * Uᴴ) (funext fun i ↦ by
      simpa [d] using (Real.mul_self_sqrt (hM.eigenvalues_nonneg i)).symm)
  have hmap : M.map Complex.ofReal = (B.map Complex.ofReal)ᴴ * (B.map Complex.ofReal) := by
    have hmul : (Bᴴ * B).map Complex.ofReal = (Bᴴ.map Complex.ofReal) * (B.map Complex.ofReal) :=
      Matrix.map_mul (f := Complex.ofRealHom)
    have hconj : Bᴴ.map Complex.ofReal = (B.map Complex.ofReal)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hM_eq, hmul, hconj]
  rw [hmap]; exact Matrix.posSemidef_conjTranspose_mul_self (B.map Complex.ofReal)

/-- Sufficient positive-semidefiniteness criterion for the extended Gram matrix $\mathbf{G_B}$:
whenever the entrywise square-root matrix $[\sqrt{\beta_{i,j}}]$ is positive semidefinite,
$\mathbf{G_B}$ is positive semidefinite for every multi-cell pilot sequence set $\mathcal{S}$. -/
theorem extendedGramMatrix_posSemidef_of_sqrt_posSemidef {J K τ : ℕ}
    (S : PilotSeqSet J K τ) {B : Matrix (Fin J) (Fin J) ℝ}
    (hsqrtB : (Matrix.of fun i j ↦ Real.sqrt (B i j)).PosSemidef) :
    (extendedGramMatrix S B).PosSemidef := by
  let sqrtBC : Matrix (Fin J) (Fin J) ℂ :=
    (Matrix.of fun i j ↦ Real.sqrt (B i j)).map Complex.ofReal
  let onesRow : Matrix (Fin 1) (Fin K) ℂ := Matrix.of fun _ _ ↦ 1
  let onesC : Matrix (Fin K) (Fin K) ℂ := onesRowᴴ * onesRow
  have hkron : (Matrix.kroneckerMap (fun x₁ x₂ ↦ x₁ * x₂) sqrtBC onesC).PosSemidef :=
    (posSemidef_map_ofReal hsqrtB).kronecker (Matrix.posSemidef_conjTranspose_mul_self onesRow)
  let flatS : Matrix (Fin τ) (Fin J × Fin K) ℂ := Matrix.of fun t p ↦ S p.1 t p.2
  have hgram : (systemGramMatrix S).PosSemidef := by
    have heq : systemGramMatrix S = flatSᴴ * flatS := by
      ext ⟨i, m⟩ ⟨j, n⟩
      simp [systemGramMatrix_apply, flatS, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self flatS
  have heq : extendedGramMatrix S B =
      (Matrix.kroneckerMap (fun x₁ x₂ ↦ x₁ * x₂) sqrtBC onesC).hadamard (systemGramMatrix S) := by
    ext ⟨i, m⟩ ⟨j, n⟩
    simp [extendedGramMatrix_apply, systemGramMatrix_apply, sqrtBC, onesC, onesRow,
      Matrix.hadamard_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply]
  rw [heq]; exact hkron.hadamard hgram

/-- Counterexample showing that the extended Gram matrix $\mathbf{G_B}$ need not be positive
semidefinite for an arbitrary symmetric interference matrix $\mathbf{B}$ with entries in $[0, 1]$
and unit diagonal: for $\mathbf{B}_2 = \begin{bmatrix} 1 & 1 & 0 \\ 1 & 1 & 3/5 \\ 0 & 3/5 & 1
\end{bmatrix}$ and the constant unimodular pilot sequence set on $(J, K, \tau) = (3, 1, 1)$, the
vector $x = [1, -1, 1]^T$ yields $x^H \mathbf{G}_{\mathbf{B}_2} x = 1 - 2\sqrt{3/5} < 0$. -/
theorem extendedGramMatrix_not_posSemidef_counterexample :
    let B₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 3 / 5; 0, 3 / 5, 1]
    let S : PilotSeqSet 3 1 1 := fun _ _ _ ↦ 1
    IsInterferenceMatrix B₂ ∧ IsUnimodularPilotSet S ∧ ¬ (extendedGramMatrix S B₂).PosSemidef := by
  intro B₂ S
  refine ⟨?_, fun j k t ↦ by rw [show userSeq S j k t = 1 from rfl]; norm_num, ?_⟩
  · rw [isInterferenceMatrix_iff]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      fun m n ↦ by fin_cases m <;> fin_cases n <;> simp [B₂] <;> norm_num,
      fun m ↦ by fin_cases m <;> rfl⟩
  · intro hpsd
    let x : Fin 3 × Fin 1 → ℂ := fun p ↦ ![1, -1, 1] p.1
    have hre : 0 ≤ (star x ⬝ᵥ extendedGramMatrix S B₂ *ᵥ x).re :=
      (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg x)).1
    have hG : ∀ i j : Fin 3,
        extendedGramMatrix S B₂ (i, 0) (j, 0) = (Real.sqrt (B₂ i j) : ℂ) := fun i j ↦ by
      have hmul : ((S i)ᴴ * S j) 0 0 = 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_one]; change star (1 : ℂ) * (1 : ℂ) = 1; simp
      rw [extendedGramMatrix_apply, hmul, mul_one]
    have hC :
        star x ⬝ᵥ extendedGramMatrix S B₂ *ᵥ x = ((1 - 2 * Real.sqrt (3 / 5) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one,
        Fin.sum_univ_three, Pi.star_apply, x, hG, B₂, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
        star_one, star_neg, mul_one, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_one,
        Complex.ofReal_zero]
      push_cast; ring
    rw [hC, Complex.ofReal_re] at hre
    have hsq_gt : (1 : ℝ) < (2 * Real.sqrt (3 / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (3 / 5 : ℝ)]

end Papers.arxiv_2510_16792
