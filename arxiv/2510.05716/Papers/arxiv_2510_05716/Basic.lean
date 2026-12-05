module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Krabbe, "A Note on
   "Quasi-Maximum-Likelihood Estimation in Conditionally Heteroscedastic Time Series: A
   Stochastic Recurrence Equations Approach"", arXiv:2510.05716,
   https://arxiv.org/abs/2510.05716. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponentially Fast Almost Sure Convergence and Logarithmic Moment Conditions

This module defines the asymptotic and logarithmic-moment notions used in Frederik Krabbe's
note on stochastic recurrence equations in complete subspaces of separable Banach spaces
(`arXiv:2510.05716`, `note_3.tex`):

1. **Exponentially fast almost sure convergence (`TendstoExpAE`)**: `X t → 0` exponentially fast
   almost surely (`e.a.s.`) as `t → ∞` if `∃ γ > 1`, `γ ^ t * X t → 0` almost surely, with
   comparison, addition, scaling, integer-shift, and residue-class (`t * r + j`) splitting APIs.
2. **Negative logarithmic expectation (`HasNegLogExpectation`)**: captures the extended-real
   Lyapunov condition `-∞ ≤ 𝔼[log X] < 0` for a nonnegative random variable `X ≥ 0` without
   totalization artifacts at `X = 0`, together with its equivalence to monotone truncation
   `∃ M : ℕ, ∫ ω, Real.log (max (X ω) (Real.exp (-M))) ∂μ < 0`.

## Main declarations

- `Papers.«arxiv-2510.05716».TendstoExpAE`
- `Papers.«arxiv-2510.05716».TendstoExpAE.ae_tendsto_zero`
- `Papers.«arxiv-2510.05716».TendstoExpAE.mono`
- `Papers.«arxiv-2510.05716».TendstoExpAE.add`
- `Papers.«arxiv-2510.05716».TendstoExpAE.of_mul_r`
- `Papers.«arxiv-2510.05716».TendstoExpAE.exists_geometric_bound`
- `Papers.«arxiv-2510.05716».HasNegLogExpectation`
- `Papers.«arxiv-2510.05716».hasNegLogExpectation_iff_exists_trunc_lt_zero`

## Source correspondence

- `note_3.tex`, Equation `\eqref{eq:SDEC1}` (line 93):
  `TendstoExpAE`.
- `note_3.tex`, Section `\ref{sec:results}`, Proposition
  `\ref{prop:1}`(ii) (line 135): `HasNegLogExpectation`.

-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_05716

/-! ### 1. Exponentially fast almost sure convergence (`e.a.s.`) -/

section TendstoExpAE

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Exponentially fast almost sure convergence to `0`: a sequence `(X_t)_{t ∈ ℕ}` converges to
`0` e.a.s. as `t → ∞` if there exists `γ > 1` such that `γ ^ t * X_t → 0` almost surely. -/
def TendstoExpAE (μ : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∃ γ : ℝ, 1 < γ ∧ ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ γ ^ t * X t ω) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoExpAE`. -/
theorem tendstoExpAE_def (μ : Measure Ω) (X : ℕ → Ω → ℝ) :
    TendstoExpAE μ X ↔ ∃ γ : ℝ, 1 < γ ∧ ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ γ ^ t * X t ω) atTop (𝓝 0) :=
  Iff.rfl

/-- The identically zero sequence converges to `0` exponentially fast almost surely. -/
@[simp]
theorem tendstoExpAE_zero (μ : Measure Ω) : TendstoExpAE μ (fun _ _ ↦ 0) :=
  ⟨2, one_lt_two, Eventually.of_forall fun _ ↦ by simp⟩

/-- Exponentially fast almost sure convergence to `0` implies ordinary almost sure convergence
to `0`. -/
theorem TendstoExpAE.ae_tendsto_zero {X : ℕ → Ω → ℝ} (hX : TendstoExpAE μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ X t ω) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hae⟩ := hX
  have hγ_pos : 0 < γ := by linarith
  filter_upwards [hae] with ω hω
  have hinv : Tendsto (fun t : ℕ ↦ (γ⁻¹) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hγ_pos.le)
      ((inv_lt_one₀ hγ_pos).mpr hγ)
  have hprod := hinv.mul hω
  rw [zero_mul] at hprod
  refine hprod.congr fun t ↦ ?_
  calc (γ⁻¹) ^ t * (γ ^ t * X t ω)
      = ((γ⁻¹ * γ) ^ t) * X t ω := by rw [mul_pow, mul_assoc]
    _ = X t ω := by simp [inv_mul_cancel₀ hγ_pos.ne']

/-- Comparison principle: if `0 ≤ X t ω ≤ Y t ω` eventually almost surely and `Y t → 0` e.a.s.,
then `X t → 0` e.a.s. -/
theorem TendstoExpAE.mono {X Y : ℕ → Ω → ℝ} (hY : TendstoExpAE μ Y)
    (h_le : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, 0 ≤ X t ω ∧ X t ω ≤ Y t ω) :
    TendstoExpAE μ X := by
  obtain ⟨γ, hγ, hae⟩ := hY
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae, h_le] with ω hω hle
  have hγ_nn : ∀ t : ℕ, 0 ≤ γ ^ t := fun t ↦ pow_nonneg (by linarith) t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
    (hle.mono fun t ht ↦ mul_nonneg (hγ_nn t) ht.1)
    (hle.mono fun t ht ↦ mul_le_mul_of_nonneg_left ht.2 (hγ_nn t))

/-- The sum of two sequences converging to `0` e.a.s. also converges to `0` e.a.s. -/
theorem TendstoExpAE.add {X Y : ℕ → Ω → ℝ} (hX : TendstoExpAE μ X) (hY : TendstoExpAE μ Y) :
    TendstoExpAE μ (fun t ω ↦ X t ω + Y t ω) := by
  obtain ⟨γ₁, hγ₁, hae₁⟩ := hX
  obtain ⟨γ₂, hγ₂, hae₂⟩ := hY
  let γ : ℝ := (1 + min γ₁ γ₂) / 2
  have hγ_eq : γ = (1 + min γ₁ γ₂) / 2 := rfl
  have hmin : 1 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  have hγ : 1 < γ := by linarith
  have hγ_lt₁ : γ < γ₁ := by linarith [min_le_left γ₁ γ₂]
  have hγ_lt₂ : γ < γ₂ := by linarith [min_le_right γ₁ γ₂]
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae₁, hae₂] with ω hω₁ hω₂
  have h1 : Tendsto (fun t : ℕ ↦ (γ / γ₁) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ_pos.le (by linarith))
      ((div_lt_one (by linarith)).mpr hγ_lt₁)
  have h2 : Tendsto (fun t : ℕ ↦ (γ / γ₂) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hγ_pos.le (by linarith))
      ((div_lt_one (by linarith)).mpr hγ_lt₂)
  have hsum := (h1.mul hω₁).add (h2.mul hω₂)
  simp only [zero_mul, add_zero] at hsum
  refine hsum.congr fun t ↦ ?_
  have hne₁ : γ₁ ≠ 0 := by linarith
  have hne₂ : γ₂ ≠ 0 := by linarith
  calc (γ / γ₁) ^ t * (γ₁ ^ t * X t ω) + (γ / γ₂) ^ t * (γ₂ ^ t * Y t ω)
      = ((γ / γ₁) * γ₁) ^ t * X t ω + ((γ / γ₂) * γ₂) ^ t * Y t ω := by
        rw [mul_pow, mul_pow, mul_assoc, mul_assoc]
    _ = γ ^ t * (X t ω + Y t ω) := by
        rw [div_mul_cancel₀ _ hne₁, div_mul_cancel₀ _ hne₂, mul_add]

/-- Multiplying an e.a.s.-convergent sequence by an `ω`-dependent finite factor preserves
e.a.s. convergence. -/
theorem TendstoExpAE.mul_ae_const {X : ℕ → Ω → ℝ} (hX : TendstoExpAE μ X) (C : Ω → ℝ) :
    TendstoExpAE μ (fun t ω ↦ C ω * X t ω) := by
  obtain ⟨γ, hγ, hae⟩ := hX
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae] with ω hω
  have h := (tendsto_const_nhds (x := C ω)).mul hω
  rw [mul_zero] at h
  refine h.congr fun t ↦ by ring

/-- Shifting a two-sided sequence by a fixed integer offset `k : ℤ` preserves e.a.s. convergence
as `t → ∞`. -/
theorem TendstoExpAE.shift_int {X : ℤ → Ω → ℝ}
    (hX : TendstoExpAE μ (fun t : ℕ ↦ X t)) (k : ℤ) :
    TendstoExpAE μ (fun t : ℕ ↦ X ((t : ℤ) + k)) := by
  obtain ⟨γ, hγ, hae⟩ := hX
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨N₀, hN₀⟩ := Int.eq_ofNat_of_zero_le (le_max_left 0 (-k))
  have hk_bound : ∀ t : ℕ, N₀ ≤ t → 0 ≤ (t : ℤ) + k := fun t ht ↦ by
    have h1 : -k ≤ (N₀ : ℤ) := by
      have := le_max_right (0 : ℤ) (-k)
      omega
    omega
  obtain ⟨M₀, hM₀⟩ := Int.eq_ofNat_of_zero_le (hk_bound N₀ le_rfl)
  have hshift : Tendsto (fun t : ℕ ↦ γ ^ (t + M₀) * X ((t + M₀ : ℕ) : ℤ) ω) atTop (𝓝 0) :=
    hω.comp (tendsto_add_atTop_nat M₀)
  have hscaled := (tendsto_const_nhds (x := γ ^ (-k : ℤ))).mul hshift
  rw [mul_zero] at hscaled
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hscaled.congr fun t ↦ ?_
  have hm_eq : ((t + M₀ : ℕ) : ℤ) = ((t + N₀ : ℕ) : ℤ) + k := by
    push_cast
    linarith [show (M₀ : ℤ) = (N₀ : ℤ) + k from hM₀.symm]
  have hpow : γ ^ (-k : ℤ) * γ ^ (t + M₀) = γ ^ (t + N₀) := by
    rw [← zpow_natCast γ (t + M₀), ← zpow_add₀ hγ_ne, ← zpow_natCast γ (t + N₀), hm_eq]
    congr 1
    ring
  rw [← mul_assoc, hpow, hm_eq]

/-- Passing to an arithmetic progression `t ↦ X (t * r + j)` (`r ≥ 1`) preserves e.a.s.
convergence. -/
theorem TendstoExpAE.subseq_mul {X : ℕ → Ω → ℝ} (hX : TendstoExpAE μ X)
    {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    TendstoExpAE μ (fun t : ℕ ↦ X (t * r + j)) := by
  obtain ⟨γ, hγ, hae⟩ := hX
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ ^ r, one_lt_pow₀ hγ (by omega), ?_⟩
  filter_upwards [hae] with ω hω
  have hmul : Tendsto (fun t : ℕ ↦ t * r) atTop atTop := by
    simpa [smul_eq_mul, mul_comm] using (tendsto_id (α := ℕ)).nsmul_atTop hr
  have hsub : Tendsto (fun t : ℕ ↦ t * r + j) atTop atTop :=
    tendsto_atTop_mono (fun t : ℕ ↦ Nat.le_add_right (t * r) j) hmul
  have hcomp := (tendsto_const_nhds (x := (γ ^ j)⁻¹)).mul (hω.comp hsub)
  rw [mul_zero] at hcomp
  refine hcomp.congr fun t ↦ ?_
  have hpow_ne : γ ^ j ≠ 0 := pow_ne_zero j hγ_pos.ne'
  dsimp only [Function.comp_apply]
  have hpow_eq : γ ^ (t * r + j) = γ ^ j * (γ ^ r) ^ t := by
    calc γ ^ (t * r + j) = γ ^ (t * r) * γ ^ j := pow_add γ (t * r) j
      _ = (γ ^ r) ^ t * γ ^ j := by rw [mul_comm t r, pow_mul]
      _ = γ ^ j * (γ ^ r) ^ t := mul_comm _ _
  rw [hpow_eq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]

/-- If every residue class `t ↦ X (t * r + j)` (`j < r`) converges to `0` e.a.s., then the full
sequence `t ↦ X t` converges to `0` e.a.s. -/
theorem TendstoExpAE.of_mul_r {X : ℕ → Ω → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hrem : ∀ j < r, TendstoExpAE μ (fun t : ℕ ↦ X (t * r + j))) :
    TendstoExpAE μ X := by
  classical
  have hex : ∀ j : Fin r, ∃ γ : ℝ, 1 < γ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ γ ^ t * X (t * r + j.1) ω) atTop (𝓝 0) :=
    fun j ↦ hrem j.1 j.2
  choose γ_fn hγ_gt hae_fn using hex
  have hfin : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let γ_min : ℝ := (Finset.univ : Finset (Fin r)).inf' hfin γ_fn
  have hγ_min_gt : 1 < γ_min := (Finset.lt_inf'_iff hfin).mpr fun j _ ↦ hγ_gt j
  let γ : ℝ := Real.rpow ((1 + γ_min) / 2) ((r : ℝ)⁻¹)
  have hγ_eq : γ = Real.rpow ((1 + γ_min) / 2) ((r : ℝ)⁻¹) := rfl
  have hbase_gt : 1 < (1 + γ_min) / 2 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hγ_gt_one : 1 < γ := by
    rw [hγ_eq]
    exact Real.one_lt_rpow hbase_gt (inv_pos.mpr hr_pos)
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ, hγ_gt_one, ?_⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ j : Fin r,
      Tendsto (fun t : ℕ ↦ γ_fn j ^ t * X (t * r + j.1) ω) atTop (𝓝 0) :=
    ae_all_iff.mpr hae_fn
  filter_upwards [hae_all] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN_fn : ∀ j : Fin r, ∃ N : ℕ, ∀ t ≥ N,
      dist (γ ^ (t * r + j.1) * X (t * r + j.1) ω) 0 < ε := by
    intro j
    have hγj_gt : 1 < γ_fn j := hγ_gt j
    have hγj_pos : 0 < γ_fn j := by linarith
    have hγr_lt : γ ^ r < γ_fn j := by
      have h1 : γ ^ r = (1 + γ_min) / 2 := by
        rw [hγ_eq]
        exact Real.rpow_inv_natCast_pow (by linarith) (by omega)
      have h2 : γ_min ≤ γ_fn j := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
    have hratio : Tendsto (fun t : ℕ ↦ (γ ^ r / γ_fn j) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (pow_nonneg hγ_pos.le r) hγj_pos.le)
        ((div_lt_one hγj_pos).mpr hγr_lt)
    have hprod := (tendsto_const_nhds (x := γ ^ j.1)).mul (hratio.mul (hω j))
    simp only [mul_zero] at hprod
    rw [Metric.tendsto_atTop] at hprod
    obtain ⟨N, hN⟩ := hprod ε hε
    refine ⟨N, fun t ht ↦ ?_⟩
    convert hN t ht using 2
    have hpow_eq : γ ^ (t * r + j.1) = γ ^ j.1 * ((γ ^ r / γ_fn j) ^ t * γ_fn j ^ t) := by
      calc γ ^ (t * r + j.1)
          = γ ^ (t * r) * γ ^ j.1 := pow_add γ (t * r) j.1
        _ = γ ^ j.1 * (γ ^ r) ^ t := by rw [mul_comm t r, pow_mul, mul_comm]
        _ = γ ^ j.1 * (((γ ^ r / γ_fn j) * γ_fn j) ^ t) := by
            rw [div_mul_cancel₀ _ hγj_pos.ne']
        _ = γ ^ j.1 * ((γ ^ r / γ_fn j) ^ t * γ_fn j ^ t) := by rw [mul_pow]
    rw [hpow_eq]
    ring
  choose N_fn hN_spec using hN_fn
  let M : ℕ := (Finset.univ : Finset (Fin r)).sup N_fn
  refine ⟨M * r + r, fun n hn ↦ ?_⟩
  have hrem_lt : n % r < r := Nat.mod_lt n hr
  let j : Fin r := ⟨n % r, hrem_lt⟩
  have hdiv_ge : N_fn j ≤ n / r := by
    have hMj : N_fn j ≤ M := Finset.le_sup (Finset.mem_univ j)
    have hMn : M ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    exact le_trans hMj hMn
  have hn_eq : n = (n / r) * r + j.1 := by
    dsimp [j]
    exact (Nat.div_add_mod' n r).symm
  rw [hn_eq]
  exact hN_spec j (n / r) hdiv_ge

/-- A nonnegative sequence converging to `0` e.a.s. admits a deterministic geometric decay rate
`γ₁ ∈ (0, 1)` and an almost surely finite random constant `C ≥ 0` with `X t ω ≤ C * γ₁ ^ t` for
all `t : ℕ`. -/
theorem TendstoExpAE.exists_geometric_bound {X : ℕ → Ω → ℝ} (hX : TendstoExpAE μ X) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ < 1 ∧ ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, X t ω ≤ C * γ₁ ^ t := by
  obtain ⟨γ, hγ, hae⟩ := hX
  have hγ_pos : 0 < γ := by linarith
  refine ⟨γ⁻¹, inv_pos.mpr hγ_pos, (inv_lt_one₀ hγ_pos).mpr hγ, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨B, hB⟩ := hω.bddAbove_range
  let C : ℝ := max 0 B
  refine ⟨C, le_max_left 0 B, fun t ↦ ?_⟩
  have ht_le : γ ^ t * X t ω ≤ C :=
    (hB ⟨t, rfl⟩).trans (le_max_right 0 B)
  calc X t ω
      = (γ⁻¹) ^ t * (γ ^ t * X t ω) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hγ_pos.ne', one_pow, one_mul]
    _ ≤ (γ⁻¹) ^ t * C :=
        mul_le_mul_of_nonneg_left ht_le (pow_nonneg (inv_nonneg.mpr hγ_pos.le) t)
    _ = C * (γ⁻¹) ^ t := mul_comm _ _

end TendstoExpAE

/-! ### 2. Extended-real negative logarithmic expectation `-∞ ≤ 𝔼[log X] < 0` -/

section NegLogExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Extended-real negative logarithmic expectation `-∞ ≤ 𝔼[log X] < 0` for a nonnegative random
variable `X ≥ 0`: `𝔼[log⁺ X] < ∞` and `∫⁻ ω, ofReal (log⁺ (X ω)) < ∫⁻ ω, log⁻_ext (X ω)`,
where `log⁻_ext(x) = ⊤` for `x ≤ 0` and `ofReal (log⁺ x⁻¹)` for `x > 0`. -/
def HasNegLogExpectation (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Integrable (fun ω ↦ log⁺ (X ω)) μ ∧
    (∫⁻ ω, ENNReal.ofReal (log⁺ (X ω)) ∂μ) <
      (∫⁻ ω, if X ω ≤ 0 then ⊤ else ENNReal.ofReal (log⁺ (X ω)⁻¹) ∂μ)

/-- Definitional unfolding of `HasNegLogExpectation`. -/
theorem hasNegLogExpectation_def (μ : Measure Ω) (X : Ω → ℝ) :
    HasNegLogExpectation μ X ↔
      Integrable (fun ω ↦ log⁺ (X ω)) μ ∧
        (∫⁻ ω, ENNReal.ofReal (log⁺ (X ω)) ∂μ) <
          (∫⁻ ω, if X ω ≤ 0 then ⊤ else ENNReal.ofReal (log⁺ (X ω)⁻¹) ∂μ) :=
  Iff.rfl

private noncomputable def truncLog (M : ℕ) (x : ℝ) : ℝ :=
  Real.log (max x (Real.exp (-(M : ℝ))))

private lemma continuous_truncLog (M : ℕ) : Continuous (truncLog M) :=
  Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) fun _ ↦
    (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'

private lemma truncLog_ge_neg_nat (M : ℕ) (x : ℝ) : -(M : ℝ) ≤ truncLog M x := by
  unfold truncLog
  have hpos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
  calc -(M : ℝ) = Real.log (Real.exp (-(M : ℝ))) := (Real.log_exp _).symm
    _ ≤ Real.log (max x (Real.exp (-(M : ℝ)))) := Real.log_le_log hpos (le_max_right _ _)

private lemma truncLog_le_posLog (M : ℕ) (x : ℝ) : truncLog M x ≤ log⁺ x := by
  unfold truncLog
  have hpos : 0 < max x (Real.exp (-(M : ℝ))) := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
  have hmax : max x (Real.exp (-(M : ℝ))) ≤ max 1 x :=
    max_le (le_max_right 1 x) (hexp_le.trans (le_max_left 1 x))
  rcases le_or_gt 0 x with hx | hx
  · rw [Real.posLog_eq_log_max_one hx]
    exact Real.log_le_log hpos hmax
  · have h1 : max x (Real.exp (-(M : ℝ))) ≤ 1 := max_le (by linarith) hexp_le
    exact (Real.log_nonpos hpos.le h1).trans (posLog_nonneg (x := x))

private lemma integrable_truncLog [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hpos : Integrable (fun ω ↦ log⁺ (X ω)) μ)
    (M : ℕ) :
    Integrable (fun ω ↦ truncLog M (X ω)) μ := by
  refine Integrable.mono' (hpos.add (integrable_const (M : ℝ)))
    ((continuous_truncLog M).comp_aestronglyMeasurable hX_meas) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  refine ⟨?_, ?_⟩
  · have h1 := truncLog_ge_neg_nat M (X ω)
    have h2 : 0 ≤ log⁺ (X ω) := posLog_nonneg
    linarith
  · have h1 := truncLog_le_posLog M (X ω)
    linarith

private lemma sub_truncLog_eq_ofReal (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (log⁺ x - truncLog M x) =
      if x ≤ 0 then (M : ℝ≥0∞) else min (M : ℝ≥0∞) (ENNReal.ofReal (log⁺ x⁻¹)) := by
  by_cases hx0 : x ≤ 0
  · have hx_eq : x = 0 := le_antisymm hx0 hx
    subst hx_eq
    have hexp_pos : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
    have hmax : max (0 : ℝ) (Real.exp (-(M : ℝ))) = Real.exp (-(M : ℝ)) :=
      max_eq_right hexp_pos.le
    simp [truncLog, hmax]
  · push Not at hx0
    simp only [not_le.mpr hx0, ↓reduceIte]
    unfold truncLog
    by_cases hxm : x ≤ Real.exp (-(M : ℝ))
    · have hmax : max x (Real.exp (-(M : ℝ))) = Real.exp (-(M : ℝ)) := max_eq_right hxm
      have hexp_le : Real.exp (-(M : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
      have hx_le_one : x ≤ 1 := hxm.trans hexp_le
      have hpos0 : log⁺ x = 0 :=
        (Real.posLog_eq_zero_iff x).mpr (by rwa [abs_of_pos hx0])
      rw [hmax, Real.log_exp, hpos0, zero_sub, neg_neg, ENNReal.ofReal_natCast]
      have hlog_le : Real.log x ≤ -(M : ℝ) := by
        simpa [Real.log_exp] using Real.log_le_log hx0 hxm
      have hinv_ge : (M : ℝ) ≤ log⁺ x⁻¹ := by
        rw [Real.posLog_apply, Real.log_inv]
        exact le_max_of_le_right (by linarith)
      have hle_enn : (M : ℝ≥0∞) ≤ ENNReal.ofReal (log⁺ x⁻¹) := by
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hinv_ge
      exact (min_eq_left hle_enn).symm
    · push Not at hxm
      have hmax : max x (Real.exp (-(M : ℝ))) = x := max_eq_left hxm.le
      rw [hmax]
      have hsub : log⁺ x - Real.log x = log⁺ x⁻¹ := by
        linarith [Real.posLog_sub_posLog_inv (x := x)]
      rw [hsub]
      have hlog_gt : -(M : ℝ) < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hxm
      have hinv_le : log⁺ x⁻¹ ≤ (M : ℝ) := by
        rw [Real.posLog_apply, Real.log_inv]
        exact max_le (Nat.cast_nonneg M) (by linarith)
      have hle_enn : ENNReal.ofReal (log⁺ x⁻¹) ≤ (M : ℝ≥0∞) := by
        simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hinv_le
      exact (min_eq_right hle_enn).symm

/-- For a nonnegative random variable with `𝔼[log⁺ X] < ∞`, `-∞ ≤ 𝔼[log X] < 0` holds if and
only if `∫ ω, Real.log (max (X ω) (Real.exp (-M))) ∂μ < 0` for some `M : ℕ`. -/
theorem hasNegLogExpectation_iff_exists_trunc_lt_zero [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX_meas : AEStronglyMeasurable X μ) (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hpos : Integrable (fun ω ↦ log⁺ (X ω)) μ) :
    HasNegLogExpectation μ X ↔
      ∃ M : ℕ, ∫ ω, Real.log (max (X ω) (Real.exp (-(M : ℝ)))) ∂μ < 0 := by
  let g : ℕ → Ω → ℝ≥0∞ := fun M ω ↦
    if X ω ≤ 0 then (M : ℝ≥0∞) else min (M : ℝ≥0∞) (ENNReal.ofReal (log⁺ (X ω)⁻¹))
  let gLim : Ω → ℝ≥0∞ := fun ω ↦
    if X ω ≤ 0 then ⊤ else ENNReal.ofReal (log⁺ (X ω)⁻¹)
  have hae_g : ∀ M : ℕ, (fun ω ↦ ENNReal.ofReal (log⁺ (X ω) - truncLog M (X ω))) =ᵐ[μ]
      g M := by
    intro M
    filter_upwards [hX_nn] with ω hω
    exact sub_truncLog_eq_ofReal M hω
  have hg_mono : ∀ ω, Monotone (fun M ↦ g M ω) := by
    intro ω M N hMN
    dsimp [g]
    split_ifs
    · exact Nat.cast_le.mpr hMN
    · exact min_le_min (Nat.cast_le.mpr hMN) le_rfl
  have hg_sup : (fun ω ↦ ⨆ M : ℕ, g M ω) = gLim := by
    ext ω
    dsimp [g, gLim]
    split_ifs
    · exact ENNReal.iSup_natCast
    · exact le_antisymm (iSup_le fun M ↦ min_le_right _ _)
        (ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ by
          obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top :
            ENNReal.ofReal (log⁺ (X ω)⁻¹) ≠ ⊤)
          have hleM : ENNReal.ofReal (log⁺ (X ω)⁻¹) ≤
              min (M : ℝ≥0∞) (ENNReal.ofReal (log⁺ (X ω)⁻¹)) :=
            le_min hM.le le_rfl
          exact hleM.trans ((le_iSup
            (fun n : ℕ ↦ min (n : ℝ≥0∞) (ENNReal.ofReal (log⁺ (X ω)⁻¹))) M).trans
            le_self_add))
  have hlint_sup : (⨆ M : ℕ, ∫⁻ ω, g M ω ∂μ) = ∫⁻ ω, gLim ω ∂μ := by
    have hmeas : ∀ M : ℕ, AEMeasurable (g M) μ := by
      intro M
      have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (log⁺ x - truncLog M x)) :=
        ENNReal.continuous_ofReal.comp
          (Real.continuous_posLog.sub (continuous_truncLog M))
      exact (hcont.comp_aestronglyMeasurable hX_meas).aemeasurable.congr (hae_g M)
    rw [← lintegral_iSup' hmeas (Filter.Eventually.of_forall hg_mono), hg_sup]
  have hlint_eq : ∀ M : ℕ,
      (∫⁻ ω, g M ω ∂μ) =
        ENNReal.ofReal ((∫ ω, log⁺ (X ω) ∂μ) - (∫ ω, truncLog M (X ω) ∂μ)) := by
    intro M
    rw [← lintegral_congr_ae (hae_g M)]
    have hint_sub : Integrable (fun ω ↦ log⁺ (X ω) - truncLog M (X ω)) μ :=
      hpos.sub (integrable_truncLog hX_meas hpos M)
    have hnn_sub : 0 ≤ᵐ[μ] (fun ω ↦ log⁺ (X ω) - truncLog M (X ω)) :=
      Eventually.of_forall fun ω ↦ sub_nonneg.mpr (truncLog_le_posLog M (X ω))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub, integral_sub hpos
      (integrable_truncLog hX_meas hpos M)]
  have hpos_lint : (∫⁻ ω, ENNReal.ofReal (log⁺ (X ω)) ∂μ) =
      ENNReal.ofReal (∫ ω, log⁺ (X ω) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hpos
      (Eventually.of_forall fun _ ↦ posLog_nonneg (x := _))).symm
  have hpos_int_nn : 0 ≤ ∫ ω, log⁺ (X ω) ∂μ :=
    integral_nonneg fun _ ↦ posLog_nonneg
  rw [hasNegLogExpectation_def, and_iff_right hpos, ← hlint_sup, lt_iSup_iff, hpos_lint]
  constructor
  · rintro ⟨M, hM⟩
    rw [hlint_eq M, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos_int_nn] at hM
    refine ⟨M, ?_⟩
    change ∫ ω, truncLog M (X ω) ∂μ < 0
    linarith
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rw [hlint_eq M, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hpos_int_nn]
    have hM' : ∫ ω, truncLog M (X ω) ∂μ < 0 := hM
    linarith

end NegLogExpectation

end Papers.arxiv_2510_05716
