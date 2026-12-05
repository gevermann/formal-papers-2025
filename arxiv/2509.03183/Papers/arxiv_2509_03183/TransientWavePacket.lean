module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Lapo, Samuele Mosso,
   J. Nathan Kutz, "Phasor notation of Dynamic Mode Decomposition",
   arXiv:2509.03183 (v1), https://arxiv.org/abs/2509.03183v1.
   Original paper copyright (c) 2025 Karl Lapo, Samuele Mosso, J. Nathan Kutz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2509_03183.MultiscaleDynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Translating Transient Gaussian Wave Packet and Benchmark Summary

Analytical formalization of the translating high-frequency transient wave packet and complete
40-grid benchmark signal from Karl Lapo, Samuele Mosso, and J. Nathan Kutz, *Phasor notation of
Dynamic Mode Decomposition* (`arXiv:2509.03183v1`), under `namespace Papers.arxiv_2509_03183`:
- the translating Gaussian spatial envelope (`transientSigmaX`), its positivity, unit maximum along
  the ray `x = x₀ t / T`, endpoint peaks at `t = 0` and `t = T`, and spatial reflection symmetry;
- the sinusoidal temporal envelope (`transientSigmaT`), its `[0, 1]` bounds, exact zeros at
  `{0, T/2, T}` on `[0, T]`, and unique unit maxima at `T/4` on `[0, T/2]` and `3T/4` on
  `[T/2, T]`;
- the modulated wave packet (`transientWavePacket`), full 40-grid signal
  (`multiscaleTotalSignal`), envelope and uniform amplitude bounds, exact midpoint vanishing at
  `t = T/2`, and concrete benchmark specializations (`paperBenchmark_summary`) for `τ₁ = 2`,
  `τ₂ = 1/5`, `x₀ = 40`, and `T = 64`.

## Main declarations

- **Transient envelopes and wave packet**:
  `Papers.arxiv_2509_03183.transientSigmaX`, `Papers.arxiv_2509_03183.transientSigmaT`,
  `Papers.arxiv_2509_03183.transientWavePacket`,
  `Papers.arxiv_2509_03183.multiscaleTotalSignal`,
  `Papers.arxiv_2509_03183.transientSigmaX_pos`,
  `Papers.arxiv_2509_03183.transientSigmaX_le_one`,
  `Papers.arxiv_2509_03183.transientSigmaX_eq_one_iff`,
  `Papers.arxiv_2509_03183.transientSigmaX_eq_one_zero_iff`,
  `Papers.arxiv_2509_03183.transientSigmaX_eq_one_self_iff`,
  `Papers.arxiv_2509_03183.transientSigmaX_center_sub_eq_add`,
  `Papers.arxiv_2509_03183.transientSigmaT_nonneg`,
  `Papers.arxiv_2509_03183.transientSigmaT_le_one`,
  `Papers.arxiv_2509_03183.transientSigmaT_eq_zero_iff_of_mem_Icc`,
  `Papers.arxiv_2509_03183.transientSigmaT_eq_one_iff_of_mem_Icc`,
  `Papers.arxiv_2509_03183.transientSigmaT_max_first_half`,
  `Papers.arxiv_2509_03183.transientSigmaT_max_second_half`,
  `Papers.arxiv_2509_03183.abs_transientWavePacket_le_envelope`,
  `Papers.arxiv_2509_03183.abs_transientWavePacket_le_two`,
  `Papers.arxiv_2509_03183.transientSigmaT_half`,
  `Papers.arxiv_2509_03183.transientWavePacket_half`,
  `Papers.arxiv_2509_03183.multiscaleTotalSignal_half`,
  `Papers.arxiv_2509_03183.paperBenchmark_summary`.

## Source correspondence

Anchored to `main_article_arxiv.tex` (`arXiv:2509.03183v1`):
- Subsection 4.2, `\label{eq:transient}` (lines 326–333): `transientSigmaX`, `transientSigmaT`,
  `transientWavePacket`, and `multiscaleTotalSignal`.
- Subsection 4.3 (lines 355–358): benchmark parameter specializations in `paperBenchmark_summary`.
-/

public section

namespace Papers.arxiv_2509_03183

/-! ### 1. Transient Translating Gaussian Wave Packet and Total Signal -/

/-- Translating Gaussian spatial envelope `exp(-(x - x₀ t / T)² / ((1/5) x₀)²)` of the transient
wave packet. -/
noncomputable def transientSigmaX (x₀ T x t : ℝ) : ℝ :=
  Real.exp (-((x - x₀ * t / T) ^ 2 / ((1 / 5 : ℝ) * x₀) ^ 2))

/-- Definitional unfolding of `transientSigmaX`. -/
theorem transientSigmaX_def (x₀ T x t : ℝ) :
    transientSigmaX x₀ T x t =
      Real.exp (-((x - x₀ * t / T) ^ 2 / ((1 / 5 : ℝ) * x₀) ^ 2)) := by rfl

/-- Sinusoidal temporal envelope `|sin(2 π t / T)|` of the transient wave packet. -/
noncomputable def transientSigmaT (T t : ℝ) : ℝ :=
  |Real.sin (2 * Real.pi * t / T)|

/-- Definitional unfolding of `transientSigmaT`. -/
theorem transientSigmaT_def (T t : ℝ) :
    transientSigmaT T t = |Real.sin (2 * Real.pi * t / T)| := by rfl

/-- High-frequency translating Gaussian wave packet
`2 sin(10 t + x / (2 π)) σ_x(x, t) σ_t(t)`. -/
noncomputable def transientWavePacket (x₀ T x t : ℝ) : ℝ :=
  2 * Real.sin (10 * t + x / (2 * Real.pi)) * transientSigmaX x₀ T x t * transientSigmaT T t

/-- Definitional unfolding of `transientWavePacket`. -/
theorem transientWavePacket_def (x₀ T x t : ℝ) :
    transientWavePacket x₀ T x t =
      2 * Real.sin (10 * t + x / (2 * Real.pi)) * transientSigmaX x₀ T x t *
        transientSigmaT T t := by rfl

/-- Complete 40-grid multi-scale signal superimposing the orthogonally mixed slow/fast oscillators
with the translating transient wave packet evaluated on `xGrid`. -/
noncomputable def multiscaleTotalSignal (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) (x₀ T : ℝ) (xGrid : Fin 40 → ℝ)
    (t : ℝ) (i : Fin 40) : ℝ :=
  multiscaleOscillatorSignal v w p q O i + transientWavePacket x₀ T (xGrid i) t

/-- Definitional unfolding of `multiscaleTotalSignal`. -/
theorem multiscaleTotalSignal_def (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) (x₀ T : ℝ) (xGrid : Fin 40 → ℝ)
    (t : ℝ) (i : Fin 40) :
    multiscaleTotalSignal v w p q O x₀ T xGrid t i =
      multiscaleOscillatorSignal v w p q O i + transientWavePacket x₀ T (xGrid i) t := by rfl

/-- The Gaussian spatial envelope `transientSigmaX` is strictly positive everywhere. -/
theorem transientSigmaX_pos (x₀ T x t : ℝ) : 0 < transientSigmaX x₀ T x t := by
  rw [transientSigmaX_def]
  exact Real.exp_pos _

/-- The Gaussian spatial envelope `transientSigmaX` is bounded above by `1` everywhere. -/
theorem transientSigmaX_le_one (x₀ T x t : ℝ) : transientSigmaX x₀ T x t ≤ 1 := by
  rw [transientSigmaX_def, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- For `0 < x₀`, `transientSigmaX x₀ T x t` attains its unit maximum uniquely along the
translating ray `x = x₀ t / T`. -/
theorem transientSigmaX_eq_one_iff {x₀ : ℝ} (hx₀ : 0 < x₀) (T x t : ℝ) :
    transientSigmaX x₀ T x t = 1 ↔ x = x₀ * t / T := by
  have hden : ((1 / 5 : ℝ) * x₀) ^ 2 ≠ 0 := by positivity
  rw [transientSigmaX_def, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff, or_iff_left hden,
    sq_eq_zero_iff, sub_eq_zero]

/-- At initial time `t = 0` with `0 < x₀`, the spatial peak of `transientSigmaX` is uniquely at
`x = 0`. -/
theorem transientSigmaX_eq_one_zero_iff {x₀ : ℝ} (hx₀ : 0 < x₀) (T x : ℝ) :
    transientSigmaX x₀ T x 0 = 1 ↔ x = 0 := by
  simpa using transientSigmaX_eq_one_iff hx₀ T x 0

/-- At final time `t = T` with `0 < x₀` and `0 < T`, the spatial peak of `transientSigmaX` is
uniquely at `x = x₀`. -/
theorem transientSigmaX_eq_one_self_iff {x₀ T : ℝ} (hx₀ : 0 < x₀) (hT : 0 < T) (x : ℝ) :
    transientSigmaX x₀ T x T = 1 ↔ x = x₀ := by
  rw [transientSigmaX_eq_one_iff hx₀ T x T, mul_div_cancel_right₀ x₀ hT.ne']

/-- `transientSigmaX` is symmetric with respect to spatial reflections `x₀ t / T ± δ` about its
translating center. -/
theorem transientSigmaX_center_sub_eq_add (x₀ T t δ : ℝ) :
    transientSigmaX x₀ T (x₀ * t / T - δ) t = transientSigmaX x₀ T (x₀ * t / T + δ) t := by
  simp only [transientSigmaX_def]
  congr 1
  ring

/-- The temporal envelope `transientSigmaT` is nonnegative everywhere. -/
theorem transientSigmaT_nonneg (T t : ℝ) : 0 ≤ transientSigmaT T t := by
  rw [transientSigmaT_def]
  exact abs_nonneg _

/-- The temporal envelope `transientSigmaT` is bounded above by `1` everywhere. -/
theorem transientSigmaT_le_one (T t : ℝ) : transientSigmaT T t ≤ 1 := by
  rw [transientSigmaT_def]
  exact Real.abs_sin_le_one _

/-- For `0 < T`, the zeros of `transientSigmaT T` on `[0, T]` occur precisely at the endpoints
`0`, `T` and the midpoint `T / 2`. -/
theorem transientSigmaT_eq_zero_iff_of_mem_Icc {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) :
    transientSigmaT T t = 0 ↔ t = 0 ∨ t = T / 2 ∨ t = T := by
  rcases ht with ⟨ht0, htT⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hT_ne : T ≠ 0 := hT.ne'
  rw [transientSigmaT_def, abs_eq_zero, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hnt : (n : ℝ) * T = 2 * t := by
      have hmul : (n : ℝ) * Real.pi * T = 2 * Real.pi * t := by
        calc
          (n : ℝ) * Real.pi * T = (2 * Real.pi * t / T) * T := by rw [hn]
          _ = 2 * Real.pi * t := div_mul_cancel₀ _ hT_ne
      exact mul_left_cancel₀ hpi (by linear_combination hmul)
    have hn_nonneg : (0 : ℤ) ≤ n := by
      have hreal : (0 : ℝ) ≤ (n : ℝ) :=
        nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (n : ℝ) * T) hT
      exact_mod_cast hreal
    have hn_le : n ≤ 2 := by
      have hreal : (n : ℝ) ≤ (2 : ℤ) := by
        have hmul_le : (n : ℝ) * T ≤ 2 * T := by linarith
        simpa using le_of_mul_le_mul_right hmul_le hT
      exact_mod_cast hreal
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · left
      simp only [Int.cast_zero, zero_mul] at hnt
      linarith
    · right; left
      simp only [Int.cast_one, one_mul] at hnt
      linarith
    · right; right
      push_cast at hnt
      linarith
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨1, ?_⟩
      push_cast
      field_simp
    · refine ⟨2, ?_⟩
      push_cast
      field_simp

/-- For `0 < T`, the unit maxima of `transientSigmaT T` on `[0, T]` occur precisely at `T / 4`
and `3 T / 4`. -/
theorem transientSigmaT_eq_one_iff_of_mem_Icc {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) :
    transientSigmaT T t = 1 ↔ t = T / 4 ∨ t = 3 * T / 4 := by
  rcases ht with ⟨ht0, htT⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hT_ne : T ≠ 0 := hT.ne'
  rw [transientSigmaT_def, Real.abs_sin_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hkt : (1 + 2 * (k : ℝ)) * T = 4 * t := by
      have hmul : (Real.pi / 2 + (k : ℝ) * Real.pi) * (2 * T) = 4 * t * Real.pi := by
        calc
          (Real.pi / 2 + (k : ℝ) * Real.pi) * (2 * T)
              = (2 * Real.pi * t / T) * (2 * T) := by rw [hk]
          _ = 4 * t * Real.pi := by
              field_simp
              ring
      exact mul_left_cancel₀ hpi (by linear_combination hmul)
    have hk_low : -1 ≤ 2 * k := by
      have hreal : (0 : ℝ) ≤ 1 + 2 * (k : ℝ) :=
        nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (1 + 2 * (k : ℝ)) * T) hT
      have hcast : ((-1 : ℤ) : ℝ) ≤ ((2 * k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hk_high : 2 * k ≤ 3 := by
      have hmul_le : (1 + 2 * (k : ℝ)) * T ≤ 4 * T := by linarith
      have hreal : 1 + 2 * (k : ℝ) ≤ 4 := le_of_mul_le_mul_right hmul_le hT
      have hcast : ((2 * k : ℤ) : ℝ) ≤ ((3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      simp only [Int.cast_zero, mul_zero, add_zero, one_mul] at hkt
      linarith
    · right
      push_cast at hkt
      linarith
  · rintro (rfl | rfl)
    · refine ⟨0, ?_⟩
      field_simp
      ring
    · refine ⟨1, ?_⟩
      push_cast
      field_simp
      ring

/-- On the first half `[0, T / 2]` of the time domain (`0 < T`), `transientSigmaT T` attains its
unique unit maximum at `T / 4 ∈ (0, T / 2)`. -/
theorem transientSigmaT_max_first_half {T : ℝ} (hT : 0 < T) :
    T / 4 ∈ Set.Ioo 0 (T / 2) ∧
      ∀ t ∈ Set.Icc 0 (T / 2), transientSigmaT T t = 1 ↔ t = T / 4 := by
  refine ⟨⟨by linarith, by linarith⟩, fun t ht ↦ ?_⟩
  have ht_full : t ∈ Set.Icc 0 T := ⟨ht.1, by linarith [ht.2]⟩
  rw [transientSigmaT_eq_one_iff_of_mem_Icc hT ht_full]
  exact or_iff_left (by linarith [ht.2])

/-- On the second half `[T / 2, T]` of the time domain (`0 < T`), `transientSigmaT T` attains its
unique unit maximum at `3 T / 4 ∈ (T / 2, T)`. -/
theorem transientSigmaT_max_second_half {T : ℝ} (hT : 0 < T) :
    3 * T / 4 ∈ Set.Ioo (T / 2) T ∧
      ∀ t ∈ Set.Icc (T / 2) T, transientSigmaT T t = 1 ↔ t = 3 * T / 4 := by
  refine ⟨⟨by linarith, by linarith⟩, fun t ht ↦ ?_⟩
  have ht_full : t ∈ Set.Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
  rw [transientSigmaT_eq_one_iff_of_mem_Icc hT ht_full]
  exact or_iff_right (by linarith [ht.1])

/-- Pointwise amplitude bound `|x_tran(x, t)| ≤ 2 σ_x(x, t) σ_t(t)` by the product of the spatial
and temporal envelopes. -/
theorem abs_transientWavePacket_le_envelope (x₀ T x t : ℝ) :
    |transientWavePacket x₀ T x t| ≤ 2 * transientSigmaX x₀ T x t * transientSigmaT T t := by
  rw [transientWavePacket_def, abs_mul, abs_mul, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  have hsin : |Real.sin (10 * t + x / (2 * Real.pi))| ≤ 1 := Real.abs_sin_le_one _
  have hsx : |transientSigmaX x₀ T x t| = transientSigmaX x₀ T x t :=
    abs_of_pos (transientSigmaX_pos x₀ T x t)
  have hst : |transientSigmaT T t| = transientSigmaT T t :=
    abs_of_nonneg (transientSigmaT_nonneg T t)
  rw [h2, hsx, hst]
  have hnonneg : 0 ≤ transientSigmaX x₀ T x t * transientSigmaT T t :=
    mul_nonneg (transientSigmaX_pos x₀ T x t).le (transientSigmaT_nonneg T t)
  nlinarith

/-- Global uniform bound `|x_tran(x, t)| ≤ 2` everywhere in space-time. -/
theorem abs_transientWavePacket_le_two (x₀ T x t : ℝ) :
    |transientWavePacket x₀ T x t| ≤ 2 := by
  have henv := abs_transientWavePacket_le_envelope x₀ T x t
  have hsx := transientSigmaX_le_one x₀ T x t
  have hst := transientSigmaT_le_one T t
  have hsx_pos := (transientSigmaX_pos x₀ T x t).le
  have hst_nn := transientSigmaT_nonneg T t
  nlinarith

/-- Exact vanishing of `transientSigmaT` at the temporal midpoint `t = T / 2`. -/
@[simp, grind =]
theorem transientSigmaT_half (T : ℝ) : transientSigmaT T (T / 2) = 0 := by
  rw [transientSigmaT_def]
  by_cases hT : T = 0
  · simp [hT]
  · have harg : 2 * Real.pi * (T / 2) / T = Real.pi := by field_simp
    rw [harg, Real.sin_pi, abs_zero]

/-- Exact vanishing of the transient wave packet across the entire spatial domain at the temporal
midpoint `t = T / 2`. -/
@[simp, grind =]
theorem transientWavePacket_half (x₀ T x : ℝ) :
    transientWavePacket x₀ T x (T / 2) = 0 := by
  simp [transientWavePacket_def]

/-- At the temporal midpoint `t = T / 2`, the total 40-grid multi-scale signal reduces identically
to the mixed slow/fast oscillator signal. -/
@[simp, grind =]
theorem multiscaleTotalSignal_half (v w p q : ℝ)
    (O : Matrix.orthogonalGroup (Fin 40) ℝ) (x₀ T : ℝ) (xGrid : Fin 40 → ℝ) (i : Fin 40) :
    multiscaleTotalSignal v w p q O x₀ T xGrid (T / 2) i =
      multiscaleOscillatorSignal v w p q O i := by
  simp [multiscaleTotalSignal_def]

/-! ### 2. Concrete Benchmark Summary (`τ₁ = 2`, `τ₂ = 1/5`, `x₀ = 40`, `T = 64`) -/

/-- Summary of the concrete benchmark parameters `τ₁ = 2`, `τ₂ = 1 / 5`, `x₀ = 40`, and `T = 64`:
unique slow and fast equilibria, slow dissipativity on `1 ≤ |v|`, non-trivial `O(40)` energy
conservation, ray speed `5 / 8`, temporal envelope zeros at `{0, 32, 64}`, and maxima at
`{16, 48}`. -/
theorem paperBenchmark_summary :
    (∃! vw : ℝ × ℝ, fitzhughNagumoField 2 vw = (0, 0)) ∧
      (∀ v : ℝ, 1 ≤ |v| → fitzhughNagumoDivergence 2 v < 0) ∧
      (∀ pq : ℝ × ℝ, duffingField (1 / 5) pq = (0, 0) ↔ pq = (0, 0)) ∧
      (∀ v w p q : ℝ,
        ∑ i : Fin 40, (multiscaleOscillatorSignal v w p q pythagoreanMixOrthogonal i) ^ 2 =
          10 * (v ^ 2 + w ^ 2 + p ^ 2 + q ^ 2)) ∧
      (∀ x t : ℝ, transientSigmaX 40 64 x t = 1 ↔ x = 5 * t / 8) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 64, transientSigmaT 64 t = 0 ↔ t = 0 ∨ t = 32 ∨ t = 64) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 64, transientSigmaT 64 t = 1 ↔ t = 16 ∨ t = 48) ∧
      (∀ x : ℝ, transientWavePacket 40 64 x 32 = 0) := by
  refine ⟨existsUnique_fitzhughNagumoField_eq_zero (by norm_num),
    fun v hv ↦ fitzhughNagumoDivergence_neg (by norm_num) hv,
    duffingField_eq_zero_iff (by norm_num),
    fun v w p q ↦ sum_multiscaleOscillatorSignal_sq v w p q pythagoreanMixOrthogonal,
    fun x t ↦ ?_,
    fun t ht ↦ ?_,
    fun t ht ↦ ?_,
    fun x ↦ ?_⟩
  · rw [transientSigmaX_eq_one_iff (by norm_num : (0 : ℝ) < 40) 64 x t]
    constructor <;> intro h <;> linarith
  · rw [transientSigmaT_eq_zero_iff_of_mem_Icc (by norm_num : (0 : ℝ) < 64) ht]
    norm_num
  · rw [transientSigmaT_eq_one_iff_of_mem_Icc (by norm_num : (0 : ℝ) < 64) ht]
    norm_num
  · have h32 : (32 : ℝ) = 64 / 2 := by norm_num
    rw [h32, transientWavePacket_half]

end Papers.arxiv_2509_03183
