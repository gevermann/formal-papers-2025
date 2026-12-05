module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laure Giovangigli,
   Quentin Goepfert, Pierre Millien, "Probing the speckle to estimate the effective speed of
   sound, a first step towards quantitative ultrasound imaging", arXiv:2505.07566,
   https://arxiv.org/abs/2505.07566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07566.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Practical Discretized Speed-of-Sound Estimator (Section 4.5.2)

Formalizes the discretized speed-of-sound search grid, imaging matrix, row-wise spatial
variance, $c_j^4$-normalized row variance, argmax criterion, and discrete grid recovery
guarantees for `arXiv:2505.07566` Section 4.5.2 under standard Lean axioms.

## Main declarations

* `uniformSpeedGrid`, `uniformSpeedGrid_def`, `uniformSpeedGrid_apply`,
  `mem_Icc_uniformSpeedGrid`, `exists_uniformSpeedGrid_dist_le`: uniform discretization of
  $[c_{\min}, c_{\max}]$ and $\Delta c$-approximation of $c^\star$.
* `practicalEstimatorMatrix`, `practicalEstimatorMatrix_def`, `practicalEstimatorMatrix_apply`,
  `practicalEstimatorRowVar`, `practicalEstimatorRowVar_def`, `practicalEstimatorRowVar_apply`,
  `practicalEstimatorRowVar_nonneg`, `normalizedPracticalRowVar`,
  `normalizedPracticalRowVar_def`, `normalizedPracticalRowVar_apply`,
  `normalizedPracticalRowVar_nonneg`: discretized imaging matrix $\mathcal{K}_{i,j}$ and
  row-wise variance functionals (both unnormalized $F_j$ and $c_j^4$-normalized).
* `IsPracticalSpeedArgmax`, `isPracticalSpeedArgmax_def`, `isPracticalSpeedArgmax_iff`,
  `exists_isPracticalSpeedArgmax`, `practicalSpeedGrid_recovery`,
  `practicalSpeedGrid_recovery_prob`: argmax existence and deterministic/probabilistic discrete
  grid recovery $|c^\star - c_{j^\star}| \le \Delta c$.

## Source correspondence

Corresponds to `article_amsart.tex` (`arXiv:2505.07566`)
Section 4.5.2 (`\label{sec:practical}`, `L1129--1155`).

## Formalization notes

In Section 4.5.2 (`L1145--1152`), the unnormalized row variance $F_j$ omits the $c_j^4$
normalization factor needed so that the expected speckle variance peaks at $c^\star$
(`SpeckleVarianceEstimator.lean`), and the variance upper bound of `prop:quantificationvariance`
is $O(\eta^{2 \alpha d})$ at $a \sim \eta c^\star / \omega_0$ rather than $o((\eta^\alpha)^{2d})$.
Here `normalizedPracticalRowVar` supplies the repaired $c_j^4$-normalized row variance and
`practicalSpeedGrid_recovery` / `practicalSpeedGrid_recovery_prob` state explicit concentration
hypotheses under which $|c^\star - c_{j^\star}| \le \Delta c$ holds.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_07566

open MeasureTheory Set

/-- Uniform speed-of-sound grid $c_j = c_{\min} + j\,\Delta c$ on $[c_{\min}, c_{\max}]$. -/
def uniformSpeedGrid (cMin cMax : ℝ) (Nc : ℕ) (j : Fin Nc) : ℝ :=
  cMin + (j : ℝ) * ((cMax - cMin) / Nc)

/-- Unfolding identity for `uniformSpeedGrid`. -/
theorem uniformSpeedGrid_def (cMin cMax : ℝ) (Nc : ℕ) :
    uniformSpeedGrid cMin cMax Nc =
      fun j : Fin Nc ↦ cMin + (j : ℝ) * ((cMax - cMin) / Nc) := by
  ext j; rw [uniformSpeedGrid]

/-- Pointwise unfolding identity for `uniformSpeedGrid`. -/
@[simp, grind =] theorem uniformSpeedGrid_apply (cMin cMax : ℝ) (Nc : ℕ) (j : Fin Nc) :
    uniformSpeedGrid cMin cMax Nc j = cMin + (j : ℝ) * ((cMax - cMin) / Nc) := by
  rw [uniformSpeedGrid]

/-- Every grid point lies in $[c_{\min}, c_{\max}]$ when $c_{\min} \le c_{\max}$. -/
theorem mem_Icc_uniformSpeedGrid {cMin cMax : ℝ} (hc : cMin ≤ cMax) {Nc : ℕ} (j : Fin Nc) :
    uniformSpeedGrid cMin cMax Nc j ∈ Icc cMin cMax := by
  rw [uniformSpeedGrid_apply, mem_Icc]
  have hΔc : 0 ≤ (cMax - cMin) / Nc := div_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔc), ?_⟩
  have hj : (j : ℝ) ≤ Nc := (Nat.cast_lt.mpr j.isLt).le
  calc cMin + (j : ℝ) * ((cMax - cMin) / Nc)
      ≤ cMin + (Nc : ℝ) * ((cMax - cMin) / Nc) := by gcongr
    _ ≤ cMax := by
        rcases Nat.eq_zero_or_pos Nc with rfl | hNc
        · simp [hc]
        · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNc.ne')]; linarith

/-- Every $c^\star \in [c_{\min}, c_{\max}]$ lies within $\Delta c = (c_{\max} - c_{\min}) / N_c$
of some grid point when $0 < N_c$. -/
theorem exists_uniformSpeedGrid_dist_le {cMin cMax cStar : ℝ} {Nc : ℕ} (hNc : 0 < Nc)
    (hc : cStar ∈ Icc cMin cMax) :
    ∃ j : Fin Nc, |cStar - uniformSpeedGrid cMin cMax Nc j| ≤ (cMax - cMin) / Nc := by
  let Δc := (cMax - cMin) / Nc
  rcases eq_or_lt_of_le (hc.1.trans hc.2) with hEq | hLt
  · exact ⟨⟨0, hNc⟩, by
      simp [uniformSpeedGrid_apply, hEq, show cStar = cMin by linarith [hc.1, hc.2]]⟩
  · have hΔc : 0 < Δc := div_pos (sub_pos.mpr hLt) (Nat.cast_pos.mpr hNc)
    let k := min (Nc - 1) ⌊(cStar - cMin) / Δc⌋₊
    refine ⟨⟨k, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNc one_pos)⟩, ?_⟩
    rw [uniformSpeedGrid_apply]
    by_cases hfl : ⌊(cStar - cMin) / Δc⌋₊ ≤ Nc - 1
    · have hk : (k : ℝ) = (⌊(cStar - cMin) / Δc⌋₊ : ℝ) := by simp [k, min_eq_right hfl]
      have h1 : (k : ℝ) * Δc ≤ cStar - cMin := by
        rw [hk, ← le_div_iff₀ hΔc]
        exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hc.1) hΔc.le)
      have h2 : cStar - cMin < ((k : ℝ) + 1) * Δc := by
        rw [hk, ← div_lt_iff₀ hΔc]; exact Nat.lt_floor_add_one _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hfl_ge : Nc ≤ ⌊(cStar - cMin) / Δc⌋₊ := by omega
      have hNc_le : (Nc : ℝ) ≤ (cStar - cMin) / Δc :=
        (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hc.1) hΔc.le))
      have hup : cMax - cMin ≤ cStar - cMin := by
        calc cMax - cMin = (Nc : ℝ) * Δc := by
              dsimp only [Δc]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNc.ne')]
          _ ≤ (cStar - cMin) / Δc * Δc := mul_le_mul_of_nonneg_right hNc_le hΔc.le
          _ = cStar - cMin := div_mul_cancel₀ _ hΔc.ne'
      have hk : (k : ℝ) = ((Nc - 1 : ℕ) : ℝ) := by
        simp [k, min_eq_left (by omega : Nc - 1 ≤ ⌊(cStar - cMin) / Δc⌋₊)]
      have h1 : (k : ℝ) * Δc = cMax - cMin - Δc := by
        rw [hk, Nat.cast_sub hNc, Nat.cast_one, sub_mul, one_mul]
        dsimp only [Δc]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNc.ne')]
      have hcStar : cStar = cMax := le_antisymm hc.2 (by linarith)
      rw [show cStar - (cMin + (k : ℝ) * Δc) = Δc by rw [hcStar, h1]; ring, abs_of_pos hΔc]

/-- Practical discretized imaging matrix $\mathcal{K}_{i, j} = I^{c_j}(z_j + \Delta z_i)$. -/
def practicalEstimatorMatrix {Nc NΔ : ℕ} (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (η : ℝ) (s0 : EuclideanSpace ℝ (Fin 2)) (t0 : ℝ) (cGrid : Fin Nc → ℝ)
    (shifts : Fin NΔ → EuclideanSpace ℝ (Fin 3)) (i : Fin NΔ) (j : Fin Nc) : ℂ :=
  imagingFunctional3D ℓ Bset M (cGrid j) (probingCurve η s0 t0 (cGrid j) + shifts i)

/-- Unfolding identity for `practicalEstimatorMatrix`. -/
theorem practicalEstimatorMatrix_def {Nc NΔ : ℕ} (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (η : ℝ) (s0 : EuclideanSpace ℝ (Fin 2)) (t0 : ℝ) (cGrid : Fin Nc → ℝ)
    (shifts : Fin NΔ → EuclideanSpace ℝ (Fin 3)) :
    practicalEstimatorMatrix ℓ Bset M η s0 t0 cGrid shifts = fun i j ↦
      imagingFunctional3D ℓ Bset M (cGrid j) (probingCurve η s0 t0 (cGrid j) + shifts i) := by
  ext i j; rw [practicalEstimatorMatrix]

/-- Pointwise unfolding identity for `practicalEstimatorMatrix`. -/
@[simp, grind =] theorem practicalEstimatorMatrix_apply {Nc NΔ : ℕ} (ℓ : ℝ) (Bset : Set ℝ)
    (M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℂ)
    (η : ℝ) (s0 : EuclideanSpace ℝ (Fin 2)) (t0 : ℝ) (cGrid : Fin Nc → ℝ)
    (shifts : Fin NΔ → EuclideanSpace ℝ (Fin 3)) (i : Fin NΔ) (j : Fin Nc) :
    practicalEstimatorMatrix ℓ Bset M η s0 t0 cGrid shifts i j =
      imagingFunctional3D ℓ Bset M (cGrid j) (probingCurve η s0 t0 (cGrid j) + shifts i) := by
  rw [practicalEstimatorMatrix]

/-- Row-wise spatial variance $F_j = N_\Delta^{-1} \sum_{i=1}^{N_\Delta} |\mathcal{K}_{i,j}^2|$
of the practical imaging matrix. -/
def practicalEstimatorRowVar {Nc NΔ : ℕ} (K : Fin NΔ → Fin Nc → ℂ) (j : Fin Nc) : ℝ :=
  (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ, ‖K i j ^ 2‖

/-- Unfolding identity for `practicalEstimatorRowVar`. -/
theorem practicalEstimatorRowVar_def {Nc NΔ : ℕ} (K : Fin NΔ → Fin Nc → ℂ) :
    practicalEstimatorRowVar K = fun j ↦ (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ, ‖K i j ^ 2‖ := by
  ext j; rw [practicalEstimatorRowVar]

/-- Pointwise unfolding identity for `practicalEstimatorRowVar`. -/
@[simp, grind =] theorem practicalEstimatorRowVar_apply {Nc NΔ : ℕ} (K : Fin NΔ → Fin Nc → ℂ)
    (j : Fin Nc) : practicalEstimatorRowVar K j = (NΔ : ℝ)⁻¹ * ∑ i : Fin NΔ, ‖K i j ^ 2‖ := by
  rw [practicalEstimatorRowVar]

/-- Nonnegativity of `practicalEstimatorRowVar`. -/
theorem practicalEstimatorRowVar_nonneg {Nc NΔ : ℕ} (K : Fin NΔ → Fin Nc → ℂ) (j : Fin Nc) :
    0 ≤ practicalEstimatorRowVar K j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Repaired $c_j^4$-normalized row-wise spatial variance
$\widetilde{F}_j = c_j^4 N_\Delta^{-1} \sum_{i=1}^{N_\Delta} |\mathcal{K}_{i,j}^2|$
matching the unique global maximizer at $c^\star$ in `SpeckleVarianceEstimator.lean`. -/
def normalizedPracticalRowVar {Nc NΔ : ℕ} (cGrid : Fin Nc → ℝ) (K : Fin NΔ → Fin Nc → ℂ)
    (j : Fin Nc) : ℝ :=
  (cGrid j) ^ 4 * practicalEstimatorRowVar K j

/-- Unfolding identity for `normalizedPracticalRowVar`. -/
theorem normalizedPracticalRowVar_def {Nc NΔ : ℕ} (cGrid : Fin Nc → ℝ)
    (K : Fin NΔ → Fin Nc → ℂ) :
    normalizedPracticalRowVar cGrid K = fun j ↦ (cGrid j) ^ 4 * practicalEstimatorRowVar K j := by
  ext j; rw [normalizedPracticalRowVar]

/-- Pointwise unfolding identity for `normalizedPracticalRowVar`. -/
@[simp, grind =] theorem normalizedPracticalRowVar_apply {Nc NΔ : ℕ} (cGrid : Fin Nc → ℝ)
    (K : Fin NΔ → Fin Nc → ℂ) (j : Fin Nc) :
    normalizedPracticalRowVar cGrid K j = (cGrid j) ^ 4 * practicalEstimatorRowVar K j := by
  rw [normalizedPracticalRowVar]

/-- Nonnegativity of `normalizedPracticalRowVar`. -/
theorem normalizedPracticalRowVar_nonneg {Nc NΔ : ℕ} (cGrid : Fin Nc → ℝ)
    (K : Fin NΔ → Fin Nc → ℂ) (j : Fin Nc) : 0 ≤ normalizedPracticalRowVar cGrid K j :=
  mul_nonneg (by positivity) (practicalEstimatorRowVar_nonneg K j)

/-- Practical speed-of-sound estimator argmax criterion $j^\star = \mathrm{argmax}_j |F_j|$. -/
def IsPracticalSpeedArgmax {Nc : ℕ} (F : Fin Nc → ℝ) (jStar : Fin Nc) : Prop :=
  ∀ j : Fin Nc, |F j| ≤ |F jStar|

/-- Unfolding identity for `IsPracticalSpeedArgmax`. -/
theorem isPracticalSpeedArgmax_def {Nc : ℕ} (F : Fin Nc → ℝ) (jStar : Fin Nc) :
    IsPracticalSpeedArgmax F jStar = (∀ j : Fin Nc, |F j| ≤ |F jStar|) := by
  rw [IsPracticalSpeedArgmax]

/-- Logical equivalence unfolding `IsPracticalSpeedArgmax`. -/
@[simp, grind =] theorem isPracticalSpeedArgmax_iff {Nc : ℕ} {F : Fin Nc → ℝ} {jStar : Fin Nc} :
    IsPracticalSpeedArgmax F jStar ↔ ∀ j : Fin Nc, |F j| ≤ |F jStar| := by
  rw [IsPracticalSpeedArgmax]

/-- Existence of a maximizer `IsPracticalSpeedArgmax` for any nonempty discrete speed grid
$N_c > 0$. -/
theorem exists_isPracticalSpeedArgmax {Nc : ℕ} (hNc : 0 < Nc) (F : Fin Nc → ℝ) :
    ∃ jStar : Fin Nc, IsPracticalSpeedArgmax F jStar := by
  obtain ⟨jStar, _, hjStar⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin Nc))
    (fun j ↦ |F j|) ⟨⟨0, hNc⟩, Finset.mem_univ _⟩
  exact ⟨jStar, fun j ↦ hjStar j (Finset.mem_univ j)⟩

/-- **Deterministic discrete speed-grid recovery**: if the discrete score `F j` stays within
$\delta$ of an objective `J` whose value at every grid point outside $[c^\star - \Delta c,
c^\star + \Delta c]$ trails the best grid point by strictly more than $2\delta$, then any
maximizer `jStar` of `|F j|` recovers $c^\star$ within grid step $\Delta c = (c_{\max} -
c_{\min}) / N_c$. -/
theorem practicalSpeedGrid_recovery {cMin cMax cStar δ : ℝ} {Nc : ℕ} (hNc : 0 < Nc)
    (hc : cStar ∈ Icc cMin cMax) {F : Fin Nc → ℝ} (hF_nn : ∀ j, 0 ≤ F j)
    {J : ℝ → ℝ} (hFJ : ∀ j, |F j - J (uniformSpeedGrid cMin cMax Nc j)| ≤ δ)
    (hgap : ∀ j0 : Fin Nc,
      |cStar - uniformSpeedGrid cMin cMax Nc j0| ≤ (cMax - cMin) / Nc →
      ∀ j : Fin Nc, (cMax - cMin) / Nc < |cStar - uniformSpeedGrid cMin cMax Nc j| →
      J (uniformSpeedGrid cMin cMax Nc j) + 2 * δ < J (uniformSpeedGrid cMin cMax Nc j0))
    {jStar : Fin Nc} (hjStar : IsPracticalSpeedArgmax F jStar) :
    |cStar - uniformSpeedGrid cMin cMax Nc jStar| ≤ (cMax - cMin) / Nc := by
  obtain ⟨j0, hj0⟩ := exists_uniformSpeedGrid_dist_le hNc hc
  by_contra hfar
  push Not at hfar
  have h1 := hgap j0 hj0 jStar hfar
  have h2 := abs_le.mp (hFJ jStar)
  have h3 := abs_le.mp (hFJ j0)
  have hmax : F j0 ≤ F jStar := by
    simpa only [abs_of_nonneg (hF_nn j0), abs_of_nonneg (hF_nn jStar)] using hjStar j0
  linarith

/-- **Probabilistic discrete speed-grid recovery**: under an $L^2(P)$ concentration bound on
`F j` around a peaked continuous objective `J`, any empirical maximizer `jStar` satisfies
$|c^\star - c_{j^\star}| \le \Delta c$ with probability at least $1 - \delta^{-2} \sum_j
\mathbb{E}[|F_j - J(c_j)|^2]$. -/
theorem practicalSpeedGrid_recovery_prob {cMin cMax cStar δ : ℝ} {Nc : ℕ} (hNc : 0 < Nc)
    (hδ : 0 < δ) (hc : cStar ∈ Icc cMin cMax)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Fin Nc → Ω → ℝ} (hF_meas : ∀ j, Measurable (F j)) (hF_nn : ∀ j ϖ, 0 ≤ F j ϖ)
    {J : ℝ → ℝ}
    (hFJ_int : ∀ j, Integrable (fun ϖ ↦ (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2) P)
    (hgap : ∀ j0 : Fin Nc,
      |cStar - uniformSpeedGrid cMin cMax Nc j0| ≤ (cMax - cMin) / Nc →
      ∀ j : Fin Nc, (cMax - cMin) / Nc < |cStar - uniformSpeedGrid cMin cMax Nc j| →
      J (uniformSpeedGrid cMin cMax Nc j) + 2 * δ < J (uniformSpeedGrid cMin cMax Nc j0)) :
    1 - (δ ^ 2)⁻¹ * ∑ j : Fin Nc,
        ∫ ϖ, (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2 ∂P ≤
      P.real {ϖ | ∀ jStar : Fin Nc, IsPracticalSpeedArgmax (fun j ↦ F j ϖ) jStar →
        |cStar - uniformSpeedGrid cMin cMax Nc jStar| ≤ (cMax - cMin) / Nc} := by
  let E : Fin Nc → Set Ω := fun j ↦ {ϖ | δ < |F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)|}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
    measurableSet_lt measurable_const (((hF_meas j).sub measurable_const).norm)
  have hmarkov : ∀ j, P.real (E j) ≤
      (δ ^ 2)⁻¹ * ∫ ϖ, (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2 ∂P := fun j ↦ by
    have hle : δ ^ 2 * P.real (E j) ≤
        ∫ ϖ, (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2 ∂P := by
      have hind := integral_indicator_const (μ := P) (δ ^ 2) (hE_meas j)
      rw [smul_eq_mul, mul_comm] at hind
      rw [← hind]
      refine integral_mono ((integrable_const (δ ^ 2)).indicator (hE_meas j)) (hFJ_int j)
        fun ϖ ↦ ?_
      by_cases hϖ : ϖ ∈ E j
      · simp only [Set.indicator_of_mem hϖ]
        have hlt : δ ≤ |F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)| := le_of_lt hϖ
        simpa [sq_abs] using pow_le_pow_left₀ hδ.le hlt 2
      · simp only [Set.indicator_of_notMem hϖ]; positivity
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hδ)).mpr hle
  have hU_meas : MeasurableSet (⋃ j : Fin Nc, E j) := MeasurableSet.iUnion hE_meas
  have hsub : (⋃ j : Fin Nc, E j)ᶜ ⊆
      {ϖ | ∀ jStar : Fin Nc, IsPracticalSpeedArgmax (fun j ↦ F j ϖ) jStar →
        |cStar - uniformSpeedGrid cMin cMax Nc jStar| ≤ (cMax - cMin) / Nc} :=
    fun ϖ hϖ jStar hjS ↦ by
    have hgood : ∀ j, |F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)| ≤ δ := fun j ↦ by
      by_contra hbad
      push Not at hbad
      exact hϖ (mem_iUnion.mpr ⟨j, hbad⟩)
    exact practicalSpeedGrid_recovery hNc hc (fun j ↦ hF_nn j ϖ) hgood hgap hjS
  have hU_le : P.real (⋃ j : Fin Nc, E j) ≤
      (δ ^ 2)⁻¹ * ∑ j : Fin Nc, ∫ ϖ, (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2 ∂P := by
    have h1 : P (⋃ j : Fin Nc, E j) ≤ ∑ j : Fin Nc, P (E j) := by
      simpa only [tsum_fintype] using measure_iUnion_le E
    have h2 : P.real (⋃ j : Fin Nc, E j) ≤ ∑ j : Fin Nc, P.real (E j) := by
      simp_rw [measureReal_def, ← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (E j))]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P (E j)) h1
    calc P.real (⋃ j : Fin Nc, E j) ≤ ∑ j : Fin Nc, P.real (E j) := h2
      _ ≤ ∑ j : Fin Nc, (δ ^ 2)⁻¹ *
            ∫ ϖ, (F j ϖ - J (uniformSpeedGrid cMin cMax Nc j)) ^ 2 ∂P :=
          Finset.sum_le_sum fun j _ ↦ hmarkov j
      _ = _ := by rw [← Finset.mul_sum]
  have hcomp_eq : P.real (⋃ j : Fin Nc, E j)ᶜ = 1 - P.real (⋃ j : Fin Nc, E j) := by
    rw [measureReal_compl hU_meas, probReal_univ]
  have hmono : P.real (⋃ j : Fin Nc, E j)ᶜ ≤
      P.real {ϖ | ∀ jStar : Fin Nc, IsPracticalSpeedArgmax (fun j ↦ F j ϖ) jStar →
        |cStar - uniformSpeedGrid cMin cMax Nc jStar| ≤ (cMax - cMin) / Nc} :=
    measureReal_mono hsub
  linarith

end Papers.arxiv_2505_07566

end
