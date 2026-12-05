module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.TrajectoryBounds

/-!
# Main DAMA Convergence Theorem and Repaired Scaling Coefficients

Formalization of **Theorem 1 (Main result)** (`\label{main:theorem:main}`, `Part_I_Arxiv.tex`,
Section 3.3, lines 1623–1663) of `arXiv:2512.13920v1`: explicit non-asymptotic two-time-scale
convergence rate bounds for Algorithm 4 (**DAMA**) combining the expectation-domain trajectory
potential, coupled-error, and centroid/increment **GRACE** variance bounds, together with
repaired scaling parameters and small-batch literal matching.

## Main declarations

* `paperA'`, `paperB'`, `paperC'`, `paperD'`, `paperE'`, `paperF'`: literal Theorem 1 auxiliary
  parameters `\eqref{1651}`–`\eqref{1660}` of `Part_I_Arxiv.tex`.
* `repairedA'`, `repairedB'`, `repairedC'`, `repairedD'`, `repairedF'`: repaired auxiliary
  parameters restoring the `(1 + b * K * barBeta p β)` scaling on consensus/gradient-tracking
  terms and the missing `μy ^ 2` stepsize factor on `d'`.
* `sum_grace_centroid_damaRun_le`, `sum_grace_increment_damaRun_le`: finite-horizon
  expectation-domain centroid and increment **GRACE** variance bounds along `damaStochasticRun`.
* `dama_convergence_explicit`, `main_theorem_dama`, `main_theorem_dama_of_exists_lt`,
  `main_theorem_dama_paper_regime`: explicit, repaired, `∃ x y, J x y < P(x)`, and small-batch
  (`b * K * barBeta ≤ 1`, `μy ≤ 1`) Theorem 1 convergence bounds under standard Lean axioms.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.3, lines 1623–1663): Theorem 1 and
  parameter definitions `\eqref{1644}`–`\eqref{1660}`.

## Formalization Notes

* Section 3.3, lines 1633–1660 (`arXiv:2512.13920v1`): literal Theorem 1 scales `a', b', c', d',
  f'` by an extra `(b * K * barBeta)⁻¹`
  (sending consensus/gradient-tracking terms to `O(1/b) → 0` as `b → ∞`, refuted in
  `Theorem1Witnesses.lean` by `main_theorem_dama_unscaled_counterexample`) and omits `μy²` in
  `κ² (d' + e') σ²` (dimensional mismatch relative to `b' μy² σ² / T` and Table 2). Line 1648
  also prints `\lambda_a = max{\lambda_{a_x}, \lambda_{b_x}}` for
  `max{\lambda_{a_x}, \lambda_{a_y}}` (`lamMaxA`).
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Theorem 1 Auxiliary Parameters & Repaired Scaling Coefficients -/

section Parameters

variable {K d₁ d₂ : ℕ}

/-- Literal Theorem 1 parameter `a'` (`\eqref{1651}`, `Part_I_Arxiv.tex:1651`). -/
def paperA' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  L_f ^ 2 * invLamMinBSq W M / ((b : ℝ) * (K : ℝ) * barBeta p β * (1 - ρ))

/-- Literal Theorem 1 parameter `b'` (`\eqref{1652}`, `Part_I_Arxiv.tex:1652`). -/
def paperB' (K b₀ b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
    ((b : ℝ) * (b₀ : ℝ) * (K : ℝ) * barBeta p β ^ 2 * (1 - ρ) ^ 2)

/-- Literal Theorem 1 parameter `c'` (`\eqref{1653}`, `Part_I_Arxiv.tex:1653`). -/
def paperC' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  L_f ^ 4 * lamMaxA W M ^ 2 * invLamMinBSq W M ^ 2 * betaPrime p β /
    ((b : ℝ) ^ 2 * (K : ℝ) * barBeta p β ^ 2 * (1 - ρ) ^ 2)

/-- Literal Theorem 1 parameter `d'` (`\eqref{1654}`, `Part_I_Arxiv.tex:1654`). -/
def paperD' (K B b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) (isOnline : Bool) : ℝ :=
  L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M /
    ((b : ℝ) * (K : ℝ) * barBeta p β * (1 - ρ) ^ 2) *
    (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ))

/-- Literal Theorem 1 parameter `e'` (`\eqref{1656}`, `Part_I_Arxiv.tex:1656-1658`). -/
def paperE' (K b₀ B b T : ℕ) (p β : ℝ) (isOnline : Bool) : ℝ :=
  ((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ + β ^ 2 / ((K : ℝ) * (b : ℝ) * barBeta p β) +
    p * onlineIndicator isOnline / ((K : ℝ) * (B : ℝ) * barBeta p β)

/-- Literal Theorem 1 parameter `f'` (`\eqref{1659}`, `Part_I_Arxiv.tex:1659`). -/
def paperF' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β : ℝ) : ℝ :=
  L_f ^ 2 * invLamMinBSq W M / ((b : ℝ) * (K : ℝ) * barBeta p β)

/-- Repaired Theorem 1 parameter `a'` restoring the `(1 + b K barBeta)` factor. -/
def repairedA' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperA' K b W M L_f p β ρ

/-- Repaired Theorem 1 parameter `b'` restoring the `(1 + b K barBeta)` factor. -/
def repairedB' (K b₀ b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperB' K b₀ b W M L_f p β ρ

/-- Repaired Theorem 1 parameter `c'` restoring the `(1 + b K barBeta)` factor. -/
def repairedC' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) : ℝ :=
  (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperC' K b W M L_f p β ρ

/-- Repaired Theorem 1 parameter `d'` restoring both `(1 + b K barBeta)` and `μy ^ 2`. -/
def repairedD' (K B b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f μy p β ρ : ℝ) (isOnline : Bool) : ℝ :=
  (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * (μy ^ 2 * paperD' K B b W M L_f p β ρ isOnline)

/-- Repaired Theorem 1 parameter `f'` restoring the `(1 + b K barBeta)` factor. -/
def repairedF' (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β : ℝ) : ℝ :=
  (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperF' K b W M L_f p β

theorem paperA'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    paperA' K b W M L_f p β ρ =
      L_f ^ 2 * invLamMinBSq W M / ((b : ℝ) * (K : ℝ) * barBeta p β * (1 - ρ)) := by rfl

theorem paperB'_def (K b₀ b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    paperB' K b₀ b W M L_f p β ρ =
      L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
        ((b : ℝ) * (b₀ : ℝ) * (K : ℝ) * barBeta p β ^ 2 * (1 - ρ) ^ 2) := by rfl

theorem paperC'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    paperC' K b W M L_f p β ρ =
      L_f ^ 4 * lamMaxA W M ^ 2 * invLamMinBSq W M ^ 2 * betaPrime p β /
        ((b : ℝ) ^ 2 * (K : ℝ) * barBeta p β ^ 2 * (1 - ρ) ^ 2) := by rfl

theorem paperD'_def (K B b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) (isOnline : Bool) :
    paperD' K B b W M L_f p β ρ isOnline =
      L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M /
        ((b : ℝ) * (K : ℝ) * barBeta p β * (1 - ρ) ^ 2) *
        (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) := by rfl

theorem paperE'_def (K b₀ B b T : ℕ) (p β : ℝ) (isOnline : Bool) :
    paperE' K b₀ B b T p β isOnline =
      ((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ +
        β ^ 2 / ((K : ℝ) * (b : ℝ) * barBeta p β) +
        p * onlineIndicator isOnline / ((K : ℝ) * (B : ℝ) * barBeta p β) := by rfl

theorem paperF'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β : ℝ) :
    paperF' K b W M L_f p β =
      L_f ^ 2 * invLamMinBSq W M / ((b : ℝ) * (K : ℝ) * barBeta p β) := by rfl

theorem repairedA'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    repairedA' K b W M L_f p β ρ =
      (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperA' K b W M L_f p β ρ := by rfl

theorem repairedB'_def (K b₀ b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    repairedB' K b₀ b W M L_f p β ρ =
      (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperB' K b₀ b W M L_f p β ρ := by rfl

theorem repairedC'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β ρ : ℝ) :
    repairedC' K b W M L_f p β ρ =
      (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperC' K b W M L_f p β ρ := by rfl

theorem repairedD'_def (K B b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f μy p β ρ : ℝ) (isOnline : Bool) :
    repairedD' K B b W M L_f μy p β ρ isOnline =
      (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * (μy ^ 2 * paperD' K B b W M L_f p β ρ isOnline) := by
  rfl

theorem repairedF'_def (K b : ℕ) (W : Matrix (Fin K) (Fin K) ℝ) (M : CombinationMatrices K d₁ d₂)
    (L_f p β : ℝ) :
    repairedF' K b W M L_f p β =
      (1 + (b : ℝ) * (K : ℝ) * barBeta p β) * paperF' K b W M L_f p β := by rfl

/-- Joint nonnegativity of the literal and repaired Theorem 1 auxiliary parameters. -/
theorem paper_coeffs_nonneg [NeZero d₁] {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    {p β ρ : ℝ} (hp : 0 ≤ p) (hBar : 0 < barBeta p β) (hρ : ρ < 1) (isOnline : Bool)
    {b₀ B b T : ℕ} (L_f μy : ℝ) :
    0 ≤ paperA' K b W M L_f p β ρ ∧ 0 ≤ paperB' K b₀ b W M L_f p β ρ ∧
      0 ≤ paperC' K b W M L_f p β ρ ∧ 0 ≤ paperD' K B b W M L_f p β ρ isOnline ∧
      0 ≤ paperE' K b₀ B b T p β isOnline ∧ 0 ≤ paperF' K b W M L_f p β ∧
      0 ≤ repairedA' K b W M L_f p β ρ ∧ 0 ≤ repairedB' K b₀ b W M L_f p β ρ ∧
      0 ≤ repairedC' K b W M L_f p β ρ ∧ 0 ≤ repairedD' K B b W M L_f μy p β ρ isOnline ∧
      0 ≤ repairedF' K b W M L_f p β := by
  have hInv := invLamMinBSq_nonneg hM
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hβp : 0 ≤ betaPrime p β := by rw [betaPrime_def]; exact add_nonneg hp (sq_nonneg β)
  have hOn := onlineIndicator_nonneg isOnline
  have hA : 0 ≤ paperA' K b W M L_f p β ρ := by rw [paperA'_def]; positivity
  have hB : 0 ≤ paperB' K b₀ b W M L_f p β ρ := by rw [paperB'_def]; positivity
  have hC : 0 ≤ paperC' K b W M L_f p β ρ := by rw [paperC'_def]; positivity
  have hD : 0 ≤ paperD' K B b W M L_f p β ρ isOnline := by rw [paperD'_def]; positivity
  have hE : 0 ≤ paperE' K b₀ B b T p β isOnline := by rw [paperE'_def]; positivity
  have hF : 0 ≤ paperF' K b W M L_f p β := by rw [paperF'_def]; positivity
  have hScale : 0 ≤ 1 + (b : ℝ) * (K : ℝ) * barBeta p β := by positivity
  exact ⟨hA, hB, hC, hD, hE, hF, mul_nonneg hScale hA, mul_nonneg hScale hB, mul_nonneg hScale hC,
    mul_nonneg hScale (mul_nonneg (sq_nonneg _) hD), mul_nonneg hScale hF⟩

end Parameters

/-! ### 2. Finite-Horizon GRACE Trajectory Bounds -/

section GraceTrajectorySums

/-- Finite-horizon sum bound for primal and dual centroid **GRACE** errors along
`damaStochasticRun`. -/
theorem sum_grace_centroid_damaRun_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] [NeZero B] [NeZero b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let SxE := fun i ↦ ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
    let SyE := fun i ↦ ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
    let ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
      ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
    ∑ i ∈ Finset.range T, SxE i + ∑ i ∈ Finset.range T, SyE i ≤
      2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
        4 * (T : ℝ) * σ ^ 2 *
          (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
            β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) +
        (4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * ∑ i ∈ Finset.range T, ΔXY i := by
  dsimp only
  set s := damaRunState M gradXQ gradYQ μx μy β inp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set SxE := fun i ↦ ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set SyE := fun i ↦ ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
    ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
  have hSxT_nn : 0 ≤ SxE T := integral_nonneg fun _ ↦ sq_nonneg _
  have hSyT_nn : 0 ≤ SyE T := integral_nonneg fun _ ↦ sq_nonneg _
  have hsumX := sum_grace_centroid_error_le (K := K) (B := B) (b := b) (T := T)
    (onlineVarTerm := onlineIndicator isOnline * σ ^ 2) (σ := σ) (L_f := L_f)
    (sBar := SxE) (ΔXY := ΔXY) hBar hSxT_nn
    (fun i hi ↦ damaRun_centroid_grace_step_le_x hO hS hβ hi)
  have hsumY := sum_grace_centroid_error_le (K := K) (B := B) (b := b) (T := T)
    (onlineVarTerm := onlineIndicator isOnline * σ ^ 2) (σ := σ) (L_f := L_f)
    (sBar := SyE) (ΔXY := ΔXY) hBar hSyT_nn
    (fun i hi ↦ damaRun_centroid_grace_step_le_y hO hS hβ hi)
  have hinitX : SxE 0 ≤ σ ^ 2 / ((K : ℝ) * (b₀ : ℝ)) := damaRun_init_centroid_err_le_x hO hS
  have hinitY : SyE 0 ≤ σ ^ 2 / ((K : ℝ) * (b₀ : ℝ)) := damaRun_init_centroid_err_le_y hO hS
  have hp := hS.hp
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h1mp_le : 1 - p ≤ 1 := by linarith only [hp.1]
  have h1mβ_le : (1 - β) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
    have h1 : 1 - β ≤ 1 := by linarith only [hβ.1]
    nlinarith only [h0, h1]
  have hprod_le : (1 - p) * (1 - β) ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1mp_le (sq_nonneg _)).trans (by simpa only [one_mul] using h1mβ_le)
  have hSumΔ_nn : 0 ≤ ∑ i ∈ Finset.range T, ΔXY i :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hinit_bd : SxE 0 / barBeta p β + SyE 0 / barBeta p β ≤
      2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) := by
    have hs := add_le_add (div_le_div_of_nonneg_right hinitX hBar.le)
      (div_le_div_of_nonneg_right hinitY hBar.le)
    have heq : (σ ^ 2 / ((K : ℝ) * (b₀ : ℝ))) / barBeta p β +
        (σ ^ 2 / ((K : ℝ) * (b₀ : ℝ))) / barBeta p β =
        2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) := by ring
    linarith only [hs, heq]
  have hnoise_bd : 2 * (((T : ℝ) / barBeta p β) *
        (p * (onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ))) +
          2 * (1 - p) * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))))) ≤
      4 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
        β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by
    have hOn := onlineIndicator_nonneg isOnline
    have hBterm : 0 ≤ (T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline /
        ((B : ℝ) * (K : ℝ) * barBeta p β) := by
      have hp0 := hp.1; positivity
    have hbterm : 0 ≤ (T : ℝ) * σ ^ 2 * β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by
      positivity
    have hmul : (1 - p) * ((T : ℝ) * σ ^ 2 * β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) ≤
        (T : ℝ) * σ ^ 2 * β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1mp_le hbterm
    have heqL : 2 * (((T : ℝ) / barBeta p β) *
          (p * (onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ))) +
            2 * (1 - p) * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))))) =
        2 * ((T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β)) +
          4 * ((1 - p) * ((T : ℝ) * σ ^ 2 * β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β))) := by
      ring
    have heqR : 4 * (T : ℝ) * σ ^ 2 *
          (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
            β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) =
        4 * ((T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β)) +
          4 * ((T : ℝ) * σ ^ 2 * β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by
      ring
    linarith only [heqL, heqR, hBterm, hmul]
  have hΔ_bd : 2 * (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) / barBeta p β) *
        ∑ i ∈ Finset.range T, ΔXY i ≤
      (4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * ∑ i ∈ Finset.range T, ΔXY i := by
    have hcoeff_nn : 0 ≤ 4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by positivity
    have heq : 2 * (2 * (1 - p) * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) / barBeta p β) =
        ((1 - p) * (1 - β) ^ 2) * (4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by ring
    have h1 := mul_le_mul_of_nonneg_right hprod_le hcoeff_nn
    rw [one_mul, ← heq] at h1
    exact mul_le_mul_of_nonneg_right h1 hSumΔ_nn
  linarith only [hsumX, hsumY, hinit_bd, hnoise_bd, hΔ_bd]

/-- Finite-horizon sum bound for primal and dual **GRACE** estimator increments along
`damaStochasticRun`. -/
theorem sum_grace_increment_damaRun_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] [NeZero B] [NeZero b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ}
    {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let D := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 +
      ‖My (i + 1) ω - My i ω‖ ^ 2) ∂μ
    let ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
      ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
    ∑ i ∈ Finset.range T, D i ≤
      (4 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ)) +
        20 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) +
        24 * L_f ^ 2 * ∑ i ∈ Finset.range T, ΔXY i := by
  dsimp only
  set s := damaRunState M gradXQ gradYQ μx μy β inp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set SxA := fun i ↦ (K : ℝ)⁻¹ * ∫ ω,
    ‖Mx i ω - stackedGradX gradXJ (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set SyA := fun i ↦ (K : ℝ)⁻¹ * ∫ ω,
    ‖My i ω - stackedGradY gradYJ (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set Dx := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, ‖Mx (i + 1) ω - Mx i ω‖ ^ 2 ∂μ
  set Dy := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, ‖My (i + 1) ω - My i ω‖ ^ 2 ∂μ
  set D := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 +
    ‖My (i + 1) ω - My i ω‖ ^ 2) ∂μ
  set ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
    ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
  have hΔ_nn : ∀ i < T, 0 ≤ ΔXY i := fun i _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hOnline_nn : 0 ≤ onlineIndicator isOnline * σ ^ 2 :=
    mul_nonneg (onlineIndicator_nonneg isOnline) (sq_nonneg σ)
  have hSxT_nn : 0 ≤ SxA T := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hSyT_nn : 0 ≤ SyA T := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsumX := sum_grace_increment_le hS.hp hβ hBar hSxT_nn hOnline_nn hΔ_nn
    (fun i hi ↦ damaRun_agent_grace_step_le_x hO hS hβ hi)
    (fun i hi ↦ damaRun_increment_grace_step_le_x hO hS hi)
  have hsumY := sum_grace_increment_le hS.hp hβ hBar hSyT_nn hOnline_nn hΔ_nn
    (fun i hi ↦ damaRun_agent_grace_step_le_y hO hS hβ hi)
    (fun i hi ↦ damaRun_increment_grace_step_le_y hO hS hi)
  have hs_lp : ∀ i ≤ T, _ := fun i hi ↦ memLp_damaStochasticRun hO hS i hi
  have hD_eq : ∑ i ∈ Finset.range T, D i =
      ∑ i ∈ Finset.range T, Dx i + ∑ i ∈ Finset.range T, Dy i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiT : i < T := Finset.mem_range.mp hi
    have hx_lp : Integrable (fun ω ↦ ‖Mx (i + 1) ω - Mx i ω‖ ^ 2) μ :=
      integrable_norm_sq_of_memLp ((hs_lp (i + 1) hiT).2.2.2.2.1.sub (hs_lp i hiT.le).2.2.2.2.1)
    have hy_lp : Integrable (fun ω ↦ ‖My (i + 1) ω - My i ω‖ ^ 2) μ :=
      integrable_norm_sq_of_memLp ((hs_lp (i + 1) hiT).2.2.2.2.2.sub (hs_lp i hiT.le).2.2.2.2.2)
    dsimp only [D, Dx, Dy]; rw [integral_add hx_lp hy_lp, mul_add]
  have hinitX : SxA 0 ≤ σ ^ 2 / (b₀ : ℝ) := damaRun_init_agent_err_le_x hO hS
  have hinitY : SyA 0 ≤ σ ^ 2 / (b₀ : ℝ) := damaRun_init_agent_err_le_y hO hS
  have hp := hS.hp
  have hβp_nn : 0 ≤ betaPrime p β := by rw [betaPrime_def]; exact add_nonneg hp.1 (sq_nonneg β)
  have hinit_bd : (2 * betaPrime p β / barBeta p β) * SxA 0 +
      (2 * betaPrime p β / barBeta p β) * SyA 0 ≤
      (4 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hinitX hinitY)
      (by positivity : 0 ≤ 2 * betaPrime p β / barBeta p β)
    linarith only [hmul,
      show (2 * betaPrime p β / barBeta p β) * (SxA 0 + SyA 0) =
        (2 * betaPrime p β / barBeta p β) * SxA 0 +
          (2 * betaPrime p β / barBeta p β) * SyA 0 by ring,
      show (2 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ) + σ ^ 2 / (b₀ : ℝ)) =
        (4 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ)) by ring]
  have h1mp_le : 1 - p ≤ 1 := by linarith only [hp.1]
  have hnoise_bd : 2 * (5 * (T : ℝ) * (p * (onlineIndicator isOnline * σ ^ 2 / (B : ℝ)) +
        2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ)))) ≤
      20 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) := by
    have hOn := onlineIndicator_nonneg isOnline
    have hBterm : 0 ≤ (T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline / (B : ℝ) := by
      have hp0 := hp.1; positivity
    have hbterm : 0 ≤ (T : ℝ) * σ ^ 2 * β ^ 2 / (b : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1mp_le hbterm
    rw [one_mul] at hmul
    have heqL : 2 * (5 * (T : ℝ) * (p * (onlineIndicator isOnline * σ ^ 2 / (B : ℝ)) +
          2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ)))) =
        10 * ((T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline / (B : ℝ)) +
          20 * ((1 - p) * ((T : ℝ) * σ ^ 2 * β ^ 2 / (b : ℝ))) := by ring
    have heqR : 20 * (T : ℝ) * σ ^ 2 *
          (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) =
        20 * ((T : ℝ) * σ ^ 2 * p * onlineIndicator isOnline / (B : ℝ)) +
          20 * ((T : ℝ) * σ ^ 2 * β ^ 2 / (b : ℝ)) := by ring
    linarith only [heqL, heqR, hBterm, hmul]
  have hΔ_bd : 2 * ((2 + 10 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 *
        ∑ i ∈ Finset.range T, ΔXY i) ≤
      24 * L_f ^ 2 * ∑ i ∈ Finset.range T, ΔXY i := by
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    have h1mβ_le : (1 - β) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
      have h1 : 1 - β ≤ 1 := by linarith only [hβ.1]
      nlinarith only [h0, h1]
    have hprod_le : (1 - p) * (1 - β) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1mp_le (sq_nonneg _)).trans
        (by simpa only [one_mul] using h1mβ_le)
    have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos b)
    have hdiv_le : (1 - p) * (1 - β) ^ 2 / (b : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hprod_le.trans hb_ge1) (by positivity)
    have hSumΔ_nn : 0 ≤ ∑ i ∈ Finset.range T, ΔXY i :=
      Finset.sum_nonneg fun i hi ↦ hΔ_nn i (Finset.mem_range.mp hi)
    have hc : 2 * (2 + 10 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) ≤ 24 := by
      rw [show 10 * (1 - p) * (1 - β) ^ 2 / (b : ℝ) =
        10 * ((1 - p) * (1 - β) ^ 2 / (b : ℝ)) by ring]
      linarith only [hdiv_le]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg L_f)) hSumΔ_nn
    linarith only [hm]
  linarith only [hD_eq, hsumX, hsumY, hinit_bd, hnoise_bd, hΔ_bd]

end GraceTrajectorySums

/-! ### 3. Main Convergence Theorem, Repaired Scaling, and Small-Batch Regime -/

section MainTheorems

private lemma dama_convergence_algebra {K b₀ B b T : ℕ} [NeZero K] [NeZero b₀] [NeZero B]
    [NeZero b] [NeZero T] {μx μy β p L_f ν σ ρ QPi invB lamA Gp0 Δc0 ζ₀Sq
    sumG sumMcx sumMcy sumC sumD sumΔXY sumSxE sumSyE : ℝ}
    (hρ : ρ < 1) (hLf : 0 < L_f) (hνLf : ν ≤ L_f) (hν : 0 < ν)
    (hp : 0 ≤ p) (hBar : 0 < barBeta p β) (isOnline : Bool)
    (hQPi_nn : 0 ≤ QPi) (hInvB_nn : 0 ≤ invB)
    (hsumΔ_nn : 0 ≤ sumΔXY) (hsumMcx_nn : 0 ≤ sumMcx) (hsumMcy_nn : 0 ≤ sumMcy)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_Lf : μy ≤ 1 / (4 * L_f))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (hCoup : 768 * QPi * invB * lamA ^ 2 * L_f ^ 2 * μy ^ 2 ≤ (1 - ρ) ^ 2)
    (hBatch : 96 * L_f ^ 2 * μy ^ 2 ≤ (b : ℝ) * (K : ℝ) * barBeta p β)
    (hGrad : (μx / 4) * sumG + (μx / 8) * sumMcx +
      (3 / 2 * conditionNumber L_f ν ^ 2 * μx) * sumMcy ≤
      Gp0 + (12 * conditionNumber L_f ν ^ 2 * (μx / μy)) * Δc0 +
        14 * conditionNumber L_f ν ^ 2 * μx * L_f ^ 2 * sumC +
        12 * conditionNumber L_f ν ^ 2 * μx * (sumSxE + sumSyE))
    (hCoup1 : sumC ≤ QPi * (2 / (1 - ρ)) * invB * μy ^ 2 * ζ₀Sq +
      QPi * (4 / (1 - ρ) ^ 2) * invB * lamA ^ 2 * μy ^ 2 * sumD)
    (hCoup2 : sumΔXY ≤ (μx ^ 2 * sumMcx + μy ^ 2 * sumMcy) +
      QPi * (8 / (1 - ρ)) * invB * μy ^ 2 * ζ₀Sq +
      QPi * (16 / (1 - ρ) ^ 2) * invB * lamA ^ 2 * μy ^ 2 * sumD)
    (hGraceC : sumSxE + sumSyE ≤
      2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
        4 * (T : ℝ) * σ ^ 2 *
          (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
            β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) +
        (4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * sumΔXY)
    (hGraceD : sumD ≤
      (4 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ)) +
        20 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) +
        24 * L_f ^ 2 * sumΔXY) :
    (1 / (T : ℝ)) * sumG ≤
      4 * Gp0 / ((T : ℝ) * μx) + 48 * conditionNumber L_f ν ^ 2 * Δc0 / ((T : ℝ) * μy) +
        (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * conditionNumber L_f ν ^ 2 * QPi *
          (L_f ^ 2 * invB / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ) +
        (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * conditionNumber L_f ν ^ 2 * QPi *
          (L_f ^ 2 * lamA ^ 2 * invB * betaPrime p β /
            ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ) +
        conditionNumber L_f ν ^ 2 *
          ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi *
            (L_f ^ 2 * lamA ^ 2 * invB / (1 - ρ) ^ 2) *
            (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 +
            192 * paperE' K b₀ B b T p β isOnline) * σ ^ 2 := by
  set κ := conditionNumber L_f ν
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have h1mρ_sq : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos h1mρ
  have hκ1 : 1 ≤ κ := by dsimp [κ]; rw [conditionNumber_def, one_le_div hν]; exact hνLf
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith only [hκ1]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hbKβ_pos : 0 < (b : ℝ) * (K : ℝ) * barBeta p β := by positivity
  have hμxy : μx ≤ μy := by
    have h1 : μx ≤ μy / 32 := hμx_le.trans
      (div_le_div_of_nonneg_left hμy_pos.le (by positivity) (by nlinarith only [hκ2]))
    linarith only [h1, hμy_pos]
  have hOn_nn : 0 ≤ onlineIndicator isOnline := onlineIndicator_nonneg isOnline
  have hβp_nn : 0 ≤ betaPrime p β := by rw [betaPrime_def]; exact add_nonneg hp (sq_nonneg β)
  set Vnoise : ℝ := p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)
  set Dconst : ℝ := (4 * betaPrime p β / barBeta p β) * (σ ^ 2 / (b₀ : ℝ)) +
    20 * (T : ℝ) * σ ^ 2 * Vnoise
  set cZ : ℝ := QPi * (2 / (1 - ρ)) * invB * μy ^ 2
  set cD : ℝ := QPi * (4 / (1 - ρ) ^ 2) * invB * lamA ^ 2 * μy ^ 2
  set sumMcSq : ℝ := μx ^ 2 * sumMcx + μy ^ 2 * sumMcy
  have hV_nn : 0 ≤ Vnoise := by positivity
  have hDconst_nn : 0 ≤ Dconst := by positivity
  have hcZ_nn : 0 ≤ cZ := by positivity
  have hcD_nn : 0 ≤ cD := by positivity
  have hC_raw : sumC ≤ cZ * ζ₀Sq + cD * sumD := by
    have heq1 : QPi * (2 / (1 - ρ)) * invB * μy ^ 2 * ζ₀Sq = cZ * ζ₀Sq := by rfl
    have heq2 : QPi * (4 / (1 - ρ) ^ 2) * invB * lamA ^ 2 * μy ^ 2 * sumD = cD * sumD := by rfl
    linarith only [hCoup1, heq1, heq2]
  have hΔ_raw : sumΔXY ≤ sumMcSq + 4 * cZ * ζ₀Sq + 4 * cD * sumD := by
    have heq1 : QPi * (8 / (1 - ρ)) * invB * μy ^ 2 * ζ₀Sq = 4 * cZ * ζ₀Sq := by
      dsimp [cZ]; ring
    have heq2 : QPi * (16 / (1 - ρ) ^ 2) * invB * lamA ^ 2 * μy ^ 2 * sumD = 4 * cD * sumD := by
      dsimp [cD]; ring
    linarith only [hCoup2, heq1, heq2]
  have hcD1 : 24 * cD * L_f ^ 2 ≤ 1 / 8 := by
    rw [show 24 * cD * L_f ^ 2 =
        (96 * QPi * invB * lamA ^ 2 * L_f ^ 2 * μy ^ 2) / (1 - ρ) ^ 2 by dsimp [cD]; ring,
      div_le_iff₀ h1mρ_sq]
    linarith only [hCoup]
  have hcD2 : 96 * cD * L_f ^ 2 ≤ 1 / 2 := by linarith only [hcD1]
  have hsumΔ_bd : sumΔXY ≤ 2 * sumMcSq + 8 * cZ * ζ₀Sq + 8 * cD * Dconst := by
    have hm := mul_le_mul_of_nonneg_left hGraceD (by positivity : 0 ≤ 4 * cD)
    have hself := mul_le_mul_of_nonneg_right hcD2 hsumΔ_nn
    linarith only [hΔ_raw, hm, hself]
  have hsumC_bd : sumC ≤ cZ * ζ₀Sq + cD * Dconst + (1 / 8) * sumΔXY := by
    have hm := mul_le_mul_of_nonneg_left hGraceD hcD_nn
    have hself := mul_le_mul_of_nonneg_right hcD1 hsumΔ_nn
    linarith only [hC_raw, hm, hself]
  set mFac : ℝ := 7 / 4 + 48 / ((b : ℝ) * (K : ℝ) * barBeta p β)
  have hmFac_nn : 0 ≤ mFac := by positivity
  have hCE_comb : 14 * κ ^ 2 * μx * L_f ^ 2 * sumC +
      12 * κ ^ 2 * μx * (sumSxE + sumSyE) ≤
      12 * κ ^ 2 * μx * (2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
        4 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
          β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β))) +
        (28 + 384 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * μx * L_f ^ 2 *
          (cZ * ζ₀Sq + cD * Dconst) +
        κ ^ 2 * μx * L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * sumMcSq := by
    have h1 := mul_le_mul_of_nonneg_left hsumC_bd (by positivity : 0 ≤ 14 * κ ^ 2 * μx * L_f ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hGraceC (by positivity : 0 ≤ 12 * κ ^ 2 * μx)
    have h3 := mul_le_mul_of_nonneg_left hsumΔ_bd
      (by positivity : 0 ≤ κ ^ 2 * μx * L_f ^ 2 * mFac)
    have heqA : 14 * κ ^ 2 * μx * L_f ^ 2 * (cZ * ζ₀Sq + cD * Dconst + (1 / 8) * sumΔXY) +
        12 * κ ^ 2 * μx * (4 * L_f ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) * sumΔXY) =
        14 * κ ^ 2 * μx * L_f ^ 2 * (cZ * ζ₀Sq + cD * Dconst) +
          κ ^ 2 * μx * L_f ^ 2 * mFac * sumΔXY := by dsimp [mFac]; ring
    have heqB : 14 * κ ^ 2 * μx * L_f ^ 2 * (cZ * ζ₀Sq + cD * Dconst) +
        κ ^ 2 * μx * L_f ^ 2 * mFac * (2 * sumMcSq + 8 * cZ * ζ₀Sq + 8 * cD * Dconst) =
        (28 + 384 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * μx * L_f ^ 2 *
          (cZ * ζ₀Sq + cD * Dconst) +
          κ ^ 2 * μx * L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * sumMcSq := by
      dsimp [mFac]; ring
    linarith only [h1, h2, h3, heqA, heqB]
  have hLf_μy : L_f ^ 2 * μy ^ 2 ≤ 1 / 16 := by
    have h2 : 4 * L_f * μy ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at hμy_Lf
    have hsq : 16 * (L_f ^ 2 * μy ^ 2) ≤ 1 := by
      nlinarith only [h2, show 0 ≤ 1 + 4 * L_f * μy by positivity]
    linarith only [hsq]
  have hBatch' : 96 * L_f ^ 2 * μy ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) ≤ 1 :=
    (div_le_one hbKβ_pos).mpr hBatch
  have hMcCoeff : L_f ^ 2 * μy ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) ≤ 3 / 2 := by
    have heq : L_f ^ 2 * μy ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) =
        (7 / 2) * (L_f ^ 2 * μy ^ 2) +
          96 * L_f ^ 2 * μy ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by ring
    linarith only [heq, hLf_μy, hBatch']
  have hMcy_abs : κ ^ 2 * μx * L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
      (μy ^ 2 * sumMcy) ≤ (3 / 2 * κ ^ 2 * μx) * sumMcy := by
    have heq : κ ^ 2 * μx * L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
        (μy ^ 2 * sumMcy) =
        (κ ^ 2 * μx * sumMcy) *
          (L_f ^ 2 * μy ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) := by ring
    have hm := mul_le_mul_of_nonneg_left hMcCoeff (by positivity : 0 ≤ κ ^ 2 * μx * sumMcy)
    linarith only [heq, hm]
  have hMcx_abs : κ ^ 2 * μx * L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
      (μx ^ 2 * sumMcx) ≤ (μx / 8) * sumMcx := by
    have h1 : 32 * κ ^ 2 * μx ≤ μy := by
      rw [le_div_iff₀ (by positivity)] at hμx_le; linarith only [hμx_le]
    have h2 : κ ^ 2 * μx ^ 2 ≤ μy ^ 2 / 32 := by nlinarith only [h1, hμxy, hμx_pos, hμy_pos]
    have h3 : (κ ^ 2 * μx ^ 2) *
        (L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) ≤
        (μy ^ 2 / 32) * (L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : (μy ^ 2 / 32) * (L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) =
        (L_f ^ 2 * μy ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) / 32 := by ring
    have h5 := mul_le_mul_of_nonneg_left (show κ ^ 2 * μx ^ 2 *
        (L_f ^ 2 * (7 / 2 + 96 / ((b : ℝ) * (K : ℝ) * barBeta p β))) ≤ 1 / 8 by
      linarith only [h3, h4, hMcCoeff]) (mul_nonneg hμx_pos.le hsumMcx_nn)
    linarith only [h5]
  have hMain_raw : (μx / 4) * sumG ≤ Gp0 + 12 * κ ^ 2 * (μx / μy) * Δc0 +
      12 * κ ^ 2 * μx * (2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
        4 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
          β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β))) +
      (28 + 384 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * μx * L_f ^ 2 *
        (cZ * ζ₀Sq + cD * Dconst) := by
    dsimp only [sumMcSq] at hCE_comb
    rw [mul_add] at hCE_comb
    linarith only [hGrad, hCE_comb, hMcy_abs, hMcx_abs]
  have hScaled := mul_le_mul_of_nonneg_left hMain_raw (by positivity : 0 ≤ 4 / ((T : ℝ) * μx))
  have hL_eq : (4 / ((T : ℝ) * μx)) * ((μx / 4) * sumG) = (1 / (T : ℝ)) * sumG := by
    field_simp [hT_pos.ne', hμx_pos.ne']
  have hT1 : (4 / ((T : ℝ) * μx)) * Gp0 = 4 * Gp0 / ((T : ℝ) * μx) := by ring
  have hT2 : (4 / ((T : ℝ) * μx)) * (12 * κ ^ 2 * (μx / μy) * Δc0) =
      48 * κ ^ 2 * Δc0 / ((T : ℝ) * μy) := by
    field_simp [hT_pos.ne', hμx_pos.ne', hμy_pos.ne']; ring
  have hT3 : (4 / ((T : ℝ) * μx)) *
      ((28 + 384 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * μx * L_f ^ 2 * (cZ * ζ₀Sq)) =
      (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
        (L_f ^ 2 * invB / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ) := by
    dsimp [cZ]; field_simp [hT_pos.ne', hμx_pos.ne', h1mρ.ne', hbKβ_pos.ne']; ring
  have hT4 : (4 / ((T : ℝ) * μx)) *
      ((28 + 384 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * μx * L_f ^ 2 * (cD * Dconst)) =
      (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
        (L_f ^ 2 * lamA ^ 2 * invB * betaPrime p β / ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) *
        μy ^ 2 * σ ^ 2 / (T : ℝ) +
      κ ^ 2 * ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi *
        (L_f ^ 2 * lamA ^ 2 * invB / (1 - ρ) ^ 2) *
        (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2) * σ ^ 2 := by
    dsimp [cD, Dconst, Vnoise]
    field_simp [hT_pos.ne', hμx_pos.ne', h1mρ_sq.ne', hbKβ_pos.ne', hb₀_pos.ne',
      hBar.ne', hB_pos.ne', hb_pos.ne']
    ring
  have hT5 : (4 / ((T : ℝ) * μx)) * (12 * κ ^ 2 * μx *
      (2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
        4 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
          β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)))) ≤
      κ ^ 2 * (192 * paperE' K b₀ B b T p β isOnline) * σ ^ 2 := by
    rw [paperE'_def]
    have hFirst : (96 : ℝ) * κ ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β * (T : ℝ)) ≤
        192 * κ ^ 2 * σ ^ 2 * ((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ := by
      have heq1 : 192 * κ ^ 2 * σ ^ 2 * ((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ =
          192 * κ ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β * (T : ℝ)) := by
        field_simp [hb₀_pos.ne', hBar.ne', hK_pos.ne', hT_pos.ne']
      rw [heq1]
      have hks : 0 ≤ κ ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg κ) (sq_nonneg σ)
      exact div_le_div_of_nonneg_right (by linarith only [hks]) (by positivity)
    have hEqL : (4 / ((T : ℝ) * μx)) * (12 * κ ^ 2 * μx *
        (2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β) +
          4 * (T : ℝ) * σ ^ 2 * (p * onlineIndicator isOnline / ((B : ℝ) * (K : ℝ) * barBeta p β) +
            β ^ 2 / ((b : ℝ) * (K : ℝ) * barBeta p β)))) =
        96 * κ ^ 2 * σ ^ 2 / ((b₀ : ℝ) * (K : ℝ) * barBeta p β * (T : ℝ)) +
          192 * κ ^ 2 * σ ^ 2 * (β ^ 2 / ((K : ℝ) * (b : ℝ) * barBeta p β) +
            p * onlineIndicator isOnline / ((K : ℝ) * (B : ℝ) * barBeta p β)) := by
      field_simp [hT_pos.ne', hμx_pos.ne', hb₀_pos.ne', hK_pos.ne', hBar.ne',
        hB_pos.ne', hb_pos.ne']
      ring
    have hEqR : κ ^ 2 * (192 * (((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ +
        β ^ 2 / ((K : ℝ) * (b : ℝ) * barBeta p β) +
        p * onlineIndicator isOnline / ((K : ℝ) * (B : ℝ) * barBeta p β))) * σ ^ 2 =
        192 * κ ^ 2 * σ ^ 2 * ((b₀ : ℝ) * barBeta p β * (K : ℝ) * (T : ℝ))⁻¹ +
          192 * κ ^ 2 * σ ^ 2 * (β ^ 2 / ((K : ℝ) * (b : ℝ) * barBeta p β) +
            p * onlineIndicator isOnline / ((K : ℝ) * (B : ℝ) * barBeta p β)) := by ring
    linarith only [hEqL, hEqR, hFirst]
  linarith only [hScaled, hL_eq, hT1, hT2, hT3, hT4, hT5]

/-- Explicit non-asymptotic finite-horizon convergence rate bound for Algorithm 4 (**DAMA**)
with explicit integer constants (`\label{main:theorem:main}`, `Part_I_Arxiv.tex:1623-1663`). -/
theorem dama_convergence_explicit {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b T : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂] [NeZero b₀] [NeZero B] [NeZero b]
    [NeZero T] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hM : CombinationMatrixAssumption W M) (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1)
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f ν σ : ℝ} {isOnline : Bool} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hCost : CostFunctionAssumption J gx gy ν) (hνLf : ν ≤ L_f)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (hCoup : 768 * qPiFactor W M Sx Sy * invLamMinBSq W M * lamMaxA W M ^ 2 * L_f ^ 2 * μy ^ 2 ≤
      (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2)
    (hBatch : 96 * L_f ^ 2 * μy ^ 2 ≤ (b : ℝ) * (K : ℝ) * barBeta p β) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    (1 / (T : ℝ)) * ∑ i ∈ Finset.range T,
        ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
          (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ)) ≤
      4 * (∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ) / ((T : ℝ) * μx) +
        48 * conditionNumber L_f ν ^ 2 *
          (∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ) /
          ((T : ℝ) * μy) +
        (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * conditionNumber L_f ν ^ 2 *
          qPiFactor W M Sx Sy * (L_f ^ 2 * invLamMinBSq W M / (1 - max ‖Sx.T‖ ‖Sy.T‖)) *
          μy ^ 2 * (∫ ω, sampleInitDisagreement M
            (damaRunMx M gradXQ gradYQ μx μy β inp 0 ω)
            (damaRunMy M gradXQ gradYQ μx μy β inp 0 ω) ∂μ) / (T : ℝ) +
        (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * conditionNumber L_f ν ^ 2 *
          qPiFactor W M Sx Sy *
          (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
            ((b₀ : ℝ) * barBeta p β * (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2)) * μy ^ 2 * σ ^ 2 /
          (T : ℝ) +
        conditionNumber L_f ν ^ 2 *
          ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * qPiFactor W M Sx Sy *
            (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2) *
            (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 +
            192 * paperE' K b₀ B b T p β isOnline) * σ ^ 2 := by
  dsimp only
  set s := damaRunState M gradXQ gradYQ μx μy β inp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set ρ := max ‖Sx.T‖ ‖Sy.T‖
  set κ := conditionNumber L_f ν
  set QPi := qPiFactor W M Sx Sy
  set invB := invLamMinBSq W M
  set lamA := lamMaxA W M
  set Gp0 := ∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ
  set Δc0 := ∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ
  set ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
  have hLf : 0 < L_f := ((localOracleAssumption_iff _ _ _ _ _ _ _).1 hO).2.1
  have hν : 0 < ν := ((costFunctionAssumption_iff J gx gy ν).1 hCost).1
  have hκ1 : 1 ≤ κ := by dsimp [κ]; rw [conditionNumber_def, one_le_div hν]; exact hνLf
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith only [hκ1]
  have hQPi_nn : 0 ≤ QPi := qPiFactor_nonneg W M Sx Sy
  have hInvB_nn : 0 ≤ invB := invLamMinBSq_nonneg hM
  have hμxy : μx ≤ μy := by
    have h1 : μx ≤ μy / 32 := hμx_le.trans
      (div_le_div_of_nonneg_left hμy_pos.le (by positivity) (by nlinarith only [hκ2]))
    linarith only [h1, hμy_pos]
  set C := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s i ω).x - consensusVec K (centroid (s i ω).x)‖ ^ 2 +
    ‖(s i ω).y - consensusVec K (centroid (s i ω).y)‖ ^ 2) ∂μ
  set D := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖Mx (i + 1) ω - Mx i ω‖ ^ 2 +
    ‖My (i + 1) ω - My i ω‖ ^ 2) ∂μ
  set McSq := fun i ↦ μx ^ 2 * ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ +
    μy ^ 2 * ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ
  set ΔXY := fun i ↦ (K : ℝ)⁻¹ * ∫ ω, (‖(s (i + 1) ω).x - (s i ω).x‖ ^ 2 +
    ‖(s (i + 1) ω).y - (s i ω).y‖ ^ 2) ∂μ
  set SxE := fun i ↦ ∫ ω, ‖centroidGradErrX gradXJ (Mx i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set SyE := fun i ↦ ∫ ω, ‖centroidGradErrY gradYJ (My i ω) (s i ω).x (s i ω).y‖ ^ 2 ∂μ
  set sumG := ∑ i ∈ Finset.range T,
    ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
      (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ))
  set sumMcx := ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (Mx i ω)‖ ^ 2 ∂μ
  set sumMcy := ∑ i ∈ Finset.range T, ∫ ω, ‖centroid (My i ω)‖ ^ 2 ∂μ
  set sumC := ∑ i ∈ Finset.range T, C i
  set sumD := ∑ i ∈ Finset.range T, D i
  set sumΔXY := ∑ i ∈ Finset.range T, ΔXY i
  set sumMcSq := ∑ i ∈ Finset.range T, McSq i
  set sumSxE := ∑ i ∈ Finset.range T, SxE i
  set sumSyE := ∑ i ∈ Finset.range T, SyE i
  have hsumMcSq : sumMcSq = μx ^ 2 * sumMcx + μy ^ 2 * sumMcy := by
    simp only [sumMcSq, sumMcx, sumMcy, McSq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsumΔ_nn : 0 ≤ sumΔXY :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hsumMcx_nn : 0 ≤ sumMcx := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsumMcy_nn : 0 ≤ sumMcy := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hGrad := sum_grad_sq_damaRun_le Sx Sy hO hS hM hgx hgy hCost hνLf hμx_pos hμy_pos
    hμy_le hμx_le
  have hCoupPair := sum_coupledError_damaRun_le hM Sx Sy hρ hO hS hgx hgy hμx_pos.le hμxy
  have hGraceC := sum_grace_centroid_damaRun_le hO hS hβ hBar
  have hGraceD := sum_grace_increment_damaRun_le hO hS hβ hBar
  exact dama_convergence_algebra hρ hLf hνLf hν hS.hp.1 hBar isOnline hQPi_nn hInvB_nn
    hsumΔ_nn hsumMcx_nn hsumMcy_nn hμx_pos hμy_pos (hμy_le.trans (min_le_left _ _))
    hμx_le hCoup hBatch hGrad hCoupPair.1 (hsumMcSq ▸ hCoupPair.2) hGraceC hGraceD

/-- Repaired **Theorem 1 (Main result)** (`\label{main:theorem:main}`,
`Part_I_Arxiv.tex:1623-1663`): explicit constant `122880 * max 1 (qPiFactor W M Sx Sy)` using
the repaired parameters `repairedA'`, `repairedB'`, `repairedC'`, `repairedD'`, `paperE'`, and
`repairedF'`. -/
theorem main_theorem_dama {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b T : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂] [NeZero b₀] [NeZero B] [NeZero b]
    [NeZero T] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hM : CombinationMatrixAssumption W M) (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1)
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f ν σ : ℝ} {isOnline : Bool} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hCost : CostFunctionAssumption J gx gy ν) (hνLf : ν ≤ L_f)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (hCoup : 768 * qPiFactor W M Sx Sy * invLamMinBSq W M * lamMaxA W M ^ 2 * L_f ^ 2 * μy ^ 2 ≤
      (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2)
    (hBatch : 96 * L_f ^ 2 * μy ^ 2 ≤ (b : ℝ) * (K : ℝ) * barBeta p β) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let ρ := max ‖Sx.T‖ ‖Sy.T‖
    let κ := conditionNumber L_f ν
    let Gp0 := ∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ
    let Δc0 := ∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ
    let ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
    (1 / (T : ℝ)) * ∑ i ∈ Finset.range T,
        ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
          (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ)) ≤
      122880 * max 1 (qPiFactor W M Sx Sy) *
        (Gp0 / ((T : ℝ) * μx) + κ ^ 2 * Δc0 / ((T : ℝ) * μy) +
          κ ^ 2 * (repairedA' K b W M L_f p β ρ + repairedC' K b W M L_f p β ρ * μy ^ 2 +
            repairedF' K b W M L_f p β) * μy ^ 2 * ζ₀Sq / (T : ℝ) +
          κ ^ 2 * repairedB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ) +
          κ ^ 2 * (repairedD' K B b W M L_f μy p β ρ isOnline +
            paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
  dsimp only
  have hexp := dama_convergence_explicit Sx Sy hM hρ hO hS hβ hBar hgx hgy hCost hνLf
    hμx_pos hμy_pos hμy_le hμx_le hCoup hBatch
  dsimp only at hexp
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set ρ := max ‖Sx.T‖ ‖Sy.T‖
  set κ := conditionNumber L_f ν
  set QPi := qPiFactor W M Sx Sy
  set QMax := max 1 QPi
  set Gp0 := ∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ
  set Δc0 := ∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ
  set ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hQMax_ge1 : 1 ≤ QMax := le_max_left 1 QPi
  have hQPi_le : QPi ≤ QMax := le_max_right 1 QPi
  have hQPi_nn : 0 ≤ QPi := qPiFactor_nonneg W M Sx Sy
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
  have hb₀_pos : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (NeZero.pos b₀)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hbKβ_pos : 0 < (b : ℝ) * (K : ℝ) * barBeta p β := by positivity
  have hGp0_nn : 0 ≤ Gp0 := integral_nonneg fun ω ↦ envelopeGap_nonneg hCost _
  have hΔc0_nn : 0 ≤ Δc0 := integral_nonneg fun ω ↦ dualSuboptGap_nonneg hCost _ _
  have hζ₀_nn : 0 ≤ ζ₀Sq :=
    integral_nonneg fun ω ↦ sampleInitDisagreement_nonneg M (Mx 0 ω) (My 0 ω)
  have hCoeffs := paper_coeffs_nonneg hM hS.hp.1 hBar hρ isOnline (b₀ := b₀) (B := B) (b := b)
    (T := T) L_f μy
  have hGp_le : 4 * Gp0 / ((T : ℝ) * μx) ≤
      122880 * QMax * (Gp0 / ((T : ℝ) * μx)) := by
    have hnn : 0 ≤ Gp0 / ((T : ℝ) * μx) := by positivity
    have heq : 4 * Gp0 / ((T : ℝ) * μx) = 4 * (Gp0 / ((T : ℝ) * μx)) := by ring
    nlinarith only [heq, hnn, hQMax_ge1]
  have hΔc_le : 48 * κ ^ 2 * Δc0 / ((T : ℝ) * μy) ≤
      122880 * QMax * (κ ^ 2 * Δc0 / ((T : ℝ) * μy)) := by
    have hnn : 0 ≤ κ ^ 2 * Δc0 / ((T : ℝ) * μy) := by positivity
    have heq : 48 * κ ^ 2 * Δc0 / ((T : ℝ) * μy) = 48 * (κ ^ 2 * Δc0 / ((T : ℝ) * μy)) := by ring
    nlinarith only [heq, hnn, hQMax_ge1]
  have hA_eq : (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
      (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) = repairedA' K b W M L_f p β ρ := by
    rw [repairedA'_def, paperA'_def]; field_simp [hbKβ_pos.ne', h1mρ.ne']; ring
  have hA_le : (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
      (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ) ≤
      122880 * QMax * (κ ^ 2 * (repairedA' K b W M L_f p β ρ +
        repairedC' K b W M L_f p β ρ * μy ^ 2 + repairedF' K b W M L_f p β) *
        μy ^ 2 * ζ₀Sq / (T : ℝ)) := by
    have hInv := invLamMinBSq_nonneg hM
    have hfac_nn : 0 ≤ κ ^ 2 * (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ) :=
      by positivity
    have h1 : 224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β) ≤
        122880 * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by
      have hp : 0 ≤ 1 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by positivity
      have heq : 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β) =
          3072 * (1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by ring
      linarith only [hp, heq]
    have h2 : (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi ≤
        122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) :=
      (mul_le_mul h1 hQPi_le hQPi_nn (by positivity)).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    have hA_sub : repairedA' K b W M L_f p β ρ ≤ repairedA' K b W M L_f p β ρ +
        repairedC' K b W M L_f p β ρ * μy ^ 2 + repairedF' K b W M L_f p β := by
      have hC := hCoeffs.2.2.2.2.2.2.2.2.1
      have hF := hCoeffs.2.2.2.2.2.2.2.2.2.2
      nlinarith only [hC, hF, sq_nonneg μy]
    have h4 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sub (sq_nonneg κ)) (sq_nonneg μy))
        hζ₀_nn) hT_pos.le) (by positivity : 0 ≤ 122880 * QMax)
    have hL : (224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
        (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ) =
        ((224 + 3072 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi) *
          (κ ^ 2 * (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ)) := by ring
    have hR : 122880 * QMax * (κ ^ 2 * repairedA' K b W M L_f p β ρ * μy ^ 2 * ζ₀Sq / (T : ℝ)) =
        (122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β))) *
          (κ ^ 2 * (L_f ^ 2 * invLamMinBSq W M / (1 - ρ)) * μy ^ 2 * ζ₀Sq / (T : ℝ)) := by
      rw [← hA_eq]; ring
    linarith only [hL, hR, h3, h4]
  have hB_eq : (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
      (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
        ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) = repairedB' K b₀ b W M L_f p β ρ := by
    rw [repairedB'_def, paperB'_def]
    field_simp [hbKβ_pos.ne', hb₀_pos.ne', hBar.ne', h1mρ.ne']; ring
  have hB_le : (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
      (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
        ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ) ≤
      122880 * QMax * (κ ^ 2 * repairedB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ)) := by
    have hInv := invLamMinBSq_nonneg hM
    have hβp : 0 ≤ betaPrime p β := by rw [betaPrime_def]; exact add_nonneg hS.hp.1 (sq_nonneg β)
    have hfac_nn : 0 ≤ κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
        ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ) := by positivity
    have h1 : 1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β) ≤
        122880 * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by
      have hp : 0 ≤ 1 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by positivity
      have heq : 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β) =
          24576 * (1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by ring
      linarith only [hp, heq]
    have h2 : (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi ≤
        122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) :=
      (mul_le_mul h1 hQPi_le hQPi_nn (by positivity)).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    have hL : (1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * κ ^ 2 * QPi *
        (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
          ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ) =
        ((1792 + 24576 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi) *
          (κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
            ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ)) := by ring
    have hR : 122880 * QMax * (κ ^ 2 * repairedB' K b₀ b W M L_f p β ρ *
        μy ^ 2 * σ ^ 2 / (T : ℝ)) =
        (122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β))) *
          (κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M * betaPrime p β /
            ((b₀ : ℝ) * barBeta p β * (1 - ρ) ^ 2)) * μy ^ 2 * σ ^ 2 / (T : ℝ)) := by
      rw [← hB_eq]; ring
    linarith only [hL, hR, h3]
  have hD_eq : (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) *
      (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
      (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 =
      repairedD' K B b W M L_f μy p β ρ isOnline := by
    rw [repairedD'_def, paperD'_def]; field_simp [hbKβ_pos.ne', h1mρ.ne']; ring
  have hD_le : κ ^ 2 * ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi *
      (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
      (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 +
      192 * paperE' K b₀ B b T p β isOnline) * σ ^ 2 ≤
      122880 * QMax * (κ ^ 2 * (repairedD' K B b W M L_f μy p β ρ isOnline +
        paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
    have hInv := invLamMinBSq_nonneg hM
    have hOn := onlineIndicator_nonneg isOnline
    have hV_nn : 0 ≤ p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ) := by
      have hp0 := hS.hp.1; positivity
    have hfac_nn : 0 ≤ κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
        (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 * σ ^ 2 := by
      positivity
    have h1 : 8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β) ≤
        122880 * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by
      have hp : 0 ≤ 1 / ((b : ℝ) * (K : ℝ) * barBeta p β) := by positivity
      have heq : 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β) =
          122880 * (1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) := by ring
      linarith only [hp, heq]
    have h2 : (8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi ≤
        122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β)) :=
      (mul_le_mul h1 hQPi_le hQPi_nn (by positivity)).trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    have hE_nn : 0 ≤ κ ^ 2 * paperE' K b₀ B b T p β isOnline * σ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg κ) hCoeffs.2.2.2.2.1) (sq_nonneg σ)
    have h4 : 192 * (κ ^ 2 * paperE' K b₀ B b T p β isOnline * σ ^ 2) ≤
        122880 * QMax * (κ ^ 2 * paperE' K b₀ B b T p β isOnline * σ ^ 2) := by
      nlinarith only [hE_nn, hQMax_ge1]
    have hL : κ ^ 2 * ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi *
        (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
        (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 +
        192 * paperE' K b₀ B b T p β isOnline) * σ ^ 2 =
        ((8960 + 122880 / ((b : ℝ) * (K : ℝ) * barBeta p β)) * QPi) *
          (κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
            (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 * σ ^ 2) +
          192 * (κ ^ 2 * paperE' K b₀ B b T p β isOnline * σ ^ 2) := by ring
    have hR : 122880 * QMax * (κ ^ 2 * (repairedD' K B b W M L_f μy p β ρ isOnline +
        paperE' K b₀ B b T p β isOnline) * σ ^ 2) =
        (122880 * QMax * (1 + 1 / ((b : ℝ) * (K : ℝ) * barBeta p β))) *
          (κ ^ 2 * (L_f ^ 2 * lamMaxA W M ^ 2 * invLamMinBSq W M / (1 - ρ) ^ 2) *
            (p * onlineIndicator isOnline / (B : ℝ) + β ^ 2 / (b : ℝ)) * μy ^ 2 * σ ^ 2) +
          122880 * QMax * (κ ^ 2 * paperE' K b₀ B b T p β isOnline * σ ^ 2) := by
      rw [← hD_eq]; ring
    linarith only [hL, hR, h3, h4]
  linarith only [hexp, hGp_le, hΔc_le, hA_le, hB_le, hD_le]

/-- Variant of `main_theorem_dama` replacing `ν ≤ L_f` with strict dual suboptimality
`∃ x y, J x y < maxEnvelope J x` via `nu_le_Lf_of_exists_lt`. -/
theorem main_theorem_dama_of_exists_lt {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b T : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂] [NeZero b₀] [NeZero B] [NeZero b]
    [NeZero T] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hM : CombinationMatrixAssumption W M) (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1)
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f ν σ : ℝ} {isOnline : Bool} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hCost : CostFunctionAssumption J gx gy ν) (hExists : ∃ x y, J x y < maxEnvelope J x)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (hCoup : 768 * qPiFactor W M Sx Sy * invLamMinBSq W M * lamMaxA W M ^ 2 * L_f ^ 2 * μy ^ 2 ≤
      (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2)
    (hBatch : 96 * L_f ^ 2 * μy ^ 2 ≤ (b : ℝ) * (K : ℝ) * barBeta p β) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    (1 / (T : ℝ)) * ∑ i ∈ Finset.range T,
        ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
          (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ)) ≤
      122880 * max 1 (qPiFactor W M Sx Sy) *
        ((∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ) / ((T : ℝ) * μx) +
          conditionNumber L_f ν ^ 2 *
            (∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ) /
            ((T : ℝ) * μy) +
          conditionNumber L_f ν ^ 2 *
            (repairedA' K b W M L_f p β (max ‖Sx.T‖ ‖Sy.T‖) +
              repairedC' K b W M L_f p β (max ‖Sx.T‖ ‖Sy.T‖) * μy ^ 2 +
              repairedF' K b W M L_f p β) * μy ^ 2 *
            (∫ ω, sampleInitDisagreement M
              (damaRunMx M gradXQ gradYQ μx μy β inp 0 ω)
              (damaRunMy M gradXQ gradYQ μx μy β inp 0 ω) ∂μ) / (T : ℝ) +
          conditionNumber L_f ν ^ 2 *
            repairedB' K b₀ b W M L_f p β (max ‖Sx.T‖ ‖Sy.T‖) * μy ^ 2 * σ ^ 2 / (T : ℝ) +
          conditionNumber L_f ν ^ 2 *
            (repairedD' K B b W M L_f μy p β (max ‖Sx.T‖ ‖Sy.T‖) isOnline +
              paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
  have hLipY := norm_avg_sub_sq_le hgy
    fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  have hνLf := nu_le_Lf_of_exists_lt hCost
    ((localOracleAssumption_iff _ _ _ _ _ _ _).1 hO).2.1.le hLipY hExists
  exact main_theorem_dama Sx Sy hM hρ hO hS hβ hBar hgx hgy hCost hνLf hμx_pos hμy_pos
    hμy_le hμx_le hCoup hBatch

/-- Small-batch regime (`b * K * barBeta ≤ 1` and `μy ≤ 1`) specialization recovering the
literal Theorem 1 auxiliary parameters `paperA'`–`paperF'` (`Part_I_Arxiv.tex:1633-1660`) with
explicit constant `245760 * max 1 (qPiFactor W M Sx Sy)`. -/
theorem main_theorem_dama_paper_regime {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b T : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂] [NeZero b₀] [NeZero B] [NeZero b]
    [NeZero T] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hM : CombinationMatrixAssumption W M) (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1)
    {J : LocalVec d₁ → LocalVec d₂ → ℝ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {gx : LocalVec d₁ → LocalVec d₂ → LocalVec d₁} {gy : LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f ν σ : ℝ} {isOnline : Bool} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hBar : 0 < barBeta p β)
    (hgx : ∀ x y, gx x y = (K : ℝ)⁻¹ • ∑ k, gradXJ k x y)
    (hgy : ∀ x y, gy x y = (K : ℝ)⁻¹ • ∑ k, gradYJ k x y)
    (hCost : CostFunctionAssumption J gx gy ν) (hνLf : ν ≤ L_f)
    (hμx_pos : 0 < μx) (hμy_pos : 0 < μy)
    (hμy_le : μy ≤ min (1 / (4 * L_f)) (1 / (4 * ν)))
    (hμx_le : μx ≤ μy / (32 * conditionNumber L_f ν ^ 2))
    (hCoup : 768 * qPiFactor W M Sx Sy * invLamMinBSq W M * lamMaxA W M ^ 2 * L_f ^ 2 * μy ^ 2 ≤
      (1 - max ‖Sx.T‖ ‖Sy.T‖) ^ 2)
    (hBatch : 96 * L_f ^ 2 * μy ^ 2 ≤ (b : ℝ) * (K : ℝ) * barBeta p β)
    (hRegime : (b : ℝ) * (K : ℝ) * barBeta p β ≤ 1) (hμy_one : μy ≤ 1) :
    let s := damaRunState M gradXQ gradYQ μx μy β inp
    let Mx := damaRunMx M gradXQ gradYQ μx μy β inp
    let My := damaRunMy M gradXQ gradYQ μx μy β inp
    let ρ := max ‖Sx.T‖ ‖Sy.T‖
    let κ := conditionNumber L_f ν
    let Gp0 := ∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ
    let Δc0 := ∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ
    let ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
    (1 / (T : ℝ)) * ∑ i ∈ Finset.range T,
        ((∫ ω, ‖gx (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ) +
          (∫ ω, ‖gy (centroid (s i ω).x) (centroid (s i ω).y)‖ ^ 2 ∂μ)) ≤
      245760 * max 1 (qPiFactor W M Sx Sy) *
        (Gp0 / ((T : ℝ) * μx) + κ ^ 2 * Δc0 / ((T : ℝ) * μy) +
          κ ^ 2 * (paperA' K b W M L_f p β ρ + paperC' K b W M L_f p β ρ * μy ^ 2 +
            paperF' K b W M L_f p β) * μy ^ 2 * ζ₀Sq / (T : ℝ) +
          κ ^ 2 * paperB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ) +
          κ ^ 2 * (paperD' K B b W M L_f p β ρ isOnline +
            paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
  dsimp only
  have hmain := main_theorem_dama Sx Sy hM hρ hO hS hβ hBar hgx hgy hCost hνLf hμx_pos hμy_pos
    hμy_le hμx_le hCoup hBatch
  dsimp only at hmain
  set Mx := damaRunMx M gradXQ gradYQ μx μy β inp
  set My := damaRunMy M gradXQ gradYQ μx μy β inp
  set ρ := max ‖Sx.T‖ ‖Sy.T‖
  set κ := conditionNumber L_f ν
  set QMax := max 1 (qPiFactor W M Sx Sy)
  set Gp0 := ∫ ω, envelopeGap J (centroid (inp.init ω).x) ∂μ
  set Δc0 := ∫ ω, dualSuboptGap J (centroid (inp.init ω).x) (centroid (inp.init ω).y) ∂μ
  set ζ₀Sq := ∫ ω, sampleInitDisagreement M (Mx 0 ω) (My 0 ω) ∂μ
  have hT_pos : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hGp0_nn : 0 ≤ Gp0 := integral_nonneg fun ω ↦ envelopeGap_nonneg hCost _
  have hΔc0_nn : 0 ≤ Δc0 := integral_nonneg fun ω ↦ dualSuboptGap_nonneg hCost _ _
  have hζ₀_nn : 0 ≤ ζ₀Sq :=
    integral_nonneg fun ω ↦ sampleInitDisagreement_nonneg M (Mx 0 ω) (My 0 ω)
  have hCoeffs := paper_coeffs_nonneg hM hS.hp.1 hBar hρ isOnline (b₀ := b₀) (B := B) (b := b)
    (T := T) L_f μy
  have hScale : 1 + (b : ℝ) * (K : ℝ) * barBeta p β ≤ 2 := by linarith only [hRegime]
  have hμy_sq_le : μy ^ 2 ≤ 1 := by nlinarith only [hμy_pos, hμy_one]
  have hA : repairedA' K b W M L_f p β ρ ≤ 2 * paperA' K b W M L_f p β ρ := by
    rw [repairedA'_def]; exact mul_le_mul_of_nonneg_right hScale hCoeffs.1
  have hB : repairedB' K b₀ b W M L_f p β ρ ≤ 2 * paperB' K b₀ b W M L_f p β ρ := by
    rw [repairedB'_def]; exact mul_le_mul_of_nonneg_right hScale hCoeffs.2.1
  have hC : repairedC' K b W M L_f p β ρ ≤ 2 * paperC' K b W M L_f p β ρ := by
    rw [repairedC'_def]; exact mul_le_mul_of_nonneg_right hScale hCoeffs.2.2.1
  have hD : repairedD' K B b W M L_f μy p β ρ isOnline ≤
      2 * paperD' K B b W M L_f p β ρ isOnline := by
    rw [repairedD'_def]
    have hm := mul_le_mul hScale (mul_le_of_le_one_left hCoeffs.2.2.2.1 hμy_sq_le)
      (mul_nonneg (sq_nonneg _) hCoeffs.2.2.2.1) (by positivity)
    linarith only [hm]
  have hF : repairedF' K b W M L_f p β ≤ 2 * paperF' K b W M L_f p β := by
    rw [repairedF'_def]; exact mul_le_mul_of_nonneg_right hScale hCoeffs.2.2.2.2.2.1
  have hterm1 : Gp0 / ((T : ℝ) * μx) ≤ 2 * (Gp0 / ((T : ℝ) * μx)) := by
    have hnn : 0 ≤ Gp0 / ((T : ℝ) * μx) := by positivity
    linarith only [hnn]
  have hterm2 : κ ^ 2 * Δc0 / ((T : ℝ) * μy) ≤ 2 * (κ ^ 2 * Δc0 / ((T : ℝ) * μy)) := by
    have hnn : 0 ≤ κ ^ 2 * Δc0 / ((T : ℝ) * μy) := by positivity
    linarith only [hnn]
  have hterm3 : κ ^ 2 * (repairedA' K b W M L_f p β ρ +
      repairedC' K b W M L_f p β ρ * μy ^ 2 + repairedF' K b W M L_f p β) *
      μy ^ 2 * ζ₀Sq / (T : ℝ) ≤
      2 * (κ ^ 2 * (paperA' K b W M L_f p β ρ + paperC' K b W M L_f p β ρ * μy ^ 2 +
        paperF' K b W M L_f p β) * μy ^ 2 * ζ₀Sq / (T : ℝ)) := by
    have hsub : repairedA' K b W M L_f p β ρ +
        repairedC' K b W M L_f p β ρ * μy ^ 2 + repairedF' K b W M L_f p β ≤
        2 * (paperA' K b W M L_f p β ρ + paperC' K b W M L_f p β ρ * μy ^ 2 +
          paperF' K b W M L_f p β) := by nlinarith only [hA, hC, hF, sq_nonneg μy]
    have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (sq_nonneg κ)) (sq_nonneg μy))
      hζ₀_nn) hT_pos
    exact hd.trans_eq (by ring)
  have hterm4 : κ ^ 2 * repairedB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ) ≤
      2 * (κ ^ 2 * paperB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ)) := by
    have hc := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (sq_nonneg κ)) (sq_nonneg μy))
      (sq_nonneg σ)
    have hd := div_le_div_of_nonneg_right hc hT_pos
    exact hd.trans_eq (by ring)
  have hterm5 : κ ^ 2 * (repairedD' K B b W M L_f μy p β ρ isOnline +
      paperE' K b₀ B b T p β isOnline) * σ ^ 2 ≤
      2 * (κ ^ 2 * (paperD' K B b W M L_f p β ρ isOnline +
        paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
    have hE_nn := hCoeffs.2.2.2.2.1
    have hsub : repairedD' K B b W M L_f μy p β ρ isOnline + paperE' K b₀ B b T p β isOnline ≤
        2 * (paperD' K B b W M L_f p β ρ isOnline + paperE' K b₀ B b T p β isOnline) := by
      linarith only [hD, hE_nn]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub (sq_nonneg κ)) (sq_nonneg σ)).trans_eq (by ring)
  have hsum : (Gp0 / ((T : ℝ) * μx) + κ ^ 2 * Δc0 / ((T : ℝ) * μy) +
      κ ^ 2 * (repairedA' K b W M L_f p β ρ + repairedC' K b W M L_f p β ρ * μy ^ 2 +
        repairedF' K b W M L_f p β) * μy ^ 2 * ζ₀Sq / (T : ℝ) +
      κ ^ 2 * repairedB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ) +
      κ ^ 2 * (repairedD' K B b W M L_f μy p β ρ isOnline +
        paperE' K b₀ B b T p β isOnline) * σ ^ 2) ≤
      2 * (Gp0 / ((T : ℝ) * μx) + κ ^ 2 * Δc0 / ((T : ℝ) * μy) +
        κ ^ 2 * (paperA' K b W M L_f p β ρ + paperC' K b W M L_f p β ρ * μy ^ 2 +
          paperF' K b W M L_f p β) * μy ^ 2 * ζ₀Sq / (T : ℝ) +
        κ ^ 2 * paperB' K b₀ b W M L_f p β ρ * μy ^ 2 * σ ^ 2 / (T : ℝ) +
        κ ^ 2 * (paperD' K B b W M L_f p β ρ isOnline +
          paperE' K b₀ B b T p β isOnline) * σ ^ 2) := by
    linarith only [hterm1, hterm2, hterm3, hterm4, hterm5]
  have hQMax_nn : 0 ≤ 122880 * QMax := by
    have : 1 ≤ QMax := le_max_left 1 (qPiFactor W M Sx Sy); positivity
  have hfinal := mul_le_mul_of_nonneg_left hsum hQMax_nn
  linarith only [hmain, hfinal]

end MainTheorems

end

end Papers.arxiv_2512_13920
