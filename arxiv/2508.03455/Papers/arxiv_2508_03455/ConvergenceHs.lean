module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03455.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2508_03455.AdvectiveStability
import Papers.arxiv_2508_03455.CharacteristicEstimates
import Papers.arxiv_2508_03455.CharacteristicPerturbation
import Papers.arxiv_2508_03455.Consistency
import Papers.arxiv_2508_03455.ConsistencyHelpers
import Papers.arxiv_2508_03455.InterpolationOperators
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# $H^s(\mathbb{T})$ Convergence Analysis for Fully Semi-Lagrangian Schemes

Formalizes Section 3.3 of `arXiv:2508.03455v2` under standard Lean axioms: one-step error
decomposition, discrete Gronwall inequality, uniform $H^s(\mathbb{T})$ stability bootstrap, and
the $H^s(\mathbb{T})$ convergence estimate.

## Main declarations

* `Papers.arxiv_2508_03455.discrete_gronwall`: discrete Gronwall bound with exponential
  factor $\exp(\alpha T)$.
* `Papers.arxiv_2508_03455.semiLagrangian_error_step_decomp`: one-step error splitting
  `\label{b6}`–`\label{b12}` / `\label{b24}` separating advective propagation $\eta_h^n$,
  characteristic perturbation $\theta_h^n$, truncation error $\tau_h^n$, and projection error
  $\rho_h^n$.
* `Papers.arxiv_2508_03455.hsConvergence_stability_bound`: uniform $H^s(\mathbb{T})$ bootstrap
  bound for the semi-Lagrangian iterates.
* `Papers.arxiv_2508_03455.hsConvergence_estimate`: Theorem 3.2,
  establishing $O(\Delta t + h^{q-s}/\Delta t^{1/2} + h^q/\Delta t)$ convergence in
  $\|\cdot\|_{s,2,*}$ (plus grid-step and periodic-flux specializations).

## Source correspondence

* `FSL_main.tex` (`arXiv:2508.03455v2`), Section 3.3
  (`Theorem~\ref{thm:1}`).

## Formalization Notes

None for the statements exported here; proof-internal algebraic slips in `FSL_main.tex`
(such as `\label{b14}` near $u \equiv 0$, $\varepsilon > 2$ in `\label{b18}`, and $\rho_h^n$ vs
$\eta_h^n$ in `\label{b10-2}`) are resolved cleanly in the proofs.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set
open scoped ENNReal

/-! ### 1. Projection Linearity, Young Inequalities, and Discrete Gronwall Lemma -/

private theorem ih_add {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) {v w : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w) :
    Ih (fun x ↦ v x + w x) = fun x ↦ Ih v x + Ih w x := by
  simpa using (isHsProjection_iff s Ih |>.mp hProj).2.1 1 1 v w hv hw

private theorem ih_sub {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) {v w : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (hw : MemPeriodicHs s w) :
    Ih (fun x ↦ v x - w x) = fun x ↦ Ih v x - Ih w x := by
  simpa [sub_eq_add_neg] using (isHsProjection_iff s Ih |>.mp hProj).2.1 1 (-1) v w hv hw

private theorem ih_const_mul {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (c : ℝ) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    Ih (fun x ↦ c * v x) = fun x ↦ c * Ih v x := by
  simpa using (isHsProjection_iff s Ih |>.mp hProj).2.1 c 0 v v hv hv

private theorem ih_neg {s : ℕ} {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) {v : UnitAddCircle → ℝ} (hv : MemPeriodicHs s v) :
    Ih (fun x ↦ -v x) = fun x ↦ -Ih v x := by
  simpa using (isHsProjection_iff s Ih |>.mp hProj).2.1 (-1) 0 v v hv hv

private theorem sq_add_two_le_young {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt < 1) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + dt) * a ^ 2 + (2 / dt) * b ^ 2 := by
  have h0 : 0 ≤ (dt * a - b) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt0.le
  have hid : (1 + dt) * a ^ 2 + (1 + 1 / dt) * b ^ 2 - (a + b) ^ 2 = (dt * a - b) ^ 2 / dt := by
    field_simp [hdt0.ne']; ring
  have hcoef : (1 + 1 / dt) * b ^ 2 ≤ (2 / dt) * b ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg b)
    rw [one_add_div hdt0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hdt0.le
  linarith

/-- Three-term Young-weighted squared sum inequality for $0 < \Delta t < 1$. -/
theorem sq_add_three_le_young {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt < 1) (a₁ a₂ a₃ : ℝ) :
    (a₁ + a₂ + a₃) ^ 2 ≤ (1 + dt) * a₁ ^ 2 + (6 / dt) * (a₂ ^ 2 + a₃ ^ 2) := by
  have hy := sq_add_two_le_young hdt0 hdt1 a₁ (a₂ + a₃)
  have h2 : (a₂ + a₃) ^ 2 ≤ 3 * (a₂ ^ 2 + a₃ ^ 2) := by
    nlinarith [sq_nonneg (a₂ - a₃), sq_nonneg a₂, sq_nonneg a₃]
  have hmul : (2 / dt) * (a₂ + a₃) ^ 2 ≤ (6 / dt) * (a₂ ^ 2 + a₃ ^ 2) := by
    calc (2 / dt) * (a₂ + a₃) ^ 2 ≤ (2 / dt) * (3 * (a₂ ^ 2 + a₃ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (6 / dt) * (a₂ ^ 2 + a₃ ^ 2) := by ring
  linarith [show a₁ + a₂ + a₃ = a₁ + (a₂ + a₃) by ring]

/-- Four-term Young-weighted squared sum inequality for $0 < \Delta t < 1$. -/
theorem sq_add_four_le_young {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt < 1) (a₁ a₂ a₃ a₄ : ℝ) :
    (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ (1 + dt) * a₁ ^ 2 + (6 / dt) * (a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
  have hy := sq_add_two_le_young hdt0 hdt1 a₁ (a₂ + a₃ + a₄)
  have h3 : (a₂ + a₃ + a₄) ^ 2 ≤ 3 * (a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    nlinarith [sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₄), sq_nonneg (a₄ - a₂)]
  have hmul : (2 / dt) * (a₂ + a₃ + a₄) ^ 2 ≤ (6 / dt) * (a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    calc (2 / dt) * (a₂ + a₃ + a₄) ^ 2 ≤ (2 / dt) * (3 * (a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (6 / dt) * (a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by ring
  linarith [show a₁ + a₂ + a₃ + a₄ = a₁ + (a₂ + a₃ + a₄) by ring]

/-- Discrete Gronwall inequality: if $0 \le E_0$, $E_{k+1} \le (1 + \alpha\Delta t) E_k + B$ for
$k < N$, and $N\Delta t \le T$, then $E_n \le \mathrm{e}^{\alpha T} (E_0 + n B)$ for all $n \le
N$. -/
theorem discrete_gronwall {E : ℕ → ℝ} {α dt B T : ℝ} {N : ℕ}
    (hE0 : 0 ≤ E 0) (hα : 0 ≤ α) (hdt : 0 ≤ dt) (hB : 0 ≤ B) (hNT : (N : ℝ) * dt ≤ T)
    (hstep : ∀ k < N, E (k + 1) ≤ (1 + α * dt) * E k + B) :
    ∀ n ≤ N, E n ≤ Real.exp (α * T) * (E 0 + (n : ℝ) * B) := by
  have h1 : 1 ≤ 1 + α * dt := by linarith [mul_nonneg hα hdt]
  have hpow : ∀ n ≤ N, E n ≤ (1 + α * dt) ^ n * (E 0 + (n : ℝ) * B) := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm : m < N := Nat.lt_of_succ_le hn
      have ihm := ih hm.le
      have hB_le : B ≤ (1 + α * dt) ^ (m + 1) * B :=
        le_mul_of_one_le_left hB (one_le_pow₀ h1)
      have hmul := mul_le_mul_of_nonneg_left ihm (by linarith : 0 ≤ 1 + α * dt)
      calc E (m + 1) ≤ (1 + α * dt) * E m + B := hstep m hm
        _ ≤ (1 + α * dt) * ((1 + α * dt) ^ m * (E 0 + (m : ℝ) * B)) +
              (1 + α * dt) ^ (m + 1) * B := by linarith
        _ = (1 + α * dt) ^ (m + 1) * (E 0 + ((m + 1 : ℕ) : ℝ) * B) := by
          push_cast; rw [pow_succ']; ring
  intro n hn
  have hexp1 : (1 + α * dt) ^ n ≤ Real.exp (α * T) := by
    have hle_exp : 1 + α * dt ≤ Real.exp (α * dt) := by
      simpa [add_comm] using Real.add_one_le_exp (α * dt)
    have hle_pow := pow_le_pow_left₀ (by linarith) hle_exp n
    rw [← Real.exp_nat_mul] at hle_pow
    have hnT : (n : ℝ) * (α * dt) ≤ α * T := by
      have hnN : (n : ℝ) * dt ≤ (N : ℝ) * dt :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt
      calc (n : ℝ) * (α * dt) = α * ((n : ℝ) * dt) := by ring
        _ ≤ α * T := mul_le_mul_of_nonneg_left (hnN.trans hNT) hα
    exact hle_pow.trans (Real.exp_le_exp.mpr hnT)
  exact (hpow n hn).trans (mul_le_mul_of_nonneg_right hexp1 (by positivity))

/-! ### 2. One-Step Error Decomposition (`\label{b6}`–`\label{b12-2}`) -/

/-- One-step error splitting and squared $L^2(\mathbb{T})$ / $H^s(\mathbb{T})$-seminorm bounds
for `semiLagrangianIter` (`\label{b6}`–`\label{b12-2}`). -/
theorem semiLagrangian_error_step_decomp {s q n : ℕ} (hs : 2 ≤ s) {ν dt T : ℝ}
    (hν : 0 ≤ ν) (hdt0 : 0 < dt) (hdt1 : dt < 1) {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hreg : SolutionBochnerRegularity T s q u)
    (ht0 : 0 ≤ (n : ℝ) * dt) (htT : ((n + 1 : ℕ) : ℝ) * dt ≤ T)
    (hu_mem : MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ n))
    (hdt_thresh : dt < advectiveThreshold f
      (diffusiveStep ν dt (semiLagrangianIter Ih ν dt f u₀ n)))
    (hcfl_w : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞
      (advectiveStep dt f (diffusiveStep ν dt (semiLagrangianIter Ih ν dt f u₀ n))) ≤ 1 / 2)
    (hcfl_u : dt * wInftySeminormR 1 f *
      sobolevSeminormT 1 ∞ (u (((n + 1 : ℕ) : ℝ) * dt)) ≤ 1 / 2) :
    let uPrev := u ((n : ℝ) * dt)
    let uCurr := u (((n + 1 : ℕ) : ℝ) * dt)
    let uhPrev := semiLagrangianIter Ih ν dt f u₀ n
    let uhCurr := semiLagrangianIter Ih ν dt f u₀ (n + 1)
    let ePrev := fun x ↦ uPrev x - uhPrev x
    let eCurr := fun x ↦ uCurr x - uhCurr x
    let wPrev := advectiveStep dt f (diffusiveStep ν dt uhPrev)
    let η := (diffusiveStep ν dt ePrev) ∘ approxChar dt (f ∘ wPrev)
    let θ := fun x ↦ diffusiveStep ν dt uPrev (approxChar dt (f ∘ uCurr) x) -
      diffusiveStep ν dt uPrev (approxChar dt (f ∘ wPrev) x)
    let τ := truncationError ν dt f uPrev uCurr
    let ρ := fun x ↦ uCurr x - Ih uCurr x
    MemPeriodicHs s uhCurr ∧ MemPeriodicHs s eCurr ∧ MemPeriodicHs s wPrev ∧
      MemPeriodicHs s η ∧ MemPeriodicHs s θ ∧ MemPeriodicHs s τ ∧ MemPeriodicHs s ρ ∧
      (∀ x : UnitAddCircle, uCurr x - wPrev x = η x + θ x + dt * τ x) ∧
      lpNormT 2 eCurr ^ 2 ≤ (1 + dt) * lpNormT 2 (Ih η) ^ 2 + (6 / dt) *
        (lpNormT 2 (Ih θ) ^ 2 + dt ^ 2 * lpNormT 2 (Ih τ) ^ 2 + lpNormT 2 ρ ^ 2) ∧
      sobolevSeminormT s 2 eCurr ^ 2 ≤ (1 + dt) * sobolevSeminormT s 2 (Ih η) ^ 2 +
        (6 / dt) * (sobolevSeminormT s 2 (Ih θ) ^ 2 +
          dt ^ 2 * sobolevSeminormT s 2 (Ih τ) ^ 2) +
        sobolevSeminormT s 2 ρ ^ 2 ∧
      Real.sqrt (ν * dt) ^ 2 = ν * dt := by
  intro uPrev uCurr uhPrev uhCurr ePrev eCurr wPrev η θ τ ρ
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have ht_eq : ((n + 1 : ℕ) : ℝ) * dt = (n : ℝ) * dt + dt := by push_cast; ring
  have htPrev_mem : (n : ℝ) * dt ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have htCurr_mem : ((n + 1 : ℕ) : ℝ) * dt ∈ Icc 0 T := ⟨by positivity, htT⟩
  have huPrev_s4 : MemPeriodicHs (s + 4) uPrev := (hreg'.1 _ htPrev_mem).1
  have huCurr_s4 : MemPeriodicHs (s + 4) uCurr := (hreg'.1 _ htCurr_mem).1
  have huPrev_hs : MemPeriodicHs s uPrev := huPrev_s4.mono (by omega)
  have huCurr_hs : MemPeriodicHs s uCurr := huCurr_s4.mono (by omega)
  have hgPrev_hs : MemPeriodicHs s (diffusiveStep ν dt uhPrev) := hu_mem.diffusiveStep ν dt
  have hwPrev_hs : MemPeriodicHs s wPrev :=
    memPeriodicHs_advectiveStep hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
  have huhCurr_hs : MemPeriodicHs s uhCurr := by
    dsimp only [uhCurr]; rw [semiLagrangianIter_succ]
    exact (isHsProjection_iff s Ih |>.mp hProj).1 wPrev hwPrev_hs
  have hePrev_hs : MemPeriodicHs s ePrev := huPrev_hs.sub hu_mem
  have heCurr_hs : MemPeriodicHs s eCurr := huCurr_hs.sub huhCurr_hs
  have hη_hs : MemPeriodicHs s η :=
    (hePrev_hs.diffusiveStep ν dt).comp_approxChar hs hdt0.le
      (hf.mono (Nat.le_succ s)) hwPrev_hs hcfl_w
  have huPrev_winfty : MemPeriodicWInfty (s + 1) (diffusiveStep ν dt uPrev) :=
    ((huPrev_s4.memPeriodicWInfty_pred (by omega)).mono
      (by omega : s + 1 ≤ s + 4 - 1)).diffusiveStep ν dt
  have hθ_hs : MemPeriodicHs s θ :=
    (MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty hs dt (hf.mono (Nat.le_succ s))
      huPrev_winfty huCurr_hs).sub
      (MemPeriodicHs.comp_approxChar_of_memPeriodicWInfty hs dt (hf.mono (Nat.le_succ s))
        huPrev_winfty hwPrev_hs)
  have hτ_hs : MemPeriodicHs s τ :=
    memPeriodicHs_truncationError hs hdt0.le (hf.mono (Nat.le_succ s))
      (huPrev_s4.mono (by omega)) huCurr_hs hcfl_u
  have hρ_hs : MemPeriodicHs s ρ :=
    huCurr_hs.sub ((isHsProjection_iff s Ih |>.mp hProj).1 uCurr huCurr_hs)
  have hfp_w : IsAdvectiveFixedPoint dt f (diffusiveStep ν dt uhPrev) wPrev := by
    obtain ⟨w', hw', _⟩ :=
      existsUnique_advectiveFixedPoint hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
    exact isAdvectiveFixedPoint_advectiveStep ⟨w', hw'.2⟩
  have hsplit_uw : ∀ x : UnitAddCircle, uCurr x - wPrev x = η x + θ x + dt * τ x := fun x ↦ by
    have hfp_x := (isAdvectiveFixedPoint_iff dt f (diffusiveStep ν dt uhPrev) wPrev).mp hfp_w x
    have hdiff_lin : ∀ y : UnitAddCircle,
        diffusiveStep ν dt ePrev y = diffusiveStep ν dt uPrev y - diffusiveStep ν dt uhPrev y :=
      fun y ↦ by simp only [diffusiveStep_apply, ePrev]; ring
    have hdtτ : dt * τ x = uCurr x - diffusiveStep ν dt uPrev (approxChar dt (f ∘ uCurr) x) := by
      dsimp only [τ]; rw [truncationError_apply]; field_simp [hdt0.ne']
    dsimp only [η, θ]; rw [Function.comp_apply, hdiff_lin, ← hfp_x, hdtτ]; ring
  let z : UnitAddCircle → ℝ := fun x ↦ η x + θ x + dt * τ x
  have hz_eq : z = fun x ↦ uCurr x - wPrev x := funext fun x ↦ (hsplit_uw x).symm
  have hIη_hs := (isHsProjection_iff s Ih |>.mp hProj).1 η hη_hs
  have hIθ_hs := (isHsProjection_iff s Ih |>.mp hProj).1 θ hθ_hs
  have hIτ_hs := (isHsProjection_iff s Ih |>.mp hProj).1 τ hτ_hs
  have hIz : Ih z = fun x ↦ Ih η x + Ih θ x + dt * Ih τ x := by
    dsimp only [z]
    rw [ih_add hProj (hη_hs.add hθ_hs) (hτ_hs.const_mul dt), ih_add hProj hη_hs hθ_hs,
      ih_const_mul hProj dt hτ_hs]
  have heCurr_eq : eCurr = fun x ↦ Ih z x + ρ x := by
    have hsub := ih_sub hProj huCurr_hs hwPrev_hs
    ext x; dsimp only [eCurr, uhCurr, ρ]; rw [semiLagrangianIter_succ, hz_eq]
    change uCurr x - Ih wPrev x = (Ih fun y ↦ uCurr y - wPrev y) x + (uCurr x - Ih uCurr x)
    rw [hsub]; ring
  have hl2_tri : lpNormT 2 eCurr ≤
      lpNormT 2 (Ih η) + lpNormT 2 (Ih θ) + dt * lpNormT 2 (Ih τ) + lpNormT 2 ρ := by
    have hm1 := (hIη_hs.mono (Nat.zero_le s)).memLp_periodicIteratedDeriv le_rfl
    have hm2 := (hIθ_hs.mono (Nat.zero_le s)).memLp_periodicIteratedDeriv le_rfl
    have hm3 := ((hIτ_hs.const_mul dt).mono (Nat.zero_le s)).memLp_periodicIteratedDeriv le_rfl
    simp only [periodicIteratedDeriv_zero] at hm1 hm2 hm3
    rw [heCurr_eq, hIz]
    have h4 : lpNormT 2 (fun x ↦ (fun x ↦ Ih η x + Ih θ x + dt * Ih τ x) x + ρ x) ≤
        lpNormT 2 (fun x ↦ Ih η x + Ih θ x + dt * Ih τ x) + lpNormT 2 ρ :=
      lpNormT_add_le one_le_two ((hm1.add hm2).add hm3)
    have h3 : lpNormT 2 (fun x ↦ Ih η x + Ih θ x + dt * Ih τ x) ≤
        lpNormT 2 (fun x ↦ Ih η x + Ih θ x) + dt * lpNormT 2 (Ih τ) := by
      have h3' := lpNormT_add_le (w := fun x ↦ dt * Ih τ x) one_le_two (hm1.add hm2)
      rw [lpNormT_const_smul, abs_of_nonneg hdt0.le] at h3'
      exact h3'
    have h2 : lpNormT 2 (fun x ↦ Ih η x + Ih θ x) ≤ lpNormT 2 (Ih η) + lpNormT 2 (Ih θ) :=
      lpNormT_add_le one_le_two hm1
    linarith
  have hl2_sq : lpNormT 2 eCurr ^ 2 ≤ (1 + dt) * lpNormT 2 (Ih η) ^ 2 + (6 / dt) *
      (lpNormT 2 (Ih θ) ^ 2 + dt ^ 2 * lpNormT 2 (Ih τ) ^ 2 + lpNormT 2 ρ ^ 2) := by
    have hsq := pow_le_pow_left₀ (lpNormT_nonneg 2 eCurr) hl2_tri 2
    have hy := sq_add_four_le_young hdt0 hdt1 (lpNormT 2 (Ih η)) (lpNormT 2 (Ih θ))
      (dt * lpNormT 2 (Ih τ)) (lpNormT 2 ρ)
    rw [mul_pow] at hy; exact hsq.trans hy
  have hz_hs : MemPeriodicHs s z := (hη_hs.add hθ_hs).add (hτ_hs.const_mul dt)
  have horth_eq : sobolevSeminormT s 2 eCurr ^ 2 =
      sobolevSeminormT s 2 ρ ^ 2 + sobolevSeminormT s 2 (Ih z) ^ 2 := by
    have horth := (hasOrthogonalSeminorm_iff s Ih |>.mp hP1) uCurr (fun x ↦ -(z x)) huCurr_hs
      hz_hs.neg
    have hneg : Ih (fun x ↦ -z x) = fun x ↦ -Ih z x := ih_neg hProj hz_hs
    have he_lhs : (fun x ↦ (uCurr x - Ih uCurr x) - Ih (fun y ↦ -z y) x) = eCurr := by
      ext x; rw [hneg, heCurr_eq]; dsimp only [ρ]; ring
    rwa [he_lhs, hneg, sobolevSeminormT_neg] at horth
  have hsemi_tri : sobolevSeminormT s 2 (Ih z) ≤
      sobolevSeminormT s 2 (Ih η) + sobolevSeminormT s 2 (Ih θ) +
        dt * sobolevSeminormT s 2 (Ih τ) := by
    rw [hIz]
    have h3 := sobolevSeminormT_add_le (hIη_hs.add hIθ_hs) (hIτ_hs.const_mul dt)
    have h2 := sobolevSeminormT_add_le hIη_hs hIθ_hs
    rw [sobolevSeminormT_const_mul, abs_of_nonneg hdt0.le] at h3; linarith
  have hsemi_sq : sobolevSeminormT s 2 eCurr ^ 2 ≤ (1 + dt) * sobolevSeminormT s 2 (Ih η) ^ 2 +
      (6 / dt) * (sobolevSeminormT s 2 (Ih θ) ^ 2 + dt ^ 2 * sobolevSeminormT s 2 (Ih τ) ^ 2) +
        sobolevSeminormT s 2 ρ ^ 2 := by
    have hsq := pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 (Ih z)) hsemi_tri 2
    have hy := sq_add_three_le_young hdt0 hdt1 (sobolevSeminormT s 2 (Ih η))
      (sobolevSeminormT s 2 (Ih θ)) (dt * sobolevSeminormT s 2 (Ih τ))
    rw [mul_pow] at hy; linarith
  exact ⟨huhCurr_hs, heCurr_hs, hwPrev_hs, hη_hs, hθ_hs, hτ_hs, hρ_hs, hsplit_uw, hl2_sq,
    hsemi_sq, Real.sq_sqrt (mul_nonneg hν hdt0.le)⟩

/-! ### 3. Initial Interpolation Error and One-Step $H^s$ Recurrence -/

/-- Uniform $H^s(\mathbb{T})$ regularity and norm bounds extracted from
`SolutionBochnerRegularity`. -/
theorem exists_solution_bound {s q : ℕ} {T : ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hreg : SolutionBochnerRegularity T s q u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T,
      MemPeriodicHs (s + 4) (u t) ∧ MemPeriodicHs q (u t) ∧
      MemPeriodicHs (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ∧
      sobolevNormT (s + 4) (u t) ≤ M ∧ sobolevNormT q (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M := by
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  obtain ⟨M, hM0, hMb⟩ := hreg'.2.2
  exact ⟨M, hM0, fun t ht ↦
    ⟨(hreg'.1 t ht).1, (hreg'.1 t ht).2.1, (hreg'.1 t ht).2.2, (hMb t ht).1, (hMb t ht).2.1,
      (hMb t ht).2.2⟩⟩

/-- Initial interpolation error bound in $\|\cdot\|_{s,2,*}$. -/
theorem hsStarNorm_init_err_le {s q : ℕ} (hs : 1 ≤ s) {h Cs Cq M : ℝ}
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP2 : HasL2InterpBound s h Cs Ih)
    (hP3 : HasHsInterpBound s q h Cq Ih)
    {u₀ : UnitAddCircle → ℝ} (hu₀ : MemPeriodicHs q u₀) (hMq : sobolevNormT q u₀ ≤ M) :
    hsStarNorm s (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
      ((Cs * Cq * M) ^ 2 + (Cq * M) ^ 2) * h ^ (2 * (q - s)) := by
  have hP3' := (hasHsInterpBound_iff s q h Cq Ih).mp hP3
  have hsq : s < q := hP3'.1
  have hCs : 0 < Cs := ((hasL2InterpBound_iff s h Cs Ih).mp hP2).1
  have hCq : 0 < Cq := hP3'.2.1
  have hq_le : sobolevSeminormT q 2 u₀ ≤ M :=
    (sobolevSeminormT_le_sobolevNormT le_rfl u₀).trans hMq
  have hl2 : lpNormT 2 (fun x ↦ u₀ x - Ih u₀ x) ≤ Cs * Cq * M * h ^ q := by
    have h1 := lpNormT_id_sub_interp_le_hq hh0 hProj hP2 hP3 hu₀
    have h2 : Cs * Cq * h ^ q * sobolevSeminormT q 2 u₀ ≤ Cs * Cq * h ^ q * M :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  have hsemi : sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ≤ Cq * M * h ^ (q - s) := by
    have h1 := hP3'.2.2 u₀ hu₀
    have h2 : Cq * h ^ (q - s) * sobolevSeminormT q 2 u₀ ≤ Cq * h ^ (q - s) * M :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  have hpow_le : (h ^ q) ^ 2 ≤ h ^ (2 * (q - s)) := by
    rw [← pow_mul, mul_comm q 2]
    exact pow_le_pow_of_le_one hh0 hh1 (by omega)
  have hsq1 : lpNormT 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤ (Cs * Cq * M) ^ 2 * h ^ (2 * (q - s)) :=
    (pow_le_pow_left₀ (lpNormT_nonneg 2 _) hl2 2).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
  have hsq2 : sobolevSeminormT s 2 (fun x ↦ u₀ x - Ih u₀ x) ^ 2 ≤
      (Cq * M) ^ 2 * h ^ (2 * (q - s)) :=
    (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 _) hsemi 2).trans_eq (by
      rw [mul_pow, ← pow_mul, mul_comm (q - s) 2])
  rw [hsStarNorm_sq]; linarith

private theorem hs_step_recurrence {s q n : ℕ} (hs : 2 ≤ s)
    {ν T wf M Cs Cq CΔ2 h dt : ℝ} (hν : 0 ≤ ν) (hM0 : 0 ≤ M) (hwf0 : 0 ≤ wf)
    (hh0 : 0 < h) (hh1 : h < 1) (hdt0 : 0 < dt) (hdt1 : dt < 1)
    (hratio1 : h ^ (2 * s) / dt ≤ CΔ2)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f) (hwf : wInftyNormR (s + 1) f ≤ wf)
    {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)}
    (hProj : IsHsProjection s Ih) (hP1 : HasOrthogonalSeminorm s Ih)
    (hP2 : HasL2InterpBound s h Cs Ih) (hP3 : HasHsInterpBound s q h Cq Ih)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    (hM_all : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧ sobolevNormT q (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M)
    (ht0 : 0 ≤ (n : ℝ) * dt) (htT : ((n + 1 : ℕ) : ℝ) * dt ≤ T)
    (hu_mem : MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ n))
    (hu_bd : hsStarNorm s (semiLagrangianIter Ih ν dt f u₀ n) ≤ M + 1)
    (hdt_cfl : dt ≤ 1 / (12 * (wf + 1) *
      ((1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1) + 1) +
      2 * (charDiffBoundPoly s wf M ((1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)) *
        (2 * M)) + 2)) :
    let Mw := (1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)
    let Cη := charCompBoundPoly s wf Mw
    let CP1 := charDiffBoundPoly s wf M Mw * (2 * M)
    let α₁ := (2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2 +
      48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (1 + Cη) ^ 2
    let Kτ := (48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 + 6 * (1 + Cs ^ 2 * CΔ2)) *
      consistencyStarConst s ν wf M ^ 2
    let Kρ := 6 * (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
    let ePrev := fun x ↦ u ((n : ℝ) * dt) x - semiLagrangianIter Ih ν dt f u₀ n x
    let eCurr := fun x ↦ u (((n + 1 : ℕ) : ℝ) * dt) x -
      semiLagrangianIter Ih ν dt f u₀ (n + 1) x
    MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ (n + 1)) ∧
      hsStarNorm s eCurr ^ 2 ≤ (1 + α₁ * dt) * hsStarNorm s ePrev ^ 2 +
        (Kτ * dt ^ 3 + Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s)))) := by
  intro Mw Cη CP1 α₁ Kτ Kρ ePrev eCurr
  change dt ≤ 1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) at hdt_cfl
  set uhPrev := semiLagrangianIter Ih ν dt f u₀ n
  set gPrev := diffusiveStep ν dt uhPrev
  set wPrev := advectiveStep dt f gPrev
  set tPrev := (n : ℝ) * dt
  set tCurr := ((n + 1 : ℕ) : ℝ) * dt
  have ht_eq : tCurr = tPrev + dt := by dsimp [tPrev, tCurr]; push_cast; ring
  have htPrev_mem : tPrev ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have htCurr_mem : tCurr ∈ Icc 0 T := ⟨by positivity, htT⟩
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have huPrev_s4 := (hreg'.1 tPrev htPrev_mem).1
  have huCurr_s4 := (hreg'.1 tCurr htCurr_mem).1
  have hMw_pos : 0 < Mw := by have := advectiveHsBoundPoly_pos s wf (M + 1); positivity
  have hCη_pos : 0 < Cη := charCompBoundPoly_pos s wf Mw
  have hCP1_0 : 0 ≤ CP1 := mul_nonneg (charDiffBoundPoly_pos s wf M Mw).le (by positivity)
  have hwf1 : wInftySeminormR 1 f ≤ wf :=
    (wInftySeminormR_le_wInftyNormR (by omega : 1 ≤ s + 1) f).trans hwf
  have hwfs : wInftyNormR s f ≤ wf := (wInftyNormR_mono (Nat.le_succ s) f).trans hwf
  have hgPrev_hs : MemPeriodicHs s gPrev := hu_mem.diffusiveStep ν dt
  have hgPrev_bd : hsStarNorm s gPrev ≤ M + 1 :=
    (hsStarNorm_diffusiveStep_le ν dt hu_mem).trans hu_bd
  have hgPrev_w1 : sobolevSeminormT 1 ∞ gPrev ≤ 2 * (M + 1) :=
    ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) gPrev).trans
      (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hgPrev_hs)).trans (by linarith)
  have hden_pos : 0 < 12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2 := by positivity
  have hmul_den : dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) ≤ 1 := by
    calc dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2)
        ≤ (1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2)) *
            (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) :=
          mul_le_mul_of_nonneg_right hdt_cfl hden_pos.le
      _ = 1 := one_div_mul_cancel hden_pos.ne'
  have hdt_thresh : dt < advectiveThreshold f gPrev := by
    rw [lt_advectiveThreshold_iff hdt0.le]; refine ⟨hdt1, ?_⟩
    have hM_le_Mw : M + 1 ≤ Mw :=
      le_mul_of_one_le_left (by positivity) (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)])
    have h1 : 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev ≤ 6 * (wf + 1) * (Mw + 1) := by
      have h_a : wInftySeminormR 1 f ≤ wf + 1 := by linarith
      have h_b : sobolevSeminormT 1 ∞ gPrev ≤ 2 * (Mw + 1) := by linarith
      have hwf_nn := wInftySeminormR_nonneg 1 f
      have hg_nn := sobolevSeminormT_nonneg 1 ∞ gPrev
      calc 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev
          ≤ 3 * (wf + 1) * (2 * (Mw + 1)) := by gcongr
        _ = 6 * (wf + 1) * (Mw + 1) := by ring
    have h2 : 3 * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ gPrev * dt ≤
        (6 * (wf + 1) * (Mw + 1)) * dt := mul_le_mul_of_nonneg_right h1 hdt0.le
    have hpos_rem : 0 < dt * (6 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) :=
      mul_pos hdt0 (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith : 0 ≤ Mw + 1))
          (by linarith)) zero_lt_two)
    have heq_den : (6 * (wf + 1) * (Mw + 1)) * dt + dt * (6 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) =
        dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) := by ring
    linarith
  have hwPrev_bd : hsStarNorm s wPrev ≤ Mw := by
    have h1 := hsStarNorm_advectiveStep_le hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
    have hpoly : advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) ≤
        advectiveHsBoundPoly s wf (M + 1) :=
      advectiveHsBoundPoly_mono s (wInftyNormR_nonneg s f) hwfs
        (hsStarNorm_nonneg s gPrev) hgPrev_bd
    have hmul : (1 + advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * dt) ≤
        1 + advectiveHsBoundPoly s wf (M + 1) := by
      have hp0 := (advectiveHsBoundPoly_pos s (wInftyNormR s f) (hsStarNorm s gPrev)).le
      have hmul_dt : advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * dt ≤
          advectiveHsBoundPoly s (wInftyNormR s f) (hsStarNorm s gPrev) * 1 :=
        mul_le_mul_of_nonneg_left hdt1.le hp0
      linarith
    exact h1.trans (mul_le_mul hmul hgPrev_bd (hsStarNorm_nonneg s gPrev)
      (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)]))
  have hwPrev_hs : MemPeriodicHs s wPrev :=
    memPeriodicHs_advectiveStep hs hdt0.le (hf.mono (Nat.le_succ s)) hgPrev_hs hdt_thresh
  have hcfl_w : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤ 1 / 2 := by
    have hw1 : sobolevSeminormT 1 ∞ wPrev ≤ 2 * Mw :=
      ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) wPrev).trans
        (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) hwPrev_hs)).trans (by linarith)
    have hwf_nn := wInftySeminormR_nonneg 1 f
    have hw_nn := sobolevSeminormT_nonneg 1 ∞ wPrev
    have h1 : wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤ (wf + 1) * (2 * Mw) := by
      gcongr; linarith
    have h2 : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ wPrev ≤
        dt * ((wf + 1) * (2 * Mw)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hdt0.le
    have h3 : 4 * (wf + 1) * Mw ≤ 12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2 := by
      have hle : (wf + 1) * Mw ≤ (wf + 1) * (Mw + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h4 : dt * (4 * (wf + 1) * Mw) ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) :=
      mul_le_mul_of_nonneg_left h3 hdt0.le
    have heq2 : 2 * (dt * ((wf + 1) * (2 * Mw))) = dt * (4 * (wf + 1) * Mw) := by ring
    linarith
  have huCurr_s_bd : hsStarNorm s (u tCurr) ≤ M :=
    (hsStarNorm_le_sobolevNormT (by omega) (u tCurr)).trans
      ((sobolevNormT_mono (by omega : s ≤ s + 4) _).trans (hM_all tCurr htCurr_mem).1)
  have hcfl_u : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤ 1 / 2 := by
    have hM_le_Mw : M ≤ Mw := (by linarith : M ≤ M + 1).trans (le_mul_of_one_le_left (by positivity)
      (by linarith [advectiveHsBoundPoly_pos s wf (M + 1)]))
    have hu1 : sobolevSeminormT 1 ∞ (u tCurr) ≤ 2 * M :=
      ((sobolevSeminormT_top_le_wInftyNormT (by omega : 1 ≤ s - 1) (u tCurr)).trans
        (wInftyNormT_pred_le_two_mul_hsStarNorm (by omega)
          (huCurr_s4.mono (by omega)))).trans (by linarith)
    have hwf_nn := wInftySeminormR_nonneg 1 f
    have hu_nn := sobolevSeminormT_nonneg 1 ∞ (u tCurr)
    have h1 : wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤ (wf + 1) * (2 * Mw) :=
      mul_le_mul (by linarith) (by linarith) hu_nn (by linarith)
    have h2 : dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (u tCurr) ≤
        dt * ((wf + 1) * (2 * Mw)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hdt0.le
    have h3 : 4 * (wf + 1) * Mw ≤ 12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2 := by
      have hle : (wf + 1) * Mw ≤ (wf + 1) * (Mw + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h4 : dt * (4 * (wf + 1) * Mw) ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) :=
      mul_le_mul_of_nonneg_left h3 hdt0.le
    have heq2 : 2 * (dt * ((wf + 1) * (2 * Mw))) = dt * (4 * (wf + 1) * Mw) := by ring
    linarith
  have hd := semiLagrangian_error_step_decomp hs hν hdt0 hdt1 hf hProj hP1 hreg ht0 htT
    hu_mem hdt_thresh hcfl_w hcfl_u
  rcases hd with ⟨huhCurr_hs, heCurr_hs, _, hη_hs, hθ_hs, hτ_hs, hρ_hs, hsplit_uw,
    hl2_sq, hsemi_sq, _⟩
  set uhCurr := semiLagrangianIter Ih ν dt f u₀ (n + 1)
  set η := (diffusiveStep ν dt ePrev) ∘ approxChar dt (f ∘ wPrev)
  set θ := fun x ↦ diffusiveStep ν dt (u tPrev) (approxChar dt (f ∘ u tCurr) x) -
    diffusiveStep ν dt (u tPrev) (approxChar dt (f ∘ wPrev) x)
  set τ := truncationError ν dt f (u tPrev) (u tCurr)
  set ρ := fun x ↦ u tCurr x - Ih (u tCurr) x
  have hstar_sq : hsStarNorm s eCurr ^ 2 ≤ (1 + dt) * hsStarNorm s (Ih η) ^ 2 +
      (6 / dt) * (hsStarNorm s (Ih θ) ^ 2 + dt ^ 2 * hsStarNorm s (Ih τ) ^ 2) +
      ((6 / dt) * lpNormT 2 ρ ^ 2 + sobolevSeminormT s 2 ρ ^ 2) := by
    rw [hsStarNorm_sq, hsStarNorm_sq, hsStarNorm_sq, hsStarNorm_sq]; linarith
  have hCs : 0 < Cs := ((hasL2InterpBound_iff s h Cs Ih).mp hP2).1
  have hCq : 0 < Cq := ((hasHsInterpBound_iff s q h Cq Ih).mp hP3).2.1
  have hCΔ2_0 : 0 ≤ CΔ2 := (div_nonneg (pow_nonneg hh0.le _) hdt0.le).trans hratio1
  have hIη := hsStarNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hratio1 hProj hP1 hP2 hη_hs
  have hIθ : hsStarNorm s (Ih θ) ^ 2 ≤ (1 + Cs ^ 2 * CΔ2) * hsStarNorm s θ ^ 2 :=
    (hsStarNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hratio1 hProj hP1 hP2 hθ_hs).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg (sq_nonneg Cs) hCΔ2_0) hdt1.le))
        (sq_nonneg _))
  have hIτ : hsStarNorm s (Ih τ) ^ 2 ≤ (1 + Cs ^ 2 * CΔ2) * hsStarNorm s τ ^ 2 :=
    (hsStarNorm_interp_sq_le ⟨hh0, hh1⟩ ⟨hdt0, hdt1⟩ hratio1 hProj hP1 hP2 hτ_hs).trans
      (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg (sq_nonneg Cs) hCΔ2_0) hdt1.le))
        (sq_nonneg _))
  have hη_bd : hsStarNorm s η ≤ (1 + Cη * dt) * hsStarNorm s ePrev := by
    have hePrev_hs : MemPeriodicHs s ePrev :=
      (huPrev_s4.mono (by omega)).sub hu_mem
    have hcomp := hsStarNorm_comp_approxChar_le hs hdt0.le hdt1.le (hf.mono (Nat.le_succ s))
      (hePrev_hs.diffusiveStep ν dt) hwPrev_hs hcfl_w
    have hpoly : charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s wPrev) ≤ Cη :=
      charCompBoundPoly_mono s (wInftyNormR_nonneg s f) hwfs (hsStarNorm_nonneg s wPrev) hwPrev_bd
    have hdiff := hsStarNorm_diffusiveStep_le ν dt hePrev_hs
    have hmul1 : 1 + charCompBoundPoly s (wInftyNormR s f) (hsStarNorm s wPrev) * dt ≤
        1 + Cη * dt := by linarith [mul_le_mul_of_nonneg_right hpoly hdt0.le]
    exact hcomp.trans (mul_le_mul hmul1 hdiff (hsStarNorm_nonneg _ _) (by positivity))
  have hη_sq : hsStarNorm s η ^ 2 ≤ (1 + Cη * dt) ^ 2 * hsStarNorm s ePrev ^ 2 :=
    (pow_le_pow_left₀ (hsStarNorm_nonneg s η) hη_bd 2).trans_eq (mul_pow _ _ 2)
  have hη_sq1 : hsStarNorm s η ^ 2 ≤ (1 + Cη) ^ 2 * hsStarNorm s ePrev ^ 2 :=
    hη_sq.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hdt1.le hCη_pos.le]) 2) (sq_nonneg _))
  have hθ_lin : hsStarNorm s θ ≤ CP1 * dt * (hsStarNorm s η + hsStarNorm s θ +
      dt * hsStarNorm s τ) := by
    have huPrev_w1 : MemPeriodicWInfty (s + 1) (diffusiveStep ν dt (u tPrev)) :=
      ((huPrev_s4.memPeriodicWInfty_pred (by omega)).mono
        (by omega : s + 1 ≤ s + 4 - 1)).diffusiveStep ν dt
    have hdiff_sub := hsStarNorm_comp_approxChar_sub_le hs hdt0.le hdt1.le hf huPrev_w1
      (huCurr_s4.mono (by omega)) hwPrev_hs
    have hpoly : charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
        (hsStarNorm s wPrev) ≤ charDiffBoundPoly s wf M Mw :=
      charDiffBoundPoly_mono s (wInftyNormR_nonneg (s + 1) f) hwf
        (hsStarNorm_nonneg s _) huCurr_s_bd (hsStarNorm_nonneg s _) hwPrev_bd
    have hu_w1 : wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev)) ≤ 2 * M :=
      ((wInftyNormT_diffusiveStep_le ν dt
        ((huPrev_s4.memPeriodicWInfty_pred (by omega)).mono
          (by omega : s + 1 ≤ s + 4 - 1))).trans
        (wInftyNormT_mono (by omega : s + 1 ≤ s + 4 - 1) (u tPrev))).trans
        ((wInftyNormT_pred_le_two_mul_hsStarNorm (by omega) huPrev_s4).trans
          (mul_le_mul_of_nonneg_left
            ((hsStarNorm_le_sobolevNormT (by omega) _).trans (hM_all tPrev htPrev_mem).1)
            zero_le_two))
    have htri_u : hsStarNorm s (fun x ↦ u tCurr x - wPrev x) ≤
        hsStarNorm s η + hsStarNorm s θ + dt * hsStarNorm s τ := by
      have heq : (fun x ↦ u tCurr x - wPrev x) = fun x ↦ (η x + θ x) + dt * τ x :=
        funext hsplit_uw
      rw [heq]
      have h1 := hsStarNorm_add_le (hη_hs.add hθ_hs) (hτ_hs.const_mul dt)
      have h2 := hsStarNorm_add_le hη_hs hθ_hs
      rw [hsStarNorm_const_mul, abs_of_nonneg hdt0.le] at h1; linarith
    have hpre : charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
        (hsStarNorm s wPrev) * dt * wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev)) ≤
        CP1 * dt := by
      dsimp only [CP1]
      calc charDiffBoundPoly s (wInftyNormR (s + 1) f) (hsStarNorm s (u tCurr))
              (hsStarNorm s wPrev) * dt * wInftyNormT (s + 1) (diffusiveStep ν dt (u tPrev))
          ≤ charDiffBoundPoly s wf M Mw * dt * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpoly hdt0.le) hu_w1
              (wInftyNormT_nonneg _ _) (mul_nonneg (charDiffBoundPoly_pos _ _ _ _).le hdt0.le)
        _ = charDiffBoundPoly s wf M Mw * (2 * M) * dt := by ring
    exact hdiff_sub.trans (mul_le_mul hpre htri_u (hsStarNorm_nonneg _ _)
      (mul_nonneg hCP1_0 hdt0.le))
  have hCP1_dt : CP1 * dt ≤ 1 / 2 := by
    have hnonneg : 0 ≤ dt * (12 * (wf + 1) * (Mw + 1) + 2) :=
      mul_nonneg hdt0.le (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (by linarith : 0 ≤ Mw + 1)) zero_le_two)
    have heq : dt * (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2) =
        2 * (CP1 * dt) + dt * (12 * (wf + 1) * (Mw + 1) + 2) := by ring
    linarith
  have hθ_bd : hsStarNorm s θ ≤ 2 * CP1 * dt * (hsStarNorm s η + dt * hsStarNorm s τ) := by
    have h1 : (1 - CP1 * dt) * hsStarNorm s θ ≤
        CP1 * dt * (hsStarNorm s η + dt * hsStarNorm s τ) := by linarith
    have h2 : (1 / 2 : ℝ) * hsStarNorm s θ ≤ (1 - CP1 * dt) * hsStarNorm s θ :=
      mul_le_mul_of_nonneg_right (by linarith) (hsStarNorm_nonneg s θ)
    linarith
  have hθ_sq : hsStarNorm s θ ^ 2 ≤
      8 * CP1 ^ 2 * dt ^ 2 * (hsStarNorm s η ^ 2 + dt ^ 2 * hsStarNorm s τ ^ 2) := by
    have hsq := pow_le_pow_left₀ (hsStarNorm_nonneg s θ) hθ_bd 2
    have h2 : (hsStarNorm s η + dt * hsStarNorm s τ) ^ 2 ≤
        2 * (hsStarNorm s η ^ 2 + dt ^ 2 * hsStarNorm s τ ^ 2) :=
      (le_add_of_nonneg_right (sq_nonneg (hsStarNorm s η - dt * hsStarNorm s τ))).trans_eq
        (by ring)
    have hmul : (2 * CP1 * dt) ^ 2 * (hsStarNorm s η + dt * hsStarNorm s τ) ^ 2 ≤
        (2 * CP1 * dt) ^ 2 * (2 * (hsStarNorm s η ^ 2 + dt ^ 2 * hsStarNorm s τ ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    exact (hsq.trans_eq (mul_pow _ _ 2)).trans (hmul.trans_eq (by ring))
  have hτ_bd : hsStarNorm s τ ≤ consistencyStarConst s ν wf M * dt := by
    have h1 := hsStarNorm_truncationError_le hs hν hdt0 hdt1.le ht0
      (ht_eq ▸ htT) hf hwf hsol hreg (fun t ht ↦ ⟨(hM_all t ht).1, (hM_all t ht).2.2⟩)
      (by simpa [ht_eq] using hcfl_u)
    simpa [τ, tPrev, tCurr, ht_eq] using h1
  have hτ_sq : hsStarNorm s τ ^ 2 ≤ consistencyStarConst s ν wf M ^ 2 * dt ^ 2 :=
    (pow_le_pow_left₀ (hsStarNorm_nonneg s τ) hτ_bd 2).trans_eq (mul_pow _ _ 2)
  have hM_q : sobolevSeminormT q 2 (u tCurr) ≤ M :=
    (sobolevSeminormT_le_sobolevNormT le_rfl (u tCurr)).trans (hM_all tCurr htCurr_mem).2.1
  have hρ_l2 : lpNormT 2 ρ ≤ Cs * Cq * M * h ^ q := by
    have h1 := lpNormT_id_sub_interp_le_hq hh0.le hProj hP2 hP3 (hreg'.1 tCurr htCurr_mem).2.1
    have h2 : Cs * Cq * h ^ q * sobolevSeminormT q 2 (u tCurr) ≤ Cs * Cq * h ^ q * M :=
      mul_le_mul_of_nonneg_left hM_q (by positivity)
    linarith
  have hρ_semi : sobolevSeminormT s 2 ρ ≤ Cq * M * h ^ (q - s) := by
    have h1 := ((hasHsInterpBound_iff s q h Cq Ih).mp hP3).2.2 (u tCurr)
      (hreg'.1 tCurr htCurr_mem).2.1
    have h2 : Cq * h ^ (q - s) * sobolevSeminormT q 2 (u tCurr) ≤ Cq * h ^ (q - s) * M :=
      mul_le_mul_of_nonneg_left hM_q (by positivity)
    linarith
  have hρ_term : (6 / dt) * lpNormT 2 ρ ^ 2 + sobolevSeminormT s 2 ρ ^ 2 ≤
      Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s))) := by
    have h1 : lpNormT 2 ρ ^ 2 ≤ (Cs * Cq * M) ^ 2 * h ^ (2 * q) :=
      (pow_le_pow_left₀ (lpNormT_nonneg 2 ρ) hρ_l2 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm q 2])
    have h2 : sobolevSeminormT s 2 ρ ^ 2 ≤ (Cq * M) ^ 2 * h ^ (2 * (q - s)) :=
      (pow_le_pow_left₀ (sobolevSeminormT_nonneg s 2 ρ) hρ_semi 2).trans_eq (by
        rw [mul_pow, ← pow_mul, mul_comm (q - s) 2])
    have h1' : (6 / dt) * lpNormT 2 ρ ^ 2 ≤
        (6 * (Cs * Cq * M) ^ 2) * (h ^ (2 * q) / dt) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 / dt)
      exact hm.trans_eq (by ring)
    have h1'' : (6 * (Cs * Cq * M) ^ 2) * (h ^ (2 * q) / dt) ≤
        (6 * (Cs * Cq * M) ^ 2) * (h ^ (2 * q) / dt + h ^ (2 * (q - s))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    have h2'' : (Cq * M) ^ 2 * h ^ (2 * (q - s)) ≤
        (Cq * M) ^ 2 * (h ^ (2 * q) / dt + h ^ (2 * (q - s))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
    dsimp only [Kρ]; linarith
  have hterm1 : (1 + dt) * hsStarNorm s (Ih η) ^ 2 ≤
      (1 + ((2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2) * dt) *
        hsStarNorm s ePrev ^ 2 := by
    have ha : (1 + dt) * (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 ≤
        1 + ((2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2) * dt := by
      have hdt_sq : dt ^ 2 ≤ dt :=
        (sq dt).symm ▸ mul_le_of_le_one_left hdt0.le hdt1.le
      have h_b1 : (1 + Cη * dt) ^ 2 ≤ 1 + (2 * Cη + Cη ^ 2) * dt := by
        calc (1 + Cη * dt) ^ 2 = 1 + 2 * Cη * dt + Cη ^ 2 * dt ^ 2 := by ring
          _ ≤ 1 + 2 * Cη * dt + Cη ^ 2 * dt := by
              gcongr
          _ = 1 + (2 * Cη + Cη ^ 2) * dt := by ring
      have h_b3 : (1 + Cη * dt) ^ 2 ≤ (1 + Cη) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_left hdt1.le hCη_pos.le]) 2
      have h_b2 : (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 ≤
          1 + ((2 * Cη + Cη ^ 2) + Cs ^ 2 * CΔ2 * (1 + Cη) ^ 2) * dt := by
        calc (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2
            = (1 + Cη * dt) ^ 2 + Cs ^ 2 * CΔ2 * dt * (1 + Cη * dt) ^ 2 := by ring
          _ ≤ (1 + (2 * Cη + Cη ^ 2) * dt) + Cs ^ 2 * CΔ2 * dt * (1 + Cη) ^ 2 :=
              add_le_add h_b1 (mul_le_mul_of_nonneg_left h_b3 (by positivity))
          _ = 1 + ((2 * Cη + Cη ^ 2) + Cs ^ 2 * CΔ2 * (1 + Cη) ^ 2) * dt := by ring
      have h_c2 : 1 + Cs ^ 2 * CΔ2 * dt ≤ 1 + Cs ^ 2 * CΔ2 :=
        add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg (sq_nonneg Cs) hCΔ2_0) hdt1.le)
      calc (1 + dt) * (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2
          = (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 +
              dt * (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 := by ring
        _ ≤ (1 + ((2 * Cη + Cη ^ 2) + Cs ^ 2 * CΔ2 * (1 + Cη) ^ 2) * dt) +
              dt * (1 + Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2 := by
            refine add_le_add h_b2 ?_
            have h3 : dt * (1 + Cs ^ 2 * CΔ2 * dt) ≤ dt * (1 + Cs ^ 2 * CΔ2) :=
              mul_le_mul_of_nonneg_left h_c2 hdt0.le
            exact mul_le_mul h3 h_b3 (sq_nonneg _) (by positivity)
        _ = 1 + ((2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2) * dt := by ring
    have hstep1 : (1 + dt) * hsStarNorm s (Ih η) ^ 2 ≤
        (1 + dt) * (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 * hsStarNorm s ePrev ^ 2 := by
      calc (1 + dt) * hsStarNorm s (Ih η) ^ 2
          ≤ (1 + dt) * ((1 + Cs ^ 2 * CΔ2 * dt) * hsStarNorm s η ^ 2) :=
            mul_le_mul_of_nonneg_left hIη (by linarith)
        _ ≤ (1 + dt) * ((1 + Cs ^ 2 * CΔ2 * dt) * ((1 + Cη * dt) ^ 2 *
              hsStarNorm s ePrev ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_sq
              (by positivity)) (by linarith)
        _ = (1 + dt) * (1 + Cs ^ 2 * CΔ2 * dt) * (1 + Cη * dt) ^ 2 * hsStarNorm s ePrev ^ 2 := by
            ring
    exact hstep1.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hterm2 : (6 / dt) * hsStarNorm s (Ih θ) ^ 2 ≤
      48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (1 + Cη) ^ 2 * dt * hsStarNorm s ePrev ^ 2 +
      48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * consistencyStarConst s ν wf M ^ 2 * dt ^ 3 := by
    have h6 : (6 / dt) * hsStarNorm s (Ih θ) ^ 2 ≤
        48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * dt * (hsStarNorm s η ^ 2 +
          dt ^ 2 * hsStarNorm s τ ^ 2) := by
      calc (6 / dt) * hsStarNorm s (Ih θ) ^ 2
          ≤ (6 / dt) * ((1 + Cs ^ 2 * CΔ2) * hsStarNorm s θ ^ 2) :=
            mul_le_mul_of_nonneg_left hIθ (by positivity)
        _ ≤ (6 / dt) * ((1 + Cs ^ 2 * CΔ2) * (8 * CP1 ^ 2 * dt ^ 2 *
              (hsStarNorm s η ^ 2 + dt ^ 2 * hsStarNorm s τ ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_sq (by positivity))
              (by positivity)
        _ = 48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * dt * (hsStarNorm s η ^ 2 +
              dt ^ 2 * hsStarNorm s τ ^ 2) := by field_simp [hdt0.ne']; ring
    have hdt_pow : dt ^ 5 ≤ dt ^ 3 := by
      have hdt2 : dt ^ 2 ≤ 1 := pow_le_one₀ hdt0.le hdt1.le
      calc dt ^ 5 = dt ^ 2 * dt ^ 3 := by ring
        _ ≤ 1 * dt ^ 3 := mul_le_mul_of_nonneg_right hdt2 (pow_nonneg hdt0.le 3)
        _ = dt ^ 3 := one_mul _
    have hτ5 : dt * (dt ^ 2 * hsStarNorm s τ ^ 2) ≤
        consistencyStarConst s ν wf M ^ 2 * dt ^ 3 := by
      calc dt * (dt ^ 2 * hsStarNorm s τ ^ 2)
          ≤ dt * (dt ^ 2 * (consistencyStarConst s ν wf M ^ 2 * dt ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_sq (sq_nonneg _)) hdt0.le
        _ = consistencyStarConst s ν wf M ^ 2 * dt ^ 5 := by ring
        _ ≤ consistencyStarConst s ν wf M ^ 2 * dt ^ 3 :=
            mul_le_mul_of_nonneg_left hdt_pow (sq_nonneg _)
    have h1 : 48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * dt * hsStarNorm s η ^ 2 ≤
        48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (1 + Cη) ^ 2 * dt * hsStarNorm s ePrev ^ 2 := by
      calc 48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * dt * hsStarNorm s η ^ 2
          ≤ 48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * dt * ((1 + Cη) ^ 2 * hsStarNorm s ePrev ^ 2) :=
            mul_le_mul_of_nonneg_left hη_sq1 (by positivity)
        _ = _ := by ring
    have h2 : 48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (dt * (dt ^ 2 * hsStarNorm s τ ^ 2)) ≤
        48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * consistencyStarConst s ν wf M ^ 2 * dt ^ 3 := by
      exact (mul_le_mul_of_nonneg_left hτ5 (by positivity)).trans_eq (by ring)
    linarith
  have hterm3 : (6 / dt) * (dt ^ 2 * hsStarNorm s (Ih τ) ^ 2) ≤
      6 * (1 + Cs ^ 2 * CΔ2) * consistencyStarConst s ν wf M ^ 2 * dt ^ 3 := by
    calc (6 / dt) * (dt ^ 2 * hsStarNorm s (Ih τ) ^ 2)
        = 6 * dt * hsStarNorm s (Ih τ) ^ 2 := by field_simp [hdt0.ne']
      _ ≤ 6 * dt * ((1 + Cs ^ 2 * CΔ2) * hsStarNorm s τ ^ 2) :=
          mul_le_mul_of_nonneg_left hIτ (by positivity)
      _ ≤ 6 * dt * ((1 + Cs ^ 2 * CΔ2) * (consistencyStarConst s ν wf M ^ 2 * dt ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hτ_sq (by positivity)) (by positivity)
      _ = _ := by ring
  refine ⟨huhCurr_hs, ?_⟩
  have hsum : (1 + dt) * hsStarNorm s (Ih η) ^ 2 +
      (6 / dt) * (hsStarNorm s (Ih θ) ^ 2 + dt ^ 2 * hsStarNorm s (Ih τ) ^ 2) +
      ((6 / dt) * lpNormT 2 ρ ^ 2 + sobolevSeminormT s 2 ρ ^ 2) ≤
      (1 + α₁ * dt) * hsStarNorm s ePrev ^ 2 +
        (Kτ * dt ^ 3 + Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s)))) := by
    have hsplit_eq : (6 / dt) * (hsStarNorm s (Ih θ) ^ 2 + dt ^ 2 * hsStarNorm s (Ih τ) ^ 2) =
        (6 / dt) * hsStarNorm s (Ih θ) ^ 2 + (6 / dt) * (dt ^ 2 * hsStarNorm s (Ih τ) ^ 2) := by
      ring
    rw [hsplit_eq]
    exact (add_le_add (add_le_add hterm1 (add_le_add hterm2 hterm3)) hρ_term).trans_eq
      (by dsimp only [α₁, Kτ, Kρ]; ring)
  exact hstar_sq.trans hsum

/-! ### 4. Uniform $H^s(\mathbb{T})$ Bootstrap Bound and Theorem 3.2 -/

/-- Uniform $H^s(\mathbb{T})$ error and iterate stability bound: for sufficiently
small $(h_0, \Delta t_0) \in (0, 1)^2$, every semi-Lagrangian iterate remains in $H^s(\mathbb{T})$
with $\|u(n\Delta t) - u_h^n\|_{s,2,*} \le 1$ and $\|u_h^n\|_{s,2,*} \le M + 1$. -/
theorem hsConvergence_stability_bound {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ M : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 ≤ M ∧
      (∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧ sobolevNormT q (u t) ≤ M ∧
        sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M) ∧
      ∀ {h dt : ℝ}, h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, (n : ℝ) * dt ≤ T →
            MemPeriodicHs s (semiLagrangianIter Ih ν dt f u₀ n) ∧
            hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
              semiLagrangianIter Ih ν dt f u₀ n x) ≤ 1 ∧
            hsStarNorm s (semiLagrangianIter Ih ν dt f u₀ n) ≤ M + 1 := by
  obtain ⟨M, hM0, hM_all⟩ := exists_solution_bound hreg
  have hM_sub : ∀ t ∈ Icc 0 T, sobolevNormT (s + 4) (u t) ≤ M ∧ sobolevNormT q (u t) ≤ M ∧
      sobolevNormT (s + 2) (fun x ↦ deriv (fun τ ↦ u τ x) t) ≤ M :=
    fun t ht ↦ ⟨(hM_all t ht).2.2.2.1, (hM_all t ht).2.2.2.2.1, (hM_all t ht).2.2.2.2.2⟩
  set wf := wInftyNormR (s + 1) f
  have hwf0 : 0 ≤ wf := wInftyNormR_nonneg (s + 1) f
  set Mw := (1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)
  set Cη := charCompBoundPoly s wf Mw
  set CP1 := charDiffBoundPoly s wf M Mw * (2 * M)
  set α₁ := (2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2 +
    48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (1 + Cη) ^ 2
  set Kτ := (48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 + 6 * (1 + Cs ^ 2 * CΔ2)) *
    consistencyStarConst s ν wf M ^ 2
  set Kρ := 6 * (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set K₀ := (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set β₁ := Kτ + Kρ * (CΔ2 ^ 2 + CΔ2)
  set ε' := min ε 2
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'2 : ε' ≤ 2 := min_le_right ε 2
  have hε'ε : ε' ≤ ε := min_le_left ε 2
  have hα0 : 0 ≤ α₁ := by
    have := (charCompBoundPoly_pos s wf Mw).le; have := (charDiffBoundPoly_pos s wf M Mw).le
    positivity
  have hKτ0 : 0 ≤ Kτ := by
    have := (charDiffBoundPoly_pos s wf M Mw).le; positivity
  have hKρ0 : 0 ≤ Kρ :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg (mul_nonneg hCq.le hM0) 2)
  have hK₀0 : 0 ≤ K₀ := add_nonneg (sq_nonneg _) (pow_nonneg (mul_nonneg hCq.le hM0) 2)
  have hβ0 : 0 ≤ β₁ := by positivity
  set Eexp := Real.exp (α₁ * T)
  have hEexp_pos : 0 < Eexp := Real.exp_pos _
  set h₀ := min (1 / 2 : ℝ) (1 / (2 * Eexp * K₀ + 2))
  set dt_cfl := 1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2)
  set dt_pow := (min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2))) ^ (1 / ε')
  set dt₀ := min dt_cfl dt_pow
  have hh₀_Ioo : h₀ ∈ Ioo (0 : ℝ) 1 := by
    have hp : 0 < 2 * Eexp * K₀ + 2 := by positivity
    refine ⟨lt_min (by norm_num) (one_div_pos.mpr hp), ?_⟩
    exact (min_le_left _ _).trans_lt (by norm_num)
  have hdt₀_Ioo : dt₀ ∈ Ioo (0 : ℝ) 1 := by
    have hp1 : 0 < 12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2 := by
      have := advectiveHsBoundPoly_pos s wf (M + 1)
      have := (charDiffBoundPoly_pos s wf M Mw).le; positivity
    have hp2 : 0 < min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2)) :=
      lt_min (by norm_num) (one_div_pos.mpr (by positivity))
    have hlt1 : min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2)) < 1 :=
      (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨lt_min (one_div_pos.mpr hp1) (Real.rpow_pos_of_pos hp2 _), ?_⟩
    exact (min_le_right _ _).trans_lt (Real.rpow_lt_one hp2.le hlt1 (one_div_pos.mpr hε'0))
  refine ⟨h₀, dt₀, M, hh₀_Ioo, hdt₀_Ioo, hM0, hM_sub,
    fun {h dt} hh hdt hratio1 hratio2 {Ih} hProj hP1 hP2 hP3 ↦ ?_⟩
  have hh01 : h ∈ Ioo 0 1 := ⟨hh.1, hh.2.trans hh₀_Ioo.2⟩
  have hdt01 : dt ∈ Ioo 0 1 := ⟨hdt.1, hdt.2.trans hdt₀_Ioo.2⟩
  have hdt_cfl_le : dt ≤ dt_cfl := hdt.2.le.trans (min_le_left _ _)
  have hbase_h : Eexp * K₀ * h ^ (2 * (q - s)) ≤ 1 / 2 := by
    have hpow1 : h ^ (2 * (q - s)) ≤ h :=
      (pow_le_pow_of_le_one hh01.1.le hh01.2.le (by omega : 1 ≤ 2 * (q - s))).trans_eq (pow_one h)
    have hhle : h ≤ 1 / (2 * Eexp * K₀ + 2) := hh.2.le.trans (min_le_right _ _)
    calc Eexp * K₀ * h ^ (2 * (q - s)) ≤ Eexp * K₀ * h :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ Eexp * K₀ * (1 / (2 * Eexp * K₀ + 2)) :=
          mul_le_mul_of_nonneg_left hhle (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
  have hbase_dt : Eexp * T * β₁ * dt ^ ε' ≤ 1 / 2 := by
    have hdt_le_pow : dt ≤ dt_pow := hdt.2.le.trans (min_le_right _ _)
    have hp2 : 0 ≤ min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2)) :=
      (lt_min (by norm_num) (one_div_pos.mpr (by positivity))).le
    have hrpow : dt ^ ε' ≤ min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2)) := by
      calc dt ^ ε' ≤ dt_pow ^ ε' := Real.rpow_le_rpow hdt01.1.le hdt_le_pow hε'0.le
        _ = min (1 / 2 : ℝ) (1 / (2 * Eexp * T * β₁ + 2)) := by
            dsimp [dt_pow]; rw [← Real.rpow_mul hp2, one_div_mul_cancel hε'0.ne', Real.rpow_one]
    have hrhs : dt ^ ε' ≤ 1 / (2 * Eexp * T * β₁ + 2) := hrpow.trans (min_le_right _ _)
    calc Eexp * T * β₁ * dt ^ ε' ≤ Eexp * T * β₁ * (1 / (2 * Eexp * T * β₁ + 2)) :=
          mul_le_mul_of_nonneg_left hrhs (by positivity)
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
  let uh := semiLagrangianIter Ih ν dt f u₀
  let e : ℕ → (UnitAddCircle → ℝ) := fun k x ↦ u ((k : ℝ) * dt) x - uh k x
  have hsol' := (isDiffusiveConservationSolution_iff ν f T u₀ u).mp hsol
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have hu₀_q : MemPeriodicHs q u₀ := by
    simpa [hsol'.1] using (hreg'.1 0 ⟨le_rfl, hT.le⟩).2.1
  have hu₀_s : MemPeriodicHs s u₀ := memPeriodicHs_mono hsq.le hu₀_q
  have huh0_mem : MemPeriodicHs s (uh 0) := by
    simpa [uh, semiLagrangianIter_zero] using (isHsProjection_iff s Ih |>.mp hProj).1 u₀ hu₀_s
  have he0_sq : hsStarNorm s (e 0) ^ 2 ≤ K₀ * h ^ (2 * (q - s)) := by
    have hMq0 : sobolevNormT q u₀ ≤ M := by
      simpa [hsol'.1] using (hM_sub 0 ⟨le_rfl, hT.le⟩).2.1
    simpa [e, uh, semiLagrangianIter_zero, hsol'.1] using
      hsStarNorm_init_err_le (by omega) hh01.1.le hh01.2.le hProj hP2 hP3 hu₀_q hMq0
  have he0_le1 : hsStarNorm s (e 0) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    calc hsStarNorm s (e 0) ^ 2 ≤ K₀ * h ^ (2 * (q - s)) := he0_sq
      _ ≤ Eexp * K₀ * h ^ (2 * (q - s)) := by
          have h1 : 1 ≤ Eexp := Real.one_le_exp (mul_nonneg hα0 hT.le)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK₀0 h1)
            (pow_nonneg hh01.1.le _)
      _ ≤ 1 / 2 := hbase_h
      _ ≤ 1 ^ 2 := by norm_num
  have hstrong : ∀ N : ℕ, (N : ℝ) * dt ≤ T →
      MemPeriodicHs s (uh N) ∧ hsStarNorm s (e N) ≤ 1 ∧ hsStarNorm s (uh N) ≤ M + 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNT
      cases N with
      | zero =>
        have huh0_bd : hsStarNorm s (uh 0) ≤ M + 1 := by
          have hu0_hs : MemPeriodicHs s (u 0) :=
            (hreg'.1 0 ⟨le_rfl, hT.le⟩).1.mono (by omega)
          have htri : hsStarNorm s (uh 0) ≤ hsStarNorm s (u 0) + hsStarNorm s (e 0) := by
            have heq : uh 0 = fun x ↦ u 0 x - e 0 x := by ext x; dsimp [e]; simp
            rw [heq]; exact hsStarNorm_sub_le hu0_hs (hu₀_s.sub huh0_mem |> fun h ↦ by
              simpa [e, uh, semiLagrangianIter_zero, hsol'.1] using h)
          have hu0_bd : hsStarNorm s (u 0) ≤ M :=
            (hsStarNorm_le_sobolevNormT (by omega) _).trans
              ((sobolevNormT_mono (by omega : s ≤ s + 4) _).trans
                (hM_sub 0 ⟨le_rfl, hT.le⟩).1)
          linarith
        exact ⟨huh0_mem, by simpa [e] using he0_le1, huh0_bd⟩
      | succ m =>
        have hstep_all : ∀ k < m + 1,
            MemPeriodicHs s (uh (k + 1)) ∧
            hsStarNorm s (e (k + 1)) ^ 2 ≤ (1 + α₁ * dt) * hsStarNorm s (e k) ^ 2 +
              β₁ * dt ^ (1 + ε') := by
          intro k hk
          have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk
          have hkT : (k : ℝ) * dt ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hdt01.1.le).trans hNT
          have hk1T : ((k + 1 : ℕ) : ℝ) * dt ≤ T :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdt01.1.le).trans hNT
          obtain ⟨hk_mem, _, hk_bd⟩ := ih k hk hkT
          have hrec := hs_step_recurrence hs hν hM0 hwf0 hh01.1 hh01.2 hdt01.1 hdt01.2
            hratio1 hf le_rfl hProj hP1 hP2 hP3 hsol hreg hM_sub (mul_nonneg (Nat.cast_nonneg k)
              hdt01.1.le) hk1T hk_mem hk_bd
            (by dsimp only [dt_cfl, Mw, CP1] at hdt_cfl_le; exact hdt_cfl_le)
          have hrem_le : Kτ * dt ^ 3 + Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s))) ≤
              β₁ * dt ^ (1 + ε') := by
            have hdt_3 : dt ^ 3 ≤ dt ^ (1 + ε') := by
              rw [← Real.rpow_natCast dt 3]
              exact Real.rpow_le_rpow_of_exponent_ge hdt01.1 hdt01.2.le (by push_cast; linarith)
            have hdt_exp : dt ^ (1 + ε) ≤ dt ^ (1 + ε') :=
              Real.rpow_le_rpow_of_exponent_ge hdt01.1 hdt01.2.le (by linarith)
            have hq2s : h ^ (2 * (q - s)) ≤ CΔ2 * dt ^ (1 + ε') := by
              have hdiv : h ^ (2 * (q - s)) = (h ^ (2 * (q - s)) / dt ^ (1 + ε)) *
                  dt ^ (1 + ε) := by
                field_simp [(Real.rpow_pos_of_pos hdt01.1 _).ne']
              calc h ^ (2 * (q - s))
                  ≤ CΔ2 * dt ^ (1 + ε) := by
                    rw [hdiv]
                    exact mul_le_mul_of_nonneg_right hratio2 (Real.rpow_nonneg hdt01.1.le _)
                _ ≤ CΔ2 * dt ^ (1 + ε') := mul_le_mul_of_nonneg_left hdt_exp hCΔ2.le
            have hq2 : h ^ (2 * q) / dt ≤ CΔ2 ^ 2 * dt ^ (1 + ε') := by
              have hsplit : h ^ (2 * q) / dt = (h ^ (2 * s) / dt) * h ^ (2 * (q - s)) := by
                have h2q : 2 * q = 2 * s + 2 * (q - s) := by omega
                rw [h2q, pow_add]; ring
              rw [hsplit]
              calc (h ^ (2 * s) / dt) * h ^ (2 * (q - s))
                  ≤ CΔ2 * (CΔ2 * dt ^ (1 + ε')) :=
                    mul_le_mul hratio1 hq2s (pow_nonneg hh01.1.le _) hCΔ2.le
                _ = CΔ2 ^ 2 * dt ^ (1 + ε') := by ring
            have h1 : Kτ * dt ^ 3 ≤ Kτ * dt ^ (1 + ε') := mul_le_mul_of_nonneg_left hdt_3 hKτ0
            have h2 : Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s))) ≤
                Kρ * (CΔ2 ^ 2 + CΔ2) * dt ^ (1 + ε') := by
              calc Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s)))
                  ≤ Kρ * (CΔ2 ^ 2 * dt ^ (1 + ε') + CΔ2 * dt ^ (1 + ε')) :=
                    mul_le_mul_of_nonneg_left (add_le_add hq2 hq2s) hKρ0
                _ = Kρ * (CΔ2 ^ 2 + CΔ2) * dt ^ (1 + ε') := by ring
            calc Kτ * dt ^ 3 + Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s)))
                ≤ Kτ * dt ^ (1 + ε') + Kρ * (CΔ2 ^ 2 + CΔ2) * dt ^ (1 + ε') :=
                  add_le_add h1 h2
              _ = β₁ * dt ^ (1 + ε') := by dsimp only [β₁]; ring
          exact ⟨hrec.1, hrec.2.trans (by linarith)⟩
        have hgron := discrete_gronwall (E := fun k ↦ hsStarNorm s (e k) ^ 2)
          (sq_nonneg _) hα0 hdt01.1.le (mul_nonneg hβ0 (Real.rpow_nonneg hdt01.1.le _)) hNT
          (fun k hk ↦ (hstep_all k hk).2) (m + 1) le_rfl
        have hm1_mem : MemPeriodicHs s (uh (m + 1)) := (hstep_all m (Nat.lt_succ_self m)).1
        have hm1_le1 : hsStarNorm s (e (m + 1)) ≤ 1 := by
          refine le_of_sq_le_sq ?_ zero_le_one
          have h1 : Eexp * hsStarNorm s (e 0) ^ 2 ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_left he0_sq hEexp_pos.le).trans (by
              simpa [mul_assoc] using hbase_h)
          have h2 : Eexp * (((m + 1 : ℕ) : ℝ) * (β₁ * dt ^ (1 + ε'))) ≤ 1 / 2 := by
            have hdt_split : dt ^ (1 + ε') = dt * dt ^ ε' := by
              rw [Real.rpow_add hdt01.1, Real.rpow_one]
            have hmT : ((m + 1 : ℕ) : ℝ) * dt ≤ T := hNT
            calc Eexp * (((m + 1 : ℕ) : ℝ) * (β₁ * dt ^ (1 + ε')))
                = Eexp * ((((m + 1 : ℕ) : ℝ) * dt) * (β₁ * dt ^ ε')) := by
                  rw [hdt_split]; ring
              _ ≤ Eexp * (T * (β₁ * dt ^ ε')) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmT
                    (mul_nonneg hβ0 (Real.rpow_nonneg hdt01.1.le _))) hEexp_pos.le
              _ = Eexp * T * β₁ * dt ^ ε' := by ring
              _ ≤ 1 / 2 := hbase_dt
          calc hsStarNorm s (e (m + 1)) ^ 2
              ≤ Eexp * (hsStarNorm s (e 0) ^ 2 + ((m + 1 : ℕ) : ℝ) * (β₁ * dt ^ (1 + ε'))) :=
                hgron
            _ = Eexp * hsStarNorm s (e 0) ^ 2 +
                  Eexp * (((m + 1 : ℕ) : ℝ) * (β₁ * dt ^ (1 + ε'))) := by ring
            _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
            _ = 1 ^ 2 := by norm_num
        have hm1_bd : hsStarNorm s (uh (m + 1)) ≤ M + 1 := by
          have hu_hs : MemPeriodicHs s (u (((m + 1 : ℕ) : ℝ) * dt)) :=
            (hreg'.1 _ ⟨mul_nonneg (Nat.cast_nonneg _) hdt01.1.le, hNT⟩).1.mono (by omega)
          have htri : hsStarNorm s (uh (m + 1)) ≤
              hsStarNorm s (u (((m + 1 : ℕ) : ℝ) * dt)) + hsStarNorm s (e (m + 1)) := by
            have heq : uh (m + 1) = fun x ↦ u (((m + 1 : ℕ) : ℝ) * dt) x - e (m + 1) x := by
              ext x; dsimp [e]; simp
            rw [heq]; exact hsStarNorm_sub_le hu_hs (hu_hs.sub hm1_mem)
          have hu_bd : hsStarNorm s (u (((m + 1 : ℕ) : ℝ) * dt)) ≤ M :=
            (hsStarNorm_le_sobolevNormT (by omega) _).trans
              ((sobolevNormT_mono (by omega : s ≤ s + 4) _).trans
                (hM_sub _ ⟨mul_nonneg (Nat.cast_nonneg _) hdt01.1.le, hNT⟩).1)
          linarith
        exact ⟨hm1_mem, hm1_le1, hm1_bd⟩
  exact fun n hn ↦ hstrong n hn

/-- **Theorem 3.2**: $H^s(\mathbb{T})$ convergence of the fully
semi-Lagrangian scheme under `(P1)`–`(P3)` and `\label{hyp:delta}`. -/
theorem hsConvergence_estimate {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce ∧
      ∀ {h dt : ℝ}, h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 →
        h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, (n : ℝ) * dt ≤ T →
            hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce * (dt + h ^ (q - s) / Real.sqrt dt + h ^ q / dt) := by
  obtain ⟨h₀, dt₀_s, M, hh₀, hdt₀_s, hM0, hM_sub, hboot⟩ :=
    hsConvergence_stability_bound hs hsq hν hT hf hsol hreg hCs hCq hCΔ2 hε
  set wf := wInftyNormR (s + 1) f
  have hwf0 : 0 ≤ wf := wInftyNormR_nonneg (s + 1) f
  set Mw := (1 + advectiveHsBoundPoly s wf (M + 1)) * (M + 1)
  set Cη := charCompBoundPoly s wf Mw
  set CP1 := charDiffBoundPoly s wf M Mw * (2 * M)
  set α₁ := (2 * Cη + Cη ^ 2) + (1 + 2 * Cs ^ 2 * CΔ2) * (1 + Cη) ^ 2 +
    48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 * (1 + Cη) ^ 2
  set Kτ := (48 * (1 + Cs ^ 2 * CΔ2) * CP1 ^ 2 + 6 * (1 + Cs ^ 2 * CΔ2)) *
    consistencyStarConst s ν wf M ^ 2
  set Kρ := 6 * (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set K₀ := (Cs * Cq * M) ^ 2 + (Cq * M) ^ 2
  set Eexp := Real.exp (α₁ * T)
  set Ce := Real.sqrt (Eexp * (K₀ + T * Kτ + 2 * T * Kρ) + 1)
  have hα0 : 0 ≤ α₁ := by
    have := (charCompBoundPoly_pos s wf Mw).le; have := (charDiffBoundPoly_pos s wf M Mw).le
    positivity
  have hKτ0 : 0 ≤ Kτ := by
    have := (charDiffBoundPoly_pos s wf M Mw).le; positivity
  have hKρ0 : 0 ≤ Kρ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hEexp_pos : 0 < Eexp := Real.exp_pos _
  have hCe_pos : 0 < Ce := Real.sqrt_pos.mpr (by positivity)
  have hCe_sq : Ce ^ 2 = Eexp * (K₀ + T * Kτ + 2 * T * Kρ) + 1 := Real.sq_sqrt (by positivity)
  set dt_cfl := 1 / (12 * (wf + 1) * (Mw + 1) + 2 * CP1 + 2)
  have hdt_cfl_pos : 0 < dt_cfl := by
    have := advectiveHsBoundPoly_pos s wf (M + 1)
    have := (charDiffBoundPoly_pos s wf M Mw).le; positivity
  set dt₀ := min dt₀_s dt_cfl
  have hdt₀ : dt₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hdt₀_s.1 hdt_cfl_pos, (min_le_left _ _).trans_lt hdt₀_s.2⟩
  refine ⟨h₀, dt₀, Ce, hh₀, hdt₀, hCe_pos,
    fun {h dt} hh hdt hratio1 hratio2 {Ih} hProj hP1 hP2 hP3 n hnT ↦ ?_⟩
  have hh01 : h ∈ Ioo 0 1 := ⟨hh.1, hh.2.trans hh₀.2⟩
  have hdt_stab : dt ∈ Ioo 0 dt₀_s := ⟨hdt.1, hdt.2.trans_le (min_le_left _ _)⟩
  have hdt01 : dt ∈ Ioo 0 1 := ⟨hdt.1, hdt_stab.2.trans hdt₀_s.2⟩
  have hh0_pos : 0 < h := hh01.1
  have hdt0_pos : 0 < dt := hdt01.1
  have hdt_cfl_le : dt ≤ dt_cfl := hdt.2.le.trans (min_le_right _ _)
  let uh := semiLagrangianIter Ih ν dt f u₀
  let e : ℕ → (UnitAddCircle → ℝ) := fun k x ↦ u ((k : ℝ) * dt) x - uh k x
  have hsol' := (isDiffusiveConservationSolution_iff ν f T u₀ u).mp hsol
  have hreg' := (solutionBochnerRegularity_iff T s q u).mp hreg
  have hu₀_q : MemPeriodicHs q u₀ := by
    simpa [hsol'.1] using (hreg'.1 0 ⟨le_rfl, hT.le⟩).2.1
  have he0_sq : hsStarNorm s (e 0) ^ 2 ≤ K₀ * h ^ (2 * (q - s)) := by
    have hMq0 : sobolevNormT q u₀ ≤ M := by
      simpa [hsol'.1] using (hM_sub 0 ⟨le_rfl, hT.le⟩).2.1
    simpa [e, uh, semiLagrangianIter_zero, hsol'.1] using
      hsStarNorm_init_err_le (by omega) hh01.1.le hh01.2.le hProj hP2 hP3 hu₀_q hMq0
  set B : ℝ := Kτ * dt ^ 3 + Kρ * (h ^ (2 * q) / dt + h ^ (2 * (q - s)))
  have hB0 : 0 ≤ B := by positivity
  have hstep : ∀ k < n,
      hsStarNorm s (e (k + 1)) ^ 2 ≤ (1 + α₁ * dt) * hsStarNorm s (e k) ^ 2 + B := by
    intro k hk
    have hkT : (k : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hdt0_pos.le).trans hnT
    have hk1T : ((k + 1 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdt0_pos.le).trans hnT
    obtain ⟨hk_mem, _, hk_bd⟩ := hboot hh hdt_stab hratio1 hratio2 hProj hP1 hP2 hP3 k hkT
    have hrec := (hs_step_recurrence hs hν hM0 hwf0 hh01.1 hh01.2 hdt01.1 hdt01.2 hratio1 hf
      le_rfl hProj hP1 hP2 hP3 hsol hreg hM_sub (mul_nonneg (Nat.cast_nonneg k) hdt0_pos.le) hk1T
      hk_mem hk_bd (by dsimp only [dt_cfl, Mw, CP1] at hdt_cfl_le; exact hdt_cfl_le)).2
    simpa only [α₁, Kτ, Kρ, Mw, Cη, CP1, e, uh, B] using hrec
  have hgron := discrete_gronwall (E := fun k ↦ hsStarNorm s (e k) ^ 2) (sq_nonneg _) hα0
    hdt01.1.le hB0 hnT hstep n le_rfl
  set R : ℝ := dt + h ^ (q - s) / Real.sqrt dt + h ^ q / dt
  have hR0 : 0 ≤ R := by positivity
  have hdt_sq_le : dt ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ hdt01.1.le (by
      dsimp [R]; linarith [show 0 ≤ h ^ (q - s) / Real.sqrt dt by positivity,
        show 0 ≤ h ^ q / dt by positivity]) 2
  have hq_sq_le : h ^ (2 * q) / dt ^ 2 ≤ R ^ 2 := by
    rw [show h ^ (2 * q) / dt ^ 2 = (h ^ q / dt) ^ 2 by rw [div_pow, ← pow_mul, mul_comm q 2]]
    exact pow_le_pow_left₀ (by positivity) (by
      dsimp [R]; linarith [hdt0_pos, show 0 ≤ h ^ (q - s) / Real.sqrt dt by positivity]) 2
  have hqs_div_le : h ^ (2 * (q - s)) / dt ≤ R ^ 2 := by
    rw [show h ^ (2 * (q - s)) / dt = (h ^ (q - s) / Real.sqrt dt) ^ 2 by
      rw [div_pow, Real.sq_sqrt hdt01.1.le, ← pow_mul, mul_comm (q - s) 2]]
    exact pow_le_pow_left₀ (by positivity) (by
      dsimp [R]; linarith [hdt0_pos, show 0 ≤ h ^ q / dt by positivity]) 2
  have hqs_le : h ^ (2 * (q - s)) ≤ R ^ 2 := by
    have hle1 : h ^ (2 * (q - s)) ≤ h ^ (2 * (q - s)) / dt := by
      have hdiv_eq : h ^ (2 * (q - s)) = (h ^ (2 * (q - s)) / dt) * dt := by
        field_simp [hdt01.1.ne']
      calc h ^ (2 * (q - s)) = (h ^ (2 * (q - s)) / dt) * dt := hdiv_eq
        _ ≤ (h ^ (2 * (q - s)) / dt) * 1 := mul_le_mul_of_nonneg_left hdt01.2.le (by positivity)
        _ = h ^ (2 * (q - s)) / dt := mul_one _
    exact hle1.trans hqs_div_le
  have hnB_eq : (n : ℝ) * B = ((n : ℝ) * dt) *
      (Kτ * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2 + h ^ (2 * (q - s)) / dt)) := by
    dsimp only [B]; field_simp [hdt01.1.ne']
  have hnB_le : (n : ℝ) * B ≤ (T * Kτ + 2 * T * Kρ) * R ^ 2 := by
    rw [hnB_eq]
    calc ((n : ℝ) * dt) * (Kτ * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2 + h ^ (2 * (q - s)) / dt))
        ≤ T * (Kτ * dt ^ 2 + Kρ * (h ^ (2 * q) / dt ^ 2 + h ^ (2 * (q - s)) / dt)) :=
          mul_le_mul_of_nonneg_right hnT (by positivity)
      _ ≤ T * (Kτ * R ^ 2 + Kρ * (R ^ 2 + R ^ 2)) := by gcongr
      _ = (T * Kτ + 2 * T * Kρ) * R ^ 2 := by ring
  have hfin_sq : hsStarNorm s (e n) ^ 2 ≤ (Ce * R) ^ 2 := by
    calc hsStarNorm s (e n) ^ 2
        ≤ Eexp * (hsStarNorm s (e 0) ^ 2 + (n : ℝ) * B) := hgron
      _ ≤ Eexp * (K₀ * R ^ 2 + (T * Kτ + 2 * T * Kρ) * R ^ 2) := by
          gcongr; exact he0_sq.trans (mul_le_mul_of_nonneg_left hqs_le hK₀0)
      _ = Eexp * (K₀ + T * Kτ + 2 * T * Kρ) * R ^ 2 := by ring
      _ ≤ Ce ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
      _ = (Ce * R) ^ 2 := by ring
  exact le_of_sq_le_sq hfin_sq (mul_nonneg hCe_pos.le hR0)

/-- Periodic-flux specialization of `hsConvergence_estimate`. -/
theorem hsConvergence_estimate_periodic {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : UnitAddCircle → ℝ} (hf : MemPeriodicWInfty (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν (periodicLift f) T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce ∧
      ∀ {h dt : ℝ}, h ∈ Set.Ioo 0 h₀ → dt ∈ Set.Ioo 0 dt₀ →
        h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, (n : ℝ) * dt ≤ T →
            hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt (periodicLift f) u₀ n x) ≤
              Ce * (dt + h ^ (q - s) / Real.sqrt dt + h ^ q / dt) :=
  hsConvergence_estimate hs hsq hν hT (memWInftyR_periodicLift hf) hsol hreg hCs hCq hCΔ2 hε

/-- Uniform time-partition specialization ($\Delta t = T / N_t$, $0 \le n \le N_t$) of
`hsConvergence_estimate`. -/
theorem hsConvergence_estimate_uniform {s q : ℕ} (hs : 2 ≤ s) (hsq : s < q)
    {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MemWInftyR (s + 1) f)
    {u₀ : UnitAddCircle → ℝ} {u : ℝ → UnitAddCircle → ℝ}
    (hsol : IsDiffusiveConservationSolution ν f T u₀ u)
    (hreg : SolutionBochnerRegularity T s q u)
    {Cs Cq CΔ2 ε : ℝ} (hCs : 0 < Cs) (hCq : 0 < Cq) (hCΔ2 : 0 < CΔ2) (hε : 0 < ε) :
    ∃ (h₀ dt₀ Ce : ℝ), h₀ ∈ Set.Ioo 0 1 ∧ dt₀ ∈ Set.Ioo 0 1 ∧ 0 < Ce ∧
      ∀ {h : ℝ} {Nt : ℕ}, h ∈ Set.Ioo 0 h₀ → 0 < Nt →
        let dt := T / (Nt : ℝ)
        dt < dt₀ → h ^ (2 * s) / dt ≤ CΔ2 → h ^ (2 * (q - s)) / dt ^ (1 + ε) ≤ CΔ2 →
        ∀ {Ih : (UnitAddCircle → ℝ) → (UnitAddCircle → ℝ)},
          IsHsProjection s Ih → HasOrthogonalSeminorm s Ih →
          HasL2InterpBound s h Cs Ih → HasHsInterpBound s q h Cq Ih →
          ∀ n : ℕ, n ≤ Nt →
            hsStarNorm s (fun x ↦ u ((n : ℝ) * dt) x -
                semiLagrangianIter Ih ν dt f u₀ n x) ≤
              Ce * (dt + h ^ (q - s) / Real.sqrt dt + h ^ q / dt) := by
  obtain ⟨h₀, dt₀, Ce, hh₀, hdt₀, hCe, hest⟩ :=
    hsConvergence_estimate hs hsq hν hT hf hsol hreg hCs hCq hCΔ2 hε
  refine ⟨h₀, dt₀, Ce, hh₀, hdt₀, hCe, fun {h Nt} hh hNt hdt_lt hratio1 hratio2 {Ih}
      hProj hP1 hP2 hP3 n hn ↦ ?_⟩
  let dt := T / (Nt : ℝ)
  have hNt_pos : (0 : ℝ) < (Nt : ℝ) := Nat.cast_pos.mpr hNt
  have hdt_pos : 0 < dt := div_pos hT hNt_pos
  have hnT : (n : ℝ) * dt ≤ T := by
    calc (n : ℝ) * dt ≤ (Nt : ℝ) * (T / (Nt : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt_pos.le
      _ = T := mul_div_cancel₀ T hNt_pos.ne'
  exact hest hh ⟨hdt_pos, hdt_lt⟩ hratio1 hratio2 hProj hP1 hP2 hP3 n hnT

end Papers.arxiv_2508_03455
