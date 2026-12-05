module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07580.MainComplexity
public import Papers.arxiv_2509_07580.SecantUpdates

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Complexity of Lazy, Finite-Difference, PSB, and DFP Variants (`arXiv:2509.07580`, Section 4)

Formalization of all algorithmic variants in Section 4 (`ARp-Lazy`, `ARpapprox-FD`,
`ARp-PSB Lazyrestart`, `ARp-PSB FDrestart`, `ARp-DFP FDrestart`, and `ARp-DFP Lazyrestart`),
Lemmas 4.1–4.2 (`proofArplazy`, `FDoffo`), Theorems 4.1–4.2 (`lazyoffo`, `ComplexARpFD`), and
Corollaries 4.1–4.2 (`PSBcomplex`, `PSBpthree`) and their DFP counterparts, proved under standard
Lean axioms.

## Source correspondence (`lazytensor.tex`)
- Algorithm 2 (`\label{ARpLazy}`), Lemma 4.1 (`\label{proofArplazy}`), Theorem 4.1
  (`\label{lazyoffo}`, L841–881): `IsLazyTensorSeq`, `isTensorApproxStep_of_isLazyTensorSeq`,
  `lazyOracleCalls`, `lazyARpApprox_sosp_complexity`.
- Algorithm 3 (`\label{ARpFD}`), Lemma 4.2 (`\label{FDoffo}`), Theorem 4.2 (`\label{ComplexARpFD}`,
  L886–951): `IsFDTensorSeq`, `isTensorApproxStep_of_isFDTensorSeq`, `fdLowerOracleCalls`,
  `fdARpApprox_sosp_complexity_of_pos`, `fdARpApprox_sosp_complexity_three_le`.
- Algorithms 4–6 & Corollaries 4.1–4.2 (`\label{PSBcomplex}`, `\label{PSBpthree}`, L994–1141):
  `sospIterCap`, `psbLazy_sosp_complexity_two`, `psbFD_sosp_complexity_two`,
  `psbLazy_sosp_complexity_three`, `psbFD_sosp_complexity_three`, `dfpLazy_sosp_complexity_two`,
  `dfpFD_sosp_complexity_two`, `dfpLazy_sosp_complexity_ge_three`, `dfpFD_sosp_complexity_ge_three`,
  and the joint Section 4 non-degenerate trajectory witness
  `exists_nondegenerate_secant_fd_witness`.
-/

public section

namespace Papers.arxiv_2509_07580

open Finset Matrix Optimization
open scoped RealInnerProductSpace

private lemma prefix_of_rules {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hm : 1 ≤ m) {σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hA : 0 ≤ κ_A) (hB : 0 ≤ κ_B) (hC : 1 ≤ κ_C) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hσ0 : σ 0 = σ₀)
    (hstep : ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k))
    (hT : ∀ k ≤ K, IsTensorApproxStep f p m κ_A κ_B κ_C x s T k) :
    IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K := by
  rw [isARpApproxPrefix_iff]
  exact ⟨hm, hσ₀, hθ₁, hθ₂, hA, hB, hC, hσ0,
    fun k hk ↦ ⟨(hstep k hk).1, (hstep k hk).2.1, (hstep k hk).2.2, hT k hk⟩⟩

private lemma sospIterFactor_nonneg_of_prefix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 2 ≤ p) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C : ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {K : ℕ} (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p)
    (hpfx : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K) :
    0 ≤ sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) := by
  have hrec := (isARpApproxPrefix_iff f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K).mp hpfx
  have hσ₀ := hrec.2.1
  have hθ₁ : 0 ≤ θ₁ := by linarith [hrec.2.2.1]
  have hθ₂ : 0 ≤ θ₂ := by linarith [hrec.2.2.2.1]
  have hA := hrec.2.2.2.2.1
  have hC : 0 ≤ κ_C := by linarith [hrec.2.2.2.2.2.2.1]
  have hσ_pos : 0 < sigmaMax f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0) :=
    (hpfx.sigma_pos (Nat.zero_le _)).trans_le
      (hpfx.sigma_le_sigmaMax hp hf h2 hlip h4 h5 (Nat.zero_le _))
  rw [sospIterFactor_def]
  exact add_nonneg
    (mul_nonneg (gradRateCoeff_nonneg hp hlip.1 hσ₀.le hθ₁ hA hC) (Real.rpow_nonneg hσ_pos.le _))
    (mul_nonneg (curvRateCoeff_nonneg p m hlip.1 hσ₀.le hθ₂ hA hC) (Real.rpow_nonneg hσ_pos.le _))

private lemma nat_ceil_sub_one_add_one (A : ℝ) :
    ((Nat.ceil A - 1 : ℕ) : ℝ) + 1 = max 1 (Nat.ceil A : ℝ) := by
  by_cases h0 : Nat.ceil A = 0
  · simp [h0]
  · have h1 : 1 ≤ Nat.ceil A := Nat.pos_of_ne_zero h0
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel, max_eq_right (by exact_mod_cast h1)]

private lemma ceil_iter_ge_and_le {C ε₁ ε₂ q₁ q₂ : ℝ} (hC : 0 ≤ C) (hε₁ : 0 < ε₁) :
    let K : ℕ := Nat.ceil (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂))) - 1
    C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) ≤ (K : ℝ) + 1 ∧
      (K : ℝ) + 1 ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) := by
  intro K
  have hmx : 0 ≤ max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) := le_max_of_le_left (Real.rpow_nonneg hε₁.le _)
  have hA : 0 ≤ C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) := mul_nonneg hC hmx
  have heq : (K : ℝ) + 1 = max 1 (Nat.ceil (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂))) : ℝ) :=
    nat_ceil_sub_one_add_one _
  refine ⟨?_, ?_⟩
  · rw [heq]; exact (Nat.le_ceil _).trans (le_max_right _ _)
  · rw [heq]; exact max_le (le_max_left _ _) ((Nat.ceil_lt_add_one hA).le.trans (le_max_right _ _))

/-- Iteration threshold `K = ⌈C * max(ε₁^{-q₁}, ε₂^{-q₂})⌉ - 1` used in Theorems 4.1–4.2 and
the PSB/DFP complexity corollaries. -/
noncomputable def sospIterCap (C q₁ q₂ ε₁ ε₂ : ℝ) : ℕ :=
  Nat.ceil (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂))) - 1

theorem sospIterCap_def (C q₁ q₂ ε₁ ε₂ : ℝ) :
    sospIterCap C q₁ q₂ ε₁ ε₂ = Nat.ceil (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂))) - 1 := by rfl

private lemma complexity_from_tensor_rule {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C ε₁ ε₂ : ℝ}
    (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂) (hA : 0 ≤ κ_A) (hB : 0 ≤ κ_B) (hC : 1 ≤ κ_C)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k))
    (hT : ∀ k : ℕ, IsTensorApproxStep f p m κ_A κ_B κ_C x s T k) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_A κ_B κ_C (x 0)
    let K : ℕ := sospIterCap C q₁ q₂ ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1),
        ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) := by
  intro q₁ q₂ C K
  have hpfx : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ κ_A κ_B κ_C x s T σ K :=
    prefix_of_rules hm hσ₀ hθ₁ hθ₂ hA hB hC hσ0 (fun k _ ↦ hstep k) (fun k _ ↦ hT k)
  have hC_nn := sospIterFactor_nonneg_of_prefix hp hf h2 hlip h4 h5 hpfx
  obtain ⟨hge, hle⟩ := ceil_iter_ge_and_le (q₁ := q₁) (q₂ := q₂) hC_nn hε₁
  exact ⟨hpfx.exists_joint_sosp_iterate hp hε₁ hε₂ hf h2 hlip h4 h5 le_rfl hge, hle⟩

private lemma exact_sosp_of_vanishing_fd_step {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m)
    (hf : ContDiff ℝ p f) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} {θ₁ θ₂ : ℝ} {K : ℕ}
    (hstep : ∀ k ≤ K, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k))
    {r : ℕ} (hrK : r ≤ K) (hr_nonpos : fdStepSize m s r ≤ 0) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) :
    ∃ j ∈ Finset.Icc 1 (K + 1),
      ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j)) := by
  have hr_ne0 : r ≠ 0 := by intro h0; subst h0; linarith [fdStepSize_zero_pos hm s (n := n)]
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
  have hs_prev : s (r - 1) = 0 := step_eq_zero_of_fdStepSize_nonpos hm hr1 hr_nonpos
  have hx_eq : x r = x (r - 1) := by
    simpa [Nat.sub_add_cancel hr1, hs_prev] using (hstep (r - 1) (by omega)).1
  have hst := (hstep (r - 1) (by omega)).2.2; rw [hs_prev] at hst
  have hgrad := fderiv_eq_zero_of_isARpStep_zero (by omega : 2 ≤ p) hst
  have hcurv := trueNegCurv_eq_zero_of_isARpStep_zero hp hf hst
  rw [trueNegCurv_def, max_eq_left_iff] at hcurv
  refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, ?_, ?_⟩
  · rw [hx_eq, hgrad, norm_zero]; exact hε₁.le
  · rw [hx_eq]; linarith

private lemma fd_unconditional_three_le {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m)
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_C ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hC : 1 ≤ κ_C) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k))
    (hT_cond : ∀ k : ℕ, (∀ r ≤ k, r % m = 0 → 0 < fdStepSize m s r) →
      IsTensorApproxStep f p m (L_p / 2) (L_p / 2) κ_C x s T k) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C (x 0)
    let K : ℕ := sospIterCap C q₁ q₂ ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1),
        ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧ -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) := by
  intro q₁ q₂ C K
  have hL_nn : 0 ≤ L_p / 2 := div_nonneg hlip.1 zero_le_two
  by_cases hpos : ∀ r ≤ K, r % m = 0 → 0 < fdStepSize m s r
  · have hpfx : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C x s T σ K :=
      prefix_of_rules hm hσ₀ hθ₁ hθ₂ hL_nn hL_nn hC hσ0 (fun k _ ↦ hstep k)
        (fun k hk ↦ hT_cond k fun r hr hmod ↦ hpos r (hr.trans hk) hmod)
    have hC_nn := sospIterFactor_nonneg_of_prefix (by omega : 2 ≤ p) hf h2 hlip h4 h5 hpfx
    obtain ⟨hge, hle⟩ := ceil_iter_ge_and_le (q₁ := q₁) (q₂ := q₂) hC_nn hε₁
    exact ⟨hpfx.exists_joint_sosp_iterate (by omega) hε₁ hε₂ hf h2 hlip h4 h5 le_rfl hge, hle⟩
  · push Not at hpos; obtain ⟨r₀, hr₀K, -, hr₀_le⟩ := hpos
    have hex_sosp := exact_sosp_of_vanishing_fd_step hp hm hf (K := K) (fun k _ ↦ hstep k)
      hr₀K hr₀_le hε₁ hε₂
    have hpfx0 : IsARpApproxPrefix f p m σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C x s T σ 0 :=
      prefix_of_rules hm hσ₀ hθ₁ hθ₂ hL_nn hL_nn hC hσ0 (fun k _ ↦ hstep k) fun k hk ↦ by
        rw [Nat.eq_zero_of_le_zero hk]
        exact hT_cond 0 fun r hr _ ↦ by
          rw [Nat.eq_zero_of_le_zero hr]; exact fdStepSize_zero_pos hm s
    have hC_nn := sospIterFactor_nonneg_of_prefix (by omega : 2 ≤ p) hf h2 hlip h4 h5 hpfx0
    obtain ⟨-, hle⟩ := ceil_iter_ge_and_le (q₁ := q₁) (q₂ := q₂) hC_nn hε₁
    exact ⟨hex_sosp, hle⟩

/-! ### Section 1: Lazy Exact-Tensor Variant (`ARp-Lazy`, Algorithm 2, Lemma 4.1, Theorem 4.1) -/

/-- Tensor sequence rule of Algorithm 2 (`ARp-Lazy`, `\label{ARpLazy}`, L851–859):
`T k = ∇^p f(x k)` when `k % m = 0`, and `T k = T (k - 1)` otherwise. -/
def IsLazyTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k) else T k = T (k - 1)

theorem isLazyTensorSeq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsLazyTensorSeq f p m T x =
      ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k) else T k = T (k - 1) := by rfl

@[simp, grind =]
theorem isLazyTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsLazyTensorSeq f p m T x ↔
      ∀ k : ℕ, if k % m = 0 then T k = iteratedFDeriv ℝ p f (x k) else T k = T (k - 1) := by rfl

/-- Lemma 4.1 (`proofArplazy`, L864–869): Algorithm 2 (`ARp-Lazy`) satisfies Condition 2.1
(`IsTensorApproxStep`) unconditionally with `κ_A = 0`, `κ_B = 0`, and `κ_C = 1`. -/
theorem isTensorApproxStep_of_isLazyTensorSeq {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ}
    (hT : IsLazyTensorSeq f p m T x) (k : ℕ) : IsTensorApproxStep f p m 0 0 1 x s T k := by
  have hk := hT k
  by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; simp [isTensorApproxStep_of_mod_eq_zero hmod, hk]
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, one_mul, hk]

/-- Number of derivative-bundle oracle calls over iterations `0, …, K` for `ARp-Lazy`:
`K + 1` evaluations of `{∇^i f}_{i=1}^{p-1}` plus `K / m + 1` evaluations of `∇^p f`. -/
def lazyOracleCalls (m K : ℕ) : ℕ := (K + 1) + (K / m + 1)

theorem lazyOracleCalls_def (m K : ℕ) : lazyOracleCalls m K = (K + 1) + (K / m + 1) := by rfl

/-- Exact refresh count `# {k ≤ K | k % m = 0} = K / m + 1` when `1 ≤ m`. -/
theorem card_refresh_Icc_eq {m : ℕ} (hm : 1 ≤ m) (K : ℕ) :
    ((Finset.range (K + 1)).filter (· % m = 0)).card = K / m + 1 := by
  have himg : (Finset.range (K + 1)).filter (· % m = 0) =
      (Finset.range (K / m + 1)).image (m * ·) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hmod⟩
      refine ⟨k / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp hk)), ?_⟩
      have hdiv := Nat.div_add_mod k m
      rw [hmod, add_zero] at hdiv; exact hdiv
    · rintro ⟨q, hq, rfl⟩
      have hmul_le : m * q ≤ m * (K / m) := Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp hq)
      exact ⟨Nat.lt_succ_of_le (hmul_le.trans (Nat.mul_div_le K m)), Nat.mul_mod_right m q⟩
  rw [himg, Finset.card_image_of_injective _ fun a b hab ↦ Nat.eq_of_mul_eq_mul_left hm hab,
    Finset.card_range]

theorem lazyOracleCalls_le_two_mul (m K : ℕ) :
    lazyOracleCalls m K ≤ 2 * (K + 1) := by
  rw [lazyOracleCalls_def]; have hle : K / m ≤ K := Nat.div_le_self K m; omega

/-- Theorem 4.1 (`lazyoffo`, L873–880): global iteration and derivative-evaluation complexity of
Algorithm 2 (`ARp-Lazy`) under Assumptions 1–5. -/
theorem lazyARpApprox_sosp_complexity {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ}
    (hp : 2 ≤ p) (hm : 1 ≤ m) {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (h4 : HasLowerBoundedIntermDerivs f p κ_high) (h5 : HasBoundedPthDeriv f p κ_p)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsLazyTensorSeq f p m T x)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ 0 0 1 (x 0)
    let K : ℕ := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      lazyOracleCalls m K ≤ 2 * (K + 1) := by
  intro q₁ q₂ C K
  obtain ⟨hsosp, hle⟩ := complexity_from_tensor_rule hp hm hσ₀ hθ₁ hθ₂ le_rfl le_rfl le_rfl
    hε₁ hε₂ hf h2 hlip h4 h5 hσ0 hstep fun k ↦ isTensorApproxStep_of_isLazyTensorSeq hT k
  exact ⟨hsosp, hle, lazyOracleCalls_le_two_mul m K⟩

/-! ### Section 2: Finite-Difference Variant (`ARpapprox-FD`, Algorithm 3, Lemma 4.2, Sec. 4.2) -/

/-- Tensor sequence rule of Algorithm 3 (`ARpapprox-FD`, `\label{ARpFD}`, L897–910):
`T k = fdSymTensor f p (x k) (fdStepSize m s k)` when `k % m = 0`, and `T k = T (k - 1)` else. -/
def IsFDTensorSeq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ, if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k) else T k = T (k - 1)

theorem isFDTensorSeq_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFDTensorSeq f p m T x s = ∀ k : ℕ,
      if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
      else T k = T (k - 1) := by rfl

@[simp, grind =]
theorem isFDTensorSeq_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p m : ℕ)
    (T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFDTensorSeq f p m T x s ↔ ∀ k : ℕ,
      if k % m = 0 then T k = fdSymTensor f p (x k) (fdStepSize m s k)
      else T k = T (k - 1) := by rfl

/-- Lemma 4.2 (`FDoffo`, L918–940): under `k % m = 0 → 0 < fdStepSize m s k`, Algorithm 3
(`ARpapprox-FD`) satisfies Condition 2.1 with `κ_A = L_p / 2`, `κ_B = L_p / 2`, `κ_C = 1`. -/
theorem isTensorApproxStep_of_isFDTensorSeq {n p m : ℕ} [NeZero n] (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L_p : ℝ} (hf : ContDiff ℝ p f)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} (hT : IsFDTensorSeq f p m T x s) {k : ℕ}
    (hh : k % m = 0 → 0 < fdStepSize m s k) :
    IsTensorApproxStep f p m (L_p / 2) (L_p / 2) 1 x s T k := by
  have hk := hT k
  by_cases hmod : k % m = 0
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_eq_zero hmod, hk]
    exact norm_fdSymTensor_fdStepSize_sub_le hp hf hlip (x k) s (hh hmod)
  · simp only [hmod, ↓reduceIte] at hk; rw [isTensorApproxStep_of_mod_ne_zero hmod, one_mul, hk]

/-- Evaluations of lower-order derivatives `{∇^i f}_{i=1}^{p-1}` over iterations `0, …, K`:
`K + 1` base evaluations plus `n` perturbed `(p - 1)`-st derivative evaluations at each refresh. -/
def fdLowerOracleCalls (n m K : ℕ) : ℕ := (K + 1) + n * (K / m + 1)

theorem fdLowerOracleCalls_def (n m K : ℕ) :
    fdLowerOracleCalls n m K = (K + 1) + n * (K / m + 1) := by rfl

theorem fdLowerOracleCalls_le_mul (m n K : ℕ) :
    fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  rw [fdLowerOracleCalls_def]
  have hdiv : K / m + 1 ≤ K + 1 := Nat.succ_le_succ (Nat.div_le_self K m)
  nlinarith

private lemma fd_complexity_conclusion {n p m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ κ_C ε₁ ε₂ : ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hmain : let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
      let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C (x 0)
      let K' := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K' + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
          -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
        (K' + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C (x 0)
    let K' := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K' + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K' + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      fdLowerOracleCalls n m K' ≤ (n + 1) * (K' + 1) := by
  intro q₁ q₂ C K'
  rcases hmain with ⟨hsosp, hle⟩
  exact ⟨hsosp, hle, fdLowerOracleCalls_le_mul m n K'⟩

/-- Theorem 4.2 (`ComplexARpFD`, L943–950) for all `p ≥ 2` when finite-difference refresh step
sizes remain positive (`k % m = 0 → 0 < fdStepSize m s k`). -/
theorem fdARpApprox_sosp_complexity_of_pos {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m)
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsFDTensorSeq f p m T x s) (hh : ∀ k : ℕ, k % m = 0 → 0 < fdStepSize m s k)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) 1 (x 0)
    let K := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  exact fd_complexity_conclusion (complexity_from_tensor_rule hp hm hσ₀ hθ₁ hθ₂
    (div_nonneg hlip.1 zero_le_two) (div_nonneg hlip.1 zero_le_two) le_rfl hε₁ hε₂ hf h2 hlip h4 h5
    hσ0 hstep fun k ↦ isTensorApproxStep_of_isFDTensorSeq (by omega) hf hlip hT (hh k))

/-- Unconditional Theorem 4.2 (`ComplexARpFD`, L943–950) for `p ≥ 3`: even if a refresh step size
vanishes (`fdStepSize m s r ≤ 0`), the preceding step `s (r - 1) = 0` already yields an exact
second-order stationary point `x r`. -/
theorem fdARpApprox_sosp_complexity_three_le {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m)
    {f_low L_p κ_high κ_p σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ}
    {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀) (hT : IsFDTensorSeq f p m T x s)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) 1 (x 0)
    let K := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  exact fd_complexity_conclusion (fd_unconditional_three_le hp hm hσ₀ hθ₁ hθ₂ le_rfl hε₁ hε₂
    hf h2 hlip h4 h5 hσ0 hstep fun k hk ↦
      isTensorApproxStep_of_isFDTensorSeq (by omega) hf hlip hT (hk k le_rfl))

/-! ### Section 3: PSB and DFP Complexity Corollaries (Section 4.3, Corollaries 4.1–4.2 & L1141) -/

/-- Corollary 4.1 (`PSBcomplex`, L1052–1057), `AR2-PSB Lazyrestart` for `p = 2` under
Assumptions 1–3 only: `O(max ε₁^{-3/2} ε₂^{-3})` iterations and gradient/Hessian evaluations. -/
theorem psbLazy_sosp_complexity_two {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {f_low L_2 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsPSBLazyTensorSeq f 2 m x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 3 ∧
      IsARpStep f 2 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let C := sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ 0 0 1 (x 0)
    let K : ℕ := sospIterCap C (3 / 2) 3 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) + 1) ∧
      lazyOracleCalls m K ≤ 2 * (K + 1) := by
  intro C K
  have h := complexity_from_tensor_rule (p := 2) le_rfl hm hσ₀ hθ₁ hθ₂ le_rfl le_rfl le_rfl hε₁
    hε₂ hf h2 hlip (hasLowerBoundedIntermDerivs_of_le_three f (by omega))
    (hasBoundedPthDeriv_two f 0) hσ0 hstep (isTensorApproxStep_of_isPSBLazyTensorSeq hT)
  have hq1 : (((2 : ℕ) : ℝ) + 1) / (2 : ℕ) = (3 / 2 : ℝ) := by norm_num
  have hq2 : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, lazyOracleCalls_le_two_mul m K⟩

/-- Corollary 4.1 (`PSBcomplex`, L1052–1057), `AR2-PSB FDrestart` for `p = 2` under
Assumptions 1–3 only and nonvanishing finite-difference refresh steps (`k % m = 0 → 0 < h_k`):
`O(n max ε₁^{-3/2} ε₂^{-3})` gradient evaluations. -/
theorem psbFD_sosp_complexity_two {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {f_low L_2 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 2 L_2) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsPSBFDTensorSeq f 2 m x s T) (hh : ∀ k : ℕ, k % m = 0 → 0 < fdStepSize m s k)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 3 ∧
      IsARpStep f 2 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let C := sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ (L_2 / 2) (L_2 / 2) 1 (x 0)
    let K : ℕ := sospIterCap C (3 / 2) 3 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  intro C K
  have hL_nn : 0 ≤ L_2 / 2 := div_nonneg hlip.1 zero_le_two
  have h := complexity_from_tensor_rule (p := 2) le_rfl hm hσ₀ hθ₁ hθ₂ hL_nn hL_nn le_rfl hε₁ hε₂
    hf h2 hlip (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0)
    hσ0 hstep fun k ↦ isTensorApproxStep_of_isPSBFDTensorSeq one_le_two hf hlip hT (hh k)
  have hq1 : (((2 : ℕ) : ℝ) + 1) / (2 : ℕ) = (3 / 2 : ℝ) := by norm_num
  have hq2 : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, fdLowerOracleCalls_le_mul m n K⟩

/-- Corollary 4.2 (`PSBpthree`, L1062–1064), `AR3-PSB Lazyrestart` unconditionally for `p = 3`
under Assumptions 1–5 (`O(max ε₁^{-4/3} ε₂^{-2})` iterations/evaluations). -/
theorem psbLazy_sosp_complexity_three {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁)
    (hθ₂ : 1 < θ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsPSBLazyTensorSeq f 3 m x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 4 ∧
      IsARpStep f 3 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let C := sospIterFactor f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ 0 0 1 (x 0)
    let K : ℕ := sospIterCap C (4 / 3) 2 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(4 / 3 : ℝ))) (ε₂ ^ (-2 : ℝ)) + 1) ∧
      lazyOracleCalls m K ≤ 2 * (K + 1) := by
  intro C K
  have h := complexity_from_tensor_rule (p := 3) (by decide) hm hσ₀ hθ₁ hθ₂ le_rfl le_rfl le_rfl
    hε₁ hε₂ hf h2 hlip h4 h5 hσ0 hstep (isTensorApproxStep_of_isPSBLazyTensorSeq hT)
  have hq1 : (((3 : ℕ) : ℝ) + 1) / (3 : ℕ) = (4 / 3 : ℝ) := by norm_num
  have hq2 : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, lazyOracleCalls_le_two_mul m K⟩

/-- Corollary 4.2 (`PSBpthree`, L1062–1064), `AR3-PSB FDrestart` **unconditionally** for `p = 3`
under Assumptions 1–5 (`O(n max ε₁^{-4/3} ε₂^{-2})` gradient and Hessian evaluations). -/
theorem psbFD_sosp_complexity_three {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁)
    (hθ₂ : 1 < θ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ 3 f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f 3 L_3) (h4 : HasLowerBoundedIntermDerivs f 3 κ_high)
    (h5 : HasBoundedPthDeriv f 3 κ_3) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×3]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsPSBFDTensorSeq f 3 m x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 4 ∧
      IsARpStep f 3 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let C := sospIterFactor f 3 m f_low L_3 κ_high κ_3 σ₀ θ₁ θ₂ (L_3 / 2) (L_3 / 2) 1 (x 0)
    let K : ℕ := sospIterCap C (4 / 3) 2 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(4 / 3 : ℝ))) (ε₂ ^ (-2 : ℝ)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  intro C K
  have h := fd_unconditional_three_le (p := 3) le_rfl hm hσ₀ hθ₁ hθ₂ le_rfl hε₁ hε₂ hf h2 hlip
    h4 h5 hσ0 hstep fun k hk ↦
      isTensorApproxStep_of_isPSBFDTensorSeq (by decide) hf hlip hT (hk k le_rfl)
  have hq1 : (((3 : ℕ) : ℝ) + 1) / (3 : ℕ) = (4 / 3 : ℝ) := by norm_num
  have hq2 : (((3 : ℕ) : ℝ) + 1) / (((3 : ℕ) : ℝ) - 1) = (2 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, fdLowerOracleCalls_le_mul m n K⟩

/-- DFP complexity corollary (`\label{ARpDFP}`, L1141) for lazy restarts and `p = 2` under
Assumptions 1–3 and `0 < μ ≤ L`, `0 < ς`. -/
theorem dfpLazy_sosp_complexity_two {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {L μ ς f_low L_2 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς)
    (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y) (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ → EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ}
    {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀) (hT : IsDFPLazyTensorSeq f 2 m L μ ς x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 3 ∧
      IsARpStep f 2 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let κ_C := kappaMaxDFP L μ ς ^ 2
    let C := sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ 0 0 κ_C (x 0)
    let K : ℕ := sospIterCap C (3 / 2) 3 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) + 1) ∧
      lazyOracleCalls m K ≤ 2 * (K + 1) := by
  intro κ_C C K
  have h := complexity_from_tensor_rule (p := 2) le_rfl hm hσ₀ hθ₁ hθ₂ le_rfl le_rfl
    (one_le_kappaMaxDFP_pow hμ hμL hς 2) hε₁ hε₂ hf h2 hlip
    (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0) hσ0 hstep
    (isTensorApproxStep_of_isDFPLazyTensorSeq hμ hμL hς hT)
  have hq1 : (((2 : ℕ) : ℝ) + 1) / (2 : ℕ) = (3 / 2 : ℝ) := by norm_num
  have hq2 : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, lazyOracleCalls_le_two_mul m K⟩

/-- DFP complexity corollary (`\label{ARpDFP}`, L1141) for finite-difference restarts (`p = 2`)
under Assumptions 1–3, `0 < μ ≤ L`, `0 < ς`, and nonvanishing refresh steps. -/
theorem dfpFD_sosp_complexity_two {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    (hm : 1 ≤ m) {L μ ς f_low L_2 σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς)
    (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hf : ContDiff ℝ 2 f) (h2 : ∀ y, f_low ≤ f y) (hlip : HasLipschitzIteratedFDeriv f 2 L_2)
    {x s : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ → EuclideanSpace ℝ (Fin n) [×2]→L[ℝ] ℝ}
    {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀) (hT : IsDFPFDTensorSeq f 2 m L μ ς x s T)
    (hh : ∀ k : ℕ, k % m = 0 → 0 < fdStepSize m s k)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ 3 ∧
      IsARpStep f 2 θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let κ_C := kappaMaxDFP L μ ς ^ 2
    let C := sospIterFactor f 2 m f_low L_2 0 0 σ₀ θ₁ θ₂ (L_2 / 2) (L_2 / 2) κ_C (x 0)
    let K : ℕ := sospIterCap C (3 / 2) 3 ε₁ ε₂
    (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-(3 / 2 : ℝ))) (ε₂ ^ (-3 : ℝ)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  intro κ_C C K
  have hL_nn : 0 ≤ L_2 / 2 := div_nonneg hlip.1 zero_le_two
  have h := complexity_from_tensor_rule (p := 2) le_rfl hm hσ₀ hθ₁ hθ₂ hL_nn hL_nn
    (one_le_kappaMaxDFP_pow hμ hμL hς 2) hε₁ hε₂ hf h2 hlip
    (hasLowerBoundedIntermDerivs_of_le_three f (by omega)) (hasBoundedPthDeriv_two f 0) hσ0 hstep
    fun k ↦ isTensorApproxStep_of_isDFPFDTensorSeq one_le_two hμ hμL hς hf hlip hT (hh k)
  have hq1 : (((2 : ℕ) : ℝ) + 1) / (2 : ℕ) = (3 / 2 : ℝ) := by norm_num
  have hq2 : (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) - 1) = (3 : ℝ) := by norm_num
  dsimp only at h; rw [hq1, hq2] at h
  exact ⟨h.1, h.2, fdLowerOracleCalls_le_mul m n K⟩

/-- Unconditional DFP complexity corollary (`\label{ARpDFP}`, L1141) for lazy restarts and `3 ≤ p`
under Assumptions 1–5 and `0 < μ ≤ L`, `0 < ς`. -/
theorem dfpLazy_sosp_complexity_ge_three {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m) {L μ ς f_low L_p κ_high κ_p σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsDFPLazyTensorSeq f p m L μ ς x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let κ_C := kappaMaxDFP L μ ς ^ p
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ 0 0 κ_C (x 0)
    let K : ℕ := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      lazyOracleCalls m K ≤ 2 * (K + 1) := by
  intro q₁ q₂ κ_C C K
  obtain ⟨hsosp, hle⟩ := complexity_from_tensor_rule (by omega) hm hσ₀ hθ₁ hθ₂ le_rfl le_rfl
    (one_le_kappaMaxDFP_pow hμ hμL hς p) hε₁ hε₂ hf h2 hlip h4 h5 hσ0 hstep
    (isTensorApproxStep_of_isDFPLazyTensorSeq hμ hμL hς hT)
  exact ⟨hsosp, hle, lazyOracleCalls_le_two_mul m K⟩

/-- **Unconditional** DFP finite-difference complexity corollary (`ARp-DFP FDrestart`, L1141) for
all `3 ≤ p` under Assumptions 1–5 and `0 < μ ≤ L`, `0 < ς`. -/
theorem dfpFD_sosp_complexity_ge_three {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p m : ℕ} (hp : 3 ≤ p) (hm : 1 ≤ m) {L μ ς f_low L_p κ_high κ_p σ₀ θ₁ θ₂ ε₁ ε₂ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hς : 0 < ς) (hσ₀ : 0 < σ₀) (hθ₁ : 1 < θ₁) (hθ₂ : 1 < θ₂)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hf : ContDiff ℝ p f) (h2 : ∀ y, f_low ≤ f y)
    (hlip : HasLipschitzIteratedFDeriv f p L_p) (h4 : HasLowerBoundedIntermDerivs f p κ_high)
    (h5 : HasBoundedPthDeriv f p κ_p) {x s : ℕ → EuclideanSpace ℝ (Fin n)}
    {T : ℕ → EuclideanSpace ℝ (Fin n) [×p]→L[ℝ] ℝ} {σ : ℕ → ℝ} (hσ0 : σ 0 = σ₀)
    (hT : IsDFPFDTensorSeq f p m L μ ς x s T)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p θ₁ θ₂ (T k) (σ k) (x k) (s k)) :
    let q₁ : ℝ := ((p : ℝ) + 1) / (p : ℝ); let q₂ : ℝ := ((p : ℝ) + 1) / ((p : ℝ) - 1)
    let κ_C := kappaMaxDFP L μ ς ^ p
    let C := sospIterFactor f p m f_low L_p κ_high κ_p σ₀ θ₁ θ₂ (L_p / 2) (L_p / 2) κ_C (x 0)
    let K := sospIterCap C q₁ q₂ ε₁ ε₂; (∃ j ∈ Finset.Icc 1 (K + 1), ‖fderiv ℝ f (x j)‖ ≤ ε₁ ∧
        -ε₂ ≤ Matrix.minEigenvalue (hessianMatrix f (x j))) ∧
      (K + 1 : ℝ) ≤ max 1 (C * max (ε₁ ^ (-q₁)) (ε₂ ^ (-q₂)) + 1) ∧
      fdLowerOracleCalls n m K ≤ (n + 1) * (K + 1) := by
  exact fd_complexity_conclusion (fd_unconditional_three_le hp hm hσ₀ hθ₁ hθ₂
    (one_le_kappaMaxDFP_pow hμ hμL hς p) hε₁ hε₂ hf h2 hlip h4 h5 hσ0 hstep fun k hk ↦
      isTensorApproxStep_of_isDFPFDTensorSeq (by omega) hμ hμL hς hf hlip hT (hk k le_rfl))

private noncomputable def quadObj2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2

private lemma quadObj2_contDiff : ContDiff ℝ ⊤ quadObj2 :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma fderiv_quadObj2 (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ quadObj2 y = innerSL ℝ y := by
  have h1 := (hasFDerivAt_norm_rpow y (by norm_num : (1 : ℝ) < 2)).const_mul (1 / 2 : ℝ)
  have h2 : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ (2 : ℝ)) = quadObj2 :=
    funext fun z ↦ by rw [Real.rpow_two, quadObj2]
  rw [← h2, h1.fderiv]
  ext v; simp [innerSL_apply_apply]

private lemma iteratedFDeriv_two_quadObj2 (y : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 quadObj2 y = bilinearTensor 1 := by
  have hfd2 : fderiv ℝ (fderiv ℝ quadObj2) y = innerSL ℝ := by
    rw [show fderiv ℝ quadObj2 = ⇑(innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) from
      funext fderiv_quadObj2]
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).hasFDerivAt.fderiv
  ext v
  rw [show v = ![v 0, v 1] by ext k; fin_cases k <;> rfl, iteratedFDeriv_two_apply, hfd2,
    bilinearTensor_apply, map_one, one_apply_eq_self]
  rfl

private lemma iteratedFDeriv_three_quadObj2 (y : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 quadObj2 y = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
    show iteratedFDeriv ℝ 2 quadObj2 = fun _ ↦ bilinearTensor 1 from
      funext iteratedFDeriv_two_quadObj2]
  simp

private lemma quadObj2_min_step_ne_zero {p : ℕ} (hp : p = 2 ∨ p = 3)
    (T : EuclideanSpace ℝ (Fin 2) [×p]→L[ℝ] ℝ)
    (hT : ∀ z, T (fun _ ↦ z) = if p = 2 then ‖z‖ ^ 2 else 0)
    {σ : ℝ} (hσ : 0 < σ) {x s : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (hs_min : IsMinOn (regularizedModel quadObj2 p T σ x) Set.univ s) :
    s ≠ 0 ∧ x + s ≠ 0 := by
  have hpoly : regularizedModel quadObj2 p T σ x =
      (fun w ↦ quadObj2 x + ⟪x, w⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2) +
        (fun w ↦ (σ / ((p + 1).factorial : ℝ)) * ‖w‖ ^ ((p + 1 : ℕ) : ℝ)) := by
    rcases hp with rfl | rfl
    · ext w; simp only [Pi.add_apply]; rw [regularizedModel_def, inexactTaylorPoly_def,
        Real.rpow_natCast, show 2 - 1 = 1 from rfl, highOrderTaylorPoly_succ,
        highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one, add_sub_cancel_left,
        fderiv_quadObj2, innerSL_apply_apply, hT w]
      simp [Nat.factorial_two]
    · ext w; simp only [Pi.add_apply]; rw [regularizedModel_def, inexactTaylorPoly_def,
        Real.rpow_natCast, show 3 - 1 = 2 from rfl, highOrderTaylorPoly_succ,
        highOrderTaylorPoly_succ, highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one,
        iteratedDirectionalDeriv_def, add_sub_cancel_left, fderiv_quadObj2, innerSL_apply_apply,
        iteratedFDeriv_two_quadObj2, hT w]
      have harg : (fun _ : Fin 2 ↦ w) = ![w, w] := by ext k; fin_cases k <;> rfl
      rw [harg, bilinearTensor_apply, map_one, one_apply_eq_self]
      simp [Nat.factorial_two]
  have hq1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      quadObj2 x + ⟪x, w⟫ + (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ x + innerSL ℝ s) s := by
    have ha : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ quadObj2 x + ⟪x, w⟫)
        (0 + innerSL ℝ x) s :=
      (hasFDerivAt_const (quadObj2 x) s).add (innerSL ℝ x).hasFDerivAt
    have hb : HasFDerivAt quadObj2 (innerSL ℝ s) s := by
      rw [← fderiv_quadObj2 s]
      exact (quadObj2_contDiff.differentiable (by simp) s).hasFDerivAt
    exact (ha.add hb).congr_fderiv (by rw [zero_add])
  have hd2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
      (σ / ((p + 1).factorial : ℝ)) * ‖w‖ ^ ((p + 1 : ℕ) : ℝ))
      ((σ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) • innerSL ℝ s) s := by
    refine ((hasFDerivAt_norm_rpow s hq1).const_mul
      (σ / ((p + 1).factorial : ℝ))).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hp2 : ((p + 1 : ℕ) : ℝ) - 2 = ((p - 1 : ℕ) : ℝ) := by
      rcases hp with rfl | rfl <;> norm_num
    rw [hp2, Real.rpow_natCast]
    have hfac : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    field_simp [(by positivity : ((p : ℝ) + 1) ≠ 0), (by positivity : (p.factorial : ℝ) ≠ 0)]
    push_cast; ring
  have hcrit : fderiv ℝ (regularizedModel quadObj2 p T σ x) s = 0 :=
    IsLocalMin.fderiv_eq_zero (hs_min.isLocalMin Filter.univ_mem)
  rw [hpoly, (hd1.add hd2).fderiv] at hcrit
  have hvec : x + s + (σ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) • s = 0 := by
    let z := x + s + (σ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) • s
    have h0 : (innerSL ℝ x + innerSL ℝ s +
        (σ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) • innerSL ℝ s) z = 0 := by
      rw [hcrit, zero_apply]
    have hzz : ⟪z, z⟫ = 0 := by
      have h1 : ⟪z, z⟫ = (innerSL ℝ x + innerSL ℝ s +
          (σ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) • innerSL ℝ s) z := by
        simp only [z, add_apply, smul_apply, smul_eq_mul,
          innerSL_apply_apply, inner_add_left, real_inner_smul_left]
      exact h1.trans h0
    exact inner_self_eq_zero.mp hzz
  have hs0 : s ≠ 0 := fun hs ↦ hx (by simpa [hs] using hvec)
  have hxs0 : x + s ≠ 0 := fun hxs ↦ by
    rw [hxs, zero_add, smul_eq_zero] at hvec
    rcases hvec with hcoef | hs
    · have h1 : 0 < σ / (p.factorial : ℝ) := by positivity
      have h2 : 0 < ‖s‖ ^ (p - 1) := pow_pos (norm_pos_iff.mpr hs0) _
      linarith [mul_pos h1 h2]
    · exact hs0 hs
  exact ⟨hs0, hxs0⟩

/-- Unconditional non-degenerate trajectory witness on `EuclideanSpace ℝ (Fin 2)` (`m = 2`) for both
`p = 2` and `p = 3` jointly satisfying all hypotheses of the Section 4 complexity theorems
(`ARp-Lazy`, `ARpapprox-FD` with strictly positive refresh step sizes `0 < fdStepSize 2 s k`,
`ARp-PSB`, and `ARp-DFP` with active guarded updates). -/
theorem exists_nondegenerate_secant_fd_witness {p : ℕ} (hp : p = 2 ∨ p = 3) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    ContDiff ℝ p f ∧ (∀ y, 0 ≤ f y) ∧ HasLipschitzIteratedFDeriv f p 0 ∧
      HasLowerBoundedIntermDerivs f p 0 ∧ HasBoundedPthDeriv f p 1 ∧
      ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2))
        (T : ℕ → EuclideanSpace ℝ (Fin 2) [×p]→L[ℝ] ℝ) (σ : ℕ → ℝ),
        x 0 ≠ 0 ∧ (∀ k, s k ≠ 0) ∧ (∀ k, 0 < fdStepSize 2 s k) ∧ σ 0 = 1 ∧
        (∀ k, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
          IsARpStep f p 2 2 (T k) (σ k) (x k) (s k)) ∧
        IsLazyTensorSeq f p 2 T x ∧ IsFDTensorSeq f p 2 T x s ∧
        IsPSBLazyTensorSeq f p 2 x s T ∧ IsPSBFDTensorSeq f p 2 x s T ∧
        IsDFPLazyTensorSeq f p 2 2 (1 / 2) 1 x s T ∧
        IsDFPFDTensorSeq f p 2 2 (1 / 2) 1 x s T := by
  change ContDiff ℝ p quadObj2 ∧ (∀ y, 0 ≤ quadObj2 y) ∧ HasLipschitzIteratedFDeriv quadObj2 p 0 ∧
    HasLowerBoundedIntermDerivs quadObj2 p 0 ∧ HasBoundedPthDeriv quadObj2 p 1 ∧ _
  let f := quadObj2
  have hf_cd : ContDiff ℝ p f := quadObj2_contDiff.of_le le_top
  have h2 : ∀ y, 0 ≤ f y := fun y ↦ by dsimp [f, quadObj2]; positivity
  let T₀ : EuclideanSpace ℝ (Fin 2) [×p]→L[ℝ] ℝ :=
    if h : p = 2 then h ▸ bilinearTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
  have hT_exact : ∀ z, iteratedFDeriv ℝ p f z = T₀ := fun z ↦ by
    rcases hp with rfl | rfl
    · simp [T₀, f, iteratedFDeriv_two_quadObj2]
    · simp [T₀, f, iteratedFDeriv_three_quadObj2]
  have hT_diag : ∀ z, T₀ (fun _ ↦ z) = if p = 2 then ‖z‖ ^ 2 else 0 := fun z ↦ by
    rcases hp with rfl | rfl
    · have harg : (fun _ : Fin 2 ↦ z) = ![z, z] := by ext k; fin_cases k <;> rfl
      simp [T₀, harg, bilinearTensor_apply]
    · simp [T₀]
  have hlip : HasLipschitzIteratedFDeriv f p 0 :=
    ⟨le_rfl, fun x y ↦ by rw [hT_exact x, hT_exact y, sub_self, norm_zero, zero_mul]⟩
  have h4 : HasLowerBoundedIntermDerivs f p 0 :=
    hasLowerBoundedIntermDerivs_of_le_three f (by omega)
  have h5 : HasBoundedPthDeriv f p 1 := (hasBoundedPthDeriv_iff f p 1).mpr fun hp3 z ↦ by
    rw [hT_exact z]; rcases hp with rfl | rfl
    · omega
    · simp [T₀]
  let pickStep : EuclideanSpace ℝ (Fin 2) → {r : ℝ // 0 < r} → EuclideanSpace ℝ (Fin 2) :=
    fun z r ↦ Classical.choose (exists_isMinOn_regularizedModel (by omega : 1 ≤ p) f T₀ r.2 z)
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) × {r : ℝ // 0 < r} := fun k ↦
    Nat.rec (EuclideanSpace.single 0 (1 : ℝ), ⟨1, one_pos⟩)
      (fun _ ⟨z, r⟩ ↦ let s₀ := pickStep z r; (z + s₀, ⟨r.1 + r.1 * ‖s₀‖ ^ (p + 1),
        by linarith [r.2, mul_nonneg r.2.le (pow_nonneg (norm_nonneg s₀) (p + 1))]⟩)) k
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (seq k).1
  let σ : ℕ → ℝ := fun k ↦ (seq k).2.1
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ pickStep (x k) (seq k).2
  let T : ℕ → EuclideanSpace ℝ (Fin 2) [×p]→L[ℝ] ℝ := fun _ ↦ T₀
  have hx0 : x 0 ≠ 0 := by simp [x, seq]
  have hnz : ∀ k : ℕ, x k ≠ 0 ∧ s k ≠ 0 := fun k ↦ by
    induction k with
    | zero =>
      have hs_min := Classical.choose_spec
        (exists_isMinOn_regularizedModel (by omega : 1 ≤ p) f T₀ (seq 0).2.2 (x 0))
      exact ⟨hx0, (quadObj2_min_step_ne_zero hp T₀ hT_diag (seq 0).2.2 hx0 hs_min).1⟩
    | succ k ih =>
      have hs_min_prev := Classical.choose_spec
        (exists_isMinOn_regularizedModel (by omega : 1 ≤ p) f T₀ (seq k).2.2 (x k))
      have hxk1 : x (k + 1) ≠ 0 :=
        (quadObj2_min_step_ne_zero hp T₀ hT_diag (seq k).2.2 ih.1 hs_min_prev).2
      have hs_min := Classical.choose_spec
        (exists_isMinOn_regularizedModel (by omega : 1 ≤ p) f T₀ (seq (k + 1)).2.2 (x (k + 1)))
      exact ⟨hxk1, (quadObj2_min_step_ne_zero hp T₀ hT_diag (seq (k + 1)).2.2 hxk1 hs_min).1⟩
  have hfd_pos : ∀ k : ℕ, 0 < fdStepSize 2 s k := fun k ↦ by
    rw [fdStepSize_def]
    refine div_pos (lt_min ?_ one_pos) (Real.sqrt_pos.mpr (by norm_num))
    exact Finset.sum_pos (fun i _ ↦ by
      by_cases hi : 0 ≤ (k : ℤ) - (i : ℤ)
      · rw [extStepNorm_def]; split_ifs; exact norm_pos_iff.mpr (hnz _).2
      · rw [extStepNorm_of_neg s (not_le.mp hi)]; exact one_pos)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩
  have hfd_eq : ∀ z {h : ℝ}, h ≠ 0 → fdSymTensor f p z h = T₀ := fun z {h} hh ↦ by
    rw [fdSymTensor_def]; rcases hp with rfl | rfl
    · have hraw : fdRawTensor f 2 z h = bilinearTensor 1 := by
        ext v; rw [show v = ![v 0, v 1] by ext k; fin_cases k <;> rfl, fdRawTensor_succ_apply,
          bilinearTensor_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show Fin.init ![v 0, v 1] = fun _ : Fin 1 ↦ v 0 by ext k; fin_cases k; rfl,
          sub_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
          fderiv_quadObj2, fderiv_quadObj2]
        simp [innerSL_apply_apply, EuclideanSpace.inner_single_left,
          mul_div_cancel_left₀ _ hh, mul_comm]
      simpa [T₀, hraw] using (isSymmetricTensor_bilinearTensor isSymm_one).symmetrizeTensor_eq_self
    · have hraw : fdRawTensor f 3 z h = 0 := by
        ext v; rw [fdRawTensor_succ_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [f, iteratedFDeriv_two_quadObj2]
      simp [T₀, hraw, symmetrizeTensor_zero]
  have hav_eq : ∀ z w, averagedTensor f p z w = T₀ := fun z w ↦ by
    ext v; rw [averagedTensor_def, averagedIteratedFDeriv_apply hf_cd]
    simp [hT_exact]
  have hstep : ∀ k : ℕ, x (k + 1) = x k + s k ∧ σ (k + 1) = σ k + σ k * ‖s k‖ ^ (p + 1) ∧
      IsARpStep f p 2 2 (T k) (σ k) (x k) (s k) := fun k ↦ by
    have hs_min := Classical.choose_spec
      (exists_isMinOn_regularizedModel (by omega : 1 ≤ p) f T₀ (seq k).2.2 (x k))
    exact ⟨rfl, rfl, isARpStep_of_isLocalMin (by omega) (seq k).2.2 one_le_two one_le_two
      (hs_min.isLocalMin Filter.univ_mem) (hs_min (Set.mem_univ 0))⟩
  have hsec_eq : ∀ k W, secantStepUpdate f p (T (k - 1)) W (x (k - 1)) (s (k - 1)) = T k :=
    fun k W ↦ by rw [secantStepUpdate_def, hav_eq, hosuUpdate_self]
  have hdfp_eq : ∀ k, dfpGuardedUpdate f p 2 (1 / 2) 1 (T (k - 1)) (x (k - 1)) (s (k - 1)) (x k) =
      T k := fun k ↦ by
    rw [dfpGuardedUpdate_def]; dsimp only; split_ifs
    · exact hsec_eq k _
    · rfl
  refine ⟨hf_cd, h2, hlip, h4, h5, x, s, T, σ, hx0, fun k ↦ (hnz k).2, hfd_pos, rfl, hstep,
    (isLazyTensorSeq_iff _ _ _ _ _).mpr fun k ↦ by split_ifs <;> [exact (hT_exact (x k)).symm; rfl],
    (isFDTensorSeq_iff _ _ _ _ _ _).mpr fun k ↦ by
      split_ifs <;> [exact (hfd_eq (x k) (hfd_pos k).ne').symm; rfl],
    (isPSBLazyTensorSeq_iff _ _ _ _ _ _).mpr fun k ↦ by
      split_ifs <;> [exact (hT_exact (x k)).symm; exact (hsec_eq k 1).symm],
    (isPSBFDTensorSeq_iff _ _ _ _ _ _).mpr fun k ↦ by
      split_ifs <;> [exact (hfd_eq (x k) (hfd_pos k).ne').symm; exact (hsec_eq k 1).symm],
    (isDFPLazyTensorSeq_iff _ _ _ _ _ _ _ _ _).mpr fun k ↦ by
      split_ifs <;> [exact (hT_exact (x k)).symm; exact (hdfp_eq k).symm],
    (isDFPFDTensorSeq_iff _ _ _ _ _ _ _ _ _).mpr fun k ↦ by
      split_ifs <;> [exact (hfd_eq (x k) (hfd_pos k).ne').symm; exact (hdfp_eq k).symm]⟩

end Papers.arxiv_2509_07580
