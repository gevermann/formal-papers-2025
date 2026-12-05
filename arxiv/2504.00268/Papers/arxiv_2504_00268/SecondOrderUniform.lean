module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Ernesto Alvarez, Mariano Rodriguez
   Ricard, "The Krylov-Bogoliuvob-Mitropolsky averaging method for polynomial dynamical
   systems", arXiv:2504.00268, https://arxiv.org/abs/2504.00268. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00268.SecondOrderExpansion

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Uniform $C^1$ Remainder Bounds and Cubic Asymptotics for $G(Y)$

Formalizes the uniform analyticity, quartic value bound, and cubic Fréchet-derivative bound for
the remainder `reducedRemainder` of the reduced second-order nonlinearity $G(Y)$ in `\eqref{G3}`
and `\eqref{varsigma10}` over bounded parameter families, together with the pointwise
$\mathcal{O}(\|Y\|^4)$ asymptotic expansion `reducedNonlinearity_isBigO` for `arXiv:2504.00268`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2504.00268».analyticOnNhd_reducedRemainder`: real-analyticity of
  `reducedRemainder J Γ n m φ Θ Hinv` on any open ball where `Hinv` is real-analytic.
* `Papers.«arxiv-2504.00268».reducedNonlinearity_expansion_of_localInverse`: uniform coefficient
  and quartic/cubic $C^1$ remainder bounds for any local inverse satisfying the cubic expansion
  value and derivative estimates.
* `Papers.«arxiv-2504.00268».uniform_reducedNonlinearity_expansion`: combined uniform local
  inverse existence and uniform $C^1$ expansion of $G(Y)$ for bounded families `(J, φ, Γ, Θ)`.
* `Papers.«arxiv-2504.00268».reducedNonlinearity_isBigO`: pointwise $\mathcal{O}(\|Y\|^4)$
  asymptotic expansion `\eqref{varsigma10}` for any continuous local right inverse `Hinv`.

## Source correspondence

- `Template.tex` (`arXiv:2504.00268`):
  - Section 2 (`\label{varsigma10}`, `\label{G3}`, `\label{varsigma2}`, `\label{3rdLC}`):
    `analyticOnNhd_reducedRemainder`, `reducedNonlinearity_expansion_of_localInverse`,
    `uniform_reducedNonlinearity_expansion`, `reducedNonlinearity_isBigO`.
-/

public section

open Asymptotics Filter Matrix Metric Set Topology

namespace Papers.arxiv_2504_00268

/-! ### 1. Degree-Order Value and Derivative Calculus on Open Balls -/

private structure HasBallDegBound (r : ℝ) (d : ℕ) (C C' : ℝ) (f : (Fin 2 → ℝ) → ℝ) : Prop where
  diff : DifferentiableOn ℝ f (Metric.ball 0 r)
  val : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r, |f Y| ≤ C * ‖Y‖ ^ d
  deriv : ∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r, ‖fderiv ℝ f Y‖ ≤ C' * ‖Y‖ ^ (d - 1)

private lemma HasBallDegBound.diffAt {r : ℝ} {d : ℕ} {C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hf : HasBallDegBound r d C C' f) {Y : Fin 2 → ℝ} (hY : Y ∈ Metric.ball (0 : Fin 2 → ℝ) r) :
    DifferentiableAt ℝ f Y :=
  hf.diff.differentiableAt (Metric.isOpen_ball.mem_nhds hY)

private lemma hasBallDegBound_zero (r : ℝ) (d : ℕ) :
    HasBallDegBound r d 0 0 (fun _ ↦ 0) where
  diff := differentiableOn_const 0
  val Y _ := by simp
  deriv Y _ := by simp

private lemma HasBallDegBound.add {r : ℝ} {d : ℕ} {C₁ C₁' C₂ C₂' : ℝ} {f g : (Fin 2 → ℝ) → ℝ}
    (hf : HasBallDegBound r d C₁ C₁' f) (hg : HasBallDegBound r d C₂ C₂' g) :
    HasBallDegBound r d (C₁ + C₂) (C₁' + C₂') (fun Y ↦ f Y + g Y) where
  diff := hf.diff.add hg.diff
  val Y hY :=
    (abs_add_le (f Y) (g Y)).trans
      ((add_le_add (hf.val Y hY) (hg.val Y hY)).trans_eq (add_mul C₁ C₂ _).symm)
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ f Z + g Z) Y = fderiv ℝ f Y + fderiv ℝ g Y :=
      fderiv_add (hf.diffAt hY) (hg.diffAt hY)
    rw [hfd]
    exact (norm_add_le _ _).trans
      ((add_le_add (hf.deriv Y hY) (hg.deriv Y hY)).trans_eq (add_mul C₁' C₂' _).symm)

private lemma HasBallDegBound.congr_fun {r : ℝ} {d : ℕ} {C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hf : HasBallDegBound r d C C' f) (g : (Fin 2 → ℝ) → ℝ) (h : ∀ Y, f Y = g Y) :
    HasBallDegBound r d C C' g := by
  rwa [show g = f from funext fun Y ↦ (h Y).symm]

private lemma hasBallDegBound_const_mul {r : ℝ} {d : ℕ} {C C' B : ℝ} (c : ℝ)
    {f : (Fin 2 → ℝ) → ℝ} (hc : |c| ≤ B) (hf : HasBallDegBound r d C C' f) :
    HasBallDegBound r d (B * C) (B * C') (fun Y ↦ c * f Y) where
  diff := hf.diff.const_mul c
  val Y hY := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hc (hf.val Y hY) (abs_nonneg _) (by linarith [abs_nonneg c])
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ c * f Z) Y = c • fderiv ℝ f Y :=
      fderiv_const_mul (hf.diffAt hY) c
    rw [hfd, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul hc (hf.deriv Y hY) (norm_nonneg _) (by linarith [abs_nonneg c])

private lemma hasBallDegBound_mono_deg {r : ℝ} (hr1 : r ≤ 1) {d₁ d₂ : ℕ} {C C' : ℝ}
    {f : (Fin 2 → ℝ) → ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hd : d₂ ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hf : HasBallDegBound r d₁ C C' f) : HasBallDegBound r d₂ C C' f where
  diff := hf.diff
  val Y hY := by
    have hY1 : ‖Y‖ ≤ 1 :=
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hY)).trans hr1
    exact (hf.val Y hY).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg Y) hY1 hd) hC)
  deriv Y hY := by
    have hY1 : ‖Y‖ ≤ 1 :=
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hY)).trans hr1
    exact (hf.deriv Y hY).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg Y) hY1 (by omega)) hC')

private lemma hasBallDegBound_mul {r : ℝ} {d₁ d₂ : ℕ} {C₁ C₁' C₂ C₂' : ℝ}
    {f g : (Fin 2 → ℝ) → ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hf : HasBallDegBound r d₁ C₁ C₁' f) (hg : HasBallDegBound r d₂ C₂ C₂' g) :
    HasBallDegBound r (d₁ + d₂) (C₁ * C₂) (C₁ * C₂' + C₂ * C₁') (fun Y ↦ f Y * g Y) where
  diff := hf.diff.mul hg.diff
  val Y hY := by
    rw [abs_mul]
    exact (mul_le_mul (hf.val Y hY) (hg.val Y hY) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [pow_add]; ring)
  deriv Y hY := by
    have hfd : fderiv ℝ (fun Z ↦ f Z * g Z) Y = f Y • fderiv ℝ g Y + g Y • fderiv ℝ f Y :=
      fderiv_mul (hf.diffAt hY) (hg.diffAt hY)
    rw [hfd]
    have h1 : ‖f Y • fderiv ℝ g Y‖ ≤ C₁ * C₂' * ‖Y‖ ^ (d₁ + d₂ - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hf.val Y hY) (hg.deriv Y hY) (norm_nonneg _) (by positivity)).trans_eq ?_
      have he : d₁ + (d₂ - 1) = d₁ + d₂ - 1 := by omega
      rw [← he, pow_add]; ring
    have h2 : ‖g Y • fderiv ℝ f Y‖ ≤ C₂ * C₁' * ‖Y‖ ^ (d₁ + d₂ - 1) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hg.val Y hY) (hf.deriv Y hY) (norm_nonneg _) (by positivity)).trans_eq ?_
      have he : d₂ + (d₁ - 1) = d₁ + d₂ - 1 := by omega
      rw [← he, pow_add]; ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_mul _ _ _).symm)

private lemma hasBallDegBound_pow {r C C' : ℝ} {f : (Fin 2 → ℝ) → ℝ}
    (hC : 0 ≤ C) (hf : HasBallDegBound r 1 C C' f) :
    ∀ k : ℕ, 1 ≤ k →
      HasBallDegBound r k (C ^ k) ((k : ℝ) * C ^ (k - 1) * C') (fun Y ↦ f Y ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hf
  | k + 2, _ => by
      have ih := hasBallDegBound_pow hC hf (k + 1) (by omega)
      have hmul := hasBallDegBound_mul hC (pow_nonneg hC (k + 1)) le_rfl (by omega) hf ih
      convert hmul using 1
      · omega
      · ring
      · simp only [Nat.add_sub_cancel]; push_cast; ring
      · ext Y; rw [pow_succ']

private lemma hasBallDegBound_sum {r : ℝ} {ι : Type*} (s : Finset ι) {d : ℕ} {C C' : ι → ℝ}
    {f : ι → (Fin 2 → ℝ) → ℝ} (h : ∀ i ∈ s, HasBallDegBound r d (C i) (C' i) (f i)) :
    HasBallDegBound r d (∑ i ∈ s, C i) (∑ i ∈ s, C' i) (fun Y ↦ ∑ i ∈ s, f i Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasBallDegBound_zero r d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma hasBallDegBound_dotProduct {r : ℝ} {d q : ℕ} {B C C' : ℝ}
    {c : Fin q → ℝ} {v : (Fin 2 → ℝ) → Fin q → ℝ} (hc : ∀ j, |c j| ≤ B)
    (hv : ∀ j : Fin q, HasBallDegBound r d C C' (fun Y ↦ v Y j)) :
    HasBallDegBound r d ((q : ℝ) * B * C) ((q : ℝ) * B * C') (fun Y ↦ c ⬝ᵥ v Y) := by
  have hs := hasBallDegBound_sum Finset.univ fun j _ ↦
    hasBallDegBound_const_mul (c j) (hc j) (hv j)
  convert hs using 1
  · simp [mul_assoc]
  · simp [mul_assoc]
  · ext Y; rfl

private lemma hasBallDegBound_mulVec_coord {r : ℝ} {d q : ℕ} {B C C' : ℝ}
    {M : Matrix (Fin 2) (Fin q) ℝ} {v : (Fin 2 → ℝ) → Fin q → ℝ}
    (hM : ∀ i j, |M i j| ≤ B) (hv : ∀ j : Fin q, HasBallDegBound r d C C' (fun Y ↦ v Y j))
    (i : Fin 2) :
    HasBallDegBound r d ((q : ℝ) * B * C) ((q : ℝ) * B * C') (fun Y ↦ (M.mulVec (v Y)) i) :=
  hasBallDegBound_dotProduct (hM i) hv

private lemma hasBallDegBound_mulVec_monomialVec {r : ℝ} {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 ≤ B)
    {M : Matrix (Fin 2) (Fin (k + 1)) ℝ} (hM : ∀ i j, |M i j| ≤ B) (i : Fin 2) :
    HasBallDegBound r k ((k + 1 : ℝ) * B) ((k + 1 : ℝ) * B * (2 * (k : ℝ)))
      (fun Y ↦ (M.mulVec (monomialVec k (Y 0) (Y 1))) i) where
  diff := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).differentiable).comp
    ((contDiff_mulVec_monomialVec k M).differentiable (by simp))).differentiableOn
  val Y _ := by
    have hnorm := norm_mulVec_le_of_abs_le hB hM (monomialVec k (Y 0) (Y 1))
    calc |(M.mulVec (monomialVec k (Y 0) (Y 1))) i|
        ≤ ‖M.mulVec (monomialVec k (Y 0) (Y 1))‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.mulVec (monomialVec k (Y 0) (Y 1))) i
      _ ≤ ((k + 1 : ℕ) : ℝ) * B * ‖monomialVec k (Y 0) (Y 1)‖ := hnorm
      _ ≤ (k + 1 : ℝ) * B * ‖Y‖ ^ k := by
          push_cast; exact mul_le_mul_of_nonneg_left (norm_monomialVec_le k Y) (by positivity)
  deriv Y _ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let piCLM : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    have hcomp : HasFDerivAt (fun Z : Fin 2 → ℝ ↦ (M.mulVec (monomialVec (k' + 1) (Z 0) (Z 1))) i)
        ((piCLM.comp (mulVecCLM M)).comp
          (fderiv ℝ (fun p : Fin 2 → ℝ ↦ monomialVec (k' + 1) (p 0) (p 1)) Y)) Y := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, piCLM,
        ContinuousLinearMap.proj_apply, mulVecCLM_apply] using
        (piCLM.comp (mulVecCLM M)).hasFDerivAt.comp Y
          ((contDiff_monomialVec (k' + 1)).differentiable (by simp) Y).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mulVecCLM_apply, fderiv_monomialVec_apply k' Y w]
    set v := w 0 • (diffMatU (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1)) +
      w 1 • (diffMatV (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))
    change |(M.mulVec v) i| ≤ _
    have h1 : ‖w 0 • (diffMatU (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))‖ ≤
        ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ := by
      rw [norm_smul]
      refine (mul_le_mul (norm_le_pi_norm w 0)
        ((norm_diffMatU_mulVec_le (k' + 1) _).trans
          (mul_le_mul_of_nonneg_left (norm_monomialVec_le k' Y) (by positivity)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have h2 : ‖w 1 • (diffMatV (k' + 1)).mulVec (monomialVec k' (Y 0) (Y 1))‖ ≤
        ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ := by
      rw [norm_smul]
      refine (mul_le_mul (norm_le_pi_norm w 1)
        ((norm_diffMatV_mulVec_le (k' + 1) _).trans
          (mul_le_mul_of_nonneg_left (norm_monomialVec_le k' Y) (by positivity)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have hv : ‖v‖ ≤ 2 * ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖ :=
      (norm_add_le _ _).trans (by linarith)
    calc |(M.mulVec v) i|
        ≤ ‖M.mulVec v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (M.mulVec v) i
      _ ≤ ((k' + 1 + 1 : ℕ) : ℝ) * B * ‖v‖ := norm_mulVec_le_of_abs_le hB hM v
      _ ≤ ((k' + 1 + 1 : ℕ) : ℝ) * B * (2 * ((k' + 1 : ℕ) : ℝ) * ‖Y‖ ^ k' * ‖w‖) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ((k' + 1 : ℕ) + 1 : ℝ) * B * (2 * ((k' + 1 : ℕ) : ℝ)) *
            ‖Y‖ ^ (k' + 1 - 1) * ‖w‖ := by
          simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma hasBallDegBound_monomial {r B B' : ℝ} {X : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hB : 0 ≤ B) (hX : ∀ i : Fin 2, HasBallDegBound r 1 B B' (fun Y ↦ X Y i))
    {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    HasBallDegBound r k (B ^ k) ((k : ℝ) * B ^ (k - 1) * B')
      (fun Y ↦ monomialVec k (X Y 0) (X Y 1) j) := by
  by_cases hj0 : j.val = 0
  · convert hasBallDegBound_pow hB (hX 0) k hk using 1
    ext Y; simp [monomialVec_apply, hj0]
  · by_cases hjk : j.val = k
    · convert hasBallDegBound_pow hB (hX 1) k hk using 1
      ext Y; simp [monomialVec_apply, hjk]
    · have ha : 1 ≤ k - j.val := by omega
      have hb : 1 ≤ j.val := by omega
      have h1 := hasBallDegBound_pow hB (hX 0) (k - j.val) ha
      have h2 := hasBallDegBound_pow hB (hX 1) j.val hb
      have hmul := hasBallDegBound_mul (by positivity) (by positivity) ha hb h1 h2
      have hab : k - j.val + j.val = k := by omega
      have hab1 : k - j.val + (j.val - 1) = k - 1 := by omega
      have hab2 : j.val + (k - j.val - 1) = k - 1 := by omega
      convert hmul using 1
      · exact hab.symm
      · rw [← pow_add, hab]
      · have heq : B ^ (k - j.val) * ((j.val : ℝ) * B ^ (j.val - 1) * B') +
            B ^ j.val * (((k - j.val : ℕ) : ℝ) * B ^ (k - j.val - 1) * B') =
            ((j.val : ℝ) + ((k - j.val : ℕ) : ℝ)) * B ^ (k - 1) * B' := by
          rw [show B ^ (k - j.val) * ((j.val : ℝ) * B ^ (j.val - 1) * B') =
            (j.val : ℝ) * (B ^ (k - j.val) * B ^ (j.val - 1)) * B' by ring,
            show B ^ j.val * (((k - j.val : ℕ) : ℝ) * B ^ (k - j.val - 1) * B') =
            ((k - j.val : ℕ) : ℝ) * (B ^ j.val * B ^ (k - j.val - 1)) * B' by ring,
            ← pow_add, ← pow_add, hab1, hab2]
          ring
        have hcast : (j.val : ℝ) + ((k - j.val : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast (show j.val + (k - j.val) = k by omega)
        rw [heq, hcast]
      · ext Y; rfl

private lemma hasBallDegBound_R2 {r : ℝ} (hr1 : r ≤ 1)
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} {Ξ₂ : Matrix (Fin 2) (Fin 3) ℝ}
    {X : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Cu Cu' Cq Cq' Cv Cv' : ℝ}
    (hCu : 0 ≤ Cu) (hCq : 0 ≤ Cq) (hCv : 0 ≤ Cv) (hCq' : 0 ≤ Cq') (hCv' : 0 ≤ Cv')
    (hu_b : ∀ i : Fin 2, HasBallDegBound r 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i))
    (hq_b : ∀ i : Fin 2, HasBallDegBound r 2 Cq Cq'
      (fun Y ↦ (Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1))) i))
    (hv_b : ∀ i : Fin 2, HasBallDegBound r 3 Cv Cv'
      (fun Y ↦ (X Y - Γ⁻¹.mulVec Y - Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1))) i))
    (j : Fin 3) :
    HasBallDegBound r 4 (2 * Cu * Cv + Cq ^ 2 + 2 * Cq * Cv + Cv ^ 2)
      (2 * (Cu * Cv' + Cv * Cu') + 2 * Cq * Cq' +
        2 * (Cq * Cv' + Cv * Cq') + 2 * Cv * Cv')
      (fun Y ↦ (monomialVec 2 (X Y 0) (X Y 1) -
        ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ Ξ₂).mulVec (monomialVec 3 (Y 0) (Y 1)))) j) := by
  let u : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ Γ⁻¹.mulVec Y
  let q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1))
  let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ X Y - u Y - q Y
  let g (a b : Fin 2) (Y : Fin 2 → ℝ) : ℝ :=
    u Y a * v Y b + u Y b * v Y a + q Y a * q Y b +
      q Y a * v Y b + q Y b * v Y a + v Y a * v Y b
  have hpair (a b : Fin 2) :
      HasBallDegBound r 4 (2 * Cu * Cv + Cq ^ 2 + 2 * Cq * Cv + Cv ^ 2)
        (2 * (Cu * Cv' + Cv * Cu') + 2 * Cq * Cq' +
          2 * (Cq * Cv' + Cv * Cq') + 2 * Cv * Cv') (g a b) := by
    have ht1 := hasBallDegBound_mul hCu hCv le_rfl (by decide) (hu_b a) (hv_b b)
    have ht2 := hasBallDegBound_mul hCu hCv le_rfl (by decide) (hu_b b) (hv_b a)
    have ht3 := hasBallDegBound_mul hCq hCq (by decide) (by decide) (hq_b a) (hq_b b)
    have ht4 := hasBallDegBound_mono_deg hr1 (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide)
      (hasBallDegBound_mul hCq hCv (by decide) (by decide) (hq_b a) (hv_b b))
    have ht5 := hasBallDegBound_mono_deg hr1 (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide)
      (hasBallDegBound_mul hCq hCv (by decide) (by decide) (hq_b b) (hv_b a))
    have ht6 := hasBallDegBound_mono_deg hr1 (d₁ := 6) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide)
      (hasBallDegBound_mul hCv hCv (by decide) (by decide) (hv_b a) (hv_b b))
    convert (((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6) using 1 <;> ring
  have hcoord (Y : Fin 2 → ℝ) :
      (monomialVec 2 (X Y 0) (X Y 1) -
        ((linMonomialMat 2 Γ⁻¹).mulVec (monomialVec 2 (Y 0) (Y 1)) +
          (quadCrossMat Γ⁻¹ Ξ₂).mulVec (monomialVec 3 (Y 0) (Y 1)))) j =
      match j with | 0 => g 0 0 Y | 1 => g 0 1 Y | 2 => g 1 1 Y := by
    rw [linMonomialMat_mulVec_monomialVec 2 Γ⁻¹ Y, quadCrossMat_mulVec_monomialVec Γ⁻¹ Ξ₂ Y]
    have hX0 : X Y 0 = u Y 0 + q Y 0 + v Y 0 := by simp only [v, Pi.sub_apply]; ring
    have hX1 : X Y 1 = u Y 1 + q Y 1 + v Y 1 := by simp only [v, Pi.sub_apply]; ring
    have hu_eq : Γ⁻¹.mulVec Y = u Y := rfl
    have hq_eq : Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1)) = q Y := rfl
    rw [hX0, hX1, hu_eq, hq_eq]
    fin_cases j <;>
      · simp only [g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomialVec_apply,
          diffMatU_apply, diffMatV_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        norm_num; ring
  simp_rw [hcoord]
  fin_cases j <;> [exact hpair 0 0; exact hpair 0 1; exact hpair 1 1]

private lemma hasBallDegBound_R3 {r : ℝ} (hr1 : r ≤ 1)
    {Γ : Matrix (Fin 2) (Fin 2) ℝ} {X : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Cu Cu' Cs Cs' : ℝ}
    (hCu : 0 ≤ Cu) (hCu' : 0 ≤ Cu') (hCs : 0 ≤ Cs) (hCs' : 0 ≤ Cs')
    (hu_b : ∀ i : Fin 2, HasBallDegBound r 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i))
    (hs_b : ∀ i : Fin 2, HasBallDegBound r 2 Cs Cs' (fun Y ↦ (X Y - Γ⁻¹.mulVec Y) i))
    (j : Fin 4) :
    HasBallDegBound r 4 (3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3)
      (3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
        3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs')
      (fun Y ↦ (monomialVec 3 (X Y 0) (X Y 1) -
        (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) j) := by
  let u : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ Γ⁻¹.mulVec Y
  let s : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦ X Y - u Y
  let g (a1 a2 a3 : Fin 2) (Y : Fin 2 → ℝ) : ℝ :=
    u Y a1 * u Y a2 * s Y a3 + u Y a1 * s Y a2 * u Y a3 + s Y a1 * u Y a2 * u Y a3 +
      u Y a1 * s Y a2 * s Y a3 + s Y a1 * u Y a2 * s Y a3 + s Y a1 * s Y a2 * u Y a3 +
      s Y a1 * s Y a2 * s Y a3
  have hmul_uus (i1 i2 i3 : Fin 2) :
      HasBallDegBound r 4 (Cu ^ 2 * Cs) (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu'))
        (fun Y ↦ u Y i1 * u Y i2 * s Y i3) := by
    have huu := hasBallDegBound_mul hCu hCu le_rfl le_rfl (hu_b i1) (hu_b i2)
    convert hasBallDegBound_mul (by positivity) hCs (by decide) (by decide) huu (hs_b i3)
      using 1 <;> ring
  have hmul_uss (i1 i2 i3 : Fin 2) :
      HasBallDegBound r 4 (Cu * Cs ^ 2) (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu')
        (fun Y ↦ u Y i1 * (s Y i2 * s Y i3)) := by
    have hss := hasBallDegBound_mul hCs hCs (by decide) (by decide) (hs_b i2) (hs_b i3)
    have h5 := hasBallDegBound_mul hCu (by positivity) le_rfl (by decide) (hu_b i1) hss
    convert hasBallDegBound_mono_deg hr1 (d₁ := 5) (d₂ := 4) (by positivity) (by positivity)
      (by decide) (by decide) h5 using 1 <;> ring
  have htriple (a1 a2 a3 : Fin 2) :
      HasBallDegBound r 4 (3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3)
        (3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
          3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs') (g a1 a2 a3) := by
    have ht1 := hmul_uus a1 a2 a3
    have ht2 := (hmul_uus a1 a3 a2).congr_fun (fun Y ↦ u Y a1 * s Y a2 * u Y a3) fun Y ↦ by ring
    have ht3 := (hmul_uus a2 a3 a1).congr_fun (fun Y ↦ s Y a1 * u Y a2 * u Y a3) fun Y ↦ by ring
    have ht4 := (hmul_uss a1 a2 a3).congr_fun (fun Y ↦ u Y a1 * s Y a2 * s Y a3) fun Y ↦ by ring
    have ht5 := (hmul_uss a2 a1 a3).congr_fun (fun Y ↦ s Y a1 * u Y a2 * s Y a3) fun Y ↦ by ring
    have ht6 := (hmul_uss a3 a1 a2).congr_fun (fun Y ↦ s Y a1 * s Y a2 * u Y a3) fun Y ↦ by ring
    have ht7 : HasBallDegBound r 4 (Cs ^ 3) (3 * Cs ^ 2 * Cs')
        (fun Y ↦ s Y a1 * s Y a2 * s Y a3) := by
      have hss := hasBallDegBound_mul hCs hCs (by decide) (by decide) (hs_b a1) (hs_b a2)
      have h6 := hasBallDegBound_mul (by positivity) hCs (by decide) (by decide) hss (hs_b a3)
      convert hasBallDegBound_mono_deg hr1 (d₁ := 6) (d₂ := 4) (by positivity) (by positivity)
        (by decide) (by decide) h6 using 1 <;> ring
    convert ((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7) using 1 <;> ring
  have hcoord (Y : Fin 2 → ℝ) :
      (monomialVec 3 (X Y 0) (X Y 1) -
        (linMonomialMat 3 Γ⁻¹).mulVec (monomialVec 3 (Y 0) (Y 1))) j =
      match j with
      | 0 => g 0 0 0 Y | 1 => g 0 0 1 Y | 2 => g 0 1 1 Y | 3 => g 1 1 1 Y := by
    rw [linMonomialMat_mulVec_monomialVec 3 Γ⁻¹ Y]
    have hX0 : X Y 0 = u Y 0 + s Y 0 := by simp only [s, Pi.sub_apply]; ring
    have hX1 : X Y 1 = u Y 1 + s Y 1 := by simp only [s, Pi.sub_apply]; ring
    rw [hX0, hX1]
    fin_cases j <;> · simp only [g, Pi.sub_apply, monomialVec_apply]; ring
  simp_rw [hcoord]
  fin_cases j <;> [exact htriple 0 0 0; exact htriple 0 0 1;
    exact htriple 0 1 1; exact htriple 1 1 1]

private lemma abs_mulVec_le {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} {v : Fin q → ℝ}
    {BM Bv : ℝ} (hBM : 0 ≤ BM) (hM : ∀ i j, |M i j| ≤ BM) (hv : ∀ j, |v j| ≤ Bv) (i : Fin p) :
    |(M.mulVec v) i| ≤ (q : ℝ) * BM * Bv := by
  rw [mulVec, dotProduct]
  calc |∑ j : Fin q, M i j * v j|
      ≤ ∑ j : Fin q, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin q, BM * Bv := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hM i j) (hv j) (abs_nonneg _) hBM
    _ = (q : ℝ) * BM * Bv := by simp [mul_assoc]

private lemma hasBallDegBound_homDeriv_one {r : ℝ} {k d_w : ℕ} (hk : 1 ≤ k) (hdw : 1 ≤ d_w)
    {BM B_X B_X' Cw Cw' : ℝ} (hBM : 0 ≤ BM) (hBX : 0 ≤ B_X) (hCw : 0 ≤ Cw)
    {M : Matrix (Fin 2) (Fin (k + 2)) ℝ} (hM : ∀ i j, |M i j| ≤ BM)
    {X w : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hX : ∀ i : Fin 2, HasBallDegBound r 1 B_X B_X' (fun Y ↦ X Y i))
    (hw : ∀ i : Fin 2, HasBallDegBound r d_w Cw Cw' (fun Y ↦ w Y i)) :
    let K_M : ℝ := ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) * BM)
    HasBallDegBound r (k + d_w)
      (2 * (K_M * B_X ^ k) * Cw)
      (2 * (K_M * B_X ^ k * Cw' + Cw * (K_M * ((k : ℝ) * B_X ^ (k - 1) * B_X'))))
      (fun Y ↦ (homDeriv k M (X Y) (w Y)) 1) := by
  intro K_M
  have hM_diffU : ∀ c : Fin (k + 1), |((diffMatU (k + 1))ᵀ.mulVec (M 1)) c| ≤
      ((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) * BM := fun c ↦
    abs_mulVec_le (by positivity)
      (fun i j ↦ by simpa [transpose_apply] using abs_diffMatU_le (k + 1) j i) (hM 1) c
  have hM_diffV : ∀ c : Fin (k + 1), |((diffMatV (k + 1))ᵀ.mulVec (M 1)) c| ≤
      ((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) * BM := fun c ↦
    abs_mulVec_le (by positivity)
      (fun i j ↦ by simpa [transpose_apply] using abs_diffMatV_le (k + 1) j i) (hM 1) c
  have hmon : ∀ c : Fin (k + 1),
      HasBallDegBound r k (B_X ^ k) ((k : ℝ) * B_X ^ (k - 1) * B_X')
        (fun Y ↦ monomialVec k (X Y 0) (X Y 1) c) :=
    fun c ↦ hasBallDegBound_monomial hBX hX hk c
  have hdu := hasBallDegBound_dotProduct hM_diffU hmon
  have hdv := hasBallDegBound_dotProduct hM_diffV hmon
  have ht0 := hasBallDegBound_mul (by positivity) hCw hk hdw hdu (hw 0)
  have ht1 := hasBallDegBound_mul (by positivity) hCw hk hdw hdv (hw 1)
  have hsum := ht0.add ht1
  have heq : ∀ Y, (homDeriv k M (X Y) (w Y)) 1 =
      ((diffMatU (k + 1))ᵀ.mulVec (M 1) ⬝ᵥ monomialVec k (X Y 0) (X Y 1)) * w Y 0 +
      ((diffMatV (k + 1))ᵀ.mulVec (M 1) ⬝ᵥ monomialVec k (X Y 0) (X Y 1)) * w Y 1 := fun Y ↦ by
    rw [homDeriv_apply]
    change M 1 ⬝ᵥ (w Y 0 • (diffMatU (k + 1)).mulVec (monomialVec k (X Y 0) (X Y 1)) +
      w Y 1 • (diffMatV (k + 1)).mulVec (monomialVec k (X Y 0) (X Y 1))) = _
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    ring
  convert hsum.congr_fun (fun Y ↦ (homDeriv k M (X Y) (w Y)) 1) (fun Y ↦ (heq Y).symm) using 1 <;>
    · dsimp only [K_M]; ring

/-! ### 2. Uniform Entrywise Bounds on Expansion Coefficients -/

private lemma abs_shiftRow_le_loc (k : ℕ) {B : ℝ} (hB : 0 ≤ B) {a b : ℝ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (r : Fin (k + 1)) (c : Fin (k + 2)) :
    |(a • shiftUp k 1 + b • shiftDown k 1) r c| ≤ 2 * B := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftUp_apply, shiftDown_apply]
  have h1 : |a * (if c.val = r.val then (1 : ℝ) else 0)| ≤ B := by split_ifs <;> simp [ha, hB]
  have h2 : |b * (if c.val = 1 + r.val then (1 : ℝ) else 0)| ≤ B := by split_ifs <;> simp [hb, hB]
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_linMonomialMat_two_le_loc {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (r c : Fin 3) :
    |linMonomialMat 2 A r c| ≤ 16 * B ^ 2 := by
  have hdef : linMonomialMat 2 A =
      ((2 : ℕ) : ℝ)⁻¹ •
        (diffMatU 2 * linMonomialMat 1 A * (A 0 0 • shiftUp 1 1 + A 0 1 • shiftDown 1 1) +
          diffMatV 2 * linMonomialMat 1 A * (A 1 0 • shiftUp 1 1 + A 1 1 • shiftDown 1 1)) := rfl
  rw [hdef, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, linMonomialMat_one]
  have hU1 : ∀ i j, |(diffMatU 2 * A) i j| ≤ 4 * B := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 2) hA i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 2 * A) i j| ≤ 4 * B := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 2) hA i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le_loc 1 hB (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le_loc 1 hB (hA 1 0) (hA 1 1)) r c
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (abs_add_le _ _).trans (add_le_add hU2 hV2)
  calc (((2 : ℕ) : ℝ)⁻¹) * |_|
      ≤ ((2 : ℝ)⁻¹) * ((2 : ℝ) * (4 * B) * (2 * B) + (2 : ℝ) * (4 * B) * (2 * B)) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 16 * B ^ 2 := by ring

private lemma abs_linMonomialMat_three_le_loc {A : Matrix (Fin 2) (Fin 2) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) (r c : Fin 4) :
    |linMonomialMat 3 A r c| ≤ 576 * B ^ 3 := by
  have hdef : linMonomialMat 3 A =
      ((3 : ℕ) : ℝ)⁻¹ •
        (diffMatU 3 * linMonomialMat 2 A * (A 0 0 • shiftUp 2 1 + A 0 1 • shiftDown 2 1) +
          diffMatV 3 * linMonomialMat 2 A * (A 1 0 • shiftUp 2 1 + A 1 1 • shiftDown 2 1)) := rfl
  rw [hdef, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have hP2 := abs_linMonomialMat_two_le_loc hB hA
  have hU1 : ∀ i j, |(diffMatU 3 * linMonomialMat 2 A) i j| ≤ 144 * B ^ 2 := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 3) hP2 i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 3 * linMonomialMat 2 A) i j| ≤ 144 * B ^ 2 := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 3) hP2 i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le_loc 2 hB (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le_loc 2 hB (hA 1 0) (hA 1 1)) r c
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hsum := (abs_add_le _ _).trans (add_le_add hU2 hV2)
  calc (((3 : ℕ) : ℝ)⁻¹) * |_|
      ≤ ((3 : ℝ)⁻¹) *
          ((3 : ℝ) * (144 * B ^ 2) * (2 * B) + (3 : ℝ) * (144 * B ^ 2) * (2 * B)) := by
        push_cast; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 576 * B ^ 3 := by ring

private lemma abs_quadCrossMat_le_loc {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B_mat : Matrix (Fin 2) (Fin 3) ℝ} {BA BB : ℝ} (hBA : 0 ≤ BA) (hBB : 0 ≤ BB)
    (hA : ∀ i j, |A i j| ≤ BA) (hB : ∀ i j, |B_mat i j| ≤ BB) (r : Fin 3) (c : Fin 4) :
    |quadCrossMat A B_mat r c| ≤ 48 * BA * BB := by
  rw [quadCrossMat_def, Matrix.add_apply]
  have hU1 : ∀ i j, |(diffMatU 2 * B_mat) i j| ≤ 4 * BB := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatU_le 2) hB i j).trans_eq (by ring)
  have hV1 : ∀ i j, |(diffMatV 2 * B_mat) i j| ≤ 4 * BB := fun i j ↦
    (abs_matrix_mul_le (by positivity) (abs_diffMatV_le 2) hB i j).trans_eq (by ring)
  have hU2 := abs_matrix_mul_le (by positivity) hU1
    (abs_shiftRow_le_loc 2 hBA (hA 0 0) (hA 0 1)) r c
  have hV2 := abs_matrix_mul_le (by positivity) hV1
    (abs_shiftRow_le_loc 2 hBA (hA 1 0) (hA 1 1)) r c
  exact (abs_add_le _ _).trans ((add_le_add hU2 hV2).trans_eq (by ring))

private lemma abs_derivOpS_le (k : ℕ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin (k + 2)) ℝ} {BA BB : ℝ} (hBA : 0 ≤ BA)
    (hA : ∀ i j, |A i j| ≤ BA) (hB : ∀ i j, |B i j| ≤ BB) (r : Fin (k + 2)) :
    |derivOpS k A B r| ≤ ((k + 2 : ℕ) : ℝ) * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * BA) * BB := by
  rw [derivOpS_apply]
  have hsh0 : ∀ i j, |(A 0 0 • (shiftUp k 1)ᵀ + A 0 1 • (shiftDown k 1)ᵀ) i j| ≤ 2 * BA :=
    fun i j ↦ by
      have := abs_shiftRow_le_loc k hBA (hA 0 0) (hA 0 1) j i
      simpa only [Matrix.add_apply, Matrix.smul_apply, transpose_apply] using this
  have hsh1 : ∀ i j, |(A 1 0 • (shiftUp k 1)ᵀ + A 1 1 • (shiftDown k 1)ᵀ) i j| ≤ 2 * BA :=
    fun i j ↦ by
      have := abs_shiftRow_le_loc k hBA (hA 1 0) (hA 1 1) j i
      simpa only [Matrix.add_apply, Matrix.smul_apply, transpose_apply] using this
  have hdu : ∀ i j, |(diffMatU (k + 1))ᵀ i j| ≤ ((k + 1 : ℕ) : ℝ) :=
    fun i j ↦ by simpa [transpose_apply] using abs_diffMatU_le (k + 1) j i
  have hdv : ∀ i j, |(diffMatV (k + 1))ᵀ i j| ≤ ((k + 1 : ℕ) : ℝ) :=
    fun i j ↦ by simpa [transpose_apply] using abs_diffMatV_le (k + 1) j i
  have hM : ∀ i j, |((A 0 0 • (shiftUp k 1)ᵀ + A 0 1 • (shiftDown k 1)ᵀ) * (diffMatU (k + 1))ᵀ +
      (A 1 0 • (shiftUp k 1)ᵀ + A 1 1 • (shiftDown k 1)ᵀ) * (diffMatV (k + 1))ᵀ) i j| ≤
      4 * ((k + 1 : ℕ) : ℝ) ^ 2 * BA := fun i j ↦ by
    rw [Matrix.add_apply]
    have h1 := abs_matrix_mul_le (by positivity) hsh0 hdu i j
    have h2 := abs_matrix_mul_le (by positivity) hsh1 hdv i j
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  exact abs_mulVec_le (by positivity) hM (hB 1) r

private lemma abs_quadCrossOpT_le {A B : Matrix (Fin 2) (Fin 3) ℝ} {BA BB : ℝ}
    (hBA : 0 ≤ BA) (hA : ∀ i j, |A i j| ≤ BA) (hB : ∀ i j, |B i j| ≤ BB) (r : Fin 4) :
    |quadCrossOpT A B r| ≤ 24 * BA * BB := by
  rw [quadCrossOpT_apply]
  have h2a0 : |2 * A 1 0| ≤ 2 * BA := by
    rw [abs_mul, abs_of_pos two_pos]; linarith [hA 1 0]
  have ha1 : |A 1 1| ≤ 2 * BA := by linarith [hA 1 1]
  have h2a2 : |2 * A 1 2| ≤ 2 * BA := by
    rw [abs_mul, abs_of_pos two_pos]; linarith [hA 1 2]
  have hM0 : ∀ i j, |((2 * A 1 0) • (shiftUp 2 1)ᵀ + A 1 1 • (shiftDown 2 1)ᵀ) i j| ≤ 4 * BA :=
    fun i j ↦ by
      have := abs_shiftRow_le_loc 2 (by positivity : 0 ≤ 2 * BA) h2a0 ha1 j i
      simpa only [Matrix.add_apply, Matrix.smul_apply, transpose_apply] using
        this.trans_eq (by ring)
  have hM1 : ∀ i j, |(A 1 1 • (shiftUp 2 1)ᵀ + (2 * A 1 2) • (shiftDown 2 1)ᵀ) i j| ≤ 4 * BA :=
    fun i j ↦ by
      have := abs_shiftRow_le_loc 2 (by positivity : 0 ≤ 2 * BA) ha1 h2a2 j i
      simpa only [Matrix.add_apply, Matrix.smul_apply, transpose_apply] using
        this.trans_eq (by ring)
  have h1 := abs_mulVec_le (by positivity) hM0 (hB 0) r
  have h2 := abs_mulVec_le (by positivity) hM1 (hB 1) r
  push_cast at h1 h2
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 3. Real-Analyticity of `reducedRemainder` -/

private lemma analyticAt_mulVec_comp {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    {f : (Fin 2 → ℝ) → (Fin q → ℝ)} {Y : Fin 2 → ℝ} (hf : AnalyticAt ℝ f Y) :
    AnalyticAt ℝ (fun Z ↦ M.mulVec (f Z)) Y := by
  simpa only [Function.comp_def, mulVecCLM_apply] using ((mulVecCLM M).analyticAt _).comp hf

private lemma analyticAt_dotProduct_comp {q : ℕ} (v : Fin q → ℝ)
    {f : (Fin 2 → ℝ) → (Fin q → ℝ)} {Y : Fin 2 → ℝ} (hf : AnalyticAt ℝ f Y) :
    AnalyticAt ℝ (fun Z ↦ v ⬝ᵥ f Z) Y := by
  let L : (Fin q → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ v ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add v x y
      map_smul' := fun c x ↦ by simp }
  exact (L.analyticAt _).comp hf

private lemma analyticAt_monomialVec_comp {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Y : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f Y) (k : ℕ) :
    AnalyticAt ℝ (fun Z ↦ monomialVec k (f Z 0) (f Z 1)) Y := by
  rw [analyticAt_pi_iff]
  intro j
  have h0 : AnalyticAt ℝ (fun Z ↦ f Z 0) Y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt _).comp hf
  have h1 : AnalyticAt ℝ (fun Z ↦ f Z 1) Y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt _).comp hf
  exact (h0.pow (k - j.val)).mul (h1.pow j.val)

private lemma analyticAt_homDeriv_comp {f g : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Y : Fin 2 → ℝ}
    (hf : AnalyticAt ℝ f Y) (hg : AnalyticAt ℝ g Y)
    (k : ℕ) (M : Matrix (Fin 2) (Fin (k + 2)) ℝ) :
    AnalyticAt ℝ (fun Z ↦ homDeriv k M (f Z) (g Z)) Y := by
  have hg0 : AnalyticAt ℝ (fun Z ↦ g Z 0) Y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt _).comp hg
  have hg1 : AnalyticAt ℝ (fun Z ↦ g Z 1) Y :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt _).comp hg
  have hm := analyticAt_monomialVec_comp hf k
  have hsum : AnalyticAt ℝ (fun Z ↦
      g Z 0 • (diffMatU (k + 1)).mulVec (monomialVec k (f Z 0) (f Z 1)) +
      g Z 1 • (diffMatV (k + 1)).mulVec (monomialVec k (f Z 0) (f Z 1))) Y :=
    (hg0.smul (analyticAt_mulVec_comp (diffMatU (k + 1)) hm)).add
      (hg1.smul (analyticAt_mulVec_comp (diffMatV (k + 1)) hm))
  simpa only [homDeriv_apply] using analyticAt_mulVec_comp M hsum

/-- Real-analyticity of `reducedRemainder J Γ n m φ Θ Hinv` on any open set `U` where `Hinv` is
real-analytic. -/
theorem analyticOnNhd_reducedRemainder {J Γ : Matrix (Fin 2) (Fin 2) ℝ}
    {n m : ℕ} {φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {U : Set (Fin 2 → ℝ)}
    (hHinv : AnalyticOnNhd ℝ Hinv U) :
    AnalyticOnNhd ℝ (reducedRemainder J Γ n m φ Θ Hinv) U := by
  intro Y hY
  have hH : AnalyticAt ℝ Hinv Y := hHinv Y hY
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have h1 : AnalyticAt ℝ (fun Z ↦ ((Γ * J).mulVec (Hinv Z - Γ⁻¹.mulVec Z)) 1) Y :=
    (p1.analyticAt _).comp
      (analyticAt_mulVec_comp (Γ * J) (hH.sub (analyticAt_mulVec_comp Γ⁻¹ analyticAt_id)))
  have h2 : AnalyticAt ℝ (fun Z ↦ (Γ.mulVec (polyNonlinearity n φ (Hinv Z))) 1) Y :=
    (p1.analyticAt _).comp
      (analyticAt_mulVec_comp Γ ((analyticAt_polyNonlinearity n φ (Hinv Y)).comp hH))
  have hF : AnalyticAt ℝ (fun Z ↦ polyVectorField J n φ (Hinv Z)) Y :=
    (analyticAt_polyVectorField J n φ (Hinv Y)).comp hH
  have h3_eq : (fun Z ↦ (fderiv ℝ (polyNonlinearPart m Θ) (Hinv Z)
      (polyVectorField J n φ (Hinv Z))) 1) =
      ∑ k ∈ Finset.Ico 1 m,
        fun Z ↦ (homDeriv k (Θ (k + 1)) (Hinv Z) (polyVectorField J n φ (Hinv Z))) 1 := by
    ext Z; rw [fderiv_polyNonlinearPart_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [homDeriv_apply]
  have h3 : AnalyticAt ℝ (fun Z ↦ (fderiv ℝ (polyNonlinearPart m Θ) (Hinv Z)
      (polyVectorField J n φ (Hinv Z))) 1) Y := by
    rw [h3_eq]
    exact Finset.analyticAt_sum _ fun k _ ↦
      (p1.analyticAt _).comp (analyticAt_homDeriv_comp hH hF k (Θ (k + 1)))
  have hq := analyticAt_dotProduct_comp (reducedQuadCoeff J Γ n m φ Θ)
    (analyticAt_monomialVec_comp (analyticAt_id (z := Y)) 2)
  have hc := analyticAt_dotProduct_comp (reducedCubicCoeff J Γ n m φ Θ)
    (analyticAt_monomialVec_comp (analyticAt_id (z := Y)) 3)
  have hrem_eq : reducedRemainder J Γ n m φ Θ Hinv = fun Z ↦
      (((Γ * J).mulVec (Hinv Z - Γ⁻¹.mulVec Z)) 1 +
        (Γ.mulVec (polyNonlinearity n φ (Hinv Z))) 1 +
        (fderiv ℝ (polyNonlinearPart m Θ) (Hinv Z) (polyVectorField J n φ (Hinv Z))) 1) -
      reducedQuadCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 2 (Z 0) (Z 1) -
      reducedCubicCoeff J Γ n m φ Θ ⬝ᵥ monomialVec 3 (Z 0) (Z 1) := by
    ext Z; rw [reducedRemainder_apply, reducedNonlinearity_apply]
  rw [hrem_eq]
  exact (((h1.add h2).add h3).sub hq).sub hc

/-! ### 4. Uniform $C^1$ Expansion and Pointwise Asymptotics (`\eqref{varsigma10}`) -/

private lemma abs_matrix_le_sum {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
    |A i j| ≤ ∑ i' : Fin p, ∑ j' : Fin q, |A i' j'| :=
  (Finset.single_le_sum (f := fun j' ↦ |A i j'|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin q, |A i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))

private lemma hasBallDegBound_polyTail {n : ℕ} {r M_φ BX BX' : ℝ} (hr1 : r ≤ 1)
    (hBX : 0 ≤ BX) (hBX' : 0 ≤ BX')
    {φ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ}
    (hφM : ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ k i j| ≤ M_φ)
    {X : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hX : ∀ i : Fin 2, HasBallDegBound r 1 BX BX' (fun Y ↦ X Y i))
    {a d : ℕ} (ha2 : 2 ≤ a) (hd1 : 1 ≤ d) (hda : d ≤ a) (i : Fin 2) :
    HasBallDegBound r d
      (∑ k ∈ Finset.Icc a n, (k + 1 : ℝ) * M_φ * BX ^ k)
      (∑ k ∈ Finset.Icc a n, (k + 1 : ℝ) * M_φ * ((k : ℝ) * BX ^ (k - 1) * BX'))
      (fun Y ↦ (∑ k ∈ Finset.Icc a n,
        (φ k).mulVec (monomialVec k (X Y 0) (X Y 1))) i) := by
  have hterm : ∀ k ∈ Finset.Icc a n,
      HasBallDegBound r d ((k + 1 : ℝ) * M_φ * BX ^ k)
        ((k + 1 : ℝ) * M_φ * ((k : ℝ) * BX ^ (k - 1) * BX'))
        (fun Y ↦ ((φ k).mulVec (monomialVec k (X Y 0) (X Y 1))) i) := fun k hk ↦ by
    have hk_mem : k ∈ Finset.Icc 2 n :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩
    have hka : d ≤ k := hda.trans (Finset.mem_Icc.mp hk).1
    have hmon := fun c ↦ hasBallDegBound_mono_deg hr1 (pow_nonneg hBX k) (by positivity)
      hka hd1 (hasBallDegBound_monomial hBX hX (by omega) c)
    simpa only [Nat.cast_add, Nat.cast_one] using
      hasBallDegBound_mulVec_coord (hφM k hk_mem) hmon i
  simpa only [Finset.sum_apply] using hasBallDegBound_sum (Finset.Icc a n) hterm

/-- Uniform coefficient and $C^1$ quartic/cubic remainder bounds for `reducedRemainder` given any
analytic local inverse `Hinv` on `Metric.ball 0 r_inv` (`r_inv ≤ 1`) satisfying uniform quartic
value and cubic derivative remainder bounds relative to the cubic approximate inverse. -/
theorem reducedNonlinearity_expansion_of_localInverse
    {n m : ℕ} {r_inv C_rem C_drem c₀ M_J M_φ M_Γ M_Θ : ℝ}
    (hr1 : r_inv ≤ 1) (hCrem : 0 ≤ C_rem) (hCdrem : 0 ≤ C_drem)
    (hc₀ : 0 < c₀) (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) :
    ∃ M_G2 > 0, ∃ M_G3 > 0, ∃ C_G4 > 0, ∃ C_G3 > 0,
      ∀ (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
        (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
        (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
        c₀ ≤ |Γ.det| →
        (∀ i j, |J i j| ≤ M_J) →
        (∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ k i j| ≤ M_φ) →
        (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ k i j| ≤ M_Θ) →
        AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) →
        (let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
         let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
         let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
           Γ⁻¹.mulVec Y + (invCoeff2 Γ Θ₂).mulVec (monomialVec 2 (Y 0) (Y 1)) +
             (invCoeff3 Γ Θ₂ Θ₃).mulVec (monomialVec 3 (Y 0) (Y 1))
         (∀ Y ∈ Metric.ball 0 r_inv, ‖Hinv Y - Q Y‖ ≤ C_rem * ‖Y‖ ^ 4) ∧
         (∀ Y ∈ Metric.ball 0 r_inv, ‖fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y‖ ≤ C_drem * ‖Y‖ ^ 3)) →
        ‖reducedQuadCoeff J Γ n m φ Θ‖ ≤ M_G2 ∧
        ‖reducedCubicCoeff J Γ n m φ Θ‖ ≤ M_G3 ∧
        AnalyticOnNhd ℝ (reducedRemainder J Γ n m φ Θ Hinv) (Metric.ball 0 r_inv) ∧
        (∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
          |reducedRemainder J Γ n m φ Θ Hinv Y| ≤ C_G4 * ‖Y‖ ^ 4) ∧
        (∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
          ‖fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) Y‖ ≤ C_G3 * ‖Y‖ ^ 3) := by
  obtain ⟨B_inv, hBi, hBi_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = M_Γ / c₀ := ⟨_, by positivity, rfl⟩
  obtain ⟨B₂, hB₂_nn, hB₂_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 96 * B_inv ^ 3 * M_Θ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B₃, hB₃_nn, hB₃_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 2 * B_inv * (13824 * B_inv ^ 4 * M_Θ ^ 2 + 2304 * B_inv ^ 3 * M_Θ) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B_ΓJ, hBΓJ_nn, hBΓJ_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * M_Γ * M_J := ⟨_, by positivity, rfl⟩
  obtain ⟨B_Γφ, hBΓφ_nn, hBΓφ_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * M_Γ * M_φ := ⟨_, by positivity, rfl⟩
  obtain ⟨B_P2, hBP2_nn, hBP2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 16 * B_inv ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨B_P3, hBP3_nn, hBP3_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 576 * B_inv ^ 3 := ⟨_, by positivity, rfl⟩
  obtain ⟨B_R2m, hBR2_nn, hBR2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 48 * B_inv * B₂ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨B_S1, hBS1_nn, hBS1_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 48 * M_J * M_Θ := ⟨_, by positivity, rfl⟩
  obtain ⟨B_S2, hBS2_nn, hBS2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 144 * M_J * M_Θ := ⟨_, by positivity, rfl⟩
  obtain ⟨B_T, hBT_nn, hBT_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 24 * M_Θ * M_φ := ⟨_, by positivity, rfl⟩
  obtain ⟨Cu, hCu_nn, hCu_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * B_inv := ⟨_, by positivity, rfl⟩
  obtain ⟨Cu', hCu'_nn, hCu'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 4 * B_inv := ⟨_, by positivity, rfl⟩
  obtain ⟨Cq, hCq_nn, hCq_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 3 * B₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨Cq', hCq'_nn, hCq'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 12 * B₂ := ⟨_, by positivity, rfl⟩
  obtain ⟨Cw, hCw_nn, hCw_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 4 * B₃ := ⟨_, by positivity, rfl⟩
  obtain ⟨Cw', hCw'_nn, hCw'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 24 * B₃ := ⟨_, by positivity, rfl⟩
  obtain ⟨Cv, hCv_nn, hCv_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cw + C_rem := ⟨_, by positivity, rfl⟩
  obtain ⟨Cv', hCv'_nn, hCv'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cw' + C_drem := ⟨_, by positivity, rfl⟩
  obtain ⟨Cs, hCs_nn, hCs_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cq + Cv := ⟨_, by positivity, rfl⟩
  obtain ⟨Cs', hCs'_nn, hCs'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cq' + Cv' := ⟨_, by positivity, rfl⟩
  obtain ⟨BX, hBX_nn, hBX_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cu + Cs := ⟨_, by positivity, rfl⟩
  obtain ⟨BX', hBX'_nn, hBX'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = Cu' + Cs' := ⟨_, by positivity, rfl⟩
  obtain ⟨CR2, hCR2_nn, hCR2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 2 * Cu * Cv + Cq ^ 2 + 2 * Cq * Cv + Cv ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨CR2', hCR2'_nn, hCR2'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 2 * (Cu * Cv' + Cv * Cu') + 2 * Cq * Cq' +
        2 * (Cq * Cv' + Cv * Cq') + 2 * Cv * Cv' := ⟨_, by positivity, rfl⟩
  obtain ⟨CR3, hCR3_nn, hCR3_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 3 * Cu ^ 2 * Cs + 3 * Cu * Cs ^ 2 + Cs ^ 3 := ⟨_, by positivity, rfl⟩
  obtain ⟨CR3', hCR3'_nn, hCR3'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 3 * (Cu ^ 2 * Cs' + Cs * (2 * Cu * Cu')) +
        3 * (Cu * (2 * Cs * Cs') + Cs ^ 2 * Cu') + 3 * Cs ^ 2 * Cs' := ⟨_, by positivity, rfl⟩
  obtain ⟨CΨ4, hCΨ4_nn, hCΨ4_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 4 n, (k + 1 : ℝ) * M_φ * BX ^ k :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CΨ4', hCΨ4'_nn, hCΨ4'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 4 n, (k + 1 : ℝ) * M_φ * ((k : ℝ) * BX ^ (k - 1) * BX') :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CΨ3, hCΨ3_nn, hCΨ3_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 3 n, (k + 1 : ℝ) * M_φ * BX ^ k :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CΨ3', hCΨ3'_nn, hCΨ3'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 3 n, (k + 1 : ℝ) * M_φ * ((k : ℝ) * BX ^ (k - 1) * BX') :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CΨ2, hCΨ2_nn, hCΨ2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 2 n, (k + 1 : ℝ) * M_φ * BX ^ k :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CΨ2', hCΨ2'_nn, hCΨ2'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Icc 2 n, (k + 1 : ℝ) * M_φ * ((k : ℝ) * BX ^ (k - 1) * BX') :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by positivity, rfl⟩
  obtain ⟨CF, hCF_nn, hCF_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * M_J * BX + CΨ2 := ⟨_, by positivity, rfl⟩
  obtain ⟨CF', hCF'_nn, hCF'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * M_J * BX' + CΨ2' :=
    ⟨_, by positivity, rfl⟩
  let KM : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (k + 1 : ℝ) * M_Θ)
  obtain ⟨CD1, hCD1_nn, hCD1_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * (KM 1 * BX ^ 1) * CΨ3 :=
    ⟨_, by dsimp only [KM]; positivity, rfl⟩
  obtain ⟨CD1', hCD1'_nn, hCD1'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 2 * (KM 1 * BX ^ 1 * CΨ3' + CΨ3 * (KM 1 * ((1 : ℝ) * BX ^ 0 * BX'))) :=
    ⟨_, by dsimp only [KM]; positivity, rfl⟩
  obtain ⟨CD2, hCD2_nn, hCD2_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧ x = 2 * (KM 2 * BX ^ 2) * CΨ2 :=
    ⟨_, by dsimp only [KM]; positivity, rfl⟩
  obtain ⟨CD2', hCD2'_nn, hCD2'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = 2 * (KM 2 * BX ^ 2 * CΨ2' + CΨ2 * (KM 2 * ((2 : ℝ) * BX ^ 1 * BX'))) :=
    ⟨_, by dsimp only [KM]; positivity, rfl⟩
  obtain ⟨CDtail, hCDt_nn, hCDt_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Ico 3 m, 2 * (KM k * BX ^ k) * CF :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by dsimp only [KM]; positivity, rfl⟩
  obtain ⟨CDtail', hCDt'_nn, hCDt'_eq⟩ : ∃ x : ℝ, 0 ≤ x ∧
      x = ∑ k ∈ Finset.Ico 3 m,
        2 * (KM k * BX ^ k * CF' + CF * (KM k * ((k : ℝ) * BX ^ (k - 1) * BX'))) :=
    ⟨_, Finset.sum_nonneg fun _ _ ↦ by dsimp only [KM]; positivity, rfl⟩
  let M_G2 : ℝ := 2 * B_ΓJ * B₂ + 3 * B_Γφ * B_P2 + 3 * B_P2 * B_S1 + 1
  let M_G3 : ℝ := 2 * B_ΓJ * B₃ + 3 * B_Γφ * B_R2m + 4 * B_Γφ * B_P3 +
    3 * B_R2m * B_S1 + 4 * B_P3 * (B_S2 + B_T) + 1
  let C_G4 : ℝ := 2 * B_ΓJ * C_rem + 3 * B_Γφ * CR2 + 4 * B_Γφ * CR3 + 2 * M_Γ * CΨ4 +
    3 * B_S1 * CR2 + 4 * (B_S2 + B_T) * CR3 + CD1 + CD2 + CDtail + 1
  let C_G3 : ℝ := 2 * B_ΓJ * C_drem + 3 * B_Γφ * CR2' + 4 * B_Γφ * CR3' + 2 * M_Γ * CΨ4' +
    3 * B_S1 * CR2' + 4 * (B_S2 + B_T) * CR3' + CD1' + CD2' + CDtail' + 1
  refine ⟨M_G2, by positivity, M_G3, by positivity, C_G4, by positivity, C_G3, by positivity, ?_⟩
  intro J Γ φ Θ Hinv hdet hJM hφM hΓM hΘM hHinv_ana hrem_hyp
  let φ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ n then φ 2 else 0
  let φ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ n then φ 3 else 0
  let Θ₂ : Matrix (Fin 2) (Fin 3) ℝ := if 2 ≤ m then Θ 2 else 0
  let Θ₃ : Matrix (Fin 2) (Fin 4) ℝ := if 3 ≤ m then Θ 3 else 0
  let Ξ₂ := invCoeff2 Γ Θ₂
  let Ξ₃ := invCoeff3 Γ Θ₂ Θ₃
  let Q : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun Y ↦
    Γ⁻¹.mulVec Y + Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1)) +
      Ξ₃.mulVec (monomialVec 3 (Y 0) (Y 1))
  have hcond : ∀ {N k : ℕ} {B : ℝ} {ψ : (d : ℕ) → Matrix (Fin 2) (Fin (d + 1)) ℝ},
      0 ≤ B → 2 ≤ k → (∀ d ∈ Finset.Icc 2 N, ∀ i j, |ψ d i j| ≤ B) →
      ∀ i j, |(if k ≤ N then ψ k else 0) i j| ≤ B := fun hB hk hψ i j ↦ by
    split_ifs with h
    · exact hψ _ (Finset.mem_Icc.mpr ⟨hk, h⟩) i j
    · simp [hB]
  have hΓi : ∀ i j, |Γ⁻¹ i j| ≤ B_inv := fun i j ↦
    (abs_inv_fin_two_le hc₀ hdet hΓM i j).trans_eq hBi_eq.symm
  have hφ₂M : ∀ i j, |φ₂ i j| ≤ M_φ := hcond hMφ le_rfl hφM
  have hφ₃M : ∀ i j, |φ₃ i j| ≤ M_φ := hcond hMφ (by decide) hφM
  have hΘ₂M : ∀ i j, |Θ₂ i j| ≤ M_Θ := hcond hMΘ le_rfl hΘM
  have hΘ₃M : ∀ i j, |Θ₃ i j| ≤ M_Θ := hcond hMΘ (by decide) hΘM
  have hΞ₂ : ∀ i j, |Ξ₂ i j| ≤ B₂ := fun i j ↦
    (abs_invCoeff2_le hBi hMΘ hΓi hΘ₂M i j).trans_eq hB₂_eq.symm
  have hΞ₃ : ∀ i j, |Ξ₃ i j| ≤ B₃ := fun i j ↦
    (abs_invCoeff3_le hBi hMΘ hΓi hΘ₂M hΘ₃M i j).trans_eq hB₃_eq.symm
  have hΓJ : ∀ i j, |(Γ * J) i j| ≤ B_ΓJ := fun i j ↦
    (abs_matrix_mul_le hMΓ hΓM hJM i j).trans_eq (by rw [hBΓJ_eq]; push_cast; ring)
  have hΓφ₂ : ∀ i j, |(Γ * φ₂) i j| ≤ B_Γφ := fun i j ↦
    (abs_matrix_mul_le hMΓ hΓM hφ₂M i j).trans_eq (by rw [hBΓφ_eq]; push_cast; ring)
  have hΓφ₃ : ∀ i j, |(Γ * φ₃) i j| ≤ B_Γφ := fun i j ↦
    (abs_matrix_mul_le hMΓ hΓM hφ₃M i j).trans_eq (by rw [hBΓφ_eq]; push_cast; ring)
  have hP2 : ∀ i j, |linMonomialMat 2 Γ⁻¹ i j| ≤ B_P2 := fun i j ↦
    (abs_linMonomialMat_two_le_loc hBi hΓi i j).trans_eq hBP2_eq.symm
  have hP3 : ∀ i j, |linMonomialMat 3 Γ⁻¹ i j| ≤ B_P3 := fun i j ↦
    (abs_linMonomialMat_three_le_loc hBi hΓi i j).trans_eq hBP3_eq.symm
  have hR2m : ∀ i j, |quadCrossMat Γ⁻¹ Ξ₂ i j| ≤ B_R2m := fun i j ↦
    (abs_quadCrossMat_le_loc hBi hB₂_nn hΓi hΞ₂ i j).trans_eq hBR2_eq.symm
  have hS1 : ∀ j, |derivOpS 1 J Θ₂ j| ≤ B_S1 := fun j ↦
    (abs_derivOpS_le 1 hMJ hJM hΘ₂M j).trans_eq (by rw [hBS1_eq]; push_cast; ring)
  have hS2 : ∀ j, |derivOpS 2 J Θ₃ j| ≤ B_S2 := fun j ↦
    (abs_derivOpS_le 2 hMJ hJM hΘ₃M j).trans_eq (by rw [hBS2_eq]; push_cast; ring)
  have hT : ∀ j, |quadCrossOpT Θ₂ φ₂ j| ≤ B_T := fun j ↦
    (abs_quadCrossOpT_le hMΘ hΘ₂M hφ₂M j).trans_eq hBT_eq.symm
  have hS2T : ∀ j, |(derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂) j| ≤ B_S2 + B_T := fun j ↦
    (abs_add_le _ _).trans (add_le_add (hS2 j) (hT j))
  have hG2_bd : ‖reducedQuadCoeff J Γ n m φ Θ‖ ≤ M_G2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs, reducedQuadCoeff_apply]
    change |((Γ * J * Ξ₂) 1 j + (Γ * φ₂ * linMonomialMat 2 Γ⁻¹) 1 j) +
      ((linMonomialMat 2 Γ⁻¹)ᵀ.mulVec (derivOpS 1 J Θ₂)) j| ≤ M_G2
    have h1 := abs_matrix_mul_le hBΓJ_nn hΓJ hΞ₂ 1 j
    have h2 := abs_matrix_mul_le hBΓφ_nn hΓφ₂ hP2 1 j
    have h3 := abs_mulVec_le (M := (linMonomialMat 2 Γ⁻¹)ᵀ) hBP2_nn
      (fun i c ↦ by simpa [transpose_apply] using hP2 c i) hS1 j
    push_cast at h1 h2 h3
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    dsimp only [M_G2]; linarith
  have hG3_bd : ‖reducedCubicCoeff J Γ n m φ Θ‖ ≤ M_G3 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs, reducedCubicCoeff_apply]
    change |((Γ * J * Ξ₃) 1 j + (Γ * φ₂ * quadCrossMat Γ⁻¹ Ξ₂) 1 j +
        (Γ * φ₃ * linMonomialMat 3 Γ⁻¹) 1 j) +
      ((quadCrossMat Γ⁻¹ Ξ₂)ᵀ.mulVec (derivOpS 1 J Θ₂)) j +
      ((linMonomialMat 3 Γ⁻¹)ᵀ.mulVec (derivOpS 2 J Θ₃ + quadCrossOpT Θ₂ φ₂)) j| ≤ M_G3
    have h1 := abs_matrix_mul_le hBΓJ_nn hΓJ hΞ₃ 1 j
    have h2 := abs_matrix_mul_le hBΓφ_nn hΓφ₂ hR2m 1 j
    have h3 := abs_matrix_mul_le hBΓφ_nn hΓφ₃ hP3 1 j
    have h4 := abs_mulVec_le (M := (quadCrossMat Γ⁻¹ Ξ₂)ᵀ) hBR2_nn
      (fun i c ↦ by simpa [transpose_apply] using hR2m c i) hS1 j
    have h5 := abs_mulVec_le (M := (linMonomialMat 3 Γ⁻¹)ᵀ) hBP3_nn
      (fun i c ↦ by simpa [transpose_apply] using hP3 c i) hS2T j
    push_cast at h1 h2 h3 h4 h5
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)
    dsimp only [M_G3]; linarith
  have hrem_b : ∀ i : Fin 2, HasBallDegBound r_inv 4 C_rem C_drem
      (fun Y ↦ (Hinv Y - Q Y) i) := fun i ↦ by
    have hlin : Differentiable ℝ (fun Y : Fin 2 → ℝ ↦ Γ⁻¹.mulVec Y) := by
      have heq : (fun Y : Fin 2 → ℝ ↦ Γ⁻¹.mulVec Y) = mulVecCLM Γ⁻¹ :=
        funext fun Y ↦ (mulVecCLM_apply Γ⁻¹ Y).symm
      rw [heq]; exact (mulVecCLM Γ⁻¹).differentiable
    have hQ_diff : Differentiable ℝ Q :=
      (hlin.add ((contDiff_mulVec_monomialVec 2 Ξ₂).differentiable (by simp))).add
        ((contDiff_mulVec_monomialVec 3 Ξ₃).differentiable (by simp))
    have hsub_diff : DifferentiableOn ℝ (fun Z ↦ Hinv Z - Q Z) (Metric.ball 0 r_inv) :=
      hHinv_ana.differentiableOn.sub hQ_diff.differentiableOn
    let piCLM : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
    refine ⟨piCLM.differentiable.comp_differentiableOn hsub_diff, fun Y hY ↦ ?_, fun Y hY ↦ ?_⟩
    · have hpi : |(Hinv Y - Q Y) i| ≤ ‖Hinv Y - Q Y‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (Hinv Y - Q Y) i
      exact hpi.trans (hrem_hyp.1 Y hY)
    · have hcomp : fderiv ℝ (fun Z ↦ (Hinv Z - Q Z) i) Y =
          piCLM.comp (fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y) :=
        (piCLM.hasFDerivAt.comp Y
          (hsub_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hY)).hasFDerivAt).fderiv
      rw [hcomp]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change |(fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y w) i| ≤ _
      have hpi : |(fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y w) i| ≤
          ‖fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fderiv ℝ (fun Z ↦ Hinv Z - Q Z) Y w) i
      exact hpi.trans ((ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right (hrem_hyp.2 Y hY) (norm_nonneg w)))
  have hu_b : ∀ i : Fin 2, HasBallDegBound r_inv 1 Cu Cu' (fun Y ↦ (Γ⁻¹.mulVec Y) i) := fun i ↦ by
    have h1 := hasBallDegBound_mulVec_monomialVec (r := r_inv) (k := 1) le_rfl hBi hΓi i
    have heq : (fun Y : Fin 2 → ℝ ↦ (Γ⁻¹.mulVec Y) i) =
        fun Y ↦ (Γ⁻¹.mulVec (monomialVec 1 (Y 0) (Y 1))) i := by
      ext Y; simp [mulVec, dotProduct, Fin.sum_univ_two, monomialVec_apply]
    rw [heq]; convert h1 using 1 <;> [rw [hCu_eq]; rw [hCu'_eq]] <;> ring
  have hq_b : ∀ i : Fin 2, HasBallDegBound r_inv 2 Cq Cq'
      (fun Y ↦ (Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1))) i) := fun i ↦ by
    convert hasBallDegBound_mulVec_monomialVec (r := r_inv) (k := 2) (by decide)
      hB₂_nn hΞ₂ i using 1 <;> [rw [hCq_eq]; rw [hCq'_eq]] <;> ring
  have hw_b : ∀ i : Fin 2, HasBallDegBound r_inv 3 Cw Cw'
      (fun Y ↦ (Ξ₃.mulVec (monomialVec 3 (Y 0) (Y 1))) i) := fun i ↦ by
    convert hasBallDegBound_mulVec_monomialVec (r := r_inv) (k := 3) (by decide)
      hB₃_nn hΞ₃ i using 1 <;> [rw [hCw_eq]; rw [hCw'_eq]] <;> ring
  have hv_b : ∀ i : Fin 2, HasBallDegBound r_inv 3 Cv Cv'
      (fun Y ↦ (Hinv Y - Γ⁻¹.mulVec Y - Ξ₂.mulVec (monomialVec 2 (Y 0) (Y 1))) i) := fun i ↦ by
    have h0 := (hw_b i).add (hasBallDegBound_mono_deg hr1 hCrem hCdrem
      (by decide) (by decide) (hrem_b i))
    rw [← hCv_eq, ← hCv'_eq] at h0
    exact h0.congr_fun _ fun Y ↦ by simp only [Q, Pi.add_apply, Pi.sub_apply]; ring
  have hs_b : ∀ i : Fin 2, HasBallDegBound r_inv 2 Cs Cs'
      (fun Y ↦ (Hinv Y - Γ⁻¹.mulVec Y) i) := fun i ↦ by
    have h0 := (hq_b i).add (hasBallDegBound_mono_deg hr1 hCv_nn hCv'_nn
      (by decide) (by decide) (hv_b i))
    rw [← hCs_eq, ← hCs'_eq] at h0
    exact h0.congr_fun _ fun Y ↦ by simp only [Pi.sub_apply]; ring
  have hX_b : ∀ i : Fin 2, HasBallDegBound r_inv 1 BX BX' (fun Y ↦ Hinv Y i) := fun i ↦ by
    have h0 := (hu_b i).add (hasBallDegBound_mono_deg hr1 hCs_nn hCs'_nn
      (by decide) le_rfl (hs_b i))
    rw [← hBX_eq, ← hBX'_eq] at h0
    exact h0.congr_fun _ fun Y ↦ by simp only [Pi.sub_apply]; ring
  have hR2_b := fun j ↦ by
    have h := hasBallDegBound_R2 hr1 hCu_nn hCq_nn hCv_nn hCq'_nn hCv'_nn hu_b hq_b hv_b j
    rwa [← hCR2_eq, ← hCR2'_eq] at h
  have hR3_b := fun j ↦ by
    have h := hasBallDegBound_R3 hr1 hCu_nn hCu'_nn hCs_nn hCs'_nn hu_b hs_b j
    rwa [← hCR3_eq, ← hCR3'_eq] at h
  have hΨ4_b := fun i ↦ by
    have h := hasBallDegBound_polyTail (a := 4) (d := 4) hr1 hBX_nn hBX'_nn hφM hX_b
      (by decide) (by decide) le_rfl i
    rwa [← hCΨ4_eq, ← hCΨ4'_eq] at h
  have hΨ3_b := fun i ↦ by
    have h := hasBallDegBound_polyTail (a := 3) (d := 3) hr1 hBX_nn hBX'_nn hφM hX_b
      (by decide) (by decide) le_rfl i
    rwa [← hCΨ3_eq, ← hCΨ3'_eq] at h
  have hΨ2_b : ∀ i : Fin 2, HasBallDegBound r_inv 2 CΨ2 CΨ2'
      (fun Y ↦ polyNonlinearity n φ (Hinv Y) i) := fun i ↦ by
    have h := hasBallDegBound_polyTail (a := 2) (d := 2) hr1 hBX_nn hBX'_nn hφM hX_b
      le_rfl (by decide) le_rfl i
    rw [← hCΨ2_eq, ← hCΨ2'_eq] at h
    exact h.congr_fun _ fun Y ↦ by rw [polyNonlinearity_apply]
  have hF_b : ∀ i : Fin 2, HasBallDegBound r_inv 1 CF CF'
      (fun Y ↦ polyVectorField J n φ (Hinv Y) i) := fun i ↦ by
    have h1 := hasBallDegBound_mulVec_coord hJM hX_b i
    have h2 := hasBallDegBound_mono_deg hr1 hCΨ2_nn hCΨ2'_nn (by decide) le_rfl (hΨ2_b i)
    have h12 := (h1.add h2).congr_fun (fun Y ↦ polyVectorField J n φ (Hinv Y) i) fun Y ↦ by
      rw [polyVectorField_apply]; rfl
    rw [hCF_eq, hCF'_eq]
    exact h12
  have hp1 := hasBallDegBound_mulVec_coord hΓJ hrem_b 1
  have hp2 := hasBallDegBound_mulVec_coord hΓφ₂ hR2_b 1
  have hp3 := hasBallDegBound_mulVec_coord hΓφ₃ hR3_b 1
  have hp4 := hasBallDegBound_mulVec_coord hΓM hΨ4_b 1
  have hp5 := hasBallDegBound_dotProduct hS1 hR2_b
  have hp6 := hasBallDegBound_dotProduct hS2T hR3_b
  have hp7 : HasBallDegBound r_inv 4 CD1 CD1'
      (fun Y ↦ (homDeriv 1 Θ₂ (Hinv Y)
        (∑ k ∈ Finset.Icc 3 n, (φ k).mulVec (monomialVec k (Hinv Y 0) (Hinv Y 1)))) 1) := by
    have h := hasBallDegBound_homDeriv_one (k := 1) (d_w := 3) le_rfl (by decide) hMΘ hBX_nn
      hCΨ3_nn hΘ₂M hX_b hΨ3_b
    rw [hCD1_eq, hCD1'_eq]
    convert h using 1
    dsimp only [KM]; push_cast; ring
  have hp8 : HasBallDegBound r_inv 4 CD2 CD2'
      (fun Y ↦ (homDeriv 2 Θ₃ (Hinv Y) (polyNonlinearity n φ (Hinv Y))) 1) := by
    have h := hasBallDegBound_homDeriv_one (k := 2) (d_w := 2) (by decide) (by decide) hMΘ hBX_nn
      hCΨ2_nn hΘ₃M hX_b hΨ2_b
    rw [hCD2_eq, hCD2'_eq]
    exact h
  have hp9 : HasBallDegBound r_inv 4 CDtail CDtail'
      (fun Y ↦ ∑ k ∈ Finset.Ico 3 m,
        (homDeriv k (Θ (k + 1)) (Hinv Y) (polyVectorField J n φ (Hinv Y))) 1) := by
    rw [hCDt_eq, hCDt'_eq]
    refine hasBallDegBound_sum (Finset.Ico 3 m) fun k hk ↦ ?_
    have hk_ico := Finset.mem_Ico.mp hk
    have hk1_mem : k + 1 ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbd := hasBallDegBound_homDeriv_one (k := k) (d_w := 1) (by omega) le_rfl hMΘ hBX_nn
      hCF_nn (hΘM (k + 1) hk1_mem) hX_b hF_b
    exact hasBallDegBound_mono_deg hr1 (by dsimp only [KM]; positivity)
      (by dsimp only [KM]; positivity) (by omega) (by decide) hbd
  have htot := ((((((((hp1.add hp2).add hp3).add hp4).add hp5).add hp6).add hp7).add hp8).add
    hp9).congr_fun (reducedRemainder J Γ n m φ Θ Hinv) fun Y ↦
      (reducedRemainder_decomp J Γ n m φ Θ Hinv Y).symm
  have hC4_le : ((2 : ℕ) : ℝ) * B_ΓJ * C_rem + ((3 : ℕ) : ℝ) * B_Γφ * CR2 +
      ((4 : ℕ) : ℝ) * B_Γφ * CR3 + ((2 : ℕ) : ℝ) * M_Γ * CΨ4 +
      ((3 : ℕ) : ℝ) * B_S1 * CR2 + ((4 : ℕ) : ℝ) * (B_S2 + B_T) * CR3 +
      CD1 + CD2 + CDtail ≤ C_G4 := by dsimp only [C_G4]; push_cast; linarith
  have hC3_le : ((2 : ℕ) : ℝ) * B_ΓJ * C_drem + ((3 : ℕ) : ℝ) * B_Γφ * CR2' +
      ((4 : ℕ) : ℝ) * B_Γφ * CR3' + ((2 : ℕ) : ℝ) * M_Γ * CΨ4' +
      ((3 : ℕ) : ℝ) * B_S1 * CR2' + ((4 : ℕ) : ℝ) * (B_S2 + B_T) * CR3' +
      CD1' + CD2' + CDtail' ≤ C_G3 := by dsimp only [C_G3]; push_cast; linarith
  exact ⟨hG2_bd, hG3_bd, analyticOnNhd_reducedRemainder hHinv_ana,
    fun Y hY ↦ (htot.val Y hY).trans
      (mul_le_mul_of_nonneg_right hC4_le (pow_nonneg (norm_nonneg Y) 4)),
    fun Y hY ↦ (htot.deriv Y hY).trans
      (mul_le_mul_of_nonneg_right hC3_le (pow_nonneg (norm_nonneg Y) 3))⟩

/-- Uniform local inverse and $C^1$ cubic expansion theorem for bounded families `(J, φ, Γ, Θ)`:
yields a uniform ball `Metric.ball 0 r_inv`, uniform coefficient bounds `M_G2, M_G3`, uniform
inverse norm bound `C_inv`, and uniform quartic value and cubic derivative remainder bounds
`C_G4, C_G3` for `reducedRemainder`. -/
theorem uniform_reducedNonlinearity_expansion
    {n m : ℕ} {c₀ M_J M_φ M_Γ M_Θ : ℝ}
    (hc₀ : 0 < c₀) (hMJ : 0 ≤ M_J) (hMφ : 0 ≤ M_φ) (hMΓ : 0 ≤ M_Γ) (hMΘ : 0 ≤ M_Θ) :
    ∃ r_inv > 0, ∃ C_inv > 0, ∃ C_G4 > 0, ∃ C_G3 > 0, ∃ M_G2 > 0, ∃ M_G3 > 0,
      ∀ (J Γ : Matrix (Fin 2) (Fin 2) ℝ)
        (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ),
        c₀ ≤ |Γ.det| →
        (∀ i j, |J i j| ≤ M_J) →
        (∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ k i j| ≤ M_φ) →
        (∀ i j, |Γ i j| ≤ M_Γ) →
        (∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ k i j| ≤ M_Θ) →
        ‖reducedQuadCoeff J Γ n m φ Θ‖ ≤ M_G2 ∧
        ‖reducedCubicCoeff J Γ n m φ Θ‖ ≤ M_G3 ∧
        ∃ (Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
          Hinv 0 = 0 ∧
          AnalyticOnNhd ℝ Hinv (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, polyCoordMap Γ m Θ (Hinv Y) = Y) ∧
          (∀ Y ∈ Metric.ball 0 r_inv,
            (fderiv ℝ (polyCoordMap Γ m Θ) (Hinv Y)).comp (fderiv ℝ Hinv Y) =
              ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ∧
          (∀ Y ∈ Metric.ball 0 r_inv, ‖Hinv Y‖ ≤ C_inv * ‖Y‖) ∧
          AnalyticOnNhd ℝ (reducedRemainder J Γ n m φ Θ Hinv) (Metric.ball 0 r_inv) ∧
          (∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
            |reducedRemainder J Γ n m φ Θ Hinv Y| ≤ C_G4 * ‖Y‖ ^ 4) ∧
          (∀ Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv,
            ‖fderiv ℝ (reducedRemainder J Γ n m φ Θ Hinv) Y‖ ≤ C_G3 * ‖Y‖ ^ 3) := by
  obtain ⟨r₀, hr₀_pos, C_inv, hCinv_pos, C_rem, hCrem_pos, C_drem, hCdrem_pos, hloc⟩ :=
    uniform_localInverse_polyCoordMap (m := m) hc₀ hMΓ hMΘ
  let r_inv : ℝ := min r₀ 1
  have hr_sub : Metric.ball (0 : Fin 2 → ℝ) r_inv ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (min_le_left r₀ 1)
  obtain ⟨M_G2, hMG2, M_G3, hMG3, C_G4, hCG4, C_G3, hCG3, hexp⟩ :=
    reducedNonlinearity_expansion_of_localInverse (n := n) (m := m) (min_le_right r₀ 1)
      hCrem_pos.le hCdrem_pos.le hc₀ hMJ hMφ hMΓ hMΘ
  refine ⟨r_inv, lt_min hr₀_pos zero_lt_one, C_inv, hCinv_pos, C_G4, hCG4, C_G3, hCG3,
    M_G2, hMG2, M_G3, hMG3, fun J Γ φ Θ hdet hJM hφM hΓM hΘM ↦ ?_⟩
  obtain ⟨Hinv, h0, hana, hinv, hcomp, hnorm, hval, hdval⟩ := hloc Γ Θ hdet hΓM hΘM
  obtain ⟨hG2, hG3, hR_ana, hR_val, hR_dval⟩ := hexp J Γ φ Θ Hinv hdet hJM hφM hΓM hΘM
    (hana.mono hr_sub) ⟨fun Y hY ↦ hval Y (hr_sub hY), fun Y hY ↦ hdval Y (hr_sub hY)⟩
  exact ⟨hG2, hG3, Hinv, h0, hana.mono hr_sub, fun Y hY ↦ hinv Y (hr_sub hY),
    fun Y hY ↦ hcomp Y (hr_sub hY), fun Y hY ↦ hnorm Y (hr_sub hY), hR_ana, hR_val, hR_dval⟩

/-- Pointwise cubic asymptotic expansion (`\eqref{varsigma10}`): for any nonsingular $\Gamma$ and
any continuous local right inverse `Hinv` of `polyCoordMap Γ m Θ` with `Hinv 0 = 0`,
$G(Y) = \mathcal{G}_2 \cdot \Lambda_2(Y) + \mathcal{G}_3 \cdot \Lambda_3(Y) +
\mathcal{O}(\|Y\|^4)$ as $Y \to 0$. -/
theorem reducedNonlinearity_isBigO {J Γ : Matrix (Fin 2) (Fin 2) ℝ} (hΓ : Γ.det ≠ 0)
    (n m : ℕ) (φ Θ : (k : ℕ) → Matrix (Fin 2) (Fin (k + 1)) ℝ)
    {Hinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hinv : ∀ᶠ Y in 𝓝 0, polyCoordMap Γ m Θ (Hinv Y) = Y)
    (h0 : Hinv 0 = 0) (hcont : ContinuousAt Hinv 0) :
    reducedRemainder J Γ n m φ Θ Hinv =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 4 := by
  let M_J : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |J i j|
  let M_φ : ℝ := ∑ k ∈ Finset.Icc 2 n, ∑ i : Fin 2, ∑ j : Fin (k + 1), |φ k i j|
  let M_Γ : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |Γ i j|
  let M_Θ : ℝ := ∑ k ∈ Finset.Icc 2 m, ∑ i : Fin 2, ∑ j : Fin (k + 1), |Θ k i j|
  have hc₀ : 0 < |Γ.det| := abs_pos.mpr hΓ
  have hMJ0 : 0 ≤ M_J := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMφ0 : 0 ≤ M_φ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMΓ0 : 0 ≤ M_Γ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMΘ0 : 0 ≤ M_Θ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hφM : ∀ k ∈ Finset.Icc 2 n, ∀ i j, |φ k i j| ≤ M_φ := fun k hk i j ↦
    (abs_matrix_le_sum (φ k) i j).trans (Finset.single_le_sum
      (f := fun k' ↦ ∑ i' : Fin 2, ∑ j' : Fin (k' + 1), |φ k' i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk)
  have hΘM : ∀ k ∈ Finset.Icc 2 m, ∀ i j, |Θ k i j| ≤ M_Θ := fun k hk i j ↦
    (abs_matrix_le_sum (Θ k) i j).trans (Finset.single_le_sum
      (f := fun k' ↦ ∑ i' : Fin 2, ∑ j' : Fin (k' + 1), |Θ k' i' j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk)
  obtain ⟨r_inv, hr_pos, C_inv, hCinv_pos, C_G4, _, _, _, _, _, _, _, hunif⟩ :=
    uniform_reducedNonlinearity_expansion (n := n) (m := m) hc₀ hMJ0 hMφ0 hMΓ0 hMΘ0
  obtain ⟨-, -, Hinv_u, -, -, hinv_u, -, hnorm_u, -, hval_u, -⟩ :=
    hunif J Γ φ Θ le_rfl (abs_matrix_le_sum J) hφM (abs_matrix_le_sum Γ) hΘM
  let K_inv : ℝ := 2 * (M_Γ / |Γ.det|) + 1
  let C_G1 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k + 2 : ℝ) * M_Θ * (2 * (k + 1 : ℝ))
  let R_x : ℝ := min (1 / 2) (1 / (4 * K_inv * (C_G1 + 1)))
  have hKinv_pos : 0 < K_inv := by positivity
  have hCG1_nn : 0 ≤ C_G1 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hRx_pos : 0 < R_x := lt_min (by norm_num) (by positivity)
  have hlip : ∀ X₁ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
      ∀ X₂ ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
        ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
          (1 / 2 : ℝ) * ‖X₁ - X₂‖ := fun X₁ hX₁ X₂ hX₂ ↦ by
    have hbd : ∀ X ∈ Metric.closedBall (0 : Fin 2 → ℝ) R_x,
        ‖fderiv ℝ (polyNonlinearPart m Θ) X‖ ≤ C_G1 * R_x := fun X hX ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      exact (norm_fderiv_polyNonlinearPart_le hMΘ0 hΘM
        (hX.trans ((min_le_left _ _).trans (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left hX hCG1_nn)
    have hmvt := (convex_closedBall (0 : Fin 2 → ℝ) R_x).norm_image_sub_le_of_norm_fderiv_le
      (fun X _ ↦ (contDiff_polyNonlinearPart m Θ).differentiable (by simp) X) hbd hX₂ hX₁
    have hmul : ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖ ≤
        K_inv * ‖polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂‖ :=
      (norm_mulVec_le_of_abs_le (by positivity)
        (abs_inv_fin_two_le hc₀ le_rfl (abs_matrix_le_sum Γ)) _).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [K_inv]; push_cast; linarith) (norm_nonneg _))
    have hsmall : K_inv * (C_G1 * R_x) ≤ 1 / 2 := by
      calc K_inv * (C_G1 * R_x)
          ≤ K_inv * (C_G1 * (1 / (4 * K_inv * (C_G1 + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hCG1_nn)
              hKinv_pos.le
        _ = C_G1 / (4 * (C_G1 + 1)) := by field_simp [hKinv_pos.ne']
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖Γ⁻¹.mulVec (polyNonlinearPart m Θ X₁ - polyNonlinearPart m Θ X₂)‖
        ≤ (K_inv * (C_G1 * R_x)) * ‖X₁ - X₂‖ := by
          linarith [hmul.trans (mul_le_mul_of_nonneg_left hmvt hKinv_pos.le)]
      _ ≤ (1 / 2 : ℝ) * ‖X₁ - X₂‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hHinv_small : ∀ᶠ Y in 𝓝 (0 : Fin 2 → ℝ), ‖Hinv Y‖ ≤ R_x := by
    filter_upwards [(show Tendsto Hinv (𝓝 0) (𝓝 0) by simpa [h0] using hcont.tendsto).eventually
      (Metric.closedBall_mem_nhds 0 hRx_pos)] with Y hY
    simpa [Metric.mem_closedBall, dist_zero_right] using hY
  refine IsBigO.of_bound C_G4 ?_
  filter_upwards [hinv, hHinv_small,
    Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (lt_min hr_pos (by positivity : 0 < R_x / C_inv))]
    with Y hYinv hYnorm hYball
  have hYr : Y ∈ Metric.ball (0 : Fin 2 → ℝ) r_inv :=
    Metric.ball_subset_ball (min_le_left _ _) hYball
  have hYu_norm : ‖Hinv_u Y‖ ≤ R_x := by
    have hYlt : ‖Y‖ < R_x / C_inv := by
      simpa [Metric.mem_ball, dist_zero_right] using
        Metric.ball_subset_ball (min_le_right _ _) hYball
    calc ‖Hinv_u Y‖ ≤ C_inv * ‖Y‖ := hnorm_u Y hYr
      _ ≤ C_inv * (R_x / C_inv) := mul_le_mul_of_nonneg_left hYlt.le hCinv_pos.le
      _ = R_x := by field_simp [hCinv_pos.ne']
  have heq : Hinv Y = Hinv_u Y :=
    eqOn_of_polyCoordMap_rightInv_small hΓ hlip (S := {Y}) (Hinv₁ := Hinv) (Hinv₂ := Hinv_u)
      (fun W hW ↦ by rw [Set.mem_singleton_iff.mp hW]; exact ⟨hYinv, hYnorm⟩)
      (fun W hW ↦ by rw [Set.mem_singleton_iff.mp hW]; exact ⟨hinv_u Y hYr, hYu_norm⟩) rfl
  have hrem_eq : reducedRemainder J Γ n m φ Θ Hinv Y = reducedRemainder J Γ n m φ Θ Hinv_u Y := by
    simp only [reducedRemainder_apply, reducedNonlinearity_apply, heq]
  rw [hrem_eq, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg Y) 4)]
  exact hval_u Y hYr

end Papers.arxiv_2504_00268
