module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2510_21889.ConditionallyLinearEquilibrium

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2510_21889.BackwardCIRApprox
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic Backward CIR Behavior in Conditionally Linear Systems

Formalization of Section 2.3.6 (`sec:Backward_CIR_Linear`, Theorem 2 `thm:obj_backward_CIR_linear`
Eq. (23), Remark `main.tex:488`) and Appendix H (`sec:Back_CIR_Linear_Thm_Proof`, Eqs. (45)–(49),
`main.tex:1058-1120`) under standard Lean axioms, building on
`ConditionallyLinearEquilibrium.lean` (Sections 1–3).
Includes the general convergent-filter discrete `Θ(1)` theorem, unconditional stationary-filter
equilibrium specializations (both nonzero mean jump and zero-forcing pure-dispersion regimes), and
the continuous-time exponential-decay Theorem 2 formulation with explicit Gaussian witness.

## Main declarations

* `Papers.arxiv_2510_21889.isTheta_const_one_iff`,
  `Papers.arxiv_2510_21889.isTheta_const_one_nat_iff`,
  `Papers.arxiv_2510_21889.dispersion_kl_bound`,
  `Papers.arxiv_2510_21889.dispersion_kl_lower_bound`,
  `Papers.arxiv_2510_21889.onlineSmoother1D_aciMetric_eq`: dispersion KL bounds and 1D online
  smoother signal–dispersion formula.
* `Papers.arxiv_2510_21889.cgnsApproxObjBackwardCirLen_isTheta_const_one`,
  `Papers.arxiv_2510_21889.equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta`,
  `Papers.arxiv_2510_21889.equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta_witness`,
  `Papers.arxiv_2510_21889.equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta`,
  `Papers.arxiv_2510_21889.equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta_witness`:
  discrete `Θ(1)` backward CIR length theorems and witnesses.
* `Papers.arxiv_2510_21889.approxObjBackwardCirLen_isTheta_const_one`,
  `Papers.arxiv_2510_21889.expDecayGaussianFamily`,
  `Papers.arxiv_2510_21889.expDecayGaussianFamily_isTheta`: continuous-time exponential-decay
  `Θ(1)` backward CIR theorem and witness.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Section 2.3.6, Theorem 2, Eq. (23), and Remark (`main.tex:488`).
  - Appendix H (`\label{sec:Back_CIR_Linear_Thm_Proof}`, Eqs. (45)–(49), `main.tex:1058-1120`).

## Formalization Notes

None in this module (Theorem 2 is unaffected by the `main.tex:1066` smoother-variance typo
documented in `ErrataBackward.lean`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

namespace Papers.arxiv_2510_21889

/-! ### Update Operator, Dispersion Bounds, and `Θ(1)` Characterization -/

section Asymptotics

private lemma mat1_eq {A B : Matrix (Fin 1) (Fin 1) ℝ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h
private lemma mat1_mul_apply (A B : Matrix (Fin 1) (Fin 1) ℝ) : (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one]
private lemma mat1_of (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = a := rfl
private lemma mat1_inv (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  by_cases ha : a = 0
  · subst ha; simp [show (!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 0 from mat1_eq rfl]
  · exact Matrix.inv_eq_right_inv (mat1_eq (by rw [mat1_mul_apply]; exact mul_inv_cancel₀ ha))
private lemma mat1_posDef {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : 0 < M 0 0) : M.PosDef :=
  ⟨by ext a b; fin_cases a; fin_cases b; rfl, fun v hv ↦ by
    have hs : v.support = {0} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨Finsupp.support_nonempty_iff.mpr hv, fun i _ ↦ Subsingleton.elim i 0⟩
    simp only [Finsupp.sum, hs, Finset.sum_singleton, star_trivial]
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun a ↦ by fin_cases a; exact h0)
    nlinarith [sq_pos_of_ne_zero hv0]⟩

private lemma isTheta_const_one_iff_of_nonneg {α : Type*} [Preorder α] [IsDirectedOrder α]
    [Nonempty α] {f : α → ℝ} (hf : ∀ᶠ a in atTop, 0 ≤ f a) : (f =Θ[atTop] fun _ : α ↦ (1 : ℝ)) ↔
      ∃ A₁ A₂ a₀, 0 < A₁ ∧ ∀ a ≥ a₀, A₁ ≤ f a ∧ f a ≤ A₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨A₁, A₂, a₀, hA₁, hb⟩ ↦ ⟨Asymptotics.isBigO_iff.mpr ⟨A₂,
    eventually_atTop.mpr ⟨a₀, fun a ha ↦ by simpa [abs_of_nonneg (hA₁.le.trans (hb a ha).1)] using
      (hb a ha).2⟩⟩, Asymptotics.isBigO_iff.mpr ⟨A₁⁻¹, eventually_atTop.mpr ⟨a₀, fun a ha ↦ by
      simpa [abs_of_nonneg (hA₁.le.trans (hb a ha).1)] using
        (one_le_inv_mul₀ hA₁).mpr (hb a ha).1⟩⟩⟩⟩
  obtain ⟨c₂, hc₂⟩ := h.1.bound; obtain ⟨c₁, hc₁⟩ := h.2.bound
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hc₂.and (hc₁.and hf)); have hm1 := (hm m le_rfl).2
  simp only [Real.norm_eq_abs, abs_one, abs_of_nonneg hm1.2] at hm1
  have hc₁_pos : 0 < c₁ := by by_contra hle; nlinarith [hm1.1, hm1.2]
  exact ⟨c₁⁻¹, c₂, m, inv_pos.mpr hc₁_pos, fun a ha ↦ by
    obtain ⟨hhi, hlo, hnn⟩ := hm a ha; simp only [Real.norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg hnn] at hlo hhi; exact ⟨(inv_le_iff_one_le_mul₀' hc₁_pos).mpr hlo, hhi⟩⟩

/-- `Θ(1)` characterization for eventually nonnegative functions on `ℝ`. -/
theorem isTheta_const_one_iff {f : ℝ → ℝ} (hf : ∀ᶠ T in atTop, 0 ≤ f T) :
    (f =Θ[atTop] fun _ : ℝ ↦ (1 : ℝ)) ↔ ∃ A₁ A₂ T₀, 0 < A₁ ∧ ∀ T ≥ T₀, A₁ ≤ f T ∧ f T ≤ A₂ :=
  isTheta_const_one_iff_of_nonneg hf
/-- Discrete `Θ(1)` characterization for eventually nonnegative sequences `ℕ → ℝ`. -/
theorem isTheta_const_one_nat_iff {f : ℕ → ℝ} (hf : ∀ᶠ N in atTop, 0 ≤ f N) :
    (f =Θ[atTop] fun _ : ℕ ↦ (1 : ℝ)) ↔ ∃ A₁ A₂ N₀, 0 < A₁ ∧ ∀ N ≥ N₀, A₁ ≤ f N ∧ f N ≤ A₂ :=
  isTheta_const_one_iff_of_nonneg hf

/-- Continuous exponential integral identity for $\int_0^T e^{r(t - T)} \, dt$. -/
theorem intervalIntegral_exp_mul_sub {r : ℝ} (hr : 0 < r) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (r * (t - T)) = (1 - Real.exp (-T * r)) / r := by
  rw [show (fun t : ℝ ↦ Real.exp (r * (t - T))) = fun t ↦ Real.exp (-(r * T)) * Real.exp (r * t)
      from funext fun t ↦ by rw [← Real.exp_add]; congr 1; ring,
    intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul hr.ne', mul_div_assoc', mul_sub,
    ← Real.exp_add, mul_zero, Real.exp_zero, mul_one]; simp [mul_comm]
private lemma intervalIntegral_exp_mul_sub_mem_Icc {r T : ℝ} (hr : 0 < r)
    (hT : Real.log 2 / r ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (r * (t - T)) ∈ Icc (1 / (2 * r)) (1 / r) := by
  rw [intervalIntegral_exp_mul_sub hr T]
  have hexp : Real.exp (-T * r) ≤ 1 / 2 := by
    rw [show -T * r = -(T * r) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos
      (Real.exp_log two_pos ▸ Real.exp_le_exp.mpr ((div_le_iff₀ hr).mp hT))
  exact ⟨(div_le_div_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - Real.exp (-T * r))
      hr.le).trans_eq' (by ring),
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-T * r)]) hr.le⟩
/-- Continuous-time exponential decay integrals `∫ t in 0..T, exp (r * (t - T))` are `Θ(1)` as
`T → atTop` for `0 < r`. -/
theorem intervalIntegral_exp_mul_sub_isTheta {r : ℝ} (hr : 0 < r) :
    (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (r * (t - T))) =Θ[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
  (isTheta_const_one_iff (eventually_atTop.mpr ⟨0, fun _ hT ↦ intervalIntegral.integral_nonneg hT
    fun _ _ ↦ (Real.exp_pos _).le⟩)).mpr ⟨1 / (2 * r), 1 / r, Real.log 2 / r, by positivity,
    fun T hT ↦ intervalIntegral_exp_mul_sub_mem_Icc hr hT⟩

private lemma nonneg_of_hasDeriv_Icc_one {g g' : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1)
    (hg1 : g 1 = 0) (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hn : ∀ x ∈ Ioo a 1, g' x ≤ 0) : 0 ≤ g a :=
  hg1 ▸ antitoneOn_of_deriv_nonpos (convex_Icc a 1)
    (fun x hx ↦ (hd x (ha0.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (ha0.trans
      (by rw [interior_Icc] at hx; exact hx.1))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x (ha0.trans hx.1)).deriv]; exact hn x hx)
    ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha

/-- Scalar Gaussian dispersion KL bound: for $1/2 \le Q$, $0 \le Q - 1 - \log Q \le (Q - 1)^2$. -/
theorem dispersion_kl_bound {Q : ℝ} (hQ : 1 / 2 ≤ Q) :
    0 ≤ Q - 1 - Real.log Q ∧ Q - 1 - Real.log Q ≤ (Q - 1) ^ 2 := by
  refine ⟨by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Q)], ?_⟩
  rcases le_or_gt Q 1 with hQ1 | hQ1
  · have hgnn : 0 ≤ (Q - 1) ^ 2 - (Q - 1 - Real.log Q) := nonneg_of_hasDeriv_Icc_one
      (g := fun x ↦ (x - 1) ^ 2 - (x - 1 - Real.log x)) (by linarith) hQ1 (by simp)
      (fun x hx ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
          simpa using ((hasDerivAt_id x).sub_const 1).fun_pow 2
        simpa [show 2 * (x - 1) - (1 - x⁻¹) = (2 * x - 1) * (x - 1) / x by field_simp [hx.ne']]
          using h1.fun_sub (((hasDerivAt_id x).sub_const 1).fun_sub (Real.hasDerivAt_log hx.ne')))
      fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by linarith [hx.1]) (by linarith [hx.2])) (by linarith [hx.1]); linarith
  · have hinv := Real.log_inv Q ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < Q))
    have hq : Q - 1 + (Q⁻¹ - 1) = (Q - 1) ^ 2 / Q := by field_simp [show Q ≠ 0 by linarith]; ring
    linarith [div_le_self (sq_nonneg (Q - 1)) hQ1.le]

/-- Scalar Gaussian dispersion KL lower bound: for $0 < Q \le 1$,
$(Q - 1)^2 / 2 \le Q - 1 - \log Q$. -/
theorem dispersion_kl_lower_bound {Q : ℝ} (hQ_pos : 0 < Q) (hQ_le : Q ≤ 1) :
    (Q - 1) ^ 2 / 2 ≤ Q - 1 - Real.log Q := by
  have hgnn : 0 ≤ Q - 1 - Real.log Q - (Q - 1) ^ 2 / 2 := nonneg_of_hasDeriv_Icc_one
    (g := fun x ↦ x - 1 - Real.log x - (x - 1) ^ 2 / 2) hQ_pos hQ_le (by simp)
    (fun x hx ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / 2) (x - 1) x := by
        simpa using (((hasDerivAt_id x).sub_const 1).fun_pow 2).div_const 2
      simpa [show 1 - x⁻¹ - (x - 1) = -(x - 1) ^ 2 / x by field_simp [hx.ne']; ring] using
        (((hasDerivAt_id x).sub_const 1).fun_sub (Real.hasDerivAt_log hx.ne')).fun_sub h1)
    fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (hQ_pos.trans hx.1).le; linarith

/-- Scalar product expansion of `orderedMatProd E a b 0 0` for `1 × 1` matrices. -/
theorem orderedMatProd_fin_one (E : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (a b : ℕ) :
    orderedMatProd E a b 0 0 = ∏ i ∈ Finset.Ico a b, E i 0 0 := by
  induction d : b - a generalizing a b with
  | zero => rw [orderedMatProd_eq_one (by omega), Finset.Ico_eq_empty_of_le (by omega),
      Finset.prod_empty, Matrix.one_apply_eq]
  | succ k ih =>
    rw [orderedMatProd_succ_left (by omega), mat1_mul_apply, ih (a + 1) b (by omega),
      show Finset.Ico a b = insert a (Finset.Ico (a + 1) b) from by ext m; simp; omega,
      Finset.prod_insert (by simp)]

/-- Scalar product expansion of `onlineUpdateMatrix E j n 0 0` for `1 × 1` matrices. -/
theorem onlineUpdateMatrix_fin_one (E : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (j n : ℕ) :
    onlineUpdateMatrix E j n 0 0 = ∏ i ∈ Finset.Ico j (n - 1), E i 0 0 :=
  orderedMatProd_fin_one E j (n - 1)

/-- Geometric bounds for `(D^{j, n-2})^2` when `0 ≤ 1 - r_hi * dt ≤ E i 0 0 ≤ 1 - r_lo * dt`. -/
theorem onlineUpdateMatrix_sq_bounds (E : ℕ → Matrix (Fin 1) (Fin 1) ℝ) {r_lo r_hi dt : ℝ}
    {j n : ℕ} (hlo_nn : 0 ≤ 1 - r_hi * dt)
    (hE : ∀ i ∈ Finset.Ico j (n - 1), 1 - r_hi * dt ≤ E i 0 0 ∧ E i 0 0 ≤ 1 - r_lo * dt) :
    ((1 - r_hi * dt) ^ 2) ^ (n - 1 - j) ≤ (onlineUpdateMatrix E j n 0 0) ^ 2 ∧
      (onlineUpdateMatrix E j n 0 0) ^ 2 ≤ ((1 - r_lo * dt) ^ 2) ^ (n - 1 - j) := by
  rw [onlineUpdateMatrix_fin_one]; set S := Finset.Ico j (n - 1)
  have hnn : ∀ i ∈ S, 0 ≤ E i 0 0 := fun i hi ↦ hlo_nn.trans (hE i hi).1
  refine ⟨?_, ?_⟩ <;> rw [← pow_mul, mul_comm 2, pow_mul]
  · exact pow_le_pow_left₀ (pow_nonneg hlo_nn _) ((Nat.card_Ico j (n - 1) ▸ Finset.prod_const
      (1 - r_hi * dt) (s := S)) ▸
      Finset.prod_le_prod₀ (fun _ _ ↦ hlo_nn) fun i hi ↦ (hE i hi).1) 2
  · exact pow_le_pow_left₀ (Finset.prod_nonneg hnn) ((Nat.card_Ico j (n - 1) ▸ Finset.prod_const
      (1 - r_lo * dt) (s := S)) ▸ Finset.prod_le_prod₀ hnn fun i hi ↦ (hE i hi).2) 2

private lemma geom_sum_range_eq {ρ : ℝ} (hρ : ρ ≠ 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ρ ^ k = (1 - ρ ^ N) / (1 - ρ) := by
  rw [geom_sum_eq hρ N]; field_simp [sub_ne_zero.mpr hρ, sub_ne_zero.mpr hρ.symm]; ring

/-- Exact 1D Gaussian KL signal–dispersion formula for the online smoother one-step update. -/
theorem onlineSmoother1D_aciMetric_eq {c : ℕ → CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1)}
    {μf : ℕ → Fin 1 → ℝ} {Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {x : ℕ → Fin 1 → ℝ} {dt : ℝ}
    {μs : ℕ → ℕ → Fin 1 → ℝ} {Rs : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    (hstats : IsOnlineSmootherStats (Fin 1) (Fin 1) (Fin 1) (Fin 1) c μf Rf x dt μs Rs)
    {j N : ℕ} (hN : 2 ≤ N) (hj : j ≤ N - 1)
    (hRsN : 0 < Rs j N 0 0) (hRsP : 0 < Rs j (N - 1) 0 0) :
    let E := fun i ↦ cgnsE (c i) (Rf i) dt; let D := onlineUpdateMatrix E j N 0 0
    let Q := 1 + (Rs (N - 1) N 0 0 - Rf (N - 1) 0 0) * D ^ 2 / Rs j (N - 1) 0 0
    aciMetric (gaussianPosterior (μs j N) (Rs j N))
        (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1))) =
      2⁻¹ * ((μs (N - 1) N 0 - μf (N - 1) 0) ^ 2 * D ^ 2 / Rs j (N - 1) 0 0) +
        2⁻¹ * (Q - 1 - Real.log Q) := by
  intro E D Q
  have hμ : μs j N = μs j (N - 1) + onlineUpdateMatrix E j N *ᵥ (μs (N - 1) N - μf (N - 1)) :=
    (eq_or_lt_of_le hj).elim (fun h ↦ by simp [h, onlineUpdateMatrix_self, hstats.right_mean])
      fun h ↦ hstats.rec_mean j N hN (by omega)
  have hR : Rs j N = Rs j (N - 1) +
      onlineUpdateMatrix E j N * (Rs (N - 1) N - Rf (N - 1)) * (onlineUpdateMatrix E j N)ᵀ :=
    (eq_or_lt_of_le hj).elim (fun h ↦ by simp [h, onlineUpdateMatrix_self, hstats.right_cov])
      fun h ↦ hstats.rec_cov j N hN (by omega)
  have hinv : (Rs j (N - 1))⁻¹ = !![(Rs j (N - 1) 0 0)⁻¹] :=
    (show Rs j (N - 1) = !![Rs j (N - 1) 0 0] from mat1_eq rfl) ▸ mat1_inv _
  rw [aciMetric_onlineSmoother_oneStep_eq (mat1_posDef hRsN) (mat1_posDef hRsP) hμ hR,
    (show (μs (N - 1) N - μf (N - 1)) ⬝ᵥ ((onlineUpdateMatrix E j N)ᵀ * (Rs j (N - 1))⁻¹ *
        onlineUpdateMatrix E j N) *ᵥ (μs (N - 1) N - μf (N - 1)) =
      (μs (N - 1) N 0 - μf (N - 1) 0) ^ 2 * D ^ 2 / Rs j (N - 1) 0 0 by
      rw [hinv]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.transpose_apply,
        mat1_mul_apply, mat1_of, Pi.sub_apply, div_eq_mul_inv]; dsimp only [D]; ring),
    (show covRatioMatrix (Rs j (N - 1)) (onlineUpdateMatrix E j N) (Rs (N - 1) N) (Rf (N - 1)) =
      !![Q] by rw [covRatioMatrix_eq_one_add (mat1_posDef hRsP), hinv]; exact mat1_eq (by
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.transpose_apply, mat1_mul_apply, mat1_of]; dsimp only [D, Q]; ring))]
  simp [Matrix.trace]

private lemma tendsto_const_mul_id_mul_exp_neg {a r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ a * x * Real.exp (-r * x)) atTop (𝓝 0) :=
  (show Tendsto (fun x : ℝ ↦ (a / r) * ((r * x) * Real.exp (-(r * x)))) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.mul ((by simpa using
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 :
        Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0)).comp
      ((tendsto_const_mul_atTop_of_pos hr).mpr tendsto_id))).congr
    fun x ↦ by field_simp [hr.ne']

private lemma tendsto_nat_add_one_mul_pow_sub_zero {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (k : ℕ) : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ρ ^ (N - k)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hρ_nn with rfl | hρ_pos
  · exact tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨k + 1, fun N hN ↦ by simp [zero_pow (by omega : N - k ≠ 0)]⟩)
  · have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ n) atTop (𝓝 0) :=
      ((tendsto_const_mul_id_mul_exp_neg (a := 1) (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt))).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ by
        rw [Function.comp_apply, one_mul, show -(-Real.log ρ) * n = (n : ℝ) * Real.log ρ by ring,
          Real.exp_nat_mul, Real.exp_log hρ_pos]
    have h2 := (h1.add ((tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt))).comp (tendsto_sub_atTop_nat k)
    rw [mul_zero, add_zero] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨k, fun N hN ↦ ?_⟩)
    simp only [Function.comp_def]; rw [← add_mul, show ((N - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) =
      (N : ℝ) + 1 by exact_mod_cast (by omega)]

private lemma mkOnlineSmoother_self_eq_pred {k l w₁ w₂ : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂] (c : ℕ → CGNSCoeffs k l w₁ w₂)
    (μf : ℕ → l → ℝ) (Rf : ℕ → Matrix l l ℝ) (x : ℕ → k → ℝ) (dt : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    mkOnlineSmootherMean c μf Rf x dt N N = mkOnlineSmootherMean c μf Rf x dt N (N - 1) ∧
    mkOnlineSmootherCov c Rf dt N N = mkOnlineSmootherCov c Rf dt N (N - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N - 1 ≠ 0)
  have hstats := mkOnlineSmoother_isOnlineSmootherStats c μf Rf x dt
  rw [hstats.right_mean N, hstats.right_cov N, hm]; refine ⟨?_, ?_⟩ <;> (first
    | change μf N = if N = m + 1 then _ else if N = m then _ else if N < m then _ else μf N
    | change Rf N = if N = m + 1 then _ else if N = m then _ else if N < m then _ else Rf N) <;>
    split_ifs <;> first | rfl | omega

private lemma discrete_cirLen_isTheta_of_decay_family {P_T : ℕ → ℕ → ℝ}
    {dt c_lo c_hi M₂ ρ : ℝ} (J₀ N₁ : ℕ) (hdt_pos : 0 < dt) (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    (hM₂ : 0 < M₂) (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hPT_nn : ∀ N j, 0 ≤ P_T N j)
    (hb : ∀ N ≥ N₁, P_T N N = 0 ∧ (∀ j ≤ N - 1, P_T N j ≤ c_hi) ∧
      (∀ j, J₀ ≤ j → j ≤ N - 1 → P_T N j ≤ c_hi * ρ ^ (N - 1 - j)) ∧
      P_T N 0 ≤ c_hi * M₂ * ρ ^ (N - 1 - J₀) ∧ c_lo ≤ P_T N (N - 1)) :
    (∃ A₁ A₂ N₀, 0 < A₁ ∧ ∀ N ≥ N₀, A₁ ≤ cgnsApproxObjBackwardCirLen (P_T N) dt N ∧
      cgnsApproxObjBackwardCirLen (P_T N) dt N ≤ A₂) ∧
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  set thr := min (c_lo / (2 * c_hi * M₂)) (1 / (c_hi * M₂))
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_nat_add_one_mul_pow_sub_zero hρ_nn hρ_lt (1 + J₀))) thr (by positivity))
  set N₀ := max (max (J₀ + 2) N₁) N₄; set A₁ := (dt * (c_lo / 2)) / (c_hi + c_lo / 2)
  set A₂ := (dt * ((J₀ : ℝ) * c_hi + c_hi / (1 - ρ) + 1)) / (c_lo / 2)
  have hA₁ : 0 < A₁ := by dsimp only [A₁]; positivity
  have hbounds : ∀ N ≥ N₀, A₁ ≤ cgnsApproxObjBackwardCirLen (P_T N) dt N ∧
      cgnsApproxObjBackwardCirLen (P_T N) dt N ≤ A₂ := fun N hN ↦ by
    have hN_ge : J₀ + 2 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have h4 := hN₄ N ((le_max_right _ _).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← Nat.sub_sub N 1 J₀] at h4
    have hpow : ρ ^ (N - 1 - J₀) ≤ thr := (le_mul_of_one_le_left (pow_nonneg hρ_nn _)
      (le_add_of_nonneg_left (Nat.cast_nonneg N))).trans h4.le
    obtain ⟨hPTN, hhead, htail, hPT0, hlast⟩ := hb N ((le_max_right _ _).trans
      ((le_max_left _ _).trans hN))
    have hPT0_1 : P_T N 0 ≤ c_lo / 2 := (hPT0.trans (mul_le_mul_of_nonneg_left (hpow.trans
      (min_le_left _ _)) (by positivity))).trans_eq (by field_simp [hc_hi.ne', hM₂.ne'])
    have hPT0_2 : ((N : ℝ) + 1) * P_T N 0 ≤ 1 :=
      ((mul_le_mul_of_nonneg_left hPT0 (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left (h4.le.trans (min_le_right _ _))
          (by positivity : 0 ≤ c_hi * M₂)).trans_eq (by field_simp [hc_hi.ne', hM₂.ne']))
    have hlast' : c_lo / 2 ≤ |P_T N (N - 1) - P_T N 0| :=
      (by linarith : c_lo / 2 ≤ P_T N (N - 1) - P_T N 0).trans (le_abs_self _)
    have hmem : N - 1 ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hLinf_lo : c_lo / 2 ≤ gridLInfNorm 0 N (fun j ↦ P_T N j - P_T N 0) :=
      hlast'.trans (abs_le_gridLInfNorm (g := fun j ↦ P_T N j - P_T N 0) hmem)
    have hLinf_hi : gridLInfNorm 0 N (fun j ↦ P_T N j - P_T N 0) ≤ c_hi + c_lo / 2 := by
      rw [show gridLInfNorm 0 N (fun j ↦ P_T N j - P_T N 0) = (Finset.Icc 0 N).sup'
        (Finset.nonempty_Icc.mpr (Nat.zero_le N)) _ from dite_eq_left (Nat.zero_le N)]
      refine Finset.sup'_le _ _ fun j hj ↦ abs_sub_le_iff.mpr ?_
      have hPj : P_T N j ≤ c_hi := (eq_or_lt_of_le (Finset.mem_Icc.mp hj).2).elim
        (fun h ↦ by rw [h, hPTN]; exact hc_hi.le) fun h ↦ hhead j (by omega)
      have := hPT_nn N 0; have := hPT_nn N j; constructor <;> linarith
    have hL1_lo : dt * (c_lo / 2) ≤ gridL1Norm dt 0 N (fun j ↦ P_T N j - P_T N 0) :=
      mul_le_mul_of_nonneg_left (hlast'.trans (Finset.single_le_sum
        (f := fun j ↦ |P_T N j - P_T N 0|) (fun _ _ ↦ abs_nonneg _) hmem)) hdt_pos.le
    have hL1_hi : gridL1Norm dt 0 N (fun j ↦ P_T N j - P_T N 0) ≤
        dt * ((J₀ : ℝ) * c_hi + c_hi / (1 - ρ) + 1) := by
      have h1 : ∑ j ∈ Finset.Ico 0 N, |P_T N j - P_T N 0| ≤
          ∑ j ∈ Finset.Ico 0 N, (P_T N j + P_T N 0) := Finset.sum_le_sum fun j _ ↦
        abs_sub_le_iff.mpr (by have := hPT_nn N 0; have := hPT_nn N j; constructor <;> linarith)
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul,
        ← Finset.sum_Ico_consecutive (P_T N) (Nat.zero_le J₀) (by omega : J₀ ≤ N)] at h1
      have hhd : ∑ j ∈ Finset.Ico 0 J₀, P_T N j ≤ (J₀ : ℝ) * c_hi := (Finset.sum_le_sum fun j hj ↦
        hhead j (by have := (Finset.mem_Ico.mp hj).2; omega)).trans_eq (by simp [nsmul_eq_mul])
      have hrev : ∑ j ∈ Finset.Ico J₀ N, ρ ^ (N - 1 - j) =
          ∑ k ∈ Finset.range (N - J₀), ρ ^ k := by
        rw [Finset.sum_Ico_eq_sum_range]; simp_rw [show ∀ k, N - 1 - (J₀ + k) =
          (N - J₀) - 1 - k from fun k ↦ by omega]; exact Finset.sum_range_reflect _ _
      have htl : ∑ j ∈ Finset.Ico J₀ N, P_T N j ≤ c_hi / (1 - ρ) :=
        ((Finset.sum_le_sum fun j hj ↦ htail j (Finset.mem_Ico.mp hj).1
          (by have := (Finset.mem_Ico.mp hj).2; omega)).trans_eq (by rw [← Finset.mul_sum, hrev])
          |>.trans (mul_le_mul_of_nonneg_left ((geom_sum_range_eq hρ_lt.ne _).symm ▸
            div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ_nn _))
              (sub_pos.mpr hρ_lt).le) hc_hi.le)).trans_eq (mul_one_div _ _)
      have hgrid : gridL1Norm dt 0 N (fun j ↦ P_T N j - P_T N 0) =
          dt * (P_T N 0 + ∑ j ∈ Finset.Ico 0 N, |P_T N j - P_T N 0|) := by
        rw [show gridL1Norm dt 0 N (fun j ↦ P_T N j - P_T N 0) = dt * ∑ j ∈ Finset.Icc 0 N,
            |P_T N j - P_T N 0| from rfl, show Finset.Icc 0 N = insert N (Finset.Ico 0 N)
            from by ext j; simp; omega, Finset.sum_insert (by simp), hPTN, zero_sub,
          abs_neg, abs_of_nonneg (hPT_nn N 0)]
      exact hgrid.symm ▸ mul_le_mul_of_nonneg_left (by linarith) hdt_pos.le
    exact ⟨div_le_div₀ (gridL1Norm_nonneg hdt_pos.le 0 N _) hL1_lo
        ((half_pos hc_lo).trans_le hLinf_lo) hLinf_hi,
      div_le_div₀ (by positivity) hL1_hi (half_pos hc_lo) hLinf_lo⟩
  exact ⟨⟨A₁, A₂, N₀, hA₁, hbounds⟩, (isTheta_const_one_nat_iff (eventually_atTop.mpr
    ⟨0, fun N _ ↦ (cgnsApproxObjBackwardCirLen_mem_Icc hdt_pos.le N).1⟩)).mpr
      ⟨A₁, A₂, N₀, hA₁, hbounds⟩⟩

/-- Discrete `Θ(1)` backward CIR length theorem for the 1D conditionally linear online smoother
sequence under filter equilibrium convergence and small `dt`. -/
theorem cgnsApproxObjBackwardCirLen_isTheta_const_one {lamX lamY sigX sigY dt r_min r_max Δμ : ℝ}
    (fx fy : ℕ → ℝ) (x : ℕ → Fin 1 → ℝ) (μf : ℕ → Fin 1 → ℝ)
    (Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (hlamX : lamX ≠ 0) (hsigX : 0 < sigX)
    (hsigY : 0 < sigY) (hr_min : 0 < r_min) (hdt_pos : 0 < dt)
    (hdt_decay : 2 * eqSmootherDecayRate lamX lamY sigX sigY * dt < 1)
    (hdt_disp : 2 * (lamX / sigX) ^ 2 * (eqFilterVar lamX lamY sigX sigY) ^ 2 * dt < r_min)
    (hRf_lim : Tendsto (fun n ↦ Rf n 0 0) atTop (𝓝 (eqFilterVar lamX lamY sigX sigY)))
    (hμ_lim : Tendsto (fun n ↦ mkOnlineSmootherMean (fun k ↦
      reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)) μf Rf x dt (n - 1) n 0 -
      μf (n - 1) 0) atTop (𝓝 Δμ)) (hΔμ : Δμ ≠ 0)
    (hRs_bounds : ∀ j n, j ≤ n →
      r_min ≤ mkOnlineSmootherCov (fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k))
        Rf dt j n 0 0 ∧
      mkOnlineSmootherCov (fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k))
        Rf dt j n 0 0 ≤ r_max) :
    let c := fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)
    let μs := mkOnlineSmootherMean c μf Rf x dt; let Rs := mkOnlineSmootherCov c Rf dt
    let P_T : ℕ → ℕ → ℝ := fun N j ↦
      aciMetric (gaussianPosterior (μs j N) (Rs j N))
        (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1)))
    (∃ A₁ A₂ N₀, 0 < A₁ ∧ ∀ N ≥ N₀, A₁ ≤ cgnsApproxObjBackwardCirLen (P_T N) dt N ∧
      cgnsApproxObjBackwardCirLen (P_T N) dt N ≤ A₂) ∧
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro c μs Rs P_T; set Rf_inf := eqFilterVar lamX lamY sigX sigY
  set Gy_inf := eqSmootherDecayRate lamX lamY sigX sigY
  have hstats := mkOnlineSmoother_isOnlineSmootherStats c μf Rf x dt
  have hRf_pos : ∀ n, r_min ≤ Rf n 0 0 := fun n ↦
    congrFun (congrFun (hstats.right_cov n) 0) 0 ▸ (hRs_bounds n n le_rfl).1
  have hGy_pos := eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY
  have hRf_inf_pos : 0 < Rf_inf := eqFilterVar_pos hlamX hsigX hsigY
  have hE_lim : Tendsto (fun i ↦ lamY + sigY ^ 2 / Rf i 0 0) atTop (𝓝 Gy_inf) :=
    (show lamY + sigY ^ 2 / Rf_inf = Gy_inf from
      (eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY).symm) ▸
      tendsto_const_nhds.add (tendsto_const_nhds.div hRf_lim hRf_inf_pos.ne')
  have hdiff_lim : Tendsto (fun n ↦ Rs (n - 1) n 0 0 - Rf (n - 1) 0 0) atTop
      (𝓝 (-((lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt))) := by
    let g : ℝ × ℝ → ℝ := fun p ↦ ((1 - dt * (lamY + sigY ^ 2 / p.1)) ^ 2 - 1) * p.2 +
      (sigY ^ 2 * dt + dt ^ 2 * ((lamY * p.1 + sigY ^ 2) *
        (lamY - lamX ^ 2 * p.1 / sigX ^ 2))) + (p.2 - p.1)
    have hg_lim : Tendsto (fun n ↦ g (Rf (n - 1) 0 0, Rf n 0 0)) atTop (𝓝 (g (Rf_inf, Rf_inf))) :=
      (show ContinuousAt g (Rf_inf, Rf_inf) by
        dsimp only [g]; fun_prop (disch := exact hRf_inf_pos.ne')).tendsto.comp
        (by rw [nhds_prod_eq]; exact (hRf_lim.comp (tendsto_sub_atTop_nat 1)).prodMk hRf_lim)
    have hg_val : g (Rf_inf, Rf_inf) = -((lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt) := by
      have hric := eqFilterVar_riccati (lamY := lamY) hlamX hsigX hsigY
      field_simp [hsigX.ne'] at hric; dsimp only [g]; field_simp [hRf_inf_pos.ne', hsigX.ne']
      linear_combination (dt ^ 2 * (lamY * Rf_inf + sigY ^ 2) - dt * Rf_inf) * hric
    rw [hg_val] at hg_lim; refine hg_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hres := onlineCovResidual_reducedModelCoeffs_apply lamX lamY sigX sigY
      (fx (n - 1)) (fy (n - 1)) (hr_min.trans_le (hRf_pos (n - 1))).ne' dt
    dsimp only [Rs]; rw [hstats.one_step_cov n hn,
      show Rf (n - 1) = !![Rf (n - 1) 0 0] from mat1_eq rfl,
      show Rf n = !![Rf n 0 0] from mat1_eq rfl]
    dsimp only [c]; rw [cgnsE_reducedModelCoeffs]
    simp only [Matrix.add_apply, Matrix.transpose_apply, mat1_mul_apply, mat1_of, hres, g]; ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hE_lim) _ (half_pos hGy_pos))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp hμ_lim) _ (half_pos (abs_pos.mpr hΔμ)))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hdiff_lim) _
    (by linarith [hdt_disp] : 0 < r_min / 2 - (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt))
  set J₀ := max N₁ (max N₂ (max N₃ 2)); set E := fun i ↦ cgnsE (c i) (Rf i) dt
  have hE_tail : ∀ i ≥ J₀, 1 - ((3 / 2 : ℝ) * Gy_inf) * dt ≤ E i 0 0 ∧
      E i 0 0 ≤ 1 - (Gy_inf / 2) * dt := fun i hi ↦ by
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN₁ i ((le_max_left _ _).trans hi))
    have hEi : E i 0 0 = 1 - dt * (lamY + sigY ^ 2 / Rf i 0 0) := by
      dsimp only [E, c]; rw [show Rf i = !![Rf i 0 0] from mat1_eq rfl, cgnsE_reducedModelCoeffs]
      rfl
    rw [hEi]; constructor <;> nlinarith [hd.1, hd.2, hdt_pos]
  set ρ_hi := (1 - (Gy_inf / 2) * dt) ^ 2; have hρ_hi_nn : 0 ≤ ρ_hi := sq_nonneg _
  have hρ_hi_lt : ρ_hi < 1 := (sq_lt_one_iff_abs_lt_one _).mpr
    (abs_lt.mpr ⟨by linarith, by linarith [mul_pos (half_pos hGy_pos) hdt_pos]⟩)
  set M₀ : ℝ := ∏ i ∈ Finset.range J₀, max 1 |E i 0 0|
  have hM₀_ge : 1 ≤ M₀ := Finset.one_le_prod₀ (fun _ _ ↦ le_max_left 1 _)
  have hD_tail : ∀ N j, J₀ ≤ j → j ≤ N - 1 → (onlineUpdateMatrix E j N 0 0) ^ 2 ≤
      ρ_hi ^ (N - 1 - j) := fun N j hj _ ↦ (onlineUpdateMatrix_sq_bounds E (by linarith)
    fun i hi ↦ hE_tail i (hj.trans (Finset.mem_Ico.mp hi).1)).2
  have hD_head : ∀ N, J₀ ≤ N - 1 → ∀ j ≤ J₀, (onlineUpdateMatrix E j N 0 0) ^ 2 ≤
      M₀ ^ 2 * ρ_hi ^ (N - 1 - J₀) := fun N hJN j hj ↦ by
    rw [onlineUpdateMatrix_fin_one, ← Finset.prod_Ico_consecutive (fun i ↦ E i 0 0) hj hJN,
      ← onlineUpdateMatrix_fin_one, mul_pow]
    refine mul_le_mul (sq_le_sq.mpr ?_) (hD_tail N J₀ le_rfl hJN) (sq_nonneg _) (by positivity)
    rw [abs_of_pos (zero_lt_one.trans_le hM₀_ge), Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ le_max_right _ _).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ (fun _ h ↦ Finset.mem_range.mpr
        (Finset.mem_Ico.mp h).2) (fun _ _ ↦ zero_le_one.trans (le_max_left 1 _))
        fun _ _ _ ↦ le_max_left 1 _)
  have hr_max : 0 < r_max :=
    hr_min.trans_le ((hRs_bounds 0 0 le_rfl).1.trans (hRs_bounds 0 0 le_rfl).2)
  set c_lo := 2⁻¹ * (|Δμ| / 2) ^ 2 / r_max
  set c_hi := 2⁻¹ * ((3 / 2 : ℝ) * |Δμ|) ^ 2 / r_min + 2⁻¹ * (1 / 2 : ℝ) ^ 2
  have hpos : 0 < c_lo ∧ 0 < c_hi ∧ 0 < M₀ ^ 2 := ⟨by positivity, by positivity, by positivity⟩
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_hi_nn hρ_hi_lt).comp
      (tendsto_sub_atTop_nat (1 + J₀)))) (1 / M₀ ^ 2) (by positivity))
  refine discrete_cirLen_isTheta_of_decay_family J₀ (max (J₀ + 2) N₄) hdt_pos hpos.1 hpos.2.1
    hpos.2.2 hρ_hi_nn hρ_hi_lt (fun _ _ ↦ aciMetric_nonneg _ _) fun N hN ↦ ?_
  have hN_ge : 2 ≤ N ∧ J₀ ≤ N - 1 := by have := le_max_left (J₀ + 2) N₄; omega
  have hpow1 : ρ_hi ^ (N - 1 - J₀) ≤ 1 / M₀ ^ 2 := by
    have h4 := hN₄ N ((le_max_right (J₀ + 2) N₄).trans hN)
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ_hi_nn _),
      ← Nat.sub_sub N 1 J₀] at h4; exact h4.le
  have hD_le1 : ∀ j ≤ N - 1, (onlineUpdateMatrix E j N 0 0) ^ 2 ≤ 1 := fun j hj ↦
    (lt_or_ge j J₀).elim (fun h ↦ (hD_head N hN_ge.2 j h.le).trans ((mul_le_mul_of_nonneg_left
      hpow1 hpos.2.2.le).trans_eq (by field_simp [hpos.2.2.ne'])))
      fun h ↦ (hD_tail N j h hj).trans (pow_le_one₀ hρ_hi_nn hρ_hi_lt.le)
  have hΔR_le : |Rs (N - 1) N 0 0 - Rf (N - 1) 0 0| ≤ r_min / 2 := by
    have h := hN₃ N (by omega); rw [Real.dist_eq, abs_lt] at h
    exact abs_le.mpr ⟨by linarith [h.1],
      by linarith [h.2, show 0 ≤ (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt by positivity]⟩
  have hμ_step : |Δμ| / 2 ≤ |μs (N - 1) N 0 - μf (N - 1) 0| ∧
      |μs (N - 1) N 0 - μf (N - 1) 0| ≤ (3 / 2 : ℝ) * |Δμ| := by
    have h := hN₂ N (by omega); rw [Real.dist_eq] at h
    have h1 := (abs_sub_abs_le_abs_sub Δμ (μs (N - 1) N 0 - μf (N - 1) 0)).trans
      (abs_sub_comm _ _).le
    have h2 := abs_sub_abs_le_abs_sub (μs (N - 1) N 0 - μf (N - 1) 0) Δμ
    dsimp only [μs, c] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  have hPT_j : ∀ j ≤ N - 1, c_lo * (onlineUpdateMatrix E j N 0 0) ^ 2 ≤ P_T N j ∧
      P_T N j ≤ c_hi * (onlineUpdateMatrix E j N 0 0) ^ 2 := fun j hj ↦ by
    have hRsb := hRs_bounds j (N - 1) hj; have hRs_pos := hr_min.trans_le hRsb.1
    rw [show P_T N j = _ from onlineSmoother1D_aciMetric_eq hstats hN_ge.1 hj
      (hr_min.trans_le (hRs_bounds j N (by omega)).1) hRs_pos]
    set D := onlineUpdateMatrix E j N 0 0; set ΔR := Rs (N - 1) N 0 0 - Rf (N - 1) 0 0
    set μ_step := μs (N - 1) N 0 - μf (N - 1) 0; set Rs_prev := Rs j (N - 1) 0 0
    set Q := 1 + ΔR * D ^ 2 / Rs_prev; have hD2 : D ^ 2 ≤ 1 := hD_le1 j hj
    have hΔR_div : |ΔR| / Rs_prev ≤ 1 / 2 :=
      (div_le_div₀ (by positivity) hΔR_le hr_min hRsb.1).trans_eq (by field_simp [hr_min.ne'])
    have hQ1 : |Q - 1| ≤ 1 / 2 := by
      rw [show Q - 1 = ΔR * D ^ 2 / Rs_prev by ring, abs_div, abs_mul, abs_of_pos hRs_pos,
        abs_of_nonneg (sq_nonneg D)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (abs_nonneg _))
        hRs_pos.le).trans (by simpa [mul_one] using hΔR_div)
    have hdisp := dispersion_kl_bound (Q := Q) (by linarith [(abs_le.mp hQ1).1])
    have hQ_sq : (Q - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * D ^ 2 := by
      have hf : (ΔR / Rs_prev) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (by positivity) (by rwa [abs_div, abs_of_pos hRs_pos]) 2)
      rw [show Q - 1 = (ΔR / Rs_prev) * D ^ 2 by ring, mul_pow]
      exact mul_le_mul hf (by nlinarith [hD2, sq_nonneg D]) (sq_nonneg _) (by positivity)
    have hsig_hi : 2⁻¹ * (μ_step ^ 2 * D ^ 2 / Rs_prev) ≤
        2⁻¹ * ((3 / 2 : ℝ) * |Δμ|) ^ 2 / r_min * D ^ 2 := (mul_le_mul_of_nonneg_left (div_le_div₀
      (by positivity) (mul_le_mul_of_nonneg_right (sq_abs μ_step ▸ pow_le_pow_left₀ (abs_nonneg _)
        hμ_step.2 2) (sq_nonneg _)) hr_min hRsb.1) (by positivity)).trans_eq (by ring)
    have hsig_lo : c_lo * D ^ 2 ≤ 2⁻¹ * (μ_step ^ 2 * D ^ 2 / Rs_prev) :=
      (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (sq_abs μ_step ▸ pow_le_pow_left₀ (by positivity) hμ_step.1 2) (sq_nonneg _))
        hRs_pos hRsb.2) (by positivity)).trans_eq' (by dsimp only [c_lo]; ring)
    exact ⟨by linarith [hdisp.1], by dsimp only [c_hi]; linarith [hdisp.2, hsig_hi, hQ_sq]⟩
  have hself := mkOnlineSmoother_self_eq_pred c μf Rf x dt hN_ge.1
  exact ⟨by simp [P_T, μs, Rs, hself.1, hself.2],
    fun j hj ↦ (hPT_j j hj).2.trans (mul_le_of_le_one_right hpos.2.1.le (hD_le1 j hj)),
    fun j hj1 hj2 ↦ (hPT_j j hj2).2.trans
      (mul_le_mul_of_nonneg_left (hD_tail N j hj1 hj2) hpos.2.1.le),
    ((hPT_j 0 (Nat.zero_le _)).2.trans (mul_le_mul_of_nonneg_left
      (hD_head N hN_ge.2 0 (Nat.zero_le _)) hpos.2.1.le)).trans_eq (by ring),
    by simpa [onlineUpdateMatrix_self] using (hPT_j (N - 1) le_rfl).1⟩

/-- Unconditional discrete `Θ(1)` backward CIR length theorem at stationary filter equilibrium
covariance `Rf n = !![eqFilterVar]` with nonzero mean jump `Δμ ≠ 0` and no external smoother
covariance bound hypothesis. -/
theorem equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta {lamX lamY sigX sigY dt Δμ : ℝ}
    (fx fy : ℕ → ℝ) (x : ℕ → Fin 1 → ℝ) (μf : ℕ → Fin 1 → ℝ)
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) (hdt_pos : 0 < dt)
    (hdt_decay : 2 * eqSmootherDecayRate lamX lamY sigX sigY * dt < 1)
    (hdt_var : eqSmootherDecayRate lamX lamY sigX sigY ^ 2 *
      eqFilterVar lamX lamY sigX sigY * dt ≤ sigY ^ 2 / 2)
    (hdt_disp : 2 * (lamX / sigX) ^ 2 * (eqFilterVar lamX lamY sigX sigY) ^ 2 * dt <
      eqSmootherVar lamX lamY sigX sigY / 2)
    (hμ_lim : Tendsto (fun n ↦ mkOnlineSmootherMean (fun k ↦
      reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)) μf
      (fun _ ↦ !![eqFilterVar lamX lamY sigX sigY]) x dt (n - 1) n 0 -
      μf (n - 1) 0) atTop (𝓝 Δμ)) (hΔμ : Δμ ≠ 0) :
    let c := fun k ↦ reducedModelCoeffs lamX lamY sigX sigY (fx k) (fy k)
    let Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![eqFilterVar lamX lamY sigX sigY]
    let μs := mkOnlineSmootherMean c μf Rf x dt; let Rs := mkOnlineSmootherCov c Rf dt
    let P_T : ℕ → ℕ → ℝ := fun N j ↦ aciMetric
      (gaussianPosterior (μs j N) (Rs j N)) (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1)))
    (∃ A₁ A₂ N₀, 0 < A₁ ∧ ∀ N ≥ N₀, A₁ ≤ cgnsApproxObjBackwardCirLen (P_T N) dt N ∧
      cgnsApproxObjBackwardCirLen (P_T N) dt N ≤ A₂) ∧
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  cgnsApproxObjBackwardCirLen_isTheta_const_one fx fy x μf
    (fun _ ↦ !![eqFilterVar lamX lamY sigX sigY]) hlamX hsigX hsigY
    (half_pos (eqSmootherVar_pos hlamX hsigX hsigY)) hdt_pos hdt_decay hdt_disp
    tendsto_const_nhds hμ_lim hΔμ
    (mkOnlineSmootherCov_eqFilterVar_bounds fx fy hlamX hsigX hsigY hdt_pos hdt_decay hdt_var).2

/-- Unconditional zero-forcing pure-dispersion `Θ(1)` backward CIR length theorem at stationary
filter equilibrium `Rf = !![eqFilterVar]` with zero external sequence or limit hypotheses. -/
theorem equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta {lamX lamY sigX sigY dt : ℝ}
    (hlamX : lamX ≠ 0) (hsigX : 0 < sigX) (hsigY : 0 < sigY) (hdt_pos : 0 < dt)
    (hdt_decay : 2 * eqSmootherDecayRate lamX lamY sigX sigY * dt < 1)
    (hdt_var : eqSmootherDecayRate lamX lamY sigX sigY ^ 2 *
      eqFilterVar lamX lamY sigX sigY * dt ≤ sigY ^ 2 / 2)
    (hdt_disp : 2 * (lamX / sigX) ^ 2 * (eqFilterVar lamX lamY sigX sigY) ^ 2 * dt <
      eqSmootherVar lamX lamY sigX sigY / 2) :
    let c : ℕ → CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      fun _ ↦ reducedModelCoeffs lamX lamY sigX sigY 0 0
    let Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![eqFilterVar lamX lamY sigX sigY]
    let μs := mkOnlineSmootherMean c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt
    let Rs := mkOnlineSmootherCov c Rf dt
    let P_T : ℕ → ℕ → ℝ := fun N j ↦ aciMetric
      (gaussianPosterior (μs j N) (Rs j N)) (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1)))
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro c Rf μs Rs P_T; set Rf_inf := eqFilterVar lamX lamY sigX sigY
  set Gy_inf := eqSmootherDecayRate lamX lamY sigX sigY
  set r_min := eqSmootherVar lamX lamY sigX sigY / 2
  set q := 1 - dt * Gy_inf; set ρ := q ^ 4; set δR := (lamX / sigX) ^ 2 * Rf_inf ^ 2 * dt
  have hRf_pos := eqFilterVar_pos (lamY := lamY) hlamX hsigX hsigY
  have hGy_pos := eqSmootherDecayRate_pos (lamY := lamY) hlamX hsigX hsigY
  have hr_min_pos : 0 < r_min := half_pos (eqSmootherVar_pos hlamX hsigX hsigY)
  have hδR_pos : 0 < δR := (by positivity); have hq_pos : 0 < q := (by dsimp only [q]; linarith)
  have hq_lt1 : q < 1 := (by dsimp only [q]; linarith [mul_pos hdt_pos hGy_pos])
  have hρ_pos : 0 < ρ := pow_pos hq_pos 4
  have hρ_lt1 : ρ < 1 := pow_lt_one₀ hq_pos.le hq_lt1 (by norm_num)
  have hstats := mkOnlineSmoother_isOnlineSmootherStats c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt
  have hcov := (mkOnlineSmootherCov_eqFilterVar_bounds (fun _ ↦ 0) (fun _ ↦ 0)
    hlamX hsigX hsigY hdt_pos hdt_decay hdt_var).2
  have hμ0 : ∀ j n, mkOnlineSmootherMean c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt j n = 0 :=
    fun j n ↦ by
    have hres : ∀ m, onlineMeanResidual (c m) (Rf m) 0 0 0 dt = 0 := fun m ↦ by
      have hfx : (c m).fx = 0 := by ext i; fin_cases i; simp [c]
      have hfy : (c m).fy = 0 := by ext i; fin_cases i; simp [c]
      change 0 - cgnsE (c m) (Rf m) dt *ᵥ ((1 + dt • (c m).lambdaY) *ᵥ 0 + dt • (c m).fy) +
        cgnsF (c m) (Rf m) dt *ᵥ (0 - 0 - dt • ((c m).lambdaX *ᵥ 0 + (c m).fx)) = 0
      simp [hfx, hfy]
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      change (if j = n + 1 then (0 : Fin 1 → ℝ) else if j = n then cgnsE (c n) (Rf n) dt *ᵥ 0 +
        onlineMeanResidual (c n) (Rf n) 0 0 0 dt else if j < n then
        mkOnlineSmootherMean c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt j n +
          onlineUpdateMatrix (fun i ↦ cgnsE (c i) (Rf i) dt) j (n + 1) *ᵥ
            (cgnsE (c n) (Rf n) dt *ᵥ 0 + onlineMeanResidual (c n) (Rf n) 0 0 0 dt - 0)
        else 0) = 0; rw [hres n, ih j]; simp
  set E : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ cgnsE (c i) (Rf i) dt
  have hD_eq : ∀ j N, onlineUpdateMatrix E j N 0 0 = q ^ (N - 1 - j) := fun j N ↦ by
    rw [onlineUpdateMatrix_fin_one]; refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      ((Finset.prod_const q).trans (by rw [Nat.card_Ico]))
    dsimp only [E, c, Rf, q, Rf_inf, Gy_inf]
    rw [cgnsE_reducedModelCoeffs, ← eqSmootherDecayRate_eq_lamY_add hlamX hsigX hsigY]; rfl
  set c_lo := 4⁻¹ * (δR / Rf_inf) ^ 2; set c_hi := 2⁻¹ * (δR / r_min) ^ 2
  have hclo_pos : 0 < c_lo := by dsimp only [c_lo]; positivity
  have hchi_pos : 0 < c_hi := by dsimp only [c_hi]; positivity
  refine (discrete_cirLen_isTheta_of_decay_family 0 2 hdt_pos hclo_pos hchi_pos
    one_pos hρ_pos.le hρ_lt1 (fun _ _ ↦ aciMetric_nonneg _ _) fun N hN ↦ ?_).2
  have hΔR : Rs (N - 1) N 0 0 - Rf (N - 1) 0 0 = -δR := by
    dsimp only [Rs]; rw [hstats.one_step_cov N (by omega)]
    have h1 := oneStepCov_eqFilterVar (lamY := lamY) 0 0 dt hlamX hsigX hsigY
    have hric := eqFilterVar_riccati (lamY := lamY) hlamX hsigX hsigY
    dsimp only [c, Rf, Rf_inf, δR] at h1 ⊢; rw [h1, mat1_of]; linear_combination -dt * hric
  dsimp only [Rs] at hΔR; dsimp only [E] at hD_eq
  have hPT_j : ∀ j ≤ N - 1, c_lo * ρ ^ (N - 1 - j) ≤ P_T N j ∧
      P_T N j ≤ c_hi * ρ ^ (N - 1 - j) := fun j hj ↦ by
    have hRsN := hr_min_pos.trans_le (hcov j N (by omega)).1
    have hRsPb := hcov j (N - 1) hj; have hRsP := hr_min_pos.trans_le hRsPb.1
    rw [show P_T N j = _ from onlineSmoother1D_aciMetric_eq hstats hN hj hRsN hRsP,
      hμ0 (N - 1) N, Pi.zero_apply, zero_sub, neg_zero, sq_eq_zero_iff.mpr rfl, zero_mul,
      zero_div, mul_zero, zero_add, hΔR, hD_eq j N]
    set D := q ^ (N - 1 - j); set Q := 1 + -δR * D ^ 2 / Rs j (N - 1) 0 0
    have hD1 : D ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
    have hD2_le : D ^ 2 ≤ 1 := by nlinarith [pow_nonneg hq_pos.le (N - 1 - j)]
    have hD4 : D ^ 4 = ρ ^ (N - 1 - j) := by dsimp only [D, ρ]; ring
    have hQ_le1 : Q ≤ 1 := (sub_le_self _ (div_nonneg (mul_nonneg hδR_pos.le (sq_nonneg D))
      hRsP.le)).trans_eq' (by dsimp only [Q]; ring)
    have hQ_ge : 1 / 2 ≤ Q := by
      have h1 : δR * D ^ 2 / Rs j (N - 1) 0 0 ≤ 1 / 2 := (div_le_div₀ (by positivity)
        (mul_le_of_le_one_right hδR_pos.le hD2_le) hr_min_pos hRsPb.1).trans
        ((div_le_iff₀ hr_min_pos).mpr (by dsimp only [δR]; linarith))
      dsimp only [Q]; rw [neg_mul, neg_div]; linarith
    have hQm1 : (Q - 1) ^ 2 = (δR / Rs j (N - 1) 0 0) ^ 2 * D ^ 4 := by dsimp only [Q]; ring
    refine ⟨?_, ?_⟩
    · calc c_lo * ρ ^ (N - 1 - j) = 2⁻¹ * ((δR / Rf_inf) ^ 2 * D ^ 4 / 2) := by
              rw [← hD4]; dsimp only [c_lo]; ring
          _ ≤ 2⁻¹ * ((Q - 1) ^ 2 / 2) := by rw [hQm1]; gcongr; exact hRsPb.2
          _ ≤ 2⁻¹ * (Q - 1 - Real.log Q) := mul_le_mul_of_nonneg_left
              (dispersion_kl_lower_bound (by linarith) hQ_le1) (by positivity)
    · calc 2⁻¹ * (Q - 1 - Real.log Q) ≤ 2⁻¹ * (Q - 1) ^ 2 := by
              gcongr; exact (dispersion_kl_bound hQ_ge).2
          _ = 2⁻¹ * (δR / Rs j (N - 1) 0 0) ^ 2 * ρ ^ (N - 1 - j) := by rw [hQm1, hD4]; ring
          _ ≤ c_hi * ρ ^ (N - 1 - j) := by dsimp only [c_hi]; gcongr; exact hRsPb.1
  have hself := mkOnlineSmoother_self_eq_pred c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt hN
  exact ⟨by simp [μs, Rs, hself.1, hself.2], fun j hj ↦ (hPT_j j hj).2.trans
    (mul_le_of_le_one_right hchi_pos.le (pow_le_one₀ hρ_pos.le hρ_lt1.le)),
    fun j _ hj2 ↦ (hPT_j j hj2).2, by simpa using (hPT_j 0 (Nat.zero_le _)).2,
    by simpa using (hPT_j (N - 1) le_rfl).1⟩

/-- Helper showing `completeBackwardCirMetric P T τ = |δ (τ * T) - δ 0|` with exponential
decay bounds satisfies the two-sided signal-driven decay hypotheses. -/
theorem completeBackwardCirMetric_expDecay_of_abs_sub {E : Type*} [MeasurableSpace E]
    {P : ℝ → ℝ → ProbabilityMeasure E} {T c₁ c₂ r₁ r₂ : ℝ} {δ : ℝ → ℝ} (hT : 0 ≤ T) (hc₁ : 0 ≤ c₁)
    (heq : ∀ τ ∈ Icc (0 : ℝ) 1, completeBackwardCirMetric P T τ = |δ (τ * T) - δ 0|)
    (hδ : ∀ t ∈ Icc (0 : ℝ) T,
      c₁ * Real.exp (r₁ * (t - T)) ≤ δ t ∧ δ t ≤ c₂ * Real.exp (r₂ * (t - T))) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      c₁ * Real.exp (r₁ * ((τ - 1) * T)) - c₂ * Real.exp (-r₂ * T) ≤
        completeBackwardCirMetric P T τ ∧ completeBackwardCirMetric P T τ ≤
        c₂ * Real.exp (r₂ * ((τ - 1) * T)) + c₂ * Real.exp (-r₂ * T) := fun τ hτ ↦ by
  obtain ⟨hlo, hhi⟩ := hδ (τ * T) ⟨mul_nonneg hτ.1 hT, mul_le_of_le_one_left hT hτ.2⟩
  obtain ⟨h0_lo, h0_hi⟩ := hδ 0 ⟨le_rfl, hT⟩
  rw [show τ * T - T = (τ - 1) * T by ring] at hlo hhi
  rw [show r₂ * (0 - T) = -r₂ * T by ring] at h0_hi; rw [heq τ hτ]
  refine ⟨(sub_le_sub hlo h0_hi).trans (le_abs_self _), (abs_sub _ _).trans ?_⟩
  rw [abs_of_nonneg ((mul_nonneg hc₁ (Real.exp_pos _).le).trans hlo),
    abs_of_nonneg ((mul_nonneg hc₁ (Real.exp_pos _).le).trans h0_lo)]; exact add_le_add hhi h0_hi

/-- Single-horizon approximate objective backward CIR length bounds under exponential decay. -/
theorem approxObjBackwardCirLen_mem_Icc_of_expDecay {E : Type*} [MeasurableSpace E]
    (P : ℝ → ℝ → ProbabilityMeasure E) {T c₁ c₂ r₁ r₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hr₂ : 0 < r₂) (hr₁ : r₂ ≤ r₁) (hT_pos : 0 < T)
    (hT_log : Real.log 2 / r₁ ≤ T) (hT_exp : c₂ * Real.exp (-r₂ * T) ≤ c₁ / 2)
    (hT_tail : c₂ * T * Real.exp (-r₂ * T) ≤ min (c₁ / (4 * r₁)) (c₂ / r₂))
    (hInt : IntervalIntegrable (fun t ↦ completeBackwardCirMetric P T (t / T)) volume 0 T)
    (hDecay : ∀ τ ∈ Icc (0 : ℝ) 1,
      c₁ * Real.exp (r₁ * ((τ - 1) * T)) - c₂ * Real.exp (-r₂ * T) ≤
        completeBackwardCirMetric P T τ ∧ completeBackwardCirMetric P T τ ≤
        c₂ * Real.exp (r₂ * ((τ - 1) * T)) + c₂ * Real.exp (-r₂ * T)) :
    approxObjBackwardCirLen P T ∈ Icc (c₁ / (8 * c₂ * r₁)) (4 * c₂ / (c₁ * r₂)) := by
  have hr₁_pos := hr₂.trans_le hr₁; have hc₂_pos := hc₁.trans_le hc₂
  have hpt : ∀ y ∈ completeBackwardCirMetric P T '' Icc 0 1, y ≤ 2 * c₂ := by
    rintro _ ⟨τ, hτ, rfl⟩
    have h1 : Real.exp (r₂ * ((τ - 1) * T)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hr₂.le (by nlinarith [hτ.2, hT_pos.le]))
    have h2 : Real.exp (-r₂ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [(hDecay τ hτ).2]
  have hmax_le : maxBackwardCir P T ≤ 2 * c₂ := (maxBackwardCir_def P T).symm ▸
    csSup_le ⟨_, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩ hpt
  have hmax_ge : c₁ / 2 ≤ maxBackwardCir P T := by
    have h1 := (hDecay 1 ⟨zero_le_one, le_rfl⟩).1
    simp only [sub_self, zero_mul, mul_zero, Real.exp_zero, mul_one] at h1
    linarith [completeBackwardCirMetric_le_maxBackwardCir ⟨2 * c₂, hpt⟩ ⟨zero_le_one, le_rfl⟩]
  have hτ : ∀ t ∈ Icc (0 : ℝ) T, t / T ∈ Icc 0 1 ∧ (t / T - 1) * T = t - T := fun t ht ↦
    ⟨⟨div_nonneg ht.1 hT_pos.le, (div_le_one hT_pos).mpr ht.2⟩, by field_simp [hT_pos.ne']⟩
  have hint (a r b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ a * Real.exp (r * (t - T)) + b)
      volume 0 T ∧ ∫ t in (0 : ℝ)..T, (a * Real.exp (r * (t - T)) + b) =
      a * (∫ t in (0 : ℝ)..T, Real.exp (r * (t - T))) + T * b :=
    ⟨(Continuous.intervalIntegrable (by fun_prop) 0 T).add intervalIntegrable_const, by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 T)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]⟩
  have hint_lo : c₁ / (4 * r₁) ≤ ∫ t in (0 : ℝ)..T, completeBackwardCirMetric P T (t / T) := by
    have hm := (hint c₁ r₁ (-(c₂ * Real.exp (-r₂ * T)))).2 ▸ intervalIntegral.integral_mono_on
      hT_pos.le (hint c₁ r₁ _).1 hInt fun t ht ↦ by
      have h := (hDecay (t / T) (hτ t ht).1).1; rw [(hτ t ht).2] at h; linarith
    have hexp := mul_le_mul_of_nonneg_left
      (intervalIntegral_exp_mul_sub_mem_Icc hr₁_pos hT_log).1 hc₁.le
    linarith [hT_tail.trans (min_le_left _ _), show c₁ * (1 / (2 * r₁)) = c₁ / (2 * r₁) by ring,
      show c₁ / (2 * r₁) - c₁ / (4 * r₁) = c₁ / (4 * r₁) by ring,
      show T * -(c₂ * Real.exp (-r₂ * T)) = -(c₂ * T * Real.exp (-r₂ * T)) by ring]
  have hint_hi : ∫ t in (0 : ℝ)..T, completeBackwardCirMetric P T (t / T) ≤ 2 * c₂ / r₂ := by
    have hm := (hint c₂ r₂ (c₂ * Real.exp (-r₂ * T))).2 ▸ intervalIntegral.integral_mono_on
      hT_pos.le hInt (hint c₂ r₂ _).1 fun t ht ↦ by
      simpa [(hτ t ht).2] using (hDecay (t / T) (hτ t ht).1).2
    have hexp : ∫ t in (0 : ℝ)..T, Real.exp (r₂ * (t - T)) ≤ 1 / r₂ :=
      (intervalIntegral_exp_mul_sub hr₂ T).symm ▸
        div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-T * r₂)]) hr₂.le
    linarith [(mul_le_mul_of_nonneg_left hexp hc₂_pos.le).trans_eq (mul_one_div c₂ r₂),
      hT_tail.trans (min_le_right _ _), show c₂ / r₂ + c₂ / r₂ = 2 * c₂ / r₂ by ring,
      show T * (c₂ * Real.exp (-r₂ * T)) = c₂ * T * Real.exp (-r₂ * T) by ring]
  rw [approxObjBackwardCirLen_eq_integral_rescaled hT_pos.ne', ← div_eq_inv_mul]
  have hmax_pos : 0 < maxBackwardCir P T := (half_pos hc₁).trans_le hmax_ge
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, completeBackwardCirMetric P T (t / T) :=
    (div_nonneg hc₁.le (by positivity)).trans hint_lo
  exact ⟨(show c₁ / (8 * c₂ * r₁) = (c₁ / (4 * r₁)) / (2 * c₂) by ring).trans_le (by gcongr),
    (by gcongr : (∫ t in (0 : ℝ)..T, completeBackwardCirMetric P T (t / T)) / maxBackwardCir P T ≤
      (2 * c₂ / r₂) / (c₁ / 2)).trans_eq (by ring)⟩

/-- Continuous-time `Θ(1)` objective backward CIR length theorem:
for a horizon-indexed posterior family `P T` in the signal-driven exponential decay regime,
`(fun T ↦ approxObjBackwardCirLen (P T) T) =Θ[atTop] 1`. -/
theorem approxObjBackwardCirLen_isTheta_const_one {E : Type*} [MeasurableSpace E]
    (P : ℝ → ℝ → ℝ → ProbabilityMeasure E) {c₁ c₂ r₁ r₂ T₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hr₂ : 0 < r₂) (hr₁ : r₂ ≤ r₁)
    (hInt : ∀ T ≥ T₀,
      IntervalIntegrable (fun t ↦ completeBackwardCirMetric (P T) T (t / T)) volume 0 T)
    (hDecay : ∀ T ≥ T₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      c₁ * Real.exp (r₁ * ((τ - 1) * T)) - c₂ * Real.exp (-r₂ * T) ≤
        completeBackwardCirMetric (P T) T τ ∧ completeBackwardCirMetric (P T) T τ ≤
        c₂ * Real.exp (r₂ * ((τ - 1) * T)) + c₂ * Real.exp (-r₂ * T)) :
    (∃ A₁ A₂ T₁, 0 < A₁ ∧ ∀ T ≥ T₁,
      A₁ ≤ approxObjBackwardCirLen (P T) T ∧ approxObjBackwardCirLen (P T) T ≤ A₂) ∧
    (fun T ↦ approxObjBackwardCirLen (P T) T) =Θ[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hc₂_pos := hc₁.trans_le hc₂; have hr₁_pos := hr₂.trans_le hr₁
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp
    (tendsto_const_mul_id_mul_exp_neg (a := c₂) hr₂))
      (min (c₁ / 2) (min (c₁ / (4 * r₁)) (c₂ / r₂))) (by positivity))
  set T₂ := max T₀ (max 1 (max (Real.log 2 / r₁) T₁))
  have hA₁ : 0 < c₁ / (8 * c₂ * r₁) := by positivity
  have hbounds : ∀ T ≥ T₂, c₁ / (8 * c₂ * r₁) ≤ approxObjBackwardCirLen (P T) T ∧
      approxObjBackwardCirLen (P T) T ≤ 4 * c₂ / (c₁ * r₂) := fun T hT ↦ by
    have hr := (le_max_right T₀ _).trans hT
    have hT1 : (1 : ℝ) ≤ T := (le_max_left 1 _).trans hr; have hT0 : 0 ≤ T := by linarith
    have h4 := Real.dist_eq _ _ ▸ hT₁ T ((le_max_right _ T₁).trans ((le_max_right 1 _).trans hr))
    rw [sub_zero, abs_of_nonneg (by positivity)] at h4
    exact approxObjBackwardCirLen_mem_Icc_of_expDecay (P T) hc₁ hc₂ hr₂ hr₁ (by linarith)
      ((le_max_left _ T₁).trans ((le_max_right 1 _).trans hr))
      (((le_mul_of_one_le_right (mul_nonneg hc₂_pos.le (Real.exp_pos _).le) hT1).trans_eq
        (by ring)).trans (h4.le.trans (min_le_left _ _)))
      (h4.le.trans (min_le_right _ _)) (hInt T ((le_max_left T₀ _).trans hT))
      (hDecay T ((le_max_left T₀ _).trans hT))
  exact ⟨⟨_, _, T₂, hA₁, hbounds⟩, (isTheta_const_one_iff (eventually_atTop.mpr
    ⟨T₂, fun T hT ↦ hA₁.le.trans (hbounds T hT).1⟩)).mpr ⟨_, _, T₂, hA₁, hbounds⟩⟩

/-- Explicit 1D Gaussian posterior family witnessing non-vacuity of
`approxObjBackwardCirLen_isTheta_const_one`. -/
noncomputable def expDecayGaussianFamily (r T t T' : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (if T' < T then 0 else √2 * Real.exp (r * (t - T) / 2)) 1).toProbabilityMeasure

/-- Explicit verification that `expDecayGaussianFamily r` satisfies
`approxObjBackwardCirLen =Θ[atTop] 1` for every `0 < r`. -/
theorem expDecayGaussianFamily_isTheta {r : ℝ} (hr : 0 < r) :
    (fun T ↦ approxObjBackwardCirLen (expDecayGaussianFamily r T) T) =Θ[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hmetric : ∀ T ≥ (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1, completeBackwardCirMetric
      (expDecayGaussianFamily r T) T τ = |Real.exp (r * (τ * T - T)) - Real.exp (r * (0 - T))| :=
    fun T _ τ _ ↦ by
      have hkl : ∀ t T', T' < T → cirMetric (expDecayGaussianFamily r T) T t T' =
          Real.exp (r * (t - T)) := fun t T' hT' ↦ by
        rw [cirMetric_def, aciMetric_def, aciDivergence_def,
          (Subtype.ext (by simp [expDecayGaussianFamily]) : expDecayGaussianFamily r T t T =
            (gaussianReal (√2 * Real.exp (r * (t - T) / 2)) 1).toProbabilityMeasure),
          (Subtype.ext (by simp [expDecayGaussianFamily, hT']) : expDecayGaussianFamily r T t T' =
            (gaussianReal 0 1).toProbabilityMeasure),
          Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
          toReal_klDiv_gaussianReal_same_var _ 0 (v := 1) one_ne_zero, sub_zero, mul_pow,
          Real.sq_sqrt zero_le_two, ← Real.exp_nat_mul,
          show (2 : ℕ) * (r * (t - T) / 2) = r * (t - T) by push_cast; ring]; norm_num
      exact completeBackwardCirMetric_eq_of_tendsto ((((by fun_prop : Continuous (fun T' : ℝ ↦
        |Real.exp (r * (τ * T' - T)) - Real.exp (r * (0 - T))|)).continuousAt (x := T)).tendsto
        |>.mono_left (nhdsWithin_le_nhds (s := Iio T))).congr' (by
          filter_upwards [self_mem_nhdsWithin] with T' hT'
          rw [backwardCirMetric_def, hkl (τ * T') T' hT', hkl 0 T' hT']))
  refine (approxObjBackwardCirLen_isTheta_const_one (expDecayGaussianFamily r) (c₁ := 1) (c₂ := 1)
    (r₁ := r) (r₂ := r) (T₀ := 1) one_pos le_rfl hr le_rfl (fun T hT ↦ ((by fun_prop : Continuous
      fun t : ℝ ↦ |Real.exp (r * (t - T)) - Real.exp (r * (0 - T))|).continuousOn.congr
      fun t ht ↦ by rw [uIcc_of_le (by linarith)] at ht; rw [hmetric T (by linarith) (t / T)
        ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith)).mpr ht.2⟩,
        div_mul_cancel₀ _ (by linarith)]).intervalIntegrable) fun T hT ↦
    completeBackwardCirMetric_expDecay_of_abs_sub (δ := fun t ↦ Real.exp (r * (t - T)))
      (by linarith) zero_le_one (hmetric T (by linarith)) fun _ _ ↦ ⟨by simp, by simp⟩).2

/-- Explicit concrete witness `(λ^x, λ^y, σ^x, σ^y, Δt) = (3, -4, 1, 1, 1/100)` with unit
filter mean `μf = 1` verifying joint satisfiability of all hypotheses in
`equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta` and
`cgnsApproxObjBackwardCirLen_isTheta_const_one` (with constant one-step mean jump `3 / 80 ≠ 0`).
-/
theorem equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta_witness :
    let dt : ℝ := 1 / 100
    let c : ℕ → CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      fun _ ↦ reducedModelCoeffs 3 (-4) 1 1 0 0
    let Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![eqFilterVar 3 (-4) 1 1]
    let μs := mkOnlineSmootherMean c (fun _ _ ↦ 1) Rf (fun _ _ ↦ 0) dt
    let Rs := mkOnlineSmootherCov c Rf dt
    let P_T : ℕ → ℕ → ℝ := fun N j ↦ aciMetric
      (gaussianPosterior (μs j N) (Rs j N)) (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1)))
    (∃ A₁ A₂ N₀, 0 < A₁ ∧ ∀ N ≥ N₀, A₁ ≤ cgnsApproxObjBackwardCirLen (P_T N) dt N ∧
      cgnsApproxObjBackwardCirLen (P_T N) dt N ≤ A₂) ∧
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hpsi : √(psiVal 3 (-4) 1 1) = 5 := by
    rw [psiVal_def, show ((-4 : ℝ) * 1) ^ 2 + (3 * 1) ^ 2 = (5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hRf : eqFilterVar 3 (-4) 1 1 = 1 / 9 := by rw [eqFilterVar_def, hpsi]; norm_num
  have hGy : eqSmootherDecayRate 3 (-4) 1 1 = 5 := by rw [eqSmootherDecayRate_def, hpsi]; norm_num
  have hRs : eqSmootherVar 3 (-4) 1 1 = 1 / 10 := by rw [eqSmootherVar_def, hRf]; norm_num
  have hμ : Tendsto (fun n ↦ mkOnlineSmootherMean (fun _ ↦ reducedModelCoeffs 3 (-4) 1 1 0 0)
      (fun _ _ ↦ 1) (fun _ ↦ !![eqFilterVar 3 (-4) 1 1]) (fun _ _ ↦ 0) (1 / 100) (n - 1) n 0 -
      (1 : Fin 1 → ℝ) 0) atTop (𝓝 (3 / 80)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    dsimp only
    rw [Nat.succ_sub_one]
    have hstats := mkOnlineSmoother_isOnlineSmootherStats
      (fun _ ↦ reducedModelCoeffs 3 (-4) 1 1 0 0) (fun _ _ ↦ 1)
      (fun _ ↦ !![eqFilterVar 3 (-4) 1 1]) (fun _ _ ↦ 0) (1 / 100)
    have hone := hstats.one_step_mean (m + 1) (Nat.succ_pos m)
    rw [Nat.add_sub_cancel] at hone
    let c₀ := reducedModelCoeffs 3 (-4) 1 1 0 0
    have hE : cgnsE c₀ !![eqFilterVar 3 (-4) 1 1] (1 / 100) = !![19 / 20] := by
      dsimp only [c₀]; rw [cgnsE_reducedModelCoeffs, hRf]; exact mat1_eq (by norm_num)
    have hF : cgnsF c₀ !![eqFilterVar 3 (-4) 1 1] (1 / 100) = !![1 / 60] := by
      refine mat1_eq ?_
      dsimp only [c₀]
      rw [cgnsF_reducedModelCoeffs_apply _ _ _ _ _ _ (by rw [hRf]; norm_num), hRf]
      norm_num
    change 3 / 80 = mkOnlineSmootherMean (fun _ ↦ c₀) (fun _ _ ↦ 1)
      (fun _ ↦ !![eqFilterVar 3 (-4) 1 1]) (fun _ _ ↦ 0) (1 / 100) m (m + 1) 0 -
      (1 : Fin 1 → ℝ) 0
    rw [hone]
    change 3 / 80 = (cgnsE c₀ !![eqFilterVar 3 (-4) 1 1] (1 / 100) *ᵥ 1 +
      (1 - cgnsE c₀ !![eqFilterVar 3 (-4) 1 1] (1 / 100) *ᵥ
        ((1 + (1 / 100 : ℝ) • c₀.lambdaY) *ᵥ 1 + (1 / 100 : ℝ) • c₀.fy) +
      cgnsF c₀ !![eqFilterVar 3 (-4) 1 1] (1 / 100) *ᵥ
        (0 - 0 - (1 / 100 : ℝ) • (c₀.lambdaX *ᵥ 1 + c₀.fx)))) 0 - 1
    rw [hE, hF]
    dsimp only [c₀]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, Pi.zero_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Fin.isValue, reducedModelCoeffs_lambdaX,
      reducedModelCoeffs_lambdaY, reducedModelCoeffs_fx, reducedModelCoeffs_fy,
      Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  refine equilibrium_signal_cgnsApproxObjBackwardCirLen_isTheta (fx := fun _ ↦ 0)
    (fy := fun _ ↦ 0) (x := fun _ _ ↦ 0) (μf := fun _ _ ↦ 1) (lamX := 3) (lamY := -4)
    (sigX := 1) (sigY := 1) (dt := 1 / 100) (Δμ := 3 / 80) (by norm_num) one_pos one_pos
    (by norm_num) ?_ ?_ ?_ hμ (by norm_num)
  · rw [hGy]; norm_num
  · rw [hGy, hRf]; norm_num
  · rw [hRf, hRs]; norm_num

/-- Explicit concrete witness `(λ^x, λ^y, σ^x, σ^y, Δt) = (3, -4, 1, 1, 1/100)` verifying
joint satisfiability of all hypotheses in
`equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta` in the linearly stochastically
stable regime (`λ^y = -4 < 0`). -/
theorem equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta_witness :
    let dt : ℝ := 1 / 100
    let c : ℕ → CGNSCoeffs (Fin 1) (Fin 1) (Fin 1) (Fin 1) :=
      fun _ ↦ reducedModelCoeffs 3 (-4) 1 1 0 0
    let Rf : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![eqFilterVar 3 (-4) 1 1]
    let μs := mkOnlineSmootherMean c (fun _ _ ↦ 0) Rf (fun _ _ ↦ 0) dt
    let Rs := mkOnlineSmootherCov c Rf dt
    let P_T : ℕ → ℕ → ℝ := fun N j ↦ aciMetric
      (gaussianPosterior (μs j N) (Rs j N)) (gaussianPosterior (μs j (N - 1)) (Rs j (N - 1)))
    (fun N ↦ cgnsApproxObjBackwardCirLen (P_T N) dt N) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hpsi : √(psiVal 3 (-4) 1 1) = 5 := by
    rw [psiVal_def, show ((-4 : ℝ) * 1) ^ 2 + (3 * 1) ^ 2 = (5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hRf : eqFilterVar 3 (-4) 1 1 = 1 / 9 := by rw [eqFilterVar_def, hpsi]; norm_num
  have hGy : eqSmootherDecayRate 3 (-4) 1 1 = 5 := by rw [eqSmootherDecayRate_def, hpsi]; norm_num
  have hRs : eqSmootherVar 3 (-4) 1 1 = 1 / 10 := by
    rw [eqSmootherVar_def, hRf]; norm_num
  refine equilibrium_zeroForcing_cgnsApproxObjBackwardCirLen_isTheta (lamX := 3) (lamY := -4)
    (sigX := 1) (sigY := 1) (dt := 1 / 100) (by norm_num) one_pos one_pos (by norm_num) ?_ ?_ ?_
  · rw [hGy]; norm_num
  · rw [hGy, hRf]; norm_num
  · rw [hRf, hRs]; norm_num

end Asymptotics

end Papers.arxiv_2510_21889
