module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.CoerciveDrift
public import Papers.arxiv_2509_06610.EntropyFisher
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# SDE Regularity, Khasminskii Lyapunov Bound, and Counterexamples

Sections 4.6 (`\label{subsec:sdes}`, `main.tex:572–600`) and 5.3
(`\label{proof:sde-global-solution}`, `main.tex:686–708`) of Montanaro–Netterdon–Torrilhon–Gorji
(`arXiv:2509.06610`, staged 2025-09-08 preprint). All results are proved under standard Lean
axioms.

## Main declarations

- **Polynomial growth & superlinear dissipativity**: `norm_polyGrad_le`,
  `polyGrad_radialEvenPoly_succ`, `contDiff_fefpDrift`, `inner_fefpDrift_le`,
  `norm_fefpDrift_le`, `isLocLipschitzCoerciveDrift_fefpDrift`,
  `isLocLipschitzCoerciveDrift_fefpDrift_eq_zero`.
- **Theorem 4.4 (repaired) & Khasminskii Lyapunov bound**:
  `existsUnique_solvesGlobalAdditivePath_fefpDrift`,
  `existsUnique_isGlobalAdditiveSDESolution_fefpDrift`,
  `exists_khasminskii_lyapunov_bound_fefpDrift`.
- **Source discrepancy counterexamples**:
  `not_exists_solvesGlobalAdditivePath_fefpDrift_cd_zero`,
  `not_exists_isGlobalAdditiveSDESolution_fefpDrift_cd_zero`,
  `exists_nonMaxwellian_stabCoeff_eq_zero`,
  `source_generator_eq_fails_at_origin`,
  `source_generator_eq_wrong_drift_sign`.

## Source correspondence (`main.tex`)

- `\label{subsec:sdes}` (`572–600`), `\label{eq:langevin-eq}`, `\label{eq:pos-langevin-eq}`,
  `\label{theorem:sde-global-solution}` (`597–599`):
  `isLocLipschitzCoerciveDrift_fefpDrift`, `isLocLipschitzCoerciveDrift_fefpDrift_eq_zero`,
  `existsUnique_solvesGlobalAdditivePath_fefpDrift`,
  `existsUnique_isGlobalAdditiveSDESolution_fefpDrift`.
- `\label{proof:sde-global-solution}` (`686–708`), `\label{eq:generator}` (`694–696`):
  `exists_khasminskii_lyapunov_bound_fefpDrift`, `source_generator_eq_fails_at_origin`,
  `source_generator_eq_wrong_drift_sign`.
-/

public section

namespace Papers.arxiv_2509_06610

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Gradient NNReal

/-! ### 1. Polynomial growth, radial gradient, and superlinear dissipativity of `fefpDrift` -/

section PolynomialGrowthAndDissipativity

private lemma pow_le_one_add_pow_of_le {r : ℝ} (hr : 0 ≤ r) {a m : ℕ} (ham : a ≤ m) :
    r ^ a ≤ 1 + r ^ m := by
  by_cases h1 : r ≤ 1
  · exact (pow_le_one₀ hr h1).trans (le_add_of_nonneg_right (pow_nonneg hr m))
  · push Not at h1
    exact (pow_le_pow_right₀ h1.le ham).trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_eval_mvPoly_le (p : MvPolynomial (Fin 3) ℝ) {m : ℕ} (hm : p.totalDegree ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : EuclideanSpace ℝ (Fin 3), |MvPolynomial.eval w.ofLp p| ≤ C * (1 + ‖w‖ ^ m) := by
  refine ⟨∑ d ∈ p.support, |p.coeff d|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun w ↦ ?_⟩
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hprod : (∏ i : Fin 3, |w i ^ d i|) ≤ ‖w‖ ^ (∑ i : Fin 3, d i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    have hi : ∀ i : Fin 3, |w i ^ d i| ≤ ‖w‖ ^ d i := fun i ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i) (d i)
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    exact mul_le_mul
      (mul_le_mul (hi 0) (hi 1) (abs_nonneg _) (pow_nonneg (norm_nonneg w) _))
      (hi 2) (abs_nonneg _)
      (mul_nonneg (pow_nonneg (norm_nonneg w) _) (pow_nonneg (norm_nonneg w) _))
  have hdeg : ∑ i : Fin 3, d i ≤ m := by
    have h1 : d.sum (fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
    exact h1.trans hm
  exact hprod.trans (pow_le_one_add_pow_of_le (norm_nonneg w) hdeg)

/-- Polynomial growth bound for the formal polynomial gradient `polyGrad p`: if `p.totalDegree ≤ m`,
then `‖polyGrad p w‖ ≤ C * (1 + ‖w‖ ^ (m - 1))` for some `C ≥ 0`. -/
theorem norm_polyGrad_le (p : MvPolynomial (Fin 3) ℝ) {m : ℕ} (hm : p.totalDegree ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : EuclideanSpace ℝ (Fin 3), ‖polyGrad p w‖ ≤ C * (1 + ‖w‖ ^ (m - 1)) := by
  have hdeg : ∀ i : Fin 3, (MvPolynomial.pderiv i p).totalDegree ≤ m - 1 := fun i ↦
    (MvPolynomial.totalDegree_pderiv_le i p).trans (Nat.sub_le_sub_right hm 1)
  choose C hC_nn hC_bd using fun i : Fin 3 ↦ abs_eval_mvPoly_le (MvPolynomial.pderiv i p) (hdeg i)
  refine ⟨∑ i : Fin 3, C i, Finset.sum_nonneg fun i _ ↦ hC_nn i, fun w ↦ ?_⟩
  have hnorm_sum : ‖polyGrad p w‖ ≤ ∑ i : Fin 3, |polyGrad p w i| := by
    have hsq : ‖polyGrad p w‖ ^ 2 ≤ (∑ i : Fin 3, |polyGrad p w i|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h1 : ∀ i : Fin 3, polyGrad p w i ^ 2 = |polyGrad p w i| ^ 2 := fun i ↦ (sq_abs _).symm
      simp_rw [h1]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine hnorm_sum.trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ by rw [polyGrad_apply]; exact hC_bd i w

/-- Exact polynomial gradient of the radial polynomial `‖w‖^{2k+2}`:
`polyGrad (radialEvenPoly (k + 1)) w = ((2 * k + 2 : ℝ) * ‖w‖ ^ (2 * k)) • w`. -/
theorem polyGrad_radialEvenPoly_succ (k : ℕ) (w : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (radialEvenPoly (k + 1)) w = ((2 * k + 2 : ℝ) * ‖w‖ ^ (2 * k)) • w := by
  ext i
  set r2 : MvPolynomial (Fin 3) ℝ := ∑ j : Fin 3, MvPolynomial.X j ^ 2
  have hp1 : MvPolynomial.pderiv i r2 = 2 • MvPolynomial.X i := by
    simp only [r2, map_sum, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul, mul_comm]
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [polyGrad_apply, radialEvenPoly_def, MvPolynomial.pderiv_pow, hp1, Nat.add_sub_cancel]
  simp only [nsmul_eq_mul, map_mul, map_natCast, MvPolynomial.eval_X, map_pow, map_sum,
    PiLp.smul_apply, smul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq, ← pow_mul]
  push_cast; ring

private lemma contDiff_mvPoly_eval_loc (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun w : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval w.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    exact (show (fun w : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval w.ofLp (p * MvPolynomial.X j)) = fun w ↦ MvPolynomial.eval w.ofLp p *
        EuclideanSpace.proj (𝕜 := ℝ) j w from funext fun w ↦ by simp [MvPolynomial.eval_X]) ▸
      (hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)

private lemma contDiff_polyGrad_loc (p : MvPolynomial (Fin 3) ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (polyGrad p) :=
  (show polyGrad p = fun w : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3,
      (MvPolynomial.eval w.ofLp (MvPolynomial.pderiv i p)) • EuclideanSpace.single i (1 : ℝ) from
      funext fun w ↦ by ext j; simp [Finset.sum_apply, Pi.single_apply, polyGrad_apply]) ▸
    ContDiff.sum fun i _ ↦
      (contDiff_mvPoly_eval_loc (MvPolynomial.pderiv i p)).smul contDiff_const

/-- Smoothness (`ContDiff ℝ m`) of the frozen-coefficient FE-FP drift `fefpDrift τ U H c cd k`. -/
theorem contDiff_fefpDrift {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fefpDrift τ U H c cd k) := by
  have h1 : ContDiff ℝ m (linearFpDrift τ U) :=
    (show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from
      funext fun w ↦ linearFpDrift_def τ U w) ▸ (contDiff_id.sub contDiff_const).const_smul _
  have h2 : ContDiff ℝ m (fefpGradPotential H c U) := by
    rw [fefpGradPotential_def]
    exact ContDiff.sum fun α _ ↦
      ((contDiff_polyGrad_loc (H α) (m := m)).comp (contDiff_id.sub contDiff_const)).const_smul
        (c α)
  have h3 : ContDiff ℝ m (fun w ↦ cd • polyGrad (radialEvenPoly (k + 1)) (w - U)) :=
    ((contDiff_polyGrad_loc (radialEvenPoly (k + 1)) (m := m)).comp
      (contDiff_id.sub contDiff_const)).const_smul cd
  rw [fefpDrift_def]; exact (h1.add h2).sub h3

private lemma fefpGradPotential_norm_le {ι : Type*} [Fintype ι] (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (k : ℕ)
    (hdeg : ∀ α, (H α).totalDegree ≤ 2 * k + 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖fefpGradPotential H c U v‖ ≤ M * (1 + ‖v - U‖ ^ (2 * k)) := by
  choose C hC_nn hC_bd using fun α : ι ↦ norm_polyGrad_le (H α) (hdeg α)
  refine ⟨∑ α : ι, |c α| * C α, Finset.sum_nonneg fun α _ ↦ mul_nonneg (abs_nonneg _) (hC_nn α),
    fun v ↦ ?_⟩
  rw [fefpGradPotential_def]
  refine (norm_sum_le Finset.univ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa using hC_bd α (v - U)) (abs_nonneg _)

/-- **Superlinear dissipativity of `fefpDrift`**: under `0 < τ`, `0 < cd`, and
`∀ α, (H α).totalDegree ≤ 2 * k + 1`, the stabilization term dominates all lower-order modes so
that `inner ℝ (fefpDrift τ U H c cd k v) (v - U) ≤ C₁ - c₀ * ‖v - U‖ ^ (2 * k + 2 : ℝ)` with
`c₀ = cd * (k + 1) > 0`. -/
theorem inner_fefpDrift_le {ι : Type*} [Fintype ι] {τ cd : ℝ} (hτ : 0 < τ) (hcd : 0 < cd)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (k : ℕ)
    (hdeg : ∀ α, (H α).totalDegree ≤ 2 * k + 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      inner ℝ (fefpDrift τ U H c cd k v) (v - U) ≤
        C₁ - (cd * ((k : ℝ) + 1)) * ‖v - U‖ ^ ((2 * k + 2 : ℕ) : ℝ) := by
  obtain ⟨M, hM_nn, hM_bd⟩ := fefpGradPotential_norm_le U H c k hdeg
  let c₀ : ℝ := cd * ((k : ℝ) + 1)
  have hc₀ : 0 < c₀ := mul_pos hcd (by positivity)
  let B : ℝ := 2 * M
  have hB : 0 ≤ B := by positivity
  let C₁ : ℝ := M + B * (B / c₀) ^ (2 * k + 1)
  refine ⟨C₁, by positivity, fun v ↦ ?_⟩
  set w : EuclideanSpace ℝ (Fin 3) := v - U
  have hlin : inner ℝ (linearFpDrift τ U v) w ≤ 0 := by
    rw [linearFpDrift_def, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hτ.le)) (sq_nonneg _)
  have hho : inner ℝ (fefpGradPotential H c U v) w ≤ M + B * ‖w‖ ^ (2 * k + 1) := by
    have h1 : inner ℝ (fefpGradPotential H c U v) w ≤ M * (1 + ‖w‖ ^ (2 * k)) * ‖w‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM_bd v) (norm_nonneg w))
    have h2 : ‖w‖ ≤ 1 + ‖w‖ ^ (2 * k + 1) := by
      simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg w) (by omega : 1 ≤ 2 * k + 1)
    have hpow : ‖w‖ ^ (2 * k) * ‖w‖ = ‖w‖ ^ (2 * k + 1) := by rw [pow_succ]
    dsimp only [B]; nlinarith
  have hstab : inner ℝ (cd • polyGrad (radialEvenPoly (k + 1)) w) w =
      2 * c₀ * ‖w‖ ^ (2 * k + 2) := by
    rw [polyGrad_radialEvenPoly_succ, smul_smul, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, show ‖w‖ ^ (2 * k + 2) = ‖w‖ ^ (2 * k) * ‖w‖ ^ 2 by rw [pow_add]]
    dsimp only [c₀]; ring
  have habs : B * ‖w‖ ^ (2 * k + 1) - c₀ * ‖w‖ ^ (2 * k + 2) ≤ B * (B / c₀) ^ (2 * k + 1) := by
    have hfac : B * ‖w‖ ^ (2 * k + 1) - c₀ * ‖w‖ ^ (2 * k + 2) =
        ‖w‖ ^ (2 * k + 1) * (B - c₀ * ‖w‖) := by rw [pow_succ]; ring
    rw [hfac]
    by_cases hcmp : c₀ * ‖w‖ ≤ B
    · have hle : ‖w‖ ≤ B / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
      have h1 : ‖w‖ ^ (2 * k + 1) ≤ (B / c₀) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (norm_nonneg w) hle _
      have h2 : B - c₀ * ‖w‖ ≤ B := by linarith [mul_nonneg hc₀.le (norm_nonneg w)]
      exact (mul_le_mul h1 h2 (sub_nonneg.mpr hcmp) (by positivity)).trans_eq (mul_comm _ _)
    · push Not at hcmp
      exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (norm_nonneg w) _)
        (by linarith)).trans (by positivity)
  rw [fefpDrift_def, inner_sub_left, inner_add_left, hstab, Real.rpow_natCast]
  dsimp only [C₁, c₀] at habs ⊢
  linarith

/-- **Polynomial growth bound for `fefpDrift`**: under `0 < τ` and
`∀ α, (H α).totalDegree ≤ 2 * k + 1`,
`‖fefpDrift τ U H c cd k v‖ ≤ C₂ * (1 + ‖v - U‖ ^ (2 * k + 1))`. -/
theorem norm_fefpDrift_le {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (cd : ℝ) (k : ℕ)
    (hdeg : ∀ α, (H α).totalDegree ≤ 2 * k + 1) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      ‖fefpDrift τ U H c cd k v‖ ≤ C₂ * (1 + ‖v - U‖ ^ (2 * k + 1)) := by
  obtain ⟨M, hM_nn, hM_bd⟩ := fefpGradPotential_norm_le U H c k hdeg
  let C₂ : ℝ := τ⁻¹ + 2 * M + |cd| * (2 * k + 2 : ℝ)
  refine ⟨C₂, by positivity, fun v ↦ ?_⟩
  set w : EuclideanSpace ℝ (Fin 3) := v - U
  have h1 : ‖linearFpDrift τ U v‖ ≤ τ⁻¹ * (1 + ‖w‖ ^ (2 * k + 1)) := by
    rw [linearFpDrift_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hτ)]
    have hw : ‖w‖ ≤ 1 + ‖w‖ ^ (2 * k + 1) := by
      simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg w) (by omega : 1 ≤ 2 * k + 1)
    exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hτ.le)
  have h2 : ‖fefpGradPotential H c U v‖ ≤ (2 * M) * (1 + ‖w‖ ^ (2 * k + 1)) := by
    have hp := pow_le_one_add_pow_of_le (norm_nonneg w) (by omega : 2 * k ≤ 2 * k + 1)
    have hbd := hM_bd v
    dsimp only [w] at hp ⊢
    nlinarith [pow_nonneg (norm_nonneg (v - U)) (2 * k + 1)]
  have h3 : ‖cd • polyGrad (radialEvenPoly (k + 1)) w‖ ≤
      (|cd| * (2 * k + 2 : ℝ)) * (1 + ‖w‖ ^ (2 * k + 1)) := by
    rw [polyGrad_radialEvenPoly_succ, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * k + 2 : ℝ)),
      abs_of_nonneg (pow_nonneg (norm_nonneg w) (2 * k))]
    have hpow : ‖w‖ ^ (2 * k) * ‖w‖ = ‖w‖ ^ (2 * k + 1) := by rw [pow_succ]
    have hnn : 0 ≤ |cd| * (2 * k + 2 : ℝ) := by positivity
    nlinarith [pow_nonneg (norm_nonneg w) (2 * k + 1)]
  rw [fefpDrift_def]
  have htri : ‖linearFpDrift τ U v + fefpGradPotential H c U v -
      cd • polyGrad (radialEvenPoly (k + 1)) w‖ ≤
      ‖linearFpDrift τ U v‖ + ‖fefpGradPotential H c U v‖ +
        ‖cd • polyGrad (radialEvenPoly (k + 1)) w‖ := by
    linarith [norm_sub_le (linearFpDrift τ U v + fefpGradPotential H c U v)
      (cd • polyGrad (radialEvenPoly (k + 1)) w),
      norm_add_le (linearFpDrift τ U v) (fefpGradPotential H c U v)]
  dsimp only [C₂]; linarith

/-- **Locally Lipschitz coercivity of `fefpDrift`** under strictly positive stabilization `0 < cd`
and degree bound `∀ α, (H α).totalDegree ≤ 2 * k + 1`. -/
theorem isLocLipschitzCoerciveDrift_fefpDrift {ι : Type*} [Fintype ι] {τ cd : ℝ} (hτ : 0 < τ)
    (hcd : 0 < cd) (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    (k : ℕ) (hdeg : ∀ α, (H α).totalDegree ≤ 2 * k + 1) :
    ProbabilityTheory.IsLocLipschitzCoerciveDrift (fefpDrift τ U H c cd k) := by
  obtain ⟨C₁, hC₁, hdiss⟩ := inner_fefpDrift_le hτ hcd U H c k hdeg
  obtain ⟨C₂, hC₂, hgrow⟩ := norm_fefpDrift_le hτ U H c cd k hdeg
  refine ProbabilityTheory.isLocLipschitzCoerciveDrift_of_contDiff_superlinearDissipative
    (contDiff_fefpDrift τ U H c cd k)
    ⟨U, ((2 * k + 2 : ℕ) : ℝ), cd * ((k : ℝ) + 1), C₁, C₂, by push_cast; linarith,
      mul_pos hcd (by positivity), hC₁, hC₂, hdiss, fun z ↦ ?_⟩
  have hexp : ((2 * k + 2 : ℕ) : ℝ) - 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  exact hgrow z

/-- At equilibrium (`c = 0`, `cd = 0`), `fefpDrift τ U H 0 0 k` reduces to `linearFpDrift τ U`. -/
theorem fefpDrift_zero_coeffs {ι : Type*} [Fintype ι] (τ : ℝ) (U : EuclideanSpace ℝ (Fin 3))
    (H : ι → MvPolynomial (Fin 3) ℝ) (k : ℕ) :
    fefpDrift τ U H 0 0 k = linearFpDrift τ U := by
  ext v i; simp [fefpDrift_apply, fefpGradPotential_apply]

/-- **Equilibrium / linear-drift coercivity**: when `0 < τ`, `c = 0`, and `cd = 0`, the drift
`fefpDrift τ U H 0 0 k = linearFpDrift τ U` is locally Lipschitz and coercive. -/
theorem isLocLipschitzCoerciveDrift_fefpDrift_eq_zero {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (k : ℕ) :
    ProbabilityTheory.IsLocLipschitzCoerciveDrift (fefpDrift τ U H 0 0 k) := by
  refine ProbabilityTheory.isLocLipschitzCoerciveDrift_of_contDiff_superlinearDissipative
    (contDiff_fefpDrift τ U H 0 0 k)
    ⟨U, 2, τ⁻¹, 0, τ⁻¹, le_rfl, inv_pos.mpr hτ, le_rfl, (inv_pos.mpr hτ).le, fun z ↦ ?_,
      fun z ↦ ?_⟩
  · rw [fefpDrift_zero_coeffs, linearFpDrift_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  · rw [fefpDrift_zero_coeffs, linearFpDrift_def, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hτ), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    nlinarith [inv_pos.mpr hτ]

private lemma isLocLipschitzCoerciveDrift_fefpDrift_of_cases {ι : Type*} [Fintype ι] {τ cd : ℝ}
    (hτ : 0 < τ) (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    (k : ℕ) (hstab : (0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1) ∨ (c = 0 ∧ cd = 0)) :
    ProbabilityTheory.IsLocLipschitzCoerciveDrift (fefpDrift τ U H c cd k) := by
  rcases hstab with ⟨hcd, hdeg⟩ | ⟨rfl, rfl⟩
  · exact isLocLipschitzCoerciveDrift_fefpDrift hτ hcd U H c k hdeg
  · exact isLocLipschitzCoerciveDrift_fefpDrift_eq_zero hτ U H k

end PolynomialGrowthAndDissipativity

/-! ### 2. Theorem 4.4 (repaired): global well-posedness and Khasminskii Lyapunov bound -/

section Theorem44Repaired

/-- **Pathwise global well-posedness for the frozen-coefficient FE-FP velocity SDE (Theorem 4.4,
repaired)**: under `0 < τ` and either strictly positive stabilization (`0 < cd` with
`∀ α, (H α).totalDegree ≤ 2 * k + 1`) or equilibrium (`c = 0 ∧ cd = 0`), every continuous driving
path `w` on `[0, ∞)` and initial velocity `v₀` admit a unique global continuous pathwise
solution. -/
theorem existsUnique_solvesGlobalAdditivePath_fefpDrift {ι : Type*} [Fintype ι] {τ cd : ℝ}
    (hτ : 0 < τ) (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ)
    (k : ℕ) (hstab : (0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1) ∨ (c = 0 ∧ cd = 0))
    {w : ℝ → EuclideanSpace ℝ (Fin 3)} (hw : ContinuousOn w (Set.Ici 0))
    (v₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ M : ℝ → EuclideanSpace ℝ (Fin 3), Continuous M ∧
      ProbabilityTheory.SolvesGlobalAdditivePath (fefpDrift τ U H c cd k) w v₀ M ∧
      ∀ Y, ProbabilityTheory.SolvesGlobalAdditivePath (fefpDrift τ U H c cd k) w v₀ Y →
        Set.EqOn Y M (Set.Ici 0) :=
  ProbabilityTheory.existsUnique_solvesGlobalAdditivePath_of_isLocLipschitzCoerciveDrift
    (isLocLipschitzCoerciveDrift_fefpDrift_of_cases hτ U H c k hstab) hw v₀

private lemma eq_of_hasDerivAt_eq_of_zero_eq {X₁ X₂ M : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h0 : X₁ 0 = X₂ 0) (hc₁ : ContinuousOn X₁ (Set.Ici 0)) (hc₂ : ContinuousOn X₂ (Set.Ici 0))
    (hd₁ : ∀ t : ℝ, 0 < t → HasDerivAt X₁ (M t) t)
    (hd₂ : ∀ t : ℝ, 0 < t → HasDerivAt X₂ (M t) t) {t : ℝ} (ht : 0 ≤ t) :
    X₁ t = X₂ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h0
  · let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ X₁ r - X₂ r
    have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 s := fun s hs ↦ by
      simpa only [sub_self] using (hd₁ s hs).fun_sub (hd₂ s hs)
    have hconst : ∀ s ∈ Set.Ioi (0 : ℝ), g s = g t := fun s hs ↦
      (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ by
          rw [(hg_deriv r hr).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (isOpen_Ioi.uniqueDiffWithinAt hr)]
          ext y; simp) hs ht_pos
    have htend0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      ((hc₁.sub hc₂) 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htendt : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g t)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hconst s hs).symm)
    have hgt0 : g t = g 0 := tendsto_nhds_unique htendt htend0
    exact sub_eq_zero.mp (by rw [show X₁ t - X₂ t = g t from rfl, hgt0]; simp [g, h0])

/-- **Theorem 4.4 (repaired): global well-posedness of the frozen-coefficient FE-FP velocity and
position Langevin SDEs (`eq:langevin-eq`, `eq:pos-langevin-eq`)**. On any filtered probability space
carrying a 3D standard Brownian motion `W` and `ℱ 0`-measurable initial velocity `M₀` and position
`X₀`, under `0 < τ` and either `0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1` or `c = 0 ∧ cd = 0`,
there exist unique global continuous `StronglyAdapted` velocity and position processes `(M, X)`
solving the Langevin system. -/
theorem existsUnique_isGlobalAdditiveSDESolution_fefpDrift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {τ cd : ℝ} (hτ : 0 < τ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (k : ℕ)
    (hstab : (0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1) ∨ (c = 0 ∧ cd = 0)) (D : ℝ)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin 3)} (hW : ProbabilityTheory.IsStandardBrownianVec W P)
    (hW_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω))
    {M₀ X₀ : Ω → EuclideanSpace ℝ (Fin 3)} (hM₀ : Measurable[ℱ 0] M₀) (hX₀ : Measurable[ℱ 0] X₀) :
    let σ : Matrix (Fin 3) (Fin 3) ℝ := (√(2 * D)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ∃ (M X : ℝ → Ω → EuclideanSpace ℝ (Fin 3)),
      (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      ProbabilityTheory.IsGlobalAdditiveSDESolution ℱ (fefpDrift τ U H c cd k) σ W M₀ M ∧
      (∀ M', ProbabilityTheory.IsGlobalAdditiveSDESolution ℱ (fefpDrift τ U H c cd k) σ W M₀ M' →
        ∀ t : ℝ, 0 ≤ t → ∀ ω, M' t ω = M t ω) ∧
      (∀ ω, Continuous (fun t ↦ X t ω)) ∧
      StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ X (t : ℝ) ω) ∧
      (∀ ω t, X t ω = X₀ ω + ∫ s in (0 : ℝ)..t, M s ω) ∧
      (∀ ω t, HasDerivAt (fun s ↦ X s ω) (M t ω) t) ∧
      (∀ X' : ℝ → Ω → EuclideanSpace ℝ (Fin 3), (∀ ω, X' 0 ω = X₀ ω) →
        (∀ ω, ContinuousOn (fun t ↦ X' t ω) (Set.Ici 0)) →
        (∀ ω t, 0 < t → HasDerivAt (fun s ↦ X' s ω) (M t ω) t) →
        ∀ t : ℝ, 0 ≤ t → ∀ ω, X' t ω = X t ω) := by
  intro σ
  have hA := isLocLipschitzCoerciveDrift_fefpDrift_of_cases hτ U H c k hstab
  obtain ⟨M, hM_cont, hM_sol, hM_uniq⟩ :=
    ProbabilityTheory.existsUnique_isGlobalAdditiveSDESolution hA σ hW hW_adap hM₀
  let X : ℝ → Ω → EuclideanSpace ℝ (Fin 3) := fun t ω ↦ X₀ ω + ∫ s in (0 : ℝ)..t, M s ω
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ (hM_cont ω).intervalIntegrable a b) 0)
  have hM_prog : IsStronglyProgressive ℱ (fun (t : ℝ≥0) ω ↦ M (t : ℝ) ω) := by
    have hM_ad := (ProbabilityTheory.isGlobalAdditiveSDESolution_iff.mp hM_sol).1
    exact hM_ad.isStronglyProgressive_of_isRightContinuous fun ω ↦
      ((hM_cont ω).comp NNReal.continuous_coe).isRightContinuous
  have hX_adap : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦ X (t : ℝ) ω) := fun t ↦ by
    have hint_eq : (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), M (s.toNNReal : ℝ) ω) =
        fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), M s ω := funext fun ω ↦
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le t.coe_nonneg] at hs; simp [Real.coe_toNNReal s hs.1]
    have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), M s ω) :=
      hint_eq ▸ hM_prog.stronglyAdapted_timeIntegral t
    exact (hX₀.stronglyMeasurable.mono (ℱ.mono (bot_le : (0 : ℝ≥0) ≤ t))).add hsm
  have hX_deriv : ∀ ω t, HasDerivAt (fun s ↦ X s ω) (M t ω) t := fun ω t ↦
    ((hM_cont ω).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (X₀ ω)
  refine ⟨M, X, hM_cont, hM_sol, hM_uniq, hX_cont, hX_adap, fun _ _ ↦ rfl, hX_deriv,
    fun X' hX'0 hX'c hX'd t ht ω ↦ eq_of_hasDerivAt_eq_of_zero_eq
      (by simp [X, hX'0 ω]) (hX'c ω) (hX_cont ω).continuousOn (hX'd ω)
      (fun s _ ↦ hX_deriv ω s) ht⟩

/-- **Repaired Khasminskii Lyapunov generator bound** (`main.tex:689–696`): under `0 < τ` and
either `0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1` or `c = 0 ∧ cd = 0`, for any diffusion
constant `D : ℝ` there exists `a > 0` such that the generator `L V = A · ∇V + D ΔV` on the shifted
quadratic Lyapunov function `V(v) = 1 + ‖v - U‖²` satisfies `L V(v) ≤ a V(v)` for all `v ∈ ℝ³`. -/
theorem exists_khasminskii_lyapunov_bound_fefpDrift {ι : Type*} [Fintype ι] {τ cd : ℝ} (hτ : 0 < τ)
    (U : EuclideanSpace ℝ (Fin 3)) (H : ι → MvPolynomial (Fin 3) ℝ) (c : ι → ℝ) (k : ℕ)
    (hstab : (0 < cd ∧ ∀ α, (H α).totalDegree ≤ 2 * k + 1) ∨ (c = 0 ∧ cd = 0)) (D : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      ProbabilityTheory.addNoiseGenerator (fefpDrift τ U H c cd k) D
        (fun z ↦ 1 + ‖z - U‖ ^ 2) v ≤ a * (1 + ‖v - U‖ ^ 2) := by
  rcases hstab with ⟨hcd, hdeg⟩ | ⟨rfl, rfl⟩
  · obtain ⟨C₁, _, hdiss⟩ := inner_fefpDrift_le hτ hcd U H c k hdeg
    exact ProbabilityTheory.exists_addNoiseGenerator_le_of_superlinearDissipative
      (fefpDrift τ U H c cd k) D U (mul_pos hcd (by positivity)).le hdiss
  · refine ProbabilityTheory.exists_addNoiseGenerator_le_of_superlinearDissipative
      (fefpDrift τ U H 0 0 k) D U (p := 2) (c₀ := τ⁻¹) (C₁ := 0) (inv_nonneg.mpr hτ.le) fun z ↦ ?_
    rw [fefpDrift_zero_coeffs, linearFpDrift_def, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith

end Theorem44Repaired

/-! ### 3. Source discrepancy counterexamples (`main.tex:598, 695`) -/

section ErrataCounterexamples

private lemma fefpDrift_quartic_cd_zero (τ cφ : ℝ) (k : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    fefpDrift τ 0 (fun _ : Unit ↦ radialEvenPoly 2) (fun _ ↦ cφ) 0 k v =
      (4 * cφ * ‖v‖ ^ 2 - τ⁻¹) • v := by
  rw [fefpDrift_def]; dsimp only
  rw [linearFpDrift_def, fefpGradPotential_def]; dsimp only
  rw [sub_zero, zero_smul, sub_zero, Finset.univ_unique, Finset.sum_singleton,
    polyGrad_radialEvenPoly_succ 1, smul_smul]
  push_cast
  rw [show (2 * 1 + 2 : ℝ) = 4 by norm_num, ← add_smul]
  congr 1; ring

/-- The quartic radial polynomial `radialEvenPoly 2` has total degree at most `4 = 2 * 2`, so it
belongs to the degree-`2k` basis family for every `k ≥ 2` (in particular for the 3D heat-flux model
`k = 2`, `main.tex:714`). -/
theorem totalDegree_radialEvenPoly_two_le : (radialEvenPoly 2).totalDegree ≤ 4 := by
  rw [radialEvenPoly_def]
  refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
  have hx : ∀ i : Fin 3, ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
    fun i ↦ (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  have hsum : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 := by
    rw [Fin.sum_univ_three]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hx 0) (hx 1))) (hx 2))
  omega

/-- **Erratum A (pathwise blowup when `c_d = 0`, `main.tex:598`)**: with `c_d = 0` and a single
quartic radial mode `H () = radialEvenPoly 2` (`‖v‖⁴`) with positive coefficient `c_φ > 0`, for
every continuous driving path `w` on `[0, ∞)` (both deterministic `D = 0` and any Brownian sample
path with `D > 0`), there exists an initial velocity `v₀` admitting no global solution on `[0, ∞)`.
Holds for every `k : ℕ` (including `k = 2`, where `deg H = 4 = 2k`). -/
theorem not_exists_solvesGlobalAdditivePath_fefpDrift_cd_zero {τ cφ : ℝ} (hτ : 0 < τ)
    (hcφ : 0 < cφ) (k : ℕ) {w : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hw : ContinuousOn w (Set.Ici 0)) :
    ∃ v₀ : EuclideanSpace ℝ (Fin 3),
      ¬ ∃ M : ℝ → EuclideanSpace ℝ (Fin 3),
        ProbabilityTheory.SolvesGlobalAdditivePath
          (fefpDrift τ 0 (fun _ : Unit ↦ radialEvenPoly 2) (fun _ ↦ cφ) 0 k) w v₀ M := by
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fefpDrift τ 0 (fun _ : Unit ↦ radialEvenPoly 2) (fun _ ↦ cφ) 0 k
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ w t - w 0
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    (hw.mono Icc_subset_Ici_self).sub continuousOn_const
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hu_cont
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hu_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ ≤ B := fun t ht ↦ (hB₀ t ht).trans (le_max_left _ _)
  let R₀ : ℝ := max (2 * B + 1) (max (√(2 / (cφ * τ)) + 1) (√(2 / cφ) + 1))
  have hR₀_B : 2 * B + 1 ≤ R₀ := le_max_left _ _
  have hR₀_τ : √(2 / (cφ * τ)) + 1 ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₀_c : √(2 / cφ) + 1 ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₀_pos : 0 < R₀ := by linarith
  have hinner_ge : ∀ y z : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖y‖ → ‖z‖ ≤ B →
      (cφ / 4) * (‖y‖ ^ 2) ^ 2 ≤ inner ℝ (A (y + z)) y := fun y z hy hz ↦ by
    have hz_half : ‖z‖ ≤ ‖y‖ / 2 := by linarith
    have hnorm_v : ‖y‖ / 2 ≤ ‖y + z‖ := by
      have htri := norm_add_le (y + z) (-z)
      rw [add_neg_cancel_right, norm_neg] at htri; linarith
    have hnorm_v_sq : ‖y‖ ^ 2 / 4 ≤ ‖y + z‖ ^ 2 := by
      nlinarith [norm_nonneg y, norm_nonneg (y + z)]
    have hyv : ‖y‖ ^ 2 / 2 ≤ inner ℝ (y + z) y := by
      rw [inner_add_left, real_inner_self_eq_norm_sq]
      have hcs := real_inner_le_norm (-z) y
      rw [inner_neg_left, norm_neg] at hcs
      nlinarith [norm_nonneg y]
    have hR₀_sq_τ : 2 / (cφ * τ) ≤ R₀ ^ 2 := by
      have h1 : √(2 / (cφ * τ)) ≤ R₀ := by linarith
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 / (cφ * τ))]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (2 / (cφ * τ))]) h1
    have hcoeff : 2 * cφ * ‖y + z‖ ^ 2 ≤ 4 * cφ * ‖y + z‖ ^ 2 - τ⁻¹ := by
      have hmul : 2 / (cφ * τ) ≤ ‖y‖ ^ 2 :=
        hR₀_sq_τ.trans (sq_le_sq' (by linarith [norm_nonneg y]) hy)
      have hinv : τ⁻¹ ≤ cφ * (‖y‖ ^ 2 / 2) := by
        have h2 : 2 ≤ ‖y‖ ^ 2 * (cφ * τ) := (div_le_iff₀ (mul_pos hcφ hτ)).mp hmul
        have h3 : 1 ≤ τ * (cφ * (‖y‖ ^ 2 / 2)) := by linarith
        exact (inv_le_iff_one_le_mul₀' hτ).mpr h3
      nlinarith
    have hA_eq : A (y + z) = (4 * cφ * ‖y + z‖ ^ 2 - τ⁻¹) • (y + z) :=
      fefpDrift_quartic_cd_zero τ cφ k (y + z)
    rw [hA_eq, inner_smul_left, RCLike.conj_to_real]
    have hstep1 : (2 * cφ * ‖y + z‖ ^ 2) * (‖y‖ ^ 2 / 2) ≤
        (4 * cφ * ‖y + z‖ ^ 2 - τ⁻¹) * inner ℝ (y + z) y :=
      mul_le_mul hcoeff hyv (by positivity) (by nlinarith [sq_nonneg ‖y + z‖])
    have hstep2 : (cφ / 4) * (‖y‖ ^ 2) ^ 2 ≤ (2 * cφ * ‖y + z‖ ^ 2) * (‖y‖ ^ 2 / 2) := by
      nlinarith [mul_nonneg hcφ.le (sq_nonneg ‖y‖)]
    linarith
  let v₀ : EuclideanSpace ℝ (Fin 3) := (R₀ + 1) • EuclideanSpace.single 0 1
  have hv₀_norm : ‖v₀‖ = R₀ + 1 := by
    simp [v₀, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ R₀ + 1)]
  refine ⟨v₀, ?_⟩
  rintro ⟨M, hM⟩
  have hA_cont : Continuous A := (contDiff_fefpDrift τ 0 _ _ 0 k (m := 1)).continuous
  let M_ext : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ M (max 0 s)
  have hM_ext_cont : Continuous M_ext :=
    hM.continuousOn.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ v₀ + ∫ s in (0 : ℝ)..t, A (M_ext s)
  have hy_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t + u t = M t := fun t ht ↦ by
    have hcongr : ∫ s in (0 : ℝ)..t, A (M_ext s) = ∫ s in (0 : ℝ)..t, A (M s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; simp [M_ext, max_eq_right hs.1]
    have hMt := hM.eq_integral ht.1
    dsimp only [y, u]; rw [hcongr]; rw [hMt]
  have hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y (A (y t + u t)) t := fun t ht ↦ by
    have hd : HasDerivAt y (A (M_ext t)) t :=
      ((hA_cont.comp hM_ext_cont).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add v₀
    have heq : M_ext t = y t + u t := by dsimp only [M_ext]; rw [max_eq_right ht.1, hy_eq t ht]
    rwa [heq] at hd
  let g : ℝ → ℝ := fun t ↦ ‖y t‖ ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ (hA_cont.comp hM_ext_cont).intervalIntegrable a b) 0)).norm.pow 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (2 * inner ℝ (A (y t + u t)) (y t)) t :=
    fun t ht ↦ by
      simpa only [real_inner_comm (y t)] using (hy_deriv t ht).norm_sq
  have hg0 : g 0 = (R₀ + 1) ^ 2 := by simp [g, y, hv₀_norm]
  have hg_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, R₀ ^ 2 ≤ g t := by
    let E : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | g t ≤ R₀ ^ 2}
    have hE_empty : ¬ E.Nonempty := fun hne ↦ by
      have hE_bdd : BddBelow E := ⟨0, fun _ ht ↦ ht.1.1⟩
      let t₁ : ℝ := sInf E
      have ht₁_mem : t₁ ∈ E :=
        (isClosed_Icc.inter (isClosed_le hg_cont continuous_const)).csInf_mem hne hE_bdd
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
        have hle := ht₁_mem.2; rw [← h0, hg0] at hle; nlinarith
      have hgt : ∀ s ∈ Set.Ico (0 : ℝ) t₁, R₀ ^ 2 < g s := fun s hs ↦ by
        by_contra! hle
        exact (notMem_of_lt_csInf hs.2 hE_bdd) ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hle⟩
      have hge_Icc : ∀ s ∈ Set.Icc (0 : ℝ) t₁, R₀ ^ 2 ≤ g s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact (isClosed_le continuous_const hg_cont).closure_subset_iff.mpr
            (fun r hr ↦ (hgt r hr).le)
            (by rw [closure_Ico ht₁_pos.ne]; exact ⟨ht₁_pos.le, le_rfl⟩)
        · exact (hgt s ⟨hs.1, hlt⟩).le
      have hmono : MonotoneOn g (Set.Icc 0 t₁) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁)
          hg_cont.continuousOn
          (fun s hs ↦ (hg_deriv s ⟨(interior_subset hs).1,
            (interior_subset hs).2.trans ht₁_mem.1.2⟩).hasDerivWithinAt)
          (fun s hs ↦ by
            have hsIcc := interior_subset hs
            have hny : R₀ ≤ ‖y s‖ := le_of_sq_le_sq (hge_Icc s hsIcc) (norm_nonneg _)
            have hin := hinner_ge (y s) (u s) hny (hu_bd s ⟨hsIcc.1, hsIcc.2.trans ht₁_mem.1.2⟩)
            nlinarith [sq_nonneg (‖y s‖ ^ 2)])
      have h0le := hmono ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
      have hle := ht₁_mem.2
      rw [hg0] at h0le; nlinarith
    intro t ht; by_contra! hlt; exact hE_empty ⟨t, ht, hlt.le⟩
  let G : ℝ → ℝ := fun t ↦ (g t)⁻¹ + (cφ / 2) * t
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (-(2 * inner ℝ (A (y t + u t)) (y t)) / g t ^ 2 + cφ / 2) t := fun t ht ↦ by
    have hg_pos : 0 < g t := (sq_pos_of_pos hR₀_pos).trans_le (hg_ge t ht)
    have h1 := (hg_deriv t ht).inv hg_pos.ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ (cφ / 2) * s) (cφ / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (cφ / 2)
    exact h1.add h2
  have hG_anti : AntitoneOn G (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have htIcc := interior_subset ht
        have hg_pos : 0 < g t := (sq_pos_of_pos hR₀_pos).trans_le (hg_ge t htIcc)
        have hny : R₀ ≤ ‖y t‖ := le_of_sq_le_sq (hg_ge t htIcc) (norm_nonneg _)
        have hin := hinner_ge (y t) (u t) hny (hu_bd t htIcc)
        have hrew : -(2 * inner ℝ (A (y t + u t)) (y t)) / g t ^ 2 + cφ / 2 =
            (-(2 * inner ℝ (A (y t + u t)) (y t)) + cφ / 2 * g t ^ 2) / g t ^ 2 := by
          field_simp [hg_pos.ne']
        rw [hrew]
        exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [g]; linarith) (sq_nonneg (g t)))
  have hG1_le : G 1 ≤ G 0 := hG_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg1_pos : 0 < g 1 := (sq_pos_of_pos hR₀_pos).trans_le (hg_ge 1 ⟨zero_le_one, le_rfl⟩)
  have hG0_lt : ((R₀ + 1) ^ 2)⁻¹ < cφ / 2 := by
    have hR₀_sq_c : 2 / cφ < (R₀ + 1) ^ 2 := by
      have h1 : √(2 / cφ) < R₀ + 1 := by linarith
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 / cφ)]
      exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / cφ)]) h1
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    have h2 : 2 < (R₀ + 1) ^ 2 * cφ := (div_lt_iff₀ hcφ).mp hR₀_sq_c
    linarith
  have hinv1_pos : 0 < (g 1)⁻¹ := inv_pos.mpr hg1_pos
  dsimp only [G] at hG1_le
  rw [hg0] at hG1_le
  linarith

/-- **Erratum A (filtered SDE nonexistence when `c_d = 0`, `main.tex:598`)**: on any nonempty
filtered probability space carrying a 3D standard Brownian motion `W` and any diffusion constant
`D : ℝ` (including both `D = 0` and `D > 0`), with `c_d = 0` and a quartic radial mode with
`c_φ > 0`, there exists a deterministic initial velocity `v₀` admitting no global filtered SDE
solution. -/
theorem not_exists_isGlobalAdditiveSDESolution_fefpDrift_cd_zero {Ω : Type*} [Nonempty Ω]
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {τ cφ : ℝ} (hτ : 0 < τ)
    (hcφ : 0 < cφ) (k : ℕ) (D : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin 3)}
    (hW : ProbabilityTheory.IsStandardBrownianVec W P) :
    ∃ v₀ : EuclideanSpace ℝ (Fin 3),
      ¬ ∃ M : ℝ → Ω → EuclideanSpace ℝ (Fin 3),
        ProbabilityTheory.IsGlobalAdditiveSDESolution ℱ
          (fefpDrift τ 0 (fun _ : Unit ↦ radialEvenPoly 2) (fun _ ↦ cφ) 0 k)
          ((√(2 * D)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) W (fun _ ↦ v₀) M := by
  let ω₀ : Ω := Classical.arbitrary Ω
  let σ : Matrix (Fin 3) (Fin 3) ℝ := (√(2 * D)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hw_cont : Continuous (fun s ↦ Matrix.toEuclideanLin σ (W s ω₀)) :=
    (Matrix.toEuclideanLin σ).continuous_of_finiteDimensional.comp (hW.continuous_path ω₀)
  obtain ⟨v₀, hno⟩ :=
    not_exists_solvesGlobalAdditivePath_fefpDrift_cd_zero hτ hcφ k hw_cont.continuousOn
  exact ⟨v₀, fun ⟨M, hM⟩ ↦ hno ⟨fun s ↦ M s ω₀, hM.toSolvesGlobalAdditivePath hW.init_zero ω₀⟩⟩

/-- **Non-Maxwellian velocity density with vanishing stabilization coefficient `c_d[f] = 0`**:
a symmetric bimodal mixture of two shifted Gaussians of variance `2/3` centered at `±e₀` satisfies
`IsVelocityProbDensity f`, `meanVel f = 0`, `thetaParam f = 1`, and
`centralMoment 0 2 f = centralMoment 0 2 stdGaussian3D`, hence
`stabCoeff ε₀ θ₀ 2 f stdGaussian3D = 0`, even though `f ≠ stdGaussian3D`. -/
theorem exists_nonMaxwellian_stabCoeff_eq_zero (ε₀ θ₀ : ℝ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsVelocityProbDensity f ∧ meanVel f = 0 ∧ thetaParam f = 1 ∧
      centralMoment 0 2 f = centralMoment 0 2 stdGaussian3D ∧
      stabCoeff ε₀ θ₀ 2 f stdGaussian3D = 0 ∧ f ≠ stdGaussian3D := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hθ : (0 : ℝ) < 2 / 3 := by norm_num
  let g₁ := maxwellBoltzmann3D 1 e₀ (2 / 3)
  let g₂ := maxwellBoltzmann3D 1 (-e₀) (2 / 3)
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (1 / 2 : ℝ) * g₁ v + (1 / 2 : ℝ) * g₂ v
  have hg₁_int : Integrable g₁ := integrable_maxwellBoltzmann3D 1 e₀ hθ
  have hg₂_int : Integrable g₂ := integrable_maxwellBoltzmann3D 1 (-e₀) hθ
  have hf_meas : Measurable f :=
    ((contDiff_maxwellBoltzmann3D 1 e₀ hθ (m := 1)).continuous.const_mul _ |>.add
      ((contDiff_maxwellBoltzmann3D 1 (-e₀) hθ (m := 1)).continuous.const_mul _)).measurable
  have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ by
    dsimp only [f]
    exact add_nonneg (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one hθ e₀ v))
      (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one hθ (-e₀) v))
  have hf_gas : ∫ v, f v = 1 := by
    dsimp only [f]
    rw [integral_add (hg₁_int.const_mul _) (hg₂_int.const_mul _), integral_const_mul,
      integral_const_mul, ← gasDensity_def, ← gasDensity_def,
      gasDensity_maxwellBoltzmann3D 1 e₀ hθ, gasDensity_maxwellBoltzmann3D 1 (-e₀) hθ]
    norm_num
  have hf_even : ∀ v, f (-v) = f v := fun v ↦ by
    dsimp only [f, g₁, g₂]
    simp only [maxwellBoltzmann3D_apply]
    have h1 : ‖-v - e₀‖ = ‖v - -e₀‖ := by rw [← norm_neg (-v - e₀)]; congr 1; abel
    have h2 : ‖-v - -e₀‖ = ‖v - e₀‖ := by rw [← norm_neg (-v - -e₀)]; congr 1; abel
    rw [h1, h2, add_comm]
  have hf_mean : meanVel f = 0 := by
    rw [meanVel_def, gasDensity_def, hf_gas, inv_one, one_smul]
    let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
    have hneg : (∫ v, f v • v) = -(∫ v, f v • v) := by
      conv_lhs => rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv)
        (fun v ↦ f v • v)]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
        simp [e, hf_even v])).trans (integral_neg _)
    have h2 : (2 : ℝ) • (∫ v, f v • v) = 0 := by
      rw [two_smul]; conv_rhs => rw [← add_neg_cancel (∫ v, f v • v)]
      rw [← hneg]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hshift_m2 : ∀ U : EuclideanSpace ℝ (Fin 3), ‖U‖ = 1 →
      ∫ v, ‖v‖ ^ 2 * maxwellBoltzmann3D 1 U (2 / 3) v = 3 := fun U hU ↦ by
    have htr : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * maxwellBoltzmann3D 1 U (2 / 3) v) =
        ∫ w : EuclideanSpace ℝ (Fin 3),
          (‖w‖ ^ 2 * InformationTheory.isotropicGaussianPDF (2 / 3) w +
            InformationTheory.isotropicGaussianPDF (2 / 3) w) +
          (2 * inner ℝ w U) * InformationTheory.isotropicGaussianPDF (2 / 3) w := by
      rw [← (measurePreserving_add_right volume U).integral_comp'
        (f := MeasurableEquiv.addRight U)
        (fun v ↦ ‖v‖ ^ 2 * maxwellBoltzmann3D 1 U (2 / 3) v)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      change ‖w + U‖ ^ 2 * maxwellBoltzmann3D 1 U (2 / 3) (w + U) = _
      rw [maxwellBoltzmann3D_eq_const_mul_isotropicGaussianPDF hθ, add_sub_cancel_right, one_mul,
        norm_add_sq_real, hU, one_pow]
      ring
    have hodd : ∫ w : EuclideanSpace ℝ (Fin 3),
        (2 * inner ℝ w U) * InformationTheory.isotropicGaussianPDF (2 / 3) w = 0 := by
      let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
      have hneg : (∫ w, (2 * inner ℝ w U) * InformationTheory.isotropicGaussianPDF (2 / 3) w) =
          -(∫ w, (2 * inner ℝ w U) * InformationTheory.isotropicGaussianPDF (2 / 3) w) := by
        conv_lhs => rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv)]
        exact (integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          simp [e])).trans (integral_neg _)
      linarith
    have hi1 := InformationTheory.integrable_norm_sq_mul_isotropicGaussianPDF
      (E := EuclideanSpace ℝ (Fin 3)) (2 / 3)
    have hi2 := InformationTheory.integrable_isotropicGaussianPDF
      (E := EuclideanSpace ℝ (Fin 3)) (2 / 3)
    have hi3 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (2 * inner ℝ w U) * InformationTheory.isotropicGaussianPDF (2 / 3) w) := by
      refine ((hi1.add hi2).const_mul 2).mono'
        (((continuous_id.inner continuous_const).const_mul 2).mul
          (InformationTheory.contDiff_isotropicGaussianPDF (2 / 3) (k := 1)).continuous
        ).aestronglyMeasurable (Filter.Eventually.of_forall fun w ↦ ?_)
      have hcs := real_inner_le_norm w U
      have hcs' := real_inner_le_norm (-w) U
      rw [inner_neg_left, norm_neg] at hcs'
      rw [hU, mul_one] at hcs hcs'
      have habs : |inner ℝ w U| ≤ ‖w‖ := abs_le.mpr ⟨by linarith, hcs⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg _ w)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖w‖ - 1), InformationTheory.isotropicGaussianPDF_nonneg (2 / 3) w]
    rw [htr, integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2, hodd, add_zero,
      ← InformationTheory.densitySecondMoment_def,
      InformationTheory.densitySecondMoment_isotropicGaussianPDF hθ,
      InformationTheory.integral_isotropicGaussianPDF hθ, finrank_euclideanSpace_fin]
    norm_num
  have hf_m2 : ∫ v, ‖v‖ ^ 2 * f v = 3 := by
    have heq : (fun v ↦ ‖v‖ ^ 2 * f v) = fun v ↦
        (1 / 2 : ℝ) * (‖v‖ ^ 2 * g₁ v) + (1 / 2 : ℝ) * (‖v‖ ^ 2 * g₂ v) :=
      funext fun v ↦ by dsimp only [f]; ring
    rw [heq, integral_add ((integrable_norm_sq_mul_maxwellBoltzmann3D 1 e₀ hθ).const_mul _)
        ((integrable_norm_sq_mul_maxwellBoltzmann3D 1 (-e₀) hθ).const_mul _),
      integral_const_mul, integral_const_mul, hshift_m2 e₀ he₀_norm,
      hshift_m2 (-e₀) (by rw [norm_neg, he₀_norm])]
    norm_num
  have hcm_f : centralMoment 0 2 f = 3 := by
    rw [centralMoment_def, hf_mean]
    simpa only [sub_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul] using hf_m2
  have hcm_std : centralMoment 0 2 stdGaussian3D = 3 := by
    rw [centralMoment_def, meanVel_stdGaussian3D]
    have hth := thetaParam_stdGaussian3D
    rw [thetaParam_def, meanVel_stdGaussian3D, gasDensity_stdGaussian3D] at hth
    simp only [sub_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one] at hth ⊢
    linarith
  have hne : f ≠ stdGaussian3D := fun heq ↦ by
    have h0 : f 0 = stdGaussian3D 0 := congrFun heq 0
    have hf0 : f 0 = (2 * Real.pi * (2 / 3 : ℝ)) ^ (-(3 : ℝ) / 2) * Real.exp (-(3 / 4 : ℝ)) := by
      dsimp only [f, g₁, g₂]
      simp only [maxwellBoltzmann3D_apply, zero_sub, norm_neg, he₀_norm, one_pow, one_mul]
      ring_nf
    have hs0 : stdGaussian3D 0 = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
      simp [stdGaussian3D_def]
    rw [hf0, hs0] at h0
    have hpi_pos : 0 < (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by positivity
    have hfac : (2 * Real.pi * (2 / 3 : ℝ)) ^ (-(3 : ℝ) / 2) =
        (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (2 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [neg_div, Real.mul_rpow (by positivity) (by positivity)]
    rw [hfac, mul_assoc] at h0
    have hratio : (2 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 / 4 : ℝ)) = 1 :=
      mul_left_cancel₀ hpi_pos.ne' (by linarith)
    have hsq : ((2 / 3 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-(3 / 4 : ℝ))) ^ 2 = 1 := by
      rw [hratio, one_pow]
    have hpow2 : ((2 / 3 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 27 / 8 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / 3),
        show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
      norm_num
    have hexp2 : (Real.exp (-(3 / 4 : ℝ))) ^ 2 = (Real.exp (3 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
    rw [mul_pow, hpow2, hexp2] at hsq
    have hexp_eq : Real.exp (3 / 2 : ℝ) = 27 / 8 := by
      have hpos : Real.exp (3 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hpos] at hsq; linarith
    have hlb : (29 / 8 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    linarith
  refine ⟨f, (isVelocityProbDensity_iff f).mpr ⟨hf_meas, hf_nn, hf_gas⟩, hf_mean, ?_,
    by rw [hcm_f, hcm_std], ?_, hne⟩
  · rw [thetaParam_def, hf_mean, gasDensity_def, hf_gas]
    simp only [sub_zero, mul_one]; rw [hf_m2]; norm_num
  · rw [stabCoeff_apply, hcm_f, hcm_std, sub_self]; simp

private lemma gradient_norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) v = (2 : ℝ) • v := by
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
    refine ((hasFDerivAt_id v).norm_sq).congr_fderiv ?_
    ext y; simp [two_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (innerSL ℝ v) = v := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective; ext y; simp
  rw [gradient, hfd.fderiv, map_smul, hdual]

private lemma gradient_one_add_norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2) v = (2 : ℝ) • v := by
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ v) v := by
    refine (((hasFDerivAt_id v).norm_sq).const_add (1 : ℝ)).congr_fderiv ?_
    ext y; simp [two_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (innerSL ℝ v) = v := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective; ext y; simp
  rw [gradient, hfd.fderiv, map_smul, hdual]

private lemma laplacian_norm_sq_3d (v : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) v = 6 := by
  rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num

private lemma laplacian_one_add_norm_sq_3d (v : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2) v = 6 := by
  have hc2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) v :=
    (contDiff_id.norm_sq ℝ).contDiffAt
  rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2) =
      (fun _ ↦ (1 : ℝ)) + fun z ↦ ‖z‖ ^ 2 from rfl, contDiffAt_const.laplacian_add hc2]
  have hconst : Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) v = 0 := by rw [laplacian_const]; rfl
  rw [hconst, zero_add, laplacian_norm_sq_3d]

/-- **Erratum B.1 (`main.tex:695`: literal generator inequality fails at the origin)**: with
`V(v) = ‖v‖²`, at `v = 0` the literal inequality `-A(0)·∇V(0) + √(2θ/τ) ΔV(0) ≤ a V(0)` evaluates
to `6 √(2θ/τ) ≤ 0`, which is false for every drift `A`, every `a : ℝ`, and all `θ > 0, τ > 0`. -/
theorem source_generator_eq_fails_at_origin
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ)
    (a : ℝ) :
    ¬ (-inner ℝ (A 0) (∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) 0) +
        √(2 * θ / τ) * Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) 0 ≤
      a * ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) := by
  rw [gradient_norm_sq_eq, smul_zero, inner_zero_right, neg_zero, zero_add, laplacian_norm_sq_3d,
    norm_zero, zero_pow two_ne_zero, mul_zero]
  have hpos : 0 < √(2 * θ / τ) * 6 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  linarith

/-- **Erratum B.2 (`main.tex:695`: wrong drift sign `-A · ∇V` diverges to `+∞`)**: even after
shifting the Lyapunov function to `V(v) = 1 + ‖v‖²`, for the stabilized drift
`A = fefpDrift τ 0 H 0 cd (k + 1)` (`0 < τ`, `0 < cd`, in particular `k = 0` giving stabilization
`k + 1 = 1`), the literal `-A(v)·∇V(v) + √(2θ/τ) ΔV(v)` grows as `‖v‖^{2k+4}` and violates
`≤ a V(v)` for every `θ, a : ℝ`. -/
theorem source_generator_eq_wrong_drift_sign {ι : Type*} [Fintype ι] {τ cd : ℝ} (hτ : 0 < τ)
    (hcd : 0 < cd) (θ : ℝ) (H : ι → MvPolynomial (Fin 3) ℝ) (k : ℕ) (a : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      a * (1 + ‖v‖ ^ 2) <
        -inner ℝ (fefpDrift τ 0 H 0 cd (k + 1) v)
            (∇ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2) v) +
          √(2 * θ / τ) * Δ (fun z : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) + ‖z‖ ^ 2) v := by
  let R : ℝ := max 1 (√(|a| / cd) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let v : EuclideanSpace ℝ (Fin 3) := R • EuclideanSpace.single 0 1
  have hv_norm : ‖v‖ = R := by simp [v, norm_smul, Real.norm_of_nonneg hR_pos.le]
  refine ⟨v, ?_⟩
  have hA : fefpDrift τ 0 H 0 cd (k + 1) v =
      (-(τ⁻¹) - cd * ((2 * (k + 1) + 2 : ℝ) * ‖v‖ ^ (2 * (k + 1)))) • v := by
    rw [fefpDrift_def]; dsimp only
    rw [linearFpDrift_def, sub_zero,
      show fefpGradPotential H 0 0 v = 0 by ext i; simp [fefpGradPotential_apply],
      add_zero, polyGrad_radialEvenPoly_succ,
      show cd • ((2 * ((k + 1 : ℕ) : ℝ) + 2) * ‖v‖ ^ (2 * (k + 1))) • v =
          (cd * ((2 * ((k : ℝ) + 1) + 2) * ‖v‖ ^ (2 * (k + 1)))) • v by
        rw [smul_smul]; push_cast; rfl,
      ← sub_smul]
  rw [hA, gradient_one_add_norm_sq_eq, laplacian_one_add_norm_sq_3d, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm]
  have hpow_ge : R ^ 2 ≤ R ^ (2 * (k + 1)) := pow_le_pow_right₀ hR1 (by omega)
  have hR_sq_gt : |a| / cd < R ^ 2 := by
    have h1 : √(|a| / cd) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [← Real.sq_sqrt (by positivity : 0 ≤ |a| / cd)]
    exact sq_lt_sq' (by linarith [Real.sqrt_nonneg (|a| / cd)]) h1
  have hcdR : |a| < R ^ 2 * cd := (div_lt_iff₀ hcd).mp hR_sq_gt
  have hlead : 2 * |a| * R ^ 2 < cd * (2 * (k + 1) + 2 : ℝ) * R ^ (2 * (k + 1)) * 2 * R ^ 2 := by
    have h4 : (4 : ℝ) ≤ (2 * (k + 1) + 2 : ℝ) := by linarith
    have hstep1 : 2 * |a| * R ^ 2 < 2 * (cd * R ^ 2) * R ^ 2 := by nlinarith [sq_pos_of_pos hR_pos]
    have hstep2 : 2 * (cd * R ^ 2) * R ^ 2 ≤
        cd * (2 * (k + 1) + 2 : ℝ) * R ^ (2 * (k + 1)) * 2 * R ^ 2 := by
      have h1 : 2 * (cd * R ^ 2) ≤ cd * (2 * (k + 1) + 2 : ℝ) * R ^ (2 * (k + 1)) * 2 := by
        have hmul : cd * R ^ 2 ≤ cd * R ^ (2 * (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow_ge hcd.le
        nlinarith [mul_nonneg hcd.le (pow_nonneg hR_pos.le (2 * (k + 1)))]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
    linarith
  have ha_le : a * (1 + R ^ 2) ≤ 2 * |a| * R ^ 2 := by
    have h1 : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    have h2 : a * (1 + R ^ 2) ≤ |a| * (1 + R ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (by positivity)
    nlinarith [abs_nonneg a]
  have hlin_nn : 0 ≤ τ⁻¹ * 2 * R ^ 2 := by positivity
  have hdiff_nn : 0 ≤ √(2 * θ / τ) * 6 := by positivity
  linarith

end ErrataCounterexamples

end Papers.arxiv_2509_06610
