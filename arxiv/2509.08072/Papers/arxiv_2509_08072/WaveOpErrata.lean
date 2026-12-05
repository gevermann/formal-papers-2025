module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_08072.Defs
public import Papers.arxiv_2509_08072.WaveOperators

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples for Wave-Operator Convergence Rate and Intertwining (`arXiv:2509.08072v1`)

Explicit Lean 4 counterexamples (under standard Lean axioms) for two literal discrepancies in
the compiled source:
1. **Wave-operator rate `(3.10)` (L675)**: $E(t, x) = \frac{\eta_0}{2}(1 + \max(t, 0))^{-5/2} e_0$
   ($\alpha = 3/2$) gives
   $\|\mathcal{W}_\infty(t)(0, 0) - \mathcal{W}_\infty^+(0, 0)\| \ge
   \frac{\eta_0}{2}(1 + t)^{-1/2}$ for $t \ge 0$, refuting $(1 + t)^{-\alpha}$ for arbitrarily
   small $\eta_0 > 0$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`.
2. **Autonomous intertwining (Lemma 3.7, L692)**: for the same $E$ at $t = 1$ and arbitrarily small
   $\eta_0 > 0$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`,
   $\mathcal{W}_\infty^+(\Phi_\infty(1)(0, 0)) \ne
   \Phi_\infty^{\mathrm{free}}(1)(\mathcal{W}_\infty^+(0, 0))$.

## Main declarations

- `counterexampleField`, `isDecayingForceField_counterexampleField`: spatially constant decaying
  force-field family.
- `norm_finiteWaveOp_sub_limitingWaveOp_counterexample`, `not_uniform_waveOp_rate_three_halves`:
  explicit $(1 + t)^{-1/2}$ lower bound and refutation of the literal $(1 + t)^{-\alpha}$ rate
  for arbitrarily small $\eta_0$.
- `limitingWaveOp_charFlow_snd_sub_freeFlow_eq`, `limitingWaveOp_charFlow_ne_freeFlow`:
  explicit momentum discrepancy and refutation of autonomous intertwining for time-dependent $E$
  for arbitrarily small $\eta_0$.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
eq. `(3.10)` (`\label{eq: rate of convergence to the wave operator}`) and Lemma 3.7
(`\label{lemma: intertwining property of the classical wave operator}`).

## Formalization notes

Refutes literal statement discrepancies `(3.10)` (`(1+t)^{-\alpha}` vs sharp
`(1+t)^{-(\alpha-1)}`) and Lemma 3.7 (time-dependent force fields require the time-anchored wave
operator `timeAnchoredLimitingWaveOp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Counterexample Force Field for `(3.10)` and Autonomous Intertwining -/

section WaveOpCounterexamples

/-- Spatially constant decaying force field
$E(t, x) = \frac{\eta_0}{2} (1 + \max(t, 0))^{-(\alpha+1)} e_0$. -/
@[expose] def counterexampleField (α η₀ : ℝ) (t : ℝ) (_ : E3) : E3 :=
  ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1

lemma counterexampleField_def (α η₀ : ℝ) :
    counterexampleField α η₀ =
      fun t _ ↦ ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1 := rfl

@[simp, grind =] lemma counterexampleField_apply (α η₀ t : ℝ) (x : E3) :
    counterexampleField α η₀ t x =
      ((η₀ / 2) * (1 + max t 0) ^ (-(α + 1))) • EuclideanSpace.single 0 1 := rfl

private lemma continuous_one_add_max_rpow (p : ℝ) : Continuous (fun τ : ℝ ↦ (1 + max τ 0) ^ p) :=
  continuous_iff_continuousAt.mpr fun τ ↦ (Continuous.continuousAt (by fun_prop)).rpow_const
    (Or.inl (by linarith [le_max_right τ (0 : ℝ)]))

/-- `counterexampleField α η₀` satisfies `IsDecayingForceField α η₀` for every `α : ℝ` and
`η₀ ≥ 0`. -/
theorem isDecayingForceField_counterexampleField {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    IsDecayingForceField α η₀ (counterexampleField α η₀) := by
  have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 := by simp
  have hcont : Continuous (Function.uncurry (counterexampleField α η₀)) :=
    (continuous_const.mul ((continuous_one_add_max_rpow (-(α + 1))).comp continuous_fst)).smul
      continuous_const
  refine ⟨hcont, fun _ ↦ contDiff_const, (by ext ⟨t, x⟩ v; simp [counterexampleField_def] :
      (fun q : ℝ × E3 ↦ fderiv ℝ (counterexampleField α η₀ q.1) q.2) = fun _ ↦ 0) ▸
    continuous_const, fun t ht x y ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  have hrpow : 0 < (1 + t) ^ (-(α + 1)) := Real.rpow_pos_of_pos h1t _
  rw [counterexampleField_apply, norm_smul, he₀, mul_one, max_eq_left ht,
    Real.norm_of_nonneg (mul_nonneg (by linarith) hrpow.le),
    show fderiv ℝ (counterexampleField α η₀ t) y = 0 by simp [counterexampleField_def],
    norm_zero, mul_zero, add_zero, ← mul_assoc, mul_comm ((1 + t) ^ (α + 1)), mul_assoc,
    ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]; linarith

private lemma charFlow_top_counterexampleField {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) (s : ℝ) :
    let E := counterexampleField α η₀
    let g : ℝ → ℝ := fun τ ↦ (η₀ / 2) * (1 + max τ 0) ^ (-(α + 1))
    charFlow ⊤ E s 0 0 0 =
      (∫ τ in (0 : ℝ)..s, (∫ u in (0 : ℝ)..τ, g u) • EuclideanSpace.single 0 (1 : ℝ),
        (∫ τ in (0 : ℝ)..s, g τ) • EuclideanSpace.single 0 (1 : ℝ)) := by
  intro E g; have hE := isDecayingForceField_counterexampleField (α := α) hη₀
  have hg_c : Continuous g := continuous_const.mul (continuous_one_add_max_rpow (-(α + 1)))
  let γP : ℝ → E3 := fun r ↦ (∫ τ in (0 : ℝ)..r, g τ) • EuclideanSpace.single 0 1
  let γX : ℝ → E3 := fun r ↦ ∫ τ in (0 : ℝ)..r, γP τ
  have hγP_c : Continuous γP := (intervalIntegral.continuous_primitive
    (fun a b ↦ hg_c.intervalIntegrable a b) 0).smul continuous_const
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun τ ↦ (γX τ, γP τ)) (charVecField ⊤ E r (γX r, γP r)) r := fun r ↦ by
    dsimp only [E]; rw [charVecField_apply, KineticTransport.relativisticVelocity_top,
      counterexampleField_apply, max_eq_left (le_max_right r 0)]
    exact ((hγP_c.integral_hasStrictDerivAt 0 r).hasDerivAt).prodMk
      (((hg_c.integral_hasStrictDerivAt 0 r).hasDerivAt).smul_const (EuclideanSpace.single 0 1))
  have hlip : ∀ τ : ℝ, ∀ z₁ z₂ : E3 × E3,
      ‖charVecField ⊤ E τ z₁ - charVecField ⊤ E τ z₂‖ ≤ (1 : ℝ) * ‖z₁ - z₂‖ := fun _ z₁ z₂ ↦ by
    simp only [E, charVecField_apply, KineticTransport.relativisticVelocity_top,
      counterexampleField_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
      one_mul]; exact max_le (le_max_right _ _) ((norm_nonneg _).trans (le_max_left _ _))
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_charVecField ⊤ hE.continuous.continuousOn)
    hlip (by simp [γX, γP]) hderiv s).symm

private lemma finiteWaveOp_top_counterexampleField_fst {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) (t : ℝ) :
    let E := counterexampleField α η₀
    let g : ℝ → ℝ := fun τ ↦ (η₀ / 2) * (1 + max τ 0) ^ (-(α + 1))
    (finiteWaveOp ⊤ E t (0, 0)).1 =
      -(∫ τ in (0 : ℝ)..t, τ * g τ) • EuclideanSpace.single 0 1 := by
  intro E g
  have hg_c : Continuous g := continuous_const.mul (continuous_one_add_max_rpow (-(α + 1)))
  let γP : ℝ → E3 := fun r ↦ (∫ τ in (0 : ℝ)..r, g τ) • EuclideanSpace.single 0 1
  let γX : ℝ → E3 := fun r ↦ ∫ τ in (0 : ℝ)..r, γP τ
  have hγP_c : Continuous γP := (intervalIntegral.continuous_primitive
    (fun a b ↦ hg_c.intervalIntegrable a b) 0).smul continuous_const
  have hdiff : ∀ r : ℝ,
      HasDerivAt (fun s ↦ γX s - s • γP s) (-(r * g r) • EuclideanSpace.single 0 1) r := fun r ↦
    (((hγP_c.integral_hasStrictDerivAt 0 r).hasDerivAt).sub ((hasDerivAt_id r).smul
      (((hg_c.integral_hasStrictDerivAt 0 r).hasDerivAt).smul_const _))).congr_deriv (by
        simp only [id_eq, smul_smul]; module)
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun r _ ↦ hdiff r)
    (((continuous_id.mul hg_c).neg.smul continuous_const).intervalIntegrable 0 t)
  rw [show γX 0 - (0 : ℝ) • γP 0 = 0 by simp [γX], sub_zero] at hint_eq
  rw [finiteWaveOp_apply, freeFlowInv_apply, KineticTransport.relativisticVelocity_top,
    charFlow_top_counterexampleField hη₀ t]
  dsimp only; dsimp only [γX, γP] at hint_eq
  rw [← hint_eq, intervalIntegral.integral_smul_const, intervalIntegral.integral_neg, neg_smul]

private lemma hasDerivAt_one_add_rpow_neg {p r : ℝ} (hr : -1 < r) :
    HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) (p * (1 + r) ^ (p - 1)) r :=
  ((Real.hasDerivAt_rpow_const (x := 1 + r) (p := p) (Or.inl (by linarith))).comp r
    ((hasDerivAt_id r).const_add 1)).congr_deriv (mul_one _)

private lemma tendsto_one_add_rpow_neg {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ (1 + x) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

private lemma hasDerivAt_waveOp_antideriv {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (fun s ↦ -(1 / 2 : ℝ) * (1 + s) ^ (-(1 / 2 : ℝ)) +
        (1 / 6 : ℝ) * (1 + s) ^ (-(3 / 2 : ℝ)))
      (τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))) τ := by
  convert ((hasDerivAt_one_add_rpow_neg (p := -(1 / 2 : ℝ)) (by linarith)).const_mul
    (-(1 / 2))).add ((hasDerivAt_one_add_rpow_neg (p := -(3 / 2 : ℝ))
      (by linarith)).const_mul (1 / 6)) using 1
  have hadd : (1 + τ) ^ (-(3 / 2 : ℝ)) = (1 + τ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    rw [show -(3 / 2 : ℝ) = 1 + -(5 / 2 : ℝ) by norm_num, Real.rpow_add (by linarith),
      Real.rpow_one]
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
    show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hadd]; ring

private lemma integral_Ioi_x_counterexample :
    ∫ τ in Set.Ioi (0 : ℝ), τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))) = 1 / 3 := by
  have hlim : Tendsto (fun τ : ℝ ↦ -(1 / 2 : ℝ) * (1 + τ) ^ (-(1 / 2 : ℝ)) +
      (1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (-(1 / 2 : ℝ))).add ((tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)).const_mul
        (1 / 6 : ℝ))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ hτ ↦ hasDerivAt_waveOp_antideriv (Set.mem_Ici.mp hτ))
    (fun τ hτ ↦ mul_nonneg (Set.mem_Ioi.mp hτ).le (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hτ]) _))) hlim]; norm_num

private lemma integral_Ioi_p_counterexample :
    ∫ τ in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) = 1 / 6 := by
  have hlim : Tendsto (fun τ : ℝ ↦ -(1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_rpow_neg (by norm_num : (0 : ℝ) < 3 / 2)).const_mul (-(1 / 6 : ℝ))
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun τ hτ ↦ by
      convert (hasDerivAt_one_add_rpow_neg (p := -(3 / 2 : ℝ))
        (by linarith [Set.mem_Ici.mp hτ])).const_mul (-(1 / 6 : ℝ)) using 1
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)
    (fun τ hτ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hτ]) _))
    hlim]; norm_num

/-- Counterexample lower bound for the wave-operator convergence rate: for every $\eta_0 \ge 0$
and $E(t, x) = \frac{\eta_0}{2}(1 + \max(t, 0))^{-5/2} e_0$,
$\|\mathcal{W}_\infty(t)(0, 0) - \mathcal{W}_\infty^+(0, 0)\| \ge
\frac{\eta_0}{2}(1 + t)^{-1/2}$ for all $t \ge 0$. -/
theorem norm_finiteWaveOp_sub_limitingWaveOp_counterexample {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let E := counterexampleField (3 / 2) η₀
    IsDecayingForceField (3 / 2) η₀ E ∧
      (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
        ‖finiteWaveOp ⊤ E t (0, 0) - limitingWaveOp ⊤ E (0, 0)‖ := by
  intro E; refine ⟨isDecayingForceField_counterexampleField hη₀, ?_⟩
  have h1t : 0 < 1 + t := by linarith
  let G : ℝ → ℝ := fun τ ↦
    -(1 / 2 : ℝ) * (1 + τ) ^ (-(1 / 2 : ℝ)) + (1 / 6 : ℝ) * (1 + τ) ^ (-(3 / 2 : ℝ))
  have hfin_int :
      ∫ τ in (0 : ℝ)..t, τ * ((η₀ / 2 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1))) =
        (2 * η₀) * (G t - G 0) := by
    have hbase :
        ∫ τ in (0 : ℝ)..t, τ * ((1 / 4 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1))) =
          G t - G 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
      rw [Set.uIcc_of_le ht] at hτ
      convert hasDerivAt_waveOp_antideriv hτ.1 using 1; rw [max_eq_left hτ.1]; norm_num)
      ((continuous_id.mul (continuous_const.mul
        (continuous_one_add_max_rpow (-((3 / 2 : ℝ) + 1))))).intervalIntegrable 0 t)
    rw [show (fun τ : ℝ ↦ τ * ((η₀ / 2 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1)))) =
        fun τ : ℝ ↦ (2 * η₀) * (τ * ((1 / 4 : ℝ) * (1 + max τ 0) ^ (-((3 / 2 : ℝ) + 1)))) from
      funext fun τ ↦ by ring, intervalIntegral.integral_const_mul, hbase]
  have hlim_fst : (limitingWaveOp ⊤ E (0, 0)).1 =
      -(2 * η₀ / 3 : ℝ) • EuclideanSpace.single 0 1 := by
    rw [limitingWaveOp_apply]; dsimp only
    rw [zero_sub, setIntegral_congr_fun measurableSet_Ioi (show Set.EqOn
        (fun τ : ℝ ↦ τ • KineticTransport.relativisticJacobian ⊤ (charP ⊤ E τ 0 0 0)
          (E τ (charX ⊤ E τ 0 0 0)))
        (fun τ : ℝ ↦ ((2 * η₀) * (τ * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))))) •
          EuclideanSpace.single 0 1)
        (Set.Ioi 0) from fun τ hτ ↦ by
      simp only [KineticTransport.relativisticJacobian_top, ContinuousLinearMap.id_apply, E,
        counterexampleField_apply, max_eq_left (Set.mem_Ioi.mp hτ).le, smul_smul]
      congr 1; rw [show -(3 / 2 + 1 : ℝ) = -(5 / 2 : ℝ) by norm_num]; ring),
      integral_smul_const, integral_const_mul, integral_Ioi_x_counterexample]
    rw [show (2 * η₀ * (1 / 3) : ℝ) = 2 * η₀ / 3 by ring]; exact (neg_smul _ _).symm
  have hfst_sub : (finiteWaveOp ⊤ E t (0, 0)).1 - (limitingWaveOp ⊤ E (0, 0)).1 =
      ((2 * η₀) * (-G t)) • EuclideanSpace.single 0 1 := by
    rw [finiteWaveOp_top_counterexampleField_fst hη₀ t, hlim_fst, hfin_int,
      show G 0 = -(1 / 3 : ℝ) by norm_num [G], ← sub_smul]; congr 1; ring
  have hGt_neg : (1 / 4 : ℝ) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ -G t := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t)
      (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))
    have := Real.rpow_nonneg h1t.le (-(1 / 2 : ℝ)); dsimp only [G]; linarith
  have hηGt : (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ (2 * η₀) * (-G t) := by
    calc (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ))
        = (2 * η₀) * ((1 / 4 : ℝ) * (1 + t) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (2 * η₀) * (-G t) := mul_le_mul_of_nonneg_left hGt_neg (by linarith)
  refine le_trans ?_ (le_max_left _ _)
  change (η₀ / 2) * (1 + t) ^ (-(1 / 2 : ℝ)) ≤
    ‖(finiteWaveOp ⊤ E t (0, 0)).1 - (limitingWaveOp ⊤ E (0, 0)).1‖
  rw [hfst_sub, norm_smul, show ‖(EuclideanSpace.single 0 (1 : ℝ) : E3)‖ = 1 by simp, mul_one,
    Real.norm_of_nonneg (le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg h1t.le _)) hηGt)]
  exact hηGt

/-- Refutation of the literal $(1 + t)^{-\alpha}$ wave-operator convergence rate at $\alpha = 3/2$
for arbitrarily small amplitudes $\eta_0 \le \eta_{\mathrm{req}}$ satisfying
`waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`. -/
theorem not_uniform_waveOp_rate_three_halves {η_req : ℝ} (hη_req : 0 < η_req) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      let E := counterexampleField (3 / 2) η₀
      IsDecayingForceField (3 / 2) η₀ E ∧
        ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖finiteWaveOp ⊤ E t (0, 0) - limitingWaveOp ⊤ E (0, 0)‖ ≤
            C * (1 + t) ^ (-(3 / 2 : ℝ)) := by
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  refine ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, isDecayingForceField_counterexampleField hη₀_pos.le,
    ?_⟩
  rintro ⟨C, hC⟩; let t : ℝ := max 1 ((2 / η₀) * max C 0)
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
  have h1t : 0 < 1 + t := by linarith
  have hineq : ((η₀ / 2) * (1 + t)) * (1 + t) ^ (-(3 / 2 : ℝ)) ≤
      C * (1 + t) ^ (-(3 / 2 : ℝ)) := by
    rw [mul_assoc]; nth_rw 1 [← Real.rpow_one (1 + t)]
    rw [← Real.rpow_add h1t, show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    exact (norm_finiteWaveOp_sub_limitingWaveOp_counterexample hη₀_pos.le ht0).2.trans (hC t ht0)
  have hlt := (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos h1t _)).mp hineq
  have ht_ge : (2 / η₀) * max C 0 ≤ t := le_max_right 1 _
  have hprod : max C 0 ≤ (η₀ / 2) * t := by
    calc max C 0 = (η₀ / 2) * ((2 / η₀) * max C 0) := by field_simp [hη₀_pos.ne']
      _ ≤ (η₀ / 2) * t := mul_le_mul_of_nonneg_left ht_ge (by positivity)
  linarith [le_max_left C 0]

private lemma integral_one_fourth_pos :
    0 < ∫ τ in (0 : ℝ)..1, (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  have hcont : ContinuousOn (fun τ : ℝ ↦ (1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul ((by fun_prop : Continuous fun τ : ℝ ↦
      1 + τ).continuousOn.rpow_const fun τ hτ ↦ Or.inl (by linarith [(Set.mem_Icc.mp hτ).1]))
  have h1 := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (c := (1 / 4 : ℝ) * (2 : ℝ) ^ (-(5 / 2 : ℝ))))
    hcont.intervalIntegrable fun τ hτ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (by linarith [hτ.1]) (by linarith [hτ.2]) (by norm_num : -(5 / 2 : ℝ) ≤ 0)) (by norm_num)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) h1

/-- Exact momentum discrepancy for autonomous intertwining at $c = \infty$, $t = 1$, $z = (0, 0)$
for `E := counterexampleField (3 / 2) η₀`: the $0$-th momentum coordinates differ by
$\int_0^1 \frac{\eta_0}{2}(1 + \tau)^{-5/2}\,d\tau > 0$. -/
theorem limitingWaveOp_charFlow_snd_sub_freeFlow_eq {η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    let E := counterexampleField (3 / 2) η₀
    (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
        (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 =
      ∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
  intro E
  have hcongr_Ioi : ∀ z : E3 × E3,
      (limitingWaveOp ⊤ E z).2 = z.2 + (η₀ / 3) • EuclideanSpace.single 0 1 := fun z ↦ by
    rw [limitingWaveOp_apply]; dsimp only
    rw [setIntegral_congr_fun measurableSet_Ioi (show Set.EqOn
        (fun τ : ℝ ↦ E τ (charX ⊤ E τ 0 z.1 z.2))
        (fun τ : ℝ ↦ ((2 * η₀) * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ)))) •
          EuclideanSpace.single 0 1)
        (Set.Ioi 0) from fun τ hτ ↦ by
      simp only [E, counterexampleField_apply, max_eq_left (Set.mem_Ioi.mp hτ).le]
      congr 1; rw [show -(3 / 2 + 1 : ℝ) = -(5 / 2 : ℝ) by norm_num]; ring),
      integral_smul_const, integral_const_mul, integral_Ioi_p_counterexample]
    congr 2; ring
  have hchar_snd : (charFlow ⊤ E 1 0 0 0).2 =
      (∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ))) •
        EuclideanSpace.single 0 1 := by
    rw [charFlow_top_counterexampleField hη₀]; dsimp only; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hτ; rw [max_eq_left hτ.1]; norm_num
  rw [hcongr_Ioi, hchar_snd, freeFlow_apply, hcongr_Ioi, zero_add]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, reduceIte, mul_one]
  ring

/-- Counterexample refuting literal autonomous intertwining
$\mathcal{W}_c^+ \circ \Phi_c(t) = \Phi_c^{\mathrm{free}}(t) \circ \mathcal{W}_c^+$ for
general time-dependent decaying force fields at arbitrarily small amplitudes
$\eta_0 \le \eta_{\mathrm{req}}$ satisfying `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`. -/
theorem limitingWaveOp_charFlow_ne_freeFlow {η_req : ℝ} (hη_req : 0 < η_req) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      let E := counterexampleField (3 / 2) η₀
      IsDecayingForceField (3 / 2) η₀ E ∧
        0 < (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
          (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 ∧
        (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 ≠
          (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 ∧
        limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0) ≠
          freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0)) := by
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  refine ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, ?_⟩
  intro E
  have hpos_int : 0 < ∫ τ in (0 : ℝ)..1, (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ)) := by
    rw [show (fun τ : ℝ ↦ (η₀ / 2) * (1 + τ) ^ (-(5 / 2 : ℝ))) =
        fun τ : ℝ ↦ (2 * η₀) * ((1 / 4 : ℝ) * (1 + τ) ^ (-(5 / 2 : ℝ))) from
      funext fun τ ↦ by ring, intervalIntegral.integral_const_mul]
    exact mul_pos (by linarith) integral_one_fourth_pos
  have hpos : 0 < (limitingWaveOp ⊤ E (charFlow ⊤ E 1 0 0 0)).2 0 -
      (freeFlow ⊤ 1 (limitingWaveOp ⊤ E (0, 0))).2 0 :=
    (limitingWaveOp_charFlow_snd_sub_freeFlow_eq hη₀_pos.le).symm ▸ hpos_int
  refine ⟨isDecayingForceField_counterexampleField hη₀_pos.le, hpos, fun heq ↦ ?_,
    fun heq ↦ ?_⟩ <;> [rw [heq, sub_self] at hpos; rw [congrArg Prod.snd heq, sub_self] at hpos] <;>
    exact lt_irrefl 0 hpos

end WaveOpCounterexamples

end Papers.arxiv_2509_08072
