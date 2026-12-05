module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gamma.Sum
public import Papers.arxiv_2501_10743.Defs

/-!
# Conditional Rayleigh-Fading and Erlang Interference Integral Decompositions (Appendices A–C)

This module formalizes the conditional small-scale Rayleigh fading calculations in Appendices A, B,
and C of the source paper, connecting the energy-harvesting and SIR threshold events on
`FadingDiskState` to the product measure `(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)` of the
serving transmitter's unit-rate exponential fading gain $g_1^j \sim \mathrm{Exp}(1)$ and the
aggregate interferer fading gain $Z = \sum_{k=2}^K g_k^j \sim \mathrm{Erlang}(m, 1)$:

- `Papers.arxiv_2501_10743.hasLaw_interfererSum_gammaMeasure`: for $K = k \ge 2$ independent
  $\mathrm{Exp}(1)$ link gains, the sum of the $k - 1$ non-serving interferer gains follows
  `gammaMeasure ((k - 1 : ℕ) : ℝ) 1` with density $z^{k-2} e^{-z} / (k - 2)!$ on $[0, \infty)$.
- `Papers.arxiv_2501_10743.theta1`, `theta2`, `zThresholdLower`, `r1Integral`, `r2Integral`,
  `fadingProbLower_eq_r1_add_r2`: Appendix A decomposition of the conditional lower-bound joint
  success event $\{E_1^{j,\min} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\min} > \beta\}$ into
  $\mathbb{P}[g_1^j > \max(\Theta_1(Z), \Theta_2(Z))] = R_1 + R_2$.
- `Papers.arxiv_2501_10743.theta3`, `theta4`, `zThresholdUpper`, `r3Integral`, `r4Integral`,
  `fadingProbUpper_eq_r3_add_r4`: Appendix B decomposition of the conditional upper-bound joint
  success event $\{E_1^{j,\max} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\max} > \beta\}$ into
  $\mathbb{P}[g_1^j > \max(\Theta_3(Z), \Theta_4(Z))] = R_3 + R_4$.
- `Papers.arxiv_2501_10743.theta5`, `theta6`, `zThresholdCaseC`, `r5Integral`, `r6Integral`,
  `fadingProbCaseC_eq_r5_add_r6`: Appendix C decomposition of the conditional saturated-regime
  lower-bound joint success event $\{E_1^{j,\max} > E_{\mathrm{th}} \wedge
  \Upsilon_1^{j,\min} > \beta\}$ into $\mathbb{P}[g_1^j > \max(\Theta_5(Z), \Theta_6(Z))] =
  R_5 + R_6$.

## Main declarations

- `Papers.arxiv_2501_10743.hasLaw_interfererSum_gammaMeasure`
- `Papers.arxiv_2501_10743.theta1`
- `Papers.arxiv_2501_10743.theta2`
- `Papers.arxiv_2501_10743.zThresholdLower`
- `Papers.arxiv_2501_10743.r1Integral`
- `Papers.arxiv_2501_10743.r2Integral`
- `Papers.arxiv_2501_10743.fadingProbLower_eq_r1_add_r2`
- `Papers.arxiv_2501_10743.theta3`
- `Papers.arxiv_2501_10743.theta4`
- `Papers.arxiv_2501_10743.zThresholdUpper`
- `Papers.arxiv_2501_10743.r3Integral`
- `Papers.arxiv_2501_10743.r4Integral`
- `Papers.arxiv_2501_10743.fadingProbUpper_eq_r3_add_r4`
- `Papers.arxiv_2501_10743.theta5`
- `Papers.arxiv_2501_10743.theta6`
- `Papers.arxiv_2501_10743.zThresholdCaseC`
- `Papers.arxiv_2501_10743.r5Integral`
- `Papers.arxiv_2501_10743.r6Integral`
- `Papers.arxiv_2501_10743.fadingProbCaseC_eq_r5_add_r6`

## Source correspondence

All references below correspond to `Main_Document_Double_Column.tex`
(`arXiv:2501.10743v1`):

- Appendix A (`Proof of Theorem 1`, `\eqref{e15}`–`\eqref{e22}`): `theta1`, `theta2`,
  `zThresholdLower`, `zThresholdLower_lt_energyCap`, `theta2_lt_theta1_iff`,
  `minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff`, `r1Integral`, `r2Integral`,
  `fadingProbLower_eq_r1_add_r2`.
- Appendix B (`Proof of Theorem 2`, `\eqref{e24}`–`\eqref{e29}`): `theta3`, `theta4`,
  `zThresholdUpper`, `zThresholdUpper_lt_energyCap`, `theta4_lt_theta3_iff`,
  `maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff`, `r3Integral`, `r4Integral`,
  `fadingProbUpper_eq_r3_add_r4`.
- Appendix C (`Proof of Theorem 3`, `\eqref{eq33}`–`\eqref{eq39}`): `theta5`, `theta6`,
  `zThresholdCaseC`, `zThresholdCaseC_lt_energyCap`, `theta6_lt_theta5_iff`,
  `maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff`, `r5Integral`, `r6Integral`,
  `fadingProbCaseC_eq_r5_add_r6`.

## Source formalization notes

In Appendices A, B, and C, the aggregate interference fading sum $Z = \sum_{k=2}^K g_k^j$ over the
$K - 1$ interfering transmitters (given $K = k \ge 2$ total transmitters in the disk) is the sum
of $k - 1$ independent unit-rate exponential random variables, which has Erlang shape $m = k - 1$
and density $f_{Z \mid K = k}(z) = z^{k - 2} e^{-z} / (k - 2)!$
(`hasLaw_interfererSum_gammaMeasure`), whereas Appendices A–C write $f_Z(z) = z^{k - 1} e^{-z} /
(k - 1)!$ (corresponding to shape $m = k$). The integral decompositions below are parameterized by
the Erlang shape $m \ge 1$ so that $m = k - 1$ gives the exact $k$-transmitter law while $m = k$
gives the literal printed integrand $z^{k-1} / (k - 1)!$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat

/-! ### Aggregate Interferer Fading Erlang Distribution -/

/-- For $k \ge 2$ independent unit-rate exponential fading gains $g_i \sim \mathrm{Exp}(1)$
indexed by `Fin k` and any serving transmitter index `i₀ : Fin k`, the sum of the $k - 1$
interferer fading gains $\sum_{i \neq i_0} g_i$ has law `gammaMeasure ((k - 1 : ℕ) : ℝ) 1`. -/
theorem hasLaw_interfererSum_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 2 ≤ k) (i₀ : Fin k) {g : Fin k → Ω → ℝ}
    (hindep : iIndepFun g P) (hlaw : ∀ i, HasLaw (g i) (expMeasure 1) P) :
    HasLaw (fun ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin k)).erase i₀, g i ω)
      (gammaMeasure ((k - 1 : ℕ) : ℝ) 1) P := by
  let s : Finset (Fin k) := (Finset.univ : Finset (Fin k)).erase i₀
  have hcard : s.card = k - 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hs : s.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have hsum := hindep.hasLaw_sum_gammaMeasure (s := s) (a := fun _ ↦ (1 : ℝ)) one_pos hs
    (fun _ _ ↦ one_pos) (fun i _ ↦ by simpa only [expMeasure] using hlaw i)
  have hshape : (∑ _i ∈ s, (1 : ℝ)) = ((k - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  rwa [hshape] at hsum

/-! ### Appendix A: Lower-Bound Thresholds $\Theta_1, \Theta_2$ and Integrals $R_1, R_2$ -/

/-- Appendix A energy-harvesting threshold function
$\Theta_1(z) = d_1^\alpha \left(\frac{E_{\mathrm{th}}}{\eta \xi \tau P_t} - d_K^{-\alpha} z\right)$
for `minHarvestedEnergyRadial`. -/
def theta1 (p : NetworkParams) (d₁ dK z : ℝ) : ℝ :=
  d₁ ^ p.pathLoss *
    (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) -
      dK ^ (-p.pathLoss) * z)

/-- Definitional equation for `theta1`. -/
lemma theta1_def (p : NetworkParams) (d₁ dK z : ℝ) :
    theta1 p d₁ dK z =
      d₁ ^ p.pathLoss *
        (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) -
          dK ^ (-p.pathLoss) * z) := rfl

/-- Appendix A SIR threshold function $\Theta_2(z) = \beta z$ for `minSirRadial`. -/
def theta2 (p : NetworkParams) (z : ℝ) : ℝ :=
  sirThreshold p * z

/-- Definitional equation for `theta2`. -/
lemma theta2_def (p : NetworkParams) (z : ℝ) :
    theta2 p z = sirThreshold p * z := rfl

/-- Appendix A crossover threshold
$z_{\mathrm{th},L}(d_1, d_K) = \frac{E_{\mathrm{th}}}{\eta \xi \tau P_t (\beta d_1^{-\alpha} +
d_K^{-\alpha})}$ where $\Theta_1(z) = \Theta_2(z)$. -/
def zThresholdLower (p : NetworkParams) (d₁ dK : ℝ) : ℝ :=
  p.energyThreshold /
    (p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
      (sirThreshold p * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss)))

/-- Definitional equation for `zThresholdLower`. -/
lemma zThresholdLower_def (p : NetworkParams) (d₁ dK : ℝ) :
    zThresholdLower p d₁ dK =
      p.energyThreshold /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
          (sirThreshold p * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss))) := rfl

/-- Positivity of `zThresholdLower p d₁ dK` for positive parameters and distances. -/
theorem zThresholdLower_pos {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    0 < zThresholdLower p d₁ dK := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  rw [zThresholdLower_def]
  have hd₁_pow : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_pow : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  positivity

/-- Appendix A inequality:
$z_{\mathrm{th},L}(d_1, d_K) < \frac{E_{\mathrm{th}} d_K^\alpha}{\eta \xi \tau P_t}$, ensuring
$\Theta_1(z) > 0$ throughout $[0, z_{\mathrm{th},L}(d_1, d_K)]$. -/
theorem zThresholdLower_lt_energyCap {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    zThresholdLower p d₁ dK <
      p.energyThreshold * dK ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  set c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := by dsimp [c]; positivity
  have hd₁_pow : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  have hdK_mul : dK ^ p.pathLoss * dK ^ (-p.pathLoss) = 1 := by
    rw [← Real.rpow_add hdK, add_neg_cancel, Real.rpow_zero]
  have hrhs : p.energyThreshold * dK ^ p.pathLoss / c =
      p.energyThreshold / (c * dK ^ (-p.pathLoss)) := by
    calc p.energyThreshold * dK ^ p.pathLoss / c
        = (p.energyThreshold * (dK ^ p.pathLoss * dK ^ (-p.pathLoss))) /
            (c * dK ^ (-p.pathLoss)) := by
          rw [← mul_assoc, mul_div_mul_right _ _ hdK_neg.ne']
      _ = p.energyThreshold / (c * dK ^ (-p.pathLoss)) := by
          rw [hdK_mul, mul_one]
  rw [zThresholdLower_def, hrhs]
  refine div_lt_div_of_pos_left hEth (mul_pos hc hdK_neg) ?_
  refine mul_lt_mul_of_pos_left ?_ hc
  linarith [mul_pos hβ hd₁_pow]

private lemma harvestFactor_pos {p : NetworkParams} (hp : p.IsPositive) :
    0 < p.efficiency * p.slotFraction * p.slotDuration * p.txPower := by
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, _⟩
  positivity

private lemma rpow_mul_rpow_neg_eq_one {d : ℝ} (hd : 0 < d) (α : ℝ) :
    d ^ α * d ^ (-α) = 1 := by
  rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]

private lemma energyThreshold_lt_harvest_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ g₁ A : ℝ} (hd₁ : 0 < d₁) :
    p.energyThreshold <
      p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
        (g₁ * d₁ ^ (-p.pathLoss) + A) ↔
    d₁ ^ p.pathLoss *
      (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) - A) <
      g₁ := by
  have hc := harvestFactor_pos hp
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hd₁_mul := rpow_mul_rpow_neg_eq_one hd₁ p.pathLoss
  rw [← div_lt_iff₀' hc, sub_lt_iff_lt_add.symm]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hd₁_pos
    calc d₁ ^ p.pathLoss *
          (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) - A)
        < d₁ ^ p.pathLoss * (g₁ * d₁ ^ (-p.pathLoss)) := hmul
      _ = g₁ * (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
      _ = g₁ := by rw [hd₁_mul, mul_one]
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd₁_neg
    have h1 : d₁ ^ p.pathLoss *
        (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) - A) *
        d₁ ^ (-p.pathLoss) =
        (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) - A) *
          (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
    rw [h1, hd₁_mul, mul_one] at hmul
    exact hmul

/-- Equivalence of the joint lower-bound event
$\{E_1^{j,\min} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\min} > \beta\}$ with
$g_1 > \max(\Theta_1(z), \Theta_2(z))$ (`\eqref{e15}`). -/
theorem minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK g₁ z : ℝ} (hd₁ : 0 < d₁) (hz : 0 < z) :
    (p.energyThreshold < minHarvestedEnergyRadial p d₁ dK g₁ z ∧
      sirThreshold p < minSirRadial g₁ z) ↔
      max (theta1 p d₁ dK z) (theta2 p z) < g₁ := by
  rw [max_lt_iff]
  refine and_congr ?_ ?_
  · rw [minHarvestedEnergyRadial_def, theta1_def]
    exact energyThreshold_lt_harvest_iff hp hd₁
  · rw [minSirRadial_def, theta2_def, lt_div_iff₀ hz]

/-- Crossover equivalence $\Theta_2(z) < \Theta_1(z) \iff z < z_{\mathrm{th},L}(d_1, d_K)$
(`\eqref{R1}`). -/
theorem theta2_lt_theta1_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) (z : ℝ) :
    theta2 p z < theta1 p d₁ dK z ↔ z < zThresholdLower p d₁ dK := by
  have hβ := sirThreshold_pos hp
  let c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := harvestFactor_pos hp
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  have hd₁_mul := rpow_mul_rpow_neg_eq_one hd₁ p.pathLoss
  have hsum_pos : 0 < sirThreshold p * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss) := by positivity
  rw [theta2_def, theta1_def, zThresholdLower_def]
  change sirThreshold p * z <
      d₁ ^ p.pathLoss * (p.energyThreshold / c - dK ^ (-p.pathLoss) * z) ↔
    z < p.energyThreshold / (c * (sirThreshold p * d₁ ^ (-p.pathLoss) + dK ^ (-p.pathLoss)))
  rw [lt_div_iff₀ (mul_pos hc hsum_pos), mul_comm c, ← mul_assoc, ← lt_div_iff₀ hc]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd₁_neg
    have hrhs : d₁ ^ p.pathLoss * (p.energyThreshold / c - dK ^ (-p.pathLoss) * z) *
        d₁ ^ (-p.pathLoss) =
        (p.energyThreshold / c - dK ^ (-p.pathLoss) * z) *
          (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
    rw [hrhs, hd₁_mul, mul_one] at hmul
    linarith
  · intro h
    have h1 : sirThreshold p * z * d₁ ^ (-p.pathLoss) <
        p.energyThreshold / c - dK ^ (-p.pathLoss) * z := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 hd₁_pos
    have hlhs : d₁ ^ p.pathLoss * (sirThreshold p * z * d₁ ^ (-p.pathLoss)) =
        (sirThreshold p * z) * (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
    rw [hlhs, hd₁_mul, mul_one] at hmul
    exact hmul

/-- Nonnegativity of $\max(\Theta_1(z), \Theta_2(z))$ for $z \ge 0$ when $\beta > 0$. -/
theorem max_theta1_theta2_nonneg {p : NetworkParams} (hp : p.IsPositive)
    (d₁ dK : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ max (theta1 p d₁ dK z) (theta2 p z) := by
  have h2 : 0 ≤ theta2 p z := mul_nonneg (sirThreshold_pos hp).le hz
  exact h2.trans (le_max_right _ _)

/-- Appendix A integral $R_1$ (`\eqref{e20}`):
$\int_0^{z_{\mathrm{th},L}} \frac{z^{m-1}}{(m-1)!}
\exp\left(-\frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t} + d_1^\alpha d_K^{-\alpha} z -
z\right) dz$. -/
def r1Integral (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..zThresholdLower p d₁ dK,
    (z ^ (m - 1) / ((m - 1)! : ℝ)) *
      Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) +
        d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z - z)

/-- Definitional equation for `r1Integral`. -/
lemma r1Integral_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    r1Integral p m d₁ dK =
      ∫ z in (0 : ℝ)..zThresholdLower p d₁ dK,
        (z ^ (m - 1) / ((m - 1)! : ℝ)) *
          Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
            (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) +
            d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z - z) := rfl

/-- Appendix A integral $R_2$ (`\eqref{e22}`):
$\int_{z_{\mathrm{th},L}}^\infty \frac{z^{m-1}}{(m-1)!} \exp(-\beta z - z)\,dz$. -/
def r2Integral (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ∫ z in Set.Ioi (zThresholdLower p d₁ dK),
    (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-sirThreshold p * z - z)

/-- Definitional equation for `r2Integral`. -/
lemma r2Integral_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    r2Integral p m d₁ dK =
      ∫ z in Set.Ioi (zThresholdLower p d₁ dK),
        (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-sirThreshold p * z - z) := rfl

/-! ### Appendix B: Upper-Bound Thresholds $\Theta_3, \Theta_4$ and Integrals $R_3, R_4$ -/

/-- Appendix B energy-harvesting threshold function
$\Theta_3(z) = d_1^\alpha \left(\frac{E_{\mathrm{th}}}{\eta \xi \tau P_t} - d_1^{-\alpha} z\right)$
for `maxHarvestedEnergyRadial`. -/
def theta3 (p : NetworkParams) (d₁ z : ℝ) : ℝ :=
  d₁ ^ p.pathLoss *
    (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) -
      d₁ ^ (-p.pathLoss) * z)

/-- Definitional equation for `theta3`. -/
lemma theta3_def (p : NetworkParams) (d₁ z : ℝ) :
    theta3 p d₁ z =
      d₁ ^ p.pathLoss *
        (p.energyThreshold / (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) -
          d₁ ^ (-p.pathLoss) * z) := rfl

/-- Simplified linear form $\Theta_3(z) = \frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t} - z$
for $d_1 > 0$. -/
theorem theta3_eq_sub {p : NetworkParams} {d₁ : ℝ} (hd₁ : 0 < d₁) (z : ℝ) :
    theta3 p d₁ z =
      p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) - z := by
  have hd₁_mul : d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss) = 1 := by
    rw [← Real.rpow_add hd₁, add_neg_cancel, Real.rpow_zero]
  rw [theta3_def, mul_sub, ← mul_assoc (d₁ ^ p.pathLoss) (d₁ ^ (-p.pathLoss)), hd₁_mul, one_mul,
    mul_div_left_comm, mul_div_assoc']

/-- Appendix B SIR threshold function $\Theta_4(z) = \beta d_1^\alpha d_K^{-\alpha} z$ for
`maxSirRadial`. -/
def theta4 (p : NetworkParams) (d₁ dK z : ℝ) : ℝ :=
  sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z

/-- Definitional equation for `theta4`. -/
lemma theta4_def (p : NetworkParams) (d₁ dK z : ℝ) :
    theta4 p d₁ dK z = sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z := rfl

/-- Appendix B crossover threshold
$z_{\mathrm{th},U}(d_1, d_K) = \frac{E_{\mathrm{th}}}{\eta \xi \tau P_t (\beta d_K^{-\alpha} +
d_1^{-\alpha})}$ where $\Theta_3(z) = \Theta_4(z)$. -/
def zThresholdUpper (p : NetworkParams) (d₁ dK : ℝ) : ℝ :=
  p.energyThreshold /
    (p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
      (sirThreshold p * dK ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss)))

/-- Definitional equation for `zThresholdUpper`. -/
lemma zThresholdUpper_def (p : NetworkParams) (d₁ dK : ℝ) :
    zThresholdUpper p d₁ dK =
      p.energyThreshold /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower *
          (sirThreshold p * dK ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss))) := rfl

/-- Positivity of `zThresholdUpper p d₁ dK` for positive parameters and distances. -/
theorem zThresholdUpper_pos {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    0 < zThresholdUpper p d₁ dK := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  rw [zThresholdUpper_def]
  have hd₁_pow : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_pow : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  positivity

/-- Appendix B inequality:
$z_{\mathrm{th},U}(d_1, d_K) < \frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t}$, ensuring
$\Theta_3(z) > 0$ throughout $[0, z_{\mathrm{th},U}(d_1, d_K)]$. -/
theorem zThresholdUpper_lt_energyCap {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    zThresholdUpper p d₁ dK <
      p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  set c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := by dsimp [c]; positivity
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  have hd₁_mul : d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss) = 1 := by
    rw [← Real.rpow_add hd₁, add_neg_cancel, Real.rpow_zero]
  have hrhs : p.energyThreshold * d₁ ^ p.pathLoss / c =
      p.energyThreshold / (c * d₁ ^ (-p.pathLoss)) := by
    calc p.energyThreshold * d₁ ^ p.pathLoss / c
        = (p.energyThreshold * (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss))) /
            (c * d₁ ^ (-p.pathLoss)) := by
          rw [← mul_assoc, mul_div_mul_right _ _ hd₁_neg.ne']
      _ = p.energyThreshold / (c * d₁ ^ (-p.pathLoss)) := by
          rw [hd₁_mul, mul_one]
  rw [zThresholdUpper_def, hrhs]
  refine div_lt_div_of_pos_left hEth (mul_pos hc hd₁_neg) ?_
  refine mul_lt_mul_of_pos_left ?_ hc
  linarith [mul_pos hβ hdK_neg]

/-- Equivalence of the joint upper-bound event
$\{E_1^{j,\max} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\max} > \beta\}$ with
$g_1 > \max(\Theta_3(z), \Theta_4(z))$ (`\eqref{e24}`). -/
theorem maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK g₁ z : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) (hz : 0 < z) :
    (p.energyThreshold < maxHarvestedEnergyRadial p d₁ g₁ z ∧
      sirThreshold p < maxSirRadial p d₁ dK g₁ z) ↔
      max (theta3 p d₁ z) (theta4 p d₁ dK z) < g₁ := by
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  have hd₁_mul : d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss) = 1 := by
    rw [← Real.rpow_add hd₁, add_neg_cancel, Real.rpow_zero]
  rw [max_lt_iff]
  refine and_congr ?_ ?_
  · rw [maxHarvestedEnergyRadial_def, theta3_def]
    exact energyThreshold_lt_harvest_iff hp hd₁
  · rw [maxSirRadial_def, theta4_def, lt_div_iff₀ (mul_pos hdK_neg hz)]
    constructor
    · intro h
      have hmul := mul_lt_mul_of_pos_left h hd₁_pos
      calc sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z
          = d₁ ^ p.pathLoss * (sirThreshold p * (dK ^ (-p.pathLoss) * z)) := by ring
        _ < d₁ ^ p.pathLoss * (g₁ * d₁ ^ (-p.pathLoss)) := hmul
        _ = g₁ * (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
        _ = g₁ := by rw [hd₁_mul, mul_one]
    · intro h
      have hmul := mul_lt_mul_of_pos_right h hd₁_neg
      calc sirThreshold p * (dK ^ (-p.pathLoss) * z)
          = sirThreshold p * (dK ^ (-p.pathLoss) * z) *
              (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by rw [hd₁_mul, mul_one]
        _ = (sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z) * d₁ ^ (-p.pathLoss) := by
              ring
        _ < g₁ * d₁ ^ (-p.pathLoss) := hmul

/-- Crossover equivalence $\Theta_4(z) < \Theta_3(z) \iff z < z_{\mathrm{th},U}(d_1, d_K)$. -/
theorem theta4_lt_theta3_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) (z : ℝ) :
    theta4 p d₁ dK z < theta3 p d₁ z ↔ z < zThresholdUpper p d₁ dK := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, _⟩
  let c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := by dsimp [c]; positivity
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
  have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
  have hd₁_mul : d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss) = 1 := by
    rw [← Real.rpow_add hd₁, add_neg_cancel, Real.rpow_zero]
  have hsum_pos : 0 < sirThreshold p * dK ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss) := by positivity
  rw [theta4_def, theta3_def, zThresholdUpper_def]
  change sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z <
      d₁ ^ p.pathLoss * (p.energyThreshold / c - d₁ ^ (-p.pathLoss) * z) ↔
    z < p.energyThreshold / (c * (sirThreshold p * dK ^ (-p.pathLoss) + d₁ ^ (-p.pathLoss)))
  rw [lt_div_iff₀ (mul_pos hc hsum_pos), mul_comm c, ← mul_assoc, ← lt_div_iff₀ hc]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h hd₁_neg
    have hlhs : sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z * d₁ ^ (-p.pathLoss) =
        (sirThreshold p * dK ^ (-p.pathLoss) * z) *
          (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
    have hrhs : d₁ ^ p.pathLoss * (p.energyThreshold / c - d₁ ^ (-p.pathLoss) * z) *
        d₁ ^ (-p.pathLoss) =
        (p.energyThreshold / c - d₁ ^ (-p.pathLoss) * z) *
          (d₁ ^ p.pathLoss * d₁ ^ (-p.pathLoss)) := by ring
    rw [hlhs, hrhs, hd₁_mul, mul_one, mul_one] at hmul
    linarith
  · intro h
    have h1 : sirThreshold p * dK ^ (-p.pathLoss) * z <
        p.energyThreshold / c - d₁ ^ (-p.pathLoss) * z := by linarith
    have hmul := mul_lt_mul_of_pos_left h1 hd₁_pos
    have hlhs : d₁ ^ p.pathLoss * (sirThreshold p * dK ^ (-p.pathLoss) * z) =
        sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z := by ring
    rw [hlhs] at hmul
    exact hmul

/-- Nonnegativity of $\max(\Theta_3(z), \Theta_4(z))$ for $z \ge 0$, $d_1 > 0$, $d_K > 0$. -/
theorem max_theta3_theta4_nonneg {p : NetworkParams} (hp : p.IsPositive)
    {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ max (theta3 p d₁ z) (theta4 p d₁ dK z) := by
  have hβ := (sirThreshold_pos hp).le
  have hd₁_pos := (Real.rpow_pos_of_pos hd₁ p.pathLoss).le
  have hdK_neg := (Real.rpow_pos_of_pos hdK (-p.pathLoss)).le
  have h4 : 0 ≤ theta4 p d₁ dK z := by
    rw [theta4_def]; positivity
  exact h4.trans (le_max_right _ _)

/-- Appendix B integral $R_3$ (`\eqref{e27}`):
$\int_0^{z_{\mathrm{th},U}} \frac{z^{m-1}}{(m-1)!}
\exp\left(-\frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t}\right) dz$. -/
def r3Integral (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..zThresholdUpper p d₁ dK,
    (z ^ (m - 1) / ((m - 1)! : ℝ)) *
      Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower))

/-- Definitional equation for `r3Integral`. -/
lemma r3Integral_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    r3Integral p m d₁ dK =
      ∫ z in (0 : ℝ)..zThresholdUpper p d₁ dK,
        (z ^ (m - 1) / ((m - 1)! : ℝ)) *
          Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
            (p.efficiency * p.slotFraction * p.slotDuration * p.txPower)) := rfl

/-- Appendix B integral $R_4$ (`\eqref{e29}`):
$\int_{z_{\mathrm{th},U}}^\infty \frac{z^{m-1}}{(m-1)!}
\exp(-\beta d_1^\alpha d_K^{-\alpha} z - z)\,dz$. -/
def r4Integral (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) : ℝ :=
  ∫ z in Set.Ioi (zThresholdUpper p d₁ dK),
    (z ^ (m - 1) / ((m - 1)! : ℝ)) *
      Real.exp (-sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z - z)

/-- Definitional equation for `r4Integral`. -/
lemma r4Integral_def (p : NetworkParams) (m : ℕ) (d₁ dK : ℝ) :
    r4Integral p m d₁ dK =
      ∫ z in Set.Ioi (zThresholdUpper p d₁ dK),
        (z ^ (m - 1) / ((m - 1)! : ℝ)) *
          Real.exp (-sirThreshold p * d₁ ^ p.pathLoss * dK ^ (-p.pathLoss) * z - z) := rfl

/-! ### Appendix C: Saturated-Regime Thresholds $\Theta_5, \Theta_6$ and Integrals $R_5, R_6$ -/

/-- Appendix C energy-harvesting threshold function
$\Theta_5(z) = d_1^\alpha \left(\frac{E_{\mathrm{th}}}{\eta \xi \tau P_t} - d_1^{-\alpha} z\right)$
(`\eqref{eq33}`). -/
def theta5 (p : NetworkParams) (d₁ z : ℝ) : ℝ :=
  theta3 p d₁ z

/-- Definitional equation for `theta5`. -/
lemma theta5_def (p : NetworkParams) (d₁ z : ℝ) :
    theta5 p d₁ z = theta3 p d₁ z := rfl

/-- Appendix C SIR threshold function $\Theta_6(z) = \beta z$ (`\eqref{eq33}`). -/
def theta6 (p : NetworkParams) (z : ℝ) : ℝ :=
  theta2 p z

/-- Definitional equation for `theta6`. -/
lemma theta6_def (p : NetworkParams) (z : ℝ) :
    theta6 p z = theta2 p z := rfl

/-- Appendix C crossover threshold
$z_{\mathrm{th},C}(d_1) = \frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t (1 + \beta)}$
where $\Theta_5(z) = \Theta_6(z)$. -/
def zThresholdCaseC (p : NetworkParams) (d₁ : ℝ) : ℝ :=
  p.energyThreshold * d₁ ^ p.pathLoss /
    (p.efficiency * p.slotFraction * p.slotDuration * p.txPower * (1 + sirThreshold p))

/-- Definitional equation for `zThresholdCaseC`. -/
lemma zThresholdCaseC_def (p : NetworkParams) (d₁ : ℝ) :
    zThresholdCaseC p d₁ =
      p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower * (1 + sirThreshold p)) := rfl

/-- Positivity of `zThresholdCaseC p d₁` for positive parameters and distance `d₁ > 0`. -/
theorem zThresholdCaseC_pos {p : NetworkParams} (hp : p.IsPositive) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    0 < zThresholdCaseC p d₁ := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  rw [zThresholdCaseC_def]
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  positivity

/-- Appendix C inequality (`\eqref{eq36}`):
$z_{\mathrm{th},C}(d_1) < \frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t}$, ensuring
$\Theta_5(z) > 0$ throughout $[0, z_{\mathrm{th},C}(d_1)]$. -/
theorem zThresholdCaseC_lt_energyCap {p : NetworkParams} (hp : p.IsPositive)
    {d₁ : ℝ} (hd₁ : 0 < d₁) :
    zThresholdCaseC p d₁ <
      p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower) := by
  have hβ := sirThreshold_pos hp
  rcases hp with ⟨_, _, _, hPt, hη, _, hτ, hξ, _, _, _, hEth⟩
  let c : ℝ := p.efficiency * p.slotFraction * p.slotDuration * p.txPower
  have hc : 0 < c := by dsimp [c]; positivity
  have hd₁_pos : 0 < d₁ ^ p.pathLoss := Real.rpow_pos_of_pos hd₁ _
  rw [zThresholdCaseC_def]
  refine div_lt_div_of_pos_left (mul_pos hEth hd₁_pos) hc ?_
  calc c = c * 1 := (mul_one c).symm
    _ < c * (1 + sirThreshold p) := mul_lt_mul_of_pos_left (by linarith) hc

/-- Equivalence of the Case C joint event
$\{E_1^{j,\max} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\min} > \beta\}$ with
$g_1 > \max(\Theta_5(z), \Theta_6(z))$ (`\eqref{eq33}`). -/
theorem maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ g₁ z : ℝ} (hd₁ : 0 < d₁) (hz : 0 < z) :
    (p.energyThreshold < maxHarvestedEnergyRadial p d₁ g₁ z ∧
      sirThreshold p < minSirRadial g₁ z) ↔
      max (theta5 p d₁ z) (theta6 p z) < g₁ := by
  rw [max_lt_iff]
  refine and_congr ?_ ?_
  · rw [maxHarvestedEnergyRadial_def, theta5_def, theta3_def]
    exact energyThreshold_lt_harvest_iff hp hd₁
  · rw [minSirRadial_def, theta6_def, theta2_def, lt_div_iff₀ hz]

/-- Crossover equivalence $\Theta_6(z) < \Theta_5(z) \iff z < z_{\mathrm{th},C}(d_1)$. -/
theorem theta6_lt_theta5_iff {p : NetworkParams} (hp : p.IsPositive)
    {d₁ : ℝ} (hd₁ : 0 < d₁) (z : ℝ) :
    theta6 p z < theta5 p d₁ z ↔ z < zThresholdCaseC p d₁ := by
  have hβ := sirThreshold_pos hp
  have h1β : 0 < 1 + sirThreshold p := by linarith
  rw [theta6_def, theta2_def, theta5_def, theta3_eq_sub hd₁, zThresholdCaseC_def,
    ← div_div _ _ (1 + sirThreshold p), lt_div_iff₀ h1β]
  constructor <;> intro h <;> linarith

/-- Nonnegativity of $\max(\Theta_5(z), \Theta_6(z))$ for $z \ge 0$ when $\beta > 0$. -/
theorem max_theta5_theta6_nonneg {p : NetworkParams} (hp : p.IsPositive)
    (d₁ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ max (theta5 p d₁ z) (theta6 p z) := by
  have h6 : 0 ≤ theta6 p z := mul_nonneg (sirThreshold_pos hp).le hz
  exact h6.trans (le_max_right _ _)

/-- Appendix C integral $R_5$ (`\eqref{eq37}`):
$\int_0^{z_{\mathrm{th},C}} \frac{z^{m-1}}{(m-1)!}
\exp\left(-\frac{E_{\mathrm{th}} d_1^\alpha}{\eta \xi \tau P_t}\right) dz$. -/
def r5Integral (p : NetworkParams) (m : ℕ) (d₁ : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..zThresholdCaseC p d₁,
    (z ^ (m - 1) / ((m - 1)! : ℝ)) *
      Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
        (p.efficiency * p.slotFraction * p.slotDuration * p.txPower))

/-- Definitional equation for `r5Integral`. -/
lemma r5Integral_def (p : NetworkParams) (m : ℕ) (d₁ : ℝ) :
    r5Integral p m d₁ =
      ∫ z in (0 : ℝ)..zThresholdCaseC p d₁,
        (z ^ (m - 1) / ((m - 1)! : ℝ)) *
          Real.exp (-p.energyThreshold * d₁ ^ p.pathLoss /
            (p.efficiency * p.slotFraction * p.slotDuration * p.txPower)) := rfl

/-- Appendix C integral $R_6$ (`\eqref{eq39}`):
$\int_{z_{\mathrm{th},C}}^\infty \frac{z^{m-1}}{(m-1)!} \exp(-(\beta + 1) z)\,dz$. -/
def r6Integral (p : NetworkParams) (m : ℕ) (d₁ : ℝ) : ℝ :=
  ∫ z in Set.Ioi (zThresholdCaseC p d₁),
    (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-(sirThreshold p + 1) * z)

/-- Definitional equation for `r6Integral`. -/
lemma r6Integral_def (p : NetworkParams) (m : ℕ) (d₁ : ℝ) :
    r6Integral p m d₁ =
      ∫ z in Set.Ioi (zThresholdCaseC p d₁),
        (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-(sirThreshold p + 1) * z) := rfl

/-! ### Measure-Theoretic Product-Fading Integral Decompositions -/

private lemma integrable_gammaPDFReal_mul_of_le_one {m : ℕ} (hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg0 : ∀ z > 0, 0 ≤ g z) (hg1 : ∀ z > 0, g z ≤ 1) :
    Integrable (fun z ↦ gammaPDFReal (m : ℝ) 1 z * g z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hint_pdf := integrable_gammaPDFReal hm_pos one_pos
  refine hint_pdf.mono' ((measurable_gammaPDFReal (m : ℝ) 1).mul hg_meas).aestronglyMeasurable ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with z hz0
  rcases lt_or_gt_of_ne hz0 with hneg | hpos
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg), zero_mul, norm_zero]
  · have hpdf_nonneg := gammaPDFReal_nonneg hm_pos one_pos z
    rw [Real.norm_of_nonneg (mul_nonneg hpdf_nonneg (hg0 z hpos))]
    exact mul_le_of_le_one_right hpdf_nonneg (hg1 z hpos)

private lemma exp_prod_gamma_measureReal_gt_eq_split {m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ → ℝ} (hθ_meas : Measurable θ) (hθ_nonneg : ∀ z > 0, 0 ≤ θ z)
    {z_th : ℝ} (hz_th : 0 ≤ z_th) :
    (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
      {q : ℝ × ℝ | 0 < q.2 ∧ θ q.2 < q.1}) =
      (∫ z in Set.Ioo (0 : ℝ) z_th, (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-θ z - z)) +
        ∫ z in Set.Ioi z_th, (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-θ z - z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ θ q.2 < q.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (hθ_meas.comp measurable_snd) measurable_fst)
  rw [measureReal_def, Measure.prod_apply_symm hS]
  have hslice : ∀ z : ℝ,
      expMeasure 1 ((fun g₁ ↦ (g₁, z)) ⁻¹' S) =
        if 0 < z then ENNReal.ofReal (Real.exp (-θ z)) else 0 := by
    intro z
    by_cases hz : 0 < z
    · have hpre : (fun g₁ ↦ (g₁, z)) ⁻¹' S = Set.Ioi (θ z) := by
        ext g₁; simp [S, hz]
      rw [hpre, ite_eq_left hz, measure_Ioi_expMeasure one_pos (θ z),
        ite_eq_left (hθ_nonneg z hz), one_mul]
    · have hpre : (fun g₁ ↦ (g₁, z)) ⁻¹' S = ∅ := by
        ext g₁; simp [S, hz]
      rw [hpre, ite_eq_right hz, measure_empty]
  have hcongr_l : ∀ᵐ z ∂gammaMeasure (m : ℝ) 1,
      expMeasure 1 ((fun g₁ ↦ (g₁, z)) ⁻¹' S) =
        ENNReal.ofReal (Real.exp (-θ z)) := by
    filter_upwards [ae_pos_gammaMeasure (m : ℝ) 1] with z hz
    rw [hslice z, ite_eq_left hz]
  rw [lintegral_congr_ae hcongr_l]
  have hint_exp : Integrable (fun z ↦ Real.exp (-θ z)) (gammaMeasure (m : ℝ) 1) := by
    rw [integrable_gammaMeasure_iff hm_pos one_pos]
    exact integrable_gammaPDFReal_mul_of_le_one hm (by fun_prop)
      (fun z _ ↦ Real.exp_nonneg _)
      (fun z hz ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hθ_nonneg z hz)))
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z ↦ Real.exp_nonneg (-θ z))
    hint_exp.aestronglyMeasurable,
    integral_gammaMeasure_eq hm_pos one_pos]
  let f : ℝ → ℝ := fun z ↦ gammaPDFReal (m : ℝ) 1 z * Real.exp (-θ z)
  have hf_int : Integrable f := by
    dsimp [f]
    exact integrable_gammaPDFReal_mul_of_le_one hm (by fun_prop)
      (fun z _ ↦ Real.exp_nonneg _)
      (fun z hz ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hθ_nonneg z hz)))
  have hneg_zero : ∫ z in Set.Iic 0, f z = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    dsimp [f]
    rw [gammaPDFReal, ite_eq_right (not_le.mpr hz), zero_mul]
  have hsplit_univ : (∫ z, f z) = ∫ z in Set.Ioi 0, f z := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn, hneg_zero, zero_add]
  have hsplit_th : (∫ z in Set.Ioi 0, f z) =
      (∫ z in Set.Ioc 0 z_th, f z) + ∫ z in Set.Ioi z_th, f z := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hz_th,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
  have hfn_eq : ∀ z > (0 : ℝ),
      f z = (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-θ z - z) := by
    intro z hz
    dsimp [f]
    rw [gammaPDFReal_nat_eq hm hz.le]
    simp only [one_pow, one_div, one_mul]
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hleft : (∫ z in Set.Ioc 0 z_th, f z) =
      ∫ z in Set.Ioo (0 : ℝ) z_th, (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-θ z - z) := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ hfn_eq z hz.1
  have hright : (∫ z in Set.Ioi z_th, f z) =
      ∫ z in Set.Ioi z_th, (z ^ (m - 1) / ((m - 1)! : ℝ)) * Real.exp (-θ z - z) :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ hfn_eq z (hz_th.trans_lt hz)
  change (∫ z, f z) = _
  rw [hsplit_univ, hsplit_th, hleft, hright]

/-- Appendix A product-measure identity (`\eqref{e15}`–`\eqref{e22}`): under
`(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)` ($m \ge 1$), the probability of the joint lower-bound
event $\{E_1^{j,\min} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\min} > \beta\}$ given distances
$0 < d_1 \le d_K$ equals $R_1 + R_2$. -/
theorem fadingProbLower_eq_r1_add_r2 {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
      {q : ℝ × ℝ |
        p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
          sirThreshold p < minSirRadial q.1 q.2}) =
      r1Integral p m d₁ dK + r2Integral p m d₁ dK := by
  have hae : ({q : ℝ × ℝ |
      p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} : Set (ℝ × ℝ)) =ᵐ[(expMeasure 1).prod
          (gammaMeasure (m : ℝ) 1)]
      {q : ℝ × ℝ | 0 < q.2 ∧ max (theta1 p d₁ dK q.2) (theta2 p q.2) < q.1} := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
      with q hq
    exact (minHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp hd₁ hq.2).trans
      (and_iff_right hq.2).symm
  have hθ_meas : Measurable (fun z : ℝ ↦ max (theta1 p d₁ dK z) (theta2 p z)) := by
    dsimp [theta1, theta2]; fun_prop
  rw [measureReal_congr hae,
    exp_prod_gamma_measureReal_gt_eq_split hm hθ_meas
      (fun z hz ↦ max_theta1_theta2_nonneg hp d₁ dK hz.le)
      (zThresholdLower_pos hp hd₁ hdK).le]
  congr 1
  · rw [r1Integral_def, intervalIntegral.integral_of_le (zThresholdLower_pos hp hd₁ hdK).le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [max_eq_left ((theta2_lt_theta1_iff hp hd₁ hdK z).mpr hz.2).le, theta1_def]
    congr 2
    ring
  · rw [r2Integral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [Set.mem_Ioi] at hz
    have hle : theta1 p d₁ dK z ≤ theta2 p z := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hz.le ((theta2_lt_theta1_iff hp hd₁ hdK z).mp hlt)
    rw [max_eq_right hle, theta2_def]
    congr 2
    ring

/-- Appendix B product-measure identity (`\eqref{e24}`–`\eqref{e29}`): under
`(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)` ($m \ge 1$), the probability of the joint upper-bound
event $\{E_1^{j,\max} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\max} > \beta\}$ given distances
$0 < d_1 \le d_K$ equals $R_3 + R_4$. -/
theorem fadingProbUpper_eq_r3_add_r4 {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ dK : ℝ} (hd₁ : 0 < d₁) (hdK : 0 < dK) :
    (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
      {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
          sirThreshold p < maxSirRadial p d₁ dK q.1 q.2}) =
      r3Integral p m d₁ dK + r4Integral p m d₁ dK := by
  have hae : ({q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < maxSirRadial p d₁ dK q.1 q.2} : Set (ℝ × ℝ)) =ᵐ[(expMeasure 1).prod
          (gammaMeasure (m : ℝ) 1)]
      {q : ℝ × ℝ | 0 < q.2 ∧ max (theta3 p d₁ q.2) (theta4 p d₁ dK q.2) < q.1} := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
      with q hq
    exact (maxHarvestedEnergyRadial_gt_and_maxSirRadial_gt_iff hp hd₁ hdK hq.2).trans
      (and_iff_right hq.2).symm
  have hθ_meas : Measurable (fun z : ℝ ↦ max (theta3 p d₁ z) (theta4 p d₁ dK z)) := by
    dsimp [theta3, theta4]; fun_prop
  rw [measureReal_congr hae,
    exp_prod_gamma_measureReal_gt_eq_split hm hθ_meas
      (fun z hz ↦ max_theta3_theta4_nonneg hp hd₁ hdK hz.le)
      (zThresholdUpper_pos hp hd₁ hdK).le]
  congr 1
  · rw [r3Integral_def, intervalIntegral.integral_of_le (zThresholdUpper_pos hp hd₁ hdK).le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [max_eq_left ((theta4_lt_theta3_iff hp hd₁ hdK z).mpr hz.2).le, theta3_eq_sub hd₁]
    congr 2
    ring
  · rw [r4Integral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [Set.mem_Ioi] at hz
    have hle : theta3 p d₁ z ≤ theta4 p d₁ dK z := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hz.le ((theta4_lt_theta3_iff hp hd₁ hdK z).mp hlt)
    rw [max_eq_right hle, theta4_def]
    congr 2
    ring

/-- Appendix C product-measure identity (`\eqref{eq33}`–`\eqref{eq39}`): under
`(expMeasure 1).prod (gammaMeasure (m : ℝ) 1)` ($m \ge 1$), the probability of the Case C joint
event $\{E_1^{j,\max} > E_{\mathrm{th}} \wedge \Upsilon_1^{j,\min} > \beta\}$ given nearest
distance $d_1 > 0$ equals $R_5 + R_6$. -/
theorem fadingProbCaseC_eq_r5_add_r6 {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    (((expMeasure 1).prod (gammaMeasure (m : ℝ) 1)).real
      {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
          sirThreshold p < minSirRadial q.1 q.2}) =
      r5Integral p m d₁ + r6Integral p m d₁ := by
  have hae : ({q : ℝ × ℝ |
      p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
        sirThreshold p < minSirRadial q.1 q.2} : Set (ℝ × ℝ)) =ᵐ[(expMeasure 1).prod
          (gammaMeasure (m : ℝ) 1)]
      {q : ℝ × ℝ | 0 < q.2 ∧ max (theta5 p d₁ q.2) (theta6 p q.2) < q.1} := by
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
      with q hq
    exact (maxHarvestedEnergyRadial_gt_and_minSirRadial_gt_iff hp hd₁ hq.2).trans
      (and_iff_right hq.2).symm
  have hθ_meas : Measurable (fun z : ℝ ↦ max (theta5 p d₁ z) (theta6 p z)) := by
    dsimp [theta5, theta6, theta3, theta2]; fun_prop
  rw [measureReal_congr hae,
    exp_prod_gamma_measureReal_gt_eq_split hm hθ_meas
      (fun z hz ↦ max_theta5_theta6_nonneg hp d₁ hz.le)
      (zThresholdCaseC_pos hp hd₁).le]
  congr 1
  · rw [r5Integral_def, intervalIntegral.integral_of_le (zThresholdCaseC_pos hp hd₁).le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    rw [max_eq_left ((theta6_lt_theta5_iff hp hd₁ z).mpr hz.2).le, theta5_def, theta3_eq_sub hd₁]
    congr 2
    ring
  · rw [r6Integral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [Set.mem_Ioi] at hz
    have hle : theta5 p d₁ z ≤ theta6 p z := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hz.le ((theta6_lt_theta5_iff hp hd₁ z).mp hlt)
    rw [max_eq_right hle, theta6_def, theta2_def]
    congr 2
    ring

/-! ### Bounds and Ordering of Conditional Fading Integrals -/

/-- For $0 < d_1 \le d_K$ and $m \ge 1$, the conditional fading integrals satisfy
$0 \le R_1 + R_2 \le R_5 + R_6 \le R_3 + R_4 \le 1$. -/
theorem r1_add_r2_le_r5_add_r6_le_r3_add_r4 {p : NetworkParams} (hp : p.IsPositive)
    {m : ℕ} (hm : 1 ≤ m) {d₁ dK : ℝ} (hd₁ : 0 < d₁) (h1K : d₁ ≤ dK) :
    0 ≤ r1Integral p m d₁ dK + r2Integral p m d₁ dK ∧
      r1Integral p m d₁ dK + r2Integral p m d₁ dK ≤ r5Integral p m d₁ + r6Integral p m d₁ ∧
      r5Integral p m d₁ + r6Integral p m d₁ ≤ r3Integral p m d₁ dK + r4Integral p m d₁ dK ∧
      r3Integral p m d₁ dK + r4Integral p m d₁ dK ≤ 1 := by
  have hdK : 0 < dK := hd₁.trans_le h1K
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (m : ℝ) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos one_pos
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (gammaMeasure (m : ℝ) 1)
  have ⟨_, _, hα, hPt, hη, _, hτ, hξ, _, _, _, _⟩ := hp
  have hpow : dK ^ (-p.pathLoss) ≤ d₁ ^ (-p.pathLoss) := by
    rw [Real.rpow_neg hdK.le, Real.rpow_neg hd₁.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hd₁ p.pathLoss)
      (Real.rpow_le_rpow hd₁.le h1K hα.le)
  have hc : 0 ≤ p.efficiency * p.slotFraction * p.slotDuration * p.txPower := by positivity
  rw [← fadingProbLower_eq_r1_add_r2 hp hm hd₁ hdK,
    ← fadingProbCaseC_eq_r5_add_r6 hp hm hd₁,
    ← fadingProbUpper_eq_r3_add_r4 hp hm hd₁ hdK]
  refine ⟨measureReal_nonneg, ?_, ?_, measureReal_le_one⟩
  · have hae : ({q : ℝ × ℝ |
        p.energyThreshold < minHarvestedEnergyRadial p d₁ dK q.1 q.2 ∧
          sirThreshold p < minSirRadial q.1 q.2} : Set (ℝ × ℝ)) ≤ᵐ[μ]
        {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
          sirThreshold p < minSirRadial q.1 q.2} := by
      filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
        with q hq ⟨hE, hS⟩
      refine ⟨hE.trans_le ?_, hS⟩
      rw [minHarvestedEnergyRadial_def, maxHarvestedEnergyRadial_def]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow hq.2.le)) hc
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
  · have hae : ({q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
          sirThreshold p < minSirRadial q.1 q.2} : Set (ℝ × ℝ)) ≤ᵐ[μ]
        {q : ℝ × ℝ |
        p.energyThreshold < maxHarvestedEnergyRadial p d₁ q.1 q.2 ∧
          sirThreshold p < maxSirRadial p d₁ dK q.1 q.2} := by
      filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := 1) (b := (m : ℝ)) (s := 1)]
        with q hq ⟨hE, hS⟩
      refine ⟨hE, hS.trans_le ?_⟩
      rw [minSirRadial_def, maxSirRadial_def]
      have hd₁_neg : 0 < d₁ ^ (-p.pathLoss) := Real.rpow_pos_of_pos hd₁ _
      have hdK_neg : 0 < dK ^ (-p.pathLoss) := Real.rpow_pos_of_pos hdK _
      have h1 : q.1 / q.2 = (q.1 * d₁ ^ (-p.pathLoss)) / (d₁ ^ (-p.pathLoss) * q.2) := by
        rw [mul_comm (d₁ ^ (-p.pathLoss)) q.2, mul_div_mul_right _ _ hd₁_neg.ne']
      rw [h1]
      exact div_le_div_of_nonneg_left (mul_nonneg hq.1.le hd₁_neg.le)
        (mul_pos hdK_neg hq.2) (mul_le_mul_of_nonneg_right hpow hq.2.le)
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

end Papers.arxiv_2501_10743
