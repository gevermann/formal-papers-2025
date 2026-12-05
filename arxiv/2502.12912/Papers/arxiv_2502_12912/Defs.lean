module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Zammit, Christopher Zerafa, "A
   Simplified and Numerically Stable Approach to the BG/NBD Churn Prediction model",
   arXiv:2502.12912 (v1), https://arxiv.org/abs/2502.12912. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Beta

/-!
# Definitions for the Numerically Stable BG/NBD Churn Model

This module defines the BG/NBD zero-purchase churn probability expressions, inactivity horizon
definitions, and log-sum-exp stabilization terms from Zammit and Zerafa (`arXiv:2502.12912v1`).

## Main declarations

- `Papers.arxiv_2502_12912.inactivityWindowRaw`,
  `Papers.arxiv_2502_12912.inactivityWindow`: the literal and sign-corrected remaining
  inactivity window formulas.
- `Papers.arxiv_2502_12912.dropoutNumeratorTerm`,
  `Papers.arxiv_2502_12912.aliveNoPurchaseNumeratorTerm`,
  `Papers.arxiv_2502_12912.bgnbdLikelihood`,
  `Papers.arxiv_2502_12912.churnProbOrig`: the unsimplified BG/NBD churn probability
  $Pr(Y(t) = 0 \mid x, T, t_x, r, a, b, \alpha) = (A + B) / L$.
- `Papers.arxiv_2502_12912.churnProbSimplified`: the simplified negative-exponent probability.
- `Papers.arxiv_2502_12912.churnProbSimple`: the shorthand ratio $(B_1 E^\phi + B_2 F_t^\phi) /
  (B_1 E^\phi + B_2 G^\phi)$.
- `Papers.arxiv_2502_12912.logTermE`, `Papers.arxiv_2502_12912.logTermFt`,
  `Papers.arxiv_2502_12912.logTermG`, `Papers.arxiv_2502_12912.logMaxNum`,
  `Papers.arxiv_2502_12912.logMaxDen`, `Papers.arxiv_2502_12912.churnProbStable`: the
  log-sum-exp stabilized probability expression.

## Source correspondence

- `gig_churn_prediction_numerical_stability.tex`:
  - Section 2, Equation (1) (line 71): `inactivityWindowRaw` (the literal printed expression
    $\max(0, M - t_x + T)$) and `inactivityWindow` (the sign-corrected horizon
    $\max(0, M - (T - t_x))$; see `README.md#formalization-notes`).
  - Section 2, Equation (2) (line 75): `churnProbOrig`.
  - Section 2, Equation (3) (line 79): `dropoutNumeratorTerm`.
  - Section 2, Equation (4) (line 82): `aliveNoPurchaseNumeratorTerm`.
  - Section 2, Equation (5) (line 86): `bgnbdLikelihood`.
  - Section 2, Equation (7) (line 95): `churnProbSimplified`.
  - Section 3, Equation (8) (line 100): `churnProbSimple`.
  - Section 3, Equations (10)–(11) (lines 112–129): `logTermE`, `logTermFt`, `logTermG`,
    `logMaxNum`, `logMaxDen`, and `churnProbStable`.
-/

public section

namespace Papers.arxiv_2502_12912

open ProbabilityTheory Real

/-! ### Inactivity horizon definitions -/

/-- Uncorrected remaining inactivity horizon $\tilde{t}_{\mathrm{raw}} := \max(0, M - t_x + T)$,
where $M$ is the inactivity threshold, $t_x$ is the last purchase time, and $T$ is the current
observation time. -/
noncomputable def inactivityWindowRaw (M tx T : ℝ) : ℝ :=
  max 0 (M - tx + T)

lemma inactivityWindowRaw_def (M tx T : ℝ) :
    inactivityWindowRaw M tx T = max 0 (M - tx + T) := by
  rw [inactivityWindowRaw]

/-- Sign-corrected remaining inactivity horizon $\tilde{t} := \max(0, M - (T - t_x))$: the
additional future time required from $T$ to reach $M$ days of inactivity since the last purchase at
$t_x \le T$. -/
noncomputable def inactivityWindow (M tx T : ℝ) : ℝ :=
  max 0 (M - (T - tx))

lemma inactivityWindow_def (M tx T : ℝ) :
    inactivityWindow M tx T = max 0 (M - (T - tx)) := by
  rw [inactivityWindow]

/-! ### Unsimplified and simplified BG/NBD churn probabilities -/

/-- Common normalizing prefactor $\frac{\Gamma(r+x)\alpha^r}{B(a,b)\Gamma(r)}$ shared by the
BG/NBD numerator terms and marginal likelihood. -/
noncomputable def commonPrefactor (r a b α x : ℝ) : ℝ :=
  Real.Gamma (r + x) * α ^ r / (ProbabilityTheory.beta a b * Real.Gamma r)

lemma commonPrefactor_def (r a b α x : ℝ) :
    commonPrefactor r a b α x =
      Real.Gamma (r + x) * α ^ r / (ProbabilityTheory.beta a b * Real.Gamma r) := by
  rw [commonPrefactor]

/-- Numerator term $A = \frac{B(a+1, b+x-1)\Gamma(r+x)\alpha^r}{B(a,b)\Gamma(r)(\alpha+t_x)^{r+x}}$
representing customers who dropped out immediately after their $x$-th purchase at time $t_x$. -/
noncomputable def dropoutNumeratorTerm (r a b α x tx : ℝ) : ℝ :=
  ProbabilityTheory.beta (a + 1) (b + x - 1) * Real.Gamma (r + x) * α ^ r /
    (ProbabilityTheory.beta a b * Real.Gamma r * (α + tx) ^ (r + x))

lemma dropoutNumeratorTerm_def (r a b α x tx : ℝ) :
    dropoutNumeratorTerm r a b α x tx =
      ProbabilityTheory.beta (a + 1) (b + x - 1) * Real.Gamma (r + x) * α ^ r /
        (ProbabilityTheory.beta a b * Real.Gamma r * (α + tx) ^ (r + x)) := by
  rw [dropoutNumeratorTerm]

/-- Numerator term $B = \frac{B(a, b+x)\Gamma(r+x)\alpha^r}{B(a,b)\Gamma(r)(\alpha+T+t)^{r+x}}$
representing customers remaining alive at $T$ who make zero purchases during $(T, T+t]$. -/
noncomputable def aliveNoPurchaseNumeratorTerm (r a b α x T t : ℝ) : ℝ :=
  ProbabilityTheory.beta a (b + x) * Real.Gamma (r + x) * α ^ r /
    (ProbabilityTheory.beta a b * Real.Gamma r * (α + T + t) ^ (r + x))

lemma aliveNoPurchaseNumeratorTerm_def (r a b α x T t : ℝ) :
    aliveNoPurchaseNumeratorTerm r a b α x T t =
      ProbabilityTheory.beta a (b + x) * Real.Gamma (r + x) * α ^ r /
        (ProbabilityTheory.beta a b * Real.Gamma r * (α + T + t) ^ (r + x)) := by
  rw [aliveNoPurchaseNumeratorTerm]

/-- BG/NBD marginal likelihood $L(r, a, b, \alpha \mid x, t_x, T)$ of observing $x$ repeat
purchases with last purchase at $t_x$ over observation window $T$. -/
noncomputable def bgnbdLikelihood (r a b α x tx T : ℝ) : ℝ :=
  (Real.Gamma (r + x) * α ^ r / (ProbabilityTheory.beta a b * Real.Gamma r)) *
    (ProbabilityTheory.beta a (b + x) / (α + T) ^ (r + x) +
      ProbabilityTheory.beta (a + 1) (b + x - 1) / (α + tx) ^ (r + x))

lemma bgnbdLikelihood_def (r a b α x tx T : ℝ) :
    bgnbdLikelihood r a b α x tx T =
      (Real.Gamma (r + x) * α ^ r / (ProbabilityTheory.beta a b * Real.Gamma r)) *
        (ProbabilityTheory.beta a (b + x) / (α + T) ^ (r + x) +
          ProbabilityTheory.beta (a + 1) (b + x - 1) / (α + tx) ^ (r + x)) := by
  rw [bgnbdLikelihood]

/-- Unsimplified BG/NBD zero-purchase probability $Pr(Y(t) = 0 \mid x, T, t_x, r, a, b, \alpha) =
(A + B) / L$ over a future period of duration $t$. -/
noncomputable def churnProbOrig (r a b α x tx T t : ℝ) : ℝ :=
  (dropoutNumeratorTerm r a b α x tx + aliveNoPurchaseNumeratorTerm r a b α x T t) /
    bgnbdLikelihood r a b α x tx T

lemma churnProbOrig_def (r a b α x tx T t : ℝ) :
    churnProbOrig r a b α x tx T t =
      (dropoutNumeratorTerm r a b α x tx + aliveNoPurchaseNumeratorTerm r a b α x T t) /
        bgnbdLikelihood r a b α x tx T := by
  rw [churnProbOrig]

/-- Simplified BG/NBD zero-purchase probability written with negative exponents after cancelling
common Gamma, Beta, and scale prefactors. -/
noncomputable def churnProbSimplified (r a b α x tx T t : ℝ) : ℝ :=
  (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T + t) ^ (-(r + x))) /
    (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
      ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x)))

lemma churnProbSimplified_def (r a b α x tx T t : ℝ) :
    churnProbSimplified r a b α x tx T t =
      (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
          ProbabilityTheory.beta a (b + x) * (α + T + t) ^ (-(r + x))) /
        (ProbabilityTheory.beta (a + 1) (b + x - 1) * (α + tx) ^ (-(r + x)) +
          ProbabilityTheory.beta a (b + x) * (α + T) ^ (-(r + x))) := by
  rw [churnProbSimplified]

/-! ### Shorthand notation and log-sum-exp terms -/

/-- Beta weight $B_1 := B(a + 1, b + x - 1)$ associated with dropout at $t_x$. -/
noncomputable def betaAliveDropoutCoeff (a b x : ℝ) : ℝ :=
  ProbabilityTheory.beta (a + 1) (b + x - 1)

lemma betaAliveDropoutCoeff_def (a b x : ℝ) :
    betaAliveDropoutCoeff a b x = ProbabilityTheory.beta (a + 1) (b + x - 1) := by
  rw [betaAliveDropoutCoeff]

/-- Beta weight $B_2 := B(a, b + x)$ associated with remaining active through $T$. -/
noncomputable def betaAliveCoeff (a b x : ℝ) : ℝ :=
  ProbabilityTheory.beta a (b + x)

lemma betaAliveCoeff_def (a b x : ℝ) :
    betaAliveCoeff a b x = ProbabilityTheory.beta a (b + x) := by
  rw [betaAliveCoeff]

/-- Shifted recency offset $E := \alpha + t_x$. -/
def recencyOffset (α tx : ℝ) : ℝ :=
  α + tx

@[simp]
lemma recencyOffset_apply (α tx : ℝ) : recencyOffset α tx = α + tx := by
  rw [recencyOffset]

/-- Shifted forecast horizon offset $F_t := \alpha + T + t$. -/
def horizonOffset (α T t : ℝ) : ℝ :=
  α + T + t

@[simp]
lemma horizonOffset_apply (α T t : ℝ) : horizonOffset α T t = α + T + t := by
  rw [horizonOffset]

/-- Shifted observation offset $G := \alpha + T$. -/
def observationOffset (α T : ℝ) : ℝ :=
  α + T

@[simp]
lemma observationOffset_apply (α T : ℝ) : observationOffset α T = α + T := by
  rw [observationOffset]

/-- Negative shape-plus-count exponent $\phi := -(r + x)$. -/
def negShapePlusCount (r x : ℝ) : ℝ :=
  -(r + x)

@[simp]
lemma negShapePlusCount_apply (r x : ℝ) : negShapePlusCount r x = -(r + x) := by
  rw [negShapePlusCount]

/-- Shorthand zero-purchase probability ratio
$P_t = \frac{B_1 E^\phi + B_2 F_t^\phi}{B_1 E^\phi + B_2 G^\phi}$. -/
noncomputable def churnProbSimple (r a b α x tx T t : ℝ) : ℝ :=
  (betaAliveDropoutCoeff a b x * recencyOffset α tx ^ negShapePlusCount r x +
      betaAliveCoeff a b x * horizonOffset α T t ^ negShapePlusCount r x) /
    (betaAliveDropoutCoeff a b x * recencyOffset α tx ^ negShapePlusCount r x +
      betaAliveCoeff a b x * observationOffset α T ^ negShapePlusCount r x)

lemma churnProbSimple_def (r a b α x tx T t : ℝ) :
    churnProbSimple r a b α x tx T t =
      (betaAliveDropoutCoeff a b x * recencyOffset α tx ^ negShapePlusCount r x +
          betaAliveCoeff a b x * horizonOffset α T t ^ negShapePlusCount r x) /
        (betaAliveDropoutCoeff a b x * recencyOffset α tx ^ negShapePlusCount r x +
          betaAliveCoeff a b x * observationOffset α T ^ negShapePlusCount r x) := by
  rw [churnProbSimple]

/-- Log-domain term $K_E := \log(B(a + 1, b + x - 1)) - (r + x)\log(E)$. -/
noncomputable def logTermE (r a b α x tx : ℝ) : ℝ :=
  Real.log (betaAliveDropoutCoeff a b x) - (r + x) * Real.log (recencyOffset α tx)

lemma logTermE_def (r a b α x tx : ℝ) :
    logTermE r a b α x tx =
      Real.log (betaAliveDropoutCoeff a b x) - (r + x) * Real.log (recencyOffset α tx) := by
  rw [logTermE]

/-- Log-domain term $K_{F_t} := \log(B(a, b + x)) - (r + x)\log(F_t)$. -/
noncomputable def logTermFt (r a b α x T t : ℝ) : ℝ :=
  Real.log (betaAliveCoeff a b x) - (r + x) * Real.log (horizonOffset α T t)

lemma logTermFt_def (r a b α x T t : ℝ) :
    logTermFt r a b α x T t =
      Real.log (betaAliveCoeff a b x) - (r + x) * Real.log (horizonOffset α T t) := by
  rw [logTermFt]

/-- Log-domain term $K_G := \log(B(a, b + x)) - (r + x)\log(G)$. -/
noncomputable def logTermG (r a b α x T : ℝ) : ℝ :=
  Real.log (betaAliveCoeff a b x) - (r + x) * Real.log (observationOffset α T)

lemma logTermG_def (r a b α x T : ℝ) :
    logTermG r a b α x T =
      Real.log (betaAliveCoeff a b x) - (r + x) * Real.log (observationOffset α T) := by
  rw [logTermG]

/-- Maximum numerator log-term $K := \max(K_E, K_{F_t})$. -/
noncomputable def logMaxNum (r a b α x tx T t : ℝ) : ℝ :=
  max (logTermE r a b α x tx) (logTermFt r a b α x T t)

lemma logMaxNum_def (r a b α x tx T t : ℝ) :
    logMaxNum r a b α x tx T t = max (logTermE r a b α x tx) (logTermFt r a b α x T t) := by
  rw [logMaxNum]

/-- Maximum denominator log-term $K' := \max(K_E, K_G)$. -/
noncomputable def logMaxDen (r a b α x tx T : ℝ) : ℝ :=
  max (logTermE r a b α x tx) (logTermG r a b α x T)

lemma logMaxDen_def (r a b α x tx T : ℝ) :
    logMaxDen r a b α x tx T = max (logTermE r a b α x tx) (logTermG r a b α x T) := by
  rw [logMaxDen]

/-- Numerically stabilized log-sum-exp churn probability
$P_t := e^{K - K'}\left(\frac{e^{K_E - K} + e^{K_{F_t} - K}}{e^{K_E - K'} + e^{K_G - K'}}\right)$.
-/
noncomputable def churnProbStable (r a b α x tx T t : ℝ) : ℝ :=
  Real.exp (logMaxNum r a b α x tx T t - logMaxDen r a b α x tx T) *
    ((Real.exp (logTermE r a b α x tx - logMaxNum r a b α x tx T t) +
        Real.exp (logTermFt r a b α x T t - logMaxNum r a b α x tx T t)) /
      (Real.exp (logTermE r a b α x tx - logMaxDen r a b α x tx T) +
        Real.exp (logTermG r a b α x T - logMaxDen r a b α x tx T)))

lemma churnProbStable_def (r a b α x tx T t : ℝ) :
    churnProbStable r a b α x tx T t =
      Real.exp (logMaxNum r a b α x tx T t - logMaxDen r a b α x tx T) *
        ((Real.exp (logTermE r a b α x tx - logMaxNum r a b α x tx T t) +
            Real.exp (logTermFt r a b α x T t - logMaxNum r a b α x tx T t)) /
          (Real.exp (logTermE r a b α x tx - logMaxDen r a b α x tx T) +
            Real.exp (logTermG r a b α x T - logMaxDen r a b α x tx T))) := by
  rw [churnProbStable]

/-! ### Positivity lemmas under standard BG/NBD parameter assumptions -/

/-- Positivity of $B_1 = B(a + 1, b + x - 1)$ when $0 < a$ and $0 < b + x - 1$. -/
theorem betaAliveDropoutCoeff_pos {a b x : ℝ} (ha : 0 < a) (hbx : 0 < b + x - 1) :
    0 < betaAliveDropoutCoeff a b x :=
  ProbabilityTheory.beta_pos (by linarith) hbx

/-- Positivity of $B_2 = B(a, b + x)$ when $0 < a$ and $0 < b + x$. -/
theorem betaAliveCoeff_pos {a b x : ℝ} (ha : 0 < a) (hbx : 0 < b + x) :
    0 < betaAliveCoeff a b x :=
  ProbabilityTheory.beta_pos ha hbx

/-- Positivity of the common normalizing prefactor $\frac{\Gamma(r+x)\alpha^r}{B(a,b)\Gamma(r)}$. -/
theorem commonPrefactor_pos {r a b α x : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hα : 0 < α) (hrx : 0 < r + x) :
    0 < commonPrefactor r a b α x := by
  rw [commonPrefactor_def]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hrx) (Real.rpow_pos_of_pos hα r))
    (mul_pos (ProbabilityTheory.beta_pos ha hb) (Real.Gamma_pos_of_pos hr))

/-- Positivity of the BG/NBD marginal likelihood $L(r, a, b, \alpha \mid x, t_x, T)$. -/
theorem bgnbdLikelihood_pos {r a b α x tx T : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hα : 0 < α) (hbx1 : 0 < b + x - 1) (hbx : 0 < b + x) (hrx : 0 < r + x)
    (hE : 0 < α + tx) (hG : 0 < α + T) :
    0 < bgnbdLikelihood r a b α x tx T := by
  rw [bgnbdLikelihood_def]
  have hpre : 0 < Real.Gamma (r + x) * α ^ r / (ProbabilityTheory.beta a b * Real.Gamma r) :=
    commonPrefactor_pos ha hb hr hα hrx
  have ht1 : 0 < ProbabilityTheory.beta a (b + x) / (α + T) ^ (r + x) :=
    div_pos (ProbabilityTheory.beta_pos ha hbx) (Real.rpow_pos_of_pos hG (r + x))
  have ht2 : 0 < ProbabilityTheory.beta (a + 1) (b + x - 1) / (α + tx) ^ (r + x) :=
    div_pos (ProbabilityTheory.beta_pos (by linarith) hbx1) (Real.rpow_pos_of_pos hE (r + x))
  exact mul_pos hpre (add_pos ht1 ht2)

end Papers.arxiv_2502_12912
