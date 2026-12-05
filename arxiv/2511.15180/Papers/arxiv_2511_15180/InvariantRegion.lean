module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geng Chen, Faris A. El-Katri, Yanbo Hu, and
   Yannan Shen, "Singularity formation for the supersonic inward wave of compressible Euler
   equations with radial symmetry", arXiv:2511.15180 (2025; staged TeX gamma3_Nov12.tex),
   https://arxiv.org/abs/2511.15180. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15180.Riccati

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invariant Domain for Supersonic Inward Radial Euler Waves

This module formalizes the invariant-region definitions, initial-data conditions, characteristic
radial lower bounds, and the main invariant-domain theorem (Lemma 3.1,
`\eqref{3.8}`) from Section 3 of `arXiv:2511.15180` (`gamma3_Nov12.tex`):

1. **Invariant-region thresholds and lifespan bound**:
   - $\alpha_* = \frac{2 m (\underline{u} + \overline{h})}{r_0}
     \overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$ (`alphaLowerStar`),
   - $\alpha^* = (\overline{h} / \underline{h})^{\frac{\gamma + 1}{2(\gamma - 1)}}
     \overline{\alpha}$ (`alphaUpperStar`),
   - $\beta_{\mathrm{thr}} = \frac{(\gamma + 1) r_2 \underline{\alpha}^2}{2 m \overline{u}}
     (e^{-1}\underline{h})^{-\frac{\gamma - 3}{2(\gamma - 1)}}$ (`betaThresholdLower`),
   - $\widetilde{T} = \min\left\{\frac{r_1 - r_0}{\underline{u} + 2\overline{h}},
     \frac{2}{(\gamma - 1)\alpha^*}
     (e^{-1}\underline{h})^{\frac{\gamma - 3}{2(\gamma - 1)}}\right\}$ (`maxExistenceTimeTilde`).
2. **Supersonic inward initial data and invariant region**: `IsSupersonicInwardInitialData`
   (`\eqref{3.1}`, `\eqref{3.3}`, `\eqref{3.4}`), `InInvariantRegion` (`\eqref{3.8}`), and
   `InInvariantRegionClosure` (`\eqref{3.9}`).
3. **Invariant-region theorem (`invariantRegion_on_charLensOmega`, Lemma 3.1 `\label{lem1}`)**:
   For $\gamma \ge 3$ and any `C²` smooth radial compressible Euler solution $(h, u)$ on an open
   neighborhood of the characteristic lens $\Omega_T$ ($0 \le T \le \min\{\widetilde{T}, t_m\}$)
   satisfying the supersonic inward initial-data conditions on $[r_1, r_2]$, every
   $(r, t) \in \Omega_T$ satisfies $-(\underline{u} + \overline{h}) < u(r, t) < -\overline{u}$,
   $e^{-1}\underline{h} < h(r, t) < \overline{h}$, $c_2(r, t) < -\frac{1}{2}\overline{u}$,
   $\alpha_* < \tilde{\alpha}(r, t) < \alpha^*$, and $\tilde{\beta}(r, t) < -\overline{\beta}$.

## Main declarations

- `Papers.arxiv_2511_15180.alphaLowerStar`, `Papers.arxiv_2511_15180.alphaUpperStar`,
  `Papers.arxiv_2511_15180.betaThresholdLower`, `Papers.arxiv_2511_15180.maxExistenceTimeTilde`
- `Papers.arxiv_2511_15180.weightedAlphaAt`, `Papers.arxiv_2511_15180.weightedBetaAt`,
  `Papers.arxiv_2511_15180.dualWeightedAlphaAt`
- `Papers.arxiv_2511_15180.IsSupersonicInwardInitialData`,
  `Papers.arxiv_2511_15180.InInvariantRegion`,
  `Papers.arxiv_2511_15180.InInvariantRegionClosure`
- `Papers.arxiv_2511_15180.char1_radial_lower_bound`,
  `Papers.arxiv_2511_15180.invariantRegion_on_charLensOmega`

## Source correspondence

- `arXiv:2511.15180` (`gamma3_Nov12.tex`), Section 3:
  - `\eqref{3.1}`, `\eqref{3.2}`, `\eqref{3.3}`, `\eqref{3.4}`: `IsSupersonicInwardInitialData`,
    `alphaLowerStar`, `alphaUpperStar`, `betaThresholdLower`.
  - `\eqref{3.5}`: `maxExistenceTimeTilde`, `le_maxExistenceTimeBounds`.
  - `\eqref{3.11}`: `char1_radial_lower_bound`.
  - Lemma 3.1 (`\label{lem1}`, `\eqref{3.8}`): `invariantRegion_on_charLensOmega`.

## Formalization Notes

- In `arXiv:2511.15180` (`gamma3_Nov12.tex`), `\eqref{3.2}` writes $u_0'(r) \pm h_0'(r)$ without the
  factor $\frac{2}{\gamma - 1}$ from `\eqref{2.5}` (which equals $1$ when $\gamma = 3$);
  `\eqref{3.4}` and `\eqref{3.5}` use $\underline{h}^{\mp \frac{\gamma - 3}{2(\gamma - 1)}}$ where
  bounding the interior lower bound $h(r, t) > e^{-1}\underline{h}$ on $\Omega_T$ for $\gamma > 3$
  requires $(e^{-1}\underline{h})^{\mp \frac{\gamma - 3}{2(\gamma - 1)}}$; and `\eqref{3.4}` /
  `\eqref{3.21}` write $2 m \underline{u}$ in the denominator of the $\overline{\beta}$ threshold
  where the interior velocity bound $-(\underline{u} + \overline{h}) < u < -\overline{u}$ yields
  $-c_1 > \overline{u}$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2511_15180

@[expose] public section

noncomputable section

open Filter Metric Set Topology

/-! ### 1. Invariant-Region Thresholds and Lifespan Bound -/

/-- Lower invariant-region threshold for $\tilde{\alpha}$:
$\alpha_* = \frac{2 m (\underline{u} + \overline{h})}{r_0}
\overline{h}^{\frac{\gamma - 3}{2(\gamma - 1)}}$. -/
def alphaLowerStar (m : ℕ) (γ r₀ hBarHi uBarLo : ℝ) : ℝ :=
  (2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ

/-- Unfolding lemma for `alphaLowerStar`. -/
theorem alphaLowerStar_def (m : ℕ) (γ r₀ hBarHi uBarLo : ℝ) :
    alphaLowerStar m γ r₀ hBarHi uBarLo =
      (2 * (m : ℝ) * (uBarLo + hBarHi) / r₀) * hBarHi ^ weightExponent γ := rfl

@[simp, grind =]
theorem alphaLowerStar_three (m : ℕ) (r₀ hBarHi uBarLo : ℝ) :
    alphaLowerStar m 3 r₀ hBarHi uBarLo = 2 * (m : ℝ) * (uBarLo + hBarHi) / r₀ := by
  simp [alphaLowerStar_def]

theorem alphaLowerStar_pos {m : ℕ} {γ r₀ hBarHi uBarLo : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hh : 0 < hBarHi) (hu : 0 < uBarLo) :
    0 < alphaLowerStar m γ r₀ hBarHi uBarLo := by
  rw [alphaLowerStar_def]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hpow : 0 < hBarHi ^ weightExponent γ := Real.rpow_pos_of_pos hh _
  positivity

/-- Upper invariant-region threshold for $\tilde{\alpha}$:
$\alpha^* = \left(\frac{\overline{h}}{\underline{h}}\right)^{\frac{\gamma + 1}{2(\gamma - 1)}}
\overline{\alpha}$. -/
def alphaUpperStar (γ hBarLo hBarHi αBarHi : ℝ) : ℝ :=
  (hBarHi / hBarLo) ^ dualWeightExponent γ * αBarHi

/-- Unfolding lemma for `alphaUpperStar`. -/
theorem alphaUpperStar_def (γ hBarLo hBarHi αBarHi : ℝ) :
    alphaUpperStar γ hBarLo hBarHi αBarHi =
      (hBarHi / hBarLo) ^ dualWeightExponent γ * αBarHi := rfl

@[simp, grind =]
theorem alphaUpperStar_three (hBarLo hBarHi αBarHi : ℝ) :
    alphaUpperStar 3 hBarLo hBarHi αBarHi = (hBarHi / hBarLo) * αBarHi := by
  simp [alphaUpperStar_def]

theorem alphaUpperStar_pos {γ hBarLo hBarHi αBarHi : ℝ}
    (hhLo : 0 < hBarLo) (hhHi : 0 < hBarHi) (hα : 0 < αBarHi) :
    0 < alphaUpperStar γ hBarLo hBarHi αBarHi := by
  rw [alphaUpperStar_def]
  have hpow : 0 < (hBarHi / hBarLo) ^ dualWeightExponent γ :=
    Real.rpow_pos_of_pos (div_pos hhHi hhLo) _
  positivity

theorem alphaBarHi_lt_alphaUpperStar {γ hBarLo hBarHi αBarHi : ℝ}
    (hγ : 3 ≤ γ) (hhLo : 0 < hBarLo) (hh : hBarLo < hBarHi) (hα : 0 < αBarHi) :
    αBarHi < alphaUpperStar γ hBarLo hBarHi αBarHi := by
  rw [alphaUpperStar_def]
  have hratio : 1 < hBarHi / hBarLo := (one_lt_div hhLo).2 hh
  have hexp : 0 < dualWeightExponent γ := by
    rw [dualWeightExponent_def]
    have : 0 < γ + 1 := by linarith
    have : 0 < 2 * (γ - 1) := by linarith
    positivity
  have hpow : 1 < (hBarHi / hBarLo) ^ dualWeightExponent γ := Real.one_lt_rpow hratio hexp
  nlinarith

/-- Lower threshold on $\overline{\beta}$ ensuring $\partial_2 \tilde{\alpha} > 0$ at
$\tilde{\alpha} = \alpha_*$:
$\beta_{\mathrm{thr}} = \frac{(\gamma + 1) r_2 \underline{\alpha}^2}{2 m \overline{u}}
(e^{-1}\underline{h})^{-\frac{\gamma - 3}{2(\gamma - 1)}}$. -/
def betaThresholdLower (m : ℕ) (γ r₂ hBarLo uBarHi αBarLo : ℝ) : ℝ :=
  ((γ + 1) * r₂ * αBarLo ^ 2 / (2 * (m : ℝ) * uBarHi)) *
    (Real.exp (-1) * hBarLo) ^ (-weightExponent γ)

/-- Unfolding lemma for `betaThresholdLower`. -/
theorem betaThresholdLower_def (m : ℕ) (γ r₂ hBarLo uBarHi αBarLo : ℝ) :
    betaThresholdLower m γ r₂ hBarLo uBarHi αBarLo =
      ((γ + 1) * r₂ * αBarLo ^ 2 / (2 * (m : ℝ) * uBarHi)) *
        (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) := rfl

@[simp, grind =]
theorem betaThresholdLower_three (m : ℕ) (r₂ hBarLo uBarHi αBarLo : ℝ) :
    betaThresholdLower m 3 r₂ hBarLo uBarHi αBarLo =
      (3 + 1) * r₂ * αBarLo ^ 2 / (2 * (m : ℝ) * uBarHi) := by
  simp [betaThresholdLower_def]

/-- Lifespan bound $\widetilde{T} = \min\left\{\frac{r_1 - r_0}{\underline{u} + 2\overline{h}},
\frac{2}{(\gamma - 1)\alpha^*} (e^{-1}\underline{h})^{\frac{\gamma - 3}{2(\gamma - 1)}}\right\}$. -/
def maxExistenceTimeTilde (m : ℕ) (γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi : ℝ) : ℝ :=
  let _ := m
  min ((r₁ - r₀) / (uBarLo + 2 * hBarHi))
    ((2 / ((γ - 1) * alphaUpperStar γ hBarLo hBarHi αBarHi)) *
      (Real.exp (-1) * hBarLo) ^ weightExponent γ)

/-- Unfolding lemma for `maxExistenceTimeTilde`. -/
theorem maxExistenceTimeTilde_def (m : ℕ) (γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi : ℝ) :
    maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi =
      min ((r₁ - r₀) / (uBarLo + 2 * hBarHi))
        ((2 / ((γ - 1) * alphaUpperStar γ hBarLo hBarHi αBarHi)) *
          (Real.exp (-1) * hBarLo) ^ weightExponent γ) := rfl

theorem maxExistenceTimeTilde_pos {m : ℕ} {γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi : ℝ}
    (hγ : 3 ≤ γ) (hr : r₀ < r₁) (hhLo : 0 < hBarLo) (hhHi : 0 < hBarHi)
    (hu : 0 < uBarLo) (hα : 0 < αBarHi) :
    0 < maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi := by
  rw [maxExistenceTimeTilde_def, lt_min_iff]
  refine ⟨?_, ?_⟩
  · have : 0 < r₁ - r₀ := sub_pos.2 hr
    positivity
  · have hαs : 0 < alphaUpperStar γ hBarLo hBarHi αBarHi := alphaUpperStar_pos hhLo hhHi hα
    have hγ1 : 0 < γ - 1 := by linarith
    have hexp : 0 < (Real.exp (-1) * hBarLo) ^ weightExponent γ :=
      Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hhLo) _
    positivity

theorem le_maxExistenceTimeBounds {m : ℕ} {γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi T : ℝ}
    (hγ : 3 ≤ γ) (hhLo : 0 < hBarLo) (hhHi : 0 < hBarHi) (hu : 0 < uBarLo) (hα : 0 < αBarHi)
    (hT : T ≤ maxExistenceTimeTilde m γ r₀ r₁ hBarLo hBarHi uBarLo αBarHi) :
    r₀ ≤ r₁ - (uBarLo + 2 * hBarHi) * T ∧
      (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
        alphaUpperStar γ hBarLo hBarHi αBarHi * T ≤ 2 / (γ - 1) := by
  rw [maxExistenceTimeTilde_def, le_min_iff] at hT
  have hden1 : 0 < uBarLo + 2 * hBarHi := by positivity
  have hαs : 0 < alphaUpperStar γ hBarLo hBarHi αBarHi := alphaUpperStar_pos hhLo hhHi hα
  have hγ1 : 0 < γ - 1 := by linarith
  have hbase : 0 < Real.exp (-1) * hBarLo := mul_pos (Real.exp_pos _) hhLo
  have hpow_pos : 0 < (Real.exp (-1) * hBarLo) ^ weightExponent γ := Real.rpow_pos_of_pos hbase _
  refine ⟨?_, ?_⟩
  · have h1 : (uBarLo + 2 * hBarHi) * T ≤ r₁ - r₀ := by
      have := (le_div_iff₀' hden1).1 hT.1
      linarith
    linarith
  · have h2 : T * ((γ - 1) * alphaUpperStar γ hBarLo hBarHi αBarHi) ≤
        2 * (Real.exp (-1) * hBarLo) ^ weightExponent γ := by
      have hdiv : T / (Real.exp (-1) * hBarLo) ^ weightExponent γ ≤
          2 / ((γ - 1) * alphaUpperStar γ hBarLo hBarHi αBarHi) :=
        (div_le_iff₀ hpow_pos).2 hT.2
      have hmul := (div_le_div_iff₀ hpow_pos (mul_pos hγ1 hαs)).1 hdiv
      linarith
    have hpow_inv : (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
        (Real.exp (-1) * hBarLo) ^ weightExponent γ = 1 := by
      rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero]
    rw [le_div_iff₀' hγ1]
    calc
      (γ - 1) * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
          alphaUpperStar γ hBarLo hBarHi αBarHi * T)
          = (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
              (T * ((γ - 1) * alphaUpperStar γ hBarLo hBarHi αBarHi)) := by ring
      _ ≤ (Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            (2 * (Real.exp (-1) * hBarLo) ^ weightExponent γ) := by gcongr
      _ = 2 * ((Real.exp (-1) * hBarLo) ^ (-weightExponent γ) *
            (Real.exp (-1) * hBarLo) ^ weightExponent γ) := by ring
      _ = 2 := by rw [hpow_inv, mul_one]

/-! ### 2. Initial Data and Invariant-Region Predicates -/

/-- Pointwise weighted gradient variable $\tilde{\alpha}(r, t)$ for $(h, u)$. -/
def weightedAlphaAt (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  weightedAlpha γ (h r t) (gradAlpha m γ r (h r t) (u r t) (partialR h r t) (partialR u r t))

/-- Unfolding lemma for `weightedAlphaAt`. -/
theorem weightedAlphaAt_def (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) :
    weightedAlphaAt m γ h u r t =
      weightedAlpha γ (h r t)
        (gradAlpha m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)) := rfl

/-- Pointwise weighted gradient variable $\tilde{\beta}(r, t)$ for $(h, u)$. -/
def weightedBetaAt (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  weightedBeta γ (h r t) (gradBeta m γ r (h r t) (u r t) (partialR h r t) (partialR u r t))

/-- Unfolding lemma for `weightedBetaAt`. -/
theorem weightedBetaAt_def (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) :
    weightedBetaAt m γ h u r t =
      weightedBeta γ (h r t)
        (gradBeta m γ r (h r t) (u r t) (partialR h r t) (partialR u r t)) := rfl

/-- Pointwise dual-weighted gradient variable $h(r, t)^{-\frac{\gamma+1}{2(\gamma-1)}}
\tilde{\alpha}(r, t)$ appearing in `\eqref{3.22}`. -/
def dualWeightedAlphaAt (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  h r t ^ (-dualWeightExponent γ) * weightedAlphaAt m γ h u r t

/-- Unfolding lemma for `dualWeightedAlphaAt`. -/
theorem dualWeightedAlphaAt_def (m : ℕ) (γ : ℝ) (h u : ℝ → ℝ → ℝ) (r t : ℝ) :
    dualWeightedAlphaAt m γ h u r t =
      h r t ^ (-dualWeightExponent γ) * weightedAlphaAt m γ h u r t := rfl

/-- Supersonic inward initial-data hypotheses (`\eqref{3.1}`, `\eqref{3.3}`, `\eqref{3.4}`) on
$[r_1, r_2]$ for $\gamma \ge 3$ and $m \ge 1$. -/
def IsSupersonicInwardInitialData
    (m : ℕ) (γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi : ℝ)
    (h u : ℝ → ℝ → ℝ) : Prop :=
  0 < m ∧ 3 ≤ γ ∧
    0 < r₀ ∧ r₀ < r₁ ∧ r₁ < r₂ ∧
    0 < hBarLo ∧ hBarLo < hBarHi ∧ hBarHi < (1 / 2) * uBarHi ∧ uBarHi < uBarLo ∧
    0 < αBarLo ∧ αBarLo < αBarHi ∧ 0 < βBarHi ∧
    alphaLowerStar m γ r₀ hBarHi uBarLo ≤ αBarLo ∧
    betaThresholdLower m γ r₂ hBarLo uBarHi αBarLo < βBarHi ∧
    (∀ r ∈ Set.Icc r₁ r₂,
      hBarLo < h r 0 ∧ h r 0 < hBarHi ∧ -uBarLo < u r 0 ∧ u r 0 < -uBarHi) ∧
    (∀ r ∈ Set.Icc r₁ r₂,
      αBarLo < weightedAlphaAt m γ h u r 0 ∧
        weightedAlphaAt m γ h u r 0 < αBarHi ∧
        weightedBetaAt m γ h u r 0 < -βBarHi)

/-- Strict invariant-region predicate (`\eqref{3.8}`) at a point `p = (r, t)`. -/
def InInvariantRegion
    (m : ℕ) (γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi : ℝ)
    (h u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  -(uBarLo + hBarHi) < u p.1 p.2 ∧ u p.1 p.2 < -uBarHi ∧
    Real.exp (-1) * hBarLo < h p.1 p.2 ∧ h p.1 p.2 < hBarHi ∧
    charSpeed2 (u p.1 p.2) (h p.1 p.2) < -(1 / 2) * uBarHi ∧
    alphaLowerStar m γ r₀ hBarHi uBarLo < weightedAlphaAt m γ h u p.1 p.2 ∧
    weightedAlphaAt m γ h u p.1 p.2 < alphaUpperStar γ hBarLo hBarHi αBarHi ∧
    weightedBetaAt m γ h u p.1 p.2 < -βBarHi

/-- Non-strict closure (`\eqref{3.9}`) of the invariant region at a point `p = (r, t)`. -/
def InInvariantRegionClosure
    (m : ℕ) (γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi : ℝ)
    (h u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  -(uBarLo + hBarHi) ≤ u p.1 p.2 ∧ u p.1 p.2 ≤ -uBarHi ∧
    Real.exp (-1) * hBarLo ≤ h p.1 p.2 ∧ h p.1 p.2 ≤ hBarHi ∧
    charSpeed2 (u p.1 p.2) (h p.1 p.2) ≤ -(1 / 2) * uBarHi ∧
    alphaLowerStar m γ r₀ hBarHi uBarLo ≤ weightedAlphaAt m γ h u p.1 p.2 ∧
    weightedAlphaAt m γ h u p.1 p.2 ≤ alphaUpperStar γ hBarLo hBarHi αBarHi ∧
    weightedBetaAt m γ h u p.1 p.2 ≤ -βBarHi

theorem InInvariantRegion.toClosure
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi : ℝ}
    {h u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hp : InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p) :
    InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le⟩

/-- On the initial slice $t = 0$, every point $(r, 0) \in \Omega_T$ lies strictly inside the
invariant region. -/
theorem inInvariantRegion_at_zero
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T : ℝ}
    {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    {r : ℝ} (hp : (r, 0) ∈ charLensOmega rBar₁ rBar₂ T) :
    InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r, 0) := by
  obtain ⟨_, hγ, _, _, _, hhLo, hh, hh_u, hu, hαLo_pos, hα, _, hαLo, _, hinit_hu, hinit_ab⟩ := hinit
  obtain ⟨_, _, hr1, hr2⟩ := hp
  rw [hrBar₁₀] at hr1
  rw [hrBar₂₀] at hr2
  have hrIcc : r ∈ Set.Icc r₁ r₂ := ⟨hr1, hr2⟩
  obtain ⟨hh_gt, hh_lt, hu_gt, hu_lt⟩ := hinit_hu r hrIcc
  obtain ⟨hα_gt, hα_lt, hβ_lt⟩ := hinit_ab r hrIcc
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ⟨by linarith, hu_lt, ?_, hh_lt, ?_, ?_, ?_, hβ_lt⟩
  · nlinarith
  · rw [charSpeed2_def]
    linarith
  · exact hαLo.trans_lt hα_gt
  · exact hα_lt.trans (alphaBarHi_lt_alphaUpperStar hγ hhLo hh (hαLo_pos.trans hα))

/-! ### 3. Characteristic Radial Bounds and Regularity on the Non-Degenerate Locus -/

/-- Radial lower bound (`\eqref{3.11}`): along any `1`-characteristic $r_1$ remaining inside
$\Omega_T$ on $[0, t^*]$ with $r_1(0) \ge r_1$ and $-(\underline{u} + \overline{h}) \le u$,
$h \le \overline{h}$, one has $r_0 \le r_1(s)$ for all $s \in [0, t^*]$. -/
theorem char1_radial_lower_bound
    {h u : ℝ → ℝ → ℝ} {r₁ : ℝ → ℝ} {r₀ r₁₀ hBarHi uBarLo tStar : ℝ}
    (hr₁_curve : IsCharCurve1On h u r₁ (Set.Icc 0 tStar))
    (hr₁₀ : r₁₀ ≤ r₁ 0)
    (htStar : 0 ≤ tStar)
    (hT_bound : r₀ ≤ r₁₀ - (uBarLo + 2 * hBarHi) * tStar)
    (hu_low : ∀ s ∈ Set.Icc 0 tStar, -(uBarLo + hBarHi) ≤ u (r₁ s) s)
    (hu_high : ∀ s ∈ Set.Icc 0 tStar, u (r₁ s) s ≤ 0)
    (hh_low : ∀ s ∈ Set.Icc 0 tStar, 0 ≤ h (r₁ s) s)
    (hh_high : ∀ s ∈ Set.Icc 0 tStar, h (r₁ s) s ≤ hBarHi) :
    ∀ s ∈ Set.Icc 0 tStar, r₀ ≤ r₁ s := by
  have hsum_nonneg : 0 ≤ uBarLo + 2 * hBarHi := by
    have h0 : (0 : ℝ) ∈ Set.Icc 0 tStar := ⟨le_rfl, htStar⟩
    have h1 := hu_low 0 h0
    have h2 := hu_high 0 h0
    have h3 := hh_low 0 h0
    have h4 := hh_high 0 h0
    linarith
  have hderiv : ∀ s ∈ Set.Ioo 0 tStar,
      HasDerivAt (fun τ ↦ r₁ τ + (uBarLo + 2 * hBarHi) * τ)
        (u (r₁ s) s - h (r₁ s) s + (uBarLo + 2 * hBarHi)) s := by
    intro s hs
    have h1 := hr₁_curve s (Set.Ioo_subset_Icc_self hs)
    have h2 : HasDerivAt (fun τ : ℝ ↦ (uBarLo + 2 * hBarHi) * τ) (uBarLo + 2 * hBarHi) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (uBarLo + 2 * hBarHi)
    exact h1.add h2
  have hcont : ContinuousOn (fun τ ↦ r₁ τ + (uBarLo + 2 * hBarHi) * τ) (Set.Icc 0 tStar) := by
    intro s hs
    exact ((hr₁_curve s hs).continuousAt.continuousWithinAt).add
      (continuousWithinAt_const.mul continuousWithinAt_id)
  have hmono : MonotoneOn (fun τ ↦ r₁ τ + (uBarLo + 2 * hBarHi) * τ) (Set.Icc 0 tStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      have hsIcc := Set.Ioo_subset_Icc_self hs
      have h1 := hu_low s hsIcc
      have h2 := hh_high s hsIcc
      linarith
  intro s hs
  have hle := hmono ⟨le_rfl, htStar⟩ hs hs.1
  simp only [mul_zero, add_zero] at hle
  have hst : (uBarLo + 2 * hBarHi) * s ≤ (uBarLo + 2 * hBarHi) * tStar :=
    mul_le_mul_of_nonneg_left hs.2 hsum_nonneg
  linarith

/-- Open subset of `U` where sound speed $h > 0$ and both characteristic speeds $c_1, c_2$
are nonzero, so the weighted gradient variables $\tilde{\alpha}, \tilde{\beta}$ are $C^1$. -/
abbrev NondegLocus (U : Set (ℝ × ℝ)) (h u : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  U ∩ {p : ℝ × ℝ | 0 < h p.1 p.2 ∧
    charSpeed1 (u p.1 p.2) (h p.1 p.2) ≠ 0 ∧
    charSpeed2 (u p.1 p.2) (h p.1 p.2) ≠ 0}

theorem nondegLocus_properties
    {m : ℕ} {γ : ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u) :
    IsOpen (NondegLocus U h u) ∧
      ContDiffOn ℝ 1 (Function.uncurry (weightedAlphaAt m γ h u)) (NondegLocus U h u) ∧
      ContDiffOn ℝ 1 (Function.uncurry (weightedBetaAt m γ h u)) (NondegLocus U h u) ∧
      ContDiffOn ℝ 1 (Function.uncurry (dualWeightedAlphaAt m γ h u)) (NondegLocus U h u) := by
  have ⟨hhC2, huC2, hsm⟩ := hsol
  have hhC1 : ContDiffOn ℝ 1 (Function.uncurry h) U := hhC2.of_le one_le_two
  have huC1 : ContDiffOn ℝ 1 (Function.uncurry u) U := huC2.of_le one_le_two
  obtain ⟨hhrC1, _, _⟩ := partial_tr_eq_partial_rt_of_contDiffOn hU hhC2
  obtain ⟨hurC1, _, _⟩ := partial_tr_eq_partial_rt_of_contDiffOn hU huC2
  have hc1_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charSpeed1 (u p.1 p.2) (h p.1 p.2)) U :=
    huC1.continuousOn.sub hhC1.continuousOn
  have hc2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charSpeed2 (u p.1 p.2) (h p.1 p.2)) U :=
    huC1.continuousOn.add hhC1.continuousOn
  have hU₀_open : IsOpen (NondegLocus U h u) := by
    have ho1 := hhC1.continuousOn.isOpen_inter_preimage hU (isOpen_Ioi (a := (0 : ℝ)))
    have ho2 := hc1_cont.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℝ)))
    have ho3 := hc2_cont.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℝ)))
    have heq : NondegLocus U h u =
        (U ∩ Function.uncurry h ⁻¹' Set.Ioi 0) ∩
        ((U ∩ (fun p : ℝ × ℝ ↦ charSpeed1 (u p.1 p.2) (h p.1 p.2)) ⁻¹' {0}ᶜ) ∩
         (U ∩ (fun p : ℝ × ℝ ↦ charSpeed2 (u p.1 p.2) (h p.1 p.2)) ⁻¹' {0}ᶜ)) := by
      ext p
      simp only [NondegLocus, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact ho1.inter (ho2.inter ho3)
  have hU₀U : NondegLocus U h u ⊆ U := Set.inter_subset_left
  have hhU₀ : ContDiffOn ℝ 1 (Function.uncurry h) (NondegLocus U h u) := hhC1.mono hU₀U
  have huU₀ : ContDiffOn ℝ 1 (Function.uncurry u) (NondegLocus U h u) := huC1.mono hU₀U
  have hhrU₀ : ContDiffOn ℝ 1 (Function.uncurry (partialR h)) (NondegLocus U h u) :=
    hhrC1.mono hU₀U
  have hurU₀ : ContDiffOn ℝ 1 (Function.uncurry (partialR u)) (NondegLocus U h u) :=
    hurC1.mono hU₀U
  have hpow_c1 : ∀ q : ℝ,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ h p.1 p.2 ^ q) (NondegLocus U h u) := fun q ↦
    ((contDiffOn_const.mul (hhU₀.log fun p hp ↦ hp.2.1.ne')).exp).congr fun p hp ↦ by
      rw [Real.rpow_def_of_pos hp.2.1]
      dsimp only [Function.uncurry]
      ring_nf
  have hpow1 := hpow_c1 (weightExponent γ)
  have hpow2 := hpow_c1 (-dualWeightExponent γ)
  have hα_c1 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ gradAlpha m γ p.1 (h p.1 p.2) (u p.1 p.2)
        (partialR h p.1 p.2) (partialR u p.1 p.2)) (NondegLocus U h u) := by
    have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (m : ℝ) * h p.1 p.2 * u p.1 p.2)
        (NondegLocus U h u) := (contDiffOn_const.mul hhU₀).mul huU₀
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * charSpeed2 (u p.1 p.2) (h p.1 p.2))
        (NondegLocus U h u) := contDiff_fst.contDiffOn.mul (huU₀.add hhU₀)
    have hdiv := hnum.div hden fun p hp ↦ mul_ne_zero (hsm p (hU₀U hp)).1.ne' hp.2.2.2
    exact (hurU₀.add (contDiffOn_const.mul hhrU₀)).add hdiv
  have hβ_c1 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ gradBeta m γ p.1 (h p.1 p.2) (u p.1 p.2)
        (partialR h p.1 p.2) (partialR u p.1 p.2)) (NondegLocus U h u) := by
    have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (m : ℝ) * h p.1 p.2 * u p.1 p.2)
        (NondegLocus U h u) := (contDiffOn_const.mul hhU₀).mul huU₀
    have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * charSpeed1 (u p.1 p.2) (h p.1 p.2))
        (NondegLocus U h u) := contDiff_fst.contDiffOn.mul (huU₀.sub hhU₀)
    have hdiv := hnum.div hden fun p hp ↦ mul_ne_zero (hsm p (hU₀U hp)).1.ne' hp.2.2.1
    exact (hurU₀.sub (contDiffOn_const.mul hhrU₀)).sub hdiv
  exact ⟨hU₀_open, hpow1.mul hα_c1, hpow1.mul hβ_c1, hpow2.mul (hpow1.mul hα_c1)⟩

theorem mem_nondegLocus_of_bounds
    {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ} {hBarLo uBarHi : ℝ} {p : ℝ × ℝ}
    (hpU : p ∈ U) (hhLo : 0 < hBarLo) (huHi : 0 < uBarHi)
    (hu_hi : u p.1 p.2 ≤ -uBarHi) (hh_lo : Real.exp (-1) * hBarLo ≤ h p.1 p.2)
    (hc2_hi : charSpeed2 (u p.1 p.2) (h p.1 p.2) ≤ -(1 / 2) * uBarHi) :
    p ∈ NondegLocus U h u := by
  have hh_pos : 0 < h p.1 p.2 := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hhLo) hh_lo
  have hc1_neg : charSpeed1 (u p.1 p.2) (h p.1 p.2) < 0 := by
    rw [charSpeed1_def]
    linarith
  have hc2_neg : charSpeed2 (u p.1 p.2) (h p.1 p.2) < 0 := by linarith
  exact ⟨hpU, hh_pos, hc1_neg.ne, hc2_neg.ne⟩

/-! ### 4. First-Exit Bootstrap and Characteristic Contradictions -/

private lemma closure_slice_at_first_exit
    {m : ℕ} {γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi T tStar : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hhLo : 0 < hBarLo) (huHi : 0 < uBarHi)
    (hrBar₁_cont : ContinuousOn rBar₁ (Set.Icc 0 T))
    (hrBar₂_cont : ContinuousOn rBar₂ (Set.Icc 0 T))
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (htStar : tStar ∈ Set.Ioc 0 T)
    (hbefore : ∀ p ∈ charLensOmega rBar₁ rBar₂ T, p.2 < tStar →
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p) :
    ∀ r ∈ Set.Icc (rBar₁ tStar) (rBar₂ tStar),
      InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r, tStar) := by
  have ⟨hhC2, huC2, _⟩ := hsol
  obtain ⟨_, hαt_c1, hβt_c1, _⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hnhds_eq : 𝓝[Set.Ioo 0 tStar] tStar = 𝓝[<] tStar := by
    rw [← Set.Ioi_inter_Iio]
    exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds htStar.1))
  have hIoo_sub : Set.Ioo 0 tStar ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htStar.2⟩
  have hcurve_props : ∀ rStar ∈ Set.Icc (rBar₁ tStar) (rBar₂ tStar),
      let x : ℝ → ℝ := fun s ↦ min (max rStar (rBar₁ s)) (rBar₂ s)
      Tendsto (fun s ↦ (x s, s)) (𝓝[<] tStar)
        (𝓝[charLensOmega rBar₁ rBar₂ T] (rStar, tStar)) ∧
      (∀ s ∈ Set.Ioo 0 tStar,
        InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (x s, s)) := by
    intro rStar hrStar x
    have hx_mem : ∀ s ∈ Set.Icc 0 T, (x s, s) ∈ charLensOmega rBar₁ rBar₂ T := by
      intro s hs
      exact ⟨hs.1, hs.2, le_min (le_max_right _ _) (hord s hs), min_le_right _ _⟩
    have hx_tStar : x tStar = rStar := by
      dsimp [x]
      rw [max_eq_left hrStar.1, min_eq_left hrStar.2]
    have hx_cont : ContinuousWithinAt x (Set.Ioo 0 tStar) tStar := by
      have htStar_Icc : tStar ∈ Set.Icc 0 T := ⟨htStar.1.le, htStar.2⟩
      exact (continuousWithinAt_const.sup ((hrBar₁_cont tStar htStar_Icc).mono hIoo_sub)).inf
        ((hrBar₂_cont tStar htStar_Icc).mono hIoo_sub)
    have hcurve_maps : Set.MapsTo (fun s ↦ (x s, s)) (Set.Ioo 0 tStar)
        (charLensOmega rBar₁ rBar₂ T) := fun s hs ↦ hx_mem s (hIoo_sub hs)
    refine ⟨?_, fun s hs ↦ hbefore (x s, s) (hcurve_maps hs) hs.2⟩
    rw [← hnhds_eq, tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hcurve_maps hs⟩
    have hlim : Tendsto (fun s ↦ (x s, s)) (𝓝[Set.Ioo 0 tStar] tStar) (𝓝 (x tStar, tStar)) :=
      hx_cont.prodMk continuousWithinAt_id
    rwa [hx_tStar] at hlim
  intro rStar hrStar
  have hp : (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T :=
    ⟨htStar.1.le, htStar.2, hrStar.1, hrStar.2⟩
  obtain ⟨hcurve_tendsto, hev_Ioo⟩ := hcurve_props rStar hrStar
  have hev : ∀ᶠ s in 𝓝[<] tStar,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u
        (min (max rStar (rBar₁ s)) (rBar₂ s), s) := by
    filter_upwards [Ioo_mem_nhdsLT htStar.1] with s hs
    exact hev_Ioo s hs
  have hu_t : Tendsto (fun s ↦ u (min (max rStar (rBar₁ s)) (rBar₂ s)) s) (𝓝[<] tStar)
      (𝓝 (u rStar tStar)) :=
    ((huC2.continuousOn.mono hOmegaU) (rStar, tStar) hp).tendsto.comp hcurve_tendsto
  have hh_t : Tendsto (fun s ↦ h (min (max rStar (rBar₁ s)) (rBar₂ s)) s) (𝓝[<] tStar)
      (𝓝 (h rStar tStar)) :=
    ((hhC2.continuousOn.mono hOmegaU) (rStar, tStar) hp).tendsto.comp hcurve_tendsto
  have hc2_t : Tendsto
      (fun s ↦ charSpeed2 (u (min (max rStar (rBar₁ s)) (rBar₂ s)) s)
        (h (min (max rStar (rBar₁ s)) (rBar₂ s)) s)) (𝓝[<] tStar)
      (𝓝 (charSpeed2 (u rStar tStar) (h rStar tStar))) :=
    hu_t.add hh_t
  have hu_lo : -(uBarLo + hBarHi) ≤ u rStar tStar := ge_of_tendsto hu_t (hev.mono fun _ h ↦ h.1.le)
  have hu_hi : u rStar tStar ≤ -uBarHi := le_of_tendsto hu_t (hev.mono fun _ h ↦ h.2.1.le)
  have hh_lo : Real.exp (-1) * hBarLo ≤ h rStar tStar :=
    ge_of_tendsto hh_t (hev.mono fun _ h ↦ h.2.2.1.le)
  have hh_hi : h rStar tStar ≤ hBarHi := le_of_tendsto hh_t (hev.mono fun _ h ↦ h.2.2.2.1.le)
  have hc2_hi : charSpeed2 (u rStar tStar) (h rStar tStar) ≤ -(1 / 2) * uBarHi :=
    le_of_tendsto hc2_t (hev.mono fun _ h ↦ h.2.2.2.2.1.le)
  have hpU₀ : (rStar, tStar) ∈ NondegLocus U h u :=
    mem_nondegLocus_of_bounds (hOmegaU hp) hhLo huHi hu_hi hh_lo hc2_hi
  have hcurve_U₀ : Tendsto (fun s ↦ (min (max rStar (rBar₁ s)) (rBar₂ s), s)) (𝓝[<] tStar)
      (𝓝[NondegLocus U h u] (rStar, tStar)) := by
    rw [← hnhds_eq, tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← hnhds_eq] at hcurve_tendsto
      exact (tendsto_nhdsWithin_iff.1 hcurve_tendsto).1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hmemΩ : (min (max rStar (rBar₁ s)) (rBar₂ s), s) ∈ charLensOmega rBar₁ rBar₂ T :=
        ⟨hs.1.le, hs.2.le.trans htStar.2,
          le_min (le_max_right _ _) (hord s (hIoo_sub hs)), min_le_right _ _⟩
      have hinv := hev_Ioo s hs
      exact mem_nondegLocus_of_bounds (hOmegaU hmemΩ) hhLo huHi
        hinv.2.1.le hinv.2.2.1.le hinv.2.2.2.2.1.le
  have hα_t : Tendsto (fun s ↦ weightedAlphaAt m γ h u (min (max rStar (rBar₁ s)) (rBar₂ s)) s)
      (𝓝[<] tStar) (𝓝 (weightedAlphaAt m γ h u rStar tStar)) :=
    (hαt_c1.continuousOn (rStar, tStar) hpU₀).tendsto.comp hcurve_U₀
  have hβ_t : Tendsto (fun s ↦ weightedBetaAt m γ h u (min (max rStar (rBar₁ s)) (rBar₂ s)) s)
      (𝓝[<] tStar) (𝓝 (weightedBetaAt m γ h u rStar tStar)) :=
    (hβt_c1.continuousOn (rStar, tStar) hpU₀).tendsto.comp hcurve_U₀
  exact ⟨hu_lo, hu_hi, hh_lo, hh_hi, hc2_hi,
    ge_of_tendsto hα_t (hev.mono fun _ h ↦ h.2.2.2.2.2.1.le),
    le_of_tendsto hα_t (hev.mono fun _ h ↦ h.2.2.2.2.2.2.1.le),
    le_of_tendsto hβ_t (hev.mono fun _ h ↦ h.2.2.2.2.2.2.2.le)⟩

theorem exists_first_exit_in_charLensOmega
    {m : ℕ} {γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi T : ℝ}
    {U : Set (ℝ × ℝ)} {rBar₁ rBar₂ : ℝ → ℝ} {h u : ℝ → ℝ → ℝ}
    (hU : IsOpen U) (hsol : IsC2RadialEulerSolutionOn m γ U h u)
    (hinit : IsSupersonicInwardInitialData
      m γ r₀ r₁ r₂ hBarLo hBarHi uBarLo uBarHi αBarLo αBarHi βBarHi h u)
    (hT0 : 0 ≤ T)
    (hrBar₁_cont : ContinuousOn rBar₁ (Set.Icc 0 T))
    (hrBar₂_cont : ContinuousOn rBar₂ (Set.Icc 0 T))
    (hrBar₁₀ : rBar₁ 0 = r₁) (hrBar₂₀ : rBar₂ 0 = r₂)
    (hord : ∀ t ∈ Set.Icc 0 T, rBar₁ t ≤ rBar₂ t)
    (hOmegaU : charLensOmega rBar₁ rBar₂ T ⊆ U)
    (hnot : ¬ ∀ p ∈ charLensOmega rBar₁ rBar₂ T,
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p) :
    ∃ rStar tStar : ℝ,
      (rStar, tStar) ∈ charLensOmega rBar₁ rBar₂ T ∧
      0 < tStar ∧
      (∀ p ∈ charLensOmega rBar₁ rBar₂ T, p.2 < tStar →
        InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p) ∧
      (∀ r ∈ Set.Icc (rBar₁ tStar) (rBar₂ tStar),
        InInvariantRegionClosure m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r, tStar)) ∧
      ¬ InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (rStar, tStar) := by
  classical
  have ⟨hhC2, huC2, _⟩ := hsol
  obtain ⟨hU₀_open, hαt_c1, hβt_c1, _⟩ := nondegLocus_properties (m := m) (γ := γ) hU hsol
  have hU₀U : NondegLocus U h u ⊆ U := Set.inter_subset_left
  have hh_cont : ContinuousOn (Function.uncurry h) (NondegLocus U h u) :=
    hhC2.continuousOn.mono hU₀U
  have hu_cont : ContinuousOn (Function.uncurry u) (NondegLocus U h u) :=
    huC2.continuousOn.mono hU₀U
  have hc2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ charSpeed2 (u p.1 p.2) (h p.1 p.2))
      (NondegLocus U h u) := hu_cont.add hh_cont
  have huHi_pos : 0 < uBarHi := by
    have h1 := hinit.2.2.2.2.2.1
    have h2 := hinit.2.2.2.2.2.2.1
    have h3 := hinit.2.2.2.2.2.2.2.1
    linarith
  let W : Set (ℝ × ℝ) := NondegLocus U h u ∩
    {p : ℝ × ℝ | InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p}
  have hW_open : IsOpen W := by
    have h1 := hu_cont.isOpen_inter_preimage hU₀_open
      (isOpen_Ioi (a := -(uBarLo + hBarHi)))
    have h2 := hu_cont.isOpen_inter_preimage hU₀_open
      (isOpen_Iio (a := -uBarHi))
    have h3 := hh_cont.isOpen_inter_preimage hU₀_open
      (isOpen_Ioi (a := Real.exp (-1) * hBarLo))
    have h4 := hh_cont.isOpen_inter_preimage hU₀_open
      (isOpen_Iio (a := hBarHi))
    have h5 := hc2_cont.isOpen_inter_preimage hU₀_open (isOpen_Iio (a := -(1 / 2) * uBarHi))
    have h6 := hαt_c1.continuousOn.isOpen_inter_preimage hU₀_open
      (isOpen_Ioi (a := alphaLowerStar m γ r₀ hBarHi uBarLo))
    have h7 := hαt_c1.continuousOn.isOpen_inter_preimage hU₀_open
      (isOpen_Iio (a := alphaUpperStar γ hBarLo hBarHi αBarHi))
    have h8 := hβt_c1.continuousOn.isOpen_inter_preimage hU₀_open (isOpen_Iio (a := -βBarHi))
    have heq : W =
        (NondegLocus U h u ∩ Function.uncurry u ⁻¹' Set.Ioi (-(uBarLo + hBarHi))) ∩
        ((NondegLocus U h u ∩ Function.uncurry u ⁻¹' Set.Iio (-uBarHi)) ∩
        ((NondegLocus U h u ∩ Function.uncurry h ⁻¹' Set.Ioi (Real.exp (-1) * hBarLo)) ∩
        ((NondegLocus U h u ∩ Function.uncurry h ⁻¹' Set.Iio hBarHi) ∩
        ((NondegLocus U h u ∩ (fun p : ℝ × ℝ ↦ charSpeed2 (u p.1 p.2) (h p.1 p.2)) ⁻¹'
          Set.Iio (-(1 / 2) * uBarHi)) ∩
        ((NondegLocus U h u ∩ (fun p : ℝ × ℝ ↦ weightedAlphaAt m γ h u p.1 p.2) ⁻¹'
          Set.Ioi (alphaLowerStar m γ r₀ hBarHi uBarLo)) ∩
        ((NondegLocus U h u ∩ (fun p : ℝ × ℝ ↦ weightedAlphaAt m γ h u p.1 p.2) ⁻¹'
          Set.Iio (alphaUpperStar γ hBarLo hBarHi αBarHi)) ∩
        (NondegLocus U h u ∩ (fun p : ℝ × ℝ ↦ weightedBetaAt m γ h u p.1 p.2) ⁻¹'
          Set.Iio (-βBarHi)))))))) := by
      ext p
      simp only [W, InInvariantRegion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq]
      tauto
    rw [heq]
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  let P : ℝ → Prop := fun t ↦
    ∀ r ∈ Set.Icc (rBar₁ t) (rBar₂ t),
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u (r, t)
  let B : Set ℝ := Set.Icc 0 T ∩ {t : ℝ | ¬ P t}
  have hB_closed : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro t₀ ht₀
    by_cases ht₀_Icc : t₀ ∈ Set.Icc 0 T
    · have hPt₀ : P t₀ := by
        by_contra hnotP
        exact ht₀ ⟨ht₀_Icc, hnotP⟩
      have hslice_sub : Set.Icc (rBar₁ t₀) (rBar₂ t₀) ×ˢ ({t₀} : Set ℝ) ⊆ W := by
        rintro ⟨r, s⟩ ⟨hr, hs⟩
        rw [Set.mem_singleton_iff] at hs
        subst hs
        have hinv := hPt₀ r hr
        exact ⟨mem_nondegLocus_of_bounds (hOmegaU ⟨ht₀_Icc.1, ht₀_Icc.2, hr.1, hr.2⟩)
          hinit.2.2.2.2.2.1 huHi_pos hinv.2.1.le hinv.2.2.1.le
          hinv.2.2.2.2.1.le, hinv⟩
      obtain ⟨Ur, Vt, hUr, hVt, hsub_Ur, ht₀_Vt, hUrVt⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hW_open hslice_sub
      obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hUr (rBar₁ t₀)
        (hsub_Ur ⟨le_rfl, hord t₀ ht₀_Icc⟩)
      obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 hUr (rBar₂ t₀)
        (hsub_Ur ⟨hord t₀ ht₀_Icc, le_rfl⟩)
      let ε : ℝ := min ε₁ ε₂
      have hε : 0 < ε := lt_min hε₁ hε₂
      have h1_nhds : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Icc 0 T → |rBar₁ t - rBar₁ t₀| < ε := by
        have hev := (hrBar₁_cont t₀ ht₀_Icc).tendsto.eventually (Metric.ball_mem_nhds (rBar₁ t₀) hε)
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with t ht htIcc
        simpa only [Real.dist_eq] using ht htIcc
      have h2_nhds : ∀ᶠ t in 𝓝 t₀, t ∈ Set.Icc 0 T → |rBar₂ t - rBar₂ t₀| < ε := by
        have hev := (hrBar₂_cont t₀ ht₀_Icc).tendsto.eventually (Metric.ball_mem_nhds (rBar₂ t₀) hε)
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with t ht htIcc
        simpa only [Real.dist_eq] using ht htIcc
      filter_upwards [hVt.mem_nhds (ht₀_Vt (Set.mem_singleton t₀)), h1_nhds, h2_nhds] with
        t htVt h1t h2t
      intro htB
      apply htB.2
      intro r hr
      have hr_Ur : r ∈ Ur := by
        by_cases hlt1 : r < rBar₁ t₀
        · apply hball₁
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hlt1)]
          have h1 := h1t htB.1
          rw [abs_of_nonpos (by linarith [hr.1])] at h1
          have : ε ≤ ε₁ := min_le_left _ _
          linarith [hr.1]
        · by_cases hgt2 : rBar₂ t₀ < r
          · apply hball₂
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hgt2)]
            have h2 := h2t htB.1
            rw [abs_of_nonneg (by linarith [hr.2])] at h2
            have : ε ≤ ε₂ := min_le_right _ _
            linarith [hr.2]
          · exact hsub_Ur ⟨not_lt.1 hlt1, not_lt.1 hgt2⟩
      exact (hUrVt ⟨hr_Ur, htVt⟩).2
    · filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds ht₀_Icc] with t ht htB
      exact ht htB.1
  have hB_nonempty : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnot
    rintro ⟨r, t⟩ ⟨ht0, htT, hr1, hr2⟩
    have ht_notB : t ∉ B := by simp [hemp]
    by_contra hnotInv
    exact ht_notB ⟨⟨ht0, htT⟩, fun hPt ↦ hnotInv (hPt r ⟨hr1, hr2⟩)⟩
  have hB_comp : IsCompact B := isCompact_Icc.of_isClosed_subset hB_closed Set.inter_subset_left
  let tStar : ℝ := sInf B
  have htStar_B : tStar ∈ B := IsCompact.sInf_mem hB_comp hB_nonempty
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_B.1.1 with h0 | hpos
    · exfalso
      apply htStar_B.2
      intro r hr
      rw [← h0] at hr ⊢
      exact inInvariantRegion_at_zero hinit hrBar₁₀ hrBar₂₀ ⟨le_rfl, hT0, hr.1, hr.2⟩
    · exact hpos
  have hbefore : ∀ p ∈ charLensOmega rBar₁ rBar₂ T, p.2 < tStar →
      InInvariantRegion m γ r₀ hBarLo hBarHi uBarLo uBarHi αBarHi βBarHi h u p := by
    rintro ⟨r, t⟩ ⟨ht0, htT, hr1, hr2⟩ hlt
    have ht_notB : t ∉ B := fun htB ↦ not_lt_of_ge (csInf_le hB_comp.bddBelow htB) hlt
    by_contra hnotInv
    exact ht_notB ⟨⟨ht0, htT⟩, fun hPt ↦ hnotInv (hPt r ⟨hr1, hr2⟩)⟩
  have hnot_tStar : ¬ P tStar := htStar_B.2
  dsimp only [P] at hnot_tStar
  push Not at hnot_tStar
  obtain ⟨rStar, hrStar_Icc, hnot_pt⟩ := hnot_tStar
  refine ⟨rStar, tStar, ⟨htStar_B.1.1, htStar_B.1.2, hrStar_Icc.1, hrStar_Icc.2⟩, htStar_pos,
    hbefore, ?_, hnot_pt⟩
  exact closure_slice_at_first_exit hU hsol hinit.2.2.2.2.2.1 huHi_pos
    hrBar₁_cont hrBar₂_cont hord hOmegaU ⟨htStar_pos, htStar_B.1.2⟩ hbefore

theorem ratio_u_div_c2_bounds {u h uBarHi : ℝ}
    (hu : u ≤ -uBarHi) (_huHi : 0 < uBarHi) (hh0 : 0 < h) (hh : h < (1 / 2) * uBarHi) :
    charSpeed2 u h < 0 ∧ 1 ≤ u / charSpeed2 u h ∧ u / charSpeed2 u h ≤ 2 := by
  have hu_neg : u < 0 := by linarith
  have hc2_le : charSpeed2 u h ≤ (1 / 2) * u := by
    rw [charSpeed2_def]
    linarith
  have hc2_neg : charSpeed2 u h < 0 := by linarith
  have hge1 : 1 ≤ u / charSpeed2 u h := by
    rw [one_le_div_of_neg hc2_neg, charSpeed2_def]
    linarith
  have hle2 : u / charSpeed2 u h ≤ 2 := by
    rw [div_le_iff_of_neg hc2_neg]
    linarith
  exact ⟨hc2_neg, hge1, hle2⟩

theorem hasDerivAt_c1_comp_char1
    {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ} {r₁ : ℝ → ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hp : (r₁ t₀, t₀) ∈ U) (hr₁ : HasDerivAt r₁ (u (r₁ t₀) t₀ - h (r₁ t₀) t₀) t₀) :
    HasDerivAt (fun s ↦ f (r₁ s) s)
      (charDeriv1 (u (r₁ t₀) t₀) (h (r₁ t₀) t₀) (partialT f (r₁ t₀) t₀) (partialR f (r₁ t₀) t₀))
      t₀ := by
  have hF := (hasDerivAt_partials_of_contDiffOn hU hf hp).2.2
  rw [charDeriv1_def, charSpeed1_def]
  exact hasDerivAt_comp_char1 hF hr₁

theorem hasDerivAt_c1_comp_char2
    {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {h u : ℝ → ℝ → ℝ} {r₂ : ℝ → ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 (Function.uncurry f) U)
    (hp : (r₂ t₀, t₀) ∈ U) (hr₂ : HasDerivAt r₂ (u (r₂ t₀) t₀ + h (r₂ t₀) t₀) t₀) :
    HasDerivAt (fun s ↦ f (r₂ s) s)
      (charDeriv2 (u (r₂ t₀) t₀) (h (r₂ t₀) t₀) (partialT f (r₂ t₀) t₀) (partialR f (r₂ t₀) t₀))
      t₀ := by
  have hF := (hasDerivAt_partials_of_contDiffOn hU hf hp).2.2
  rw [charDeriv2_def, charSpeed2_def]
  exact hasDerivAt_comp_char2 hF hr₂

theorem weightExponent_nonneg {γ : ℝ} (hγ : 3 ≤ γ) : 0 ≤ weightExponent γ := by
  rw [weightExponent_def]
  have h1 : 0 ≤ γ - 3 := by linarith
  have h2 : 0 ≤ 2 * (γ - 1) := by linarith
  positivity

theorem dualWeightExponent_pos {γ : ℝ} (hγ : 3 ≤ γ) : 0 < dualWeightExponent γ := by
  rw [dualWeightExponent_def]
  have h1 : 0 < γ + 1 := by linarith
  have h2 : 0 < 2 * (γ - 1) := by linarith
  positivity

theorem rpow_weight_le {γ h₁ h₂ : ℝ} (hγ : 3 ≤ γ) (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ ^ weightExponent γ ≤ h₂ ^ weightExponent γ :=
  Real.rpow_le_rpow hh₁.le hle (weightExponent_nonneg hγ)

theorem rpow_neg_weight_le {γ h₁ h₂ : ℝ} (hγ : 3 ≤ γ) (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₂ ^ (-weightExponent γ) ≤ h₁ ^ (-weightExponent γ) :=
  Real.rpow_le_rpow_of_nonpos hh₁ hle (neg_nonpos.2 (weightExponent_nonneg hγ))

theorem rpow_dualWeight_le {γ h₁ h₂ : ℝ} (hγ : 3 ≤ γ) (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    h₁ ^ dualWeightExponent γ ≤ h₂ ^ dualWeightExponent γ :=
  Real.rpow_le_rpow hh₁.le hle (dualWeightExponent_pos hγ).le

end

end

end Papers.arxiv_2511_15180
