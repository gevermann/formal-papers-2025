module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import Papers.arxiv_2512_06325.Theorem1LDP

import TauCeti.Data.EReal.Operations

/-!
# Large Deviations for the Running Maximum $\sup_{t \in [0, 1]} |\xi_n(t)|$ (Theorem 2, §3.2)

This module formalizes **Theorem 2** (`\label{t.2}`, `wr1.tex` lines 401–421 and Section 3.2,
lines 826–926) on large deviations of $\sup_{t \in [0, 1]} |\xi_n(t)|$ for the rescaled Wiener
process with Poisson resetting at reset rate $r = \lambda > 0$:

1. **Supremum rate functional & variational calculus identity (`\eqref{07-06-25-2}`,
   `\eqref{02.05.10}`)** (`supremumRate`, `supremumRate_eq_iInf_Ioc`,
   `isGoodRateFunction_supremumRate`):
   $$I_{\sup}(x) = \begin{cases} \infty, & x < 0, \\ \sqrt{2\lambda}\, x, & x \in [0,
   \sqrt{2\lambda}], \\ \lambda + x^2 / 2, & x > \sqrt{2\lambda}, \end{cases}$$
   with quadratic/linear phase transition at $x = \sqrt{2\lambda}$.
2. **$L^1([0, 1])$ essential-supremum sets $A_x$ and $C_x$** (`not_isClosed_essSupGeSet`,
   `isOpen_essSupGtSet`): $A_x = \{u : \mathrm{ess\,sup}\, |u| \ge x\}$ is **not** closed in
   $L^1([0, 1])$ for $x > 0$ (`wr1.tex` line 842), whereas
   $C_x = \{u : \mathrm{ess\,sup}\, |u| > x\}$ **is** open in $L^1([0, 1])$ (`wr1.tex`
   lines 899–901).
3. **Upper and lower tail asymptotics (`\eqref{02.05.3}`, `\eqref{02.05.5}`), repaired Theorem 2
   (`\label{t.2}`), and full distributional LDP on $\mathbb{R}$**
   (`limsup_sup_rescaledWienerResetting_ge_le`, `le_liminf_sup_rescaledWienerResetting_ge`,
   `tendsto_sup_rescaledWienerResetting_tail`, `hasLDP_sup_rescaledWienerResetting`).
4. **Case-1 Source Discrepancy Disproof** (`not_tendsto_sup_rescaledWienerResetting_pos_rate`):
   in display `\eqref{07-06-25-2}` (`wr1.tex` line 405), the minus sign in
   $\lim_{n \to \infty} n^{-1} \ln \mathbf{P}(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x) = -I_{\sup}(x)$
   was omitted (whereas lines 831 and 894 prove $\le -I_{\sup}(x)$ and $\ge -I_{\sup}(x)$); for
   every $r > 0$ and $x > 0$, the literal positive limit $+I_{\sup}(x)$ is impossible because log
   probabilities are nonpositive.

## Main declarations

- `Papers.«arxiv-2512.06325».rescaledWienerResettingSup`: running maximum
  $\sup_{t \in [0, 1]} |\xi_n(t)|$.
- `Papers.«arxiv-2512.06325».supremumRate`: rate functional $I_{\sup}$ (`\eqref{07-06-25-2}`).
- `Papers.«arxiv-2512.06325».supremumRate_eq_iInf_Ioc`: variational calculus identity
  `\eqref{02.05.10}`.
- `Papers.«arxiv-2512.06325».isGoodRateFunction_supremumRate`: goodness of `supremumRate r`
  (`0 < r`).
- `Papers.«arxiv-2512.06325».not_isClosed_essSupGeSet`,
  `Papers.«arxiv-2512.06325».isOpen_essSupGtSet`: topological properties of $A_x$ and $C_x$ in
  $L^1([0, 1])$.
- `Papers.«arxiv-2512.06325».tendsto_sup_rescaledWienerResetting_tail`: **Theorem 2**
  (`\label{t.2}`, repaired sign `-supremumRate r x`).
- `Papers.«arxiv-2512.06325».hasLDP_sup_rescaledWienerResetting`: full distributional `HasLDP` on
  `ℝ` for $\sup_{t \in [0, 1]} |\xi_n(t)|$.
- `Papers.«arxiv-2512.06325».not_tendsto_sup_rescaledWienerResetting_pos_rate`: Case-1 disproof of
  the omitted minus sign in `\eqref{07-06-25-2}` for $x > 0$.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Theorem `\label{t.2}` (`\eqref{07-06-25-2}`, lines 401–412): `supremumRate`,
    `tendsto_sup_rescaledWienerResetting_tail`, `hasLDP_sup_rescaledWienerResetting`,
    `isGoodRateFunction_supremumRate`.
  - Section 3.2, Upper bound `\eqref{02.05.3}` (lines 828–889): `not_isClosed_essSupGeSet`,
    `limsup_sup_rescaledWienerResetting_ge_le`.
  - Section 3.2, Lower bound `\eqref{02.05.5}` & variational formula `\eqref{02.05.10}`
    (lines 891–926): `isOpen_essSupGtSet`, `supremumRate_eq_iInf_Ioc`,
    `le_liminf_sup_rescaledWienerResetting_ge`.

## Formalization notes

See `README.md#formalization-notes` (Discrepancy 2: omitted minus sign in display
`\eqref{07-06-25-2}`, witnessed by `not_tendsto_sup_rescaledWienerResetting_pos_rate`).
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Running Maximum and Supremum Rate Functional $I_{\sup}$ (`\eqref{07-06-25-2}`) -/

/-- Supremum of the absolute value of the rescaled Wiener process with resetting on $[0, 1]$,
$\sup_{t \in [0, 1]} |\xi_n(t)|$ (`wr1.tex` line 401). -/
@[expose] noncomputable def rescaledWienerResettingSup {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) : ℝ :=
  dist (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω) 0

theorem rescaledWienerResettingSup_eq_ciSup {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) :
    rescaledWienerResettingSup B ν hB_cont hν_mono hν_rc n ω =
      ⨆ t : unitInterval, |rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω t| := by
  simp [rescaledWienerResettingSup]

theorem rescaledWienerResettingSup_nonneg {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ν : ℝ≥0 → Ω → ℕ)
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    (n : ℕ) (ω : Ω) :
    0 ≤ rescaledWienerResettingSup B ν hB_cont hν_mono hν_rc n ω :=
  dist_nonneg

@[fun_prop]
theorem measurable_rescaledWienerResettingSup {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    (hB_meas : ∀ u : ℝ≥0, Measurable (B u)) (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_meas : ∀ u : ℝ≥0, Measurable (ν u))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω)) (n : ℕ) :
    Measurable (rescaledWienerResettingSup B ν hB_cont hν_mono hν_rc n) :=
  measurable_dist_zero_cadlagUnitInterval.comp
    (measurable_rescaledWienerResetting hB_meas hB_cont hν_meas hν_mono hν_rc n)

/-- Real-valued branch of the supremum rate functional on $[0, \infty)$:
$\sqrt{2\lambda}\, x$ for $x \le \sqrt{2\lambda}$ and $\lambda + x^2 / 2$ for
$x > \sqrt{2\lambda}$. -/
@[expose] noncomputable def supremumRateReal (r : ℝ≥0) (x : ℝ) : ℝ :=
  if x ≤ Real.sqrt (2 * (r : ℝ)) then Real.sqrt (2 * (r : ℝ)) * x
  else (r : ℝ) + x ^ 2 / 2

/-- Supremum rate functional $I_{\sup} : \mathbb{R} \to [0, \infty]$ (`\eqref{07-06-25-2}`,
`wr1.tex` lines 405–410). -/
@[expose] noncomputable def supremumRate (r : ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  if x < 0 then ⊤
  else if x ≤ Real.sqrt (2 * (r : ℝ)) then ENNReal.ofReal (Real.sqrt (2 * (r : ℝ)) * x)
  else ENNReal.ofReal ((r : ℝ) + x ^ 2 / 2)

theorem supremumRate_of_neg (r : ℝ≥0) {x : ℝ} (hx : x < 0) :
    supremumRate r x = ⊤ := by
  simp [supremumRate, hx]

theorem supremumRate_of_nonneg (r : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    supremumRate r x = ENNReal.ofReal (supremumRateReal r x) := by
  rw [supremumRate, supremumRateReal]
  simp only [not_lt.mpr hx, ↓reduceIte]
  split_ifs <;> rfl

@[simp]
theorem supremumRate_zero (r : ℝ≥0) : supremumRate r 0 = 0 := by
  rw [supremumRate_of_nonneg r le_rfl, supremumRateReal]
  simp [Real.sqrt_nonneg _]

theorem supremumRateReal_eq_add_sq_max (r : ℝ≥0) (x : ℝ) :
    supremumRateReal r x =
      Real.sqrt (2 * (r : ℝ)) * x + (max 0 (x - Real.sqrt (2 * (r : ℝ)))) ^ 2 / 2 := by
  dsimp only [supremumRateReal]
  split_ifs with hle
  · rw [max_eq_left (sub_nonpos.mpr hle)]; ring
  · have hgt : 0 ≤ x - Real.sqrt (2 * (r : ℝ)) := sub_nonneg.mpr (le_of_lt (not_le.mp hle))
    rw [max_eq_right hgt]
    have hsq : Real.sqrt (2 * (r : ℝ)) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
    nlinarith

theorem continuous_supremumRateReal (r : ℝ≥0) : Continuous (supremumRateReal r) := by
  have heq : supremumRateReal r = fun x ↦
      Real.sqrt (2 * (r : ℝ)) * x + (max 0 (x - Real.sqrt (2 * (r : ℝ)))) ^ 2 / 2 :=
    funext (supremumRateReal_eq_add_sq_max r)
  rw [heq]; fun_prop

theorem strictMono_supremumRateReal {r : ℝ≥0} (hr : 0 < r) :
    StrictMono (supremumRateReal r) := by
  intro x y hxy
  rw [supremumRateReal_eq_add_sq_max, supremumRateReal_eq_add_sq_max]
  have hs_pos : 0 < Real.sqrt (2 * (r : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (NNReal.coe_pos.mpr hr))
  have h1 : Real.sqrt (2 * (r : ℝ)) * x < Real.sqrt (2 * (r : ℝ)) * y :=
    mul_lt_mul_of_pos_left hxy hs_pos
  have h2 : (max 0 (x - Real.sqrt (2 * (r : ℝ)))) ^ 2 ≤
      (max 0 (y - Real.sqrt (2 * (r : ℝ)))) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (sub_le_sub_right hxy.le _)) 2
  linarith

theorem supremumRateReal_ge_linear (r : ℝ≥0) (x : ℝ) :
    Real.sqrt (2 * (r : ℝ)) * x ≤ supremumRateReal r x := by
  rw [supremumRateReal_eq_add_sq_max]
  linarith [sq_nonneg (max 0 (x - Real.sqrt (2 * (r : ℝ))))]

theorem supremumRateReal_nonneg (r : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ supremumRateReal r x :=
  (mul_nonneg (Real.sqrt_nonneg _) hx).trans (supremumRateReal_ge_linear r x)

theorem supremumRate_pos {r : ℝ≥0} (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    0 < supremumRate r x := by
  rw [supremumRate_of_nonneg r hx.le, ENNReal.ofReal_pos]
  have hs_pos : 0 < Real.sqrt (2 * (r : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (NNReal.coe_pos.mpr hr))
  exact (mul_pos hs_pos hx).trans_le (supremumRateReal_ge_linear r x)

/-- `supremumRate r` (`0 < r`) is a **good rate function** on `ℝ`. -/
theorem isGoodRateFunction_supremumRate {r : ℝ≥0} (hr : 0 < r) :
    IsGoodRateFunction (supremumRate r) where
  lowerSemicontinuous := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases eq_top_or_lt_top α with rfl | hα
    · simp
    · have hpre : supremumRate r ⁻¹' Set.Iic α =
          Set.Ici (0 : ℝ) ∩ {x : ℝ | supremumRateReal r x ≤ α.toReal} := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_Ici]
        constructor
        · intro hle
          have hx0 : 0 ≤ x := by
            by_contra hlt
            rw [supremumRate_of_neg r (not_le.mp hlt)] at hle
            exact hα.not_ge hle
          rw [supremumRate_of_nonneg r hx0,
            ENNReal.ofReal_le_iff_le_toReal hα.ne] at hle
          exact ⟨hx0, hle⟩
        · rintro ⟨hx0, hle⟩
          rw [supremumRate_of_nonneg r hx0]
          exact (ENNReal.ofReal_le_iff_le_toReal hα.ne).mpr hle
      rw [hpre]
      exact isClosed_Ici.inter (isClosed_le (continuous_supremumRateReal r) continuous_const)
  isCompact_sublevel α hα := by
    have hs_pos : 0 < Real.sqrt (2 * (r : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos zero_lt_two (NNReal.coe_pos.mpr hr))
    let B : ℝ := α.toReal / Real.sqrt (2 * (r : ℝ))
    have hclosed : IsClosed {x : ℝ | supremumRate r x ≤ α} := by
      have hpre : {x : ℝ | supremumRate r x ≤ α} =
          Set.Ici (0 : ℝ) ∩ {x : ℝ | supremumRateReal r x ≤ α.toReal} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici]
        exact ⟨fun hle ↦ by
            have hx0 : 0 ≤ x := by
              by_contra hlt
              rw [supremumRate_of_neg r (not_le.mp hlt)] at hle
              exact hα (top_le_iff.mp hle)
            rw [supremumRate_of_nonneg r hx0, ENNReal.ofReal_le_iff_le_toReal hα] at hle
            exact ⟨hx0, hle⟩,
          fun ⟨hx0, hle⟩ ↦ by
            rw [supremumRate_of_nonneg r hx0]
            exact (ENNReal.ofReal_le_iff_le_toReal hα).mpr hle⟩
      rw [hpre]
      exact isClosed_Ici.inter (isClosed_le (continuous_supremumRateReal r) continuous_const)
    refine (isCompact_Icc (a := 0) (b := B)).of_isClosed_subset hclosed fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by
      by_contra hlt
      rw [Set.mem_ofPred_eq, supremumRate_of_neg r (not_le.mp hlt)] at hx
      exact hα (top_le_iff.mp hx)
    rw [Set.mem_ofPred_eq, supremumRate_of_nonneg r hx0,
      ENNReal.ofReal_le_iff_le_toReal hα] at hx
    have hlin := (supremumRateReal_ge_linear r x).trans hx
    exact ⟨hx0, (le_div_iff₀' hs_pos).mpr hlin⟩

/-! ### Calculus Variational Identity (`\eqref{02.05.10}`, `wr1.tex` lines 884–888, 917–924) -/

/-- Pointwise variational inequality: for every $r \ge 0$, $x \ge 0$, and $\delta \in (0, 1]$,
`supremumRateReal r x ≤ r * δ + x ^ 2 / (2 * δ)`. -/
theorem supremumRateReal_le_varObjective (r : ℝ≥0) {x δ : ℝ} (_hx : 0 ≤ x)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    supremumRateReal r x ≤ (r : ℝ) * δ + x ^ 2 / (2 * δ) := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2
  have hsq_r : Real.sqrt (2 * (r : ℝ)) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
  dsimp only [supremumRateReal]
  split_ifs with hle
  · have hident : 2 * δ * ((r : ℝ) * δ + x ^ 2 / (2 * δ) - Real.sqrt (2 * (r : ℝ)) * x) =
        (Real.sqrt (2 * (r : ℝ)) * δ - x) ^ 2 := by
      field_simp [hδ0.ne']; nlinarith [hsq_r]
    have hnn : 0 ≤ 2 * δ * ((r : ℝ) * δ + x ^ 2 / (2 * δ) - Real.sqrt (2 * (r : ℝ)) * x) :=
      hident ▸ sq_nonneg _
    nlinarith
  · have hgt : Real.sqrt (2 * (r : ℝ)) < x := not_le.mp hle
    have h2r_lt : 2 * (r : ℝ) < x ^ 2 := by
      rw [← hsq_r]
      exact pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hident : 2 * δ * ((r : ℝ) * δ + x ^ 2 / (2 * δ) - ((r : ℝ) + x ^ 2 / 2)) =
        (1 - δ) * (x ^ 2 - 2 * (r : ℝ) * δ) := by
      field_simp [hδ0.ne']; ring
    have hpos_f2 : 0 ≤ x ^ 2 - 2 * (r : ℝ) * δ := by
      have : 2 * (r : ℝ) * δ ≤ 2 * (r : ℝ) :=
        mul_le_of_le_one_right (by positivity) hδ1
      linarith
    have hnn : 0 ≤ 2 * δ * ((r : ℝ) * δ + x ^ 2 / (2 * δ) - ((r : ℝ) + x ^ 2 / 2)) :=
      hident ▸ mul_nonneg (sub_nonneg.mpr hδ1) hpos_f2
    nlinarith

/-- **Variational Calculus Identity (`\eqref{02.05.10}`, `wr1.tex` line 923)**:
for `0 < r` and `0 ≤ x`,
$I_{\sup}(x) = \inf_{\delta \in (0, 1]} \bigl(\lambda \delta + \frac{x^2}{2\delta}\bigr)$. -/
theorem supremumRate_eq_iInf_Ioc {r : ℝ≥0} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    supremumRate r x =
      ⨅ (δ : ℝ) (_ : δ ∈ Set.Ioc (0 : ℝ) 1),
        ENNReal.ofReal ((r : ℝ) * δ + x ^ 2 / (2 * δ)) := by
  have hs_pos : 0 < Real.sqrt (2 * (r : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (NNReal.coe_pos.mpr hr))
  have hsq_r : Real.sqrt (2 * (r : ℝ)) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt (by positivity)
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun δ hδ ↦ ?_
    rw [supremumRate_of_nonneg r hx]
    exact ENNReal.ofReal_le_ofReal (supremumRateReal_le_varObjective r hx hδ)
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [supremumRate_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      let δ₀ : ℝ := min 1 ((ε : ℝ) / ((r : ℝ) + 1))
      have hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_min zero_lt_one (div_pos (NNReal.coe_pos.mpr hε) (by positivity)), min_le_left _ _⟩
      refine (iInf₂_le δ₀ hδ₀).trans ?_
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : δ₀ ≤ (ε : ℝ) / ((r : ℝ) + 1) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hle r.coe_nonneg
      have hdiv : (r : ℝ) * ((ε : ℝ) / ((r : ℝ) + 1)) ≤ (ε : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith [NNReal.coe_nonneg ε]
      exact hmul.trans hdiv
    · by_cases hle : x ≤ Real.sqrt (2 * (r : ℝ))
      · let δ_star : ℝ := x / Real.sqrt (2 * (r : ℝ))
        have hδ_star : δ_star ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨div_pos hx_pos hs_pos, (div_le_one hs_pos).mpr hle⟩
        refine (iInf₂_le δ_star hδ_star).trans_eq ?_
        rw [supremumRate_of_nonneg r hx, supremumRateReal]
        simp only [hle, ↓reduceIte]
        congr 1
        dsimp only [δ_star]
        set s := Real.sqrt (2 * (r : ℝ))
        field_simp [hs_pos.ne', hx_pos.ne']
        rw [hsq_r]; ring
      · refine (iInf₂_le 1 ⟨zero_lt_one, le_rfl⟩).trans_eq ?_
        rw [supremumRate_of_nonneg r hx, supremumRateReal]
        simp only [hle, ↓reduceIte]
        congr 1; ring

/-! ### Essential-Supremum Sets $A_x$ and $C_x$ in $L^1([0, 1])$ (`wr1.tex` lines 835–842, 899) -/

/-- The set $A_x := \{u \in L^1([0, 1]) : \mathrm{ess\,sup}_{t \in [0, 1]} |u(t)| \ge x\}$
(`wr1.tex` line 835). -/
@[expose] def essSupGeSet (x : ℝ) : Set (Lp ℝ 1 unitLebesgue) :=
  {u | ¬ (∀ᵐ t ∂unitLebesgue, |(u : ℝ → ℝ) t| < x)}

/-- The set $C_x := \{u \in L^1([0, 1]) : \mathrm{ess\,sup}_{t \in [0, 1]} |u(t)| > x\}$
(`wr1.tex` line 899). -/
@[expose] def essSupGtSet (x : ℝ) : Set (Lp ℝ 1 unitLebesgue) :=
  {u | ¬ (∀ᵐ t ∂unitLebesgue, |(u : ℝ → ℝ) t| ≤ x)}

/-- For every $x > 0$, $A_x$ (`essSupGeSet x`) is **not** closed in $L^1([0, 1])$ (`wr1.tex`
line 842): narrow indicators $x \cdot \mathbf{1}_{[0, (k + 2)^{-1}]} \in A_x$ converge in
$L^1([0, 1])$ to $0 \notin A_x$. -/
theorem not_isClosed_essSupGeSet {x : ℝ} (hx : 0 < x) :
    ¬ IsClosed (essSupGeSet x) := by
  intro hclosed
  let spike (k : ℕ) : Lp ℝ 1 unitLebesgue :=
    indicatorConstLp 1 (s := Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2))) measurableSet_Icc
      (measure_ne_top unitLebesgue _) x
  have hmem (k : ℕ) : spike k ∈ essSupGeSet x := by
    intro hae
    have hsub : Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2)) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc_right (div_le_one_of_le₀ (by linarith) (by positivity))
    have hboth := hae.and (indicatorConstLp_coeFn (p := 1) (μ := unitLebesgue)
      (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1 / ((k : ℝ) + 2)))
      (hμs := measure_ne_top unitLebesgue _) (c := x))
    have hzero : unitLebesgue (Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2))) = 0 := by
      rw [← nonpos_iff_eq_zero]
      have hnull := ae_iff.mp hboth
      refine (measure_mono fun t ht ↦ ?_).trans_eq hnull
      intro ⟨hlt, heq⟩
      rw [heq, Set.indicator_of_mem ht, abs_of_pos hx] at hlt
      exact lt_irrefl x hlt
    rw [unitLebesgue_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hsub, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_eq_zero] at hzero
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have htend : Tendsto spike atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist (k : ℕ) : dist (spike k) 0 ≤ x / ((k : ℝ) + 2) := by
      rw [dist_lpOne_eq_integral_abs_sub, ← unitLebesgue_def]
      have hae_eq : ∀ᵐ t ∂unitLebesgue,
          |((spike k : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) t -
            ((0 : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) t| =
          (Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2))).indicator (fun _ ↦ x) t := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := unitLebesgue)
          (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1 / ((k : ℝ) + 2)))
          (hμs := measure_ne_top unitLebesgue _) (c := x),
          Lp.coeFn_zero ℝ 1 unitLebesgue] with t h1 h2
        rw [h1, h2, Pi.zero_apply, sub_zero]
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2))
        · rw [Set.indicator_of_mem ht, abs_of_pos hx]
        · rw [Set.indicator_of_notMem ht, abs_zero]
      rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Icc, setIntegral_const,
        Measure.real, unitLebesgue_def, Measure.restrict_apply measurableSet_Icc]
      have hsub : Set.Icc (0 : ℝ) (1 / ((k : ℝ) + 2)) ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Icc_subset_Icc_right (div_le_one_of_le₀ (by linarith) (by positivity))
      rw [Set.inter_eq_self_of_subset_left hsub, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      exact le_of_eq (by ring)
    refine squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h0
  have h0_mem : (0 : Lp ℝ 1 unitLebesgue) ∈ essSupGeSet x :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hmem)
  apply h0_mem
  filter_upwards [Lp.coeFn_zero ℝ 1 unitLebesgue] with t ht
  rw [ht, Pi.zero_apply, abs_zero]
  exact hx

/-- For every $x \in \mathbb{R}$, $C_x$ (`essSupGtSet x`) is **open** in $L^1([0, 1])$ (`wr1.tex`
lines 899–901). -/
theorem isOpen_essSupGtSet (x : ℝ) : IsOpen (essSupGtSet x) := by
  rw [essSupGtSet, ← isClosed_compl_iff]
  have hcompl : ({u : Lp ℝ 1 unitLebesgue | ¬ (∀ᵐ t ∂unitLebesgue, |(u : ℝ → ℝ) t| ≤ x)})ᶜ =
      {u : Lp ℝ 1 unitLebesgue | ∀ᵐ t ∂unitLebesgue, |(u : ℝ → ℝ) t| ≤ x} := by
    ext u; simp
  rw [hcompl, ← closure_subset_iff_isClosed]
  intro u hu
  have hstep : ∀ k : ℕ, ∀ᵐ t ∂unitLebesgue, |(u : ℝ → ℝ) t| ≤ x + 1 / ((k : ℝ) + 1) := by
    intro k
    let η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := by positivity
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) bot_le
    rw [zero_add]
    let ε : ℝ := η * min 1 ((δ : ℝ) / 2)
    have hε : 0 < ε := mul_pos hη (lt_min zero_lt_one (half_pos (NNReal.coe_pos.mpr hδ)))
    obtain ⟨v, hv_mem, hduv⟩ := Metric.mem_closure_iff.mp hu ε hε
    let Bad : Set ℝ := {t : ℝ | ¬ |(u : ℝ → ℝ) t| ≤ x + η}
    have hmarkov : ENNReal.ofReal η * unitLebesgue Bad ≤ ENNReal.ofReal (dist u v) := by
      have hint : Integrable (fun t ↦ |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|) unitLebesgue :=
        ((memLp_one_iff_integrable.mp (Lp.memLp u)).sub
          (memLp_one_iff_integrable.mp (Lp.memLp v))).abs
      rw [dist_lpOne_eq_integral_abs_sub, ← unitLebesgue_def,
        ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _)]
      have Bad_sub : Bad ⊆ {t : ℝ | ¬ |(v : ℝ → ℝ) t| ≤ x} ∪
          {t : ℝ | ENNReal.ofReal η ≤ ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|} := by
        intro t ht
        by_cases hvt : |(v : ℝ → ℝ) t| ≤ x
        · refine Or.inr (ENNReal.ofReal_le_ofReal ?_)
          have hgt : x + η < |(u : ℝ → ℝ) t| := not_le.mp ht
          have htri := abs_sub_abs_le_abs_sub ((u : ℝ → ℝ) t) ((v : ℝ → ℝ) t)
          linarith
        · exact Or.inl hvt
      have hv_null : unitLebesgue {t : ℝ | ¬ |(v : ℝ → ℝ) t| ≤ x} = 0 := ae_iff.mp hv_mem
      have hm_le : unitLebesgue Bad ≤
          unitLebesgue {t : ℝ | ENNReal.ofReal η ≤
            ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|} := by
        calc unitLebesgue Bad
            ≤ unitLebesgue {t : ℝ | ¬ |(v : ℝ → ℝ) t| ≤ x} +
                unitLebesgue {t : ℝ | ENNReal.ofReal η ≤
                  ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|} :=
              (measure_mono Bad_sub).trans (measure_union_le _ _)
          _ = unitLebesgue {t : ℝ | ENNReal.ofReal η ≤
                ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|} := by
              rw [hv_null, zero_add]
      exact (mul_le_mul_of_nonneg_left hm_le zero_le).trans
        (mul_meas_ge_le_lintegral₀ (μ := unitLebesgue)
          (f := fun t ↦ ENNReal.ofReal |(u : ℝ → ℝ) t - (v : ℝ → ℝ) t|)
          (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable) (ENNReal.ofReal η))
    have hη_ne0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
    have hbad_le : unitLebesgue Bad ≤ ENNReal.ofReal (dist u v / η) := by
      rw [ENNReal.ofReal_div_of_pos hη]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hη_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (mul_comm (unitLebesgue Bad) _ ▸ hmarkov)
    refine hbad_le.trans ?_
    have hdiv_lt : dist u v / η < (δ : ℝ) := by
      have h1 : dist u v / η < ε / η := div_lt_div_of_pos_right hduv hη
      have h2 : ε / η = min 1 ((δ : ℝ) / 2) := by dsimp only [ε]; field_simp [hη.ne']
      linarith [min_le_right 1 ((δ : ℝ) / 2), NNReal.coe_pos.mpr hδ]
    exact (ENNReal.ofReal_le_ofReal hdiv_lt.le).trans_eq ENNReal.ofReal_coe_nnreal
  filter_upwards [ae_all_iff.mpr hstep] with t ht
  have hlim : Tendsto (fun k : ℕ ↦ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ge_of_tendsto hlim (Eventually.of_forall ht)

/-! ### Section 3.2: Upper and Lower Bounds for $\sup_{t \in [0, 1]} |\xi_n(t)|$ -/

/-- **Section 3.2 Upper Bound (`\eqref{02.05.3}`, `wr1.tex` lines 829–889)**:
for `0 < r` and `0 ≤ x`,
`limsup_{n → ∞} invSpeed n * log P(x ≤ sup_{t ∈ [0, 1]} |ξ_n(t)|) ≤ -(supremumRate r x : EReal)`. -/
theorem limsup_sup_rescaledWienerResetting_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    limsup (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log
          (P {ω | x ≤ rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n ω}))
      atTop ≤ -(supremumRate r x : EReal) := by
  have := hν.isProbabilityMeasure
  let ξ_sup := rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous
  let ξ_lp := rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous
  let w_path := rescaledBrownianPath B hB_cont
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [supremumRate_zero, EReal.coe_ennreal_zero, neg_zero]
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans_eq (limsup_const (0 : EReal))
    have hle1 : P {ω | 0 ≤ ξ_sup n ω} ≤ 1 := prob_le_one
    exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle1)
      (EReal.coe_nonneg.mpr (invSpeed _ n).2)).trans_eq (by simp)
  have hLDP_1 := hasLDP_rescaledWienerResetting_lpOne hr hB hB_meas hB_cont hν hindep
  have hM : ∀ M : ℝ≥0,
      limsup (fun n : ℕ ↦ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ ξ_sup n ω})) atTop ≤
      max (-(supremumRate r x : EReal)) (-((M : ℝ) : EReal)) := by
    intro M
    have het_B := isExponentiallyTight_rescaledBrownian_continuous hB hB_meas hB_cont
    rw [isExponentiallyTight_def] at het_B
    obtain ⟨K_w, hKw_comp, hKw_tail⟩ := het_B M
    let K₀ : Set C(unitInterval, ℝ) := K_w ∩ {w | w 0 = 0}
    have hK0_comp : IsCompact K₀ :=
      hKw_comp.inter_right (isClosed_eq (by fun_prop) continuous_const)
    let S_raw : Set (Lp ℝ 1 unitLebesgue) :=
      {u | ∃ (w : C(unitInterval, ℝ)) (τ : unitInterval → unitInterval)
        (hmono : Monotone τ)
        (hrc : ∀ t : unitInterval, t < 1 → Tendsto τ (𝓝[>] t) (𝓝 (τ t))),
        w ∈ K₀ ∧ (∀ t : unitInterval, τ t ≤ t) ∧
        (∀ b s : unitInterval, (τ b : ℝ) ≤ s.1 → τ b ≤ τ s) ∧
        x ≤ dist (resetTransformCadlag w hmono hrc) 0 ∧
        cadlagToLpOne (resetTransformCadlag w hmono hrc) = u}
    let B_set : Set (Lp ℝ 1 unitLebesgue) := closure S_raw
    -- Event inclusion for `n ≥ 1`
    have hprob_le : ∀ᶠ n : ℕ in atTop,
        P {ω | x ≤ ξ_sup n ω} ≤ ((P.map (ξ_lp n)) B_set) + ((P.map (w_path n)) K_wᶜ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [Measure.map_apply (measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable
        hν.monotone hν.right_continuous n) isClosed_closure.measurableSet,
        Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n)
          hKw_comp.isClosed.isOpen_compl.measurableSet]
      have hsub : {ω | x ≤ ξ_sup n ω} ⊆
          ((ξ_lp n ⁻¹' B_set) ∪ {ω | B 0 ω ≠ 0}) ∪ (w_path n ⁻¹' K_wᶜ) := by
        intro ω hω
        by_cases hw_in : w_path n ω ∈ K_w
        · by_cases h0 : B 0 ω = 0
          · refine Or.inl (Or.inl (subset_closure ⟨w_path n ω, rescaledLastResetTime ν n ω,
              monotone_rescaledLastResetTime (hν.monotone ω) (hν.right_continuous ω) n,
              rightContinuous_rescaledLastResetTime (hν.right_continuous ω) n,
              ⟨hw_in, by
                change w_path n ω 0 = 0
                rw [rescaledBrownianPath_apply]
                have h0_eq : (⟨(n : ℝ) * (0 : unitInterval).1,
                    mul_nonneg (Nat.cast_nonneg n) (0 : unitInterval).2.1⟩ : ℝ≥0) = 0 := by
                  ext; simp
                rw [(congrArg (fun u : ℝ≥0 ↦ B u ω) h0_eq).trans h0, mul_zero]⟩,
              fun t ↦ ?_,
              fun b s hbs ↦ rescaledLastResetTime_self_le_of_ge
                (hν.monotone ω) (hν.right_continuous ω) hn1 hbs,
              hω, rfl⟩))
            change (rescaledLastResetTime ν n ω t : ℝ) ≤ t.1
            rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n t]
            have hle : (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg hnpos.le t.2.1⟩ ω : ℝ) ≤
                (n : ℝ) * t.1 :=
              lastResetTime_le_self (hν.monotone ω) (hν.right_continuous ω) _
            calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * t.1, mul_nonneg hnpos.le t.2.1⟩ ω : ℝ)
                ≤ (n : ℝ)⁻¹ * ((n : ℝ) * t.1) :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
              _ = t.1 := inv_mul_cancel_left₀ hnpos.ne' t.1
          · exact Or.inl (Or.inr h0)
        · exact Or.inr hw_in
      calc P {ω | x ≤ ξ_sup n ω}
          ≤ P ((ξ_lp n ⁻¹' B_set) ∪ {ω | B 0 ω ≠ 0}) + P (w_path n ⁻¹' K_wᶜ) :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ P (ξ_lp n ⁻¹' B_set) + P {ω | B 0 ω ≠ 0} + P (w_path n ⁻¹' K_wᶜ) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ = P (ξ_lp n ⁻¹' B_set) + P (w_path n ⁻¹' K_wᶜ) := by
            rw [ae_iff.mp hB.eval_zero_ae_eq_zero, add_zero]
    -- Every `u ∈ B_set` satisfies `supremumRate r x ≤ resettingRate r u`
    have hinf_B : supremumRate r x ≤ ⨅ u ∈ B_set, resettingRate r u := by
      refine le_iInf₂ fun u hu ↦ ?_
      rcases eq_top_or_lt_top (resettingRate r u) with htop | hlt_u
      · simp [htop]
      rw [resettingRate_def, contractedRate_apply] at hlt_u ⊢
      refine le_iInf₂ fun f_orig hf_orig_eq ↦ ?_
      rcases eq_top_or_lt_top (resettingRateCadlag r f_orig) with htop_f | hlt_f
      · simp [htop_f]
      have hf_ac := isResettingAC0_of_resettingRateCadlag_lt_top hlt_f
      let f : CadlagUnitInterval := normalizeAtOne f_orig
      have hf_eq_u : cadlagToLpOne f = u :=
        (cadlagToLpOne_normalizeAtOne f_orig).trans hf_orig_eq
      have hrate_eq := resettingRateCadlag_normalizeAtOne_of_jump r hf_ac.1 hf_ac.2.1
      rw [← hrate_eq]
      have hf_lt : resettingRateCadlag r f < ⊤ := hrate_eq.trans_lt hlt_f
      obtain ⟨hf0, hjump⟩ := normalizeAtOne_jump_zero hf_ac.1 hf_ac.2.1
      have hex_g : ∃ g : ℝ → ℝ, IsResettingL2Rep f g := by
        have hcond : f 0 = 0 ∧ (∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0) := ⟨hf0, hjump⟩
        rw [resettingRateCadlag_def] at hf_lt; split_ifs at hf_lt
        obtain ⟨g, h1⟩ := iInf_lt_iff.mp hf_lt
        obtain ⟨hg, _⟩ := iInf_lt_iff.mp h1
        exact ⟨g, hg⟩
      obtain ⟨g, hrep⟩ := hex_g
      rw [resettingRateCadlag_eq_of_isResettingL2Rep r hf0 hjump hrep]
      -- Show `∃ t_ε, x - ε ≤ |f t_ε|` for every `0 < ε < x`
      have hsup_f : ∀ ε : ℝ, 0 < ε → ε < x → ∃ t_ε : unitInterval, x - ε ≤ |f t_ε| := by
        intro ε hε hεx
        by_contra hnone
        push Not at hnone
        let γ : ℝ := min (ε / 4) (x / 3)
        have hγ : 0 < γ := lt_min (by positivity) (by positivity)
        obtain ⟨η₀, hη₀, hequi⟩ := exists_equicontinuous_modulus_of_isCompact hK0_comp hγ
        let η : ℝ := min (1 / 2) η₀
        have hη : 0 < η := lt_min (by norm_num) hη₀
        obtain ⟨u_seq, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hu
        choose w_seq τ_seq hmono_seq hrc_seq hw_K0 hτ_le hτ_idemp hx_sup hg_eq using hu_mem
        let g_seq (k : ℕ) : CadlagUnitInterval :=
          resetTransformCadlag (w_seq k) (hmono_seq k) (hrc_seq k)
        have hex_tk (k : ℕ) : ∃ t_k : unitInterval, x - γ < |g_seq k t_k| := by
          have hlt : x - γ < ⨆ t : unitInterval, |g_seq k t - 0| :=
            (sub_lt_self x hγ).trans_le (hx_sup k)
          obtain ⟨t_k, htk⟩ := (lt_ciSup_iff (CadlagUnitInterval.bddAbove_range_abs_sub
            (g_seq k) 0)).mp hlt
          exact ⟨t_k, by simpa using htk⟩
        choose t_seq ht_seq using hex_tk
        have ht_gt_η (k : ℕ) : η < (t_seq k).1 - (τ_seq k (t_seq k)).1 := by
          by_contra hle_η
          have hdiff : |(t_seq k).1 - (τ_seq k (t_seq k)).1| ≤ η₀ := by
            rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hτ_le k (t_seq k))))]
            exact (not_lt.mp hle_η).trans (min_le_right _ _)
          have hle_γ : |g_seq k (t_seq k)| ≤ γ := hequi _ (hw_K0 k) _ _ hdiff
          have hγ_le_x3 : γ ≤ x / 3 := min_le_right _ _
          linarith [ht_seq k]
        have hplat (k : ℕ) (s : unitInterval)
            (hs : s.1 ∈ Set.Icc ((t_seq k).1 - η) (t_seq k).1) :
            x - ε / 2 ≤ |g_seq k s| := by
          have hτ_eq : τ_seq k s = τ_seq k (t_seq k) := by
            refine le_antisymm (hmono_seq k (Subtype.coe_le_coe.mp hs.2)) ?_
            exact hτ_idemp k (t_seq k) s (by linarith [ht_gt_η k, hs.1])
          have hdiff_w : |g_seq k s - g_seq k (t_seq k)| ≤ γ := by
            have heq_w : g_seq k s - g_seq k (t_seq k) =
                w_seq k s - w_seq k (t_seq k) := by
              change (w_seq k s - w_seq k (τ_seq k s)) -
                (w_seq k (t_seq k) - w_seq k (τ_seq k (t_seq k))) = _
              rw [hτ_eq]; ring
            rw [heq_w]
            refine hequi _ (hw_K0 k) s (t_seq k) ?_
            rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
            linarith [hs.1, min_le_right (1 / 2) η₀]
          have htri := abs_sub_abs_le_abs_sub (g_seq k (t_seq k)) (g_seq k s)
          rw [abs_sub_comm] at htri
          have hγ_ε4 : γ ≤ ε / 4 := min_le_left _ _
          linarith [ht_seq k]
        obtain ⟨t_star, _, φ, hφ_mono, ht_tend⟩ :=
          isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ (t_seq k))
        have ht_star_ge_η : η ≤ t_star.1 :=
          ge_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp ht_tend)
            (Eventually.of_forall fun k ↦ by
              dsimp only [Function.comp_apply]
              linarith [ht_gt_η (φ k), (τ_seq (φ k) (t_seq (φ k))).2.1])
        have hev_close : ∀ᶠ k : ℕ in atTop, |(t_seq (φ k)).1 - t_star.1| < η / 4 := by
          have hd := tendsto_iff_dist_tendsto_zero.mp ht_tend
          exact (tendsto_order.mp hd).2 (η / 4) (by positivity)
        have hdist_tend0 : Tendsto (fun k ↦ dist (u_seq (φ k)) u) atTop (𝓝 0) :=
          (tendsto_iff_dist_tendsto_zero.mp hu_tend).comp hφ_mono.tendsto_atTop
        have hev_small := (tendsto_order.mp hdist_tend0).2 (ε * η / 8) (by positivity)
        obtain ⟨k₀, hk_close, hk_small⟩ := (hev_close.and hev_small).exists
        -- Lower bound `dist (u_seq (φ k₀)) u` on `Ioo (t_star - 3η/4) (t_star - η/4)`
        let J : Set ℝ := Set.Ioo (t_star.1 - 3 * η / 4) (t_star.1 - η / 4)
        have hJ_sub : J ⊆ Set.Icc (0 : ℝ) 1 :=
          fun y hy ↦ ⟨by linarith [hy.1, ht_star_ge_η], by linarith [hy.2, t_star.2.2]⟩
        have hint_diff : IntegrableOn
            (fun y : ℝ ↦ |((u_seq (φ k₀) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y -
              ((u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y|) (Set.Icc (0 : ℝ) 1) volume :=
          ((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
            (memLp_one_iff_integrable.mp (Lp.memLp _))).abs
        have hae_J : ∀ᵐ y ∂volume.restrict J,
            ε / 2 ≤ |((u_seq (φ k₀) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y -
              ((u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y| := by
          have h1 : ∀ᵐ y ∂volume.restrict J,
              ((u_seq (φ k₀) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y =
                g_seq (φ k₀) (clampUnit y) := by
            rw [← hg_eq (φ k₀)]
            exact ae_restrict_of_ae_restrict_of_subset hJ_sub (cadlagToLpOne_coeFn _)
          have h2 : ∀ᵐ y ∂volume.restrict J,
              ((u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y = f (clampUnit y) := by
            rw [← hf_eq_u]
            exact ae_restrict_of_ae_restrict_of_subset hJ_sub (cadlagToLpOne_coeFn f)
          filter_upwards [ae_restrict_mem measurableSet_Ioo, h1, h2] with y hy hy1 hy2
          rw [hy1, hy2, clampUnit_of_mem (hJ_sub hy)]
          let s_y : unitInterval := ⟨y, hJ_sub hy⟩
          have hs_in : s_y.1 ∈ Set.Icc ((t_seq (φ k₀)).1 - η) (t_seq (φ k₀)).1 := by
            have habs := abs_lt.mp hk_close
            exact ⟨by linarith [hy.1, habs.2], by linarith [hy.2, habs.1]⟩
          have hge_g := hplat (φ k₀) s_y hs_in
          have hlt_f := hnone s_y
          have htri := abs_sub_abs_le_abs_sub (g_seq (φ k₀) s_y) (f s_y)
          linarith
        have hdist_ge : ε * η / 4 ≤ dist (u_seq (φ k₀)) u := by
          rw [dist_lpOne_eq_integral_abs_sub]
          calc ε * η / 4
              = ∫ _ in J, (ε / 2) := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioo,
                  ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
                ring
            _ ≤ ∫ y in J, |((u_seq (φ k₀) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y -
                  ((u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y| :=
                integral_mono_ae (integrableOn_const (C := ε / 2) (hs := measure_Ioo_lt_top.ne))
                  (hint_diff.mono_set hJ_sub) hae_J
            _ ≤ ∫ y in Set.Icc (0 : ℝ) 1,
                  |((u_seq (φ k₀) : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y -
                    ((u : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) y| :=
                setIntegral_mono_set hint_diff (.of_forall fun _ ↦ abs_nonneg _)
                  (.of_forall hJ_sub)
        linarith [mul_pos hε hη]
      -- Deduce `x ^ 2 ≤ (volume (nonzeroIcc f)).toReal * ∫ s in nonzeroIcc f, g s ^ 2`
      let V : ℝ := (volume (nonzeroIcc f)).toReal
      let E : ℝ := ∫ s in nonzeroIcc f, g s ^ 2
      have hsq_le : x ^ 2 ≤ V * E := by
        let ε_m (m : ℕ) : ℝ := min (x / 2) (1 / ((m : ℝ) + 2))
        have hstep (m : ℕ) : (x - ε_m m) ^ 2 ≤ V * E := by
          have hm1 : 0 < ε_m m := lt_min (half_pos hx_pos) (by positivity)
          have hm2 : ε_m m < x := (min_le_left _ _).trans_lt (half_lt_self hx_pos)
          obtain ⟨t_m, htm⟩ := hsup_f (ε_m m) hm1 hm2
          have h1 : (x - ε_m m) ^ 2 ≤ |f t_m| ^ 2 :=
            pow_le_pow_left₀ (by linarith) htm 2
          rw [sq_abs] at h1
          exact h1.trans (sq_apply_le_volume_mul_setIntegral_sq hf0 hjump hrep t_m)
        have hε_tend : Tendsto ε_m atTop (𝓝 0) := by
          refine squeeze_zero (fun m ↦ lt_min (half_pos hx_pos) (by positivity) |>.le)
            (fun m ↦ min_le_right _ _) ?_
          exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
            fun m ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
        have hsq_tend : Tendsto (fun m ↦ (x - ε_m m) ^ 2) atTop (𝓝 (x ^ 2)) := by
          simpa using ((tendsto_const_nhds (x := x)).sub hε_tend).pow 2
        exact le_of_tendsto hsq_tend (Eventually.of_forall hstep)
      have hvol_fin : volume (nonzeroIcc f) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (nonzeroIcc_subset_Icc f))
      have hE_nn : 0 ≤ E := by
        dsimp only [E]
        rw [setIntegral_nonzeroIcc_eq_nonzeroIoo]
        exact setIntegral_nonneg (isOpen_nonzeroIoo hjump).measurableSet fun _ _ ↦ sq_nonneg _
      have hV_pos : 0 < V := by
        by_contra hle0
        have hV0 : V = 0 := le_antisymm (not_lt.mp hle0) ENNReal.toReal_nonneg
        rw [hV0, zero_mul] at hsq_le
        linarith [pow_pos hx_pos 2]
      have hV_le1 : V ≤ 1 := by
        have hm1 : volume (nonzeroIcc f) ≤ 1 :=
          (measure_mono (nonzeroIcc_subset_Icc f)).trans_eq (by simp [Real.volume_Icc])
        exact (ENNReal.toReal_mono ENNReal.one_ne_top hm1).trans_eq ENNReal.toReal_one
      have hdiv_le : x ^ 2 / (2 * V) ≤ (1 / 2 : ℝ) * E := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hvol_eq : (r : ℝ≥0∞) * volume (nonzeroIcc f) = ENNReal.ofReal ((r : ℝ) * V) := by
        rw [ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_toReal hvol_fin]
      rw [hvol_eq, ← ENNReal.ofReal_add (by positivity) (by positivity),
        supremumRate_eq_iInf_Ioc hr hx]
      exact (iInf₂_le V ⟨hV_pos, hV_le1⟩).trans
        (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hdiv_le))
    -- Apply Theorem 1 upper bound on `B_set` + largest-term principle
    have hub_B := (hLDP_1.upper_bound B_set isClosed_closure).trans
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_B))
    refine ((limsup_le_limsup (hprob_le.mono fun n hn ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone hn)
        (EReal.coe_nonneg.mpr (invSpeed _ n).2))).trans_eq
      (limsup_mul_log_add (tendsto_invSpeed_zero tendsto_natCast_atTop_atTop) _ _)).trans ?_
    exact max_le_max hub_B hKw_tail.le
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · have hnp : -(supremumRate r x : EReal) ≤ 0 := by simp [EReal.coe_ennreal_nonneg]
    exact (hM 0).trans ((max_le hnp (by simp)).trans (EReal.coe_nonneg.mpr hz0))
  · let M : ℝ≥0 := ⟨-z, by linarith⟩
    have hMz : -((M : ℝ) : EReal) ≤ (z : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; change -(-z) ≤ z; linarith
    exact (hM M).trans (max_le hz.le hMz)

/-- Open-tail lower bound for $\sup_{t \in [0, 1]} |\xi_n(t)| > x$ (`\eqref{02.05.7}`–
`\eqref{02.05.10}`, `wr1.tex` lines 897–925). -/
theorem le_liminf_sup_rescaledWienerResetting_gt {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    -(supremumRate r x : EReal) ≤
      liminf (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P {ω | x <
            rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n ω}))
        atTop := by
  let ξ_sup := rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous
  let ξ_cad := rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous
  let ξ_lp := rescaledWienerResettingLpOne B ν hB_cont hν.monotone hν.right_continuous
  have hLDP_1 := hasLDP_rescaledWienerResetting_lpOne hr hB hB_meas hB_cont hν hindep
  have hlow_C := hLDP_1.lower_bound (essSupGtSet x) (isOpen_essSupGtSet x)
  have hsub_ev (n : ℕ) : ((P.map (ξ_lp n)) (essSupGtSet x)) ≤ P {ω | x < ξ_sup n ω} := by
    rw [Measure.map_apply (measurable_rescaledWienerResettingLpOne hB_meas hB_cont hν.measurable
      hν.monotone hν.right_continuous n) (isOpen_essSupGtSet x).measurableSet]
    refine measure_mono fun ω hω ↦ ?_
    have hnot_ae : ¬ (∀ᵐ t ∂unitLebesgue, |ξ_cad n ω (clampUnit t)| ≤ x) := by
      intro hae
      apply hω
      filter_upwards [cadlagToLpOne_coeFn (ξ_cad n ω), hae] with t ht hle
      change |(cadlagToLpOne (ξ_cad n ω) : ℝ → ℝ) t| ≤ x
      rwa [ht]
    obtain ⟨t, ht⟩ := not_forall.mp fun hall ↦ hnot_ae (Eventually.of_forall hall)
    exact (not_le.mp ht).trans_le (CadlagUnitInterval.abs_apply_le_dist_zero (ξ_cad n ω) _)
  -- Variational upper bound `\eqref{02.05.8}`–`\eqref{02.05.10}`: `⨅ u ∈ C_x, I(u) ≤ I_sup(x)`
  have hinf_le : (⨅ u ∈ essSupGtSet x, resettingRate r u) ≤ supremumRate r x := by
    rw [supremumRate_eq_iInf_Ioc hr hx]
    refine le_iInf₂ fun δ hδ ↦ ?_
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ ≤ 1 := hδ.2
    let s : ℝ := 1 - δ
    have hs0 : 0 ≤ s := sub_nonneg.mpr hδ1
    have hs1 : s < 1 := by dsimp only [s]; linarith
    let k_seq (m : ℕ) : ℝ := x / δ + 1 / ((m : ℝ) + 1)
    have hk_pos (m : ℕ) : 0 < k_seq m := add_pos_of_nonneg_of_pos (div_nonneg hx hδ0.le)
      (by positivity)
    have hramp_in (m : ℕ) : cadlagToLpOne (rampResettingCadlag s (k_seq m)) ∈ essSupGtSet x := by
      intro hae
      have hgt1 : x < k_seq m * δ := by
        dsimp only [k_seq]
        rw [add_mul, div_mul_cancel₀ x hδ0.ne']
        have hpos_term : 0 < 1 / ((m : ℝ) + 1) * δ := by positivity
        linarith
      let a₀ : ℝ := s + x / k_seq m
      have ha₀_ge : s ≤ a₀ := le_add_of_nonneg_right (div_nonneg hx (hk_pos m).le)
      have ha₀_lt1 : a₀ < 1 := by
        dsimp only [a₀, s]
        have hlt_d : x / k_seq m < δ := (div_lt_iff₀' (hk_pos m)).mpr hgt1
        linarith
      have hboth := hae.and (cadlagToLpOne_coeFn (rampResettingCadlag s (k_seq m)))
      have hnull : unitLebesgue (Set.Ioo a₀ 1) = 0 := by
        rw [← nonpos_iff_eq_zero]
        refine (measure_mono fun t (ht : t ∈ Set.Ioo a₀ 1) ↦ ?_).trans_eq (ae_iff.mp hboth)
        intro ⟨hle, heq⟩
        have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hs0.trans ha₀_ge).trans ht.1.le, ht.2.le⟩
        rw [heq] at hle
        dsimp only at hle
        rw [clampUnit_of_mem htIcc, rampResettingCadlag_apply,
          max_eq_right (by linarith [ha₀_ge, ht.1] : 0 ≤ t - s),
          abs_of_pos (mul_pos (hk_pos m) (by linarith [ha₀_ge, ht.1]))] at hle
        have hgt_t : x < k_seq m * (t - s) := by
          have h1 : x = k_seq m * (a₀ - s) := by
            dsimp only [a₀]; field_simp [(hk_pos m).ne']; ring
          rw [h1]
          exact mul_lt_mul_of_pos_left (by linarith [ht.1]) (hk_pos m)
        linarith
      have hIoo_sub : Set.Ioo a₀ 1 ⊆ Set.Icc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨(hs0.trans ha₀_ge).trans ht.1.le, ht.2.le⟩
      rw [unitLebesgue_def, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left hIoo_sub,
        Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
      linarith
    have hstep (m : ℕ) : (⨅ u ∈ essSupGtSet x, resettingRate r u) ≤
        ENNReal.ofReal ((r : ℝ) * δ + (k_seq m) ^ 2 / 2 * δ) := by
      refine (iInf₂_le _ (hramp_in m)).trans_eq ?_
      have hr_eq := resettingRate_rampResettingCadlag r hs0 hs1 (hk_pos m).ne'
      have h1s : 1 - s = δ := by dsimp only [s]; ring
      rwa [h1s] at hr_eq
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((r : ℝ) * δ + (k_seq m) ^ 2 / 2 * δ))
        atTop (𝓝 (ENNReal.ofReal ((r : ℝ) * δ + x ^ 2 / (2 * δ)))) := by
      have hlim_real : Tendsto (fun m : ℕ ↦ (r : ℝ) * δ + (k_seq m) ^ 2 / 2 * δ)
          atTop (𝓝 ((r : ℝ) * δ + (x / δ) ^ 2 / 2 * δ)) := by
        have hk_t : Tendsto k_seq atTop (𝓝 (x / δ)) := by
          dsimp only [k_seq]
          simpa only [add_zero] using
            (tendsto_const_nhds (x := x / δ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_const_nhds.add (((hk_t.pow 2).div_const 2).mul_const δ)
      have hid : (r : ℝ) * δ + (x / δ) ^ 2 / 2 * δ = (r : ℝ) * δ + x ^ 2 / (2 * δ) := by
        field_simp [hδ0.ne']
      rw [← hid]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
    exact ge_of_tendsto htend (Eventually.of_forall hstep)
  exact (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_le)).trans
    (hlow_C.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub_ev n))
        (EReal.coe_nonneg.mpr (invSpeed _ n).2))))

/-- **Section 3.2 Lower Bound (`\eqref{02.05.5}`, `wr1.tex` lines 892–895)**:
for `0 < r` and `0 ≤ x`,
`-(supremumRate r x : EReal) ≤ liminf_{n → ∞} invSpeed n * log P(x ≤ sup_{t ∈ [0, 1]} |ξ_n(t)|)`. -/
theorem le_liminf_sup_rescaledWienerResetting_ge {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    -(supremumRate r x : EReal) ≤
      liminf (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤
            rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n ω}))
        atTop :=
  (le_liminf_sup_rescaledWienerResetting_gt hr hB hB_meas hB_cont hν hindep hx).trans
    (liminf_le_liminf (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono fun _ (hlt : x < _) ↦ le_of_lt hlt))
        (EReal.coe_nonneg.mpr (invSpeed _ n).2)))

/-! ### Theorem 2 (`\label{t.2}`), Full Distributional LDP on `ℝ`, and Case-1 Disproof -/

/-- **Theorem 2 (`\label{t.2}`, `wr1.tex` lines 403–412, with repaired minus sign)**:
for any reset rate `0 < r`, any Wiener process `B` independent of a rate-`r` Poisson process `ν`,
and any `x ≥ 0`,
$$\lim_{n \to \infty} \frac{1}{n} \ln \mathbf{P}\left(\sup_{t \in [0, 1]} |\xi_n(t)| \ge x\right)
= -I_{\sup}(x).$$ -/
theorem tendsto_sup_rescaledWienerResetting_tail {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤
          rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n ω}))
      atTop (𝓝 (-(supremumRate r x : EReal))) := by
  have hub := limsup_sup_rescaledWienerResetting_ge_le hr hB hB_meas hB_cont hν hindep hx
  have hlb := le_liminf_sup_rescaledWienerResetting_ge hr hB hB_meas hB_cont hν hindep hx
  have htend_inv : Tendsto (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤
          rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n ω}))
      atTop (𝓝 (-(supremumRate r x : EReal))) :=
    tendsto_order.mpr
      ⟨fun b hb ↦ eventually_lt_of_lt_liminf (hb.trans_le hlb),
       fun b hb ↦ eventually_lt_of_limsup_lt (hub.trans_lt hb)⟩
  refine htend_inv.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  exact invSpeed_mul_log_eq_of_pos (Nat.cast_pos.mpr hn) _

/-- **Full Distributional Large Deviation Principle on `ℝ` for $\sup_{t \in [0, 1]} |\xi_n(t)|$**
(`wr1.tex` line 401): for `0 < r`, the laws of `rescaledWienerResettingSup` satisfy `HasLDP` on `ℝ`
at speed $n \to +\infty$ with good rate functional `supremumRate r`. -/
theorem hasLDP_sup_rescaledWienerResetting {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} (hr : 0 < r)
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P) :
    HasLDP atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous n))
      (supremumRate r) := by
  have := hν.isProbabilityMeasure
  let ξ_sup := rescaledWienerResettingSup B ν hB_cont hν.monotone hν.right_continuous
  have hm_sup (n : ℕ) : Measurable (ξ_sup n) :=
    measurable_rescaledWienerResettingSup hB_meas hB_cont hν.measurable hν.monotone
      hν.right_continuous n
  have hε_tend := tendsto_invSpeed_zero tendsto_natCast_atTop_atTop
  have hε_pos := eventually_invSpeed_pos tendsto_natCast_atTop_atTop
  have hs_pos : 0 < Real.sqrt (2 * (r : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (NNReal.coe_pos.mpr hr))
  -- Exponential tightness on `ℝ`
  have het : IsExponentiallyTight atTop (invSpeed fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ P.map (ξ_sup n)) := by
    rw [isExponentiallyTight_def]
    intro M
    let R_cut : ℝ := ((M : ℝ) + 1) / Real.sqrt (2 * (r : ℝ))
    have hR_pos : 0 < R_cut := div_pos (by positivity) hs_pos
    refine ⟨Set.Icc 0 R_cut, isCompact_Icc, ?_⟩
    have hsub (n : ℕ) : ((P.map (ξ_sup n)) (Set.Icc 0 R_cut)ᶜ) ≤ P {ω | R_cut ≤ ξ_sup n ω} := by
      rw [Measure.map_apply (hm_sup n) isClosed_Icc.isOpen_compl.measurableSet]
      refine measure_mono fun ω hω ↦ ?_
      have hnn := rescaledWienerResettingSup_nonneg B ν hB_cont hν.monotone hν.right_continuous n ω
      by_contra hlt
      exact hω ⟨hnn, (not_le.mp hlt).le⟩
    have hub_R := limsup_sup_rescaledWienerResetting_ge_le hr hB hB_meas hB_cont hν hindep
      hR_pos.le
    have hgt_M : (M : ℝ) < supremumRateReal r R_cut := by
      have hlin := supremumRateReal_ge_linear r R_cut
      have heq : Real.sqrt (2 * (r : ℝ)) * R_cut = (M : ℝ) + 1 :=
        mul_div_cancel₀ _ hs_pos.ne'
      linarith
    have hneg_lt : -(supremumRate r R_cut : EReal) < -((M : ℝ) : EReal) := by
      rw [supremumRate_of_nonneg r hR_pos.le, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r hR_pos.le),
        ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      linarith
    exact ((limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub n))
        (EReal.coe_nonneg.mpr (invSpeed _ n).2))).trans hub_R).trans_lt hneg_lt
  refine hasLDP_of_ball_bounds_of_isExponentiallyTight hε_tend hε_pos
    (isGoodRateFunction_supremumRate hr).lowerSemicontinuous het
    (fun x δ hδ ↦ ?_) (fun x ↦ ?_)
  · -- Local ball lower bound at `x`
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rw [supremumRate_of_neg r hx_neg]; simp
    · -- `x = 0`: `{w_n ∈ ball 0 (δ / 3)} ⊆ {ξ_sup n ∈ ball 0 δ}`
      rw [supremumRate_zero, EReal.coe_ennreal_zero, neg_zero]
      have hLDP_B := hasLDP_rescaledBrownian_continuous hB hB_meas hB_cont
      have hlow0 := hLDP_B.lower_bound (Metric.ball (0 : C(unitInterval, ℝ)) (δ / 3))
        Metric.isOpen_ball
      have hinf0 : (⨅ w ∈ Metric.ball (0 : C(unitInterval, ℝ)) (δ / 3), cameronMartinRate w) = 0 :=
        le_antisymm ((iInf₂_le 0 (Metric.mem_ball_self (by positivity))).trans_eq
          cameronMartinRate_zero) bot_le
      rw [hinf0, EReal.coe_ennreal_zero, neg_zero] at hlow0
      refine hlow0.trans (liminf_le_liminf (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
          (EReal.coe_nonneg.mpr (invSpeed _ n).2)))
      rw [Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n)
        Metric.isOpen_ball.measurableSet,
        Measure.map_apply (hm_sup n) Metric.isOpen_ball.measurableSet]
      refine measure_mono fun ω hω ↦ ?_
      have h0_tr : (0 : CadlagUnitInterval) = resetTransformCadlag 0
          (monotone_rescaledLastResetTime (hν.monotone ω) (hν.right_continuous ω) n)
          (rightContinuous_rescaledLastResetTime (hν.right_continuous ω) n) :=
        DFunLike.ext _ _ fun t ↦ by simp
      have hd_le : ξ_sup n ω ≤ 2 * (δ / 3) := by
        change dist (resetTransformCadlag (rescaledBrownianPath B hB_cont n ω) _ _) 0 ≤ 2 * (δ / 3)
        rw [h0_tr]
        exact (dist_resetTransformCadlag_le _ 0 _ _).trans (by
          have hw : dist (rescaledBrownianPath B hB_cont n ω) 0 < δ / 3 := hω; linarith)
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (rescaledWienerResettingSup_nonneg _ _ _ _ _ _ _)]
      linarith
    · -- `x > 0`: difference between `{ξ_sup > max 0 (x - δ/2)}` and `{ξ_sup ≥ x + δ/2}`
      let a_low : ℝ := max 0 (x - δ / 2)
      let b_high : ℝ := x + δ / 2
      have ha_nn : 0 ≤ a_low := le_max_left _ _
      have hb_nn : 0 ≤ b_high := by dsimp only [b_high]; linarith
      have hab_strict : a_low < x := max_lt hx_pos (by linarith)
      have hxb_strict : x < b_high := by dsimp only [b_high]; linarith
      have hrate_lt : supremumRateReal r a_low < supremumRateReal r x :=
        strictMono_supremumRateReal hr hab_strict
      have hrate_gt : supremumRateReal r x < supremumRateReal r b_high :=
        strictMono_supremumRateReal hr hxb_strict
      have hmeas_add (n : ℕ) :
          P {ω | a_low < ξ_sup n ω} ≤
            ((P.map (ξ_sup n)) (Metric.ball x δ)) + P {ω | b_high ≤ ξ_sup n ω} := by
        rw [Measure.map_apply (hm_sup n) Metric.isOpen_ball.measurableSet]
        refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
        by_cases hge : b_high ≤ ξ_sup n ω
        · exact Or.inr hge
        · refine Or.inl ?_
          rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
          have hω' : a_low < ξ_sup n ω := hω
          have h1 : x - δ / 2 ≤ a_low := le_max_right _ _
          have hlt_b : ξ_sup n ω < x + δ / 2 := not_le.mp hge
          exact ⟨by linarith [hω', h1, hδ], by linarith [hlt_b, hδ]⟩
      have hlb_a := le_liminf_sup_rescaledWienerResetting_gt hr hB hB_meas hB_cont hν hindep ha_nn
      have hub_b := limsup_sup_rescaledWienerResetting_ge_le hr hB hB_meas hB_cont hν hindep hb_nn
      rw [supremumRate_of_nonneg r hx_pos.le, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r hx_pos.le), ← EReal.coe_neg]
      rw [supremumRate_of_nonneg r ha_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r ha_nn), ← EReal.coe_neg] at hlb_a
      rw [supremumRate_of_nonneg r hb_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r hb_nn), ← EReal.coe_neg] at hub_b
      have hz_lt_u : (-supremumRateReal r x : EReal) <
          liminf (fun n ↦ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
            ENNReal.log (P {ω | a_low < ξ_sup n ω})) atTop :=
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hlb_a
      have hw_lt_z : limsup (fun n ↦ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P {ω | b_high ≤ ξ_sup n ω})) atTop < (-supremumRateReal r x : EReal) :=
        hub_b.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      -- Use principle of the largest term to transfer `liminf` lower bound
      obtain ⟨z', hz_z', hz'_u⟩ := EReal.exists_between_coe_real hz_lt_u
      have hc : Tendsto (fun n : ℕ ↦
          (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) * Real.log 2) atTop (𝓝 0) := by
        simpa using (NNReal.tendsto_coe.mpr hε_tend).mul_const (Real.log 2)
      have hev_c := (tendsto_order.mp hc).2 ((z' - (-supremumRateReal r x)) / 2)
        (by linarith [EReal.coe_lt_coe_iff.mp hz_z'])
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_lt_of_lt_liminf hz'_u, hev_c,
        eventually_lt_of_limsup_lt hw_lt_z] with n hn_u hn_c hn_w
      let c_n : ℝ := (invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) * Real.log 2
      let dv : EReal := ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log ((P.map (ξ_sup n)) (Metric.ball x δ))
      let dw : EReal := ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
        ENNReal.log (P {ω | b_high ≤ ξ_sup n ω})
      have hlt_max : (z' : EReal) < (c_n : EReal) + max dv dw :=
        lt_of_lt_of_le hn_u
          ((mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmeas_add n))
            (EReal.coe_nonneg.mpr (invSpeed _ n).2)).trans (mul_log_add_le_coe_add_max _ _ _))
      have hgood : (c_n : EReal) + (-supremumRateReal r x : EReal) < (z' : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        dsimp only [c_n] at *; linarith [EReal.coe_lt_coe_iff.mp hz_z']
      rcases le_total dv dw with hvw | hwv
      · rw [max_eq_right hvw] at hlt_max
        exact absurd (lt_of_lt_of_le hlt_max (add_le_add le_rfl hn_w.le)) (not_lt_of_ge hgood.le)
      · rw [max_eq_left hwv] at hlt_max
        exact le_of_not_gt fun hcontr ↦
          not_le_of_gt (lt_trans hgood hlt_max) (add_le_add le_rfl hcontr.le)
  · -- Infimal local ball upper bound at `x`
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · refine iInf₂_le_of_le (-x / 2) (by linarith) ?_
      have hemp (n : ℕ) : (P.map (ξ_sup n)) (Metric.ball x (-x / 2)) = 0 := by
        rw [Measure.map_apply (hm_sup n) Metric.isOpen_ball.measurableSet]
        have h0_set : ξ_sup n ⁻¹' Metric.ball x (-x / 2) = ∅ := by
          ext ω; simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq,
            Set.mem_empty_iff_false, iff_false]
          intro hlt
          have hnn := rescaledWienerResettingSup_nonneg B ν hB_cont hν.monotone
            hν.right_continuous n ω
          linarith [(abs_lt.mp hlt).2]
        rw [h0_set, measure_empty]
      dsimp only [ξ_sup] at hemp
      simp_rw [hemp, ENNReal.log_zero]
      have hbot : (fun n : ℕ ↦ ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ⊥) =ᶠ[atTop]
          fun _ ↦ (⊥ : EReal) :=
        hε_pos.mono fun n hn ↦ EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hn))
      rw [limsup_congr hbot, limsup_const_bot]
      exact bot_le
    · rw [supremumRate_zero, EReal.coe_ennreal_zero, neg_zero]
      refine iInf₂_le_of_le 1 zero_lt_one ?_
      refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans_eq
        (limsup_const (0 : EReal))
      have hle1 : (P.map (ξ_sup n)) (Metric.ball 0 1) ≤ 1 := by
        rw [Measure.map_apply (hm_sup n) Metric.isOpen_ball.measurableSet]
        exact prob_le_one
      exact (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle1)
        (EReal.coe_nonneg.mpr (invSpeed _ n).2)).trans_eq (by simp)
    · rw [supremumRate_of_nonneg r hx_pos.le, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r hx_pos.le), ← EReal.coe_neg]
      refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
      have hz_gt : -supremumRateReal r x < z := EReal.coe_lt_coe_iff.mp hz
      have hcont_at : ContinuousAt (fun y : ℝ ↦ -supremumRateReal r y) x :=
        (continuous_supremumRateReal r).neg.continuousAt
      obtain ⟨η, hη, hb_cont⟩ := Metric.tendsto_nhds_nhds.mp hcont_at
        ((z - (-supremumRateReal r x)) / 2) (by linarith)
      let δ₀ : ℝ := min (x / 2) (η / 2)
      have hδ₀ : 0 < δ₀ := lt_min (half_pos hx_pos) (half_pos hη)
      have hx_sub_nn : 0 ≤ x - δ₀ := by
        have : δ₀ ≤ x / 2 := min_le_left _ _; linarith
      have hsub_ge (n : ℕ) : ((P.map (ξ_sup n)) (Metric.ball x δ₀)) ≤
          P {ω | x - δ₀ ≤ ξ_sup n ω} := by
        rw [Measure.map_apply (hm_sup n) Metric.isOpen_ball.measurableSet]
        refine measure_mono fun ω hω ↦ ?_
        rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt] at hω
        change x - δ₀ ≤ ξ_sup n ω
        linarith [hω.1]
      have hub_sub := limsup_sup_rescaledWienerResetting_ge_le hr hB hB_meas hB_cont hν hindep
        hx_sub_nn
      rw [supremumRate_of_nonneg r hx_sub_nn, EReal.coe_ennreal_ofReal,
        max_eq_left (supremumRateReal_nonneg r hx_sub_nn), ← EReal.coe_neg] at hub_sub
      have hnear := hb_cont (x := x - δ₀) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₀]
        exact (min_le_right _ _).trans_lt (half_lt_self hη))
      rw [Real.dist_eq] at hnear
      have hlt_z : -supremumRateReal r (x - δ₀) < z := by linarith [(abs_lt.mp hnear).2]
      refine iInf₂_le_of_le δ₀ hδ₀ ?_
      exact ((limsup_le_limsup (Eventually.of_forall fun n ↦
        mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hsub_ge n))
          (EReal.coe_nonneg.mpr (invSpeed _ n).2))).trans hub_sub).trans
            (EReal.coe_le_coe_iff.mpr hlt_z.le)

/-- **Case-1 Source Discrepancy Disproof (Theorem 2 omitted minus sign in `\eqref{07-06-25-2}`)**:
for every reset rate `0 < r` and every strict threshold `0 < x`, the scaled log tail probabilities
on `StdResettingSpace` do **not** converge to `+(supremumRate r x : EReal)` (the sign printed in
`wr1.tex` line 405), because `0 < supremumRate r x` whereas every term is at most `0`. -/
theorem not_tendsto_sup_rescaledWienerResetting_pos_rate {r : ℝ≥0} (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    ¬ Tendsto (fun n : ℕ ↦
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (stdResettingMeasure {ω | x ≤
            rescaledWienerResettingSup stdResettingBrownian (stdResettingPoisson r)
              continuous_stdResettingBrownian (isPoissonProcess_stdResettingPoisson r).monotone
              (isPoissonProcess_stdResettingPoisson r).right_continuous n ω}))
      atTop (𝓝 ((supremumRate r x : EReal))) := by
  intro hpos
  have hneg := tendsto_sup_rescaledWienerResetting_tail hr
    isPreBrownianReal_stdResettingBrownian measurable_stdResettingBrownian
    continuous_stdResettingBrownian (isPoissonProcess_stdResettingPoisson r)
    (indepFun_stdResettingBrownian_stdResettingPoisson r) hx.le
  have heq := tendsto_nhds_unique hpos hneg
  have hgt0 : (0 : EReal) < (supremumRate r x : EReal) :=
    EReal.coe_ennreal_pos.mpr (supremumRate_pos hr hx)
  have hlt0 : -(supremumRate r x : EReal) < 0 := by
    simpa using EReal.neg_lt_neg_iff.mpr hgt0
  exact not_lt_of_ge (heq ▸ hgt0.le) hlt0

end Papers.arxiv_2512_06325

