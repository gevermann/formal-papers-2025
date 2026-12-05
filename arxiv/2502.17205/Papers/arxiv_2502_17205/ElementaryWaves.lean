module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import Papers.arxiv_2502_17205.HyperbolicSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elementary Waves, Rankine–Hugoniot Conditions, and Temple-Field Property

This module formalizes Section 5.1 (`eq: 4.2R`–`eq: 24b`) of Rahul Barthwal and Christian Rohde,
*A hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant*
(`arXiv:2502.17205`, DOI `10.1137/25m1736992`).

## Main declarations

* `SatisfiesRankineHugoniot`, `satisfiesRankineHugoniot_iff`: Rankine–Hugoniot jump condition
  $\sigma [\![\mathbf{U}]\!] = [\![\mathbf{F}(\mathbf{U})]\!]$ (`RH`, `eq: 4.8`).
* `InRarefaction2Curve`, `rarefaction2Speed`: 2-rarefaction wave curve $R_2$ (`eq: 4.2R`)
  characterized by the constancy of the 2-Riemann invariants $f/b$, $(fb+gq)/(gq)^{1/4}$, and
  $g/q$ together with $f_l b_l \le f b$.
* `InRarefaction4Curve`, `rarefaction4Speed`, `rarefaction4Fan`: 4-rarefaction wave curve $R_4$
  (`R4`), explicit centered fan $\mathbf{U}_{R_4}(\mathbf{U}_l, \xi)$, and proof that
  $(x, t) \mapsto \mathbf{U}_{R_4}(\mathbf{U}_l, x/t)$ solves the quasilinear system
  $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$ inside the fan.
* `InContact1Curve`, `contact1Speed`, `InContact3Curve`, `contact3Speed`: 1- and 3-contact
  discontinuity curves $J_1, J_3$ (`eq: 23a`, `eq: 23b`) and Rankine–Hugoniot jump proofs.
* `shock2Phi`, `shock2Speed`, `InShock2Curve`, `shock4Speed`, `InShock4Curve`: 2- and 4-shock
  curves $S_2, S_4$ (`S_2def`, `eq: 24b`), Rankine–Hugoniot jump proofs, and equivalence with
  the Lax entropy inequalities (`laxEntropy2_iff`, `laxEntropy4_iff`).
* `fourth_field_temple_property`, `second_field_not_temple`: proof that the 4th characteristic
  field is a Temple field whereas the 2nd characteristic field is not.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Rankine–Hugoniot jump conditions -/

/-- Rankine–Hugoniot jump condition $\sigma(\mathbf{U}_r - \mathbf{U}_l) =
\mathbf{F}(\mathbf{U}_r) - \mathbf{F}(\mathbf{U}_l)$ (`RH`) across a discontinuity moving at
speed $\sigma \in \mathbb{R}$. -/
abbrev SatisfiesRankineHugoniot (sigma : ℝ) (Ul Ur : State) : Prop :=
  MeasureTheory.SatisfiesRankineHugoniot fluxVec sigma Ul Ur

lemma satisfiesRankineHugoniot_def (sigma : ℝ) (Ul Ur : State) :
    SatisfiesRankineHugoniot sigma Ul Ur ↔ sigma • (Ur - Ul) = fluxVec Ur - fluxVec Ul := by
  rw [SatisfiesRankineHugoniot, MeasureTheory.satisfiesRankineHugoniot_iff, eq_comm]

/-- Componentwise Rankine–Hugoniot jump relations (`eq: 4.8`) for the $4 \times 4$ two-layer
anti-surfactant system. -/
theorem satisfiesRankineHugoniot_iff (sigma : ℝ) (Ul Ur : State) :
    SatisfiesRankineHugoniot sigma Ul Ur ↔
      sigma * (Ur 0 - Ul 0) =
        (1 / 2 : ℝ) * (Ur 0) ^ 2 * Ur 1 - (1 / 2 : ℝ) * (Ul 0) ^ 2 * Ul 1 ∧
      sigma * (Ur 1 - Ul 1) =
        (1 / 2 : ℝ) * Ur 0 * (Ur 1) ^ 2 - (1 / 2 : ℝ) * Ul 0 * (Ul 1) ^ 2 ∧
      sigma * (Ur 2 - Ul 2) =
        ((1 / 2 : ℝ) * (Ur 2) ^ 2 * Ur 3 + Ur 0 * Ur 1 * Ur 2) -
          ((1 / 2 : ℝ) * (Ul 2) ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2) ∧
      sigma * (Ur 3 - Ul 3) =
        ((1 / 2 : ℝ) * Ur 2 * (Ur 3) ^ 2 + Ur 0 * Ur 1 * Ur 3) -
          ((1 / 2 : ℝ) * Ul 2 * (Ul 3) ^ 2 + Ul 0 * Ul 1 * Ul 3) := by
  rw [satisfiesRankineHugoniot_def, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [fluxVec_zero] using h 0
    · simpa [fluxVec_one] using h 1
    · simpa [fluxVec_two] using h 2
    · simpa [fluxVec_three] using h 3
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa [fluxVec_zero] using h0
    · simpa [fluxVec_one] using h1
    · simpa [fluxVec_two] using h2
    · simpa [fluxVec_three] using h3

/-! ### Rarefaction wave curves -/

/-- Characteristic speed $\xi = \lambda_2(\mathbf{U}) = \frac{3}{2} f b$ inside a centered
2-rarefaction fan (`eq: 4.2R`). -/
def rarefaction2Speed (U : State) : ℝ := (3 / 2 : ℝ) * U 0 * U 1

@[simp] lemma rarefaction2Speed_apply (U : State) :
    rarefaction2Speed U = (3 / 2 : ℝ) * U 0 * U 1 := by
  unfold rarefaction2Speed
  rfl

lemma rarefaction2Speed_eq_eigenval2 (U : State) : rarefaction2Speed U = eigenval2 U := by
  simp only [rarefaction2Speed_apply, eigenval2_apply]

/-- States $\mathbf{U} = (f, b, g, q)^\top$ lying on the 2-rarefaction curve $R_2$ emanating
from left state $\mathbf{U}_l = (f_l, b_l, g_l, q_l)^\top$ (`eq: 4.2R`). -/
def InRarefaction2Curve (Ul U : State) : Prop :=
  U 0 / U 1 = Ul 0 / Ul 1 ∧
  U 2 / U 3 = Ul 2 / Ul 3 ∧
  (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ ((1 / 4 : ℝ)) =
    (Ul 0 * Ul 1 + Ul 2 * Ul 3) / (Ul 2 * Ul 3) ^ ((1 / 4 : ℝ)) ∧
  Ul 0 * Ul 1 ≤ U 0 * U 1

lemma inRarefaction2Curve_iff (Ul U : State) :
    InRarefaction2Curve Ul U ↔
      U 0 / U 1 = Ul 0 / Ul 1 ∧
      U 2 / U 3 = Ul 2 / Ul 3 ∧
      (U 0 * U 1 + U 2 * U 3) / (U 2 * U 3) ^ ((1 / 4 : ℝ)) =
        (Ul 0 * Ul 1 + Ul 2 * Ul 3) / (Ul 2 * Ul 3) ^ ((1 / 4 : ℝ)) ∧
      Ul 0 * Ul 1 ≤ U 0 * U 1 := by
  unfold InRarefaction2Curve
  rfl

lemma inRarefaction2Curve_self (Ul : State) : InRarefaction2Curve Ul Ul := by
  rw [inRarefaction2Curve_iff]
  exact ⟨rfl, rfl, rfl, le_rfl⟩

theorem rarefaction2Speed_mono_of_inRarefaction2Curve {Ul U : State}
    (h : InRarefaction2Curve Ul U) :
    eigenval2 Ul ≤ eigenval2 U := by
  rw [inRarefaction2Curve_iff] at h
  simp only [eigenval2_apply]
  linarith [h.2.2.2]

/-- Characteristic speed $\xi = \lambda_4(\mathbf{U}) = f b + \frac{3}{2} g q$ inside a centered
4-rarefaction fan (`R4`). -/
def rarefaction4Speed (U : State) : ℝ := U 0 * U 1 + (3 / 2 : ℝ) * U 2 * U 3

@[simp] lemma rarefaction4Speed_apply (U : State) :
    rarefaction4Speed U = U 0 * U 1 + (3 / 2 : ℝ) * U 2 * U 3 := by
  unfold rarefaction4Speed
  rfl

lemma rarefaction4Speed_eq_eigenval4 (U : State) : rarefaction4Speed U = eigenval4 U := by
  simp only [rarefaction4Speed_apply, eigenval4_apply]

/-- States $\mathbf{U} = (f, b, g, q)^\top$ lying on the 4-rarefaction curve $R_4$ emanating
from left state $\mathbf{U}_l = (f_l, b_l, g_l, q_l)^\top$ (`R4`). -/
def InRarefaction4Curve (Ul U : State) : Prop :=
  U 2 / U 3 = Ul 2 / Ul 3 ∧
  U 0 = Ul 0 ∧
  U 1 = Ul 1 ∧
  Ul 2 * Ul 3 ≤ U 2 * U 3

lemma inRarefaction4Curve_iff (Ul U : State) :
    InRarefaction4Curve Ul U ↔
      U 2 / U 3 = Ul 2 / Ul 3 ∧
      U 0 = Ul 0 ∧
      U 1 = Ul 1 ∧
      Ul 2 * Ul 3 ≤ U 2 * U 3 := by
  unfold InRarefaction4Curve
  rfl

lemma inRarefaction4Curve_self (Ul : State) : InRarefaction4Curve Ul Ul := by
  rw [inRarefaction4Curve_iff]
  exact ⟨rfl, rfl, rfl, le_rfl⟩

theorem rarefaction4Speed_mono_of_inRarefaction4Curve {Ul U : State}
    (h : InRarefaction4Curve Ul U) :
    eigenval4 Ul ≤ eigenval4 U := by
  rw [inRarefaction4Curve_iff] at h
  rcases h with ⟨_, hf, hb, hgq⟩
  simp only [eigenval4_apply, hf, hb]
  linarith

/-- Explicit centered 4-rarefaction fan profile $\mathbf{U}_{R_4}(\mathbf{U}_l, \xi)$ solving
$\lambda_4(\mathbf{U}) = \xi$ along $R_4$ (`R4`) for $\xi \ge \lambda_4(\mathbf{U}_l)$. -/
def rarefaction4Fan (Ul : State) (xi : ℝ) : State :=
  let g := Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))
  mkState (Ul 0) (Ul 1) g ((Ul 3 / Ul 2) * g)

lemma rarefaction4Fan_def (Ul : State) (xi : ℝ) :
    rarefaction4Fan Ul xi =
      let g := Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))
      mkState (Ul 0) (Ul 1) g ((Ul 3 / Ul 2) * g) := by
  unfold rarefaction4Fan
  rfl

@[simp] lemma rarefaction4Fan_zero (Ul : State) (xi : ℝ) : rarefaction4Fan Ul xi 0 = Ul 0 := by
  simp [rarefaction4Fan]

@[simp] lemma rarefaction4Fan_one (Ul : State) (xi : ℝ) : rarefaction4Fan Ul xi 1 = Ul 1 := by
  simp [rarefaction4Fan]

@[simp] lemma rarefaction4Fan_two (Ul : State) (xi : ℝ) :
    rarefaction4Fan Ul xi 2 = Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) := by
  simp [rarefaction4Fan]

@[simp] lemma rarefaction4Fan_three (Ul : State) (xi : ℝ) :
    rarefaction4Fan Ul xi 3 =
      (Ul 3 / Ul 2) * Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) := by
  simp [rarefaction4Fan]

/-- At the left fan edge $\xi = \lambda_4(\mathbf{U}_l)$, the 4-rarefaction fan recovers
$\mathbf{U}_l$. -/
theorem rarefaction4Fan_left {Ul : State} (hUl : InStateSpace Ul) :
    rarefaction4Fan Ul (eigenval4 Ul) = Ul := by
  rw [inStateSpace_iff] at hUl
  rcases hUl with ⟨_, _, hg, hq, _⟩
  have hg0 : Ul 2 ≠ 0 := hg.ne'
  have hq0 : Ul 3 ≠ 0 := hq.ne'
  have harg : 2 * (eigenval4 Ul - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3) = (Ul 2) ^ 2 := by
    simp only [eigenval4_apply]
    field_simp
    ring
  ext i
  fin_cases i
  · simp
  · simp
  · simp only [Fin.isValue, Fin.reduceFinMk, rarefaction4Fan_two, harg,
      Real.sqrt_sq hg.le]
  · simp only [Fin.reduceFinMk, rarefaction4Fan_three, harg, Real.sqrt_sq hg.le]
    field_simp

/-- At the right fan edge $\xi = \lambda_4(\mathbf{U}_r)$ for $\mathbf{U}_r \in R_4(\mathbf{U}_l)$,
the 4-rarefaction fan recovers $\mathbf{U}_r$. -/
theorem rarefaction4Fan_right {Ul Ur : State} (hUl : InStateSpace Ul) (hUr : InStateSpace Ur)
    (hR4 : InRarefaction4Curve Ul Ur) :
    rarefaction4Fan Ul (eigenval4 Ur) = Ur := by
  rw [inStateSpace_iff] at hUl hUr
  rcases hUl with ⟨_, _, hgl, hql, _⟩
  rcases hUr with ⟨_, _, hgr, hqr, _⟩
  rw [inRarefaction4Curve_iff] at hR4
  rcases hR4 with ⟨hratio, hf, hb, _⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hql0 : Ul 3 ≠ 0 := hql.ne'
  have hqr0 : Ur 3 ≠ 0 := hqr.ne'
  have hcross : Ur 2 * Ul 3 = Ul 2 * Ur 3 := (div_eq_div_iff hqr0 hql0).mp hratio
  have harg : 2 * (eigenval4 Ur - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3) = (Ur 2) ^ 2 := by
    simp only [eigenval4_apply, hf, hb]
    have hmul : Ur 2 * Ur 3 * Ul 2 = (Ur 2) ^ 2 * Ul 3 := by
      calc
        Ur 2 * Ur 3 * Ul 2 = Ur 2 * (Ul 2 * Ur 3) := by ring
        _ = Ur 2 * (Ur 2 * Ul 3) := by rw [← hcross]
        _ = (Ur 2) ^ 2 * Ul 3 := by ring
    calc
      2 * (Ul 0 * Ul 1 + 3 / 2 * Ur 2 * Ur 3 - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)
          = 3 * (Ur 2 * Ur 3 * Ul 2) / (3 * Ul 3) := by ring
      _ = 3 * ((Ur 2) ^ 2 * Ul 3) / (3 * Ul 3) := by rw [hmul]
      _ = (Ur 2) ^ 2 := by field_simp
  ext i
  fin_cases i
  · simp [hf]
  · simp [hb]
  · simp only [Fin.reduceFinMk, rarefaction4Fan_two, harg, Real.sqrt_sq hgr.le]
  · simp only [Fin.reduceFinMk, rarefaction4Fan_three, harg, Real.sqrt_sq hgr.le]
    field_simp
    linarith

/-- Inside the fan $\xi \ge \lambda_4(\mathbf{U}_l)$, $\mathbf{U}_{R_4}(\mathbf{U}_l, \xi)$
belongs to $\mathcal{U}$, lies on $R_4(\mathbf{U}_l)$, and satisfies
$\lambda_4(\mathbf{U}_{R_4}(\mathbf{U}_l, \xi)) = \xi$. -/
theorem rarefaction4Fan_spec {Ul : State} (hUl : InStateSpace Ul) {xi : ℝ}
    (hxi : eigenval4 Ul ≤ xi) :
    InStateSpace (rarefaction4Fan Ul xi) ∧
      InRarefaction4Curve Ul (rarefaction4Fan Ul xi) ∧
      eigenval4 (rarefaction4Fan Ul xi) = xi := by
  rw [inStateSpace_iff] at hUl
  rcases hUl with ⟨hfl, hbl, hgl, hql, hfgl⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hql0 : Ul 3 ≠ 0 := hql.ne'
  have hxi' : Ul 0 * Ul 1 + (3 / 2 : ℝ) * Ul 2 * Ul 3 ≤ xi := by
    simpa [eigenval4_apply] using hxi
  have harg_pos : 0 < 2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3) := by
    have : 0 < xi - Ul 0 * Ul 1 := by linarith [mul_pos hgl hql]
    positivity
  have hsq :
      (Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) ^ 2 =
        2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3) :=
    Real.sq_sqrt harg_pos.le
  have hgq :
      rarefaction4Fan Ul xi 2 * rarefaction4Fan Ul xi 3 = (2 / 3 : ℝ) * (xi - Ul 0 * Ul 1) := by
    simp only [rarefaction4Fan_two, rarefaction4Fan_three]
    calc
      Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) *
          ((Ul 3 / Ul 2) * Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)))
        = (Ul 3 / Ul 2) *
            (Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) ^ 2 := by ring
      _ = (Ul 3 / Ul 2) * (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) := by rw [hsq]
      _ = (2 / 3 : ℝ) * (xi - Ul 0 * Ul 1) := by field_simp
  have hsqrt_pos : 0 < Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) :=
    Real.sqrt_pos.mpr harg_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [inStateSpace_iff]
    refine ⟨by simpa using hfl, by simpa using hbl, by simpa using hsqrt_pos, ?_, ?_⟩
    · simp only [rarefaction4Fan_three]; positivity
    · simp only [rarefaction4Fan_zero, rarefaction4Fan_one]; linarith
  · rw [inRarefaction4Curve_iff]
    refine ⟨?_, by simp, by simp, by linarith⟩
    simp only [rarefaction4Fan_two, rarefaction4Fan_three]
    have hs0 : Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) ≠ 0 := hsqrt_pos.ne'
    field_simp
  · simp only [eigenval4_apply, rarefaction4Fan_zero, rarefaction4Fan_one]
    calc
      Ul 0 * Ul 1 + 3 / 2 * rarefaction4Fan Ul xi 2 * rarefaction4Fan Ul xi 3
        = Ul 0 * Ul 1 + 3 / 2 * (rarefaction4Fan Ul xi 2 * rarefaction4Fan Ul xi 3) := by ring
      _ = Ul 0 * Ul 1 + 3 / 2 * ((2 / 3 : ℝ) * (xi - Ul 0 * Ul 1)) := by rw [hgq]
      _ = xi := by ring

private lemma hasDerivAt_rarefaction4Fan {Ul : State} (hUl : InStateSpace Ul) {xi : ℝ}
    (hxi : Ul 0 * Ul 1 < xi) :
    HasDerivAt (rarefaction4Fan Ul)
      (((1 / 3 : ℝ) /
        Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) •
        rightEigenvector4 (rarefaction4Fan Ul xi)) xi := by
  rw [inStateSpace_iff] at hUl
  rcases hUl with ⟨_, _, hgl, hql, _⟩
  have hgl0 : Ul 2 ≠ 0 := hgl.ne'
  have hql0 : Ul 3 ≠ 0 := hql.ne'
  have harg_pos : 0 < 2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3) := by
    have : 0 < xi - Ul 0 * Ul 1 := sub_pos.mpr hxi
    positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) :=
    Real.sqrt_pos.mpr harg_pos
  have hsqrt_ne : Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)) ≠ 0 := hsqrt_pos.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))
      (2 * Ul 2 / (3 * Ul 3)) xi := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - Ul 0 * Ul 1) 1 xi := (hasDerivAt_id xi).sub_const _
    simpa [mul_one] using ((h1.const_mul (2 : ℝ)).mul_const (Ul 2)).div_const (3 * Ul 3)
  have hg : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 * (s - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)))
      ((2 * Ul 2 / (3 * Ul 3)) /
        (2 * Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3)))) xi :=
    hlin.sqrt harg_pos.ne'
  have hg' :
      HasDerivAt (fun s : ℝ ↦ rarefaction4Fan Ul s 2)
        (((1 / 3 : ℝ) /
          Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) *
          (rarefaction4Fan Ul xi 2 / rarefaction4Fan Ul xi 3)) xi := by
    have hfun : (fun s : ℝ ↦ Real.sqrt (2 * (s - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) =
        (fun s : ℝ ↦ rarefaction4Fan Ul s 2) := by
      funext s; simp [rarefaction4Fan_two]
    rw [← hfun]
    refine hg.congr_deriv ?_
    simp only [rarefaction4Fan_two, rarefaction4Fan_three]
    field_simp
  have hq' :
      HasDerivAt (fun s : ℝ ↦ rarefaction4Fan Ul s 3)
        ((1 / 3 : ℝ) /
          Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) xi := by
    have hfun : (fun s : ℝ ↦ (Ul 3 / Ul 2) *
          Real.sqrt (2 * (s - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) =
        (fun s : ℝ ↦ rarefaction4Fan Ul s 3) := by
      funext s; simp [rarefaction4Fan_three]
    rw [← hfun]
    refine (hg.const_mul (Ul 3 / Ul 2)).congr_deriv ?_
    field_simp
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s : ℝ ↦ fun i : Fin 4 ↦ rarefaction4Fan Ul s i)
      (ContinuousLinearMap.pi fun i : Fin 4 ↦
        ContinuousLinearMap.toSpanSingleton ℝ
          ((((1 / 3 : ℝ) /
            Real.sqrt (2 * (xi - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))) •
            rightEigenvector4 (rarefaction4Fan Ul xi)) i)) xi := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [rarefaction4Fan_zero, rightEigenvector4_apply] using
        (hasDerivAt_const xi (Ul 0)).hasFDerivAt
    · simpa [rarefaction4Fan_one, rightEigenvector4_apply] using
        (hasDerivAt_const xi (Ul 1)).hasFDerivAt
    · simpa [rightEigenvector4_apply, mkState_two] using hg'.hasFDerivAt
    · simpa [rightEigenvector4_apply, mkState_three] using hq'.hasFDerivAt
  refine hpi.congr_fderiv ?_
  ext s
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- Inside the 4-rarefaction fan ($t > 0$,
$\lambda_4(\mathbf{U}_l) \le x/t \le \lambda_4(\mathbf{U}_r)$), the self-similar profile
$\mathbf{U}(x, t) = \mathbf{U}_{R_4}(\mathbf{U}_l, x/t)$ is a classical solution of the
quasilinear system $\mathbf{U}_t + \mathbf{DF}(\mathbf{U})\mathbf{U}_x = 0$. -/
theorem rarefaction4Fan_solves_quasilinear {Ul : State} (hUl : InStateSpace Ul) {x t : ℝ}
    (ht : 0 < t) (hxi : eigenval4 Ul ≤ x / t) :
    ∃ Ut Ux : State,
      HasDerivAt (fun τ : ℝ ↦ rarefaction4Fan Ul (x / τ)) Ut t ∧
      HasDerivAt (fun y : ℝ ↦ rarefaction4Fan Ul (y / t)) Ux x ∧
      Ut + fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ Ux = 0 := by
  have hspec := rarefaction4Fan_spec hUl hxi
  have hU_in : InStateSpace (rarefaction4Fan Ul (x / t)) := hspec.1
  have heig4 : eigenval4 (rarefaction4Fan Ul (x / t)) = x / t := hspec.2.2
  have hgt : Ul 0 * Ul 1 < x / t := by
    rw [inStateSpace_iff] at hUl
    rcases hUl with ⟨_, _, hgl, hql, _⟩
    simp only [eigenval4_apply] at hxi
    linarith [mul_pos hgl hql]
  have hV := hasDerivAt_rarefaction4Fan hUl hgt
  set d := (1 / 3 : ℝ) / Real.sqrt (2 * (x / t - Ul 0 * Ul 1) * Ul 2 / (3 * Ul 3))
  set V' : State := d • rightEigenvector4 (rarefaction4Fan Ul (x / t))
  have ht0 : t ≠ 0 := ht.ne'
  have h_inv_t : HasDerivAt (fun τ : ℝ ↦ x / τ) (-x / t ^ 2) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv ht0).const_mul x)
  have h_div_x : HasDerivAt (fun y : ℝ ↦ y / t) (1 / t) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).mul_const t⁻¹)
  have hUt : HasDerivAt (fun τ : ℝ ↦ rarefaction4Fan Ul (x / τ)) ((-x / t ^ 2) • V') t := by
    simpa only [Function.comp_def] using HasDerivAt.scomp t hV h_inv_t
  have hUx : HasDerivAt (fun y : ℝ ↦ rarefaction4Fan Ul (y / t)) ((1 / t) • V') x := by
    simpa only [Function.comp_def] using HasDerivAt.scomp x hV h_div_x
  refine ⟨(-x / t ^ 2) • V', (1 / t) • V', hUt, hUx, ?_⟩
  have heigvec := (fluxJacobian_mulVec_rightEigenvector hU_in).2.2.2
  have hmulV' : fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ V' = (x / t) • V' := by
    calc
      fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ (d • rightEigenvector4 _)
        = d • (fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ rightEigenvector4 _) :=
          Matrix.mulVec_smul _ d _
      _ = d • (eigenval4 (rarefaction4Fan Ul (x / t)) • rightEigenvector4 _) := by rw [heigvec]
      _ = d • ((x / t) • rightEigenvector4 _) := by rw [heig4]
      _ = (x / t) • (d • rightEigenvector4 _) := smul_comm d (x / t) _
  calc
    (-x / t ^ 2) • V' + fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ ((1 / t) • V')
      = (-x / t ^ 2) • V' + (1 / t) • (fluxJacobian (rarefaction4Fan Ul (x / t)) *ᵥ V') := by
        rw [Matrix.mulVec_smul]
    _ = (-x / t ^ 2) • V' + (1 / t) • ((x / t) • V') := by rw [hmulV']
    _ = (-x / t ^ 2) • V' + ((x / t) • ((1 / t) • V')) := by rw [smul_comm (1 / t) (x / t) V']
    _ = (-x / t ^ 2) • V' + ((x / t) * (1 / t)) • V' := by rw [smul_smul (x / t) (1 / t) V']
    _ = (-x / t ^ 2 + (x / t) * (1 / t)) • V' := by rw [← add_smul]
    _ = (0 : ℝ) • V' := by congr 1; field_simp; ring
    _ = 0 := zero_smul ℝ V'

/-! ### Contact discontinuity curves -/

/-- Propagation speed $\sigma_1 = \frac{1}{2} f_l b_l$ of a 1-contact discontinuity (`eq: 23a`). -/
def contact1Speed (Ul : State) : ℝ := (1 / 2 : ℝ) * Ul 0 * Ul 1

@[simp] lemma contact1Speed_apply (Ul : State) : contact1Speed Ul = (1 / 2 : ℝ) * Ul 0 * Ul 1 := by
  unfold contact1Speed
  rfl

lemma contact1Speed_eq_eigenval1 (Ul : State) : contact1Speed Ul = eigenval1 Ul := by
  simp only [contact1Speed_apply, eigenval1_apply]

/-- States $\mathbf{U}$ connected to $\mathbf{U}_l$ by a 1-contact discontinuity $J_1$
(`eq: 23a`): $f b = f_l b_l$, $g = g_l$, $q = q_l$. -/
def InContact1Curve (Ul U : State) : Prop :=
  U 0 * U 1 = Ul 0 * Ul 1 ∧ U 2 = Ul 2 ∧ U 3 = Ul 3

lemma inContact1Curve_iff (Ul U : State) :
    InContact1Curve Ul U ↔ U 0 * U 1 = Ul 0 * Ul 1 ∧ U 2 = Ul 2 ∧ U 3 = Ul 3 := by
  unfold InContact1Curve
  rfl

theorem contact1Speed_eq_eigenval1_right {Ul U : State} (h : InContact1Curve Ul U) :
    contact1Speed Ul = eigenval1 U := by
  rw [inContact1Curve_iff] at h
  simp only [contact1Speed_apply, eigenval1_apply]
  linarith [h.1]

/-- Every pair $(\mathbf{U}_l, \mathbf{U})$ on the 1-contact curve $J_1$ satisfies the
Rankine–Hugoniot jump condition with speed $\sigma_1 = \frac{1}{2} f_l b_l$ (`eq: 23a`). -/
theorem satisfiesRankineHugoniot_contact1 {Ul U : State} (h : InContact1Curve Ul U) :
    SatisfiesRankineHugoniot (contact1Speed Ul) Ul U := by
  rw [inContact1Curve_iff] at h
  rcases h with ⟨hfb, hg, hq⟩
  rw [satisfiesRankineHugoniot_iff]
  simp only [contact1Speed_apply, hg, hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      1 / 2 * Ul 0 * Ul 1 * (U 0 - Ul 0)
        = 1 / 2 * (U 0 * U 1) * U 0 - 1 / 2 * Ul 0 ^ 2 * Ul 1 := by rw [hfb]; ring
      _ = 1 / 2 * U 0 ^ 2 * U 1 - 1 / 2 * Ul 0 ^ 2 * Ul 1 := by ring
  · calc
      1 / 2 * Ul 0 * Ul 1 * (U 1 - Ul 1)
        = 1 / 2 * (U 0 * U 1) * U 1 - 1 / 2 * Ul 0 * Ul 1 ^ 2 := by rw [hfb]; ring
      _ = 1 / 2 * U 0 * U 1 ^ 2 - 1 / 2 * Ul 0 * Ul 1 ^ 2 := by ring
  · linear_combination -Ul 2 * hfb
  · linear_combination -Ul 3 * hfb

/-- Propagation speed $\sigma_3 = f_l b_l + \frac{1}{2} g_l q_l$ of a 3-contact discontinuity
(`eq: 23b`). -/
def contact3Speed (Ul : State) : ℝ := Ul 0 * Ul 1 + (1 / 2 : ℝ) * Ul 2 * Ul 3

@[simp] lemma contact3Speed_apply (Ul : State) :
    contact3Speed Ul = Ul 0 * Ul 1 + (1 / 2 : ℝ) * Ul 2 * Ul 3 := by
  unfold contact3Speed
  rfl

lemma contact3Speed_eq_eigenval3 (Ul : State) : contact3Speed Ul = eigenval3 Ul := by
  simp only [contact3Speed_apply, eigenval3_apply]

/-- States $\mathbf{U}$ connected to $\mathbf{U}_l$ by a 3-contact discontinuity $J_3$
(`eq: 23b`): $f = f_l$, $b = b_l$, $g q = g_l q_l$. -/
def InContact3Curve (Ul U : State) : Prop :=
  U 0 = Ul 0 ∧ U 1 = Ul 1 ∧ U 2 * U 3 = Ul 2 * Ul 3

lemma inContact3Curve_iff (Ul U : State) :
    InContact3Curve Ul U ↔ U 0 = Ul 0 ∧ U 1 = Ul 1 ∧ U 2 * U 3 = Ul 2 * Ul 3 := by
  unfold InContact3Curve
  rfl

theorem contact3Speed_eq_eigenval3_right {Ul U : State} (h : InContact3Curve Ul U) :
    contact3Speed Ul = eigenval3 U := by
  rw [inContact3Curve_iff] at h
  rcases h with ⟨hf, hb, hgq⟩
  simp only [contact3Speed_apply, eigenval3_apply, hf, hb]
  linarith

/-- Every pair $(\mathbf{U}_l, \mathbf{U})$ on the 3-contact curve $J_3$ satisfies the
Rankine–Hugoniot jump condition with speed $\sigma_3 = f_l b_l + \frac{1}{2} g_l q_l$
(`eq: 23b`). -/
theorem satisfiesRankineHugoniot_contact3 {Ul U : State} (h : InContact3Curve Ul U) :
    SatisfiesRankineHugoniot (contact3Speed Ul) Ul U := by
  rw [inContact3Curve_iff] at h
  rcases h with ⟨hf, hb, hgq⟩
  rw [satisfiesRankineHugoniot_iff]
  simp only [contact3Speed_apply, hf, hb]
  refine ⟨by ring, by ring, ?_, ?_⟩
  · calc
      (Ul 0 * Ul 1 + 1 / 2 * Ul 2 * Ul 3) * (U 2 - Ul 2)
        = Ul 0 * Ul 1 * (U 2 - Ul 2) + 1 / 2 * (U 2 * U 3) * U 2 - 1 / 2 * Ul 2 ^ 2 * Ul 3 := by
          rw [hgq]; ring
      _ = (1 / 2 * U 2 ^ 2 * U 3 + Ul 0 * Ul 1 * U 2) -
            (1 / 2 * Ul 2 ^ 2 * Ul 3 + Ul 0 * Ul 1 * Ul 2) := by ring
  · calc
      (Ul 0 * Ul 1 + 1 / 2 * Ul 2 * Ul 3) * (U 3 - Ul 3)
        = Ul 0 * Ul 1 * (U 3 - Ul 3) + 1 / 2 * (U 2 * U 3) * U 3 - 1 / 2 * Ul 2 * Ul 3 ^ 2 := by
          rw [hgq]; ring
      _ = (1 / 2 * U 2 * U 3 ^ 2 + Ul 0 * Ul 1 * U 3) -
            (1 / 2 * Ul 2 * Ul 3 ^ 2 + Ul 0 * Ul 1 * Ul 3) := by ring

end Papers.arxiv_2502_17205
