module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Unifying the Landscape of
   Super-Logarithmic Dynamic Cell-Probe Lower Bounds", arXiv:2510.17717,
   https://arxiv.org/abs/2510.17717. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.CellProbe.Chronogram
public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Product
import Papers.arxiv_2510_17717.InfoTheory
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Generalized Multiphase Problem (`arxiv-2510.17717`, Sections 1 & 3)

Formalizes the Generalized Multiphase Problem (`prob:gmp`, `main.tex:243-250, 512-519`), the
zero-mean normalized matrix `Ψᵢ` (`main.tex:257-269, 543-550`), one-way discrepancy
`odisc_μ(Ψᵢ)` / `odisc_C(Ψᵢ)` (`main.tex:272-281`), one-way communication advantage `adv`
(`main.tex:360-362`), static data structures with pre-initialized memory and cache
(`main.tex:374-380`), dynamic chronogram cell-probe data structures on
`Cslib.CellProbe.IndexedScheme`, and the hardness definition `def:hard` (`main.tex:289-295`).

## Main definitions

* `Papers.arxiv_2510_17717.boolSign`, `Papers.arxiv_2510_17717.normalizedRow`: zero-mean
  normalization `Ψᵢ` of a Boolean function under an input distribution.
* `Papers.arxiv_2510_17717.oneWayDiscDist`, `Papers.arxiv_2510_17717.oneWayProtocolAdv`,
  `Papers.arxiv_2510_17717.oneWayDiscBound`: one-way discrepancy and one-way advantage.
* `Papers.arxiv_2510_17717.StaticCacheDS`: static cell-probe data structure with pre-initialized
  memory and cache on `Cslib.CellProbe.Mem` / `Cslib.CellProbe.ProbeTree`.
* `Papers.arxiv_2510_17717.DynamicChronogramDS`: dynamic cell-probe data structure for the
  Generalized Multiphase Problem built on `Cslib.CellProbe.IndexedScheme`.
* `Papers.arxiv_2510_17717.IsHardAtEpoch`: quantitative epoch hardness predicate (`def:hard`).
-/

public section

namespace Papers.arxiv_2510_17717

open Cslib.CellProbe Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Normalization `Ψᵢ` and Balance Equivalence (`main.tex:257-269, 543-550`) -/

/-- Sign representation of a Boolean outcome: `true ↦ +1`, `false ↦ -1`. -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> simp

theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> simp

theorem boolSign_eq_ite (b : Bool) : boolSign b = if b then 1 else -1 := rfl

/-- Probability that `f q t = true` under `μT`. -/
@[expose] noncomputable def posProb {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) : ℝ :=
  ∑ t, (μT t).toReal * (if f q t then (1 : ℝ) else 0)

theorem posProb_eq_sum {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    posProb f μT q = ∑ t, (μT t).toReal * (if f q t then (1 : ℝ) else 0) := rfl

/-- Expected sign `E_{t ~ μT}[f(q, t)] ∈ [-1, 1]`. -/
@[expose] noncomputable def meanSign {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) : ℝ :=
  ∑ t, (μT t).toReal * boolSign (f q t)

theorem meanSign_eq_sum {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    meanSign f μT q = ∑ t, (μT t).toReal * boolSign (f q t) := rfl

theorem posProb_nonneg {Q T : Type*} [Fintype T] (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    0 ≤ posProb f μT q :=
  Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem posProb_le_one {Q T : Type*} [Fintype T] (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    posProb f μT q ≤ 1 := by
  calc posProb f μT q
      ≤ ∑ t, (μT t).toReal * 1 :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
          (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_toReal]

theorem meanSign_eq_two_mul_posProb_sub_one {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    meanSign f μT q = 2 * posProb f μT q - 1 := by
  have h1 : ∀ t : T, (μT t).toReal * boolSign (f q t) =
      2 * ((μT t).toReal * (if f q t then (1 : ℝ) else 0)) - (μT t).toReal := by
    intro t; cases f q t <;> simp [boolSign]; ring
  simp only [meanSign, posProb, h1, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal]

/-- Zero-mean normalization `Ψᵢ(q, t)` of a Boolean function `f(q, t)` under `μT`
(`main.tex:259-263, 545-550`):
when `p = Pr[f(q, T) = +1] ≥ 1/2`, maps `+1 ↦ 1/p - 1` and `-1 ↦ -1`;
when `p < 1/2`, maps `+1 ↦ +1` and `-1 ↦ -p/(1 - p)`;
when `p ∈ {0, 1}`, takes value `0`. -/
@[expose] noncomputable def normalizedRow {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) (t : T) : ℝ :=
  let p := posProb f μT q
  if p = 0 ∨ p = 1 then 0
  else if (1 : ℝ) / 2 ≤ p then
    if f q t then 1 / p - 1 else -1
  else
    if f q t then 1 else -(p / (1 - p))

theorem normalizedRow_eq_ite {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) (t : T) :
    normalizedRow f μT q t =
      let p := posProb f μT q
      if p = 0 ∨ p = 1 then 0
      else if (1 : ℝ) / 2 ≤ p then
        if f q t then 1 / p - 1 else -1
      else
        if f q t then 1 else -(p / (1 - p)) := rfl

theorem abs_normalizedRow_le_one {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) (t : T) :
    |normalizedRow f μT q t| ≤ 1 := by
  dsimp only [normalizedRow]
  set p := posProb f μT q
  have hp0 : 0 ≤ p := posProb_nonneg f μT q
  have hp1 : p ≤ 1 := posProb_le_one f μT q
  split_ifs with h01 hhalf hft hft
  · norm_num
  · have hp_pos : 0 < p := by linarith
    have hnn : 0 ≤ 1 / p - 1 := by
      rw [sub_nonneg, one_le_div hp_pos]; exact hp1
    have hle : 1 / p - 1 ≤ 1 := by
      have : 1 / p ≤ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
      linarith
    rw [abs_of_nonneg hnn]; exact hle
  · norm_num
  · norm_num
  · have h1p : 0 < 1 - p := by linarith
    have hnn : 0 ≤ p / (1 - p) := div_nonneg hp0 h1p.le
    have hle : p / (1 - p) ≤ 1 := (div_le_one h1p).mpr (by linarith)
    rw [abs_neg, abs_of_nonneg hnn]; exact hle

theorem expect_normalizedRow_eq_zero {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) :
    ∑ t, (μT t).toReal * normalizedRow f μT q t = 0 := by
  dsimp only [normalizedRow]
  set p := posProb f μT q
  have hneg : ∑ t, (μT t).toReal * (if f q t then (0 : ℝ) else 1) = 1 - p := by
    have hsum : (∑ t, (μT t).toReal * (if f q t then (1 : ℝ) else 0)) +
        (∑ t, (μT t).toReal * (if f q t then (0 : ℝ) else 1)) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ t, (μT t).toReal * (if f q t then (1 : ℝ) else 0) +
          (μT t).toReal * (if f q t then (0 : ℝ) else 1) = (μT t).toReal := by
        intro t; cases f q t <;> simp
      simp_rw [hpt, sum_toReal]
    dsimp only [p, posProb] at hsum ⊢
    linarith
  split_ifs with h01 hhalf
  · simp
  · have hp_pos : 0 < p := by linarith
    have hsplit : ∀ t, (μT t).toReal * (if f q t then 1 / p - 1 else -1) =
        (1 / p - 1) * ((μT t).toReal * (if f q t then (1 : ℝ) else 0)) -
          (μT t).toReal * (if f q t then (0 : ℝ) else 1) := by
      intro t; cases f q t <;> simp; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hneg]
    change (1 / p - 1) * p - (1 - p) = 0
    field_simp
    ring
  · have h1p : 0 < 1 - p := by linarith
    have hsplit : ∀ t, (μT t).toReal * (if f q t then (1 : ℝ) else -(p / (1 - p))) =
        (μT t).toReal * (if f q t then (1 : ℝ) else 0) -
          (p / (1 - p)) * ((μT t).toReal * (if f q t then (0 : ℝ) else 1)) := by
      intro t; cases f q t <;> simp; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hneg]
    change p - p / (1 - p) * (1 - p) = 0
    field_simp
    ring

theorem boolSign_mul_normalizedRow_eq_abs {Q T : Type*} [Fintype T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) (t : T) :
    boolSign (f q t) * normalizedRow f μT q t = |normalizedRow f μT q t| := by
  dsimp only [normalizedRow]
  set p := posProb f μT q
  have hp0 : 0 ≤ p := posProb_nonneg f μT q
  have hp1 : p ≤ 1 := posProb_le_one f μT q
  split_ifs with h01 hhalf hft hft
  · simp
  · have hp_pos : 0 < p := by linarith
    have hnn : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, one_le_div hp_pos]; exact hp1
    rw [hft, boolSign_true, one_mul, abs_of_nonneg hnn]
  · simp [hft, boolSign]
  · simp [hft, boolSign]
  · have h1p : 0 < 1 - p := by linarith
    have hnn : 0 ≤ p / (1 - p) := div_nonneg hp0 h1p.le
    rw [Bool.eq_false_iff.mpr hft, boolSign_false, neg_one_mul, neg_neg, abs_neg,
      abs_of_nonneg hnn]

/-- Exact equivalence between balancedness `|E_{T}[f(q, T)]| ≤ (1 - β) / (1 + β)` and the
normalized weight lower bound `|Ψ(q, t)| ≥ β` (`main.tex:267-269, 613-615`). -/
theorem abs_meanSign_le_iff_abs_normalizedRow_ge {Q T : Type*} [Fintype T] [Nonempty T]
    (f : Q → T → Bool) (μT : PMF T) (q : Q) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    |meanSign f μT q| ≤ (1 - β) / (1 + β) ↔ ∀ t : T, β ≤ |normalizedRow f μT q t| := by
  rw [meanSign_eq_two_mul_posProb_sub_one]
  set p := posProb f μT q
  have hp0 : 0 ≤ p := posProb_nonneg f μT q
  have hp1 : p ≤ 1 := posProb_le_one f μT q
  have h1β : 0 < 1 + β := by linarith
  have hfrac_lt_one : (1 - β) / (1 + β) < 1 := by
    rw [div_lt_one h1β]; linarith
  constructor
  · intro hbal t
    have hp_ne0 : p ≠ 0 := by
      intro hpz
      rw [hpz, mul_zero, zero_sub, abs_neg, abs_one] at hbal
      linarith
    have hp_ne1 : p ≠ 1 := by
      intro hpo
      rw [hpo, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, abs_one] at hbal
      linarith
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 hp_ne0.symm
    have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp_ne1]
    dsimp only [normalizedRow]
    rw [ite_eq_right (not_or.mpr ⟨hp_ne0, hp_ne1⟩)]
    split_ifs with hhalf hft hft
    · have hle : 2 * p - 1 ≤ (1 - β) / (1 + β) := (abs_le.mp hbal).2
      have hmul : (2 * p - 1) * (1 + β) ≤ 1 - β := (le_div_iff₀ h1β).mp hle
      have hnn : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, one_le_div hp_pos]; exact hp1
      rw [abs_of_nonneg hnn]
      have : β * p ≤ 1 - p := by nlinarith
      have hdiv : β ≤ (1 - p) / p := (le_div_iff₀ hp_pos).mpr this
      have heq : (1 - p) / p = 1 / p - 1 := by field_simp
      linarith
    · rw [abs_neg, abs_one]; exact hβ1
    · rw [abs_one]; exact hβ1
    · have hge : -((1 - β) / (1 + β)) ≤ 2 * p - 1 := (abs_le.mp hbal).1
      have hle' : 1 - 2 * p ≤ (1 - β) / (1 + β) := by linarith
      have hmul : (1 - 2 * p) * (1 + β) ≤ 1 - β := (le_div_iff₀ h1β).mp hle'
      have hnn : 0 ≤ p / (1 - p) := div_nonneg hp0 h1p_pos.le
      rw [abs_neg, abs_of_nonneg hnn]
      rw [le_div_iff₀ h1p_pos]
      nlinarith
  · intro hall
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have ht₀ := hall t₀
    have hne01 : ¬(p = 0 ∨ p = 1) := by
      intro h01
      have hzero : normalizedRow f μT q t₀ = 0 := by
        dsimp only [normalizedRow]; rw [ite_eq_left h01]
      rw [hzero, abs_zero] at ht₀
      linarith
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm (not_or.mp hne01).1)
    have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 (not_or.mp hne01).2]
    have htrue_exists : ∃ t, f q t = true := by
      by_contra hno
      push Not at hno
      have hpz : p = 0 := by
        dsimp only [p, posProb]
        exact Finset.sum_eq_zero fun t _ => by simp [hno t]
      exact (not_or.mp hne01).1 hpz
    have hfalse_exists : ∃ t, f q t = false := by
      by_contra hno
      push Not at hno
      have hpo : p = 1 := by
        dsimp only [p, posProb]
        have h1 : ∀ t, f q t = true := fun t => by cases h : f q t <;> simp_all
        simp [h1, sum_toReal]
      exact (not_or.mp hne01).2 hpo
    by_cases hhalf : (1 : ℝ) / 2 ≤ p
    · obtain ⟨t₁, ht₁⟩ := htrue_exists
      have h1 := hall t₁
      dsimp only [normalizedRow] at h1
      rw [ite_eq_right hne01, ite_eq_left hhalf, ite_eq_left ht₁] at h1
      have hnn : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, one_le_div hp_pos]; exact hp1
      rw [abs_of_nonneg hnn] at h1
      have hmul : β * p ≤ 1 - p := by
        have : (1 / p - 1) * p = 1 - p := by field_simp
        nlinarith
      rw [abs_of_nonneg (by linarith), le_div_iff₀ h1β]
      nlinarith
    · obtain ⟨t₁, ht₁⟩ := hfalse_exists
      have h1 := hall t₁
      dsimp only [normalizedRow] at h1
      rw [ite_eq_right hne01, ite_eq_right hhalf, ite_eq_right (by simp [ht₁])] at h1
      have hnn : 0 ≤ p / (1 - p) := div_nonneg hp0 h1p_pos.le
      rw [abs_neg, abs_of_nonneg hnn, le_div_iff₀ h1p_pos] at h1
      rw [abs_of_nonpos (by linarith), le_div_iff₀ h1β]
      nlinarith

/-! ### One-Way Discrepancy and One-Way Advantage (`main.tex:272-281, 360-362`) -/

/-- One-way discrepancy `odisc_μ(Ψ) = E_{q ~ μQ}[|∑_t μ(t) Ψ(q, t)|]` (`main.tex:272-276`). -/
@[expose] noncomputable def oneWayDiscDist {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μ : PMF T) : ℝ :=
  ∑ q, (μQ q).toReal * |∑ t, (μ t).toReal * Ψ q t|

theorem oneWayDiscDist_eq_sum {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μ : PMF T) :
    oneWayDiscDist Ψ μQ μ = ∑ q, (μQ q).toReal * |∑ t, (μ t).toReal * Ψ q t| := rfl

/-- Expected one-way advantage (or discrepancy) of a deterministic message `M : T → Msg`
(`main.tex:279, 361`): `E_{m ~ M(T)}[odisc_{T | M = m}(Ψ)]`. -/
@[expose] noncomputable def oneWayProtocolAdv {Q T Msg : Type*}
    [Fintype Q] [Fintype T] [Fintype Msg]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg) : ℝ :=
  ∑ m : Msg, ((μT.map M) m).toReal *
    oneWayDiscDist Ψ μQ (conditionalSnd (μT.map fun t => (M t, t)) m)

theorem oneWayProtocolAdv_eq_sum_disc {Q T Msg : Type*}
    [Fintype Q] [Fintype T] [Fintype Msg]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg) :
    oneWayProtocolAdv Ψ μQ μT M =
      ∑ m : Msg, ((μT.map M) m).toReal *
        oneWayDiscDist Ψ μQ (conditionalSnd (μT.map fun t => (M t, t)) m) := rfl

/-- Maximum one-way discrepancy (advantage) achievable by a `C`-bit deterministic message
`M : T → Fin (2 ^ C)` (`main.tex:279, 361`). -/
@[expose] noncomputable def oneWayDiscBound {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (C : ℕ) : ℝ :=
  ⨆ M : T → Fin (2 ^ C), oneWayProtocolAdv Ψ μQ μT M

theorem oneWayDiscBound_eq_iSup {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (C : ℕ) :
    oneWayDiscBound Ψ μQ μT C =
      ⨆ M : T → Fin (2 ^ C), oneWayProtocolAdv Ψ μQ μT M := rfl

theorem oneWayDiscDist_nonneg {Q T : Type*} [Fintype Q] [Fintype T]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μ : PMF T) :
    0 ≤ oneWayDiscDist Ψ μQ μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

theorem oneWayProtocolAdv_nonneg {Q T Msg : Type*} [Fintype Q] [Fintype T] [Fintype Msg]
    (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg) :
    0 ≤ oneWayProtocolAdv Ψ μQ μT M :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (oneWayDiscDist_nonneg _ _ _)

/-- Division-free formula for `oneWayProtocolAdv`:
`∑ m, ∑ q, μQ(q) * |∑_{t : M t = m} μT(t) * Ψ(q, t)|`. -/
theorem oneWayProtocolAdv_eq_sum {Q T Msg : Type*} [Fintype Q] [Fintype T] [Fintype Msg]
    [DecidableEq Msg] (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg) :
    oneWayProtocolAdv Ψ μQ μT M =
      ∑ m : Msg, ∑ q : Q, (μQ q).toReal *
        |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t| := by
  rw [oneWayProtocolAdv]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [oneWayDiscDist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hm : (μT.map M) m = 0
  · simp only [hm, ENNReal.toReal_zero, zero_mul]
    have hzero : ∀ t : T, (if M t = m then (μT t).toReal else 0) = 0 := by
      intro t
      split_ifs with hMt
      · have hle : μT t ≤ (μT.map M) m := hMt ▸ le_map_apply μT M t
        have htz : μT t = 0 := le_antisymm (hm ▸ hle) bot_le
        simp [htz]
      · rfl
    simp [hzero]
  · have hm_pos : 0 < ((μT.map M) m).toReal := ENNReal.toReal_pos hm (PMF.apply_ne_top _ _)
    rw [mul_left_comm]
    congr 1
    rw [← abs_of_pos hm_pos, ← abs_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [conditionalSnd_map_prodMk_apply μT M hm t, ENNReal.toReal_div]
    split_ifs with hMt
    · exact mul_div_cancel₀ _ hm_pos.ne'
    · simp

/-- Re-indexing a message space into `Fin (2 ^ C)` via an injection preserves
`oneWayProtocolAdv`. -/
theorem oneWayProtocolAdv_le_oneWayDiscBound {Q T Msg : Type*} [Fintype Q] [Fintype T]
    [Fintype Msg] (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg) {C : ℕ}
    (hcard : Fintype.card Msg ≤ 2 ^ C) :
    oneWayProtocolAdv Ψ μQ μT M ≤ oneWayDiscBound Ψ μQ μT C := by
  classical
  let e : Msg ↪ Fin (2 ^ C) :=
    (Fintype.equivFin Msg).toEmbedding.trans (Fin.castLEEmb hcard)
  have heq : oneWayProtocolAdv Ψ μQ μT (e ∘ M) = oneWayProtocolAdv Ψ μQ μT M := by
    rw [oneWayProtocolAdv_eq_sum, oneWayProtocolAdv_eq_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image (fun a _ b _ h => e.injective h)]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ => ?_
      congr 2
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [e.injective.eq_iff]
    · intro y _ hy
      refine Finset.sum_eq_zero fun q _ => ?_
      have hno : ∀ t : T, e (M t) ≠ y := fun t h =>
        hy (Finset.mem_image.mpr ⟨M t, Finset.mem_univ _, h⟩)
      simp [hno]
  rw [← heq, oneWayDiscBound]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) (e ∘ M)

/-- Test-function duality lower bound for `oneWayProtocolAdv`: if `V(q, m)` has `|V(q, m)| ≤ B`,
then `|E_{q, t}[V(q, M t) * Ψ(q, t)]| ≤ B * oneWayProtocolAdv Ψ μQ μT M`. -/
theorem abs_expect_mul_le_oneWayProtocolAdv {Q T Msg : Type*} [Fintype Q] [Fintype T]
    [Fintype Msg] (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (M : T → Msg)
    (V : Q → Msg → ℝ) {B : ℝ} (hV : ∀ q m, |V q m| ≤ B) :
    |∑ q : Q, ∑ t : T, (μQ q).toReal * (μT t).toReal * V q (M t) * Ψ q t| ≤
      B * oneWayProtocolAdv Ψ μQ μT M := by
  classical
  rw [oneWayProtocolAdv_eq_sum, Finset.mul_sum]
  have hrewrite :
      ∑ q : Q, ∑ t : T, (μQ q).toReal * (μT t).toReal * V q (M t) * Ψ q t =
        ∑ m : Msg, ∑ q : Q, (μQ q).toReal * V q m *
          (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (M t)]
    · simp; ring
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrewrite]
  calc |∑ m : Msg, ∑ q : Q, (μQ q).toReal * V q m *
          (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t)|
      ≤ ∑ m : Msg, |∑ q : Q, (μQ q).toReal * V q m *
          (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Msg, ∑ q : Q, |(μQ q).toReal * V q m *
          (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t)| :=
        Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Msg, B * ∑ q : Q, (μQ q).toReal *
          |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t| := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        calc (μQ q).toReal * |V q m| *
              |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t|
            ≤ (μQ q).toReal * B *
              |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hV q m) ENNReal.toReal_nonneg) (abs_nonneg _)
          _ = B * ((μQ q).toReal *
              |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t|) := by ring

/-- Convexity of one-way advantage under randomized messages: a randomized channel
`K : T → PMF Msg` achieves at most `oneWayDiscBound Ψ μQ μT C` when `|Msg| ≤ 2 ^ C`. -/
theorem oneWayRandAdv_le_oneWayDiscBound {Q T Msg : Type*} [Fintype Q] [Fintype T]
    [Fintype Msg] (Ψ : Q → T → ℝ) (μQ : PMF Q) (μT : PMF T) (K : T → PMF Msg) {C : ℕ}
    (hcard : Fintype.card Msg ≤ 2 ^ C) :
    (∑ m : Msg, ((μT.bind K) m).toReal *
        oneWayDiscDist Ψ μQ (conditionalSnd (μT.bind fun t => (K t).map (·, t)) m)) ≤
      oneWayDiscBound Ψ μQ μT C := by
  classical
  -- A randomized channel `K : T → PMF Msg` is a mixture of deterministic maps `M : T → Msg`
  -- drawn from the product distribution `pi K`.
  have hmix : ∑ m : Msg, ((μT.bind K) m).toReal *
        oneWayDiscDist Ψ μQ (conditionalSnd (μT.bind fun t => (K t).map (·, t)) m) ≤
      ∑ M : T → Msg, ((pi K) M).toReal * oneWayProtocolAdv Ψ μQ μT M := by
    simp_rw [oneWayProtocolAdv_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [oneWayDiscDist, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun q _ => ?_
    have hlhs : ((μT.bind K) m).toReal *
        |∑ t : T, (conditionalSnd (μT.bind fun t => (K t).map (·, t)) m t).toReal * Ψ q t| =
        |∑ t : T, (μT t).toReal * (K t m).toReal * Ψ q t| := by
      have hfst : (μT.bind fun t => (K t).map (·, t)).map Prod.fst = μT.bind K := by
        rw [PMF.map_bind]
        congr 1
        funext t
        rw [PMF.map_comp]
        exact PMF.map_id (K t)
      by_cases hm : (μT.bind K) m = 0
      · simp only [hm, ENNReal.toReal_zero, zero_mul]
        symm
        rw [abs_eq_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        have h0 : μT t * K t m = 0 := by
          have hle : μT t * K t m ≤ ∑' t', μT t' * K t' m := by
            rw [tsum_fintype]
            exact Finset.single_le_sum (f := fun t' => μT t' * K t' m)
              (fun _ _ => zero_le) (Finset.mem_univ t)
          rw [← PMF.bind_apply] at hle
          exact le_antisymm (hm ▸ hle) bot_le
        have htr : (μT t).toReal * (K t m).toReal = 0 := by
          rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero]
        rw [htr, zero_mul]
      · have hm_pos : 0 < ((μT.bind K) m).toReal := ENNReal.toReal_pos hm (PMF.apply_ne_top _ _)
        rw [← abs_of_pos hm_pos, ← abs_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_assoc]
        congr 1
        have hjoint : (μT.bind fun t' => (K t').map (·, t')) (m, t) = μT t * K t m := by
          rw [PMF.bind_apply, tsum_eq_single t]
          · simp [PMF.map_apply]
          · intro t' ht'
            rw [PMF.map_apply]
            simp [Ne.symm ht']
        rw [← ENNReal.toReal_mul, ← hfst, marginal_mul_conditionalSnd _ m t, hjoint,
          ENNReal.toReal_mul]
    rw [mul_left_comm, hlhs]
    have hinner : ∑ t : T, (μT t).toReal * (K t m).toReal * Ψ q t =
        ∑ M : T → Msg, ((pi K) M).toReal *
          (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmarg : (∑ M : T → Msg, ((pi K) M).toReal *
          (if M t = m then (μT t).toReal else 0)) = (μT t).toReal * (K t m).toReal := by
        have h1 := map_apply_toReal (pi K) (fun M : T → Msg => M t) m
        rw [pi_map_eval K t] at h1
        rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases hMt : M t = m
        · simp [hMt, mul_comm]
        · have hne : m ≠ M t := Ne.symm hMt
          simp [hMt, hne]
      calc (μT t).toReal * (K t m).toReal * Ψ q t
          = (∑ M : T → Msg, ((pi K) M).toReal *
              (if M t = m then (μT t).toReal else 0)) * Ψ q t := by rw [hmarg]
        _ = ∑ M : T → Msg, ((pi K) M).toReal *
              ((if M t = m then (μT t).toReal else 0) * Ψ q t) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun M _ => by ring
    rw [hinner]
    calc (μQ q).toReal *
          |∑ M : T → Msg, ((pi K) M).toReal *
            (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t)|
        ≤ (μQ q).toReal *
          ∑ M : T → Msg, |((pi K) M).toReal *
            (∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ENNReal.toReal_nonneg
      _ = ∑ M : T → Msg, ((pi K) M).toReal * ((μQ q).toReal *
            |∑ t : T, (if M t = m then (μT t).toReal else 0) * Ψ q t|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]; ring
  calc _ ≤ ∑ M : T → Msg, ((pi K) M).toReal * oneWayProtocolAdv Ψ μQ μT M := hmix
    _ ≤ ∑ M : T → Msg, ((pi K) M).toReal * oneWayDiscBound Ψ μQ μT C :=
        Finset.sum_le_sum fun M _ =>
          mul_le_mul_of_nonneg_left (oneWayProtocolAdv_le_oneWayDiscBound Ψ μQ μT M hcard)
            ENNReal.toReal_nonneg
    _ = oneWayDiscBound Ψ μQ μT C := by rw [← Finset.sum_mul, sum_toReal, one_mul]

/-! ### Static Data Structure with Pre-Initialized Memory and Cache (`main.tex:374-380`) -/

/-- A static cell-probe data structure with pre-initialized memory and a cache
(`main.tex:345, 374-380`), built directly on `Cslib.CellProbe.Mem` and
`Cslib.CellProbe.ProbeTree`. -/
structure StaticCacheDS (Q T : Type) (cells w : ℕ) where
  /-- Pre-initialized memory state (independent of the update input `T`). -/
  preMem : Mem cells w
  /-- Set of cells updated during the target epoch on input `t`. -/
  updatedCells : T → Finset (Fin cells)
  /-- Set of cache cells updated in subsequent epochs on input `t`. -/
  cacheCells : T → Finset (Fin cells)
  /-- Final memory state after all updates on input `t`. -/
  finalMem : T → Mem cells w
  /-- Final memory agrees with pre-initialized memory outside updated and cache cells. -/
  agree_outside : ∀ t c, c ∉ updatedCells t → c ∉ cacheCells t → finalMem t c = preMem c
  /-- Deterministic query probe tree for each query `q`. -/
  query : Q → ProbeTree cells w Bool

namespace StaticCacheDS

variable {Q T : Type} {cells w : ℕ}

/-- Exact correctness of `D` for a Boolean problem `f : Q → T → Bool`. -/
@[expose] def Solves (D : StaticCacheDS Q T cells w) (f : Q → T → Bool) : Prop :=
  ∀ q t, (D.query q).eval (D.finalMem t) = f q t

/-- Expected total query probes under `(μQ, μT)`. -/
@[expose] noncomputable def expectedTotalProbes [Fintype Q] [Fintype T]
    (D : StaticCacheDS Q T cells w) (μQ : PMF Q) (μT : PMF T) : ℝ :=
  ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * ((D.query q).probes (D.finalMem t) : ℝ)

theorem expectedTotalProbes_eq_sum [Fintype Q] [Fintype T]
    (D : StaticCacheDS Q T cells w) (μQ : PMF Q) (μT : PMF T) :
    D.expectedTotalProbes μQ μT =
      ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * ((D.query q).probes (D.finalMem t) : ℝ) := rfl

/-- Number of cells updated during the target epoch probed by query `q` on input `t`. -/
@[expose] def updatedProbes (D : StaticCacheDS Q T cells w) (q : Q) (t : T) : ℕ :=
  ((D.query q).probedCells (D.finalMem t) ∩ D.updatedCells t).card

theorem updatedProbes_eq_card (D : StaticCacheDS Q T cells w) (q : Q) (t : T) :
    D.updatedProbes q t = ((D.query q).probedCells (D.finalMem t) ∩ D.updatedCells t).card := rfl

/-- Expected probes into updated cells under `(μQ, μT)`. -/
@[expose] noncomputable def expectedUpdatedProbes [Fintype Q] [Fintype T]
    (D : StaticCacheDS Q T cells w) (μQ : PMF Q) (μT : PMF T) : ℝ :=
  ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (D.updatedProbes q t : ℝ)

theorem expectedUpdatedProbes_eq_sum [Fintype Q] [Fintype T]
    (D : StaticCacheDS Q T cells w) (μQ : PMF Q) (μT : PMF T) :
    D.expectedUpdatedProbes μQ μT =
      ∑ q, ∑ t, (μQ q).toReal * (μT t).toReal * (D.updatedProbes q t : ℝ) := rfl

end StaticCacheDS

/-! ### Generalized Multiphase Problem & Dynamic Chronogram Cell-Probe Model -/

/-- Epoch-decomposed input: `ℓ` epochs, where epoch `i` consists of `epochSize i` blocks of `k`
bits each (`main.tex:245, 532`). -/
abbrev EpochInput {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ) : Type :=
  ∀ i : Fin ℓ, Fin (epochSize i) → (Fin k → Bool)

/-- Coordinates of an `EpochInput` outside epoch `i`. -/
abbrev OtherEpochs {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ) (i : Fin ℓ) : Type :=
  ∀ j : {j : Fin ℓ // j ≠ i}, Fin (epochSize j.1) → (Fin k → Bool)

/-- Reassemble a full `EpochInput` from epoch `i` and all other epochs `-i`. -/
@[expose] def mergeEpoch {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} (i : Fin ℓ)
    (xi : Fin (epochSize i) → (Fin k → Bool))
    (xOther : OtherEpochs epochSize k i) : EpochInput epochSize k :=
  fun j => if h : j = i then h ▸ xi else xOther ⟨j, h⟩

/-- Restrict an `EpochInput` to all epochs other than `i`. -/
@[expose] def dropEpoch {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} (i : Fin ℓ)
    (x : EpochInput epochSize k) : OtherEpochs epochSize k i :=
  fun j => x j.1

theorem mergeEpoch_self {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} (i : Fin ℓ)
    (xi : Fin (epochSize i) → (Fin k → Bool))
    (xOther : OtherEpochs epochSize k i) :
    mergeEpoch i xi xOther i = xi := by
  simp [mergeEpoch]

theorem mergeEpoch_ne {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} {i j : Fin ℓ} (h : j ≠ i)
    (xi : Fin (epochSize i) → (Fin k → Bool))
    (xOther : OtherEpochs epochSize k i) :
    mergeEpoch i xi xOther j = xOther ⟨j, h⟩ := by
  simp [mergeEpoch, h]

theorem mergeEpoch_dropEpoch {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ} (i : Fin ℓ)
    (x : EpochInput epochSize k) :
    mergeEpoch i (x i) (dropEpoch i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [mergeEpoch]
  · simp [mergeEpoch, dropEpoch, h]

/-- Update operation type for the Generalized Multiphase Problem: a block index and its `k`-bit
value. -/
abbrev BlockUpdate (k : ℕ) : Type := ℕ × (Fin k → Bool)

/-- Sequence of update operations executed in segment `s < ℓ`, processing epochs in reverse order
`ℓ - 1, ℓ - 2, ..., 0` (`main.tex:532`). -/
@[expose] def epochSeg {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ)
    (T : EpochInput epochSize k) (s : ℕ) : List (BlockUpdate k) :=
  if h : s < ℓ then
    let i : Fin ℓ := ⟨ℓ - 1 - s, by omega⟩
    (List.finRange (epochSize i)).map fun idx => (idx.1, T i idx)
  else []

theorem epochSeg_length {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ)
    (T : EpochInput epochSize k) {s : ℕ} (hs : s < ℓ) :
    (epochSeg epochSize k T s).length = epochSize ⟨ℓ - 1 - s, by omega⟩ := by
  simp [epochSeg, hs]

theorem epochSeg_of_lt {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ)
    (T : EpochInput epochSize k) {s : ℕ} (hs : s < ℓ) :
    epochSeg epochSize k T s =
      (List.finRange (epochSize ⟨ℓ - 1 - s, by omega⟩)).map fun idx =>
        (idx.1, T ⟨ℓ - 1 - s, by omega⟩ idx) :=
  dite_eq_left hs

theorem epochSeg_of_ge {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k : ℕ)
    (T : EpochInput epochSize k) {s : ℕ} (hs : ℓ ≤ s) :
    epochSeg epochSize k T s = [] :=
  dite_eq_right (not_lt.mpr hs)

/-- A dynamic cell-probe data structure for the Generalized Multiphase Problem (`prob:gmp`,
`main.tex:243-250, 512-519`) built on `Cslib.CellProbe.IndexedScheme`. For each publicly known
query table `Svec : Fin m → EpochInput epochSize k`, it specifies a step-indexed cell-probe update
scheme with per-update depth at most `t_u` and query probe trees answering `f (Svec q) T`. -/
structure DynamicGMPDS (m : ℕ) {ℓ : ℕ} (epochSize : Fin ℓ → ℕ) (k cells w : ℕ) where
  /-- Initial memory before any updates, parameterized by the public table `Svec`. -/
  initMem : (Fin m → EpochInput epochSize k) → Mem cells w
  /-- Step-indexed cell-probe update scheme, parameterized by `Svec`. -/
  scheme : (Fin m → EpochInput epochSize k) →
    IndexedScheme (BlockUpdate k) (fun _ => PUnit) cells w
  /-- Query probe tree for query `q` given public table `Svec`. -/
  query : (Fin m → EpochInput epochSize k) → Fin m → ProbeTree cells w Bool

namespace DynamicGMPDS

variable {m ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k cells w : ℕ}

/-- Final memory after executing all `ℓ` epochs of `T` in reverse order. -/
@[expose] def finalMem (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) : Mem cells w :=
  (D.scheme Svec).segMem (epochSeg epochSize k T) 0 (D.initMem Svec) ℓ

theorem finalMem_eq (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) :
    D.finalMem Svec T = (D.scheme Svec).segMem (epochSeg epochSize k T) 0 (D.initMem Svec) ℓ :=
  rfl

/-- Correctness of `D` for `f : EpochInput → EpochInput → Bool`. -/
@[expose] def Solves (D : DynamicGMPDS m epochSize k cells w)
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool) : Prop :=
  ∀ Svec T q, (D.query Svec q).eval (D.finalMem Svec T) = f (Svec q) T

/-- Worst-case update time bound `t_u`: every block update makes at most `t_u` probes. -/
@[expose] def HasUpdateTime (D : DynamicGMPDS m epochSize k cells w) (tu : ℕ) : Prop :=
  ∀ Svec step op, ((D.scheme Svec).step step op).depth ≤ tu

/-- Segment index corresponding to epoch `i : Fin ℓ` under reverse processing (`ℓ - 1 - i`). -/
@[expose] def segOfEpoch (i : Fin ℓ) : ℕ := ℓ - 1 - i.1

theorem segOfEpoch_lt (i : Fin ℓ) : segOfEpoch i < ℓ := by
  dsimp only [segOfEpoch]; omega

/-- Cells last touched during epoch `i`. -/
@[expose] def epochLastCells (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) (i : Fin ℓ) :
    Finset (Fin cells) :=
  (D.scheme Svec).lastCells (epochSeg epochSize k T) 0 (D.initMem Svec) ℓ (segOfEpoch i)

/-- Cells touched during epochs strictly after epoch `i` (i.e., smaller epoch indices `i' < i`). -/
@[expose] def epochCacheCells (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) (i : Fin ℓ) :
    Finset (Fin cells) :=
  (D.scheme Svec).laterCells (epochSeg epochSize k T) 0 (D.initMem Svec) ℓ (segOfEpoch i)

/-- Total query probes `τ_tot` for query `q` on `(Svec, T)`. -/
@[expose] def totalProbes (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) (q : Fin m) : ℕ :=
  (D.query Svec q).probes (D.finalMem Svec T)

theorem totalProbes_eq (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) (q : Fin m) :
    D.totalProbes Svec T q = (D.query Svec q).probes (D.finalMem Svec T) := rfl

/-- Number of cells last updated in epoch `i` probed by query `q` (`τ_q`). -/
@[expose] def epochProbes (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k)
    (i : Fin ℓ) (q : Fin m) : ℕ :=
  ((D.query Svec q).probedCells (D.finalMem Svec T) ∩ D.epochLastCells Svec T i).card

theorem epochProbes_eq (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k)
    (i : Fin ℓ) (q : Fin m) :
    D.epochProbes Svec T i q =
      ((D.query Svec q).probedCells (D.finalMem Svec T) ∩ D.epochLastCells Svec T i).card := rfl

/-- Pairwise disjointness of `epochLastCells` implies that the sum of `epochProbes` over all
epochs is at most `totalProbes`. -/
theorem sum_epochProbes_le_totalProbes (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (T : EpochInput epochSize k) (q : Fin m) :
    ∑ i : Fin ℓ, D.epochProbes Svec T i q ≤ D.totalProbes Svec T q := by
  let P := (D.query Svec q).probedCells (D.finalMem Svec T)
  have hdisj : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint
      (fun i => P ∩ D.epochLastCells Svec T i) := by
    intro i _ j _ hij
    have hi := i.isLt
    have hj := j.isLt
    have hne : segOfEpoch i ≠ segOfEpoch j := by
      dsimp only [segOfEpoch]
      intro heq
      apply hij
      ext
      omega
    exact ((D.scheme Svec).disjoint_lastCells (epochSeg epochSize k T) 0 (D.initMem Svec)
      (segOfEpoch_lt i) (segOfEpoch_lt j) hne).mono Finset.inter_subset_right
      Finset.inter_subset_right
  calc ∑ i : Fin ℓ, D.epochProbes Svec T i q
      = #(Finset.univ.biUnion fun i : Fin ℓ => P ∩ D.epochLastCells Svec T i) :=
        (Finset.card_biUnion fun i hi j hj hij => hdisj hi hj hij).symm
    _ ≤ #P := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_left)
    _ ≤ D.totalProbes Svec T q := (D.query Svec q).card_probedCells_le_probes _

/-- Fixing `(Svec, T_{-i})` and a query subset `Qsub ⊆ Fin m` extracts a genuine
`StaticCacheDS` for epoch `i` from a dynamic chronogram data structure `D`! -/
@[expose] def toStaticCacheDS (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool)) :
    StaticCacheDS {q : Fin m // q ∈ Qsub} (Fin (epochSize i) → (Fin k → Bool)) cells w where
  preMem :=
    (D.scheme Svec).segMem (epochSeg epochSize k (mergeEpoch i defaultTi TOther)) 0
      (D.initMem Svec) (segOfEpoch i)
  updatedCells := fun ti => D.epochLastCells Svec (mergeEpoch i ti TOther) i
  cacheCells := fun ti => D.epochCacheCells Svec (mergeEpoch i ti TOther) i
  finalMem := fun ti => D.finalMem Svec (mergeEpoch i ti TOther)
  agree_outside := fun ti c hnotUpd hnotCac => by
    have hcongr : ∀ s < segOfEpoch i,
        epochSeg epochSize k (mergeEpoch i ti TOther) s =
          epochSeg epochSize k (mergeEpoch i defaultTi TOther) s := by
      intro s hs
      have hsl : s < ℓ := lt_trans hs (segOfEpoch_lt i)
      have hi := i.isLt
      have hne : (⟨ℓ - 1 - s, by omega⟩ : Fin ℓ) ≠ i := by
        intro heq
        have hv : ℓ - 1 - s = i.1 := congrArg Fin.val heq
        dsimp only [segOfEpoch] at hs
        omega
      simp only [epochSeg, hsl, ↓reduceDIte, mergeEpoch_ne hne]
    have hpre_eq :
        (D.scheme Svec).segMem (epochSeg epochSize k (mergeEpoch i ti TOther)) 0
          (D.initMem Svec) (segOfEpoch i) =
        (D.scheme Svec).segMem (epochSeg epochSize k (mergeEpoch i defaultTi TOther)) 0
          (D.initMem Svec) (segOfEpoch i) :=
      (D.scheme Svec).segMem_congr 0 (D.initMem Svec) hcongr
    have hov1 := (D.scheme Svec).overlayMem_eq_of_notMem_lastCells
      (epochSeg epochSize k (mergeEpoch i ti TOther)) 0 (D.initMem Svec)
      (segOfEpoch_lt i) hnotUpd
    have hov2 := (D.scheme Svec).overlayMem_eq_segMem_of_notMem_laterCells
      (epochSeg epochSize k (mergeEpoch i ti TOther)) 0 (D.initMem Svec) hnotCac
    rw [finalMem, ← hov1, hov2, hpre_eq]
  query := fun q => D.query Svec q.1

theorem toStaticCacheDS_query (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool)) (q : {q : Fin m // q ∈ Qsub}) :
    (D.toStaticCacheDS Svec i TOther Qsub defaultTi).query q = D.query Svec q.1 := rfl

theorem toStaticCacheDS_finalMem (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool))
    (ti : Fin (epochSize i) → (Fin k → Bool)) :
    (D.toStaticCacheDS Svec i TOther Qsub defaultTi).finalMem ti =
      D.finalMem Svec (mergeEpoch i ti TOther) := rfl

theorem toStaticCacheDS_updatedCells (D : DynamicGMPDS m epochSize k cells w)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool))
    (ti : Fin (epochSize i) → (Fin k → Bool)) :
    (D.toStaticCacheDS Svec i TOther Qsub defaultTi).updatedCells ti =
      D.epochLastCells Svec (mergeEpoch i ti TOther) i := rfl

/-- Size bound on updated cells of `toStaticCacheDS`: `≤ tu * epochSize i`. -/
theorem card_updatedCells_toStaticCacheDS_le (D : DynamicGMPDS m epochSize k cells w)
    {tu : ℕ} (htu : D.HasUpdateTime tu)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool))
    (ti : Fin (epochSize i) → (Fin k → Bool)) :
    ((D.toStaticCacheDS Svec i TOther Qsub defaultTi).updatedCells ti).card ≤
      tu * epochSize i := by
  dsimp only [toStaticCacheDS, epochLastCells]
  calc #((D.scheme Svec).lastCells _ 0 (D.initMem Svec) ℓ (segOfEpoch i))
      ≤ #((D.scheme Svec).segCells _ 0 (D.initMem Svec) (segOfEpoch i)) :=
        Finset.card_le_card ((D.scheme Svec).lastCells_subset_segCells _ _ _ _ _)
    _ ≤ (D.scheme Svec).probesInterval _ _ _ :=
        (D.scheme Svec).card_probedCellsInterval_le_probesInterval _ _ _
    _ ≤ tu * (epochSeg epochSize k (mergeEpoch i ti TOther) (segOfEpoch i)).length :=
        (D.scheme Svec).probesInterval_le_mul_length _ _ _ (fun step op _ => htu Svec step op)
    _ = tu * epochSize i := by
        rw [epochSeg_length epochSize k _ (segOfEpoch_lt i)]
        have hi := i.isLt
        have hidx : (⟨ℓ - 1 - segOfEpoch i, by
            have := segOfEpoch_lt i; omega⟩ : Fin ℓ) = i := by
          ext; dsimp only [segOfEpoch]; omega
        rw [hidx]

/-- Size bound on cache cells of `toStaticCacheDS`: `≤ tu * ∑ j < i, epochSize j`. -/
theorem card_cacheCells_toStaticCacheDS_le (D : DynamicGMPDS m epochSize k cells w)
    {tu : ℕ} (htu : D.HasUpdateTime tu)
    (Svec : Fin m → EpochInput epochSize k) (i : Fin ℓ)
    (TOther : OtherEpochs epochSize k i) (Qsub : Finset (Fin m))
    (defaultTi : Fin (epochSize i) → (Fin k → Bool))
    (ti : Fin (epochSize i) → (Fin k → Bool)) :
    ((D.toStaticCacheDS Svec i TOther Qsub defaultTi).cacheCells ti).card ≤
      tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j := by
  dsimp only [toStaticCacheDS, epochCacheCells]
  calc #((D.scheme Svec).laterCells _ 0 (D.initMem Svec) ℓ (segOfEpoch i))
      ≤ tu * ∑ s ∈ Finset.Ioo (segOfEpoch i) ℓ,
          (epochSeg epochSize k (mergeEpoch i ti TOther) s).length :=
        (D.scheme Svec).card_laterCells_le _ 0 (D.initMem Svec)
          (fun _ _ step op _ => htu Svec step op)
    _ = tu * ∑ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.1 < i.1), epochSize j := by
        congr 1
        refine Finset.sum_bij (fun s hs => ⟨ℓ - 1 - s, by
            have := (Finset.mem_Ioo.mp hs).2; omega⟩) ?_ ?_ ?_ ?_
        · intro s hs
          have h1 := (Finset.mem_Ioo.mp hs).1
          have h2 := (Finset.mem_Ioo.mp hs).2
          have hi := i.isLt
          dsimp only [segOfEpoch] at h1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro s1 hs1 s2 hs2 heq
          have h1 := (Finset.mem_Ioo.mp hs1).2
          have h2 := (Finset.mem_Ioo.mp hs2).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hi := i.isLt
          refine ⟨ℓ - 1 - j.1, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, ?_⟩
          · dsimp only [segOfEpoch]; omega
          · omega
          · ext; dsimp only; omega
        · intro s hs
          exact epochSeg_length epochSize k _ (Finset.mem_Ioo.mp hs).2

end DynamicGMPDS

/-! ### Quantitative Hardness Predicate (`def:hard`, `main.tex:289-295, 582-588`) -/

/-- For fixed `(sOther, tOther)` outside epoch `i`, the induced epoch-`i` Boolean function
`f_i(s_i, t_i) = f(mergeEpoch i s_i sOther, mergeEpoch i t_i tOther)`. -/
@[expose] def epochSlice {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (sOther : OtherEpochs epochSize k i)
    (tOther : OtherEpochs epochSize k i) :
    (Fin (epochSize i) → (Fin k → Bool)) →
      (Fin (epochSize i) → (Fin k → Bool)) → Bool :=
  fun si ti => f (mergeEpoch i si sOther) (mergeEpoch i ti tOther)

theorem epochSlice_apply {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (sOther tOther : OtherEpochs epochSize k i)
    (si ti : Fin (epochSize i) → (Fin k → Bool)) :
    epochSlice f i sOther tOther si ti = f (mergeEpoch i si sOther) (mergeEpoch i ti tOther) := rfl

/-- Quantitative epoch-`i` hardness condition (`def:hard`, `main.tex:289-295`):
for fixed `sOther, tOther`, the slice `f_i` is both `β`-balanced (except on at most `δ_err`
fraction of `s_i`) and has `C`-bit one-way discrepancy at most `δ_err`. -/
@[expose] def IsGoodSlice {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool)))
    (β δ_err : ℝ) (C : ℕ)
    (sOther tOther : OtherEpochs epochSize k i) : Prop :=
  let fi := epochSlice f i sOther tOther
  ((μSi.toOuterMeasure {si | (1 - β) / (1 + β) < |meanSign fi μTi si|}).toReal ≤ δ_err) ∧
    oneWayDiscBound (normalizedRow fi μTi) μSi μTi C ≤ δ_err

theorem isGoodSlice_iff {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool)))
    (β δ_err : ℝ) (C : ℕ)
    (sOther tOther : OtherEpochs epochSize k i) :
    IsGoodSlice f i μSi μTi β δ_err C sOther tOther ↔
      ((μSi.toOuterMeasure {si | (1 - β) / (1 + β) <
          |meanSign (epochSlice f i sOther tOther) μTi si|}).toReal ≤ δ_err) ∧
        oneWayDiscBound (normalizedRow (epochSlice f i sOther tOther) μTi) μSi μTi C ≤ δ_err :=
  Iff.rfl

/-- Quantitative `def:hard` at epoch `i`: with probability at least `g_i` over
`(sOther, tOther) ~ μSOther × μTOther`, the induced slice `f_i` satisfies `IsGoodSlice`. -/
@[expose] def IsHardAtEpoch {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool)))
    (μSOther μTOther : PMF (OtherEpochs epochSize k i))
    (g_i β δ_err : ℝ) (C : ℕ) : Prop :=
  g_i ≤ ((μSOther.bind fun sO => μTOther.map (sO, ·)).toOuterMeasure
    {p | IsGoodSlice f i μSi μTi β δ_err C p.1 p.2}).toReal

theorem isHardAtEpoch_iff {ℓ : ℕ} {epochSize : Fin ℓ → ℕ} {k : ℕ}
    (f : EpochInput epochSize k → EpochInput epochSize k → Bool)
    (i : Fin ℓ)
    (μSi μTi : PMF (Fin (epochSize i) → (Fin k → Bool)))
    (μSOther μTOther : PMF (OtherEpochs epochSize k i))
    (g_i β δ_err : ℝ) (C : ℕ) :
    IsHardAtEpoch f i μSi μTi μSOther μTOther g_i β δ_err C ↔
      g_i ≤ ((μSOther.bind fun sO => μTOther.map (sO, ·)).toOuterMeasure
        {p | IsGoodSlice f i μSi μTi β δ_err C p.1 p.2}).toReal :=
  Iff.rfl

end Papers.arxiv_2510_17717
