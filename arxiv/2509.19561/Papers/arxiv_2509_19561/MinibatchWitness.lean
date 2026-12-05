module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Jalal Fadili, Vyacheslav
   Kungurtsev, "Inexact and Stochastic Gradient Optimization Algorithms with Inertia and Hessian
   Driven Damping", arXiv:2509.19561, https://arxiv.org/abs/2509.19561. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19561.MinibatchRates

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Satisfiability Witness for Minibatch S-IGAHD Convergence Regimes

Unconditional, non-degenerate joint satisfiability witness on `(Bool × Bool, twoBitMeasure)`
with two-stage filtration `twoBitFiltration ≤ twoBitMidFiltration` and nonzero Rademacher `±1`
minibatch gradient noise at step `k = 1`, inhabiting all hypotheses of the minibatch
conditional second-moment bounds, fixed-batch `O(1 / k + 1 / N)` rates and `ε`-accuracy
complexity, and both polynomial minibatch schedule regimes (`rem:conv_sto`).

## Main declarations

* `Papers.«arxiv-2509.19561».minibatch_nonvacuity_witness`
-/

public noncomputable section

namespace Papers.arxiv_2509_19561

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

/-! ### Non-Vacuity Joint Satisfiability Witness -/

section MinibatchNonVacuityWitness

open scoped ENNReal

private def rad (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_rad_le_one (b : Bool) : |rad b| ≤ 1 := by cases b <;> simp [rad]

private lemma rad_sq_eq_one (b : Bool) : rad b ^ 2 = 1 := by cases b <;> simp [rad]

private def twoBitMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private lemma isProbabilityMeasure_twoBitMeasure : IsProbabilityMeasure twoBitMeasure :=
  ⟨by
    rw [twoBitMeasure, smul_apply, add_apply, add_apply, add_apply]
    simp only [one_div, measure_univ, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top⟩

private lemma twoBitMeasure_real_singleton (ω : Bool × Bool) :
    twoBitMeasure.real {ω} = 1 / 4 := by
  rw [Measure.real, twoBitMeasure, smul_apply, add_apply, add_apply, add_apply]
  rcases ω with ⟨a, b⟩
  cases a <;> cases b <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma stronglyMeasurable_twoBit {α : Type*} [TopologicalSpace α]
    (g : Bool × Bool → α) : StronglyMeasurable[⊤] g :=
  (StronglyMeasurable.of_discrete (f := g)).mono le_top

private lemma integrable_twoBitMeasure (g : Bool × Bool → ℝ) : Integrable g twoBitMeasure := by
  have : IsProbabilityMeasure twoBitMeasure := isProbabilityMeasure_twoBitMeasure
  exact Integrable.of_finite

private lemma integral_twoBitMeasure (g : Bool × Bool → ℝ) :
    ∫ ω : Bool × Bool, g ω ∂twoBitMeasure =
      (1 / 4 : ℝ) * (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  have : IsProbabilityMeasure twoBitMeasure := isProbabilityMeasure_twoBitMeasure
  rw [integral_fintype (μ := twoBitMeasure) (integrable_twoBitMeasure g), Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, twoBitMeasure_real_singleton,
    twoBitMeasure_real_singleton, twoBitMeasure_real_singleton, twoBitMeasure_real_singleton]
  simp only [smul_eq_mul]; ring

private lemma ae_eq_to_forall_twoBit {α : Type*} {f g : Bool × Bool → α}
    (h : f =ᵐ[twoBitMeasure] g) (ω : Bool × Bool) : f ω = g ω := by
  by_contra hne
  have hle : twoBitMeasure {ω} ≤ twoBitMeasure {ω' | f ω' ≠ g ω'} :=
    measure_mono fun ω' hω' ↦ by rw [Set.mem_singleton_iff.1 hω']; exact hne
  rw [ae_iff.1 h] at hle
  have hpos : (0 : ℝ≥0∞) < twoBitMeasure {ω} := by
    rw [twoBitMeasure, smul_apply, add_apply, add_apply, add_apply]
    rcases ω with ⟨a, b⟩
    cases a <;> cases b <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
  exact (not_le_of_gt hpos) hle

private def twoBitFiltration : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)) where
  seq k := if k ≤ 1 then ⊥ else ⊤
  mono' m n hmn := by
    dsimp only; split_ifs with hm hn <;> first | exact le_rfl | exact bot_le | omega
  le' k := by
    split_ifs
    · exact bot_le
    · exact fun _ _ ↦ MeasurableSet.of_discrete

@[instance_reducible]
private def twoBitMidFiltration (k : ℕ) : MeasurableSpace (Bool × Bool) :=
  if k = 0 then ⊥ else ⊤

private lemma twoBitMidFiltration_le (k : ℕ) :
    twoBitMidFiltration k ≤ (inferInstance : MeasurableSpace (Bool × Bool)) := by
  rw [twoBitMidFiltration]; split_ifs
  · exact bot_le
  · exact fun _ _ ↦ MeasurableSet.of_discrete

private lemma condExp_le_const_twoBit {m : MeasurableSpace (Bool × Bool)}
    (hm : m ≤ Prod.instMeasurableSpace) {g : Bool × Bool → ℝ} {C : ℝ} (hg : ∀ ω, g ω ≤ C) :
    twoBitMeasure[g | m] ≤ᵐ[twoBitMeasure] fun _ ↦ C := by
  have : IsProbabilityMeasure twoBitMeasure := isProbabilityMeasure_twoBitMeasure
  have hmono : twoBitMeasure[g | m] ≤ᵐ[twoBitMeasure] twoBitMeasure[fun _ ↦ C | m] :=
    condExp_mono (integrable_twoBitMeasure g) (integrable_const C) (ae_of_all twoBitMeasure hg)
  rwa [condExp_of_stronglyMeasurable hm stronglyMeasurable_const (integrable_const C)] at hmono

private def mbNoiseX : ℕ → ℕ → Bool × Bool → ℝ
  | 1, 0, ω => rad ω.1
  | 1, _, ω => rad ω.2
  | _, _, _ => 0

private lemma mbNoiseX_eq_zero_of_ne_one {k : ℕ} (hk : k ≠ 1) (i : ℕ) (ω : Bool × Bool) :
    mbNoiseX k i ω = 0 := by
  cases k with | zero => rfl | succ m => cases m with | zero => exact (hk rfl).elim | succ _ => rfl

private lemma abs_mbNoiseX_le_one (k i : ℕ) (ω : Bool × Bool) : |mbNoiseX k i ω| ≤ 1 := by
  cases k with
  | zero => simp [mbNoiseX]
  | succ m =>
      cases m with
      | zero => cases i with | zero => exact abs_rad_le_one ω.1 | succ _ => exact abs_rad_le_one ω.2
      | succ _ => simp [mbNoiseX]

private lemma miniBatchAvg_const_twoBit {N : ℕ} (hN : 0 < N) (c : ℝ) :
    miniBatchAvg (fun _ : Fin N ↦ c) Finset.univ = c := by
  rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, sum_const, Finset.card_fin,
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul]

private lemma miniBatchAvg_two_rad {N : ℕ} (hN : N = 2) (xCurr : ℝ) (ω : Bool × Bool) :
    miniBatchAvg (fun i : Fin N ↦ xCurr + mbNoiseX 1 i.1 ω) Finset.univ =
      xCurr + (1 / 2 : ℝ) * (rad ω.1 + rad ω.2) := by
  have hsum : (∑ i : Fin N, (xCurr + mbNoiseX 1 i.1 ω)) =
      ∑ j : Fin 2, (xCurr + mbNoiseX 1 j.1 ω) := Fintype.sum_equiv (finCongr hN) _ _ (fun _ ↦ rfl)
  rw [miniBatchAvg_def, Finset.card_univ, Fintype.card_fin, hsum, hN, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, mbNoiseX, smul_eq_mul]; norm_num; ring

private def mbYStep (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (xPrev xCurr : ℝ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  xCurr + alphaCoeff 3 k * (xCurr - xPrev) - (√(s k) / 4 * √(s k)) *
      miniBatchAvg (fun i : Fin (Nseq k) ↦ xCurr + mbNoiseX k i.1 ω) Finset.univ +
    (√(s (k - 1)) / 4 * √(s (k - 1)) * (1 - 1 / (k : ℝ))) *
      miniBatchAvg (fun _ : Fin (Nseq k) ↦ xPrev) Finset.univ

private def mbPair (s : ℕ → ℝ) (Nseq : ℕ → ℕ) : ℕ → Bool × Bool → ℝ × ℝ
  | 0, _ => (1, 1)
  | m + 1, ω =>
      let p := mbPair s Nseq m ω
      let yVal := mbYStep s Nseq p.1 p.2 (m + 1) ω
      (p.2, yVal - s (m + 1) * miniBatchAvg (fun _ : Fin (Nseq (m + 1)) ↦ yVal) Finset.univ)

private def mbX (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ := (mbPair s Nseq k ω).1

private def mbY (s : ℕ → ℝ) (Nseq : ℕ → ℕ) : ℕ → Bool × Bool → ℝ
  | 0, _ => 0
  | m + 1, ω => mbYStep s Nseq (mbX s Nseq m ω) (mbX s Nseq (m + 1) ω) (m + 1) ω

private def mbGxDraw (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (i : Fin (Nseq k)) (ω : Bool × Bool) : ℝ :=
  mbX s Nseq k ω + mbNoiseX k i.1 ω

private def mbGxPrevDraw (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (_ : Fin (Nseq k))
    (ω : Bool × Bool) : ℝ := mbX s Nseq (k - 1) ω

private def mbGyDraw (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (_ : Fin (Nseq k)) (ω : Bool × Bool) : ℝ :=
  mbY s Nseq k ω

private def mbGx (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  miniBatchAvg (fun i ↦ mbGxDraw s Nseq k i ω) Finset.univ

private def mbGxPrev (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  miniBatchAvg (fun i ↦ mbGxPrevDraw s Nseq k i ω) Finset.univ

private def mbGy (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  miniBatchAvg (fun i ↦ mbGyDraw s Nseq k i ω) Finset.univ

private def mbMx (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  mbGx s Nseq k ω - mbX s Nseq k ω

private def mbMxPrev (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  mbGxPrev s Nseq k ω - mbX s Nseq (k - 1) ω

private def mbMy (s : ℕ → ℝ) (Nseq : ℕ → ℕ) (k : ℕ) (ω : Bool × Bool) : ℝ :=
  mbGy s Nseq k ω - mbY s Nseq k ω

private lemma sqrt_div_four_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : √x / 4 * √x = x / 4 := by
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx]

private lemma mbX_succ_eq (s : ℕ → ℝ) {Nseq : ℕ → ℕ} (hN : ∀ k, 0 < Nseq k)
    (m : ℕ) (ω : Bool × Bool) : mbX s Nseq (m + 2) ω = (1 - s (m + 1)) * mbY s Nseq (m + 1) ω := by
  change (mbPair s Nseq (m + 1) ω).2 = _; dsimp only [mbPair]
  rw [miniBatchAvg_const_twoBit (hN (m + 1))]
  change mbY s Nseq (m + 1) ω - s (m + 1) * mbY s Nseq (m + 1) ω = _; ring

private lemma mbY_ge_two_eq (s : ℕ → ℝ) {Nseq : ℕ → ℕ} (hN : ∀ k, 0 < Nseq k)
    (hs : ∀ k, 0 ≤ s k) (m : ℕ) (ω : Bool × Bool) :
    mbY s Nseq (m + 2) ω = (2 - 3 / ((m + 2 : ℕ) : ℝ) - s (m + 2) / 4) * mbX s Nseq (m + 2) ω -
      (1 - 3 / ((m + 2 : ℕ) : ℝ) - (s (m + 1) / 4) * (1 - 1 / ((m + 2 : ℕ) : ℝ))) *
        mbX s Nseq (m + 1) ω := by
  change mbYStep s Nseq (mbX s Nseq (m + 1) ω) (mbX s Nseq (m + 2) ω) (m + 2) ω = _
  dsimp only [mbYStep]
  rw [show (fun i : Fin (Nseq (m + 2)) ↦ mbX s Nseq (m + 2) ω + mbNoiseX (m + 2) i.1 ω) =
      fun _ ↦ mbX s Nseq (m + 2) ω from
    funext fun i ↦ by rw [mbNoiseX_eq_zero_of_ne_one (by omega), add_zero],
    miniBatchAvg_const_twoBit (hN (m + 2)), miniBatchAvg_const_twoBit (hN (m + 2)),
    alphaCoeff_of_pos 3 (by omega), Nat.succ_sub_one,
    sqrt_div_four_mul_sqrt (hs (m + 2)), sqrt_div_four_mul_sqrt (hs (m + 1))]
  ring

private lemma mbX_abs_le_and_mbY_abs_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Nseq : ℕ → ℕ} (hN_pos : ∀ k, 0 < Nseq k) (hN1 : Nseq 1 = 2) :
    let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ p
    (∀ k ω, |mbX s Nseq k ω| ≤ 8) ∧ (∀ k ω, |mbY s Nseq k ω| ≤ 24) := by
  intro s
  have hs_pos : ∀ k, 0 < s k :=
    fun k ↦ div_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) p)
  have hs_le : ∀ k : ℕ, s k ≤ 1 / 2 := fun k ↦
    div_le_self (by norm_num) (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp0)
  have hs_succ : ∀ k, s (k + 1) ≤ s k := fun k ↦
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) p)
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hp0)
  obtain ⟨_, _, hprob, _⟩ := trivialQuadInexactIGAHD
  have hxStar : (0 : ℝ) ∈ argminSet (fun z : ℝ ↦ z ^ 2 / 2) := by
    simp only [mem_argminSet_iff, isMinOn_iff]; intro z; norm_num; positivity
  have hy1 : ∀ ω, 3 / 4 ≤ mbY s Nseq 1 ω ∧ mbY s Nseq 1 ω ≤ 1 := fun ω ↦ by
    have heq : mbY s Nseq 1 ω = 1 - (s 1 / 4) * (1 + (1 / 2 : ℝ) * (rad ω.1 + rad ω.2)) := by
      change mbYStep s Nseq 1 1 1 ω = _; dsimp only [mbYStep]
      rw [miniBatchAvg_two_rad hN1 1 ω, miniBatchAvg_const_twoBit (hN_pos 1),
        sqrt_div_four_mul_sqrt (hs_pos 1).le]; norm_num
    have := abs_le.1 (abs_rad_le_one ω.1); have := abs_le.1 (abs_rad_le_one ω.2)
    have := hs_pos 1; have := hs_le 1; rw [heq]; exact ⟨by nlinarith, by nlinarith⟩
  have hx2 : ∀ ω, 0 ≤ mbX s Nseq 2 ω ∧ mbX s Nseq 2 ω ≤ 1 := fun ω ↦ by
    rw [mbX_succ_eq s hN_pos 0 ω]; have := hs_pos 1; have := hs_le 1
    exact ⟨by nlinarith [(hy1 ω).1], by nlinarith [(hy1 ω).1, (hy1 ω).2]⟩
  have hy2 : ∀ ω, 0 ≤ mbY s Nseq 2 ω ∧ mbY s Nseq 2 ω ≤ 17 / 16 := fun ω ↦ by
    rw [mbY_ge_two_eq s hN_pos (fun k ↦ (hs_pos k).le) 0 ω, show mbX s Nseq 1 ω = 1 from rfl]
    have := hs_pos 1; have := hs_le 1; have := hs_pos 2; have := hs_le 2; norm_num
    exact ⟨by nlinarith [(hx2 ω).1], by nlinarith [(hx2 ω).1, (hx2 ω).2]⟩
  have hx3 : ∀ ω, 0 ≤ mbX s Nseq 3 ω ∧ mbX s Nseq 3 ω ≤ 17 / 16 := fun ω ↦ by
    rw [mbX_succ_eq s hN_pos 1 ω]; have := hs_pos 2; have := hs_le 2
    exact ⟨by nlinarith [(hy2 ω).1], by nlinarith [(hy2 ω).1, (hy2 ω).2]⟩
  have hx_bound : ∀ k ω, |mbX s Nseq k ω| ≤ 8 := fun k ω ↦ by
    match k with
    | 0 | 1 => change |(1 : ℝ)| ≤ 8; norm_num
    | 2 => exact abs_le.2 ⟨by linarith [(hx2 ω).1], by linarith [(hx2 ω).2]⟩
    | m + 3 =>
        let E : ℕ → ℝ := fun n ↦ stepLyapEnergy (fun z : ℝ ↦ z ^ 2 / 2) 0 (mbX s Nseq n ω)
          (s n) (timeScale 3 n) (stepLyapVec id 0 (mbX s Nseq (n - 1) ω) (mbX s Nseq n ω)
            (s (n - 1)) (√(s (n - 1)) / 4) (timeScale 3 n))
        have hE3 : E 3 ≤ 4 := by
          dsimp only [E]; rw [stepLyapEnergy_apply, stepLyapVec_apply,
            timeScale_of_pos 3 (by decide)]
          norm_num; simp only [sqrt_div_four_mul_sqrt (hs_pos 2).le]
          have := hs_pos 2; have := hs_le 2; have := hs_pos 3; have := hs_le 3
          have : 0 ≤ s 2 * mbX s Nseq 2 ω ∧ s 2 * mbX s Nseq 2 ω ≤ 17 / 32 :=
            ⟨by nlinarith [(hx2 ω).1], by nlinarith [(hx2 ω).1, (hx2 ω).2]⟩
          nlinarith [(hx3 ω).1, (hx3 ω).2]
        have hE_mono : ∀ n ≥ 3, E (n + 1) ≤ E n := fun n hn ↦ by
          have hn1 : 1 ≤ n := by omega
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hβ_pos : 0 < √(s (r + 1)) / 4 := by
            have := Real.sqrt_pos.2 (hs_pos (r + 1)); positivity
          have hβ_le : √(s (r + 1)) / 4 ≤ √(s (r + 1)) / 2 := by
            have := Real.sqrt_pos.2 (hs_pos (r + 1)); linarith
          have ht : (4 : ℝ) / 3 ≤ timeScale 3 (r + 2) := by
            rw [timeScale_succ]; have : (3 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hn
            linarith [show (4 : ℝ) / 3 ≤ (3 : ℝ) / (3 - 1) by norm_num]
          have hy_s : mbY s Nseq (r + 1) ω = mbX s Nseq (r + 1) ω +
              alphaCoeff 3 (r + 1) • (mbX s Nseq (r + 1) ω - mbX s Nseq (r + 1 - 1) ω) -
              (√(s (r + 1)) / 4 * √(s (r + 1))) • (id (mbX s Nseq (r + 1) ω) + 0) +
              (√(s (r + 1 - 1)) / 4 * √(s (r + 1 - 1)) * (1 - 1 / ((r + 1 : ℕ) : ℝ))) •
                (id (mbX s Nseq (r + 1 - 1) ω) + 0) := by
            change mbYStep s Nseq (mbX s Nseq r ω) (mbX s Nseq (r + 1) ω) (r + 1) ω = _
            dsimp only [mbYStep]
            rw [show (fun i : Fin (Nseq (r + 1)) ↦ mbX s Nseq (r + 1) ω + mbNoiseX (r + 1) i.1 ω) =
                fun _ ↦ mbX s Nseq (r + 1) ω from
              funext fun i ↦ by rw [mbNoiseX_eq_zero_of_ne_one (by omega), add_zero],
              miniBatchAvg_const_twoBit (hN_pos (r + 1)), miniBatchAvg_const_twoBit (hN_pos (r +
                1))]
            simp only [Nat.succ_sub_one, id_eq, add_zero, smul_eq_mul]
          have hx_s : mbX s Nseq (r + 2) ω =
              mbY s Nseq (r + 1) ω - s (r + 1) • (id (mbY s Nseq (r + 1) ω) + 0) := by
            rw [mbX_succ_eq s hN_pos r ω]; simp only [id_eq, add_zero, smul_eq_mul]; ring
          have hm := oneStep_lyap_ineq_margin (ε := 0) hprob.convexOn hprob.hasLipschitzGrad
            hxStar (by norm_num : (1 : ℝ) < 3) hn1 (hs_pos (r + 1)) (by linarith [hs_le (r + 1)])
            (hs_succ (r + 1)) hβ_pos.le hβ_le ht (show (0 : ℝ) ≤ (√(s (r + 1)) / 4) *
              (2 * √(s (r + 1)) - √(s (r + 1)) / 4) by nlinarith [Real.sqrt_nonneg (s (r +
                1))]) hy_s hx_s
          simp only [smul_zero, sub_self, add_zero, inner_zero_left, mul_zero, zero_mul,
            zero_div, sub_zero] at hm
          have hstep : E (r + 1 + 1) - E (r + 1) ≤ 0 := by
            dsimp only [E]; rw [Nat.add_sub_cancel]
            exact hm.trans (lyap_obj_coeff_nonpos (by norm_num : (3 : ℝ) ≤ 3) hxStar hn1
              (hs_pos (r + 1)).le (mbX s Nseq (r + 1) ω))
          exact sub_nonpos.1 hstep
        have hEk : E (m + 3) ≤ 4 :=
          Nat.le_induction hE3 (fun n hn ih ↦ (hE_mono n hn).trans ih) (m + 3) (by omega)
        have hcoeff_ge : (1 / 8 : ℝ) ≤ s (m + 3) * timeScale 3 (m + 3) ^ 2 := by
          have hk3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
          have h1 := Real.rpow_le_rpow_of_exponent_le
            (by linarith : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) + 1) hp1
          rw [Real.rpow_one] at h1
          have hdiv := (one_le_div (Real.rpow_pos_of_pos (by positivity) p)).2
            (h1.trans (by nlinarith : ((m + 3 : ℕ) : ℝ) + 1 ≤ (((m + 3 : ℕ) : ℝ) - 1) ^ 2))
          rw [timeScale_of_pos 3 (by omega), show s (m + 3) * ((((m +
            3 : ℕ) : ℝ) - 1) / (3 - 1)) ^ 2 =
            (1 / 8 : ℝ) * ((((m + 3 : ℕ) : ℝ) - 1) ^ 2 / (((m + 3 : ℕ) : ℝ) + 1) ^ p) by
              dsimp only [s]; ring]
          linarith
        have hlower : (1 / 16 : ℝ) * mbX s Nseq (m + 3) ω ^ 2 ≤ E (m + 3) := by
          dsimp only [E]; rw [stepLyapEnergy_apply]; simp only [zero_pow (by decide : 2 ≠ 0)]
          have := mul_le_mul_of_nonneg_right hcoeff_ge (by positivity : 0 ≤
            mbX s Nseq (m + 3) ω ^ 2 / 2)
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖stepLyapVec id 0 (mbX s Nseq (m + 3 - 1) ω)
            (mbX s Nseq (m + 3) ω) (s (m + 3 - 1)) (√(s (m + 3 - 1)) / 4) (timeScale 3 (m +
              3))‖ ^ 2 :=
            by positivity
          linarith
        exact abs_le.2 (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
  refine ⟨hx_bound, fun k ω ↦ ?_⟩
  match k with
  | 0 => change |(0 : ℝ)| ≤ 24; norm_num
  | 1 => exact abs_le.2 ⟨by linarith [(hy1 ω).1], by linarith [(hy1 ω).2]⟩
  | m + 2 =>
      have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
      have : 3 / ((m + 2 : ℕ) : ℝ) ≤ 3 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2
      have : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2
      have h1m_nn : 0 ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      have h3m_nn : 0 ≤ 3 / ((m + 2 : ℕ) : ℝ) := by positivity
      have := hs_pos (m + 2); have := hs_le (m + 2); have := hs_pos (m + 1); have := hs_le (m + 1)
      have htp : 0 ≤ (s (m + 1) / 4) * (1 - 1 / ((m + 2 : ℕ) : ℝ)) ∧
          (s (m + 1) / 4) * (1 - 1 / ((m + 2 : ℕ) : ℝ)) ≤ 1 / 8 := ⟨by nlinarith, by nlinarith⟩
      have hb1 : |2 - 3 / ((m + 2 : ℕ) : ℝ) - s (m + 2) / 4| ≤ 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have hb2 : |1 - 3 / ((m + 2 : ℕ) : ℝ) -
          (s (m + 1) / 4) * (1 - 1 / ((m + 2 : ℕ) : ℝ))| ≤ 1 :=
        abs_le.2 ⟨by linarith [htp.2], by linarith [htp.1]⟩
      rw [mbY_ge_two_eq s hN_pos (fun j ↦ (hs_pos j).le) m ω]
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith [mul_le_mul hb1 (hx_bound (m + 2) ω) (abs_nonneg _) (by norm_num),
        mul_le_mul hb2 (hx_bound (m + 1) ω) (abs_nonneg _) (by norm_num)]

private structure MBFamilyPack (s : ℕ → ℝ) (β : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k, 0 < Nseq k) : Prop where
  hx0 : ∀ ω, mbX s Nseq 0 ω = 1
  halg : IsStochIGAHD twoBitFiltration twoBitMidFiltration twoBitMeasure id (mbX s Nseq)
    (mbY s Nseq) (mbGx s Nseq) (mbGxPrev s Nseq) (mbGy s Nseq) (mbMx s Nseq) (mbMxPrev s Nseq)
    (mbMy s Nseq) s β 3 1
  hGx : ∀ k ω, mbGx s Nseq k ω = miniBatchAvg (fun i ↦ mbGxDraw s Nseq k i ω) Finset.univ
  hGxPrev : ∀ k ω, mbGxPrev s Nseq k ω =
    miniBatchAvg (fun i ↦ mbGxPrevDraw s Nseq k i ω) Finset.univ
  hGy : ∀ k ω, mbGy s Nseq k ω = miniBatchAvg (fun i ↦ mbGyDraw s Nseq k i ω) Finset.univ
  hgx_lp : ∀ k i, MemLp (mbGxDraw s Nseq k i) 2 twoBitMeasure
  hgxPrev_lp : ∀ k i, MemLp (mbGxPrevDraw s Nseq k i) 2 twoBitMeasure
  hgy_lp : ∀ k i, MemLp (mbGyDraw s Nseq k i) 2 twoBitMeasure
  horth_x : ∀ k i j, i ≠ j → twoBitMeasure[fun ω ↦ ⟪mbGxDraw s Nseq k i ω - mbX s Nseq k ω,
    mbGxDraw s Nseq k j ω - mbX s Nseq k ω⟫_ℝ | twoBitFiltration k] =ᵐ[twoBitMeasure] 0
  horth_xPrev : ∀ k i j, i ≠ j → twoBitMeasure[fun ω ↦
    ⟪mbGxPrevDraw s Nseq k i ω - mbX s Nseq (k - 1) ω,
      mbGxPrevDraw s Nseq k j ω - mbX s Nseq (k - 1) ω⟫_ℝ | twoBitFiltration k] =ᵐ[twoBitMeasure] 0
  horth_y : ∀ k i j, i ≠ j → twoBitMeasure[fun ω ↦ ⟪mbGyDraw s Nseq k i ω - mbY s Nseq k ω,
    mbGyDraw s Nseq k j ω - mbY s Nseq k ω⟫_ℝ | twoBitMidFiltration k] =ᵐ[twoBitMeasure] 0
  hunb_x : ∀ k, twoBitMeasure[mbGxDraw s Nseq k ⟨0, hN_pos k⟩ | twoBitFiltration k]
    =ᵐ[twoBitMeasure] mbX s Nseq k
  hunb_xPrev : ∀ k, twoBitMeasure[mbGxPrevDraw s Nseq k ⟨0, hN_pos k⟩ | twoBitFiltration k]
    =ᵐ[twoBitMeasure] mbX s Nseq (k - 1)
  hunb_y : ∀ k, twoBitMeasure[mbGyDraw s Nseq k ⟨0, hN_pos k⟩ | twoBitMidFiltration k]
    =ᵐ[twoBitMeasure] mbY s Nseq k
  hident_x : ∀ k i, twoBitMeasure[fun ω ↦ ‖mbGxDraw s Nseq k i ω - mbX s Nseq k ω‖ ^ 2 |
    twoBitFiltration k] =ᵐ[twoBitMeasure] twoBitMeasure[fun ω ↦
      ‖mbGxDraw s Nseq k ⟨0, hN_pos k⟩ ω - mbX s Nseq k ω‖ ^ 2 | twoBitFiltration k]
  hident_xPrev : ∀ k i, twoBitMeasure[fun ω ↦
    ‖mbGxPrevDraw s Nseq k i ω - mbX s Nseq (k - 1) ω‖ ^ 2 | twoBitFiltration k] =ᵐ[twoBitMeasure]
      twoBitMeasure[fun ω ↦ ‖mbGxPrevDraw s Nseq k ⟨0, hN_pos k⟩ ω - mbX s Nseq (k - 1) ω‖ ^ 2 |
        twoBitFiltration k]
  hident_y : ∀ k i, twoBitMeasure[fun ω ↦ ‖mbGyDraw s Nseq k i ω - mbY s Nseq k ω‖ ^ 2 |
    twoBitMidFiltration k] =ᵐ[twoBitMeasure] twoBitMeasure[fun ω ↦
      ‖mbGyDraw s Nseq k ⟨0, hN_pos k⟩ ω - mbY s Nseq k ω‖ ^ 2 | twoBitMidFiltration k]
  hbound_x : ∀ k, twoBitMeasure[fun ω ↦ ‖mbGxDraw s Nseq k ⟨0, hN_pos k⟩ ω‖ ^ 2 |
    twoBitFiltration k] ≤ᵐ[twoBitMeasure] fun _ ↦ (25 : ℝ) ^ 2
  hbound_xPrev : ∀ k, twoBitMeasure[fun ω ↦ ‖mbGxPrevDraw s Nseq k ⟨0, hN_pos k⟩ ω‖ ^ 2 |
    twoBitFiltration k] ≤ᵐ[twoBitMeasure] fun _ ↦ (25 : ℝ) ^ 2
  hbound_y : ∀ k, twoBitMeasure[fun ω ↦ ‖mbGyDraw s Nseq k ⟨0, hN_pos k⟩ ω‖ ^ 2 |
    twoBitFiltration k] ≤ᵐ[twoBitMeasure] fun _ ↦ (25 : ℝ) ^ 2
  hint_mx1 : ∫ ω, ‖mbMx s Nseq 1 ω‖ ^ 2 ∂twoBitMeasure = 1 / 2
  hcsq_mx1 : ∀ ω, condSqNorm (twoBitFiltration 1) twoBitMeasure (mbMx s Nseq 1) ω = 1 / 2

private lemma minibatchQuadFamily_props (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Nseq : ℕ → ℕ) (hN_pos : ∀ k, 0 < Nseq k) (hN1 : Nseq 1 = 2) :
    MBFamilyPack (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ p)
      (fun k ↦ √((1 / 2 : ℝ) / ((k : ℝ) + 1) ^ p) / 4) Nseq hN_pos := by
  set s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1) ^ p
  set β : ℕ → ℝ := fun k ↦ √(s k) / 4
  have : IsProbabilityMeasure twoBitMeasure := isProbabilityMeasure_twoBitMeasure
  have hs_pos : ∀ k, 0 < s k :=
    fun k ↦ div_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) p)
  have hs_le : ∀ k : ℕ, s k ≤ 1 / 2 := fun k ↦
    div_le_self (by norm_num) (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp0)
  have hs_succ : ∀ k, s (k + 1) ≤ s k := fun k ↦
    div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by positivity) p)
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hp0)
  obtain ⟨hx_abs, hy_abs⟩ := mbX_abs_le_and_mbY_abs_le hp0 hp1 hN_pos hN1
  have hMxPrev_eq : ∀ k ω, mbMxPrev s Nseq k ω = 0 := fun k ω ↦ by
    simp [mbMxPrev, mbGxPrev, mbGxPrevDraw, miniBatchAvg_const_twoBit (hN_pos k)]
  have hMy_eq : ∀ k ω, mbMy s Nseq k ω = 0 := fun k ω ↦ by
    simp [mbMy, mbGy, mbGyDraw, miniBatchAvg_const_twoBit (hN_pos k)]
  have hMx_ne : ∀ k ≠ 1, ∀ ω, mbMx s Nseq k ω = 0 := fun k hk ω ↦ by
    have hfun : (fun i : Fin (Nseq k) ↦ mbGxDraw s Nseq k i ω) = fun _ ↦ mbX s Nseq k ω :=
      funext fun i ↦ by dsimp only [mbGxDraw]; rw [mbNoiseX_eq_zero_of_ne_one hk, add_zero]
    dsimp only [mbMx, mbGx]; rw [hfun, miniBatchAvg_const_twoBit (hN_pos k), sub_self]
  have hMx_one : ∀ ω, mbMx s Nseq 1 ω = (1 / 2 : ℝ) * (rad ω.1 + rad ω.2) := fun ω ↦ by
    dsimp only [mbMx, mbGx, mbGxDraw]; rw [miniBatchAvg_two_rad hN1 (mbX s Nseq 1 ω) ω]; ring
  have hsm_x : ∀ k, StronglyMeasurable[twoBitFiltration k] (mbX s Nseq k) := fun k ↦
    match k with | 0 | 1 => stronglyMeasurable_const | _ + 2 => stronglyMeasurable_twoBit _
  have hsm_y : ∀ k, StronglyMeasurable[twoBitMidFiltration k] (mbY s Nseq k) := fun k ↦
    match k with | 0 => stronglyMeasurable_const | _ + 1 => stronglyMeasurable_twoBit _
  have hsm_mx : ∀ k, StronglyMeasurable[twoBitMidFiltration k] (mbMx s Nseq k) := fun k ↦
    match k with
    | 0 => by
        rw [show mbMx s Nseq 0 = 0 from funext fun ω ↦ hMx_ne 0 (by decide) ω]
        exact stronglyMeasurable_zero
    | _ + 1 => stronglyMeasurable_twoBit _
  have hsm_mxPrev : ∀ k, StronglyMeasurable[twoBitMidFiltration k] (mbMxPrev s Nseq k) := fun k ↦ by
    rw [show mbMxPrev s Nseq k =
      0 from funext fun ω ↦ hMxPrev_eq k ω]; exact stronglyMeasurable_zero
  have hsm_my : ∀ k, StronglyMeasurable[twoBitFiltration (k + 1)] (mbMy s Nseq k) := fun k ↦ by
    rw [show mbMy s Nseq k = 0 from funext fun ω ↦ hMy_eq k ω]; exact stronglyMeasurable_zero
  have halg : IsStochIGAHD twoBitFiltration twoBitMidFiltration twoBitMeasure id
      (mbX s Nseq) (mbY s Nseq) (mbGx s Nseq) (mbGxPrev s Nseq) (mbGy s Nseq)
      (mbMx s Nseq) (mbMxPrev s Nseq) (mbMy s Nseq) s β 3 1 := by
    refine ⟨by norm_num, rfl, fun k ↦ ⟨hs_pos k, by linarith [hs_le k]⟩, hs_succ, fun k ↦ ?_,
      fun k hk ω ↦ ?_, fun k hk ω ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun k ↦ ?_, hsm_x, hsm_y, hsm_mx, hsm_mxPrev, hsm_my, memLp_const 1,
      fun k ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [β]; have := Real.sqrt_pos.2 (hs_pos k); exact ⟨by positivity, by linarith⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change mbYStep s Nseq (mbX s Nseq m ω) (mbX s Nseq (m + 1) ω) (m + 1) ω = _
      dsimp only [mbYStep, β, mbGx, mbGxDraw, mbGxPrev, mbGxPrevDraw]
      simp only [Nat.succ_sub_one, smul_eq_mul]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change (mbPair s Nseq (m + 1) ω).2 = _
      simp only [mbPair, mbY, mbX, mbGy, mbGyDraw, smul_eq_mul]
    · cases k with
      | zero => exact ⟨le_rfl, le_rfl⟩
      | succ m =>
          cases m with
          | zero => exact ⟨bot_le, le_rfl⟩
          | succ _ => exact ⟨le_rfl, le_rfl⟩
    · refine MemLp.of_bound (StronglyMeasurable.of_discrete).aestronglyMeasurable (1 : ℝ)
        (ae_of_all twoBitMeasure fun ω ↦ ?_)
      by_cases hk1 : k = 1
      · subst hk1; rw [Real.norm_eq_abs, hMx_one ω, abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_add_le (rad ω.1) (rad ω.2), abs_rad_le_one ω.1, abs_rad_le_one ω.2]
      · rw [hMx_ne k hk1 ω, norm_zero]; norm_num
    · rw [show mbMxPrev s Nseq k = 0 from funext fun ω ↦ hMxPrev_eq k ω]; exact MemLp.zero
    · rw [show mbMy s Nseq k = 0 from funext fun ω ↦ hMy_eq k ω]; exact MemLp.zero
    · by_cases hk1 : k = 1
      · subst hk1; rw [show twoBitFiltration 1 = ⊥ from rfl, condExp_bot (mbMx s Nseq 1)]
        rw [show ∫ ω, mbMx s Nseq 1 ω ∂twoBitMeasure = 0 from by
          simp_rw [hMx_one]; rw [integral_twoBitMeasure]; simp [rad]; norm_num]
        exact EventuallyEq.rfl
      · rw [show mbMx s Nseq k = 0 from funext fun ω ↦ hMx_ne k hk1 ω, condExp_zero]
    · rw [show mbMxPrev s Nseq k = 0 from funext fun ω ↦ hMxPrev_eq k ω, condExp_zero]
    · rw [show mbMy s Nseq k = 0 from funext fun ω ↦ hMy_eq k ω, condExp_zero]
    · simp_rw [hMxPrev_eq, inner_zero_right]; exact condExp_zero.eventuallyEq
  have hint_mx1 : ∫ ω, ‖mbMx s Nseq 1 ω‖ ^ 2 ∂twoBitMeasure = 1 / 2 := by
    simp_rw [hMx_one, Real.norm_eq_abs, sq_abs]; rw [integral_twoBitMeasure]; simp [rad]; norm_num
  refine ⟨fun _ ↦ rfl, halg, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ EventuallyEq.rfl, fun _ _ ↦ EventuallyEq.rfl, ?_, ?_, ?_,
    hint_mx1, ?_⟩
  · exact fun k i ↦ MemLp.of_bound (StronglyMeasurable.of_discrete).aestronglyMeasurable (25 : ℝ)
      (ae_of_all twoBitMeasure fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [mbGxDraw]
        linarith [abs_add_le (mbX s Nseq k ω) (mbNoiseX k i.1 ω), hx_abs k ω,
          abs_mbNoiseX_le_one k i.1 ω])
  · exact fun k i ↦ MemLp.of_bound (StronglyMeasurable.of_discrete).aestronglyMeasurable (25 : ℝ)
      (ae_of_all twoBitMeasure fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hx_abs (k - 1) ω).trans (by norm_num))
  · exact fun k i ↦ MemLp.of_bound (StronglyMeasurable.of_discrete).aestronglyMeasurable (25 : ℝ)
      (ae_of_all twoBitMeasure fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hy_abs k ω).trans (by norm_num))
  · intro k i j hij
    by_cases hk1 : k = 1
    · subst hk1; rw [show twoBitFiltration 1 = ⊥ from rfl, condExp_bot _]
      rw [show ∫ ω, ⟪mbGxDraw s Nseq 1 i ω - mbX s Nseq 1 ω,
          mbGxDraw s Nseq 1 j ω - mbX s Nseq 1 ω⟫_ℝ ∂twoBitMeasure = 0 from by
        simp only [mbGxDraw, add_sub_cancel_left, RCLike.inner_apply, conj_trivial]
        have hi2 : i.1 < 2 := hN1 ▸ i.2; have hj2 : j.1 < 2 := hN1 ▸ j.2
        have hij' : i.1 ≠ j.1 := Fin.ext_iff.not.1 hij
        rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩; dsimp only at hi2 hj2 hij'
        interval_cases iv <;> interval_cases jv <;>
          first
          | exact (hij' rfl).elim
          | (rw [integral_twoBitMeasure]; simp [mbNoiseX, rad])]
      exact EventuallyEq.rfl
    · rw [show (fun ω ↦ ⟪mbGxDraw s Nseq k i ω - mbX s Nseq k ω,
          mbGxDraw s Nseq k j ω - mbX s Nseq k ω⟫_ℝ) = 0 from
        funext fun ω ↦ by simp [mbGxDraw, mbNoiseX_eq_zero_of_ne_one hk1], condExp_zero]
  · intro k i j _
    rw [show (fun ω ↦ ⟪mbGxPrevDraw s Nseq k i ω - mbX s Nseq (k - 1) ω,
        mbGxPrevDraw s Nseq k j ω - mbX s Nseq (k - 1) ω⟫_ℝ) = 0 from
      funext fun ω ↦ by simp [mbGxPrevDraw], condExp_zero]
  · intro k i j _
    rw [show (fun ω ↦ ⟪mbGyDraw s Nseq k i ω - mbY s Nseq k ω,
        mbGyDraw s Nseq k j ω - mbY s Nseq k ω⟫_ℝ) = 0 from
      funext fun ω ↦ by simp [mbGyDraw], condExp_zero]
  · intro k; by_cases hk1 : k = 1
    · subst hk1; rw [show twoBitFiltration 1 = ⊥ from rfl, condExp_bot _]
      exact ae_of_all twoBitMeasure fun _ ↦ by
        rw [integral_twoBitMeasure]
        simp [mbGxDraw, show ∀ ω, mbX s Nseq 1 ω = 1 from fun _ ↦ rfl, mbNoiseX, rad]; norm_num
    · rw [show mbGxDraw s Nseq k ⟨0, hN_pos k⟩ = mbX s Nseq k from
          funext fun ω ↦ by simp [mbGxDraw, mbNoiseX_eq_zero_of_ne_one hk1],
        condExp_of_stronglyMeasurable (twoBitFiltration.le k) (hsm_x k)
          (integrable_twoBitMeasure _)]
  · exact fun k ↦ (condExp_of_stronglyMeasurable (twoBitFiltration.le k)
      ((hsm_x (k - 1)).mono (twoBitFiltration.mono (Nat.sub_le k 1)))
        (integrable_twoBitMeasure _)).eventuallyEq
  · exact fun k ↦ (condExp_of_stronglyMeasurable (twoBitMidFiltration_le k) (hsm_y k)
      (integrable_twoBitMeasure _)).eventuallyEq
  · intro k i; rw [show (fun ω ↦ ‖mbGxDraw s Nseq k i ω - mbX s Nseq k ω‖ ^ 2) =
      fun ω ↦ ‖mbGxDraw s Nseq k ⟨0, hN_pos k⟩ ω - mbX s Nseq k ω‖ ^ 2 from funext fun ω ↦ by
        by_cases hk1 : k = 1
        · subst hk1; have hi2 : i.1 < 2 := hN1 ▸ i.2
          simp only [mbGxDraw, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
          rcases i with ⟨iv, _⟩; dsimp only at hi2; interval_cases iv <;> simp [mbNoiseX,
            rad_sq_eq_one]
        · simp [mbGxDraw, mbNoiseX_eq_zero_of_ne_one hk1]]
  · exact fun k ↦ condExp_le_const_twoBit (twoBitFiltration.le k) fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [mbGxDraw]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_add_le (mbX s Nseq k ω) (mbNoiseX k 0 ω), hx_abs k ω,
          abs_mbNoiseX_le_one k 0 ω]) 2
  · exact fun k ↦ condExp_le_const_twoBit (twoBitFiltration.le k) fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hx_abs (k - 1) ω).trans (by norm_num)) 2
  · exact fun k ↦ condExp_le_const_twoBit (twoBitFiltration.le k) fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hy_abs k ω).trans (by norm_num)) 2
  · exact fun ω ↦ ae_eq_to_forall_twoBit (by
      filter_upwards [condSqNorm_ae_eq_condExp (twoBitFiltration 1) twoBitMeasure (mbMx s Nseq 1),
        show twoBitMeasure[fun ω' ↦ ‖mbMx s Nseq 1 ω'‖ ^ 2 | twoBitFiltration 1] =ᵐ[twoBitMeasure]
          fun _ ↦ 1 / 2 by rw [show twoBitFiltration 1 = ⊥ from rfl, condExp_bot _, hint_mx1]]
        with ω' h1 h2; exact h1.trans h2) ω

private lemma poly_batch_le {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : q ≤ 3) :
    (k : ℝ) ^ q ≤ ((min (min (max 2 (k ^ 3)) (max 2 (k ^ 3))) (max 2 (k ^ 3)) : ℕ) : ℝ) := by
  simp only [min_self]
  have h1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ)) hq
  have h2 : (k : ℝ) ^ (3 : ℝ) = ((k ^ 3 : ℕ) : ℝ) := by
    calc (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ ((3 : ℕ) : ℝ) := by norm_num
      _ = (k : ℝ) ^ 3 := Real.rpow_natCast _ 3
      _ = ((k ^ 3 : ℕ) : ℝ) := by push_cast; rfl
  exact (h1.trans_eq h2).trans (Nat.cast_le.2 (le_max_right 2 (k ^ 3)))

/-- Unconditional, non-degenerate joint satisfiability witness on `Ω = Bool × Bool` with uniform
two-bit product coin measure `μ`, two-stage filtration `ℱ k ≤ 𝒢 k ≤ ℱ (k + 1)`, quadratic
objective `f z = z ^ 2 / 2` (`gradf = id`, `L = 1`, `α = 3`, minimizer `0 ∈ argminSet f`,
nontrivial initial iterate `x 0 ω = 1`), and nonzero independent Rademacher `±1` minibatch
gradient noise at step `k = 1` (`0 < G`, `∫ ω, ‖Mx 1 ω‖ ^ 2 ∂μ = 1 / 2`), jointly satisfying
all hypotheses of `minibatch_stoch_condSqNorm_bounds`, `stoch_obj_exp_rate_const_batch_inv_step`,
`stoch_obj_exp_rate_const_batch_accuracy` (with constant batch size `N = 2` and
`s k = s₀ / (k + 1)`), `stoch_minibatch_poly_regime_one_of_minibatch`, and
`stoch_minibatch_poly_regime_two_of_minibatch` (with `Nx k = NxPrev k = Ny k = max 2 (k ^ 3)`). -/
theorem minibatch_nonvacuity_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure[mΩ] Ω)
      (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω) (G : ℝ),
      let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2
      let gradf : ℝ → ℝ := id
      let L : ℝ := 1
      let α : ℝ := 3
      let xStar : ℝ := 0
      let s₀ : ℝ := 1 / 2
      let IsMBRun : (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℕ) →
          (ℕ → Ω → ℝ) → (ℕ → Ω → ℝ) → (ℕ → Ω → ℝ) → (ℕ → Ω → ℝ) → Prop :=
        fun s β Nseq x Mx MxPrev My ↦
          ∃ (y Gx GxPrev Gy : ℕ → Ω → ℝ) (gx gxPrev gy : ∀ k : ℕ, Fin (Nseq k) → Ω → ℝ)
            (hN : ∀ k : ℕ, 0 < Nseq k), (∀ ω, x 0 ω = 1) ∧
            IsStochIGAHD ℱ 𝒢 μ gradf x y Gx GxPrev Gy Mx MxPrev My s β α L ∧
            (∀ k ω, Gx k ω = miniBatchAvg (fun i ↦ gx k i ω) Finset.univ) ∧
            (∀ k ω, GxPrev k ω = miniBatchAvg (fun i ↦ gxPrev k i ω) Finset.univ) ∧
            (∀ k ω, Gy k ω = miniBatchAvg (fun i ↦ gy k i ω) Finset.univ) ∧
            (∀ k i, MemLp (gx k i) 2 μ) ∧ (∀ k i, MemLp (gxPrev k i) 2 μ) ∧
            (∀ k i, MemLp (gy k i) 2 μ) ∧
            (∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gx k i ω - gradf (x k ω),
              gx k j ω - gradf (x k ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0) ∧
            (∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gxPrev k i ω - gradf (x (k - 1) ω),
              gxPrev k j ω - gradf (x (k - 1) ω)⟫_ℝ | ℱ k] =ᵐ[μ] 0) ∧
            (∀ k i j, i ≠ j → μ[fun ω ↦ ⟪gy k i ω - gradf (y k ω),
              gy k j ω - gradf (y k ω)⟫_ℝ | 𝒢 k] =ᵐ[μ] 0) ∧
            (∀ k, μ[gx k ⟨0, hN k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x k ω)) ∧
            (∀ k, μ[gxPrev k ⟨0, hN k⟩ | ℱ k] =ᵐ[μ] fun ω ↦ gradf (x (k - 1) ω)) ∧
            (∀ k, μ[gy k ⟨0, hN k⟩ | 𝒢 k] =ᵐ[μ] fun ω ↦ gradf (y k ω)) ∧
            (∀ k i, μ[fun ω ↦ ‖gx k i ω - gradf (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
              μ[fun ω ↦ ‖gx k ⟨0, hN k⟩ ω - gradf (x k ω)‖ ^ 2 | ℱ k]) ∧
            (∀ k i, μ[fun ω ↦ ‖gxPrev k i ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
              μ[fun ω ↦ ‖gxPrev k ⟨0, hN k⟩ ω - gradf (x (k - 1) ω)‖ ^ 2 | ℱ k]) ∧
            (∀ k i, μ[fun ω ↦ ‖gy k i ω - gradf (y k ω)‖ ^ 2 | 𝒢 k] =ᵐ[μ]
              μ[fun ω ↦ ‖gy k ⟨0, hN k⟩ ω - gradf (y k ω)‖ ^ 2 | 𝒢 k]) ∧
            (∀ k, μ[fun ω ↦ ‖gx k ⟨0, hN k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2) ∧
            (∀ k, μ[fun ω ↦ ‖gxPrev k ⟨0, hN k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2) ∧
            (∀ k, μ[fun ω ↦ ‖gy k ⟨0, hN k⟩ ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ G ^ 2)
      IsProbabilityMeasure μ ∧ ConvexSmoothProblem f gradf L ∧ xStar ∈ argminSet f ∧ 0 < G ∧
      (∃ (x Mx MxPrev My : ℕ → Ω → ℝ),
        let s : ℕ → ℝ := fun k ↦ s₀ / ((k : ℝ) + 1)
        let β : ℕ → ℝ := fun k ↦ √(s k) / 4
        IsMBRun s β (fun _ ↦ 2) x Mx MxPrev My ∧
        (∀ k, ∫ ω, ‖Mx k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (2 : ℝ)) ∧
        (∀ k, ∫ ω, ‖MxPrev k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (2 : ℝ)) ∧
        (∀ k, ∫ ω, ‖My k ω‖ ^ 2 ∂μ ≤ G ^ 2 / (2 : ℝ)) ∧
        (∫ ω, ‖Mx 1 ω‖ ^ 2 ∂μ = 1 / 2) ∧ (∀ ω, condSqNorm (ℱ 1) μ (Mx 1) ω = 1 / 2) ∧
        (∃ ε > 0, 48 * s₀ * G ^ 2 / ε ≤ (2 : ℝ) ∧
          ∃ k₀ ≥ max (lyapStartIndex α) 3, ∀ k ≥ k₀, 8 * (α - 1) ^ 2 *
            (∫ ω, stochLyapV f gradf x s β α (f xStar) (lyapStartIndex α) ω ∂μ) /
            (s₀ * ε) ≤ (k : ℝ) ∧ ∫ ω, (f (x k ω) - f xStar) ∂μ ≤ ε)) ∧
      (∃ (x₁ Mx₁ MxPrev₁ My₁ : ℕ → Ω → ℝ),
        let ε₁ : ℝ := 1 / 2
        let s₁ : ℕ → ℝ := fun k ↦ s₀ / ((k : ℝ) + 1) ^ ε₁
        let β₁ : ℕ → ℝ := fun k ↦ √(s₁ k) / 4
        IsMBRun s₁ β₁ (fun k ↦ max 2 (k ^ 3)) x₁ Mx₁ MxPrev₁ My₁ ∧
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (3 - ε₁) ≤
          ((min (min (max 2 (k ^ 3)) (max 2 (k ^ 3))) (max 2 (k ^ 3)) : ℕ) : ℝ)) ∧
        (∫ ω, ‖Mx₁ 1 ω‖ ^ 2 ∂μ = 1 / 2) ∧
        Tendsto (fun k : ℕ ↦ ∫ ω, (f (x₁ k ω) - f xStar) ∂μ) atTop (𝓝 0)) ∧
      (∃ (x₂ Mx₂ MxPrev₂ My₂ : ℕ → Ω → ℝ),
        let δ₂ : ℝ := 0
        let ε₂ : ℝ := 1 / 2
        let s₂ : ℕ → ℝ := fun k ↦ s₀ / ((k : ℝ) + 1) ^ ((1 + ε₂) / 2)
        let β₂ : ℕ → ℝ := fun k ↦ √(s₂ k) / 4
        IsMBRun s₂ β₂ (fun k ↦ max 2 (k ^ 3)) x₂ Mx₂ MxPrev₂ My₂ ∧
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (2 - δ₂) ≤
          ((min (min (max 2 (k ^ 3)) (max 2 (k ^ 3))) (max 2 (k ^ 3)) : ℕ) : ℝ)) ∧
        (∫ ω, ‖Mx₂ 1 ω‖ ^ 2 ∂μ = 1 / 2) ∧
        Tendsto (fun k : ℕ ↦ ∫ ω, (f (x₂ k ω) - f xStar) ∂μ) atTop (𝓝 0)) := by
  have hprob_meas : IsProbabilityMeasure twoBitMeasure := isProbabilityMeasure_twoBitMeasure
  obtain ⟨_, _, hprob, _⟩ := trivialQuadInexactIGAHD
  have hxStar : (0 : ℝ) ∈ argminSet (fun z : ℝ ↦ z ^ 2 / 2) := by
    simp only [mem_argminSet_iff, isMinOn_iff]; intro z; norm_num; positivity
  refine ⟨Bool × Bool, inferInstance, twoBitMeasure, twoBitFiltration, twoBitMidFiltration, 25,
    hprob_meas, hprob, hxStar, by norm_num, ?_, ?_, ?_⟩
  · have hN_pos : ∀ _ : ℕ, 0 < (2 : ℕ) := fun _ ↦ by decide
    have hfam := minibatchQuadFamily_props 1 zero_le_one le_rfl (fun _ ↦ 2) hN_pos rfl
    simp only [Real.rpow_one] at hfam
    obtain ⟨hc1, hc2, hc3⟩ := minibatch_stoch_condSqNorm_bounds hprob hfam.halg hN_pos hN_pos hN_pos
      hfam.hGx hfam.hGxPrev hfam.hGy hfam.hgx_lp hfam.hgxPrev_lp hfam.hgy_lp hfam.horth_x
      hfam.horth_xPrev hfam.horth_y hfam.hunb_x hfam.hunb_xPrev hfam.hunb_y hfam.hident_x
      hfam.hident_xPrev hfam.hident_y hfam.hbound_x hfam.hbound_xPrev hfam.hbound_y
    have hMx : ∀ k, ∫ ω, ‖mbMx (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)) (fun _ ↦ 2) k ω‖ ^ 2
        ∂twoBitMeasure ≤ (25 : ℝ) ^ 2 / (2 : ℝ) :=
      fun k ↦ integral_norm_sq_le_of_condSqNorm_le (twoBitFiltration.le k) (hc1 k)
    have hMxPrev : ∀ k, ∫ ω, ‖mbMxPrev (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)) (fun _ ↦ 2) k ω‖ ^ 2
        ∂twoBitMeasure ≤ (25 : ℝ) ^ 2 / (2 : ℝ) :=
      fun k ↦ integral_norm_sq_le_of_condSqNorm_le (twoBitFiltration.le k) (hc2 k)
    have hMy : ∀ k, ∫ ω, ‖mbMy (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)) (fun _ ↦ 2) k ω‖ ^ 2
        ∂twoBitMeasure ≤ (25 : ℝ) ^ 2 / (2 : ℝ) :=
      fun k ↦ integral_norm_sq_le_of_condSqNorm_le (twoBitFiltration.le k) (hc3 k)
    refine ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, hN_pos, hfam.hx0, hfam.halg, hfam.hGx, hfam.hGxPrev,
      hfam.hGy, hfam.hgx_lp, hfam.hgxPrev_lp, hfam.hgy_lp, hfam.horth_x, hfam.horth_xPrev,
      hfam.horth_y, hfam.hunb_x, hfam.hunb_xPrev, hfam.hunb_y, hfam.hident_x, hfam.hident_xPrev,
      hfam.hident_y, hfam.hbound_x, hfam.hbound_xPrev, hfam.hbound_y⟩,
      hMx, hMxPrev, hMy, hfam.hint_mx1, hfam.hcsq_mx1, ?_⟩
    let ε : ℝ := 12 * (25 : ℝ) ^ 2
    have hε : 0 < ε := by norm_num [ε]
    have hN_eps : 48 * (1 / 2 : ℝ) * (25 : ℝ) ^ 2 / ε ≤ (2 : ℝ) := by norm_num [ε]
    let V₀ : ℝ := ∫ ω, stochLyapV (fun z : ℝ ↦ z ^ 2 / 2) id
      (mbX (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1)) (fun _ ↦ 2))
      (fun k ↦ (1 / 2 : ℝ) / ((k : ℝ) + 1))
      (fun k ↦ √((1 / 2 : ℝ) / ((k : ℝ) + 1)) / 4) 3 ((0 : ℝ) ^ 2 / 2)
      (lyapStartIndex 3) ω ∂twoBitMeasure
    let k₀ : ℕ := max (max (lyapStartIndex 3) 3)
      (Nat.ceil (8 * ((3 : ℝ) - 1) ^ 2 * V₀ / ((1 / 2 : ℝ) * ε)))
    refine ⟨ε, hε, hN_eps, k₀, le_max_left _ _, fun k hk ↦ ?_⟩
    have hk_eps : 8 * ((3 : ℝ) - 1) ^ 2 * V₀ / ((1 / 2 : ℝ) * ε) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hk))
    exact ⟨hk_eps, stoch_obj_exp_rate_const_batch_accuracy hprob hfam.halg hxStar (N := 2)
      (by decide) (G := 25) hMx hMxPrev hMy (s₀ := 1 / 2) (by norm_num) (fun _ ↦ rfl) hε
      hN_eps ((le_max_left _ _).trans hk) hk_eps⟩
  · let N₁ : ℕ → ℕ := fun k ↦ max 2 (k ^ 3)
    have hN₁ : ∀ k : ℕ, 0 < N₁ k := fun k ↦ lt_of_lt_of_le (by decide) (le_max_left 2 _)
    have hfam := minibatchQuadFamily_props (1 / 2) (by norm_num) (by norm_num) N₁ hN₁ (by decide)
    have hbatch : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (3 - (1 / 2 : ℝ)) ≤
        ((min (min (N₁ k) (N₁ k)) (N₁ k) : ℕ) : ℝ) := fun k hk ↦ poly_batch_le hk (by norm_num)
    obtain ⟨_, _, _, _, htend, _⟩ := stoch_minibatch_poly_regime_one_of_minibatch hprob hfam.halg
      hxStar (s₀ := 1 / 2) (by norm_num) (ε := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ rfl)
      hN₁ hN₁ hN₁ hbatch hfam.hGx hfam.hGxPrev hfam.hGy hfam.hgx_lp hfam.hgxPrev_lp hfam.hgy_lp
      hfam.horth_x hfam.horth_xPrev hfam.horth_y hfam.hunb_x hfam.hunb_xPrev hfam.hunb_y
      hfam.hident_x hfam.hident_xPrev hfam.hident_y (G := 25) hfam.hbound_x hfam.hbound_xPrev
      hfam.hbound_y
    exact ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, hN₁, hfam.hx0, hfam.halg, hfam.hGx, hfam.hGxPrev,
      hfam.hGy, hfam.hgx_lp, hfam.hgxPrev_lp, hfam.hgy_lp, hfam.horth_x, hfam.horth_xPrev,
      hfam.horth_y, hfam.hunb_x, hfam.hunb_xPrev, hfam.hunb_y, hfam.hident_x, hfam.hident_xPrev,
      hfam.hident_y, hfam.hbound_x, hfam.hbound_xPrev, hfam.hbound_y⟩,
      hbatch, hfam.hint_mx1, htend⟩
  · let N₂ : ℕ → ℕ := fun k ↦ max 2 (k ^ 3)
    have hN₂ : ∀ k : ℕ, 0 < N₂ k := fun k ↦ lt_of_lt_of_le (by decide) (le_max_left 2 _)
    have hfam := minibatchQuadFamily_props ((1 + (1 / 2 : ℝ)) / 2) (by norm_num) (by norm_num)
      N₂ hN₂ (by decide)
    have hbatch : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ^ (2 - (0 : ℝ)) ≤
        ((min (min (N₂ k) (N₂ k)) (N₂ k) : ℕ) : ℝ) := fun k hk ↦ poly_batch_le hk (by norm_num)
    obtain ⟨_, _, _, _, htend, _⟩ := stoch_minibatch_poly_regime_two_of_minibatch hprob hfam.halg
      hxStar (s₀ := 1 / 2) (by norm_num) (δ := 0) (by norm_num) (ε := 1 / 2) (by norm_num)
      (by norm_num) (fun _ ↦ rfl) hN₂ hN₂ hN₂ hbatch hfam.hGx hfam.hGxPrev hfam.hGy hfam.hgx_lp
      hfam.hgxPrev_lp hfam.hgy_lp hfam.horth_x hfam.horth_xPrev hfam.horth_y hfam.hunb_x
      hfam.hunb_xPrev hfam.hunb_y hfam.hident_x hfam.hident_xPrev hfam.hident_y (G := 25)
      hfam.hbound_x hfam.hbound_xPrev hfam.hbound_y
    exact ⟨_, _, _, _, ⟨_, _, _, _, _, _, _, hN₂, hfam.hx0, hfam.halg, hfam.hGx, hfam.hGxPrev,
      hfam.hGy, hfam.hgx_lp, hfam.hgxPrev_lp, hfam.hgy_lp, hfam.horth_x, hfam.horth_xPrev,
      hfam.horth_y, hfam.hunb_x, hfam.hunb_xPrev, hfam.hunb_y, hfam.hident_x, hfam.hident_xPrev,
      hfam.hident_y, hfam.hbound_x, hfam.hbound_xPrev, hfam.hbound_y⟩,
      hbatch, hfam.hint_mx1, htend⟩

end MinibatchNonVacuityWitness

end Papers.arxiv_2509_19561

end
