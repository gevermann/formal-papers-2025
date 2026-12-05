module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.ErrataBase

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Odd-Step Funnel Gain and Predicted Trajectory for Counterexample 2

Constructs the admissible odd-step funnel gain functions `αOdd k` (`k : ℕ`) and predicted
trajectories `yOdd k` on `[0, 2]` driving the state norm ratio from `rLowO k` up to `rTopO k`
over `[1 - δO k, 1]`, yielding `yOdd k 0 = vec1 (ηSeq k / 2)`, `yOdd k 1 = vec1 (1 / 2)`,
the cost bound `mpfcCost_yOdd_le`, and the exact shifted cost `mpfcCost_yOdd_shift`.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section Counterexample2Odd

private noncomputable def sawInvO (n : ℕ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 4 * (n : ℝ) + 4 + y / sawAmp n else 4 * (n : ℝ) + 4 + y / sawAmp (n + 1)

private lemma continuous_sawInvO (n : ℕ) : Continuous (sawInvO n) := by
  have heq : sawInvO n = fun y ↦ if y ≤ 0 then 4 * (n : ℝ) + 4 + y / sawAmp n
      else 4 * (n : ℝ) + 4 + y / sawAmp (n + 1) := rfl
  rw [heq]
  exact Continuous.if_le (continuous_const.add (continuous_id.div_const _))
    (continuous_const.add (continuous_id.div_const _)) continuous_id continuous_const
    fun y hy ↦ by rw [hy]; ring

private lemma strictMono_sawInvO (n : ℕ) : StrictMono (sawInvO n) := by
  have ha0 := sawAmp_pos n; have ha1 := sawAmp_pos (n + 1)
  intro x y hxy; dsimp only [sawInvO]
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
    exact add_lt_add_right (div_lt_div_of_pos_right hxy ha0) _
  · push Not at hy
    rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim]
    have h1 : x / sawAmp n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx ha0.le
    have h2 : 0 < y / sawAmp (n + 1) := div_pos hy ha1
    linarith
  · push Not at hx; linarith
  · push Not at hx hy
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim]
    exact add_lt_add_right (div_lt_div_of_pos_right hxy ha1) _

private lemma sawInvO_neg_amp (n : ℕ) : sawInvO n (-sawAmp n) = 4 * (n : ℝ) + 3 := by
  have ha := sawAmp_pos n; dsimp only [sawInvO]
  rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim, neg_div, div_self ha.ne']; ring

private lemma sawtoothN_sawInvO {n : ℕ} {y : ℝ} (hlo : -sawAmp n ≤ y) (hhi : y ≤ sawAmp (n + 1)) :
    sawtoothN (sawInvO n y) = y := by
  have ha0 := sawAmp_pos n; have ha1 := sawAmp_pos (n + 1)
  dsimp only [sawInvO]
  rcases le_or_gt y 0 with hy | hy
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
    have hd1 : -1 ≤ y / sawAmp n := (le_div_iff₀ ha0).mpr (by linarith)
    have hd2 : y / sawAmp n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy ha0.le
    rw [sawtoothN_leg4 (by linarith) (by linarith)]; field_simp [ha0.ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim]
    have hd1 : 0 ≤ y / sawAmp (n + 1) := div_nonneg hy.le ha1.le
    have hd2 : y / sawAmp (n + 1) ≤ 1 := (div_le_one ha1).mpr hhi
    have hcast : 4 * ((n + 1 : ℕ) : ℝ) = 4 * (n : ℝ) + 4 := by push_cast; ring
    rw [sawtoothN_leg1 (n := n + 1) (by linarith) (by linarith), hcast]
    field_simp [ha1.ne']; ring

private noncomputable def uO₁ (k : ℕ) (s : ℝ) : ℝ :=
  δO k * Real.sqrt (Real.log (s / (rLowO k) ^ 2) / (4 * LO k))

private noncomputable def gO₁ (k : ℕ) (s : ℝ) : ℝ :=
  cOdd k - cOdd k * (1 + δO k - uO₁ k s) * ((2 * κO k / δO k) * uO₁ k s)

private noncomputable def fO₁ (k : ℕ) (s : ℝ) : ℝ :=
  4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) + 2 - gO₁ k s / sawAmp (3 * (k + 1) + 1)

private noncomputable def vO₂ (k : ℕ) (s : ℝ) : ℝ :=
  δO k * Real.sqrt (Real.log ((rTopO k) ^ 2 / s) / (4 * LO k))

private noncomputable def gO₂ (k : ℕ) (s : ℝ) : ℝ :=
  cOdd k - cOdd k * (1 + vO₂ k s) * ((2 * κO k / δO k) * vO₂ k s)

private noncomputable def fO₂ (k : ℕ) (s : ℝ) : ℝ :=
  sawInvO (3 * (k + 1) + 1) (gO₂ k s)

private lemma uO₁_left (k : ℕ) : uO₁ k ((rLowO k) ^ 2) = 0 := by
  dsimp only [uO₁]
  rw [div_self (pow_ne_zero 2 (rO_chain k).1.ne'), Real.log_one, zero_div, Real.sqrt_zero,
    mul_zero]

private lemma uO₁_right (k : ℕ) : uO₁ k ((rMidO k) ^ 2) = δO k / 2 := by
  have hrL : rLowO k ≠ 0 := (rO_chain k).1.ne'
  have hLO : LO k ≠ 0 := by linarith [(LO_bounds k).1]
  have hq : (rMidO k) ^ 2 / (rLowO k) ^ 2 = Real.exp (LO k) := by
    rw [rMidO_apply, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hrL), ← Real.exp_nat_mul]
    congr 1; ring
  dsimp only [uO₁]; rw [hq, Real.log_exp,
    show LO k / (4 * LO k) = (1 / 2 : ℝ) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by norm_num)]
  ring

private lemma vO₂_left (k : ℕ) : vO₂ k ((rMidO k) ^ 2) = δO k / 2 := by
  have hrL : rLowO k ≠ 0 := (rO_chain k).1.ne'
  have hLO : LO k ≠ 0 := by linarith [(LO_bounds k).1]
  have hq : (rTopO k) ^ 2 / (rMidO k) ^ 2 = Real.exp (LO k) := by
    rw [rTopO_eq_rLowO_mul, rMidO_apply, mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hrL), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_sub]
    congr 1; ring
  dsimp only [vO₂]; rw [hq, Real.log_exp,
    show LO k / (4 * LO k) = (1 / 2 : ℝ) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by norm_num)]
  ring

private lemma vO₂_right (k : ℕ) : vO₂ k ((rTopO k) ^ 2) = 0 := by
  have hrT : rTopO k ≠ 0 := ((rO_chain k).1.trans ((rO_chain k).2.1.trans (rO_chain k).2.2.1)).ne'
  dsimp only [vO₂]
  rw [div_self (pow_ne_zero 2 hrT), Real.log_one, zero_div, Real.sqrt_zero, mul_zero]

private lemma gO_trough_eq (k : ℕ) :
    cOdd k - cOdd k * (1 + δO k / 2) * ((2 * κO k / δO k) * (δO k / 2)) =
      -sawAmp (3 * (k + 1) + 1) := by
  have hden := (δO_bounds k).1.ne'; have hδ := (δO_bounds k).2.1.ne'
  have hc : cOdd k ≠ 0 := by linarith [(cOdd_bounds k).1]
  have hLO : LO k ≠ 0 := by linarith [(LO_bounds k).1]
  rw [κO_apply, δO_apply]; field_simp; ring

private lemma uO₁_bounds (k : ℕ) :
    ContinuousOn (uO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) ∧
    StrictMonoOn (uO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) ∧
    ∀ s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2), 0 ≤ uO₁ k s ∧ uO₁ k s ≤ δO k / 2 := by
  have hcont : ContinuousOn (uO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :=
    continuousOn_logSqrt_div (sq_pos_of_pos (rO_chain k).1)
  have hmono : StrictMonoOn (uO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :=
    strictMonoOn_logSqrt_div (sq_pos_of_pos (rO_chain k).1) (δO_bounds k).2.1
      (by linarith [(LO_bounds k).1])
  have hsq : (rLowO k) ^ 2 ≤ (rMidO k) ^ 2 :=
    sq_le_sq' (by linarith [(rO_chain k).1, (rO_chain k).2.1]) (rO_chain k).2.1.le
  refine ⟨hcont, hmono, fun s hs ↦ ?_⟩
  rw [← uO₁_left k, ← uO₁_right k]
  exact ⟨hmono.monotoneOn ⟨le_rfl, hsq⟩ hs hs.1, hmono.monotoneOn hs ⟨hsq, le_rfl⟩ hs.2⟩

private lemma vO₂_bounds (k : ℕ) :
    ContinuousOn (vO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) ∧
    StrictAntiOn (vO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) ∧
    ∀ s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2), 0 ≤ vO₂ k s ∧ vO₂ k s ≤ δO k / 2 := by
  have hm := (rO_chain k).1.trans (rO_chain k).2.1; have hrT := hm.trans (rO_chain k).2.2.1
  have hcont : ContinuousOn (vO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :=
    continuousOn_logSqrt_div_left (sq_pos_of_pos hm)
  have hanti : StrictAntiOn (vO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :=
    strictAntiOn_logSqrt_div_left (sq_pos_of_pos hm) (sq_pos_of_pos hrT) (δO_bounds k).2.1
      (by linarith [(LO_bounds k).1])
  have hsq : (rMidO k) ^ 2 ≤ (rTopO k) ^ 2 :=
    sq_le_sq' (by linarith [hm, hrT]) (rO_chain k).2.2.1.le
  refine ⟨hcont, hanti, fun s hs ↦ ?_⟩
  rw [← vO₂_right k, ← vO₂_left k]
  exact ⟨hanti.antitoneOn hs ⟨hsq, le_rfl⟩ hs.2, hanti.antitoneOn ⟨le_rfl, hsq⟩ hs hs.1⟩

private lemma gO₁_props (k : ℕ) :
    ContinuousOn (gO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) ∧
    StrictAntiOn (gO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) ∧
    gO₁ k ((rLowO k) ^ 2) = cOdd k ∧ gO₁ k ((rMidO k) ^ 2) = -sawAmp (3 * (k + 1) + 1) ∧
    ∀ s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2),
      -sawAmp (3 * (k + 1) + 1) ≤ gO₁ k s ∧ gO₁ k s ≤ cOdd k := by
  obtain ⟨hc, hm, hbd⟩ := uO₁_bounds k
  have hcont : ContinuousOn (gO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :=
    continuousOn_const.sub ((continuousOn_const.mul (continuousOn_const.sub hc)).mul
      (continuousOn_const.mul hc))
  have hanti : StrictAntiOn (gO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) := by
    intro x hx y hy hxy
    have hux := hbd x hx; have huy := hbd y hy; have hlt := hm hx hy hxy
    have hδ := δO_bounds k; have hLO := (LO_bounds k).1
    have hκ : 0 < κO k := by rw [κO_apply]; exact div_pos (by linarith) hδ.2.1
    have hcoeff : 0 < cOdd k * (2 * κO k / δO k) :=
      mul_pos (by linarith [(cOdd_bounds k).1]) (div_pos (by linarith) hδ.2.1)
    have hdiff : (1 + δO k - uO₁ k y) * uO₁ k y - (1 + δO k - uO₁ k x) * uO₁ k x =
        (uO₁ k y - uO₁ k x) * (1 + δO k - uO₁ k x - uO₁ k y) := by ring
    have hpos : 0 < (uO₁ k y - uO₁ k x) * (1 + δO k - uO₁ k x - uO₁ k y) :=
      mul_pos (by linarith) (by linarith)
    dsimp only [gO₁]; nlinarith
  have hleft : gO₁ k ((rLowO k) ^ 2) = cOdd k := by dsimp only [gO₁]; rw [uO₁_left]; ring
  have hright : gO₁ k ((rMidO k) ^ 2) = -sawAmp (3 * (k + 1) + 1) := by
    dsimp only [gO₁]; rw [uO₁_right]; convert gO_trough_eq k using 2; ring
  have hsq : (rLowO k) ^ 2 ≤ (rMidO k) ^ 2 :=
    sq_le_sq' (by linarith [(rO_chain k).1, (rO_chain k).2.1]) (rO_chain k).2.1.le
  refine ⟨hcont, hanti, hleft, hright, fun s hs ↦ ?_⟩
  rw [← hright, ← hleft]
  exact ⟨hanti.antitoneOn hs ⟨hsq, le_rfl⟩ hs.2, hanti.antitoneOn ⟨le_rfl, hsq⟩ hs hs.1⟩

private lemma gO₂_props (k : ℕ) :
    ContinuousOn (gO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) ∧
    StrictMonoOn (gO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) ∧
    gO₂ k ((rMidO k) ^ 2) = -sawAmp (3 * (k + 1) + 1) ∧ gO₂ k ((rTopO k) ^ 2) = cOdd k ∧
    ∀ s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2),
      -sawAmp (3 * (k + 1) + 1) ≤ gO₂ k s ∧ gO₂ k s ≤ cOdd k := by
  obtain ⟨hc, ha, hbd⟩ := vO₂_bounds k
  have hcont : ContinuousOn (gO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :=
    continuousOn_const.sub ((continuousOn_const.mul (continuousOn_const.add hc)).mul
      (continuousOn_const.mul hc))
  have hmono : StrictMonoOn (gO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) := by
    intro x hx y hy hxy
    have hux := hbd x hx; have huy := hbd y hy; have hlt := ha hx hy hxy
    have hδ := δO_bounds k; have hLO := (LO_bounds k).1
    have hκ : 0 < κO k := by rw [κO_apply]; exact div_pos (by linarith) hδ.2.1
    have hcoeff : 0 < cOdd k * (2 * κO k / δO k) :=
      mul_pos (by linarith [(cOdd_bounds k).1]) (div_pos (by linarith) hδ.2.1)
    have hdiff : (1 + vO₂ k x) * vO₂ k x - (1 + vO₂ k y) * vO₂ k y =
        (vO₂ k x - vO₂ k y) * (1 + vO₂ k x + vO₂ k y) := by ring
    have hpos : 0 < (vO₂ k x - vO₂ k y) * (1 + vO₂ k x + vO₂ k y) :=
      mul_pos (by linarith) (by linarith)
    dsimp only [gO₂]; nlinarith
  have hleft : gO₂ k ((rMidO k) ^ 2) = -sawAmp (3 * (k + 1) + 1) := by
    dsimp only [gO₂]; rw [vO₂_left]; exact gO_trough_eq k
  have hright : gO₂ k ((rTopO k) ^ 2) = cOdd k := by dsimp only [gO₂]; rw [vO₂_right]; ring
  have hsq : (rMidO k) ^ 2 ≤ (rTopO k) ^ 2 :=
    sq_le_sq' (by linarith [(rO_chain k).1, (rO_chain k).2.1, (rO_chain k).2.2.1])
      (rO_chain k).2.2.1.le
  refine ⟨hcont, hmono, hleft, hright, fun s hs ↦ ?_⟩
  rw [← hleft, ← hright]
  exact ⟨hmono.monotoneOn ⟨le_rfl, hsq⟩ hs hs.1, hmono.monotoneOn hs ⟨hsq, le_rfl⟩ hs.2⟩

/-- Admissible funnel gain function `αOdd k : [0, 1) → [2 * cOdd k, ∞)` tailored for the
odd MPFC step `2k + 1`. -/
noncomputable def αOdd (k : ℕ) (s : ℝ) : ℝ :=
  if s ≤ (rLowO k) ^ 2 then
    2 * cOdd k + (fO₁ k ((rLowO k) ^ 2) - 2 * cOdd k) * (s / (rLowO k) ^ 2)
  else if s ≤ (rMidO k) ^ 2 then fO₁ k s
  else if s ≤ (rTopO k) ^ 2 then fO₂ k s
  else fO₂ k ((rTopO k) ^ 2) + (s - (rTopO k) ^ 2) / (1 - s)

/-- `αOdd k` is an admissible funnel gain for `cOdd k`. -/
theorem isAdmissibleAlpha_odd (k : ℕ) : IsAdmissibleAlpha (cOdd k) (αOdd k) := by
  have hr := rO_chain k; have ha := sawAmp_pos (3 * (k + 1) + 1); have hc := cOdd_bounds k
  have hs0 : 0 < (rLowO k) ^ 2 := sq_pos_of_pos hr.1
  have hs12 : (rLowO k) ^ 2 < (rMidO k) ^ 2 := sq_lt_sq' (by linarith) hr.2.1
  have hs23 : (rMidO k) ^ 2 < (rTopO k) ^ 2 := sq_lt_sq' (by linarith) hr.2.2.1
  have hs3 : (rTopO k) ^ 2 < 1 := by nlinarith [hr.2.2.2]
  obtain ⟨hc1, ha1, hl1, hr1, _⟩ := gO₁_props k; obtain ⟨hc2, hm2, hl2, _, _⟩ := gO₂_props k
  have hsaw_ge : (1000 : ℝ) ≤ sawAmp (3 * (k + 1) + 1) := by
    rw [sawAmp_apply]; have : (1 : ℝ) ≤ (16 : ℝ) ^ (3 * (k + 1) + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hdiv1 : cOdd k / sawAmp (3 * (k + 1) + 1) ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hp1 : 2 * cOdd k < fO₁ k ((rLowO k) ^ 2) := by
    dsimp only [fO₁]; rw [hl1]
    have : (16 : ℝ) ≤ 4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hf1c : ContinuousOn (fO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :=
    continuousOn_const.sub (hc1.div_const _)
  have hf1m : StrictMonoOn (fO₁ k) (Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) := fun _ hx _ hy hxy ↦
    by dsimp only [fO₁]; exact sub_lt_sub_left (div_lt_div_of_pos_right (ha1 hx hy hxy) ha) _
  have hf2c : ContinuousOn (fO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :=
    (continuous_sawInvO _).continuousOn.comp hc2 (fun _ _ ↦ mem_univ _)
  have hf2m : StrictMonoOn (fO₂ k) (Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) := fun _ hx _ hy hxy ↦
    strictMono_sawInvO _ (hm2 hx hy hxy)
  have h12 : fO₁ k ((rMidO k) ^ 2) = fO₂ k ((rMidO k) ^ 2) := by
    dsimp only [fO₁, fO₂]; rw [hr1, hl2, neg_div, div_self ha.ne', sawInvO_neg_amp]; ring
  exact isAdmissibleAlpha_of_mid_pieces hs0 hs12 hs23 hs3 hp1 hf1c hf1m hf2c hf2m rfl h12 rfl

private lemma αOdd_eq_fO₁ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :
    αOdd k s = fO₁ k s := by
  dsimp only [αOdd]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
      div_self (sq_pos_of_pos (rO_chain k).1).ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]

private lemma αOdd_eq_fO₂ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :
    αOdd k s = fO₂ k s := by
  have hr := rO_chain k
  have h12 : (rLowO k) ^ 2 < (rMidO k) ^ 2 := sq_lt_sq' (by linarith) hr.2.1
  dsimp only [αOdd]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (h12.trans_le hs.1) h).elim]
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    obtain ⟨_, _, _, hr1, _⟩ := gO₁_props k; obtain ⟨_, _, hl2, _, _⟩ := gO₂_props k
    dsimp only [fO₁, fO₂]; rw [hr1, hl2, neg_div, div_self (sawAmp_pos _).ne', sawInvO_neg_amp]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]

private lemma sawtoothN_fO₁ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2)) :
    sawtoothN (fO₁ k s) = gO₁ k s := by
  obtain ⟨_, _, _, _, hbd⟩ := gO₁_props k
  have hgb := hbd s hs; have hc := cOdd_bounds k; have ha := sawAmp_pos (3 * (k + 1) + 1)
  have hsaw_ge : (1000 : ℝ) ≤ sawAmp (3 * (k + 1) + 1) := by
    rw [sawAmp_apply]; have : (1 : ℝ) ≤ (16 : ℝ) ^ (3 * (k + 1) + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hle_amp : gO₁ k s ≤ sawAmp (3 * (k + 1) + 1) := by linarith
  rcases le_or_gt 0 (gO₁ k s) with hg | hg
  · have h1 : 4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) + 1 ≤ fO₁ k s := by
      dsimp only [fO₁]; linarith [(div_le_one ha).mpr hle_amp]
    have h2 : fO₁ k s ≤ 4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) + 2 := by
      dsimp only [fO₁]; linarith [div_nonneg hg ha.le]
    rw [sawtoothN_leg2 h1 h2]; dsimp only [fO₁]; field_simp [ha.ne']; ring
  · have h1 : 4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) + 2 ≤ fO₁ k s := by
      dsimp only [fO₁]; linarith [div_nonpos_of_nonpos_of_nonneg hg.le ha.le]
    have h2 : fO₁ k s ≤ 4 * ((3 * (k + 1) + 1 : ℕ) : ℝ) + 3 := by
      have hdiv : -1 ≤ gO₁ k s / sawAmp (3 * (k + 1) + 1) := (le_div_iff₀ ha).mpr (by linarith)
      dsimp only [fO₁]; linarith
    rw [sawtoothN_leg3 h1 h2]; dsimp only [fO₁]; field_simp [ha.ne']; ring

private lemma sawtoothN_fO₂ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2)) :
    sawtoothN (fO₂ k s) = gO₂ k s := by
  obtain ⟨_, _, _, _, hbd⟩ := gO₂_props k
  have hgb := hbd s hs; have hc := cOdd_bounds k
  have hsaw_ge : (1000 : ℝ) ≤ sawAmp (3 * (k + 1) + 1 + 1) := by
    rw [sawAmp_apply]
    have : (1 : ℝ) ≤ (16 : ℝ) ^ (3 * (k + 1) + 1 + 1) := one_le_pow₀ (by norm_num)
    linarith
  dsimp only [fO₂]
  exact sawtoothN_sawInvO hgb.1 (by linarith)

private noncomputable def wO (k : ℕ) (τ : ℝ) : ℝ := tentInt (1 - δO k) 1 (κO k) τ
private noncomputable def wO' (k : ℕ) (τ : ℝ) : ℝ := tentDeriv (1 - δO k) 1 (κO k) τ

private noncomputable def yOddScalar (k : ℕ) (τ : ℝ) : ℝ :=
  rLowO k * Real.exp (wO k τ) * (cOdd k * (2 - τ))

/-- Predicted MPFC trajectory `yOdd k : [0, 2] → StateVec 1` at odd step `2k + 1`. -/
noncomputable def yOdd (k : ℕ) (τ : ℝ) : StateVec 1 := vec1 (yOddScalar k τ)

/-- `yOdd k` is a genuine predicted funnel solution on `[0, 2]` with `(cOdd k, 2)`. -/
theorem isPredictedFunnelSol_odd (k : ℕ) :
    IsPredictedFunnelSol negInputSystem (αOdd k) sawtoothN (cOdd k) 2 2
      (yOdd k 0) (yOdd k) := by
  have hc := (cOdd_bounds k).1; have hδ := δO_bounds k; have hLO := (LO_bounds k).1
  have hη := ηSeq_le k; have hδ_lt1 : δO k < 1 := by linarith
  have hab : 1 - δO k < 1 := by linarith
  have hr := rO_chain k; have hrL : 0 < rLowO k := hr.1
  have hrT : 0 < rTopO k := hr.1.trans (hr.2.1.trans hr.2.2.1)
  have hκ_nn : 0 ≤ κO k := by rw [κO_apply]; exact (div_pos (by linarith) hδ.2.1).le
  have hκ_prod : κO k * δO k / 2 = LO k := κO_mul_δO_div_two k
  have hsub_ab : 1 - (1 - δO k) = δO k := by ring
  have hmid_ab : ((1 - δO k) + 1) / 2 = 1 - δO k / 2 := by ring
  have hw'_cont : Continuous (wO' k) := continuous_tentDeriv (1 - δO k) 1 (κO k) hab
  have hw_deriv : ∀ τ, HasDerivAt (wO k) (wO' k τ) τ := fun τ ↦ hasDerivAt_tentInt hab τ
  refine isPredictedFunnelSol_negInput_of_scalar (by linarith) hrL hw'_cont hw_deriv
    (fun τ _ ↦ ?_) (fun τ _ ↦ ?_)
  · have htb := tentInt_bounds (τ := τ) hab hκ_nn
    have hw_le : wO k τ ≤ LO k := by dsimp only [wO]; rw [hsub_ab] at htb; linarith [htb.2]
    have hexp : Real.exp (wO k τ) ≤ Real.exp (LO k) := Real.exp_le_exp.mpr hw_le
    have hmul : rLowO k * Real.exp (wO k τ) ≤ rTopO k := by
      rw [rTopO_eq_rLowO_mul]; exact mul_le_mul_of_nonneg_left hexp hrL.le
    linarith [hr.2.2.2]
  · let r := rLowO k * Real.exp (wO k τ); let s := r ^ 2
    have htb := tentInt_bounds (τ := τ) hab hκ_nn
    have hw_lo : 0 ≤ wO k τ := htb.1
    have hw_hi : wO k τ ≤ LO k := by dsimp only [wO]; rw [hsub_ab] at htb; linarith [htb.2]
    rcases le_or_gt τ (1 - δO k) with h0 | h0
    · have hw_eq : wO k τ = 0 := tentInt_eq_zero_of_le h0
      have hw'_eq : wO' k τ = 0 := tentDeriv_eq_zero_of_le h0
      have hr_eq : r = rLowO k := by dsimp only [r]; rw [hw_eq, Real.exp_zero, mul_one]
      have hs_mem : s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2) :=
        ⟨by dsimp only [s]; rw [hr_eq], by
          dsimp only [s]; rw [hr_eq]; exact sq_le_sq' (by linarith [hr.1, hr.2.1]) hr.2.1.le⟩
      rw [show (rLowO k * Real.exp (wO k τ)) ^ 2 = s from rfl, αOdd_eq_fO₁ hs_mem,
        sawtoothN_fO₁ hs_mem]
      dsimp only [s]; rw [hr_eq, (gO₁_props k).2.2.1, hw'_eq]; ring
    · rcases le_or_gt τ (1 - δO k / 2) with h1 | h1
      · have htint : wO k τ = (κO k / δO k) * (τ - (1 - δO k)) ^ 2 := by
          dsimp only [wO]; rw [tentInt_eq_left_of_mem h0.le (by linarith), hsub_ab]
        have htder : wO' k τ = (2 * κO k / δO k) * (τ - (1 - δO k)) := by
          dsimp only [wO']; rw [tentDeriv_eq_left_of_mem h0.le (by linarith), hsub_ab]
        have hw_mid : wO k τ ≤ LO k / 2 := by
          have hsq : (τ - (1 - δO k)) ^ 2 ≤ (δO k / 2) ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ_nn hδ.2.1.le)
          have hcalc : (κO k / δO k) * (δO k / 2) ^ 2 = LO k / 2 := by
            rw [κO_apply]; field_simp [hδ.2.1.ne']
          rw [htint]; linarith
        have hr_lo : rLowO k ≤ r := by
          dsimp only [r]; exact le_mul_of_one_le_right hrL.le (Real.one_le_exp hw_lo)
        have hr_hi : r ≤ rMidO k := by
          dsimp only [r]; rw [rMidO_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_mid) hrL.le
        have hs_mem : s ∈ Icc ((rLowO k) ^ 2) ((rMidO k) ^ 2) :=
          ⟨sq_le_sq' (by linarith [hr.1]) hr_lo, sq_le_sq' (by linarith [hr.1]) hr_hi⟩
        rw [show (rLowO k * Real.exp (wO k τ)) ^ 2 = s from rfl, αOdd_eq_fO₁ hs_mem,
          sawtoothN_fO₁ hs_mem]
        have hrat : s / (rLowO k) ^ 2 = Real.exp (2 * wO k τ) := by
          dsimp only [s, r]; rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hrL.ne'),
            ← Real.exp_nat_mul]; push_cast; rfl
        have hu1 : uO₁ k s = τ - (1 - δO k) := by
          dsimp only [uO₁]; rw [hrat, Real.log_exp]
          have hsq : 2 * wO k τ / (4 * LO k) = ((τ - (1 - δO k)) / δO k) ^ 2 := by
            rw [htint, κO_apply]; field_simp [hδ.2.1.ne', hLO.ne']; ring
          rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hδ.2.1.le)]; field_simp [hδ.2.1.ne']
        dsimp only [gO₁]; rw [hu1, htder]; ring
      · rcases le_or_gt τ 1 with h2 | h2
        · have htint : wO k τ = LO k - (κO k / δO k) * (1 - τ) ^ 2 := by
            dsimp only [wO]; rw [tentInt_eq_right_of_mem hab (by linarith) h2, hsub_ab, hκ_prod]
          have htder : wO' k τ = (2 * κO k / δO k) * (1 - τ) := by
            dsimp only [wO']; rw [tentDeriv_eq_right_of_mem hab (by linarith) h2, hsub_ab]
          have hw_mid : LO k / 2 ≤ wO k τ := by
            have hsq : (1 - τ) ^ 2 ≤ (δO k / 2) ^ 2 := by nlinarith
            have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ_nn hδ.2.1.le)
            have hcalc : (κO k / δO k) * (δO k / 2) ^ 2 = LO k / 2 := by
              rw [κO_apply]; field_simp [hδ.2.1.ne']
            rw [htint]; linarith
          have hr_lo : rMidO k ≤ r := by
            dsimp only [r]; rw [rMidO_apply]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_mid) hrL.le
          have hr_hi : r ≤ rTopO k := by
            dsimp only [r]; rw [rTopO_eq_rLowO_mul]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_hi) hrL.le
          have hs_mem : s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2) :=
            ⟨sq_le_sq' (by linarith [hr.1, hr.2.1]) hr_lo,
              sq_le_sq' (by linarith [hr.1, hr.2.1]) hr_hi⟩
          rw [show (rLowO k * Real.exp (wO k τ)) ^ 2 = s from rfl, αOdd_eq_fO₂ hs_mem,
            sawtoothN_fO₂ hs_mem]
          have hrat : (rTopO k) ^ 2 / s = Real.exp (2 * LO k - 2 * wO k τ) := by
            dsimp only [s, r]; rw [rTopO_eq_rLowO_mul, mul_pow, mul_pow,
              mul_div_mul_left _ _ (pow_ne_zero 2 hrL.ne'), ← Real.exp_nat_mul,
              ← Real.exp_nat_mul, ← Real.exp_sub]; push_cast; rfl
          have hv2 : vO₂ k s = 1 - τ := by
            dsimp only [vO₂]; rw [hrat, Real.log_exp]
            have hsq : (2 * LO k - 2 * wO k τ) / (4 * LO k) = ((1 - τ) / δO k) ^ 2 := by
              rw [htint, κO_apply]; field_simp [hδ.2.1.ne', hLO.ne']; ring
            rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hδ.2.1.le)]; field_simp [hδ.2.1.ne']
          dsimp only [gO₂]; rw [hv2, htder]; ring
        · have hw_eq : wO k τ = LO k := by
            dsimp only [wO]; rw [tentInt_eq_top_of_ge hab h2.le, hsub_ab, hκ_prod]
          have hw'_eq : wO' k τ = 0 := by
            dsimp only [wO']; rw [tentDeriv_eq_zero_of_ge hab h2.le]
          have hr_eq : r = rTopO k := by dsimp only [r]; rw [hw_eq, ← rTopO_eq_rLowO_mul]
          have hs_mem : s ∈ Icc ((rMidO k) ^ 2) ((rTopO k) ^ 2) :=
            ⟨by dsimp only [s]; rw [hr_eq]
                exact sq_le_sq' (by linarith [hr.1, hr.2.1, hr.2.2.1]) hr.2.2.1.le,
              by dsimp only [s]; rw [hr_eq]⟩
          rw [show (rLowO k * Real.exp (wO k τ)) ^ 2 = s from rfl, αOdd_eq_fO₂ hs_mem,
            sawtoothN_fO₂ hs_mem]
          dsimp only [s]; rw [hr_eq, (gO₂_props k).2.2.2.1, hw'_eq]; ring

/-- Initial value `yOdd k 0 = vec1 (ηSeq k / 2)`. -/
theorem yOdd_zero (k : ℕ) : yOdd k 0 = vec1 (ηSeq k / 2) := by
  have hδ := δO_bounds k; have hη := ηSeq_le k
  have hc : cOdd k ≠ 0 := by linarith [(cOdd_bounds k).1]
  have hw0 : wO k 0 = 0 := by dsimp only [wO]; exact tentInt_eq_zero_of_le (by linarith)
  dsimp only [yOdd, yOddScalar]; rw [hw0, Real.exp_zero, rLowO_apply]; congr 1; field_simp; ring

/-- Midpoint value `yOdd k 1 = vec1 (1 / 2)`. -/
theorem yOdd_one (k : ℕ) : yOdd k 1 = vec1 (1 / 2) := by
  have hδ := δO_bounds k; have hη := ηSeq_le k; have hab : 1 - δO k < 1 := by linarith [hδ.2.1]
  have hc : cOdd k ≠ 0 := by linarith [(cOdd_bounds k).1]
  have hw1 : wO k 1 = LO k := by
    dsimp only [wO]; rw [tentInt_eq_top_of_ge hab le_rfl, show 1 - (1 - δO k) = δO k by ring,
      κO_mul_δO_div_two]
  dsimp only [yOdd, yOddScalar]; rw [hw1, ← rTopO_eq_rLowO_mul, rTopO_apply]
  congr 1; field_simp; ring

private lemma yOddScalar_ge_one {k : ℕ} {τ : ℝ} (hτ : 1 ≤ τ) :
    yOddScalar k τ = (1 / 2) * (2 - τ) := by
  have hδ := δO_bounds k; have hab : 1 - δO k < 1 := by linarith [hδ.2.1]
  have hc : cOdd k ≠ 0 := by linarith [(cOdd_bounds k).1]
  have hw : wO k τ = LO k := by
    dsimp only [wO]; rw [tentInt_eq_top_of_ge hab hτ, show 1 - (1 - δO k) = δO k by ring,
      κO_mul_δO_div_two]
  dsimp only [yOddScalar]; rw [hw, ← rTopO_eq_rLowO_mul, rTopO_apply]; field_simp

private lemma integral_half_two_sub_sq :
    (∫ τ in (1 : ℝ)..2, ((1 / 2 : ℝ) * (2 - τ)) ^ 2) = 1 / 12 := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ -(2 - t) ^ 3 / 12) (((1 / 2 : ℝ) * (2 - τ)) ^ 2) τ :=
    fun τ ↦ by
      have hp : HasDerivAt (fun t : ℝ ↦ (2 - t) ^ 3) (3 * (2 - τ) ^ 2 * (-1)) τ := by
        convert (by simpa using ((hasDerivAt_id τ).const_sub 2).pow 3) using 1; ring
      convert (hp.neg).div_const 12 using 1; ring
  have hc : Continuous (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (2 - τ)) ^ 2) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) (hc.intervalIntegrable 1 2)]
  norm_num

/-- Stage-cost upper bound for `yOdd k` over `[0, 2]`. -/
theorem mpfcCost_yOdd_le (k : ℕ) :
    mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yOdd k)
      (fun τ ↦ funnelFeedback sawtoothN (αOdd k) (cOdd k) 2 τ (yOdd k τ)) 2 (cOdd k) 2 ≤
      cOdd k + 1 / 12 + (ηSeq k) ^ 2 / 4 + δO k := by
  have hδ := δO_bounds k; have hη := ηSeq_le k; have hc := (cOdd_bounds k).1
  have hc0 : 0 < cOdd k := by linarith
  have hrL : 0 < rLowO k := (rO_chain k).1
  have hab : 1 - δO k < 1 := by linarith [hδ.2.1]
  have ha0 : 0 ≤ 1 - δO k := by linarith [hδ.2.2]
  have hκ_nn : 0 ≤ κO k := by
    rw [κO_apply]; exact (div_pos (by linarith [(LO_bounds k).1]) hδ.2.1).le
  have hw_cont : Continuous (wO k) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_tentInt hab τ).continuousAt
  have hy_cont : Continuous (yOddScalar k) :=
    (continuous_const.mul (Real.continuous_exp.comp hw_cont)).mul
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_sq : IntervalIntegrable (fun τ ↦ (yOddScalar k τ) ^ 2) volume 0 2 :=
    (hy_cont.pow 2).intervalIntegrable 0 2
  have hsc_eq : ∀ τ : ℝ, stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yOdd k τ)
      (funnelFeedback sawtoothN (αOdd k) (cOdd k) 2 τ (yOdd k τ)) =
      (yOddScalar k τ) ^ 2 := fun τ ↦ by
    rw [stageCost_one_zero]; dsimp only [yOdd]; rw [vec1_apply]
  rw [mpfcCost_of_pos _ _ _ _ _ _ (by norm_num)]; simp_rw [hsc_eq]
  have hi01 : IntervalIntegrable (fun τ ↦ (yOddScalar k τ) ^ 2) volume 0 (1 - δO k) :=
    hint_sq.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right (by linarith [hδ.2.1]))
  have hi12 : IntervalIntegrable (fun τ ↦ (yOddScalar k τ) ^ 2) volume (1 - δO k) 1 :=
    hint_sq.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha0 (by norm_num))
  have hi23 : IntervalIntegrable (fun τ ↦ (yOddScalar k τ) ^ 2) volume 1 2 :=
    hint_sq.mono_set (by
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_left (by norm_num))
  have hi02 : IntervalIntegrable (fun τ ↦ (yOddScalar k τ) ^ 2) volume 0 1 := hi01.trans hi12
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi01 hi12
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals hi02 hi23
  have hint1 : (∫ τ in (0 : ℝ)..(1 - δO k), (yOddScalar k τ) ^ 2) ≤ (ηSeq k) ^ 2 / 4 := by
    have hbd : ∀ τ ∈ Icc (0 : ℝ) (1 - δO k), (yOddScalar k τ) ^ 2 ≤ (ηSeq k) ^ 2 / 4 :=
      fun τ hτ ↦ by
        have hw0 : wO k τ = 0 := tentInt_eq_zero_of_le hτ.2
        have hy_eq : yOddScalar k τ = (ηSeq k / 4) * (2 - τ) := by
          dsimp only [yOddScalar]; rw [hw0, Real.exp_zero, rLowO_apply]; field_simp [hc0.ne']
        have h0 : 0 ≤ (ηSeq k / 4) * (2 - τ) :=
          mul_nonneg (by linarith [ηSeq_pos k]) (by linarith [hτ.2, hδ.2.1])
        have hle : (ηSeq k / 4) * (2 - τ) ≤ ηSeq k / 2 := by nlinarith [hτ.1, ηSeq_pos k]
        rw [hy_eq]; nlinarith
    have hconst : (∫ _ in (0 : ℝ)..(1 - δO k), (ηSeq k) ^ 2 / 4) ≤ (ηSeq k) ^ 2 / 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [sq_nonneg (ηSeq k), hδ.2.1]
    exact (intervalIntegral.integral_mono_on ha0 hi01 intervalIntegrable_const hbd).trans hconst
  have hint2 : (∫ τ in (1 - δO k)..1, (yOddScalar k τ) ^ 2) ≤ δO k := by
    have hbd : ∀ τ ∈ Icc (1 - δO k) 1, (yOddScalar k τ) ^ 2 ≤ 1 := fun τ hτ ↦ by
      have htb := tentInt_bounds (τ := τ) hab hκ_nn
      have hw_le : wO k τ ≤ LO k := by
        dsimp only [wO]; rw [show 1 - (1 - δO k) = δO k by ring] at htb
        linarith [htb.2, κO_mul_δO_div_two k]
      have hr_le : rLowO k * Real.exp (wO k τ) ≤ rTopO k := by
        rw [rTopO_eq_rLowO_mul]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_le) hrL.le
      have hy_nn : 0 ≤ yOddScalar k τ := by
        dsimp only [yOddScalar]
        exact mul_nonneg (mul_nonneg hrL.le (Real.exp_pos _).le)
          (mul_nonneg hc0.le (by linarith [hτ.2]))
      have h2τ : cOdd k * (2 - τ) ≤ 2 * cOdd k := by nlinarith [ha0, hτ.1]
      have hprod := mul_le_mul hr_le h2τ (mul_nonneg hc0.le (by linarith [hτ.2]))
        (hrL.trans (rO_chain k).2.1 |>.trans (rO_chain k).2.2.1).le
      have hval : rTopO k * (2 * cOdd k) = 1 := by rw [rTopO_apply]; field_simp [hc0.ne']
      have hy_le : yOddScalar k τ ≤ 1 := by dsimp only [yOddScalar]; linarith
      nlinarith
    simpa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] using
      intervalIntegral.integral_mono_on hab.le hi12 intervalIntegrable_const hbd
  have hint3 : (∫ τ in (1 : ℝ)..2, (yOddScalar k τ) ^ 2) = 1 / 12 := by
    have heq : (∫ τ in (1 : ℝ)..2, (yOddScalar k τ) ^ 2) =
        ∫ τ in (1 : ℝ)..2, ((1 / 2 : ℝ) * (2 - τ)) ^ 2 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hτ
      rw [yOddScalar_ge_one hτ.1]
    rw [heq, integral_half_two_sub_sq]
  linarith

/-- Exact shifted stage cost for `yOdd k` over `[0, 2]` with shifted horizon `TStar - h = 1`. -/
theorem mpfcCost_yOdd_shift (k : ℕ) :
    mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun τ ↦ if τ ≤ 1 then yOdd k (τ + 1) else 0)
      (fun τ ↦ funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ
        (if τ ≤ 1 then yOdd k (τ + 1) else 0)) 2 (cOdd k) 1 = cOdd k + 1 / 12 := by
  let ysh : ℝ → StateVec 1 := fun τ ↦ if τ ≤ 1 then yOdd k (τ + 1) else 0
  have hsc1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
        (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ)) =
      ((1 / 2 : ℝ) * (2 - (τ + 1))) ^ 2 := fun τ hτ ↦ by
    rw [stageCost_one_zero]; dsimp only [ysh]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hτ.2).elim]
    dsimp only [yOdd]; rw [vec1_apply, yOddScalar_ge_one (by linarith [hτ.1])]
  have hsc2 : ∀ τ ∈ Ioc (1 : ℝ) 2,
      stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
        (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ)) = 0 := fun τ hτ ↦ by
    dsimp only [ysh]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hτ.1 h).elim,
      funnelFeedback_apply_of_ge _ _ hτ.1.le, stageCost_zero]
  have hc1 : Continuous (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (2 - (τ + 1))) ^ 2) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.add continuous_const))).pow 2
  have hi1 : IntervalIntegrable (fun τ ↦ stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
      (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (hc1.intervalIntegrable 0 1).1.congr_fun
      (fun τ hτ ↦ (hsc1 τ ⟨hτ.1.le, hτ.2⟩).symm) measurableSet_Ioc
  have hi2 : IntervalIntegrable (fun τ ↦ stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
      (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ))) volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact (integrableOn_zero.congr_fun (fun τ hτ ↦ (hsc2 τ hτ).symm) measurableSet_Ioc)
  have hint1 : (∫ τ in (0 : ℝ)..1, stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
      (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ))) = 1 / 12 := by
    have heq : (∫ τ in (0 : ℝ)..1, stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
        (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ))) =
        ∫ τ in (0 : ℝ)..1, ((1 / 2 : ℝ) * (2 - (τ + 1))) ^ 2 := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hτ
      exact hsc1 τ hτ
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ ((1 / 2 : ℝ) * (2 - t)) ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    norm_num at hcomp; rw [heq, hcomp, integral_half_two_sub_sq]
  have hint2 : (∫ τ in (1 : ℝ)..2, stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (ysh τ)
      (funnelFeedback sawtoothN (αOdd k) (cOdd k) 1 τ (ysh τ))) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_zero_of_forall_eq_zero hsc2
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [mpfcCost_of_pos _ _ _ _ _ _ one_pos]; linarith

end Counterexample2Odd

end

end Papers.arxiv_2505_20090
