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
# Even-Step Funnel Gain and Predicted Trajectory for Counterexample 2

Constructs the admissible even-step funnel gain functions `αEven k` (`k : ℕ`) and predicted
trajectories `yEven k` on `[0, 2]` driving the state norm ratio from `r₀E k` down to `rLowE k`
over `[0, δE k]`, yielding `yEven k 0 = vec1 (1 / 2)`, `yEven k 1 = vec1 (ηSeq k / 2)`,
`12 * (k + 1) ≤ αEven k (1 / 16)`, and the MPFC stage-cost upper bound `mpfcCost_yEven_le`.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section Counterexample2Even

private noncomputable def uE₁ (k : ℕ) (s : ℝ) : ℝ :=
  δE k * Real.sqrt (Real.log (s / (rLowE k) ^ 2) / (4 * LE k))

private noncomputable def gE₁ (k : ℕ) (s : ℝ) : ℝ :=
  cEven k + cEven k * (2 - (δE k - uE₁ k s)) * ((2 * κE k / δE k) * uE₁ k s)

private noncomputable def fE₁ (k : ℕ) (s : ℝ) : ℝ :=
  4 * ((3 * (k + 1) : ℕ) : ℝ) + gE₁ k s / sawAmp (3 * (k + 1))

private noncomputable def uE₂ (k : ℕ) (s : ℝ) : ℝ :=
  δE k * Real.sqrt (Real.log ((r₀E k) ^ 2 / s) / (4 * LE k))

private noncomputable def gE₂ (k : ℕ) (s : ℝ) : ℝ :=
  cEven k + cEven k * (2 - uE₂ k s) * ((2 * κE k / δE k) * uE₂ k s)

private noncomputable def fE₂ (k : ℕ) (s : ℝ) : ℝ :=
  4 * ((3 * (k + 1) : ℕ) : ℝ) + 2 - gE₂ k s / sawAmp (3 * (k + 1))

private lemma uE₁_left (k : ℕ) : uE₁ k ((rLowE k) ^ 2) = 0 := by
  dsimp only [uE₁]
  rw [div_self (pow_ne_zero 2 (rE_chain k).1.ne'), Real.log_one, zero_div, Real.sqrt_zero,
    mul_zero]

private lemma uE₁_right (k : ℕ) : uE₁ k ((rMidE k) ^ 2) = δE k / 2 := by
  have hr₀ : r₀E k ≠ 0 := ((rE_chain k).1.trans ((rE_chain k).2.1.trans (rE_chain k).2.2.1)).ne'
  have hLE : LE k ≠ 0 := by linarith [(LE_bounds k).1]
  have hq : (rMidE k) ^ 2 / (rLowE k) ^ 2 = Real.exp (LE k) := by
    rw [rMidE_apply, rLowE_eq_r₀E_mul, mul_pow, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr₀), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_sub]
    congr 1; ring
  dsimp only [uE₁]; rw [hq, Real.log_exp,
    show LE k / (4 * LE k) = (1 / 2 : ℝ) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by norm_num)]
  ring

private lemma uE₂_left (k : ℕ) : uE₂ k ((rMidE k) ^ 2) = δE k / 2 := by
  have hr₀ : r₀E k ≠ 0 := ((rE_chain k).1.trans ((rE_chain k).2.1.trans (rE_chain k).2.2.1)).ne'
  have hLE : LE k ≠ 0 := by linarith [(LE_bounds k).1]
  have hq : (r₀E k) ^ 2 / (rMidE k) ^ 2 = Real.exp (LE k) := by
    rw [rMidE_apply, mul_pow, ← Real.exp_nat_mul, div_mul_eq_div_div,
      div_self (pow_ne_zero 2 hr₀), one_div, ← Real.exp_neg]
    congr 1; ring
  dsimp only [uE₂]; rw [hq, Real.log_exp,
    show LE k / (4 * LE k) = (1 / 2 : ℝ) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by norm_num)]
  ring

private lemma uE₂_right (k : ℕ) : uE₂ k ((r₀E k) ^ 2) = 0 := by
  have hr₀ : r₀E k ≠ 0 := ((rE_chain k).1.trans ((rE_chain k).2.1.trans (rE_chain k).2.2.1)).ne'
  dsimp only [uE₂]
  rw [div_self (pow_ne_zero 2 hr₀), Real.log_one, zero_div, Real.sqrt_zero, mul_zero]

private lemma gE_peak_eq (k : ℕ) :
    cEven k + cEven k * (2 - δE k / 2) * ((2 * κE k / δE k) * (δE k / 2)) =
      sawAmp (3 * (k + 1)) := by
  have hc := (cEven_bounds k).1; have hLE := (LE_bounds k).1
  have hden : sawAmp (3 * (k + 1)) + cEven k * (LE k - 1) ≠ 0 := by
    have := sawAmp_pos (3 * (k + 1)); nlinarith
  have hδ := (δE_bounds k).1.ne'; rw [κE_apply, δE_apply]; field_simp; ring

private lemma uE₁_bounds (k : ℕ) :
    ContinuousOn (uE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) ∧
    StrictMonoOn (uE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) ∧
    ∀ s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2), 0 ≤ uE₁ k s ∧ uE₁ k s ≤ δE k / 2 := by
  have hcont : ContinuousOn (uE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :=
    continuousOn_logSqrt_div (sq_pos_of_pos (rE_chain k).1)
  have hmono : StrictMonoOn (uE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :=
    strictMonoOn_logSqrt_div (sq_pos_of_pos (rE_chain k).1) (δE_bounds k).1
      (by linarith [(LE_bounds k).1])
  have hsq : (rLowE k) ^ 2 ≤ (rMidE k) ^ 2 :=
    sq_le_sq' (by linarith [(rE_chain k).1, (rE_chain k).2.1]) (rE_chain k).2.1.le
  refine ⟨hcont, hmono, fun s hs ↦ ?_⟩
  rw [← uE₁_left k, ← uE₁_right k]
  exact ⟨hmono.monotoneOn ⟨le_rfl, hsq⟩ hs hs.1, hmono.monotoneOn hs ⟨hsq, le_rfl⟩ hs.2⟩

private lemma uE₂_bounds (k : ℕ) :
    ContinuousOn (uE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) ∧
    StrictAntiOn (uE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) ∧
    ∀ s ∈ Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2), 0 ≤ uE₂ k s ∧ uE₂ k s ≤ δE k / 2 := by
  have hm := (rE_chain k).1.trans (rE_chain k).2.1; have hr₀ := hm.trans (rE_chain k).2.2.1
  have hcont : ContinuousOn (uE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :=
    continuousOn_logSqrt_div_left (sq_pos_of_pos hm)
  have hanti : StrictAntiOn (uE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :=
    strictAntiOn_logSqrt_div_left (sq_pos_of_pos hm) (sq_pos_of_pos hr₀) (δE_bounds k).1
      (by linarith [(LE_bounds k).1])
  have hsq : (rMidE k) ^ 2 ≤ (r₀E k) ^ 2 := sq_le_sq' (by linarith [hm, hr₀]) (rE_chain k).2.2.1.le
  refine ⟨hcont, hanti, fun s hs ↦ ?_⟩
  rw [← uE₂_right k, ← uE₂_left k]
  exact ⟨hanti.antitoneOn hs ⟨hsq, le_rfl⟩ hs.2, hanti.antitoneOn ⟨le_rfl, hsq⟩ hs hs.1⟩

private lemma gE₁_props (k : ℕ) :
    ContinuousOn (gE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) ∧
    StrictMonoOn (gE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) ∧
    gE₁ k ((rLowE k) ^ 2) = cEven k ∧ gE₁ k ((rMidE k) ^ 2) = sawAmp (3 * (k + 1)) ∧
    ∀ s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2),
      cEven k ≤ gE₁ k s ∧ gE₁ k s ≤ sawAmp (3 * (k + 1)) := by
  obtain ⟨hc, hm, hbd⟩ := uE₁_bounds k
  have hcont : ContinuousOn (gE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :=
    continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_const.sub hc))).mul (continuousOn_const.mul hc))
  have hmono : StrictMonoOn (gE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) := by
    intro x hx y hy hxy
    have hux := hbd x hx; have huy := hbd y hy; have hlt := hm hx hy hxy
    have hδ := δE_bounds k; have hη := ηSeq_le k; have hLE := (LE_bounds k).1
    have hκ : 0 < κE k := by rw [κE_apply]; exact div_pos (by linarith) hδ.1
    have hcoeff : 0 < cEven k * (2 * κE k / δE k) :=
      mul_pos (by linarith [(cEven_bounds k).1]) (div_pos (by linarith) hδ.1)
    have hdiff : (2 - (δE k - uE₁ k y)) * uE₁ k y - (2 - (δE k - uE₁ k x)) * uE₁ k x =
        (uE₁ k y - uE₁ k x) * (2 - δE k + uE₁ k x + uE₁ k y) := by ring
    have hpos : 0 < (uE₁ k y - uE₁ k x) * (2 - δE k + uE₁ k x + uE₁ k y) :=
      mul_pos (by linarith) (by linarith)
    dsimp only [gE₁]; nlinarith
  have hleft : gE₁ k ((rLowE k) ^ 2) = cEven k := by dsimp only [gE₁]; rw [uE₁_left]; ring
  have hright : gE₁ k ((rMidE k) ^ 2) = sawAmp (3 * (k + 1)) := by
    dsimp only [gE₁]; rw [uE₁_right]; convert gE_peak_eq k using 2; ring
  have hsq : (rLowE k) ^ 2 ≤ (rMidE k) ^ 2 :=
    sq_le_sq' (by linarith [(rE_chain k).1, (rE_chain k).2.1]) (rE_chain k).2.1.le
  refine ⟨hcont, hmono, hleft, hright, fun s hs ↦ ?_⟩
  rw [← hleft, ← hright]
  exact ⟨hmono.monotoneOn ⟨le_rfl, hsq⟩ hs hs.1, hmono.monotoneOn hs ⟨hsq, le_rfl⟩ hs.2⟩

private lemma gE₂_props (k : ℕ) :
    ContinuousOn (gE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) ∧
    StrictAntiOn (gE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) ∧
    gE₂ k ((rMidE k) ^ 2) = sawAmp (3 * (k + 1)) ∧ gE₂ k ((r₀E k) ^ 2) = cEven k ∧
    ∀ s ∈ Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2),
      cEven k ≤ gE₂ k s ∧ gE₂ k s ≤ sawAmp (3 * (k + 1)) := by
  obtain ⟨hc, ha, hbd⟩ := uE₂_bounds k
  have hcont : ContinuousOn (gE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :=
    continuousOn_const.add ((continuousOn_const.mul (continuousOn_const.sub hc)).mul
      (continuousOn_const.mul hc))
  have hanti : StrictAntiOn (gE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) := by
    intro x hx y hy hxy
    have hux := hbd x hx; have huy := hbd y hy; have hlt := ha hx hy hxy
    have hδ := δE_bounds k; have hη := ηSeq_le k; have hLE := (LE_bounds k).1
    have hκ : 0 < κE k := by rw [κE_apply]; exact div_pos (by linarith) hδ.1
    have hcoeff : 0 < cEven k * (2 * κE k / δE k) :=
      mul_pos (by linarith [(cEven_bounds k).1]) (div_pos (by linarith) hδ.1)
    have hdiff : (2 - uE₂ k x) * uE₂ k x - (2 - uE₂ k y) * uE₂ k y =
        (uE₂ k x - uE₂ k y) * (2 - uE₂ k y - uE₂ k x) := by ring
    have hpos : 0 < (uE₂ k x - uE₂ k y) * (2 - uE₂ k y - uE₂ k x) :=
      mul_pos (by linarith) (by linarith)
    dsimp only [gE₂]; nlinarith
  have hleft : gE₂ k ((rMidE k) ^ 2) = sawAmp (3 * (k + 1)) := by
    dsimp only [gE₂]; rw [uE₂_left]; exact gE_peak_eq k
  have hright : gE₂ k ((r₀E k) ^ 2) = cEven k := by dsimp only [gE₂]; rw [uE₂_right]; ring
  have hsq : (rMidE k) ^ 2 ≤ (r₀E k) ^ 2 :=
    sq_le_sq' (by linarith [(rE_chain k).1, (rE_chain k).2.1, (rE_chain k).2.2.1])
      (rE_chain k).2.2.1.le
  refine ⟨hcont, hanti, hleft, hright, fun s hs ↦ ?_⟩
  rw [← hright, ← hleft]
  exact ⟨hanti.antitoneOn hs ⟨hsq, le_rfl⟩ hs.2, hanti.antitoneOn ⟨le_rfl, hsq⟩ hs hs.1⟩

/-- Admissible funnel gain function `αEven k : [0, 1) → [2 * cEven k, ∞)` tailored for the
even MPFC step `2k`. -/
noncomputable def αEven (k : ℕ) (s : ℝ) : ℝ :=
  if s ≤ (rLowE k) ^ 2 then
    2 * cEven k + (fE₁ k ((rLowE k) ^ 2) - 2 * cEven k) * (s / (rLowE k) ^ 2)
  else if s ≤ (rMidE k) ^ 2 then fE₁ k s
  else if s ≤ (r₀E k) ^ 2 then fE₂ k s
  else fE₂ k ((r₀E k) ^ 2) + (s - (r₀E k) ^ 2) / (1 - s)

/-- `αEven k` is an admissible funnel gain for `cEven k`. -/
theorem isAdmissibleAlpha_even (k : ℕ) : IsAdmissibleAlpha (cEven k) (αEven k) := by
  have hr := rE_chain k; have ha := sawAmp_pos (3 * (k + 1)); have hc := cEven_bounds k
  have hs0 : 0 < (rLowE k) ^ 2 := sq_pos_of_pos hr.1
  have hs12 : (rLowE k) ^ 2 < (rMidE k) ^ 2 := sq_lt_sq' (by linarith) hr.2.1
  have hs23 : (rMidE k) ^ 2 < (r₀E k) ^ 2 := sq_lt_sq' (by linarith) hr.2.2.1
  have hs3 : (r₀E k) ^ 2 < 1 := by nlinarith [hr.2.2.2]
  obtain ⟨hc1, hm1, hl1, hr1, _⟩ := gE₁_props k; obtain ⟨hc2, ha2, hl2, _, _⟩ := gE₂_props k
  have hp1 : 2 * cEven k < fE₁ k ((rLowE k) ^ 2) := by
    dsimp only [fE₁]; rw [hl1]
    have : 0 < cEven k / sawAmp (3 * (k + 1)) := div_pos (by linarith) ha
    have : (12 : ℝ) ≤ 4 * ((3 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hf1c : ContinuousOn (fE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :=
    continuousOn_const.add (hc1.div_const _)
  have hf1m : StrictMonoOn (fE₁ k) (Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) := fun _ hx _ hy hxy ↦
    by dsimp only [fE₁]; exact add_lt_add_right (div_lt_div_of_pos_right (hm1 hx hy hxy) ha) _
  have hf2c : ContinuousOn (fE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :=
    continuousOn_const.sub (hc2.div_const _)
  have hf2m : StrictMonoOn (fE₂ k) (Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) := fun _ hx _ hy hxy ↦
    by dsimp only [fE₂]; exact sub_lt_sub_left (div_lt_div_of_pos_right (ha2 hx hy hxy) ha) _
  have h12 : fE₁ k ((rMidE k) ^ 2) = fE₂ k ((rMidE k) ^ 2) := by
    dsimp only [fE₁, fE₂]; rw [hr1, hl2, div_self ha.ne']; ring
  exact isAdmissibleAlpha_of_mid_pieces hs0 hs12 hs23 hs3 hp1 hf1c hf1m hf2c hf2m rfl h12 rfl

/-- Unbounded growth lower bound `12 * (k + 1) ≤ αEven k (1 / 16)` at the fixed point `s = 1/16`. -/
theorem αEven_at_one_sixteenth (k : ℕ) : (12 : ℝ) * ((k : ℝ) + 1) ≤ αEven k (1 / 16) := by
  have hr := rE_chain k; have ha := sawAmp_pos (3 * (k + 1)); have hc := cEven_bounds k
  have hr₀_pos : 0 < r₀E k := hr.1.trans (hr.2.1.trans hr.2.2.1)
  have h1 : (rLowE k) ^ 2 < 1 / 16 := by nlinarith [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have h2 : (rMidE k) ^ 2 < 1 / 16 := by nlinarith [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
  have h3 : (r₀E k) ^ 2 < 1 / 16 := by nlinarith [hr.2.2.2]
  have hα : αEven k (1 / 16) =
      fE₂ k ((r₀E k) ^ 2) + ((1 / 16 : ℝ) - (r₀E k) ^ 2) / (1 - 1 / 16) := by
    dsimp only [αEven]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt h1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt h2 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt h3 h).elim]
  have hf2 : fE₂ k ((r₀E k) ^ 2) =
      4 * ((3 * (k + 1) : ℕ) : ℝ) + 2 - cEven k / sawAmp (3 * (k + 1)) := by
    dsimp only [fE₂]; rw [(gE₂_props k).2.2.2.1]
  have hdiv : cEven k / sawAmp (3 * (k + 1)) ≤ 1 := by
    rw [div_le_one ha]; have hsaw : (1000 : ℝ) ≤ sawAmp (3 * (k + 1)) := by
      rw [sawAmp_apply]; have : (1 : ℝ) ≤ (16 : ℝ) ^ (3 * (k + 1)) := one_le_pow₀ (by norm_num)
      linarith
    linarith
  have htail : 0 < ((1 / 16 : ℝ) - (r₀E k) ^ 2) / (1 - 1 / 16) := by
    exact div_pos (by linarith) (by norm_num)
  have hcast : 4 * ((3 * (k + 1) : ℕ) : ℝ) = 12 * ((k : ℝ) + 1) := by push_cast; ring
  linarith

private lemma αEven_eq_fE₁ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :
    αEven k s = fE₁ k s := by
  dsimp only [αEven]; rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
      div_self (sq_pos_of_pos (rE_chain k).1).ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]

private lemma αEven_eq_fE₂ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :
    αEven k s = fE₂ k s := by
  have hr := rE_chain k
  have h12 : (rLowE k) ^ 2 < (rMidE k) ^ 2 := sq_lt_sq' (by linarith) hr.2.1
  dsimp only [αEven]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt (h12.trans_le hs.1) h).elim]
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
    obtain ⟨_, _, _, hr1, _⟩ := gE₁_props k; obtain ⟨_, _, hl2, _, _⟩ := gE₂_props k
    dsimp only [fE₁, fE₂]; rw [hr1, hl2, div_self (sawAmp_pos _).ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hgt h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim]

private lemma sawtoothN_fE₁ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2)) :
    sawtoothN (fE₁ k s) = gE₁ k s := by
  obtain ⟨_, _, _, _, hbd⟩ := gE₁_props k
  have hgb := hbd s hs; have hc := (cEven_bounds k).1; have ha := sawAmp_pos (3 * (k + 1))
  have h1 : 4 * ((3 * (k + 1) : ℕ) : ℝ) ≤ fE₁ k s := by
    dsimp only [fE₁]; linarith [div_nonneg (by linarith : 0 ≤ gE₁ k s) ha.le]
  have h2 : fE₁ k s ≤ 4 * ((3 * (k + 1) : ℕ) : ℝ) + 1 := by
    dsimp only [fE₁]; linarith [(div_le_one ha).mpr hgb.2]
  rw [sawtoothN_leg1 h1 h2]; dsimp only [fE₁]; field_simp [ha.ne']; ring

private lemma sawtoothN_fE₂ {k : ℕ} {s : ℝ} (hs : s ∈ Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2)) :
    sawtoothN (fE₂ k s) = gE₂ k s := by
  obtain ⟨_, _, _, _, hbd⟩ := gE₂_props k
  have hgb := hbd s hs; have hc := (cEven_bounds k).1; have ha := sawAmp_pos (3 * (k + 1))
  have h1 : 4 * ((3 * (k + 1) : ℕ) : ℝ) + 1 ≤ fE₂ k s := by
    dsimp only [fE₂]; linarith [(div_le_one ha).mpr hgb.2]
  have h2 : fE₂ k s ≤ 4 * ((3 * (k + 1) : ℕ) : ℝ) + 2 := by
    dsimp only [fE₂]; linarith [div_nonneg (by linarith : 0 ≤ gE₂ k s) ha.le]
  rw [sawtoothN_leg2 h1 h2]; dsimp only [fE₂]; field_simp [ha.ne']; ring

private noncomputable def wE (k : ℕ) (τ : ℝ) : ℝ := -tentInt 0 (δE k) (κE k) τ
private noncomputable def wE' (k : ℕ) (τ : ℝ) : ℝ := -tentDeriv 0 (δE k) (κE k) τ

private noncomputable def yEvenScalar (k : ℕ) (τ : ℝ) : ℝ :=
  r₀E k * Real.exp (wE k τ) * (cEven k * (2 - τ))

/-- Predicted MPFC trajectory `yEven k : [0, 2] → StateVec 1` at even step `2k`. -/
noncomputable def yEven (k : ℕ) (τ : ℝ) : StateVec 1 := vec1 (yEvenScalar k τ)

/-- `yEven k` is a genuine predicted funnel solution on `[0, 2]` with `(cEven k, 2)`. -/
theorem isPredictedFunnelSol_even (k : ℕ) :
    IsPredictedFunnelSol negInputSystem (αEven k) sawtoothN (cEven k) 2 2
      (yEven k 0) (yEven k) := by
  have hc := (cEven_bounds k).1; have hδ := δE_bounds k; have hLE := (LE_bounds k).1
  have hr := rE_chain k; have hr₀ : 0 < r₀E k := hr.1.trans (hr.2.1.trans hr.2.2.1)
  have hκ_nn : 0 ≤ κE k := by rw [κE_apply]; exact (div_pos (by linarith) hδ.1).le
  have hκ_prod : κE k * δE k / 2 = LE k := κE_mul_δE_div_two k
  have hw'_cont : Continuous (wE' k) := (continuous_tentDeriv 0 (δE k) (κE k) hδ.1).neg
  have hw_deriv : ∀ τ, HasDerivAt (wE k) (wE' k τ) τ := fun τ ↦ (hasDerivAt_tentInt hδ.1 τ).neg
  refine isPredictedFunnelSol_negInput_of_scalar (by linarith) hr₀ hw'_cont hw_deriv
    (fun τ _ ↦ ?_) (fun τ hτ ↦ ?_)
  · have := (tentInt_bounds (τ := τ) hδ.1 hκ_nn).1
    have : Real.exp (wE k τ) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [wE]; linarith)
    nlinarith [hr.2.2.2]
  · let r := r₀E k * Real.exp (wE k τ); let s := r ^ 2
    have htb := tentInt_bounds (τ := τ) hδ.1 hκ_nn
    have hw_lo : -LE k ≤ wE k τ := by dsimp only [wE]; linarith [hκ_prod]
    rcases le_or_gt τ (δE k / 2) with h1 | h1
    · have htint : tentInt 0 (δE k) (κE k) τ = (κE k / δE k) * τ ^ 2 := by
        rw [tentInt_eq_left_of_mem hτ.1 (by linarith), sub_zero, sub_zero]
      have htder : tentDeriv 0 (δE k) (κE k) τ = (2 * κE k / δE k) * τ := by
        rw [tentDeriv_eq_left_of_mem hτ.1 (by linarith), sub_zero, sub_zero]
      have hw_hi : -LE k / 2 ≤ wE k τ := by
        have hsq : τ ^ 2 ≤ (δE k / 2) ^ 2 := by nlinarith [hτ.1]
        have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ_nn hδ.1.le)
        have hcalc : (κE k / δE k) * (δE k / 2) ^ 2 = LE k / 2 := by
          rw [κE_apply]; field_simp [hδ.1.ne']
        dsimp only [wE]; rw [htint]; linarith
      have hr_lo : rMidE k ≤ r := by
        dsimp only [r]; rw [rMidE_apply]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_hi) hr₀.le
      have hr_hi : r ≤ r₀E k := by
        have : Real.exp (wE k τ) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [wE]; linarith)
        dsimp only [r]; nlinarith
      have hs_mem : s ∈ Icc ((rMidE k) ^ 2) ((r₀E k) ^ 2) :=
        ⟨sq_le_sq' (by linarith [hr.1, hr.2.1]) hr_lo, sq_le_sq' (by linarith [hr.1, hr.2.1]) hr_hi⟩
      rw [show (r₀E k * Real.exp (wE k τ)) ^ 2 = s from rfl, αEven_eq_fE₂ hs_mem,
        sawtoothN_fE₂ hs_mem]
      have hrat : (r₀E k) ^ 2 / s = Real.exp (-2 * wE k τ) := by
        dsimp only [s, r]; rw [mul_pow, ← Real.exp_nat_mul, div_mul_eq_div_div,
          div_self (pow_ne_zero 2 hr₀.ne'), one_div, ← Real.exp_neg]; congr 1; ring
      have hu2 : uE₂ k s = τ := by
        dsimp only [uE₂]; rw [hrat, Real.log_exp]
        have hsq : -2 * wE k τ / (4 * LE k) = (τ / δE k) ^ 2 := by
          dsimp only [wE]; rw [htint, κE_apply]; field_simp [hδ.1.ne', hLE.ne']; ring
        rw [hsq, Real.sqrt_sq (div_nonneg hτ.1 hδ.1.le)]; field_simp [hδ.1.ne']
      dsimp only [gE₂, wE']; rw [hu2, htder]; ring
    · rcases le_or_gt τ (δE k) with h2 | h2
      · have htint : tentInt 0 (δE k) (κE k) τ = LE k - (κE k / δE k) * (δE k - τ) ^ 2 := by
          rw [tentInt_eq_right_of_mem hδ.1 (by linarith) h2, sub_zero, hκ_prod]
        have htder : tentDeriv 0 (δE k) (κE k) τ = (2 * κE k / δE k) * (δE k - τ) := by
          rw [tentDeriv_eq_right_of_mem hδ.1 (by linarith) h2, sub_zero]
        have hw_hi : wE k τ ≤ -LE k / 2 := by
          have hsq : (δE k - τ) ^ 2 ≤ (δE k / 2) ^ 2 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg hκ_nn hδ.1.le)
          have hcalc : (κE k / δE k) * (δE k / 2) ^ 2 = LE k / 2 := by
            rw [κE_apply]; field_simp [hδ.1.ne']
          dsimp only [wE]; rw [htint]; linarith
        have hr_lo : rLowE k ≤ r := by
          rw [rLowE_eq_r₀E_mul]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_lo) hr₀.le
        have hr_hi : r ≤ rMidE k := by
          dsimp only [r]; rw [rMidE_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_hi) hr₀.le
        have hs_mem : s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2) :=
          ⟨sq_le_sq' (by linarith [hr.1]) hr_lo, sq_le_sq' (by linarith [hr.1]) hr_hi⟩
        rw [show (r₀E k * Real.exp (wE k τ)) ^ 2 = s from rfl, αEven_eq_fE₁ hs_mem,
          sawtoothN_fE₁ hs_mem]
        have hrat : s / (rLowE k) ^ 2 = Real.exp (2 * LE k + 2 * wE k τ) := by
          dsimp only [s, r]; rw [rLowE_eq_r₀E_mul, mul_pow, mul_pow,
            mul_div_mul_left _ _ (pow_ne_zero 2 hr₀.ne'), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            ← Real.exp_sub]; congr 1; ring
        have hu1 : uE₁ k s = δE k - τ := by
          dsimp only [uE₁]; rw [hrat, Real.log_exp]
          have hsq : (2 * LE k + 2 * wE k τ) / (4 * LE k) = ((δE k - τ) / δE k) ^ 2 := by
            dsimp only [wE]; rw [htint, κE_apply]; field_simp [hδ.1.ne', hLE.ne']; ring
          rw [hsq, Real.sqrt_sq (div_nonneg (by linarith) hδ.1.le)]; field_simp [hδ.1.ne']
        dsimp only [gE₁, wE']; rw [hu1, htder]; ring
      · have hw_eq : wE k τ = -LE k := by
          dsimp only [wE]; rw [tentInt_eq_top_of_ge hδ.1 h2.le, sub_zero, hκ_prod]
        have hw'_eq : wE' k τ = 0 := by
          dsimp only [wE']; rw [tentDeriv_eq_zero_of_ge hδ.1 h2.le, neg_zero]
        have hr_eq : r = rLowE k := by dsimp only [r]; rw [hw_eq, ← rLowE_eq_r₀E_mul]
        have hs_mem : s ∈ Icc ((rLowE k) ^ 2) ((rMidE k) ^ 2) :=
          ⟨by dsimp only [s]; rw [hr_eq], by
            dsimp only [s]; rw [hr_eq]; exact sq_le_sq' (by linarith [hr.1, hr.2.1]) hr.2.1.le⟩
        rw [show (r₀E k * Real.exp (wE k τ)) ^ 2 = s from rfl, αEven_eq_fE₁ hs_mem,
          sawtoothN_fE₁ hs_mem]
        dsimp only [s]; rw [hr_eq, (gE₁_props k).2.2.1, hw'_eq]; ring

/-- Initial value `yEven k 0 = vec1 (1 / 2)`. -/
theorem yEven_zero (k : ℕ) : yEven k 0 = vec1 (1 / 2) := by
  have hc : cEven k ≠ 0 := by linarith [(cEven_bounds k).1]
  have hw0 : wE k 0 = 0 := by dsimp only [wE]; rw [tentInt_eq_zero_of_le le_rfl, neg_zero]
  dsimp only [yEven, yEvenScalar]; rw [hw0, Real.exp_zero, r₀E_apply]
  congr 1; field_simp; ring

/-- Midpoint value `yEven k 1 = vec1 (ηSeq k / 2)`. -/
theorem yEven_one (k : ℕ) : yEven k 1 = vec1 (ηSeq k / 2) := by
  have hδ := δE_bounds k; have hη := ηSeq_le k
  have hc : cEven k ≠ 0 := by linarith [(cEven_bounds k).1]
  have hw1 : wE k 1 = -LE k := by
    dsimp only [wE]; rw [tentInt_eq_top_of_ge hδ.1 (by linarith), sub_zero, κE_mul_δE_div_two]
  dsimp only [yEven, yEvenScalar]; rw [hw1, ← rLowE_eq_r₀E_mul, rLowE_apply]
  congr 1; field_simp; ring

/-- Stage-cost upper bound for `yEven k` over `[0, 2]`. -/
theorem mpfcCost_yEven_le (k : ℕ) :
    mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yEven k)
      (fun τ ↦ funnelFeedback sawtoothN (αEven k) (cEven k) 2 τ (yEven k τ)) 2 (cEven k) 2 ≤
      cEven k + (1 / 4) * δE k + 2 * (ηSeq k) ^ 2 := by
  have hδ := δE_bounds k; have hη := ηSeq_le k; have hc := (cEven_bounds k).1
  have hc0 : 0 < cEven k := by linarith
  have hr₀ : 0 < r₀E k := (rE_chain k).1.trans ((rE_chain k).2.1.trans (rE_chain k).2.2.1)
  have hδ2 : δE k ≤ 2 := by linarith
  have hκ_nn : 0 ≤ κE k := by rw [κE_apply]; exact (div_pos (by linarith [(LE_bounds k).1]) hδ.1).le
  have hκ_prod : κE k * δE k / 2 = LE k := κE_mul_δE_div_two k
  have hw_cont : Continuous (wE k) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_tentInt hδ.1 τ).neg.continuousAt
  have hy_cont : Continuous (yEvenScalar k) :=
    (continuous_const.mul (Real.continuous_exp.comp hw_cont)).mul
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hint_sq : IntervalIntegrable (fun τ ↦ (yEvenScalar k τ) ^ 2) volume 0 2 :=
    (hy_cont.pow 2).intervalIntegrable 0 2
  have hsc_eq : ∀ τ : ℝ, stageCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yEven k τ)
      (funnelFeedback sawtoothN (αEven k) (cEven k) 2 τ (yEven k τ)) =
      (yEvenScalar k τ) ^ 2 := fun τ ↦ by
    rw [stageCost_one_zero]; dsimp only [yEven]; rw [vec1_apply]
  rw [mpfcCost_of_pos _ _ _ _ _ _ (by norm_num)]; simp_rw [hsc_eq]
  have hi1 : IntervalIntegrable (fun τ ↦ (yEvenScalar k τ) ^ 2) volume 0 (δE k) :=
    hint_sq.mono_set (by
      rw [uIcc_of_le hδ.1.le, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right hδ2)
  have hi2 : IntervalIntegrable (fun τ ↦ (yEvenScalar k τ) ^ 2) volume (δE k) 2 :=
    hint_sq.mono_set (by
      rw [uIcc_of_le hδ2, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left hδ.1.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hint1 : (∫ τ in (0 : ℝ)..δE k, (yEvenScalar k τ) ^ 2) ≤ (1 / 4) * δE k := by
    have hbd : ∀ τ ∈ Icc (0 : ℝ) (δE k), (yEvenScalar k τ) ^ 2 ≤ (1 / 4 : ℝ) := fun τ hτ ↦ by
      have hexp : Real.exp (wE k τ) ≤ 1 := Real.exp_le_one_iff.mpr
        (by dsimp only [wE]; linarith [(tentInt_bounds (τ := τ) hδ.1 hκ_nn).1])
      have hy_nn : 0 ≤ yEvenScalar k τ := by
        dsimp only [yEvenScalar]
        exact mul_nonneg (mul_nonneg hr₀.le (Real.exp_pos _).le)
          (mul_nonneg hc0.le (by linarith [hτ.2]))
      have hy_le : yEvenScalar k τ ≤ 1 / 2 := by
        have hr_le : r₀E k * Real.exp (wE k τ) ≤ r₀E k := by nlinarith
        have h2τ : cEven k * (2 - τ) ≤ 2 * cEven k := by nlinarith [hτ.1]
        have hprod := mul_le_mul hr_le h2τ (mul_nonneg hc0.le (by linarith [hτ.2])) hr₀.le
        have hval : r₀E k * (2 * cEven k) = 1 / 2 := by
          rw [r₀E_apply]; field_simp [hc0.ne']; norm_num
        dsimp only [yEvenScalar]; linarith
      nlinarith
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on hδ.1.le hi1 intervalIntegrable_const hbd
  have hint2 : (∫ τ in (δE k)..2, (yEvenScalar k τ) ^ 2) ≤ 2 * (ηSeq k) ^ 2 := by
    have hbd : ∀ τ ∈ Icc (δE k) 2, (yEvenScalar k τ) ^ 2 ≤ (ηSeq k) ^ 2 := fun τ hτ ↦ by
      have hw : wE k τ = -LE k := by
        dsimp only [wE]; rw [tentInt_eq_top_of_ge hδ.1 hτ.1, sub_zero, hκ_prod]
      have hy_eq : yEvenScalar k τ = (ηSeq k / 2) * (2 - τ) := by
        dsimp only [yEvenScalar]; rw [hw, ← rLowE_eq_r₀E_mul, rLowE_apply]; field_simp [hc0.ne']
      have h0 : 0 ≤ (ηSeq k / 2) * (2 - τ) :=
        mul_nonneg (by linarith [ηSeq_pos k]) (by linarith [hτ.2])
      have hle : (ηSeq k / 2) * (2 - τ) ≤ ηSeq k := by nlinarith [hτ.1, hδ.1, ηSeq_pos k]
      rw [hy_eq]; nlinarith
    have hconst : (∫ _ in (δE k)..2, (ηSeq k) ^ 2) ≤ 2 * (ηSeq k) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [sq_nonneg (ηSeq k), hδ.1]
    exact (intervalIntegral.integral_mono_on hδ2 hi2 intervalIntegrable_const hbd).trans hconst
  linarith

end Counterexample2Even

end

end Papers.arxiv_2505_20090
