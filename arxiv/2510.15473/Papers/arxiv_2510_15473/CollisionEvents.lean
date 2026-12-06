module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.Concentration
public import Papers.arxiv_2510_15473.ExcessTokens
public import Papers.arxiv_2510_15473.HeightProcess
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.NegativeAssociation
public import Papers.arxiv_2510_15473.ProcessProperties
public import Papers.arxiv_2510_15473.ProcessShift

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Section 5.1 (Part 1): Mixing Events and Negative-Association Collision Bounds

Formalizes the setup and first half of Section 5.1 of
`arXiv:2510.15473v1`:
1. Milestones `e(k) = τg + k * τl` (`milestone`) and positivity of `τg`, `τl` from
   `IsMarginallyGoodMatchingSeq` (`tauGlobal_pos_of_isMarginallyGood`,
   `tauLocal_pos_of_isMarginallyGood`), plus explicit large-`n` asymptotic inequalities.
2. Global and local mixing events `gammaGlobal` (`\Gamma_g^{(t)}`) and `gammaLocal`
   (`\Gamma_\ell^{(t)}(u)`), with probability bounds (`prob_gammaGlobal_ge`,
   `prob_gammaLocal_ge`), `processFiltration`, and future independence.
3. Token collision counts (`collisionCount`) and negative-association upper bound
   (`collision_expectation_fixed_cond_le`, `collision_expectation_fixed_zero_le`,
   `collision_expectation_milestone_le`).

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal

namespace Papers.arxiv_2510_15473

section AsymptoticsAndMilestones

/-- Epoch milestone `e(k) := τg + k * τl` (Section 5). -/
def milestone (τg τl k : ℕ) : ℕ := τg + k * τl

theorem milestone_def (τg τl k : ℕ) : milestone τg τl k = τg + k * τl := by rfl

@[simp]
theorem milestone_zero (τg τl : ℕ) : milestone τg τl 0 = τg := by simp [milestone]

theorem milestone_succ (τg τl k : ℕ) :
    milestone τg τl (k + 1) = milestone τg τl k + τl := by
  simp [milestone, Nat.succ_mul, Nat.add_assoc]

theorem milestone_pred_add (τg τl : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    milestone τg τl (k - 1) + τl = milestone τg τl k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + k' - 1 = k' by omega, show 1 + k' = k' + 1 by omega, milestone_succ]

/-- Any marginally `(τg, τl)`-good matching sequence on `|V| ≥ 2` vertices satisfies `1 ≤ τg`. -/
theorem tauGlobal_pos_of_isMarginallyGood {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω}
    (h : IsMarginallyGoodMatchingSeq M τg τl P) (hn : 2 ≤ Fintype.card V) : 1 ≤ τg := by
  by_contra h0
  have htau : τg = 0 := by omega
  subst htau
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have : Nonempty V := ⟨u⟩
  have hbound := ((isMarginallyGoodMatchingSeq_iff M 0 τl P).mp h).1 0
  have hn_r : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hdist : ((Fintype.card V : ℝ) ^ 7)⁻¹ <
      rowDistSqUniform (1 : Matrix V V ℝ) u := by
    rw [rowDistSqUniform_eq_rowNormSq_sub_inv (doublyStochastic ℝ V).one_mem u, rowNormSq_apply]
    have hsum : ∑ v : V, ((1 : Matrix V V ℝ) u v) ^ 2 = 1 := by
      simp [Matrix.one_apply]
    rw [hsum]
    have hinv : (Fintype.card V : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have h7 : ((Fintype.card V : ℝ) ^ 7)⁻¹ ≤ ((2 : ℝ) ^ 7)⁻¹ :=
      inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hn_r 7)
    linarith [hinv, h7, show ((2 : ℝ) ^ 7)⁻¹ < (1 / 2 : ℝ) by norm_num]
  have hempty : {ω : Ω | ∀ w : V, rowDistSqUniform
      (matrixProd (fun s ↦ balancingMatrix (M s ω)) (0 + 1) (0 + 0)) w ≤
      ((Fintype.card V : ℝ) ^ 7)⁻¹} = ∅ := by
    ext ω
    simp only [Nat.add_zero, matrixProd_of_lt _ (Nat.lt_succ_self 0), Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨u, hdist⟩
  rw [hempty, measureReal_empty] at hbound
  have hpos : (0 : ℝ) < 1 - ((Fintype.card V : ℝ) ^ 3)⁻¹ := by
    have h3 : ((Fintype.card V : ℝ) ^ 3)⁻¹ ≤ ((2 : ℝ) ^ 3)⁻¹ :=
      inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hn_r 3)
    linarith [show ((2 : ℝ) ^ 3)⁻¹ < 1 by norm_num]
  linarith

/-- Any marginally `(τg, τl)`-good matching sequence on `|V| ≥ 3` vertices satisfies `1 ≤ τl`. -/
theorem tauLocal_pos_of_isMarginallyGood {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω}
    (h : IsMarginallyGoodMatchingSeq M τg τl P) (hn : 3 ≤ Fintype.card V) : 1 ≤ τl := by
  by_contra h0
  have htau : τl = 0 := by omega
  subst htau
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hbound := ((isMarginallyGoodMatchingSeq_iff M τg 0 P).mp h).2 0 u
  have hn_r : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlog_gt : (1 : ℝ) < Real.log (Fintype.card V : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp1.trans_le hn_r)
  have hempty : {ω : Ω | rowNormSq
      (matrixProd (fun s ↦ balancingMatrix (M s ω)) (0 + 1) (0 + 0)) u ≤
      (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} = ∅ := by
    ext ω
    simp only [Nat.add_zero, matrixProd_of_lt _ (Nat.lt_succ_self 0), rowNormSq_apply,
      Matrix.one_apply, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hsum : ∑ v : V, (if u = v then (1 : ℝ) else 0) ^ 2 = 1 := by
      simp
    rw [hsum]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hlog_gt (by norm_num))
  rw [hempty, measureReal_empty] at hbound
  have hpos : (0 : ℝ) < 1 - (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hlog_gt (by norm_num)))
  linarith

/-- For `x ≥ 10^14`, `(log x)^2 ≤ (2 / 10^6) * x`. -/
theorem real_log_sq_le_of_le {x : ℝ} (hx : 10 ^ 14 ≤ x) :
    Real.log x ^ 2 ≤ (2 / 10 ^ 6 : ℝ) * x := by
  have hx_pos : 0 < x := by positivity
  let y : ℝ := Real.sqrt (Real.sqrt x)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos)
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hy4 : y ^ 4 = x := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [hy2]
      _ = x := Real.sq_sqrt hx_pos.le
  have hlog_x : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]; push_cast; ring
  have hlog_y : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hsqrt_x : (10 ^ 7 : ℝ) ≤ Real.sqrt x := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 10 ^ 7)]
    exact Real.sqrt_le_sqrt (by norm_num at hx ⊢; linarith)
  have hlog_sq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by norm_num at hx ⊢; linarith)
    have h1 : Real.log x ≤ 4 * y := by linarith
    calc Real.log x ^ 2 ≤ (4 * y) ^ 2 := pow_le_pow_left₀ hlog_nn h1 2
      _ = 16 * y ^ 2 := by ring
      _ = 16 * Real.sqrt x := by rw [hy2]
  have h16 : 16 * Real.sqrt x ≤ (2 / 10 ^ 6 : ℝ) * x := by
    have hmul : 16 * Real.sqrt x * (10 ^ 7 : ℝ) ≤ 16 * Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hsqrt_x (by positivity)
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    nlinarith
  exact hlog_sq.trans h16

/-- For `x ≥ 10^14`, `28 < Real.log x`. -/
theorem real_twenty_eight_lt_log {x : ℝ} (hx : 10 ^ 14 ≤ x) : (28 : ℝ) < Real.log x := by
  have h10 : (2 : ℝ) < Real.log 10 := by
    have hexp2 : Real.exp 2 < 10 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp2
  have hlog14 : Real.log ((10 : ℝ) ^ 14) ≤ Real.log x := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hlog14
  push_cast at hlog14
  linarith

/-- For `10^14 ≤ x`, `10^6 * x^14 ≤ Real.exp x`. -/
theorem real_exp_ge_poly14 {x : ℝ} (hx : 10 ^ 14 ≤ x) :
    (10 ^ 6 : ℝ) * x ^ 14 ≤ Real.exp x := by
  have hx_pos : 0 ≤ x := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hx_pos 17
  have hterm : x ^ 16 / (Nat.factorial 16 : ℝ) ≤ Real.exp x :=
    (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg hx_pos j)
      (Nat.cast_nonneg (Nat.factorial j))) (Finset.mem_range.mpr (by decide))).trans hsum
  have hfac : (Nat.factorial 16 : ℝ) ≤ (3 * 10 ^ 13 : ℝ) := by norm_num [Nat.factorial]
  have hx2 : (10 ^ 28 : ℝ) ≤ x ^ 2 := by
    have : (10 ^ 14 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    linarith [show (10 ^ 14 : ℝ) ^ 2 = 10 ^ 28 by norm_num]
  have hx14_nn : 0 ≤ x ^ 14 := pow_nonneg hx_pos 14
  have h1 : (10 ^ 6 : ℝ) * (Nat.factorial 16 : ℝ) ≤ x ^ 2 := by linarith
  have h2 : (10 ^ 6 : ℝ) * x ^ 14 * (Nat.factorial 16 : ℝ) ≤ x ^ 16 := by
    calc (10 ^ 6 : ℝ) * x ^ 14 * (Nat.factorial 16 : ℝ)
        = ((10 ^ 6 : ℝ) * (Nat.factorial 16 : ℝ)) * x ^ 14 := by ring
      _ ≤ x ^ 2 * x ^ 14 := mul_le_mul_of_nonneg_right h1 hx14_nn
      _ = x ^ 16 := by ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial 16 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 16)
  exact ((le_div_iff₀ hfac_pos).mpr h2).trans hterm

/-- From `10^14 ≤ Real.log (Fintype.card V : ℝ)`, `3 ≤ Fintype.card V`. -/
theorem three_le_card_of_le_log {V : Type*} [Fintype V]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) : 3 ≤ Fintype.card V := by
  by_contra hlt
  have hle : Fintype.card V ≤ 2 := by omega
  have hlog : Real.log (Fintype.card V : ℝ) ≤ Real.log 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hp
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact (Real.log_pos (by norm_num)).le
    · exact Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast hle)
  have hlog2 : Real.log 2 < 1 := log_two_lt_three_fourths.trans (by norm_num)
  linarith

/-- For `|V|` with `10^14 ≤ log |V|`, `(10^6) * (log |V|)^14 ≤ |V|`. -/
theorem card_ge_poly14_of_le_log {V : Type*} [Fintype V]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    (10 ^ 6 : ℝ) * Real.log (Fintype.card V : ℝ) ^ 14 ≤ (Fintype.card V : ℝ) := by
  have h3 := three_le_card_of_le_log hn
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  exact (real_exp_ge_poly14 hn).trans_eq (Real.exp_log hpos)

/-- For `|V|` with `10^14 ≤ log |V|`, the Hoeffding exponent from Claim 1
(`Camera-Ready-arXiv-long.tex:1723-1730`) is `≤ |V|⁻⁵`. -/
theorem collision_exp_le {V : Type*} [Fintype V]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    2 * Real.exp (-((1 / (2 * Real.log (Fintype.card V : ℝ) ^ 4) -
        (Fintype.card V : ℝ)⁻¹) ^ 2 /
      (4 * (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹))) ≤
      ((Fintype.card V : ℝ) ^ 5)⁻¹ := by
  let n : ℝ := (Fintype.card V : ℝ)
  let x : ℝ := Real.log n
  have hx : 10 ^ 14 ≤ x := hn
  have hn_pos : 0 < n := by
    have := three_le_card_of_le_log hn
    dsimp only [n]; positivity
  have hpoly := card_ge_poly14_of_le_log hn
  change (10 ^ 6 : ℝ) * x ^ 14 ≤ n at hpoly
  have hx1 : 1 ≤ x := by linarith
  have hx4 : 4 * x ^ 4 ≤ n := by
    have hpow : x ^ 4 ≤ x ^ 14 := pow_le_pow_right₀ hx1 (by decide)
    nlinarith
  have hinv_le : n⁻¹ ≤ 1 / (4 * x ^ 4) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) hx4
  have hdiff : 1 / (4 * x ^ 4) ≤ 1 / (2 * x ^ 4) - n⁻¹ := by
    have : 1 / (2 * x ^ 4) - 1 / (4 * x ^ 4) = 1 / (4 * x ^ 4) := by ring
    linarith
  have hsq : (1 / (4 * x ^ 4)) ^ 2 ≤ (1 / (2 * x ^ 4) - n⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff 2
  have hquot : x ^ 2 / 64 ≤
      (1 / (2 * x ^ 4) - n⁻¹) ^ 2 / (4 * (x ^ 10)⁻¹) := by
    have heq : (1 / (4 * x ^ 4)) ^ 2 / (4 * (x ^ 10)⁻¹) = x ^ 2 / 64 := by
      field_simp [show x ≠ 0 by linarith]
      ring
    rw [← heq]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := log_two_lt_three_fourths.le.trans (by norm_num)
  have h5x : Real.log 2 + 5 * x ≤ x ^ 2 / 64 := by
    have hmul : 64 * (1 + 5 * x) ≤ x * x := by
      have h64 : 64 * (1 + 5 * x) ≤ 10 ^ 14 * x := by linarith
      exact h64.trans (mul_le_mul_of_nonneg_right hx (by positivity))
    nlinarith
  have hexp_le : Real.exp (-((1 / (2 * x ^ 4) - n⁻¹) ^ 2 / (4 * (x ^ 10)⁻¹))) ≤
      (2 * n ^ 5)⁻¹ := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_inv,
      Real.log_mul (by norm_num) (pow_ne_zero 5 hn_pos.ne'), Real.log_pow]
    push_cast
    change _ ≤ -(Real.log 2 + 5 * x)
    linarith
  calc 2 * Real.exp (-((1 / (2 * x ^ 4) - n⁻¹) ^ 2 / (4 * (x ^ 10)⁻¹)))
      ≤ 2 * (2 * n ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ = (n ^ 5)⁻¹ := by field_simp [hn_pos.ne']

end AsymptoticsAndMilestones

section GlobalAndLocalEvents

/-- Global mixing event `\Gamma_g^{(t)}`. -/
def gammaGlobal {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (t : ℕ) : Set Ω :=
  {ω | ∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u ≤
    ((Fintype.card V : ℝ) ^ 7)⁻¹}

/-- Definitional unfolding of `gammaGlobal`. -/
theorem gammaGlobal_def {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (t : ℕ) :
    gammaGlobal M t = {ω | ∀ u : V,
      rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s ω)) 1 t) u ≤
        ((Fintype.card V : ℝ) ^ 7)⁻¹} := by rfl

/-- Local mixing event `\Gamma_\ell^{(t)}(u)`. -/
def gammaLocal {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (τl t : ℕ) (u : V) : Set Ω :=
  {ω | rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t - τl + 1) t) u ≤
    (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹}

/-- Definitional unfolding of `gammaLocal`. -/
theorem gammaLocal_def {V Ω : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (M : ℕ → Ω → Subgraph G) (τl t : ℕ) (u : V) :
    gammaLocal M τl t u = {ω |
      rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) (t - τl + 1) t) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} := by rfl

/-- Process filtration `\mathfrak{F}^{(t)}` generated by matchings `M s` and coins `coins s`
for `s ≤ t`. -/
@[instance_reducible] def processFiltration {V Ω : Type*}
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    (M : ℕ → Ω → Subgraph G) (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t : ℕ) :
    MeasurableSpace Ω :=
  (⨆ s : Set.Iic t, MeasurableSpace.comap (M s.1) inferInstance) ⊔ coinFiltration coins t

/-- Definitional unfolding of `processFiltration`. -/
theorem processFiltration_def {V Ω : Type*} {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t : ℕ) :
    processFiltration M coins t =
      (⨆ s : Set.Iic t, MeasurableSpace.comap (M s.1) inferInstance) ⊔ coinFiltration coins t := by
  rfl

/-- Monotonicity of `processFiltration` in `t`. -/
theorem processFiltration_mono {V Ω : Type*} {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) : Monotone (processFiltration M coins) :=
  fun _ _ ht ↦ sup_le_sup (iSup_le fun s ↦ le_iSup_of_le ⟨s.1, s.2.trans ht⟩ le_rfl)
    (coinFiltration_mono coins ht)

/-- Every `processFiltration M coins t` is a sub-σ-algebra of the ambient measurable space. -/
theorem processFiltration_le {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G}
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hmM : ∀ t, Measurable (M t))
    (hmc : ∀ t e h, Measurable (coins t e h)) (t : ℕ) :
    processFiltration M coins t ≤ ‹MeasurableSpace Ω› :=
  sup_le (iSup_le fun s ↦ (hmM s.1).comap_le) (coinFiltration_le hmc t)

private lemma finite_subgraph_of_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (Subgraph G) :=
  Finite.of_injective (fun H : Subgraph G ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl

private lemma matrixProd_congr_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (A₁ A₂ : ℕ → Matrix V V ℝ) {a b : ℕ}
    (h : ∀ s, a ≤ s → s ≤ b → A₁ s = A₂ s) :
    matrixProd A₁ a b = matrixProd A₂ a b := by
  by_cases hab : a ≤ b
  · simp only [matrixProd_def, hab, ↓reduceIte]
    suffices ∀ len : ℕ, a + len ≤ b + 1 →
        matrixProdFrom A₁ a len = matrixProdFrom A₂ a len by
      exact this (b - a + 1) (by omega)
    intro len hlen
    induction len with
    | zero => simp
    | succ len ih =>
      rw [matrixProdFrom_succ, matrixProdFrom_succ, ih (by omega),
        h (a + len) (by omega) (by omega)]
  · simp [matrixProd_def, hab]

private lemma measurableSet_matching_block {V Ω : Type*} [Finite V]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    (M : ℕ → Ω → Subgraph G) (t : ℕ) (Q : (ℕ → Subgraph G) → Prop)
    (hQ : ∀ m₁ m₂ : ℕ → Subgraph G, (∀ s, 1 ≤ s → s ≤ t → m₁ s = m₂ s) → (Q m₁ ↔ Q m₂)) :
    MeasurableSet[⨆ s : Set.Iic t, MeasurableSpace.comap (M s.1) inferInstance]
      {ω | Q (fun s ↦ M s ω)} := by
  classical
  have := finite_subgraph_of_finite G
  have := Fintype.ofFinite (Finset.Icc 1 t → Subgraph G)
  let extM (f : Finset.Icc 1 t → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ Finset.Icc 1 t then f ⟨s, hs⟩ else ⊥
  have heq : {ω | Q (fun s ↦ M s ω)} =
      ⋃ f ∈ Finset.univ.filter (fun f : Finset.Icc 1 t → Subgraph G ↦ Q (extM f)),
        ⋂ i : Finset.Icc 1 t, {ω | M i.1 ω = f i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iInter, exists_prop]
    constructor
    · intro hω
      let f : Finset.Icc 1 t → Subgraph G := fun i ↦ M i.1 ω
      refine ⟨f, (hQ (fun s ↦ M s ω) (extM f) fun s h1 h2 ↦ ?_).mp hω, fun _ ↦ rfl⟩
      have hs : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨h1, h2⟩
      simp only [extM, hs, ↓reduceDIte, f]
    · rintro ⟨f, hf, hfi⟩
      refine (hQ (extM f) (fun s ↦ M s ω) fun s h1 h2 ↦ ?_).mp hf
      have hs : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨h1, h2⟩
      simp only [extM, hs, ↓reduceDIte, (hfi ⟨s, hs⟩).symm]
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun f _ ↦ MeasurableSet.iInter fun i ↦ ?_
  have hi : i.1 ≤ t := (Finset.mem_Icc.mp i.2).2
  exact (le_iSup (fun s : Set.Iic t ↦ MeasurableSpace.comap (M s.1) inferInstance) ⟨i.1, hi⟩) _
    ⟨{f i}, measurableSet_singleton _, rfl⟩

/-- `gammaGlobal M t` is `processFiltration M coins t`-measurable. -/
theorem measurableSet_processFiltration_gammaGlobal {V Ω : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (t : ℕ) :
    MeasurableSet[processFiltration M coins t] (gammaGlobal M t) := by
  have hQ : ∀ m₁ m₂ : ℕ → Subgraph G, (∀ s, 1 ≤ s → s ≤ t → m₁ s = m₂ s) →
      ((∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (m₁ s)) 1 t) u ≤
        ((Fintype.card V : ℝ) ^ 7)⁻¹) ↔
      (∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (m₂ s)) 1 t) u ≤
        ((Fintype.card V : ℝ) ^ 7)⁻¹)) := fun m₁ m₂ hm ↦ by
    rw [matrixProd_congr_Icc (fun s ↦ balancingMatrix (m₁ s)) (fun s ↦ balancingMatrix (m₂ s))
      fun s h1 h2 ↦ congrArg balancingMatrix (hm s h1 h2)]
  exact (le_sup_left : _ ≤ processFiltration M coins t) _ (measurableSet_matching_block M t _ hQ)

/-- `gammaLocal M τl t u` is `processFiltration M coins t`-measurable. -/
theorem measurableSet_processFiltration_gammaLocal {V Ω : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (τl t : ℕ) (u : V) :
    MeasurableSet[processFiltration M coins t] (gammaLocal M τl t u) := by
  have hQ : ∀ m₁ m₂ : ℕ → Subgraph G, (∀ s, 1 ≤ s → s ≤ t → m₁ s = m₂ s) →
      (rowNormSq (matrixProd (fun s ↦ balancingMatrix (m₁ s)) (t - τl + 1) t) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ ↔
      rowNormSq (matrixProd (fun s ↦ balancingMatrix (m₂ s)) (t - τl + 1) t) u ≤
        (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹) := fun m₁ m₂ hm ↦ by
    rw [matrixProd_congr_Icc (fun s ↦ balancingMatrix (m₁ s)) (fun s ↦ balancingMatrix (m₂ s))
      fun s h1 h2 ↦ congrArg balancingMatrix (hm s (by omega) h2)]
  exact (le_sup_left : _ ≤ processFiltration M coins t) _ (measurableSet_matching_block M t _ hQ)

private lemma isMatching_bot {V : Type*} {G : SimpleGraph V} : (⊥ : Subgraph G).IsMatching :=
  fun v hv ↦ by simp at hv

/-- Any configuration fiber `{ω | hsRun ... t = cfg'}` with random `M` and `coins` is
`processFiltration M coins t`-measurable. -/
theorem measurableSet_processFiltration_hsRun {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    [MeasurableSingletonClass (Subgraph G)] (M : ℕ → Ω → Subgraph G)
    (hM : ∀ s ω, (M s ω).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (t : ℕ) (cfg' : TokenConfig V T) :
    MeasurableSet[processFiltration M coins t]
      {ω | hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t = cfg'} := by
  classical
  have := finite_subgraph_of_finite G
  let extM (f : Finset.Icc 1 t → Subgraph G) (s : ℕ) : Subgraph G :=
    if hs : s ∈ Finset.Icc 1 t then f ⟨s, hs⟩ else ⊥
  let hextM (f : {f : Finset.Icc 1 t → Subgraph G // ∀ i, (f i).IsMatching}) (s : ℕ) :
      (extM f.1 s).IsMatching := by
    dsimp only [extM]
    split_ifs with hs
    · exact f.2 ⟨s, hs⟩
    · exact isMatching_bot
  rw [show {ω | hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t =
        cfg'} =
      ⋃ f : {f : Finset.Icc 1 t → Subgraph G // ∀ i, (f i).IsMatching},
        (⋂ i : Finset.Icc 1 t, {ω | M i.1 ω = f.1 i}) ∩
          {ω | hsRun (extM f.1) (hextM f) (fun s e h ↦ coins s e h ω) cfg₀ t = cfg'} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Subtype.exists]
    constructor
    · intro hω
      let f : Finset.Icc 1 t → Subgraph G := fun i ↦ M i.1 ω
      let hf : ∀ i, (f i).IsMatching := fun i ↦ hM i.1 ω
      refine ⟨f, hf, fun _ ↦ rfl, ?_⟩
      have hcongr : hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t =
          hsRun (extM f) (hextM ⟨f, hf⟩) (fun s e h ↦ coins s e h ω) cfg₀ t :=
        hsRun_congr_pos cfg₀
          (fun s h1 h2 ↦ by
            have hs : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨h1, h2⟩
            simp only [extM, hs, ↓reduceDIte, f])
          (fun _ _ _ ↦ rfl)
      exact hcongr.symm.trans hω
    · rintro ⟨f, hf, hfi, hcfg⟩
      have hcongr : hsRun (extM f) (hextM ⟨f, hf⟩) (fun s e h ↦ coins s e h ω) cfg₀ t =
          hsRun (fun s ↦ M s ω) (fun s ↦ hM s ω) (fun s e h ↦ coins s e h ω) cfg₀ t :=
        hsRun_congr_pos cfg₀
          (fun s h1 h2 ↦ by
            have hs : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨h1, h2⟩
            simp only [extM, hs, ↓reduceDIte, (hfi ⟨s, hs⟩).symm])
          (fun _ _ _ ↦ rfl)
      exact hcongr.symm.trans hcfg]
  refine MeasurableSet.iUnion fun f ↦
    (MeasurableSet.iInter fun i ↦ (le_sup_left : _ ≤ processFiltration M coins t) _ ?_).inter ?_
  · have hi : i.1 ≤ t := (Finset.mem_Icc.mp i.2).2
    exact (le_iSup (fun s : Set.Iic t ↦ MeasurableSpace.comap (M s.1) inferInstance) ⟨i.1, hi⟩) _
      ⟨{f.1 i}, measurableSet_singleton _, rfl⟩
  · exact (le_sup_right : coinFiltration coins t ≤ processFiltration M coins t) _
      (measurableSet_coinFiltration_hsRun (extM f.1) (hextM f) coins cfg₀ t cfg')

/-- `processFiltration M coins t₀` is independent of the future `(M, coins)` process after `t₀`. -/
theorem indep_processFiltration_future {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] {M : ℕ → Ω → Subgraph G} {τg τl : ℕ}
    {P : Measure Ω} (hM : IsGoodMatchingSeq M τg τl P)
    {coins : ℕ → Sym2 V → ℕ → Ω → Bool} (hc : IsFairCoinProcess M coins P) (t₀ : ℕ) :
    Indep (processFiltration M coins t₀)
      (MeasurableSpace.comap
        (fun ω ↦ (fun s : ℕ ↦ M (t₀ + s + 1) ω, fun (s : ℕ) e h ↦ coins (t₀ + s + 1) e h ω))
        inferInstance) P := by
  have hind : Indep
      (MeasurableSpace.comap
        (fun ω ↦ (fun s : Fin (t₀ + 1) ↦ M s.1 ω, fun (s : Fin (t₀ + 1)) e h ↦ coins s.1 e h ω))
        inferInstance)
      (MeasurableSpace.comap
        (fun ω ↦ (fun s : ℕ ↦ M (t₀ + s + 1) ω, fun (s : ℕ) e h ↦ coins (t₀ + s + 1) e h ω))
        inferInstance) P :=
    indepFun_past_future_of_goodMatchingSeq hM hc t₀
  refine indep_of_indep_of_le_left hind ?_
  let pastPair : Ω → (Fin (t₀ + 1) → Subgraph G) × (Fin (t₀ + 1) → Sym2 V → ℕ → Bool) :=
    fun ω ↦ (fun s ↦ M s.1 ω, fun s e h ↦ coins s.1 e h ω)
  rw [processFiltration_def, coinFiltration_def]
  refine sup_le (iSup_le fun s ↦ ?_) (iSup_le fun s ↦ iSup_le fun e ↦ iSup_le fun h ↦ ?_)
  · rw [show M s.1 = (fun p ↦ p.1 ⟨s.1, Nat.lt_succ_of_le s.2⟩) ∘ pastPair from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_pi_apply _).comp measurable_fst).comap_le
  · rw [show coins s.1 e h =
        (fun p ↦ p.2 ⟨s.1, Nat.lt_succ_of_le s.2⟩ e h) ∘ pastPair from rfl,
      ← MeasurableSpace.comap_comp]
    have hm : Measurable (fun p : (Fin (t₀ + 1) → Subgraph G) ×
        (Fin (t₀ + 1) → Sym2 V → ℕ → Bool) ↦ p.2 ⟨s.1, Nat.lt_succ_of_le s.2⟩ e h) :=
      (((@measurable_pi_apply ℕ (fun _ ↦ Bool) _ h).comp
        ((@measurable_pi_apply (Sym2 V) (fun _ ↦ ℕ → Bool) _ e).comp
          (@measurable_pi_apply (Fin (t₀ + 1)) (fun _ ↦ Sym2 V → ℕ → Bool) _
            ⟨s.1, Nat.lt_succ_of_le s.2⟩))).comp measurable_snd)
    exact MeasurableSpace.comap_mono hm.comap_le

/-- Probability lower bound for `gammaGlobal` (Lemma 10, `Camera-Ready-arXiv-long.tex:1424-1438`,
part 1). -/
theorem prob_gammaGlobal_ge {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} (hM : ∀ t ω, (M t ω).IsMatching)
    {τg τl : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmarg : IsMarginallyGoodMatchingSeq M τg τl P) {t : ℕ} (ht : τg ≤ t) :
    1 - ((Fintype.card V : ℝ) ^ 3)⁻¹ ≤ P.real (gammaGlobal M t) := by
  have h1 : 1 - ((Fintype.card V : ℝ) ^ 3)⁻¹ ≤ P.real (gammaGlobal M τg) := by
    simpa [gammaGlobal_def] using ((isMarginallyGoodMatchingSeq_iff M τg τl P).mp hmarg).1 0
  have hsub : gammaGlobal M τg ⊆ gammaGlobal M t := fun ω hω u ↦
    (rowDistSqUniform_matrixProd_antitone (fun s ↦ M s ω) (fun s ↦ hM s ω) u ht).trans (hω u)
  exact h1.trans (measureReal_mono hsub)

/-- Probability lower bound for `gammaLocal` (Lemma 10, `Camera-Ready-arXiv-long.tex:1424-1438`,
part 2). -/
theorem prob_gammaLocal_ge {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} {M : ℕ → Ω → Subgraph G} {τg τl : ℕ} {P : Measure Ω}
    (hmarg : IsMarginallyGoodMatchingSeq M τg τl P)
    {t : ℕ} (ht : τl ≤ t) (u : V) :
    1 - (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ ≤ P.real (gammaLocal M τl t u) := by
  have heq : gammaLocal M τl t u =
      {ω | rowNormSq (matrixProd (fun s ↦ balancingMatrix (M s ω)) ((t - τl) + 1)
        ((t - τl) + τl)) u ≤ (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} := by
    ext ω
    simp [gammaLocal_def, Nat.sub_add_cancel ht]
  rw [heq]
  exact ((isMarginallyGoodMatchingSeq_iff M τg τl P).mp hmarg).2 (t - τl) u

/-- Criterion specialized to `gammaGlobal` outcomes: a fixed
sequence satisfying the `Γ_g^{(t)}` bound (`t ≥ 1`) is `(n * (log n)^7, 1/n)`-smoothing. -/
theorem isSmoothingSeq_of_gammaGlobal_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M' : ℕ → Subgraph G} (hM' : ∀ s, (M' s).IsMatching)
    {t : ℕ} (ht : 1 ≤ t) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hg : ∀ u : V, rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M' s)) 1 t) u ≤
      ((Fintype.card V : ℝ) ^ 7)⁻¹) :
    IsSmoothingSeq M' t ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) ^ 7)
      ((Fintype.card V : ℝ)⁻¹) := by
  have h3 := three_le_card_of_le_log hn
  let n : ℝ := (Fintype.card V : ℝ)
  let x : ℝ := Real.log n
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hx_pos : 0 < x := by dsimp only [x]; linarith
  have hK_pos : 0 < n * x ^ 7 := by positivity
  have hpoly : 4 * x ^ 14 ≤ n := by
    have h := card_ge_poly14_of_le_log hn
    change (10 ^ 6 : ℝ) * x ^ 14 ≤ n at h
    have hx14 : 0 ≤ x ^ 14 := by positivity
    linarith
  refine isSmoothingSeq_of_rowDistSqUniform_le M' hM' ht hK_pos (inv_nonneg.mpr hn_pos.le) fun u ↦
    (hg u).trans ?_
  have hmul : 4 * x ^ 14 * n ^ 6 ≤ n ^ 7 := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0 : ℝ) ≤ n ^ 6)
    linarith [show n * n ^ 6 = n ^ 7 by ring]
  have heq : (n⁻¹ / (2 * (n * x ^ 7) * n)) ^ 2 = (4 * x ^ 14 * n ^ 6)⁻¹ := by
    field_simp [hn_pos.ne', hx_pos.ne']
    ring
  rw [show ((Fintype.card V : ℝ) ^ 7)⁻¹ = (n ^ 7)⁻¹ by rfl,
    show (((Fintype.card V : ℝ)⁻¹) /
      (2 * ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) ^ 7) *
        (Fintype.card V : ℝ))) ^ 2 = (n⁻¹ / (2 * (n * x ^ 7) * n)) ^ 2 by rfl, heq]
  exact inv_anti₀ (by positivity) hmul

end GlobalAndLocalEvents

section CollisionBounds

/-- Number of other tokens `j ≠ i` colliding with token `i` on the same vertex (`Z_i`). -/
noncomputable def collisionCount {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (i : T) : ℕ := by
  classical
  exact ((Finset.univ.erase i).filter fun j : T ↦ cfg.loc j = cfg.loc i).card

/-- Definitional unfolding of `collisionCount`. -/
theorem collisionCount_def {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (i : T) :
    collisionCount cfg i = by
      classical
      exact ((Finset.univ.erase i).filter fun j : T ↦ cfg.loc j = cfg.loc i).card := by rfl

/-- Double-sum indicator expansion of `collisionCount`:
`Z_i = ∑ v ∈ V, ∑ j ≠ i, 1_{loc i = v ∧ loc j = v}`. -/
theorem collisionCount_eq_sum {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (cfg : TokenConfig V T) (i : T) :
    (collisionCount cfg i : ℝ) =
      ∑ v : V, ∑ j ∈ Finset.univ.erase i,
        if cfg.loc i = v ∧ cfg.loc j = v then (1 : ℝ) else 0 := by
  classical
  rw [collisionCount_def, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.univ.erase i,
      (∑ v : V, if cfg.loc i = v ∧ cfg.loc j = v then (1 : ℝ) else 0) =
        if cfg.loc j = cfg.loc i then (1 : ℝ) else 0 := fun j _ ↦ by
    by_cases hij : cfg.loc j = cfg.loc i
    · simp only [hij, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (cfg.loc i)
        (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
      simp
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun v _ ↦ by
        simp only [ite_eq_right_iff]
        intro h
        exact absurd (h.2.trans h.1.symm) hij
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  congr 1
  ext j
  simp

/-- `collisionCount cfg i + 1 = cfg.load (cfg.loc i)`. -/
theorem collisionCount_add_one_eq_load {V T : Type*} [Fintype T] (cfg : TokenConfig V T)
    (i : T) : collisionCount cfg i + 1 = cfg.load (cfg.loc i) := by
  classical
  rw [collisionCount_def, TokenConfig.load_def]
  have hpart : Finset.univ.filter (fun j : T ↦ cfg.loc j = cfg.loc i) =
      insert i ((Finset.univ.erase i).filter fun j : T ↦ cfg.loc j = cfg.loc i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hpart, Finset.card_insert_of_notMem (by simp)]

/-- In a valid configuration, `L + 1 ≤ cfg.height i` implies `L ≤ collisionCount cfg i`. -/
theorem le_collisionCount_of_le_height {V T : Type*} [Fintype T] {cfg : TokenConfig V T}
    (hvalid : IsValidConfig cfg) {i : T} {L : ℕ} (hhi : L + 1 ≤ cfg.height i) :
    L ≤ collisionCount cfg i := by
  have hle : cfg.height i ≤ cfg.load (cfg.loc i) := (((isValidConfig_def cfg).mp hvalid).1 i).2
  have hadd := collisionCount_add_one_eq_load cfg i
  omega

/-- Universal upper bound `collisionCount cfg i ≤ Fintype.card T`. -/
theorem collisionCount_le_card {V T : Type*} [Fintype T] (cfg : TokenConfig V T) (i : T) :
    collisionCount cfg i ≤ Fintype.card T := by
  have := collisionCount_add_one_eq_load cfg i
  have : cfg.load (cfg.loc i) ≤ Fintype.card T := by
    classical
    rw [TokenConfig.load_def]
    exact Finset.card_le_univ _
  omega

private lemma measurableSet_hsRun_loc {V T Ω : Type*} [Finite V] [Fintype T]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ t, (M t).IsMatching)
    (coins : ℕ → Sym2 V → ℕ → Ω → Bool) (cfg₀ : TokenConfig V T) (r : ℕ) (i : T) (w : V) :
    MeasurableSet[coinFiltration coins r]
      {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i = w} := by
  classical
  have : Countable (TokenConfig V T) :=
    Function.Injective.countable (f := fun c : TokenConfig V T ↦ (c.loc, c.height)) fun _ _ h ↦ by
      ext j <;> [exact congrFun (Prod.ext_iff.mp h).1 j; exact congrFun (Prod.ext_iff.mp h).2 j]
  rw [show {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r).loc i = w} =
      ⋃ c : {c : TokenConfig V T // c.loc i = w},
        {ω | hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ r = c.1} by ext; simp]
  exact MeasurableSet.iUnion fun c ↦ measurableSet_coinFiltration_hsRun M hM coins cfg₀ r c.1

/-- Negative-association upper bound for a fixed matching sequence `M`
conditioned on a `coinFiltration coins t₁`-measurable event `A ⊆ {ω | (hsRun ... t₁).loc = w₁}`
with `P A ≠ 0`. -/
theorem collision_expectation_fixed_cond_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (w₁ : T → V) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins t₁] A)
    (hAw : A ⊆ {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₁).loc = w₁})
    (hPA : P A ≠ 0) (i : T) :
    ∫ ω, (collisionCount (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂) i : ℝ) ∂(P[|A]) ≤
      ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ w v) *
        ((Finset.univ.filter fun j : T ↦ w₁ j = w).card : ℝ) := by
  classical
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA
  let E (v : V) (j : T) : Set Ω :=
    {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc i = v ∧
      (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc j = v}
  have hEm (v : V) (j : T) : MeasurableSet (E v j) :=
    (coinFiltration_le hmeas t₂ _ (measurableSet_hsRun_loc M hM coins cfg₀ t₂ i v)).inter
      (coinFiltration_le hmeas t₂ _ (measurableSet_hsRun_loc M hM coins cfg₀ t₂ j v))
  have hpt : ∀ ω, (collisionCount (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂) i : ℝ) =
      ∑ v : V, ∑ j ∈ Finset.univ.erase i, (E v j).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [collisionCount_eq_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hω : ω ∈ E v j
    · simp only [Set.indicator_of_mem hω, E, Set.mem_ofPred_eq] at hω ⊢; simp [hω]
    · simp only [Set.indicator_of_notMem hω, E, Set.mem_ofPred_eq] at hω ⊢; simp [hω]
  have hi_ind (v : V) (j : T) : Integrable ((E v j).indicator (fun _ ↦ (1 : ℝ))) (P[|A]) :=
    (integrable_const _).indicator (hEm v j)
  have hint_eq :
      ∫ ω, (collisionCount (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂) i : ℝ) ∂(P[|A]) =
        ∑ v : V, ∑ j ∈ Finset.univ.erase i, (P[|A]).real (E v j) := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun v _ ↦ integrable_finsetSum _ fun j _ ↦ hi_ind v j]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi_ind v j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ (hEm v j), smul_eq_mul, mul_one]
  have hna (v : V) (j : T) (hj : j ∈ Finset.univ.erase i) :
      (P[|A]).real (E v j) ≤
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ j) v := by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hE_eq : E v j = ⋂ k ∈ ({i, j} : Finset T),
        {ω | (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂).loc k ∈ ({v} : Finset V)} := by
      ext ω; simp [E, Finset.mem_insert, Finset.mem_singleton]
    have hna' := hsRun_negAssoc_cond M hM coins cfg₀ hvalid hmeas hfair hind ht w₁ {i, j} {v}
      hA hAw hPA
    have hprod_eq : (∏ k ∈ ({i, j} : Finset T),
        matrixEntrySetSum (matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂)
          (w₁ k) {v}) =
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
        matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ j) v := by
      rw [Finset.prod_pair hne.symm]
      simp [matrixEntrySetSum_def]
    rw [hE_eq]
    exact hna'.1.trans_eq (hna'.2.trans hprod_eq)
  have hPds : matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) _ _
  have hPnn (u v : V) : 0 ≤ matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ u v :=
    nonneg_of_mem_doublyStochastic hPds
  rw [hint_eq]
  calc ∑ v : V, ∑ j ∈ Finset.univ.erase i, (P[|A]).real (E v j)
      ≤ ∑ v : V, ∑ j ∈ Finset.univ.erase i,
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ j) v :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun j hj ↦ hna v j hj
    _ ≤ ∑ v : V, ∑ j : T,
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ j) v := by
        refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset i Finset.univ) fun j _ _ ↦ mul_nonneg (hPnn _ _) (hPnn _ _)
    _ = ∑ v : V, ∑ w : V, ∑ _ ∈ Finset.univ.filter (fun j : T ↦ w₁ j = w),
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ w v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_fiberwise Finset.univ w₁]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ w : V, (∑ v : V,
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ (w₁ i) v *
          matrixProd (fun s ↦ balancingMatrix (M s)) (t₁ + 1) t₂ w v) *
          ((Finset.univ.filter fun j : T ↦ w₁ j = w).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum, mul_comm]

/-- Specialization of `collision_expectation_fixed_cond_le` at `t₁ = 0` (`A = univ`, unconditional
expectation from initial configuration `cfg₀`). -/
theorem collision_expectation_fixed_zero_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (t₂ : ℕ) (i : T) :
    ∫ ω, (collisionCount (hsRun M hM (fun s e h ↦ coins s e h ω) cfg₀ t₂) i : ℝ) ∂P ≤
      ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M s)) 1 t₂ (cfg₀.loc i) v *
        matrixProd (fun s ↦ balancingMatrix (M s)) 1 t₂ w v) *
        (cfg₀.load w : ℝ) := by
  have h := collision_expectation_fixed_cond_le M hM coins cfg₀ hvalid hmeas hfair hind
    (Nat.zero_le t₂) cfg₀.loc MeasurableSet.univ (fun _ _ ↦ by simp [hsRun_zero])
    (by simp) i
  rw [cond_univ] at h
  refine h.trans_eq (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [TokenConfig.load_def]
  refine congrArg (fun k : ℕ ↦ _ * (k : ℝ)) (congrArg Finset.card ?_)
  ext j
  simp

/-- Milestone specialization of `collision_expectation_fixed_cond_le`
at `(t₁, t₂) = (e(k - 1), e(k))` (`k ≥ 1`). -/
theorem collision_expectation_milestone_le {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    [MeasurableSpace Ω] {G : SimpleGraph V} (M : ℕ → Subgraph G)
    (hM : ∀ t, (M t).IsMatching) (coins : ℕ → Sym2 V → ℕ → Ω → Bool)
    (cfg₀ : TokenConfig V T) (hvalid : IsValidConfig cfg₀) {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ t e h, Measurable (coins t e h))
    (hfair : ∀ t e h, P.real {ω | coins t e h ω = true} = 1 / 2)
    (hind : iIndepFun (fun p : ℕ × Sym2 V × ℕ ↦ coins p.1 p.2.1 p.2.2) P)
    (τg τl : ℕ) {k : ℕ} (hk : 1 ≤ k) (w₁ : T → V) {A : Set Ω}
    (hA : MeasurableSet[coinFiltration coins (milestone τg τl (k - 1))] A)
    (hAw : A ⊆ {ω | (hsRun M hM (fun s e h ↦ coins s e h ω)
      cfg₀ (milestone τg τl (k - 1))).loc = w₁})
    (hPA : P A ≠ 0) (i : T) :
    ∫ ω, (collisionCount (hsRun M hM (fun s e h ↦ coins s e h ω)
        cfg₀ (milestone τg τl k)) i : ℝ) ∂(P[|A]) ≤
      ∑ w : V, (∑ v : V,
        matrixProd (fun s ↦ balancingMatrix (M s))
          (milestone τg τl (k - 1) + 1) (milestone τg τl k) (w₁ i) v *
        matrixProd (fun s ↦ balancingMatrix (M s))
          (milestone τg τl (k - 1) + 1) (milestone τg τl k) w v) *
        ((Finset.univ.filter fun j : T ↦ w₁ j = w).card : ℝ) :=
  collision_expectation_fixed_cond_le M hM coins cfg₀ hvalid hmeas hfair hind
    (by rw [← milestone_pred_add τg τl hk]; exact Nat.le_add_right _ _)
    w₁ hA hAw hPA i

end CollisionBounds

end Papers.arxiv_2510_15473
