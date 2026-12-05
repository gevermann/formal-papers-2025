module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl D. Offner, "A Best Possible General
   Form of the Master Theorem for Divide-and-Conquer Recurrences", arXiv:2507.16064,
   https://arxiv.org/abs/2507.16064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.DiracCombination
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Master Theorem and Dirac-Measure Recurrence Bridge

Formalizes Section 2 and Section 4 of the paper:
- `isTheta_iff_exists_pos_bounds`: equivalence between `f =Θ[atTop] g` and positive constant
  bounds for eventually nonnegative `f` and positive `g`.
- `master_theorem_of_approx_case{1,2,3}` and `master_theorem_{floor,ceil}_case{1,2,3}`: unified
  three-case Master Theorem for `|(r n : ℝ) - n / b| ≤ 1` plus floor/ceiling corollaries.
- `merge_sort_recurrence_*`, `strassen_recurrence_*`, `mergeSortWitness`, `strassenWitness`:
  Merge Sort and Strassen recurrence bounds and explicit nonnegative witnesses.
- `diracBranchMeasure` and its Bochner integral bridge (`integral_diracBranchMeasure_eq_sum`,
  `sum_rpow_neg_eq_one_iff_integral`, `recurrence_sum_iff_integral`, `rpow_solution_*`).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16064

open Asymptotics Filter MeasureTheory

/-! ### Asymptotic Theta Equivalences -/

/-- For an eventually nonnegative sequence `f` and an eventually positive sequence `g`,
`f =Θ[atTop] g` holds if and only if there exist positive constants `c₁, c₂` bracketing `f`
by `c₁ * g n ≤ f n ≤ c₂ * g n` for all sufficiently large `n`. -/
theorem isTheta_iff_exists_pos_bounds {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 < g n) :
    f =Θ[atTop] g ↔
      ∃ c₁ c₂, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ n in atTop, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n := by
  constructor
  · intro hΘ
    obtain ⟨C₂, hC₂⟩ := hΘ.1.bound
    obtain ⟨C₁, hC₁⟩ := hΘ.2.bound
    refine ⟨(max C₁ 1)⁻¹, max C₂ 1, by positivity, by positivity, ?_⟩
    filter_upwards [hf, hg, hC₂, hC₁] with n hfn hgn h2 h1
    rw [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn.le] at h1 h2
    exact ⟨(inv_mul_le_iff₀ (by positivity)).mpr
      (h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) hfn)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hgn.le)⟩
  · rintro ⟨c₁, c₂, hc₁, _, h⟩
    refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
    · filter_upwards [hf, hg, h] with n hfn hgn ⟨_, h2⟩
      rwa [Real.norm_of_nonneg hfn, Real.norm_of_nonneg hgn.le]
    · filter_upwards [hf, hg, h] with n hfn hgn ⟨h1, _⟩
      rw [Real.norm_of_nonneg hgn.le, Real.norm_of_nonneg hfn]
      exact (le_inv_mul_iff₀ hc₁).mpr h1

/-! ### Discrete Recurrence Unrolling -/

private lemma abs_floor_div_sub_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    |(Nat.floor ((n : ℝ) / b) : ℝ) - (n : ℝ) / b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hb.le),
    Nat.lt_floor_add_one ((n : ℝ) / b)]

private lemma abs_ceil_div_sub_le {b : ℝ} (hb : 0 < b) (n : ℕ) :
    |(Nat.ceil ((n : ℝ) / b) : ℝ) - (n : ℝ) / b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Nat.le_ceil ((n : ℝ) / b),
    Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hb.le)]

private lemma abs_nat_div_two_sub_le (n : ℕ) :
    |((n / 2 : ℕ) : ℝ) - (n : ℝ) / 2| ≤ 1 := by
  have hdiv : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n 2
  have hmod_le : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt n (by decide : 0 < 2))
  rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) from Nat.cast_nonneg _]

private lemma master_cut {b : ℝ} (hb : 1 < b) {P : ℕ → Prop} (hP : ∀ᶠ u in atTop, P u)
    {n₀ : ℕ} (hn₀ : ∀ u, P u → n₀ ≤ u) :
    ∃ M₁ : ℕ, n₀ ≤ M₁ ∧ 1 ≤ M₁ ∧ 5 * (b / (b - 1)) ≤ (M₁ : ℝ) ∧ ∀ u ≥ M₁, P u := by
  rw [eventually_atTop] at hP; obtain ⟨N, hN⟩ := hP
  have hC : 0 < b / (b - 1) := div_pos (lt_trans zero_lt_one hb) (sub_pos.mpr hb)
  let M₁ := max N (Nat.ceil (5 * (b / (b - 1))) + 1)
  have h5C : 5 * (b / (b - 1)) ≤ (M₁ : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _))
  exact ⟨M₁, hn₀ M₁ (hN M₁ (le_max_left _ _)),
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h5C), h5C,
    fun u hu ↦ hN u (le_trans (le_max_left _ _) hu)⟩

private lemma iter_step_lt {b : ℝ} (hb : 1 < b) {r : ℕ → ℕ} {M₁ : ℕ}
    (hr : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1)
    (hM₁ : b / (b - 1) < (M₁ : ℝ)) {u : ℕ} (hu : M₁ ≤ u) : r u < u := by
  have hMb : b / (b - 1) < (u : ℝ) := lt_of_lt_of_le hM₁ (Nat.cast_le.mpr hu)
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  rw [div_lt_iff₀ (sub_pos.mpr hb)] at hMb
  have hlt : (u : ℝ) / b + 1 < (u : ℝ) := by rw [div_add_one hb0.ne', div_lt_iff₀ hb0]; linarith
  exact Nat.cast_lt.mp (lt_of_le_of_lt (by linarith [(abs_le.mp (hr u hu)).2]) hlt)

private lemma exists_iter_below {b : ℝ} (hb : 1 < b) {r : ℕ → ℕ} {M₁ : ℕ}
    (hr : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1)
    (hM₁ : b / (b - 1) < (M₁ : ℝ)) {n : ℕ} (hn : M₁ ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (∀ j < k, M₁ ≤ r^[j] n) ∧ r^[k] n < M₁ := by
  have hex : ∃ k : ℕ, r^[k] n < M₁ := by
    by_contra hno; push Not at hno
    have hdec : ∀ m : ℕ, r^[m] n + m ≤ n := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hlt := iter_step_lt hb hr hM₁ (hno m)
        rw [Function.iterate_succ_apply']; omega
    have := hdec (n + 1); omega
  classical
  let k := Nat.find hex
  have hk_lt : r^[k] n < M₁ := Nat.find_spec hex
  exact ⟨k, Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, Function.iterate_zero_apply] at hk_lt; omega,
    fun j hj ↦ Nat.le_of_not_lt (Nat.find_min hex hj), hk_lt⟩

private lemma iter_geom_error_bound {b : ℝ} (hb : 1 < b) {r : ℕ → ℕ} {M₁ : ℕ}
    (hr : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1) (n j : ℕ)
    (hge : ∀ i < j, M₁ ≤ r^[i] n) :
    |((r^[j] n : ℕ) : ℝ) - (n : ℝ) / b ^ j| ≤ (b / (b - 1)) * (1 - (b⁻¹) ^ j) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  induction j with
  | zero => simp
  | succ j ih =>
    have htri := abs_add_le (((r (r^[j] n) : ℕ) : ℝ) - ((r^[j] n : ℕ) : ℝ) / b)
      ((((r^[j] n : ℕ) : ℝ) - (n : ℝ) / b ^ j) / b)
    have hdiv : |(((r^[j] n : ℕ) : ℝ) - (n : ℝ) / b ^ j) / b| ≤
        (b / (b - 1)) * (1 - (b⁻¹) ^ j) / b := by
      rw [abs_div, abs_of_pos hb0]
      exact div_le_div_of_nonneg_right (ih fun i hi ↦ hge i (Nat.lt_succ_of_lt hi)) hb0.le
    have hcalc : 1 + (b / (b - 1)) * (1 - (b⁻¹) ^ j) / b =
        (b / (b - 1)) * (1 - (b⁻¹) ^ (j + 1)) := by
      rw [pow_succ']; field_simp [hb0.ne', (sub_pos.mpr hb).ne']; ring
    have hstep := hr (r^[j] n) (hge j (Nat.lt_succ_self j))
    rw [show ((r^[j + 1] n : ℕ) : ℝ) - (n : ℝ) / b ^ (j + 1) =
      (((r (r^[j] n) : ℕ) : ℝ) - ((r^[j] n : ℕ) : ℝ) / b) +
        (((r^[j] n : ℕ) : ℝ) - (n : ℝ) / b ^ j) / b by
      rw [Function.iterate_succ_apply', pow_succ]; ring]; linarith

private lemma iter_unroll_recurrence {a : ℝ} {r : ℕ → ℕ} {g T : ℕ → ℝ} {n₀ M₁ : ℕ}
    (hM₁ : n₀ ≤ M₁) (hrec : ∀ n ≥ n₀, T n = a * T (r n) + g n) (n : ℕ) :
    ∀ k : ℕ, (∀ j < k, M₁ ≤ r^[j] n) →
      T n = a ^ k * T (r^[k] n) + ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hge
    have hstep := hrec (r^[k] n) (le_trans hM₁ (hge k (Nat.lt_succ_self k)))
    rw [ih (fun j hj ↦ hge j (Nat.lt_succ_of_lt hj)), hstep,
      Function.iterate_succ_apply', Finset.sum_range_succ, pow_succ]; ring

private lemma rpow_logb_mul_pow {a b : ℝ} (ha : 0 < a) (hb : 1 < b) (j : ℕ) :
    a ^ j = (b ^ j) ^ Real.logb b a := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  symm; rw [← Real.rpow_natCast b j, ← Real.rpow_mul hb0.le, mul_comm (j : ℝ),
    Real.rpow_mul hb0.le, Real.rpow_logb hb0 hb.ne' ha, Real.rpow_natCast]

private lemma logb_nonneg_of_one_lt {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b) : 0 ≤ Real.logb b a := by
  rw [Real.logb]; exact div_nonneg (Real.log_nonneg ha) (Real.log_pos hb).le

private lemma master_unroll_package {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {r : ℕ → ℕ} {g T : ℕ → ℝ} {n₀ M₁ : ℕ} (hMn₀ : n₀ ≤ M₁)
    (hr : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1) (hM₅C : 5 * (b / (b - 1)) ≤ (M₁ : ℝ))
    (hT_nonneg : ∀ n : ℕ, 0 ≤ T n) (hrec : ∀ n ≥ n₀, T n = a * T (r n) + g n)
    {n : ℕ} (hn : M₁ ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ j < k, M₁ ≤ r^[j] n ∧ (3 / 4 : ℝ) * ((n : ℝ) / b ^ j) ≤ (r^[j] n : ℝ) ∧
        (r^[j] n : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / b ^ j)) ∧
      r^[k] n < M₁ ∧ (r^[k - 1] n : ℝ) < b * ((M₁ : ℝ) + 1) ∧
      (n : ℝ) / ((M₁ : ℝ) + b / (b - 1)) < b ^ k ∧
      b ^ k ≤ ((5 * b) / (4 * (M₁ : ℝ))) * (n : ℝ) ∧
      T n = a ^ k * T (r^[k] n) + ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) ∧
      a ^ k * T (r^[k] n) ≤ ((5 * b) / (4 * (M₁ : ℝ))) ^ Real.logb b a *
        (∑ m ∈ Finset.range M₁, T m) * (n : ℝ) ^ Real.logb b a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set C : ℝ := b / (b - 1)
  have hC : 0 < C := div_pos hb0 (sub_pos.mpr hb)
  have hMC : C < (M₁ : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M₁ : ℝ) := lt_trans hC hMC
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hM_pos (Nat.cast_le.mpr hn)
  obtain ⟨k, hk_pos, hk_ge, hk_lt⟩ := exists_iter_below hb hr hMC hn
  have hband : ∀ j ≤ k, |((r^[j] n : ℕ) : ℝ) - (n : ℝ) / b ^ j| ≤ C := fun j hj ↦
    (iter_geom_error_bound hb hr n j fun i hi ↦ hk_ge i (lt_of_lt_of_le hi hj)).trans
      (by nlinarith [pow_nonneg (inv_nonneg.mpr hb0.le) j])
  have hj_info : ∀ j < k, M₁ ≤ r^[j] n ∧
      (3 / 4 : ℝ) * ((n : ℝ) / b ^ j) ≤ (r^[j] n : ℝ) ∧
      (r^[j] n : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / b ^ j) := fun j hj ↦ by
    have herr := abs_le.mp (hband j hj.le)
    have huM : (M₁ : ℝ) ≤ (r^[j] n : ℝ) := Nat.cast_le.mpr (hk_ge j hj)
    exact ⟨hk_ge j hj, by linarith, by linarith⟩
  have hkm : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
  have hkm_lt : (r^[k - 1] n : ℝ) < b * ((M₁ : ℝ) + 1) := by
    have hstep := (abs_le.mp (hr (r^[k - 1] n) (hk_ge (k - 1) hkm))).1
    rw [← show r^[k] n = r (r^[k - 1] n) by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, Function.iterate_succ_apply']] at hstep
    have hlt_real : (r^[k] n : ℝ) < (M₁ : ℝ) := Nat.cast_lt.mpr hk_lt
    linarith [(div_lt_iff₀ hb0).mp (by linarith : (r^[k - 1] n : ℝ) / b < (M₁ : ℝ) + 1)]
  have hbk_low : (n : ℝ) / ((M₁ : ℝ) + C) < b ^ k := by
    have herr_k := (abs_le.mp (hband k le_rfl)).1
    have hlt_real : (r^[k] n : ℝ) < (M₁ : ℝ) := Nat.cast_lt.mpr hk_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (pow_pos hb0 k)).mp (by linarith : (n : ℝ) / b ^ k < (M₁ : ℝ) + C)]
  have hbk_high : b ^ k ≤ ((5 * b) / (4 * (M₁ : ℝ))) * (n : ℝ) := by
    have hM_km : (M₁ : ℝ) ≤ (r^[k - 1] n : ℝ) := Nat.cast_le.mpr (hk_ge (k - 1) hkm)
    have hlow_prev : (4 / 5 : ℝ) * (M₁ : ℝ) ≤ (n : ℝ) / b ^ (k - 1) := by
      linarith [(hj_info (k - 1) hkm).2.2]
    have hpow : b ^ k = b ^ (k - 1) * b := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
    rw [le_div_iff₀ (pow_pos hb0 (k - 1))] at hlow_prev
    calc b ^ k = (b ^ (k - 1) * (4 * (M₁ : ℝ)) * b) / (4 * (M₁ : ℝ)) := by
          rw [hpow]; field_simp [hM_pos.ne']
      _ ≤ (5 * (n : ℝ) * b) / (4 * (M₁ : ℝ)) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ = ((5 * b) / (4 * (M₁ : ℝ))) * (n : ℝ) := by ring
  have hTk : a ^ k * T (r^[k] n) ≤ ((5 * b) / (4 * (M₁ : ℝ))) ^ Real.logb b a *
      (∑ m ∈ Finset.range M₁, T m) * (n : ℝ) ^ Real.logb b a := by
    have hT_le := Finset.single_le_sum (fun m _ ↦ hT_nonneg m) (Finset.mem_range.mpr hk_lt)
    have ha_le : a ^ k ≤
        ((5 * b) / (4 * (M₁ : ℝ))) ^ Real.logb b a * (n : ℝ) ^ Real.logb b a := by
      rw [rpow_logb_mul_pow ha0 hb k, ← Real.mul_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow (pow_nonneg hb0.le k) hbk_high (logb_nonneg_of_one_lt ha hb)
    linarith [mul_le_mul ha_le hT_le (hT_nonneg _) (by positivity)]
  exact ⟨k, hk_pos, hj_info, hk_lt, hkm_lt, hbk_low, hbk_high,
    iter_unroll_recurrence hMn₀ hrec n k hk_ge, hTk⟩

/-! ### Classical Three-Case Master Theorem -/

private lemma logb_two_pos {x : ℝ} (hx : 1 < x) : 0 < Real.logb 2 x := by
  rw [Real.logb]; exact div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

/-- Classical Master Theorem, Case 1, for any subproblem size map `r` within `1` of `n / b`:
if `g` is eventually positive and `g n = O(n^(log_b a - ε))` for some `ε > 0`, then
`T n = Θ(n^(log_b a))`. -/
theorem master_theorem_of_approx_case1 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n : ℕ, 0 ≤ T n) {n₀ : ℕ} {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, |(r n : ℝ) - (n : ℝ) / b| ≤ 1)
    (hrec : ∀ n ≥ n₀, T n = a * T (r n) + g n) {ε : ℝ} (hε : 0 < ε)
    (hg : g =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (Real.logb b a - ε)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set p : ℝ := Real.logb b a
  have hp : 0 ≤ p := logb_nonneg_of_one_lt ha hb
  obtain ⟨K₀, hK₀⟩ := hg.bound
  set K : ℝ := max K₀ 1
  have hK : 0 < K := by positivity
  obtain ⟨M₁, hMn₀, hM_pos, hM₅C, hM⟩ := master_cut hb
    ((eventually_ge_atTop n₀).and (hg_pos.and (hr.and hK₀))) (fun _ h ↦ h.1)
  have hr_M : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1 := fun u hu ↦ (hM u hu).2.2.1
  have hg_M : ∀ u ≥ M₁, 0 < g u := fun u hu ↦ (hM u hu).2.1
  have hK_M : ∀ u ≥ M₁, g u ≤ K * (u : ℝ) ^ (p - ε) := fun u hu ↦ by
    have hrp : 0 ≤ (u : ℝ) ^ (p - ε) :=
      Real.rpow_nonneg (Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hu)).le _
    have hnorm := (hM u hu).2.2.2
    rw [Real.norm_of_nonneg (hg_M u hu).le, Real.norm_of_nonneg hrp] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrp)
  set C : ℝ := b / (b - 1)
  have hC : 0 < C := div_pos hb0 (sub_pos.mpr hb)
  set U₁ : ℕ := Nat.ceil (b * ((M₁ : ℝ) + 1)) + 1
  have hU₁ : ∀ {x : ℝ}, x < b * ((M₁ : ℝ) + 1) → x < (U₁ : ℝ) := fun hx ↦ by
    have h3 : (Nat.ceil (b * ((M₁ : ℝ) + 1)) : ℝ) < (U₁ : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_succ_self _)
    linarith [Nat.le_ceil (b * ((M₁ : ℝ) + 1))]
  set S_g : Finset ℕ := Finset.Icc M₁ U₁
  have hS_ne : S_g.Nonempty := ⟨M₁, Finset.mem_Icc.mpr ⟨le_rfl,
    (Nat.cast_lt.mp (hU₁ (by nlinarith : (M₁ : ℝ) < b * ((M₁ : ℝ) + 1)))).le⟩⟩
  let g_min : ℝ := S_g.inf' hS_ne g
  have hg_min_pos : 0 < g_min :=
    (Finset.lt_inf'_iff _).mpr fun u hu ↦ hg_M u (Finset.mem_Icc.mp hu).1
  set c₁ : ℝ := (1 / (b * ((M₁ : ℝ) + C))) ^ p * g_min
  set α : ℝ := max ((5 / 4 : ℝ) ^ (p - ε)) ((3 / 4 : ℝ) ^ (p - ε))
  have hbe_gt1 : 1 < b ^ ε := Real.one_lt_rpow hb hε
  have hbe_sub : 0 < b ^ ε - 1 := sub_pos.mpr hbe_gt1
  set C₀ : ℝ := ((5 * b) / (4 * (M₁ : ℝ))) ^ p * (∑ m ∈ Finset.range M₁, T m)
  set C_sum : ℝ := K * α * (((5 * b) / (4 * (M₁ : ℝ))) ^ ε / (b ^ ε - 1))
  set c₂ : ℝ := max (C₀ + C_sum) 1
  rw [isTheta_iff_exists_pos_bounds (Eventually.of_forall hT_nonneg)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _⟩)]
  refine ⟨c₁, c₂, mul_pos (Real.rpow_pos_of_pos (by positivity) _) hg_min_pos, by positivity,
    eventually_atTop.mpr ⟨M₁, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM_pos hn)
  obtain ⟨k, hk_pos, hj_info, _, hkm_lt, hbk_low, hbk_high, hunroll, hTk⟩ :=
    master_unroll_package ha hb hMn₀ hr_M hM₅C hT_nonneg hrec hn
  constructor
  · have hkm : k - 1 < k := Nat.sub_lt hk_pos zero_lt_one
    have hg_km : g_min ≤ g (r^[k - 1] n) := Finset.inf'_le g
      (Finset.mem_Icc.mpr ⟨(hj_info (k - 1) hkm).1, (Nat.cast_lt.mp (hU₁ hkm_lt)).le⟩)
    have hsum_single := Finset.single_le_sum (f := fun j ↦ a ^ j * g (r^[j] n))
      (fun j hj ↦ mul_nonneg (pow_nonneg ha0.le j)
        (hg_M _ (hj_info j (Finset.mem_range.mp hj)).1).le) (Finset.mem_range.mpr hkm)
    have hTk_nn : 0 ≤ a ^ k * T (r^[k] n) := mul_nonneg (pow_nonneg ha0.le k) (hT_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hg_km (pow_nonneg ha0.le (k - 1))
    have hbk_km : (1 / (b * ((M₁ : ℝ) + C))) * (n : ℝ) ≤ b ^ (k - 1) := by
      have hk_eq : b ^ k = b ^ (k - 1) * b := by
        conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
      rw [hk_eq, div_lt_iff₀ (by positivity)] at hbk_low
      rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    have ha_km : (1 / (b * ((M₁ : ℝ) + C))) ^ p * (n : ℝ) ^ p ≤ a ^ (k - 1) := by
      rw [rpow_logb_mul_pow ha0 hb (k - 1), ← Real.mul_rpow (by positivity) hn_pos.le]
      exact Real.rpow_le_rpow (by positivity) hbk_km hp
    have hmul := mul_le_mul_of_nonneg_right ha_km hg_min_pos.le
    linarith [show c₁ * (n : ℝ) ^ p =
      ((1 / (b * ((M₁ : ℝ) + C))) ^ p * (n : ℝ) ^ p) * g_min by dsimp [c₁]; ring]
  · have hterm : ∀ j ∈ Finset.range k,
        a ^ j * g (r^[j] n) ≤ (K * α * (n : ℝ) ^ (p - ε)) * (b ^ ε) ^ j := fun j hj ↦ by
      have hjk := Finset.mem_range.mp hj
      have hbj_pos : 0 < b ^ j := pow_pos hb0 j
      have hndiv_pos : 0 < (n : ℝ) / b ^ j := div_pos hn_pos hbj_pos
      have hrpow_le : ((r^[j] n : ℕ) : ℝ) ^ (p - ε) ≤ α * ((n : ℝ) / b ^ j) ^ (p - ε) := by
        by_cases hpe : 0 ≤ p - ε
        · have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (hj_info j hjk).2.2 hpe
          rw [Real.mul_rpow (by norm_num) hndiv_pos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (hj_info j hjk).2.1
            (le_of_not_ge hpe)
          rw [Real.mul_rpow (by norm_num) hndiv_pos.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have hsimp : a ^ j * ((n : ℝ) / b ^ j) ^ (p - ε) = (n : ℝ) ^ (p - ε) * (b ^ ε) ^ j := by
        rw [rpow_logb_mul_pow ha0 hb j, Real.div_rpow hn_pos.le hbj_pos.le, mul_div_assoc',
          mul_comm ((b ^ j) ^ p), mul_div_assoc, ← Real.rpow_sub hbj_pos,
          show p - (p - ε) = ε by ring, ← Real.rpow_natCast b j, ← Real.rpow_mul hb0.le,
          mul_comm (j : ℝ), Real.rpow_mul hb0.le, Real.rpow_natCast]
      have hmul_j := mul_le_mul_of_nonneg_left ((hK_M _ (hj_info j hjk).1).trans
        (mul_le_mul_of_nonneg_left hrpow_le hK.le)) (pow_nonneg ha0.le j)
      exact hmul_j.trans_eq (by
        rw [show a ^ j * (K * (α * ((n : ℝ) / b ^ j) ^ (p - ε))) =
          (K * α) * (a ^ j * ((n : ℝ) / b ^ j) ^ (p - ε)) by ring, hsimp]; ring)
    have hsum_le : ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) ≤ C_sum * (n : ℝ) ^ p := by
      have hs1 : ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) ≤
          (K * α * (n : ℝ) ^ (p - ε)) * ∑ j ∈ Finset.range k, (b ^ ε) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      have hgeom : ∑ j ∈ Finset.range k, (b ^ ε) ^ j ≤ (b ^ ε) ^ k / (b ^ ε - 1) := by
        rw [geom_sum_eq hbe_gt1.ne']; exact div_le_div_of_nonneg_right (by linarith) hbe_sub.le
      have hbek : (b ^ ε) ^ k ≤ ((5 * b) / (4 * (M₁ : ℝ))) ^ ε * (n : ℝ) ^ ε := by
        rw [← Real.rpow_natCast (b ^ ε) k, ← Real.rpow_mul (by positivity), mul_comm ε (k : ℝ),
          Real.rpow_mul hb0.le, Real.rpow_natCast, ← Real.mul_rpow (by positivity) hn_pos.le]
        exact Real.rpow_le_rpow (pow_nonneg hb0.le k) hbk_high hε.le
      have hα_nn : 0 ≤ α := le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)
      have hcomb := hs1.trans (mul_le_mul_of_nonneg_left
        (hgeom.trans (div_le_div_of_nonneg_right hbek hbe_sub.le)) (by positivity))
      exact hcomb.trans_eq (by
        dsimp [C_sum]; rw [← show (n : ℝ) ^ (p - ε) * (n : ℝ) ^ ε = (n : ℝ) ^ p by
          rw [← Real.rpow_add hn_pos]; ring_nf]; ring)
    exact (show T n ≤ (C₀ + C_sum) * (n : ℝ) ^ p by dsimp [C₀, p] at *; linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le _))

private lemma case2_log_bounds {b : ℝ} (hb : 1 < b) (M₁ : ℕ) (hM_pos : 1 ≤ M₁) :
    ∃ N_big : ℕ, M₁ ≤ N_big ∧ 2 ≤ N_big ∧ ∀ n ≥ N_big, ∀ k : ℕ,
      (n : ℝ) / ((M₁ : ℝ) + b / (b - 1)) < b ^ k →
      b ^ k ≤ ((5 * b) / (4 * (M₁ : ℝ))) * (n : ℝ) →
      Real.logb 2 (n : ℝ) / (2 * Real.logb 2 b) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (2 * Real.logb 2 (n : ℝ)) / Real.logb 2 b := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set C : ℝ := b / (b - 1)
  have hC : 0 < C := div_pos hb0 (sub_pos.mpr hb)
  have hlog2b : 0 < Real.logb 2 b := logb_two_pos hb
  set B_err : ℝ := |Real.logb 2 ((M₁ : ℝ) + C)| + |Real.logb 2 ((5 * b) / (4 * (M₁ : ℝ)))|
  set N_big : ℕ := max M₁ (max 2 (Nat.ceil ((2 : ℝ) ^ (2 * B_err + 2))))
  refine ⟨N_big, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    fun n hn k hbk_low hbk_high ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr
    (by have : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn; omega)
  have hN_le : (Nat.ceil ((2 : ℝ) ^ (2 * B_err + 2)) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlog_le : 2 * B_err + 2 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_rpow (b := 2) (x := 2 * B_err + 2) (by norm_num) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
      ((Nat.le_ceil _).trans hN_le)
  have hM_real : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM_pos
  have hlog_bk_low : Real.logb 2 (n : ℝ) - Real.logb 2 ((M₁ : ℝ) + C) <
      (k : ℝ) * Real.logb 2 b := by
    have h1 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hbk_low
    rwa [Real.logb_div hn_pos.ne' (by positivity), Real.logb_pow] at h1
  have hlog_bk_high : (k : ℝ) * Real.logb 2 b ≤
      Real.logb 2 ((5 * b) / (4 * (M₁ : ℝ))) + Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hb0 k) hbk_high
    rwa [Real.logb_pow, Real.logb_mul (by positivity) hn_pos.ne'] at h1
  have h1 := le_abs_self (Real.logb 2 ((M₁ : ℝ) + C))
  have h2 := le_abs_self (Real.logb 2 ((5 * b) / (4 * (M₁ : ℝ))))
  have h3 := abs_nonneg (Real.logb 2 ((5 * b) / (4 * (M₁ : ℝ))))
  have h4 := abs_nonneg (Real.logb 2 ((M₁ : ℝ) + C))
  dsimp [B_err] at *; exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
    (le_div_iff₀ hlog2b).mpr (by linarith)⟩

/-- Classical Master Theorem, Case 2, for any subproblem size map `r` within `1` of `n / b`:
if `g` is eventually positive and `g n = Θ(n^(log_b a))`, then
`T n = Θ(n^(log_b a) * log_2 n)`. -/
theorem master_theorem_of_approx_case2 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n : ℕ, 0 ≤ T n) {n₀ : ℕ} {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, |(r n : ℝ) - (n : ℝ) / b| ≤ 1)
    (hrec : ∀ n ≥ n₀, T n = a * T (r n) + g n)
    (hg : g =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a * Real.logb 2 n := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set p : ℝ := Real.logb b a
  have hp : 0 ≤ p := logb_nonneg_of_one_lt ha hb
  have hpow_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ p :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _⟩
  obtain ⟨c_low, c_high, hc_low, hc_high, hgc⟩ :=
    (isTheta_iff_exists_pos_bounds (hg_pos.mono fun _ h ↦ h.le) hpow_pos).mp hg
  obtain ⟨M₁, hMn₀, hM_pos, hM₅C, hM⟩ := master_cut hb
    ((eventually_ge_atTop n₀).and (hr.and hgc)) (fun _ h ↦ h.1)
  have hr_M : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1 := fun u hu ↦ (hM u hu).2.1
  have hg_M : ∀ u ≥ M₁, c_low * (u : ℝ) ^ p ≤ g u ∧ g u ≤ c_high * (u : ℝ) ^ p :=
    fun u hu ↦ (hM u hu).2.2
  set C₀ : ℝ := ((5 * b) / (4 * (M₁ : ℝ))) ^ p * (∑ m ∈ Finset.range M₁, T m)
  set d₁ : ℝ := c_low * (3 / 4 : ℝ) ^ p
  set d₂ : ℝ := c_high * (5 / 4 : ℝ) ^ p + C₀
  have hd₁ : 0 < d₁ := mul_pos hc_low (Real.rpow_pos_of_pos (by norm_num) _)
  have hTsum_nn : 0 ≤ ∑ m ∈ Finset.range M₁, T m := Finset.sum_nonneg fun m _ ↦ hT_nonneg m
  have hd₂ : 0 < d₂ := by positivity
  have hlog2b : 0 < Real.logb 2 b := logb_two_pos hb
  obtain ⟨N_big, hN_M, hN_2, hlog_bounds⟩ := case2_log_bounds hb M₁ hM_pos
  have htarget_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ p * Real.logb 2 n :=
    eventually_atTop.mpr ⟨2, fun n hn ↦ mul_pos
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      (logb_two_pos (by exact_mod_cast (by omega : 1 < n)))⟩
  rw [isTheta_iff_exists_pos_bounds (Eventually.of_forall hT_nonneg) htarget_pos]
  refine ⟨d₁ / (2 * Real.logb 2 b), 2 * d₂ / Real.logb 2 b, div_pos hd₁ (by positivity),
    div_pos (by positivity) hlog2b, eventually_atTop.mpr ⟨N_big, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_trans hN_2 hn))
  obtain ⟨k, hk_pos, hj_info, _, _, hbk_low, hbk_high, hunroll, hTk⟩ :=
    master_unroll_package ha hb hMn₀ hr_M hM₅C hT_nonneg hrec (le_trans hN_M hn)
  have hcancel : ∀ j, a ^ j * ((n : ℝ) / b ^ j) ^ p = (n : ℝ) ^ p := fun j ↦ by
    rw [rpow_logb_mul_pow ha0 hb j, Real.div_rpow hn_pos.le (pow_pos hb0 j).le]
    have hbp : 0 < (b ^ j) ^ p := Real.rpow_pos_of_pos (pow_pos hb0 j) _
    dsimp [p] at *; field_simp [hbp.ne']
  have hk_sum_low : d₁ * (k : ℝ) * (n : ℝ) ^ p ≤ ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) := by
    have hs := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) ↦ by
      have hjk := Finset.mem_range.mp hj
      have hrp : (3 / 4 : ℝ) ^ p * ((n : ℝ) / b ^ j) ^ p ≤ ((r^[j] n : ℕ) : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (div_nonneg hn_pos.le (pow_nonneg hb0.le j))]
        exact Real.rpow_le_rpow (by positivity) (hj_info j hjk).2.1 hp
      have h1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hrp hc_low.le).trans (hg_M _ (hj_info j hjk).1).1)
        (pow_nonneg ha0.le j)
      have heq : d₁ * (n : ℝ) ^ p =
          a ^ j * (c_low * ((3 / 4 : ℝ) ^ p * ((n : ℝ) / b ^ j) ^ p)) := by
        rw [← hcancel j]; dsimp [d₁]; ring
      exact heq ▸ h1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs; linarith
  have hk_sum_high : ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) ≤
      (c_high * (5 / 4 : ℝ) ^ p) * (k : ℝ) * (n : ℝ) ^ p := by
    have hs := Finset.sum_le_sum fun j (hj : j ∈ Finset.range k) ↦ by
      have hjk := Finset.mem_range.mp hj
      have hrp : ((r^[j] n : ℕ) : ℝ) ^ p ≤ (5 / 4 : ℝ) ^ p * ((n : ℝ) / b ^ j) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (div_nonneg hn_pos.le (pow_nonneg hb0.le j))]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hj_info j hjk).2.2 hp
      have h1 := mul_le_mul_of_nonneg_left
        ((hg_M _ (hj_info j hjk).1).2.trans (mul_le_mul_of_nonneg_left hrp hc_high.le))
        (pow_nonneg ha0.le j)
      have heq : (c_high * (5 / 4 : ℝ) ^ p) * (n : ℝ) ^ p =
          a ^ j * (c_high * ((5 / 4 : ℝ) ^ p * ((n : ℝ) / b ^ j) ^ p)) := by
        rw [← hcancel j]; ring
      exact heq ▸ h1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs; linarith
  have hTk_k : a ^ k * T (r^[k] n) ≤ C₀ * (k : ℝ) * (n : ℝ) ^ p := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have h1 := mul_le_mul_of_nonneg_left hk1
      (mul_nonneg (by positivity : 0 ≤ C₀) (Real.rpow_nonneg hn_pos.le p))
    dsimp [C₀, p] at *; linarith
  have hTk_nn : 0 ≤ a ^ k * T (r^[k] n) := mul_nonneg (pow_nonneg ha0.le k) (hT_nonneg _)
  have hk_log := hlog_bounds n hn k hbk_low hbk_high
  have hnp_nn : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn_pos.le _
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_log.1 hd₁.le) hnp_nn
    linarith [show (d₁ / (2 * Real.logb 2 b)) * ((n : ℝ) ^ p * Real.logb 2 (n : ℝ)) =
      d₁ * (Real.logb 2 (n : ℝ) / (2 * Real.logb 2 b)) * (n : ℝ) ^ p by ring]
  · have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_log.2 hd₂.le) hnp_nn
    dsimp [d₂] at *; linarith [show (2 * d₂ / Real.logb 2 b) *
      ((n : ℝ) ^ p * Real.logb 2 (n : ℝ)) =
      (c_high * (5 / 4 : ℝ) ^ p + C₀) * ((2 * Real.logb 2 (n : ℝ)) / Real.logb 2 b) *
        (n : ℝ) ^ p by dsimp [d₂]; ring]

/-- Classical Master Theorem, Case 3, for any subproblem size map `r` within `1` of `n / b`:
if `g` is eventually positive, `g n = Ω(n^(log_b a + ε))` for some `ε > 0`, and
`a * g(r n) ≤ c * g n` eventually for some `c < 1`, then `T n = Θ(g n)`. -/
theorem master_theorem_of_approx_case3 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n : ℕ, 0 ≤ T n) {n₀ : ℕ} {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, |(r n : ℝ) - (n : ℝ) / b| ≤ 1)
    (hrec : ∀ n ≥ n₀, T n = a * T (r n) + g n) {ε : ℝ} (hε : 0 < ε)
    (hΩ : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (Real.logb b a + ε) ≤ g n)
    (hreg : ∃ c < 1, ∀ᶠ n : ℕ in atTop, a * g (r n) ≤ c * g n) :
    T =Θ[atTop] g := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  set p : ℝ := Real.logb b a
  obtain ⟨c_low, hc_low, hΩ_ev⟩ := hΩ
  obtain ⟨c, hc_lt1, hreg_ev⟩ := hreg
  obtain ⟨M₁, hMn₀, hM_pos, hM₅C, hM⟩ := master_cut hb
    ((eventually_ge_atTop n₀).and (hg_pos.and (hr.and (hΩ_ev.and hreg_ev)))) (fun _ h ↦ h.1)
  have hr_M : ∀ u ≥ M₁, |(r u : ℝ) - (u : ℝ) / b| ≤ 1 := fun u hu ↦ (hM u hu).2.2.1
  have hg_M : ∀ u ≥ M₁, 0 < g u := fun u hu ↦ (hM u hu).2.1
  have hΩ_M : ∀ u ≥ M₁, c_low * (u : ℝ) ^ (p + ε) ≤ g u := fun u hu ↦ (hM u hu).2.2.2.1
  have hreg_M : ∀ u ≥ M₁, a * g (r u) ≤ c * g u := fun u hu ↦ (hM u hu).2.2.2.2
  have hc_pos : 0 < c := by
    set m₀ : ℕ := Nat.ceil (b * ((M₁ : ℝ) + 1)) + M₁
    have hm₀ : M₁ ≤ m₀ := Nat.le_add_left M₁ _
    have hrm₀_ge : M₁ ≤ r m₀ := by
      have h1 := (abs_le.mp (hr_M m₀ hm₀)).1
      have hle : (Nat.ceil (b * ((M₁ : ℝ) + 1)) : ℝ) ≤ (m₀ : ℝ) :=
        Nat.cast_le.mpr (Nat.le_add_right _ M₁)
      have hdiv : (M₁ : ℝ) + 1 ≤ (m₀ : ℝ) / b :=
        (le_div_iff₀ hb0).mpr (by linarith [Nat.le_ceil (b * ((M₁ : ℝ) + 1))])
      exact Nat.cast_le.mp (by linarith : (M₁ : ℝ) ≤ (r m₀ : ℝ))
    exact (mul_pos_iff_of_pos_right (hg_M m₀ hm₀)).mp
      (lt_of_lt_of_le (mul_pos ha0 (hg_M (r m₀) hrm₀_ge)) (hreg_M m₀ hm₀))
  set C₀ : ℝ := ((5 * b) / (4 * (M₁ : ℝ))) ^ p * (∑ m ∈ Finset.range M₁, T m)
  have hc_sub : 0 < 1 - c := sub_pos.mpr hc_lt1
  set c₂ : ℝ := C₀ / c_low + 1 / (1 - c)
  have hTsum_nn : 0 ≤ ∑ m ∈ Finset.range M₁, T m := Finset.sum_nonneg fun m _ ↦ hT_nonneg m
  rw [isTheta_iff_exists_pos_bounds (Eventually.of_forall hT_nonneg)
    (eventually_atTop.mpr ⟨M₁, hg_M⟩)]
  refine ⟨1, c₂, one_pos, by positivity, eventually_atTop.mpr ⟨M₁, fun n hn ↦ ?_⟩⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hM_pos hn
  obtain ⟨k, _, hj_info, _, _, _, _, hunroll, hTk⟩ :=
    master_unroll_package ha hb hMn₀ hr_M hM₅C hT_nonneg hrec hn
  constructor
  · rw [one_mul, hrec n (le_trans hMn₀ hn)]; linarith [mul_nonneg ha0.le (hT_nonneg (r n))]
  · have hnp_le : (n : ℝ) ^ p ≤ (n : ℝ) ^ (p + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hTk_g : a ^ k * T (r^[k] n) ≤ (C₀ / c_low) * g n := by
      have hgn_le : (n : ℝ) ^ (p + ε) ≤ g n / c_low :=
        (le_div_iff₀ hc_low).mpr (by linarith [hΩ_M n hn])
      have h1 := hTk.trans (mul_le_mul_of_nonneg_left (hnp_le.trans hgn_le) (by positivity))
      dsimp [C₀, p] at *; linarith [show C₀ * (g n / c_low) = (C₀ / c_low) * g n by ring]
    have hgeom_term : ∀ j < k, a ^ j * g (r^[j] n) ≤ c ^ j * g n := fun j ↦ by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hjk
        have hjk' : j < k := Nat.lt_of_succ_lt hjk
        rw [Function.iterate_succ_apply', pow_succ, pow_succ]
        linarith [mul_le_mul_of_nonneg_left (hreg_M (r^[j] n) (hj_info j hjk').1)
          (pow_nonneg ha0.le j), mul_le_mul_of_nonneg_left (ih hjk') hc_pos.le]
    have hsum_le : ∑ j ∈ Finset.range k, a ^ j * g (r^[j] n) ≤ (1 / (1 - c)) * g n := by
      have hgeom : ∑ j ∈ Finset.range k, c ^ j ≤ 1 / (1 - c) := by
        rw [geom_sum_eq hc_lt1.ne, show (c ^ k - 1) / (c - 1) = (1 - c ^ k) / (1 - c) by
          field_simp [hc_sub.ne', sub_ne_zero.mpr hc_lt1.ne]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hc_pos.le k]) hc_sub.le
      refine (Finset.sum_le_sum fun j hj ↦ hgeom_term j (Finset.mem_range.mp hj)).trans ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hgeom (hg_M n hn).le
    rw [hunroll]
    linarith [show c₂ * g n = (C₀ / c_low) * g n + (1 / (1 - c)) * g n by dsimp [c₂]; ring]

private lemma omega_bounds_of_isBigO {f : ℕ → ℝ} {p : ℝ}
    (hΩ : (fun n : ℕ ↦ (n : ℝ) ^ p) =O[atTop] f) (hf : ∀ᶠ n : ℕ in atTop, 0 < f n) :
    ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ p ≤ f n := by
  obtain ⟨C, hC⟩ := hΩ.bound
  refine ⟨(max C 1)⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hf, hC] with n _ hfn hle
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p),
    Real.norm_of_nonneg hfn.le] at hle
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hfn.le)

/-! ### Floor and Ceiling Variants -/

/-- Classical Master Theorem, Case 1, with floor division `⌊n / b⌋₊`. -/
theorem master_theorem_floor_case1 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌊(n : ℝ) / b⌋₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hg : g =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (Real.logb b a - ε)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a :=
  master_theorem_of_approx_case1 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_floor_div_sub_le (lt_trans zero_lt_one hb))) hrec hε hg

/-- Classical Master Theorem, Case 1, with ceiling division `⌈n / b⌉₊`. -/
theorem master_theorem_ceil_case1 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌈(n : ℝ) / b⌉₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hg : g =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (Real.logb b a - ε)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a :=
  master_theorem_of_approx_case1 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_ceil_div_sub_le (lt_trans zero_lt_one hb))) hrec hε hg

/-- Classical Master Theorem, Case 2, with floor division `⌊n / b⌋₊`. -/
theorem master_theorem_floor_case2 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌊(n : ℝ) / b⌋₊ + g n)
    (hg : g =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a * Real.logb 2 n :=
  master_theorem_of_approx_case2 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_floor_div_sub_le (lt_trans zero_lt_one hb))) hrec hg

/-- Classical Master Theorem, Case 2, with ceiling division `⌈n / b⌉₊`. -/
theorem master_theorem_ceil_case2 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌈(n : ℝ) / b⌉₊ + g n)
    (hg : g =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb b a * Real.logb 2 n :=
  master_theorem_of_approx_case2 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_ceil_div_sub_le (lt_trans zero_lt_one hb))) hrec hg

/-- Classical Master Theorem, Case 3, with floor division `⌊n / b⌋₊`. -/
theorem master_theorem_floor_case3 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌊(n : ℝ) / b⌋₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hΩ : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (Real.logb b a + ε) ≤ g n)
    (hreg : ∃ c < 1, ∀ᶠ n : ℕ in atTop, a * g ⌊(n : ℝ) / b⌋₊ ≤ c * g n) :
    T =Θ[atTop] g :=
  master_theorem_of_approx_case3 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_floor_div_sub_le (lt_trans zero_lt_one hb))) hrec hε hΩ hreg

/-- Classical Master Theorem, Case 3, with floor division and asymptotic `Ω` hypothesis. -/
theorem master_theorem_floor_case3_isBigO {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌊(n : ℝ) / b⌋₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hΩ : (fun n : ℕ ↦ (n : ℝ) ^ (Real.logb b a + ε)) =O[atTop] g)
    (hreg : ∃ c < 1, ∀ᶠ n : ℕ in atTop, a * g ⌊(n : ℝ) / b⌋₊ ≤ c * g n) :
    T =Θ[atTop] g :=
  master_theorem_floor_case3 ha hb hg_pos hT_nonneg hrec hε
    (omega_bounds_of_isBigO hΩ hg_pos) hreg

/-- Classical Master Theorem, Case 3, with ceiling division `⌈n / b⌉₊`. -/
theorem master_theorem_ceil_case3 {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌈(n : ℝ) / b⌉₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hΩ : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop, c₁ * (n : ℝ) ^ (Real.logb b a + ε) ≤ g n)
    (hreg : ∃ c < 1, ∀ᶠ n : ℕ in atTop, a * g ⌈(n : ℝ) / b⌉₊ ≤ c * g n) :
    T =Θ[atTop] g :=
  master_theorem_of_approx_case3 ha hb hg_pos hT_nonneg
    (Eventually.of_forall (abs_ceil_div_sub_le (lt_trans zero_lt_one hb))) hrec hε hΩ hreg

/-- Classical Master Theorem, Case 3, with ceiling division and asymptotic `Ω` hypothesis. -/
theorem master_theorem_ceil_case3_isBigO {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b)
    {g : ℕ → ℝ} (hg_pos : ∀ᶠ n : ℕ in atTop, 0 < g n) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = a * T ⌈(n : ℝ) / b⌉₊ + g n) {ε : ℝ} (hε : 0 < ε)
    (hΩ : (fun n : ℕ ↦ (n : ℝ) ^ (Real.logb b a + ε)) =O[atTop] g)
    (hreg : ∃ c < 1, ∀ᶠ n : ℕ in atTop, a * g ⌈(n : ℝ) / b⌉₊ ≤ c * g n) :
    T =Θ[atTop] g :=
  master_theorem_ceil_case3 ha hb hg_pos hT_nonneg hrec hε
    (omega_bounds_of_isBigO hΩ hg_pos) hreg

/-! ### Classical Examples: Merge Sort and Strassen -/

private lemma merge_sort_driver_theta {c : ℝ} (hc : 0 < c) {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, |(r n : ℝ) - (n : ℝ) / 2| ≤ 1)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 2 * T (r n) + c * (n : ℝ)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n := by
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < c * (n : ℝ) :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ mul_pos hc (Nat.cast_pos.mpr hn)⟩
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hg_eq : (fun n : ℕ ↦ c * (n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 2 := by
    rw [hlog]
    exact ((isTheta_const_mul_left hc.ne').mpr isTheta_rfl).trans_eventuallyEq
      (Eventually.of_forall fun n ↦ (Real.rpow_one (n : ℝ)).symm)
  have hres := master_theorem_of_approx_case2 (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) < 2) hg_pos hT_nonneg hr hrec hg_eq
  exact hres.trans_eventuallyEq (Eventually.of_forall fun n ↦ by dsimp; rw [hlog, Real.rpow_one])

/-- Merge Sort recurrence bound `T(n) = Θ(n log_2 n)` with floor halving. -/
theorem merge_sort_recurrence_theta {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 2 * T ⌊(n : ℝ) / 2⌋₊ + c * (n : ℝ)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n :=
  merge_sort_driver_theta hc
    (Eventually.of_forall (abs_floor_div_sub_le (by norm_num))) hT_nonneg hrec

/-- Merge Sort recurrence bound `T(n) = Θ(n log_2 n)` with ceiling halving. -/
theorem merge_sort_recurrence_ceil_theta {c : ℝ} (hc : 0 < c)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀, T n = 2 * T ⌈(n : ℝ) / 2⌉₊ + c * (n : ℝ)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n :=
  merge_sort_driver_theta hc
    (Eventually.of_forall (abs_ceil_div_sub_le (by norm_num))) hT_nonneg hrec

/-- Merge Sort recurrence bound `T(n) = Θ(n log_2 n)` with natural-number division `n / 2`. -/
theorem merge_sort_recurrence_div_theta {c : ℝ} (hc : 0 < c)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n) {n₀ : ℕ}
    (hrec : ∀ n ≥ n₀, T n = 2 * T (n / 2) + c * (n : ℝ)) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n :=
  merge_sort_driver_theta hc (Eventually.of_forall abs_nat_div_two_sub_le) hT_nonneg hrec

private lemma strassen_driver_theta {c : ℝ} (hc : 0 < c) {r : ℕ → ℕ}
    (hr : ∀ᶠ n : ℕ in atTop, |(r n : ℝ) - (n : ℝ) / 2| ≤ 1)
    {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 7 * T (r n) + c * (n : ℝ) ^ 2) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7 := by
  have hg_pos : ∀ᶠ n : ℕ in atTop, 0 < c * (n : ℝ) ^ 2 :=
    eventually_atTop.mpr ⟨1, fun n hn ↦ mul_pos hc (sq_pos_of_pos (Nat.cast_pos.mpr hn))⟩
  have hε : 0 < Real.logb 2 7 - 2 := by
    have hlt : (2 : ℝ) < Real.logb 2 7 := by
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) :=
            (Real.logb_rpow (by norm_num) (by norm_num)).symm
        _ < Real.logb 2 7 := Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hg : (fun n : ℕ ↦ c * (n : ℝ) ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (Real.logb 2 7 - (Real.logb 2 7 - 2)) := by
    rw [show Real.logb 2 7 - (Real.logb 2 7 - 2) = 2 by ring]
    exact ((isBigO_const_mul_left_iff hc.ne').mpr (isBigO_refl _ _)).trans_eventuallyEq
      (Eventually.of_forall fun n ↦ (Real.rpow_two (n : ℝ)).symm)
  exact master_theorem_of_approx_case1 (by norm_num : (1 : ℝ) ≤ 7) (by norm_num : (1 : ℝ) < 2)
    hg_pos hT_nonneg hr hrec hε hg

/-- Strassen matrix multiplication recurrence bound `T(n) = Θ(n^(log_2 7))` with floor halving. -/
theorem strassen_recurrence_theta {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 7 * T ⌊(n : ℝ) / 2⌋₊ + c * (n : ℝ) ^ 2) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7 :=
  strassen_driver_theta hc
    (Eventually.of_forall (abs_floor_div_sub_le (by norm_num))) hT_nonneg hrec

/-- Strassen matrix multiplication recurrence bound `T(n) = Θ(n^(log_2 7))` with ceiling
halving. -/
theorem strassen_recurrence_ceil_theta {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 7 * T ⌈(n : ℝ) / 2⌉₊ + c * (n : ℝ) ^ 2) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7 :=
  strassen_driver_theta hc
    (Eventually.of_forall (abs_ceil_div_sub_le (by norm_num))) hT_nonneg hrec

/-- Strassen matrix multiplication recurrence bound `T(n) = Θ(n^(log_2 7))` with `n / 2`. -/
theorem strassen_recurrence_div_theta {c : ℝ} (hc : 0 < c) {T : ℕ → ℝ} (hT_nonneg : ∀ n, 0 ≤ T n)
    {n₀ : ℕ} (hrec : ∀ n ≥ n₀, T n = 7 * T (n / 2) + c * (n : ℝ) ^ 2) :
    T =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7 :=
  strassen_driver_theta hc (Eventually.of_forall abs_nat_div_two_sub_le) hT_nonneg hrec

/-- Explicit nonnegative cost function satisfying the Merge Sort recurrence. -/
noncomputable def mergeSortWitness : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * mergeSortWitness ((n + 1) / 2) + ((n : ℝ) + 1)

/-- Base case `mergeSortWitness 0 = 0`. -/
@[simp] theorem mergeSortWitness_zero : mergeSortWitness 0 = 0 := by rw [mergeSortWitness]

/-- Step recurrence for `mergeSortWitness` at `n + 1`. -/
@[simp] theorem mergeSortWitness_succ (n : ℕ) :
    mergeSortWitness (n + 1) = 2 * mergeSortWitness ((n + 1) / 2) + ((n : ℝ) + 1) := by
  rw [mergeSortWitness]

/-- Nonnegativity of `mergeSortWitness`. -/
theorem mergeSortWitness_nonneg (n : ℕ) : 0 ≤ mergeSortWitness n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [mergeSortWitness_succ]
      have hih := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
      positivity

/-- Asymptotic growth `Θ(n log_2 n)` of `mergeSortWitness`. -/
theorem mergeSortWitness_theta :
    mergeSortWitness =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.logb 2 n :=
  merge_sort_recurrence_div_theta one_pos mergeSortWitness_nonneg (n₀ := 1) fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [mergeSortWitness_succ]; push_cast; ring

/-- Explicit nonnegative cost function satisfying the Strassen recurrence. -/
noncomputable def strassenWitness : ℕ → ℝ
  | 0 => 0
  | n + 1 => 7 * strassenWitness ((n + 1) / 2) + ((n : ℝ) + 1) ^ 2

/-- Base case `strassenWitness 0 = 0`. -/
@[simp] theorem strassenWitness_zero : strassenWitness 0 = 0 := by rw [strassenWitness]

/-- Step recurrence for `strassenWitness` at `n + 1`. -/
@[simp] theorem strassenWitness_succ (n : ℕ) :
    strassenWitness (n + 1) = 7 * strassenWitness ((n + 1) / 2) + ((n : ℝ) + 1) ^ 2 := by
  rw [strassenWitness]

/-- Nonnegativity of `strassenWitness`. -/
theorem strassenWitness_nonneg (n : ℕ) : 0 ≤ strassenWitness n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [strassenWitness_succ]
      exact add_nonneg (mul_nonneg (by norm_num)
        (ih _ (Nat.div_lt_self (Nat.succ_pos m) (by decide)))) (sq_nonneg _)

/-- Asymptotic growth `Θ(n^(log_2 7))` of `strassenWitness`. -/
theorem strassenWitness_theta :
    strassenWitness =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ Real.logb 2 7 :=
  strassen_recurrence_div_theta one_pos strassenWitness_nonneg (n₀ := 1) fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [strassenWitness_succ]; push_cast; ring

/-! ### Finite-Sum to Dirac-Measure Bridge -/

/-- The discrete positive measure `∑ i, a_i δ_{b_i}` representing a finite-branch recurrence. -/
noncomputable def diracBranchMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) : Measure ℝ :=
  weightedDiracSum b a

/-- Definitional expansion of `diracBranchMeasure` as a finite sum of weighted Dirac masses. -/
theorem diracBranchMeasure_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    diracBranchMeasure a b = ∑ i : ι, ENNReal.ofReal (a i) • Measure.dirac (b i) := by
  unfold diracBranchMeasure; exact weightedDiracSum_eq_sum b a

/-- Any finite-sum Dirac branch measure is a finite measure. -/
theorem isFiniteMeasure_diracBranchMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    IsFiniteMeasure (diracBranchMeasure a b) := by
  unfold diracBranchMeasure; exact instIsFiniteMeasureWeightedDiracSum b a

/-- If all branch ratios `b i` lie in `[m, M]`, then `diracBranchMeasure a b` vanishes outside
`[m, M]`. -/
theorem diracBranchMeasure_compl_Icc {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {m M : ℝ} (hb : ∀ i, b i ∈ Set.Icc m M) : diracBranchMeasure a b (Set.Icc m M)ᶜ = 0 := by
  unfold diracBranchMeasure; rw [weightedDiracSum_apply b a measurableSet_Icc.compl]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hb i)), mul_zero]

/-- For nonnegative branch weights `a`, the total mass of `diracBranchMeasure a b` equals
`∑ i, a i`. -/
theorem diracBranchMeasure_univ {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (b : ι → ℝ) : (diracBranchMeasure a b Set.univ).toReal = ∑ i, a i := by
  unfold diracBranchMeasure
  simpa [measureReal_def] using weightedDiracSum_real_univ_of_nonneg b ha

/-- Every real-valued function is Bochner integrable with respect to `diracBranchMeasure a b`. -/
theorem integrable_diracBranchMeasure {ι : Type*} [Fintype ι] (a b : ι → ℝ) (f : ℝ → ℝ) :
    Integrable f (diracBranchMeasure a b) := by
  unfold diracBranchMeasure; exact integrable_weightedDiracSum b a f

/-- Integrating any function `f : ℝ → ℝ` over `[m, M]` against `diracBranchMeasure a b` recovers
the finite weighted sum `∑ i, a i * f (b i)` whenever `0 ≤ a i` and `b i ∈ [m, M]`. -/
theorem integral_diracBranchMeasure_eq_sum {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) {m M : ℝ} (hb : ∀ i, b i ∈ Set.Icc m M) (f : ℝ → ℝ) :
    ∫ t in Set.Icc m M, f t ∂(diracBranchMeasure a b) = ∑ i, a i * f (b i) := by
  unfold diracBranchMeasure
  simpa [smul_eq_mul] using
    setIntegral_weightedDiracSum_of_subset_of_nonneg b ha measurableSet_Icc (fun i _ ↦ hb i) f

/-- Equivalence between the Akra–Bazzi exponent sum identity and its Dirac-measure integral
formulation. -/
theorem sum_rpow_neg_eq_one_iff_integral {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) {m M : ℝ} (hb : ∀ i, b i ∈ Set.Icc m M) (p : ℝ) :
    (∑ i, a i * (b i) ^ (-p) = 1) ↔
      (∫ t in Set.Icc m M, t ^ (-p) ∂(diracBranchMeasure a b) = 1) := by
  rw [integral_diracBranchMeasure_eq_sum ha hb (fun t ↦ t ^ (-p))]

/-- Equivalence between a finite-sum divide-and-conquer recurrence and its Dirac-measure
integral formulation on `[m, M]`. -/
theorem recurrence_sum_iff_integral {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) {m M : ℝ} (hb : ∀ i, b i ∈ Set.Icc m M) (T g : ℝ → ℝ) (x : ℝ) :
    (T x = (∑ i, a i * T (x / b i)) + g x) ↔
      (T x = (∫ t in Set.Icc m M, T (x / t) ∂(diracBranchMeasure a b)) + g x) := by
  rw [integral_diracBranchMeasure_eq_sum ha hb (fun t ↦ T (x / t))]

/-- A nonzero multiple of `x ^ p` solves the homogeneous single-branch recurrence
`T(x) = a * T(x / b)` for all `x > 0` if and only if `p = log_b a`. -/
theorem rpow_solution_single_iff {a b α p : ℝ} (ha : 0 < a) (hb : 1 < b) (hα : α ≠ 0) :
    (∀ x : ℝ, 0 < x → α * x ^ p = a * (α * (x / b) ^ p)) ↔ p = Real.logb b a := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  constructor
  · intro h
    have h1 := h 1 zero_lt_one
    rw [Real.one_rpow, mul_one, one_div, Real.inv_rpow hb0.le, ← Real.rpow_neg hb0.le] at h1
    have h2 : a * b ^ (-p) = 1 := mul_left_cancel₀ hα (by linarith)
    rw [Real.rpow_neg hb0.le] at h2
    have hbp : b ^ p = a := by field_simp [(Real.rpow_pos_of_pos hb0 p).ne'] at h2; linarith
    rw [← hbp, Real.logb_rpow hb0 hb.ne']
  · rintro rfl x hx
    rw [Real.div_rpow hx.le hb0.le, Real.rpow_logb hb0 hb.ne' ha]; field_simp [ha.ne']

/-- A nonzero multiple of `x ^ p` solves the homogeneous finite-branch recurrence
`T(x) = ∑ i, a_i * T(x / b_i)` for all `x > 0` if and only if `∑ i, a_i * b_i ^ (-p) = 1`. -/
theorem rpow_solution_sum_iff {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (hb : ∀ i, 0 < b i) {α p : ℝ} (hα : α ≠ 0) :
    (∀ x : ℝ, 0 < x → α * x ^ p = ∑ i, a i * (α * (x / b i) ^ p)) ↔
      ∑ i, a i * (b i) ^ (-p) = 1 := by
  constructor
  · intro h
    have h1 := h 1 zero_lt_one
    have hsimp : ∀ i, a i * (α * ((1 : ℝ) / b i) ^ p) = α * (a i * (b i) ^ (-p)) := fun i ↦ by
      rw [one_div, Real.inv_rpow (hb i).le, ← Real.rpow_neg (hb i).le]; ring
    rw [Real.one_rpow, mul_one] at h1; simp_rw [hsimp, ← Finset.mul_sum] at h1
    exact (mul_left_cancel₀ hα (by linarith)).symm
  · intro hsum x hx
    have hsimp : ∀ i, a i * (α * (x / b i) ^ p) = (α * x ^ p) * (a i * (b i) ^ (-p)) := fun i ↦ by
      rw [Real.div_rpow hx.le (hb i).le, Real.rpow_neg (hb i).le, div_eq_mul_inv]; ring
    simp_rw [hsimp, ← Finset.mul_sum, hsum, mul_one]

end Papers.arxiv_2507_16064
