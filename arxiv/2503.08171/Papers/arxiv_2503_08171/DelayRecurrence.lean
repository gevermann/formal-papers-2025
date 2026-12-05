module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2503_08171.CharEq

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuous-Delay Recurrence and Witness Construction for Sisyphus Random Walks

This module formalizes piecewise-linear interpolation, the unfloored continuous-delay survival
recurrence `IsUnflooredDelaySol`, and constructs positive, antitone solutions for the critical
logarithmic trap profile in `arXiv:2503.08171v1`, under standard Lean axioms.

## Main declarations

* `linInterp`, `linInterp_nat`, `linInterp_bounds_of_antitone`, `linInterp_ge_of_antitone_le`,
  `linInterp_pos_of_pos_le`, `linInterp_congr_le`: piecewise-linear interpolation of discrete
  survival sequences.
* `IsUnflooredDelaySol`, `isUnflooredDelaySol_iff`, `exists_unflooredDelaySol`: predicate,
  equivalence lemma, and existence theorem for positive, antitone solutions to the unfloored
  continuous-delay survival recurrence.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` and Endnote `\bibitem{Noteosc}`: `linInterp`,
  `IsUnflooredDelaySol`, `isUnflooredDelaySol_iff`, `exists_unflooredDelaySol`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2503_08171

/-! ### Unfloored continuous-delay equation and Footnote `Noteosc` -/

/-- Piecewise-linear interpolation of a sequence `S : ℕ → ℝ` extended constantly by `S 0` on
`(-∞, 0]`. -/
noncomputable def linInterp (S : ℕ → ℝ) (u : ℝ) : ℝ :=
  if u ≤ 0 then S 0
  else (1 - Int.fract u) * S ⌊u⌋.toNat + Int.fract u * S (⌊u⌋.toNat + 1)

/-- Definitional expansion of `linInterp`. -/
theorem linInterp_def (S : ℕ → ℝ) (u : ℝ) :
    linInterp S u =
      if u ≤ 0 then S 0
      else (1 - Int.fract u) * S ⌊u⌋.toNat + Int.fract u * S (⌊u⌋.toNat + 1) := rfl

/-- Evaluating `linInterp S` at a natural number `n` returns `S n`. -/
@[simp]
theorem linInterp_nat (S : ℕ → ℝ) (n : ℕ) : linInterp S (n : ℝ) = S n := by
  rw [linInterp_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · split_ifs with hpos
    · exact absurd hpos (not_le.mpr (by exact_mod_cast hn))
    · rw [Int.fract_natCast, Int.floor_natCast, Int.toNat_natCast]; ring

/-- Two-sided bracket `S (⌊u⌋.toNat + 1) ≤ linInterp S u ≤ S ⌊u⌋.toNat` for antitone `S` and
`0 ≤ u`. -/
theorem linInterp_bounds_of_antitone {S : ℕ → ℝ} (hS : Antitone S) {u : ℝ} (hu : 0 ≤ u) :
    S (⌊u⌋.toNat + 1) ≤ linInterp S u ∧ linInterp S u ≤ S ⌊u⌋.toNat := by
  rw [linInterp_def]
  split_ifs with hu0
  · obtain rfl : u = 0 := le_antisymm hu0 hu
    simp only [Int.floor_zero, Int.toNat_zero, zero_add, le_refl, and_true]
    exact hS (Nat.zero_le 1)
  · have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
    have hf1 : Int.fract u < 1 := Int.fract_lt_one u
    have hle : S (⌊u⌋.toNat + 1) ≤ S ⌊u⌋.toNat := hS (Nat.le_succ _)
    constructor <;> nlinarith

/-- Lower bound `S n ≤ linInterp S u` for antitone `S` whenever `u ≤ n`. -/
theorem linInterp_ge_of_antitone_le {S : ℕ → ℝ} (hS : Antitone S) {u : ℝ} {n : ℕ}
    (hun : u ≤ n) : S n ≤ linInterp S u := by
  rcases le_or_gt u 0 with hu0 | hu0
  · rw [linInterp_def]
    split_ifs with h
    · exact hS (Nat.zero_le n)
    · exact absurd hu0 h
  · rcases eq_or_lt_of_le hun with rfl | hlt
    · rw [linInterp_nat]
    · have hfl : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hnonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0.le
      have hto : ⌊u⌋.toNat < n := by omega
      exact (hS hto).trans (linInterp_bounds_of_antitone hS hu0.le).1

/-- Strict positivity of `linInterp S u` on `0 ≤ u ≤ n` when `S k > 0` for all `k ≤ n`. -/
theorem linInterp_pos_of_pos_le {S : ℕ → ℝ} {u : ℝ} {n : ℕ} (hu0 : 0 ≤ u) (hun : u ≤ n)
    (hS : ∀ k ≤ n, 0 < S k) : 0 < linInterp S u := by
  rcases eq_or_lt_of_le hun with rfl | hlt
  · rw [linInterp_nat]
    exact hS n le_rfl
  · rw [linInterp_def]
    split_ifs with hu
    · exact hS 0 (Nat.zero_le n)
    · have hfl : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hnonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
      have hto1 : ⌊u⌋.toNat + 1 ≤ n := by omega
      have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
      have hf1 : Int.fract u < 1 := Int.fract_lt_one u
      have h1 : 0 < S ⌊u⌋.toNat := hS _ (Nat.le_of_succ_le hto1)
      have h2 : 0 < S (⌊u⌋.toNat + 1) := hS _ hto1
      nlinarith

/-- Prefix congruence `linInterp S u = linInterp T u` for `u ≤ n` when `S` and `T` agree on
`{0, ..., n}`. -/
theorem linInterp_congr_le {S T : ℕ → ℝ} {u : ℝ} {n : ℕ} (hun : u ≤ n)
    (hST : ∀ k ≤ n, S k = T k) : linInterp S u = linInterp T u := by
  rcases eq_or_lt_of_le hun with rfl | hlt
  · rw [linInterp_nat, linInterp_nat, hST n le_rfl]
  · rw [linInterp_def, linInterp_def]
    split_ifs with hu0
    · exact hST 0 (Nat.zero_le n)
    · have hu_pos : 0 < u := lt_of_not_ge hu0
      have hfl : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hnonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu_pos.le
      have hto1 : ⌊u⌋.toNat + 1 ≤ n := by omega
      rw [hST _ (Nat.le_of_succ_le hto1), hST _ hto1]

/-- Predicate characterizing positive, antitone sequences `S : ℕ → ℝ` with `S 0 = 1` that
eventually satisfy the unfloored continuous-delay survival recurrence with logarithmic trap
profile `a * log (t + 1) + b`. -/
def IsUnflooredDelaySol (q : unitInterval) (a b : ℝ) (S : ℕ → ℝ) : Prop :=
  S 0 = 1 ∧ (∀ t : ℕ, 0 < S t) ∧ Antitone S ∧
    ∀ᶠ t : ℕ in atTop,
      S (t + 1) = S t - (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) *
        linInterp S ((t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1)

/-- Definitional equality for `IsUnflooredDelaySol`. -/
theorem isUnflooredDelaySol_def (q : unitInterval) (a b : ℝ) (S : ℕ → ℝ) :
    IsUnflooredDelaySol q a b S =
      (S 0 = 1 ∧ (∀ t : ℕ, 0 < S t) ∧ Antitone S ∧
        ∀ᶠ t : ℕ in atTop,
          S (t + 1) = S t - (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) *
            linInterp S ((t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1)) := rfl

/-- Characterization of `IsUnflooredDelaySol` as a conjunction of initial normalization, strict
positivity, antitonicity, and the eventual continuous-delay recurrence. -/
@[simp]
theorem isUnflooredDelaySol_iff (q : unitInterval) (a b : ℝ) (S : ℕ → ℝ) :
    IsUnflooredDelaySol q a b S ↔
      S 0 = 1 ∧ (∀ t : ℕ, 0 < S t) ∧ Antitone S ∧
        ∀ᶠ t : ℕ in atTop,
          S (t + 1) = S t - (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) *
            linInterp S ((t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1) := Iff.rfl

/-- Weierstrass product lower bound `1 - ∑_{i ∈ [k, n)} a i ≤ ∏_{i ∈ [k, n)} (1 - a i)` and
non-negativity for `0 ≤ a i ≤ 1`. -/
lemma prod_one_sub_ge_one_sub_sum {a : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (ha : ∀ i ∈ Finset.Ico k n, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ Finset.Ico k n, a i ≤ ∏ i ∈ Finset.Ico k n, (1 - a i) ∧
      0 ≤ ∏ i ∈ Finset.Ico k n, (1 - a i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ i ∈ Finset.Ico k (k + m), 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦
      ha i (Finset.Ico_subset_Ico_right (Nat.le_succ _) hi)
    obtain ⟨ih_le, ih_nonneg⟩ := ih (Nat.le_add_right k m) h1
    have hlast := ha (k + m) (Finset.mem_Ico.mpr ⟨Nat.le_add_right k m, Nat.lt_succ_self _⟩)
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico k (k + m), a i :=
      Finset.sum_nonneg fun i hi ↦ (h1 i hi).1
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k m),
      Finset.prod_Ico_succ_top (Nat.le_add_right k m)]
    refine ⟨?_, mul_nonneg ih_nonneg (sub_nonneg.mpr hlast.2)⟩
    have hmul : (1 - ∑ i ∈ Finset.Ico k (k + m), a i) * (1 - a (k + m)) ≤
        (∏ i ∈ Finset.Ico k (k + m), (1 - a i)) * (1 - a (k + m)) :=
      mul_le_mul_of_nonneg_right ih_le (sub_nonneg.mpr hlast.2)
    have hprod_nonneg : 0 ≤ (∑ i ∈ Finset.Ico k (k + m), a i) * a (k + m) :=
      mul_nonneg hsum_nonneg hlast.1
    linarith

/-- Discrete Grönwall-type product bound `(∏_{i ∈ [k, n)} (1 - c i)) * f k ≤ f n` from step
inequalities `(1 - c i) * f i ≤ f (i + 1)` with `0 ≤ 1 - c i`. -/
lemma prod_step_le_of_step_le {f c : ℕ → ℝ} {k n : ℕ} (hkn : k ≤ n)
    (hc : ∀ i ∈ Finset.Ico k n, 0 ≤ 1 - c i)
    (hstep : ∀ i ∈ Finset.Ico k n, (1 - c i) * f i ≤ f (i + 1)) :
    (∏ i ∈ Finset.Ico k n, (1 - c i)) * f k ≤ f n := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hkn
    simp
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hkn with hlt | rfl
    · have hkn' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have ih' := ih hkn' (fun i hi ↦ hc i (Finset.Ico_subset_Ico_right (Nat.le_succ _) hi))
        (fun i hi ↦ hstep i (Finset.Ico_subset_Ico_right (Nat.le_succ _) hi))
      have hn_mem : n ∈ Finset.Ico k (n + 1) := Finset.mem_Ico.mpr ⟨hkn', Nat.lt_succ_self _⟩
      rw [Finset.prod_Ico_succ_top hkn']
      calc (∏ i ∈ Finset.Ico k n, (1 - c i)) * (1 - c n) * f k
          = (1 - c n) * ((∏ i ∈ Finset.Ico k n, (1 - c i)) * f k) := by ring
        _ ≤ (1 - c n) * f n := mul_le_mul_of_nonneg_left ih' (hc n hn_mem)
        _ ≤ f (n + 1) := hstep n hn_mem
    · simp

/-- Existence of a warm-up threshold `T₀ ≥ 2` above which the critical logarithmic trap profile
satisfies the delay-bounds needed to construct an antitone solution. -/
lemma choose_delay_threshold (q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : ℝ) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
      1 ≤ hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b ∧
        (t : ℝ) / 2 + 1 ≤ (t : ℝ) - (hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b) ∧
        2 * hodBeta (q : ℝ) b / ((t : ℝ) + 1) ≤ 1 / 2 ∧
        (hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b + 1) *
          (2 * hodBeta (q : ℝ) b / ((t : ℝ) / 2)) ≤ 1 / 4 := by
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have ha : 0 < a := hodCritCoeff_pos hq0 hq1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hlog_div : Tendsto (fun t : ℕ ↦ (a * Real.log ((t : ℝ) + 1) + b + 1) / (t : ℝ))
      atTop (𝓝 0) := by
    have hinv : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ c / x) atTop (𝓝 0) := fun c ↦ by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero
    have hbound : Tendsto (fun x : ℝ ↦ a * (Real.log x / x) + (a * Real.log 2 + b + 1) / x)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul tendsto_log_div_id).add (hinv _)
    have h1 : Tendsto (fun x : ℝ ↦ (a * Real.log (x + 1) + b + 1) / x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hinv (b + 1)) hbound ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.log_nonneg (by linarith : 1 ≤ x + 1)]) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hle := Real.log_le_log (by linarith : 0 < x + 1) (by linarith : x + 1 ≤ 2 * x)
        rw [Real.log_mul two_ne_zero (by linarith)] at hle
        have hdiv := div_le_div_of_nonneg_right
          (show a * Real.log (x + 1) + b + 1 ≤ a * Real.log x + (a * Real.log 2 + b + 1) by
            nlinarith) (by linarith : 0 ≤ x)
        simpa only [add_div, mul_div_assoc] using hdiv
    exact h1.comp tendsto_natCast_atTop_atTop
  have hlog_atTop : Tendsto (fun t : ℕ ↦ a * Real.log ((t : ℝ) + 1) + b) atTop atTop := by
    have hnat : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((Real.tendsto_log_atTop.comp hnat).const_mul_atTop ha).atTop_add tendsto_const_nhds
  have hmin_pos : (0 : ℝ) < min (1 / 4 : ℝ) (1 / (16 * β)) :=
    lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hlog_atTop.eventually_ge_atTop 1).and
    ((hlog_div.eventually (ge_mem_nhds hmin_pos)).and
      ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * β + 1)))))
  refine ⟨T₀, (hT₀ T₀ le_rfl).2.2.1, fun t ht ↦ ?_⟩
  obtain ⟨ht1, ht2, ht2_nat, ht_beta⟩ := hT₀ t ht
  have ht0 : 0 < (t : ℝ) := by positivity
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2_nat
  have hle_quarter : a * Real.log ((t : ℝ) + 1) + b + 1 ≤ (t : ℝ) / 4 := by
    linarith [(div_le_iff₀ ht0).mp (ht2.trans (min_le_left _ _))]
  have h16 : (a * Real.log ((t : ℝ) + 1) + b + 1) / (t : ℝ) ≤ 1 / (16 * β) :=
    ht2.trans (min_le_right _ _)
  have hprod_le : (a * Real.log ((t : ℝ) + 1) + b + 1) * (2 * β / ((t : ℝ) / 2)) ≤ 1 / 4 := by
    rw [show (a * Real.log ((t : ℝ) + 1) + b + 1) * (2 * β / ((t : ℝ) / 2)) =
        (4 * β) * ((a * Real.log ((t : ℝ) + 1) + b + 1) / (t : ℝ)) by field_simp [ht0.ne']; ring]
    calc (4 * β) * ((a * Real.log ((t : ℝ) + 1) + b + 1) / (t : ℝ))
        ≤ (4 * β) * (1 / (16 * β)) := by gcongr
      _ = 1 / 4 := by field_simp [hβ.ne']; norm_num
  exact ⟨ht1, by linarith, (div_le_iff₀ (by positivity)).mpr (by linarith), hprod_le⟩

/-- One-step update rule for constructing an unfloored continuous-delay survival sequence with a
geometric warm-up phase up to `T₀`. -/
noncomputable def delayStep (q : unitInterval) (b : ℝ) (T₀ t : ℕ) (S : ℕ → ℝ) : ℝ :=
  if t + 1 ≤ T₀ then (1 - 1 / (4 * (T₀ : ℝ))) * S t
  else S t - (q : ℝ) ^ (hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) *
    linInterp S ((t : ℝ) + 1 - (hodCritCoeff (q : ℝ) * Real.log ((t : ℝ) + 1) + b) - 1)

/-- Finite-horizon prefix sequence generated by iterating `delayStep` from initial value `1`. -/
noncomputable def delayPrefix (q : unitInterval) (b : ℝ) (T₀ : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun k ↦
    if k ≤ n then delayPrefix q b T₀ n k else delayStep q b T₀ n (delayPrefix q b T₀ n)

/-- Explicit witness sequence solving `IsUnflooredDelaySol q (hodCritCoeff q) b` obtained from the
diagonal of `delayPrefix`. -/
noncomputable def delayWitnessRec (q : unitInterval) (b : ℝ) (T₀ n : ℕ) : ℝ :=
  delayPrefix q b T₀ n n

private lemma delayPrefix_eq_of_le {q : unitInterval} {b : ℝ} {T₀ k m n : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) : delayPrefix q b T₀ m k = delayPrefix q b T₀ n k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc]
    have ih' := ih (Nat.le_add_right m d)
    have hk_le : k ≤ m + d := hkm.trans (Nat.le_add_right m d)
    dsimp only [delayPrefix]
    split_ifs with h
    · exact ih'
    · exact absurd hk_le h

private lemma delayWitnessRec_succ {q : unitInterval} {b : ℝ} {T₀ n : ℕ}
    (hu : ¬ n + 1 ≤ T₀ →
      (n : ℝ) + 1 - (hodCritCoeff (q : ℝ) * Real.log ((n : ℝ) + 1) + b) - 1 ≤ (n : ℝ)) :
    delayWitnessRec q b T₀ (n + 1) = delayStep q b T₀ n (delayWitnessRec q b T₀) := by
  dsimp only [delayWitnessRec, delayPrefix]
  split_ifs with h
  · omega
  · dsimp only [delayStep]
    split_ifs with hn
    · rfl
    · rw [linInterp_congr_le (S := delayPrefix q b T₀ n) (T := delayWitnessRec q b T₀) (hu hn)
        fun k hk ↦ (delayPrefix_eq_of_le le_rfl hk).symm]
      rfl

/-- Quantitative properties of the witness sequence `delayWitnessRec q b T₀`, including strict
positivity, antitonicity, multiplicative step lower bounds, and `IsUnflooredDelaySol`. -/
lemma delayWitnessRec_props (q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : ℝ) :
    ∃ T₀ : ℕ, 2 ≤ T₀ ∧
      let S := delayWitnessRec q b T₀
      S 0 = 1 ∧ (∀ t : ℕ, 0 < S t) ∧ Antitone S ∧
        (∀ t : ℕ, T₀ ≤ t → (1 - 2 * hodBeta (q : ℝ) b / ((t : ℝ) + 1)) * S t ≤ S (t + 1)) ∧
        IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S := by
  obtain ⟨T₀, hT₀2, hT₀⟩ := choose_delay_threshold q hq0 hq1 b
  let S := delayWitnessRec q b T₀
  let a := hodCritCoeff (q : ℝ)
  let β := hodBeta (q : ℝ) b
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
  let stepCoeff : ℕ → ℝ := fun s ↦ if s < T₀ then 1 / (4 * (T₀ : ℝ)) else 2 * β / ((s : ℝ) + 1)
  have hstep_bounds : ∀ n : ℕ,
      (∀ k ≤ n, 0 < S k) ∧ (∀ k < n, S (k + 1) ≤ S k) ∧
      (∀ k < n, (1 - stepCoeff k) * S k ≤ S (k + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ (Nat.not_lt_zero k hk).elim,
        fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
      obtain rfl := Nat.le_zero.mp hk
      simp [S, delayWitnessRec, delayPrefix]
    | succ n ih =>
      obtain ⟨ih_pos, ih_anti, ih_step⟩ := ih
      have hS_anti_n : ∀ i j, i ≤ j → j ≤ n → S j ≤ S i := fun i j hij hjn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
        induction m with
        | zero => simp
        | succ m ihm =>
          exact (ih_anti (i + m) (by omega)).trans (ihm (Nat.le_add_right i m) (by omega))
      have hSn1 : 0 < S (n + 1) ∧ S (n + 1) ≤ S n ∧ (1 - stepCoeff n) * S n ≤ S (n + 1) := by
        by_cases hnT : n + 1 ≤ T₀
        · have hrec : S (n + 1) = (1 - 1 / (4 * (T₀ : ℝ))) * S n := by
            rw [show S (n + 1) = delayWitnessRec q b T₀ (n + 1) from rfl,
              delayWitnessRec_succ (fun h ↦ (h hnT).elim)]
            dsimp only [delayStep]; split_ifs; rfl
          have hc_lo : 0 ≤ 1 / (4 * (T₀ : ℝ)) := by positivity
          have hc_hi : 1 / (4 * (T₀ : ℝ)) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
            linarith
          have hSn : 0 < S n := ih_pos n le_rfl
          have hstep_eq : stepCoeff n = 1 / (4 * (T₀ : ℝ)) := by
            dsimp only [stepCoeff]; split_ifs with h
            · rfl
            · omega
          rw [hrec, hstep_eq]
          exact ⟨mul_pos (by linarith) hSn, by nlinarith, le_rfl⟩
        · have hn_ge : T₀ ≤ n := by omega
          obtain ⟨hx1, hu_lo, hbeta_le, hprod_le⟩ := hT₀ n hn_ge
          let u := (n : ℝ) + 1 - (a * Real.log ((n : ℝ) + 1) + b) - 1
          have hu_eq : u = (n : ℝ) - (a * Real.log ((n : ℝ) + 1) + b) := by dsimp only [u]; ring
          have hu_hi : u ≤ (n : ℝ) - 1 := by linarith
          have hu_half : (n : ℝ) / 2 + 1 ≤ u := by linarith
          have hu0 : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hrpow : (q : ℝ) ^ (a * Real.log ((n : ℝ) + 1) + b) * (1 - (q : ℝ)) =
              β / ((n : ℝ) + 1) := hodTrapProfile_rpow_mul_one_sub hq0 hq1 (by positivity)
          have hrec : S (n + 1) = S n - (β / ((n : ℝ) + 1)) * linInterp S u := by
            rw [show S (n + 1) = delayWitnessRec q b T₀ (n + 1) from rfl,
              delayWitnessRec_succ (fun _ ↦ by linarith), ← hrpow]
            dsimp only [delayStep]; split_ifs; rfl
          let k := ⌊u⌋.toNat
          have hnonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu0
          have hk_le_n : k ≤ n := by
            have := Int.floor_le_iff.mpr (by push_cast; linarith : u < ((n : ℤ) : ℝ) + 1)
            omega
          have hfl_eq : (⌊u⌋ : ℝ) = (k : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm
          have hk_ge_half : (n : ℝ) / 2 ≤ (k : ℝ) := by linarith [Int.sub_one_lt_floor u]
          have hn_sub_k : (n : ℝ) - (k : ℝ) ≤ a * Real.log ((n : ℝ) + 1) + b + 1 := by
            linarith [Int.sub_one_lt_floor u]
          have hlin_le_Sk : linInterp S u ≤ S k := by
            rcases eq_or_lt_of_le (show u ≤ (n : ℝ) by linarith) with hun | hlt
            · rw [hun, linInterp_nat, show k = n from by
                dsimp only [k]; rw [hun, Int.floor_natCast, Int.toNat_natCast]]
            · rw [linInterp_def]; split_ifs with hu0_le
              · exact absurd hu0_le (not_le.mpr (by linarith))
              · have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
                have hf1 : Int.fract u < 1 := Int.fract_lt_one u
                have hfl : ⌊u⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
                nlinarith [hS_anti_n k (k + 1) (Nat.le_succ _) (by omega)]
          have hlin_pos : 0 < linInterp S u := linInterp_pos_of_pos_le hu0 (by linarith) ih_pos
          have hSn_prod : (1 / 2 : ℝ) * S k ≤ S n := by
            have hratio : (∏ i ∈ Finset.Ico k n, (1 - stepCoeff i)) * S k ≤ S n := by
              refine prod_step_le_of_step_le hk_le_n (fun i hi ↦ ?_) fun i hi ↦
                ih_step i (Finset.mem_Ico.mp hi).2
              rw [Finset.mem_Ico] at hi; dsimp only [stepCoeff]; split_ifs with hs
              · have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
                rw [sub_nonneg, div_le_one (by positivity)]; linarith
              · linarith [(hT₀ i (by omega)).2.2.1]
            have hcoeff_bd : ∀ i ∈ Finset.Ico k n, 0 ≤ stepCoeff i ∧ stepCoeff i ≤ 1 := by
              intro i hi; rw [Finset.mem_Ico] at hi; dsimp only [stepCoeff]; split_ifs with hs
              · have : (2 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀2
                exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
              · exact ⟨by positivity, (hT₀ i (by omega)).2.2.1.trans (by norm_num)⟩
            have hsum_bd : ∑ i ∈ Finset.Ico k n, stepCoeff i ≤ 1 / 2 := by
              have hn0 : (0 : ℝ) < (n : ℝ) / 2 := by
                have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
                linarith
              have hsplit : ∑ i ∈ Finset.Ico k n, stepCoeff i ≤
                  (∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ)))) +
                    ∑ _i ∈ (Finset.Ico k n).filter (¬ · < T₀), (2 * β / ((n : ℝ) / 2)) := by
                rw [show ∑ i ∈ Finset.Ico k n, stepCoeff i =
                  (∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ)))) +
                    ∑ i ∈ (Finset.Ico k n).filter (¬ · < T₀), (2 * β / ((i : ℝ) + 1)) from by
                  simp only [stepCoeff, Finset.sum_ite]]
                gcongr with i hi
                have hik : (k : ℝ) ≤ (i : ℝ) := by
                  exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
                linarith
              have hpart1 :
                  ∑ _i ∈ (Finset.Ico k n).filter (· < T₀), (1 / (4 * (T₀ : ℝ))) ≤ 1 / 4 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard : (((Finset.Ico k n).filter (· < T₀)).card : ℝ) ≤ (T₀ : ℝ) := by
                  exact_mod_cast ((Finset.card_le_card fun i hi ↦ Finset.mem_range.mpr
                    (Finset.mem_filter.mp hi).2).trans_eq (Finset.card_range T₀))
                exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq
                  (by field_simp [hT₀_pos.ne'])
              have hpart2 : ∑ _i ∈ (Finset.Ico k n).filter (¬ · < T₀),
                  (2 * β / ((n : ℝ) / 2)) ≤ 1 / 4 := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have hcard :
                    (((Finset.Ico k n).filter (¬ · < T₀)).card : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
                  have h1 :
                      (((Finset.Ico k n).filter (¬ · < T₀)).card : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
                    exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Ico]))
                  rwa [Nat.cast_sub hk_le_n] at h1
                exact ((mul_le_mul_of_nonneg_right (hcard.trans hn_sub_k) (by positivity))).trans
                  hprod_le
              linarith
            have hprod_ge := (prod_one_sub_ge_one_sub_sum hk_le_n hcoeff_bd).1
            nlinarith [mul_le_mul_of_nonneg_right hprod_ge (ih_pos k hk_le_n).le]
          have hstep_eq : stepCoeff n = 2 * β / ((n : ℝ) + 1) := by
            dsimp only [stepCoeff]; split_ifs with h
            · exact absurd h (by omega)
            · rfl
          have hSn : 0 < S n := ih_pos n le_rfl
          have hSk_le : S k ≤ 2 * S n := by linarith
          have hbound_lin : (β / ((n : ℝ) + 1)) * linInterp S u ≤ (2 * β / ((n : ℝ) + 1)) * S n :=
            (mul_le_mul_of_nonneg_left (hlin_le_Sk.trans hSk_le) (by positivity)).trans_eq (by ring)
          have hge_step : (1 - stepCoeff n) * S n ≤ S (n + 1) := by rw [hstep_eq, hrec]; linarith
          refine ⟨by linarith [mul_pos (by linarith : 0 < 1 - 2 * β / ((n : ℝ) + 1)) hSn], ?_,
            hge_step⟩
          rw [hrec]
          linarith [mul_nonneg (show 0 ≤ β / ((n : ℝ) + 1) by positivity) hlin_pos.le]
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)) with hlt | rfl
        · exact ih_pos k (Nat.lt_succ_iff.mp hlt)
        · exact hSn1.1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ih_anti k hlt
        · exact hSn1.2.1
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact ih_step k hlt
        · exact hSn1.2.2
  have hS0 : S 0 = 1 := rfl
  refine ⟨T₀, hT₀2, hS0, fun t ↦ (hstep_bounds t).1 t le_rfl, ?_, fun t ht ↦ ?_, ?_⟩
  · exact antitone_nat_of_succ_le fun n ↦ (hstep_bounds (n + 1)).2.1 n (Nat.lt_succ_self n)
  · have h := (hstep_bounds (t + 1)).2.2 t (Nat.lt_succ_self t)
    dsimp only [stepCoeff] at h
    split_ifs at h with hlt
    · omega
    · exact h
  · refine ⟨hS0, fun t ↦ (hstep_bounds t).1 t le_rfl,
      antitone_nat_of_succ_le fun n ↦ (hstep_bounds (n + 1)).2.1 n (Nat.lt_succ_self n), ?_⟩
    rw [eventually_atTop]
    refine ⟨T₀, fun t ht ↦ ?_⟩
    rw [delayWitnessRec_succ (fun _ ↦ by linarith [(hT₀ t ht).1])]
    dsimp only [delayStep]
    split_ifs with hle
    · omega
    · rfl

/-- Existence of a positive, antitone solution to the unfloored continuous-delay survival
recurrence for every `q ∈ (0, 1)` and `a = hodCritCoeff q`, `b : ℝ`. -/
theorem exists_unflooredDelaySol (q : unitInterval) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (b : ℝ) :
    ∃ S : ℕ → ℝ, IsUnflooredDelaySol q (hodCritCoeff (q : ℝ)) b S := by
  obtain ⟨T₀, _, _, _, _, _, hsol⟩ := delayWitnessRec_props q hq0 hq1 b
  exact ⟨delayWitnessRec q b T₀, hsol⟩


end Papers.arxiv_2503_08171
