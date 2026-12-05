module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeroen Gardeyn, Tony Wauters, "A
   goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
   guillotine constraints", arXiv:2508.19306, https://arxiv.org/abs/2508.19306, DOI:
   https://doi.org/10.1016/j.ejor.2021.11.031. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Blinks Geometric Selection Distribution and Linear-Time Argmin Selection

Formalization of Section 4.3.2 (Equation 3, `main.tex:438-450`) and footnote 1
(`main.tex:358`) of `arXiv:2508.19306`.

## Main definitions

* `blinkProb`, `blinkPMF`: Geometric blink selection distribution `p(r) = (1 - β) β^(r - 1)`
  for `r ∈ ℕ+` (Equation 3, `main.tex:447`).
* `argminByCount`, `argminComparisons`: Linear-time most-restricted item selection
  (`main.tex:358`, footnote 1).

## Main results

* `blinkProb_step`, `blinkProb_strictAnti`, `blinkProb_zero_one`, `blinkProb_zero_of_one_lt`:
  Recurrence, strict monotonicity in rank for `0 < β < 1`, and pure best-fit limit `β = 0`.
* `blinkProb_hasSum_one`, `blinkProb_tsum_eq_one`, `blinkProb_expectation`: `blinkProb` defines
  a normalized probability distribution on `ℕ+` with expectation `(1 - β)⁻¹`.
* `argminByCount_spec`, `argminComparisons_eq`: Single-pass minimum selection returns a
  minimum-count item in `n - 1` comparisons.
-/

public section

namespace Papers.arxiv_2508_19306

/-! ### Blinks geometric selection distribution (Equation 3, `main.tex:438-450`) -/

/-- Probability `p(r) = (1 - β) · β^(r - 1)` of selecting the rank-`r` insertion option
(`r ∈ ℕ+`, Equation 3, `main.tex:447`). -/
@[expose] public def blinkProb (β : ℝ) (r : ℕ+) : ℝ :=
  (1 - β) * β ^ ((r : ℕ) - 1)

public theorem blinkProb_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (r : ℕ+) :
    0 ≤ blinkProb β r := by
  unfold blinkProb
  have h1b : 0 ≤ 1 - β := by linarith
  exact mul_nonneg h1b (pow_nonneg h0 _)

/-- Step recurrence `p(r + 1) = β · p(r)` reflecting the iterative skip-with-probability-`β`
mechanism (`main.tex:444`). -/
public theorem blinkProb_step (β : ℝ) (r : ℕ+) :
    blinkProb β (r + 1) = β * blinkProb β r := by
  unfold blinkProb
  have hnat : ((r + 1 : ℕ+) : ℕ) - 1 = ((r : ℕ) - 1) + 1 := by
    have hr := r.pos
    simp only [PNat.add_coe, PNat.val_ofNat]
    omega
  rw [hnat, pow_succ]
  ring

/-- For `0 < β < 1`, higher-ranked (cheaper) options have strictly higher selection probability. -/
public theorem blinkProb_strictAnti {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    StrictAnti (blinkProb β) := by
  intro a b hab
  unfold blinkProb
  have h1b : 0 < 1 - β := by linarith
  have hlt : (a : ℕ) - 1 < (b : ℕ) - 1 := by
    have ha := a.pos
    have hb := b.pos
    have hab' : (a : ℕ) < (b : ℕ) := hab
    omega
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ h0 h1 hlt) h1b

/-- Pure best-fit limit `β = 0`: rank 1 is selected with probability 1, and all worse ranks
with probability 0 (`main.tex:444`). -/
public theorem blinkProb_zero_one : blinkProb 0 1 = 1 := by
  simp [blinkProb]

public theorem blinkProb_zero_of_one_lt {r : ℕ+} (hr : 1 < r) : blinkProb 0 r = 0 := by
  unfold blinkProb
  have hne : (r : ℕ) - 1 ≠ 0 := by
    have hr' : 1 < (r : ℕ) := hr
    omega
  rw [zero_pow hne, mul_zero]

private def pnatEquivNat : ℕ+ ≃ ℕ where
  toFun r := (r : ℕ) - 1
  invFun n := ⟨n + 1, Nat.succ_pos n⟩
  left_inv r := by
    apply Subtype.ext
    exact Nat.sub_add_cancel r.pos
  right_inv n := by simp

/-- Equation (3) defines a normalized probability distribution on `ℕ+`: `∑_{r=1}^∞ p(r) = 1`. -/
public theorem blinkProb_hasSum_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (blinkProb β) 1 := by
  have hnat : HasSum (fun n : ℕ ↦ (1 - β) * β ^ n) 1 := by
    have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - β)
    have h1b : 1 - β ≠ 0 := by linarith
    simpa only [mul_inv_cancel₀ h1b] using hg
  exact (pnatEquivNat.hasSum_iff (f := fun n : ℕ ↦ (1 - β) * β ^ n)).mpr hnat

public theorem blinkProb_tsum_eq_one {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    ∑' r : ℕ+, blinkProb β r = 1 :=
  (blinkProb_hasSum_one h0 h1).tsum_eq

/-- Canonical `PMF ℕ+` for the blink selection distribution (Equation 3, `main.tex:447`). -/
@[expose] public noncomputable def blinkPMF (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1) : PMF ℕ+ :=
  ⟨fun r ↦ ENNReal.ofReal (blinkProb β r), by
    have hnn : ∀ r : ℕ+, 0 ≤ blinkProb β r := blinkProb_nonneg h0 (le_of_lt h1)
    have hnn_sum : HasSum (fun r : ℕ+ ↦ Real.toNNReal (blinkProb β r)) 1 := by
      rw [← NNReal.hasSum_coe]
      simpa only [NNReal.coe_one, Real.coe_toNNReal _ (hnn _)] using blinkProb_hasSum_one h0 h1
    simpa only [ENNReal.ofReal, ENNReal.coe_one] using ENNReal.hasSum_coe.mpr hnn_sum⟩

/-- Expected selected rank under blinking rate `β ∈ [0, 1)` equals `(1 - β)⁻¹`. -/
public theorem blinkProb_expectation {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    (∑' r : ℕ+, ((r : ℕ) : ℝ) * blinkProb β r) = (1 - β)⁻¹ := by
  have hnorm : ‖β‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    exact h1
  have h1b : 1 - β ≠ 0 := by linarith
  have hmul := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - β)
  have hgeom := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - β)
  have hadd := hmul.add hgeom
  have hval : (1 - β) * (β / (1 - β) ^ 2) + (1 - β) * (1 - β)⁻¹ = (1 - β)⁻¹ := by
    field_simp [h1b]
    ring
  rw [hval] at hadd
  have hfn : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((1 - β) * β ^ n)) =
      fun n : ℕ ↦ (1 - β) * ((n : ℝ) * β ^ n) + (1 - β) * β ^ n := by
    funext n
    push_cast
    ring
  rw [← hfn] at hadd
  have hEq : (fun r : ℕ+ ↦ ((r : ℕ) : ℝ) * blinkProb β r) =
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((1 - β) * β ^ n)) ∘ pnatEquivNat := by
    funext r
    have hr : ((r : ℕ) - 1) + 1 = (r : ℕ) := Nat.sub_add_cancel r.pos
    change ((r : ℕ) : ℝ) * ((1 - β) * β ^ ((r : ℕ) - 1)) =
      ((((r : ℕ) - 1) + 1 : ℕ) : ℝ) * ((1 - β) * β ^ ((r : ℕ) - 1))
    rw [hr]
  rw [hEq]
  exact ((pnatEquivNat.hasSum_iff).mpr hadd).tsum_eq

/-! ### Linear-time most-restricted item selection (`main.tex:358`, footnote 1) -/

/-- Single-pass selection of a minimum-count item from a cached `(item, optionCount)` table
(`main.tex:358`, footnote 1). -/
@[expose] public def argminByCount {α : Type*} : List (α × ℕ) → Option (α × ℕ)
  | [] => none
  | [x] => some x
  | x :: rest =>
      match argminByCount rest with
      | none => some x
      | some y => if x.2 ≤ y.2 then some x else some y

/-- Exact number of comparisons performed by `argminByCount`. -/
@[expose] public def argminComparisons {α : Type*} : List (α × ℕ) → ℕ
  | [] => 0
  | [_] => 0
  | _ :: rest => 1 + argminComparisons rest

/-- `argminByCount` returns a member of the table achieving the minimum option count. -/
public theorem argminByCount_spec {α : Type*} :
    ∀ {l : List (α × ℕ)}, l ≠ [] →
      ∃ best ∈ l, argminByCount l = some best ∧ ∀ x ∈ l, best.2 ≤ x.2
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton_self x, rfl, fun y hy ↦ by rw [List.mem_singleton.mp hy]⟩
  | x :: y :: rest, _ => by
    rcases argminByCount_spec (l := y :: rest) (List.cons_ne_nil _ _) with ⟨m, hm, heq, hmin⟩
    simp only [argminByCount, heq]
    by_cases hle : x.2 ≤ m.2
    · refine ⟨x, List.mem_cons_self .., by simp [hle], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact le_rfl
      · exact le_trans hle (hmin z hmem)
    · refine ⟨m, List.mem_cons_of_mem _ hm, by simp [hle], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · omega
      · exact hmin z hmem

/-- `argminByCount` runs in linear time: on a table of `n` items it performs `n - 1 ≤ n`
comparisons (`main.tex:358`, footnote 1). -/
public theorem argminComparisons_eq {α : Type*} :
    ∀ l : List (α × ℕ), argminComparisons l = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    have ih := argminComparisons_eq (b :: rest)
    simp only [argminComparisons, List.length_cons] at ih ⊢
    omega

end Papers.arxiv_2508_19306
