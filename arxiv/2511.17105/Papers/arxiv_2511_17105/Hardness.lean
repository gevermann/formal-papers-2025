module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Agnetis, Roel Leus, Emmeline
   Perneel, Ilaria Salvadori, "The Unreliable Job Selection and Sequencing Problem",
   arXiv:2511.17105, https://arxiv.org/abs/2511.17105. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2511_17105.ApproxLog
public import Papers.arxiv_2511_17105.Defs
public import Papers.arxiv_2511_17105.ProductPartition
public import Papers.arxiv_2511_17105.SSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness of UJSSP and Downward-Recursive SSP (Theorem 3)

This module formalizes **Theorem 3 (`thm:comp`)** and the downward-recursive SSP hardness
corollary (Section 3.3, lines 213–276) of Agnetis–Leus–Perneel–Salvadori (`arXiv:2511.17105`)
unconditionally under standard Lean axioms. (NP-membership and NP-completeness are completed in
`Papers.arxiv_2511_17105.NPComplete`.)

## Main definitions

* `Papers.arxiv_2511_17105.pppToRealUJSSP`: exact real-valued UJSSP instance from a PPP instance
  (Eqs. `eq:pij`–`eq:cj`).
* `Papers.arxiv_2511_17105.UJSSPDecisionInstance`, `Papers.arxiv_2511_17105.encUJSSP`: rational
  UJSSP decision instances and their binary encoding.
* `Papers.arxiv_2511_17105.UJSSPDecision`: the general UJSSP decision problem.
* `Papers.arxiv_2511_17105.DownwardRecursiveSSPDecision`: the downward-recursive SSP decision
  problem via `ujsspToSSP`.
* `Papers.arxiv_2511_17105.pppToUJSSP`: polynomial-time rational reduction from PPP to UJSSP.

## Main results

* `Papers.arxiv_2511_17105.pppToRealUJSSP_iff`: exact real-valued equivalence for Theorem 3.
* `Papers.arxiv_2511_17105.log_succ_sub_log_ge`, `Papers.arxiv_2511_17105.log_add_div_gap`:
  logarithmic precision and off-optimum separation bounds.
* `Papers.arxiv_2511_17105.ujssp_npHard`: **Theorem 3 (`thm:comp`)**, UJSSP is NP-hard.
* `Papers.arxiv_2511_17105.downwardRecursiveSSP_npHard`: downward-recursive SSP is NP-hard.
-/

public section

namespace Papers.arxiv_2511_17105

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Constant-ratio reward identity and logarithmic inequalities -/

/-- Whenever every job satisfies `π_j * r_j = M * (1 - π_j)` (constant ratio `Z_j = M`),
every duplicate-free sequence `σ` has expected reward `M * (1 - ∏_{j ∈ σ} π_j)`, independent of
the ordering (Section 3.3, lines 242–251). -/
theorem seqReward_eq_of_const_ratio {n : ℕ} (inst : UJSSPInstance n) (M : ℝ)
    (hratio : ∀ j : Fin n, inst.prob j * inst.reward j = M * (1 - inst.prob j)) :
    ∀ σ : List (Fin n), σ.Nodup →
      seqReward inst σ = M * (1 - ∏ j ∈ σ.toFinset, inst.prob j)
  | [], _ => by simp [seqReward_nil]
  | j :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := seqReward_eq_of_const_ratio inst M hratio rest hnd.2
    rw [seqReward_cons, ih, List.toFinset_cons,
      Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1)]
    have hj := hratio j
    nlinarith

/-- Consequently, `subsetReward inst S = M * (1 - ∏_{j ∈ S} π_j)` under constant ratio `M`. -/
theorem subsetReward_eq_of_const_ratio {n : ℕ} (inst : UJSSPInstance n) (M : ℝ)
    (hratio : ∀ j : Fin n, inst.prob j * inst.reward j = M * (1 - inst.prob j))
    (S : Finset (Fin n)) :
    subsetReward inst S = M * (1 - ∏ j ∈ S, inst.prob j) := by
  rw [subsetReward_eq_seqReward,
    seqReward_eq_of_const_ratio inst M hratio (subsetSeq S) (subsetSeq_nodup S),
    toFinset_subsetSeq]

/-- Elementary inequality `1 + ln M ≤ ln x + M / x` for positive reals `M, x > 0`
(Section 3.3, line 268). -/
theorem log_add_div_ge {M x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    1 + Real.log M ≤ Real.log x + M / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hM hx)
  rw [Real.log_div hM.ne' hx.ne'] at h
  linarith

/-- Equality `1 + ln M = ln x + M / x` holds if and only if `x = M`. -/
theorem log_add_div_eq_iff {M x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    Real.log x + M / x = 1 + Real.log M ↔ x = M := by
  constructor
  · intro heq
    by_contra hne
    have hne1 : M / x ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq hx.ne'] at h1
      exact hne h1.symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hM hx) hne1
    rw [Real.log_div hM.ne' hx.ne'] at hlt
    linarith
  · rintro rfl
    rw [div_self hM.ne']
    ring

/-- Quantitative off-optimum separation: for positive integers `1 ≤ M ≤ W`, `1 ≤ x ≤ W` with
`x ≠ M`, `ln x + M / x - (1 + ln M) ≥ 1 / (4 W^2)`. -/
theorem log_add_div_gap {M x W : ℕ} (hM1 : 1 ≤ M) (hMW : M ≤ W)
    (hx1 : 1 ≤ x) (hxW : x ≤ W) (hne : x ≠ M) :
    1 + Real.log (M : ℝ) + (1 : ℝ) / (4 * (W : ℝ) ^ 2) ≤
      Real.log (x : ℝ) + (M : ℝ) / (x : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℝ := (M : ℝ) / (x : ℝ)
  have hypos : 0 < y := div_pos hMpos hxpos
  have hsqy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
    have hmul : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
    calc
      Real.log y = Real.log (Real.sqrt y * Real.sqrt y) := by rw [hmul]
      _ = Real.log (Real.sqrt y) + Real.log (Real.sqrt y) :=
        Real.log_mul hsqy_pos.ne' hsqy_pos.ne'
      _ = 2 * Real.log (Real.sqrt y) := by ring
  have hstep1 : (Real.sqrt y - 1) ^ 2 ≤ y - 1 - Real.log y := by
    have hle := Real.log_le_sub_one_of_pos hsqy_pos
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hypos.le
    nlinarith
  have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hsqx_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hxpos
  have hsum_pos : 0 < Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ) := by positivity
  have hdiff_ge : (1 : ℝ) ≤ ((M : ℝ) - (x : ℝ)) ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (x : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (M : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hden_le : (x : ℝ) * (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ)) ^ 2 ≤ 4 * (W : ℝ) ^ 2 := by
    have hsum_sq : (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ)) ^ 2 ≤ 2 * ((M : ℝ) + (x : ℝ)) := by
      have h1 : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
      have h2 : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hxpos.le
      have h3 : 0 ≤ (Real.sqrt (M : ℝ) - Real.sqrt (x : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    have hMW_R : (M : ℝ) ≤ (W : ℝ) := by exact_mod_cast hMW
    have hxW_R : (x : ℝ) ≤ (W : ℝ) := by exact_mod_cast hxW
    have h4W : (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ)) ^ 2 ≤ 4 * (W : ℝ) := by linarith
    nlinarith [sq_nonneg (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ))]
  have hstep2 : (1 : ℝ) / (4 * (W : ℝ) ^ 2) ≤ (Real.sqrt y - 1) ^ 2 := by
    have hsqrt_div : Real.sqrt y = Real.sqrt (M : ℝ) / Real.sqrt (x : ℝ) :=
      Real.sqrt_div hMpos.le (x : ℝ)
    have hM_sq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMpos.le
    have hx_sq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hxpos.le
    have hdiff_sq :
        (Real.sqrt (M : ℝ) - Real.sqrt (x : ℝ)) * (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ)) =
          (M : ℝ) - (x : ℝ) := by
      nlinarith [hM_sq, hx_sq]
    have hident :
        (Real.sqrt y - 1) ^ 2 =
          ((M : ℝ) - (x : ℝ)) ^ 2 / ((x : ℝ) * (Real.sqrt (M : ℝ) + Real.sqrt (x : ℝ)) ^ 2) := by
      rw [hsqrt_div, ← hdiff_sq]
      field_simp [hsqx_pos.ne', hxpos.ne', hsum_pos.ne']
      rw [hx_sq]
      ring
    rw [hident, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlog_sub : Real.log y = Real.log (M : ℝ) - Real.log (x : ℝ) :=
    Real.log_div hMpos.ne' hxpos.ne'
  dsimp only [y] at hstep1 hlog_sub
  linarith

/-- Precision gap from Section 3.3 (line 271): for every `W ≥ 3`,
`1 / W^2 < 1 / W - 1 / W^2 ≤ ln (W + 1) - ln W`. -/
theorem log_succ_sub_log_ge {W : ℕ} (hW : 3 ≤ W) :
    (1 : ℝ) / (W : ℝ) ^ 2 < 1 / (W : ℝ) - 1 / (W : ℝ) ^ 2 ∧
      1 / (W : ℝ) - 1 / (W : ℝ) ^ 2 ≤ Real.log ((W : ℝ) + 1) - Real.log (W : ℝ) := by
  have hW_R : (3 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  have hW1pos : (0 : ℝ) < (W : ℝ) + 1 := by linarith
  constructor
  · have hW2pos : (0 : ℝ) < (W : ℝ) ^ 2 := by positivity
    rw [lt_sub_iff_add_lt]
    have h1 : (1 : ℝ) / (W : ℝ) ^ 2 + 1 / (W : ℝ) ^ 2 = 2 / (W : ℝ) ^ 2 := by ring
    rw [h1, div_lt_div_iff₀ hW2pos hWpos]
    nlinarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hWpos hW1pos)
    rw [Real.log_div hWpos.ne' hW1pos.ne'] at hlog
    have hinv : (1 : ℝ) / (W : ℝ) - 1 / (W : ℝ) ^ 2 ≤ 1 - (W : ℝ) / ((W : ℝ) + 1) := by
      have h1 : 1 - (W : ℝ) / ((W : ℝ) + 1) = 1 / ((W : ℝ) + 1) := by
        field_simp [hW1pos.ne']; ring
      have h2 : (1 : ℝ) / (W : ℝ) - 1 / (W : ℝ) ^ 2 = ((W : ℝ) - 1) / (W : ℝ) ^ 2 := by
        field_simp [hWpos.ne']
      rw [h1, h2, div_le_div_iff₀ (by positivity) hW1pos]
      nlinarith
    linarith

/-! ### Part 2: Exact real-valued PPP → UJSSP reduction (Eqs. `eq:pij`–`target2`) -/

/-- Exact real-valued UJSSP instance constructed from a PPP instance `a` with entries `≥ 2`
(Eqs. `eq:pij`–`eq:cj`, Section 3.3). -/
noncomputable def pppToRealUJSSP (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i]) :
    UJSSPInstance a.length where
  prob i := (a[i] : ℝ)⁻¹
  reward i := Real.sqrt (a.prod : ℝ) * ((a[i] : ℝ) - 1)
  cost i := Real.log (a[i] : ℝ)
  prob_nonneg i := by positivity
  prob_le_one i := by
    have h2 : (2 : ℝ) ≤ (a[i] : ℝ) := by exact_mod_cast ha i
    exact inv_le_one_of_one_le₀ (by linarith)
  reward_nonneg i := by
    have h2 : (2 : ℝ) ≤ (a[i] : ℝ) := by exact_mod_cast ha i
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  cost_nonneg i := by
    have h2 : (2 : ℝ) ≤ (a[i] : ℝ) := by exact_mod_cast ha i
    exact Real.log_nonneg (by linarith)

/-- Success probability of job `i` in `pppToRealUJSSP a ha`. -/
theorem pppToRealUJSSP_prob (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (i : Fin a.length) : (pppToRealUJSSP a ha).prob i = (a[i] : ℝ)⁻¹ := by rfl

/-- Selection cost of job `i` in `pppToRealUJSSP a ha`. -/
theorem pppToRealUJSSP_cost (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (i : Fin a.length) : (pppToRealUJSSP a ha).cost i = Real.log (a[i] : ℝ) := by rfl

/-- Every job in `pppToRealUJSSP a ha` satisfies `π_j * r_j = √W * (1 - π_j)`. -/
theorem pppToRealUJSSP_const_ratio (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (i : Fin a.length) :
    (pppToRealUJSSP a ha).prob i * (pppToRealUJSSP a ha).reward i =
      Real.sqrt (a.prod : ℝ) * (1 - (pppToRealUJSSP a ha).prob i) := by
  have hpos : (0 : ℝ) < (a[i] : ℝ) := by
    have : 2 ≤ a[i] := ha i
    exact Nat.cast_pos.mpr (by omega)
  simp only [pppToRealUJSSP]
  field_simp [hpos.ne']

/-- Every job in `pppToRealUJSSP a ha` has identical ratio `Z_j = √W` (line 243). -/
theorem pppToRealUJSSP_zRatio (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (i : Fin a.length) :
    (pppToRealUJSSP a ha).zRatio i = Real.sqrt (a.prod : ℝ) := by
  have h2 : (2 : ℝ) ≤ (a[i] : ℝ) := by exact_mod_cast ha i
  have h1m : 1 - (pppToRealUJSSP a ha).prob i ≠ 0 := by
    simp only [pppToRealUJSSP]
    have hinv : (a[i] : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  rw [UJSSPInstance.zRatio_eq, pppToRealUJSSP_const_ratio, mul_div_cancel_right₀ _ h1m]

/-- `pppToRealUJSSP a ha` is automatically Z-ordered (since all `Z_j` are equal). -/
theorem pppToRealUJSSP_isZOrdered (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i]) :
    (pppToRealUJSSP a ha).IsZOrdered := by
  rw [UJSSPInstance.isZOrdered_iff]
  intro i j _
  rw [pppToRealUJSSP_const_ratio a ha i, pppToRealUJSSP_const_ratio a ha j]
  linarith

/-- Closed-form expected reward `R(S) = √W (1 - ∏_{j ∈ S} π_j)` (line 250). -/
theorem pppToRealUJSSP_subsetReward (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (S : Finset (Fin a.length)) :
    subsetReward (pppToRealUJSSP a ha) S =
      Real.sqrt (a.prod : ℝ) * (1 - ∏ j ∈ S, (a[j] : ℝ)⁻¹) :=
  subsetReward_eq_of_const_ratio (pppToRealUJSSP a ha) (Real.sqrt (a.prod : ℝ))
    (pppToRealUJSSP_const_ratio a ha) S

/-- Closed-form net expected profit `z(S) = √W (1 - (∏_{j ∈ S} a_j)⁻¹) - ln(∏_{j ∈ S} a_j)`
(Eq. `zs`, line 254). -/
theorem pppToRealUJSSP_subsetNetProfit (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i])
    (S : Finset (Fin a.length)) :
    subsetNetProfit (pppToRealUJSSP a ha) S =
      Real.sqrt (a.prod : ℝ) - Real.sqrt (a.prod : ℝ) / ((∏ j ∈ S, a[j] : ℕ) : ℝ) -
        Real.log ((∏ j ∈ S, a[j] : ℕ) : ℝ) := by
  rw [subsetNetProfit_eq, pppToRealUJSSP_subsetReward, subsetCost_eq_sum]
  have hprod_inv : ∏ j ∈ S, (a[j] : ℝ)⁻¹ = (((∏ j ∈ S, a[j] : ℕ) : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, Nat.cast_prod]
  have hlog_prod : ∑ j ∈ S, (pppToRealUJSSP a ha).cost j =
      Real.log ((∏ j ∈ S, a[j] : ℕ) : ℝ) := by
    simp only [pppToRealUJSSP]
    rw [Nat.cast_prod, Real.log_prod fun j _ => by
      have : 2 ≤ a[j] := ha j
      exact (Nat.cast_pos.mpr (by omega)).ne']
  rw [hprod_inv, hlog_prod, mul_sub, mul_one, ← div_eq_mul_inv]

/-- Product of all entries of a list equals the `Finset.univ` product over `Fin a.length`. -/
private theorem list_prod_eq_fin_prod (a : List ℕ) : a.prod = ∏ i : Fin a.length, a[i] := by
  induction a with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, ih]
    have hsucc : ∏ i : Fin (x :: l).length, (x :: l)[i] =
        (x :: l)[0] * ∏ i : Fin l.length, (x :: l)[i.succ] :=
      Fin.prod_univ_succ (fun i : Fin (l.length + 1) => (x :: l)[i])
    rw [hsucc]
    rfl

/-- Exact real-valued equivalence of Theorem 3 (`thm:comp`, Section 3.3, lines 257–270):
there exists a subset achieving target net profit `√W - 1 - ln √W` if and only if `a` is a
YES-instance of `ProductPartition`. -/
theorem pppToRealUJSSP_iff (a : List ℕ) (ha : ∀ i : Fin a.length, 2 ≤ a[i]) :
    (∃ S : Finset (Fin a.length),
      Real.sqrt (a.prod : ℝ) - 1 - Real.log (Real.sqrt (a.prod : ℝ)) ≤
        subsetNetProfit (pppToRealUJSSP a ha) S) ↔ a ∈ ProductPartition := by
  have ha1 : ∀ x ∈ a, 1 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h2 : 2 ≤ a[i] := ha ⟨i, hi⟩
    omega
  have hWpos_nat : 0 < a.prod := by
    rw [list_prod_eq_fin_prod]
    exact Finset.prod_pos fun i _ => by have := ha i; omega
  have hWpos : (0 : ℝ) < (a.prod : ℝ) := Nat.cast_pos.mpr hWpos_nat
  have hMpos : 0 < Real.sqrt (a.prod : ℝ) := Real.sqrt_pos.mpr hWpos
  rw [mem_productPartition_iff_finset]
  constructor
  · rintro ⟨S, hS⟩
    rw [pppToRealUJSSP_subsetNetProfit] at hS
    set x := ∏ j ∈ S, a[j]
    have hxpos_nat : 0 < x := Finset.prod_pos fun i _ => by have := ha i; omega
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hxpos_nat
    have hge := log_add_div_ge hMpos hxpos
    have heq : Real.log (x : ℝ) + Real.sqrt (a.prod : ℝ) / (x : ℝ) =
        1 + Real.log (Real.sqrt (a.prod : ℝ)) := by linarith
    have hx_eq : (x : ℝ) = Real.sqrt (a.prod : ℝ) :=
      (log_add_div_eq_iff hMpos hxpos).mp heq
    have hx_sq : (x : ℝ) ^ 2 = (a.prod : ℝ) := by
      rw [hx_eq, Real.sq_sqrt hWpos.le]
    have hx_sq_nat : x * x = a.prod := by
      have : ((x * x : ℕ) : ℝ) = (a.prod : ℝ) := by rw [Nat.cast_mul]; linarith
      exact Nat.cast_injective this
    refine ⟨ha1, S, ?_⟩
    have hmul : x * (∏ i ∈ Sᶜ, a[i]) = a.prod := by
      dsimp only [x]
      rw [Finset.prod_mul_prod_compl, list_prod_eq_fin_prod]
    exact Nat.eq_of_mul_eq_mul_left hxpos_nat (hx_sq_nat.trans hmul.symm)
  · rintro ⟨_, S, hS⟩
    refine ⟨S, ?_⟩
    rw [pppToRealUJSSP_subsetNetProfit]
    set x := ∏ j ∈ S, a[j] with hx_def
    have hx_sq_nat : x * x = a.prod := by
      rw [list_prod_eq_fin_prod, ← Finset.prod_mul_prod_compl S, ← hS, ← hx_def]
    have hx_eq : (x : ℝ) = Real.sqrt (a.prod : ℝ) := by
      have hsq : (a.prod : ℝ) = (x : ℝ) * (x : ℝ) := by exact_mod_cast hx_sq_nat.symm
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg x)]
    rw [hx_eq, div_self hMpos.ne']

/-! ### Part 3: Rational UJSSP and Downward-Recursive SSP decision problems -/

/-- A rational decision instance of UJSSP: a list of jobs `(π_j, r_j, c_j) ∈ ℚ³` and a rational
target net profit `target : ℚ`. -/
structure UJSSPDecisionInstance where
  /-- List of job triples `(π_j, r_j, c_j)`. -/
  jobs : List (ℚ × ℚ × ℚ)
  /-- Target expected net profit threshold. -/
  target : ℚ
  deriving DecidableEq, Repr

/-- Encoding of a single rational job triple `(π, r, c)`. -/
abbrev encJob : (ℚ × ℚ × ℚ) ↪ List Bool :=
  encPair encRat (encPair encRat encRat)

/-- Binary rational encoding of a `UJSSPDecisionInstance`. -/
def encUJSSP : UJSSPDecisionInstance ↪ List Bool :=
  (⟨fun inst => (inst.jobs, inst.target),
    fun a b h => by cases a; cases b; cases h; rfl⟩ :
      UJSSPDecisionInstance ↪ List (ℚ × ℚ × ℚ) × ℚ).trans
    (encPair (encList encJob) encRat)

/-- Unfolding lemma for `encUJSSP`. -/
theorem encUJSSP_apply (inst : UJSSPDecisionInstance) :
    encUJSSP inst = encPair (encList encJob) encRat (inst.jobs, inst.target) := by
  rfl

/-- Validity predicate on rational job triples: `0 ≤ π ≤ 1`, `0 ≤ r`, `0 ≤ c`. -/
def ValidUJSSPJobs (jobs : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ j ∈ jobs, 0 ≤ j.1 ∧ j.1 ≤ 1 ∧ 0 ≤ j.2.1 ∧ 0 ≤ j.2.2

/-- Characterization of `ValidUJSSPJobs`. -/
theorem validUJSSPJobs_iff (jobs : List (ℚ × ℚ × ℚ)) :
    ValidUJSSPJobs jobs ↔ ∀ j ∈ jobs, 0 ≤ j.1 ∧ j.1 ≤ 1 ∧ 0 ≤ j.2.1 ∧ 0 ≤ j.2.2 := by
  simp [ValidUJSSPJobs]

/-- Semantic conversion of valid rational jobs to the canonical real `UJSSPInstance`. -/
def toUJSSPInstance (jobs : List (ℚ × ℚ × ℚ)) (h : ValidUJSSPJobs jobs) :
    UJSSPInstance jobs.length where
  prob i := (jobs[i].1 : ℝ)
  reward i := (jobs[i].2.1 : ℝ)
  cost i := (jobs[i].2.2 : ℝ)
  prob_nonneg i := Rat.cast_nonneg.mpr (h _ (List.getElem_mem _)).1
  prob_le_one i := by exact_mod_cast (h _ (List.getElem_mem _)).2.1
  reward_nonneg i := Rat.cast_nonneg.mpr (h _ (List.getElem_mem _)).2.2.1
  cost_nonneg i := Rat.cast_nonneg.mpr (h _ (List.getElem_mem _)).2.2.2

/-- Probability projection of `toUJSSPInstance`. -/
theorem toUJSSPInstance_prob (jobs : List (ℚ × ℚ × ℚ)) (h : ValidUJSSPJobs jobs)
    (i : Fin jobs.length) : (toUJSSPInstance jobs h).prob i = (jobs[i].1 : ℝ) := by
  simp [toUJSSPInstance]

/-- Reward projection of `toUJSSPInstance`. -/
theorem toUJSSPInstance_reward (jobs : List (ℚ × ℚ × ℚ)) (h : ValidUJSSPJobs jobs)
    (i : Fin jobs.length) : (toUJSSPInstance jobs h).reward i = (jobs[i].2.1 : ℝ) := by
  simp [toUJSSPInstance]

/-- Cost projection of `toUJSSPInstance`. -/
theorem toUJSSPInstance_cost (jobs : List (ℚ × ℚ × ℚ)) (h : ValidUJSSPJobs jobs)
    (i : Fin jobs.length) : (toUJSSPInstance jobs h).cost i = (jobs[i].2.2 : ℝ) := by
  simp [toUJSSPInstance]

/-- The **UJSSP Decision Problem**: valid rational UJSSP instances admitting a duplicate-free job
sequence `σ` achieving net expected profit at least `inst.target`. -/
def UJSSPDecision : Set UJSSPDecisionInstance :=
  {inst | ∃ h : ValidUJSSPJobs inst.jobs,
    ∃ σ : List (Fin inst.jobs.length),
      σ.Nodup ∧ (inst.target : ℝ) ≤ seqNetProfit (toUJSSPInstance inst.jobs h) σ}

/-- Membership characterization of `UJSSPDecision`. -/
theorem mem_ujsspDecision_iff (inst : UJSSPDecisionInstance) :
    inst ∈ UJSSPDecision ↔
      ∃ h : ValidUJSSPJobs inst.jobs,
        ∃ σ : List (Fin inst.jobs.length),
          σ.Nodup ∧ (inst.target : ℝ) ≤ seqNetProfit (toUJSSPInstance inst.jobs h) σ := by
  simp [UJSSPDecision]

/-- The **Downward-Recursive SSP Decision Problem** (Section 3.3, line 276): valid Z-ordered
rational instances with `π_j < 1` defining a downward-recursive SSP (`ujsspToSSP`, proved downward
recursive by `ujsspToSSP_isDownwardRecursive`) that admits a subset `S` with
`sspNetProfit ≥ inst.target`. -/
def DownwardRecursiveSSPDecision : Set UJSSPDecisionInstance :=
  {inst | ∃ (h : ValidUJSSPJobs inst.jobs) (hlt : ∀ j, (toUJSSPInstance inst.jobs h).prob j < 1)
    (hz : (toUJSSPInstance inst.jobs h).IsZOrdered),
      ∃ S : Finset (Fin inst.jobs.length),
        (inst.target : ℝ) ≤ sspNetProfit (ujsspToSSP (toUJSSPInstance inst.jobs h) hlt hz) S}

/-- Membership characterization of `DownwardRecursiveSSPDecision`. -/
theorem mem_downwardRecursiveSSPDecision_iff (inst : UJSSPDecisionInstance) :
    inst ∈ DownwardRecursiveSSPDecision ↔
      ∃ (h : ValidUJSSPJobs inst.jobs) (hlt : ∀ j, (toUJSSPInstance inst.jobs h).prob j < 1)
        (hz : (toUJSSPInstance inst.jobs h).IsZOrdered),
          ∃ S : Finset (Fin inst.jobs.length),
            (inst.target : ℝ) ≤
              sspNetProfit (ujsspToSSP (toUJSSPInstance inst.jobs h) hlt hz) S := by
  simp [DownwardRecursiveSSPDecision]

/-! ### Part 4: Polynomial-time rational reduction from PPP to UJSSP -/

/-- Core builder for the rational PPP-to-UJSSP reduction given entries `b` (all `≥ 2`), integer
square root `M = √(∏ b)`, and precision `B`. -/
def pppToUJSSPCore (b : List ℕ) (M B : ℕ) : UJSSPDecisionInstance :=
  ⟨b.map fun (x : ℕ) => ((1 : ℚ) / (x : ℚ), (M : ℚ) * ((x - 1 : ℕ) : ℚ), approxLn x B),
   (M : ℚ) - 1 - approxLn M B - (1 : ℚ) / ((2 ^ B : ℕ) : ℚ)⟩

/-- Polynomial-time many-one reduction from `ProductPartition` to `UJSSPDecision` (and
`DownwardRecursiveSSPDecision`). -/
def pppToUJSSP (a : List ℕ) : UJSSPDecisionInstance :=
  if a.all (fun x => decide (1 ≤ x)) then
    let b := a.filter (fun x => decide (2 ≤ x))
    if b.isEmpty then
      ⟨[], 0⟩
    else
      let W := b.prod
      let M := Nat.sqrt W
      if M * M = W then
        pppToUJSSPCore b M (2 * W.size + b.length + 4)
      else
        ⟨[], 1⟩
  else
    ⟨[], 1⟩

private theorem noUJSSP_notMem : (⟨[], 1⟩ : UJSSPDecisionInstance) ∉ UJSSPDecision := by
  rintro ⟨h, σ, _, hprof⟩
  have hnil : σ = [] := by
    cases σ with
    | nil => rfl
    | cons i _ => exact Fin.elim0 i
  subst hnil
  simp only [seqNetProfit_nil, Rat.cast_one] at hprof
  linarith

private theorem noUJSSP_notMem_drSSP :
    (⟨[], 1⟩ : UJSSPDecisionInstance) ∉ DownwardRecursiveSSPDecision := by
  rintro ⟨h, hlt, hz, S, hprof⟩
  rw [ujsspToSSP_netProfit_eq] at hprof
  have hS : S = ∅ := by ext i; exact Fin.elim0 i
  subst hS
  simp only [subsetNetProfit_empty, Rat.cast_one] at hprof
  linarith

private theorem yesUJSSP_mem : (⟨[], 0⟩ : UJSSPDecisionInstance) ∈ UJSSPDecision := by
  refine ⟨fun _ hx => by simp at hx, [], List.nodup_nil, ?_⟩
  simp [seqNetProfit_nil]

private theorem yesUJSSP_mem_drSSP :
    (⟨[], 0⟩ : UJSSPDecisionInstance) ∈ DownwardRecursiveSSPDecision := by
  refine ⟨fun _ hx => by simp at hx, fun j => Fin.elim0 j, ?_, ∅, ?_⟩
  · rw [UJSSPInstance.isZOrdered_iff]
    intro i; exact Fin.elim0 i
  · rw [ujsspToSSP_netProfit_eq, subsetNetProfit_empty]
    simp

/-- Filtering out `1`s from a positive integer list preserves product. -/
private theorem prod_filter_two_le {a : List ℕ} (ha : ∀ x ∈ a, 1 ≤ x) :
    (a.filter (fun x => decide (2 ≤ x))).prod = a.prod := by
  induction a with
  | nil => simp
  | cons x l ih =>
    have hx : 1 ≤ x := ha x List.mem_cons_self
    have hl : ∀ y ∈ l, 1 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    rw [List.filter_cons, List.prod_cons]
    by_cases h2 : 2 ≤ x
    · simp only [h2, decide_true, ↓reduceIte, List.prod_cons, ih hl]
    · have hx1 : x = 1 := by omega
      rw [hx1]
      simp only [show decide (2 ≤ 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        one_mul, ih hl]

/-- Filtering out `1`s from a positive integer list preserves membership in `ProductPartition`. -/
private theorem filter_two_le_mem_productPartition_iff {a : List ℕ} (ha : ∀ x ∈ a, 1 ≤ x) :
    a.filter (fun x => decide (2 ≤ x)) ∈ ProductPartition ↔ a ∈ ProductPartition := by
  set b := a.filter (fun x => decide (2 ≤ x))
  have hb1 : ∀ x ∈ b, 1 ≤ x := fun x hx => ha x (List.mem_filter.mp hx).1
  have hprod : b.prod = a.prod := prod_filter_two_le ha
  rw [mem_productPartition_iff_sublist, mem_productPartition_iff_sublist]
  constructor
  · rintro ⟨_, s, hs, hsq⟩
    exact ⟨ha, s, hs.trans (List.filter_sublist), hsq.trans hprod⟩
  · rintro ⟨_, s, hs, hsq⟩
    refine ⟨hb1, s.filter (fun x => decide (2 ≤ x)), hs.filter _, ?_⟩
    have hs1 : ∀ x ∈ s, 1 ≤ x := fun x hx => ha x (hs.subset hx)
    rw [prod_filter_two_le hs1, hprod]
    exact hsq

/-- Correctness of the core rational PPP-to-UJSSP instance when `b` has entries `≥ 2`,
`M * M = b.prod`, and `B = 2 * W.size + b.length + 4`. -/
private theorem pppToUJSSPCore_correct {b : List ℕ} (hb2 : ∀ x ∈ b, 2 ≤ x)
    (hne : b ≠ []) {M : ℕ} (hMsq : M * M = b.prod) :
    let B := 2 * b.prod.size + b.length + 4
    let inst := pppToUJSSPCore b M B
    ∃ (hvalid : ValidUJSSPJobs inst.jobs),
      (∀ j, (toUJSSPInstance inst.jobs hvalid).prob j < 1) ∧
      (toUJSSPInstance inst.jobs hvalid).IsZOrdered ∧
      ((∃ S : Finset (Fin inst.jobs.length),
          (inst.target : ℝ) ≤ subsetNetProfit (toUJSSPInstance inst.jobs hvalid) S) ↔
        b ∈ ProductPartition) ∧
      (∀ σ : List (Fin inst.jobs.length), σ.Nodup →
        seqNetProfit (toUJSSPInstance inst.jobs hvalid) σ =
          subsetNetProfit (toUJSSPInstance inst.jobs hvalid) σ.toFinset) := by
  intro B inst
  set W := b.prod with hW_def
  have hb1 : ∀ x ∈ b, 1 ≤ x := fun x hx => by have := hb2 x hx; omega
  have hW_ge2 : 2 ≤ W := by
    cases b with
    | nil => exact (hne rfl).elim
    | cons x l =>
      have hx2 : 2 ≤ x := hb2 x List.mem_cons_self
      have hl1 : 0 < l.prod := by
        rw [list_prod_eq_fin_prod]
        exact Finset.prod_pos fun (i : Fin l.length) _ =>
          Nat.lt_of_lt_of_le (by omega : 0 < 2)
            (hb2 l[i] (List.mem_cons_of_mem _ (List.getElem_mem _)))
      rw [hW_def, List.prod_cons]
      nlinarith
  have hM1 : 1 ≤ M := by nlinarith
  have hMW : M ≤ W := by nlinarith
  have hvalid : ValidUJSSPJobs inst.jobs := by
    intro j hj
    simp only [inst, pppToUJSSPCore, List.mem_map] at hj
    obtain ⟨x, hx, rfl⟩ := hj
    have hx2 : 2 ≤ x := hb2 x hx
    have hxQ : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast (by omega : 1 ≤ x)
    refine ⟨by positivity, ?_, by positivity, approxLn_nonneg x B⟩
    rw [div_le_one (by linarith : (0 : ℚ) < (x : ℚ))]
    exact hxQ
  set u := toUJSSPInstance inst.jobs hvalid
  have hlen : inst.jobs.length = b.length := by simp [inst, pppToUJSSPCore]
  let idx : Fin inst.jobs.length → Fin b.length := fun i => ⟨i.1, hlen ▸ i.2⟩
  have hidx_bij : Function.Bijective idx := by
    constructor
    · intro i j hij
      exact Fin.ext (congrArg (fun k : Fin b.length => k.val) hij)
    · intro j; exact ⟨⟨j.1, hlen.symm ▸ j.2⟩, rfl⟩
  have hget : ∀ i : Fin inst.jobs.length,
      inst.jobs[i] =
        ((1 : ℚ) / (b[idx i] : ℚ), (M : ℚ) * ((b[idx i] - 1 : ℕ) : ℚ), approxLn b[idx i] B) := by
    intro i
    change (b.map fun (x : ℕ) =>
      ((1 : ℚ) / (x : ℚ), (M : ℚ) * ((x - 1 : ℕ) : ℚ), approxLn x B))[i.1] = _
    rw [List.getElem_map]
    rfl
  have hbi2 : ∀ i : Fin inst.jobs.length, 2 ≤ b[idx i] := fun i => hb2 _ (List.getElem_mem _)
  have hlt1 : ∀ i : Fin inst.jobs.length, u.prob i < 1 := by
    intro i
    have h2 : (2 : ℝ) ≤ (b[idx i] : ℝ) := by exact_mod_cast hbi2 i
    have hu_p : u.prob i = 1 / (b[idx i] : ℝ) := by
      simp only [u, toUJSSPInstance, hget i, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [hu_p, div_lt_one (by linarith)]
    linarith
  have hratio : ∀ i : Fin inst.jobs.length, u.prob i * u.reward i = (M : ℝ) * (1 - u.prob i) := by
    intro i
    have hxi2 : 2 ≤ b[idx i] := hbi2 i
    have hxi_pos : (0 : ℝ) < (b[idx i] : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_p : u.prob i = 1 / (b[idx i] : ℝ) := by
      simp only [u, toUJSSPInstance, hget i, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    have hu_r : u.reward i = (M : ℝ) * ((b[idx i] : ℝ) - 1) := by
      simp only [u, toUJSSPInstance, hget i, Rat.cast_mul, Rat.cast_natCast]
      rw [Nat.cast_sub (by omega : 1 ≤ b[idx i]), Nat.cast_one]
    rw [hu_p, hu_r]
    field_simp [hxi_pos.ne']
  have hzord : u.IsZOrdered := by
    rw [UJSSPInstance.isZOrdered_iff]
    intro i j _
    rw [hratio i, hratio j]
    linarith
  have hseq_eq : ∀ σ : List (Fin inst.jobs.length), σ.Nodup →
      seqNetProfit u σ = subsetNetProfit u σ.toFinset := by
    intro σ hnd
    rw [seqNetProfit_eq, subsetNetProfit_eq,
      seqReward_eq_of_const_ratio u (M : ℝ) hratio σ hnd,
      subsetReward_eq_of_const_ratio u (M : ℝ) hratio σ.toFinset,
      subsetCost_eq_sum]
    have hsum : (σ.map u.cost).sum = ∑ j ∈ σ.toFinset, u.cost j := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sum_eq_multiset_sum,
        List.toFinset_val, List.Nodup.dedup hnd]
    rw [hsum]
  refine ⟨hvalid, hlt1, hzord, ?_, hseq_eq⟩
  set eps : ℝ := (1 : ℝ) / (2 : ℝ) ^ B
  have heps_pos : 0 < eps := by positivity
  have htarget_cast :
      (inst.target : ℝ) = (M : ℝ) - 1 - (approxLn M B : ℝ) - eps := by
    simp only [inst, pppToUJSSPCore, eps, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_div]
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hlnM_err := approxLn_error hM1 B
  have hprofit_bounds : ∀ S : Finset (Fin inst.jobs.length),
      let x : ℕ := ∏ i ∈ S, b[idx i]
      (M : ℝ) - (M : ℝ) / (x : ℝ) - Real.log (x : ℝ) ≤ subsetNetProfit u S ∧
        subsetNetProfit u S ≤
          (M : ℝ) - (M : ℝ) / (x : ℝ) - Real.log (x : ℝ) + (b.length : ℝ) * eps := by
    intro S x
    have hrew : subsetReward u S = (M : ℝ) - (M : ℝ) / (x : ℝ) := by
      rw [subsetReward_eq_of_const_ratio u (M : ℝ) hratio S]
      have hprod : ∏ i ∈ S, u.prob i = ((x : ℝ))⁻¹ := by
        have h1 : ∏ i ∈ S, u.prob i = ∏ i ∈ S, ((b[idx i] : ℝ))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [u, toUJSSPInstance, hget i, one_div, Rat.cast_inv, Rat.cast_natCast]
        rw [h1, Finset.prod_inv_distrib]
        congr 1
        dsimp only [x]
        rw [Nat.cast_prod]
      rw [hprod, mul_sub, mul_one, ← div_eq_mul_inv]
    have hlog_x : Real.log (x : ℝ) = ∑ i ∈ S, Real.log (b[idx i] : ℝ) := by
      dsimp only [x]
      rw [Nat.cast_prod, Real.log_prod fun i _ => by
        have := hbi2 i
        exact (Nat.cast_pos.mpr (by omega)).ne']
    have hcost_lo : ∑ i ∈ S, (u.cost i) ≤ Real.log (x : ℝ) := by
      rw [hlog_x]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : 1 ≤ b[idx i] := by have := hbi2 i; omega
      have herr := (approxLn_error hi1 B).1
      have hci : u.cost i = (approxLn b[idx i] B : ℝ) := by
        simp only [u, toUJSSPInstance, hget i]
      rw [hci]; linarith
    have hcost_hi : Real.log (x : ℝ) - (b.length : ℝ) * eps ≤ ∑ i ∈ S, (u.cost i) := by
      have hsum_err : ∑ i ∈ S, (Real.log (b[idx i] : ℝ) - u.cost i) ≤ ∑ _i ∈ S, eps := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi1 : 1 ≤ b[idx i] := by have := hbi2 i; omega
        have herr := (approxLn_error hi1 B).2
        have hci : u.cost i = (approxLn b[idx i] B : ℝ) := by
          simp only [u, toUJSSPInstance, hget i]
        rw [hci]; exact herr
      rw [Finset.sum_sub_distrib, ← hlog_x, Finset.sum_const, nsmul_eq_mul] at hsum_err
      have hcard : (S.card : ℝ) ≤ (b.length : ℝ) := by
        have h1 : S.card ≤ inst.jobs.length := by simpa using Finset.card_le_univ S
        have h2 : S.card ≤ b.length := by omega
        exact_mod_cast h2
      have hmul : (S.card : ℝ) * eps ≤ (b.length : ℝ) * eps :=
        mul_le_mul_of_nonneg_right hcard heps_pos.le
      linarith
    rw [subsetNetProfit_eq, hrew, subsetCost_eq_sum]
    constructor <;> linarith
  have hgap_dom : ((b.length : ℝ) + 1) * eps < (1 : ℝ) / (4 * (W : ℝ) ^ 2) := by
    have hW_lt : W < 2 ^ W.size := Nat.lt_size_self W
    have hlen_lt : b.length + 1 < 2 ^ (b.length + 1) := Nat.lt_two_pow_self
    have hnat : 4 * (b.length + 1) * (W * W) < 2 ^ B := by
      have hW2 : W * W < 2 ^ (2 * W.size) := by
        have : 2 ^ (2 * W.size) = 2 ^ W.size * 2 ^ W.size := by rw [two_mul, pow_add]
        rw [this]
        exact Nat.mul_lt_mul'' hW_lt hW_lt
      calc
        4 * (b.length + 1) * (W * W)
            < 4 * 2 ^ (b.length + 1) * 2 ^ (2 * W.size) := by
              have h1 : 4 * (b.length + 1) < 4 * 2 ^ (b.length + 1) := by omega
              exact Nat.mul_lt_mul'' h1 hW2
        _ = 2 ^ (2 * W.size + b.length + 3) := by
              rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
              congr 1; omega
        _ < 2 ^ B := Nat.pow_lt_pow_right (by norm_num) (by dsimp only [B]; rw [← hW_def]; omega)
    have hreal : 4 * ((b.length : ℝ) + 1) * (W : ℝ) ^ 2 < (2 : ℝ) ^ B := by
      have : ((4 * (b.length + 1) * (W * W) : ℕ) : ℝ) < ((2 ^ B : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at this
      linarith
    dsimp only [eps]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [mem_productPartition_iff_finset]
  constructor
  · rintro ⟨S, hS⟩
    have hpb := hprofit_bounds S
    dsimp only at hpb
    set x : ℕ := ∏ i ∈ S, b[idx i]
    have hx1 : 1 ≤ x := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => by have := hbi2 i; omega)
    let S' : Finset (Fin b.length) := S.map ⟨idx, hidx_bij.1⟩
    have hS'_prod : ∏ j ∈ S', b[j] = x := by
      dsimp only [S', x]
      rw [Finset.prod_map]
      rfl
    have hxW : x ≤ W := by
      rw [← hS'_prod, hW_def, list_prod_eq_fin_prod, ← Finset.prod_mul_prod_compl S']
      have hcpos : 1 ≤ ∏ j ∈ S'ᶜ, b[j] := Nat.succ_le_of_lt (Finset.prod_pos fun j _ =>
        Nat.lt_of_lt_of_le (by omega : 0 < 2) (hb2 _ (List.getElem_mem _)))
      exact Nat.le_mul_of_pos_right _ hcpos
    have hx_eq_M : x = M := by
      by_contra hne_xM
      have hgap := log_add_div_gap hM1 hMW hx1 hxW hne_xM
      rw [htarget_cast] at hS
      linarith [hpb.2, hlnM_err.2, hgap_dom]
    refine ⟨hb1, S', ?_⟩
    have hmul : (∏ j ∈ S', b[j]) * (∏ j ∈ S'ᶜ, b[j]) = W := by
      rw [Finset.prod_mul_prod_compl, ← list_prod_eq_fin_prod]
    rw [hS'_prod, hx_eq_M] at hmul
    rw [hS'_prod, hx_eq_M]
    exact Nat.eq_of_mul_eq_mul_left hM1 (hMsq.trans hmul.symm)
  · rintro ⟨_, S', hS'⟩
    let idxInv : Fin b.length → Fin inst.jobs.length := fun j => ⟨j.1, hlen.symm ▸ j.2⟩
    have hinv_inj : Function.Injective idxInv :=
      fun a b h => Fin.ext (congrArg (fun k : Fin inst.jobs.length => k.val) h)
    let S : Finset (Fin inst.jobs.length) := S'.map ⟨idxInv, hinv_inj⟩
    refine ⟨S, ?_⟩
    have hpb := hprofit_bounds S
    dsimp only at hpb
    have hprod_eq : (∏ i ∈ S, b[idx i]) = ∏ j ∈ S', b[j] := by
      dsimp only [S]
      rw [Finset.prod_map]
      rfl
    have hx_eq_M : (∏ j ∈ S', b[j]) = M := by
      have hmul : (∏ j ∈ S', b[j]) * (∏ j ∈ S', b[j]) = M * M := by
        rw [hMsq, hW_def, list_prod_eq_fin_prod, ← Finset.prod_mul_prod_compl S', hS']
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact (Nat.mul_lt_mul'' hlt hlt).ne hmul
      · exact (Nat.mul_lt_mul'' hgt hgt).ne' hmul
    rw [hprod_eq, hx_eq_M] at hpb
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    rw [div_self hMpos.ne'] at hpb
    rw [htarget_cast]
    linarith [hpb.1, hlnM_err.1, heps_pos]

/-- Correctness of `pppToUJSSP` for general `UJSSPDecision`. -/
theorem pppToUJSSP_mem_iff (a : List ℕ) :
    pppToUJSSP a ∈ UJSSPDecision ↔ a ∈ ProductPartition := by
  unfold pppToUJSSP
  by_cases ha : a.all (fun x => decide (1 ≤ x)) = true
  · have ha1 : ∀ x ∈ a, 1 ≤ x := fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp ha x hx)
    simp only [ha, ↓reduceIte]
    set b := a.filter (fun x => decide (2 ≤ x)) with hb_def
    have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    rw [← filter_two_le_mem_productPartition_iff ha1, ← hb_def]
    by_cases hempty : b.isEmpty = true
    · have hbnil : b = [] := List.isEmpty_iff.mp hempty
      simp only [hempty, ↓reduceIte]
      refine ⟨fun _ => ?_, fun _ => yesUJSSP_mem⟩
      rw [hbnil, mem_productPartition_iff_sublist]
      exact ⟨by simp, [], List.Sublist.slnil, by simp⟩
    · have hne : b ≠ [] := fun h => hempty (by simp [h])
      simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : Nat.sqrt b.prod * Nat.sqrt b.prod = b.prod
      · simp only [hsq, ↓reduceIte]
        obtain ⟨hvalid, _, _, hiff, hseq_eq⟩ := pppToUJSSPCore_correct hb2 hne hsq
        rw [← hiff]
        constructor
        · rintro ⟨hvalid', σ, hnd, hprof⟩
          have hsub : toUJSSPInstance (pppToUJSSPCore b (Nat.sqrt b.prod)
              (2 * b.prod.size + b.length + 4)).jobs hvalid' =
              toUJSSPInstance _ hvalid := rfl
          rw [hsub, hseq_eq σ hnd] at hprof
          exact ⟨σ.toFinset, hprof⟩
        · rintro ⟨S, hS⟩
          refine ⟨hvalid, subsetSeq S, subsetSeq_nodup S, ?_⟩
          rw [hseq_eq (subsetSeq S) (subsetSeq_nodup S), toFinset_subsetSeq]
          exact hS
      · simp only [hsq, ↓reduceIte]
        refine ⟨fun h => (noUJSSP_notMem h).elim, fun h => ?_⟩
        exfalso
        obtain ⟨_, s, _, hs_sq⟩ := mem_productPartition_iff_sublist.mp h
        have hsqrt : Nat.sqrt b.prod = s.prod := by
          rw [← hs_sq, Nat.sqrt_eq]
        rw [hsqrt] at hsq
        exact hsq hs_sq
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => (noUJSSP_notMem h).elim, fun h => ?_⟩
    exfalso
    rw [mem_productPartition_iff_sublist] at h
    apply ha
    rw [List.all_eq_true]
    intro x hx
    exact decide_eq_true (h.1 x hx)

/-- Correctness of `pppToUJSSP` for `DownwardRecursiveSSPDecision`. -/
theorem pppToUJSSP_mem_drSSP_iff (a : List ℕ) :
    pppToUJSSP a ∈ DownwardRecursiveSSPDecision ↔ a ∈ ProductPartition := by
  unfold pppToUJSSP
  by_cases ha : a.all (fun x => decide (1 ≤ x)) = true
  · have ha1 : ∀ x ∈ a, 1 ≤ x := fun x hx =>
      of_decide_eq_true (List.all_eq_true.mp ha x hx)
    simp only [ha, ↓reduceIte]
    set b := a.filter (fun x => decide (2 ≤ x)) with hb_def
    have hb2 : ∀ x ∈ b, 2 ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    rw [← filter_two_le_mem_productPartition_iff ha1, ← hb_def]
    by_cases hempty : b.isEmpty = true
    · have hbnil : b = [] := List.isEmpty_iff.mp hempty
      simp only [hempty, ↓reduceIte]
      refine ⟨fun _ => ?_, fun _ => yesUJSSP_mem_drSSP⟩
      rw [hbnil, mem_productPartition_iff_sublist]
      exact ⟨by simp, [], List.Sublist.slnil, by simp⟩
    · have hne : b ≠ [] := fun h => hempty (by simp [h])
      simp only [hempty, Bool.false_eq_true, ↓reduceIte]
      by_cases hsq : Nat.sqrt b.prod * Nat.sqrt b.prod = b.prod
      · simp only [hsq, ↓reduceIte]
        obtain ⟨hvalid, hlt1, hzord, hiff, _⟩ := pppToUJSSPCore_correct hb2 hne hsq
        rw [← hiff]
        constructor
        · rintro ⟨hvalid', hlt', hz', S, hS⟩
          rw [ujsspToSSP_netProfit_eq] at hS
          exact ⟨S, hS⟩
        · rintro ⟨S, hS⟩
          refine ⟨hvalid, hlt1, hzord, S, ?_⟩
          rwa [ujsspToSSP_netProfit_eq]
      · simp only [hsq, ↓reduceIte]
        refine ⟨fun h => (noUJSSP_notMem_drSSP h).elim, fun h => ?_⟩
        exfalso
        obtain ⟨_, s, _, hs_sq⟩ := mem_productPartition_iff_sublist.mp h
        have hsqrt : Nat.sqrt b.prod = s.prod := by
          rw [← hs_sq, Nat.sqrt_eq]
        rw [hsqrt] at hsq
        exact hsq hs_sq
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => (noUJSSP_notMem_drSSP h).elim, fun h => ?_⟩
    exfalso
    rw [mem_productPartition_iff_sublist] at h
    apply ha
    rw [List.all_eq_true]
    intro x hx
    exact decide_eq_true (h.1 x hx)

/-! ### Part 5: Polynomial-time computability of `pppToUJSSP` and NP-hardness -/

section PolyTimeHardness

attribute [local irreducible] encRat encIntBin encNat encUnary

private theorem computableInPolyTime_mkUJSSP {α : Type} {encIn : α ↪ List Bool}
    {jobs : α → List (ℚ × ℚ × ℚ)} {target : α → ℚ}
    (hjobs : ComputableInPolyTime jobs encIn (encList encJob))
    (htarget : ComputableInPolyTime target encIn encRat) :
    ComputableInPolyTime (fun x => UJSSPDecisionInstance.mk (jobs x) (target x))
      encIn encUJSSP :=
  (hjobs.prod htarget).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pppToUJSSPCore :
    ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => pppToUJSSPCore p.1 p.2.1 p.2.2)
      (encPair (encList encNat) (encPair encNat encUnary)) encUJSSP := by
  let encIn := encPair (encList encNat) (encPair encNat encUnary)
  have hb : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.1) encIn (encList encNat) :=
    fst _ _
  have hM : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.1) encIn encNat :=
    (snd _ _).fst'
  have hB : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => p.2.2) encIn encUnary :=
    (snd _ _).snd'
  have hjob : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        ((1 : ℚ) / (q.2 : ℚ), (q.1.1 : ℚ) * ((q.2 - 1 : ℕ) : ℚ), approxLn q.2 q.1.2))
      (encPair (encPair encNat encUnary) encNat) encJob := by
    let encJ := encPair (encPair encNat encUnary) encNat
    have hM' : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encJ encNat := (fst _ _).fst'
    have hB' : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encJ encUnary := (fst _ _).snd'
    have hx' : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encJ encNat := snd _ _
    have hpi : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => (1 : ℚ) / (q.2 : ℚ)) encJ encRat :=
      rat_div' (const 1) (rat_natCast.comp hx')
    have hrew : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (q.1.1 : ℚ) * ((q.2 - 1 : ℕ) : ℚ)) encJ encRat :=
      rat_mul' (rat_natCast.comp hM') (rat_natCast.comp (binary_sub' hx' (const 1)))
    have hcost : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => approxLn q.2 q.1.2) encJ encRat :=
      computableInPolyTime_approxLn.comp (hx'.prod hB')
    exact hpi.prod (hrew.prod hcost)
  have hjobs : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × ℕ) =>
        p.1.map fun (x : ℕ) =>
          ((1 : ℚ) / (x : ℚ), (p.2.1 : ℚ) * ((x - 1 : ℕ) : ℚ), approxLn x p.2.2))
      encIn (encList encJob) :=
    mapWith hjob (snd _ _) hb
  have hlnM : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => approxLn p.2.1 p.2.2)
      encIn encRat :=
    computableInPolyTime_approxLn.comp (hM.prod hB)
  have h2B : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) => ((2 ^ p.2.2 : ℕ) : ℚ))
      encIn encRat :=
    rat_natCast.comp (binary_two_pow.comp hB)
  have htarget : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × ℕ) =>
        (p.2.1 : ℚ) - 1 - approxLn p.2.1 p.2.2 - (1 : ℚ) / ((2 ^ p.2.2 : ℕ) : ℚ))
      encIn encRat :=
    rat_sub' (rat_sub' (rat_sub' (rat_natCast.comp hM) (const 1)) hlnM) (rat_div' (const 1) h2B)
  exact (computableInPolyTime_mkUJSSP hjobs htarget).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pppToUJSSP_filtered :
    ComputableInPolyTime
      (fun b : List ℕ =>
        if b.isEmpty then ⟨[], 0⟩
        else
          let W := b.prod
          let M := Nat.sqrt W
          if M * M = W then
            pppToUJSSPCore b M (2 * W.size + b.length + 4)
          else
            ⟨[], 1⟩)
      (encList encNat) encUJSSP := by
  have hempty : ComputableInPolyTime (List.isEmpty (α := ℕ)) (encList encNat) encBool :=
    listIsEmpty' encNat
  have hW : ComputableInPolyTime List.prod (encList encNat) encNat := binary_prod
  have hM : ComputableInPolyTime (fun b : List ℕ => Nat.sqrt b.prod) (encList encNat) encNat :=
    computableInPolyTime_natSqrt.comp hW
  have hsq : ComputableInPolyTime
      (fun b : List ℕ => decide (Nat.sqrt b.prod * Nat.sqrt b.prod = b.prod))
      (encList encNat) encBool :=
    decide_eq' (binary_mul' hM hM) hW
  have hB : ComputableInPolyTime (fun b : List ℕ => 2 * b.prod.size + b.length + 4)
      (encList encNat) encUnary :=
    unary_add'
      (unary_add' (unary_mul' (const 2) (binary_size.comp hW)) (length_list encNat))
      (const 4)
  have hcore : ComputableInPolyTime
      (fun b : List ℕ => pppToUJSSPCore b (Nat.sqrt b.prod) (2 * b.prod.size + b.length + 4))
      (encList encNat) encUJSSP :=
    (computableInPolyTime_pppToUJSSPCore.comp (id'.prod (hM.prod hB))).of_enc_eq fun _ => rfl
  have hinner : ComputableInPolyTime
      (fun b : List ℕ =>
        if Nat.sqrt b.prod * Nat.sqrt b.prod = b.prod then
          pppToUJSSPCore b (Nat.sqrt b.prod) (2 * b.prod.size + b.length + 4)
        else
          ⟨[], 1⟩)
      (encList encNat) encUJSSP :=
    (hsq.ite' hcore (const ⟨[], 1⟩)).of_enc_eq fun b => by simp only [decide_eq_true_eq]
  exact (hempty.ite' (const ⟨[], 0⟩) hinner).of_enc_eq fun b => by
    cases hb : b.isEmpty <;> simp

/-- The reduction `pppToUJSSP` is computable in polynomial time. -/
theorem computableInPolyTime_pppToUJSSP :
    ComputableInPolyTime pppToUJSSP (encList encNat) encUJSSP := by
  have hall : ComputableInPolyTime (fun a : List ℕ => a.all (fun x => decide (1 ≤ x)))
      (encList encNat) encBool :=
    allWithInput id' (binary_le' (const 1) (snd _ _))
  have hfilt : ComputableInPolyTime (fun a : List ℕ => a.filter (fun x => decide (2 ≤ x)))
      (encList encNat) (encList encNat) :=
    filterWithInput id' (binary_le' (const 2) (snd _ _))
  have hbranch := computableInPolyTime_pppToUJSSP_filtered.comp hfilt
  exact (hall.ite' hbranch (const ⟨[], 1⟩)).of_enc_eq fun a => by
    unfold pppToUJSSP
    cases ha : a.all (fun x => decide (1 ≤ x)) <;> simp

end PolyTimeHardness

/-- `ProductPartition` reduces in polynomial time to `UJSSPDecision`. -/
theorem polyTimeReducible_productPartition_ujssp :
    PolyTimeReducible (encList encNat) encUJSSP ProductPartition UJSSPDecision :=
  ⟨pppToUJSSP, computableInPolyTime_pppToUJSSP, fun a => (pppToUJSSP_mem_iff a).symm⟩

/-- **Theorem 3 (`thm:comp`)**: the Unreliable Job Selection and Sequencing Problem is **NP-hard**,
proved unconditionally under standard Lean axioms. -/
theorem ujssp_npHard : NPHard encUJSSP UJSSPDecision :=
  productPartition_npHard.trans polyTimeReducible_productPartition_ujssp

/-- `ProductPartition` reduces in polynomial time to `DownwardRecursiveSSPDecision`. -/
theorem polyTimeReducible_productPartition_downwardRecursiveSSP :
    PolyTimeReducible (encList encNat) encUJSSP ProductPartition DownwardRecursiveSSPDecision :=
  ⟨pppToUJSSP, computableInPolyTime_pppToUJSSP, fun a => (pppToUJSSP_mem_drSSP_iff a).symm⟩

/-- **Downward-recursive SSP is NP-hard** (Section 3.3, line 276). -/
theorem downwardRecursiveSSP_npHard : NPHard encUJSSP DownwardRecursiveSSPDecision :=
  productPartition_npHard.trans polyTimeReducible_productPartition_downwardRecursiveSSP

end Papers.arxiv_2511_17105
