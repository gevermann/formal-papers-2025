module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SharpTwoSAT
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2510_12952.CLUM
import CslibFrontier.Computability.Complexity.Classes.Ladner
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of Pricing in CLUM and General CUMMs (Section 2)

This module formalizes Section 2 (`sec:cpmm_complexity`, `main.tex:348-516`) of Papireddygari,
Wang, Waggoner, and Pennock, *"Efficiency of Constant Log Utility Market Makers"*
(`arXiv:2510.12952`):

* Boolean combinatorial betting market over a CNF formula `φ : CNF ℕ` (`main.tex:357-370`).
* **Lemma `lemma:notallC`** (`main.tex:439-441`): `C'(q) - k * q < C₀` whenever at least one
  outcome falsifies `φ` (in particular, for every nonempty list of distinct-variable 2-clauses).
* **Proposition `prop:solutions`** (`main.tex:402-404`, `423-437`): with `q = C₀ * (2^n - 1)` and
  any satisfying assignment `ω` of `φ`, `φ.modelCount = ⌊1 / p_ω⌋`.
* **Algorithm 1 (`alg:reduction`, `main.tex:381-392`) & `#P`-hardness**: polynomial-time counting
  Turing reduction from `Cslib.Complexity.SharpTwoSAT` (and `SharpSAT`) to the CLUM indicator
  price oracle, establishing `CountingTuringHard` (`#P`-hardness) via
  `Cslib.Complexity.SharpTwoSAT_countingTuringComplete` and `Cslib.Complexity.TwoSAT`.
* **Section 2.3 General Complexity Result** (`main.tex:456-515`): the same counting identity and
  `#P`-hardness for any additively separable symmetric CUMM satisfying conditions (1)–(4) (plus
  the Inada boundary condition for global cost existence), instantiated on CLUM (`φ = log`) and
  CRRA utility (`φ(x) = -x⁻¹`).
-/

public section

namespace Papers.arxiv_2510_12952

open Cslib.Complexity Cslib.Logic.PL Finset Filter Topology Turing.MultiTapeTM

section BooleanMarket

/-- A 2-clause security on two distinct Boolean variables (`main.tex:367`). -/
def IsTwoClauseDistinct (c : Clause ℕ) : Prop :=
  ∃ l₁ l₂ : Literal ℕ, c = [l₁, l₂] ∧ l₁.1 ≠ l₂.1

/-- Share vector `q_τ = q * |{i : τ ⊨ c_i}|` after purchasing `q` shares of each clause security
in `φ` (`main.tex:369`, `407`, `413`). -/
def cnfShareVec (φ : CNF ℕ) (q : ℝ) (τ : φ.vars.toFinset → Bool) : ℝ :=
  (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) * q

/-- Every distinct-variable 2-clause has a falsifying assignment on its occurring variables. -/
theorem exists_unsat_of_twoClauseDistinct {φ : CNF ℕ} (hne : φ ≠ [])
    (h2 : ∀ c ∈ φ, IsTwoClauseDistinct c) :
    ∃ τ : φ.vars.toFinset → Bool, φ.eval (φ.extendAssignment τ) = false := by
  classical
  cases φ with
  | nil => exact absurd rfl hne
  | cons c cs =>
    obtain ⟨l₁, l₂, rfl, hne12⟩ := h2 c (List.mem_cons_self ..)
    let σ : ℕ → Bool := fun v ↦ if v = l₁.1 then !l₁.2 else if v = l₂.1 then !l₂.2 else false
    refine ⟨fun v ↦ σ v.1, ?_⟩
    rw [CNF.eval_extendAssignment_restrict]
    have hc_false : Clause.eval σ [l₁, l₂] = false := by
      cases h1 : l₁.2 <;> cases h2 : l₂.2 <;>
        simp [Clause.eval, Literal.eval, σ, hne12.symm, h1, h2]
    simp [CNF.eval, hc_false]

/-- For `0 ≤ q`, no outcome receives more than `φ.length * q` shares. -/
theorem cnfShareVec_le (φ : CNF ℕ) {q : ℝ} (hq : 0 ≤ q) (τ : φ.vars.toFinset → Bool) :
    cnfShareVec φ q τ ≤ (φ.length : ℝ) * q := by
  unfold cnfShareVec
  have hle : (φ.countP fun c ↦ c.eval (φ.extendAssignment τ) : ℝ) ≤ (φ.length : ℝ) :=
    Nat.cast_le.mpr (List.countP_le_length)
  exact mul_le_mul_of_nonneg_right hle hq

/-- A satisfying assignment `τ` of `φ` satisfies every clause and therefore holds `φ.length * q`
shares (`main.tex:412-413`). -/
theorem cnfShareVec_eq_of_sat {φ : CNF ℕ} (q : ℝ) {τ : φ.vars.toFinset → Bool}
    (hsat : φ.eval (φ.extendAssignment τ) = true) :
    cnfShareVec φ q τ = (φ.length : ℝ) * q := by
  unfold cnfShareVec
  have hall : ∀ c ∈ φ, c.eval (φ.extendAssignment τ) = true := by
    simpa [CNF.eval, List.all_eq_true] using hsat
  rw [List.countP_eq_length.mpr hall]

/-- A falsifying assignment `τ` of `φ` fails at least one clause, so for `0 ≤ q` its share count
is at most `(φ.length - 1) * q` (`main.tex:437`). -/
theorem cnfShareVec_le_pred_of_unsat {φ : CNF ℕ} {q : ℝ} (hq : 0 ≤ q)
    {τ : φ.vars.toFinset → Bool} (hunsat : φ.eval (φ.extendAssignment τ) = false) :
    cnfShareVec φ q τ ≤ ((φ.length : ℝ) - 1) * q := by
  unfold cnfShareVec
  have hex : ∃ c ∈ φ, c.eval (φ.extendAssignment τ) = false := by
    have hnot : ¬ (∀ c ∈ φ, c.eval (φ.extendAssignment τ) = true) := by
      intro hall
      have ht : φ.eval (φ.extendAssignment τ) = true := by
        simpa [CNF.eval, List.all_eq_true] using hall
      exact Bool.false_ne_true (hunsat.symm.trans ht)
    push Not at hnot
    obtain ⟨c, hc, hne⟩ := hnot
    exact ⟨c, hc, Bool.eq_false_iff.mpr hne⟩
  have hlt : φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) < φ.length := by
    by_contra hge
    push Not at hge
    have heq := le_antisymm List.countP_le_length hge
    obtain ⟨c, hc, hcf⟩ := hex
    have := List.countP_eq_length.mp heq c hc
    exact Bool.false_ne_true (hcf.symm.trans this)
  have hleNat : φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) + 1 ≤ φ.length := hlt
  have hleR : (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) ≤ (φ.length : ℝ) - 1 := by
    have : (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) + 1 ≤ (φ.length : ℝ) := by
      exact_mod_cast hleNat
    linarith
  exact mul_le_mul_of_nonneg_right hleR hq

/-- **Lemma `lemma:notallC`** (`main.tex:439-441`):
If `0 < C₀`, `0 < q`, and at least one outcome falsifies `φ`, then `C'(q) - k * q < C₀`. -/
theorem clumCost_sub_mul_lt {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (φ : CNF ℕ)
    (hunsat : ∃ τ : φ.vars.toFinset → Bool, φ.eval (φ.extendAssignment τ) = false) :
    clumCost C₀ (cnfShareVec φ q) - (φ.length : ℝ) * q < C₀ := by
  by_contra hge
  push Not at hge
  set C := clumCost C₀ (cnfShareVec φ q)
  have hC_ge : ∀ τ, C₀ ≤ C - cnfShareVec φ q τ := fun τ ↦ by
    have := cnfShareVec_le φ (le_of_lt hq) τ
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hunsat
  have hC_gt : C₀ < C - cnfShareVec φ q τ₀ := by
    have := cnfShareVec_le_pred_of_unsat (le_of_lt hq) hτ₀
    linarith
  have hN : (0 : ℝ) < Fintype.card (φ.vars.toFinset → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : ∑ _τ : φ.vars.toFinset → Bool, Real.log C₀ <
      ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ) := by
    refine Finset.sum_lt_sum (fun τ _ ↦ Real.log_le_log hC₀ (hC_ge τ))
      ⟨τ₀, Finset.mem_univ τ₀, Real.log_lt_log hC₀ hC_gt⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
  have hU := clumUtility_clumCost hC₀ (cnfShareVec φ q)
  rw [clumUtility_eq] at hU
  have hsum_eq : ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ) =
      (Fintype.card (φ.vars.toFinset → Bool) : ℝ) * Real.log C₀ := by
    have hN_ne : (Fintype.card (φ.vars.toFinset → Bool) : ℝ) ≠ 0 := ne_of_gt hN
    calc ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ)
        = (Fintype.card (φ.vars.toFinset → Bool) : ℝ) *
            ((Fintype.card (φ.vars.toFinset → Bool) : ℝ)⁻¹ *
              ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ)) := by
          rw [mul_inv_cancel_left₀ hN_ne]
      _ = (Fintype.card (φ.vars.toFinset → Bool) : ℝ) * Real.log C₀ := by
          rw [hU]
  linarith

/-- **Lemma `lemma:notallC`** specialized to a nonempty list of distinct-variable 2-clauses
(`main.tex:367`, `439-441`). -/
theorem clumCost_sub_mul_lt_of_twoClauseDistinct {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q)
    {φ : CNF ℕ} (hne : φ ≠ []) (h2 : ∀ c ∈ φ, IsTwoClauseDistinct c) :
    clumCost C₀ (cnfShareVec φ q) - (φ.length : ℝ) * q < C₀ :=
  clumCost_sub_mul_lt hC₀ hq φ (exists_unsat_of_twoClauseDistinct hne h2)

/-- **Proposition `prop:solutions`** (`main.tex:402-404`, `423-437`):
Setting `q = C₀ * (2 ^ φ.numVars - 1)`, for any satisfying assignment `ω` of `φ`, the number of
satisfying assignments `φ.modelCount` equals `⌊1 / p_ω⌋`. -/
theorem modelCount_eq_floor_inv_clumPrice {C₀ : ℝ} (hC₀ : 0 < C₀) (φ : CNF ℕ)
    {ω : φ.vars.toFinset → Bool} (hω : φ.eval (φ.extendAssignment ω) = true) :
    φ.modelCount =
      Nat.floor (clumPrice C₀ (cnfShareVec φ (C₀ * ((2 : ℝ) ^ φ.numVars - 1))) ω)⁻¹ := by
  classical
  set n : ℕ := φ.numVars
  set q : ℝ := C₀ * ((2 : ℝ) ^ n - 1)
  have h2n_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hq_nonneg : 0 ≤ q := mul_nonneg (le_of_lt hC₀) (sub_nonneg.mpr h2n_ge_one)
  set C : ℝ := clumCost C₀ (cnfShareVec φ q)
  set M : Finset (φ.vars.toFinset → Bool) :=
    Finset.univ.filter fun τ ↦ φ.eval (φ.extendAssignment τ) = true
  have hM_card : M.card = φ.modelCount := rfl
  have hcard_univ : Fintype.card (φ.vars.toFinset → Bool) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, n, CNF.numVars]
  have hqω : cnfShareVec φ q ω = (φ.length : ℝ) * q := cnfShareVec_eq_of_sat q hω
  have hinv : (clumPrice C₀ (cnfShareVec φ q) ω)⁻¹ =
      (M.card : ℝ) + ∑ τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ) := by
    rw [inv_clumPrice_eq C₀ (cnfShareVec φ q) ω]
    have hsplit := (Finset.sum_add_sum_compl M
      (fun τ ↦ (C - cnfShareVec φ q ω) / (C - cnfShareVec φ q τ))).symm
    rw [hsplit]
    congr 1
    · calc ∑ τ ∈ M, (C - cnfShareVec φ q ω) / (C - cnfShareVec φ q τ)
          = ∑ _τ ∈ M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            have hτ_sat : φ.eval (φ.extendAssignment τ) = true := (Finset.mem_filter.mp hτ).2
            rw [hqω, cnfShareVec_eq_of_sat q hτ_sat,
              div_self (ne_of_gt (by rw [← hqω]; exact clumCost_sub_pos hC₀ _ ω))]
        _ = (M.card : ℝ) := by simp
    · refine Finset.sum_congr rfl fun τ _ ↦ by rw [hqω]
  set rem : ℝ := ∑ τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ)
  have hrem_nonneg : 0 ≤ rem := by
    refine Finset.sum_nonneg fun τ _ ↦ div_nonneg ?_ ?_
    · rw [← hqω]; exact le_of_lt (clumCost_sub_pos hC₀ _ ω)
    · exact le_of_lt (clumCost_sub_pos hC₀ _ τ)
  have hrem_lt_one : rem < 1 := by
    by_cases hMc : Mᶜ = ∅
    · simp [rem, hMc]
    · obtain ⟨τ₀, hτ₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hMc
      have hτ₀_unsat : φ.eval (φ.extendAssignment τ₀) = false := by
        have hnot : τ₀ ∉ M := Finset.mem_compl.mp hτ₀_mem
        have hne : φ.eval (φ.extendAssignment τ₀) ≠ true := by
          simpa [M, Finset.mem_filter] using hnot
        exact Bool.eq_false_iff.mpr hne
      have hn_pos : 0 < n := by
        by_contra hn0
        push Not at hn0
        have hcard1 : Fintype.card (φ.vars.toFinset → Bool) = 1 := by
          rw [hcard_univ, Nat.le_zero.mp hn0]; simp
        have : Subsingleton (φ.vars.toFinset → Bool) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        have heq : τ₀ = ω := Subsingleton.elim τ₀ ω
        rw [heq] at hτ₀_unsat
        exact Bool.false_ne_true (hτ₀_unsat.symm.trans hω)
      have h2n_gt_one : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn_pos)
      have hq_pos : 0 < q := mul_pos hC₀ (sub_pos.mpr h2n_gt_one)
      have hdiff_pos : 0 < C - (φ.length : ℝ) * q := by
        rw [← hqω]; exact clumCost_sub_pos hC₀ _ ω
      have hdiff_lt_C₀ : C - (φ.length : ℝ) * q < C₀ :=
        clumCost_sub_mul_lt hC₀ hq_pos φ ⟨τ₀, hτ₀_unsat⟩
      have hterm_le : ∀ τ ∈ Mᶜ,
          (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ) ≤
            (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) := by
        intro τ hτ
        have hτ_unsat : φ.eval (φ.extendAssignment τ) = false := by
          have hnot : τ ∉ M := Finset.mem_compl.mp hτ
          exact Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using hnot)
        have hqτ := cnfShareVec_le_pred_of_unsat (le_of_lt hq_pos) hτ_unsat
        have hdenom_ge : C - (φ.length : ℝ) * q + q ≤ C - cnfShareVec φ q τ := by linarith
        exact div_le_div_of_nonneg_left (le_of_lt hdiff_pos) (by linarith) hdenom_ge
      have hcard_le : (Mᶜ.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have hle : Mᶜ.card ≤ Fintype.card (φ.vars.toFinset → Bool) := Finset.card_le_univ _
        rw [hcard_univ] at hle
        exact_mod_cast hle
      have hfrac_lt : (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) <
          ((2 : ℝ) ^ n)⁻¹ := by
        have hdenom_pos : 0 < C - (φ.length : ℝ) * q + q := by linarith
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_lt_iff₀ hdenom_pos, inv_mul_eq_div, lt_div_iff₀ h2n_pos]
        have hq_def : q = C₀ * ((2 : ℝ) ^ n - 1) := rfl
        nlinarith
      have hMc_pos : (0 : ℝ) < Mᶜ.card :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hMc).card_pos
      calc rem ≤ ∑ _τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) :=
            Finset.sum_le_sum hterm_le
        _ = (Mᶜ.card : ℝ) * ((C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Mᶜ.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := mul_lt_mul_of_pos_left hfrac_lt hMc_pos
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hinv, ← hM_card]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith, by linarith⟩

end BooleanMarket

section CLUMHardness

/-- Encodable query type for the CLUM indicator-price counting oracle: a CNF formula `φ` together
with a bitstring encoding an outcome assignment on `φ.distinctVars`. -/
abbrev CLUMIndicatorQuery := CNF ℕ × List Bool

/-- Standard binary encoding of CLUM indicator-price queries. -/
@[expose] def encCLUMIndicatorQuery : CLUMIndicatorQuery ↪ List Bool :=
  encPair encCNF (encList encBool)

/-- Reconstruct an assignment on `φ.vars.toFinset` from a bitstring indexed by `φ.distinctVars`. -/
def assignFromBits (φ : CNF ℕ) (bits : List Bool) (v : φ.vars.toFinset) : Bool :=
  bits.getD (φ.distinctVars.idxOf v.1) false

/-- When `bits = φ.distinctVars.map σ`, `assignFromBits φ bits` recovers `σ` on `φ.vars.toFinset`.
-/
theorem assignFromBits_map (φ : CNF ℕ) (σ : ℕ → Bool) (v : φ.vars.toFinset) :
    assignFromBits φ (φ.distinctVars.map σ) v = σ v.1 := by
  unfold assignFromBits
  have hv : v.1 ∈ φ.distinctVars := CNF.mem_distinctVars.mpr (List.mem_toFinset.mp v.2)
  have hlt : φ.distinctVars.idxOf v.1 < φ.distinctVars.length := List.idxOf_lt_length_of_mem hv
  have hlen : (φ.distinctVars.map σ).length = φ.distinctVars.length := List.length_map ..
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_map, List.getElem_idxOf]

/-- The CLUM indicator-price reciprocal-floor oracle: given `(φ, bits)`, sets `C₀ = 1` and
`q = 2 ^ φ.numVars - 1`, computes the instantaneous CLUM indicator price `p_ω` of outcome
`ω = assignFromBits φ bits`, and returns `⌊1 / p_ω⌋` (`main.tex:389-390`). -/
noncomputable def clumIndicatorInvPriceFloor (query : CLUMIndicatorQuery) : ℕ :=
  let φ := query.1
  let ω := assignFromBits φ query.2
  Nat.floor (clumPrice 1 (cnfShareVec φ ((2 : ℝ) ^ φ.numVars - 1)) ω)⁻¹

/-- Query constructed by Algorithm 1 (`alg:reduction`, `main.tex:385-390`) on a satisfiable 2-CNF:
`(φ, φ.distinctVars.map (TwoSAT.assignment φ))`. -/
def reductionQuery (φ : CNF ℕ) : CLUMIndicatorQuery :=
  (φ, φ.distinctVars.map (TwoSAT.assignment φ))

/-- Correctness of the CLUM oracle on `reductionQuery φ` for any `φ ∈ TwoSAT`. -/
theorem clumIndicatorInvPriceFloor_reductionQuery {φ : CNF ℕ} (hφ : φ ∈ TwoSAT) :
    clumIndicatorInvPriceFloor (reductionQuery φ) = φ.modelCount := by
  unfold clumIndicatorInvPriceFloor reductionQuery
  have hsat : φ.eval (TwoSAT.assignment φ) = true := TwoSAT.eval_assignment_of_mem hφ
  have hω : φ.eval (φ.extendAssignment
      (assignFromBits φ (φ.distinctVars.map (TwoSAT.assignment φ)))) = true := by
    have heq : assignFromBits φ (φ.distinctVars.map (TwoSAT.assignment φ)) =
        fun v : φ.vars.toFinset ↦ TwoSAT.assignment φ v.1 :=
      funext (assignFromBits_map φ (TwoSAT.assignment φ))
    rw [heq, CNF.eval_extendAssignment_restrict, hsat]
  simpa using (modelCount_eq_floor_inv_clumPrice (C₀ := 1) one_pos φ hω).symm

private theorem computableInPolyTime_reductionQuery :
    ComputableInPolyTime reductionQuery encCNF encCLUMIndicatorQuery := by
  have hd : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have ha := TwoSAT.computableInPolyTime_assignment
  have hmap : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.map (TwoSAT.assignment φ))
      encCNF (encList encBool) :=
    ComputableInPolyTime.mapWithInput hd ha
  exact ComputableInPolyTime.id'.prod hmap

@[local fun_prop]
private theorem computableInPolyTime_zVar' {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun a ↦ zVar (f a) (g a)) enc encNat := by
  unfold zVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_uVar' {α : Type} {enc : α ↪ List Bool} {f g h : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) :
    ComputableInPolyTime (fun a ↦ uVar (f a) (g a) (h a)) enc encNat := by
  unfold uVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_clauseWeightTwoSAT' :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ clauseWeightTwoSAT p.1 p.2)
      (encPair encCNF encUnary) encCNF := by
  have hd : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hgadget : ComputableInPolyTime (fun p : ℕ × (Clause ℕ × ℕ) ↦ clauseWeightGadget p.1 p.2)
      (encPair encUnary (encPair (encClause encNat) encUnary)) encCNF := by
    polytime [clauseWeightGadget]
  polytime [clauseWeightTwoSAT, clauseWeightVarTauts]

private theorem computableInPolyTime_clauseWeightCombine' :
    ComputableInPolyTime clauseWeightCombine (encPair encCNF (encList encNat)) encNat := by
  polytime [clauseWeightCombine]

private theorem size_modelCount_le (φ : CNF ℕ) :
    φ.modelCount.size ≤ φ.vars.length + 1 := by
  have h1 : φ.modelCount ≤ 2 ^ φ.numVars := CNF.modelCount_le_two_pow_numVars φ
  have h2 : φ.numVars ≤ φ.vars.length := CNF.numVars_le_length_vars φ
  have h3 : φ.modelCount < 2 ^ (φ.vars.length + 1) := by
    calc φ.modelCount ≤ 2 ^ φ.numVars := h1
      _ ≤ 2 ^ φ.vars.length := Nat.pow_le_pow_right (by norm_num) h2
      _ < 2 ^ (φ.vars.length + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  exact Nat.size_le.mpr h3

/-- **Algorithm 1 (`alg:reduction`, `main.tex:381-392`)**:
`#2-SAT` reduces in polynomial time via a counting Turing reduction (using at most one oracle
query) to the CLUM indicator-price oracle `clumIndicatorInvPriceFloor`. -/
theorem countingTuringReducible_SharpTwoSAT_clum :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpTwoSAT
      clumIndicatorInvPriceFloor := by
  let queries (φ : CNF ℕ) : List CLUMIndicatorQuery :=
    if TwoSAT.solve φ then [reductionQuery φ] else []
  let bound (φ : CNF ℕ) : ℕ := φ.vars.length + 1
  let combine (p : CNF ℕ × List ℕ) : ℕ := p.2.headD 0
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    have hsolve := TwoSAT.computableInPolyTime_solve
    have hred := computableInPolyTime_reductionQuery
    have hnil : ComputableInPolyTime (fun _ : CNF ℕ ↦ ([] : List CLUMIndicatorQuery))
        encCNF (encList encCLUMIndicatorQuery) := ComputableInPolyTime.const []
    have hsingle : ComputableInPolyTime (fun φ : CNF ℕ ↦ [reductionQuery φ])
        encCNF (encList encCLUMIndicatorQuery) := by
      have hpair : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ (reductionQuery φ, ([] : List CLUMIndicatorQuery)))
          encCNF (encPair encCLUMIndicatorQuery (encList encCLUMIndicatorQuery)) :=
        hred.prod hnil
      simpa only [Function.comp_def] using
        (ComputableInPolyTime.cons encCLUMIndicatorQuery).comp hpair
    exact ComputableInPolyTime.ite' hsolve hsingle hnil
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hv := SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    exact ComputableInPolyTime.unary_add.comp (hv.prod (ComputableInPolyTime.const 1))
  have hcombine : ComputableInPolyTime combine (encPair encCNF (encList encNat)) encNat :=
    (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
      (ComputableInPolyTime.snd _ _)
  refine PolyTimeOracleProgram.of_batchNatBits queries bound combine hqueries hbound hcombine ?_ ?_
  · intro φ q hq
    by_cases hs : TwoSAT.solve φ = true
    · simp only [queries, hs, ↓reduceIte, List.mem_singleton] at hq
      subst hq
      have hmem : φ ∈ TwoSAT := (TwoSAT.solve_eq_true_iff_mem φ).mp hs
      rw [clumIndicatorInvPriceFloor_reductionQuery hmem]
      exact size_modelCount_le φ
    · simp [queries, hs] at hq
  · intro φ
    by_cases hs : TwoSAT.solve φ = true
    · have hmem : φ ∈ TwoSAT := (TwoSAT.solve_eq_true_iff_mem φ).mp hs
      have hlen : φ.all (fun c ↦ decide (c.length ≤ 2)) = true := by
        rw [List.all_eq_true]
        intro c hc
        exact decide_eq_true (hmem.1 c hc)
      simp only [queries, hs, ↓reduceIte, List.map_cons, List.map_nil, combine, List.headD_cons,
        clumIndicatorInvPriceFloor_reductionQuery hmem, SharpTwoSAT, hlen]
    · have hnot : φ ∉ TwoSAT := fun h ↦ hs ((TwoSAT.solve_eq_true_iff_mem φ).mpr h)
      simp only [queries, hs, Bool.false_eq_true, ↓reduceIte, List.map_nil, combine, List.headD_nil]
      rw [SharpTwoSAT]
      by_cases hall : φ.all (fun c ↦ decide (c.length ≤ 2)) = true
      · simp only [hall, ↓reduceIte]
        have hw : ∀ c ∈ φ, c.length ≤ 2 := fun c hc ↦
          of_decide_eq_true (List.all_eq_true.mp hall c hc)
        have hunsat : ¬ φ.Satisfiable := fun hsat ↦ hnot ((mem_TwoSAT).mpr ⟨hw, hsat⟩)
        have hzero : φ.modelCount = 0 := by
          by_contra hne
          exact hunsat (CNF.modelCount_pos_iff.mp (Nat.pos_of_ne_zero hne))
        exact hzero.symm
      · simp [hall]

/-- Every `clauseWeightTwoSAT φ r` is satisfiable (in fact belongs to `TwoSAT`). -/
private theorem clauseWeightTwoSAT_mem_TwoSAT (φ : CNF ℕ) (r : ℕ) :
    clauseWeightTwoSAT φ r ∈ TwoSAT := by
  rw [mem_TwoSAT]
  refine ⟨fun c hc ↦ length_clause_clauseWeightTwoSAT_le φ r hc, ?_⟩
  rw [← CNF.modelCount_pos_iff, modelCount_clauseWeightTwoSAT]
  exact Finset.sum_pos (fun _ _ ↦ pow_pos (Nat.succ_pos r) _) Finset.univ_nonempty

/-- `#SAT` reduces in polynomial time via a counting Turing reduction to the CLUM indicator-price
oracle `clumIndicatorInvPriceFloor`. -/
theorem countingTuringReducible_SharpSAT_clum :
    CountingTuringReducible encCNF encCLUMIndicatorQuery SharpSAT
      clumIndicatorInvPriceFloor := by
  let queries (φ : CNF ℕ) : List CLUMIndicatorQuery :=
    (List.range (φ.length + 1)).map fun r ↦ reductionQuery (clauseWeightTwoSAT φ r)
  let bound (φ : CNF ℕ) : ℕ :=
    φ.vars.length + φ.length * (φ.length + 1) + 1
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    have hstep : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ ↦ reductionQuery (clauseWeightTwoSAT p.1 p.2))
        (encPair encCNF encUnary) encCLUMIndicatorQuery :=
      computableInPolyTime_reductionQuery.comp computableInPolyTime_clauseWeightTwoSAT'
    exact ComputableInPolyTime.mapWithInput (by
      have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
      fun_prop) hstep
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hv := SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
    fun_prop
  refine PolyTimeOracleProgram.of_batchNatBits queries bound clauseWeightCombine
    hqueries hbound computableInPolyTime_clauseWeightCombine' ?_ ?_
  · intro φ q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hr
    rw [clumIndicatorInvPriceFloor_reductionQuery (clauseWeightTwoSAT_mem_TwoSAT φ r),
      ← SharpTwoSAT_clauseWeightTwoSAT φ r]
    exact size_SharpTwoSAT_clauseWeightTwoSAT_le (by omega)
  · intro φ
    have hmap : (queries φ).map clumIndicatorInvPriceFloor =
        (List.range (φ.length + 1)).map fun r ↦ SharpTwoSAT (clauseWeightTwoSAT φ r) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply,
        clumIndicatorInvPriceFloor_reductionQuery (clauseWeightTwoSAT_mem_TwoSAT φ r),
        SharpTwoSAT_clauseWeightTwoSAT]
    rw [hmap]
    exact clauseWeightCombine_spec φ

/-- **Section 2 Main Complexity Theorem** (`main.tex:354`, `395-397`):
Computing indicator prices in a combinatorial CLUM market is `#P`-hard under polynomial-time
counting Turing reductions. -/
theorem clumIndicatorInvPriceFloor_countingTuringHard :
    CountingTuringHard encCLUMIndicatorQuery clumIndicatorInvPriceFloor :=
  CookLevin.SharpSAT_sharpPHard.trans_countingTuring countingTuringReducible_SharpSAT_clum

end CLUMHardness

section GeneralCUMM

/-- Multiplicativity of `(φ')⁻¹` on `(0, ∞)` implies `φ'(a / b) = φ'(a) / φ'(b)` for `a, b > 0`
(`main.tex:461`, `502`). -/
theorem cumm_deriv_div {φ' invφ' : ℝ → ℝ}
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    φ' (a / b) = φ' a / φ' b := by
  have hfa : 0 < φ' a := hφ'_pos a ha
  have hfb : 0 < φ' b := hφ'_pos b hb
  have hdiv_pos : 0 < φ' a / φ' b := div_pos hfa hfb
  have hprod : invφ' (φ' a / φ' b) * invφ' (φ' b) = invφ' (φ' a) := by
    rw [← hmul _ _ hdiv_pos hfb, div_mul_cancel₀ _ (ne_of_gt hfb)]
  rw [hleft a ha, hleft b hb] at hprod
  have hinv_eq : invφ' (φ' a / φ' b) = a / b := by
    rw [eq_div_iff (ne_of_gt hb)]
    exact hprod
  rw [← hinv_eq, hright _ hdiv_pos]

/-- Under conditions (2)–(3) of Section 2.3 (`main.tex:460-461`), `invφ' 1 = 1` and
`1 < invφ' ((2 : ℝ) ^ n)⁻¹` holds automatically for every `n ≥ 1`. -/
theorem cumm_one_lt_inv_deriv_inv_two_pow {φ' invφ' : ℝ → ℝ}
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {n : ℕ} (hn : 0 < n) :
    1 < invφ' ((2 : ℝ) ^ n)⁻¹ := by
  have h1_eq : invφ' 1 = 1 := by
    have h1 := hmul 1 1 one_pos one_pos
    rw [one_mul] at h1
    have hpos := hinv_pos 1 one_pos
    nlinarith
  have hinv_lt : ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn))
  have hpos : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have := hright _ hpos
    rw [heq, ← h1_eq, hright 1 one_pos] at this
    linarith
  · have := hφ'_anti (hinv_pos _ hpos) one_pos hlt
    rw [hright _ hpos, ← h1_eq, hright 1 one_pos] at this
    linarith

/-- Analogue of Lemma `lemma:notallC` for a general strictly increasing symmetric CUMM
(`main.tex:509`): `C - k * q < C₀` whenever `0 < q` and `φ` has a falsifying assignment. -/
theorem cummCost_sub_mul_lt {φ : ℝ → ℝ} (hmono : StrictMonoOn φ (Set.Ioi 0))
    {C₀ q C : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (φf : CNF ℕ)
    (hC_gt : ∀ τ, cnfShareVec φf q τ < C)
    (hinv : cummUtility φ (cnfShareVec φf q) C = φ C₀)
    (hunsat : ∃ τ : φf.vars.toFinset → Bool, φf.eval (φf.extendAssignment τ) = false) :
    C - (φf.length : ℝ) * q < C₀ := by
  by_contra hge
  push Not at hge
  have hC_ge : ∀ τ, C₀ ≤ C - cnfShareVec φf q τ := fun τ ↦ by
    have := cnfShareVec_le φf (le_of_lt hq) τ
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hunsat
  have hC_strict : C₀ < C - cnfShareVec φf q τ₀ := by
    have := cnfShareVec_le_pred_of_unsat (le_of_lt hq) hτ₀
    linarith
  have hN : (0 : ℝ) < Fintype.card (φf.vars.toFinset → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : ∑ _τ : φf.vars.toFinset → Bool, φ C₀ <
      ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ) := by
    refine Finset.sum_lt_sum
      (fun τ _ ↦ hmono.monotoneOn hC₀ (sub_pos.mpr (hC_gt τ)) (hC_ge τ))
      ⟨τ₀, Finset.mem_univ τ₀, hmono hC₀ (sub_pos.mpr (hC_gt τ₀)) hC_strict⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
  rw [cummUtility_eq] at hinv
  have hN_ne : (Fintype.card (φf.vars.toFinset → Bool) : ℝ) ≠ 0 := ne_of_gt hN
  have hsum_eq : ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ) =
      (Fintype.card (φf.vars.toFinset → Bool) : ℝ) * φ C₀ := by
    calc ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ)
        = (Fintype.card (φf.vars.toFinset → Bool) : ℝ) *
            ((Fintype.card (φf.vars.toFinset → Bool) : ℝ)⁻¹ *
              ∑ τ : φf.vars.toFinset → Bool, φ (C - cnfShareVec φf q τ)) := by
          rw [mul_inv_cancel_left₀ hN_ne]
      _ = (Fintype.card (φf.vars.toFinset → Bool) : ℝ) * φ C₀ := by rw [hinv]
  linarith

/-- **Section 2.3 General Complexity Proposition (Counting Identity)** (`main.tex:456-515`):
For any additively separable symmetric CUMM whose utility `φ` and strictly decreasing positive
marginal utility `φ'` satisfy conditions (1)–(4), setting
`q = C₀ * (invφ' (1 / 2^n) - 1)`, for any cost `C > max_τ q_τ` satisfying the CUMM invariant and
any satisfying assignment `ω` of `φf`, the number of solutions `φf.modelCount` equals `⌊1 / p_ω⌋`.
-/
theorem modelCount_eq_floor_inv_cummPrice {φ φ' invφ' : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y)
    {C₀ C : ℝ} (hC₀ : 0 < C₀) (φf : CNF ℕ)
    (hcond4 : 0 < φf.numVars → 1 < invφ' ((2 : ℝ) ^ φf.numVars)⁻¹)
    (hC_gt : ∀ τ, cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1)) τ < C)
    (hinv_eq : cummUtility φ (cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1))) C = φ C₀)
    {ω : φf.vars.toFinset → Bool} (hω : φf.eval (φf.extendAssignment ω) = true) :
    φf.modelCount = Nat.floor
      (cummPrice φ' (cnfShareVec φf (C₀ * (invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1))) C ω)⁻¹ := by
  classical
  set n : ℕ := φf.numVars
  set q : ℝ := C₀ * (invφ' ((2 : ℝ) ^ n)⁻¹ - 1)
  set M : Finset (φf.vars.toFinset → Bool) :=
    Finset.univ.filter fun τ ↦ φf.eval (φf.extendAssignment τ) = true
  have hM_card : M.card = φf.modelCount := rfl
  have hcard_univ : Fintype.card (φf.vars.toFinset → Bool) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, n, CNF.numVars]
  have hqω : cnfShareVec φf q ω = (φf.length : ℝ) * q := cnfShareVec_eq_of_sat q hω
  have hdiffω_pos : 0 < C - (φf.length : ℝ) * q := by rw [← hqω]; exact sub_pos.mpr (hC_gt ω)
  have hφ'ω_pos : 0 < φ' (C - (φf.length : ℝ) * q) := hφ'_pos _ hdiffω_pos
  have hinv : (cummPrice φ' (cnfShareVec φf q) C ω)⁻¹ =
      (M.card : ℝ) +
        ∑ τ ∈ Mᶜ, φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q) := by
    rw [inv_cummPrice_eq]
    have hsplit := (Finset.sum_add_sum_compl M
      (fun τ ↦ φ' (C - cnfShareVec φf q τ) / φ' (C - cnfShareVec φf q ω))).symm
    rw [hsplit]
    congr 1
    · calc ∑ τ ∈ M, φ' (C - cnfShareVec φf q τ) / φ' (C - cnfShareVec φf q ω)
          = ∑ _τ ∈ M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            have hτ_sat : φf.eval (φf.extendAssignment τ) = true := (Finset.mem_filter.mp hτ).2
            rw [hqω, cnfShareVec_eq_of_sat q hτ_sat, div_self (ne_of_gt hφ'ω_pos)]
        _ = (M.card : ℝ) := by simp
    · refine Finset.sum_congr rfl fun τ _ ↦ by rw [hqω]
  set rem : ℝ := ∑ τ ∈ Mᶜ, φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q)
  have hrem_nonneg : 0 ≤ rem := Finset.sum_nonneg fun τ _ ↦
    div_nonneg (le_of_lt (hφ'_pos _ (sub_pos.mpr (hC_gt τ)))) (le_of_lt hφ'ω_pos)
  have hrem_lt_one : rem < 1 := by
    by_cases hMc : Mᶜ = ∅
    · simp [rem, hMc]
    · obtain ⟨τ₀, hτ₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hMc
      have hτ₀_unsat : φf.eval (φf.extendAssignment τ₀) = false :=
        Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using Finset.mem_compl.mp hτ₀_mem)
      have hn_pos : 0 < n := by
        by_contra hn0
        push Not at hn0
        have hcard1 : Fintype.card (φf.vars.toFinset → Bool) = 1 := by
          rw [hcard_univ, Nat.le_zero.mp hn0]; simp
        have : Subsingleton (φf.vars.toFinset → Bool) :=
          Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
        have heq : τ₀ = ω := Subsingleton.elim τ₀ ω
        rw [heq] at hτ₀_unsat
        exact Bool.false_ne_true (hτ₀_unsat.symm.trans hω)
      have hgt1 : 1 < invφ' ((2 : ℝ) ^ n)⁻¹ := hcond4 hn_pos
      have hq_pos : 0 < q := mul_pos hC₀ (sub_pos.mpr hgt1)
      have hdiff_lt_C₀ : C - (φf.length : ℝ) * q < C₀ :=
        cummCost_sub_mul_lt hmono hC₀ hq_pos φf hC_gt hinv_eq ⟨τ₀, hτ₀_unsat⟩
      have hterm_le : ∀ τ ∈ Mᶜ,
          φ' (C - cnfShareVec φf q τ) / φ' (C - (φf.length : ℝ) * q) ≤
            φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) := by
        intro τ hτ
        have hτ_unsat : φf.eval (φf.extendAssignment τ) = false :=
          Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using Finset.mem_compl.mp hτ)
        have hqτ := cnfShareVec_le_pred_of_unsat (le_of_lt hq_pos) hτ_unsat
        have hle_arg : C - ((φf.length : ℝ) - 1) * q ≤ C - cnfShareVec φf q τ := by linarith
        have hpos_arg : 0 < C - ((φf.length : ℝ) - 1) * q := by linarith
        exact div_le_div_of_nonneg_right
          (hφ'_anti.antitoneOn hpos_arg (sub_pos.mpr (hC_gt τ)) hle_arg)
          (le_of_lt hφ'ω_pos)
      have harg_pos : 0 < C - ((φf.length : ℝ) - 1) * q := by linarith
      have hratio_gt : invφ' ((2 : ℝ) ^ n)⁻¹ <
          (C - ((φf.length : ℝ) - 1) * q) / (C - (φf.length : ℝ) * q) := by
        rw [lt_div_iff₀ hdiffω_pos]
        have hq_def : q = C₀ * (invφ' ((2 : ℝ) ^ n)⁻¹ - 1) := rfl
        nlinarith
      have hfrac_lt : φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) <
          ((2 : ℝ) ^ n)⁻¹ := by
        rw [← cumm_deriv_div hφ'_pos hleft hright hmul harg_pos hdiffω_pos]
        have h2n_inv_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
        calc φ' ((C - ((φf.length : ℝ) - 1) * q) / (C - (φf.length : ℝ) * q))
            < φ' (invφ' ((2 : ℝ) ^ n)⁻¹) :=
              hφ'_anti (hinv_pos _ h2n_inv_pos) (div_pos harg_pos hdiffω_pos) hratio_gt
          _ = ((2 : ℝ) ^ n)⁻¹ := hright _ h2n_inv_pos
      have hcard_le : (Mᶜ.card : ℝ) ≤ (2 : ℝ) ^ n := by
        have hle : Mᶜ.card ≤ Fintype.card (φf.vars.toFinset → Bool) := Finset.card_le_univ _
        rw [hcard_univ] at hle
        exact_mod_cast hle
      have hMc_pos : (0 : ℝ) < Mᶜ.card :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hMc).card_pos
      calc rem ≤ ∑ _τ ∈ Mᶜ,
              φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q) :=
            Finset.sum_le_sum hterm_le
        _ = (Mᶜ.card : ℝ) *
              (φ' (C - ((φf.length : ℝ) - 1) * q) / φ' (C - (φf.length : ℝ) * q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Mᶜ.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := mul_lt_mul_of_pos_left hfrac_lt hMc_pos
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
  rw [hinv, ← hM_card]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  exact ⟨by linarith, by linarith⟩

/-- The general CUMM indicator-price reciprocal-floor oracle (using `C₀ = 1` and the unique CUMM
cost guaranteed by the Inada boundary condition). -/
noncomputable def cummIndicatorInvPriceFloor (φ φ' invφ' : ℝ → ℝ)
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hcont : ContinuousOn φ (Set.Ioi 0))
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (query : CLUMIndicatorQuery) : ℕ :=
  let φf := query.1
  let q := invφ' ((2 : ℝ) ^ φf.numVars)⁻¹ - 1
  let C := (existsUnique_cummCost hmono hcont hinada one_pos (cnfShareVec φf q)).choose
  let ω := assignFromBits φf query.2
  Nat.floor (cummPrice φ' (cnfShareVec φf q) C ω)⁻¹

/-- **Section 2.3 General Complexity Proposition (`#P`-hardness)** (`main.tex:456-515`):
For every additively separable symmetric CUMM whose utility `φ` satisfies conditions (1)–(4)
and the Inada boundary condition `Tendsto φ (𝓝[>] 0) atBot`, computing indicator prices is
`#P`-hard under polynomial-time counting Turing reductions. -/
theorem cummIndicatorInvPriceFloor_countingTuringHard {φ φ' invφ' : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hcont : ContinuousOn φ (Set.Ioi 0))
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    (hφ'_pos : ∀ x, 0 < x → 0 < φ' x)
    (hφ'_anti : StrictAntiOn φ' (Set.Ioi 0))
    (hinv_pos : ∀ y, 0 < y → 0 < invφ' y)
    (hleft : ∀ x, 0 < x → invφ' (φ' x) = x)
    (hright : ∀ y, 0 < y → φ' (invφ' y) = y)
    (hmul : ∀ x y, 0 < x → 0 < y → invφ' (x * y) = invφ' x * invφ' y) :
    CountingTuringHard encCLUMIndicatorQuery
      (cummIndicatorInvPriceFloor φ φ' invφ' hmono hcont hinada) := by
  have horacle : ∀ {ψ : CNF ℕ}, ψ ∈ TwoSAT →
      cummIndicatorInvPriceFloor φ φ' invφ' hmono hcont hinada (reductionQuery ψ) =
        ψ.modelCount := by
    intro ψ hψ
    unfold cummIndicatorInvPriceFloor reductionQuery
    set q := invφ' ((2 : ℝ) ^ ψ.numVars)⁻¹ - 1
    set hex := existsUnique_cummCost hmono hcont hinada one_pos (cnfShareVec ψ q)
    have hC_gt : ∀ τ, cnfShareVec ψ (1 * q) τ < hex.choose := by
      simpa [one_mul] using fun τ ↦ (le_maxShares _ τ).trans_lt hex.choose_spec.1.1
    have hC_eq : cummUtility φ (cnfShareVec ψ (1 * q)) hex.choose = φ 1 := by
      simpa [one_mul] using hex.choose_spec.1.2
    have hsat : ψ.eval (TwoSAT.assignment ψ) = true := TwoSAT.eval_assignment_of_mem hψ
    have hω : ψ.eval (ψ.extendAssignment
        (assignFromBits ψ (ψ.distinctVars.map (TwoSAT.assignment ψ)))) = true := by
      have heq : assignFromBits ψ (ψ.distinctVars.map (TwoSAT.assignment ψ)) =
          fun v : ψ.vars.toFinset ↦ TwoSAT.assignment ψ v.1 :=
        funext (assignFromBits_map ψ (TwoSAT.assignment ψ))
      rw [heq, CNF.eval_extendAssignment_restrict, hsat]
    have hmc := modelCount_eq_floor_inv_cummPrice hmono hφ'_pos hφ'_anti hinv_pos hleft hright hmul
      one_pos ψ (fun hn ↦ cumm_one_lt_inv_deriv_inv_two_pow hφ'_anti hinv_pos hright hmul hn)
      hC_gt hC_eq hω
    simpa [one_mul, q] using hmc.symm
  refine CookLevin.SharpSAT_sharpPHard.trans_countingTuring ?_
  let queries (φf : CNF ℕ) : List CLUMIndicatorQuery :=
    (List.range (φf.length + 1)).map fun r ↦ reductionQuery (clauseWeightTwoSAT φf r)
  let bound (φf : CNF ℕ) : ℕ :=
    φf.vars.length + φf.length * (φf.length + 1) + 1
  have hqueries : ComputableInPolyTime queries encCNF (encList encCLUMIndicatorQuery) := by
    exact ComputableInPolyTime.mapWithInput (by
      have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
      fun_prop) (computableInPolyTime_reductionQuery.comp computableInPolyTime_clauseWeightTwoSAT')
  have hbound : ComputableInPolyTime bound encCNF encUnary := by
    have hv := SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
    have hm := SAT.computableInPolyTime_length ComputableInPolyTime.id'
    fun_prop
  refine PolyTimeOracleProgram.of_batchNatBits queries bound clauseWeightCombine
    hqueries hbound computableInPolyTime_clauseWeightCombine' ?_ ?_
  · intro φf q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hr
    rw [horacle (clauseWeightTwoSAT_mem_TwoSAT φf r), ← SharpTwoSAT_clauseWeightTwoSAT φf r]
    exact size_SharpTwoSAT_clauseWeightTwoSAT_le (by omega)
  · intro φf
    have hmap : (queries φf).map (cummIndicatorInvPriceFloor φ φ' invφ' hmono hcont hinada) =
        (List.range (φf.length + 1)).map fun r ↦ SharpTwoSAT (clauseWeightTwoSAT φf r) := by
      rw [List.map_map]
      refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, horacle (clauseWeightTwoSAT_mem_TwoSAT φf r),
        SharpTwoSAT_clauseWeightTwoSAT]
    rw [hmap]
    exact clauseWeightCombine_spec φf

/-- Joint non-vacuity witness for Section 2.3: both CLUM (`φ(x) = log x`) and the isoelastic CRRA
utility `φ(x) = -x⁻¹` satisfy every hypothesis of `cummIndicatorInvPriceFloor_countingTuringHard`.
-/
theorem cumm_general_hypotheses_inhabited :
    (StrictMonoOn Real.log (Set.Ioi 0) ∧
      ContinuousOn Real.log (Set.Ioi 0) ∧
      Tendsto Real.log (𝓝[>] 0) atBot ∧
      (∀ x : ℝ, 0 < x → 0 < x⁻¹) ∧
      StrictAntiOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → (x⁻¹)⁻¹ = x) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → (x * y)⁻¹ = x⁻¹ * y⁻¹)) ∧
    (StrictMonoOn (fun x : ℝ ↦ -x⁻¹) (Set.Ioi 0) ∧
      ContinuousOn (fun x : ℝ ↦ -x⁻¹) (Set.Ioi 0) ∧
      Tendsto (fun x : ℝ ↦ -x⁻¹) (𝓝[>] 0) atBot ∧
      (∀ x : ℝ, 0 < x → 0 < (x ^ 2)⁻¹) ∧
      StrictAntiOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Set.Ioi 0) ∧
      (∀ y : ℝ, 0 < y → 0 < (Real.sqrt y)⁻¹) ∧
      (∀ x : ℝ, 0 < x → (Real.sqrt (x ^ 2)⁻¹)⁻¹ = x) ∧
      (∀ y : ℝ, 0 < y → ((Real.sqrt y)⁻¹ ^ 2)⁻¹ = y) ∧
      (∀ x y : ℝ, 0 < x → 0 < y →
        (Real.sqrt (x * y))⁻¹ = (Real.sqrt x)⁻¹ * (Real.sqrt y)⁻¹)) := by
  refine ⟨⟨Real.strictMonoOn_log, Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx,
      Real.tendsto_log_nhdsGT_zero, fun _ hx ↦ inv_pos.mpr hx,
      fun _ hx _ _ hxy ↦ inv_strictAnti₀ hx hxy, fun _ _ ↦ inv_inv _, fun _ _ _ _ ↦ mul_inv _ _⟩,
    ?_, ?_, ?_, fun _ hx ↦ by positivity, ?_, fun _ hy ↦ by positivity, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact neg_lt_neg (inv_strictAnti₀ hx hxy)
  · exact (continuousOn_inv₀.mono fun x hx ↦ ne_of_gt hx).neg
  · exact Filter.tendsto_neg_atBot_iff.mpr tendsto_inv_nhdsGT_zero
  · intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    exact inv_strictAnti₀ (pow_pos hx' 2) (sq_lt_sq' (by linarith) hxy)
  · intro x hx
    rw [Real.sqrt_inv, inv_inv, Real.sqrt_sq (le_of_lt hx)]
  · intro y hy
    rw [inv_pow, inv_inv, Real.sq_sqrt (le_of_lt hy)]
  · intro x y hx _
    rw [Real.sqrt_mul (le_of_lt hx), mul_inv]

end GeneralCUMM

end Papers.arxiv_2510_12952
