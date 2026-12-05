module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.Theorem3
public import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Complexity.Classes.QMA.NP

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT Exact Padding, Universal Classical-to-Quantum Writers, and Universal Quantum Simulation

This module provides the circuit-level infrastructure needed for Theorems 4 and 5:
1. Exact-length SAT padding (`padCNFTo`), preserving satisfiability and hitting an exact target
   encoding length depending only on the input length.
2. Reversible multi-bit classical writers (`polyMultiBitWriterCodes`), compiling any polynomial-time
   multi-bit function onto fresh ancilla qubits while preserving input wires.
3. `SAT ∈ BQP encCNF → NP encBits ⊆ BQP encBits` via Cook–Levin and exact padding.
4. Read-only suffix decomposition (`measureProb_append_readOnly`) and an exact universal quantum
   circuit simulator (`simCodes`) over `{H, NOT, CNOT, Toffoli}` using `CSWAP + H + CSWAP`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM GateCode Finset

/-! ### Section 1: Exact-Length SAT Padding -/

/-- The tautological two-literal clause `[(0, true), (0, false)]`. -/
@[expose] def tautClause : Clause ℕ := [(0, true), (0, false)]

/-- A tautological clause of length `2 + m`. -/
@[expose] def tautClauseExt (m : ℕ) : Clause ℕ := tautClause ++ List.replicate m (0, false)

theorem tautClause_eval (σ : ℕ → Bool) : Clause.eval σ tautClause = true := by
  simp [tautClause]

theorem tautClauseExt_eval (σ : ℕ → Bool) (m : ℕ) :
    Clause.eval σ (tautClauseExt m) = true := by
  rw [Clause.eval_eq_true_iff]
  exact ⟨(0, σ 0), by cases h : σ 0 <;> simp [tautClauseExt, tautClause], by simp⟩

private theorem length_encLit_zero (b : Bool) :
    (encPair encNat encBool (0, b)).length = 2 := by
  cases b <;> decide

private theorem length_encCNF_tautClause (φ : CNF ℕ) :
    (encCNF (tautClause :: φ)).length = (encCNF φ).length + 21 := by
  have h1 : (encList (encPair encNat encBool) tautClause).length = 10 := by decide
  rw [encCNF, length_encList, List.map_cons, List.sum_cons, h1, ← length_encList]
  change 2 * 10 + 1 + (encCNF φ).length = (encCNF φ).length + 21
  omega

private theorem length_encCNF_tautClauseExt (m : ℕ) (φ : CNF ℕ) :
    (encCNF (tautClauseExt m :: φ)).length = (encCNF φ).length + 21 + 10 * m := by
  have h1 : (encList (encPair encNat encBool) (tautClauseExt m)).length = 10 + 5 * m := by
    rw [tautClauseExt, length_encList, List.map_append, List.sum_append,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    have ht : (List.map (fun a => 2 * (encPair encNat encBool a).length + 1) tautClause).sum =
        10 := by decide
    rw [ht, length_encLit_zero]
    ring
  rw [encCNF, length_encList, List.map_cons, List.sum_cons, h1, ← length_encList]
  change (2 * (10 + 5 * m) + 1) + (encCNF φ).length = (encCNF φ).length + 21 + 10 * m
  omega

private theorem length_encCNF_replicate_tautClause (k : ℕ) (φ : CNF ℕ) :
    (encCNF (List.replicate k tautClause ++ φ)).length = (encCNF φ).length + 21 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, length_encCNF_tautClause, ih]
    ring

/-- Pad `φ` with tautological clauses so its encoding length is `target` whenever
`(encCNF φ).length + 231 ≤ target`. -/
@[expose] def padCNFTo (φ : CNF ℕ) (target : ℕ) : CNF ℕ :=
  if _h : (encCNF φ).length + 231 ≤ target then
    let gap := target - 21 - (encCNF φ).length
    let k := gap % 10
    let m := (gap - 21 * k) / 10
    List.replicate k tautClause ++ (tautClauseExt m :: φ)
  else φ

theorem mem_SAT_padCNFTo_iff (φ : CNF ℕ) (target : ℕ) :
    padCNFTo φ target ∈ SAT ↔ φ ∈ SAT := by
  unfold padCNFTo
  split_ifs with h
  · constructor <;> rintro ⟨σ, hσ⟩
    · refine ⟨σ, ?_⟩
      simp only [CNF.eval_append, Bool.and_eq_true, CNF.eval_cons,
        tautClauseExt_eval, Bool.true_and] at hσ
      exact hσ.2
    · refine ⟨σ, ?_⟩
      simp only [CNF.eval_append, CNF.eval_cons, tautClauseExt_eval, hσ, Bool.and_true]
      clear hσ h
      induction ((target - 21 - (encCNF φ).length) % 10) with
      | zero => rfl
      | succ k ih => simpa [List.replicate_succ, CNF.eval_cons, tautClause_eval] using ih
  · rfl

theorem length_encCNF_padCNFTo {φ : CNF ℕ} {target : ℕ}
    (h : (encCNF φ).length + 231 ≤ target) :
    (encCNF (padCNFTo φ target)).length = target := by
  unfold padCNFTo
  rw [dite_eq_left h, length_encCNF_replicate_tautClause, length_encCNF_tautClauseExt]
  set gap := target - 21 - (encCNF φ).length
  set k := gap % 10
  set m := (gap - 21 * k) / 10
  have hk10 : k < 10 := Nat.mod_lt _ (by omega)
  have hgap210 : 210 ≤ gap := by omega
  have hdiv : (gap - 21 * k) % 10 = 0 := by
    have h1 : 21 * k = 20 * k + k := by ring
    have hmod : gap = 10 * (gap / 10) + k := (Nat.div_add_mod gap 10).symm
    omega
  have hm10 : 10 * m = gap - 21 * k := by
    dsimp only [m]
    omega
  omega

@[fun_prop]
theorem computableInPolyTime_padCNFTo {α : Type} {enc : α ↪ List Bool}
    {φ : α → CNF ℕ} {target : α → ℕ}
    (hφ : ComputableInPolyTime φ enc encCNF)
    (ht : ComputableInPolyTime target enc encUnary) :
    ComputableInPolyTime (fun a => padCNFTo (φ a) (target a)) enc encCNF := by
  let g : α → ℕ := fun a => target a - 21 - (encCNF (φ a)).length
  have hlen : ComputableInPolyTime (fun a => (encCNF (φ a)).length) enc encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.encoding_comp hφ)
  have hg : ComputableInPolyTime g enc encUnary :=
    (ht.unary_sub' (.const 21)).unary_sub' hlen
  have hk : ComputableInPolyTime (fun a => g a % 10) enc encUnary :=
    hg.unary_mod' (.const 10)
  have hm : ComputableInPolyTime (fun a => (g a - 21 * (g a % 10)) / 10) enc encUnary :=
    (hg.unary_sub' ((ComputableInPolyTime.const 21).unary_mul' hk)).unary_div' (.const 10)
  have hcond : ComputableInPolyTime
      (fun a => decide ((encCNF (φ a)).length + 231 ≤ target a)) enc encBool := by
    have hbeq := ComputableInPolyTime.unary_beq
      ((hlen.unary_add' (.const 231)).unary_sub' ht) (.const 0)
    have heq : (fun a => ((encCNF (φ a)).length + 231 - target a == 0)) =
        (fun a => decide ((encCNF (φ a)).length + 231 ≤ target a)) := by
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [Nat.sub_eq_zero_iff_le]
    rwa [← heq]
  have hthen : ComputableInPolyTime (fun a =>
      List.replicate (g a % 10) tautClause ++
        (tautClauseExt ((g a - 21 * (g a % 10)) / 10) :: φ a)) enc encCNF := by
    have htc : ComputableInPolyTime (fun _ : α => tautClause) enc
        (encList (encPair encNat encBool)) := ComputableInPolyTime.const _
    have hrep : ComputableInPolyTime (fun a => List.replicate (g a % 10) tautClause) enc encCNF :=
      (ComputableInPolyTime.replicate hk htc).of_enc_eq fun _ => rfl
    have hlit0 : ComputableInPolyTime (fun _ : α => ((0 : ℕ), false)) enc
        (encPair encNat encBool) := ComputableInPolyTime.const _
    have hrep0 : ComputableInPolyTime
        (fun a => List.replicate ((g a - 21 * (g a % 10)) / 10) ((0 : ℕ), false)) enc
        (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.replicate hm hlit0
    have hext : ComputableInPolyTime (fun a => tautClauseExt ((g a - 21 * (g a % 10)) / 10))
        enc (encList (encPair encNat encBool)) := by
      unfold tautClauseExt
      exact htc.listAppend' hrep0
    have hcons : ComputableInPolyTime
        (fun a => tautClauseExt ((g a - 21 * (g a % 10)) / 10) :: φ a) enc encCNF :=
      (hext.cons' (hφ.of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl
    exact (hrep.listAppend' hcons).of_enc_eq fun _ => rfl
  have hfn : (fun a => padCNFTo (φ a) (target a)) = fun a =>
      if decide ((encCNF (φ a)).length + 231 ≤ target a) = true then
        List.replicate (g a % 10) tautClause ++
          (tautClauseExt ((g a - 21 * (g a % 10)) / 10) :: φ a)
      else φ a := by
    funext a
    simp only [padCNFTo, g, decide_eq_true_eq]
    split_ifs <;> rfl
  rw [hfn]
  exact ComputableInPolyTime.ite' hcond hthen hφ

/-- Unary selector bitstring of length `max m j` with `j` leading `true`s. -/
@[expose] def bitSelector (m j : ℕ) : List Bool :=
  List.replicate j true ++ List.replicate (m - j) false

theorem length_bitSelector {m j : ℕ} (hj : j ≤ m) : (bitSelector m j).length = m := by
  simp [bitSelector]
  omega

theorem count_true_bitSelector (m j : ℕ) : (bitSelector m j).count true = j := by
  simp [bitSelector, List.count_append, List.count_replicate]

/-! ### Section 2: General Read-Only Suffix Decomposition -/

/-- A placed gate `(b, t, cs)` whose target `t` satisfies `k ≤ t` never alters any qubit `< k`. -/
theorem PlacedGate.matrix_eq_zero_of_target_ge {N k : ℕ} {g : GateCode} {pg : PlacedGate N}
    (hwf : g.WellFormed N) (hpg : toPlacedGate? N g = some pg) (hk : k ≤ g.target)
    {y x : Fin N → Bool} {j : Fin N} (hj : j.1 < k) (hdiff : y j ≠ x j) :
    (pg.matrix : Matrix _ _ ℂ) y x = 0 := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨pg', hpg', hket⟩ := exists_toPlacedGate?_eval_ket rfl hwf
    obtain rfl : pg = pg' := Option.some.inj (hpg.symm.trans hpg')
    have h0 : (pg.matrix : Matrix _ _ ℂ) y x = (pg.eval (ket x)).ofLp y :=
      (PlacedGate.eval_ket_apply pg x y).symm
    rw [h0, hket, ket_apply]
    have hsame : classicalStep (false, t, cs) x j = x j := by
      have hne : j.1 ≠ t := by dsimp [GateCode.target] at hk; omega
      rw [← readBit_fin (classicalStep (false, t, cs) x) j, readBit_classicalStep, readBit_fin]
      simp [hne]
    rw [ite_eq_right]
    intro heq
    exact hdiff (by rw [heq, hsame])
  · obtain ⟨_, rfl⟩ := hwf
    refine PlacedGate.matrix_eq_zero_of_ne pg (fun i heq => ?_) hdiff
    have hmem := GateCode.wires_mem_of_toPlacedGate? hpg i
    rw [heq] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    dsimp [GateCode.target] at hk
    omega

/-- Any well-formed circuit `C` whose gate targets are all `≥ k` never modifies qubits `< k`. -/
theorem Circuit.matrix_ofCodes_eq_zero_of_lt {N k : ℕ} {gs : List GateCode}
    (hwf : ∀ g ∈ gs, g.WellFormed N) (hk : ∀ g ∈ gs, k ≤ g.target)
    {y x : Fin N → Bool} {j : Fin N} (hj : j.1 < k) (hdiff : y j ≠ x j) :
    (Circuit.matrix (Circuit.ofCodes N gs) : Matrix _ _ ℂ) y x = 0 := by
  induction gs generalizing y x with
  | nil =>
    rw [Circuit.ofCodes_nil, Circuit.matrix_nil, Submonoid.coe_one,
      Matrix.one_apply_ne fun heq => hdiff (congrFun heq j)]
  | cons g gs ih =>
    have hwf_g := hwf g List.mem_cons_self
    have hk_g := hk g List.mem_cons_self
    obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf_g)
    rw [Circuit.ofCodes, List.filterMap_cons, hpg, Circuit.matrix_cons, Submonoid.coe_mul,
      Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : y j = z j
    · rw [PlacedGate.matrix_eq_zero_of_target_ge hwf_g hpg hk_g hj (hz ▸ hdiff), mul_zero]
    · change (Circuit.matrix (Circuit.ofCodes N gs) : Matrix _ _ ℂ) y z *
        (pg.matrix : Matrix _ _ ℂ) z x = 0
      rw [ih (fun g' hg' => hwf g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hk g' (List.mem_cons_of_mem _ hg')) hz, zero_mul]

/-- Restriction to the prefix `Fin k` (padding `false` above `k`). -/
@[expose] def padPrefix {N k : ℕ} (_hk : k ≤ N) (a : Fin k → Bool) : Fin N → Bool :=
  fun j => if h : j.1 < k then a ⟨j.1, h⟩ else false

private theorem eval_ofCodes_suffix_basis {N k : ℕ} (hk : k ≤ N) {gs : List GateCode}
    (hwf : ∀ g ∈ gs, g.WellFormed N) (htgt : ∀ g ∈ gs, k ≤ g.target)
    (a : Fin k → Bool) {y : Fin N → Bool} (hy : ∃ j : Fin N, ∃ hj : j.1 < k, y j ≠ a ⟨j.1, hj⟩) :
    (Circuit.eval (Circuit.ofCodes N gs) (ket (padPrefix hk a))).ofLp y = 0 := by
  obtain ⟨j, hj, hne⟩ := hy
  rw [Circuit.eval_ket_apply]
  refine Circuit.matrix_ofCodes_eq_zero_of_lt hwf htgt hj ?_
  simpa [padPrefix, hj] using hne

private theorem ket_eq_sum_padPrefix {N k : ℕ} (hk : k ≤ N) (ψ : Qubits N)
    (hsupp : ∀ z : Fin N → Bool, (∃ j : Fin N, k ≤ j.1 ∧ z j = true) → ψ.ofLp z = 0) :
    ψ = ∑ a : Fin k → Bool, ψ.ofLp (padPrefix hk a) • ket (padPrefix hk a) := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hy : ∀ j : Fin N, k ≤ j.1 → y j = false
  · let a0 : Fin k → Bool := fun i => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    have hy_eq : padPrefix hk a0 = y := by
      funext j
      by_cases hj : j.1 < k
      · simp [padPrefix, hj, a0]
      · simp [padPrefix, hj, hy j (not_lt.mp hj)]
    rw [Finset.sum_eq_single a0]
    · simp [hy_eq, ket_apply]
    · intro a _ hne
      have hdiff : padPrefix hk a ≠ y := by
        intro heq
        apply hne
        funext i
        have := congrFun heq ⟨i.1, lt_of_lt_of_le i.2 hk⟩
        simpa [padPrefix, i.2] using this
      simp [ket_apply, hdiff.symm]
    · simp
  · push Not at hy
    rw [hsupp y (by obtain ⟨j, hj, hne⟩ := hy; exact ⟨j, hj, Bool.eq_true_of_ne_false hne⟩)]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨j, hj, hne⟩ := hy
    have hdiff : y ≠ padPrefix hk a := by
      intro heq
      have := congrFun heq j
      simp only [padPrefix, not_lt.mpr hj, dite_false] at this
      exact hne this
    simp [ket_apply, hdiff]

/-- **Read-only prefix decomposition**: if `C₁` leaves all qubits `≥ k` untouched (zero) and `C₂`
never targets qubits `< k`, then measuring `(C₁ ++ C₂)` decomposes cleanly by the prefix outcomes
`a : Fin k → Bool`. -/
theorem measureProb_append_readOnly {N k : ℕ} (hk : k ≤ N)
    {C₁ C₂ : List GateCode} (hwf2 : ∀ g ∈ C₂, g.WellFormed N) (htgt2 : ∀ g ∈ C₂, k ≤ g.target)
    (ψ₀ : Qubits N)
    (hsupp1 : ∀ z : Fin N → Bool, (∃ j : Fin N, k ≤ j.1 ∧ z j = true) →
      (Circuit.eval (Circuit.ofCodes N C₁) ψ₀).ofLp z = 0)
    (E : Finset (Fin N → Bool)) :
    measureProb (Circuit.eval (Circuit.ofCodes N (C₁ ++ C₂)) ψ₀) E =
      ∑ a : Fin k → Bool,
        ‖(Circuit.eval (Circuit.ofCodes N C₁) ψ₀).ofLp (padPrefix hk a)‖ ^ 2 *
          measureProb (Circuit.eval (Circuit.ofCodes N C₂) (ket (padPrefix hk a))) E := by
  set ψ₁ := Circuit.eval (Circuit.ofCodes N C₁) ψ₀
  have hdecom : ψ₁ = ∑ a : Fin k → Bool, ψ₁.ofLp (padPrefix hk a) • ket (padPrefix hk a) :=
    ket_eq_sum_padPrefix hk ψ₁ hsupp1
  have heval : Circuit.eval (Circuit.ofCodes N (C₁ ++ C₂)) ψ₀ =
      ∑ a : Fin k → Bool,
        ψ₁.ofLp (padPrefix hk a) • Circuit.eval (Circuit.ofCodes N C₂) (ket (padPrefix hk a)) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append]
    change Circuit.eval (Circuit.ofCodes N C₂) ψ₁ = _
    conv_lhs => rw [hdecom]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
  rw [heval, measureProb]
  have hterm : ∀ y ∈ E,
      ‖(∑ a : Fin k → Bool, ψ₁.ofLp (padPrefix hk a) •
          Circuit.eval (Circuit.ofCodes N C₂) (ket (padPrefix hk a))).ofLp y‖ ^ 2 =
        ∑ a : Fin k → Bool, ‖ψ₁.ofLp (padPrefix hk a)‖ ^ 2 *
          ‖(Circuit.eval (Circuit.ofCodes N C₂) (ket (padPrefix hk a))).ofLp y‖ ^ 2 := by
    intro y _
    let a_y : Fin k → Bool := fun i => y ⟨i.1, lt_of_lt_of_le i.2 hk⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single a_y _ (by simp)]
    · rw [Finset.sum_eq_single a_y _ (by simp)]
      · simp [mul_pow]
      · intro a _ hne
        have hy_diff : ∃ j : Fin N, ∃ hj : j.1 < k, y j ≠ a ⟨j.1, hj⟩ := by
          have : ∃ i : Fin k, a_y i ≠ a i := by
            by_contra h
            push Not at h
            exact hne (funext fun i => (h i).symm)
          obtain ⟨i, hi⟩ := this
          exact ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2, by simpa [a_y] using hi⟩
        rw [eval_ofCodes_suffix_basis hk hwf2 htgt2 a hy_diff]
        simp
    · intro a _ hne
      have hy_diff : ∃ j : Fin N, ∃ hj : j.1 < k, y j ≠ a ⟨j.1, hj⟩ := by
        have : ∃ i : Fin k, a_y i ≠ a i := by
          by_contra h
          push Not at h
          exact hne (funext fun i => (h i).symm)
        obtain ⟨i, hi⟩ := this
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2, by simpa [a_y] using hi⟩
      rw [WithLp.ofLp_smul, Pi.smul_apply, eval_ofCodes_suffix_basis hk hwf2 htgt2 a hy_diff]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [measureProb, Finset.mul_sum]

/-! ### Section 3: Compiling Arbitrary Poly-Time Multi-Bit Functions to Reversible Circuits -/

private theorem readBit_classicalRun_of_shift {N o m : ℕ} (ho : o + m ≤ N) {gs : List GateCode}
    (hgs : IsClassical m gs) (X : Fin N → Bool) (p : ℕ) (hp : p < m) :
    readBit (classicalRun (gs.map (shift o)) X) (o + p) =
      readBit (classicalRun gs (X ∘ blockEmb o ho)) p := by
  have hwf : ∀ g ∈ gs, g.WellFormed m := fun g hg => (hgs g hg).2
  have hcls : IsClassical N (gs.map (shift o)) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hgs g₀ hg₀).1, (hwf g₀ hg₀).shift ho⟩
  have hket : Circuit.eval (Circuit.ofCodes N (gs.map (shift o))) (ket X) =
      ket (classicalRun (gs.map (shift o)) X) :=
    Circuit.eval_ofCodes_ket hcls X
  have heq : (Circuit.eval (Circuit.ofCodes N (gs.map (shift o))) (ket X)).ofLp
      (glue (blockEmb o ho) (classicalRun gs (X ∘ blockEmb o ho)) X) = 1 := by
    rw [Circuit.ofCodes_map_shift ho hwf, Circuit.eval_ket_apply, Circuit.matrix_mapWires,
      ite_eq_left (agreeOff_glue _ _ _), glue_comp, ← Circuit.eval_ket_apply,
      Circuit.eval_ofCodes_ket hgs, ket_apply, ite_eq_left rfl]
  rw [hket, ket_apply] at heq
  have hst : classicalRun (gs.map (shift o)) X =
      glue (blockEmb o ho) (classicalRun gs (X ∘ blockEmb o ho)) X := by
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at heq
    exact zero_ne_one heq
  have hidx : (⟨o + p, by omega⟩ : Fin N) = blockEmb o ho ⟨p, hp⟩ := by
    rw [Fin.ext_iff, blockEmb_apply_val]
    simp only
    omega
  rw [readBit_of_lt _ (by omega : o + p < N), hst, hidx, glue_apply_emb, readBit_of_lt _ hp]

private theorem list_all_congr_mem {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem classicalRun_reverse_update_aux {N t : ℕ} (ht : t < N) :
    ∀ {rs : List GateCode}, (∀ g ∈ rs, g.target ≠ t ∧ t ∉ g.controls) →
    ∀ (X : Fin N → Bool) (b : Bool),
      classicalRun rs (Function.update X ⟨t, ht⟩ b) =
        Function.update (classicalRun rs X) ⟨t, ht⟩ b := by
  intro rs hrs X b
  induction rs generalizing X with
  | nil => simp
  | cons g gs' ih =>
    have hg0 := hrs g List.mem_cons_self
    have hstep : classicalStep g (Function.update X ⟨t, ht⟩ b) =
        Function.update (classicalStep g X) ⟨t, ht⟩ b := by
      refine funext_readBit fun c => ?_
      by_cases hct : c = t
      · subst hct
        have hne : c ≠ g.target := hg0.1.symm
        rw [readBit_classicalStep, readBit_of_lt _ ht, Function.update_self,
          readBit_of_lt (Function.update (classicalStep g X) ⟨c, ht⟩ b) ht,
          Function.update_self]
        cases hgt : decide (c = g.target ∧ g.target < N)
        · simp
        · simp only [decide_eq_true_eq] at hgt
          exact absurd hgt.1 hne
      · have hall : g.controls.all (readBit (Function.update X ⟨t, ht⟩ b)) =
            g.controls.all (readBit X) := by
          refine list_all_congr_mem g.controls fun q hq => ?_
          have hqt : q ≠ t := fun h => hg0.2 (h ▸ hq)
          by_cases hqN : q < N
          · simp [readBit_of_lt _ hqN, Fin.ext_iff, hqt]
          · simp [readBit_of_le _ (not_lt.mp hqN)]
        have hc_lhs : readBit (classicalStep g (Function.update X ⟨t, ht⟩ b)) c =
            readBit (classicalStep g X) c := by
          simp only [readBit_classicalStep, hall]
          by_cases hcN : c < N
          · have hne : (⟨c, hcN⟩ : Fin N) ≠ ⟨t, ht⟩ := by simp [Fin.ext_iff, hct]
            rw [readBit_of_lt _ hcN, Function.update_of_ne hne, ← readBit_of_lt X hcN]
          · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
        by_cases hcN : c < N
        · have hne : (⟨c, hcN⟩ : Fin N) ≠ ⟨t, ht⟩ := by simp [Fin.ext_iff, hct]
          rw [hc_lhs, readBit_of_lt (Function.update (classicalStep g X) ⟨t, ht⟩ b) hcN,
            Function.update_of_ne hne, ← readBit_of_lt (classicalStep g X) hcN]
        · rw [hc_lhs, readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]
    rw [classicalRun_cons, hstep, ih (fun g' hg' => hrs g' (List.mem_cons_of_mem _ hg'))]
    rfl

private theorem classicalRun_reverse_update {N t : ℕ} (ht : t < N) {gs : List GateCode}
    (_hgs : IsClassical N gs) (hno : ∀ g ∈ gs, g.target ≠ t ∧ t ∉ g.controls)
    (X : Fin N → Bool) (b : Bool) :
    classicalRun gs.reverse (Function.update X ⟨t, ht⟩ b) =
      Function.update (classicalRun gs.reverse X) ⟨t, ht⟩ b :=
  classicalRun_reverse_update_aux ht (fun g hg => hno g (List.mem_reverse.mp hg)) X b

private theorem classicalRun_reverse_eq_self {N : ℕ} {gs : List GateCode} (hgs : IsClassical N gs)
    (X : Fin N → Bool) : classicalRun gs.reverse (classicalRun gs X) = X := by
  rw [← classicalUnrun_eq_classicalRun_reverse]
  exact classicalUnrun_classicalRun hgs X

/-- Gate list writing bit `j` of a Boolean circuit `c = (gates, outs)` running on block `blkStart`
using prefix `frame x ++ bitSelector outLen j`, XORing into `outStart + j`, and uncomputing
scratch wires `≥ blkStart`. -/
@[expose] def bitWriterStep (inLen outLen outStart blkStart j : ℕ)
    (c : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : List GateCode :=
  let S := 2 * inLen + 1 + outLen
  let selNot := (List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])
  let fwd := NPVerifier.frameCodes inLen 0 blkStart ++ selNot ++
    (Reversible.codes S (S + c.1.length) c.1).map (shift blkStart)
  let outW := blkStart + Reversible.outQubit (S + c.1.length) (c.2.getD 0 0)
  fwd ++ [(false, outStart + j, [outW])] ++ fwd.reverse

/-- Reversibly write all `outLen` bits of `circ (2 * inLen + 1 + outLen)` from qubits `0..inLen-1`
onto zero-initialized qubits `outStart..outStart + outLen - 1`, using scratch space starting at
`blkStart ≥ outStart + outLen`. -/
@[expose] def polyMultiBitWriterCodes (inLen outLen outStart blkStart : ℕ)
    (c : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : List GateCode :=
  (List.range outLen).flatMap fun j => bitWriterStep inLen outLen outStart blkStart j c

private theorem selNot_mem {blkStart inLen j : ℕ} {g : GateCode} :
    g ∈ (List.range j).map (fun r => (false, blkStart + 2 * inLen + 1 + r, [])) ↔
      ∃ r < j, g = (false, blkStart + 2 * inLen + 1 + r, []) := by
  simp only [List.mem_map, List.mem_range, @eq_comm GateCode _ g]

private theorem isClassical_bitWriterStep {N inLen outLen outStart blkStart j : ℕ}
    (hj : j < outLen) (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N) :
    IsClassical N (bitWriterStep inLen outLen outStart blkStart j c) := by
  set S := 2 * inLen + 1 + outLen
  set Z := S + c.1.length
  set selNot := (List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])
  have hfr : IsClassical N (NPVerifier.frameCodes inLen 0 blkStart) :=
    NPVerifier.isClassical_frameCodes (by omega) (by omega)
  have hsel : IsClassical N selNot := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := selNot_mem.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  have hrev_in : IsClassical (Z + 1) (Reversible.codes S Z c.1) :=
    Reversible.isClassical_codes (by omega) (by omega)
  have hrev : IsClassical N ((Reversible.codes S Z c.1).map (shift blkStart)) := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hrev_in g₀ hg₀).1, (hrev_in g₀ hg₀).2.shift (by omega)⟩
  have hfwd : IsClassical N
      (NPVerifier.frameCodes inLen 0 blkStart ++ selNot ++
        (Reversible.codes S Z c.1).map (shift blkStart)) :=
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfr, hsel⟩, hrev⟩
  have hcnot : IsClassical N
      [(false, outStart + j, [blkStart + Reversible.outQubit Z (c.2.getD 0 0)])] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    have hout_le : Reversible.outQubit Z (c.2.getD 0 0) ≤ Z := min_le_left _ _
    have ht_lt : outStart + j < N := by omega
    have hctrl_lt : blkStart + Reversible.outQubit Z (c.2.getD 0 0) < N := by omega
    have hneq : blkStart + Reversible.outQubit Z (c.2.getD 0 0) ≠ outStart + j := by omega
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ht_lt
      · exact hctrl_lt
  exact IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨hfwd, hcnot⟩, hfwd.reverse⟩

private theorem isClassical_polyMultiBitWriterCodes {N inLen outLen outStart blkStart : ℕ}
    (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N) :
    IsClassical N (polyMultiBitWriterCodes inLen outLen outStart blkStart c) :=
  IsClassical.flatMap fun _ hj =>
    isClassical_bitWriterStep (List.mem_range.mp hj) hblk hin hN

private theorem bitWriterStep_no_touch {inLen outLen outStart blkStart j q : ℕ}
    (hq : q < blkStart) (hneq : q ≠ outStart + j)
    (c : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    ∀ g ∈ bitWriterStep inLen outLen outStart blkStart j c, g.target ≠ q := by
  intro g hg
  rw [bitWriterStep, List.mem_append, List.mem_append, List.mem_singleton, List.mem_reverse] at hg
  have hfwd_ne : ∀ g₀ ∈ NPVerifier.frameCodes inLen 0 blkStart ++
      ((List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])) ++
      (Reversible.codes (2 * inLen + 1 + outLen)
        (2 * inLen + 1 + outLen + c.1.length) c.1).map (shift blkStart),
      blkStart ≤ g₀.target := by
    intro g₀ hg₀
    simp only [List.mem_append, NPVerifier.mem_frameCodes, List.mem_map] at hg₀
    rcases hg₀ with ((⟨i, _, rfl | rfl⟩ | ⟨j', hj', _⟩) | ⟨r, _, rfl⟩) | ⟨g₁, _, rfl⟩
    · simp only [GateCode.target]; omega
    · simp only [GateCode.target]; omega
    · simp at hj'
    · simp only [GateCode.target]; omega
    · simp only [shift, GateCode.target]; omega
  rcases hg with (hg | rfl) | hg
  · exact fun heq => absurd (heq ▸ hfwd_ne g hg) (not_le_of_gt hq)
  · simp [hneq.symm]
  · exact fun heq => absurd (heq ▸ hfwd_ne g hg) (not_le_of_gt hq)

private theorem readBit_classicalRun_agree_on {N : ℕ} {S : Set ℕ} {gs : List GateCode}
    (hS : ∀ g ∈ gs, g.target ∈ S ∧ ∀ q ∈ g.controls, q ∈ S)
    {X Y : Fin N → Bool} (hXY : ∀ i ∈ S, readBit X i = readBit Y i) :
    ∀ i ∈ S, readBit (classicalRun gs X) i = readBit (classicalRun gs Y) i := by
  induction gs generalizing X Y with
  | nil => exact hXY
  | cons g gs ih =>
    have hgt := hS g List.mem_cons_self
    refine ih (fun g' hg' => hS g' (List.mem_cons_of_mem _ hg')) ?_
    intro i hi
    rw [readBit_classicalStep, readBit_classicalStep]
    by_cases hit : i = g.target
    · subst hit
      have hall : g.controls.all (readBit X) = g.controls.all (readBit Y) :=
        list_all_congr_mem g.controls fun q hq => hXY q (hgt.2 q hq)
      rw [hXY _ hgt.1, hall]
    · simp [hit, hXY i hi]

private theorem readBit_classicalRun_bitWriterStep {N inLen outLen outStart blkStart j : ℕ}
    (hj : j < outLen) (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N)
    {x : List Bool} (hx : x.length = inLen) {X : Fin N → Bool}
    (hXin : ∀ i < inLen, readBit X i = x.getD i false)
    (hXzero : ∀ p, blkStart ≤ p → readBit X p = false) :
    let Y := classicalRun (bitWriterStep inLen outLen outStart blkStart j c) X
    (∀ q < blkStart, q ≠ outStart + j → readBit Y q = readBit X q) ∧
    (∀ p, blkStart ≤ p → readBit Y p = false) ∧
    readBit Y (outStart + j) =
      (readBit X (outStart + j) ^^
        Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
          (c.2.getD 0 0)) := by
  intro Y
  set S := 2 * inLen + 1 + outLen
  set Z := S + c.1.length
  set selNot := (List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])
  set prep := NPVerifier.frameCodes inLen 0 blkStart ++ selNot
  set revC := (Reversible.codes S Z c.1).map (shift blkStart)
  set fwd := prep ++ revC
  set outW := blkStart + Reversible.outQubit Z (c.2.getD 0 0)
  have hfr : IsClassical N (NPVerifier.frameCodes inLen 0 blkStart) :=
    NPVerifier.isClassical_frameCodes (by omega) (by omega)
  have hsel : IsClassical N selNot := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := selNot_mem.mp hg
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  have hrev_in : IsClassical (Z + 1) (Reversible.codes S Z c.1) :=
    Reversible.isClassical_codes (by omega) (by omega)
  have hrev : IsClassical N revC := by
    intro g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hrev_in g₀ hg₀).1, (hrev_in g₀ hg₀).2.shift (by omega)⟩
  have hfwd : IsClassical N fwd :=
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hfr, hsel⟩, hrev⟩
  have hfwd_no_out : ∀ g ∈ fwd, g.target ≠ outStart + j ∧ outStart + j ∉ g.controls := by
    intro g hg
    dsimp only [fwd, prep, selNot, revC] at hg
    simp only [List.mem_append, NPVerifier.mem_frameCodes, List.mem_map] at hg
    rcases hg with ((⟨i, hi, rfl | rfl⟩ | ⟨j', hj', _⟩) | ⟨r, hr, rfl⟩) | ⟨g₀, _, rfl⟩
    · simp; omega
    · simp; omega
    · simp at hj'
    · simp; omega
    · simp only [shift, GateCode.target, GateCode.controls, List.mem_map]
      exact ⟨by omega, by rintro ⟨q, _, hq⟩; omega⟩
  set X_prep := classicalRun prep X
  set X_fwd := classicalRun fwd X
  have hX_prep : ∀ q, blkStart ≤ q →
      readBit X_prep q =
        (encPair encBits encBits (x, bitSelector outLen j)).getD (q - blkStart) false := by
    intro q hq
    set k := q - blkStart
    have hqk : q = blkStart + k := (Nat.add_sub_of_le hq).symm
    rw [hqk]
    dsimp only [X_prep, prep]
    rw [classicalRun_append]
    have hfr_bits (p : ℕ) :
        readBit (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X) (blkStart + p) =
          (frame x).getD p false := by
      let X0 := inputState N x
      have hX0_in (i : ℕ) (hi : i < inLen) : readBit X0 i = readBit X i := by
        rw [readBit_inputState (by omega), hXin i hi]
      have hX0_hi (p' : ℕ) : readBit X0 (blkStart + p') = false :=
        readBit_inputState_of_le (by omega)
      have hfr0 := NPVerifier.readBit_classicalRun_frameCodes (M := N) (n := inLen) (p := 0)
        (o := blkStart) (by omega) (by omega) hx Fin.elim0 p
      simp only [List.ofFn_zero, List.append_nil] at hfr0
      have hag := readBit_classicalRun_agree_on (S := {i | i < inLen ∨ blkStart ≤ i})
        (gs := NPVerifier.frameCodes inLen 0 blkStart) (fun g hg => by
          rcases NPVerifier.mem_frameCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j', hj', _⟩
          · exact ⟨Or.inr (by simp), fun q hq => by simp at hq⟩
          · exact ⟨Or.inr (by simp; omega), fun q hq => by
              simp only [GateCode.controls_mk, List.mem_singleton] at hq
              subst hq; exact Or.inl hi⟩
          · simp at hj')
        (X := X) (Y := X0) (fun i hi => by
          rcases hi with hi | hi
          · exact (hX0_in i hi).symm
          · rw [hXzero i hi, readBit_inputState_of_le (by omega)])
        (blkStart + p) (Or.inr (by omega))
      rw [hag]
      simpa using hfr0
    have hsel_mem {r : ℕ} (hr : r < j) :
        readBit (classicalRun selNot (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X))
          (blkStart + 2 * inLen + 1 + r) =
            (readBit (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X)
              (blkStart + 2 * inLen + 1 + r) ^^ true) := by
      have hm := readBit_classicalRun_of_mem (m := N) (gs := selNot)
        (fun g hg => by obtain ⟨r', _, rfl⟩ := selNot_mem.mp hg; simp; omega)
        (by
          rw [show (selNot.map target) = (List.range j).map (fun r => blkStart + 2 * inLen + 1 + r)
            by simp [selNot, GateCode.target]]
          exact List.nodup_range.map (fun _ _ h => by omega))
        (fun g hg g' hg' => by obtain ⟨r', _, rfl⟩ := selNot_mem.mp hg'; simp)
        (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X)
        (selNot_mem.mpr ⟨r, hr, rfl⟩)
      simpa [GateCode.target, GateCode.controls] using hm
    have hsel_ne {p : ℕ} (hp : ¬ ∃ r < j, p = 2 * inLen + 1 + r) :
        readBit (classicalRun selNot (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X))
          (blkStart + p) =
            readBit (classicalRun (NPVerifier.frameCodes inLen 0 blkStart) X) (blkStart + p) := by
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) _
      obtain ⟨r, hr, rfl⟩ := selNot_mem.mp hg
      exact fun heq => hp ⟨r, hr, by simp at heq; omega⟩
    have henc : encPair encBits encBits (x, bitSelector outLen j) =
        frame x ++ bitSelector outLen j := by
      simp [encPair_apply, encBits_apply]
    rw [henc]
    have hflen : (frame x).length = 2 * inLen + 1 := by simp [length_frame, hx]
    by_cases hk : k < 2 * inLen + 1
    · rw [List.getD_append _ _ _ _ (by rw [hflen]; exact hk), hsel_ne (by
        rintro ⟨r, _, heq⟩; omega), hfr_bits k]
    · rw [List.getD_append_right _ _ _ _ (by rw [hflen]; omega), hflen]
      by_cases hkj : k - (2 * inLen + 1) < j
      · have heq : blkStart + k = blkStart + 2 * inLen + 1 + (k - (2 * inLen + 1)) := by omega
        rw [heq, hsel_mem hkj, show blkStart + 2 * inLen + 1 + (k - (2 * inLen + 1)) =
            blkStart + k by omega, hfr_bits k,
          List.getD_eq_default (frame x) false (by rw [hflen]; omega)]
        rw [bitSelector, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_replicate]; exact hkj),
          List.getElem?_replicate, ite_eq_left hkj]
        rfl
      · rw [hsel_ne (by
            rintro ⟨r, hr, heq⟩
            rw [heq] at hkj
            omega),
          hfr_bits k, List.getD_eq_default (frame x) false (by rw [hflen]; omega)]
        by_cases hko : k - (2 * inLen + 1) < outLen
        · have helem : (bitSelector outLen j)[k - (2 * inLen + 1)]? = some false := by
            rw [bitSelector, List.getElem?_append_right (by simp; omega)]
            simp [show k - (2 * inLen + 1) - j < outLen - j by omega]
          simp [List.getD_eq_getElem?_getD, helem]
        · rw [List.getD_eq_default _ _ (by rw [length_bitSelector hj.le]; omega)]
  have hblk_out : readBit X_fwd outW =
      Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
        (c.2.getD 0 0) := by
    have hXfwd_eq : X_fwd = classicalRun revC X_prep := by
      simp [X_fwd, fwd, classicalRun_append, X_prep]
    rw [hXfwd_eq]
    have hrc := readBit_classicalRun_of_shift (N := N) (o := blkStart) (m := Z + 1) (by omega)
      hrev_in X_prep (Reversible.outQubit Z (c.2.getD 0 0))
      (Nat.lt_succ_of_le (min_le_left _ _))
    change readBit (classicalRun revC X_prep) outW = _ at *
    rw [show outW = blkStart + Reversible.outQubit Z (c.2.getD 0 0) from rfl, hrc]
    have hcodes := Reversible.readBit_classicalRun_codes (W := Z + 1) (n := S) (z := Z)
      (gates := c.1) (by omega) (by omega)
      (xs := encPair encBits encBits (x, bitSelector outLen j))
      (by simp [encPair_apply, encBits_apply, length_frame, hx, length_bitSelector hj.le, S])
      (X := X_prep ∘ blockEmb blkStart (by omega))
      (fun p => by
        by_cases hp : p < Z + 1
        · have hbe : blockEmb blkStart (by omega : blkStart + (Z + 1) ≤ N) ⟨p, hp⟩ =
              ⟨blkStart + p, by omega⟩ := by
            ext
            rw [blockEmb_apply_val]
            dsimp
            omega
          rw [readBit_of_lt _ hp, Function.comp_apply, hbe,
            ← readBit_of_lt X_prep (by omega : blkStart + p < N), hX_prep _ (by omega)]
          simp
        · rw [readBit_of_le _ (not_lt.mp hp), List.getD_eq_default _ _ (by
            simp [encPair_apply, encBits_apply, length_frame, hx,
              length_bitSelector hj.le]; omega)])
      (Reversible.outQubit Z (c.2.getD 0 0))
    rw [hcodes, Circuits.Boolean.evalOutput]
    have hlen_eval :
        (Circuits.evalCode Circuits.Boolean.interpretation false
          (encPair encBits encBits (x, bitSelector outLen j)) c.1).length = Z := by
      simp [encPair_apply, encBits_apply, length_frame, hx, length_bitSelector hj.le, S, Z]
    unfold Reversible.outQubit
    rcases le_or_gt Z (c.2.getD 0 0) with hZ | hZ
    · rw [min_eq_left hZ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [min_eq_right hZ.le]
  have hY_eq : Y = Function.update X ⟨outStart + j, by omega⟩
      (readBit X (outStart + j) ^^
        Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
          (c.2.getD 0 0)) := by
    have hstep_cnot : classicalRun [(false, outStart + j, [outW])] X_fwd =
        Function.update X_fwd ⟨outStart + j, by omega⟩
          (readBit X_fwd (outStart + j) ^^
            Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
              (c.2.getD 0 0)) := by
      refine funext_readBit fun c' => ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, show outStart + j < N by omega, and_true,
        List.all_cons, List.all_nil, Bool.and_true, hblk_out]
      by_cases hc' : c' = outStart + j
      · subst hc'
        simp [readBit_of_lt _ (by omega : outStart + j < N)]
      · by_cases hcN : c' < N
        · simp [hc', readBit_of_lt _ hcN, Fin.ext_iff]
        · simp [hc', readBit_of_le _ (not_lt.mp hcN)]
    have hXfwd_out : readBit X_fwd (outStart + j) = readBit X (outStart + j) :=
      readBit_classicalRun_of_forall_ne (fun g hg => (hfwd_no_out g hg).1) X
    have hY_unfold : Y =
      classicalRun fwd.reverse (classicalRun [(false, outStart + j, [outW])] X_fwd) := by
      dsimp only [Y, bitWriterStep]
      rw [classicalRun_append, classicalRun_append]
    rw [hY_unfold, hstep_cnot, hXfwd_out,
      classicalRun_reverse_update (by omega) hfwd hfwd_no_out,
      classicalRun_reverse_eq_self hfwd X]
  refine ⟨fun q hq hneq => ?_, fun p hp => ?_, ?_⟩
  · exact readBit_classicalRun_of_forall_ne (bitWriterStep_no_touch hq hneq c) X
  · rw [hY_eq]
    by_cases hpN : p < N
    · have hne : (⟨p, hpN⟩ : Fin N) ≠ ⟨outStart + j, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      rw [readBit_of_lt _ hpN, Function.update_of_ne hne, ← readBit_of_lt X hpN, hXzero p hp]
    · rw [readBit_of_le _ (not_lt.mp hpN)]
  · rw [hY_eq, readBit_of_lt _ (by omega : outStart + j < N), Function.update_self]

theorem readBit_classicalRun_polyMultiBitWriterCodes {N inLen outLen outStart blkStart : ℕ}
    (hblk : outStart + outLen ≤ blkStart) (hin : inLen ≤ outStart)
    {c : List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hN : blkStart + (2 * inLen + 1 + outLen + c.1.length + 1) ≤ N)
    {x : List Bool} (hx : x.length = inLen) {X : Fin N → Bool}
    (hXin : ∀ i < inLen, readBit X i = x.getD i false)
    (hXzero : ∀ p, outStart ≤ p → readBit X p = false) :
    let Y := classicalRun (polyMultiBitWriterCodes inLen outLen outStart blkStart c) X
    (∀ q < inLen, readBit Y q = x.getD q false) ∧
    (∀ j < outLen, readBit Y (outStart + j) =
      Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
        (c.2.getD 0 0)) ∧
    (∀ p, blkStart ≤ p → readBit Y p = false) := by
  have hprefix (k : ℕ) (hk : k ≤ outLen) :
      let Y := classicalRun ((List.range k).flatMap fun j =>
        bitWriterStep inLen outLen outStart blkStart j c) X
      (∀ q < inLen, readBit Y q = readBit X q) ∧
      (∀ j < outLen, readBit Y (outStart + j) =
        if j < k then
          Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector outLen j)) c.1
            (c.2.getD 0 0)
        else false) ∧
      (∀ p, blkStart ≤ p → readBit Y p = false) := by
    induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, classicalRun_nil, Nat.not_lt_zero,
        ↓reduceIte]
      exact ⟨fun _ _ => trivial, fun j _ => hXzero _ (by omega), fun p hp => hXzero p (by omega)⟩
    | succ k ih =>
      obtain ⟨ih_in, ih_out, ih_hi⟩ := ih (Nat.le_of_lt hk)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, classicalRun_append]
      set Y_k := classicalRun ((List.range k).flatMap fun j =>
        bitWriterStep inLen outLen outStart blkStart j c) X
      have hstep := readBit_classicalRun_bitWriterStep (N := N) (inLen := inLen) (outLen := outLen)
        (outStart := outStart) (blkStart := blkStart) hk hblk hin hN hx
        (fun i hi => by rw [ih_in i hi, hXin i hi]) ih_hi
      rcases hstep with ⟨hkeep, hzero, hout⟩
      refine ⟨fun q hq => ?_, fun j hj => ?_, hzero⟩
      · rw [hkeep q (by omega) (by omega), ih_in q hq]
      · by_cases hjk : j = k
        · subst hjk
          rw [hout, ih_out j hj, ite_eq_right (lt_irrefl j), Bool.false_xor,
            ite_eq_left (Nat.lt_succ_self j)]
        · rw [hkeep (outStart + j) (by omega) (by omega), ih_out j hj,
            if_congr (by omega : j < k ↔ j < k + 1) rfl rfl]
  obtain ⟨h1, h2, h3⟩ := hprefix outLen le_rfl
  unfold polyMultiBitWriterCodes
  refine ⟨fun q hq => by rw [h1 q hq, hXin q hq], fun j hj => ?_, h3⟩
  simpa [hj] using h2 j hj

theorem computableInPolyTime_polyMultiBitWriterCodes {γ : Type} {enc : γ ↪ List Bool}
    {inLen outLen outStart blkStart : γ → ℕ}
    {c : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hin : ComputableInPolyTime inLen enc encUnary)
    (hout : ComputableInPolyTime outLen enc encUnary)
    (ho : ComputableInPolyTime outStart enc encUnary)
    (hb : ComputableInPolyTime blkStart enc encUnary)
    (hc : ComputableInPolyTime c enc Circuits.Boolean.encCode) :
    ComputableInPolyTime (fun a =>
      polyMultiBitWriterCodes (inLen a) (outLen a) (outStart a) (blkStart a) (c a))
      enc (encList encGateCode) := by
  have hshift : ComputableInPolyTime (fun p : ℕ × GateCode => shift p.1 p.2)
      (encPair encUnary encGateCode) encGateCode := by
    unfold shift; fun_prop
  have hstep : ComputableInPolyTime (fun q : γ × ℕ =>
      bitWriterStep (inLen q.1) (outLen q.1) (outStart q.1) (blkStart q.1) q.2 (c q.1))
      (encPair enc encUnary) (encList encGateCode) := by
    have ha : ComputableInPolyTime (fun q : γ × ℕ => q.1) (encPair enc encUnary) enc :=
      .fst _ _
    have hq2 : ComputableInPolyTime (fun q : γ × ℕ => q.2) (encPair enc encUnary) encUnary :=
      .snd _ _
    have hc1 : ComputableInPolyTime (fun q : γ × ℕ => c q.1)
        (encPair enc encUnary) Circuits.Boolean.encCode := hc.comp ha
    have hc_fst : ComputableInPolyTime (fun q : γ × ℕ => (c q.1).1) (encPair enc encUnary)
        (encList (Circuits.Circuit.encGate Circuits.Boolean.encOp)) := hc1.fst'
    have hc_snd : ComputableInPolyTime (fun q : γ × ℕ => (c q.1).2) (encPair enc encUnary)
        (encList encNat) := hc1.snd'
    have hin1 : ComputableInPolyTime (fun q : γ × ℕ => inLen q.1)
        (encPair enc encUnary) encUnary := hin.comp ha
    have hout1 : ComputableInPolyTime (fun q : γ × ℕ => outLen q.1)
        (encPair enc encUnary) encUnary := hout.comp ha
    have ho1 : ComputableInPolyTime (fun q : γ × ℕ => outStart q.1)
        (encPair enc encUnary) encUnary := ho.comp ha
    have hb1 : ComputableInPolyTime (fun q : γ × ℕ => blkStart q.1)
        (encPair enc encUnary) encUnary := hb.comp ha
    have hclen : ComputableInPolyTime (fun q : γ × ℕ => (c q.1).1.length)
        (encPair enc encUnary) encUnary :=
      (ComputableInPolyTime.length_list _).comp hc_fst
    have hS : ComputableInPolyTime (fun q : γ × ℕ => 2 * inLen q.1 + 1 + outLen q.1)
        (encPair enc encUnary) encUnary :=
      ((((ComputableInPolyTime.const 2).unary_mul' hin1).unary_add' (.const 1)).unary_add'
        hout1)
    have hZ : ComputableInPolyTime
        (fun q : γ × ℕ => 2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length)
        (encPair enc encUnary) encUnary :=
      hS.unary_add' hclen
    have hfc := NPVerifier.computableInPolyTime_frameCodes (enc := encPair enc encUnary)
      (n := fun q => inLen q.1) (p := fun _ => 0) (o := fun q => blkStart q.1)
      hin1 (.const 0) hb1
    have hsel : ComputableInPolyTime (fun q : γ × ℕ =>
        (List.range q.2).map fun r => (false, blkStart q.1 + 2 * inLen q.1 + 1 + r, []))
        (encPair enc encUnary) (encList encGateCode) := by
      have hp1 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1)
          (encPair (encPair enc encUnary) encUnary) (encPair enc encUnary) := .fst _ _
      have hp2 : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2)
          (encPair (encPair enc encUnary) encUnary) encUnary := .snd _ _
      have hbase : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
          blkStart p.1.1 + 2 * inLen p.1.1 + 1 + p.2)
          (encPair (encPair enc encUnary) encUnary) encUnary :=
        (((hb1.comp hp1).unary_add'
          ((ComputableInPolyTime.const 2).unary_mul' (hin1.comp hp1))).unary_add'
          (.const 1)).unary_add' hp2
      have hfalse_p : ComputableInPolyTime (fun _ : (γ × ℕ) × ℕ => false)
          (encPair (encPair enc encUnary) encUnary) encBool := .const false
      have hnil_p : ComputableInPolyTime (fun _ : (γ × ℕ) × ℕ => ([] : List ℕ))
          (encPair (encPair enc encUnary) encUnary) (encList encUnary) := .const []
      have hg : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ =>
          ((false, blkStart p.1.1 + 2 * inLen p.1.1 + 1 + p.2, []) : GateCode))
          (encPair (encPair enc encUnary) encUnary) encGateCode :=
        hfalse_p.prod (hbase.prod hnil_p)
      exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hq2) hg
    have hrev := Reversible.computableInPolyTime_codes hS hZ
      (gates := fun q : γ × ℕ => (c q.1).1) hc_fst
    have hshift_in : ComputableInPolyTime (fun p : (γ × ℕ) × GateCode => shift (blkStart p.1.1) p.2)
        (encPair (encPair enc encUnary) encGateCode) encGateCode :=
      hshift.comp ((hb1.comp (.fst _ _)).prod (.snd _ _))
    have hrevShift : ComputableInPolyTime (fun q : γ × ℕ =>
        (Reversible.codes (2 * inLen q.1 + 1 + outLen q.1)
          (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length) (c q.1).1).map
            (shift (blkStart q.1)))
        (encPair enc encUnary) (encList encGateCode) :=
      ComputableInPolyTime.mapWithInput hrev hshift_in
    have hfwd : ComputableInPolyTime (fun q : γ × ℕ =>
        NPVerifier.frameCodes (inLen q.1) 0 (blkStart q.1) ++
          ((List.range q.2).map fun r => (false, blkStart q.1 + 2 * inLen q.1 + 1 + r, [])) ++
          (Reversible.codes (2 * inLen q.1 + 1 + outLen q.1)
            (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length) (c q.1).1).map
              (shift (blkStart q.1)))
        (encPair enc encUnary) (encList encGateCode) :=
      (hfc.listAppend' hsel).listAppend' hrevShift
    have hzero_u : ComputableInPolyTime (fun _ : γ × ℕ => (0 : ℕ))
        (encPair enc encUnary) encUnary := .const 0
    have hgetD : ComputableInPolyTime (fun q : γ × ℕ => (c q.1).2.getD 0 0)
        (encPair enc encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput hc_snd hzero_u 0
    have houtQ : ComputableInPolyTime (fun q : γ × ℕ =>
        Reversible.outQubit (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length)
          ((c q.1).2.getD 0 0)) (encPair enc encUnary) encUnary := by
      unfold Reversible.outQubit
      exact ComputableInPolyTime.binary_min_unary' hZ hgetD
    have hfalse_q : ComputableInPolyTime (fun _ : γ × ℕ => false)
        (encPair enc encUnary) encBool := .const false
    have hnil_q : ComputableInPolyTime (fun _ : γ × ℕ => ([] : List ℕ))
        (encPair enc encUnary) (encList encUnary) := .const []
    have hnil_gc : ComputableInPolyTime (fun _ : γ × ℕ => ([] : List GateCode))
        (encPair enc encUnary) (encList encGateCode) := .const []
    have htgt_q : ComputableInPolyTime (fun q : γ × ℕ => outStart q.1 + q.2)
        (encPair enc encUnary) encUnary := ho1.unary_add' hq2
    have hwires_q : ComputableInPolyTime (fun q : γ × ℕ =>
        [blkStart q.1 + Reversible.outQubit (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length)
          ((c q.1).2.getD 0 0)])
        (encPair enc encUnary) (encList encUnary) := (hb1.unary_add' houtQ).cons' hnil_q
    have hcnot_gate : ComputableInPolyTime (fun q : γ × ℕ =>
        ((false, outStart q.1 + q.2,
          [blkStart q.1 + Reversible.outQubit (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length)
            ((c q.1).2.getD 0 0)]) : GateCode))
        (encPair enc encUnary) encGateCode :=
      hfalse_q.prod (htgt_q.prod hwires_q)
    have hcnot : ComputableInPolyTime (fun q : γ × ℕ =>
        ([(false, outStart q.1 + q.2,
          [blkStart q.1 + Reversible.outQubit (2 * inLen q.1 + 1 + outLen q.1 + (c q.1).1.length)
            ((c q.1).2.getD 0 0)])] : List GateCode))
        (encPair enc encUnary) (encList encGateCode) :=
      hcnot_gate.cons' hnil_gc
    unfold bitWriterStep
    exact (hfwd.listAppend' hcnot).listAppend' ((ComputableInPolyTime.listReverse _).comp hfwd)
  unfold polyMultiBitWriterCodes
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hout) hstep

/-- **Cook–Levin + Paddable BQP transfer**: if `SAT ∈ BQP encCNF`, then
`NP encBits ⊆ BQP encBits`. -/
theorem SAT_mem_BQP_implies_NP_subset_BQP (hSAT : SAT ∈ BQP encCNF) :
    NP encBits ⊆ BQP encBits := by
  intro A hA
  obtain ⟨r, hr_poly, hr_iff⟩ := CookLevin.SAT_npHard encBits A hA
  obtain ⟨c_r, d_r, hcr⟩ := hr_poly.polyBounded_length.exists_le
  let M : ℕ → ℕ := fun n => c_r * (n + 1) ^ d_r + 231
  have hM_poly : ComputableInPolyTime M encUnary encUnary :=
    ((ComputableInPolyTime.const c_r).unary_mul'
      ((ComputableInPolyTime.unary_pow d_r).comp
        (ComputableInPolyTime.id'.unary_add' (.const 1)))).unary_add' (.const 231)
  let rPad : List Bool → CNF ℕ := fun x => padCNFTo (r x) (M x.length)
  have hrPad_poly : ComputableInPolyTime rPad encBits encCNF :=
    computableInPolyTime_padCNFTo hr_poly
      (hM_poly.comp ComputableInPolyTime.length_bits)
  have hrPad_len : ∀ x, (encCNF (rPad x)).length = M x.length := fun x =>
    length_encCNF_padCNFTo (by dsimp [M]; exact Nat.add_le_add_right (hcr x) 231)
  have hrPad_iff : ∀ x, x ∈ A ↔ rPad x ∈ SAT := fun x =>
    (hr_iff x).trans (mem_SAT_padCNFTo_iff (r x) (M x.length)).symm
  let evalBit : List Bool × List Bool → Bool := fun p =>
    (encCNF (rPad p.1)).getD (p.2.count true) false
  have heval_poly : ComputableInPolyTime evalBit (encPair encBits encBits) encBool := by
    have hcnf_bits : ComputableInPolyTime (fun p : List Bool × List Bool => encCNF (rPad p.1))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.encoding_comp (hrPad_poly.comp (.fst _ _))
    have hcnt : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.count true)
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.bitsCountWithInput (.snd _ _) (.const true)
    exact ComputableInPolyTime.bitsGetDWithInput hcnf_bits hcnt false
  obtain ⟨circuits, hcirc_code, hcirc_correct⟩ := CircuitValue.exists_uniformCircuits heval_poly
  obtain ⟨F, hF⟩ := hSAT
  let blkStart : ℕ → ℕ := fun n => n + M n
  let circOf : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ := fun n =>
    (circuits (2 * n + 1 + M n)).code
  let simStart : ℕ → ℕ := fun n => blkStart n + (2 * n + 1 + M n + (circOf n).1.length + 1)
  let totalW : ℕ → ℕ := fun n => simStart n + F.width (M n)
  let G : UniformCircuitFamily := {
    width := totalW
    gates n :=
      polyMultiBitWriterCodes n (M n) n (blkStart n) (circOf n) ++
        ((List.range (M n)).map fun j => (false, simStart n + j, [n + j])) ++
        ((F.gates (M n)).map (shift (simStart n)) ++ swapCodes (simStart n))
    computableInPolyTime_width := by
      have hblk : ComputableInPolyTime blkStart encUnary encUnary :=
        ComputableInPolyTime.id'.unary_add' hM_poly
      have harg : ComputableInPolyTime (fun n => 2 * n + 1 + M n) encUnary encUnary :=
        (((ComputableInPolyTime.const 2).unary_mul' .id').unary_add' (.const 1)).unary_add' hM_poly
      have hc : ComputableInPolyTime circOf encUnary Circuits.Boolean.encCode :=
        hcirc_code.comp harg
      have hclen : ComputableInPolyTime (fun n => (circOf n).1.length) encUnary encUnary :=
        (ComputableInPolyTime.length_list _).comp hc.fst'
      have hsim : ComputableInPolyTime simStart encUnary encUnary :=
        hblk.unary_add' ((harg.unary_add' hclen).unary_add' (.const 1))
      exact hsim.unary_add' (F.computableInPolyTime_width.comp hM_poly)
    computableInPolyTime_gates := by
      have hblk : ComputableInPolyTime blkStart encUnary encUnary :=
        ComputableInPolyTime.id'.unary_add' hM_poly
      have harg : ComputableInPolyTime (fun n => 2 * n + 1 + M n) encUnary encUnary :=
        (((ComputableInPolyTime.const 2).unary_mul' .id').unary_add' (.const 1)).unary_add' hM_poly
      have hc : ComputableInPolyTime circOf encUnary Circuits.Boolean.encCode :=
        hcirc_code.comp harg
      have hclen : ComputableInPolyTime (fun n => (circOf n).1.length) encUnary encUnary :=
        (ComputableInPolyTime.length_list _).comp hc.fst'
      have hsim : ComputableInPolyTime simStart encUnary encUnary :=
        hblk.unary_add' ((harg.unary_add' hclen).unary_add' (.const 1))
      have hF_g := F.computableInPolyTime_gates.comp hM_poly
      have hw := computableInPolyTime_polyMultiBitWriterCodes (enc := encUnary)
        (inLen := id) (outLen := M) (outStart := id) (blkStart := blkStart) (c := circOf)
        .id' hM_poly .id' hblk hc
      have hfalse : ComputableInPolyTime (fun _ : ℕ × ℕ => false)
          (encPair encUnary encUnary) encBool := .const false
      have hnil : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ))
          (encPair encUnary encUnary) (encList encUnary) := .const []
      have hfst : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
          (encPair encUnary encUnary) encUnary := .fst _ _
      have hsnd : ComputableInPolyTime (fun p : ℕ × ℕ => p.2)
          (encPair encUnary encUnary) encUnary := .snd _ _
      have hcp_g : ComputableInPolyTime (fun p : ℕ × ℕ =>
          ((false, simStart p.1 + p.2, [p.1 + p.2]) : GateCode))
          (encPair encUnary encUnary) encGateCode :=
        hfalse.prod (((hsim.comp hfst).unary_add' hsnd).prod ((hfst.unary_add' hsnd).cons' hnil))
      have hrangeM : ComputableInPolyTime (fun n => List.range (M n))
          encUnary (encList encUnary) :=
        ComputableInPolyTime.range.comp hM_poly
      have hcp : ComputableInPolyTime (fun n => (List.range (M n)).map fun j =>
          ((false, simStart n + j, [n + j]) : GateCode)) encUnary (encList encGateCode) :=
        ComputableInPolyTime.mapWith (encP := encUnary) (encA := encUnary) (encB := encGateCode)
          (encIn := encUnary)
          (f := fun p : ℕ × ℕ => ((false, simStart p.1 + p.2, [p.1 + p.2]) : GateCode))
          (par := id) (list := fun n => List.range (M n)) hcp_g .id' hrangeM
      have hshift : ComputableInPolyTime (fun p : ℕ × GateCode => shift p.1 p.2)
          (encPair encUnary encGateCode) encGateCode := by
        unfold shift; fun_prop
      have hshift_in : ComputableInPolyTime (fun p : ℕ × GateCode => shift (simStart p.1) p.2)
          (encPair encUnary encGateCode) encGateCode :=
        hshift.comp ((hsim.comp (.fst _ _)).prod (.snd _ _))
      have hmap : ComputableInPolyTime (fun n => (F.gates (M n)).map (shift (simStart n)))
          encUnary (encList encGateCode) :=
        ComputableInPolyTime.mapWith (encP := encUnary) (encA := encGateCode) (encB := encGateCode)
          (encIn := encUnary) (f := fun p : ℕ × GateCode => shift (simStart p.1) p.2)
          (par := id) (list := fun n => F.gates (M n)) hshift_in .id' hF_g
      have hswap : ComputableInPolyTime (fun n => swapCodes (simStart n))
          encUnary (encList encGateCode) := by
        have hfalse1 : ComputableInPolyTime (fun _ : ℕ => false) encUnary encBool := .const false
        have hzero1 : ComputableInPolyTime (fun _ : ℕ => (0 : ℕ)) encUnary encUnary := .const 0
        have hnil_u1 : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ))
            encUnary (encList encUnary) := .const []
        have hnil_gc1 : ComputableInPolyTime (fun _ : ℕ => ([] : List GateCode))
            encUnary (encList encGateCode) := .const []
        have hg0 : ComputableInPolyTime (fun n => ((false, 0, [simStart n]) : GateCode))
            encUnary encGateCode :=
          hfalse1.prod (hzero1.prod (hsim.cons' hnil_u1))
        have hg1 : ComputableInPolyTime (fun n => ((false, simStart n, [0]) : GateCode))
            encUnary encGateCode :=
          hfalse1.prod (hsim.prod (hzero1.cons' hnil_u1))
        convert hg0.cons' (hg1.cons' (hg0.cons' hnil_gc1)) using 1
        funext n
        simp [swapCodes, swapWireCodes]
      change ComputableInPolyTime (fun n =>
        polyMultiBitWriterCodes n (M n) n (blkStart n) (circOf n) ++
          ((List.range (M n)).map fun j => (false, simStart n + j, [n + j])) ++
          ((F.gates (M n)).map (shift (simStart n)) ++ swapCodes (simStart n)))
        encUnary (encList encGateCode)
      exact (hw.listAppend' hcp).listAppend' (hmap.listAppend' hswap)
    le_width n := by dsimp [totalW, simStart, blkStart]; omega
    width_pos n := by have := F.width_pos (M n); dsimp [totalW]; omega
    wellFormed n g hg := by
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact (isClassical_polyMultiBitWriterCodes (N := totalW n) (inLen := n) (outLen := M n)
            (outStart := n) (blkStart := blkStart n) le_rfl le_rfl
            (by dsimp [totalW, simStart]; omega) g hg).2
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have hj' := List.mem_range.mp hj
          have hMle := F.le_width (M n)
          refine ⟨by simp, by simp [simStart, blkStart]; omega,
            by simp [totalW, simStart, blkStart]; omega⟩
      · rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
          exact (F.wellFormed (M n) g₀ hg₀).shift (by dsimp [totalW]; omega)
        · exact (isClassical_swapCodes (N := totalW n) (a := simStart n)
            (by dsimp [simStart, blkStart, M]; omega)
            (by have := F.width_pos (M n); dsimp [totalW]; omega) g hg).2
  }
  refine ⟨G, fun x => ?_⟩
  set n := x.length
  have hGacc : G.acceptProb x = F.acceptProb (encCNF (rPad x)) := by
    have hMlen : (encCNF (rPad x)).length = M n := hrPad_len x
    dsimp only [UniformCircuitFamily.acceptProb]
    rw [show x.length = n from rfl, hMlen]
    dsimp only [G, Quantum.acceptProb]
    rw [Circuit.run, Circuit.run]
    set pre := polyMultiBitWriterCodes n (M n) n (blkStart n) (circOf n) ++
      ((List.range (M n)).map fun j => (false, simStart n + j, [n + j]))
    have hpre : IsClassical (totalW n) pre := by
      refine IsClassical.append.mpr ⟨?_, fun g hg => ?_⟩
      · exact isClassical_polyMultiBitWriterCodes (N := totalW n) (inLen := n) (outLen := M n)
          (outStart := n) (blkStart := blkStart n) le_rfl le_rfl
          (by dsimp [totalW, simStart]; omega)
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hj' := List.mem_range.mp hj
        have hMle := F.le_width (M n)
        exact ⟨rfl, by simp, by simp [simStart, blkStart]; omega,
          by simp [totalW, simStart, blkStart]; omega⟩
    have hmps := measureProb_prep_shift_swap (N := totalW n) (w := F.width (M n))
      (o := simStart n) hpre (F.wellFormed (M n)) (by dsimp [simStart, blkStart, M]; omega)
      (F.width_pos (M n)) (by dsimp [totalW]; omega) (inputState (totalW n) x)
    rw [hmps]
    congr 3
    funext p
    have hp_lt : simStart n + p.1 < totalW n := by
      have := F.le_width (M n); dsimp [totalW]; omega
    have hbe_p : (blockEmb (simStart n) (by dsimp [totalW]; omega :
        simStart n + F.width (M n) ≤ totalW n) p : Fin (totalW n)) =
        ⟨simStart n + p.1, hp_lt⟩ := by
      ext
      rw [blockEmb_apply_val]
      dsimp
      omega
    rw [Function.comp_apply, hbe_p,
      ← readBit_of_lt (classicalRun pre (inputState (totalW n) x)) hp_lt]
    dsimp only [pre]
    rw [classicalRun_append]
    set Y_wr := classicalRun (polyMultiBitWriterCodes n (M n) n (blkStart n) (circOf n))
      (inputState (totalW n) x)
    have hwr := readBit_classicalRun_polyMultiBitWriterCodes (N := totalW n) (inLen := n)
      (outLen := M n) (outStart := n) (blkStart := blkStart n) (c := circOf n) le_rfl le_rfl
      (by dsimp [totalW, simStart]; omega) (x := x) rfl
      (fun i hi => readBit_inputState (by dsimp [totalW, simStart, blkStart]; omega) i)
      (fun q hq => readBit_inputState_of_le (by omega))
    rcases hwr with ⟨_, hwr_out, hwr_hi⟩
    have hcp_mem {j : ℕ} (hj : j < M n) :
        readBit (classicalRun ((List.range (M n)).map fun j => (false, simStart n + j, [n + j]))
          Y_wr) (simStart n + j) = (readBit Y_wr (simStart n + j) ^^ readBit Y_wr (n + j)) := by
      have hm := readBit_classicalRun_of_mem (m := totalW n)
        (gs := (List.range (M n)).map fun j => (false, simStart n + j, [n + j]))
        (fun g hg => by
          obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg
          have hj'' := List.mem_range.mp hj'
          have := F.le_width (M n)
          simp [totalW, simStart, blkStart]; omega)
        (by
          rw [show ((List.range (M n)).map fun j =>
              ((false, simStart n + j, [n + j]) : GateCode)).map target =
              (List.range (M n)).map (fun j => simStart n + j) by simp [GateCode.target]]
          exact List.nodup_range.map (fun _ _ h => by omega))
        (fun g hg g' hg' => by
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hg
          obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hg'
          have hj₁' := List.mem_range.mp hj₁
          have hj₂' := List.mem_range.mp hj₂
          simp [GateCode.target, GateCode.controls, simStart, blkStart]; omega)
        Y_wr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      simpa [GateCode.target, GateCode.controls] using hm
    by_cases hp : p.1 < M n
    · rw [hcp_mem hp, hwr_hi (simStart n + p.1) (by dsimp [simStart]; omega), Bool.false_xor,
        hwr_out p.1 hp]
      have heval_bit :
          Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector (M n) p.1))
            (circOf n).1 ((circOf n).2.getD 0 0) =
            (encCNF (rPad x)).getD p.1 false := by
        have hlenS : (encPair encBits encBits (x, bitSelector (M n) p.1)).length =
            2 * n + 1 + M n := by
          simp [encPair_apply, encBits_apply, length_frame, length_bitSelector hp.le, n]
        have hcount : (bitSelector (M n) p.1).count true = p.1 := count_true_bitSelector (M n) p.1
        have hce' := hcirc_correct (x, bitSelector (M n) p.1)
        rw [Circuits.Circuit.eval_eq_evalOutput] at hce'
        have hlist :
            List.ofFn (fun i : Fin (encPair encBits encBits (x, bitSelector (M n) p.1)).length =>
              (encPair encBits encBits (x, bitSelector (M n) p.1))[i]) =
              encPair encBits encBits (x, bitSelector (M n) p.1) := by
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
          simp
        rw [hlist] at hce'
        have hswap_len : ∀ (k : ℕ) (hk : k = 2 * n + 1 + M n),
            Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector (M n) p.1))
              (circuits k).code.1 ((circuits k).outputs 0).toNat =
            Circuits.Boolean.evalOutput (encPair encBits encBits (x, bitSelector (M n) p.1))
              (circOf n).1 ((circOf n).2.getD 0 0) := by
          rintro k rfl
          simp [circOf, Circuits.Circuit.code]
        rw [hswap_len _ hlenS] at hce'
        simpa [evalBit, hcount] using hce'
      rw [heval_bit]
      rfl
    · have hp_ge : (encCNF (rPad x)).length ≤ p.1 := by rw [hMlen]; exact not_lt.mp hp
      rw [readBit_classicalRun_of_forall_ne (fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have := List.mem_range.mp hj
          simp [GateCode.target]; omega),
        hwr_hi (simStart n + p.1) (by dsimp [simStart]; omega)]
      dsimp only [Quantum.inputState]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp_ge]
      rfl
  constructor
  · intro hx
    rw [encBits_apply, hGacc]
    exact (hF (rPad x)).1 ((hrPad_iff x).mp hx)
  · intro hx
    rw [encBits_apply, hGacc]
    exact (hF (rPad x)).2 (mt (hrPad_iff x).mpr hx)

/-- Contrapositive of `SAT_mem_BQP_implies_NP_subset_BQP`. -/
theorem not_NP_subset_BQP_implies_SAT_not_mem_BQP (hNP : ¬ NP encBits ⊆ BQP encBits) :
    SAT ∉ BQP encCNF :=
  fun h => hNP (SAT_mem_BQP_implies_NP_subset_BQP h)

/-- Equation lemma for `tautClause`. -/
theorem tautClause_eq : tautClause = [(0, true), (0, false)] := rfl

/-- Equation lemma for `tautClauseExt`. -/
theorem tautClauseExt_eq (m : ℕ) :
    tautClauseExt m = tautClause ++ List.replicate m (0, false) := rfl

/-- Equation lemma for `padCNFTo`. -/
theorem padCNFTo_eq (φ : CNF ℕ) (target : ℕ) :
    padCNFTo φ target =
      if (encCNF φ).length + 231 ≤ target then
        let gap := target - 21 - (encCNF φ).length
        let k := gap % 10
        let m := (gap - 21 * k) / 10
        List.replicate k tautClause ++ (tautClauseExt m :: φ)
      else φ := rfl

/-- Equation lemma for `bitSelector`. -/
theorem bitSelector_eq (m j : ℕ) :
    bitSelector m j = List.replicate j true ++ List.replicate (m - j) false := rfl

/-- Equation lemma for `bitWriterStep`. -/
theorem bitWriterStep_eq (inLen outLen outStart blkStart j : ℕ)
    (c : List (Circuits.Boolean.Op × List ℕ) × List ℕ) :
    bitWriterStep inLen outLen outStart blkStart j c =
      let S := 2 * inLen + 1 + outLen
      let selNot := (List.range j).map fun r => (false, blkStart + 2 * inLen + 1 + r, [])
      let fwd := NPVerifier.frameCodes inLen 0 blkStart ++ selNot ++
        (Reversible.codes S (S + c.1.length) c.1).map (shift blkStart)
      let outW := blkStart + Reversible.outQubit (S + c.1.length) (c.2.getD 0 0)
      fwd ++ [(false, outStart + j, [outW])] ++ fwd.reverse := rfl

end Papers.arxiv_2510_01953

