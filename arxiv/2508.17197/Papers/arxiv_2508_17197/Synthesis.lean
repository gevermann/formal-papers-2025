module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Lvzhou Li, "Optimal Circuit
   Size for Fixed-Hamming-Weight Quantum States Preparation", arXiv:2508.17197,
   https://arxiv.org/abs/2508.17197. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17197.SubtreeSynthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Root Synthesis and Complete HW-`k` State Preparation Circuit (`arXiv:2508.17197`, §3, Algorithm 2)

This module completes the formalization of Algorithm 2 of
`arXiv:2508.17197`: the `k`-gate initialization loop (`initXRange`), root synthesis
(`statePrepRoot`, lines 4–21), exact boundary circuits for `k = 0` and `k = n` (`n ≥ 1`), and
the unified circuit `hwkCircuit`, proving gate-set membership in `hwkGateSet`, exact size bounds
(`≤ 10 * choose n k + k` for all `1 ≤ n, k ≤ n`, and `≤ 11 * choose n k` for `k < n`), and exact
preparation of `|ψ⟩ ⊗ |0^{n - 3}⟩`.

## Main definitions

* `Papers.arxiv_2508_17197.initXRange`: `X`-gate initialization on a contiguous working block.
* `Papers.arxiv_2508_17197.statePrepRoot`: Algorithm 2 root and recursive synthesis (`0 < k < n`).
* `Papers.arxiv_2508_17197.zeroWeightCircuit`, `fullWeightCircuit`: exact-phase boundary
  circuits for `k = 0` and `k = n` (`n ≥ 1`).
* `Papers.arxiv_2508_17197.hwkCircuit`: complete HW-`k` state-preparation circuit.

## Main results

* `Papers.arxiv_2508_17197.isOver_hwkCircuit`: every gate lies in `hwkGateSet`.
* `Papers.arxiv_2508_17197.length_hwkCircuit_le`: for `1 ≤ n` and `k ≤ n`,
  `(hwkCircuit n k ψ).length ≤ 10 * n.choose k + k`.
* `Papers.arxiv_2508_17197.length_hwkCircuit_le_of_lt`: for `k < n`,
  `(hwkCircuit n k ψ).length ≤ 11 * n.choose k`.
* `Papers.arxiv_2508_17197.run_hwkCircuit`: exact preparation of `|ψ⟩ ⊗ |0^{n - 3}⟩`.
-/

public section

namespace Papers.arxiv_2508_17197

open Cslib Cslib.Quantum Finset

/-! ### Initialization circuit and root synthesis (Algorithm 2, lines 4–21) -/

/-- Circuit applying `X` gates to working wires `lo, lo + 1, …, lo + m - 1` (`lo + m ≤ n`). -/
noncomputable def initXRange (n lo : ℕ) : (m : ℕ) → lo + m ≤ n → Circuit (totalQubits n)
  | 0, _ => []
  | m + 1, h => placeX (workWire n lo (by omega)) :: initXRange n (lo + 1) m (by omega)

/-- `initXRange n lo m h` has exactly `m` gates. -/
theorem length_initXRange (n lo m : ℕ) (h : lo + m ≤ n) :
    (initXRange n lo m h).length = m := by
  induction m generalizing lo with
  | zero => rfl
  | succ m ih => simp [initXRange, ih]

/-- Every gate in `initXRange` lies in `hwkGateSet`. -/
theorem isOver_initXRange (n lo m : ℕ) (h : lo + m ≤ n) :
    Circuit.IsOver hwkGateSet (initXRange n lo m h) := by
  induction m generalizing lo with
  | zero => intro g hg; cases hg
  | succ m ih =>
    intro g hg
    simp only [initXRange, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · exact placeX_mem_hwkGateSet _
    · exact ih (lo + 1) (by omega) g hmem

/-- Running `initXRange n lo m h` on `|x⟩` flips bits `lo, …, lo + m - 1` and preserves all
other bits. -/
theorem eval_initXRange_ket (n lo m : ℕ) (h : lo + m ≤ n) (x : Fin (totalQubits n) → Bool) :
    Circuit.eval (initXRange n lo m h) (ket x) =
      ket (fun q => if lo ≤ q.val ∧ q.val < lo + m then !x q else x q) := by
  induction m generalizing lo x with
  | zero =>
    simp only [initXRange, Circuit.eval_nil]
    congr 1
    funext q
    rw [ite_eq_right (by omega)]
  | succ m ih =>
    simp only [initXRange, Circuit.eval_cons, eval_placeX_ket]
    rw [ih (lo + 1) (by omega)]
    congr 1
    funext q
    by_cases hq : q = workWire n lo (by omega)
    · subst hq
      have h1 : ¬ (lo + 1 ≤ (workWire n lo (by omega)).val ∧
          (workWire n lo (by omega)).val < lo + 1 + m) := by simp
      have h2 : lo ≤ (workWire n lo (by omega)).val ∧
          (workWire n lo (by omega)).val < lo + (m + 1) := by simp
      rw [ite_eq_right h1, ite_eq_left h2, Function.update_self]
    · have hqv : q.val ≠ lo := fun h' => hq (Fin.ext (by rw [workWire_val]; exact h'))
      rw [Function.update_of_ne hq]
      by_cases hrange : lo + 1 ≤ q.val ∧ q.val < lo + 1 + m
      · rw [ite_eq_left hrange, ite_eq_left (by omega)]
      · rw [ite_eq_right hrange, ite_eq_right (by omega)]

/-- Root circuit `StatePrep(root)` preceded by the `k` initial `X` gates for `0 < k < n`
(`arXiv:2508.17197`, Algorithm 2, lines 4–21). -/
noncomputable def statePrepRoot {n : ℕ} (k : ℕ) (hk0 : 0 < k) (hkn : k < n) (ψ : Qubits n) :
    Circuit (totalQubits n) :=
  let init := initXRange n (n - k) k (by omega)
  let qn := workWire n (n - 1) (by omega)
  let qf := workWire n (n - k - 1) (by omega)
  let hnf : qn ≠ qf := workWire_ne_of_ne _ _ (by omega)
  let suf₀ : Fin n → Bool := Function.update (fun _ => false) ⟨n - 1, by omega⟩ false
  let suf₁ : Fin n → Bool := Function.update (fun _ => false) ⟨n - 1, by omega⟩ true
  let p₀ := nodeAmp ψ k (n - 1) k suf₀
  let p₁ := nodeAmp ψ k (n - 1) (k - 1) suf₁
  let ang := splitAngles p₀ p₁
  let step1 : Circuit (totalQubits n) :=
    circuitU3 ang.1 ang.2.1 ang.2.2 qn ++
      [placeX qn, placeCNOT qn qf hnf, placeX qn]
  let leftPart : Circuit (totalQubits n) :=
    if k < n - 1 then
      [placeX qn] ++ statePrepSub k ψ (n - 1) k suf₀ ++ [placeX qn]
    else
      []
  let rightPart : Circuit (totalQubits n) :=
    if 1 < k then
      statePrepSub k ψ (n - 1) (k - 1) suf₁
    else
      []
  init ++ step1 ++ leftPart ++ rightPart

/-- Every gate in `statePrepRoot` belongs to `hwkGateSet`. -/
theorem isOver_statePrepRoot {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (ψ : Qubits n) :
    Circuit.IsOver hwkGateSet (statePrepRoot k hk0 hkn ψ) := by
  unfold statePrepRoot
  refine isOver_append
    (isOver_append (isOver_append (isOver_initXRange _ _ _ _) ?_) ?_) ?_
  · refine isOver_append (isOver_circuitU3 _ _ _ _) ?_
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact placeX_mem_hwkGateSet _
    · exact placeCNOT_mem_hwkGateSet ..
    · exact placeX_mem_hwkGateSet _
  · split_ifs
    · refine isOver_append (isOver_append ?_ (isOver_statePrepSub _ _ _ _ _)) ?_
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; exact placeX_mem_hwkGateSet _
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; exact placeX_mem_hwkGateSet _
    · intro g hg; cases hg
  · split_ifs
    · exact isOver_statePrepSub _ _ _ _ _
    · intro g hg; cases hg

/-- Exact size bound for `statePrepRoot`: at most `10 * choose n k + k` gates (in fact at most
`10 * choose n k + k - 14`). -/
theorem length_statePrepRoot_le {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (ψ : Qubits n) :
    (statePrepRoot k hk0 hkn ψ).length + 14 ≤ 10 * Nat.choose n k + k := by
  unfold statePrepRoot
  simp only [List.length_append, length_initXRange, length_circuitU3, List.length_cons,
    List.length_nil]
  have hleft :
      (if k < n - 1 then
        [placeX (workWire n (n - 1) (by omega))] ++
          statePrepSub k ψ (n - 1) k (Function.update (fun _ => false) ⟨n - 1, by omega⟩ false) ++
          [placeX (workWire n (n - 1) (by omega))]
      else []).length + 10 ≤ 10 * Nat.choose (n - 1) k := by
    split_ifs with hl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have hsub := length_statePrepSub_add_le k ψ (n - 1) k
        (Function.update (fun _ => false) ⟨n - 1, by omega⟩ false)
        (by omega) (by omega) hk0 hl
      omega
    · have heq : k = n - 1 := by omega
      rw [heq, Nat.choose_self]
      simp
  have hright :
      (if 1 < k then
        statePrepSub k ψ (n - 1) (k - 1)
          (Function.update (fun _ => false) ⟨n - 1, by omega⟩ true)
      else []).length + 10 ≤ 10 * Nat.choose (n - 1) (k - 1) := by
    split_ifs with hr
    · have hsub := length_statePrepSub_add_le k ψ (n - 1) (k - 1)
        (Function.update (fun _ => false) ⟨n - 1, by omega⟩ true)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have heq : k = 1 := by omega
      rw [heq, Nat.sub_self, Nat.choose_zero_right]
      simp
  have hchoose : Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Nat.choose_succ_succ m j
  rw [hchoose]
  omega

/-- Correctness of `statePrepRoot` (`0 < k < n`): running `statePrepRoot k hk0 hkn ψ` on
`|0^{n + (n - 3)}⟩` prepares `|ψ⟩ ⊗ |0^{n - 3}⟩` exactly. -/
theorem run_statePrepRoot {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {ψ : Qubits n}
    (hψ : IsHWState k ψ) :
    Circuit.run (statePrepRoot k hk0 hkn ψ) (fun _ => false) =
      embedState (workEmb n) (fun _ => false) ψ := by
  unfold Circuit.run statePrepRoot
  set qn := workWire n (n - 1) (by omega)
  set qf := workWire n (n - k - 1) (by omega)
  have hnf : qn ≠ qf := workWire_ne_of_ne _ _ (by omega)
  set suf₀ : Fin n → Bool := Function.update (fun _ => false) ⟨n - 1, by omega⟩ false
  set suf₁ : Fin n → Bool := Function.update (fun _ => false) ⟨n - 1, by omega⟩ true
  set p₀ := nodeAmp ψ k (n - 1) k suf₀
  set p₁ := nodeAmp ψ k (n - 1) (k - 1) suf₁
  set ang := splitAngles p₀ p₁
  have hn_eq : n - 1 + 1 = n := by omega
  have h0_wt : k + sufWeight (n - 1) suf₀ = k := by
    have h1 := sufWeight_update_false (p := n - 1) (by omega) (fun _ : Fin n => false)
    rw [hn_eq, sufWeight_length] at h1
    rw [h1, add_zero]
  have h1_wt : (k - 1) + sufWeight (n - 1) suf₁ = k := by
    have h1 := sufWeight_update_true (p := n - 1) (by omega) (fun _ : Fin n => false)
    rw [hn_eq, sufWeight_length] at h1
    rw [h1]; omega
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, eval_initXRange_ket]
  set x₀ : Fin (totalQubits n) → Bool :=
    fun q => if n - k ≤ q.val ∧ q.val < n - k + k then true else false
  have hx₀_eq : (fun q : Fin (totalQubits n) =>
      if n - k ≤ q.val ∧ q.val < n - k + k then !false else false) = x₀ := rfl
  rw [hx₀_eq]
  have hx₀_n : x₀ qn = true := by simp [x₀, qn]; omega
  have hx₀_f : x₀ qf = false := by simp [x₀, qf]; omega
  have hx₀_anc : ∀ q : Fin (totalQubits n), n ≤ q.val → x₀ q = false := fun q hq => by
    simp [x₀]; omega
  have hx₀_ancZero : ancZeroBelow n (n - 1) x₀ :=
    ancZeroBelow_iff.mpr fun j h3 _ hjn => hx₀_anc (ancWire n j h3 hjn) (by simp)
  set xL : Fin (totalQubits n) → Bool :=
    Function.update (Function.update x₀ qn false) qf true
  -- Step 1: U3 + X-CNOT-X splits |x₀⟩ into p₀ |xL⟩ + p₁ |x₀⟩
  have hnorm_split : Real.sqrt (‖p₀‖ ^ 2 + ‖p₁‖ ^ 2) = 1 := by
    have hs := sqrt_split_eq_nodeAmp (n := n) (k := k) (p := n - 1) (ℓ := k) (ψ := ψ)
      (suf := fun _ => false) (by omega) hk0 (by omega) (by rw [hn_eq, sufWeight_length, add_zero])
    have hrhs : nodeAmp ψ k (n - 1 + 1) k (fun _ => false) = 1 := by
      rw [nodeAmp_internal ψ _ hk0 (by omega), hn_eq, suffixStrings_length,
        hψ.sum_norm_sq_weightLayer, Real.sqrt_one, Complex.ofReal_one]
    rw [hrhs] at hs
    exact_mod_cast hs
  have hstep1 :
      Circuit.eval
        (circuitU3 ang.1 ang.2.1 ang.2.2 qn ++ [placeX qn, placeCNOT qn qf hnf, placeX qn])
        (ket x₀) = p₀ • ket xL + p₁ • ket x₀ := by
    rw [Circuit.eval_append, eval_circuitU3_ket_true _ _ _ qn hx₀_n, map_add, map_smul, map_smul]
    have ⟨hs0, hs1⟩ := splitAngles_spec p₀ p₁
    rw [hnorm_split, Complex.ofReal_one, one_mul] at hs0 hs1
    rw [hs0, hs1]
    have hL : Circuit.eval [placeX qn, placeCNOT qn qf hnf, placeX qn]
        (ket (Function.update x₀ qn false)) = ket xL := by
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeCNOT_ket,
        Function.update_self, Bool.not_false, Function.update_idem]
      have hf0 : Function.update x₀ qn true qf = false := by
        rw [Function.update_of_ne hnf.symm]; exact hx₀_f
      rw [hf0]
      simp only [Bool.false_xor]
      congr 1
      funext q
      by_cases hqn : q = qn
      · subst hqn; simp [xL, hnf]
      · by_cases hqf : q = qf
        · subst hqf; simp [xL, hqn]
        · simp [xL, hqn, hqf]
    have hR : Circuit.eval [placeX qn, placeCNOT qn qf hnf, placeX qn] (ket x₀) = ket x₀ := by
      simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeCNOT_ket, hx₀_n,
        Bool.not_true, Function.update_self, Bool.xor_false, Function.update_eq_self,
        Bool.not_false, Function.update_idem]
      congr 1
      funext q
      by_cases hqn : q = qn
      · subst hqn; simp [hx₀_n]
      · simp [hqn]
    rw [hL, hR]
  rw [hstep1]
  have hxL_n : xL qn = false := by simp [xL, Function.update_of_ne hnf]
  have hxL_pref : ∀ j : Fin n, j.val < n - 1 →
      xL (workWire n j.val j.isLt) = decide (n - 1 - k ≤ j.val) := by
    intro j hj
    by_cases hjf : j.val = n - k - 1
    · have hjeq : workWire n j.val j.isLt = qf := Fin.ext (by simp [qf, hjf])
      rw [hjeq]; simp [xL]; omega
    · have hjne_f : workWire n j.val j.isLt ≠ qf := workWire_ne_of_ne _ _ hjf
      have hjne_n : workWire n j.val j.isLt ≠ qn := workWire_ne_of_ne _ _ (by omega)
      simp only [xL, Function.update_of_ne hjne_f, Function.update_of_ne hjne_n, x₀, workWire_val]
      by_cases hle : n - 1 - k ≤ j.val
      · rw [ite_eq_left (by omega), decide_eq_true hle]
      · rw [ite_eq_right (by omega), decide_eq_false hle]
  -- Step 2: left child
  have hstep2 :
      Circuit.eval
        (if k < n - 1 then
          [placeX qn] ++ statePrepSub k ψ (n - 1) k suf₀ ++ [placeX qn]
        else []) (p₀ • ket xL + p₁ • ket x₀) =
      (∑ y ∈ suffixStrings k (n - 1) suf₀,
        ψ.ofLp y • ket (replacePrefix x₀ n y)) + p₁ • ket x₀ := by
    split_ifs with hl
    · rw [map_add, map_smul, map_smul]
      congr 1
      · rw [Circuit.eval_append, Circuit.eval_append, ← map_smul]
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, hxL_n, Bool.not_false]
        set xL1 := Function.update xL qn true
        have hxL1_c : xL1 (ctrlWire n (n - 1) (by omega) (by omega)) = true := by
          rw [ctrlWire_eq_workWire_top (by omega)]
          exact Function.update_self qn true xL
        have hxL1_anc : ancZeroBelow n (n - 1) xL1 :=
          ancZeroBelow_update_work _ _
            (ancZeroBelow_update_work _ _ (ancZeroBelow_update_work _ _ hx₀_ancZero))
        have hxL1_pref : ∀ j : Fin n, j.val < n - 1 →
            xL1 (workWire n j.val j.isLt) = decide (n - 1 - k ≤ j.val) := by
          intro j hj
          have hne : workWire n j.val j.isLt ≠ qn := workWire_ne_of_ne _ _ (by omega)
          dsimp only [xL1]
          rw [Function.update_of_ne hne]
          exact hxL_pref j hj
        have hsub := eval_statePrepSub_on k ψ (n - 1) k suf₀ (by omega) (by omega) hk0 hl h0_wt
          hxL1_c hxL1_anc hxL1_pref
        rw [show p₀ = nodeAmp ψ k (n - 1) k suf₀ from rfl, hsub, map_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [map_smul]
        congr 1
        rw [eval_placeX_ket]
        have hy_n : y ⟨n - 1, by omega⟩ = false := by
          simpa [suf₀] using (mem_suffixStrings.mp hy).2 ⟨n - 1, by omega⟩ (le_refl _)
        have hrqn : replacePrefix xL1 (n - 1) y qn = true := by
          rw [replacePrefix_of_ge xL1 y (by simp [qn])]
          exact Function.update_self qn true xL
        rw [hrqn, Bool.not_true]
        congr 1
        funext q
        by_cases hqn' : q = qn
        · subst hqn'
          rw [Function.update_self, replacePrefix_work_of_lt (le_refl n) x₀ y (by omega), hy_n]
        · rw [Function.update_of_ne hqn']
          have hqv_ne : q.val ≠ n - 1 := fun h => hqn' (Fin.ext (by rw [workWire_val]; exact h))
          by_cases hlt : q.val < n - 1
          · have hqn_lt : q.val < n := by omega
            have hqeq : q = workWire n q.val hqn_lt := Fin.ext (by rw [workWire_val])
            rw [hqeq, replacePrefix_work_of_lt (by omega) xL1 y hlt,
              replacePrefix_work_of_lt (le_refl n) x₀ y hqn_lt]
          · rw [replacePrefix_of_ge xL1 y (by omega), replacePrefix_of_ge x₀ y (by omega)]
            have hqf' : q ≠ qf := fun h => by
              have := congrArg Fin.val h; simp [qf] at this; omega
            simp [xL1, xL, Function.update_of_ne hqn', Function.update_of_ne hqf']
      · congr 1
        rw [Circuit.eval_append, Circuit.eval_append]
        simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, hx₀_n, Bool.not_true]
        have hc0 : Function.update x₀ qn false
            (ctrlWire n (n - 1) (by omega) (by omega)) = false := by
          rw [ctrlWire_eq_workWire_top (by omega)]
          exact Function.update_self qn false x₀
        have hanc' : ancZeroBelow n (n - 1) (Function.update x₀ qn false) :=
          ancZeroBelow_update_work _ _ hx₀_ancZero
        rw [eval_statePrepSub_off k ψ (n - 1) k suf₀ (by omega) (by omega) hc0 hanc',
          eval_placeX_ket, Function.update_self, Bool.not_false, Function.update_idem]
        congr 1
        funext q
        by_cases hqn' : q = qn
        · subst hqn'; simp [hx₀_n]
        · simp [hqn']
    · rw [Circuit.eval_nil]
      congr 1
      have hkeq : k = n - 1 := by omega
      rw [hkeq] at h0_wt ⊢
      rw [suffixStrings_eq_singleton_self (by omega) h0_wt, Finset.sum_singleton]
      have hp0_eq : p₀ = ψ.ofLp (nodeString (n - 1) (n - 1) suf₀) := by
        unfold p₀
        rw [hkeq, nodeAmp_leaf ψ suf₀ (by omega)]
      rw [hp0_eq]
      congr 2
      funext q
      by_cases hlt : q.val < n
      · have hqeq : q = workWire n q.val hlt := Fin.ext (by rw [workWire_val])
        rw [hqeq, replacePrefix_work_of_lt (le_refl n) x₀ _ hlt]
        by_cases hqn : q.val = n - 1
        · have hqt' : workWire n q.val hlt = qn := Fin.ext (by simp [qn, hqn])
          rw [hqt', hxL_n]
          rw [nodeString_of_ge suf₀ (by dsimp; omega)]
          have hfin : (⟨q.val, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hqn
          rw [hfin]; simp [suf₀]
        · have h1 := hxL_pref ⟨q.val, hlt⟩ (by dsimp; omega)
          rw [hkeq] at h1
          rw [h1, nodeString_of_lt suf₀ (by dsimp; omega)]
      · rw [replacePrefix_of_ge x₀ _ (by omega)]
        have hqn' : q ≠ qn := fun h => by have := congrArg Fin.val h; simp [qn] at this; omega
        have hqf' : q ≠ qf := fun h => by have := congrArg Fin.val h; simp [qf] at this; omega
        simp [xL, Function.update_of_ne hqf', Function.update_of_ne hqn']
  rw [hstep2]
  -- Step 3: right child
  have hstep3 :
      Circuit.eval
        (if 1 < k then statePrepSub k ψ (n - 1) (k - 1) suf₁ else [])
        ((∑ y ∈ suffixStrings k (n - 1) suf₀, ψ.ofLp y • ket (replacePrefix x₀ n y)) +
          p₁ • ket x₀) =
      (∑ y ∈ suffixStrings k (n - 1) suf₀, ψ.ofLp y • ket (replacePrefix x₀ n y)) +
        ∑ y ∈ suffixStrings k (n - 1) suf₁, ψ.ofLp y • ket (replacePrefix x₀ n y) := by
    split_ifs with hr
    · rw [map_add, map_sum, map_smul]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [map_smul]
        congr 1
        have hy_n : y ⟨n - 1, by omega⟩ = false := by
          simpa [suf₀] using (mem_suffixStrings.mp hy).2 ⟨n - 1, by omega⟩ (le_refl _)
        have hc0 : replacePrefix x₀ n y
            (ctrlWire n (n - 1) (by omega) (by omega)) = false := by
          rw [ctrlWire_eq_workWire_top (by omega),
            replacePrefix_work_of_lt (le_refl n) x₀ y (by omega), hy_n]
        have hanc' : ancZeroBelow n (n - 1) (replacePrefix x₀ n y) :=
          ancZeroBelow_iff.mpr fun a ha3 _ han => by
            rw [replacePrefix_of_ge x₀ y (by simp)]
            exact hx₀_anc (ancWire n a ha3 han) (by simp)
        exact eval_statePrepSub_off k ψ (n - 1) (k - 1) suf₁ (by omega) (by omega) hc0 hanc'
      · have hx₀_c : x₀ (ctrlWire n (n - 1) (by omega) (by omega)) = true := by
          rw [ctrlWire_eq_workWire_top (by omega)]; exact hx₀_n
        have hx₀_pref : ∀ j : Fin n, j.val < n - 1 →
            x₀ (workWire n j.val j.isLt) = decide (n - 1 - (k - 1) ≤ j.val) := by
          intro j hj
          simp only [x₀, workWire_val]
          by_cases hle : n - 1 - (k - 1) ≤ j.val
          · rw [ite_eq_left (by omega), decide_eq_true hle]
          · rw [ite_eq_right (by omega), decide_eq_false hle]
        have hsub := eval_statePrepSub_on k ψ (n - 1) (k - 1) suf₁ (by omega) (by omega)
          (by omega) (by omega) h1_wt hx₀_c hx₀_ancZero hx₀_pref
        rw [show p₁ = nodeAmp ψ k (n - 1) (k - 1) suf₁ from rfl, hsub]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_n : y ⟨n - 1, by omega⟩ = true := by
          simpa [suf₁] using (mem_suffixStrings.mp hy).2 ⟨n - 1, by omega⟩ (le_refl _)
        have hrep : replacePrefix x₀ (n - 1) y = replacePrefix x₀ n y := by
          have := replacePrefix_eq_succ_of_bit (p := n - 1) (by omega) x₀ y (by rw [hx₀_n, hy_n])
          simpa [hn_eq] using this
        rw [hrep]
    · rw [Circuit.eval_nil]
      congr 1
      have hkeq : k = 1 := by omega
      rw [hkeq, Nat.sub_self, zero_add] at h1_wt
      rw [hkeq, suffixStrings_eq_singleton_zero (by omega) h1_wt, Finset.sum_singleton]
      have hp1_eq : p₁ = ψ.ofLp (nodeString (n - 1) 0 suf₁) := by
        unfold p₁
        rw [hkeq, Nat.sub_self, nodeAmp_leaf ψ suf₁ (by omega)]
      rw [hp1_eq]
      congr 2
      funext q
      by_cases hlt : q.val < n
      · have hqeq : q = workWire n q.val hlt := Fin.ext (by rw [workWire_val])
        rw [hqeq, replacePrefix_work_of_lt (le_refl n) x₀ _ hlt]
        by_cases hqn : q.val = n - 1
        · have hqt' : workWire n q.val hlt = qn := Fin.ext (by simp [qn, hqn])
          rw [hqt', hx₀_n, nodeString_of_ge suf₁ (by dsimp; omega)]
          have hfin : (⟨q.val, hlt⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hqn
          rw [hfin]; simp [suf₁]
        · rw [nodeString_of_lt suf₁ (by dsimp; omega)]
          simp only [x₀, workWire_val, Nat.sub_zero]
          have h1 : ¬ (n - k ≤ q.val ∧ q.val < n - k + k) := by omega
          have h2 : ¬ n - 1 ≤ q.val := by omega
          rw [ite_eq_right h1, decide_eq_false h2]
      · rw [replacePrefix_of_ge x₀ _ (by omega)]
  rw [hstep3, ← Finset.sum_union (disjoint_suffixStrings_split (p := n - 1) (by omega) _),
    ← suffixStrings_succ_eq_union (p := n - 1) (by omega) _, hn_eq, suffixStrings_length]
  rw [embedState_eq_sum]
  have hzero_out : ∀ y : Fin n → Bool, y ∉ BitString.weightLayer n k →
      ψ.ofLp y • ket (glue (workEmb n) y (fun _ => false)) = 0 := by
    intro y hy
    have hne : BitString.weight y ≠ k := by simpa [BitString.mem_weightLayer] using hy
    rw [hψ.ofLp_eq_zero hne, zero_smul]
  rw [← Finset.sum_subset (Finset.subset_univ (BitString.weightLayer n k))
    (fun y _ hy => hzero_out y hy)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [replacePrefix_length_eq_glue hx₀_anc y]

/-! ### Boundary cases (`k = 0` and `k = n` for `n ≥ 1`) and unified circuit `hwkCircuit` -/

/-- `3`-gate circuit preparing `α |0^n⟩ ⊗ |0^{n-3}⟩` for `k = 0`, `n ≥ 1` with exact global
phase `α = ψ_{0^n}` via `X, R_z(arg α), X` on `q₁`. -/
noncomputable def zeroWeightCircuit {n : ℕ} (hn : 0 < n) (ψ : Qubits n) :
    Circuit (totalQubits n) :=
  let q0 := workWire n 0 hn
  [placeX q0, placeRz (Complex.arg (ψ.ofLp (fun _ => false))) q0, placeX q0]

/-- `(n + 1)`-gate circuit preparing `α |1^n⟩ ⊗ |0^{n-3}⟩` for `k = n ≥ 1` with exact global
phase `α = ψ_{1^n}` via `n` `X` gates followed by `R_z(arg α)` on `q₁`. -/
noncomputable def fullWeightCircuit {n : ℕ} (hn : 0 < n) (ψ : Qubits n) :
    Circuit (totalQubits n) :=
  initXRange n 0 n (by omega) ++
    [placeRz (Complex.arg (ψ.ofLp (fun _ => true))) (workWire n 0 hn)]

/-- Complete HW-`k` state-preparation circuit on `n + max(0, n - 3)` qubits for all `n, k : ℕ`
and `ψ : Qubits n`. -/
noncomputable def hwkCircuit (n k : ℕ) (ψ : Qubits n) : Circuit (totalQubits n) :=
  if hk0 : k = 0 then
    if hn : 0 < n then zeroWeightCircuit hn ψ else []
  else if hkn : k < n then
    statePrepRoot k (Nat.pos_of_ne_zero hk0) hkn ψ
  else if k = n then
    if hn : 0 < n then fullWeightCircuit hn ψ else []
  else
    []

/-- Every gate in `hwkCircuit n k ψ` belongs to `hwkGateSet` (`X`, `CNOT`, `Toffoli`, `R_y`,
`R_z`, controlled-`R_y`, controlled-`R_z`). -/
theorem isOver_hwkCircuit (n k : ℕ) (ψ : Qubits n) :
    Circuit.IsOver hwkGateSet (hwkCircuit n k ψ) := by
  unfold hwkCircuit
  split_ifs with hk0 hn hkn hkeq hn'
  · intro g hg
    simp only [zeroWeightCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact placeX_mem_hwkGateSet _
    · exact placeRz_mem_hwkGateSet ..
    · exact placeX_mem_hwkGateSet _
  · intro g hg; cases hg
  · exact isOver_statePrepRoot _ _ _
  · refine isOver_append (isOver_initXRange _ _ _ _) ?_
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg; exact placeRz_mem_hwkGateSet ..
  · intro g hg; cases hg
  · intro g hg; cases hg

/-- Gate count of `hwkCircuit n k ψ` for all `1 ≤ n` and `k ≤ n`: at most
`10 * choose n k + k` gates. -/
theorem length_hwkCircuit_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (ψ : Qubits n) :
    (hwkCircuit n k ψ).length ≤ 10 * Nat.choose n k + k := by
  unfold hwkCircuit
  split_ifs with hk0 hn' hkn hkeq hn''
  · subst hk0
    simp [zeroWeightCircuit]
  · omega
  · have h := length_statePrepRoot_le (Nat.pos_of_ne_zero hk0) hkn ψ
    omega
  · subst hkeq
    simp [fullWeightCircuit, length_initXRange]
  · omega
  · omega

/-- Gate count of `hwkCircuit n k ψ` for all `k < n`: at most `11 * choose n k` gates. -/
theorem length_hwkCircuit_le_of_lt {n k : ℕ} (hkn : k < n) (ψ : Qubits n) :
    (hwkCircuit n k ψ).length ≤ 11 * Nat.choose n k := by
  have h1 := length_hwkCircuit_le (by omega) (le_of_lt hkn) ψ
  by_cases hk0 : k = 0
  · subst hk0; simp at h1 ⊢; omega
  · have hle := le_choose_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hkn
    omega

/-- Exactness of `hwkCircuit n k ψ` for all `1 ≤ n` and any HW-`k` state `ψ` (`k ≤ n` is implied
by `IsHWState k ψ`): running the circuit on `|0^{n + (n - 3)}⟩` prepares `|ψ⟩ ⊗ |0^{n - 3}⟩` with
zero phase error. -/
theorem run_hwkCircuit {n k : ℕ} (hn : 1 ≤ n) {ψ : Qubits n} (hψ : IsHWState k ψ) :
    Circuit.run (hwkCircuit n k ψ) (fun _ => false) =
      embedState (workEmb n) (fun _ => false) ψ := by
  have hk : k ≤ n := hψ.le_length
  unfold hwkCircuit
  split_ifs with hk0 hn' hkn hkeq hn''
  · subst hk0
    unfold Circuit.run zeroWeightCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeX_ket, eval_placeRz_ket,
      Function.update_self, Bool.not_false, ↓reduceIte, map_smul, Bool.not_true,
      Function.update_idem]
    have hlayer : BitString.weightLayer n 0 = {fun _ : Fin n => false} := by
      rw [← suffixStrings_length 0 (fun _ => false),
        suffixStrings_eq_singleton_zero (le_refl n) (sufWeight_length _),
        nodeString_zero_allFalse]
    have hnorm0 : ‖ψ.ofLp (fun _ => false)‖ = 1 := by
      have hsq := hψ.sum_norm_sq_weightLayer
      rw [hlayer, Finset.sum_singleton] at hsq
      nlinarith [norm_nonneg (ψ.ofLp (fun _ => false))]
    have hexp : Complex.exp (Complex.I * (Complex.arg (ψ.ofLp (fun _ => false)) : ℂ)) =
        ψ.ofLp (fun _ => false) := by
      have h := Complex.norm_mul_exp_arg_mul_I (ψ.ofLp (fun _ => false))
      rw [hnorm0, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    rw [hexp, embedState_eq_sum]
    have hzero : ∀ y : Fin n → Bool, y ∉ BitString.weightLayer n 0 →
        ψ.ofLp y • ket (glue (workEmb n) y (fun _ => false)) = 0 := fun y hy => by
      have hne : BitString.weight y ≠ 0 := by simpa [BitString.mem_weightLayer] using hy
      rw [hψ.ofLp_eq_zero hne, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (BitString.weightLayer n 0))
        (fun y _ hy => hzero y hy), hlayer, Finset.sum_singleton]
    congr 2
    funext q
    by_cases hq : q = workWire n 0 hn'
    · subst hq
      have h0 : workWire n 0 hn' = workEmb n ⟨0, hn'⟩ := (workEmb_apply n ⟨0, hn'⟩).symm
      rw [h0, Function.update_self, glue_apply_emb]
    · rw [Function.update_of_ne hq]
      by_cases hqn : q.val < n
      · have h0 : q = workEmb n ⟨q.val, hqn⟩ := Fin.ext (by rw [workEmb_val])
        conv_rhs => rw [h0, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun i hi => by
          have hv : i.val = q.val := by
            have h' := congrArg Fin.val hi
            rw [workEmb_val] at h'
            exact h'
          omega)]
  · omega
  · exact run_statePrepRoot (Nat.pos_of_ne_zero hk0) hkn hψ
  · rcases hkeq with rfl
    unfold Circuit.run fullWeightCircuit
    rw [Circuit.eval_append, eval_initXRange_ket]
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_placeRz_ket, workWire_val, Nat.zero_le,
      zero_add, hn'', and_self, ↓reduceIte, Bool.not_false]
    have hlayer : BitString.weightLayer k k = {fun _ : Fin k => true} := by
      rw [← suffixStrings_length k (fun _ => false),
        suffixStrings_eq_singleton_self (le_refl k) (by simp), nodeString_self_allTrue]
    have hnorm1 : ‖ψ.ofLp (fun _ => true)‖ = 1 := by
      have hsq := hψ.sum_norm_sq_weightLayer
      rw [hlayer, Finset.sum_singleton] at hsq
      nlinarith [norm_nonneg (ψ.ofLp (fun _ => true))]
    have hexp : Complex.exp (Complex.I * (Complex.arg (ψ.ofLp (fun _ => true)) : ℂ)) =
        ψ.ofLp (fun _ => true) := by
      have h := Complex.norm_mul_exp_arg_mul_I (ψ.ofLp (fun _ => true))
      rw [hnorm1, Complex.ofReal_one, one_mul, mul_comm] at h
      exact h
    rw [hexp, embedState_eq_sum]
    have hzero : ∀ y : Fin k → Bool, y ∉ BitString.weightLayer k k →
        ψ.ofLp y • ket (glue (workEmb k) y (fun _ => false)) = 0 := fun y hy => by
      have hne : BitString.weight y ≠ k := by simpa [BitString.mem_weightLayer] using hy
      rw [hψ.ofLp_eq_zero hne, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ (BitString.weightLayer k k))
        (fun y _ hy => hzero y hy), hlayer, Finset.sum_singleton]
    congr 2
    funext q
    by_cases hqn : q.val < k
    · have h0 : q = workEmb k ⟨q.val, hqn⟩ := Fin.ext (by rw [workEmb_val])
      conv_rhs => rw [h0, glue_apply_emb]
      simp [hqn]
    · rw [ite_eq_right (by omega), glue_of_not _ _ _ (fun i hi => by
        have hv : i.val = q.val := by
          have h' := congrArg Fin.val hi
          rw [workEmb_val] at h'
          exact h'
        omega)]
  · omega
  · omega

end Papers.arxiv_2508_17197
