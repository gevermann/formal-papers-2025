module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CircuitDoubleCountDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stack-DFS Correctness for `circuitDCQM`

This module proves the stack-equipped DFS specification for `circuitDCQM`
(`CircuitDoubleCountDefs.lean`):

* `nodeBudget` / `nodeBudget_le` (`≤ 6 * 2 ^ (n / 2)`): exact per-subtree node and step budget
  for normal-form alternating circuits (`InNormalForm`).
* `proofTreeSum`: Fintype-independent finite sum over `ProofTree C u` with exact recurrences
  for leaves, unary/binary AND gates, and OR gates.
* `pushGate_run`, `popGate_run`, `popGate_empty_run`, `guessOr_run`: exact execution specs for
  `phase = 28, 30, 29`.
* `dfsNode_spec`: strong induction on `C.layer u` proving `BoundedExec` and
  `acceptCount (phase = 16, u, w0, stk) = proofTreeSum C u (fun t => K (w0 + t.weight w))`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ### 1. Subtree Node Budget & Proof-Tree Sums -/

section TreeBudgetAndSums

/-- Exact upper bound on the number of nodes in any proof tree rooted at a gate of layer `n` in
an alternating AND-first-layer normal-form circuit (`InNormalForm`). -/
@[expose] def nodeBudget : ℕ → ℕ
  | 0 => 1
  | n + 1 => if Even n then 2 * nodeBudget n + 1 else nodeBudget n + 1

theorem nodeBudget_zero : nodeBudget 0 = 1 := rfl

theorem nodeBudget_succ (n : ℕ) :
    nodeBudget (n + 1) = if Even n then 2 * nodeBudget n + 1 else nodeBudget n + 1 := rfl

theorem nodeBudget_pos (n : ℕ) : 1 ≤ nodeBudget n := by
  induction n with
  | zero => simp [nodeBudget]
  | succ n ih => unfold nodeBudget; split_ifs <;> omega

theorem nodeBudget_succ_even {n : ℕ} (h : Even n) :
    nodeBudget (n + 1) = 2 * nodeBudget n + 1 := by
  simp [nodeBudget, h]

theorem nodeBudget_succ_odd {n : ℕ} (h : Odd n) :
    nodeBudget (n + 1) = nodeBudget n + 1 := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr h
  simp [nodeBudget, hne]

theorem nodeBudget_mono {m n : ℕ} (h : m ≤ n) : nodeBudget m ≤ nodeBudget n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : nodeBudget k ≤ nodeBudget (k + 1) := by
      conv_rhs => unfold nodeBudget
      split_ifs <;> omega
    exact ih.trans hstep

theorem nodeBudget_two_mul (k : ℕ) : nodeBudget (2 * k) + 2 = 3 * 2 ^ k := by
  induction k with
  | zero => simp [nodeBudget]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, nodeBudget_succ_odd ⟨k, rfl⟩, nodeBudget_succ_even ⟨k, by omega⟩, pow_succ']
    omega

theorem nodeBudget_le (n : ℕ) : nodeBudget n ≤ 6 * 2 ^ (n / 2) := by
  set k := n / 2
  have hmod : n = 2 * k ∨ n = 2 * k + 1 := by omega
  rcases hmod with h | h
  · rw [h]; have := nodeBudget_two_mul k; omega
  · rw [h, nodeBudget_succ_even ⟨k, by omega⟩]
    have := nodeBudget_two_mul k; omega

theorem proofTree_weight_le_nodeBudget {G : Type*} {C : LayeredSemiUnboundedCircuit G}
    (hnorm : C.InNormalForm) {w : G → ℕ} {Wmax : ℕ} (hw : ∀ g, w g ≤ Wmax)
    {u : G} (t : ProofTree C u) :
    t.weight w ≤ nodeBudget (C.layer u) * Wmax := by
  induction t with
  | @leaf g hk =>
    have h0 := hnorm.layer_zero_of_leaf hk
    simp only [ProofTree.weight, h0, nodeBudget, one_mul]
    exact hw g
  | @andUnary g c hk sub ih =>
    have hlc := C.layer_andUnary hk
    have hodd := hnorm.odd_of_and hk
    have hev : Even (C.layer c) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hnb : nodeBudget (C.layer g) = 2 * nodeBudget (C.layer c) + 1 := by
      rw [← hlc, nodeBudget_succ_even hev]
    simp only [ProofTree.weight]
    have hw1 := hw g
    calc w g + sub.weight w ≤ Wmax + nodeBudget (C.layer c) * Wmax := Nat.add_le_add hw1 ih
      _ ≤ (2 * nodeBudget (C.layer c) + 1) * Wmax := by
          rw [Nat.add_mul, one_mul]; nlinarith [nodeBudget_pos (C.layer c)]
      _ = nodeBudget (C.layer g) * Wmax := by rw [← hnb]
  | @andBinary g l r hk tl tr ihl ihr =>
    have hlr := C.layer_andBinary hk
    have hodd := hnorm.odd_of_and hk
    have hev : Even (C.layer l) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hnb : nodeBudget (C.layer g) = 2 * nodeBudget (C.layer l) + 1 := by
      rw [← hlr.1, nodeBudget_succ_even hev]
    have heqL : C.layer r = C.layer l := by omega
    rw [heqL] at ihr
    simp only [ProofTree.weight]
    have hw1 := hw g
    calc w g + tl.weight w + tr.weight w
        ≤ Wmax + nodeBudget (C.layer l) * Wmax + nodeBudget (C.layer l) * Wmax := by omega
      _ = (2 * nodeBudget (C.layer l) + 1) * Wmax := by ring
      _ = nodeBudget (C.layer g) * Wmax := by rw [← hnb]
  | @orChoice g c hk hch sub ih =>
    have hlc := C.layer_orChild hk hch
    obtain ⟨hpos, hev⟩ := hnorm.pos_even_of_or hk
    have hodd : Odd (C.layer c) := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    have hnb : nodeBudget (C.layer g) = nodeBudget (C.layer c) + 1 := by
      rw [← hlc, nodeBudget_succ_odd hodd]
    simp only [ProofTree.weight]
    have hw1 := hw g
    calc w g + sub.weight w ≤ Wmax + nodeBudget (C.layer c) * Wmax := Nat.add_le_add hw1 ih
      _ = (nodeBudget (C.layer c) + 1) * Wmax := by ring
      _ = nodeBudget (C.layer g) * Wmax := by rw [← hnb]

/-- Fintype-independent finite sum over `ProofTree C u`. -/
noncomputable def proofTreeSum {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (u : Fin N)
    (f : ProofTree C u → ℕ) : ℕ :=
  let _ := Fintype.ofFinite (ProofTree C u)
  ∑ t : ProofTree C u, f t

theorem proofTreeSum_congr {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    {f g : ProofTree C u → ℕ} (h : ∀ t, f t = g t) :
    proofTreeSum C u f = proofTreeSum C u g := by
  unfold proofTreeSum; exact Finset.sum_congr rfl fun t _ => h t

theorem proofTreeSum_zero {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (u : Fin N) :
    proofTreeSum C u (fun _ => 0) = 0 := by
  unfold proofTreeSum; simp

theorem proofTreeSum_of_not_eval {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    (h : ¬ C.Eval u) (f : ProofTree C u → ℕ) : proofTreeSum C u f = 0 := by
  unfold proofTreeSum
  have : IsEmpty (ProofTree C u) := ⟨fun t => h ((C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩)⟩
  simp

theorem proofTreeSum_eq_single {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    (f : ProofTree C u → ℕ) (t₀ : ProofTree C u) (h : ∀ t, t ≠ t₀ → f t = 0) :
    proofTreeSum C u f = f t₀ := by
  unfold proofTreeSum
  let := Fintype.ofFinite (ProofTree C u)
  exact Finset.sum_eq_single t₀ (fun t _ hne => h t hne)
    (fun hnot => absurd (Finset.mem_univ _) hnot)

theorem proofTreeSum_leaf_false {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    (hk : C.kind u = .leaf false) (f : ProofTree C u → ℕ) : proofTreeSum C u f = 0 := by
  refine proofTreeSum_of_not_eval ?_ f
  rw [C.eval_leaf hk]; decide

theorem proofTreeSum_leaf_true {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    (hk : C.kind u = .leaf true) (f : ProofTree C u → ℕ) :
    proofTreeSum C u f = f (.leaf hk) := by
  refine proofTreeSum_eq_single f (.leaf hk) fun t hne => ?_
  cases t with
  | leaf hk' => exact absurd rfl hne
  | _ => cases hk.symm.trans ‹_›

theorem proofTreeSum_andUnary {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u c : Fin N}
    (hk : C.kind u = .and (.unary c)) (f : ProofTree C u → ℕ) :
    proofTreeSum C u f = proofTreeSum C c (fun sub => f (.andUnary hk sub)) := by
  unfold proofTreeSum
  let := Fintype.ofFinite (ProofTree C u)
  let := Fintype.ofFinite (ProofTree C c)
  let e : ProofTree C c ≃ ProofTree C u :=
    { toFun := fun sub => .andUnary hk sub
      invFun := fun t => match t with
        | .andUnary hk' sub =>
          have hc : _ = c := by
            have := hk'.symm.trans hk
            injection this with h1; injection h1
          hc ▸ sub
        | .leaf hk' => nomatch hk'.symm.trans hk
        | .andBinary hk' _ _ => nomatch hk'.symm.trans hk
        | .orChoice hk' _ _ => nomatch hk'.symm.trans hk
      left_inv := fun sub => by simp
      right_inv := fun t => by
        cases t with
        | @andUnary _ c' hk' sub =>
          have h1 : c' = c := by have := hk'.symm.trans hk; injection this with ha; injection ha
          subst h1; rfl
        | leaf hk' => cases hk'.symm.trans hk
        | andBinary hk' _ _ => cases hk'.symm.trans hk
        | orChoice hk' _ _ => cases hk'.symm.trans hk }
  exact (Fintype.sum_equiv e (fun sub => f (.andUnary hk sub)) f fun _ => rfl).symm

theorem proofTreeSum_andBinary {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u c1 c2 : Fin N}
    (hk : C.kind u = .and (.binary c1 c2)) (f : ProofTree C u → ℕ) :
    proofTreeSum C u f =
      proofTreeSum C c1 (fun t1 => proofTreeSum C c2 (fun t2 => f (.andBinary hk t1 t2))) := by
  unfold proofTreeSum
  let := Fintype.ofFinite (ProofTree C u)
  let := Fintype.ofFinite (ProofTree C c1)
  let := Fintype.ofFinite (ProofTree C c2)
  let e : ProofTree C c1 × ProofTree C c2 ≃ ProofTree C u :=
    { toFun := fun p => .andBinary hk p.1 p.2
      invFun := fun t => match t with
        | .andBinary hk' t1 t2 =>
          have h12 : _ = c1 ∧ _ = c2 := by
            have := hk'.symm.trans hk
            injection this with ha; injection ha with h1 h2; exact ⟨h1, h2⟩
          (h12.1 ▸ t1, h12.2 ▸ t2)
        | .leaf hk' => nomatch hk'.symm.trans hk
        | .andUnary hk' _ => nomatch hk'.symm.trans hk
        | .orChoice hk' _ _ => nomatch hk'.symm.trans hk
      left_inv := fun ⟨t1, t2⟩ => by simp
      right_inv := fun t => by
        cases t with
        | @andBinary _ l' r' hk' t1 t2 =>
          have h12 : l' = c1 ∧ r' = c2 := by
            have := hk'.symm.trans hk
            injection this with ha; injection ha with h1 h2; exact ⟨h1, h2⟩
          rcases h12 with ⟨rfl, rfl⟩; rfl
        | leaf hk' => cases hk'.symm.trans hk
        | andUnary hk' _ => cases hk'.symm.trans hk
        | orChoice hk' _ _ => cases hk'.symm.trans hk }
  rw [← Fintype.sum_equiv e (fun p => f (.andBinary hk p.1 p.2)) f fun _ => rfl,
    Fintype.sum_prod_type]

theorem proofTreeSum_or {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)} {u : Fin N}
    (hk : C.kind u = .or) (f : ProofTree C u → ℕ)
    [DecidablePred fun c : Fin N => C.orChild u c] :
    proofTreeSum C u f =
      ∑ c : Fin N, if h : C.orChild u c then
        proofTreeSum C c (fun sub => f (.orChoice hk h sub)) else 0 := by
  unfold proofTreeSum
  let := Fintype.ofFinite (ProofTree C u)
  let : ∀ c : Fin N, Fintype (ProofTree C c) := fun c => Fintype.ofFinite (ProofTree C c)
  let e : (Σ c : {c : Fin N // C.orChild u c}, ProofTree C c.val) ≃ ProofTree C u :=
    { toFun := fun p => .orChoice hk p.1.2 p.2
      invFun := fun t => match t with
        | .orChoice _ hch sub => ⟨⟨_, hch⟩, sub⟩
        | .leaf hk' => nomatch hk'.symm.trans hk
        | .andUnary hk' _ => nomatch hk'.symm.trans hk
        | .andBinary hk' _ _ => nomatch hk'.symm.trans hk
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun t => by
        cases t with
        | orChoice _ _ _ => rfl
        | leaf hk' => cases hk'.symm.trans hk
        | andUnary hk' _ => cases hk'.symm.trans hk
        | andBinary hk' _ _ => cases hk'.symm.trans hk }
  rw [← Fintype.sum_equiv e (fun p => f (.orChoice hk p.1.2 p.2)) f fun _ => rfl, Fintype.sum_sigma]
  let G : Fin N → ℕ := fun c =>
    if h : C.orChild u c then ∑ sub : ProofTree C c, f (.orChoice hk h sub) else 0
  have h1 : (∑ x : {c : Fin N // C.orChild u c}, ∑ y : ProofTree C x.val,
      f (.orChoice hk x.2 y)) = ∑ x : {c : Fin N // C.orChild u c}, G x.val :=
    Finset.sum_congr rfl fun x _ => by simp only [G, x.2, ↓reduceDIte]
  rw [h1, ← Finset.sum_subtype (s := Finset.univ.filter fun c : Fin N => C.orChild u c)
    (p := fun c : Fin N => C.orChild u c) (by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : C.orChild u c
  · simp only [G, hc, ↓reduceDIte, ↓reduceIte]
  · simp only [G, hc, ↓reduceDIte, ↓reduceIte]

end TreeBudgetAndSums

/-! ### 2. Circuit Execution Context & State-Size Helpers -/

section ContextAndBounds

/-- Canonical 4-tuple `(layer, tag, c1, c2)` encoding `C.kind g` for `CircuitDCBackend.gateAns`. -/
@[expose] def gateKindTuple {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) :
    ℕ × ℕ × ℕ × ℕ :=
  match C.kind g with
  | .leaf false => (C.layer g, 0, 0, 0)
  | .leaf true => (C.layer g, 1, 0, 0)
  | .and (.unary c) => (C.layer g, 2, c.val, 0)
  | .and (.binary c1 c2) => (C.layer g, 3, c1.val, c2.val)
  | .or => (C.layer g, 4, 0, 0)

theorem gateKindTuple_eq {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (g : Fin N) :
    gateKindTuple C g =
      match C.kind g with
      | .leaf false => (C.layer g, 0, 0, 0)
      | .leaf true => (C.layer g, 1, 0, 0)
      | .and (.unary c) => (C.layer g, 2, c.val, 0)
      | .and (.binary c1 c2) => (C.layer g, 3, c1.val, c2.val)
      | .or => (C.layer g, 4, 0, 0) := rfl

/-- Per-node step budget for stack-DFS (`dfsNode_spec`). -/
@[expose] def dfsStepUnit (bitsN tGate tOr tWeight : ℕ) : ℕ :=
  tGate + tOr + tWeight + 2 * bitsN + 12

theorem dfsStepUnit_eq (bitsN tGate tOr tWeight : ℕ) :
    dfsStepUnit bitsN tGate tOr tWeight = tGate + tOr + tWeight + 2 * bitsN + 12 := rfl

/-- Per-gate step budget for `CheckLayer` (`checkLayer_spec`). -/
@[expose] def chkStepUnit (l bitsN tGate tOr tWeight : ℕ) : ℕ :=
  tGate + nodeBudget l * dfsStepUnit bitsN tGate tOr tWeight + 10

theorem chkStepUnit_eq (l bitsN tGate tOr tWeight : ℕ) :
    chkStepUnit l bitsN tGate tOr tWeight =
      tGate + nodeBudget l * dfsStepUnit bitsN tGate tOr tWeight + 10 := rfl

/-- All `ℕ` fields of `CDCLayer` are bounded by `ValMax`. -/
@[expose] def CDCLayBound (ValMax : ℕ) (lay : CDCLayer) : Prop :=
  lay.1 ≤ ValMax ∧ lay.2.1 ≤ ValMax ∧ lay.2.2.1 ≤ ValMax ∧ lay.2.2.2.1 ≤ ValMax ∧
  lay.2.2.2.2.1 ≤ ValMax ∧ lay.2.2.2.2.2.1 ≤ ValMax ∧ lay.2.2.2.2.2.2.1 ≤ ValMax ∧
  lay.2.2.2.2.2.2.2 ≤ ValMax

/-- All `ℕ` fields of `CDCScan` are bounded by `ValMax`. -/
@[expose] def CDCScanBound (ValMax : ℕ) (scan : CDCScan) : Prop :=
  scan.2.1 ≤ ValMax ∧ scan.2.2.2.1 ≤ ValMax ∧ scan.2.2.2.2.2.1 ≤ ValMax ∧
  scan.2.2.2.2.2.2.1 ≤ ValMax ∧ scan.2.2.2.2.2.2.2 ≤ ValMax

/-- All `ℕ` fields of `CDCChk` are bounded by `ValMax`. -/
@[expose] def CDCChkBound (ValMax : ℕ) (chk : CDCChk) : Prop :=
  chk.1 ≤ ValMax ∧ chk.2.1 ≤ ValMax ∧ chk.2.2.1 ≤ ValMax ∧ chk.2.2.2.1 ≤ ValMax ∧
  chk.2.2.2.2.1 ≤ ValMax ∧ chk.2.2.2.2.2.1 ≤ ValMax

/-- All `ℕ` fields of `CDCDfs` are bounded by `ValMax`. -/
@[expose] def CDCDfsBound (ValMax : ℕ) (dfs : CDCDfs) : Prop :=
  dfs.1.1 ≤ ValMax ∧ dfs.1.2.1 ≤ ValMax ∧ dfs.1.2.2.1 ≤ ValMax ∧ dfs.1.2.2.2 ≤ ValMax ∧
  dfs.2.1 ≤ ValMax ∧ dfs.2.2.1 ≤ ValMax ∧ dfs.2.2.2.1 ≤ ValMax ∧ dfs.2.2.2.2.1 ≤ ValMax ∧
  dfs.2.2.2.2.2 ≤ ValMax

/-- All subroutine states stay within their encoding-length budgets. -/
@[expose] def CDCSubBound {SInit SGate SOr SWeight : Type}
    (encI : SInit ↪ List Bool) (encG : SGate ↪ List Bool)
    (encO : SOr ↪ List Bool) (encW : SWeight ↪ List Bool)
    (subIMax subGMax subOMax subWMax : ℕ)
    (sI : SInit) (sG : SGate) (sO : SOr) (sW : SWeight) : Prop :=
  (encI sI).length ≤ subIMax ∧ (encG sG).length ≤ subGMax ∧
  (encO sO).length ≤ subOMax ∧ (encW sW).length ≤ subWMax

/-- Bundled execution context for `circuitDCQM` on a valid normal-form circuit `C`. -/
structure CDCCtx (E SInit SGate SOr SWeight : Type)
    (encE : E ↪ List Bool) (encI : SInit ↪ List Bool) (encG : SGate ↪ List Bool)
    (encO : SOr ↪ List Bool) (encW : SWeight ↪ List Bool)
    (B : CircuitDCBackend E SInit SGate SOr SWeight) (input : List Bool) where
  /-- Number of gates in the target circuit. -/
  N : ℕ
  /-- Bit-width `Nat.log2 N + 1` of gate indices. -/
  bitsN : ℕ
  /-- Maximum layer verified by the double-counting sweep. -/
  targetLayer : ℕ
  /-- Evaluation mode flag (`0` = weight check, `1` = weight eval, `2` = eval). -/
  evalMode : ℕ
  /-- Target gate index queried in evaluation modes. -/
  targetGate : ℕ
  /-- Target weight threshold queried in weight-evaluation mode. -/
  targetW : ℕ
  /-- Decoded backend environment passed to gate/OR/weight subroutines. -/
  env : E
  /-- Underlying normal-form layered semi-unbounded circuit. -/
  C : LayeredSemiUnboundedCircuit (Fin N)
  hnorm : C.InNormalForm
  /-- Gate weight assignment on `Fin N`. -/
  w : Fin N → ℕ
  /-- Upper bound on every single gate weight. -/
  Wmax : ℕ
  /-- Upper bound on all gate layers in `C`. -/
  maxLayer : ℕ
  /-- Upper bound on all intermediate numerical values in the state. -/
  ValMax : ℕ
  /-- Maximum encoded state bit-length bound. -/
  Smax : ℕ
  /-- Maximum input head position bound. -/
  PosMax : ℕ
  /-- Maximum encoded length of `env`. -/
  envMax : ℕ
  /-- Maximum encoded state length of the init subroutine. -/
  subIMax : ℕ
  /-- Maximum encoded state length of the gate-kind subroutine. -/
  subGMax : ℕ
  /-- Maximum encoded state length of the OR-child subroutine. -/
  subOMax : ℕ
  /-- Maximum encoded state length of the weight subroutine. -/
  subWMax : ℕ
  /-- Step-fuel bound for each gate-kind subroutine call. -/
  tGate : ℕ
  /-- Step-fuel bound for each OR-child subroutine call. -/
  tOr : ℕ
  /-- Step-fuel bound for each gate-weight subroutine call. -/
  tWeight : ℕ
  hNpos : 0 < N
  hbitsPos : 0 < bitsN
  hN_le_pow : N ≤ 2 ^ bitsN
  hw_le : ∀ g : Fin N, w g ≤ Wmax
  hlayer_le : ∀ g : Fin N, C.layer g ≤ maxLayer
  htargetLayer_le : targetLayer ≤ maxLayer
  hVal32 : 32 ≤ ValMax
  hValN : N ≤ ValMax
  hValPow : 2 ^ bitsN ≤ ValMax
  hValLay : maxLayer ≤ ValMax
  hValEM : evalMode ≤ ValMax
  hValTG : targetGate ≤ ValMax
  hValTW : targetW ≤ ValMax
  hValW : Wmax ≤ ValMax
  hValSum : N * (nodeBudget targetLayer * Wmax) ≤ ValMax
  hEnvLen : (encE env).length ≤ envMax
  hSmax : 800 * (encNat ValMax).length + 16 * envMax + 16 * subIMax + 16 * subGMax +
    16 * subOMax + 16 * subWMax + 600 ≤ Smax
  hGate : ∀ g : Fin N, ∃ sG1,
    DetSubRun encG B.gateDone B.actGate B.nextGate input subGMax PosMax tGate
      (B.startGate (env, g.val)) sG1 ∧ B.gateAns sG1 = gateKindTuple C g
  hOr : ∀ g c : Fin N, ∃ sO1,
    DetSubRun encO B.orDone B.actOr B.nextOr input subOMax PosMax tOr
      (B.startOr (env, g.val, c.val)) sO1 ∧ (B.orAns sO1 = true ↔ C.orChild g c)
  hWeight : ∀ g : Fin N, ∃ sW1,
    DetSubRun encW B.weightDone B.actWeight B.nextWeight input subWMax PosMax tWeight
      (B.startWeight (env, g.val)) sW1 ∧ B.weightAns sW1 = w g

/-- Canonical `CDCParams E` packaged by `ctx : CDCCtx`. -/
@[expose] def CDCCtx.params {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input) : CDCParams E :=
  ((ctx.N, ctx.bitsN, ctx.targetLayer, ctx.evalMode, ctx.targetGate, ctx.targetW), ctx.env)

theorem CDCCtx.params_eq {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input) :
    ctx.params =
      ((ctx.N, ctx.bitsN, ctx.targetLayer, ctx.evalMode, ctx.targetGate, ctx.targetW),
        ctx.env) := rfl

private theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

theorem CDCCtx.state_len_le {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {lay : CDCLayer} {scan : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hL : CDCLayBound ctx.ValMax lay) (hS : CDCScanBound ctx.ValMax scan)
    (hC : CDCChkBound ctx.ValMax chk) (hD : CDCDfsBound ctx.ValMax dfs)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW) :
    (encCDCState encE encI encG encO encW
      (ctx.params, lay, scan, chk, dfs, sI, sG, sO, sW)).length ≤ ctx.Smax := by
  have hbitsLe : ctx.bitsN ≤ ctx.ValMax := Nat.lt_two_pow_self.le.trans ctx.hValPow
  have htL : ctx.targetLayer ≤ ctx.ValMax := ctx.htargetLayer_le.trans ctx.hValLay
  have hlen := encCDCState_length_le (encE := encE) (encI := encI) (encG := encG) (encO := encO)
    (encW := encW) (B := (encNat ctx.ValMax).length) (envMax := ctx.envMax)
    (subIMax := ctx.subIMax) (subGMax := ctx.subGMax) (subOMax := ctx.subOMax)
    (subWMax := ctx.subWMax)
    (st := (ctx.params, lay, scan, chk, dfs, sI, sG, sO, sW))
    (length_encNat_mono ctx.hValN) (length_encNat_mono hbitsLe) (length_encNat_mono htL)
    (length_encNat_mono ctx.hValEM) (length_encNat_mono ctx.hValTG) (length_encNat_mono ctx.hValTW)
    ctx.hEnvLen
    (length_encNat_mono hL.1) (length_encNat_mono hL.2.1) (length_encNat_mono hL.2.2.1)
    (length_encNat_mono hL.2.2.2.1) (length_encNat_mono hL.2.2.2.2.1)
    (length_encNat_mono hL.2.2.2.2.2.1) (length_encNat_mono hL.2.2.2.2.2.2.1)
    (length_encNat_mono hL.2.2.2.2.2.2.2)
    (length_encNat_mono hS.1) (length_encNat_mono hS.2.1) (length_encNat_mono hS.2.2.1)
    (length_encNat_mono hS.2.2.2.1) (length_encNat_mono hS.2.2.2.2)
    (length_encNat_mono hC.1) (length_encNat_mono hC.2.1) (length_encNat_mono hC.2.2.1)
    (length_encNat_mono hC.2.2.2.1) (length_encNat_mono hC.2.2.2.2.1)
    (length_encNat_mono hC.2.2.2.2.2)
    (length_encNat_mono hD.1) (length_encNat_mono hD.2.1) (length_encNat_mono hD.2.2.1)
    (length_encNat_mono hD.2.2.2.1) (length_encNat_mono hD.2.2.2.2.1)
    (length_encNat_mono hD.2.2.2.2.2.1) (length_encNat_mono hD.2.2.2.2.2.2.1)
    (length_encNat_mono hD.2.2.2.2.2.2.2.1) (length_encNat_mono hD.2.2.2.2.2.2.2.2)
    hSub.1 hSub.2.1 hSub.2.2.1 hSub.2.2.2
  exact hlen.trans ctx.hSmax

theorem CDCCtx.detSubRun_end_len {S : Type} {encS : S ↪ List Bool}
    {done : S → Bool} {act : S → StackAct} {next : S × Option Bool → S}
    {input : List Bool} {Smax PosMax t : ℕ} {s0 s1 : S}
    (h : DetSubRun encS done act next input Smax PosMax t s0 s1) :
    done s1 = true ∧ (encS s1).length ≤ Smax := by
  induction t generalizing s0 with
  | zero =>
    rw [DetSubRun.zero_iff] at h; rcases h with ⟨hd, rfl, hlen⟩; exact ⟨hd, hlen⟩
  | succ t ih =>
    rw [DetSubRun.succ_iff] at h
    obtain ⟨hl, hrest⟩ := h
    cases hd : done s0
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest
      cases ha : act s0 with
      | nop => simp only [ha] at hrest; exact ih hrest
      | readInput pos => simp only [ha] at hrest; exact ih hrest.2
      | emitAccept | emitReject | branch | push _ | pop => simp only [ha] at hrest
    · simp only [hd, ↓reduceIte] at hrest; subst hrest; exact ⟨hd, hl⟩

theorem CDCCtx.treeWMax_le {E SInit SGate SOr SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
    {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
    {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input) :
    nodeBudget ctx.targetLayer * ctx.Wmax ≤ ctx.ValMax :=
  (Nat.le_mul_of_pos_left _ ctx.hNpos).trans ctx.hValSum

theorem acceptCount_nop {Q : Type} (M : StackNondetQM Q) (input : List Bool) (fuel : ℕ)
    {q : Q} {stk : List Bool} (hact : M.action q = .nop) :
    M.acceptCount input (fuel + 1) q stk = M.acceptCount input fuel (M.next (q, none)) stk := by
  simp [StackNondetQM.acceptCount_succ, hact]

theorem acceptCount_branch {Q : Type} (M : StackNondetQM Q) (input : List Bool) (fuel : ℕ)
    {q : Q} {stk : List Bool} (hact : M.action q = .branch) :
    M.acceptCount input (fuel + 1) q stk =
      M.acceptCount input fuel (M.next (q, some false)) stk +
        M.acceptCount input fuel (M.next (q, some true)) stk := by
  simp [StackNondetQM.acceptCount_succ, hact]

theorem acceptCount_emitAccept {Q : Type} (M : StackNondetQM Q) (input : List Bool) (fuel : ℕ)
    {q : Q} {stk : List Bool} (hact : M.action q = .emitAccept) :
    M.acceptCount input (fuel + 1) q stk = 1 := by
  simp [StackNondetQM.acceptCount_succ, hact]

theorem acceptCount_emitReject {Q : Type} (M : StackNondetQM Q) (input : List Bool) (fuel : ℕ)
    {q : Q} {stk : List Bool} (hact : M.action q = .emitReject) :
    M.acceptCount input (fuel + 1) q stk = 0 := by
  simp [StackNondetQM.acceptCount_succ, hact]

end ContextAndBounds

/-! ### 3. Stack Push / Pop and OR-Child Branching Gadgets (`phase = 28, 30, 29`) -/

section StackGadgets

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

/-- Execution of `phase = 28` (`PushGate`): pushes `k` LSB-first bits of `bv` onto `stk`
(producing `pushNatBits k bv ++ stk`) and enters `phase = 16` in `k + 1` steps. -/
theorem pushGate_run (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {cG tWr gL gT g1 g2 wA : ℕ} {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hL : CDCLayBound ctx.ValMax (28, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hcG : cG ≤ ctx.ValMax) (htWr : tWr ≤ ctx.ValMax)
    (hgL : gL ≤ ctx.ValMax) (hgT : gT ≤ ctx.ValMax) (hg1 : g1 ≤ ctx.ValMax)
    (hg2 : g2 ≤ ctx.ValMax) (hwA : wA ≤ ctx.ValMax)
    (k : ℕ) : ∀ (bi bv : ℕ) (stk : List Bool) (fuel : ℕ),
    bi + k = ctx.bitsN → bv ≤ ctx.ValMax →
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true fuel
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, ctx.bitsN, bv / 2 ^ k), (gL, gT, g1, g2, wA)), sI, sG, sO, sW)
      (pushNatBits k bv ++ stk)) →
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (k + 1 + fuel)
      (ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (k + 1 + fuel)
      (ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    (circuitDCQM B).acceptCount input fuel
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, ctx.bitsN, bv / 2 ^ k), (gL, gT, g1, g2, wA)), sI, sG, sO, sW)
      (pushNatBits k bv ++ stk) := by
  have hbitsLe : ctx.bitsN ≤ ctx.ValMax := Nat.lt_two_pow_self.le.trans ctx.hValPow
  induction k with
  | zero =>
    intro bi bv stk fuel hbi hbv hcont
    have hbiEq : bi = ctx.bitsN := by omega
    subst hbiEq
    have hsz := ctx.state_len_le
      (dfs := ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨hcG, htWr, hbitsLe, hbv, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact : (circuitDCQM B).action
        (ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params]
    have hnxt : (circuitDCQM B).next
        ((ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
        (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params]
    simp only [zero_add, pow_zero, Nat.div_one, pushNatBits_zero, List.nil_append] at hcont ⊢
    rw [Nat.add_comm 1 fuel]
    refine ⟨.nop hsz hact (by rw [hnxt]; exact hcont), ?_⟩
    simp only [StackNondetQM.acceptCount_succ, hact, hnxt]
  | succ k ih =>
    intro bi bv stk fuel hbi hbv hcont
    have hlt : bi < ctx.bitsN := by omega
    have hsz := ctx.state_len_le
      (dfs := ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨hcG, htWr, hlt.le.trans hbitsLe, hbv, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact : (circuitDCQM B).action
        (ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) =
        .push (decide (bv % 2 = 1)) := by
      simp [circuitDCQM_action, CDCCtx.params, hlt]
    have hnxt : (circuitDCQM B).next
        ((ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
        (ctx.params, (28, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi + 1, bv / 2), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params, hlt]
    have hdiv : bv / 2 / 2 ^ k = bv / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hstk : pushNatBits k (bv / 2) ++ (decide (bv % 2 = 1) :: stk) =
        pushNatBits (k + 1) bv ++ stk := by
      simp [pushNatBits_succ, List.append_assoc]
    have hcont' : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true fuel
        (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv / 2 / 2 ^ k), (gL, gT, g1, g2, wA)), sI, sG, sO, sW)
        (pushNatBits k (bv / 2) ++ (decide (bv % 2 = 1) :: stk)) := by
      rw [hdiv, hstk]; exact hcont
    obtain ⟨hB, hA⟩ := ih (bi + 1) (bv / 2) (decide (bv % 2 = 1) :: stk) fuel (by omega)
      ((Nat.div_le_self bv 2).trans hbv) hcont'
    rw [show k + 1 + 1 + fuel = (k + 1 + fuel) + 1 by omega]
    refine ⟨.push hsz hact rfl (by rw [hnxt]; exact hB), ?_⟩
    simp only [StackNondetQM.acceptCount_succ, hact, hnxt, hA, hdiv, hstk]

/-- Execution of `phase = 30` (`PopGate`) on a nonempty prefix `bits ++ stk` of length `k`:
pops `k` bits into `bitsVal` via `foldl` and enters `phase = 16` in `k + 1` steps. -/
theorem popGate_run (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {cG tWr gL gT g1 g2 wA : ℕ} {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hL : CDCLayBound ctx.ValMax (30, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hcG : cG ≤ ctx.ValMax) (htWr : tWr ≤ ctx.ValMax)
    (hgL : gL ≤ ctx.ValMax) (hgT : gT ≤ ctx.ValMax) (hg1 : g1 ≤ ctx.ValMax)
    (hg2 : g2 ≤ ctx.ValMax) (hwA : wA ≤ ctx.ValMax)
    (bits : List Bool) : ∀ (bi bv : ℕ) (stk : List Bool) (fuel : ℕ),
    bi + bits.length = ctx.bitsN → bv < 2 ^ bi →
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true fuel
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((bits.foldl (fun a b => 2 * a + if b then 1 else 0) bv, tWr, 0, 0),
          (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk) →
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (bits.length + 1 + fuel)
      (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) (bits ++ stk) ∧
    (circuitDCQM B).acceptCount input (bits.length + 1 + fuel)
      (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) (bits ++ stk) =
    (circuitDCQM B).acceptCount input fuel
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((bits.foldl (fun a b => 2 * a + if b then 1 else 0) bv, tWr, 0, 0),
          (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk := by
  have hbitsLe : ctx.bitsN ≤ ctx.ValMax := Nat.lt_two_pow_self.le.trans ctx.hValPow
  induction bits with
  | nil =>
    intro bi bv stk fuel hbi hbv hcont
    have hbiEq : bi = ctx.bitsN := by simp only [List.length_nil, add_zero] at hbi; exact hbi
    subst hbiEq
    have hbvLe : bv ≤ ctx.ValMax := hbv.le.trans ctx.hValPow
    have hsz := ctx.state_len_le
      (dfs := ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨hcG, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact : (circuitDCQM B).action
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params]
    have hnxt : (circuitDCQM B).next
        ((ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
        (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((bv, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params]
    simp only [List.length_nil, zero_add, List.nil_append, List.foldl_nil] at hcont ⊢
    rw [Nat.add_comm 1 fuel]
    refine ⟨.nop hsz hact (by rw [hnxt]; exact hcont), ?_⟩
    simp only [StackNondetQM.acceptCount_succ, hact, hnxt]
  | cons b rest ih =>
    intro bi bv stk fuel hbi hbv hcont
    have hlt : bi < ctx.bitsN := by simp at hbi; omega
    have hbvLe : bv ≤ ctx.ValMax :=
      (hbv.le.trans (Nat.pow_le_pow_right two_pos hlt.le)).trans ctx.hValPow
    have hsz := ctx.state_len_le
      (dfs := ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨hcG, htWr, hlt.le.trans hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact : (circuitDCQM B).action
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .pop := by
      simp [circuitDCQM_action, CDCCtx.params, hlt]
    have hnxt : (circuitDCQM B).next
        ((ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), some b) =
        (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((cG, tWr, bi + 1, 2 * bv + if b then 1 else 0), (gL, gT, g1, g2, wA)),
          sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params, hlt]
    have hbv' : 2 * bv + (if b then 1 else 0) < 2 ^ (bi + 1) := by
      rw [pow_succ']; split_ifs <;> omega
    have hbi' : (bi + 1) + rest.length = ctx.bitsN := by simp at hbi; omega
    obtain ⟨hB, hA⟩ := ih (bi + 1) (2 * bv + if b then 1 else 0) stk fuel hbi' hbv'
      (by simpa [List.foldl_cons] using hcont)
    simp only [List.length_cons, List.cons_append, List.foldl_cons]
    rw [show rest.length + 1 + 1 + fuel = (rest.length + 1 + fuel) + 1 by omega]
    refine ⟨.popCons hsz hact rfl (by rw [hnxt]; exact hB), ?_⟩
    simp only [StackNondetQM.acceptCount_succ, hact, hnxt, hA]

/-- Execution of `phase = 30` (`PopGate`) on an empty stack `[]` at `bitIdx = 0`:
finishes the current proof tree and returns to `phase = 13` (`CheckLayer`) in `1` step. -/
theorem popGate_empty_run (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan}
    {qG v sC sS qW cR : ℕ} {qH : Bool}
    {cG tWr gL gT g1 g2 wA : ℕ} {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {fuel : ℕ}
    (hL : CDCLayBound ctx.ValMax (30, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan)
    (hC : CDCChkBound ctx.ValMax (qG, v, sC, sS, qW, cR, qH))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hcG : cG ≤ ctx.ValMax) (htWr : tWr ≤ ctx.ValMax)
    (hgL : gL ≤ ctx.ValMax) (hgT : gT ≤ ctx.ValMax) (hg1 : g1 ≤ ctx.ValMax)
    (hg2 : g2 ≤ ctx.ValMax) (hwA : wA ≤ ctx.ValMax)
    (hcont : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true fuel
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), scan,
        (qG, v + 1, sC + 1, sS + tWr, if v = qG then tWr else qW, cR,
          if v = qG then true else qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) []) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (fuel + 1)
      (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan,
        (qG, v, sC, sS, qW, cR, qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input (fuel + 1)
      (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan,
        (qG, v, sC, sS, qW, cR, qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) [] =
    (circuitDCQM B).acceptCount input fuel
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), scan,
        (qG, v + 1, sC + 1, sS + tWr, if v = qG then tWr else qW, cR,
          if v = qG then true else qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) [] := by
  have hsz := ctx.state_len_le
    (dfs := ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA))) hL hS hC
    ⟨hcG, htWr, Nat.zero_le _, Nat.zero_le _, hgL, hgT, hg1, hg2, hwA⟩ hSub
  have hact : (circuitDCQM B).action
      (ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, (qG, v, sC, sS, qW, cR, qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .pop := by
    simp [circuitDCQM_action, CDCCtx.params, ctx.hbitsPos]
  have hnxt : (circuitDCQM B).next
      ((ctx.params, (30, l, cL, sL, nC, nS, g, cI), scan, (qG, v, sC, sS, qW, cR, qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
      (ctx.params, (13, l, cL, sL, nC, nS, g, cI), scan,
        (qG, v + 1, sC + 1, sS + tWr, if v = qG then tWr else qW, cR,
          if v = qG then true else qH),
        ((cG, tWr, 0, 0), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
    simp [circuitDCQM_next, CDCCtx.params, ctx.hbitsPos]
  refine ⟨.popNil hsz hact rfl (by rw [hnxt]; exact hcont), ?_⟩
  simp only [StackNondetQM.acceptCount_succ, hact, hnxt]

/-- Execution of `phase = 29` (`GuessOr`): branches `k` bits to guess `c ∈ {0, …, 2^bitsN - 1}`,
checks `c < N` and `C.orChild u c` via `OrSub`, rejects invalid choices, and enters `phase = 16`
on valid children `c` with `acceptCount` summed over all valid OR-children. -/
theorem guessOr_run (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u : Fin ctx.N} {tWr gL gT g1 g2 wA : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool} {childFuel : ℕ}
    (hL : CDCLayBound ctx.ValMax (29, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (htWr : tWr ≤ ctx.ValMax)
    (hgL : gL ≤ ctx.ValMax) (hgT : gT ≤ ctx.ValMax) (hg1 : g1 ≤ ctx.ValMax)
    (hg2 : g2 ≤ ctx.ValMax) (hwA : wA ≤ ctx.ValMax)
    (Kchild : Fin ctx.N → ℕ)
    (hChild : ∀ c : Fin ctx.N, ctx.C.orChild u c →
      ∀ sO' : SOr, (encO sO').length ≤ ctx.subOMax →
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true childFuel
          (ctx.params, (16, l, cL, sL, nC, nS, g, cI),
            (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1, scan.2.2.2.2.2.1,
              scan.2.2.2.2.2.2.1, 31),
            chk, ((c.val, tWr, 0, 0), (gL, gT, g1, g2, 1)), sI, sG, sO', sW) stk ∧
        (circuitDCQM B).acceptCount input childFuel
          (ctx.params, (16, l, cL, sL, nC, nS, g, cI),
            (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1, scan.2.2.2.2.2.1,
              scan.2.2.2.2.2.2.1, 31),
            chk, ((c.val, tWr, 0, 0), (gL, gT, g1, g2, 1)), sI, sG, sO', sW) stk = Kchild c)
    [DecidablePred fun c : Fin ctx.N => ctx.C.orChild u c]
    (k : ℕ) : ∀ (bi bv : ℕ), bi + k = ctx.bitsN → bv < 2 ^ bi →
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (k + (ctx.tOr + 4) + childFuel)
      (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (k + (ctx.tOr + 4) + childFuel)
      (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk =
    ∑ j ∈ Finset.range (2 ^ k),
      if h : bv * 2 ^ k + j < ctx.N then
        if ctx.C.orChild u ⟨bv * 2 ^ k + j, h⟩ then Kchild ⟨bv * 2 ^ k + j, h⟩ else 0
      else 0 := by
  have hbitsLe : ctx.bitsN ≤ ctx.ValMax := Nat.lt_two_pow_self.le.trans ctx.hValPow
  have huLe : u.val ≤ ctx.ValMax := u.isLt.le.trans ctx.hValN
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h19 : 19 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h1 : 1 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  induction k with
  | zero =>
    intro bi bv hbi hbv
    have hbiEq : bi = ctx.bitsN := by omega
    subst hbiEq
    have hbvLe : bv ≤ ctx.ValMax := hbv.le.trans ctx.hValPow
    have hsz29 := ctx.state_len_le
      (dfs := ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨huLe, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact29 : (circuitDCQM B).action
        (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params]
    simp only [zero_add, pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero]
    by_cases hlt : bv < ctx.N
    · simp only [hlt, ↓reduceDIte]
      set scan31 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 31)
      have hS31 : CDCScanBound ctx.ValMax scan31 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h31⟩
      have hnxt29 : (circuitDCQM B).next
          ((ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
          (ctx.params, (19, l, cL, sL, nC, nS, g, cI), scan31, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)),
            sI, sG, B.startOr (ctx.env, u.val, bv), sW) := by
        simp [circuitDCQM_next, CDCCtx.params, hlt, scan31]
      obtain ⟨sO1, hrunO, hansO⟩ := ctx.hOr u ⟨bv, hlt⟩
      obtain ⟨hdO, hlenO⟩ := CDCCtx.detSubRun_end_len hrunO
      have hnxt19 : (circuitDCQM B).next
          ((ctx.params, (19, l, cL, sL, nC, nS, g, cI), scan31, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO1, sW), none) =
          (ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, if B.orAns sO1 then 1 else 0)),
            sI, sG, sO1, sW) := by
        simp [circuitDCQM_next, CDCCtx.params, hdO, scan31]
      have hsz31 := ctx.state_len_le (lay := (31, l, cL, sL, nC, nS, g, cI))
        (dfs := ((u.val, tWr, ctx.bitsN, bv),
          (gL, gT, g1, g2, if B.orAns sO1 then 1 else 0)))
        ⟨h31, hL.2⟩ hS31 hC
        ⟨huLe, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, by dsimp only; split_ifs <;> omega⟩
        ⟨hSub.1, hSub.2.1, hlenO, hSub.2.2.2⟩
      have hact31 : (circuitDCQM B).action
          (ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, if B.orAns sO1 then 1 else 0)),
            sI, sG, sO1, sW) = .nop := by
        simp [circuitDCQM_action, CDCCtx.params]
      have h31step :
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (childFuel + 2)
            (ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
              ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, if B.orAns sO1 then 1 else 0)),
              sI, sG, sO1, sW) stk ∧
          (circuitDCQM B).acceptCount input (childFuel + 2)
            (ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
              ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, if B.orAns sO1 then 1 else 0)),
              sI, sG, sO1, sW) stk =
          if ctx.C.orChild u ⟨bv, hlt⟩ then Kchild ⟨bv, hlt⟩ else 0 := by
        cases ho : B.orAns sO1
        · have hnot : ¬ ctx.C.orChild u ⟨bv, hlt⟩ := fun h => by rw [← hansO, ho] at h; cases h
          simp only [ho, Bool.false_eq_true, ↓reduceIte, hnot] at hsz31 hact31 ⊢
          have hnxt31 : (circuitDCQM B).next
              ((ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
                ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, 0)), sI, sG, sO1, sW), none) =
              (ctx.params, (22, l, cL, sL, nC, nS, g, cI), scan31, chk,
                ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, 0)), sI, sG, sO1, sW) := by
            simp [circuitDCQM_next, CDCCtx.params]
          have hsz22 := ctx.state_len_le (lay := (22, l, cL, sL, nC, nS, g, cI))
            (dfs := ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, 0)))
            ⟨h22, hL.2⟩ hS31 hC
            ⟨huLe, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, Nat.zero_le _⟩
            ⟨hSub.1, hSub.2.1, hlenO, hSub.2.2.2⟩
          have hact22 : (circuitDCQM B).action
              (ctx.params, (22, l, cL, sL, nC, nS, g, cI), scan31, chk,
                ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, 0)), sI, sG, sO1, sW) =
              .emitReject := by
            simp [circuitDCQM_action, CDCCtx.params]
          refine ⟨.nop hsz31 hact31 (by rw [hnxt31]; exact .emitReject hsz22 hact22), ?_⟩
          simp only [StackNondetQM.acceptCount_succ, hact31, hnxt31, hact22]
        · have hch : ctx.C.orChild u ⟨bv, hlt⟩ := hansO.mp ho
          simp only [ho, ↓reduceIte, hch] at hsz31 hact31 ⊢
          have hnxt31 : (circuitDCQM B).next
              ((ctx.params, (31, l, cL, sL, nC, nS, g, cI), scan31, chk,
                ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, 1)), sI, sG, sO1, sW), none) =
              (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan31, chk,
                ((bv, tWr, 0, 0), (gL, gT, g1, g2, 1)), sI, sG, sO1, sW) := by
            simp [circuitDCQM_next, CDCCtx.params]
          obtain ⟨hBc, hAc⟩ := hChild ⟨bv, hlt⟩ hch sO1 hlenO
          refine ⟨.nop hsz31 hact31 (by rw [hnxt31]; exact hBc.mono_fuel (by omega)), ?_⟩
          rw [show childFuel + 2 = (childFuel + 1) + 1 by omega,
            acceptCount_nop _ _ _ hact31, hnxt31]
          exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
      obtain ⟨hB19, hA19⟩ := orSub_run B hrunO
        (fun so hso => ctx.state_len_le (lay := (19, l, cL, sL, nC, nS, g, cI))
          (dfs := ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)))
          ⟨h19, hL.2⟩ hS31 hC
          ⟨huLe, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩
          ⟨hSub.1, hSub.2.1, hso, hSub.2.2.2⟩)
        (by rw [hnxt19]; exact h31step.1)
      rw [show ctx.tOr + 4 + childFuel = (ctx.tOr + 1 + (childFuel + 2)) + 1 by omega]
      refine ⟨.nop hsz29 hact29 (by rw [hnxt29]; exact hB19), ?_⟩
      rw [acceptCount_nop _ _ _ hact29, hnxt29, hA19, hnxt19, h31step.2]
    · simp only [hlt, ↓reduceDIte]
      have hnxt29 : (circuitDCQM B).next
          ((ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
          (ctx.params, (22, l, cL, sL, nC, nS, g, cI), scan, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params, hlt]
      have hsz22 := ctx.state_len_le (lay := (22, l, cL, sL, nC, nS, g, cI))
        (dfs := ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)))
        ⟨h22, hL.2⟩ hS hC
        ⟨huLe, htWr, hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩ hSub
      have hact22 : (circuitDCQM B).action
          (ctx.params, (22, l, cL, sL, nC, nS, g, cI), scan, chk,
            ((u.val, tWr, ctx.bitsN, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) =
          .emitReject := by
        simp [circuitDCQM_action, CDCCtx.params]
      rw [show ctx.tOr + 4 + childFuel = (ctx.tOr + 2 + childFuel) + 1 + 1 by omega]
      refine ⟨.nop hsz29 hact29 (by rw [hnxt29]; exact .emitReject hsz22 hact22), ?_⟩
      simp only [StackNondetQM.acceptCount_succ, hact29, hnxt29, hact22]
  | succ k ih =>
    intro bi bv hbi hbv
    have hlt : bi < ctx.bitsN := by omega
    have hbvLe : bv ≤ ctx.ValMax :=
      (hbv.le.trans (Nat.pow_le_pow_right two_pos hlt.le)).trans ctx.hValPow
    have hsz := ctx.state_len_le
      (dfs := ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA))) hL hS hC
      ⟨huLe, htWr, hlt.le.trans hbitsLe, hbvLe, hgL, hgT, hg1, hg2, hwA⟩ hSub
    have hact : (circuitDCQM B).action
        (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .branch := by
      simp [circuitDCQM_action, CDCCtx.params, hlt]
    have hnxtF : (circuitDCQM B).next
        ((ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), some false) =
        (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, bi + 1, 2 * bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params, hlt]
    have hnxtT : (circuitDCQM B).next
        ((ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), some true) =
        (ctx.params, (29, l, cL, sL, nC, nS, g, cI), scan, chk,
          ((u.val, tWr, bi + 1, 2 * bv + 1), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params, hlt]
    have hbvF : 2 * bv < 2 ^ (bi + 1) := by rw [pow_succ']; omega
    have hbvT : 2 * bv + 1 < 2 ^ (bi + 1) := by rw [pow_succ']; omega
    obtain ⟨hBF, hAF⟩ := ih (bi + 1) (2 * bv) (by omega) hbvF
    obtain ⟨hBT, hAT⟩ := ih (bi + 1) (2 * bv + 1) (by omega) hbvT
    rw [show k + 1 + (ctx.tOr + 4) + childFuel = (k + (ctx.tOr + 4) + childFuel) + 1 by omega]
    refine ⟨.branch hsz hact (by rw [hnxtF]; exact hBF) (by rw [hnxtT]; exact hBT), ?_⟩
    simp only [StackNondetQM.acceptCount_succ, hact, hnxtF, hnxtT, hAF, hAT]
    have hsplit : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; omega
    rw [hsplit, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have heq : 2 * bv * 2 ^ k + j = bv * (2 ^ k + 2 ^ k) + j := by ring
      simp only [heq]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (2 * bv + 1) * 2 ^ k + j = bv * (2 ^ k + 2 ^ k) + (2 ^ k + j) := by ring
      simp only [heq]

end StackGadgets

/-! ### 4. Stack-DFS Gate/Weight Fetch Helper (`dfsNode_fetch_spec`) -/

section DFSProof

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

/-- Execution of `phase = 16 → 18 → 17 → 20 → 27`: fetches `(gl', gt', gc1', gc2')` and `w u`
for gate `u` in `tGate + tWeight + 4` steps and hands off to `phase = 27`. -/
theorem dfsNode_fetch_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cL sL nC nS g cI : ℕ} {scan : CDCScan} {chk : CDCChk}
    {u : Fin ctx.N} {w0 bi bv gL gT g1 g2 wA gl' gt' gc1' gc2' f27 : ℕ}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight} {stk : List Bool}
    (hgt : gateKindTuple ctx.C u = (gl', gt', gc1', gc2'))
    (hgl' : gl' ≤ ctx.ValMax) (hgt' : gt' ≤ ctx.ValMax)
    (hgc1' : gc1' ≤ ctx.ValMax) (hgc2' : gc2' ≤ ctx.ValMax)
    (hL : CDCLayBound ctx.ValMax (16, l, cL, sL, nC, nS, g, cI))
    (hS : CDCScanBound ctx.ValMax scan) (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW) {target : ℕ}
    (h27 : ∀ (sG1 : SGate) (sW1 : SWeight),
      (encG sG1).length ≤ ctx.subGMax → (encW sW1).length ≤ ctx.subWMax →
      let sc27 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
        scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true f27
        (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
          ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', ctx.w u)), sI, sG1, sO, sW1) stk ∧
      (circuitDCQM B).acceptCount input f27
        (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
          ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', ctx.w u)), sI, sG1, sO, sW1) stk =
        target) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (ctx.tGate + ctx.tWeight + 4 + f27)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk ∧
    (circuitDCQM B).acceptCount input (ctx.tGate + ctx.tWeight + 4 + f27)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk = target := by
  have h27v : 27 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h20v : 20 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18v : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h17v : 17 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have hsz16 := ctx.state_len_le hL hS hC hD hSub
  have hact16 : (circuitDCQM B).action
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) = .nop := by
    simp [circuitDCQM_action, CDCCtx.params]
  set sc17 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
    scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 17)
  set sc27 : CDCScan := (scan.1, scan.2.1, scan.2.2.1, scan.2.2.2.1, scan.2.2.2.2.1,
    scan.2.2.2.2.2.1, scan.2.2.2.2.2.2.1, 27)
  have hS17 : CDCScanBound ctx.ValMax sc17 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h17v⟩
  have hS27 : CDCScanBound ctx.ValMax sc27 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h27v⟩
  have hnxt16 : (circuitDCQM B).next
      ((ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW), none) =
      (ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, B.startGate (ctx.env, u.val), sO, sW) := by
    simp [circuitDCQM_next, CDCCtx.params, sc17]
  obtain ⟨sG1, hrunG, hansG⟩ := ctx.hGate u
  obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
  obtain ⟨sW1, hrunW, hansW⟩ := ctx.hWeight u
  obtain ⟨hdW, hlenW⟩ := CDCCtx.detSubRun_end_len hrunW
  rw [hgt] at hansG
  have hD17 : CDCDfsBound ctx.ValMax ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hgl', hgt', hgc1', hgc2', hD.2.2.2.2.2.2.2.2⟩
  have hnxt18 : (circuitDCQM B).next
      ((ctx.params, (18, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG1, sO, sW), none) =
      (ctx.params, (17, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO, sW) := by
    simp [circuitDCQM_next, CDCCtx.params, hdG, hansG, sc17]
  have hsz17 := ctx.state_len_le (lay := (17, l, cL, sL, nC, nS, g, cI))
    ⟨h17v, hL.2⟩ hS17 hC hD17 ⟨hSub.1, hlenG, hSub.2.2⟩
  have hact17 : (circuitDCQM B).action
      (ctx.params, (17, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO, sW) = .nop := by
    simp [circuitDCQM_action, CDCCtx.params]
  have hnxt17 : (circuitDCQM B).next
      ((ctx.params, (17, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO, sW), none) =
      (ctx.params, (20, l, cL, sL, nC, nS, g, cI), sc27, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO,
        B.startWeight (ctx.env, u.val)) := by
    simp [circuitDCQM_next, CDCCtx.params, sc17, sc27]
  have hnxt20 : (circuitDCQM B).next
      ((ctx.params, (20, l, cL, sL, nC, nS, g, cI), sc27, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO, sW1), none) =
      (ctx.params, (27, l, cL, sL, nC, nS, g, cI), sc27, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', ctx.w u)), sI, sG1, sO, sW1) := by
    simp [circuitDCQM_next, CDCCtx.params, hdW, hansW, sc27]
  obtain ⟨hB27, hA27⟩ := h27 sG1 sW1 hlenG hlenW
  obtain ⟨hB20, hA20⟩ := circuitWeightSub_run B hrunW
    (fun sw hsw => ctx.state_len_le (lay := (20, l, cL, sL, nC, nS, g, cI))
      ⟨h20v, hL.2⟩ hS27 hC hD17 ⟨hSub.1, hlenG, hSub.2.2.1, hsw⟩)
    (by rw [hnxt20]; exact hB27)
  have hB17 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (ctx.tWeight + 1 + f27 + 1)
      (ctx.params, (17, l, cL, sL, nC, nS, g, cI), sc17, chk,
        ((u.val, w0, bi, bv), (gl', gt', gc1', gc2', wA)), sI, sG1, sO, sW) stk :=
    .nop hsz17 hact17 (by rw [hnxt17]; exact hB20)
  obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
    (fun sg hsg => ctx.state_len_le (lay := (18, l, cL, sL, nC, nS, g, cI))
      ⟨h18v, hL.2⟩ hS17 hC hD ⟨hSub.1, hsg, hSub.2.2⟩)
    (by rw [hnxt18]; exact hB17)
  have hB16 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true (ctx.tGate + 1 + (ctx.tWeight + 1 + f27 + 1) + 1)
      (ctx.params, (16, l, cL, sL, nC, nS, g, cI), scan, chk,
        ((u.val, w0, bi, bv), (gL, gT, g1, g2, wA)), sI, sG, sO, sW) stk :=
    .nop hsz16 hact16 (by rw [hnxt16]; exact hB18)
  have heq : ctx.tGate + ctx.tWeight + 4 + f27 =
      ctx.tGate + 1 + (ctx.tWeight + 1 + f27 + 1) + 1 := by omega
  rw [heq]
  refine ⟨hB16, ?_⟩
  rw [acceptCount_nop _ _ _ hact16, hnxt16, hA18, hnxt18,
    acceptCount_nop _ _ _ hact17, hnxt17, hA20, hnxt20, hA27]

end DFSProof

end Papers.arxiv_2512_09374
