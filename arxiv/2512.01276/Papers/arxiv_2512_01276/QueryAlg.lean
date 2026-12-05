module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "Samplability makes learning easier", arXiv:2512.01276,
   https://arxiv.org/abs/2512.01276. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2512_01276.Defs
public import Papers.arxiv_2512_01276.SpacVsPac

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2512_01276.Prelims

/-!
# Adaptive Query Algorithms and Oracle Finding Lower Bound (`arXiv:2512.01276`)

This module formalizes the adaptive query-tree model and Section 6.2.1 (`Hardness.tex:109-229`):

- `QueryAlg`: adaptive `q`-query oracle decision trees (`QueryAlg.eval`, `QueryAlg.ofCircuit`,
  `QueryAlg.liftBlock`).
- `clm_oracle_binomial` (`Hardness.tex:124-138`): any randomized `q`-query algorithm querying a
  `δ`-biased random oracle outputs `k` distinct accepting inputs with probability at most
  `Pr[Bin(q + k, δ) ≥ k]`.
- `lem_oracle_LB` (`Hardness.tex:109-119`): explicit size-`O(n log(1/δ))` oracle circuit `C^O`
  such that (1) any `q`-query algorithm with `q ≤ k / (16 δ)` finds `k` distinct accepting inputs
  with probability `≤ exp(-k / 6)`, and (2) `|(C^O)^{-1}(1)| ≥ δ * 2^n` with probability
  `≥ 1 - exp(-δ * 2^n / 4)`.
-/

public section

namespace Papers.arxiv_2512_01276

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open Cslib.MachineLearning.PACLearning
open scoped BigOperators ENNReal

/-! ### Adaptive `q`-Query Algorithms -/

/-- A deterministic adaptive `q`-query oracle algorithm making `q` queries of type `α` receiving
answers of type `β`, and producing an output of type `γ`. -/
inductive QueryAlg (α β γ : Type*) : ℕ → Type _ where
  /-- Return output without further queries. -/
  | done (out : γ) : QueryAlg α β γ 0
  /-- Query `x : α` and branch adaptively on the oracle answer `b : β`. -/
  | query {q : ℕ} (x : α) (next : β → QueryAlg α β γ q) : QueryAlg α β γ (q + 1)

/-- Evaluate a deterministic `q`-query algorithm against an oracle `O : α → β`. -/
def QueryAlg.eval {α β γ : Type*} : ∀ {q : ℕ}, QueryAlg α β γ q → (α → β) → γ
  | _, .done out, _ => out
  | _, .query x next, O => (next (O x)).eval O

/-- Evaluating a `done` query algorithm returns its output. -/
@[simp]
theorem QueryAlg.eval_done {α β γ : Type*} (out : γ) (O : α → β) :
    (QueryAlg.done (α := α) (β := β) out).eval O = out := by rfl

/-- Evaluating a `query` node queries `O x` and continues with `next (O x)`. -/
@[simp]
theorem QueryAlg.eval_query {α β γ : Type*} {q : ℕ} (x : α) (next : β → QueryAlg α β γ q)
    (O : α → β) : (QueryAlg.query x next).eval O = (next (O x)).eval O := by rfl

/-- Map the output of a `q`-query algorithm. -/
def QueryAlg.map {α β γ γ' : Type*} (f : γ → γ') : ∀ {q : ℕ}, QueryAlg α β γ q → QueryAlg α β γ' q
  | _, .done out => .done (f out)
  | _, .query x next => .query x fun b => (next b).map f

/-- `QueryAlg.eval` commutes with `QueryAlg.map`. -/
theorem QueryAlg.eval_map {α β γ γ' : Type*} (f : γ → γ') {q : ℕ} (T : QueryAlg α β γ q)
    (O : α → β) : (T.map f).eval O = f (T.eval O) := by
  induction T with
  | done out => rfl
  | query x next ih => exact ih (O x)

/-- Sequentially compose two adaptive query algorithms, adding their query budgets. -/
def QueryAlg.bind {α β γ γ' : Type*} :
    ∀ {q₁ q₂ : ℕ}, QueryAlg α β γ q₁ → (γ → QueryAlg α β γ' q₂) → QueryAlg α β γ' (q₁ + q₂)
  | 0, q₂, .done out, f => (Nat.zero_add q₂).symm ▸ f out
  | q₁ + 1, q₂, .query x next, f =>
    (Nat.succ_add q₁ q₂).symm ▸ .query x fun b => (next b).bind f

/-- `QueryAlg.eval` of a sequential bind. -/
theorem QueryAlg.eval_bind {α β γ γ' : Type*} {q₁ q₂ : ℕ} (T : QueryAlg α β γ q₁)
    (f : γ → QueryAlg α β γ' q₂) (O : α → β) :
    (T.bind f).eval O = (f (T.eval O)).eval O := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (U : QueryAlg α β γ' a), (h ▸ U).eval O = U.eval O := by
    rintro _ _ rfl _; rfl
  induction T with
  | done out =>
    rw [QueryAlg.bind, hcast]
    rfl
  | query x next ih =>
    rw [QueryAlg.bind, hcast, QueryAlg.eval, QueryAlg.eval]
    exact ih (O x)

/-- Run a family of `m` query algorithms sequentially, collecting all `m` outputs. -/
def QueryAlg.seqFin {α β γ : Type*} :
    ∀ {m q : ℕ}, (Fin m → QueryAlg α β γ q) → QueryAlg α β (Fin m → γ) (m * q)
  | 0, q, _ => (Nat.zero_mul q).symm ▸ .done Fin.elim0
  | m + 1, q, f =>
    (Nat.succ_mul m q).symm ▸ (QueryAlg.seqFin (fun i : Fin m => f i.castSucc)).bind fun prev =>
      (f (Fin.last m)).map fun last => Fin.snoc prev last

/-- `QueryAlg.eval` of `QueryAlg.seqFin` evaluates each component algorithm independently. -/
theorem QueryAlg.eval_seqFin {α β γ : Type*} {m q : ℕ} (f : Fin m → QueryAlg α β γ q)
    (O : α → β) : (QueryAlg.seqFin f).eval O = fun i => (f i).eval O := by
  induction m with
  | zero =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (U : QueryAlg α β (Fin 0 → γ) a),
        (h ▸ U).eval O = U.eval O := by rintro _ _ rfl _; rfl
    rw [QueryAlg.seqFin, hcast]
    funext i; exact i.elim0
  | succ m ih =>
    have hcast : ∀ {a b : ℕ} (h : a = b) (U : QueryAlg α β (Fin (m + 1) → γ) a),
        (h ▸ U).eval O = U.eval O := by rintro _ _ rfl _; rfl
    rw [QueryAlg.seqFin, hcast, QueryAlg.eval_bind, QueryAlg.eval_map, ih]
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp

/-- Compile a `Program (oracleSignature w) ℓ g` into a `QueryAlg` computing its full wire trace
using `p.cost (oracle ↦ 1, bool ↦ 0)` queries. -/
def QueryAlg.ofProgram {w ℓ : ℕ} :
    ∀ {g : ℕ} (p : Program (oracleSignature w) ℓ g), BitString ℓ →
      QueryAlg (BitString w) Bool (Wire ℓ g → Bool)
        (p.cost fun | .bool _ => 0 | .oracle => 1)
  | 0, .empty, x => .done fun
      | .input i => x i
      | .gate j => j.elim0
  | _ + 1, .gate p ⟨.bool op, lins⟩, x =>
    (QueryAlg.ofProgram p x).map fun tr w => match w with
      | .input i => x i
      | .gate j =>
        Fin.lastCases (Boolean.interpretation op (fun i => tr (lins i)))
          (fun j' => tr (.gate j')) j
  | _ + 1, .gate p ⟨.oracle, lins⟩, x =>
    (QueryAlg.ofProgram p x).bind fun tr =>
      QueryAlg.query (fun i : Fin w => tr (lins i)) fun b =>
        QueryAlg.done fun w => match w with
          | .input i => x i
          | .gate j => Fin.lastCases b (fun j' => tr (.gate j')) j

/-- Correctness of `QueryAlg.ofProgram`. -/
theorem QueryAlg.eval_ofProgram {w ℓ : ℕ} {g : ℕ} (p : Program (oracleSignature w) ℓ g)
    (x : BitString ℓ) (O : BitString w → Bool) :
    (QueryAlg.ofProgram p x).eval O = p.trace (oracleInterpretation O) x := by
  induction p with
  | empty =>
    funext w; cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    cases line with | mk lop lins =>
    cases lop with
    | bool op =>
      change (QueryAlg.map _ (QueryAlg.ofProgram p x)).eval O = _
      rw [QueryAlg.eval_map, ih]
      funext w; cases w with
      | input i => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.lastCases_last]
          change _ = (p.gate ⟨.bool op, lins⟩).eval (oracleInterpretation O) x (Fin.last _)
          rw [Program.eval_gate_last, Line.eval, oracleInterpretation_bool]
          congr 1
        · simp
    | oracle =>
      change ((QueryAlg.ofProgram p x).bind _).eval O = _
      rw [QueryAlg.eval_bind, ih]
      simp only [QueryAlg.eval_query, QueryAlg.eval_done]
      funext w; cases w with
      | input i => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.lastCases_last]
          change _ = (p.gate ⟨.oracle, lins⟩).eval (oracleInterpretation O) x (Fin.last _)
          rw [Program.eval_gate_last, Line.eval, oracleInterpretation_oracle]
          congr 1
        · simp

/-- Compile an oracle circuit `C` on fixed input `x` into a `QueryAlg` making `oracleQueryCount C`
queries. -/
def QueryAlg.ofCircuit {w ℓ m : ℕ} (C : Circuit (oracleSignature w) ℓ m) (x : BitString ℓ) :
    QueryAlg (BitString w) Bool (BitString m) (oracleQueryCount C) :=
  (oracleQueryCount_eq_cost C).symm ▸
    (QueryAlg.ofProgram C.program x).map fun tr j => tr (C.outputs j)

/-- Correctness of `QueryAlg.ofCircuit`. -/
theorem QueryAlg.eval_ofCircuit {w ℓ m : ℕ} (C : Circuit (oracleSignature w) ℓ m)
    (x : BitString ℓ) (O : BitString w → Bool) :
    (QueryAlg.ofCircuit C x).eval O = C.eval (oracleInterpretation O) x := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (U : QueryAlg (BitString w) Bool (BitString m) a),
      (h ▸ U).eval O = U.eval O := by rintro _ _ rfl _; rfl
  rw [QueryAlg.ofCircuit, hcast, QueryAlg.eval_map, QueryAlg.eval_ofProgram]; rfl

/-- Compile a `q`-query algorithm over `BitString (n + r) → Bool` into a `q`-query algorithm over
the block oracle `BitString n → (BitString r → Bool)` (`Hardness.tex:173-175`). -/
def QueryAlg.liftBlock {n r : ℕ} {γ : Type*} :
    ∀ {q : ℕ}, QueryAlg (BitString (n + r)) Bool γ q →
      QueryAlg (BitString n) (BitString r → Bool) γ q
  | _, .done out => .done out
  | _, .query xy next =>
    .query (fun i : Fin n => xy (Fin.castAdd r i)) fun f =>
      (next (f (fun j : Fin r => xy (Fin.natAdd n j)))).liftBlock

/-- Evaluating `liftBlock` on a curried oracle agrees with evaluating on the uncurried oracle. -/
theorem QueryAlg.eval_liftBlock {n r : ℕ} {γ : Type*} {q : ℕ}
    (T : QueryAlg (BitString (n + r)) Bool γ q) (O : BitString (n + r) → Bool) :
    T.liftBlock.eval (fun x y => O (Fin.append x y)) = T.eval O := by
  induction T with
  | done out => rfl
  | query xy next ih =>
    dsimp only [QueryAlg.liftBlock, QueryAlg.eval]
    have happ : Fin.append (fun i : Fin n => xy (Fin.castAdd r i))
        (fun j : Fin r => xy (Fin.natAdd n j)) = xy := by
      funext k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
    rw [happ]
    exact ih (O xy)

/-! ### Exact Binomial Tail Function and Claim `clm:oracle-binomial` -/

/-- Exact binomial upper tail `Pr[Bin(m, δ) ≥ k]`, defined recursively via Pascal's identity. -/
noncomputable def binTail (δ : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => δ * binTail δ m k + (1 - δ) * binTail δ m (k + 1)

/-- `binTail δ m k` agrees with the exact `PMF.pi` binomial upper tail probability for
`δ ∈ [0, 1]`. -/
theorem binTail_eq_bernoulli_prob {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m k : ℕ, binTail δ m k =
      ((Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF δ hδ0 hδ1).toOuterMeasure
        {v | k ≤ (Finset.univ.filter fun i : Fin m => v i = true).card}).toReal := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k with
    | zero =>
      simp only [binTail, Nat.zero_le, Set.ofPred_true]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_univ, ↓reduceIte, Cslib.Probability.PMF.sum_toReal]
    | succ k =>
      have hempty : {v : Fin 0 → Bool |
          k + 1 ≤ (Finset.univ.filter fun i : Fin 0 => v i = true).card} = ∅ := by
        ext v; simp
      rw [hempty]
      simp [binTail]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      simp only [binTail, Nat.zero_le, Set.ofPred_true]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_univ, ↓reduceIte, Cslib.Probability.PMF.sum_toReal]
    | succ k =>
      simp only [binTail, ih k, ih (k + 1)]
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun v => (v 0, fun i => v i.succ)
          invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          left_inv := fun v => funext fun i => by cases i using Fin.cases <;> rfl
          right_inv := fun ⟨b, w⟩ => Prod.ext rfl rfl }
      rw [Fintype.sum_equiv e _
        (fun (p : Bool × (Fin m → Bool)) =>
          if k + 1 ≤ (Finset.univ.filter fun i : Fin (m + 1) => e.symm p i = true).card
          then ((Cslib.Probability.PMF.pi fun _ : Fin (m + 1) => bernoulliPMF δ hδ0 hδ1)
            (e.symm p)).toReal else 0)
        (fun v => by
          simp only [Set.mem_ofPred_eq, e.symm_apply_apply]
          by_cases h : k + 1 ≤ (Finset.univ.filter fun i : Fin (m + 1) => v i = true).card <;>
            simp [h])]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hpi (b : Bool) (w : Fin m → Bool) :
          ((Cslib.Probability.PMF.pi fun _ : Fin (m + 1) => bernoulliPMF δ hδ0 hδ1)
            (e.symm (b, w))).toReal =
          ((bernoulliPMF δ hδ0 hδ1) b).toReal *
            ((Cslib.Probability.PMF.pi fun _ : Fin m => bernoulliPMF δ hδ0 hδ1) w).toReal := by
        rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ,
          ENNReal.toReal_mul]; rfl
      have hcard_cons (b : Bool) (w : Fin m → Bool) :
          (Finset.univ.filter fun i : Fin (m + 1) => e.symm (b, w) i = true).card =
          (if b = true then 1 else 0) + (Finset.univ.filter fun i : Fin m => w i = true).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]; rfl
      simp_rw [hpi, hcard_cons]
      have htrue : (bernoulliPMF δ hδ0 hδ1 true).toReal = δ :=
        bernoulliPMF_true_toReal δ hδ0 hδ1
      have hfalse : (bernoulliPMF δ hδ0 hδ1 false).toReal = 1 - δ :=
        bernoulliPMF_false_toReal δ hδ0 hδ1
      simp only [htrue, hfalse, ↓reduceIte, Bool.false_eq_true, zero_add, Set.mem_ofPred_eq]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : k + 1 ≤ 1 + (Finset.univ.filter fun i : Fin m => w i = true).card ↔
            k ≤ (Finset.univ.filter fun i : Fin m => w i = true).card := by omega
        by_cases h : k ≤ (Finset.univ.filter fun i : Fin m => w i = true).card
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, mul_zero]
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h : k + 1 ≤ (Finset.univ.filter fun i : Fin m => w i = true).card
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem binTail_self {δ : ℝ} : ∀ k : ℕ, binTail δ k k = δ ^ k
  | 0 => by simp [binTail]
  | k + 1 => by
    have hgt : ∀ m r : ℕ, m < r → binTail δ m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ r => rfl
      | succ m ihm =>
        intro r hr; cases r with
        | zero => omega
        | succ r => simp [binTail, ihm r (by omega), ihm (r + 1) (by omega)]
    simp [binTail, binTail_self k, hgt k (k + 1) (by omega), pow_succ']

private theorem binTail_mono_m {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m k : ℕ, binTail δ m k ≤ binTail δ (m + 1) k := by
  intro m
  induction m with
  | zero =>
    intro k; cases k with
    | zero => simp [binTail]
    | succ k =>
      simp only [binTail]
      have h0 : 0 ≤ binTail δ 0 k := by cases k <;> simp [binTail]
      nlinarith
  | succ m ih =>
    intro k; cases k with
    | zero => simp [binTail]
    | succ k =>
      conv_lhs => rw [binTail]
      conv_rhs => rw [binTail]
      have h1 := ih k
      have h2 := ih (k + 1)
      nlinarith

/-- Generalized **Claim `clm:oracle-binomial`** (`Hardness.tex:124-138`): for any finite answer
alphabet `β` with per-point distribution `ν` and acceptance predicate `good : β → Bool` with
`Pr[good b = true] = δ`, any deterministic `q`-query algorithm `T` outputs `k` distinct points
`x₁, …, x_k` with `good (O x_i) = true` with probability at most `binTail δ (q + k) k`. -/
theorem queryAlg_distinct_hits_le {α β : Type*} [Fintype α] [Finite β]
    (ν : PMF β) (good : β → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ_eq : (ν.toOuterMeasure {b | good b = true}).toReal = δ)
    {k q : ℕ} (T : QueryAlg α β (Fin k → α) q) :
    ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
      {O | Function.Injective (T.eval O) ∧ ∀ j : Fin k, good (O (T.eval O j)) = true}).toReal ≤
      binTail δ (q + k) k := by
  classical
  have : Fintype β := Fintype.ofFinite β
  -- Division-free conditioning identity for a product measure at coordinate `x`.
  have hpi_cond (x : α) (E : (α → β) → Prop) :
      ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure {O | E O}).toReal =
      ∑ b : β, (ν b).toReal *
        ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
          {O | E (Function.update O x b)}).toReal := by
    let Sx : Finset α := Finset.univ.erase x
    let e : (α → β) ≃ β × (Sx → β) :=
      { toFun := fun O => (O x, fun y => O y.1)
        invFun := fun p y => if h : y =
          x then p.1 else p.2 ⟨y, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
        left_inv := fun O => funext fun y => by by_cases h : y = x <;> simp [h]
        right_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨y, hy⟩ => by
          simp [(Finset.mem_erase.mp hy).1]) }
    have hpi_factor (O : α → β) :
        ((Cslib.Probability.PMF.pi fun _ : α => ν) O).toReal =
        (ν (O x)).toReal * ∏ y : Sx, (ν (O y.1)).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ (fun y : α => (ν (O y)).toReal) (Finset.mem_univ x),
        ← Finset.prod_coe_sort Sx (fun y : α => (ν (O y)).toReal)]
    have hinner (b : β) :
        ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
          {O | E (Function.update O x b)}).toReal =
        ∑ r : Sx → β, if E (e.symm (b, r)) then ∏ y : Sx, (ν (r y)).toReal else 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Fintype.sum_equiv e _ (fun p => if E (Function.update (e.symm p) x b) then
        (ν p.1).toReal * ∏ y : Sx, (ν (p.2 y)).toReal else 0) (fun O => by
          simp only [Set.mem_ofPred_eq, e.symm_apply_apply, hpi_factor]; rfl)]
      rw [Fintype.sum_prod_type]
      have hupd (b' : β) (r : Sx → β) : Function.update (e.symm (b', r)) x b = e.symm (b, r) := by
        funext y; by_cases h : y = x <;> simp [e, h]
      simp_rw [hupd]
      have hfac (b' : β) :
          ∑ r : Sx → β, (if E (e.symm (b, r)) then (ν b').toReal * ∏ y : Sx,
            (ν (r y)).toReal else 0) =
          (ν b').toReal * ∑ r : Sx →
            β, if E (e.symm (b, r)) then ∏ y : Sx, (ν (r y)).toReal else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      simp_rw [hfac, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    simp_rw [hinner]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Fintype.sum_equiv e _ (fun p => if E (e.symm p) then
      (ν p.1).toReal * ∏ y : Sx, (ν (p.2 y)).toReal else 0) (fun O => by
        simp only [Set.mem_ofPred_eq, e.symm_apply_apply, hpi_factor]; rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  -- Strengthened induction over already-queried set `Q` and fixed answers `ans : ∀ x ∈ Q, β`.
  have hcond : ∀ (q : ℕ) (T : QueryAlg α β (Fin k → α) q) (Q : Finset α) (ans : ∀ x ∈ Q, β),
      let Q1 := (Q.attach.filter fun x => good (ans x.1 x.2) = true).card
      let need := k - Q1
      let patch (O : α → β) (x : α) : β := if h : x ∈ Q then ans x h else O x
      ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
        {O | Function.Injective (T.eval (patch O)) ∧
          ∀ j : Fin k, good (patch O (T.eval (patch O) j)) = true}).toReal ≤
        binTail δ (q + need) need := by
    intro q
    induction q with
    | zero =>
      intro T Q ans
      cases T with | done out =>
      intro Q1 need patch
      dsimp only [QueryAlg.eval]
      by_cases hgood_out : Function.Injective out ∧
          ∀ j : Fin k, ∀ hj : out j ∈ Q, good (ans (out j) hj) = true
      · let U : Finset α := (Finset.univ.image out) \ Q
        have hU_ge : need ≤ U.card := by
          have himg : (Finset.univ.image out).card = k := by
            rw [Finset.card_image_of_injective _ hgood_out.1, Finset.card_univ, Fintype.card_fin]
          have hinter : ((Finset.univ.image out) ∩ Q).card ≤ Q1 := by
            let sub := Q.attach.filter fun x => x.1 ∈ Finset.univ.image out
            have heq_sub : ((Finset.univ.image out) ∩ Q).card = sub.card := by
              refine Finset.card_bij
                (fun x hx => ⟨x, (Finset.mem_inter.mp hx).2⟩)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                  (Finset.mem_inter.mp hx).1⟩)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun z hz => ⟨z.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz).2, z.2⟩, rfl⟩)
            rw [heq_sub]
            refine Finset.card_le_card fun z hz => ?_
            have hzimg : z.1 ∈ Finset.univ.image out := (Finset.mem_filter.mp hz).2
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzimg
            refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
            have hjQ : out j ∈ Q := hj.symm ▸ z.2
            have hgj := hgood_out.2 j hjQ
            simpa [hj] using hgj
          have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ.image out) Q
          dsimp only [U, need]; omega
        have hsub : {O : α → β | Function.Injective out ∧
            ∀ j : Fin k, good (patch O (out j)) = true} ⊆
            {O : α → β | ∀ x ∈ U, good (O x) = true} := by
          intro O ⟨_, hall⟩ x hx
          obtain ⟨hximg, hxnotQ⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hximg
          have hj := hall j
          simpa [patch, hxnotQ] using hj
        have hprob_U : ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
            {O : α → β | ∀ x ∈ U, good (O x) = true}).toReal = δ ^ U.card := by
          rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
          have hsum_prod :
              ∑ O : α → β, (if ∀ x ∈ U, good (O x) = true then
                ((Cslib.Probability.PMF.pi fun _ : α => ν) O).toReal else 0) =
              ∏ x : α, ∑ b : β, (ν b).toReal *
                (if x ∈ U → good b = true then (1 : ℝ) else 0) := by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun O _ => ?_
            rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
            by_cases hO : ∀ x ∈ U, good (O x) = true
            · rw [ite_eq_left hO]
              have hp1 : ∏ x : α, (if x ∈ U → good (O x) = true then (1 : ℝ) else 0) = 1 :=
                Finset.prod_eq_one fun x _ => ite_eq_left (hO x)
              rw [hp1, mul_one]
            · rw [ite_eq_right hO]
              push Not at hO
              obtain ⟨x, hxU, hxg⟩ := hO
              have hp0 : ∏ y : α, (if y ∈ U → good (O y) = true then (1 : ℝ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right (fun h => hxg (h hxU)))
              rw [hp0, mul_zero]
          trans ∑ O : α → β, if ∀ x ∈ U, good (O x) = true
            then ((Cslib.Probability.PMF.pi fun _ : α => ν) O).toReal else 0
          · exact Finset.sum_congr rfl fun O _ => by
              by_cases hO : ∀ x ∈ U, good (O x) = true <;> simp [hO]
          rw [hsum_prod]
          have hfactor (x : α) :
              ∑ b : β, (ν b).toReal * (if x ∈ U → good b = true then (1 : ℝ) else 0) =
              if x ∈ U then δ else 1 := by
            by_cases hxU : x ∈ U
            · rw [ite_eq_left hxU, ← hδ_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : good b = true <;> simp [hxU, hb]
            · rw [ite_eq_right hxU]
              have : ∀ b : β, (ν b).toReal * (if x ∈ U → good b = true then (1 : ℝ) else 0) =
                  (ν b).toReal := fun b => by simp [hxU]
              simp_rw [this, Cslib.Probability.PMF.sum_toReal]
          simp_rw [hfactor]
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
        rw [hprob_U, zero_add, binTail_self]
        exact pow_le_pow_of_le_one hδ0 hδ1 hU_ge
      · have hempty : {O : α → β | Function.Injective out ∧
            ∀ j : Fin k, good (patch O (out j)) = true} = ∅ := by
          ext O; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨hinj, hall⟩
          exact hgood_out ⟨hinj, fun j hjQ => by simpa [patch, hjQ] using hall j⟩
        rw [hempty, zero_add, binTail_self]
        simp [pow_nonneg hδ0]
    | succ q ih =>
      intro T Q ans
      cases T with | query x next =>
      intro Q1 need patch
      by_cases hxQ : x ∈ Q
      · have heq_set : {O : α → β | Function.Injective ((QueryAlg.query x next).eval (patch O)) ∧
            ∀ j : Fin k, good (patch O ((QueryAlg.query x next).eval (patch O) j)) = true} =
            {O : α → β | Function.Injective ((next (ans x hxQ)).eval (patch O)) ∧
              ∀ j : Fin k, good (patch O ((next (ans x hxQ)).eval (patch O) j)) = true} := by
          ext O; simp [QueryAlg.eval, patch, hxQ]
        rw [heq_set]
        exact (ih (next (ans x hxQ)) Q ans).trans
          (by rw [Nat.succ_add]; exact binTail_mono_m hδ0 hδ1 _ _)
      · rw [hpi_cond x]
        cases hneed : need with
        | zero =>
          simp only [binTail]
          calc ∑ b : β,
            (ν b).toReal * ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure _).toReal
              ≤ ∑ b : β, (ν b).toReal * 1 := Finset.sum_le_sum fun b _ =>
                mul_le_mul_of_nonneg_left (Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
        | succ r =>
          have hbranch (b : β) :
              ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure
                {O | Function.Injective
                    ((QueryAlg.query x next).eval (patch (Function.update O x b))) ∧
                  ∀ j : Fin k, good (patch (Function.update O x b)
                    ((QueryAlg.query x next).eval (patch (Function.update O x b)) j)) =
                      true}).toReal ≤
              if good b = true then binTail δ (q + r) r else binTail δ (q + (r + 1)) (r + 1) := by
            let Q' : Finset α := insert x Q
            let ans' : ∀ y ∈ Q', β := fun y hy =>
              if h : y = x then b else ans y ((Finset.mem_insert.mp hy).resolve_left h)
            have hpatch_eq (O : α → β) :
                patch (Function.update O x b) = fun y => if h : y ∈ Q' then ans' y h else O y := by
              funext y
              by_cases hyx : y = x
              · subst hyx; simp [patch, hxQ, Q', ans']
              · by_cases hyQ : y ∈ Q
                · simp [patch, hyQ, Q', ans', hyx]
                · simp [patch, hyQ, Q', hyx]
            have heval_eq (O : α → β) :
                (QueryAlg.query x next).eval (patch (Function.update O x b)) =
                (next b).eval (fun y => if h : y ∈ Q' then ans' y h else O y) := by
              rw [QueryAlg.eval, hpatch_eq O]
              dsimp only
              have hval : (if h : x ∈ Q' then ans' x h else O x) = b := by simp [Q', ans']
              rw [hval]
            have hih := ih (next b) Q' ans'
            have hQ1' : (Q'.attach.filter fun y => good (ans' y.1 y.2) = true).card =
                Q1 + if good b = true then 1 else 0 := by
              have hsplit : (Q'.attach.filter fun y => good (ans' y.1 y.2) = true).card =
                  ((Q'.attach.filter fun y => good (ans' y.1 y.2) = true).filter fun y => y.1 =
                    x).card +
                  ((Q'.attach.filter fun y => good (ans' y.1 y.2) =
                    true).filter fun y => y.1 ≠ x).card :=
                (Finset.card_filter_add_card_filter_not (fun y : {y // y ∈ Q'} => y.1 = x)).symm
              have h1 : ((Q'.attach.filter fun y => good (ans' y.1 y.2) = true).filter
                  fun y => y.1 = x).card = if good b = true then 1 else 0 := by
                by_cases hb : good b = true
                · rw [ite_eq_left hb, Finset.card_eq_one]
                  refine ⟨⟨x, Finset.mem_insert_self x Q⟩, ?_⟩
                  ext ⟨y, hy⟩
                  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_singleton,
                    Subtype.mk.injEq]
                  exact ⟨fun h => h.2, fun h => by subst h; simp [ans', hb]⟩
                · rw [ite_eq_right hb, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro ⟨y, hy⟩ hmem
                  simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hmem
                  rcases hmem with ⟨hg, rfl⟩
                  simp [ans', hb] at hg
              have h2 : ((Q'.attach.filter fun y => good (ans' y.1 y.2) = true).filter
                  fun y => y.1 ≠ x).card = Q1 := by
                refine Finset.card_bij
                  (fun y hy => ⟨y.1,
                    (Finset.mem_insert.mp y.2).resolve_left (Finset.mem_filter.mp hy).2⟩)
                  (fun y hy => by
                    obtain ⟨hy1, hne⟩ := Finset.mem_filter.mp hy
                    have hg := (Finset.mem_filter.mp hy1).2
                    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
                    simpa [ans', hne] using hg)
                  (fun y₁ _ y₂ _ h => Subtype.ext (Subtype.mk.inj h))
                  (fun z hz => ⟨⟨z.1, Finset.mem_insert_of_mem z.2⟩, by
                    have hzx : z.1 ≠ x := fun h => hxQ (h ▸ z.2)
                    have hg := (Finset.mem_filter.mp hz).2
                    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
                    exact ⟨by simpa [ans', hzx] using hg, hzx⟩, rfl⟩)
              omega
            have hset_eq : {O : α →
              β | Function.Injective
                  ((QueryAlg.query x next).eval (patch (Function.update O x b))) ∧
                  ∀ j : Fin k, good (patch (Function.update O x b)
                    ((QueryAlg.query x next).eval (patch (Function.update O x b)) j)) = true} =
                {O : α → β | Function.Injective
                    ((next b).eval (fun y => if h : y ∈ Q' then ans' y h else O y)) ∧
                  ∀ j : Fin k, good ((fun y => if h : y ∈ Q' then ans' y h else O y)
                    ((next b).eval (fun y => if h : y ∈ Q' then ans' y h else O y) j)) = true} := by
              ext O; simp only [Set.mem_ofPred_eq]; rw [heval_eq O, hpatch_eq O]
            rw [hset_eq]
            refine hih.trans_eq ?_
            by_cases hb : good b = true
            · rw [ite_eq_left hb]
              have hneed' : k - (Q'.attach.filter fun y => good (ans' y.1 y.2) = true).card =
                r := by
                rw [hQ1', ite_eq_left hb]; dsimp only [need] at hneed; omega
              rw [hneed']
            · rw [ite_eq_right hb]
              have hneed' : k - (Q'.attach.filter fun y => good (ans' y.1 y.2) = true).card =
                r + 1 := by
                rw [hQ1', ite_eq_right hb, add_zero]; exact hneed
              rw [hneed']
          have hsum_δ : ∑ b : β, (if good b = true then (ν b).toReal else 0) = δ := by
            rw [← hδ_eq, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : good b = true <;> simp [hb]
          have hsum_1δ : ∑ b : β, (if good b = true then (0 : ℝ) else (ν b).toReal) = 1 - δ := by
            have hadd : (∑ b : β, if good b = true then (ν b).toReal else 0) +
                (∑ b : β, if good b = true then (0 : ℝ) else (ν b).toReal) = 1 := by
              rw [← Finset.sum_add_distrib]
              have : ∀ b : β, (if good b = true then (ν b).toReal else 0) +
                  (if good b = true then (0 : ℝ) else (ν b).toReal) = (ν b).toReal := fun b => by
                split_ifs <;> ring
              simp_rw [this, Cslib.Probability.PMF.sum_toReal]
            linarith
          calc ∑ b : β,
            (ν b).toReal * ((Cslib.Probability.PMF.pi fun _ : α => ν).toOuterMeasure _).toReal
              ≤ ∑ b : β, (ν b).toReal *
                  (if good b = true then binTail δ (q + r) r else binTail δ (q + (r + 1)) (r +
                    1)) :=
                Finset.sum_le_sum fun b _ =>
                  mul_le_mul_of_nonneg_left (hbranch b) ENNReal.toReal_nonneg
            _ = (∑ b : β, if good b = true then (ν b).toReal else 0) * binTail δ (q + r) r +
                (∑ b : β, if good b =
                  true then (0 : ℝ) else (ν b).toReal) * binTail δ (q + (r + 1)) (r + 1) := by
                rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
            _ = δ * binTail δ (q + r) r + (1 - δ) * binTail δ (q + (r + 1)) (r + 1) := by
                rw [hsum_δ, hsum_1δ]
            _ ≤ δ * binTail δ (q + (r + 1)) r + (1 - δ) * binTail δ (q + (r + 1)) (r + 1) := by
                gcongr
                exact binTail_mono_m hδ0 hδ1 (q + r) r
            _ = binTail δ ((q + 1) + (r + 1)) (r + 1) := by
                rw [show (q + 1) + (r + 1) = (q + (r + 1)) + 1 by omega, binTail]
  simpa using hcond q T ∅ (fun _ hx => (Finset.notMem_empty _ hx).elim)

/-- **Claim `clm:oracle-binomial`** (`Hardness.tex:124-138`): for any randomized `q`-query
algorithm (represented as a distribution over deterministic `q`-query decision trees) querying a
`δ`-biased random oracle `O : {0, 1}^n → {0, 1}`, the probability that it outputs `k` distinct
accepting inputs `x^(1), …, x^(k) ∈ O⁻¹(1)` is at most `Pr[Bin(q + k, δ) ≥ k]`. -/
theorem clm_oracle_binomial {n q k : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {ι : Type*} [Finite ι] (ρ : PMF ι)
    (T : ι → QueryAlg (BitString n) Bool (Fin k → BitString n) q) :
    (((bernoulliSetDist n δ hδ0 hδ1).bind fun O => ρ.map fun i => (O, i)).toOuterMeasure
      {p | Function.Injective ((T p.2).eval p.1) ∧
        ∀ j : Fin k, p.1 ((T p.2).eval p.1 j) = true}).toReal ≤
      binTail δ (q + k) k := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hδ_eq : ((bernoulliPMF δ hδ0 hδ1).toOuterMeasure {b | b = true}).toReal = δ := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, add_zero,
      bernoulliPMF_true_toReal]
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type_right]
  refine le_of_eq_of_le (b := ∑ i : ι, (ρ i).toReal * ((bernoulliSetDist n δ hδ0 hδ1).toOuterMeasure
      {O | Function.Injective ((T i).eval O) ∧
        ∀ j : Fin k, O ((T i).eval O j) = true}).toReal) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
    simp only [Set.mem_ofPred_eq]
    by_cases h : Function.Injective ((T i).eval O) ∧ ∀ j : Fin k, O ((T i).eval O j) = true
    · rw [ite_eq_left h, ite_eq_left h, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · calc ∑ i : ι, (ρ i).toReal * ((bernoulliSetDist n δ hδ0 hδ1).toOuterMeasure _).toReal
        ≤ ∑ i : ι, (ρ i).toReal * binTail δ (q + k) k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by rw [bernoulliSetDist_eq_pi]
                exact queryAlg_distinct_hits_le (bernoulliPMF δ hδ0 hδ1) id hδ0 hδ1 hδ_eq (T i))
            ENNReal.toReal_nonneg
      _ = binTail δ (q + k) k := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-! ### Lemma `lem:oracle-LB` (`Hardness.tex:109-119`) -/

/-- Build an oracle circuit `C^O(x) = ⋀_{j < ℓ} O(x, S j)` of wire size `≤ ℓ * (n + r + 1) + 3`. -/
private def buildAndOracleCircuit {n r ℓ : ℕ} (hn : 1 ≤ n) (S : Fin ℓ → BitString r) :
    {C : Circuit (oracleSignature (n + r)) n 1 //
      oracleWireSize C ≤ ℓ * (n + r + 1) + 3 ∧
      oracleQueryCount C ≤ ℓ ∧
      ∀ (O : BitString (n + r) → Bool) (x : BitString n),
        C.eval (oracleInterpretation O) x 0 = decide (∀ j : Fin ℓ, O (Fin.append x (S j)) =
          true)} := by
  let p0 : Program (oracleSignature (n + r)) n 2 :=
    Program.gate (Program.gate Program.empty ⟨OracleOp.bool (.const false), Fin.elim0⟩)
      ⟨OracleOp.bool (.const true), Fin.elim0⟩
  have hp0_false (O : BitString (n + r) → Bool) (x : BitString n) :
      p0.trace (oracleInterpretation O) x (.gate ⟨0, by decide⟩) = false := by
    have h1 := Program.trace_gate_castSucc
      (Program.gate (σ := oracleSignature (n + r)) Program.empty
        ⟨OracleOp.bool (.const false), Fin.elim0⟩)
      ⟨OracleOp.bool (.const true), Fin.elim0⟩ (oracleInterpretation O) x (.gate ⟨0, by decide⟩)
    have h2 := Program.eval_gate_last (σ := oracleSignature (n + r)) Program.empty
      ⟨OracleOp.bool (.const false), Fin.elim0⟩ (oracleInterpretation O) x
    calc p0.trace (oracleInterpretation O) x (.gate ⟨0, by decide⟩)
        = oracleInterpretation O (.bool (.const false)) _ := h1.trans h2
      _ = Boolean.interpretation (.const false) _ := oracleInterpretation_bool O (.const false) _
      _ = false := rfl
  have hp0_true (O : BitString (n + r) → Bool) (x : BitString n) :
      p0.trace (oracleInterpretation O) x (.gate ⟨1, by decide⟩) = true := by
    have h := Program.eval_gate_last
      (Program.gate (σ := oracleSignature (n + r)) Program.empty
        ⟨OracleOp.bool (.const false), Fin.elim0⟩)
      ⟨OracleOp.bool (.const true), Fin.elim0⟩ (oracleInterpretation O) x
    calc p0.trace (oracleInterpretation O) x (.gate ⟨1, by decide⟩)
        = oracleInterpretation O (.bool (.const true)) _ := by
          simpa [p0, Line.eval] using h
      _ = Boolean.interpretation (.const true) _ := oracleInterpretation_bool O (.const true) _
      _ = true := rfl
  let rec go : ∀ (m : ℕ) (hm : m ≤ ℓ),
      {p : Program (oracleSignature (n + r)) n (2 + 2 * m) //
        p.cost (fun | .bool _ => 1 | .oracle => max 1 (n + r)) = 2 + m * (max 1 (n + r) + 1) ∧
        p.cost (fun | .bool _ => 0 | .oracle => 1) = m ∧
        ∀ (O : BitString (n + r) → Bool) (x : BitString n),
          p.trace (oracleInterpretation O) x (.gate ⟨0, by omega⟩) = false ∧
          p.trace (oracleInterpretation O) x (.gate ⟨1, by omega⟩) = true ∧
          p.trace (oracleInterpretation O) x (.gate ⟨1 + 2 * m, by omega⟩) =
            decide (∀ j : Fin m, O (Fin.append x (S ⟨j.1, by omega⟩)) = true)}
    | 0, _ => ⟨p0, by simp [p0, Program.cost_gate, Program.cost_empty],
        by simp [p0, Program.cost_gate, Program.cost_empty],
        fun O x => ⟨hp0_false O x, hp0_true O x, (hp0_true O x).trans (by simp)⟩⟩
    | m + 1, hm =>
      let ⟨pm, hcm, hqm, htm⟩ := go m (by omega)
      let wireOf (k : Fin (n + r)) : Wire n (2 + 2 * m) :=
        Fin.addCases (fun i => .input i)
          (fun j => if S ⟨m, hm⟩ j then .gate ⟨1, by omega⟩ else .gate ⟨0, by omega⟩) k
      let p_q : Program (oracleSignature (n + r)) n (2 + 2 * m + 1) :=
        Program.gate pm ⟨.oracle, wireOf⟩
      let wPrev : Wire n (2 + 2 * m + 1) := .gate ⟨1 + 2 * m, by omega⟩
      let wCur : Wire n (2 + 2 * m + 1) := .gate ⟨2 + 2 * m, by omega⟩
      let p_and : Program (oracleSignature (n + r)) n (2 + 2 * (m + 1)) :=
        Program.gate p_q ⟨.bool .and, fun i => if i.1 = 0 then wPrev else wCur⟩
      ⟨p_and, by simp [p_and, p_q, Program.cost_gate, hcm]; ring,
        by simp [p_and, p_q, Program.cost_gate, hqm], fun O x => by
        obtain ⟨h0, h1, hacc⟩ := htm O x
        have hstep1 (w : Wire n (2 + 2 * m)) :
            p_q.trace (oracleInterpretation O) x w.castSucc =
              pm.trace (oracleInterpretation O) x w :=
          Program.trace_gate_castSucc _ _ _ _ _
        have hstep2 (w : Wire n (2 + 2 * m + 1)) :
            p_and.trace (oracleInterpretation O) x w.castSucc =
              p_q.trace (oracleInterpretation O) x w :=
          Program.trace_gate_castSucc _ _ _ _ _
        refine ⟨?_, ?_, ?_⟩
        · simpa [Wire.castSucc] using (hstep2 (.gate ⟨0, by omega⟩)).trans
            ((hstep1 (.gate ⟨0, by omega⟩)).trans h0)
        · simpa [Wire.castSucc] using (hstep2 (.gate ⟨1, by omega⟩)).trans
            ((hstep1 (.gate ⟨1, by omega⟩)).trans h1)
        · have hq_last : p_q.trace (oracleInterpretation O) x (.gate ⟨2 + 2 * m, by omega⟩) =
              O (Fin.append x (S ⟨m, hm⟩)) := by
            have := Program.eval_gate_last pm ⟨OracleOp.oracle, wireOf⟩ (oracleInterpretation O) x
            have hidx : (⟨2 + 2 * m, by omega⟩ : Fin (2 + 2 * m + 1)) = Fin.last _ :=
              Fin.ext (by simp [Fin.val_last])
            rw [hidx]
            change p_q.eval (oracleInterpretation O) x (Fin.last _) = _
            rw [this]
            simp only [Line.eval, oracleInterpretation_oracle]
            congr 1; funext k
            refine Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simp [wireOf, Wire.elim]
            · simp only [wireOf, Fin.append_right]
              by_cases hS : S ⟨m, hm⟩ j = true
              · simpa [hS, Wire.elim] using h1
              · simpa [hS, Wire.elim] using h0
          have hand_last : p_and.trace (oracleInterpretation O) x
              (.gate ⟨1 + 2 * (m + 1), by omega⟩) =
              (pm.trace (oracleInterpretation O) x (.gate ⟨1 + 2 * m, by omega⟩) &&
               p_q.trace (oracleInterpretation O) x (.gate ⟨2 + 2 * m, by omega⟩)) := by
            have := Program.eval_gate_last p_q
              ⟨OracleOp.bool .and, fun i => if i.1 = 0 then wPrev else wCur⟩
              (oracleInterpretation O) x
            have hidx : (⟨1 + 2 * (m + 1), by omega⟩ : Fin (2 + 2 * (m + 1))) =
                Fin.last (2 + 2 * m + 1) :=
              Fin.ext (by simp [Fin.val_last]; omega)
            rw [hidx]
            change p_and.eval (oracleInterpretation O) x (Fin.last (2 + 2 * m + 1)) = _
            rw [this]
            simp only [Line.eval, oracleInterpretation_bool_and, Function.comp_apply,
              Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
            congr 1
            simpa [wPrev, Wire.castSucc, Wire.elim] using hstep1 (.gate ⟨1 + 2 * m, by omega⟩)
          rw [hand_last, hacc, hq_last]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hall, hlast⟩ j
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · exact hlast
            · exact hall j'
          · intro hall
            exact ⟨fun j' => hall j'.castSucc, hall (Fin.last m)⟩⟩
  let ⟨p, hc, hq, ht⟩ := go ℓ le_rfl
  refine ⟨⟨p, fun _ => .gate ⟨1 + 2 * ℓ, by omega⟩⟩, ?_, ?_, fun O x => (ht O x).2.2⟩
  · rw [oracleWireSize_eq_cost]; dsimp only
    refine le_trans (b := 2 + ℓ * (max 1 (n + r) + 1)) (le_of_eq ?_) ?_
    · exact (congrArg p.cost (funext fun op => by cases op <;> rfl)).trans hc
    · rw [max_eq_right (by omega : 1 ≤ n + r)]; omega
  · rw [oracleQueryCount_eq_cost]; dsimp only
    exact le_of_eq ((congrArg p.cost (funext fun op => by cases op <;> rfl)).trans hq)

/-- **Lemma `lem:oracle-LB`** (`Hardness.tex:109-119`): for every `n ≥ 1` and `2^{-n} ≤ δ ≤ 1/16`,
there exist `r ≤ n` and an explicit oracle circuit `C` of wire size `O(n log(1/δ))` such that over
a uniform random oracle `O : BitString (n + r) → Bool`:
1. Any `q`-query algorithm with `16 * δ * q ≤ k` outputs `k` distinct accepting inputs of `C^O`
   with probability at most `exp(-k / 6)`.
2. `|(C^O)^{-1}(1)| ≥ δ * 2^n` with probability at least `1 - exp(-δ * 2^n / 4)`. -/
theorem lem_oracle_LB {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ_lo : (2 : ℝ) ^ (-(n : ℤ)) ≤ δ) (hδ_hi : δ ≤ 1 / 16) :
    let ℓ : ℕ := Nat.log 2 ⌊δ⁻¹⌋₊ - 1
    let r : ℕ := Nat.clog 2 ℓ
    r ≤ n ∧ ℓ ≤ n ∧
    ∃ C : Circuit (oracleSignature (n + r)) n 1,
      oracleWireSize C ≤ 4 * n * ℓ + 3 ∧
      oracleQueryCount C ≤ ℓ ∧
      (∀ {q k : ℕ} (T : QueryAlg (BitString (n + r)) Bool (Fin k → BitString n) q),
        16 * δ * (q : ℝ) ≤ (k : ℝ) →
        ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
          {O | Function.Injective (T.eval O) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation O) (T.eval O j) 0 = true}).toReal ≤
          Real.exp (-((k : ℝ) / 6))) ∧
      ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
        {O | δ * (2 : ℝ) ^ n ≤
          ((Finset.univ.filter fun x : BitString n =>
            C.eval (oracleInterpretation O) x 0 = true).card : ℝ)}).toReal ≥
        1 - Real.exp (-(δ * (2 : ℝ) ^ n / 4)) := by
  classical
  intro ℓ r
  have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))).trans_le hδ_lo
  have hinv_ge16 : (16 : ℝ) ≤ δ⁻¹ := by
    rw [one_div] at hδ_hi
    exact (le_inv_comm₀ hδ_pos (by norm_num : (0 : ℝ) < 16)).mp hδ_hi
  have hfloor_ge16 : 16 ≤ ⌊δ⁻¹⌋₊ := Nat.le_floor hinv_ge16
  have hlog_ge4 : 4 ≤ Nat.log 2 ⌊δ⁻¹⌋₊ := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hℓ_ge3 : 3 ≤ ℓ := by dsimp only [ℓ]; omega
  have hinv_le_2n : δ⁻¹ ≤ (2 : ℝ) ^ n := by
    have h2 : (2 : ℝ) ^ (-(n : ℤ)) = ((2 : ℝ) ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ hδ_pos (by positivity)).mpr (h2 ▸ hδ_lo)
  have hfloor_le_2n : ⌊δ⁻¹⌋₊ ≤ 2 ^ n := Nat.floor_le_of_le (by exact_mod_cast hinv_le_2n)
  have hlog_le_n : Nat.log 2 ⌊δ⁻¹⌋₊ ≤ n := by
    have hpow := Nat.pow_log_le_self 2 (by omega : ⌊δ⁻¹⌋₊ ≠ 0)
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp (hpow.trans hfloor_le_2n)
  have hℓ_le_n : ℓ ≤ n := by dsimp only [ℓ]; omega
  have hr_le_n : r ≤ n := by
    dsimp only [r]
    exact (Nat.clog_le_iff_le_pow one_lt_two).mpr (hℓ_le_n.trans Nat.lt_two_pow_self.le)
  let δ' : ℝ := ((2 : ℝ) ^ ℓ)⁻¹
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le1 : δ' ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hδ'_ge_2δ : 2 * δ ≤ δ' := by
    have h1 : 2 ^ (ℓ + 1) ≤ ⌊δ⁻¹⌋₊ := by
      rw [show ℓ + 1 = Nat.log 2 ⌊δ⁻¹⌋₊ by omega]; exact Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ) ^ (ℓ + 1)) ≤ δ⁻¹ :=
      (by exact_mod_cast h1 : ((2 : ℝ) ^ (ℓ + 1)) ≤
        (⌊δ⁻¹⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
    have h3 : δ ≤ ((2 : ℝ) ^ (ℓ + 1))⁻¹ :=
      (le_inv_comm₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1)) hδ_pos).mp h2
    rw [pow_succ, mul_inv] at h3; dsimp only [δ']; linarith
  have hδ'_le_4δ : δ' ≤ 4 * δ := by
    have h1 : ⌊δ⁻¹⌋₊ < 2 ^ (ℓ + 2) := by
      rw [show ℓ + 2 = Nat.log 2 ⌊δ⁻¹⌋₊ + 1 by omega]; exact Nat.lt_pow_succ_log_self one_lt_two _
    have h2 : δ⁻¹ < (2 : ℝ) ^ (ℓ + 2) :=
      (Nat.lt_floor_add_one δ⁻¹).trans_le (by exact_mod_cast (by omega : ⌊δ⁻¹⌋₊ + 1 ≤ 2 ^ (ℓ + 2)))
    have h3 : ((2 : ℝ) ^ (ℓ + 2))⁻¹ < δ :=
      (inv_lt_comm₀ hδ_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 2))).mp h2
    rw [pow_add, mul_inv] at h3; norm_num at h3; dsimp only [δ']; linarith
  let eBits : BitString r ≃ Fin (2 ^ r) :=
    Fintype.equivFinOfCardEq (by simp [BitString])
  let S : Fin ℓ → BitString r := fun j =>
    eBits.symm ⟨j.1, j.2.trans_le (Nat.le_pow_clog one_lt_two ℓ)⟩
  have hS_inj : Function.Injective S := fun j₁ j₂ h =>
    Fin.ext (Fin.mk.inj (eBits.symm.injective h))
  obtain ⟨C, hC_wire, hC_q, hC_eval⟩ := buildAndOracleCircuit (n := n) (r := r) hn S
  let eO : (BitString (n + r) → Bool) ≃ (BitString n → BitString r → Bool) :=
    { toFun := fun O x y => O (Fin.append x y)
      invFun := fun O' xy => O' (fun i => xy (Fin.castAdd r i)) (fun j => xy (Fin.natAdd n j))
      left_inv := fun O => funext fun xy => by
        dsimp only; congr 1; funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      right_inv := fun O' => funext fun x => funext fun y => by simp }
  let ν : PMF (BitString r → Bool) := PMF.uniformOfFintype (BitString r → Bool)
  let good : (BitString r → Bool) → Bool := fun f => decide (∀ j : Fin ℓ, f (S j) = true)
  have hδ'_prob : (ν.toOuterMeasure {f | good f = true}).toReal = δ' := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    let Tset : Finset (BitString r) := Finset.univ.image S
    have hTcard : Tset.card = ℓ := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_good : (Finset.univ.filter fun f : BitString r → Bool => good f = true).card =
        2 ^ (2 ^ r - ℓ) := by
      let eSplit : (BitString r → Bool) ≃ (Tset → Bool) × ({y : BitString r // y ∉ Tset} → Bool) :=
        Equiv.piEquivPiSubtypeProd (· ∈ Tset) (fun _ => Bool)
      have hbij : (Finset.univ.filter fun f : BitString r → Bool => good f = true).card =
          Fintype.card ({y : BitString r // y ∉ Tset} → Bool) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f _ => (eSplit f).2) (fun _ _ => Finset.mem_univ _)
          (fun f₁ hf₁ f₂ hf₂ heq => eSplit.injective (Prod.ext (funext fun ⟨y, hy⟩ => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
            exact (decide_eq_true_iff.mp (Finset.mem_filter.mp hf₁).2 j).trans
              (decide_eq_true_iff.mp (Finset.mem_filter.mp hf₂).2 j).symm) heq))
          (fun g _ => ⟨eSplit.symm (fun _ => true, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            decide_eq_true_iff.mpr fun j => by
              have hmem : S j ∈ Tset := Finset.mem_image_of_mem S (Finset.mem_univ j)
              simp [eSplit, hmem]⟩, congrArg Prod.snd (eSplit.apply_symm_apply _)⟩)
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_coe, hTcard]; simp [BitString]
    have hsum : ∑ f : BitString r → Bool, (if good f = true then (ν f).toReal else 0) =
        ((Finset.univ.filter fun f : BitString r → Bool => good f = true).card : ℝ) *
          ((2 : ℝ) ^ (2 ^ r))⁻¹ := by
      rw [← Finset.sum_filter]
      have hcongr : ∀ f ∈ Finset.univ.filter (fun f : BitString r → Bool => good f = true),
          (ν f).toReal = ((2 : ℝ) ^ (2 ^ r))⁻¹ := fun f _ => by
        simp [ν, PMF.uniformOfFintype_apply, BitString]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    trans ∑ f : BitString r → Bool, if good f = true then (ν f).toReal else 0
    · exact Finset.sum_congr rfl fun f _ => by by_cases hf : good f = true <;> simp [hf]
    rw [hsum, hcard_good, Nat.cast_pow, Nat.cast_ofNat]
    have hℓ_le_2r : ℓ ≤ 2 ^ r := Nat.le_pow_clog one_lt_two ℓ
    have hpow : (2 : ℝ) ^ (2 ^ r) = (2 : ℝ) ^ (2 ^ r - ℓ) * (2 : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓ_le_2r]
    rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hpmf_eO (O : BitString (n + r) → Bool) :
      (PMF.uniformOfFintype (BitString (n + r) → Bool) O).toReal =
      ((Cslib.Probability.PMF.pi fun _ : BitString n => ν) (eO O)).toReal := by
    have hcard_eq : Fintype.card (BitString (n + r) → Bool) =
        (Fintype.card (BitString r → Bool)) ^ Fintype.card (BitString n) := by
      simpa [Fintype.card_fun] using Fintype.card_congr eO
    rw [PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply]
    simp only [ν, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_pow, hcard_eq, Nat.cast_pow,
      inv_pow]
  have hnr1 : n + r + 1 ≤ 4 * n := by linarith [hn, hr_le_n]
  refine ⟨hr_le_n, hℓ_le_n, C, hC_wire.trans (by nlinarith [hnr1]), hC_q, ?_, ?_⟩
  · -- Item 1
    intro q k T hq_bound
    have htransport :
        ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
          {O | Function.Injective (T.eval O) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation O) (T.eval O j) 0 = true}).toReal =
        ((Cslib.Probability.PMF.pi fun _ : BitString n => ν).toOuterMeasure
          {O' | Function.Injective (T.liftBlock.eval O') ∧
            ∀ j : Fin k, good (O' (T.liftBlock.eval O' j)) = true}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Fintype.sum_equiv eO _ _ fun O => ?_
      have hiff : (Function.Injective (T.eval O) ∧
            ∀ j : Fin k, C.eval (oracleInterpretation O) (T.eval O j) 0 = true) ↔
          (Function.Injective (T.liftBlock.eval (eO O)) ∧
            ∀ j : Fin k, good (eO O (T.liftBlock.eval (eO O) j)) = true) := by
        have heO : eO O = fun x y => O (Fin.append x y) := rfl
        rw [heO, T.eval_liftBlock O]
        refine and_congr Iff.rfl (forall_congr' fun j => ?_); rw [hC_eval]
      simp only [Set.mem_ofPred_eq, hpmf_eO O]
      by_cases h : Function.Injective (T.eval O) ∧
          ∀ j : Fin k, C.eval (oracleInterpretation O) (T.eval O j) 0 = true
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    rw [htransport]
    refine (queryAlg_distinct_hits_le ν good hδ'_pos.le hδ'_le1 hδ'_prob T.liftBlock).trans ?_
    rw [binTail_eq_bernoulli_prob hδ'_pos.le hδ'_le1 (q + k) k]
    have hmean_le : ∑ _i : Fin (q + k), ∑ b : Bool,
        ((bernoulliPMF δ' hδ'_pos.le hδ'_le1) b).toReal * (if b then (1 : ℝ) else 0) ≤
          (k : ℝ) / 2 := by
      have hterm : (∑ b : Bool,
          ((bernoulliPMF δ' hδ'_pos.le hδ'_le1) b).toReal * (if b then (1 : ℝ) else 0)) = δ' := by
        rw [Fintype.sum_bool]
        simp [bernoulliPMF_true_toReal]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; nlinarith
    have hchern := chernoff_upper_le_one (fun _ : Fin (q + k) => bernoulliPMF δ' hδ'_pos.le hδ'_le1)
      (fun _ b => if b then (1 : ℝ) else 0) (fun _ b _ => by cases b <;> norm_num)
      hmean_le (γ := 1) (by norm_num) le_rfl
    have hset_eq : {v : Fin (q + k) → Bool | k ≤ (Finset.univ.filter fun i => v i = true).card} =
        {v : Fin (q + k) →
          Bool | (1 + 1) * ((k : ℝ) / 2) ≤ ∑ i : Fin (q + k), if v i then (1 : ℝ) else 0} := by
      ext v; simp only [Set.mem_ofPred_eq, Finset.card_filter]
      have hcast : ((∑ i : Fin (q + k), if v i = true then 1 else 0 : ℕ) : ℝ) =
          ∑ i : Fin (q + k), if v i then (1 : ℝ) else 0 := by
        rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
      rw [← hcast, show (1 + 1) * ((k : ℝ) / 2) = (k : ℝ) by ring]; exact_mod_cast Iff.rfl
    rw [hset_eq]; refine hchern.trans (Real.exp_le_exp.mpr ?_); ring_nf; exact le_rfl
  · -- Item 2
    have hmean_ge : 2 * δ * (2 : ℝ) ^ n ≤
        ∑ x : BitString n, ∑ f : BitString r →
          Bool, (ν f).toReal * if good f then (1 : ℝ) else 0 := by
      have hinner :
          (∑ f : BitString r → Bool, (ν f).toReal * (if good f then (1 : ℝ) else 0)) = δ' := by
        rw [← hδ'_prob, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hgf : good f = true <;> simp [hgf]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ]
      have hcardn : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
      rw [hcardn, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; nlinarith
    have hchern := chernoff_lower (fun _ : BitString n => ν)
      (fun _ f => if good f then (1 : ℝ) else 0) (fun _ f _ => by cases good f <;> norm_num)
      hmean_ge (γ := 1 / 2) (by norm_num)
    have hcompl_eq :
        ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
          {O | ((Finset.univ.filter fun x : BitString n =>
            C.eval (oracleInterpretation O) x 0 = true).card : ℝ) < δ * (2 : ℝ) ^ n}).toReal ≤
        ((Cslib.Probability.PMF.pi fun _ : BitString n => ν).toOuterMeasure
          {O' | ∑ x : BitString n, (if good (O' x) then (1 : ℝ) else 0) ≤
            (1 - 1 / 2) * (2 * δ * (2 : ℝ) ^ n)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      rw [Fintype.sum_equiv eO _ (fun O' =>
        if ((Finset.univ.filter fun x : BitString n => good (O' x) =
          true).card : ℝ) < δ * (2 : ℝ) ^ n
        then ((Cslib.Probability.PMF.pi fun _ : BitString n => ν) O').toReal else 0)
        (fun O => by
          have hfilt : (Finset.univ.filter fun x : BitString n =>
              C.eval (oracleInterpretation O) x 0 = true) =
              Finset.univ.filter fun x : BitString n => good (eO O x) = true := by
            ext x; simp [hC_eval, good, eO]
          simp only [Set.mem_ofPred_eq, hpmf_eO O, hfilt])]
      refine Finset.sum_le_sum fun O' _ => ?_
      have hcast : ((Finset.univ.filter fun x : BitString n => good (O' x) = true).card : ℝ) =
          ∑ x : BitString n, if good (O' x) then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => by cases good (O' x) <;> simp
      rw [hcast]
      split_ifs with h1 h2
      · exact le_rfl
      · simp only [Set.mem_ofPred_eq, not_le] at h2; linarith
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    have hbad_le : ((PMF.uniformOfFintype (BitString (n + r) → Bool)).toOuterMeasure
        {O | ((Finset.univ.filter fun x : BitString n =>
          C.eval (oracleInterpretation O) x 0 = true).card : ℝ) < δ * (2 : ℝ) ^ n}).toReal ≤
        Real.exp (-(δ * (2 : ℝ) ^ n / 4)) := by
      refine hcompl_eq.trans (hchern.trans (Real.exp_le_exp.mpr ?_)); ring_nf; exact le_rfl
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (PMF.uniformOfFintype (BitString (n + r) → Bool))
      {O | δ * (2 : ℝ) ^ n ≤ ((Finset.univ.filter fun x : BitString n =>
        C.eval (oracleInterpretation O) x 0 = true).card : ℝ)}
    have hceq : {O : BitString (n + r) → Bool | δ * (2 : ℝ) ^ n ≤
        ((Finset.univ.filter fun x : BitString n =>
          C.eval (oracleInterpretation O) x 0 = true).card : ℝ)}ᶜ =
        {O : BitString (n + r) → Bool | ((Finset.univ.filter fun x : BitString n =>
          C.eval (oracleInterpretation O) x 0 = true).card : ℝ) < δ * (2 : ℝ) ^ n} := by ext O; simp
    rw [hceq] at hsum; linarith


end Papers.arxiv_2512_01276
