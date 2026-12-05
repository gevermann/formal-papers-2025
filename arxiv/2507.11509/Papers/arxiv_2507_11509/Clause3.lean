module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Papers.arxiv_2507_11509.EquilibriumProps
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Ring

/-!
# Exact-Width-3 Clauses and Shared Clause-Gadget Builders

Shared infrastructure for the 3-SAT NP-hardness reductions in `AFCEHardness.lean` (Proposition 2,
`G_φ`) and `StochHardness.lean` (Theorem 2, `H_φ`):

* `EFG.chanceReach_eq_one_of_noChance`: chance reach is identically `1` in chance-free games.
* `Clause3`, `encClause3`, `padClause3`, `toClause3List`, and `cnf3Sat_toClause3List_iff`:
  polynomial-time normalization of `ThreeSAT` inputs into lists of exact 3-literal clauses.
* `litGadgetNodes` and `clauseGadgetNodes`: fixed-size 10-node clause gadgets and their
  polynomial-time computability.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime

/-! ### General Chance-Free Helper -/

/-- In any game without chance nodes, every node has chance reach probability `1`. -/
theorem EFG.chanceReach_eq_one_of_noChance {G : EFG} (hnc : G.NoChance) (v : ℕ) :
    G.chanceReach v = 1 := by
  simp only [EFG.chanceReach_eq]
  induction G.rootPath v with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨u, a⟩
    simp only [List.map_cons, List.prod_cons, ih, mul_one]
    cases hnu : G.nodes[u]? with
    | none => rfl
    | some ns =>
      cases ns with
      | leaf _ => rfl
      | decision _ _ _ => rfl
      | chance edges =>
        have hult : u < G.nodes.length := by
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at hnu
          cases hnu
        have hget : G.nodes[(⟨u, hult⟩ : Fin G.nodes.length)] = NodeSpec.chance edges := by
          change G.nodes[u] = NodeSpec.chance edges
          rw [List.getElem?_eq_getElem hult] at hnu
          exact Option.some.inj hnu
        exact absurd hget (hnc ⟨u, hult⟩ edges)

/-! ### Exact-Width-3 Normalization of 3-CNF Formulas -/

/-- A 3-literal clause represented as a triple of literals `(l₀, l₁, l₂)`. -/
abbrev Clause3 := (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)

/-- Binary encoding of a `Clause3`. -/
abbrev encClause3 : Clause3 ↪ List Bool :=
  encPair (encPair encNat encBool)
    (encPair (encPair encNat encBool) (encPair encNat encBool))

/-- Pad a nonempty clause of length `≤ 3` to an exact triple of literals with the same truth
table under every assignment. -/
@[expose] def padClause3 (c : Clause ℕ) : Clause3 :=
  match c with
  | [l₀] => (l₀, l₀, l₀)
  | [l₀, l₁] => (l₀, l₁, l₁)
  | l₀ :: l₁ :: l₂ :: _ => (l₀, l₁, l₂)
  | [] => ((0, true), (0, true), (0, true))

/-- Extract the `j`-th literal (`j ∈ {0, 1, 2}`) of a `Clause3`. -/
@[expose] def Clause3.lit (c : Clause3) : Fin 3 → ℕ × Bool
  | ⟨0, _⟩ => c.1
  | ⟨1, _⟩ => c.2.1
  | ⟨2, _⟩ => c.2.2

/-- Whether assignment `θ : ℕ → Bool` satisfies a `Clause3`. -/
@[expose] def Clause3.sat (θ : ℕ → Bool) (c : Clause3) : Prop :=
  ∃ j : Fin 3, θ (c.lit j).1 = (c.lit j).2

/-- Whether assignment `θ` satisfies a list of 3-clauses. -/
@[expose] def CNF3Sat (ψ : List Clause3) : Prop :=
  ∃ θ : ℕ → Bool, ∀ c ∈ ψ, c.sat θ

/-- Fixed unsatisfiable 2-clause `Clause3` list used as fallback for invalid `ThreeSAT` inputs. -/
@[expose] def unsatClause3 : List Clause3 :=
  [((0, true), (0, true), (0, true)), ((0, false), (0, false), (0, false))]

theorem not_cnf3Sat_unsatClause3 : ¬ CNF3Sat unsatClause3 := by
  rintro ⟨θ, hθ⟩
  have h1 := hθ ((0, true), (0, true), (0, true)) (by simp [unsatClause3])
  have h2 := hθ ((0, false), (0, false), (0, false)) (by simp [unsatClause3])
  rcases h1 with ⟨⟨j1, hj1⟩, h1⟩
  rcases h2 with ⟨⟨j2, hj2⟩, h2⟩
  interval_cases j1 <;> interval_cases j2 <;> simp_all [Clause3.lit]

/-- Total reduction from `CNF ℕ` to `List Clause3` preserving `ThreeSAT` membership. -/
@[expose] def toClause3List (φ : CNF ℕ) : List Clause3 :=
  if φ.all (fun c => decide (0 < c.length ∧ c.length ≤ 3)) then
    φ.map padClause3
  else
    unsatClause3

theorem padClause3_sat_iff {c : Clause ℕ} (hne : c ≠ []) (hle : c.length ≤ 3)
    (θ : ℕ → Bool) :
    (padClause3 c).sat θ ↔ c.eval θ = true := by
  rw [Clause.eval_eq_true_iff]
  match c with
  | [] => exact absurd rfl hne
  | [l₀] =>
    simp only [padClause3, Clause3.sat, List.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      interval_cases j <;> exact ⟨l₀, rfl, h⟩
    · rintro ⟨l, rfl, h⟩
      exact ⟨⟨0, by omega⟩, h⟩
  | [l₀, l₁] =>
    simp only [padClause3, Clause3.sat, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      interval_cases j
      · exact ⟨l₀, Or.inl rfl, h⟩
      · exact ⟨l₁, Or.inr rfl, h⟩
      · exact ⟨l₁, Or.inr rfl, h⟩
    · rintro ⟨l, rfl | rfl, h⟩
      · exact ⟨⟨0, by omega⟩, h⟩
      · exact ⟨⟨1, by omega⟩, h⟩
  | [l₀, l₁, l₂] =>
    simp only [padClause3, Clause3.sat, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨j, hj⟩, h⟩
      interval_cases j
      · exact ⟨l₀, Or.inl rfl, h⟩
      · exact ⟨l₁, Or.inr (Or.inl rfl), h⟩
      · exact ⟨l₂, Or.inr (Or.inr rfl), h⟩
    · rintro ⟨l, rfl | rfl | rfl, h⟩
      · exact ⟨⟨0, by omega⟩, h⟩
      · exact ⟨⟨1, by omega⟩, h⟩
      · exact ⟨⟨2, by omega⟩, h⟩
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hle; omega

theorem cnf3Sat_map_padClause3_iff {φ : CNF ℕ}
    (hne : ∀ c ∈ φ, c ≠ []) (hle : ∀ c ∈ φ, c.length ≤ 3) :
    CNF3Sat (φ.map padClause3) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    exact (padClause3_sat_iff (hne c hc) (hle c hc) θ).mp (hθ _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  · rintro ⟨θ, hθ⟩
    rw [CNF.eval_eq_true_iff] at hθ
    refine ⟨θ, ?_⟩
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact (padClause3_sat_iff (hne c hc) (hle c hc) θ).mpr (hθ c hc)

theorem cnf3Sat_toClause3List_iff (φ : CNF ℕ) :
    CNF3Sat (toClause3List φ) ↔ φ ∈ ThreeSAT := by
  unfold toClause3List
  split_ifs with hall
  · rw [List.all_eq_true] at hall
    have hne : ∀ c ∈ φ, c ≠ [] := fun c hc =>
      List.ne_nil_of_length_pos (of_decide_eq_true (hall c hc)).1
    have hle : ∀ c ∈ φ, c.length ≤ 3 := fun c hc => (of_decide_eq_true (hall c hc)).2
    rw [cnf3Sat_map_padClause3_iff hne hle]
    exact ⟨fun h => ⟨hle, h⟩, fun h => h.2⟩
  · constructor
    · intro h; exact absurd h not_cnf3Sat_unsatClause3
    · rintro ⟨hle, ⟨θ, hθ⟩⟩
      exfalso; apply hall
      rw [List.all_eq_true]
      intro c hc
      rw [CNF.eval_eq_true_iff] at hθ
      have hc_sat := (Clause.eval_eq_true_iff θ c).mp (hθ c hc)
      obtain ⟨l, hl, _⟩ := hc_sat
      exact decide_eq_true ⟨List.length_pos_of_mem hl, hle c hc⟩

/-! ### Shared 10-Node Clause Gadgets -/

/-- Build the 3-node literal gadget `[decision 1 x [idx+1, idx+2], leafF, leafT]` at node
index `idx` for literal `l = (x, b)` with satisfied payoff `satPay` and falsified payoff
`unsatPay`. -/
@[expose] def litGadgetNodes (idx : ℕ) (l : ℕ × Bool) (satPay unsatPay : List ℚ) :
    List NodeSpec :=
  [ .decision 1 l.1 [idx + 1, idx + 2],
    .leaf (if l.2 = false then satPay else unsatPay),
    .leaf (if l.2 = true then satPay else unsatPay) ]

/-- Build the 10-node clause gadget for clause `c = (l₀, l₁, l₂)` at base node index `base`,
with spoiler information set `infoSet` and leaf payoffs `satPay` / `unsatPay`. -/
@[expose] def clauseGadgetNodes (base infoSet : ℕ) (c : Clause3)
    (satPay unsatPay : List ℚ) : List NodeSpec :=
  .decision 0 infoSet [base + 1, base + 4, base + 7] ::
    (litGadgetNodes (base + 1) c.1 satPay unsatPay ++
     litGadgetNodes (base + 4) c.2.1 satPay unsatPay ++
     litGadgetNodes (base + 7) c.2.2 satPay unsatPay)

theorem length_clauseGadgetNodes (base infoSet : ℕ) (c : Clause3)
    (satPay unsatPay : List ℚ) :
    (clauseGadgetNodes base infoSet c satPay unsatPay).length = 10 := by
  simp [clauseGadgetNodes, litGadgetNodes]

theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    ring

theorem getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : 0 < k) (hf : ∀ a ∈ l, (f a).length = k) (i : ℕ) (hi : i < (l.flatMap f).length) :
    (l.flatMap f)[i] =
      (f (l[i / k]'(by
        rw [length_flatMap_const l f k hf] at hi
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[i % k]'(by
        rw [hf _ (List.getElem_mem _)]
        exact Nat.mod_lt _ hk) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    have hfa : (f a).length = k := hf a (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hlt : i < k
    · rw [List.getElem_append_left (by omega)]
      have hdiv : i / k = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % k = i := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hhi' : i - k < (t.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hfa] at hi
        omega
      have hsub : (t.flatMap f)[i - (f a).length]'(by omega) = (t.flatMap f)[i - k]'hhi' := by
        congr 1; omega
      rw [hsub, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (i - k) hhi']
      have hdiv : i / k = (i - k) / k + 1 := by
        have h1 : i = (i - k) + k := by omega
        conv_lhs => rw [h1, Nat.add_div_right _ hk]
      have hmod : i % k = (i - k) % k := by
        have h1 : i = (i - k) + k := by omega
        conv_lhs => rw [h1, Nat.add_mod_right]
      simp [hdiv, hmod]

/-! ### Polynomial-Time Computability of Clause3 Helpers -/

@[fun_prop]
theorem computableInPolyTime_padClause3 :
    ComputableInPolyTime padClause3 (encList (encPair encNat encBool)) encClause3 := by
  have heq : padClause3 = fun c : Clause ℕ =>
      let l0 := c.headD (0, true)
      let t1 := c.tail
      let l1 := t1.headD l0
      let l2 := t1.tail.headD l1
      (l0, l1, l2) := by
    funext c
    match c with
    | [] => rfl
    | [l0] => rfl
    | [l0, l1] => rfl
    | l0 :: l1 :: l2 :: _ => rfl
  rw [heq]
  unfold encClause3
  fun_prop

@[fun_prop]
theorem computableInPolyTime_toClause3List :
    ComputableInPolyTime toClause3List encCNF (encList encClause3) := by
  have hpred : ComputableInPolyTime
      (fun p : Unit × Clause ℕ => decide (0 < p.2.length) && decide (p.2.length ≤ 3))
      (encPair encUnit (encList (encPair encNat encBool))) encBool := by
    have hlen : ComputableInPolyTime (fun p : Unit × Clause ℕ => p.2.length)
        (encPair encUnit (encList (encPair encNat encBool))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length (encPair encNat encBool)).comp
          (ComputableInPolyTime.snd encUnit _))
    have hpos : ComputableInPolyTime (fun p : Unit × Clause ℕ => decide (0 < p.2.length))
        (encPair encUnit (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hlen
    have hle3 : ComputableInPolyTime (fun p : Unit × Clause ℕ => decide (p.2.length ≤ 3))
        (encPair encUnit (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.binary_le' hlen (ComputableInPolyTime.const 3)
    fun_prop
  have hall : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (0 < c.length ∧ c.length ≤ 3))
      encCNF encBool := by
    have heq : (fun φ : CNF ℕ => φ.all fun c => decide (0 < c.length ∧ c.length ≤ 3)) =
        (fun φ : CNF ℕ => φ.all fun c => decide (0 < c.length) && decide (c.length ≤ 3)) := by
      funext φ; simp
    rw [heq]
    exact ComputableInPolyTime.allWith hpred
      (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have hmap : ComputableInPolyTime (fun φ : CNF ℕ => φ.map padClause3)
      encCNF (encList encClause3) := by
    unfold encCNF
    fun_prop
  unfold toClause3List
  exact ComputableInPolyTime.ite hall hmap (ComputableInPolyTime.const unsatClause3)

private theorem computableInPolyTime_decision_node :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List ℕ) => NodeSpec.decision p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat (encList encNat))) encNodeSpec := by
  fun_prop

@[fun_prop]
theorem computableInPolyTime_litGadgetNodes (satPay unsatPay : List ℚ) :
    ComputableInPolyTime (fun p : ℕ × (ℕ × Bool) => litGadgetNodes p.1 p.2 satPay unsatPay)
      (encPair encNat (encPair encNat encBool)) (encList encNodeSpec) := by
  have heq : (fun p : ℕ × (ℕ × Bool) => litGadgetNodes p.1 p.2 satPay unsatPay) =
      (fun p : ℕ × (ℕ × Bool) =>
        [ NodeSpec.decision 1 p.2.1 [p.1 + 1, p.1 + 2],
          if p.2.2 then NodeSpec.leaf unsatPay else NodeSpec.leaf satPay,
          if p.2.2 then NodeSpec.leaf satPay else NodeSpec.leaf unsatPay ]) := by
    funext ⟨_, _, b⟩; cases b <;> rfl
  rw [heq]
  fun_prop

theorem computableInPolyTime_clauseGadgetNodes (satPay unsatPay : List ℚ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Clause3 => clauseGadgetNodes p.1.1 p.1.2 p.2 satPay unsatPay)
      (encPair (encPair encNat encNat) encClause3) (encList encNodeSpec) := by
  have h1 := ComputableInPolyTime.fst (encPair encNat encNat) encClause3
  have hbase := (ComputableInPolyTime.fst encNat encNat).comp h1
  have hinfo := (ComputableInPolyTime.snd encNat encNat).comp h1
  have hb1 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 1)
  have hb4 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 4)
  have hb7 := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const 7)
  have hnil : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Clause3 => ([] : List ℕ))
      (encPair (encPair encNat encNat) encClause3) (encList encNat) :=
    ComputableInPolyTime.const []
  have hedges :=
    (ComputableInPolyTime.cons encNat).comp (hb1.prod
      ((ComputableInPolyTime.cons encNat).comp (hb4.prod
        ((ComputableInPolyTime.cons encNat).comp (hb7.prod hnil)))))
  have hzero : ComputableInPolyTime (fun _ : (ℕ × ℕ) × Clause3 => (0 : ℕ))
      (encPair (encPair encNat encNat) encClause3) encNat :=
    ComputableInPolyTime.const 0
  have hhead := computableInPolyTime_decision_node.comp (hzero.prod (hinfo.prod hedges))
  have hc := ComputableInPolyTime.snd (encPair encNat encNat) encClause3
  have hl0 := (ComputableInPolyTime.fst (encPair encNat encBool)
    (encPair (encPair encNat encBool) (encPair encNat encBool))).comp hc
  have hl12 := (ComputableInPolyTime.snd (encPair encNat encBool)
    (encPair (encPair encNat encBool) (encPair encNat encBool))).comp hc
  have hl1 := (ComputableInPolyTime.fst (encPair encNat encBool) (encPair encNat encBool)).comp hl12
  have hl2 := (ComputableInPolyTime.snd (encPair encNat encBool) (encPair encNat encBool)).comp hl12
  have hg0 := (computableInPolyTime_litGadgetNodes satPay unsatPay).comp (hb1.prod hl0)
  have hg1 := (computableInPolyTime_litGadgetNodes satPay unsatPay).comp (hb4.prod hl1)
  have hg2 := (computableInPolyTime_litGadgetNodes satPay unsatPay).comp (hb7.prod hl2)
  have hg01 := (ComputableInPolyTime.listAppend encNodeSpec).comp (hg0.prod hg1)
  have hg012 := (ComputableInPolyTime.listAppend encNodeSpec).comp (hg01.prod hg2)
  have hres := (ComputableInPolyTime.cons encNodeSpec).comp (hhead.prod hg012)
  exact hres

/-! ### Semantic Characterization Lemmas -/

/-- First literal of a `Clause3`. -/
theorem Clause3.lit_zero (c : Clause3) : c.lit 0 = c.1 := rfl

/-- Second literal of a `Clause3`. -/
theorem Clause3.lit_one (c : Clause3) : c.lit 1 = c.2.1 := rfl

/-- Third literal of a `Clause3`. -/
theorem Clause3.lit_two (c : Clause3) : c.lit 2 = c.2.2 := rfl

/-- Characterization of `unsatClause3`. -/
theorem unsatClause3_eq :
    unsatClause3 =
      [((0, true), (0, true), (0, true)), ((0, false), (0, false), (0, false))] := rfl

/-- Characterization of `toClause3List`. -/
theorem toClause3List_eq (φ : CNF ℕ) :
    toClause3List φ =
      if φ.all (fun c => decide (0 < c.length ∧ c.length ≤ 3)) then
        φ.map padClause3
      else
        unsatClause3 := rfl

/-- Characterization of `litGadgetNodes`. -/
theorem litGadgetNodes_eq (idx : ℕ) (l : ℕ × Bool) (satPay unsatPay : List ℚ) :
    litGadgetNodes idx l satPay unsatPay =
      [ .decision 1 l.1 [idx + 1, idx + 2],
        .leaf (if l.2 = false then satPay else unsatPay),
        .leaf (if l.2 = true then satPay else unsatPay) ] := rfl

/-- Characterization of `clauseGadgetNodes`. -/
theorem clauseGadgetNodes_eq (base infoSet : ℕ) (c : Clause3) (satPay unsatPay : List ℚ) :
    clauseGadgetNodes base infoSet c satPay unsatPay =
      .decision 0 infoSet [base + 1, base + 4, base + 7] ::
        (litGadgetNodes (base + 1) c.1 satPay unsatPay ++
         litGadgetNodes (base + 4) c.2.1 satPay unsatPay ++
         litGadgetNodes (base + 7) c.2.2 satPay unsatPay) := rfl

end Papers.arxiv_2507_11509
