module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "Lower Bounds for Linear
   Operators", arXiv:2509.02730, https://arxiv.org/abs/2509.02730. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Signature
public import Cslib.Computability.Circuit.Simulation
public import CslibFrontier.Computability.CellProbe.DecisionTree
public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2509_02730.InfoTheory
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Cell-Probe Data Structures, Multiphase Processes, and Circuits

This module defines the computational models studied in *Lower Bounds for Linear Operators*
(`arXiv:2509.02730`), grounded in canonical `Cslib` and `CslibFrontier` carriers:

* `StaticCellProbeDS`: static 1-bit cell-probe data structures (`new_introduction.tex:11`,
  `main_proof.tex:21-29`, Protocol 1) using `Cslib.DecisionTree`.
* `FullDecisionTree` and `FixedPath`: full depth-`t` decision trees, canonical padding from
  `Cslib.DecisionTree`, exact root-to-leaf path tracing, and cardinality formulas used in both
  the compressed Protocol 3 (`main_proof.tex:59-78`) and the whole-tree argument of
  `lem:tight_log_bound` (`arbitrary_gates.tex:63-81`).
* `MultiphaseNOFProcess`: 3-party Number-on-Forehead (Merlin–Alice–Bob) interactive communication
  processes (`new_introduction.tex:39-45`, `main_proof.tex:35-44, 80-82`).
* `DynamicMultiphaseDS`: the dynamic Multiphase Problem (`new_introduction.tex:47-53`) on
  1-bit `Cslib.CellProbe.ProbeTree` memory.
* `CompressedProcess`: unified 3-round compressed communication process extracting the random
  variables `Z_Alice`, `B`, `Z_out`, and `Z` (`main_proof.tex:59-97`).
* `arbitraryGateSignature`, `arbitraryGateInterpretation`, `circuitWireCount`, and
  `invAckermannLambda`: unbounded fan-in arbitrary-gate Boolean circuits on `Cslib.Circuits`
  (`arbitrary_gates.tex:5-60`).
-/

public section

namespace Papers.arxiv_2509_02730

open Cslib.Probability.PMF

/-! ### Static Cell-Probe Data Structures (Protocol 1) -/

/-- A static cell-probe data structure with 1-bit cells (`s` bits of space, at most `t` adaptive
probes per query) for `m` Boolean queries on `𝔽₂ⁿ` (`new_introduction.tex:11`, Protocol 1). -/
public structure StaticCellProbeDS (n m s t : ℕ) where
  /-- Arbitrary (possibly non-linear) preprocessing of `X ∈ 𝔽₂ⁿ` into `s` 1-bit cells. -/
  preprocess : (Fin n → ZMod 2) → (Fin s → Bool)
  /-- Adaptive binary decision tree answering query `i ∈ [m]` by probing the `s` memory bits. -/
  query : Fin m → Cslib.DecisionTree (Fin s) Bool
  /-- Worst-case probe bound: each query probes at most `t` cells. -/
  depth_le : ∀ i, (query i).depth ≤ t

namespace StaticCellProbeDS

/-- Evaluate query `i` of a static cell-probe data structure on input `x ∈ 𝔽₂ⁿ`. -/
@[expose] public def eval {n m s t : ℕ} (ds : StaticCellProbeDS n m s t) (i : Fin m)
    (x : Fin n → ZMod 2) : Bool :=
  (ds.query i).eval (ds.preprocess x)

/-- Query-tree evaluation formula for `StaticCellProbeDS.eval`. -/
public theorem eval_eq_query_eval {n m s t : ℕ} (ds : StaticCellProbeDS n m s t) (i : Fin m)
    (x : Fin n → ZMod 2) :
    ds.eval i x = (ds.query i).eval (ds.preprocess x) := rfl

/-- Sign representation in `{±1}` corresponding to a Boolean output (`false ↦ +1`, `true ↦ -1`). -/
@[expose] public def boolToSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- `boolToSign b` equals `±1`. -/
public theorem boolToSign_eq_one_or_neg_one (b : Bool) :
    boolToSign b = 1 ∨ boolToSign b = -1 := by
  cases b <;> simp [boolToSign]

/-- `boolToSign (decide (u ⬝ᵥ x = 1)) = χ_u(x)`. -/
public theorem boolToSign_decide_dotProduct {n : ℕ} (u x : Fin n → ZMod 2) :
    boolToSign (decide (u ⬝ᵥ x = 1)) = chi u x := by
  rw [boolToSign, chi_eq_ite]
  by_cases h : u ⬝ᵥ x = 1 <;> simp [h]

/-- Sign product `χ_u(x) · boolToSign b = 1` if `b = decide (u ⬝ᵥ x = 1)`, else `-1`. -/
public theorem chi_mul_boolToSign {n : ℕ} (u x : Fin n → ZMod 2) (b : Bool) :
    chi u x * boolToSign b = if b = decide (u ⬝ᵥ x = 1) then 1 else -1 := by
  rw [← boolToSign_decide_dotProduct]
  cases b <;> cases decide (u ⬝ᵥ x = 1) <;> simp [boolToSign]

/-- Read-only 1-bit `Cslib.CellProbe.ProbeTree` corresponding to query `i`. -/
public def toProbeTree {n m s t : ℕ} (ds : StaticCellProbeDS n m s t) (i : Fin m) :
    Cslib.CellProbe.ProbeTree s 1 Bool :=
  Cslib.CellProbe.ProbeTree.ofDecisionTree (ds.query i)

/-- The `Cslib.CellProbe.ProbeTree` embedding agrees with `ds.eval` and respects `depth_le`. -/
public theorem toProbeTree_spec {n m s t : ℕ} (ds : StaticCellProbeDS n m s t) (i : Fin m)
    (x : Fin n → ZMod 2) :
    ((ds.toProbeTree i).run (Cslib.CellProbe.boolToMem (ds.preprocess x))).1 = ds.eval i x ∧
      (ds.toProbeTree i).depth ≤ t := by
  refine ⟨?_, ?_⟩
  · simp [toProbeTree, eval]
  · simpa [toProbeTree] using ds.depth_le i

/-- Exact computation of a linear operator `M ∈ 𝔽₂^{m × n}` (`main_proof.tex:21-29`). -/
@[expose] public def ComputesLinear {n m s t : ℕ} (ds : StaticCellProbeDS n m s t)
    (M : Fin m → Fin n → ZMod 2) : Prop :=
  ∀ i x, ds.eval i x = decide (M i ⬝ᵥ x = 1)

/-- Distributional computation of a linear operator `M ∈ 𝔽₂^{m × n}`: for every query `i`,
the data structure outputs `⟨M_i, X⟩` with probability at least `p` over uniform `X ∈ 𝔽₂ⁿ`
(`arbitrary_gates.tex:63-66`). -/
@[expose] public def ComputesLinearWithProb {n m s t : ℕ} (ds : StaticCellProbeDS n m s t)
    (M : Fin m → Fin n → ZMod 2) (p : ℝ) : Prop :=
  ∀ i, p ≤ ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
    {x | ds.eval i x = decide (M i ⬝ᵥ x = 1)}).toReal

/-- Exact computation implies distributional computation with probability `1`
(hence any `p ≤ 1`). -/
public theorem ComputesLinear.computesLinearWithProb {n m s t : ℕ}
    {ds : StaticCellProbeDS n m s t} {M : Fin m → Fin n → ZMod 2}
    (h : ds.ComputesLinear M) {p : ℝ} (hp : p ≤ 1) :
    ds.ComputesLinearWithProb M p := by
  intro i
  have hset : {x : Fin n → ZMod 2 | ds.eval i x = decide (M i ⬝ᵥ x = 1)} = Set.univ := by
    ext x; simp [h i x]
  rw [hset]
  have hone : ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure Set.univ).toReal = 1 := by
    simp
  linarith

end StaticCellProbeDS

/-! ### Full Depth-`t` Decision Trees and Root-to-Leaf Paths -/

/-- A full binary decision tree of exact depth `t` querying coordinates in `Fin s` and outputting
a `Bool` at every leaf. Every `Cslib.DecisionTree (Fin s) Bool` of depth at most `t` pads to a
`FullDecisionTree s t` when `0 < s`. -/
public inductive FullDecisionTree (s : ℕ) : ℕ → Type where
  /-- Leaf returning `out`. -/
  | leaf (out : Bool) : FullDecisionTree s 0
  /-- Internal node querying cell `addr` and branching on `false`/`true`. -/
  | node {t : ℕ} (addr : Fin s) (ifFalse ifTrue : FullDecisionTree s t) :
      FullDecisionTree s (t + 1)
  deriving DecidableEq

/-- A root-to-leaf path of length `t` in a decision tree over `Fin s`: the sequence of `t` probed
`(address, bit)` pairs together with the final leaf output (`main_proof.tex:69`). -/
public abbrev FixedPath (s t : ℕ) : Type :=
  (Fin t → Fin s × Bool) × Bool

namespace FullDecisionTree

/-- Evaluate a `FullDecisionTree` on a memory configuration `u : Fin s → Bool`. -/
public def eval {s : ℕ} : {t : ℕ} → FullDecisionTree s t → (Fin s → Bool) → Bool
  | 0, .leaf out, _ => out
  | _ + 1, .node addr l r, u => cond (u addr) (eval r u) (eval l u)

/-- Pad a `Cslib.DecisionTree (Fin s) Bool` of depth `≤ t` into a `FullDecisionTree s t` using
dummy probes to cell `0` (for `0 < s`). -/
public def ofDecisionTree {s : ℕ} (hs : 0 < s) :
    (t : ℕ) → (T : Cslib.DecisionTree (Fin s) Bool) → T.depth ≤ t → FullDecisionTree s t
  | 0, .leaf out, _ => .leaf out
  | 0, .node _ _ _, h => absurd h (by simp)
  | t + 1, .leaf out, _ =>
      let sub := ofDecisionTree hs t (.leaf out) (Nat.zero_le t)
      .node ⟨0, hs⟩ sub sub
  | t + 1, .node addr l r, h =>
      have hl : l.depth ≤ t := by simp only [Cslib.DecisionTree.depth_node] at h; omega
      have hr : r.depth ≤ t := by simp only [Cslib.DecisionTree.depth_node] at h; omega
      .node addr (ofDecisionTree hs t l hl) (ofDecisionTree hs t r hr)

/-- Padding preserves evaluation on every memory configuration `u`. -/
public theorem eval_ofDecisionTree {s : ℕ} (hs : 0 < s) (t : ℕ)
    (T : Cslib.DecisionTree (Fin s) Bool) (h : T.depth ≤ t) (u : Fin s → Bool) :
    (ofDecisionTree hs t T h).eval u = T.eval u := by
  induction t generalizing T with
  | zero =>
    cases T with
    | leaf out => rfl
    | node _ _ _ => exact absurd h (by simp)
  | succ t ih =>
    cases T with
    | leaf out =>
      simp only [ofDecisionTree, eval, Cslib.DecisionTree.eval_leaf]
      cases u ⟨0, hs⟩ <;> exact ih (.leaf out) (Nat.zero_le t)
    | node addr l r =>
      simp only [ofDecisionTree, eval, Cslib.DecisionTree.eval_node]
      cases u addr
      · exact ih l _
      · exact ih r _

/-- Extract the root-to-leaf `FixedPath` of a `FullDecisionTree` corresponding to a branch
sequence `bits : Fin t → Bool`. -/
public def pathOfBits {s : ℕ} : {t : ℕ} → FullDecisionTree s t → (Fin t → Bool) → FixedPath s t
  | 0, .leaf out, _ => (Fin.elim0, out)
  | _ + 1, .node addr l r, bits =>
      let tail := cond (bits 0) (pathOfBits r (Fin.tail bits)) (pathOfBits l (Fin.tail bits))
      (Fin.cons (addr, bits 0) tail.1, tail.2)

/-- Extract the branch sequence `bits : Fin t → Bool` followed by memory `u : Fin s → Bool`. -/
public def traceBits {s : ℕ} : {t : ℕ} → FullDecisionTree s t → (Fin s → Bool) → (Fin t → Bool)
  | 0, .leaf _, _ => Fin.elim0
  | _ + 1, .node addr l r, u =>
      Fin.cons (u addr) (cond (u addr) (traceBits r u) (traceBits l u))

/-- A memory configuration `u : Fin s → Bool` agrees with a `FixedPath s t` iff every probed
address along the path holds the recorded bit (`main_proof.tex:75`). -/
@[expose] public def pathAgrees {s t : ℕ} (p : FixedPath s t) (u : Fin s → Bool) : Bool :=
  decide (∀ k : Fin t, u (p.1 k).1 = (p.1 k).2)

/-- Semantic characterization of `FullDecisionTree.pathAgrees`. -/
public theorem pathAgrees_eq_true_iff {s t : ℕ} (p : FixedPath s t) (u : Fin s → Bool) :
    pathAgrees p u = true ↔ ∀ k : Fin t, u (p.1 k).1 = (p.1 k).2 := by
  simp [pathAgrees]

/-- Agreement with `pathOfBits T bits` holds iff `traceBits T u = bits`. -/
public theorem pathAgrees_pathOfBits_iff {s : ℕ} :
    {t : ℕ} → (T : FullDecisionTree s t) → (bits : Fin t → Bool) → (u : Fin s → Bool) →
      (pathAgrees (pathOfBits T bits) u = true ↔ traceBits T u = bits)
  | 0, .leaf _, bits, _ => by
      simp only [pathAgrees, decide_eq_true_eq]
      constructor
      · intro _; funext k; exact k.elim0
      · intro _ k; exact k.elim0
  | _ + 1, .node addr l r, bits, u => by
      simp only [pathAgrees, decide_eq_true_eq, pathOfBits, traceBits]
      constructor
      · intro h
        have h0 : u addr = bits 0 := h 0
        have htail : ∀ k, u ((cond (bits 0) (pathOfBits r (Fin.tail bits))
            (pathOfBits l (Fin.tail bits))).1 k).1 =
            ((cond (bits 0) (pathOfBits r (Fin.tail bits))
              (pathOfBits l (Fin.tail bits))).1 k).2 :=
          fun k ↦ h k.succ
        funext k
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simpa using h0
        · simp only [Fin.cons_succ]
          cases hb : bits 0
          · rw [hb] at h0 htail
            simp only [h0, Bool.cond_false]
            have ih := (pathAgrees_pathOfBits_iff l (Fin.tail bits) u).mp
              (by simpa [pathAgrees, hb] using htail)
            exact congrFun ih k'
          · rw [hb] at h0 htail
            simp only [h0, Bool.cond_true]
            have ih := (pathAgrees_pathOfBits_iff r (Fin.tail bits) u).mp
              (by simpa [pathAgrees, hb] using htail)
            exact congrFun ih k'
      · intro heq k
        have h0 : u addr = bits 0 := by simpa using congrFun heq 0
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simpa using h0
        · simp only [Fin.cons_succ]
          have htail_eq : cond (u addr) (traceBits r u) (traceBits l u) = Fin.tail bits := by
            funext j
            simpa [Fin.tail] using congrFun heq j.succ
          cases hb : bits 0
          · rw [hb] at h0
            simp only [h0, Bool.cond_false] at htail_eq ⊢
            have ih := (pathAgrees_pathOfBits_iff l (Fin.tail bits) u).mpr htail_eq
            rw [pathAgrees, decide_eq_true_eq] at ih
            exact ih k'
          · rw [hb] at h0
            simp only [h0, Bool.cond_true] at htail_eq ⊢
            have ih := (pathAgrees_pathOfBits_iff r (Fin.tail bits) u).mpr htail_eq
            rw [pathAgrees, decide_eq_true_eq] at ih
            exact ih k'

/-- Whenever `u` agrees with `pathOfBits T bits`, the leaf output of `pathOfBits T bits` equals
`T.eval u`. -/
public theorem eval_eq_snd_of_pathAgrees {s : ℕ} :
    {t : ℕ} → (T : FullDecisionTree s t) → (bits : Fin t → Bool) → (u : Fin s → Bool) →
      pathAgrees (pathOfBits T bits) u = true → T.eval u = (pathOfBits T bits).2
  | 0, .leaf _, _, _, _ => rfl
  | _ + 1, .node addr l r, bits, u, h => by
      have htr := (pathAgrees_pathOfBits_iff (.node addr l r) bits u).mp h
      have h0 : u addr = bits 0 := by simpa [traceBits] using congrFun htr 0
      simp only [eval, pathOfBits, h0]
      cases hb : bits 0
      · simp only [Bool.cond_false]
        have hl : traceBits l u = Fin.tail bits := by
          funext j
          have := congrFun htr j.succ
          simpa [traceBits, h0, hb, Fin.tail] using this
        exact eval_eq_snd_of_pathAgrees l (Fin.tail bits) u
          ((pathAgrees_pathOfBits_iff l (Fin.tail bits) u).mpr hl)
      · simp only [Bool.cond_true]
        have hr : traceBits r u = Fin.tail bits := by
          funext j
          have := congrFun htr j.succ
          simpa [traceBits, h0, hb, Fin.tail] using this
        exact eval_eq_snd_of_pathAgrees r (Fin.tail bits) u
          ((pathAgrees_pathOfBits_iff r (Fin.tail bits) u).mpr hr)

/-- Recursive equivalence giving `Fintype` and exact cardinality of `FullDecisionTree s t`. -/
public def equivStep (s t : ℕ) :
    FullDecisionTree s (t + 1) ≃ Fin s × FullDecisionTree s t × FullDecisionTree s t where
  toFun | .node addr l r => (addr, l, r)
  invFun p := .node p.1 p.2.1 p.2.2
  left_inv | .node _ _ _ => rfl
  right_inv _ := rfl

/-- Equivalence `FullDecisionTree s 0 ≃ Bool`. -/
public def equivZero (s : ℕ) : FullDecisionTree s 0 ≃ Bool where
  toFun | .leaf b => b
  invFun b := .leaf b
  left_inv | .leaf _ => rfl
  right_inv _ := rfl

/-- `Fintype` instance on `FullDecisionTree s t`. -/
@[expose, instance_reducible]
public def instFintype (s : ℕ) : (t : ℕ) → Fintype (FullDecisionTree s t)
  | 0 => Fintype.ofEquiv Bool (equivZero s).symm
  | t + 1 =>
      let _ := instFintype s t
      Fintype.ofEquiv (Fin s × FullDecisionTree s t × FullDecisionTree s t) (equivStep s t).symm

attribute [instance] instFintype

/-- Exact cardinality of `FullDecisionTree s t`: `s ^ (2 ^ t - 1) * 2 ^ (2 ^ t)`. -/
public theorem card_eq (s : ℕ) :
    ∀ t : ℕ, Fintype.card (FullDecisionTree s t) = s ^ (2 ^ t - 1) * 2 ^ (2 ^ t)
  | 0 => by
      change Fintype.card (FullDecisionTree s 0) = 1 * 2
      rw [Fintype.card_congr (equivZero s)]
      simp
  | t + 1 => by
      rw [Fintype.card_congr (equivStep s t), Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, card_eq s t]
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hexp : 2 ^ (t + 1) - 1 = 1 + (2 ^ t - 1) + (2 ^ t - 1) := by
        rw [pow_succ]; omega
      have hpow2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; omega
      rw [hexp, hpow2, pow_add, pow_add, pow_add, pow_one]
      ring

/-- Upper bound `|FullDecisionTree s t| ≤ (2 * s) ^ (2 ^ t)` for `0 < s`. -/
public theorem card_le_two_mul_pow {s : ℕ} (hs : 0 < s) (t : ℕ) :
    Fintype.card (FullDecisionTree s t) ≤ (2 * s) ^ (2 ^ t) := by
  rw [card_eq, mul_pow]
  have h1 : s ^ (2 ^ t - 1) ≤ s ^ (2 ^ t) := Nat.pow_le_pow_right hs (Nat.sub_le _ _)
  calc s ^ (2 ^ t - 1) * 2 ^ (2 ^ t)
      ≤ s ^ (2 ^ t) * 2 ^ (2 ^ t) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (2 ^ t) * s ^ (2 ^ t) := Nat.mul_comm _ _

/-- Cardinality of `FixedPath s t`: `(2 * s) ^ t * 2`. -/
public theorem card_fixedPath (s t : ℕ) :
    Fintype.card (FixedPath s t) = (2 * s) ^ t * 2 := by
  simp only [FixedPath, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ]
  ring

/-- Existence of a maximum-likelihood branch sequence in `FullDecisionTree s t` achieving
probability at least `2^{-t}` over uniform `X ∈ 𝔽₂ⁿ` (`main_proof.tex:70-72, 266-271`). -/
public theorem exists_max_likelihood_path {n s t : ℕ} (T : FullDecisionTree s t)
    (U : (Fin n → ZMod 2) → (Fin s → Bool)) :
    ∃ bits : Fin t → Bool,
      (2 : ℝ) ^ (-(t : ℝ)) ≤
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | pathAgrees (pathOfBits T bits) (U x) = true}).toReal := by
  classical
  have hsum :
      ∑ bits : Fin t → Bool,
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | pathAgrees (pathOfBits T bits) (U x) = true}).toReal = 1 := by
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ZMod 2) := by
      exact_mod_cast Fintype.card_pos
    simp_rw [toOuterMeasure_uniformOfFintype_toReal, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hcard_pos.ne']
    have hpart :
        ∑ bits : Fin t → Bool,
          (Finset.univ.filter fun x : Fin n → ZMod 2 ↦
            pathAgrees (pathOfBits T bits) (U x) = true).card =
        Fintype.card (Fin n → ZMod 2) := by
      have hcongr : ∀ bits : Fin t → Bool,
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦
            pathAgrees (pathOfBits T bits) (U x) = true) =
          Finset.univ.filter (fun x : Fin n → ZMod 2 ↦ traceBits T (U x) = bits) := by
        intro bits
        ext x
        simp [pathAgrees_pathOfBits_iff]
      simp_rw [hcongr]
      rw [← Finset.card_univ (α := Fin n → ZMod 2)]
      exact (Finset.card_eq_sum_card_fiberwise (f := fun x ↦ traceBits T (U x))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    exact_mod_cast hpart
  by_contra hall
  push Not at hall
  have hlt :
      ∑ bits : Fin t → Bool,
        ((uniformOfFintype (Fin n → ZMod 2)).toOuterMeasure
          {x | pathAgrees (pathOfBits T bits) (U x) = true}).toReal <
      ∑ _bits : Fin t → Bool, (2 : ℝ) ^ (-(t : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun bits _ ↦ hall bits
  have hrhs : ∑ _bits : Fin t → Bool, (2 : ℝ) ^ (-(t : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
    simp
  linarith

end FullDecisionTree

/-! ### 3-Party Multiphase Communication Game & Dynamic Multiphase Problem -/

/-- A 3-party Number-on-Forehead (Merlin–Alice–Bob) interactive communication process where
Merlin sends a message in `U_ty` (of `log₂ |U_ty|` bits) to Bob, and then Alice and Bob exchange
`t` interactive rounds in which Alice sends a message in `A_msg` and Bob replies `1` bit
(`new_introduction.tex:39-45`, `main_proof.tex:35-44, 80-82`). -/
public structure MultiphaseNOFProcess (n m : ℕ) (U_ty A_msg : Type) where
  /-- Merlin's single-shot message given `(M, X)`. -/
  merlin : (Fin m → Fin n → ZMod 2) → (Fin n → ZMod 2) → U_ty
  /-- Alice's `t`-round strategy for `(M, i)`: given previous Bob replies `Fin k → Bool`,
  choose Alice's round-`k` message `A_msg`. -/
  aliceSend : (Fin m → Fin n → ZMod 2) → Fin m → (k : ℕ) → (Fin k → Bool) → A_msg
  /-- Bob's `1`-bit reply in round `k` given `(X, i, U)` and Alice's previous messages. -/
  bobReply : (Fin n → ZMod 2) → Fin m → U_ty → (k : ℕ) → (Fin (k + 1) → A_msg) → Bool
  /-- Alice's final Boolean output after `t` rounds of Bob's replies. -/
  aliceOut : (Fin m → Fin n → ZMod 2) → Fin m → (t : ℕ) → (Fin t → Bool) → Bool

namespace MultiphaseNOFProcess

/-- Transcript of Alice's messages and Bob's replies over `t` rounds. -/
@[expose] public def runTranscript {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
    (t : ℕ) → (Fin t → A_msg) × (Fin t → Bool)
  | 0 => (Fin.elim0, Fin.elim0)
  | t + 1 =>
      let prev := runTranscript P M x i t
      let a := P.aliceSend M i t prev.2
      let a' : Fin (t + 1) → A_msg := Fin.snoc prev.1 a
      let b := P.bobReply x i (P.merlin M x) t a'
      (a', Fin.snoc prev.2 b)

/-- Output of a `t`-round `MultiphaseNOFProcess` on `(M, x, i)`. -/
@[expose] public def eval {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg) (t : ℕ)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) : Bool :=
  P.aliceOut M i t (P.runTranscript M x i t).2

/-- A `t`-round `MultiphaseNOFProcess` computes the inner product `⟨M_i, X⟩ mod 2` on a family
`G` of linear operators. -/
@[expose] public def ComputesOn {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg) (t : ℕ)
    (G : Set (Fin m → Fin n → ZMod 2)) : Prop :=
  ∀ M ∈ G, ∀ i x, P.eval t M x i = decide (M i ⬝ᵥ x = 1)

/-- Alice's `t`-round strategy induces a full depth-`t` transcript tree: given Bob's `t`-bit
reply sequence `bits : Fin t → Bool`, record Alice's messages, Bob's replies, and Alice's output. -/
@[expose] public def alicePath {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (i : Fin m) (t : ℕ) (bits : Fin t → Bool) :
    (Fin t → A_msg × Bool) × Bool :=
  (fun k ↦ (P.aliceSend M i k (fun j : Fin k ↦ bits ⟨j.1, lt_trans j.2 k.2⟩), bits k),
    P.aliceOut M i t bits)

/-- Zero-round transcript of a `MultiphaseNOFProcess`. -/
public theorem runTranscript_zero {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
    P.runTranscript M x i 0 = (Fin.elim0, Fin.elim0) := rfl

/-- One-round step equation for `MultiphaseNOFProcess.runTranscript`. -/
public theorem runTranscript_succ {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) (t : ℕ) :
    P.runTranscript M x i (t + 1) =
      let prev := P.runTranscript M x i t
      let a' : Fin (t + 1) → A_msg := Fin.snoc prev.1 (P.aliceSend M i t prev.2)
      (a', Fin.snoc prev.2 (P.bobReply x i (P.merlin M x) t a')) := rfl

/-- Evaluation formula for `MultiphaseNOFProcess.eval`. -/
public theorem eval_eq_aliceOut {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg) (t : ℕ)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
    P.eval t M x i = P.aliceOut M i t (P.runTranscript M x i t).2 := rfl

/-- Output component of `MultiphaseNOFProcess.alicePath`. -/
public theorem alicePath_snd {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (i : Fin m) (t : ℕ) (bits : Fin t → Bool) :
    (P.alicePath M i t bits).2 = P.aliceOut M i t bits := rfl

/-- Bob checks whether a transcript path `p` is consistent with his replies on `(x, i, u)`. -/
@[expose] public def bobConsistent {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg) {t : ℕ}
    (x : Fin n → ZMod 2) (i : Fin m) (u : U_ty) (p : (Fin t → A_msg × Bool) × Bool) : Bool :=
  decide (∀ k : Fin t,
    P.bobReply x i u k (fun j : Fin (k.1 + 1) ↦ (p.1 ⟨j.1, by omega⟩).1) = (p.1 k).2)

/-- Bob's consistency check on `alicePath P M i t bits` holds iff `bits` equals the actual Bob
reply sequence `(runTranscript P M x i t).2`. -/
public theorem bobConsistent_alicePath_iff {n m : ℕ} {U_ty A_msg : Type}
    (P : MultiphaseNOFProcess n m U_ty A_msg)
    (M : Fin m → Fin n → ZMod 2) (x : Fin n → ZMod 2) (i : Fin m) :
    ∀ (t : ℕ) (bits : Fin t → Bool),
      P.bobConsistent x i (P.merlin M x) (P.alicePath M i t bits) = true ↔
        (P.runTranscript M x i t).2 = bits
  | 0, bits => by
      rw [bobConsistent, decide_eq_true_iff]
      constructor
      · intro _; funext k; exact k.elim0
      · intro _ k; exact k.elim0
  | t + 1, bits => by
      let initBits : Fin t → Bool := fun j ↦ bits j.castSucc
      have hprev_msgs : ∀ (r : ℕ) (hr : r ≤ t + 1),
          (P.runTranscript M x i r).2 = (fun j : Fin r ↦ bits ⟨j.1, lt_of_lt_of_le j.2 hr⟩) →
          ∀ (k : Fin r), (P.runTranscript M x i r).1 k =
            P.aliceSend M i k.1 (fun l : Fin k.1 ↦ bits ⟨l.1, by omega⟩) := by
        intro r
        induction r with
        | zero => intro _ _ k; exact k.elim0
        | succ r ih =>
          intro hr htr_r k
          have htr_r0 : (P.runTranscript M x i r).2 =
              fun j : Fin r ↦ bits ⟨j.1, by omega⟩ := by
            funext j
            have := congrFun htr_r j.castSucc
            simpa [runTranscript, Fin.snoc_castSucc] using this
          refine Fin.lastCases ?_ (fun k' ↦ ?_) k
          · simp only [runTranscript, Fin.snoc_last, Fin.val_last, htr_r0]
          · simp only [runTranscript, Fin.snoc_castSucc]
            exact ih (Nat.le_of_succ_le hr) htr_r0 k'
      rw [bobConsistent, decide_eq_true_iff]
      constructor
      · intro h
        have hinit : P.bobConsistent x i (P.merlin M x) (P.alicePath M i t initBits) = true := by
          rw [bobConsistent, decide_eq_true_iff]
          intro k
          exact h k.castSucc
        have htr_init : (P.runTranscript M x i t).2 = initBits :=
          (bobConsistent_alicePath_iff P M x i t initBits).mp hinit
        have hlast := h (Fin.last t)
        have ht_msgs := hprev_msgs t (Nat.le_succ t) htr_init
        have htr_msgs :
            Fin.snoc (P.runTranscript M x i t).1
                (P.aliceSend M i t (P.runTranscript M x i t).2) =
              fun j : Fin (t + 1) ↦
                P.aliceSend M i j.1 (fun l : Fin j.1 ↦ bits ⟨l.1, lt_trans l.2 j.2⟩) := by
          funext j
          refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · simp only [Fin.snoc_last, Fin.val_last, htr_init]
            rfl
          · simp only [Fin.snoc_castSucc]
            exact ht_msgs j'
        funext k
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · simp only [runTranscript, Fin.snoc_last]
          rw [htr_msgs]
          simpa [alicePath, Fin.val_last] using hlast
        · simp only [runTranscript, Fin.snoc_castSucc]
          exact congrFun htr_init k'
      · intro htr
        have htr_init : (P.runTranscript M x i t).2 = initBits := by
          funext j
          have := congrFun htr j.castSucc
          simpa [runTranscript, Fin.snoc_castSucc] using this
        have hprev : ∀ k : Fin t,
            P.bobReply x i (P.merlin M x) k.1
              (fun j : Fin (k.1 + 1) ↦
                P.aliceSend M i j.1 (fun l : Fin j.1 ↦ bits ⟨l.1, by omega⟩)) = bits k.castSucc :=
          by
            have h0 := (bobConsistent_alicePath_iff P M x i t initBits).mpr htr_init
            rw [bobConsistent, decide_eq_true_iff] at h0
            exact h0
        intro k
        refine Fin.lastCases ?_ (fun k' ↦ hprev k') k
        have hlast_eq : (P.runTranscript M x i (t + 1)).2 (Fin.last t) = bits (Fin.last t) :=
          congrFun htr (Fin.last t)
        have hmsgs := hprev_msgs (t + 1) le_rfl htr
        have harg : (fun j : Fin (t + 1) ↦
            P.aliceSend M i j.1 (fun l : Fin j.1 ↦ bits ⟨l.1, by omega⟩)) =
            (P.runTranscript M x i (t + 1)).1 := by
          funext j; exact (hmsgs j).symm
        simpa [alicePath, Fin.val_last, harg, runTranscript, Fin.snoc_last] using hlast_eq

end MultiphaseNOFProcess

/-- A 1-bit cell-probe data structure solving the dynamic **Multiphase Problem**
(`new_introduction.tex:47-53`): preprocess `M ∈ 𝔽₂^{m × n}` into `cells` 1-bit cells, update with
`X ∈ 𝔽₂ⁿ` in at most `n * t_u` probes, and answer any query `i ∈ [m]` in at most `t_q` probes. -/
public structure DynamicMultiphaseDS (n m cells t_u t_q : ℕ) where
  /-- Preprocessing phase: initialize `cells` 1-bit cells from `M`. -/
  preprocess : (Fin m → Fin n → ZMod 2) → Cslib.CellProbe.Mem cells 1
  /-- Update phase: adaptive 1-bit cell-probe tree processing the update vector `X ∈ 𝔽₂ⁿ`. -/
  update : (Fin n → ZMod 2) → Cslib.CellProbe.ProbeTree cells 1 PUnit
  /-- Total update probes are at most `n * t_u`. -/
  update_probes_le : ∀ M x, (update x).probes (preprocess M) ≤ n * t_u
  /-- Query phase: adaptive 1-bit cell-probe tree answering query `i ∈ [m]`. -/
  query : Fin m → Cslib.CellProbe.ProbeTree cells 1 Bool
  /-- Worst-case query time is at most `t_q` probes. -/
  query_depth_le : ∀ i, (query i).depth ≤ t_q
  /-- Correctness: querying `i` after preprocessing `M` and updating with `X` outputs `⟨M_i, X⟩`. -/
  correct : ∀ M x i,
    ((query i).run ((update x).nextMem (preprocess M))).1 = decide (M i ⬝ᵥ x = 1)

/-! ### Unified 3-Round Compressed Communication Process (`main_proof.tex:59-97`) -/

/-- Unified 3-round compressed communication process on a nonempty family `G ⊆ S^m` of linear
operators (`main_proof.tex:59-97`):
1. Merlin sends `merlin M X : U_ty` to Bob.
2. For each `i ∈ [m]`, Alice sends `alice M i : Msg` (depending only on `M` and `i`).
3. Bob computes `bobFlag i (alice M i) U X : Bool`. If `true`, Bob outputs
   `bobDetOut i (alice M i) U X`; if `false`, Bob outputs an independent uniform random bit `R`.

This single interface unifies Protocol 3 (`thm:main`), general 3-party NOF compression
(`rem:multiphase` / `cor:multiphase`), and whole-tree transmission (`lem:tight_log_bound`). -/
public structure CompressedProcess (n m : ℕ) (S : Finset (Fin n → ZMod 2))
    (G : Finset (Fin m → S)) (U_ty Msg : Type) where
  /-- Merlin's single-shot message given `(M, X)`. -/
  merlin : G → (Fin n → ZMod 2) → U_ty
  /-- Alice's compressed message for query `i ∈ [m]` (independent of `X`). -/
  alice : G → Fin m → Msg
  /-- Bob's consistency flag `B_i ∈ Bool` (always `true` when Bob outputs deterministically). -/
  bobFlag : Fin m → Msg → U_ty → (Fin n → ZMod 2) → Bool
  /-- Bob's deterministic output when `bobFlag = true`. -/
  bobDetOut : Fin m → Msg → U_ty → (Fin n → ZMod 2) → Bool

namespace CompressedProcess

/-- Bob's final Boolean output `Z_i` given `(M, X, i)` and an independent coin flip `r : Bool`. -/
@[expose] public def output {n m : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
    {U_ty Msg : Type} (P : CompressedProcess n m S G U_ty Msg)
    (M : G) (x : Fin n → ZMod 2) (i : Fin m) (r : Bool) : Bool :=
  if P.bobFlag i (P.alice M i) (P.merlin M x) x then
    P.bobDetOut i (P.alice M i) (P.merlin M x) x
  else r

/-- When Bob's consistency flag holds, `CompressedProcess.output` returns `bobDetOut`. -/
public theorem output_of_bobFlag_true {n m : ℕ} {S : Finset (Fin n → ZMod 2)}
    {G : Finset (Fin m → S)} {U_ty Msg : Type} (P : CompressedProcess n m S G U_ty Msg)
    {M : G} {x : Fin n → ZMod 2} {i : Fin m} {r : Bool}
    (h : P.bobFlag i (P.alice M i) (P.merlin M x) x = true) :
    P.output M x i r = P.bobDetOut i (P.alice M i) (P.merlin M x) x := by
  simp [output, h]

/-- When Bob's consistency flag fails, `CompressedProcess.output` returns the random coin `r`. -/
public theorem output_of_bobFlag_false {n m : ℕ} {S : Finset (Fin n → ZMod 2)}
    {G : Finset (Fin m → S)} {U_ty Msg : Type} (P : CompressedProcess n m S G U_ty Msg)
    {M : G} {x : Fin n → ZMod 2} {i : Fin m} {r : Bool}
    (h : P.bobFlag i (P.alice M i) (P.merlin M x) x = false) :
    P.output M x i r = r := by
  simp [output, h]

/-- Bob's final output as a sign in `{±1}`. -/
@[expose] public def outputSign {n m : ℕ} {S : Finset (Fin n → ZMod 2)} {G : Finset (Fin m → S)}
    {U_ty Msg : Type} (P : CompressedProcess n m S G U_ty Msg)
    (M : G) (x : Fin n → ZMod 2) (i : Fin m) (r : Bool) : ℝ :=
  StaticCellProbeDS.boolToSign (P.output M x i r)

end CompressedProcess

/-! ### Circuits with Unbounded Fan-In Arbitrary Gates (`arbitrary_gates.tex:5-60`) -/

/-- The unbounded fan-in signature of all arbitrary Boolean gates (`arbitrary_gates.tex:8`). -/
@[expose] public def arbitraryGateSignature : Cslib.Circuits.Signature where
  Op := Σ k : ℕ, (Fin k → Bool) → Bool
  Arity op := op.1

/-- Natural interpretation of `arbitraryGateSignature`, applying each gate's Boolean function. -/
@[expose] public def arbitraryGateInterpretation :
    Cslib.Circuits.Interpretation arbitraryGateSignature Bool :=
  fun op args ↦ op.2 args

/-- Total number of wires (sum of fan-ins across all internal gates) of any `Cslib` circuit
(`arbitrary_gates.tex:8, 58`). -/
public def circuitWireCount {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (c : Cslib.Circuits.Circuit σ n m) : ℕ :=
  c.program.cost σ.Arity

/-- Exact sum formula for `circuitWireCount` over all gates of `c`. -/
public theorem circuitWireCount_eq_sum {σ : Cslib.Circuits.Signature} {n m : ℕ}
    (c : Cslib.Circuits.Circuit σ n m) :
    circuitWireCount c = ∑ k : Fin c.size, σ.Arity (c.program.lines k).op := by
  classical
  have haux : ∀ {g : ℕ} (p : Cslib.Circuits.Program σ n g),
      p.cost σ.Arity = ∑ k : Fin g, σ.Arity (p.lines k).op := by
    intro g p
    induction p with
    | empty => simp [Cslib.Circuits.Program.cost_empty]
    | gate p line ih =>
      rw [Cslib.Circuits.Program.cost_gate, Fin.sum_univ_castSucc, ih]
      simp [Cslib.Circuits.Program.lines_gate_castSucc, Cslib.Circuits.Program.lines_gate_last]
  exact haux c.program

/-- Helper computing `f^*(n)`: the number of times a strictly-decreasing-above-1 function `f`
must be applied to `n` to reach a value `≤ 1` (`arbitrary_gates.tex:16`). -/
@[expose] public def iterToOneAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + iterToOneAux f fuel (f n)

/-- Star operator `f^*(n)` bounded by `n` steps (`arbitrary_gates.tex:16`). -/
@[expose] public def iterToOne (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  iterToOneAux f n n

/-- The slowly growing inverse-Ackermann-type hierarchy `λ_d(n)` (`arbitrary_gates.tex:15-17`):
`λ_1(n) = ⌊√n⌋`, `λ_2(n) = ⌈log₂ n⌉`, and `λ_d(n) = λ_{d-2}^*(n)` for `d ≥ 3`. -/
@[expose] public def invAckermannLambda : ℕ → ℕ → ℕ
  | 0, n => n
  | 1, n => Nat.sqrt n
  | 2, n => Nat.clog 2 n
  | d + 3, n => iterToOne (invAckermannLambda (d + 1)) n

/-- Base case of `iterToOneAux`: stopping when `n ≤ 1`. -/
public theorem iterToOneAux_succ_of_le_one (f : ℕ → ℕ) (fuel n : ℕ) (hn : n ≤ 1) :
    iterToOneAux f (fuel + 1) n = 0 := by
  simp [iterToOneAux, hn]

/-- Recursive step of `iterToOneAux` when `1 < n`. -/
public theorem iterToOneAux_succ_of_gt_one (f : ℕ → ℕ) (fuel n : ℕ) (hn : 1 < n) :
    iterToOneAux f (fuel + 1) n = 1 + iterToOneAux f fuel (f n) := by
  have hnot : ¬ n ≤ 1 := by omega
  simp [iterToOneAux, hnot]

/-- Evaluation formula for `iterToOne`. -/
public theorem iterToOne_eq_aux (f : ℕ → ℕ) (n : ℕ) :
    iterToOne f n = iterToOneAux f n n := rfl

/-- `λ₁(n) = ⌊√n⌋`. -/
public theorem invAckermannLambda_one (n : ℕ) : invAckermannLambda 1 n = Nat.sqrt n := rfl

/-- `λ₂(n) = ⌈log₂ n⌉`. -/
public theorem invAckermannLambda_two (n : ℕ) : invAckermannLambda 2 n = Nat.clog 2 n := rfl

/-- `λ_{d+3}(n) = λ_{d+1}^*(n)`. -/
public theorem invAckermannLambda_add_three (d n : ℕ) :
    invAckermannLambda (d + 3) n = iterToOne (invAckermannLambda (d + 1)) n := rfl

end Papers.arxiv_2509_02730
