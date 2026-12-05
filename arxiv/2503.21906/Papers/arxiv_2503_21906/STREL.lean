module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2503_21906.Algebra
public import Papers.arxiv_2503_21906.SpatialModel

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# STREL, SpLTL, Algebraic Semantics, and Timed-to-Untimed Translation

This module formalizes Section 2.2 (`main.tex:708-832`) and Section 3.1 (`main.tex:893-944`,
Lemma `lemma:strel-spltl`) of `arXiv:2503.21906`:

- `Trace L W` and `Labeling L W A K` (`main.tex:771-784`).
- `STRELFormula A F D` (including derived operators `eventually`, `globally`, `somewhere`,
  `everywhere`, and `surround`) and `SpLTLFormula A F D` (`main.tex:712-766`, `main.tex:895-905`).
- Full quantitative algebraic semantics `STRELFormula.eval` and `SpLTLFormula.eval` over any
  `DeMorganAlgebra K`, plus Boolean satisfaction `STRELFormula.Satisfies` and
  `SpLTLFormula.Satisfies` (`main.tex:788-832`).
- Lemma `lemma:strel-spltl`:
  - `strel_toSpLTL_eval_eq` and `strel_toSpLTL_satisfies_iff`: exact equivalence of `φ.toSpLTL`
    over every `DeMorganAlgebra K` and for Boolean satisfaction.
  - `strel_toSpLTL_subformulas_card_le`: exact linear subformula-closure bound
    `|sub(φ.toSpLTL)| ≤ size(φ) + 3 * intervalUpperSum(φ)` valid at arbitrary nesting depth.
  - `untilInf_eq_globally_until_counterexample`: refutation of the intermediate proof identity
    `φ U_{[t₁, ∞)} ψ ≡ G_{[0, t₁]} (φ U ψ)` (`main.tex:927-928`).
  - `strel_toSpLTL_width_bound_counterexample`: lower bound via next-depth stutter invariance
    refuting an interval-width-only `O(∑ (t₂ - t₁))` size bound (`main.tex:918-919, 942-943`).
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Traces and Labelings -/

/-- A finite trace `σ = S_0 S_1 ... S_{n-1}` of `W`-spatial models over location universe `L`
(`main.tex:771-784`). -/
abbrev Trace (L W : Type*) := List (SpatialModel L W)

/-- A `K`-labeling function `ν : S_W^L × L × A → K` assigning a De Morgan algebra value to each
atomic predicate `μ ∈ A` at location `l ∈ L` in spatial model `S` (`main.tex:780-782`). -/
abbrev Labeling (L W A K : Type*) := SpatialModel L W → L → A → K

/-! ### Bounded Distributive Lattice Helper Lemmas -/

/-- Left distributivity of `⊓` over finite suprema in a bounded distributive lattice. -/
theorem inf_finset_sup {ι K : Type*} [DistribLattice K] [BoundedOrder K]
    (a : K) (s : Finset ι) (f : ι → K) :
    a ⊓ s.sup f = s.sup fun i ↦ a ⊓ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]

/-- Left distributivity of `⊔` over finite infima in a bounded distributive lattice. -/
theorem sup_finset_inf {ι K : Type*} [DistribLattice K] [BoundedOrder K]
    (a : K) (s : Finset ι) (f : ι → K) :
    a ⊔ s.inf f = s.inf fun i ↦ a ⊔ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.inf_insert, Finset.inf_insert, sup_inf_left, ih]

/-! ### STREL Syntax and Derived Operators -/

/-- Discrete-time Spatio-Temporal Reach and Escape Logic (STREL) formulas (`main.tex:712-721`),
parameterized by atomic predicates `A`, distance-function symbols `F`, and distance domain `D`.
Taking `F := W → D` with `distFn := id` recovers arbitrary edge-distance functions `f : W → D`. -/
inductive STRELFormula (A F D : Type*) : Type _ where
  /-- Constant truth `⊤`. -/
  | top : STRELFormula A F D
  /-- Constant falsity `⊥`. -/
  | bot : STRELFormula A F D
  /-- Atomic predicate `μ`. -/
  | atom (μ : A) : STRELFormula A F D
  /-- Negation `¬φ`. -/
  | neg (φ : STRELFormula A F D) : STRELFormula A F D
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : STRELFormula A F D) : STRELFormula A F D
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : STRELFormula A F D) : STRELFormula A F D
  /-- Discrete-time next `○ φ`. -/
  | next (φ : STRELFormula A F D) : STRELFormula A F D
  /-- Bounded temporal until `φ₁ U_{[t₁, t₂]} φ₂`. -/
  | tUntil (t₁ t₂ : ℕ) (φ₁ φ₂ : STRELFormula A F D) : STRELFormula A F D
  /-- Unbounded temporal until `φ₁ U_{[t₁, ∞)} φ₂` (used in `main.tex:925, 1592, 1608`). -/
  | tUntilInf (t₁ : ℕ) (φ₁ φ₂ : STRELFormula A F D) : STRELFormula A F D
  /-- Spatial reach `φ₁ R^f_{[d₁, d₂]} φ₂`. -/
  | reach (d₁ d₂ : D) (f : F) (φ₁ φ₂ : STRELFormula A F D) : STRELFormula A F D
  /-- Spatial escape `E^f_{[d₁, d₂]} φ`. -/
  | escape (d₁ d₂ : D) (f : F) (φ : STRELFormula A F D) : STRELFormula A F D
  deriving DecidableEq

namespace STRELFormula

variable {A F D : Type*}

/-- Derived bounded *Eventually* operator `F_{[t₁, t₂]} φ := ⊤ U_{[t₁, t₂]} φ` (`main.tex:751`). -/
def eventually (t₁ t₂ : ℕ) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .tUntil t₁ t₂ .top φ

/-- Derived unbounded *Eventually* operator `F_{[t₁, ∞)} φ := ⊤ U_{[t₁, ∞)} φ`. -/
def eventuallyInf (t₁ : ℕ) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .tUntilInf t₁ .top φ

/-- Derived bounded *Globally* operator `G_{[t₁, t₂]} φ := ¬ F_{[t₁, t₂]} ¬φ` (`main.tex:752`). -/
def globally (t₁ t₂ : ℕ) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .neg (.eventually t₁ t₂ (.neg φ))

/-- Derived unbounded *Globally* operator `G_{[t₁, ∞)} φ := ¬ F_{[t₁, ∞)} ¬φ`. -/
def globallyInf (t₁ : ℕ) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .neg (.eventuallyInf t₁ (.neg φ))

/-- Derived *Somewhere* operator `◇◇^f_{[d₁, d₂]} φ := ⊤ R^f_{[d₁, d₂]} φ` (`main.tex:756`). -/
def somewhere (d₁ d₂ : D) (f : F) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .reach d₁ d₂ f .top φ

/-- Derived *Everywhere* operator `□□^f_{[d₁, d₂]} φ := ¬ ◇◇^f_{[d₁, d₂]} ¬φ`
(`main.tex:758-759`). -/
def everywhere (d₁ d₂ : D) (f : F) (φ : STRELFormula A F D) : STRELFormula A F D :=
  .neg (.somewhere d₁ d₂ f (.neg φ))

/-- Derived *Surround* operator `φ₁ ⊚^f_{≤ d} φ₂` (`main.tex:760-766`). -/
def surround [DistanceDomain D] (d : D) (f : F) (φ₁ φ₂ : STRELFormula A F D) :
    STRELFormula A F D :=
  .and φ₁ (.and (.neg (.reach ⊥ d f φ₁ (.neg (.or φ₁ φ₂)))) (.neg (.escape d ⊤ f φ₁)))

/-- Syntactic size `|φ|` counting all AST constructors and atoms (`main.tex:918`). -/
def size : STRELFormula A F D → ℕ
  | .top | .bot | .atom _ => 1
  | .neg φ | .next φ | .escape _ _ _ φ => 1 + φ.size
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .tUntil _ _ φ₁ φ₂ | .tUntilInf _ φ₁ φ₂ | .reach _ _ _ φ₁ φ₂ =>
    1 + φ₁.size + φ₂.size

/-- Every STREL formula has positive syntactic size. -/
theorem size_pos (φ : STRELFormula A F D) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- Sum of upper temporal interval endpoints across all timed `Until` subformulas of `φ`. -/
def intervalUpperSum : STRELFormula A F D → ℕ
  | .top | .bot | .atom _ => 0
  | .neg φ | .next φ | .escape _ _ _ φ => φ.intervalUpperSum
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .reach _ _ _ φ₁ φ₂ => φ₁.intervalUpperSum + φ₂.intervalUpperSum
  | .tUntil _ t₂ φ₁ φ₂ => t₂ + φ₁.intervalUpperSum + φ₂.intervalUpperSum
  | .tUntilInf t₁ φ₁ φ₂ => t₁ + φ₁.intervalUpperSum + φ₂.intervalUpperSum

/-- Sum of temporal interval widths `t₂ - t₁` across all bounded `Until` subformulas of `φ`. -/
def intervalWidthSum : STRELFormula A F D → ℕ
  | .top | .bot | .atom _ => 0
  | .neg φ | .next φ | .escape _ _ _ φ => φ.intervalWidthSum
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .reach _ _ _ φ₁ φ₂ | .tUntilInf _ φ₁ φ₂ =>
    φ₁.intervalWidthSum + φ₂.intervalWidthSum
  | .tUntil t₁ t₂ φ₁ φ₂ => (t₂ - t₁) + φ₁.intervalWidthSum + φ₂.intervalWidthSum

/-- Quantitative algebraic semantics `ρ_l(σ, φ, t)` of a discrete-time STREL formula `φ` over a
De Morgan algebra `K` (`main.tex:788-822`). The temporal `Until` inner conjunction runs over
`t ≤ t'' < t'` (correcting the reversed bounds `[t', t]` in `main.tex:802`) and `next` uses
strong finite-trace semantics (`⊥` when `t + 1 ≥ σ.length`). -/
def eval {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W) :
    STRELFormula A F D → L → ℕ → K
  | .top, _, _ => ⊤
  | .bot, _, _ => ⊥
  | .atom μ, l, t =>
    if h : t < σ.length then ν σ[t] l μ else ⊥
  | .neg φ, l, t => DeMorganAlgebra.dmNeg (φ.eval distFn ν σ l t)
  | .and φ₁ φ₂, l, t => φ₁.eval distFn ν σ l t ⊓ φ₂.eval distFn ν σ l t
  | .or φ₁ φ₂, l, t => φ₁.eval distFn ν σ l t ⊔ φ₂.eval distFn ν σ l t
  | .next φ, l, t =>
    if t + 1 < σ.length then φ.eval distFn ν σ l (t + 1) else ⊥
  | .tUntil t₁ t₂ φ₁ φ₂, l, t =>
    ((Finset.Icc (t + t₁) (t + t₂)).filter (· < σ.length)).sup fun t' ↦
      φ₂.eval distFn ν σ l t' ⊓
        (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t''
  | .tUntilInf t₁ φ₁ φ₂, l, t =>
    (Finset.Ico (t + t₁) σ.length).sup fun t' ↦
      φ₂.eval distFn ν σ l t' ⊓
        (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t''
  | .reach d₁ d₂ f φ₁ φ₂, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
          if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
              τ.prefixDistance (distFn f) i.val ≤ d₂ then
            φ₂.eval distFn ν σ τ.nodes[i] t ⊓
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                φ₁.eval distFn ν σ τ.nodes[j] t
          else ⊥
    else ⊥
  | .escape d₁ d₂ f φ, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
          if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
              σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
              φ.eval distFn ν σ τ.nodes[i] t
          else ⊥
    else ⊥

/-- Boolean satisfaction relation `σ ⊨ (φ, l)` (`main.tex:827-829`): `ρ_l(σ, φ, 0) = true`. -/
def Satisfies {L W : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool) (l : L) (σ : Trace L W)
    (φ : STRELFormula A F D) : Prop :=
  φ.eval distFn ν σ l 0 = true

/-- Boolean satisfaction unfolds to `φ.eval distFn ν σ l 0 = true`. -/
theorem satisfies_iff {L W : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool) (l : L) (σ : Trace L W)
    (φ : STRELFormula A F D) :
    φ.Satisfies distFn ν l σ ↔ φ.eval distFn ν σ l 0 = true :=
  Iff.rfl

section StrelEvalEqns

variable {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]

/-- Semantics of `STRELFormula.atom`. -/
theorem eval_atom (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (μ : A) (l : L) (t : ℕ) :
    (STRELFormula.atom μ : STRELFormula A F D).eval distFn ν σ l t =
      if h : t < σ.length then ν σ[t] l μ else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `STRELFormula.neg`. -/
theorem eval_neg (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.neg φ).eval distFn ν σ l t =
      DeMorganAlgebra.dmNeg (φ.eval distFn ν σ l t) := by
  conv_lhs => unfold eval

/-- Semantics of `STRELFormula.and`. -/
theorem eval_and (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ₁ φ₂ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.and φ₁ φ₂).eval distFn ν σ l t =
      φ₁.eval distFn ν σ l t ⊓ φ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `STRELFormula.or`. -/
theorem eval_or (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ₁ φ₂ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.or φ₁ φ₂).eval distFn ν σ l t =
      φ₁.eval distFn ν σ l t ⊔ φ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `STRELFormula.tUntilInf`. -/
theorem eval_tUntilInf (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (t₁ : ℕ) (φ₁ φ₂ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.tUntilInf t₁ φ₁ φ₂).eval distFn ν σ l t =
      (Finset.Ico (t + t₁) σ.length).sup fun t' ↦
        φ₂.eval distFn ν σ l t' ⊓
          (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t'' := by
  conv_lhs => unfold eval

/-- Semantics of `STRELFormula.reach`. -/
theorem eval_reach (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (φ₁ φ₂ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.reach d₁ d₂ f φ₁ φ₂).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              φ₂.eval distFn ν σ τ.nodes[i] t ⊓
                (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                  φ₁.eval distFn ν σ τ.nodes[j] t
            else ⊥
      else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of derived `STRELFormula.globallyInf`: finite infimum over `t' ∈ [t + t₁, |σ|)`. -/
theorem eval_globallyInf (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (t₁ : ℕ) (φ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.globallyInf t₁ φ).eval distFn ν σ l t =
      (Finset.Ico (t + t₁) σ.length).inf fun t' ↦ φ.eval distFn ν σ l t' := by
  simp only [globallyInf, eventuallyInf, eval, DeMorganAlgebra.dmNeg_finset_sup]
  refine Finset.inf_congr rfl fun t' _ ↦ ?_
  have htop : (Finset.Ico t t').inf (fun _ ↦ (⊤ : K)) = ⊤ :=
    eq_top_iff.mpr (Finset.le_inf fun _ _ ↦ le_rfl)
  simp [htop]

/-- Semantics of derived `STRELFormula.somewhere`: supremum over routes and distance-bounded
prefix endpoints. -/
theorem eval_somewhere (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (φ : STRELFormula A F D) (l : L) (t : ℕ) :
    (STRELFormula.somewhere d₁ d₂ f φ).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              φ.eval distFn ν σ τ.nodes[i] t
            else ⊥
      else ⊥ := by
  simp only [somewhere, eval]
  split_ifs with ht
  · refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · rfl
  · rfl

end StrelEvalEqns

end STRELFormula

/-! ### Spatial Linear Temporal Logic (SpLTL) -/

/-- Untimed Spatial Linear Temporal Logic (SpLTL) formulas (`main.tex:895-905`), matching STREL
without temporal intervals on `Until`. -/
inductive SpLTLFormula (A F D : Type*) : Type _ where
  /-- Constant truth `⊤`. -/
  | top : SpLTLFormula A F D
  /-- Constant falsity `⊥`. -/
  | bot : SpLTLFormula A F D
  /-- Atomic predicate `μ`. -/
  | atom (μ : A) : SpLTLFormula A F D
  /-- Negation `¬φ`. -/
  | neg (φ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Discrete-time next `○ φ`. -/
  | next (φ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Untimed temporal until `φ₁ U φ₂`. -/
  | tUntil (φ₁ φ₂ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Spatial reach `φ₁ R^f_{[d₁, d₂]} φ₂`. -/
  | reach (d₁ d₂ : D) (f : F) (φ₁ φ₂ : SpLTLFormula A F D) : SpLTLFormula A F D
  /-- Spatial escape `E^f_{[d₁, d₂]} φ`. -/
  | escape (d₁ d₂ : D) (f : F) (φ : SpLTLFormula A F D) : SpLTLFormula A F D
  deriving DecidableEq

namespace SpLTLFormula

variable {A F D : Type*}

/-- Syntactic size `|φ|` of an SpLTL formula. -/
def size : SpLTLFormula A F D → ℕ
  | .top | .bot | .atom _ => 1
  | .neg φ | .next φ | .escape _ _ _ φ => 1 + φ.size
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .tUntil φ₁ φ₂ | .reach _ _ _ φ₁ φ₂ => 1 + φ₁.size + φ₂.size

/-- Every SpLTL formula has positive syntactic size. -/
theorem size_pos (φ : SpLTLFormula A F D) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

/-- Maximum nesting depth of temporal `next` (`○`) operators in an SpLTL formula. -/
def nextDepth : SpLTLFormula A F D → ℕ
  | .top | .bot | .atom _ => 0
  | .neg φ | .escape _ _ _ φ => φ.nextDepth
  | .next φ => φ.nextDepth + 1
  | .and φ₁ φ₂ | .or φ₁ φ₂ | .tUntil φ₁ φ₂ | .reach _ _ _ φ₁ φ₂ =>
    max φ₁.nextDepth φ₂.nextDepth

/-- The `next` nesting depth of any SpLTL formula is strictly less than its syntactic size. -/
theorem nextDepth_lt_size (φ : SpLTLFormula A F D) : φ.nextDepth < φ.size := by
  induction φ with
  | top | bot | atom _ => simp [nextDepth, size]
  | neg φ ih | escape _ _ _ φ ih => simp only [nextDepth, size]; omega
  | next φ ih => simp only [nextDepth, size]; omega
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | tUntil φ₁ φ₂ ih₁ ih₂ | reach _ _ _ φ₁ φ₂ ih₁ ih₂ =>
    simp only [nextDepth, size]
    omega

/-- Finite set of all distinct syntactic subformulas of an SpLTL formula. -/
noncomputable def subformulas (φ : SpLTLFormula A F D) : Finset (SpLTLFormula A F D) := by
  classical
  exact match φ with
  | .top | .bot | .atom _ => {φ}
  | .neg ψ | .next ψ | .escape _ _ _ ψ => insert φ ψ.subformulas
  | .and ψ₁ ψ₂ | .or ψ₁ ψ₂ | .tUntil ψ₁ ψ₂ | .reach _ _ _ ψ₁ ψ₂ =>
    insert φ (ψ₁.subformulas ∪ ψ₂.subformulas)

/-- Every SpLTL formula belongs to its own subformula set. -/
theorem self_mem_subformulas (φ : SpLTLFormula A F D) : φ ∈ φ.subformulas := by
  classical
  cases φ <;> simp [subformulas]

/-- Subformulas of `φ` belong to the subformulas of `neg φ`. -/
theorem subformulas_subset_neg (φ : SpLTLFormula A F D) :
    φ.subformulas ⊆ (SpLTLFormula.neg φ).subformulas := by
  classical
  intro x hx; simp [subformulas, hx]

/-- Subformulas of `φ` belong to the subformulas of `next φ`. -/
theorem subformulas_subset_next (φ : SpLTLFormula A F D) :
    φ.subformulas ⊆ (SpLTLFormula.next φ).subformulas := by
  classical
  intro x hx; simp [subformulas, hx]

/-- Subformulas of `φ` belong to the subformulas of `escape d₁ d₂ f φ`. -/
theorem subformulas_subset_escape (d₁ d₂ : D) (f : F) (φ : SpLTLFormula A F D) :
    φ.subformulas ⊆ (SpLTLFormula.escape d₁ d₂ f φ).subformulas := by
  classical
  intro x hx; simp [subformulas, hx]

/-- Subformulas of `φ₁` and `φ₂` belong to the subformulas of `and φ₁ φ₂`. -/
theorem subformulas_subset_and (φ₁ φ₂ : SpLTLFormula A F D) :
    φ₁.subformulas ⊆ (SpLTLFormula.and φ₁ φ₂).subformulas ∧
    φ₂.subformulas ⊆ (SpLTLFormula.and φ₁ φ₂).subformulas := by
  classical
  exact ⟨fun x hx ↦ by simp [subformulas, hx], fun x hx ↦ by simp [subformulas, hx]⟩

/-- Subformulas of `φ₁` and `φ₂` belong to the subformulas of `or φ₁ φ₂`. -/
theorem subformulas_subset_or (φ₁ φ₂ : SpLTLFormula A F D) :
    φ₁.subformulas ⊆ (SpLTLFormula.or φ₁ φ₂).subformulas ∧
    φ₂.subformulas ⊆ (SpLTLFormula.or φ₁ φ₂).subformulas := by
  classical
  exact ⟨fun x hx ↦ by simp [subformulas, hx], fun x hx ↦ by simp [subformulas, hx]⟩

/-- Subformulas of `φ₁` and `φ₂` belong to the subformulas of `tUntil φ₁ φ₂`. -/
theorem subformulas_subset_tUntil (φ₁ φ₂ : SpLTLFormula A F D) :
    φ₁.subformulas ⊆ (SpLTLFormula.tUntil φ₁ φ₂).subformulas ∧
    φ₂.subformulas ⊆ (SpLTLFormula.tUntil φ₁ φ₂).subformulas := by
  classical
  exact ⟨fun x hx ↦ by simp [subformulas, hx], fun x hx ↦ by simp [subformulas, hx]⟩

/-- Subformulas of `φ₁` and `φ₂` belong to the subformulas of `reach d₁ d₂ f φ₁ φ₂`. -/
theorem subformulas_subset_reach (d₁ d₂ : D) (f : F) (φ₁ φ₂ : SpLTLFormula A F D) :
    φ₁.subformulas ⊆ (SpLTLFormula.reach d₁ d₂ f φ₁ φ₂).subformulas ∧
    φ₂.subformulas ⊆ (SpLTLFormula.reach d₁ d₂ f φ₁ φ₂).subformulas := by
  classical
  exact ⟨fun x hx ↦ by simp [subformulas, hx], fun x hx ↦ by simp [subformulas, hx]⟩

/-- The number of distinct subformulas is bounded by syntactic size `|φ|`. -/
theorem subformulas_card_le_size (φ : SpLTLFormula A F D) : φ.subformulas.card ≤ φ.size := by
  classical
  induction φ with
  | top | bot | atom _ => simp [subformulas, size]
  | neg ψ ih | next ψ ih | escape _ _ _ ψ ih =>
    simp only [subformulas, size]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | tUntil ψ₁ ψ₂ ih₁ ih₂ | reach _ _ _ ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [subformulas, size]
    have h1 := Finset.card_insert_le (SpLTLFormula.and ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas)
    have h2 := Finset.card_union_le ψ₁.subformulas ψ₂.subformulas
    first
    | exact (Finset.card_insert_le _ (ψ₁.subformulas ∪ ψ₂.subformulas)).trans (by omega)

/-- Quantitative algebraic semantics `ρ_l(σ, φ, t)` of an SpLTL formula over any
`DeMorganAlgebra K` (`main.tex:907-911`). -/
def eval {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]
    (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W) :
    SpLTLFormula A F D → L → ℕ → K
  | .top, _, _ => ⊤
  | .bot, _, _ => ⊥
  | .atom μ, l, t =>
    if h : t < σ.length then ν σ[t] l μ else ⊥
  | .neg φ, l, t => DeMorganAlgebra.dmNeg (φ.eval distFn ν σ l t)
  | .and φ₁ φ₂, l, t => φ₁.eval distFn ν σ l t ⊓ φ₂.eval distFn ν σ l t
  | .or φ₁ φ₂, l, t => φ₁.eval distFn ν σ l t ⊔ φ₂.eval distFn ν σ l t
  | .next φ, l, t =>
    if t + 1 < σ.length then φ.eval distFn ν σ l (t + 1) else ⊥
  | .tUntil φ₁ φ₂, l, t =>
    (Finset.Ico t σ.length).sup fun t' ↦
      φ₂.eval distFn ν σ l t' ⊓
        (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t''
  | .reach d₁ d₂ f φ₁ φ₂, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
          if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
              τ.prefixDistance (distFn f) i.val ≤ d₂ then
            φ₂.eval distFn ν σ τ.nodes[i] t ⊓
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                φ₁.eval distFn ν σ τ.nodes[j] t
          else ⊥
    else ⊥
  | .escape d₁ d₂ f φ, l, t =>
    if h : t < σ.length then
      (routesFrom σ[t] l).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
          if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
              σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
              φ.eval distFn ν σ τ.nodes[i] t
          else ⊥
    else ⊥

/-- Boolean satisfaction relation `σ ⊨ (φ, l)` for SpLTL (`main.tex:910-911`). -/
def Satisfies {L W : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool) (l : L) (σ : Trace L W)
    (φ : SpLTLFormula A F D) : Prop :=
  φ.eval distFn ν σ l 0 = true

/-- Characterization of `SpLTLFormula.Satisfies`. -/
theorem satisfies_iff {L W : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    (distFn : F → W → D) (ν : Labeling L W A Bool) (l : L) (σ : Trace L W)
    (φ : SpLTLFormula A F D) :
    φ.Satisfies distFn ν l σ ↔ φ.eval distFn ν σ l 0 = true :=
  Iff.rfl

section EvalEqns

variable {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D] [DeMorganAlgebra K]

/-- Semantics of `SpLTLFormula.top`. -/
@[simp] theorem eval_top (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (l : L) (t : ℕ) : (SpLTLFormula.top : SpLTLFormula A F D).eval distFn ν σ l t = ⊤ := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.bot`. -/
@[simp] theorem eval_bot (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (l : L) (t : ℕ) : (SpLTLFormula.bot : SpLTLFormula A F D).eval distFn ν σ l t = ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.atom`. -/
@[simp] theorem eval_atom (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (μ : A) (l : L) (t : ℕ) :
    (SpLTLFormula.atom μ : SpLTLFormula A F D).eval distFn ν σ l t =
      if h : t < σ.length then ν σ[t] l μ else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.neg`. -/
@[simp] theorem eval_neg (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.neg φ).eval distFn ν σ l t =
      DeMorganAlgebra.dmNeg (φ.eval distFn ν σ l t) := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.and`. -/
@[simp] theorem eval_and (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ₁ φ₂ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.and φ₁ φ₂).eval distFn ν σ l t =
      φ₁.eval distFn ν σ l t ⊓ φ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.or`. -/
@[simp] theorem eval_or (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ₁ φ₂ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.or φ₁ φ₂).eval distFn ν σ l t =
      φ₁.eval distFn ν σ l t ⊔ φ₂.eval distFn ν σ l t := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.next`. -/
@[simp] theorem eval_next (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.next φ).eval distFn ν σ l t =
      if t + 1 < σ.length then φ.eval distFn ν σ l (t + 1) else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.tUntil`. -/
@[simp] theorem eval_tUntil (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (φ₁ φ₂ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.tUntil φ₁ φ₂).eval distFn ν σ l t =
      (Finset.Ico t σ.length).sup fun t' ↦
        φ₂.eval distFn ν σ l t' ⊓
          (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t'' := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.reach`. -/
@[simp] theorem eval_reach (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (φ₁ φ₂ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.reach d₁ d₂ f φ₁ φ₂).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              φ₂.eval distFn ν σ τ.nodes[i] t ⊓
                (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                  φ₁.eval distFn ν σ τ.nodes[j] t
            else ⊥
      else ⊥ := by
  conv_lhs => unfold eval

/-- Semantics of `SpLTLFormula.escape`. -/
@[simp] theorem eval_escape (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (d₁ d₂ : D) (f : F) (φ : SpLTLFormula A F D) (l : L) (t : ℕ) :
    (SpLTLFormula.escape d₁ d₂ f φ).eval distFn ν σ l t =
      if h : t < σ.length then
        (routesFrom σ[t] l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
            if d₁ ≤ σ[t].shortestDistance (distFn f) l τ.nodes[j] ∧
                σ[t].shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
              (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
                φ.eval distFn ν σ τ.nodes[i] t
            else ⊥
      else ⊥ := by
  conv_lhs => unfold eval

end EvalEqns

/-- Shifting a trace by `k` steps shifts `SpLTLFormula.eval` at time `t + k` to time `t` on
`σ.drop k`. -/
theorem eval_drop {L W K : Type*} [Fintype L] [DecidableEq L] [DistanceDomain D]
    [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K) (σ : Trace L W)
    (k : ℕ) (φ : SpLTLFormula A F D) :
    ∀ (l : L) (t : ℕ), φ.eval distFn ν (σ.drop k) l t = φ.eval distFn ν σ l (t + k) := by
  induction φ with
  | top | bot => intro _ _; rfl
  | atom μ =>
    intro l t
    simp only [eval, List.length_drop]
    by_cases h : t < σ.length - k
    · have htk : t + k < σ.length := by omega
      simp only [h, htk, ↓reduceDIte, List.getElem_drop]
      congr 2
      simp only [Nat.add_comm]
    · have htk : ¬ t + k < σ.length := by omega
      simp [h, htk]
  | neg φ ih =>
    intro l t; simp [eval, ih]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    intro l t; simp [eval, ih₁, ih₂]
  | next φ ih =>
    intro l t
    simp only [eval, List.length_drop]
    by_cases h : t + 1 < σ.length - k
    · have htk : t + k + 1 < σ.length := by omega
      simp only [h, htk, ↓reduceIte, ih]
      congr 1; omega
    · have htk : ¬ t + k + 1 < σ.length := by omega
      simp [h, htk]
  | tUntil φ₁ φ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval, List.length_drop]
    apply le_antisymm
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' + k ∈ Finset.Ico (t + k) σ.length :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hmem)
      rw [ih₂]
      gcongr
      refine Finset.le_inf fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      have hm : t'' - k ∈ Finset.Ico t t' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine (Finset.inf_le hm).trans ?_
      rw [ih₁]
      have heq : t'' - k + k = t'' := by omega
      rw [heq]
    · refine Finset.sup_le fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hmem : t' - k ∈ Finset.Ico t (σ.length - k) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.le_sup hmem)
      rw [ih₂]
      have htk : t' - k + k = t' := by omega
      rw [htk]
      gcongr
      refine Finset.le_inf fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      have hm : t'' + k ∈ Finset.Ico (t + k) t' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine (Finset.inf_le hm).trans ?_
      rw [ih₁]
  | reach d₁ d₂ f φ₁ φ₂ ih₁ ih₂ =>
    intro l t
    simp only [eval, List.length_drop]
    by_cases h : t < σ.length - k
    · have htk : t + k < σ.length := by omega
      simp only [h, htk, ↓reduceDIte]
      have hget : (σ.drop k)[t]'(by simp; omega) = σ[t + k]'htk := by
        simp [List.getElem_drop, Nat.add_comm]
      have hfun : ∀ (S : SpatialModel L W),
          (routesFrom S l).sup (fun τ ↦
            (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
              if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                  τ.prefixDistance (distFn f) i.val ≤ d₂ then
                φ₂.eval distFn ν (σ.drop k) τ.nodes[i] t ⊓
                  (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                    φ₁.eval distFn ν (σ.drop k) τ.nodes[j] t
              else ⊥) =
          (routesFrom S l).sup (fun τ ↦
            (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
              if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                  τ.prefixDistance (distFn f) i.val ≤ d₂ then
                φ₂.eval distFn ν σ τ.nodes[i] (t + k) ⊓
                  (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                    φ₁.eval distFn ν σ τ.nodes[j] (t + k)
              else ⊥) := by
        intro S
        simp only [ih₁, ih₂]
      rw [hfun]
      exact congrArg (fun S : SpatialModel L W ↦
        (routesFrom S l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
            if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
                τ.prefixDistance (distFn f) i.val ≤ d₂ then
              φ₂.eval distFn ν σ τ.nodes[i] (t + k) ⊓
                (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                  φ₁.eval distFn ν σ τ.nodes[j] (t + k)
            else ⊥) hget
    · have htk : ¬ t + k < σ.length := by omega
      simp [h, htk]
  | escape d₁ d₂ f φ ih =>
    intro l t
    simp only [eval, List.length_drop]
    by_cases h : t < σ.length - k
    · have htk : t + k < σ.length := by omega
      simp only [h, htk, ↓reduceDIte]
      have hget : (σ.drop k)[t]'(by simp; omega) = σ[t + k]'htk := by
        simp [List.getElem_drop, Nat.add_comm]
      have hfun : ∀ (S : SpatialModel L W),
          (routesFrom S l).sup (fun τ ↦
            (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
              if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
                  S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
                (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
                  φ.eval distFn ν (σ.drop k) τ.nodes[i] t
              else ⊥) =
          (routesFrom S l).sup (fun τ ↦
            (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
              if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
                  S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
                (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
                  φ.eval distFn ν σ τ.nodes[i] (t + k)
              else ⊥) := by
        intro S
        simp only [ih]
      rw [hfun]
      exact congrArg (fun S : SpatialModel L W ↦
        (routesFrom S l).sup fun τ ↦
          (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
            if d₁ ≤ S.shortestDistance (distFn f) l τ.nodes[j] ∧
                S.shortestDistance (distFn f) l τ.nodes[j] ≤ d₂ then
              (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
                φ.eval distFn ν σ τ.nodes[i] (t + k)
            else ⊥) hget
    · have htk : ¬ t + k < σ.length := by omega
      simp [h, htk]

end SpLTLFormula

/-! ### STREL-to-SpLTL Translation (Lemma `lemma:strel-spltl`) -/

/-- Recursive expansion of bounded temporal until `φ₁ U_{[t₁, t₂]} φ₂` (when `t₁ ≤ t₂`) into
untimed SpLTL using `next` (`○`), `and`, and `or`. -/
def expandUntilBounded {A F D : Type*} :
    ℕ → ℕ → SpLTLFormula A F D → SpLTLFormula A F D → SpLTLFormula A F D
  | 0, 0, _, φ₂ => φ₂
  | 0, k + 1, φ₁, φ₂ => .or φ₂ (.and φ₁ (.next (expandUntilBounded 0 k φ₁ φ₂)))
  | _ + 1, 0, _, _ => .bot
  | a + 1, b + 1, φ₁, φ₂ => .and φ₁ (.next (expandUntilBounded a b φ₁ φ₂))

/-- Recursive expansion of unbounded delayed until `φ₁ U_{[t₁, ∞)} φ₂` into untimed SpLTL. -/
def expandUntilInf {A F D : Type*} :
    ℕ → SpLTLFormula A F D → SpLTLFormula A F D → SpLTLFormula A F D
  | 0, φ₁, φ₂ => .tUntil φ₁ φ₂
  | a + 1, φ₁, φ₂ => .and φ₁ (.next (expandUntilInf a φ₁ φ₂))

/-- Translates any discrete-time STREL formula into an equivalent untimed SpLTL formula
(Lemma `lemma:strel-spltl`, `main.tex:913-944`). -/
def STRELFormula.toSpLTL {A F D : Type*} : STRELFormula A F D → SpLTLFormula A F D
  | .top => .top
  | .bot => .bot
  | .atom μ => .atom μ
  | .neg φ => .neg φ.toSpLTL
  | .and φ₁ φ₂ => .and φ₁.toSpLTL φ₂.toSpLTL
  | .or φ₁ φ₂ => .or φ₁.toSpLTL φ₂.toSpLTL
  | .next φ => .next φ.toSpLTL
  | .tUntil t₁ t₂ φ₁ φ₂ =>
    if t₁ ≤ t₂ then expandUntilBounded t₁ t₂ φ₁.toSpLTL φ₂.toSpLTL else .bot
  | .tUntilInf t₁ φ₁ φ₂ => expandUntilInf t₁ φ₁.toSpLTL φ₂.toSpLTL
  | .reach d₁ d₂ f φ₁ φ₂ => .reach d₁ d₂ f φ₁.toSpLTL φ₂.toSpLTL
  | .escape d₁ d₂ f φ => .escape d₁ d₂ f φ.toSpLTL

/-- Exact algebraic equivalence of `expandUntilBounded` for all `t₁ ≤ t₂` and all `t < σ.length`. -/
theorem eval_expandUntilBounded {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (σ : Trace L W) (φ₁ φ₂ : SpLTLFormula A F D) (l : L) :
    ∀ (t₁ t₂ t : ℕ), t₁ ≤ t₂ → t < σ.length →
      (expandUntilBounded t₁ t₂ φ₁ φ₂).eval distFn ν σ l t =
        ((Finset.Icc (t + t₁) (t + t₂)).filter (· < σ.length)).sup fun t' ↦
          φ₂.eval distFn ν σ l t' ⊓
            (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t''
  | 0, 0, t, _, ht => by
    have hset : (Finset.Icc (t + 0) (t + 0)).filter (· < σ.length) = {t} := by
      ext x
      simp only [Nat.add_zero, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; omega
      · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, ht⟩
    rw [hset]
    simp [expandUntilBounded]
  | 0, k + 1, t, _, ht => by
    have hsplit :
        (Finset.Icc (t + 0) (t + (k + 1))).filter (· < σ.length) =
        insert t ((Finset.Icc (t + 1 + 0) (t + 1 + k)).filter (· < σ.length)) := by
      ext x
      simp only [Nat.add_zero, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hx⟩
        by_cases hxt : x = t
        · exact Or.inl hxt
        · exact Or.inr ⟨⟨by omega, by omega⟩, hx⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
        · exact ⟨⟨le_rfl, by omega⟩, ht⟩
        · exact ⟨⟨by omega, by omega⟩, hx⟩
    rw [hsplit, Finset.sup_insert]
    simp only [Finset.Ico_self, Finset.inf_empty, inf_top_eq]
    simp only [expandUntilBounded, SpLTLFormula.eval]
    congr 1
    by_cases ht1 : t + 1 < σ.length
    · simp only [ht1, ↓reduceIte]
      rw [eval_expandUntilBounded distFn ν σ φ₁ φ₂ l 0 k (t + 1) (Nat.zero_le k) ht1,
        inf_finset_sup]
      refine Finset.sup_congr rfl fun t' ht' ↦ ?_
      simp only [Nat.add_zero, Finset.mem_filter, Finset.mem_Icc] at ht'
      have hico : Finset.Ico t t' = insert t (Finset.Ico (t + 1) t') := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.inf_insert]
      ac_rfl
    · simp only [ht1, ↓reduceIte, inf_bot_eq]
      have hemp : (Finset.Icc (t + 1 + 0) (t + 1 + k)).filter (· < σ.length) = ∅ := by
        ext x
        simp only [Nat.add_zero, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sup_empty]
  | _ + 1, 0, _, hle, _ => by omega
  | a + 1, b + 1, t, hle, _ => by
    simp only [expandUntilBounded, SpLTLFormula.eval]
    have hset :
        (Finset.Icc (t + (a + 1)) (t + (b + 1))).filter (· < σ.length) =
        (Finset.Icc (t + 1 + a) (t + 1 + b)).filter (· < σ.length) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset]
    by_cases ht1 : t + 1 < σ.length
    · simp only [ht1, ↓reduceIte]
      rw [eval_expandUntilBounded distFn ν σ φ₁ φ₂ l a b (t + 1) (Nat.le_of_succ_le_succ hle) ht1,
        inf_finset_sup]
      refine Finset.sup_congr rfl fun t' ht' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht'
      have hico : Finset.Ico t t' = insert t (Finset.Ico (t + 1) t') := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.inf_insert]
      ac_rfl
    · simp only [ht1, ↓reduceIte, inf_bot_eq]
      have hemp : (Finset.Icc (t + 1 + a) (t + 1 + b)).filter (· < σ.length) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sup_empty]

/-- Exact algebraic equivalence of `expandUntilInf` for all `t₁` and all `t < σ.length`. -/
theorem eval_expandUntilInf {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (σ : Trace L W) (φ₁ φ₂ : SpLTLFormula A F D) (l : L) :
    ∀ (t₁ t : ℕ), t < σ.length →
      (expandUntilInf t₁ φ₁ φ₂).eval distFn ν σ l t =
        (Finset.Ico (t + t₁) σ.length).sup fun t' ↦
          φ₂.eval distFn ν σ l t' ⊓
            (Finset.Ico t t').inf fun t'' ↦ φ₁.eval distFn ν σ l t''
  | 0, t, _ => by simp [expandUntilInf]
  | a + 1, t, _ => by
    simp only [expandUntilInf, SpLTLFormula.eval]
    have hset : Finset.Ico (t + (a + 1)) σ.length = Finset.Ico (t + 1 + a) σ.length := by
      congr 1; omega
    rw [hset]
    by_cases ht1 : t + 1 < σ.length
    · simp only [ht1, ↓reduceIte]
      rw [eval_expandUntilInf distFn ν σ φ₁ φ₂ l a (t + 1) ht1, inf_finset_sup]
      refine Finset.sup_congr rfl fun t' ht' ↦ ?_
      rw [Finset.mem_Ico] at ht'
      have hico : Finset.Ico t t' = insert t (Finset.Ico (t + 1) t') := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.inf_insert]
      ac_rfl
    · simp only [ht1, ↓reduceIte, inf_bot_eq]
      have hemp : Finset.Ico (t + 1 + a) σ.length = ∅ := by
        ext x
        simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sup_empty]

/-- **Lemma `lemma:strel-spltl` (Part 1 — Quantitative Semantics, `main.tex:913-920`)**:
For every discrete-time STREL formula `φ`, every De Morgan algebra `K`, every trace `σ`,
location `l`, and time index `t < σ.length`, the translated SpLTL formula `φ.toSpLTL` has the
exact same semantic value `ρ_l(σ, φ.toSpLTL, t) = ρ_l(σ, φ, t)`. -/
theorem strel_toSpLTL_eval_eq {L W A F D K : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] [DeMorganAlgebra K] (distFn : F → W → D) (ν : Labeling L W A K)
    (σ : Trace L W) (φ : STRELFormula A F D) :
    ∀ (l : L) (t : ℕ), t < σ.length →
      φ.toSpLTL.eval distFn ν σ l t = φ.eval distFn ν σ l t := by
  induction φ with
  | top | bot | atom _ => intro _ _ _; rfl
  | neg φ ih =>
    intro l t ht
    simp [STRELFormula.toSpLTL, STRELFormula.eval, ih l t ht]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp [STRELFormula.toSpLTL, STRELFormula.eval, ih₁ l t ht, ih₂ l t ht]
  | next φ ih =>
    intro l t _
    simp only [STRELFormula.toSpLTL, STRELFormula.eval, SpLTLFormula.eval]
    split_ifs with ht1
    · exact ih l (t + 1) ht1
    · rfl
  | tUntil t₁ t₂ φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp only [STRELFormula.toSpLTL, STRELFormula.eval]
    by_cases hle : t₁ ≤ t₂
    · simp only [hle, ↓reduceIte]
      rw [eval_expandUntilBounded distFn ν σ φ₁.toSpLTL φ₂.toSpLTL l t₁ t₂ t hle ht]
      refine Finset.sup_congr rfl fun t' ht' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at ht'
      rw [ih₂ l t' ht'.2]
      congr 1
      refine Finset.inf_congr rfl fun t'' ht'' ↦ ?_
      rw [Finset.mem_Ico] at ht''
      exact ih₁ l t'' (lt_trans ht''.2 ht'.2)
    · simp only [hle, ↓reduceIte]
      have hemp : (Finset.Icc (t + t₁) (t + t₂)).filter (· < σ.length) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sup_empty]
      rfl
  | tUntilInf t₁ φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp only [STRELFormula.toSpLTL, STRELFormula.eval]
    rw [eval_expandUntilInf distFn ν σ φ₁.toSpLTL φ₂.toSpLTL l t₁ t ht]
    refine Finset.sup_congr rfl fun t' ht' ↦ ?_
    rw [Finset.mem_Ico] at ht'
    rw [ih₂ l t' ht'.2]
    congr 1
    refine Finset.inf_congr rfl fun t'' ht'' ↦ ?_
    rw [Finset.mem_Ico] at ht''
    exact ih₁ l t'' (lt_trans ht''.2 ht'.2)
  | reach d₁ d₂ f φ₁ φ₂ ih₁ ih₂ =>
    intro l t ht
    simp only [STRELFormula.toSpLTL, STRELFormula.eval, SpLTLFormula.eval, ht, ↓reduceDIte]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [ih₂ τ.nodes[i] t ht]
      congr 1
      refine Finset.inf_congr rfl fun j _ ↦ ih₁ τ.nodes[j] t ht
    · rfl
  | escape d₁ d₂ f φ ih =>
    intro l t ht
    simp only [STRELFormula.toSpLTL, STRELFormula.eval, SpLTLFormula.eval, ht, ↓reduceDIte]
    refine Finset.sup_congr rfl fun τ _ ↦ Finset.sup_congr rfl fun j _ ↦ ?_
    split_ifs
    · refine Finset.inf_congr rfl fun i _ ↦ ih τ.nodes[i] t ht
    · rfl

/-- **Lemma `lemma:strel-spltl` (Part 1 — Boolean Satisfaction, `main.tex:917`)**:
For every nonempty trace `σ` and ego location `l`, `σ ⊨ (φ.toSpLTL, l) ↔ σ ⊨ (φ, l)`. -/
theorem strel_toSpLTL_satisfies_iff {L W A F D : Type*} [Fintype L] [DecidableEq L]
    [DistanceDomain D] (distFn : F → W → D) (ν : Labeling L W A Bool) (l : L)
    (σ : Trace L W) (hσ : σ ≠ []) (φ : STRELFormula A F D) :
    φ.toSpLTL.Satisfies distFn ν l σ ↔ φ.Satisfies distFn ν l σ := by
  have hpos : 0 < σ.length := List.length_pos_iff.mpr hσ
  simp only [SpLTLFormula.Satisfies, STRELFormula.Satisfies,
    strel_toSpLTL_eval_eq distFn ν σ φ l 0 hpos]

/-! ### Subformula-Closure Size Bound for `STRELFormula.toSpLTL` -/

/-- Auxiliary subformula set bound for `expandUntilBounded`: adds at most `3 * t₂` new subformulas
beyond `φ₁.subformulas` and `φ₂.subformulas`. -/
private theorem subformulas_expandUntilBounded_le {A F D : Type*}
    (φ₁ φ₂ : SpLTLFormula A F D) :
    ∀ (t₁ t₂ : ℕ), t₁ ≤ t₂ →
      ∃ extra : Finset (SpLTLFormula A F D),
        (∀ x ∈ (expandUntilBounded t₁ t₂ φ₁ φ₂).subformulas,
          x ∈ φ₁.subformulas ∨ x ∈ φ₂.subformulas ∨ x ∈ extra) ∧
        extra.card ≤ 3 * t₂
  | 0, 0, _ => by
    refine ⟨∅, ?_, by simp⟩
    intro x hx
    exact Or.inr (Or.inl hx)
  | 0, k + 1, _ => by
    classical
    rcases subformulas_expandUntilBounded_le φ₁ φ₂ 0 k (Nat.zero_le k) with ⟨extra, hsub, hcard⟩
    let e := expandUntilBounded 0 k φ₁ φ₂
    refine ⟨insert (.or φ₂ (.and φ₁ (.next e)))
      (insert (.and φ₁ (.next e)) (insert (.next e) extra)), ?_, ?_⟩
    · intro x hx
      simp only [expandUntilBounded, SpLTLFormula.subformulas, Finset.mem_insert,
        Finset.mem_union] at hx
      rcases hx with rfl | hφ₂ | rfl | hφ₁ | rfl | he
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · exact Or.inr (Or.inl hφ₂)
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Or.inl hφ₁
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · rcases hsub x he with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem h3))))
    · have h1 := Finset.card_insert_le (.or φ₂ (.and φ₁ (.next e)))
        (insert (.and φ₁ (.next e)) (insert (.next e) extra))
      have h2 := Finset.card_insert_le (.and φ₁ (.next e)) (insert (.next e) extra)
      have h3 := Finset.card_insert_le (.next e) extra
      omega
  | _ + 1, 0, hle => by omega
  | a + 1, b + 1, hle => by
    classical
    rcases subformulas_expandUntilBounded_le φ₁ φ₂ a b (Nat.le_of_succ_le_succ hle) with
      ⟨extra, hsub, hcard⟩
    let e := expandUntilBounded a b φ₁ φ₂
    refine ⟨insert (.and φ₁ (.next e)) (insert (.next e) extra), ?_, ?_⟩
    · intro x hx
      simp only [expandUntilBounded, SpLTLFormula.subformulas, Finset.mem_insert,
        Finset.mem_union] at hx
      rcases hx with rfl | hφ₁ | rfl | he
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · exact Or.inl hφ₁
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · rcases hsub x he with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3)))
    · have h1 := Finset.card_insert_le (.and φ₁ (.next e)) (insert (.next e) extra)
      have h2 := Finset.card_insert_le (.next e) extra
      omega

/-- Auxiliary subformula set bound for `expandUntilInf`: adds at most `2 * t₁ + 1` new subformulas
beyond `φ₁.subformulas` and `φ₂.subformulas`. -/
private theorem subformulas_expandUntilInf_le {A F D : Type*}
    (φ₁ φ₂ : SpLTLFormula A F D) :
    ∀ (t₁ : ℕ),
      ∃ extra : Finset (SpLTLFormula A F D),
        (∀ x ∈ (expandUntilInf t₁ φ₁ φ₂).subformulas,
          x ∈ φ₁.subformulas ∨ x ∈ φ₂.subformulas ∨ x ∈ extra) ∧
        extra.card ≤ 2 * t₁ + 1
  | 0 => by
    classical
    refine ⟨{.tUntil φ₁ φ₂}, ?_, by simp⟩
    intro x hx
    simp only [expandUntilInf, SpLTLFormula.subformulas, Finset.mem_insert,
      Finset.mem_union] at hx
    rcases hx with rfl | h1 | h2
    · exact Or.inr (Or.inr (Finset.mem_singleton_self _))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  | a + 1 => by
    classical
    rcases subformulas_expandUntilInf_le φ₁ φ₂ a with ⟨extra, hsub, hcard⟩
    let e := expandUntilInf a φ₁ φ₂
    refine ⟨insert (.and φ₁ (.next e)) (insert (.next e) extra), ?_, ?_⟩
    · intro x hx
      simp only [expandUntilInf, SpLTLFormula.subformulas, Finset.mem_insert,
        Finset.mem_union] at hx
      rcases hx with rfl | hφ₁ | rfl | he
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · exact Or.inl hφ₁
      · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · rcases hsub x he with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h3)))
    · have h1 := Finset.card_insert_le (.and φ₁ (.next e)) (insert (.next e) extra)
      have h2 := Finset.card_insert_le (.next e) extra
      omega

/-- **Lemma `lemma:strel-spltl` (Part 2 — Linear Subformula-Closure Bound, repaired)**:
For every discrete-time STREL formula `φ` (of arbitrary temporal nesting depth), the number of
distinct syntactic subformulas of `φ.toSpLTL` is bounded linearly by
`φ.size + 3 * φ.intervalUpperSum` (directly yielding `O(|L| · (|φ| + T))` AFA states). -/
theorem strel_toSpLTL_subformulas_card_le {A F D : Type*} (φ : STRELFormula A F D) :
    φ.toSpLTL.subformulas.card ≤ φ.size + 3 * φ.intervalUpperSum := by
  classical
  induction φ with
  | top | bot | atom _ =>
    simp [STRELFormula.toSpLTL, SpLTLFormula.subformulas, STRELFormula.size,
      STRELFormula.intervalUpperSum]
  | neg ψ ih | next ψ ih | escape _ _ _ ψ ih =>
    simp only [STRELFormula.toSpLTL, SpLTLFormula.subformulas, STRELFormula.size,
      STRELFormula.intervalUpperSum]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | reach _ _ _ ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [STRELFormula.toSpLTL, SpLTLFormula.subformulas, STRELFormula.size,
      STRELFormula.intervalUpperSum]
    have h2 := Finset.card_union_le ψ₁.toSpLTL.subformulas ψ₂.toSpLTL.subformulas
    exact (Finset.card_insert_le _ (ψ₁.toSpLTL.subformulas ∪ ψ₂.toSpLTL.subformulas)).trans
      (by omega)
  | tUntil t₁ t₂ ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [STRELFormula.toSpLTL, STRELFormula.size, STRELFormula.intervalUpperSum]
    split_ifs with hle
    · rcases subformulas_expandUntilBounded_le ψ₁.toSpLTL ψ₂.toSpLTL t₁ t₂ hle with
        ⟨extra, hsub, hcard⟩
      have hsub' : (expandUntilBounded t₁ t₂ ψ₁.toSpLTL ψ₂.toSpLTL).subformulas ⊆
          ψ₁.toSpLTL.subformulas ∪ ψ₂.toSpLTL.subformulas ∪ extra := by
        intro x hx
        rcases hsub x hx with h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ h3
      have hle1 := Finset.card_le_card hsub'
      have hle2 := Finset.card_union_le (ψ₁.toSpLTL.subformulas ∪ ψ₂.toSpLTL.subformulas) extra
      have hle3 := Finset.card_union_le ψ₁.toSpLTL.subformulas ψ₂.toSpLTL.subformulas
      omega
    · simp only [SpLTLFormula.subformulas, Finset.card_singleton]
      have h1 := ψ₁.size_pos
      omega
  | tUntilInf t₁ ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [STRELFormula.toSpLTL, STRELFormula.size, STRELFormula.intervalUpperSum]
    rcases subformulas_expandUntilInf_le ψ₁.toSpLTL ψ₂.toSpLTL t₁ with ⟨extra, hsub, hcard⟩
    have hsub' : (expandUntilInf t₁ ψ₁.toSpLTL ψ₂.toSpLTL).subformulas ⊆
        ψ₁.toSpLTL.subformulas ∪ ψ₂.toSpLTL.subformulas ∪ extra := by
      intro x hx
      rcases hsub x hx with h1 | h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
      · exact Finset.mem_union_right _ h3
    have hle1 := Finset.card_le_card hsub'
    have hle2 := Finset.card_union_le (ψ₁.toSpLTL.subformulas ∪ ψ₂.toSpLTL.subformulas) extra
    have hle3 := Finset.card_union_le ψ₁.toSpLTL.subformulas ψ₂.toSpLTL.subformulas
    omega

/-! ### Counterexamples for Source Discrepancies in Lemma `lemma:strel-spltl` -/

/-- **Counterexample to the proof-step identity `φ U_{[t₁, ∞)} ψ ≡ G_{[0, t₁]} (φ U ψ)`
(`main.tex:927-928`)**:
At `t₁ = 1` on a 2-step Boolean trace where `φ` is `false` and `ψ` is `true` at both steps,
`G_{[0, 1]} (φ U_{[0, ∞)} ψ)` holds (`true`) whereas `φ U_{[1, ∞)} ψ` fails (`false`),
because `φ U_{[1, ∞)} ψ` requires `φ` to hold at `t = 0`. -/
theorem untilInf_eq_globally_until_counterexample :
    ∃ (ν : Labeling Unit Unit Bool Bool) (σ : Trace Unit Unit),
      σ.length = 2 ∧
      let φ : STRELFormula Bool Unit ENat := .atom false
      let ψ : STRELFormula Bool Unit ENat := .atom true
      (STRELFormula.tUntilInf 1 φ ψ).Satisfies (fun _ _ ↦ (1 : ENat)) ν () σ = False ∧
      (STRELFormula.globally 0 1 (.tUntilInf 0 φ ψ)).Satisfies
        (fun _ _ ↦ (1 : ENat)) ν () σ = True := by
  let S₀ : SpatialModel Unit Unit := ⟨fun _ _ ↦ none⟩
  let ν : Labeling Unit Unit Bool Bool := fun _ _ μ ↦ μ
  refine ⟨ν, [S₀, S₀], rfl, ?_, ?_⟩
  · simp only [STRELFormula.Satisfies, STRELFormula.eval, List.length_cons, List.length_nil,
      eq_iff_iff, iff_false]
    have hIco : Finset.Ico (0 + 1) 2 = {1} := by decide
    simp [hIco, ν]
  · simp only [STRELFormula.Satisfies, STRELFormula.globally, STRELFormula.eventually,
      STRELFormula.eval, List.length_cons, List.length_nil, eq_iff_iff, iff_true]
    have hIcc : (Finset.Icc (0 + 0) (0 + 1)).filter (· < 2) = {0, 1} := by decide
    have hIco0 : Finset.Ico (0 + 0) 2 = {0, 1} := by decide
    have hIco1 : Finset.Ico (1 + 0) 2 = {1} := by decide
    simp [hIcc, hIco0, hIco1, ν]

/-- Single-location spatial model where the edge self-loop encodes a single Boolean bit. -/
private def bitModel (b : Bool) : SpatialModel Unit Bool :=
  ⟨fun _ _ ↦ some b⟩

/-- Trace `⊥^a ⊤` of length `a + 1` where the sole atomic proposition is `false` for the first `a`
steps and `true` at the final step `a`. -/
private def delayTrace (a : ℕ) : Trace Unit Bool :=
  List.replicate a (bitModel false) ++ [bitModel true]

/-- Labeling reading the stored Boolean bit from `bitModel`. -/
private def bitLabeling : Labeling Unit Bool Unit Bool :=
  fun S _ _ ↦ (S.edge () ()).getD false

private theorem delayTrace_length (a : ℕ) : (delayTrace a).length = a + 1 := by
  simp [delayTrace]

private theorem delayTrace_drop (a k : ℕ) (hk : k ≤ a) :
    (delayTrace a).drop k = delayTrace (a - k) := by
  simp only [delayTrace, List.drop_append, List.length_replicate, List.drop_replicate]
  have h0 : k - a = 0 := by omega
  simp [h0]

private theorem delayTrace_getElem_lt (a i : ℕ) (hi : i < a) :
    (delayTrace a)[i]'(by simp [delayTrace]; omega) = bitModel false := by
  simp only [delayTrace, List.getElem_append_left (by simp [hi] : i < (List.replicate a _).length),
    List.getElem_replicate]

private theorem delayTrace_getElem_last (a : ℕ) :
    (delayTrace a)[a]'(by simp [delayTrace]) = bitModel true := by
  simp [delayTrace]

/-- Stutter invariance on `delayTrace`: any SpLTL formula `φ` of `next`-depth `≤ d` assigns the
same Boolean value to `delayTrace a` and `delayTrace b` whenever `a, b ≥ d + 1`. -/
private theorem spltl_stutter_invariant (distFn : Unit → Bool → ENat)
    (φ : SpLTLFormula Unit Unit ENat) :
    ∀ (a b : ℕ), φ.nextDepth + 1 ≤ a → φ.nextDepth + 1 ≤ b →
      φ.eval distFn bitLabeling (delayTrace a) () 0 =
        φ.eval distFn bitLabeling (delayTrace b) () 0 := by
  induction φ with
  | top | bot => intro _ _ _ _; rfl
  | atom _ =>
    intro a b ha hb
    have ha0 : 0 < a := by simp [SpLTLFormula.nextDepth] at ha; omega
    have hb0 : 0 < b := by simp [SpLTLFormula.nextDepth] at hb; omega
    simp only [SpLTLFormula.eval, delayTrace_length, Nat.zero_lt_succ, ↓reduceDIte]
    rw [delayTrace_getElem_lt a 0 ha0, delayTrace_getElem_lt b 0 hb0]
  | neg φ ih =>
    intro a b ha hb
    simp only [SpLTLFormula.eval, ih a b ha hb]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    intro a b ha hb
    have h1a : φ₁.nextDepth + 1 ≤ a := by
      simp only [SpLTLFormula.nextDepth] at ha; omega
    have h1b : φ₁.nextDepth + 1 ≤ b := by
      simp only [SpLTLFormula.nextDepth] at hb; omega
    have h2a : φ₂.nextDepth + 1 ≤ a := by
      simp only [SpLTLFormula.nextDepth] at ha; omega
    have h2b : φ₂.nextDepth + 1 ≤ b := by
      simp only [SpLTLFormula.nextDepth] at hb; omega
    simp only [SpLTLFormula.eval, ih₁ a b h1a h1b, ih₂ a b h2a h2b]
  | next φ ih =>
    intro a b ha hb
    simp only [SpLTLFormula.nextDepth] at ha hb
    have ha1 : 1 < (delayTrace a).length := by rw [delayTrace_length]; omega
    have hb1 : 1 < (delayTrace b).length := by rw [delayTrace_length]; omega
    simp only [SpLTLFormula.eval, ha1, hb1, ↓reduceIte]
    have hda : φ.eval distFn bitLabeling (delayTrace a) () (0 + 1) =
        φ.eval distFn bitLabeling (delayTrace (a - 1)) () 0 := by
      rw [← delayTrace_drop a 1 (by omega), SpLTLFormula.eval_drop]
    have hdb : φ.eval distFn bitLabeling (delayTrace b) () (0 + 1) =
        φ.eval distFn bitLabeling (delayTrace (b - 1)) () 0 := by
      rw [← delayTrace_drop b 1 (by omega), SpLTLFormula.eval_drop]
    rw [hda, hdb]
    exact ih (a - 1) (b - 1) (by omega) (by omega)
  | reach d₁ d₂ f φ₁ φ₂ ih₁ ih₂ =>
    intro a b ha hb
    have h1a : φ₁.nextDepth + 1 ≤ a := by simp only [SpLTLFormula.nextDepth] at ha; omega
    have h1b : φ₁.nextDepth + 1 ≤ b := by simp only [SpLTLFormula.nextDepth] at hb; omega
    have h2a : φ₂.nextDepth + 1 ≤ a := by simp only [SpLTLFormula.nextDepth] at ha; omega
    have h2b : φ₂.nextDepth + 1 ≤ b := by simp only [SpLTLFormula.nextDepth] at hb; omega
    simp only [SpLTLFormula.eval, delayTrace_length, Nat.zero_lt_succ, ↓reduceDIte]
    have heqS : (delayTrace a)[0]'(by rw [delayTrace_length]; omega) =
        (delayTrace b)[0]'(by rw [delayTrace_length]; omega) :=
      (delayTrace_getElem_lt a 0 (by omega)).trans (delayTrace_getElem_lt b 0 (by omega)).symm
    have hval1 : ∀ l : Unit, φ₁.eval distFn bitLabeling (delayTrace a) l 0 =
        φ₁.eval distFn bitLabeling (delayTrace b) l 0 := fun _ ↦ ih₁ a b h1a h1b
    have hval2 : ∀ l : Unit, φ₂.eval distFn bitLabeling (delayTrace a) l 0 =
        φ₂.eval distFn bitLabeling (delayTrace b) l 0 := fun _ ↦ ih₂ a b h2a h2b
    simp_rw [hval1, hval2]
    exact congrArg (fun S : SpatialModel Unit Bool ↦
      (routesFrom S ()).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun i ↦
          if d₁ ≤ τ.prefixDistance (distFn f) i.val ∧
              τ.prefixDistance (distFn f) i.val ≤ d₂ then
            φ₂.eval distFn bitLabeling (delayTrace b) τ.nodes[i] 0 ⊓
              (Finset.univ.filter fun j : Fin τ.nodes.length ↦ j.val < i.val).inf fun j ↦
                φ₁.eval distFn bitLabeling (delayTrace b) τ.nodes[j] 0
          else ⊥) heqS
  | escape d₁ d₂ f φ ih =>
    intro a b ha hb
    have ha0 : 0 < a := by simp only [SpLTLFormula.nextDepth] at ha; omega
    have hb0 : 0 < b := by simp only [SpLTLFormula.nextDepth] at hb; omega
    simp only [SpLTLFormula.eval, delayTrace_length, Nat.zero_lt_succ, ↓reduceDIte]
    have heqS : (delayTrace a)[0]'(by rw [delayTrace_length]; omega) =
        (delayTrace b)[0]'(by rw [delayTrace_length]; omega) :=
      (delayTrace_getElem_lt a 0 ha0).trans (delayTrace_getElem_lt b 0 hb0).symm
    have hval : ∀ l : Unit, φ.eval distFn bitLabeling (delayTrace a) l 0 =
        φ.eval distFn bitLabeling (delayTrace b) l 0 := fun _ ↦ ih a b ha hb
    simp_rw [hval]
    exact congrArg (fun S : SpatialModel Unit Bool ↦
      (routesFrom S ()).sup fun τ ↦
        (Finset.univ : Finset (Fin τ.nodes.length)).sup fun j ↦
          if d₁ ≤ S.shortestDistance (distFn f) () τ.nodes[j] ∧
              S.shortestDistance (distFn f) () τ.nodes[j] ≤ d₂ then
            (Finset.univ.filter fun i : Fin τ.nodes.length ↦ i.val ≤ j.val).inf fun i ↦
              φ.eval distFn bitLabeling (delayTrace b) τ.nodes[i] 0
          else ⊥) heqS
  | tUntil φ₁ φ₂ ih₁ ih₂ =>
    intro a b ha hb
    set d := max φ₁.nextDepth φ₂.nextDepth
    have hda : d + 1 ≤ a := ha
    have hdb : d + 1 ≤ b := hb
    have h1_const : ∀ n t, t + (d + 1) ≤ n →
        φ₁.eval distFn bitLabeling (delayTrace n) () t =
          φ₁.eval distFn bitLabeling (delayTrace (d + 1)) () 0 := by
      intro n t hnt
      have hdrop : φ₁.eval distFn bitLabeling (delayTrace n) () (0 + t) =
          φ₁.eval distFn bitLabeling (delayTrace (n - t)) () 0 := by
        rw [← delayTrace_drop n t (by omega), SpLTLFormula.eval_drop]
      simpa using hdrop.trans (ih₁ (n - t) (d + 1) (by omega) (by omega))
    have h2_const : ∀ n t, t + (d + 1) ≤ n →
        φ₂.eval distFn bitLabeling (delayTrace n) () t =
          φ₂.eval distFn bitLabeling (delayTrace (d + 1)) () 0 := by
      intro n t hnt
      have hdrop : φ₂.eval distFn bitLabeling (delayTrace n) () (0 + t) =
          φ₂.eval distFn bitLabeling (delayTrace (n - t)) () 0 := by
        rw [← delayTrace_drop n t (by omega), SpLTLFormula.eval_drop]
      simpa using hdrop.trans (ih₂ (n - t) (d + 1) (by omega) (by omega))
    have hstep : ∀ n, d + 1 ≤ n →
        (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace (n + 1)) () 0 =
          (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace n) () 0 := by
      intro n hn
      have hunroll : ∀ m,
          (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace (m + 1)) () 0 =
            φ₂.eval distFn bitLabeling (delayTrace (m + 1)) () 0 ⊔
              (φ₁.eval distFn bitLabeling (delayTrace (m + 1)) () 0 ⊓
                (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace m) () 0) := by
        intro m
        simp only [SpLTLFormula.eval, delayTrace_length]
        have hIco : Finset.Ico 0 (m + 1 + 1) = insert 0 (Finset.Ico 1 (m + 1 + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sup_insert]
        simp only [Finset.Ico_self, Finset.inf_empty, inf_top_eq]
        congr 1
        rw [inf_finset_sup]
        apply le_antisymm
        · refine Finset.sup_le fun t' ht' ↦ ?_
          rw [Finset.mem_Ico] at ht'
          have hmem : t' - 1 ∈ Finset.Ico 0 (m + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          refine le_trans ?_ (Finset.le_sup hmem)
          have h2 : φ₂.eval distFn bitLabeling (delayTrace (m + 1)) () t' =
              φ₂.eval distFn bitLabeling (delayTrace m) () (t' - 1) := by
            have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₂ () (t' - 1)
            rw [delayTrace_drop (m + 1) 1 (by omega)] at this
            simpa [show t' - 1 + 1 = t' by omega] using this.symm
          have hico0 : Finset.Ico 0 t' = insert 0 (Finset.Ico 1 t') := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h2, hico0, Finset.inf_insert]
          have hinf : (Finset.Ico 1 t').inf (fun t'' ↦
              φ₁.eval distFn bitLabeling (delayTrace (m + 1)) () t'') =
            (Finset.Ico 0 (t' - 1)).inf (fun t'' ↦
              φ₁.eval distFn bitLabeling (delayTrace m) () t'') := by
            apply le_antisymm
            · refine Finset.le_inf fun t'' ht'' ↦ ?_
              rw [Finset.mem_Ico] at ht''
              refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
                t'' + 1 ∈ Finset.Ico 1 t')).trans ?_
              have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₁ () t''
              rw [delayTrace_drop (m + 1) 1 (by omega)] at this
              exact this.symm.le
            · refine Finset.le_inf fun t'' ht'' ↦ ?_
              rw [Finset.mem_Ico] at ht''
              refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
                t'' - 1 ∈ Finset.Ico 0 (t' - 1))).trans ?_
              have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₁ ()
                (t'' - 1)
              rw [delayTrace_drop (m + 1) 1 (by omega)] at this
              simpa [show t'' - 1 + 1 = t'' by omega] using this.le
          rw [hinf]
          exact le_of_eq (by ac_rfl)
        · refine Finset.sup_le fun t' ht' ↦ ?_
          rw [Finset.mem_Ico] at ht'
          have hmem : t' + 1 ∈ Finset.Ico 1 (m + 1 + 1) :=
            Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          refine le_trans ?_ (Finset.le_sup hmem)
          have h2 : φ₂.eval distFn bitLabeling (delayTrace (m + 1)) () (t' + 1) =
              φ₂.eval distFn bitLabeling (delayTrace m) () t' := by
            have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₂ () t'
            rw [delayTrace_drop (m + 1) 1 (by omega)] at this
            exact this.symm
          have hico0 : Finset.Ico 0 (t' + 1) = insert 0 (Finset.Ico 1 (t' + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [h2, hico0, Finset.inf_insert]
          have hinf : (Finset.Ico 1 (t' + 1)).inf (fun t'' ↦
              φ₁.eval distFn bitLabeling (delayTrace (m + 1)) () t'') =
            (Finset.Ico 0 t').inf (fun t'' ↦
              φ₁.eval distFn bitLabeling (delayTrace m) () t'') := by
            apply le_antisymm
            · refine Finset.le_inf fun t'' ht'' ↦ ?_
              rw [Finset.mem_Ico] at ht''
              refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
                t'' + 1 ∈ Finset.Ico 1 (t' + 1))).trans ?_
              have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₁ () t''
              rw [delayTrace_drop (m + 1) 1 (by omega)] at this
              exact this.symm.le
            · refine Finset.le_inf fun t'' ht'' ↦ ?_
              rw [Finset.mem_Ico] at ht''
              refine (Finset.inf_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩ :
                t'' - 1 ∈ Finset.Ico 0 t')).trans ?_
              have := SpLTLFormula.eval_drop distFn bitLabeling (delayTrace (m + 1)) 1 φ₁ ()
                (t'' - 1)
              rw [delayTrace_drop (m + 1) 1 (by omega)] at this
              simpa [show t'' - 1 + 1 = t'' by omega] using this.le
          rw [hinf]
          exact le_of_eq (by ac_rfl)
      have h1a := h1_const (n + 1) 0 (by omega)
      have h1b := h1_const n 0 (by omega)
      have h2a := h2_const (n + 1) 0 (by omega)
      have h2b := h2_const n 0 (by omega)
      have hun_n : (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace n) () 0 =
          φ₂.eval distFn bitLabeling (delayTrace n) () 0 ⊔
            (φ₁.eval distFn bitLabeling (delayTrace n) () 0 ⊓
              (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace (n - 1)) () 0) := by
        cases n with
        | zero => omega
        | succ k => simpa using hunroll k
      rw [hunroll n, h1a, h2a]
      rw [hun_n, h1b, h2b]
      cases φ₂.eval distFn bitLabeling (delayTrace (d + 1)) () 0 <;>
        cases φ₁.eval distFn bitLabeling (delayTrace (d + 1)) () 0 <;>
        simp
    have hred : ∀ n, d + 1 ≤ n →
        (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace n) () 0 =
          (SpLTLFormula.tUntil φ₁ φ₂).eval distFn bitLabeling (delayTrace (d + 1)) () 0 := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ihk =>
        by_cases hk : d + 1 ≤ k
        · exact (hstep k hk).trans (ihk hk)
        · have heq : k + 1 = d + 1 := by omega
          rw [heq]
    exact (hred a hda).trans (hred b hdb).symm

/-- **Counterexample to an interval-width-only `O(∑ (t₂ - t₁))` size bound in Lemma
`lemma:strel-spltl` (`main.tex:918-919, 942-943`)**:
For every `m ≥ 1`, the STREL formula `φ_m = ⊤ U_{[m, m+1]} μ` has interval width `t₂ - t₁ = 1`,
yet every semantically equivalent SpLTL formula `φ'` must have `nextDepth ≥ m - 1` and syntactic
size `|φ'| ≥ m`. -/
theorem strel_toSpLTL_width_bound_counterexample (m : ℕ) (hm : 1 ≤ m) :
    let φ : STRELFormula Unit Unit ENat := .tUntil m (m + 1) .top (.atom ())
    φ.intervalWidthSum = 1 ∧
    ∀ (φ' : SpLTLFormula Unit Unit ENat),
      (∀ (ν : Labeling Unit Bool Unit Bool) (σ : Trace Unit Bool),
        σ ≠ [] →
        (φ'.Satisfies (fun _ _ ↦ (1 : ENat)) ν () σ ↔
          φ.Satisfies (fun _ _ ↦ (1 : ENat)) ν () σ)) →
      m - 1 ≤ φ'.nextDepth ∧ m ≤ φ'.size := by
  let φ : STRELFormula Unit Unit ENat := .tUntil m (m + 1) .top (.atom ())
  refine ⟨by simp [STRELFormula.intervalWidthSum], ?_⟩
  intro φ' hequiv
  have h1 : φ.Satisfies (fun _ _ ↦ (1 : ENat)) bitLabeling () (delayTrace m) := by
    simp only [φ, STRELFormula.Satisfies, STRELFormula.eval]
    change _ = (⊤ : Bool)
    rw [eq_top_iff]
    have hmem : m ∈ (Finset.Icc (0 + m) (0 + (m + 1))).filter (· < (delayTrace m).length) := by
      simp [Finset.mem_Icc, delayTrace_length]
    refine le_trans ?_ (Finset.le_sup hmem)
    have hlt : m < (delayTrace m).length := by rw [delayTrace_length]; omega
    simp only [hlt, ↓reduceDIte, delayTrace_getElem_last m]
    have hinf : ((Finset.Ico 0 m).inf fun _ ↦ (⊤ : Bool)) = ⊤ :=
      eq_top_iff.mpr (Finset.le_inf fun _ _ ↦ le_rfl)
    rw [hinf]
    rfl
  have h2 : ¬ φ.Satisfies (fun _ _ ↦ (1 : ENat)) bitLabeling () (delayTrace (m - 1)) := by
    simp only [φ, STRELFormula.Satisfies, STRELFormula.eval, delayTrace_length]
    have hemp : (Finset.Icc (0 + m) (0 + (m + 1))).filter (· < m - 1 + 1) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp]
    simp
  have hne1 : delayTrace m ≠ [] := by simp [delayTrace]
  have hne2 : delayTrace (m - 1) ≠ [] := by simp [delayTrace]
  have hφ1 : φ'.eval (fun _ _ ↦ (1 : ENat)) bitLabeling (delayTrace m) () 0 = true :=
    (hequiv bitLabeling (delayTrace m) hne1).mpr h1
  have hφ2 : φ'.eval (fun _ _ ↦ (1 : ENat)) bitLabeling (delayTrace (m - 1)) () 0 ≠ true := by
    intro h
    exact h2 ((hequiv bitLabeling (delayTrace (m - 1)) hne2).mp h)
  have hdepth : m - 1 ≤ φ'.nextDepth := by
    by_contra hlt
    push Not at hlt
    have heq := spltl_stutter_invariant (fun _ _ ↦ (1 : ENat)) φ' m (m - 1) (by omega) (by omega)
    rw [hφ1] at heq
    exact hφ2 heq.symm
  have hsize : m ≤ φ'.size := by
    have hlt := φ'.nextDepth_lt_size
    omega
  exact ⟨hdepth, hsize⟩

end Papers.arxiv_2503_21906

end
