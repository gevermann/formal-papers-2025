module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09455.Network

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marabou Encodings of Abstract Network Verification Queries

This module formalizes the two sound and complete Marabou encodings of abstract network
verification queries `⟨f̂, P, Q⟩` from Section 5.1 (`sec:apply_marabou_on_abstraction`,
`main.tex:504–543`) of Yizhak Yisrael Elboher, Omri Isac, Guy Katz, Tobias Ladner, and Haoze Wu,
*Abstraction-Based Proof Production in Formal Verification of Neural Networks* (`arXiv:2506.09455`):

1. **Linear inequality encoding** (`IneqTrace`, `IneqUnsat`): replaces each layer's affine equation
   with the pair of linear inequalities
   `(Ŵ_k h_{k-1})_i + b̂_{ki}^l ≤ z_{ki} ≤ (Ŵ_k h_{k-1})_i + b̂_{ki}^u` and `h_{ki} = φ_k(z_{ki})`.
2. **Auxiliary input / skip-connection encoding** (`SkipInput`, `skipNetworkEval`,
   `extendedInputSet`, `extendedInputBox`): introduces a fresh input variable `p_{ki}` per neuron
   connected via a weight-1 skip connection into layer `k`, extending `P` to a deterministic
   verification query on `ℝ^{n₀ + ∑_k n̂_k}` (and preserving hyperrectangle input sets).

## Main definitions

* `Papers.arxiv_2506_09455.IneqTrace`, `IneqSat`, `IneqUnsat`: the linear-inequality encoding.
* `Papers.arxiv_2506_09455.SkipInput`, `SkipInput.InBounds`, `evalWithSkip`: structured
  skip-connection inputs and deterministic evaluation.
* `Papers.arxiv_2506_09455.skipNetworkEval`, `extendedInputSet`, `extendedInputBox`: Euclidean
  flattening of the skip-connection encoding into `ℝ^{nIn + totalLayerNeurons}`.

## Main results

* `Papers.arxiv_2506_09455.mem_eval_iff_nonempty_ineqTrace` and `unsat_iff_ineqUnsat`: exact
  semantic equivalence between `⟨f̂, P, Q⟩` and the Marabou linear-inequality encoding.
* `Papers.arxiv_2506_09455.mem_eval_iff_exists_skipInput`, `unsat_iff_skipUnsat`, and
  `coe_extendedInputBox`: exact semantic equivalence between `⟨f̂, P, Q⟩` and the Marabou
  skip-connection encoding, with hyperrectangle preservation.
* `Papers.arxiv_2506_09455.ineqUnsat_iff_skipUnsat`: direct equivalence of both Marabou
  encodings.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix
open scoped Pointwise

/-! ### Encoding 1: Linear inequality constraints (`main.tex:516–535`) -/

/-- A satisfying assignment trace `(h₀, z₁, h₁, …, z_L, h_L)` for Marabou's linear-inequality
encoding of a hyperrectangle-bias abstract network `g` from input `x` to output `y`. -/
inductive IneqTrace : {L nIn nOut : ℕ} → BoxAbstractDNN L nIn nOut →
    (Fin nIn → ℝ) → (Fin nOut → ℝ) → Type
  | nil {n : ℕ} (x : Fin n → ℝ) : IneqTrace (BoxAbstractDNN.nil (n := n)) x x
  | cons {L n₀ n₁ n₂ : ℕ} {l : BoxAbstractLayer n₀ n₁} {rest : BoxAbstractDNN L n₁ n₂}
      {x : Fin n₀ → ℝ} {y : Fin n₂ → ℝ} (z : Fin n₁ → ℝ)
      (hlo : ∀ i : Fin n₁, (l.weight *ᵥ x) i + l.totalBiasBox.lower i ≤ z i)
      (hhi : ∀ i : Fin n₁, z i ≤ (l.weight *ᵥ x) i + l.totalBiasBox.upper i)
      (tail : IneqTrace rest (applyAct l.act z) y) :
      IneqTrace (BoxAbstractDNN.cons l rest) x y

/-- Satisfiability of the Marabou linear-inequality encoding of `⟨g, P, Q⟩`. -/
def IneqSat {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, Nonempty (IneqTrace g x y)

/-- Unsatisfiability of the Marabou linear-inequality encoding of `⟨g, P, Q⟩`. -/
def IneqUnsat {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ Q, IsEmpty (IneqTrace g x y)

/-- Helper: single-layer inequality constraint characterization of `BoxAbstractLayer.evalSet`. -/
private theorem mem_boxLayer_evalSet_iff_ineq {n₀ n₁ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (x : Fin n₀ → ℝ) (h : Fin n₁ → ℝ) :
    h ∈ l.toAbstractLayer.evalSet {x} ↔
      ∃ z : Fin n₁ → ℝ,
        (∀ i : Fin n₁, (l.weight *ᵥ x) i + l.totalBiasBox.lower i ≤ z i) ∧
        (∀ i : Fin n₁, z i ≤ (l.weight *ᵥ x) i + l.totalBiasBox.upper i) ∧
        h = applyAct l.act z := by
  rw [AbstractLayer.mem_evalSet_iff]
  constructor
  · rintro ⟨x', hx', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx']
    rw [BoxAbstractLayer.toAbstractLayer_errBound] at he
    refine ⟨l.weight *ᵥ x + l.bias + e, ?_, ?_, by simp⟩
    · intro i
      simp only [BoxAbstractLayer.totalBiasBox_lower, Pi.add_apply]
      have hlo : l.errBox.lower i ≤ e i := he.1 i
      linarith
    · intro i
      simp only [BoxAbstractLayer.totalBiasBox_upper, Pi.add_apply]
      have hhi : e i ≤ l.errBox.upper i := he.2 i
      linarith
  · rintro ⟨z, hlo, hhi, rfl⟩
    refine ⟨x, rfl, z - (l.weight *ᵥ x + l.bias), ?_, ?_⟩
    · rw [BoxAbstractLayer.toAbstractLayer_errBound]
      constructor
      · intro i
        have := hlo i
        simp only [BoxAbstractLayer.totalBiasBox_lower, Pi.add_apply] at this
        simp only [Pi.sub_apply, Pi.add_apply]
        linarith
      · intro i
        have := hhi i
        simp only [BoxAbstractLayer.totalBiasBox_upper, Pi.add_apply] at this
        simp only [Pi.sub_apply, Pi.add_apply]
        linarith
    · simp only [BoxAbstractLayer.toAbstractLayer_act, BoxAbstractLayer.toAbstractLayer_weight,
        BoxAbstractLayer.toAbstractLayer_bias]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring

/-- Exact pointwise equivalence between abstract evaluation `y ∈ g(x)` and existence of a Marabou
linear-inequality trace `IneqTrace g x y`. -/
theorem mem_eval_iff_nonempty_ineqTrace {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (x : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    y ∈ g.toAbstractDNN.eval x ↔ Nonempty (IneqTrace g x y) := by
  induction g with
  | nil =>
    simp only [BoxAbstractDNN.toAbstractDNN_nil, AbstractDNN.eval_nil, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨IneqTrace.nil y⟩
    · rintro ⟨tr⟩
      cases tr
      rfl
  | cons l rest ih =>
    simp only [BoxAbstractDNN.toAbstractDNN_cons, AbstractDNN.eval_cons]
    rw [AbstractDNN.evalSet_eq_biUnion, Set.mem_iUnion₂]
    constructor
    · rintro ⟨h, hh, hy⟩
      rcases (mem_boxLayer_evalSet_iff_ineq l x h).mp hh with ⟨z, hlo, hhi, rfl⟩
      rcases (ih (applyAct l.act z) y).mp hy with ⟨tail⟩
      exact ⟨IneqTrace.cons z hlo hhi tail⟩
    · rintro ⟨tr⟩
      cases tr with
      | cons z hlo hhi tail =>
        refine ⟨applyAct l.act z, ?_, (ih (applyAct l.act z) y).mpr ⟨tail⟩⟩
        exact (mem_boxLayer_evalSet_iff_ineq l x _).mpr ⟨z, hlo, hhi, rfl⟩

/-- Exact equivalence of satisfiability under Marabou's linear-inequality encoding. -/
theorem sat_iff_ineqSat {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    g.toAbstractDNN.Sat P Q ↔ IneqSat g P Q := by
  rw [AbstractDNN.sat_iff]
  simp only [IneqSat, Set.Nonempty, Set.mem_inter_iff, mem_eval_iff_nonempty_ineqTrace]
  constructor
  · rintro ⟨x, hx, y, hy, hyQ⟩
    exact ⟨x, hx, y, hyQ, hy⟩
  · rintro ⟨x, hx, y, hyQ, hy⟩
    exact ⟨x, hx, y, hy, hyQ⟩

/-- Exact equivalence of unsatisfiability under Marabou's linear-inequality encoding (§5.1.1). -/
theorem unsat_iff_ineqUnsat {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    g.toAbstractDNN.Unsat P Q ↔ IneqUnsat g P Q := by
  rw [AbstractDNN.unsat_iff_not_sat, sat_iff_ineqSat]
  simp only [IneqSat, IneqUnsat, not_exists, not_and, not_nonempty_iff]

/-! ### Encoding 2: Auxiliary input variables via skip connections (`main.tex:536–539`) -/

/-- Auxiliary skip-connection bias inputs `p = (p₁, …, p_L)` for an abstract DNN `g`, where each
`p_k ∈ ℝ^{n̂_k}` is connected with weight `1` directly to layer `k`. -/
inductive SkipInput : {L nIn nOut : ℕ} → AbstractDNN L nIn nOut → Type
  | nil {n : ℕ} : SkipInput (AbstractDNN.nil (n := n))
  | cons {L n₀ n₁ n₂ : ℕ} {l : AbstractLayer n₀ n₁} {rest : AbstractDNN L n₁ n₂}
      (p : Fin n₁ → ℝ) (tail : SkipInput rest) :
      SkipInput (AbstractDNN.cons l rest)

namespace SkipInput

/-- Membership of auxiliary skip-connection inputs `p = (p₁, …, p_L)` in the layerwise total bias
sets `{b̂_k} ⊕ Î_k`. -/
@[expose]
def InBounds : {L nIn nOut : ℕ} → {g : AbstractDNN L nIn nOut} → SkipInput g → Prop
  | _, _, _, .nil, .nil => True
  | _, _, _, .cons l _, .cons p tail =>
      p ∈ ({l.bias} : Set _) + l.errBound ∧ tail.InBounds

end SkipInput

/-- Deterministic forward evaluation of an abstract DNN `g` with explicit skip-connection inputs
`p` replacing the bias-plus-error terms at each layer: `h_k = φ_k(Ŵ_k h_{k-1} + p_k)`. -/
def evalWithSkip : {L nIn nOut : ℕ} → (g : AbstractDNN L nIn nOut) →
    (Fin nIn → ℝ) → SkipInput g → Fin nOut → ℝ
  | 0, _, _, .nil, x, .nil => x
  | _ + 1, _, _, .cons l rest, x, .cons p tail =>
      evalWithSkip rest (applyAct l.act (l.weight *ᵥ x + p)) tail

/-- Exact pointwise characterization of `AbstractDNN.eval` via deterministic skip-connection
evaluation over bounded auxiliary inputs. -/
theorem mem_eval_iff_exists_skipInput {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (x : Fin nIn → ℝ) (y : Fin nOut → ℝ) :
    y ∈ g.eval x ↔ ∃ p : SkipInput g, p.InBounds ∧ evalWithSkip g x p = y := by
  induction g with
  | nil =>
    simp only [AbstractDNN.eval_nil, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨.nil, trivial, rfl⟩
    · rintro ⟨p, _, hy⟩
      cases p
      exact hy.symm
  | cons l rest ih =>
    simp only [AbstractDNN.eval_cons]
    rw [AbstractDNN.evalSet_eq_biUnion, Set.mem_iUnion₂]
    constructor
    · rintro ⟨h, hh, hy⟩
      rcases (l.mem_evalSet_iff {x} h).mp hh with ⟨x', hx', e, he, rfl⟩
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      rcases (ih _ y).mp hy with ⟨tail, htail, hyeq⟩
      refine ⟨SkipInput.cons (l.bias + e) tail,
        ⟨Set.add_mem_add (Set.mem_singleton l.bias) he, htail⟩, ?_⟩
      simpa only [evalWithSkip, add_assoc] using hyeq
    · rintro ⟨p, hp, hyeq⟩
      cases p with
      | cons p₀ tail =>
        rcases hp.1 with ⟨b', hb', e, he, rfl⟩
        rw [Set.mem_singleton_iff] at hb'
        subst hb'
        refine ⟨applyAct l.act (l.weight *ᵥ x + l.bias + e), ?_, ?_⟩
        · rw [AbstractLayer.mem_evalSet_iff]
          exact ⟨x, rfl, e, he, rfl⟩
        · apply (ih _ y).mpr
          refine ⟨tail, hp.2, ?_⟩
          simpa only [evalWithSkip, add_assoc] using hyeq

/-- Total number of hidden and output neurons `∑_{k=1}^L n̂_k` in an abstract DNN, equal to the
number of fresh auxiliary input variables in Marabou's skip-connection encoding. -/
@[expose]
def AbstractDNN.totalLayerNeurons : {L nIn nOut : ℕ} → AbstractDNN L nIn nOut → ℕ
  | 0, _, _, .nil => 0
  | _ + 1, _, _, .cons (n₁ := n₁) _ rest => n₁ + rest.totalLayerNeurons

/-- Canonical Euclidean equivalence flattening `SkipInput g` into `ℝ^{g.totalLayerNeurons}`. -/
def skipInputEquiv : {L nIn nOut : ℕ} → (g : AbstractDNN L nIn nOut) →
    SkipInput g ≃ (Fin g.totalLayerNeurons → ℝ)
  | 0, _, _, .nil =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ .nil
      left_inv := fun p ↦ by cases p; rfl
      right_inv := fun v ↦ funext fun i ↦ i.elim0 }
  | _ + 1, _, _, .cons (n₁ := n₁) _ rest =>
    { toFun := fun
        | .cons p tail =>
            fun i ↦ Sum.elim p (skipInputEquiv rest tail) (finSumFinEquiv.symm i)
      invFun := fun v ↦
        .cons (fun i ↦ v (finSumFinEquiv (Sum.inl i)))
          ((skipInputEquiv rest).symm (fun j ↦ v (finSumFinEquiv (Sum.inr j))))
      left_inv := fun p ↦ by
        cases p with
        | cons p₀ tail =>
          simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      right_inv := fun v ↦ by
        funext i
        obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
        cases k with
        | inl j => simp
        | inr j =>
          simp only [Equiv.symm_apply_apply, Sum.elim_inr]
          exact congrFun ((skipInputEquiv rest).right_inv _) j }

/-- Canonical Euclidean equivalence combining the original input `x ∈ ℝ^{n₀}` with the auxiliary
skip-connection inputs `p` into a single input vector in `ℝ^{n₀ + g.totalLayerNeurons}`. -/
def extendedInputEquiv {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) :
    ((Fin nIn → ℝ) × SkipInput g) ≃ (Fin (nIn + g.totalLayerNeurons) → ℝ) where
  toFun xp i := Sum.elim xp.1 (skipInputEquiv g xp.2) (finSumFinEquiv.symm i)
  invFun v :=
    (fun i ↦ v (finSumFinEquiv (Sum.inl i)),
      (skipInputEquiv g).symm (fun j ↦ v (finSumFinEquiv (Sum.inr j))))
  left_inv xp := by
    rcases xp with ⟨x, p⟩
    ext
    · simp
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
  right_inv v := by
    funext i
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
    cases k with
    | inl j => simp
    | inr j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact congrFun ((skipInputEquiv g).right_inv _) j

/-- Deterministic extended-input evaluation function `f̃ : ℝ^{n₀ + ∑ n̂_k} → ℝ^{n_L}` for Marabou's
skip-connection encoding (§5.1.2). -/
def skipNetworkEval {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (z : Fin (nIn + g.totalLayerNeurons) → ℝ) : Fin nOut → ℝ :=
  let xp := (extendedInputEquiv g).symm z
  evalWithSkip g xp.1 xp.2

/-- Extended input property `P̃ ⊆ ℝ^{n₀ + ∑ n̂_k}` constraining the original input to `P` and each
auxiliary skip-connection variable `p_{ki}` to its layer's total bias set `{b̂_k} ⊕ Î_k`. -/
def extendedInputSet {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) : Set (Fin (nIn + g.totalLayerNeurons) → ℝ) :=
  {z | ((extendedInputEquiv g).symm z).1 ∈ P ∧ ((extendedInputEquiv g).symm z).2.InBounds}

/-- Exact equivalence of unsatisfiability under Marabou's skip-connection encoding (§5.1.2):
`unsat(⟨f̂, P, Q⟩)` holds iff the deterministic extended query `⟨f̃, P̃, Q⟩` is unsatisfiable. -/
theorem unsat_iff_skipUnsat {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    g.Unsat P Q ↔ ∀ z ∈ extendedInputSet g P, skipNetworkEval g z ∉ Q := by
  rw [AbstractDNN.unsat_iff]
  constructor
  · intro hunsat z hz hQ
    rcases hz with ⟨hx, hp⟩
    have hmem : skipNetworkEval g z ∈ g.eval ((extendedInputEquiv g).symm z).1 :=
      (mem_eval_iff_exists_skipInput g _ _).mpr ⟨_, hp, rfl⟩
    have hinter : skipNetworkEval g z ∈ g.eval ((extendedInputEquiv g).symm z).1 ∩ Q :=
      ⟨hmem, hQ⟩
    rw [hunsat _ hx] at hinter
    exact hinter
  · intro hskip x hx
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyQ
    rcases (mem_eval_iff_exists_skipInput g x y).mp hy with ⟨p, hp, rfl⟩
    let z := extendedInputEquiv g (x, p)
    have hz : z ∈ extendedInputSet g P := by
      simp only [extendedInputSet, Set.mem_ofPred_eq, z, Equiv.symm_apply_apply]
      exact ⟨hx, hp⟩
    have heval : skipNetworkEval g z = evalWithSkip g x p := by
      simp only [skipNetworkEval, z, Equiv.symm_apply_apply]
    exact hskip z hz (heval ▸ hyQ)

/-- Auxiliary hyperrectangle combining all layer total-bias boxes of a `BoxAbstractDNN` into a
single hyperrectangle in `ℝ^{g.toAbstractDNN.totalLayerNeurons}`. -/
def skipBiasBox : {L nIn nOut : ℕ} → (g : BoxAbstractDNN L nIn nOut) →
    Box g.toAbstractDNN.totalLayerNeurons
  | 0, _, _, .nil => Box.zero 0
  | _ + 1, _, _, .cons l rest =>
    { lower := fun i ↦
        Sum.elim l.totalBiasBox.lower (skipBiasBox rest).lower (finSumFinEquiv.symm i)
      upper := fun i ↦
        Sum.elim l.totalBiasBox.upper (skipBiasBox rest).upper (finSumFinEquiv.symm i)
      lower_le := fun i ↦ by
        obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
        cases k with
        | inl j =>
          simp only [Equiv.symm_apply_apply, Sum.elim_inl]
          exact l.totalBiasBox.lower_le j
        | inr j =>
          simp only [Equiv.symm_apply_apply, Sum.elim_inr]
          exact (skipBiasBox rest).lower_le j }

/-- Extended input hyperrectangle `P̃` for a `BoxAbstractDNN` on a hyperrectangle input `P`. -/
def extendedInputBox {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut) (P : Box nIn) :
    Box (nIn + g.toAbstractDNN.totalLayerNeurons) where
  lower i := Sum.elim P.lower (skipBiasBox g).lower (finSumFinEquiv.symm i)
  upper i := Sum.elim P.upper (skipBiasBox g).upper (finSumFinEquiv.symm i)
  lower_le i := by
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
    cases k with
    | inl j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact P.lower_le j
    | inr j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact (skipBiasBox g).lower_le j

/-- Helper: coordinate evaluation of `skipInputEquiv` on a `BoxAbstractDNN.cons` skip input. -/
private theorem skipInputEquiv_box_cons_apply {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂) (p₀ : Fin n₁ → ℝ) (tail : SkipInput rest.toAbstractDNN)
    (i : Fin (BoxAbstractDNN.cons l rest).toAbstractDNN.totalLayerNeurons) :
    skipInputEquiv (BoxAbstractDNN.cons l rest).toAbstractDNN (.cons p₀ tail) i =
      Sum.elim p₀ (skipInputEquiv rest.toAbstractDNN tail) (finSumFinEquiv.symm i) := by rfl

/-- Helper: lower bound of `skipBiasBox` on a `cons` network. -/
private theorem skipBiasBox_cons_lower {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂)
    (i : Fin (BoxAbstractDNN.cons l rest).toAbstractDNN.totalLayerNeurons) :
    (skipBiasBox (BoxAbstractDNN.cons l rest)).lower i =
      Sum.elim l.totalBiasBox.lower (skipBiasBox rest).lower (finSumFinEquiv.symm i) := by rfl

/-- Helper: upper bound of `skipBiasBox` on a `cons` network. -/
private theorem skipBiasBox_cons_upper {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁)
    (rest : BoxAbstractDNN L n₁ n₂)
    (i : Fin (BoxAbstractDNN.cons l rest).toAbstractDNN.totalLayerNeurons) :
    (skipBiasBox (BoxAbstractDNN.cons l rest)).upper i =
      Sum.elim l.totalBiasBox.upper (skipBiasBox rest).upper (finSumFinEquiv.symm i) := by rfl

/-- Helper: `SkipInput.InBounds` for a `BoxAbstractDNN` matches membership in `skipBiasBox`. -/
private theorem skipInput_inBounds_iff_mem_skipBiasBox {L nIn nOut : ℕ}
    (g : BoxAbstractDNN L nIn nOut) (p : SkipInput g.toAbstractDNN) :
    p.InBounds ↔ skipInputEquiv g.toAbstractDNN p ∈ skipBiasBox g := by
  induction g with
  | nil =>
    cases p
    change True ↔ _
    simp only [true_iff]
    constructor <;> intro i <;> exact i.elim0
  | cons l rest ih =>
    cases p with
    | cons p₀ tail =>
      change (p₀ ∈ ({l.toAbstractLayer.bias} : Set _) + l.toAbstractLayer.errBound ∧
          tail.InBounds) ↔ _
      simp only [BoxAbstractLayer.toAbstractLayer_bias, BoxAbstractLayer.toAbstractLayer_errBound]
      rw [← l.coe_totalBiasBox, ih tail]
      constructor
      · rintro ⟨hp₀, htail⟩
        constructor <;> intro i
        · rw [skipBiasBox_cons_lower, skipInputEquiv_box_cons_apply]
          obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
          cases k with
          | inl j =>
            simp only [Equiv.symm_apply_apply, Sum.elim_inl]
            exact hp₀.1 j
          | inr j =>
            simp only [Equiv.symm_apply_apply, Sum.elim_inr]
            exact htail.1 j
        · rw [skipBiasBox_cons_upper, skipInputEquiv_box_cons_apply]
          obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
          cases k with
          | inl j =>
            simp only [Equiv.symm_apply_apply, Sum.elim_inl]
            exact hp₀.2 j
          | inr j =>
            simp only [Equiv.symm_apply_apply, Sum.elim_inr]
            exact htail.2 j
      · rintro ⟨hlo, hhi⟩
        refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
        · have h := hlo (finSumFinEquiv (Sum.inl j))
          have h1 := skipBiasBox_cons_lower l rest (finSumFinEquiv (Sum.inl j))
          have h2 := skipInputEquiv_box_cons_apply l rest p₀ tail (finSumFinEquiv (Sum.inl j))
          rw [Equiv.symm_apply_apply, Sum.elim_inl] at h1 h2
          exact (h1.symm.trans_le h).trans_eq h2
        · have h := hhi (finSumFinEquiv (Sum.inl j))
          have h1 := skipBiasBox_cons_upper l rest (finSumFinEquiv (Sum.inl j))
          have h2 := skipInputEquiv_box_cons_apply l rest p₀ tail (finSumFinEquiv (Sum.inl j))
          rw [Equiv.symm_apply_apply, Sum.elim_inl] at h1 h2
          exact h2.symm.trans_le (h.trans_eq h1)
        · have h := hlo (finSumFinEquiv (Sum.inr j))
          have h1 := skipBiasBox_cons_lower l rest (finSumFinEquiv (Sum.inr j))
          have h2 := skipInputEquiv_box_cons_apply l rest p₀ tail (finSumFinEquiv (Sum.inr j))
          rw [Equiv.symm_apply_apply, Sum.elim_inr] at h1 h2
          exact (h1.symm.trans_le h).trans_eq h2
        · have h := hhi (finSumFinEquiv (Sum.inr j))
          have h1 := skipBiasBox_cons_upper l rest (finSumFinEquiv (Sum.inr j))
          have h2 := skipInputEquiv_box_cons_apply l rest p₀ tail (finSumFinEquiv (Sum.inr j))
          rw [Equiv.symm_apply_apply, Sum.elim_inr] at h1 h2
          exact h2.symm.trans_le (h.trans_eq h1)

/-- The extended skip-connection input set for a hyperrectangle `P` and `BoxAbstractDNN` `g` is
itself the exact hyperrectangle `extendedInputBox g P`. -/
theorem coe_extendedInputBox {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut) (P : Box nIn) :
    (extendedInputBox g P : Set (Fin (nIn + g.toAbstractDNN.totalLayerNeurons) → ℝ)) =
      extendedInputSet g.toAbstractDNN (P : Set (Fin nIn → ℝ)) := by
  ext z
  simp only [SetLike.mem_coe, extendedInputSet, Set.mem_ofPred_eq,
    skipInput_inBounds_iff_mem_skipBiasBox]
  have hsymm : skipInputEquiv g.toAbstractDNN ((extendedInputEquiv g.toAbstractDNN).symm z).2 =
      fun j ↦ z (finSumFinEquiv (Sum.inr j)) :=
    (skipInputEquiv g.toAbstractDNN).apply_symm_apply _
  rw [hsymm]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
    · simpa [extendedInputBox, extendedInputEquiv] using hlo (finSumFinEquiv (Sum.inl j))
    · simpa [extendedInputBox, extendedInputEquiv] using hhi (finSumFinEquiv (Sum.inl j))
    · simpa [extendedInputBox] using hlo (finSumFinEquiv (Sum.inr j))
    · simpa [extendedInputBox] using hhi (finSumFinEquiv (Sum.inr j))
  · rintro ⟨hx, hp⟩
    constructor <;> intro i
    · obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
      cases k with
      | inl j => simpa [extendedInputBox, extendedInputEquiv] using hx.1 j
      | inr j => simpa [extendedInputBox] using hp.1 j
    · obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective i
      cases k with
      | inl j => simpa [extendedInputBox, extendedInputEquiv] using hx.2 j
      | inr j => simpa [extendedInputBox] using hp.2 j

/-- Direct equivalence between Marabou's linear-inequality encoding (§5.1.1) and Marabou's
skip-connection auxiliary-variable encoding (§5.1.2). -/
theorem ineqUnsat_iff_skipUnsat {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) :
    IneqUnsat g P Q ↔
      ∀ z ∈ extendedInputSet g.toAbstractDNN P, skipNetworkEval g.toAbstractDNN z ∉ Q :=
  (unsat_iff_ineqUnsat g P Q).symm.trans (unsat_iff_skipUnsat g.toAbstractDNN P Q)

end Papers.arxiv_2506_09455
