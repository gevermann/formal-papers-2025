module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Envelopes and Linear-Time Stack Algorithm

This module defines affine functions (`AffineLine`), piecewise-linear envelopes (`PLPiece`,
`evalLowerEnv`, `evalUpperEnv`), linear-time `TimeM ℕ` list utilities (`listReverseM`,
`listMapM`), and an $O(m)$-time monotone stack algorithm `lowerEnvelopeM` computing the lower
envelope on $[h_0, \infty)$ of slope-sorted affine lines.

## Main definitions

- `Papers.arxiv_2505_02373.AffineLine`, `PLPiece`: affine functions and envelope pieces.
- `Papers.arxiv_2505_02373.evalLowerEnv`, `evalUpperEnv`: lower/upper envelope evaluators.
- `Papers.arxiv_2505_02373.lowerEnvelopeM`: linear-time lower-envelope stack algorithm.

## Main results

- `Papers.arxiv_2505_02373.lowerEnvelopeM_spec`, `lowerEnvelopeM_time`,
  `lowerEnvelopeM_length_le`: exactness, $2 m$ tick bound, and piece-count bound.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Affine lines and piecewise-linear envelopes -/

/-- An affine function $h \mapsto a \cdot h + b$. -/
@[ext]
structure AffineLine where
  /-- Slope with respect to $h$. -/
  a : ℝ
  /-- Vertical intercept at $h = 0$. -/
  b : ℝ

namespace AffineLine

/-- Evaluate an affine line at height $h$. -/
def eval (ℓ : AffineLine) (h : ℝ) : ℝ :=
  ℓ.a * h + ℓ.b

/-- Negate an affine line: $h \mapsto -(a h + b)$. -/
def neg (ℓ : AffineLine) : AffineLine :=
  ⟨-ℓ.a, -ℓ.b⟩

/-- `eval` formula. -/
theorem eval_eq (ℓ : AffineLine) (h : ℝ) : ℓ.eval h = ℓ.a * h + ℓ.b := by rfl

/-- `neg` slope. -/
theorem neg_a (ℓ : AffineLine) : ℓ.neg.a = -ℓ.a := by rfl

/-- `neg` intercept. -/
theorem neg_b (ℓ : AffineLine) : ℓ.neg.b = -ℓ.b := by rfl

/-- Evaluating a negated line negates the value. -/
theorem eval_neg (ℓ : AffineLine) (h : ℝ) : ℓ.neg.eval h = -(ℓ.eval h) := by
  rw [eval_eq, eval_eq, neg_a, neg_b]
  ring

/-- Height $h$ at which two lines `ℓ₁` and `ℓ₂` intersect: `(ℓ₂.b - ℓ₁.b) / (ℓ₁.a - ℓ₂.a)`. -/
noncomputable def interH (ℓ₁ ℓ₂ : AffineLine) : ℝ :=
  (ℓ₂.b - ℓ₁.b) / (ℓ₁.a - ℓ₂.a)

/-- Formula for `interH`. -/
theorem interH_eq (ℓ₁ ℓ₂ : AffineLine) :
    interH ℓ₁ ℓ₂ = (ℓ₂.b - ℓ₁.b) / (ℓ₁.a - ℓ₂.a) := by rfl

/-- If `ℓ₂.a < ℓ₁.a`, then `ℓ₁.eval h ≤ ℓ₂.eval h` iff `h ≤ interH ℓ₁ ℓ₂`. -/
theorem eval_le_iff_le_interH {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₂.a < ℓ₁.a) (h : ℝ) :
    ℓ₁.eval h ≤ ℓ₂.eval h ↔ h ≤ interH ℓ₁ ℓ₂ := by
  rw [eval_eq, eval_eq, interH_eq]
  have hpos : 0 < ℓ₁.a - ℓ₂.a := sub_pos.mpr ha
  rw [le_div_iff₀ hpos]
  constructor <;> intro hh <;> linarith

/-- If `ℓ₂.a < ℓ₁.a`, then `ℓ₂.eval h ≤ ℓ₁.eval h` iff `interH ℓ₁ ℓ₂ ≤ h`. -/
theorem eval_ge_iff_interH_le {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₂.a < ℓ₁.a) (h : ℝ) :
    ℓ₂.eval h ≤ ℓ₁.eval h ↔ interH ℓ₁ ℓ₂ ≤ h := by
  rw [eval_eq, eval_eq, interH_eq]
  have hpos : 0 < ℓ₁.a - ℓ₂.a := sub_pos.mpr ha
  rw [div_le_iff₀ hpos]
  constructor <;> intro hh <;> linarith

/-- Two intersecting lines agree at `interH`. -/
theorem eval_interH {ℓ₁ ℓ₂ : AffineLine} (ha : ℓ₂.a < ℓ₁.a) :
    ℓ₁.eval (interH ℓ₁ ℓ₂) = ℓ₂.eval (interH ℓ₁ ℓ₂) :=
  le_antisymm ((eval_le_iff_le_interH ha _).mpr le_rfl)
    ((eval_ge_iff_interH_le ha _).mpr le_rfl)

end AffineLine

/-- A piece of a piecewise-linear envelope active starting at `startH`. -/
@[ext]
structure PLPiece where
  /-- Left breakpoint height of this linear piece. -/
  startH : ℝ
  /-- Active affine function on this piece. -/
  line : AffineLine

/-- Negate the affine line inside a `PLPiece`, keeping `startH` unchanged. -/
def PLPiece.negLine (p : PLPiece) : PLPiece :=
  ⟨p.startH, p.line.neg⟩

/-- `negLine` preserves `startH`. -/
theorem PLPiece.negLine_startH (p : PLPiece) : p.negLine.startH = p.startH := by rfl

/-- `negLine` negates `line`. -/
theorem PLPiece.negLine_line (p : PLPiece) : p.negLine.line = p.line.neg := by rfl

/-- `negLine` is an involution. -/
theorem PLPiece.negLine_negLine (p : PLPiece) : p.negLine.negLine = p := by
  ext <;> simp [PLPiece.negLine, AffineLine.neg]

/-- Mapping `negLine` twice is the identity. -/
theorem PLPiece.map_negLine_negLine (l : List PLPiece) :
    (l.map PLPiece.negLine).map PLPiece.negLine = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro p _
  exact p.negLine_negLine

/-- Helper evaluating a non-empty list of pieces in ascending order of `startH`. -/
noncomputable def evalPLAux (cur : AffineLine) : List PLPiece → ℝ → ℝ
  | [], h => cur.eval h
  | p :: rest, h =>
    let _ := Classical.dec (p.startH ≤ h)
    if p.startH ≤ h then evalPLAux p.line rest h else cur.eval h

/-- Evaluate a piecewise-linear lower envelope (`[]` represents `⊤`). -/
noncomputable def evalLowerEnv (env : List PLPiece) (h : ℝ) : WithTop ℝ :=
  match env with
  | [] => ⊤
  | p :: rest => (evalPLAux p.line rest h : WithTop ℝ)

/-- Evaluate a piecewise-linear upper envelope (`[]` represents `⊥`). -/
noncomputable def evalUpperEnv (env : List PLPiece) (h : ℝ) : WithBot ℝ :=
  match env with
  | [] => ⊥
  | p :: rest => (evalPLAux p.line rest h : WithBot ℝ)

/-- `evalLowerEnv` on `[]` is `⊤`. -/
theorem evalLowerEnv_nil (h : ℝ) : evalLowerEnv [] h = ⊤ := by rfl

/-- `evalLowerEnv` on `p :: rest` evaluates `evalPLAux`. -/
theorem evalLowerEnv_cons (p : PLPiece) (rest : List PLPiece) (h : ℝ) :
    evalLowerEnv (p :: rest) h = (evalPLAux p.line rest h : WithTop ℝ) := by rfl

/-- `evalUpperEnv` on `[]` is `⊥`. -/
theorem evalUpperEnv_nil (h : ℝ) : evalUpperEnv [] h = ⊥ := by rfl

/-- `evalUpperEnv` on `p :: rest` evaluates `evalPLAux`. -/
theorem evalUpperEnv_cons (p : PLPiece) (rest : List PLPiece) (h : ℝ) :
    evalUpperEnv (p :: rest) h = (evalPLAux p.line rest h : WithBot ℝ) := by rfl

/-- Negating all lines in a piece list negates `evalPLAux`. -/
theorem evalPLAux_negLine (cur : AffineLine) (rest : List PLPiece) (h : ℝ) :
    evalPLAux cur.neg (rest.map PLPiece.negLine) h = -(evalPLAux cur rest h) := by
  induction rest generalizing cur with
  | nil =>
    simp only [List.map_nil, evalPLAux, AffineLine.eval_neg]
  | cons p rest ih =>
    simp only [List.map_cons, evalPLAux, PLPiece.negLine_startH, PLPiece.negLine_line]
    split_ifs
    · exact ih p.line
    · exact AffineLine.eval_neg cur h

/-- `evalPLAux` always returns the value of either `cur` or some piece in `rest`. -/
theorem evalPLAux_mem (cur : AffineLine) (rest : List PLPiece) (h : ℝ) :
    evalPLAux cur rest h = cur.eval h ∨ ∃ p ∈ rest, evalPLAux cur rest h = p.line.eval h := by
  induction rest generalizing cur with
  | nil =>
    left
    rfl
  | cons p rest ih =>
    simp only [evalPLAux]
    split_ifs
    · rcases ih p.line with hcur | ⟨q, hq, heq⟩
      · right
        exact ⟨p, List.mem_cons_self, hcur⟩
      · right
        exact ⟨q, List.mem_cons_of_mem p hq, heq⟩
    · left
      rfl

/-- Validity invariant for an ascending lower envelope `env` on $[h_0, \infty)$:
strictly decreasing slopes, strictly increasing breakpoints starting at $h_0$, and consecutive
breakpoints equal to consecutive line intersections. -/
def IsValidLowerEnv (h₀ : ℝ) (env : List PLPiece) : Prop :=
  env.Pairwise (fun p q => q.line.a < p.line.a) ∧
  env.Pairwise (fun p q => p.startH < q.startH) ∧
  (∀ p, env.head? = some p → p.startH = h₀) ∧
  env.IsChain (fun p q => q.startH = AffineLine.interH p.line q.line)

private lemma evalPLAux_le_all {cur : AffineLine} {rest : List PLPiece} {h : ℝ}
    (hslope : (⟨0, cur⟩ :: rest).Pairwise (fun p q => q.line.a < p.line.a))
    (hstart : rest.Pairwise (fun p q => p.startH < q.startH))
    (hchain : (⟨0, cur⟩ :: rest).IsChain (fun p q => q.startH = AffineLine.interH p.line q.line)) :
    evalPLAux cur rest h ≤ cur.eval h ∧
      ∀ p ∈ rest, evalPLAux cur rest h ≤ p.line.eval h := by
  induction rest generalizing cur with
  | nil =>
    simp [evalPLAux]
  | cons p rest ih =>
    simp only [evalPLAux]
    have hp_a : p.line.a < cur.a :=
      (List.pairwise_cons.mp hslope).1 p List.mem_cons_self
    have hp_inter : p.startH = AffineLine.interH cur p.line := by
      cases hchain with
      | cons_cons hrel _ => exact hrel
    have hslope_rest : (⟨0, p.line⟩ :: rest).Pairwise (fun a b => b.line.a < a.line.a) := by
      have hsub := (List.pairwise_cons.mp hslope).2
      rw [List.pairwise_cons] at hsub ⊢
      exact ⟨fun q hq => hsub.1 q hq, hsub.2⟩
    have hstart_rest : rest.Pairwise (fun a b => a.startH < b.startH) :=
      (List.pairwise_cons.mp hstart).2
    have hchain_rest :
        (⟨0, p.line⟩ :: rest).IsChain (fun a b => b.startH = AffineLine.interH a.line b.line) := by
      cases hchain with
      | cons_cons _ htail =>
        cases rest with
        | nil => exact List.IsChain.singleton _
        | cons q rest' =>
          cases htail with
          | cons_cons hrel' htail' => exact List.IsChain.cons_cons hrel' htail'
    split_ifs with hle
    · have ⟨h_p, h_rest⟩ := ih hslope_rest hstart_rest hchain_rest
      have hp_le_cur : p.line.eval h ≤ cur.eval h := by
        rw [AffineLine.eval_ge_iff_interH_le hp_a, ← hp_inter]
        exact hle
      refine ⟨h_p.trans hp_le_cur, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h_p
      · exact h_rest q hq'
    · have hlt : h < p.startH := not_le.mp hle
      have hcur_le_p : cur.eval h ≤ p.line.eval h := by
        rw [AffineLine.eval_le_iff_le_interH hp_a, ← hp_inter]
        exact hlt.le
      refine ⟨le_rfl, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hcur_le_p
      · have hchain_p : (p :: rest).IsChain (fun a b =>
            b.startH = AffineLine.interH a.line b.line) := by
          cases hchain with
          | cons_cons _ htail => exact htail
        have hslope_p : (p :: rest).Pairwise (fun a b => b.line.a < a.line.a) :=
          (List.pairwise_cons.mp hslope).2
        have hstep : ∀ (l : List PLPiece) (x : PLPiece),
            (x :: l).Pairwise (fun a b => b.line.a < a.line.a) →
            (x :: l).Pairwise (fun a b => a.startH < b.startH) →
            (x :: l).IsChain (fun a b => b.startH = AffineLine.interH a.line b.line) →
            h < x.startH → ∀ y ∈ l, x.line.eval h ≤ y.line.eval h := by
          intro l
          induction l with
          | nil => intro _ _ _ _ _ _ hy; cases hy
          | cons r l' ihl =>
            intro x hsl hst hch hx y hy
            have hr_a : r.line.a < x.line.a := (List.pairwise_cons.mp hsl).1 r List.mem_cons_self
            have hr_st : x.startH < r.startH := (List.pairwise_cons.mp hst).1 r List.mem_cons_self
            have hr_in : r.startH = AffineLine.interH x.line r.line := by
              cases hch with
              | cons_cons hrel _ => exact hrel
            have hxr : x.line.eval h ≤ r.line.eval h := by
              rw [AffineLine.eval_le_iff_le_interH hr_a, ← hr_in]
              exact (hx.trans hr_st).le
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxr
            · have hch' : (r :: l').IsChain (fun a b =>
                  b.startH = AffineLine.interH a.line b.line) := by
                cases hch with
                | cons_cons _ htl => exact htl
              exact hxr.trans (ihl r (List.pairwise_cons.mp hsl).2 (List.pairwise_cons.mp hst).2
                hch' (hx.trans hr_st) y hy')
        exact hcur_le_p.trans (hstep rest p hslope_p hstart hchain_p hlt q hq')

/-- For a valid lower envelope `p :: rest`, `evalPLAux p.line rest h` achieves the minimum over
all pieces in `p :: rest` at every `h : ℝ`. -/
theorem evalPLAux_le_piece {h₀ : ℝ} {p : PLPiece} {rest : List PLPiece}
    (hvalid : IsValidLowerEnv h₀ (p :: rest)) (h : ℝ) :
    ∀ q ∈ p :: rest, evalPLAux p.line rest h ≤ q.line.eval h := by
  obtain ⟨hslope, hstart, _, hchain⟩ := hvalid
  have hslope' : (⟨0, p.line⟩ :: rest).Pairwise (fun a b => b.line.a < a.line.a) := by
    rw [List.pairwise_cons] at hslope ⊢
    exact ⟨fun q hq => hslope.1 q hq, hslope.2⟩
  have hstart' : rest.Pairwise (fun a b => a.startH < b.startH) :=
    (List.pairwise_cons.mp hstart).2
  have hchain' :
      (⟨0, p.line⟩ :: rest).IsChain (fun a b => b.startH = AffineLine.interH a.line b.line) := by
    cases rest with
    | nil => exact List.IsChain.singleton _
    | cons q rest' =>
      cases hchain with
      | cons_cons hrel htl => exact List.IsChain.cons_cons hrel htl
  have ⟨hp, hrest⟩ := evalPLAux_le_all (h := h) hslope' hstart' hchain'
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · exact hp
  · exact hrest q hq'

/-- On any interval where `h` lies between consecutive breakpoints of a valid envelope `env`,
`evalLowerEnv` coincides with a single affine piece of `env`. -/
theorem evalLowerEnv_piece_eq {p : PLPiece} {rest : List PLPiece} {h : ℝ} :
    ∃ q ∈ p :: rest, evalLowerEnv (p :: rest) h = (q.line.eval h : WithTop ℝ) := by
  rcases evalPLAux_mem p.line rest h with hcur | ⟨q, hq, heq⟩
  · exact ⟨p, List.mem_cons_self, by simp [evalLowerEnv, hcur]⟩
  · exact ⟨q, List.mem_cons_of_mem p hq, by simp [evalLowerEnv, heq]⟩

/-! ### Linear-time `TimeM` list helpers -/

/-- Reverse a list in `TimeM ℕ`, charging 1 tick per element. -/
def listReverseAuxM {α : Type*} : List α → List α → TimeM ℕ (List α)
  | [], acc => pure acc
  | x :: xs, acc => do
    ✓
    listReverseAuxM xs (x :: acc)

/-- `listReverseAuxM` returns `xs.reverse ++ acc`. -/
theorem listReverseAuxM_ret {α : Type*} (xs acc : List α) :
    ⟪listReverseAuxM xs acc⟫ = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [listReverseAuxM]
  | cons x xs ih =>
    simp only [listReverseAuxM, ret_bind, ih, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- `listReverseAuxM` takes `xs.length` ticks. -/
theorem listReverseAuxM_time {α : Type*} (xs acc : List α) :
    (listReverseAuxM xs acc).time = xs.length := by
  induction xs generalizing acc with
  | nil => simp [listReverseAuxM]
  | cons x xs ih =>
    simp only [listReverseAuxM, time_bind, time_tick, ih, List.length_cons]
    omega

/-- Reverse a list in `TimeM ℕ` in linear time. -/
def listReverseM {α : Type*} (xs : List α) : TimeM ℕ (List α) :=
  listReverseAuxM xs []

/-- `listReverseM` returns `xs.reverse`. -/
theorem listReverseM_ret {α : Type*} (xs : List α) : ⟪listReverseM xs⟫ = xs.reverse := by
  simp [listReverseM, listReverseAuxM_ret]

/-- `listReverseM` takes `xs.length` ticks. -/
theorem listReverseM_time {α : Type*} (xs : List α) : (listReverseM xs).time = xs.length := by
  simp [listReverseM, listReverseAuxM_time]

/-- Map a function over a list in `TimeM ℕ`, charging 1 tick per element. -/
def listMapM {α β : Type*} (f : α → β) : List α → TimeM ℕ (List β)
  | [] => pure []
  | x :: xs => do
    ✓
    let rest ← listMapM f xs
    pure (f x :: rest)

/-- `listMapM` returns `xs.map f`. -/
theorem listMapM_ret {α β : Type*} (f : α → β) (xs : List α) :
    ⟪listMapM f xs⟫ = xs.map f := by
  induction xs with
  | nil => simp [listMapM]
  | cons x xs ih => simp [listMapM, ih]

/-- `listMapM` takes `xs.length` ticks. -/
theorem listMapM_time {α β : Type*} (f : α → β) (xs : List α) :
    (listMapM f xs).time = xs.length := by
  induction xs with
  | nil => simp [listMapM]
  | cons x xs ih =>
    simp only [listMapM, time_bind, time_tick, time_pure, ih, List.length_cons]
    omega

/-! ### Linear-time monotone stack for the lower envelope of slope-sorted lines -/

/-- Pop step for the lower-envelope stack on $[h_0, \infty)$: pops `p` whenever the intersection
with the incoming line `ℓ` lies at or below `p.startH`, charging 1 tick per pop. -/
noncomputable def lowerEnvPopM (h₀ : ℝ) (ℓ : AffineLine) :
    List PLPiece → TimeM ℕ (List PLPiece)
  | [] => pure [⟨h₀, ℓ⟩]
  | p :: rest => do
    ✓
    let t := AffineLine.interH p.line ℓ
    if t ≤ p.startH then
      lowerEnvPopM h₀ ℓ rest
    else
      pure (⟨t, ℓ⟩ :: p :: rest)

/-- Potential-function time bound for `lowerEnvPopM`:
`time + output.length ≤ input.length + 2`. -/
theorem lowerEnvPopM_time_add_len (h₀ : ℝ) (ℓ : AffineLine) (stk : List PLPiece) :
    (lowerEnvPopM h₀ ℓ stk).time + ⟪lowerEnvPopM h₀ ℓ stk⟫.length ≤ stk.length + 2 := by
  induction stk with
  | nil => simp [lowerEnvPopM]
  | cons p rest ih =>
    simp only [lowerEnvPopM, time_bind, time_tick, ret_bind]
    split_ifs
    · simp only [List.length_cons]
      omega
    · simp only [time_pure, ret_pure, List.length_cons]
      omega

/-- Descending-stack invariant before reversing: top of stack has largest `startH` and smallest
slope `a`. -/
private def LowerStackInv (h₀ : ℝ) (seen : List AffineLine) (stk : List PLPiece) : Prop :=
  (∀ p ∈ stk, p.line ∈ seen) ∧
  stk.Pairwise (fun p q => p.line.a < q.line.a) ∧
  stk.Pairwise (fun p q => q.startH < p.startH) ∧
  (stk = [] ↔ seen = []) ∧
  (∀ p, stk.getLast? = some p → p.startH = h₀) ∧
  stk.IsChain (fun p q => p.startH = AffineLine.interH q.line p.line) ∧
  (∀ h, h₀ ≤ h → ∀ ℓ ∈ seen, ∃ p ∈ stk, p.line.eval h ≤ ℓ.eval h)

private lemma lowerEnvPopM_spec (h₀ : ℝ) (seen : List AffineLine) (ℓ : AffineLine)
    (stk : List PLPiece) (hinv : LowerStackInv h₀ seen stk)
    (ha : ∀ m ∈ seen, ℓ.a < m.a) :
    LowerStackInv h₀ (ℓ :: seen) ⟪lowerEnvPopM h₀ ℓ stk⟫ := by
  have haux :
      ∀ s : List PLPiece,
        (∀ p ∈ s, p.line ∈ seen) →
        s.Pairwise (fun p q => p.line.a < q.line.a) →
        s.Pairwise (fun p q => q.startH < p.startH) →
        (∀ p, s.getLast? = some p → p.startH = h₀) →
        s.IsChain (fun p q => p.startH = AffineLine.interH q.line p.line) →
        (∀ h, h₀ ≤ h → ∀ m ∈ seen,
          ℓ.eval h ≤ m.eval h ∨ ∃ p ∈ s, p.line.eval h ≤ m.eval h) →
        LowerStackInv h₀ (ℓ :: seen) ⟪lowerEnvPopM h₀ ℓ s⟫ := by
    intro s
    induction s with
    | nil =>
      intro _ _ _ _ _ hdom
      simp only [lowerEnvPopM, ret_pure]
      refine ⟨?_, List.pairwise_singleton _ _, List.pairwise_singleton _ _, by simp, ?_,
        List.IsChain.singleton _, ?_⟩
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact List.mem_cons_self
      · intro p hp
        simp only [List.getLast?_singleton, Option.some.injEq] at hp
        subst hp
        rfl
      · intro h hh m hm
        rcases List.mem_cons.mp hm with heq | hm'
        · rw [heq]
          exact ⟨⟨h₀, ℓ⟩, List.mem_singleton_self _, le_rfl⟩
        · rcases hdom h hh m hm' with hℓ | ⟨p, hp, _⟩
          · exact ⟨⟨h₀, ℓ⟩, List.mem_singleton_self _, hℓ⟩
          · cases hp
    | cons p rest ih =>
      intro hmem hsl hst hlast hch hdom
      simp only [lowerEnvPopM, ret_bind]
      have hp_seen : p.line ∈ seen := hmem p List.mem_cons_self
      have hp_a : ℓ.a < p.line.a := ha p.line hp_seen
      split_ifs with hle
      · apply ih
        · intro q hq
          exact hmem q (List.mem_cons_of_mem p hq)
        · exact (List.pairwise_cons.mp hsl).2
        · exact (List.pairwise_cons.mp hst).2
        · intro q hq
          apply hlast q
          cases rest with
          | nil => simp at hq
          | cons r rest' =>
            simpa [List.getLast?_cons_cons] using hq
        · cases hch with
          | singleton => exact List.IsChain.nil
          | cons_cons _ htl => exact htl
        · intro h hh m hm
          rcases hdom h hh m hm with hℓ | ⟨q, hq, hqm⟩
          · exact Or.inl hℓ
          · rcases List.mem_cons.mp hq with heq | hq'
            · rw [heq] at hqm
              rcases le_or_gt p.startH h with hph | hhp
              · left
                have hℓp : ℓ.eval h ≤ p.line.eval h :=
                  (AffineLine.eval_ge_iff_interH_le hp_a h).mpr (hle.trans hph)
                exact hℓp.trans hqm
              · right
                cases rest with
                | nil =>
                  have hp0 : p.startH = h₀ := hlast p rfl
                  linarith
                | cons r rest' =>
                  have hr_a : p.line.a < r.line.a :=
                    (List.pairwise_cons.mp hsl).1 r List.mem_cons_self
                  have hr_inter : p.startH = AffineLine.interH r.line p.line := by
                    cases hch with
                    | cons_cons hrel _ => exact hrel
                  have hrp : r.line.eval h ≤ p.line.eval h := by
                    rw [AffineLine.eval_le_iff_le_interH hr_a, ← hr_inter]
                    exact hhp.le
                  exact ⟨r, List.mem_cons_self, hrp.trans hqm⟩
            · exact Or.inr ⟨q, hq', hqm⟩
      · simp only [ret_pure]
        have hlt : p.startH < AffineLine.interH p.line ℓ := not_le.mp hle
        refine ⟨?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem ℓ (hmem q hq')
        · rw [List.pairwise_cons]
          refine ⟨fun q hq => ha q.line (hmem q hq), hsl⟩
        · rw [List.pairwise_cons]
          refine ⟨fun q hq => ?_, hst⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hlt
          · exact ((List.pairwise_cons.mp hst).1 q hq').trans hlt
        · intro q hq
          apply hlast q
          simpa [List.getLast?_cons_cons] using hq
        · exact List.IsChain.cons_cons rfl hch
        · intro h hh m hm
          rcases List.mem_cons.mp hm with heq | hm'
          · rw [heq]
            exact ⟨⟨AffineLine.interH p.line ℓ, ℓ⟩, List.mem_cons_self, le_rfl⟩
          · rcases hdom h hh m hm' with hℓ | ⟨q, hq, hqm⟩
            · exact ⟨⟨AffineLine.interH p.line ℓ, ℓ⟩, List.mem_cons_self, hℓ⟩
            · exact ⟨q, List.mem_cons_of_mem _ hq, hqm⟩
  obtain ⟨hmem, hsl, hst, _, hlast, hch, hdom⟩ := hinv
  exact haux stk hmem hsl hst hlast hch (fun h hh m hm => Or.inr (hdom h hh m hm))

/-- Process a list of lines in strictly decreasing slope order onto the lower-envelope stack. -/
noncomputable def lowerEnvLoopM (h₀ : ℝ) :
    List AffineLine → List PLPiece → TimeM ℕ (List PLPiece)
  | [], stk => pure stk
  | ℓ :: rest, stk => do
    let stk' ← lowerEnvPopM h₀ ℓ stk
    lowerEnvLoopM h₀ rest stk'

/-- Potential-function time bound for `lowerEnvLoopM`:
`time + output.length ≤ stk.length + 2 * lines.length`. -/
theorem lowerEnvLoopM_time_add_len (h₀ : ℝ) (lines : List AffineLine) (stk : List PLPiece) :
    (lowerEnvLoopM h₀ lines stk).time + ⟪lowerEnvLoopM h₀ lines stk⟫.length ≤
      stk.length + 2 * lines.length := by
  induction lines generalizing stk with
  | nil => simp [lowerEnvLoopM]
  | cons ℓ rest ih =>
    simp only [lowerEnvLoopM, time_bind, ret_bind, List.length_cons]
    have hpop := lowerEnvPopM_time_add_len h₀ ℓ stk
    have hrec := ih ⟪lowerEnvPopM h₀ ℓ stk⟫
    omega

private lemma lowerEnvLoopM_spec (h₀ : ℝ) (lines seen : List AffineLine) (stk : List PLPiece)
    (hinv : LowerStackInv h₀ seen stk)
    (hlines : lines.Pairwise (fun ℓ₁ ℓ₂ => ℓ₂.a < ℓ₁.a))
    (hlt : ∀ ℓ ∈ lines, ∀ m ∈ seen, ℓ.a < m.a) :
    LowerStackInv h₀ (lines.reverse ++ seen) ⟪lowerEnvLoopM h₀ lines stk⟫ := by
  induction lines generalizing seen stk with
  | nil =>
    simpa [lowerEnvLoopM] using hinv
  | cons ℓ rest ih =>
    simp only [lowerEnvLoopM, ret_bind, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hℓ : ∀ m ∈ seen, ℓ.a < m.a := fun m hm => hlt ℓ List.mem_cons_self m hm
    have hinv' := lowerEnvPopM_spec h₀ seen ℓ stk hinv hℓ
    have hrest_pw := (List.pairwise_cons.mp hlines).2
    have hrest_lt : ∀ r ∈ rest, ∀ m ∈ ℓ :: seen, r.a < m.a := by
      intro r hr m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact (List.pairwise_cons.mp hlines).1 r hr
      · exact hlt r (List.mem_cons_of_mem ℓ hr) m hm'
    exact ih (ℓ :: seen) ⟪lowerEnvPopM h₀ ℓ stk⟫ hinv' hrest_pw hrest_lt

/-- Linear-time lower envelope of lines given in strictly decreasing order of slope `a`
on $[h_0, \infty)$. -/
noncomputable def lowerEnvelopeM (h₀ : ℝ) (lines : List AffineLine) : TimeM ℕ (List PLPiece) := do
  let stk ← lowerEnvLoopM h₀ lines []
  listReverseM stk

/-- Running time of `lowerEnvelopeM`: at most `2 * lines.length` ticks! -/
theorem lowerEnvelopeM_time (h₀ : ℝ) (lines : List AffineLine) :
    (lowerEnvelopeM h₀ lines).time ≤ 2 * lines.length := by
  unfold lowerEnvelopeM
  simp only [time_bind, listReverseM_time]
  have h := lowerEnvLoopM_time_add_len h₀ lines []
  simp only [List.length_nil, zero_add] at h
  exact h

/-- Output size of `lowerEnvelopeM` is at most `lines.length`. -/
theorem lowerEnvelopeM_length_le (h₀ : ℝ) (lines : List AffineLine) :
    ⟪lowerEnvelopeM h₀ lines⟫.length ≤ lines.length := by
  unfold lowerEnvelopeM
  simp only [ret_bind, listReverseM_ret, List.length_reverse]
  have haux : ∀ (ls : List AffineLine) (stk : List PLPiece),
      ⟪lowerEnvLoopM h₀ ls stk⟫.length ≤ stk.length + ls.length := by
    intro ls
    induction ls with
    | nil => intro stk; simp [lowerEnvLoopM]
    | cons ℓ rest ih =>
      intro stk
      simp only [lowerEnvLoopM, ret_bind, List.length_cons]
      have hpop : ⟪lowerEnvPopM h₀ ℓ stk⟫.length ≤ stk.length + 1 := by
        clear ih
        induction stk with
        | nil => simp [lowerEnvPopM]
        | cons p rest' ihp =>
          simp only [lowerEnvPopM, ret_bind]
          split_ifs
          · simp only [List.length_cons]
            omega
          · simp only [ret_pure, List.length_cons]
            omega
      have hrec := ih ⟪lowerEnvPopM h₀ ℓ stk⟫
      omega
  simpa using haux lines []

private lemma isChain_reverse_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R → l.reverse.IsChain (fun a b => R b a)
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: rest, h => by
    cases h with
    | cons_cons hxy htl =>
      have ih := isChain_reverse_of_isChain htl
      simp only [List.reverse_cons] at ih ⊢
      have happend :
          ∀ {u : List α} {a b : α},
            (u ++ [a]).IsChain (fun p q => R q p) → R b a →
            ((u ++ [a]) ++ [b]).IsChain (fun p q => R q p) := by
        intro u
        induction u with
        | nil =>
          intro a b _ hba
          exact List.IsChain.cons_cons hba (List.IsChain.singleton b)
        | cons z u' ihu =>
          intro a b hch hba
          cases u' with
          | nil =>
            cases hch with
            | cons_cons hza _ =>
              exact List.IsChain.cons_cons hza
                (List.IsChain.cons_cons hba (List.IsChain.singleton b))
          | cons w u'' =>
            cases hch with
            | cons_cons hzw htl' =>
              exact List.IsChain.cons_cons hzw (ihu htl' hba)
      exact happend ih hxy

/-- Structural and exactness specification of `lowerEnvelopeM`: for slope-sorted input `lines`,
the returned list is a valid lower envelope on $[h_0, \infty)$ whose pieces come from `lines`
and whose value at every `h ≥ h₀` equals the exact minimum of `ℓ.eval h` over `ℓ ∈ lines`. -/
theorem lowerEnvelopeM_spec (h₀ : ℝ) (lines : List AffineLine)
    (hlines : lines.Pairwise (fun ℓ₁ ℓ₂ => ℓ₂.a < ℓ₁.a)) :
    IsValidLowerEnv h₀ ⟪lowerEnvelopeM h₀ lines⟫ ∧
    (∀ p ∈ ⟪lowerEnvelopeM h₀ lines⟫, p.line ∈ lines) ∧
    (⟪lowerEnvelopeM h₀ lines⟫ = [] ↔ lines = []) ∧
    (∀ h, h₀ ≤ h →
      (∀ ℓ ∈ lines, evalLowerEnv ⟪lowerEnvelopeM h₀ lines⟫ h ≤ (ℓ.eval h : WithTop ℝ)) ∧
      (lines ≠ [] → ∃ ℓ ∈ lines,
        evalLowerEnv ⟪lowerEnvelopeM h₀ lines⟫ h = (ℓ.eval h : WithTop ℝ))) := by
  have hinit : LowerStackInv h₀ [] [] :=
    ⟨(fun _ hp => nomatch hp), List.Pairwise.nil, List.Pairwise.nil, (by simp),
      (fun _ hp => by simp at hp), List.IsChain.nil, (fun _ _ _ hm => nomatch hm)⟩
  have hstk := lowerEnvLoopM_spec h₀ lines [] [] hinit hlines (fun _ _ _ hm => nomatch hm)
  simp only [List.append_nil] at hstk
  obtain ⟨hmem, hsl, hst, heqnil, hlast, hch, hdom⟩ := hstk
  set stk := ⟪lowerEnvLoopM h₀ lines []⟫
  have hret : ⟪lowerEnvelopeM h₀ lines⟫ = stk.reverse := by
    simp [lowerEnvelopeM, listReverseM_ret, stk]
  rw [hret]
  have hmem' : ∀ p ∈ stk.reverse, p.line ∈ lines := by
    intro p hp
    have := hmem p (List.mem_reverse.mp hp)
    exact List.mem_reverse.mp this
  have hvalid : IsValidLowerEnv h₀ stk.reverse := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr hsl
    · exact List.pairwise_reverse.mpr hst
    · intro p hp
      rw [List.head?_reverse] at hp
      exact hlast p hp
    · exact isChain_reverse_of_isChain hch
  have hnil' : stk.reverse = [] ↔ lines = [] := by
    rw [List.reverse_eq_nil_iff, heqnil, List.reverse_eq_nil_iff]
  refine ⟨hvalid, hmem', hnil', fun h hh => ?_⟩
  cases hrev : stk.reverse with
  | nil =>
    have hlines_nil : lines = [] := hnil'.mp hrev
    subst hlines_nil
    exact ⟨(fun _ hm => nomatch hm), fun hne => (hne rfl).elim⟩
  | cons p rest =>
    have hvalid' : IsValidLowerEnv h₀ (p :: rest) := hrev ▸ hvalid
    constructor
    · intro ℓ hℓ
      have hℓ_rev : ℓ ∈ lines.reverse := List.mem_reverse.mpr hℓ
      obtain ⟨q, hq, hqℓ⟩ := hdom h hh ℓ hℓ_rev
      have hq' : q ∈ p :: rest := hrev ▸ List.mem_reverse.mpr hq
      have hle := evalPLAux_le_piece hvalid' h q hq'
      exact WithTop.coe_le_coe.mpr (hle.trans hqℓ)
    · intro _
      obtain ⟨q, hq, heq⟩ := evalLowerEnv_piece_eq (p := p) (rest := rest) (h := h)
      exact ⟨q.line, hmem' q (hrev ▸ hq), heq⟩

/-! ### Active affine piece extraction on a breakpoint-free interval -/

/-- Scan a piecewise-linear envelope to extract the active affine piece at altitude `lo` in
$O(m)$ ticks. -/
noncomputable def activeLineAuxM (cur : AffineLine) (lo : ℝ) :
    List PLPiece → TimeM ℕ AffineLine
  | [] => pure cur
  | p :: rest => do
    ✓
    if p.startH ≤ lo then activeLineAuxM p.line lo rest
    else pure cur

/-- Time complexity of `activeLineAuxM` is at most `rest.length` ticks. -/
theorem activeLineAuxM_time (cur : AffineLine) (lo : ℝ) (rest : List PLPiece) :
    (activeLineAuxM cur lo rest).time ≤ rest.length := by
  induction rest generalizing cur with
  | nil => simp [activeLineAuxM]
  | cons p rest ih =>
    simp only [activeLineAuxM, time_bind, time_tick, List.length_cons]
    split_ifs
    · have := ih p.line; omega
    · simp only [time_pure]; omega

/-- `activeLineAuxM` returns either `cur` or the line of some piece in `rest`. -/
theorem activeLineAuxM_mem (cur : AffineLine) (lo : ℝ) (rest : List PLPiece) :
    ⟪activeLineAuxM cur lo rest⟫ = cur ∨ ∃ q ∈ rest, ⟪activeLineAuxM cur lo rest⟫ = q.line := by
  induction rest generalizing cur with
  | nil => left; simp [activeLineAuxM]
  | cons p rest ih =>
    simp only [activeLineAuxM, ret_bind]
    split_ifs
    · rcases ih p.line with hcur | ⟨q, hq, heq⟩
      · right; exact ⟨p, List.mem_cons_self, hcur⟩
      · right; exact ⟨q, List.mem_cons_of_mem p hq, heq⟩
    · left; simp

/-- On any interval `[lo, hi]` containing no breakpoint of `rest` in its open interior `(lo, hi)`,
`evalPLAux cur rest h` coincides with the single affine line `⟪activeLineAuxM cur lo rest⟫` for
every `h` with `lo ≤ h` and `(h : WithTop ℝ) ≤ hi` (assuming valid breakpoint chain). -/
theorem evalPLAux_eq_activeLineAuxM {cur : AffineLine} {rest : List PLPiece} {lo : ℝ}
    {hi : WithTop ℝ}
    (hstart : rest.Pairwise (fun p q => p.startH < q.startH))
    (hchain : (⟨0, cur⟩ :: rest).IsChain (fun p q => q.startH = AffineLine.interH p.line q.line))
    (hslope : (⟨0, cur⟩ :: rest).Pairwise (fun p q => q.line.a < p.line.a))
    (hno_bp : ∀ q ∈ rest, q.startH ≤ lo ∨ hi ≤ (q.startH : WithTop ℝ))
    {h : ℝ} (hlo : lo ≤ h) (hhi : (h : WithTop ℝ) ≤ hi) :
    evalPLAux cur rest h = ⟪activeLineAuxM cur lo rest⟫.eval h := by
  induction rest generalizing cur with
  | nil => simp [evalPLAux, activeLineAuxM]
  | cons p rest ih =>
    simp only [evalPLAux, activeLineAuxM, ret_bind]
    have hp_a : p.line.a < cur.a := (List.pairwise_cons.mp hslope).1 p List.mem_cons_self
    have hp_inter : p.startH = AffineLine.interH cur p.line := by
      cases hchain with
      | cons_cons hrel _ => exact hrel
    have hstart' : rest.Pairwise (fun a b => a.startH < b.startH) :=
      (List.pairwise_cons.mp hstart).2
    have hslope' : (⟨0, p.line⟩ :: rest).Pairwise (fun a b => b.line.a < a.line.a) := by
      have hs := (List.pairwise_cons.mp hslope).2
      rw [List.pairwise_cons] at hs ⊢
      exact ⟨fun q hq => hs.1 q hq, hs.2⟩
    have hchain' : (⟨0, p.line⟩ :: rest).IsChain
        (fun a b => b.startH = AffineLine.interH a.line b.line) := by
      cases hchain with
      | cons_cons _ htl =>
        cases rest with
        | nil => exact List.IsChain.singleton _
        | cons q rest' =>
          cases htl with
          | cons_cons hrel' htl' => exact List.IsChain.cons_cons hrel' htl'
    have hno_bp' : ∀ q ∈ rest, q.startH ≤ lo ∨ hi ≤ (q.startH : WithTop ℝ) :=
      fun q hq => hno_bp q (List.mem_cons_of_mem p hq)
    rcases hno_bp p List.mem_cons_self with hple | hhip
    · have hph : p.startH ≤ h := hple.trans hlo
      simp only [hple, hph, ↓reduceIte]
      exact ih hstart' hchain' hslope' hno_bp'
    · by_cases hple : p.startH ≤ lo
      · have hph : p.startH ≤ h := hple.trans hlo
        simp only [hple, hph, ↓reduceIte]
        exact ih hstart' hchain' hslope' hno_bp'
      · simp only [hple, ↓reduceIte, ret_pure]
        have hp_ge_h : h ≤ p.startH := WithTop.coe_le_coe.mp (hhi.trans hhip)
        by_cases hph : p.startH ≤ h
        · simp only [hph, ↓reduceIte]
          have hheq : h = p.startH := le_antisymm hp_ge_h hph
          have hrest_gt : ∀ q ∈ rest, h < q.startH := fun q hq =>
            hheq ▸ (List.pairwise_cons.mp hstart).1 q hq
          have heval_p : evalPLAux p.line rest h = p.line.eval h := by
            cases rest with
            | nil => simp [evalPLAux]
            | cons q rest' =>
              simp only [evalPLAux]
              have hnot : ¬ q.startH ≤ h := not_le.mpr (hrest_gt q List.mem_cons_self)
              simp [hnot]
          rw [heval_p, hheq, hp_inter, (AffineLine.eval_interH hp_a).symm]
        · simp only [hph, ↓reduceIte]

/-- Active line specification for a valid lower envelope `p :: rest` on a breakpoint-free
interval `[lo, hi]`. -/
theorem evalLowerEnv_eq_activeLine {h₀ : ℝ} {p : PLPiece} {rest : List PLPiece}
    {lo : ℝ} {hi : WithTop ℝ}
    (hvalid : IsValidLowerEnv h₀ (p :: rest))
    (hno_bp : ∀ q ∈ p :: rest, q.startH ≤ lo ∨ hi ≤ (q.startH : WithTop ℝ))
    {h : ℝ} (hlo : lo ≤ h) (hhi : (h : WithTop ℝ) ≤ hi) :
    evalLowerEnv (p :: rest) h = (⟪activeLineAuxM p.line lo rest⟫.eval h : WithTop ℝ) := by
  obtain ⟨hslope, hstart, _, hchain⟩ := hvalid
  have hslope' : (⟨0, p.line⟩ :: rest).Pairwise (fun a b => b.line.a < a.line.a) := by
    rw [List.pairwise_cons] at hslope ⊢
    exact ⟨fun q hq => hslope.1 q hq, hslope.2⟩
  have hchain' : (⟨0, p.line⟩ :: rest).IsChain
      (fun a b => b.startH = AffineLine.interH a.line b.line) := by
    cases rest with
    | nil => exact List.IsChain.singleton _
    | cons q rest' =>
      cases hchain with
      | cons_cons hrel htl => exact List.IsChain.cons_cons hrel htl
  rw [evalLowerEnv_cons, WithTop.coe_eq_coe]
  exact evalPLAux_eq_activeLineAuxM (List.pairwise_cons.mp hstart).2 hchain' hslope'
    (fun q hq => hno_bp q (List.mem_cons_of_mem p hq)) hlo hhi

/-- Active line specification for a negated upper envelope `p :: rest` (where `map negLine` is a
valid lower envelope) on a breakpoint-free interval `[lo, hi]`. -/
theorem evalUpperEnv_eq_activeLine {h₀ : ℝ} {p : PLPiece} {rest : List PLPiece}
    {lo : ℝ} {hi : WithTop ℝ}
    (hvalid : IsValidLowerEnv h₀ ((p :: rest).map PLPiece.negLine))
    (hno_bp : ∀ q ∈ p :: rest, q.startH ≤ lo ∨ hi ≤ (q.startH : WithTop ℝ))
    {h : ℝ} (hlo : lo ≤ h) (hhi : (h : WithTop ℝ) ≤ hi) :
    evalUpperEnv (p :: rest) h = (⟪activeLineAuxM p.line lo rest⟫.eval h : WithBot ℝ) := by
  have hneg_act : ∀ (cur : AffineLine) (l : List PLPiece),
      ⟪activeLineAuxM cur.neg lo (l.map PLPiece.negLine)⟫ =
        ⟪activeLineAuxM cur lo l⟫.neg := by
    intro cur l
    induction l generalizing cur with
    | nil => simp [activeLineAuxM]
    | cons q l ih =>
      simp only [List.map_cons, activeLineAuxM, ret_bind, PLPiece.negLine_startH,
        PLPiece.negLine_line]
      split_ifs
      · exact ih q.line
      · simp
  have hno_neg : ∀ q ∈ (p :: rest).map PLPiece.negLine,
      q.startH ≤ lo ∨ hi ≤ (q.startH : WithTop ℝ) := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    rw [PLPiece.negLine_startH]
    exact hno_bp r hr
  have hlow := evalLowerEnv_eq_activeLine (p := p.negLine) (rest := rest.map PLPiece.negLine)
    hvalid hno_neg hlo hhi
  rw [evalLowerEnv_cons, PLPiece.negLine_line, evalPLAux_negLine, hneg_act,
    AffineLine.eval_neg, WithTop.coe_eq_coe] at hlow
  rw [evalUpperEnv_cons, WithBot.coe_eq_coe]
  linarith

end Papers.arxiv_2505_02373
