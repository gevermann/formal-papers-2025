module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24024.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2509_24024.MaskingAndSMAT

/-!
# Compositional AHAT Feature-Stack Builder (`AHATBaseStack`)

This module provides the shared compositional feature-stack infrastructure (`AHATBaseStack`)
for compiling Counting LTL with unary numerical predicates and modular-counting Past-LTL into
mixed-masking AHATs with position embeddings (Theorem 4a & Corollary 4 in `AHATCounting.lean`):

- `ahatBaseEm`, `ahatBasePE`, `ahatBaseSeq` — base positional/token embedding layout preserving
  constants, position indices, negated squares, `1/(n+1)`, `isEOS`, `isZero`, `i/(4(n+1))`, letter
  indicators, and unary numerical predicate indicators;
- `AHATBaseStack` — a layer stack preserving the base coordinates and `invI = 1/i` while supporting
  compositional `appendPL` and `appendAttn` extensions;
- `append_leftCount_lookup`, `append_rightCount`, `append_prev`, `append_next` — compositional
  gadgets for strict-left/strict-right counts, unary-predicate lookups on counts, and temporal
  predecessor/successor operators.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### Classical `{0, 1}` real indicator helper -/

/-- Canonical `{0, 1}`-valued real indicator of a proposition `p` via
`Classical.propDecidable`. -/
noncomputable def ahatBoolReal (p : Prop) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) 1 0

/-- `ahatBoolReal p = 1` when `p` holds. -/
theorem ahatBoolReal_pos {p : Prop} (h : p) : ahatBoolReal p = 1 := by
  simp [ahatBoolReal, h]

/-- `ahatBoolReal p = 0` when `¬ p` holds. -/
theorem ahatBoolReal_neg {p : Prop} (h : ¬ p) : ahatBoolReal p = 0 := by
  simp [ahatBoolReal, h]

/-- `ahatBoolReal` agrees with `if p then 1 else 0` for any `Decidable` instance. -/
theorem ahatBoolReal_eq_ite (p : Prop) [Decidable p] :
    ahatBoolReal p = if p then 1 else 0 := by
  by_cases h : p <;> simp [ahatBoolReal, h]

/-- `ahatBoolReal` respects logical equivalence. -/
theorem ahatBoolReal_congr {p q : Prop} (h : p ↔ q) :
    ahatBoolReal p = ahatBoolReal q := by
  by_cases hp : p
  · rw [ahatBoolReal_pos hp, ahatBoolReal_pos (h.mp hp)]
  · rw [ahatBoolReal_neg hp, ahatBoolReal_neg (mt h.mpr hp)]

/-! ### Base positional and token embedding environment for AHAT logic compilation -/

/-- Base token embedding (`d₀ := 7 + Fintype.card α + Us.length`) encoding `isEOS` at coordinate `4`
and one-hot letter indicators at coordinates `7 + e a`. -/
noncomputable def ahatBaseEm {α : Type*} [Fintype α]
    (Us : List (Set ℕ)) : Option α → Fin (7 + Fintype.card α + Us.length) → ℝ :=
  let e := Fintype.equivFin α
  fun tok c =>
    if c.val = 4 then
      match tok with | none => 1 | some _ => 0
    else if 7 ≤ c.val ∧ c.val < 7 + Fintype.card α then
      match tok with
      | none => 0
      | some a => if (e a).val = c.val - 7 then 1 else 0
    else 0

/-- Base position embedding (`d₀ := 7 + Fintype.card α + Us.length`) encoding:
- `0`: constant `1`;
- `1`: position index `(i : ℝ)`;
- `2`: negated squared position `-((i : ℝ) ^ 2)`;
- `3`: `(N : ℝ)⁻¹`;
- `5`: `isZero` (`1` iff `i = 0`);
- `6`: scaled position `(i : ℝ) / (4 * (N : ℝ))`;
- `7 + card α + m`: indicator of `i ∈ Us[m]`. -/
noncomputable def ahatBasePE (α : Type*) [Fintype α]
    (Us : List (Set ℕ)) : PositionEmbedding (7 + Fintype.card α + Us.length) :=
  fun i N c =>
    if c.val = 0 then 1
    else if c.val = 1 then (i : ℝ)
    else if c.val = 2 then -((i : ℝ) ^ 2)
    else if c.val = 3 then (N : ℝ)⁻¹
    else if c.val = 5 then if i = 0 then 1 else 0
    else if c.val = 6 then (i : ℝ) / (4 * (N : ℝ))
    else if h : 7 + Fintype.card α ≤ c.val then
      ahatBoolReal (i ∈ Us[c.val - (7 + Fintype.card α)]'(by omega))
    else 0

/-- Input sequence produced by `ahatBaseEm` and `ahatBasePE` on a word `w`. -/
noncomputable def ahatBaseSeq {α : Type*} [Fintype α]
    (Us : List (Set ℕ)) (w : List α) :
    Fin (w.length + 1) → Fin (7 + Fintype.card α + Us.length) → ℝ :=
  fun i c =>
    let tok : Option α := if h : i.val < w.length then some (w[i.val]'h) else none
    ahatBaseEm Us tok c + ahatBasePE α Us i.val (w.length + 1) c

/-- A transformer whose `tokenEm` and `pe` are `ahatBaseEm Us` and `ahatBasePE α Us` has
`inputSeq w = ahatBaseSeq Us w`. -/
theorem ahatBaseSeq_eq_inputSeq {α : Type*} [Fintype α]
    (Us : List (Set ℕ)) {s : ℕ} (T : Transformer α (7 + Fintype.card α + Us.length) s)
    (hem : T.tokenEm = ahatBaseEm Us) (hpe : T.pe = ahatBasePE α Us) (w : List α) :
    T.inputSeq w = ahatBaseSeq Us w := by
  funext i c
  simp [Transformer.inputSeq_eq_add, ahatBaseSeq, hem, hpe]

/-- Coordinate `0` of `ahatBaseSeq` is `1`. -/
theorem ahatBaseSeq_c0 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨0, by omega⟩ = 1 := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `1` of `ahatBaseSeq` is `(i.val : ℝ)`. -/
theorem ahatBaseSeq_c1 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨1, by omega⟩ = (i.val : ℝ) := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `2` of `ahatBaseSeq` is `-((i.val : ℝ) ^ 2)`. -/
theorem ahatBaseSeq_c2 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨2, by omega⟩ = -((i.val : ℝ) ^ 2) := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `3` of `ahatBaseSeq` is `((w.length + 1 : ℕ) : ℝ)⁻¹`. -/
theorem ahatBaseSeq_c3 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨3, by omega⟩ = ((w.length + 1 : ℕ) : ℝ)⁻¹ := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `4` of `ahatBaseSeq` is `1` at `EOS` (`i.val = w.length`) and `0` otherwise. -/
theorem ahatBaseSeq_c4 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨4, by omega⟩ = if i.val = w.length then 1 else 0 := by
  simp only [ahatBaseSeq, ahatBaseEm, ahatBasePE]
  split_ifs with h <;> simp <;> omega

/-- Coordinate `5` of `ahatBaseSeq` is `1` at `i = 0` and `0` otherwise. -/
theorem ahatBaseSeq_c5 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨5, by omega⟩ = if i.val = 0 then 1 else 0 := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `6` of `ahatBaseSeq` is `(i.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ))`. -/
theorem ahatBaseSeq_c6 {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) :
    ahatBaseSeq Us w i ⟨6, by omega⟩ = (i.val : ℝ) / (4 * ((w.length + 1 : ℕ) : ℝ)) := by
  simp [ahatBaseSeq, ahatBaseEm, ahatBasePE]

/-- Coordinate `7 + e a` of `ahatBaseSeq` is the indicator of letter `a` at position `i`. -/
theorem ahatBaseSeq_letter {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) (a : α) :
    let e := Fintype.equivFin α
    ahatBaseSeq Us w i ⟨7 + (e a).val, by omega⟩ =
      ahatBoolReal (∃ h : i.val < w.length, w[i.val]'h = a) := by
  intro e
  have hlt : (e a).val < Fintype.card α := (e a).isLt
  simp only [ahatBaseSeq, ahatBaseEm, ahatBasePE]
  have h1 : ¬ 7 + (e a).val = 4 := by omega
  have h2 : 7 ≤ 7 + (e a).val ∧ 7 + (e a).val < 7 + Fintype.card α := by omega
  have h3 : ¬ 7 + (e a).val = 0 := by omega
  have h4 : ¬ 7 + (e a).val = 1 := by omega
  have h5 : ¬ 7 + (e a).val = 2 := by omega
  have h6 : ¬ 7 + (e a).val = 3 := by omega
  have h7 : ¬ 7 + (e a).val = 5 := by omega
  have h8 : ¬ 7 + (e a).val = 6 := by omega
  have h9 : ¬ 7 + Fintype.card α ≤ 7 + (e a).val := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, ↓reduceDIte, add_zero,
    Nat.add_sub_cancel_left]
  by_cases hi : i.val < w.length
  · have hiff : (e (w[i.val]'hi)).val = (e a).val ↔ ∃ h : i.val < w.length, w[i.val]'h = a := by
      constructor
      · intro hv; exact ⟨hi, e.injective (Fin.ext hv)⟩
      · rintro ⟨_, hw⟩; rw [hw]
    by_cases hcond : (e (w[i.val]'hi)).val = (e a).val
    · rw [ahatBoolReal_pos (hiff.mp hcond)]
      simp [e, hi, hcond]
    · rw [ahatBoolReal_neg (mt hiff.mpr hcond)]
      simp [e, hi, hcond]
  · rw [ahatBoolReal_neg (fun ⟨h, _⟩ => hi h)]
    simp [hi]

/-- Coordinate `7 + card α + m` of `ahatBaseSeq` is the indicator of `i ∈ Us[m]`. -/
theorem ahatBaseSeq_mon {α : Type*} [Fintype α] (Us : List (Set ℕ))
    (w : List α) (i : Fin (w.length + 1)) (m : Fin Us.length) :
    ahatBaseSeq Us w i ⟨7 + Fintype.card α + m.val, by omega⟩ =
      ahatBoolReal (i.val ∈ Us[m]) := by
  simp only [ahatBaseSeq, ahatBaseEm, ahatBasePE]
  have h1 : ¬ 7 + Fintype.card α + m.val = 4 := by omega
  have h2 : ¬ (7 ≤ 7 + Fintype.card α + m.val ∧ 7 + Fintype.card α + m.val < 7 + Fintype.card α) :=
    by omega
  have h3 : ¬ 7 + Fintype.card α + m.val = 0 := by omega
  have h4 : ¬ 7 + Fintype.card α + m.val = 1 := by omega
  have h5 : ¬ 7 + Fintype.card α + m.val = 2 := by omega
  have h6 : ¬ 7 + Fintype.card α + m.val = 3 := by omega
  have h7 : ¬ 7 + Fintype.card α + m.val = 5 := by omega
  have h8 : ¬ 7 + Fintype.card α + m.val = 6 := by omega
  have h9 : 7 + Fintype.card α ≤ 7 + Fintype.card α + m.val := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte, ↓reduceDIte, zero_add]
  have hsub : 7 + Fintype.card α + m.val - (7 + Fintype.card α) = m.val := by omega
  apply ahatBoolReal_congr
  simp [hsub]

/-! ### Compositional AHAT feature-stack builder -/

/-- An AHAT layer stack from `d₀ := 7 + Fintype.card α + Us.length` to `dim` preserving all base
coordinates (via `baseIdx`) and `invI` (`if i = 0 then 0 else i⁻¹`, via `invIIdx`). -/
structure AHATBaseStack {α : Type*} [Fintype α] (Us : List (Set ℕ)) (dim : ℕ) where
  /-- The output dimension contains all `d₀` base coordinates plus `invI`. -/
  hdim : 7 + Fintype.card α + Us.length + 1 ≤ dim
  /-- Underlying mixed-masking layer stack. -/
  stack : LayerStack (7 + Fintype.card α + Us.length) dim
  /-- Coordinate embedding of the `d₀` base coordinates. -/
  baseIdx : Fin (7 + Fintype.card α + Us.length) → Fin dim
  /-- Exact numeric indices of `baseIdx`. -/
  baseIdx_val : ∀ c, (baseIdx c).val = c.val
  /-- Coordinate storing `if i = 0 then 0 else (i : ℝ)⁻¹`. -/
  invIIdx : Fin dim
  /-- Exact numeric index of `invIIdx`. -/
  invIIdx_val : invIIdx.val = 7 + Fintype.card α + Us.length
  /-- Preservation of base coordinates. -/
  preserves_base : ∀ (w : List α) (i : Fin (w.length + 1))
      (c : Fin (7 + Fintype.card α + Us.length)),
    stack.eval aha (ahatBaseSeq Us w) i (baseIdx c) = ahatBaseSeq Us w i c
  /-- Preservation of `invI`. -/
  preserves_invI : ∀ (w : List α) (i : Fin (w.length + 1)),
    stack.eval aha (ahatBaseSeq Us w) i invIIdx =
      if i.val = 0 then 0 else ((i.val : ℝ))⁻¹

/-- Output vector of `S` at position `i` on word `w`. -/
noncomputable def AHATBaseStack.out {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r)
    (w : List α) (i : Fin (w.length + 1)) : Fin r → ℝ :=
  S.stack.eval aha (ahatBaseSeq Us w) i

/-- Evaluation identity for `AHATBaseStack.out`. -/
theorem AHATBaseStack.out_eq_eval {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r)
    (w : List α) (i : Fin (w.length + 1)) :
    S.out w i = S.stack.eval aha (ahatBaseSeq Us w) i := by
  unfold out
  rfl

/-- `S.out` preserves every base coordinate via `S.baseIdx`. -/
theorem AHATBaseStack.out_baseIdx {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin (7 + Fintype.card α + Us.length)) :
    S.out w i (S.baseIdx c) = ahatBaseSeq Us w i c :=
  S.preserves_base w i c

/-- Initial 1-layer future-masked stack computing `invI` alongside all base coordinates. -/
def AHATBaseStack.init {α : Type*} [Fintype α]
    (Us : List (Set ℕ)) : AHATBaseStack (α := α) Us (7 + Fintype.card α + Us.length + 1) :=
  let d0 := 7 + Fintype.card α + Us.length
  let lay : AttentionLayer d0 (d0 + 1) :=
    { A := PiecewiseLinear.zero d0 d0
      B := PiecewiseLinear.zero d0 d0
      C := (PiecewiseLinear.fst d0 d0).prod
        ((PiecewiseLinear.proj ⟨5, by omega⟩).comp (PiecewiseLinear.snd d0 d0)) }
  { hdim := le_rfl
    stack := (LayerStack.nil d0).snoc lay .futureMasked
    baseIdx := Fin.castAdd 1
    baseIdx_val := fun _ => rfl
    invIIdx := Fin.natAdd d0 0
    invIIdx_val := by simp [d0]
    preserves_base := fun w i c => by
      simp only [LayerStack.eval_snoc, lay, AttentionLayer.eval_futureMasked, eval_prod, eval_fst,
        fstVec_appendVec, appendVec_castAdd]
      rfl
    preserves_invI := fun w i => by
      simp only [LayerStack.eval_snoc, lay, AttentionLayer.eval_futureMasked,
        eval_prod, eval_comp, eval_proj, eval_snd, sndVec_appendVec, appendVec_natAdd,
        AttentionLayer.score_eq_dot, eval_zero, dot_eq_sum]
      change ∑ j : Fin i.val, aha (fun _ : Fin i.val => ∑ _ : Fin d0, (0 : ℝ) * 0) j *
        ahatBaseSeq Us w ⟨j.val, j.isLt.trans i.isLt⟩ ⟨5, by omega⟩ = _
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte]
        exact Finset.sum_eq_zero fun (j : Fin i.val) _ => absurd j.isLt (by omega)
      · simp only [hi0, ↓reduceIte]
        simp_rw [aha_const, ahatBaseSeq_c5]
        let j0 : Fin i.val := ⟨0, Nat.pos_of_ne_zero hi0⟩
        rw [Finset.sum_eq_single j0]
        · simp [j0, one_div]
        · intro j _ hjj
          have hne : j.val ≠ 0 := fun h => hjj (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ j0)).elim }

/-- Append `m` new coordinates computed by a pure `PiecewiseLinear` map `f` of the current vector
using one unmasked uniform attention layer. -/
def AHATBaseStack.appendPL {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r) {m : ℕ} (f : PiecewiseLinear r m) :
    AHATBaseStack (α := α) Us (r + m) :=
  let lay : AttentionLayer r (r + m) :=
    { A := PiecewiseLinear.zero r r
      B := PiecewiseLinear.zero r r
      C := (PiecewiseLinear.fst r r).prod (f.comp (PiecewiseLinear.fst r r)) }
  { hdim := le_trans S.hdim (Nat.le_add_right _ _)
    stack := S.stack.snoc lay .unmasked
    baseIdx := fun c => Fin.castAdd m (S.baseIdx c)
    baseIdx_val := fun c => S.baseIdx_val c
    invIIdx := Fin.castAdd m S.invIIdx
    invIIdx_val := S.invIIdx_val
    preserves_base := fun w i c => by
      simpa [lay, AttentionLayer.eval_unmasked] using S.preserves_base w i c
    preserves_invI := fun w i => by
      simpa [lay, AttentionLayer.eval_unmasked] using S.preserves_invI w i }

/-- Old coordinates are preserved by `AHATBaseStack.appendPL`. -/
theorem AHATBaseStack.out_appendPL_old {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r) {m : ℕ}
    (f : PiecewiseLinear r m) (w : List α) (i : Fin (w.length + 1)) (c : Fin r) :
    (S.appendPL f).out w i (Fin.castAdd m c) = S.out w i c := by
  simp [AHATBaseStack.out, AHATBaseStack.appendPL, AttentionLayer.eval_unmasked]

/-- New coordinates of `AHATBaseStack.appendPL` equal `f.eval (S.out w i)`. -/
theorem AHATBaseStack.out_appendPL_new {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r) {m : ℕ}
    (f : PiecewiseLinear r m) (w : List α) (i : Fin (w.length + 1)) (c : Fin m) :
    (S.appendPL f).out w i (Fin.natAdd r c) = f.eval (S.out w i) c := by
  simp [AHATBaseStack.out, AHATBaseStack.appendPL, AttentionLayer.eval_unmasked]

/-- Append one attention layer (with mask `mode`) preserving all old coordinates and appending `m`
new coordinates computed by `Cnew (x_i, attn_i)`. -/
def AHATBaseStack.appendAttn {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r) (mode : MaskMode) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m) :
    AHATBaseStack (α := α) Us (r + m) :=
  let lay : AttentionLayer r (r + m) :=
    { A := A
      B := B
      C := (PiecewiseLinear.fst r r).prod Cnew }
  { hdim := le_trans S.hdim (Nat.le_add_right _ _)
    stack := S.stack.snoc lay mode
    baseIdx := fun c => Fin.castAdd m (S.baseIdx c)
    baseIdx_val := fun c => S.baseIdx_val c
    invIIdx := Fin.castAdd m S.invIIdx
    invIIdx_val := S.invIIdx_val
    preserves_base := fun w i c => by
      cases mode with
      | unmasked => simpa [lay, AttentionLayer.eval_unmasked] using S.preserves_base w i c
      | futureMasked => simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_base w i c
    preserves_invI := fun w i => by
      cases mode with
      | unmasked => simpa [lay, AttentionLayer.eval_unmasked] using S.preserves_invI w i
      | futureMasked => simpa [lay, AttentionLayer.eval_futureMasked] using S.preserves_invI w i }

/-- Old coordinates are preserved by `AHATBaseStack.appendAttn`. -/
theorem AHATBaseStack.out_appendAttn_old {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r) (mode : MaskMode) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin r) :
    (S.appendAttn mode A B Cnew).out w i (Fin.castAdd m c) = S.out w i c := by
  cases mode with
  | unmasked => simp [AHATBaseStack.out, AHATBaseStack.appendAttn, AttentionLayer.eval_unmasked]
  | futureMasked =>
    simp [AHATBaseStack.out, AHATBaseStack.appendAttn, AttentionLayer.eval_futureMasked]

/-- New coordinates of an unmasked `AHATBaseStack.appendAttn`. -/
theorem AHATBaseStack.out_appendAttn_unmasked_new {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin m) :
    (S.appendAttn .unmasked A B Cnew).out w i (Fin.natAdd r c) =
      Cnew.eval (appendVec (S.out w i)
        (fun k => ∑ j : Fin (w.length + 1),
          aha (fun j' => dot (A.eval (S.out w i)) (B.eval (S.out w j'))) j *
            S.out w j k)) c := by
  simp [AHATBaseStack.out, AHATBaseStack.appendAttn, AttentionLayer.eval_unmasked,
    AttentionLayer.score_eq_dot]

/-- New coordinates of a future-masked `AHATBaseStack.appendAttn`. -/
theorem AHATBaseStack.out_appendAttn_futureMasked_new {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r) {m : ℕ}
    (A B : PiecewiseLinear r r) (Cnew : PiecewiseLinear (r + r) m)
    (w : List α) (i : Fin (w.length + 1)) (c : Fin m) :
    (S.appendAttn .futureMasked A B Cnew).out w i (Fin.natAdd r c) =
      Cnew.eval (appendVec (S.out w i)
        (fun k => ∑ j : Fin i.val,
          aha (fun j' : Fin i.val => dot (A.eval (S.out w i))
            (B.eval (S.out w ⟨j'.val, j'.isLt.trans i.isLt⟩))) j *
            S.out w ⟨j.val, j.isLt.trans i.isLt⟩ k)) c := by
  simp [AHATBaseStack.out, AHATBaseStack.appendAttn, AttentionLayer.eval_futureMasked,
    AttentionLayer.score_eq_dot]

/-- Quadratic lookup strict maximum: `2 * (scale * t) * j + scale * (-j^2)` attains its unique
strict maximum at `j = t` whenever `0 < scale`. -/
theorem quad_strict_max {n : ℕ} (t : Fin (n + 1)) {scale : ℝ} (hscale : 0 < scale)
    (j : Fin (n + 1)) (hj : j ≠ t) :
    2 * (scale * (t.val : ℝ)) * (j.val : ℝ) + scale * -((j.val : ℝ) ^ 2) <
    2 * (scale * (t.val : ℝ)) * (t.val : ℝ) + scale * -((t.val : ℝ) ^ 2) := by
  have hne : (j.val : ℝ) ≠ (t.val : ℝ) := fun h => hj (Fin.ext (by exact_mod_cast h))
  have hsq : 0 < ((j.val : ℝ) - (t.val : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hmul : 0 < scale * ((j.val : ℝ) - (t.val : ℝ)) ^ 2 := mul_pos hscale hsq
  linarith

/-! ### Counting and unary-predicate lookup gadgets on `AHATBaseStack` -/

private lemma sum_fin_eq_zero_add_one {m : ℕ} (hm : 1 < m) (f : Fin m → ℝ)
    (h0 : ∀ t : Fin m, t.val ≠ 0 → t.val ≠ 1 → f t = 0) :
    (∑ t : Fin m, f t) = f ⟨0, by omega⟩ + f ⟨1, hm⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, hm⟩})
    (fun t _ ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact h0 t (fun h => ht.1 (Fin.ext h)) (fun h => ht.2 (Fin.ext h)))]
  rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]

/-- Strict-left count and unary-predicate lookup gadget: given a coordinate `cPhi` storing
`ahatBoolReal (P w i)`, append coordinates storing `cnt(i) = #{j < i | P w j}`, `-cnt(i)^2`, and
`ahatBoolReal (cnt(i) ∈ Us[m])` for every `m : Fin Us.length`. -/
theorem append_leftCount_lookup {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r)
    (P : (w : List α) → Fin (w.length + 1) → Prop)
    (cPhi : Fin r) (hcPhi : ∀ w i, S.out w i cPhi = ahatBoolReal (P w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r')
      (cCnt cCntSq : Fin r') (cMonCnt : Fin Us.length → Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cCnt = by
        classical
        exact ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ)) ∧
      (∀ w i, S'.out w i cCntSq = by
        classical
        exact -(((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ) ^ 2)) ∧
      (∀ w i (m : Fin Us.length), S'.out w i (cMonCnt m) = by
        classical
        exact ahatBoolReal
          ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card ∈ Us[m])) := by
  classical
  -- Layer 1: future-masked uniform average of `cPhi` gives `avgL(i) = cnt(i) / i` (`0` at `i = 0`).
  let S1 := S.appendAttn .futureMasked (PiecewiseLinear.zero r r) (PiecewiseLinear.zero r r)
    ((PiecewiseLinear.proj cPhi).comp (PiecewiseLinear.snd r r))
  have hS1_old : ∀ w i c, S1.out w i (Fin.castAdd 1 c) = S.out w i c :=
    fun w i c => S.out_appendAttn_old .futureMasked _ _ _ w i c
  have hS1_avg : ∀ w i, S1.out w i (Fin.natAdd r 0) =
      if i.val = 0 then 0
      else ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ) /
        (i.val : ℝ) := by
    intro w i
    rw [S.out_appendAttn_futureMasked_new]
    simp only [eval_comp, eval_proj, eval_snd, sndVec_appendVec, eval_zero, dot_eq_sum]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      exact Finset.sum_eq_zero fun (j : Fin i.val) _ => absurd j.isLt (by omega)
    · simp only [hi0, ↓reduceIte]
      simp_rw [aha_const, hcPhi, ahatBoolReal_eq_ite, ← Finset.mul_sum]
      have hsum_card : (∑ j : Fin i.val,
            if P w ⟨j.val, j.isLt.trans i.isLt⟩ then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun j _ => (⟨j.val, j.isLt.trans i.isLt⟩ : Fin (w.length + 1)))
          (fun j hj => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j hj => ⟨⟨j.val, Fin.lt_def.mp (Finset.mem_filter.mp hj).2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
      rw [hsum_card, one_div, mul_comm, div_eq_mul_inv]
  -- Layer 2: unmasked quadratic lookup attending exclusively to `j₀ = cnt(i)`.
  let r1 := r + 1
  let idxPos : Fin r1 := S1.baseIdx ⟨1, by omega⟩
  let idxPosSq : Fin r1 := S1.baseIdx ⟨2, by omega⟩
  let idxZero : Fin r1 := S1.baseIdx ⟨5, by omega⟩
  let idxInvI : Fin r1 := S1.invIIdx
  let idxAvg : Fin r1 := Fin.natAdd r 0
  let idxMon (m : Fin Us.length) : Fin r1 := S1.baseIdx ⟨7 + Fintype.card α + m.val, by omega⟩
  let A2 : PiecewiseLinear r1 r1 := ofLinear fun row col =>
    if row.val = 0 then (if col = idxAvg then 2 else 0)
    else if row.val = 1 then (if col = idxInvI then 1 else if col = idxZero then 1 else 0)
    else 0
  let B2 : PiecewiseLinear r1 r1 := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos then 1 else 0)
    else if row.val = 1 then (if col = idxPosSq then 1 else 0)
    else 0
  let C2 : PiecewiseLinear (r1 + r1) (2 + Us.length) :=
    (ofLinear fun row col =>
      if h0 : row.val = 0 then (if col = idxPos then 1 else 0)
      else if h1 : row.val = 1 then (if col = idxPosSq then 1 else 0)
      else if col = idxMon ⟨row.val - 2, by omega⟩ then 1 else 0).comp (PiecewiseLinear.snd r1 r1)
  let S2 := S1.appendAttn .unmasked A2 B2 C2
  let r2 := r1 + (2 + Us.length)
  let eOld : Fin r → Fin r2 := fun c => Fin.castAdd (2 + Us.length) (Fin.castAdd 1 c)
  let cCnt : Fin r2 := Fin.natAdd r1 ⟨0, by omega⟩
  let cCntSq : Fin r2 := Fin.natAdd r1 ⟨1, by omega⟩
  let cMonCnt (m : Fin Us.length) : Fin r2 := Fin.natAdd r1 ⟨2 + m.val, by omega⟩
  have hS2_old : ∀ w i c, S2.out w i (eOld c) = S.out w i c := fun w i c =>
    (S1.out_appendAttn_old .unmasked A2 B2 C2 w i (Fin.castAdd 1 c)).trans (hS1_old w i c)
  have hS2_lookup : ∀ w i (k : Fin (2 + Us.length)),
      let cnt := (Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card
      have hcnt_le : cnt ≤ w.length := by
        have hsub : (Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j) ⊆
            Finset.univ.filter (fun j : Fin (w.length + 1) => j.val < i.val) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Fin.lt_def.mp hj.1
        have hlt : (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < i.val).card ≤
            i.val := by
          have hinj : (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < i.val).card ≤
              (Finset.range i.val).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
          simpa using hinj
        exact (Finset.card_le_card hsub).trans (hlt.trans (Nat.le_of_lt_succ i.isLt))
      let j0 : Fin (w.length + 1) := ⟨cnt, Nat.lt_succ_of_le hcnt_le⟩
      S2.out w i (Fin.natAdd r1 k) =
        if h0 : k.val = 0 then S1.out w j0 idxPos
        else if h1 : k.val = 1 then S1.out w j0 idxPosSq
        else S1.out w j0 (idxMon ⟨k.val - 2, by omega⟩) := by
    intro w i k cnt hcnt_le j0
    have hr1_ge2 : 2 ≤ r1 := by have := S1.hdim; omega
    let sc (j : Fin (w.length + 1)) : ℝ :=
      dot (A2.eval (S1.out w i)) (B2.eval (S1.out w j))
    have hsc_eq : ∀ j : Fin (w.length + 1),
        sc j = (2 * S1.out w i idxAvg) * (j.val : ℝ) +
          (S1.out w i idxInvI + S1.out w i idxZero) * -((j.val : ℝ) ^ 2) := by
      intro j
      dsimp only [sc, dot_eq_sum]
      have hsum : (∑ t : Fin r1, A2.eval (S1.out w i) t * B2.eval (S1.out w j) t) =
          A2.eval (S1.out w i) ⟨0, by omega⟩ * B2.eval (S1.out w j) ⟨0, by omega⟩ +
          A2.eval (S1.out w i) ⟨1, by omega⟩ * B2.eval (S1.out w j) ⟨1, by omega⟩ := by
        rw [sum_fin_eq_zero_add_one (by omega) _ (fun t hv0 hv1 => by
          simp only [A2, eval_ofLinear, hv0, hv1, ↓reduceIte, zero_mul, Finset.sum_const_zero])]
      rw [hsum]
      have hA0 : A2.eval (S1.out w i) ⟨0, by omega⟩ = 2 * S1.out w i idxAvg := by
        simp only [A2, eval_ofLinear, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
      have hA1 : A2.eval (S1.out w i) ⟨1, by omega⟩ =
          S1.out w i idxInvI + S1.out w i idxZero := by
        have hne : idxInvI ≠ idxZero := by
          intro h
          have hv := congrArg Fin.val h
          rw [S1.invIIdx_val, S1.baseIdx_val] at hv
          omega
        simp only [A2, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_add idxInvI idxZero hne
          (fun col _ hc => by simp [hc.1, hc.2]) (fun h => (h (Finset.mem_univ _)).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [hne.symm]
      have hB0 : B2.eval (S1.out w j) ⟨0, by omega⟩ = (j.val : ℝ) := by
        have hp := S1.preserves_base w j ⟨1, by omega⟩
        rw [ahatBaseSeq_c1] at hp
        simp only [B2, eval_ofLinear, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        exact hp
      have hB1 : B2.eval (S1.out w j) ⟨1, by omega⟩ = -((j.val : ℝ) ^ 2) := by
        have hp := S1.preserves_base w j ⟨2, by omega⟩
        rw [ahatBaseSeq_c2] at hp
        simp only [B2, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        exact hp
      rw [hA0, hA1, hB0, hB1]
    have huniq : ∀ j : Fin (w.length + 1), j ≠ j0 → sc j < sc j0 := by
      intro j hj
      rw [hsc_eq j, hsc_eq j0]
      have hinv := S1.preserves_invI w i
      have hzr := S1.preserves_base w i ⟨5, by omega⟩
      rw [ahatBaseSeq_c5] at hzr
      have havg := hS1_avg w i
      change S1.out w i idxInvI = _ at hinv
      change S1.out w i idxZero = _ at hzr
      change S1.out w i idxAvg = _ at havg
      rw [hinv, hzr, havg]
      by_cases hi0 : i.val = 0
      · have hcnt0 : cnt = 0 := by
          dsimp only [cnt]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j' _ hlt; have := Fin.lt_def.mp hlt.1; omega
        simp only [hi0, ↓reduceIte, zero_add, mul_zero]
        have hj0_val : (j0.val : ℝ) = 0 := by simp [j0, hcnt0]
        have hq := quad_strict_max j0 (scale := 1) zero_lt_one j hj
        simpa [hj0_val] using hq
      · simp only [hi0, ↓reduceIte, add_zero]
        have hpos : (0 : ℝ) < ((i.val : ℝ))⁻¹ :=
          inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hi0)
        have hq := quad_strict_max j0 hpos j hj
        have hdiv : ((cnt : ℝ) / (i.val : ℝ)) = ((i.val : ℝ))⁻¹ * (j0.val : ℝ) := by
          simp [j0, div_eq_inv_mul]
        rw [hdiv]
        exact hq
    rw [S1.out_appendAttn_unmasked_new]
    change (C2.eval (appendVec (S1.out w i)
        (fun c => ∑ j : Fin (w.length + 1), aha sc j * S1.out w j c))) k = _
    rw [sum_aha_smul_unique sc (S1.out w) j0 huniq]
    simp only [C2, eval_comp, eval_snd, sndVec_appendVec, eval_ofLinear]
    split_ifs with h0 h1 <;>
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨r2, S2, eOld, cCnt, cCntSq, cMonCnt, hS2_old, ?_, ?_, ?_⟩
  · intro w i
    have h := hS2_lookup w i ⟨0, by omega⟩
    simp only [↓reduceDIte] at h
    rw [show S2.out w i cCnt = _ from h,
      show S1.out w _ idxPos = ahatBaseSeq Us w _ ⟨1, by omega⟩ from
        S1.preserves_base w _ ⟨1, by omega⟩,
      ahatBaseSeq_c1]
  · intro w i
    have h := hS2_lookup w i ⟨1, by omega⟩
    simp only [Nat.one_ne_zero, ↓reduceDIte] at h
    rw [show S2.out w i cCntSq = _ from h,
      show S1.out w _ idxPosSq = ahatBaseSeq Us w _ ⟨2, by omega⟩ from
        S1.preserves_base w _ ⟨2, by omega⟩,
      ahatBaseSeq_c2]
  · intro w i m
    have h := hS2_lookup w i ⟨2 + m.val, by omega⟩
    have h0 : ¬ 2 + m.val = 0 := by omega
    have h1 : ¬ 2 + m.val = 1 := by omega
    simp only [h0, h1, ↓reduceDIte] at h
    have hsub : 2 + m.val - 2 = m.val := by omega
    have hm : (⟨2 + m.val - 2, by omega⟩ : Fin Us.length) = m := Fin.ext hsub
    rw [hm] at h
    rw [show S2.out w i (cMonCnt m) = _ from h,
      show S1.out w _ (idxMon m) = ahatBaseSeq Us w _ ⟨7 + Fintype.card α + m.val, by omega⟩ from
        S1.preserves_base w _ ⟨7 + Fintype.card α + m.val, by omega⟩,
      ahatBaseSeq_mon]

/-- Strict-right count gadget: given a coordinate `cPhi` storing `ahatBoolReal (P w i)`, append a
coordinate storing `(#{j > i | P w j} : ℝ)`. -/
theorem append_rightCount {α : Type*} [Fintype α]
    {Us : List (Set ℕ)} {r : ℕ} (S : AHATBaseStack (α := α) Us r)
    (P : (w : List α) → Fin (w.length + 1) → Prop)
    (cPhi : Fin r) (hcPhi : ∀ w i, S.out w i cPhi = ahatBoolReal (P w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cRCnt : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cRCnt = by
        classical
        exact ((Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j).card : ℝ)) := by
  classical
  -- Step 1: Compute `cnt_L(P, i)` via `append_leftCount_lookup`.
  obtain ⟨r1, S1, e1, cLCnt, _, _, hS1_old, hS1_L, _, _⟩ := append_leftCount_lookup S P cPhi hcPhi
  -- Step 2: Compute `v_word(j) := ReLU(v_φ(j) - isEOS(j))` = `1_{j < n ∧ P w j}` via pure PL.
  let idxEOS1 : Fin r1 := S1.baseIdx ⟨4, by omega⟩
  let fWord : PiecewiseLinear r1 1 :=
    ((PiecewiseLinear.proj (e1 cPhi)).add ((PiecewiseLinear.proj idxEOS1).smul (-1))).reluAll
  let S2 := S1.appendPL fWord
  let r2 := r1 + 1
  -- Step 3: Unmasked uniform average of `v_word` gives `#{j < n | P w j} / (n + 1)` everywhere.
  let S3 := S2.appendAttn .unmasked (PiecewiseLinear.zero r2 r2) (PiecewiseLinear.zero r2 r2)
    ((PiecewiseLinear.proj (Fin.natAdd r1 0)).comp (PiecewiseLinear.snd r2 r2))
  let r3 := r2 + 1
  -- Step 4: Unmasked attention attending to `isEOS` broadcasts `v_φ(EOS)` everywhere.
  let idxEOS3 : Fin r3 := S3.baseIdx ⟨4, by omega⟩
  let idxOne3 : Fin r3 := S3.baseIdx ⟨0, by omega⟩
  let cPhi3 : Fin r3 := Fin.castAdd 1 (Fin.castAdd 1 (e1 cPhi))
  let A4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 ∧ col = idxOne3 then 1 else 0
  let B4 : PiecewiseLinear r3 r3 := ofLinear fun row col =>
    if row.val = 0 ∧ col = idxEOS3 then 1 else 0
  let S4 := S3.appendAttn .unmasked A4 B4
    ((PiecewiseLinear.proj cPhi3).comp (PiecewiseLinear.snd r3 r3))
  let r4 := r3 + 1
  -- Step 5: Unmasked quadratic lookup `2 * avgWord * j - invN * j^2` attends to `#{j < n | P w j}`.
  let idxPos4 : Fin r4 := S4.baseIdx ⟨1, by omega⟩
  let idxPosSq4 : Fin r4 := S4.baseIdx ⟨2, by omega⟩
  let idxInvN4 : Fin r4 := S4.baseIdx ⟨3, by omega⟩
  let idxAvgW4 : Fin r4 := Fin.castAdd 1 (Fin.natAdd r2 0)
  let idxPhiEOS4 : Fin r4 := Fin.natAdd r3 0
  let idxPhi4 : Fin r4 := Fin.castAdd 1 cPhi3
  let idxLCnt4 : Fin r4 := Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 cLCnt))
  let A5 : PiecewiseLinear r4 r4 := ofLinear fun row col =>
    if row.val = 0 then (if col = idxAvgW4 then 2 else 0)
    else if row.val = 1 then (if col = idxInvN4 then 1 else 0)
    else 0
  let B5 : PiecewiseLinear r4 r4 := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos4 then 1 else 0)
    else if row.val = 1 then (if col = idxPosSq4 then 1 else 0)
    else 0
  let C5 : PiecewiseLinear (r4 + r4) 1 :=
    (((PiecewiseLinear.proj idxPos4).comp (PiecewiseLinear.snd r4 r4)).add
      ((PiecewiseLinear.proj idxPhiEOS4).comp (PiecewiseLinear.fst r4 r4))).add
    ((((PiecewiseLinear.proj idxLCnt4).comp (PiecewiseLinear.fst r4 r4)).add
      ((PiecewiseLinear.proj idxPhi4).comp (PiecewiseLinear.fst r4 r4))).smul (-1))
  let S5 := S4.appendAttn .unmasked A5 B5 C5
  let r5 := r4 + 1
  let eOld : Fin r → Fin r5 := fun c =>
    Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd 1 (e1 c))))
  refine ⟨r5, S5, eOld, Fin.natAdd r4 0, ?_, ?_⟩
  · intro w i c
    rw [S4.out_appendAttn_old, S3.out_appendAttn_old, S2.out_appendAttn_old,
      S1.out_appendPL_old, hS1_old]
  · intro w i
    have hS2_word : ∀ j : Fin (w.length + 1),
        S2.out w j (Fin.natAdd r1 0) = if j.val < w.length ∧ P w j then 1 else 0 := by
      intro j
      rw [S1.out_appendPL_new]
      simp only [fWord, eval_reluAll, eval_add, eval_proj, eval_smul, neg_one_mul, hS1_old, hcPhi,
        ahatBoolReal_eq_ite]
      have heos : S1.out w j idxEOS1 = if j.val = w.length then 1 else 0 := by
        rw [show S1.out w j idxEOS1 = ahatBaseSeq Us w j ⟨4, by omega⟩ from
          S1.preserves_base w j ⟨4, by omega⟩, ahatBaseSeq_c4]
      rw [heos]
      by_cases hlt : j.val < w.length
      · have hne : j.val ≠ w.length := ne_of_lt hlt
        simp only [hlt, hne, ↓reduceIte, true_and]
        by_cases hp : P w j <;> simp [hp]
      · have heq : j.val = w.length := by omega
        simp only [heq, ↓reduceIte]
        by_cases hp : P w j <;> simp [hp]
    let cntWord :=
      (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < w.length ∧ P w j).card
    have hS3_avg : ∀ j : Fin (w.length + 1),
        S3.out w j (Fin.natAdd r2 0) = (cntWord : ℝ) / ((w.length + 1 : ℕ) : ℝ) := by
      intro j
      dsimp only [S3, r2]
      rw [S2.out_appendAttn_unmasked_new]
      simp only [eval_comp, eval_proj, eval_snd, sndVec_appendVec, eval_zero, dot_eq_sum,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      simp_rw [aha_const, hS2_word, ← Finset.mul_sum, Finset.sum_boole]
      simp [cntWord, div_eq_inv_mul]
    have hS4_eos : ∀ j : Fin (w.length + 1),
        S4.out w j idxPhiEOS4 = if P w (Fin.last w.length) then 1 else 0 := by
      intro j
      let sc4 (k : Fin (w.length + 1)) : ℝ := dot (A4.eval (S3.out w j)) (B4.eval (S3.out w k))
      have hsc4 : ∀ k : Fin (w.length + 1), sc4 k = if k = Fin.last w.length then 1 else 0 := by
        intro k
        dsimp only [sc4, dot_eq_sum]
        have hr3_pos : 0 < r3 := by have := S3.hdim; omega
        rw [Finset.sum_eq_single (⟨0, hr3_pos⟩ : Fin r3)]
        · have hA : A4.eval (S3.out w j) ⟨0, hr3_pos⟩ = 1 := by
            have h0 := S3.preserves_base w j ⟨0, by omega⟩
            rw [ahatBaseSeq_c0] at h0
            simp only [A4, eval_ofLinear, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            exact h0
          have hB : B4.eval (S3.out w k) ⟨0, hr3_pos⟩ =
              if k = Fin.last w.length then 1 else 0 := by
            have h4 := S3.preserves_base w k ⟨4, by omega⟩
            rw [ahatBaseSeq_c4] at h4
            have hiff : k.val = w.length ↔ k = Fin.last w.length :=
              ⟨fun hv => Fin.ext hv, fun heq => by rw [heq]; rfl⟩
            simp only [B4, eval_ofLinear, true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            simpa [AHATBaseStack.out, idxEOS3, hiff] using h4
          rw [hA, hB, one_mul]
        · intro t _ ht
          have hv : t.val ≠ 0 := fun h => ht (Fin.ext h)
          simp only [A4, eval_ofLinear, hv, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have huniq4 : ∀ k : Fin (w.length + 1),
          k ≠ Fin.last w.length → sc4 k < sc4 (Fin.last w.length) :=
        fun k hk => by simp [hsc4, hk]
      dsimp only [idxPhiEOS4]
      rw [S3.out_appendAttn_unmasked_new]
      change ((((proj cPhi3).comp (snd r3 r3)).eval
        (appendVec (S3.out w j) (fun c => ∑ k, aha sc4 k * S3.out w k c)))) 0 = _
      rw [sum_aha_smul_unique sc4 (S3.out w) (Fin.last w.length) huniq4]
      simp only [eval_comp, eval_proj, eval_snd, sndVec_appendVec, cPhi3]
      rw [S2.out_appendAttn_old, S1.out_appendPL_old, hS1_old, hcPhi, ahatBoolReal_eq_ite]
    -- Evaluate Layer 5 at position `i`.
    have hcntWord_le : cntWord ≤ w.length := by
      have hsub : (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < w.length ∧ P w j) ⊆
          Finset.univ.filter (fun j : Fin (w.length + 1) => j.val < w.length) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
      have hle : (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < w.length).card ≤
          (Finset.range w.length).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h => Fin.ext h)
      exact (Finset.card_le_card hsub).trans (by simpa using hle)
    let jW : Fin (w.length + 1) := ⟨cntWord, Nat.lt_succ_of_le hcntWord_le⟩
    let sc5 (j : Fin (w.length + 1)) : ℝ := dot (A5.eval (S4.out w i)) (B5.eval (S4.out w j))
    have hsc5 : ∀ j : Fin (w.length + 1),
        sc5 j = (2 * ((cntWord : ℝ) / ((w.length + 1 : ℕ) : ℝ))) * (j.val : ℝ) +
          ((w.length + 1 : ℕ) : ℝ)⁻¹ * -((j.val : ℝ) ^ 2) := by
      intro j
      dsimp only [sc5, dot_eq_sum]
      have hr4_ge2 : 2 ≤ r4 := by have := S4.hdim; omega
      have hsum : (∑ t : Fin r4, A5.eval (S4.out w i) t * B5.eval (S4.out w j) t) =
          A5.eval (S4.out w i) ⟨0, by omega⟩ * B5.eval (S4.out w j) ⟨0, by omega⟩ +
          A5.eval (S4.out w i) ⟨1, by omega⟩ * B5.eval (S4.out w j) ⟨1, by omega⟩ := by
        rw [sum_fin_eq_zero_add_one (by omega) _ (fun t hv0 hv1 => by
          simp only [A5, eval_ofLinear, hv0, hv1, ↓reduceIte, zero_mul, Finset.sum_const_zero])]
      rw [hsum]
      have hA0 : A5.eval (S4.out w i) ⟨0, by omega⟩ =
          2 * ((cntWord : ℝ) / ((w.length + 1 : ℕ) : ℝ)) := by
        simp only [A5, eval_ofLinear, ↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        dsimp only [idxAvgW4]
        rw [S3.out_appendAttn_old, hS3_avg]
      have hA1 : A5.eval (S4.out w i) ⟨1, by omega⟩ = ((w.length + 1 : ℕ) : ℝ)⁻¹ := by
        have h3 := S4.preserves_base w i ⟨3, by omega⟩
        rw [ahatBaseSeq_c3] at h3
        simp only [A5, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        exact h3
      have hB0 : B5.eval (S4.out w j) ⟨0, by omega⟩ = (j.val : ℝ) := by
        have h1 := S4.preserves_base w j ⟨1, by omega⟩
        rw [ahatBaseSeq_c1] at h1
        simp only [B5, eval_ofLinear, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ]
        exact h1
      have hB1 : B5.eval (S4.out w j) ⟨1, by omega⟩ = -((j.val : ℝ) ^ 2) := by
        have h2 := S4.preserves_base w j ⟨2, by omega⟩
        rw [ahatBaseSeq_c2] at h2
        simp only [B5, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ]
        exact h2
      rw [hA0, hA1, hB0, hB1]
    have huniq5 : ∀ j : Fin (w.length + 1), j ≠ jW → sc5 j < sc5 jW := fun j hj => by
      rw [hsc5 j, hsc5 jW]
      have hpos : (0 : ℝ) < ((w.length + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hq := quad_strict_max jW hpos j hj
      have hdiv : (cntWord : ℝ) / ((w.length + 1 : ℕ) : ℝ) =
          ((w.length + 1 : ℕ) : ℝ)⁻¹ * (jW.val : ℝ) := by
        rw [div_eq_inv_mul]
      rw [hdiv]
      exact hq
    rw [S4.out_appendAttn_unmasked_new]
    change (C5.eval (appendVec (S4.out w i)
      (fun c => ∑ j, aha sc5 j * S4.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc5 (S4.out w) jW huniq5]
    simp only [C5, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, neg_one_mul]
    have hjW_pos : S4.out w jW idxPos4 = (cntWord : ℝ) := by
      have h1 := S4.preserves_base w jW ⟨1, by omega⟩
      rw [ahatBaseSeq_c1] at h1
      simpa [idxPos4, jW, AHATBaseStack.out] using h1
    have hphi_i : S4.out w i idxPhi4 = if P w i then 1 else 0 := by
      dsimp only [idxPhi4, cPhi3]
      rw [S3.out_appendAttn_old, S2.out_appendAttn_old, S1.out_appendPL_old, hS1_old, hcPhi,
        ahatBoolReal_eq_ite]
    have hL_i : S4.out w i idxLCnt4 =
        ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ) := by
      dsimp only [idxLCnt4]
      rw [S3.out_appendAttn_old, S2.out_appendAttn_old, S1.out_appendPL_old, hS1_L]
    rw [hjW_pos, hS4_eos, hphi_i, hL_i]
    have htot1 :
        (Finset.univ.filter fun j : Fin (w.length + 1) => P w j).card =
          cntWord + (if P w (Fin.last w.length) then 1 else 0) := by
      have hunion : (Finset.univ.filter fun j : Fin (w.length + 1) => P w j) =
          (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < w.length ∧ P w j) ∪
          (Finset.univ.filter fun j : Fin (w.length + 1) => j = Fin.last w.length ∧ P w j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hp
          by_cases hlt : j.val < w.length
          · exact Or.inl ⟨hlt, hp⟩
          · exact Or.inr ⟨Fin.ext (by rw [Fin.val_last]; omega), hp⟩
        · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
      have hdisj : Disjoint
          (Finset.univ.filter fun j : Fin (w.length + 1) => j.val < w.length ∧ P w j)
          (Finset.univ.filter fun j : Fin (w.length + 1) => j = Fin.last w.length ∧ P w j) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2.1
        have h2 := congrArg Fin.val (Finset.mem_filter.mp hj2).2.1
        rw [Fin.val_last] at h2; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      by_cases hp : P w (Fin.last w.length)
      · have heq : (Finset.univ.filter fun j : Fin (w.length + 1) =>
            j = Fin.last w.length ∧ P w j) = {Fin.last w.length} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
        simp [heq, hp]
      · have heq : (Finset.univ.filter fun j : Fin (w.length + 1) =>
            j = Fin.last w.length ∧ P w j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; exact hp
        simp [heq, hp]
    have htot2 :
        (Finset.univ.filter fun j : Fin (w.length + 1) => P w j).card =
          (Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card +
          (if P w i then 1 else 0) +
          (Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j).card := by
      have hunion : (Finset.univ.filter fun j : Fin (w.length + 1) => P w j) =
          ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j) ∪
           (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j)) ∪
           (Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hp
          rcases lt_trichotomy j i with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨hlt, hp⟩)
          · exact Or.inl (Or.inr ⟨rfl, hp⟩)
          · exact Or.inr ⟨hgt, hp⟩
        · rintro ((⟨_, hp⟩ | ⟨_, hp⟩) | ⟨_, hp⟩) <;> exact hp
      have hd1 : Disjoint
          (Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j)
          (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2.1
        have h2 := (Finset.mem_filter.mp hj2).2.1
        rw [h2] at h1; exact lt_irrefl _ h1
      have hd2 : Disjoint
          ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j) ∪
           (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j))
          (Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have hgt := (Finset.mem_filter.mp hj2).2.1
        rcases Finset.mem_union.mp hj1 with h1 | h2
        · exact lt_asymm (Finset.mem_filter.mp h1).2.1 hgt
        · rw [(Finset.mem_filter.mp h2).2.1] at hgt; exact lt_irrefl _ hgt
      rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      have hi_card : (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j).card =
          if P w i then 1 else 0 := by
        by_cases hp : P w i
        · have heq : (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hp⟩⟩
          simp [heq, hp]
        · have heq : (Finset.univ.filter fun j : Fin (w.length + 1) => j = i ∧ P w j) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]; rintro rfl; exact hp
          simp [heq, hp]
      rw [hi_card]
    have hnat : cntWord + (if P w (Fin.last w.length) then 1 else 0) =
        (Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card +
        (if P w i then 1 else 0) +
        (Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j).card :=
      htot1.symm.trans htot2
    have hreal : (cntWord : ℝ) + (if P w (Fin.last w.length) then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin (w.length + 1) => j < i ∧ P w j).card : ℝ) +
        (if P w i then (1 : ℝ) else 0) +
        ((Finset.univ.filter fun j : Fin (w.length + 1) => i < j ∧ P w j).card : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast
      simpa [apply_ite (Nat.cast (R := ℝ))] using hcast
    linarith

/-! ### Temporal predecessor (`prev`) and successor (`next`) gadgets on `AHATBaseStack` -/

/-- Temporal predecessor gadget: given a coordinate `cPhi` storing `ahatBoolReal (P w i)`, append
a coordinate storing `ahatBoolReal (∃ h : 0 < i.val, P w ⟨i.val - 1, _⟩)`. -/
theorem append_prev {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r) (P : (w : List α) → Fin (w.length + 1) → Prop)
    (cPhi : Fin r) (hcPhi : ∀ w i, S.out w i cPhi = ahatBoolReal (P w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cPrev : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cPrev =
        ahatBoolReal (∃ h : 0 < i.val, P w ⟨i.val - 1, by omega⟩)) := by
  let idxOne : Fin r := S.baseIdx ⟨0, by omega⟩
  let idxPos : Fin r := S.baseIdx ⟨1, by omega⟩
  let idxPosSq : Fin r := S.baseIdx ⟨2, by omega⟩
  let idxZero : Fin r := S.baseIdx ⟨5, by omega⟩
  let A : PiecewiseLinear r r := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos then 2 else if col = idxOne then -2 else 0)
    else if row.val = 1 then (if col = idxOne then 1 else 0)
    else 0
  let B : PiecewiseLinear r r := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos then 1 else 0)
    else if row.val = 1 then (if col = idxPosSq then 1 else 0)
    else 0
  let Cnew : PiecewiseLinear (r + r) 1 :=
    (((PiecewiseLinear.proj cPhi).comp (PiecewiseLinear.snd r r)).add
      (((PiecewiseLinear.proj idxZero).comp (PiecewiseLinear.fst r r)).smul (-1))).reluAll
  let S' := S.appendAttn .unmasked A B Cnew
  refine ⟨r + 1, S', Fin.castAdd 1, Fin.natAdd r 0,
    fun w i c => S.out_appendAttn_old .unmasked A B Cnew w i c, fun w i => ?_⟩
  let sc (j : Fin (w.length + 1)) : ℝ := dot (A.eval (S.out w i)) (B.eval (S.out w j))
  have hsc : ∀ j : Fin (w.length + 1),
      sc j = (2 * (i.val : ℝ) - 2) * (j.val : ℝ) - (j.val : ℝ) ^ 2 := by
    intro j
    dsimp only [sc, dot_eq_sum]
    have hr2 : 2 ≤ r := by have := S.hdim; omega
    rw [sum_fin_eq_zero_add_one (by omega) _ (fun t hv0 hv1 => by
      simp only [A, eval_ofLinear, hv0, hv1, ↓reduceIte, zero_mul, Finset.sum_const_zero])]
    have hne : idxPos ≠ idxOne := by
      intro h
      have hv : idxPos.val = idxOne.val := congrArg Fin.val h
      have hv1 : (S.baseIdx ⟨1, by omega⟩).val = 1 := S.baseIdx_val ⟨1, by omega⟩
      have hv0 : (S.baseIdx ⟨0, by omega⟩).val = 0 := S.baseIdx_val ⟨0, by omega⟩
      dsimp only [idxPos, idxOne] at hv
      omega
    have hA0 : A.eval (S.out w i) ⟨0, by omega⟩ = 2 * (i.val : ℝ) - 2 := by
      simp only [A, eval_ofLinear, ↓reduceIte]
      rw [Finset.sum_eq_add idxPos idxOne hne
        (fun c _ hc => by simp [hc.1, hc.2]) (fun h => (h (Finset.mem_univ _)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      have h1 := S.preserves_base w i ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h1
      have h0 := S.preserves_base w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h0
      simp only [↓reduceIte, hne.symm]
      change 2 * S.out w i idxPos + -2 * S.out w i idxOne = _
      rw [show S.out w i idxPos = (i.val : ℝ) from h1, show S.out w i idxOne = 1 from h0]
      ring
    have hA1 : A.eval (S.out w i) ⟨1, by omega⟩ = 1 := by
      have h0 := S.preserves_base w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h0
      simp only [A, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      exact h0
    have hB0 : B.eval (S.out w j) ⟨0, by omega⟩ = (j.val : ℝ) := by
      have h1 := S.preserves_base w j ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h1
      simp only [B, eval_ofLinear, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
      exact h1
    have hB1 : B.eval (S.out w j) ⟨1, by omega⟩ = -((j.val : ℝ) ^ 2) := by
      have h2 := S.preserves_base w j ⟨2, by omega⟩; rw [ahatBaseSeq_c2] at h2
      simp only [B, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      exact h2
    rw [hA0, hA1, hB0, hB1]; ring
  have hzr : S.out w i idxZero = if i.val = 0 then 1 else 0 := by
    have h5 := S.preserves_base w i ⟨5, by omega⟩; rw [ahatBaseSeq_c5] at h5; exact h5
  rw [S.out_appendAttn_unmasked_new]
  by_cases hi0 : i.val = 0
  · let j0 : Fin (w.length + 1) := ⟨0, Nat.succ_pos _⟩
    have huniq : ∀ j : Fin (w.length + 1), j ≠ j0 → sc j < sc j0 := fun j hj => by
      rw [hsc j, hsc j0]
      have hjpos : (0 : ℝ) < (j.val : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      simp only [hi0, Nat.cast_zero, mul_zero, zero_sub, j0]
      nlinarith
    change (Cnew.eval (appendVec (S.out w i) (fun c => ∑ j, aha sc j * S.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc (S.out w) j0 huniq]
    have hnot : ¬ ∃ h : 0 < i.val, P w ⟨i.val - 1, by omega⟩ := by rintro ⟨h, _⟩; omega
    rw [ahatBoolReal_neg hnot]
    simp only [Cnew, eval_reluAll, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, neg_one_mul, hzr, hi0, ↓reduceIte, hcPhi]
    by_cases hp : P w j0
    · rw [ahatBoolReal_pos hp]; norm_num
    · rw [ahatBoolReal_neg hp]; norm_num
  · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
    let j0 : Fin (w.length + 1) := ⟨i.val - 1, by omega⟩
    have huniq : ∀ j : Fin (w.length + 1), j ≠ j0 → sc j < sc j0 := fun j hj => by
      rw [hsc j, hsc j0]
      have hcast : (j0.val : ℝ) = (i.val : ℝ) - 1 := by
        dsimp only [j0]; rw [Nat.cast_sub hipos]; simp
      have hq := quad_strict_max j0 (scale := 1) zero_lt_one j hj
      rw [hcast] at hq ⊢
      linarith
    change (Cnew.eval (appendVec (S.out w i) (fun c => ∑ j, aha sc j * S.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc (S.out w) j0 huniq]
    simp only [Cnew, eval_reluAll, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, neg_one_mul, hzr, hi0, ↓reduceIte, hcPhi]
    by_cases hp : P w j0
    · have hex : ∃ h : 0 < i.val, P w ⟨i.val - 1, by omega⟩ := ⟨hipos, hp⟩
      rw [ahatBoolReal_pos hp, ahatBoolReal_pos hex]; norm_num
    · have hnot : ¬ ∃ h : 0 < i.val, P w ⟨i.val - 1, by omega⟩ := by rintro ⟨_, h⟩; exact hp h
      rw [ahatBoolReal_neg hp, ahatBoolReal_neg hnot]; norm_num

/-- Temporal successor gadget: given a coordinate `cPhi` storing `ahatBoolReal (P w i)`, append
a coordinate storing `ahatBoolReal (∃ h : i.val + 1 < w.length + 1, P w ⟨i.val + 1, h⟩)`. -/
theorem append_next {α : Type*} [Fintype α] {Us : List (Set ℕ)} {r : ℕ}
    (S : AHATBaseStack (α := α) Us r) (P : (w : List α) → Fin (w.length + 1) → Prop)
    (cPhi : Fin r) (hcPhi : ∀ w i, S.out w i cPhi = ahatBoolReal (P w i)) :
    ∃ (r' : ℕ) (S' : AHATBaseStack (α := α) Us r') (eOld : Fin r → Fin r') (cNext : Fin r'),
      (∀ w i c, S'.out w i (eOld c) = S.out w i c) ∧
      (∀ w i, S'.out w i cNext =
        ahatBoolReal (∃ h : i.val + 1 < w.length + 1, P w ⟨i.val + 1, h⟩)) := by
  let idxOne : Fin r := S.baseIdx ⟨0, by omega⟩
  let idxPos : Fin r := S.baseIdx ⟨1, by omega⟩
  let idxPosSq : Fin r := S.baseIdx ⟨2, by omega⟩
  let idxEOS : Fin r := S.baseIdx ⟨4, by omega⟩
  let A : PiecewiseLinear r r := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos then 2 else if col = idxOne then 2 else 0)
    else if row.val = 1 then (if col = idxOne then 1 else 0)
    else 0
  let B : PiecewiseLinear r r := ofLinear fun row col =>
    if row.val = 0 then (if col = idxPos then 1 else 0)
    else if row.val = 1 then (if col = idxPosSq then 1 else 0)
    else 0
  let Cnew : PiecewiseLinear (r + r) 1 :=
    (((PiecewiseLinear.proj cPhi).comp (PiecewiseLinear.snd r r)).add
      (((PiecewiseLinear.proj idxEOS).comp (PiecewiseLinear.fst r r)).smul (-1))).reluAll
  let S' := S.appendAttn .unmasked A B Cnew
  refine ⟨r + 1, S', Fin.castAdd 1, Fin.natAdd r 0,
    fun w i c => S.out_appendAttn_old .unmasked A B Cnew w i c, fun w i => ?_⟩
  let sc (j : Fin (w.length + 1)) : ℝ := dot (A.eval (S.out w i)) (B.eval (S.out w j))
  have hsc : ∀ j : Fin (w.length + 1),
      sc j = (2 * (i.val : ℝ) + 2) * (j.val : ℝ) - (j.val : ℝ) ^ 2 := by
    intro j
    dsimp only [sc, dot_eq_sum]
    have hr2 : 2 ≤ r := by have := S.hdim; omega
    rw [sum_fin_eq_zero_add_one (by omega) _ (fun t hv0 hv1 => by
      simp only [A, eval_ofLinear, hv0, hv1, ↓reduceIte, zero_mul, Finset.sum_const_zero])]
    have hne : idxPos ≠ idxOne := by
      intro h
      have hv : idxPos.val = idxOne.val := congrArg Fin.val h
      have hv1 : (S.baseIdx ⟨1, by omega⟩).val = 1 := S.baseIdx_val ⟨1, by omega⟩
      have hv0 : (S.baseIdx ⟨0, by omega⟩).val = 0 := S.baseIdx_val ⟨0, by omega⟩
      dsimp only [idxPos, idxOne] at hv
      omega
    have hA0 : A.eval (S.out w i) ⟨0, by omega⟩ = 2 * (i.val : ℝ) + 2 := by
      simp only [A, eval_ofLinear, ↓reduceIte]
      rw [Finset.sum_eq_add idxPos idxOne hne
        (fun c _ hc => by simp [hc.1, hc.2]) (fun h => (h (Finset.mem_univ _)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      have h1 := S.preserves_base w i ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h1
      have h0 := S.preserves_base w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h0
      simp only [↓reduceIte, hne.symm]
      change 2 * S.out w i idxPos + 2 * S.out w i idxOne = _
      rw [show S.out w i idxPos = (i.val : ℝ) from h1, show S.out w i idxOne = 1 from h0]
      ring
    have hA1 : A.eval (S.out w i) ⟨1, by omega⟩ = 1 := by
      have h0 := S.preserves_base w i ⟨0, by omega⟩; rw [ahatBaseSeq_c0] at h0
      simp only [A, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      exact h0
    have hB0 : B.eval (S.out w j) ⟨0, by omega⟩ = (j.val : ℝ) := by
      have h1 := S.preserves_base w j ⟨1, by omega⟩; rw [ahatBaseSeq_c1] at h1
      simp only [B, eval_ofLinear, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ]
      exact h1
    have hB1 : B.eval (S.out w j) ⟨1, by omega⟩ = -((j.val : ℝ) ^ 2) := by
      have h2 := S.preserves_base w j ⟨2, by omega⟩; rw [ahatBaseSeq_c2] at h2
      simp only [B, eval_ofLinear, Nat.one_ne_zero, ↓reduceIte, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
      exact h2
    rw [hA0, hA1, hB0, hB1]; ring
  have heos : S.out w i idxEOS = if i.val = w.length then 1 else 0 := by
    have h4 := S.preserves_base w i ⟨4, by omega⟩; rw [ahatBaseSeq_c4] at h4; exact h4
  rw [S.out_appendAttn_unmasked_new]
  by_cases hi_last : i.val = w.length
  · let j0 : Fin (w.length + 1) := Fin.last w.length
    have huniq : ∀ j : Fin (w.length + 1), j ≠ j0 → sc j < sc j0 := fun j hj => by
      rw [hsc j, hsc j0]
      have hjlt : (j.val : ℝ) < (w.length : ℝ) := by
        have hlt : j.val < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt)
          (fun h => hj (Fin.ext h))
        exact_mod_cast hlt
      have hival : (i.val : ℝ) = (w.length : ℝ) := by exact_mod_cast hi_last
      have hj0val : (j0.val : ℝ) = (w.length : ℝ) := rfl
      rw [hival, hj0val]
      nlinarith
    change (Cnew.eval (appendVec (S.out w i) (fun c => ∑ j, aha sc j * S.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc (S.out w) j0 huniq]
    have hnot : ¬ ∃ h : i.val + 1 < w.length + 1, P w ⟨i.val + 1, h⟩ := by rintro ⟨h, _⟩; omega
    rw [ahatBoolReal_neg hnot]
    simp only [Cnew, eval_reluAll, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, neg_one_mul, heos, hi_last, ↓reduceIte, hcPhi]
    by_cases hp : P w j0
    · rw [ahatBoolReal_pos hp]; norm_num
    · rw [ahatBoolReal_neg hp]; norm_num
  · have hilt : i.val + 1 < w.length + 1 := by omega
    let j0 : Fin (w.length + 1) := ⟨i.val + 1, hilt⟩
    have huniq : ∀ j : Fin (w.length + 1), j ≠ j0 → sc j < sc j0 := fun j hj => by
      rw [hsc j, hsc j0]
      have hcast : (j0.val : ℝ) = (i.val : ℝ) + 1 := by simp [j0]
      have hq := quad_strict_max j0 (scale := 1) zero_lt_one j hj
      rw [hcast] at hq ⊢
      linarith
    change (Cnew.eval (appendVec (S.out w i) (fun c => ∑ j, aha sc j * S.out w j c))) 0 = _
    rw [sum_aha_smul_unique sc (S.out w) j0 huniq]
    simp only [Cnew, eval_reluAll, eval_add, eval_smul, eval_comp, eval_proj, eval_fst, eval_snd,
      fstVec_appendVec, sndVec_appendVec, neg_one_mul, heos, hi_last, ↓reduceIte, hcPhi]
    by_cases hp : P w j0
    · have hex : ∃ h : i.val + 1 < w.length + 1, P w ⟨i.val + 1, h⟩ := ⟨hilt, hp⟩
      rw [ahatBoolReal_pos hp, ahatBoolReal_pos hex]; norm_num
    · have hnot : ¬ ∃ h : i.val + 1 < w.length + 1, P w ⟨i.val + 1, h⟩ := by
        rintro ⟨_, h⟩; exact hp h
      rw [ahatBoolReal_neg hp, ahatBoolReal_neg hnot]; norm_num

end Papers.arxiv_2509_24024
