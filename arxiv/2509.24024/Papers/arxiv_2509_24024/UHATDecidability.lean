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

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2509_24024.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Corollary 3: Effective DFA Compilation and Verification Decidability (`main.tex:620-622`)

This module proves Corollary 3 of Lin & Barcelo (`arXiv:2509.24024`): given a strict-future-masked
NoPE-UHAT with rational parameters over a finite alphabet, one can effectively construct a finite
deterministic automaton (`DFA`) recognizing the exact same language (under either rightmost
`uhaRight` or literal leftmost `uhaLeft` tie-breaking), yielding computable `Decidable` instances
for emptiness, universality, containment, and equivalence:

- `RatPiecewiseLinear`, `RatAttentionLayer`, `RatLayerStack`, `RatMaskedNoPE_UHAT`: computable
  rational-parameter encodings of strict-future-masked NoPE-UHATs and their casts `.toTransformer`
  to real-valued `Transformer`s.
- `RatMaskedNoPE_UHAT.toDFA`: computable finite-state `DFA` construction whose state space is
  computably `Fintype` and `DecidableEq`, with `RatMaskedNoPE_UHAT.accepts_toDFA` proving exact
  language equality.
- `decidable_dfa_accepts_empty`, `decidable_dfa_accepts_univ`, `decidable_dfa_accepts_subset`,
  `decidable_dfa_accepts_eq`: computable DFA verification decision procedures.
- `decidable_ratMaskedNoPE_UHAT_empty`, `decidable_ratMaskedNoPE_UHAT_univ`,
  `decidable_ratMaskedNoPE_UHAT_subset`, `decidable_ratMaskedNoPE_UHAT_eq`: computable decision
  procedures for emptiness, universality, containment, and equivalence of rational masked
  NoPE-UHATs.
-/

public section

namespace Papers.arxiv_2509_24024

open PiecewiseLinear

/-! ### Rational-parameter encoding of strict-future-masked NoPE-UHATs -/

/-- Cast a rational vector `Fin r → ℚ` to a real vector `Fin r → ℝ`. -/
@[expose]
def castVec {r : ℕ} (v : Fin r → ℚ) : Fin r → ℝ := fun c => (v c : ℝ)

/-- Rational dot product on `Fin r → ℚ`. -/
@[expose]
def dotQ {r : ℕ} (u v : Fin r → ℚ) : ℚ := ∑ c : Fin r, u c * v c

theorem cast_dotQ {r : ℕ} (u v : Fin r → ℚ) :
    (dotQ u v : ℝ) = dot (castVec u) (castVec v) := by
  simp [dotQ, dot_eq_sum, castVec]

theorem castVec_addCases {r s : ℕ} (u : Fin r → ℚ) (v : Fin s → ℚ) :
    castVec (Fin.addCases u v) = appendVec (castVec u) (castVec v) := by
  funext c
  refine Fin.addCases (fun i => ?_) (fun j => ?_) c <;> simp [castVec, appendVec]

/-- Rational-parameter syntax of piecewise linear functions `ℚ^r → ℚ^s`. -/
inductive RatPiecewiseLinear : ℕ → ℕ → Type
  /-- Identity map. -/
  | id (r : ℕ) : RatPiecewiseLinear r r
  /-- Post-composition with a rational affine map `x ↦ A x + c`. -/
  | affine {r s t : ℕ} (f : RatPiecewiseLinear r s)
      (A : Fin t → Fin s → ℚ) (c : Fin t → ℚ) : RatPiecewiseLinear r t
  /-- Coordinatewise `ReLU` at coordinate `i`. -/
  | relu {r s : ℕ} (f : RatPiecewiseLinear r s) (i : Fin s) : RatPiecewiseLinear r s

namespace RatPiecewiseLinear

/-- Exact rational evaluation of a `RatPiecewiseLinear` function. -/
@[expose]
def evalQ : {r s : ℕ} → RatPiecewiseLinear r s → (Fin r → ℚ) → (Fin s → ℚ)
  | _, _, .id _ => fun x => x
  | _, _, .affine f A c => fun x j => (∑ k, A j k * f.evalQ x k) + c j
  | _, _, .relu f i => fun x => Function.update (f.evalQ x) i (max 0 (f.evalQ x i))

/-- Embed a `RatPiecewiseLinear` into a real `PiecewiseLinear`. -/
@[expose]
def toPiecewiseLinear : {r s : ℕ} → RatPiecewiseLinear r s → PiecewiseLinear r s
  | _, _, .id r => .id r
  | _, _, .affine f A c =>
      .affine f.toPiecewiseLinear (fun j k => (A j k : ℝ)) (fun j => (c j : ℝ))
  | _, _, .relu f i => .relu f.toPiecewiseLinear i

theorem eval_toPiecewiseLinear {r s : ℕ} (f : RatPiecewiseLinear r s) (x : Fin r → ℚ) :
    f.toPiecewiseLinear.eval (castVec x) = castVec (f.evalQ x) := by
  induction f with
  | id => simp [toPiecewiseLinear, evalQ]
  | affine f A c ih =>
    funext j
    simp [toPiecewiseLinear, evalQ, castVec, ih]
  | relu f i ih =>
    funext j
    by_cases h : j = i
    · subst h; simp [toPiecewiseLinear, evalQ, castVec, ih, Rat.cast_max]
    · simp [toPiecewiseLinear, evalQ, castVec, ih, h]

end RatPiecewiseLinear

/-- A rational-parameter bilinear attention layer (`r → s`). -/
structure RatAttentionLayer (r s : ℕ) where
  /-- Rational query map `A : ℚ^r → ℚ^r`. -/
  A : RatPiecewiseLinear r r
  /-- Rational key map `B : ℚ^r → ℚ^r`. -/
  B : RatPiecewiseLinear r r
  /-- Rational output combiner `C : ℚ^(r+r) → ℚ^s`. -/
  C : RatPiecewiseLinear (r + r) s

namespace RatAttentionLayer

/-- Exact rational attention score `⟨A u, B v⟩`. -/
@[expose]
def scoreQ {r s : ℕ} (L : RatAttentionLayer r s) (u v : Fin r → ℚ) : ℚ :=
  dotQ (L.A.evalQ u) (L.B.evalQ v)

/-- Embed into a real `AttentionLayer`. -/
@[expose]
def toAttentionLayer {r s : ℕ} (L : RatAttentionLayer r s) : AttentionLayer r s where
  A := L.A.toPiecewiseLinear
  B := L.B.toPiecewiseLinear
  C := L.C.toPiecewiseLinear

theorem score_toAttentionLayer {r s : ℕ} (L : RatAttentionLayer r s) (u v : Fin r → ℚ) :
    L.toAttentionLayer.score (castVec u) (castVec v) = (L.scoreQ u v : ℝ) := by
  simp only [AttentionLayer.score_eq_dot, toAttentionLayer, scoreQ,
    RatPiecewiseLinear.eval_toPiecewiseLinear, cast_dotQ]

end RatAttentionLayer

/-- Well-typed stack of strict-future-masked rational attention layers. -/
inductive RatLayerStack : ℕ → ℕ → Type
  /-- Empty stack. -/
  | nil (d : ℕ) : RatLayerStack d d
  /-- Append a strict-future-masked rational layer. -/
  | snoc {d r s : ℕ} (prev : RatLayerStack d r) (layer : RatAttentionLayer r s) :
      RatLayerStack d s

namespace RatLayerStack

/-- Embed a `RatLayerStack` into a real `LayerStack` with all layers `.futureMasked`. -/
@[expose]
def toLayerStack : {d s : ℕ} → RatLayerStack d s → LayerStack d s
  | _, _, .nil d => .nil d
  | _, _, .snoc prev lay => .snoc prev.toLayerStack lay.toAttentionLayer .futureMasked

theorem allMode_toLayerStack {d s : ℕ} (st : RatLayerStack d s) :
    st.toLayerStack.AllMode .futureMasked := by
  induction st with
  | nil => simp [toLayerStack, LayerStack.allMode_nil]
  | snoc prev lay ih => simp [toLayerStack, LayerStack.allMode_snoc, ih]

end RatLayerStack

/-- Rational-parameter encoding of a strict-future-masked NoPE-UHAT over alphabet `α`. -/
structure RatMaskedNoPE_UHAT (α : Type) (d s : ℕ) where
  /-- Rational token embedding (with `none` for `EOS`). -/
  tokenEm : Option α → Fin d → ℚ
  /-- Stack of strict-future-masked rational attention layers. -/
  layers : RatLayerStack d s
  /-- Rational acceptance hyperplane vector. -/
  acceptVec : Fin s → ℚ

namespace RatMaskedNoPE_UHAT

/-- Embed a rational masked NoPE-UHAT into a real `Transformer` with `noPE`. -/
@[expose]
def toTransformer {α : Type} {d s : ℕ} (T : RatMaskedNoPE_UHAT α d s) : Transformer α d s where
  tokenEm := fun o => castVec (T.tokenEm o)
  pe := noPE d
  layers := T.layers.toLayerStack
  acceptVec := castVec T.acceptVec

theorem toTransformer_allFutureMasked {α : Type} {d s : ℕ} (T : RatMaskedNoPE_UHAT α d s) :
    T.toTransformer.layers.AllMode .futureMasked :=
  T.layers.allMode_toLayerStack

theorem toTransformer_noPE {α : Type} {d s : ℕ} (T : RatMaskedNoPE_UHAT α d s) :
    T.toTransformer.pe = noPE d :=
  rfl

end RatMaskedNoPE_UHAT

/-! ### Prefix-independence of strict-future-masked stacks -/

private theorem eval_futureMasked_prefix {d s n m : ℕ} (st : LayerStack d s)
    (hmode : st.AllMode .futureMasked) (wt : WeightNormalizer)
    (x : Fin n → Fin d → ℝ) (y : Fin m → Fin d → ℝ)
    (k : ℕ) (hkn : k < n) (hkm : k < m)
    (hpre : ∀ j : ℕ, (hj : j ≤ k) →
      x ⟨j, Nat.lt_of_le_of_lt hj hkn⟩ = y ⟨j, Nat.lt_of_le_of_lt hj hkm⟩) :
    st.eval wt x ⟨k, hkn⟩ = st.eval wt y ⟨k, hkm⟩ := by
  induction st generalizing k with
  | nil => exact hpre k le_rfl
  | snoc prev lay mode ih =>
    simp only [LayerStack.allMode_snoc] at hmode
    rcases hmode with ⟨hp, rfl⟩
    simp only [LayerStack.eval_snoc, AttentionLayer.eval_futureMasked]
    have hk_eq := ih hp k hkn hkm hpre
    have hj_eq : ∀ j : Fin k,
        prev.eval wt x ⟨j.val, j.isLt.trans hkn⟩ = prev.eval wt y ⟨j.val, j.isLt.trans hkm⟩ :=
      fun j => ih hp j.val (j.isLt.trans hkn) (j.isLt.trans hkm) fun t ht =>
        hpre t (le_trans ht (le_of_lt j.isLt))
    congr 1; congr 1
    funext c
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsc : (fun j' : Fin k => lay.score (prev.eval wt x ⟨k, hkn⟩)
        (prev.eval wt x ⟨j'.val, j'.isLt.trans hkn⟩)) =
        (fun j' : Fin k => lay.score (prev.eval wt y ⟨k, hkm⟩)
        (prev.eval wt y ⟨j'.val, j'.isLt.trans hkm⟩)) := by
      funext j'; rw [hk_eq, hj_eq j']
    rw [hsc, hj_eq j]

/-! ### Computable finite-state DFA construction for rational masked NoPE-UHATs -/

/-- Computably enumerated finite set of all rational vectors reachable at the output of `st`. -/
@[expose]
def ratReachable {α : Type} [Fintype α] {d : ℕ} (tokEm : Option α → Fin d → ℚ) :
    {r : ℕ} → RatLayerStack d r → Finset (Fin r → ℚ)
  | _, .nil _ => Finset.univ.image tokEm
  | _, .snoc prev lay =>
      let S := ratReachable tokEm prev
      (S ×ˢ (insert none (S.image some))).image
        fun p => lay.C.evalQ (Fin.addCases p.1 (p.2.elim 0 id))

/-- Subtype of reachable rational vectors at the output of `st`. -/
abbrev RatVec {α : Type} [Fintype α] {d r : ℕ} (tokEm : Option α → Fin d → ℚ)
    (st : RatLayerStack d r) : Type :=
  { v : Fin r → ℚ // v ∈ ratReachable tokEm st }

/-- Computable finite state type tracking per-query winning past vectors across all layers. -/
@[expose]
def RatState {α : Type} [Fintype α] {d : ℕ} (tokEm : Option α → Fin d → ℚ) :
    {r : ℕ} → RatLayerStack d r → Type
  | _, .nil _ => Unit
  | _, .snoc prev _ =>
      RatState tokEm prev × (RatVec tokEm prev → Option (RatVec tokEm prev))

/-- Computable `Fintype` instance for `RatState`. -/
@[instance_reducible]
def ratStateFintype {α : Type} [Fintype α] {d r : ℕ} (tokEm : Option α → Fin d → ℚ) :
    (st : RatLayerStack d r) → Fintype (RatState tokEm st)
  | .nil _ => inferInstanceAs (Fintype Unit)
  | .snoc prev _ =>
      let _ := ratStateFintype tokEm prev
      inferInstanceAs (Fintype (RatState tokEm prev ×
        (RatVec tokEm prev → Option (RatVec tokEm prev))))

/-- Computable `DecidableEq` instance for `RatState`. -/
@[instance_reducible]
def ratStateDecidableEq {α : Type} [Fintype α] {d r : ℕ} (tokEm : Option α → Fin d → ℚ) :
    (st : RatLayerStack d r) → DecidableEq (RatState tokEm st)
  | .nil _ => inferInstanceAs (DecidableEq Unit)
  | .snoc prev _ =>
      let _ := ratStateDecidableEq tokEm prev
      inferInstanceAs (DecidableEq (RatState tokEm prev ×
        (RatVec tokEm prev → Option (RatVec tokEm prev))))

/-- Initial `RatState` before reading any input symbols. -/
@[expose]
def ratStart {α : Type} [Fintype α] {d : ℕ} (tokEm : Option α → Fin d → ℚ) :
    {r : ℕ} → (st : RatLayerStack d r) → RatState tokEm st
  | _, .nil _ => ()
  | _, .snoc prev _ => (ratStart tokEm prev, fun _ => none)

/-- Single-step state transition and layer output evaluation on a new token vector `v₀`. -/
@[expose]
def ratStepEval {α : Type} [Fintype α] {d : ℕ} (tokEm : Option α → Fin d → ℚ) (isRight : Bool) :
    {r : ℕ} → (st : RatLayerStack d r) → RatState tokEm st → RatVec tokEm (.nil d) →
      RatState tokEm st × RatVec tokEm st
  | _, .nil _, _, v₀ => ((), v₀)
  | _, .snoc prev lay, st, v₀ =>
      let stPrev := st.1
      let best := st.2
      let res := ratStepEval tokEm isRight prev stPrev v₀
      let stPrev' := res.1
      let u := res.2
      let att := best u
      let outVal := lay.C.evalQ (Fin.addCases u.1 (att.elim 0 Subtype.val))
      let outMem : outVal ∈ ratReachable tokEm (prev.snoc lay) :=
        Finset.mem_image.mpr
          ⟨(u.1, att.map Subtype.val),
            Finset.mem_product.mpr ⟨u.2, by
              cases hatt : att with
              | none => exact Finset.mem_insert_self _ _
              | some v => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ v.2)⟩,
            by cases hatt : att <;> simp [outVal, hatt]⟩
      let best' : RatVec tokEm prev → Option (RatVec tokEm prev) := fun q =>
        match best q with
        | none => some u
        | some old =>
            if (if isRight then lay.scoreQ q.1 old.1 ≤ lay.scoreQ q.1 u.1
                else lay.scoreQ q.1 old.1 < lay.scoreQ q.1 u.1) then some u else some old
      ((stPrev', best'), ⟨outVal, outMem⟩)

/-- Token embedding vector as an element of `RatVec tokEm (.nil d)`. -/
@[expose]
def ratTokVec {α : Type} [Fintype α] {d : ℕ} (tokEm : Option α → Fin d → ℚ) (o : Option α) :
    RatVec tokEm (.nil d) :=
  ⟨tokEm o, Finset.mem_image.mpr ⟨o, Finset.mem_univ o, rfl⟩⟩

/-- State reached after reading a word `w : List α` left-to-right. -/
@[expose]
def ratRunState {α : Type} [Fintype α] {d r : ℕ} (tokEm : Option α → Fin d → ℚ) (isRight : Bool)
    (st : RatLayerStack d r) (w : List α) : RatState tokEm st :=
  w.foldl (fun s a => (ratStepEval tokEm isRight st s (ratTokVec tokEm (some a))).1)
    (ratStart tokEm st)

private theorem ratRunState_nil {α : Type} [Fintype α] {d r : ℕ} (tokEm : Option α → Fin d → ℚ)
    (isRight : Bool) (st : RatLayerStack d r) :
    ratRunState tokEm isRight st [] = ratStart tokEm st := rfl

private theorem ratRunState_append_singleton {α : Type} [Fintype α] {d r : ℕ}
    (tokEm : Option α → Fin d → ℚ) (isRight : Bool) (st : RatLayerStack d r)
    (w : List α) (a : α) :
    ratRunState tokEm isRight st (w ++ [a]) =
      (ratStepEval tokEm isRight st (ratRunState tokEm isRight st w)
        (ratTokVec tokEm (some a))).1 := by
  simp [ratRunState]

private theorem ratRunState_snoc_fst {α : Type} [Fintype α] {d r s : ℕ}
    (tokEm : Option α → Fin d → ℚ) (isRight : Bool)
    (prev : RatLayerStack d r) (lay : RatAttentionLayer r s) (w : List α) :
    (ratRunState tokEm isRight (prev.snoc lay) w).1 = ratRunState tokEm isRight prev w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [ratRunState_append_singleton, ratRunState_append_singleton]
    simp only [ratStepEval, ih]

private def seqWithTail {α : Type} {d : ℕ} (tokEm : Option α → Fin d → ℚ) (w : List α)
    (tail : Fin d → ℚ) : Fin (w.length + 1) → Fin d → ℝ :=
  fun i => if h : i.val < w.length then castVec (tokEm (some (w[i.val]'h))) else castVec tail

private theorem seqWithTail_eq_inputSeq {α : Type} {d s : ℕ} (T : RatMaskedNoPE_UHAT α d s)
    (w : List α) :
    seqWithTail T.tokenEm w (T.tokenEm none) = T.toTransformer.inputSeq w := by
  funext i c
  by_cases h : i.val < w.length
  · simp [seqWithTail, RatMaskedNoPE_UHAT.toTransformer, Transformer.inputSeq_eq_add,
      noPE_eq_zero, h]
  · simp [seqWithTail, RatMaskedNoPE_UHAT.toTransformer, Transformer.inputSeq_eq_add,
      noPE_eq_zero, h]

private theorem ratStepEval_correct {α : Type} [Fintype α] {d r : ℕ}
    (tokEm : Option α → Fin d → ℚ) (isRight : Bool) (st : RatLayerStack d r) :
    let wt : WeightNormalizer := fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
    ∀ (w : List α) (v₀ : RatVec tokEm (.nil d)),
      castVec (ratStepEval tokEm isRight st (ratRunState tokEm isRight st w) v₀).2.1 =
        st.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) (Fin.last w.length) := by
  intro wt
  induction st with
  | nil =>
    intro w v₀
    simp [ratStepEval, RatLayerStack.toLayerStack, seqWithTail]
  | snoc prev lay ih =>
    -- Prove the winning-vector invariant for `(ratRunState (prev.snoc lay) w).2` by `reverseRecOn`.
    have hbest : ∀ (w : List α) (q : RatVec tokEm prev),
        match (ratRunState tokEm isRight (prev.snoc lay) w).2 q with
        | none => w = []
        | some v =>
            ∃ j₀ : Fin w.length,
              castVec v.1 = prev.toLayerStack.eval wt (seqWithTail tokEm w 0)
                  ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩ ∧
              (∀ j : Fin w.length,
                lay.toAttentionLayer.score (castVec q.1) (prev.toLayerStack.eval wt
                  (seqWithTail tokEm w 0) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ≤
                lay.toAttentionLayer.score (castVec q.1) (castVec v.1)) ∧
              (∀ j : Fin w.length, (if isRight then j₀ < j else j < j₀) →
                lay.toAttentionLayer.score (castVec q.1) (prev.toLayerStack.eval wt
                  (seqWithTail tokEm w 0) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) <
                lay.toAttentionLayer.score (castVec q.1) (castVec v.1)) := by
      intro w
      induction w using List.reverseRecOn with
      | nil => intro q; rfl
      | append_singleton w a ihw =>
        intro q
        rw [ratRunState_append_singleton]
        dsimp only [ratStepEval]
        rw [ratRunState_snoc_fst]
        set u := (ratStepEval tokEm isRight prev (ratRunState tokEm isRight prev w)
          (ratTokVec tokEm (some a))).2
        have hu_eq : castVec u.1 = prev.toLayerStack.eval wt
            (seqWithTail tokEm (w ++ [a]) 0) ⟨w.length, by simp⟩ := by
          rw [ih w (ratTokVec tokEm (some a))]
          exact eval_futureMasked_prefix prev.toLayerStack prev.allMode_toLayerStack wt _ _
            w.length (Nat.lt_succ_self _) (by simp) fun j hj => by
              by_cases hlt : j < w.length
              · have hlt' : j < (w ++ [a]).length := by simp; omega
                simp only [seqWithTail, hlt, hlt', ↓reduceDIte, List.getElem_append_left]
              · have hjeq : j = w.length := by omega
                subst hjeq
                have hlt' : w.length < (w ++ [a]).length := by simp
                have hnotlt : ¬ w.length < w.length := lt_irrefl _
                simp only [seqWithTail, hnotlt, hlt', ↓reduceDIte, ratTokVec,
                  List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        have hpre_eq : ∀ (j : Fin w.length),
            prev.toLayerStack.eval wt (seqWithTail tokEm (w ++ [a]) 0)
              ⟨j.val, by simp; omega⟩ =
            prev.toLayerStack.eval wt (seqWithTail tokEm w 0)
              ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun j =>
          eval_futureMasked_prefix prev.toLayerStack prev.allMode_toLayerStack wt _ _
            j.val (by simp; omega) (Nat.lt_succ_of_lt j.isLt) fun t ht => by
              have ht1 : t < w.length := lt_of_le_of_lt ht j.isLt
              have ht2 : t < (w ++ [a]).length := by simp; omega
              simp only [seqWithTail, ht1, ht2, ↓reduceDIte, List.getElem_append_left]
        have hq_old := ihw q
        cases hcur : (ratRunState tokEm isRight (prev.snoc lay) w).2 q with
        | none =>
          rw [hcur] at hq_old; subst hq_old
          refine ⟨⟨0, by simp⟩, hu_eq, fun j => ?_, fun j hj => ?_⟩
          · have hjlt : j.val < 1 := Nat.lt_of_lt_of_eq j.isLt (by simp)
            have hjv : j.val = 0 := by omega
            have hidx : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (([] ++ [a]).length + 1)) =
                ⟨([] : List α).length, by simp⟩ := Fin.ext hjv
            rw [hidx, hu_eq]
          · have hlt : j.val < 1 := Nat.lt_of_lt_of_eq j.isLt (by simp)
            cases isRight with
            | true =>
              have hgt : 0 < j.val := Fin.lt_def.mp hj
              omega
            | false =>
              have hlt0 : j.val < 0 := Fin.lt_def.mp hj
              omega
        | some old =>
          rw [hcur] at hq_old
          obtain ⟨j₀, hold_eq, hmax_old, htie_old⟩ := hq_old
          dsimp only
          cases isRight with
          | true =>
            simp only [↓reduceIte]
            by_cases hcmp : lay.scoreQ q.1 old.1 ≤ lay.scoreQ q.1 u.1
            · simp only [hcmp, ↓reduceIte]
              have hcmpR : lay.toAttentionLayer.score (castVec q.1) (castVec old.1) ≤
                  lay.toAttentionLayer.score (castVec q.1) (castVec u.1) := by
                rw [lay.score_toAttentionLayer, lay.score_toAttentionLayer]; exact_mod_cast hcmp
              refine ⟨⟨w.length, by simp⟩, hu_eq, fun j => ?_, fun j hj => ?_⟩
              · by_cases hlt : j.val < w.length
                · rw [hpre_eq ⟨j.val, hlt⟩]; exact (hmax_old ⟨j.val, hlt⟩).trans hcmpR
                · have hjeq : j.val = w.length := by have := j.isLt; simp at this; omega
                  have : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin ((w ++ [a]).length + 1)) =
                      ⟨w.length, by simp⟩ := Fin.ext hjeq
                  rw [this, hu_eq]
              · have h1 : w.length < j.val := Fin.lt_def.mp hj
                have h2 : j.val < w.length + 1 := by simpa using j.isLt
                omega
            · simp only [hcmp, ↓reduceIte]
              have hcmpR : lay.toAttentionLayer.score (castVec q.1) (castVec u.1) <
                  lay.toAttentionLayer.score (castVec q.1) (castVec old.1) := by
                rw [lay.score_toAttentionLayer, lay.score_toAttentionLayer]
                exact_mod_cast lt_of_not_ge hcmp
              refine ⟨⟨j₀.val, by simp⟩, (hpre_eq j₀).symm ▸ hold_eq, fun j => ?_,
                fun j hj => ?_⟩
              · by_cases hlt : j.val < w.length
                · rw [hpre_eq ⟨j.val, hlt⟩]; exact hmax_old ⟨j.val, hlt⟩
                · have hjeq : j.val = w.length := by have := j.isLt; simp at this; omega
                  have : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin ((w ++ [a]).length + 1)) =
                      ⟨w.length, by simp⟩ := Fin.ext hjeq
                  rw [this, ← hu_eq]; exact le_of_lt hcmpR
              · by_cases hlt : j.val < w.length
                · rw [hpre_eq ⟨j.val, hlt⟩]
                  exact htie_old ⟨j.val, hlt⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
                · have hjeq : j.val = w.length := by have := j.isLt; simp at this; omega
                  have : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin ((w ++ [a]).length + 1)) =
                      ⟨w.length, by simp⟩ := Fin.ext hjeq
                  rw [this, ← hu_eq]; exact hcmpR
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hcmp : lay.scoreQ q.1 old.1 < lay.scoreQ q.1 u.1
            · simp only [hcmp, ↓reduceIte]
              have hcmpR : lay.toAttentionLayer.score (castVec q.1) (castVec old.1) <
                  lay.toAttentionLayer.score (castVec q.1) (castVec u.1) := by
                rw [lay.score_toAttentionLayer, lay.score_toAttentionLayer]; exact_mod_cast hcmp
              refine ⟨⟨w.length, by simp⟩, hu_eq, fun j => ?_, fun j hj => ?_⟩
              · by_cases hlt : j.val < w.length
                · rw [hpre_eq ⟨j.val, hlt⟩]
                  exact le_of_lt (lt_of_le_of_lt (hmax_old ⟨j.val, hlt⟩) hcmpR)
                · have hjeq : j.val = w.length := by have := j.isLt; simp at this; omega
                  have : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin ((w ++ [a]).length + 1)) =
                      ⟨w.length, by simp⟩ := Fin.ext hjeq
                  rw [this, hu_eq]
              · have hlt : j.val < w.length := Fin.lt_def.mp hj
                rw [hpre_eq ⟨j.val, hlt⟩]
                exact lt_of_le_of_lt (hmax_old ⟨j.val, hlt⟩) hcmpR
            · simp only [hcmp, ↓reduceIte]
              have hcmpR : lay.toAttentionLayer.score (castVec q.1) (castVec u.1) ≤
                  lay.toAttentionLayer.score (castVec q.1) (castVec old.1) := by
                rw [lay.score_toAttentionLayer, lay.score_toAttentionLayer]
                exact_mod_cast le_of_not_gt hcmp
              refine ⟨⟨j₀.val, by simp⟩, (hpre_eq j₀).symm ▸ hold_eq, fun j => ?_,
                fun j hj => ?_⟩
              · by_cases hlt : j.val < w.length
                · rw [hpre_eq ⟨j.val, hlt⟩]; exact hmax_old ⟨j.val, hlt⟩
                · have hjeq : j.val = w.length := by have := j.isLt; simp at this; omega
                  have : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin ((w ++ [a]).length + 1)) =
                      ⟨w.length, by simp⟩ := Fin.ext hjeq
                  rw [this, ← hu_eq]; exact hcmpR
              · have hlt : j.val < w.length := lt_trans (Fin.lt_def.mp hj) j₀.isLt
                rw [hpre_eq ⟨j.val, hlt⟩]
                exact htie_old ⟨j.val, hlt⟩ (Fin.lt_def.mpr (Fin.lt_def.mp hj))
    -- Now prove the `snoc` evaluation correctness using `ih` and `hbest`.
    intro w v₀
    dsimp only [ratStepEval]
    rw [ratRunState_snoc_fst]
    set u := (ratStepEval tokEm isRight prev (ratRunState tokEm isRight prev w) v₀).2
    have hu_eq : castVec u.1 =
        prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) (Fin.last w.length) := ih w v₀
    have hpre0 : ∀ j : Fin w.length,
        prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ =
        prev.toLayerStack.eval wt (seqWithTail tokEm w 0) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
      fun j => eval_futureMasked_prefix prev.toLayerStack prev.allMode_toLayerStack wt _ _
        j.val (Nat.lt_succ_of_lt j.isLt) (Nat.lt_succ_of_lt j.isLt) fun t ht => by
          have ht' : t < w.length := lt_of_le_of_lt ht j.isLt
          simp [seqWithTail, ht']
    simp only [RatLayerStack.toLayerStack, LayerStack.eval_snoc, AttentionLayer.eval_futureMasked,
      RatAttentionLayer.toAttentionLayer]
    rw [← lay.C.eval_toPiecewiseLinear, castVec_addCases, hu_eq]
    congr 1; congr 1
    have hbu := hbest w u
    cases hopt : (ratRunState tokEm isRight (prev.snoc lay) w).2 u with
    | none =>
      rw [hopt] at hbu
      have hlen0 : w.length = 0 := by rw [hbu]; rfl
      funext c
      simp only [Option.elim, castVec, Pi.zero_apply, Rat.cast_zero]
      exact (Finset.sum_eq_zero fun j _ => (by have := j.isLt; omega : False).elim).symm
    | some v =>
      rw [hopt] at hbu
      obtain ⟨j₀, hv_eq, hmax, htie⟩ := hbu
      simp only [Option.elim]
      let sc : Fin w.length → ℝ := fun j =>
        lay.toAttentionLayer.score
          (prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) (Fin.last w.length))
          (prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      have hv_eq' : castVec v.1 = prev.toLayerStack.eval wt
          (seqWithTail tokEm w v₀.1) ⟨j₀.val, Nat.lt_succ_of_lt j₀.isLt⟩ :=
        hv_eq.trans (hpre0 j₀).symm
      have hmax' : ∀ j : Fin w.length, sc j ≤ sc j₀ := fun j => by
        dsimp only [sc]; rw [← hu_eq, hpre0 j, hpre0 j₀, ← hv_eq]; exact hmax j
      cases isRight with
      | true =>
        have hright' : ∀ j : Fin w.length, j₀ < j → sc j < sc j₀ := fun j hj => by
          dsimp only [sc]; rw [← hu_eq, hpre0 j, hpre0 j₀, ← hv_eq]; exact htie j hj
        have hsum := sum_uhaRight_smul sc
          (fun j : Fin w.length =>
            prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          j₀ hmax' hright'
        simp only [wt, ↓reduceIte]
        exact hv_eq'.trans hsum.symm
      | false =>
        have hleft' : ∀ j : Fin w.length, j < j₀ → sc j < sc j₀ := fun j hj => by
          dsimp only [sc]; rw [← hu_eq, hpre0 j, hpre0 j₀, ← hv_eq]; exact htie j hj
        have hsum := sum_uhaLeft_smul sc
          (fun j : Fin w.length =>
            prev.toLayerStack.eval wt (seqWithTail tokEm w v₀.1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          j₀ hmax' hleft'
        simp only [wt, Bool.false_eq_true, ↓reduceIte]
        exact hv_eq'.trans hsum.symm

/-- Computable finite-state `DFA` equivalent to a rational strict-future-masked NoPE-UHAT under
`uhaRight` (`isRight = true`) or `uhaLeft` (`isRight = false`). -/
@[expose]
def RatMaskedNoPE_UHAT.toDFA {α : Type} [Fintype α] {d s : ℕ} (T : RatMaskedNoPE_UHAT α d s)
    (isRight : Bool) : DFA α (RatState T.tokenEm T.layers) where
  step st a := (ratStepEval T.tokenEm isRight T.layers st (ratTokVec T.tokenEm (some a))).1
  start := ratStart T.tokenEm T.layers
  accept := { st |
    0 < dotQ T.acceptVec
      (ratStepEval T.tokenEm isRight T.layers st (ratTokVec T.tokenEm none)).2.1 }

/-- Computable `DecidablePred` for acceptance in `T.toDFA isRight`. -/
@[instance_reducible]
def RatMaskedNoPE_UHAT.decidableAcceptToDFA {α : Type} [Fintype α] {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) (isRight : Bool) :
    DecidablePred (· ∈ (T.toDFA isRight).accept) :=
  fun st => inferInstanceAs (Decidable
    (0 < dotQ T.acceptVec
      (ratStepEval T.tokenEm isRight T.layers st (ratTokVec T.tokenEm none)).2.1))

/-- **Effective DFA compilation theorem (`main.tex:616-622`)**: `(T.toDFA isRight).accepts` equals
the language accepted by `T.toTransformer` under `uhaRight` (`isRight = true`) or `uhaLeft`
(`isRight = false`). -/
theorem RatMaskedNoPE_UHAT.accepts_toDFA {α : Type} [Fintype α] {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) (isRight : Bool) :
    (T.toDFA isRight).accepts =
      T.toTransformer.accepts
        (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)) := by
  let wt : WeightNormalizer := fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
  ext w
  change 0 < dotQ T.acceptVec
      (ratStepEval T.tokenEm isRight T.layers (ratRunState T.tokenEm isRight T.layers w)
        (ratTokVec T.tokenEm none)).2.1 ↔
    0 < dot (castVec T.acceptVec) (T.toTransformer.eval wt w (Fin.last w.length))
  have hev : castVec (ratStepEval T.tokenEm isRight T.layers
      (ratRunState T.tokenEm isRight T.layers w) (ratTokVec T.tokenEm none)).2.1 =
      T.toTransformer.eval wt w (Fin.last w.length) := by
    have h1 := ratStepEval_correct T.tokenEm isRight T.layers w (ratTokVec T.tokenEm none)
    have hseq := seqWithTail_eq_inputSeq T w
    simpa only [wt, RatMaskedNoPE_UHAT.toTransformer, Transformer.eval_eq_layers, ratTokVec,
      hseq] using h1
  rw [← hev, ← cast_dotQ]
  exact_mod_cast Iff.rfl

/-! ### Computable DFA verification decision procedures -/

/-- One breadth-first step adding all direct successors of states in `S`. -/
@[expose]
def dfaStepReach {α σ : Type*} [Fintype α] [DecidableEq σ] (M : DFA α σ) (S : Finset σ) :
    Finset σ :=
  S ∪ (S ×ˢ (Finset.univ : Finset α)).image fun p => M.step p.1 p.2

/-- Set of states reachable from `M.start` in at most `k` steps. -/
@[expose]
def dfaReachableIn {α σ : Type*} [Fintype α] [DecidableEq σ] (M : DFA α σ) : ℕ → Finset σ
  | 0 => {M.start}
  | k + 1 => dfaStepReach M (dfaReachableIn M k)

private theorem mem_dfaReachableIn_iff {α σ : Type*} [Fintype α] [DecidableEq σ] (M : DFA α σ) :
    ∀ (k : ℕ) (q : σ), q ∈ dfaReachableIn M k ↔ ∃ w : List α, w.length ≤ k ∧ M.eval w = q := by
  intro k
  induction k with
  | zero =>
    intro q
    simp only [dfaReachableIn, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨[], rfl, h.symm⟩, fun ⟨w, hw, he⟩ => by subst hw; exact he.symm⟩
  | succ k ih =>
    intro q
    simp only [dfaReachableIn, dfaStepReach, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, ih]
    constructor
    · rintro (⟨w, hw, he⟩ | ⟨⟨p, a⟩, ⟨w, hw, hp⟩, hstep⟩)
      · exact ⟨w, Nat.le_succ_of_le hw, he⟩
      · exact ⟨w ++ [a], by simp; omega, by rw [DFA.eval_append_singleton, hp, hstep]⟩
    · rintro ⟨w, hw, he⟩
      by_cases hle : w.length ≤ k
      · exact Or.inl ⟨w, hle, he⟩
      · have hne : w ≠ [] := by intro h; subst h; simp at hle
        obtain ⟨u, a, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hne
        refine Or.inr ⟨(M.eval u, a), ⟨u, by simp at hw; omega, rfl⟩, ?_⟩
        simpa [DFA.eval_append_singleton] using he

/-- Computable set of all reachable states of a finite `DFA`. -/
@[expose]
def dfaReachable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ) : Finset σ :=
  dfaReachableIn M (Fintype.card σ)

theorem mem_dfaReachable_iff {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ)
    (q : σ) : q ∈ dfaReachable M ↔ ∃ w : List α, M.eval w = q := by
  rw [dfaReachable, mem_dfaReachableIn_iff]
  constructor
  · rintro ⟨w, _, hw⟩; exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hmin : ∀ (n : ℕ), (∃ u : List α, u.length = n ∧ M.eval u = q) →
        ∃ v : List α, v.length ≤ Fintype.card σ ∧ M.eval v = q := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro ⟨u, hlen, hev⟩
        by_cases hle : n ≤ Fintype.card σ
        · exact ⟨u, hlen ▸ hle, hev⟩
        · obtain ⟨p, a, b, c, rfl, _, hbne, ha, hb, hc⟩ :=
            M.evalFrom_split (show Fintype.card σ ≤ u.length by omega) hev
          have hblen : 0 < b.length := List.length_pos_of_ne_nil hbne
          have hshort : (a ++ c).length < n := by
            simp only [List.length_append] at hlen ⊢; omega
          have hevac : M.eval (a ++ c) = q := by
            change M.evalFrom M.start (a ++ c) = q
            rw [DFA.evalFrom_of_append, ha, hc]
          exact ih (a ++ c).length hshort ⟨a ++ c, rfl, hevac⟩
    exact hmin w.length ⟨w, rfl, hw⟩

/-- Product DFA pairing two DFAs over the same alphabet. -/
@[expose]
def dfaProd {α σ₁ σ₂ : Type*} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (P : Set (σ₁ × σ₂)) :
    DFA α (σ₁ × σ₂) where
  step p a := (M₁.step p.1 a, M₂.step p.2 a)
  start := (M₁.start, M₂.start)
  accept := P

private theorem dfaProd_eval {α σ₁ σ₂ : Type*} (M₁ : DFA α σ₁) (M₂ : DFA α σ₂)
    (P : Set (σ₁ × σ₂)) (w : List α) :
    (dfaProd M₁ M₂ P).eval w = (M₁.eval w, M₂.eval w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, DFA.eval_append_singleton, DFA.eval_append_singleton, ih]
    rfl

/-- Computable decision procedure for DFA emptiness (`M.accepts = ⊥`). -/
def decidable_dfa_accepts_empty {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : Decidable (M.accepts = ⊥) :=
  decidable_of_iff (∀ q ∈ dfaReachable M, q ∉ M.accept) (by
    constructor
    · intro h
      ext w
      change w ∈ M.accepts ↔ False
      simp only [iff_false]
      exact h (M.eval w) ((mem_dfaReachable_iff M _).mpr ⟨w, rfl⟩)
    · intro h q hq hacc
      obtain ⟨w, rfl⟩ := (mem_dfaReachable_iff M q).mp hq
      have : w ∈ M.accepts := hacc
      rw [h] at this
      exact this)

/-- Computable decision procedure for DFA universality (`M.accepts = ⊤`). -/
def decidable_dfa_accepts_univ {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)] : Decidable (M.accepts = ⊤) :=
  decidable_of_iff (∀ q ∈ dfaReachable M, q ∈ M.accept) (by
    constructor
    · intro h
      ext w
      change w ∈ M.accepts ↔ True
      simp only [iff_true]
      exact h (M.eval w) ((mem_dfaReachable_iff M _).mpr ⟨w, rfl⟩)
    · intro h q hq
      obtain ⟨w, rfl⟩ := (mem_dfaReachable_iff M q).mp hq
      have : w ∈ (⊤ : Language α) := trivial
      rw [← h] at this
      exact this)

/-- Computable decision procedure for DFA language containment (`M₁.accepts ≤ M₂.accepts`). -/
def decidable_dfa_accepts_subset {α σ₁ σ₂ : Type*} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (M₁ : DFA α σ₁) (M₂ : DFA α σ₂)
    [DecidablePred (· ∈ M₁.accept)] [DecidablePred (· ∈ M₂.accept)] :
    Decidable (M₁.accepts ≤ M₂.accepts) :=
  let P : DFA α (σ₁ × σ₂) := dfaProd M₁ M₂ { p | p.1 ∈ M₁.accept ∧ p.2 ∉ M₂.accept }
  let _ : DecidablePred (· ∈ P.accept) := fun p =>
    inferInstanceAs (Decidable (p.1 ∈ M₁.accept ∧ p.2 ∉ M₂.accept))
  have hiff : P.accepts = ⊥ ↔ M₁.accepts ≤ M₂.accepts := by
    constructor
    · intro h w hw1
      by_contra hw2
      have hmem : w ∈ P.accepts := by
        change (P.eval w).1 ∈ M₁.accept ∧ (P.eval w).2 ∉ M₂.accept
        rw [dfaProd_eval]
        exact ⟨hw1, hw2⟩
      rw [h] at hmem
      exact hmem
    · intro hsub
      ext w
      change w ∈ P.accepts ↔ False
      simp only [iff_false]
      intro hmem
      change (P.eval w).1 ∈ M₁.accept ∧ (P.eval w).2 ∉ M₂.accept at hmem
      rw [dfaProd_eval] at hmem
      exact hmem.2 (hsub hmem.1)
  match decidable_dfa_accepts_empty P with
  | isTrue h => isTrue (hiff.mp h)
  | isFalse h => isFalse fun h' => h (hiff.mpr h')

/-- Computable decision procedure for DFA language equivalence (`M₁.accepts = M₂.accepts`). -/
def decidable_dfa_accepts_eq {α σ₁ σ₂ : Type*} [Fintype α] [Fintype σ₁] [Fintype σ₂]
    [DecidableEq σ₁] [DecidableEq σ₂] (M₁ : DFA α σ₁) (M₂ : DFA α σ₂)
    [DecidablePred (· ∈ M₁.accept)] [DecidablePred (· ∈ M₂.accept)] :
    Decidable (M₁.accepts = M₂.accepts) :=
  match decidable_dfa_accepts_subset M₁ M₂, decidable_dfa_accepts_subset M₂ M₁ with
  | isTrue h₁, isTrue h₂ => isTrue (le_antisymm h₁ h₂)
  | isFalse h₁, _ => isFalse fun h => h₁ h.le
  | _, isFalse h₂ => isFalse fun h => h₂ h.ge

/-! ### Corollary 3: Decidability of verifying rational masked NoPE-UHATs -/

/-- **Corollary 3 (`main.tex:620-622`), Emptiness**: checking whether a rational
strict-future-masked NoPE-UHAT accepts the empty language (`⊥`) is decidable (for both `uhaRight`
and `uhaLeft`). -/
def decidable_ratMaskedNoPE_UHAT_empty {α : Type} [Fintype α] {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) (isRight : Bool) :
    Decidable (T.toTransformer.accepts
      (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)) = ⊥) :=
  let _ := ratStateFintype T.tokenEm T.layers
  let _ := ratStateDecidableEq T.tokenEm T.layers
  let _ := T.decidableAcceptToDFA isRight
  match decidable_dfa_accepts_empty (T.toDFA isRight) with
  | isTrue h => isTrue ((T.accepts_toDFA isRight).symm.trans h)
  | isFalse h => isFalse fun h' => h ((T.accepts_toDFA isRight).trans h')

/-- **Corollary 3 (`main.tex:620-622`), Universality**: checking whether a rational
strict-future-masked NoPE-UHAT accepts all strings (`⊤`) is decidable. -/
def decidable_ratMaskedNoPE_UHAT_univ {α : Type} [Fintype α] {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) (isRight : Bool) :
    Decidable (T.toTransformer.accepts
      (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)) = ⊤) :=
  let _ := ratStateFintype T.tokenEm T.layers
  let _ := ratStateDecidableEq T.tokenEm T.layers
  let _ := T.decidableAcceptToDFA isRight
  match decidable_dfa_accepts_univ (T.toDFA isRight) with
  | isTrue h => isTrue ((T.accepts_toDFA isRight).symm.trans h)
  | isFalse h => isFalse fun h' => h ((T.accepts_toDFA isRight).trans h')

/-- **Corollary 3 (`main.tex:620-622`), Containment**: checking language inclusion (`≤`) between
two rational strict-future-masked NoPE-UHATs is decidable. -/
def decidable_ratMaskedNoPE_UHAT_subset {α : Type} [Fintype α] {d₁ s₁ d₂ s₂ : ℕ}
    (T₁ : RatMaskedNoPE_UHAT α d₁ s₁) (T₂ : RatMaskedNoPE_UHAT α d₂ s₂) (isRight : Bool) :
    Decidable (T₁.toTransformer.accepts
        (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)) ≤
      T₂.toTransformer.accepts
        (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k))) :=
  let _ := ratStateFintype T₁.tokenEm T₁.layers
  let _ := ratStateDecidableEq T₁.tokenEm T₁.layers
  let _ := T₁.decidableAcceptToDFA isRight
  let _ := ratStateFintype T₂.tokenEm T₂.layers
  let _ := ratStateDecidableEq T₂.tokenEm T₂.layers
  let _ := T₂.decidableAcceptToDFA isRight
  match decidable_dfa_accepts_subset (T₁.toDFA isRight) (T₂.toDFA isRight) with
  | isTrue h => isTrue (by rwa [← T₁.accepts_toDFA isRight, ← T₂.accepts_toDFA isRight])
  | isFalse h => isFalse fun h' => h (by rwa [T₁.accepts_toDFA isRight, T₂.accepts_toDFA isRight])

/-- **Corollary 3 (`main.tex:620-622`), Equivalence**: checking language equivalence between two
rational strict-future-masked NoPE-UHATs is decidable. -/
def decidable_ratMaskedNoPE_UHAT_eq {α : Type} [Fintype α] {d₁ s₁ d₂ s₂ : ℕ}
    (T₁ : RatMaskedNoPE_UHAT α d₁ s₁) (T₂ : RatMaskedNoPE_UHAT α d₂ s₂) (isRight : Bool) :
    Decidable (T₁.toTransformer.accepts
        (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)) =
      T₂.toTransformer.accepts
        (fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k))) :=
  let _ := ratStateFintype T₁.tokenEm T₁.layers
  let _ := ratStateDecidableEq T₁.tokenEm T₁.layers
  let _ := T₁.decidableAcceptToDFA isRight
  let _ := ratStateFintype T₂.tokenEm T₂.layers
  let _ := ratStateDecidableEq T₂.tokenEm T₂.layers
  let _ := T₂.decidableAcceptToDFA isRight
  match decidable_dfa_accepts_eq (T₁.toDFA isRight) (T₂.toDFA isRight) with
  | isTrue h => isTrue (by rwa [← T₁.accepts_toDFA isRight, ← T₂.accepts_toDFA isRight])
  | isFalse h => isFalse fun h' => h (by rwa [T₁.accepts_toDFA isRight, T₂.accepts_toDFA isRight])

theorem castVec_eq {r : ℕ} (v : Fin r → ℚ) (i : Fin r) : castVec v i = (v i : ℝ) := rfl

theorem RatPiecewiseLinear.toPiecewiseLinear_id (r : ℕ) :
    (RatPiecewiseLinear.id r).toPiecewiseLinear = PiecewiseLinear.id r := by
  simp [RatPiecewiseLinear.toPiecewiseLinear]

theorem RatPiecewiseLinear.toPiecewiseLinear_affine {r s t : ℕ} (f : RatPiecewiseLinear r s)
    (A : Fin t → Fin s → ℚ) (c : Fin t → ℚ) :
    (f.affine A c).toPiecewiseLinear =
      f.toPiecewiseLinear.affine (fun j k => (A j k : ℝ)) (fun j => (c j : ℝ)) := by
  simp [RatPiecewiseLinear.toPiecewiseLinear]

theorem RatPiecewiseLinear.toPiecewiseLinear_relu {r s : ℕ} (f : RatPiecewiseLinear r s)
    (i : Fin s) :
    (f.relu i).toPiecewiseLinear = f.toPiecewiseLinear.relu i := by
  simp [RatPiecewiseLinear.toPiecewiseLinear]

theorem RatAttentionLayer.toAttentionLayer_A {r s : ℕ} (L : RatAttentionLayer r s) :
    L.toAttentionLayer.A = L.A.toPiecewiseLinear := rfl

theorem RatAttentionLayer.toAttentionLayer_B {r s : ℕ} (L : RatAttentionLayer r s) :
    L.toAttentionLayer.B = L.B.toPiecewiseLinear := rfl

theorem RatAttentionLayer.toAttentionLayer_C {r s : ℕ} (L : RatAttentionLayer r s) :
    L.toAttentionLayer.C = L.C.toPiecewiseLinear := rfl

theorem RatLayerStack.toLayerStack_nil (d : ℕ) :
    (RatLayerStack.nil d).toLayerStack = LayerStack.nil d := by
  simp [RatLayerStack.toLayerStack]

theorem RatLayerStack.toLayerStack_snoc {d r s : ℕ} (prev : RatLayerStack d r)
    (lay : RatAttentionLayer r s) :
    (prev.snoc lay).toLayerStack = prev.toLayerStack.snoc lay.toAttentionLayer .futureMasked := by
  simp [RatLayerStack.toLayerStack]

theorem RatMaskedNoPE_UHAT.toTransformer_layers {α : Type} {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) : T.toTransformer.layers = T.layers.toLayerStack := rfl

theorem RatMaskedNoPE_UHAT.toTransformer_tokenEm {α : Type} {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) (o : Option α) :
    T.toTransformer.tokenEm o = castVec (T.tokenEm o) := rfl

theorem RatMaskedNoPE_UHAT.toTransformer_acceptVec {α : Type} {d s : ℕ}
    (T : RatMaskedNoPE_UHAT α d s) : T.toTransformer.acceptVec = castVec T.acceptVec := rfl

end Papers.arxiv_2509_24024
