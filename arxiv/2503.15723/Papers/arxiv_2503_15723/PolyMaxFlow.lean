module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.Onion
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Array Combinators and Integer Max-Flow / Min-Cut (`arxiv-2503.15723`)

Self-contained polynomial-time `List Bool` array combinators and verified integer Edmonds–Karp
max-flow / maximal min-cut engine over `ℕ → ℕ` capacity networks (proved under standard Lean
axioms), supporting the polynomial-time onion-decomposition algorithm for
`\label{lem:onion-universality}`(c) (`non-sparse_iz.tex:194`, `appendix_iz.tex:134-181`).

## Main declarations

- **Polynomial-time combinators and slot arrays**: `Papers.«arxiv-2503.15723».pfst`, `psnd`,
  `pconst`, `pid`, `padd`, `pmul`, `psub`, `pdiv`, `pmod`, `plt`, `ple`, `peq`, `pgetD`,
  `piteNat`, `piteBool`, `piteList`, `pappend`, `preplicate`, `buildSlotArray`, `readSlot`,
  `buildBoolArray`, `polyTime_buildSlotArray`, `polyTime_readSlot`, `polyTime_buildBoolArray`,
  `encodeFinGraph_getD_eq_true`.
- **Abstract integer flow and maximal min-cut**: `Papers.«arxiv-2503.15723».firstMatch`,
  `rSrc`, `rDst`, `rAct`, `nodeNetOut`, `flowVal`, `IsFlow`, `netOut`, `cutCap`,
  `flowVal_le_cutCap`, `bfsDist`, `bfsDist_inv`, `maxFlowRun`, `maxFlowRun_spec`, `maxMinCut`,
  `maxMinCut_spec`.

## Source correspondence

- `non-sparse_iz.tex:194` (`\label{lem:onion-universality}`(c)) and
  `appendix_iz.tex:134-181` (`\label{sec:charikar}`): deterministic polynomial-time max-flow /
  maximal min-cut primitives.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open Computability SimpleGraph

/-! ### 1. Polynomial-Time Combinators and Slot-Array Primitives -/

section PolyCombinators

/-- Polynomial-time first projection on disjoint-sum encoded pairs. -/
lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
/-- Polynomial-time second projection on disjoint-sum encoded pairs. -/
lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
/-- Polynomial-time constant function. -/
lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
/-- Polynomial-time identity function. -/
lemma pid {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id :=
  computableInPolyTime_id ea
/-- Polynomial-time unary addition combinator. -/
lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
/-- Polynomial-time unary multiplication combinator. -/
lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
/-- Polynomial-time unary truncated subtraction combinator. -/
lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
/-- Polynomial-time unary division combinator. -/
lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
/-- Polynomial-time unary modulo combinator. -/
lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
/-- Polynomial-time unary strict-inequality combinator. -/
lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
/-- Polynomial-time unary non-strict inequality combinator. -/
lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
/-- Polynomial-time unary equality combinator. -/
lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
/-- Polynomial-time `List.getD` combinator on bit lists. -/
lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD
/-- Polynomial-time conditional combinator returning unary naturals. -/
lemma piteNat {α αΓ : Type} {ea : α → List αΓ} {c : α → Bool} {f g : α → ℕ}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ if c x then f x else g x) :=
  ComputableInPolyTime.ite hc hf hg
/-- Polynomial-time conditional combinator returning booleans. -/
lemma piteBool {α αΓ : Type} {ea : α → List αΓ} {c f g : α → Bool}
    (hc : ComputableInPolyTime ea encodeBool c) (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ if c x then f x else g x) :=
  ComputableInPolyTime.ite hc hf hg
/-- Polynomial-time conditional combinator returning bit lists. -/
lemma piteList {α αΓ : Type} {ea : α → List αΓ} {c : α → Bool} {f g : α → List Bool}
    (hc : ComputableInPolyTime ea encodeBool c)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ if c x then f x else g x) :=
  ComputableInPolyTime.ite hc hf hg
/-- Polynomial-time bit-list append combinator. -/
lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
/-- Polynomial-time `List.replicate` combinator on booleans. -/
lemma preplicate {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

/-- Unary slot array packing `m` natural values `val 0, ..., val (m - 1)` in width-`w` blocks. -/
def buildSlotArray (m w : ℕ) (val : ℕ → ℕ) : List Bool :=
  (List.range (m * w)).map fun idx ↦ decide (idx % w < val (idx / w))
lemma buildSlotArray_def (m w : ℕ) (val : ℕ → ℕ) :
    buildSlotArray m w val =
      (List.range (m * w)).map fun idx ↦ decide (idx % w < val (idx / w)) := rfl

/-- Reads the `i`-th width-`w` unary slot from a bit array `arr`. -/
def readSlot (arr : List Bool) (w i : ℕ) : ℕ :=
  ((List.range w).filter fun r ↦ arr.getD (i * w + r) false).length
lemma readSlot_def (arr : List Bool) (w i : ℕ) :
    readSlot arr w i = ((List.range w).filter fun r ↦ arr.getD (i * w + r) false).length := rfl

/-- Builds a bit array of length `m` evaluating `val` on `0, ..., m - 1`. -/
def buildBoolArray (m : ℕ) (val : ℕ → Bool) : List Bool := (List.range m).map val
lemma buildBoolArray_def (m : ℕ) (val : ℕ → Bool) :
    buildBoolArray m val = (List.range m).map val := rfl

/-- Number of naturals below `w` strictly less than `k ≤ w`. -/
lemma count_range_lt_eq (w k : ℕ) (hkw : k ≤ w) :
    ((List.range w).filter fun r ↦ decide (r < k)).length = k := by
  induction w with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hkw; simp
  | succ w ih =>
    by_cases h : k ≤ w
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (w < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = w + 1 := by omega
      rw [List.filter_eq_self.mpr fun r hr ↦ by
        simp only [List.mem_range] at hr; simp [hr], List.length_range]

/-- Length of a `buildSlotArray`. -/
lemma length_buildSlotArray (m w : ℕ) (val : ℕ → ℕ) :
    (buildSlotArray m w val).length = m * w := by simp [buildSlotArray]

/-- Entry lookup in a `buildSlotArray`. -/
lemma getD_buildSlotArray {m w : ℕ} (val : ℕ → ℕ) {i r : ℕ} (hi : i < m) (hr : r < w) :
    (buildSlotArray m w val).getD (i * w + r) false = decide (r < val i) := by
  have hlt : i * w + r < m * w := by nlinarith
  have hlen : i * w + r < (buildSlotArray m w val).length := by
    rw [length_buildSlotArray]; exact hlt
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [buildSlotArray, List.getElem_map, List.getElem_range]
  have hpos : 0 < w := by omega
  rw [show (i * w + r) / w = i by
        rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hr, zero_add],
      show (i * w + r) % w = r by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]]

/-- Reading back slot `i` from `buildSlotArray m w val` recovers `val i` when `val i ≤ w`. -/
lemma readSlot_buildSlotArray {m w : ℕ} (val : ℕ → ℕ) {i : ℕ} (hi : i < m)
    (hval : val i ≤ w) : readSlot (buildSlotArray m w val) w i = val i := by
  dsimp only [readSlot]
  have hcongr : (List.range w).filter (fun r ↦ (buildSlotArray m w val).getD (i * w + r) false) =
      (List.range w).filter (fun r ↦ decide (r < val i)) := by
    refine List.filter_congr fun r hr ↦ ?_
    rw [List.mem_range] at hr; exact getD_buildSlotArray val hi hr
  rw [hcongr]; exact count_range_lt_eq w (val i) hval

/-- Length of a `buildBoolArray`. -/
lemma length_buildBoolArray (m : ℕ) (val : ℕ → Bool) :
    (buildBoolArray m val).length = m := by simp [buildBoolArray]

/-- Entry lookup in a `buildBoolArray`. -/
lemma getD_buildBoolArray {m : ℕ} (val : ℕ → Bool) {i : ℕ} (hi : i < m) :
    (buildBoolArray m val).getD i false = val i := by
  have hlen : i < (buildBoolArray m val).length := by rw [length_buildBoolArray]; exact hi
  rw [List.getD_eq_getElem _ _ hlen]; simp [buildBoolArray]

/-- Polynomial-time construction of `buildSlotArray`. -/
lemma polyTime_buildSlotArray {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {m w : α → ℕ} {val : α → ℕ → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit m) (hw : ComputableInPolyTime ea unaryUnit w)
    (hval : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ val p.1 p.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ buildSlotArray (m x) (w x) (val x)) := by
  have hbound : ComputableInPolyTime ea unaryUnit (fun x ↦ m x * w x) := pmul hm hw
  have hf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide (q.2 % w q.1 < val q.1 (q.2 / w q.1))) :=
    plt (pmod psnd (pfst.comp hw))
      ((pfst.prodMk (pdiv psnd (pfst.comp hw))).comp hval)
  exact (hbound.build_bool_list hf).of_eq fun _ ↦ rfl

/-- Polynomial-time lookup `readSlot`. -/
lemma polyTime_readSlot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {arr : α → List Bool} {w i : α → ℕ}
    (harr : ComputableInPolyTime ea (id : List Bool → List Bool) arr)
    (hw : ComputableInPolyTime ea unaryUnit w) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ readSlot (arr x) (w x) (i x)) := by
  have hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun q : α × ℕ ↦ (arr q.1).getD (i q.1 * w q.1 + q.2) false) :=
    pgetD (pfst.comp harr) (padd (pmul (pfst.comp hi) (pfst.comp hw)) psnd)
  exact (hw.count_lt hP).of_eq fun _ ↦ rfl

/-- Polynomial-time construction of `buildBoolArray`. -/
lemma polyTime_buildBoolArray {α αΓ : Type} {ea : α → List αΓ}
    {m : α → ℕ} {val : α → ℕ → Bool}
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hval : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool (fun p ↦ val p.1 p.2)) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ buildBoolArray (m x) (val x)) :=
  (hm.build_bool_list hval).of_eq fun _ ↦ rfl

/-- Bit lookup in `SimpleGraph.encodeFinGraph ⟨n, H⟩` recovers adjacency `H.Adj i j`. -/
lemma encodeFinGraph_getD_eq_true (n : ℕ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    (SimpleGraph.encodeFinGraph ⟨n, H⟩).getD (i.1 * n + j.1) false = true ↔ H.Adj i j := by
  classical
  let f : Fin n → List Bool := fun a ↦ (List.finRange n).map fun b ↦ decide (H.Adj a b)
  have hf_len : ∀ a : Fin n, (f a).length = n := fun _ ↦ by simp [f]
  have hdec : SimpleGraph.encodeFinGraph ⟨n, H⟩ = (List.finRange n).flatMap f := by
    rw [SimpleGraph.encodeFinGraph_def]
  have hlen : i.1 * n + j.1 < ((List.finRange n).flatMap f).length := by
    rw [← hdec, SimpleGraph.length_encodeFinGraph]; nlinarith [i.2, j.2]
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hf_len a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [hk, j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hf_len]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hf_len]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hf_len, Nat.add_one_mul]; omega)]
        simp only [show (k + 1) * n + j.1 - (f a).length = k * n + j.1 by
          rw [hf_len, Nat.add_one_mul]; omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  rw [hdec, List.getD_eq_getElem _ _ hlen]
  have hmem := haux (List.finRange n) i.1 (by simp)
  simp only [hmem, f, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
    decide_eq_true_eq]

/-- Length of a filtered `List.range` equals the cardinality of the filtered `Finset.range`. -/
lemma length_filter_range_eq_card (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = ((Finset.range m).filter (fun k ↦ p k = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : p m = true <;>
      simp [List.range_succ, Finset.range_add_one, List.filter_append,
        Finset.filter_insert, h, ih]

/-- Constant sum over `Finset.range m` guarded by a boolean predicate equals `c * filter.length`. -/
lemma sum_ite_const_eq_mul_filter (m c : ℕ) (P : ℕ → Bool) :
    ∑ k ∈ Finset.range m, (if P k then c else 0) = c * ((List.range m).filter P).length := by
  rw [length_filter_range_eq_card]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases h : P m = true <;> simp [h, ih, Nat.mul_add]

end PolyCombinators

/-! ### 2. Abstract Integer Max-Flow / Min-Cut and Maximal Min-Cut Theorem -/

section AbstractFlow

/-- Least index `r < bound` satisfying `P r = true`, or `bound` if none exists. -/
def firstMatch (bound : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range bound).filter fun r ↦ !((List.range (r + 1)).any fun j ↦ P j)).length
lemma firstMatch_def (bound : ℕ) (P : ℕ → Bool) :
    firstMatch bound P =
      ((List.range bound).filter fun r ↦ !((List.range (r + 1)).any fun j ↦ P j)).length := rfl

/-- Upper bound `firstMatch bound P ≤ bound`. -/
lemma firstMatch_le (bound : ℕ) (P : ℕ → Bool) : firstMatch bound P ≤ bound :=
  (List.length_filter_le _ _).trans (by simp)

/-- Correctness of `firstMatch`: if `P` holds on some `r < bound`, `firstMatch bound P` is a
witness `< bound`. -/
lemma firstMatch_spec {bound : ℕ} {P : ℕ → Bool}
    (hex : (List.range bound).any P = true) :
    firstMatch bound P < bound ∧ P (firstMatch bound P) = true := by
  have hex' : ∃ r, r < bound ∧ P r = true := by
    simpa [List.any_eq_true, List.mem_range] using hex
  classical
  let m := Nat.find hex'
  have hm_spec : m < bound ∧ P m = true := Nat.find_spec hex'
  have hm_min : ∀ j < m, P j = false := fun j hj ↦ by
    by_contra hne
    exact Nat.find_min hex' hj ⟨hj.trans hm_spec.1, Bool.eq_true_of_not_eq_false hne⟩
  have hpred : (fun r ↦ !((List.range (r + 1)).any fun j ↦ P j)) = fun r ↦ decide (r < m) := by
    funext r; by_cases hrm : r < m
    · simp only [decide_eq_true hrm, Bool.not_eq_true', List.any_eq_false, List.mem_range]
      exact fun j hj ↦ Bool.ne_true_of_eq_false (hm_min j (by omega))
    · simp only [decide_eq_false hrm, Bool.not_eq_false', List.any_eq_true, List.mem_range]
      exact ⟨m, by omega, hm_spec.2⟩
  have hfm : firstMatch bound P = m := by
    dsimp only [firstMatch]; rw [hpred]; exact count_range_lt_eq bound m hm_spec.1.le
  exact hfm ▸ hm_spec

/-- Source vertex of residual arc `r < 2 * A` (forward if `r < A`, reverse if `A ≤ r`). -/
def rSrc (A : ℕ) (src dst : ℕ → ℕ) (r : ℕ) : ℕ := if r < A then src r else dst (r - A)
lemma rSrc_def (A : ℕ) (src dst : ℕ → ℕ) (r : ℕ) :
    rSrc A src dst r = if r < A then src r else dst (r - A) := rfl

/-- Target vertex of residual arc `r < 2 * A` (forward if `r < A`, reverse if `A ≤ r`). -/
def rDst (A : ℕ) (src dst : ℕ → ℕ) (r : ℕ) : ℕ := if r < A then dst r else src (r - A)
lemma rDst_def (A : ℕ) (src dst : ℕ → ℕ) (r : ℕ) :
    rDst A src dst r = if r < A then dst r else src (r - A) := rfl

/-- Residual-arc availability predicate under flow `f` and capacities `cap`. -/
def rAct (A : ℕ) (cap f : ℕ → ℕ) (r : ℕ) : Bool :=
  if r < A then decide (f r < cap r) else decide (0 < f (r - A))
lemma rAct_def (A : ℕ) (cap f : ℕ → ℕ) (r : ℕ) :
    rAct A cap f r = if r < A then decide (f r < cap r) else decide (0 < f (r - A)) := rfl

/-- Range bound `rSrc A src dst r < N` for `r < 2 * A`. -/
lemma rSrc_lt {N A : ℕ} {src dst : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N) {r : ℕ} (hr : r < 2 * A) :
    rSrc A src dst r < N := by
  dsimp only [rSrc]; split_ifs with h <;> [exact hsrc r h; exact hdst (r - A) (by omega)]

/-- Range bound `rDst A src dst r < N` for `r < 2 * A`. -/
lemma rDst_lt {N A : ℕ} {src dst : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N) {r : ℕ} (hr : r < 2 * A) :
    rDst A src dst r < N := by
  dsimp only [rDst]; split_ifs with h <;> [exact hdst r h; exact hsrc (r - A) (by omega)]

/-- Net integer flow leaving vertex `x`. -/
def nodeNetOut (A : ℕ) (src dst f : ℕ → ℕ) (x : ℕ) : ℤ :=
  ∑ e ∈ Finset.range A,
    ((if src e = x then (f e : ℤ) else 0) - (if dst e = x then (f e : ℤ) else 0))
lemma nodeNetOut_def (A : ℕ) (src dst f : ℕ → ℕ) (x : ℕ) :
    nodeNetOut A src dst f x = ∑ e ∈ Finset.range A,
      ((if src e = x then (f e : ℤ) else 0) - (if dst e = x then (f e : ℤ) else 0)) := rfl

/-- Total flow value leaving source `0`. -/
def flowVal (A : ℕ) (src dst f : ℕ → ℕ) : ℤ := nodeNetOut A src dst f 0
lemma flowVal_def (A : ℕ) (src dst f : ℕ → ℕ) :
    flowVal A src dst f = nodeNetOut A src dst f 0 := rfl

/-- Valid `0–1` `s–t` flow predicate on `N` vertices (`0` source, `1` sink) and `A` arcs. -/
def IsFlow (N A : ℕ) (src dst cap f : ℕ → ℕ) : Prop :=
  (∀ e < A, f e ≤ cap e) ∧ (∀ x < N, x ≠ 0 → x ≠ 1 → nodeNetOut A src dst f x = 0)
lemma isFlow_iff (N A : ℕ) (src dst cap f : ℕ → ℕ) :
    IsFlow N A src dst cap f ↔
      (∀ e < A, f e ≤ cap e) ∧ (∀ x < N, x ≠ 0 → x ≠ 1 → nodeNetOut A src dst f x = 0) := Iff.rfl

/-- Net integer flow crossing a vertex cut `S : ℕ → Bool`. -/
def netOut (A : ℕ) (src dst f : ℕ → ℕ) (S : ℕ → Bool) : ℤ :=
  ∑ e ∈ Finset.range A,
    (if S (src e) && !(S (dst e)) then (f e : ℤ)
     else if !(S (src e)) && S (dst e) then -(f e : ℤ) else 0)
lemma netOut_def (A : ℕ) (src dst f : ℕ → ℕ) (S : ℕ → Bool) :
    netOut A src dst f S = ∑ e ∈ Finset.range A,
      (if S (src e) && !(S (dst e)) then (f e : ℤ)
       else if !(S (src e)) && S (dst e) then -(f e : ℤ) else 0) := rfl

/-- Total capacity of arcs crossing a vertex cut `S : ℕ → Bool`. -/
def cutCap (A : ℕ) (src dst cap : ℕ → ℕ) (S : ℕ → Bool) : ℕ :=
  ∑ e ∈ Finset.range A, if S (src e) && !(S (dst e)) then cap e else 0
lemma cutCap_def (A : ℕ) (src dst cap : ℕ → ℕ) (S : ℕ → Bool) :
    cutCap A src dst cap S =
      ∑ e ∈ Finset.range A, if S (src e) && !(S (dst e)) then cap e else 0 := rfl

private lemma netOut_eq_flowVal {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) {S : ℕ → Bool} (hS0 : S 0 = true) (hS1 : S 1 = false) :
    netOut A src dst f S = flowVal A src dst f := by
  have hsum : netOut A src dst f S =
      ∑ x ∈ Finset.range N, if S x then nodeNetOut A src dst f x else 0 := by
    dsimp only [netOut, nodeNetOut]
    have hswap : (∑ x ∈ Finset.range N, if S x then ∑ e ∈ Finset.range A,
          ((if src e = x then (f e : ℤ) else 0) - (if dst e = x then (f e : ℤ) else 0)) else 0) =
        ∑ e ∈ Finset.range A, ∑ x ∈ Finset.range N, if S x then
          ((if src e = x then (f e : ℤ) else 0) - (if dst e = x then (f e : ℤ) else 0)) else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
    rw [hswap]; refine Finset.sum_congr rfl fun e he ↦ ?_
    have hs : src e ∈ Finset.range N := Finset.mem_range.mpr (hsrc e (Finset.mem_range.mp he))
    have hd : dst e ∈ Finset.range N := Finset.mem_range.mpr (hdst e (Finset.mem_range.mp he))
    have h_ite : ∀ (a b : ℕ) (v : ℤ),
        (if a = b then v else 0) = (if b = a then v else 0) := fun a b v ↦ by
      by_cases h : a = b
      · subst h; rfl
      · simp [h, Ne.symm h]
    have h1 : (∑ x ∈ Finset.range N, if S x then ((if src e = x then (f e : ℤ) else 0) -
          (if dst e = x then (f e : ℤ) else 0)) else 0) =
        (∑ x ∈ Finset.range N, if x = src e then (if S x then (f e : ℤ) else 0) else 0) -
          ∑ x ∈ Finset.range N, if x = dst e then (if S x then (f e : ℤ) else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [h_ite (src e) x, h_ite (dst e) x]
      cases hSx : S x <;> split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq' (Finset.range N) (src e),
      Finset.sum_ite_eq' (Finset.range N) (dst e), ite_eq_left_iff.mpr (fun h ↦ absurd hs h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
    cases S (src e) <;> cases S (dst e) <;> simp
  rw [hsum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [hS0, flowVal]
  · intro x hx hx0
    rw [Finset.mem_range] at hx; split_ifs with hSx
    · exact hf.2 x hx hx0 fun h ↦ by subst h; simp [hS1] at hSx
    · rfl

/-- Weak flow–cut duality: every valid `0–1` flow value is bounded above by every `0–1` cut
capacity. -/
lemma flowVal_le_cutCap {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) {S : ℕ → Bool} (hS0 : S 0 = true) (hS1 : S 1 = false) :
    flowVal A src dst f ≤ (cutCap A src dst cap S : ℤ) := by
  rw [← netOut_eq_flowVal hN hsrc hdst hf hS0 hS1]; dsimp only [netOut, cutCap]; push_cast
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hfe : (f e : ℤ) ≤ cap e := by exact_mod_cast hf.1 e (Finset.mem_range.mp he)
  cases S (src e) <;> cases S (dst e) <;> simp; omega

private lemma cutCap_eq_flowVal_iff {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) {S : ℕ → Bool} (hS0 : S 0 = true) (hS1 : S 1 = false) :
    (cutCap A src dst cap S : ℤ) = flowVal A src dst f ↔
      ∀ r < 2 * A, rAct A cap f r = true → S (rSrc A src dst r) = true →
        S (rDst A src dst r) = true := by
  rw [← netOut_eq_flowVal hN hsrc hdst hf hS0 hS1]
  let term : ℕ → ℤ := fun e ↦ if S (src e) && !(S (dst e)) then (f e : ℤ)
    else if !(S (src e)) && S (dst e) then -(f e : ℤ) else 0
  let capTerm : ℕ → ℤ := fun e ↦ if S (src e) && !(S (dst e)) then (cap e : ℤ) else 0
  have hle : ∀ e ∈ Finset.range A, term e ≤ capTerm e := fun e he ↦ by
    have hfe : (f e : ℤ) ≤ cap e := by exact_mod_cast hf.1 e (Finset.mem_range.mp he)
    dsimp only [term, capTerm]; cases S (src e) <;> cases S (dst e) <;> simp; omega
  have hsum : (cutCap A src dst cap S : ℤ) = ∑ e ∈ Finset.range A, capTerm e := by
    dsimp only [cutCap, capTerm]; push_cast; rfl
  rw [hsum, show netOut A src dst f S = ∑ e ∈ Finset.range A, term e from rfl,
    eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro hall r hr hact hSr
    dsimp only [rAct, rSrc, rDst] at hact hSr ⊢; split_ifs at hact hSr ⊢ with hrA
    · have hterm := hall r (Finset.mem_range.mpr hrA)
      by_contra hSd
      simp only [term, capTerm, hSr, Bool.eq_false_iff.mpr hSd, Bool.not_false, Bool.and_self,
        ↓reduceIte] at hterm
      simp only [decide_eq_true_eq] at hact; omega
    · have hterm := hall (r - A) (Finset.mem_range.mpr (by omega))
      by_contra hSd
      simp only [term, capTerm, Bool.eq_false_iff.mpr hSd, hSr, Bool.false_and, Bool.not_false,
        Bool.and_self, ↓reduceIte, Bool.false_eq_true] at hterm
      simp only [decide_eq_true_eq] at hact; omega
  · intro hno e he; rw [Finset.mem_range] at he; dsimp only [term, capTerm]
    cases hSs : S (src e) <;> cases hSd : S (dst e)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_false]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self,
        neg_eq_zero, Int.natCast_eq_zero]
      have h1 := hno (A + e) (by omega)
      simp only [rAct, rSrc, rDst, show ¬(A + e < A) by omega, ↓reduceIte,
        Nat.add_sub_cancel_left, decide_eq_true_eq, hSd, hSs] at h1
      by_contra hnz; exact Bool.false_ne_true (h1 (by omega) trivial)
    · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Nat.cast_inj]
      have h1 := hno e (by omega)
      simp only [rAct, rSrc, rDst, he, ↓reduceIte, decide_eq_true_eq, hSs, hSd] at h1
      have hfe := hf.1 e he; by_contra hne; exact Bool.false_ne_true (h1 (by omega) trivial)
    · simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private lemma finset_closure_stabilize {N : ℕ} (step : Finset ℕ → Finset ℕ)
    (hsub : ∀ S, S ⊆ Finset.range N → step S ⊆ Finset.range N)
    (hmono : ∀ S, S ⊆ Finset.range N → S ⊆ step S)
    {S0 : Finset ℕ} (hS0 : S0 ⊆ Finset.range N) (hcard0 : 1 ≤ S0.card) :
    step (step^[N] S0) = step^[N] S0 := by
  have hsub_it : ∀ k, step^[k] S0 ⊆ Finset.range N := fun k ↦ by
    induction k with
    | zero => exact hS0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
  have hex : ∃ k < N, step^[k + 1] S0 = step^[k] S0 := by
    by_contra hnone; push Not at hnone
    have hcard : ∀ k ≤ N, k + 1 ≤ (step^[k] S0).card := fun k hk ↦ by
      induction k with
      | zero => exact hcard0
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hss : step^[k] S0 ⊂ step (step^[k] S0) := ssubset_iff_subset_ne.mpr
          ⟨hmono _ (hsub_it k), fun heq ↦ hnone k (by omega)
            (by rw [Function.iterate_succ_apply', ← heq])⟩
        have := Finset.card_lt_card hss; have := ih (by omega); omega
    have hleN : (step^[N] S0).card ≤ N :=
      (Finset.card_le_card (hsub_it N)).trans_eq (Finset.card_range N)
    have := hcard N le_rfl; omega
  obtain ⟨k0, _, hfix0⟩ := hex
  have hfix : ∀ d, step^[k0 + d] S0 = step^[k0] S0 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, Function.iterate_succ_apply', ih,
        ← Function.iterate_succ_apply' step k0 S0, hfix0]
  have hN_eq : step^[N] S0 = step^[k0] S0 := by
    rw [show N = k0 + (N - k0) by omega]; exact hfix (N - k0)
  rw [hN_eq, ← Function.iterate_succ_apply' step k0 S0, hfix0]

/-- One Bellman–Ford / BFS relaxation pass on residual distance table `dist`. -/
def bfsPass (N A : ℕ) (src dst cap f : ℕ → ℕ) (k : ℕ) (dist : ℕ → ℕ) (v : ℕ) : ℕ :=
  if dist v < N + 1 then dist v
  else if (List.range (2 * A)).any
      (fun r ↦ rAct A cap f r && decide (rDst A src dst r = v) &&
        decide (dist (rSrc A src dst r) < N + 1))
    then k + 1 else N + 1
lemma bfsPass_def (N A : ℕ) (src dst cap f : ℕ → ℕ) (k : ℕ) (dist : ℕ → ℕ) (v : ℕ) :
    bfsPass N A src dst cap f k dist v =
      if dist v < N + 1 then dist v
      else if (List.range (2 * A)).any
          (fun r ↦ rAct A cap f r && decide (rDst A src dst r = v) &&
            decide (dist (rSrc A src dst r) < N + 1))
        then k + 1 else N + 1 := rfl

/-- Bounded-step residual BFS distance from source `0` (`N + 1` denotes unreachable). -/
def bfsDist (N A : ℕ) (src dst cap f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun v ↦ if v = 0 then 0 else N + 1
  | k + 1 => bfsPass N A src dst cap f k (bfsDist N A src dst cap f k)
lemma bfsDist_zero (N A : ℕ) (src dst cap f : ℕ → ℕ) (v : ℕ) :
    bfsDist N A src dst cap f 0 v = if v = 0 then 0 else N + 1 := rfl
lemma bfsDist_succ (N A : ℕ) (src dst cap f : ℕ → ℕ) (k : ℕ) :
    bfsDist N A src dst cap f (k + 1) = bfsPass N A src dst cap f k (bfsDist N A src dst cap f k) :=
  rfl

/-- Invariant for `bfsDist`: bounded distances, source `0` at distance `0`, and predecessor arcs.
-/
lemma bfsDist_inv {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N) (k : ℕ) (hk : k ≤ N) :
    bfsDist N A src dst cap f k 0 = 0 ∧
    (∀ v < N, bfsDist N A src dst cap f k v ≤ N + 1) ∧
    (∀ v < N, bfsDist N A src dst cap f k v < N + 1 → bfsDist N A src dst cap f k v ≤ k) ∧
    (∀ v < N, bfsDist N A src dst cap f k v = 0 → v = 0) ∧
    (∀ v < N, 0 < bfsDist N A src dst cap f k v → bfsDist N A src dst cap f k v < N + 1 →
      ∃ r < 2 * A, rAct A cap f r = true ∧ rDst A src dst r = v ∧
        bfsDist N A src dst cap f k (rSrc A src dst r) < bfsDist N A src dst cap f k v) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun v _ ↦ ?_, fun v _ hlt ↦ ?_, fun v _ h0 ↦ ?_, fun v _ hpos hlt ↦ ?_⟩ <;>
      dsimp only [bfsDist] at * <;> split_ifs at * <;> omega
  | succ k ih =>
    rcases ih (by omega) with ⟨ih0, ihle, ihk, ihz, ihpred⟩
    have h0' : bfsDist N A src dst cap f (k + 1) 0 = 0 := by
      rw [bfsDist_succ]; dsimp only [bfsPass]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), ih0]
    refine ⟨h0', fun v hv ↦ ?_, fun v hv hlt ↦ ?_, fun v hv h0 ↦ ?_, fun v hv hpos hlt ↦ ?_⟩
    · rw [bfsDist_succ]; dsimp only [bfsPass]
      split_ifs with h1 <;> [exact h1.le; omega; exact le_rfl]
    · rw [bfsDist_succ] at hlt ⊢; dsimp only [bfsPass] at hlt ⊢
      split_ifs at hlt ⊢ with h1 <;>
        [exact (ihk v hv h1).trans (Nat.le_succ k); exact le_rfl; omega]
    · rw [bfsDist_succ] at h0; dsimp only [bfsPass] at h0
      split_ifs at h0; exact ihz v hv h0
    · rw [bfsDist_succ] at hpos hlt ⊢; dsimp only [bfsPass] at hpos hlt ⊢
      split_ifs at hpos hlt ⊢ with h1 h2
      · obtain ⟨r, hr, hact, hdst_r, hlt_r⟩ := ihpred v hv hpos h1
        refine ⟨r, hr, hact, hdst_r, ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hlt_r.trans h1) h)]; exact hlt_r
      · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨r, hr, ⟨hact, hdst_r⟩, hsrc_lt⟩ := h2
        refine ⟨r, hr, hact, hdst_r, ?_⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsrc_lt h)]
        exact (ihk _ (rSrc_lt hsrc hdst hr) hsrc_lt).trans_lt (Nat.lt_succ_self k)
      · omega

private lemma bfsDist_closed_at_N {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N) :
    ∀ r < 2 * A, rAct A cap f r = true →
      bfsDist N A src dst cap f N (rSrc A src dst r) < N + 1 →
      bfsDist N A src dst cap f N (rDst A src dst r) < N + 1 := by
  let step : Finset ℕ → Finset ℕ := fun S ↦
    S ∪ (Finset.range N).filter (fun v ↦ ∃ r < 2 * A,
      rAct A cap f r = true ∧ rDst A src dst r = v ∧ rSrc A src dst r ∈ S)
  let D : ℕ → Finset ℕ := fun k ↦
    (Finset.range N).filter (fun v ↦ bfsDist N A src dst cap f k v < N + 1)
  have hD_it : ∀ k ≤ N, D k = step^[k] {0} := fun k hk ↦ by
    induction k with
    | zero =>
      ext v; rw [Finset.mem_filter, Finset.mem_range, Function.iterate_zero_apply,
        Finset.mem_singleton]; dsimp only [bfsDist]
      exact ⟨fun ⟨_, h⟩ ↦ by split_ifs at h with h0 <;> [exact h0; omega],
        fun h ↦ ⟨by omega, by simp [h]⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih (by omega)]; ext v
      simp only [D, step, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      rw [bfsDist_succ]; dsimp only [bfsPass]
      by_cases hv : v < N
      · simp only [hv, true_and]
        by_cases hvm : bfsDist N A src dst cap f k v < N + 1
        · simp [hvm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvm)]
          simp only [hvm, false_or]
          split_ifs with hany
          · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
              decide_eq_true_eq] at hany
            obtain ⟨r, hr, ⟨hact, hdst_r⟩, hsrc_lt⟩ := hany
            exact iff_of_true (by omega) ⟨r, hr, hact, hdst_r, rSrc_lt hsrc hdst hr, hsrc_lt⟩
          · refine ⟨fun h ↦ by omega, fun ⟨r, hr, hact, hdst_r, _, hsrc_lt⟩ ↦ ?_⟩
            exfalso; apply hany
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨r, hr, ⟨hact, hdst_r⟩, hsrc_lt⟩
      · simp [hv]
  have hS0 : ({0} : Finset ℕ) ⊆ Finset.range N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
  have hstab := finset_closure_stabilize step
    (fun S _ ↦ Finset.union_subset (by exact ‹_›) (Finset.filter_subset _ _))
    (fun S _ ↦ Finset.subset_union_left) hS0 (by simp)
  rw [← hD_it N le_rfl] at hstab
  intro r hr hact hsrc_lt
  have hmem : rDst A src dst r ∈ step (D N) := Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rDst_lt hsrc hdst hr),
      r, hr, hact, rfl,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rSrc_lt hsrc hdst hr), hsrc_lt⟩⟩)
  rw [hstab] at hmem; exact (Finset.mem_filter.mp hmem).2

/-- One backward augmenting-path step from current vertex `st.1` along shortest residual arcs. -/
def traceStep (A : ℕ) (src dst cap f dist : ℕ → ℕ) (st : ℕ × (ℕ → Bool)) :
    ℕ × (ℕ → Bool) :=
  if st.1 = 0 then st
  else
    let r := firstMatch (2 * A) (fun r ↦ rAct A cap f r && decide (rDst A src dst r = st.1) &&
      decide (dist (rSrc A src dst r) < dist st.1))
    (rSrc A src dst r, fun j ↦ st.2 j || decide (j = r))
lemma traceStep_def (A : ℕ) (src dst cap f dist : ℕ → ℕ) (st : ℕ × (ℕ → Bool)) :
    traceStep A src dst cap f dist st =
      if st.1 = 0 then st
      else
        let r := firstMatch (2 * A) (fun r ↦ rAct A cap f r &&
          decide (rDst A src dst r = st.1) && decide (dist (rSrc A src dst r) < dist st.1))
        (rSrc A src dst r, fun j ↦ st.2 j || decide (j = r)) := rfl

/-- Backward augmenting-path reconstruction starting at sink `1`. -/
def traceRun (A : ℕ) (src dst cap f dist : ℕ → ℕ) : ℕ → ℕ × (ℕ → Bool)
  | 0 => (1, fun _ ↦ false)
  | k + 1 => traceStep A src dst cap f dist (traceRun A src dst cap f dist k)
lemma traceRun_zero (A : ℕ) (src dst cap f dist : ℕ → ℕ) :
    traceRun A src dst cap f dist 0 = (1, fun _ ↦ false) := rfl
lemma traceRun_succ (A : ℕ) (src dst cap f dist : ℕ → ℕ) (k : ℕ) :
    traceRun A src dst cap f dist (k + 1) =
      traceStep A src dst cap f dist (traceRun A src dst cap f dist k) := rfl

/-- Single unit augmenting step along a shortest `0–1` residual path if `1` is reachable. -/
def augStep (N A : ℕ) (src dst cap f : ℕ → ℕ) : ℕ → ℕ :=
  let dist := bfsDist N A src dst cap f N
  if dist 1 < N + 1 then
    let mask := (traceRun A src dst cap f dist N).2
    fun e ↦ if mask e then f e + 1 else if mask (A + e) then f e - 1 else f e
  else f
lemma augStep_def (N A : ℕ) (src dst cap f : ℕ → ℕ) :
    augStep N A src dst cap f =
      let dist := bfsDist N A src dst cap f N
      if dist 1 < N + 1 then
        let mask := (traceRun A src dst cap f dist N).2
        fun e ↦ if mask e then f e + 1 else if mask (A + e) then f e - 1 else f e
      else f := rfl

/-- Apply augmenting residual-arc subset `S` to flow `f`. -/
def applyArcs (A : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) (e : ℕ) : ℕ :=
  if e ∈ S then f e + 1 else if A + e ∈ S then f e - 1 else f e

private lemma nodeNetOut_applyArcs_insert {A : ℕ} {src dst cap f : ℕ → ℕ}
    {S : Finset ℕ} {r : ℕ} (hr : r < 2 * A)
    (hr_not : r ∉ S) (hopp_not : (if r < A then A + r else r - A) ∉ S)
    (hact : rAct A cap f r = true) (x : ℕ) :
    nodeNetOut A src dst (applyArcs A f (insert r S)) x =
      nodeNetOut A src dst (applyArcs A f S) x +
        (if rSrc A src dst r = x then 1 else 0) -
        (if rDst A src dst r = x then 1 else 0) := by
  let e0 := if r < A then r else r - A
  have he0 : e0 < A := by dsimp only [e0]; split_ifs <;> omega
  have hf_eq : r < A → e0 = r := fun h ↦ by
    dsimp only [e0]; exact ite_eq_left_iff.mpr fun n ↦ absurd h n
  have hr_eq : ¬ r < A → e0 = r - A := fun h ↦ by
    dsimp only [e0]; exact ite_eq_right_iff.mpr fun p ↦ absurd p h
  have hval : (applyArcs A f (insert r S) e0 : ℤ) - (applyArcs A f S e0 : ℤ) =
      if r < A then 1 else -1 := by
    by_cases hrA : r < A
    · have hAe : A + r ∉ S := by simpa [hrA] using hopp_not
      rw [hf_eq hrA, ite_eq_left_iff.mpr (fun h ↦ absurd hrA h)]
      simp only [applyArcs, Finset.mem_insert_self, ↓reduceIte, hr_not, hAe]; omega
    · have hsub_not : r - A ∉ S := by simpa [hrA] using hopp_not
      have hnot_ins : r - A ∉ insert r S := by simp [Finset.mem_insert, hsub_not]; omega
      have hpos : 0 < f (r - A) := by simpa [rAct, hrA, decide_eq_true_eq] using hact
      rw [hr_eq hrA, ite_eq_right_iff.mpr (fun h ↦ absurd h hrA)]
      simp only [applyArcs, hnot_ins, ↓reduceIte, show A + (r - A) = r by omega,
        Finset.mem_insert_self, hsub_not, hr_not]; omega
  have hdiff : nodeNetOut A src dst (applyArcs A f (insert r S)) x -
      nodeNetOut A src dst (applyArcs A f S) x =
      (if rSrc A src dst r = x then (1 : ℤ) else 0) -
        (if rDst A src dst r = x then 1 else 0) := by
    dsimp only [nodeNetOut]; rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem e0 (Finset.mem_range.mpr he0)]
    · have hmul : ((if src e0 = x then (applyArcs A f (insert r S) e0 : ℤ) else 0) -
            (if dst e0 = x then (applyArcs A f (insert r S) e0 : ℤ) else 0)) -
          ((if src e0 = x then (applyArcs A f S e0 : ℤ) else 0) -
            (if dst e0 = x then (applyArcs A f S e0 : ℤ) else 0)) =
          ((if src e0 = x then (1 : ℤ) else 0) - (if dst e0 = x then (1 : ℤ) else 0)) *
            ((applyArcs A f (insert r S) e0 : ℤ) - (applyArcs A f S e0 : ℤ)) := by
        by_cases hs : src e0 = x <;> by_cases hd : dst e0 = x <;> simp [hs, hd]; ring
      rw [hmul, hval]
      by_cases hrA : r < A
      · simp only [rSrc, rDst, ite_eq_left_iff.mpr (fun h ↦ absurd hrA h), hf_eq hrA]; ring
      · simp only [rSrc, rDst, ite_eq_right_iff.mpr (fun h ↦ absurd h hrA), hr_eq hrA]; ring
    · intro e he hee0
      rw [Finset.mem_range] at he
      have hne1 : e ≠ r := if hrA : r < A then by have := hf_eq hrA; omega else by omega
      have hne2 : A + e ≠ r := if hrA : r < A then by omega else by have := hr_eq hrA; omega
      have heq : applyArcs A f (insert r S) e = applyArcs A f S e := by
        simp only [applyArcs, Finset.mem_insert, hne1, hne2, false_or]
      rw [heq, sub_self]
  omega

lemma traceRun_inv {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : ∀ e < A, f e ≤ cap e)
    (hreach : bfsDist N A src dst cap f N 1 < N + 1) (k : ℕ) :
    ∃ S : Finset ℕ,
      (∀ r, (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).2 r = true ↔ r ∈ S) ∧
      (∀ r ∈ S, r < 2 * A ∧ rAct A cap f r = true ∧
        bfsDist N A src dst cap f N
          (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 ≤
          bfsDist N A src dst cap f N (rSrc A src dst r) ∧
        bfsDist N A src dst cap f N (rSrc A src dst r) <
          bfsDist N A src dst cap f N (rDst A src dst r)) ∧
      (∀ e < A, ¬ (e ∈ S ∧ A + e ∈ S)) ∧
      (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 < N ∧
      ((traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 = 0 ∨
        bfsDist N A src dst cap f N
          (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 + k ≤
          bfsDist N A src dst cap f N 1) ∧
      (∀ e < A, applyArcs A f S e ≤ cap e) ∧
      (∀ x, nodeNetOut A src dst (applyArcs A f S) x = nodeNetOut A src dst f x +
        (if (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 = x then 1 else 0) -
        (if 1 = x then 1 else 0)) := by
  let dist := bfsDist N A src dst cap f N
  obtain ⟨_, _, _, hdz, hdpred⟩ := bfsDist_inv hN hsrc hdst N le_rfl (cap := cap) (f := f)
  induction k with
  | zero =>
    refine ⟨∅, fun r ↦ by simp [traceRun], fun r hr ↦ by simp at hr,
      fun e _ h ↦ by simp at h, by dsimp only [traceRun]; omega,
      Or.inr (by simp [traceRun]),
      fun e he ↦ by simpa [applyArcs] using hf e he, fun x ↦ by
        rw [show applyArcs A f ∅ = f from funext fun e ↦ by simp [applyArcs]]
        dsimp only [traceRun]; exact (add_sub_cancel_right _ _).symm⟩
  | succ k ih =>
    obtain ⟨S, hSm, hSprop, hSopp, hcurr_lt, hdist_dec, hcapS, hnetS⟩ := ih
    set st := traceRun A src dst cap f dist k
    by_cases hcurr0 : st.1 = 0
    · have hst : traceRun A src dst cap f dist (k + 1) = st := by
        change traceStep A src dst cap f dist st = st
        dsimp only [traceStep]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hcurr0 h)
      refine ⟨S, fun r ↦ hst ▸ hSm r, fun r hr ↦ hst ▸ hSprop r hr, hSopp,
        by rw [hst]; exact hcurr_lt, Or.inl (hst ▸ hcurr0), hcapS,
        fun x ↦ by rw [hst]; exact hnetS x⟩
    · have hdist_le_k : dist st.1 + k ≤ dist 1 := hdist_dec.resolve_left hcurr0
      have hcurr_dist_pos : 0 < dist st.1 :=
        Nat.pos_of_ne_zero fun h0 ↦ hcurr0 (hdz st.1 hcurr_lt h0)
      obtain ⟨r0, hr0, hact0, hdst0, hsrc0⟩ :=
        hdpred st.1 hcurr_lt hcurr_dist_pos (lt_of_le_of_lt (by omega) hreach)
      let P : ℕ → Bool := fun r ↦ rAct A cap f r && decide (rDst A src dst r = st.1) &&
        decide (dist (rSrc A src dst r) < dist st.1)
      have hexP : (List.range (2 * A)).any P = true := by
        simp only [List.any_eq_true, List.mem_range, P, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨r0, hr0, ⟨hact0, hdst0⟩, hsrc0⟩
      obtain ⟨hr_lt, hPr⟩ := firstMatch_spec hexP
      set rStar := firstMatch (2 * A) P
      simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hPr
      rcases hPr with ⟨⟨hactS, hdstS⟩, hsrcS⟩
      have hrStar_not : rStar ∉ S := fun hm ↦ by
        have := (hSprop rStar hm).2.2.1; dsimp only [dist] at hsrcS; omega
      have hopp_eq : rDst A src dst (if rStar < A then A + rStar else rStar - A) =
          rSrc A src dst rStar := by
        by_cases hrA : rStar < A
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrA h)]
          simp [rDst, rSrc, hrA, show ¬ A + rStar < A by omega]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrA)]
          simp [rDst, rSrc, hrA, show rStar - A < A by omega]
      have hopp_not : (if rStar < A then A + rStar else rStar - A) ∉ S := fun hm ↦ by
        have h1 := (hSprop _ hm).2.2.1; have h2 := (hSprop _ hm).2.2.2
        rw [hopp_eq] at h2; dsimp only [dist] at hsrcS; omega
      have hstep_eq : traceRun A src dst cap f dist (k + 1) =
          (rSrc A src dst rStar, fun j ↦ st.2 j || decide (j = rStar)) := by
        change traceStep A src dst cap f dist st = _
        dsimp only [traceStep]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcurr0
      refine ⟨insert rStar S, fun r ↦ ?_, fun r hr ↦ ?_, fun e he hboth ↦ ?_, ?_, ?_,
          fun e he ↦ ?_, fun x ↦ ?_⟩
      · rw [hstep_eq, Finset.mem_insert]
        simp only [Bool.or_eq_true, decide_eq_true_eq, hSm r]; tauto
      · rw [hstep_eq]; dsimp only; rw [Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact ⟨hr_lt, hactS, le_rfl, hdstS.symm ▸ hsrcS⟩
        · obtain ⟨a, b, c, d⟩ := hSprop r hr; exact ⟨a, b, hsrcS.le.trans c, d⟩
      · rw [Finset.mem_insert, Finset.mem_insert] at hboth
        rcases hboth with ⟨h1 | h1, h2 | h2⟩
        · omega
        · exact hopp_not (by rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h1 ▸ he) h), ← h1]; exact h2)
        · exact hopp_not (by
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : ¬ rStar < A))]
            simpa [show rStar - A = e by omega] using h1)
        · exact hSopp e he ⟨h1, h2⟩
      · rw [hstep_eq]; exact rSrc_lt hsrc hdst hr_lt
      · rw [hstep_eq]; dsimp only; dsimp only [dist] at hdist_le_k hsrcS ⊢
        exact Or.inr (by omega)
      · by_cases he1 : e = rStar
        · subst he1; simp only [applyArcs, Finset.mem_insert_self, ↓reduceIte]
          simpa [rAct, he] using hactS
        · by_cases he2 : A + e = rStar
          · have he_not : e ∉ S := fun h ↦ hopp_not (by
              rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega : ¬ rStar < A))]
              simpa [show rStar - A = e by omega] using h)
            have : applyArcs A f (insert rStar S) e = f e - 1 := by
              simp [applyArcs, Finset.mem_insert, he1, he2, he_not]
            rw [this]; exact (Nat.sub_le (f e) 1).trans (hf e he)
          · simp only [applyArcs, Finset.mem_insert, he1, he2, false_or]
            exact hcapS e he
      · rw [hstep_eq]; dsimp only
        rw [nodeNetOut_applyArcs_insert hr_lt hrStar_not hopp_not hactS x, hnetS x, hdstS]; ring

private lemma traceRun_fst_lt {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : ∀ e < A, f e ≤ cap e)
    (hreach : bfsDist N A src dst cap f N 1 < N + 1) (k : ℕ) :
    (traceRun A src dst cap f (bfsDist N A src dst cap f N) k).1 < N :=
  (traceRun_inv hN hsrc hdst hf hreach k).choose_spec.2.2.2.1

private lemma augStep_spec {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) :
    IsFlow N A src dst cap (augStep N A src dst cap f) ∧
    (if bfsDist N A src dst cap f N 1 < N + 1
     then flowVal A src dst (augStep N A src dst cap f) = flowVal A src dst f + 1
     else augStep N A src dst cap f = f) := by
  let dist := bfsDist N A src dst cap f N
  by_cases hreach : dist 1 < N + 1
  · obtain ⟨_, _, hdle, hdz, _⟩ := bfsDist_inv hN hsrc hdst N le_rfl (cap := cap) (f := f)
    obtain ⟨S, hSm, _, _, hcurr_lt, hdist_dec, hcapS, hnetS⟩ :=
      traceRun_inv hN hsrc hdst hf.1 hreach N
    have hcurrN0 : (traceRun A src dst cap f dist N).1 = 0 := by
      rcases hdist_dec with h0 | hle
      · exact h0
      · by_contra hne
        have hpos : 0 < dist (traceRun A src dst cap f dist N).1 :=
          Nat.pos_of_ne_zero fun h0 ↦ hne (hdz _ hcurr_lt h0)
        have hNle : dist 1 ≤ N := hdle 1 (by omega) hreach
        dsimp only [dist] at hpos hle hNle; omega
    have haug_eq : augStep N A src dst cap f = applyArcs A f S := by
      dsimp only [augStep]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hreach h)]
      ext e; dsimp only [applyArcs]
      by_cases he : e ∈ S <;> by_cases hAe : A + e ∈ S <;>
        simp only [he, hAe, ↓reduceIte, (hSm e).mpr, (hSm (A + e)).mpr]
      · simp [mt (hSm e).mp he]
      · simp [mt (hSm e).mp he, mt (hSm (A + e)).mp hAe]
    rw [haug_eq]; refine ⟨⟨hcapS, fun x hx hx0 hx1 ↦ ?_⟩, ?_⟩
    · rw [hnetS x, hcurrN0, ite_eq_right_iff.mpr (fun h ↦ absurd h hx0.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx1.symm), hf.2 x hx hx0 hx1]; ring
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hreach h)]
      dsimp only [flowVal]; rw [hnetS 0, hcurrN0]; simp
  · have haug_eq : augStep N A src dst cap f = f := by
      dsimp only [augStep]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h hreach)
    refine ⟨by rw [haug_eq]; exact hf, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hreach)]; exact haug_eq

/-- Iterated `augStep` starting from the zero flow (`k` augmenting iterations). -/
def maxFlowRun (N A : ℕ) (src dst cap : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => augStep N A src dst cap (maxFlowRun N A src dst cap k)
lemma maxFlowRun_zero (N A : ℕ) (src dst cap : ℕ → ℕ) (e : ℕ) :
    maxFlowRun N A src dst cap 0 e = 0 := rfl
lemma maxFlowRun_succ (N A : ℕ) (src dst cap : ℕ → ℕ) (k : ℕ) :
    maxFlowRun N A src dst cap (k + 1) =
      augStep N A src dst cap (maxFlowRun N A src dst cap k) := rfl

/-- After `B + 1` augmenting steps (when `cutCap ≤ B` at `{0}`), `maxFlowRun` produces a valid
flow with no remaining augmenting path. -/
lemma maxFlowRun_spec {N A : ℕ} (hN : 2 ≤ N) {src dst cap : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N) (B : ℕ)
    (hB : cutCap A src dst cap (fun v ↦ decide (v = 0)) ≤ B) :
    IsFlow N A src dst cap (maxFlowRun N A src dst cap (B + 1)) ∧
    bfsDist N A src dst cap (maxFlowRun N A src dst cap (B + 1)) N 1 = N + 1 := by
  have hvalid : ∀ k, IsFlow N A src dst cap (maxFlowRun N A src dst cap k) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ _ _ ↦ by simp [nodeNetOut, maxFlowRun]⟩
    | succ k ih => exact (augStep_spec hN hsrc hdst ih).1
  have hle_B : flowVal A src dst (maxFlowRun N A src dst cap (B + 1)) ≤ (B : ℤ) :=
    (flowVal_le_cutCap hN hsrc hdst (hvalid (B + 1)) (S := fun v ↦ decide (v = 0))
      (by decide) (by decide)).trans (by exact_mod_cast hB)
  have hnot_reach :
      ¬ bfsDist N A src dst cap (maxFlowRun N A src dst cap (B + 1)) N 1 < N + 1 := by
    intro hlt
    have hall : ∀ m ≤ B + 1,
        bfsDist N A src dst cap (maxFlowRun N A src dst cap m) N 1 < N + 1 := by
      by_contra hbad; push Not at hbad; obtain ⟨j, hj, hj_not⟩ := hbad
      have hfrozen : ∀ d, maxFlowRun N A src dst cap (j + d) = maxFlowRun N A src dst cap j := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          have hstep := (augStep_spec hN hsrc hdst (hvalid (j + d))).2
          rw [ite_eq_right_iff.mpr (fun h ↦ by rw [ih] at h; omega)] at hstep
          change augStep N A src dst cap (maxFlowRun N A src dst cap (j + d)) = _
          rw [hstep, ih]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have heq := hd ▸ hfrozen d; rw [heq] at hlt; omega
    have hfval : ∀ m ≤ B + 1, flowVal A src dst (maxFlowRun N A src dst cap m) = (m : ℤ) := by
      intro m hm; induction m with
      | zero => simp [flowVal, nodeNetOut, maxFlowRun]
      | succ m ih =>
        have hstep := (augStep_spec hN hsrc hdst (hvalid m)).2
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hall m (by omega)) h)] at hstep
        change flowVal A src dst (augStep N A src dst cap (maxFlowRun N A src dst cap m)) = _
        rw [hstep, ih (by omega)]; push_cast; ring
    have := hfval (B + 1) le_rfl; omega
  have hleN1 := (bfsDist_inv hN hsrc hdst N le_rfl
    (cap := cap) (f := maxFlowRun N A src dst cap (B + 1))).2.1 1 (by omega)
  exact ⟨hvalid (B + 1), by omega⟩

/-- One backward reachability step in the residual graph from sink `1`. -/
def reachPass (A : ℕ) (src dst cap f : ℕ → ℕ) (reach : ℕ → Bool) (v : ℕ) : Bool :=
  reach v || (List.range (2 * A)).any
    (fun r ↦ rAct A cap f r && decide (rSrc A src dst r = v) && reach (rDst A src dst r))
lemma reachPass_def (A : ℕ) (src dst cap f : ℕ → ℕ) (reach : ℕ → Bool) (v : ℕ) :
    reachPass A src dst cap f reach v =
      (reach v || (List.range (2 * A)).any
        (fun r ↦ rAct A cap f r && decide (rSrc A src dst r = v) &&
          reach (rDst A src dst r))) := rfl

/-- Vertices reaching sink `1` within `k` residual arcs. -/
def canReachT (A : ℕ) (src dst cap f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0 => fun v ↦ decide (v = 1)
  | k + 1 => reachPass A src dst cap f (canReachT A src dst cap f k)
lemma canReachT_zero (A : ℕ) (src dst cap f : ℕ → ℕ) (v : ℕ) :
    canReachT A src dst cap f 0 v = decide (v = 1) := rfl
lemma canReachT_succ (A : ℕ) (src dst cap f : ℕ → ℕ) (k : ℕ) :
    canReachT A src dst cap f (k + 1) =
      reachPass A src dst cap f (canReachT A src dst cap f k) := rfl

private lemma canReachT_spec {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hno : bfsDist N A src dst cap f N 1 = N + 1) :
    canReachT A src dst cap f N 1 = true ∧
    canReachT A src dst cap f N 0 = false ∧
    (∀ r < 2 * A, rAct A cap f r = true →
      canReachT A src dst cap f N (rDst A src dst r) = true →
      canReachT A src dst cap f N (rSrc A src dst r) = true) := by
  have h1 : ∀ k, canReachT A src dst cap f k 1 = true := fun k ↦ by
    induction k with | zero => simp [canReachT] | succ k ih => simp [canReachT, reachPass, ih]
  have hdisj : ∀ k v, v < N → canReachT A src dst cap f k v = true →
      bfsDist N A src dst cap f N v = N + 1 := fun k ↦ by
    induction k with
    | zero => intro v _ hv; simp only [canReachT, decide_eq_true_eq] at hv; subst hv; exact hno
    | succ k ih =>
      intro v hv hpass
      change reachPass A src dst cap f (canReachT A src dst cap f k) v = true at hpass
      simp only [reachPass, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hpass
      rcases hpass with h | ⟨r, hr, ⟨hact, rfl⟩, hdst_k⟩
      · exact ih v hv h
      · by_contra hne
        have hlt : bfsDist N A src dst cap f N (rSrc A src dst r) < N + 1 := by
          have := (bfsDist_inv hN hsrc hdst N le_rfl (cap := cap) (f := f)).2.1 _ hv; omega
        have hdst_eq := ih (rDst A src dst r) (rDst_lt hsrc hdst hr) hdst_k
        have := bfsDist_closed_at_N hN hsrc hdst r hr hact hlt; omega
  have h0 : canReachT A src dst cap f N 0 = false := by
    by_contra hne
    have := hdisj N 0 (by omega) (Bool.eq_true_of_not_eq_false hne)
    have := (bfsDist_inv hN hsrc hdst N le_rfl (cap := cap) (f := f)).1; omega
  let step : Finset ℕ → Finset ℕ := fun S ↦
    S ∪ (Finset.range N).filter (fun v ↦ ∃ r < 2 * A,
      rAct A cap f r = true ∧ rSrc A src dst r = v ∧ rDst A src dst r ∈ S)
  let R : ℕ → Finset ℕ := fun k ↦ (Finset.range N).filter (fun v ↦ canReachT A src dst cap f k v)
  have hR_it : ∀ k, R k = step^[k] {1} := fun k ↦ by
    induction k with
    | zero =>
      ext v; simp only [R, Function.iterate_zero, id_eq, Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton, canReachT, decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]; ext v
      simp only [R, step, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      change (v < N ∧ reachPass A src dst cap f (canReachT A src dst cap f k) v = true) ↔ _
      simp only [reachPass, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨fun ⟨hv, h⟩ ↦ h.elim (fun hk ↦ Or.inl ⟨hv, hk⟩)
          (fun ⟨r, hr, ⟨ha, hs⟩, hd⟩ ↦ Or.inr ⟨hv, r, hr, ha, hs, rDst_lt hsrc hdst hr, hd⟩),
        fun h ↦ h.elim (fun ⟨hv, hk⟩ ↦ ⟨hv, Or.inl hk⟩)
          (fun ⟨hv, r, hr, ha, hs, _, hd⟩ ↦ ⟨hv, Or.inr ⟨r, hr, ⟨ha, hs⟩, hd⟩⟩)⟩
  have hS1 : ({1} : Finset ℕ) ⊆ Finset.range N :=
    Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))
  have hstab := finset_closure_stabilize step
    (fun S _ ↦ Finset.union_subset (by exact ‹_›) (Finset.filter_subset _ _))
    (fun S _ ↦ Finset.subset_union_left) hS1 (by simp)
  rw [← hR_it N] at hstab
  refine ⟨h1 N, h0, fun r hr hact hdst_r ↦ ?_⟩
  have hmem : rSrc A src dst r ∈ step (R N) := Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rSrc_lt hsrc hdst hr), r, hr, hact, rfl,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (rDst_lt hsrc hdst hr), hdst_r⟩⟩)
  rw [hstab] at hmem; exact (Finset.mem_filter.mp hmem).2

/-- Inclusion-maximal minimum `0–1` cut (complement of vertices able to reach sink `1` in the
residual graph). -/
def maxMinCut (N A : ℕ) (src dst cap f : ℕ → ℕ) (v : ℕ) : Bool :=
  decide (v < N) && !(canReachT A src dst cap f N v)
lemma maxMinCut_def (N A : ℕ) (src dst cap f : ℕ → ℕ) (v : ℕ) :
    maxMinCut N A src dst cap f v = (decide (v < N) && !(canReachT A src dst cap f N v)) := rfl

/-- Optimality and inclusion-maximality of `maxMinCut` among all minimum `0–1` cuts. -/
lemma maxMinCut_spec {N A : ℕ} (hN : 2 ≤ N) {src dst cap f : ℕ → ℕ}
    (hsrc : ∀ e < A, src e < N) (hdst : ∀ e < A, dst e < N)
    (hf : IsFlow N A src dst cap f) (hno : bfsDist N A src dst cap f N 1 = N + 1) :
    maxMinCut N A src dst cap f 0 = true ∧
    maxMinCut N A src dst cap f 1 = false ∧
    (∀ S : ℕ → Bool, S 0 = true → S 1 = false →
      cutCap A src dst cap (maxMinCut N A src dst cap f) ≤ cutCap A src dst cap S) ∧
    (∀ S : ℕ → Bool, S 0 = true → S 1 = false →
      cutCap A src dst cap S ≤ cutCap A src dst cap (maxMinCut N A src dst cap f) →
      ∀ v < N, S v = true → maxMinCut N A src dst cap f v = true) := by
  obtain ⟨h1, h0, hclosed⟩ := canReachT_spec hN hsrc hdst hno
  have hM0 : maxMinCut N A src dst cap f 0 = true := by simp [maxMinCut, h0, show 0 < N by omega]
  have hM1 : maxMinCut N A src dst cap f 1 = false := by simp [maxMinCut, h1]
  have hM_eq : (cutCap A src dst cap (maxMinCut N A src dst cap f) : ℤ) = flowVal A src dst f := by
    rw [cutCap_eq_flowVal_iff hN hsrc hdst hf hM0 hM1]
    intro r hr hact hSr
    simp only [maxMinCut, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hSr ⊢
    exact ⟨rDst_lt hsrc hdst hr, by_contra fun hne ↦ Bool.false_ne_true
      (hSr.2.symm.trans (hclosed r hr hact (Bool.eq_true_of_not_eq_false hne)))⟩
  refine ⟨hM0, hM1, fun S hS0 hS1 ↦ ?_, fun S hS0 hS1 hle v hv hSv ↦ ?_⟩
  · have hweak := flowVal_le_cutCap hN hsrc hdst hf hS0 hS1; omega
  · have hweak := flowVal_le_cutCap hN hsrc hdst hf hS0 hS1
    have hSno := (cutCap_eq_flowVal_iff hN hsrc hdst hf hS0 hS1).mp (by omega)
    have hreach_false :
        ∀ k u, u < N → canReachT A src dst cap f k u = true → S u = false := fun k ↦ by
      induction k with
      | zero => intro u _ hu; simp only [canReachT, decide_eq_true_eq] at hu; subst hu; exact hS1
      | succ k ih =>
        intro u _ hu
        change reachPass A src dst cap f (canReachT A src dst cap f k) u = true at hu
        simp only [reachPass, Bool.or_eq_true, List.any_eq_true, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq] at hu
        rcases hu with hu | ⟨r, hr, ⟨hact, rfl⟩, hdk⟩
        · exact ih u (by omega) hu
        · by_contra hne
          have hSd := hSno r hr hact (Bool.eq_true_of_not_eq_false hne)
          rw [ih _ (rDst_lt hsrc hdst hr) hdk] at hSd; exact Bool.false_ne_true hSd
    simp only [maxMinCut, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨hv, by_contra fun hne ↦ Bool.false_ne_true
      (hreach_false N v hv (Bool.eq_true_of_not_eq_false hne) |>.symm.trans hSv)⟩

end AbstractFlow

end Papers.arxiv_2503_15723
