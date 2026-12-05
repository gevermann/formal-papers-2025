module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Collage Systems and Internal Collage Systems

This module defines strings, half-open slices, string repetitions, collage systems, internal
collage systems, bidirectional macro schemes, and the compressibility measures `c(T)`, `ĉ(T)`,
and `b(T)` from Section 2 of *On the Smallest Size of Internal Collage Systems*
(`arXiv:2509.11602`).

## Main definitions

* `Papers.arxiv_2509_11602.slice`: 0-indexed half-open substring `T[b..e)` corresponding to
  1-indexed `T[b+1..e+1)` in `main.tex`.
* `Papers.arxiv_2509_11602.repeatStr`: `r`-fold repetition `w^r` of a string `w`.
* `Papers.arxiv_2509_11602.CollageRule`: atomic, concatenation, repetition, and truncation rules.
* `Papers.arxiv_2509_11602.CollageSystem`: acyclic collage system with valid repetition
  exponents (`r ≥ 3`) and valid nonempty truncation intervals (`b < e ≤ |⟨y⟩|`).
* `Papers.arxiv_2509_11602.CollageSystem.expand`: unique string `⟨X⟩` derived from nonterminal
  `X`.
* `Papers.arxiv_2509_11602.CollageSystem.IsUseful`: absence of useless nonterminals.
* `Papers.arxiv_2509_11602.CollageSystem.IsInternal`: reachability of every nonterminal from
  the starting nonterminal without truncation rules.
* `Papers.arxiv_2509_11602.smallestCollageSize`: smallest collage system size `c(T)`.
* `Papers.arxiv_2509_11602.smallestICSSize`: smallest internal collage system size `ĉ(T)`.
* `Papers.arxiv_2509_11602.BidirectionalScheme` and
  `Papers.arxiv_2509_11602.smallestBidirectionalSize`: bidirectional macro schemes and `b(T)`.

## Main results

* `Papers.arxiv_2509_11602.CollageSystem.length_expand_pos`: every nonterminal derives a
  nonempty string.
* `Papers.arxiv_2509_11602.exists_internal_of_ne_nil`: every nonempty string admits an internal
  collage system.
* `Papers.arxiv_2509_11602.smallestCollageSize_le_smallestICSSize`: `c(T) ≤ ĉ(T)`.
* `Papers.arxiv_2509_11602.smallestCollageSize_eq_useful`: restricting to useful collage systems
  does not change `c(T)`.
-/

public section

namespace Papers.arxiv_2509_11602

section Strings

variable {α : Type*}

/-- The 0-indexed half-open substring `T[b..e)` of a string `T`. -/
@[expose] def slice (T : List α) (b e : ℕ) : List α :=
  (T.drop b).take (e - b)

/-- The `r`-fold repetition `w^r` of a string `w`. -/
@[expose] def repeatStr (w : List α) (r : ℕ) : List α :=
  (List.replicate r w).flatten

@[simp]
theorem slice_nil (b e : ℕ) : slice ([] : List α) b e = [] := by
  simp [slice]

theorem slice_eq_nil_of_le {T : List α} {b e : ℕ} (h : e ≤ b) : slice T b e = [] := by
  simp [slice, Nat.sub_eq_zero_of_le h]

@[simp]
theorem slice_self (T : List α) (b : ℕ) : slice T b b = [] :=
  slice_eq_nil_of_le le_rfl

@[simp]
theorem slice_zero_length (T : List α) : slice T 0 T.length = T := by
  simp [slice]

theorem length_slice {T : List α} {b e : ℕ} (he : e ≤ T.length) :
    (slice T b e).length = e - b := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem length_slice_le (T : List α) (b e : ℕ) : (slice T b e).length ≤ e - b := by
  simp [slice]

theorem getElem_slice {T : List α} {b e i : ℕ} (hi : i < (slice T b e).length) :
    (slice T b e)[i] = T[b + i]'(by
      simp only [slice, List.length_take, List.length_drop] at hi
      omega) := by
  simp [slice]

theorem slice_eq_iff {T₁ T₂ : List α} {b₁ e₁ b₂ e₂ : ℕ}
    (he₁ : e₁ ≤ T₁.length) (he₂ : e₂ ≤ T₂.length) :
    slice T₁ b₁ e₁ = slice T₂ b₂ e₂ ↔
      e₁ - b₁ = e₂ - b₂ ∧
        ∀ (k : ℕ) (hk₁ : b₁ + k < e₁) (hk₂ : b₂ + k < e₂),
          T₁[b₁ + k]'(by omega) = T₂[b₂ + k]'(by omega) := by
  rw [List.ext_getElem_iff]
  constructor
  · rintro ⟨hlen, hget⟩
    rw [length_slice he₁, length_slice he₂] at hlen
    refine ⟨hlen, fun k hk₁ hk₂ => ?_⟩
    have h1 : k < (slice T₁ b₁ e₁).length := by rw [length_slice he₁]; omega
    have h2 : k < (slice T₂ b₂ e₂).length := by rw [length_slice he₂]; omega
    have h := hget k h1 h2
    simpa only [getElem_slice] using h
  · rintro ⟨hlen, hget⟩
    refine ⟨by rw [length_slice he₁, length_slice he₂]; exact hlen, fun k hk₁ hk₂ => ?_⟩
    rw [getElem_slice, getElem_slice]
    have h1 : k < e₁ - b₁ := by rwa [length_slice he₁] at hk₁
    have h2 : k < e₂ - b₂ := by rwa [length_slice he₂] at hk₂
    exact hget k (by omega) (by omega)

theorem slice_append_slice {T : List α} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    slice T a b ++ slice T b c = slice T a c := by
  simp only [slice]
  have h1 : T.drop b = (T.drop a).drop (b - a) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [h1]
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2, List.take_add]

theorem slice_slice {T : List α} {b e b' e' : ℕ} (he' : e' ≤ e - b) :
    slice (slice T b e) b' e' = slice T (b + b') (b + e') := by
  simp only [slice]
  rw [List.drop_take, List.drop_drop, List.take_take]
  have h1 : min (e' - b') (e - b - b') = e' - b' := Nat.min_eq_left (by omega)
  have h2 : b + e' - (b + b') = e' - b' := by omega
  rw [h1, h2]

theorem slice_append_left {u v : List α} {b e : ℕ} (he : e ≤ u.length) :
    slice (u ++ v) b e = slice u b e := by
  simp only [slice]
  by_cases hbu : b ≤ u.length
  · rw [List.drop_append_of_le_length hbu, List.take_append_of_le_length (by
      rw [List.length_drop]; omega)]
  · have hbe : e ≤ b := by omega
    simp [Nat.sub_eq_zero_of_le hbe]

theorem slice_append_right {u v : List α} {b e : ℕ} (hb : u.length ≤ b) :
    slice (u ++ v) b e = slice v (b - u.length) (e - u.length) := by
  simp only [slice]
  rw [List.drop_append]
  have hsub : u.length - b = 0 := Nat.sub_eq_zero_of_le hb
  simp only [List.drop_eq_nil_of_le hb, List.nil_append]
  congr 1
  omega

theorem slice_singleton {T : List α} {i : ℕ} (hi : i < T.length) :
    slice T i (i + 1) = [T[i]] := by
  apply List.ext_getElem
  · simp [length_slice (Nat.succ_le_of_lt hi)]
  · intro k hk₁ hk₂
    have hk0 : k = 0 := by simpa using hk₂
    subst hk0
    simp [getElem_slice]

theorem slice_eq_of_append {u v w : List α} :
    slice (u ++ v ++ w) u.length (u.length + v.length) = v := by
  rw [List.append_assoc, slice_append_right le_rfl]
  simp [slice_append_left le_rfl]

theorem mem_of_mem_slice {T : List α} {b e : ℕ} {a : α} (h : a ∈ slice T b e) : a ∈ T :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

@[simp]
theorem repeatStr_zero (w : List α) : repeatStr w 0 = [] := rfl

@[simp]
theorem repeatStr_one (w : List α) : repeatStr w 1 = w := by
  simp [repeatStr]

theorem repeatStr_two (w : List α) : repeatStr w 2 = w ++ w := by
  simp [repeatStr]

theorem repeatStr_succ_left (w : List α) (r : ℕ) :
    repeatStr w (r + 1) = w ++ repeatStr w r := by
  simp [repeatStr, List.replicate_succ]

theorem repeatStr_add (w : List α) (r₁ r₂ : ℕ) :
    repeatStr w (r₁ + r₂) = repeatStr w r₁ ++ repeatStr w r₂ := by
  simp only [repeatStr, List.replicate_add, List.flatten_append]

theorem repeatStr_succ_right (w : List α) (r : ℕ) :
    repeatStr w (r + 1) = repeatStr w r ++ w := by
  rw [repeatStr_add, repeatStr_one]

@[simp]
theorem length_repeatStr (w : List α) (r : ℕ) : (repeatStr w r).length = r * w.length := by
  induction r with
  | zero => simp
  | succ r ih => simp [repeatStr_succ_left, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_repeatStr {w : List α} {r : ℕ} {a : α} :
    a ∈ repeatStr w r ↔ r ≠ 0 ∧ a ∈ w := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [repeatStr_succ_left, List.mem_append, ih]
    constructor
    · rintro (h | ⟨_, h⟩) <;> exact ⟨Nat.succ_ne_zero _, h⟩
    · rintro ⟨_, h⟩; exact Or.inl h

theorem getElem_repeatStr {w : List α} {r i : ℕ} (hi : i < (repeatStr w r).length) :
    (repeatStr w r)[i] = w[i % w.length]'(by
      have hw : 0 < w.length := by
        rw [length_repeatStr] at hi
        exact Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
      exact Nat.mod_lt _ hw) := by
  induction r generalizing i with
  | zero => simp at hi
  | succ r ih =>
    simp only [repeatStr_succ_left]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left hlt]
      simp [Nat.mod_eq_of_lt hlt]
    · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      have hi' : i - w.length < (repeatStr w r).length := by
        simp only [length_repeatStr] at hi ⊢
        rw [Nat.succ_mul] at hi
        omega
      rw [ih hi']
      have hmod : (i - w.length) % w.length = i % w.length := by
        have h := Nat.add_mod_right (i - w.length) w.length
        rw [Nat.sub_add_cancel hge] at h
        exact h.symm
      congr 1

theorem slice_repeatStr_single {w : List α} {r q b e : ℕ}
    (hq : q < r) (hb : q * w.length ≤ b) (he : e ≤ (q + 1) * w.length) :
    slice (repeatStr w r) b e = slice w (b - q * w.length) (e - q * w.length) := by
  have hr : r = q + 1 + (r - q - 1) := by omega
  rw [hr, repeatStr_add, repeatStr_add, repeatStr_one]
  have h1 : e ≤ (repeatStr w q ++ w).length := by
    simp only [List.length_append, length_repeatStr]
    linarith
  rw [slice_append_left h1]
  have h2 : (repeatStr w q).length ≤ b := by
    simpa only [length_repeatStr] using hb
  rw [slice_append_right h2]
  simp only [length_repeatStr]

theorem slice_repeatStr_block_range {w : List α} {r c₁ c₂ : ℕ}
    (hc₁ : c₁ ≤ c₂) (hc₂ : c₂ ≤ r) :
    slice (repeatStr w r) (c₁ * w.length) (c₂ * w.length) = repeatStr w (c₂ - c₁) := by
  have hr : r = c₁ + (c₂ - c₁) + (r - c₂) := by omega
  rw [hr, repeatStr_add, repeatStr_add]
  have hlen1 : (repeatStr w c₁).length = c₁ * w.length := length_repeatStr w c₁
  have hlen2 : (repeatStr w (c₂ - c₁)).length = (c₂ - c₁) * w.length :=
    length_repeatStr w (c₂ - c₁)
  have hsum : c₁ * w.length + (c₂ - c₁) * w.length = c₂ * w.length := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hc₁]
  rw [← hsum, ← hlen1, ← hlen2, slice_eq_of_append]

/-- Equivalence characterizing a Type-B repetition factor `T[i..i+ℓ) = (T[i'..i))^{ℓ/p}` via
the overlapping substring equality `T[i'..i'+ℓ) = T[i..i+ℓ)` with `p = i - i'`. -/
theorem slice_eq_repeatStr_iff_overlap {T : List α} {i' i ℓ : ℕ}
    (hlt : i' < i) (hdiv : (i - i') ∣ ℓ) (hbound : i + ℓ ≤ T.length) :
    slice T i (i + ℓ) = repeatStr (slice T i' i) (ℓ / (i - i')) ↔
      slice T i' (i' + ℓ) = slice T i (i + ℓ) := by
  set p := i - i' with hp_def
  have hp : 0 < p := by omega
  have hlen_u : (slice T i' i).length = p := length_slice (by omega)
  have hq : ℓ / p * p = ℓ := Nat.div_mul_cancel hdiv
  have hlen_s : (slice T i (i + ℓ)).length = ℓ := by
    rw [length_slice hbound]; omega
  have hlen_r : (repeatStr (slice T i' i) (ℓ / p)).length = ℓ := by
    rw [length_repeatStr, hlen_u, hq]
  constructor
  · intro hrep
    rw [slice_eq_iff (by omega) (by omega)]
    refine ⟨by omega, fun k hk₁ hk₂ => ?_⟩
    have hk_lt : k < ℓ := by omega
    have hget_rep : ∀ m (hm : m < ℓ),
        T[i + m]'(by omega) = T[i' + m % p]'(by have := Nat.mod_lt m hp; omega) := by
      intro m hm
      have hm_mod : m % p < p := Nat.mod_lt m hp
      have h1 : (slice T i (i + ℓ))[m]'(by omega) = T[i + m]'(by omega) := getElem_slice _
      have h2 : (slice T i (i + ℓ))[m]'(by omega) =
          (repeatStr (slice T i' i) (ℓ / p))[m]'(by omega) := by
        simp [hrep]
      rw [← h1, h2, getElem_repeatStr, getElem_slice]
      congr 1
      simp only [hlen_u]
    by_cases hkp : k < p
    · rw [hget_rep k hk_lt]
      congr 1
      simp [Nat.mod_eq_of_lt hkp]
    · have hge : p ≤ k := Nat.le_of_not_lt hkp
      have hk_mod : k % p < p := Nat.mod_lt k hp
      have hmod : (k - p) % p = k % p := by
        have h := Nat.add_mod_right (k - p) p
        rw [Nat.sub_add_cancel hge] at h
        exact h.symm
      have heq : i' + k = i + (k - p) := by omega
      calc T[i' + k]'(by omega)
          = T[i + (k - p)]'(by omega) := by congr 1
        _ = T[i' + (k - p) % p]'(by omega) := hget_rep (k - p) (by omega)
        _ = T[i' + k % p]'(by omega) := by congr 1; omega
        _ = T[i + k]'(by omega) := (hget_rep k hk_lt).symm
  · intro hover
    rw [List.ext_getElem_iff]
    refine ⟨by omega, fun k hk₁ hk₂ => ?_⟩
    rw [getElem_slice, getElem_repeatStr, getElem_slice]
    have hstep : ∀ (m : ℕ) (hm : m < ℓ),
        T[i + m]'(by omega) = T[i' + m % p]'(by have := Nat.mod_lt m hp; omega) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        have hm_mod : m % p < p := Nat.mod_lt m hp
        have hov_eq : T[i' + m]'(by omega) = T[i + m]'(by omega) := by
          have h := (slice_eq_iff (by omega) (by omega)).mp hover
          exact h.2 m (by omega) (by omega)
        by_cases hmp : m < p
        · rw [← hov_eq]
          congr 1
          simp [Nat.mod_eq_of_lt hmp]
        · have hge : p ≤ m := Nat.le_of_not_lt hmp
          have hlt' : m - p < m := by omega
          have hmod : (m - p) % p = m % p := by
            have h := Nat.add_mod_right (m - p) p
            rw [Nat.sub_add_cancel hge] at h
            exact h.symm
          have heq : i' + m = i + (m - p) := by omega
          calc T[i + m]'(by omega)
              = T[i' + m]'(by omega) := hov_eq.symm
            _ = T[i + (m - p)]'(by omega) := by congr 1
            _ = T[i' + (m - p) % p]'(by omega) := ih (m - p) hlt' (by omega)
            _ = T[i' + m % p]'(by omega) := by congr 1; omega
    have hk_lt : k < ℓ := by omega
    have hres := hstep k hk_lt
    simpa only [hlen_u] using hres

end Strings

section CollageSystems

variable {α : Type*}

/-- Production rules of a collage system over alphabet `α`. Nonterminals are indexed by `ℕ`,
with validity bounds enforced on `CollageSystem`. -/
inductive CollageRule (α : Type*) : Type _
  /-- Atomic rule `X → a` deriving `[a]`. -/
  | atomic (a : α)
  /-- Concatenation rule `X → Y Z` deriving `⟨Y⟩ ++ ⟨Z⟩`. -/
  | concat (y z : ℕ)
  /-- Repetition rule `X → Y^r` deriving `⟨Y⟩^r` (with `r ≥ 3`). -/
  | rep (y r : ℕ)
  /-- Truncation rule `X → Y[b..e)` (0-indexed half-open) deriving `⟨Y⟩[b..e)`. -/
  | trunc (y b e : ℕ)
  deriving DecidableEq

/-- Boolean test for whether a rule is atomic. -/
@[expose] def CollageRule.isAtomic : CollageRule α → Bool
  | .atomic _ => true
  | _ => false

/-- Boolean test for whether a rule is a truncation rule. -/
@[expose] def CollageRule.isTrunc : CollageRule α → Bool
  | .trunc _ _ _ => true
  | _ => false

@[simp] theorem CollageRule.isAtomic_atomic (a : α) : (CollageRule.atomic a).isAtomic = true := rfl
@[simp] theorem CollageRule.isAtomic_concat (y z : ℕ) :
    (CollageRule.concat y z : CollageRule α).isAtomic = false := rfl
@[simp] theorem CollageRule.isAtomic_rep (y r : ℕ) :
    (CollageRule.rep y r : CollageRule α).isAtomic = false := rfl
@[simp] theorem CollageRule.isAtomic_trunc (y b e : ℕ) :
    (CollageRule.trunc y b e : CollageRule α).isAtomic = false := rfl

@[simp] theorem CollageRule.isTrunc_atomic (a : α) : (CollageRule.atomic a).isTrunc = false := rfl
@[simp] theorem CollageRule.isTrunc_concat (y z : ℕ) :
    (CollageRule.concat y z : CollageRule α).isTrunc = false := rfl
@[simp] theorem CollageRule.isTrunc_rep (y r : ℕ) :
    (CollageRule.rep y r : CollageRule α).isTrunc = false := rfl
@[simp] theorem CollageRule.isTrunc_trunc (y b e : ℕ) :
    (CollageRule.trunc y b e : CollageRule α).isTrunc = true := rfl

/-- Auxiliary length evaluator for topologically ordered collage rules. -/
def ruleLenAux {size : ℕ} (rule : Fin size → CollageRule α) : ℕ → ℕ
  | x =>
    if hx : x < size then
      match rule ⟨x, hx⟩ with
      | .atomic _ => 1
      | .concat y z =>
          (if y < x then ruleLenAux rule y else 0) +
          (if z < x then ruleLenAux rule z else 0)
      | .rep y r => r * (if y < x then ruleLenAux rule y else 0)
      | .trunc _ b e => e - b
    else 0

/-- Auxiliary string expander for topologically ordered collage rules. -/
def ruleExpandAux {size : ℕ} (rule : Fin size → CollageRule α) : ℕ → List α
  | x =>
    if hx : x < size then
      match rule ⟨x, hx⟩ with
      | .atomic a => [a]
      | .concat y z =>
          (if y < x then ruleExpandAux rule y else []) ++
          (if z < x then ruleExpandAux rule z else [])
      | .rep y r => repeatStr (if y < x then ruleExpandAux rule y else []) r
      | .trunc y b e => slice (if y < x then ruleExpandAux rule y else []) b e
    else []

theorem ruleLenAux_atomic {size : ℕ} {rule : Fin size → CollageRule α} {x : ℕ}
    (hx : x < size) {a : α} (hr : rule ⟨x, hx⟩ = .atomic a) :
    ruleLenAux rule x = 1 := by
  rw [ruleLenAux]; simp only [hx, ↓reduceDIte, hr]

theorem ruleLenAux_concat {size : ℕ} {rule : Fin size → CollageRule α} {x : ℕ}
    (hx : x < size) {y z : ℕ} (hr : rule ⟨x, hx⟩ = .concat y z) (hy : y < x) (hz : z < x) :
    ruleLenAux rule x = ruleLenAux rule y + ruleLenAux rule z := by
  rw [ruleLenAux]; simp only [hx, ↓reduceDIte, hr, hy, hz, ↓reduceIte]

theorem ruleLenAux_rep {size : ℕ} {rule : Fin size → CollageRule α} {x : ℕ}
    (hx : x < size) {y r : ℕ} (hr : rule ⟨x, hx⟩ = .rep y r) (hy : y < x) :
    ruleLenAux rule x = r * ruleLenAux rule y := by
  rw [ruleLenAux]; simp only [hx, ↓reduceDIte, hr, hy, ↓reduceIte]

theorem ruleLenAux_trunc {size : ℕ} {rule : Fin size → CollageRule α} {x : ℕ}
    (hx : x < size) {y b e : ℕ} (hr : rule ⟨x, hx⟩ = .trunc y b e) :
    ruleLenAux rule x = e - b := by
  rw [ruleLenAux]; simp only [hx, ↓reduceDIte, hr]

/-- A collage system of size `size` over alphabet `α` with nonterminals `0, …, size - 1`
sorted in topological order (`y < x` for every referenced nonterminal `y`), repetition exponents
`r ≥ 3`, and valid nonempty truncation intervals `b < e ≤ |⟨y⟩|`. -/
@[ext]
structure CollageSystem (α : Type*) where
  /-- Number of nonterminals `m`. -/
  size : ℕ
  /-- Starting nonterminal. -/
  start : Fin size
  /-- Unique production rule for each nonterminal. -/
  rule : Fin size → CollageRule α
  /-- Topological acyclicity and `r ≥ 3` for repetition rules. -/
  acyclic : ∀ x : Fin size, match rule x with
    | .atomic _ => True
    | .concat y z => y < x.1 ∧ z < x.1
    | .rep y r => y < x.1 ∧ 3 ≤ r
    | .trunc y _ _ => y < x.1
  /-- Truncation bounds: `b < e ≤ |⟨y⟩|` for every truncation rule `x → y[b..e)`. -/
  trunc_valid : ∀ x : Fin size, match rule x with
    | .trunc y b e => b < e ∧ e ≤ ruleLenAux rule y
    | _ => True

namespace CollageSystem

/-- The expanded length `|⟨x⟩|` of nonterminal `x`. -/
def expandLen (G : CollageSystem α) (x : Fin G.size) : ℕ :=
  ruleLenAux G.rule x.1

/-- The derived string `⟨x⟩` of nonterminal `x`. -/
def expand (G : CollageSystem α) (x : Fin G.size) : List α :=
  ruleExpandAux G.rule x.1

/-- `G` derives string `T` when its starting nonterminal expands to `T`. -/
def Derives (G : CollageSystem α) (T : List α) : Prop :=
  G.expand G.start = T

theorem derives_iff (G : CollageSystem α) (T : List α) :
    G.Derives T ↔ G.expand G.start = T := by rfl

theorem expandLen_eq_ruleLenAux (G : CollageSystem α) (x : Fin G.size) :
    G.expandLen x = ruleLenAux G.rule x.1 := by rfl

theorem trunc_bound (G : CollageSystem α) {x : Fin G.size} {y b e : ℕ}
    (hr : G.rule x = .trunc y b e) :
    b < e ∧
      e ≤ G.expandLen ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h) x.2⟩ := by
  have h := G.trunc_valid x
  rw [hr] at h
  exact h

theorem expandLen_atomic (G : CollageSystem α) {x : Fin G.size} {a : α}
    (hr : G.rule x = .atomic a) : G.expandLen x = 1 := by
  unfold expandLen
  rw [ruleLenAux]
  simp only [x.2, ↓reduceDIte, hr]

theorem expandLen_concat (G : CollageSystem α) {x : Fin G.size} {y z : ℕ}
    (hr : G.rule x = .concat y z) :
    G.expandLen x =
      G.expandLen ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.1) x.2⟩ +
      G.expandLen ⟨z, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.2) x.2⟩ := by
  have h := G.acyclic x
  rw [hr] at h
  unfold expandLen
  rw [ruleLenAux]
  simp only [x.2, ↓reduceDIte, hr, h.1, h.2, ↓reduceIte]

theorem expandLen_rep (G : CollageSystem α) {x : Fin G.size} {y r : ℕ}
    (hr : G.rule x = .rep y r) :
    G.expandLen x =
      r * G.expandLen ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.1) x.2⟩ := by
  have h := G.acyclic x
  rw [hr] at h
  unfold expandLen
  rw [ruleLenAux]
  simp only [x.2, ↓reduceDIte, hr, h.1, ↓reduceIte]

theorem expandLen_trunc (G : CollageSystem α) {x : Fin G.size} {y b e : ℕ}
    (hr : G.rule x = .trunc y b e) : G.expandLen x = e - b := by
  unfold expandLen
  rw [ruleLenAux]
  simp only [x.2, ↓reduceDIte, hr]

theorem expand_atomic (G : CollageSystem α) {x : Fin G.size} {a : α}
    (hr : G.rule x = .atomic a) : G.expand x = [a] := by
  unfold expand
  rw [ruleExpandAux]
  simp only [x.2, ↓reduceDIte, hr]

theorem expand_concat (G : CollageSystem α) {x : Fin G.size} {y z : ℕ}
    (hr : G.rule x = .concat y z) :
    G.expand x =
      G.expand ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.1) x.2⟩ ++
      G.expand ⟨z, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.2) x.2⟩ := by
  have h := G.acyclic x
  rw [hr] at h
  unfold expand
  rw [ruleExpandAux]
  simp only [x.2, ↓reduceDIte, hr, h.1, h.2, ↓reduceIte]

theorem expand_rep (G : CollageSystem α) {x : Fin G.size} {y r : ℕ}
    (hr : G.rule x = .rep y r) :
    G.expand x =
      repeatStr
        (G.expand ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h.1) x.2⟩) r := by
  have h := G.acyclic x
  rw [hr] at h
  unfold expand
  rw [ruleExpandAux]
  simp only [x.2, ↓reduceDIte, hr, h.1, ↓reduceIte]

theorem expand_trunc (G : CollageSystem α) {x : Fin G.size} {y b e : ℕ}
    (hr : G.rule x = .trunc y b e) :
    G.expand x =
      slice
        (G.expand ⟨y, lt_trans (by have h := G.acyclic x; rw [hr] at h; exact h) x.2⟩) b e := by
  have h := G.acyclic x
  rw [hr] at h
  unfold expand
  rw [ruleExpandAux]
  simp only [x.2, ↓reduceDIte, hr, h, ↓reduceIte]

theorem length_expand (G : CollageSystem α) (x : Fin G.size) :
    (G.expand x).length = G.expandLen x := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    have htv := G.trunc_valid ⟨n, hn⟩
    cases hr : G.rule ⟨n, hn⟩ with
    | atomic a =>
      rw [G.expand_atomic hr, G.expandLen_atomic hr]; rfl
    | concat y z =>
      rw [hr] at hac
      rw [G.expand_concat hr, G.expandLen_concat hr, List.length_append]
      rw [ih y hac.1 (lt_trans hac.1 hn), ih z hac.2 (lt_trans hac.2 hn)]
    | rep y r =>
      rw [hr] at hac
      rw [G.expand_rep hr, G.expandLen_rep hr, length_repeatStr]
      rw [ih y hac.1 (lt_trans hac.1 hn)]
    | trunc y b e =>
      rw [hr] at hac htv
      rw [G.expand_trunc hr, G.expandLen_trunc hr]
      have hlen : (G.expand ⟨y, lt_trans hac hn⟩).length = G.expandLen ⟨y, lt_trans hac hn⟩ :=
        ih y hac (lt_trans hac hn)
      exact length_slice (by rw [hlen]; exact htv.2)

theorem expandLen_pos (G : CollageSystem α) (x : Fin G.size) : 0 < G.expandLen x := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    have htv := G.trunc_valid ⟨n, hn⟩
    cases hr : G.rule ⟨n, hn⟩ with
    | atomic a => rw [G.expandLen_atomic hr]; omega
    | concat y z =>
      rw [hr] at hac
      rw [G.expandLen_concat hr]
      have hy := ih y hac.1 (lt_trans hac.1 hn)
      omega
    | rep y r =>
      rw [hr] at hac
      rw [G.expandLen_rep hr]
      have hy := ih y hac.1 (lt_trans hac.1 hn)
      exact Nat.mul_pos (by omega) hy
    | trunc y b e =>
      rw [hr] at htv
      rw [G.expandLen_trunc hr]
      omega

theorem length_expand_pos (G : CollageSystem α) (x : Fin G.size) : 0 < (G.expand x).length := by
  rw [G.length_expand x]
  exact G.expandLen_pos x

theorem expand_ne_nil (G : CollageSystem α) (x : Fin G.size) : G.expand x ≠ [] :=
  List.ne_nil_of_length_pos (G.length_expand_pos x)

theorem derives_ne_nil {G : CollageSystem α} {T : List α} (h : G.Derives T) : T ≠ [] := by
  rw [← h]
  exact G.expand_ne_nil G.start

/-- Direct reference relation: `x` refers to `y` on the right-hand side of its rule. -/
def RefersTo (G : CollageSystem α) (x y : Fin G.size) : Prop :=
  match G.rule x with
  | .atomic _ => False
  | .concat y' z' => y.1 = y' ∨ y.1 = z'
  | .rep y' _ => y.1 = y'
  | .trunc y' _ _ => y.1 = y'

/-- Non-truncation reference relation: `x` refers to `y` via a concatenation or repetition rule. -/
def NonTruncChild (G : CollageSystem α) (x y : Fin G.size) : Prop :=
  match G.rule x with
  | .atomic _ => False
  | .concat y' z' => y.1 = y' ∨ y.1 = z'
  | .rep y' _ => y.1 = y'
  | .trunc _ _ _ => False

theorem nonTruncChild_atomic_iff (G : CollageSystem α) {x y : Fin G.size} {a : α}
    (hr : G.rule x = .atomic a) : ¬ G.NonTruncChild x y := by
  unfold NonTruncChild; simp [hr]

theorem nonTruncChild_concat_iff (G : CollageSystem α) {x y : Fin G.size} {y' z' : ℕ}
    (hr : G.rule x = .concat y' z') :
    G.NonTruncChild x y ↔ y.1 = y' ∨ y.1 = z' := by
  unfold NonTruncChild; simp [hr]

theorem nonTruncChild_rep_iff (G : CollageSystem α) {x y : Fin G.size} {y' r : ℕ}
    (hr : G.rule x = .rep y' r) :
    G.NonTruncChild x y ↔ y.1 = y' := by
  unfold NonTruncChild; simp [hr]

theorem nonTruncChild_trunc_iff (G : CollageSystem α) {x y : Fin G.size} {y' b e : ℕ}
    (hr : G.rule x = .trunc y' b e) : ¬ G.NonTruncChild x y := by
  unfold NonTruncChild; simp [hr]

theorem refersTo_lt {G : CollageSystem α} {x y : Fin G.size} (h : G.RefersTo x y) : y.1 < x.1 := by
  have hac := G.acyclic x
  unfold RefersTo at h
  cases hr : G.rule x with
  | atomic _ => rw [hr] at h; exact False.elim h
  | concat y' z' =>
    rw [hr] at hac h
    rcases h with rfl | rfl
    · exact hac.1
    · exact hac.2
  | rep y' r =>
    rw [hr] at hac h
    rw [h]
    exact hac.1
  | trunc y' b e =>
    rw [hr] at hac h
    rw [h]
    exact hac

theorem nonTruncChild_implies_refersTo {G : CollageSystem α} {x y : Fin G.size}
    (h : G.NonTruncChild x y) : G.RefersTo x y := by
  unfold NonTruncChild at h
  unfold RefersTo
  cases hr : G.rule x with
  | atomic _ => simp only [hr] at h
  | concat _ _ => simpa only [hr] using h
  | rep _ _ => simpa only [hr] using h
  | trunc _ _ _ => simp only [hr] at h

theorem nonTruncChild_lt {G : CollageSystem α} {x y : Fin G.size}
    (h : G.NonTruncChild x y) : y.1 < x.1 :=
  G.refersTo_lt (G.nonTruncChild_implies_refersTo h)

theorem reflTransGen_refersTo_le {G : CollageSystem α} {x y : Fin G.size}
    (h : Relation.ReflTransGen G.RefersTo x y) : y.1 ≤ x.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (Nat.le_of_lt (G.refersTo_lt hstep)) ih

theorem reflTransGen_nonTruncChild_le {G : CollageSystem α} {x y : Fin G.size}
    (h : Relation.ReflTransGen G.NonTruncChild x y) : y.1 ≤ x.1 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (Nat.le_of_lt (G.nonTruncChild_lt hstep)) ih

/-- `G` has no useless nonterminals: every nonterminal is reachable from `start` via rules. -/
def IsUseful (G : CollageSystem α) : Prop :=
  ∀ x : Fin G.size, Relation.ReflTransGen G.RefersTo G.start x

/-- `G` is an internal collage system: every nonterminal is reachable from `start` without using
truncation rules. -/
def IsInternal (G : CollageSystem α) : Prop :=
  ∀ x : Fin G.size, Relation.ReflTransGen G.NonTruncChild G.start x

theorem isInternal_iff (G : CollageSystem α) :
    G.IsInternal ↔ ∀ x : Fin G.size, Relation.ReflTransGen G.NonTruncChild G.start x := by rfl

theorem isUseful_iff (G : CollageSystem α) :
    G.IsUseful ↔ ∀ x : Fin G.size, Relation.ReflTransGen G.RefersTo G.start x := by rfl

theorem IsInternal.isUseful {G : CollageSystem α} (h : G.IsInternal) : G.IsUseful := by
  intro x
  induction h x with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (G.nonTruncChild_implies_refersTo hstep)

theorem start_val_eq_sub_one_of_isUseful {G : CollageSystem α} (h : G.IsUseful) :
    G.start.1 = G.size - 1 := by
  have hpos : 0 < G.size := Fin.pos G.start
  have hle : G.size - 1 ≤ G.start.1 :=
    G.reflTransGen_refersTo_le (h ⟨G.size - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩)
  omega

/-- Number of atomic rules `σ` in `G`. -/
def numAtomic (G : CollageSystem α) : ℕ :=
  (Finset.univ.filter fun x : Fin G.size => (G.rule x).isAtomic).card

/-- Number of truncation rules `m_tr` in `G`. -/
def numTrunc (G : CollageSystem α) : ℕ :=
  (Finset.univ.filter fun x : Fin G.size => (G.rule x).isTrunc).card

theorem numAtomic_eq_card (G : CollageSystem α) :
    G.numAtomic = (Finset.univ.filter fun x : Fin G.size => (G.rule x).isAtomic).card := by rfl

theorem numTrunc_eq_card (G : CollageSystem α) :
    G.numTrunc = (Finset.univ.filter fun x : Fin G.size => (G.rule x).isTrunc).card := by rfl

theorem numAtomic_add_numTrunc_le (G : CollageSystem α) :
    G.numAtomic + G.numTrunc ≤ G.size := by
  unfold numAtomic numTrunc
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin G.size => (G.rule x).isAtomic)
      (Finset.univ.filter fun x : Fin G.size => (G.rule x).isTrunc) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    cases hr : G.rule x <;> simp [hr] at hx₁ hx₂
  rw [← Finset.card_union_of_disjoint hdisj]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Every character occurring in `⟨x⟩` is derived by some atomic rule reachable from `x`. -/
theorem exists_atomic_of_mem_expand (G : CollageSystem α) {x : Fin G.size} {a : α}
    (ha : a ∈ G.expand x) :
    ∃ y : Fin G.size, Relation.ReflTransGen G.RefersTo x y ∧ G.rule y = .atomic a := by
  rcases x with ⟨n, hn⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hac := G.acyclic ⟨n, hn⟩
    cases hr : G.rule ⟨n, hn⟩ with
    | atomic b =>
      rw [G.expand_atomic hr] at ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact ⟨⟨n, hn⟩, .refl, hr⟩
    | concat y z =>
      rw [hr] at hac
      rw [G.expand_concat hr, List.mem_append] at ha
      rcases ha with hy | hz
      · obtain ⟨w, hw, hwa⟩ := ih y hac.1 (lt_trans hac.1 hn) hy
        refine ⟨w, .head ?_ hw, hwa⟩
        unfold RefersTo; rw [hr]; exact Or.inl rfl
      · obtain ⟨w, hw, hwa⟩ := ih z hac.2 (lt_trans hac.2 hn) hz
        refine ⟨w, .head ?_ hw, hwa⟩
        unfold RefersTo; rw [hr]; exact Or.inr rfl
    | rep y r =>
      rw [hr] at hac
      rw [G.expand_rep hr, mem_repeatStr] at ha
      obtain ⟨w, hw, hwa⟩ := ih y hac.1 (lt_trans hac.1 hn) ha.2
      refine ⟨w, .head ?_ hw, hwa⟩
      unfold RefersTo; rw [hr]
    | trunc y b e =>
      rw [hr] at hac
      rw [G.expand_trunc hr] at ha
      obtain ⟨w, hw, hwa⟩ := ih y hac (lt_trans hac hn) (mem_of_mem_slice ha)
      refine ⟨w, .head ?_ hw, hwa⟩
      unfold RefersTo; rw [hr]

/-- For an internal collage system, `⟨y⟩` is a substring of `⟨x⟩` whenever `x` reaches `y`
without truncation rules; in particular every character of `⟨y⟩` occurs in `⟨x⟩`. -/
theorem mem_expand_of_nonTruncChild {G : CollageSystem α} {x y : Fin G.size}
    (h : G.NonTruncChild x y) {a : α} (ha : a ∈ G.expand y) : a ∈ G.expand x := by
  have hac := G.acyclic x
  unfold NonTruncChild at h
  cases hr : G.rule x with
  | atomic _ => rw [hr] at h; exact False.elim h
  | concat y' z' =>
    rw [hr] at hac h
    rw [G.expand_concat hr, List.mem_append]
    rcases h with hy | hz
    · left
      have heq : (⟨y', lt_trans hac.1 x.2⟩ : Fin G.size) = y := Fin.ext hy.symm
      rwa [heq]
    · right
      have heq : (⟨z', lt_trans hac.2 x.2⟩ : Fin G.size) = y := Fin.ext hz.symm
      rwa [heq]
  | rep y' r =>
    rw [hr] at hac h
    rw [G.expand_rep hr, mem_repeatStr]
    refine ⟨by omega, ?_⟩
    have heq : (⟨y', lt_trans hac.1 x.2⟩ : Fin G.size) = y := Fin.ext h.symm
    rwa [heq]
  | trunc _ _ _ => rw [hr] at h; exact False.elim h

theorem mem_expand_of_reflTransGen_nonTruncChild {G : CollageSystem α} {x y : Fin G.size}
    (h : Relation.ReflTransGen G.NonTruncChild x y) {a : α} (ha : a ∈ G.expand y) :
    a ∈ G.expand x := by
  induction h with
  | refl => exact ha
  | tail _ hstep ih => exact ih (G.mem_expand_of_nonTruncChild hstep ha)

/-- The number of distinct symbols in a string `T`. -/
def alphabetSize [DecidableEq α] (T : List α) : ℕ :=
  T.toFinset.card

theorem alphabetSize_eq [DecidableEq α] (T : List α) :
    alphabetSize T = T.toFinset.card := by rfl

/-- In any collage system deriving `T`, the number of atomic rules is at least the number of
distinct symbols in `T`. -/
theorem alphabetSize_le_numAtomic [DecidableEq α] {G : CollageSystem α} {T : List α}
    (hT : G.Derives T) : alphabetSize T ≤ G.numAtomic := by
  unfold alphabetSize numAtomic
  set S := Finset.univ.filter fun x : Fin G.size => (G.rule x).isAtomic
  have hsub : T.toFinset ⊆ S.image (fun x => (G.expand x).head (G.expand_ne_nil x)) := by
    intro a ha
    rw [List.mem_toFinset, ← hT] at ha
    obtain ⟨y, _, hya⟩ := G.exists_atomic_of_mem_expand ha
    refine Finset.mem_image.mpr ⟨y, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ y, by rw [hya]; rfl⟩
    · have hexp : G.expand y = [a] := G.expand_atomic hya
      simp [hexp]
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Construct a trivial internal collage system for any nonempty string `T` using only atomic
and concatenation rules (one atomic rule per distinct symbol plus `|T| - 1` concatenations). -/
def trivialInternal [DecidableEq α] {T : List α} (hT : T ≠ []) : CollageSystem α :=
  let chars : List α := T.dedup
  have hchars_pos : 0 < chars.length := by
    cases h : T with
    | nil => exact False.elim (hT h)
    | cons a l =>
      have ha : a ∈ chars := List.mem_dedup.mpr (by simp [h])
      exact List.length_pos_of_mem ha
  let σ := chars.length
  let n := T.length
  have hn : 0 < n := List.length_pos_of_ne_nil hT
  have hidx_lt : ∀ a ∈ T, chars.idxOf a < σ := fun a ha =>
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr ha)
  let sz : ℕ := σ + (n - 1)
  have hsz_pos : 0 < sz := by omega
  let ruleFn : Fin sz → CollageRule α := fun x =>
    if hx : x.1 < σ then
      .atomic (chars[x.1]'hx)
    else
      let k := x.1 - σ
      have hk : k + 1 < n := by omega
      let leftIdx := if k = 0 then chars.idxOf (T[0]'hn) else σ + (k - 1)
      let rightIdx := chars.idxOf (T[k + 1]'hk)
      .concat leftIdx rightIdx
  { size := sz
    start := ⟨sz - 1, Nat.sub_lt hsz_pos Nat.zero_lt_one⟩
    rule := ruleFn
    acyclic := by
      intro x
      by_cases hx : x.1 < σ
      · simp [ruleFn, hx]
      · simp only [ruleFn, hx, ↓reduceDIte]
        have hk : x.1 - σ + 1 < n := by omega
        refine ⟨?_, ?_⟩
        · by_cases hk0 : x.1 - σ = 0
          · simp only [hk0, ↓reduceIte]
            exact lt_of_lt_of_le (hidx_lt _ (List.getElem_mem hn)) (Nat.le_of_not_lt hx)
          · simp only [hk0, ↓reduceIte]
            omega
        · exact lt_of_lt_of_le (hidx_lt _ (List.getElem_mem hk)) (Nat.le_of_not_lt hx)
    trunc_valid := by
      intro x
      by_cases hx : x.1 < σ <;> simp [ruleFn, hx] }

theorem trivialInternal_derives [DecidableEq α] {T : List α} (hT : T ≠ []) :
    (trivialInternal hT).Derives T := by
  set chars : List α := T.dedup
  set σ := chars.length
  set n := T.length
  have hn : 0 < n := List.length_pos_of_ne_nil hT
  have hsz : (trivialInternal hT).size = σ + (n - 1) := rfl
  have hidx_lt : ∀ a ∈ T, chars.idxOf a < σ := fun a ha =>
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr ha)
  have hchars_get : ∀ a (ha : a ∈ T), chars[chars.idxOf a]'(hidx_lt a ha) = a := fun a ha =>
    List.getElem_idxOf (hidx_lt a ha)
  have hatom : ∀ (i : ℕ) (hi : i < σ),
      (trivialInternal hT).expand ⟨i, by rw [hsz]; omega⟩ = [chars[i]'hi] := by
    intro i hi
    apply CollageSystem.expand_atomic
    simp [trivialInternal, chars, σ, hi]
  have hpref : ∀ (k : ℕ) (hk : k + 1 < n),
      (trivialInternal hT).expand ⟨σ + k, by rw [hsz]; omega⟩ = T.take (k + 2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hrule : (trivialInternal hT).rule ⟨σ + 0, by rw [hsz]; omega⟩ =
          .concat (chars.idxOf (T[0]'hn)) (chars.idxOf (T[1]'hk)) := by
        simp [trivialInternal, chars, σ]
      rw [(trivialInternal hT).expand_concat hrule]
      rw [hatom _ (hidx_lt _ (List.getElem_mem hn)), hatom _ (hidx_lt _ (List.getElem_mem hk))]
      rw [hchars_get _ (List.getElem_mem hn), hchars_get _ (List.getElem_mem hk)]
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        have hi_lt : i < 2 := by simpa using hi₁
        interval_cases i <;> simp
    | succ k ih =>
      intro hk
      have hk' : k + 1 < n := by omega
      have hrule : (trivialInternal hT).rule ⟨σ + (k + 1), by rw [hsz]; omega⟩ =
          .concat (σ + k) (chars.idxOf (T[k + 2]'hk)) := by
        simp [trivialInternal, chars, σ]
      rw [(trivialInternal hT).expand_concat hrule]
      rw [ih hk', hatom _ (hidx_lt _ (List.getElem_mem hk)),
        hchars_get _ (List.getElem_mem hk)]
      exact (List.take_succ_eq_append_getElem (by omega)).symm
  unfold Derives
  by_cases hn1 : n = 1
  · have hT1 : ∃ a, T = [a] := by
      cases hT_eq : T with
      | nil => exact False.elim (hT hT_eq)
      | cons a l =>
        have hl : l = [] := by
          have : l.length + 1 = 1 := by simpa [n, hT_eq] using hn1
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨a, by simp [hl]⟩
    rcases hT1 with ⟨a, ha⟩
    have hσ1 : σ = 1 := by simp [σ, chars, ha]
    have hstart : (trivialInternal hT).start = ⟨0, by rw [hsz]; omega⟩ := by
      apply Fin.ext
      change σ + (n - 1) - 1 = 0
      omega
    rw [hstart, hatom 0 (by omega)]
    have h0_lt : 0 < chars.length := by change 0 < σ; omega
    have hmem : chars[0]'h0_lt ∈ T := List.mem_dedup.mp (List.getElem_mem h0_lt)
    have h0 : chars[0]'h0_lt = a := by simpa [ha] using hmem
    rw [h0, ha]
  · have hn2 : 2 ≤ n := by omega
    have hstart : (trivialInternal hT).start = ⟨σ + (n - 2), by rw [hsz]; omega⟩ := by
      apply Fin.ext
      change σ + (n - 1) - 1 = σ + (n - 2)
      omega
    rw [hstart, hpref (n - 2) (by omega)]
    have heq : n - 2 + 2 = T.length := by change n - 2 + 2 = n; omega
    rw [heq, List.take_length]

theorem trivialInternal_isInternal [DecidableEq α] {T : List α} (hT : T ≠ []) :
    (trivialInternal hT).IsInternal := by
  set chars : List α := T.dedup
  set σ := chars.length
  set n := T.length
  have hn : 0 < n := List.length_pos_of_ne_nil hT
  have hsz : (trivialInternal hT).size = σ + (n - 1) := rfl
  by_cases hn1 : n = 1
  · have hT1 : ∃ a, T = [a] := by
      cases hT_eq : T with
      | nil => exact False.elim (hT hT_eq)
      | cons a l =>
        have hl : l = [] := by
          have : l.length + 1 = 1 := by simpa [n, hT_eq] using hn1
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact ⟨a, by simp [hl]⟩
    rcases hT1 with ⟨a, ha⟩
    have hσ1 : σ = 1 := by simp [σ, chars, ha]
    intro x
    have hx : x = (trivialInternal hT).start := by
      apply Fin.ext
      have h1 : x.1 < σ + (n - 1) := x.2
      change x.1 = σ + (n - 1) - 1
      omega
    rw [hx]
  · have hn2 : 2 ≤ n := by omega
    have hreach_pref : ∀ (d : ℕ) (hd : d ≤ n - 2),
        Relation.ReflTransGen (trivialInternal hT).NonTruncChild (trivialInternal hT).start
          ⟨σ + (n - 2 - d), by rw [hsz]; omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro _
        have hstart : (trivialInternal hT).start =
            ⟨σ + (n - 2 - 0), by rw [hsz]; omega⟩ := by
          apply Fin.ext
          change σ + (n - 1) - 1 = σ + (n - 2 - 0)
          omega
        rw [hstart]
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        refine .tail hprev ?_
        unfold NonTruncChild
        have hrule : (trivialInternal hT).rule ⟨σ + (n - 2 - d), by rw [hsz]; omega⟩ =
            .concat (σ + (n - 2 - (d + 1)))
              (chars.idxOf (T[n - 2 - d + 1]'(by omega))) := by
          have hne : n - 2 - d ≠ 0 := by omega
          have hsub : n - 2 - d - 1 = n - 2 - (d + 1) := by omega
          simp [trivialInternal, chars, σ, hne, hsub]
        rw [hrule]
        exact Or.inl rfl
    intro x
    by_cases hx : x.1 < σ
    · have hmem : chars[x.1]'hx ∈ T := List.mem_dedup.mp (List.getElem_mem hx)
      obtain ⟨j, hj, hTj⟩ := List.getElem_of_mem hmem
      have hidx_eq : chars.idxOf (T[j]'hj) = x.1 := by
        rw [hTj]
        exact List.Nodup.idxOf_getElem (List.nodup_dedup T) x.1 hx
      by_cases hj0 : j = 0
      · subst hj0
        have h0 := hreach_pref (n - 2) le_rfl
        have hzero : (⟨σ + (n - 2 - (n - 2)), by rw [hsz]; omega⟩ :
            Fin (trivialInternal hT).size) = ⟨σ + 0, by rw [hsz]; omega⟩ := by
          apply Fin.ext; simp
        rw [hzero] at h0
        refine .tail h0 ?_
        unfold NonTruncChild
        have hrule : (trivialInternal hT).rule ⟨σ + 0, by rw [hsz]; omega⟩ =
            .concat (chars.idxOf (T[0]'hn)) (chars.idxOf (T[1]'(by omega))) := by
          simp [trivialInternal, chars, σ]
        rw [hrule]
        exact Or.inl hidx_eq.symm
      · have hreach := hreach_pref (n - 2 - (j - 1)) (by omega)
        have hnode : (⟨σ + (n - 2 - (n - 2 - (j - 1))), by rw [hsz]; omega⟩ :
            Fin (trivialInternal hT).size) = ⟨σ + (j - 1), by rw [hsz]; omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hnode] at hreach
        refine .tail hreach ?_
        unfold NonTruncChild
        have hrule : (trivialInternal hT).rule ⟨σ + (j - 1), by rw [hsz]; omega⟩ =
            .concat (if j - 1 = 0 then chars.idxOf (T[0]'hn) else σ + (j - 1 - 1))
              (chars.idxOf (T[j - 1 + 1]'(by omega))) := by
          simp [trivialInternal, chars, σ]
        rw [hrule]
        right
        have heq : j - 1 + 1 = j := by omega
        simp only [heq]
        exact hidx_eq.symm
    · have hk : x.1 - σ ≤ n - 2 := by
        have hx2 : x.1 < σ + (n - 1) := x.2
        omega
      have hreach := hreach_pref (n - 2 - (x.1 - σ)) (by omega)
      have heq : (⟨σ + (n - 2 - (n - 2 - (x.1 - σ))), by
            have hx2 : x.1 < σ + (n - 1) := x.2
            change σ + (n - 2 - (n - 2 - (x.1 - σ))) < σ + (n - 1)
            omega⟩ : Fin (trivialInternal hT).size) = x := by
        apply Fin.ext; dsimp; omega
      rwa [heq] at hreach

/-- Restrict a collage system to the nonterminals reachable from `start` via `RefersTo`,
producing a useful collage system of size `≤ G.size` deriving the same string. -/
theorem pruneUseless (G : CollageSystem α) :
    ∃ G' : CollageSystem α,
      G'.size ≤ G.size ∧ G'.IsUseful ∧ G'.expand G'.start = G.expand G.start := by
  classical
  let reach : Fin G.size → Prop := fun x => Relation.ReflTransGen G.RefersTo G.start x
  let keptList : List (Fin G.size) := (List.finRange G.size).filter (fun x => decide (reach x))
  have hkept_nodup : keptList.Nodup := (List.nodup_finRange G.size).filter _
  have hkept_sorted : keptList.Pairwise (· < ·) := by
    have hfr : (List.finRange G.size).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [Fin.lt_def, hij]
    exact hfr.filter _
  have hmem_kept : ∀ x : Fin G.size, x ∈ keptList ↔ reach x := by
    intro x
    simp [keptList]
  let m' := keptList.length
  have hm'_le : m' ≤ G.size := by
    calc m' ≤ (List.finRange G.size).length := List.length_filter_le _ _
      _ = G.size := List.length_finRange
  let emb : Fin m' → Fin G.size := fun i => keptList[i.1]'i.2
  have hemb_strictMono : StrictMono emb := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hkept_sorted i.1 j.1 i.2 j.2 hij
  have hemb_reach : ∀ i : Fin m', reach (emb i) := fun i =>
    (hmem_kept (emb i)).mp (List.getElem_mem i.2)
  let inv (x : Fin G.size) : ℕ := keptList.idxOf x
  have hinv_lt : ∀ {x : Fin G.size}, reach x → inv x < m' := fun hx =>
    List.idxOf_lt_length_iff.mpr ((hmem_kept _).mpr hx)
  have hemb_inv : ∀ {x : Fin G.size} (hx : reach x), emb ⟨inv x, hinv_lt hx⟩ = x := by
    intro x hx
    exact List.getElem_idxOf (hinv_lt hx)
  have hinv_emb : ∀ i : Fin m', inv (emb i) = i.1 := fun i =>
    List.Nodup.idxOf_getElem hkept_nodup i.1 i.2
  have hinv_lt_of_lt : ∀ {x y : Fin G.size}, reach x → reach y → y.1 < x.1 → inv y < inv x := by
    intro x y hx hy hlt
    by_contra hge
    have hle : inv x ≤ inv y := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with heq | hgt
    · have : emb ⟨inv x, hinv_lt hx⟩ = emb ⟨inv y, hinv_lt hy⟩ := by
        congr 1; exact Fin.ext heq
      rw [hemb_inv hx, hemb_inv hy] at this
      omega
    · have hlt' := hemb_strictMono (a := ⟨inv x, hinv_lt hx⟩) (b := ⟨inv y, hinv_lt hy⟩) hgt
      rw [hemb_inv hx, hemb_inv hy] at hlt'
      exact Nat.not_lt.mpr (Nat.le_of_lt hlt) hlt'
  have hreach_child : ∀ {x y : Fin G.size}, reach x → G.RefersTo x y → reach y :=
    fun hx hxy => .tail hx hxy
  let rule' : Fin m' → CollageRule α := fun i =>
    match G.rule (emb i) with
    | .atomic a => .atomic a
    | .concat y z =>
        if hy : y < G.size then
          if hz : z < G.size then
            .concat (inv ⟨y, hy⟩) (inv ⟨z, hz⟩)
          else .concat 0 0
        else .concat 0 0
    | .rep y r =>
        if hy : y < G.size then .rep (inv ⟨y, hy⟩) r else .rep 0 r
    | .trunc y b e =>
        if hy : y < G.size then .trunc (inv ⟨y, hy⟩) b e else .trunc 0 b e
  have hrule_len : ∀ (k : ℕ) (hk : k < m'),
      ruleLenAux rule' k = G.expandLen (emb ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hx_reach := hemb_reach ⟨k, hk⟩
      have hac := G.acyclic (emb ⟨k, hk⟩)
      rw [ruleLenAux]
      simp only [hk, ↓reduceDIte]
      cases hr : G.rule (emb ⟨k, hk⟩) with
      | atomic a =>
        simp [rule', hr, G.expandLen_atomic hr]
      | concat y z =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 (emb ⟨k, hk⟩).2
        have hz_lt : z < G.size := lt_trans hac.2 (emb ⟨k, hk⟩).2
        have hy_reach : reach ⟨y, hy_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr]; left; rfl)
        have hz_reach : reach ⟨z, hz_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr]; right; rfl)
        have hiy_lt : inv ⟨y, hy_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hy_reach hac.1
        have hiz_lt : inv ⟨z, hz_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hz_reach hac.2
        simp only [rule', hr, hy_lt, hz_lt, ↓reduceDIte, hiy_lt, hiz_lt, ↓reduceIte]
        rw [ih _ hiy_lt (hinv_lt hy_reach), ih _ hiz_lt (hinv_lt hz_reach)]
        rw [hemb_inv hy_reach, hemb_inv hz_reach, G.expandLen_concat hr]
      | rep y r =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 (emb ⟨k, hk⟩).2
        have hy_reach : reach ⟨y, hy_lt⟩ := hreach_child hx_reach (by unfold RefersTo; rw [hr])
        have hiy_lt : inv ⟨y, hy_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hy_reach hac.1
        simp only [rule', hr, hy_lt, ↓reduceDIte, hiy_lt, ↓reduceIte]
        rw [ih _ hiy_lt (hinv_lt hy_reach), hemb_inv hy_reach, G.expandLen_rep hr]
      | trunc y b e =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac (emb ⟨k, hk⟩).2
        simp only [rule', hr, hy_lt, ↓reduceDIte, G.expandLen_trunc hr]
  let G' : CollageSystem α :=
    { size := m'
      start := ⟨inv G.start, hinv_lt .refl⟩
      rule := rule'
      acyclic := by
        intro i
        have hx_reach := hemb_reach i
        have hac := G.acyclic (emb i)
        cases hr : G.rule (emb i) with
        | atomic a => simp [rule', hr]
        | concat y z =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 (emb i).2
          have hz_lt : z < G.size := lt_trans hac.2 (emb i).2
          have hy_reach : reach ⟨y, hy_lt⟩ :=
            hreach_child hx_reach (by unfold RefersTo; rw [hr]; left; rfl)
          have hz_reach : reach ⟨z, hz_lt⟩ :=
            hreach_child hx_reach (by unfold RefersTo; rw [hr]; right; rfl)
          simp only [rule', hr, hy_lt, hz_lt, ↓reduceDIte]
          exact ⟨by simpa only [hinv_emb i] using hinv_lt_of_lt hx_reach hy_reach hac.1,
                 by simpa only [hinv_emb i] using hinv_lt_of_lt hx_reach hz_reach hac.2⟩
        | rep y r =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 (emb i).2
          have hy_reach : reach ⟨y, hy_lt⟩ :=
            hreach_child hx_reach (by unfold RefersTo; rw [hr])
          simp only [rule', hr, hy_lt, ↓reduceDIte]
          exact ⟨by simpa only [hinv_emb i] using hinv_lt_of_lt hx_reach hy_reach hac.1, hac.2⟩
        | trunc y b e =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac (emb i).2
          have hy_reach : reach ⟨y, hy_lt⟩ :=
            hreach_child hx_reach (by unfold RefersTo; rw [hr])
          simp only [rule', hr, hy_lt, ↓reduceDIte]
          simpa only [hinv_emb i] using hinv_lt_of_lt hx_reach hy_reach hac
      trunc_valid := by
        intro i
        have hx_reach := hemb_reach i
        have hac := G.acyclic (emb i)
        have htv := G.trunc_valid (emb i)
        cases hr : G.rule (emb i) with
        | atomic a => simp [rule', hr]
        | concat y z =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 (emb i).2
          have hz_lt : z < G.size := lt_trans hac.2 (emb i).2
          simp [rule', hr, hy_lt, hz_lt]
        | rep y r =>
          rw [hr] at hac
          have hy_lt : y < G.size := lt_trans hac.1 (emb i).2
          simp [rule', hr, hy_lt]
        | trunc y b e =>
          rw [hr] at hac htv
          have hy_lt : y < G.size := lt_trans hac (emb i).2
          have hy_reach : reach ⟨y, hy_lt⟩ :=
            hreach_child hx_reach (by unfold RefersTo; rw [hr])
          simp only [rule', hr, hy_lt, ↓reduceDIte]
          rw [hrule_len _ (hinv_lt hy_reach), hemb_inv hy_reach]
          exact htv }
  have hexp : ∀ (k : ℕ) (hk : k < m'), G'.expand ⟨k, hk⟩ = G.expand (emb ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hx_reach := hemb_reach ⟨k, hk⟩
      have hac := G.acyclic (emb ⟨k, hk⟩)
      cases hr : G.rule (emb ⟨k, hk⟩) with
      | atomic a =>
        have hr' : G'.rule ⟨k, hk⟩ = .atomic a := by simp [G', rule', hr]
        rw [G'.expand_atomic hr', G.expand_atomic hr]
      | concat y z =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 (emb ⟨k, hk⟩).2
        have hz_lt : z < G.size := lt_trans hac.2 (emb ⟨k, hk⟩).2
        have hy_reach : reach ⟨y, hy_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr]; left; rfl)
        have hz_reach : reach ⟨z, hz_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr]; right; rfl)
        have hiy_lt : inv ⟨y, hy_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hy_reach hac.1
        have hiz_lt : inv ⟨z, hz_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hz_reach hac.2
        have hr' : G'.rule ⟨k, hk⟩ = .concat (inv ⟨y, hy_lt⟩) (inv ⟨z, hz_lt⟩) := by
          simp [G', rule', hr, hy_lt, hz_lt]
        rw [G'.expand_concat hr', G.expand_concat hr]
        rw [ih _ hiy_lt (hinv_lt hy_reach), ih _ hiz_lt (hinv_lt hz_reach),
          hemb_inv hy_reach, hemb_inv hz_reach]
      | rep y r =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac.1 (emb ⟨k, hk⟩).2
        have hy_reach : reach ⟨y, hy_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr])
        have hiy_lt : inv ⟨y, hy_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hy_reach hac.1
        have hr' : G'.rule ⟨k, hk⟩ = .rep (inv ⟨y, hy_lt⟩) r := by
          simp [G', rule', hr, hy_lt]
        rw [G'.expand_rep hr', G.expand_rep hr]
        rw [ih _ hiy_lt (hinv_lt hy_reach), hemb_inv hy_reach]
      | trunc y b e =>
        rw [hr] at hac
        have hy_lt : y < G.size := lt_trans hac (emb ⟨k, hk⟩).2
        have hy_reach : reach ⟨y, hy_lt⟩ :=
          hreach_child hx_reach (by unfold RefersTo; rw [hr])
        have hiy_lt : inv ⟨y, hy_lt⟩ < k := by
          simpa only [hinv_emb ⟨k, hk⟩] using hinv_lt_of_lt hx_reach hy_reach hac
        have hr' : G'.rule ⟨k, hk⟩ = .trunc (inv ⟨y, hy_lt⟩) b e := by
          simp [G', rule', hr, hy_lt]
        rw [G'.expand_trunc hr', G.expand_trunc hr]
        rw [ih _ hiy_lt (hinv_lt hy_reach), hemb_inv hy_reach]
  have href_lift : ∀ {x y : Fin G.size} (hx : reach x) (hy : reach y),
      G.RefersTo x y → G'.RefersTo ⟨inv x, hinv_lt hx⟩ ⟨inv y, hinv_lt hy⟩ := by
    intro x y hx hy hxy
    have hac := G.acyclic x
    unfold RefersTo at hxy ⊢
    cases hr : G.rule x with
    | atomic _ => rw [hr] at hxy; exact False.elim hxy
    | concat y' z' =>
      rw [hr] at hac hxy
      have hy'_lt : y' < G.size := lt_trans hac.1 x.2
      have hz'_lt : z' < G.size := lt_trans hac.2 x.2
      have hr' : G'.rule ⟨inv x, hinv_lt hx⟩ = .concat (inv ⟨y', hy'_lt⟩) (inv ⟨z', hz'_lt⟩) := by
        simp [G', rule', hemb_inv hx, hr, hy'_lt, hz'_lt]
      rw [hr']
      rcases hxy with hy_eq | hz_eq
      · left
        have : y = ⟨y', hy'_lt⟩ := Fin.ext hy_eq
        exact congrArg inv this
      · right
        have : y = ⟨z', hz'_lt⟩ := Fin.ext hz_eq
        exact congrArg inv this
    | rep y' r =>
      rw [hr] at hac hxy
      have hy'_lt : y' < G.size := lt_trans hac.1 x.2
      have hr' : G'.rule ⟨inv x, hinv_lt hx⟩ = .rep (inv ⟨y', hy'_lt⟩) r := by
        simp [G', rule', hemb_inv hx, hr, hy'_lt]
      rw [hr']
      have : y = ⟨y', hy'_lt⟩ := Fin.ext hxy
      exact congrArg inv this
    | trunc y' b e =>
      rw [hr] at hac hxy
      have hy'_lt : y' < G.size := lt_trans hac x.2
      have hr' : G'.rule ⟨inv x, hinv_lt hx⟩ = .trunc (inv ⟨y', hy'_lt⟩) b e := by
        simp [G', rule', hemb_inv hx, hr, hy'_lt]
      rw [hr']
      have : y = ⟨y', hy'_lt⟩ := Fin.ext hxy
      exact congrArg inv this
  have huseful : G'.IsUseful := by
    intro i
    have hreach_emb : Relation.ReflTransGen G.RefersTo G.start (emb i) := hemb_reach i
    have hlift : ∀ {y : Fin G.size} (hy : reach y),
        Relation.ReflTransGen G'.RefersTo G'.start ⟨inv y, hinv_lt hy⟩ := by
      intro y hy
      induction hy with
      | refl => exact .refl
      | tail hprev hstep ih =>
        exact .tail ih (href_lift hprev (.tail hprev hstep) hstep)
    have hres := hlift hreach_emb
    have heq : (⟨inv (emb i), hinv_lt hreach_emb⟩ : Fin m') = i := Fin.ext (hinv_emb i)
    rwa [heq] at hres
  refine ⟨G', hm'_le, huseful, ?_⟩
  have h0 := hexp (inv G.start) (hinv_lt .refl)
  rwa [hemb_inv .refl] at h0

end CollageSystem

/-- Smallest size `c(T)` of a collage system deriving `T` (0 when `T = []`). -/
noncomputable def smallestCollageSize (T : List α) : ℕ :=
  sInf { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T }

/-- Smallest size `ĉ(T)` of an internal collage system deriving `T` (0 when `T = []`). -/
noncomputable def smallestICSSize (T : List α) : ℕ :=
  sInf { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T ∧ G.IsInternal }

theorem exists_internal_of_ne_nil {T : List α} (hT : T ≠ []) :
    ∃ G : CollageSystem α, G.Derives T ∧ G.IsInternal := by
  classical
  exact ⟨CollageSystem.trivialInternal hT, CollageSystem.trivialInternal_derives hT,
    CollageSystem.trivialInternal_isInternal hT⟩

theorem smallestCollageSize_le {G : CollageSystem α} {T : List α} (h : G.Derives T) :
    smallestCollageSize T ≤ G.size :=
  Nat.sInf_le ⟨G, rfl, h⟩

theorem smallestICSSize_le {G : CollageSystem α} {T : List α}
    (h : G.Derives T) (hint : G.IsInternal) :
    smallestICSSize T ≤ G.size :=
  Nat.sInf_le ⟨G, rfl, h, hint⟩

theorem exists_collageSystem_smallest {T : List α} (hT : T ≠ []) :
    ∃ G : CollageSystem α, G.size = smallestCollageSize T ∧ G.Derives T := by
  obtain ⟨G₀, hG₀, _⟩ := exists_internal_of_ne_nil hT
  exact Nat.sInf_mem (s := { m | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T })
    ⟨G₀.size, G₀, rfl, hG₀⟩

theorem exists_internal_smallest {T : List α} (hT : T ≠ []) :
    ∃ G : CollageSystem α, G.size = smallestICSSize T ∧ G.Derives T ∧ G.IsInternal := by
  obtain ⟨G₀, hG₀, hint₀⟩ := exists_internal_of_ne_nil hT
  exact Nat.sInf_mem
    (s := { m | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T ∧ G.IsInternal })
    ⟨G₀.size, G₀, rfl, hG₀, hint₀⟩

theorem smallestCollageSize_nil : smallestCollageSize ([] : List α) = 0 := by
  have hempty : { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives [] } = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro G ⟨_, hD⟩
    exact G.derives_ne_nil hD rfl
  simp [smallestCollageSize, hempty]

theorem smallestICSSize_nil : smallestICSSize ([] : List α) = 0 := by
  have hempty :
      { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives [] ∧ G.IsInternal } = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro G ⟨_, hD, _⟩
    exact G.derives_ne_nil hD rfl
  simp [smallestICSSize, hempty]

theorem smallestCollageSize_pos {T : List α} (hT : T ≠ []) : 0 < smallestCollageSize T := by
  obtain ⟨G, hsz, _⟩ := exists_collageSystem_smallest hT
  rw [← hsz]
  exact Fin.pos G.start

theorem smallestICSSize_pos {T : List α} (hT : T ≠ []) : 0 < smallestICSSize T := by
  obtain ⟨G, hsz, _, _⟩ := exists_internal_smallest hT
  rw [← hsz]
  exact Fin.pos G.start

/-- `c(T) ≤ ĉ(T)` for every string `T`. -/
theorem smallestCollageSize_le_smallestICSSize (T : List α) :
    smallestCollageSize T ≤ smallestICSSize T := by
  by_cases hT : T = []
  · subst hT; simp [smallestCollageSize_nil, smallestICSSize_nil]
  · obtain ⟨G, hsz, hD, _⟩ := exists_internal_smallest hT
    rw [← hsz]
    exact smallestCollageSize_le hD

/-- Restricting to collage systems without useless nonterminals does not change `c(T)`. -/
theorem smallestCollageSize_eq_useful (T : List α) :
    smallestCollageSize T =
      sInf { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T ∧ G.IsUseful } := by
  by_cases hT : T = []
  · subst hT
    have h1 :
        { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives [] ∧ G.IsUseful } = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro G ⟨_, hD, _⟩; exact G.derives_ne_nil hD rfl
    simp [smallestCollageSize_nil, h1]
  · apply le_antisymm
    · obtain ⟨G₀, hD₀, hint₀⟩ := exists_internal_of_ne_nil hT
      have hne :
          { m : ℕ | ∃ G : CollageSystem α, G.size = m ∧ G.Derives T ∧ G.IsUseful }.Nonempty :=
        ⟨G₀.size, G₀, rfl, hD₀, hint₀.isUseful⟩
      exact le_csInf hne (fun m ⟨G, hsz, hD, _⟩ => hsz ▸ smallestCollageSize_le hD)
    · obtain ⟨G, hsz, hD⟩ := exists_collageSystem_smallest hT
      obtain ⟨G', hle, huse, hexp⟩ := G.pruneUseless
      exact le_trans (Nat.sInf_le ⟨G', rfl, hexp.trans hD, huse⟩) (hsz ▸ hle)

/-- A phrase of a bidirectional macro scheme (Storer–Szymanski 1982): either a literal character
or a copy of length `len ≥ 1` starting at position `src`. -/
inductive BidirectionalPhrase (α : Type*) : Type _
  /-- A literal character phrase of length 1. -/
  | literal (a : α)
  /-- A copy phrase of length `len ≥ 1` referring to position `src`. -/
  | copy (src len : ℕ)
  deriving DecidableEq

/-- Length of a bidirectional macro scheme phrase. -/
@[expose] def BidirectionalPhrase.length : BidirectionalPhrase α → ℕ
  | .literal _ => 1
  | .copy _ len => len

@[simp] theorem BidirectionalPhrase.length_literal (a : α) :
    (BidirectionalPhrase.literal a).length = 1 := rfl
@[simp] theorem BidirectionalPhrase.length_copy (src len : ℕ) :
    (BidirectionalPhrase.copy src len : BidirectionalPhrase α).length = len := rfl

/-- A valid bidirectional macro scheme of size `phrases.length` for a string `T`:
its phrase lengths partition `T`, every literal matches `T`, every copy matches `T` at `src`,
and the character-level pointer graph is acyclic (witnessed by a strictly decreasing rank function
`rank : ℕ → ℕ`). -/
structure BidirectionalScheme (α : Type*) (T : List α) where
  /-- Sequence of phrases partitioning `T`. -/
  phrases : List (BidirectionalPhrase α)
  /-- Starting offset of each phrase (length `phrases.length + 1`, from `0` to `T.length`). -/
  starts : Fin (phrases.length + 1) → ℕ
  /-- First phrase starts at `0`. -/
  start_zero : starts ⟨0, Nat.zero_lt_succ _⟩ = 0
  /-- Last boundary equals `T.length`. -/
  start_last : starts ⟨phrases.length, Nat.lt_succ_self _⟩ = T.length
  /-- Consecutive boundaries advance by the phrase length. -/
  start_step : ∀ i : Fin phrases.length,
    starts ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ = starts ⟨i.1, Nat.lt_succ_of_lt i.2⟩ +
      (phrases[i.1]'i.2).length
  /-- Every phrase has positive length and valid contents matching `T`. -/
  phrase_valid : ∀ i : Fin phrases.length,
    let st := starts ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    match phrases[i.1]'i.2 with
    | .literal a => slice T st (st + 1) = [a]
    | .copy src len =>
        0 < len ∧ src + len ≤ T.length ∧ slice T st (st + len) = slice T src (src + len)
  /-- Acyclicity witness: each character copied from `src + off` has strictly larger rank than
  the source position `src + off`. -/
  rank : ℕ → ℕ
  /-- Strict rank decrease along every copy pointer. -/
  rank_strict : ∀ (i : Fin phrases.length) (src len : ℕ),
    phrases[i.1]'i.2 = .copy src len →
    ∀ off < len, rank (src + off) < rank (starts ⟨i.1, Nat.lt_succ_of_lt i.2⟩ + off)

/-- Smallest size `b(T)` of a bidirectional macro scheme for `T`. -/
noncomputable def smallestBidirectionalSize (T : List α) : ℕ :=
  sInf { m : ℕ | ∃ B : BidirectionalScheme α T, B.phrases.length = m }

theorem smallestBidirectionalSize_le {T : List α} (B : BidirectionalScheme α T) :
    smallestBidirectionalSize T ≤ B.phrases.length :=
  Nat.sInf_le ⟨B, rfl⟩

end CollageSystems

end Papers.arxiv_2509_11602
