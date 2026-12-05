module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# Reflexive Digraph Reconfiguration by Orientation Strings — Core Definitions

This module sets up the canonical definitions for `"Reflexive Digraph Reconfiguration by
Orientation Strings"` (`arXiv:2501.01599`) strictly inside `namespace Papers.arxiv_2501_01599`:

- Orientation alphabet `OrientationSym` (`+`, `-`, `*`), string concatenation, periodic powers,
  shifts `shiftStr`, and the $*$-substring ordering `SubwordStar` (`≤*`).
- Canonical reflexive digraph cycles `reflexiveCycle n y` on `ZMod n` and general
  `IsReflexiveCycle` / `IsNonContractibleCycle` predicates.
- The reconfiguration digraph `homGraph G H` on `Digraph.Hom G H` (`φ → φ'` iff
  `∀ u v, G.Adj u v → H.Adj (φ u) (φ' v)`), up/down steps, one-step up edges, cyclic
  components, increase `homIncrease`, and wind `homWind` (`Definition 1.2`).
- Monotone homomorphisms `IsIncreasingHom`, `IsDecreasingHom`, `IsMonotoneHom`, selection
  functions, primitive root length `primitivePeriod`, `maxRepeatR`, and the obstruction
  set `shiftExtendSet` ($\Gamma$).
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function

/-- Edge orientation symbol in a reflexive digraph cycle: forward (`+`), backward (`-`), or
symmetric (`*`). -/
inductive OrientationSym : Type
  | fwd
  | bwd
  | sym
  deriving DecidableEq, Repr

instance : Fintype OrientationSym where
  elems := {.fwd, .bwd, .sym}
  complete x := by cases x <;> simp

/-- Partial order on `OrientationSym` underlying `$*$-substrings`: `a ≤* b` iff `a = b` or
`a = .sym` (so `a` is obtained from `b` by optionally changing letters to `*`). -/
def OrientationSym.leStar (a b : OrientationSym) : Prop :=
  a = b ∨ a = .sym

@[simp] theorem OrientationSym.leStar_iff (a b : OrientationSym) :
    a.leStar b ↔ a = b ∨ a = .sym := .rfl

instance : DecidableRel OrientationSym.leStar := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ a = .sym))

theorem OrientationSym.leStar_refl (a : OrientationSym) : a.leStar a := .inl rfl
theorem OrientationSym.sym_leStar (b : OrientationSym) : OrientationSym.sym.leStar b :=
  .inr rfl

/-- Order-preserving strictly increasing selection function witnesses `u ≤* v` between finite
orientation strings `u : Fin k → OrientationSym` and `v : Fin m → OrientationSym`. -/
def SubwordStar {k m : ℕ} (u : Fin k → OrientationSym) (v : Fin m → OrientationSym) : Prop :=
  ∃ α : Fin k ↪o Fin m, ∀ i : Fin k, (u i).leStar (v (α i))

@[simp] theorem subwordStar_iff {k m : ℕ} (u : Fin k → OrientationSym)
    (v : Fin m → OrientationSym) :
    SubwordStar u v ↔ ∃ α : Fin k ↪o Fin m, ∀ i : Fin k, (u i).leStar (v (α i)) := .rfl

/-- Recursive computable predicate: `u` starting at `i` embeds as a $*$-subword of `v`
starting at `j`. -/
def subwordStarFrom {k m : ℕ} (u : Fin k → OrientationSym) (v : Fin m → OrientationSym) :
    ℕ → ℕ → Bool
  | i, j =>
    if hi : i < k then
      if hj : j < m then
        if (u ⟨i, hi⟩ = v ⟨j, hj⟩ ∨ u ⟨i, hi⟩ = .sym) then
          subwordStarFrom u v (i + 1) (j + 1)
        else
          subwordStarFrom u v i (j + 1)
      else false
    else true
termination_by i j => (k - i, m - j)

private def subwordStarPred {k m : ℕ} (u : Fin k → OrientationSym)
    (v : Fin m → OrientationSym) (i j : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ t, i + t < k → j ≤ f t) ∧
    (∀ t, i + t < k → f t < m) ∧
    (∀ t, i + t + 1 < k → f t < f (t + 1)) ∧
    (∀ t (ht : i + t < k) (hft : f t < m),
      (u ⟨i + t, ht⟩).leStar (v ⟨f t, hft⟩))

private theorem leStar_fin_congr {k m : ℕ} (u : Fin k → OrientationSym)
    (v : Fin m → OrientationSym) {a a' : ℕ} (ha : a < k) (ha' : a' < k) (haa : a = a')
    {b b' : ℕ} (hb : b < m) (hb' : b' < m) (hbb : b = b') :
    (u ⟨a, ha⟩).leStar (v ⟨b, hb⟩) ↔ (u ⟨a', ha'⟩).leStar (v ⟨b', hb'⟩) := by
  subst haa hbb; rfl

private theorem strictMono_of_step_lt {k : ℕ} (f : ℕ → ℕ)
    (h : ∀ t, t + 1 < k → f t < f (t + 1)) :
    ∀ a b : ℕ, a < b → b < k → f a < f b := by
  intro a b hab hbk
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => exact h a hbk
  | succ d ih =>
    have heq : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
    rw [heq]
    exact Nat.lt_trans (ih (by omega) (by omega)) (h (a + 1 + d) (by omega))

private theorem subwordStarFrom_true_iff {k m : ℕ} (u : Fin k → OrientationSym)
    (v : Fin m → OrientationSym) (i j : ℕ) :
    subwordStarFrom u v i j = true ↔
      ∃ f : ℕ → ℕ,
        (∀ t, i + t < k → j ≤ f t) ∧
        (∀ t, i + t < k → f t < m) ∧
        (∀ t, i + t + 1 < k → f t < f (t + 1)) ∧
        (∀ t (ht : i + t < k) (hft : f t < m),
          (u ⟨i + t, ht⟩).leStar (v ⟨f t, hft⟩)) := by
  fun_induction subwordStarFrom u v i j with
  | case1 i j hi hj hmatch ih =>
    rw [ih]
    constructor
    · rintro ⟨f, hge, hlt, hmono, hle⟩
      refine ⟨fun t ↦ if t = 0 then j else f (t - 1), ?_, ?_, ?_, ?_⟩
      · intro t ht; cases t with
        | zero => simp
        | succ t => exact Nat.le_trans (Nat.le_succ _) (hge t (by omega))
      · intro t ht; cases t with
        | zero => exact hj
        | succ t => exact hlt t (by omega)
      · intro t ht; cases t with
        | zero => exact hge 0 (by omega)
        | succ t => exact hmono t (by omega)
      · intro t ht hft; cases t with
        | zero => exact hmatch
        | succ t =>
          have ht' : i + 1 + t < k := by omega
          have hft' : f t < m := by simpa using hft
          exact (leStar_fin_congr u v ht' ht (by omega) hft' hft (by simp)).mp
            (hle t ht' hft')
    · rintro ⟨f, hge, hlt, hmono, hle⟩
      refine ⟨fun t ↦ f (t + 1), ?_, ?_, ?_, ?_⟩
      · intro t ht
        have h0 : j ≤ f 0 := hge 0 (by omega)
        have hinc : f 0 < f (t + 1) :=
          strictMono_of_step_lt (k := k - i) f (fun u hu ↦ hmono u (by omega)) 0 (t + 1)
            (Nat.zero_lt_succ t) (by omega)
        change j + 1 ≤ f (t + 1); omega
      · intro t ht; exact hlt (t + 1) (by omega)
      · intro t ht; exact hmono (t + 1) (by omega)
      · intro t ht hft
        have ht' : i + (t + 1) < k := by omega
        exact (leStar_fin_congr u v ht' ht (by omega) hft hft rfl).mp
          (hle (t + 1) ht' hft)
  | case2 i j hi hj hmatch ih =>
    rw [ih]
    constructor
    · rintro ⟨f, hge, hlt, hmono, hle⟩
      exact ⟨f, fun t ht ↦ Nat.le_trans (Nat.le_succ _) (hge t ht), hlt, hmono, hle⟩
    · rintro ⟨f, hge, hlt, hmono, hle⟩
      refine ⟨f, fun t ht ↦ ?_, hlt, hmono, hle⟩
      have h0 : j ≤ f t := hge t ht
      have hne : f t ≠ j := by
        intro heq
        have hlt0 : f t < m := hlt t ht
        have h1 := hle t ht hlt0
        have h0lt : i + 0 < k := by omega
        have h1' : (u ⟨i + t, ht⟩).leStar (v ⟨j, hj⟩) :=
          (leStar_fin_congr u v ht ht rfl hlt0 hj heq).mp h1
        have h0le : j ≤ f 0 := hge 0 h0lt
        cases t with
        | zero => exact hmatch h1'
        | succ t' =>
          have hinc : f 0 < f (t' + 1) :=
            strictMono_of_step_lt (k := k - i) f (fun u hu ↦ hmono u (by omega)) 0 (t' + 1)
              (Nat.zero_lt_succ t') (by omega)
          omega
      omega
  | case3 i j hi hj =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨f, hge, hlt, _, _⟩
    have h1 := hge 0 (by omega)
    have h2 := hlt 0 (by omega)
    omega
  | case4 i j hi =>
    simp only [true_iff]
    exact ⟨fun _ ↦ j, fun _ ht ↦ by omega, fun _ ht ↦ by omega,
      fun _ ht ↦ by omega, fun _ ht ↦ by omega⟩

instance instDecidableSubwordStar {k m : ℕ} (u : Fin k → OrientationSym)
    (v : Fin m → OrientationSym) : Decidable (SubwordStar u v) :=
  decidable_of_iff (subwordStarFrom u v 0 0 = true) (by
    rw [subwordStarFrom_true_iff]
    constructor
    · rintro ⟨f, _, hlt, hmono, hle⟩
      have hsm : StrictMono (fun i : Fin k ↦ (⟨f i.val, hlt i.val (by omega)⟩ : Fin m)) := by
        intro a b hab
        exact strictMono_of_step_lt f (fun t ht ↦ hmono t (by omega)) a.val b.val hab b.isLt
      refine ⟨OrderEmbedding.ofStrictMono _ hsm, fun i ↦ ?_⟩
      have hi := hle i.val (by omega) (hlt i.val (by omega))
      exact (leStar_fin_congr u v (by omega) i.isLt (Nat.zero_add _)
        (hlt i.val (by omega)) (hlt i.val (by omega)) rfl).mp hi
    · rintro ⟨α, hle⟩
      refine ⟨fun t ↦ if ht : t < k then (α ⟨t, ht⟩).val else 0, ?_, ?_, ?_, ?_⟩
      · intro _ _; exact Nat.zero_le _
      · intro t ht; simp [show t < k by omega]
      · intro t ht
        have ht0 : t < k := by omega
        have ht1 : t + 1 < k := by omega
        simp only [ht0, ↓reduceDIte, ht1]
        exact α.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self t))
      · intro t ht hft
        have ht0 : t < k := by omega
        have hft' : (α ⟨t, ht0⟩).val < m := (α ⟨t, ht0⟩).isLt
        have hft_eq : (if h : t < k then (α ⟨t, h⟩).val else 0) = (α ⟨t, ht0⟩).val :=
          by simp [ht0]
        rw [(leStar_fin_congr u v ht ht0 (Nat.zero_add _) hft hft' hft_eq)]
        exact hle ⟨t, ht0⟩)

/-- Cyclic shift `σ^i(s)` of a length-`n` orientation string `s : ZMod n → OrientationSym`. -/
def shiftStr {n : ℕ} (i : ZMod n) (s : ZMod n → OrientationSym) :
    ZMod n → OrientationSym :=
  fun j ↦ s (i + j)

@[simp] theorem shiftStr_apply {n : ℕ} (i : ZMod n) (s : ZMod n → OrientationSym)
    (j : ZMod n) : shiftStr i s j = s (i + j) := rfl

/-- Concatenation `u ++ v` of two finite orientation strings indexed by `Fin a` and `Fin b`. -/
def concatStr {a b : ℕ} (u : Fin a → OrientationSym) (v : Fin b → OrientationSym) :
    Fin (a + b) → OrientationSym :=
  Fin.append u v

@[simp] theorem concatStr_apply_castAdd {a b : ℕ} (u : Fin a → OrientationSym)
    (v : Fin b → OrientationSym) (i : Fin a) :
    concatStr u v (Fin.castAdd b i) = u i :=
  Fin.append_left u v i

@[simp] theorem concatStr_apply_natAdd {a b : ℕ} (u : Fin a → OrientationSym)
    (v : Fin b → OrientationSym) (j : Fin b) :
    concatStr u v (Fin.natAdd a j) = v j :=
  Fin.append_right u v j

/-- `k`-fold repetition `s^k` of a cyclic orientation string `s : ZMod sLen → OrientationSym`
as a string of length `k * sLen`. -/
def repeatStr {sLen : ℕ} (k : ℕ) (s : ZMod sLen → OrientationSym) :
    Fin (k * sLen) → OrientationSym :=
  fun j ↦ s (j.val : ZMod sLen)

@[simp] theorem repeatStr_apply {sLen : ℕ} (k : ℕ)
    (s : ZMod sLen → OrientationSym) (j : Fin (k * sLen)) :
    repeatStr k s j = s (j.val : ZMod sLen) := rfl

/-- Extension of `s^k` by one extra symbol `s i` at the end: `(s^k) y_{i+1}`. -/
def repeatStrPlusOne {sLen : ℕ} (k : ℕ) (s : ZMod sLen → OrientationSym)
    (i : ZMod sLen) : Fin (k * sLen + 1) → OrientationSym :=
  concatStr (fun j : Fin (k * sLen) ↦ shiftStr i s (j.val : ZMod sLen)) (fun _ ↦ s i)

@[simp] theorem repeatStrPlusOne_apply {sLen : ℕ} (k : ℕ)
    (s : ZMod sLen → OrientationSym) (i : ZMod sLen) (j : Fin (k * sLen + 1)) :
    repeatStrPlusOne k s i j = s (i + (j.val : ZMod sLen)) := by
  by_cases hj : j.val < k * sLen
  · have hcast : j = Fin.castAdd 1 ⟨j.val, hj⟩ := Fin.ext rfl
    rw [hcast]
    exact Fin.append_left (fun t : Fin (k * sLen) ↦ shiftStr i s (t.val : ZMod sLen))
      (fun _ ↦ s i) ⟨j.val, hj⟩
  · have hval : j.val = k * sLen := by omega
    have hnat : j = Fin.natAdd (k * sLen) 0 := Fin.ext (by simp [hval])
    rw [hnat]
    change concatStr (fun t : Fin (k * sLen) ↦ shiftStr i s (t.val : ZMod sLen))
      (fun _ ↦ s i) (Fin.natAdd (k * sLen) 0) = s (i + ((k * sLen : ℕ) : ZMod sLen))
    rw [concatStr_apply_natAdd]
    have hmod : ((k * sLen : ℕ) : ZMod sLen) = 0 := by
      rw [← ZMod.natCast_mod, Nat.mul_mod_left, Nat.cast_zero]
    rw [hmod, add_zero]

/-- Canonical reflexive digraph cycle on `ZMod n` associated to an orientation string
`y : ZMod n → OrientationSym`: every vertex has a self-loop, and for each `i`, `i → i+1` if
`y i ∈ {.fwd, .sym}` and `i+1 → i` if `y i ∈ {.bwd, .sym}`. -/
def reflexiveCycle (n : ℕ) (y : ZMod n → OrientationSym) : Digraph (ZMod n) where
  Adj i j := i = j ∨ (j = i + 1 ∧ y i ≠ .bwd) ∨ (i = j + 1 ∧ y j ≠ .fwd)

@[simp] theorem reflexiveCycle_adj (n : ℕ) (y : ZMod n → OrientationSym) (i j : ZMod n) :
    (reflexiveCycle n y).Adj i j ↔
      i = j ∨ (j = i + 1 ∧ y i ≠ .bwd) ∨ (i = j + 1 ∧ y j ≠ .fwd) := .rfl

instance instDecidableRelReflexiveCycleAdj (n : ℕ) (y : ZMod n → OrientationSym) :
    DecidableRel (reflexiveCycle n y).Adj := fun i j ↦ by
  rw [reflexiveCycle_adj]; infer_instance

theorem reflexiveCycle_isReflexive (n : ℕ) (y : ZMod n → OrientationSym) :
    (reflexiveCycle n y).IsReflexive := fun _ ↦ .inl rfl

theorem reflexiveCycle_loopless_isOrientationOf_of_ne_sym {n : ℕ} (hn : 3 ≤ n)
    (y : ZMod n → OrientationSym) (hy : ∀ i, y i ≠ .sym) :
    (reflexiveCycle n y).loopless =
      Digraph.orientedCycle n (fun i ↦ decide (y i = .fwd)) := by
  ext i j
  simp only [Digraph.loopless_adj, reflexiveCycle_adj, Digraph.orientedCycle_adj, ne_eq,
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩, hne⟩
    · exact absurd rfl hne
    · refine .inl ⟨rfl, ?_⟩
      cases hc : y i with
      | fwd => rfl
      | bwd => exact absurd hc h1
      | sym => exact absurd hc (hy i)
    · exact .inr ⟨rfl, fun hf ↦ h2 hf⟩
  · rintro (⟨rfl, hf⟩ | ⟨rfl, hnf⟩)
    · have h1 : (i : ZMod n) ≠ i + 1 := by
        intro h
        have h0 : (1 : ZMod n) = 0 := by simpa using h.symm
        have := ZMod.val_one_eq_one_mod n
        have hlt : 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at this
        have hval := congrArg ZMod.val h0
        simp [this] at hval
      exact ⟨.inr (.inl ⟨rfl, by simp [hf]⟩), h1⟩
    · have h2 : (j + 1 : ZMod n) ≠ j := by
        intro h
        have h0 : (1 : ZMod n) = 0 := by simpa using h
        have := ZMod.val_one_eq_one_mod n
        have hlt : 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at this
        have hval := congrArg ZMod.val h0
        simp [this] at hval
      refine ⟨.inr (.inr ⟨rfl, ?_⟩), h2⟩
      cases hc : y j with
      | fwd => exact absurd hc hnf
      | bwd => simp
      | sym => exact absurd hc (hy j)

/-- A finite digraph `C` is a **reflexive digraph cycle** if it is reflexive and its underlying
loopless simple graph is isomorphic to `SimpleGraph.cycleGraph |U|` with `|U| ≥ 3`. -/
def IsReflexiveCycle {U : Type*} [Fintype U] (C : Digraph U) : Prop :=
  C.IsReflexive ∧ 3 ≤ Fintype.card U ∧
    Nonempty (C.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph (Fintype.card U))

/-- A reflexive digraph cycle `D` is **non-contractible** if it has length at least `4` or is
an oriented (directed) `3`-cycle (i.e., contains no transitive triangle). -/
def IsNonContractibleCycle {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  IsReflexiveCycle D ∧
    (4 ≤ Fintype.card V ∨
      (D.loopless.IsOriented ∧
        ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → D.Adj a b → D.Adj b c → ¬ D.Adj a c))

/-- The $\Hom$-digraph `Hom(G, H)` whose vertices are digraph homomorphisms `G.Hom H` and where
`φ → φ'` iff `∀ u v, G.Adj u v → H.Adj (φ u) (φ' v)`. -/
def homGraph {U V : Type*} (G : Digraph U) (H : Digraph V) : Digraph (G.Hom H) where
  Adj φ φ' := ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (φ u) (φ' v)

@[simp] theorem homGraph_adj {U V : Type*} (G : Digraph U) (H : Digraph V) (φ φ' : G.Hom H) :
    (homGraph G H).Adj φ φ' ↔ ∀ ⦃u v : U⦄, G.Adj u v → H.Adj (φ u) (φ' v) := .rfl

instance instDecidableRelHomGraphAdj {U V : Type*} [Fintype U] (G : Digraph U) (H : Digraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (homGraph G H).Adj :=
  fun φ φ' ↦
    inferInstanceAs (Decidable (∀ u v : U, G.Adj u v → H.Adj (φ u) (φ' v)))

/-- Step signed change `+1`, `-1`, or `0` along an edge `u → v` in `reflexiveCycle n y` for
`n ≥ 3`. -/
def cycleStepSign {n : ℕ} (u v : ZMod n) : ℤ :=
  if v = u + 1 then 1 else if u = v + 1 then -1 else 0

@[simp] theorem cycleStepSign_self {n : ℕ} (hn : 3 ≤ n) (u : ZMod n) :
    cycleStepSign u u = 0 := by
  have h1 : (u : ZMod n) ≠ u + 1 := by
    intro h; have h0 : (1 : ZMod n) = 0 := by simpa using h.symm
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_one_eq_one_mod n, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  simp [cycleStepSign, h1]

@[simp] theorem cycleStepSign_succ {n : ℕ} (u : ZMod n) :
    cycleStepSign u (u + 1) = 1 := by
  simp [cycleStepSign]

@[simp] theorem cycleStepSign_pred {n : ℕ} (hn : 3 ≤ n) (u : ZMod n) :
    cycleStepSign (u + 1) u = -1 := by
  have hne : (u : ZMod n) ≠ (u + 1) + 1 := by
    intro h
    have h0 : ((2 : ℕ) : ZMod n) = 0 := by
      have : u + ((2 : ℕ) : ZMod n) = u + 0 := by
        calc u + ((2 : ℕ) : ZMod n) = (u + 1) + 1 := by push_cast; ring
        _ = u := h.symm
        _ = u + 0 := by ring
      exact add_left_cancel this
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    omega
  simp [cycleStepSign, hne]

/-- The total increase $\inc(\phi)$ of a homomorphism
`φ : reflexiveCycle m x → reflexiveCycle n y`. -/
def homIncrease {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : ℤ :=
  ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1))

lemma homIncrease_def {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homIncrease φ = ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) := rfl

/-- The wind $w(\phi) = \inc(\phi) / n$ of a homomorphism
`φ : reflexiveCycle m x → reflexiveCycle n y` (`Definition 1.2`). -/
def homWind {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : ℤ :=
  homIncrease φ / (n : ℤ)

lemma homWind_def {m n : ℕ} [NeZero m]
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    homWind φ = homIncrease φ / (n : ℤ) := rfl

/-- Subgraph `Hom_w(C, D)` induced by homomorphisms of wind `w`. -/
def homWindSubgraph {m n : ℕ} [NeZero m]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (w : ℤ) :
    Digraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) // homWind φ = w} :=
  (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).induce {φ | homWind φ = w}

/-- A homomorphism `φ` between canonical reflexive cycles is **increasing** if every edge
`(i, i+1)` is increasing (`+1`) or stationary (`0`), and not all are stationary (`main.tex:260`). -/
def IsIncreasingHom {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Prop :=
  (∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = 1 ∨
    cycleStepSign (φ i) (φ (i + 1)) = 0) ∧
  (∃ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = 1)

/-- A homomorphism `φ` is **decreasing** if every edge `(i, i+1)` is decreasing (`-1`). -/
def IsDecreasingHom {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Prop :=
  ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = -1

/-- A homomorphism `φ` is **monotone** if it is increasing or decreasing (`main.tex:260`). -/
def IsMonotoneHom {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Prop :=
  IsIncreasingHom φ ∨ IsDecreasingHom φ

/-- An edge `φ ~ φ'` in `homGraph C (reflexiveCycle n y)` is an **up edge** if for every `u`,
either `φ' u = φ u` or `φ' u = φ u + 1`. -/
def IsUpEdge {U : Type*} {C : Digraph U} {n : ℕ} {y : ZMod n → OrientationSym}
    (φ φ' : C.Hom (reflexiveCycle n y)) : Prop :=
  (homGraph C (reflexiveCycle n y)).toSimpleGraphInclusive.Adj φ φ' ∧
    ∀ u : U, φ' u = φ u ∨ φ' u = φ u + 1

/-- An edge `φ ~ φ'` is a **one-step up edge** if the set of vertices that move up forms a
nonempty subpath of `C` on which `φ` is constant (`Lemma 2.1`). -/
def IsOneStepUpEdge {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Prop :=
  IsUpEdge φ φ' ∧
    ∃ (a len : ℕ) (d : ZMod n), 1 ≤ len ∧ len ≤ m ∧
      (∀ i : ZMod m, (∃ k < len, i = (a : ZMod m) + (k : ZMod m)) ↔ φ' i ≠ φ i) ∧
      (∀ k < len, φ ((a : ZMod m) + (k : ZMod m)) = d ∧
        φ' ((a : ZMod m) + (k : ZMod m)) = d + 1)

/-- A subgraph induced on `S` is **cyclic** if between any two vertices in `S` there is a
nonempty path of up edges inside `S` (`main.tex:227-228`). -/
def IsCyclicSubgraph {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (S : Set ((reflexiveCycle m x).Hom (reflexiveCycle n y))) : Prop :=
  ∀ φ ∈ S, ∀ ψ ∈ S, Relation.TransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ IsUpEdge a b) φ ψ

/-- Selection function `α : Fin (w * n) ↪o Fin m` realizing `σ^i(y^w) ≤* x`. -/
def SelectionSubword {m n : ℕ} (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (w : ℕ) (i : ZMod n) : Type :=
  {α : Fin (w * n) ↪o Fin m //
    ∀ j : Fin (w * n), (repeatStr w (shiftStr i y) j).leStar (x ((α j).val : ZMod m))}

/-- Primitive period `s` of `y : ZMod n → OrientationSym`: least `s ≥ 1` with `s ∣ n` and
`y (j + s) = y j` for all `j`. -/
def primitivePeriod {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) : ℕ :=
  Nat.find (⟨n, NeZero.pos n, fun j ↦ by simp⟩ :
    ∃ s : ℕ, 0 < s ∧ ∀ j : ZMod n, y (j + (s : ZMod n)) = y j)

lemma primitivePeriod_def {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    primitivePeriod y = Nat.find (⟨n, NeZero.pos n, fun j ↦ by simp⟩ :
      ∃ s : ℕ, 0 < s ∧ ∀ j : ZMod n, y (j + (s : ZMod n)) = y j) := rfl

theorem primitivePeriod_pos {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    0 < primitivePeriod y :=
  (Nat.find_spec (⟨n, NeZero.pos n, fun j ↦ by simp⟩ :
    ∃ s : ℕ, 0 < s ∧ ∀ j : ZMod n, y (j + (s : ZMod n)) = y j)).1

instance instNeZeroPrimitivePeriod {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    NeZero (primitivePeriod y) :=
  ⟨Nat.pos_iff_ne_zero.mp (primitivePeriod_pos y)⟩

theorem primitivePeriod_periodic {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (j : ZMod n) :
    y (j + (primitivePeriod y : ZMod n)) = y j :=
  (Nat.find_spec (⟨n, NeZero.pos n, fun j ↦ by simp⟩ :
    ∃ s : ℕ, 0 < s ∧ ∀ j : ZMod n, y (j + (s : ZMod n)) = y j)).2 j

/-- Auxiliary helper for `maxRepeatR` parameterized by an explicit period `s`. -/
def maxRepeatRWith {m n s : ℕ} [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) : ℕ :=
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  Finset.sup (Finset.range (m + 1)) fun R ↦
    if ∃ i : ZMod s, SubwordStar (fun k : Fin (R * s) ↦ shiftStr i rootY (k.val : ZMod s))
      (fun k : Fin m ↦ x (k.val : ZMod m)) then R else 0

lemma maxRepeatRWith_def {m n s : ℕ} [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) :
    maxRepeatRWith (s := s) x y =
      Finset.sup (Finset.range (m + 1)) fun R ↦
        if ∃ i : ZMod s, SubwordStar (fun k : Fin (R * s) ↦
          shiftStr i (fun j : ZMod s ↦ y (j.val : ZMod n)) (k.val : ZMod s))
          (fun k : Fin m ↦ x (k.val : ZMod m)) then R else 0 := rfl

/-- Maximum integer `R ≤ m` such that some shift `σ^i((√D)^R)` is a $*$-substring of `C`. -/
def maxRepeatR {m n : ℕ} [NeZero n] (x : ZMod m → OrientationSym)
    (y : ZMod n → OrientationSym) : ℕ :=
  maxRepeatRWith (s := primitivePeriod y) x y

theorem maxRepeatR_eq_with {m n s : ℕ} [NeZero n] [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (hs : primitivePeriod y = s) :
    maxRepeatR x y = maxRepeatRWith (s := s) x y := by
  subst hs; rfl

/-- Auxiliary helper for `shiftExtendSet` parameterized by an explicit period `s`. -/
def shiftExtendSetWith {m n s : ℕ} [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w r : ℕ) :
    Finset (ZMod s) :=
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  Finset.univ.filter fun i : ZMod s ↦
    SubwordStar (repeatStrPlusOne (w * r) rootY i) (fun k : Fin m ↦ x (k.val : ZMod m))

@[simp] theorem mem_shiftExtendSetWith {m n s : ℕ} [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w r : ℕ) (i : ZMod s) :
    i ∈ shiftExtendSetWith (s := s) x y w r ↔
      SubwordStar (repeatStrPlusOne (w * r) (fun j : ZMod s ↦ y (j.val : ZMod n)) i)
        (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  simp [shiftExtendSetWith]

/-- Set `Γ` of indices `i ∈ ZMod s` for which `σ^i(√D)^(w*r) y_{i+1} ≤* C`. -/
def shiftExtendSet {m n : ℕ} [NeZero n] (x : ZMod m → OrientationSym)
    (y : ZMod n → OrientationSym) (w r : ℕ) : Finset (ZMod (primitivePeriod y)) :=
  shiftExtendSetWith (s := primitivePeriod y) x y w r

theorem card_sdiff_shiftExtendSet_eq {m n s : ℕ} [NeZero n] [NeZero s]
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (w r : ℕ)
    (hs : primitivePeriod y = s) :
    (Finset.univ \ shiftExtendSet x y w r).card =
      (Finset.univ \ shiftExtendSetWith (s := s) x y w r).card := by
  subst hs; rfl

/-- A homomorphism `φ : G.Hom H` is adjacent to `φ'` as a **down edge** if every vertex
moves down (`φ' u = φ u - 1`) or stays fixed (`φ' u = φ u`). -/
def IsDownEdge {U : Type*} {C : Digraph U} {n : ℕ} {y : ZMod n → OrientationSym}
    (φ φ' : C.Hom (reflexiveCycle n y)) : Prop :=
  (homGraph C (reflexiveCycle n y)).toSimpleGraphInclusive.Adj φ φ' ∧
    ∀ u : U, φ' u = φ u ∨ φ' u + 1 = φ u

/-- A subpath `c_a, c_{a+1}, ..., c_{a + len}` of length `len ≥ 2` is a **cutback** for `φ`
(`main.tex:378-379`) if its total increase is `0` (`φ(c_{a+len}) = φ(c_a)`) and every proper
nonempty prefix `c_a ... c_{a+k}` (`1 ≤ k < len`) has negative increase (`-1` mod `n` when
every intermediate vertex lies strictly below `φ(c_a)`). -/
def IsCutback {m n : ℕ} {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (a len : ℕ) : Prop :=
  2 ≤ len ∧ len < m ∧
    (∑ k ∈ Finset.range len, cycleStepSign (φ ((a + k : ℕ) : ZMod m))
      (φ ((a + k + 1 : ℕ) : ZMod m))) = 0 ∧
    ∀ k, 1 ≤ k → k < len →
      (∑ t ∈ Finset.range k, cycleStepSign (φ ((a + t : ℕ) : ZMod m))
        (φ ((a + t + 1 : ℕ) : ZMod m))) < 0

/-- For `φ, φ' : G.Hom H`, `neqSet φ φ'` is the set of vertices where `φ` and `φ'` differ. -/
def neqSet {U V : Type*} (φ φ' : U → V) : Set U :=
  {u | φ u ≠ φ' u}

/-- Pointwise splice `spliceHom φ φ' T` agreeing with `φ'` on `T` and `φ` outside `T`. -/
def spliceFun {U V : Type*} (φ φ' : U → V) (T : Set U) [DecidablePred (· ∈ T)] : U → V :=
  fun u ↦ if u ∈ T then φ' u else φ u

/-- An edge `φ ~ φ'` of `homGraph G H` is **non-refinable** (`main.tex:415-416`) if there is
no proper nonempty subset `T ⊂ neqSet φ φ'` for which `spliceFun φ φ' T` is a homomorphism. -/
def IsNonRefinableEdge {U V : Type*} (G : Digraph U) (H : Digraph V)
    (φ φ' : G.Hom H) : Prop :=
  (homGraph G H).Adj φ φ' ∧
    ¬ ∃ T : Set U, T.Nonempty ∧ T ⊂ neqSet φ φ' ∧
      ∀ ⦃u v : U⦄, G.Adj u v →
        H.Adj (if Classical.propDecidable (u ∈ T) |>.decide then φ' u else φ u)
              (if Classical.propDecidable (v ∈ T) |>.decide then φ' v else φ v)

/-- Auxiliary digraph `auxDigraphPaper φ φ'` literally as defined in `Lemma 3.4` (`main.tex:422`):
vertex set `U` with `g →_A g'` iff `H.Adj (φ g) (φ' g')`. -/
def auxDigraphPaper {U V : Type*} {G : Digraph U} {H : Digraph V}
    (φ φ' : G.Hom H) : Digraph U where
  Adj g g' := H.Adj (φ g) (φ' g')

/-- Corrected auxiliary digraph `auxDigraphMZ φ φ'` of Maróti–Zádori (2012, Lemma 2.10) on
`neqSet φ φ'`: for `g, g' ∈ neqSet φ φ'`, `g →_A g'` iff `G.Adj g g' ∧ ¬ H.Adj (φ' g) (φ g')`. -/
def auxDigraphMZ {U V : Type*} (G : Digraph U) (H : Digraph V)
    (φ φ' : G.Hom H) : Digraph (neqSet φ φ') where
  Adj g g' := G.Adj g.1 g'.1 ∧ ¬ H.Adj (φ' g.1) (φ g'.1)

end Papers.arxiv_2501_01599

