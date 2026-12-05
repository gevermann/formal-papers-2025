module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.AutomaticBaire
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Output
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
# Finite Automata Carriers, Encodings, and Subset Inclusion in Logspace

Concrete finite-automaton representations and canonical bit-string encodings for Section 4 of
Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic Baire Property*
(`arXiv:2501.15192`), together with the first half of Lemma 10 (`l.SW`, Selivanov–Wagner 2008).

## Main definitions

* `Papers.arxiv_2501_15192.FinDA`, `FinMuller`, `FinBuchi`: concrete finite deterministic
  automata, Muller automata, and Büchi automata on `Fin numStates` and `Fin numSymbols`.
* `Papers.arxiv_2501_15192.encRawDA`, `encFinDA`, `encFinMuller`, `encFinBuchi`: canonical
  injective bit-string encodings built from `encPair`, `encUnary`, `encBits`, and `encList`.
* `Papers.arxiv_2501_15192.SubsetInstance`, `subsetProblem`, `encSubsetInstance`:
  the subset inclusion problem `Z ⊆ Z'` for states of a `FinDA`.

## Main results

* `Papers.arxiv_2501_15192.subsetProblem_mem_L`, `subsetProblem_mem_NL`:
  `Z ⊆ Z'` is decidable in deterministic (hence nondeterministic) logarithmic space (Lemma 10,
  part 1).
-/

public section

namespace Papers.arxiv_2501_15192

open Cslib Cslib.Automata Cslib.Complexity Turing Turing.MultiTapeTM
open Turing.CounterProgram Turing.CounterProgram.Instr Turing.CounterProgram.Expr

/-! ### Finite deterministic automata and their canonical encodings -/

/-- A concrete finite deterministic automaton `(X, S, s₀, δ)` with `S = Fin numStates` and
nonempty alphabet `X = Fin numSymbols`. -/
structure FinDA where
  /-- Number of states `|S|`. -/
  numStates : ℕ
  /-- Number of input symbols `|X|`. -/
  numSymbols : ℕ
  /-- Initial state `s₀ ∈ S`. -/
  start : Fin numStates
  /-- Nonemptiness of the alphabet `X`. -/
  numSymbols_pos : 0 < numSymbols
  /-- Transition function `δ : S × X → S`. -/
  delta : Fin numStates → Fin numSymbols → Fin numStates

/-- Convert a `FinDA` to a `Cslib.Automata.DA`. -/
def FinDA.toDA (A : FinDA) : DA (Fin A.numStates) (Fin A.numSymbols) where
  tr := A.delta
  start := A.start

theorem FinDA.toDA_tr (A : FinDA) (s : Fin A.numStates) (x : Fin A.numSymbols) :
    A.toDA.tr s x = A.delta s x := by
  rfl

theorem FinDA.toDA_start (A : FinDA) : A.toDA.start = A.start := by
  rfl

theorem FinDA.numStates_pos (A : FinDA) : 0 < A.numStates :=
  Fin.pos A.start

/-- Row-major transition indicator bitstring of length `numStates * numSymbols * numStates`,
where bit `(s * numSymbols + x) * numStates + t` equals `decide (A.delta s x = t)`. -/
def FinDA.transBits (A : FinDA) : List Bool :=
  (List.finRange A.numStates).flatMap fun s =>
    (List.finRange A.numSymbols).flatMap fun x =>
      List.ofFn fun t => decide (A.delta s x = t)

theorem FinDA.length_transBits (A : FinDA) :
    A.transBits.length = A.numStates * A.numSymbols * A.numStates := by
  simp [FinDA.transBits, List.length_flatMap, Nat.mul_assoc]

private theorem getElem?_flatMap_finRange {α : Type*} {m k : ℕ} {f : Fin m → List α}
    (hlen : ∀ i : Fin m, (f i).length = k) {a b : ℕ} (ha : a < m) (hb : b < k) :
    ((List.finRange m).flatMap f)[a * k + b]? = (f ⟨a, ha⟩)[b]? := by
  have haux : ∀ (l : List (Fin m)) (j : ℕ) (hj : j < l.length),
      ((l.flatMap f)[j * k + b]?) = (f (l[j]'hj))[b]? := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj
      rw [List.flatMap_cons]
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by rw [hlen x]; exact hb)]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        have hge : (f x).length ≤ (j' + 1) * k + b := by
          rw [hlen x, Nat.add_mul, Nat.one_mul]; omega
        rw [List.getElem?_append_right hge, hlen x]
        have hsub : (j' + 1) * k + b - k = j' * k + b := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hsub]
        exact ih j' (by simp at hj; omega)
  have hlt : a < (List.finRange m).length := by simp [ha]
  simpa [List.getElem_finRange] using haux (List.finRange m) a hlt

theorem FinDA.getElem?_transBits (A : FinDA) {s x t : ℕ}
    (hs : s < A.numStates) (hx : x < A.numSymbols) (ht : t < A.numStates) :
    A.transBits[(s * A.numSymbols + x) * A.numStates + t]? =
      some (decide (A.delta ⟨s, hs⟩ ⟨x, hx⟩ = ⟨t, ht⟩)) := by
  unfold FinDA.transBits
  have h1 : (s * A.numSymbols + x) * A.numStates + t =
      s * (A.numSymbols * A.numStates) + (x * A.numStates + t) := by ring
  rw [h1]
  have hinner : x * A.numStates + t < A.numSymbols * A.numStates := by
    rw [Nat.mul_comm x]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hx ht
  rw [getElem?_flatMap_finRange (k := A.numSymbols * A.numStates)
      (fun _ => by simp [List.length_flatMap]) hs hinner]
  rw [getElem?_flatMap_finRange (k := A.numStates) (fun _ => by simp) hx ht]
  simp [ht]

/-- Raw tuple representation `(numStates, numSymbols, start, transBits)` of a `FinDA`. -/
abbrev RawDA : Type := ℕ × ℕ × ℕ × List Bool

/-- Project a `FinDA` to its raw tuple `(numStates, numSymbols, start, transBits)`. -/
def FinDA.toRaw (A : FinDA) : RawDA :=
  (A.numStates, A.numSymbols, A.start.val, A.transBits)

theorem FinDA.toRaw_eq (A : FinDA) :
    A.toRaw = (A.numStates, A.numSymbols, A.start.val, A.transBits) := by
  rfl

theorem FinDA.toRaw_injective : Function.Injective FinDA.toRaw := by
  rintro ⟨n, r, s₀, hr, δ⟩ ⟨n', r', s₀', hr', δ'⟩ h
  simp only [FinDA.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hs₀, htb⟩
  have hstart : s₀ = s₀' := Fin.ext hs₀
  subst hstart
  have hδ : δ = δ' := by
    funext s x
    have hbit := congrArg (fun l => l[(s.val * r + x.val) * n + (δ s x).val]?) htb
    rw [FinDA.getElem?_transBits ⟨n, r, s₀, hr, δ⟩ s.isLt x.isLt (δ s x).isLt,
      FinDA.getElem?_transBits ⟨n, r, s₀, hr', δ'⟩ s.isLt x.isLt (δ s x).isLt] at hbit
    have hdec : decide (δ' s x = δ s x) = true := by
      simpa using (Option.some.inj hbit).symm
    exact (of_decide_eq_true hdec).symm
  subst hδ
  rfl

/-- Canonical bit-string encoding of `RawDA` via `encPair`, `encUnary`, and `encBits`. -/
def encRawDA : RawDA ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encBits))

theorem encRawDA_apply (x : RawDA) :
    encRawDA x = encPair encUnary (encPair encUnary (encPair encUnary encBits)) x := by
  rfl

/-- Canonical injective encoding of `FinDA`. -/
def encFinDA : FinDA ↪ List Bool :=
  ⟨fun A => encRawDA A.toRaw, fun _ _ h => FinDA.toRaw_injective (encRawDA.injective h)⟩

theorem encFinDA_apply (A : FinDA) : encFinDA A = encRawDA A.toRaw := by
  rfl

/-- Concrete finite deterministic Muller automaton `(A, T)` with explicit table list `T`. -/
structure FinMuller where
  /-- Underlying deterministic automaton. -/
  da : FinDA
  /-- Explicit table of subsets of states, each as a characteristic function. -/
  table : List (Fin da.numStates → Bool)

/-- Convert a `FinMuller` to a `Cslib.Automata.DA.Muller`. -/
def FinMuller.toMuller (M : FinMuller) :
    DA.Muller (Fin M.da.numStates) (Fin M.da.numSymbols) where
  toDA := M.da.toDA
  accept := { Z | ∃ f ∈ M.table, Z = { s | f s = true } }

theorem FinMuller.toMuller_toDA (M : FinMuller) : M.toMuller.toDA = M.da.toDA := by
  rfl

theorem FinMuller.mem_toMuller_accept (M : FinMuller) {Z : Set (Fin M.da.numStates)} :
    Z ∈ M.toMuller.accept ↔ ∃ f ∈ M.table, Z = { s | f s = true } := by
  rfl

/-- Raw tuple representation of a `FinMuller`. -/
def FinMuller.toRaw (M : FinMuller) : RawDA × List (List Bool) :=
  (M.da.toRaw, M.table.map List.ofFn)

theorem FinMuller.toRaw_eq (M : FinMuller) :
    M.toRaw = (M.da.toRaw, M.table.map List.ofFn) := by
  rfl

theorem list_ofFn_injective {α : Type*} {n : ℕ} :
    Function.Injective (List.ofFn : (Fin n → α) → List α) := by
  intro f g h
  funext i
  have hi := congrArg (fun l => l[i.val]?) h
  simpa [i.isLt] using hi

theorem FinMuller.toRaw_injective : Function.Injective FinMuller.toRaw := by
  rintro ⟨A, T⟩ ⟨A', T'⟩ h
  simp only [FinMuller.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨hA, hT⟩
  have hAeq : A = A' := FinDA.toRaw_injective hA
  subst hAeq
  have hTeq : T = T' := List.map_injective_iff.mpr list_ofFn_injective hT
  subst hTeq
  rfl

/-- Canonical injective encoding of `FinMuller`. -/
def encFinMuller : FinMuller ↪ List Bool :=
  ⟨fun M => encPair encRawDA (encList encBits) M.toRaw,
    fun _ _ h => FinMuller.toRaw_injective ((encPair encRawDA (encList encBits)).injective h)⟩

theorem encFinMuller_apply (M : FinMuller) :
    encFinMuller M = encPair encRawDA (encList encBits) M.toRaw := by
  rfl

/-- Concrete finite deterministic Büchi automaton `(A, T)` with characteristic mask `T`. -/
structure FinBuchi where
  /-- Underlying deterministic automaton. -/
  da : FinDA
  /-- Characteristic function of the accepting state set `T ⊆ S`. -/
  accept : Fin da.numStates → Bool

/-- Convert a `FinBuchi` to a `Cslib.Automata.DA.Buchi`. -/
def FinBuchi.toBuchi (B : FinBuchi) :
    DA.Buchi (Fin B.da.numStates) (Fin B.da.numSymbols) where
  toDA := B.da.toDA
  accept := { s | B.accept s = true }

theorem FinBuchi.toBuchi_toDA (B : FinBuchi) : B.toBuchi.toDA = B.da.toDA := by
  rfl

theorem FinBuchi.mem_toBuchi_accept (B : FinBuchi) {s : Fin B.da.numStates} :
    s ∈ B.toBuchi.accept ↔ B.accept s = true := by
  rfl

/-- Raw tuple representation of a `FinBuchi`. -/
def FinBuchi.toRaw (B : FinBuchi) : RawDA × List Bool :=
  (B.da.toRaw, List.ofFn B.accept)

theorem FinBuchi.toRaw_eq (B : FinBuchi) :
    B.toRaw = (B.da.toRaw, List.ofFn B.accept) := by
  rfl

theorem FinBuchi.toRaw_injective : Function.Injective FinBuchi.toRaw := by
  rintro ⟨A, acc⟩ ⟨A', acc'⟩ h
  simp only [FinBuchi.toRaw, Prod.mk.injEq] at h
  rcases h with ⟨hA, hacc⟩
  have hAeq : A = A' := FinDA.toRaw_injective hA
  subst hAeq
  have hacceq : acc = acc' := list_ofFn_injective hacc
  subst hacceq
  rfl

/-- Canonical injective encoding of `FinBuchi`. -/
def encFinBuchi : FinBuchi ↪ List Bool :=
  ⟨fun B => encPair encRawDA encBits B.toRaw,
    fun _ _ h => FinBuchi.toRaw_injective ((encPair encRawDA encBits).injective h)⟩

theorem encFinBuchi_apply (B : FinBuchi) :
    encFinBuchi B = encPair encRawDA encBits B.toRaw := by
  rfl

/-! ### Bit-level lemmas for framed words and `encFinDA` -/

theorem getElem?_frame_append_even {w u : List Bool} {i : ℕ} (hi : i < w.length) :
    (frame w ++ u)[2 * i]? = some true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      rw [frame_cons, List.cons_append, List.cons_append,
        show 2 * (i' + 1) = 2 * i' + 1 + 1 by omega]
      simp only [List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

theorem getElem?_frame_append_odd {w u : List Bool} {i : ℕ} (hi : i < w.length) :
    (frame w ++ u)[2 * i + 1]? = w[i]? := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      rw [frame_cons, List.cons_append, List.cons_append,
        show 2 * (i' + 1) + 1 = (2 * i' + 1) + 1 + 1 by omega]
      simp only [List.getElem?_cons_succ]
      exact ih (by simp at hi; omega)

theorem getElem?_frame_append_delim (w u : List Bool) :
    (frame w ++ u)[2 * w.length]? = some false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append, List.length_cons,
      show 2 * (w.length + 1) = 2 * w.length + 1 + 1 by omega]
    simpa only [List.getElem?_cons_succ] using ih

theorem getElem?_frame_append_right (w u : List Bool) (j : ℕ) :
    (frame w ++ u)[2 * w.length + 1 + j]? = u[j]? := by
  have hlen : (frame w).length = 2 * w.length + 1 := length_frame w
  rw [List.getElem?_append_right (by omega), hlen]
  simp

theorem encFinDA_eq_flat (A : FinDA) :
    encFinDA A =
      List.replicate (2 * A.numStates) true ++ [false] ++
      (List.replicate (2 * A.numSymbols) true ++ [false] ++
      (List.replicate (2 * A.start.val) true ++ [false] ++ A.transBits)) := by
  simp only [encFinDA_apply, encRawDA_apply, FinDA.toRaw, encPair_apply, encUnary_apply,
    encBits_apply, frame_replicate_true, List.append_assoc]

theorem length_encFinDA (A : FinDA) :
    (encFinDA A).length =
      2 * A.numStates + 2 * A.numSymbols + 2 * A.start.val + 3 +
        A.numStates * A.numSymbols * A.numStates := by
  rw [encFinDA_eq_flat]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    FinDA.length_transBits]
  omega

theorem getElem?_rep_true_false_append (m : ℕ) (rest : List Bool) :
    (∀ j < m, (List.replicate m true ++ [false] ++ rest)[j]? = some true) ∧
    (List.replicate m true ++ [false] ++ rest)[m]? = some false ∧
    (∀ k, (List.replicate m true ++ [false] ++ rest)[m + 1 + k]? = rest[k]?) := by
  refine ⟨fun j hj => ?_, ?_, fun k => ?_⟩
  · rw [List.append_assoc, List.getElem?_append_left (by simp [hj])]
    simp [hj]
  · rw [List.append_assoc, List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp)]
    simp

/-! ### Lemma 10 (`l.SW`), Part 1: `Z ⊆ Z'` is in `L ⊆ NL` -/

/-- An instance `(A, Z, Z')` of subset inclusion `Z ⊆ Z'` for states of a `FinDA`. -/
structure SubsetInstance where
  /-- Underlying finite deterministic automaton. -/
  da : FinDA
  /-- First subset `Z ⊆ S`. -/
  lhs : Fin da.numStates → Bool
  /-- Second subset `Z' ⊆ S`. -/
  rhs : Fin da.numStates → Bool

/-- The subset inclusion problem `{(A, Z, Z') | Z ⊆ Z'}` (Lemma 10, `l.SW`). -/
def subsetProblem : Set SubsetInstance :=
  { I | ∀ s : Fin I.da.numStates, I.lhs s = true → I.rhs s = true }

theorem mem_subsetProblem {I : SubsetInstance} :
    I ∈ subsetProblem ↔ ∀ s : Fin I.da.numStates, I.lhs s = true → I.rhs s = true := by
  rfl

private theorem subsetInstance_encode_injective :
    Function.Injective (fun I : SubsetInstance =>
      encPair encFinDA (encPair encBits encBits) (I.da, List.ofFn I.lhs, List.ofFn I.rhs)) := by
  rintro ⟨A, l, r⟩ ⟨A', l', r'⟩ h
  have h1 := (encPair encFinDA (encPair encBits encBits)).injective h
  simp only [Prod.mk.injEq] at h1
  rcases h1 with ⟨rfl, hl, hr⟩
  have hleq : l = l' := list_ofFn_injective hl
  have hreq : r = r' := list_ofFn_injective hr
  subst hleq hreq
  rfl

/-- Canonical encoding of `SubsetInstance` via `encPair encFinDA (encPair encBits encBits)`. -/
def encSubsetInstance : SubsetInstance ↪ List Bool :=
  ⟨fun I => encPair encFinDA (encPair encBits encBits) (I.da, List.ofFn I.lhs, List.ofFn I.rhs),
    subsetInstance_encode_injective⟩

/-- Boolean bit-vector inclusion test `∀ i < u.length, u[i] → v[i]`. -/
private def bitsSubset (p : List Bool × List Bool) : Bool :=
  (List.range p.1.length).all fun i => !p.1.getD i false || p.2.getD i false

/-- Counter program deciding `bitsSubset` on `encPair encBits encBits (u, v)`. -/
private def subsetProgram : CounterProgram where
  code := List.flatten [
    [read (mul (const 2) (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0],
    forCode 2 1 (reg 0) 5 8,
    [read (add (mul (const 2) (reg 1)) (const 1)) 6 4 4,
     read (add (add (mul (const 2) (reg 0)) (const 1)) (reg 1)) 4 7 7,
     assign 2 (const 1) 4,
     lt (const 0) (reg 2) 9 10,
     halt [false],
     halt [true]]]
  registers := 3

private theorem bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private theorem computableInLogSpace_bitsSubset :
    ComputableInLogSpace bitsSubset (encPair encBits encBits) encBool := by
  refine subsetProgram.computableInLogSpace_of_reachesOut 1 fun ⟨u, v⟩ => ?_
  set w := encPair encBits encBits (u, v)
  have hwdef : w = frame u ++ v := rfl
  set B := (w.length + 1) ^ 1
  have hwlen : w.length = 2 * u.length + 1 + v.length := by
    simp [w]
  have huB : u.length ≤ B := by simp [B, hwlen]; omega
  have h1B : 1 ≤ B := by simp [B]
  -- Phase 1: count `u.length`
  have hcount : subsetProgram.ReachesOut w (subsetProgram.Active B)
      (0, [0, 0, 0]) (2, [u.length, 0, 0]) [] := by
    exact CounterProgram.reachesOut_count (P := subsetProgram) (w := w) (B := B)
      (c := 0) (u := 0) (exit := 2) (n := u.length) (e := mul (const 2) (reg 0))
      (ρ := fun j => [j, 0, 0]) rfl rfl
      (fun j _ => by simp [Expr.eval])
      (fun j hj r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)
      (fun j hj => by
        simp only [Expr.eval, List.getD_cons_zero, hwdef]
        exact getElem?_frame_append_even hj)
      (by
        simp only [Expr.eval, List.getD_cons_zero, hwdef]
        rw [getElem?_frame_append_delim]
        simp)
      0 (Nat.zero_le _)
  -- Phase 2: loop `i = 0 .. u.length - 1`
  let okPrefix (k : ℕ) : Bool :=
    (List.range k).all fun i => !u.getD i false || v.getD i false
  let Inv (k : ℕ) (regs : List ℕ) : Prop :=
    regs = [u.length, k, (!okPrefix k).toNat] ∧ k ≤ u.length
  have hcode : subsetProgram.CodeAt 2 (forCode 2 1 (reg 0) 5 8) := by
    simp only [forCode, codeAt_cons, codeAt_nil]
    exact ⟨rfl, rfl, rfl, trivial⟩
  have hloop := CounterProgram.reachesOut_forCode (P := subsetProgram) (w := w) (B := B)
    hcode Inv (fun _ => []) huB
    (fun k regs hinv => by
      rcases hinv with ⟨rfl, hk⟩
      have hb1 := bool_toNat_le_one (!okPrefix k)
      refine ⟨rfl, rfl, by simp, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      omega)
    (fun k hk regs hinv => by
      rcases hinv with ⟨rfl, -⟩
      have hb1 := bool_toNat_le_one (!okPrefix k)
      have hBreg : ∀ r ∈ [u.length, k, (!okPrefix k).toNat], r ≤ B := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        omega
      have hok_succ : okPrefix (k + 1) = (okPrefix k && (!u.getD k false || v.getD k false)) := by
        simp [okPrefix, List.range_succ, List.all_append]
      have hu_read : w[2 * k + 1]? = some (u.getD k false) := by
        rw [hwdef, getElem?_frame_append_odd hk, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk]
        rfl
      cases huk : u.getD k false with
      | false =>
        refine ⟨[u.length, k, (!okPrefix k).toNat], ?_, rfl, hBreg, ?_⟩
        · refine ReachesOut.read (show subsetProgram.instr 5 = _ from rfl) hBreg ?_
          simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hu_read, huk, readLabel]
          exact ReachesOut.refl _
        · refine ⟨?_, by omega⟩
          rw [hok_succ, huk]
          simp
      | true =>
        cases hvk : v.getD k false with
        | true =>
          have hv_lt : k < v.length := by
            by_contra hge
            have hnone : v[k]? = none := List.getElem?_eq_none (by omega)
            rw [List.getD_eq_getElem?_getD, hnone] at hvk
            cases hvk
          have hv_read : w[2 * u.length + 1 + k]? = some true := by
            rw [hwdef, getElem?_frame_append_right, List.getElem?_eq_getElem hv_lt]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt] at hvk
            simpa using hvk
          refine ⟨[u.length, k, (!okPrefix k).toNat], ?_, rfl, hBreg, ?_⟩
          · refine ReachesOut.read (show subsetProgram.instr 5 = _ from rfl) hBreg ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hu_read, huk, readLabel]
            refine ReachesOut.read (show subsetProgram.instr 6 = _ from rfl) hBreg ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hv_read, readLabel]
            exact ReachesOut.refl _
          · refine ⟨?_, by omega⟩
            rw [hok_succ, huk, hvk]
            simp
        | false =>
          have hv_read : readLabel 4 7 7 w[2 * u.length + 1 + k]? = 7 := by
            rw [hwdef, getElem?_frame_append_right]
            cases hvk' : v[k]? with
            | none => rfl
            | some b =>
              rw [List.getD_eq_getElem?_getD, hvk'] at hvk
              simp only [Option.getD_some] at hvk
              subst hvk
              rfl
          have hBreg1 : ∀ r ∈ [u.length, k, 1], r ≤ B := by
            intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            omega
          refine ⟨[u.length, k, 1], ?_, rfl, hBreg1, ?_⟩
          · refine ReachesOut.read (show subsetProgram.instr 5 = _ from rfl) hBreg ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hu_read, huk, readLabel]
            refine ReachesOut.read (show subsetProgram.instr 6 = _ from rfl) hBreg ?_
            simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, hv_read]
            refine ReachesOut.assign (show subsetProgram.instr 7 = _ from rfl) hBreg ?_
            exact ReachesOut.refl _
          · refine ⟨?_, by omega⟩
            rw [hok_succ, huk, hvk]
            simp)
    [u.length, 0, 0]
    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)
    ⟨by simp [okPrefix], Nat.zero_le _⟩
  obtain ⟨regs', hloop_out, rfl, -⟩ := hloop
  have hflat : ((List.range u.length).flatMap fun _ => ([] : List Bool)) = [] := by simp
  rw [hflat] at hloop_out
  have hBfin : ∀ r ∈ [u.length, u.length, (!okPrefix u.length).toNat], r ≤ B := by
    intro r hr
    have hb1 := bool_toNat_le_one (!okPrefix u.length)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hinit : subsetProgram.init = (0, [0, 0, 0]) := rfl
  have hok_eq : okPrefix u.length = bitsSubset (u, v) := rfl
  cases hres : bitsSubset (u, v) with
  | true =>
    refine ⟨(10, [u.length, u.length, 0]), [], [true], ?_, rfl, rfl, ?_⟩
    · rw [hinit]
      have hreach := hcount.trans hloop_out
      rw [hok_eq, hres] at hreach
      simp only [Bool.not_true, Bool.toNat_false, List.append_nil] at hreach
      refine hreach.trans (ReachesOut.lt (show subsetProgram.instr 8 = _ from rfl)
        (by simpa [hok_eq, hres] using hBfin) ?_)
      simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _
    · simpa [hok_eq, hres] using hBfin
  | false =>
    refine ⟨(9, [u.length, u.length, 1]), [], [false], ?_, rfl, rfl, ?_⟩
    · rw [hinit]
      have hreach := hcount.trans hloop_out
      rw [hok_eq, hres] at hreach
      simp only [Bool.not_false, Bool.toNat_true, List.append_nil] at hreach
      refine hreach.trans (ReachesOut.lt (show subsetProgram.instr 8 = _ from rfl)
        (by simpa [hok_eq, hres] using hBfin) ?_)
      simp only [Expr.eval, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_lt_one, ↓reduceIte]
      exact ReachesOut.refl _
    · simpa [hok_eq, hres] using hBfin

/-- **Lemma 10 (`l.SW`), Part 1 (deterministic logspace)**: Given `(A, Z, Z')`, testing
`Z ⊆ Z'` belongs to `L` (and hence to `NL`). -/
theorem subsetProblem_mem_L : subsetProblem ∈ Cslib.Complexity.L encSubsetInstance := by
  let proj : SubsetInstance → List Bool × List Bool :=
    fun I => (List.ofFn I.lhs, List.ofFn I.rhs)
  have hproj : ComputableInLogSpace proj encSubsetInstance (encPair encBits encBits) := by
    have hpair : ComputableInLogSpace
        (fun I : SubsetInstance => (I.da, (List.ofFn I.lhs, List.ofFn I.rhs)))
        encSubsetInstance (encPair encFinDA (encPair encBits encBits)) :=
      ComputableInLogSpace.of_eq fun _ => rfl
    exact (ComputableInLogSpace.snd encFinDA (encPair encBits encBits)).comp hpair
  refine ⟨fun I => bitsSubset (proj I), computableInLogSpace_bitsSubset.comp hproj, fun I => ?_⟩
  simp only [mem_subsetProblem, bitsSubset, proj, List.all_eq_true, List.mem_range,
    List.length_ofFn, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h i hi
    have hli : (List.ofFn I.lhs).getD i false = I.lhs ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
      simp
    have hri : (List.ofFn I.rhs).getD i false = I.rhs ⟨i, hi⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
      simp
    rw [hli, hri]
    cases hl : I.lhs ⟨i, hi⟩ with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h ⟨i, hi⟩ hl)
  · intro h s hs
    have hi := h s.val s.isLt
    have hls : (List.ofFn I.lhs).getD s.val false = I.lhs s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [s.isLt])]
      simp
    have hrs : (List.ofFn I.rhs).getD s.val false = I.rhs s := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [s.isLt])]
      simp
    rw [hls, hrs, hs] at hi
    simpa using hi

/-- **Lemma 10 (`l.SW`), Part 1**: The predicate `Z ⊆ Z'` is decidable in `NL`. -/
theorem subsetProblem_mem_NL : subsetProblem ∈ Cslib.Complexity.NL encSubsetInstance :=
  Cslib.Complexity.L_subset_NL subsetProblem_mem_L

end Papers.arxiv_2501_15192
