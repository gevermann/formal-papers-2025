module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import Papers.arxiv_2509_12347.PfaffianClows

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Division-Free Polynomial-Size Arithmetic Circuit for the Pfaffian (`prop:Pfaffian`)

This module constructs an explicit, division-free, polynomial-size (`≤ n ^ 4 + 4`) arithmetic
circuit `pfaffianCircuit K n : Circuit (arithSignature K) (n * n) 1` implementing Rote's
alternating-clow dynamic program (`clowPfaffian`), and proves **Proposition 2.1**
(`prop:Pfaffian`, `main.tex:467-470`):
- `eval_pfaffianCircuit`: over any commutative ring `R` with an algebra map from `K`, evaluating
  `pfaffianCircuit K n` on the flattened entries of any alternating `n × n` matrix `A` outputs
  `pfaffian A`.
- `prop_Pfaffian`: on the generic skew-symmetric matrix `genericSkewMatrix K n` of indeterminate
  entries over `K`, `pfaffianCircuit K n` computes the Pfaffian polynomial
  `pfaffian (genericSkewMatrix K n)` using only additions, multiplications, and integer constants
  `0, 1, -1`, with size at most `n ^ 4 + 4`.
- `prop_Pfaffian_polyTime`: the circuit `pfaffianCircuit ℤ n` is constructible in polynomial time
  (`ComputableInPolyTime`) on a multi-tape Turing machine from `n` in unary.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Circuits Turing.MultiTapeTM Finset

/-! ### Constant-block `List.range` flatMap indexing and `Program.IsCodeFrom` helpers -/

private lemma length_flatMap_range_const {α : Type*} :
    ∀ (N B : ℕ) (f : ℕ → List α), (∀ i < N, (f i).length = B) →
      ((List.range N).flatMap f).length = N * B
  | 0, _, _, _ => by simp
  | N + 1, B, f, hlen => by
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      length_flatMap_range_const N B f (fun i hi => hlen i (Nat.lt_succ_of_lt hi)),
      hlen N (Nat.lt_succ_self N), Nat.succ_mul]

private lemma getElem?_flatMap_range_const {α : Type*} :
    ∀ (N B : ℕ) (f : ℕ → List α), (∀ i < N, (f i).length = B) →
      ∀ {i r : ℕ}, i < N → r < B → ((List.range N).flatMap f)[i * B + r]? = (f i)[r]?
  | 0, _, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | N + 1, B, f, hlen, i, r, hi, hr => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hpre : ((List.range N).flatMap f).length = N * B :=
      length_flatMap_range_const N B f (fun j hj => hlen j (Nat.lt_succ_of_lt hj))
    by_cases hlt : i < N
    · have hidx : i * B + r < ((List.range N).flatMap f).length := by
        rw [hpre]
        have : (i + 1) * B ≤ N * B := Nat.mul_le_mul_right B hlt
        rw [Nat.succ_mul] at this
        omega
      rw [List.getElem?_append_left hidx]
      exact getElem?_flatMap_range_const N B f (fun j hj => hlen j (Nat.lt_succ_of_lt hj)) hlt hr
    · have hiN : i = N := by omega
      have hle : ((List.range N).flatMap f).length ≤ i * B + r := by rw [hpre, hiN]; omega
      rw [List.getElem?_append_right hle, hpre, hiN, Nat.add_sub_cancel_left]

private lemma isCodeFrom_arith_nil {K : Type*} {n k : ℕ} :
    Program.IsCodeFrom (arithSignature K) n k ([] : List (ArithOp K × List ℕ)) := trivial

private lemma isCodeFrom_arith_append {K : Type*} {n k : ℕ}
    {g₁ g₂ : List (ArithOp K × List ℕ)}
    (h₁ : Program.IsCodeFrom (arithSignature K) n k g₁)
    (h₂ : Program.IsCodeFrom (arithSignature K) n (k + g₁.length) g₂) :
    Program.IsCodeFrom (arithSignature K) n k (g₁ ++ g₂) :=
  (Program.isCodeFrom_append (σ := arithSignature K) (n := n) k g₁ g₂).mpr ⟨h₁, h₂⟩

private lemma isCodeFrom_arith_cons_const {K : Type*} {n k : ℕ} (c : K)
    {gs : List (ArithOp K × List ℕ)}
    (hgs : Program.IsCodeFrom (arithSignature K) n (k + 1) gs) :
    Program.IsCodeFrom (arithSignature K) n k ((.const c, []) :: gs) :=
  ⟨⟨rfl, by simp⟩, hgs⟩

private lemma isCodeFrom_arith_cons_bin {K : Type*} {n k a b : ℕ}
    (op : ArithOp K) (har : (arithSignature K).Arity op = 2)
    (ha : a < n + k) (hb : b < n + k) {gs : List (ArithOp K × List ℕ)}
    (hgs : Program.IsCodeFrom (arithSignature K) n (k + 1) gs) :
    Program.IsCodeFrom (arithSignature K) n k ((op, [a, b]) :: gs) :=
  ⟨⟨har.symm, by simp [ha, hb]⟩, hgs⟩

private lemma isCodeFrom_flatMap_range_const {K : Type*} {n : ℕ} :
    ∀ (k N B : ℕ) (f : ℕ → List (ArithOp K × List ℕ)),
      (∀ i < N, (f i).length = B) →
      (∀ i < N, Program.IsCodeFrom (arithSignature K) n (k + i * B) (f i)) →
      Program.IsCodeFrom (arithSignature K) n k ((List.range N).flatMap f)
  | _, 0, _, _, _, _ => isCodeFrom_arith_nil
  | k, N + 1, B, f, hlen, hcode => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine isCodeFrom_arith_append
      (isCodeFrom_flatMap_range_const k N B f
        (fun i hi => hlen i (Nat.lt_succ_of_lt hi))
        (fun i hi => hcode i (Nat.lt_succ_of_lt hi))) ?_
    rw [length_flatMap_range_const N B f (fun i hi => hlen i (Nat.lt_succ_of_lt hi))]
    exact hcode N (Nat.lt_succ_self N)

private lemma eval_const_gate {K R : Type*} [Ring K] [CommRing R] (f : K →+* R)
    {n : ℕ} {x : List R} {gates : List (ArithOp K × List ℕ)}
    (hx : x.length = n) (hcode : Program.IsCodeFrom (arithSignature K) n 0 gates)
    {j : ℕ} {c : K} (hg : gates[j]? = some (.const c, [])) :
    (evalCode (arithInterpretationWith K f) 0 x gates).getD (n + j) 0 = f c := by
  subst hx
  rw [getD_evalCode _ 0 x hcode hg, arithInterpretationWith_const]

private lemma eval_add_gate {K R : Type*} [Ring K] [CommRing R] (f : K →+* R)
    {n : ℕ} {x : List R} {gates : List (ArithOp K × List ℕ)}
    (hx : x.length = n) (hcode : Program.IsCodeFrom (arithSignature K) n 0 gates)
    {j a b : ℕ} (hg : gates[j]? = some (.add, [a, b])) :
    (evalCode (arithInterpretationWith K f) 0 x gates).getD (n + j) 0 =
      (evalCode (arithInterpretationWith K f) 0 x gates).getD a 0 +
      (evalCode (arithInterpretationWith K f) 0 x gates).getD b 0 := by
  subst hx
  rw [getD_evalCode _ 0 x hcode hg, arithInterpretationWith_add]
  rfl

private lemma eval_mul_gate {K R : Type*} [Ring K] [CommRing R] (f : K →+* R)
    {n : ℕ} {x : List R} {gates : List (ArithOp K × List ℕ)}
    (hx : x.length = n) (hcode : Program.IsCodeFrom (arithSignature K) n 0 gates)
    {j a b : ℕ} (hg : gates[j]? = some (.mul, [a, b])) :
    (evalCode (arithInterpretationWith K f) 0 x gates).getD (n + j) 0 =
      (evalCode (arithInterpretationWith K f) 0 x gates).getD a 0 *
      (evalCode (arithInterpretationWith K f) 0 x gates).getD b 0 := by
  subst hx
  rw [getD_evalCode _ 0 x hcode hg, arithInterpretationWith_mul]
  rfl

/-! ### Closed-form wire layout and gate list for Rote's Pfaffian DP -/

private def pfInWire (n i j : ℕ) : ℕ := i * n + j
private def pfZeroWire (n : ℕ) : ℕ := n * n
private def pfOneWire (n : ℕ) : ℕ := n * n + 1
private def pfNegOneWire (n : ℕ) : ℕ := n * n + 2

private def pfStepSize (m : ℕ) : ℕ :=
  m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))

private def pfStepGateOffset (m t : ℕ) : ℕ :=
  3 + m * (2 * m) + t * pfStepSize m

private def pfStepWireBase (m t : ℕ) : ℕ :=
  (2 * m) * (2 * m) + pfStepGateOffset m t

private def pfCloseWire (m t hp : ℕ) : ℕ :=
  pfStepWireBase m t + hp * (3 * (2 * m)) + 3 * (2 * m - 1) + 2

private def pfPrefWire (m t h : ℕ) : ℕ :=
  pfStepWireBase m t + m * (3 * (2 * m)) + h

private def pfDpWire (m t h u : ℕ) : ℕ :=
  match t with
  | 0 => (2 * m) * (2 * m) + 3 + (h * (2 * m) + u)
  | t' + 1 =>
    pfStepWireBase m t' + m * (3 * (2 * m)) + m +
      (h * (2 * m) + u) * (3 * (2 * m)) + 3 * (2 * m - 1) + 2

private def pfConstGates (K : Type*) [Ring K] : List (ArithOp K × List ℕ) :=
  [(.const 0, []), (.const 1, []), (.const (-1), [])]

private def pfLayer0Gates (K : Type*) [Ring K] (m : ℕ) : List (ArithOp K × List ℕ) :=
  (List.range m).flatMap fun h =>
    (List.range (2 * m)).map fun u =>
      if u == 2 * h + 1 then (.const 1, []) else (.const 0, [])

private def pfCloseCell (K : Type*) (m t hp v : ℕ) : List (ArithOp K × List ℕ) :=
  let n := 2 * m
  let base := pfStepWireBase m t + hp * (3 * n) + 3 * v
  let prev := if v == 0 then pfZeroWire n else base - 1
  [ (.mul, [pfNegOneWire n, pfInWire n v (2 * hp)]),
    (.mul, [pfDpWire m t hp v, base]),
    (.add, [prev, base + 1]) ]

private def pfCloseBlock (K : Type*) (m t : ℕ) : List (ArithOp K × List ℕ) :=
  (List.range m).flatMap fun hp =>
    (List.range (2 * m)).flatMap fun v =>
      pfCloseCell K m t hp v

private def pfPrefBlock (K : Type*) [Ring K] (m t : ℕ) : List (ArithOp K × List ℕ) :=
  let prefBase := pfStepWireBase m t + m * (3 * (2 * m))
  (List.range m).map fun h =>
    if h == 0 then (.const 0, [])
    else (.add, [prefBase + (h - 1), pfCloseWire m t (h - 1)])

private def pfDpCell (K : Type*) [Ring K] (m t h u v : ℕ) : List (ArithOp K × List ℕ) :=
  let n := 2 * m
  let base := pfStepWireBase m t + m * (3 * n) + m + (h * n + u) * (3 * n) + 3 * v
  let prev := if v == 0 then pfZeroWire n else base - 1
  let pm := if u % 2 == 0 then u + 1 else u - 1
  if h < u / 2 then
    [ (if pm % 2 == 0 then (.add, [pfZeroWire n, pfInWire n v pm])
       else (.mul, [pfNegOneWire n, pfInWire n v pm])),
      (.mul, [pfDpWire m t h v, base]),
      (.add, [prev, base + 1]) ]
  else
    [ (.const 0, []),
      (.const 0, []),
      (if u == 2 * h + 1 then (.add, [pfZeroWire n, pfPrefWire m t h]) else (.const 0, [])) ]

private def pfDpBlock (K : Type*) [Ring K] (m t : ℕ) : List (ArithOp K × List ℕ) :=
  (List.range m).flatMap fun h =>
    (List.range (2 * m)).flatMap fun u =>
      (List.range (2 * m)).flatMap fun v =>
        pfDpCell K m t h u v

private def pfStepGates (K : Type*) [Ring K] (m t : ℕ) : List (ArithOp K × List ℕ) :=
  pfCloseBlock K m t ++ pfPrefBlock K m t ++ pfDpBlock K m t

private def pfFinalSumBlock (K : Type*) (m : ℕ) : List (ArithOp K × List ℕ) :=
  let n := 2 * m
  let sumBase := pfStepWireBase m (m - 1) + m * (3 * n)
  (List.range m).map fun hp =>
    (.add, [if hp == 0 then pfZeroWire n else sumBase + (hp - 1), pfCloseWire m (m - 1) hp])

private def pfEvenGates (K : Type*) [Ring K] (m : ℕ) : List (ArithOp K × List ℕ) :=
  pfConstGates K ++
  pfLayer0Gates K m ++
  ((List.range (m - 1)).flatMap fun t => pfStepGates K m t) ++
  pfCloseBlock K m (m - 1) ++
  pfFinalSumBlock K m

/-- Explicit division-free arithmetic circuit code computing the Pfaffian of an `n × n`
skew-symmetric matrix over any commutative ring receiving constants from `K`. -/
def pfaffianCode (K : Type*) [Ring K] (n : ℕ) : List (ArithOp K × List ℕ) × List ℕ :=
  if n == 0 then ([(.const 1, [])], [0])
  else if n % 2 == 0 then
    let m := n / 2
    (pfEvenGates K m, [pfStepWireBase m (m - 1) + m * (3 * (2 * m)) + (m - 1)])
  else ([(.const 0, [])], [n * n])

/-! ### Exact lengths and wire-validity (`Program.IsCodeFrom`) -/

private lemma length_pfLayer0Gates (K : Type*) [Ring K] (m : ℕ) :
    (pfLayer0Gates K m).length = m * (2 * m) :=
  length_flatMap_range_const m (2 * m) _ (fun _ _ => by simp)

private lemma length_pfCloseBlock (K : Type*) (m t : ℕ) :
    (pfCloseBlock K m t).length = m * (3 * (2 * m)) := by
  refine length_flatMap_range_const m (3 * (2 * m)) _ fun hp _ => ?_
  rw [length_flatMap_range_const (2 * m) 3 _ (fun _ _ => rfl)]
  omega

private lemma length_pfPrefBlock (K : Type*) [Ring K] (m t : ℕ) :
    (pfPrefBlock K m t).length = m := by
  simp [pfPrefBlock]

private lemma length_pfDpBlock (K : Type*) [Ring K] (m t : ℕ) :
    (pfDpBlock K m t).length = m * ((2 * m) * (3 * (2 * m))) := by
  refine length_flatMap_range_const m ((2 * m) * (3 * (2 * m))) _ fun h _ => ?_
  refine length_flatMap_range_const (2 * m) (3 * (2 * m)) _ fun u _ => ?_
  rw [length_flatMap_range_const (2 * m) 3 _ (fun v _ => by
    dsimp only [pfDpCell]; split_ifs <;> rfl)]
  omega

private lemma length_pfStepGates (K : Type*) [Ring K] (m t : ℕ) :
    (pfStepGates K m t).length = pfStepSize m := by
  simp only [pfStepGates, List.length_append, length_pfCloseBlock, length_pfPrefBlock,
    length_pfDpBlock, pfStepSize]

private lemma length_pfEvenGates (K : Type*) [Ring K] (m : ℕ) :
    (pfEvenGates K m).length = pfStepGateOffset m (m - 1) + m * (3 * (2 * m)) + m := by
  simp only [pfEvenGates, List.length_append, pfConstGates, List.length_cons, List.length_nil,
    length_pfLayer0Gates, length_flatMap_range_const (m - 1) (pfStepSize m) _
      (fun t _ => length_pfStepGates K m t),
    length_pfCloseBlock, pfFinalSumBlock, List.length_map, List.length_range, pfStepGateOffset]

private lemma pfInWire_lt {n i j : ℕ} (hi : i < n) (hj : j < n) :
    pfInWire n i j < n * n := by
  dsimp only [pfInWire]
  have h1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h1
  omega

private lemma pfDpWire_lt_stepWireBase {m t h u : ℕ} (hm : 0 < m) (hh : h < m) (hu : u < 2 * m) :
    pfDpWire m t h u < pfStepWireBase m t := by
  cases t with
  | zero =>
    simp only [pfDpWire, pfStepWireBase, pfStepGateOffset, zero_mul, add_zero]
    have h1 : (h + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hh
    rw [Nat.succ_mul] at h1
    omega
  | succ t' =>
    simp only [pfDpWire, pfStepWireBase, pfStepGateOffset, pfStepSize]
    have hhu : h * (2 * m) + u < m * (2 * m) := by
      have h1 : (h + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hh
      rw [Nat.succ_mul] at h1
      omega
    have hblk : (h * (2 * m) + u + 1) * (3 * (2 * m)) ≤ m * ((2 * m) * (3 * (2 * m))) := by
      calc (h * (2 * m) + u + 1) * (3 * (2 * m))
          ≤ m * (2 * m) * (3 * (2 * m)) := Nat.mul_le_mul_right (3 * (2 * m)) hhu
        _ = m * ((2 * m) * (3 * (2 * m))) := Nat.mul_assoc _ _ _
    rw [Nat.succ_mul] at hblk
    have hstep : (t' + 1) * (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) =
        t' * (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) +
        (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) :=
      Nat.succ_mul _ _
    omega

private lemma isCodeFrom_pfCloseBlock (K : Type*) {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m)) (pfStepGateOffset m t)
      (pfCloseBlock K m t) := by
  refine isCodeFrom_flatMap_range_const (pfStepGateOffset m t) m (3 * (2 * m)) _
    (fun hp _ => by rw [length_flatMap_range_const (2 * m) 3 _ (fun _ _ => rfl)]; omega)
    (fun hp hhp => ?_)
  refine isCodeFrom_flatMap_range_const (pfStepGateOffset m t + hp * (3 * (2 * m))) (2 * m) 3 _
    (fun _ _ => rfl) (fun v hv => ?_)
  dsimp only [pfCloseCell]
  have hdp := pfDpWire_lt_stepWireBase (t := t) hm hhp hv
  have hin : pfInWire (2 * m) v (2 * hp) < (2 * m) * (2 * m) := pfInWire_lt hv (by omega)
  have hbase : pfStepWireBase m t + hp * (3 * (2 * m)) + 3 * v =
      (2 * m) * (2 * m) + (pfStepGateOffset m t + hp * (3 * (2 * m)) + v * 3) := by
    simp only [pfStepWireBase]; omega
  refine isCodeFrom_arith_cons_bin .mul rfl (by simp only [pfNegOneWire, pfStepGateOffset]; omega)
    (by omega) (isCodeFrom_arith_cons_bin .mul rfl
      (by simp only [pfStepWireBase] at hdp; omega) (by omega)
      (isCodeFrom_arith_cons_bin .add rfl
        (by
          split_ifs
          · simp only [pfZeroWire, pfStepGateOffset]; omega
          · simp only [pfStepWireBase]; omega)
        (by omega) isCodeFrom_arith_nil))

private lemma isCodeFrom_pfPrefBlock (K : Type*) [Ring K] {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m))
      (pfStepGateOffset m t + m * (3 * (2 * m))) (pfPrefBlock K m t) := by
  refine Program.isCodeFrom_of_getElem fun j hj => ?_
  have hjm : j < m := by simpa [pfPrefBlock] using hj
  simp only [pfPrefBlock, List.getElem_map, List.getElem_range]
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨rfl, by simp⟩
  · have hbeq : (j == 0) = false := beq_false_of_ne hj0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hcl : pfCloseWire m t (j - 1) < pfStepWireBase m t + m * (3 * (2 * m)) := by
      simp only [pfCloseWire]
      have h1 : ((j - 1) + 1) * (3 * (2 * m)) ≤ m * (3 * (2 * m)) :=
        Nat.mul_le_mul_right (3 * (2 * m)) (by omega)
      rw [Nat.succ_mul] at h1
      omega
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      pfStepWireBase] at hcl ⊢
    omega

private lemma isCodeFrom_pfDpBlock (K : Type*) [Ring K] {m : ℕ} (hm : 0 < m) (t : ℕ) :
    Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m))
      (pfStepGateOffset m t + m * (3 * (2 * m)) + m) (pfDpBlock K m t) := by
  refine isCodeFrom_flatMap_range_const _ m ((2 * m) * (3 * (2 * m))) _
    (fun h _ => length_flatMap_range_const (2 * m) (3 * (2 * m)) _ (fun u _ => by
      rw [length_flatMap_range_const (2 * m) 3 _ (fun v _ => by
        dsimp only [pfDpCell]; split_ifs <;> rfl)]
      omega))
    (fun h hh => ?_)
  refine isCodeFrom_flatMap_range_const _ (2 * m) (3 * (2 * m)) _
    (fun u _ => by
      rw [length_flatMap_range_const (2 * m) 3 _ (fun v _ => by
        dsimp only [pfDpCell]; split_ifs <;> rfl)]
      omega)
    (fun u hu => ?_)
  refine isCodeFrom_flatMap_range_const _ (2 * m) 3 _
    (fun v _ => by dsimp only [pfDpCell]; split_ifs <;> rfl)
    (fun v hv => ?_)
  dsimp only [pfDpCell]
  have hbase : pfStepWireBase m t + m * (3 * (2 * m)) + m + (h * (2 * m) + u) * (3 * (2 * m)) +
      3 * v =
      (2 * m) * (2 * m) +
        (pfStepGateOffset m t + m * (3 * (2 * m)) + m + h * ((2 * m) * (3 * (2 * m))) +
          u * (3 * (2 * m)) + v * 3) := by
    simp only [pfStepWireBase]
    have : (h * (2 * m) + u) * (3 * (2 * m)) =
        h * ((2 * m) * (3 * (2 * m))) + u * (3 * (2 * m)) := by ring
    omega
  by_cases hlt : h < u / 2
  · simp only [ite_eq_left hlt]
    have hpm_lt : (if u % 2 == 0 then u + 1 else u - 1) < 2 * m := by
      by_cases hmod : u % 2 = 0
      · simp [hmod]; omega
      · have hbf : (u % 2 == 0) = false := beq_false_of_ne hmod
        simp [hbf]; omega
    have hin : pfInWire (2 * m) v (if u % 2 == 0 then u + 1 else u - 1) < (2 * m) * (2 * m) :=
      pfInWire_lt hv hpm_lt
    have hdp := pfDpWire_lt_stepWireBase (t := t) hm hh hv
    have hg0 : Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m))
        (pfStepGateOffset m t + m * (3 * (2 * m)) + m + h * ((2 * m) * (3 * (2 * m))) +
          u * (3 * (2 * m)) + v * 3)
        [if (if u % 2 == 0 then u + 1 else u - 1) % 2 == 0 then
            (.add, [pfZeroWire (2 * m), pfInWire (2 * m) v (if u % 2 == 0 then u + 1 else u - 1)])
          else (.mul, [pfNegOneWire (2 * m),
            pfInWire (2 * m) v (if u % 2 == 0 then u + 1 else u - 1)])] := by
      by_cases hpm2 : (if u % 2 == 0 then u + 1 else u - 1) % 2 = 0
      · have hbt : ((if u % 2 == 0 then u + 1 else u - 1) % 2 == 0) = true := beq_iff_eq.mpr hpm2
        simp only [hbt, ↓reduceIte]
        exact isCodeFrom_arith_cons_bin .add rfl
          (by simp only [pfZeroWire, pfStepGateOffset]; omega) (by omega) isCodeFrom_arith_nil
      · have hbf : ((if u % 2 == 0 then u + 1 else u - 1) % 2 == 0) = false := beq_false_of_ne hpm2
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact isCodeFrom_arith_cons_bin .mul rfl
          (by simp only [pfNegOneWire, pfStepGateOffset]; omega) (by omega) isCodeFrom_arith_nil
    refine ⟨hg0.1, isCodeFrom_arith_cons_bin .mul rfl
      (by simp only [pfStepWireBase] at hdp; omega) (by omega)
      (isCodeFrom_arith_cons_bin .add rfl
        (by
          by_cases hv0 : v = 0
          · subst hv0; simp only [beq_self_eq_true, ↓reduceIte, pfZeroWire, pfStepGateOffset]; omega
          · have hbf : (v == 0) = false := beq_false_of_ne hv0
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]; rw [hbase]; omega)
        (by omega) isCodeFrom_arith_nil)⟩
  · simp only [ite_eq_right hlt]
    refine isCodeFrom_arith_cons_const (0 : K) (isCodeFrom_arith_cons_const (0 : K) ?_)
    by_cases hu' : u = 2 * h + 1
    · have hbt : (u == 2 * h + 1) = true := beq_iff_eq.mpr hu'
      simp only [hbt, ↓reduceIte]
      exact isCodeFrom_arith_cons_bin .add rfl
        (by simp only [pfZeroWire, pfStepGateOffset]; omega)
        (by simp only [pfPrefWire, pfStepWireBase]; omega) isCodeFrom_arith_nil
    · have hbf : (u == 2 * h + 1) = false := beq_false_of_ne hu'
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact isCodeFrom_arith_cons_const (0 : K) isCodeFrom_arith_nil

private lemma isCodeFrom_pfEvenGates (K : Type*) [Ring K] {m : ℕ} (hm : 0 < m) :
    Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m)) 0 (pfEvenGates K m) := by
  have hc : Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m)) 0 (pfConstGates K) :=
    isCodeFrom_arith_cons_const 0
      (isCodeFrom_arith_cons_const 1 (isCodeFrom_arith_cons_const (-1) isCodeFrom_arith_nil))
  have hl0 : Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m)) 3 (pfLayer0Gates K m) := by
    refine isCodeFrom_flatMap_range_const 3 m (2 * m) _ (fun _ _ => by simp) fun h _ => ?_
    refine Program.isCodeFrom_of_getElem fun j hj => ?_
    simp only [List.getElem_map, List.getElem_range]
    split_ifs <;> exact ⟨rfl, by simp⟩
  have hlen0 : (pfConstGates K ++ pfLayer0Gates K m).length = 3 + m * (2 * m) := by
    simp only [List.length_append, pfConstGates, List.length_cons, List.length_nil,
      length_pfLayer0Gates]
  have hsteps : Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m)) (3 + m * (2 * m))
      ((List.range (m - 1)).flatMap (pfStepGates K m)) := by
    refine isCodeFrom_flatMap_range_const (3 + m * (2 * m)) (m - 1) (pfStepSize m) _
      (fun t _ => length_pfStepGates K m t) fun t _ => ?_
    have hoff : 3 + m * (2 * m) + t * pfStepSize m = pfStepGateOffset m t := rfl
    rw [hoff]
    refine isCodeFrom_arith_append (isCodeFrom_arith_append (isCodeFrom_pfCloseBlock K hm t) ?_) ?_
    · rw [length_pfCloseBlock]; exact isCodeFrom_pfPrefBlock K hm t
    · rw [List.length_append, length_pfCloseBlock, length_pfPrefBlock, ← Nat.add_assoc]
      exact isCodeFrom_pfDpBlock K hm t
  have hlen1 : (pfConstGates K ++ pfLayer0Gates K m ++
      (List.range (m - 1)).flatMap (pfStepGates K m)).length = pfStepGateOffset m (m - 1) := by
    rw [List.length_append, hlen0, length_flatMap_range_const (m - 1) (pfStepSize m) _
      (fun t _ => length_pfStepGates K m t)]
    rfl
  have hlen2 : (pfConstGates K ++ pfLayer0Gates K m ++
      (List.range (m - 1)).flatMap (pfStepGates K m) ++ pfCloseBlock K m (m - 1)).length =
      pfStepGateOffset m (m - 1) + m * (3 * (2 * m)) := by
    rw [List.length_append, hlen1, length_pfCloseBlock]
  have hfin : Program.IsCodeFrom (arithSignature K) ((2 * m) * (2 * m))
      (pfStepGateOffset m (m - 1) + m * (3 * (2 * m))) (pfFinalSumBlock K m) := by
    refine Program.isCodeFrom_of_getElem fun hp hhp => ?_
    have hhpm : hp < m := by simpa [pfFinalSumBlock] using hhp
    simp only [pfFinalSumBlock, List.getElem_map, List.getElem_range]
    have hcl : pfCloseWire m (m - 1) hp < pfStepWireBase m (m - 1) + m * (3 * (2 * m)) := by
      simp only [pfCloseWire]
      have h1 : (hp + 1) * (3 * (2 * m)) ≤ m * (3 * (2 * m)) :=
        Nat.mul_le_mul_right (3 * (2 * m)) hhpm
      rw [Nat.succ_mul] at h1
      omega
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, by simp only [pfStepWireBase] at hcl ⊢; omega⟩
    by_cases hp0 : hp = 0
    · subst hp0; simp only [beq_self_eq_true, ↓reduceIte, pfZeroWire, pfStepGateOffset]; omega
    · have hbf : (hp == 0) = false := beq_false_of_ne hp0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, pfStepWireBase]; omega
  dsimp only [pfEvenGates]
  refine isCodeFrom_arith_append (isCodeFrom_arith_append (isCodeFrom_arith_append
    (isCodeFrom_arith_append hc hl0) ?_) ?_) ?_
  · rw [zero_add, hlen0]; exact hsteps
  · rw [zero_add, hlen1]; exact isCodeFrom_pfCloseBlock K hm (m - 1)
  · rw [zero_add, hlen2]; exact hfin

lemma pfaffianCode_valid (K : Type*) [Ring K] (n : ℕ) :
    Program.IsCodeFrom (arithSignature K) (n * n) 0 (pfaffianCode K n).1 ∧
    (pfaffianCode K n).2.length = 1 ∧
    ∀ i ∈ (pfaffianCode K n).2, i < n * n + (pfaffianCode K n).1.length := by
  dsimp only [pfaffianCode]
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨isCodeFrom_arith_cons_const 1 isCodeFrom_arith_nil, rfl, by simp⟩
  · have hbeq0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · have hbeqe : (n % 2 == 0) = true := beq_iff_eq.mpr hev
      simp only [hbeqe, ↓reduceIte]
      set m := n / 2
      have hm : 0 < m := by omega
      have h2m : 2 * m = n := by omega
      rw [← h2m]
      refine ⟨isCodeFrom_pfEvenGates K hm, rfl, ?_⟩
      simp only [List.mem_singleton, forall_eq]
      rw [length_pfEvenGates]
      simp only [pfStepWireBase]
      omega
    · have hbeqe : (n % 2 == 0) = false := beq_false_of_ne hev
      simp only [hbeqe, Bool.false_eq_true, ↓reduceIte]
      exact ⟨isCodeFrom_arith_cons_const 0 isCodeFrom_arith_nil, rfl, by simp⟩

/-- Explicit division-free arithmetic circuit computing the Pfaffian of an `n × n` skew-symmetric
matrix over any commutative ring receiving constants from `K`. -/
def pfaffianCircuit (K : Type*) [Ring K] (n : ℕ) : Circuit (arithSignature K) (n * n) 1 :=
  (Circuit.ofCode (n * n) 1 (pfaffianCode K n)).get
    (Circuit.isSome_ofCode_iff.mpr (pfaffianCode_valid K n))

lemma code_pfaffianCircuit (K : Type*) [Ring K] (n : ℕ) :
    (pfaffianCircuit K n).code = pfaffianCode K n :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

lemma size_pfaffianCircuit_le (K : Type*) [Ring K] (n : ℕ) :
    (pfaffianCircuit K n).size ≤ n ^ 4 + 4 := by
  rw [← Circuit.length_code_fst, code_pfaffianCircuit]
  dsimp only [pfaffianCode]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hbeq0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · have hbeqe : (n % 2 == 0) = true := beq_iff_eq.mpr hev
      simp only [hbeqe, ↓reduceIte]
      rw [length_pfEvenGates]
      simp only [pfStepGateOffset, pfStepSize]
      set m := n / 2
      have h2m : n = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      rw [h2m]
      have hpow : (2 * m) ^ 4 = 16 * m ^ 4 := by ring
      rw [hpow]
      have h1 : (m - 1) * (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) +
          (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) =
          m * (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm1]
      have h2 : m * (m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m)))) =
          6 * m ^ 3 + m ^ 2 + 12 * m ^ 4 := by ring
      have h3 : m * (3 * (2 * m)) + m + m * ((2 * m) * (3 * (2 * m))) =
          6 * m ^ 2 + m + 12 * m ^ 3 := by ring
      have h5 : m * (2 * m) = 2 * m ^ 2 := by ring
      have h6 : m * (3 * (2 * m)) = 6 * m ^ 2 := by ring
      have hm_le : m ≤ m ^ 2 := by nlinarith
      have hm2_le : m ^ 2 ≤ m ^ 4 := by nlinarith
      omega
    · have hbeqe : (n % 2 == 0) = false := beq_false_of_ne hev
      simp only [hbeqe, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]
      omega

/-! ### Exact evaluation of `pfaffianCircuit` via `clowDP` -/

private lemma getElem?_pfEvenGates_const (K : Type*) [Ring K] (m : ℕ) :
    (pfEvenGates K m)[0]? = some (.const 0, []) ∧
    (pfEvenGates K m)[1]? = some (.const 1, []) ∧
    (pfEvenGates K m)[2]? = some (.const (-1), []) := by
  simp [pfEvenGates, pfConstGates]

private lemma getElem?_pfEvenGates_layer0 (K : Type*) [Ring K] {m h u : ℕ}
    (hh : h < m) (hu : u < 2 * m) :
    (pfEvenGates K m)[3 + (h * (2 * m) + u)]? =
      some (if u == 2 * h + 1 then (.const 1, []) else (.const 0, [])) := by
  have hlen0 : (pfConstGates K ++ pfLayer0Gates K m).length = 3 + m * (2 * m) := by
    simp only [List.length_append, pfConstGates, List.length_cons, List.length_nil,
      length_pfLayer0Gates]
  have hlt1 : 3 + (h * (2 * m) + u) < 3 + m * (2 * m) := by
    have h1 : (h + 1) * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right (2 * m) hh
    rw [Nat.succ_mul] at h1
    omega
  simp only [pfEvenGates]
  rw [List.getElem?_append_left (by simp only [List.length_append, hlen0]; omega),
    List.getElem?_append_left (by simp only [List.length_append, hlen0]; omega),
    List.getElem?_append_left (by simp only [hlen0]; omega),
    List.getElem?_append_right (by simp [pfConstGates])]
  simp only [pfConstGates, List.length_cons, List.length_nil, Nat.add_sub_cancel_left,
    pfLayer0Gates]
  rw [getElem?_flatMap_range_const m (2 * m) _ (fun _ _ => by simp) hh hu,
    List.getElem?_map, List.getElem?_range hu]
  rfl

private lemma getElem?_pfEvenGates_step (K : Type*) [Ring K] {m t r : ℕ}
    (ht : t < m - 1) (hr : r < pfStepSize m) :
    (pfEvenGates K m)[pfStepGateOffset m t + r]? = (pfStepGates K m t)[r]? := by
  have hlen0 : (pfConstGates K ++ pfLayer0Gates K m).length = 3 + m * (2 * m) := by
    simp only [List.length_append, pfConstGates, List.length_cons, List.length_nil,
      length_pfLayer0Gates]
  have hlenS : ((List.range (m - 1)).flatMap (pfStepGates K m)).length =
      (m - 1) * pfStepSize m :=
    length_flatMap_range_const (m - 1) (pfStepSize m) _ (fun i _ => length_pfStepGates K m i)
  have hltS : t * pfStepSize m + r < (m - 1) * pfStepSize m := by
    have h1 : (t + 1) * pfStepSize m ≤ (m - 1) * pfStepSize m :=
      Nat.mul_le_mul_right (pfStepSize m) ht
    rw [Nat.succ_mul] at h1
    omega
  simp only [pfEvenGates, pfStepGateOffset]
  rw [List.getElem?_append_left (by simp only [List.length_append, hlen0, hlenS]; omega),
    List.getElem?_append_left (by simp only [List.length_append, hlen0, hlenS]; omega),
    List.getElem?_append_right (by rw [hlen0]; omega),
    hlen0, show 3 + m * (2 * m) + t * pfStepSize m + r - (3 + m * (2 * m)) =
      t * pfStepSize m + r from by omega]
  exact getElem?_flatMap_range_const (m - 1) (pfStepSize m) _
    (fun i _ => length_pfStepGates K m i) ht hr

private lemma getElem?_pfEvenGates_close (K : Type*) [Ring K] {m t hp v o : ℕ}
    (ht : t < m) (hhp : hp < m) (hv : v < 2 * m) (ho : o < 3) :
    (pfEvenGates K m)[pfStepGateOffset m t + hp * (3 * (2 * m)) + 3 * v + o]? =
      (pfCloseCell K m t hp v)[o]? := by
  have hrel : hp * (3 * (2 * m)) + (v * 3 + o) < m * (3 * (2 * m)) := by
    have h1 : (hp + 1) * (3 * (2 * m)) ≤ m * (3 * (2 * m)) :=
      Nat.mul_le_mul_right (3 * (2 * m)) hhp
    rw [Nat.succ_mul] at h1
    have h2 : (v + 1) * 3 ≤ (2 * m) * 3 := Nat.mul_le_mul_right 3 hv
    rw [Nat.succ_mul] at h2
    omega
  have hcell : (pfCloseBlock K m t)[hp * (3 * (2 * m)) + (v * 3 + o)]? =
      (pfCloseCell K m t hp v)[o]? := by
    dsimp only [pfCloseBlock]
    rw [getElem?_flatMap_range_const m (3 * (2 * m)) _
        (fun _ _ => by rw [length_flatMap_range_const (2 * m) 3 _ (fun _ _ => rfl)]; omega)
        hhp (by omega),
      getElem?_flatMap_range_const (2 * m) 3 _ (fun _ _ => rfl) hv ho]
  have hidx_eq : pfStepGateOffset m t + hp * (3 * (2 * m)) + 3 * v + o =
      pfStepGateOffset m t + (hp * (3 * (2 * m)) + (v * 3 + o)) := by omega
  rw [hidx_eq]
  by_cases hlt : t < m - 1
  · rw [getElem?_pfEvenGates_step K hlt (by simp only [pfStepSize]; omega),
      pfStepGates,
      List.getElem?_append_left (by simp only [List.length_append, length_pfCloseBlock]; omega),
      List.getElem?_append_left (by rw [length_pfCloseBlock]; exact hrel), hcell]
  · have htm : t = m - 1 := by omega
    subst htm
    have hlen1 : (pfConstGates K ++ pfLayer0Gates K m ++
        (List.range (m - 1)).flatMap (pfStepGates K m)).length = pfStepGateOffset m (m - 1) := by
      simp only [List.length_append, pfConstGates, List.length_cons, List.length_nil,
        length_pfLayer0Gates,
        length_flatMap_range_const (m - 1) (pfStepSize m) _ (fun i _ => length_pfStepGates K m i),
        pfStepGateOffset]
    simp only [pfEvenGates]
    rw [List.getElem?_append_left
        (by simp only [List.length_append, hlen1, length_pfCloseBlock]; omega),
      List.getElem?_append_right (by rw [hlen1]; omega),
      hlen1, Nat.add_sub_cancel_left, hcell]

private lemma getElem?_pfEvenGates_pref (K : Type*) [Ring K] {m t h : ℕ}
    (ht : t < m - 1) (hh : h < m) :
    (pfEvenGates K m)[pfStepGateOffset m t + m * (3 * (2 * m)) + h]? =
      some (if h == 0 then (.const 0, [])
        else (.add, [pfStepWireBase m t + m * (3 * (2 * m)) + (h - 1),
          pfCloseWire m t (h - 1)])) := by
  have hidx_eq : pfStepGateOffset m t + m * (3 * (2 * m)) + h =
      pfStepGateOffset m t + (m * (3 * (2 * m)) + h) := by omega
  rw [hidx_eq, getElem?_pfEvenGates_step K ht (by simp only [pfStepSize]; omega)]
  simp only [pfStepGates]
  rw [List.getElem?_append_left (by
        simp only [List.length_append, length_pfCloseBlock, length_pfPrefBlock]; omega),
    List.getElem?_append_right (by rw [length_pfCloseBlock]; omega),
    length_pfCloseBlock, Nat.add_sub_cancel_left, pfPrefBlock, List.getElem?_map,
    List.getElem?_range hh]
  rfl

private lemma getElem?_pfEvenGates_dp (K : Type*) [Ring K] {m t h u v o : ℕ}
    (ht : t < m - 1) (hh : h < m) (hu : u < 2 * m) (hv : v < 2 * m) (ho : o < 3) :
    (pfEvenGates K m)[pfStepGateOffset m t + m * (3 * (2 * m)) + m +
        (h * (2 * m) + u) * (3 * (2 * m)) + 3 * v + o]? =
      (pfDpCell K m t h u v)[o]? := by
  have hmul : (h * (2 * m) + u) * (3 * (2 * m)) + 3 * v + o =
      h * ((2 * m) * (3 * (2 * m))) + (u * (3 * (2 * m)) + (v * 3 + o)) := by ring
  have hv_lt : v * 3 + o < 3 * (2 * m) := by omega
  have huv_lt : u * (3 * (2 * m)) + (v * 3 + o) < (2 * m) * (3 * (2 * m)) := by
    have h1 : (u + 1) * (3 * (2 * m)) ≤ (2 * m) * (3 * (2 * m)) :=
      Nat.mul_le_mul_right (3 * (2 * m)) hu
    rw [Nat.succ_mul] at h1
    omega
  have hhuv_lt : h * ((2 * m) * (3 * (2 * m))) + (u * (3 * (2 * m)) + (v * 3 + o)) <
      m * ((2 * m) * (3 * (2 * m))) := by
    have h1 : (h + 1) * ((2 * m) * (3 * (2 * m))) ≤ m * ((2 * m) * (3 * (2 * m))) :=
      Nat.mul_le_mul_right _ hh
    rw [Nat.succ_mul] at h1
    omega
  have hidx : pfStepGateOffset m t + m * (3 * (2 * m)) + m +
      (h * (2 * m) + u) * (3 * (2 * m)) + 3 * v + o =
      pfStepGateOffset m t + (m * (3 * (2 * m)) + m +
        (h * ((2 * m) * (3 * (2 * m))) + (u * (3 * (2 * m)) + (v * 3 + o)))) := by omega
  rw [hidx, getElem?_pfEvenGates_step K ht (by simp only [pfStepSize]; omega)]
  simp only [pfStepGates]
  rw [List.getElem?_append_right (by
        simp only [List.length_append, length_pfCloseBlock, length_pfPrefBlock]; omega),
    List.length_append, length_pfCloseBlock, length_pfPrefBlock, Nat.add_sub_cancel_left]
  dsimp only [pfDpBlock]
  rw [getElem?_flatMap_range_const m ((2 * m) * (3 * (2 * m))) _
      (fun _ _ => length_flatMap_range_const (2 * m) (3 * (2 * m)) _ fun _ _ => by
        rw [length_flatMap_range_const (2 * m) 3 _ fun _ _ => by
          dsimp only [pfDpCell]; split_ifs <;> rfl]
        omega) hh huv_lt,
    getElem?_flatMap_range_const (2 * m) (3 * (2 * m)) _
      (fun _ _ => by
        rw [length_flatMap_range_const (2 * m) 3 _ fun _ _ => by
          dsimp only [pfDpCell]; split_ifs <;> rfl]
        omega) hu hv_lt,
    getElem?_flatMap_range_const (2 * m) 3 _
      (fun _ _ => by dsimp only [pfDpCell]; split_ifs <;> rfl) hv ho]

private lemma getElem?_pfEvenGates_finalSum (K : Type*) [Ring K] {m hp : ℕ} (hhp : hp < m) :
    (pfEvenGates K m)[pfStepGateOffset m (m - 1) + m * (3 * (2 * m)) + hp]? =
      some (.add, [if hp == 0 then pfZeroWire (2 * m)
          else pfStepWireBase m (m - 1) + m * (3 * (2 * m)) + (hp - 1),
        pfCloseWire m (m - 1) hp]) := by
  have hlen2 : (pfConstGates K ++ pfLayer0Gates K m ++
      (List.range (m - 1)).flatMap (pfStepGates K m) ++ pfCloseBlock K m (m - 1)).length =
      pfStepGateOffset m (m - 1) + m * (3 * (2 * m)) := by
    simp only [List.length_append, pfConstGates, List.length_cons, List.length_nil,
      length_pfLayer0Gates,
      length_flatMap_range_const (m - 1) (pfStepSize m) _ (fun i _ => length_pfStepGates K m i),
      length_pfCloseBlock, pfStepGateOffset]
  simp only [pfEvenGates]
  rw [List.getElem?_append_right (by rw [hlen2]; omega), hlen2, Nat.add_sub_cancel_left,
    pfFinalSumBlock, List.getElem?_map, List.getElem?_range hhp]
  rfl

private lemma eval_pfEvenGates {K R : Type*} [Ring K] [CommRing R] (f : K →+* R)
    {m : ℕ} (hm : 0 < m) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    let n := 2 * m
    let x : Fin (n * n) → R := fun idx =>
      A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    (evalCode (arithInterpretationWith K f) 0 (List.ofFn x) (pfEvenGates K m)).getD
      (pfStepWireBase m (m - 1) + m * (3 * n) + (m - 1)) 0 = clowPfaffianEven A := by
  intro n x
  set ev := evalCode (arithInterpretationWith K f) 0 (List.ofFn x) (pfEvenGates K m)
  have hxlen : (List.ofFn x).length = n * n := List.length_ofFn
  have hcode := isCodeFrom_pfEvenGates K hm
  have hZero : ev.getD (pfZeroWire n) 0 = 0 := by
    simpa [ev, pfZeroWire] using eval_const_gate f hxlen hcode (getElem?_pfEvenGates_const K m).1
  have hNegOne : ev.getD (pfNegOneWire n) 0 = -1 := by
    simpa [ev, pfNegOneWire] using
      eval_const_gate f hxlen hcode (getElem?_pfEvenGates_const K m).2.2
  have hIn : ∀ (i j : Fin n), ev.getD (pfInWire n i.val j.val) 0 = A i j := by
    intro i j
    have hlt : pfInWire n i.val j.val < (List.ofFn x).length := by
      rw [hxlen]; exact pfInWire_lt i.isLt j.isLt
    rw [show ev.getD (pfInWire n i.val j.val) 0 =
        (List.ofFn x).getD (pfInWire n i.val j.val) 0 from
      getD_evalCode_of_lt _ 0 _ _ hlt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_ofFn]
    have hpair : finProdFinEquiv (i, j) = ⟨pfInWire n i.val j.val, pfInWire_lt i.isLt j.isLt⟩ := by
      ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, pfInWire]; ring
    dsimp only [x]
    rw [← hpair, Equiv.symm_apply_apply]
  have hclose_of_dp : ∀ (t : ℕ) (ht : t < m)
      (hdp : ∀ (h : Fin m) (u : Fin n), ev.getD (pfDpWire m t h.val u.val) 0 = clowDP A t h u)
      (hp : Fin m),
      ev.getD (pfCloseWire m t hp.val) 0 =
        ∑ v : Fin n, clowDP A t hp v * (-A v (evenVert hp)) := by
    intro t ht hdp hp
    have hpart : ∀ (k : ℕ) (hk : k < n),
        ev.getD (pfStepWireBase m t + hp.val * (3 * n) + 3 * k + 2) 0 =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val ≤ k),
            clowDP A t hp v * (-A v (evenVert hp)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := eval_mul_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 0) (by omega))
        have h1 := eval_mul_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 1) (by omega))
        have h2 := eval_add_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 2) (by omega))
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * 0 + 0) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * 0 by simp [pfStepWireBase, n]; omega] at h0
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * 0 + 1) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * 0 + 1 by
          simp [pfStepWireBase, n]; omega] at h1
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * 0 + 2) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * 0 + 2 by
          simp [pfStepWireBase, n]; omega] at h2
        have hfilt : Finset.univ.filter (fun v : Fin n => v.val ≤ 0) = {⟨0, hk⟩} := by
          ext v; simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
        change ev.getD (pfStepWireBase m t + hp.val * (3 * n) + 3 * 0 + 2) 0 = _
        rw [h2]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hev_val : (evenVert hp).val = 2 * hp.val := rfl
        rw [hZero, zero_add, h1, h0, hNegOne, hdp hp ⟨0, hk⟩, ← hev_val, hIn ⟨0, hk⟩ (evenVert hp)]
        ring
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have h0 := eval_mul_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 0) (by omega))
        have h1 := eval_mul_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 1) (by omega))
        have h2 := eval_add_gate f hxlen hcode
          (getElem?_pfEvenGates_close K ht hp.isLt hk (o := 2) (by omega))
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * (k + 1) + 0) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * (k + 1) by
          simp [pfStepWireBase, n]; omega] at h0
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * (k + 1) + 1) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * (k + 1) + 1 by
          simp [pfStepWireBase, n]; omega] at h1
        rw [show n * n + (pfStepGateOffset m t + hp.val * (3 * n) + 3 * (k + 1) + 2) =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * (k + 1) + 2 by
          simp [pfStepWireBase, n]; omega] at h2
        have hprev_idx : pfStepWireBase m t + hp.val * (3 * (2 * m)) + 3 * (k + 1) - 1 =
            pfStepWireBase m t + hp.val * (3 * n) + 3 * k + 2 := by dsimp only [n]; omega
        have hfilt : Finset.univ.filter (fun v : Fin n => v.val ≤ k + 1) =
            insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun v : Fin n => v.val ≤ k)) := by
          ext v; simp [Fin.ext_iff]; omega
        have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉
            Finset.univ.filter (fun v : Fin n => v.val ≤ k) := by simp
        rw [hfilt, Finset.sum_insert hnotmem]
        change ev.getD (pfStepWireBase m t + hp.val * (3 * n) + 3 * (k + 1) + 2) 0 = _
        have hbeq : ((k + 1) == 0) = false := by simp
        rw [h2]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hev_val : (evenVert hp).val = 2 * hp.val := rfl
        rw [hprev_idx, hprev, h1, h0, hNegOne, hdp hp ⟨k + 1, hk⟩, ← hev_val,
          hIn ⟨k + 1, hk⟩ (evenVert hp)]
        ring
    have hfull := hpart (n - 1) (by omega)
    have huniv : Finset.univ.filter (fun v : Fin n => v.val ≤ n - 1) = Finset.univ := by
      ext v; simp; omega
    rw [huniv] at hfull
    exact hfull
  have hdp_all : ∀ (t : ℕ) (ht : t < m) (h : Fin m) (u : Fin n),
      ev.getD (pfDpWire m t h.val u.val) 0 = clowDP A t h u := by
    intro t
    induction t with
    | zero =>
      intro _ h u
      have hg := getElem?_pfEvenGates_layer0 K h.isLt u.isLt
      have hidx : n * n + (3 + (h.val * n + u.val)) = pfDpWire m 0 h.val u.val := by
        simp only [pfDpWire, n]; omega
      by_cases hu : u = oddVert h
      · have hbeq : (u.val == 2 * h.val + 1) = true := by rw [hu, oddVert_val]; simp
        simp only [hbeq, ↓reduceIte] at hg
        have he := eval_const_gate f hxlen hcode hg
        rw [hidx] at he
        simpa [ev, clowDP_zero, hu] using he
      · have hbeq : (u.val == 2 * h.val + 1) = false :=
          beq_false_of_ne fun hEq => hu (Fin.ext hEq)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hg
        have he := eval_const_gate f hxlen hcode hg
        rw [hidx] at he
        simpa [ev, clowDP_zero, hu] using he
    | succ t ih =>
      intro ht h u
      have ht' : t < m - 1 := by omega
      have hclose := hclose_of_dp t (by omega) (ih (by omega))
      have hpref : ∀ (k : ℕ) (hk : k < m),
          ev.getD (pfPrefWire m t k) 0 =
            ∑ hp ∈ Finset.univ.filter (fun hp : Fin m => hp.val < k),
              ∑ v : Fin n, clowDP A t hp v * (-A v (evenVert hp)) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hg := getElem?_pfEvenGates_pref K ht' hk
          simp only [beq_self_eq_true, ↓reduceIte] at hg
          have he := eval_const_gate f hxlen hcode hg
          rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + 0) = pfPrefWire m t 0 by
            simp only [pfPrefWire, pfStepWireBase, n]; omega] at he
          simpa [ev] using he
        | succ k ihk =>
          intro hk
          have hg := getElem?_pfEvenGates_pref K ht' hk
          have hbeq : ((k + 1) == 0) = false := by simp
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hg
          have he := eval_add_gate f hxlen hcode hg
          rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + (k + 1)) =
              pfPrefWire m t (k + 1) by
            simp only [pfPrefWire, pfStepWireBase, n]; omega] at he
          have hfilt : Finset.univ.filter (fun hp : Fin m => hp.val < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun hp : Fin m => hp.val < k)) := by
            ext hp; simp [Fin.ext_iff]; omega
          have hnotmem : (⟨k, by omega⟩ : Fin m) ∉
              Finset.univ.filter (fun hp : Fin m => hp.val < k) := by simp
          rw [hfilt, Finset.sum_insert hnotmem]
          change ev.getD (pfPrefWire m t (k + 1)) 0 = _
          rw [he, show pfStepWireBase m t + m * (3 * (2 * m)) + k = pfPrefWire m t k from rfl,
            ihk (by omega), hclose ⟨k, by omega⟩, add_comm]
      by_cases hlt : h < pairIdx u
      · have hlt_nat : h.val < u.val / 2 := hlt
        have hne_odd : u ≠ oddVert h := by
          intro hEq; rw [hEq, pairIdx_oddVert] at hlt; exact lt_irrefl _ hlt
        have hpart : ∀ (k : ℕ) (hk : k < n),
            ev.getD (pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * k + 2) 0 =
              ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val ≤ k),
                clowDP A t h v * (A v (pairMate u) * pairSign R (pairMate u)) := by
          intro k
          have hstep_cell : ∀ (j : ℕ) (hj : j < n),
              ev.getD (pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                  3 * j) 0 = A ⟨j, hj⟩ (pairMate u) * pairSign R (pairMate u) := by
            intro j hj
            have hg0 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt hj (o := 0) (by omega)
            simp only [pfDpCell, ite_eq_left hlt_nat, List.getElem?_cons_zero] at hg0
            have he0 : n * n + (pfStepGateOffset m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * j + 0) =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) + 3 * j := by
              simp [pfStepWireBase, n]; omega
            have hpm_val : (if u.val % 2 == 0 then u.val + 1 else u.val - 1) =
                (pairMate u).val := by
              rw [pairMate_val]
              by_cases hm2 : u.val % 2 = 0
              · simp [hm2]
              · have : (u.val % 2 == 0) = false := beq_false_of_ne hm2; simp [hm2, this]
            by_cases hpm_even : (pairMate u).val % 2 = 0
            · have hbeq : ((if u.val % 2 == 0 then u.val + 1 else u.val - 1) % 2 == 0) = true := by
                rw [hpm_val]; exact beq_iff_eq.mpr hpm_even
              simp only [hbeq, ↓reduceIte] at hg0
              have he := eval_add_gate f hxlen hcode hg0
              rw [he0] at he
              change ev.getD _ 0 = _
              rw [he, hZero, zero_add, hpm_val, hIn ⟨j, hj⟩ (pairMate u),
                pairSign_of_even R hpm_even, mul_one]
            · have hbeq : ((if u.val % 2 == 0 then u.val + 1 else u.val - 1) % 2 == 0) = false := by
                rw [hpm_val]; exact beq_false_of_ne hpm_even
              simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hg0
              have he := eval_mul_gate f hxlen hcode hg0
              rw [he0] at he
              change ev.getD _ 0 = _
              rw [he, hNegOne, hpm_val, hIn ⟨j, hj⟩ (pairMate u),
                pairSign_of_odd R hpm_even]
              ring
          induction k with
          | zero =>
            intro hk
            have hg1 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt hk (o := 1) (by omega)
            have hg2 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt hk (o := 2) (by omega)
            simp only [pfDpCell, ite_eq_left hlt_nat, List.getElem?_cons_succ,
              List.getElem?_cons_zero, beq_self_eq_true, ↓reduceIte] at hg1 hg2
            have h1 := eval_mul_gate f hxlen hcode hg1
            have h2 := eval_add_gate f hxlen hcode hg2
            rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * 0 + 1) =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * 0 + 1 by simp [pfStepWireBase, n]; omega] at h1
            rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * 0 + 2) =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * 0 + 2 by simp [pfStepWireBase, n]; omega] at h2
            have hfilt : Finset.univ.filter (fun v : Fin n => v.val ≤ 0) = {⟨0, hk⟩} := by
              ext v; simp [Fin.ext_iff]
            rw [hfilt, Finset.sum_singleton]
            change ev.getD _ 0 = _
            rw [h2, hZero, zero_add, h1, ih (by omega) h ⟨0, hk⟩, hstep_cell 0 hk]
          | succ k ihk =>
            intro hk
            have hg1 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt hk (o := 1) (by omega)
            have hg2 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt hk (o := 2) (by omega)
            have hbeq : ((k + 1) == 0) = false := by simp
            simp only [pfDpCell, ite_eq_left hlt_nat, List.getElem?_cons_succ,
              List.getElem?_cons_zero, hbeq, Bool.false_eq_true, ↓reduceIte] at hg1 hg2
            have h1 := eval_mul_gate f hxlen hcode hg1
            have h2 := eval_add_gate f hxlen hcode hg2
            rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * (k + 1) + 1) =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * (k + 1) + 1 by simp [pfStepWireBase, n]; omega] at h1
            rw [show n * n + (pfStepGateOffset m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * (k + 1) + 2) =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * (k + 1) + 2 by simp [pfStepWireBase, n]; omega] at h2
            have hprev_idx : pfStepWireBase m t + m * (3 * n) + m +
                (h.val * n + u.val) * (3 * n) + 3 * (k + 1) - 1 =
                pfStepWireBase m t + m * (3 * n) + m + (h.val * n + u.val) * (3 * n) +
                3 * k + 2 := by omega
            have hfilt : Finset.univ.filter (fun v : Fin n => v.val ≤ k + 1) =
                insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun v : Fin n => v.val ≤ k)) := by
              ext v; simp [Fin.ext_iff]; omega
            have hnotmem : (⟨k + 1, hk⟩ : Fin n) ∉
                Finset.univ.filter (fun v : Fin n => v.val ≤ k) := by simp
            rw [hfilt, Finset.sum_insert hnotmem]
            change ev.getD _ 0 = _
            rw [h2, hprev_idx, ihk (by omega), h1, ih (by omega) h ⟨k + 1, hk⟩,
              hstep_cell (k + 1) hk, add_comm]
        have hfull := hpart (n - 1) (by omega)
        have huniv : Finset.univ.filter (fun v : Fin n => v.val ≤ n - 1) = Finset.univ := by
          ext v; simp; omega
        rw [huniv] at hfull
        simp only [clowDP_succ, ite_eq_left hlt, ite_eq_right hne_odd, add_zero]
        exact hfull
      · have hnot_nat : ¬ (h.val < u.val / 2) := hlt
        have hg2 := getElem?_pfEvenGates_dp K ht' h.isLt u.isLt (show n - 1 < n by omega)
          (o := 2) (by omega)
        simp only [pfDpCell, ite_eq_right hnot_nat, List.getElem?_cons_succ,
          List.getElem?_cons_zero] at hg2
        have he2 : n * n + (pfStepGateOffset m t + m * (3 * n) + m +
            (h.val * n + u.val) * (3 * n) + 3 * (n - 1) + 2) =
            pfDpWire m (t + 1) h.val u.val := by
          simp only [pfDpWire, pfStepWireBase, n]; omega
        by_cases hu : u = oddVert h
        · have hbeq : (u.val == 2 * h.val + 1) = true := by rw [hu, oddVert_val]; simp
          simp only [hbeq, ↓reduceIte] at hg2
          have he := eval_add_gate f hxlen hcode hg2
          rw [he2] at he
          simp only [clowDP_succ, ite_eq_right hlt, ite_eq_left hu, zero_add]
          change ev.getD _ 0 = _
          rw [he, hZero, zero_add, hpref h.val h.isLt]
          rfl
        · have hbeq : (u.val == 2 * h.val + 1) = false :=
            beq_false_of_ne fun hEq => hu (Fin.ext hEq)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hg2
          have he := eval_const_gate f hxlen hcode hg2
          rw [he2] at he
          simp only [clowDP_succ, ite_eq_right hlt, ite_eq_right hu, add_zero]
          simpa [ev] using he
  have hclose_last := hclose_of_dp (m - 1) (by omega) (hdp_all (m - 1) (by omega))
  have hfinal_part : ∀ (k : ℕ) (hk : k < m),
      ev.getD (pfStepWireBase m (m - 1) + m * (3 * n) + k) 0 =
        ∑ hp ∈ Finset.univ.filter (fun hp : Fin m => hp.val ≤ k),
          ∑ v : Fin n, clowDP A (m - 1) hp v * (-A v (evenVert hp)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hg := getElem?_pfEvenGates_finalSum K hk
      simp only [beq_self_eq_true, ↓reduceIte] at hg
      have he := eval_add_gate f hxlen hcode hg
      rw [show n * n + (pfStepGateOffset m (m - 1) + m * (3 * n) + 0) =
          pfStepWireBase m (m - 1) + m * (3 * n) + 0 by
        simp only [pfStepWireBase, n]; omega] at he
      have hfilt : Finset.univ.filter (fun hp : Fin m => hp.val ≤ 0) = {⟨0, hk⟩} := by
        ext hp; simp [Fin.ext_iff]
      rw [hfilt, Finset.sum_singleton]
      change ev.getD _ 0 = _
      rw [he, hZero, zero_add, hclose_last ⟨0, hk⟩]
    | succ k ihk =>
      intro hk
      have hg := getElem?_pfEvenGates_finalSum K hk
      have hbeq : ((k + 1) == 0) = false := by simp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hg
      have he := eval_add_gate f hxlen hcode hg
      rw [show n * n + (pfStepGateOffset m (m - 1) + m * (3 * n) + (k + 1)) =
          pfStepWireBase m (m - 1) + m * (3 * n) + (k + 1) by
        simp only [pfStepWireBase, n]; omega] at he
      have hfilt : Finset.univ.filter (fun hp : Fin m => hp.val ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun hp : Fin m => hp.val ≤ k)) := by
        ext hp; simp [Fin.ext_iff]; omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin m) ∉
          Finset.univ.filter (fun hp : Fin m => hp.val ≤ k) := by simp
      rw [hfilt, Finset.sum_insert hnotmem]
      change ev.getD _ 0 = _
      rw [he, ihk (by omega), hclose_last ⟨k + 1, hk⟩, add_comm]
  have hfull := hfinal_part (m - 1) (by omega)
  have huniv : Finset.univ.filter (fun hp : Fin m => hp.val ≤ m - 1) = Finset.univ := by
    ext hp; simp; omega
  rw [huniv] at hfull
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simpa [clowPfaffianEven_succ] using hfull

/-- Evaluating `pfaffianCircuit K n` over any commutative ring `R` receiving a ring homomorphism
`f : K →+* R` on any alternating `n × n` matrix `A` yields `pfaffian A`. -/
theorem eval_pfaffianCircuit_hom {K R : Type*} [Ring K] [CommRing R] (f : K →+* R)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) :
    (pfaffianCircuit K n).eval (arithInterpretationWith K f)
      (fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) 0 =
    pfaffian A := by
  rw [← clowPfaffian_eq_pfaffian hA, Circuit.eval_eq_getD _ _ 0]
  have hout : ((pfaffianCircuit K n).outputs 0).toNat = (pfaffianCode K n).2[0]'(by
      rw [(pfaffianCode_valid K n).2.1]; omega) := by
    have hc := code_pfaffianCircuit K n
    have h2 : (pfaffianCircuit K n).code.2 = (pfaffianCode K n).2 := congrArg Prod.snd hc
    have hget := congrArg (fun l => l[0]?) h2
    simp only [Circuit.code, List.getElem?_ofFn] at hget
    rw [List.getElem?_eq_getElem (by rw [(pfaffianCode_valid K n).2.1]; omega)] at hget
    exact Option.some.inj hget
  rw [hout, code_pfaffianCircuit]
  dsimp only [pfaffianCode]
  by_cases hn0 : n = 0
  · subst hn0
    rw [clowPfaffian_of_even _ rfl]
    simp only [beq_self_eq_true, ↓reduceIte, List.getElem_cons_zero]
    have hcode : Program.IsCodeFrom (arithSignature K) (0 * 0) 0 [(.const 1, [])] :=
      isCodeFrom_arith_cons_const 1 isCodeFrom_arith_nil
    have he := eval_const_gate f (List.length_ofFn (f := fun idx : Fin (0 * 0) =>
      A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) hcode (j := 0) rfl
    simpa [clowPfaffianEven_zero] using he
  · have hbeq0 : (n == 0) = false := beq_false_of_ne hn0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hev : n % 2 = 0
    · rw [clowPfaffian_of_even _ hev]
      have hbeqe : (n % 2 == 0) = true := beq_iff_eq.mpr hev
      simp only [hbeqe, ↓reduceIte, List.getElem_cons_zero]
      set m := n / 2
      have hm : 0 < m := by omega
      have h2m : 2 * m = n := by omega
      let A' : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
        A.submatrix (Fin.cast h2m) (Fin.cast h2m)
      have hev_eval := eval_pfEvenGates (K := K) f hm A'
      have hfun_eq :
          List.ofFn (fun idx : Fin (n * n) =>
            A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
          List.ofFn (fun idx : Fin ((2 * m) * (2 * m)) =>
            A' (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
        refine List.ext_getElem (by simp [h2m]) fun i hi₁ hi₂ => ?_
        simp only [List.getElem_ofFn, A', Matrix.submatrix_apply]
        congr 1 <;> ext <;> simp [finProdFinEquiv, h2m]
      rw [hfun_eq]
      exact hev_eval
    · rw [clowPfaffian_of_odd _ hev]
      have hbeqe : (n % 2 == 0) = false := beq_false_of_ne hev
      simp only [hbeqe, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
      have hcode : Program.IsCodeFrom (arithSignature K) (n * n) 0 [(.const 0, [])] :=
        isCodeFrom_arith_cons_const 0 isCodeFrom_arith_nil
      have he := eval_const_gate f (List.length_ofFn (f := fun idx : Fin (n * n) =>
        A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) hcode (j := 0) rfl
      simpa using he

/-- Evaluating `pfaffianCircuit K n` over any commutative `K`-algebra `R` on an alternating matrix
`A` outputs `pfaffian A`. -/
theorem eval_pfaffianCircuit {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsAlternating A) :
    (pfaffianCircuit K n).eval (arithInterpretationWith K (algebraMap K R))
      (fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) 0 =
    pfaffian A :=
  eval_pfaffianCircuit_hom (algebraMap K R) hA

/-- Generic `n × n` skew-symmetric matrix of indeterminates over `K`: entry `(i, j)` is
`X (finProdFinEquiv (i, j))` for `i < j`, `-X (finProdFinEquiv (j, i))` for `j < i`, and `0` on
the diagonal. -/
@[expose] noncomputable def genericSkewMatrix (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) K) :=
  Matrix.of fun i j =>
    if i < j then MvPolynomial.X (finProdFinEquiv (i, j))
    else if j < i then -MvPolynomial.X (finProdFinEquiv (j, i))
    else 0

lemma isAlternating_genericSkewMatrix (K : Type*) [CommRing K] (n : ℕ) :
    IsAlternating (genericSkewMatrix K n) := by
  refine ⟨fun i => by simp [genericSkewMatrix], fun i j => ?_⟩
  simp only [genericSkewMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

/-- **Proposition 2.1 (`prop:Pfaffian`, `main.tex:467-470`, algebraic & size part)**: over any
commutative ring `K`, there exists a division-free arithmetic circuit (`arithSignature K`, fan-in
`≤ 2`) of size `≤ n ^ 4 + 4` whose output on the indeterminate entries of the generic `n × n`
skew-symmetric matrix is the polynomial `pfaffian (genericSkewMatrix K n)`, and whose evaluation
on every alternating `n × n` matrix `A` over every commutative `K`-algebra `R` equals `pfaffian A`.
-/
theorem prop_Pfaffian (K : Type*) [CommRing K] (n : ℕ) :
    ∃ c : Circuit (arithSignature K) (n * n) 1,
      c.size ≤ n ^ 4 + 4 ∧
      c.eval (arithInterpretationWith K MvPolynomial.C)
        (fun idx => genericSkewMatrix K n (finProdFinEquiv.symm idx).1
          (finProdFinEquiv.symm idx).2) 0 =
        pfaffian (genericSkewMatrix K n) ∧
      ∀ {R : Type*} [CommRing R] [Algebra K R] {A : Matrix (Fin n) (Fin n) R},
        IsAlternating A →
          c.eval (arithInterpretationWith K (algebraMap K R))
            (fun idx => A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) 0 =
          pfaffian A :=
  ⟨pfaffianCircuit K n, size_pfaffianCircuit_le K n,
    eval_pfaffianCircuit_hom MvPolynomial.C (isAlternating_genericSkewMatrix K n),
    fun hA => eval_pfaffianCircuit hA⟩

/-! ### Polynomial-time constructibility of `pfaffianCircuit ℤ n` (`prop:Pfaffian`) -/

/-- Canonical binary encoding of `ArithOp ℤ`. -/
@[expose] def encArithOpInt : ArithOp ℤ ↪ List Bool :=
  (⟨fun op => match op with
      | .add => Sum.inl false
      | .mul => Sum.inl true
      | .const z => Sum.inr z,
    fun a b h => by cases a <;> cases b <;> simp_all⟩ : ArithOp ℤ ↪ Bool ⊕ ℤ).trans
    (encSum encBool encIntBin)

private abbrev encIntGate : (ArithOp ℤ × List ℕ) ↪ List Bool :=
  encPair encArithOpInt (encList encNat)

private lemma polyTime_gate0 {α : Type} {encIn : α ↪ List Bool} (op : ArithOp ℤ) :
    ComputableInPolyTime (fun _ : α => (op, ([] : List ℕ))) encIn encIntGate :=
  ComputableInPolyTime.const _

private lemma polyTime_singleton_nat {α : Type} {encIn : α ↪ List Bool} {a : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => [a x]) encIn (encList encNat) :=
  (ComputableInPolyTime.cons encNat).comp
    ((ComputableInPolyTime.unary_to_binary.comp ha).pair
      (ComputableInPolyTime.const (encOut := encList encNat) []))

private lemma polyTime_gate2 {α : Type} {encIn : α ↪ List Bool} (op : ArithOp ℤ)
    {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => (op, [a x, b x])) encIn encIntGate :=
  (ComputableInPolyTime.const (encOut := encArithOpInt) op).pair
    ((ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.unary_to_binary.comp ha).pair (polyTime_singleton_nat hb)))

private lemma polyTime_list3 {α : Type} {encIn : α ↪ List Bool}
    {g0 g1 g2 : α → ArithOp ℤ × List ℕ}
    (h0 : ComputableInPolyTime g0 encIn encIntGate)
    (h1 : ComputableInPolyTime g1 encIn encIntGate)
    (h2 : ComputableInPolyTime g2 encIn encIntGate) :
    ComputableInPolyTime (fun x => [g0 x, g1 x, g2 x]) encIn (encList encIntGate) :=
  h0.cons' (h1.cons' (h2.cons' (ComputableInPolyTime.const (encOut := encList encIntGate) [])))

private lemma polyTime_pfStepSize : ComputableInPolyTime pfStepSize encUnary encUnary := by
  unfold pfStepSize; fun_prop

private lemma polyTime_pfStepGateOffset :
    ComputableInPolyTime (fun p : ℕ × ℕ => pfStepGateOffset p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold pfStepGateOffset
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ => pfStepSize p.1)
      (encPair encUnary encUnary) encUnary :=
    polyTime_pfStepSize.comp (ComputableInPolyTime.fst _ _)
  fun_prop

private lemma polyTime_pfStepWireBase :
    ComputableInPolyTime (fun p : ℕ × ℕ => pfStepWireBase p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold pfStepWireBase
  have ho := polyTime_pfStepGateOffset
  fun_prop

private lemma polyTime_pfCloseWire :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pfCloseWire p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold pfCloseWire
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pfStepWireBase p.1.1 p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    polyTime_pfStepWireBase.comp (ComputableInPolyTime.fst _ _)
  fun_prop

private lemma polyTime_pfPrefWire :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pfPrefWire p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  unfold pfPrefWire
  have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pfStepWireBase p.1.1 p.1.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    polyTime_pfStepWireBase.comp (ComputableInPolyTime.fst _ _)
  fun_prop

private lemma polyTime_pfDpWire :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfDpWire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let enc4 := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have heq : (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfDpWire p.1.1.1 p.1.1.2 p.1.2 p.2) =
      fun p => if p.1.1.2 == 0 then
          (2 * p.1.1.1) * (2 * p.1.1.1) + 3 + (p.1.2 * (2 * p.1.1.1) + p.2)
        else
          pfStepWireBase p.1.1.1 (p.1.1.2 - 1) + p.1.1.1 * (3 * (2 * p.1.1.1)) + p.1.1.1 +
            (p.1.2 * (2 * p.1.1.1) + p.2) * (3 * (2 * p.1.1.1)) +
            3 * (2 * p.1.1.1 - 1) + 2 := by
    funext ⟨⟨⟨m, t⟩, h⟩, u⟩; cases t <;> simp [pfDpWire]
  rw [heq]
  have harg : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.1.2 - 1))
      enc4 (encPair encUnary encUnary) := by fun_prop
  have hb : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfStepWireBase p.1.1.1 (p.1.1.2 - 1)) enc4 encUnary :=
    polyTime_pfStepWireBase.comp harg
  exact ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)

private lemma polyTime_pfCloseCell :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfCloseCell ℤ p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encIntGate) := by
  let enc4 := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hbase : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
        pfStepWireBase p.1.1.1 p.1.1.2 + p.1.2 * (3 * (2 * p.1.1.1)) + 3 * p.2)
      enc4 encUnary := by
    have hmt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.1.1, p.1.1.2))
        enc4 (encPair encUnary encUnary) := by fun_prop
    have hb := polyTime_pfStepWireBase.comp hmt
    fun_prop
  have hzw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfZeroWire (2 * p.1.1.1))
      enc4 encUnary := by unfold pfZeroWire; fun_prop
  have hnw : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfNegOneWire (2 * p.1.1.1))
      enc4 encUnary := by unfold pfNegOneWire; fun_prop
  have hin : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => pfInWire (2 * p.1.1.1) p.2 (2 * p.1.2)) enc4 encUnary := by
    unfold pfInWire; fun_prop
  have hprev := ComputableInPolyTime.ite
    (by fun_prop : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2 == 0) enc4 encBool) hzw
    (ComputableInPolyTime.unary_sub' hbase (ComputableInPolyTime.const 1))
  exact polyTime_list3 (polyTime_gate2 .mul hnw hin)
    (polyTime_gate2 .mul polyTime_pfDpWire hbase)
    (polyTime_gate2 .add hprev
      (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1)))

private lemma polyTime_pfCloseBlock :
    ComputableInPolyTime (fun p : ℕ × ℕ => pfCloseBlock ℤ p.1 p.2)
      (encPair encUnary encUnary) (encList encIntGate) := by
  unfold pfCloseBlock
  exact ComputableInPolyTime.flatMapWithInput (by fun_prop)
    (ComputableInPolyTime.flatMapWithInput (by fun_prop) polyTime_pfCloseCell)

private lemma polyTime_pfPrefBlock :
    ComputableInPolyTime (fun p : ℕ × ℕ => pfPrefBlock ℤ p.1 p.2)
      (encPair encUnary encUnary) (encList encIntGate) := by
  unfold pfPrefBlock
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hpb : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        pfStepWireBase p.1.1 p.1.2 + p.1.1 * (3 * (2 * p.1.1)) + (p.2 - 1)) enc3 encUnary := by
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pfStepWireBase p.1.1 p.1.2)
        enc3 encUnary := polyTime_pfStepWireBase.comp (ComputableInPolyTime.fst _ _)
    fun_prop
  have hcwArg : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => ((p.1.1, p.1.2), p.2 - 1))
      enc3 enc3 := by fun_prop
  exact ComputableInPolyTime.ite (by fun_prop) (polyTime_gate0 (.const 0))
    (polyTime_gate2 .add hpb (polyTime_pfCloseWire.comp hcwArg))

private lemma polyTime_pfDpCell :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => pfDpCell ℤ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
      (encList encIntGate) := by
  let enc5 := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  have hmt : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (p.1.1.1.1, p.1.1.1.2))
      enc5 (encPair encUnary encUnary) := by fun_prop
  have hmth : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => ((p.1.1.1.1, p.1.1.1.2), p.1.1.2))
      enc5 (encPair (encPair encUnary encUnary) encUnary) := by fun_prop
  have hmthv : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (((p.1.1.1.1, p.1.1.1.2), p.1.1.2), p.2))
      enc5 (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) := by fun_prop
  have hbase : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        pfStepWireBase p.1.1.1.1 p.1.1.1.2 + p.1.1.1.1 * (3 * (2 * p.1.1.1.1)) + p.1.1.1.1 +
          (p.1.1.2 * (2 * p.1.1.1.1) + p.1.2) * (3 * (2 * p.1.1.1.1)) + 3 * p.2)
      enc5 encUnary := by
    have hb := polyTime_pfStepWireBase.comp hmt
    fun_prop
  have hzw : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => pfZeroWire (2 * p.1.1.1.1))
      enc5 encUnary := by unfold pfZeroWire; fun_prop
  have hnw : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => pfNegOneWire (2 * p.1.1.1.1))
      enc5 encUnary := by unfold pfNegOneWire; fun_prop
  have hprev := ComputableInPolyTime.ite
    (by fun_prop : ComputableInPolyTime (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2 == 0) enc5 encBool)
    hzw (ComputableInPolyTime.unary_sub' hbase (ComputableInPolyTime.const 1))
  have hpm : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        if p.1.2 % 2 == 0 then p.1.2 + 1 else p.1.2 - 1) enc5 encUnary :=
    ComputableInPolyTime.ite (by fun_prop) (by fun_prop) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => decide (p.1.1.2 < p.1.2 / 2)) enc5 encBool :=
    ComputableInPolyTime.unary_lt.comp ((by fun_prop : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (p.1.1.2, p.1.2 / 2)) enc5 (encPair encUnary encUnary)))
  have hin : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        pfInWire (2 * p.1.1.1.1) p.2 (if p.1.2 % 2 == 0 then p.1.2 + 1 else p.1.2 - 1))
      enc5 encUnary := by
    unfold pfInWire
    exact ComputableInPolyTime.unary_add' (by fun_prop) hpm
  have hbr1 := polyTime_list3
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.unary_mod' hpm (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const 0))
      (polyTime_gate2 .add hzw hin) (polyTime_gate2 .mul hnw hin))
    (polyTime_gate2 .mul (polyTime_pfDpWire.comp hmthv) hbase)
    (polyTime_gate2 .add hprev
      (ComputableInPolyTime.unary_add' hbase (ComputableInPolyTime.const 1)))
  have hbr2 := polyTime_list3 (polyTime_gate0 (.const 0)) (polyTime_gate0 (.const 0))
    (ComputableInPolyTime.ite
      (by fun_prop : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2 == 2 * p.1.1.2 + 1) enc5 encBool)
      (polyTime_gate2 .add hzw (polyTime_pfPrefWire.comp hmth)) (polyTime_gate0 (.const 0)))
  have hite := ComputableInPolyTime.ite hcond hbr1 hbr2
  convert hite using 1
  funext p
  dsimp only [pfDpCell]
  by_cases h : p.1.1.2 < p.1.2 / 2 <;> simp [h]

private lemma polyTime_pfStepGates :
    ComputableInPolyTime (fun p : ℕ × ℕ => pfStepGates ℤ p.1 p.2)
      (encPair encUnary encUnary) (encList encIntGate) := by
  have hDp : ComputableInPolyTime (fun p : ℕ × ℕ => pfDpBlock ℤ p.1 p.2)
      (encPair encUnary encUnary) (encList encIntGate) := by
    unfold pfDpBlock
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (ComputableInPolyTime.flatMapWithInput (by fun_prop)
        (ComputableInPolyTime.flatMapWithInput (by fun_prop) polyTime_pfDpCell))
  unfold pfStepGates
  exact (ComputableInPolyTime.listAppend encIntGate).comp
    (((ComputableInPolyTime.listAppend encIntGate).comp
      (polyTime_pfCloseBlock.pair polyTime_pfPrefBlock)).pair hDp)

private lemma polyTime_pfEvenGates :
    ComputableInPolyTime (pfEvenGates ℤ) encUnary (encList encIntGate) := by
  unfold pfEvenGates
  have hL0 : ComputableInPolyTime (pfLayer0Gates ℤ) encUnary (encList encIntGate) := by
    unfold pfLayer0Gates
    exact ComputableInPolyTime.flatMapWithInput (by fun_prop)
      (ComputableInPolyTime.mapWithInput (by fun_prop)
        (ComputableInPolyTime.ite (by fun_prop)
          (polyTime_gate0 (.const 1)) (polyTime_gate0 (.const 0))))
  have hSteps : ComputableInPolyTime
      (fun m : ℕ => (List.range (m - 1)).flatMap fun t => pfStepGates ℤ m t)
      encUnary (encList encIntGate) :=
    ComputableInPolyTime.flatMapWithInput (by fun_prop) polyTime_pfStepGates
  have hCloseLast : ComputableInPolyTime (fun m : ℕ => pfCloseBlock ℤ m (m - 1))
      encUnary (encList encIntGate) :=
    polyTime_pfCloseBlock.comp (by fun_prop : ComputableInPolyTime
      (fun m : ℕ => (m, m - 1)) encUnary (encPair encUnary encUnary))
  have hFinalSum : ComputableInPolyTime (pfFinalSumBlock ℤ) encUnary (encList encIntGate) := by
    unfold pfFinalSumBlock
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hsb : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          pfStepWireBase p.1 (p.1 - 1) + p.1 * (3 * (2 * p.1)) + (p.2 - 1))
        (encPair encUnary encUnary) encUnary := by
      have hb : ComputableInPolyTime (fun p : ℕ × ℕ => pfStepWireBase p.1 (p.1 - 1))
          (encPair encUnary encUnary) encUnary :=
        polyTime_pfStepWireBase.comp (by fun_prop : ComputableInPolyTime
          (fun p : ℕ × ℕ => (p.1, p.1 - 1)) (encPair encUnary encUnary) (encPair encUnary encUnary))
      fun_prop
    have hzw : ComputableInPolyTime (fun p : ℕ × ℕ => pfZeroWire (2 * p.1))
        (encPair encUnary encUnary) encUnary := by unfold pfZeroWire; fun_prop
    have hcw : ComputableInPolyTime (fun p : ℕ × ℕ => pfCloseWire p.1 (p.1 - 1) p.2)
        (encPair encUnary encUnary) encUnary :=
      polyTime_pfCloseWire.comp (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × ℕ => ((p.1, p.1 - 1), p.2))
        (encPair encUnary encUnary) (encPair (encPair encUnary encUnary) encUnary))
    exact polyTime_gate2 .add (ComputableInPolyTime.ite (by fun_prop) hzw hsb) hcw
  have h1 := (ComputableInPolyTime.listAppend encIntGate).comp
    ((ComputableInPolyTime.const (encOut := encList encIntGate) (pfConstGates ℤ)).pair hL0)
  have h2 := (ComputableInPolyTime.listAppend encIntGate).comp (h1.pair hSteps)
  have h3 := (ComputableInPolyTime.listAppend encIntGate).comp (h2.pair hCloseLast)
  exact (ComputableInPolyTime.listAppend encIntGate).comp (h3.pair hFinalSum)

/-- **Proposition 2.1 (`prop:Pfaffian`, `main.tex:467-470`, polynomial-time uniformity)**:
constructing the encoded division-free Pfaffian arithmetic circuit `pfaffianCircuit ℤ n` from `n`
in unary is computable in polynomial time on a multi-tape Turing machine. -/
theorem prop_Pfaffian_polyTime :
    ComputableInPolyTime
      (fun n : ℕ => (⟨n * n, pfaffianCircuit ℤ n⟩ : Σ k, Circuit (arithSignature ℤ) k 1))
      encUnary (Circuit.encCircuit encArithOpInt 1) := by
  have hcode : ComputableInPolyTime (pfaffianCode ℤ) encUnary (Circuit.encCode encArithOpInt) := by
    unfold pfaffianCode
    have hg : ComputableInPolyTime (fun n : ℕ => pfEvenGates ℤ (n / 2))
        encUnary (encList encIntGate) :=
      polyTime_pfEvenGates.comp (by fun_prop)
    have hout : ComputableInPolyTime
        (fun n : ℕ =>
          pfStepWireBase (n / 2) (n / 2 - 1) + (n / 2) * (3 * (2 * (n / 2))) + (n / 2 - 1))
        encUnary encUnary := by
      have hb : ComputableInPolyTime (fun n : ℕ => pfStepWireBase (n / 2) (n / 2 - 1))
          encUnary encUnary :=
        polyTime_pfStepWireBase.comp (by fun_prop : ComputableInPolyTime
          (fun n : ℕ => (n / 2, n / 2 - 1)) encUnary (encPair encUnary encUnary))
      fun_prop
    have heven : ComputableInPolyTime
        (fun n : ℕ =>
          (pfEvenGates ℤ (n / 2),
            [pfStepWireBase (n / 2) (n / 2 - 1) + (n / 2) * (3 * (2 * (n / 2))) + (n / 2 - 1)]))
        encUnary (Circuit.encCode encArithOpInt) :=
      hg.pair (polyTime_singleton_nat hout)
    have hodd : ComputableInPolyTime
        (fun n : ℕ => ([(.const (0 : ℤ), [])], [n * n]))
        encUnary (Circuit.encCode encArithOpInt) :=
      (ComputableInPolyTime.const (encOut := encList encIntGate) _).pair
        (polyTime_singleton_nat (by fun_prop))
    exact ComputableInPolyTime.ite (by fun_prop)
      (ComputableInPolyTime.const (encOut := Circuit.encCode encArithOpInt) _)
      (ComputableInPolyTime.ite (by fun_prop) heven hodd)
  have hpair : ComputableInPolyTime (fun n : ℕ => (n * n, pfaffianCode ℤ n))
      encUnary (encPair encUnary (Circuit.encCode encArithOpInt)) :=
    (by fun_prop : ComputableInPolyTime (fun n : ℕ => n * n) encUnary encUnary).pair hcode
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hpair
  refine ⟨t, s, ht, hs, k, State, hfin, tm, fun n => ?_⟩
  simpa [Circuit.encCircuit_apply, code_pfaffianCircuit] using htm n

end Papers.arxiv_2509_12347
