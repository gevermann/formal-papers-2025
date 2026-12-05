module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Monotone.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import PaperLib.Combinatorics.Hypergraph.Grid
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Range Avoidance via Hypergraph Colorings

This module defines the multi-output Boolean and monotone circuit carriers, binary encodings,
range-avoidance specifications (`FP` and `FP^NP`), restricted circuit families (`NC^0_k`,
`Mon-NC^0_k`, `Maj_k`, `1-Inter_k`, `2-Inter_k`, `{And_k, Or_k}`), circuit hypergraphs,
`φ`-colorings, `Maj`-colorings, the equivalence between range avoidance and non-`φ`-colorings,
and all hypergraph structures appearing in the paper (wickets, `k`-cages, weak Fano planes,
`(k, ℓ)`-odd butterflies, `(k, ℓ)`-odd kites, `k`-crowns, `C*`, `χ`-cycles, loose `χ`-cycles,
and the `(9, 5)` appendix hypergraph).

## Main definitions

* `Papers.arxiv_2503_17114.MultiCircuit`, `encMultiCircuit`, `AvoidsRange`, `SolvesAvoidOn`,
  `SolvesAvoidInFPNPOn`: multi-output circuits and range-avoidance complexity specifications.
* `Papers.arxiv_2503_17114.IsNC0`, `IsMonNC0`, `IsMajK`, `SharesAtMostInputs`,
  `IsOneIntersectMaj`, `IsTwoIntersectMaj`, `IsAndOrK`: restricted circuit classes.
* `Papers.arxiv_2503_17114.IsPhiColoring`, `IsMajColoring`, `circuitHypergraph`:
  hypergraph-coloring formulation of range avoidance.
* `Papers.arxiv_2503_17114.wicketHypergraph`, `cageHypergraph`, `weakFanoHypergraph`,
  `IsOddButterfly`, `IsOddKite`, `IsKCrown`, `IsCrownStar`, `IsChiCycle`, `IsLooseChiCycle`,
  `appendixNineFiveHypergraph`: explicit and structural hypergraph patterns.

## Main results

* `Papers.arxiv_2503_17114.clm_equivalence`: equivalence between membership in `range(C)` and
  `φ`-colorability (`Claim 1`).
* `Papers.arxiv_2503_17114.not_isPhiColoring_subcircuit_avoidsRange`: lifting a forbidden
  coloring on a sub-hypergraph to a string outside `range(C)` (`Lemma 1`).
* `Papers.arxiv_2503_17114.maj_coloring_to_avoid`: specialization to `Maj_k` circuits
  (`Corollary 1`).
-/

public section

namespace Papers.arxiv_2503_17114

open Cslib Cslib.Circuits Cslib.Complexity Finset TauCeti TauCeti.UniformHypergraph
open Turing.MultiTapeTM

/-! ### 1. Multi-Output Circuits, Binary Encodings, and Range Avoidance -/

/-- A multi-output circuit over signature `σ` with arbitrary input count `n` and output count
`m`. -/
abbrev MultiCircuit (σ : Signature) : Type _ :=
  Σ n m : ℕ, Circuit σ n m

/-- A multi-output De Morgan Boolean circuit. -/
abbrev MultiBooleanCircuit : Type :=
  MultiCircuit Boolean.signature

/-- A multi-output monotone Boolean circuit. -/
abbrev MultiMonotoneCircuit : Type :=
  MultiCircuit Monotone.signature

/-- Binary encoding of a multi-output circuit `(n, m, c)` over signature `σ`: input count `n` in
unary, output count `m` in unary, followed by the serialized circuit code `Circuit.encCode`. -/
@[expose]
def encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    MultiCircuit σ ↪ List Bool :=
  encSigma encUnary fun n =>
    encSigma encUnary fun m =>
      (⟨Circuit.code, Circuit.code_injective⟩ : Circuit σ n m ↪ _).trans (Circuit.encCode encOp)

/-- Binary encoding of multi-output De Morgan Boolean circuits. -/
abbrev encMultiBooleanCircuit : MultiBooleanCircuit ↪ List Bool :=
  encMultiCircuit Boolean.encOp

/-- Binary encoding of multi-output monotone Boolean circuits. -/
abbrev encMultiMonotoneCircuit : MultiMonotoneCircuit ↪ List Bool :=
  encMultiCircuit Monotone.encOp

/-- Unfolding formula for `encMultiCircuit`. -/
theorem encMultiCircuit_apply {σ : Signature} (encOp : σ.Op ↪ List Bool) (c : MultiCircuit σ) :
    encMultiCircuit encOp c =
      encPair encUnary (encPair encUnary (Circuit.encCode encOp)) (c.1, (c.2.1, c.2.2.code)) :=
  rfl

/-- The encoding length of a multi-output circuit is at least its input count `n`. -/
theorem fst_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.1 ≤ (encMultiCircuit encOp c).length := by
  rw [encMultiCircuit_apply, length_encPair]
  enc_len

/-- The encoding length of a multi-output circuit is at least its output count `m`. -/
theorem snd_fst_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.2.1 ≤ (encMultiCircuit encOp c).length := by
  rw [encMultiCircuit_apply, length_encPair, length_encPair]
  enc_len

/-- The encoding length of a multi-output circuit is at least its gate count. -/
theorem size_le_length_encMultiCircuit {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (c : MultiCircuit σ) :
    c.2.2.size ≤ (encMultiCircuit encOp c).length := by
  have h1 : c.2.2.code.1.length ≤ (encList (Circuit.encGate encOp) c.2.2.code.1).length :=
    SizedListEncoding.length_le
      (encA := Circuit.encGate encOp) (encL := encList (Circuit.encGate encOp)) _
  rw [Circuit.length_code_fst] at h1
  rw [encMultiCircuit_apply, length_encPair, length_encPair, Circuit.encCode, length_encPair]
  dsimp only
  omega

/-- Reading an encoded multi-output circuit as `(n, (m, code))` is polynomial-time. -/
theorem computableInPolyTime_multiCircuit_view {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun c : MultiCircuit σ => (c.1, (c.2.1, c.2.2.code)))
      (encMultiCircuit encOp)
      (encPair encUnary (encPair encUnary (Circuit.encCode encOp))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- A Boolean vector `y : Fin m → Bool` avoids the range of circuit `c`. -/
@[expose]
def AvoidsRangeVec {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (y : Fin m → Bool) : Prop :=
  ∀ x : Fin n → Bool, c.eval I x ≠ y

/-- A bitstring `y : List Bool` avoids the range of circuit `c` when it has length `m` and is not
equal to `List.ofFn (c.eval I x)` for any input `x`. -/
@[expose]
def AvoidsRange {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (y : List Bool) : Prop :=
  y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (c.eval I x) ≠ y

/-- Equivalence between list-valued and vector-valued range avoidance. -/
theorem avoidsRange_ofFn_iff {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ Bool) (y : Fin m → Bool) :
    AvoidsRange c I (List.ofFn y) ↔ AvoidsRangeVec c I y := by
  constructor
  · rintro ⟨-, h⟩ x hx
    exact h x (congrArg List.ofFn hx)
  · intro h
    refine ⟨List.length_ofFn, fun x hx => h x ?_⟩
    exact List.ofFn_injective hx

/-- A deterministic polynomial-time algorithm solves `Avoid` on all circuits satisfying `P`. -/
@[expose]
def SolvesAvoidOn {σ : Signature} (P : MultiCircuit σ → Prop) (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) : Prop :=
  ∃ alg : MultiCircuit σ → List Bool,
    ComputableInPolyTime alg (encMultiCircuit encOp) encBits ∧
      ∀ c, P c → AvoidsRange c.2.2 I (alg c)

/-- An `FP^NP` oracle algorithm solves `Avoid` on all circuits satisfying `P`. -/
@[expose]
def SolvesAvoidInFPNPOn {σ : Signature} (P : MultiCircuit σ → Prop) (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) : Prop :=
  ∃ A : Set (List Bool), A ∈ Cslib.Complexity.NP encBits ∧
    ∃ alg : MultiCircuit σ → List Bool,
      Cslib.Complexity.ComputableInPolyTimeWithOracle A alg (encMultiCircuit encOp) encBits ∧
        ∀ c, P c → AvoidsRange c.2.2 I (alg c)

/-- The empty language lies in `NP`. -/
theorem empty_mem_NP : (∅ : Set (List Bool)) ∈ Cslib.Complexity.NP encBits := by
  refine ⟨0, fun _ => false, ComputableInPolyTime.const false, fun _ => ?_⟩
  simp

/-- Every deterministic polynomial-time range-avoidance solver is also an `FP^NP` solver. -/
theorem SolvesAvoidOn.toFPNP {σ : Signature} {P : MultiCircuit σ → Prop}
    {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    (h : SolvesAvoidOn P I encOp) :
    SolvesAvoidInFPNPOn P I encOp := by
  obtain ⟨alg, halg, hspec⟩ := h
  exact ⟨∅, empty_mem_NP, alg, halg.computableInPolyTimeWithOracle ∅, hspec⟩

/-! ### 2. Monotonicity and Restricted Circuit Classes -/

/-- Every program over the monotone basis evaluates monotonically in its inputs. -/
theorem program_eval_monotone {n g : ℕ} (p : Program Monotone.signature n g) :
    Monotone (p.eval Monotone.interpretation) := by
  intro x y hxy
  induction p with
  | empty => intro i; exact Fin.elim0 i
  | @gate g q line ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Program.eval_gate_last, Program.eval_gate_last]
      apply Monotone.interpretation_mono
      intro a
      simp only [Function.comp_apply]
      cases line.wires a with
      | input k => exact hxy k
      | gate j => exact ih j
    · rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc]
      exact ih j

/-- Every monotone circuit evaluates monotonically in its inputs. -/
theorem circuit_eval_monotone {n m : ℕ} (c : Circuit Monotone.signature n m) :
    Monotone (c.eval Monotone.interpretation) := by
  intro x y hxy j
  change c.program.trace Monotone.interpretation x (c.outputs j) ≤
    c.program.trace Monotone.interpretation y (c.outputs j)
  cases h : c.outputs j with
  | input k => exact hxy k
  | gate g => exact program_eval_monotone c.program hxy g

/-- A De Morgan Boolean circuit belongs to `NC^0_k` when every output wire syntactically depends on
at most `k` input variables. -/
@[expose]
def IsNC0 (k : ℕ) {n m : ℕ} (c : Circuit Boolean.signature n m) : Prop :=
  ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) ≤ k

/-- A monotone circuit belongs to `Mon-NC^0_k` when every output wire syntactically depends on at
most `k` input variables. -/
@[expose]
def IsMonNC0 (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) ≤ k

/-- Every output wire of `c` depends on exactly `k` input variables and computes the strict
majority (`≥ ⌊k/2⌋ + 1`) of those `k` inputs. -/
@[expose]
def IsMajK (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  ∀ j : Fin m,
    #(c.program.wireSupport (c.outputs j)) = k ∧
      ∀ x : Fin n → Bool,
        c.eval Monotone.interpretation x j =
          BitString.strictMajorityOn (c.program.wireSupport (c.outputs j)) x

/-- Any two distinct output wires of `c` share at most `r` supporting input variables. -/
@[expose]
def SharesAtMostInputs (r : ℕ) {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : Prop :=
  ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
    #(c.program.wireSupport (c.outputs j₁) ∩ c.program.wireSupport (c.outputs j₂)) ≤ r

/-- A `1-Inter_k` majority circuit: every output computes `Maj_k` on `k` inputs and any two
distinct outputs share at most one input. -/
@[expose]
def IsOneIntersectMaj (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  IsMajK k c ∧ SharesAtMostInputs 1 c

/-- A `2-Inter_k` majority circuit: every output computes `Maj_k` on `k` inputs and any two
distinct outputs share at most two inputs. -/
@[expose]
def IsTwoIntersectMaj (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  IsMajK k c ∧ SharesAtMostInputs 2 c

/-- Every output wire of `c` depends on `k` inputs and computes either `And_k` or `Or_k` of those
`k` inputs. -/
@[expose]
def IsAndOrK (k : ℕ) {n m : ℕ} (c : Circuit Monotone.signature n m) : Prop :=
  ∀ j : Fin m,
    #(c.program.wireSupport (c.outputs j)) = k ∧
      ((∀ x : Fin n → Bool,
          c.eval Monotone.interpretation x j =
            decide (∀ i ∈ c.program.wireSupport (c.outputs j), x i = true)) ∨
        (∀ x : Fin n → Bool,
          c.eval Monotone.interpretation x j =
            decide (∃ i ∈ c.program.wireSupport (c.outputs j), x i = true)))

/-! ### 3. Circuit Hypergraphs, `φ`-Colorings, and `Maj`-Colorings -/

/-- A `2`-coloring `Γ : E → Bool` (`false` = Red, `true` = Blue) is a `φ`-coloring when there
exists a vertex `2`-coloring `π : V → Bool` inducing `Γ` through `φ`. -/
@[expose]
def IsPhiColoring {V E : Type*} (φ : E → (V → Bool) → Bool) (Γ : E → Bool) : Prop :=
  ∃ π : V → Bool, ∀ e, φ e π = Γ e

/-- A `2`-coloring `Γ` of the hyperedges of a `k`-uniform hypergraph `H` is a `Maj`-coloring when
some vertex `2`-coloring `π : V → Bool` induces `Γ(e) = true` iff strictly more than `k / 2`
vertices of `e` (equivalently at least `⌊k/2⌋ + 1`) are colored `true` (`Blue`). -/
@[expose]
def IsMajColoring {k : ℕ} {V : Type*} (H : UniformHypergraph k V)
    (Γ : Finset V → Bool) : Prop :=
  ∃ π : V → Bool, ∀ e ∈ H.edges, BitString.strictMajorityOn e π = Γ e

/-- The `k`-uniform hypergraph `H_C` associated with a multi-output circuit `c` whose output
supports all have size `k`. -/
def circuitHypergraph {σ : Signature} {n m k : ℕ} (c : Circuit σ n m)
    (hk : ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) = k) :
    UniformHypergraph k (Fin n) where
  edges := Finset.univ.image fun j : Fin m => c.program.wireSupport (c.outputs j)
  edge_card e he := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
    exact hk j

/-- Membership characterization for hyperedges of `circuitHypergraph`. -/
theorem mem_edges_circuitHypergraph_iff {σ : Signature} {n m k : ℕ} (c : Circuit σ n m)
    (hk : ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) = k) (e : Finset (Fin n)) :
    e ∈ (circuitHypergraph c hk).edges ↔
      ∃ j : Fin m, c.program.wireSupport (c.outputs j) = e := by
  simp [circuitHypergraph]

/-- When `k ≥ 2` and distinct outputs share at most one input, the output-support map is
injective, so `circuitHypergraph` is linear with exactly `m` edges. -/
theorem circuitHypergraph_isLinear_and_card {σ : Signature} {n m k : ℕ} (c : Circuit σ n m)
    (hk : ∀ j : Fin m, #(c.program.wireSupport (c.outputs j)) = k)
    (hk2 : 2 ≤ k) (hlin : SharesAtMostInputs 1 c) :
    (circuitHypergraph c hk).IsLinear ∧ #(circuitHypergraph c hk).edges = m := by
  have hinj : Function.Injective (fun j : Fin m => c.program.wireSupport (c.outputs j)) := by
    intro j₁ j₂ heq
    dsimp only at heq
    by_contra hne
    have hle := hlin j₁ j₂ hne
    rw [heq, Finset.inter_self, hk j₂] at hle
    omega
  constructor
  · rw [isLinear_iff_card_inter_le_one]
    intro e₁ he₁ e₂ he₂ hne
    obtain ⟨j₁, rfl⟩ := (mem_edges_circuitHypergraph_iff c hk e₁).mp he₁
    obtain ⟨j₂, rfl⟩ := (mem_edges_circuitHypergraph_iff c hk e₂).mp he₂
    exact hlin j₁ j₂ (fun h => hne (congrArg (fun j => c.program.wireSupport (c.outputs j)) h))
  · rw [circuitHypergraph, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]

/-- **Claim 1 (`clm-equivalence`)**: A bitstring `y` lies in `range(c)` if and only if it is a
valid `φ`-coloring for the circuit's output functions. -/
theorem clm_equivalence {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ Bool) (y : Fin m → Bool) :
    y ∈ Set.range (c.eval I) ↔ IsPhiColoring (fun j x => c.eval I x j) y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, fun _ => rfl⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, funext hx⟩

/-- **Lemma 1 (`introlemma-coloring-to-avoid`, semantic core)**: If a subset `S` of output
indices admits a coloring `Γ` that is not a `φ`-coloring for the sub-circuit on `S`, then any
full output vector `y` agreeing with `Γ` on `S` avoids the range of `c`. -/
theorem not_isPhiColoring_subcircuit_avoidsRange {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (I : Interpretation σ Bool) (S : Finset (Fin m)) (Γ : S → Bool)
    (hnot : ¬ IsPhiColoring (fun (j : S) x => c.eval I x j.1) Γ)
    (y : Fin m → Bool) (hy : ∀ j : S, y j.1 = Γ j) :
    AvoidsRangeVec c I y := by
  intro x hx
  apply hnot
  refine ⟨x, fun j => ?_⟩
  rw [← hy j, ← hx]

/-- **Corollary 1 (`lem-coloring-to-avoid`, semantic core)**: If a hypergraph `H` embeds into
`circuitHypergraph c` of a `Maj_k` circuit `c` and `Γ` is an edge coloring of `H` that is not a
`Maj`-coloring, then any output vector `y` agreeing with `Γ` on the embedded edges of `H` avoids
the range of `c`. -/
theorem maj_coloring_to_avoid {n m k : ℕ} {U : Type*}
    (c : Circuit Monotone.signature n m) (hmaj : IsMajK k c)
    (H : UniformHypergraph k U) {f : U → Fin n}
    (hf : H.IsEmbed (circuitHypergraph c (fun j => (hmaj j).1)) f)
    (Γ : Finset U → Bool) (hnot : ¬ IsMajColoring H Γ)
    (y : Fin m → Bool)
    (hy : ∀ j : Fin m, ∀ e ∈ H.edges, e.image f = c.program.wireSupport (c.outputs j) →
      y j = Γ e) :
    AvoidsRangeVec c Monotone.interpretation y := by
  intro x hx
  apply hnot
  refine ⟨x ∘ f, fun e he => ?_⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have hmem : e.image f ∈ (circuitHypergraph c (fun j => (hmaj j).1)).edges :=
    (isHom_iff.mp hhom) e he
  obtain ⟨j, hj⟩ := (mem_edges_circuitHypergraph_iff c _ _).mp hmem
  have heval : c.eval Monotone.interpretation x j = y j := congrFun hx j
  rw [hy j e he hj.symm, (hmaj j).2 x, hj] at heval
  have hcard_eq : (e.image f).card = e.card := Finset.card_image_of_injective e hinj
  have hfilt : ((e.image f).filter fun v => x v).card = (e.filter fun u => (x ∘ f) u).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ hinj
  simpa only [BitString.strictMajorityOn, hcard_eq, hfilt] using heval

/-- An embedding preserves the existence of a non-`Maj`-coloring: if `H` embeds into `G` and `H`
has an edge coloring that is not a `Maj`-coloring, then so does `G`. -/
theorem exists_not_isMajColoring_of_embeds {k : ℕ} {U V : Type*} [DecidableEq V]
    {H : UniformHypergraph k U} {G : UniformHypergraph k V} (hemb : H.Embeds G)
    (hnot : ∃ Γ : Finset U → Bool, ¬ IsMajColoring H Γ) :
    ∃ Γ' : Finset V → Bool, ¬ IsMajColoring G Γ' := by
  classical
  obtain ⟨f, hf⟩ := embeds_iff.mp hemb
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  obtain ⟨Γ, hΓ⟩ := hnot
  let Γ' : Finset V → Bool := fun e' =>
    if h : ∃ e ∈ H.edges, e.image f = e' then Γ h.choose else false
  refine ⟨Γ', fun ⟨π, hπ⟩ => hΓ ⟨π ∘ f, fun e he => ?_⟩⟩
  have hmem : e.image f ∈ G.edges := (isHom_iff.mp hhom) e he
  have hspec := hπ (e.image f) hmem
  have hex : ∃ e₀ ∈ H.edges, e₀.image f = e.image f := ⟨e, he, rfl⟩
  have hcho : hex.choose = e := Finset.image_injective hinj hex.choose_spec.2
  have hval : Γ' (e.image f) = Γ e := by
    simp only [Γ', dite_eq_left hex, hcho]
  rw [hval] at hspec
  have hcard : (e.image f).card = e.card := Finset.card_image_of_injective e hinj
  have hfilt : ((e.image f).filter fun v => π v).card = (e.filter fun u => (π ∘ f) u).card := by
    rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ hinj
  simpa only [BitString.strictMajorityOn, hcard, hfilt] using hspec

/-! ### 4. Canonical Hypergraph Patterns from the Paper -/

/-- The **wicket** hypergraph: the `3 × 3` grid `gridHypergraph 3` with one column edge removed
(`colEdge 3 2`), leaving `3` row edges and `2` column edges on `9` vertices. -/
def wicketHypergraph : UniformHypergraph 3 (Fin 3 × Fin 3) where
  edges := (gridHypergraph 3).edges.erase (colEdge 3 2)
  edge_card e he := (gridHypergraph 3).edge_card e (Finset.mem_of_mem_erase he)

/-- Membership in `wicketHypergraph.edges`. -/
theorem mem_edges_wicketHypergraph_iff (e : Finset (Fin 3 × Fin 3)) :
    e ∈ wicketHypergraph.edges ↔
      (∃ i : Fin 3, e = rowEdge 3 i) ∨ e = colEdge 3 0 ∨ e = colEdge 3 1 := by
  simp only [wicketHypergraph, Finset.mem_erase, mem_edges_gridHypergraph_iff]
  constructor
  · rintro ⟨hne, ⟨i, rfl⟩ | ⟨j, rfl⟩⟩
    · exact Or.inl ⟨i, rfl⟩
    · fin_cases j
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hne rfl).elim
  · rintro (⟨i, rfl⟩ | rfl | rfl)
    · exact ⟨rowEdge_ne_colEdge_of_two_le (by omega) i 2, Or.inl ⟨i, rfl⟩⟩
    · exact ⟨fun h => by have := colEdge_injective 3 h; simp at this, Or.inr ⟨0, rfl⟩⟩
    · exact ⟨fun h => by have := colEdge_injective 3 h; simp at this, Or.inr ⟨1, rfl⟩⟩

/-- The wicket hypergraph is linear. -/
theorem isLinear_wicketHypergraph : wicketHypergraph.IsLinear :=
  (isLinear_gridHypergraph 3).of_edges_subset (Finset.erase_subset _ _)

/-- The wicket hypergraph has exactly `5` edges. -/
theorem card_edges_wicketHypergraph : #wicketHypergraph.edges = 5 := by
  have hmem : colEdge 3 2 ∈ (gridHypergraph 3).edges :=
    (mem_edges_gridHypergraph_iff).mpr (Or.inr ⟨2, rfl⟩)
  rw [wicketHypergraph, Finset.card_erase_of_mem hmem, card_edges_gridHypergraph (by omega)]

/-- The vertex type of a `k`-cage: an apex `none` together with a `(k - 1) × k` grid
`some (r, c)`. -/
abbrev CageVertex (k : ℕ) : Type :=
  Option (Fin (k - 1) × Fin k)

/-- The `c`-th radial edge of a `k`-cage: `{none} ∪ {some (r, c) | r : Fin (k - 1)}`. -/
def cageRadialEdge (k : ℕ) (c : Fin k) : Finset (CageVertex k) :=
  insert none (Finset.univ.image fun r : Fin (k - 1) => some (r, c))

/-- The `r`-th horizontal edge of a `k`-cage: `{some (r, c) | c : Fin k}`. -/
def cageRowEdge (k : ℕ) (r : Fin (k - 1)) : Finset (CageVertex k) :=
  Finset.univ.image fun c : Fin k => some (r, c)

/-- Every radial edge of a `k`-cage has cardinality `k` when `1 ≤ k`. -/
theorem card_cageRadialEdge {k : ℕ} (hk : 1 ≤ k) (c : Fin k) :
    #(cageRadialEdge k c) = k := by
  have hnot : (none : CageVertex k) ∉ Finset.univ.image (fun r : Fin (k - 1) => some (r, c)) := by
    simp
  rw [cageRadialEdge, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Every horizontal edge of a `k`-cage has cardinality `k`. -/
theorem card_cageRowEdge (k : ℕ) (r : Fin (k - 1)) :
    #(cageRowEdge k r) = k := by
  rw [cageRowEdge, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- Membership characterization for radial edges of a `k`-cage. -/
theorem mem_cageRadialEdge_iff {k : ℕ} {c : Fin k} {v : CageVertex k} :
    v ∈ cageRadialEdge k c ↔ v = none ∨ ∃ r : Fin (k - 1), v = some (r, c) := by
  simp [cageRadialEdge, eq_comm]

/-- Membership characterization for horizontal edges of a `k`-cage. -/
theorem mem_cageRowEdge_iff {k : ℕ} {r : Fin (k - 1)} {v : CageVertex k} :
    v ∈ cageRowEdge k r ↔ ∃ c : Fin k, v = some (r, c) := by
  simp [cageRowEdge, eq_comm]

/-- The **`k`-cage** (`1 ≤ k`): a `k`-uniform linear hypergraph on `k * (k - 1) + 1` vertices
consisting of `k` radial edges sharing an apex `none` and `k - 1` pairwise disjoint horizontal
edges in `V \ {none}`. -/
def cageHypergraph (k : ℕ) (hk : 1 ≤ k) : UniformHypergraph k (CageVertex k) where
  edges := Finset.univ.image (cageRadialEdge k) ∪ Finset.univ.image (cageRowEdge k)
  edge_card e he := by
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
      exact card_cageRadialEdge hk c
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
      exact card_cageRowEdge k r

/-- Membership characterization for edges of `cageHypergraph`. -/
theorem mem_edges_cageHypergraph_iff {k : ℕ} (hk : 1 ≤ k) (e : Finset (CageVertex k)) :
    e ∈ (cageHypergraph k hk).edges ↔
      (∃ c : Fin k, e = cageRadialEdge k c) ∨ (∃ r : Fin (k - 1), e = cageRowEdge k r) := by
  simp [cageHypergraph, eq_comm]

/-- The **weak Fano plane**: the Fano plane on `Fin 7` with one line removed, matching the `6`
lines `{{0,1,2}, {2,3,4}, {0,4,5}, {2,5,6}, {1,4,6}, {1,3,5}}` (0-indexed from `[7]`). -/
def weakFanoHypergraph : UniformHypergraph 3 (Fin 7) where
  edges := {({0, 1, 2} : Finset (Fin 7)), {2, 3, 4}, {0, 4, 5}, {2, 5, 6}, {1, 4, 6}, {1, 3, 5}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit edge list of `weakFanoHypergraph`. -/
theorem edges_weakFanoHypergraph :
    weakFanoHypergraph.edges =
      {({0, 1, 2} : Finset (Fin 7)), {2, 3, 4}, {0, 4, 5}, {2, 5, 6}, {1, 4, 6}, {1, 3, 5}} := by
  rfl

/-- The weak Fano plane is linear. -/
theorem isLinear_weakFanoHypergraph : weakFanoHypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  simp only [weakFanoHypergraph, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- The weak Fano plane has `6` edges. -/
theorem card_edges_weakFanoHypergraph : #weakFanoHypergraph.edges = 6 := by
  decide

/-- A **`(k, ℓ)`-odd butterfly** inside a `3`-uniform hypergraph `H`: two odd-length loose cycles
sharing a common vertex `u₀`, with edges `e 0, …, e (k - 1)` and `f 0, …, f (ℓ - 1)` all distinct
and `u_i, u_{i+1} ∈ e_i`, `v_j, v_{j+1} ∈ f_j` (with `v 0 = u 0`). -/
structure OddButterfly {V : Type*} (H : UniformHypergraph 3 V) (k ℓ : ℕ) where
  /-- Length `k` of the first cycle is odd and at least `3`. -/
  hk_odd : Odd k
  /-- Length `ℓ` of the second cycle is odd and at least `3`. -/
  hℓ_odd : Odd ℓ
  /-- First cycle has at least one edge. -/
  hk_pos : 0 < k
  /-- Second cycle has at least one edge. -/
  hℓ_pos : 0 < ℓ
  /-- Spine vertices of the first cycle. -/
  u : Fin k → V
  /-- Spine vertices of the second cycle. -/
  v : Fin ℓ → V
  /-- Shared vertex between the two cycles. -/
  hshared : v ⟨0, hℓ_pos⟩ = u ⟨0, hk_pos⟩
  /-- Edges of the first cycle. -/
  e : Fin k → Finset V
  /-- Edges of the second cycle. -/
  f : Fin ℓ → Finset V
  /-- First-cycle edges lie in `H`. -/
  he_mem : ∀ i : Fin k, e i ∈ H.edges
  /-- Second-cycle edges lie in `H`. -/
  hf_mem : ∀ j : Fin ℓ, f j ∈ H.edges
  /-- Distinctness of first-cycle edges. -/
  he_inj : Function.Injective e
  /-- Distinctness of second-cycle edges. -/
  hf_inj : Function.Injective f
  /-- The two cycles are edge-disjoint. -/
  hef_disj : ∀ i : Fin k, ∀ j : Fin ℓ, e i ≠ f j
  /-- Incidence along the first cycle (indices mod `k`). -/
  he_inc : ∀ i : Fin k,
    u i ∈ e i ∧ u ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∈ e i ∧
      u i ≠ u ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  /-- Incidence along the second cycle (indices mod `ℓ`). -/
  hf_inc : ∀ j : Fin ℓ,
    v j ∈ f j ∧ v ⟨(j.val + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩ ∈ f j ∧
      v j ≠ v ⟨(j.val + 1) % ℓ, Nat.mod_lt _ hℓ_pos⟩

/-- A **`(k, ℓ)`-odd kite** inside a `3`-uniform hypergraph `H`: two odd cycles sharing their
closing edge `e_last = {u₀, u_start, u_end}` together with a chord edge
`e' = {u₀, u_i, v_j}` where `i` and `j` have the same parity (`1 ≤ i < k - 1`, `1 ≤ j < ℓ - 1`,
0-indexed from `u_1 … u_k`). -/
structure OddKite {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (k ℓ : ℕ) where
  /-- `k` is odd and at least `3`. -/
  hk_odd : Odd k
  /-- `ℓ` is odd and at least `3`. -/
  hℓ_odd : Odd ℓ
  /-- `k ≥ 3`. -/
  hk_ge : 3 ≤ k
  /-- `ℓ ≥ 3`. -/
  hℓ_ge : 3 ≤ ℓ
  /-- Middle vertex of the shared edge. -/
  u0 : V
  /-- Spine vertices `u_1, …, u_k` (0-indexed as `Fin k`). -/
  u : Fin k → V
  /-- Spine vertices `v_1, …, v_ℓ` (0-indexed as `Fin ℓ`). -/
  v : Fin ℓ → V
  /-- Shared start vertex `v 0 = u 0`. -/
  hv0 : v ⟨0, by omega⟩ = u ⟨0, by omega⟩
  /-- Shared end vertex `v (ℓ - 1) = u (k - 1)`. -/
  hvlast : v ⟨ℓ - 1, by omega⟩ = u ⟨k - 1, by omega⟩
  /-- First-cycle edges `e_1, …, e_{k-1}` (0-indexed as `Fin (k - 1)`). -/
  e : Fin (k - 1) → Finset V
  /-- Second-cycle edges `f_1, …, f_{ℓ-1}` (0-indexed as `Fin (ℓ - 1)`). -/
  f : Fin (ℓ - 1) → Finset V
  /-- Shared closing edge `{u₀, u_1, u_k}`. -/
  eShared : Finset V
  /-- Chord edge `{u₀, u_i, v_j}`. -/
  eChord : Finset V
  /-- Chord index `i` (0-indexed, corresponding to `u_{i+1}` with `1 ≤ i ≤ k - 2`). -/
  iChord : Fin k
  /-- Chord index `j` (0-indexed, corresponding to `v_{j+1}` with `1 ≤ j ≤ ℓ - 2`). -/
  jChord : Fin ℓ
  /-- Same parity condition `i ≡ j (mod 2)`. -/
  hparity : iChord.val % 2 = jChord.val % 2
  /-- Shared edge has exact vertices `{u0, u 0, u (k - 1)}`. -/
  heShared_eq : eShared = {u0, u ⟨0, by omega⟩, u ⟨k - 1, by omega⟩}
  /-- Shared endpoints are distinct. -/
  hu_ends_ne : u ⟨0, by omega⟩ ≠ u ⟨k - 1, by omega⟩
  /-- Chord edge has exact vertices `{u0, u iChord, v jChord}`. -/
  heChord_eq : eChord = {u0, u iChord, v jChord}
  /-- Chord vertices `u iChord` and `v jChord` are distinct. -/
  hchord_uv_ne : u iChord ≠ v jChord
  /-- All edges lie in `H`. -/
  he_mem : ∀ r, e r ∈ H.edges
  hf_mem : ∀ s, f s ∈ H.edges
  heShared_mem : eShared ∈ H.edges
  heChord_mem : eChord ∈ H.edges
  /-- All `k - 1 + (ℓ - 1) + 2` edges are pairwise distinct. -/
  he_inj : Function.Injective e
  hf_inj : Function.Injective f
  hef_disj : ∀ r s, e r ≠ f s
  he_ne_shared : ∀ r, e r ≠ eShared
  hf_ne_shared : ∀ s, f s ≠ eShared
  he_ne_chord : ∀ r, e r ≠ eChord
  hf_ne_chord : ∀ s, f s ≠ eChord
  hshared_ne_chord : eShared ≠ eChord
  /-- Incidence along the first chain `u 0 - e 0 - u 1 - … - u (k - 1)`. -/
  he_inc : ∀ r : Fin (k - 1),
    u ⟨r.val, by omega⟩ ∈ e r ∧ u ⟨r.val + 1, by omega⟩ ∈ e r ∧
      u ⟨r.val, by omega⟩ ≠ u ⟨r.val + 1, by omega⟩
  /-- Incidence along the second chain `v 0 - f 0 - v 1 - … - v (ℓ - 1)`. -/
  hf_inc : ∀ s : Fin (ℓ - 1),
    v ⟨s.val, by omega⟩ ∈ f s ∧ v ⟨s.val + 1, by omega⟩ ∈ f s ∧
      v ⟨s.val, by omega⟩ ≠ v ⟨s.val + 1, by omega⟩

/-- A **`k`-crown** in a `k`-uniform hypergraph `H`: an edge `e₀ ∈ H.edges` and `k` pairwise
disjoint edges `e 0, …, e (k - 1) ∈ H.edges`, each intersecting `e₀` in a distinct vertex (and
distinct from `e₀`). -/
structure KCrown {k : ℕ} {V : Type*} (H : UniformHypergraph k V) where
  /-- The base hyperedge `e₀`. -/
  e0 : Finset V
  /-- The `k` pairwise disjoint petal hyperedges. -/
  petals : Fin k → Finset V
  /-- The distinct attachment vertices on `e₀`. -/
  attach : Fin k → V
  he0_mem : e0 ∈ H.edges
  hpetals_mem : ∀ i : Fin k, petals i ∈ H.edges
  hpetals_ne_e0 : ∀ i : Fin k, petals i ≠ e0
  hpetals_disj : Pairwise fun i j : Fin k => Disjoint (petals i) (petals j)
  hattach_inj : Function.Injective attach
  hattach_mem_e0 : ∀ i : Fin k, attach i ∈ e0
  hattach_mem_petal : ∀ i : Fin k, attach i ∈ petals i

/-- The crown variant **`C*`** in a `k`-uniform hypergraph `H` (`k ≥ 3`): an edge `e₀`, `k`
petals `e 0, …, e (k - 1)` each meeting `e₀` in a distinct vertex `attach i`, where petals
`0, …, k - 3` share a single common vertex `hub ∉ e₀` and are otherwise pairwise disjoint, and the
remaining petals `k - 2, k - 1` are disjoint from all other petals. -/
structure CrownStar {k : ℕ} {V : Type*} (H : UniformHypergraph k V) where
  /-- Requires `k ≥ 3` so `k - 2 ≥ 1` petals meet at the hub. -/
  hk : 3 ≤ k
  /-- The base hyperedge `e₀`. -/
  e0 : Finset V
  /-- The `k` petals. -/
  petals : Fin k → Finset V
  /-- The distinct attachment vertices on `e₀`. -/
  attach : Fin k → V
  /-- The shared hub vertex outside `e₀`. -/
  hub : V
  hhub_notMem_e0 : hub ∉ e0
  he0_mem : e0 ∈ H.edges
  hpetals_mem : ∀ i : Fin k, petals i ∈ H.edges
  hpetals_ne_e0 : ∀ i : Fin k, petals i ≠ e0
  hpetals_inj : Function.Injective petals
  hattach_inj : Function.Injective attach
  hattach_mem_e0 : ∀ i : Fin k, attach i ∈ e0
  hattach_mem_petal : ∀ i : Fin k, attach i ∈ petals i
  hhub_mem : ∀ i : Fin k, i.val < k - 2 → hub ∈ petals i
  hinter_sub : ∀ i j : Fin k, i ≠ j → ∀ x, x ∈ petals i → x ∈ petals j →
    i.val < k - 2 ∧ j.val < k - 2 ∧ x = hub

/-- A **`χ`-cycle** in a `3`-uniform hypergraph `H`: an even-length Berge cycle of `2 * ℓ`
distinct hyperedges `e 0, …, e (2 * ℓ - 1)` with distinct spine vertices `v 0, …, v (2 * ℓ - 1)`
such that two non-adjacent edges `e i, e j` of opposite parity (`i % 2 ≠ j % 2`) share a vertex
`w` outside their cycle-spine intersections. -/
structure ChiCycle {V : Type*} (H : UniformHypergraph 3 V) (ℓ : ℕ) where
  /-- Half-length `ℓ ≥ 2`. -/
  hℓ : 2 ≤ ℓ
  /-- The `2 * ℓ` distinct spine vertices. -/
  v : Fin (2 * ℓ) → V
  /-- The `2 * ℓ` distinct hyperedges. -/
  e : Fin (2 * ℓ) → Finset V
  hv_inj : Function.Injective v
  he_inj : Function.Injective e
  he_mem : ∀ r, e r ∈ H.edges
  he_inc : ∀ r : Fin (2 * ℓ),
    v r ∈ e r ∧ v ⟨(r.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩ ∈ e r
  /-- Index of the even-parity edge of the `χ`-pair. -/
  iEven : Fin (2 * ℓ)
  /-- Index of the odd-parity edge of the `χ`-pair. -/
  jOdd : Fin (2 * ℓ)
  hi_even : iEven.val % 2 = 0
  hj_odd : jOdd.val % 2 = 1
  /-- Shared vertex of the `χ`-pair `(e iEven, e jOdd)`. -/
  w : V
  hw_mem_even : w ∈ e iEven
  hw_mem_odd : w ∈ e jOdd
  /-- `w` is not one of the two cycle-spine vertices of `e iEven` or `e jOdd`. -/
  hw_ne_even_left : w ≠ v iEven
  hw_ne_even_right : w ≠ v ⟨(iEven.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩
  hw_ne_odd_left : w ≠ v jOdd
  hw_ne_odd_right : w ≠ v ⟨(jOdd.val + 1) % (2 * ℓ), Nat.mod_lt _ (by omega)⟩

/-- A **loose `χ`-cycle** in a `3`-uniform hypergraph `H` (as constructed in the proof of Theorem
`thm-loose-chi-bound` via the block graph `G(H)`): two distinct hyperedges `f, f'` intersecting at
a vertex `w`, with `f = {w, a₁, a₂}` and `f' = {w, b₁, b₂}`, connected by two even-length Berge
walks (allowing repeated edges and vertices, never using `f` or `f'`) from `a₁` to `b₁` and from
`a₂` to `b₂`. -/
structure LooseChiCycle {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) where
  /-- First edge of the `χ`-structure. -/
  f : Finset V
  /-- Second edge of the `χ`-structure. -/
  f' : Finset V
  hf_mem : f ∈ H.edges
  hf'_mem : f' ∈ H.edges
  hf_ne : f ≠ f'
  /-- The shared vertex `w ∈ f ∩ f'`. -/
  w : V
  /-- First non-shared vertex of `f`. -/
  a₁ : V
  /-- Second non-shared vertex of `f`. -/
  a₂ : V
  /-- First non-shared vertex of `f'`. -/
  b₁ : V
  /-- Second non-shared vertex of `f'`. -/
  b₂ : V
  hf_eq : f = {w, a₁, a₂}
  hf'_eq : f' = {w, b₁, b₂}
  ha_ne : a₁ ≠ a₂
  hb_ne : b₁ ≠ b₂
  hwa₁ : w ≠ a₁
  hwa₂ : w ≠ a₂
  hwb₁ : w ≠ b₁
  hwb₂ : w ≠ b₂
  /-- Half-length of the first even Berge walk (`2 * ℓ₁` edges, `ℓ₁ ≥ 1`). -/
  ℓ₁ : ℕ
  hℓ₁ : 1 ≤ ℓ₁
  /-- Vertices of the first even Berge walk from `a₁` to `b₁`. -/
  u : Fin (2 * ℓ₁ + 1) → V
  /-- Edges of the first even Berge walk (not using `f` or `f'`). -/
  p : Fin (2 * ℓ₁) → Finset V
  hu_start : u ⟨0, by omega⟩ = a₁
  hu_end : u ⟨2 * ℓ₁, by omega⟩ = b₁
  hp_mem : ∀ r, p r ∈ H.edges
  hp_ne_f : ∀ r, p r ≠ f
  hp_ne_f' : ∀ r, p r ≠ f'
  hp_inc : ∀ r : Fin (2 * ℓ₁),
    u ⟨r.val, by omega⟩ ∈ p r ∧ u ⟨r.val + 1, by omega⟩ ∈ p r ∧
      u ⟨r.val, by omega⟩ ≠ u ⟨r.val + 1, by omega⟩
  /-- Half-length of the second even Berge walk (`2 * ℓ₂` edges, `ℓ₂ ≥ 1`). -/
  ℓ₂ : ℕ
  hℓ₂ : 1 ≤ ℓ₂
  /-- Vertices of the second even Berge walk from `a₂` to `b₂`. -/
  v : Fin (2 * ℓ₂ + 1) → V
  /-- Edges of the second even Berge walk (not using `f` or `f'`). -/
  q : Fin (2 * ℓ₂) → Finset V
  hv_start : v ⟨0, by omega⟩ = a₂
  hv_end : v ⟨2 * ℓ₂, by omega⟩ = b₂
  hq_mem : ∀ s, q s ∈ H.edges
  hq_ne_f : ∀ s, q s ≠ f
  hq_ne_f' : ∀ s, q s ≠ f'
  hq_inc : ∀ s : Fin (2 * ℓ₂),
    v ⟨s.val, by omega⟩ ∈ q s ∧ v ⟨s.val + 1, by omega⟩ ∈ q s ∧
      v ⟨s.val, by omega⟩ ≠ v ⟨s.val + 1, by omega⟩

/-- The explicit `(9, 5)` linear `3`-uniform hypergraph from Appendix `appsec:95-graphs`
(the diamond with central vertical chord and no horizontal chord):
vertices `0 = (0,0)`, `1 = (0,2)`, `2 = (-2,0)`, `3 = (2,0)`, `4 = (0,-2)`,
`5 = (1,1)`, `6 = (1,-1)`, `7 = (-1,1)`, `8 = (-1,-1)`. -/
def appendixNineFiveHypergraph : UniformHypergraph 3 (Fin 9) where
  edges := {({1, 7, 2} : Finset (Fin 9)), {1, 5, 3}, {4, 6, 3}, {2, 8, 4}, {4, 0, 1}}
  edge_card e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit edge list of `appendixNineFiveHypergraph`. -/
theorem edges_appendixNineFiveHypergraph :
    appendixNineFiveHypergraph.edges =
      {({1, 7, 2} : Finset (Fin 9)), {1, 5, 3}, {4, 6, 3}, {2, 8, 4}, {4, 0, 1}} := by
  rfl

/-- The `(9, 5)` appendix hypergraph is linear. -/
theorem isLinear_appendixNineFiveHypergraph : appendixNineFiveHypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  simp only [appendixNineFiveHypergraph, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- The `(9, 5)` appendix hypergraph has `5` edges. -/
theorem card_edges_appendixNineFiveHypergraph : #appendixNineFiveHypergraph.edges = 5 := by
  decide

end Papers.arxiv_2503_17114
