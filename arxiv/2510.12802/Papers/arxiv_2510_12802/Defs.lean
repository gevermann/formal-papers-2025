module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Towell, "The Beautiful Deception:
   How 256 Bits Pretend to be Infinity", arXiv:2510.12802, https://arxiv.org/abs/2510.12802.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.ToPRG
public import CslibFrontier.Crypto.Computational.SecondPreimageResistant
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Probability.BitString.CoinFlips
public import Mathlib.Probability.Independence.InfinitePi

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Data.List.OfFn

/-!
# Core Definitions and Constructions for `arXiv:2510.12802`

Core cryptographic definitions, random-oracle measure, stream constructions, and operational
algebra for Alexander Towell's *"The Beautiful Deception: How 256 Bits Pretend to be Infinity"*
(`arXiv:2510.12802`, compiled `main.tex`).

## Main definitions

* `IsPPT`, `IsOraclePPT`: probabilistic polynomial-time algorithms (`main.tex:72-74`), aliasing
  `Cslib.Probability.IsPPT` and `Cslib.Probability.IsOraclePPT`.
* `PreimageResistant`, `KeyedSecondPreimageResistant`, `CryptographicHashFunction`: keyed
  cryptographic hash functions with pre-image, second pre-image, and collision resistance
  (`main.tex:76-89`).
* `PseudorandomFunctionOver`, `PseudorandomFunction`: pseudorandom functions (`main.tex:91-93`),
  aliasing `Cslib.Crypto.PseudorandomFunctionOver` and `Cslib.Crypto.PseudorandomFunction`.
* `randomOracleMeasure`: the uniform infinite product measure on `List Bool → ℕ → Bool`
  (`main.tex:95-102`).
* `RandomRelativeTo`: computational relativity of randomness with respect to an adversary class
  (`main.tex:753-755`).
* `DigestStream`, `streamXor`, `streamSlice`, `streamTransform`, `streamTruncate`,
  `streamSample`, `streamFold`: infinite-to-infinite and infinite-to-finite digest algebra
  (`main.tex:506-550`).
* `lazyDigestStream`, `lazyDigestBlockPrefix`, `lazyDigestBytePrefix`, `hierarchicalLazyDigest`,
  `rekeyingLazyDigest`, `spongeLazyDigest`, `xorMultiHash`, `ultraSecureLazyDigest`: basic and
  extended deterministic digest constructions (`main.tex:175-297`, `403-491`).

## Main results

* `randomOracleMeasure_map_eval`, `randomOracleMeasure_iIndepFun`,
  `randomOracleMeasure_map_eval_prod`: marginal uniformity and statistical independence of the
  random oracle law (`main.tex:95-102`).
* `streamXor_comm`, `streamXor_assoc`, `streamXor_self`, `streamSlice_comp`,
  `streamTransform_comp`, `streamTruncate_take`: algebraic laws of lazy and concrete operations
  (`main.tex:506-550`).
* `hierarchical_index_reconstruct`, `rekeying_index_reconstruct`: exact bijections for the
  hierarchical and rekeying index decompositions (`main.tex:236-294`).
-/

public section

namespace Papers.arxiv_2510_12802

open Cslib Cslib.Crypto Cslib.Probability MeasureTheory ProbabilityTheory
open Turing.MultiTapeTM

/-! ### Section 2.1: Cryptographic Primitives (`main.tex:72-102`) -/

/-- Probabilistic polynomial-time algorithm (`main.tex:72-74`), represented by the canonical
uniform strict PPT notion `Cslib.Probability.IsPPT`. -/
@[nolint defsWithUnderscore]
abbrev IsPPT := @Cslib.Probability.IsPPT

/-- Oracle probabilistic polynomial-time algorithm (`main.tex:72-74`), represented by
`Cslib.Probability.IsOraclePPT`. -/
@[nolint defsWithUnderscore]
abbrev IsOraclePPT := @Cslib.Probability.IsOraclePPT

/-- Pseudorandom function family over `(inLen, outLen)` (`main.tex:91-93`), represented by
`Cslib.Crypto.PseudorandomFunctionOver`. -/
@[nolint defsWithUnderscore]
abbrev PseudorandomFunctionOver := @Cslib.Crypto.PseudorandomFunctionOver

/-- Length-preserving pseudorandom function family (`main.tex:91-93`), represented by
`Cslib.Crypto.PseudorandomFunction`. -/
@[nolint defsWithUnderscore]
abbrev PseudorandomFunction := @Cslib.Crypto.PseudorandomFunction

/-- An adversary for keyed uniform-target pre-image resistance receives the security parameter
`n`, a public key `k : List Bool`, and a target digest `y : List Bool`, and outputs a candidate
pre-image `x : List Bool`. -/
@[nolint defsWithUnderscore]
abbrev KeyedPreimageFinder := ℕ → List Bool × List Bool → ProbComp (List Bool)

/-- The keyed uniform-target pre-image experiment (`main.tex:79-80`): sample an `n`-bit key `k`
and a uniform target digest `y ∈ {0,1}^n`, run `adversary n (k, y)` to obtain `x`, and succeed
iff `H k x = y`. -/
@[nolint defsWithUnderscore]
noncomputable def preimageGame (H : List Bool → List Bool → List Bool)
    (adversary : KeyedPreimageFinder) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let y ← BitString.sampleList n
  let x ← adversary n (k, y)
  return (H k x == y)

/-- Keyed uniform-target pre-image resistance (`main.tex:79-80`): no uniform PPT adversary
inverts a uniformly chosen target digest `y ∈ {0,1}^n` with non-negligible probability. -/
@[nolint defsWithUnderscore]
def PreimageResistant (H : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (preimageGame H adversary n))
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
        (fun p => adversary p.1 p.2))

/-- Characterization of `PreimageResistant` in terms of negligible winning probability. -/
theorem preimageResistant_iff {H : List Bool → List Bool → List Bool} :
    PreimageResistant H ↔
      ∀ adversary : KeyedPreimageFinder,
        IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
          (fun p => adversary p.1 p.2) →
        Negligible fun n => Game.succProbability (ProbComp.eval (preimageGame H adversary n)) := by
  simp only [PreimageResistant, Game.Indistinguishable, Game.advantage_pure_false]

/-- An adversary for keyed second pre-image resistance receives `n`, a public key `k`, and a
challenge input `x₁`, and outputs a candidate second pre-image `x₂`. -/
@[nolint defsWithUnderscore]
abbrev KeyedSecondPreimageFinder := ℕ → List Bool × List Bool → ProbComp (List Bool)

/-- The keyed second pre-image experiment (`main.tex:82-83`): sample an `n`-bit key `k` and a
random challenge message `x₁ ∈ {0,1}^n`, run `adversary n (k, x₁)` to obtain `x₂`, and succeed
iff `x₂ ≠ x₁` and `H k x₁ = H k x₂`. -/
@[nolint defsWithUnderscore]
noncomputable def keyedSecondPreimageGame (H : List Bool → List Bool → List Bool)
    (adversary : KeyedSecondPreimageFinder) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let x₁ ← BitString.sampleList n
  let x₂ ← adversary n (k, x₁)
  return ((x₂ != x₁) && (H k x₁ == H k x₂))

/-- Exact `PMF` semantics of `keyedSecondPreimageGame` as a three-step `PMF.bind`. -/
theorem eval_keyedSecondPreimageGame (H : List Bool → List Bool → List Bool)
    (adversary : KeyedSecondPreimageFinder) (n : ℕ) :
    ProbComp.eval (keyedSecondPreimageGame H adversary n) =
      (ProbComp.eval (BitString.sampleList n)).bind fun k =>
        (ProbComp.eval (BitString.sampleList n)).bind fun x₁ =>
          (ProbComp.eval (adversary n (k, x₁))).bind fun x₂ =>
            PMF.pure ((x₂ != x₁) && (H k x₁ == H k x₂)) := by
  simp only [keyedSecondPreimageGame, ProbComp.eval_bind, ProbComp.eval_pure]

/-- Keyed second pre-image resistance (`main.tex:82-83`): no uniform PPT adversary finds a
distinct input with the same digest as a sampled message with non-negligible probability. -/
@[nolint defsWithUnderscore]
def KeyedSecondPreimageResistant (H : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (keyedSecondPreimageGame H adversary n))
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
        (fun p => adversary p.1 p.2))

/-- Characterization of `KeyedSecondPreimageResistant` via negligible winning probability. -/
theorem keyedSecondPreimageResistant_iff {H : List Bool → List Bool → List Bool} :
    KeyedSecondPreimageResistant H ↔
      ∀ adversary : KeyedSecondPreimageFinder,
        IsPPTOn (encPair encUnary (encPair encBits encBits)) encBits
          (fun p => adversary p.1 p.2) →
        Negligible fun n =>
          Game.succProbability (ProbComp.eval (keyedSecondPreimageGame H adversary n)) := by
  simp only [KeyedSecondPreimageResistant, Game.Indistinguishable, Game.advantage_pure_false]

/-- A cryptographic hash family `H : {0,1}^n × {0,1}^* → {0,1}^n` (`main.tex:76-89`) is
polynomial-time computable, outputs `n`-bit digests for `n`-bit keys, and satisfies pre-image
resistance, second pre-image resistance, and collision resistance
(`Cslib.Crypto.CollisionResistant`). Using a keyed family follows standard uniform PPT definitions
(`Cslib.Crypto.HashFamily`). -/
structure CryptographicHashFunction (H : List Bool → List Bool → List Bool) : Prop where
  /-- Deterministic polynomial-time evaluation of `H k x`. -/
  polyTime : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
    (encPair encBits encBits) encBits
  /-- Every digest under an `n`-bit key has length `n`. -/
  length_eq : ∀ k x, (H k x).length = k.length
  /-- Uniform-target pre-image resistance (`main.tex:79-80`). -/
  preimageResistant : PreimageResistant H
  /-- Keyed second pre-image resistance (`main.tex:82-83`). -/
  secondPreimageResistant : KeyedSecondPreimageResistant H
  /-- Keyed collision resistance (`main.tex:85-86`). -/
  collisionResistant : CollisionResistant H

/-- Every `CryptographicHashFunction` is a `Cslib.Crypto.HashFamily`. -/
theorem CryptographicHashFunction.toHashFamily {H : List Bool → List Bool → List Bool}
    (h : CryptographicHashFunction H) : HashFamily H :=
  ⟨h.polyTime, h.length_eq, h.collisionResistant⟩

/-! ### Random Oracle Measure (`main.tex:95-102`) -/

/-- The theoretical law of a random oracle `O : {0,1}^* → {0,1}^∞` (`main.tex:95-102`):
the infinite product probability measure assigning an independent fair-coin stream
`Cslib.BitString.coinFlips` to every finite bitstring input `x : List Bool`. -/
@[nolint defsWithUnderscore]
noncomputable def randomOracleMeasure : Measure (List Bool → ℕ → Bool) :=
  Measure.infinitePi fun _ : List Bool => Cslib.BitString.coinFlips

instance instIsProbabilityMeasureRandomOracleMeasure :
    IsProbabilityMeasure randomOracleMeasure := by
  unfold randomOracleMeasure
  infer_instance

/-- Random oracle property (1) (`main.tex:98`): for each input `x : List Bool`, the output
`O x` is distributed uniformly at random on `{0,1}^∞` (`Cslib.BitString.coinFlips`). -/
theorem randomOracleMeasure_map_eval (x : List Bool) :
    randomOracleMeasure.map (fun O : List Bool → ℕ → Bool => O x) =
      Cslib.BitString.coinFlips := by
  unfold randomOracleMeasure
  exact Measure.infinitePi_map_eval
    (μ := fun _ : List Bool => Cslib.BitString.coinFlips) (i := x)

/-- Random oracle property (2) (`main.tex:99`): every sample `O` is deterministic on inputs,
so equal queries `x₁ = x₂` return identical infinite bit sequences. -/
theorem randomOracle_consistent (O : List Bool → ℕ → Bool) {x₁ x₂ : List Bool}
    (h : x₁ = x₂) (i : ℕ) : O x₁ i = O x₂ i :=
  congrFun (congrArg O h) i

/-- Random oracle property (3) (`main.tex:100`): outputs at all inputs are mutually
statistically independent under `randomOracleMeasure`. -/
theorem randomOracleMeasure_iIndepFun :
    iIndepFun (fun (x : List Bool) (O : List Bool → ℕ → Bool) => O x) randomOracleMeasure := by
  unfold randomOracleMeasure
  exact iIndepFun_infinitePi (X := fun (_ : List Bool) (s : ℕ → Bool) => s)
    (fun _ => measurable_id)

/-- Pairwise independence of random oracle outputs on distinct inputs `x₁ ≠ x₂`
(`main.tex:100`): their joint law is the product `coinFlips × coinFlips`. -/
theorem randomOracleMeasure_map_eval_prod {x₁ x₂ : List Bool} (h : x₁ ≠ x₂) :
    randomOracleMeasure.map (fun O : List Bool → ℕ → Bool => (O x₁, O x₂)) =
      Cslib.BitString.coinFlips.prod Cslib.BitString.coinFlips := by
  unfold randomOracleMeasure
  exact Measure.infinitePi_map_eval_prod h

/-! ### Section 10.5.3: Computational Relativity of Randomness (`main.tex:753-755`) -/

/-- A sequence ensemble `S` of length schedule `L` is random relative to computational class `C`
(`main.tex:753-755`) iff no distinguisher in `C` distinguishes `S n` from a uniform `L n`-bit
string with non-negligible advantage. -/
@[nolint defsWithUnderscore]
def RandomRelativeTo (C : Distinguisher → Prop) (S : ℕ → PMF (List Bool)) (L : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun D n => distinguishingGame (S n) (D n))
    (fun D n => distinguishingGame (BitString.uniformList (L n)) (D n))
    C

/-- Monotonicity of computational relativity: randomness against a larger adversary class
implies randomness against every subclass (`main.tex:753-763`). -/
theorem RandomRelativeTo.mono {C₁ C₂ : Distinguisher → Prop} {S : ℕ → PMF (List Bool)}
    {L : ℕ → ℕ} (h : RandomRelativeTo C₂ S L) (hsub : ∀ D, C₁ D → C₂ D) :
    RandomRelativeTo C₁ S L :=
  Game.Indistinguishable.of_admissible h hsub

/-- Randomness relative to `C` yields negligible advantage for every distinguisher `D` in `C`. -/
theorem RandomRelativeTo.negligible {C : Distinguisher → Prop} {S : ℕ → PMF (List Bool)}
    {L : ℕ → ℕ} (h : RandomRelativeTo C S L) {D : Distinguisher} (hD : C D) :
    Negligible fun n =>
      Game.advantage
        (distinguishingGame (S n) (D n))
        (distinguishingGame (BitString.uniformList (L n)) (D n)) :=
  h D hD

/-- Randomness relative to the uniform PPT class `IsPPT encBool` coincides with
`Cslib.Crypto.ComputationallyIndistinguishable` against uniform bitstrings (`main.tex:753-760`). -/
theorem randomRelativeTo_ppt_iff {S : ℕ → PMF (List Bool)} {L : ℕ → ℕ} :
    RandomRelativeTo (IsPPT encBool) S L ↔
      ComputationallyIndistinguishable S (fun n => BitString.uniformList (L n)) :=
  Iff.rfl

/-! ### Section 8: Algebra of Lazy and Concrete Digest Operations (`main.tex:506-550`) -/

/-- An infinite lazy digest stream indexed by natural numbers (`main.tex:506-550`). -/
@[nolint defsWithUnderscore]
abbrev DigestStream (α : Type*) := ℕ → α

/-- Element-wise XOR of two `w`-bit digest streams (`main.tex:514-516`). -/
@[nolint defsWithUnderscore]
def streamXor {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) : DigestStream (BitVec w) :=
  fun i => s₁ i ^^^ s₂ i

/-- Lazy affine slice: take every `step`-th element starting at `start` (`main.tex:518-520`). -/
@[nolint defsWithUnderscore]
def streamSlice {α : Type*} (s : DigestStream α) (start step : ℕ) : DigestStream α :=
  fun i => s (start + i * step)

/-- Element-wise lazy map (`main.tex:522-524`). -/
@[nolint defsWithUnderscore]
def streamTransform {α β : Type*} (s : DigestStream α) (f : α → β) : DigestStream β :=
  fun i => f (s i)

/-- Concrete projection taking the first `n` elements (`main.tex:533-535`). -/
@[nolint defsWithUnderscore]
def streamTruncate {α : Type*} (s : DigestStream α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => s i

/-- Concrete sampling at a finite list of indices (`main.tex:537-539`). -/
@[nolint defsWithUnderscore]
def streamSample {α : Type*} (s : DigestStream α) (indices : List ℕ) : List α :=
  indices.map s

/-- Concrete left fold over the first `n` elements (`main.tex:541-546`). -/
@[nolint defsWithUnderscore]
def streamFold {α β : Type*} (s : DigestStream α) (f : β → α → β) (init : β) (n : ℕ) : β :=
  (streamTruncate s n).foldl f init

/-- Pointwise evaluation of `streamXor`. -/
theorem streamXor_apply {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) (i : ℕ) :
    streamXor s₁ s₂ i = s₁ i ^^^ s₂ i := by
  rfl

/-- Pointwise evaluation of `streamSlice`. -/
theorem streamSlice_apply {α : Type*} (s : DigestStream α) (start step i : ℕ) :
    streamSlice s start step i = s (start + i * step) := by
  rfl

/-- Pointwise evaluation of `streamTransform`. -/
theorem streamTransform_apply {α β : Type*} (s : DigestStream α) (f : α → β) (i : ℕ) :
    streamTransform s f i = f (s i) := by
  rfl

/-- Stream XOR is commutative. -/
theorem streamXor_comm {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) :
    streamXor s₁ s₂ = streamXor s₂ s₁ := by
  funext i
  exact BitVec.xor_comm (s₁ i) (s₂ i)

/-- Stream XOR is associative. -/
theorem streamXor_assoc {w : ℕ} (s₁ s₂ s₃ : DigestStream (BitVec w)) :
    streamXor (streamXor s₁ s₂) s₃ = streamXor s₁ (streamXor s₂ s₃) := by
  funext i
  exact BitVec.xor_assoc (s₁ i) (s₂ i) (s₃ i)

/-- XORing a stream with itself produces the all-zero stream. -/
@[simp] theorem streamXor_self {w : ℕ} (s : DigestStream (BitVec w)) :
    streamXor s s = fun _ => 0#w := by
  funext i
  exact BitVec.xor_self

/-- The all-zero stream is a right identity for `streamXor`. -/
@[simp] theorem streamXor_zero {w : ℕ} (s : DigestStream (BitVec w)) :
    streamXor s (fun _ => 0#w) = s := by
  funext i
  exact BitVec.xor_zero

/-- The all-zero stream is a left identity for `streamXor`. -/
@[simp] theorem zero_streamXor {w : ℕ} (s : DigestStream (BitVec w)) :
    streamXor (fun _ => 0#w) s = s := by
  funext i
  exact BitVec.zero_xor

/-- Identity slice law: starting at `0` with stride `1` leaves a stream unchanged. -/
@[simp] theorem streamSlice_zero_one {α : Type*} (s : DigestStream α) :
    streamSlice s 0 1 = s := by
  funext i
  simp [streamSlice]

/-- Composition law for lazy slices. -/
theorem streamSlice_comp {α : Type*} (s : DigestStream α) (a₁ d₁ a₂ d₂ : ℕ) :
    streamSlice (streamSlice s a₁ d₁) a₂ d₂ = streamSlice s (a₁ + a₂ * d₁) (d₂ * d₁) := by
  funext i
  simp only [streamSlice]
  congr 1
  ring

/-- Identity law for `streamTransform`. -/
@[simp] theorem streamTransform_id {α : Type*} (s : DigestStream α) :
    streamTransform s id = s := by
  rfl

/-- Composition law for `streamTransform`. -/
theorem streamTransform_comp {α β γ : Type*} (s : DigestStream α) (f : α → β) (g : β → γ) :
    streamTransform (streamTransform s f) g = streamTransform s (g ∘ f) := by
  rfl

/-- Lazy slicing distributes over `streamXor`. -/
theorem streamSlice_xor {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) (start step : ℕ) :
    streamSlice (streamXor s₁ s₂) start step =
      streamXor (streamSlice s₁ start step) (streamSlice s₂ start step) := by
  rfl

/-- Length of `streamTruncate s n` is `n`. -/
@[simp] theorem length_streamTruncate {α : Type*} (s : DigestStream α) (n : ℕ) :
    (streamTruncate s n).length = n := by
  simp [streamTruncate]

/-- `streamTruncate s n` equals `(List.range n).map s`. -/
theorem streamTruncate_eq_map_range {α : Type*} (s : DigestStream α) (n : ℕ) :
    streamTruncate s n = (List.range n).map s := by
  apply List.ext_getElem
  · simp [streamTruncate]
  · intro i hi₁ hi₂
    simp [streamTruncate]

/-- Prefix consistency of `streamTruncate`: truncating to `n` and taking `m ≤ n` equals
truncating directly to `m`. -/
theorem streamTruncate_take {α : Type*} (s : DigestStream α) {m n : ℕ} (h : m ≤ n) :
    (streamTruncate s n).take m = streamTruncate s m := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    simp [streamTruncate]

/-- `streamTruncate` commutes with `streamXor` via element-wise `List.zipWith`. -/
theorem streamTruncate_xor {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) (n : ℕ) :
    streamTruncate (streamXor s₁ s₂) n =
      List.zipWith (· ^^^ ·) (streamTruncate s₁ n) (streamTruncate s₂ n) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [streamTruncate, streamXor]

/-- `streamSample` commutes with `streamXor` via element-wise `List.zipWith`. -/
theorem streamSample_xor {w : ℕ} (s₁ s₂ : DigestStream (BitVec w)) (indices : List ℕ) :
    streamSample (streamXor s₁ s₂) indices =
      List.zipWith (· ^^^ ·) (streamSample s₁ indices) (streamSample s₂ indices) := by
  induction indices with
  | nil => rfl
  | cons a t ih =>
    simp only [streamSample, List.map_cons, List.zipWith_cons_cons, streamXor_apply]
    exact congrArg _ ih

/-- Zero-length `streamFold` returns the initial accumulator. -/
@[simp] theorem streamFold_zero {α β : Type*} (s : DigestStream α) (f : β → α → β) (init : β) :
    streamFold s f init 0 = init := by
  rfl

/-- Inductive step of `streamFold`. -/
theorem streamFold_succ {α β : Type*} (s : DigestStream α) (f : β → α → β) (init : β) (n : ℕ) :
    streamFold s f init (n + 1) = f (streamFold s f init n) (s n) := by
  simp only [streamFold, streamTruncate, List.ofFn_succ', List.concat_eq_append,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.val_castSucc, Fin.val_last]

/-! ### Sections 4, 5, and 7: `LazyDigest` and Extended Constructions (`main.tex:175-491`) -/

/-- The basic `LazyDigest` stream (`main.tex:176-189`): on index `i`, evaluate `h` on `seed`
and encoded index `encIdx i`, returning the first byte (`8` bits). -/
@[nolint defsWithUnderscore]
def lazyDigestStream (h : List Bool → List Bool → List Bool) (encIdx : ℕ → List Bool)
    (seed : List Bool) : DigestStream (List Bool) :=
  fun i => (h seed (encIdx i)).take 8

/-- Pointwise evaluation of `lazyDigestStream`. -/
theorem lazyDigestStream_apply (h : List Bool → List Bool → List Bool) (encIdx : ℕ → List Bool)
    (seed : List Bool) (i : ℕ) :
    lazyDigestStream h encIdx seed i = (h seed (encIdx i)).take 8 := by
  rfl

/-- Full-block `LazyDigest` prefix generator (`main.tex:188-211`): evaluates a keyed function
family `h` at `ℓ n` distinct `inLen n`-bit index encodings `x n 0, ..., x n (ℓ n - 1)` and
concatenates the blocks, matching `Cslib.Crypto.prgFromPRF`. -/
@[nolint defsWithUnderscore]
abbrev lazyDigestBlockPrefix (h : List Bool → List Bool → List Bool)
    (ℓ inLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    List Bool :=
  Cslib.Crypto.prgFromPRF h ℓ inLen x seed

/-- Splitting off the leading index `0` from `lazyDigestBlockPrefix` on `ℓ n + 1` blocks. -/
theorem lazyDigestBlockPrefix_succ (h : List Bool → List Bool → List Bool)
    (ℓ inLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n + 1) ↪ BitString (inLen n)) (seed : List Bool) :
    lazyDigestBlockPrefix h (fun n => ℓ n + 1) inLen x seed =
      h seed (List.ofFn (x seed.length 0)) ++
        ((List.ofFn fun i : Fin (ℓ seed.length) =>
          List.ofFn (x seed.length i.succ)).map (h seed)).flatten := by
  simp only [lazyDigestBlockPrefix, prgFromPRF, List.ofFn_succ, List.map_cons, List.flatten_cons]

/-- Slicing `lazyDigestBlockPrefix` into `ℓ seed.length` rows of width `outLen seed.length`
recovers the list of individual PRF digests `h seed (x seed.length i)`. -/
theorem listRows_lazyDigestBlockPrefix {h : List Bool → List Bool → List Bool}
    {ℓ inLen outLen : ℕ → ℕ}
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    BitString.listRows (ℓ seed.length) (outLen seed.length)
      (lazyDigestBlockPrefix h ℓ inLen x seed) =
      (List.ofFn fun i : Fin (ℓ seed.length) => List.ofFn (x seed.length i)).map (h seed) := by
  unfold lazyDigestBlockPrefix prgFromPRF
  set words := (List.ofFn fun i : Fin (ℓ seed.length) => List.ofFn (x seed.length i)).map (h seed)
  have hlen_words : words.length = ℓ seed.length := by simp [words]
  have hmem_len : ∀ w ∈ words, w.length = outLen seed.length := by
    intro w hw
    simp only [words, List.mem_map, List.mem_ofFn] at hw
    obtain ⟨q, ⟨i, rfl⟩, rfl⟩ := hw
    exact hlen seed (List.ofFn (x seed.length i)) List.length_ofFn
  simpa only [hlen_words] using BitString.listRows_flatten words hmem_len

/-- Byte-projected `LazyDigest` prefix generator (`main.tex:188-189`): evaluates `h` at
`x seed.length 0, ..., x seed.length (ℓ seed.length - 1)`, takes the first byte (`8` bits) of
each digest, and concatenates them into an `8 * ℓ seed.length`-bit output. -/
@[nolint defsWithUnderscore]
def lazyDigestBytePrefix (h : List Bool → List Bool → List Bool)
    (ℓ inLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    List Bool :=
  ((List.ofFn fun i : Fin (ℓ seed.length) => List.ofFn (x seed.length i)).map
    fun q => (h seed q).take 8).flatten

/-- `lazyDigestBytePrefix` equals the `flatMap` concatenation of the leading `8` bits of each
evaluated digest block. -/
theorem lazyDigestBytePrefix_eq_flatMap_take (h : List Bool → List Bool → List Bool)
    (ℓ inLen : ℕ → ℕ) (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    lazyDigestBytePrefix h ℓ inLen x seed =
      (List.ofFn fun i : Fin (ℓ seed.length) => List.ofFn (x seed.length i)).flatMap
        fun q => (h seed q).take 8 := by
  simp only [lazyDigestBytePrefix, List.flatten_eq_flatMap, List.flatMap_map]
  rfl

/-- `lazyDigestBytePrefix` is computable in deterministic polynomial time whenever `h` and the
index-query list `x` are. -/
theorem computableInPolyTime_lazyDigestBytePrefix
    {h : List Bool → List Bool → List Bool} {ℓ inLen : ℕ → ℕ}
    {x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)}
    (hh : ComputableInPolyTime (fun p : List Bool × List Bool => h p.1 p.2)
      (encPair encBits encBits) encBits)
    (hx : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin (ℓ n) => List.ofFn (x n i)) encUnary (encList encBits)) :
    ComputableInPolyTime (lazyDigestBytePrefix h ℓ inLen x) encBits encBits := by
  unfold lazyDigestBytePrefix
  have hstep : ComputableInPolyTime (fun p : List Bool × List Bool => (h p.1 p.2).take 8)
      (encPair encBits encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hh (ComputableInPolyTime.const 8)
  exact ComputableInPolyTime.bitsFlatten
    (ComputableInPolyTime.mapWithInput (hx.comp ComputableInPolyTime.length_bits) hstep)

/-- On valid outputs of width at least `8`, `lazyDigestBytePrefix` produces `8 * ℓ n` bits. -/
theorem length_lazyDigestBytePrefix {h : List Bool → List Bool → List Bool}
    {ℓ inLen outLen : ℕ → ℕ}
    (hlen : ∀ key query, query.length = inLen key.length →
      (h key query).length = outLen key.length)
    (hout : ∀ n, 8 ≤ outLen n)
    (x : ∀ n, Fin (ℓ n) ↪ BitString (inLen n)) (seed : List Bool) :
    (lazyDigestBytePrefix h ℓ inLen x seed).length = 8 * ℓ seed.length := by
  simp only [lazyDigestBytePrefix, List.length_flatten, List.map_ofFn, Function.comp_def]
  have hterm : ∀ i : Fin (ℓ seed.length),
      ((h seed (List.ofFn (x seed.length i))).take 8).length = 8 := fun i => by
    rw [List.length_take, hlen seed _ List.length_ofFn]
    exact min_eq_left (hout seed.length)
  simp only [hterm, List.ofFn_const, List.sum_replicate, smul_eq_mul, mul_comm]

/-- Epoch component of the 3-level hierarchical index split (`main.tex:239`). -/
@[nolint defsWithUnderscore]
def hierarchicalEpoch (i : ℕ) : ℕ := i / 2 ^ 40

/-- Chunk component of the 3-level hierarchical index split (`main.tex:240`). -/
@[nolint defsWithUnderscore]
def hierarchicalChunk (i : ℕ) : ℕ := (i % 2 ^ 40) / 2 ^ 20

/-- Position component of the 3-level hierarchical index split (`main.tex:241`). -/
@[nolint defsWithUnderscore]
def hierarchicalPos (i : ℕ) : ℕ := i % 2 ^ 20

/-- The chunk coordinate always lies in `[0, 2^20)`. -/
theorem hierarchicalChunk_lt (i : ℕ) : hierarchicalChunk i < 2 ^ 20 := by
  unfold hierarchicalChunk
  exact Nat.div_lt_of_lt_mul (by
    calc i % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt _ (by positivity)
      _ = 2 ^ 20 * 2 ^ 20 := by norm_num)

/-- The position coordinate always lies in `[0, 2^20)`. -/
theorem hierarchicalPos_lt (i : ℕ) : hierarchicalPos i < 2 ^ 20 := by
  unfold hierarchicalPos
  exact Nat.mod_lt _ (by positivity)

/-- Inverse characterization of the 3-level hierarchical coordinate decomposition for
`c < 2^20` and `p < 2^20` (`main.tex:239-241`). -/
theorem hierarchical_coords_eq {e c p : ℕ} (hc : c < 2 ^ 20) (hp : p < 2 ^ 20) :
    hierarchicalEpoch (e * 2 ^ 40 + c * 2 ^ 20 + p) = e ∧
    hierarchicalChunk (e * 2 ^ 40 + c * 2 ^ 20 + p) = c ∧
    hierarchicalPos (e * 2 ^ 40 + c * 2 ^ 20 + p) = p := by
  have hmod40 : (e * 2 ^ 40 + c * 2 ^ 20 + p) % 2 ^ 40 = c * 2 ^ 20 + p := by
    rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
    have h40 : (2 : ℕ) ^ 40 = 2 ^ 20 * 2 ^ 20 := by norm_num
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold hierarchicalEpoch
    rw [add_assoc, show e * 2 ^ 40 + (c * 2 ^ 20 + p) = (c * 2 ^ 20 + p) + 2 ^ 40 * e by ring,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt, zero_add]
    have h40 : (2 : ℕ) ^ 40 = 2 ^ 20 * 2 ^ 20 := by norm_num
    omega
  · unfold hierarchicalChunk
    rw [hmod40, show c * 2 ^ 20 + p = p + 2 ^ 20 * c by rw [add_comm, mul_comm],
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
  · unfold hierarchicalPos
    rw [show e * 2 ^ 40 + c * 2 ^ 20 + p = (e * 2 ^ 20 + c) * 2 ^ 20 + p by
      have h40 : (2 : ℕ) ^ 40 = 2 ^ 20 * 2 ^ 20 := by norm_num
      rw [h40]; ring, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]

/-- Exact reconstruction of an index from its 3-level hierarchical coordinates
(`main.tex:239-241`). -/
theorem hierarchical_index_reconstruct (i : ℕ) :
    hierarchicalEpoch i * 2 ^ 40 + hierarchicalChunk i * 2 ^ 20 + hierarchicalPos i = i := by
  unfold hierarchicalEpoch hierarchicalChunk hierarchicalPos
  have h1 : (i % 2 ^ 40) / 2 ^ 20 * 2 ^ 20 + (i % 2 ^ 40) % 2 ^ 20 = i % 2 ^ 40 := by
    rw [mul_comm]
    exact Nat.div_add_mod (i % 2 ^ 40) (2 ^ 20)
  have h2 : (i % 2 ^ 40) % 2 ^ 20 = i % 2 ^ 20 :=
    Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (by omega : 20 ≤ 40))
  have h3 : i / 2 ^ 40 * 2 ^ 40 + i % 2 ^ 40 = i := by
    rw [mul_comm]
    exact Nat.div_add_mod i (2 ^ 40)
  calc i / 2 ^ 40 * 2 ^ 40 + (i % 2 ^ 40) / 2 ^ 20 * 2 ^ 20 + i % 2 ^ 20
      = i / 2 ^ 40 * 2 ^ 40 + ((i % 2 ^ 40) / 2 ^ 20 * 2 ^ 20 + (i % 2 ^ 40) % 2 ^ 20) := by
          rw [h2, add_assoc]
    _ = i / 2 ^ 40 * 2 ^ 40 + i % 2 ^ 40 := by rw [h1]
    _ = i := h3

/-- Injectivity of the 3-level hierarchical coordinate map `i ↦ (epoch, chunk, position)`. -/
theorem hierarchical_index_injective :
    Function.Injective fun i : ℕ =>
      (hierarchicalEpoch i, hierarchicalChunk i, hierarchicalPos i) := by
  intro i j h
  have he : hierarchicalEpoch i = hierarchicalEpoch j := congrArg Prod.fst h
  have hc : hierarchicalChunk i = hierarchicalChunk j := congrArg (fun p => p.2.1) h
  have hp : hierarchicalPos i = hierarchicalPos j := congrArg (fun p => p.2.2) h
  calc i = hierarchicalEpoch i * 2 ^ 40 + hierarchicalChunk i * 2 ^ 20 + hierarchicalPos i :=
        (hierarchical_index_reconstruct i).symm
    _ = hierarchicalEpoch j * 2 ^ 40 + hierarchicalChunk j * 2 ^ 20 + hierarchicalPos j := by
        rw [he, hc, hp]
    _ = j := hierarchical_index_reconstruct j

/-- Three-level hierarchical `LazyDigest` (`main.tex:236-249`): derives an epoch seed, a chunk
seed, and finally a first-byte output for position `i % 2^20`. -/
@[nolint defsWithUnderscore]
def hierarchicalLazyDigest (h : List Bool → List Bool → List Bool)
    (encTag : String → ℕ → List Bool) (encPos : ℕ → List Bool)
    (masterSeed : List Bool) : DigestStream (List Bool) :=
  fun i =>
    let epochSeed := h masterSeed (encTag "epoch" (hierarchicalEpoch i))
    let chunkSeed := h epochSeed (encTag "chunk" (hierarchicalChunk i))
    (h chunkSeed (encPos (hierarchicalPos i))).take 8

/-- Epoch component of the deterministic rekeying split (`main.tex:284`). -/
@[nolint defsWithUnderscore]
def rekeyingEpoch (i : ℕ) : ℕ := i / 2 ^ 32

/-- Local index component of the deterministic rekeying split (`main.tex:285`). -/
@[nolint defsWithUnderscore]
def rekeyingLocalIndex (i : ℕ) : ℕ := i % 2 ^ 32

/-- The local index within each rekeying epoch lies in `[0, 2^32)`. -/
theorem rekeyingLocalIndex_lt (i : ℕ) : rekeyingLocalIndex i < 2 ^ 32 := by
  unfold rekeyingLocalIndex
  exact Nat.mod_lt _ (by positivity)

/-- Inverse characterization of the deterministic rekeying split for `l < 2^32`
(`main.tex:284-285`). -/
theorem rekeying_coords_eq {e l : ℕ} (hl : l < 2 ^ 32) :
    rekeyingEpoch (e * 2 ^ 32 + l) = e ∧
    rekeyingLocalIndex (e * 2 ^ 32 + l) = l := by
  refine ⟨?_, ?_⟩
  · unfold rekeyingEpoch
    rw [show e * 2 ^ 32 + l = l + 2 ^ 32 * e by rw [add_comm, mul_comm],
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]
  · unfold rekeyingLocalIndex
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hl]

/-- Exact reconstruction of an index from its rekeying `(epoch, localIndex)` pair
(`main.tex:284-285`). -/
theorem rekeying_index_reconstruct (i : ℕ) :
    rekeyingEpoch i * 2 ^ 32 + rekeyingLocalIndex i = i := by
  unfold rekeyingEpoch rekeyingLocalIndex
  rw [mul_comm]
  exact Nat.div_add_mod i (2 ^ 32)

/-- Injectivity of the deterministic rekeying index map `i ↦ (epoch, localIndex)`. -/
theorem rekeying_index_injective :
    Function.Injective fun i : ℕ => (rekeyingEpoch i, rekeyingLocalIndex i) := by
  intro i j h
  have he : rekeyingEpoch i = rekeyingEpoch j := congrArg Prod.fst h
  have hl : rekeyingLocalIndex i = rekeyingLocalIndex j := congrArg Prod.snd h
  calc i = rekeyingEpoch i * 2 ^ 32 + rekeyingLocalIndex i :=
        (rekeying_index_reconstruct i).symm
    _ = rekeyingEpoch j * 2 ^ 32 + rekeyingLocalIndex j := by rw [he, hl]
    _ = j := rekeying_index_reconstruct j

/-- Deterministic rekeying `LazyDigest` (`main.tex:281-294`): uses `seed` in epoch `0` and
derives `h seed (encRekey epoch)` for `epoch > 0`. -/
@[nolint defsWithUnderscore]
def rekeyingLazyDigest (h : List Bool → List Bool → List Bool)
    (encRekey : ℕ → List Bool) (encLocal : ℕ → List Bool)
    (seed : List Bool) : DigestStream (List Bool) :=
  fun i =>
    let epoch := rekeyingEpoch i
    let localIdx := rekeyingLocalIndex i
    let key := if epoch = 0 then seed else h seed (encRekey epoch)
    (h key (encLocal localIdx)).take 8

/-- Sponge-based `LazyDigest` (`main.tex:258-272`), instantiated on the canonical Keccak
extended-output sponge `Cslib.Crypto.Keccak.byteXof`: absorbs `seed ++ encIdx i` and squeezes
one byte (`Fin 256`). -/
@[nolint defsWithUnderscore]
def spongeLazyDigest (layout : Keccak.SpongeLayout) (encIdx : ℕ → List (Fin 256))
    (seed : List (Fin 256)) : DigestStream (Fin 256) :=
  fun i => (Keccak.byteXof layout (seed ++ encIdx i) 1).headD 0

/-- Multi-hash XOR construction (`main.tex:404-414`): given `m` keyed functions `families` with
output width `w` and independent keys `keys`, XORs their outputs bit-by-bit via
`Cslib.BitString.listXor`. -/
@[nolint defsWithUnderscore]
def xorMultiHash {m : ℕ} (w : ℕ) (families : Fin m → List Bool → List Bool → List Bool)
    (keys : Fin m → List Bool) (query : List Bool) : List Bool :=
  BitString.listXor w (List.ofFn fun i : Fin m => families i (keys i) query)

/-- `xorMultiHash` depends only pointwise on the key family `keys`. -/
theorem xorMultiHash_congr_keys {m : ℕ} (w : ℕ)
    (families : Fin m → List Bool → List Bool → List Bool)
    {keys₁ keys₂ : Fin m → List Bool} (hkeys : ∀ i, keys₁ i = keys₂ i) (query : List Bool) :
    xorMultiHash w families keys₁ query = xorMultiHash w families keys₂ query := by
  simp only [xorMultiHash]
  congr 1
  congr 1
  funext i
  rw [hkeys i]

/-- Substituting a single key at coordinate `i₀` in `xorMultiHash` replaces only the `i₀`-th
term in the `m`-way `BitString.listXor`. -/
theorem xorMultiHash_update_eq_listXor {m : ℕ} (w : ℕ)
    (families : Fin m → List Bool → List Bool → List Bool)
    (keys : Fin m → List Bool) (i₀ : Fin m) (k₀ query : List Bool) :
    xorMultiHash w families (Function.update keys i₀ k₀) query =
      BitString.listXor w
        (List.ofFn fun i : Fin m =>
          if i = i₀ then families i₀ k₀ query else families i (keys i) query) := by
  unfold xorMultiHash
  congr 1
  congr 1
  funext i
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [hi]

/-- Every output of `xorMultiHash w` has length exactly `w`. -/
@[simp] theorem length_xorMultiHash {m : ℕ} (w : ℕ)
    (families : Fin m → List Bool → List Bool → List Bool)
    (keys : Fin m → List Bool) (query : List Bool) :
    (xorMultiHash w families keys query).length = w :=
  BitString.length_listXor w _

/-- Compositional `UltraSecureLazyDigest` (`main.tex:481-490`): element-wise XOR combining the
four security-pillar streams (algorithm diversity, temporal isolation, structural redundancy,
and capacity reservation). -/
@[nolint defsWithUnderscore]
def ultraSecureLazyDigest
    (xorStream rekeyStream hierStream spongeStream : DigestStream (BitVec 8)) :
    DigestStream (BitVec 8) :=
  streamXor (streamXor (streamXor xorStream rekeyStream) hierStream) spongeStream

/-- `ultraSecureLazyDigest` evaluates to the four-way XOR at each index `i`. -/
theorem ultraSecureLazyDigest_apply
    (xorStream rekeyStream hierStream spongeStream : DigestStream (BitVec 8)) (i : ℕ) :
    ultraSecureLazyDigest xorStream rekeyStream hierStream spongeStream i =
      xorStream i ^^^ rekeyStream i ^^^ hierStream i ^^^ spongeStream i := by
  rfl

end Papers.arxiv_2510_12802
