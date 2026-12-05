module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition
public import PaperLib.Computability.CommunicationComplexity.MultipartyOneWay
public import CslibFrontier.Probability.PMF.Uniform
public import PaperLib.Probability.Concentration.DiscreteDivergence

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions for "A Min-Entropy Approach to Multi-Party Communication Lower Bounds"

Core carriers, probability distributions, and communication protocol models for all theorems
in `lipics-ccc-2025-33`:
- Min-entropy, one-side / `k`-side density deficiency, and blockwise `γ`-density
  (`Definition 8`–`Definition 12`).
- Set Intersection hardness distributions (`D₁`, `D₂`, `D₃`), accuracy `Acc_Π(D)`, `Acc'_Π(D)`,
  and structured rectangles (`§2`, `§3`).
- Tree Pointer Jumping (`TPJ_{k,t}`, `§1.1.2`) and `(k - 1)`-round reverse-order protocols.
- Chained Index (`CHAININD_k`, `§1.1.3`, `§4`), hard distribution `χ_k`, uniform distribution `U_k`,
  and `k`-party one-way protocol trees with signature `(C₁, ..., Cₖ)`.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Min-Entropy, Density Functions, and Structured Rectangles (§1.2, §2) -/

/-- **Definition 9** (Min-entropy, `paper.md` line 222): base-2 min-entropy
`H_∞(X) = min_x log₂(1 / Pr[X = x])`. -/
noncomputable abbrev minEntropy {α : Type*} (p : PMF α) : ℝ :=
  Cslib.Probability.PMF.minEntropy p

/-- **Definition 10** (Density function / min-entropy deficiency, `paper.md` line 230):
`D(X) := |J| log₂ N - H_∞(X)` for a distribution `p` on `(J → α)` with alphabet size `N`. -/
noncomputable abbrev densityFn {ι α : Type*} (N : ℕ) (J : Finset ι)
    (p : PMF (J → α)) : ℝ :=
  PaperLib.CommunicationComplexity.minEntropyDeficiency N J p

/-- **Definition 12** (Block-wise density, `paper.md` line 248): `p` on `(J → α)` is `γ`-dense
with respect to alphabet size `N` if for all nonempty `I ⊆ J`, `H_∞(p(I)) ≥ γ |I| log₂ N`. -/
abbrev IsBlockwiseDense {ι α : Type*} (N : ℕ) (γ : ℝ) (J : Finset ι)
    (p : PMF (J → α)) : Prop :=
  PaperLib.CommunicationComplexity.IsGammaDense N γ J p

/-- A structured rectangle (`Definition 8`, `paper.md` line 140) for `k` parties where party `i`
has coordinate domain `Fin (M i) → Fin N`, subset `X i`, unfixed coordinate set `J i`, and
fixed assignment `β i` on `(J i)ᶜ`. -/
@[ext]
structure StructuredRectangle (k N : ℕ) (M : Fin k → ℕ) (γ : ℝ) where
  /-- Per-party coordinate subsets `X_i ⊆ [N]^{M_i}`. -/
  sets : ∀ i : Fin k, Finset (Fin (M i) → Fin N)
  /-- Each `X_i` is nonempty. -/
  sets_nonempty : ∀ i : Fin k, (sets i).Nonempty
  /-- Per-party unfixed coordinate indices `J_i ⊆ [M_i]`. -/
  unfixed : ∀ i : Fin k, Finset (Fin (M i))
  /-- Fixed coordinate assignment `β_i` on `(J_i)ᶜ`. -/
  fixedVal : ∀ i : Fin k, Fin (M i) → Fin N
  /-- Every `x ∈ X_i` agrees with `β_i` outside `J_i`. -/
  fixed_outside : ∀ (i : Fin k), ∀ x ∈ sets i, ∀ j ∉ unfixed i, x j = fixedVal i j
  /-- Each `X_i(J_i)` is `γ`-dense. -/
  dense : ∀ i : Fin k,
    IsBlockwiseDense N γ (unfixed i)
      (PaperLib.CommunicationComplexity.flatProjPMF (sets i) (sets_nonempty i) (unfixed i))

/-- **Definition 11** (`k`-side density function, `paper.md` line 240):
`D(R) = ∑ i, D(X_i(J_i))`. -/
noncomputable def kSideDensity {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) : ℝ :=
  ∑ i : Fin k, densityFn N (R.unfixed i)
    (PaperLib.CommunicationComplexity.flatProjPMF (R.sets i) (R.sets_nonempty i) (R.unfixed i))

/-- Set of elements of `[N]` appearing in party `i`'s fixed coordinates `(J_i)ᶜ`. -/
def StructuredRectangle.fixedSet {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (i : Fin k) : Finset (Fin N) :=
  ((Finset.univ : Finset (Fin (M i))) \ R.unfixed i).image (R.fixedVal i)

/-- A structured rectangle `R` is **bad** (`paper.md` line 356) if `⋂ i, β_i ≠ ∅`, i.e., some
`a : Fin N` appears in every party's fixed part. -/
def StructuredRectangle.IsBad {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) : Prop :=
  ∃ a : Fin N, ∀ i : Fin k, a ∈ R.fixedSet i

instance instDecidableStructuredRectangleIsBad {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) : Decidable R.IsBad :=
  inferInstanceAs (Decidable (∃ a : Fin N, ∀ i : Fin k, a ∈ R.fixedSet i))

/-- A structured rectangle `R` is **good** (pseudorandom, `paper.md` line 357) if
`⋂ i, β_i = ∅`. -/
def StructuredRectangle.IsGood {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) : Prop :=
  ¬ R.IsBad

lemma StructuredRectangle.isGood_iff_forall_not {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) :
    R.IsGood ↔ ∀ a : Fin N, ∃ i : Fin k, a ∉ R.fixedSet i := by
  simp [IsGood, IsBad]

/-! ### 2. Set Intersection Problem & Hardness Distributions (§2, §3) -/

/-- Parameters for the `k`-party Set Intersection problem under `α : Fin k → ℝ` (`§1.1.1`, `§2`):
`k ≥ 2`, `N ≥ 2`, `α_i ∈ (0, 1)`, `∑ α_i ≤ 1`, and standing footnote-1 constraint
`k ≤ 0.1 * min { N^{min α_i / 2}, N^{(1 - max α_i) / 3} }`. -/
structure SetInterParams (k N : ℕ) (α : Fin k → ℝ) : Prop where
  hk : 2 ≤ k
  hN : 2 ≤ N
  hα_pos : ∀ i, 0 < α i
  hα_lt : ∀ i, α i < 1
  hα_sum : ∑ i : Fin k, α i ≤ 1
  hk_min : (k : ℝ) ≤ (1 / 10 : ℝ) * (N : ℝ) ^
    (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α / 2)
  hk_max : (k : ℝ) ≤ (1 / 10 : ℝ) * (N : ℝ) ^
    ((1 - Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ α) / 3)

/-- Sample length `M_i = ⌈(1 + 2/k) N^{1 - α_i}⌉` for Hardness Distribution 1 (`§2`, line 185). -/
@[expose] noncomputable def dist1Len (k N : ℕ) (α : Fin k → ℝ) (i : Fin k) : ℕ :=
  Nat.ceil ((1 + 2 / (k : ℝ)) * (N : ℝ) ^ (1 - α i))

/-- Convert a vector `x : Fin m → Fin N` to a subset of `Fin N` by removing duplicates (`§2`). -/
@[expose] def vecToFinset {m N : ℕ} (x : Fin m → Fin N) : Finset (Fin N) :=
  Finset.univ.image x

/-- **Hardness Distribution 1** (`§2`, line 185): each player independently and uniformly samples
a vector in `(Fin (M i) → Fin N)`. -/
@[expose] noncomputable def hardnessDist1 {k N : ℕ} (M : Fin k → ℕ) [NeZero N] :
    PMF (∀ i : Fin k, Fin (M i) → Fin N) :=
  Cslib.Probability.PMF.pi (fun _ =>
    Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)

/-- **Hardness Distribution 2** (`§2`, line 186): each player independently and uniformly samples
a subset `S_i ⊆ [N]` of fixed size `s_i`. -/
@[expose] noncomputable def hardnessDist2 {k N : ℕ} (s : Fin k → ℕ)
    (hs : ∀ i, (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)).Nonempty) :
    PMF (∀ _ : Fin k, Finset (Fin N)) :=
  Cslib.Probability.PMF.pi (fun i =>
    Cslib.Probability.PMF.uniformOfFinset
      (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)) (hs i))

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
@[expose] noncomputable def boolBernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

/-- **Hardness Distribution 3** (Bernoulli product distribution, `§2`, line 187): each element
`a : Fin N` is included in `S_i` independently with probability `N ^ (-α i)`. -/
@[expose] noncomputable def hardnessDist3 {k N : ℕ} (α : Fin k → ℝ) (hN : 1 ≤ N)
    (hα0 : ∀ i, 0 ≤ α i) :
    PMF (∀ _ : Fin k, Finset (Fin N)) :=
  Cslib.Probability.PMF.pi (fun i =>
    (Cslib.Probability.PMF.pi (fun _ : Fin N =>
      boolBernoulliPMF ((N : ℝ) ^ (-α i)) (by positivity) (by
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr (hα0 i)))))
      |>.map fun f => Finset.univ.filter (fun a => f a = true))

/-- Set-intersection relation: `a : Fin N` is a valid answer for `(S₁, ..., Sₖ)` iff
`∀ i, a ∈ S_i`. -/
@[expose] def setInterRel {k N : ℕ} (S : ∀ _ : Fin k, Finset (Fin N)) (a : Fin N) : Prop :=
  ∀ i : Fin k, a ∈ S i

instance instDecidableSetInterRel {k N : ℕ} (S : ∀ _ : Fin k, Finset (Fin N)) (a : Fin N) :
    Decidable (setInterRel S a) :=
  inferInstanceAs (Decidable (∀ i : Fin k, a ∈ S i))

/-- Accuracy `Acc_Π(D)` of a deterministic protocol `P` on distribution `D` over subsets
(`§2`, line 195). -/
noncomputable def setInterAcc {k N : ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) : ℝ :=
  (D.toOuterMeasure {S | setInterRel S (P.run S)}).toReal

/-- Accuracy `Acc_Π(D₁)` on vector inputs under `hardnessDist1` (`§2`, line 195). -/
noncomputable def setInterVecAcc {k N : ℕ} {M : Fin k → ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (D : PMF (∀ i : Fin k, Fin (M i) → Fin N)) : ℝ :=
  (D.toOuterMeasure {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)}).toReal

/-- Public-coin randomized accuracy `Acc_Π(D)` (`§2`, line 195). -/
noncomputable def randSetInterAcc {k N : ℕ}
    (μ : PMF (PaperLib.CommunicationComplexity.NIHProtocol
      (fun _ : Fin k => Finset (Fin N)) (Fin N)))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) : ℝ :=
  ((D.bind fun S => μ.map fun P => (S, P.run S)).toOuterMeasure
    {sp | setInterRel sp.1 sp.2}).toReal

/-- Alternative accuracy `Acc'_Π(D)` allowing empty intersection (`§2`, line 201). -/
noncomputable def setInterAcc' {k N : ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) : ℝ :=
  (D.toOuterMeasure {S | setInterRel S (P.run S) ∨ ∀ a : Fin N, ¬ setInterRel S a}).toReal

/-! ### 3. Tree Pointer Jumping (`TPJ_{k,t}`, §1.1.2) -/

/-- Input of party `i : Fin k` in `TPJ_{k,t}` (`§1.1.2`, line 91): maps each level-`i` node
(path `Fin i.1 → Fin t`) to `Fin t` (for internal levels `i.1 + 1 < k`) or `Bool` (for the
leaf level `i.1 + 1 = k`). -/
@[expose] def TPJLevelType (k t : ℕ) (i : Fin k) : Type :=
  if i.1 + 1 < k then (Fin i.1 → Fin t) → Fin t else (Fin i.1 → Fin t) → Bool

/-- Full input `φ` to `TPJ_{k,t}` (`§1.1.2`, line 91). -/
abbrev TPJInput (k t : ℕ) : Type := ∀ i : Fin k, TPJLevelType k t i

/-- Follow pointers from the root `Fin.elim0` to level `r ≤ k - 1` (`g_φ` iterated `r` times,
`§1.1.2`, line 94). -/
@[expose] def tpjNode {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) :
    ∀ r : ℕ, r < k → (Fin r → Fin t)
  | 0, _ => Fin.elim0
  | r + 1, hr =>
      let prev := tpjNode hk φ r (by omega)
      let step : (Fin r → Fin t) → Fin t :=
        cast (by simp [TPJLevelType, hr]) (φ ⟨r, by omega⟩)
      Fin.snoc prev (step prev)

/-- Output `TPJ_{k,t}(φ) : Bool` (`§1.1.2`, line 97). -/
@[expose] def tpjEval {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) : Bool :=
  let leafPath := tpjNode hk φ (k - 1) (by omega)
  let leafMap : (Fin (k - 1) → Fin t) → Bool :=
    cast (by
      have hnot : ¬ ((k - 1) + 1 < k) := by omega
      simp [TPJLevelType, hnot]) (φ ⟨k - 1, by omega⟩)
  leafMap leafPath

/-- Deterministic reverse-order multi-round communication protocol (`§1.1.2`, lines 99–103)
indexed by `(remRounds, curPlayer)`:
- `output`: after `0` rounds, player `0` outputs a value from `x 0`.
- `nextRound`: finishes round `r + 1` (after player `0`) and starts round `r` at player `k - 1`.
- `nextPlayer`: hands off within the current round from player `p + 1` down to `p`.
- `send`: player `p` broadcasts 1 bit `bit (x p)` and branches. -/
inductive ReverseRoundTree (k : ℕ) (X : Fin k → Type*) (Z : Type*) : ℕ → ℕ → Type _ where
  | output (hk : 0 < k) (out : X ⟨0, hk⟩ → Z) : ReverseRoundTree k X Z 0 (k - 1)
  | nextRound {r : ℕ} (hk : 0 < k) (cont : ReverseRoundTree k X Z r (k - 1)) :
      ReverseRoundTree k X Z (r + 1) 0
  | nextPlayer {r p : ℕ} (cont : ReverseRoundTree k X Z (r + 1) p) :
      ReverseRoundTree k X Z (r + 1) (p + 1)
  | send {r p : ℕ} (hp : p < k) (bit : X ⟨p, hp⟩ → Bool)
      (b0 b1 : ReverseRoundTree k X Z (r + 1) p) : ReverseRoundTree k X Z (r + 1) p

/-- Evaluate a `ReverseRoundTree` on input `x`. -/
@[expose] def ReverseRoundTree.run {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {r p : ℕ} → ReverseRoundTree k X Z r p → (∀ i, X i) → Z
  | _, _, .output hk out, x => out (x ⟨0, hk⟩)
  | _, _, .nextRound _ cont, x => cont.run x
  | _, _, .nextPlayer cont, x => cont.run x
  | _, _, .send hp bit b0 b1, x => if bit (x ⟨_, hp⟩) then b1.run x else b0.run x

/-- Maximum communication cost across remaining rounds starting from `(r, p)`, plus current
round cost (`R_max(Π)` at `(r, k - 1)`). Returns `(curRoundMax, totalRmax)`. -/
@[expose] def ReverseRoundTree.costPair {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {r p : ℕ} → ReverseRoundTree k X Z r p → ℕ × ℕ
  | _, _, .output _ _ => (0, 0)
  | _, _, .nextRound _ cont =>
      let res := cont.costPair
      (0, res.2)
  | _, _, .nextPlayer cont => cont.costPair
  | _, _, .send _ _ b0 b1 =>
      let r0 := b0.costPair
      let r1 := b1.costPair
      let cur := max r0.1 r1.1 + 1
      (cur, max cur (max r0.2 r1.2))

/-- Maximum per-round communication cost `R_max(Π)` (`§1.1.2`, line 103). -/
@[expose] def ReverseRoundTree.rmax {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    {r p : ℕ} (P : ReverseRoundTree k X Z r p) : ℕ :=
  P.costPair.2

/-- `Cslib.RandomizedCost` instance for `r`-round reverse-order protocols using `rmax` as cost. -/
@[expose, simps] def ReverseRoundTree.randomizedCost (k : ℕ) (X : Fin k → Type*)
    (Z : Type*) (r : ℕ) :
    Cslib.RandomizedCost (ReverseRoundTree k X Z r (k - 1)) (∀ i, X i) Z where
  eval := run
  cost := rmax

/-! ### 4. Chained Index Problem (`CHAININD_k`, §1.1.3, §4) -/

/-- Input type for each party in `CHAININD_k` (`§1.1.3`, line 117): `(σ_i, x_i) ∈ [n] × {0,1}^n`. -/
abbrev ChainIndPartyInput (n : ℕ) : Type := Fin n × (Fin n → Bool)

/-- Full input profile `z = (z₁, ..., zₖ)` for `CHAININD_k`. -/
abbrev ChainIndInput (k n : ℕ) : Type := Fin k → ChainIndPartyInput n

/-- Promise for `CHAININD_k` (`§1.1.3`, line 118): `x₁(σ₂) = ... = x_{k-1}(σₖ)`. -/
def chainIndPromise {k n : ℕ} (z : ChainIndInput k n) : Prop :=
  ∃ b : Bool, ∀ i : Fin (k - 1), (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = b

instance instDecidableChainIndPromise {k n : ℕ} (z : ChainIndInput k n) :
    Decidable (chainIndPromise z) :=
  inferInstanceAs (Decidable (∃ b : Bool, ∀ i : Fin (k - 1),
    (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = b))

/-- Target output `x_{k-1}(σₖ)` of `CHAININD_k` (`§1.1.3`, line 119; for `k ≥ 2`). -/
def chainIndTarget {k n : ℕ} (hk : 2 ≤ k) (z : ChainIndInput k n) : Bool :=
  (z ⟨k - 2, by omega⟩).2 (z ⟨k - 1, by omega⟩).1

/-- The hard distribution `χ_k` (`§4`, line 597): uniform over `z ∈ ([n] × {0,1}^n)^k`
satisfying the promise `x₁(σ₂) = ... = x_{k-1}(σₖ)`. -/
noncomputable def hardDistChi (k n : ℕ) [NeZero n] : PMF (ChainIndInput k n) :=
  Cslib.Probability.PMF.uniformOfFinset
    (Finset.univ.filter (fun z : ChainIndInput k n => chainIndPromise z))
    ⟨fun _ => (0, fun _ => false),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨false, fun _ => rfl⟩⟩⟩

/-- The uniform distribution `U_k` over `([n] × {0,1}^n)^k` (`§4.1`, line 686). -/
noncomputable def unifDistChi (k n : ℕ) [NeZero n] : PMF (ChainIndInput k n) :=
  Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty

/-- One-way `k`-party protocol tree (`§4`, line 626) starting at party `start : ℕ`:
either party `i` sends 1 bit, or control moves to party `i + 1`, or at `start = k - 1`
the last party outputs a value using its input `X (k - 1)`. -/
inductive OneWayTree (k : ℕ) (X : Fin k → Type*) (Z : Type*) : ℕ → Type _ where
  /-- Final party `k - 1` outputs a value using its input. -/
  | output (hk : 0 < k) (out : X ⟨k - 1, Nat.sub_lt hk one_pos⟩ → Z) :
      OneWayTree k X Z (k - 1)
  /-- Party `i` hands off turn to party `i + 1` (with `i + 1 < k`). -/
  | nextParty {i : ℕ} (hi : i + 1 < k) (cont : OneWayTree k X Z (i + 1)) : OneWayTree k X Z i
  /-- Party `i` broadcasts 1 bit `bit (x i)` and branches. -/
  | send {i : ℕ} (hi : i < k) (bit : X ⟨i, hi⟩ → Bool)
      (b0 b1 : OneWayTree k X Z i) : OneWayTree k X Z i

/-- Evaluate a `OneWayTree` starting at party `i`. -/
@[expose] def OneWayTree.run {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {i : ℕ} → OneWayTree k X Z i → (∀ j, X j) → Z
  | _, .output hk out, x => out (x ⟨k - 1, Nat.sub_lt hk one_pos⟩)
  | _, .nextParty _ cont, x => cont.run x
  | i, .send hi bit b0 b1, x => if bit (x ⟨i, hi⟩) then b1.run x else b0.run x

/-- Maximum number of bits sent by party `t` in any path of `P : OneWayTree k X Z i`. -/
@[expose] def OneWayTree.partyDepth {k : ℕ} {X : Fin k → Type*} {Z : Type*} (t : ℕ) :
    {i : ℕ} → OneWayTree k X Z i → ℕ
  | _, .output _ _ => 0
  | _, .nextParty _ cont => cont.partyDepth t
  | i, .send _ _ b0 b1 =>
      max (b0.partyDepth t) (b1.partyDepth t) + (if i = t then 1 else 0)

/-- Total communication cost (tree depth). -/
@[expose] def OneWayTree.depth {k : ℕ} {X : Fin k → Type*} {Z : Type*} :
    {i : ℕ} → OneWayTree k X Z i → ℕ
  | _, .output _ _ => 0
  | _, .nextParty _ cont => cont.depth
  | _, .send _ _ b0 b1 => max b0.depth b1.depth + 1

/-- A `OneWayTree k X Z 0` has signature `C : Fin k → ℕ` (`§4`, line 609) if for every `t : Fin k`,
party `t` sends at most `C t` bits. -/
def OneWayTree.HasSignature {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : OneWayTree k X Z 0) (C : Fin k → ℕ) : Prop :=
  ∀ t : Fin k, P.partyDepth t.1 ≤ C t

/-- `Cslib.RandomizedCost` for one-way protocols using total `depth`. -/
@[expose, simps] def OneWayTree.randomizedCost (k : ℕ) (X : Fin k → Type*) (Z : Type*) :
    Cslib.RandomizedCost (OneWayTree k X Z 0) (∀ i, X i) Z where
  eval := run
  cost := depth

/-! ### 5. Semantic API Lemmas -/

lemma kSideDensity_eq {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) :
    kSideDensity R = ∑ i : Fin k, densityFn N (R.unfixed i)
      (PaperLib.CommunicationComplexity.flatProjPMF (R.sets i) (R.sets_nonempty i)
        (R.unfixed i)) := by
  unfold kSideDensity
  rfl

lemma StructuredRectangle.mem_fixedSet_iff {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) (i : Fin k) (a : Fin N) :
    a ∈ R.fixedSet i ↔ ∃ j : Fin (M i), j ∉ R.unfixed i ∧ R.fixedVal i j = a := by
  unfold StructuredRectangle.fixedSet
  simp

lemma StructuredRectangle.isBad_iff {k N : ℕ} {M : Fin k → ℕ} {γ : ℝ}
    (R : StructuredRectangle k N M γ) :
    R.IsBad ↔ ∃ a : Fin N, ∀ i : Fin k, a ∈ R.fixedSet i := by
  unfold StructuredRectangle.IsBad
  rfl

@[simp]
lemma boolBernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    boolBernoulliPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  unfold boolBernoulliPMF
  simp

lemma setInterAcc_eq {k N : ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) :
    setInterAcc P D = (D.toOuterMeasure {S | setInterRel S (P.run S)}).toReal := by
  unfold setInterAcc
  rfl

lemma setInterVecAcc_eq {k N : ℕ} {M : Fin k → ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun i => Fin (M i) → Fin N) (Fin N))
    (D : PMF (∀ i : Fin k, Fin (M i) → Fin N)) :
    setInterVecAcc P D =
      (D.toOuterMeasure {x | setInterRel (fun i => vecToFinset (x i)) (P.run x)}).toReal := by
  unfold setInterVecAcc
  rfl

lemma randSetInterAcc_eq {k N : ℕ}
    (μ : PMF (PaperLib.CommunicationComplexity.NIHProtocol
      (fun _ : Fin k => Finset (Fin N)) (Fin N)))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) :
    randSetInterAcc μ D =
      ((D.bind fun S => μ.map fun P => (S, P.run S)).toOuterMeasure
        {sp | setInterRel sp.1 sp.2}).toReal := by
  unfold randSetInterAcc
  rfl

lemma setInterAcc'_eq {k N : ℕ}
    (P : PaperLib.CommunicationComplexity.NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) :
    setInterAcc' P D =
      (D.toOuterMeasure
        {S | setInterRel S (P.run S) ∨ ∀ a : Fin N, ¬ setInterRel S a}).toReal := by
  unfold setInterAcc'
  rfl

lemma chainIndPromise_iff {k n : ℕ} (z : ChainIndInput k n) :
    chainIndPromise z ↔
      ∃ b : Bool, ∀ i : Fin (k - 1), (z ⟨i.1, by omega⟩).2 (z ⟨i.1 + 1, by omega⟩).1 = b := by
  unfold chainIndPromise
  rfl

lemma chainIndTarget_eq {k n : ℕ} (hk : 2 ≤ k) (z : ChainIndInput k n) :
    chainIndTarget hk z = (z ⟨k - 2, by omega⟩).2 (z ⟨k - 1, by omega⟩).1 := by
  unfold chainIndTarget
  rfl

lemma hardDistChi_apply {k n : ℕ} [NeZero n] (z : ChainIndInput k n) :
    hardDistChi k n z =
      if chainIndPromise z then
        ((Finset.univ.filter (fun z : ChainIndInput k n => chainIndPromise z)).card : ℝ≥0∞)⁻¹
      else 0 := by
  have h := Cslib.Probability.PMF.uniformOfFinset_apply
    (Finset.univ.filter (fun z : ChainIndInput k n => chainIndPromise z))
    ⟨fun _ => (0, fun _ => false),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨false, fun _ => rfl⟩⟩⟩ z
  simpa [hardDistChi] using h

lemma unifDistChi_apply {k n : ℕ} [NeZero n] (z : ChainIndInput k n) :
    unifDistChi k n z = (Fintype.card (ChainIndInput k n) : ℝ≥0∞)⁻¹ := by
  simp [unifDistChi]

lemma OneWayTree.hasSignature_iff {k : ℕ} {X : Fin k → Type*} {Z : Type*}
    (P : OneWayTree k X Z 0) (C : Fin k → ℕ) :
    P.HasSignature C ↔ ∀ t : Fin k, P.partyDepth t.1 ≤ C t := by
  unfold OneWayTree.HasSignature
  rfl

@[simp]
lemma tpjNode_zero {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) :
    tpjNode hk φ 0 hk = Fin.elim0 :=
  rfl

@[simp]
lemma tpjNode_succ {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) (r : ℕ) (hr : r + 1 < k) :
    tpjNode hk φ (r + 1) hr =
      Fin.snoc (tpjNode hk φ r (by omega))
        ((cast (by simp [TPJLevelType, hr]) (φ ⟨r, by omega⟩) : (Fin r → Fin t) → Fin t)
          (tpjNode hk φ r (by omega))) :=
  rfl

lemma tpjEval_eq {k t : ℕ} (hk : 0 < k) (φ : TPJInput k t) :
    tpjEval hk φ =
      (cast (by
        have hnot : ¬ ((k - 1) + 1 < k) := by omega
        simp [TPJLevelType, hnot]) (φ ⟨k - 1, by omega⟩) : (Fin (k - 1) → Fin t) → Bool)
        (tpjNode hk φ (k - 1) (by omega)) :=
  rfl

lemma hardnessDist1_eq {k N : ℕ} (M : Fin k → ℕ) [NeZero N] :
    hardnessDist1 M = Cslib.Probability.PMF.pi (fun i =>
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ : Finset (Fin (M i) → Fin N)) Finset.univ_nonempty) :=
  rfl

lemma hardnessDist2_eq {k N : ℕ} (s : Fin k → ℕ)
    (hs : ∀ i, (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)).Nonempty) :
    hardnessDist2 s hs = Cslib.Probability.PMF.pi (fun i =>
      Cslib.Probability.PMF.uniformOfFinset
        (Finset.univ.filter (fun S : Finset (Fin N) => S.card = s i)) (hs i)) :=
  rfl

lemma hardnessDist3_eq {k N : ℕ} (α : Fin k → ℝ) (hN : 1 ≤ N) (hα0 : ∀ i, 0 ≤ α i) :
    hardnessDist3 α hN hα0 = Cslib.Probability.PMF.pi (fun i =>
      (Cslib.Probability.PMF.pi (fun _ : Fin N =>
        boolBernoulliPMF ((N : ℝ) ^ (-α i)) (by positivity) (by
          have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
          exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr (hα0 i)))))
        |>.map fun f => Finset.univ.filter (fun a => f a = true)) :=
  rfl

lemma densityFn_eq {ι α : Type*} (N : ℕ) (J : Finset ι) (p : PMF (J → α)) :
    densityFn N J p = PaperLib.CommunicationComplexity.minEntropyDeficiency N J p :=
  rfl

lemma vecToFinset_eq {m N : ℕ} (x : Fin m → Fin N) :
    vecToFinset x = Finset.univ.image x :=
  rfl

@[simp] lemma mem_vecToFinset {m N : ℕ} (x : Fin m → Fin N) (a : Fin N) :
    a ∈ vecToFinset x ↔ ∃ j : Fin m, x j = a := by
  simp [vecToFinset]

lemma setInterRel_iff {k N : ℕ} (S : ∀ _ : Fin k, Finset (Fin N)) (a : Fin N) :
    setInterRel S a ↔ ∀ i : Fin k, a ∈ S i :=
  Iff.rfl

@[simp] lemma OneWayTree.run_output {k : ℕ} {X : Fin k → Type*} {Z : Type*} (hk : 0 < k)
    (out : X ⟨k - 1, Nat.sub_lt hk one_pos⟩ → Z) (x : ∀ j, X j) :
    (OneWayTree.output hk out).run x = out (x ⟨k - 1, Nat.sub_lt hk one_pos⟩) :=
  rfl

@[simp] lemma OneWayTree.run_nextParty {k : ℕ} {X : Fin k → Type*} {Z : Type*} {i : ℕ}
    (hi : i + 1 < k) (cont : OneWayTree k X Z (i + 1)) (x : ∀ j, X j) :
    (OneWayTree.nextParty hi cont).run x = cont.run x :=
  rfl

@[simp] lemma OneWayTree.run_send {k : ℕ} {X : Fin k → Type*} {Z : Type*} {i : ℕ}
    (hi : i < k) (bit : X ⟨i, hi⟩ → Bool) (b0 b1 : OneWayTree k X Z i) (x : ∀ j, X j) :
    (OneWayTree.send hi bit b0 b1).run x = if bit (x ⟨i, hi⟩) then b1.run x else b0.run x :=
  rfl

@[simp] lemma OneWayTree.partyDepth_output {k : ℕ} {X : Fin k → Type*} {Z : Type*} (t : ℕ)
    (hk : 0 < k) (out : X ⟨k - 1, Nat.sub_lt hk one_pos⟩ → Z) :
    (OneWayTree.output hk out).partyDepth t = 0 :=
  rfl

@[simp] lemma OneWayTree.partyDepth_nextParty {k : ℕ} {X : Fin k → Type*} {Z : Type*} (t : ℕ)
    {i : ℕ} (hi : i + 1 < k) (cont : OneWayTree k X Z (i + 1)) :
    (OneWayTree.nextParty hi cont).partyDepth t = cont.partyDepth t :=
  rfl

@[simp] lemma OneWayTree.partyDepth_send {k : ℕ} {X : Fin k → Type*} {Z : Type*} (t : ℕ)
    {i : ℕ} (hi : i < k) (bit : X ⟨i, hi⟩ → Bool) (b0 b1 : OneWayTree k X Z i) :
    (OneWayTree.send hi bit b0 b1).partyDepth t =
      max (b0.partyDepth t) (b1.partyDepth t) + (if i = t then 1 else 0) :=
  rfl

end Papers.lipics_ccc_2025_33
