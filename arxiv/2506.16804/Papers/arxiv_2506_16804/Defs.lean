module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Quantum
   versus Classical Separation in Simultaneous Number-on-Forehead Communication",
   arXiv:2506.16804, https://arxiv.org/abs/2506.16804. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Simultaneous NOF Communication, Information Preliminaries, and Rich Gadgets

This module establishes the core definitions and preliminary results from
Guangxu Yang and Jiapeng Zhang, *"Quantum versus Classical Separation in Simultaneous
Number-on-Forehead Communication"* (`arXiv:2506.16804`):

* **Information-theoretic preliminaries** (`Preliminaries.tex` §2.2, `Proof.tex` §3.3):
  binary entropy in bits `binEntropyBits`, subadditivity of entropy (`entropy_subadditivity`,
  Lemma `\ref{subadditivity}`), Markov chains (`IsMarkovChain`) and the data processing
  inequality (`data_processing_inequality`, Lemma `\ref{data_process}`), and the
  Hamming-distance Fano inequality (`hamming_fano_inequality`, Lemma `\ref{fano}`).
* **Gadgeted Hidden Matching problem** (`Introduction.tex` §1.1, Definition `\ref{dfn: GHM}`):
  shifted perfect matchings `matchingRight`, `InMatching`, and the search relation `GHM`.
* **Three-party simultaneous NOF model** (`Preliminaries.tex` §2.1): deterministic protocols
  `DetSimNOFProtocol`, `Cslib.RandomizedCost` instantiation `simNOFRandomizedCost`, public-coin
  randomized protocols `RandSimNOFProtocol`, and one-way NOF protocols `DetOneWayNOFProtocol`
  for the open problems in `Discussion.tex`.
* **Rich gadgets and hard distributions** (`Proof.tex` §3.1–3.2): `IsRichGadget`
  (Definition `\ref{gadget_function}`), explicit computable rich gadgets `explicitRichGadget`,
  the sparse product distribution `hardDist` (`\mu(S, T)`), local independentization
  `DetSimNOFProtocol.localIndependentize`, and Claim `\ref{symmetric_property}`.
-/

public section

namespace Papers.arxiv_2506_16804

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Information-Theoretic Preliminaries -/

/-- Binary entropy function in bits: `H₂(p) = (-p log p - (1 - p) log (1 - p)) / log 2`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Binary entropy in bits is nonnegative on `[0, 1]`. -/
theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos one_lt_two).le

/-- Binary entropy in bits is strictly less than `1` away from `1 / 2`. -/
theorem binEntropyBits_lt_one {p : ℝ} (hp : p ≠ 2⁻¹) : binEntropyBits p < 1 :=
  (div_lt_one (Real.log_pos one_lt_two)).mpr (Real.binEntropy_lt_log_two.mpr hp)

/-- Binary entropy in bits is strictly concave on `[0, 1]`. -/
theorem concaveOn_binEntropyBits : ConcaveOn ℝ (Set.Icc 0 1) binEntropyBits := by
  have hpos : 0 ≤ (Real.log 2)⁻¹ := (inv_pos.mpr (Real.log_pos one_lt_two)).le
  have hfun : binEntropyBits = fun x ↦ (Real.log 2)⁻¹ • Real.binEntropy x :=
    funext fun x ↦ by simp [binEntropyBits, div_eq_inv_mul]
  rw [hfun]
  exact Real.strictConcave_binEntropy.concaveOn.smul hpos

/-- Binary entropy in bits is monotone on `[0, 1 / 2]`. -/
theorem monotoneOn_binEntropyBits : MonotoneOn binEntropyBits (Set.Icc 0 2⁻¹) := by
  intro a ha b hb hab
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn ha hb hab) (Real.log_pos one_lt_two).le

/-- **Subadditivity of Shannon entropy** (`Preliminaries.tex`, Lemma `\ref{subadditivity}`):
the entropy of a tuple of finite random variables is at most the sum of the entropies of its
coordinates. -/
theorem entropy_subadditivity {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) :
    entropy P ≤ ∑ i, entropy (P.map fun x ↦ x i) :=
  entropy_le_sum_entropy_map_eval P

/-- A triple of finite random variables `(X, Y, Z)` forms a **Markov chain** `X → Y → Z` when `X`
and `Z` are conditionally independent given `Y`, expressed via vanishing conditional mutual
information `I(X; Z | Y) = 0`. -/
def IsMarkovChain {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) : Prop :=
  condMutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.1, xyz.2.2)) = 0

/-- **Data processing inequality** (`Preliminaries.tex`, Lemma `\ref{data_process}`):
if `(X, Y, Z)` forms a Markov chain `X → Y → Z`, then `I(X; Z) ≤ I(X; Y)`. -/
theorem data_processing_inequality {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) (hmc : IsMarkovChain joint) :
    mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.2)) ≤
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.1)) := by
  have h1 := mutualInfo_map_prodMk_eq_add joint (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2)
    (fun xyz ↦ xyz.1)
  have h2 := mutualInfo_map_prodMk_eq_add joint (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.2.1)
    (fun xyz ↦ xyz.1)
  have hswapYZ : mutualInfo (joint.map fun xyz ↦ ((xyz.2.1, xyz.2.2), xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ ((xyz.2.2, xyz.2.1), xyz.1)) :=
    mutualInfo_map_swap_left joint (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.2.1)
      (fun xyz ↦ xyz.1)
  have hXY : mutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.1)) := by
    rw [← mutualInfo_map_swap (joint.map fun xyz ↦ (xyz.1, xyz.2.1)), PMF.map_comp]
    rfl
  have hXZ : mutualInfo (joint.map fun xyz ↦ (xyz.2.2, xyz.1)) =
      mutualInfo (joint.map fun xyz ↦ (xyz.1, xyz.2.2)) := by
    rw [← mutualInfo_map_swap (joint.map fun xyz ↦ (xyz.1, xyz.2.2)), PMF.map_comp]
    rfl
  have hmc' : condMutualInfo (joint.map fun xyz ↦ (xyz.2.1, xyz.2.2, xyz.1)) = 0 := by
    rw [condMutualInfo_map_swap joint (fun xyz ↦ xyz.2.1) (fun xyz ↦ xyz.2.2) (fun xyz ↦ xyz.1)]
    exact hmc
  have hnn : 0 ≤ condMutualInfo (joint.map fun xyz ↦ (xyz.2.2, xyz.2.1, xyz.1)) :=
    condMutualInfo_nonneg _
  linarith

/-- **Hamming-distance Fano inequality** (`Proof.tex`, Lemma `\ref{fano}`, after Bar-Yossef,
Jayram, and Kerenidis 2004): if a distribution `W` on `ι → Bool` has expected Hamming distance at
most `ε * |ι|` from a fixed vector `v` for some `0 ≤ ε ≤ 1 / 2`, then
`H(W) ≤ |ι| * H₂(ε)`. -/
theorem hamming_fano_inequality {ι : Type*} [Fintype ι] [DecidableEq ι] (W : PMF (ι → Bool))
    (v : ι → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 2⁻¹)
    (hdist : (∑ w, (W w).toReal * (hammingDist w v : ℝ)) ≤ ε * (Fintype.card ι : ℝ)) :
    entropy W ≤ (Fintype.card ι : ℝ) * binEntropyBits ε := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hsub : W.support.Subsingleton := fun a _ b _ ↦ funext fun i ↦ isEmptyElim i
    rw [entropy_eq_zero_of_subsingleton_support W hsub, hcard, Nat.cast_zero, zero_mul]
  · have hcardR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
    let flip : (ι → Bool) → (ι → Bool) := fun w i ↦ xor (w i) (v i)
    have hflip_inj : Function.Injective flip := fun w₁ w₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> cases h3 : v i <;> simp_all [flip]
    let W' : PMF (ι → Bool) := W.map flip
    have hent_eq : entropy W = entropy W' := (entropy_map_of_injective W hflip_inj).symm
    let p : ι → ℝ := fun i ↦ ((W'.map fun w ↦ w i) true).toReal
    have hp_mem : ∀ i : ι, p i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨ENNReal.toReal_nonneg, toReal_apply_le_one _ _⟩
    have hsum_p : ∑ i : ι, p i = ∑ w, (W w).toReal * (hammingDist w v : ℝ) := by
      have hcoord (i : ι) :
          p i = ∑ w, (W w).toReal * (if w i ≠ v i then (1 : ℝ) else 0) := by
        have hm : W'.map (fun w ↦ w i) = W.map (fun w ↦ xor (w i) (v i)) := by
          rw [PMF.map_comp]; rfl
        rw [show p i = ((W'.map fun w ↦ w i) true).toReal from rfl, hm, map_apply_toReal]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        cases w i <;> cases v i <;> simp
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.mul_sum, hammingDist]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : w i ≠ v i <;> simp [h]
    let pbar : ℝ := (∑ i : ι, p i) / (Fintype.card ι : ℝ)
    have hpbar0 : 0 ≤ pbar := div_nonneg (Finset.sum_nonneg fun i _ ↦ (hp_mem i).1) hcardR.le
    have hpbar_le : pbar ≤ ε := (div_le_iff₀ hcardR).mpr (hsum_p.symm ▸ hdist)
    have hjensen :
        (∑ i : ι, ((Fintype.card ι : ℝ)⁻¹ * binEntropyBits (p i))) ≤ binEntropyBits pbar := by
      have hj := concaveOn_binEntropyBits.le_map_sum (t := Finset.univ)
        (w := fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) (p := p)
        (fun _ _ ↦ inv_nonneg.mpr hcardR.le)
        (by simp [hcardR.ne'])
        (fun i _ ↦ hp_mem i)
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hpbar_eq : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, p i = pbar := by
        dsimp [pbar]; rw [div_eq_inv_mul]
      rw [hpbar_eq] at hj
      simpa only [← Finset.mul_sum] using hj
    have hsum_bin : ∑ i : ι, binEntropyBits (p i) ≤ (Fintype.card ι : ℝ) * binEntropyBits pbar := by
      rw [← Finset.mul_sum] at hjensen
      have hmul := mul_le_mul_of_nonneg_left hjensen hcardR.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcardR.ne', one_mul] at hmul
    calc entropy W = entropy W' := hent_eq
      _ ≤ ∑ i : ι, entropy (W'.map fun w ↦ w i) := entropy_subadditivity W'
      _ = ∑ i : ι, binEntropyBits (p i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [entropy_bool, binEntropyBits]
      _ ≤ (Fintype.card ι : ℝ) * binEntropyBits pbar := hsum_bin
      _ ≤ (Fintype.card ι : ℝ) * binEntropyBits ε :=
        mul_le_mul_of_nonneg_left
          (monotoneOn_binEntropyBits ⟨hpbar0, hpbar_le.trans hε1⟩ ⟨hε0, hε1⟩ hpbar_le)
          hcardR.le

/-! ### Gadgeted Hidden Matching Problem (`Definition \ref{dfn: GHM}`) -/

/-- The right endpoint `m + ((i + ℓ) mod m)` in `Fin (2 * m)` matched to `ℓ : Fin m` in the
`i`-th shifted perfect matching `M_i` (`Introduction.tex` §1.1). -/
def matchingRight {m : ℕ} (i ℓ : Fin m) : Fin (2 * m) :=
  ⟨m + (i.val + ℓ.val) % m, by
    have hmod : (i.val + ℓ.val) % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')
    omega⟩

/-- The left endpoint embedding `ℓ ↦ ℓ` from `Fin m` into `Fin (2 * m)`. -/
def matchingLeft {m : ℕ} (ℓ : Fin m) : Fin (2 * m) :=
  ⟨ℓ.val, by omega⟩

/-- The value of `matchingLeft` is `ℓ.val`. -/
@[simp] theorem val_matchingLeft {m : ℕ} (ℓ : Fin m) : (matchingLeft ℓ).val = ℓ.val := by rfl

/-- The value of `matchingRight` is `m + (i.val + ℓ.val) % m`. -/
@[simp] theorem val_matchingRight {m : ℕ} (i ℓ : Fin m) :
    (matchingRight i ℓ).val = m + (i.val + ℓ.val) % m := by rfl

/-- Left and right endpoints are always disjoint. -/
theorem matchingLeft_ne_matchingRight {m : ℕ} (i ℓ₁ ℓ₂ : Fin m) :
    matchingLeft ℓ₁ ≠ matchingRight i ℓ₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_matchingLeft, val_matchingRight] at hv
  omega

/-- For fixed `i`, `matchingRight i` is injective on `Fin m`. -/
theorem matchingRight_injective {m : ℕ} (i : Fin m) : Function.Injective (matchingRight i) := by
  intro ℓ₁ ℓ₂ h
  have hv := congrArg Fin.val h
  simp only [val_matchingRight, add_right_inj] at hv
  have hmod : (i.val + ℓ₁.val) % m = (i.val + ℓ₂.val) % m := hv
  have h1 : ℓ₁.val < m := ℓ₁.isLt
  have h2 : ℓ₂.val < m := ℓ₂.isLt
  ext
  have hd : ((i.val + ℓ₁.val : ℕ) : ZMod m) = ((i.val + ℓ₂.val : ℕ) : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hmod
  push_cast at hd
  have hℓ : (ℓ₁.val : ZMod m) = (ℓ₂.val : ZMod m) := add_left_cancel hd
  have hval := congrArg ZMod.val hℓ
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval

/-- Left embedding `matchingLeft` is injective. -/
theorem matchingLeft_injective {m : ℕ} : Function.Injective (@matchingLeft m) := by
  intro ℓ₁ ℓ₂ h
  have hv := congrArg Fin.val h
  simp only [val_matchingLeft] at hv
  exact Fin.ext hv

/-- Predicate asserting that `(ℓ, r)` is an edge of the `i`-th perfect matching `M_i`. -/
def InMatching {m : ℕ} (i : Fin m) (ℓ r : Fin (2 * m)) : Prop :=
  ∃ u : Fin m, ℓ = matchingLeft u ∧ r = matchingRight i u

/-- Characterization of `InMatching i ℓ r`. -/
theorem inMatching_iff {m : ℕ} {i : Fin m} {ℓ r : Fin (2 * m)} :
    InMatching i ℓ r ↔ ∃ u : Fin m, ℓ = matchingLeft u ∧ r = matchingRight i u := by
  rfl

/-- A matching edge determines its left index `u : Fin m` uniquely. -/
theorem inMatching_matchingLeft_right {m : ℕ} (i u : Fin m) :
    InMatching i (matchingLeft u) (matchingRight i u) :=
  ⟨u, rfl, rfl⟩

/-- Output space of the Gadgeted Hidden Matching problem: triples `(ℓ, r, b)`. -/
abbrev GHMOutput (m : ℕ) : Type :=
  Fin (2 * m) × Fin (2 * m) × Bool

/-- **Gadgeted Hidden Matching problem** `GHM ∘ g`
(`Introduction.tex`, Definition `\ref{dfn: GHM}`): given inputs `(x, y, z) ∈ ({0, 1}^{2m})³` and
output `(ℓ, r, b)`, the output is valid iff `(ℓ, r) ∈ M_{g(x, y)}` and `b = z_ℓ ⊕ z_r`. -/
def GHM {m : ℕ} (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (xyz : BitString (2 * m) × BitString (2 * m) × BitString (2 * m))
    (out : GHMOutput m) : Prop :=
  InMatching (g xyz.1 xyz.2.1) out.1 out.2.1 ∧
    out.2.2 = xor (xyz.2.2 out.1) (xyz.2.2 out.2.1)

/-- Characterization of `GHM g xyz out`. -/
theorem ghm_iff {m : ℕ} {g : BitString (2 * m) → BitString (2 * m) → Fin m}
    {xyz : BitString (2 * m) × BitString (2 * m) × BitString (2 * m)} {out : GHMOutput m} :
    GHM g xyz out ↔
      InMatching (g xyz.1 xyz.2.1) out.1 out.2.1 ∧
        out.2.2 = xor (xyz.2.2 out.1) (xyz.2.2 out.2.1) := by
  rfl

/-- A valid `GHM` output lies in the matching `M_{g(x, y)}`. -/
theorem GHM.inMatching {m : ℕ} {g : BitString (2 * m) → BitString (2 * m) → Fin m}
    {xyz : BitString (2 * m) × BitString (2 * m) × BitString (2 * m)} {out : GHMOutput m}
    (h : GHM g xyz out) :
    InMatching (g xyz.1 xyz.2.1) out.1 out.2.1 :=
  h.1

/-- Every input to `GHM ∘ g` has a valid solution whenever `0 < m` (`Preliminaries.tex`). -/
theorem ghm_nonempty {m : ℕ} (hm : 0 < m)
    (g : BitString (2 * m) → BitString (2 * m) → Fin m)
    (xyz : BitString (2 * m) × BitString (2 * m) × BitString (2 * m)) :
    ∃ out : GHMOutput m, GHM g xyz out := by
  let u : Fin m := ⟨0, hm⟩
  let ℓ := matchingLeft u
  let r := matchingRight (g xyz.1 xyz.2.1) u
  exact ⟨(ℓ, r, xor (xyz.2.2 ℓ) (xyz.2.2 r)), inMatching_matchingLeft_right _ u, rfl⟩

/-! ### Simultaneous and One-Way Three-Party NOF Models (`Preliminaries.tex` §2.1) -/

/-- A **deterministic three-party simultaneous NOF protocol** (`Preliminaries.tex` §2.1):
Alice sees `(y, z)` and sends `aliceBits` bits to Charlie; Bob sees `(x, z)` and sends `bobBits`
bits to Charlie; Charlie sees `(x, y)` together with both messages and outputs in `Q`. -/
structure DetSimNOFProtocol (X Y Z Q : Type*) where
  /-- Number of bits sent by Alice. -/
  aliceBits : ℕ
  /-- Number of bits sent by Bob. -/
  bobBits : ℕ
  /-- Alice's message function of `(y, z)`. -/
  alice : Y → Z → BitString aliceBits
  /-- Bob's message function of `(x, z)`. -/
  bob : X → Z → BitString bobBits
  /-- Charlie's output function of `(m_A, m_B, x, y)`. -/
  charlie : BitString aliceBits → BitString bobBits → X → Y → Q

namespace DetSimNOFProtocol

variable {X Y Z Q : Type*}

/-- Total communication cost (in bits) of a deterministic simultaneous NOF protocol. -/
def commCost (P : DetSimNOFProtocol X Y Z Q) : ℕ :=
  P.aliceBits + P.bobBits

/-- Communication cost equals Alice's bits plus Bob's bits. -/
theorem commCost_eq (P : DetSimNOFProtocol X Y Z Q) :
    P.commCost = P.aliceBits + P.bobBits := by
  rfl

/-- Output of a deterministic simultaneous NOF protocol on input `(x, y, z)`. -/
def run (P : DetSimNOFProtocol X Y Z Q) (x : X) (y : Y) (z : Z) : Q :=
  P.charlie (P.alice y z) (P.bob x z) x y

/-- Unfolding lemma for `DetSimNOFProtocol.run`. -/
theorem run_eq (P : DetSimNOFProtocol X Y Z Q) (x : X) (y : Y) (z : Z) :
    P.run x y z = P.charlie (P.alice y z) (P.bob x z) x y := by
  rfl

/-- Simultaneous NOF protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X Y Z Q : Type*) :
    RandomizedCost (DetSimNOFProtocol X Y Z Q) (X × Y × Z) Q :=
  ⟨fun P xyz ↦ P.run xyz.1 xyz.2.1 xyz.2.2, DetSimNOFProtocol.commCost⟩

/-- Evaluation map of `DetSimNOFProtocol.randomizedCost`. -/
theorem randomizedCost_eval (X Y Z Q : Type*) (P : DetSimNOFProtocol X Y Z Q)
    (xyz : X × Y × Z) :
    (randomizedCost X Y Z Q).eval P xyz = P.run xyz.1 xyz.2.1 xyz.2.2 := by
  rfl

/-- Cost map of `DetSimNOFProtocol.randomizedCost`. -/
theorem randomizedCost_cost (X Y Z Q : Type*) :
    (randomizedCost X Y Z Q).cost = DetSimNOFProtocol.commCost := by
  rfl

/-- Distributional error of a deterministic simultaneous NOF protocol under an input
distribution `ν`. -/
noncomputable def distributionalError (P : DetSimNOFProtocol X Y Z Q)
    (ν : PMF (X × Y × Z)) (R : X × Y × Z → Q → Prop) : ℝ :=
  (randomizedCost X Y Z Q).distributionalError P ν R

/-- `DetSimNOFProtocol.distributionalError` agrees with `RandomizedCost.distributionalError`. -/
theorem distributionalError_eq (P : DetSimNOFProtocol X Y Z Q)
    (ν : PMF (X × Y × Z)) (R : X × Y × Z → Q → Prop) :
    P.distributionalError ν R = (randomizedCost X Y Z Q).distributionalError P ν R := by
  rfl

/-- Distributional error expressed as the `toReal` outer-measure probability of failure. -/
theorem distributionalError_eq_toOuterMeasure (P : DetSimNOFProtocol X Y Z Q)
    (ν : PMF (X × Y × Z)) (R : X × Y × Z → Q → Prop) :
    P.distributionalError ν R =
      (ν.toOuterMeasure {xyz | ¬ R xyz (P.run xyz.1 xyz.2.1 xyz.2.2)}).toReal := by
  rfl

/-- Two deterministic simultaneous NOF protocols that agree on the support of `ν` have the same
distributional error under `ν`. -/
theorem distributionalError_congr_on_support {P₁ P₂ : DetSimNOFProtocol X Y Z Q}
    {ν : PMF (X × Y × Z)} {R : X × Y × Z → Q → Prop}
    (h : ∀ xyz ∈ ν.support,
      P₁.run xyz.1 xyz.2.1 xyz.2.2 = P₂.run xyz.1 xyz.2.1 xyz.2.2) :
    P₁.distributionalError ν R = P₂.distributionalError ν R := by
  classical
  simp only [distributionalError_eq_toOuterMeasure]
  congr 1
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun xyz ↦ ?_
  by_cases hsupp : xyz ∈ ν.support
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h xyz hsupp]
  · have hz : ν xyz = 0 := (PMF.mem_support_iff ν xyz).not.mp hsupp |> not_not.mp
    simp [Set.indicator_apply, hz]

end DetSimNOFProtocol

/-- A **public-coin randomized three-party simultaneous NOF protocol** (`Preliminaries.tex` §2.1):
a probability distribution over deterministic simultaneous NOF protocols. -/
abbrev RandSimNOFProtocol (X Y Z Q : Type*) : Type _ :=
  PMF (DetSimNOFProtocol X Y Z Q)

/-- Public-coin randomized simultaneous NOF communication complexity of a search relation `R` with
worst-case error `ε` over all inputs (`Preliminaries.tex` §2.1). -/
noncomputable def simNOFecomplexity {X Y Z Q : Type*} (ε : ℝ) (R : X × Y × Z → Q → Prop) : ℕ∞ :=
  (DetSimNOFProtocol.randomizedCost X Y Z Q).ecomplexity ε R Set.univ

/-- Unfolding lemma for `simNOFecomplexity`. -/
theorem simNOFecomplexity_eq {X Y Z Q : Type*} (ε : ℝ) (R : X × Y × Z → Q → Prop) :
    simNOFecomplexity ε R =
      (DetSimNOFProtocol.randomizedCost X Y Z Q).ecomplexity ε R Set.univ := by
  rfl

/-- A **deterministic three-party one-way NOF protocol** (used for the second open problem in
`Discussion.tex`): Alice sees `(y, z)` and sends `aliceBits` bits to Bob and Charlie; Bob sees
`(x, z)` together with Alice's message and sends `bobBits` bits to Charlie; Charlie sees `(x, y)`
and both messages and outputs in `Q`. -/
structure DetOneWayNOFProtocol (X Y Z Q : Type*) where
  /-- Number of bits sent by Alice. -/
  aliceBits : ℕ
  /-- Number of bits sent by Bob. -/
  bobBits : ℕ
  /-- Alice's message function of `(y, z)`. -/
  alice : Y → Z → BitString aliceBits
  /-- Bob's message function of `(m_A, x, z)`. -/
  bob : BitString aliceBits → X → Z → BitString bobBits
  /-- Charlie's output function of `(m_A, m_B, x, y)`. -/
  charlie : BitString aliceBits → BitString bobBits → X → Y → Q

namespace DetOneWayNOFProtocol

variable {X Y Z Q : Type*}

/-- Total communication cost (in bits) of a deterministic one-way NOF protocol. -/
def commCost (P : DetOneWayNOFProtocol X Y Z Q) : ℕ :=
  P.aliceBits + P.bobBits

/-- Output of a deterministic one-way NOF protocol on input `(x, y, z)`. -/
def run (P : DetOneWayNOFProtocol X Y Z Q) (x : X) (y : Y) (z : Z) : Q :=
  let mA := P.alice y z
  P.charlie mA (P.bob mA x z) x y

/-- One-way NOF protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X Y Z Q : Type*) :
    RandomizedCost (DetOneWayNOFProtocol X Y Z Q) (X × Y × Z) Q :=
  ⟨fun P xyz ↦ P.run xyz.1 xyz.2.1 xyz.2.2, DetOneWayNOFProtocol.commCost⟩

end DetOneWayNOFProtocol

/-- Public-coin randomized one-way NOF communication complexity of a search relation `R` with
worst-case error `ε` over all inputs (`Discussion.tex`). -/
noncomputable def oneWayNOFecomplexity {X Y Z Q : Type*} (ε : ℝ)
    (R : X × Y × Z → Q → Prop) : ℕ∞ :=
  (DetOneWayNOFProtocol.randomizedCost X Y Z Q).ecomplexity ε R Set.univ

/-! ### Rich Gadgets and Hard Distributions (`Proof.tex` §3.1) -/

/-- The canonical square-root parameter `s(m) = ⌊m^{1/4}⌋ = ⌊√⌊√m⌋⌋`, so that `α(m) = s(m)²`
is a perfect square with `α(m) ≤ √m` (`Proof.tex` §3.1). -/
def gadgetSide (m : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt m)

/-- The canonical subset-size parameter `α(m) = s(m)² ≤ √m` (`Proof.tex` §3.1). -/
def gadgetAlpha (m : ℕ) : ℕ :=
  (gadgetSide m) ^ 2

/-- `gadgetAlpha m = (gadgetSide m) ^ 2`. -/
theorem gadgetAlpha_eq_sq (m : ℕ) : gadgetAlpha m = (gadgetSide m) ^ 2 := by rfl

/-- `gadgetAlpha m ^ 2 ≤ m` for every `m`. -/
theorem gadgetAlpha_sq_le (m : ℕ) : (gadgetAlpha m) ^ 2 ≤ m := by
  have h1 : gadgetSide m ^ 2 ≤ Nat.sqrt m := by
    rw [sq]; exact Nat.sqrt_le (Nat.sqrt m)
  have h2 : (Nat.sqrt m) ^ 2 ≤ m := by
    rw [sq]; exact Nat.sqrt_le m
  calc (gadgetAlpha m) ^ 2 = (gadgetSide m ^ 2) ^ 2 := rfl
    _ ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left h1 2
    _ ≤ m := h2

/-- `(gadgetSide m) ^ 4 ≤ m` for every `m`. -/
theorem gadgetSide_pow_four_le (m : ℕ) : (gadgetSide m) ^ 4 ≤ m := by
  have h := gadgetAlpha_sq_le m
  rw [gadgetAlpha_eq_sq, ← pow_mul] at h
  exact h

/-- `m < (gadgetSide m + 1) ^ 4` for every `m`. -/
theorem lt_succ_gadgetSide_pow_four (m : ℕ) : m < (gadgetSide m + 1) ^ 4 := by
  have h1 : m < (Nat.sqrt m + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt m
  have h2 : Nat.sqrt m < (gadgetSide m + 1) ^ 2 := by
    rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt m)
  have h3 : m < ((gadgetSide m + 1) ^ 2) ^ 2 :=
    lt_of_lt_of_le h1 (Nat.pow_le_pow_left h2 2)
  rwa [← pow_mul] at h3

/-- `4 ≤ gadgetSide m` whenever `256 ≤ m`. -/
theorem gadgetSide_ge_four {m : ℕ} (hm : 256 ≤ m) : 4 ≤ gadgetSide m := by
  have h16 : 16 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

/-- `gadgetAlpha m ≤ m` for every `m`. -/
theorem gadgetAlpha_le (m : ℕ) : gadgetAlpha m ≤ m :=
  (Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans (gadgetAlpha_sq_le m)

/-- `0 < gadgetSide m` whenever `1 ≤ m`. -/
theorem gadgetSide_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gadgetSide m := by
  have h1 : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sqrt.mpr (by simpa using h1))

/-- `0 < gadgetAlpha m` whenever `1 ≤ m`. -/
theorem gadgetAlpha_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gadgetAlpha m := by
  rw [gadgetAlpha_eq_sq]
  have := gadgetSide_pos hm
  positivity

/-- **Rich gadget** (`Proof.tex`, Definition `\ref{gadget_function}`): a gadget
`g : {0, 1}^{2m} × {0, 1}^{2m} → [m]` is `s²`-rich if for every subset `Q ⊆ [m]` of size `s²`,
there exist subsets `S, T ⊆ {0, 1}^{2m}` of size `s` such that `{g(x, y) : x ∈ S, y ∈ T} = Q`. -/
def IsRichGadget {m : ℕ} (g : BitString (2 * m) → BitString (2 * m) → Fin m) (s : ℕ) : Prop :=
  ∀ Q : Finset (Fin m), Q.card = s ^ 2 →
    ∃ S T : Finset (BitString (2 * m)),
      S.card = s ∧ T.card = s ∧ (S ×ˢ T).image (fun p ↦ g p.1 p.2) = Q

/-- Eliminator for `IsRichGadget`: obtain `S, T` of size `s` whose image under `g` is `Q`. -/
theorem IsRichGadget.exists_sets {m s : ℕ}
    {g : BitString (2 * m) → BitString (2 * m) → Fin m}
    (h : IsRichGadget g s) {Q : Finset (Fin m)} (hQ : Q.card = s ^ 2) :
    ∃ S T : Finset (BitString (2 * m)),
      S.card = s ∧ T.card = s ∧ (S ×ˢ T).image (fun p ↦ g p.1 p.2) = Q :=
  h Q hQ

/-- Explicit computable `s²`-rich gadget `g : {0, 1}^{2m} × {0, 1}^{2m} → [m]` for any `m > 0`
and `s² ≤ m` (`Proof.tex` §3.1). The first `m` bits of `x` encode a subset `Q ⊆ [m]`, and the
second `m` bits of `x` and `y` encode indices `a, b < s` addressing the `(a * s + b)`-th element
of `Q`. -/
def explicitRichGadget (m s : ℕ) (hm : 0 < m) :
    BitString (2 * m) → BitString (2 * m) → Fin m := fun x y ↦
  let Q : Finset (Fin m) := Finset.univ.filter fun i ↦ x ⟨i.val, by omega⟩ = true
  let a : ℕ := (BitString.equivFin m fun i ↦ x ⟨m + i.val, by omega⟩).val
  let b : ℕ := (BitString.equivFin m fun i ↦ y ⟨m + i.val, by omega⟩).val
  if h : Q.card = s ^ 2 ∧ a < s ∧ b < s then
    Q.orderEmbOfFin h.1 ⟨a * s + b, by
      have ha : a + 1 ≤ s := h.2.1
      have hb : b < s := h.2.2
      nlinarith⟩
  else
    ⟨0, hm⟩

/-- The explicit gadget `explicitRichGadget m s hm` is `s²`-rich whenever `s² ≤ m`. -/
theorem isRichGadget_explicitRichGadget {m s : ℕ} (hm : 0 < m) (hs : s ^ 2 ≤ m) :
    IsRichGadget (explicitRichGadget m s hm) s := by
  intro Q hQ
  have hs_lt : s < 2 ^ m := by
    have hsm : s ≤ m := by
      rcases Nat.eq_zero_or_pos s with rfl | hsp
      · exact Nat.zero_le m
      · exact (Nat.le_self_pow (by norm_num : 2 ≠ 0) s).trans hs
    exact lt_of_le_of_lt hsm Nat.lt_two_pow_self
  let mkWord (a : Fin s) : BitString (2 * m) := fun k ↦
    if hk : k.val < m then
      decide ((⟨k.val, hk⟩ : Fin m) ∈ Q)
    else
      BitString.equivFin m |>.symm ⟨a.val, lt_trans a.isLt hs_lt⟩ ⟨k.val - m, by omega⟩
  have hmk_inj : Function.Injective mkWord := by
    intro a₁ a₂ h
    have hsnd : (fun i : Fin m ↦ mkWord a₁ ⟨m + i.val, by omega⟩) =
        (fun i : Fin m ↦ mkWord a₂ ⟨m + i.val, by omega⟩) :=
      funext fun i ↦ congrFun h ⟨m + i.val, by omega⟩
    have heq : (BitString.equivFin m).symm ⟨a₁.val, lt_trans a₁.isLt hs_lt⟩ =
        (BitString.equivFin m).symm ⟨a₂.val, lt_trans a₂.isLt hs_lt⟩ := by
      funext i
      have hi := congrFun hsnd i
      simp only [mkWord, show ¬ m + i.val < m by omega, dite_false,
        Nat.add_sub_cancel_left] at hi
      exact hi
    have hfin := (BitString.equivFin m).symm.injective heq
    have hval : a₁.val = a₂.val := congrArg (fun x : Fin (2 ^ m) ↦ x.val) hfin
    exact Fin.ext hval
  let S : Finset (BitString (2 * m)) := Finset.univ.image mkWord
  refine ⟨S, S, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin]
  · have hQ_rec (a : Fin s) :
        (Finset.univ.filter fun i : Fin m ↦ mkWord a ⟨i.val, by omega⟩ = true) = Q := by
      ext i
      simp [mkWord]
    have ha_rec (a : Fin s) :
        (BitString.equivFin m fun i : Fin m ↦ mkWord a ⟨m + i.val, by omega⟩).val = a.val := by
      have hfn : (fun i : Fin m ↦ mkWord a ⟨m + i.val, by omega⟩) =
          (BitString.equivFin m).symm ⟨a.val, lt_trans a.isLt hs_lt⟩ := by
        funext i
        simp [mkWord, show ¬ m + i.val < m by omega]
      rw [hfn, Equiv.apply_symm_apply]
    ext q
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, S]
    constructor
    · rintro ⟨x, y, ⟨⟨a, -, rfl⟩, ⟨b, -, rfl⟩⟩, rfl⟩
      simp only [explicitRichGadget, hQ_rec, ha_rec, hQ, a.isLt, b.isLt, and_self, dite_true]
      exact Finset.orderEmbOfFin_mem Q hQ _
    · intro hq
      have hmem : q ∈ Set.range (Q.orderEmbOfFin hQ) := by
        rw [Finset.range_orderEmbOfFin]
        exact hq
      obtain ⟨k, rfl⟩ := hmem
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · exact Fin.elim0 (k.cast (by norm_num))
      · let a : Fin s := ⟨k.val / s, Nat.div_lt_of_lt_mul (by simpa [sq] using k.isLt)⟩
        let b : Fin s := ⟨k.val % s, Nat.mod_lt _ hspos⟩
        refine ⟨mkWord a, mkWord b, ⟨⟨a, Finset.mem_univ _, rfl⟩, ⟨b, Finset.mem_univ _, rfl⟩⟩,
          ?_⟩
        simp only [explicitRichGadget, hQ_rec, ha_rec, hQ, a.isLt, b.isLt, and_self, dite_true]
        congr 1
        ext
        simp only [a, b]
        rw [mul_comm]
        exact Nat.div_add_mod k.val s

/-- The **hard input distribution** `μ(S, T)` (`Proof.tex` §3.1): sample `x ∈ S`, `y ∈ T`, and
`z ∈ {0, 1}^{2m}` independently and uniformly. -/
noncomputable def hardDist {m : ℕ} (S T : Finset (BitString (2 * m)))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    PMF (BitString (2 * m) × BitString (2 * m) × BitString (2 * m)) :=
  (PMF.uniformOfFinset S hS).bind fun x ↦
    (PMF.uniformOfFinset T hT).bind fun y ↦
      (PMF.uniformOfFintype (BitString (2 * m))).map fun z ↦ (x, y, z)

/-- Support characterization of `hardDist S T hS hT`. -/
theorem mem_support_hardDist_iff {m : ℕ} {S T : Finset (BitString (2 * m))}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (xyz : BitString (2 * m) × BitString (2 * m) × BitString (2 * m)) :
    xyz ∈ (hardDist S T hS hT).support ↔ xyz.1 ∈ S ∧ xyz.2.1 ∈ T := by
  simp only [hardDist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_uniformOfFinset_iff, mem_support_uniformOfFintype, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, z, hxyz⟩
    rcases xyz with ⟨x', y', z'⟩
    simp only [Prod.mk.injEq] at hxyz
    rcases hxyz with ⟨rfl, rfl, rfl⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨xyz.1, hx, xyz.2.1, hy, xyz.2.2, rfl⟩

/-- Point mass of `hardDist S T hS hT`. -/
theorem hardDist_apply {m : ℕ} {S T : Finset (BitString (2 * m))}
    (hS : S.Nonempty) (hT : T.Nonempty)
    (x y z : BitString (2 * m)) :
    hardDist S T hS hT (x, y, z) =
      if x ∈ S ∧ y ∈ T then
        (S.card : ℝ≥0∞)⁻¹ * (T.card : ℝ≥0∞)⁻¹ * (Fintype.card (BitString (2 * m)) : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  simp only [hardDist, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFinset_apply,
    PMF.uniformOfFintype_apply]
  rw [tsum_eq_single x]
  · rw [tsum_eq_single y]
    · rw [tsum_eq_single z]
      · by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [hx, hy, mul_assoc]
      · intro z' hz'
        simp [Ne.symm hz']
    · intro y' hy'
      simp [Ne.symm hy']
  · intro x' hx'
    simp [Ne.symm hx']

/-- The `z`-marginal of `hardDist S T hS hT` is uniform on `{0, 1}^{2m}`. -/
theorem hardDist_map_z {m : ℕ} {S T : Finset (BitString (2 * m))}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    (hardDist S T hS hT).map (fun xyz ↦ xyz.2.2) =
      PMF.uniformOfFintype (BitString (2 * m)) := by
  simp only [hardDist, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

/-! ### Local Independentization (`Proof.tex` §3.2, Claim `\ref{symmetric_property}`) -/

namespace DetSimNOFProtocol

variable {X Y Z Q : Type*}

/-- **Local independentization** `P*` of a deterministic simultaneous NOF protocol `P` with respect
to finite sets `S ⊆ X` and `T ⊆ Y` (`Proof.tex` §3.2): Alice enumerates `(P_A(u, z))_{u ∈ T}`,
Bob enumerates `(P_B(v, z))_{v ∈ S}`, and Charlie extracts the entries for `(x, y)` on `S × T`. -/
@[expose] noncomputable def localIndependentize (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) : DetSimNOFProtocol X Y Z Q where
  aliceBits := T.card * P.aliceBits
  bobBits := S.card * P.bobBits
  alice := fun _ z idx ↦
    let p := finProdFinEquiv.symm idx
    P.alice (T.equivFin.symm p.1).1 z p.2
  bob := fun _ z idx ↦
    let p := finProdFinEquiv.symm idx
    P.bob (S.equivFin.symm p.1).1 z p.2
  charlie := fun mA mB x y ↦ by
    classical
    exact if hx : x ∈ S then
      if hy : y ∈ T then
        P.charlie
          (fun k ↦ mA (finProdFinEquiv (T.equivFin ⟨y, hy⟩, k)))
          (fun k ↦ mB (finProdFinEquiv (S.equivFin ⟨x, hx⟩, k)))
          x y
      else
        P.charlie (fun _ ↦ false) (fun _ ↦ false) x y
    else
      P.charlie (fun _ ↦ false) (fun _ ↦ false) x y

/-- On inputs `x ∈ S` and `y ∈ T`, Charlie's output in `P.localIndependentize S T` extracts
the `(y, x)` slices of the enumerated messages and applies `P.charlie`. -/
theorem localIndependentize_charlie_of_mem (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y)
    (mA : BitString (T.card * P.aliceBits)) (mB : BitString (S.card * P.bobBits))
    {x : X} {y : Y} (hx : x ∈ S) (hy : y ∈ T) :
    (P.localIndependentize S T).charlie mA mB x y =
      P.charlie
        (fun k ↦ mA (finProdFinEquiv (T.equivFin ⟨y, hy⟩, k)))
        (fun k ↦ mB (finProdFinEquiv (S.equivFin ⟨x, hx⟩, k)))
        x y := by
  simp only [localIndependentize, hx, hy, dite_true]

/-- On inputs `(x, y, z)` with `x ∈ S` and `y ∈ T`, the local independentized protocol `P*`
produces the exact same output as `P`. -/
theorem localIndependentize_run_eq (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) {x : X} {y : Y} (hx : x ∈ S) (hy : y ∈ T) (z : Z) :
    (P.localIndependentize S T).run x y z = P.run x y z := by
  simp only [run, localIndependentize, hx, hy, dite_true, Equiv.symm_apply_apply]

/-- **Claim `\ref{symmetric_property}` (1)**: `P*` has the exact same distributional error as `P`
under `μ(S, T)`. -/
theorem localIndependentize_distributionalError {m : ℕ}
    (P : DetSimNOFProtocol (BitString (2 * m)) (BitString (2 * m))
      (BitString (2 * m)) (GHMOutput m))
    (S T : Finset (BitString (2 * m))) (hS : S.Nonempty) (hT : T.Nonempty)
    (R : BitString (2 * m) × BitString (2 * m) × BitString (2 * m) → GHMOutput m → Prop) :
    (P.localIndependentize S T).distributionalError (hardDist S T hS hT) R =
      P.distributionalError (hardDist S T hS hT) R := by
  refine distributionalError_congr_on_support fun xyz hxyz ↦ ?_
  obtain ⟨hx, hy⟩ := (mem_support_hardDist_iff hS hT xyz).mp hxyz
  exact P.localIndependentize_run_eq S T hx hy xyz.2.2

/-- **Claim `\ref{symmetric_property}` (2)**: when `|S| = |T| = s`, the communication complexity
of `P*` is `s * CC(P)`. -/
theorem localIndependentize_commCost (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) {s : ℕ} (hS : S.card = s) (hT : T.card = s) :
    (P.localIndependentize S T).commCost = s * P.commCost := by
  simp only [commCost, localIndependentize, hS, hT]
  ring

/-- **Claim `\ref{symmetric_property}` (3a)**: Alice's message in `P*` depends only on `z`
(independent of `y`). -/
theorem localIndependentize_alice_indep (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (y₁ y₂ : Y) (z : Z) :
    (P.localIndependentize S T).alice y₁ z = (P.localIndependentize S T).alice y₂ z := by
  rfl

/-- **Claim `\ref{symmetric_property}` (3b)**: Bob's message in `P*` depends only on `z`
(independent of `x`). -/
theorem localIndependentize_bob_indep (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (x₁ x₂ : X) (z : Z) :
    (P.localIndependentize S T).bob x₁ z = (P.localIndependentize S T).bob x₂ z := by
  rfl

/-- Combined transcript `(P_A*(z), P_B*(z))` of a local independentized protocol as a function of
`z` alone (`Proof.tex` §3.3). -/
noncomputable def localIndepTranscript (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (z : Z) :
    BitString (T.card * P.aliceBits) × BitString (S.card * P.bobBits) :=
  (fun idx ↦
    let p := finProdFinEquiv.symm idx
    P.alice (T.equivFin.symm p.1).1 z p.2,
   fun idx ↦
    let p := finProdFinEquiv.symm idx
    P.bob (S.equivFin.symm p.1).1 z p.2)

/-- Unfolding lemma for `DetSimNOFProtocol.localIndepTranscript`. -/
theorem localIndepTranscript_eq (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (z : Z) :
    P.localIndepTranscript S T z =
      (fun idx ↦
        let p := finProdFinEquiv.symm idx
        P.alice (T.equivFin.symm p.1).1 z p.2,
       fun idx ↦
        let p := finProdFinEquiv.symm idx
        P.bob (S.equivFin.symm p.1).1 z p.2) := by
  rfl

/-- The combined messages of `P.localIndependentize S T` equal `P.localIndepTranscript S T z`. -/
theorem localIndependentize_messages_eq (P : DetSimNOFProtocol X Y Z Q)
    (S : Finset X) (T : Finset Y) (x : X) (y : Y) (z : Z) :
    ((P.localIndependentize S T).alice y z, (P.localIndependentize S T).bob x z) =
      P.localIndepTranscript S T z := by
  rfl

end DetSimNOFProtocol

end Papers.arxiv_2506_16804
