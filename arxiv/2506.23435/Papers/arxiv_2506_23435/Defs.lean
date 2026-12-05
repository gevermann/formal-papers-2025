module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayder Tirmazi, "All Proof of Work But No
   Proof of Play", arXiv:2506.23435, https://arxiv.org/abs/2506.23435. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card

/-!
# Core Definitions for Proof of Play (`arXiv:2506.23435`)

This module formalizes the notation, video game model, game execution oracles, security games, and
speedrun security notions from Hayder Tirmazi, *All Proof of Work But No Proof of Play*
(`arXiv:2506.23435`, Sections 1–2, `main.tex:115-181`).

## Main definitions

* `Pixel`, `Screenshot`, `screenshotBitLength`, `modifiedPixelCount`, `Speedrun`:
  pixel bit-strings `P = {0, 1}^{n_p}`, screenshots `s ∈ P^{wh}`, pixel-level Hamming distance,
  and timestamped speedruns (`main.tex:115`).
* `ScreenGeometry`, `ScreenGeometry.totalBits`, `ScreenGeometry.HasTagCapacity`:
  polynomial-time screen-dimension schedules `(w(λ), h(λ), n_p(λ))` and tag bit capacity.
* `VideoGame`, `VideoGame.runFrom`, `VideoGame.run`, `VideoGame.runTrace`:
  Definition 1 (`main.tex:117-122`), PPT interactive video games with transition function
  `T(t_s, t, σ_t, k_t)`.
* `KeyedVideoGame`, `SpeedrunConstruction`:
  Definition 2 (`main.tex:177-181`), speedrun constructions `C = (G, V, f)` with optional secret
  key material embedded in the game binary (`main.tex:196`).
* `thinClientOracle`, `thinClientGame`, `thickClientOracle`, `thickClientGame`:
  the thin-client oracle `𝒪₁`, thick-client oracle `𝒪₂`, `ThinClientGame`, and `ThickClientGame`
  (`main.tex:155-173`).
* `SpeedrunConstruction.IsThinClientSecure`, `SpeedrunConstruction.IsThickClientSecure`,
  `SpeedrunConstruction.IsThinClientNegligiblySecure`,
  `SpeedrunConstruction.IsThickClientNegligiblySecure`, `SpeedrunConstruction.IsComplete`:
  `(t, ε)`-security, asymptotic `(t, negl)`-security, and honest-playthrough completeness
  (`main.tex:177-181`).

## Main results

* `Screenshot.length_toBits`, `Screenshot.ofBits_toBits`, `Screenshot.toBits_ofBits`:
  exact bijection between `Screenshot w h np` and `(w * h * np)`-bit lists.
* `modifiedPixelCount_overwritePrefix_le`, `modifiedPixelCount_overwritePrefix_le_ceil`:
  overwriting the first `m` bits of a screenshot modifies at most `⌈m / n_p⌉` pixels.
-/

public section

namespace Papers.arxiv_2506_23435

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Notation: Pixels, Screenshots, and Speedruns (`main.tex:115`) -/

/-- A single pixel encoded as an `n_p`-bit string: `P = {0, 1}^{n_p}` (`main.tex:115`). -/
abbrev Pixel (np : ℕ) : Type := BitString np

/-- A single screenshot of a `w × h` screen with pixel depth `n_p`: `s ∈ P^{wh}`
(`main.tex:115`). -/
abbrev Screenshot (w h np : ℕ) : Type := Fin (w * h) → Pixel np

/-- Total number of bits `w * h * n_p` in a screenshot of size `w × h` and pixel depth `n_p`
(`main.tex:196`). -/
@[expose]
def screenshotBitLength (w h np : ℕ) : ℕ := w * h * np

/-- A speedrun is a set of timestamped screenshots `S ⊆ ℕ × P^{wh}` (`main.tex:115`). -/
abbrev Speedrun (w h np : ℕ) : Type := Set (ℕ × Screenshot w h np)

/-- Number of pixel indices in `Fin (w * h)` where screenshots `s₁` and `s₂` differ. -/
def modifiedPixelCount {w h np : ℕ} (s₁ s₂ : Screenshot w h np) : ℕ :=
  (Finset.univ.filter fun i : Fin (w * h) => s₁ i ≠ s₂ i).card

/-- Flatten a screenshot `s : Screenshot w h np` row-by-row into a `List Bool` of length
`w * h * np`. -/
def Screenshot.toBits {w h np : ℕ} (s : Screenshot w h np) : List Bool :=
  (List.ofFn fun i : Fin (w * h) => List.ofFn (s i)).flatten

/-- Reconstruct a screenshot `Screenshot w h np` from a flattened bit list by splitting into
`np`-bit pixel rows. -/
def Screenshot.ofBits (w h np : ℕ) (bs : List Bool) : Screenshot w h np :=
  fun i => BitString.ofList np (BitString.listRow np i.val bs)

/-- Overwrite the first `tag.length` bits of screenshot `s` with `tag`, leaving all remaining
bits untouched. -/
def overwritePrefix (w h np : ℕ) (tag : List Bool) (s : Screenshot w h np) :
    Screenshot w h np :=
  Screenshot.ofBits w h np (tag ++ s.toBits.drop tag.length)

/-- Bit-level overwrite of a screenshot word: replace the first `tag.length` bits of `word` with
`tag`, preserving total length when `tag.length ≤ word.length`. -/
@[expose]
def overwritePrefixBits (tag word : List Bool) : List Bool :=
  tag ++ word.drop tag.length

/-- Length of `overwritePrefixBits tag word` when `tag.length ≤ word.length`. -/
theorem length_overwritePrefixBits {tag word : List Bool} (hle : tag.length ≤ word.length) :
    (overwritePrefixBits tag word).length = word.length := by
  simp only [overwritePrefixBits, List.length_append, List.length_drop]
  omega

/-- General upper bound on the length of `overwritePrefixBits tag word`. -/
theorem length_overwritePrefixBits_le (tag word : List Bool) :
    (overwritePrefixBits tag word).length ≤ tag.length + word.length := by
  simp only [overwritePrefixBits, List.length_append, List.length_drop]
  omega

/-- Taking the first `tag.length` bits of `overwritePrefixBits tag word` recovers `tag`. -/
theorem take_overwritePrefixBits (tag word : List Bool) :
    (overwritePrefixBits tag word).take tag.length = tag := by
  simp only [overwritePrefixBits, List.take_left]

/-- Dropping the first `tag.length` bits of `overwritePrefixBits tag word` recovers
`word.drop tag.length`. -/
theorem drop_overwritePrefixBits (tag word : List Bool) :
    (overwritePrefixBits tag word).drop tag.length = word.drop tag.length := by
  simp only [overwritePrefixBits, List.drop_left]

/-- Reconstructing `overwritePrefixBits tag word` from its prefix and suffix. -/
theorem overwritePrefixBits_eq_append (tag word : List Bool) :
    overwritePrefixBits tag word = tag ++ word.drop tag.length := by rfl

/-- `overwritePrefixBits` is computable in polynomial time in its two bit-string arguments. -/
theorem computableInPolyTime_overwritePrefixBits {α : Type} {encIn : α ↪ List Bool}
    {tag word : α → List Bool} (htag : ComputableInPolyTime tag encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun a => overwritePrefixBits (tag a) (word a)) encIn encBits := by
  have hlen : ComputableInPolyTime (fun a => (tag a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp htag
  have hdrop : ComputableInPolyTime (fun a => (word a).drop (tag a).length) encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput hword hlen
  simpa only [overwritePrefixBits_eq_append] using htag.bitsAppend hdrop

/-- Ceiling division `(a + b - 1) / b` for positive `b`, computing `⌈a / b⌉`. -/
@[expose]
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- The flattened bit-string representation of a `w × h` screenshot of pixel depth `n_p` has
length `w * h * n_p`. -/
theorem Screenshot.length_toBits {w h np : ℕ} (s : Screenshot w h np) :
    s.toBits.length = screenshotBitLength w h np := by
  simp [Screenshot.toBits, screenshotBitLength, List.length_flatten, List.map_ofFn,
    List.sum_ofFn]

/-- Reconstructing a screenshot from its flattened bit-string recovers the original screenshot. -/
theorem Screenshot.ofBits_toBits {w h np : ℕ} (s : Screenshot w h np) :
    Screenshot.ofBits w h np s.toBits = s := by
  funext i
  simp only [Screenshot.ofBits, Screenshot.toBits]
  rw [BitString.listRow_flatten_ofFn (fun j => List.ofFn (s j)) (fun j => by simp) i]
  exact BitString.ofList_ofFn (s i)

/-- Flattening a screenshot reconstructed from a bit list of exact length `w * h * n_p` recovers
the bit list verbatim. -/
theorem Screenshot.toBits_ofBits {w h np : ℕ} {bs : List Bool}
    (hbs : bs.length = screenshotBitLength w h np) :
    (Screenshot.ofBits w h np bs).toBits = bs := by
  have hrows : (List.ofFn fun i : Fin (w * h) => List.ofFn (Screenshot.ofBits w h np bs i)) =
      BitString.listRows (w * h) np bs := by
    apply List.ext_getElem
    · simp [BitString.length_listRows]
    · intro i hi₁ hi₂
      simp only [List.getElem_ofFn, Screenshot.ofBits]
      rw [BitString.ofFn_ofList (BitString.length_listRow np i bs)]
      have hi : i < w * h := by simpa using hi₁
      simp only [BitString.listRows_eq_ofFn, List.getElem_ofFn]
      exact BitString.listRow_eq_ofFn (count := w * h) np ⟨i, hi⟩ bs
  simp only [Screenshot.toBits, hrows]
  exact BitString.flatten_listRows_of_length hbs

/-- Flattening `Screenshot.ofBits w h np bs` on an arbitrary bit list `bs` equals `bs`
zero-padded and truncated to length `w * h * n_p`. -/
theorem Screenshot.toBits_ofBits_eq_pad (w h np : ℕ) (bs : List Bool) :
    (Screenshot.ofBits w h np bs).toBits =
      (bs ++ List.replicate (screenshotBitLength w h np) false).take
        (screenshotBitLength w h np) := by
  let norm := (bs ++ List.replicate (screenshotBitLength w h np) false).take
    (screenshotBitLength w h np)
  have hnormLen : norm.length = screenshotBitLength w h np := by
    simp only [norm, List.length_take, List.length_append, List.length_replicate]
    omega
  have hEq : Screenshot.ofBits w h np bs = Screenshot.ofBits w h np norm := by
    funext i j
    simp only [Screenshot.ofBits, BitString.ofList, BitString.getD_listRow j.isLt]
    have hlt : i.val * np + j.val < screenshotBitLength w h np := by
      have h1 : i.val * np + j.val < (i.val + 1) * np := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left j.isLt _
      have h2 : (i.val + 1) * np ≤ w * h * np := Nat.mul_le_mul_right np i.isLt
      exact lt_of_lt_of_le h1 h2
    simp only [norm, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt,
      List.getElem?_append]
    split_ifs with hbi
    · rfl
    · have hge : bs.length ≤ i.val * np + j.val := Nat.le_of_not_lt hbi
      have hsub : i.val * np + j.val - bs.length < screenshotBitLength w h np := by omega
      rw [List.getElem?_eq_none hge, List.getElem?_replicate_of_lt hsub]
      rfl
  rw [hEq, Screenshot.toBits_ofBits hnormLen]

/-- Flattening screenshots to bit-strings is injective. -/
theorem Screenshot.toBits_injective {w h np : ℕ} :
    Function.Injective (Screenshot.toBits (w := w) (h := h) (np := np)) := by
  intro s₁ s₂ hEq
  have := congrArg (Screenshot.ofBits w h np) hEq
  simpa only [Screenshot.ofBits_toBits] using this

/-- Bit-string characterization of `overwritePrefix` when `tag.length ≤ w * h * n_p`. -/
theorem Screenshot.toBits_overwritePrefix {w h np : ℕ} {tag : List Bool}
    (s : Screenshot w h np) (htag : tag.length ≤ screenshotBitLength w h np) :
    (overwritePrefix w h np tag s).toBits = overwritePrefixBits tag s.toBits := by
  unfold overwritePrefix overwritePrefixBits
  apply Screenshot.toBits_ofBits
  rw [List.length_append, List.length_drop, Screenshot.length_toBits]
  omega

/-- Taking the first `tag.length` bits of `overwritePrefix w h np tag s` recovers `tag`. -/
theorem Screenshot.take_toBits_overwritePrefix {w h np : ℕ} {tag : List Bool}
    (s : Screenshot w h np) (htag : tag.length ≤ screenshotBitLength w h np) :
    (overwritePrefix w h np tag s).toBits.take tag.length = tag := by
  rw [Screenshot.toBits_overwritePrefix s htag, overwritePrefixBits, List.take_left]

/-- Dropping the first `tag.length` bits of `overwritePrefix w h np tag s` leaves the remaining
bits of `s` unchanged. -/
theorem Screenshot.drop_toBits_overwritePrefix {w h np : ℕ} {tag : List Bool}
    (s : Screenshot w h np) (htag : tag.length ≤ screenshotBitLength w h np) :
    (overwritePrefix w h np tag s).toBits.drop tag.length = s.toBits.drop tag.length := by
  rw [Screenshot.toBits_overwritePrefix s htag, overwritePrefixBits, List.drop_left]

/-- For positive denominator `b`, integer ceiling division `ceilDiv a b` equals the real ceiling
`⌈(a : ℝ) / (b : ℝ)⌉₊`. -/
theorem ceilDiv_eq_natCeil {a b : ℕ} (hb : 0 < b) :
    ceilDiv a b = ⌈(a : ℝ) / (b : ℝ)⌉₊ := by
  apply le_antisymm
  · rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hb]
    have hceil : (a : ℝ) / (b : ℝ) ≤ (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : (a : ℝ) ≤ (⌈(a : ℝ) / (b : ℝ)⌉₊ : ℝ) * (b : ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hb)).mp hceil
    have hnat : a ≤ ⌈(a : ℝ) / (b : ℝ)⌉₊ * b := by exact_mod_cast hmul
    rw [Nat.mul_comm] at hnat
    omega
  · rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    have hmul : a ≤ ceilDiv a b * b := by
      have hdiv := Nat.div_add_mod (a + b - 1) b
      have hmod := Nat.mod_lt (a + b - 1) hb
      rw [Nat.mul_comm] at hdiv
      unfold ceilDiv
      omega
    exact_mod_cast hmul

/-- If `ceilDiv a b ≤ k` with `0 < b`, then `a ≤ k * b`. -/
theorem le_mul_of_ceilDiv_le {a b k : ℕ} (hb : 0 < b) (hk : ceilDiv a b ≤ k) :
    a ≤ k * b := by
  have h1 : a ≤ ceilDiv a b * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    unfold ceilDiv
    omega
  exact h1.trans (Nat.mul_le_mul_right b hk)

/-- Every screenshot has pixel distance `0` from itself. -/
theorem modifiedPixelCount_self {w h np : ℕ} (s : Screenshot w h np) :
    modifiedPixelCount s s = 0 := by
  simp [modifiedPixelCount]

/-- Two screenshots differ in `0` pixels if and only if they are identical. -/
theorem modifiedPixelCount_eq_zero_iff {w h np : ℕ} {s₁ s₂ : Screenshot w h np} :
    modifiedPixelCount s₁ s₂ = 0 ↔ s₁ = s₂ := by
  constructor
  · intro hzero
    funext i
    by_contra hne
    have hmem : i ∈ Finset.univ.filter (fun j : Fin (w * h) => s₁ j ≠ s₂ j) := by
      simp [hne]
    have hpos : 0 < modifiedPixelCount s₁ s₂ := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · rintro rfl
    exact modifiedPixelCount_self s₁

/-- If two screenshots agree on all bits from index `m` onward, they differ in at most
`ceilDiv m np` pixels. -/
theorem modifiedPixelCount_le_ceilDiv_of_drop_eq {w h np m : ℕ} (hnp : 0 < np)
    {s₁ s₂ : Screenshot w h np} (hdrop : s₁.toBits.drop m = s₂.toBits.drop m) :
    modifiedPixelCount s₁ s₂ ≤ ceilDiv m np := by
  have hsub : (Finset.univ.filter fun i : Fin (w * h) => s₁ i ≠ s₂ i) ⊆
      Finset.univ.filter fun i : Fin (w * h) => i.val < ceilDiv m np := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hge
    push Not at hge
    have hmle : m ≤ i.val * np := le_mul_of_ceilDiv_le hnp hge
    apply hi
    funext j
    have get_eq (s : Screenshot w h np) :
        s i j = s.toBits.getD (i.val * np + j.val) false := by
      have hrow : BitString.listRow np i.val s.toBits = List.ofFn (s i) := by
        simpa only [Screenshot.toBits] using
          BitString.listRow_flatten_ofFn (fun r : Fin (w * h) => List.ofFn (s r))
            (fun r => by simp) i
      have hget := BitString.getD_listRow (width := np) (row := i.val) (word := s.toBits) j.isLt
      rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hget
      simpa only [j.isLt, ↓reduceDIte, Option.getD_some] using hget
    rw [get_eq s₁, get_eq s₂]
    have hidx : i.val * np + j.val = m + (i.val * np + j.val - m) := by omega
    rw [hidx]
    simp only [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdrop]
  calc
    modifiedPixelCount s₁ s₂
        ≤ (Finset.univ.filter fun i : Fin (w * h) => i.val < ceilDiv m np).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range (ceilDiv m np)).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin (w * h) => i.val) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa only [Finset.mem_coe, Finset.mem_range] using hi
      · intro i _ j _ hval
        exact Fin.ext hval
    _ = ceilDiv m np := Finset.card_range _

/-- Overwriting the first `tag.length` bits of a screenshot modifies at most `⌈tag.length / n_p⌉`
pixels (`ceilDiv tag.length np`). -/
theorem modifiedPixelCount_overwritePrefix_le {w h np : ℕ} (hnp : 0 < np)
    {tag : List Bool} (s : Screenshot w h np) (htag : tag.length ≤ screenshotBitLength w h np) :
    modifiedPixelCount s (overwritePrefix w h np tag s) ≤ ceilDiv tag.length np := by
  apply modifiedPixelCount_le_ceilDiv_of_drop_eq hnp
  exact (Screenshot.drop_toBits_overwritePrefix s htag).symm

/-- Real-ceiling form of `modifiedPixelCount_overwritePrefix_le`: at most
`⌈(tag.length : ℝ) / np⌉₊` pixels are modified. -/
theorem modifiedPixelCount_overwritePrefix_le_ceil {w h np : ℕ} (hnp : 0 < np)
    {tag : List Bool} (s : Screenshot w h np) (htag : tag.length ≤ screenshotBitLength w h np) :
    modifiedPixelCount s (overwritePrefix w h np tag s) ≤ ⌈(tag.length : ℝ) / (np : ℝ)⌉₊ := by
  rw [← ceilDiv_eq_natCeil hnp]
  exact modifiedPixelCount_overwritePrefix_le hnp s htag

/-! ### Asymptotic Screen Geometry -/

/-- Asymptotic screen-dimension schedule `(w(λ), h(λ), n_p(λ))` indexed by security parameter `λ`
(`main.tex:115`). -/
@[ext]
structure ScreenGeometry where
  /-- Screen width `w(λ)` in pixels. -/
  width : ℕ → ℕ
  /-- Screen height `h(λ)` in pixels. -/
  height : ℕ → ℕ
  /-- Pixel depth `n_p(λ)` in bits per pixel. -/
  pixelDepth : ℕ → ℕ
  /-- The width schedule is computable in unary polynomial time. -/
  width_polyTime : ComputableInPolyTime width encUnary encUnary
  /-- The height schedule is computable in unary polynomial time. -/
  height_polyTime : ComputableInPolyTime height encUnary encUnary
  /-- The pixel-depth schedule is computable in unary polynomial time. -/
  pixelDepth_polyTime : ComputableInPolyTime pixelDepth encUnary encUnary

/-- Total bit length `w(λ) * h(λ) * n_p(λ)` of a screenshot at security parameter `λ`. -/
@[expose]
def ScreenGeometry.totalBits (geom : ScreenGeometry) (lam : ℕ) : ℕ :=
  screenshotBitLength (geom.width lam) (geom.height lam) (geom.pixelDepth lam)

/-- Tag capacity condition for a screen geometry: every pixel has positive depth `n_p(λ) > 0`
and every screenshot holds at least `λ` bits (`λ ≤ w(λ) * h(λ) * n_p(λ)`, equivalently
`⌈λ / n_p(λ)⌉ ≤ w(λ) * h(λ)`). -/
def ScreenGeometry.HasTagCapacity (geom : ScreenGeometry) : Prop :=
  (∀ lam, 0 < geom.pixelDepth lam) ∧ (∀ lam, lam ≤ geom.totalBits lam)

/-- Positive pixel depth projection from `HasTagCapacity`. -/
theorem ScreenGeometry.HasTagCapacity.pixelDepth_pos {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (lam : ℕ) : 0 < geom.pixelDepth lam :=
  hcap.1 lam

/-- Screenshot bit-capacity projection from `HasTagCapacity`. -/
theorem ScreenGeometry.HasTagCapacity.lam_le_totalBits {geom : ScreenGeometry}
    (hcap : geom.HasTagCapacity) (lam : ℕ) : lam ≤ geom.totalBits lam :=
  hcap.2 lam

/-- Equivalence characterizing `ScreenGeometry.HasTagCapacity`. -/
theorem ScreenGeometry.hasTagCapacity_iff (geom : ScreenGeometry) :
    geom.HasTagCapacity ↔ (∀ lam, 0 < geom.pixelDepth lam) ∧ (∀ lam, lam ≤ geom.totalBits lam) :=
  Iff.rfl

/-- Total screenshot bit length `w(λ) * h(λ) * n_p(λ)` is computable in unary polynomial time. -/
theorem ScreenGeometry.computableInPolyTime_totalBits (geom : ScreenGeometry) :
    ComputableInPolyTime geom.totalBits encUnary encUnary := by
  have hw := geom.width_polyTime
  have hh := geom.height_polyTime
  have hnp := geom.pixelDepth_polyTime
  polytime [ScreenGeometry.totalBits, screenshotBitLength]

/-- Equation lemma expressing `geom.totalBits lam` as `geom.width lam * geom.height lam *
geom.pixelDepth lam`. -/
theorem ScreenGeometry.totalBits_eq (geom : ScreenGeometry) (lam : ℕ) :
    geom.totalBits lam = geom.width lam * geom.height lam * geom.pixelDepth lam := by rfl

/-- Flattened bit length of a screenshot on screen geometry `geom` at parameter `lam`. -/
theorem Screenshot.length_toBits_geom (geom : ScreenGeometry) (lam : ℕ)
    (s : Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam)) :
    s.toBits.length = geom.totalBits lam :=
  Screenshot.length_toBits s

/-- Flattening `Screenshot.ofBits` on a `geom.totalBits lam`-bit list recovers the list. -/
theorem Screenshot.toBits_ofBits_geom (geom : ScreenGeometry) (lam : ℕ) {bs : List Bool}
    (hbs : bs.length = geom.totalBits lam) :
    (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) bs).toBits = bs :=
  Screenshot.toBits_ofBits hbs

/-- Flattening `Screenshot.ofBits` on an arbitrary bit list equals padding and truncating to
`geom.totalBits lam`. -/
theorem Screenshot.toBits_ofBits_eq_pad_geom (geom : ScreenGeometry) (lam : ℕ) (bs : List Bool) :
    (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) bs).toBits =
      (bs ++ List.replicate (geom.totalBits lam) false).take (geom.totalBits lam) :=
  Screenshot.toBits_ofBits_eq_pad (geom.width lam) (geom.height lam) (geom.pixelDepth lam) bs

/-! ### Encodings for Game Transitions and Verifiers -/

/-- Canonical input encoding for a plain video game transition `(λ, t_s, t, σ_t, k_t)`. -/
abbrev encGameTransition : ℕ × ℕ × ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encNat (encPair encNat (encPair encBits encBits)))

/-- Canonical input encoding for a keyed video game transition `(λ, sk, t_s, t, σ_t, k_t)`. -/
abbrev encKeyedTransition : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encNat (encPair encNat (encPair encBits encBits))))

/-- Canonical input encoding for a speedrun verifier `(λ, vk, t, s_bits)`. -/
abbrev encVerifyInput : ℕ × List Bool × ℕ × List Bool ↪ List Bool :=
  encPair encUnary (encPair encBits (encPair encNat encBits))

/-- Canonical encoding for a thick-client oracle query `(t_s, t, σ_t, k_t)` (`main.tex:155`). -/
abbrev encThickQuery : ℕ × ℕ × List Bool × List Bool ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encBits encBits))

/-- Decode a thick-client oracle query word into `(t_s, t, σ_t, k_t)`. -/
def decodeThickQuery (w : List Bool) : ℕ × ℕ × List Bool × List Bool :=
  let ts := BitString.binaryValue (unframe w).reverse
  let r₁ := dropFrame w
  let tau := BitString.binaryValue (unframe r₁).reverse
  let r₂ := dropFrame r₁
  (ts, tau, unframe r₂, dropFrame r₂)

/-- Exact encoded bit length of `encKeyedTransition`. -/
theorem length_encKeyedTransition (lam : ℕ) (sk : List Bool) (ts tau : ℕ) (state key : List Bool) :
    (encKeyedTransition (lam, sk, ts, tau, state, key)).length =
      2 * lam + 1 + (2 * sk.length + 1 +
        (2 * (encNat ts).length + 1 +
          (2 * (encNat tau).length + 1 + (2 * state.length + 1 + key.length)))) := by
  simp only [encKeyedTransition, length_encPair, encUnary_apply, List.length_replicate,
    encBits_apply]

/-- `encThickQuery` is computable in polynomial time in its four components. -/
theorem computableInPolyTime_encThickQuery {α : Type} {encIn : α ↪ List Bool}
    {ts tau : α → ℕ} {state key : α → List Bool}
    (hts : ComputableInPolyTime ts encIn encNat)
    (htau : ComputableInPolyTime tau encIn encNat)
    (hstate : ComputableInPolyTime state encIn encBits)
    (hkey : ComputableInPolyTime key encIn encBits) :
    ComputableInPolyTime (fun a => encThickQuery (ts a, tau a, state a, key a)) encIn encBits := by
  have h1 : ComputableInPolyTime (fun a => frame (encNat (ts a))) encIn encBits :=
    (ComputableInPolyTime.bitsFrame encNat).comp hts
  have h2 : ComputableInPolyTime (fun a => frame (encNat (tau a))) encIn encBits :=
    (ComputableInPolyTime.bitsFrame encNat).comp htau
  have h3 : ComputableInPolyTime (fun a => frame (state a)) encIn encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp hstate
  simpa only [encThickQuery, encPair_apply, encBits_apply] using
    h1.bitsAppend (h2.bitsAppend (h3.bitsAppend hkey))

/-- Round-trip decoding of an encoded thick-client query word. -/
theorem decodeThickQuery_encThickQuery (ts tau : ℕ) (state key : List Bool) :
    decodeThickQuery (encThickQuery (ts, tau, state, key)) = (ts, tau, state, key) := by
  simp only [decodeThickQuery, encThickQuery, encPair_apply, encNat_apply, encBits_apply,
    unframe_frame_append, dropFrame_frame_append, BitString.binaryValue_reverse_bits]

/-! ### Definition 1: Video Game (`main.tex:117-122`) -/

/-- **Definition 1 (`main.tex:117-122`)**: A PPT interactive video game `G`.
It initializes a starting state `σ₀ ← initState λ`, maintains a polynomial-time system clock
`t_s = systemTime λ t`, and advances state via a PPT transition function
`σ_{t+1} ← transition λ t_s t σ_t k_t`. -/
structure VideoGame where
  /-- PPT initial-state sampler `σ₀` at security parameter `λ`. -/
  initState : ℕ → ProbComp (List Bool)
  /-- PPT transition function `T(λ; t_s, t, σ_t, k_t) ↦ σ_{t+1}`. -/
  transition : ℕ → ℕ → ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic polynomial-time system clock `t_s = systemTime λ t`. -/
  systemTime : ℕ → ℕ → ℕ
  /-- Initial-state sampling is uniformly strict PPT in unary `λ`. -/
  initState_ppt : IsPPTOn encUnary encBits initState
  /-- State transition is uniformly strict PPT in `(λ, t_s, t, σ_t, k_t)`. -/
  transition_ppt : IsPPTOn encGameTransition encBits
    (fun x => transition x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  /-- System clock is computable in polynomial time in `(λ, t)`. -/
  systemTime_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => systemTime p.1 p.2)
    (encPair encUnary encNat) encNat

/-- Interactively advance a `VideoGame` from logical time `tau` and state `state` through a
list of keystrokes, returning the terminal state. -/
def VideoGame.runFrom (G : VideoGame) (lam : ℕ) :
    ℕ → List Bool → List (List Bool) → ProbComp (List Bool)
  | _, state, [] => pure state
  | tau, state, k :: ks => do
    let next ← G.transition lam (G.systemTime lam tau) tau state k
    G.runFrom lam (tau + 1) next ks

/-- Interactively execute `G` from `initState lam` on keystroke sequence `keys`, returning the
terminal state `σ_n` (`n = keys.length`). -/
def VideoGame.run (G : VideoGame) (lam : ℕ) (keys : List (List Bool)) : ProbComp (List Bool) := do
  let init ← G.initState lam
  G.runFrom lam 0 init keys

/-- Interactively advance `G` from logical time `tau` and state `state`, returning the full
trajectory `[σ_tau, ..., σ_{tau + keys.length}]` (`main.tex:118`). -/
def VideoGame.runTraceFrom (G : VideoGame) (lam : ℕ) :
    ℕ → List Bool → List (List Bool) → ProbComp (List (List Bool))
  | _, state, [] => pure [state]
  | tau, state, k :: ks => do
    let next ← G.transition lam (G.systemTime lam tau) tau state k
    let rest ← G.runTraceFrom lam (tau + 1) next ks
    return state :: rest

/-- Execute `G` on keystroke sequence `keys`, outputting the full sequence of states
`[σ₀, …, σ_n]` (`main.tex:118`). -/
def VideoGame.runTrace (G : VideoGame) (lam : ℕ) (keys : List (List Bool)) :
    ProbComp (List (List Bool)) := do
  let init ← G.initState lam
  G.runTraceFrom lam 0 init keys

/-- A PPT video game that may depend on secret key material `sk` embedded in the game binary
(`main.tex:196`). Any plain `VideoGame` embeds via `VideoGame.toKeyed` by ignoring `sk`. -/
structure KeyedVideoGame where
  /-- PPT initial-state sampler `σ₀` given security parameter `λ` and embedded binary key `sk`. -/
  initState : ℕ → List Bool → ProbComp (List Bool)
  /-- PPT transition function `T(λ, sk; t_s, t, σ_t, k_t) ↦ σ_{t+1}`. -/
  transition : ℕ → List Bool → ℕ → ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministic polynomial-time system clock `t_s = systemTime λ t`. -/
  systemTime : ℕ → ℕ → ℕ
  /-- Initial-state sampling is uniformly strict PPT in `(λ, sk)`. -/
  initState_ppt : IsPPTOn (encPair encUnary encBits) encBits (fun p => initState p.1 p.2)
  /-- State transition is uniformly strict PPT in `(λ, sk, t_s, t, σ_t, k_t)`. -/
  transition_ppt : IsPPTOn encKeyedTransition encBits
    (fun x => transition x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
  /-- System clock is computable in polynomial time in `(λ, t)`. -/
  systemTime_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ => systemTime p.1 p.2)
    (encPair encUnary encNat) encNat

/-- Lift an unkeyed `VideoGame` to a `KeyedVideoGame` that ignores the embedded key `sk`. -/
def VideoGame.toKeyed (G : VideoGame) : KeyedVideoGame where
  initState lam _ := G.initState lam
  transition lam _ ts tau state key := G.transition lam ts tau state key
  systemTime := G.systemTime
  initState_ppt := G.initState_ppt.preprocess (ComputableInPolyTime.fst encUnary encBits)
  transition_ppt := by
    have hproj : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × ℕ × List Bool × List Bool =>
          (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2))
        encKeyedTransition encGameTransition := by
      polytime
    exact G.transition_ppt.preprocess hproj
  systemTime_polyTime := G.systemTime_polyTime

/-- Equation lemma for `VideoGame.toKeyed` initial state. -/
@[simp]
theorem VideoGame.toKeyed_initState (G : VideoGame) (lam : ℕ) (sk : List Bool) :
    G.toKeyed.initState lam sk = G.initState lam := by rfl

/-- Equation lemma for `VideoGame.toKeyed` transition function. -/
@[simp]
theorem VideoGame.toKeyed_transition (G : VideoGame) (lam : ℕ) (sk : List Bool)
    (ts tau : ℕ) (state key : List Bool) :
    G.toKeyed.transition lam sk ts tau state key = G.transition lam ts tau state key := by rfl

/-- Equation lemma for `VideoGame.toKeyed` system clock. -/
@[simp]
theorem VideoGame.toKeyed_systemTime (G : VideoGame) (lam t : ℕ) :
    G.toKeyed.systemTime lam t = G.systemTime lam t := by rfl

/-- Advance a `KeyedVideoGame` from logical time `tau` and state `state` through `keys`,
returning the terminal state. -/
def KeyedVideoGame.runFrom (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool) :
    ℕ → List Bool → List (List Bool) → ProbComp (List Bool)
  | _, state, [] => pure state
  | tau, state, k :: ks => do
    let next ← G.transition lam sk (G.systemTime lam tau) tau state k
    G.runFrom lam sk (tau + 1) next ks

/-- Base equation for `KeyedVideoGame.runFrom` on an empty keystroke list. -/
@[simp]
theorem KeyedVideoGame.runFrom_nil (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (tau : ℕ) (state : List Bool) :
    G.runFrom lam sk tau state [] = pure state := by rfl

/-- Step equation for `KeyedVideoGame.runFrom` on a cons keystroke list. -/
@[simp]
theorem KeyedVideoGame.runFrom_cons (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (tau : ℕ) (state k : List Bool) (ks : List (List Bool)) :
    G.runFrom lam sk tau state (k :: ks) =
      (do
        let next ← G.transition lam sk (G.systemTime lam tau) tau state k
        G.runFrom lam sk (tau + 1) next ks) := by rfl

/-- Execute a `KeyedVideoGame` from `initState lam sk` through `keys`, returning the terminal
state `σ_n` (`n = keys.length`). -/
def KeyedVideoGame.run (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (keys : List (List Bool)) : ProbComp (List Bool) := do
  let init ← G.initState lam sk
  G.runFrom lam sk 0 init keys

/-- Unfolding characterization of `KeyedVideoGame.run`. -/
theorem KeyedVideoGame.run_eq (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (keys : List (List Bool)) :
    G.run lam sk keys = (do let init ← G.initState lam sk; G.runFrom lam sk 0 init keys) := by rfl

/-- Advance a `KeyedVideoGame` from logical time `tau` and state `state`, returning the full
trajectory `[σ_tau, ..., σ_{tau + keys.length}]`. -/
def KeyedVideoGame.runTraceFrom (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool) :
    ℕ → List Bool → List (List Bool) → ProbComp (List (List Bool))
  | _, state, [] => pure [state]
  | tau, state, k :: ks => do
    let next ← G.transition lam sk (G.systemTime lam tau) tau state k
    let rest ← G.runTraceFrom lam sk (tau + 1) next ks
    return state :: rest

/-- Base equation for `KeyedVideoGame.runTraceFrom` on an empty keystroke list. -/
@[simp]
theorem KeyedVideoGame.runTraceFrom_nil (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (tau : ℕ) (state : List Bool) :
    G.runTraceFrom lam sk tau state [] = pure [state] := by rfl

/-- Step equation for `KeyedVideoGame.runTraceFrom` on a cons keystroke list. -/
@[simp]
theorem KeyedVideoGame.runTraceFrom_cons (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (tau : ℕ) (state k : List Bool) (ks : List (List Bool)) :
    G.runTraceFrom lam sk tau state (k :: ks) =
      (do
        let next ← G.transition lam sk (G.systemTime lam tau) tau state k
        let rest ← G.runTraceFrom lam sk (tau + 1) next ks
        return state :: rest) := by rfl

/-- Execute a `KeyedVideoGame` on `keys`, returning the full sequence of states
`[σ₀, …, σ_n]`. -/
def KeyedVideoGame.runTrace (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (keys : List (List Bool)) : ProbComp (List (List Bool)) := do
  let init ← G.initState lam sk
  G.runTraceFrom lam sk 0 init keys

/-- Unfolding characterization of `KeyedVideoGame.runTrace`. -/
theorem KeyedVideoGame.runTrace_eq (G : KeyedVideoGame) (lam : ℕ) (sk : List Bool)
    (keys : List (List Bool)) :
    G.runTrace lam sk keys =
      (do let init ← G.initState lam sk; G.runTraceFrom lam sk 0 init keys) := by rfl

/-! ### Definition 2: Speedrun Construction (`main.tex:177-181`) -/

/-- **Definition 2 (`main.tex:177-181`)**: A speedrun construction `C = (G, V, f)` over a screen
geometry `geom`, consisting of a setup key generator `keyGen` producing `(vk, sk)`, a keyed PPT
video game `G`, a deterministic polynomial-time screenshotting function `f : Σ → P^{wh}`, and a
deterministic polynomial-time verifier `V` checking `(λ, vk, t, s*)`. -/
structure SpeedrunConstruction (geom : ScreenGeometry) where
  /-- PPT key-generation algorithm producing `(vk, sk)` (for unkeyed games, `pure ([], [])`). -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- The underlying PPT video game `G`. -/
  game : KeyedVideoGame
  /-- Deterministic screenshotting function `f : Σ → P^{wh}` at security parameter `λ`. -/
  screenshot : (lam : ℕ) → List Bool →
    Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam)
  /-- Deterministic verifier `V` deciding whether screenshot `s*` is valid at frame `t`. -/
  verify : (lam : ℕ) → List Bool → ℕ →
    Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool
  /-- Key generation is uniformly strict PPT in unary `λ`. -/
  keyGen_ppt : IsPPTOn encUnary (encPair encBits encBits) keyGen
  /-- Flattened screenshotting `(λ, σ) ↦ (f λ σ).toBits` is computable in polynomial time. -/
  screenshot_polyTime : ComputableInPolyTime
    (fun p : ℕ × List Bool => (screenshot p.1 p.2).toBits)
    (encPair encUnary encBits) encBits
  /-- Verification `(λ, vk, t, s_bits) ↦ V λ vk t (ofBits s_bits)` is polynomial-time. -/
  verify_polyTime : ComputableInPolyTime
    (fun x : ℕ × List Bool × ℕ × List Bool =>
      verify x.1 x.2.1 x.2.2.1
        (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2.2))
    encVerifyInput encBool

/-- Construct an unkeyed `SpeedrunConstruction` directly from a plain `(G, V, f)` triple
(`main.tex:177`). -/
def SpeedrunConstruction.ofUnkeyed {geom : ScreenGeometry} (G : VideoGame)
    (f : (lam : ℕ) → List Bool →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam))
    (V : (lam : ℕ) → ℕ →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool)
    (hf : ComputableInPolyTime (fun p : ℕ × List Bool => (f p.1 p.2).toBits)
      (encPair encUnary encBits) encBits)
    (hV : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool =>
        V x.1 x.2.1
          (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2))
      (encPair encUnary (encPair encNat encBits)) encBool) :
    SpeedrunConstruction geom where
  keyGen _ := pure ([], [])
  game := G.toKeyed
  screenshot := f
  verify lam _ t s := V lam t s
  keyGen_ppt := (ComputableInPolyTime.const (encIn := encUnary)
    (encOut := encPair encBits encBits) ([], [])).isPPTOn
  screenshot_polyTime := hf
  verify_polyTime := by
    have hproj : ComputableInPolyTime
        (fun x : ℕ × List Bool × ℕ × List Bool => (x.1, x.2.2.1, x.2.2.2))
        encVerifyInput (encPair encUnary (encPair encNat encBits)) := by
      polytime
    exact hV.comp hproj

/-- Honest-playthrough completeness of a speedrun construction: for every security parameter `λ`,
every supported key pair `(vk, sk)`, every keystroke sequence `keys`, and every terminal state
`σ_t` reached at logical time `t = keys.length`, the verifier accepts `f λ σ_t`. -/
def SpeedrunConstruction.IsComplete {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) : Prop :=
  ∀ (lam : ℕ) (vk sk : List Bool), (vk, sk) ∈ (ProbComp.eval (C.keyGen lam)).support →
    ∀ (keys : List (List Bool)) (state : List Bool),
      state ∈ (ProbComp.eval (C.game.run lam sk keys)).support →
      C.verify lam vk keys.length (C.screenshot lam state) = true

/-- Characterization of `SpeedrunConstruction.IsComplete`. -/
theorem SpeedrunConstruction.isComplete_iff {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) :
    C.IsComplete ↔
      ∀ (lam : ℕ) (vk sk : List Bool), (vk, sk) ∈ (ProbComp.eval (C.keyGen lam)).support →
        ∀ (keys : List (List Bool)) (state : List Bool),
          state ∈ (ProbComp.eval (C.game.run lam sk keys)).support →
          C.verify lam vk keys.length (C.screenshot lam state) = true :=
  Iff.rfl

/-- Projection lemma for `SpeedrunConstruction.ofUnkeyed` key generation. -/
@[simp]
theorem SpeedrunConstruction.ofUnkeyed_keyGen {geom : ScreenGeometry} (G : VideoGame)
    (f : (lam : ℕ) → List Bool →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam))
    (V : (lam : ℕ) → ℕ →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool)
    (hf : ComputableInPolyTime (fun p : ℕ × List Bool => (f p.1 p.2).toBits)
      (encPair encUnary encBits) encBits)
    (hV : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool =>
        V x.1 x.2.1
          (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2))
      (encPair encUnary (encPair encNat encBits)) encBool) (lam : ℕ) :
    (SpeedrunConstruction.ofUnkeyed G f V hf hV).keyGen lam = pure ([], []) := by rfl

/-- Projection lemma for `SpeedrunConstruction.ofUnkeyed` game. -/
@[simp]
theorem SpeedrunConstruction.ofUnkeyed_game {geom : ScreenGeometry} (G : VideoGame)
    (f : (lam : ℕ) → List Bool →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam))
    (V : (lam : ℕ) → ℕ →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool)
    (hf : ComputableInPolyTime (fun p : ℕ × List Bool => (f p.1 p.2).toBits)
      (encPair encUnary encBits) encBits)
    (hV : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool =>
        V x.1 x.2.1
          (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2))
      (encPair encUnary (encPair encNat encBits)) encBool) :
    (SpeedrunConstruction.ofUnkeyed G f V hf hV).game = G.toKeyed := by rfl

/-- Projection lemma for `SpeedrunConstruction.ofUnkeyed` screenshotting function. -/
@[simp]
theorem SpeedrunConstruction.ofUnkeyed_screenshot {geom : ScreenGeometry} (G : VideoGame)
    (f : (lam : ℕ) → List Bool →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam))
    (V : (lam : ℕ) → ℕ →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool)
    (hf : ComputableInPolyTime (fun p : ℕ × List Bool => (f p.1 p.2).toBits)
      (encPair encUnary encBits) encBits)
    (hV : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool =>
        V x.1 x.2.1
          (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2))
      (encPair encUnary (encPair encNat encBits)) encBool) (lam : ℕ) (state : List Bool) :
    (SpeedrunConstruction.ofUnkeyed G f V hf hV).screenshot lam state = f lam state := by rfl

/-- Projection lemma for `SpeedrunConstruction.ofUnkeyed` verifier. -/
@[simp]
theorem SpeedrunConstruction.ofUnkeyed_verify {geom : ScreenGeometry} (G : VideoGame)
    (f : (lam : ℕ) → List Bool →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam))
    (V : (lam : ℕ) → ℕ →
      Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam) → Bool)
    (hf : ComputableInPolyTime (fun p : ℕ × List Bool => (f p.1 p.2).toBits)
      (encPair encUnary encBits) encBits)
    (hV : ComputableInPolyTime
      (fun x : ℕ × ℕ × List Bool =>
        V x.1 x.2.1
          (Screenshot.ofBits (geom.width x.1) (geom.height x.1) (geom.pixelDepth x.1) x.2.2))
      (encPair encUnary (encPair encNat encBits)) encBool) (lam : ℕ) (vk : List Bool) (t : ℕ)
    (s : Screenshot (geom.width lam) (geom.height lam) (geom.pixelDepth lam)) :
    (SpeedrunConstruction.ofUnkeyed G f V hf hV).verify lam vk t s = V lam t s := by rfl

/-! ### Game Execution Oracles and Security Games (`main.tex:155-181`) -/

/-- A thin-client adversary receives the unary security parameter `λ` and initial frame `s₀`,
interacts with the thin-client oracle `𝒪₁`, and outputs a challenge screenshot bit-string `s*`. -/
abbrev ThinClientAdversary : Type := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- A thick-client adversary receives the unary security parameter `λ` and initial internal state
`σ₀`, interacts with the thick-client oracle `𝒪₂`, and outputs a challenge screenshot bit-string
`s*`. -/
abbrev ThickClientAdversary : Type := ℕ → List Bool → WordOracleComp Unit (List Bool)

/-- **Thin client oracle `𝒪₁` (`main.tex:155`)**: holds the server's internal logical time `τ`
and game state `σ_τ`. On a keystroke query `k`, while `τ < t`, it advances `σ_{τ+1} ← T(t_s, τ,
σ_τ, k)` using the server clock `t_s` and returns only the rendered screenshot `f(σ_{τ+1})`. Once
`τ ≥ t`, it returns `[]` without changing state. -/
def thinClientOracle {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (lam : ℕ) (sk : List Bool) (t : ℕ) (request : Unit × List Bool) :
    StateT (ℕ × List Bool) ProbComp (List Bool) :=
  fun (tau, state) =>
    if tau < t then do
      let nextState ← C.game.transition lam sk (C.game.systemTime lam tau) tau state request.2
      let shot := (C.screenshot lam nextState).toBits
      return (shot, (tau + 1, nextState))
    else
      return ([], (tau, state))

/-- **`ThinClientGame(𝒜, G, V, t, λ)` (`main.tex:159-164`)**:
1. Sample `(vk, sk) ← C.keyGen λ` and `σ₀ ← G.initState λ sk`; `𝒜` plays `G` using `𝒪₁` up to game
   time `t` to obtain screenshot `s_t`.
2. `𝒜` outputs a challenge screenshot `s*`.
3. Return `true` (`1`) iff `s*` has valid screenshot length, `V` accepts `s*` at frame `t`, and
   either `𝒜` did not reach frame `t` or `s* ≠ s_t`. -/
def thinClientGame {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (adversary : ThinClientAdversary) (t lam : ℕ) : ProbComp Bool := do
  let keys ← C.keyGen lam
  let init ← C.game.initState lam keys.2
  let initShot := (C.screenshot lam init).toBits
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (thinClientOracle C lam keys.2 t))
    (adversary lam initShot)).run (0, init)
  let (challenge, (tau, finalState)) := out
  let honestShot := (C.screenshot lam finalState).toBits
  return (challenge.length == geom.totalBits lam) &&
    C.verify lam keys.1 t
      (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) challenge) &&
    (decide (tau < t) || (challenge != honestShot))

/-- **Thick client oracle `𝒪₂` (`main.tex:155`)**: decodes adversary-chosen `(t_s, τ, σ, k)` from
the query word, evaluates `σ' ← T(λ, sk; t_s, τ, σ, k)`, returns the full internal state `σ'` to
the adversary, and updates the tracked game state. -/
def thickClientOracle {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (lam : ℕ) (sk : List Bool) (request : Unit × List Bool) :
    StateT (List Bool) ProbComp (List Bool) :=
  fun _ => do
    let (ts, tau, state, key) := decodeThickQuery request.2
    let nextState ← C.game.transition lam sk ts tau state key
    return (nextState, nextState)

/-- **`ThickClientGame(𝒜, G, V, t, λ)` (`main.tex:168-173`)**:
1. Sample `(vk, sk) ← C.keyGen λ` and `σ₀ ← G.initState λ sk`; `𝒜` plays `G` using `𝒪₂` to obtain
   state `σ_t`.
2. `𝒜` outputs a challenge screenshot `s*`.
3. Return `true` (`1`) iff `s*` has valid screenshot length, `V` accepts `s*` at frame `t`, and
   `s* ≠ f(σ_t)`. -/
def thickClientGame {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (adversary : ThickClientAdversary) (t lam : ℕ) : ProbComp Bool := do
  let keys ← C.keyGen lam
  let init ← C.game.initState lam keys.2
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (thickClientOracle C lam keys.2))
    (adversary lam init)).run init
  let (challenge, finalState) := out
  let honestShot := (C.screenshot lam finalState).toBits
  return (challenge.length == geom.totalBits lam) &&
    C.verify lam keys.1 t
      (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) challenge) &&
    (challenge != honestShot)

/-- **Definition 2 (`main.tex:177-181`)**: `(t, ε)`-security of `C` under `ThinClientGame`
against all uniform oracle-PPT adversaries `𝒜`:
`Pr[ThinClientGame(𝒜, G, V, t, λ) = 1] ≤ ε(λ)`. -/
def SpeedrunConstruction.IsThinClientSecure {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ (adversary : ThinClientAdversary), IsOraclePPT encBits adversary →
    ∀ lam, Game.succProbability (ProbComp.eval (thinClientGame C adversary t lam)) ≤ ε lam

/-- **Definition 2 (`main.tex:177-181`)**: `(t, ε)`-security of `C` under `ThickClientGame`
against all uniform oracle-PPT adversaries `𝒜`:
`Pr[ThickClientGame(𝒜, G, V, t, λ) = 1] ≤ ε(λ)`. -/
def SpeedrunConstruction.IsThickClientSecure {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) (ε : ℕ → ℝ≥0) : Prop :=
  ∀ (adversary : ThickClientAdversary), IsOraclePPT encBits adversary →
    ∀ lam, Game.succProbability (ProbComp.eval (thickClientGame C adversary t lam)) ≤ ε lam

/-- **Definition 2 / Theorem 1 (`main.tex:177-192`)**: Asymptotic `(t, negl)`-security of `C`
under `ThinClientGame`: every uniform oracle-PPT adversary wins with probability negligible in
`λ`. -/
def SpeedrunConstruction.IsThinClientNegligiblySecure {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) : Prop :=
  ∀ (adversary : ThinClientAdversary), IsOraclePPT encBits adversary →
    Negligible fun lam => Game.succProbability (ProbComp.eval (thinClientGame C adversary t lam))

/-- Asymptotic `(t, negl)`-security of `C` under `ThickClientGame`: every uniform oracle-PPT
adversary wins with probability negligible in `λ`. -/
def SpeedrunConstruction.IsThickClientNegligiblySecure {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) : Prop :=
  ∀ (adversary : ThickClientAdversary), IsOraclePPT encBits adversary →
    Negligible fun lam => Game.succProbability (ProbComp.eval (thickClientGame C adversary t lam))

/-- Step characterization of `thinClientOracle`. -/
theorem thinClientOracle_apply {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (lam : ℕ) (sk : List Bool) (t : ℕ) (request : Unit × List Bool)
    (tau : ℕ) (state : List Bool) :
    thinClientOracle C lam sk t request (tau, state) =
      if tau < t then do
        let nextState ← C.game.transition lam sk (C.game.systemTime lam tau) tau state request.2
        let shot := (C.screenshot lam nextState).toBits
        return (shot, (tau + 1, nextState))
      else
        return ([], (tau, state)) := by rfl

/-- Unfolding characterization of `thinClientGame`. -/
theorem thinClientGame_eq {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (adversary : ThinClientAdversary) (t lam : ℕ) :
    thinClientGame C adversary t lam =
      (do
        let keys ← C.keyGen lam
        let init ← C.game.initState lam keys.2
        let initShot := (C.screenshot lam init).toBits
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (thinClientOracle C lam keys.2 t))
          (adversary lam initShot)).run (0, init)
        let (challenge, (tau, finalState)) := out
        let honestShot := (C.screenshot lam finalState).toBits
        return (challenge.length == geom.totalBits lam) &&
          C.verify lam keys.1 t
            (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) challenge)
          && (decide (tau < t) || (challenge != honestShot))) := by rfl

/-- Step characterization of `thickClientOracle`. -/
theorem thickClientOracle_apply {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (lam : ℕ) (sk : List Bool) (request : Unit × List Bool) (state : List Bool) :
    thickClientOracle C lam sk request state =
      (do
        let (ts, tau, st, key) := decodeThickQuery request.2
        let nextState ← C.game.transition lam sk ts tau st key
        return (nextState, nextState)) := by rfl

/-- Unfolding characterization of `thickClientGame`. -/
theorem thickClientGame_eq {geom : ScreenGeometry} (C : SpeedrunConstruction geom)
    (adversary : ThickClientAdversary) (t lam : ℕ) :
    thickClientGame C adversary t lam =
      (do
        let keys ← C.keyGen lam
        let init ← C.game.initState lam keys.2
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (thickClientOracle C lam keys.2))
          (adversary lam init)).run init
        let (challenge, finalState) := out
        let honestShot := (C.screenshot lam finalState).toBits
        return (challenge.length == geom.totalBits lam) &&
          C.verify lam keys.1 t
            (Screenshot.ofBits (geom.width lam) (geom.height lam) (geom.pixelDepth lam) challenge)
          && (challenge != honestShot)) := by rfl

/-- Characterization of `SpeedrunConstruction.IsThinClientSecure`. -/
theorem SpeedrunConstruction.isThinClientSecure_iff {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) (ε : ℕ → ℝ≥0) :
    C.IsThinClientSecure t ε ↔
      ∀ (adversary : ThinClientAdversary), IsOraclePPT encBits adversary →
        ∀ lam, Game.succProbability (ProbComp.eval (thinClientGame C adversary t lam)) ≤
          ε lam := Iff.rfl

/-- Characterization of `SpeedrunConstruction.IsThickClientSecure`. -/
theorem SpeedrunConstruction.isThickClientSecure_iff {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) (ε : ℕ → ℝ≥0) :
    C.IsThickClientSecure t ε ↔
      ∀ (adversary : ThickClientAdversary), IsOraclePPT encBits adversary →
        ∀ lam, Game.succProbability (ProbComp.eval (thickClientGame C adversary t lam)) ≤
          ε lam := Iff.rfl

/-- Characterization of `SpeedrunConstruction.IsThinClientNegligiblySecure`. -/
theorem SpeedrunConstruction.isThinClientNegligiblySecure_iff {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) :
    C.IsThinClientNegligiblySecure t ↔
      ∀ (adversary : ThinClientAdversary), IsOraclePPT encBits adversary →
        Negligible fun lam =>
          Game.succProbability (ProbComp.eval (thinClientGame C adversary t lam)) := Iff.rfl

/-- Characterization of `SpeedrunConstruction.IsThickClientNegligiblySecure`. -/
theorem SpeedrunConstruction.isThickClientNegligiblySecure_iff {geom : ScreenGeometry}
    (C : SpeedrunConstruction geom) (t : ℕ) :
    C.IsThickClientNegligiblySecure t ↔
      ∀ (adversary : ThickClientAdversary), IsOraclePPT encBits adversary →
        Negligible fun lam =>
          Game.succProbability (ProbComp.eval (thickClientGame C adversary t lam)) := Iff.rfl

/-- Every `(t, ε)`-secure construction with negligible `ε` is `(t, negl)`-secure under
`ThinClientGame`. -/
theorem SpeedrunConstruction.IsThinClientSecure.negligiblySecure {geom : ScreenGeometry}
    {C : SpeedrunConstruction geom} {t : ℕ} {ε : ℕ → ℝ≥0}
    (hsec : C.IsThinClientSecure t ε) (hneg : Negligible ε) :
    C.IsThinClientNegligiblySecure t :=
  fun adversary hadv => negligible_of_le hneg (hsec adversary hadv)

/-- Every `(t, ε)`-secure construction with negligible `ε` is `(t, negl)`-secure under
`ThickClientGame`. -/
theorem SpeedrunConstruction.IsThickClientSecure.negligiblySecure {geom : ScreenGeometry}
    {C : SpeedrunConstruction geom} {t : ℕ} {ε : ℕ → ℝ≥0}
    (hsec : C.IsThickClientSecure t ε) (hneg : Negligible ε) :
    C.IsThickClientNegligiblySecure t :=
  fun adversary hadv => negligible_of_le hneg (hsec adversary hadv)

end Papers.arxiv_2506_23435
