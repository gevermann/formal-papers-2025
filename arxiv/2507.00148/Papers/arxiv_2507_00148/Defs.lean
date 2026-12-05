module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Logics.Kleene.Basic
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Core Definitions for Sensitivity and Query Complexity under Uncertainty

This module formalizes the foundational definitions of *Sensitivity and Query Complexity under
Uncertainty* (`arXiv:2507.00148`) on top of canonical `Cslib` and `CslibFrontier` carriers:

- Kleene's strong three-valued logic `K3` (`Cslib.Logic.Kleene.Value`), resolutions `resolutions`,
  the hazard-free extension `hazardFreeExt` (Definition 1.2), and the instability partial order.
- Prime implicants and prime implicates via `Cslib.QueryComplexity.PartialAssignment` and `Forces`.
- Ternary decision trees `TernaryTree`, depth `uDepth`, leaf-count size `uSize`, Boolean size
  `dtSize`, and bounded-uncertainty depth `uDepthBounded` (Definition 2.1).
- Uncertainty sensitivity `uSensitivity` (Definition 2.2), block sensitivity `uBlockSensitivity`
  (Definition 2.3), certificate complexity `uCertificateComplexity` (Definition 2.4), randomized
  `u`-query complexity `uRandomizedComplexity` (Definition 2.5), and quantum `u`-query complexity
  `uQuantumComplexity` (Definition 2.6).
- Benchmark Boolean functions: `andFun`, `orFun`, `parityFun`, `majFun`, `muxFun`, `mMuxFun`,
  `cmFun`, and `nonMonEasyFun`.
-/

public section

namespace Papers.arxiv_2507_00148

open Finset
open scoped NNReal

/-! ## Kleene's Three-Valued Logic and Hazard-Free Extensions -/

/-- Truth values of Kleene's strong three-valued logic `{0, u, 1}`, reusing
`Cslib.Logic.Kleene.Value`. -/
abbrev K3 : Type := Cslib.Logic.Kleene.Value

/-- Strings of length `n` over `{0, u, 1}`. -/
abbrev K3String (n : ℕ) : Type := Fin n → K3

/-- Coordinatewise instability (information) order on `K3String n`: `x ⊑ y` iff every definite bit
of `x` is preserved in `y`. -/
@[expose] def InfoLEVec {n : ℕ} (x y : K3String n) : Prop :=
  ∀ i, Cslib.Logic.Kleene.Value.InfoLE (x i) (y i)

instance {n : ℕ} (x y : K3String n) : Decidable (InfoLEVec x y) :=
  inferInstanceAs (Decidable (∀ i, Cslib.Logic.Kleene.Value.InfoLE (x i) (y i)))

/-- Embedding a Boolean string into `K3String n`. -/
@[expose] def ofBitString {n : ℕ} (y : Cslib.BitString n) : K3String n :=
  fun i => Cslib.Logic.Kleene.Value.ofBool (y i)

/-- Viewing a `K3String n` as a `Cslib.QueryComplexity.PartialAssignment n` (`unknown ↦ none`). -/
@[expose] def toPartial {n : ℕ} (x : K3String n) : Cslib.QueryComplexity.PartialAssignment n :=
  fun i => (x i).toOption

/-- Viewing a `Cslib.QueryComplexity.PartialAssignment n` as a `K3String n` (`none ↦ unknown`). -/
@[expose] def ofPartial {n : ℕ} (p : Cslib.QueryComplexity.PartialAssignment n) : K3String n :=
  fun i => Cslib.Logic.Kleene.Value.toOption.symm (p i)

/-- The set of Boolean resolutions `Res(x) ⊆ {0, 1}^n` consistent with the definite bits of `x`. -/
@[expose] def resolutions {n : ℕ} (x : K3String n) : Finset (Cslib.BitString n) :=
  Finset.univ.filter fun y => ∀ i, ∀ b : Bool, x i = .ofBool b → y i = b

/-- The number of uncertain (`unknown`) coordinates in `x : K3String n`. -/
@[expose] def unknownCount {n : ℕ} (x : K3String n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = .unknown).card

/-- The hazard-free extension `f̃ : {0, u, 1}^n → {0, u, 1}` of a Boolean function
`f : {0, 1}^n → {0, 1}` (Definition 1.2 of `arXiv:2507.00148`). -/
@[expose] def hazardFreeExt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : K3 :=
  if ∀ y ∈ resolutions x, f y = false then .false
  else if ∀ y ∈ resolutions x, f y = true then .true
  else .unknown

/-- A function `g : {0, u, 1}^n → {0, u, 1}` is *natural* if it is monotone in the instability
partial order and maps Boolean inputs to Boolean outputs. -/
@[expose] def IsNatural {n : ℕ} (g : K3String n → K3) : Prop :=
  (∀ x y, InfoLEVec x y → Cslib.Logic.Kleene.Value.InfoLE (g x) (g y)) ∧
    (∀ y : Cslib.BitString n, g (ofBitString y) ≠ .unknown)

/-- `g` extends `f : {0, 1}^n → {0, 1}` if `g(ofBitString y) = ofBool (f y)` for all `y`. -/
@[expose] def ExtendsBool {n : ℕ} (g : K3String n → K3) (f : Cslib.BooleanFunction n) : Prop :=
  ∀ y : Cslib.BitString n, g (ofBitString y) = .ofBool (f y)

/-! ### Basic API for `K3String`, `resolutions`, and `hazardFreeExt` -/

@[simp]
theorem ofBitString_apply {n : ℕ} (y : Cslib.BitString n) (i : Fin n) :
    ofBitString y i = .ofBool (y i) := rfl

@[simp]
theorem toPartial_ofPartial {n : ℕ} (p : Cslib.QueryComplexity.PartialAssignment n) :
    toPartial (ofPartial p) = p := by
  funext i; simp [toPartial, ofPartial]

@[simp]
theorem ofPartial_toPartial {n : ℕ} (x : K3String n) :
    ofPartial (toPartial x) = x := by
  funext i; simp [toPartial, ofPartial]

theorem mem_resolutions_iff {n : ℕ} {x : K3String n} {y : Cslib.BitString n} :
    y ∈ resolutions x ↔ ∀ i, ∀ b : Bool, x i = .ofBool b → y i = b := by
  simp [resolutions]

theorem mem_resolutions_iff_agrees {n : ℕ} {x : K3String n} {y : Cslib.BitString n} :
    y ∈ resolutions x ↔ Cslib.QueryComplexity.Agrees (toPartial x) y := by
  simp only [mem_resolutions_iff, Cslib.QueryComplexity.Agrees, toPartial,
    Cslib.Logic.Kleene.Value.toOption_eq_some_iff]

theorem mem_resolutions_iff_infoLE {n : ℕ} {x : K3String n} {y : Cslib.BitString n} :
    y ∈ resolutions x ↔ InfoLEVec x (ofBitString y) := by
  rw [mem_resolutions_iff]
  constructor
  · intro h i
    cases hx : x i with
    | unknown => exact Cslib.Logic.Kleene.Value.unknown_infoLE _
    | false =>
      have := h i false hx
      simp [ofBitString, this]
    | true =>
      have := h i true hx
      simp [ofBitString, this]
  · intro h i b hb
    have hi := h i
    rw [hb, ofBitString_apply, Cslib.Logic.Kleene.Value.ofBool_infoLE_iff,
      Cslib.Logic.Kleene.Value.ofBool_inj] at hi
    exact hi

theorem resolutions_nonempty {n : ℕ} (x : K3String n) : (resolutions x).Nonempty := by
  refine ⟨fun i => (x i).toOption.getD false, mem_resolutions_iff.mpr fun i b hb => ?_⟩
  rw [hb, Cslib.Logic.Kleene.Value.toOption_ofBool]
  rfl

@[simp]
theorem resolutions_ofBitString {n : ℕ} (y : Cslib.BitString n) :
    resolutions (ofBitString y) = {y} := by
  ext z
  simp only [mem_resolutions_iff, ofBitString_apply, Cslib.Logic.Kleene.Value.ofBool_inj,
    Finset.mem_singleton]
  constructor
  · intro h; funext i; exact h i (y i) rfl
  · rintro rfl i b rfl; rfl

theorem resolutions_subset_of_infoLEVec {n : ℕ} {x y : K3String n} (h : InfoLEVec x y) :
    resolutions y ⊆ resolutions x := by
  intro z hz
  rw [mem_resolutions_iff_infoLE] at hz ⊢
  intro i
  exact (h i).trans (hz i)

theorem hazardFreeExt_eq_ofBool_iff {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (b : Bool) :
    hazardFreeExt f x = .ofBool b ↔ ∀ y ∈ resolutions x, f y = b := by
  obtain ⟨y₀, hy₀⟩ := resolutions_nonempty x
  cases b with
  | false =>
    unfold hazardFreeExt
    split_ifs with h0 h1
    · exact iff_of_true rfl h0
    · simp only [Cslib.Logic.Kleene.Value.ofBool_false]
      constructor
      · intro h; cases h
      · intro h; exact absurd h h0
    · simp only [Cslib.Logic.Kleene.Value.ofBool_false]
      constructor
      · intro h; cases h
      · intro h; exact absurd h h0
  | true =>
    unfold hazardFreeExt
    split_ifs with h0 h1
    · have hf : f y₀ = false := h0 y₀ hy₀
      simp only [Cslib.Logic.Kleene.Value.ofBool_true]
      constructor
      · intro h; cases h
      · intro h; exact absurd (hf.symm.trans (h y₀ hy₀)) (by decide)
    · exact iff_of_true rfl h1
    · simp only [Cslib.Logic.Kleene.Value.ofBool_true]
      constructor
      · intro h; cases h
      · intro h; exact absurd h h1

theorem hazardFreeExt_eq_false_iff {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    hazardFreeExt f x = .false ↔ ∀ y ∈ resolutions x, f y = false :=
  hazardFreeExt_eq_ofBool_iff f x false

theorem hazardFreeExt_eq_true_iff {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    hazardFreeExt f x = .true ↔ ∀ y ∈ resolutions x, f y = true :=
  hazardFreeExt_eq_ofBool_iff f x true

theorem hazardFreeExt_eq_unknown_iff {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    hazardFreeExt f x = .unknown ↔
      (∃ y₀ ∈ resolutions x, f y₀ = false) ∧ (∃ y₁ ∈ resolutions x, f y₁ = true) := by
  have hne := resolutions_nonempty x
  unfold hazardFreeExt
  split_ifs with h0 h1
  · constructor
    · intro h; cases h
    · rintro ⟨_, ⟨y₁, hy₁, hfy₁⟩⟩; exact absurd ((h0 y₁ hy₁).symm.trans hfy₁) (by decide)
  · constructor
    · intro h; cases h
    · rintro ⟨⟨y₀, hy₀, hfy₀⟩, _⟩; exact absurd ((h1 y₀ hy₀).symm.trans hfy₀) (by decide)
  · constructor
    · intro _
      push Not at h0 h1
      obtain ⟨y₀, hy₀, hfy₀⟩ := h1
      obtain ⟨y₁, hy₁, hfy₁⟩ := h0
      exact ⟨⟨y₀, hy₀, by cases h : f y₀ <;> simp_all⟩,
        ⟨y₁, hy₁, by cases h : f y₁ <;> simp_all⟩⟩
    · intro _; rfl

theorem hazardFreeExt_ofBitString {n : ℕ} (f : Cslib.BooleanFunction n) (y : Cslib.BitString n) :
    hazardFreeExt f (ofBitString y) = .ofBool (f y) := by
  rw [hazardFreeExt_eq_ofBool_iff]
  intro z hz
  rw [resolutions_ofBitString, Finset.mem_singleton] at hz
  rw [hz]

theorem hazardFreeExt_mono {n : ℕ} (f : Cslib.BooleanFunction n) {x y : K3String n}
    (h : InfoLEVec x y) :
    Cslib.Logic.Kleene.Value.InfoLE (hazardFreeExt f x) (hazardFreeExt f y) := by
  cases hx : hazardFreeExt f x with
  | unknown => exact Cslib.Logic.Kleene.Value.unknown_infoLE _
  | false =>
    rw [Cslib.Logic.Kleene.Value.false_infoLE_iff, hazardFreeExt_eq_false_iff]
    rw [hazardFreeExt_eq_false_iff] at hx
    intro z hz
    exact hx z (resolutions_subset_of_infoLEVec h hz)
  | true =>
    rw [Cslib.Logic.Kleene.Value.true_infoLE_iff, hazardFreeExt_eq_true_iff]
    rw [hazardFreeExt_eq_true_iff] at hx
    intro z hz
    exact hx z (resolutions_subset_of_infoLEVec h hz)

theorem hazardFreeExt_isNatural {n : ℕ} (f : Cslib.BooleanFunction n) :
    IsNatural (hazardFreeExt f) := by
  refine ⟨fun _ _ h => hazardFreeExt_mono f h, fun y => ?_⟩
  rw [hazardFreeExt_ofBitString]
  exact Cslib.Logic.Kleene.Value.ofBool_ne_unknown (f y)

theorem hazardFreeExt_extendsBool {n : ℕ} (f : Cslib.BooleanFunction n) :
    ExtendsBool (hazardFreeExt f) f :=
  hazardFreeExt_ofBitString f

/-- The hazard-free extension is the greatest natural extension of `f` in the instability order. -/
theorem infoLE_hazardFreeExt_of_isNatural {n : ℕ} {f : Cslib.BooleanFunction n}
    {g : K3String n → K3} (hg : IsNatural g) (hext : ExtendsBool g f) (x : K3String n) :
    Cslib.Logic.Kleene.Value.InfoLE (g x) (hazardFreeExt f x) := by
  cases hgx : g x with
  | unknown => exact Cslib.Logic.Kleene.Value.unknown_infoLE _
  | false =>
    rw [Cslib.Logic.Kleene.Value.false_infoLE_iff, hazardFreeExt_eq_false_iff]
    intro y hy
    have hle := hg.1 x (ofBitString y) (mem_resolutions_iff_infoLE.mp hy)
    rw [hgx, hext y, Cslib.Logic.Kleene.Value.false_infoLE_iff] at hle
    exact Cslib.Logic.Kleene.Value.ofBool_injective hle
  | true =>
    rw [Cslib.Logic.Kleene.Value.true_infoLE_iff, hazardFreeExt_eq_true_iff]
    intro y hy
    have hle := hg.1 x (ofBitString y) (mem_resolutions_iff_infoLE.mp hy)
    rw [hgx, hext y, Cslib.Logic.Kleene.Value.true_infoLE_iff] at hle
    exact Cslib.Logic.Kleene.Value.ofBool_injective hle

/-- Splitting a hazard-free extension along an uncertain coordinate `i`: `f̃(x) = b` iff both
`f̃(x[i ↦ 0]) = b` and `f̃(x[i ↦ 1]) = b`. -/
theorem hazardFreeExt_update_unknown {n : ℕ} (f : Cslib.BooleanFunction n) {x : K3String n}
    {i : Fin n} (hi : x i = .unknown) (b : Bool) :
    hazardFreeExt f x = .ofBool b ↔
      hazardFreeExt f (Function.update x i .false) = .ofBool b ∧
        hazardFreeExt f (Function.update x i .true) = .ofBool b := by
  rw [hazardFreeExt_eq_ofBool_iff, hazardFreeExt_eq_ofBool_iff, hazardFreeExt_eq_ofBool_iff]
  constructor
  · intro h
    constructor <;> intro y hy <;> apply h y <;> rw [mem_resolutions_iff] at hy ⊢ <;>
      intro j c hj
    · by_cases hji : j = i
      · subst hji; rw [hi] at hj; exact absurd hj (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
      · exact hy j c (by rwa [Function.update_of_ne hji])
    · by_cases hji : j = i
      · subst hji; rw [hi] at hj; exact absurd hj (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
      · exact hy j c (by rwa [Function.update_of_ne hji])
  · rintro ⟨h0, h1⟩ y hy
    cases hyi : y i with
    | false =>
      apply h0 y
      rw [mem_resolutions_iff] at hy ⊢
      intro j c hj
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hj
        have hc : c = false := Cslib.Logic.Kleene.Value.ofBool_injective hj.symm
        rw [hc, hyi]
      · rw [Function.update_of_ne hji] at hj
        exact hy j c hj
    | true =>
      apply h1 y
      rw [mem_resolutions_iff] at hy ⊢
      intro j c hj
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self] at hj
        have hc : c = true := Cslib.Logic.Kleene.Value.ofBool_injective hj.symm
        rw [hc, hyi]
      · rw [Function.update_of_ne hji] at hj
        exact hy j c hj

/-- Every `x` with `f̃(x) = b` has `f(y) = b` for all `y ∈ Res(x)`, and `f̃(x) = f̃(y)` when
`y ∈ Res(x)` is replaced by `b`. -/
theorem hazardFreeExt_eq_of_mem_resolutions {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : K3String n} {b : Bool} (hx : hazardFreeExt f x = .ofBool b)
    {y : Cslib.BitString n} (hy : y ∈ resolutions x) : f y = b :=
  (hazardFreeExt_eq_ofBool_iff f x b).mp hx y hy

/-! ## Prime Implicants and Prime Implicates -/

/-- Partial-assignment refinement order: `q` refines `p` (`p ≼ q`) if `q` agrees with `p`
wherever `p` is fixed. -/
@[expose] def SubAssignment {n : ℕ} (p q : Cslib.QueryComplexity.PartialAssignment n) : Prop :=
  ∀ i b, p i = some b → q i = some b

instance {n : ℕ} (p q : Cslib.QueryComplexity.PartialAssignment n) :
    Decidable (SubAssignment p q) :=
  inferInstanceAs (Decidable (∀ i b, p i = some b → q i = some b))

/-- A partial assignment `p` is an *implicant* of `f` if it forces `f` to `true`. -/
@[expose] def IsImplicant {n : ℕ} (f : Cslib.BooleanFunction n)
    (p : Cslib.QueryComplexity.PartialAssignment n) : Prop :=
  Cslib.QueryComplexity.Forces f p true

/-- A partial assignment `p` is an *implicate* of `f` if it forces `f` to `false`. -/
@[expose] def IsImplicate {n : ℕ} (f : Cslib.BooleanFunction n)
    (p : Cslib.QueryComplexity.PartialAssignment n) : Prop :=
  Cslib.QueryComplexity.Forces f p false

instance {n : ℕ} (f : Cslib.BooleanFunction n) : DecidablePred (IsImplicant f) := fun p =>
  inferInstanceAs
    (Decidable (∀ y : Cslib.BitString n, Cslib.QueryComplexity.Agrees p y → f y = true))

instance {n : ℕ} (f : Cslib.BooleanFunction n) : DecidablePred (IsImplicate f) := fun p =>
  inferInstanceAs
    (Decidable (∀ y : Cslib.BitString n, Cslib.QueryComplexity.Agrees p y → f y = false))

/-- A *prime implicant* of `f` is an implicant minimal with respect to partial-assignment
refinement. -/
@[expose] def IsPrimeImplicant {n : ℕ} (f : Cslib.BooleanFunction n)
    (p : Cslib.QueryComplexity.PartialAssignment n) : Prop :=
  IsImplicant f p ∧ ∀ q, SubAssignment q p → IsImplicant f q → q = p

/-- A *prime implicate* of `f` is an implicate minimal with respect to partial-assignment
refinement. -/
@[expose] def IsPrimeImplicate {n : ℕ} (f : Cslib.BooleanFunction n)
    (p : Cslib.QueryComplexity.PartialAssignment n) : Prop :=
  IsImplicate f p ∧ ∀ q, SubAssignment q p → IsImplicate f q → q = p

instance {n : ℕ} (f : Cslib.BooleanFunction n) :
    DecidablePred (IsPrimeImplicant f) := fun p =>
  inferInstanceAs
    (Decidable (IsImplicant f p ∧ ∀ q, SubAssignment q p → IsImplicant f q → q = p))

instance {n : ℕ} (f : Cslib.BooleanFunction n) :
    DecidablePred (IsPrimeImplicate f) := fun p =>
  inferInstanceAs
    (Decidable (IsImplicate f p ∧ ∀ q, SubAssignment q p → IsImplicate f q → q = p))

/-- The finite set of all prime implicants of `f`. -/
@[expose] def primeImplicants {n : ℕ} (f : Cslib.BooleanFunction n) :
    Finset (Cslib.QueryComplexity.PartialAssignment n) :=
  Finset.univ.filter (IsPrimeImplicant f)

/-- The finite set of all prime implicates of `f`. -/
@[expose] def primeImplicates {n : ℕ} (f : Cslib.BooleanFunction n) :
    Finset (Cslib.QueryComplexity.PartialAssignment n) :=
  Finset.univ.filter (IsPrimeImplicate f)

/-- Maximum size of a prime implicant of `f` (`k₁`, or `0` if none exists). -/
@[expose] def maxPrimeImplicantSize {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  (primeImplicants f).sup Cslib.QueryComplexity.size

/-- Maximum size of a prime implicate of `f` (`k₂`, or `0` if none exists). -/
@[expose] def maxPrimeImplicateSize {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  (primeImplicates f).sup Cslib.QueryComplexity.size

/-- Number of prime implicants of `f` (`m`). -/
@[expose] def primeImplicantCount {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  (primeImplicants f).card

/-- Number of prime implicates of `f` (`M`). -/
@[expose] def primeImplicateCount {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  (primeImplicates f).card

theorem mem_primeImplicants {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} :
    p ∈ primeImplicants f ↔ IsPrimeImplicant f p := by
  simp [primeImplicants]

theorem mem_primeImplicates {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} :
    p ∈ primeImplicates f ↔ IsPrimeImplicate f p := by
  simp [primeImplicates]

theorem subAssignment_iff_infoLEVec {n : ℕ} {p q : Cslib.QueryComplexity.PartialAssignment n} :
    SubAssignment p q ↔ InfoLEVec (ofPartial p) (ofPartial q) := by
  constructor
  · intro h i
    cases hp : p i with
    | none => simp [ofPartial, hp]
    | some b =>
      have hq := h i b hp
      simp [ofPartial, hp, hq]
  · intro h i b hp
    have hi := h i
    simp only [ofPartial, hp, Cslib.Logic.Kleene.Value.toOption_symm_some,
      Cslib.Logic.Kleene.Value.ofBool_infoLE_iff] at hi
    have := congrArg Cslib.Logic.Kleene.Value.toOption hi
    simpa using this

private lemma cslib_forces_iff {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} {b : Bool} :
    Cslib.QueryComplexity.Forces f p b ↔ ∀ x, Cslib.QueryComplexity.Agrees p x → f x = b :=
  Iff.rfl

theorem isImplicant_iff_hazardFreeExt {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} :
    IsImplicant f p ↔ hazardFreeExt f (ofPartial p) = .true := by
  rw [hazardFreeExt_eq_true_iff]
  simp only [IsImplicant, cslib_forces_iff, mem_resolutions_iff_agrees,
    toPartial_ofPartial]

theorem isImplicate_iff_hazardFreeExt {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} :
    IsImplicate f p ↔ hazardFreeExt f (ofPartial p) = .false := by
  rw [hazardFreeExt_eq_false_iff]
  simp only [IsImplicate, cslib_forces_iff, mem_resolutions_iff_agrees,
    toPartial_ofPartial]

/-- Every implicant refines a prime implicant. -/
theorem exists_primeImplicant_sub {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} (hp : IsImplicant f p) :
    ∃ q, IsPrimeImplicant f q ∧ SubAssignment q p := by
  classical
  let S := Finset.univ.filter fun q => SubAssignment q p ∧ IsImplicant f q
  have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h, hp⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image S Cslib.QueryComplexity.size hne
  obtain ⟨hqp, hqimp⟩ := (Finset.mem_filter.mp hqS).2
  refine ⟨q, ⟨hqimp, fun r hrq hrimp => ?_⟩, hqp⟩
  have hrp : SubAssignment r p := fun i b hr => hqp i b (hrq i b hr)
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp, hrimp⟩
  have hle : Cslib.QueryComplexity.size q ≤ Cslib.QueryComplexity.size r := hqmin r hrS
  have hsub : Cslib.QueryComplexity.support r ⊆ Cslib.QueryComplexity.support q := by
    intro i hi
    rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hi ⊢
    obtain ⟨b, hb⟩ := hi
    exact ⟨b, hrq i b hb⟩
  have heq : Cslib.QueryComplexity.support r = Cslib.QueryComplexity.support q :=
    Finset.eq_of_subset_of_card_le hsub hle
  funext i
  cases hri : r i with
  | some b => exact (hrq i b hri).symm
  | none =>
    cases hqi : q i with
    | none => rfl
    | some b =>
      have hiq : i ∈ Cslib.QueryComplexity.support q := by
        rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
      rw [← heq, Cslib.QueryComplexity.mem_support, hri] at hiq
      simp at hiq

/-- Every implicate refines a prime implicate. -/
theorem exists_primeImplicate_sub {n : ℕ} {f : Cslib.BooleanFunction n}
    {p : Cslib.QueryComplexity.PartialAssignment n} (hp : IsImplicate f p) :
    ∃ q, IsPrimeImplicate f q ∧ SubAssignment q p := by
  classical
  let S := Finset.univ.filter fun q => SubAssignment q p ∧ IsImplicate f q
  have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => h, hp⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := Finset.exists_min_image S Cslib.QueryComplexity.size hne
  obtain ⟨hqp, hqimp⟩ := (Finset.mem_filter.mp hqS).2
  refine ⟨q, ⟨hqimp, fun r hrq hrimp => ?_⟩, hqp⟩
  have hrp : SubAssignment r p := fun i b hr => hqp i b (hrq i b hr)
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp, hrimp⟩
  have hle : Cslib.QueryComplexity.size q ≤ Cslib.QueryComplexity.size r := hqmin r hrS
  have hsub : Cslib.QueryComplexity.support r ⊆ Cslib.QueryComplexity.support q := by
    intro i hi
    rw [Cslib.QueryComplexity.mem_support, Option.isSome_iff_exists] at hi ⊢
    obtain ⟨b, hb⟩ := hi
    exact ⟨b, hrq i b hb⟩
  have heq : Cslib.QueryComplexity.support r = Cslib.QueryComplexity.support q :=
    Finset.eq_of_subset_of_card_le hsub hle
  funext i
  cases hri : r i with
  | some b => exact (hrq i b hri).symm
  | none =>
    cases hqi : q i with
    | none => rfl
    | some b =>
      have hiq : i ∈ Cslib.QueryComplexity.support q := by
        rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
      rw [← heq, Cslib.QueryComplexity.mem_support, hri] at hiq
      simp at hiq

/-- Every implicant and every implicate share at least one variable with opposite signs. -/
theorem implicant_implicate_common_var {n : ℕ} {f : Cslib.BooleanFunction n}
    {p q : Cslib.QueryComplexity.PartialAssignment n}
    (hp : IsImplicant f p) (hq : IsImplicate f q) :
    ∃ i : Fin n, i ∈ Cslib.QueryComplexity.support p ∧
      i ∈ Cslib.QueryComplexity.support q ∧ p i ≠ q i := by
  by_contra h
  push Not at h
  let z : Cslib.BitString n := fun i =>
    match p i with
    | some b => b
    | none => (q i).getD false
  have hzp : Cslib.QueryComplexity.Agrees p z := by
    intro i b hpi
    simp [z, hpi]
  have hzq : Cslib.QueryComplexity.Agrees q z := by
    intro i b hqi
    cases hpi : p i with
    | none => simp [z, hpi, hqi]
    | some b' =>
      have hip : i ∈ Cslib.QueryComplexity.support p := by
        rw [Cslib.QueryComplexity.mem_support, hpi]; rfl
      have hiq : i ∈ Cslib.QueryComplexity.support q := by
        rw [Cslib.QueryComplexity.mem_support, hqi]; rfl
      have heq := h i hip hiq
      rw [hpi, hqi, Option.some.injEq] at heq
      simp [z, hpi, heq]
  have h1 := hp z hzp
  have h0 := hq z hzq
  exact absurd (h0.symm.trans h1) (by decide)

/-! ## Ternary Decision Trees and Deterministic / Size Complexity -/

/-- A ternary decision tree querying variables in `ι` with answers in `K3 = {0, u, 1}` and leaf
outputs in `β` (Definition 2.1 of `arXiv:2507.00148`). -/
inductive TernaryTree (ι : Type*) (β : Type*) where
  /-- A leaf outputting `b`. -/
  | leaf (b : β)
  /-- Query variable `i`, branching on `false` (`0`), `unknown` (`u`), or `true` (`1`). -/
  | node (i : ι) (ifFalse ifUnknown ifTrue : TernaryTree ι β)
  deriving DecidableEq

namespace TernaryTree

variable {ι β : Type*}

/-- Evaluation of a ternary decision tree on an input `x : ι → K3`. -/
@[expose] def eval : TernaryTree ι β → (ι → K3) → β
  | .leaf b, _ => b
  | .node i t0 tu t1, x =>
    match x i with
    | .false => t0.eval x
    | .unknown => tu.eval x
    | .true => t1.eval x

/-- Structural depth (longest root-to-leaf path) of a ternary decision tree. -/
@[expose] def depth : TernaryTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t0 tu t1 => max t0.depth (max tu.depth t1.depth) + 1

/-- Structural size (number of leaves) of a ternary decision tree. -/
@[expose] def leafCount : TernaryTree ι β → ℕ
  | .leaf _ => 1
  | .node _ t0 tu t1 => t0.leafCount + tu.leafCount + t1.leafCount

/-- Number of internal query nodes of a ternary decision tree. -/
@[expose] def nodeCount : TernaryTree ι β → ℕ
  | .leaf _ => 0
  | .node _ t0 tu t1 => t0.nodeCount + tu.nodeCount + t1.nodeCount + 1

/-- A ternary decision tree computes `g` on all inputs. -/
@[expose] def Computes (t : TernaryTree ι β) (g : (ι → K3) → β) : Prop :=
  ∀ x, t.eval x = g x

/-- A ternary decision tree computes `g` on a promise set `S`. -/
@[expose] def ComputesOn (t : TernaryTree ι β) (g : (ι → K3) → β) (S : Set (ι → K3)) : Prop :=
  ∀ x ∈ S, t.eval x = g x

/-- Relabel the leaves of a ternary decision tree. -/
@[expose] def map {γ : Type*} (h : β → γ) : TernaryTree ι β → TernaryTree ι γ
  | .leaf b => .leaf (h b)
  | .node i t0 tu t1 => .node i (t0.map h) (tu.map h) (t1.map h)

/-- Relabel the queried variables of a ternary decision tree. -/
@[expose] def mapQueries {κ : Type*} (h : ι → κ) : TernaryTree ι β → TernaryTree κ β
  | .leaf b => .leaf b
  | .node i t0 tu t1 => .node (h i) (t0.mapQueries h) (tu.mapQueries h) (t1.mapQueries h)

@[simp]
theorem eval_leaf (b : β) (x : ι → K3) : (leaf b).eval x = b := rfl

/-- Evaluation equation of a `TernaryTree.node`. -/
theorem eval_node (i : ι) (t0 tu t1 : TernaryTree ι β) (x : ι → K3) :
    (node i t0 tu t1).eval x = match x i with
      | .false => t0.eval x | .unknown => tu.eval x | .true => t1.eval x := rfl

@[simp]
theorem depth_leaf (b : β) : (leaf b : TernaryTree ι β).depth = 0 := rfl

@[simp]
theorem depth_node (i : ι) (t0 tu t1 : TernaryTree ι β) :
    (node i t0 tu t1).depth = max t0.depth (max tu.depth t1.depth) + 1 := rfl

@[simp]
theorem leafCount_leaf (b : β) : (leaf b : TernaryTree ι β).leafCount = 1 := rfl

@[simp]
theorem leafCount_node (i : ι) (t0 tu t1 : TernaryTree ι β) :
    (node i t0 tu t1).leafCount = t0.leafCount + tu.leafCount + t1.leafCount := rfl

@[simp]
theorem nodeCount_leaf (b : β) : (leaf b : TernaryTree ι β).nodeCount = 0 := rfl

@[simp]
theorem nodeCount_node (i : ι) (t0 tu t1 : TernaryTree ι β) :
    (node i t0 tu t1).nodeCount = t0.nodeCount + tu.nodeCount + t1.nodeCount + 1 := rfl

theorem leafCount_pos (t : TernaryTree ι β) : 0 < t.leafCount := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node _ _ _ _ ih0 _ _ => simp only [leafCount_node]; omega

@[simp]
theorem eval_map {γ : Type*} (h : β → γ) (t : TernaryTree ι β) (x : ι → K3) :
    (t.map h).eval x = h (t.eval x) := by
  induction t with
  | leaf b => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [map, eval]
    cases x i <;> simp [ih0, ihu, ih1]

@[simp]
theorem depth_map {γ : Type*} (h : β → γ) (t : TernaryTree ι β) :
    (t.map h).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 => simp [map, ih0, ihu, ih1]

@[simp]
theorem leafCount_map {γ : Type*} (h : β → γ) (t : TernaryTree ι β) :
    (t.map h).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 => simp [map, ih0, ihu, ih1]

@[simp]
theorem eval_mapQueries {κ : Type*} (h : ι → κ) (t : TernaryTree ι β) (x : κ → K3) :
    (t.mapQueries h).eval x = t.eval (x ∘ h) := by
  induction t with
  | leaf => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [mapQueries, eval, Function.comp_apply]
    cases x (h i) <;> simp [ih0, ihu, ih1]

@[simp]
theorem depth_mapQueries {κ : Type*} (h : ι → κ) (t : TernaryTree ι β) :
    (t.mapQueries h).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 => simp [mapQueries, ih0, ihu, ih1]

@[simp]
theorem leafCount_mapQueries {κ : Type*} (h : ι → κ) (t : TernaryTree ι β) :
    (t.mapQueries h).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 ihu ih1 => simp [mapQueries, ih0, ihu, ih1]

section Queries

variable [DecidableEq ι]

/-- The set of variables queried on the root-to-leaf path taken by `x`. -/
@[expose] def queries : TernaryTree ι β → (ι → K3) → Finset ι
  | .leaf _, _ => ∅
  | .node i t0 tu t1, x =>
    insert i (match x i with
      | .false => t0.queries x
      | .unknown => tu.queries x
      | .true => t1.queries x)

@[simp]
theorem queries_leaf (b : β) (x : ι → K3) : (leaf b : TernaryTree ι β).queries x = ∅ := rfl

/-- Queries equation of a `TernaryTree.node`. -/
theorem queries_node (i : ι) (t0 tu t1 : TernaryTree ι β) (x : ι → K3) :
    (node i t0 tu t1).queries x = insert i (match x i with
      | .false => t0.queries x | .unknown => tu.queries x | .true => t1.queries x) := rfl

theorem card_queries_le_depth (t : TernaryTree ι β) (x : ι → K3) :
    (t.queries x).card ≤ t.depth := by
  induction t with
  | leaf => simp
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [queries, depth_node]
    refine (Finset.card_insert_le _ _).trans ?_
    cases x i <;> dsimp only <;> omega

theorem eval_eq_of_forall_mem_queries (t : TernaryTree ι β) {x y : ι → K3}
    (h : ∀ i ∈ t.queries x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [queries, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, h⟩ := h
    simp only [eval, hi]
    cases hx : x i <;> rw [hx] at h
    · exact ih1 h
    · exact ih0 h
    · exact ihu h

theorem queries_eq_of_forall_mem_queries (t : TernaryTree ι β) {x y : ι → K3}
    (h : ∀ i ∈ t.queries x, y i = x i) : t.queries y = t.queries x := by
  induction t with
  | leaf => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [queries, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, h⟩ := h
    simp only [queries, hi]
    cases hx : x i <;> rw [hx] at h
    · simp only [ih1 h]
    · simp only [ih0 h]
    · simp only [ihu h]

/-- Query every variable in `l` in sequence starting from assignment `a` and finish with `k`. -/
@[expose] def graft : List ι → ((ι → K3) → TernaryTree ι β) → (ι → K3) → TernaryTree ι β
  | [], k, a => k a
  | i :: l, k, a =>
    node i (graft l k (Function.update a i .false))
      (graft l k (Function.update a i .unknown))
      (graft l k (Function.update a i .true))

/-- Base case of `TernaryTree.graft`. -/
theorem graft_nil (k : (ι → K3) → TernaryTree ι β) (a : ι → K3) :
    graft ([] : List ι) k a = k a := rfl

/-- Recursive step of `TernaryTree.graft`. -/
theorem graft_cons (i : ι) (l : List ι) (k : (ι → K3) → TernaryTree ι β) (a : ι → K3) :
    graft (i :: l) k a =
      node i (graft l k (Function.update a i .false))
        (graft l k (Function.update a i .unknown))
        (graft l k (Function.update a i .true)) := rfl

theorem eval_graft (l : List ι) (k : (ι → K3) → TernaryTree ι β) (a x : ι → K3) :
    (graft l k a).eval x = (k fun j => if j ∈ l then x j else a j).eval x := by
  induction l generalizing a with
  | nil => simp [graft]
  | cons i l ih =>
    have hstep : (graft (i :: l) k a).eval x = (graft l k (Function.update a i (x i))).eval x := by
      cases hx : x i <;> simp [graft, eval, hx]
    rw [hstep, ih]
    congr 2 with j : 1
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hj, hji]

theorem depth_graft_le (l : List ι) (k : (ι → K3) → TernaryTree ι β) (a : ι → K3) {d : ℕ}
    (hk : ∀ b, (k b).depth ≤ d) : (graft l k a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [graft] using hk a
  | cons i l ih =>
    simp only [graft, depth_node, List.length_cons]
    have h0 := ih (Function.update a i .false)
    have hu := ih (Function.update a i .unknown)
    have h1 := ih (Function.update a i .true)
    omega

/-- Query every variable in `l` and output `g` on the resulting assignment. -/
@[expose] def queryAll (g : (ι → K3) → β) (l : List ι) (a : ι → K3) : TernaryTree ι β :=
  graft l (fun b => leaf (g b)) a

theorem eval_queryAll (g : (ι → K3) → β) (l : List ι) (a x : ι → K3) :
    (queryAll g l a).eval x = g fun j => if j ∈ l then x j else a j :=
  eval_graft l _ a x

theorem depth_queryAll_le (g : (ι → K3) → β) (l : List ι) (a : ι → K3) :
    (queryAll g l a).depth ≤ l.length := by
  simpa [queryAll] using depth_graft_le l (fun b => leaf (g b)) a (d := 0) fun _ => le_rfl

end Queries

/-- The root-to-leaf path (sequence of answers in `K3`) followed by `x`. -/
@[expose] def path : TernaryTree ι β → (ι → K3) → List K3
  | .leaf _, _ => []
  | .node i t0 tu t1, x =>
    x i :: match x i with
      | .false => t0.path x
      | .unknown => tu.path x
      | .true => t1.path x

/-- Path of a `TernaryTree.leaf`. -/
theorem path_leaf (b : β) (x : ι → K3) : (leaf b : TernaryTree ι β).path x = [] := rfl

/-- Path equation of a `TernaryTree.node`. -/
theorem path_node (i : ι) (t0 tu t1 : TernaryTree ι β) (x : ι → K3) :
    (node i t0 tu t1).path x = x i :: match x i with
      | .false => t0.path x | .unknown => tu.path x | .true => t1.path x := rfl

theorem eval_eq_of_path_eq (t : TernaryTree ι β) {x y : ι → K3} (h : t.path x = t.path y) :
    t.eval x = t.eval y := by
  induction t with
  | leaf => rfl
  | node i t0 tu t1 ih0 ihu ih1 =>
    simp only [path, List.cons.injEq] at h
    simp only [eval, h.1]
    cases hy : y i <;> rw [h.1, hy] at h
    · exact ih1 h.2
    · exact ih0 h.2
    · exact ihu h.2

/-- A ternary tree has at most `leafCount` distinct root-to-leaf paths on any finite input set. -/
theorem card_image_path_le_leafCount (t : TernaryTree ι β) (S : Finset (ι → K3)) :
    (S.image t.path).card ≤ t.leafCount := by
  classical
  induction t generalizing S with
  | leaf b =>
    refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_singleton ([] : List K3)).le
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_singleton_self _
  | node i t0 tu t1 ih0 ihu ih1 =>
    let S0 := S.filter fun x => x i = .false
    let Su := S.filter fun x => x i = .unknown
    let S1 := S.filter fun x => x i = .true
    have hsub : S.image (node i t0 tu t1).path ⊆
        (S0.image t0.path).image (Cslib.Logic.Kleene.Value.false :: ·) ∪
          ((Su.image tu.path).image (Cslib.Logic.Kleene.Value.unknown :: ·) ∪
            (S1.image t1.path).image (Cslib.Logic.Kleene.Value.true :: ·)) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      cases hxi : x i with
      | false =>
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t0.path x, ?_, by simp [path, hxi]⟩)
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩
      | unknown =>
        refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨tu.path x, ?_, by simp [path, hxi]⟩))
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩
      | true =>
        refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨t1.path x, ?_, by simp [path, hxi]⟩))
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, rfl⟩
    calc
      (S.image (node i t0 tu t1).path).card
          ≤ ((S0.image t0.path).image (Cslib.Logic.Kleene.Value.false :: ·)).card +
              (((Su.image tu.path).image (Cslib.Logic.Kleene.Value.unknown :: ·)).card +
                ((S1.image t1.path).image (Cslib.Logic.Kleene.Value.true :: ·)).card) :=
            (Finset.card_le_card hsub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      _ ≤ (S0.image t0.path).card + ((Su.image tu.path).card + (S1.image t1.path).card) :=
            Nat.add_le_add Finset.card_image_le (Nat.add_le_add Finset.card_image_le
              Finset.card_image_le)
      _ ≤ t0.leafCount + (tu.leafCount + t1.leafCount) :=
            Nat.add_le_add (ih0 S0) (Nat.add_le_add (ihu Su) (ih1 S1))
      _ = (node i t0 tu t1).leafCount := by simp [leafCount]; omega

/-- Converting a ternary tree into a Boolean decision tree by deleting all `unknown` branches. -/
@[expose] def toBoolTree : TernaryTree ι β → Cslib.DecisionTree ι β
  | .leaf b => .leaf b
  | .node i t0 _ t1 => .node i t0.toBoolTree t1.toBoolTree

theorem eval_toBoolTree (t : TernaryTree ι β) (x : ι → Bool) :
    t.toBoolTree.eval x = t.eval (fun i => .ofBool (x i)) := by
  induction t with
  | leaf => rfl
  | node i t0 _ t1 ih0 _ ih1 =>
    cases h : x i <;> simp [toBoolTree, eval, h, ih0, ih1]

theorem depth_toBoolTree_le (t : TernaryTree ι β) : t.toBoolTree.depth ≤ t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih0 _ ih1 =>
    simp only [toBoolTree, Cslib.DecisionTree.depth_node, depth_node]
    omega

theorem leafCount_toBoolTree_add_nodeCount_le (t : TernaryTree ι β) :
    t.toBoolTree.leafCount + t.toBoolTree.nodeCount ≤ t.leafCount := by
  induction t with
  | leaf => simp [toBoolTree, Cslib.DecisionTree.leafCount]
  | node _ t0 tu t1 ih0 _ ih1 =>
    have htu := tu.leafCount_pos
    simp only [toBoolTree, Cslib.DecisionTree.leafCount, Cslib.DecisionTree.nodeCount_node,
      leafCount_node]
    omega

/-- Every function on finitely many `K3` variables is computed by a ternary tree of depth at most
the number of variables. -/
theorem exists_computes [Fintype ι] (g : (ι → K3) → β) :
    ∃ t : TernaryTree ι β, t.Computes g ∧ t.depth ≤ Fintype.card ι := by
  classical
  exact ⟨queryAll g Finset.univ.toList fun _ => .unknown, fun x => by simp [eval_queryAll],
    (depth_queryAll_le g _ _).trans_eq (by simp)⟩

/-- Deterministic `u`-query complexity `D_u(f)` of a Boolean function `f`
(Definition 2.1 of `arXiv:2507.00148`). -/
noncomputable def uDepth {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {d | ∃ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) ∧ t.depth ≤ d}

/-- Deterministic `u`-query complexity of `f` restricted to inputs with at most `k` uncertain bits
(used in Theorem 4.5 and Theorem 1.9). -/
noncomputable def uDepthBounded {n : ℕ} (f : Cslib.BooleanFunction n) (k : ℕ) : ℕ :=
  sInf {d | ∃ t : TernaryTree (Fin n) K3,
    t.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k} ∧ t.depth ≤ d}

/-- Minimum leaf count `size_u(f)` of a ternary decision tree computing `f̃`. -/
noncomputable def uSize {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {s | ∃ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) ∧ t.leafCount ≤ s}

/-- Minimum leaf count `size(f)` of a Boolean decision tree computing `f`. -/
noncomputable def dtSize {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {s | ∃ t : Cslib.DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount ≤ s}

theorem uDepth_le_depth {n : ℕ} {f : Cslib.BooleanFunction n} {t : TernaryTree (Fin n) K3}
    (ht : t.Computes (hazardFreeExt f)) : uDepth f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_depth_eq_uDepth {n : ℕ} (f : Cslib.BooleanFunction n) :
    ∃ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) ∧ t.depth = uDepth f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes (hazardFreeExt f)
  have hne : {d | ∃ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) ∧
    t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (uDepth_le_depth ht)⟩

theorem le_uDepth_iff {n : ℕ} {f : Cslib.BooleanFunction n} {d : ℕ} :
    d ≤ uDepth f ↔ ∀ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) → d ≤ t.depth := by
  obtain ⟨t₀, ht₀, hd₀⟩ := exists_computes_depth_eq_uDepth f
  exact ⟨fun h t ht => h.trans (uDepth_le_depth ht), fun h => hd₀ ▸ h t₀ ht₀⟩

theorem uDepthBounded_le_depth {n : ℕ} {f : Cslib.BooleanFunction n} {k : ℕ}
    {t : TernaryTree (Fin n) K3}
    (ht : t.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k}) :
    uDepthBounded f k ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computesOn_depth_eq_uDepthBounded {n : ℕ} (f : Cslib.BooleanFunction n) (k : ℕ) :
    ∃ t : TernaryTree (Fin n) K3,
      t.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k} ∧
        t.depth = uDepthBounded f k := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes (hazardFreeExt f)
  have hne : {d | ∃ t : TernaryTree (Fin n) K3,
      t.ComputesOn (hazardFreeExt f) {x | unknownCount x ≤ k} ∧ t.depth ≤ d}.Nonempty :=
    ⟨t₀.depth, t₀, fun x _ => ht₀ x, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (uDepthBounded_le_depth ht)⟩

theorem uSize_le_leafCount {n : ℕ} {f : Cslib.BooleanFunction n} {t : TernaryTree (Fin n) K3}
    (ht : t.Computes (hazardFreeExt f)) : uSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_leafCount_eq_uSize {n : ℕ} (f : Cslib.BooleanFunction n) :
    ∃ t : TernaryTree (Fin n) K3, t.Computes (hazardFreeExt f) ∧ t.leafCount = uSize f := by
  obtain ⟨t₀, ht₀, _⟩ := exists_computes (hazardFreeExt f)
  have hne : {s | ∃ t : TernaryTree (Fin n) K3,
      t.Computes (hazardFreeExt f) ∧ t.leafCount ≤ s}.Nonempty :=
    ⟨t₀.leafCount, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (uSize_le_leafCount ht)⟩

theorem dtSize_le_leafCount {n : ℕ} {f : Cslib.BooleanFunction n}
    {t : Cslib.DecisionTree (Fin n) Bool} (ht : t.Computes f) : dtSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_leafCount_eq_dtSize {n : ℕ} (f : Cslib.BooleanFunction n) :
    ∃ t : Cslib.DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount = dtSize f := by
  obtain ⟨t₀, ht₀, _⟩ := Cslib.DecisionTree.exists_computes f
  have hne : {s | ∃ t : Cslib.DecisionTree (Fin n) Bool, t.Computes f ∧ t.leafCount ≤ s}.Nonempty :=
    ⟨t₀.leafCount, t₀, ht₀, le_rfl⟩
  obtain ⟨t, ht, hle⟩ := Nat.sInf_mem hne
  exact ⟨t, ht, le_antisymm hle (dtSize_le_leafCount ht)⟩

theorem dtSize_pos {n : ℕ} (f : Cslib.BooleanFunction n) : 0 < dtSize f := by
  obtain ⟨t, _, ht⟩ := exists_computes_leafCount_eq_dtSize f
  exact ht ▸ t.leafCount_pos

theorem uSize_pos {n : ℕ} (f : Cslib.BooleanFunction n) : 0 < uSize f := by
  obtain ⟨t, _, ht⟩ := exists_computes_leafCount_eq_uSize f
  exact ht ▸ t.leafCount_pos

end TernaryTree

/-! ## Uncertainty Sensitivity, Block Sensitivity, and Certificate Complexity -/

/-- Coordinate `i` is `u`-sensitive for `f` at `x` if changing `x i` alone changes `f̃(x)`
(Definition 2.2 of `arXiv:2507.00148`). -/
@[expose] def IsUSensitiveCoord {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (i : Fin n) : Prop :=
  ∃ v : K3, hazardFreeExt f (Function.update x i v) ≠ hazardFreeExt f x

instance {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    DecidablePred (IsUSensitiveCoord f x) := fun i =>
  inferInstanceAs (Decidable (∃ v : K3, hazardFreeExt f (Function.update x i v) ≠
    hazardFreeExt f x))

/-- The set of `u`-sensitive coordinates of `f` at `x`. -/
@[expose] def uSensitiveCoords {n : ℕ} (f : Cslib.BooleanFunction n)
    (x : K3String n) : Finset (Fin n) :=
  Finset.univ.filter (IsUSensitiveCoord f x)

/-- Pointwise `u`-sensitivity `s_u(f, x)`. -/
@[expose] def uSensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : ℕ :=
  (uSensitiveCoords f x).card

/-- `u`-sensitivity `s_u(f) = max_{x} s_u(f, x)` (Definition 2.2). -/
@[expose] def uSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  Finset.univ.sup (uSensitivityAt f)

/-- One-sided `u`-sensitivity `s_u^(b)(f)` restricted to inputs with `f̃(x) = b`. -/
@[expose] def uSensitivityFor {n : ℕ} (f : Cslib.BooleanFunction n) (b : K3) : ℕ :=
  (Finset.univ.filter fun x => hazardFreeExt f x = b).sup (uSensitivityAt f)

/-- `B` is a `u`-sensitive block of `f` at `x` if there exists `y` differing from `x` on
**exactly** `B` with `f̃(y) ≠ f̃(x)` (Definition 2.3). -/
@[expose] def IsUSensitiveBlock {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (B : Cslib.QueryComplexity.Block n) : Prop :=
  ∃ y : K3String n, (∀ j, y j ≠ x j ↔ j ∈ B) ∧ hazardFreeExt f y ≠ hazardFreeExt f x

instance {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (B : Cslib.QueryComplexity.Block n) : Decidable (IsUSensitiveBlock f x B) :=
  inferInstanceAs (Decidable (∃ y : K3String n,
    (∀ j, y j ≠ x j ↔ j ∈ B) ∧ hazardFreeExt f y ≠ hazardFreeExt f x))

/-- A family of pairwise disjoint `u`-sensitive blocks of `f` at `x`. -/
@[expose] def IsUSensitiveFamily {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (F : Finset (Cslib.QueryComplexity.Block n)) : Prop :=
  (∀ B ∈ F, IsUSensitiveBlock f x B) ∧
    (F : Set (Cslib.QueryComplexity.Block n)).PairwiseDisjoint id

instance {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (F : Finset (Cslib.QueryComplexity.Block n)) : Decidable (IsUSensitiveFamily f x F) :=
  decidable_of_iff
    ((∀ B ∈ F, IsUSensitiveBlock f x B) ∧ ∀ B₁ ∈ F, ∀ B₂ ∈ F, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (by
      simp only [IsUSensitiveFamily, Set.PairwiseDisjoint, Finset.mem_coe, Set.Pairwise,
        Function.onFun, id])

/-- Pointwise `u`-block sensitivity `bs_u(f, x)`. -/
@[expose] def uBlockSensitivityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : ℕ :=
  (Finset.univ.filter (IsUSensitiveFamily f x)).sup Finset.card

/-- `u`-block sensitivity `bs_u(f) = max_x bs_u(f, x)` (Definition 2.3). -/
@[expose] def uBlockSensitivity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  Finset.univ.sup (uBlockSensitivityAt f)

/-- One-sided `u`-block sensitivity `bs_{u, b}(f)` restricted to inputs with `f̃(x) = b`. -/
@[expose] def uBlockSensitivityFor {n : ℕ} (f : Cslib.BooleanFunction n) (b : K3) : ℕ :=
  (Finset.univ.filter fun x => hazardFreeExt f x = b).sup (uBlockSensitivityAt f)

/-- A partial assignment over `K3` (`none` represents `*`, Definition 2.4). -/
abbrev UPartialAssignment (n : ℕ) : Type := Fin n → Option K3

/-- Domain (fixed coordinates) of a `UPartialAssignment`. -/
@[expose] def uSupport {n : ℕ} (p : UPartialAssignment n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (p i).isSome

/-- Size of a `UPartialAssignment`. -/
@[expose] def uAssignmentSize {n : ℕ} (p : UPartialAssignment n) : ℕ :=
  (uSupport p).card

/-- `y` is consistent with a `UPartialAssignment` `p`. -/
@[expose] def UAgrees {n : ℕ} (p : UPartialAssignment n) (y : K3String n) : Prop :=
  ∀ i v, p i = some v → y i = v

instance {n : ℕ} (p : UPartialAssignment n) (y : K3String n) : Decidable (UAgrees p y) :=
  inferInstanceAs (Decidable (∀ i v, p i = some v → y i = v))

/-- `p` forces `f̃` to take value `b ∈ K3` on all consistent inputs. -/
@[expose] def UForces {n : ℕ} (f : Cslib.BooleanFunction n) (p : UPartialAssignment n)
    (b : K3) : Prop :=
  ∀ y : K3String n, UAgrees p y → hazardFreeExt f y = b

instance {n : ℕ} (f : Cslib.BooleanFunction n) (p : UPartialAssignment n) (b : K3) :
    Decidable (UForces f p b) :=
  inferInstanceAs (Decidable (∀ y : K3String n, UAgrees p y → hazardFreeExt f y = b))

/-- `S` is a `u`-certificate for `f` at `x` (equivalently, `x|_S` forces `f̃(x)`). -/
@[expose] def IsUCertificate {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n)
    (S : Finset (Fin n)) : Prop :=
  ∀ y : K3String n, (∀ i ∈ S, y i = x i) → hazardFreeExt f y = hazardFreeExt f x

instance {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) (S : Finset (Fin n)) :
    Decidable (IsUCertificate f x S) :=
  inferInstanceAs (Decidable (∀ y : K3String n, (∀ i ∈ S, y i = x i) →
    hazardFreeExt f y = hazardFreeExt f x))

/-- Restriction of `x : K3String n` to a coordinate set `S`. -/
@[expose] def uRestrict {n : ℕ} (x : K3String n) (S : Finset (Fin n)) : UPartialAssignment n :=
  fun i => if i ∈ S then some (x i) else none

/-- Pointwise `u`-certificate complexity `cc_u(f, x)`. -/
@[expose] def uCertificateComplexityAt {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) : ℕ :=
  (Finset.univ.filter (IsUCertificate f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hy =>
      congrArg (hazardFreeExt f) (funext fun i => hy i (Finset.mem_univ i))⟩⟩
    Finset.card

/-- `u`-certificate complexity `cc_u(f) = max_x cc_u(f, x)` (Definition 2.4). -/
@[expose] def uCertificateComplexity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  Finset.univ.sup (uCertificateComplexityAt f)

/-- One-sided `u`-certificate complexity `cc_u^(b)(f)`. -/
@[expose] def uCertificateComplexityFor {n : ℕ} (f : Cslib.BooleanFunction n) (b : K3) : ℕ :=
  (Finset.univ.filter fun x => hazardFreeExt f x = b).sup (uCertificateComplexityAt f)

theorem isUCertificate_iff_uForces_uRestrict {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : K3String n} {S : Finset (Fin n)} :
    IsUCertificate f x S ↔ UForces f (uRestrict x S) (hazardFreeExt f x) := by
  constructor
  · intro h y hy
    apply h y
    intro i hi
    exact hy i (x i) (by simp [uRestrict, hi])
  · intro h y hy
    apply h y
    intro i v hv
    by_cases hi : i ∈ S
    · simp only [uRestrict, hi, ↓reduceIte, Option.some.injEq] at hv
      rw [← hv, hy i hi]
    · simp [uRestrict, hi] at hv

theorem uCertificateComplexityAt_le {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : K3String n} {S : Finset (Fin n)} (h : IsUCertificate f x S) :
    uCertificateComplexityAt f x ≤ S.card :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem le_uCertificateComplexityAt {n : ℕ} {f : Cslib.BooleanFunction n}
    {x : K3String n} {k : ℕ} (h : ∀ S, IsUCertificate f x S → k ≤ S.card) :
    k ≤ uCertificateComplexityAt f x :=
  Finset.le_inf' _ _ fun _ hS => h _ (Finset.mem_filter.mp hS).2

theorem exists_isUCertificate_card_eq {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    ∃ S, IsUCertificate f x S ∧ S.card = uCertificateComplexityAt f x := by
  have hne : (Finset.univ.filter (IsUCertificate f x)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hy =>
      congrArg (hazardFreeExt f) (funext fun i => hy i (Finset.mem_univ i))⟩⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

/-! ## Randomized and Quantum `u`-Query Complexity -/

/-- Ternary decision trees as a `Cslib.RandomizedCost` model (Definition 2.5). -/
@[expose] def ternaryTreeRandomizedCost (ι β : Type*) :
    Cslib.RandomizedCost (TernaryTree ι β) (ι → K3) β :=
  ⟨TernaryTree.eval, TernaryTree.depth⟩

/-- A randomized ternary decision tree: a finitely supported distribution over ternary trees. -/
abbrev RandomizedUTree (ι β : Type*) : Type _ :=
  Convexity.StdSimplex ℝ (TernaryTree ι β)

/-- Randomized `u`-query complexity `R_u(f)` with error budget `ε` (default `1/3`,
Definition 2.5 of `arXiv:2507.00148`). -/
@[expose] noncomputable def uRandomizedComplexityEps {n : ℕ} (ε : ℝ≥0)
    (f : Cslib.BooleanFunction n) : ℕ :=
  (ternaryTreeRandomizedCost (Fin n) K3).simplexComplexity ε fun x z => z = hazardFreeExt f x

/-- Bounded-error randomized `u`-query complexity `R_u(f) := R_{u, 1/3}(f)`. -/
@[expose] noncomputable def uRandomizedComplexity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  uRandomizedComplexityEps (1 / 3) f

/-- Distributional `u`-query complexity `D_μ(f)` under input distribution `μ` with error `ε`. -/
@[expose] noncomputable def uDistributionalComplexityEps {n : ℕ} (ε : ℝ≥0)
    (μ : Convexity.StdSimplex ℝ (K3String n)) (f : Cslib.BooleanFunction n) : ℕ :=
  (ternaryTreeRandomizedCost (Fin n) K3).simplexDistributionalComplexity ε μ
    fun x z => z = hazardFreeExt f x

/-- Equivalence between `K3` and `ZMod 3`: `0 ↦ 0`, `1 ↦ 1`, `u ↦ 2` (Definition 2.6). -/
@[expose] def k3EquivZMod3 : K3 ≃ ZMod 3 where
  toFun
    | .false => 0
    | .true => 1
    | .unknown => 2
  invFun x :=
    match x.val with
    | 0 => .false
    | 1 => .true
    | _ => .unknown
  left_inv a := by cases a <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- A `T`-query bounded-error quantum `u`-query algorithm (Definition 2.6 of `arXiv:2507.00148`),
using `Cslib.Quantum.ValueState` with `O_x |i⟩|b⟩|w⟩ = |i⟩|b + x_i mod 3⟩|w⟩` (`addStep`). -/
@[expose] def ComputesUQuantum {n : ℕ} (f : Cslib.BooleanFunction n) (T : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W)
    (U : ℕ → Cslib.Quantum.ValueState (Fin n) (ZMod 3) W →ₗᵢ[ℂ]
      Cslib.Quantum.ValueState (Fin n) (ZMod 3) W)
    (ψ₀ : Cslib.Quantum.ValueState (Fin n) (ZMod 3) W)
    (out : Fin n × ZMod 3 × W → K3),
    ‖ψ₀‖ = 1 ∧
      ∀ x : K3String n,
        (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
          (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀
            (fun i => k3EquivZMod3 (x i)) T)
          (Finset.univ.filter fun q => out q = hazardFreeExt f x)

/-- Bounded-error quantum `u`-query complexity `Q_u(f)` (Definition 2.6). -/
@[expose] noncomputable def uQuantumComplexity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {T | ComputesUQuantum f T}

/-- A `T`-query bounded-error Boolean quantum query algorithm using `Cslib.Quantum.State` and
`Cslib.Quantum.phaseOracle`. -/
@[expose] def ComputesBoolQuantum {n : ℕ} (f : Cslib.BooleanFunction n) (T : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W)
    (U : ℕ → Cslib.Quantum.State n W →ₗᵢ[ℂ] Cslib.Quantum.State n W)
    (ψ₀ : Cslib.Quantum.State n W)
    (out : Fin n × Bool × W → Bool),
    ‖ψ₀‖ = 1 ∧
      ∀ x : Cslib.BitString n,
        (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb (Cslib.Quantum.run U ψ₀ x T)
          (Finset.univ.filter fun q => out q = f x)

/-- Bounded-error Boolean quantum query complexity `Q(f)`. -/
@[expose] noncomputable def boolQuantumComplexity {n : ℕ} (f : Cslib.BooleanFunction n) : ℕ :=
  sInf {T | ComputesBoolQuantum f T}

/-! ## Benchmark Boolean Functions -/

/-- `AND_n : {0, 1}^n → {0, 1}`. -/
@[expose] def andFun (n : ℕ) : Cslib.BooleanFunction n :=
  fun x => decide (∀ i : Fin n, x i = true)

/-- `OR_n : {0, 1}^n → {0, 1}`. -/
@[expose] def orFun (n : ℕ) : Cslib.BooleanFunction n :=
  fun x => decide (∃ i : Fin n, x i = true)

/-- `PARITY_n : {0, 1}^n → {0, 1}`. -/
@[expose] def parityFun (n : ℕ) : Cslib.BooleanFunction n :=
  fun x => (Finset.univ.filter fun i : Fin n => x i = true).card % 2 == 1

/-- Majority on `2n + 1` variables (`MAJ_n` in Section 3.2). -/
@[expose] def majFun (n : ℕ) : Cslib.BooleanFunction (2 * n + 1) :=
  fun x => decide (n + 1 ≤ (Finset.univ.filter fun i : Fin (2 * n + 1) => x i = true).card)

/-- Index equivalence `(Fin n ⊕ (Fin n → Bool)) ≃ Fin (n + 2^n)` for `MUX_n`. -/
@[expose] noncomputable def muxIdxEquiv (n : ℕ) : (Fin n ⊕ (Fin n → Bool)) ≃ Fin (n + 2 ^ n) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin (Fin n → Bool))).trans
    (finSumFinEquiv.trans (Equiv.cast (by rw [Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin])))

/-- The multiplexer function `MUX_n : {0, 1}^{n + 2^n} → {0, 1}`. -/
@[expose] noncomputable def muxFun (n : ℕ) : Cslib.BooleanFunction (n + 2 ^ n) :=
  fun x =>
    let s : Fin n → Bool := fun i => x (muxIdxEquiv n (Sum.inl i))
    x (muxIdxEquiv n (Sum.inr s))

/-- The monotone multiplexer function `mMUX_n` on `n + C(n, n/2)` variables (Definition 1.4,
Wegener 1985), defined for `n` with `m = n / 2` (even `n > 0` in the paper). -/
@[expose] noncomputable def mMuxIdxEquiv (n : ℕ) :
    (Fin n ⊕ {s : Cslib.BitString n //
      (Finset.univ.filter fun i => s i = true).card = n / 2}) ≃
      Fin (n + n.choose (n / 2)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin _)).trans
    (finSumFinEquiv.trans (Equiv.cast (by
      have hcard : Fintype.card {s : Cslib.BitString n //
          (Finset.univ.filter fun i => s i = true).card = n / 2} = n.choose (n / 2) := by
        rw [Fintype.card_subtype]
        have hbij : (Finset.univ.filter fun s : Cslib.BitString n =>
            (Finset.univ.filter fun i => s i = true).card = n / 2).card =
            (Finset.powersetCard (n / 2) (Finset.univ : Finset (Fin n))).card := by
          refine Finset.card_bij (fun s _ => Finset.univ.filter fun i => s i = true) ?_ ?_ ?_
          · intro s hs
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
          · intro s₁ _ s₂ _ h
            funext i
            have hi := Finset.ext_iff.mp h i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            cases hs1 : s₁ i <;> cases hs2 : s₂ i <;> simp_all
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa using hS.2
            · ext i; simp
        rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hcard])))

/-- Monotone indexing `mMUX_n` (Definition 1.4). -/
@[expose] noncomputable def mMuxFun (n : ℕ) : Cslib.BooleanFunction (n + n.choose (n / 2)) :=
  fun z =>
    let x : Cslib.BitString n := fun i => z (mMuxIdxEquiv n (Sum.inl i))
    let w := (Finset.univ.filter fun i => x i = true).card
    if hw : w < n / 2 then false
    else if hw' : n / 2 < w then true
    else z (mMuxIdxEquiv n (Sum.inr ⟨x, by omega⟩))

/-- The centered-majority function `cm_n` (Section 5.2): outputs `1` iff the number of `0`s and
the number of `1`s are both in `[n/3, 2n/3]` (equivalently `n / 3 ≤ weight x ≤ n - n / 3` for
`3 ∣ n`). -/
@[expose] def cmFun (n : ℕ) : Cslib.BooleanFunction n :=
  fun x =>
    let ones := (Finset.univ.filter fun i : Fin n => x i = true).card
    let zeros := (Finset.univ.filter fun i : Fin n => x i = false).card
    decide (n ≤ 3 * ones ∧ 3 * ones ≤ 2 * n ∧ n ≤ 3 * zeros ∧ 3 * zeros ≤ 2 * n)

/-- A Boolean function is *monotone* if `x ≤ y` pointwise implies `f x ≤ f y`. -/
@[expose] def IsMonotoneBool {n : ℕ} (f : Cslib.BooleanFunction n) : Prop :=
  ∀ x y : Cslib.BitString n, (∀ i, x i = true → y i = true) → f x = true → f y = true

/-- A Boolean function is *non-degenerate* if it depends on every input variable. -/
@[expose] def IsNonDegenerate {n : ℕ} (f : Cslib.BooleanFunction n) : Prop :=
  ∀ i : Fin n, ∃ x : Cslib.BitString n, f (Function.update x i (!x i)) ≠ f x

/-- Index type for the non-monotone easy function `f_n` of Section 4.4 (`n` selector bits plus
`2^{n+1} - 1` tree-indexed data variables `y_v` for `|v| ≤ n`). -/
abbrev NonMonEasyIdx (n : ℕ) : Type :=
  Fin n ⊕ Σ j : Fin (n + 1), (Fin j.val → Bool)

/-- Cardinality of `NonMonEasyIdx n` is `n + (2^(n+1) - 1)`. -/
theorem card_nonMonEasyIdx (n : ℕ) :
    Fintype.card (NonMonEasyIdx n) = n + (2 ^ (n + 1) - 1) := by
  have hgeom : ∑ j : Fin (n + 1), 2 ^ j.val = 2 ^ (n + 1) - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
  simp only [NonMonEasyIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_bool, hgeom]

/-- Recursive evaluation of `f_n` on selectors `s : Fin n → Bool` and tree variables
`y : (j : Fin (n+1)) → (Fin j → Bool) → Bool` (Section 4.4). -/
@[expose] def nonMonEasyEval :
    (n : ℕ) → (Fin n → Bool) → ((j : Fin (n + 1)) → (Fin j.val → Bool) → Bool) → Bool
  | 0, _, y => y ⟨0, Nat.zero_lt_one⟩ Fin.elim0
  | n + 1, s, y =>
    let root := y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0
    let sTail : Fin n → Bool := fun i => s i.succ
    let yBranch (b : Bool) : (j : Fin (n + 1)) → (Fin j.val → Bool) → Bool :=
      fun j v => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons b v)
    if s 0 = false then root || nonMonEasyEval n sTail (yBranch false)
    else root && nonMonEasyEval n sTail (yBranch true)

/-- The non-monotone easy function `f_n` on `n + 2^{n+1} - 1` variables (Section 4.4). -/
@[expose] noncomputable def nonMonEasyFun (n : ℕ) : Cslib.BooleanFunction (n + (2 ^ (n + 1) - 1)) :=
  let e : NonMonEasyIdx n ≃ Fin (n + (2 ^ (n + 1) - 1)) :=
    (Fintype.equivFin (NonMonEasyIdx n)).trans (Equiv.cast (by rw [card_nonMonEasyIdx]))
  fun x => nonMonEasyEval n (fun i => x (e (Sum.inl i))) (fun j v => x (e (Sum.inr ⟨j, v⟩)))

/-! ## Semantic API Lemmas -/

/-- Coordinatewise evaluation of `ofPartial`. -/
theorem ofPartial_apply {n : ℕ} (p : Cslib.QueryComplexity.PartialAssignment n) (i : Fin n) :
    ofPartial p i = match p i with | none => .unknown | some b => .ofBool b := by
  cases h : p i <;> simp [ofPartial, h]

/-- Cardinality characterization of `unknownCount`. -/
theorem unknownCount_eq_card {n : ℕ} (x : K3String n) :
    unknownCount x = (Finset.univ.filter fun i => x i = .unknown).card := rfl

/-- Membership characterization of `uSensitiveCoords`. -/
theorem mem_uSensitiveCoords {n : ℕ} {f : Cslib.BooleanFunction n} {x : K3String n} {i : Fin n} :
    i ∈ uSensitiveCoords f x ↔ IsUSensitiveCoord f x i := by
  simp only [uSensitiveCoords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Filter characterization of `uSensitiveCoords`. -/
theorem uSensitiveCoords_eq_filter {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    uSensitiveCoords f x = Finset.univ.filter (IsUSensitiveCoord f x) := rfl

/-- Cardinality characterization of `uSensitivityAt`. -/
theorem uSensitivityAt_eq_card {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    uSensitivityAt f x = (uSensitiveCoords f x).card := rfl

/-- Characterization of `IsUSensitiveFamily`. -/
theorem isUSensitiveFamily_iff {n : ℕ} {f : Cslib.BooleanFunction n} {x : K3String n}
    {F : Finset (Cslib.QueryComplexity.Block n)} :
    IsUSensitiveFamily f x F ↔ (∀ B ∈ F, IsUSensitiveBlock f x B) ∧
      (F : Set (Cslib.QueryComplexity.Block n)).PairwiseDisjoint id := Iff.rfl

/-- Supremum characterization of `uBlockSensitivityAt`. -/
theorem uBlockSensitivityAt_eq_sup {n : ℕ} (f : Cslib.BooleanFunction n) (x : K3String n) :
    uBlockSensitivityAt f x = (Finset.univ.filter (IsUSensitiveFamily f x)).sup Finset.card := rfl

/-- Supremum characterization of `uBlockSensitivity`. -/
theorem uBlockSensitivity_eq_sup {n : ℕ} (f : Cslib.BooleanFunction n) :
    uBlockSensitivity f = Finset.univ.sup (uBlockSensitivityAt f) := rfl

/-- Filter characterization of `uSupport`. -/
theorem uSupport_eq_filter {n : ℕ} (p : UPartialAssignment n) :
    uSupport p = Finset.univ.filter fun i => (p i).isSome := rfl

/-- Simplex characterization of `uDistributionalComplexityEps`. -/
theorem uDistributionalComplexityEps_eq {n : ℕ} (ε : ℝ≥0)
    (μ : Convexity.StdSimplex ℝ (K3String n)) (f : Cslib.BooleanFunction n) :
    uDistributionalComplexityEps ε μ f =
      (ternaryTreeRandomizedCost (Fin n) K3).simplexDistributionalComplexity
      ε μ fun x z => z = hazardFreeExt f x := rfl

/-- Infimum characterization of `uQuantumComplexity`. -/
theorem uQuantumComplexity_eq_sInf {n : ℕ} (f : Cslib.BooleanFunction n) :
    uQuantumComplexity f = sInf {T | ComputesUQuantum f T} := rfl

/-- Infimum characterization of `boolQuantumComplexity`. -/
theorem boolQuantumComplexity_eq_sInf {n : ℕ} (f : Cslib.BooleanFunction n) :
    boolQuantumComplexity f = sInf {T | ComputesBoolQuantum f T} := rfl

/-- Evaluation of `andFun`. -/
theorem andFun_apply {n : ℕ} (x : Cslib.BitString n) :
    andFun n x = decide (∀ i : Fin n, x i = true) := rfl

/-- Evaluation of `parityFun`. -/
theorem parityFun_apply {n : ℕ} (x : Cslib.BitString n) :
    parityFun n x = ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 == 1) := rfl

/-- Evaluation of `majFun`. -/
theorem majFun_apply {n : ℕ} (x : Cslib.BitString (2 * n + 1)) :
    majFun n x = decide (n + 1 ≤ (Finset.univ.filter fun i : Fin (2 * n + 1) => x i = true).card) :=
      rfl

/-- Evaluation of `muxFun`. -/
theorem muxFun_apply {n : ℕ} (x : Cslib.BitString (n + 2 ^ n)) :
    muxFun n x = x (muxIdxEquiv n (Sum.inr fun i => x (muxIdxEquiv n (Sum.inl i)))) := rfl

/-- Evaluation of `mMuxFun`. -/
theorem mMuxFun_apply {n : ℕ} (z : Cslib.BitString (n + n.choose (n / 2))) :
    mMuxFun n z =
      let x : Cslib.BitString n := fun i => z (mMuxIdxEquiv n (Sum.inl i))
      let w := (Finset.univ.filter fun i => x i = true).card
      if _ : w < n / 2 then false else if _ : n / 2 < w then true
      else z (mMuxIdxEquiv n (Sum.inr ⟨x, by omega⟩)) := rfl

/-- Evaluation of `cmFun`. -/
theorem cmFun_apply {n : ℕ} (x : Cslib.BitString n) :
    cmFun n x =
      let ones := (Finset.univ.filter fun i : Fin n => x i = true).card
      let zeros := (Finset.univ.filter fun i : Fin n => x i = false).card
      decide (n ≤ 3 * ones ∧ 3 * ones ≤ 2 * n ∧ n ≤ 3 * zeros ∧ 3 * zeros ≤ 2 * n) := rfl

/-- Base case of `nonMonEasyEval`. -/
theorem nonMonEasyEval_zero (s : Fin 0 → Bool) (y : (j : Fin 1) → (Fin j.val → Bool) → Bool) :
    nonMonEasyEval 0 s y = y ⟨0, Nat.zero_lt_one⟩ Fin.elim0 := rfl

/-- Recursive step of `nonMonEasyEval`. -/
theorem nonMonEasyEval_succ (n : ℕ) (s : Fin (n + 1) → Bool)
    (y : (j : Fin (n + 2)) → (Fin j.val → Bool) → Bool) :
    nonMonEasyEval (n + 1) s y =
      if s 0 = false then
        y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 ||
          nonMonEasyEval n (fun i => s i.succ)
            (fun j v => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons false v))
      else
        y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 &&
          nonMonEasyEval n (fun i => s i.succ)
            (fun j v => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons true v)) := rfl

/-- Evaluation of `nonMonEasyFun`. -/
theorem nonMonEasyFun_apply {n : ℕ} (x : Cslib.BitString (n + (2 ^ (n + 1) - 1))) :
    nonMonEasyFun n x =
      let e : NonMonEasyIdx n ≃ Fin (n + (2 ^ (n + 1) - 1)) :=
        (Fintype.equivFin (NonMonEasyIdx n)).trans (Equiv.cast (by rw [card_nonMonEasyIdx]))
      nonMonEasyEval n (fun i => x (e (Sum.inl i))) (fun j v => x (e (Sum.inr ⟨j, v⟩))) := rfl

/-- Semantic characterization of `Cslib.BitString.IsSensitiveCoord`. -/
theorem cslib_isSensitiveCoord_iff {n : ℕ} {f : Cslib.BooleanFunction n} {x : Cslib.BitString n}
    {i : Fin n} :
    Cslib.BitString.IsSensitiveCoord f x i ↔ f (Function.update x i (!x i)) ≠ f x := Iff.rfl

/-- Cardinality characterization of `Cslib.BitString.sensitivityAt`. -/
theorem cslib_sensitivityAt_eq_card {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    Cslib.BitString.sensitivityAt f x = (Cslib.BitString.sensitiveCoords f x).card := rfl

end Papers.arxiv_2507_00148
