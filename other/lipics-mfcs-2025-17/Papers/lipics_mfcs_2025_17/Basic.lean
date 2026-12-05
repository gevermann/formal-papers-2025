module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Foundations for Query Complexity Under Uncertainty

Core definitions for query complexity of Boolean functions in the presence of uncertainty
(`Kleene.Value`, hazard-free extensions, ternary decision trees, u-sensitivity, u-block sensitivity,
u-certificate complexity, and randomized u-query complexity).

Builds directly on `Cslib.Logic.Kleene.Value`, `Cslib.DecisionTree`, and
`Cslib.RandomizedDecisionTree`.
-/

open scoped NNReal

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Unknown Coordinates and Resolutions -/

/-- Number of unknown (`Value.unknown`) positions in a ternary input. -/
@[expose] def numUnknown {ι : Type*} [Fintype ι] (x : ι → Value) : ℕ :=
  (Finset.univ.filter fun i => x i = .unknown).card

theorem numUnknown_eq_card {ι : Type*} [Fintype ι] (x : ι → Value) :
    numUnknown x = (Finset.univ.filter fun i => x i = .unknown).card :=
  rfl

@[simp] theorem numUnknown_ofBool {ι : Type*} [Fintype ι] (x : ι → Bool) :
    numUnknown (Value.ofBool ∘ x) = 0 := by
  simp [numUnknown]

theorem numUnknown_le_card {ι : Type*} [Fintype ι] (x : ι → Value) :
    numUnknown x ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-! ### Resolutions and Hazard-Free Extensions (Definition 2) -/

/-- The set of Boolean resolutions `Res(x)` consistent with all definite bits of `x`. -/
@[expose] def resolutions {ι : Type*} (x : ι → Value) : Set (ι → Bool) :=
  {y | ∀ i b, x i = Value.ofBool b → y i = b}

theorem mem_resolutions_iff {ι : Type*} {x : ι → Value} {y : ι → Bool} :
    y ∈ resolutions x ↔ ∀ i b, x i = Value.ofBool b → y i = b :=
  Iff.rfl

instance decidableMemResolutions {ι : Type*} [Fintype ι] (x : ι → Value) (y : ι → Bool) :
    Decidable (y ∈ resolutions x) :=
  decidable_of_iff (∀ i (b : Bool), x i = Value.ofBool b → y i = b) mem_resolutions_iff.symm

/-- Default Boolean completion replacing all unknown bits of `x` with `b`. -/
@[expose] def resolveWith {ι : Type*} (b : Bool) (x : ι → Value) : ι → Bool :=
  fun i => match x i with
    | .false => false
    | .true => true
    | .unknown => b

theorem resolveWith_apply {ι : Type*} (b : Bool) (x : ι → Value) (i : ι) :
    resolveWith b x i = match x i with | .false => false | .true => true | .unknown => b :=
  rfl

@[simp] theorem resolveWith_apply_ofBool {ι : Type*} (b c : Bool) (x : ι → Value) {i : ι}
    (hx : x i = Value.ofBool c) : resolveWith b x i = c := by
  cases c <;> simp [resolveWith, hx]

@[simp] theorem resolveWith_apply_unknown {ι : Type*} (b : Bool) (x : ι → Value) {i : ι}
    (hx : x i = .unknown) : resolveWith b x i = b := by
  simp [resolveWith, hx]

@[simp] theorem resolveWith_apply_false {ι : Type*} (b : Bool) (x : ι → Value) {i : ι}
    (hx : x i = .false) : resolveWith b x i = false :=
  resolveWith_apply_ofBool b false x hx

@[simp] theorem resolveWith_apply_true {ι : Type*} (b : Bool) (x : ι → Value) {i : ι}
    (hx : x i = .true) : resolveWith b x i = true :=
  resolveWith_apply_ofBool b true x hx

theorem resolveWith_mem_resolutions {ι : Type*} (b : Bool) (x : ι → Value) :
    resolveWith b x ∈ resolutions x := by
  intro i c hxc
  exact resolveWith_apply_ofBool b c x hxc

theorem resolutions_nonempty {ι : Type*} (x : ι → Value) : (resolutions x).Nonempty :=
  ⟨resolveWith false x, resolveWith_mem_resolutions false x⟩

@[simp] theorem resolutions_ofBool {ι : Type*} (y : ι → Bool) :
    resolutions (Value.ofBool ∘ y) = {y} := by
  ext z
  simp only [resolutions, Set.mem_ofPred_eq, Function.comp_apply, Value.ofBool_inj,
    Set.mem_singleton_iff]
  constructor
  · intro h; funext i; exact h i (y i) rfl
  · rintro rfl i b rfl; rfl

theorem resolutions_mono {ι : Type*} {x x' : ι → Value}
    (h : ∀ i, Value.InfoLE (x i) (x' i)) : resolutions x' ⊆ resolutions x := by
  intro y hy i b hxi
  apply hy i b
  exact Value.ofBool_infoLE_iff.mp (hxi ▸ h i)

/-- **Definition 2 (Hazard-free extension)**: `hfExt f x` is `Value.ofBool b` iff `f y = b` for all
resolutions `y ∈ Res(x)`, and `Value.unknown` otherwise. -/
noncomputable def hfExt {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Value) : Value := by
  classical
  exact if ∀ y ∈ resolutions x, f y = true then .true
  else if ∀ y ∈ resolutions x, f y = false then .false
  else .unknown

theorem hfExt_eq_true_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Value} :
    hfExt f x = .true ↔ ∀ y ∈ resolutions x, f y = true := by
  classical
  unfold hfExt
  split_ifs with ht hf
  · exact ⟨fun _ => ht, fun _ => rfl⟩
  · simp [ht]
  · simp [ht]

theorem hfExt_eq_false_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Value} :
    hfExt f x = .false ↔ ∀ y ∈ resolutions x, f y = false := by
  classical
  unfold hfExt
  split_ifs with ht hf
  · constructor
    · intro h; simp at h
    · intro hf'
      obtain ⟨y, hy⟩ := resolutions_nonempty x
      have := ht y hy
      have := hf' y hy
      simp_all
  · exact ⟨fun _ => hf, fun _ => rfl⟩
  · simp [hf]

theorem hfExt_eq_ofBool_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Value} {b : Bool} :
    hfExt f x = Value.ofBool b ↔ ∀ y ∈ resolutions x, f y = b := by
  cases b
  · exact hfExt_eq_false_iff
  · exact hfExt_eq_true_iff

theorem hfExt_eq_unknown_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Value} :
    hfExt f x = .unknown ↔
      (∃ y₀ ∈ resolutions x, f y₀ = false) ∧ (∃ y₁ ∈ resolutions x, f y₁ = true) := by
  classical
  unfold hfExt
  split_ifs with ht hf
  · refine ⟨False.elim, ?_⟩
    rintro ⟨⟨y₀, hy₀, hf0⟩, _⟩
    have := ht y₀ hy₀
    simp_all
  · refine ⟨False.elim, ?_⟩
    rintro ⟨_, ⟨y₁, hy₁, hf1⟩⟩
    have := hf y₁ hy₁
    simp_all
  · simp only [true_iff]
    push Not at ht hf
    obtain ⟨y₀, hy₀, hyf0⟩ := ht
    obtain ⟨y₁, hy₁, hyf1⟩ := hf
    exact ⟨⟨y₀, hy₀, by cases h : f y₀ <;> simp_all⟩,
      ⟨y₁, hy₁, by cases h : f y₁ <;> simp_all⟩⟩

@[simp] theorem hfExt_ofBool {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    hfExt f (Value.ofBool ∘ x) = Value.ofBool (f x) := by
  rw [hfExt_eq_ofBool_iff, resolutions_ofBool]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]

/-- Hazard-free extension is monotone in the Kleene information order `⊑`. -/
theorem hfExt_infoLE_mono {ι : Type*} (f : (ι → Bool) → Bool) {x x' : ι → Value}
    (h : ∀ i, Value.InfoLE (x i) (x' i)) :
    Value.InfoLE (hfExt f x) (hfExt f x') := by
  cases hx : hfExt f x with
  | unknown => exact Value.unknown_infoLE _
  | true =>
    have ht := hfExt_eq_true_iff.mp hx
    rw [hfExt_eq_true_iff.mpr fun y hy => ht y (resolutions_mono h hy)]
    exact Value.InfoLE.refl _
  | false =>
    have hf' := hfExt_eq_false_iff.mp hx
    rw [hfExt_eq_false_iff.mpr fun y hy => hf' y (resolutions_mono h hy)]
    exact Value.InfoLE.refl _

/-- Alternative characterization of `hfExt`: it is a natural extension (monotone in `⊑` and
extending `Value.ofBool ∘ f`). -/
def IsNaturalExtension {ι : Type*} (f : (ι → Bool) → Bool) (g : (ι → Value) → Value) : Prop :=
  (∀ x x', (∀ i, Value.InfoLE (x i) (x' i)) → Value.InfoLE (g x) (g x')) ∧
    ∀ z, g (Value.ofBool ∘ z) = Value.ofBool (f z)

theorem hfExt_isNaturalExtension {ι : Type*} (f : (ι → Bool) → Bool) :
    IsNaturalExtension f (hfExt f) :=
  ⟨fun _ _ h => hfExt_infoLE_mono f h, hfExt_ofBool f⟩

/-- `hfExt f` is the greatest natural extension of `f` in the instability order `⊑`. -/
theorem infoLE_hfExt_of_isNaturalExtension {ι : Type*} {f : (ι → Bool) → Bool}
    {g : (ι → Value) → Value} (hg : IsNaturalExtension f g) (x : ι → Value) :
    Value.InfoLE (g x) (hfExt f x) := by
  cases hgx : g x with
  | unknown => exact Value.unknown_infoLE _
  | true =>
    have hfx : hfExt f x = .true := by
      rw [hfExt_eq_true_iff]
      intro y hy
      have hinfo : ∀ i, Value.InfoLE (x i) ((Value.ofBool ∘ y) i) := fun i => by
        dsimp only [Function.comp_apply]
        cases hxi : x i with
        | unknown => exact Value.unknown_infoLE _
        | true => rw [hy i true hxi]; exact Value.InfoLE.refl _
        | false => rw [hy i false hxi]; exact Value.InfoLE.refl _
      have hle := hg.1 x (Value.ofBool ∘ y) hinfo
      rw [hgx, hg.2] at hle
      exact Value.ofBool_injective (Value.true_infoLE_iff.mp hle)
    rw [hfx]
    exact Value.InfoLE.refl _
  | false =>
    have hfx : hfExt f x = .false := by
      rw [hfExt_eq_false_iff]
      intro y hy
      have hinfo : ∀ i, Value.InfoLE (x i) ((Value.ofBool ∘ y) i) := fun i => by
        dsimp only [Function.comp_apply]
        cases hxi : x i with
        | unknown => exact Value.unknown_infoLE _
        | true => rw [hy i true hxi]; exact Value.InfoLE.refl _
        | false => rw [hy i false hxi]; exact Value.InfoLE.refl _
      have hle := hg.1 x (Value.ofBool ∘ y) hinfo
      rw [hgx, hg.2] at hle
      exact Value.ofBool_injective (Value.false_infoLE_iff.mp hle)
    rw [hfx]
    exact Value.InfoLE.refl _

/-- Combine two definite/unknown values as the resolution meet over a `u`-branch:
if both agree on `b`, return `b`; otherwise return `Value.unknown`. -/
@[expose] def combineU : Value → Value → Value
  | .true, .true => .true
  | .false, .false => .false
  | _, _ => .unknown

@[simp] theorem combineU_self (v : Value) : combineU v v = v := by
  cases v <;> rfl

@[simp] theorem combineU_false_true : combineU .false .true = .unknown := rfl

@[simp] theorem combineU_true_false : combineU .true .false = .unknown := rfl

@[simp] theorem combineU_unknown_left (v : Value) : combineU .unknown v = .unknown := by
  cases v <;> rfl

@[simp] theorem combineU_unknown_right (v : Value) : combineU v .unknown = .unknown := by
  cases v <;> rfl

theorem combineU_eq_ofBool_iff {a b : Value} {c : Bool} :
    combineU a b = Value.ofBool c ↔ a = Value.ofBool c ∧ b = Value.ofBool c := by
  cases a <;> cases b <;> cases c <;> simp [combineU]

theorem hfExt_update_unknown {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (x : ι → Value) (i : ι) :
    hfExt f (Function.update x i .unknown) =
      combineU (hfExt f (Function.update x i .false))
        (hfExt f (Function.update x i .true)) := by
  have hres (y : ι → Bool) :
      y ∈ resolutions (Function.update x i .unknown) ↔
        (y i = false ∧ y ∈ resolutions (Function.update x i .false)) ∨
        (y i = true ∧ y ∈ resolutions (Function.update x i .true)) := by
    simp only [mem_resolutions_iff]
    constructor
    · intro hy
      cases hyi : y i
      · refine Or.inl ⟨rfl, fun j b hj => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self] at hj
          change Value.ofBool false = Value.ofBool b at hj
          exact hyi.trans (Value.ofBool_injective hj)
        · exact hy j b (by simpa [Function.update_of_ne hji] using hj)
      · refine Or.inr ⟨rfl, fun j b hj => ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self] at hj
          change Value.ofBool true = Value.ofBool b at hj
          exact hyi.trans (Value.ofBool_injective hj)
        · exact hy j b (by simpa [Function.update_of_ne hji] using hj)
    · rintro (⟨hyi, hy⟩ | ⟨hyi, hy⟩) j b hj
      · by_cases hji : j = i
        · subst hji; simp at hj
        · exact hy j b (by simpa [Function.update_of_ne hji] using hj)
      · by_cases hji : j = i
        · subst hji; simp at hj
        · exact hy j b (by simpa [Function.update_of_ne hji] using hj)
  cases hc : combineU (hfExt f (Function.update x i .false))
      (hfExt f (Function.update x i .true)) with
  | true =>
    obtain ⟨ht0, ht1⟩ := (combineU_eq_ofBool_iff (c := true)).mp hc
    rw [hfExt_eq_true_iff]
    intro y hy
    rcases (hres y).mp hy with ⟨_, hy0⟩ | ⟨_, hy1⟩
    · exact hfExt_eq_true_iff.mp ht0 y hy0
    · exact hfExt_eq_true_iff.mp ht1 y hy1
  | false =>
    obtain ⟨hf0, hf1⟩ := (combineU_eq_ofBool_iff (c := false)).mp hc
    rw [hfExt_eq_false_iff]
    intro y hy
    rcases (hres y).mp hy with ⟨_, hy0⟩ | ⟨_, hy1⟩
    · exact hfExt_eq_false_iff.mp hf0 y hy0
    · exact hfExt_eq_false_iff.mp hf1 y hy1
  | unknown =>
    rw [hfExt_eq_unknown_iff]
    have h0sub : resolutions (Function.update x i .false) ⊆
        resolutions (Function.update x i .unknown) :=
      resolutions_mono fun j => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Value.InfoLE.refl]
    have h1sub : resolutions (Function.update x i .true) ⊆
        resolutions (Function.update x i .unknown) :=
      resolutions_mono fun j => by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Value.InfoLE.refl]
    cases h0 : hfExt f (Function.update x i .false) with
    | unknown =>
      obtain ⟨⟨y0, hy0, hf0⟩, ⟨y1, hy1, hf1⟩⟩ := hfExt_eq_unknown_iff.mp h0
      exact ⟨⟨y0, h0sub hy0, hf0⟩, ⟨y1, h0sub hy1, hf1⟩⟩
    | true =>
      have h1ne : hfExt f (Function.update x i .true) ≠ .true := by
        intro h1; rw [h0, h1] at hc; simp [combineU] at hc
      obtain ⟨y1, hy1⟩ := resolutions_nonempty (Function.update x i .false)
      have hy1f := hfExt_eq_true_iff.mp h0 y1 hy1
      cases h1 : hfExt f (Function.update x i .true) with
      | true => exact absurd h1 h1ne
      | false =>
        obtain ⟨y0, hy0⟩ := resolutions_nonempty (Function.update x i .true)
        exact ⟨⟨y0, h1sub hy0, hfExt_eq_false_iff.mp h1 y0 hy0⟩, ⟨y1, h0sub hy1, hy1f⟩⟩
      | unknown =>
        obtain ⟨⟨y0, hy0, hf0⟩, ⟨y1', hy1', hf1'⟩⟩ := hfExt_eq_unknown_iff.mp h1
        exact ⟨⟨y0, h1sub hy0, hf0⟩, ⟨y1', h1sub hy1', hf1'⟩⟩
    | false =>
      obtain ⟨y0, hy0⟩ := resolutions_nonempty (Function.update x i .false)
      have hy0f := hfExt_eq_false_iff.mp h0 y0 hy0
      cases h1 : hfExt f (Function.update x i .true) with
      | false => rw [h0, h1] at hc; simp [combineU] at hc
      | true =>
        obtain ⟨y1, hy1⟩ := resolutions_nonempty (Function.update x i .true)
        exact ⟨⟨y0, h0sub hy0, hy0f⟩, ⟨y1, h1sub hy1, hfExt_eq_true_iff.mp h1 y1 hy1⟩⟩
      | unknown =>
        obtain ⟨⟨y0', hy0', hf0'⟩, ⟨y1', hy1', hf1'⟩⟩ := hfExt_eq_unknown_iff.mp h1
        exact ⟨⟨y0', h1sub hy0', hf0'⟩, ⟨y1', h1sub hy1', hf1'⟩⟩

/-! ### Prime Implicants and Prime Implicates -/

/-- A Boolean partial assignment on coordinate type `ι`: `some b` fixes coordinate `i` to `b`;
`none` leaves it free. Generalizes `Cslib.QueryComplexity.PartialAssignment` to arbitrary `ι`. -/
abbrev PartialAssign (ι : Type*) : Type _ := ι → Option Bool

/-- The coordinates fixed by a partial assignment `p : PartialAssign ι`. -/
@[expose] def supportBool {ι : Type*} [Fintype ι] (p : PartialAssign ι) : Finset ι :=
  Finset.univ.filter fun i => (p i).isSome

@[simp] theorem mem_supportBool {ι : Type*} [Fintype ι] {p : PartialAssign ι} {i : ι} :
    i ∈ supportBool p ↔ (p i).isSome := by
  simp [supportBool]

/-- `x : ι → Bool` is consistent with partial assignment `p`. -/
@[expose] def AgreesBool {ι : Type*} (p : PartialAssign ι) (x : ι → Bool) : Prop :=
  ∀ i b, p i = some b → x i = b

instance instDecidableAgreesBool {ι : Type*} [Fintype ι] (p : PartialAssign ι) (x : ι → Bool) :
    Decidable (AgreesBool p x) :=
  inferInstanceAs (Decidable (∀ i b, p i = some b → x i = b))

/-- Partial assignment `p` forces `f` to Boolean value `b`. -/
@[expose] def ForcesBool {ι : Type*} (f : (ι → Bool) → Bool) (p : PartialAssign ι)
    (b : Bool) : Prop :=
  ∀ x, AgreesBool p x → f x = b

instance instDecidableForcesBool {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (p : PartialAssign ι) (b : Bool) :
    Decidable (ForcesBool f p b) :=
  inferInstanceAs (Decidable (∀ x, AgreesBool p x → f x = b))

/-- Sub-assignment order `q ≤ p` (each fixed literal in `q` is also fixed in `p`). -/
@[expose] def SubAssign {ι : Type*} (q p : PartialAssign ι) : Prop :=
  ∀ i b, q i = some b → p i = some b

instance instDecidableSubAssign {ι : Type*} [Fintype ι] (q p : PartialAssign ι) :
    Decidable (SubAssign q p) :=
  inferInstanceAs (Decidable (∀ i b, q i = some b → p i = some b))

theorem SubAssign.subset_support {ι : Type*} [Fintype ι] {q p : PartialAssign ι}
    (h : SubAssign q p) : supportBool q ⊆ supportBool p := by
  intro i hi
  rw [mem_supportBool, Option.isSome_iff_exists] at hi ⊢
  obtain ⟨b, hb⟩ := hi
  exact ⟨b, h i b hb⟩

theorem card_lt_of_strictSubAssign {ι : Type*} [Fintype ι] {q p : PartialAssign ι}
    (h : SubAssign q p) (hne : q ≠ p) : (supportBool q).card < (supportBool p).card := by
  refine Finset.card_lt_card ⟨h.subset_support, fun hsub => hne ?_⟩
  funext i
  cases hqi : q i with
  | some b => exact (h i b hqi).symm
  | none =>
    cases hpi : p i with
    | none => rfl
    | some b =>
      have hi : i ∈ supportBool p := mem_supportBool.mpr (by simp [hpi])
      have := mem_supportBool.mp (hsub hi)
      simp [hqi] at this

/-- Embedding a `PartialAssign` into a ternary input (`none ↦ Value.unknown`, `some b ↦ ofBool b`).
-/
@[expose] def ofPartialAssign {ι : Type*} (p : PartialAssign ι) : ι → Value :=
  fun i => Value.toOption.symm (p i)

@[simp] theorem ofPartialAssign_apply {ι : Type*} (p : PartialAssign ι) (i : ι) :
    ofPartialAssign p i = Value.toOption.symm (p i) :=
  rfl

theorem toOption_ofPartialAssign {ι : Type*} (p : PartialAssign ι) (i : ι) :
    Value.toOption (ofPartialAssign p i) = p i :=
  Value.toOption.apply_symm_apply (p i)

@[simp] theorem resolutions_ofPartialAssign {ι : Type*} (p : PartialAssign ι) :
    resolutions (ofPartialAssign p) = {x | AgreesBool p x} := by
  ext x
  simp only [mem_resolutions_iff, Set.mem_ofPred_eq, AgreesBool, ofPartialAssign]
  constructor
  · intro hx i b hb
    exact hx i b (by simp [hb])
  · intro hx i b hpb
    apply hx i b
    cases hp : p i <;> simp_all

@[simp] theorem hfExt_ofPartialAssign_eq_ofBool_iff {ι : Type*} (f : (ι → Bool) → Bool)
    (p : PartialAssign ι) (b : Bool) :
    hfExt f (ofPartialAssign p) = Value.ofBool b ↔ ForcesBool f p b := by
  rw [hfExt_eq_ofBool_iff, resolutions_ofPartialAssign]
  rfl

/-- An implicant of `f` is a consistent set of literals (partial assignment) forcing `f = true`. -/
@[expose] def IsImplicant {ι : Type*} (f : (ι → Bool) → Bool) (p : PartialAssign ι) : Prop :=
  ForcesBool f p true

/-- An implicate of `f` is a consistent set of literals (partial assignment) forcing `f = false`. -/
@[expose] def IsImplicate {ι : Type*} (f : (ι → Bool) → Bool) (p : PartialAssign ι) : Prop :=
  ForcesBool f p false

theorem isImplicant_iff_hfExt {ι : Type*} {f : (ι → Bool) → Bool} {p : PartialAssign ι} :
    IsImplicant f p ↔ hfExt f (ofPartialAssign p) = .true :=
  (hfExt_ofPartialAssign_eq_ofBool_iff f p true).symm

theorem isImplicate_iff_hfExt {ι : Type*} {f : (ι → Bool) → Bool} {p : PartialAssign ι} :
    IsImplicate f p ↔ hfExt f (ofPartialAssign p) = .false :=
  (hfExt_ofPartialAssign_eq_ofBool_iff f p false).symm

/-- A prime implicant of `f`: an implicant with no proper sub-implicant. -/
@[expose] def IsPrimeImplicant {ι : Type*} (f : (ι → Bool) → Bool) (p : PartialAssign ι) : Prop :=
  IsImplicant f p ∧ ∀ q, SubAssign q p → IsImplicant f q → q = p

/-- A prime implicate of `f`: an implicate with no proper sub-implicate. -/
@[expose] def IsPrimeImplicate {ι : Type*} (f : (ι → Bool) → Bool) (p : PartialAssign ι) : Prop :=
  IsImplicate f p ∧ ∀ q, SubAssign q p → IsImplicate f q → q = p

/-- Maximum size of a prime implicant of `f` (`k₁`), or `0` if none exists (`f ≡ false`). -/
noncomputable def maxPrimeImplicantSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (IsPrimeImplicant f)).sup fun p => (supportBool p).card

/-- Maximum size of a prime implicate of `f` (`k₂`), or `0` if none exists (`f ≡ true`). -/
noncomputable def maxPrimeImplicateSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (IsPrimeImplicate f)).sup fun p => (supportBool p).card

theorem maxPrimeImplicantSize_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {k : ℕ}
    (h : ∀ p, IsPrimeImplicant f p → (supportBool p).card ≤ k) :
    maxPrimeImplicantSize f ≤ k := by
  classical
  exact Finset.sup_le fun p hp => h p (Finset.mem_filter.mp hp).2

theorem maxPrimeImplicateSize_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {k : ℕ}
    (h : ∀ p, IsPrimeImplicate f p → (supportBool p).card ≤ k) :
    maxPrimeImplicateSize f ≤ k := by
  classical
  exact Finset.sup_le fun p hp => h p (Finset.mem_filter.mp hp).2

theorem card_le_maxPrimeImplicantSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {p : PartialAssign ι} (hp : IsPrimeImplicant f p) :
    (supportBool p).card ≤ maxPrimeImplicantSize f := by
  classical
  exact Finset.le_sup (f := fun p : PartialAssign ι => (supportBool p).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

theorem card_le_maxPrimeImplicateSize {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {p : PartialAssign ι} (hp : IsPrimeImplicate f p) :
    (supportBool p).card ≤ maxPrimeImplicateSize f := by
  classical
  exact Finset.le_sup (f := fun p : PartialAssign ι => (supportBool p).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)

theorem exists_primeImplicant_sub {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} {p : PartialAssign ι} (hp : IsImplicant f p) :
    ∃ q, SubAssign q p ∧ IsPrimeImplicant f q := by
  have := Fintype.ofFinite ι
  classical
  let S : Finset (PartialAssign ι) :=
    Finset.univ.filter fun q => SubAssign q p ∧ IsImplicant f q
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun _ _ h => h, hp⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun q => (supportBool q).card) hS
  obtain ⟨hqp, hqimp⟩ := (Finset.mem_filter.mp hqS).2
  refine ⟨q, hqp, hqimp, fun r hrq hrimp => ?_⟩
  by_contra hne
  have hlt := card_lt_of_strictSubAssign hrq hne
  have hrS : r ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, fun i b h => hqp i b (hrq i b h), hrimp⟩
  have hle := hqmin r hrS
  omega

theorem exists_primeImplicate_sub {ι : Type*} [Finite ι]
    {f : (ι → Bool) → Bool} {p : PartialAssign ι} (hp : IsImplicate f p) :
    ∃ q, SubAssign q p ∧ IsPrimeImplicate f q := by
  have := Fintype.ofFinite ι
  classical
  let S : Finset (PartialAssign ι) :=
    Finset.univ.filter fun q => SubAssign q p ∧ IsImplicate f q
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun _ _ h => h, hp⟩⟩
  obtain ⟨q, hqS, hqmin⟩ := S.exists_min_image (fun q => (supportBool q).card) hS
  obtain ⟨hqp, hqimp⟩ := (Finset.mem_filter.mp hqS).2
  refine ⟨q, hqp, hqimp, fun r hrq hrimp => ?_⟩
  by_contra hne
  have hlt := card_lt_of_strictSubAssign hrq hne
  have hrS : r ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ r, fun i b h => hqp i b (hrq i b h), hrimp⟩
  have hle := hqmin r hrS
  omega

/-- Every implicant and every implicate share a common variable in their supports. -/
theorem implicant_inter_implicate_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {p q : PartialAssign ι}
    (hp : IsImplicant f p) (hq : IsImplicate f q) :
    (supportBool p ∩ supportBool q).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hempty
  let x : ι → Bool := fun i => match p i with
    | some b => b
    | none => match q i with
      | some c => c
      | none => false
  have hpx : AgreesBool p x := fun i b hb => by simp [x, hb]
  have hqx : AgreesBool q x := fun i c hc => by
    have hnot : i ∉ supportBool p := fun hi =>
      hempty i (Finset.mem_inter.mpr ⟨hi, mem_supportBool.mpr (by simp [hc])⟩)
    rw [mem_supportBool, Option.isSome_iff_exists] at hnot
    cases hpi : p i with
    | some b => exact absurd ⟨b, hpi⟩ hnot
    | none => simp [x, hpi, hc]
  have := hp x hpx
  have := hq x hqx
  simp_all

/-! ### Ternary Decision Trees (Definition 13) -/

/-- A deterministic ternary decision tree over input variables `ι` with outputs in `β`.
Each internal node queries a variable `i : ι` and branches on `false`, `true`, and `unknown`. -/
inductive TernaryTree (ι : Type*) (β : Type*) where
  | leaf (b : β)
  | node (i : ι) (ifFalse ifTrue ifUnknown : TernaryTree ι β)

namespace TernaryTree

variable {ι β : Type*}

/-- Output of a ternary decision tree on input `x : ι → Value`. -/
@[expose] def eval : TernaryTree ι β → (ι → Value) → β
  | leaf b, _ => b
  | node i t₀ t₁ tᵤ, x =>
    match x i with
    | .false => t₀.eval x
    | .true => t₁.eval x
    | .unknown => tᵤ.eval x

/-- Worst-case query depth of a ternary decision tree. -/
@[expose] def depth : TernaryTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ tᵤ => max t₀.depth (max t₁.depth tᵤ.depth) + 1

/-- Number of structural leaves in a ternary decision tree (tree size). -/
@[expose] def leafCount : TernaryTree ι β → ℕ
  | leaf _ => 1
  | node _ t₀ t₁ tᵤ => t₀.leafCount + t₁.leafCount + tᵤ.leafCount

/-- Number of internal nodes in a ternary decision tree. -/
@[expose] def nodeCount : TernaryTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ tᵤ => t₀.nodeCount + t₁.nodeCount + tᵤ.nodeCount + 1

@[simp] theorem eval_leaf (b : β) (x : ι → Value) : (leaf b).eval x = b := rfl

@[simp] theorem eval_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) (x : ι → Value) :
    (node i t₀ t₁ tᵤ).eval x = match x i with
      | .false => t₀.eval x
      | .true => t₁.eval x
      | .unknown => tᵤ.eval x := rfl

@[simp] theorem depth_leaf (b : β) : (leaf b : TernaryTree ι β).depth = 0 := rfl

@[simp] theorem depth_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) :
    (node i t₀ t₁ tᵤ).depth = max t₀.depth (max t₁.depth tᵤ.depth) + 1 := rfl

@[simp] theorem leafCount_leaf (b : β) : (leaf b : TernaryTree ι β).leafCount = 1 := rfl

@[simp] theorem leafCount_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) :
    (node i t₀ t₁ tᵤ).leafCount = t₀.leafCount + t₁.leafCount + tᵤ.leafCount := rfl

@[simp] theorem nodeCount_leaf (b : β) : (leaf b : TernaryTree ι β).nodeCount = 0 := rfl

@[simp] theorem nodeCount_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) :
    (node i t₀ t₁ tᵤ).nodeCount = t₀.nodeCount + t₁.nodeCount + tᵤ.nodeCount + 1 := rfl

theorem leafCount_pos (t : TernaryTree ι β) : 0 < t.leafCount := by
  induction t with
  | leaf => exact Nat.zero_lt_one
  | node _ _ _ _ ih₀ _ _ => exact Nat.add_pos_left (Nat.add_pos_left ih₀ _) _

/-- A ternary tree has `2 * nodeCount + 1` structural leaves. -/
theorem leafCount_eq_two_mul_nodeCount_add_one (t : TernaryTree ι β) :
    t.leafCount = 2 * t.nodeCount + 1 := by
  induction t with
  | leaf => rfl
  | node _ t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp only [leafCount_node, nodeCount_node, ih₀, ih₁, ihᵤ]
    omega

/-- Relabel the leaves of a ternary decision tree. -/
@[expose] def map {γ : Type*} (f : β → γ) : TernaryTree ι β → TernaryTree ι γ
  | leaf b => leaf (f b)
  | node i t₀ t₁ tᵤ => node i (t₀.map f) (t₁.map f) (tᵤ.map f)

@[simp] theorem eval_map {γ : Type*} (f : β → γ) (t : TernaryTree ι β) (x : ι → Value) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    cases h : x i <;> simp [map, h, ih₀, ih₁, ihᵤ]

@[simp] theorem depth_map {γ : Type*} (f : β → γ) (t : TernaryTree ι β) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih₀ ih₁ ihᵤ => simp [map, ih₀, ih₁, ihᵤ]

@[simp] theorem leafCount_map {γ : Type*} (f : β → γ) (t : TernaryTree ι β) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih₀ ih₁ ihᵤ => simp [map, ih₀, ih₁, ihᵤ]

/-- Sequential composition of ternary trees: replace each leaf `b` with `k b`. -/
@[expose] def bind {γ : Type*} : TernaryTree ι β → (β → TernaryTree ι γ) → TernaryTree ι γ
  | leaf b, k => k b
  | node i t₀ t₁ tᵤ, k => node i (t₀.bind k) (t₁.bind k) (tᵤ.bind k)

@[simp] theorem eval_bind {γ : Type*} (t : TernaryTree ι β) (k : β → TernaryTree ι γ)
    (x : ι → Value) : (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    cases h : x i <;> simp [bind, h, ih₀, ih₁, ihᵤ]

theorem depth_bind_le {γ : Type*} (t : TernaryTree ι β) (k : β → TernaryTree ι γ)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) : (t.bind k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [bind] using hk b
  | node _ _ _ _ ih₀ ih₁ ihᵤ =>
    simp only [bind, depth_node]
    omega

theorem leafCount_bind_le {γ : Type*} (t : TernaryTree ι β) (k : β → TernaryTree ι γ)
    {s : ℕ} (hk : ∀ b, (k b).leafCount ≤ s) : (t.bind k).leafCount ≤ t.leafCount * s := by
  induction t with
  | leaf b => simpa [bind] using hk b
  | node _ _ _ _ ih₀ ih₁ ihᵤ =>
    simp only [bind, leafCount_node]
    nlinarith

/-- Total computing predicate on all ternary inputs. -/
@[expose] def Computes (t : TernaryTree ι β) (g : (ι → Value) → β) : Prop :=
  ∀ x, t.eval x = g x

/-- Promise computing predicate on a subset `S` of ternary inputs. -/
@[expose] def ComputesOn (t : TernaryTree ι β) (S : Set (ι → Value)) (g : (ι → Value) → β) :
    Prop :=
  ∀ x ∈ S, t.eval x = g x

/-- Project a ternary tree onto its Boolean branches (`false`/`true`), ignoring `unknown`. -/
@[expose] def toBinary (uDefault : β) : TernaryTree ι β → DecisionTree ι β
  | leaf b => .leaf b
  | node i t₀ t₁ _ => .node i (t₀.toBinary uDefault) (t₁.toBinary uDefault)

theorem eval_toBinary (uDefault : β) (t : TernaryTree ι β) (x : ι → Bool) :
    (t.toBinary uDefault).eval x = t.eval (Value.ofBool ∘ x) := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ _ ih₀ ih₁ => cases hx : x i <;> simp [toBinary, hx, ih₀, ih₁]

theorem depth_toBinary_le (uDefault : β) (t : TernaryTree ι β) :
    (t.toBinary uDefault).depth ≤ t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih₀ ih₁ =>
    simp only [toBinary, DecisionTree.depth_node, depth_node]
    omega

theorem nodeCount_toBinary_le (uDefault : β) (t : TernaryTree ι β) :
    (t.toBinary uDefault).nodeCount ≤ t.nodeCount := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih₀ ih₁ =>
    simp only [toBinary, DecisionTree.nodeCount_node, nodeCount_node]
    omega

/-- Lift a Boolean decision tree into a ternary tree using `uDefault` on all `unknown` edges. -/
@[expose] def ofBinary {γ : Type*} (leafMap : β → γ) (uDefault : γ) :
    DecisionTree ι β → TernaryTree ι γ
  | .leaf b => leaf (leafMap b)
  | .node i t₀ t₁ => node i (ofBinary leafMap uDefault t₀) (ofBinary leafMap uDefault t₁)
      (leaf uDefault)

theorem eval_ofBinary_ofBool {γ : Type*} (leafMap : β → γ) (uDefault : γ)
    (t : DecisionTree ι β) (x : ι → Bool) :
    (ofBinary leafMap uDefault t).eval (Value.ofBool ∘ x) = leafMap (t.eval x) := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ => cases hx : x i <;> simp [ofBinary, hx, ih₀, ih₁]

theorem depth_ofBinary {γ : Type*} (leafMap : β → γ) (uDefault : γ) (t : DecisionTree ι β) :
    (ofBinary leafMap uDefault t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node _ _ _ ih₀ ih₁ => simp [ofBinary, ih₀, ih₁]

/-- Path of `(Value)` answers taken from root to leaf. -/
@[expose] def path : TernaryTree ι β → (ι → Value) → List Value
  | leaf _, _ => []
  | node i t₀ t₁ tᵤ, x =>
    x i :: match x i with
      | .false => t₀.path x
      | .true => t₁.path x
      | .unknown => tᵤ.path x

@[simp] theorem path_leaf (b : β) (x : ι → Value) : (leaf b).path x = [] := rfl

@[simp] theorem path_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) (x : ι → Value) :
    (node i t₀ t₁ tᵤ).path x =
      x i :: match x i with
        | .false => t₀.path x
        | .true => t₁.path x
        | .unknown => tᵤ.path x :=
  rfl

theorem eval_eq_of_path_eq (t : TernaryTree ι β) {x y : ι → Value}
    (h : t.path x = t.path y) : t.eval x = t.eval y := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp only [path, List.cons.injEq] at h
    rcases h with ⟨hxi, htail⟩
    cases hx : x i with
    | false =>
      have hy : y i = .false := hxi.symm.trans hx
      simp only [eval_node, hx, hy]
      apply ih₀
      simpa [hx, hy] using htail
    | true =>
      have hy : y i = .true := hxi.symm.trans hx
      simp only [eval_node, hx, hy]
      apply ih₁
      simpa [hx, hy] using htail
    | unknown =>
      have hy : y i = .unknown := hxi.symm.trans hx
      simp only [eval_node, hx, hy]
      apply ihᵤ
      simpa [hx, hy] using htail

/-- Counting distinct `eval` values via `leafCount`, matching `DecisionTree`. -/
theorem card_image_eval_le_leafCount [DecidableEq β] (t : TernaryTree ι β)
    (S : Finset (ι → Value)) : (S.image t.eval).card ≤ t.leafCount := by
  classical
  induction t generalizing S with
  | leaf b =>
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_singleton b).le
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_singleton_self _
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    have hsub : S.image (node i t₀ t₁ tᵤ).eval ⊆
        (S.filter fun x => x i = .false).image t₀.eval ∪
          ((S.filter fun x => x i = .true).image t₁.eval ∪
            (S.filter fun x => x i = .unknown).image tᵤ.eval) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      cases hxi : x i with
      | false =>
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, by simp [hxi]⟩)
      | true =>
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, by simp [hxi]⟩))
      | unknown =>
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩, by simp [hxi]⟩))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih₀ _)
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih₁ _) (ihᵤ _)))) |>.trans
        (by simp [leafCount_node]; omega))

/-- Counting inputs with pairwise distinct leaf paths (`path x ≠ path y`) by `leafCount`. -/
theorem card_le_leafCount_of_injOn_path (t : TernaryTree ι β)
    {S : Finset (ι → Value)} (hpath : Set.InjOn t.path S) : S.card ≤ t.leafCount := by
  classical
  induction t generalizing S with
  | leaf b =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hsub : S ⊆ {x} := fun y hy => by
        rw [Finset.mem_singleton]
        exact hpath hy hx (by simp [path])
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    let S₀ := S.filter fun x => x i = .false
    let S₁ := S.filter fun x => x i = .true
    let Sᵤ := S.filter fun x => x i = .unknown
    have hcov : S ⊆ S₀ ∪ (S₁ ∪ Sᵤ) := fun x hx => by
      cases hxi : x i <;> simp [S₀, S₁, Sᵤ, hx, hxi]
    have inj₀ : Set.InjOn t₀.path S₀ := fun x hx y hy hxy => by
      apply hpath (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      simp only [path, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy]
    have inj₁ : Set.InjOn t₁.path S₁ := fun x hx y hy hxy => by
      apply hpath (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      simp only [path, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy]
    have injᵤ : Set.InjOn tᵤ.path Sᵤ := fun x hx y hy hxy => by
      apply hpath (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      simp only [path, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, hxy]
    have := ih₀ inj₀
    have := ih₁ inj₁
    have := ihᵤ injᵤ
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    simp only [leafCount_node]
    omega

section Queries

variable [DecidableEq ι]

/-- Variables queried on the path of `x`. -/
@[expose] def queries : TernaryTree ι β → (ι → Value) → Finset ι
  | leaf _, _ => ∅
  | node i t₀ t₁ tᵤ, x =>
    insert i (match x i with
      | .false => t₀.queries x
      | .true => t₁.queries x
      | .unknown => tᵤ.queries x)

@[simp] theorem queries_leaf (b : β) (x : ι → Value) : (leaf b).queries x = ∅ := rfl

@[simp] theorem queries_node (i : ι) (t₀ t₁ tᵤ : TernaryTree ι β) (x : ι → Value) :
    (node i t₀ t₁ tᵤ).queries x =
      insert i (match x i with
        | .false => t₀.queries x
        | .true => t₁.queries x
        | .unknown => tᵤ.queries x) :=
  rfl

theorem card_queries_le_depth (t : TernaryTree ι β) (x : ι → Value) :
    (t.queries x).card ≤ t.depth := by
  induction t with
  | leaf => simp [queries]
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp only [queries, depth_node]
    refine (Finset.card_insert_le _ _).trans ?_
    cases hxi : x i <;> dsimp only <;> omega

theorem eval_eq_of_forall_mem_queries (t : TernaryTree ι β) {x y : ι → Value}
    (h : ∀ i ∈ t.queries x, y i = x i) : t.eval y = t.eval x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
    simp only [queries, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, htail⟩ := h
    simp only [eval_node, hi]
    cases hx : x i with
    | false => exact ih₀ (by simpa [hx] using htail)
    | true => exact ih₁ (by simpa [hx] using htail)
    | unknown => exact ihᵤ (by simpa [hx] using htail)

/-- Grafting a list of variables to build a complete ternary tree querying every variable in `l`. -/
@[expose] def graft : List ι → ((ι → Value) → TernaryTree ι β) → (ι → Value) → TernaryTree ι β
  | [], k, a => k a
  | i :: l, k, a =>
    node i (graft l k (Function.update a i .false))
      (graft l k (Function.update a i .true))
      (graft l k (Function.update a i .unknown))

theorem eval_graft (l : List ι) (k : (ι → Value) → TernaryTree ι β) (a x : ι → Value) :
    (graft l k a).eval x = (k fun j => if j ∈ l then x j else a j).eval x := by
  induction l generalizing a with
  | nil => simp [graft]
  | cons i l ih =>
    have hstep : (graft (i :: l) k a).eval x =
        (graft l k (Function.update a i (x i))).eval x := by
      cases hx : x i <;> simp [graft, hx]
    rw [hstep, ih]
    congr 2 with j : 1
    by_cases hj : j ∈ l
    · simp [hj]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hj, hji]

theorem depth_graft_le (l : List ι) (k : (ι → Value) → TernaryTree ι β) (a : ι → Value)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) : (graft l k a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [graft] using hk a
  | cons i l ih =>
    simp only [graft, depth_node, List.length_cons]
    have h0 := ih (Function.update a i .false)
    have h1 := ih (Function.update a i .true)
    have hu := ih (Function.update a i .unknown)
    omega

end Queries

theorem exists_computes [Fintype ι] (g : (ι → Value) → β) :
    ∃ t : TernaryTree ι β, t.Computes g ∧ t.depth ≤ Fintype.card ι := by
  classical
  refine ⟨graft Finset.univ.toList (fun b => leaf (g b)) (fun _ => .false), fun x => ?_, ?_⟩
  · simp [eval_graft]
  · simpa using depth_graft_le Finset.univ.toList (fun b => leaf (g b)) (fun _ => .false)
      (d := 0) (fun _ => le_rfl)

end TernaryTree

/-! ### Deterministic u-Query Complexity and Decision Tree Size -/

/-- Boolean decision tree size (`size(f)`), the minimum structural leaf count of a binary tree
computing `f`. -/
noncomputable def treeSize {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  sInf {s | ∃ t : DecisionTree ι Bool, t.Computes f ∧ t.leafCount ≤ s}

theorem treeSize_le_leafCount {ι : Type*} {f : (ι → Bool) → Bool}
    {t : DecisionTree ι Bool} (ht : t.Computes f) : treeSize f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_leafCount_eq_treeSize {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ t : DecisionTree ι Bool, t.Computes f ∧ t.leafCount = treeSize f := by
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := DecisionTree.exists_computes f
  exact Nat.exists_eq_sInf_of_exists DecisionTree.leafCount ⟨t₀, ht₀⟩

theorem le_treeSize_iff {ι : Type*} [Finite ι] {f : (ι → Bool) → Bool} {s : ℕ} :
    s ≤ treeSize f ↔ ∀ t : DecisionTree ι Bool, t.Computes f → s ≤ t.leafCount :=
  Nat.le_sInf_iff_of_exists (exists_computes_leafCount_eq_treeSize f)

theorem treeSize_pos {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) : 0 < treeSize f := by
  obtain ⟨t, _, hs⟩ := exists_computes_leafCount_eq_treeSize f
  exact hs ▸ t.leafCount_pos

/-- **Deterministic u-query complexity (`D_u(f)`)**, Definition 13. -/
noncomputable def complexityU {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ t : TernaryTree ι Value, t.Computes (hfExt f) ∧ t.depth ≤ d}

theorem complexityU_le_depth {ι : Type*} {f : (ι → Bool) → Bool}
    {t : TernaryTree ι Value} (ht : t.Computes (hfExt f)) : complexityU f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_depth_eq_complexityU {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ t : TernaryTree ι Value, t.Computes (hfExt f) ∧ t.depth = complexityU f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  exact Nat.exists_eq_sInf_of_exists TernaryTree.depth ⟨t₀, ht₀⟩

theorem le_complexityU_iff {ι : Type*} [Finite ι] {f : (ι → Bool) → Bool} {d : ℕ} :
    d ≤ complexityU f ↔ ∀ t : TernaryTree ι Value, t.Computes (hfExt f) → d ≤ t.depth :=
  Nat.le_sInf_iff_of_exists (exists_computes_depth_eq_complexityU f)

theorem complexityU_le_iff {ι : Type*} [Finite ι] {f : (ι → Bool) → Bool} {d : ℕ} :
    complexityU f ≤ d ↔ ∃ t : TernaryTree ι Value, t.Computes (hfExt f) ∧ t.depth ≤ d :=
  Nat.sInf_le_iff_of_exists (exists_computes_depth_eq_complexityU f)

theorem complexityU_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    complexityU f ≤ Fintype.card ι := by
  classical
  obtain ⟨t, ht, hd⟩ := TernaryTree.exists_computes (hfExt f)
  exact (complexityU_le_depth ht).trans hd

/-- Promise deterministic u-query complexity (`D_{u, ≤ k}(f)`) on inputs with at most `k`
unknown bits (Theorem 29 / Theorem 12). -/
noncomputable def complexityUOn {ι : Type*} [Fintype ι] (k : ℕ)
    (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ t : TernaryTree ι Value,
    t.ComputesOn {x | numUnknown x ≤ k} (hfExt f) ∧ t.depth ≤ d}

theorem complexityUOn_le_depth {ι : Type*} [Fintype ι] {k : ℕ} {f : (ι → Bool) → Bool}
    {t : TernaryTree ι Value} (ht : t.ComputesOn {x | numUnknown x ≤ k} (hfExt f)) :
    complexityUOn k f ≤ t.depth :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computesOn_depth_eq_complexityUOn {ι : Type*} [Fintype ι] (k : ℕ)
    (f : (ι → Bool) → Bool) :
    ∃ t : TernaryTree ι Value,
      t.ComputesOn {x | numUnknown x ≤ k} (hfExt f) ∧ t.depth = complexityUOn k f := by
  classical
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  exact Nat.exists_eq_sInf_of_exists TernaryTree.depth ⟨t₀, fun x _ => ht₀ x⟩

theorem le_complexityUOn_iff {ι : Type*} [Fintype ι] {k : ℕ} {f : (ι → Bool) → Bool} {d : ℕ} :
    d ≤ complexityUOn k f ↔ ∀ t : TernaryTree ι Value,
      t.ComputesOn {x | numUnknown x ≤ k} (hfExt f) → d ≤ t.depth :=
  Nat.le_sInf_iff_of_exists (exists_computesOn_depth_eq_complexityUOn k f)

theorem complexityUOn_eq_complexityU_of_card_le {ι : Type*} [Fintype ι] {k : ℕ}
    (hk : Fintype.card ι ≤ k) (f : (ι → Bool) → Bool) :
    complexityUOn k f = complexityU f := by
  refine congrArg sInf (Set.ext fun d => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, fun x => ht x ((numUnknown_le_card x).trans hk), hd⟩
  · rintro ⟨t, ht, hd⟩
    exact ⟨t, fun x _ => ht x, hd⟩

/-- Ternary decision tree size (`size_u(f)`), the minimum structural leaf count of a ternary
decision tree computing `hfExt f` (Theorems 8, 9, 10). -/
noncomputable def treeSizeU {ι : Type*} (f : (ι → Bool) → Bool) : ℕ :=
  sInf {s | ∃ t : TernaryTree ι Value, t.Computes (hfExt f) ∧ t.leafCount ≤ s}

theorem treeSizeU_le_leafCount {ι : Type*} {f : (ι → Bool) → Bool}
    {t : TernaryTree ι Value} (ht : t.Computes (hfExt f)) : treeSizeU f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, le_rfl⟩

theorem exists_computes_leafCount_eq_treeSizeU {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ t : TernaryTree ι Value, t.Computes (hfExt f) ∧ t.leafCount = treeSizeU f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  exact Nat.exists_eq_sInf_of_exists TernaryTree.leafCount ⟨t₀, ht₀⟩

theorem le_treeSizeU_iff {ι : Type*} [Finite ι] {f : (ι → Bool) → Bool} {s : ℕ} :
    s ≤ treeSizeU f ↔ ∀ t : TernaryTree ι Value, t.Computes (hfExt f) → s ≤ t.leafCount :=
  Nat.le_sInf_iff_of_exists (exists_computes_leafCount_eq_treeSizeU f)

theorem treeSizeU_pos {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) : 0 < treeSizeU f := by
  obtain ⟨t, _, hs⟩ := exists_computes_leafCount_eq_treeSizeU f
  exact hs ▸ t.leafCount_pos

/-! ### u-Sensitivity, u-Block Sensitivity, u-Certificate Complexity (Definitions 14-16) -/

/-- Coordinate `i` is u-sensitive for `f` at ternary input `x` if changing only coordinate `i`
changes `hfExt f`. -/
@[expose] def IsSensitiveCoordU {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool)
    (x : ι → Value) (i : ι) : Prop :=
  ∃ v : Value, hfExt f (Function.update x i v) ≠ hfExt f x

/-- Set of u-sensitive coordinates of `f` at `x`. -/
noncomputable def sensitiveCoordsU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) : Finset ι :=
  @Finset.filter ι (IsSensitiveCoordU f x) (Classical.decPred _) Finset.univ

theorem mem_sensitiveCoordsU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {i : ι} :
    i ∈ sensitiveCoordsU f x ↔ IsSensitiveCoordU f x i := by
  unfold sensitiveCoordsU
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Definition 14 (Pointwise u-sensitivity `s_u(f, x)`)**. -/
noncomputable def sensitivityAtU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) : ℕ :=
  (sensitiveCoordsU f x).card

/-- **Definition 14 (u-sensitivity `s_u(f)`)**. -/
noncomputable def sensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAtU f)

theorem sensitivityAtU_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) :
    sensitivityAtU f x = (sensitiveCoordsU f x).card := by
  rfl

theorem sensitivityAtU_le_sensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) : sensitivityAtU f x ≤ sensitivityU f :=
  Finset.le_sup (Finset.mem_univ x)

theorem sensitivityU_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {k : ℕ} (h : ∀ x, sensitivityAtU f x ≤ k) :
    sensitivityU f ≤ k :=
  Finset.sup_le fun x _ => h x

theorem card_le_sensitivityAtU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {S : Finset ι}
    (h : ∀ i ∈ S, IsSensitiveCoordU f x i) : S.card ≤ sensitivityAtU f x := by
  apply Finset.card_le_card
  intro i hi
  exact mem_sensitiveCoordsU.mpr (h i hi)

theorem card_le_sensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {S : Finset ι}
    (h : ∀ i ∈ S, IsSensitiveCoordU f x i) : S.card ≤ sensitivityU f :=
  (card_le_sensitivityAtU h).trans (sensitivityAtU_le_sensitivityU f x)

/-- Block `B` is u-sensitive for `f` at ternary input `x` if some replacement on `B` changes
`hfExt f`. -/
@[expose] def IsSensitiveBlockU {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Value)
    (B : Finset ι) : Prop :=
  ∃ y : ι → Value, (∀ i, i ∉ B → y i = x i) ∧ hfExt f y ≠ hfExt f x

/-- Family `F` of disjoint blocks that are all u-sensitive for `f` at `x`. -/
@[expose] def IsSensitiveFamilyU {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Value)
    (F : Finset (Finset ι)) : Prop :=
  (∀ B ∈ F, IsSensitiveBlockU f x B) ∧ (F : Set (Finset ι)).PairwiseDisjoint id

theorem isSensitiveBlockU_singleton {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Bool}
    {x : ι → Value} {i : ι} : IsSensitiveBlockU f x {i} ↔ IsSensitiveCoordU f x i := by
  constructor
  · rintro ⟨y, hy, hne⟩
    refine ⟨y i, ?_⟩
    have heq : Function.update x i (y i) = y := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, (hy j (by simpa using hji)).symm]
    rwa [heq]
  · rintro ⟨v, hv⟩
    refine ⟨Function.update x i v, fun j hj => ?_, hv⟩
    exact Function.update_of_ne (by simpa using hj) v x

/-- **Definition 15 (Pointwise u-block sensitivity `bs_u(f, x)`)**. -/
noncomputable def blockSensitivityAtU {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) : ℕ := by
  classical
  exact (Finset.univ.filter (IsSensitiveFamilyU f x)).sup Finset.card

/-- **Definition 15 (u-block sensitivity `bs_u(f)`)**. -/
noncomputable def blockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAtU f)

/-- **One-sided u-block sensitivity `bs_{u, b}(f)`** (over `x` with `hfExt f x = Value.ofBool b`).
-/
noncomputable def oneSidedBlockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => hfExt f x = Value.ofBool b).sup (blockSensitivityAtU f)

theorem card_le_blockSensitivityAtU {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {F : Finset (Finset ι)}
    (h : IsSensitiveFamilyU f x F) : F.card ≤ blockSensitivityAtU f x := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h⟩)

theorem blockSensitivityAtU_le_blockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) : blockSensitivityAtU f x ≤ blockSensitivityU f :=
  Finset.le_sup (Finset.mem_univ x)

theorem oneSidedBlockSensitivityU_le_blockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (b : Bool) :
    oneSidedBlockSensitivityU f b ≤ blockSensitivityU f :=
  Finset.sup_le fun x _ => blockSensitivityAtU_le_blockSensitivityU f x

theorem blockSensitivityAtU_le_oneSidedBlockSensitivityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {b : Bool} (hx : hfExt f x = Value.ofBool b) :
    blockSensitivityAtU f x ≤ oneSidedBlockSensitivityU f b :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

theorem blockSensitivityU_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {k : ℕ} (h : ∀ x, blockSensitivityAtU f x ≤ k) :
    blockSensitivityU f ≤ k :=
  Finset.sup_le fun x _ => h x

theorem exists_blockSensitivityAtU_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ x : ι → Value, blockSensitivityAtU f x = blockSensitivityU f := by
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup (s := Finset.univ) Finset.univ_nonempty (blockSensitivityAtU f)
  exact ⟨x, hx.symm⟩

theorem exists_sensitiveFamilyU_eq {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) :
    ∃ F : Finset (Finset ι), IsSensitiveFamilyU f x F ∧ F.card = blockSensitivityAtU f x := by
  classical
  let S := Finset.univ.filter (IsSensitiveFamilyU f x)
  have hS : S.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp⟩⟩⟩
  obtain ⟨F, hFS, hmax⟩ := Finset.exists_mem_eq_sup S hS Finset.card
  exact ⟨F, (Finset.mem_filter.mp hFS).2, hmax.symm⟩

/-- Ternary partial assignment `p : ι → Option Value` (`none` = `*`, `some v` = revealed value).
-/
abbrev TernaryPartial (ι : Type*) : Type _ := ι → Option Value

/-- Domain (fixed positions) of a ternary partial assignment. -/
@[expose] def supportU {ι : Type*} [Fintype ι] (p : TernaryPartial ι) : Finset ι :=
  Finset.univ.filter fun i => (p i).isSome

@[simp] theorem mem_supportU {ι : Type*} [Fintype ι] {p : TernaryPartial ι} {i : ι} :
    i ∈ supportU p ↔ (p i).isSome := by
  simp [supportU]

/-- A ternary input `y` is consistent with partial assignment `p`. -/
@[expose] def AgreesU {ι : Type*} (p : TernaryPartial ι) (y : ι → Value) : Prop :=
  ∀ i v, p i = some v → y i = v

theorem agreesU_iff {ι : Type*} {p : TernaryPartial ι} {y : ι → Value} :
    AgreesU p y ↔ ∀ i v, p i = some v → y i = v :=
  Iff.rfl

/-- Ternary partial assignment reading `x` on domain `S`. -/
@[expose] def restrictU {ι : Type*} [DecidableEq ι] (x : ι → Value)
    (S : Finset ι) : TernaryPartial ι :=
  fun i => if i ∈ S then some (x i) else none

@[simp] theorem agreesU_restrictU_iff {ι : Type*} [DecidableEq ι] {x y : ι → Value}
    {S : Finset ι} : AgreesU (restrictU x S) y ↔ ∀ i ∈ S, y i = x i := by
  constructor
  · intro h i hi; exact h i (x i) (by simp [restrictU, hi])
  · intro h i v hv
    by_cases hi : i ∈ S <;> simp_all [restrictU]

@[simp] theorem supportU_restrictU {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Value)
    (S : Finset ι) : supportU (restrictU x S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [restrictU, hi]

/-- A ternary partial assignment `p` forces `hfExt f` to value `v`. -/
@[expose] def ForcesU {ι : Type*} (f : (ι → Bool) → Bool) (p : TernaryPartial ι)
    (v : Value) : Prop :=
  ∀ y, AgreesU p y → hfExt f y = v

theorem forcesU_iff {ι : Type*} {f : (ι → Bool) → Bool} {p : TernaryPartial ι} {v : Value} :
    ForcesU f p v ↔ ∀ y, AgreesU p y → hfExt f y = v :=
  Iff.rfl

/-- **Definition 16**: `S` is a u-certificate set for `f` at ternary input `x` if every `y`
agreeing with `x` on `S` satisfies `hfExt f y = hfExt f x`. -/
@[expose] def IsCertificateU {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Value)
    (S : Finset ι) : Prop :=
  ∀ y, (∀ i ∈ S, y i = x i) → hfExt f y = hfExt f x

theorem isCertificateU_iff_forcesU_restrictU {ι : Type*} [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {S : Finset ι} :
    IsCertificateU f x S ↔ ForcesU f (restrictU x S) (hfExt f x) := by
  simp only [IsCertificateU, ForcesU, agreesU_restrictU_iff]

theorem agreesU_eq_restrictU_supportU {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TernaryPartial ι} {x : ι → Value} (h : AgreesU p x) :
    p = restrictU x (supportU p) := by
  funext i
  cases hp : p i with
  | none => simp [restrictU, hp]
  | some v => simp [restrictU, hp, h i v hp]

theorem forcesU_iff_isCertificateU_supportU {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} {x : ι → Value} {p : TernaryPartial ι} (hp : AgreesU p x) :
    ForcesU f p (hfExt f x) ↔ IsCertificateU f x (supportU p) := by
  classical
  rw [isCertificateU_iff_forcesU_restrictU, ← agreesU_eq_restrictU_supportU hp]

theorem isCertificateU_univ {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (x : ι → Value) :
    IsCertificateU f x Finset.univ :=
  fun _ hy => congrArg (hfExt f) (funext fun i => hy i (Finset.mem_univ i))

/-- **Definition 16 (Pointwise u-certificate complexity `cc_u(f, x)`)**. -/
noncomputable def certificateComplexityAtU {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (x : ι → Value) : ℕ := by
  classical
  exact (Finset.univ.filter (IsCertificateU f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificateU_univ f x⟩⟩ Finset.card

/-- **Definition 16 (u-certificate complexity `cc_u(f)`)**. -/
noncomputable def certificateComplexityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (certificateComplexityAtU f)

theorem certificateComplexityAtU_le {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    {x : ι → Value} {S : Finset ι} (h : IsCertificateU f x S) :
    certificateComplexityAtU f x ≤ S.card := by
  classical
  exact Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

theorem certificateComplexityAtU_le_certificateComplexityU {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Value) :
    certificateComplexityAtU f x ≤ certificateComplexityU f :=
  Finset.le_sup (Finset.mem_univ x)

theorem certificateComplexityU_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {k : ℕ} (h : ∀ x, certificateComplexityAtU f x ≤ k) :
    certificateComplexityU f ≤ k :=
  Finset.sup_le fun x _ => h x

theorem exists_isCertificateU_card_eq {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (x : ι → Value) :
    ∃ S : Finset ι, IsCertificateU f x S ∧ S.card = certificateComplexityAtU f x := by
  classical
  let dom := Finset.univ.filter (IsCertificateU f x)
  have hne : dom.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertificateU_univ f x⟩⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_inf' hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

theorem isSensitiveBlockU_inter_nonempty {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Bool}
    {x : ι → Value} {B S : Finset ι}
    (hB : IsSensitiveBlockU f x B) (hS : IsCertificateU f x S) : (B ∩ S).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hempty
  obtain ⟨y, hy, hne⟩ := hB
  refine hne (hS y fun i hi => ?_)
  exact hy i fun hiB => hempty i (Finset.mem_inter.mpr ⟨hiB, hi⟩)

/-! ### Randomized u-Query Complexity (Definition 17) -/

/-- A randomized ternary decision tree is a finitely supported probability distribution
`StdSimplex ℝ (TernaryTree ι β)`. -/
abbrev RandomizedTernaryTree (ι : Type*) (β : Type*) : Type _ :=
  Convexity.StdSimplex ℝ (TernaryTree ι β)

namespace RandomizedTernaryTree

variable {ι β : Type*}

/-- Worst-case depth of a randomized ternary decision tree. -/
@[expose] def depth (μ : RandomizedTernaryTree ι β) : ℕ :=
  Convexity.StdSimplex.maxCost TernaryTree.depth μ

/-- Error probability of a randomized ternary tree against `g` on input `x`. -/
noncomputable def errorProb (μ : RandomizedTernaryTree ι β) (g : (ι → Value) → β)
    (x : ι → Value) : ℝ :=
  Convexity.StdSimplex.errorProb (fun t : TernaryTree ι β => t.eval x = g x) μ

/-- Computes `g` with error at most `ε` on every input. -/
@[expose] def Computes (μ : RandomizedTernaryTree ι β) (ε : ℝ) (g : (ι → Value) → β) : Prop :=
  ∀ x, μ.errorProb g x ≤ ε

theorem depth_eq_maxCost (μ : RandomizedTernaryTree ι β) :
    μ.depth = Convexity.StdSimplex.maxCost TernaryTree.depth μ := by
  rfl

theorem errorProb_eq_stdSimplex (μ : RandomizedTernaryTree ι β) (g : (ι → Value) → β)
    (x : ι → Value) :
    μ.errorProb g x =
      Convexity.StdSimplex.errorProb (fun t : TernaryTree ι β => t.eval x = g x) μ := by
  rfl

theorem depth_le_depth {μ : RandomizedTernaryTree ι β} {t : TernaryTree ι β}
    (ht : t ∈ μ.weights.support) : t.depth ≤ μ.depth :=
  Convexity.StdSimplex.le_maxCost ht

@[simp] theorem depth_single (t : TernaryTree ι β) :
    RandomizedTernaryTree.depth (Convexity.StdSimplex.single t) = t.depth :=
  Convexity.StdSimplex.maxCost_single TernaryTree.depth t

theorem computes_single {t : TernaryTree ι β} {g : (ι → Value) → β} (ht : t.Computes g)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Computes (Convexity.StdSimplex.single t : RandomizedTernaryTree ι β) ε g := fun x =>
  (Convexity.StdSimplex.errorProb_single_of_pos (Acc := fun s : TernaryTree ι β => s.eval x = g x)
    (ht x)).trans_le hε

/-- Error averaging argument for randomized ternary trees (`exists_errorProb_le`). -/
theorem Computes.exists_distributionalError_le {μ : RandomizedTernaryTree ι β} {ε : ℝ}
    {g : (ι → Value) → β} (h : μ.Computes ε g)
    (ν : Convexity.StdSimplex ℝ (ι → Value)) :
    ∃ t ∈ μ.weights.support,
      ν.errorProb (fun x => t.eval x = g x) ≤ ε :=
  Convexity.StdSimplex.exists_errorProb_le (fun (t : TernaryTree ι β) x => t.eval x = g x) μ ν h

end RandomizedTernaryTree

/-- `TernaryTree` wrapped as a `Cslib.RandomizedCost` model. -/
@[expose] def ternaryRandomizedCost (ι β : Type*) :
    RandomizedCost (TernaryTree ι β) (ι → Value) β :=
  ⟨TernaryTree.eval, TernaryTree.depth⟩

/-- **Definition 17 (Bounded-error randomized u-query complexity `R_{u, ε}(f)`)**.
The bounded-error measure `R_u(f)` of the paper is `randomizedComplexityU (1 / 3) f`. -/
noncomputable def randomizedComplexityU {ι : Type*} (ε : ℝ≥0)
    (f : (ι → Bool) → Bool) : ℕ :=
  (ternaryRandomizedCost ι Value).simplexComplexity ε fun x z => z = hfExt f x

theorem randomizedComplexityU_eq_simplexComplexity {ι : Type*} (ε : ℝ≥0)
    (f : (ι → Bool) → Bool) :
    randomizedComplexityU ε f =
      (ternaryRandomizedCost ι Value).simplexComplexity ε fun x z => z = hfExt f x := by
  rfl

theorem randomizedComplexityU_le_depth {ι : Type*} {ε : ℝ≥0} {f : (ι → Bool) → Bool}
    {μ : RandomizedTernaryTree ι Value} (hμ : μ.Computes ε (hfExt f)) :
    randomizedComplexityU ε f ≤ μ.depth :=
  RandomizedCost.simplexComplexity_le_maxCost hμ

theorem exists_computes_depth_eq_randomizedComplexityU {ι : Type*} [Finite ι] (ε : ℝ≥0)
    (f : (ι → Bool) → Bool) :
    ∃ μ : RandomizedTernaryTree ι Value,
      μ.Computes ε (hfExt f) ∧ μ.depth = randomizedComplexityU ε f := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨t₀, ht₀, _⟩ := TernaryTree.exists_computes (hfExt f)
  exact RandomizedCost.exists_simplexComplexity_eq (C := ternaryRandomizedCost ι Value)
    (R := fun x z => z = hfExt f x) (ε := ε) ⟨t₀, ht₀⟩

theorem le_randomizedComplexityU_iff {ι : Type*} [Finite ι] {ε : ℝ≥0} {f : (ι → Bool) → Bool}
    {d : ℕ} :
    d ≤ randomizedComplexityU ε f ↔
      ∀ μ : RandomizedTernaryTree ι Value, μ.Computes ε (hfExt f) → d ≤ μ.depth :=
  Nat.le_sInf_iff_of_exists (exists_computes_depth_eq_randomizedComplexityU ε f)

theorem randomizedComplexityU_le_complexityU {ι : Type*} [Finite ι] (ε : ℝ≥0)
    (f : (ι → Bool) → Bool) : randomizedComplexityU ε f ≤ complexityU f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexityU f
  exact (randomizedComplexityU_le_depth
    (RandomizedTernaryTree.computes_single ht ε.coe_nonneg)).trans_eq
    ((RandomizedTernaryTree.depth_single t).trans hd)

end

end Papers.lipics_mfcs_2025_17
