module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, J B Krishnashree,
   Girija Limaye, Meghana Nasre, "Stability Notions for Hospital Residents with Sizes",
   arXiv:2506.03638, https://arxiv.org/abs/2506.03638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03638.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Mathlib.Tactic.IntervalCases

/-!
# `(3,3)-COM-SMTI` Problem Definition and Binary Encoding

This module defines the `(3,3)-COM-SMTI` decision problem used as the hardness source in
Sections 3 and 4 of Balasundaram, Krishnashree, Limaye, and Nasre, *Stability Notions for
Hospital Residents with Sizes* (`arXiv:2506.03638`, citing McDermid and Manlove 2010), together
with its binary bit-string encoding and reusable list-flattening and polynomial-time helpers.

## Main definitions

* `Papers.arxiv_2506_03638.ManPref`, `encManPref`: a man's preference list (either strict of
  length `3` or a single tie of length `2`).
* `Papers.arxiv_2506_03638.RawCSMTI`, `encRawCSMTI`: concrete `(3,3)-COM-SMTI` instances and
  their binary encoding.
* `Papers.arxiv_2506_03638.RawCSMTI.IsValid`, `RawCSMTI.IsCompleteStableMatching`,
  `CSMTILanguage`: validity, complete stable matchings in SMTI, and the `(3,3)-COM-SMTI` language.
* `Papers.arxiv_2506_03638.csmtiNoInstance`: canonical 4-man, 4-woman valid NO-instance.
-/

public section

namespace Papers.arxiv_2506_03638

open Turing.MultiTapeTM

/-! ### `(3,3)-COM-SMTI` Problem Definition and Binary Encoding -/

/-- A man's preference list in a `(3,3)-COM-SMTI` instance (`main.tex:313`): either a strict list
of length exactly `3` (`w₁ ≻ w₂ ≻ w₃`) or a single tie of length `2` (`(w₁, w₂)` with `w₁ < w₂`). -/
inductive ManPref where
  /-- Strict preference list `w₁ ≻ w₂ ≻ w₃` of length `3`. -/
  | strict (w₁ w₂ w₃ : ℕ) : ManPref
  /-- Single tie `(w₁, w₂)` of length `2`. -/
  | tied (w₁ w₂ : ℕ) : ManPref
  deriving DecidableEq, Repr, Inhabited

namespace ManPref

/-- List of acceptable women appearing in a man's preference list. -/
@[expose] def women : ManPref → List ℕ
  | .strict w₁ w₂ w₃ => [w₁, w₂, w₃]
  | .tied w₁ w₂ => [w₁, w₂]

/-- Whether a man's preference list is a single tie of length `2`. -/
@[expose] def isTied : ManPref → Bool
  | .strict _ _ _ => false
  | .tied _ _ => true

/-- Whether a man with preference `p` strictly prefers woman `w` over woman `w'`. A tied man has
no strict preference between his two tied women; a strict man compares positions in `[w₁, w₂, w₃]`.
-/
@[expose] def StrictPrefers (p : ManPref) (w w' : ℕ) : Prop :=
  match p with
  | .strict w₁ w₂ w₃ =>
    w ∈ [w₁, w₂, w₃] ∧ w' ∈ [w₁, w₂, w₃] ∧ [w₁, w₂, w₃].idxOf w < [w₁, w₂, w₃].idxOf w'
  | .tied _ _ => False

/-- A tied preference list has `isTied = true`. -/
@[simp] theorem isTied_tied (w₁ w₂ : ℕ) : (ManPref.tied w₁ w₂).isTied = true := rfl

/-- A strict preference list has `isTied = false`. -/
@[simp] theorem isTied_strict (w₁ w₂ w₃ : ℕ) : (ManPref.strict w₁ w₂ w₃).isTied = false := rfl

/-- The acceptable women of a tied man are `[w₁, w₂]`. -/
@[simp] theorem women_tied (w₁ w₂ : ℕ) : (ManPref.tied w₁ w₂).women = [w₁, w₂] := rfl

/-- The acceptable women of a strict man are `[w₁, w₂, w₃]`. -/
@[simp] theorem women_strict (w₁ w₂ w₃ : ℕ) : (ManPref.strict w₁ w₂ w₃).women = [w₁, w₂, w₃] := rfl

/-- A tied man has no strict preference between any two women. -/
@[simp] theorem strictPrefers_tied (w₁ w₂ u v : ℕ) :
    (ManPref.tied w₁ w₂).StrictPrefers u v ↔ False := Iff.rfl

/-- Strict preference characterization for a strict man. -/
theorem strictPrefers_strict_iff (w₁ w₂ w₃ u v : ℕ) :
    (ManPref.strict w₁ w₂ w₃).StrictPrefers u v ↔
      u ∈ [w₁, w₂, w₃] ∧ v ∈ [w₁, w₂, w₃] ∧ [w₁, w₂, w₃].idxOf u < [w₁, w₂, w₃].idxOf v :=
  Iff.rfl

end ManPref

/-- Sum-type encoding representation of `ManPref`. -/
private abbrev ManPrefSum := (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ)

private def manPrefToSum : ManPref → ManPrefSum
  | .strict w₁ w₂ w₃ => .inl (w₁, w₂, w₃)
  | .tied w₁ w₂ => .inr (w₁, w₂)

private theorem manPrefToSum_injective : Function.Injective manPrefToSum := by
  intro a b h
  cases a <;> cases b <;>
    simp only [manPrefToSum, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

private def encManPrefSum : ManPrefSum ↪ List Bool :=
  encSum (encPair encNat (encPair encNat encNat)) (encPair encNat encNat)

/-- Canonical binary encoding of `ManPref`. -/
def encManPref : ManPref ↪ List Bool :=
  Function.Embedding.trans ⟨manPrefToSum, manPrefToSum_injective⟩ encManPrefSum

/-- Constructing `ManPref.strict` is polynomial-time. -/
theorem computableInPolyTime_manPref_strict {α : Type} {encIn : α ↪ List Bool}
    {w₁ w₂ w₃ : α → ℕ} (h₁ : ComputableInPolyTime w₁ encIn encNat)
    (h₂ : ComputableInPolyTime w₂ encIn encNat) (h₃ : ComputableInPolyTime w₃ encIn encNat) :
    ComputableInPolyTime (fun x => ManPref.strict (w₁ x) (w₂ x) (w₃ x)) encIn encManPref := by
  have ht : ComputableInPolyTime
      (fun x => (Sum.inl (w₁ x, w₂ x, w₃ x) : ManPrefSum)) encIn encManPrefSum :=
    (ComputableInPolyTime.sumInl _ _).comp (h₁.prod (h₂.prod h₃))
  exact ht.of_enc_eq fun _ => by simp [encManPref, manPrefToSum]

/-- Constructing `ManPref.tied` is polynomial-time. -/
theorem computableInPolyTime_manPref_tied {α : Type} {encIn : α ↪ List Bool}
    {w₁ w₂ : α → ℕ} (h₁ : ComputableInPolyTime w₁ encIn encNat)
    (h₂ : ComputableInPolyTime w₂ encIn encNat) :
    ComputableInPolyTime (fun x => ManPref.tied (w₁ x) (w₂ x)) encIn encManPref := by
  have ht : ComputableInPolyTime
      (fun x => (Sum.inr (w₁ x, w₂ x) : ManPrefSum)) encIn encManPrefSum :=
    (ComputableInPolyTime.sumInr _ _).comp (h₁.prod h₂)
  exact ht.of_enc_eq fun _ => by simp [encManPref, manPrefToSum]

/-- Checking `ManPref.isTied` is polynomial-time. -/
theorem computableInPolyTime_manPref_isTied :
    ComputableInPolyTime ManPref.isTied encManPref encBool := by
  have h1 : ComputableInPolyTime manPrefToSum encManPref encManPrefSum :=
    ComputableInPolyTime.of_eq fun _ => by simp [encManPref]
  have h2 : ComputableInPolyTime (Sum.elim (fun _ => false) (fun _ => true) : ManPrefSum → Bool)
      encManPrefSum encBool :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
      (ComputableInPolyTime.const true)
  have hcomp := h2.comp h1
  have heq : (Sum.elim (fun _ => false) (fun _ => true) ∘ manPrefToSum) = ManPref.isTied := by
    funext p
    cases p <;> rfl
  rwa [heq] at hcomp

/-- Eliminating a `ManPref` into any polynomial-time target is polynomial-time. -/
theorem computableInPolyTime_manPref_cases {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {p : α → ManPref}
    {fStrict : α × (ℕ × ℕ × ℕ) → β} {fTied : α × (ℕ × ℕ) → β}
    (hp : ComputableInPolyTime p encIn encManPref)
    (hStrict : ComputableInPolyTime fStrict
      (encPair encIn (encPair encNat (encPair encNat encNat))) encOut)
    (hTied : ComputableInPolyTime fTied (encPair encIn (encPair encNat encNat)) encOut) :
    ComputableInPolyTime
      (fun x => match p x with
        | .strict w₁ w₂ w₃ => fStrict (x, (w₁, w₂, w₃))
        | .tied w₁ w₂ => fTied (x, (w₁, w₂)))
      encIn encOut := by
  have htoSum : ComputableInPolyTime (fun x => manPrefToSum (p x)) encIn encManPrefSum :=
    (ComputableInPolyTime.of_eq (f := manPrefToSum) (encIn := encManPref)
      (encOut := encManPrefSum) fun _ => by simp [encManPref]).comp hp
  have helim := ComputableInPolyTime.sumElimWithInput htoSum
    (left := fun x t => fStrict (x, t)) (right := fun x t => fTied (x, t)) hStrict hTied
  have hfeq : (fun x => (manPrefToSum (p x)).elim (fun t => fStrict (x, t))
        (fun t => fTied (x, t))) =
      (fun x => match p x with
        | .strict w₁ w₂ w₃ => fStrict (x, (w₁, w₂, w₃))
        | .tied w₁ w₂ => fTied (x, (w₁, w₂))) := by
    funext x
    cases p x <;> rfl
  rwa [hfeq] at helim

/-- A concrete `(3,3)-COM-SMTI` instance with `num` men (`0, …, num - 1`) and `num` women
(`0, …, num - 1`). -/
@[ext]
structure RawCSMTI where
  /-- Common number `n` of men and women. -/
  num : ℕ
  /-- Preference lists of men `0, …, n - 1`. -/
  manPref : List ManPref
  /-- Strict preference lists of women `0, …, n - 1`. -/
  womanPref : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

private abbrev RawCSMTITuple := ℕ × List ManPref × List (List ℕ)

private def encRawCSMTITuple : RawCSMTITuple ↪ List Bool :=
  encPair encNat (encPair (encList encManPref) (encList (encList encNat)))

private def rawCSMTIToTuple (x : RawCSMTI) : RawCSMTITuple :=
  (x.num, x.manPref, x.womanPref)

private theorem rawCSMTIToTuple_injective : Function.Injective rawCSMTIToTuple := by
  intro a b h
  rcases a with ⟨n1, m1, w1⟩
  rcases b with ⟨n2, m2, w2⟩
  simp only [rawCSMTIToTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Canonical binary encoding of `RawCSMTI`. -/
def encRawCSMTI : RawCSMTI ↪ List Bool :=
  Function.Embedding.trans ⟨rawCSMTIToTuple, rawCSMTIToTuple_injective⟩ encRawCSMTITuple

/-- Constructing a `RawCSMTI` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_rawCSMTI_mk {α : Type} {encIn : α ↪ List Bool}
    {num : α → ℕ} {mp : α → List ManPref} {wp : α → List (List ℕ)}
    (hnum : ComputableInPolyTime num encIn encNat)
    (hmp : ComputableInPolyTime mp encIn (encList encManPref))
    (hwp : ComputableInPolyTime wp encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => RawCSMTI.mk (num x) (mp x) (wp x)) encIn encRawCSMTI := by
  have ht : ComputableInPolyTime (fun x => (num x, mp x, wp x)) encIn encRawCSMTITuple :=
    hnum.prod (hmp.prod hwp)
  exact ht.of_enc_eq fun _ => by simp [encRawCSMTI, rawCSMTIToTuple]

/-- Projecting `RawCSMTI.num` is polynomial-time. -/
theorem computableInPolyTime_rawCSMTI_num :
    ComputableInPolyTime RawCSMTI.num encRawCSMTI encNat := by
  have h1 : ComputableInPolyTime rawCSMTIToTuple encRawCSMTI encRawCSMTITuple :=
    ComputableInPolyTime.of_eq fun _ => by simp [encRawCSMTI]
  exact (ComputableInPolyTime.fst _ _).comp h1

/-- Projecting `RawCSMTI.manPref` is polynomial-time. -/
theorem computableInPolyTime_rawCSMTI_manPref :
    ComputableInPolyTime RawCSMTI.manPref encRawCSMTI (encList encManPref) := by
  have h1 : ComputableInPolyTime rawCSMTIToTuple encRawCSMTI encRawCSMTITuple :=
    ComputableInPolyTime.of_eq fun _ => by simp [encRawCSMTI]
  exact ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp h1

/-- Projecting `RawCSMTI.womanPref` is polynomial-time. -/
theorem computableInPolyTime_rawCSMTI_womanPref :
    ComputableInPolyTime RawCSMTI.womanPref encRawCSMTI (encList (encList encNat)) := by
  have h1 : ComputableInPolyTime rawCSMTIToTuple encRawCSMTI encRawCSMTITuple :=
    ComputableInPolyTime.of_eq fun _ => by simp [encRawCSMTI]
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp h1

namespace RawCSMTI

/-- Well-formedness of a `(3,3)-COM-SMTI` instance (`main.tex:313`): equal number `num` of men
and women; every woman has a strict list of length `≤ 3`; every man has either a strict list of
`3` distinct women or a single tie `(w₁, w₂)` with `w₁ < w₂`; and acceptability is mutual. -/
structure IsValid (I : RawCSMTI) : Prop where
  /-- Exact number of men. -/
  manPref_length : I.manPref.length = I.num
  /-- Exact number of women. -/
  womanPref_length : I.womanPref.length = I.num
  /-- Every man's listed women are `< num` and pairwise distinct, with `w₁ < w₂` for ties. -/
  manPref_valid : ∀ m < I.num,
    let p := I.manPref.getD m default
    p.women.Nodup ∧ (∀ w ∈ p.women, w < I.num) ∧
      match p with
      | .strict _ _ _ => True
      | .tied w₁ w₂ => w₁ < w₂
  /-- Every woman has a duplicate-free preference list of length `≤ 3` with entries `< num`. -/
  womanPref_valid : ∀ w < I.num,
    let l := I.womanPref.getD w []
    l.length ≤ 3 ∧ l.Nodup ∧ ∀ m ∈ l, m < I.num
  /-- Mutual acceptability: `w` is acceptable to `m` iff `m` is acceptable to `w`. -/
  mutual_accept : ∀ m < I.num, ∀ w < I.num,
    w ∈ (I.manPref.getD m default).women ↔ m ∈ I.womanPref.getD w []

/-- Woman `w` strictly prefers man `m` over man `m'` in `I`. -/
@[expose] def WomanPrefers (I : RawCSMTI) (w m m' : ℕ) : Prop :=
  let l := I.womanPref.getD w []
  m ∈ l ∧ m' ∈ l ∧ l.idxOf m < l.idxOf m'

/-- Characterization of `WomanPrefers` via membership and `List.idxOf`. -/
theorem womanPrefers_iff (I : RawCSMTI) (w m m' : ℕ) :
    I.WomanPrefers w m m' ↔
      m ∈ I.womanPref.getD w [] ∧ m' ∈ I.womanPref.getD w [] ∧
        (I.womanPref.getD w []).idxOf m < (I.womanPref.getD w []).idxOf m' := Iff.rfl

/-- A **complete stable matching** of `I` (`main.tex:311-313`): a bijection
`M : Fin I.num → Fin I.num` matching every man `m` to an acceptable woman `M m` such that no
mutually acceptable pair `(m, w)` strictly prefers each other over their assigned partners. -/
@[expose] def IsCompleteStableMatching (I : RawCSMTI) (M : Fin I.num → Fin I.num) : Prop :=
  Function.Bijective M ∧
  (∀ m : Fin I.num, (M m).val ∈ (I.manPref.getD m.val default).women) ∧
  ∀ (m : Fin I.num) (w : Fin I.num),
    w.val ∈ (I.manPref.getD m.val default).women →
    (I.manPref.getD m.val default).StrictPrefers w.val (M m).val →
    ∀ m' : Fin I.num, M m' = w → ¬ I.WomanPrefers w.val m.val m'.val

/-- Whether `I` admits a complete stable matching. -/
@[expose] def HasCompleteStableMatching (I : RawCSMTI) : Prop :=
  ∃ M : Fin I.num → Fin I.num, I.IsCompleteStableMatching M

end RawCSMTI

/-- The **`(3,3)-COM-SMTI`** decision language: valid `(3,3)-COM-SMTI` instances admitting a
complete stable matching. -/
def CSMTILanguage : Set RawCSMTI :=
  { I | I.IsValid ∧ I.HasCompleteStableMatching }

/-- Membership characterization for `CSMTILanguage`. -/
theorem mem_csmtiLanguage_iff (I : RawCSMTI) :
    I ∈ CSMTILanguage ↔ I.IsValid ∧ I.HasCompleteStableMatching :=
  Iff.rfl

/-- A 4-man, 4-woman valid NO-instance of `(3,3)-COM-SMTI` (3 men compete for 2 women). -/
@[expose] def csmtiNoInstance : RawCSMTI where
  num := 4
  manPref := [.tied 0 1, .tied 0 1, .tied 0 1, .tied 2 3]
  womanPref := [[0, 1, 2], [0, 1, 2], [3], [3]]

/-- `csmtiNoInstance` is a valid `(3,3)-COM-SMTI` instance. -/
theorem csmtiNoInstance_isValid : csmtiNoInstance.IsValid := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro m hm
    change m < 4 at hm
    interval_cases m <;>
      simp [csmtiNoInstance, ManPref.women]
  · intro w hw
    change w < 4 at hw
    interval_cases w <;>
      simp [csmtiNoInstance]
  · intro m hm w hw
    change m < 4 at hm
    change w < 4 at hw
    interval_cases m <;> interval_cases w <;>
      simp [csmtiNoInstance, ManPref.women]

/-- `csmtiNoInstance` admits no complete stable matching. -/
theorem csmtiNoInstance_not_mem : csmtiNoInstance ∉ CSMTILanguage := by
  rintro ⟨_, M, hbij, hacc, _⟩
  let m0 : Fin csmtiNoInstance.num := ⟨0, by decide⟩
  let m1 : Fin csmtiNoInstance.num := ⟨1, by decide⟩
  let m2 : Fin csmtiNoInstance.num := ⟨2, by decide⟩
  have h0 : (M m0).val ∈ [0, 1] := hacc m0
  have h1 : (M m1).val ∈ [0, 1] := hacc m1
  have h2 : (M m2).val ∈ [0, 1] := hacc m2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  have hinj := hbij.1
  have h01 : M m0 ≠ M m1 := fun h => by
    have := congrArg Fin.val (hinj h); exact absurd this (by decide)
  have h02 : M m0 ≠ M m2 := fun h => by
    have := congrArg Fin.val (hinj h); exact absurd this (by decide)
  have h12 : M m1 ≠ M m2 := fun h => by
    have := congrArg Fin.val (hinj h); exact absurd this (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h01 (Fin.ext (by omega))
  · exact h01 (Fin.ext (by omega))
  · exact h02 (Fin.ext (by omega))
  · exact h12 (Fin.ext (by omega))
  · exact h12 (Fin.ext (by omega))
  · exact h02 (Fin.ext (by omega))
  · exact h01 (Fin.ext (by omega))
  · exact h01 (Fin.ext (by omega))

/-! ### Shared List Flattening and Polynomial-Time Tuple Builders -/

/-- Length of `l.flatMap f` when every fiber `f x` has constant length `c`. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc x (List.mem_cons_self ..), ih (fun y hy => hc y (List.mem_cons_of_mem x hy))]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Indexing into `l.flatMap f` when every fiber `f x` has constant positive length `c`. -/
theorem getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hc_pos : 0 < c) (hc : ∀ x ∈ l, (f x).length = c) (i : ℕ)
    (hi : i < (l.flatMap f).length) :
    (l.flatMap f)[i]'hi =
      (f (l[i / c]'(by
        rw [length_flatMap_const l f c hc] at hi
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi))))[i % c]'(by
          rw [hc _ (List.getElem_mem _)]
          exact Nat.mod_lt i hc_pos) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hfx : (f x).length = c := hc x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (f y).length = c := fun y hy => hc y (List.mem_cons_of_mem x hy)
    simp only [List.flatMap_cons]
    by_cases hlt : i < c
    · rw [List.getElem_append_left (by omega)]
      have hdiv : i / c = 0 := Nat.div_eq_of_lt hlt
      have hmod : i % c = i := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · rw [List.getElem_append_right (by omega)]
      have hsub_len : i - (f x).length < (xs.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append] at hi
        omega
      rw [ih hxs (i - (f x).length) hsub_len]
      have hdiv : i / c = (i - c) / c + 1 := by
        conv_lhs => rw [show i = (i - c) + c by omega]
        rw [Nat.add_div_right _ hc_pos]
      have hmod : i % c = (i - c) % c := by
        conv_lhs => rw [show i = (i - c) + c by omega]
        rw [Nat.add_mod_right]
      simp [hfx, hdiv, hmod]

/-- Polynomial-time list cons. -/
theorem computableInPolyTime_cons_list {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {hd : α → β} {tl : α → List β}
    (hhd : ComputableInPolyTime hd encIn encA)
    (htl : ComputableInPolyTime tl encIn (encList encA)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hhd.prod htl)

/-- Polynomial-time 1-element list builder. -/
theorem computableInPolyTime_list1 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (ComputableInPolyTime.const [])

/-- Polynomial-time 2-element list builder. -/
theorem computableInPolyTime_list2 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 f2 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) (h2 : ComputableInPolyTime f2 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x, f2 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (computableInPolyTime_list1 h2)

/-- Polynomial-time 3-element list builder. -/
theorem computableInPolyTime_list3 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 f2 f3 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) (h2 : ComputableInPolyTime f2 encIn encA)
    (h3 : ComputableInPolyTime f3 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (computableInPolyTime_list2 h2 h3)

/-- Polynomial-time 4-element list builder. -/
theorem computableInPolyTime_list4 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 f2 f3 f4 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) (h2 : ComputableInPolyTime f2 encIn encA)
    (h3 : ComputableInPolyTime f3 encIn encA) (h4 : ComputableInPolyTime f4 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x, f4 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (computableInPolyTime_list3 h2 h3 h4)

/-- Polynomial-time 5-element list builder. -/
theorem computableInPolyTime_list5 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 f2 f3 f4 f5 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) (h2 : ComputableInPolyTime f2 encIn encA)
    (h3 : ComputableInPolyTime f3 encIn encA) (h4 : ComputableInPolyTime f4 encIn encA)
    (h5 : ComputableInPolyTime f5 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x, f4 x, f5 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (computableInPolyTime_list4 h2 h3 h4 h5)

/-- Polynomial-time 6-element list builder. -/
theorem computableInPolyTime_list6 {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f1 f2 f3 f4 f5 f6 : α → β}
    (h1 : ComputableInPolyTime f1 encIn encA) (h2 : ComputableInPolyTime f2 encIn encA)
    (h3 : ComputableInPolyTime f3 encIn encA) (h4 : ComputableInPolyTime f4 encIn encA)
    (h5 : ComputableInPolyTime f5 encIn encA) (h6 : ComputableInPolyTime f6 encIn encA) :
    ComputableInPolyTime (fun x => [f1 x, f2 x, f3 x, f4 x, f5 x, f6 x]) encIn (encList encA) :=
  computableInPolyTime_cons_list h1 (computableInPolyTime_list5 h2 h3 h4 h5 h6)

end Papers.arxiv_2506_03638
