module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Beckmann, Anton Setzer, "Access
   Hoare Logic", arXiv:2511.01754, https://arxiv.org/abs/2511.01754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Papers.arxiv_2511_01754.SoundnessCompleteness

/-!
# Section 2 Examples: Electronic Hotel Keys, Bitcoin Locking Scripts, and `CheckList`

Formalization of the three motivating access-security examples from Section 2 of Arnold Beckmann
and Anton Setzer, *Access Hoare Logic*
(`arXiv:2511.01754`), instantiated directly in the `WHILE` language and `aHl` calculus:

1. **Section 2.1 (Access Security for Electronic Keys)**: programs `hotelP1` and `hotelP2`,
   proving both satisfy the standard Hoare triple `{ck1 = dk ∨ ck2 = dk} P {acc = true}`,
   while only `hotelP1` is access secure (provable in `aHl`) and `hotelP2` is not access
   secure whenever the key space is nontrivial.
2. **Section 2.2 (Access Security for Bitcoin)**: standard locking script `bitcoinLockScript`
   and the combined unlocking-then-locking script execution property (Figure 1).
3. **Section 2.3 (Access Security for While Loops)**: program `checkList`, derived in `aHl`
   using the paper's exact loop invariant, together with total termination and exact equality
   of the precondition with both `strongestPre` and `weakestPre`.

## Main definitions

- `Papers.arxiv_2511_01754.HotelVar`, `HotelVal`, `hotelP1`, `hotelP2`, `hotelPre`,
  `hotelPost`
- `Papers.arxiv_2511_01754.BitcoinVar`, `BitcoinVal`, `bitcoinLockScript`, `bitcoinPre`,
  `bitcoinPost`
- `Papers.arxiv_2511_01754.CheckListVar`, `CheckListVal`, `checkList`, `checkListPre`,
  `checkListPost`, `checkListInv`

## Main results

- `hotelP1_hoareTriple`, `hotelP2_hoareTriple`, `hotelP1_accessHoareProvable`,
  `hotelP1_accessHoareTriple`, `hotelP2_not_accessHoareTriple`,
  `hotelP2_not_accessHoareProvable`
- `bitcoinLockScript_accessHoareProvable`, `bitcoinLockScript_hoareTriple`,
  `bitcoin_unlock_then_lock_requires_pre`
- `checkList_accessHoareProvable`, `checkList_accessHoareTriple`, `checkList_terminates`,
  `checkList_hoareTriple`, `checkList_isStrongestPrecondition`,
  `checkList_isWeakestPrecondition`
-/

public section

namespace Papers.arxiv_2511_01754

universe u

/-! ## Section 2.1: Access Security for Electronic Keys -/

section HotelKeys

/-- Program variables for the electronic hotel key system (Section 2.1). -/
inductive HotelVar : Type where
  /-- Door lock key `dk`. -/
  | dk
  /-- First card key `ck1` (previous guest's key). -/
  | ck1
  /-- Second card key `ck2` (new guest's key). -/
  | ck2
  /-- Access granted output flag `acc`. -/
  | acc
  deriving DecidableEq

/-- Value types associated with each variable of the hotel key system. -/
abbrev HotelVal (Key : Type u) : HotelVar → Type u
  | .dk | .ck1 | .ck2 => Key
  | .acc => ULift Bool

variable {Key : Type u} [DecidableEq Key]

/-- Precondition for the hotel key system: `ck1 = dk ∨ ck2 = dk`. -/
def hotelPre (s : State HotelVar (HotelVal Key)) : Prop :=
  s .ck1 = s .dk ∨ s .ck2 = s .dk

/-- Postcondition for the hotel key system: `acc = true`. -/
def hotelPost (s : State HotelVar (HotelVal Key)) : Prop :=
  (s .acc).down = true

/-- Program `P1` from Section 2.1:
`if not (dk == ck1) then { acc := (dk == ck2) } else { dk := ck2; acc := true }`. -/
def hotelP1 : Cmd HotelVar (HotelVal Key) :=
  .ite (fun s ↦ s .dk ≠ s .ck1)
    (.assign .acc fun s ↦ ULift.up (decide (s .dk = s .ck2)))
    (.seq (.assign .dk fun s ↦ s .ck2) (.assign .acc fun _ ↦ ULift.up true))

/-- Program `P2` from Section 2.1 (faulty parsing):
`{ if not (dk == ck1) then { acc := (dk == ck2) } else { dk := ck2 } }; acc := true`. -/
def hotelP2 : Cmd HotelVar (HotelVal Key) :=
  .seq
    (.ite (fun s ↦ s .dk ≠ s .ck1)
      (.assign .acc fun s ↦ ULift.up (decide (s .dk = s .ck2)))
      (.assign .dk fun s ↦ s .ck2))
    (.assign .acc fun _ ↦ ULift.up true)

/-- Section 2.1: `P1` is correct w.r.t. `hotelPre` and `hotelPost` in standard Hoare logic. -/
theorem hotelP1_hoareTriple :
    HoareTriple (whileLTS HotelVar (HotelVal Key)) hotelPre hotelP1 hotelPost := by
  refine hoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hpre⟩
  cases (whileLTS_tr_iff s s' hotelP1).mp htr with
  | ite_true hne hthen =>
    cases hthen
    have hck2 : s .dk = s .ck2 := by
      rcases hpre with h1 | h2
      · exact absurd h1.symm hne
      · exact h2.symm
    simp [hotelPost, Function.update, hck2]
  | ite_false _ helse =>
    cases helse with
    | seq hdk hacc =>
      cases hdk
      cases hacc
      simp [hotelPost, Function.update]

/-- Section 2.1: `P2` is also correct w.r.t. `hotelPre` and `hotelPost` in standard Hoare
logic. -/
theorem hotelP2_hoareTriple :
    HoareTriple (whileLTS HotelVar (HotelVal Key)) hotelPre hotelP2 hotelPost := by
  refine hoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, _⟩
  cases (whileLTS_tr_iff s s' hotelP2).mp htr with
  | seq _ hacc =>
    cases hacc
    simp [hotelPost, Function.update]

/-- Section 2.1: `P1` is provably access secure in `aHl`:
`⊢ ⟨ck1 = dk ∨ ck2 = dk⟩ P1 ⟨acc = true⟩`. -/
theorem hotelP1_accessHoareProvable :
    AccessHoareProvable (Val := HotelVal Key) hotelPre hotelP1 hotelPost := by
  refine .ite ?_ ?_
  · refine .conseq ?_ (.assign hotelPost .acc fun s ↦ ULift.up (decide (s .dk = s .ck2)))
      (entails_refl hotelPost)
    refine entails_iff.mpr fun s hsub _ ↦ ?_
    have hdk : s .dk = s .ck2 := by
      simpa [hotelPost, Function.update] using subst_iff.mp hsub
    exact Or.inr hdk.symm
  · have hstep :
        AccessHoareProvable (Val := HotelVal Key)
          (subst (subst hotelPost .acc fun _ ↦ ULift.up true) .dk fun s ↦ s .ck2)
          (.seq (.assign .dk fun s ↦ s .ck2) (.assign .acc fun _ ↦ ULift.up true))
          hotelPost :=
      .seq (.assign (subst hotelPost .acc fun _ ↦ ULift.up true) .dk fun s ↦ s .ck2)
        (.assign hotelPost .acc fun _ ↦ ULift.up true)
    refine .conseq ?_ hstep (entails_refl hotelPost)
    refine entails_iff.mpr fun s _ hnotne ↦ ?_
    have hdk : s .dk = s .ck1 := Decidable.not_not.mp hnotne
    exact Or.inl hdk.symm

/-- Section 2.1: `P1` is semantically access secure w.r.t. `hotelPre` and `hotelPost`. -/
theorem hotelP1_accessHoareTriple :
    AccessHoareTriple (whileLTS HotelVar (HotelVal Key)) hotelPre hotelP1 hotelPost :=
  soundness hotelP1_accessHoareProvable

/-- Section 2.1: `P2` is NOT access secure w.r.t. `hotelPre` and `hotelPost` whenever there
exist at least two distinct keys (`Nontrivial Key`). -/
theorem hotelP2_not_accessHoareTriple [Nontrivial Key] :
    ¬ AccessHoareTriple (whileLTS HotelVar (HotelVal Key)) hotelPre hotelP2 hotelPost := by
  intro hsec
  obtain ⟨k₀, k₁, hne⟩ := exists_pair_ne Key
  let s : State HotelVar (HotelVal Key)
    | .dk => k₀
    | .ck1 => k₁
    | .ck2 => k₁
    | .acc => ULift.up false
  have hne' : s .dk ≠ s .ck1 := hne
  let s₁ : State HotelVar (HotelVal Key) :=
    Function.update s HotelVar.acc (ULift.up (decide (s .dk = s .ck2)))
  let s' : State HotelVar (HotelVal Key) :=
    Function.update s₁ HotelVar.acc (ULift.up true)
  have hstep₁ :
      Exec (Val := HotelVal Key)
        (.ite (fun t ↦ t .dk ≠ t .ck1)
          (.assign HotelVar.acc fun t ↦ ULift.up (decide (t .dk = t .ck2)))
          (.assign HotelVar.dk fun t ↦ t .ck2))
        s s₁ :=
    .ite_true hne' (.assign HotelVar.acc (fun t ↦ ULift.up (decide (t .dk = t .ck2))) s)
  have hexec : Exec (Val := HotelVal Key) hotelP2 s s' :=
    .seq hstep₁ (.assign HotelVar.acc (fun _ ↦ ULift.up true) s₁)
  have hpost : hotelPost s' := by
    simp [s', hotelPost]
  have hpre : hotelPre s :=
    accessHoareTriple_iff.mp hsec s s' ⟨(whileLTS_tr_iff s s' hotelP2).mpr hexec, hpost⟩
  rcases hpre with h1 | h2
  · exact hne h1.symm
  · exact hne h2.symm

/-- Section 2.1: `P2` is not provable in `aHl` for `hotelPre` and `hotelPost` whenever
`Key` is nontrivial. -/
theorem hotelP2_not_accessHoareProvable [Nontrivial Key] :
    ¬ AccessHoareProvable (Val := HotelVal Key) hotelPre hotelP2 hotelPost :=
  fun h ↦ hotelP2_not_accessHoareTriple (soundness h)

end HotelKeys

/-! ## Section 2.2: Access Security for Bitcoin Locking Scripts -/

section Bitcoin

/-- Program variables for the Bitcoin locking script model (Section 2.2). -/
inductive BitcoinVar : Type where
  /-- Provided public key / address `pubKey`. -/
  | pubKey
  /-- Provided signature `sig`. -/
  | sig
  /-- Script output flag `accept`. -/
  | accept
  deriving DecidableEq

/-- Value types associated with each variable of the Bitcoin script model. -/
abbrev BitcoinVal (PubKey Sig : Type u) : BitcoinVar → Type u
  | .pubKey => PubKey
  | .sig => Sig
  | .accept => ULift Bool

section BitcoinScript

variable {PubKey Sig Hash : Type u} [DecidableEq Hash]
variable (hash : PubKey → Hash) (pubKeyHash : Hash) (verifySig : PubKey → Sig → Bool)

/-- Precondition for a standard Bitcoin locking script `scriptPubKey_{pubKeyHash}`
(Section 2.2): the provided public key hashes to `pubKeyHash` and the signature matches
the public key. -/
def bitcoinPre (s : State BitcoinVar (BitcoinVal PubKey Sig)) : Prop :=
  hash (s .pubKey) = pubKeyHash ∧ verifySig (s .pubKey) (s .sig) = true

/-- Postcondition for a Bitcoin locking script: execution produces `true`. -/
def bitcoinPost (s : State BitcoinVar (BitcoinVal PubKey Sig)) : Prop :=
  (s .accept).down = true

/-- Standard locking script `scriptPubKey_{pubKeyHash}` modeled at the Section 2.2 / Figure 1
(`main.tex:765-855`) level as a `WHILE` assignment checking `hash pubKey = pubKeyHash` and
`verifySig pubKey sig = true`. -/
def bitcoinLockScript : Cmd BitcoinVar (BitcoinVal PubKey Sig) :=
  .assign .accept fun s ↦
    ULift.up (decide (hash (s .pubKey) = pubKeyHash) && verifySig (s .pubKey) (s .sig))

/-- Section 2.2: `bitcoinLockScript` is provably access secure in `aHl`. -/
theorem bitcoinLockScript_accessHoareProvable :
    AccessHoareProvable (Val := BitcoinVal PubKey Sig)
      (bitcoinPre hash pubKeyHash verifySig)
      (bitcoinLockScript hash pubKeyHash verifySig)
      bitcoinPost := by
  refine .conseq ?_ (.assign bitcoinPost .accept _) (entails_refl bitcoinPost)
  refine entails_iff.mpr fun s hsub ↦ ?_
  have hbool :
      (decide (hash (s .pubKey) = pubKeyHash) && verifySig (s .pubKey) (s .sig)) = true := by
    simpa [bitcoinPost, Function.update] using subst_iff.mp hsub
  rw [Bool.and_eq_true, decide_eq_true_eq] at hbool
  exact hbool

/-- Section 2.2: `bitcoinLockScript` satisfies the standard Hoare triple as well. -/
theorem bitcoinLockScript_hoareTriple :
    HoareTriple (whileLTS BitcoinVar (BitcoinVal PubKey Sig))
      (bitcoinPre hash pubKeyHash verifySig)
      (bitcoinLockScript hash pubKeyHash verifySig)
      bitcoinPost := by
  refine hoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hhash, hsig⟩
  cases (whileLTS_tr_iff s s' (bitcoinLockScript hash pubKeyHash verifySig)).mp htr
  simp [bitcoinPost, Function.update, hhash, hsig]

/-- Section 2.2 & Figure 1:
in any successful run of an arbitrary unlocking script `unlock` followed by
`bitcoinLockScript`, the intermediate state produced by `unlock` must satisfy `bitcoinPre`. -/
theorem bitcoin_unlock_then_lock_requires_pre
    (unlock : Cmd BitcoinVar (BitcoinVal PubKey Sig))
    {s s' : State BitcoinVar (BitcoinVal PubKey Sig)}
    (hexec : Exec (.seq unlock (bitcoinLockScript hash pubKeyHash verifySig)) s s')
    (haccept : bitcoinPost s') :
    ∃ sMid, Exec unlock s sMid ∧ bitcoinPre hash pubKeyHash verifySig sMid := by
  cases hexec with
  | seq hunlock hlock =>
    refine ⟨_, hunlock, ?_⟩
    exact accessHoareTriple_iff.mp
      (soundness (bitcoinLockScript_accessHoareProvable hash pubKeyHash verifySig)) _ _
      ⟨(whileLTS_tr_iff _ _ _).mpr hlock, haccept⟩

end BitcoinScript

end Bitcoin

/-! ## Section 2.3: Access Security for While Loops (`CheckList`) -/

section CheckList

/-- Program variables for `CheckList` (Section 2.3). -/
inductive CheckListVar : Type where
  /-- Target passkey `p`. -/
  | key
  /-- Stored passkey list `L`. -/
  | list
  /-- Loop index `i` (1-indexed). -/
  | idx
  /-- Access granted output flag `acc`. -/
  | acc
  deriving DecidableEq

/-- Value types associated with each variable of `CheckList`. -/
abbrev CheckListVal (Key : Type u) : CheckListVar → Type u
  | .key => Key
  | .list => List Key
  | .idx => ULift ℕ
  | .acc => ULift Bool

section CheckListProg

variable {Key : Type u}

/-- Loop guard `i ≤ lh(L)` for `CheckList` (Section 2.3). -/
def checkListGuard (s : State CheckListVar (CheckListVal Key)) : Prop :=
  (s .idx).down ≤ (s .list).length

/-- Loop body of `CheckList`:
`if el(i, L) == p then acc := true else skip; i := i + 1`
using 1-based indexing `1 ≤ i` and `L[i - 1]? = some p`. -/
def checkListBody : Cmd CheckListVar (CheckListVal Key) :=
  .seq
    (.ite (fun s ↦ 1 ≤ (s .idx).down ∧ (s .list)[(s .idx).down - 1]? = some (s .key))
      (.assign .acc fun _ ↦ ULift.up true)
      .skip)
    (.assign .idx fun s ↦ ULift.up ((s .idx).down + 1))

/-- Program `CheckList` from Section 2.3:
`i := 1; acc := false; while i ≤ lh(L) do (if el(i, L) == p then acc := true; i := i + 1)`. -/
def checkList : Cmd CheckListVar (CheckListVal Key) :=
  .seq (.assign .idx fun _ ↦ ULift.up 1)
    (.seq (.assign .acc fun _ ↦ ULift.up false)
      (.whileDo checkListGuard checkListBody))

/-- Precondition for `CheckList` (Section 2.3):
`∃ j, 1 ≤ j ∧ j ≤ lh(L) ∧ el(j, L) = p`. -/
def checkListPre (s : State CheckListVar (CheckListVal Key)) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ (s .list).length ∧ (s .list)[j - 1]? = some (s .key)

/-- Postcondition for `CheckList` (Section 2.3): `acc = true`. -/
def checkListPost (s : State CheckListVar (CheckListVal Key)) : Prop :=
  (s .acc).down = true

/-- Loop invariant for `CheckList` (Section 2.3):
`acc = true ∨ ∃ j, 1 ≤ j ∧ i ≤ j ∧ j ≤ lh(L) ∧ el(j, L) = p`. -/
def checkListInv (s : State CheckListVar (CheckListVal Key)) : Prop :=
  (s .acc).down = true ∨
    ∃ j : ℕ, 1 ≤ j ∧ (s .idx).down ≤ j ∧ j ≤ (s .list).length ∧
      (s .list)[j - 1]? = some (s .key)

/-- Any state satisfying `checkListPost` satisfies the loop invariant `checkListInv`. -/
theorem checkListInv_of_post {s : State CheckListVar (CheckListVal Key)}
    (h : checkListPost s) : checkListInv s :=
  Or.inl h

/-- Any state with `i = 1` satisfying `checkListPre` satisfies the loop invariant
`checkListInv`. -/
theorem checkListInv_of_pre {s : State CheckListVar (CheckListVal Key)}
    (hidx : (s .idx).down = 1) (hpre : checkListPre s) : checkListInv s := by
  obtain ⟨j, hpos, hlen, hel⟩ := hpre
  exact Or.inr ⟨j, hpos, hidx ▸ hpos, hlen, hel⟩

/-- The 1-indexed precondition `checkListPre` is equivalent to list membership `p ∈ L`. -/
theorem checkListPre_iff_mem (s : State CheckListVar (CheckListVal Key)) :
    checkListPre s ↔ s .key ∈ s .list := by
  constructor
  · rintro ⟨j, _, _, hj⟩
    exact List.mem_of_getElem? hj
  · intro hmem
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hk, ?_⟩
    simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hk, hget]

/-- Section 2.3: `CheckList` is provably access secure in `aHl` using the loop invariant
`checkListInv`. -/
theorem checkList_accessHoareProvable :
    AccessHoareProvable (Val := CheckListVal Key) checkListPre checkList checkListPost := by
  -- Step 1: Loop body preserves `checkListInv` under guard `checkListGuard`
  have hbody :
      AccessHoareProvable (Val := CheckListVal Key)
        (fun s ↦ checkListGuard s → checkListInv s)
        checkListBody checkListInv := by
    refine .seq ?_ (.assign checkListInv .idx fun s ↦ ULift.up ((s .idx).down + 1))
    refine .ite ?_ ?_
    · refine .conseq ?_
        (.assign (subst checkListInv .idx fun s ↦ ULift.up ((s .idx).down + 1))
          .acc fun _ ↦ ULift.up true)
        (entails_refl _)
      refine entails_iff.mpr fun s _ ⟨hpos, hel⟩ hle ↦ ?_
      exact Or.inr ⟨(s .idx).down, hpos, Nat.le_refl _, hle, hel⟩
    · refine .conseq ?_ (.skip _) (entails_refl _)
      refine entails_iff.mpr fun s hsub _ _ ↦ ?_
      rcases subst_iff.mp hsub with hacc | ⟨j, hpos, hle, hlen, hel⟩
      · exact Or.inl (by simpa [Function.update] using hacc)
      · refine Or.inr ⟨j, hpos, ?_, ?_, ?_⟩
        · have hsucc : (s .idx).down + 1 ≤ j := by simpa [Function.update] using hle
          exact Nat.le_trans (Nat.le_succ _) hsucc
        · simpa [Function.update] using hlen
        · simpa [Function.update] using hel
  -- Step 2: Apply the while rule and strengthen the postcondition to `checkListPost`
  have hwhile :
      AccessHoareProvable (Val := CheckListVal Key)
        checkListInv (.whileDo checkListGuard checkListBody) checkListPost :=
    .conseq (entails_refl checkListInv) (.whileDo hbody)
      (entails_iff.mpr fun _ hacc _ ↦ Or.inl hacc)
  -- Step 3: Prepend `i := 1; acc := false` and weaken the resulting precondition
  have hseq :
      AccessHoareProvable (Val := CheckListVal Key)
        (subst (subst checkListInv CheckListVar.acc fun _ ↦ ULift.up false)
          CheckListVar.idx fun _ ↦ ULift.up 1)
        checkList checkListPost :=
    .seq (.assign (subst checkListInv .acc fun _ ↦ ULift.up false) .idx fun _ ↦ ULift.up 1)
      (.seq (.assign checkListInv .acc fun _ ↦ ULift.up false) hwhile)
  refine .conseq ?_ hseq (entails_refl checkListPost)
  refine entails_iff.mpr fun s hsub ↦ ?_
  rcases subst_iff.mp (subst_iff.mp hsub) with hfalse | ⟨j, hpos, _, hlen, hel⟩
  · simp [Function.update] at hfalse
  · refine ⟨j, hpos, ?_, ?_⟩
    · simpa [Function.update] using hlen
    · simpa [Function.update] using hel

/-- Section 2.3: `CheckList` is semantically access secure. -/
theorem checkList_accessHoareTriple :
    AccessHoareTriple (whileLTS CheckListVar (CheckListVal Key))
      checkListPre checkList checkListPost :=
  soundness checkList_accessHoareProvable

private theorem checkList_while_terminates :
    ∀ (n : ℕ) (s : State CheckListVar (CheckListVal Key)),
      (s .list).length + 1 - (s .idx).down = n →
      ∃ s', Exec (.whileDo checkListGuard checkListBody) s s' ∧
        ((s' .acc).down = true ↔
          (s .acc).down = true ∨
            ∃ j : ℕ, 1 ≤ j ∧ (s .idx).down ≤ j ∧ j ≤ (s .list).length ∧
              (s .list)[j - 1]? = some (s .key)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hn
    have hgt : (s .list).length < (s .idx).down := Nat.le_of_sub_eq_zero hn
    have hnb : ¬ checkListGuard s := Nat.not_le_of_gt hgt
    refine ⟨s, .while_false hnb, ?_⟩
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, _, hij, hjlen, _⟩)
      · exact h
      · exact absurd (Nat.le_trans hij hjlen) hnb
  | succ m ih =>
    intro s hn
    have hle : (s .idx).down ≤ (s .list).length := by
      by_contra hgt
      have h0 : (s .list).length + 1 - (s .idx).down = 0 :=
        Nat.sub_eq_zero_of_le (Nat.lt_of_not_ge hgt)
      rw [h0] at hn
      exact Nat.noConfusion hn
    let cond : Prop := 1 ≤ (s .idx).down ∧ (s .list)[(s .idx).down - 1]? = some (s .key)
    let sMid : State CheckListVar (CheckListVal Key) :=
      if cond then Function.update s CheckListVar.acc (ULift.up true) else s
    let sNext : State CheckListVar (CheckListVal Key) :=
      Function.update sMid CheckListVar.idx (ULift.up ((sMid .idx).down + 1))
    have hsMid_step :
        Exec (Val := CheckListVal Key)
          (.ite (fun t ↦ 1 ≤ (t .idx).down ∧ (t .list)[(t .idx).down - 1]? = some (t .key))
            (.assign CheckListVar.acc fun _ ↦ ULift.up true) .skip) s sMid := by
      by_cases hc : cond
      · simp only [sMid, hc, ↓reduceIte]
        exact .ite_true hc (.assign CheckListVar.acc (fun _ ↦ ULift.up true) s)
      · simp only [sMid, hc, ↓reduceIte]
        exact .ite_false hc (.skip s)
    have hbody_step : Exec (Val := CheckListVal Key) checkListBody s sNext :=
      .seq hsMid_step (.assign CheckListVar.idx (fun t ↦ ULift.up ((t .idx).down + 1)) sMid)
    have hsMid_idx : (sMid .idx).down = (s .idx).down := by
      by_cases hc : cond <;> simp [sMid, hc]
    have hsMid_list : sMid .list = s .list := by
      by_cases hc : cond <;> simp [sMid, hc]
    have hsMid_key : sMid .key = s .key := by
      by_cases hc : cond <;> simp [sMid, hc]
    have hsNext_idx : (sNext .idx).down = (s .idx).down + 1 := by
      simp [sNext, hsMid_idx]
    have hsNext_list : sNext .list = s .list := by
      simp [sNext, hsMid_list]
    have hsNext_key : sNext .key = s .key := by
      simp [sNext, hsMid_key]
    have hsNext_acc : (sNext .acc).down = true ↔ (s .acc).down = true ∨ cond := by
      by_cases hc : cond <;> simp [sNext, sMid, hc, Function.update]
    have hm : (sNext .list).length + 1 - (sNext .idx).down = m := by
      rw [hsNext_list, hsNext_idx]
      have h1 : (s .list).length + 1 - ((s .idx).down + 1) =
          ((s .list).length + 1 - (s .idx).down) - 1 := by
        rw [Nat.sub_sub]
      rw [h1, hn, Nat.add_sub_cancel]
    obtain ⟨s', hw, hiff⟩ := ih sNext hm
    refine ⟨s', .while_true hle hbody_step hw, ?_⟩
    rw [hiff, hsNext_acc, hsNext_list, hsNext_idx, hsNext_key]
    constructor
    · rintro ((hacc | ⟨hpos, hel⟩) | ⟨j, hpos, hj, hjlen, hel⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨(s .idx).down, hpos, Nat.le_refl _, hle, hel⟩
      · exact Or.inr ⟨j, hpos, Nat.le_trans (Nat.le_succ _) hj, hjlen, hel⟩
    · rintro (hacc | ⟨j, hpos, hj, hjlen, hel⟩)
      · exact Or.inl (Or.inl hacc)
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inl (Or.inr ⟨hpos, hel⟩)
        · exact Or.inr ⟨j, hpos, hlt, hjlen, hel⟩

/-- `CheckList` terminates on every input state (providing a nontrivial total `WHILE`
program instantiating Corollary 5.6). -/
theorem checkList_terminates (s : State CheckListVar (CheckListVal Key)) :
    Terminates (whileLTS CheckListVar (CheckListVal Key)) checkList s := by
  let s₁ : State CheckListVar (CheckListVal Key) :=
    Function.update s CheckListVar.idx (ULift.up 1)
  let s₂ : State CheckListVar (CheckListVal Key) :=
    Function.update s₁ CheckListVar.acc (ULift.up false)
  obtain ⟨s', hw, _⟩ :=
    checkList_while_terminates ((s₂ .list).length + 1 - (s₂ .idx).down) s₂ rfl
  exact terminates_iff.mpr
    ⟨s', (whileLTS_tr_iff s s' checkList).mpr
      (.seq (.assign CheckListVar.idx _ s) (.seq (.assign CheckListVar.acc _ s₁) hw))⟩

/-- `CheckList` also satisfies the standard Hoare triple `{checkListPre} checkList {acc = true}`. -/
theorem checkList_hoareTriple :
    HoareTriple (whileLTS CheckListVar (CheckListVal Key))
      checkListPre checkList checkListPost := by
  refine hoareTriple_iff.mpr ?_
  rintro s s' ⟨htr, hpre⟩
  let s₁ : State CheckListVar (CheckListVal Key) :=
    Function.update s CheckListVar.idx (ULift.up 1)
  let s₂ : State CheckListVar (CheckListVal Key) :=
    Function.update s₁ CheckListVar.acc (ULift.up false)
  obtain ⟨s'', hw, hiff⟩ :=
    checkList_while_terminates ((s₂ .list).length + 1 - (s₂ .idx).down) s₂ rfl
  have hexec : Exec (Val := CheckListVal Key) checkList s s'' :=
    .seq (.assign CheckListVar.idx _ s) (.seq (.assign CheckListVar.acc _ s₁) hw)
  have heq : s' = s'' := exec_deterministic ((whileLTS_tr_iff s s' checkList).mp htr) hexec
  rw [heq]
  have hs₂_idx : (s₂ .idx).down = 1 := by simp [s₂, s₁, Function.update]
  have hs₂_list : s₂ .list = s .list := by simp [s₂, s₁, Function.update]
  have hs₂_key : s₂ .key = s .key := by simp [s₂, s₁, Function.update]
  refine hiff.mpr (Or.inr ?_)
  obtain ⟨j, hpos, hjlen, hel⟩ := hpre
  exact ⟨j, hpos, hs₂_idx ▸ hpos, hs₂_list ▸ hjlen, by simpa [hs₂_list, hs₂_key] using hel⟩

/-- For `CheckList`, `checkListPre` is the exact strongest precondition for `checkListPost`. -/
theorem checkList_isStrongestPrecondition :
    IsStrongestPrecondition (whileLTS CheckListVar (CheckListVal Key))
      checkList checkListPost checkListPre := by
  have hiff : ∀ s, strongestPre (whileLTS CheckListVar (CheckListVal Key))
      checkList checkListPost s ↔ checkListPre s := by
    intro s
    constructor
    · intro h
      obtain ⟨s', htr, hpost⟩ := strongestPre_iff.mp h
      exact accessHoareTriple_iff.mp checkList_accessHoareTriple s s' ⟨htr, hpost⟩
    · intro hpre
      obtain ⟨s', htr⟩ := terminates_iff.mp (checkList_terminates s)
      exact strongestPre_iff.mpr
        ⟨s', htr, hoareTriple_iff.mp checkList_hoareTriple s s' ⟨htr, hpre⟩⟩
  have heq : strongestPre (whileLTS CheckListVar (CheckListVal Key))
      checkList checkListPost = checkListPre :=
    funext fun s ↦ propext (hiff s)
  rw [← heq]
  exact isStrongestPrecondition_strongestPre _ _ _

/-- For `CheckList`, `checkListPre` is also the exact weakest precondition for `checkListPost`,
illustrating Corollary 5.6 on a concrete terminating `WHILE` loop. -/
theorem checkList_isWeakestPrecondition :
    IsWeakestPrecondition (whileLTS CheckListVar (CheckListVal Key))
      checkList checkListPost checkListPre := by
  have heq :
      weakestPre (whileLTS CheckListVar (CheckListVal Key)) checkList checkListPost =
        checkListPre :=
    while_weakestPre_eq_strongestPre_of_terminating
      checkList_terminates
      (isWeakestPrecondition_weakestPre _ _ _)
      checkList_isStrongestPrecondition
  rw [← heq]
  exact isWeakestPrecondition_weakestPre _ _ _

end CheckListProg

end CheckList

end Papers.arxiv_2511_01754
