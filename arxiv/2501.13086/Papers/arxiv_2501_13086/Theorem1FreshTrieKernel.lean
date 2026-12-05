module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

/-!
# Pure-Init Canonicalized Forward State Machine and Radix Trie DP Kernel

This module isolates the pure-`Init` (zero-Mathlib) canonicalized forward timestamp/hop-count state
machine and certified depth-indexed radix trie dynamic program on `triLeafGraph` for
`arXiv:2501.13086v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Canonicalized state representation and order-preserving timestamp ranking**:
   - `CState`, `CState.ts`, `CState.hop`, `initCState`, `rank4`, `canonState`, `cstepRaw`, `cstep`.
2. **Sorted state-distribution list and balanced binary merge**:
   - `cmpNat`, `CState.cmp`, `insertSorted`, `mergeIns`, `mergeSorted`, `mergePairs`, `mergeAll`,
     `addInternalEdge`, `finishStay`, `addTransitions`, `stepDist`, `runDist`.
3. **2-step hop-count accumulator and certified `m = 6` computation**:
   - `HopAcc`, `HopAcc.zero`, `HopAcc.add`, `HopAcc.ofTH`, `HopAcc.step1`, `step2Internal`,
     `finishStayHop`, `HopAcc.step2`, `sumHopPairs`, `sumHopAll`, `collectStep2`,
     `fwdTriLeafHops6`, `fwdTriLeafHops6_val`.
-/

public section

namespace Papers.arxiv_2501_13086

/-! ### 1. Canonicalized State Representation and Timestamp Ranking -/

/-- Canonicalized 4-vertex timestamp and hop-count state on `triLeafGraph`. -/
structure CState where
  /-- Canonicalized timestamp at vertex `0` (`0` = unreceived). -/
  t0 : Nat
  /-- Hop count at vertex `0`. -/
  h0 : Nat
  /-- Canonicalized timestamp at vertex `1` (`0` = unreceived). -/
  t1 : Nat
  /-- Hop count at vertex `1`. -/
  h1 : Nat
  /-- Canonicalized timestamp at vertex `2` (`0` = unreceived). -/
  t2 : Nat
  /-- Hop count at vertex `2`. -/
  h2 : Nat
  /-- Canonicalized timestamp at vertex `3` (`0` = unreceived). -/
  t3 : Nat
  /-- Hop count at vertex `3`. -/
  h3 : Nat
  deriving DecidableEq

/-- Timestamp coordinate at vertex `v : Fin 4`. -/
def CState.ts (s : CState) (v : Fin 4) : Nat :=
  match v with
  | ⟨0, _⟩ => s.t0
  | ⟨1, _⟩ => s.t1
  | ⟨2, _⟩ => s.t2
  | ⟨3, _⟩ => s.t3

theorem CState.ts_def (s : CState) (v : Fin 4) :
    s.ts v = match v with
      | ⟨0, _⟩ => s.t0
      | ⟨1, _⟩ => s.t1
      | ⟨2, _⟩ => s.t2
      | ⟨3, _⟩ => s.t3 := by rfl

/-- Hop-count coordinate at vertex `v : Fin 4`. -/
def CState.hop (s : CState) (v : Fin 4) : Nat :=
  match v with
  | ⟨0, _⟩ => s.h0
  | ⟨1, _⟩ => s.h1
  | ⟨2, _⟩ => s.h2
  | ⟨3, _⟩ => s.h3

theorem CState.hop_def (s : CState) (v : Fin 4) :
    s.hop v = match v with
      | ⟨0, _⟩ => s.h0
      | ⟨1, _⟩ => s.h1
      | ⟨2, _⟩ => s.h2
      | ⟨3, _⟩ => s.h3 := by rfl

/-- Initial canonicalized state with all timestamps and hop counts set to `0`. -/
def initCState : CState := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem initCState_def : initCState = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by rfl

/-- Order-preserving canonical rank of `x` among positive distinct entries of `{a, b, c, d}`. -/
def rank4 (a b c d x : Nat) : Nat :=
  if x == 0 then 0
  else 1 +
    (Nat.blt 0 a && Nat.blt a x).toNat +
    (Nat.blt 0 b && Nat.blt b x && !(b == a)).toNat +
    (Nat.blt 0 c && Nat.blt c x && !(c == a) && !(c == b)).toNat +
    (Nat.blt 0 d && Nat.blt d x && !(d == a) && !(d == b) && !(d == c)).toNat

theorem bool_toNat_eq_ite (b : Bool) : b.toNat = if b then 1 else 0 := by
  cases b <;> rfl

private theorem not_beq_eq_true_iff (x y : Nat) : (!(x == y)) = true ↔ x ≠ y := by
  cases h : x == y
  · have hne : x ≠ y := fun heq ↦ Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr heq))
    exact ⟨fun _ ↦ hne, fun _ ↦ rfl⟩
  · have heq : x = y := beq_iff_eq.mp h
    exact ⟨fun hnt ↦ False.elim (Bool.false_ne_true hnt), fun hne ↦ False.elim (hne heq)⟩

theorem rank4_eq_ite (a b c d x : Nat) :
    rank4 a b c d x =
      if x = 0 then 0
      else 1 +
        (if 0 < a ∧ a < x then 1 else 0) +
        (if 0 < b ∧ b < x ∧ b ≠ a then 1 else 0) +
        (if 0 < c ∧ c < x ∧ c ≠ a ∧ c ≠ b then 1 else 0) +
        (if 0 < d ∧ d < x ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0) := by
  simp only [rank4, bool_toNat_eq_ite, beq_iff_eq, Bool.and_eq_true, Nat.blt_eq,
    not_beq_eq_true_iff, and_assoc]

theorem rank4_eq_zero_iff (a b c d x : Nat) : rank4 a b c d x = 0 ↔ x = 0 := by
  rw [rank4_eq_ite]
  by_cases h : x = 0
  · simp [h]
  · simp [h]

private theorem ite_one_zero_le_one (P : Prop) [Decidable P] : (if P then 1 else 0) ≤ 1 := by
  by_cases h : P <;> simp [h]

private theorem ite_one_zero_mono {P Q : Prop} [Decidable P] [Decidable Q] (hpq : P → Q) :
    (if P then 1 else 0) ≤ (if Q then 1 else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  exact absurd (hpq hp) hq

private theorem ite_one_zero_lt {P Q : Prop} [Decidable P] [Decidable Q] (hn : ¬ P) (hq : Q) :
    (if P then 1 else 0) < (if Q then 1 else 0) := by
  simp [hn, hq]

theorem rank4_lt_five (a b c d x : Nat)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) : rank4 a b c d x < 5 := by
  rw [rank4_eq_ite]
  have h1 : (if 0 < a ∧ a < x then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  have h2 : (if 0 < b ∧ b < x ∧ b ≠ a then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  have h3 : (if 0 < c ∧ c < x ∧ c ≠ a ∧ c ≠ b then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  have h4 : (if 0 < d ∧ d < x ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0) ≤ 1 := ite_one_zero_le_one _
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    rcases hx with rfl | rfl | rfl | rfl
    · have : (if 0 < x ∧ x < x then 1 else 0) = 0 := by simp
      omega
    · have : (if 0 < x ∧ x < x ∧ x ≠ a then 1 else 0) = 0 := by simp
      omega
    · have : (if 0 < x ∧ x < x ∧ x ≠ a ∧ x ≠ b then 1 else 0) = 0 := by simp
      omega
    · have : (if 0 < x ∧ x < x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c then 1 else 0) = 0 := by simp
      omega

theorem rank4_lt_of_lt (a b c d x y : Nat)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hxy : x < y) :
    rank4 a b c d x < rank4 a b c d y := by
  rw [rank4_eq_ite, rank4_eq_ite]
  have h1 : (if 0 < a ∧ a < x then 1 else 0) ≤ if 0 < a ∧ a < y then 1 else 0 :=
    ite_one_zero_mono fun ⟨h0, hax⟩ ↦ ⟨h0, Nat.lt_trans hax hxy⟩
  have h2 : (if 0 < b ∧ b < x ∧ b ≠ a then 1 else 0) ≤
      if 0 < b ∧ b < y ∧ b ≠ a then 1 else 0 :=
    ite_one_zero_mono fun ⟨h0, hbx, hne⟩ ↦ ⟨h0, Nat.lt_trans hbx hxy, hne⟩
  have h3 : (if 0 < c ∧ c < x ∧ c ≠ a ∧ c ≠ b then 1 else 0) ≤
      if 0 < c ∧ c < y ∧ c ≠ a ∧ c ≠ b then 1 else 0 :=
    ite_one_zero_mono fun ⟨h0, hcx, hnea, hneb⟩ ↦ ⟨h0, Nat.lt_trans hcx hxy, hnea, hneb⟩
  have h4 : (if 0 < d ∧ d < x ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0) ≤
      if 0 < d ∧ d < y ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c then 1 else 0 :=
    ite_one_zero_mono fun ⟨h0, hdx, hnea, hneb, hnec⟩ ↦
      ⟨h0, Nat.lt_trans hdx hxy, hnea, hneb, hnec⟩
  have hy0 : y ≠ 0 := by omega
  simp only [hy0, ↓reduceIte]
  by_cases hx0 : x = 0
  · simp [hx0]; omega
  · simp only [hx0, ↓reduceIte]
    have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    by_cases hxa : x = a
    · subst hxa
      have hs := ite_one_zero_lt (P := 0 < x ∧ x < x) (Q := 0 < x ∧ x < y)
        (fun h ↦ Nat.lt_irrefl x h.2) ⟨hxpos, hxy⟩
      omega
    · by_cases hxb : x = b
      · subst hxb
        have hs := ite_one_zero_lt (P := 0 < x ∧ x < x ∧ x ≠ a) (Q := 0 < x ∧ x < y ∧ x ≠ a)
          (fun h ↦ Nat.lt_irrefl x h.2.1) ⟨hxpos, hxy, hxa⟩
        omega
      · by_cases hxc : x = c
        · subst hxc
          have hs := ite_one_zero_lt (P := 0 < x ∧ x < x ∧ x ≠ a ∧ x ≠ b)
            (Q := 0 < x ∧ x < y ∧ x ≠ a ∧ x ≠ b)
            (fun h ↦ Nat.lt_irrefl x h.2.1) ⟨hxpos, hxy, hxa, hxb⟩
          omega
        · have hxd : x = d := by
            rcases hx with rfl | rfl | rfl | rfl
            · exact absurd rfl hxa
            · exact absurd rfl hxb
            · exact absurd rfl hxc
            · rfl
          subst hxd
          have hs := ite_one_zero_lt (P := 0 < x ∧ x < x ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
            (Q := 0 < x ∧ x < y ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
            (fun h ↦ Nat.lt_irrefl x h.2.1) ⟨hxpos, hxy, hxa, hxb, hxc⟩
          omega

theorem rank4_lt_iff (a b c d x y : Nat)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d) :
    rank4 a b c d x < rank4 a b c d y ↔ x < y := by
  constructor
  · intro hlt
    cases Nat.lt_or_ge x y with
    | inl h => exact h
    | inr hle =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hyx
      · exact False.elim (Nat.lt_irrefl _ hlt)
      · exact False.elim (Nat.lt_asymm (rank4_lt_of_lt a b c d y x hy hyx) hlt)
  · exact rank4_lt_of_lt a b c d x y hx

/-- Canonicalizes timestamps of a `CState` via `rank4` while preserving hop counts. -/
def canonState (s : CState) : CState :=
  let r := rank4 s.t0 s.t1 s.t2 s.t3
  ⟨r s.t0, s.h0, r s.t1, s.h1, r s.t2, s.h2, r s.t3, s.h3⟩

theorem canonState_def (s : CState) :
    canonState s =
      let r := rank4 s.t0 s.t1 s.t2 s.t3
      ⟨r s.t0, s.h0, r s.t1, s.h1, r s.t2, s.h2, r s.t3, s.h3⟩ := by rfl

/-- Uncanonicalized single-channel forward transition on `triLeafGraph`. -/
def cstepRaw (s : CState) (idx : Fin 12) : CState :=
  match idx with
  | ⟨0, _⟩ => { s with t0 := 5, h0 := 1 }
  | ⟨1, _⟩ => { s with t1 := 5, h1 := 1 }
  | ⟨2, _⟩ => { s with t2 := 5, h2 := 1 }
  | ⟨3, _⟩ => { s with t3 := 5, h3 := 1 }
  | ⟨4, _⟩ => if s.t1 < s.t0 then { s with t1 := s.t0, h1 := s.h0 + 1 } else s
  | ⟨5, _⟩ => if s.t2 < s.t0 then { s with t2 := s.t0, h2 := s.h0 + 1 } else s
  | ⟨6, _⟩ => if s.t3 < s.t0 then { s with t3 := s.t0, h3 := s.h0 + 1 } else s
  | ⟨7, _⟩ => if s.t0 < s.t1 then { s with t0 := s.t1, h0 := s.h1 + 1 } else s
  | ⟨8, _⟩ => if s.t2 < s.t1 then { s with t2 := s.t1, h2 := s.h1 + 1 } else s
  | ⟨9, _⟩ => if s.t0 < s.t2 then { s with t0 := s.t2, h0 := s.h2 + 1 } else s
  | ⟨10, _⟩ => if s.t1 < s.t2 then { s with t1 := s.t2, h1 := s.h2 + 1 } else s
  | ⟨11, _⟩ => if s.t0 < s.t3 then { s with t0 := s.t3, h0 := s.h3 + 1 } else s

theorem cstepRaw_def (s : CState) (idx : Fin 12) :
    cstepRaw s idx =
      match idx with
      | ⟨0, _⟩ => { s with t0 := 5, h0 := 1 }
      | ⟨1, _⟩ => { s with t1 := 5, h1 := 1 }
      | ⟨2, _⟩ => { s with t2 := 5, h2 := 1 }
      | ⟨3, _⟩ => { s with t3 := 5, h3 := 1 }
      | ⟨4, _⟩ => if s.t1 < s.t0 then { s with t1 := s.t0, h1 := s.h0 + 1 } else s
      | ⟨5, _⟩ => if s.t2 < s.t0 then { s with t2 := s.t0, h2 := s.h0 + 1 } else s
      | ⟨6, _⟩ => if s.t3 < s.t0 then { s with t3 := s.t0, h3 := s.h0 + 1 } else s
      | ⟨7, _⟩ => if s.t0 < s.t1 then { s with t0 := s.t1, h0 := s.h1 + 1 } else s
      | ⟨8, _⟩ => if s.t2 < s.t1 then { s with t2 := s.t1, h2 := s.h1 + 1 } else s
      | ⟨9, _⟩ => if s.t0 < s.t2 then { s with t0 := s.t2, h0 := s.h2 + 1 } else s
      | ⟨10, _⟩ => if s.t1 < s.t2 then { s with t1 := s.t2, h1 := s.h2 + 1 } else s
      | ⟨11, _⟩ => if s.t0 < s.t3 then { s with t0 := s.t3, h0 := s.h3 + 1 } else s := by rfl

theorem cstepRaw_0 (s : CState) : cstepRaw s 0 = { s with t0 := 5, h0 := 1 } := by rfl
theorem cstepRaw_1 (s : CState) : cstepRaw s 1 = { s with t1 := 5, h1 := 1 } := by rfl
theorem cstepRaw_2 (s : CState) : cstepRaw s 2 = { s with t2 := 5, h2 := 1 } := by rfl
theorem cstepRaw_3 (s : CState) : cstepRaw s 3 = { s with t3 := 5, h3 := 1 } := by rfl
theorem cstepRaw_4 (s : CState) :
    cstepRaw s 4 = if s.t1 < s.t0 then { s with t1 := s.t0, h1 := s.h0 + 1 } else s := by rfl
theorem cstepRaw_5 (s : CState) :
    cstepRaw s 5 = if s.t2 < s.t0 then { s with t2 := s.t0, h2 := s.h0 + 1 } else s := by rfl
theorem cstepRaw_6 (s : CState) :
    cstepRaw s 6 = if s.t3 < s.t0 then { s with t3 := s.t0, h3 := s.h0 + 1 } else s := by rfl
theorem cstepRaw_7 (s : CState) :
    cstepRaw s 7 = if s.t0 < s.t1 then { s with t0 := s.t1, h0 := s.h1 + 1 } else s := by rfl
theorem cstepRaw_8 (s : CState) :
    cstepRaw s 8 = if s.t2 < s.t1 then { s with t2 := s.t1, h2 := s.h1 + 1 } else s := by rfl
theorem cstepRaw_9 (s : CState) :
    cstepRaw s 9 = if s.t0 < s.t2 then { s with t0 := s.t2, h0 := s.h2 + 1 } else s := by rfl
theorem cstepRaw_10 (s : CState) :
    cstepRaw s 10 = if s.t1 < s.t2 then { s with t1 := s.t2, h1 := s.h2 + 1 } else s := by rfl
theorem cstepRaw_11 (s : CState) :
    cstepRaw s 11 = if s.t0 < s.t3 then { s with t0 := s.t3, h0 := s.h3 + 1 } else s := by rfl

/-- Canonicalized single-channel forward transition on `triLeafGraph`. -/
def cstep (s : CState) (idx : Fin 12) : CState :=
  canonState (cstepRaw s idx)

theorem cstep_def (s : CState) (idx : Fin 12) :
    cstep s idx = canonState (cstepRaw s idx) := by rfl

theorem cstate_ts_mem (s : CState) (v : Fin 4) :
    s.ts v = s.t0 ∨ s.ts v = s.t1 ∨ s.ts v = s.t2 ∨ s.ts v = s.t3 := by
  rcases v with ⟨_ | _ | _ | _ | _, hv⟩ <;> simp [CState.ts]
  omega

theorem canonState_ts_apply (s : CState) (v : Fin 4) :
    (canonState s).ts v = rank4 s.t0 s.t1 s.t2 s.t3 (s.ts v) := by
  rcases v with ⟨_ | _ | _ | _ | _, hv⟩ <;> first | rfl | omega

theorem canonState_hop_apply (s : CState) (v : Fin 4) :
    (canonState s).hop v = s.hop v := by
  rcases v with ⟨_ | _ | _ | _ | _, hv⟩ <;> first | rfl | omega

/-! ### 2. Sorted State-Distribution List and Balanced Binary Merge -/

/-- Decidable three-way ordering on `Nat`. -/
def cmpNat (x y : Nat) : Ordering :=
  if Nat.blt x y then .lt else if Nat.blt y x then .gt else .eq

theorem eq_of_cmpNat_eq {x y : Nat} (h : cmpNat x y = .eq) : x = y := by
  by_cases h1 : Nat.blt x y = true
  · simp [cmpNat, h1] at h
  · by_cases h2 : Nat.blt y x = true
    · simp [cmpNat, h1, h2] at h
    · have hx : ¬ x < y := fun hlt ↦ h1 (Nat.blt_eq.mpr hlt)
      have hy : ¬ y < x := fun hlt ↦ h2 (Nat.blt_eq.mpr hlt)
      omega

theorem eq_of_cmpNat_step {x y : Nat} {r : Ordering}
    (h : (match cmpNat x y with | .eq => r | o => o) = .eq) : x = y ∧ r = .eq := by
  cases hxy : cmpNat x y with
  | lt => rw [hxy] at h; cases h
  | gt => rw [hxy] at h; cases h
  | eq => rw [hxy] at h; exact ⟨eq_of_cmpNat_eq hxy, h⟩

/-- Lexicographic comparison on `CState`. -/
def CState.cmp (a b : CState) : Ordering :=
  match cmpNat a.t0 b.t0 with
  | .eq => match cmpNat a.t1 b.t1 with
    | .eq => match cmpNat a.t2 b.t2 with
      | .eq => match cmpNat a.t3 b.t3 with
        | .eq => match cmpNat a.h0 b.h0 with
          | .eq => match cmpNat a.h1 b.h1 with
            | .eq => match cmpNat a.h2 b.h2 with
              | .eq => cmpNat a.h3 b.h3
              | r => r
            | r => r
          | r => r
        | r => r
      | r => r
    | r => r
  | r => r

theorem CState.eq_of_cmp_eq {a b : CState} (h : a.cmp b = .eq) : a = b := by
  cases a; cases b
  dsimp only [CState.cmp] at h
  obtain ⟨ht0, h⟩ := eq_of_cmpNat_step h
  obtain ⟨ht1, h⟩ := eq_of_cmpNat_step h
  obtain ⟨ht2, h⟩ := eq_of_cmpNat_step h
  obtain ⟨ht3, h⟩ := eq_of_cmpNat_step h
  obtain ⟨hh0, h⟩ := eq_of_cmpNat_step h
  obtain ⟨hh1, h⟩ := eq_of_cmpNat_step h
  obtain ⟨hh2, h⟩ := eq_of_cmpNat_step h
  have hh3 := eq_of_cmpNat_eq h
  subst ht0; subst ht1; subst ht2; subst ht3
  subst hh0; subst hh1; subst hh2; subst hh3
  rfl

/-- Inserts a weighted canonicalized state `(s, w)` into a `CState.cmp`-sorted association list. -/
def insertSorted (s : CState) (w : Nat) : List (CState × Nat) → List (CState × Nat)
  | [] => [(s, w)]
  | (s', w') :: rest =>
    match s.cmp s' with
    | .eq => (s', w' + w) :: rest
    | .lt => (s, w) :: (s', w') :: rest
    | .gt => (s', w') :: insertSorted s w rest

theorem insertSorted_nil (s : CState) (w : Nat) : insertSorted s w [] = [(s, w)] := by rfl

theorem insertSorted_cons (s : CState) (w : Nat) (s' : CState) (w' : Nat)
    (rest : List (CState × Nat)) :
    insertSorted s w ((s', w') :: rest) =
      match s.cmp s' with
      | .eq => (s', w' + w) :: rest
      | .lt => (s, w) :: (s', w') :: rest
      | .gt => (s', w') :: insertSorted s w rest := by rfl

/-- Merges a head entry `(s1, w1)` and tail continuation `mergeR1` into a sorted list. -/
def mergeIns (s1 : CState) (w1 : Nat) (r1 : List (CState × Nat))
    (mergeR1 : List (CState × Nat) → List (CState × Nat)) :
    List (CState × Nat) → List (CState × Nat)
  | [] => (s1, w1) :: r1
  | (s2, w2) :: r2 =>
    match s1.cmp s2 with
    | .eq => (s1, w1 + w2) :: mergeR1 r2
    | .lt => (s1, w1) :: mergeR1 ((s2, w2) :: r2)
    | .gt => (s2, w2) :: mergeIns s1 w1 r1 mergeR1 r2

theorem mergeIns_nil (s1 : CState) (w1 : Nat) (r1 : List (CState × Nat))
    (mergeR1 : List (CState × Nat) → List (CState × Nat)) :
    mergeIns s1 w1 r1 mergeR1 [] = (s1, w1) :: r1 := by rfl

theorem mergeIns_cons (s1 : CState) (w1 : Nat) (r1 : List (CState × Nat))
    (mergeR1 : List (CState × Nat) → List (CState × Nat))
    (s2 : CState) (w2 : Nat) (r2 : List (CState × Nat)) :
    mergeIns s1 w1 r1 mergeR1 ((s2, w2) :: r2) =
      match s1.cmp s2 with
      | .eq => (s1, w1 + w2) :: mergeR1 r2
      | .lt => (s1, w1) :: mergeR1 ((s2, w2) :: r2)
      | .gt => (s2, w2) :: mergeIns s1 w1 r1 mergeR1 r2 := by rfl

/-- Merges two `CState.cmp`-sorted weighted state lists, summing matching weights. -/
def mergeSorted : List (CState × Nat) → List (CState × Nat) → List (CState × Nat)
  | [], ys => ys
  | (s1, w1) :: r1, ys => mergeIns s1 w1 r1 (mergeSorted r1) ys

theorem mergeSorted_nil (ys : List (CState × Nat)) : mergeSorted [] ys = ys := by rfl

theorem mergeSorted_cons (s1 : CState) (w1 : Nat) (r1 ys : List (CState × Nat)) :
    mergeSorted ((s1, w1) :: r1) ys = mergeIns s1 w1 r1 (mergeSorted r1) ys := by rfl

/-- Pairwise balanced merge pass over a list of sorted state-weight distributions. -/
def mergePairs : List (List (CState × Nat)) → List (List (CState × Nat))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeSorted x y :: mergePairs rest

theorem mergePairs_nil : mergePairs [] = [] := by rfl

theorem mergePairs_singleton (x : List (CState × Nat)) : mergePairs [x] = [x] := by rfl

theorem mergePairs_cons (x y : List (CState × Nat)) (rest : List (List (CState × Nat))) :
    mergePairs (x :: y :: rest) = mergeSorted x y :: mergePairs rest := by rfl

/-- Depth-bounded balanced binary merge of a list of sorted state-weight distributions. -/
def mergeAll : Nat → List (List (CState × Nat)) → List (CState × Nat)
  | 0, xss => xss.foldl mergeSorted []
  | _ + 1, [] => []
  | _ + 1, [x] => x
  | k + 1, x :: y :: rest => mergeAll k (mergePairs (x :: y :: rest))

theorem mergeAll_zero (xss : List (List (CState × Nat))) :
    mergeAll 0 xss = xss.foldl mergeSorted [] := by rfl

theorem mergeAll_nil (k : Nat) : mergeAll (k + 1) [] = [] := by rfl

theorem mergeAll_singleton (k : Nat) (x : List (CState × Nat)) : mergeAll (k + 1) [x] = x := by rfl

theorem mergeAll_cons (k : Nat) (x y : List (CState × Nat))
    (rest : List (List (CState × Nat))) :
    mergeAll (k + 1) (x :: y :: rest) = mergeAll k (mergePairs (x :: y :: rest)) := by rfl

/-- Accumulates either an active internal edge transition or a self-loop weight into
`(cnt, acc)`. -/
def addInternalEdge (cond : Bool) (next : CState) (wt w : Nat) :
    Nat × List (CState × Nat) → Nat × List (CState × Nat)
  | (cnt, acc) =>
    if cond then (cnt, insertSorted next (w * wt) acc) else (cnt + wt, acc)

theorem addInternalEdge_def (cond : Bool) (next : CState) (wt w cnt : Nat)
    (acc : List (CState × Nat)) :
    addInternalEdge cond next wt w (cnt, acc) =
      if cond then (cnt, insertSorted next (w * wt) acc) else (cnt + wt, acc) := by rfl

/-- Flushes accumulated self-loop weight `cnt` on canonicalized `s` into `acc`. -/
def finishStay (s : CState) (w : Nat) : Nat × List (CState × Nat) → List (CState × Nat)
  | (cnt, acc) => if cnt == 0 then acc else insertSorted (canonState s) (w * cnt) acc

theorem finishStay_def (s : CState) (w cnt : Nat) (acc : List (CState × Nat)) :
    finishStay s w (cnt, acc) =
      if cnt == 0 then acc else insertSorted (canonState s) (w * cnt) acc := by rfl

/-- Inserts all 12 uniformized forward transitions out of `(s, w)` into `acc`. -/
def addTransitions (s : CState) (w : Nat) (acc : List (CState × Nat)) :
    List (CState × Nat) :=
  let acc := insertSorted (cstep s 0) (w * 3) acc
  let acc := insertSorted (cstep s 1) (w * 3) acc
  let acc := insertSorted (cstep s 2) (w * 3) acc
  let acc := insertSorted (cstep s 3) (w * 3) acc
  let st : Nat × List (CState × Nat) := (0, acc)
    |> addInternalEdge (Nat.blt s.t1 s.t0) (cstep s 4) 4 w
    |> addInternalEdge (Nat.blt s.t2 s.t0) (cstep s 5) 4 w
    |> addInternalEdge (Nat.blt s.t3 s.t0) (cstep s 6) 4 w
    |> addInternalEdge (Nat.blt s.t0 s.t1) (cstep s 7) 6 w
    |> addInternalEdge (Nat.blt s.t2 s.t1) (cstep s 8) 6 w
    |> addInternalEdge (Nat.blt s.t0 s.t2) (cstep s 9) 6 w
    |> addInternalEdge (Nat.blt s.t1 s.t2) (cstep s 10) 6 w
    |> addInternalEdge (Nat.blt s.t0 s.t3) (cstep s 11) 12 w
  finishStay s w st

theorem addTransitions_def (s : CState) (w : Nat) (acc : List (CState × Nat)) :
    addTransitions s w acc =
      let acc := insertSorted (cstep s 0) (w * 3) acc
      let acc := insertSorted (cstep s 1) (w * 3) acc
      let acc := insertSorted (cstep s 2) (w * 3) acc
      let acc := insertSorted (cstep s 3) (w * 3) acc
      let st : Nat × List (CState × Nat) := (0, acc)
        |> addInternalEdge (Nat.blt s.t1 s.t0) (cstep s 4) 4 w
        |> addInternalEdge (Nat.blt s.t2 s.t0) (cstep s 5) 4 w
        |> addInternalEdge (Nat.blt s.t3 s.t0) (cstep s 6) 4 w
        |> addInternalEdge (Nat.blt s.t0 s.t1) (cstep s 7) 6 w
        |> addInternalEdge (Nat.blt s.t2 s.t1) (cstep s 8) 6 w
        |> addInternalEdge (Nat.blt s.t0 s.t2) (cstep s 9) 6 w
        |> addInternalEdge (Nat.blt s.t1 s.t2) (cstep s 10) 6 w
        |> addInternalEdge (Nat.blt s.t0 s.t3) (cstep s 11) 12 w
      finishStay s w st := by rfl

theorem cstep_4_false {s : CState} (h : Nat.blt s.t1 s.t0 = false) :
    cstep s 4 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t1 < s.t0 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_5_false {s : CState} (h : Nat.blt s.t2 s.t0 = false) :
    cstep s 5 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t2 < s.t0 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_6_false {s : CState} (h : Nat.blt s.t3 s.t0 = false) :
    cstep s 6 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t3 < s.t0 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_7_false {s : CState} (h : Nat.blt s.t0 s.t1 = false) :
    cstep s 7 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t0 < s.t1 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_8_false {s : CState} (h : Nat.blt s.t2 s.t1 = false) :
    cstep s 8 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t2 < s.t1 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_9_false {s : CState} (h : Nat.blt s.t0 s.t2 = false) :
    cstep s 9 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t0 < s.t2 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_10_false {s : CState} (h : Nat.blt s.t1 s.t2 = false) :
    cstep s 10 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t1 < s.t2 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

theorem cstep_11_false {s : CState} (h : Nat.blt s.t0 s.t3 = false) :
    cstep s 11 = canonState s := by
  simp [cstep, cstepRaw, show ¬ s.t0 < s.t3 from fun x ↦ by cases h.symm.trans (Nat.blt_eq.mpr x)]

/-- Advances a weighted canonicalized-state distribution by one uniformized jump step. -/
def stepDist (xs : List (CState × Nat)) : List (CState × Nat) :=
  mergeAll 12 (xs.map fun p ↦ addTransitions p.1 p.2 [])

theorem stepDist_def (xs : List (CState × Nat)) :
    stepDist xs = mergeAll 12 (xs.map fun p ↦ addTransitions p.1 p.2 []) := by rfl

/-- Exact weighted canonicalized-state distribution after `m` uniformized steps from
`initCState`. -/
def runDist : Nat → List (CState × Nat)
  | 0 => [(initCState, 1)]
  | m + 1 => stepDist (runDist m)

theorem runDist_zero : runDist 0 = [(initCState, 1)] := by rfl

theorem runDist_succ (m : Nat) : runDist (m + 1) = stepDist (runDist m) := by rfl

/-! ### 3. 2-Step Hop-Count Collection and Certified `m = 6` Evaluation -/

/-- Exact integer accumulator tracking vertex-1 hop counts `1, 2, 3, 4` and overflow weight. -/
structure HopAcc where
  /-- Accumulated weight for hop count `1`. -/
  c1 : Nat
  /-- Accumulated weight for hop count `2`. -/
  c2 : Nat
  /-- Accumulated weight for hop count `3`. -/
  c3 : Nat
  /-- Accumulated weight for hop count `4`. -/
  c4 : Nat
  /-- Accumulated weight for overflow hop counts (`∉ {1, 2, 3, 4}`). -/
  other : Nat
  deriving DecidableEq

/-- Zero hop-count accumulator. -/
def HopAcc.zero : HopAcc := ⟨0, 0, 0, 0, 0⟩

theorem HopAcc.zero_def : HopAcc.zero = ⟨0, 0, 0, 0, 0⟩ := by rfl

/-- Componentwise sum of two `HopAcc` accumulators. -/
def HopAcc.add : HopAcc → HopAcc → HopAcc
  | ⟨a1, a2, a3, a4, ao⟩, ⟨b1, b2, b3, b4, bo⟩ =>
    ⟨a1 + b1, a2 + b2, a3 + b3, a4 + b4, ao + bo⟩

theorem HopAcc.add_apply (a b : HopAcc) :
    a.add b = ⟨a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.other + b.other⟩ := by
  cases a; cases b; rfl

theorem HopAcc.add_other (a b : HopAcc) : (a.add b).other = a.other + b.other := by
  cases a; cases b; rfl

/-- Encodes weight `w` at vertex-1 timestamp `t` and hop count `h` into a `HopAcc`. -/
def HopAcc.ofTH (t h w : Nat) : HopAcc :=
  if t == 0 then HopAcc.zero
  else match h with
    | 1 => ⟨w, 0, 0, 0, 0⟩
    | 2 => ⟨0, w, 0, 0, 0⟩
    | 3 => ⟨0, 0, w, 0, 0⟩
    | 4 => ⟨0, 0, 0, w, 0⟩
    | _ => ⟨0, 0, 0, 0, w⟩

theorem HopAcc.ofTH_def (t h w : Nat) :
    HopAcc.ofTH t h w =
      if t == 0 then HopAcc.zero
      else match h with
        | 1 => ⟨w, 0, 0, 0, 0⟩
        | 2 => ⟨0, w, 0, 0, 0⟩
        | 3 => ⟨0, 0, w, 0, 0⟩
        | 4 => ⟨0, 0, 0, w, 0⟩
        | _ => ⟨0, 0, 0, 0, w⟩ := by rfl

/-- Accumulates 1-step forward hop-count weights out of `(s, w)`. -/
def HopAcc.step1 (s : CState) (w : Nat) : HopAcc :=
  let a1 : HopAcc := ⟨w * 3, 0, 0, 0, 0⟩
  let a4 := if Nat.blt s.t1 s.t0 then HopAcc.ofTH s.t0 (s.h0 + 1) (w * 4)
            else HopAcc.ofTH s.t1 s.h1 (w * 4)
  let a10 := if Nat.blt s.t1 s.t2 then HopAcc.ofTH s.t2 (s.h2 + 1) (w * 6)
             else HopAcc.ofTH s.t1 s.h1 (w * 6)
  let aRest := HopAcc.ofTH s.t1 s.h1 (w * 47)
  (a1.add a4).add (a10.add aRest)

theorem HopAcc.step1_def (s : CState) (w : Nat) :
    HopAcc.step1 s w =
      let a1 : HopAcc := ⟨w * 3, 0, 0, 0, 0⟩
      let a4 := if Nat.blt s.t1 s.t0 then HopAcc.ofTH s.t0 (s.h0 + 1) (w * 4)
                else HopAcc.ofTH s.t1 s.h1 (w * 4)
      let a10 := if Nat.blt s.t1 s.t2 then HopAcc.ofTH s.t2 (s.h2 + 1) (w * 6)
                 else HopAcc.ofTH s.t1 s.h1 (w * 6)
      let aRest := HopAcc.ofTH s.t1 s.h1 (w * 47)
      (a1.add a4).add (a10.add aRest) := by rfl

theorem HopAcc.ofTH_rank (s : CState) (x : Nat)
    (hx : x = s.t0 ∨ x = s.t1 ∨ x = s.t2 ∨ x = s.t3) (h w : Nat) :
    HopAcc.ofTH (rank4 s.t0 s.t1 s.t2 s.t3 x) h w = HopAcc.ofTH x h w := by
  have hz := rank4_eq_zero_iff s.t0 s.t1 s.t2 s.t3 x
  dsimp only [HopAcc.ofTH]
  by_cases h0 : x = 0
  · subst h0
    have hz0 : rank4 s.t0 s.t1 s.t2 s.t3 0 = 0 := hz.mpr rfl
    simp [hz0]
  · have h0' : rank4 s.t0 s.t1 s.t2 s.t3 x ≠ 0 := mt hz.mp h0
    simp [h0, h0']

private theorem blt_congr {a b c d : Nat} (h : a < b ↔ c < d) :
    Nat.blt a b = Nat.blt c d := by
  cases h1 : Nat.blt a b <;> cases h2 : Nat.blt c d
  · rfl
  · exact absurd (h.mpr (Nat.blt_eq.mp h2))
      (fun hm ↦ Bool.false_ne_true (h1.symm.trans (Nat.blt_eq.mpr hm)))
  · exact absurd (h.mp (Nat.blt_eq.mp h1))
      (fun hm ↦ Bool.false_ne_true (h2.symm.trans (Nat.blt_eq.mpr hm)))
  · rfl

theorem HopAcc.step1_canon (s : CState) (w : Nat) :
    HopAcc.step1 (canonState s) w = HopAcc.step1 s w := by
  dsimp only [HopAcc.step1, canonState]
  have hb10 : Nat.blt (rank4 s.t0 s.t1 s.t2 s.t3 s.t1) (rank4 s.t0 s.t1 s.t2 s.t3 s.t0) =
      Nat.blt s.t1 s.t0 :=
    blt_congr (rank4_lt_iff s.t0 s.t1 s.t2 s.t3 s.t1 s.t0 (Or.inr (Or.inl rfl)) (Or.inl rfl))
  have hb12 : Nat.blt (rank4 s.t0 s.t1 s.t2 s.t3 s.t1) (rank4 s.t0 s.t1 s.t2 s.t3 s.t2) =
      Nat.blt s.t1 s.t2 :=
    blt_congr (rank4_lt_iff s.t0 s.t1 s.t2 s.t3 s.t1 s.t2
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))))
  have hr0 := HopAcc.ofTH_rank s s.t0 (Or.inl rfl) (s.h0 + 1) (w * 4)
  have hr1a := HopAcc.ofTH_rank s s.t1 (Or.inr (Or.inl rfl)) s.h1 (w * 4)
  have hr1b := HopAcc.ofTH_rank s s.t1 (Or.inr (Or.inl rfl)) s.h1 (w * 6)
  have hr1c := HopAcc.ofTH_rank s s.t1 (Or.inr (Or.inl rfl)) s.h1 (w * 47)
  have hr2 := HopAcc.ofTH_rank s s.t2 (Or.inr (Or.inr (Or.inl rfl))) (s.h2 + 1) (w * 6)
  rw [hb10, hb12, hr0, hr1a, hr1b, hr1c, hr2]

theorem cstep_4_true {s : CState} (h : Nat.blt s.t1 s.t0 = true) :
    canonState { s with t1 := s.t0, h1 := s.h0 + 1 } = cstep s 4 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_5_true {s : CState} (h : Nat.blt s.t2 s.t0 = true) :
    canonState { s with t2 := s.t0, h2 := s.h0 + 1 } = cstep s 5 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_6_true {s : CState} (h : Nat.blt s.t3 s.t0 = true) :
    canonState { s with t3 := s.t0, h3 := s.h0 + 1 } = cstep s 6 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_7_true {s : CState} (h : Nat.blt s.t0 s.t1 = true) :
    canonState { s with t0 := s.t1, h0 := s.h1 + 1 } = cstep s 7 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_8_true {s : CState} (h : Nat.blt s.t2 s.t1 = true) :
    canonState { s with t2 := s.t1, h2 := s.h1 + 1 } = cstep s 8 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_9_true {s : CState} (h : Nat.blt s.t0 s.t2 = true) :
    canonState { s with t0 := s.t2, h0 := s.h2 + 1 } = cstep s 9 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_10_true {s : CState} (h : Nat.blt s.t1 s.t2 = true) :
    canonState { s with t1 := s.t2, h1 := s.h2 + 1 } = cstep s 10 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

theorem cstep_11_true {s : CState} (h : Nat.blt s.t0 s.t3 = true) :
    canonState { s with t0 := s.t3, h0 := s.h3 + 1 } = cstep s 11 := by
  simp [cstep, cstepRaw, Nat.blt_eq.mp h]

/-- Accumulates 1-step `HopAcc` contribution of an internal edge or self-loop weight. -/
def step2Internal (cond : Bool) (next : CState) (wt w : Nat) :
    Nat × HopAcc → Nat × HopAcc
  | (cnt, acc) =>
    if cond then (cnt, acc.add (HopAcc.step1 next (w * wt))) else (cnt + wt, acc)

theorem step2Internal_def (cond : Bool) (next : CState) (wt w cnt : Nat) (acc : HopAcc) :
    step2Internal cond next wt w (cnt, acc) =
      if cond then (cnt, acc.add (HopAcc.step1 next (w * wt))) else (cnt + wt, acc) := by rfl

theorem step2Internal_snd_other {cond : Bool} {next : CState} {wt w : Nat}
    {st : Nat × HopAcc} (h : (step2Internal cond next wt w st).2.other = 0) :
    st.2.other = 0 := by
  rcases st with ⟨cnt, acc⟩
  dsimp only [step2Internal] at h
  cases cond
  · simpa using h
  · simp only [↓reduceIte, HopAcc.add_other, Nat.add_eq_zero_iff] at h
    exact h.1

/-- Flushes remaining self-loop count `cnt` into a 2-step `HopAcc` accumulator. -/
def finishStayHop (s : CState) (w : Nat) : Nat × HopAcc → HopAcc
  | (cnt, acc) => if cnt == 0 then acc else acc.add (HopAcc.step1 s (w * cnt))

theorem finishStayHop_def (s : CState) (w cnt : Nat) (acc : HopAcc) :
    finishStayHop s w (cnt, acc) =
      if cnt == 0 then acc else acc.add (HopAcc.step1 s (w * cnt)) := by rfl

theorem finishStayHop_snd_other {s : CState} {w : Nat} {st : Nat × HopAcc}
    (h : (finishStayHop s w st).other = 0) : st.2.other = 0 := by
  rcases st with ⟨cnt, acc⟩
  dsimp only [finishStayHop] at h
  by_cases h0 : cnt == 0
  · simp [h0] at h; exact h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, HopAcc.add_other, Nat.add_eq_zero_iff] at h
    exact h.1

/-- Accumulates 2-step forward hop-count weights out of `(s, w)`. -/
def HopAcc.step2 (s : CState) (w : Nat) : HopAcc :=
  let acc := HopAcc.step1 (cstepRaw s 0) (w * 3)
  let acc := acc.add (HopAcc.step1 (cstepRaw s 1) (w * 3))
  let acc := acc.add (HopAcc.step1 (cstepRaw s 2) (w * 3))
  let acc := acc.add (HopAcc.step1 (cstepRaw s 3) (w * 3))
  let st : Nat × HopAcc := (0, acc)
    |> step2Internal (Nat.blt s.t1 s.t0) { s with t1 := s.t0, h1 := s.h0 + 1 } 4 w
    |> step2Internal (Nat.blt s.t2 s.t0) { s with t2 := s.t0, h2 := s.h0 + 1 } 4 w
    |> step2Internal (Nat.blt s.t3 s.t0) { s with t3 := s.t0, h3 := s.h0 + 1 } 4 w
    |> step2Internal (Nat.blt s.t0 s.t1) { s with t0 := s.t1, h0 := s.h1 + 1 } 6 w
    |> step2Internal (Nat.blt s.t2 s.t1) { s with t2 := s.t1, h2 := s.h1 + 1 } 6 w
    |> step2Internal (Nat.blt s.t0 s.t2) { s with t0 := s.t2, h0 := s.h2 + 1 } 6 w
    |> step2Internal (Nat.blt s.t1 s.t2) { s with t1 := s.t2, h1 := s.h2 + 1 } 6 w
    |> step2Internal (Nat.blt s.t0 s.t3) { s with t0 := s.t3, h0 := s.h3 + 1 } 12 w
  finishStayHop s w st

theorem HopAcc.step2_def (s : CState) (w : Nat) :
    HopAcc.step2 s w =
      let acc := HopAcc.step1 (cstepRaw s 0) (w * 3)
      let acc := acc.add (HopAcc.step1 (cstepRaw s 1) (w * 3))
      let acc := acc.add (HopAcc.step1 (cstepRaw s 2) (w * 3))
      let acc := acc.add (HopAcc.step1 (cstepRaw s 3) (w * 3))
      let st : Nat × HopAcc := (0, acc)
        |> step2Internal (Nat.blt s.t1 s.t0) { s with t1 := s.t0, h1 := s.h0 + 1 } 4 w
        |> step2Internal (Nat.blt s.t2 s.t0) { s with t2 := s.t0, h2 := s.h0 + 1 } 4 w
        |> step2Internal (Nat.blt s.t3 s.t0) { s with t3 := s.t0, h3 := s.h0 + 1 } 4 w
        |> step2Internal (Nat.blt s.t0 s.t1) { s with t0 := s.t1, h0 := s.h1 + 1 } 6 w
        |> step2Internal (Nat.blt s.t2 s.t1) { s with t2 := s.t1, h2 := s.h1 + 1 } 6 w
        |> step2Internal (Nat.blt s.t0 s.t2) { s with t0 := s.t2, h0 := s.h2 + 1 } 6 w
        |> step2Internal (Nat.blt s.t1 s.t2) { s with t1 := s.t2, h1 := s.h2 + 1 } 6 w
        |> step2Internal (Nat.blt s.t0 s.t3) { s with t0 := s.t3, h0 := s.h3 + 1 } 12 w
      finishStayHop s w st := by rfl

/-- Pairwise balanced sum pass over a list of `HopAcc` accumulators. -/
def sumHopPairs : List HopAcc → List HopAcc
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a.add b :: sumHopPairs rest

theorem sumHopPairs_nil : sumHopPairs [] = [] := by rfl

theorem sumHopPairs_singleton (a : HopAcc) : sumHopPairs [a] = [a] := by rfl

theorem sumHopPairs_cons (a b : HopAcc) (rest : List HopAcc) :
    sumHopPairs (a :: b :: rest) = a.add b :: sumHopPairs rest := by rfl

theorem sumHopPairs_other :
    ∀ xs : List HopAcc, ((sumHopPairs xs).map HopAcc.other).sum = (xs.map HopAcc.other).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    simp only [sumHopPairs, List.map_cons, List.sum_cons, HopAcc.add_other, sumHopPairs_other rest]
    omega

/-- Depth-bounded balanced binary sum of a list of `HopAcc` accumulators. -/
def sumHopAll : Nat → List HopAcc → HopAcc
  | 0, xs => xs.foldl HopAcc.add HopAcc.zero
  | _ + 1, [] => HopAcc.zero
  | _ + 1, [a] => a
  | k + 1, a :: b :: rest => sumHopAll k (sumHopPairs (a :: b :: rest))

theorem sumHopAll_zero (xs : List HopAcc) : sumHopAll 0 xs = xs.foldl HopAcc.add HopAcc.zero := by
  rfl

theorem sumHopAll_nil (k : Nat) : sumHopAll (k + 1) [] = HopAcc.zero := by rfl

theorem sumHopAll_singleton (k : Nat) (a : HopAcc) : sumHopAll (k + 1) [a] = a := by rfl

theorem sumHopAll_cons (k : Nat) (a b : HopAcc) (rest : List HopAcc) :
    sumHopAll (k + 1) (a :: b :: rest) = sumHopAll k (sumHopPairs (a :: b :: rest)) := by rfl

theorem foldl_add_other (xs : List HopAcc) (acc : HopAcc) :
    (xs.foldl HopAcc.add acc).other = acc.other + (xs.map HopAcc.other).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih, HopAcc.add_other]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sumHopAll_other :
    ∀ (k : Nat) (xs : List HopAcc), (sumHopAll k xs).other = (xs.map HopAcc.other).sum
  | 0, xs => by simp [sumHopAll, foldl_add_other, HopAcc.zero]
  | _ + 1, [] => rfl
  | _ + 1, [a] => by simp [sumHopAll]
  | k + 1, a :: b :: rest => by rw [sumHopAll, sumHopAll_other k, sumHopPairs_other]

/-- Collects total 2-step hop-count weights across a weighted state list. -/
def collectStep2 (xs : List (CState × Nat)) : HopAcc :=
  sumHopAll 12 (xs.map fun p ↦ HopAcc.step2 p.1 p.2)

theorem collectStep2_def (xs : List (CState × Nat)) :
    collectStep2 xs = sumHopAll 12 (xs.map fun p ↦ HopAcc.step2 p.1 p.2) := by rfl

/-- Exact 6-step forward hop-count distribution at vertex `1` on `triLeafGraph` over `60^6`. -/
def fwdTriLeafHops6 : HopAcc :=
  collectStep2 (runDist 4)

theorem fwdTriLeafHops6_def : fwdTriLeafHops6 = collectStep2 (runDist 4) := by rfl

/-- Certified kernel evaluation of the exact 6-step forward hop-count weights. -/
theorem fwdTriLeafHops6_val :
    fwdTriLeafHops6 = ⟨12014587611, 4106699850, 760898880, 29959200, 0⟩ := by
  rfl

end Papers.arxiv_2501_13086
