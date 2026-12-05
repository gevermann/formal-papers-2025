module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.PieceEngine

import Mathlib.Tactic.FinCases

/-!
# Disjoint-Block Overrides, Permutation Lifting, and Local Clause Checkers

Provides disjoint-block function overrides (`SlotBlock`, `overrideBlocks`), disjoint local
permutation lifting (`PermBlock`, `liftLocalPerm`, `composePermBlocks`), and computable local
2-arm and 3-arm clause checkers (`checkClause2`, `checkClause3`, `checkClause2_sound`,
`checkClause3_sound`) used to assemble `planarGridCycleSystem`.
-/

public section

namespace Papers.arxiv_2503_02715

section DisjointBlocks

/-- Recursive slot lookup inside `Fin n` avoiding library `List.find?` lemmas. -/
@[expose]
def findSlotAux {α : Type*} [DecidableEq α] {n : ℕ} (slots : Fin n → α) (x : α) :
    ∀ k : ℕ, k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    if slots ⟨k, by omega⟩ = x then some ⟨k, by omega⟩ else findSlotAux slots x k (by omega)

private lemma findSlotAux_eq_some {α : Type*} [DecidableEq α] {n : ℕ} (slots : Fin n → α) (x : α) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), findSlotAux slots x k hk = some i → slots i = x := by
  intro k
  induction k with
  | zero => intro _ _ h; cases h
  | succ k ih =>
    intro hk i h
    dsimp only [findSlotAux] at h
    split_ifs at h with heq
    · cases h; exact heq
    · exact ih (by omega) i h

private lemma findSlotAux_eq_none {α : Type*} [DecidableEq α] {n : ℕ} (slots : Fin n → α) (x : α) :
    ∀ (k : ℕ) (hk : k ≤ n), findSlotAux slots x k hk = none →
      ∀ j : Fin n, j.1 < k → slots j ≠ x := by
  intro k
  induction k with
  | zero => intro _ _ j hj; omega
  | succ k ih =>
    intro hk h j hj
    dsimp only [findSlotAux] at h
    split_ifs at h with heq
    by_cases hjk : j.1 = k
    · have hjeq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hjeq]; exact heq
    · exact ih (by omega) h j (by omega)

/-- Lookup in `findSlotAux` on an injective slot tuple returns `some i` at `slots i`. -/
theorem findSlotAux_mem {α : Type*} [DecidableEq α] {n : ℕ} {slots : Fin n → α}
    (hinj : Function.Injective slots) (i : Fin n) :
    findSlotAux slots (slots i) n le_rfl = some i := by
  cases hf : findSlotAux slots (slots i) n le_rfl with
  | none => exact absurd rfl (findSlotAux_eq_none slots (slots i) n le_rfl hf i i.2)
  | some j =>
    have hj := findSlotAux_eq_some slots (slots i) n le_rfl j hf
    exact congrArg some (hinj hj)

/-- Lookup in `findSlotAux` returns `none` outside the range of `slots`. -/
theorem findSlotAux_not_mem {α : Type*} [DecidableEq α] {n : ℕ} {slots : Fin n → α} {x : α}
    (hnot : ∀ i : Fin n, slots i ≠ x) :
    findSlotAux slots x n le_rfl = none := by
  cases hf : findSlotAux slots x n le_rfl with
  | none => rfl
  | some j => exact absurd (findSlotAux_eq_some slots x n le_rfl j hf) (hnot j)

/-- A finite injective block of slots `Fin size → α` paired with override values `Fin size → β`. -/
structure SlotBlock (α β : Type*) where
  /-- Number of slots in the block. -/
  size : ℕ
  /-- Slot index map. -/
  slots : Fin size → α
  /-- Injectivity of the slot map. -/
  slots_inj : Function.Injective slots
  /-- Replacement values assigned to the block's slots. -/
  vals : Fin size → β

/-- Override a function `base : α → β` on a single `SlotBlock`. -/
@[expose]
def overrideBlock {α β : Type*} [DecidableEq α] (b : SlotBlock α β) (base : α → β) (x : α) : β :=
  match findSlotAux b.slots x b.size le_rfl with
  | some i => b.vals i
  | none => base x

/-- Override a function `base : α → β` sequentially across a list of `SlotBlock`s. -/
@[expose]
def overrideBlocks {α β : Type*} [DecidableEq α] (base : α → β) : List (SlotBlock α β) → α → β
  | [] => base
  | b :: bs => overrideBlock b (overrideBlocks base bs)

/-- Evaluation of `overrideBlocks` at a slot owned by a member block when blocks are pairwise
disjoint. -/
theorem overrideBlocks_apply_mem {α β : Type*} [DecidableEq α] (base : α → β) :
    ∀ {bs : List (SlotBlock α β)},
      bs.Pairwise (fun b₁ b₂ ↦ ∀ i j, b₁.slots i ≠ b₂.slots j) →
      ∀ b ∈ bs, ∀ i : Fin b.size, overrideBlocks base bs (b.slots i) = b.vals i := by
  intro bs hpw
  induction bs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hhd, htl⟩ := hpw
    intro b hb i
    rcases List.mem_cons.mp hb with rfl | hmem
    · simp only [overrideBlocks, overrideBlock, findSlotAux_mem b.slots_inj i]
    · simp only [overrideBlocks, overrideBlock]
      have hnot : ∀ j : Fin hd.size, hd.slots j ≠ b.slots i := fun j ↦ hhd b hmem j i
      rw [findSlotAux_not_mem hnot]
      exact ih htl b hmem i

/-- Evaluation of `overrideBlocks` outside all blocks agrees with `base`. -/
theorem overrideBlocks_apply_not_mem {α β : Type*} [DecidableEq α] (base : α → β) :
    ∀ {bs : List (SlotBlock α β)} {x : α},
      (∀ b ∈ bs, ∀ i : Fin b.size, b.slots i ≠ x) → overrideBlocks base bs x = base x := by
  intro bs
  induction bs with
  | nil => intro x _; rfl
  | cons hd tl ih =>
    intro x hnot
    simp only [overrideBlocks, overrideBlock]
    rw [findSlotAux_not_mem (fun j ↦ hnot hd List.mem_cons_self j)]
    exact ih (fun b hb j ↦ hnot b (List.mem_cons_of_mem hd hb) j)

/-- Lift a local permutation `π : Equiv.Perm (Fin n)` along an injective map `slots : Fin n → α`
to a global permutation of `α` fixing everything outside the range of `slots`. -/
@[expose]
def liftLocalPerm {α : Type*} [DecidableEq α] {n : ℕ} (slots : Fin n → α)
    (hinj : Function.Injective slots) (π : Equiv.Perm (Fin n)) : Equiv.Perm α where
  toFun x :=
    match findSlotAux slots x n le_rfl with
    | some i => slots (π i)
    | none => x
  invFun x :=
    match findSlotAux slots x n le_rfl with
    | some i => slots (π.symm i)
    | none => x
  left_inv x := by
    dsimp only
    cases hf : findSlotAux slots x n le_rfl with
    | none => simp [hf]
    | some i =>
      simp only [findSlotAux_mem hinj, Equiv.symm_apply_apply]
      exact findSlotAux_eq_some slots x n le_rfl i hf
  right_inv x := by
    dsimp only
    cases hf : findSlotAux slots x n le_rfl with
    | none => simp [hf]
    | some i =>
      simp only [findSlotAux_mem hinj, Equiv.apply_symm_apply]
      exact findSlotAux_eq_some slots x n le_rfl i hf

/-- Action of `liftLocalPerm` on a slot in the block. -/
theorem liftLocalPerm_apply_mem {α : Type*} [DecidableEq α] {n : ℕ} {slots : Fin n → α}
    (hinj : Function.Injective slots) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLocalPerm slots hinj π (slots i) = slots (π i) := by
  simp only [liftLocalPerm, Equiv.coe_fn_mk, findSlotAux_mem hinj i]

/-- Action of `liftLocalPerm` outside the block is the identity. -/
theorem liftLocalPerm_apply_not_mem {α : Type*} [DecidableEq α] {n : ℕ} {slots : Fin n → α}
    (hinj : Function.Injective slots) (π : Equiv.Perm (Fin n)) {x : α}
    (hnot : ∀ i : Fin n, slots i ≠ x) :
    liftLocalPerm slots hinj π x = x := by
  simp only [liftLocalPerm, Equiv.coe_fn_mk, findSlotAux_not_mem hnot]

/-- A finite injective block of slots paired with a local permutation of `Fin size`. -/
structure PermBlock (α : Type*) where
  /-- Number of slots in the block. -/
  size : ℕ
  /-- Slot index map. -/
  slots : Fin size → α
  /-- Injectivity of the slot map. -/
  slots_inj : Function.Injective slots
  /-- Local permutation on the block. -/
  perm : Equiv.Perm (Fin size)

/-- Compose a list of `PermBlock`s into a single global permutation of `α`. -/
@[expose]
def composePermBlocks {α : Type*} [DecidableEq α] : List (PermBlock α) → Equiv.Perm α
  | [] => Equiv.refl _
  | b :: bs => (composePermBlocks bs).trans (liftLocalPerm b.slots b.slots_inj b.perm)

/-- Action of `composePermBlocks` outside all blocks is the identity. -/
theorem composePermBlocks_apply_not_mem {α : Type*} [DecidableEq α] :
    ∀ {bs : List (PermBlock α)} {x : α},
      (∀ b ∈ bs, ∀ i : Fin b.size, b.slots i ≠ x) → composePermBlocks bs x = x := by
  intro bs
  induction bs with
  | nil => intro x _; rfl
  | cons hd tl ih =>
    intro x hnot
    simp only [composePermBlocks, Equiv.trans_apply]
    rw [ih (fun b hb j ↦ hnot b (List.mem_cons_of_mem hd hb) j)]
    exact liftLocalPerm_apply_not_mem hd.slots_inj hd.perm (fun j ↦ hnot hd List.mem_cons_self j)

/-- Action of `composePermBlocks` on a slot in a member block when blocks are pairwise disjoint. -/
theorem composePermBlocks_apply_mem {α : Type*} [DecidableEq α] :
    ∀ {bs : List (PermBlock α)},
      bs.Pairwise (fun b₁ b₂ ↦ ∀ i j, b₁.slots i ≠ b₂.slots j) →
      ∀ b ∈ bs, ∀ i : Fin b.size, composePermBlocks bs (b.slots i) = b.slots (b.perm i) := by
  intro bs hpw
  induction bs with
  | nil => intro _ h; cases h
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hhd, htl⟩ := hpw
    intro b hb i
    simp only [composePermBlocks, Equiv.trans_apply]
    rcases List.mem_cons.mp hb with rfl | hmem
    · rw [composePermBlocks_apply_not_mem (fun b' hb' j ↦ (hhd b' hb' i j).symm)]
      exact liftLocalPerm_apply_mem b.slots_inj b.perm i
    · rw [ih htl b hmem i]
      exact liftLocalPerm_apply_not_mem hd.slots_inj hd.perm (fun j ↦ hhd b hmem j (b.perm i))

end DisjointBlocks

section LocalClause

/-- Computable check that `p : List ℕ` represents a bijection of `Fin n`. -/
@[expose]
def isValidPermList (n : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = n) &&
  (List.range n).all (fun x ↦ decide (p.getD x 0 < n)) &&
  (List.range n).all (fun y ↦ (List.range n).any fun x ↦ decide (p.getD x 0 = y)) &&
  (List.range n).all (fun x₁ ↦ (List.range n).all fun x₂ ↦
    if p.getD x₁ 0 = p.getD x₂ 0 then decide (x₁ = x₂) else true)

/-- Construct an `Equiv.Perm (Fin n)` from any list `p` satisfying `isValidPermList n p = true`. -/
@[expose]
def permOfList {n : ℕ} {p : List ℕ} (hp : isValidPermList n p = true) :
    Equiv.Perm (Fin n) :=
  have hlt : ∀ x < n, p.getD x 0 < n := by
    simp only [isValidPermList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hp
    exact hp.1.1.2
  have hsurj : ∀ y < n, ∃ x < n, p.getD x 0 = y := by
    simp only [isValidPermList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, List.mem_range] at hp
    exact hp.1.2
  have hinjAux : ∀ x₁ < n, ∀ x₂ < n, p.getD x₁ 0 = p.getD x₂ 0 → x₁ = x₂ := by
    simp only [isValidPermList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hp
    intro x₁ hx₁ x₂ hx₂ heq
    have hchk := hp.2 x₁ hx₁ x₂ hx₂
    simp only [heq, ↓reduceIte, decide_eq_true_eq] at hchk
    exact hchk
  let f : Fin n → Fin n := fun i ↦ ⟨p.getD i.1 0, hlt i.1 i.2⟩
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hinjAux i.1 i.2 j.1 j.2 (congrArg Fin.val hij))
  { toFun := f
    invFun := fun y ↦
      match findSlotAux f y n le_rfl with
      | some x => x
      | none => y
    left_inv := fun x ↦ by
      dsimp only
      rw [findSlotAux_mem hinj x]
    right_inv := fun y ↦ by
      dsimp only
      obtain ⟨x, hx, hxy⟩ := hsurj y.1 y.2
      have hfx : f ⟨x, hx⟩ = y := Fin.ext hxy
      rw [← hfx, findSlotAux_mem hinj ⟨x, hx⟩] }

/-- Value of `permOfList` on index `i`. -/
theorem permOfList_val {n : ℕ} {p : List ℕ} (hp : isValidPermList n p = true) (i : Fin n) :
    (permOfList hp i).1 = p.getD i.1 0 := rfl

/-- First marked blue index on a cycle of half-length `L` for literal index `litIdx`. -/
@[expose]
def armMark1 (litIdx : ℕ) : ℕ := litIdx / 2

/-- Second marked blue index on a cycle of half-length `L` for literal index `litIdx`. -/
@[expose]
def armMark2 (L litIdx : ℕ) : ℕ :=
  if litIdx % 2 = 0 then (litIdx / 2 + L - 1) % L else (litIdx / 2 + 1) % L

/-- The two marked blue indices of an arm are distinct whenever `2 ≤ L` and `litIdx < 2 * L`. -/
theorem armMark1_ne_armMark2 {L litIdx : ℕ} (hL : 2 ≤ L) (hlt : litIdx < 2 * L) :
    armMark1 litIdx ≠ armMark2 L litIdx := by
  dsimp only [armMark1, armMark2]
  have hr : litIdx / 2 < L := by omega
  split_ifs with hpar
  · by_cases h0 : litIdx / 2 = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : litIdx / 2 + L - 1 = (litIdx / 2 - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rcases lt_or_eq_of_le (show litIdx / 2 + 1 ≤ L by omega) with h1 | h2
    · rw [Nat.mod_eq_of_lt h1]; omega
    · rw [h2, Nat.mod_self]; omega

/-- Local 6-point window of a cycle arm (two marked blue points `b1, b2` and their `TRUE`/`FALSE`
green neighbors `g1T, g1F, g2T, g2F`) plus polarity `pos` (`true` iff `litIdx % 2 = 0`). -/
structure ArmWindow where
  /-- Polarity: `true` for a positive literal (`litIdx` even), `false` for negative (`litIdx` odd).
  -/
  pos : Bool
  /-- First marked blue point `b[m1]`. -/
  b1 : ℕ × ℕ
  /-- Green point paired with `b1` at `TRUE` (`g[m1]`). -/
  g1T : ℕ × ℕ
  /-- Green point paired with `b1` at `FALSE` (`g[(m1 + 1) % L]`). -/
  g1F : ℕ × ℕ
  /-- Second marked blue point `b[m2]`. -/
  b2 : ℕ × ℕ
  /-- Green point paired with `b2` at `TRUE` (`g[m2]`). -/
  g2T : ℕ × ℕ
  /-- Green point paired with `b2` at `FALSE` (`g[(m2 + 1) % L]`). -/
  g2F : ℕ × ℕ

/-- Extract the 6-point `ArmWindow` of a cycle `ps` at literal index `litIdx` in `O(ps.length)`
time. -/
@[expose]
def extractArmWindow (ps : List LoopPiece) (litIdx : ℕ) : ArmWindow :=
  let L := (ps.map LoopPiece.len).sum / 2
  let m1 := armMark1 litIdx
  let m2 := armMark2 L litIdx
  { pos := decide (litIdx % 2 = 0)
    b1 := getPtAt ps (2 * m1 + 1)
    g1T := getPtAt ps (2 * m1)
    g1F := getPtAt ps (2 * ((m1 + 1) % L))
    b2 := getPtAt ps (2 * m2 + 1)
    g2T := getPtAt ps (2 * m2)
    g2F := getPtAt ps (2 * ((m2 + 1) % L)) }

/-- Local `G-O` permutation on a 2-arm clause (`Fin 4`): swaps `(0, 1)` if arm 1 is negative, and
swaps `(2, 3)` if arm 2 is negative. -/
@[expose]
def goPerm2 (pos1 pos2 : Bool) : Equiv.Perm (Fin 4) :=
  (if pos1 then Equiv.refl _ else Equiv.swap 0 1).trans
    (if pos2 then Equiv.refl _ else Equiv.swap 2 3)

/-- Local `G-O` permutation on a 3-arm clause (`Fin 6`): swaps `(2*j, 2*j+1)` on each negative arm.
-/
@[expose]
def goPerm3 (pos1 pos2 pos3 : Bool) : Equiv.Perm (Fin 6) :=
  (if pos1 then Equiv.refl _ else Equiv.swap 0 1).trans
    ((if pos2 then Equiv.refl _ else Equiv.swap 2 3).trans
      (if pos3 then Equiv.refl _ else Equiv.swap 4 5))

/-- Computable checker for a 2-arm clause gadget: verifies `B-O`, `G-O`, and all 3 satisfying
3-way matchings given witness permutation table `perms : Bool → Bool → List ℕ`. -/
@[expose]
def checkClause2 (a1 a2 : ArmWindow) (oranges : Fin 4 → ℕ × ℕ)
    (perms : Bool → Bool → List ℕ) : Bool :=
  let boOk :=
    nClose a1.b1 (oranges 0) && nClose a1.b2 (oranges 1) &&
    nClose a2.b1 (oranges 2) && nClose a2.b2 (oranges 3)
  let goOk :=
    nClose a1.g1T (oranges (goPerm2 a1.pos a2.pos 0)) &&
    nClose a1.g2T (oranges (goPerm2 a1.pos a2.pos 1)) &&
    nClose a2.g1T (oranges (goPerm2 a1.pos a2.pos 2)) &&
    nClose a2.g2T (oranges (goPerm2 a1.pos a2.pos 3))
  let satOk :=
    [false, true].all fun v1 ↦
      [false, true].all fun v2 ↦
        if (if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2) then
          let p := perms v1 v2
          isValidPermList 4 p &&
          (List.finRange 4).all fun i ↦
            let o := oranges ⟨p.getD i.1 0 % 4, Nat.mod_lt _ (by decide)⟩
            let g := match i.1 with
              | 0 => if v1 then a1.g1T else a1.g1F
              | 1 => if v1 then a1.g2T else a1.g2F
              | 2 => if v2 then a2.g1T else a2.g1F
              | _ => if v2 then a2.g2T else a2.g2F
            let b := match i.1 with
              | 0 => a1.b1
              | 1 => a1.b2
              | 2 => a2.b1
              | _ => a2.b2
            nClose g o && nClose b o
        else true
  boOk && goOk && satOk

/-- Computable checker for a 3-arm clause gadget: verifies `B-O`, `G-O`, and all 7 satisfying
3-way matchings given witness permutation table `perms : Bool → Bool → Bool → List ℕ`. -/
@[expose]
def checkClause3 (a1 a2 a3 : ArmWindow) (oranges : Fin 6 → ℕ × ℕ)
    (perms : Bool → Bool → Bool → List ℕ) : Bool :=
  let boOk :=
    nClose a1.b1 (oranges 0) && nClose a1.b2 (oranges 1) &&
    nClose a2.b1 (oranges 2) && nClose a2.b2 (oranges 3) &&
    nClose a3.b1 (oranges 4) && nClose a3.b2 (oranges 5)
  let goOk :=
    nClose a1.g1T (oranges (goPerm3 a1.pos a2.pos a3.pos 0)) &&
    nClose a1.g2T (oranges (goPerm3 a1.pos a2.pos a3.pos 1)) &&
    nClose a2.g1T (oranges (goPerm3 a1.pos a2.pos a3.pos 2)) &&
    nClose a2.g2T (oranges (goPerm3 a1.pos a2.pos a3.pos 3)) &&
    nClose a3.g1T (oranges (goPerm3 a1.pos a2.pos a3.pos 4)) &&
    nClose a3.g2T (oranges (goPerm3 a1.pos a2.pos a3.pos 5))
  let satOk :=
    [false, true].all fun v1 ↦
      [false, true].all fun v2 ↦
        [false, true].all fun v3 ↦
          if (if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2) ||
              (if a3.pos then v3 else !v3) then
            let p := perms v1 v2 v3
            isValidPermList 6 p &&
            (List.finRange 6).all fun i ↦
              let o := oranges ⟨p.getD i.1 0 % 6, Nat.mod_lt _ (by decide)⟩
              let g := match i.1 with
                | 0 => if v1 then a1.g1T else a1.g1F
                | 1 => if v1 then a1.g2T else a1.g2F
                | 2 => if v2 then a2.g1T else a2.g1F
                | 3 => if v2 then a2.g2T else a2.g2F
                | 4 => if v3 then a3.g1T else a3.g1F
                | _ => if v3 then a3.g2T else a3.g2F
              let b := match i.1 with
                | 0 => a1.b1
                | 1 => a1.b2
                | 2 => a2.b1
                | 3 => a2.b2
                | 4 => a3.b1
                | _ => a3.b2
              nClose g o && nClose b o
          else true
  boOk && goOk && satOk

/-- Soundness of `checkClause2`: extracts `B-O`, `G-O`, and satisfying local permutation bounds. -/
theorem checkClause2_sound {a1 a2 : ArmWindow} {oranges : Fin 4 → ℕ × ℕ}
    {perms : Bool → Bool → List ℕ} (hchk : checkClause2 a1 a2 oranges perms = true) :
    (∀ i : Fin 4, nClose (match i.1 with | 0 => a1.b1 | 1 => a1.b2 | 2 => a2.b1 | _ => a2.b2)
      (oranges i) = true) ∧
    (∀ i : Fin 4, nClose (match i.1 with | 0 => a1.g1T | 1 => a1.g2T | 2 => a2.g1T | _ => a2.g2T)
      (oranges (goPerm2 a1.pos a2.pos i)) = true) ∧
    (∀ (v1 v2 : Bool), ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2)) = true →
      ∃ π : Equiv.Perm (Fin 4), ∀ i : Fin 4,
        nClose (match i.1 with
          | 0 => if v1 then a1.g1T else a1.g1F
          | 1 => if v1 then a1.g2T else a1.g2F
          | 2 => if v2 then a2.g1T else a2.g1F
          | _ => if v2 then a2.g2T else a2.g2F) (oranges (π i)) = true ∧
        nClose (match i.1 with | 0 => a1.b1 | 1 => a1.b2 | 2 => a2.b1 | _ => a2.b2)
          (oranges (π i)) = true) := by
  simp only [checkClause2, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, ⟨⟨⟨hg0, hg1⟩, hg2⟩, hg3⟩⟩, hsat⟩
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
    fun v1 v2 hev ↦ ?_⟩
  have h12 := hsat v1 (by cases v1 <;> decide) v2 (by cases v2 <;> decide)
  simp only [hev, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h12
  obtain ⟨hpValid, hall⟩ := h12
  refine ⟨permOfList hpValid, fun i ↦ ?_⟩
  have hi := hall i (List.mem_finRange i)
  have hlt : (perms v1 v2).getD i.1 0 < 4 := (permOfList hpValid i).2
  have hmod : (⟨(perms v1 v2).getD i.1 0 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
      permOfList hpValid i := Fin.ext (Nat.mod_eq_of_lt hlt)
  rw [hmod] at hi
  exact hi

/-- Soundness of `checkClause3`: extracts `B-O`, `G-O`, and satisfying local permutation bounds. -/
theorem checkClause3_sound {a1 a2 a3 : ArmWindow} {oranges : Fin 6 → ℕ × ℕ}
    {perms : Bool → Bool → Bool → List ℕ} (hchk : checkClause3 a1 a2 a3 oranges perms = true) :
    (∀ i : Fin 6, nClose (match i.1 with
      | 0 => a1.b1 | 1 => a1.b2 | 2 => a2.b1 | 3 => a2.b2 | 4 => a3.b1 | _ => a3.b2)
      (oranges i) = true) ∧
    (∀ i : Fin 6, nClose (match i.1 with
      | 0 => a1.g1T | 1 => a1.g2T | 2 => a2.g1T | 3 => a2.g2T | 4 => a3.g1T | _ => a3.g2T)
      (oranges (goPerm3 a1.pos a2.pos a3.pos i)) = true) ∧
    (∀ (v1 v2 v3 : Bool),
      ((if a1.pos then v1 else !v1) || (if a2.pos then v2 else !v2) ||
        (if a3.pos then v3 else !v3)) = true →
      ∃ π : Equiv.Perm (Fin 6), ∀ i : Fin 6,
        nClose (match i.1 with
          | 0 => if v1 then a1.g1T else a1.g1F
          | 1 => if v1 then a1.g2T else a1.g2F
          | 2 => if v2 then a2.g1T else a2.g1F
          | 3 => if v2 then a2.g2T else a2.g2F
          | 4 => if v3 then a3.g1T else a3.g1F
          | _ => if v3 then a3.g2T else a3.g2F) (oranges (π i)) = true ∧
        nClose (match i.1 with
          | 0 => a1.b1 | 1 => a1.b2 | 2 => a2.b1 | 3 => a2.b2 | 4 => a3.b1 | _ => a3.b2)
          (oranges (π i)) = true) := by
  simp only [checkClause3, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩,
    ⟨⟨⟨⟨⟨hg0, hg1⟩, hg2⟩, hg3⟩, hg4⟩, hg5⟩⟩, hsat⟩
  refine ⟨fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i <;> assumption,
    fun v1 v2 v3 hev ↦ ?_⟩
  have h123 := hsat v1 (by cases v1 <;> decide) v2 (by cases v2 <;> decide)
    v3 (by cases v3 <;> decide)
  simp only [hev, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at h123
  obtain ⟨hpValid, hall⟩ := h123
  refine ⟨permOfList hpValid, fun i ↦ ?_⟩
  have hi := hall i (List.mem_finRange i)
  have hlt : (perms v1 v2 v3).getD i.1 0 < 6 := (permOfList hpValid i).2
  have hmod : (⟨(perms v1 v2 v3).getD i.1 0 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
      permOfList hpValid i := Fin.ext (Nat.mod_eq_of_lt hlt)
  rw [hmod] at hi
  exact hi

end LocalClause


section PieceBlocksAPI

/-- Explicit formula for `armMark1`. -/
theorem armMark1_eq (litIdx : ℕ) : armMark1 litIdx = litIdx / 2 := rfl

/-- Explicit formula for `armMark2`. -/
theorem armMark2_eq (L litIdx : ℕ) :
    armMark2 L litIdx =
      if litIdx % 2 = 0 then (litIdx / 2 + L - 1) % L else (litIdx / 2 + 1) % L := rfl

/-- Polarity projection of `extractArmWindow`. -/
theorem extractArmWindow_pos (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).pos = decide (litIdx % 2 = 0) := rfl

/-- First blue point of `extractArmWindow`. -/
theorem extractArmWindow_b1 (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).b1 = getPtAt ps (2 * armMark1 litIdx + 1) := rfl

/-- Second blue point of `extractArmWindow`. -/
theorem extractArmWindow_b2 (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).b2 =
      getPtAt ps (2 * armMark2 ((ps.map LoopPiece.len).sum / 2) litIdx + 1) := rfl

/-- First TRUE green point of `extractArmWindow`. -/
theorem extractArmWindow_g1T (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).g1T = getPtAt ps (2 * armMark1 litIdx) := rfl

/-- Second TRUE green point of `extractArmWindow`. -/
theorem extractArmWindow_g2T (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).g2T =
      getPtAt ps (2 * armMark2 ((ps.map LoopPiece.len).sum / 2) litIdx) := rfl

/-- First FALSE green point of `extractArmWindow`. -/
theorem extractArmWindow_g1F (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).g1F =
      getPtAt ps (2 * ((armMark1 litIdx + 1) % ((ps.map LoopPiece.len).sum / 2))) := rfl

/-- Second FALSE green point of `extractArmWindow`. -/
theorem extractArmWindow_g2F (ps : List LoopPiece) (litIdx : ℕ) :
    (extractArmWindow ps litIdx).g2F =
      getPtAt ps (2 * ((armMark2 ((ps.map LoopPiece.len).sum / 2) litIdx + 1) %
        ((ps.map LoopPiece.len).sum / 2))) := rfl

end PieceBlocksAPI

end Papers.arxiv_2503_02715
