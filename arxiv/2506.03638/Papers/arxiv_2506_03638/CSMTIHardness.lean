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

public import Papers.arxiv_2506_03638.CSMTI
public import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Unconditional NP-Hardness of `(3,3)-COM-SMTI`

This module proves unconditionally under standard Lean axioms that `(3,3)-COM-SMTI`
(`CSMTILanguage`) is NP-hard under `encRawCSMTI`, by polynomial-time many-one reduction from
`PositiveOneInExactThreeSATThree` (proved NP-hard in `CslibFrontier`).

## Main definitions

* `Papers.arxiv_2506_03638.satToCSMTICore`: core `18 * φ.length`-man, `18 * φ.length`-woman
  `(3,3)-COM-SMTI` gadget reduction from a positive exact-3 1-in-3 SAT formula `φ`.
* `Papers.arxiv_2506_03638.satToCSMTI`: total polynomial-time reduction guarding syntax with
  `PositiveOneInExactThreeSATThree.syntaxCheck`.

## Main results

* `Papers.arxiv_2506_03638.satToCSMTI_mem_iff`: exact membership equivalence between
  `PositiveOneInExactThreeSATThree` and `CSMTILanguage`.
* `Papers.arxiv_2506_03638.computableInPolyTime_satToCSMTI`: polynomial-time computability of
  `satToCSMTI`.
* `Papers.arxiv_2506_03638.csmti_npHard`: unconditional NP-hardness of `CSMTILanguage`
  (McDermid and Manlove 2010, cited at `main.tex:314`).
-/

public section

namespace Papers.arxiv_2506_03638

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Variable-Occurrence Cyclic Permutation Helpers -/

private theorem list_eq_three {α : Type*} (l : List α) (h : l.length = 3) :
    l = [l[0]'(by omega), l[1]'(by omega), l[2]'(by omega)] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at h ⊢

/-- Variable ID at occurrence index `o` (clause `o / 3`, literal position `o % 3`) of `φ`. -/
private def occVar (φ : CNF ℕ) (o : ℕ) : ℕ :=
  ((φ.getD (o / 3) []).getD (o % 3) (0, true)).1

/-- Sorted duplicate-free list of all occurrence indices `< 3 * φ.length` sharing variable
`occVar φ o`. -/
private def sameVarOccs (φ : CNF ℕ) (o : ℕ) : List ℕ :=
  (List.range (3 * φ.length)).filter fun o' => occVar φ o' == occVar φ o

/-- Next occurrence index of variable `occVar φ o` in cyclic order around `sameVarOccs φ o`. -/
private def nextOcc (φ : CNF ℕ) (o : ℕ) : ℕ :=
  let L := sameVarOccs φ o
  let i := L.idxOf o
  L.getD (if i + 1 < L.length then i + 1 else 0) 0

/-- Previous occurrence index of variable `occVar φ o` in cyclic order around `sameVarOccs φ o`. -/
private def prevOcc (φ : CNF ℕ) (o : ℕ) : ℕ :=
  let L := sameVarOccs φ o
  let i := L.idxOf o
  L.getD (if 0 < i then i - 1 else L.length - 1) 0

private theorem mem_sameVarOccs_iff (φ : CNF ℕ) (o o' : ℕ) :
    o' ∈ sameVarOccs φ o ↔ o' < 3 * φ.length ∧ occVar φ o' = occVar φ o := by
  simp [sameVarOccs, List.mem_filter, List.mem_range]

private theorem sameVarOccs_nodup (φ : CNF ℕ) (o : ℕ) : (sameVarOccs φ o).Nodup :=
  (List.nodup_range).filter _

private theorem self_mem_sameVarOccs (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    o ∈ sameVarOccs φ o :=
  (mem_sameVarOccs_iff φ o o).2 ⟨ho, rfl⟩

private theorem sameVarOccs_eq_of_occVar_eq (φ : CNF ℕ) {o₁ o₂ : ℕ}
    (h : occVar φ o₁ = occVar φ o₂) : sameVarOccs φ o₁ = sameVarOccs φ o₂ := by
  simp [sameVarOccs, h]

private theorem nextOcc_mem (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    nextOcc φ o ∈ sameVarOccs φ o := by
  unfold nextOcc
  set L := sameVarOccs φ o
  have hmem : o ∈ L := self_mem_sameVarOccs φ ho
  have hpos : 0 < L.length := List.length_pos_of_mem hmem
  have hlt : (if L.idxOf o + 1 < L.length then L.idxOf o + 1 else 0) < L.length := by
    split_ifs <;> omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

private theorem prevOcc_mem (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    prevOcc φ o ∈ sameVarOccs φ o := by
  dsimp only [prevOcc]
  set L := sameVarOccs φ o
  have hmem : o ∈ L := self_mem_sameVarOccs φ ho
  have hi : L.idxOf o < L.length := List.idxOf_lt_length_of_mem hmem
  have hpos : 0 < L.length := List.length_pos_of_mem hmem
  have hlt : (if 0 < L.idxOf o then L.idxOf o - 1 else L.length - 1) < L.length := by
    split_ifs <;> omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_mem hlt

private theorem nextOcc_lt (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    nextOcc φ o < 3 * φ.length :=
  ((mem_sameVarOccs_iff φ o _).1 (nextOcc_mem φ ho)).1

private theorem prevOcc_lt (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    prevOcc φ o < 3 * φ.length :=
  ((mem_sameVarOccs_iff φ o _).1 (prevOcc_mem φ ho)).1

private theorem occVar_nextOcc (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    occVar φ (nextOcc φ o) = occVar φ o :=
  ((mem_sameVarOccs_iff φ o _).1 (nextOcc_mem φ ho)).2

private theorem occVar_prevOcc (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    occVar φ (prevOcc φ o) = occVar φ o :=
  ((mem_sameVarOccs_iff φ o _).1 (prevOcc_mem φ ho)).2

private theorem prevOcc_nextOcc (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    prevOcc φ (nextOcc φ o) = o := by
  set L := sameVarOccs φ o
  have hnd : L.Nodup := sameVarOccs_nodup φ o
  have hmem : o ∈ L := self_mem_sameVarOccs φ ho
  have hi : L.idxOf o < L.length := List.idxOf_lt_length_of_mem hmem
  have hsame : sameVarOccs φ (nextOcc φ o) = L :=
    sameVarOccs_eq_of_occVar_eq φ (occVar_nextOcc φ ho)
  set j := if L.idxOf o + 1 < L.length then L.idxOf o + 1 else 0
  have hj : j < L.length := by dsimp [j]; split_ifs <;> omega
  have hnext : nextOcc φ o = L[j]'hj := by
    unfold nextOcc
    change L.getD j 0 = L[j]'hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  have hidx_j : L.idxOf (nextOcc φ o) = j := by
    rw [hnext, hnd.idxOf_getElem]
  have hprev_idx : (if 0 < j then j - 1 else L.length - 1) = L.idxOf o := by
    dsimp [j]
    split_ifs <;> omega
  dsimp only [prevOcc]
  rw [hsame, hidx_j, hprev_idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_idxOf hi

private theorem nextOcc_prevOcc (φ : CNF ℕ) {o : ℕ} (ho : o < 3 * φ.length) :
    nextOcc φ (prevOcc φ o) = o := by
  set L := sameVarOccs φ o
  have hnd : L.Nodup := sameVarOccs_nodup φ o
  have hmem : o ∈ L := self_mem_sameVarOccs φ ho
  have hi : L.idxOf o < L.length := List.idxOf_lt_length_of_mem hmem
  have hsame : sameVarOccs φ (prevOcc φ o) = L :=
    sameVarOccs_eq_of_occVar_eq φ (occVar_prevOcc φ ho)
  set j := if 0 < L.idxOf o then L.idxOf o - 1 else L.length - 1
  have hj : j < L.length := by dsimp [j]; split_ifs <;> omega
  have hprev : prevOcc φ o = L[j]'hj := by
    dsimp only [prevOcc]
    change L.getD j 0 = L[j]'hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl
  have hidx_j : L.idxOf (prevOcc φ o) = j := by
    rw [hprev, hnd.idxOf_getElem]
  have hnext_idx : (if j + 1 < L.length then j + 1 else 0) = L.idxOf o := by
    dsimp [j]
    split_ifs <;> omega
  dsimp only [nextOcc]
  rw [hsame, hidx_j, hnext_idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_idxOf hi

private theorem nextOcc_getElem (φ : CNF ℕ) {o : ℕ} (k : ℕ)
    (hk : k < (sameVarOccs φ o).length) :
    nextOcc φ ((sameVarOccs φ o)[k]'hk) =
      (sameVarOccs φ o)[(k + 1) % (sameVarOccs φ o).length]'(Nat.mod_lt _ (by omega)) := by
  set L := sameVarOccs φ o
  have hnd : L.Nodup := sameVarOccs_nodup φ o
  have hmem : L[k]'hk ∈ L := List.getElem_mem hk
  have hsame : sameVarOccs φ (L[k]'hk) = L :=
    sameVarOccs_eq_of_occVar_eq φ ((mem_sameVarOccs_iff φ o _).1 hmem).2
  have hidx : L.idxOf (L[k]'hk) = k := hnd.idxOf_getElem k hk
  have hmod : (if k + 1 < L.length then k + 1 else 0) = (k + 1) % L.length := by
    split_ifs with h
    · exact (Nat.mod_eq_of_lt h).symm
    · have heq : k + 1 = L.length := by omega
      rw [heq, Nat.mod_self]
  dsimp only [nextOcc]
  rw [hsame, hidx, hmod, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
  rfl

private theorem iterate_nextOcc_getElem (φ : CNF ℕ) {o : ℕ}
    (k t : ℕ) (hk : k < (sameVarOccs φ o).length) :
    (nextOcc φ)^[t] ((sameVarOccs φ o)[k]'hk) =
      (sameVarOccs φ o)[(k + t) % (sameVarOccs φ o).length]'(Nat.mod_lt _ (by omega)) := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt hk]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, nextOcc_getElem φ]
    congr 1
    rw [Nat.mod_add_mod, Nat.add_assoc]

/-! ### Core `18 * K`-Man, `18 * K`-Woman Reduction from `PositiveOneInExactThreeSATThree` -/

/-- The `5` men associated with occurrence `o < 3 * K`:
`p1 o` (tied), `p2 o` (tied), `e1 o` (strict), `e2 o` (strict), `sel o` (tied). -/
private def occMen (φ : CNF ℕ) (o : ℕ) : List ManPref :=
  [ .tied (6 * o) (6 * o + 2),
    .tied (6 * o + 1) (6 * o + 2),
    .strict (6 * o + 3) (6 * o + 2) (6 * o + 5),
    .strict (6 * o + 4) (6 * nextOcc φ o) (6 * o + 5),
    .tied (6 * o + 3) (6 * o + 4) ]

/-- The `3` strict clause men associated with clause `j < K`: `cT j`, `cF1 j`, `cF2 j`. -/
private def clauseMen (j : ℕ) : List ManPref :=
  [ .strict (6 * (3 * j)) (6 * (3 * j + 1)) (6 * (3 * j + 2)),
    .strict (6 * (3 * j) + 1) (6 * (3 * j + 1) + 1) (6 * (3 * j + 2) + 1),
    .strict (6 * (3 * j) + 1) (6 * (3 * j + 1) + 1) (6 * (3 * j + 2) + 1) ]

/-- The `6` women associated with occurrence `o < 3 * K`:
`wT o`, `wF o`, `buf o`, `g1 o`, `g2 o`, `bad o`. -/
private def occWomen (φ : CNF ℕ) (o : ℕ) : List (List ℕ) :=
  let K := φ.length
  let j := o / 3
  [ [5 * o, 5 * prevOcc φ o + 3, 15 * K + 3 * j],
    [5 * o + 1, 15 * K + 3 * j + 1, 15 * K + 3 * j + 2],
    [5 * o, 5 * o + 2, 5 * o + 1],
    [5 * o + 4, 5 * o + 2],
    [5 * o + 4, 5 * o + 3],
    [5 * o + 2, 5 * o + 3] ]

/-- Core reduction from a positive exact-3 1-in-3 SAT formula `φ` (with `K = φ.length` clauses) to
an `18 * K`-man, `18 * K`-woman `(3,3)-COM-SMTI` instance. -/
def satToCSMTICore (φ : CNF ℕ) : RawCSMTI where
  num := 18 * φ.length
  manPref :=
    (List.range (3 * φ.length)).flatMap (occMen φ) ++
    (List.range φ.length).flatMap clauseMen
  womanPref :=
    (List.range (3 * φ.length)).flatMap (occWomen φ)

/-- Total reduction from `PositiveOneInExactThreeSATThree` to `CSMTILanguage`: applies
`satToCSMTICore` on syntactically valid formulas and maps invalid formulas to `csmtiNoInstance`. -/
def satToCSMTI (φ : CNF ℕ) : RawCSMTI :=
  if PositiveOneInExactThreeSATThree.syntaxCheck φ then satToCSMTICore φ else csmtiNoInstance

/-! ### Explicit Indexing Lemmas for `satToCSMTICore` -/

private theorem length_occMen_flatMap (φ : CNF ℕ) :
    ((List.range (3 * φ.length)).flatMap (occMen φ)).length = 15 * φ.length := by
  rw [length_flatMap_const _ _ 5 (fun _ _ => rfl), List.length_range]
  omega

private theorem length_clauseMen_flatMap (K : ℕ) :
    ((List.range K).flatMap clauseMen).length = 3 * K := by
  rw [length_flatMap_const _ _ 3 (fun _ _ => rfl), List.length_range]
  omega

private theorem length_occWomen_flatMap (φ : CNF ℕ) :
    ((List.range (3 * φ.length)).flatMap (occWomen φ)).length = 18 * φ.length := by
  rw [length_flatMap_const _ _ 6 (fun _ _ => rfl), List.length_range]
  omega

private theorem manPref_getD_occ (φ : CNF ℕ) {o r : ℕ} (ho : o < 3 * φ.length) (hr : r < 5) :
    (satToCSMTICore φ).manPref.getD (5 * o + r) default =
      (occMen φ o)[r]'(by simp [occMen]; omega) := by
  have hlen1 := length_occMen_flatMap φ
  have hlt1 : 5 * o + r < ((List.range (3 * φ.length)).flatMap (occMen φ)).length := by omega
  have hlt : 5 * o + r < (satToCSMTICore φ).manPref.length := by
    simp only [satToCSMTICore, List.length_append]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, satToCSMTICore]
  rw [List.getElem_append_left hlt1, getElem_flatMap_const _ _ 5 (by decide) (fun _ _ => rfl)]
  have hdiv : (5 * o + r) / 5 = o := by omega
  have hmod : (5 * o + r) % 5 = r := by omega
  simp [hdiv, hmod]

private theorem manPref_getD_clause (φ : CNF ℕ) {j r : ℕ} (hj : j < φ.length) (hr : r < 3) :
    (satToCSMTICore φ).manPref.getD (15 * φ.length + 3 * j + r) default =
      (clauseMen j)[r]'(by simp [clauseMen]; omega) := by
  have hlen1 := length_occMen_flatMap φ
  have hlen2 := length_clauseMen_flatMap φ.length
  have hlt : 15 * φ.length + 3 * j + r < (satToCSMTICore φ).manPref.length := by
    simp only [satToCSMTICore, List.length_append]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, satToCSMTICore]
  have hge : ((List.range (3 * φ.length)).flatMap (occMen φ)).length ≤
      15 * φ.length + 3 * j + r := by omega
  rw [List.getElem_append_right hge, getElem_flatMap_const _ _ 3 (by decide) (fun _ _ => rfl)]
  have hsub : 15 * φ.length + 3 * j + r - ((List.range (3 * φ.length)).flatMap (occMen φ)).length =
      3 * j + r := by omega
  have hdiv : (3 * j + r) / 3 = j := by omega
  have hmod : (3 * j + r) % 3 = r := by omega
  simp only [hsub, hdiv, hmod, List.getElem_range]

private theorem womanPref_getD_occ (φ : CNF ℕ) {o r : ℕ} (ho : o < 3 * φ.length) (hr : r < 6) :
    (satToCSMTICore φ).womanPref.getD (6 * o + r) [] =
      (occWomen φ o)[r]'(by simp [occWomen]; omega) := by
  have hlen := length_occWomen_flatMap φ
  have hlt : 6 * o + r < (satToCSMTICore φ).womanPref.length := by
    simp only [satToCSMTICore]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, satToCSMTICore]
  rw [getElem_flatMap_const _ _ 6 (by decide) (fun _ _ => rfl)]
  have hdiv : (6 * o + r) / 6 = o := by omega
  have hmod : (6 * o + r) % 6 = r := by omega
  simp [hdiv, hmod]

/-! ### Validity of `satToCSMTICore` -/

/-- Every `satToCSMTICore φ` is a valid `(3,3)-COM-SMTI` instance. -/
theorem satToCSMTICore_isValid (φ : CNF ℕ) : (satToCSMTICore φ).IsValid := by
  set K := φ.length
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [satToCSMTICore, List.length_append, length_occMen_flatMap, length_clauseMen_flatMap]
    omega
  · simp only [satToCSMTICore, length_occWomen_flatMap]
  · intro m hm
    change m < 18 * K at hm
    by_cases hlt : m < 15 * K
    · set o := m / 5
      set r := m % 5
      have ho : o < 3 * K := by omega
      have hr : r < 5 := by omega
      have hmo : m = 5 * o + r := by omega
      have hnlt : nextOcc φ o < 3 * K := nextOcc_lt φ ho
      rw [hmo, manPref_getD_occ φ ho hr]
      interval_cases r <;>
        simp only [occMen, List.getElem_cons_zero, List.getElem_cons_succ, ManPref.women_strict,
          ManPref.women_tied, satToCSMTICore, List.nodup_cons, List.mem_cons, List.not_mem_nil,
          or_false, not_or, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] <;>
        repeat' (first | omega | trivial | constructor)
    · set j := (m - 15 * K) / 3
      set r := (m - 15 * K) % 3
      have hj : j < K := by omega
      have hr : r < 3 := by omega
      have hmj : m = 15 * K + 3 * j + r := by omega
      rw [hmj, manPref_getD_clause φ hj hr]
      interval_cases r <;>
        simp only [clauseMen, List.getElem_cons_zero, List.getElem_cons_succ, ManPref.women_strict,
          satToCSMTICore, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] <;>
        repeat' (first | omega | trivial | constructor)
  · intro w hw
    change w < 18 * K at hw
    set o := w / 6
    set r := w % 6
    have ho : o < 3 * K := by omega
    have hr : r < 6 := by omega
    have hwo : w = 6 * o + r := by omega
    have hplt : prevOcc φ o < 3 * K := prevOcc_lt φ ho
    rw [hwo, womanPref_getD_occ φ ho hr]
    interval_cases r <;>
      simp only [occWomen, List.getElem_cons_zero, List.getElem_cons_succ, satToCSMTICore,
        List.length_cons, List.length_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true, forall_eq_or_imp, forall_eq] <;>
      repeat' (first | omega | trivial | constructor)
  · intro m hm w hw
    change m < 18 * K at hm
    change w < 18 * K at hw
    set ow := w / 6
    set rw_ := w % 6
    have how : ow < 3 * K := by omega
    have hrw : rw_ < 6 := by omega
    have hwo : w = 6 * ow + rw_ := by omega
    rw [hwo, womanPref_getD_occ φ how hrw]
    by_cases hlt : m < 15 * K
    · set om := m / 5
      set rm := m % 5
      have hom : om < 3 * K := by omega
      have hrm : rm < 5 := by omega
      have hmo : m = 5 * om + rm := by omega
      rw [hmo, manPref_getD_occ φ hom hrm]
      have hnp : nextOcc φ om = ow ↔ om = prevOcc φ ow :=
        ⟨fun h => by rw [← h, prevOcc_nextOcc φ hom], fun h => by rw [h, nextOcc_prevOcc φ how]⟩
      have hnlt : nextOcc φ om < 3 * K := nextOcc_lt φ hom
      have hplt : prevOcc φ ow < 3 * K := prevOcc_lt φ how
      interval_cases rm <;> interval_cases rw_ <;>
        simp only [occMen, occWomen, List.getElem_cons_zero, List.getElem_cons_succ,
          ManPref.women_strict, ManPref.women_tied, List.mem_cons, List.not_mem_nil, or_false] <;>
        omega
    · set j := (m - 15 * K) / 3
      set rm := (m - 15 * K) % 3
      have hj : j < K := by omega
      have hrm : rm < 3 := by omega
      have hmj : m = 15 * K + 3 * j + rm := by omega
      rw [hmj, manPref_getD_clause φ hj hrm]
      have hplt : prevOcc φ ow < 3 * K := prevOcc_lt φ how
      interval_cases rm <;> interval_cases rw_ <;>
        simp only [clauseMen, occWomen, List.getElem_cons_zero, List.getElem_cons_succ,
          ManPref.women_strict, List.mem_cons, List.not_mem_nil, or_false] <;>
        omega

/-! ### Forward Direction: Exact-1 Satisfiability Implies Complete Stable Matching -/

private theorem clause_exact_one_triple (φ : CNF ℕ) (τ : ℕ → Bool)
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (hτ : φ.evalOne τ = true) (j : ℕ) (hj : j < φ.length) :
    ∃ t f1 f2 : ℕ,
      t ∈ [3 * j, 3 * j + 1, 3 * j + 2] ∧
      f1 ∈ [3 * j, 3 * j + 1, 3 * j + 2] ∧
      f2 ∈ [3 * j, 3 * j + 1, 3 * j + 2] ∧
      f1 < f2 ∧ t ≠ f1 ∧ t ≠ f2 ∧
      τ (occVar φ t) = true ∧ τ (occVar φ f1) = false ∧ τ (occVar φ f2) = false := by
  obtain ⟨hexact, hpos, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hsyn
  have hc_mem : φ[j]'hj ∈ φ := List.getElem_mem hj
  have hclen : (φ[j]'hj).length = 3 := (hexact _ hc_mem).1
  have hc_eval : (φ[j]'hj).countP (Literal.eval τ) = 1 :=
    (Clause.evalOne_eq_true_iff τ _).1 ((CNF.evalOne_eq_true_iff τ φ).1 hτ _ hc_mem)
  have hpos_all : ∀ l ∈ φ[j]'hj, l.2 = true :=
    (OneSAT.positiveCheck_iff φ).1 hpos _ hc_mem
  have hocc : ∀ r (hr : r < 3), occVar φ (3 * j + r) = ((φ[j]'hj)[r]'(by omega)).1 := by
    intro r hr
    dsimp only [occVar]
    have hdiv : (3 * j + r) / 3 = j := by omega
    have hmod : (3 * j + r) % 3 = r := by omega
    rw [hdiv, hmod]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem?_eq_getElem (by omega : r < (φ[j]'hj).length)]
  have hev : ∀ r (hr : r < 3),
      Literal.eval τ ((φ[j]'hj)[r]'(by omega)) = τ (occVar φ (3 * j + r)) := by
    intro r hr
    have hp : ((φ[j]'hj)[r]'(by omega)).2 = true := hpos_all _ (List.getElem_mem _)
    rw [hocc r hr]
    simp [Literal.eval, hp]
  rw [list_eq_three (φ[j]'hj) hclen] at hc_eval
  simp only [List.countP_cons, List.countP_nil, hev 0 (by omega), hev 1 (by omega),
    hev 2 (by omega), Nat.add_zero] at hc_eval
  cases hb0 : τ (occVar φ (3 * j)) <;>
    cases hb1 : τ (occVar φ (3 * j + 1)) <;>
    cases hb2 : τ (occVar φ (3 * j + 2)) <;>
    simp only [hb0, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc_eval <;>
    try exact absurd hc_eval (by decide)
  · exact ⟨3 * j + 2, 3 * j, 3 * j + 1, by simp, by simp, by simp,
      by omega, by omega, by omega, hb2, hb0, hb1⟩
  · exact ⟨3 * j + 1, 3 * j, 3 * j + 2, by simp, by simp, by simp,
      by omega, by omega, by omega, hb1, hb0, hb2⟩
  · exact ⟨3 * j, 3 * j + 1, 3 * j + 2, by simp, by simp, by simp,
      by omega, by omega, by omega, hb0, hb1, hb2⟩

/-- Forward soundness: every exact-1 satisfiable valid formula maps to a YES-instance of
`(3,3)-COM-SMTI`. -/
theorem satToCSMTICore_forward (φ : CNF ℕ)
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (hsat : φ ∈ OneSAT) :
    (satToCSMTICore φ).HasCompleteStableMatching := by
  set K := φ.length
  obtain ⟨τ, hτ⟩ := hsat
  have htriple : ∀ j : Fin K, ∃ p : ℕ × ℕ × ℕ,
      p.1 ∈ [3 * j.val, 3 * j.val + 1, 3 * j.val + 2] ∧
      p.2.1 ∈ [3 * j.val, 3 * j.val + 1, 3 * j.val + 2] ∧
      p.2.2 ∈ [3 * j.val, 3 * j.val + 1, 3 * j.val + 2] ∧
      p.2.1 < p.2.2 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧
      τ (occVar φ p.1) = true ∧ τ (occVar φ p.2.1) = false ∧ τ (occVar φ p.2.2) = false := by
    intro j
    obtain ⟨t, f1, f2, h⟩ := clause_exact_one_triple φ τ hsyn hτ j.val j.isLt
    exact ⟨(t, f1, f2), h⟩
  choose ch hch using htriple
  let tStar : ℕ → ℕ := fun j => if hj : j < K then (ch ⟨j, hj⟩).1 else 0
  let f1Star : ℕ → ℕ := fun j => if hj : j < K then (ch ⟨j, hj⟩).2.1 else 0
  let f2Star : ℕ → ℕ := fun j => if hj : j < K then (ch ⟨j, hj⟩).2.2 else 0
  have hspec : ∀ j (hj : j < K),
      tStar j / 3 = j ∧ f1Star j / 3 = j ∧ f2Star j / 3 = j ∧
      tStar j < 3 * K ∧ f1Star j < 3 * K ∧ f2Star j < 3 * K ∧
      f1Star j < f2Star j ∧ tStar j ≠ f1Star j ∧ tStar j ≠ f2Star j ∧
      τ (occVar φ (tStar j)) = true ∧
      τ (occVar φ (f1Star j)) = false ∧
      τ (occVar φ (f2Star j)) = false ∧
      (∀ o, o / 3 = j → τ (occVar φ o) = true → o = tStar j) ∧
      (∀ o, o / 3 = j → τ (occVar φ o) = false → o = f1Star j ∨ o = f2Star j) := by
    intro j hj
    have h := hch ⟨j, hj⟩
    simp only [tStar, f1Star, f2Star, hj, ↓reduceDIte]
    rcases h with ⟨ht, hf1, hf2, hlt, hne1, hne2, hbt, hbf1, hbf2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hf1 hf2
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      hlt, hne1, hne2, hbt, hbf1, hbf2, ?_, ?_⟩
    · intro o ho hbo
      by_contra hne
      have : o = (ch ⟨j, hj⟩).2.1 ∨ o = (ch ⟨j, hj⟩).2.2 := by omega
      rcases this with rfl | rfl <;> simp_all
    · intro o ho hbo
      by_contra hne
      push Not at hne
      have : o = (ch ⟨j, hj⟩).1 := by omega
      subst this
      simp_all
  let fwd : ℕ → ℕ := fun m =>
    if m < 15 * K then
      let o := m / 5
      let r := m % 5
      if τ (occVar φ o) then
        if r = 0 then 6 * o + 2 else if r = 1 then 6 * o + 1 else if r = 2 then 6 * o + 5
        else if r = 3 then 6 * o + 4 else 6 * o + 3
      else
        if r = 0 then 6 * o else if r = 1 then 6 * o + 2 else if r = 2 then 6 * o + 3
        else if r = 3 then 6 * o + 5 else 6 * o + 4
    else
      let j := (m - 15 * K) / 3
      let r := (m - 15 * K) % 3
      if r = 0 then 6 * tStar j else if r = 1 then 6 * f1Star j + 1 else 6 * f2Star j + 1
  let bwd : ℕ → ℕ := fun w =>
    let o := w / 6
    let r := w % 6
    let j := o / 3
    if τ (occVar φ o) then
      if r = 0 then 15 * K + 3 * j else if r = 1 then 5 * o + 1 else if r = 2 then 5 * o
      else if r = 3 then 5 * o + 4 else if r = 4 then 5 * o + 3 else 5 * o + 2
    else
      if r = 0 then 5 * o
      else if r = 1 then (if o = f1Star j then 15 * K + 3 * j + 1 else 15 * K + 3 * j + 2)
      else if r = 2 then 5 * o + 1 else if r = 3 then 5 * o + 2
      else if r = 4 then 5 * o + 4 else 5 * o + 3
  have hfwd_occ : ∀ o r, o < 3 * K → r < 5 →
      fwd (5 * o + r) =
        if τ (occVar φ o) then
          if r = 0 then 6 * o + 2 else if r = 1 then 6 * o + 1 else if r = 2 then 6 * o + 5
          else if r = 3 then 6 * o + 4 else 6 * o + 3
        else
          if r = 0 then 6 * o else if r = 1 then 6 * o + 2 else if r = 2 then 6 * o + 3
          else if r = 3 then 6 * o + 5 else 6 * o + 4 := by
    intro o r ho hr
    have hlt : 5 * o + r < 15 * K := by omega
    have hdiv : (5 * o + r) / 5 = o := by omega
    have hmod : (5 * o + r) % 5 = r := by omega
    dsimp only [fwd]
    simp only [hlt, ↓reduceIte, hdiv, hmod]
  have hfwd_cl : ∀ j r, r < 3 →
      fwd (15 * K + 3 * j + r) =
        if r = 0 then 6 * tStar j else if r = 1 then 6 * f1Star j + 1 else 6 * f2Star j + 1 := by
    intro j r hr
    have hlt : ¬ (15 * K + 3 * j + r < 15 * K) := by omega
    have hdiv : (15 * K + 3 * j + r - 15 * K) / 3 = j := by omega
    have hmod : (15 * K + 3 * j + r - 15 * K) % 3 = r := by omega
    dsimp only [fwd]
    simp only [hlt, ↓reduceIte, hdiv, hmod]
  have hbwd_occ : ∀ o r, r < 6 →
      bwd (6 * o + r) =
        if τ (occVar φ o) then
          if r = 0 then 15 * K + 3 * (o / 3) else if r = 1 then 5 * o + 1 else if r = 2 then 5 * o
          else if r = 3 then 5 * o + 4 else if r = 4 then 5 * o + 3 else 5 * o + 2
        else
          if r = 0 then 5 * o
          else if r = 1 then
            (if o = f1Star (o / 3) then 15 * K + 3 * (o / 3) + 1 else 15 * K + 3 * (o / 3) + 2)
          else if r = 2 then 5 * o + 1 else if r = 3 then 5 * o + 2
          else if r = 4 then 5 * o + 4 else 5 * o + 3 := by
    intro o r hr
    have hdiv : (6 * o + r) / 6 = o := by omega
    have hmod : (6 * o + r) % 6 = r := by omega
    dsimp only [bwd]
    rw [hdiv, hmod]
  have hfwd_lt : ∀ m < 18 * K, fwd m < 18 * K := by
    intro m hm
    by_cases hlt : m < 15 * K
    · set o := m / 5; set r := m % 5
      have ho : o < 3 * K := by omega
      have hr : r < 5 := by omega
      rw [show m = 5 * o + r by omega, hfwd_occ o r ho hr]
      split_ifs <;> omega
    · set j := (m - 15 * K) / 3; set r := (m - 15 * K) % 3
      have hj : j < K := by omega
      have hr : r < 3 := by omega
      have hs := hspec j hj
      rw [show m = 15 * K + 3 * j + r by omega, hfwd_cl j r hr]
      split_ifs <;> omega
  have hbwd_lt : ∀ w < 18 * K, bwd w < 18 * K := by
    intro w hw
    set o := w / 6; set r := w % 6
    have ho : o < 3 * K := by omega
    have hr : r < 6 := by omega
    rw [show w = 6 * o + r by omega, hbwd_occ o r hr]
    split_ifs <;> omega
  have hbwd_fwd : ∀ m < 18 * K, bwd (fwd m) = m := by
    intro m hm
    by_cases hlt : m < 15 * K
    · set o := m / 5
      generalize hr_eq : m % 5 = r
      have ho : o < 3 * K := by omega
      have hr : r < 5 := by omega
      rw [show m = 5 * o + r by omega, hfwd_occ o r ho hr]
      cases htv : τ (occVar φ o) <;> interval_cases r <;> simp only [Bool.false_eq_true, ↓reduceIte,
        Nat.reduceEqDiff]
      · rw [show bwd (6 * o) = bwd (6 * o + 0) from rfl, hbwd_occ o 0 (by decide), htv]; simp
      · rw [hbwd_occ o 2 (by decide), htv]; simp
      · rw [hbwd_occ o 3 (by decide), htv]; simp
      · rw [hbwd_occ o 5 (by decide), htv]; simp
      · rw [hbwd_occ o 4 (by decide), htv]; simp
      · rw [hbwd_occ o 2 (by decide), htv]; simp
      · rw [hbwd_occ o 1 (by decide), htv]; simp
      · rw [hbwd_occ o 5 (by decide), htv]; simp
      · rw [hbwd_occ o 4 (by decide), htv]; simp
      · rw [hbwd_occ o 3 (by decide), htv]; simp
    · set j := (m - 15 * K) / 3
      generalize hr_eq : (m - 15 * K) % 3 = r
      have hj : j < K := by omega
      have hr : r < 3 := by omega
      obtain ⟨htd, hf1d, hf2d, _, _, _, hf12, _, _, hbt, hbf1, hbf2, _, _⟩ := hspec j hj
      rw [show m = 15 * K + 3 * j + r by omega, hfwd_cl j r hr]
      interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff]
      · rw [show bwd (6 * tStar j) = bwd (6 * tStar j + 0) from rfl,
          hbwd_occ _ 0 (by decide), hbt, htd]
        simp
      · rw [hbwd_occ _ 1 (by decide), hbf1, hf1d]; simp
      · have hne : f2Star j ≠ f1Star j := by omega
        rw [hbwd_occ _ 1 (by decide), hbf2, hf2d]; simp [hne]
  have hfwd_bwd : ∀ w < 18 * K, fwd (bwd w) = w := by
    intro w hw
    set o := w / 6
    generalize hr_eq : w % 6 = r
    set j := o / 3
    have ho : o < 3 * K := by omega
    have hj : j < K := by omega
    have hr : r < 6 := by omega
    obtain ⟨_, _, _, _, _, _, hf12, _, _, _, _, _, ht_uniq, hf_mem⟩ := hspec j hj
    rw [show w = 6 * o + r by omega, hbwd_occ o r hr]
    cases htv : τ (occVar φ o)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff]
      · rw [show fwd (5 * o) = fwd (5 * o + 0) from rfl, hfwd_occ o 0 ho (by decide), htv]; simp
      · change fwd (if o = f1Star j then 15 * K + 3 * j + 1 else 15 * K + 3 * j + 2) = 6 * o + 1
        rcases hf_mem o rfl htv with heq | heq
        · rw [heq]; simp [hfwd_cl j 1 (by decide)]
        · have hne : f2Star j ≠ f1Star j := by omega
          rw [heq]; simp [hne, hfwd_cl j 2 (by decide)]
      · rw [hfwd_occ o 1 ho (by decide), htv]; simp
      · rw [hfwd_occ o 2 ho (by decide), htv]; simp
      · rw [hfwd_occ o 4 ho (by decide), htv]; simp
      · rw [hfwd_occ o 3 ho (by decide), htv]; simp
    · simp only [↓reduceIte]
      interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff]
      · have heq : o = tStar j := ht_uniq o rfl htv
        rw [show fwd (15 * K + 3 * j) = fwd (15 * K + 3 * j + 0) from rfl,
          hfwd_cl j 0 (by decide), heq]
        simp
      · rw [hfwd_occ o 1 ho (by decide), htv]; simp
      · rw [show fwd (5 * o) = fwd (5 * o + 0) from rfl, hfwd_occ o 0 ho (by decide), htv]; simp
      · rw [hfwd_occ o 4 ho (by decide), htv]; simp
      · rw [hfwd_occ o 3 ho (by decide), htv]; simp
      · rw [hfwd_occ o 2 ho (by decide), htv]; simp
  let M : Fin (satToCSMTICore φ).num → Fin (satToCSMTICore φ).num :=
    fun m => ⟨fwd m.val, hfwd_lt m.val m.isLt⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · refine ⟨fun m₁ m₂ h => Fin.ext ?_, fun w => ⟨⟨bwd w.val, hbwd_lt w.val w.isLt⟩, Fin.ext ?_⟩⟩
    · have hv : fwd m₁.val = fwd m₂.val := congrArg Fin.val h
      calc m₁.val = bwd (fwd m₁.val) := (hbwd_fwd m₁.val m₁.isLt).symm
        _ = bwd (fwd m₂.val) := by rw [hv]
        _ = m₂.val := hbwd_fwd m₂.val m₂.isLt
    · exact hfwd_bwd w.val w.isLt
  · intro m
    change fwd m.val ∈ ((satToCSMTICore φ).manPref.getD m.val default).women
    have hm : m.val < 18 * K := m.isLt
    by_cases hlt : m.val < 15 * K
    · set o := m.val / 5
      generalize hr_eq : m.val % 5 = r
      have ho : o < 3 * K := by omega
      have hr : r < 5 := by omega
      have hmo : m.val = 5 * o + r := by omega
      have hget : (satToCSMTICore φ).manPref.getD m.val default =
          (occMen φ o)[r]'(by simp [occMen]; omega) := by
        rw [hmo]; exact manPref_getD_occ φ ho hr
      rw [hget, hmo, hfwd_occ o r ho hr]
      cases τ (occVar φ o) <;>
        interval_cases r <;>
        simp [occMen]
    · set j := (m.val - 15 * K) / 3
      generalize hr_eq : (m.val - 15 * K) % 3 = r
      have hj : j < K := by omega
      have hr : r < 3 := by omega
      have hmj : m.val = 15 * K + 3 * j + r := by omega
      have hget : (satToCSMTICore φ).manPref.getD m.val default =
          (clauseMen j)[r]'(by simp [clauseMen]; omega) := by
        rw [hmj]; exact manPref_getD_clause φ hj hr
      rw [hget, hmj, hfwd_cl j r hr]
      have h := hch ⟨j, hj⟩
      simp only [tStar, f1Star, f2Star, hj, ↓reduceDIte]
      rcases h with ⟨ht, hf1, hf2, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht hf1 hf2
      interval_cases r <;>
        simp only [clauseMen, List.getElem_cons_zero, List.getElem_cons_succ, ManPref.women_strict,
          List.mem_cons, List.not_mem_nil, or_false, ↓reduceIte, Nat.reduceEqDiff] <;>
        omega
  · intro m w _ hmpref m' hm' hwp
    have hm'val : m'.val = bwd w.val := by
      have h : fwd m'.val = w.val := congrArg Fin.val hm'
      calc m'.val = bwd (fwd m'.val) := (hbwd_fwd m'.val m'.isLt).symm
        _ = bwd w.val := by rw [h]
    have hm_lt : m.val < 18 * K := m.isLt
    by_cases hlt : m.val < 15 * K
    · set o := m.val / 5
      set r := m.val % 5
      have ho : o < 3 * K := by omega
      have hr : r < 5 := by omega
      have hmo : m.val = 5 * o + r := by omega
      have hget : (satToCSMTICore φ).manPref.getD m.val default =
          (occMen φ o)[r]'(by simp [occMen]; omega) := by
        rw [hmo]; exact manPref_getD_occ φ ho hr
      rw [hget] at hmpref
      interval_cases r
      · exact hmpref
      · exact hmpref
      · -- e1 o: strict [6*o+3, 6*o+2, 6*o+5]
        have hfwd_e1 : (M m).val = if τ (occVar φ o) then 6 * o + 5 else 6 * o + 3 := by
          change fwd m.val = _
          rw [hmo, hfwd_occ o 2 ho (by decide)]; simp
        rw [hfwd_e1] at hmpref
        cases htv : τ (occVar φ o)
        · simp only [htv, Bool.false_eq_true, ↓reduceIte, occMen, List.getElem_cons_succ,
            List.getElem_cons_zero, ManPref.strictPrefers_strict_iff,
            List.idxOf_cons_self] at hmpref
          omega
        · simp only [htv, ↓reduceIte, occMen, List.getElem_cons_succ, List.getElem_cons_zero,
            ManPref.strictPrefers_strict_iff, List.mem_cons, List.not_mem_nil, or_false] at hmpref
          rcases hmpref with ⟨hw_mem, _, hidx⟩
          rcases hw_mem with hw_eq | hw_eq | hw_eq
          · have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] = [5 * o + 4, 5 * o + 2] := by
              rw [hw_eq, womanPref_getD_occ φ ho (by decide)]; rfl
            have hm'eq : m'.val = 5 * o + 4 := by
              rw [hm'val, hw_eq, hbwd_occ o 3 (by decide), htv]; simp
            rcases hwp with ⟨_, _, hidxw⟩
            rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
          · have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] =
                [5 * o, 5 * o + 2, 5 * o + 1] := by
              rw [hw_eq, womanPref_getD_occ φ ho (by decide)]; rfl
            have hm'eq : m'.val = 5 * o := by
              rw [hm'val, hw_eq, hbwd_occ o 2 (by decide), htv]; simp
            rcases hwp with ⟨_, _, hidxw⟩
            rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
          · rw [hw_eq] at hidx; exact absurd hidx (lt_irrefl _)
      · -- e2 o: strict [6*o+4, 6*nextOcc φ o, 6*o+5]
        have hfwd_e2 : (M m).val = if τ (occVar φ o) then 6 * o + 4 else 6 * o + 5 := by
          change fwd m.val = _
          rw [hmo, hfwd_occ o 3 ho (by decide)]; simp
        rw [hfwd_e2] at hmpref
        cases htv : τ (occVar φ o)
        · simp only [htv, Bool.false_eq_true, ↓reduceIte, occMen, List.getElem_cons_succ,
            List.getElem_cons_zero, ManPref.strictPrefers_strict_iff, List.mem_cons,
            List.not_mem_nil, or_false] at hmpref
          rcases hmpref with ⟨hw_mem, _, hidx⟩
          rcases hw_mem with hw_eq | hw_eq | hw_eq
          · have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] = [5 * o + 4, 5 * o + 3] := by
              rw [hw_eq, womanPref_getD_occ φ ho (by decide)]; rfl
            have hm'eq : m'.val = 5 * o + 4 := by
              rw [hm'val, hw_eq, hbwd_occ o 4 (by decide), htv]; simp
            rcases hwp with ⟨_, _, hidxw⟩
            rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
          · set o' := nextOcc φ o
            have ho' : o' < 3 * K := nextOcc_lt φ ho
            have htv' : τ (occVar φ o') = false := by rw [occVar_nextOcc φ ho, htv]
            have hzero : 6 * o' = 6 * o' + 0 := by omega
            have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] =
                [5 * o', 5 * prevOcc φ o' + 3, 15 * K + 3 * (o' / 3)] := by
              rw [hw_eq, hzero, womanPref_getD_occ φ ho' (by decide)]; rfl
            have hm'eq : m'.val = 5 * o' := by
              rw [hm'val, hw_eq, hzero, hbwd_occ o' 0 (by decide), htv']; simp
            rcases hwp with ⟨_, _, hidxw⟩
            rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
          · rw [hw_eq] at hidx; exact absurd hidx (lt_irrefl _)
        · simp only [htv, ↓reduceIte, occMen, List.getElem_cons_succ, List.getElem_cons_zero,
            ManPref.strictPrefers_strict_iff, List.idxOf_cons_self] at hmpref
          omega
      · exact hmpref
    · -- Clause men: cT j, cF1 j, cF2 j
      set j := (m.val - 15 * K) / 3
      set r := (m.val - 15 * K) % 3
      have hj : j < K := by omega
      have hr : r < 3 := by omega
      have hmj : m.val = 15 * K + 3 * j + r := by omega
      have hget : (satToCSMTICore φ).manPref.getD m.val default =
          (clauseMen j)[r]'(by simp [clauseMen]; omega) := by
        rw [hmj]; exact manPref_getD_clause φ hj hr
      rw [hget] at hmpref
      obtain ⟨htd, hf1d, hf2d, _, _, _, hf12, htf1, htf2, hbt, hbf1, hbf2, _, _⟩ := hspec j hj
      have hfirst_wT : ∀ o' < 3 * K, τ (occVar φ o') = false → w.val = 6 * o' → False := by
        intro o' ho' htv' hw_eq
        have hzero : 6 * o' = 6 * o' + 0 := by omega
        have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] =
            [5 * o', 5 * prevOcc φ o' + 3, 15 * K + 3 * (o' / 3)] := by
          rw [hw_eq, hzero, womanPref_getD_occ φ ho' (by decide)]; rfl
        have hm'eq : m'.val = 5 * o' := by
          rw [hm'val, hw_eq, hzero, hbwd_occ o' 0 (by decide), htv']; simp
        rcases hwp with ⟨_, _, hidxw⟩
        rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
      have hfirst_wF : ∀ o' < 3 * K, τ (occVar φ o') = true → w.val = 6 * o' + 1 → False := by
        intro o' ho' htv' hw_eq
        have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] =
            [5 * o' + 1, 15 * K + 3 * (o' / 3) + 1, 15 * K + 3 * (o' / 3) + 2] := by
          rw [hw_eq, womanPref_getD_occ φ ho' (by decide)]; rfl
        have hm'eq : m'.val = 5 * o' + 1 := by
          rw [hm'val, hw_eq, hbwd_occ o' 1 (by decide), htv']; simp
        rcases hwp with ⟨_, _, hidxw⟩
        rw [hwp', hm'eq, List.idxOf_cons_self] at hidxw; omega
      interval_cases r
      · -- cT j: matched to 6 * tStar j
        have hMm : (M m).val = 6 * tStar j := by
          change fwd m.val = _; rw [hmj, hfwd_cl j 0 (by decide)]; simp
        rw [hMm] at hmpref
        simp only [clauseMen, List.getElem_cons_zero, ManPref.strictPrefers_strict_iff,
          List.mem_cons, List.not_mem_nil, or_false] at hmpref
        rcases hmpref with ⟨hw_mem, _, hidx⟩
        have hw_ne : w.val ≠ 6 * tStar j := fun heq => by rw [heq] at hidx; exact lt_irrefl _ hidx
        rcases hw_mem with hw_eq | hw_eq | hw_eq
        · have hne : 3 * j ≠ tStar j := by omega
          have htv' : τ (occVar φ (3 * j)) = false := by
            cases hb : τ (occVar φ (3 * j))
            · rfl
            · exact absurd ((hspec j hj).2.2.2.2.2.2.2.2.2.2.2.2.1 (3 * j) (by omega) hb) hne
          exact hfirst_wT (3 * j) (by omega) htv' hw_eq
        · have hne : 3 * j + 1 ≠ tStar j := by omega
          have htv' : τ (occVar φ (3 * j + 1)) = false := by
            cases hb : τ (occVar φ (3 * j + 1))
            · rfl
            · exact absurd ((hspec j hj).2.2.2.2.2.2.2.2.2.2.2.2.1 (3 * j + 1) (by omega) hb) hne
          exact hfirst_wT (3 * j + 1) (by omega) htv' hw_eq
        · have hne : 3 * j + 2 ≠ tStar j := by omega
          have htv' : τ (occVar φ (3 * j + 2)) = false := by
            cases hb : τ (occVar φ (3 * j + 2))
            · rfl
            · exact absurd ((hspec j hj).2.2.2.2.2.2.2.2.2.2.2.2.1 (3 * j + 2) (by omega) hb) hne
          exact hfirst_wT (3 * j + 2) (by omega) htv' hw_eq
      · -- cF1 j: matched to 6 * f1Star j + 1
        have hMm : (M m).val = 6 * f1Star j + 1 := by
          change fwd m.val = _; rw [hmj, hfwd_cl j 1 (by decide)]; simp
        rw [hMm] at hmpref
        simp only [clauseMen, List.getElem_cons_succ, List.getElem_cons_zero,
          ManPref.strictPrefers_strict_iff, List.mem_cons, List.not_mem_nil, or_false] at hmpref
        rcases hmpref with ⟨hw_mem, _, hidx⟩
        have hw_ne : w.val ≠ 6 * f1Star j + 1 :=
          fun heq => by rw [heq] at hidx; exact lt_irrefl _ hidx
        have hw_lt : w.val < 6 * f1Star j + 1 := by
          have hf1m : f1Star j = 3 * j ∨ f1Star j = 3 * j + 1 ∨ f1Star j = 3 * j + 2 := by omega
          rcases hw_mem with hw_eq | hw_eq | hw_eq <;>
            rcases hf1m with h1 | h1 | h1 <;>
            rw [hw_eq, h1] at hidx <;>
            simp [List.idxOf_cons_self, List.idxOf_cons_ne] at hidx <;>
            omega
        have ho_eq : w.val / 6 = tStar j := by
          rcases hw_mem with hw_eq | hw_eq | hw_eq
          · have : 3 * j < f1Star j := by omega
            have : tStar j = 3 * j := by omega
            omega
          · have : 3 * j + 1 < f1Star j := by omega
            have : tStar j = 3 * j + 1 := by omega
            omega
          · omega
        have hw_form : w.val = 6 * tStar j + 1 := by
          rcases hw_mem with hw_eq | hw_eq | hw_eq <;> omega
        exact hfirst_wF (tStar j) (by omega) hbt hw_form
      · -- cF2 j: matched to 6 * f2Star j + 1
        have hMm : (M m).val = 6 * f2Star j + 1 := by
          change fwd m.val = _; rw [hmj, hfwd_cl j 2 (by decide)]; simp
        rw [hMm] at hmpref
        simp only [clauseMen, List.getElem_cons_succ, List.getElem_cons_zero,
          ManPref.strictPrefers_strict_iff, List.mem_cons, List.not_mem_nil, or_false] at hmpref
        rcases hmpref with ⟨hw_mem, _, hidx⟩
        have hw_ne : w.val ≠ 6 * f2Star j + 1 :=
          fun heq => by rw [heq] at hidx; exact lt_irrefl _ hidx
        set ow := w.val / 6
        have how_div : ow / 3 = j := by
          rcases hw_mem with hw_eq | hw_eq | hw_eq <;> omega
        have hw_form : w.val = 6 * ow + 1 := by
          rcases hw_mem with hw_eq | hw_eq | hw_eq <;> omega
        have how_lt : ow < 3 * K := by omega
        by_cases htow : ow = tStar j
        · rw [htow] at hw_form
          exact hfirst_wF (tStar j) (by omega) hbt hw_form
        · have how_f1 : ow = f1Star j := by omega
          rw [how_f1] at hw_form how_lt
          have hwp' : (satToCSMTICore φ).womanPref.getD w.val [] =
              [5 * f1Star j + 1, 15 * K + 3 * j + 1, 15 * K + 3 * j + 2] := by
            rw [hw_form, womanPref_getD_occ φ how_lt (by decide)]
            change [5 * f1Star j + 1, 15 * K + 3 * (f1Star j / 3) + 1,
              15 * K + 3 * (f1Star j / 3) + 2] = _
            rw [hf1d]
          have hm'eq : m'.val = 15 * K + 3 * j + 1 := by
            rw [hm'val, hw_form, hbwd_occ _ 1 (by decide), hbf1, hf1d]
            simp
          rcases hwp with ⟨_, _, hidxw⟩
          rw [hwp', hm'eq, hmj] at hidxw
          have hne1 : 5 * f1Star j + 1 ≠ 15 * K + 3 * j + 2 := by omega
          have hne2 : 5 * f1Star j + 1 ≠ 15 * K + 3 * j + 1 := by omega
          have hne3 : 15 * K + 3 * j + 1 ≠ 15 * K + 3 * j + 2 := by omega
          simp only [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
            List.idxOf_cons_ne _ hne3, List.idxOf_cons_self] at hidxw
          omega

/-! ### Backward Direction: Complete Stable Matching Implies Exact-1 Satisfiability -/

/-- Backward soundness: if `satToCSMTICore φ` has a complete stable matching and `φ` passes the
positive exact-3 syntax check, then `φ ∈ OneSAT`. -/
theorem satToCSMTICore_backward (φ : CNF ℕ)
    (hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true)
    (hmatch : (satToCSMTICore φ).HasCompleteStableMatching) :
    φ ∈ OneSAT := by
  set K := φ.length
  obtain ⟨hexact, hpos, _⟩ := (PositiveOneInExactThreeSATThree.syntaxCheck_iff φ).1 hsyn
  obtain ⟨M, hbij, hacc, hstab⟩ := hmatch
  have hvalid := satToCSMTICore_isValid φ
  -- Helper: every woman w is matched to some man in her preference list
  have hpartner : ∀ w : Fin (satToCSMTICore φ).num,
      ∃ m : Fin (satToCSMTICore φ).num,
        M m = w ∧ m.val ∈ (satToCSMTICore φ).womanPref.getD w.val [] := by
    intro w
    obtain ⟨m, hm⟩ := hbij.2 w
    refine ⟨m, hm, (hvalid.mutual_accept m.val m.isLt w.val w.isLt).1 ?_⟩
    rw [← hm]; exact hacc m
  let b : ℕ → Bool := fun o =>
    if ho : o < 3 * K then decide ((M ⟨5 * o, by change 5 * o < 18 * K; omega⟩).val = 6 * o + 2)
    else false
  -- Key gadget lemma 1: if b o = false, then e2 o is matched to bad o (6 * o + 5)
  have he2_bad : ∀ o (ho : o < 3 * K), b o = false →
      (M ⟨5 * o + 3, by change 5 * o + 3 < 18 * K; omega⟩).val = 6 * o + 5 := by
    intro o ho hbo
    have hbo' : (M ⟨5 * o, by change 5 * o < 18 * K; omega⟩).val ≠ 6 * o + 2 := by
      simpa [b, ho] using hbo
    -- buf o (6 * o + 2) is matched to someone in [5*o, 5*o+2, 5*o+1]
    let wbuf : Fin (satToCSMTICore φ).num := ⟨6 * o + 2, by change 6 * o + 2 < 18 * K; omega⟩
    let wbad : Fin (satToCSMTICore φ).num := ⟨6 * o + 5, by change 6 * o + 5 < 18 * K; omega⟩
    obtain ⟨mbuf, hmbuf_eq, hmbuf_mem⟩ := hpartner wbuf
    rw [womanPref_getD_occ φ ho (by decide)] at hmbuf_mem
    simp only [occWomen, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hmbuf_mem
    obtain ⟨mbad, hmbad_eq, hmbad_mem⟩ := hpartner wbad
    rw [womanPref_getD_occ φ ho (by decide)] at hmbad_mem
    simp only [occWomen, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hmbad_mem
    rcases hmbad_mem with hbad_e1 | hbad_e2
    · -- Contradiction if e1 o is matched to bad o!
      exfalso
      have he1_bad : M ⟨5 * o + 2, by change 5 * o + 2 < 18 * K; omega⟩ = wbad := by
        have : (⟨5 * o + 2, by change 5 * o + 2 < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) =
            mbad := Fin.ext hbad_e1.symm
        rw [this, hmbad_eq]
      rcases hmbuf_mem with hbuf_p1 | hbuf_e1 | hbuf_p2
      · have : (⟨5 * o, by change 5 * o < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) = mbuf :=
          Fin.ext hbuf_p1.symm
        rw [this, hmbuf_eq] at hbo'
        exact hbo' rfl
      · have : (⟨5 * o + 2, by change 5 * o + 2 < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) =
            mbuf := Fin.ext hbuf_e1.symm
        rw [this, hmbuf_eq] at he1_bad
        have := congrArg Fin.val he1_bad
        change 6 * o + 2 = 6 * o + 5 at this; omega
      · -- mbuf = p2 o (5 * o + 1), so (e1 o, buf o) blocks!
        let me1 : Fin (satToCSMTICore φ).num := ⟨5 * o + 2, by change 5 * o + 2 < 18 * K; omega⟩
        have hme1_pref : ((satToCSMTICore φ).manPref.getD me1.val default).StrictPrefers
            wbuf.val (M me1).val := by
          have hme1_eq : (M me1).val = 6 * o + 5 := congrArg Fin.val he1_bad
          rw [hme1_eq, show me1.val = 5 * o + 2 from rfl, manPref_getD_occ φ ho (by decide)]
          simp only [occMen, List.getElem_cons_succ, List.getElem_cons_zero,
            ManPref.strictPrefers_strict_iff, wbuf]
          refine ⟨by simp, by simp, ?_⟩
          have hne1 : 6 * o + 3 ≠ 6 * o + 2 := by omega
          have hne2 : 6 * o + 3 ≠ 6 * o + 5 := by omega
          have hne3 : 6 * o + 2 ≠ 6 * o + 5 := by omega
          simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
            List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
        have hwbuf_pref : (satToCSMTICore φ).WomanPrefers wbuf.val me1.val mbuf.val := by
          rw [RawCSMTI.womanPrefers_iff]
          rw [show wbuf.val = 6 * o + 2 from rfl, womanPref_getD_occ φ ho (by decide), hbuf_p2]
          simp only [occWomen, List.getElem_cons_succ, List.getElem_cons_zero, me1]
          refine ⟨by simp, by simp, ?_⟩
          have hne1 : 5 * o ≠ 5 * o + 2 := by omega
          have hne2 : 5 * o ≠ 5 * o + 1 := by omega
          have hne3 : 5 * o + 2 ≠ 5 * o + 1 := by omega
          simp [List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
            List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
        have hwbuf_acc : wbuf.val ∈ ((satToCSMTICore φ).manPref.getD me1.val default).women := by
          rw [show me1.val = 5 * o + 2 from rfl, manPref_getD_occ φ ho (by decide)]
          simp [occMen, wbuf]
        exact hstab me1 wbuf hwbuf_acc hme1_pref mbuf hmbuf_eq hwbuf_pref
    · have : (⟨5 * o + 3, by change 5 * o + 3 < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) =
          mbad := Fin.ext hbad_e2.symm
      rw [this, hmbad_eq]
  -- Key gadget lemma 2: b (nextOcc φ o) = true → b o = true
  have hb_step : ∀ o (ho : o < 3 * K), b (nextOcc φ o) = true → b o = true := by
    intro o ho hnext
    by_contra hnot
    have hbo : b o = false := Bool.eq_false_iff.2 hnot
    have he2 := he2_bad o ho hbo
    set o' := nextOcc φ o
    have ho' : o' < 3 * K := nextOcc_lt φ ho
    have hp1' : (M ⟨5 * o', by change 5 * o' < 18 * K; omega⟩).val = 6 * o' + 2 := by
      simpa [b, ho'] using hnext
    let wwT : Fin (satToCSMTICore φ).num := ⟨6 * o', by change 6 * o' < 18 * K; omega⟩
    obtain ⟨mwT, hmwT_eq, hmwT_mem⟩ := hpartner wwT
    have hzero : 6 * o' = 6 * o' + 0 := by omega
    rw [show wwT.val = 6 * o' from rfl, hzero, womanPref_getD_occ φ ho' (by decide)] at hmwT_mem
    simp only [occWomen, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hmwT_mem
    have hprev : prevOcc φ o' = o := prevOcc_nextOcc φ ho
    rw [hprev] at hmwT_mem
    rcases hmwT_mem with hp1_eq | he2_eq | hcT_eq
    · have : (⟨5 * o', by change 5 * o' < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) = mwT :=
        Fin.ext hp1_eq.symm
      rw [this, hmwT_eq] at hp1'; change 6 * o' = 6 * o' + 2 at hp1'; omega
    · have : (⟨5 * o + 3, by change 5 * o + 3 < 18 * K; omega⟩ : Fin (satToCSMTICore φ).num) =
          mwT := Fin.ext he2_eq.symm
      rw [this, hmwT_eq] at he2; change 6 * o' = 6 * o + 5 at he2; omega
    · -- mwT = cT (o' / 3), so (e2 o, wT o') blocks!
      let me2 : Fin (satToCSMTICore φ).num := ⟨5 * o + 3, by change 5 * o + 3 < 18 * K; omega⟩
      have hme2_acc : wwT.val ∈ ((satToCSMTICore φ).manPref.getD me2.val default).women := by
        rw [show me2.val = 5 * o + 3 from rfl, manPref_getD_occ φ ho (by decide)]
        simp [occMen, wwT, o']
      have hme2_pref : ((satToCSMTICore φ).manPref.getD me2.val default).StrictPrefers
          wwT.val (M me2).val := by
        rw [show me2.val = 5 * o + 3 from rfl, manPref_getD_occ φ ho (by decide), he2]
        simp only [occMen, List.getElem_cons_succ, List.getElem_cons_zero,
          ManPref.strictPrefers_strict_iff, wwT, o']
        refine ⟨by simp, by simp, ?_⟩
        have hne1 : 6 * o + 4 ≠ 6 * o' := by omega
        have hne2 : 6 * o + 4 ≠ 6 * o + 5 := by omega
        have hne3 : 6 * o' ≠ 6 * o + 5 := by omega
        simp [o', List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
          List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
      have hwwT_pref : (satToCSMTICore φ).WomanPrefers wwT.val me2.val mwT.val := by
        have hlist : (satToCSMTICore φ).womanPref.getD wwT.val [] =
            [5 * o', 5 * o + 3, 15 * φ.length + 3 * (o' / 3)] := by
          rw [show wwT.val = 6 * o' from rfl, hzero, womanPref_getD_occ φ ho' (by decide)]
          change [5 * o', 5 * prevOcc φ o' + 3, 15 * φ.length + 3 * (o' / 3)] = _
          rw [hprev]
        change me2.val ∈ (satToCSMTICore φ).womanPref.getD wwT.val [] ∧
          mwT.val ∈ (satToCSMTICore φ).womanPref.getD wwT.val [] ∧
          ((satToCSMTICore φ).womanPref.getD wwT.val []).idxOf me2.val <
            ((satToCSMTICore φ).womanPref.getD wwT.val []).idxOf mwT.val
        rw [hlist, hcT_eq]
        refine ⟨by simp [me2], by simp, ?_⟩
        have hne1 : 5 * o' ≠ 5 * o + 3 := by omega
        have hne2 : 5 * o' ≠ 15 * φ.length + 3 * (o' / 3) := by omega
        have hne3 : 5 * o + 3 ≠ 15 * φ.length + 3 * (o' / 3) := by omega
        simp [me2, List.idxOf_cons_ne _ hne1, List.idxOf_cons_ne _ hne2,
          List.idxOf_cons_ne _ hne3, List.idxOf_cons_self]
      exact hstab me2 wwT hme2_acc hme2_pref mwT hmwT_eq hwwT_pref
  -- Iterating hb_step around sameVarOccs shows b is constant on every variable's occurrences
  have hb_iter : ∀ t o, o < 3 * K → b ((nextOcc φ)^[t] o) = true → b o = true := by
    intro t
    induction t with
    | zero => intro _ _ h; exact h
    | succ t ih =>
      intro o ho h
      rw [Function.iterate_succ_apply] at h
      exact hb_step o ho (ih (nextOcc φ o) (nextOcc_lt φ ho) h)
  have hb_const : ∀ o₁ o₂, o₁ < 3 * K → o₂ < 3 * K →
      occVar φ o₁ = occVar φ o₂ → b o₁ = b o₂ := by
    intro o₁ o₂ ho₁ ho₂ hvar
    have hreach : ∀ a₁ a₂, a₁ < 3 * K → a₂ < 3 * K →
        occVar φ a₁ = occVar φ a₂ → b a₂ = true → b a₁ = true := by
      intro a₁ a₂ ha₁ ha₂ hva hba₂
      set L := sameVarOccs φ a₁
      have hm1 : a₁ ∈ L := self_mem_sameVarOccs φ ha₁
      have hm2 : a₂ ∈ L := (mem_sameVarOccs_iff φ a₁ a₂).2 ⟨ha₂, hva.symm⟩
      have hi1 : L.idxOf a₁ < L.length := List.idxOf_lt_length_of_mem hm1
      have hi2 : L.idxOf a₂ < L.length := List.idxOf_lt_length_of_mem hm2
      set t := (L.idxOf a₂ + L.length - L.idxOf a₁) % L.length
      have hit := iterate_nextOcc_getElem φ (L.idxOf a₁) t hi1
      rw [List.getElem_idxOf hi1] at hit
      have hmod : (L.idxOf a₁ + t) % L.length = L.idxOf a₂ := by
        dsimp [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : L.idxOf a₁ + (L.idxOf a₂ + L.length - L.idxOf a₁) =
            L.idxOf a₂ + L.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
      have heq_a2 : (nextOcc φ)^[t] a₁ = a₂ := by
        rw [hit]
        change L[(L.idxOf a₁ + t) % L.length]'_ = a₂
        simp only [hmod]
        exact List.getElem_idxOf hi2
      rw [← heq_a2] at hba₂
      exact hb_iter t a₁ ha₁ hba₂
    cases h1 : b o₁ <;> cases h2 : b o₂
    · rfl
    · exact absurd (hreach o₁ o₂ ho₁ ho₂ hvar h2) (by rw [h1]; decide)
    · exact absurd (hreach o₂ o₁ ho₂ ho₁ hvar.symm h1) (by rw [h2]; decide)
    · rfl
  -- Define variable assignment τ from b
  let τ : ℕ → Bool := fun v =>
    match (List.range (3 * K)).find? (fun o => occVar φ o == v) with
    | some o => b o
    | none => false
  have hτ_occ : ∀ o < 3 * K, τ (occVar φ o) = b o := by
    intro o ho
    dsimp only [τ]
    cases hfind : (List.range (3 * K)).find? (fun o' => occVar φ o' == occVar φ o) with
    | none =>
      exfalso
      have hnot := List.find?_eq_none.1 hfind o (List.mem_range.2 ho)
      simp at hnot
    | some o' =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      exact hb_const o' o (List.mem_range.1 hmem) ho (beq_iff_eq.1 hpred)
  -- Show every clause j has exact-1 true literal under τ
  refine ⟨τ, (CNF.evalOne_eq_true_iff τ φ).2 fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hclen : (φ[j]'hj).length = 3 := (hexact _ hc).1
  have hpos_all : ∀ l ∈ φ[j]'hj, l.2 = true := (OneSAT.positiveCheck_iff φ).1 hpos _ hc
  have hev : ∀ r (hr : r < 3),
      Literal.eval τ ((φ[j]'hj)[r]'(by omega)) = b (3 * j + r) := by
    intro r hr
    have hocc : occVar φ (3 * j + r) = ((φ[j]'hj)[r]'(by omega)).1 := by
      dsimp only [occVar]
      have hdiv : (3 * j + r) / 3 = j := by omega
      have hmod : (3 * j + r) % 3 = r := by omega
      rw [hdiv, hmod]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        List.getElem?_eq_getElem (by omega : r < (φ[j]'hj).length)]
    have hp : ((φ[j]'hj)[r]'(by omega)).2 = true := hpos_all _ (List.getElem_mem _)
    rw [← hτ_occ (3 * j + r) (by omega), hocc]
    simp [Literal.eval, hp]
  -- cT j is matched to 6 * o_T where o_T ∈ {3*j, 3*j+1, 3*j+2} → b o_T = true
  have hb_true_of_wT : ∀ o (ho : o < 3 * K),
      (M ⟨15 * K + 3 * j, by change 15 * K + 3 * j < 18 * K; omega⟩).val = 6 * o →
      b o = true := by
    intro o ho hMcT
    have hp1_acc := hacc ⟨5 * o, by change 5 * o < 18 * K; omega⟩
    have hzero : 5 * o = 5 * o + 0 := by omega
    rw [show (⟨5 * o, _⟩ : Fin (satToCSMTICore φ).num).val = 5 * o + 0 from hzero,
      manPref_getD_occ φ ho (by decide)] at hp1_acc
    simp only [occMen, List.getElem_cons_zero, ManPref.women_tied, List.mem_cons, List.not_mem_nil,
      or_false] at hp1_acc
    have hne : (M ⟨5 * o, by change 5 * o < 18 * K; omega⟩).val ≠ 6 * o := by
      intro heq
      have hfin := hbij.1 (Fin.ext (heq.trans hMcT.symm))
      have hval : 5 * o = 15 * K + 3 * j := congrArg Fin.val hfin
      omega
    have hbuf : (M ⟨5 * o, by change 5 * o < 18 * K; omega⟩).val = 6 * o + 2 := by
      rcases hp1_acc with h | h
      · exact absurd h hne
      · exact h
    simp [b, ho, hbuf]
  -- cF1 j / cF2 j matched to 6 * o + 1 → b o = false
  have hb_false_of_wF : ∀ (rF : ℕ) (hrF : rF = 1 ∨ rF = 2) (o : ℕ) (ho : o < 3 * K),
      (M ⟨15 * K + 3 * j + rF, by change 15 * K + 3 * j + rF < 18 * K; omega⟩).val = 6 * o + 1 →
      b o = false := by
    intro rF hrF o ho hMcF
    have hp2_acc := hacc ⟨5 * o + 1, by change 5 * o + 1 < 18 * K; omega⟩
    rw [show (⟨5 * o + 1, _⟩ : Fin (satToCSMTICore φ).num).val = 5 * o + 1 from rfl,
      manPref_getD_occ φ ho (by decide)] at hp2_acc
    simp only [occMen, List.getElem_cons_succ, List.getElem_cons_zero, ManPref.women_tied,
      List.mem_cons, List.not_mem_nil, or_false] at hp2_acc
    have hne_wF : (M ⟨5 * o + 1, by change 5 * o + 1 < 18 * K; omega⟩).val ≠ 6 * o + 1 := by
      intro heq
      have hfin := hbij.1 (Fin.ext (heq.trans hMcF.symm))
      have hval : 5 * o + 1 = 15 * K + 3 * j + rF := congrArg Fin.val hfin
      omega
    have hp2_buf : (M ⟨5 * o + 1, by change 5 * o + 1 < 18 * K; omega⟩).val = 6 * o + 2 := by
      rcases hp2_acc with h | h
      · exact absurd h hne_wF
      · exact h
    have hp1_ne : (M ⟨5 * o, by change 5 * o < 18 * K; omega⟩).val ≠ 6 * o + 2 := by
      intro heq
      have hfin := hbij.1 (Fin.ext (heq.trans hp2_buf.symm))
      have hval : 5 * o = 5 * o + 1 := congrArg Fin.val hfin
      omega
    simp [b, ho, hp1_ne]
  have hcT_acc := hacc ⟨15 * K + 3 * j, by change 15 * K + 3 * j < 18 * K; omega⟩
  have hcF1_acc := hacc ⟨15 * K + 3 * j + 1, by change 15 * K + 3 * j + 1 < 18 * K; omega⟩
  have hcF2_acc := hacc ⟨15 * K + 3 * j + 2, by change 15 * K + 3 * j + 2 < 18 * K; omega⟩
  have hzero_c : 15 * K + 3 * j = 15 * K + 3 * j + 0 := by omega
  rw [show (⟨15 * K + 3 * j, _⟩ : Fin (satToCSMTICore φ).num).val = 15 * K + 3 * j + 0 from hzero_c,
    manPref_getD_clause φ hj (by decide)] at hcT_acc
  rw [show (⟨15 * K + 3 * j + 1, _⟩ : Fin (satToCSMTICore φ).num).val = 15 * K + 3 * j + 1 from rfl,
    manPref_getD_clause φ hj (by decide)] at hcF1_acc
  rw [show (⟨15 * K + 3 * j + 2, _⟩ : Fin (satToCSMTICore φ).num).val = 15 * K + 3 * j + 2 from rfl,
    manPref_getD_clause φ hj (by decide)] at hcF2_acc
  simp only [clauseMen, List.getElem_cons_zero, List.getElem_cons_succ, ManPref.women_strict,
    List.mem_cons, List.not_mem_nil, or_false] at hcT_acc hcF1_acc hcF2_acc
  have hcF_ne : (M ⟨15 * K + 3 * j + 1, by change 15 * K + 3 * j + 1 < 18 * K; omega⟩).val ≠
      (M ⟨15 * K + 3 * j + 2, by change 15 * K + 3 * j + 2 < 18 * K; omega⟩).val := by
    intro heq
    have hfin := hbij.1 (Fin.ext heq)
    have hval : 15 * K + 3 * j + 1 = 15 * K + 3 * j + 2 := congrArg Fin.val hfin
    omega
  have hAtLeastOneTrue : b (3 * j) = true ∨ b (3 * j + 1) = true ∨ b (3 * j + 2) = true := by
    rcases hcT_acc with h | h | h
    · exact Or.inl (hb_true_of_wT (3 * j) (by omega) h)
    · exact Or.inr (Or.inl (hb_true_of_wT (3 * j + 1) (by omega) h))
    · exact Or.inr (Or.inr (hb_true_of_wT (3 * j + 2) (by omega) h))
  have hAtLeastTwoFalse :
      (b (3 * j) = false ∧ b (3 * j + 1) = false) ∨
      (b (3 * j) = false ∧ b (3 * j + 2) = false) ∨
      (b (3 * j + 1) = false ∧ b (3 * j + 2) = false) := by
    rcases hcF1_acc with h1 | h1 | h1 <;> rcases hcF2_acc with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hcF_ne
    · exact Or.inl ⟨hb_false_of_wF 1 (Or.inl rfl) (3 * j) (by omega) h1,
        hb_false_of_wF 2 (Or.inr rfl) (3 * j + 1) (by omega) h2⟩
    · exact Or.inr (Or.inl ⟨hb_false_of_wF 1 (Or.inl rfl) (3 * j) (by omega) h1,
        hb_false_of_wF 2 (Or.inr rfl) (3 * j + 2) (by omega) h2⟩)
    · exact Or.inl ⟨hb_false_of_wF 2 (Or.inr rfl) (3 * j) (by omega) h2,
        hb_false_of_wF 1 (Or.inl rfl) (3 * j + 1) (by omega) h1⟩
    · exact absurd (h1.trans h2.symm) hcF_ne
    · exact Or.inr (Or.inr ⟨hb_false_of_wF 1 (Or.inl rfl) (3 * j + 1) (by omega) h1,
        hb_false_of_wF 2 (Or.inr rfl) (3 * j + 2) (by omega) h2⟩)
    · exact Or.inr (Or.inl ⟨hb_false_of_wF 2 (Or.inr rfl) (3 * j) (by omega) h2,
        hb_false_of_wF 1 (Or.inl rfl) (3 * j + 2) (by omega) h1⟩)
    · exact Or.inr (Or.inr ⟨hb_false_of_wF 2 (Or.inr rfl) (3 * j + 1) (by omega) h2,
        hb_false_of_wF 1 (Or.inl rfl) (3 * j + 2) (by omega) h1⟩)
    · exact absurd (h1.trans h2.symm) hcF_ne
  rw [Clause.evalOne_eq_true_iff, list_eq_three (φ[j]'hj) hclen]
  simp only [List.countP_cons, List.countP_nil, hev 0 (by omega), hev 1 (by omega),
    hev 2 (by omega), Nat.add_zero]
  cases hb0 : b (3 * j) <;> cases hb1 : b (3 * j + 1) <;> cases hb2 : b (3 * j + 2) <;>
    simp only [hb0, hb1, hb2, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, or_self,
      and_self, and_false, false_and, or_false, false_or] at hAtLeastOneTrue hAtLeastTwoFalse ⊢

/-- Exact membership equivalence for the total reduction `satToCSMTI`. -/
theorem satToCSMTI_mem_iff (φ : CNF ℕ) :
    φ ∈ PositiveOneInExactThreeSATThree ↔ satToCSMTI φ ∈ CSMTILanguage := by
  rw [PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck, satToCSMTI]
  by_cases hsyn : PositiveOneInExactThreeSATThree.syntaxCheck φ = true
  · simp only [hsyn, ↓reduceIte, true_and, mem_csmtiLanguage_iff]
    exact ⟨fun h => ⟨satToCSMTICore_isValid φ, satToCSMTICore_forward φ hsyn h⟩,
      fun ⟨_, h⟩ => satToCSMTICore_backward φ hsyn h⟩
  · have hfalse : PositiveOneInExactThreeSATThree.syntaxCheck φ = false :=
      Bool.eq_false_iff.2 hsyn
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte, false_and, false_iff]
    exact csmtiNoInstance_not_mem

/-! ### Polynomial-Time Computability and Unconditional NP-Hardness -/

private theorem computableInPolyTime_occVar :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => occVar p.1 p.2)
      (encPair encCNF encUnary) encNat := by
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) (encPair encCNF encUnary) encCNF :=
    ComputableInPolyTime.fst encCNF encUnary
  have ho : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
    computableInPolyTime_toNat (ComputableInPolyTime.snd encCNF encUnary)
  have hdiv : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 / 3)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.binary_div.comp (ho.prod (ComputableInPolyTime.const 3))
  have hmod : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 % 3)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.binary_mod.comp (ho.prod (ComputableInPolyTime.const 3))
  have hcl : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD (p.2 / 3) [])
      (encPair encCNF encUnary) (encClause encNat) :=
    computableInPolyTime_listGetD_nat [] hφ hdiv
  have hlit : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => (p.1.getD (p.2 / 3) []).getD (p.2 % 3) (0, true))
      (encPair encCNF encUnary) (encPair encNat encBool) :=
    computableInPolyTime_listGetD_nat (0, true) hcl hmod
  exact (ComputableInPolyTime.fst encNat encBool).comp hlit

private theorem computableInPolyTime_sameVarOccs :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => sameVarOccs p.1 p.2)
      (encPair encCNF encUnary) (encList encUnary) := by
  have hφ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) (encPair encCNF encUnary) encCNF :=
    ComputableInPolyTime.fst encCNF encUnary
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 3 * p.1.length)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const 3) ((ComputableInPolyTime.length_list _).comp hφ)
  have hrange : ComputableInPolyTime (fun p : CNF ℕ × ℕ => List.range (3 * p.1.length))
      (encPair encCNF encUnary) (encList encUnary) :=
    computableInPolyTime_range_unary hlen
  have htest : ComputableInPolyTime
      (fun q : (CNF ℕ × ℕ) × ℕ => occVar q.1.1 q.2 == occVar q.1.1 q.1.2)
      (encPair (encPair encCNF encUnary) encUnary) encBool := by
    have hq1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1)
        (encPair (encPair encCNF encUnary) encUnary) (encPair encCNF encUnary) :=
      ComputableInPolyTime.fst _ _
    have hq2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.2)
        (encPair (encPair encCNF encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hqφ : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1)
        (encPair (encPair encCNF encUnary) encUnary) encCNF :=
      (ComputableInPolyTime.fst encCNF encUnary).comp hq1
    exact ComputableInPolyTime.beq
      (computableInPolyTime_occVar.comp (hqφ.prod hq2))
      (computableInPolyTime_occVar.comp hq1)
  exact ComputableInPolyTime.filterWithInput hrange htest

private theorem computableInPolyTime_nextOcc :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => nextOcc p.1 p.2)
      (encPair encCNF encUnary) encNat := by
  have hL := computableInPolyTime_sameVarOccs
  have ho := ComputableInPolyTime.snd encCNF encUnary
  have hi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (sameVarOccs p.1 p.2).idxOf p.2)
      (encPair encCNF encUnary) encUnary :=
    computableInPolyTime_idxOf_unary hL ho
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (sameVarOccs p.1 p.2).length)
      (encPair encCNF encUnary) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hL
  have hi1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (sameVarOccs p.1 p.2).idxOf p.2 + 1)
      (encPair encCNF encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  have hcond : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        decide ((sameVarOccs p.1 p.2).idxOf p.2 + 1 < (sameVarOccs p.1 p.2).length))
      (encPair encCNF encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hi1 hlen
  have hidx : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        if (sameVarOccs p.1 p.2).idxOf p.2 + 1 < (sameVarOccs p.1 p.2).length
        then (sameVarOccs p.1 p.2).idxOf p.2 + 1 else 0)
      (encPair encCNF encUnary) encUnary := by
    simpa only [decide_eq_true_eq] using hcond.ite' hi1 (ComputableInPolyTime.const 0)
  exact computableInPolyTime_toNat (ComputableInPolyTime.listGetDWithInput hL hidx 0)

private theorem computableInPolyTime_prevOcc :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => prevOcc p.1 p.2)
      (encPair encCNF encUnary) encNat := by
  have hL := computableInPolyTime_sameVarOccs
  have ho := ComputableInPolyTime.snd encCNF encUnary
  have hi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (sameVarOccs p.1 p.2).idxOf p.2)
      (encPair encCNF encUnary) encUnary :=
    computableInPolyTime_idxOf_unary hL ho
  have hlen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => (sameVarOccs p.1 p.2).length)
      (encPair encCNF encUnary) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hL
  have hcond : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ => decide (0 < (sameVarOccs p.1 p.2).idxOf p.2))
      (encPair encCNF encUnary) encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hi
  have hidx : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        if 0 < (sameVarOccs p.1 p.2).idxOf p.2
        then (sameVarOccs p.1 p.2).idxOf p.2 - 1
        else (sameVarOccs p.1 p.2).length - 1)
      (encPair encCNF encUnary) encUnary := by
    simpa only [decide_eq_true_eq] using
      hcond.ite'
        (ComputableInPolyTime.unary_sub' hi (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1))
  exact computableInPolyTime_toNat (ComputableInPolyTime.listGetDWithInput hL hidx 0)

private theorem computableInPolyTime_mulConst {α : Type} {encIn : α ↪ List Bool} (c : ℕ)
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => c * f x) encIn encNat :=
  ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const c).prod hf)

private theorem computableInPolyTime_addConst {α : Type} {encIn : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) (c : ℕ) :
    ComputableInPolyTime (fun x => f x + c) encIn encNat :=
  ComputableInPolyTime.binary_add.comp (hf.prod (ComputableInPolyTime.const c))

private theorem computableInPolyTime_satToCSMTICore :
    ComputableInPolyTime satToCSMTICore encCNF encRawCSMTI := by
  have hlenU : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list _
  have hlenB : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encNat :=
    computableInPolyTime_toNat hlenU
  have h3lenU : ComputableInPolyTime (fun φ : CNF ℕ => 3 * φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hlenU
  have hnum : ComputableInPolyTime (fun φ : CNF ℕ => 18 * φ.length) encCNF encNat :=
    computableInPolyTime_mulConst 18 hlenB
  have hoccMen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => occMen p.1 p.2)
      (encPair encCNF encUnary) (encList encManPref) := by
    have ho : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
      computableInPolyTime_toNat (ComputableInPolyTime.snd encCNF encUnary)
    have h6o := computableInPolyTime_mulConst 6 ho
    have h6n := computableInPolyTime_mulConst 6 computableInPolyTime_nextOcc
    exact computableInPolyTime_list5
      (computableInPolyTime_manPref_tied h6o (computableInPolyTime_addConst h6o 2))
      (computableInPolyTime_manPref_tied (computableInPolyTime_addConst h6o 1)
        (computableInPolyTime_addConst h6o 2))
      (computableInPolyTime_manPref_strict (computableInPolyTime_addConst h6o 3)
        (computableInPolyTime_addConst h6o 2) (computableInPolyTime_addConst h6o 5))
      (computableInPolyTime_manPref_strict (computableInPolyTime_addConst h6o 4)
        h6n (computableInPolyTime_addConst h6o 5))
      (computableInPolyTime_manPref_tied (computableInPolyTime_addConst h6o 3)
        (computableInPolyTime_addConst h6o 4))
  have hclauseMen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => clauseMen p.2)
      (encPair encCNF encUnary) (encList encManPref) := by
    have hj : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
      computableInPolyTime_toNat (ComputableInPolyTime.snd encCNF encUnary)
    have h3j := computableInPolyTime_mulConst 3 hj
    have hw0 := computableInPolyTime_mulConst 6 h3j
    have hw1 := computableInPolyTime_mulConst 6 (computableInPolyTime_addConst h3j 1)
    have hw2 := computableInPolyTime_mulConst 6 (computableInPolyTime_addConst h3j 2)
    exact computableInPolyTime_list3
      (computableInPolyTime_manPref_strict hw0 hw1 hw2)
      (computableInPolyTime_manPref_strict (computableInPolyTime_addConst hw0 1)
        (computableInPolyTime_addConst hw1 1) (computableInPolyTime_addConst hw2 1))
      (computableInPolyTime_manPref_strict (computableInPolyTime_addConst hw0 1)
        (computableInPolyTime_addConst hw1 1) (computableInPolyTime_addConst hw2 1))
  have hmp : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (List.range (3 * φ.length)).flatMap (occMen φ) ++ (List.range φ.length).flatMap clauseMen)
      encCNF (encList encManPref) :=
    (ComputableInPolyTime.listAppend encManPref).comp
      ((ComputableInPolyTime.flatMapWithInput (computableInPolyTime_range_unary h3lenU)
          hoccMen).prod
        (ComputableInPolyTime.flatMapWithInput (computableInPolyTime_range_unary hlenU)
          hclauseMen))
  have hoccWomen : ComputableInPolyTime (fun p : CNF ℕ × ℕ => occWomen p.1 p.2)
      (encPair encCNF encUnary) (encList (encList encNat)) := by
    have hφ : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1) (encPair encCNF encUnary) encCNF :=
      ComputableInPolyTime.fst encCNF encUnary
    have hK : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.length)
        (encPair encCNF encUnary) encNat := hlenB.comp hφ
    have ho : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2) (encPair encCNF encUnary) encNat :=
      computableInPolyTime_toNat (ComputableInPolyTime.snd encCNF encUnary)
    have h5o := computableInPolyTime_mulConst 5 ho
    have h5p := computableInPolyTime_mulConst 5 computableInPolyTime_prevOcc
    have hj : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2 / 3)
        (encPair encCNF encUnary) encNat :=
      ComputableInPolyTime.binary_div.comp (ho.prod (ComputableInPolyTime.const 3))
    have hcBase : ComputableInPolyTime (fun p : CNF ℕ × ℕ => 15 * p.1.length + 3 * (p.2 / 3))
        (encPair encCNF encUnary) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((computableInPolyTime_mulConst 15 hK).prod (computableInPolyTime_mulConst 3 hj))
    exact computableInPolyTime_list6
      (computableInPolyTime_list3 h5o (computableInPolyTime_addConst h5p 3) hcBase)
      (computableInPolyTime_list3 (computableInPolyTime_addConst h5o 1)
        (computableInPolyTime_addConst hcBase 1) (computableInPolyTime_addConst hcBase 2))
      (computableInPolyTime_list3 h5o (computableInPolyTime_addConst h5o 2)
        (computableInPolyTime_addConst h5o 1))
      (computableInPolyTime_list2 (computableInPolyTime_addConst h5o 4)
        (computableInPolyTime_addConst h5o 2))
      (computableInPolyTime_list2 (computableInPolyTime_addConst h5o 4)
        (computableInPolyTime_addConst h5o 3))
      (computableInPolyTime_list2 (computableInPolyTime_addConst h5o 2)
        (computableInPolyTime_addConst h5o 3))
  have hwp : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range (3 * φ.length)).flatMap (occWomen φ))
      encCNF (encList (encList encNat)) :=
    ComputableInPolyTime.flatMapWithInput (computableInPolyTime_range_unary h3lenU) hoccWomen
  exact computableInPolyTime_rawCSMTI_mk hnum hmp hwp

/-- The total reduction `satToCSMTI` is computable in polynomial time. -/
theorem computableInPolyTime_satToCSMTI :
    ComputableInPolyTime satToCSMTI encCNF encRawCSMTI := by
  unfold satToCSMTI
  exact PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.ite
    computableInPolyTime_satToCSMTICore (ComputableInPolyTime.const csmtiNoInstance)

/-- Polynomial-time many-one reduction from `PositiveOneInExactThreeSATThree` to `CSMTILanguage`. -/
theorem polyTimeReducible_sat_csmti :
    PolyTimeReducible encCNF encRawCSMTI PositiveOneInExactThreeSATThree CSMTILanguage :=
  ⟨satToCSMTI, computableInPolyTime_satToCSMTI, satToCSMTI_mem_iff⟩

/-- **Unconditional NP-hardness of `(3,3)-COM-SMTI`** (McDermid and Manlove 2010, cited at
`main.tex:314`): `CSMTILanguage` is NP-hard under `encRawCSMTI` under standard Lean axioms. -/
theorem csmti_npHard : NPHard encRawCSMTI CSMTILanguage :=
  PositiveOneInExactThreeSATThree_npHard.trans polyTimeReducible_sat_csmti

end Papers.arxiv_2506_03638
