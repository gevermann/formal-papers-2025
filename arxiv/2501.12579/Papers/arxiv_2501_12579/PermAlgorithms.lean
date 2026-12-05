module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.ReversibleCompile
public import Papers.arxiv_2501_12579.QuantumAlgorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Polynomial-Time Permutation, Lehmer, and Canonical-Conjugator Algorithms

This module implements and verifies the classical polynomial-time permutation algorithms needed
for Lemma 3 (`lemma:subset_state`, `main.tex:754-900`) of Bravyi–Gosset–Havlicek–Schatzki
(`arXiv:2501.12579`):

* Permutation list representation `permList g` (`List ℕ` of length `n` with entries `< n`) and
  polynomial-time inverse (`permInvList`), composition (`permMulList`), and conjugation
  (`permConjList`).
* Polynomial-time Lehmer bijection (`lehmerToPermList`, `permToLehmerList`, `lehmerEquivPerm`).
* Polynomial-time canonical conjugator (`canonConjList`, `canonicalConjugator`) implementing
  `Eq. mu_def` (`main.tex:859`) and satisfying `f * g * f⁻¹ = h` (`main.tex:866`) for every
  `h ∈ C_g`, together with the orbit–stabilizer bijection `C_g × E_g ≃ S_n` (`main.tex:786-789`).

## Main definitions

* `permList`, `permInvList`, `permMulList`, `permConjList`.
* `permToLehmerList`, `lehmerToPermList`, `lehmerEquivPerm`.
* `canonConjList`, `canonicalConjugator`, `centralizerFinset`.

## Main results

* `lehmerToPermList_permToLehmerList`, `canonicalConjugator_conj`, `orbitStabilizerBijection`.
* `computableInPolyTime_permInvList`, `computableInPolyTime_permMulList`,
  `computableInPolyTime_permConjList`, `computableInPolyTime_permToLehmerList`,
  `computableInPolyTime_lehmerToPermList`, `computableInPolyTime_canonConjList`.
-/

public section

namespace Papers.arxiv_2501_12579

open Turing.MultiTapeTM

/-! ### Part 1: Permutation list representation, inverse, composition, and conjugation -/

/-- List representation `[g 0, g 1, ..., g (n-1)]` of a permutation `g ∈ Sₙ`. -/
def permList {n : ℕ} (g : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (g i).val

theorem permList_length {n : ℕ} (g : Equiv.Perm (Fin n)) : (permList g).length = n := by
  simp [permList]

theorem permList_getD {n : ℕ} (g : Equiv.Perm (Fin n)) (i : Fin n) :
    (permList g).getD i.val 0 = (g i).val := by
  simp [permList, List.getD_eq_getElem?_getD, i.isLt]

theorem permList_mem_lt {n : ℕ} (g : Equiv.Perm (Fin n)) {x : ℕ} (hx : x ∈ permList g) :
    x < n := by
  simp only [permList, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact (g i).isLt

theorem length_encList_permList {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (encList encUnary (permList g)).length ≤ n * (2 * n + 1) := by
  have h := Turing.MultiTapeTM.length_encList_le encUnary (permList g) (b := n) (fun x hx => by
    simp only [encUnary_apply, List.length_replicate]
    exact (permList_mem_lt g hx).le)
  simpa only [permList_length] using h

/-- Classical inverse of a permutation list `p` on `{0, ..., n - 1}`. -/
def permInvList (n : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).map fun y => p.idxOf y

/-- Classical composition `(p * q)(i) = p(q(i))` of permutation lists on `{0, ..., n - 1}`. -/
def permMulList (n : ℕ) (p q : List ℕ) : List ℕ :=
  (List.range n).map fun i => p.getD (q.getD i 0) 0

/-- Classical conjugation `(e * g * e⁻¹)` of permutation lists on `{0, ..., n - 1}`. -/
def permConjList (n : ℕ) (g e : List ℕ) : List ℕ :=
  permMulList n e (permMulList n g (permInvList n e))

private theorem idxOf_le_of_getElem_eq {α : Type*} [BEq α] [LawfulBEq α] (l : List α)
    (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (ih i' (Nat.lt_of_succ_lt_succ hi))

private theorem idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length :=
    lt_of_le_of_lt (idxOf_le_of_getElem_eq l i hi) hi
  have hget : l[l.idxOf (l[i]'hi)]'hlt = l[i]'hi := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hEq := hinj (a₁ := ⟨l.idxOf (l[i]'hi), hlt⟩) (a₂ := ⟨i, hi⟩) hget
  exact congrArg Fin.val hEq

theorem permInvList_permList {n : ℕ} (g : Equiv.Perm (Fin n)) :
    permInvList n (permList g) = permList g⁻¹ := by
  apply List.ext_getElem
  · simp [permInvList, permList]
  · intro y hy1 hy2
    have hy : y < n := by simpa [permInvList] using hy1
    simp only [permInvList, permList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    let yFin : Fin n := ⟨y, hy⟩
    let xFin : Fin n := g⁻¹ yFin
    have hnd : (List.ofFn fun i : Fin n => (g i).val).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ hEq
      have h1 : (g ⟨i₁.val, by simpa using i₁.isLt⟩).val =
          (g ⟨i₂.val, by simpa using i₂.isLt⟩).val := by simpa using hEq
      have hval := congrArg Fin.val (g.injective (Fin.ext h1))
      exact Fin.ext hval
    have hidx : (List.ofFn fun i : Fin n => (g i).val)[xFin.val]'(by simp) = y := by
      simp [xFin, yFin]
    have hres := idxOf_getElem_of_nodup hnd xFin.val (by simp)
    simpa [hidx, xFin, yFin] using hres

theorem permMulList_permList {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    permMulList n (permList g) (permList h) = permList (g * h) := by
  apply List.ext_getElem
  · simp [permMulList, permList]
  · intro i hi1 hi2
    have hi : i < n := by simpa [permMulList] using hi1
    simp only [permMulList, List.getElem_map, List.getElem_range]
    rw [permList_getD h ⟨i, hi⟩, permList_getD g (h ⟨i, hi⟩)]
    simp [permList]

theorem permConjList_permList {n : ℕ} (g e : Equiv.Perm (Fin n)) :
    permConjList n (permList g) (permList e) = permList (e * g * e⁻¹) := by
  rw [permConjList, permInvList_permList, permMulList_permList, permMulList_permList, mul_assoc]

theorem computableInPolyTime_permInvList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => permInvList p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold permInvList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  fun_prop

theorem computableInPolyTime_permMulList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => permMulList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  unfold permMulList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  fun_prop

theorem computableInPolyTime_permConjList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => permConjList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  unfold permConjList
  have hinv : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => permInvList p.1.1 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    computableInPolyTime_permInvList.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hmid : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => permMulList p.1.1 p.1.2 (permInvList p.1.1 p.2))
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    computableInPolyTime_permMulList.comp ((ComputableInPolyTime.fst _ _).prod hinv)
  exact computableInPolyTime_permMulList.comp
    ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)).prod hmid)

/-! ### Part 2: Lehmer code bijection and polynomial-time algorithms -/

/-- Classical map sending a permutation list `p` to its Lehmer code
`c_i = |{j > i : p[j] < p[i]}|`. -/
def permToLehmerList (n : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).map fun i =>
    ((List.range n).filter fun j => decide (i < j ∧ p.getD j 0 < p.getD i 0)).length

/-- One step of the Lehmer-to-permutation fold: pick the `k`-th remaining element and append it
to the output. -/
private def lehmerStep (st : List ℕ × List ℕ) (k : ℕ) : List ℕ × List ℕ :=
  (st.1.take k ++ st.1.drop (k + 1), st.2 ++ [st.1.getD k 0])

/-- Classical map sending a Lehmer code `c` (length `n`) to its permutation list. -/
def lehmerToPermList (n : ℕ) (c : List ℕ) : List ℕ :=
  ((c.take n).foldl lehmerStep (List.range n, [])).2

private theorem lehmerStep_foldl_append (cs rem acc : List ℕ) :
    (cs.foldl lehmerStep (rem, acc)).2 = acc ++ (cs.foldl lehmerStep (rem, [])).2 := by
  induction cs generalizing rem acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, lehmerStep, List.nil_append]
    rw [ih, ih (acc := [rem.getD k 0]), List.append_assoc]

private theorem lehmerFold_perm_and_inv (cs rem : List ℕ)
    (hrem : rem.Pairwise (· < ·)) (hlen : cs.length = rem.length)
    (hbound : ∀ (i : ℕ) (hi : i < cs.length), cs[i]'hi < rem.length - i) :
    let out := (cs.foldl lehmerStep (rem, [])).2
    out.Perm rem ∧
      ∀ (i : ℕ) (hi : i < cs.length),
        ((List.range cs.length).filter fun j =>
          decide (i < j ∧ out.getD j 0 < out.getD i 0)).length = cs[i]'hi := by
  induction cs generalizing rem with
  | nil =>
    have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hrem0
    simp
  | cons k rest ih =>
    have hk_lt : k < rem.length := by
      have h := hbound 0 (Nat.zero_lt_succ _)
      simpa using h
    let x := rem[k]'hk_lt
    let rem' := rem.take k ++ rem.drop (k + 1)
    have hrem_split : rem = rem.take k ++ x :: rem.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k rem, List.drop_eq_getElem_cons hk_lt]
    have hrem'_sub : rem'.Sublist rem := by
      rw [hrem_split]
      exact (List.Sublist.refl _).append (List.sublist_cons_self x _)
    have hrem'_pw : rem'.Pairwise (· < ·) := hrem.sublist hrem'_sub
    have hrem'_len : rem'.length = rem.length - 1 := by
      simp only [rem', List.length_append, List.length_take, List.length_drop]; omega
    have hrest_len : rest.length = rem'.length := by
      simp only [List.length_cons] at hlen; omega
    have hrest_bd : ∀ (i : ℕ) (hi : i < rest.length), rest[i]'hi < rem'.length - i := by
      intro i hi
      have h := hbound (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.getElem_cons_succ] at h
      omega
    have hrec := ih rem' hrem'_pw hrest_len hrest_bd
    dsimp only at hrec
    let tail := (rest.foldl lehmerStep (rem', [])).2
    have hout_eq : ((k :: rest).foldl lehmerStep (rem, [])).2 = x :: tail := by
      simp only [List.foldl_cons, lehmerStep, List.nil_append]
      rw [lehmerStep_foldl_append]
      have hxget : rem.getD k 0 = x := by
        simp [List.getD_eq_getElem?_getD, hk_lt, x]
      rw [hxget]; rfl
    have hperm_rem : (x :: rem').Perm rem := by
      conv_rhs => rw [hrem_split]
      exact (List.perm_middle (l₁ := rem.take k) (a := x) (l₂ := rem.drop (k + 1))).symm
    have hperm_out : (x :: tail).Perm rem := (hrec.1.cons x).trans hperm_rem
    have htail_len : tail.length = rest.length := by
      rw [hrec.1.length_eq, ← hrest_len]
    refine ⟨by rw [hout_eq]; exact hperm_out, ?_⟩
    intro i hi
    rw [hout_eq]
    simp only [List.length_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      have hfilt_eq :
          ((List.range (rest.length + 1)).filter fun j =>
            decide (0 < j ∧ (x :: tail).getD j 0 < (x :: tail).getD 0 0)).length =
          (tail.filter fun y => decide (y < x)).length := by
        have h1 :
            ((List.range (rest.length + 1)).filter fun j =>
              decide (0 < j ∧ (x :: tail).getD j 0 < (x :: tail).getD 0 0)) =
            ((List.range rest.length).filter fun j =>
              decide (tail.getD j 0 < x)).map (· + 1) := by
          rw [List.range_succ_eq_map, List.filter_cons]
          simp only [lt_irrefl, false_and, decide_false, List.filter_map]
          congr 1
        rw [h1, List.length_map]
        have htail_map : tail = (List.range rest.length).map fun j => tail.getD j 0 := by
          apply List.ext_getElem
          · simp [htail_len]
          · intro j hj1 hj2
            have hj : j < tail.length := hj1
            simp [List.getD_eq_getElem?_getD, hj]
        conv_rhs => rw [htail_map, List.filter_map, List.length_map]
        rfl
      rw [hfilt_eq, (hrec.1.filter _).length_eq]
      have hrem'_filt : rem'.filter (fun y => decide (y < x)) = rem.take k := by
        rw [show rem' = rem.take k ++ rem.drop (k + 1) from rfl, List.filter_append]
        have hpw_split : (rem.take k ++ x :: rem.drop (k + 1)).Pairwise (· < ·) :=
          hrem_split ▸ hrem
        rw [List.pairwise_append] at hpw_split
        have hleft : (rem.take k).filter (fun y => decide (y < x)) = rem.take k :=
          List.filter_eq_self.mpr fun y hy =>
            decide_eq_true (hpw_split.2.2 y hy x (List.mem_cons_self ..))
        have hright : (rem.drop (k + 1)).filter (fun y => decide (y < x)) = [] :=
          List.filter_eq_nil_iff.mpr fun y hy => by
            have hlt : x < y := (List.pairwise_cons.mp hpw_split.2.1).1 y hy
            simp [Nat.not_lt_of_gt hlt]
        rw [hleft, hright, List.append_nil]
      rw [hrem'_filt, List.length_take, Nat.min_eq_left hk_lt.le]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have h1 :
          ((List.range (rest.length + 1)).filter fun j =>
            decide (i' + 1 < j ∧ (x :: tail).getD j 0 < (x :: tail).getD (i' + 1) 0)) =
          ((List.range rest.length).filter fun j =>
            decide (i' < j ∧ tail.getD j 0 < tail.getD i' 0)).map (· + 1) := by
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [Nat.not_lt_zero, false_and, decide_false, List.filter_map]
        congr 1
      rw [h1, List.length_map]
      exact hrec.2 i' hi'

/-- Construct the permutation `Equiv.Perm (Fin n)` from a valid Lehmer code `c ∈ lehmerCodes n`. -/
noncomputable def lehmerToPerm {n : ℕ} (c : Fin n → ℕ) (hc : c ∈ lehmerCodes n) :
    Equiv.Perm (Fin n) :=
  let out := lehmerToPermList n (List.ofFn c)
  have hspec : out.Perm (List.range n) ∧
      ∀ (i : ℕ) (hi : i < n),
        ((List.range n).filter fun j =>
          decide (i < j ∧ out.getD j 0 < out.getD i 0)).length =
        (List.ofFn c)[i]'(by simpa using hi) := by
    have htake : (List.ofFn c).take n = List.ofFn c := List.take_of_length_le (by simp)
    have h := lehmerFold_perm_and_inv (List.ofFn c) (List.range n) List.pairwise_lt_range
      (by simp) (fun i hi => by
        have hi' : i < n := by simpa using hi
        simp only [List.getElem_ofFn, List.length_range]
        exact mem_lehmerCodes_iff.mp hc ⟨i, hi'⟩)
    simpa [out, lehmerToPermList, htake] using h
  have hlen : out.length = n := by rw [hspec.1.length_eq, List.length_range]
  have hnd : out.Nodup := hspec.1.nodup_iff.mpr List.nodup_range
  let f : Fin n → Fin n := fun i =>
    ⟨out[i.val]'(by omega), List.mem_range.mp (hspec.1.subset (List.getElem_mem _))⟩
  have hinj : Function.Injective f := by
    intro i₁ i₂ hEq
    have hval : out[i₁.val]'(by omega) = out[i₂.val]'(by omega) := congrArg Fin.val hEq
    have hfin := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i₁.val, by omega⟩) (a₂ := ⟨i₂.val, by omega⟩) hval
    have hv := congrArg Fin.val hfin
    exact Fin.ext hv
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem permList_lehmerToPerm {n : ℕ} (c : Fin n → ℕ) (hc : c ∈ lehmerCodes n) :
    permList (lehmerToPerm c hc) = lehmerToPermList n (List.ofFn c) := by
  have htake : (List.ofFn c).take n = List.ofFn c := List.take_of_length_le (by simp)
  have hperm := (lehmerFold_perm_and_inv (List.ofFn c) (List.range n) List.pairwise_lt_range
    (by simp) (fun i hi => by
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_ofFn, List.length_range]
      exact mem_lehmerCodes_iff.mp hc ⟨i, hi'⟩)).1
  have hlen : (lehmerToPermList n (List.ofFn c)).length = n := by
    simpa [lehmerToPermList, htake] using hperm.length_eq
  apply List.ext_getElem
  · simp [permList, hlen]
  · intro i hi1 hi2
    simp [permList, lehmerToPerm]

theorem permToLehmerList_lehmerToPerm {n : ℕ} (c : Fin n → ℕ) (hc : c ∈ lehmerCodes n) :
    permToLehmerList n (permList (lehmerToPerm c hc)) = List.ofFn c := by
  rw [permList_lehmerToPerm]
  have htake : (List.ofFn c).take n = List.ofFn c := List.take_of_length_le (by simp)
  have hspec := (lehmerFold_perm_and_inv (List.ofFn c) (List.range n) List.pairwise_lt_range
    (by simp) (fun i hi => by
      have hi' : i < n := by simpa using hi
      simp only [List.getElem_ofFn, List.length_range]
      exact mem_lehmerCodes_iff.mp hc ⟨i, hi'⟩)).2
  apply List.ext_getElem
  · simp [permToLehmerList]
  · intro i hi1 hi2
    have hi : i < n := by simpa [permToLehmerList] using hi1
    simp only [permToLehmerList, List.getElem_map, List.getElem_range]
    have h1 := hspec i (by simp [hi])
    simpa [lehmerToPermList, htake] using h1

/-- **Lehmer bijection** between `lehmerCodes n` and `Equiv.Perm (Fin n)`. -/
noncomputable def lehmerEquivPerm (n : ℕ) :
    { c : Fin n → ℕ // c ∈ lehmerCodes n } ≃ Equiv.Perm (Fin n) := by
  have hinj : Function.Injective (fun p : { c : Fin n → ℕ // c ∈ lehmerCodes n } =>
      lehmerToPerm p.1 p.2) := by
    intro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ hEq
    dsimp only at hEq
    have hlist : List.ofFn c₁ = List.ofFn c₂ := by
      rw [← permToLehmerList_lehmerToPerm c₁ h₁, ← permToLehmerList_lehmerToPerm c₂ h₂, hEq]
    exact Subtype.ext (List.ofFn_injective hlist)
  have hcard : Fintype.card { c : Fin n → ℕ // c ∈ lehmerCodes n } =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin]
    have hpi : (lehmerCodes n).card = ∏ i : Fin n, (n - i.val) := by
      have heq : lehmerCodes n = Fintype.piFinset fun i : Fin n => Finset.range (n - i.val) := by
        ext c; simp [mem_lehmerCodes_iff]
      rw [heq, Fintype.card_piFinset]
      simp
    rw [hpi, Fin.prod_univ_eq_prod_range (fun i => n - i)]
    clear hinj hpi
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
      congr 1
      simpa using ih
  exact Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)

theorem lehmerEquivPerm_apply {n : ℕ} (c : Fin n → ℕ) (hc : c ∈ lehmerCodes n) :
    lehmerEquivPerm n ⟨c, hc⟩ = lehmerToPerm c hc := by
  rfl

theorem permToLehmerList_permList_eq {n : ℕ} (e : Equiv.Perm (Fin n)) :
    permToLehmerList n (permList e) = List.ofFn ((lehmerEquivPerm n).symm e).1 := by
  let c := (lehmerEquivPerm n).symm e
  have he : e = lehmerToPerm c.1 c.2 := by
    have h1 := (lehmerEquivPerm n).apply_symm_apply e
    rw [← lehmerEquivPerm_apply c.1 c.2]
    exact h1.symm
  calc permToLehmerList n (permList e)
      = permToLehmerList n (permList (lehmerToPerm c.1 c.2)) := by rw [he]
    _ = List.ofFn c.1 := permToLehmerList_lehmerToPerm c.1 c.2

theorem computableInPolyTime_permToLehmerList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => permToLehmerList p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold permToLehmerList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have hfilt : ComputableInPolyTime
      (fun r : (ℕ × List ℕ) × ℕ =>
        (List.range r.1.1).filter fun j =>
          decide (r.2 < j ∧ r.1.2.getD j 0 < r.1.2.getD r.2 0))
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.length encUnary).comp hfilt

theorem computableInPolyTime_lehmerToPermList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => lehmerToPermList p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold lehmerToPermList
  have hstep : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => lehmerStep q.1 q.2)
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary)
      (encPair (encList encUnary) (encList encUnary)) := by
    unfold lehmerStep
    have htake : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.take q.2)
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
    have hdrop : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.drop (q.2 + 1))
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
      ComputableInPolyTime.listDropWithInput (by fun_prop) (by fun_prop)
    have h1 : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.take q.2 ++ q.1.1.drop (q.2 + 1))
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.listAppend encUnary).comp (htake.prod hdrop)
    have hget : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => [q.1.1.getD q.2 0])
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        ((by fun_prop : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => q.1.1.getD q.2 0)
            _ encUnary).prod (ComputableInPolyTime.const []))
    have h2 : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × ℕ => q.1.2 ++ [q.1.1.getD q.2 0])
        (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.listAppend encUnary).comp
        (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod hget)
    exact h1.prod h2
  have hinv : ∀ (n : ℕ) (cs : List ℕ),
      let st := cs.foldl lehmerStep (List.range n, [])
      st.1.length ≤ n ∧ st.2.length ≤ cs.length ∧
      (∀ x ∈ st.1, x ≤ n) ∧ (∀ x ∈ st.2, x ≤ n) := by
    intro n cs
    induction cs using List.reverseRecOn with
    | nil =>
      refine ⟨by simp, by simp, fun x hx => (List.mem_range.mp hx).le, fun _ hx => by simp at hx⟩
    | append_singleton cs k ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lehmerStep, List.length_append,
        List.length_singleton]
      have hlen1 : ((cs.foldl lehmerStep (List.range n, [])).1.take k).length +
          ((cs.foldl lehmerStep (List.range n, [])).1.drop (k + 1)).length ≤
          (cs.foldl lehmerStep (List.range n, [])).1.length := by
        simp only [List.length_take, List.length_drop]; omega
      refine ⟨hlen1.trans ih.1, by omega, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact ih.2.2.1 x (List.mem_of_mem_take h1)
        · exact ih.2.2.1 x (List.mem_of_mem_drop h2)
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact ih.2.2.2 x h1
        · simp only [List.mem_singleton] at h2
          subst h2
          by_cases hk : k < (cs.foldl lehmerStep (List.range n, [])).1.length
          · rw [List.getD_eq_getElem _ _ hk]
            exact ih.2.2.1 _ (List.getElem_mem hk)
          · rw [List.getD_eq_default _ _ (not_lt.mp hk)]; exact Nat.zero_le n
  have hfold := ComputableInPolyTime.foldl'
    (encIn := encPair encUnary (encList encUnary))
    (encA := encUnary) (encB := encPair (encList encUnary) (encList encUnary))
    (encL := encList encUnary)
    (list := fun p : ℕ × List ℕ => p.2.take p.1)
    (init := fun p : ℕ × List ℕ => (List.range p.1, []))
    (step := lehmerStep)
    (ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop))
    (by fun_prop) hstep
    (B := fun p : ℕ × List ℕ => 3 * (p.1 * (2 * p.1 + 1)) + 2)
    (by
      have hB : ComputableInPolyTime (fun p : ℕ × List ℕ => 3 * (p.1 * (2 * p.1 + 1)) + 2)
          (encPair encUnary (encList encUnary)) encUnary := by fun_prop
      exact hB.polyBounded)
    (fun p i _ => by
      have hi := hinv p.1 ((p.2.take p.1).take i)
      have hlen_cs : ((p.2.take p.1).take i).length ≤ p.1 := by
        calc ((p.2.take p.1).take i).length
            ≤ (p.2.take p.1).length := by simp only [List.length_take]; exact Nat.min_le_right _ _
          _ ≤ p.1 := List.length_take_le _ _
      have he1 := Turing.MultiTapeTM.length_encList_le encUnary
        ((((p.2.take p.1).take i).foldl lehmerStep (List.range p.1, [])).1) (b := p.1)
        (fun x hx => by simp only [encUnary_apply, List.length_replicate]; exact hi.2.2.1 x hx)
      have he2 := Turing.MultiTapeTM.length_encList_le encUnary
        ((((p.2.take p.1).take i).foldl lehmerStep (List.range p.1, [])).2) (b := p.1)
        (fun x hx => by simp only [encUnary_apply, List.length_replicate]; exact hi.2.2.2 x hx)
      have h1 : (encList encUnary _).length ≤ p.1 * (2 * p.1 + 1) :=
        he1.trans (Nat.mul_le_mul_right _ hi.1)
      have h2 : (encList encUnary _).length ≤ p.1 * (2 * p.1 + 1) :=
        he2.trans (Nat.mul_le_mul_right _ (hi.2.1.trans hlen_cs))
      simp only [length_encPair]
      omega)
  exact (ComputableInPolyTime.snd _ _).comp hfold

/-! ### Part 3: Canonical conjugator (`Eq. mu_def`, `main.tex:859`) and PolyTime proof -/

/-- Compute `p^k(x)` by iterating list lookup `k` times. -/
def permPowList (p : List ℕ) (k x : ℕ) : ℕ :=
  (fun y => p.getD y 0)^[k] x

/-- Orbit list `[x, p(x), ..., p^{n-1}(x)]`. -/
def orbitList (n : ℕ) (p : List ℕ) (x : ℕ) : List ℕ :=
  (List.range n).map fun k => permPowList p k x

/-- Minimum element in the cycle of `x` under `p`. -/
def cycleMin (n : ℕ) (p : List ℕ) (x : ℕ) : ℕ :=
  ((List.range n).filter fun y => (orbitList n p x).contains y).headD x

/-- Length of the cycle of `x` under `p`. -/
def cycleLen (n : ℕ) (p : List ℕ) (x : ℕ) : ℕ :=
  ((List.range n).filter fun y => (orbitList n p x).contains y).length

/-- Sorted list of minimal cycle leaders of length `ℓ` in `p`. -/
def leadersOfLen (n : ℕ) (p : List ℕ) (ℓ : ℕ) : List ℕ :=
  (List.range n).filter fun b => decide (cycleMin n p b = b ∧ cycleLen n p b = ℓ)

theorem leadersOfLen_nodup (n : ℕ) (p : List ℕ) (ℓ : ℕ) :
    (leadersOfLen n p ℓ).Nodup :=
  List.nodup_range.filter _

theorem mem_leadersOfLen_iff (n : ℕ) (p : List ℕ) (ℓ b : ℕ) :
    b ∈ leadersOfLen n p ℓ ↔ b < n ∧ cycleMin n p b = b ∧ cycleLen n p b = ℓ := by
  simp [leadersOfLen]

/-- Canonical conjugator `f` (`Eq. mu_def`, `main.tex:859`): maps `g^k(B_{ℓ,j}) ↦ h^k(b_{ℓ,j})`
matching the `j`-th length-`ℓ` cycle of `g` to the `j`-th length-`ℓ` cycle of `h`. -/
def canonConjList (n : ℕ) (g h : List ℕ) : List ℕ :=
  (List.range n).map fun x =>
    let ℓ := cycleLen n g x
    let B := cycleMin n g x
    let j := (leadersOfLen n g ℓ).idxOf B
    let k := (orbitList n g B).idxOf x
    let b := (leadersOfLen n h ℓ).getD j 0
    permPowList h k b

theorem permPowList_permList {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    permPowList (permList p) k x.val = ((p ^ k) x).val := by
  induction k with
  | zero => simp [permPowList]
  | succ k ih =>
    rw [permPowList, Function.iterate_succ_apply', ← permPowList, ih, permList_getD, pow_succ']
    rfl

private theorem mem_orbitList_iff {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    y.val ∈ orbitList n (permList p) x.val ↔ p.SameCycle x y := by
  simp only [orbitList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, _, hk⟩
    rw [permPowList_permList] at hk
    exact ⟨(k : ℤ), by simpa using Fin.ext hk⟩
  · intro hsc
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (p ^ k) x = y := by
      rcases hsc with ⟨m, hm⟩
      have hord : 0 < orderOf p := orderOf_pos p
      let r : ℕ := (m % (orderOf p : ℤ)).toNat
      have hr : (p ^ r) x = y := by
        have hmod : (r : ℤ) = m % (orderOf p : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.mpr hord.ne'))
        have hpow : p ^ m = p ^ (r : ℤ) := by
          rw [hmod, zpow_mod_orderOf]
        simpa [hpow] using hm
      exact ⟨r, hr⟩
    classical
    have hex_k : ∃ k : ℕ, (p ^ k) x = y := ⟨k, hk⟩
    let kmin := Nat.find hex_k
    have hkmin : (p ^ kmin) x = y := Nat.find_spec hex_k
    have hlt_n : kmin < n := by
      by_contra hge
      have hle : n ≤ kmin := not_lt.mp hge
      have hnotinj : ¬ Function.Injective (fun i : Fin (n + 1) => (p ^ i.val) x) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨i₁, i₂, hEq, hne⟩
      have hlt : i₁.val < i₂.val ∨ i₂.val < i₁.val :=
        lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have hex : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ (p ^ a) x = (p ^ b) x := by
        rcases hlt with h1 | h2
        · exact ⟨i₁.val, i₂.val, h1, Nat.lt_succ_iff.mp i₂.isLt, hEq⟩
        · exact ⟨i₂.val, i₁.val, h2, Nat.lt_succ_iff.mp i₁.isLt, hEq.symm⟩
      rcases hex with ⟨a, b, hab, hbn, hpEq⟩
      have hper : (p ^ (b - a)) x = x := by
        have hmul : (p ^ a) ((p ^ (b - a)) x) = (p ^ a) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
          exact hpEq.symm
        exact (p ^ a).injective hmul
      have hsmall : (p ^ (kmin - (b - a))) x = y := by
        have hsum : kmin - (b - a) + (b - a) = kmin := by omega
        have : p ^ kmin = p ^ (kmin - (b - a)) * p ^ (b - a) := by rw [← pow_add, hsum]
        rw [← hkmin, this, Equiv.Perm.mul_apply, hper]
      have hle_min := Nat.find_min' hex_k hsmall
      omega
    exact ⟨kmin, hlt_n, by rw [permPowList_permList, hkmin]⟩

private theorem filter_orbit_mem {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    y.val ∈ (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) ↔
      p.SameCycle x y := by
  simp only [List.mem_filter, List.mem_range, y.isLt, true_and, List.contains_eq_mem,
    decide_eq_true_eq]
  exact mem_orbitList_iff p x y

private theorem filter_orbit_eq_of_sameCycle {n : ℕ} (p : Equiv.Perm (Fin n)) {x y : Fin n}
    (hxy : p.SameCycle x y) :
    (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) =
    (List.range n).filter (fun z => (orbitList n (permList p) y.val).contains z) := by
  refine List.filter_congr fun z hz => ?_
  have hz' : z < n := List.mem_range.mp hz
  simp only [List.contains_eq_mem, decide_eq_decide]
  rw [mem_orbitList_iff p x ⟨z, hz'⟩, mem_orbitList_iff p y ⟨z, hz'⟩]
  exact ⟨fun h => hxy.symm.trans h, fun h => hxy.trans h⟩

theorem cycleMin_lt {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleMin n (permList p) x.val < n := by
  unfold cycleMin
  cases hf : (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) with
  | nil => exact x.isLt
  | cons a tl =>
    simp only [List.headD_cons]
    have ha : a ∈ (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) := by
      rw [hf]; exact List.mem_cons_self ..
    exact List.mem_range.mp (List.mem_filter.mp ha).1

theorem cycleMin_sameCycle {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    p.SameCycle x ⟨cycleMin n (permList p) x.val, cycleMin_lt p x⟩ := by
  have hxmem :
      x.val ∈ (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) :=
    (filter_orbit_mem p x x).mpr (.refl p x)
  cases hf : (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) with
  | nil => rw [hf] at hxmem; simp at hxmem
  | cons a tl =>
    have hcm : cycleMin n (permList p) x.val = a := by unfold cycleMin; rw [hf]; rfl
    have ha :
        a ∈ (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) := by
      rw [hf]; exact List.mem_cons_self ..
    have ha_lt : a < n := List.mem_range.mp (List.mem_filter.mp ha).1
    have hsc := (filter_orbit_mem p x ⟨a, ha_lt⟩).mp ha
    simpa [hcm] using hsc

private theorem cycleMin_le {n : ℕ} (p : Equiv.Perm (Fin n)) {x y : Fin n}
    (hxy : p.SameCycle x y) : cycleMin n (permList p) x.val ≤ y.val := by
  have hymem :
      y.val ∈ (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) :=
    (filter_orbit_mem p x y).mpr hxy
  have hpw : ((List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z)).Pairwise
      (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  cases hf : (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z) with
  | nil => rw [hf] at hymem; simp at hymem
  | cons a tl =>
    rw [hf] at hymem hpw
    have hcm : cycleMin n (permList p) x.val = a := by unfold cycleMin; rw [hf]; rfl
    rw [hcm]
    rcases List.mem_cons.mp hymem with rfl | htl
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hpw).1 y.val htl).le

theorem cycleMin_eq_of_sameCycle {n : ℕ} (p : Equiv.Perm (Fin n)) {x y : Fin n}
    (hxy : p.SameCycle x y) : cycleMin n (permList p) x.val = cycleMin n (permList p) y.val := by
  have h1 := cycleMin_le p (hxy.trans (cycleMin_sameCycle p y))
  have h2 := cycleMin_le p (hxy.symm.trans (cycleMin_sameCycle p x))
  dsimp at h1 h2
  omega

private theorem cycleLen_eq_of_sameCycle {n : ℕ} (p : Equiv.Perm (Fin n)) {x y : Fin n}
    (hxy : p.SameCycle x y) : cycleLen n (permList p) x.val = cycleLen n (permList p) y.val := by
  unfold cycleLen
  rw [filter_orbit_eq_of_sameCycle p hxy]

theorem cycleLen_eq_card {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleLen n (permList p) x.val = (Finset.univ.filter fun y : Fin n => p.SameCycle x y).card := by
  let L := (List.range n).filter (fun z => (orbitList n (permList p) x.val).contains z)
  have hnd : L.Nodup := List.nodup_range.filter _
  rw [cycleLen, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_nbij' (fun z => if hz : z < n then ⟨z, hz⟩ else x) (fun y => y.val)
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_coe] at hz ⊢
    have hzL := List.mem_toFinset.mp hz
    have hlt : z < n := List.mem_range.mp (List.mem_filter.mp hzL).1
    rw [dite_eq_left hlt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (filter_orbit_mem p x ⟨z, hlt⟩).mp hzL⟩
  · intro y hy
    simp only [Finset.mem_coe] at hy ⊢
    exact List.mem_toFinset.mpr ((filter_orbit_mem p x y).mpr (Finset.mem_filter.mp hy).2)
  · intro z hz
    simp only [Finset.mem_coe] at hz
    have hlt : z < n := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
    dsimp only
    rw [dite_eq_left hlt]
  · intro y _
    dsimp only
    rw [dite_eq_left y.isLt]

private theorem cycleLen_pos {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < cycleLen n (permList p) x.val := by
  rw [cycleLen_eq_card]
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl p x⟩⟩

private theorem cycleLen_le {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    cycleLen n (permList p) x.val ≤ n := by
  rw [cycleLen_eq_card]
  calc (Finset.univ.filter fun y : Fin n => p.SameCycle x y).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

private theorem pow_injOn_cycleLen {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    {a b : ℕ} (ha : a < cycleLen n (permList p) x.val) (hb : b < cycleLen n (permList p) x.val)
    (hEq : (p ^ a) x = (p ^ b) x) : a = b := by
  by_contra hne
  have hex : ∃ u v : ℕ, u < v ∧ v < cycleLen n (permList p) x.val ∧ (p ^ u) x = (p ^ v) x := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ⟨a, b, h1, hb, hEq⟩
    · exact ⟨b, a, h2, ha, hEq.symm⟩
  rcases hex with ⟨u, v, huv, hv, hpEq⟩
  let d := v - u
  have hd_pos : 0 < d := by omega
  have hd_lt : d < cycleLen n (permList p) x.val := by omega
  have hper : (p ^ d) x = x := by
    have h2 : (p ^ u) ((p ^ d) x) = (p ^ u) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' huv.le]
      exact hpEq.symm
    exact (p ^ u).injective h2
  have hmod : ∀ m : ℕ, (p ^ m) x = (p ^ (m % d)) x := by
    intro m
    have hdiv := Nat.div_add_mod m d
    have hmul : p ^ m = p ^ (m % d) * (p ^ d) ^ (m / d) := by
      rw [← pow_mul, ← pow_add, add_comm, hdiv]
    have hfix : ∀ t : ℕ, ((p ^ d) ^ t) x = x := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hper]
    rw [hmul, Equiv.Perm.mul_apply, hfix]
  have hsub : (Finset.univ.filter fun y : Fin n => p.SameCycle x y) ⊆
      (Finset.range d).image (fun k => (p ^ k) x) := by
    intro y hy
    have hsc := (Finset.mem_filter.mp hy).2
    have hmem := (mem_orbitList_iff p x y).mpr hsc
    simp only [orbitList, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨k, _, hk⟩
    rw [permPowList_permList] at hk
    refine Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd_pos), ?_⟩
    rw [← hmod k]
    exact Fin.ext hk
  have hcard := Finset.card_le_card hsub
  have himg := Finset.card_image_le (s := Finset.range d) (f := fun k => (p ^ k) x)
  rw [Finset.card_range] at himg
  rw [← cycleLen_eq_card] at hcard
  omega

private theorem pow_cycleLen_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (p ^ cycleLen n (permList p) x.val) x = x := by
  let ℓ := cycleLen n (permList p) x.val
  have hsub : (Finset.range ℓ).image (fun k => (p ^ k) x) ⊆
      Finset.univ.filter (fun y : Fin n => p.SameCycle x y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩
  have hcard_eq : ((Finset.range ℓ).image (fun k => (p ^ k) x)).card =
      (Finset.univ.filter fun y : Fin n => p.SameCycle x y).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hEq =>
      pow_injOn_cycleLen p x (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hEq),
      Finset.card_range, ← cycleLen_eq_card]
  have hset_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hmem : (p ^ ℓ) x ∈ (Finset.range ℓ).image (fun k => (p ^ k) x) := by
    rw [hset_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(ℓ : ℤ), by simp⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨r, hr, hEq⟩
  have hr_lt : r < ℓ := Finset.mem_range.mp hr
  by_cases hr0 : r = 0
  · subst hr0; simpa using hEq.symm
  · exfalso
    have hper : (p ^ (ℓ - r)) x = x := by
      have h2 : (p ^ r) ((p ^ (ℓ - r)) x) = (p ^ r) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hr_lt.le]
        exact hEq.symm
      exact (p ^ r).injective h2
    have h0 := pow_injOn_cycleLen p x (show 0 < ℓ by exact cycleLen_pos p x) (by omega : ℓ - r < ℓ)
      (by simpa using hper.symm)
    omega

private theorem orbit_idxOf_spec {n : ℕ} (p : Equiv.Perm (Fin n)) (B x : Fin n)
    (hBx : p.SameCycle B x) :
    let k := (orbitList n (permList p) B.val).idxOf x.val
    k < cycleLen n (permList p) B.val ∧ (p ^ k) B = x := by
  let ℓ := cycleLen n (permList p) B.val
  have hsub : (Finset.range ℓ).image (fun k => (p ^ k) B) ⊆
      Finset.univ.filter (fun y : Fin n => p.SameCycle B y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(k : ℤ), by simp⟩⟩
  have hcard_eq : ((Finset.range ℓ).image (fun k => (p ^ k) B)).card =
      (Finset.univ.filter fun y : Fin n => p.SameCycle B y).card := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hEq =>
      pow_injOn_cycleLen p B (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hEq),
      Finset.card_range, ← cycleLen_eq_card]
  have hset_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hxmem : x ∈ (Finset.range ℓ).image (fun k => (p ^ k) B) := by
    rw [hset_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBx⟩
  rcases Finset.mem_image.mp hxmem with ⟨r, hr, hrEq⟩
  have hr_lt : r < ℓ := Finset.mem_range.mp hr
  have hℓ_le : ℓ ≤ n := cycleLen_le p B
  have hr_n : r < n := lt_of_lt_of_le hr_lt hℓ_le
  have hget : (orbitList n (permList p) B.val)[r]'(by simp [orbitList, hr_n]) = x.val := by
    simp only [orbitList, List.getElem_map, List.getElem_range]
    rw [permPowList_permList, hrEq]
  have hle : (orbitList n (permList p) B.val).idxOf x.val ≤ r := by
    rw [← hget]
    exact idxOf_le_of_getElem_eq (orbitList n (permList p) B.val) r (by simp [orbitList, hr_n])
  let k := (orbitList n (permList p) B.val).idxOf x.val
  have hk_lt_n : k < n := lt_of_le_of_lt hle hr_n
  have hlen_orb : (orbitList n (permList p) B.val).length = n := by simp [orbitList]
  have hget_k : (orbitList n (permList p) B.val)[k]'(hlen_orb.symm ▸ hk_lt_n) = x.val :=
    List.getElem_idxOf (hlen_orb.symm ▸ hk_lt_n)
  have hget_k' : ((p ^ k) B).val = x.val := by
    have hstep :
        (orbitList n (permList p) B.val)[k]'(hlen_orb.symm ▸ hk_lt_n) = ((p ^ k) B).val := by
      simp only [orbitList, List.getElem_map, List.getElem_range]
      exact permPowList_permList p k B
    exact hstep.symm.trans hget_k
  exact ⟨lt_of_le_of_lt hle hr_lt, Fin.ext hget_k'⟩

private theorem leadersOfLen_length_eq_of_isConj {n : ℕ} {g h : Equiv.Perm (Fin n)}
    (hgh : IsConj g h) (ℓ : ℕ) :
    (leadersOfLen n (permList g) ℓ).length = (leadersOfLen n (permList h) ℓ).length := by
  rcases isConj_iff.mp hgh with ⟨σ, hσ⟩
  have hsc_iff : ∀ x y : Fin n, h.SameCycle (σ x) (σ y) ↔ g.SameCycle x y := by
    intro x y
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hpow : h ^ m = σ * g ^ m * σ⁻¹ := by rw [← hσ, conj_zpow]
      rw [hpow] at hm
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hm
      exact σ.injective hm
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hpow : h ^ m = σ * g ^ m * σ⁻¹ := by rw [← hσ, conj_zpow]
      rw [hpow]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hm]
  have hlen_σ : ∀ x : Fin n, cycleLen n (permList h) (σ x).val = cycleLen n (permList g) x.val := by
    intro x
    rw [cycleLen_eq_card, cycleLen_eq_card]
    refine Finset.card_nbij' (fun y => σ⁻¹ y) (fun y => σ y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_coe] at hy ⊢
      have h1 := (Finset.mem_filter.mp hy).2
      rw [show y = σ (σ⁻¹ y) by simp] at h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsc_iff x (σ⁻¹ y)).mp h1⟩
    · intro y hy
      simp only [Finset.mem_coe] at hy ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsc_iff x y).mpr (Finset.mem_filter.mp hy).2⟩
    · intro y _; simp
    · intro y _; simp
  have hnd_g : (leadersOfLen n (permList g) ℓ).Nodup := List.nodup_range.filter _
  have hnd_h : (leadersOfLen n (permList h) ℓ).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd_g, ← List.toFinset_card_of_nodup hnd_h]
  let fwd (a : ℕ) : ℕ :=
    if ha : a < n then cycleMin n (permList h) (σ ⟨a, ha⟩).val else 0
  let bwd (b : ℕ) : ℕ :=
    if hb : b < n then cycleMin n (permList g) (σ⁻¹ ⟨b, hb⟩).val else 0
  refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe] at ha ⊢
    have ha' := List.mem_toFinset.mp ha
    simp only [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha'
    rcases ha' with ⟨ha_lt, hmin, hlen⟩
    have hlt_b : cycleMin n (permList h) (σ ⟨a, ha_lt⟩).val < n := cycleMin_lt h (σ ⟨a, ha_lt⟩)
    have hsc := cycleMin_sameCycle h (σ ⟨a, ha_lt⟩)
    rw [List.mem_toFinset, leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
    simp only [fwd, dite_eq_left ha_lt]
    refine ⟨hlt_b, ?_, ?_⟩
    · exact (cycleMin_eq_of_sameCycle h hsc).symm
    · rw [← cycleLen_eq_of_sameCycle h hsc, hlen_σ, hlen]
  · intro b hb
    simp only [Finset.mem_coe] at hb ⊢
    have hb' := List.mem_toFinset.mp hb
    simp only [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb'
    rcases hb' with ⟨hb_lt, hmin, hlen⟩
    have hlt_a : cycleMin n (permList g) (σ⁻¹ ⟨b, hb_lt⟩).val < n := cycleMin_lt g (σ⁻¹ ⟨b, hb_lt⟩)
    have hsc := cycleMin_sameCycle g (σ⁻¹ ⟨b, hb_lt⟩)
    rw [List.mem_toFinset, leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
    simp only [bwd, dite_eq_left hb_lt]
    refine ⟨hlt_a, ?_, ?_⟩
    · exact (cycleMin_eq_of_sameCycle g hsc).symm
    · rw [← cycleLen_eq_of_sameCycle g hsc, ← hlen_σ]
      simpa using hlen
  · intro a ha
    simp only [Finset.mem_coe] at ha
    have ha' := List.mem_toFinset.mp ha
    simp only [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha'
    rcases ha' with ⟨ha_lt, hmin, _⟩
    have hlt_b := cycleMin_lt h (σ ⟨a, ha_lt⟩)
    simp only [fwd, bwd, dite_eq_left ha_lt, dite_eq_left hlt_b]
    have hsc_h :
        h.SameCycle (σ ⟨a, ha_lt⟩) ⟨cycleMin n (permList h) (σ ⟨a, ha_lt⟩).val, hlt_b⟩ :=
      cycleMin_sameCycle h (σ ⟨a, ha_lt⟩)
    have hsc_g :
        g.SameCycle ⟨a, ha_lt⟩ (σ⁻¹ ⟨cycleMin n (permList h) (σ ⟨a, ha_lt⟩).val, hlt_b⟩) := by
      apply (hsc_iff _ _).mp
      simpa using hsc_h
    rw [← cycleMin_eq_of_sameCycle g hsc_g, hmin]
  · intro b hb
    simp only [Finset.mem_coe] at hb
    have hb' := List.mem_toFinset.mp hb
    simp only [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb'
    rcases hb' with ⟨hb_lt, hmin, _⟩
    have hlt_a := cycleMin_lt g (σ⁻¹ ⟨b, hb_lt⟩)
    simp only [fwd, bwd, dite_eq_left hb_lt, dite_eq_left hlt_a]
    have hsc_g :
        g.SameCycle (σ⁻¹ ⟨b, hb_lt⟩) ⟨cycleMin n (permList g) (σ⁻¹ ⟨b, hb_lt⟩).val, hlt_a⟩ :=
      cycleMin_sameCycle g (σ⁻¹ ⟨b, hb_lt⟩)
    have hsc_h :
        h.SameCycle ⟨b, hb_lt⟩ (σ ⟨cycleMin n (permList g) (σ⁻¹ ⟨b, hb_lt⟩).val, hlt_a⟩) := by
      have := (hsc_iff _ _).mpr hsc_g
      simpa using this
    rw [← cycleMin_eq_of_sameCycle h hsc_h, hmin]

/-- **Canonical conjugator `f ∈ Sₙ`** (`Eq. mu_def`, `main.tex:859`): for `h ∈ C_g`, the unique
permutation mapping `g^k(B_{ℓ,j}) ↦ h^k(b_{ℓ,j})` across all length-`ℓ` cycles ordered by their
minimal elements; equals `1` if `¬ IsConj g h`. -/
noncomputable def canonicalConjugator {n : ℕ} (g h : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := by
  classical
  by_cases hgh : IsConj g h
  · let out := canonConjList n (permList g) (permList h)
    have hlt_all : ∀ x : Fin n, out.getD x.val 0 < n := by
      intro x
      simp only [out, canonConjList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x.isLt, Option.map_some, Option.getD_some]
      let ℓ := cycleLen n (permList g) x.val
      let B_lt := cycleMin_lt g x
      let B : Fin n := ⟨cycleMin n (permList g) x.val, B_lt⟩
      have hB_mem : B.val ∈ leadersOfLen n (permList g) ℓ := by
        rw [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
        have hsc := cycleMin_sameCycle g x
        exact ⟨B_lt, (cycleMin_eq_of_sameCycle g hsc).symm,
          (cycleLen_eq_of_sameCycle g hsc).symm⟩
      have hj_lt : (leadersOfLen n (permList g) ℓ).idxOf B.val <
          (leadersOfLen n (permList h) ℓ).length := by
        rw [← leadersOfLen_length_eq_of_isConj hgh ℓ]
        exact List.idxOf_lt_length_of_mem hB_mem
      have hb_mem : (leadersOfLen n (permList h) ℓ).getD
          ((leadersOfLen n (permList g) ℓ).idxOf B.val) 0 ∈ leadersOfLen n (permList h) ℓ := by
        rw [List.getD_eq_getElem _ _ hj_lt]
        exact List.getElem_mem hj_lt
      have hb_lt : (leadersOfLen n (permList h) ℓ).getD
          ((leadersOfLen n (permList g) ℓ).idxOf B.val) 0 < n :=
        List.mem_range.mp (List.mem_filter.mp hb_mem).1
      let bFin : Fin n := ⟨(leadersOfLen n (permList h) ℓ).getD
        ((leadersOfLen n (permList g) ℓ).idxOf B.val) 0, hb_lt⟩
      have hpow : permPowList (permList h) ((orbitList n (permList g) B.val).idxOf x.val) bFin.val =
          ((h ^ ((orbitList n (permList g) B.val).idxOf x.val)) bFin).val :=
        permPowList_permList h _ bFin
      simpa [bFin, B, ℓ] using (hpow ▸ ((h ^ _ ) bFin).isLt)
    let f : Fin n → Fin n := fun x => ⟨out.getD x.val 0, hlt_all x⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ hEq
      have hval : out.getD x₁.val 0 = out.getD x₂.val 0 := congrArg Fin.val hEq
      simp only [out, canonConjList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range x₁.isLt, List.getElem?_range x₂.isLt, Option.map_some,
        Option.getD_some] at hval
      let ℓ₁ := cycleLen n (permList g) x₁.val
      let ℓ₂ := cycleLen n (permList g) x₂.val
      let B₁ : Fin n := ⟨cycleMin n (permList g) x₁.val, cycleMin_lt g x₁⟩
      let B₂ : Fin n := ⟨cycleMin n (permList g) x₂.val, cycleMin_lt g x₂⟩
      let j₁ := (leadersOfLen n (permList g) ℓ₁).idxOf B₁.val
      let j₂ := (leadersOfLen n (permList g) ℓ₂).idxOf B₂.val
      let k₁ := (orbitList n (permList g) B₁.val).idxOf x₁.val
      let k₂ := (orbitList n (permList g) B₂.val).idxOf x₂.val
      have hB₁_mem : B₁.val ∈ leadersOfLen n (permList g) ℓ₁ := by
        rw [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
        have hsc := cycleMin_sameCycle g x₁
        exact ⟨B₁.isLt, (cycleMin_eq_of_sameCycle g hsc).symm,
          (cycleLen_eq_of_sameCycle g hsc).symm⟩
      have hB₂_mem : B₂.val ∈ leadersOfLen n (permList g) ℓ₂ := by
        rw [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
        have hsc := cycleMin_sameCycle g x₂
        exact ⟨B₂.isLt, (cycleMin_eq_of_sameCycle g hsc).symm,
          (cycleLen_eq_of_sameCycle g hsc).symm⟩
      have hj₁_lt : j₁ < (leadersOfLen n (permList h) ℓ₁).length := by
        rw [← leadersOfLen_length_eq_of_isConj hgh ℓ₁]; exact List.idxOf_lt_length_of_mem hB₁_mem
      have hj₂_lt : j₂ < (leadersOfLen n (permList h) ℓ₂).length := by
        rw [← leadersOfLen_length_eq_of_isConj hgh ℓ₂]; exact List.idxOf_lt_length_of_mem hB₂_mem
      have hb₁_mem :
          (leadersOfLen n (permList h) ℓ₁).getD j₁ 0 ∈ leadersOfLen n (permList h) ℓ₁ := by
        rw [List.getD_eq_getElem _ _ hj₁_lt]; exact List.getElem_mem hj₁_lt
      have hb₂_mem :
          (leadersOfLen n (permList h) ℓ₂).getD j₂ 0 ∈ leadersOfLen n (permList h) ℓ₂ := by
        rw [List.getD_eq_getElem _ _ hj₂_lt]; exact List.getElem_mem hj₂_lt
      simp only [leadersOfLen, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hb₁_mem hb₂_mem
      let b₁ : Fin n := ⟨(leadersOfLen n (permList h) ℓ₁).getD j₁ 0, hb₁_mem.1⟩
      let b₂ : Fin n := ⟨(leadersOfLen n (permList h) ℓ₂).getD j₂ 0, hb₂_mem.1⟩
      have hpow_eq : (h ^ k₁) b₁ = (h ^ k₂) b₂ := by
        apply Fin.ext
        rw [← permPowList_permList h k₁ b₁, ← permPowList_permList h k₂ b₂]
        exact hval
      have hsc_b : h.SameCycle b₁ b₂ := by
        have h1 : h.SameCycle b₁ ((h ^ k₁) b₁) := ⟨(k₁ : ℤ), by simp⟩
        have h2 : h.SameCycle b₂ ((h ^ k₂) b₂) := ⟨(k₂ : ℤ), by simp⟩
        rw [hpow_eq] at h1
        exact h1.trans h2.symm
      have hb_eq : b₁ = b₂ := by
        apply Fin.ext
        have h1 := hb₁_mem.2.1
        have h2 := hb₂_mem.2.1
        have h3 := cycleMin_eq_of_sameCycle h hsc_b
        exact h1.symm.trans (h3.trans h2)
      have hℓ_eq : ℓ₁ = ℓ₂ := by
        have h1 := hb₁_mem.2.2
        have h2 := hb₂_mem.2.2
        have h3 := cycleLen_eq_of_sameCycle h hsc_b
        exact h1.symm.trans (h3.trans h2)
      have hj_eq : j₁ = j₂ := by
        have hnd_h : (leadersOfLen n (permList h) ℓ₁).Nodup := List.nodup_range.filter _
        have hbval : (leadersOfLen n (permList h) ℓ₁)[j₁]'hj₁_lt =
            (leadersOfLen n (permList h) ℓ₁)[j₂]'(hℓ_eq ▸ hj₂_lt) := by
          have := congrArg Fin.val hb_eq
          dsimp only [b₁, b₂] at this
          rw [List.getD_eq_getElem _ _ hj₁_lt, List.getD_eq_getElem _ _ hj₂_lt] at this
          simpa [hℓ_eq] using this
        have := (List.nodup_iff_injective_getElem.mp hnd_h)
          (a₁ := ⟨j₁, hj₁_lt⟩) (a₂ := ⟨j₂, hℓ_eq ▸ hj₂_lt⟩) hbval
        exact congrArg Fin.val this
      have hB_eq : B₁ = B₂ := by
        apply Fin.ext
        have hj₁_g : j₁ < (leadersOfLen n (permList g) ℓ₁).length :=
          List.idxOf_lt_length_of_mem hB₁_mem
        have hj₂_g : j₂ < (leadersOfLen n (permList g) ℓ₂).length :=
          List.idxOf_lt_length_of_mem hB₂_mem
        have hget1 : (leadersOfLen n (permList g) ℓ₁)[j₁]'hj₁_g = B₁.val :=
          List.getElem_idxOf hj₁_g
        have hget2 : (leadersOfLen n (permList g) ℓ₂)[j₂]'hj₂_g = B₂.val :=
          List.getElem_idxOf hj₂_g
        rw [← hget1, ← hget2]; simp [hℓ_eq, hj_eq]
      have hk₁_spec := orbit_idxOf_spec g B₁ x₁ (cycleMin_sameCycle g x₁).symm
      have hk₂_spec := orbit_idxOf_spec g B₂ x₂ (cycleMin_sameCycle g x₂).symm
      have hlen_B₁ : cycleLen n (permList g) B₁.val = ℓ₁ :=
        (cycleLen_eq_of_sameCycle g (cycleMin_sameCycle g x₁)).symm
      have hlen_B₂ : cycleLen n (permList g) B₂.val = ℓ₂ :=
        (cycleLen_eq_of_sameCycle g (cycleMin_sameCycle g x₂)).symm
      have hlen_b₁ : cycleLen n (permList h) b₁.val = ℓ₁ := hb₁_mem.2.2
      have hk_eq : k₁ = k₂ := by
        apply pow_injOn_cycleLen h b₁
        · rw [hlen_b₁, ← hlen_B₁]
          exact hk₁_spec.1
        · rw [hlen_b₁, hℓ_eq, ← hlen_B₂]
          exact hk₂_spec.1
        · calc (h ^ k₁) b₁ = (h ^ k₂) b₂ := hpow_eq
            _ = (h ^ k₂) b₁ := by rw [hb_eq]
      have hgx : (g ^ k₁) B₁ = (g ^ k₂) B₂ := by rw [hB_eq, hk_eq]
      rw [← hk₁_spec.2, ← hk₂_spec.2]
      exact hgx
    exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  · exact 1

theorem permList_canonicalConjugator {n : ℕ} {g h : Equiv.Perm (Fin n)} (hgh : IsConj g h) :
    permList (canonicalConjugator g h) = canonConjList n (permList g) (permList h) := by
  apply List.ext_getElem
  · simp [permList, canonConjList]
  · intro i hi1 hi2
    have hi : i < n := by simpa [permList] using hi1
    simp only [permList, List.getElem_ofFn, canonicalConjugator, dite_eq_left hgh,
      Equiv.ofBijective_apply]
    simp [List.getD_eq_getElem?_getD, hi, canonConjList]

/-- **Correctness of the canonical conjugator** (`main.tex:866`): for every `h ∈ C_g`,
`canonicalConjugator g h * g * (canonicalConjugator g h)⁻¹ = h`. -/
theorem canonicalConjugator_conj {n : ℕ} {g h : Equiv.Perm (Fin n)} (hgh : IsConj g h) :
    canonicalConjugator g h * g * (canonicalConjugator g h)⁻¹ = h := by
  let f := canonicalConjugator g h
  suffices hfg : ∀ x : Fin n, f (g x) = h (f x) by
    refine Equiv.ext fun y => ?_
    have h1 := hfg (f⁻¹ y)
    simpa [Equiv.Perm.mul_apply] using h1
  intro x
  have hsc_gx : g.SameCycle x (g x) := ⟨1, by simp⟩
  have hℓ_eq : cycleLen n (permList g) (g x).val = cycleLen n (permList g) x.val :=
    (cycleLen_eq_of_sameCycle g hsc_gx).symm
  have hB_eq : cycleMin n (permList g) (g x).val = cycleMin n (permList g) x.val :=
    (cycleMin_eq_of_sameCycle g hsc_gx).symm
  let ℓ := cycleLen n (permList g) x.val
  let B : Fin n := ⟨cycleMin n (permList g) x.val, cycleMin_lt g x⟩
  let j := (leadersOfLen n (permList g) ℓ).idxOf B.val
  let k := (orbitList n (permList g) B.val).idxOf x.val
  let k' := (orbitList n (permList g) B.val).idxOf (g x).val
  have hB_mem : B.val ∈ leadersOfLen n (permList g) ℓ := by
    rw [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq]
    have hsc := cycleMin_sameCycle g x
    exact ⟨B.isLt, (cycleMin_eq_of_sameCycle g hsc).symm, (cycleLen_eq_of_sameCycle g hsc).symm⟩
  have hj_lt : j < (leadersOfLen n (permList h) ℓ).length := by
    rw [← leadersOfLen_length_eq_of_isConj hgh ℓ]; exact List.idxOf_lt_length_of_mem hB_mem
  have hb_mem : (leadersOfLen n (permList h) ℓ).getD j 0 ∈ leadersOfLen n (permList h) ℓ := by
    rw [List.getD_eq_getElem _ _ hj_lt]; exact List.getElem_mem hj_lt
  simp only [leadersOfLen, List.mem_filter, List.mem_range, decide_eq_true_eq] at hb_mem
  let b : Fin n := ⟨(leadersOfLen n (permList h) ℓ).getD j 0, hb_mem.1⟩
  have hf_apply : ∀ y : Fin n,
      (f y).val = (canonConjList n (permList g) (permList h)).getD y.val 0 := by
    intro y
    rw [← permList_getD f y, permList_canonicalConjugator hgh]
  have hfx : f x = (h ^ k) b := by
    apply Fin.ext
    rw [hf_apply x, ← permPowList_permList h k b]
    simp [canonConjList, List.getD_eq_getElem?_getD, x.isLt, ℓ, B, j, k, b]
  have hfgx : f (g x) = (h ^ k') b := by
    apply Fin.ext
    rw [hf_apply (g x), ← permPowList_permList h k' b]
    simp only [canonConjList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (g x).isLt, Option.map_some, Option.getD_some, hℓ_eq, hB_eq]
    rfl
  have hk_spec := orbit_idxOf_spec g B x (cycleMin_sameCycle g x).symm
  have hk'_spec := orbit_idxOf_spec g B (g x) ((cycleMin_sameCycle g x).symm.trans hsc_gx)
  have hlen_B : cycleLen n (permList g) B.val = ℓ :=
    (cycleLen_eq_of_sameCycle g (cycleMin_sameCycle g x)).symm
  have hk_lt : k < ℓ := hlen_B ▸ hk_spec.1
  have hk'_lt : k' < ℓ := hlen_B ▸ hk'_spec.1
  have hgk : (g ^ (k + 1)) B = (g ^ k') B := by
    rw [pow_succ', Equiv.Perm.mul_apply, hk_spec.2, hk'_spec.2]
  rw [hfgx, hfx, ← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases hwrap : k + 1 < ℓ
  · have hkeq : k' = k + 1 :=
      pow_injOn_cycleLen g B (hlen_B.symm ▸ hk'_lt) (hlen_B.symm ▸ hwrap) hgk.symm
    rw [hkeq]
  · have hk1 : k + 1 = ℓ := by omega
    have hgℓ : (g ^ ℓ) B = B := by rw [← hlen_B]; exact pow_cycleLen_apply g B
    have hk'0 : k' = 0 :=
      pow_injOn_cycleLen g B (hlen_B.symm ▸ hk'_lt) (hlen_B.symm ▸ cycleLen_pos g x)
        (by rw [← hgk, hk1, hgℓ]; simp)
    rw [hk'0, hk1]
    have hhℓ : (h ^ ℓ) b = b := by rw [← hb_mem.2.2]; exact pow_cycleLen_apply h b
    simpa using hhℓ.symm

/-- The centralizer subgroup `E_g = {b ∈ Sₙ : g * b = b * g}` as a `Finset`. -/
def centralizerFinset {n : ℕ} (g : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun b => g * b = b * g

theorem mem_centralizerFinset {n : ℕ} {g b : Equiv.Perm (Fin n)} :
    b ∈ centralizerFinset g ↔ g * b = b * g := by
  simp [centralizerFinset]

theorem card_centralizerFinset {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (centralizerFinset g).card = centralizerSize g := by
  classical
  rw [← nat_card_centralizer_eq_centralizerSize g, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext b
  simp only [centralizerFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]

/-- **Orbit–stabilizer decomposition** (`main.tex:786-789`): every `e ∈ Sₙ` decomposes uniquely as
`e = canonicalConjugator g h * b` with `h ∈ conjClassFinset g` and `b ∈ centralizerFinset g`. -/
theorem orbitStabilizer_sum_eq {n : ℕ} {α : Type*} [AddCommMonoid α] (g : Equiv.Perm (Fin n))
    (F : Equiv.Perm (Fin n) → α) :
    ∑ e : Equiv.Perm (Fin n), F e =
      ∑ h ∈ conjClassFinset g, ∑ b ∈ centralizerFinset g,
        F (canonicalConjugator g h * b) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun e => (e * g * e⁻¹, (canonicalConjugator g (e * g * e⁻¹))⁻¹ * e))
    (fun p => canonicalConjugator g p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro e _
    have hconj : IsConj g (e * g * e⁻¹) := isConj_iff.mpr ⟨e, rfl⟩
    refine Finset.mem_product.mpr ⟨mem_conjClassFinset.mpr hconj,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hf := canonicalConjugator_conj hconj
    calc g * ((canonicalConjugator g (e * g * e⁻¹))⁻¹ * e)
        = (canonicalConjugator g (e * g * e⁻¹))⁻¹ *
            ((canonicalConjugator g (e * g * e⁻¹) * g * (canonicalConjugator g (e * g * e⁻¹))⁻¹) *
              canonicalConjugator g (e * g * e⁻¹)) *
            ((canonicalConjugator g (e * g * e⁻¹))⁻¹ * e) := by
          group
      _ = (canonicalConjugator g (e * g * e⁻¹))⁻¹ * (e * g * e⁻¹) * e := by rw [hf]; group
      _ = (canonicalConjugator g (e * g * e⁻¹))⁻¹ * e * g := by group
  · intro _ _; exact Finset.mem_univ _
  · intro e _; simp
  · rintro ⟨h, b⟩ hhb
    rcases Finset.mem_product.mp hhb with ⟨hh, hb⟩
    have hconj : IsConj g h := mem_conjClassFinset.mp hh
    have hcomm : g * b = b * g := (Finset.mem_filter.mp hb).2
    have h1 : canonicalConjugator g h * b * g * (canonicalConjugator g h * b)⁻¹ = h := by
      calc canonicalConjugator g h * b * g * (canonicalConjugator g h * b)⁻¹
          = canonicalConjugator g h * (b * g) * b⁻¹ * (canonicalConjugator g h)⁻¹ := by group
        _ = canonicalConjugator g h * (g * b) * b⁻¹ * (canonicalConjugator g h)⁻¹ := by rw [hcomm]
        _ = canonicalConjugator g h * g * (canonicalConjugator g h)⁻¹ := by group
        _ = h := canonicalConjugator_conj hconj
    exact Prod.ext h1 (by rw [h1]; group)
  · intro e _; simp

/-! ### Part 4: Polynomial-time proof of `canonConjList` -/

theorem computableInPolyTime_permPowList :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => permPowList p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by
  unfold permPowList
  have hstep : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.getD q.2 0)
      (encPair (encList encUnary) encUnary) encUnary := by fun_prop
  have hbound_val : ∀ (p : List ℕ) (x i : ℕ),
      (fun y => p.getD y 0)^[i] x ≤ (encList encUnary p).length + x := by
    intro p x i
    induction i with
    | zero => simp
    | succ i _ =>
      rw [Function.iterate_succ_apply']
      set y := (fun z => p.getD z 0)^[i] x
      by_cases hy : y < p.length
      · rw [List.getD_eq_getElem _ _ hy]
        have hmem := List.getElem_mem hy
        have hel := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
          p _ hmem
        simp only [encUnary_apply, List.length_replicate] at hel
        omega
      · rw [List.getD_eq_default _ _ (not_lt.mp hy)]; omega
  refine ComputableInPolyTime.iterateWith
    (encIn := encPair (encPair (encList encUnary) encUnary) encUnary)
    (encState := encUnary) (encPar := encList encUnary)
    (par := fun p => p.1.1) (count := fun p => p.1.2) (init := fun p => p.2)
    (step := fun p y => p.getD y 0)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep
    (bound := fun p => (encList encUnary p.1.1).length + p.2)
    (by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      simp only [length_encPair, encUnary_apply, List.length_replicate, one_mul, pow_one]
      omega)
    (fun p i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact hbound_val p.1.1 p.2 i)

theorem computableInPolyTime_orbitList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => orbitList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  unfold orbitList
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  exact computableInPolyTime_permPowList.comp
    (((((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))

private theorem computableInPolyTime_cycleFilter :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ =>
        (List.range p.1.1).filter fun y => (orbitList p.1.1 p.1.2 p.2).contains y)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have hcont : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => (orbitList q.1.1.1 q.1.1.2 q.1.2).any (fun z => z == q.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary) encBool :=
    ComputableInPolyTime.anyWithInput
      (computableInPolyTime_orbitList.comp (ComputableInPolyTime.fst _ _))
      (by fun_prop)
  have hcontains_eq : ∀ (l : List ℕ) (a : ℕ), l.contains a = l.any (fun z => z == a) := by
    intro l a
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨z, hz, hza⟩ => hza ▸ hz⟩
  exact hcont.of_enc_eq fun q => by
    congr 1
    exact hcontains_eq _ _

theorem computableInPolyTime_cycleMin :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => cycleMin p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
  ComputableInPolyTime.listHeadDWithInput computableInPolyTime_cycleFilter (by fun_prop)

theorem computableInPolyTime_cycleLen :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => cycleLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
  (ComputableInPolyTime.length encUnary).comp computableInPolyTime_cycleFilter

theorem computableInPolyTime_leadersOfLen :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => leadersOfLen p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) := by
  unfold leadersOfLen
  have hrange : ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => List.range p.1.1)
      (encPair (encPair encUnary (encList encUnary)) encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.filterWithInput hrange ?_
  let encQ := encPair (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary
  have hmin : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => cycleMin q.1.1.1 q.1.1.2 q.2) encQ encUnary :=
    computableInPolyTime_cycleMin.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have hlen : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => cycleLen q.1.1.1 q.1.1.2 q.2) encQ encUnary :=
    computableInPolyTime_cycleLen.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => cycleMin q.1.1.1 q.1.1.2 q.2 == q.2) encQ encBool :=
    ComputableInPolyTime.unary_beq hmin (ComputableInPolyTime.snd _ _)
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => cycleLen q.1.1.1 q.1.1.2 q.2 == q.1.2) encQ encBool :=
    ComputableInPolyTime.unary_beq hlen
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hand : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite (fun p : Bool × Bool => p.1 && p.2)
  exact (hand.comp (h1.prod h2)).of_enc_eq fun q => by
    congr 1

private theorem computableInPolyTime_canonConjK :
    ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        (orbitList q.1.1.1 q.1.1.2 (cycleMin q.1.1.1 q.1.1.2 q.2)).idxOf q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary := by
  have hng : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encPair encUnary (encList encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    ComputableInPolyTime.snd _ _
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => cycleMin q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    (computableInPolyTime_cycleMin.comp (hng.prod hx)).of_enc_eq fun _ => rfl
  have horb : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        orbitList q.1.1.1 q.1.1.2 (cycleMin q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) :=
    (computableInPolyTime_orbitList.comp (hng.prod hB)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.idxOfWithInput horb hx

private theorem computableInPolyTime_canonConjB :
    ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        (leadersOfLen q.1.1.1 q.1.2 (cycleLen q.1.1.1 q.1.1.2 q.2)).getD
          ((leadersOfLen q.1.1.1 q.1.1.2 (cycleLen q.1.1.1 q.1.1.2 q.2)).idxOf
            (cycleMin q.1.1.1 q.1.1.2 q.2)) 0)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary := by
  have hng : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encPair encUnary (encList encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hnh : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => (q.1.1.1, q.1.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encPair encUnary (encList encUnary)) :=
    (((ComputableInPolyTime.fst _ _).comp hng).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl
  have hx : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    ComputableInPolyTime.snd _ _
  have hℓ : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => cycleLen q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    (computableInPolyTime_cycleLen.comp (hng.prod hx)).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => cycleMin q.1.1.1 q.1.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    (computableInPolyTime_cycleMin.comp (hng.prod hx)).of_enc_eq fun _ => rfl
  have hLg : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        leadersOfLen q.1.1.1 q.1.1.2 (cycleLen q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) :=
    (computableInPolyTime_leadersOfLen.comp (hng.prod hℓ)).of_enc_eq fun _ => rfl
  have hLh : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        leadersOfLen q.1.1.1 q.1.2 (cycleLen q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) :=
    (computableInPolyTime_leadersOfLen.comp (hnh.prod hℓ)).of_enc_eq fun _ => rfl
  have hj : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        (leadersOfLen q.1.1.1 q.1.1.2 (cycleLen q.1.1.1 q.1.1.2 q.2)).idxOf
          (cycleMin q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      encUnary :=
    ComputableInPolyTime.idxOfWithInput hLg hB
  exact ComputableInPolyTime.listGetDWithInput hLh hj 0

theorem computableInPolyTime_canonConjList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => canonConjList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  have hrange : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => List.range p.1.1)
      (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hh : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) (encList encUnary)) encUnary)
      (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hbody :=
    (computableInPolyTime_permPowList.comp
      ((hh.prod computableInPolyTime_canonConjK).prod computableInPolyTime_canonConjB)).of_enc_eq
      (g := fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
        let ℓ := cycleLen q.1.1.1 q.1.1.2 q.2
        let B := cycleMin q.1.1.1 q.1.1.2 q.2
        let j := (leadersOfLen q.1.1.1 q.1.1.2 ℓ).idxOf B
        let k := (orbitList q.1.1.1 q.1.1.2 B).idxOf q.2
        let b := (leadersOfLen q.1.1.1 q.1.2 ℓ).getD j 0
        permPowList q.1.2 k b)
      fun _ => rfl
  exact ComputableInPolyTime.mapWithInput hrange hbody

end Papers.arxiv_2501_12579
