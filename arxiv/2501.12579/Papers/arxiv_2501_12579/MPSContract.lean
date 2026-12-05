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

public import Papers.arxiv_2501_12579.MPO
public import Papers.arxiv_2501_12579.PermAlgorithms
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import TauCeti.GroupTheory.Perm.Partition

/-!
# Lossless Integer MPS Contraction Primitives and Polynomial-Time Certificates

This module defines the input decoders and lossless integer Matrix Product State (MPS) contraction
primitives used in Lemma 5 (`lemma:MNrule`, `main.tex:1025-1059`) of
Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`), together with their semantic API lemmas and
`ComputableInPolyTime` certificates.

## Main definitions

* `encCharInput`: standard encoding of `(partList lam, permList g)` as a pair of lists of unary
  natural numbers.
* `partList`, `betaBitsList`, `permCycleLengthsDesc`: polynomial-time input decoders.
* `buildSuffixDimsStep`, `suffixBondDims`, `mpsEntryStep`, `psiMPSEntryInt`, `mpsSiteStepCore`,
  `mpsSiteStep`, `mpsContractList`: exact integer MPS contraction primitives.

## Main results

* `permCycleLengthsDesc_coe_multiset`: `permCycleLengthsDesc n (permList g)` has multiset equal to
  `g.partition.parts`.
* `computableInPolyTime_betaBitsList`, `computableInPolyTime_permCycleLengthsDesc`,
  `computableInPolyTime_suffixBondDims`, `computableInPolyTime_mpsContractList`: polynomial-time
  certificates for all contraction building blocks.
-/

public section

namespace Papers.arxiv_2501_12579

open Turing.MultiTapeTM

/-! ### Part 1: Input representation, beta-bits, and descending cycle lengths -/

/-- Standard encoding of a character-computation input `(partList lam, permList g)` as a pair of
lists of unary-encoded natural numbers. -/
abbrev encCharInput : (List ℕ × List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)

theorem length_encCharInput (a : List ℕ × List ℕ) :
    (encCharInput a).length =
      2 * (encList encUnary a.1).length + 1 + (encList encUnary a.2).length :=
  length_encPair a

/-- Canonical descending list of parts representing a partition `λ ⊢ n`. -/
def partList {n : ℕ} (lam : n.Partition) : List ℕ :=
  lam.parts.sort (· ≥ ·)

theorem length_partList_le {n : ℕ} (lam : n.Partition) : (partList lam).length ≤ n := by
  have hlen : (partList lam).length = lam.parts.card := Multiset.length_sort _
  have hcard : lam.parts.card ≤ lam.parts.sum := by
    simpa using Multiset.card_nsmul_le_sum (fun a ha => lam.parts_pos ha)
  have hsum := lam.parts_sum
  omega

theorem partList_mem_le {n : ℕ} (lam : n.Partition) {x : ℕ} (hx : x ∈ partList lam) : x ≤ n :=
  lam.le_of_mem_parts ((Multiset.mem_sort (· ≥ ·)).mp hx)

theorem length_encList_partList {n : ℕ} (lam : n.Partition) :
    (encList encUnary (partList lam)).length ≤ n * (2 * n + 1) := by
  have h := Turing.MultiTapeTM.length_encList_le encUnary (partList lam) (b := n) (fun x hx => by
    simp only [encUnary_apply, List.length_replicate]
    exact partList_mem_le lam hx)
  exact h.trans (Nat.mul_le_mul_right _ (length_partList_le lam))

theorem length_encCharInput_valid {n : ℕ} (lam : n.Partition) (g : Equiv.Perm (Fin n)) :
    (encCharInput (partList lam, permList g)).length ≤ 3 * (n * (2 * n + 1)) + 1 := by
  simp only [length_encCharInput]
  have h1 := length_encList_partList lam
  have h2 := length_encList_permList g
  omega

/-- Compute the `2n`-bit Frobenius shift string `x_{λ + τ}` from `n` and the part list `λ`. -/
def betaBitsList (n : ℕ) (lamParts : List ℕ) : List Bool :=
  let betas := (List.range n).map fun j => lamParts.getD j 0 + (n - 1 - j)
  (List.range (2 * n)).map fun i => betas.any (fun b => b == i)

theorem betaBitsList_length (n : ℕ) (lamParts : List ℕ) :
    (betaBitsList n lamParts).length = 2 * n := by
  simp [betaBitsList]

theorem betaBitsList_getD {n : ℕ} (lam : n.Partition) (i : Fin (2 * n)) :
    (betaBitsList n (partList lam)).getD i.val false = betaBitString lam i := by
  have hi : i.val < (betaBitsList n (partList lam)).length := by
    rw [betaBitsList_length]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [betaBitString_eq_true_iff, betaSupport_eq_image, Finset.mem_image]
  simp only [betaBitsList, List.getElem_map, List.getElem_range, List.any_eq_true, List.mem_map,
    List.mem_range, beq_iff_eq, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, hEq⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition]
    exact_mod_cast hEq
  · rintro ⟨j, hj⟩
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition] at hj
    have hnat : (partList lam).getD j.val 0 + (n - 1 - j.val) = i.val := Int.ofNat.inj hj
    exact ⟨_, ⟨j.val, j.isLt, rfl⟩, hnat⟩

theorem computableInPolyTime_betaBitsList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => betaBitsList p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encBool) := by
  unfold betaBitsList
  have hbetas : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range p.1).map fun j => p.2.getD j 0 + (p.1 - 1 - j))
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
    refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
    have hget : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0
    have hsub : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × ℕ => q.1.1 - 1 - q.2)
        (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by
      fun_prop
    exact ComputableInPolyTime.unary_add' hget hsub
  have h2n : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range (2 * p.1))
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
    fun_prop
  refine ComputableInPolyTime.mapWithInput h2n ?_
  exact ComputableInPolyTime.anyWithInput
    (hbetas.comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd _ _)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))

/-- Extract the descending list of cycle lengths of a permutation list `p` on `{0, ..., n - 1}`. -/
def permCycleLengthsDesc (n : ℕ) (p : List ℕ) : List ℕ :=
  (List.range n).reverse.flatMap fun k =>
    List.replicate (leadersOfLen n p (k + 1)).length (k + 1)

theorem length_leadersOfLen_eq_count {n : ℕ} (g : Equiv.Perm (Fin n)) (ℓ : ℕ) :
    (leadersOfLen n (permList g) ℓ).length = g.partition.parts.count ℓ := by
  let m : Fin n → ℕ := fun x => cycleMin n (permList g) x.val
  have hm : ∀ x y : Fin n, g.SameCycle x y ↔ m x = m y := by
    intro x y
    constructor
    · exact cycleMin_eq_of_sameCycle g
    · intro hEq
      have hx := cycleMin_sameCycle g x
      have hy := cycleMin_sameCycle g y
      have hfin : (⟨m x, cycleMin_lt g x⟩ : Fin n) = ⟨m y, cycleMin_lt g y⟩ := Fin.ext hEq
      exact hx.trans (hfin ▸ hy.symm)
  have hparts :
      g.partition.parts =
        (Finset.univ.image m).val.map fun c =>
          (Finset.univ.filter fun x : Fin n => m x = c).card := by
    rw [← Equiv.Perm.fullCycleType_def]
    convert Equiv.Perm.fullCycleType_eq_map_card_filter g m hm
  rw [hparts, Multiset.count_map]
  have hnd : (leadersOfLen n (permList g) ℓ).Nodup := leadersOfLen_nodup n (permList g) ℓ
  rw [← List.toFinset_card_of_nodup hnd]
  have hset_eq :
      (leadersOfLen n (permList g) ℓ).toFinset =
        (Finset.univ.image m).filter fun c =>
          (Finset.univ.filter fun x : Fin n => m x = c).card = ℓ := by
    ext b
    rw [List.mem_toFinset, mem_leadersOfLen_iff]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hb, hmin, hlen⟩
      refine ⟨⟨⟨b, hb⟩, hmin⟩, ?_⟩
      have hfilt :
          (Finset.univ.filter fun x : Fin n => m x = b) =
            (Finset.univ.filter fun x : Fin n => g.SameCycle ⟨b, hb⟩ x) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hm ⟨b, hb⟩ x, show m ⟨b, hb⟩ = b from hmin, eq_comm]
      rw [hfilt, ← cycleLen_eq_card g ⟨b, hb⟩]
      exact hlen
    · rintro ⟨⟨x, hmx⟩, hcard⟩
      have hb : b < n := hmx ▸ cycleMin_lt g x
      have hsc_xb : g.SameCycle x ⟨b, hb⟩ := by
        have := cycleMin_sameCycle g x
        have hfin : (⟨cycleMin n (permList g) x.val, cycleMin_lt g x⟩ : Fin n) = ⟨b, hb⟩ :=
          Fin.ext hmx
        rwa [hfin] at this
      have hmin : cycleMin n (permList g) b = b := by
        have := cycleMin_eq_of_sameCycle g hsc_xb
        exact this.symm.trans hmx
      have hfilt :
          (Finset.univ.filter fun y : Fin n => m y = b) =
            (Finset.univ.filter fun y : Fin n => g.SameCycle ⟨b, hb⟩ y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hm ⟨b, hb⟩ y, show m ⟨b, hb⟩ = b from hmin, eq_comm]
      refine ⟨hb, hmin, ?_⟩
      rw [cycleLen_eq_card g ⟨b, hb⟩, ← hfilt]
      exact hcard
  rw [hset_eq]
  change ((Finset.univ.image m).filter fun c =>
      (Finset.univ.filter fun x : Fin n => m x = c).card = ℓ).val.card = _
  rw [Finset.filter_val]
  congr 1
  refine Multiset.filter_congr fun _ _ => eq_comm

private theorem count_flatMap_replicate_range_reverse (f : ℕ → ℕ) (n ℓ : ℕ) :
    ((List.range n).reverse.flatMap fun k => List.replicate (f (k + 1)) (k + 1)).count ℓ =
      if 1 ≤ ℓ ∧ ℓ ≤ n then f ℓ else 0 := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, List.flatMap_nil, List.count_nil]
    rw [ite_eq_right (by omega : ¬(1 ≤ ℓ ∧ ℓ ≤ 0))]
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.count_append, List.count_replicate, ih]
    by_cases hEq : ℓ = m + 1
    · subst hEq
      have hnot : ¬(1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
      have hyes : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
      rw [ite_eq_right hnot, ite_eq_left hyes]
      simp
    · have hne : (m + 1 == ℓ) = false := beq_false_of_ne (Ne.symm hEq)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, zero_add]
      by_cases h1 : 1 ≤ ℓ ∧ ℓ ≤ m
      · have h2 : 1 ≤ ℓ ∧ ℓ ≤ m + 1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2]
      · have h2 : ¬(1 ≤ ℓ ∧ ℓ ≤ m + 1) := by omega
        rw [ite_eq_right h1, ite_eq_right h2]

theorem permCycleLengthsDesc_coe_multiset {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ((permCycleLengthsDesc n (permList g) : List ℕ) : Multiset ℕ) = g.partition.parts := by
  ext ℓ
  rw [Multiset.coe_count, permCycleLengthsDesc,
    count_flatMap_replicate_range_reverse (fun r => (leadersOfLen n (permList g) r).length)]
  split_ifs with hrange
  · exact length_leadersOfLen_eq_count g ℓ
  · symm
    rw [Multiset.count_eq_zero]
    intro hmem
    have hpos : 0 < ℓ := g.partition.parts_pos hmem
    have hle : ℓ ≤ n := by simpa [Fintype.card_fin] using g.partition.le_of_mem_parts hmem
    omega

theorem permCycleLengthsDesc_length {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (permCycleLengthsDesc n (permList g)).length = numCycles g := by
  rw [numCycles_eq_card_parts, ← permCycleLengthsDesc_coe_multiset g, Multiset.coe_card]

theorem permCycleLengthsDesc_bondDim_eq {n : ℕ} (g : Equiv.Perm (Fin n)) :
    listBondDim (· + 2) (permCycleLengthsDesc n (permList g)) =
      listBondDim (· + 2) (cycleLengths g) := by
  rw [listBondDim_eq_prod, listBondDim_eq_prod]
  have h1 : ((permCycleLengthsDesc n (permList g)).map (· + 2)).prod =
      (g.partition.parts.map (· + 2)).prod := by
    rw [← permCycleLengthsDesc_coe_multiset g, Multiset.map_coe, Multiset.prod_coe]
  rw [h1, map_cycleLengths_prod]

theorem computableInPolyTime_permCycleLengthsDesc :
    ComputableInPolyTime (fun p : ℕ × List ℕ => permCycleLengthsDesc p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold permCycleLengthsDesc
  have hrev : ComputableInPolyTime (fun p : ℕ × List ℕ => (List.range p.1).reverse)
      (encPair encUnary (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.listReverseWithInput (by fun_prop)
  refine ComputableInPolyTime.flatMapWithInput hrev ?_
  have hsucc : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => q.2 + 1)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 1)
  have hlen : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => (leadersOfLen q.1.1 q.1.2 (q.2 + 1)).length)
      (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary :=
    (ComputableInPolyTime.length encUnary).comp
      (computableInPolyTime_leadersOfLen.comp ((ComputableInPolyTime.fst _ _).prod hsucc))
  exact ComputableInPolyTime.replicate hlen hsucc

/-! ### Part 2: Suffix bond dimensions, MPS site entries, and site contraction primitives -/

/-- Fold step accumulating suffix bond dimensions capped at `pad + 1`. -/
def buildSuffixDimsStep (pad : ℕ) (acc : ℕ × List (ℕ × ℕ)) (ℓ : ℕ) : ℕ × List (ℕ × ℕ) :=
  (min (pad + 1) ((ℓ + 2) * acc.1), (ℓ, acc.1) :: acc.2)

/-- Compute `(min (pad + 1) (listBondDim (· + 2) ν), [(ν_j, D_{tail,j})])` in a single reverse
fold so every suffix bond dimension is capped at `pad + 1`. -/
def suffixBondDims (pad : ℕ) (ν : List ℕ) : ℕ × List (ℕ × ℕ) :=
  ν.reverse.foldl (buildSuffixDimsStep pad) (1, [])

theorem suffixBondDims_nil (pad : ℕ) : suffixBondDims pad [] = (1, []) := by rfl

theorem suffixBondDims_cons (pad ℓ : ℕ) (tl : List ℕ) :
    suffixBondDims pad (ℓ :: tl) =
      (min (pad + 1) ((ℓ + 2) * (suffixBondDims pad tl).1),
        (ℓ, (suffixBondDims pad tl).1) :: (suffixBondDims pad tl).2) := by
  simp [suffixBondDims, buildSuffixDimsStep]

theorem suffixBondDims_fst_eq (pad : ℕ) (ν : List ℕ)
    (hle : listBondDim (· + 2) ν ≤ pad) :
    (suffixBondDims pad ν).1 = listBondDim (· + 2) ν := by
  induction ν with
  | nil => rfl
  | cons ℓ tl ih =>
    have htl_le : listBondDim (· + 2) tl ≤ pad := by
      have h1 : listBondDim (· + 2) tl ≤ (ℓ + 2) * listBondDim (· + 2) tl :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [listBondDim_cons] at hle
      exact h1.trans hle
    rw [suffixBondDims_cons]
    dsimp only
    rw [ih htl_le, listBondDim_cons]
    rw [listBondDim_cons] at hle
    exact Nat.min_eq_right (by omega)

theorem listBondDim_add_two_pos (ν : List ℕ) : 0 < listBondDim (· + 2) ν := by
  induction ν with
  | nil => rw [listBondDim_nil]; omega
  | cons ℓ tl ih =>
    rw [listBondDim_cons]
    exact Nat.mul_pos (by omega) ih

/-- Single mixed-radix step tracing `(sgn, bit, a, b)` through one MPO layer `(ℓ, dTail)`. -/
def mpsEntryStep (st : (ℤ × Bool) × (ℕ × ℕ)) (p : ℕ × ℕ) : (ℤ × Bool) × (ℕ × ℕ) :=
  let ℓ := p.1
  let dTail := p.2
  let a₁ := st.2.1 / dTail
  let a₂ := st.2.1 % dTail
  let b₁ := st.2.2 / dTail
  let b₂ := st.2.2 % dTail
  ((st.1.1 * mpoStepSign ℓ a₁ b₁ st.1.2, mpoStepBit ℓ a₁ b₁ st.1.2), (a₂, b₂))

/-- Exact integer site-tensor entry `A^{(s)}_{y}(a, b) ∈ {-1, 0, 1}` of the character MPS. -/
def psiMPSEntryInt (x0s : Bool) (pairs : List (ℕ × ℕ)) (y : Bool) (a b : ℕ) : ℤ :=
  let res := pairs.foldl mpsEntryStep ((1, y), (a, b))
  if res.1.2 = x0s then res.1.1 else 0

private theorem foldl_mpsEntryStep_mul (pairs : List (ℕ × ℕ)) (c sgn : ℤ) (y : Bool) (a b : ℕ) :
    (pairs.foldl mpsEntryStep ((c * sgn, y), (a, b))).1.1 =
      c * (pairs.foldl mpsEntryStep ((sgn, y), (a, b))).1.1 ∧
    (pairs.foldl mpsEntryStep ((c * sgn, y), (a, b))).1.2 =
      (pairs.foldl mpsEntryStep ((sgn, y), (a, b))).1.2 := by
  induction pairs generalizing sgn y a b with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, mpsEntryStep, mul_assoc]
    exact ih _ _ _ _

private theorem foldl_mpsEntryStep_natAbs_le (pairs : List (ℕ × ℕ)) (sgn : ℤ) (y : Bool)
    (a b : ℕ) (hs : sgn.natAbs ≤ 1) :
    (pairs.foldl mpsEntryStep ((sgn, y), (a, b))).1.1.natAbs ≤ 1 ∧
      (pairs.foldl mpsEntryStep ((sgn, y), (a, b))).2.1 ≤ a ∧
      (pairs.foldl mpsEntryStep ((sgn, y), (a, b))).2.2 ≤ b := by
  induction pairs generalizing sgn y a b with
  | nil => exact ⟨hs, le_rfl, le_rfl⟩
  | cons p tl ih =>
    simp only [List.foldl_cons, mpsEntryStep]
    have hmul : (sgn * mpoStepSign p.1 (a / p.2) (b / p.2) y).natAbs ≤ 1 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hs (mpoStepSign_natAbs_le_one p.1 (a / p.2) (b / p.2) y)
    have hres := ih (sgn * mpoStepSign p.1 (a / p.2) (b / p.2) y)
      (mpoStepBit p.1 (a / p.2) (b / p.2) y) (a % p.2) (b % p.2) hmul
    exact ⟨hres.1, hres.2.1.trans (Nat.mod_le a p.2), hres.2.2.trans (Nat.mod_le b p.2)⟩

theorem psiMPSEntryInt_natAbs_le_one (x0s : Bool) (pairs : List (ℕ × ℕ)) (y : Bool) (a b : ℕ) :
    (psiMPSEntryInt x0s pairs y a b).natAbs ≤ 1 := by
  unfold psiMPSEntryInt
  dsimp only
  split_ifs
  · exact (foldl_mpsEntryStep_natAbs_le pairs 1 y a b le_rfl).1
  · simp

theorem psiMPSEntryInt_nil (x0s : Bool) (y : Bool) (a b : ℕ) :
    psiMPSEntryInt x0s [] y a b = if y = x0s then 1 else 0 := by rfl

theorem psiMPSEntryInt_cons (x0s : Bool) (ℓ dTail : ℕ) (tl : List (ℕ × ℕ))
    (y : Bool) (a b : ℕ) :
    psiMPSEntryInt x0s ((ℓ, dTail) :: tl) y a b =
      mpoStepSign ℓ (a / dTail) (b / dTail) y *
        psiMPSEntryInt x0s tl (mpoStepBit ℓ (a / dTail) (b / dTail) y) (a % dTail) (b % dTail) := by
  dsimp only [psiMPSEntryInt]
  rw [List.foldl_cons, mpsEntryStep]
  dsimp only
  rw [one_mul]
  have hmul := foldl_mpsEntryStep_mul tl (mpoStepSign ℓ (a / dTail) (b / dTail) y) 1
    (mpoStepBit ℓ (a / dTail) (b / dTail) y) (a % dTail) (b % dTail)
  rw [mul_one] at hmul
  rw [hmul.2, hmul.1]
  split_ifs <;> simp

/-- Core single-site matrix-vector product given pre-extracted site bits `(x0s, ys)`. -/
def mpsSiteStepCore (D : ℕ) (pairs : List (ℕ × ℕ)) (x0s ys : Bool) (vec : List ℤ) : List ℤ :=
  (List.range D).map fun b =>
    ((List.range D).map fun a =>
      vec.getD a 0 * psiMPSEntryInt x0s pairs ys a b).sum

/-- One site-contraction step multiplying the running bond vector `vec` by site `s`'s transfer
matrix `A^{(s)}_{beta_s}`. -/
def mpsSiteStep (n D : ℕ) (pairs : List (ℕ × ℕ)) (betaBits : List Bool)
    (vec : List ℤ) (s : ℕ) : List ℤ :=
  mpsSiteStepCore D pairs (decide (s < n)) (betaBits.getD s false) vec

theorem mpsSiteStep_length (n D : ℕ) (pairs : List (ℕ × ℕ)) (betaBits : List Bool)
    (vec : List ℤ) (s : ℕ) :
    (mpsSiteStep n D pairs betaBits vec s).length = D := by
  simp [mpsSiteStep, mpsSiteStepCore]

theorem mpsSiteStep_getD {n D : ℕ} (pairs : List (ℕ × ℕ)) (betaBits : List Bool)
    (vec : List ℤ) (s b : ℕ) (hb : b < D) :
    (mpsSiteStep n D pairs betaBits vec s).getD b 0 =
      ((List.range D).map fun a =>
        vec.getD a 0 * psiMPSEntryInt (decide (s < n)) pairs (betaBits.getD s false) a b).sum := by
  have hlen : (mpsSiteStep n D pairs betaBits vec s).length = D :=
    mpsSiteStep_length n D pairs betaBits vec s
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hb)]
  simp [mpsSiteStep, mpsSiteStepCore]

/-- Contract the exact integer MPS of bond dimension `D` across all `2n` sites and extract the
right-boundary amplitude. -/
def mpsContractList (n D : ℕ) (pairs : List (ℕ × ℕ)) (betaBits : List Bool) : ℤ :=
  let initVec : List ℤ := 1 :: List.replicate (D - 1) 0
  let finalVec := (List.range (2 * n)).foldl (mpsSiteStep n D pairs betaBits) initVec
  finalVec.getD (D - 1) 0

theorem mpsContractList_eq_foldl (n D : ℕ) (pairs : List (ℕ × ℕ)) (betaBits : List Bool) :
    mpsContractList n D pairs betaBits =
      ((List.range (2 * n)).foldl (mpsSiteStep n D pairs betaBits)
        (1 :: List.replicate (D - 1) 0)).getD (D - 1) 0 := by rfl

/-! ### Part 3: Polynomial-time certificates for the contraction primitives -/

private theorem computableInPolyTime_mpoStepSign :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool => mpoStepSign q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encIntBin := by
  let f : ((ℕ × ℕ) × ℕ) × Bool → ℤ := fun q =>
    let ℓ := q.1.1.1; let a := q.1.1.2; let b := q.1.2; let y := q.2
    if a = 0 ∧ b = 0 then 1
    else if a = ℓ + 1 ∧ b = ℓ + 1 then 1
    else if a = 0 ∧ b = 1 then if !y then 1 else 0
    else if 1 ≤ a ∧ a < ℓ ∧ b = a + 1 then if y then -1 else 1
    else if a = ℓ ∧ b = ℓ + 1 then if y then 1 else 0
    else 0
  have hf : ComputableInPolyTime f
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encIntBin := by
    dsimp only [f]; fun_prop
  refine hf.of_enc_eq fun q => congrArg encIntBin ?_
  rcases q with ⟨⟨⟨ℓ, a⟩, b⟩, y⟩
  dsimp only [f]
  by_cases h1 : a = 0 ∧ b = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp [mpoStepSign_zero_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : a = ℓ + 1 ∧ b = ℓ + 1
    · rcases h2 with ⟨rfl, rfl⟩; simp [mpoStepSign_top_top]
    · rw [ite_eq_right h2]
      by_cases h3 : a = 0 ∧ b = 1
      · rcases h3 with ⟨rfl, rfl⟩; simp [mpoStepSign_zero_one]
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ a ∧ a < ℓ ∧ b = a + 1
        · rcases h4 with ⟨ha1, hal, rfl⟩; simp [ha1, hal, mpoStepSign_mid ha1 hal]
        · rw [ite_eq_right h4]
          by_cases h5 : a = ℓ ∧ b = ℓ + 1
          · rcases h5 with ⟨rfl, rfl⟩
            have ha : 0 < a := by omega
            simp [mpoStepSign_last ha]
          · rw [ite_eq_right h5, mpoStepSign_else h1 h2 h3 h4 h5]

private theorem computableInPolyTime_mpoStepBit :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × Bool => mpoStepBit q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encBool := by
  let f : ((ℕ × ℕ) × ℕ) × Bool → Bool := fun q =>
    let ℓ := q.1.1.1; let a := q.1.1.2; let b := q.1.2; let y := q.2
    if a = 0 ∧ b = 0 then y
    else if a = ℓ + 1 ∧ b = ℓ + 1 then y
    else if a = 0 ∧ b = 1 then true
    else if 1 ≤ a ∧ a < ℓ ∧ b = a + 1 then y
    else if a = ℓ ∧ b = ℓ + 1 then false
    else false
  have hf : ComputableInPolyTime f
      (encPair (encPair (encPair encUnary encUnary) encUnary) encBool) encBool := by
    dsimp only [f]; fun_prop
  refine hf.of_enc_eq fun q => congrArg encBool ?_
  rcases q with ⟨⟨⟨ℓ, a⟩, b⟩, y⟩
  dsimp only [f]
  by_cases h1 : a = 0 ∧ b = 0
  · rcases h1 with ⟨rfl, rfl⟩; simp [mpoStepBit_zero_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : a = ℓ + 1 ∧ b = ℓ + 1
    · rcases h2 with ⟨rfl, rfl⟩; simp [mpoStepBit_top_top]
    · rw [ite_eq_right h2]
      by_cases h3 : a = 0 ∧ b = 1
      · rcases h3 with ⟨rfl, rfl⟩; simp [mpoStepBit_zero_one]
      · rw [ite_eq_right h3]
        by_cases h4 : 1 ≤ a ∧ a < ℓ ∧ b = a + 1
        · rcases h4 with ⟨ha1, hal, rfl⟩; simp [ha1, hal, mpoStepBit_mid ha1 hal]
        · rw [ite_eq_right h4]
          by_cases h5 : a = ℓ ∧ b = ℓ + 1
          · rcases h5 with ⟨rfl, rfl⟩
            have ha : 0 < a := by omega
            simp [mpoStepBit_last ha]
          · rw [ite_eq_right h5, mpoStepBit_else h1 h2 h3 h4 h5]

theorem computableInPolyTime_suffixBondDims :
    ComputableInPolyTime (fun p : ℕ × List ℕ => suffixBondDims p.1 p.2)
      (encPair encUnary (encList encUnary))
      (encPair encUnary (encList (encPair encUnary encUnary))) := by
  unfold suffixBondDims
  let encIn := encPair encUnary (encList encUnary)
  let encB := encPair encUnary (encList (encPair encUnary encUnary))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List (ℕ × ℕ))) × ℕ => buildSuffixDimsStep q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encB) encUnary) encB := by
    unfold buildSuffixDimsStep
    fun_prop
  have hrev : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.reverse) encIn (encList encUnary) :=
    ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.snd _ _)
  let inv (x : ℕ × List ℕ) (consumed : List ℕ) (st : ℕ × List (ℕ × ℕ)) : Prop :=
    st.1 ≤ x.1 + 1 ∧ st.2.length = consumed.length ∧
      ∀ pr ∈ st.2, pr.1 ≤ (encList encUnary x.2).length ∧ pr.2 ≤ x.1 + 1
  have hspec := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encUnary) (encA := encUnary) (encB := encB)
    (encL := encList encUnary)
    (par := fun x : ℕ × List ℕ => x.1)
    (list := fun x : ℕ × List ℕ => x.2.reverse)
    (init := fun _ => (1, []))
    (step := buildSuffixDimsStep)
    (ComputableInPolyTime.fst _ _) hrev (ComputableInPolyTime.const (1, [])) hstep
    inv
    (fun _ => ⟨by omega, rfl, fun _ h => absurd h List.not_mem_nil⟩)
    (fun x consumed st v hpref hinv => by
      dsimp only [inv, buildSuffixDimsStep] at hinv ⊢
      have hv_mem : v ∈ x.2 := List.mem_reverse.mp (hpref.subset (by simp))
      have hv_le : v ≤ (encList encUnary x.2).length := by
        have := length_le_encList_of_mem encUnary hv_mem
        simpa [encUnary_apply] using this
      refine ⟨Nat.min_le_left _ _, by simp [hinv.2.1], ?_⟩
      intro pr hpr
      rcases List.mem_cons.mp hpr with rfl | htl
      · exact ⟨hv_le, hinv.1⟩
      · exact hinv.2.2 pr htl)
    (size := fun x => 2 * (x.1 + 1) + 1 +
      x.2.length * (2 * (2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) + 1))
    (by
      have hlen : ComputableInPolyTime (fun x : ℕ × List ℕ => (encList encUnary x.2).length)
          encIn encUnary :=
        (ComputableInPolyTime.encoding_length (encList encUnary)).comp
          (ComputableInPolyTime.snd _ _)
      have hpoly : ComputableInPolyTime
          (fun x : ℕ × List ℕ => 2 * (x.1 + 1) + 1 +
            x.2.length * (2 * (2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) + 1))
          encIn encUnary := by
        have h1 : ComputableInPolyTime (fun x : ℕ × List ℕ => 2 * (x.1 + 1) + 1)
            encIn encUnary := by fun_prop
        have h2 : ComputableInPolyTime (fun x : ℕ × List ℕ => x.2.length) encIn encUnary :=
          (ComputableInPolyTime.length encUnary).comp (ComputableInPolyTime.snd _ _)
        have h3 : ComputableInPolyTime
            (fun x : ℕ × List ℕ => 2 * (2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) + 1)
            encIn encUnary :=
          ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_add'
                  (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlen)
                  (ComputableInPolyTime.const 1))
                (by fun_prop)))
            (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.unary_mul' h2 h3)
      exact hpoly.polyBounded)
    (fun x consumed st hpref hinv => by
      dsimp only [encB, inv] at hinv ⊢
      have hclen : consumed.length ≤ x.2.length := by
        have := hpref.length_le; simpa using this
      have hlist_le := length_encList_le (encPair encUnary encUnary) st.2
        (b := 2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) (fun pr hpr => by
          have := hinv.2.2 pr hpr
          simp only [length_encPair, encUnary_apply, List.length_replicate]
          omega)
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      have hmul : st.2.length * (2 * (2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) + 1) ≤
          x.2.length * (2 * (2 * (encList encUnary x.2).length + 1 + (x.1 + 1)) + 1) :=
        Nat.mul_le_mul_right _ (hinv.2.1.symm ▸ hclen)
      omega)
  exact hspec.1

private theorem computableInPolyTime_psiMPSEntryInt :
    ComputableInPolyTime
      (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) =>
        psiMPSEntryInt q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encBool (encList (encPair encUnary encUnary))) encBool)
        (encPair encUnary encUnary))
      encIntBin := by
  unfold psiMPSEntryInt
  let encQ := encPair (encPair (encPair encBool (encList (encPair encUnary encUnary))) encBool)
    (encPair encUnary encUnary)
  let encSt := encPair (encPair encIntBin encBool) (encPair encUnary encUnary)
  let encP := encPair encUnary encUnary
  have hstep : ComputableInPolyTime
      (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => mpsEntryStep r.1 r.2)
      (encPair encSt encP) encSt := by
    unfold mpsEntryStep
    let encR := encPair encSt encP
    have hℓ : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.1)
        encR encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hd : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2.2)
        encR encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have ha : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.1)
        encR encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hb : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2.2)
        encR encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hsgn : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.1)
        encR encIntBin :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hbit : ComputableInPolyTime (fun r : ((ℤ × Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.1.2)
        encR encBool :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have ha1 := ComputableInPolyTime.unary_div' ha hd
    have ha2 := ComputableInPolyTime.unary_mod' ha hd
    have hb1 := ComputableInPolyTime.unary_div' hb hd
    have hb2 := ComputableInPolyTime.unary_mod' hb hd
    have hms := computableInPolyTime_mpoStepSign.comp (((hℓ.prod ha1).prod hb1).prod hbit)
    have hmb := computableInPolyTime_mpoStepBit.comp (((hℓ.prod ha1).prod hb1).prod hbit)
    exact ((ComputableInPolyTime.intBin_mul' hsgn hms).prod hmb).prod (ha2.prod hb2)
  have hlist : ComputableInPolyTime
      (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encP) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hinit : ComputableInPolyTime
      (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => ((1, q.1.2), (q.2.1, q.2.2)))
      encQ encSt :=
    ((ComputableInPolyTime.const (1 : ℤ)).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  let inv (q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ)) (_ : List (ℕ × ℕ))
      (st : (ℤ × Bool) × (ℕ × ℕ)) : Prop :=
    st.1.1.natAbs ≤ 1 ∧ st.2.1 ≤ q.2.1 ∧ st.2.2 ≤ q.2.2
  have hfold := (ComputableInPolyTime.foldl_spec
    (encIn := encQ) (encA := encP) (encB := encSt) (encL := encList encP)
    hlist hinit hstep inv
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun q _ st p _ hinv => by
      dsimp only [inv, mpsEntryStep] at hinv ⊢
      refine ⟨?_, (Nat.mod_le _ _).trans hinv.2.1, (Nat.mod_le _ _).trans hinv.2.2⟩
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hinv.1 (mpoStepSign_natAbs_le_one _ _ _ _))
    (size := fun q => 2 * q.2.1 + q.2.2 + 20)
    (by
      have hpoly : ComputableInPolyTime
          (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => 2 * q.2.1 + q.2.2 + 20)
          encQ encUnary := by fun_prop
      exact hpoly.polyBounded)
    (fun q _ st _ hinv => by
      dsimp only [encSt, inv] at hinv ⊢
      have hsz : st.1.1.natAbs.size ≤ 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinv.1 with h0 | h1'
        · simp [h0]
        · simp [h1']
      simp only [length_encPair, length_encIntBin, encBool_apply, encUnary_apply,
        List.length_singleton, List.length_replicate]
      omega)).1
  have hbit_eq : ComputableInPolyTime
      (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) =>
        decide ((q.1.1.2.foldl mpsEntryStep ((1, q.1.2), (q.2.1, q.2.2))).1.2 = q.1.1.1))
      encQ encBool := by
    have h1 : ComputableInPolyTime
        (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) =>
          (q.1.1.2.foldl mpsEntryStep ((1, q.1.2), (q.2.1, q.2.2))).1.2)
        encQ encBool :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hfold)
    have h2 : ComputableInPolyTime
        (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) => q.1.1.1)
        encQ encBool :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hbeq : ComputableInPolyTime (fun p : Bool × Bool => decide (p.1 = p.2))
        (encPair encBool encBool) encBool :=
      ComputableInPolyTime.of_finite _
    exact hbeq.comp (h1.prod h2)
  have hval : ComputableInPolyTime
      (fun q : ((Bool × List (ℕ × ℕ)) × Bool) × (ℕ × ℕ) =>
        (q.1.1.2.foldl mpsEntryStep ((1, q.1.2), (q.2.1, q.2.2))).1.1)
      encQ encIntBin :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hfold)
  exact (ComputableInPolyTime.ite' hbit_eq hval (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq
    fun q => by
      congr 1
      dsimp only
      by_cases h : (q.1.1.2.foldl mpsEntryStep ((1, q.1.2), (q.2.1, q.2.2))).1.2 = q.1.1.1
      · simp [h]
      · simp [h]

private theorem computableInPolyTime_mpsSiteStepCore :
    ComputableInPolyTime
      (fun ctx : (ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ) =>
        mpsSiteStepCore ctx.1.1 ctx.1.2 ctx.2.1.1 ctx.2.1.2 ctx.2.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encPair encBool encBool) (encList encIntBin)))
      (encList encIntBin) := by
  unfold mpsSiteStepCore
  let encCtx := encPair (encPair encUnary (encList (encPair encUnary encUnary)))
    (encPair (encPair encBool encBool) (encList encIntBin))
  have hD : ComputableInPolyTime
      (fun ctx : (ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ) => List.range ctx.1.1)
      encCtx (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.mapWithInput hD ?_
  let encCtxB := encPair encCtx encUnary
  have hDb : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ => List.range r.1.1.1)
      encCtxB (encList encUnary) :=
    hD.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.mapWithInput hDb ?_)
  let encCtxBA := encPair encCtxB encUnary
  have hctx : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.1.1)
      encCtxBA encCtx :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hvec : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ =>
        t.1.1.2.2.getD t.2 0)
      encCtxBA encIntBin :=
    ComputableInPolyTime.listGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hctx))
      (ComputableInPolyTime.snd _ _) 0
  have hx0 : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.1.1.2.1.1)
      encCtxBA encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hctx))
  have hys : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.1.1.2.1.2)
      encCtxBA encBool :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hctx))
  have hpairs : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.1.1.1.2)
      encCtxBA (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx)
  have ha : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.2)
      encCtxBA encUnary := ComputableInPolyTime.snd _ _
  have hb : ComputableInPolyTime
      (fun t : (((ℕ × List (ℕ × ℕ)) × ((Bool × Bool) × List ℤ)) × ℕ) × ℕ => t.1.2)
      encCtxBA encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hentry := computableInPolyTime_psiMPSEntryInt.comp
    (((hx0.prod hpairs).prod hys).prod (ha.prod hb))
  exact ComputableInPolyTime.intBin_mul' hvec hentry

private theorem computableInPolyTime_mpsSiteStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ =>
        mpsSiteStep q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair
        (encPair
          (encPair (encPair encUnary encUnary)
            (encPair (encList (encPair encUnary encUnary)) (encList encBool)))
          (encList encIntBin))
        encUnary)
      (encList encIntBin) := by
  let encPar := encPair (encPair encUnary encUnary)
    (encPair (encList (encPair encUnary encUnary)) (encList encBool))
  let encQ := encPair (encPair encPar (encList encIntBin)) encUnary
  have hpar : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1) encQ encPar :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar)
  have hD : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1.1.2) encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpar)
  have hpairs : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1.2.1)
      encQ (encList (encPair encUnary encUnary)) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpar)
  have hbeta : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1.2.2)
      encQ (encList encBool) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpar)
  have hvec : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.2)
      encQ (encList encIntBin) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hx0 : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => decide (q.2 < q.1.1.1.1))
      encQ encBool :=
    ComputableInPolyTime.unary_lt.comp (hs.prod hn)
  have hys : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) × List ℤ) × ℕ => q.1.1.2.2.getD q.2 false)
      encQ encBool :=
    ComputableInPolyTime.listGetDWithInput hbeta hs false
  exact computableInPolyTime_mpsSiteStepCore.comp ((hD.prod hpairs).prod ((hx0.prod hys).prod hvec))

theorem computableInPolyTime_mpsContractList :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        mpsContractList p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encPair encUnary encUnary)) (encList encBool)))
      encIntBin := by
  unfold mpsContractList
  let encPar := encPair (encPair encUnary encUnary)
    (encPair (encList (encPair encUnary encUnary)) (encList encBool))
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => List.range (2 * p.1.1))
      encPar (encList encUnary) := by
    have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.1)
        encPar encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    exact ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
        (1 : ℤ) :: List.replicate (p.1.2 - 1) 0)
      encPar (encList encIntBin) := by
    have hDsub : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.2 - 1) encPar encUnary :=
      ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.const 1)
    exact (ComputableInPolyTime.const (1 : ℤ)).cons'
      (ComputableInPolyTime.replicate hDsub (ComputableInPolyTime.const (0 : ℤ)))
  let inv (p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool)) (consumed : List ℕ) (vec : List ℤ) : Prop :=
    vec.length ≤ p.1.2 + 1 ∧
      ∀ z ∈ vec, z.natAbs.size ≤ consumed.length * (p.1.2.size + 1) + 1
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encIn := encPar) (encP := encPar) (encA := encUnary) (encB := encList encIntBin)
    (encL := encList encUnary)
    (par := fun p => p)
    (list := fun p => List.range (2 * p.1.1))
    (init := fun p => (1 : ℤ) :: List.replicate (p.1.2 - 1) 0)
    (step := fun p vec s => mpsSiteStep p.1.1 p.1.2 p.2.1 p.2.2 vec s)
    ComputableInPolyTime.id' hlist hinit computableInPolyTime_mpsSiteStep
    inv
    (fun p => by
      dsimp only [inv]
      refine ⟨by simp, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | htl
      · simp
      · rw [(List.mem_replicate.mp htl).2]; simp)
    (fun p consumed vec s _ hinv => by
      dsimp only [inv] at hinv ⊢
      refine ⟨by simp [mpsSiteStep, mpsSiteStepCore], fun z hz => ?_⟩
      simp only [mpsSiteStep, mpsSiteStepCore, List.mem_map, List.mem_range] at hz
      rcases hz with ⟨b, _, rfl⟩
      have hterm :
          ∀ w ∈ (List.range p.1.2).map (fun a =>
            vec.getD a 0 * psiMPSEntryInt (decide (s < p.1.1)) p.2.1 (p.2.2.getD s false) a b),
            w.natAbs.size ≤ consumed.length * (p.1.2.size + 1) + 1 := by
        intro w hw
        simp only [List.mem_map, List.mem_range] at hw
        rcases hw with ⟨a, _, rfl⟩
        have h1 : (vec.getD a 0 *
            psiMPSEntryInt (decide (s < p.1.1)) p.2.1 (p.2.2.getD s false) a b).natAbs ≤
            (vec.getD a 0).natAbs := by
          rw [Int.natAbs_mul]
          calc (vec.getD a 0).natAbs * (psiMPSEntryInt _ _ _ a b).natAbs
              ≤ (vec.getD a 0).natAbs * 1 :=
                Nat.mul_le_mul_left _ (psiMPSEntryInt_natAbs_le_one _ _ _ _ _)
            _ = (vec.getD a 0).natAbs := Nat.mul_one _
        have h2 : (vec.getD a 0).natAbs.size ≤ consumed.length * (p.1.2.size + 1) + 1 := by
          by_cases ha : a < vec.length
          · rw [List.getD_eq_getElem _ _ ha]
            exact hinv.2 _ (List.getElem_mem ha)
          · rw [List.getD_eq_default _ _ (not_lt.mp ha)]
            simp
        exact (Nat.size_le_size h1).trans h2
      have hsum_sz := Int.size_natAbs_sum_le hterm
      simp only [List.length_map, List.length_range, List.length_append, List.length_singleton]
        at hsum_sz ⊢
      have : (consumed.length + 1) * (p.1.2.size + 1) + 1 =
          consumed.length * (p.1.2.size + 1) + 1 + p.1.2.size + 1 := by ring
      omega)
    (size := fun p => (p.1.2 + 1) * (2 * (2 * p.1.1 * (p.1.2 + 1) + 2) + 1))
    (by
      have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.1)
          encPar encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.2)
          encPar encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hpoly : ComputableInPolyTime
          (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) =>
            (p.1.2 + 1) * (2 * (2 * p.1.1 * (p.1.2 + 1) + 2) + 1)) encPar encUnary := by
        have hD1 := ComputableInPolyTime.unary_add' hD (ComputableInPolyTime.const 1)
        have h2n := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn
        have hinner := ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' h2n hD1) (ComputableInPolyTime.const 2)
        have h2in := ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hinner)
          (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.unary_mul' hD1 h2in
      exact hpoly.polyBounded)
    (fun p consumed vec hpref hinv => by
      dsimp only [inv] at hinv
      have hclen : consumed.length ≤ 2 * p.1.1 := by
        have := hpref.length_le; simpa using this
      have hDsz : p.1.2.size ≤ p.1.2 := Nat.size_le_self p.1.2
      have hle := length_encList_le encIntBin vec (b := 2 * p.1.1 * (p.1.2 + 1) + 2) (fun z hz => by
        rw [length_encIntBin]
        have hz1 := hinv.2 z hz
        have hmul : consumed.length * (p.1.2.size + 1) ≤ 2 * p.1.1 * (p.1.2 + 1) :=
          Nat.mul_le_mul hclen (Nat.add_le_add_right hDsz 1)
        omega)
      exact hle.trans (Nat.mul_le_mul_right _ hinv.1))).1
  have hDsub : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (ℕ × ℕ) × List Bool) => p.1.2 - 1) encPar encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.listGetDWithInput hfold hDsub 0

end Papers.arxiv_2501_12579
