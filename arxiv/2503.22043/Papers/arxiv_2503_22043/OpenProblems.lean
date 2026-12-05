module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarosław Grytczuk, Bartłomiej Pawlik,
   Andrzej Ruciński, "Shuffle squares and ordered nest-free graphs", arXiv:2503.22043,
   https://arxiv.org/abs/2503.22043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2503_22043.GraphicCharacterization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2503_22043.DoublyBinary
import Papers.arxiv_2503_22043.EasyPieces

/-!
# Parity Bijections, Cutting Distance, Reverse Shuffle Squares, and Open Conjectures

Formalizes Sections 6.2–6.4 and the conditional deletion-distance density theorem from Section 1.2
of `Shuffle_Squares_final.tex` under standard Lean axioms.
Doubly binary words, Thue–Morse prefixes, and Kolakoski prefixes (Section 6.1) are formalized in
`Papers/arxiv-2503.22043/DoublyBinary.lean`, while canonical deletion/cutting distance carriers and
the open conjectures (`Combinatorics.HeHuangNamThaperConjecture`,
`Combinatorics.BukhSqrtDeletionConjecture`, `Combinatorics.CuttingDistanceConjecture`,
`Combinatorics.KaryCuttingDistanceConjecture`) are imported from
`PaperLib.Combinatorics.Words.ShuffleSquare`.

## Main declarations

- `flipLastBit`, `evenNonEvenWordEquiv`, `appendParityBit`, `oddToEvenWordEquiv`,
  `deletionDist_le_two_of_isShuffleSquare_flipLast`,
  `deletionDist_le_one_of_isShuffleSquare_appendParity`,
  `tendsto_deletionDist_le_two_of_heHuangNamThaperConjecture`:
  parity bijections and conditional deletion-distance-`≤ 2` density theorem assuming
  `Combinatorics.HeHuangNamThaperConjecture`.
- `cuttingDist_le_one_of_length_runs_le_four`, `twoCutBinaryWord`, `cuttingDist_twoCutBinaryWord`,
  `threeCutTernaryWord`, `cuttingDist_threeCutTernaryWord`:
  the $\le 4$-run bound $c(W) \le 1$ and exact binary/ternary cutting-distance benchmarks.
- `IsReverseTwins`, `IsReverseShuffleSquare`, `IsAlignment`, `IsAlignmentFree`,
  `reverseTwinsMatching`, `isAlignmentFree_reverseTwinsMatching`,
  `exists_isAlignmentFree_graph_of_isReverseShuffleSquare`, `CanCutToReverseShuffleSquare`,
  `reverseCuttingDist`, `canCutToReverseShuffleSquare_two_of_isEvenWord`,
  `reverseCuttingDist_le_two_of_isEvenWord`, `isReverseShuffleSquare_reverseSquareExampleWord`,
  `not_isReverseShuffleSquare_false_false_true_true`: reverse shuffle squares, alignment-free
  run-multigraph necessity, and the two-cut reverse-shuffle-square bound for even binary words.

## Source correspondence

- `Shuffle_Squares_final.tex`:
  - Section 1.2 (lines 135–138 `\label{Limit HHNT-Conjecture}`, lines 185–189 `\label{odd}`):
    `Combinatorics.HeHuangNamThaperConjecture`, `Combinatorics.BukhSqrtDeletionConjecture`
    (imported from `PaperLib.Combinatorics.Words.ShuffleSquare`).
  - Section 6.2 (lines 2087–2099): `evenNonEvenWordEquiv`, `oddToEvenWordEquiv`,
    `tendsto_deletionDist_le_two_of_heHuangNamThaperConjecture`.
  - Section 6.3 (lines 2100–2125, `\label{cW2}`): `cuttingDist_le_one_of_length_runs_le_four`,
    `cuttingDist_twoCutBinaryWord`, `cuttingDist_threeCutTernaryWord` (with
    `Combinatorics.shuffleCuttingDist`, `Combinatorics.CuttingDistanceConjecture`,
    `Combinatorics.KaryCuttingDistanceConjecture`, and
    `Combinatorics.KaryCuttingDistanceConjecture.cuttingDistanceConjecture` in
    `PaperLib.Combinatorics.Words.ShuffleSquare`).
  - Section 6.4 (lines 2127–2140): `IsReverseShuffleSquare`, `IsAlignmentFree`,
    `exists_isAlignmentFree_graph_of_isReverseShuffleSquare`,
    `isReverseShuffleSquare_reverseSquareExampleWord`, `reverseCuttingDist_le_two_of_isEvenWord`.
-/

public section

open Set
open scoped Graph Sym2

namespace Papers.arxiv_2503_22043

open Combinatorics

/-! ### Section 6.2 Parity Bijections and Section 1.2 Deletion-Distance Conjectures -/

private theorem count_bool_add (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with | nil => rfl | cons a t ih => cases a <;> simp <;> omega

/-- Flips the final letter of a binary word `w : Fin n → Bool` of positive length `n`. -/
def flipLastBit {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then !w i else w i

theorem flipLastBit_def {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    flipLastBit hn w =
      fun i ↦ if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then !w i else w i := by rfl

private theorem flipLastBit_involutive {n : ℕ} (hn : 0 < n) (w : Fin n → Bool) :
    flipLastBit hn (flipLastBit hn w) = w := by
  funext i; dsimp [flipLastBit]; split_ifs with h <;> simp [h]

private theorem isEvenWord_ofFn_flipLastBit_iff {n : ℕ} (hn : 0 < n) (heven : Even n)
    (w : Fin n → Bool) :
    IsEvenWord (List.ofFn (flipLastBit hn w)) ↔ ¬ IsEvenWord (List.ofFn w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hof : List.ofFn (flipLastBit hn w) =
      (List.ofFn fun i : Fin k ↦ w i.castSucc) ++ [!w (Fin.last k)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    congr 1
    · refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      have hj_ne : j ≠ k := by simp only [List.length_ofFn] at hj₁; omega
      simp [flipLastBit, Fin.ext_iff, hj_ne]
    · simp [flipLastBit, Fin.ext_iff]
  have hw_of : List.ofFn w = (List.ofFn fun i : Fin k ↦ w i.castSucc) ++ [w (Fin.last k)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  have hev : ∀ u : Fin (k + 1) → Bool,
      IsEvenWord (List.ofFn u) ↔ Even ((List.ofFn u).count true) := fun u ↦ by
    rw [isEvenWord_bool_iff]; refine ⟨And.left, fun ht ↦ ⟨ht, ?_⟩⟩
    have hsum := count_bool_add (List.ofFn u); rw [List.length_ofFn] at hsum
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := ht; exact ⟨a - b, by omega⟩
  rw [hev, hev, hof, hw_of, List.count_append, List.count_append, Nat.even_iff, Nat.even_iff]
  rcases Bool.eq_false_or_eq_true (w (Fin.last k)) with hb | hb <;>
    simp only [hb, Bool.not_false, Bool.not_true, List.count_cons, List.count_nil,
      beq_self_eq_true, Bool.false_eq_true, beq_iff_eq, ↓reduceIte] <;> omega

/-- Explicit involution bijection between even and non-even binary words of positive even length
$n$, obtained by flipping the last letter. -/
def evenNonEvenWordEquiv {n : ℕ} (hn : 0 < n) (heven : Even n) :
    {w : Fin n → Bool // IsEvenWord (List.ofFn w)} ≃
      {w : Fin n → Bool // ¬ IsEvenWord (List.ofFn w)} where
  toFun w := ⟨flipLastBit hn w.1,
    (isEvenWord_ofFn_flipLastBit_iff hn heven w.1).not.mpr (not_not.mpr w.2)⟩
  invFun w := ⟨flipLastBit hn w.1, by
    by_contra hno
    exact w.2 (not_not.mp ((isEvenWord_ofFn_flipLastBit_iff hn heven w.1).not.mp hno))⟩
  left_inv w := Subtype.ext (flipLastBit_involutive hn w.1)
  right_inv w := Subtype.ext (flipLastBit_involutive hn w.1)

@[simp]
theorem coe_evenNonEvenWordEquiv_apply {n : ℕ} (hn : 0 < n) (heven : Even n)
    (w : {w : Fin n → Bool // IsEvenWord (List.ofFn w)}) :
    (evenNonEvenWordEquiv hn heven w : Fin n → Bool) = flipLastBit hn w.1 := by rfl

@[simp]
theorem coe_evenNonEvenWordEquiv_symm_apply {n : ℕ} (hn : 0 < n) (heven : Even n)
    (w : {w : Fin n → Bool // ¬ IsEvenWord (List.ofFn w)}) :
    ((evenNonEvenWordEquiv hn heven).symm w : Fin n → Bool) = flipLastBit hn w.1 := by rfl

/-- Appends a parity-fixing bit to `w : Fin n → Bool` so that the number of `true` entries is
even. -/
def appendParityBit {n : ℕ} (w : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc w (decide ((List.ofFn w).count true % 2 = 1))

theorem appendParityBit_def {n : ℕ} (w : Fin n → Bool) :
    appendParityBit w = Fin.snoc w (decide ((List.ofFn w).count true % 2 = 1)) := by rfl

private theorem isEvenWord_ofFn_appendParityBit {n : ℕ} (hodd : Odd n) (w : Fin n → Bool) :
    IsEvenWord (List.ofFn (appendParityBit w)) := by
  have hof : List.ofFn (appendParityBit w) =
      List.ofFn w ++ [decide ((List.ofFn w).count true % 2 = 1)] := by
    rw [List.ofFn_succ', List.concat_eq_append]; congr 1
    · exact List.ext_getElem (by simp) fun j _ _ ↦ by simp [appendParityBit, Fin.snoc_castSucc]
    · simp [appendParityBit]
  rw [isEvenWord_bool_iff, hof, List.count_append]
  have ht : Even ((List.ofFn w).count true +
      ([decide ((List.ofFn w).count true % 2 = 1)]).count true) := by
    rw [Nat.even_iff]; by_cases hmod : (List.ofFn w).count true % 2 = 1
    · have hc : ([decide ((List.ofFn w).count true % 2 = 1)]).count true = 1 := by
        rw [decide_eq_true hmod]; rfl
      rw [hc]; omega
    · have hc : ([decide ((List.ofFn w).count true % 2 = 1)]).count true = 0 := by
        rw [decide_eq_false hmod]; rfl
      rw [hc]; omega
  have hsum := count_bool_add (List.ofFn (appendParityBit w))
  rw [List.length_ofFn, hof, List.count_append] at hsum
  obtain ⟨m, hm⟩ := hodd; obtain ⟨a, ha⟩ := ht
  exact ⟨⟨a, ha⟩, ⟨m + 1 - a, by omega⟩⟩

private theorem appendParityBit_init_eq {n : ℕ} (u : Fin (n + 1) → Bool)
    (hev : IsEvenWord (List.ofFn u)) : appendParityBit (Fin.init u) = u := by
  have hcnt := ((isEvenWord_bool_iff _).mp hev).1
  rw [List.ofFn_succ', List.concat_eq_append, List.count_append] at hcnt
  have hinit_len : (List.ofFn fun i : Fin n ↦ u i.castSucc) = List.ofFn (Fin.init u) := rfl
  rw [hinit_len] at hcnt
  have hbit : u (Fin.last n) = decide ((List.ofFn (Fin.init u)).count true % 2 = 1) := by
    obtain ⟨a, ha⟩ := hcnt
    by_cases hmod : (List.ofFn (Fin.init u)).count true % 2 = 1 <;>
      cases hb : u (Fin.last n)
    · have hc : ([false] : List Bool).count true = 0 := rfl
      rw [hb, hc] at ha; omega
    · exact (decide_eq_true hmod).symm
    · exact (decide_eq_false hmod).symm
    · have hc : ([true] : List Bool).count true = 1 := rfl
      rw [hb, hc] at ha; omega
  dsimp [appendParityBit]; rw [← hbit]; exact Fin.snoc_init_self u

/-- Explicit bijection between binary words of odd length $n$ and even binary words of length
$n + 1$, obtained by appending a parity-fixing bit. -/
def oddToEvenWordEquiv {n : ℕ} (hodd : Odd n) :
    (Fin n → Bool) ≃ {w : Fin (n + 1) → Bool // IsEvenWord (List.ofFn w)} where
  toFun _w := ⟨appendParityBit _w, isEvenWord_ofFn_appendParityBit hodd _w⟩
  invFun w := Fin.init w.1
  left_inv _ := Fin.init_snoc _ _
  right_inv w := Subtype.ext (appendParityBit_init_eq w.1 w.2)

@[simp]
theorem coe_oddToEvenWordEquiv_apply {n : ℕ} (hodd : Odd n) (w : Fin n → Bool) :
    (oddToEvenWordEquiv hodd w : Fin (n + 1) → Bool) = appendParityBit w := by rfl

@[simp]
theorem oddToEvenWordEquiv_symm_apply {n : ℕ} (hodd : Odd n)
    (w : {w : Fin (n + 1) → Bool // IsEvenWord (List.ofFn w)}) :
    (oddToEvenWordEquiv hodd).symm w = Fin.init w.1 := by rfl

private theorem subword_erase_orderEmb {α : Type*} (w : List α) (S : Finset (Fin w.length))
    {m : ℕ} (hS : S.card = m + 1) (k : Fin (m + 1)) :
    subword w (S.erase (S.orderEmbOfFin hS k)) =
      List.ofFn fun r : Fin m ↦ w[(S.orderEmbOfFin hS (k.succAbove r)).1] := by
  let S' := S.erase (S.orderEmbOfFin hS k)
  have hS' : S'.card = m := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS k), hS]; simp
  let f : Fin m → Fin w.length := fun r ↦ S.orderEmbOfFin hS (k.succAbove r)
  have hf_strict : StrictMono f :=
    (S.orderEmbOfFin hS).strictMono.comp (Fin.strictMono_succAbove k)
  have hf_mem : ∀ r : Fin m, f r ∈ S' := fun r ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ Fin.succAbove_ne k r ((S.orderEmbOfFin hS).injective heq),
      Finset.orderEmbOfFin_mem S hS (k.succAbove r)⟩
  have hord : f = S'.orderEmbOfFin hS' := Finset.orderEmbOfFin_unique hS' hf_mem hf_strict
  refine List.ext_getElem (by simp [S', hS']) fun i hi₁ _ ↦ ?_
  rw [getElem_subword, List.getElem_ofFn]
  have hi_S' : i < S'.card := by rw [← length_subword w S']; exact hi₁
  have hi_m : i < m := hS' ▸ hi_S'
  have heq := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := S') (h := rfl) (h' := hS')
    (i := ⟨i, hi_S'⟩) (j := ⟨i, hi_m⟩)).mpr rfl
  have hres := congrArg (fun idx : Fin w.length ↦ w[idx.1])
    (heq.trans (congrFun hord.symm ⟨i, hi_m⟩))
  dsimp only [f] at hres; exact hres

private theorem exists_twins_avoiding_pos {α : Type*} {v : List α} (hv : IsShuffleSquare v)
    (p : Fin v.length) :
    ∃ I' J' : Finset (Fin v.length),
      IsTwins v I' J' ∧ 2 * I'.card = v.length - 2 ∧ p ∉ I' ∧ p ∉ J' := by
  obtain ⟨I, J, hperf⟩ := (isShuffleSquare_iff v).mp hv
  obtain ⟨htw, huniv⟩ := isPerfectTwins_iff_union_eq_univ.mp hperf
  obtain ⟨_, hlen⟩ := (isPerfectTwins_iff v I J).mp hperf
  obtain ⟨hdisj, hsub⟩ := (isTwins_iff v I J).mp htw
  have hJI : J.card = I.card := htw.card_eq.symm
  have hI_pos : 1 ≤ I.card := Nat.pos_of_ne_zero fun h0 ↦ by have := p.2; rw [h0] at hlen; omega
  obtain ⟨m, hm⟩ : ∃ m, I.card = m + 1 := ⟨I.card - 1, by omega⟩
  have hmJ : J.card = m + 1 := hJI.trans hm
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), I.orderEmbOfFin hm k = p ∨ J.orderEmbOfFin hmJ k = p := by
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ p) with hpI | hpJ
    · obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin (s := I) (h := hm) ▸ hpI :
        p ∈ Set.range (I.orderEmbOfFin hm))
      exact ⟨k, Or.inl hk⟩
    · obtain ⟨k, hk⟩ := (Finset.range_orderEmbOfFin (s := J) (h := hmJ) ▸ hpJ :
        p ∈ Set.range (J.orderEmbOfFin hmJ))
      exact ⟨k, Or.inr hk⟩
  let I' := I.erase (I.orderEmbOfFin hm k); let J' := J.erase (J.orderEmbOfFin hmJ k)
  have hsub' : subword v I' = subword v J' := by
    rw [subword_erase_orderEmb v I hm k, subword_erase_orderEmb v J hmJ k]
    refine List.ext_getElem (by simp) fun r hr₁ _ ↦ ?_
    simp only [List.getElem_ofFn]; let kr : Fin (m + 1) := k.succAbove ⟨r, by simpa using hr₁⟩
    have hidxI : kr.1 < (subword v I).length := by rw [length_subword, hm]; exact kr.2
    have hidxJ : kr.1 < (subword v J).length := by rw [length_subword, hmJ]; exact kr.2
    have heq1 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := I) (h := rfl) (h' := hm)
      (i := ⟨kr.1, by simpa [length_subword] using hidxI⟩) (j := kr)).mpr rfl
    have heq2 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hmJ)
      (i := ⟨kr.1, by simpa [length_subword] using hidxJ⟩) (j := kr)).mpr rfl
    have hcongr : (subword v I)[kr.1]'hidxI = (subword v J)[kr.1]'hidxJ := by simp [hsub]
    rw [getElem_subword, getElem_subword] at hcongr
    exact (congrArg (fun idx : Fin v.length ↦ v[idx.1]) heq1).symm.trans
      (hcongr.trans (congrArg (fun idx : Fin v.length ↦ v[idx.1]) heq2))
  have hpI' : p ∉ I' := by
    rcases hk with rfl | rfl; · exact Finset.notMem_erase _ _
    exact fun hmem ↦ Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hmem)
      (Finset.orderEmbOfFin_mem J hmJ k)
  have hpJ' : p ∉ J' := by
    rcases hk with rfl | rfl
    · exact fun hmem ↦ Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hmem)
        (Finset.orderEmbOfFin_mem I hm k)
    exact Finset.notMem_erase _ _
  refine ⟨I', J', (isTwins_iff _ _ _).mpr ⟨hdisj.mono (Finset.erase_subset _ _)
    (Finset.erase_subset _ _), hsub'⟩, ?_, hpI', hpJ'⟩
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hm k), hm]; omega

private theorem deletionDist_le_of_twins_emb {n m : ℕ} (u : Fin n → Bool) (v : Fin m → Bool)
    (hv : IsShuffleSquare (List.ofFn v)) (p : Fin (List.ofFn v).length)
    (emb : Fin (List.ofFn u).length ↪o Fin (List.ofFn v).length)
    (hmap_range : ∀ x : Fin (List.ofFn v).length, x ≠ p → x ∈ Set.range emb)
    (hagree : ∀ y : Fin (List.ofFn u).length, emb y ≠ p →
      (List.ofFn u)[y.1] = (List.ofFn v)[(emb y).1]) :
    shuffleDeletionDist (List.ofFn u) ≤ n - (m - 2) := by
  obtain ⟨I', J', htw, hcard, hpI', hpJ'⟩ := exists_twins_avoiding_pos hv p
  obtain ⟨hdisj', hsub'⟩ := (isTwins_iff _ I' J').mp htw
  let pull : Finset (Fin (List.ofFn v).length) → Finset (Fin (List.ofFn u).length) :=
    fun S ↦ S.preimage emb.toEmbedding fun _ _ _ _ h ↦ emb.injective h
  have hpull_eq : ∀ S, p ∉ S → (pull S).card = S.card ∧
      subword (List.ofFn u) (pull S) = subword (List.ofFn v) S := fun S hpS ↦ by
    have hmap : (pull S).map emb.toEmbedding = S := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding, pull]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ by
        obtain ⟨y, hyx⟩ := hmap_range x (fun h ↦ hpS (h ▸ hx)); exact ⟨y, hyx ▸ hx, hyx⟩⟩
    have hcard_eq : (pull S).card = S.card :=
      (Finset.card_map (s := pull S) emb.toEmbedding).symm.trans (congrArg Finset.card hmap)
    refine ⟨hcard_eq, List.ext_getElem (by simp [hcard_eq]) fun k hk₁ hk₂ ↦ ?_⟩
    rw [getElem_subword, getElem_subword]; have hkT : k < (pull S).card := by simpa using hk₁
    have h_ord : emb ((pull S).orderEmbOfFin rfl ⟨k, hkT⟩) =
        S.orderEmbOfFin hcard_eq.symm ⟨k, hkT⟩ :=
      congrFun (Finset.orderEmbOfFin_unique (s := S) hcard_eq.symm
        (fun i ↦ by
          have hm := Finset.mem_map_of_mem emb.toEmbedding (Finset.orderEmbOfFin_mem (pull S) rfl i)
          rwa [hmap] at hm)
        (fun a b hab ↦ emb.strictMono (((pull S).orderEmbOfFin rfl).strictMono hab))) ⟨k, hkT⟩
    have hne : emb ((pull S).orderEmbOfFin rfl ⟨k, hkT⟩) ≠ p := fun h ↦
      hpS (h ▸ Finset.mem_preimage.mp (Finset.orderEmbOfFin_mem (pull S) rfl ⟨k, hkT⟩))
    have heq2 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := S) (h := rfl)
      (h' := hcard_eq.symm) (i := ⟨k, by simpa using hk₂⟩) (j := ⟨k, hkT⟩)).mpr rfl
    have heq1 := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := pull S) (h := rfl) (h' := rfl)
      (i := ⟨k, by simpa using hk₁⟩) (j := ⟨k, hkT⟩)).mpr rfl
    exact (congrArg (fun idx : Fin (List.ofFn u).length ↦ (List.ofFn u)[idx.1]) heq1).trans
      ((hagree _ hne).trans
        (congrArg (fun idx : Fin (List.ofFn v).length ↦ (List.ofFn v)[idx.1])
          (h_ord.trans heq2.symm)))
  have hdisj : Disjoint (pull I') (pull J') := Finset.disjoint_left.mpr fun i hiI hiJ ↦
    Finset.disjoint_left.mp hdisj' (Finset.mem_preimage.mp hiI) (Finset.mem_preimage.mp hiJ)
  have hdel := shuffleDeletionDist_le_of_isTwins ((isTwins_iff _ _ _).mpr ⟨hdisj,
    by rw [(hpull_eq I' hpI').2, (hpull_eq J' hpJ').2, hsub']⟩)
  rw [(hpull_eq I' hpI').1, List.length_ofFn] at hdel
  have hcard' : 2 * I'.card = m - 2 := by simpa [List.length_ofFn] using hcard
  omega

/-- If flipping the final bit of `w` yields a shuffle square, then
`shuffleDeletionDist (List.ofFn w) ≤ 2`. -/
theorem deletionDist_le_two_of_isShuffleSquare_flipLast {n : ℕ} (hn : 0 < n)
    {w : Fin n → Bool} (hss : IsShuffleSquare (List.ofFn (flipLastBit hn w))) :
    shuffleDeletionDist (List.ofFn w) ≤ 2 := by
  let p : Fin (List.ofFn (flipLastBit hn w)).length :=
    ⟨n - 1, by rw [List.length_ofFn]; exact Nat.sub_lt hn zero_lt_one⟩
  let emb : Fin (List.ofFn w).length ↪o Fin (List.ofFn (flipLastBit hn w)).length :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, by simpa using i.2⟩) (fun _ _ h ↦ h)
  have h := deletionDist_le_of_twins_emb w (flipLastBit hn w) hss p emb
    (fun x _ ↦ ⟨⟨x.1, by simpa using x.2⟩, Fin.ext rfl⟩)
    (fun y hne ↦ by
      simp only [List.getElem_ofFn, emb, flipLastBit]
      split_ifs with hy
      · have hval : (emb y).1 = p.1 := congrArg (Fin.val : Fin n → ℕ) hy
        exact absurd (Fin.ext hval) hne
      · rfl)
  omega

/-- If appending the parity bit to `w` yields a shuffle square, then
`shuffleDeletionDist (List.ofFn w) ≤ 1`. -/
theorem deletionDist_le_one_of_isShuffleSquare_appendParity {n : ℕ} {w : Fin n → Bool}
    (hss : IsShuffleSquare (List.ofFn (appendParityBit w))) :
    shuffleDeletionDist (List.ofFn w) ≤ 1 := by
  let p : Fin (List.ofFn (appendParityBit w)).length :=
    ⟨n, by rw [List.length_ofFn]; exact Nat.lt_succ_self n⟩
  let emb : Fin (List.ofFn w).length ↪o Fin (List.ofFn (appendParityBit w)).length :=
    OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, by have := i.2; simp at this ⊢; omega⟩)
      (fun _ _ h ↦ h)
  have h := deletionDist_le_of_twins_emb w (appendParityBit w) hss p emb
    (fun x hne ↦ by
      have hv : x.1 ≠ n := fun hv ↦ hne (Fin.ext hv)
      exact ⟨⟨x.1, by have := x.2; simp at this ⊢; omega⟩, Fin.ext rfl⟩)
    (fun y _ ↦ by
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hy : y.1 < n := by simpa using y.2
      have hemb : (emb y).1 = y.1 := rfl
      change w ⟨y.1, _⟩ = appendParityBit w ⟨(emb y).1, _⟩
      dsimp only [appendParityBit, Fin.snoc]
      split_ifs with hlt
      · congr 1
      · exact absurd (hemb ▸ hy) hlt)
  have hlen1 : (List.ofFn w).length = n := List.length_ofFn
  have hlen2 : (List.ofFn (appendParityBit w)).length = n + 1 := List.length_ofFn
  omega

/-- Assuming the He–Huang–Nam–Thaper conjecture, the fraction of length-$n$ binary words having
deletion distance at most $2$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_deletionDist_le_two_of_heHuangNamThaperConjecture
    (hconj : HeHuangNamThaperConjecture) :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.univ.filter fun w : Fin n → Bool ↦
          shuffleDeletionDist (List.ofFn w) ≤ 2).card : ℝ) /
        (2 ^ n : ℝ)))
      Filter.atTop (nhds 1) := by
  classical
  let G : (n : ℕ) → Finset (Fin n → Bool) := fun n ↦
    Finset.univ.filter fun w : Fin n → Bool ↦ shuffleDeletionDist (List.ofFn w) ≤ 2
  have hbound : ∀ n ≥ 2,
      (binaryShuffleSquareCount ((n + 1) / 2) : ℝ) / (2 ^ (2 * ((n + 1) / 2) - 1) : ℝ) ≤
        ((G n).card : ℝ) / (2 ^ n : ℝ) ∧ ((G n).card : ℝ) / (2 ^ n : ℝ) ≤ 1 := by
    intro n hn2
    have hupper : ((G n).card : ℝ) / (2 ^ n : ℝ) ≤ 1 := (div_le_one (pow_pos (by norm_num) n)).mpr
      (by exact_mod_cast (Finset.card_le_univ (G n)).trans_eq (by simp))
    refine ⟨?_, hupper⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      rw [show (k + k + 1) / 2 = k by omega, show k + k = 2 * k by omega]
      let E : Finset (Fin (2 * k) → Bool) :=
        Finset.univ.filter fun w ↦ IsShuffleSquare (List.ofFn w)
      have hn_pos : 0 < 2 * k := by omega
      let F : Finset (Fin (2 * k) → Bool) := E.image (flipLastBit hn_pos)
      have hF_card : F.card = E.card := Finset.card_image_of_injective E fun a b h ↦ by
        have := congrArg (flipLastBit hn_pos) h
        rwa [flipLastBit_involutive, flipLastBit_involutive] at this
      have hdisj : Disjoint E F := Finset.disjoint_left.mpr fun w hwE hwF ↦ by
        obtain ⟨u, huE, rfl⟩ := Finset.mem_image.mp hwF
        exact (isEvenWord_ofFn_flipLastBit_iff hn_pos ⟨k, by omega⟩ u).mp
          (Finset.mem_filter.mp hwE).2.isEvenWord (Finset.mem_filter.mp huE).2.isEvenWord
      have hsub_G : E ∪ F ⊆ G (2 * k) := fun w hw ↦ by
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_union.mp hw with hwE | hwF
        · rw [(shuffleDeletionDist_eq_zero_iff _).mpr (Finset.mem_filter.mp hwE).2]
          exact Nat.zero_le 2
        · obtain ⟨u, huE, rfl⟩ := Finset.mem_image.mp hwF
          exact deletionDist_le_two_of_isShuffleSquare_flipLast hn_pos
            (by simpa [flipLastBit_involutive] using (Finset.mem_filter.mp huE).2)
      have hE_card : E.card = binaryShuffleSquareCount k := (binaryShuffleSquareCount_def k).symm
      have hcard_le : 2 * binaryShuffleSquareCount k ≤ (G (2 * k)).card := by
        have := Finset.card_le_card hsub_G
        rw [Finset.card_union_of_disjoint hdisj, hF_card, hE_card] at this; omega
      have hpow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
        rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
      rw [hpow, div_le_div_iff₀ (pow_pos (by norm_num) _) (by positivity)]
      have hc : (2 : ℝ) * (binaryShuffleSquareCount k : ℝ) ≤ ((G (2 * k)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hm := mul_le_mul_of_nonneg_right hc (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * k - 1))
      linarith
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      let E : Finset (Fin (2 * (k + 1)) → Bool) :=
        Finset.univ.filter fun u ↦ IsShuffleSquare (List.ofFn u)
      let F : Finset (Fin (2 * k + 1) → Bool) := E.image Fin.init
      have hF_card : F.card = E.card := Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ by
        rw [← appendParityBit_init_eq u₁ (Finset.mem_filter.mp hu₁).2.isEvenWord,
            ← appendParityBit_init_eq u₂ (Finset.mem_filter.mp hu₂).2.isEvenWord, heq]
      have hsub_G : F ⊆ G (2 * k + 1) := fun w hw ↦ by
        obtain ⟨u, huE, rfl⟩ := Finset.mem_image.mp hw
        have hss : IsShuffleSquare (List.ofFn (appendParityBit (Fin.init u))) := by
          rw [appendParityBit_init_eq u (Finset.mem_filter.mp huE).2.isEvenWord]
          exact (Finset.mem_filter.mp huE).2
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        exact le_trans (deletionDist_le_one_of_isShuffleSquare_appendParity hss) (by decide)
      have hE_card : E.card = binaryShuffleSquareCount (k + 1) :=
        (binaryShuffleSquareCount_def (k + 1)).symm
      have hcard_le : binaryShuffleSquareCount (k + 1) ≤ (G (2 * k + 1)).card := by
        have := Finset.card_le_card hsub_G; rwa [hF_card, hE_card] at this
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (pow_pos (by norm_num) _).le
  have hshift : Filter.Tendsto (fun n : ℕ ↦ (n + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((heHuangNamThaperConjecture_def.mp hconj).comp hshift) tendsto_const_nhds
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hbound n hn).1⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ (hbound n hn).2⟩)

/-! ### Section 6.3 Cutting distance $c(W)$ to shuffle squares -/

private theorem canCutToShuffleSquare_one_iff_exists_rotate {α : Type*} (w : List α) :
    CanCutToShuffleSquare w 1 ↔ ∃ k < w.length + 1, IsShuffleSquare (w.rotate k) := by
  rw [canCutToShuffleSquare_def]
  constructor
  · rintro ⟨B, σ, hlen, rfl, hss⟩
    rcases B with _ | ⟨B₀, _ | ⟨B₁, _ | _⟩⟩ <;> simp at hlen
    let σ' : Equiv.Perm (Fin 2) := Equiv.permCongr (finCongr rfl) σ
    have h0 : σ' 0 = 0 ∨ σ' 0 = 1 := by
      rcases (by have := (σ' 0).2; omega : (σ' 0).1 = 0 ∨ (σ' 0).1 = 1) with h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have h1 : σ' 1 = 0 ∨ σ' 1 = 1 := by
      rcases (by have := (σ' 1).2; omega : (σ' 1).1 = 0 ∨ (σ' 1).1 = 1) with h | h <;>
        [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
    have hne : σ' 0 ≠ σ' 1 := fun h ↦ absurd (σ'.injective h) (by decide)
    have hσ : σ' = Equiv.refl (Fin 2) ∨ σ' = Equiv.swap 0 1 := by
      have ext2 : ∀ f g : Equiv.Perm (Fin 2), f 0 = g 0 → f 1 = g 1 → f = g := fun f g e0 e1 ↦
        Equiv.ext fun i ↦ by
          rcases (by have := i.2; omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
          · have hi' : i = 0 := Fin.ext hi; rw [hi', e0]
          · have hi' : i = 1 := Fin.ext hi; rw [hi', e1]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · exact Or.inl (ext2 _ _ h0 h1)
      · exact Or.inr (ext2 _ _ h0 h1)
      · exact absurd (h0.trans h1.symm) hne
    have hss' : IsShuffleSquare (List.ofFn fun i : Fin 2 ↦ [B₀, B₁][(σ' i).1]).flatten := hss
    rcases hσ with hσ | hσ <;> rw [hσ] at hss'
    · exact ⟨0, Nat.zero_lt_succ _, by simpa [List.ofFn_succ, List.rotate_zero] using hss'⟩
    · exact ⟨B₀.length, by simp,
        by simpa [List.ofFn_succ, List.rotate_append_length_eq] using hss'⟩
  · rintro ⟨k, hk, hss⟩
    refine ⟨[w.take k, w.drop k], Equiv.swap 0 1, rfl, by simp [List.take_append_drop], ?_⟩
    have hrot : w.rotate k = w.drop k ++ w.take k := List.rotate_eq_drop_append_take (by omega)
    simpa [List.ofFn_succ, ← hrot] using hss

private theorem isShuffleSquare_of_isEvenWord_length_runs_le_two {w : List Bool}
    (hev : IsEvenWord w) (hr : (runs w).length ≤ 2) : IsShuffleSquare w := by
  refine IsDullWord.isShuffleSquare ((isDullWord_iff w).mpr ?_)
  have hw := (flatten_runs w).symm
  rcases hruns : runs w with _ | ⟨u₀, _ | ⟨u₁, rest⟩⟩
  · simp
  · intro u hu; simp only [List.mem_singleton] at hu; subst hu
    have h0 : 0 < (runs w).length := by simp [hruns]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, runLetter w ⟨0, h0⟩ = a₀ := ⟨_, rfl⟩
    have hu₀ := getElem_runs_eq_replicate w ⟨0, h0⟩
    simp only [hruns, List.getElem_cons_zero, ha₀] at hu₀
    rw [hruns, List.flatten_singleton, hu₀] at hw
    have hc := (isEvenWord_iff_forall_even_count w).mp hev a₀
    rw [hw, List.count_replicate_self] at hc
    simpa [hu₀] using hc
  · cases rest with
    | cons _ _ => simp [hruns] at hr
    | nil =>
      have h0 : 0 < (runs w).length := by simp [hruns]
      have h1 : 1 < (runs w).length := by simp [hruns]
      obtain ⟨a₀, ha₀⟩ : ∃ a₀, runLetter w ⟨0, h0⟩ = a₀ := ⟨_, rfl⟩
      obtain ⟨a₁, ha₁⟩ : ∃ a₁, runLetter w ⟨1, h1⟩ = a₁ := ⟨_, rfl⟩
      have hu₀ := getElem_runs_eq_replicate w ⟨0, h0⟩
      have hu₁ := getElem_runs_eq_replicate w ⟨1, h1⟩
      have hne : a₀ ≠ a₁ := by
        have h := runLetter_ne_succ w 0 h1; simpa [ha₀, ha₁] using h
      simp only [hruns, List.getElem_cons_zero, List.getElem_cons_succ, ha₀, ha₁] at hu₀ hu₁
      rw [hruns, List.flatten_cons, List.flatten_singleton, hu₀, hu₁] at hw
      have hc0 := (isEvenWord_iff_forall_even_count w).mp hev a₀
      have hc1 := (isEvenWord_iff_forall_even_count w).mp hev a₁
      rw [hw, List.count_append, List.count_replicate_self, List.count_replicate] at hc0 hc1
      simp only [beq_false_of_ne hne.symm, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, Nat.zero_add] at hc0 hc1
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · simpa [hu₀] using hc0
      · simpa [hu₁] using hc1

/-- Every even binary word with at most four runs has cutting distance $c(W) \le 1$. -/
theorem cuttingDist_le_one_of_length_runs_le_four {w : List Bool}
    (hev : IsEvenWord w) (hr : (runs w).length ≤ 4) : shuffleCuttingDist w ≤ 1 := by
  rcases (by omega : (runs w).length ≤ 2 ∨ (runs w).length = 3 ∨ (runs w).length = 4) with
    hle2 | h3 | h4
  · exact (canCutToShuffleSquare_zero_of_isShuffleSquare
      (isShuffleSquare_of_isEvenWord_length_runs_le_two hev hle2)).shuffleCuttingDist_le.trans
      (Nat.zero_le 1)
  · have h0 : 0 < (runs w).length := by omega
    have h1 : 1 < (runs w).length := by omega
    have h2 : 2 < (runs w).length := by omega
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, runLetter w ⟨0, h0⟩ = b₀ := ⟨_, rfl⟩
    have hb₁ : runLetter w ⟨1, h1⟩ = !b₀ := by
      have h := runLetter_ne_succ w 0 h1; rw [hb₀] at h
      cases b₀ <;> cases h' : runLetter w ⟨1, h1⟩ <;> simp_all
    have hb₂ : runLetter w ⟨2, h2⟩ = b₀ := by
      have h := runLetter_ne_succ w 1 h2; rw [hb₁] at h
      cases b₀ <;> cases h' : runLetter w ⟨2, h2⟩ <;> simp_all
    have hruns_eq : runs w = [List.replicate (runLen w ⟨0, h0⟩) b₀,
        List.replicate (runLen w ⟨1, h1⟩) (!b₀), List.replicate (runLen w ⟨2, h2⟩) b₀] := by
      refine List.ext_getElem (by simp [h3]) fun i hi _ ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [getElem_runs_eq_replicate w ⟨0, h0⟩, hb₀]; rfl
      · rw [getElem_runs_eq_replicate w ⟨1, h1⟩, hb₁]; rfl
      · rw [getElem_runs_eq_replicate w ⟨2, h2⟩, hb₂]; rfl
    have hw_eq : w = List.replicate (runLen w ⟨0, h0⟩) b₀ ++
        (List.replicate (runLen w ⟨1, h1⟩) (!b₀) ++ List.replicate (runLen w ⟨2, h2⟩) b₀) := by
      have hf := (flatten_runs w).symm
      simpa [hruns_eq, List.append_assoc] using hf
    let k := runLen w ⟨0, h0⟩
    have hk_le : k ≤ w.length := by rw [hw_eq]; simp [k]
    have hrot : w.rotate k =
        wordOfRuns [(!b₀, runLen w ⟨1, h1⟩), (b₀, runLen w ⟨2, h2⟩ + k)] := by
      have hk_len : k = (List.replicate (runLen w ⟨0, h0⟩) b₀).length := by simp [k]
      conv_lhs => rw [hw_eq, hk_len]
      rw [List.rotate_append_length_eq, List.append_assoc, ← List.replicate_add,
        wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_nil, List.append_nil]
    have hus2 : IsRunSpec [(!b₀, runLen w ⟨1, h1⟩), (b₀, runLen w ⟨2, h2⟩ + k)] := by
      rw [isRunSpec_iff]; refine ⟨?_, by cases b₀ <;> simp⟩
      rintro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact one_le_runLen w ⟨1, h1⟩
      · have := one_le_runLen w ⟨2, h2⟩; dsimp; omega
    have hev_rot : IsEvenWord (w.rotate k) := (isEvenWord_iff_forall_even_count _).mpr fun a ↦ by
      rw [(List.rotate_perm w k).count_eq]; exact (isEvenWord_iff_forall_even_count w).mp hev a
    have hss_rot : IsShuffleSquare (w.rotate k) :=
      isShuffleSquare_of_isEvenWord_length_runs_le_two hev_rot
        (by rw [hrot, length_runs_wordOfRuns hus2]; simp)
    exact ((canCutToShuffleSquare_one_iff_exists_rotate w).mpr
      ⟨k, Nat.lt_succ_of_le hk_le, hss_rot⟩).shuffleCuttingDist_le
  · have h0 : 0 < (runs w).length := by omega
    have h1 : 1 < (runs w).length := by omega
    have h2 : 2 < (runs w).length := by omega
    have h3 : 3 < (runs w).length := by omega
    obtain ⟨b₀, hb₀⟩ : ∃ b₀, runLetter w ⟨0, h0⟩ = b₀ := ⟨_, rfl⟩
    have hb₁ : runLetter w ⟨1, h1⟩ = !b₀ := by
      have h := runLetter_ne_succ w 0 h1; rw [hb₀] at h
      cases b₀ <;> cases h' : runLetter w ⟨1, h1⟩ <;> simp_all
    have hb₂ : runLetter w ⟨2, h2⟩ = b₀ := by
      have h := runLetter_ne_succ w 1 h2; rw [hb₁] at h
      cases b₀ <;> cases h' : runLetter w ⟨2, h2⟩ <;> simp_all
    have hb₃ : runLetter w ⟨3, h3⟩ = !b₀ := by
      have h := runLetter_ne_succ w 2 h3; rw [hb₂] at h
      cases b₀ <;> cases h' : runLetter w ⟨3, h3⟩ <;> simp_all
    let a := runLen w ⟨0, h0⟩; let b := runLen w ⟨1, h1⟩
    let c := runLen w ⟨2, h2⟩; let d := runLen w ⟨3, h3⟩
    have hruns_eq : runs w = [List.replicate a b₀, List.replicate b (!b₀),
        List.replicate c b₀, List.replicate d (!b₀)] := by
      refine List.ext_getElem (by simp [h4]) fun i hi _ ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · rw [getElem_runs_eq_replicate w ⟨0, h0⟩, hb₀]; rfl
      · rw [getElem_runs_eq_replicate w ⟨1, h1⟩, hb₁]; rfl
      · rw [getElem_runs_eq_replicate w ⟨2, h2⟩, hb₂]; rfl
      · rw [getElem_runs_eq_replicate w ⟨3, h3⟩, hb₃]; rfl
    have hw_eq : w = wordOfRuns [(b₀, a), (!b₀, b), (b₀, c), (!b₀, d)] := by
      have hf := (flatten_runs w).symm
      rw [hruns_eq] at hf
      simpa [wordOfRuns_cons, wordOfRuns_nil, List.append_assoc] using hf
    have ha : 0 < a := one_le_runLen w ⟨0, h0⟩
    have hb : 0 < b := one_le_runLen w ⟨1, h1⟩
    have hc : 0 < c := one_le_runLen w ⟨2, h2⟩
    have hd : 0 < d := one_le_runLen w ⟨3, h3⟩
    have hw_pos : 0 < w.length := by rw [hw_eq, wordOfRuns_cons]; simp; omega
    have hex_rot : ∃ n : ℕ, IsShuffleSquare (w.rotate n) := by
      have hc₀ := (isEvenWord_iff_forall_even_count w).mp hev b₀
      have hc₁ := (isEvenWord_iff_forall_even_count w).mp hev (!b₀)
      rw [hw_eq, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons, wordOfRuns_cons,
        wordOfRuns_nil] at hc₀ hc₁
      cases b₀
      · simp only [Bool.not_false, List.count_append, List.count_nil, List.count_replicate]
          at hc₀ hc₁
        have hac : Even (a + c) := by simpa [Nat.add_assoc] using hc₀
        have hbd : Even (b + d) := by simpa [Nat.add_assoc] using hc₁
        obtain ⟨n, hn_ss⟩ := (exists_runRotation_isShuffleSquare_four_runs ha hb hc hd hac hbd).2
        refine ⟨n, ?_⟩
        have hmap : ((w.rotate n).map (!·)) =
            (wordOfRuns [(true, a), (false, b), (true, c), (false, d)]).rotate n := by
          rw [List.map_rotate, hw_eq]
          simp [wordOfRuns_cons, wordOfRuns_nil, List.map_append, List.map_replicate]
        exact (isShuffleSquare_map_iff_of_injective (w := w.rotate n)
          (fun x y h ↦ by cases x <;> cases y <;> simp_all)).mp (hmap ▸ hn_ss)
      · simp only [Bool.not_true, List.count_append, List.count_nil, List.count_replicate]
          at hc₀ hc₁
        have hac : Even (a + c) := by simpa [Nat.add_assoc] using hc₀
        have hbd : Even (b + d) := by simpa [Nat.add_assoc] using hc₁
        obtain ⟨n, hn_ss⟩ := (exists_runRotation_isShuffleSquare_four_runs ha hb hc hd hac hbd).2
        exact ⟨n, hw_eq.symm ▸ hn_ss⟩
    obtain ⟨n, hn_ss⟩ := hex_rot
    rw [← List.rotate_mod w n] at hn_ss
    exact ((canCutToShuffleSquare_one_iff_exists_rotate w).mpr
      ⟨n % w.length, (Nat.mod_lt n hw_pos).trans (Nat.lt_succ_self _),
        hn_ss⟩).shuffleCuttingDist_le

/-- The $24$-bit binary word $P = \mathtt{1}^5\mathtt{0}\mathtt{1}^2\mathtt{0}^4\mathtt{1}^4
\mathtt{0}^3\mathtt{1}\mathtt{0}^4$ from Section 6.3, having cutting distance $c(P) = 2$. -/
@[expose] def twoCutBinaryWord : List Bool :=
  [true, true, true, true, true, false, true, true, false, false, false, false,
   true, true, true, true, false, false, false, true, false, false, false, false]

theorem cuttingDist_twoCutBinaryWord : shuffleCuttingDist twoCutBinaryWord = 2 := by
  have hev : IsEvenWord twoCutBinaryWord := by rw [isEvenWord_bool_iff]; decide
  have hle : shuffleCuttingDist twoCutBinaryWord ≤ 2 :=
    CanCutToShuffleSquare.shuffleCuttingDist_le ((canCutToShuffleSquare_def _ _).mpr
      ⟨[[true, true, true],
        [true, true, false, true, true, false, false, false, false, true, true, true, true, false,
         false, false], [true, false, false, false, false]], Equiv.swap 0 1, rfl, rfl,
        isShuffleSquare_of_finset_witness _ ({0,1,2,5,6,7,9,10,11,12,20,21} : Finset (Fin 24))
          (by decide) (by decide)⟩)
  have hrot_check : (List.range 25).all
      (fun k ↦ !checkShuffleSquareBool (twoCutBinaryWord.rotate k)) = true := by decide
  have hge : 2 ≤ shuffleCuttingDist twoCutBinaryWord :=
    le_shuffleCuttingDist_of_forall_not hev fun k hk hcut ↦ by
      have h1 : CanCutToShuffleSquare twoCutBinaryWord 1 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact canCutToShuffleSquare_succ hcut
        · exact hcut
      obtain ⟨m, hm, hm_ss⟩ :=
        (canCutToShuffleSquare_one_iff_exists_rotate twoCutBinaryWord).mp h1
      have hchk : !checkShuffleSquareBool (twoCutBinaryWord.rotate m) = true :=
        List.all_eq_true.mp hrot_check m
          (List.mem_range.mpr (by simpa [twoCutBinaryWord] using hm))
      simp only [Bool.not_eq_true'] at hchk; exact not_isShuffleSquare_of_check_false hchk hm_ss
  omega

private theorem fin3_perm_flatten_mem {α : Type*} (σ : Equiv.Perm (Fin 3)) (a b c : List α) :
    (List.ofFn fun idx : Fin 3 ↦ [a, b, c][(σ idx).1]).flatten ∈
      [a ++ b ++ c, a ++ c ++ b, b ++ a ++ c, b ++ c ++ a, c ++ a ++ b, c ++ b ++ a] := by
  have hvals : ∀ i : Fin 3, (σ i).1 = 0 ∨ (σ i).1 = 1 ∨ (σ i).1 = 2 := fun i ↦ by
    have := (σ i).2; omega
  have h01 : (σ 0).1 ≠ (σ 1).1 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have h02 : (σ 0).1 ≠ (σ 2).1 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have h12 : (σ 1).1 ≠ (σ 2).1 := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rcases hvals 0 with h0 | h0 | h0 <;> rcases hvals 1 with h1 | h1 | h1 <;>
    rcases hvals 2 with h2 | h2 | h2
  all_goals
    try (exact absurd (h0.trans h1.symm) h01)
    try (exact absurd (h0.trans h2.symm) h02)
    try (exact absurd (h1.trans h2.symm) h12)
  all_goals
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2, List.getElem_cons_zero,
      List.getElem_cons_succ, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- The ternary word $\mathtt{122231113332}$ over `Fin 3`, having cutting distance $c = 3$. -/
@[expose] def threeCutTernaryWord : List (Fin 3) := [0, 1, 1, 1, 2, 0, 0, 0, 2, 2, 2, 1]

theorem cuttingDist_threeCutTernaryWord : shuffleCuttingDist threeCutTernaryWord = 3 := by
  have hev : IsEvenWord threeCutTernaryWord := (isEvenWord_iff_forall_even_count _).mpr fun a ↦ by
    have h0 : a = 0 ∨ a = 1 ∨ a = 2 := by
      rcases a with ⟨_ | _ | _ | _, ha⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    rcases h0 with rfl | rfl | rfl <;> decide
  have hle : shuffleCuttingDist threeCutTernaryWord ≤ 3 :=
    CanCutToShuffleSquare.shuffleCuttingDist_le ((canCutToShuffleSquare_def _ _).mpr
      ⟨[[0], [1, 1], [1, 2], [0, 0, 0, 2, 2, 2, 1]],
        Equiv.swap 1 3, rfl, rfl,
        isShuffleSquare_of_finset_witness _ ({0, 1, 4, 5, 7, 8} : Finset (Fin 12))
          (by decide) (by decide)⟩)
  have h2_all : (List.range 13).all (fun i ↦ (List.range (13 - i)).all fun d ↦
      let j := i + d; let b0 := threeCutTernaryWord.take i
      let b1 := (threeCutTernaryWord.drop i).take (j - i); let b2 := threeCutTernaryWord.drop j
      [b0 ++ b1 ++ b2, b0 ++ b2 ++ b1, b1 ++ b0 ++ b2,
       b1 ++ b2 ++ b0, b2 ++ b0 ++ b1, b2 ++ b1 ++ b0].all (!checkShuffleSquareBool ·)) = true :=
    by decide
  have hge : 3 ≤ shuffleCuttingDist threeCutTernaryWord :=
    le_shuffleCuttingDist_of_forall_not hev fun k hk hcut ↦ by
      have h2 : CanCutToShuffleSquare threeCutTernaryWord 2 := by
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact canCutToShuffleSquare_succ (canCutToShuffleSquare_succ hcut)
        · exact canCutToShuffleSquare_succ hcut
        · exact hcut
      obtain ⟨B, σ, hlen, hflat, hss⟩ := (canCutToShuffleSquare_def _ _).mp h2
      rcases B with _ | ⟨B₀, _ | ⟨B₁, _ | ⟨B₂, _ | _⟩⟩⟩ <;> simp at hlen
      let i := B₀.length; let j := B₀.length + B₁.length
      have hsum : B₀.length + B₁.length + B₂.length = 12 := by
        have hl := congrArg List.length hflat; simp [threeCutTernaryWord] at hl; omega
      have hb0 : threeCutTernaryWord.take i = B₀ := by rw [← hflat]; simp [i]
      have hb1 : (threeCutTernaryWord.drop i).take (j - i) = B₁ := by rw [← hflat]; simp [i, j]
      have hb2 : threeCutTernaryWord.drop j = B₂ := by rw [← hflat]; simp [j]
      rw [List.all_eq_true] at h2_all
      have hperm := List.all_eq_true.mp ((List.all_eq_true.mp (h2_all i
        (List.mem_range.mpr (by omega)))) (j - i) (List.mem_range.mpr (by omega)))
      let σ' : Equiv.Perm (Fin 3) := Equiv.permCongr (finCongr rfl) σ
      have hre_mem := fin3_perm_flatten_mem σ' B₀ B₁ B₂; rw [← hb0, ← hb1, ← hb2] at hre_mem
      have hchk := hperm _ (by
        simpa only [show i + (j - i) - i = j - i by omega, show i + (j - i) = j by omega]
          using hre_mem)
      simp only [Bool.not_eq_true'] at hchk
      have hss' : IsShuffleSquare
          (List.ofFn fun idx : Fin 3 ↦ [B₀, B₁, B₂][(σ' idx).1]).flatten := by
        rw [show (List.ofFn fun idx : Fin 3 ↦ [B₀, B₁, B₂][(σ' idx).1]) =
            List.ofFn fun idx : Fin [B₀, B₁, B₂].length ↦ [B₀, B₁, B₂][(σ idx).1] from
          List.ext_getElem rfl fun p _ _ ↦ by simp [σ']]; exact hss
      rw [← hb0, ← hb1, ← hb2] at hss'; exact not_isShuffleSquare_of_check_false hchk hss'
  omega

/-! ### Section 6.4 Reverse shuffle squares and alignment-free ordered graphs -/

/-- Twins $(I, J)$ form reverse twins in $w$ if $I$ and $J$ are disjoint and `subword w I` equals
`(subword w J).reverse`. -/
@[expose] def IsReverseTwins {α : Type*} (w : List α) (I J : Finset (Fin w.length)) : Prop :=
  Disjoint I J ∧ subword w I = (subword w J).reverse

@[simp, grind =]
theorem isReverseTwins_iff {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    IsReverseTwins w I J ↔ Disjoint I J ∧ subword w I = (subword w J).reverse := by rfl

/-- A word $w$ is a reverse shuffle square if it splits into two complementary reverse twins. -/
@[expose] def IsReverseShuffleSquare {α : Type*} (w : List α) : Prop :=
  ∃ I J : Finset (Fin w.length), IsReverseTwins w I J ∧ 2 * I.card = w.length

@[simp, grind =]
theorem isReverseShuffleSquare_iff {α : Type*} (w : List α) :
    IsReverseShuffleSquare w ↔
      ∃ I J : Finset (Fin w.length), IsReverseTwins w I J ∧ 2 * I.card = w.length := by rfl

/-- Two edges $e, f$ form an alignment in $G$ if $\max e < \min f$. -/
@[expose] def IsAlignment {α β : Type*} [LinearOrder α] (G : Graph α β) (e f : β) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : α, G.IsLink e u₁ v₁ ∧ G.IsLink f u₂ v₂ ∧ max u₁ v₁ < min u₂ v₂

/-- An ordered multigraph $G$ is alignment-free if no two edges form an alignment. -/
@[expose] def IsAlignmentFree {α β : Type*} [LinearOrder α] (G : Graph α β) : Prop :=
  ∀ e f : β, ¬ IsAlignment G e f

theorem IsAlignmentFree.map_of_monotone {α α' β : Type*} [LinearOrder α] [LinearOrder α']
    {G : Graph α β} {f : α → α'} (hf : Monotone f) (hG : IsAlignmentFree G) :
    IsAlignmentFree (G.map f) := by
  intro e₁ e₂ ⟨x₁, y₁, x₂, y₂, he₁, he₂, hlt⟩
  rw [Graph.map_isLink] at he₁ he₂
  obtain ⟨u₁, v₁, hu₁, rfl, rfl⟩ := he₁; obtain ⟨u₂, v₂, hu₂, rfl, rfl⟩ := he₂
  rw [← hf.map_max, ← hf.map_min] at hlt
  exact hG e₁ e₂ ⟨u₁, v₁, u₂, v₂, hu₁, hu₂, not_le.mp fun hle ↦ not_le_of_gt hlt (hf hle)⟩

/-- Reverse matching multigraph on `Fin w.length` pairing the $k$-th element of $I$ with the
$(|J| - 1 - k)$-th element of $J$. -/
def reverseTwinsMatching {α : Type*} (w : List α) (I J : Finset (Fin w.length)) :
    Graph (Fin w.length) (Fin I.card) where
  vertexSet := Set.univ
  edgeSet := {k | J.card = I.card}
  IsLink k x y := ∃ hJI : J.card = I.card,
    s(I.orderEmbOfFin rfl k, J.orderEmbOfFin hJI ⟨I.card - 1 - k.1, by omega⟩) = s(x, y)
  isLink_symm := by rintro k _; exact ⟨fun x y ⟨hJI, hsym⟩ ↦ ⟨hJI, hsym.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro k x y v z ⟨_, hs₁⟩ ⟨_, hs₂⟩
    have h := hs₁.symm.trans hs₂; rw [Sym2.eq_iff] at h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink k := by
    simp only [Set.mem_ofPred_eq]; exact ⟨fun h ↦ ⟨_, _, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- `reverseTwinsMatching w I J` is always alignment-free. -/
theorem isAlignmentFree_reverseTwinsMatching {α : Type*} (w : List α)
    (I J : Finset (Fin w.length)) : IsAlignmentFree (reverseTwinsMatching w I J) :=
  fun e₁ e₂ ⟨u₁, v₁, u₂, v₂, ⟨hJI₁, hs₁⟩, ⟨hJI₂, hs₂⟩, hlt⟩ ↦ by
    let a₁ := I.orderEmbOfFin rfl e₁
    let b₁ := J.orderEmbOfFin hJI₁ ⟨I.card - 1 - e₁.1, by omega⟩
    let a₂ := I.orderEmbOfFin rfl e₂
    let b₂ := J.orderEmbOfFin hJI₂ ⟨I.card - 1 - e₂.1, by omega⟩
    have hmax1 : max u₁ v₁ = max a₁ b₁ := by
      rw [Sym2.eq_iff] at hs₁; rcases hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact max_comm _ _
    have hmin2 : min u₂ v₂ = min a₂ b₂ := by
      rw [Sym2.eq_iff] at hs₂; rcases hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact min_comm _ _
    rw [hmax1, hmin2] at hlt
    rcases le_total e₁ e₂ with hle | hle
    · have hb : b₂ ≤ b₁ := (J.orderEmbOfFin hJI₁).monotone <| by
        change I.card - 1 - e₂.1 ≤ I.card - 1 - e₁.1; change e₁.1 ≤ e₂.1 at hle; omega
      exact not_le_of_gt hlt ((min_le_right a₂ b₂).trans (hb.trans (le_max_right a₁ b₁)))
    · exact not_le_of_gt hlt ((min_le_left a₂ b₂).trans
        (((I.orderEmbOfFin rfl).monotone hle).trans (le_max_left a₁ b₁)))

/-- Necessity of an alignment-free same-letter full-degree ordered multigraph on the runs of
every reverse shuffle square $w$. -/
theorem exists_isAlignmentFree_graph_of_isReverseShuffleSquare {α : Type*} [DecidableEq α]
    {w : List α} (hw : IsReverseShuffleSquare w) :
    ∃ (G : Graph (Fin (runs w).length) (Fin (w.length / 2))),
      (∀ ⦃e u v⦄, G.IsLink e u v → runLetter w u = runLetter w v) ∧
      (∀ u : Fin (runs w).length, G.degree u = runLen w u) ∧ IsAlignmentFree G := by
  classical
  obtain ⟨I, J, ⟨hdisj, hrev⟩, hlen⟩ := (isReverseShuffleSquare_iff w).mp hw
  have hJI : J.card = I.card := by
    have hlen' := congrArg List.length hrev
    simpa [List.length_reverse, length_subword] using hlen'.symm
  let G0 := (reverseTwinsMatching w I J).map (runIndexOf w)
  have hG0_let : ∀ ⦃e u v⦄, G0.IsLink e u v → runLetter w u = runLetter w v := by
    intro e u v hlink; rw [Graph.map_isLink] at hlink
    obtain ⟨x, y, ⟨hJI', hsym⟩, rfl, rfl⟩ := hlink
    rw [← getElem_eq_runLetter_runIndexOf, ← getElem_eq_runLetter_runIndexOf]
    have hweq : w[(I.orderEmbOfFin rfl e).1] =
        w[(J.orderEmbOfFin hJI' ⟨I.card - 1 - e.1, by omega⟩).1] := by
      have hkI : e.1 < (subword w I).length := by simp
      have hlen_sub : (subword w J).length = I.card := by simp [hJI']
      have hget : (subword w I)[e.1]'hkI =
          (subword w J).reverse[e.1]'(by simpa [hrev] using hkI) := by simp [hrev]
      rw [getElem_subword, List.getElem_reverse, getElem_subword] at hget
      have heqI := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := I) (h := rfl) (h' := rfl)
        (i := e) (j := ⟨e.1, by simp⟩)).mpr rfl
      have heqJ := (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := J) (h := rfl) (h' := hJI')
        (i := ⟨(subword w J).length - 1 - e.1, by simp [hlen_sub]; omega⟩)
        (j := ⟨I.card - 1 - e.1, by omega⟩)).mpr (by simp [hlen_sub])
      exact (congrArg (fun idx : Fin w.length ↦ w[idx.1]) heqI).trans
        (hget.trans (congrArg (fun idx : Fin w.length ↦ w[idx.1]) heqJ))
    rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hweq
    · exact hweq.symm
  have huniv_IJ : I ∪ J = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) <| by
    rw [Finset.card_union_of_disjoint hdisj, hJI, Finset.card_univ, Fintype.card_fin]; omega
  have hG0_deg : ∀ u : Fin (runs w).length, G0.degree u = runLen w u := fun u ↦ by
    let a : Fin I.card → Fin w.length := fun k ↦ I.orderEmbOfFin rfl k
    let b : Fin I.card → Fin w.length :=
      fun k ↦ J.orderEmbOfFin hJI ⟨I.card - 1 - k.1, by omega⟩
    let A := Finset.univ.filter fun k : Fin I.card ↦ runIndexOf w (a k) = u
    let B := Finset.univ.filter fun k : Fin I.card ↦ runIndexOf w (b k) = u
    have hinc_eq : G0.incidenceSet u = ↑(A ∪ B) := Set.ext fun k ↦ by
      simp only [Graph.mem_incidenceSet, G0, reverseTwinsMatching,
        Finset.mem_coe, Finset.mem_union]
      refine ⟨fun ⟨v, x, y, ⟨_, hsym⟩, hx, _⟩ ↦ ?_, fun h ↦ h.elim
        (fun ha ↦ ⟨runIndexOf w (b k), a k, b k, ⟨hJI, rfl⟩, (Finset.mem_filter.mp ha).2, rfl⟩)
        (fun hb ↦ ⟨runIndexOf w (a k), b k, a k, ⟨hJI, Sym2.eq_swap⟩,
          (Finset.mem_filter.mp hb).2, rfl⟩)⟩
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hloop_eq : G0.loopSet u = ↑(A ∩ B) := Set.ext fun k ↦ by
      simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff, G0, Graph.map_isLink,
        reverseTwinsMatching, Finset.mem_coe, Finset.mem_inter]
      refine ⟨fun ⟨x, y, ⟨_, hsym⟩, hx, hy⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨a k, b k, ⟨hJI, rfl⟩,
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩⟩
      rw [Sym2.eq_iff] at hsym; rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    rw [G0.degree_eq_ncard_add_ncard (Set.toFinite _), hinc_eq, hloop_eq,
      Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_union_add_card_inter]
    have hA_card : A.card = (I ∩ runSupport w u).card := Finset.card_bij (fun k _ ↦ a k)
      (fun k hk ↦ Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem I rfl _,
        mem_runSupport_iff_runIndexOf_eq.mpr (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ (I.orderEmbOfFin rfl).injective h) fun x hx ↦ by
        obtain ⟨hxI, hxU⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, rfl⟩ := (Finset.range_orderEmbOfFin (s := I) (h := rfl) ▸ hxI :
          x ∈ Set.range (I.orderEmbOfFin rfl))
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_runSupport_iff_runIndexOf_eq.mp hxU⟩, rfl⟩
    have hB_card : B.card = (J ∩ runSupport w u).card := Finset.card_bij (fun k _ ↦ b k)
      (fun k hk ↦ Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem J hJI _,
        mem_runSupport_iff_runIndexOf_eq.mpr (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ by
        have heq := congrArg Fin.val ((J.orderEmbOfFin hJI).injective h)
        dsimp at heq; ext; omega) fun x hx ↦ by
        obtain ⟨hxJ, hxU⟩ := Finset.mem_inter.mp hx
        obtain ⟨k, rfl⟩ := (Finset.range_orderEmbOfFin (s := J) (h := hJI) ▸ hxJ :
          x ∈ Set.range (J.orderEmbOfFin hJI))
        let k' : Fin I.card := ⟨I.card - 1 - k.1, by omega⟩
        have hbk : b k' = J.orderEmbOfFin hJI k :=
          congrArg (J.orderEmbOfFin hJI) (Fin.ext (by dsimp [b, k']; omega))
        exact ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hbk]; exact mem_runSupport_iff_runIndexOf_eq.mp hxU⟩, hbk⟩
    have hdisj_u : Disjoint (I ∩ runSupport w u) (J ∩ runSupport w u) :=
      hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [hA_card, hB_card, ← Finset.card_union_of_disjoint hdisj_u,
      ← Finset.union_inter_distrib_right, huniv_IJ, Finset.univ_inter, card_runSupport]
  have hG0_af : IsAlignmentFree G0 :=
    (isAlignmentFree_reverseTwinsMatching w I J).map_of_monotone (monotone_runIndexOf w)
  have hI_half : w.length / 2 = I.card := by omega
  generalize w.length / 2 = n at hI_half ⊢
  subst hI_half
  exact ⟨G0, hG0_let, hG0_deg, hG0_af⟩

/-! ### Necklace-splitting bound: cutting distance $\le 2$ to reverse shuffle squares -/

/-- Word `w` can be cut into `c + 1` consecutive blocks and reassembled into a reverse shuffle
square. -/
def CanCutToReverseShuffleSquare {α : Type*} (w : List α) (c : ℕ) : Prop :=
  ∃ (B : List (List α)) (σ : Equiv.Perm (Fin B.length)),
    B.length = c + 1 ∧ B.flatten = w ∧
      IsReverseShuffleSquare ((List.ofFn fun i : Fin B.length ↦ B[(σ i).1]).flatten)

theorem canCutToReverseShuffleSquare_def {α : Type*} (w : List α) (c : ℕ) :
    CanCutToReverseShuffleSquare w c ↔
      ∃ (B : List (List α)) (σ : Equiv.Perm (Fin B.length)),
        B.length = c + 1 ∧ B.flatten = w ∧
          IsReverseShuffleSquare ((List.ofFn fun i : Fin B.length ↦ B[(σ i).1]).flatten) := by rfl

/-- Cutting distance to reverse shuffle squares: minimum number of cuts needed to reassemble
consecutive blocks of `w` into a reverse shuffle square. -/
noncomputable def reverseCuttingDist {α : Type*} (w : List α) : ℕ := by
  classical
  exact if h : ∃ c, CanCutToReverseShuffleSquare w c then Nat.find h else 0

theorem CanCutToReverseShuffleSquare.reverseCuttingDist_le {α : Type*} {w : List α} {c : ℕ}
    (h : CanCutToReverseShuffleSquare w c) : reverseCuttingDist w ≤ c := by
  classical
  rw [reverseCuttingDist]; split_ifs with hex
  · exact Nat.find_le h
  · exact absurd ⟨c, h⟩ hex

private theorem filter_beq_bool_eq_replicate :
    ∀ (u : List Bool) (b : Bool), u.filter (· == b) = List.replicate (u.count b) b
  | [], _ => rfl
  | x :: xs, b => by
    by_cases h : x = b
    · subst h; simp [List.replicate_succ, filter_beq_bool_eq_replicate xs x]
    · have hne : (x == b) = false := beq_false_of_ne h
      have hne' : (b == x) = false := beq_false_of_ne (Ne.symm h)
      simp [hne, h, filter_beq_bool_eq_replicate xs b]

private theorem map_filter_finRange_eq_filter :
    ∀ (u : List Bool) (b : Bool),
      ((List.finRange u.length).filter (fun i : Fin u.length ↦ u[i.1] == b)).map
        (fun i : Fin u.length ↦ u[i.1]) = u.filter (· == b)
  | [], _ => rfl
  | x :: xs, b => by
    have hsucc : List.finRange (x :: xs).length = 0 :: (List.finRange xs.length).map Fin.succ :=
      List.finRange_succ
    rw [hsucc, List.filter_cons, List.filter_cons, List.filter_map]
    have h0 : (x :: xs)[(0 : Fin (x :: xs).length).1] = x := rfl
    have hf : ((List.finRange xs.length).filter
        ((fun i : Fin (x :: xs).length ↦ (x :: xs)[i.1] == b) ∘ Fin.succ)).map
        ((fun i : Fin (x :: xs).length ↦ (x :: xs)[i.1]) ∘ Fin.succ) =
        xs.filter (· == b) := map_filter_finRange_eq_filter xs b
    rw [h0]
    by_cases h : (x == b) = true
    · simp only [h, ↓reduceIte, List.map_cons, List.map_map, h0, hf]
    · have hfalse : (x == b) = false := Bool.eq_false_iff.mpr h
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, List.map_map, hf]

private theorem isReverseShuffleSquare_append_of_count_eq {u v : List Bool}
    (hlen : u.length = v.length) (hcnt : u.count true = v.count true) :
    IsReverseShuffleSquare (u ++ v) := by
  let w := u ++ v
  let n := u.length
  have huw : u.length ≤ w.length := by simp [w]
  have hvw : ∀ i : Fin v.length, u.length + i.1 < w.length := fun i ↦ by simp [w]
  let P : Fin w.length → Bool := fun k ↦ if k.1 < n then w[k.1] else !w[k.1]
  let I : Finset (Fin w.length) := Finset.univ.filter fun k ↦ P k = true
  let J : Finset (Fin w.length) := Finset.univ.filter fun k ↦ P k = false
  have hdisj : Disjoint I J := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by rw [h₁] at h₂; cases h₂
  have hcnt_f : u.count false = v.count false := by
    have hu := count_bool_add u; have hv := count_bool_add v; omega
  have hfin_split : List.finRange w.length =
      (List.finRange u.length).map (Fin.castLE huw) ++
      (List.finRange v.length).map (fun i : Fin v.length ↦ ⟨u.length + i.1, hvw i⟩) := by
    refine List.ext_getElem (by simp [w]) fun k hk₁ _ ↦ ?_
    rw [List.getElem_finRange]
    by_cases hk : k < u.length
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      simp only [List.length_map, List.length_finRange, List.getElem_finRange]
      ext; dsimp; omega
  have hsub : ∀ b : Bool, subword w (Finset.univ.filter fun k ↦ P k = b) =
      List.replicate (u.count b) b ++ List.replicate (v.count (!b)) (!b) := fun b ↦ by
    rw [subword_eq_map_filter_finRange]
    have hfB : (List.finRange w.length).filter (· ∈ Finset.univ.filter fun k ↦ P k = b) =
        (List.finRange w.length).filter (fun k ↦ P k == b) := by
      congr 1; ext k; simp; cases P k <;> cases b <;> rfl
    rw [hfB, hfin_split, List.filter_append, List.map_append]
    congr 1
    · rw [List.filter_map, List.map_map]
      have h1 : (List.finRange u.length).filter ((fun k ↦ P k == b) ∘ Fin.castLE huw) =
          (List.finRange u.length).filter (fun i : Fin u.length ↦ u[i.1] == b) := by
        congr 1; ext i; have hi : i.1 < n := i.2; dsimp [P, Function.comp_def]
        simp only [hi, ↓reduceIte, w, List.getElem_append_left i.2]
      have h2 : (fun i : Fin u.length ↦ w[(Fin.castLE huw i).1]) =
          (fun i : Fin u.length ↦ u[i.1]) := funext fun i ↦ List.getElem_append_left i.2
      rw [h1, Function.comp_def, h2, map_filter_finRange_eq_filter, filter_beq_bool_eq_replicate]
    · rw [List.filter_map, List.map_map]
      have h1 : (List.finRange v.length).filter
          ((fun k ↦ P k == b) ∘ fun i : Fin v.length ↦ ⟨u.length + i.1, hvw i⟩) =
          (List.finRange v.length).filter (fun i : Fin v.length ↦ v[i.1] == !b) := by
        congr 1; ext i; have hnot : ¬ (u.length + i.1 < n) := by dsimp [n]; omega
        dsimp [P, w, Function.comp_def]
        simp only [hnot, ↓reduceIte, List.getElem_append_right (Nat.le_add_right u.length i.1),
          Nat.add_sub_cancel_left]
        cases v[i.1] <;> cases b <;> rfl
      have h2 : (fun i : Fin v.length ↦ w[u.length + i.1]'(hvw i)) =
          (fun i : Fin v.length ↦ v[i.1]) := funext fun i ↦ by
        dsimp [w]
        simp only [List.getElem_append_right (Nat.le_add_right u.length i.1),
          Nat.add_sub_cancel_left]
      rw [h1, Function.comp_def, h2, map_filter_finRange_eq_filter, filter_beq_bool_eq_replicate]
  have hsubI : subword w I =
      List.replicate (u.count true) true ++ List.replicate (v.count false) false := hsub true
  have hsubJ : subword w J =
      List.replicate (u.count false) false ++ List.replicate (v.count true) true := hsub false
  have hrev : subword w I = (subword w J).reverse := by
    rw [hsubI, hsubJ, List.reverse_append, List.reverse_replicate, List.reverse_replicate,
      hcnt, hcnt_f]
  have hcard : 2 * I.card = w.length := by
    have hl := congrArg List.length hsubI
    have hadd := count_bool_add u
    simp only [length_subword, List.length_append, List.length_replicate] at hl
    simp only [w, List.length_append]
    omega
  exact (isReverseShuffleSquare_iff w).mpr ⟨I, J, ⟨hdisj, hrev⟩, hcard⟩

private theorem discrete_ivt_step {f : ℕ → ℕ} {n a : ℕ}
    (hstep : ∀ i < n, f i ≤ f (i + 1) + 1 ∧ f (i + 1) ≤ f i + 1)
    (hsum : f 0 + f n = 2 * a) : ∃ i ≤ n, f i = a := by
  suffices ∀ k ≤ n, (f 0 ≤ a → f k ≤ a ∨ ∃ i ≤ k, f i = a) ∧
      (a ≤ f 0 → a ≤ f k ∨ ∃ i ≤ k, f i = a) by
    obtain ⟨h1, h2⟩ := this n le_rfl
    rcases le_total (f 0) a with hle | hge
    · rcases h1 hle with hfn_le | hex
      · exact ⟨n, le_rfl, by omega⟩
      · exact hex
    · rcases h2 hge with ha_le | hex
      · exact ⟨n, le_rfl, by omega⟩
      · exact hex
  intro k hk; induction k with
  | zero => exact ⟨fun h0 ↦ Or.inl h0, fun h0 ↦ Or.inl h0⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨hs1, hs2⟩ := hstep k (by omega)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rcases ih1 h0 with hfk_le | ⟨i, hi, rfl⟩
      · rcases le_or_gt (f (k + 1)) a with hle' | hgt'
        · exact Or.inl hle'
        · exact Or.inr ⟨k, by omega, by omega⟩
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rcases ih2 h0 with ha_le_fk | ⟨i, hi, rfl⟩
      · rcases le_or_gt a (f (k + 1)) with hle' | hgt'
        · exact Or.inl hle'
        · exact Or.inr ⟨k, by omega, by omega⟩
      · exact Or.inr ⟨i, by omega, rfl⟩

/-- Every even binary word can be cut with at most $2$ cuts ($3$ consecutive blocks) and
reassembled into a reverse shuffle square. -/
theorem canCutToReverseShuffleSquare_two_of_isEvenWord {w : List Bool} (hev : IsEvenWord w) :
    CanCutToReverseShuffleSquare w 2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (isEvenWord_bool_iff w).mp hev
  have hlen_w : w.length = 2 * (a + b) := by
    have hs := count_bool_add w; omega
  let n := a + b
  let U : ℕ → List Bool := fun i ↦ (w.drop i).take n
  let f : ℕ → ℕ := fun i ↦ (U i).count true
  have hf_step : ∀ i < n, f i ≤ f (i + 1) + 1 ∧ f (i + 1) ≤ f i + 1 := fun i hi ↦ by
    have hi_lt : i < w.length := by omega
    have hin_lt : i + n < w.length := by omega
    have hdrop1 : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm_sub : n - 1 = m := by omega
    have hm_lt : m < (w.drop (i + 1)).length := by simp [hlen_w]; omega
    have hUi : U i = w[i] :: (w.drop (i + 1)).take m := by
      dsimp [U]; rw [hdrop1, hm, List.take_succ_cons]
    have hUi1 : U (i + 1) = (w.drop (i + 1)).take m ++ [(w.drop (i + 1))[m]'hm_lt] := by
      dsimp [U]; rw [hm, List.take_succ_eq_append_getElem hm_lt]
    dsimp [f]; rw [hUi, hUi1, List.count_cons, List.count_append]
    cases w[i] <;> cases (w.drop (i + 1))[m]'hm_lt <;> simp <;> omega
  have hf_sum : f 0 + f n = 2 * a := by
    have h0n : U 0 ++ U n = w := by
      dsimp [U]
      rw [List.drop_zero, show (w.drop n).take n = w.drop n from
        List.take_of_length_le (by simp [hlen_w]; omega), List.take_append_drop]
    have hc := congrArg (List.count true) h0n
    rw [List.count_append] at hc; dsimp [f]; omega
  obtain ⟨i, hi_le, hfi⟩ := discrete_ivt_step hf_step hf_sum
  let B₀ := w.take i
  let B₁ := (w.drop i).take n
  let B₂ := w.drop (i + n)
  have hflat : [B₀, B₁, B₂].flatten = w := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, B₀, B₁, B₂]
    have h1 : (w.drop i).take n ++ w.drop (i + n) = w.drop i := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [h1, List.take_append_drop]
  have hB1_len : B₁.length = n := by simp [B₁, hlen_w]; omega
  have hV_len : (B₀ ++ B₂).length = n := by
    have hl := congrArg List.length hflat
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, hB1_len]
      at hl
    rw [List.length_append]; omega
  have hV_cnt : (B₀ ++ B₂).count true = a := by
    have hc := congrArg (List.count true) hflat
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append] at hc
    have hB1_cnt : B₁.count true = a := hfi
    rw [List.count_append]; omega
  refine ⟨[B₀, B₁, B₂], Equiv.swap 0 1, rfl, hflat, ?_⟩
  have hre : (List.ofFn fun idx : Fin 3 ↦ [B₀, B₁, B₂][(Equiv.swap (0 : Fin 3) 1 idx).1]).flatten =
      B₁ ++ (B₀ ++ B₂) := by
    have h0 : (Equiv.swap (0 : Fin 3) 1 0).1 = 1 := rfl
    have h1 : (Equiv.swap (0 : Fin 3) 1 1).1 = 0 := rfl
    have h2 : (Equiv.swap (0 : Fin 3) 1 2).1 = 2 := rfl
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2, List.getElem_cons_zero,
      List.getElem_cons_succ, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact hre.symm ▸ isReverseShuffleSquare_append_of_count_eq (hB1_len.trans hV_len.symm)
    (hfi.trans hV_cnt.symm)

/-- Every even binary word has cutting distance at most $2$ to a reverse shuffle square. -/
theorem reverseCuttingDist_le_two_of_isEvenWord {w : List Bool} (hev : IsEvenWord w) :
    reverseCuttingDist w ≤ 2 :=
  (canCutToReverseShuffleSquare_two_of_isEvenWord hev).reverseCuttingDist_le

private theorem isReverseShuffleSquare_of_finset_witness {α : Type*} (w : List α)
    (I J : Finset (Fin w.length)) (hinter : I ∩ J = ∅) (hcard : 2 * I.card = w.length)
    (hrev : ((List.finRange w.length).filter (· ∈ I)).map (fun j ↦ w[j.1]) =
      (((List.finRange w.length).filter (· ∈ J)).map (fun j ↦ w[j.1])).reverse) :
    IsReverseShuffleSquare w :=
  (isReverseShuffleSquare_iff w).mpr ⟨I, J, ⟨Finset.disjoint_iff_inter_eq_empty.mpr hinter, by
    rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange]; exact hrev⟩, hcard⟩

/-- The $12$-bit binary word $\mathtt{100110101010}$ from Section 6.4, splitting into
$\mathtt{100110}$ and its reverse $\mathtt{011001}$. -/
@[expose] def reverseSquareExampleWord : List Bool :=
  [true, false, false, true, true, false, true, false, true, false, true, false]

theorem reverseSquareExampleWord_def :
    reverseSquareExampleWord =
      [true, false, false, true, true, false, true, false, true, false, true, false] := by rfl

/-- `reverseSquareExampleWord` is a reverse shuffle square. -/
theorem isReverseShuffleSquare_reverseSquareExampleWord :
    IsReverseShuffleSquare reverseSquareExampleWord :=
  isReverseShuffleSquare_of_finset_witness reverseSquareExampleWord
    ({0, 1, 5, 6, 8, 11} : Finset (Fin 12)) ({2, 3, 4, 7, 9, 10} : Finset (Fin 12))
    (by decide) (by decide) (by decide)

/-- The square word $\mathtt{0011}$ is not a reverse shuffle square. -/
theorem not_isReverseShuffleSquare_false_false_true_true :
    ¬ IsReverseShuffleSquare [false, false, true, true] := by
  rw [isReverseShuffleSquare_iff]; rintro ⟨I, J, ⟨hdisj, hrev⟩, hcard⟩
  rw [subword_eq_map_filter_finRange, subword_eq_map_filter_finRange] at hrev
  have hfin : ∀ A B : Finset (Fin 4), ¬ (Disjoint A B ∧
      ((List.finRange 4).filter (· ∈ A)).map (fun j ↦ ([false,false,true,true] : List Bool)[j.1])
        = (((List.finRange 4).filter (· ∈ B)).map
          (fun j ↦ ([false,false,true,true] : List Bool)[j.1])).reverse ∧ 2 * A.card = 4) := by
    decide
  exact hfin I J ⟨hdisj, hrev, hcard⟩

end Papers.arxiv_2503_22043
