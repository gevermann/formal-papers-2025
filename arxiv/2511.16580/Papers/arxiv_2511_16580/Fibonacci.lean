module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.RookPolynomial
public import PaperLib.Combinatorics.Enumerative.Kaplansky
public import PaperLib.Combinatorics.Words.FactorAvoidance
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2511_16580.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Block-Separated Overpartitions: Fibonacci Structure and Symmetric Expansion

Formalization of Section `\label{sec:fibonacci}` of El-Mehdi Mehiri, "Block-Separated
Overpartitions: Fibonacci Structure and Euler Factorization" (`arXiv:2511.16580v2`), covering
`11`-avoiding binary words, the board-length disproof and sharp length-`(r + 1)` repair for
`{[0], [1, 0]}`-tilings, independent sets on `SimpleGraph.pathGraph r`, automaton matrix
realizations of `Nat.fib (r + 2)` and `Polynomial.fibonacciRookPoly R r`, Theorem 1, and the
`y`-refined bivariate expansion.

## Main declarations

- **Binary words avoiding `11`**: `avoids11Words`, `mem_avoids11Words_iff`,
  `mem_avoids11Words_iff_indicator`, `blockSeparatedForPartitionEquivWords`, `card_avoids11Words`,
  `card_blockSeparated_for_partition`.
- **`{[0], [1, 0]}`-tilings (disproof and sharp repair)**: `IsZeroOneZeroTiling`,
  `tilingsOfLength`, `flatten_getLast_eq_zero_of_isZeroOneZeroTiling`,
  `not_tiling_of_singleton_one`, `card_tilingsOfLength`, `ncard_isZeroOneZeroTiling_length`,
  `card_tilingsOfLength_one_ne_avoids11Words_one`, `card_tilingsOfLength_lt_card_avoids11Words`,
  `avoids11ListEquivTilings`, `avoids11WordsEquivList`, `avoids11WordsEquivTilings`,
  `card_tilingsOfLength_succ`, `ncard_isZeroOneZeroTiling_length_succ`.
- **Independent sets on `SimpleGraph.pathGraph r`**: `avoids11WordsEquivIndepSet`,
  `blockSeparatedForPartitionEquivIndepSet`, `avoids11WordsCardEquivNIndepSet`,
  `ncard_isNIndepSet_pathGraph`, `ncard_isIndepSet_pathGraph`, `sum_choose_eq_fib_add_two`.
- **Automaton and Fibonacci rook polynomials**: `fibAutomatonMatrix`,
  `weightedFibAutomatonMatrix`, `vecMul_weightedFibAutomatonMatrix_pow_dotProduct`,
  `vecMul_fibAutomatonMatrix_pow_dotProduct`, `fibonacciRookPoly_eq_sum_choose`,
  `eval_fibonacciRookPoly_eq_sum_choose`,
  `sum_X_pow_card_isBlockSeparated_eq_fibonacciRookPoly`,
  `sum_pow_card_isBlockSeparated_eq_eval_fibonacciRookPoly`.
- **Symmetric expansion (Theorem 1, `thm:symm-expansion`) and `y`-refinement**:
  `elemSymmBlockSeries`, `tendsto_esymm_blockGenSeries`, `hasSum_elemSymmBlockSeries`,
  `coeff_elemSymmBlockSeries`, `coeff_blockSeparatedSeries_eq_sum_fib_mul_elemSymm`,
  `hasSum_blockSeparatedSeries_eq_fib_smul_elemSymm`, `blockSeparatedSeriesY`,
  `map_evalRingHom_one_blockSeparatedSeriesY`,
  `coeff_blockSeparatedSeriesY_eq_sum_fibonacciRookPoly_mul_elemSymm`,
  `hasSum_blockSeparatedSeriesY_eq_fibonacciRookPoly_mul_elemSymm`.

## Source correspondence

Corresponds to Section `\label{sec:fibonacci}` of `main.tex`
(`arXiv:2511.16580v2`, `main.tex:283-436`): binary words avoiding `11` (`295-314`),
`{[0], [1, 0]}`-tilings (`308-310`), path-graph independent sets (`317-338`), automaton matrices
and Fibonacci rook polynomials (`341-367`), and Theorem 1 `\label{thm:symm-expansion}` with its
`y`-refined bivariate analogue (`372-427`).
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset Matrix Polynomial PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Binary Words Avoiding `11` -/

private theorem fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private theorem two_elem_infix_of_lt {α : Type*} {w : List α} {i : ℕ} (hi : i + 1 < w.length) :
    [w[i], w[i + 1]] <:+: w := by
  refine ⟨w.take i, w.drop (i + 2), ?_⟩
  simp [List.append_assoc]

private theorem avoidsFactorSet_11_iff_getElem {w : List (Fin 2)} :
    List.AvoidsFactorSet {([1, 1] : List (Fin 2))} w ↔
      ∀ (i : ℕ) (hi : i + 1 < w.length), ¬ (w[i] = 1 ∧ w[i + 1] = 1) := by
  rw [List.avoidsFactorSet_iff]
  refine ⟨fun h i hi ⟨h0, h1⟩ ↦ ?_, ?_⟩
  · have hinf := two_elem_infix_of_lt hi; rw [h0, h1] at hinf; exact h [1, 1] rfl hinf
  · rintro h u rfl ⟨l, t, hlt⟩
    have hlen := congrArg List.length hlt
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hw_eq : w = l ++ ([1, 1] ++ t) := by simpa [List.append_assoc] using hlt.symm
    exact h l.length (by omega) ⟨by simp [hw_eq], by simp [hw_eq]⟩

/-- The finite set of length-`r` binary words `Fin r → Fin 2` whose list representation
`List.ofFn v` avoids the contiguous factor `[1, 1]`. -/
def avoids11Words (r : ℕ) : Finset (Fin r → Fin 2) :=
  let _ : DecidablePred (fun v : Fin r → Fin 2 ↦
      List.AvoidsFactorSet {([1, 1] : List (Fin 2))} (List.ofFn v)) :=
    fun v ↦ decidable_of_iff (¬ ([1, 1] : List (Fin 2)) <:+: List.ofFn v) (by simp)
  {v | List.AvoidsFactorSet {([1, 1] : List (Fin 2))} (List.ofFn v)}

theorem avoids11Words_def (r : ℕ) :
    (avoids11Words r : Set (Fin r → Fin 2)) =
      {v | List.AvoidsFactorSet {([1, 1] : List (Fin 2))} (List.ofFn v)} := by
  ext v; simp [avoids11Words]

@[simp, grind =]
theorem mem_avoids11Words {r : ℕ} {v : Fin r → Fin 2} :
    v ∈ avoids11Words r ↔ List.AvoidsFactorSet {([1, 1] : List (Fin 2))} (List.ofFn v) := by
  simp [avoids11Words]

/-- Coordinatewise characterization of `avoids11Words`: no two consecutive entries equal `1`. -/
theorem mem_avoids11Words_iff {r : ℕ} {v : Fin r → Fin 2} :
    v ∈ avoids11Words r ↔
      ∀ (i : Fin r) (hi : i.1 + 1 < r), ¬ (v i = 1 ∧ v ⟨i.1 + 1, hi⟩ = 1) := by
  rw [mem_avoids11Words, avoidsFactorSet_11_iff_getElem]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h0 := h i.1 (by simpa using hi); simp only [List.getElem_ofFn] at h0; exact h0
  · rw [List.length_ofFn] at hi
    have h0 := h ⟨i, by omega⟩ hi; simp only [List.getElem_ofFn]; exact h0

/-- Indicator-product characterization of `avoids11Words`: `w_i * w_{i+1} = 0` for all
`1 ≤ i < r` (in 0-indexed coordinates). -/
theorem mem_avoids11Words_iff_indicator {r : ℕ} {v : Fin r → Fin 2} :
    v ∈ avoids11Words r ↔
      ∀ (i : Fin r) (hi : i.1 + 1 < r), (v i).1 * (v ⟨i.1 + 1, hi⟩).1 = 0 := by
  rw [mem_avoids11Words_iff]
  refine forall₂_congr fun i hi ↦ ?_
  exact (by decide : ∀ a b : Fin 2, ¬ (a = 1 ∧ b = 1) ↔ a.1 * b.1 = 0) _ _

private theorem distinctPartsList_getElem_inj {n : ℕ} (p : Nat.Partition n) :
    Function.Injective (fun i : Fin p.parts.toFinset.card ↦
      (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.2)) := by
  have hnd : (distinctPartsList p).Nodup := (sortedGT_distinctPartsList p).pairwise.nodup
  exact fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private theorem mem_image_distinctParts {n : ℕ} (p : Nat.Partition n)
    (P : Fin p.parts.toFinset.card → Prop) [DecidablePred P] (j : Fin p.parts.toFinset.card) :
    (distinctPartsList p)[j.1]'(by rw [length_distinctPartsList]; exact j.2) ∈
      (Finset.univ.filter P).image
        (fun k ↦ (distinctPartsList p)[k.1]'(by rw [length_distinctPartsList]; exact k.2)) ↔
      P j := by
  rw [Finset.mem_image]
  refine ⟨fun ⟨k, hk, hkj⟩ ↦ ?_, fun hj ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
  rw [distinctPartsList_getElem_inj p hkj] at hk
  exact (Finset.mem_filter.mp hk).2

/-- Explicit equivalence between block-separated overlining patterns `S` on a partition `p` and
length-`p.parts.toFinset.card` binary words avoiding `11`, indexing the distinct part sizes in
decreasing order (`distinctPartsList p`). -/
def blockSeparatedForPartitionEquivWords {n : ℕ} (p : Nat.Partition n) :
    {S : Finset ℕ // IsBlockSeparatedOverpartition p S} ≃
      {v : Fin p.parts.toFinset.card → Fin 2 // v ∈ avoids11Words p.parts.toFinset.card} where
  toFun S :=
    ⟨fun i ↦
      if (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.2) ∈ S.1
      then 1 else 0, by
      rw [mem_avoids11Words_iff_indicator]
      intro i hi
      have hInd := (isBlockSeparatedOverpartition_iff_indicator.mp S.2).2 i.1
        (by rw [length_distinctPartsList]; exact hi)
      have hval : ∀ (P : Prop) [Decidable P],
          ((if P then (1 : Fin 2) else 0) : Fin 2).1 = if P then 1 else 0 := by
        intro P _; split_ifs <;> rfl
      simpa only [hval] using hInd⟩
  invFun v :=
    ⟨((Finset.univ : Finset (Fin p.parts.toFinset.card)).filter fun i ↦ v.1 i = 1).image
        (fun i ↦ (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.2)), by
      rw [isBlockSeparatedOverpartition_iff_indicator]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · rw [Nat.Partition.isOverpartition_iff]
        intro d hd; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        exact Multiset.mem_toFinset.mpr (mem_distinctPartsList.mp (List.getElem_mem _))
      · have hi' : i + 1 < p.parts.toFinset.card := by rwa [length_distinctPartsList] at hi
        have hv := (mem_avoids11Words_iff_indicator.mp v.2) ⟨i, by omega⟩ hi'
        have hm0 := mem_image_distinctParts p (fun k ↦ v.1 k = 1) ⟨i, by omega⟩
        have hm1 := mem_image_distinctParts p (fun k ↦ v.1 k = 1) ⟨i + 1, hi'⟩
        have hfin : ∀ b : Fin 2, (if b = 1 then (1 : ℕ) else 0) = b.1 := by decide
        simpa only [hm0, hm1, hfin] using hv⟩
  left_inv S := Subtype.ext <| by
    ext d; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hid⟩ ↦ ?_, fun hd ↦ ?_⟩
    · by_contra hnot; subst hid; simp [hnot] at hi
    · obtain ⟨i, hi, hid⟩ := List.getElem_of_mem
        (mem_distinctPartsList.mpr (Multiset.mem_toFinset.mp (S.2.isOverpartition hd)))
      exact ⟨⟨i, by rwa [length_distinctPartsList] at hi⟩, by simp [hid, hd], hid⟩
  right_inv v := Subtype.ext <| funext fun i ↦ by
    have hm := mem_image_distinctParts p (fun k ↦ v.1 k = 1) i
    have hfin : ∀ b : Fin 2, (if b = 1 then (1 : Fin 2) else 0) = b := by decide
    simpa only [hm] using hfin (v.1 i)

@[simp]
theorem blockSeparatedForPartitionEquivWords_apply_eq_one_iff {n : ℕ} (p : Nat.Partition n)
    (S : {S : Finset ℕ // IsBlockSeparatedOverpartition p S}) (i : Fin p.parts.toFinset.card) :
    (blockSeparatedForPartitionEquivWords p S).1 i = 1 ↔
      (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.2) ∈ S.1 := by
  unfold blockSeparatedForPartitionEquivWords
  simp only [Equiv.coe_fn_mk]
  split_ifs with h <;> simp [h]

/-- The number of overlined blocks `S.card` equals the number of `1`s in the corresponding binary
word under `blockSeparatedForPartitionEquivWords`. -/
theorem card_eq_filter_eq_one_blockSeparatedForPartitionEquivWords {n : ℕ} (p : Nat.Partition n)
    (S : {S : Finset ℕ // IsBlockSeparatedOverpartition p S}) :
    S.1.card =
      (Finset.univ.filter fun i : Fin p.parts.toFinset.card ↦
        (blockSeparatedForPartitionEquivWords p S).1 i = 1).card := by
  symm
  refine Finset.card_bij
    (fun i _ ↦ (distinctPartsList p)[i.1]'(by rw [length_distinctPartsList]; exact i.2))
    (fun i hi ↦ (blockSeparatedForPartitionEquivWords_apply_eq_one_iff p S i).mp
      (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ distinctPartsList_getElem_inj p h) (fun d hd ↦ ?_)
  obtain ⟨i, hi, hid⟩ := List.getElem_of_mem
    (mem_distinctPartsList.mpr (Multiset.mem_toFinset.mp (S.2.isOverpartition hd)))
  exact ⟨⟨i, by rwa [length_distinctPartsList] at hi⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (blockSeparatedForPartitionEquivWords_apply_eq_one_iff p S _).mpr
      (hid ▸ hd)⟩, hid⟩

private theorem mem_avoids11Words_cons {r : ℕ} {a : Fin 2} {w : Fin r → Fin 2} :
    Fin.cons a w ∈ avoids11Words (r + 1) ↔
      w ∈ avoids11Words r ∧ (a = 1 → ∀ hr : 0 < r, w ⟨0, hr⟩ = 0) := by
  rw [mem_avoids11Words_iff, mem_avoids11Words_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun ha hr ↦ ?_⟩, fun ⟨hw, ha⟩ i hi ↦ ?_⟩
  · exact h i.succ (by simpa using hi)
  · have h0 := h 0 (Nat.succ_lt_succ hr)
    rcases fin2_eq_zero_or_one (w ⟨0, hr⟩) with hzero | hone
    · exact hzero
    · exact (h0 ⟨ha, hone⟩).elim
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · intro ⟨ha1, hw1⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp at hi
      · have h1 : w ⟨0, hr⟩ = 0 := ha ha1 hr
        have hw1' : w ⟨0, hr⟩ = 1 := hw1
        rw [h1] at hw1'; exact absurd hw1' (by decide)
    · exact hw j (by simpa using hi)

private theorem card_avoids11Words_add_two (r : ℕ) :
    (avoids11Words (r + 2)).card = (avoids11Words (r + 1)).card + (avoids11Words r).card := by
  have hdisj : Disjoint ((avoids11Words (r + 2)).filter fun v ↦ v 0 = 0)
      ((avoids11Words (r + 2)).filter fun v ↦ v 0 = 1) := by
    rw [Finset.disjoint_left]; intro v hv0 hv1
    have h0 := (Finset.mem_filter.mp hv0).2; rw [(Finset.mem_filter.mp hv1).2] at h0
    exact absurd h0 (by decide)
  have hunion :
      (avoids11Words (r + 2)).filter (fun v ↦ v 0 = 0) ∪
        (avoids11Words (r + 2)).filter (fun v ↦ v 0 = 1) = avoids11Words (r + 2) := by
    ext v; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    rcases fin2_eq_zero_or_one (v 0) with h0 | h1
    · exact Or.inl ⟨hv, h0⟩
    · exact Or.inr ⟨hv, h1⟩
  have hcard0 : ((avoids11Words (r + 2)).filter fun v ↦ v 0 = 0).card =
      (avoids11Words (r + 1)).card := by
    refine Finset.card_bij (fun v _ ↦ Fin.tail v) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
      (fun w hw ↦ ⟨Fin.cons 0 w, Finset.mem_filter.mpr
        ⟨mem_avoids11Words_cons.mpr ⟨hw, fun h ↦ absurd h (by decide)⟩, by simp⟩,
        Fin.tail_cons _ _⟩)
    · have hav := (Finset.mem_filter.mp hv).1
      rw [← Fin.cons_self_tail v] at hav; exact (mem_avoids11Words_cons.mp hav).1
    · rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, (Finset.mem_filter.mp hv₁).2,
        (Finset.mem_filter.mp hv₂).2, h]
  have hcard1 : ((avoids11Words (r + 2)).filter fun v ↦ v 0 = 1).card =
      (avoids11Words r).card := by
    refine Finset.card_bij (fun v _ ↦ Fin.tail (Fin.tail v))
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
      (fun w hw ↦ ⟨Fin.cons 1 (Fin.cons 0 w), Finset.mem_filter.mpr
        ⟨mem_avoids11Words_cons.mpr
          ⟨mem_avoids11Words_cons.mpr ⟨hw, fun h ↦ absurd h (by decide)⟩, fun _ _ ↦ by simp⟩,
          by simp⟩, by simp [Fin.tail_cons]⟩)
    · have hav := (Finset.mem_filter.mp hv).1; rw [← Fin.cons_self_tail v] at hav
      have htail := (mem_avoids11Words_cons.mp hav).1
      rw [← Fin.cons_self_tail (Fin.tail v)] at htail
      exact (mem_avoids11Words_cons.mp htail).1
    · obtain ⟨hav₁, hv1_0⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hav₂, hv2_0⟩ := Finset.mem_filter.mp hv₂
      rw [← Fin.cons_self_tail v₁] at hav₁; rw [← Fin.cons_self_tail v₂] at hav₂
      have hv1_1 : Fin.tail v₁ 0 = 0 := (mem_avoids11Words_cons.mp hav₁).2 hv1_0 (Nat.succ_pos r)
      have hv2_1 : Fin.tail v₂ 0 = 0 := (mem_avoids11Words_cons.mp hav₂).2 hv2_0 (Nat.succ_pos r)
      rw [← Fin.cons_self_tail v₁, ← Fin.cons_self_tail v₂, hv1_0, hv2_0,
        ← Fin.cons_self_tail (Fin.tail v₁), ← Fin.cons_self_tail (Fin.tail v₂), hv1_1, hv2_1, h]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]

/-- The number of length-`r` binary words avoiding `11` is `Nat.fib (r + 2)`. -/
theorem card_avoids11Words (r : ℕ) : (avoids11Words r).card = Nat.fib (r + 2) := by
  induction r using Nat.twoStepInduction with
  | zero =>
    rw [Finset.eq_univ_iff_forall.mpr fun v ↦ mem_avoids11Words_iff.mpr fun i hi ↦ absurd hi
      (by omega), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; decide
  | one =>
    rw [Finset.eq_univ_iff_forall.mpr fun v ↦ mem_avoids11Words_iff.mpr fun i hi ↦ absurd hi
      (by omega), Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; decide
  | more r ih0 ih1 => rw [card_avoids11Words_add_two, ih0, ih1, add_comm, ← Nat.fib_add_two]

/-- Computable `Fintype` instance on `{S : Finset ℕ // IsBlockSeparatedOverpartition p S}`. -/
scoped instance instFintypeSubtypeIsBlockSeparatedOverpartition {n : ℕ} (p : Nat.Partition n) :
    Fintype {S : Finset ℕ // IsBlockSeparatedOverpartition p S} :=
  Fintype.subtype (p.parts.toFinset.powerset.filter (IsBlockSeparatedOverpartition p)) fun S ↦ by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨Nat.Partition.isOverpartition_iff.mp h.isOverpartition, h⟩⟩

/-- For every partition `p`, the number of block-separated overlining patterns `S` on `p` equals
`Nat.fib (p.parts.toFinset.card + 2)`. -/
theorem card_blockSeparated_for_partition {n : ℕ} (p : Nat.Partition n) :
    Fintype.card {S : Finset ℕ // IsBlockSeparatedOverpartition p S} =
      Nat.fib (p.parts.toFinset.card + 2) := by
  rw [Fintype.card_congr (blockSeparatedForPartitionEquivWords p), Fintype.card_coe,
    card_avoids11Words]

/-! ### 2. `{[0], [1, 0]}`-Tilings: Board-Length Disproof and Sharp Repair -/

/-- A list of tiles over `Fin 2` is a `{[0], [1, 0]}`-tiling if every tile equals `[0]` or
`[1, 0]`. -/
def IsZeroOneZeroTiling (tiles : List (List (Fin 2))) : Prop :=
  ∀ t ∈ tiles, t = [0] ∨ t = [1, 0]

theorem isZeroOneZeroTiling_def (tiles : List (List (Fin 2))) :
    IsZeroOneZeroTiling tiles ↔ ∀ t ∈ tiles, t = [0] ∨ t = [1, 0] := Iff.rfl

@[simp, grind =]
theorem isZeroOneZeroTiling_iff {tiles : List (List (Fin 2))} :
    IsZeroOneZeroTiling tiles ↔ ∀ t ∈ tiles, t = [0] ∨ t = [1, 0] := Iff.rfl

/-- Decidability of `IsZeroOneZeroTiling`. -/
scoped instance instDecidableIsZeroOneZeroTiling (tiles : List (List (Fin 2))) :
    Decidable (IsZeroOneZeroTiling tiles) :=
  decidable_of_iff (∀ t ∈ tiles, t = [0] ∨ t = [1, 0]) isZeroOneZeroTiling_iff.symm

private def consZeroTile : List (List (Fin 2)) ↪ List (List (Fin 2)) :=
  ⟨([0] :: ·), fun _ _ h ↦ (List.cons.inj h).2⟩

private def consOneZeroTile : List (List (Fin 2)) ↪ List (List (Fin 2)) :=
  ⟨([1, 0] :: ·), fun _ _ h ↦ (List.cons.inj h).2⟩

private theorem consZeroTile_apply (ts : List (List (Fin 2))) : consZeroTile ts = [0] :: ts := rfl
private theorem consOneZeroTile_apply (ts : List (List (Fin 2))) :
    consOneZeroTile ts = [1, 0] :: ts := rfl

/-- Computable finite set of all `{[0], [1, 0]}`-tilings of total flattened length `r`. -/
def tilingsOfLength : ℕ → Finset (List (List (Fin 2)))
  | 0 => {[]}
  | 1 => {[[0]]}
  | r + 2 =>
    (tilingsOfLength (r + 1)).map consZeroTile ∪ (tilingsOfLength r).map consOneZeroTile

@[simp, grind =]
theorem mem_tilingsOfLength {r : ℕ} {tiles : List (List (Fin 2))} :
    tiles ∈ tilingsOfLength r ↔ IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r := by
  induction r using Nat.strong_induction_on generalizing tiles with
  | ind r ih =>
    rcases r with _ | _ | r
    · simp only [tilingsOfLength, Finset.mem_singleton, isZeroOneZeroTiling_iff]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨ht, hlen⟩ ↦ ?_⟩
      cases tiles with
      | nil => rfl
      | cons t rest => rcases ht t List.mem_cons_self with rfl | rfl <;> simp at hlen
    · simp only [tilingsOfLength, Finset.mem_singleton, isZeroOneZeroTiling_iff]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨ht, hlen⟩ ↦ ?_⟩
      rcases tiles with _ | ⟨t, rest⟩
      · simp at hlen
      · rcases ht t List.mem_cons_self with rfl | rfl
        · have hrest_len : rest.flatten.length = 0 := by simpa using hlen
          cases rest with
          | nil => rfl
          | cons u _ =>
            rcases ht u (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;>
              simp at hrest_len
        · simp at hlen
    · rw [tilingsOfLength, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      refine ⟨?_, fun ⟨ht, hlen⟩ ↦ ?_⟩
      · rintro (⟨ts, hts, rfl⟩ | ⟨ts, hts, rfl⟩)
        · obtain ⟨hts_t, hts_l⟩ := (ih (r + 1) (by omega)).mp hts
          refine ⟨isZeroOneZeroTiling_iff.mpr fun t ht ↦ ?_, by simp [consZeroTile_apply, hts_l]⟩
          rcases List.mem_cons.mp ht with rfl | ht' <;> [exact Or.inl rfl; exact hts_t t ht']
        · obtain ⟨hts_t, hts_l⟩ := (ih r (by omega)).mp hts
          refine ⟨isZeroOneZeroTiling_iff.mpr fun t ht ↦ ?_,
            by simp [consOneZeroTile_apply, hts_l]⟩
          rcases List.mem_cons.mp ht with rfl | ht' <;> [exact Or.inr rfl; exact hts_t t ht']
      · rcases tiles with _ | ⟨t, rest⟩
        · simp at hlen
        · have hrest : IsZeroOneZeroTiling rest :=
            isZeroOneZeroTiling_iff.mpr fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)
          rcases (isZeroOneZeroTiling_iff.mp ht) t List.mem_cons_self with rfl | rfl
          · exact Or.inl ⟨rest, (ih (r + 1) (by omega)).mpr ⟨hrest, by simpa using hlen⟩, rfl⟩
          · exact Or.inr ⟨rest, (ih r (by omega)).mpr ⟨hrest, by simpa using hlen⟩, rfl⟩

/-- Every non-empty concatenation of `{[0], [1, 0]}` tiles ends in `0`. -/
theorem flatten_getLast_eq_zero_of_isZeroOneZeroTiling {tiles : List (List (Fin 2))}
    (ht : IsZeroOneZeroTiling tiles) (hne : tiles.flatten ≠ []) :
    tiles.flatten.getLast hne = 0 := by
  induction tiles with
  | nil => exact absurd rfl hne
  | cons t rest ih =>
    have ht_head := (isZeroOneZeroTiling_iff.mp ht) t List.mem_cons_self
    have hrest : IsZeroOneZeroTiling rest :=
      isZeroOneZeroTiling_iff.mpr fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    by_cases hne_rest : rest.flatten = []
    · simp only [List.flatten_cons, hne_rest, List.append_nil]
      rcases ht_head with rfl | rfl <;> rfl
    · simp only [List.flatten_cons]; rw [List.getLast_append_of_ne_nil _ hne_rest]
      exact ih hrest hne_rest

/-- Explicit disproof of the length-`r` tiling claim (`main.tex:308-310`): `[1]` has length `1`
and avoids `11`, yet admits no `{[0], [1, 0]}`-tiling. -/
theorem not_tiling_of_singleton_one :
    ([1] : List (Fin 2)).length = 1 ∧
      List.AvoidsFactorSet {([1, 1] : List (Fin 2))} ([1] : List (Fin 2)) ∧
      ¬ ∃ tiles, IsZeroOneZeroTiling tiles ∧ tiles.flatten = [1] := by
  refine ⟨rfl, avoidsFactorSet_11_iff_getElem.mpr fun i hi ↦ by simp at hi, ?_⟩
  rintro ⟨tiles, ht, hflat⟩
  have hne : tiles.flatten ≠ [] := by rw [hflat]; simp
  have hlast := flatten_getLast_eq_zero_of_isZeroOneZeroTiling ht hne
  have h1 : tiles.flatten.getLast hne = 1 := by simp [hflat]
  rw [hlast] at h1; exact absurd h1 (by decide)

/-- The number of `{[0], [1, 0]}`-tilings of total length `r` is `Nat.fib (r + 1)`. -/
theorem card_tilingsOfLength (r : ℕ) : (tilingsOfLength r).card = Nat.fib (r + 1) := by
  induction r using Nat.twoStepInduction with
  | zero => unfold tilingsOfLength; decide
  | one => unfold tilingsOfLength; decide
  | more r ih0 ih1 =>
    conv_lhs => unfold tilingsOfLength
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_map, Finset.card_map, ih0, ih1, add_comm,
        show r + 1 + 1 = r + 2 from rfl, show r + 2 + 1 = (r + 1) + 2 from rfl,
        Nat.fib_add_two (n := r + 1)]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, h1⟩ := Finset.mem_map.mp hx1; obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
      exact absurd (List.cons.inj (h1.trans h2.symm)).1 (by decide)

/-- `Set.ncard` form of `card_tilingsOfLength`. -/
theorem ncard_isZeroOneZeroTiling_length (r : ℕ) :
    {tiles : List (List (Fin 2)) | IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r}.ncard =
      Nat.fib (r + 1) := by
  have hcoe :
      {tiles : List (List (Fin 2)) | IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r} =
        (tilingsOfLength r : Set (List (List (Fin 2)))) := by ext tiles; simp
  rw [hcoe, Set.ncard_coe_finset, card_tilingsOfLength]

/-- Refutation at `r = 1`: length-`1` tilings number `1`, whereas length-`1` `11`-avoiding binary
words number `2`. -/
theorem card_tilingsOfLength_one_ne_avoids11Words_one :
    (tilingsOfLength 1).card = 1 ∧ (avoids11Words 1).card = 2 ∧
      (tilingsOfLength 1).card ≠ (avoids11Words 1).card := by
  have h1 : (tilingsOfLength 1).card = 1 := by rw [card_tilingsOfLength]; decide
  have h2 : (avoids11Words 1).card = 2 := by rw [card_avoids11Words]; decide
  exact ⟨h1, h2, by omega⟩

/-- For every `r ≥ 1`, there are strictly fewer `{[0], [1, 0]}`-tilings of length `r` than
length-`r` binary words avoiding `11`, refuting any length-preserving bijection for `r ≥ 1`. -/
theorem card_tilingsOfLength_lt_card_avoids11Words {r : ℕ} (hr : 1 ≤ r) :
    (tilingsOfLength r).card < (avoids11Words r).card := by
  rw [card_tilingsOfLength, card_avoids11Words]; exact (Nat.fib_lt_fib (by omega)).mpr (by omega)

private def decomposeZeroOneZero : List (Fin 2) → List (List (Fin 2))
  | ⟨0, _⟩ :: rest => [0] :: decomposeZeroOneZero rest
  | ⟨1, _⟩ :: ⟨0, _⟩ :: rest => [1, 0] :: decomposeZeroOneZero rest
  | _ => []

private theorem decomposeZeroOneZero_nil : decomposeZeroOneZero [] = [] := rfl
private theorem decomposeZeroOneZero_zero_cons (rest : List (Fin 2)) :
    decomposeZeroOneZero (0 :: rest) = [0] :: decomposeZeroOneZero rest := rfl
private theorem decomposeZeroOneZero_one_zero_cons (rest : List (Fin 2)) :
    decomposeZeroOneZero (1 :: 0 :: rest) = [1, 0] :: decomposeZeroOneZero rest := rfl

private theorem decomposeZeroOneZero_append_zero_spec :
    ∀ (n : ℕ) (w : List (Fin 2)),
      w.length ≤ n → List.AvoidsFactorSet {([1, 1] : List (Fin 2))} w →
        IsZeroOneZeroTiling (decomposeZeroOneZero (w ++ [0])) ∧
          (decomposeZeroOneZero (w ++ [0])).flatten = w ++ [0] := by
  intro n; induction n with
  | zero =>
    intro w hlen _
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    simp [decomposeZeroOneZero_zero_cons, decomposeZeroOneZero_nil]
  | succ n ih =>
    intro w hlen hw; rcases w with _ | ⟨a, rest⟩
    · simp [decomposeZeroOneZero_zero_cons, decomposeZeroOneZero_nil]
    · have hrest := hw.of_infix (List.suffix_cons a rest).isInfix
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · rw [List.cons_append, decomposeZeroOneZero_zero_cons]
        obtain ⟨ht, hf⟩ := ih rest (by simp at hlen; omega) hrest
        refine ⟨isZeroOneZeroTiling_iff.mpr fun t ht' ↦ ?_, by simp [hf]⟩
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exact Or.inl rfl
        · exact (isZeroOneZeroTiling_iff.mp ht) t ht''
      · rcases rest with _ | ⟨b, rest'⟩
        · simp [decomposeZeroOneZero_one_zero_cons, decomposeZeroOneZero_nil]
        · have hb : b = 0 := by
            rcases fin2_eq_zero_or_one b with rfl | rfl
            · rfl
            · exact absurd ⟨rfl, rfl⟩ ((avoidsFactorSet_11_iff_getElem.mp hw) 0 (by simp))
          subst hb
          have hrest' := hrest.of_infix (List.suffix_cons 0 rest').isInfix
          rw [List.cons_append, List.cons_append, decomposeZeroOneZero_one_zero_cons]
          obtain ⟨ht, hf⟩ := ih rest' (by simp at hlen; omega) hrest'
          refine ⟨isZeroOneZeroTiling_iff.mpr fun t ht' ↦ ?_, by simp [hf]⟩
          rcases List.mem_cons.mp ht' with rfl | ht''
          · exact Or.inr rfl
          · exact (isZeroOneZeroTiling_iff.mp ht) t ht''

private theorem decomposeZeroOneZero_flatten_of_tiling {tiles : List (List (Fin 2))}
    (ht : IsZeroOneZeroTiling tiles) : decomposeZeroOneZero tiles.flatten = tiles := by
  induction tiles with
  | nil => exact decomposeZeroOneZero_nil
  | cons t rest ih =>
    have hrest := ih (isZeroOneZeroTiling_iff.mpr fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))
    rcases (isZeroOneZeroTiling_iff.mp ht) t List.mem_cons_self with rfl | rfl <;>
      simp [decomposeZeroOneZero_zero_cons, decomposeZeroOneZero_one_zero_cons, hrest]

private theorem avoidsFactorSet_11_flatten_of_tiling {tiles : List (List (Fin 2))}
    (ht : IsZeroOneZeroTiling tiles) :
    List.AvoidsFactorSet {([1, 1] : List (Fin 2))} tiles.flatten := by
  induction tiles with
  | nil => simp
  | cons t rest ih =>
    have hrest := ih (isZeroOneZeroTiling_iff.mpr fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))
    rw [avoidsFactorSet_11_iff_getElem] at hrest ⊢; intro i hi
    rcases (isZeroOneZeroTiling_iff.mp ht) t List.mem_cons_self with rfl | rfl
    · rcases i with _ | i
      · intro ⟨h0, _⟩; simp at h0
      · simpa using hrest i (by simpa using hi)
    · rcases i with _ | _ | i
      · intro ⟨_, h0⟩; simp at h0
      · intro ⟨h1, _⟩; simp at h1
      · simpa using hrest i (by simpa using hi)

/-- Sharp repair of the tiling correspondence: appending `0` maps length-`r` binary words avoiding
`11` bijectively onto `{[0], [1, 0]}`-tilings of total length `r + 1`. -/
def avoids11ListEquivTilings (r : ℕ) :
    {w : List (Fin 2) // w.length = r ∧ List.AvoidsFactorSet {([1, 1] : List (Fin 2))} w} ≃
      {tiles : List (List (Fin 2)) // IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r + 1}
    where
  toFun w :=
    let spec := decomposeZeroOneZero_append_zero_spec w.1.length w.1 le_rfl w.2.2
    ⟨decomposeZeroOneZero (w.1 ++ [0]), spec.1, by simp [spec.2, w.2.1]⟩
  invFun tiles :=
    ⟨tiles.1.flatten.dropLast, by simp [List.length_dropLast, tiles.2.2],
      (avoidsFactorSet_11_flatten_of_tiling tiles.2.1).of_infix
        (List.dropLast_prefix _).isInfix⟩
  left_inv w := Subtype.ext <| by
    have hflat := (decomposeZeroOneZero_append_zero_spec w.1.length w.1 le_rfl w.2.2).2
    dsimp only; rw [hflat, List.dropLast_append_of_ne_nil (by simp)]; simp
  right_inv tiles := Subtype.ext <| by
    have hne : tiles.1.flatten ≠ [] := by intro h; have := tiles.2.2; simp [h] at this
    have hdrop : tiles.1.flatten.dropLast ++ [0] = tiles.1.flatten := by
      rw [← flatten_getLast_eq_zero_of_isZeroOneZeroTiling tiles.2.1 hne]
      exact List.dropLast_append_getLast hne
    dsimp only; rw [hdrop]; exact decomposeZeroOneZero_flatten_of_tiling tiles.2.1

@[simp]
theorem flatten_avoids11ListEquivTilings (r : ℕ)
    (w : {w : List (Fin 2) // w.length = r ∧ List.AvoidsFactorSet {([1, 1] : List (Fin 2))} w}) :
    (avoids11ListEquivTilings r w).1.flatten = w.1 ++ [0] :=
  (decomposeZeroOneZero_append_zero_spec w.1.length w.1 le_rfl w.2.2).2

@[simp]
theorem avoids11ListEquivTilings_symm_apply (r : ℕ)
    (tiles : {tiles : List (List (Fin 2)) //
      IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r + 1}) :
    ((avoids11ListEquivTilings r).symm tiles).1 = tiles.1.flatten.dropLast := by
  unfold avoids11ListEquivTilings; rfl

/-- Canonical equivalence between `avoids11Words r` and length-`r` `List (Fin 2)` words avoiding
`[1, 1]`. -/
def avoids11WordsEquivList (r : ℕ) :
    avoids11Words r ≃
      {w : List (Fin 2) // w.length = r ∧ List.AvoidsFactorSet {([1, 1] : List (Fin 2))} w} where
  toFun v := ⟨List.ofFn v.1, List.length_ofFn, mem_avoids11Words.mp v.2⟩
  invFun w := ⟨fun i ↦ w.1[i.1]'(by rw [w.2.1]; exact i.2), by
    rw [mem_avoids11Words]; convert w.2.2 using 1
    exact List.ext_getElem (by simp [w.2.1]) fun i h1 h2 ↦ by simp⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by simp
  right_inv w := Subtype.ext <| List.ext_getElem (by simp [w.2.1]) fun i h1 h2 ↦ by simp

@[simp]
theorem avoids11WordsEquivList_apply (r : ℕ) (v : avoids11Words r) :
    (avoids11WordsEquivList r v).1 = List.ofFn v.1 := by
  unfold avoids11WordsEquivList; rfl

/-- Direct equivalence between `avoids11Words r` and `{[0], [1, 0]}`-tilings of total length
`r + 1`. -/
def avoids11WordsEquivTilings (r : ℕ) :
    avoids11Words r ≃
      {tiles : List (List (Fin 2)) // IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r + 1} :=
  (avoids11WordsEquivList r).trans (avoids11ListEquivTilings r)

/-- Repaired tiling count: `{[0], [1, 0]}`-tilings of length `r + 1` have cardinality
`Nat.fib (r + 2)`. -/
theorem card_tilingsOfLength_succ (r : ℕ) : (tilingsOfLength (r + 1)).card = Nat.fib (r + 2) :=
  card_tilingsOfLength (r + 1)

/-- Repaired `Set.ncard` tiling count: length-`(r + 1)` `{[0], [1, 0]}`-tilings match the
`11`-avoiding word count `Nat.fib (r + 2)`. -/
theorem ncard_isZeroOneZeroTiling_length_succ (r : ℕ) :
    {tiles : List (List (Fin 2)) | IsZeroOneZeroTiling tiles ∧ tiles.flatten.length = r + 1}.ncard
      = Nat.fib (r + 2) :=
  ncard_isZeroOneZeroTiling_length (r + 1)

/-! ### 3. Independent Sets on `SimpleGraph.pathGraph r` -/

/-- Equivalence matching `11`-avoiding binary words of length `r` with independent vertex sets in
`SimpleGraph.pathGraph r` (sending `m`-ones to `m`-element independent sets). -/
def avoids11WordsEquivIndepSet (r : ℕ) :
    avoids11Words r ≃
      {I : Finset (Fin r) // (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))} where
  toFun v :=
    ⟨Finset.univ.filter fun i : Fin r ↦ v.1 i = 1, by
      rw [SimpleGraph.isIndepSet_iff]; intro a ha b hb _ hadj
      have ha1 : v.1 a = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb1 : v.1 b = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      have hv := mem_avoids11Words_iff.mp v.2
      rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
      · have hlt : a.1 + 1 < r := by rw [h]; exact b.2
        exact hv a hlt ⟨ha1, (Fin.ext h : (⟨a.1 + 1, hlt⟩ : Fin r) = b) ▸ hb1⟩
      · have hlt : b.1 + 1 < r := by rw [h]; exact a.2
        exact hv b hlt ⟨hb1, (Fin.ext h : (⟨b.1 + 1, hlt⟩ : Fin r) = a) ▸ ha1⟩⟩
  invFun I :=
    ⟨fun i ↦ if i ∈ I.1 then 1 else 0, by
      rw [mem_avoids11Words_iff]; intro i hi ⟨h0, h1⟩
      have hi_mem : i ∈ I.1 := by by_contra hnot; simp [hnot] at h0
      have hi1_mem : (⟨i.1 + 1, hi⟩ : Fin r) ∈ I.1 := by by_contra hnot; simp [hnot] at h1
      have hne : i ≠ ⟨i.1 + 1, hi⟩ := fun heq ↦ by
        have hval := congrArg Fin.val heq; dsimp at hval; omega
      exact I.2 (Finset.mem_coe.mpr hi_mem) (Finset.mem_coe.mpr hi1_mem) hne
        (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))⟩
  left_inv v := Subtype.ext <| funext fun i ↦ by
    simpa using (by decide : ∀ b : Fin 2, (if b = 1 then (1 : Fin 2) else 0) = b) (v.1 i)
  right_inv I := Subtype.ext <| by ext i; simp

@[simp]
theorem mem_avoids11WordsEquivIndepSet {r : ℕ} (v : avoids11Words r) (i : Fin r) :
    i ∈ (avoids11WordsEquivIndepSet r v).1 ↔ v.1 i = 1 := by
  unfold avoids11WordsEquivIndepSet; simp

@[simp]
theorem avoids11WordsEquivIndepSet_symm_apply {r : ℕ}
    (I : {I : Finset (Fin r) // (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))})
    (i : Fin r) :
    ((avoids11WordsEquivIndepSet r).symm I).1 i = if i ∈ I.1 then 1 else 0 := by
  unfold avoids11WordsEquivIndepSet; rfl

/-- The cardinality of the independent set corresponding to `v` equals the count of `1`s in `v`.
-/
theorem card_avoids11WordsEquivIndepSet {r : ℕ} (v : avoids11Words r) :
    (avoids11WordsEquivIndepSet r v).1.card =
      (Finset.univ.filter fun i : Fin r ↦ v.1 i = 1).card := by
  unfold avoids11WordsEquivIndepSet; rfl

/-- Direct equivalence between block-separated overlining patterns on `p` and independent vertex
sets in `SimpleGraph.pathGraph p.parts.toFinset.card`. -/
def blockSeparatedForPartitionEquivIndepSet {n : ℕ} (p : Nat.Partition n) :
    {S : Finset ℕ // IsBlockSeparatedOverpartition p S} ≃
      {I : Finset (Fin p.parts.toFinset.card) //
        (SimpleGraph.pathGraph p.parts.toFinset.card).IsIndepSet
          (I : Set (Fin p.parts.toFinset.card))} :=
  (blockSeparatedForPartitionEquivWords p).trans
    (avoids11WordsEquivIndepSet p.parts.toFinset.card)

/-- Size-preserving restriction of `avoids11WordsEquivIndepSet`: words with `m` ones correspond
bijectively to `m`-element independent sets of `SimpleGraph.pathGraph r`. -/
def avoids11WordsCardEquivNIndepSet (r m : ℕ) :
    {v : Fin r → Fin 2 // v ∈ avoids11Words r ∧
        (Finset.univ.filter fun i : Fin r ↦ v i = 1).card = m} ≃
      {I : Finset (Fin r) // (SimpleGraph.pathGraph r).IsNIndepSet m I} where
  toFun v :=
    ⟨(avoids11WordsEquivIndepSet r ⟨v.1, v.2.1⟩).1,
      (SimpleGraph.isNIndepSet_iff _ _ _).mpr
        ⟨(avoids11WordsEquivIndepSet r ⟨v.1, v.2.1⟩).2,
          (card_avoids11WordsEquivIndepSet ⟨v.1, v.2.1⟩).trans v.2.2⟩⟩
  invFun I :=
    let v := (avoids11WordsEquivIndepSet r).symm ⟨I.1, I.2.isIndepSet⟩
    ⟨v.1, v.2, by
      have hback : (avoids11WordsEquivIndepSet r v).1 = I.1 :=
        congrArg Subtype.val
          ((avoids11WordsEquivIndepSet r).apply_symm_apply ⟨I.1, I.2.isIndepSet⟩)
      rw [← card_avoids11WordsEquivIndepSet v, hback, I.2.card_eq]⟩
  left_inv v := Subtype.ext <|
    congrArg (fun x : avoids11Words r ↦ x.1)
      ((avoids11WordsEquivIndepSet r).symm_apply_apply ⟨v.1, v.2.1⟩)
  right_inv I := Subtype.ext <|
    congrArg (fun x : {J : Finset (Fin r) // (SimpleGraph.pathGraph r).IsIndepSet (J : Set _)} ↦
      x.1) ((avoids11WordsEquivIndepSet r).apply_symm_apply ⟨I.1, I.2.isIndepSet⟩)

/-- The number of `m`-element independent sets in `SimpleGraph.pathGraph r` equals
`(r + 1 - m).choose m`, derived via `SimpleGraph.ncard_isNDistIndepSet_pathGraph` (note
`(r + 1 - m).choose m` guards truncated natural subtraction when `r < m`). -/
theorem ncard_isNIndepSet_pathGraph (r m : ℕ) :
    {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsNIndepSet m I}.ncard =
      (r + 1 - m).choose m := by
  have hkap := SimpleGraph.ncard_isNDistIndepSet_pathGraph r m 2 (by norm_num)
  have hset :
      {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsNIndepSet m I} =
        {S : Finset (Fin r) | (SimpleGraph.pathGraph r).IsNDistIndepSet (2 - 1) m S} := by
    ext I; simp [SimpleGraph.isNDistIndepSet_one_iff]
  rw [hset, hkap]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hmr : m ≤ r + 1
    · rw [show r - (m - 1) * (2 - 1) = r + 1 - m by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : r - (m - 1) * (2 - 1) < m),
        Nat.choose_eq_zero_of_lt (by omega : r + 1 - m < m)]

/-- The total number of independent sets in `SimpleGraph.pathGraph r` equals `Nat.fib (r + 2)`. -/
theorem ncard_isIndepSet_pathGraph (r : ℕ) :
    {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))}.ncard =
      Nat.fib (r + 2) := by
  classical
  let s : Finset (Finset (Fin r)) :=
    Finset.univ.filter fun I : Finset (Fin r) ↦
      (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))
  have hcoe : {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))} =
      (s : Set _) := by ext I; simp [s]
  rw [hcoe, Set.ncard_coe_finset, ← card_avoids11Words r]
  refine Finset.card_bij
    (fun I hI ↦ ((avoids11WordsEquivIndepSet r).symm ⟨I, (Finset.mem_filter.mp hI).2⟩).1)
    (fun I hI ↦ ((avoids11WordsEquivIndepSet r).symm ⟨I, (Finset.mem_filter.mp hI).2⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val ((avoids11WordsEquivIndepSet r).symm.injective
      (Subtype.ext h)))
    (fun v hv ↦ ⟨(avoids11WordsEquivIndepSet r ⟨v, hv⟩).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (avoids11WordsEquivIndepSet r ⟨v, hv⟩).2⟩,
      congrArg Subtype.val ((avoids11WordsEquivIndepSet r).left_inv ⟨v, hv⟩)⟩)

/-- Binomial identity `∑ m ∈ Finset.range (r + 2), (r + 1 - m).choose m = Nat.fib (r + 2)` via
independent sets on `SimpleGraph.pathGraph r`. -/
theorem sum_choose_eq_fib_add_two (r : ℕ) :
    ∑ m ∈ Finset.range (r + 2), (r + 1 - m).choose m = Nat.fib (r + 2) := by
  classical
  let s : Finset (Finset (Fin r)) :=
    Finset.univ.filter fun I : Finset (Fin r) ↦
      (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))
  have hmaps : ∀ I ∈ s, I.card ∈ Finset.range (r + 2) := fun I _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le
      (by simpa using Finset.card_le_univ I)))
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hs_card : s.card = Nat.fib (r + 2) := by
    have hnc := ncard_isIndepSet_pathGraph r
    have hcoe : {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsIndepSet (I : Set (Fin r))} =
        (s : Set _) := by ext I; simp [s]
    rwa [hcoe, Set.ncard_coe_finset] at hnc
  rw [hs_card] at hfib; rw [hfib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hnc := ncard_isNIndepSet_pathGraph r m
  have hcoe : {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsNIndepSet m I} =
      ((s.filter fun I ↦ I.card = m) : Set _) := by
    ext I; simp only [Set.mem_ofPred_eq, SimpleGraph.isNIndepSet_iff, Finset.coe_filter,
      Finset.mem_filter, Finset.mem_univ, true_and, s]
  rw [hcoe, Set.ncard_coe_finset] at hnc; exact hnc.symm

/-! ### 4. Automaton Matrices and Fibonacci Rook Polynomials `F_{r+2}(y)` -/

/-- Two-state Fibonacci automaton transition matrix `[[1, 1], [1, 0]]` obtained by forgetting the
`q`-weights and `absent` transitions of `transitionState`. -/
def fibAutomatonMatrix (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 1], ![1, 0]]

theorem fibAutomatonMatrix_def (R : Type*) [Semiring R] :
    fibAutomatonMatrix R = Matrix.of ![![1, 1], ![1, 0]] := by
  unfold fibAutomatonMatrix; rfl

@[simp]
theorem fibAutomatonMatrix_zero_zero (R : Type*) [Semiring R] :
    fibAutomatonMatrix R 0 0 = 1 := by rw [fibAutomatonMatrix_def]; rfl
@[simp]
theorem fibAutomatonMatrix_zero_one (R : Type*) [Semiring R] :
    fibAutomatonMatrix R 0 1 = 1 := by rw [fibAutomatonMatrix_def]; rfl
@[simp]
theorem fibAutomatonMatrix_one_zero (R : Type*) [Semiring R] :
    fibAutomatonMatrix R 1 0 = 1 := by rw [fibAutomatonMatrix_def]; rfl
@[simp]
theorem fibAutomatonMatrix_one_one (R : Type*) [Semiring R] :
    fibAutomatonMatrix R 1 1 = 0 := by rw [fibAutomatonMatrix_def]; rfl

/-- `fibAutomatonMatrix` agrees entrywise with summing plain/overlined transitions in
`transitionState`. -/
theorem fibAutomatonMatrix_eq_transitionState_sum (R : Type*) [Semiring R] (a b : Fin 2) :
    fibAutomatonMatrix R a b =
      (if transitionState a .plain = some b then 1 else 0) +
        (if transitionState a .overlined = some b then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> simp

/-- `y`-weighted Fibonacci automaton transition matrix `[[1, X], [1, 0]]` over `R[X]`, where `X`
marks each `overlined` transition. -/
noncomputable def weightedFibAutomatonMatrix (R : Type*) [CommSemiring R] :
    Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of ![![1, Polynomial.X], ![1, 0]]

theorem weightedFibAutomatonMatrix_def (R : Type*) [CommSemiring R] :
    weightedFibAutomatonMatrix R = Matrix.of ![![1, Polynomial.X], ![1, 0]] := by
  unfold weightedFibAutomatonMatrix; rfl

@[simp]
theorem weightedFibAutomatonMatrix_zero_zero (R : Type*) [CommSemiring R] :
    weightedFibAutomatonMatrix R 0 0 = 1 := by rw [weightedFibAutomatonMatrix_def]; rfl
@[simp]
theorem weightedFibAutomatonMatrix_zero_one (R : Type*) [CommSemiring R] :
    weightedFibAutomatonMatrix R 0 1 = Polynomial.X := by rw [weightedFibAutomatonMatrix_def]; rfl
@[simp]
theorem weightedFibAutomatonMatrix_one_zero (R : Type*) [CommSemiring R] :
    weightedFibAutomatonMatrix R 1 0 = 1 := by rw [weightedFibAutomatonMatrix_def]; rfl
@[simp]
theorem weightedFibAutomatonMatrix_one_one (R : Type*) [CommSemiring R] :
    weightedFibAutomatonMatrix R 1 1 = 0 := by rw [weightedFibAutomatonMatrix_def]; rfl

/-- `weightedFibAutomatonMatrix` agrees entrywise with summing plain (`1`) and overlined (`X`)
transitions of `transitionState`. -/
theorem weightedFibAutomatonMatrix_eq_transitionState_sum (R : Type*) [CommSemiring R]
    (a b : Fin 2) :
    weightedFibAutomatonMatrix R a b =
      (if transitionState a .plain = some b then 1 else 0) +
        (if transitionState a .overlined = some b then Polynomial.X else 0) := by
  fin_cases a <;> fin_cases b <;> simp

private theorem vecMul_weighted_zero {R : Type*} [CommSemiring R] (u : Fin 2 → R[X]) :
    (u ᵥ* weightedFibAutomatonMatrix R) 0 = u ⬝ᵥ ![1, 1] := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem vecMul_weighted_one {R : Type*} [CommSemiring R] (u : Fin 2 → R[X]) :
    (u ᵥ* weightedFibAutomatonMatrix R) 1 = u 0 * Polynomial.X := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem vecMul_weighted_dotProduct {R : Type*} [CommSemiring R] (u : Fin 2 → R[X]) :
    (u ᵥ* weightedFibAutomatonMatrix R) ⬝ᵥ ![1, 1] = u ⬝ᵥ ![1, 1] + u 0 * Polynomial.X := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    vecMul_weighted_zero, vecMul_weighted_one]

/-- Automaton matrix formula for the Fibonacci rook polynomial `F_{r+2}(y)`:
`(![1, 0] ᵥ* weightedFibAutomatonMatrix R ^ r) ⬝ᵥ ![1, 1] = Polynomial.fibonacciRookPoly R r`. -/
theorem vecMul_weightedFibAutomatonMatrix_pow_dotProduct (R : Type*) [CommSemiring R] (r : ℕ) :
    (![1, 0] ᵥ* (weightedFibAutomatonMatrix R ^ r)) ⬝ᵥ ![1, 1] =
      Polynomial.fibonacciRookPoly R r := by
  induction r using Nat.twoStepInduction with
  | zero => simp [dotProduct, Fin.sum_univ_two]
  | one => rw [pow_one, vecMul_weighted_dotProduct]; simp [dotProduct, Fin.sum_univ_two]
  | more r ih0 ih1 =>
    rw [pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    set u := ![1, 0] ᵥ* (weightedFibAutomatonMatrix R ^ r)
    have ih1' : (u ᵥ* weightedFibAutomatonMatrix R) ⬝ᵥ ![1, 1] =
        Polynomial.fibonacciRookPoly R (r + 1) := by
      simpa [u, pow_succ, ← Matrix.vecMul_vecMul] using ih1
    rw [vecMul_weighted_dotProduct, vecMul_weighted_zero, ih1', ih0,
      Polynomial.fibonacciRookPoly_add_two]
    ring

private theorem vecMul_fib_zero {R : Type*} [Semiring R] (u : Fin 2 → R) :
    (u ᵥ* fibAutomatonMatrix R) 0 = u ⬝ᵥ ![1, 1] := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem vecMul_fib_one {R : Type*} [Semiring R] (u : Fin 2 → R) :
    (u ᵥ* fibAutomatonMatrix R) 1 = u 0 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem vecMul_fib_dotProduct {R : Type*} [Semiring R] (u : Fin 2 → R) :
    (u ᵥ* fibAutomatonMatrix R) ⬝ᵥ ![1, 1] = u ⬝ᵥ ![1, 1] + u 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    vecMul_fib_zero, vecMul_fib_one]

/-- Unweighted automaton matrix identity:
`(![1, 0] ᵥ* fibAutomatonMatrix R ^ r) ⬝ᵥ ![1, 1] = Nat.fib (r + 2)`. -/
theorem vecMul_fibAutomatonMatrix_pow_dotProduct (R : Type*) [Semiring R] (r : ℕ) :
    (![1, 0] ᵥ* (fibAutomatonMatrix R ^ r)) ⬝ᵥ ![1, 1] = (Nat.fib (r + 2) : R) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [dotProduct, Fin.sum_univ_two]
  | one =>
    rw [pow_one, vecMul_fib_dotProduct]
    have h3 : (Nat.fib 3 : R) = 1 + 1 := by
      have : Nat.fib 3 = 1 + 1 := by decide
      rw [this, Nat.cast_add, Nat.cast_one]
    simp [dotProduct, Fin.sum_univ_two, h3]
  | more r ih0 ih1 =>
    rw [pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    set u := ![1, 0] ᵥ* (fibAutomatonMatrix R ^ r)
    have ih1' : (u ᵥ* fibAutomatonMatrix R) ⬝ᵥ ![1, 1] = (Nat.fib (r + 1 + 2) : R) := by
      simpa [u, pow_succ, ← Matrix.vecMul_vecMul] using ih1
    rw [vecMul_fib_dotProduct, vecMul_fib_zero, ih1', ih0,
      show r + 2 + 2 = (r + 2) + 2 from rfl, Nat.fib_add_two (n := r + 2), Nat.cast_add, add_comm]

private theorem natDegree_fibonacciRookPoly_le (R : Type*) [Semiring R] (r : ℕ) :
    (Polynomial.fibonacciRookPoly R r).natDegree ≤ r + 1 := by
  induction r using Nat.twoStepInduction with
  | zero => rw [Polynomial.fibonacciRookPoly_zero, Polynomial.natDegree_one]; omega
  | one =>
    rw [Polynomial.fibonacciRookPoly_one]
    exact (Polynomial.natDegree_add_le 1 Polynomial.X).trans (max_le
      (Polynomial.natDegree_one.le.trans (by omega)) (Polynomial.natDegree_X_le.trans (by omega)))
  | more r ih0 ih1 =>
    rw [Polynomial.fibonacciRookPoly_add_two]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans ((add_le_add Polynomial.natDegree_X_le ih0).trans
        (by omega)))
      (ih1.trans (by omega)))

/-- Explicit binomial expansion of `Polynomial.fibonacciRookPoly R r` over any semiring `R`. -/
theorem fibonacciRookPoly_eq_sum_choose (R : Type*) [Semiring R] (r : ℕ) :
    Polynomial.fibonacciRookPoly R r =
      ∑ m ∈ Finset.range (r + 2), ((r + 1 - m).choose m : R[X]) * Polynomial.X ^ m := by
  ext k; rw [Polynomial.coeff_fibonacciRookPoly, ← Polynomial.lcoeff_apply, map_sum]
  have hsum :
      ∑ m ∈ Finset.range (r + 2),
          (Polynomial.lcoeff R k) (((r + 1 - m).choose m : R[X]) * Polynomial.X ^ m) =
        ∑ m ∈ Finset.range (r + 2), if k = m then ((r + 1 - m).choose m : R) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq]; split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_fibonacciRookPoly_le R r).trans_lt hk)
    rwa [Polynomial.coeff_fibonacciRookPoly] at hzero

/-- Evaluated binomial expansion of `(Polynomial.fibonacciRookPoly R r).eval y` over any
semiring `R`. -/
theorem eval_fibonacciRookPoly_eq_sum_choose (R : Type*) [Semiring R] (r : ℕ) (y : R) :
    (Polynomial.fibonacciRookPoly R r).eval y =
      ∑ m ∈ Finset.range (r + 2), ((r + 1 - m).choose m : R) * y ^ m := by
  rw [congrArg (Polynomial.eval y) (fibonacciRookPoly_eq_sum_choose R r),
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.eval_natCast_mul, Polynomial.eval_X_pow]

private theorem sum_X_pow_avoids11Words (R : Type*) [CommSemiring R] (r : ℕ) :
    ∑ v ∈ avoids11Words r,
        (Polynomial.X : R[X]) ^ (Finset.univ.filter fun i : Fin r ↦ v i = 1).card =
      Polynomial.fibonacciRookPoly R r := by
  classical
  ext m; rw [Polynomial.coeff_fibonacciRookPoly]
  change (Polynomial.lcoeff R m
    (∑ v ∈ avoids11Words r,
      (Polynomial.X : R[X]) ^ (Finset.univ.filter fun i : Fin r ↦ v i = 1).card)) = _
  rw [map_sum]
  have hsum :
      ∑ v ∈ avoids11Words r,
        Polynomial.lcoeff R m
          ((Polynomial.X : R[X]) ^ (Finset.univ.filter fun i : Fin r ↦ v i = 1).card) =
        ∑ v ∈ avoids11Words r,
          if (Finset.univ.filter fun i : Fin r ↦ v i = 1).card = m then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change ((Polynomial.X : R[X]) ^ _).coeff m = _; rw [Polynomial.coeff_X_pow]
    by_cases h : (Finset.univ.filter fun i : Fin r ↦ v i = 1).card = m
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum, Finset.sum_boole]
  have hnc := ncard_isNIndepSet_pathGraph r m
  let ℐ : Finset (Finset (Fin r)) :=
    Finset.univ.filter fun I : Finset (Fin r) ↦ (SimpleGraph.pathGraph r).IsNIndepSet m I
  have hcoe : {I : Finset (Fin r) | (SimpleGraph.pathGraph r).IsNIndepSet m I} = (ℐ : Set _) := by
    ext I; simp [ℐ]
  rw [hcoe, Set.ncard_coe_finset] at hnc; rw [← hnc]; congr 1
  refine Finset.card_bij
    (fun v hv ↦ (avoids11WordsCardEquivNIndepSet r m
      ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩).1)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (avoids11WordsCardEquivNIndepSet r m
        ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩).2⟩)
    (fun v₁ hv₁ v₂ hv₂ h ↦ congrArg Subtype.val
      ((avoids11WordsCardEquivNIndepSet r m).injective (Subtype.ext h)))
    (fun I hI ↦ ?_)
  let v := (avoids11WordsCardEquivNIndepSet r m).symm ⟨I, (Finset.mem_filter.mp hI).2⟩
  exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2.1, v.2.2⟩,
    congrArg Subtype.val ((avoids11WordsCardEquivNIndepSet r m).apply_symm_apply
      ⟨I, (Finset.mem_filter.mp hI).2⟩)⟩

/-- Over any commutative semiring `R`, the generating polynomial tracking the number of overlined
blocks across all block-separated overlining patterns on a partition `p` equals
`Polynomial.fibonacciRookPoly R p.parts.toFinset.card`. -/
theorem sum_X_pow_card_isBlockSeparated_eq_fibonacciRookPoly (R : Type*) [CommSemiring R]
    {n : ℕ} (p : Nat.Partition n) :
    ∑ S ∈ p.parts.toFinset.powerset.filter (IsBlockSeparatedOverpartition p),
        (Polynomial.X : R[X]) ^ S.card =
      Polynomial.fibonacciRookPoly R p.parts.toFinset.card := by
  rw [← sum_X_pow_avoids11Words R p.parts.toFinset.card]
  refine Finset.sum_bij
    (fun S hS ↦ (blockSeparatedForPartitionEquivWords p ⟨S, (Finset.mem_filter.mp hS).2⟩).1)
    (fun S hS ↦ (blockSeparatedForPartitionEquivWords p ⟨S, (Finset.mem_filter.mp hS).2⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val
      ((blockSeparatedForPartitionEquivWords p).injective (Subtype.ext h)))
    (fun v hv ↦ ⟨((blockSeparatedForPartitionEquivWords p).symm ⟨v, hv⟩).1,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (((blockSeparatedForPartitionEquivWords p).symm ⟨v, hv⟩).2.isOverpartition),
        ((blockSeparatedForPartitionEquivWords p).symm ⟨v, hv⟩).2⟩,
      congrArg Subtype.val ((blockSeparatedForPartitionEquivWords p).apply_symm_apply ⟨v, hv⟩)⟩)
    (fun S hS ↦ by
      rw [card_eq_filter_eq_one_blockSeparatedForPartitionEquivWords p
        ⟨S, (Finset.mem_filter.mp hS).2⟩])

/-- Specialization at `y : R`: summing `y ^ S.card` over block-separated overlining patterns `S`
on `p` yields `(Polynomial.fibonacciRookPoly R p.parts.toFinset.card).eval y`. -/
theorem sum_pow_card_isBlockSeparated_eq_eval_fibonacciRookPoly (R : Type*) [CommSemiring R]
    {n : ℕ} (p : Nat.Partition n) (y : R) :
    ∑ S ∈ p.parts.toFinset.powerset.filter (IsBlockSeparatedOverpartition p), y ^ S.card =
      (Polynomial.fibonacciRookPoly R p.parts.toFinset.card).eval y := by
  have hpoly := congrArg (Polynomial.eval y)
    (sum_X_pow_card_isBlockSeparated_eq_fibonacciRookPoly R p)
  simpa [Polynomial.eval_finsetSum] using hpoly

/-! ### 5. Elementary Symmetric Expansion (Theorem 1, `thm:symm-expansion`) and `y`-Refinement -/

/-- The `r`-th elementary symmetric series `e_r(S_1(q), S_2(q), ...)` in `R⟦X⟧`, defined
coefficientwise from the stabilized truncations `(Finset.Icc 1 n).val.map (blockGenSeries R)`. -/
noncomputable def elemSymmBlockSeries (R : Type*) [CommSemiring R] (r : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (((Finset.Icc 1 n).val.map (blockGenSeries R)).esymm r).coeff n

theorem elemSymmBlockSeries_def (R : Type*) [CommSemiring R] (r : ℕ) :
    elemSymmBlockSeries R r =
      PowerSeries.mk fun n ↦ (((Finset.Icc 1 n).val.map (blockGenSeries R)).esymm r).coeff n := by
  unfold elemSymmBlockSeries; rfl

private theorem card_toFinset_le {n : ℕ} (p : Nat.Partition n) : p.parts.toFinset.card ≤ n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun j hj ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hj),
      Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩
  simpa using Finset.card_le_card hsub

private theorem mem_sum_replicate_pos {t : Finset ℕ} (ht : ∀ j ∈ t, 0 < j) (f : ℕ → ℕ) {x : ℕ}
    (hx : x ∈ ∑ j ∈ t, Multiset.replicate (f j) j) : 0 < x := by
  induction t using Finset.induction_on with
  | empty => simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [(Multiset.mem_replicate.mp hx).2]; exact ht a (Finset.mem_insert_self a s)
    · exact ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)) hx

private theorem count_sum_replicate {t : Finset ℕ} (f : ℕ → ℕ) (x : ℕ) :
    (∑ j ∈ t, Multiset.replicate (f j) j).count x = if x ∈ t then f x else 0 := by
  have hmap : (∑ j ∈ t, Multiset.replicate (f j) j).count x =
      ∑ j ∈ t, (Multiset.replicate (f j) j).count x :=
    map_sum (Multiset.countAddMonoidHom x) _ t
  rw [hmap]
  by_cases hx : x ∈ t
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Finset.sum_eq_single x]
    · simp
    · intro j _ hne; rw [Multiset.count_replicate]; split_ifs with h <;> [exact absurd h hne; rfl]
    · intro h; exact absurd hx h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Multiset.count_replicate]; split_ifs with h <;> [exact absurd (h ▸ hj) hx; rfl]

private noncomputable def finsuppAntidiagToPartition {t : Finset ℕ} (ht : ∀ j ∈ t, 0 < j)
    {n : ℕ} (l : ℕ →₀ ℕ) (hl : l ∈ t.finsuppAntidiag n) (hdvd : ∀ j ∈ t, 0 < l j ∧ j ∣ l j) :
    Nat.Partition n where
  parts := ∑ j ∈ t, Multiset.replicate (l j / j) j
  parts_pos hx := mem_sum_replicate_pos ht _ hx
  parts_sum := by
    let sumHom : Multiset ℕ →+ ℕ :=
      { toFun := Multiset.sum, map_zero' := Multiset.sum_zero, map_add' := Multiset.sum_add }
    have hmap : (∑ j ∈ t, Multiset.replicate (l j / j) j).sum =
        ∑ j ∈ t, (Multiset.replicate (l j / j) j).sum := map_sum sumHom _ t
    rw [hmap, ← (Finset.mem_finsuppAntidiag.mp hl).1]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simpa [Multiset.sum_replicate, smul_eq_mul] using Nat.div_mul_cancel (hdvd j hj).2

/-- For any finite set `t` of positive part sizes, the coefficient of `q^n` in
`∏ j ∈ t, blockGenSeries R j` counts the partitions of `n` whose set of distinct part sizes equals
`t`. -/
theorem coeff_prod_blockGenSeries_eq_card_filter {R : Type*} [CommSemiring R]
    (t : Finset ℕ) (ht : ∀ j ∈ t, 0 < j) (n : ℕ) :
    (∏ j ∈ t, blockGenSeries R j).coeff n =
      (((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ p.parts.toFinset = t).card : R) := by
  rw [PowerSeries.coeff_prod]
  have hterm :
      ∑ l ∈ t.finsuppAntidiag n, ∏ j ∈ t, (blockGenSeries R j).coeff (l j) =
        ∑ l ∈ t.finsuppAntidiag n, if ∀ j ∈ t, 0 < l j ∧ j ∣ l j then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : ∀ j ∈ t, 0 < l j ∧ j ∣ l j
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      exact Finset.prod_eq_one fun j hj ↦ by simp [coeff_blockGenSeries, ht j hj, h j hj]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      push Not at h; obtain ⟨j, hj, hnot⟩ := h
      refine Finset.prod_eq_zero hj ?_
      rw [coeff_blockGenSeries, ite_eq_right_iff]
      exact fun ⟨_, h1, h2⟩ ↦ (hnot h1 h2).elim
  rw [hterm, Finset.sum_boole]; congr 1; symm
  refine Finset.card_bij (fun p _ ↦ p.toFinsuppAntidiag)
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Nat.Partition.toFinsuppAntidiag_injective n h)
    (fun l hl ↦ ?_)
  · have hpt : p.parts.toFinset = t := (Finset.mem_filter.mp hp).2
    have hmem :=
      Finset.mem_finsuppAntidiag'.mp (Nat.Partition.toFinsuppAntidiag_mem_finsuppAntidiag p)
    have hsupp : p.toFinsuppAntidiag.support = t := by rw [← hpt]; rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_finsuppAntidiag'.mpr ⟨hmem.1, by rw [hsupp]⟩,
      fun j hj ↦ ?_⟩
    have hcnt := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (hpt ▸ hj))
    exact ⟨Nat.mul_pos hcnt (ht j hj), dvd_mul_left j _⟩
  · obtain ⟨hl_mem, hl_dvd⟩ := Finset.mem_filter.mp hl
    let p := finsuppAntidiagToPartition ht l hl_mem hl_dvd
    have hp_toFinset : p.parts.toFinset = t := by
      ext j; rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      change 0 < (∑ k ∈ t, Multiset.replicate (l k / k) k).count j ↔ j ∈ t
      rw [count_sum_replicate]
      by_cases hj : j ∈ t
      · simp [hj, Nat.div_pos (Nat.le_of_dvd (hl_dvd j hj).1 (hl_dvd j hj).2) (ht j hj)]
      · simp [hj]
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_toFinset⟩, Finsupp.ext fun j ↦ ?_⟩
    change (∑ k ∈ t, Multiset.replicate (l k / k) k).count j * j = l j
    rw [count_sum_replicate]
    by_cases hj : j ∈ t
    · simp only [hj, ↓reduceIte]; exact Nat.div_mul_cancel (hl_dvd j hj).2
    · simp only [hj, ↓reduceIte, zero_mul]; symm; by_contra hl0
      exact hj ((Finset.mem_finsuppAntidiag.mp hl_mem).2 (Finsupp.mem_support_iff.mpr hl0))

/-- Stabilization of the `n`-th coefficient of the finite truncation
`((Finset.Icc 1 N).val.map (blockGenSeries R)).esymm r` for all `N ≥ n`. -/
theorem coeff_esymm_blockGenSeries_of_le (R : Type*) [CommSemiring R] (r : ℕ) {n N : ℕ}
    (hN : n ≤ N) :
    (((Finset.Icc 1 N).val.map (blockGenSeries R)).esymm r).coeff n =
      (((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ p.parts.toFinset.card = r).card : R) := by
  rw [Finset.esymm_map_val]
  change (PowerSeries.coeff (R := R) n)
    (∑ t ∈ (Finset.Icc 1 N).powersetCard r, ∏ j ∈ t, blockGenSeries R j) = _
  rw [map_sum]
  have hterm :
      ∑ t ∈ (Finset.Icc 1 N).powersetCard r, (∏ j ∈ t, blockGenSeries R j).coeff n =
        ∑ t ∈ (Finset.Icc 1 N).powersetCard r,
          (((Finset.univ : Finset (Nat.Partition n)).filter
            fun p ↦ p.parts.toFinset = t).card : R) :=
    Finset.sum_congr rfl fun t ht ↦ coeff_prod_blockGenSeries_eq_card_filter t
      (fun j hj ↦ (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht).1 hj)).1) n
  rw [hterm, ← Nat.cast_sum]; congr 1
  let s : Finset (Nat.Partition n) := Finset.univ.filter fun p ↦ p.parts.toFinset.card = r
  have hmaps : ∀ p ∈ s, p.parts.toFinset ∈ (Finset.Icc 1 N).powersetCard r := fun p hp ↦ by
    rw [Finset.mem_powersetCard]
    refine ⟨fun j hj ↦ Finset.mem_Icc.mpr ?_, (Finset.mem_filter.mp hp).2⟩
    have hj_mem := Multiset.mem_toFinset.mp hj
    exact ⟨p.parts_pos hj_mem, (Nat.Partition.le_of_mem_parts hj_mem).trans hN⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun t ht ↦ ?_; congr 1; ext p
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun heq ↦ ⟨heq ▸ (Finset.mem_powersetCard.mp ht).2, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩

/-- Exact combinatorial formula for the `n`-th coefficient of `elemSymmBlockSeries R r`: the
number of partitions of `n` having exactly `r` distinct part sizes. -/
@[simp, grind =]
theorem coeff_elemSymmBlockSeries (R : Type*) [CommSemiring R] (r n : ℕ) :
    (elemSymmBlockSeries R r).coeff n =
      (((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ p.parts.toFinset.card = r).card : R) := by
  rw [elemSymmBlockSeries_def, PowerSeries.coeff_mk]
  exact coeff_esymm_blockGenSeries_of_le R r le_rfl

/-- All coefficients of `elemSymmBlockSeries R r` in degrees `n < r` vanish. -/
theorem coeff_elemSymmBlockSeries_of_lt (R : Type*) [CommSemiring R] {r n : ℕ} (hr : n < r) :
    (elemSymmBlockSeries R r).coeff n = 0 := by
  rw [coeff_elemSymmBlockSeries]
  have hempty :
      (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ p.parts.toFinset.card = r) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
    have hcard := (Finset.mem_filter.mp hp).2; have hle := card_toFinset_le p; omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]

@[simp]
theorem elemSymmBlockSeries_zero (R : Type*) [CommSemiring R] : elemSymmBlockSeries R 0 = 1 := by
  ext n; rw [coeff_elemSymmBlockSeries, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : (Finset.univ : Finset (Nat.Partition 0)).filter
        (fun p ↦ p.parts.toFinset.card = 0) = {default} := by
      ext p; simp [Subsingleton.elim p default]
    rw [h, Finset.card_singleton, Nat.cast_one]; simp
  · have h : (Finset.univ : Finset (Nat.Partition n)).filter
        (fun p ↦ p.parts.toFinset.card = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hemp := Finset.card_eq_zero.mp (Finset.mem_filter.mp hp).2
      have h0 : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦
        Finset.notMem_empty a (hemp ▸ Multiset.mem_toFinset.mpr ha)
      have hsum := p.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hn.ne'), h, Finset.card_empty, Nat.cast_zero]

@[simp]
theorem map_elemSymmBlockSeries {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : ℕ) :
    PowerSeries.map f (elemSymmBlockSeries R r) = elemSymmBlockSeries S r := by
  ext n; simp

/-- Finite-truncation convergence in `PowerSeries.WithPiTopology`:
`((Finset.Icc 1 N).val.map (blockGenSeries R)).esymm r → elemSymmBlockSeries R r`. -/
theorem tendsto_esymm_blockGenSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] (r : ℕ) :
    Filter.Tendsto (fun N ↦ ((Finset.Icc 1 N).val.map (blockGenSeries R)).esymm r)
      Filter.atTop (nhds (elemSymmBlockSeries R r)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
  refine tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ ?_
  rw [coeff_esymm_blockGenSeries_of_le R r hN, coeff_elemSymmBlockSeries]

/-- Unconditional infinite-sum identity in `PowerSeries.WithPiTopology`:
`elemSymmBlockSeries R r` is the sum of `∏ j ∈ t, blockGenSeries R j` over all `r`-element subsets
`t` of positive integers. -/
theorem hasSum_elemSymmBlockSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] (r : ℕ) :
    HasSum (fun t : {t : Finset ℕ // t.card = r ∧ ∀ j ∈ t, 0 < j} ↦
      ∏ j ∈ t.1, blockGenSeries R j) (elemSymmBlockSeries R r) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  let P : Finset ℕ → Prop := fun t ↦ t.card = r ∧ ∀ j ∈ t, 0 < j
  let S₀ : Finset (Subtype P) :=
    ((Finset.Icc 1 n).powersetCard r).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_powersetCard.mp x.2).2,
        fun j hj ↦ (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp x.2).1 hj)).1⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩
  have hzero : ∀ t ∉ S₀, (∏ j ∈ t.1, blockGenSeries R j).coeff n = 0 := by
    intro t ht_not; rw [coeff_prod_blockGenSeries_eq_card_filter t.1 t.2.2 n]
    have hnot_sub : ¬ t.1 ⊆ Finset.Icc 1 n := fun hsub ↦ ht_not <| Finset.mem_map.mpr
      ⟨⟨t.1, Finset.mem_powersetCard.mpr ⟨hsub, t.2.1⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hempty :
        (Finset.univ : Finset (Nat.Partition n)).filter (fun p ↦ p.parts.toFinset = t.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; apply hnot_sub
      rw [← (Finset.mem_filter.mp hp).2]
      exact fun j hj ↦ Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hj),
        Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hj)⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  have hS₀_sum :
      ∑ t ∈ S₀, (∏ j ∈ t.1, blockGenSeries R j).coeff n = (elemSymmBlockSeries R r).coeff n := by
    rw [elemSymmBlockSeries_def, PowerSeries.coeff_mk, Finset.esymm_map_val]
    change _ = (PowerSeries.coeff (R := R) n)
      (∑ t ∈ (Finset.Icc 1 n).powersetCard r, ∏ j ∈ t, blockGenSeries R j)
    rw [map_sum]
    refine Finset.sum_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun t ht ↦ ⟨⟨t, (Finset.mem_powersetCard.mp ht).2,
        fun j hj ↦ (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp ht).1 hj)).1⟩,
        Finset.mem_map.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩)
      (fun _ _ ↦ rfl)
    simp only [S₀, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨u, hu, rfl⟩ := ht; exact hu
  rw [HasSum]; refine tendsto_atTop_of_eventually_const (i₀ := S₀) fun s hs ↦ ?_
  rw [← hS₀_sum]; exact (Finset.sum_subset hs fun t _ ht_not ↦ hzero t ht_not).symm

/-- `tsum` form of `hasSum_elemSymmBlockSeries` over a Hausdorff coefficient semiring `R`. -/
theorem elemSymmBlockSeries_eq_tsum (R : Type*) [CommSemiring R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) :
    elemSymmBlockSeries R r =
      ∑' t : {t : Finset ℕ // t.card = r ∧ ∀ j ∈ t, 0 < j}, ∏ j ∈ t.1, blockGenSeries R j :=
  (hasSum_elemSymmBlockSeries R r).tsum_eq.symm

private theorem hasSum_mul_elemSymm_of_coeff {S : Type*} [CommSemiring S]
    [TopologicalSpace S] (a : ℕ → S) {F : S⟦X⟧}
    (hF : ∀ n : ℕ,
      F.coeff n = ∑ r ∈ Finset.range (n + 1), a r * (elemSymmBlockSeries S r).coeff n) :
    HasSum (fun r : ℕ ↦ PowerSeries.C (a r) * elemSymmBlockSeries S r) F := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [hF n, HasSum]
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  simp_rw [PowerSeries.coeff_C_mul]
  exact (Finset.sum_subset hs fun r _ hr ↦ by
    have hlt : n < r := by simpa [Finset.mem_range, not_lt] using hr
    rw [coeff_elemSymmBlockSeries_of_lt S hlt, mul_zero]).symm

private theorem sum_fiber_blockSeparatedOverpartitions {R : Type*} [CommSemiring R]
    {n : ℕ} (p : Nat.Partition n) (f : Finset ℕ → R) :
    ∑ x ∈ (blockSeparatedOverpartitions n).filter (fun x ↦ x.1 = p), f x.2 =
      ∑ S ∈ p.parts.toFinset.powerset.filter (IsBlockSeparatedOverpartition p), f S := by
  refine Finset.sum_bij (fun x _ ↦ x.2) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
    (fun S hS ↦ ⟨(p, S), Finset.mem_filter.mpr
      ⟨mem_blockSeparatedOverpartitions.mpr (Finset.mem_filter.mp hS).2, rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)
  · have hx' := Finset.mem_filter.mp hx; have hsep := mem_blockSeparatedOverpartitions.mp hx'.1
    rw [hx'.2] at hsep
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsep.isOverpartition, hsep⟩
  · exact Prod.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) h

private theorem sum_partitions_by_distinct_card {R : Type*} [CommSemiring R]
    (n : ℕ) (g : ℕ → R) :
    ∑ p : Nat.Partition n, g p.parts.toFinset.card =
      ∑ r ∈ Finset.range (n + 1), g r * (elemSymmBlockSeries R r).coeff n := by
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Nat.Partition n)),
      p.parts.toFinset.card ∈ Finset.range (n + 1) := fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (card_toFinset_le p))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hconst :
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p ↦ p.parts.toFinset.card = r),
          g p.parts.toFinset.card =
        ∑ _p ∈ (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p ↦ p.parts.toFinset.card = r), g r :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, coeff_elemSymmBlockSeries]

/-- Coefficientwise form of Theorem 1 (`thm:symm-expansion`): `(blockSeparatedSeries R).coeff n`
equals `∑ r ∈ range (n + 1), F_{r+2} * (elemSymmBlockSeries R r).coeff n`. -/
theorem coeff_blockSeparatedSeries_eq_sum_fib_mul_elemSymm (R : Type*) [CommSemiring R]
    (n : ℕ) :
    (blockSeparatedSeries R).coeff n =
      ∑ r ∈ Finset.range (n + 1), (Nat.fib (r + 2) : R) * (elemSymmBlockSeries R r).coeff n := by
  rw [coeff_blockSeparatedSeries, blockSeparatedCount_def]
  have hmaps_p : ∀ x ∈ blockSeparatedOverpartitions n,
      x.1 ∈ (Finset.univ : Finset (Nat.Partition n)) := fun _ _ ↦ Finset.mem_univ _
  have hcount_part :
      (blockSeparatedOverpartitions n).card =
        ∑ p : Nat.Partition n, Nat.fib (p.parts.toFinset.card + 2) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_p]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum1 := sum_fiber_blockSeparatedOverpartitions p (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    rw [hsum1, ← card_blockSeparated_for_partition p, Fintype.card_of_subtype
      (p.parts.toFinset.powerset.filter (IsBlockSeparatedOverpartition p))
      (fun S ↦ by simp only [Finset.mem_filter, Finset.mem_powerset]; exact
        ⟨And.right, fun h ↦ ⟨Nat.Partition.isOverpartition_iff.mp h.isOverpartition, h⟩⟩)]
  rw [hcount_part, Nat.cast_sum]
  exact sum_partitions_by_distinct_card n (fun r ↦ (Nat.fib (r + 2) : R))

/-- Unconditional `HasSum` expansion of Theorem 1 (`thm:symm-expansion`):
`\mathcal{F}(q) = \sum_{r \ge 0} F_{r+2} e_r(S_1, S_2, ...)` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_blockSeparatedSeries_eq_fib_smul_elemSymm (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasSum (fun r : ℕ ↦ (Nat.fib (r + 2) : R) • elemSymmBlockSeries R r)
      (blockSeparatedSeries R) := by
  have h := hasSum_mul_elemSymm_of_coeff (fun r ↦ (Nat.fib (r + 2) : R))
    (coeff_blockSeparatedSeries_eq_sum_fib_mul_elemSymm R)
  refine h.congr_fun fun r ↦ ?_; ext n; simp [smul_eq_mul]

/-- `tsum` form of Theorem 1 (`thm:symm-expansion`) over a Hausdorff commutative semiring `R`:
`\mathcal{F}(q) = \sum'_{r \ge 0} F_{r+2} e_r(S_1, S_2, ...)`. -/
theorem blockSeparatedSeries_eq_tsum_fib_smul_elemSymm (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    blockSeparatedSeries R =
      ∑' r : ℕ, (Nat.fib (r + 2) : R) • elemSymmBlockSeries R r :=
  (hasSum_blockSeparatedSeries_eq_fib_smul_elemSymm R).tsum_eq.symm

/-- `y`-refined bivariate generating series `\sum_{(p, S) \in \mathcal{B}(n)} y^{|S|} q^n` in
`R[X]⟦X⟧`, where `Polynomial.X` marks the number of overlined blocks `S.card`. -/
noncomputable def blockSeparatedSeriesY (R : Type*) [CommSemiring R] : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ x ∈ blockSeparatedOverpartitions n, (Polynomial.X : R[X]) ^ x.2.card

theorem blockSeparatedSeriesY_def (R : Type*) [CommSemiring R] :
    blockSeparatedSeriesY R =
      PowerSeries.mk fun n ↦
        ∑ x ∈ blockSeparatedOverpartitions n, (Polynomial.X : R[X]) ^ x.2.card := by
  unfold blockSeparatedSeriesY; rfl

@[simp, grind =]
theorem coeff_blockSeparatedSeriesY (R : Type*) [CommSemiring R] (n : ℕ) :
    (blockSeparatedSeriesY R).coeff n =
      ∑ x ∈ blockSeparatedOverpartitions n, (Polynomial.X : R[X]) ^ x.2.card := by
  rw [blockSeparatedSeriesY_def, PowerSeries.coeff_mk]

/-- Coefficient of `y^m q^n` in `blockSeparatedSeriesY R`: the number of block-separated
overpartitions of `n` with exactly `m` overlined blocks. -/
theorem coeff_coeff_blockSeparatedSeriesY (R : Type*) [CommSemiring R] (n m : ℕ) :
    ((blockSeparatedSeriesY R).coeff n).coeff m =
      (((blockSeparatedOverpartitions n).filter fun x ↦ x.2.card = m).card : R) := by
  rw [coeff_blockSeparatedSeriesY]
  change (Polynomial.lcoeff R m
    (∑ x ∈ blockSeparatedOverpartitions n, (Polynomial.X : R[X]) ^ x.2.card)) = _
  rw [map_sum]
  have hsum :
      ∑ x ∈ blockSeparatedOverpartitions n,
        Polynomial.lcoeff R m ((Polynomial.X : R[X]) ^ x.2.card) =
        ∑ x ∈ blockSeparatedOverpartitions n, if x.2.card = m then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change ((Polynomial.X : R[X]) ^ x.2.card).coeff m = _; rw [Polynomial.coeff_X_pow]
    by_cases h : x.2.card = m <;> simp [h, Ne.symm]
  rw [hsum, Finset.sum_boole]

@[simp]
theorem constantCoeff_blockSeparatedSeriesY (R : Type*) [CommSemiring R] :
    (blockSeparatedSeriesY R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_blockSeparatedSeriesY]
  have h0 : blockSeparatedOverpartitions 0 = {(default, ∅)} := by
    ext ⟨p, S⟩; rw [mem_blockSeparatedOverpartitions, Subsingleton.elim p default]
    simp only [isBlockSeparatedOverpartition_iff, Nat.Partition.isOverpartition_iff,
      Nat.Partition.partition_zero_parts, Multiset.toFinset_zero, Finset.subset_empty,
      Finset.mem_singleton, Prod.mk.injEq, eq_self, true_and]
    exact ⟨fun ⟨hS, _⟩ ↦ hS, fun hS ↦ hS ▸ ⟨by simp, by simp [distinctPartsList_def]⟩⟩
  simp [h0]

@[simp]
theorem map_blockSeparatedSeriesY {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) :
    PowerSeries.map (Polynomial.mapRingHom f) (blockSeparatedSeriesY R) =
      blockSeparatedSeriesY S := by
  ext n; simp

/-- Coefficient specialization of `blockSeparatedSeriesY R` at `y = 1` recovers the `n`-th
coefficient of `blockSeparatedSeries R`. -/
theorem eval_one_coeff_blockSeparatedSeriesY (R : Type*) [CommSemiring R] (n : ℕ) :
    ((blockSeparatedSeriesY R).coeff n).eval 1 = (blockSeparatedSeries R).coeff n := by
  rw [coeff_blockSeparatedSeriesY, coeff_blockSeparatedSeries, blockSeparatedCount_def,
    Polynomial.eval_finsetSum]; simp

/-- Coefficient-ring specialization `y ↦ 1` maps `blockSeparatedSeriesY R` to
`blockSeparatedSeries R`. -/
theorem map_evalRingHom_one_blockSeparatedSeriesY (R : Type*) [CommSemiring R] :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (blockSeparatedSeriesY R) =
      blockSeparatedSeries R := by
  ext n; rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom]
  exact eval_one_coeff_blockSeparatedSeriesY R n

/-- Coefficientwise `y`-refined symmetric expansion:
`(blockSeparatedSeriesY R).coeff n =
  ∑ r ∈ range (n + 1), fibonacciRookPoly R r * (elemSymmBlockSeries R[X] r).coeff n`. -/
theorem coeff_blockSeparatedSeriesY_eq_sum_fibonacciRookPoly_mul_elemSymm
    (R : Type*) [CommSemiring R] (n : ℕ) :
    (blockSeparatedSeriesY R).coeff n =
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.fibonacciRookPoly R r * (elemSymmBlockSeries R[X] r).coeff n := by
  rw [coeff_blockSeparatedSeriesY]
  have hmaps_p : ∀ x ∈ blockSeparatedOverpartitions n,
      x.1 ∈ (Finset.univ : Finset (Nat.Partition n)) := fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_p]
  simp_rw [sum_fiber_blockSeparatedOverpartitions _ (fun S ↦ (Polynomial.X : R[X]) ^ S.card),
    sum_X_pow_card_isBlockSeparated_eq_fibonacciRookPoly R]
  exact sum_partitions_by_distinct_card n (Polynomial.fibonacciRookPoly R)

/-- Unconditional `y`-refined symmetric `HasSum` expansion in `R[X]⟦X⟧` over
`PowerSeries.WithPiTopology`. -/
theorem hasSum_blockSeparatedSeriesY_eq_fibonacciRookPoly_mul_elemSymm
    (R : Type*) [CommSemiring R] [TopologicalSpace R[X]] :
    HasSum (fun r : ℕ ↦
      PowerSeries.C (Polynomial.fibonacciRookPoly R r) * elemSymmBlockSeries R[X] r)
      (blockSeparatedSeriesY R) :=
  hasSum_mul_elemSymm_of_coeff (Polynomial.fibonacciRookPoly R)
    (coeff_blockSeparatedSeriesY_eq_sum_fibonacciRookPoly_mul_elemSymm R)

/-- `tsum` form of the `y`-refined symmetric expansion over any Hausdorff topology on `R[X]`. -/
theorem blockSeparatedSeriesY_eq_tsum_fibonacciRookPoly_mul_elemSymm
    (R : Type*) [CommSemiring R] [TopologicalSpace R[X]] [T2Space R[X]] :
    blockSeparatedSeriesY R =
      ∑' r : ℕ,
        PowerSeries.C (Polynomial.fibonacciRookPoly R r) * elemSymmBlockSeries R[X] r :=
  (hasSum_blockSeparatedSeriesY_eq_fibonacciRookPoly_mul_elemSymm R).tsum_eq.symm

/-! ### Non-Vacuity and Sanity Witnesses -/

/-- Concrete sanity checks for the Fibonacci combinatorics, `{[0], [1, 0]}`-tiling board-length
repair, path independent-set counts, automaton matrix polynomial, and `elemSymmBlockSeries`. -/
theorem fibonacci_section_witnesses :
    (avoids11Words 3).card = 5 ∧
      (tilingsOfLength 3).card = 3 ∧
      (tilingsOfLength 4).card = 5 ∧
      {I : Finset (Fin 3) | (SimpleGraph.pathGraph 3).IsNIndepSet 2 I}.ncard = 1 ∧
      (![1, 0] ᵥ* (weightedFibAutomatonMatrix ℤ ^ 3)) ⬝ᵥ ![1, 1] =
        1 + 3 * Polynomial.X + Polynomial.X ^ 2 ∧
      (elemSymmBlockSeries ℤ 2).coeff 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_avoids11Words]; decide
  · rw [card_tilingsOfLength]; decide
  · rw [card_tilingsOfLength]; decide
  · rw [ncard_isNIndepSet_pathGraph]; decide
  · rw [vecMul_weightedFibAutomatonMatrix_pow_dotProduct, Polynomial.fibonacciRookPoly_three]
  · rw [elemSymmBlockSeries_def, PowerSeries.coeff_mk, Finset.esymm_map_val]
    change (PowerSeries.coeff (R := ℤ) 3)
      (∑ t ∈ (Finset.Icc 1 3).powersetCard 2, ∏ j ∈ t, blockGenSeries ℤ j) = 1
    have hpow : (Finset.Icc 1 3).powersetCard 2 = {{1, 2}, {1, 3}, {2, 3}} := by decide
    have hant : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    rw [hpow, map_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [PowerSeries.coeff_mul, hant, coeff_blockGenSeries]

end Papers.arxiv_2511_16580
