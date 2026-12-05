module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck, "Combinatorial proofs of
   totals of some statistics on Catalan words", arXiv:2512.07008,
   https://arxiv.org/abs/2512.07008v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck,
"Combinatorial proofs of totals of some statistics on Catalan words",
arXiv:2512.07008 (v1), https://arxiv.org/abs/2512.07008v1.
Original paper copyright (c) 2025 Mark Shattuck, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2512_07008/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Papers.arxiv_2512_07008.PeakBlockRaney
public import Papers.arxiv_2512_07008.RunTotals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# Narayana Distribution of Runs of Ascents and Weak Descents (Section 2.3 Remarks)

Combinatorial formalization of the Narayana distribution remark in Section 2.3 of Mark Shattuck,
*"Combinatorial proofs of totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`,
`Comb_proofs.tex`, lines 194–198):

- **Valley-to-peak run translation**: for `w : CatalanWord n` (`1 ≤ n`),
  `w.runsOfAscents = 1 + w.descents + w.levels = 1 + (# du) = (# ud)` in
  `catalanWordEquivDyck n w` (`CatalanWord.runsOfAscents_eq_one_add_valleys`,
  `CatalanWord.runsOfAscents_eq_peaks`).
- **Combinatorial Narayana peak distribution on Dyck paths**: peak-block factorization via
  `parseZeroBlocks`/`zeroBlocksToList`, index reversal via `Fin.rev`, and Raney's cycle lemma
  (`raneyActionEquiv`) give `(m + 1) * #{p | factorCount [U, D] p.1.toList = m + 1} =`
  `(n - 1).choose m * n.choose m` (`mul_card_dyckWord_peaks_eq`), hence
  `#{p | factorCount [U, D] p.1.toList = k} = Nat.narayanaNumber n k`
  (`card_dyckWord_peaks_eq_narayanaNumber`).
- **Narayana distributions and equidistribution on `CatalanWord n`**: both `w.runsOfAscents` and
  `w.runsOfWeakDescents` are distributed according to `Nat.narayanaNumber n k`
  (`card_catalanWord_runsOfAscents_eq_narayanaNumber`,
  `card_catalanWord_runsOfWeakDescents_eq_narayanaNumber`), deduced for weak descents via
  `w.runsOfWeakDescents + w.runsOfAscents = n + 1`
  (`CatalanWord.runsOfWeakDescents_add_runsOfAscents`) and `Nat.narayanaNumber_symm`, yielding
  equidistribution (`card_catalanWord_runsOfWeakDescents_eq_runsOfAscents`).

## Main declarations

- `Papers.arxiv_2512_07008.CatalanWord.runsOfAscents_eq_one_add_valleys`,
  `CatalanWord.runsOfAscents_eq_peaks`, `CatalanWord.runsOfWeakDescents_add_runsOfAscents`.
- `Papers.arxiv_2512_07008.mul_card_dyckWord_peaks_eq`,
  `card_dyckWord_peaks_eq_narayanaNumber`.
- `Papers.arxiv_2512_07008.card_catalanWord_runsOfAscents_eq_narayanaNumber`,
  `card_catalanWord_runsOfWeakDescents_eq_narayanaNumber`,
  `card_catalanWord_runsOfWeakDescents_eq_runsOfAscents`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Section 2.3 Remarks (lines 194–198): all declarations above formalize the combinatorial proof
  that `runsOfAscents` and `runsOfWeakDescents` on `C_n` follow the Narayana distribution
  `N(n, k)`.

## Formalization Notes

None.
-/

public section

open scoped Finset Papers.arxiv_2512_07008
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Section 2.3 Remarks: Runs of Ascents, Valleys, and Peaks -/

/-- For `w : CatalanWord n` (`1 ≤ n`), `w.runsOfAscents` equals `1 + (# du)` in
`catalanWordEquivDyck n w`. -/
theorem CatalanWord.runsOfAscents_eq_one_add_valleys {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    w.runsOfAscents = 1 + factorCount [D, U] (catalanWordEquivDyck n w).1.toList := by
  rw [CatalanWord.runsOfAscents_eq hn w, one_add_descents_add_levels_eq w]

/-- For every `w : CatalanWord n`, `w.runsOfAscents` equals the number of peaks (`ud`) in
`catalanWordEquivDyck n w`. -/
theorem CatalanWord.runsOfAscents_eq_peaks {n : ℕ} (w : CatalanWord n) :
    w.runsOfAscents = factorCount [U, D] (catalanWordEquivDyck n w).1.toList := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hnil : (catalanWordEquivDyck 0 w).1.toList = [] := by
      apply List.eq_nil_of_length_eq_zero
      have hl := (catalanWordEquivDyck 0 w).1.two_mul_semilength_eq_length
      rw [(catalanWordEquivDyck 0 w).2] at hl; omega
    rw [hnil, factorCount_nil_right, ite_eq_right (by decide), CatalanWord.runsOfAscents_def]
    simp
  · rw [CatalanWord.runsOfAscents_eq_one_add_valleys hn w,
      one_add_factorCount_DU_eq_factorCount_UD hn]

/-- For `1 ≤ n` and any `w : CatalanWord n`,
`w.runsOfWeakDescents + w.runsOfAscents = n + 1`. -/
theorem CatalanWord.runsOfWeakDescents_add_runsOfAscents {n : ℕ} (hn : 1 ≤ n)
    (w : CatalanWord n) :
    w.runsOfWeakDescents + w.runsOfAscents = n + 1 := by
  rw [CatalanWord.runsOfWeakDescents_eq hn w, CatalanWord.runsOfAscents_eq hn w]
  have hsum := w.ascents_add_descents_add_levels hn
  omega

/-! ### Combinatorial Raney Enumeration of Dyck Peaks -/

private theorem factorCount_UD_replicate_D (m : List DyckStep) (r : ℕ) :
    factorCount [U, D] (List.replicate r D ++ m) = factorCount [U, D] m := by
  induction r with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, List.cons_append, factorCount_cons, ih]; simp

private theorem prefix_UD_U_replicate_D_runSeq (r : ℕ) (rs : List ℕ) :
    ([U, D] <+: U :: (List.replicate r D ++ runSeqToSteps rs)) ↔ 1 ≤ r := by
  cases r with
  | zero =>
    cases rs with
    | nil => simp [runSeqToSteps_nil]
    | cons _ _ => simp [runSeqToSteps_cons]
  | succ _ => simp [List.replicate_succ]

private theorem factorCount_UD_runSeqToSteps (rs : List ℕ) :
    factorCount [U, D] (runSeqToSteps rs) = rs.countP (fun x ↦ decide (1 ≤ x)) := by
  induction rs with
  | nil => simp [runSeqToSteps_nil]
  | cons r rs ih =>
    rw [runSeqToSteps_cons, factorCount_cons, factorCount_UD_replicate_D, ih, List.countP_cons,
      if_congr (prefix_UD_U_replicate_D_runSeq r rs) rfl rfl]
    by_cases hr : 1 ≤ r <;> simp [hr, Nat.add_comm]

private theorem runSeqToSteps_dyckEquivRunSeq {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    runSeqToSteps (dyckEquivRunSeq n p).1 = p.1.toList :=
  congrArg (fun q : {p : DyckWord // p.semilength = n} ↦ q.1.toList)
    ((dyckEquivRunSeq n).left_inv p)

private theorem factorCount_UD_le_semilength {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    factorCount [U, D] p.1.toList ≤ n := by
  rw [← runSeqToSteps_dyckEquivRunSeq p, factorCount_UD_runSeqToSteps]
  exact List.countP_le_length.trans_eq (dyckEquivRunSeq n p).2.1

private abbrev ValidPeakAB (n m : ℕ) : Type :=
  {ab : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) //
    (∀ j : Fin (m + 1), finPrefixSum ab.2 j ≤ finPrefixSum ab.1 j) ∧
    ∑ i : Fin (m + 1), ab.1 i = n - (m + 1) ∧ ∑ i : Fin (m + 1), ab.2 i = n - (m + 1)}

private abbrev ValidPeakUV (n m : ℕ) : Type :=
  {uv : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) //
    (∀ j : Fin (m + 1), finPrefixSum uv.1 j ≤ finPrefixSum uv.2 j) ∧
    ∑ i : Fin (m + 1), uv.1 i = n - (m + 1) ∧ ∑ i : Fin (m + 1), uv.2 i = n - (m + 1)}

private def dyckPeaksEquivRunSeq (n m : ℕ) :
    {p : {p : DyckWord // p.semilength = n} // factorCount [U, D] p.1.toList = m + 1} ≃
      {rs : DyckRunSeq n // rs.1.countP (fun x ↦ decide (1 ≤ x)) = m + 1} where
  toFun p := ⟨dyckEquivRunSeq n p.1, by
    rw [← factorCount_UD_runSeqToSteps, runSeqToSteps_dyckEquivRunSeq]; exact p.2⟩
  invFun rs := ⟨(dyckEquivRunSeq n).symm rs.1, by
    change factorCount [U, D] (runSeqToSteps rs.1.1) = m + 1
    rw [factorCount_UD_runSeqToSteps]; exact rs.2⟩
  left_inv p := Subtype.ext ((dyckEquivRunSeq n).left_inv p.1)
  right_inv rs := Subtype.ext ((dyckEquivRunSeq n).right_inv rs.1)

private def runSeqPeaksToValidPeakAB {n m : ℕ} (hn : 1 ≤ n)
    (rs : {rs : DyckRunSeq n // rs.1.countP (fun x ↦ decide (1 ≤ x)) = m + 1}) :
    ValidPeakAB n m :=
  have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
  have hlast : ∀ h : rs.1.1 ≠ [], 1 ≤ rs.1.1.getLast h :=
    fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h rs.1.2.2
  have hplen : (parseZeroBlocks rs.1.1).length = m + 1 :=
    (length_parseZeroBlocks hlast).trans rs.2
  let a : Fin (m + 1) → ℕ := fun i ↦ ((parseZeroBlocks rs.1.1)[i.1]'(by omega)).1
  let b : Fin (m + 1) → ℕ := fun i ↦ ((parseZeroBlocks rs.1.1)[i.1]'(by omega)).2
  have hround : zeroBlocksToList (parseZeroBlocks rs.1.1) = rs.1.1 :=
    zeroBlocksToList_parseZeroBlocks hlast
  have hps_eq : List.ofFn (fun i : Fin (m + 1) ↦ (a i, b i)) = parseZeroBlocks rs.1.1 :=
    List.ext_getElem (by simp [hplen]) fun i _ _ ↦ by simp only [List.getElem_ofFn, a, b]
  have hsteps : peakBlocksToSteps a b = runSeqToSteps rs.1.1 := by
    rw [← hround, runSeqToSteps_zeroBlocksToList, ← hps_eq, List.ofFn_eq_map, List.map_map]; rfl
  have hdy_ab := (isDyckList_peakBlocksToSteps_iff a b).mp (hsteps ▸ rs.1.2.2)
  have hfst : ((parseZeroBlocks rs.1.1).map Prod.fst).sum = ∑ i : Fin (m + 1), a i := by
    rw [← hps_eq, show (List.ofFn fun i ↦ (a i, b i)).map Prod.fst = List.ofFn a by
      simp [List.ofFn_eq_map, Function.comp_def], sum_ofFn_nat]
  have hlen_n : n = (∑ i : Fin (m + 1), a i) + (m + 1) := by
    have hl := length_zeroBlocksToList (parseZeroBlocks rs.1.1)
    rw [hround, rs.1.2.1, hfst, hplen] at hl; exact hl
  have hsum_eq := hdy_ab.2
  ⟨(a, b), hdy_ab.1, by dsimp only; omega, by dsimp only; omega⟩

private def validPeakABToRunSeq {n m : ℕ} (hm : m + 1 ≤ n) (ab : ValidPeakAB n m) :
    {rs : DyckRunSeq n // rs.1.countP (fun x ↦ decide (1 ≤ x)) = m + 1} :=
  let ps := List.ofFn (fun i : Fin (m + 1) ↦ (ab.1.1 i, ab.1.2 i))
  have hpsl : ps.length = m + 1 := List.length_ofFn
  have hsteps : runSeqToSteps (zeroBlocksToList ps) = peakBlocksToSteps ab.1.1 ab.1.2 := by
    rw [runSeqToSteps_zeroBlocksToList]; dsimp only [ps]; rw [List.ofFn_eq_map, List.map_map]; rfl
  have hfst : (ps.map Prod.fst).sum = ∑ i : Fin (m + 1), ab.1.1 i := by
    rw [show ps.map Prod.fst = List.ofFn ab.1.1 by
      simp [ps, List.ofFn_eq_map, Function.comp_def], sum_ofFn_nat]
  have hdy : IsDyckList (runSeqToSteps (zeroBlocksToList ps)) := by
    rw [hsteps]
    exact (isDyckList_peakBlocksToSteps_iff _ _).mpr ⟨ab.2.1, ab.2.2.1.trans ab.2.2.2.symm⟩
  have hlast : ∀ h : zeroBlocksToList ps ≠ [], 1 ≤ (zeroBlocksToList ps).getLast h :=
    fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h hdy
  ⟨⟨zeroBlocksToList ps, by rw [length_zeroBlocksToList, hfst, ab.2.2.1, hpsl]; omega, hdy⟩,
   by rw [← length_parseZeroBlocks hlast, parseZeroBlocks_zeroBlocksToList, hpsl]⟩

private def runSeqPeaksEquivValidPeakAB {n m : ℕ} (hn : 1 ≤ n) (hm : m + 1 ≤ n) :
    {rs : DyckRunSeq n // rs.1.countP (fun x ↦ decide (1 ≤ x)) = m + 1} ≃
      ValidPeakAB n m where
  toFun := runSeqPeaksToValidPeakAB hn
  invFun := validPeakABToRunSeq hm
  left_inv rs := by
    apply Subtype.ext; apply Subtype.ext
    change zeroBlocksToList (List.ofFn (fun i : Fin (m + 1) ↦
      ((runSeqPeaksToValidPeakAB hn rs).1.1 i, (runSeqPeaksToValidPeakAB hn rs).1.2 i))) =
      rs.1.1
    have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
    have hlast : ∀ h : rs.1.1 ≠ [], 1 ≤ rs.1.1.getLast h :=
      fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h rs.1.2.2
    have hplen : (parseZeroBlocks rs.1.1).length = m + 1 :=
      (length_parseZeroBlocks hlast).trans rs.2
    have hps_eq : List.ofFn (fun i : Fin (m + 1) ↦
        ((runSeqPeaksToValidPeakAB hn rs).1.1 i, (runSeqPeaksToValidPeakAB hn rs).1.2 i)) =
        parseZeroBlocks rs.1.1 :=
      List.ext_getElem (by simp [hplen]) fun i _ _ ↦ by rw [List.getElem_ofFn]; rfl
    rw [hps_eq, zeroBlocksToList_parseZeroBlocks hlast]
  right_inv ab := by
    apply Subtype.ext
    have hp : parseZeroBlocks (validPeakABToRunSeq hm ab).1.1 =
        List.ofFn fun i : Fin (m + 1) ↦ (ab.1.1 i, ab.1.2 i) :=
      parseZeroBlocks_zeroBlocksToList _
    ext1 <;> funext i
    · have hi : i.1 < (parseZeroBlocks (validPeakABToRunSeq hm ab).1.1).length := by
        rw [hp, List.length_ofFn]; exact i.isLt
      have h1 := (List.getElem_of_eq hp hi).trans
        (List.getElem_ofFn (h := by rw [List.length_ofFn]; exact i.isLt))
      exact congrArg Prod.fst h1
    · have hi : i.1 < (parseZeroBlocks (validPeakABToRunSeq hm ab).1.1).length := by
        rw [hp, List.length_ofFn]; exact i.isLt
      have h2 := (List.getElem_of_eq hp hi).trans
        (List.getElem_ofFn (h := by rw [List.length_ofFn]; exact i.isLt))
      exact congrArg Prod.snd h2

private def validPeakABEquivValidPeakUV (n m : ℕ) : ValidPeakAB n m ≃ ValidPeakUV n m where
  toFun ab := ⟨(ab.1.1 ∘ Fin.rev, ab.1.2 ∘ Fin.rev),
    (finPrefixSum_rev_le_iff (ab.2.2.2.trans ab.2.2.1.symm)).mpr ab.2.1,
    (Equiv.sum_comp Fin.revPerm ab.1.1).trans ab.2.2.1,
    (Equiv.sum_comp Fin.revPerm ab.1.2).trans ab.2.2.2⟩
  invFun uv := ⟨(uv.1.1 ∘ Fin.rev, uv.1.2 ∘ Fin.rev),
    (finPrefixSum_rev_le_iff (uv.2.2.1.trans uv.2.2.2.symm)).mpr uv.2.1,
    (Equiv.sum_comp Fin.revPerm uv.1.1).trans uv.2.2.1,
    (Equiv.sum_comp Fin.revPerm uv.1.2).trans uv.2.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
  right_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))

private theorem finPrefixSum_update_zero_add_one {k : ℕ} (v : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    finPrefixSum (fun i : Fin (k + 1) ↦ if i = 0 then v 0 + 1 else v i) j =
      finPrefixSum v j + 1 := by
  simp only [finPrefixSum_def]
  have h0 : (0 : Fin (k + 1)) ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≤ j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Fin.zero_le j⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]; simp only [↓reduceIte]
  have herase : ∑ x ∈ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≤ j)).erase 0,
      (if x = 0 then v 0 + 1 else v x) =
      ∑ x ∈ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i ≤ j)).erase 0, v x :=
    Finset.sum_congr rfl fun x hx ↦ ite_eq_right_iff.mpr fun h0' ↦
      False.elim (Finset.ne_of_mem_erase hx h0')
  rw [herase]; omega

private theorem update_zero_sub_one_add_one {k : ℕ} {x : Fin (k + 1) → ℕ × ℕ}
    (hx0 : 1 ≤ (x 0).2) :
    (fun i : Fin (k + 1) ↦
      if i = 0 then (if (0 : Fin (k + 1)) = 0 then (x 0).2 - 1 else (x 0).2) + 1
      else if i = 0 then (x 0).2 - 1 else (x i).2) = fun i ↦ (x i).2 := by
  funext i; by_cases h0 : i = 0 <;> simp [h0, Nat.sub_add_cancel hx0]

private def validPeakUVProdFinEquivWeakComps {n m : ℕ} (hm : m + 1 ≤ n) :
    ValidPeakUV n m × Fin (m + 1) ≃
      {y : Fin (m + 1) → ℕ // ∑ i, y i = n - (m + 1)} ×
        {z : Fin (m + 1) → ℕ // ∑ i, z i = n - m} :=
  let w : ℕ × ℕ → ℤ := fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)
  let P : (Fin (m + 1) → ℕ × ℕ) → Prop := fun x ↦
    ∑ i : Fin (m + 1), (x i).1 = n - (m + 1) ∧ ∑ i : Fin (m + 1), (x i).2 = n - m
  have hrot : ∀ x, P x → ∀ r : Fin (m + 1), P (x ∘ finCycle r) := by
    rintro x ⟨hsy, hsz⟩ r
    exact ⟨(Equiv.sum_comp (finCycle r) fun i ↦ (x i).1).trans hsy,
      (Equiv.sum_comp (finCycle r) fun i ↦ (x i).2).trans hsz⟩
  have hsum : ∀ x, P x → ∑ i : Fin (m + 1), w (x i) = 1 := by
    rintro x ⟨hsy, hsz⟩; simp only [w, Finset.sum_sub_distrib, ← Nat.cast_sum, hsy, hsz]; omega
  let eLeft : ValidPeakUV n m ≃
      {x : Fin (m + 1) → ℕ × ℕ // P x ∧ ∀ j : Fin (m + 1), 0 < finPrefixSum (w ∘ x) j} :=
    { toFun := fun uv ↦
        ⟨fun i ↦ (uv.1.1 i, if i = 0 then uv.1.2 0 + 1 else uv.1.2 i),
          ⟨⟨uv.2.2.1,
            by have hfl := finPrefixSum_update_zero_add_one uv.1.2 (Fin.last m)
               simp only [finPrefixSum_last] at hfl; rw [hfl, uv.2.2.2]; omega⟩,
          fun j ↦ by
            have hp : finPrefixSum
                (w ∘ fun i ↦ (uv.1.1 i, if i = 0 then uv.1.2 0 + 1 else uv.1.2 i)) j =
                ((finPrefixSum (fun i ↦ if i = 0 then uv.1.2 0 + 1 else uv.1.2 i) j : ℕ) : ℤ) -
                  ((finPrefixSum uv.1.1 j : ℕ) : ℤ) := by
              simp only [finPrefixSum_def, Function.comp_apply, w, Finset.sum_sub_distrib,
                ← Nat.cast_sum]
            have hle := uv.2.1 j; rw [hp, finPrefixSum_update_zero_add_one]; omega⟩⟩
      invFun := fun x ↦
        have hx0 : 1 ≤ (x.1 0).2 := by
          have h0 := x.2.2 0
          rw [finPrefixSum_zero] at h0
          dsimp only [Function.comp_apply, w] at h0
          omega
        ⟨(fun i ↦ (x.1 i).1, fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2),
          ⟨fun j ↦ by
            dsimp only; have hpos := x.2.2 j
            have hp : finPrefixSum (w ∘ x.1) j =
                ((finPrefixSum (fun i ↦ (x.1 i).2) j : ℕ) : ℤ) -
                  ((finPrefixSum (fun i ↦ (x.1 i).1) j : ℕ) : ℤ) := by
              simp only [finPrefixSum_def, Function.comp_apply, w, Finset.sum_sub_distrib,
                ← Nat.cast_sum]
            have hcast2 : ((finPrefixSum (fun i ↦ (x.1 i).2) j : ℕ) : ℤ) =
                ((finPrefixSum (fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2) j : ℕ) : ℤ) +
                  1 := by
              have hnat : finPrefixSum (fun i ↦ (x.1 i).2) j =
                  finPrefixSum (fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2) j + 1 := by
                rw [← finPrefixSum_update_zero_add_one]
                exact congrArg (finPrefixSum · j) (update_zero_sub_one_add_one hx0).symm
              rw [hnat]; push_cast; rfl
            rw [hp, hcast2] at hpos; omega,
          x.2.1.1,
          by let v : Fin (m + 1) → ℕ := fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2
             have hv_eq : (fun i ↦ if i = 0 then v 0 + 1 else v i) = fun i ↦ (x.1 i).2 :=
               update_zero_sub_one_add_one hx0
             have hfl := finPrefixSum_update_zero_add_one v (Fin.last m)
             simp only [finPrefixSum_last, hv_eq, x.2.1.2] at hfl
             change ∑ i, v i = n - (m + 1); omega⟩⟩
      left_inv := fun uv ↦ by
        apply Subtype.ext; ext1; · rfl
        · funext i; dsimp only; split_ifs <;> simp_all
      right_inv := fun x ↦ by
        have hx0 : 1 ≤ (x.1 0).2 := by
          have h0 := x.2.2 0
          rw [finPrefixSum_zero] at h0
          dsimp only [Function.comp_apply, w] at h0
          omega
        apply Subtype.ext; funext i; ext1
        · rfl
        · dsimp only; exact congrFun (update_zero_sub_one_add_one hx0) i }
  let eRight : {x : Fin (m + 1) → ℕ × ℕ // P x} ≃
      {y : Fin (m + 1) → ℕ // ∑ i, y i = n - (m + 1)} ×
        {z : Fin (m + 1) → ℕ // ∑ i, z i = n - m} :=
    { toFun := fun x ↦ (⟨fun i ↦ (x.1 i).1, x.2.1⟩, ⟨fun i ↦ (x.1 i).2, x.2.2⟩)
      invFun := fun p ↦ ⟨fun i ↦ (p.1.1 i, p.2.1 i), p.1.2, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ((Equiv.prodCongrLeft fun _ ↦ eLeft).trans (raneyActionEquiv w P hrot hsum)).trans eRight

/-- Raney peak-enumeration identity for Dyck words of semilength `n ≥ 1`:
`(m + 1) * #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = m + 1} =`
`(n - 1).choose m * n.choose m`. -/
theorem mul_card_dyckWord_peaks_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (m + 1) *
        #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = m + 1} =
      (n - 1).choose m * n.choose m := by
  by_cases hm : m + 1 ≤ n
  · have e :=
      (Equiv.prodCongrLeft fun _ ↦
        ((dyckPeaksEquivRunSeq n m).trans (runSeqPeaksEquivValidPeakAB hn hm)).trans
          (validPeakABEquivValidPeakUV n m)).trans
        (validPeakUVProdFinEquivWeakComps hm)
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
      card_weakComp] at hcard
    rw [Nat.mul_comm, hcard, show n - (m + 1) + m = n - 1 by omega,
      show n - m + m = n by omega]
  · have hemp :
        #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = m + 1} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ hp
      have hle := factorCount_UD_le_semilength p
      omega
    rw [hemp, mul_zero, Nat.choose_eq_zero_of_lt (by omega), zero_mul]

section
open PaperLib

/-- The peaks (`ud`) distribution on `{p : DyckWord // p.semilength = n}` is given by
`Nat.narayanaNumber n k` for all `n` and `k`. -/
theorem card_dyckWord_peaks_eq_narayanaNumber (n k : ℕ) :
    #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = k} =
      Nat.narayanaNumber n k := by
  rcases _root_.Nat.eq_zero_or_pos n with rfl | hn
  · cases k with
    | zero =>
      have hall :
          #{p : {p : DyckWord // p.semilength = 0} | factorCount [U, D] p.1.toList = 0} =
            Fintype.card {p : DyckWord // p.semilength = 0} := by
        rw [← Finset.card_univ]
        congr 1; ext p
        have hle := factorCount_UD_le_semilength p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [hall, DyckWord.card_dyckWord_semilength_eq_catalan, catalan_zero,
        Nat.narayanaNumber_zero_zero]
    | succ m =>
      have hemp :
          #{p : {p : DyckWord // p.semilength = 0} | factorCount [U, D] p.1.toList = m + 1} =
            0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hp
        have hle := factorCount_UD_le_semilength p
        omega
      rw [hemp, Nat.narayanaNumber_eq_zero_of_lt (by omega)]
  · cases k with
    | zero =>
      have hemp :
          #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = 0} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ hp
        have h1 := one_add_factorCount_DU_eq_factorCount_UD hn p
        omega
      rw [hemp, Nat.narayanaNumber_eq_zero_of_zero (by omega)]
    | succ m =>
      apply _root_.Nat.eq_of_mul_eq_mul_left (_root_.Nat.succ_pos m)
      rw [mul_card_dyckWord_peaks_eq hn m]
      have hnar := Nat.mul_narayanaNumber_succ (n - 1) m
      rw [show n - 1 + 1 = n by omega] at hnar
      exact hnar.symm

/-! ### Narayana Distribution and Equidistribution of Runs on `CatalanWord n` -/

/-- The number of Catalan words in `CatalanWord n` with `k` runs of strict ascents equals
`Nat.narayanaNumber n k`. -/
theorem card_catalanWord_runsOfAscents_eq_narayanaNumber (n k : ℕ) :
    #{w : CatalanWord n | w.runsOfAscents = k} = Nat.narayanaNumber n k := by
  have heq : #{w : CatalanWord n | w.runsOfAscents = k} =
      #{p : {p : DyckWord // p.semilength = n} | factorCount [U, D] p.1.toList = k} := by
    simp_rw [CatalanWord.runsOfAscents_eq_peaks, ← Fintype.card_subtype]
    exact Fintype.card_congr ((catalanWordEquivDyck n).subtypeEquiv fun _ ↦ Iff.rfl)
  rw [heq, card_dyckWord_peaks_eq_narayanaNumber]

/-- The number of Catalan words in `CatalanWord n` with `k` runs of weak descents equals
`Nat.narayanaNumber n k`. -/
theorem card_catalanWord_runsOfWeakDescents_eq_narayanaNumber (n k : ℕ) :
    #{w : CatalanWord n | w.runsOfWeakDescents = k} = Nat.narayanaNumber n k := by
  rcases _root_.Nat.eq_zero_or_pos n with rfl | hn
  · have hzero (w : CatalanWord 0) : w.runsOfWeakDescents = 0 := by
      rw [CatalanWord.runsOfWeakDescents_def]; simp
    cases k with
    | zero =>
      have hall : #{w : CatalanWord 0 | w.runsOfWeakDescents = 0} =
          Fintype.card (CatalanWord 0) := by
        rw [← Finset.card_univ]; congr 1
      rw [hall, card_catalanWord, catalan_zero, Nat.narayanaNumber_zero_zero]
    | succ m =>
      have hemp : #{w : CatalanWord 0 | w.runsOfWeakDescents = m + 1} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hw; have := hzero w; omega
      rw [hemp, Nat.narayanaNumber_eq_zero_of_lt (by omega)]
  · have hbounds (w : CatalanWord n) : 1 ≤ w.runsOfWeakDescents ∧ w.runsOfWeakDescents ≤ n := by
      rw [CatalanWord.runsOfWeakDescents_eq hn w]
      have := w.ascents_add_descents_add_levels hn
      omega
    by_cases hk1 : 1 ≤ k
    · by_cases hkn : k ≤ n
      · have hflt : #{w : CatalanWord n | w.runsOfWeakDescents = k} =
            #{w : CatalanWord n | w.runsOfAscents = n + 1 - k} := by
          congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum := w.runsOfWeakDescents_add_runsOfAscents hn
          omega
        rw [hflt, card_catalanWord_runsOfAscents_eq_narayanaNumber,
          Nat.narayanaNumber_symm hk1 hkn]
      · have hemp : #{w : CatalanWord n | w.runsOfWeakDescents = k} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hw; have := hbounds w; omega
        rw [hemp, Nat.narayanaNumber_eq_zero_of_lt (by omega)]
    · have hk0 : k = 0 := by omega
      subst hk0
      have hemp : #{w : CatalanWord n | w.runsOfWeakDescents = 0} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ hw; have := hbounds w; omega
      rw [hemp, Nat.narayanaNumber_eq_zero_of_zero (by omega)]

/-- Equidistribution on `CatalanWord n`: for all `n` and `k`, the number of Catalan words with
`k` runs of weak descents equals the number with `k` runs of strict ascents. -/
theorem card_catalanWord_runsOfWeakDescents_eq_runsOfAscents (n k : ℕ) :
    #{w : CatalanWord n | w.runsOfWeakDescents = k} =
      #{w : CatalanWord n | w.runsOfAscents = k} := by
  rw [card_catalanWord_runsOfWeakDescents_eq_narayanaNumber,
    card_catalanWord_runsOfAscents_eq_narayanaNumber]

end

end Papers.arxiv_2512_07008
