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

public import Papers.arxiv_2512_07008.WordStatistics
public import PaperLib.Combinatorics.LatticePath.Raney

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Peak-Block Factorization and Raney's Cycle Lemma for `D_{n,k,0}`

Formalization of the first half of Section 3 of Mark Shattuck, *"Combinatorial proofs of totals of
some statistics on Catalan words"* (`arXiv:2512.07008v1`, `Comb_proofs.tex`, lines 206–236),
developing weak and positive compositions, run-sequence encodings of Dyck paths, peak-block
factorization `D_{n,k,0} ≃ ValidAB n k ≃ ValidUV n k`, and the `(k + 1)`-to-`1` cyclic-shift
correspondence via Raney's cycle lemma yielding `(k + 1) * |D_{n,k,0}| = C(n-1, k) * C(n-k-1, k)`.

## Main declarations

- `Papers.arxiv_2512_07008.DyckWithDDU`, `DyckWithDDUAndUDU`,
  `CatalanWord.descents_le_ascents`, `catalan_eq_sum_card_dyckWithDDU`, `card_dyckWithDDU_eq_sum`.
- `Papers.arxiv_2512_07008.weakCompBoundedEquiv`, `card_weakComp`, `card_posComp`.
- `Papers.arxiv_2512_07008.runSeqToSteps`, `DyckRunSeq`, `dyckEquivRunSeq`,
  `dyckWithDDUAndUDUEquivRunSeq`.
- `Papers.arxiv_2512_07008.peakBlock`, `peakBlocksToSteps`, `ValidAB`, `ValidUV`, `SlotPair`,
  `zeroBlocksToList`, `parseZeroBlocks`, `runSeqToValidAB`, `validABToRunSeq`,
  `dyckWithDDUAndUDUZeroEquivValidAB`, `validABEquivValidUV`, `card_slotPair`,
  `validUVProdFinEquivSlotPair`, `mul_card_dyckWithDDUAndUDU_zero`, `dvd_mul_choose_raney`.

## Source correspondence (`arXiv:2512.07008v1`, `Comb_proofs.tex`)

- Section 3 (lines 206–212; Eq. `(7)` `\eqref{piform}`): `DyckWithDDU`, `DyckWithDDUAndUDU`,
  `catalan_eq_sum_card_dyckWithDDU`, `card_dyckWithDDU_eq_sum`, `peakBlock`, `peakBlocksToSteps`,
  `ValidAB`, `dyckWithDDUAndUDUZeroEquivValidAB`.
- Section 3 (lines 224–236; Eq. `(8)` `\eqref{vform}`): `ValidUV`, `validABEquivValidUV`,
  `SlotPair`, `card_weakComp`, `card_posComp`, `card_slotPair`, `validUVProdFinEquivSlotPair`,
  `mul_card_dyckWithDDUAndUDU_zero`, `dvd_mul_choose_raney`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset
open Combinatorics
open DyckStep (U D)

namespace Papers.arxiv_2512_07008

/-! ### Subsets `D_{n,k}` and `D_{n,k,j}` and Partition Identities -/

/-- The subset `D_{n,k}` of Dyck words of semilength `n` with `k` occurrences of `ddu`. -/
abbrev DyckWithDDU (n k : ℕ) : Type :=
  {p : {p : DyckWord // p.semilength = n} // factorCount [D, D, U] p.1.toList = k}

/-- The subset `D_{n,k,j}` of `D_{n,k}` consisting of Dyck words with `j` occurrences of `udu`. -/
abbrev DyckWithDDUAndUDU (n k j : ℕ) : Type :=
  {p : DyckWithDDU n k // factorCount [U, D, U] p.1.1.toList = j}

private theorem prefix_ascent_descent_bound {n : ℕ} (w : CatalanWord n) :
    ∀ m : ℕ, (hm : m < n) →
      w ⟨m, hm⟩ + #{i : Fin (n - 1) | i.1 < m ∧ w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩} ≤
        1 + #{i : Fin (n - 1) | i.1 < m ∧ w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩}
  | 0, hm => by simp [w.first_eq_one (by omega)]
  | m + 1, hm => by
    have ih := prefix_ascent_descent_bound w m (by omega)
    have hsplit (P : Fin (n - 1) → Prop) [DecidablePred P] :
        #{i : Fin (n - 1) | i.1 < m + 1 ∧ P i} =
          #{i : Fin (n - 1) | i.1 < m ∧ P i} + if P ⟨m, by omega⟩ then 1 else 0 := by
      have hflt : Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < m + 1 ∧ P i) =
          (if hP : P ⟨m, by omega⟩ then insert ⟨m, by omega⟩ else id)
            (Finset.univ.filter (fun i : Fin (n - 1) ↦ i.1 < m ∧ P i)) := by
        split_ifs with hP
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h1).elim
              (fun hlt ↦ Or.inr ⟨hlt, h2⟩) Or.inl,
            fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self m,
              (Fin.ext heq : i = ⟨m, by omega⟩).symm ▸ hP⟩) (fun ⟨hlt, h2⟩ ↦ ⟨by omega, h2⟩)⟩
        · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact hlt
          · exact False.elim (hP ((Fin.ext heq : i = ⟨m, by omega⟩) ▸ h2))
      rw [hflt]; split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rw [hsplit (fun i ↦ w ⟨i.1 + 1, by omega⟩ < w ⟨i.1, by omega⟩),
      hsplit (fun i ↦ w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩)]
    have hstep := w.step_le m hm; dsimp only; split_ifs <;> omega

/-- In any Catalan word `w : CatalanWord n`, `w.descents ≤ w.ascents`. -/
theorem CatalanWord.descents_le_ascents {n : ℕ} (w : CatalanWord n) : w.descents ≤ w.ascents := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [CatalanWord.descents_def, CatalanWord.ascents_def]
  · have hb := prefix_ascent_descent_bound w (n - 1) (by omega)
    have hone := w.one_le ⟨n - 1, by omega⟩
    have hflt (P : Fin (n - 1) → Prop) [DecidablePred P] :
        #{i : Fin (n - 1) | i.1 < n - 1 ∧ P i} = #{i : Fin (n - 1) | P i} := by
      congr 1; ext i; simp
    rw [CatalanWord.descents_def, CatalanWord.ascents_def]
    conv_lhs => rw [← hflt]
    conv_rhs => rw [← hflt]
    omega

/-- For `1 ≤ n` and any `w : CatalanWord n`, `2 * w.descents + w.levels ≤ n - 1`. -/
theorem CatalanWord.two_mul_descents_add_levels_le {n : ℕ} (hn : 1 ≤ n) (w : CatalanWord n) :
    2 * w.descents + w.levels ≤ n - 1 := by
  have := w.ascents_add_descents_add_levels hn; have := w.descents_le_ascents; omega

/-- Every Dyck word `p` of semilength `n ≥ 1` has `factorCount [D, D, U] p.1.toList ≤ (n - 1) / 2`.
-/
theorem factorCount_DDU_le_half {n : ℕ} (hn : 1 ≤ n) (p : {p : DyckWord // p.semilength = n}) :
    factorCount [D, D, U] p.1.toList ≤ (n - 1) / 2 := by
  let w := (catalanWordEquivDyck n).symm p
  have hp : catalanWordEquivDyck n w = p := Equiv.apply_symm_apply _ p
  have hddu : factorCount [D, D, U] p.1.toList = w.descents := by
    rw [← hp, w.descents_eq_factorCount_DDU]
  have hb := w.two_mul_descents_add_levels_le hn; omega

/-- Every Dyck word `p` of semilength `n ≥ 1` satisfies
`2 * factorCount [D, D, U] p.1.toList + factorCount [U, D, U] p.1.toList + 1 ≤ n`. -/
theorem two_mul_factorCount_DDU_add_UDU_add_one_le {n : ℕ} (hn : 1 ≤ n)
    (p : {p : DyckWord // p.semilength = n}) :
    2 * factorCount [D, D, U] p.1.toList + factorCount [U, D, U] p.1.toList + 1 ≤ n := by
  let w := (catalanWordEquivDyck n).symm p
  have hp : catalanWordEquivDyck n w = p := Equiv.apply_symm_apply _ p
  have hddu : factorCount [D, D, U] p.1.toList = w.descents := by
    rw [← hp, w.descents_eq_factorCount_DDU]
  have hudu : factorCount [U, D, U] p.1.toList = w.levels := by
    rw [← hp, w.levels_eq_factorCount_UDU]
  have hb := w.two_mul_descents_add_levels_le hn; omega

/-- Partition of `D_n` by the number `k` of `ddu` occurrences (`1 ≤ n`). -/
theorem catalan_eq_sum_card_dyckWithDDU {n : ℕ} (hn : 1 ≤ n) :
    catalan n = ∑ k ∈ Finset.range ((n - 1) / 2 + 1), Fintype.card (DyckWithDDU n k) := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan n, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : {p : DyckWord // p.semilength = n} ↦
      factorCount [D, D, U] p.1.toList) (t := Finset.range ((n - 1) / 2 + 1)) (fun p _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (factorCount_DDU_le_half hn p)))]
  exact Finset.sum_congr rfl fun k _ ↦ (Fintype.card_subtype _).symm

/-- Partition of `D_{n,k}` by the number `j` of `udu` occurrences (`2 * k + 1 ≤ n`). -/
theorem card_dyckWithDDU_eq_sum {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    Fintype.card (DyckWithDDU n k) =
      ∑ j ∈ Finset.range (n - 2 * k), Fintype.card (DyckWithDDUAndUDU n k j) := by
  rw [← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : DyckWithDDU n k ↦
      factorCount [U, D, U] p.1.1.toList) (t := Finset.range (n - 2 * k)) (fun p _ ↦ by
    have hb := two_mul_factorCount_DDU_add_UDU_add_one_le (by omega) p.1
    have hpk : factorCount [D, D, U] p.1.1.toList = k := p.2
    dsimp only; exact Finset.mem_range.mpr (by omega))]
  exact Finset.sum_congr rfl fun j _ ↦ (Fintype.card_subtype _).symm

/-! ### Weak and Positive Compositions (Stars and Bars) -/

/-- Equivalence identifying weak compositions `{y : Fin m → ℕ // ∑ i, y i = M}` with bounded
tuples `Fin m → Fin (M + 1)`. -/
def weakCompBoundedEquiv (m M : ℕ) :
    {y : Fin m → ℕ // ∑ i, y i = M} ≃ {y : Fin m → Fin (M + 1) // ∑ i, (y i).1 = M} where
  toFun y := ⟨fun i ↦ ⟨y.1 i, by
    have hi : y.1 i ≤ ∑ j : Fin m, y.1 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega⟩, y.2⟩
  invFun y := ⟨fun i ↦ (y.1 i).1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on weak compositions `{y : Fin m → ℕ // ∑ i, y i = M}`. -/
scoped instance instFintypeWeakComp (m M : ℕ) : Fintype {y : Fin m → ℕ // ∑ i, y i = M} :=
  Fintype.ofEquiv _ (weakCompBoundedEquiv m M).symm

/-- Computable `Fintype` instance on positive compositions. -/
scoped instance instFintypePosComp (m N : ℕ) :
    Fintype {z : Fin m → ℕ // (∀ i, 1 ≤ z i) ∧ ∑ i, z i = N} :=
  Fintype.ofEquiv {z : {z : Fin m → ℕ // ∑ i, z i = N} // ∀ i, 1 ≤ z.1 i}
    { toFun := fun z ↦ ⟨z.1.1, z.2, z.1.2⟩, invFun := fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2.1⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private theorem sum_range_choose_shift (M k : ℕ) :
    ∑ a ∈ Finset.range (M + 1), (M - a + k).choose k = (M + k + 1).choose (k + 1) := by
  have hrefl : ∑ a ∈ Finset.range (M + 1), (M - a + k).choose k =
      ∑ a ∈ Finset.range (M + 1), (a + k).choose k := by
    simpa [Nat.succ_sub_one] using Finset.sum_range_reflect (fun a ↦ (a + k).choose k) (M + 1)
  rw [hrefl]; clear hrefl; induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_right_comm M 1 k, Nat.choose_succ_succ (M + k + 1) k,
      Nat.add_comm]

private def weakCompZeroEquiv (M : ℕ) : {y : Fin 1 → ℕ // ∑ i, y i = M} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨fun _ ↦ M, by simp⟩
  left_inv y := Subtype.ext (funext fun i ↦ by fin_cases i; simpa using y.2.symm)
  right_inv _ := rfl

private def weakCompSuccEquiv (k M : ℕ) :
    {y : Fin (k + 2) → ℕ // ∑ i, y i = M} ≃
      Σ a : Fin (M + 1), {y' : Fin (k + 1) → ℕ // ∑ i, y' i = M - a.1} where
  toFun y := ⟨⟨y.1 0, by
    have h0 : y.1 0 ≤ ∑ i : Fin (k + 2), y.1 i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    omega⟩, ⟨fun i ↦ y.1 i.succ, by
    have hs := y.2; rw [Fin.sum_univ_succ] at hs
    change y.1 0 + ∑ i : Fin (k + 1), y.1 i.succ = M at hs
    change ∑ i : Fin (k + 1), y.1 i.succ = M - y.1 0; omega⟩⟩
  invFun s := ⟨Fin.cons s.1.1 s.2.1, by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    have ha := s.1.isLt; have hs := s.2.2; omega⟩
  left_inv y := Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  right_inv s := by
    rcases s with ⟨⟨a, _⟩, ⟨y', _⟩⟩
    exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Subtype.ext (funext fun _ ↦ rfl)))

/-- Number of weak compositions of `M` into `k + 1` nonnegative parts equals `(M + k).choose k`. -/
theorem card_weakComp (k M : ℕ) :
    Fintype.card {y : Fin (k + 1) → ℕ // ∑ i, y i = M} = (M + k).choose k := by
  induction k generalizing M with
  | zero => rw [Fintype.card_congr (weakCompZeroEquiv M)]; simp
  | succ k ih =>
    rw [Fintype.card_congr (weakCompSuccEquiv k M), Fintype.card_sigma]
    simp_rw [ih, Finset.sum_fin_eq_sum_range]
    have hsum : (∑ x ∈ Finset.range (M + 1),
        if h : x < M + 1 then (M - x + k).choose k else 0) =
        ∑ x ∈ Finset.range (M + 1), (M - x + k).choose k :=
      Finset.sum_congr rfl fun x hx ↦ dite_eq_left (Finset.mem_range.mp hx)
    rw [hsum, sum_range_choose_shift, Nat.add_assoc]

private def posCompEquivWeakComp {k N : ℕ} (hN : k + 1 ≤ N) :
    {z : Fin (k + 1) → ℕ // (∀ i, 1 ≤ z i) ∧ ∑ i, z i = N} ≃
      {y : Fin (k + 1) → ℕ // ∑ i, y i = N - (k + 1)} where
  toFun z := ⟨fun i ↦ z.1 i - 1, by
    have hz : ∑ i : Fin (k + 1), z.1 i = N := z.2.2
    have hsum : ∑ i : Fin (k + 1), (z.1 i - 1 + 1) = ∑ i : Fin (k + 1), z.1 i :=
      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (z.2.1 i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
      hz] at hsum
    dsimp only at hsum ⊢; omega⟩
  invFun y := ⟨fun i ↦ y.1 i + 1, fun i ↦ Nat.le_add_left 1 (y.1 i), by
    have hy : ∑ i : Fin (k + 1), y.1 i = N - (k + 1) := y.2
    dsimp only
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hy]
    exact Nat.sub_add_cancel hN⟩
  left_inv z := Subtype.ext (funext fun i ↦ Nat.sub_add_cancel (z.2.1 i))
  right_inv y := Subtype.ext (funext fun i ↦ Nat.add_sub_cancel (y.1 i) 1)

/-- Number of positive compositions of `N` into `k + 1` parts (`k + 1 ≤ N`). -/
theorem card_posComp {k N : ℕ} (hN : k + 1 ≤ N) :
    Fintype.card {z : Fin (k + 1) → ℕ // (∀ i, 1 ≤ z i) ∧ ∑ i, z i = N} = (N - 1).choose k := by
  rw [Fintype.card_congr (posCompEquivWeakComp hN), card_weakComp]; congr 1; omega

/-! ### Run-Sequence Representation of Dyck Paths -/

/-- Step list `U D^{r_0} U D^{r_1} …` associated to a run-length sequence `rs : List ℕ`. -/
def runSeqToSteps : List ℕ → List DyckStep
  | [] => []
  | r :: rs => U :: (List.replicate r D ++ runSeqToSteps rs)

/-- `runSeqToSteps` maps the empty run-length list to `[]`. -/
theorem runSeqToSteps_nil : runSeqToSteps [] = [] := rfl

/-- Recurrence for `runSeqToSteps` on `r :: rs`. -/
theorem runSeqToSteps_cons (r : ℕ) (rs : List ℕ) :
    runSeqToSteps (r :: rs) = U :: (List.replicate r D ++ runSeqToSteps rs) := rfl

/-- Concatenation law for `runSeqToSteps`. -/
theorem runSeqToSteps_append (rs₁ rs₂ : List ℕ) :
    runSeqToSteps (rs₁ ++ rs₂) = runSeqToSteps rs₁ ++ runSeqToSteps rs₂ := by
  induction rs₁ with | nil => rfl | cons r rs₁ ih => simp [runSeqToSteps, ih]

/-- Number of `U` steps in `runSeqToSteps rs` equals `rs.length`. -/
@[simp] theorem count_U_runSeqToSteps (rs : List ℕ) :
    (runSeqToSteps rs).count U = rs.length := by
  induction rs with | nil => rfl | cons r rs ih => simp [runSeqToSteps, List.count_replicate, ih]

private theorem replicate_D_append_U_inj {r₁ r₂ : ℕ} {t₁ t₂ : List DyckStep}
    (h : List.replicate r₁ D ++ U :: t₁ = List.replicate r₂ D ++ U :: t₂) :
    r₁ = r₂ ∧ t₁ = t₂ := by
  induction r₁ generalizing r₂ with
  | zero => cases r₂ with | zero => simpa using h | succ _ => simp [List.replicate_succ] at h
  | succ _ ih => cases r₂ with
    | zero => simp [List.replicate_succ] at h
    | succ _ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hr, ht⟩ := ih h; exact ⟨by omega, ht⟩

/-- Injectivity of `runSeqToSteps : List ℕ → List DyckStep`. -/
theorem runSeqToSteps_injective : Function.Injective runSeqToSteps := by
  intro rs₁; induction rs₁ with
  | nil => intro rs₂ h; cases rs₂ with | nil => rfl | cons _ _ =>
    have hc := congrArg (List.count U) h; simp at hc
  | cons r₁ rs₁ ih => intro rs₂ h; cases rs₂ with
    | nil => have hc := congrArg (List.count U) h; simp at hc
    | cons r₂ rs₂ =>
      rw [runSeqToSteps, runSeqToSteps, List.cons.injEq] at h
      rcases rs₁ with _ | ⟨r₁', rs₁'⟩ <;> rcases rs₂ with _ | ⟨r₂', rs₂'⟩
      · have h' := congrArg List.length h.2
        simp only [List.length_append, List.length_replicate] at h'
        exact congrArg (· :: []) (by omega)
      · have hc := congrArg (List.count U) h.2; simp [runSeqToSteps, List.count_replicate] at hc
      · have hc := congrArg (List.count U) h.2; simp [runSeqToSteps, List.count_replicate] at hc
      · obtain ⟨hr, hrs⟩ := replicate_D_append_U_inj h.2
        have hrs' : runSeqToSteps (r₁' :: rs₁') = runSeqToSteps (r₂' :: rs₂') := by
          simp only [runSeqToSteps, hrs]
        rw [hr, ih hrs']

private theorem catalanWordToSteps_eq_runSeqToSteps {n : ℕ} (w : CatalanWord n) :
    catalanWordToSteps w = runSeqToSteps (List.ofFn (downRunAfter w)) := by
  rw [catalanWordToSteps_def, List.ofFn_eq_map]
  induction List.finRange n with | nil => rfl | cons i is ih =>
    simp only [List.map_cons, List.flatten_cons, runSeqToSteps, List.cons_append, ih]

/-- Run-length sequences of length `n` whose step list is a Dyck list. -/
abbrev DyckRunSeq (n : ℕ) : Type :=
  {rs : List ℕ // rs.length = n ∧ IsDyckList (runSeqToSteps rs)}

/-- Bijection between Dyck words of semilength `n` and `DyckRunSeq n`. -/
def dyckEquivRunSeq (n : ℕ) : {p : DyckWord // p.semilength = n} ≃ DyckRunSeq n where
  toFun p := ⟨List.ofFn (downRunAfter ((catalanWordEquivDyck n).symm p)), List.length_ofFn, by
    rw [← catalanWordToSteps_eq_runSeqToSteps, ← toList_catalanWordEquivDyck,
      Equiv.apply_symm_apply]
    exact isDyckList_toList p.1⟩
  invFun rs := ⟨⟨runSeqToSteps rs.1,
    by have h := ((isDyckList_def _).mp rs.2.2).1; rw [dyckHeight_def] at h; omega,
    fun i ↦ by have h := ((isDyckList_def _).mp rs.2.2).2 i; rw [dyckHeight_def] at h; omega⟩,
    by change (runSeqToSteps rs.1).count U = n; rw [count_U_runSeqToSteps, rs.2.1]⟩
  left_inv p := by
    apply Subtype.ext; apply DyckWord.ext
    change runSeqToSteps (List.ofFn (downRunAfter ((catalanWordEquivDyck n).symm p))) = p.1.toList
    rw [← catalanWordToSteps_eq_runSeqToSteps, ← toList_catalanWordEquivDyck,
      Equiv.apply_symm_apply]
  right_inv rs := by
    apply Subtype.ext; apply runSeqToSteps_injective
    change runSeqToSteps (List.ofFn (downRunAfter ((catalanWordEquivDyck n).symm
      ⟨⟨runSeqToSteps rs.1, _, _⟩, _⟩))) = runSeqToSteps rs.1
    rw [← catalanWordToSteps_eq_runSeqToSteps, ← toList_catalanWordEquivDyck,
      Equiv.apply_symm_apply]

private theorem runSeqToSteps_dyckEquivRunSeq {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    runSeqToSteps (dyckEquivRunSeq n p).1 = p.1.toList := by
  change runSeqToSteps (List.ofFn (downRunAfter ((catalanWordEquivDyck n).symm p))) = p.1.toList
  rw [← catalanWordToSteps_eq_runSeqToSteps, ← toList_catalanWordEquivDyck, Equiv.apply_symm_apply]

private theorem factorCount_U_cons_replicate_D (τ m : List DyckStep) (r : ℕ) :
    factorCount (U :: τ) (List.replicate r D ++ m) = factorCount (U :: τ) m := by
  induction r with | zero => rfl | succ _ ih =>
    rw [List.replicate_succ, List.cons_append, factorCount_cons, ih]; simp

private theorem replicate_D_append_U_prefix_iff (c r : ℕ) (rs : List ℕ) :
    List.replicate c D ++ [U] <+: List.replicate r D ++ runSeqToSteps rs ↔ c = r ∧ rs ≠ [] := by
  induction c generalizing r with
  | zero => cases r with | zero => cases rs <;> simp [runSeqToSteps] | succ _ =>
    simp [List.replicate_succ]
  | succ _ ih => cases r with
    | zero => cases rs <;> simp [runSeqToSteps, List.replicate_succ]
    | succ _ => simp [List.replicate_succ, ih]

private theorem factorCount_DDU_runSeqToSteps (rs : List ℕ) :
    factorCount [D, D, U] (runSeqToSteps rs) =
      #{i : Fin rs.length | 2 ≤ rs[i.1] ∧ i.1 + 1 < rs.length} := by
  induction rs with
  | nil => simp [runSeqToSteps]
  | cons r rs ih =>
    have hstep (t : ℕ) : factorCount [D, D, U] (List.replicate t D ++ runSeqToSteps rs) =
        (if 2 ≤ t ∧ rs ≠ [] then 1 else 0) + factorCount [D, D, U] (runSeqToSteps rs) := by
      induction t with
      | zero => cases rs with | nil => simp [runSeqToSteps] | cons _ _ =>
        rw [List.replicate_zero, List.nil_append, runSeqToSteps, factorCount_cons]; simp
      | succ t iht =>
        rw [List.replicate_succ, List.cons_append, factorCount_cons, iht]
        have hp : ([D, D, U] <+: D :: (List.replicate t D ++ runSeqToSteps rs)) ↔
            t = 1 ∧ rs ≠ [] := by
          simpa [List.replicate_succ, eq_comm] using replicate_D_append_U_prefix_iff 2 (t + 1) rs
        rw [if_congr hp rfl rfl]; by_cases hne : rs = []
        · simp [hne]
        · by_cases ht1 : t = 1
          · subst ht1; simp [hne]
          · have : (2 ≤ t + 1) ↔ (2 ≤ t) := by omega
            simp [hne, ht1, this]
    rw [runSeqToSteps, factorCount_cons, hstep, ih]
    simp only [List.cons_prefix_cons, reduceCtorEq, false_and, ↓reduceIte, zero_add]
    rw [Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (rs.length + 1),
      if 2 ≤ (r :: rs)[i.1] ∧ i.1 + 1 < rs.length + 1 then 1 else 0
    rw [Fin.sum_univ_succ]; simp [Fin.val_succ, List.length_pos_iff_ne_nil]

private theorem factorCount_UDU_runSeqToSteps (rs : List ℕ) :
    factorCount [U, D, U] (runSeqToSteps rs) =
      #{i : Fin rs.length | rs[i.1] = 1 ∧ i.1 + 1 < rs.length} := by
  induction rs with
  | nil => simp [runSeqToSteps]
  | cons r rs ih =>
    rw [runSeqToSteps, factorCount_cons, factorCount_U_cons_replicate_D, ih]
    have hp : ([U, D, U] <+: U :: (List.replicate r D ++ runSeqToSteps rs)) ↔ r = 1 ∧ rs ≠ [] := by
      simpa [List.replicate_succ, eq_comm] using replicate_D_append_U_prefix_iff 1 r rs
    rw [if_congr hp rfl rfl, Finset.card_filter, Finset.card_filter]
    change _ = ∑ i : Fin (rs.length + 1),
      if (r :: rs)[i.1] = 1 ∧ i.1 + 1 < rs.length + 1 then 1 else 0
    rw [Fin.sum_univ_succ]; simp [Fin.val_succ, List.length_pos_iff_ne_nil]

/-- In a nonempty run-length sequence whose step list is a Dyck list, the last run is `≥ 1`. -/
theorem one_le_getLast_of_isDyckList_runSeqToSteps {rs : List ℕ} (hne : rs ≠ [])
    (hdy : IsDyckList (runSeqToSteps rs)) : 1 ≤ rs.getLast hne := by
  have hsplit : rs.dropLast ++ [rs.getLast hne] = rs := List.dropLast_append_getLast hne
  by_contra hlt; have hzero : rs.getLast hne = 0 := by omega
  have hsteps : runSeqToSteps rs = runSeqToSteps rs.dropLast ++ [U] := by
    conv_lhs => rw [← hsplit, runSeqToSteps_append, hzero]
    rfl
  have htot := ((isDyckList_def _).mp hdy).1
  have hpre := ((isDyckList_def _).mp hdy).2 (runSeqToSteps rs.dropLast).length
  rw [hsteps, dyckHeight_append, show dyckHeight [U] = 1 from rfl] at htot
  rw [hsteps, List.take_left] at hpre; omega

private theorem sum_fin_length_append_singleton (xs : List ℕ) (x : ℕ) (f : ℕ → ℕ) :
    (∑ i : Fin (xs ++ [x]).length, f i.1) = (∑ i : Fin xs.length, f i.1) + f xs.length := by
  induction xs generalizing f with
  | nil => simp
  | cons y ys ih =>
    simp only [List.cons_append, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
    rw [ih (fun k ↦ f (k + 1))]; omega

private theorem countP_eq_sum_fin (xs : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    xs.countP (fun x ↦ decide (P x)) = ∑ i : Fin xs.length, if P xs[i.1] then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.countP_cons,
      show (∑ i : Fin (y :: ys).length, if P (y :: ys)[i.1] then 1 else 0) =
        ∑ i : Fin (ys.length + 1), if P (y :: ys)[i.1] then 1 else 0 from rfl,
      Fin.sum_univ_succ, ih]
    by_cases hy : P y <;> simp [hy, Nat.add_comm]

/-- Counts entries of `rs.dropLast` satisfying `P` as a filter cardinality over `Fin rs.length`. -/
theorem countP_eq_card_filter_lt_sub_one (rs : List ℕ) (P : ℕ → Prop) [DecidablePred P] :
    rs.dropLast.countP (fun x ↦ decide (P x)) =
      #{i : Fin rs.length | P rs[i.1] ∧ i.1 + 1 < rs.length} := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    have hsplit := sum_fin_length_append_singleton xs x
      (fun j ↦ if h : j < (xs ++ [x]).length then
        if P ((xs ++ [x])[j]'h) ∧ j + 1 < (xs ++ [x]).length then 1 else 0 else 0)
    have hL : (∑ i : Fin (xs ++ [x]).length,
        if h : i.1 < (xs ++ [x]).length then
          if P ((xs ++ [x])[i.1]'h) ∧ i.1 + 1 < (xs ++ [x]).length then 1 else 0 else 0) =
        ∑ i : Fin (xs ++ [x]).length,
          if P (xs ++ [x])[i.1] ∧ i.1 + 1 < (xs ++ [x]).length then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ dite_eq_left i.isLt
    rw [hL] at hsplit
    rw [List.dropLast_concat, Finset.card_filter, hsplit]
    simp only [List.length_append, List.length_singleton, lt_add_iff_pos_right, Nat.zero_lt_one,
      ↓reduceDIte, lt_self_iff_false, and_false, ↓reduceIte, add_zero]
    have hsum : (∑ i : Fin xs.length,
        if h : i.1 < xs.length + 1 then
          if P ((xs ++ [x])[i.1]'(by simp)) ∧ i.1 + 1 < xs.length + 1 then 1 else 0
        else 0) =
        ∑ i : Fin xs.length, if P xs[i.1] then 1 else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [dite_eq_left (Nat.lt_succ_of_lt i.isLt), List.getElem_append_left i.isLt]
        simp [Nat.succ_lt_succ i.isLt]
    rw [hsum, countP_eq_sum_fin]

/-- Relates `List.count a l` to `List.countP` with `fun x ↦ decide (x = a)`. -/
theorem count_eq_countP_eq (l : List ℕ) (a : ℕ) :
    l.count a = l.countP (fun x ↦ decide (x = a)) := by
  induction l with | nil => rfl | cons x xs ih =>
    simp only [List.count_cons, List.countP_cons, ih, beq_iff_eq, decide_eq_true_eq]

/-- Sum of `List.ofFn f` equals `∑ i : Fin m, f i`. -/
theorem sum_ofFn_nat {m : ℕ} (f : Fin m → ℕ) : (List.ofFn f).sum = ∑ i : Fin m, f i := by
  induction m with | zero => simp | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- Equivalence lifting `DyckWithDDUAndUDU m k c` to run-sequence constraints. -/
def dyckWithDDUAndUDUEquivRunSeq (m k c : ℕ) :
    DyckWithDDUAndUDU m k c ≃
      {rs : DyckRunSeq m //
        #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
        #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = c} where
  toFun p := ⟨dyckEquivRunSeq m p.1.1,
    by rw [← factorCount_DDU_runSeqToSteps, runSeqToSteps_dyckEquivRunSeq]; exact p.1.2,
    by rw [← factorCount_UDU_runSeqToSteps, runSeqToSteps_dyckEquivRunSeq]; exact p.2⟩
  invFun rs := ⟨⟨(dyckEquivRunSeq m).symm rs.1,
    by change factorCount [D, D, U] (runSeqToSteps rs.1) = k
       rw [factorCount_DDU_runSeqToSteps]; exact rs.2.1⟩,
    by change factorCount [U, D, U] (runSeqToSteps rs.1) = c
       rw [factorCount_UDU_runSeqToSteps]; exact rs.2.2⟩
  left_inv p := Subtype.ext (Subtype.ext ((dyckEquivRunSeq m).left_inv p.1.1))
  right_inv rs := Subtype.ext ((dyckEquivRunSeq m).right_inv rs.1)

/-! ### Peak-Block Factorization and Raney's Cycle Lemma -/

/-- A single peak block `u^{a + 1} d^{b + 1}`. -/
def peakBlock (a b : ℕ) : List DyckStep :=
  List.replicate (a + 1) U ++ List.replicate (b + 1) D

/-- Concatenation of `k + 1` peak blocks `u^{a_i + 1} d^{b_i + 1}` for `a, b : Fin (k + 1) → ℕ`. -/
def peakBlocksToSteps {k : ℕ} (a b : Fin (k + 1) → ℕ) : List DyckStep :=
  ((List.finRange (k + 1)).map fun i ↦ peakBlock (a i) (b i)).flatten

/-- Admissible peak-block lengths `((a_0, b_0), …, (a_k, b_k))` characterizing `D_{n,k,0}`. -/
abbrev ValidAB (n k : ℕ) : Type :=
  {ab : (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) //
    (∀ i : Fin k, 1 ≤ ab.2 i.castSucc) ∧
    (∀ j : Fin (k + 1), finPrefixSum ab.2 j ≤ finPrefixSum ab.1 j) ∧
    ∑ i : Fin (k + 1), ab.1 i = n - k - 1 ∧ ∑ i : Fin (k + 1), ab.2 i = n - k - 1}

/-- Reversed pair vector `((u_0, v_0), …, (u_k, v_k))` (`u_i = a_{k-i}`, `v_i = b_{k-i}`). -/
abbrev ValidUV (n k : ℕ) : Type :=
  {uv : (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) //
    (∀ i : Fin k, 1 ≤ uv.2 i.succ) ∧
    (∀ j : Fin (k + 1), finPrefixSum uv.1 j ≤ finPrefixSum uv.2 j) ∧
    ∑ i : Fin (k + 1), uv.1 i = n - k - 1 ∧ ∑ i : Fin (k + 1), uv.2 i = n - k - 1}

/-- Slot pairs `((y_0, z_0), …, (y_k, z_k))` on which Raney's cycle lemma acts. -/
abbrev SlotPair (n k : ℕ) : Type :=
  {yz : (Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) //
    (∀ i : Fin (k + 1), 1 ≤ yz.2 i) ∧
    ∑ i : Fin (k + 1), yz.1 i = n - k - 1 ∧ ∑ i : Fin (k + 1), yz.2 i = n - k}

/-- Product decomposition of `SlotPair n k` into weak `u`-slots and positive `d`-slots. -/
def slotPairEquivProd (n k : ℕ) :
    SlotPair n k ≃
      {y : Fin (k + 1) → ℕ // ∑ i, y i = n - k - 1} ×
        {z : Fin (k + 1) → ℕ // (∀ i, 1 ≤ z i) ∧ ∑ i, z i = n - k} where
  toFun s := (⟨s.1.1, s.2.2.1⟩, ⟨s.1.2, s.2.1, s.2.2.2⟩)
  invFun p := ⟨(p.1.1, p.2.1), p.2.2.1, p.1.2, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `SlotPair n k`. -/
scoped instance instFintypeSlotPair (n k : ℕ) : Fintype (SlotPair n k) :=
  Fintype.ofEquiv _ (slotPairEquivProd n k).symm

/-- Reconstructs a run-length list from peak-block run pairs `(a_i, b_i)`. -/
def zeroBlocksToList : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b) :: ps => List.replicate a 0 ++ (b + 1) :: zeroBlocksToList ps

/-- Splits a run-length list at positive entries into peak-block run pairs `(a_i, b_i)`. -/
def parseZeroBlocks : List ℕ → List (ℕ × ℕ)
  | [] => []
  | 0 :: rs => match parseZeroBlocks rs with | [] => [] | (a, b) :: ps => (a + 1, b) :: ps
  | (b + 1) :: rs => (0, b) :: parseZeroBlocks rs

/-- Left inverse identity `parseZeroBlocks (zeroBlocksToList ps) = ps`. -/
theorem parseZeroBlocks_zeroBlocksToList (ps : List (ℕ × ℕ)) :
    parseZeroBlocks (zeroBlocksToList ps) = ps := by
  induction ps with | nil => rfl | cons p ps ih =>
    rcases p with ⟨a, b⟩; induction a with
    | zero => simp [zeroBlocksToList, parseZeroBlocks, ih]
    | succ a iha =>
      simp only [zeroBlocksToList, List.replicate_succ, List.cons_append, parseZeroBlocks] at iha ⊢
      rw [iha]

/-- Right inverse identity `zeroBlocksToList (parseZeroBlocks rs) = rs` when the last entry of
any nonempty `rs` is at least `1`. -/
theorem zeroBlocksToList_parseZeroBlocks {rs : List ℕ}
    (hlast : ∀ h : rs ≠ [], 1 ≤ rs.getLast h) : zeroBlocksToList (parseZeroBlocks rs) = rs := by
  induction rs with | nil => rfl | cons r rs ih =>
    have hlast' : ∀ h : rs ≠ [], 1 ≤ rs.getLast h := fun h ↦ by
      have h1 := hlast (List.cons_ne_nil r rs); rwa [List.getLast_cons h] at h1
    cases r with
    | zero =>
      have hne : rs ≠ [] := by rintro rfl; have := hlast (List.cons_ne_nil 0 []); simp at this
      have hrec := ih hlast'; simp only [parseZeroBlocks]
      cases hp : parseZeroBlocks rs with
      | nil => rw [hp] at hrec; simp only [zeroBlocksToList] at hrec; exact absurd hrec.symm hne
      | cons p ps =>
        rcases p with ⟨a, b⟩; rw [hp] at hrec
        simp only [zeroBlocksToList, List.replicate_succ, List.cons_append] at hrec ⊢
        exact congrArg (0 :: ·) hrec
    | succ b => simp [parseZeroBlocks, zeroBlocksToList, ih hlast']

/-- Number of peak-block pairs extracted by `parseZeroBlocks rs` equals the count of entries
`≥ 1` in `rs`. -/
theorem length_parseZeroBlocks {rs : List ℕ}
    (hlast : ∀ h : rs ≠ [], 1 ≤ rs.getLast h) :
    (parseZeroBlocks rs).length = rs.countP (fun x ↦ decide (1 ≤ x)) := by
  induction rs with | nil => rfl | cons r rs ih =>
    have hlast' : ∀ h : rs ≠ [], 1 ≤ rs.getLast h := fun h ↦ by
      have h1 := hlast (List.cons_ne_nil r rs); rwa [List.getLast_cons h] at h1
    cases r with
    | zero =>
      have hne : rs ≠ [] := by rintro rfl; have := hlast (List.cons_ne_nil 0 []); simp at this
      have hrec := zeroBlocksToList_parseZeroBlocks hlast'
      simp only [parseZeroBlocks, List.countP_cons, Nat.not_le_of_gt Nat.zero_lt_one,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hp : parseZeroBlocks rs with
      | nil => rw [hp] at hrec; simp only [zeroBlocksToList] at hrec; exact absurd hrec.symm hne
      | cons p ps => rcases p with ⟨a, b⟩; have hlen := ih hlast'; rw [hp] at hlen; exact hlen
    | succ b => simp [parseZeroBlocks, ih hlast']

/-- Compatibility of `runSeqToSteps` and `zeroBlocksToList` with `peakBlock` concatenation. -/
theorem runSeqToSteps_zeroBlocksToList (ps : List (ℕ × ℕ)) :
    runSeqToSteps (zeroBlocksToList ps) = (ps.map fun p ↦ peakBlock p.1 p.2).flatten := by
  induction ps with | nil => rfl | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have ha (m : ℕ) : runSeqToSteps (List.replicate m 0 ++ (b + 1) :: zeroBlocksToList ps) =
        peakBlock m b ++ runSeqToSteps (zeroBlocksToList ps) := by
      induction m with | zero => rfl | succ m ihm =>
        simp only [List.replicate_succ, List.cons_append, runSeqToSteps, List.replicate_zero,
          List.nil_append, ihm, peakBlock]
    simpa [zeroBlocksToList, ih] using ha a

/-- Length of `zeroBlocksToList ps` equals `(ps.map Prod.fst).sum + ps.length`. -/
theorem length_zeroBlocksToList (ps : List (ℕ × ℕ)) :
    (zeroBlocksToList ps).length = (ps.map Prod.fst).sum + ps.length := by
  induction ps with | nil => rfl | cons p ps ih =>
    rcases p with ⟨a, b⟩; simp [zeroBlocksToList, ih]; omega

/-- Counting entries satisfying `P` (with `¬ P 0`) in `(zeroBlocksToList ps).dropLast`. -/
theorem countP_dropLast_zeroBlocksToList :
    ∀ (ps : List (ℕ × ℕ)) (P : ℕ → Prop) [DecidablePred P], ¬ P 0 →
      (zeroBlocksToList ps).dropLast.countP (fun x ↦ decide (P x)) =
        ps.dropLast.countP (fun p ↦ decide (P (p.2 + 1)))
  | [], _, _, _ => rfl
  | [(a, b)], P, _, hP0 => by
    have ha (m : ℕ) :
        (List.replicate m 0 ++ [b + 1]).dropLast.countP (fun x ↦ decide (P x)) = 0 := by
      induction m with | zero => simp | succ m ihm =>
        rw [List.replicate_succ, List.cons_append, List.dropLast_cons_of_ne_nil (by simp),
          List.countP_cons, decide_eq_false hP0]; simpa using ihm
    simpa [zeroBlocksToList] using ha a
  | (a, b) :: q :: ps, P, _, hP0 => by
    have hne : zeroBlocksToList (q :: ps) ≠ [] := by
      rcases q with ⟨c, d⟩; induction c <;> simp [zeroBlocksToList]
    have ha (m : ℕ) :
        (List.replicate m 0 ++ (b + 1) :: zeroBlocksToList (q :: ps)).dropLast =
          List.replicate m 0 ++ (b + 1) :: (zeroBlocksToList (q :: ps)).dropLast := by
      induction m with | zero => simp [List.dropLast_cons_of_ne_nil hne] | succ m ihm =>
        rw [List.replicate_succ, List.cons_append, List.dropLast_cons_of_ne_nil (by simp), ihm]; rfl
    rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil q ps), List.countP_cons,
      show zeroBlocksToList ((a, b) :: q :: ps) =
        List.replicate a 0 ++ (b + 1) :: zeroBlocksToList (q :: ps) from rfl,
      ha a, List.countP_append, List.countP_replicate, List.countP_cons,
      countP_dropLast_zeroBlocksToList (q :: ps) P hP0]
    simp only [decide_eq_false hP0, Bool.false_eq_true, ↓reduceIte, zero_add]

private theorem negDownCount_peakBlock {h₀ : ℤ} {a b : ℕ}
    (hh : 0 ≤ h₀ + (a : ℤ) - (b : ℤ)) : negDownCount h₀ (peakBlock a b) = 0 := by
  have hU (m : ℕ) (h : ℤ) :
      negDownCount h (List.replicate m U) = 0 ∧ dyckHeight (List.replicate m U) = (m : ℤ) := by
    induction m generalizing h with | zero => simp | succ m ih =>
      rw [List.replicate_succ, negDownCount_cons_U, dyckHeight_cons_U, (ih (h + 1)).1,
        (ih (h + 1)).2]; exact ⟨rfl, by omega⟩
  have hD (m : ℕ) (h : ℤ) (hm : (m : ℤ) ≤ h) : negDownCount h (List.replicate m D) = 0 := by
    induction m generalizing h with | zero => simp | succ m ih =>
      rw [List.replicate_succ, negDownCount_cons_D, ite_eq_right_iff.mpr (by omega), zero_add]
      exact ih (h - 1) (by omega)
  rw [peakBlock, negDownCount_append, (hU (a + 1) h₀).1, (hU (a + 1) h₀).2, zero_add]
  exact hD (b + 1) (h₀ + ↑(a + 1)) (by omega)

private theorem dyckHeight_peakBlock (a b : ℕ) :
    dyckHeight (peakBlock a b) = (a : ℤ) - (b : ℤ) := by
  rw [peakBlock, dyckHeight_append, dyckHeight_def, dyckHeight_def]
  simp only [List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte]; omega

/-- Characterization of when `peakBlocksToSteps a b` is a Dyck list. -/
theorem isDyckList_peakBlocksToSteps_iff {k : ℕ} (a b : Fin (k + 1) → ℕ) :
    IsDyckList (peakBlocksToSteps a b) ↔
      (∀ j : Fin (k + 1), finPrefixSum b j ≤ finPrefixSum a j) ∧
        ∑ i : Fin (k + 1), a i = ∑ i : Fin (k + 1), b i := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k + 1),
      let l := ((List.finRange (k + 1)).take m |>.map fun i ↦ peakBlock (a i) (b i)).flatten
      dyckHeight l = (∑ i : Fin (k + 1) with i.1 < m, (a i : ℤ)) -
        (∑ i : Fin (k + 1) with i.1 < m, (b i : ℤ)) ∧
      (negDownCount 0 l = 0 ↔
        ∀ (j : Fin (k + 1)), j.1 < m → finPrefixSum b j ≤ finPrefixSum a j) := by
    intro m; induction m with
    | zero => intro _; simp [finPrefixSum_def]
    | succ m ih =>
      intro hm; obtain ⟨ihH, ihN⟩ := ih (by omega); let idx : Fin (k + 1) := ⟨m, hm⟩
      have htake : (List.finRange (k + 1)).take (m + 1) =
          (List.finRange (k + 1)).take m ++ [idx] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
        congr 2; ext; simp [idx]
      have hflt : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < m + 1) =
          insert idx (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnotMem : idx ∉ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < m) := by simp [idx]
      have hsumA : (∑ i : Fin (k + 1) with i.1 < m + 1, (a i : ℤ)) =
          (a idx : ℤ) + ∑ i : Fin (k + 1) with i.1 < m, (a i : ℤ) := by
        rw [hflt, Finset.sum_insert hnotMem]
      have hsumB : (∑ i : Fin (k + 1) with i.1 < m + 1, (b i : ℤ)) =
          (b idx : ℤ) + ∑ i : Fin (k + 1) with i.1 < m, (b i : ℤ) := by
        rw [hflt, Finset.sum_insert hnotMem]
      have hpreA : finPrefixSum a idx = ∑ i : Fin (k + 1) with i.1 < m + 1, a i := by
        rw [finPrefixSum_def]; congr 1
      have hpreB : finPrefixSum b idx = ∑ i : Fin (k + 1) with i.1 < m + 1, b i := by
        rw [finPrefixSum_def]; congr 1
      dsimp only
      rw [htake, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton,
        dyckHeight_append, negDownCount_append, ihH, dyckHeight_peakBlock, hsumA, hsumB]
      refine ⟨by omega, ⟨fun h0 j hj ↦ ?_, fun hall ↦ ?_⟩⟩
      · have hparts := Nat.eq_zero_of_add_eq_zero h0
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (ihN.mp hparts.1) j hlt
        · have hjidx : j = idx := Fin.ext heq; subst hjidx
          have hneg0 : negDownCount 0 (((List.finRange (k + 1)).take m |>.map
              fun i ↦ peakBlock (a i) (b i)).flatten ++ peakBlock (a idx) (b idx)) = 0 := by
            rw [negDownCount_append, ihH]; exact h0
          have hlast_pos : 0 ≤ dyckHeight (((List.finRange (k + 1)).take m |>.map
              fun i ↦ peakBlock (a i) (b i)).flatten ++ peakBlock (a idx) (b idx)) := by
            have h := ((negDownCount_eq_zero_iff_of_nonneg le_rfl _).mp hneg0)
              (((List.finRange (k + 1)).take m |>.map
                fun i ↦ peakBlock (a i) (b i)).flatten ++ peakBlock (a idx) (b idx)).length
            rwa [List.take_length, zero_add] at h
          rw [dyckHeight_append, ihH, dyckHeight_peakBlock] at hlast_pos
          have hle_int : (∑ i : Fin (k + 1) with i.1 < m + 1, (b i : ℤ)) ≤
              ∑ i : Fin (k + 1) with i.1 < m + 1, (a i : ℤ) := by omega
          rw [← Nat.cast_sum, ← Nat.cast_sum] at hle_int
          rw [hpreA, hpreB]
          exact Nat.cast_le.mp hle_int
      · rw [ihN.mpr (fun j hj ↦ hall j (by omega)), zero_add]; apply negDownCount_peakBlock
        have hidx := hall idx (Nat.lt_succ_self m); rw [hpreA, hpreB] at hidx
        have hca : ((∑ i : Fin (k + 1) with i.1 < m + 1, a i : ℕ) : ℤ) =
            ∑ i : Fin (k + 1) with i.1 < m + 1, (a i : ℤ) := Nat.cast_sum _ _
        have hcb : ((∑ i : Fin (k + 1) with i.1 < m + 1, b i : ℕ) : ℤ) =
            ∑ i : Fin (k + 1) with i.1 < m + 1, (b i : ℤ) := Nat.cast_sum _ _
        omega
  obtain ⟨hH, hN⟩ := hprefix (k + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at hH hN
  have hflt_all : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < k + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  rw [hflt_all, ← Nat.cast_sum, ← Nat.cast_sum] at hH; rw [isDyckList_iff_negDownCount_eq_zero]
  change dyckHeight (peakBlocksToSteps a b) =
    ((∑ i : Fin (k + 1), a i : ℕ) : ℤ) - ((∑ i : Fin (k + 1), b i : ℕ) : ℤ) at hH
  change (negDownCount 0 (peakBlocksToSteps a b) = 0 ↔
    ∀ j : Fin (k + 1), j.1 < k + 1 → finPrefixSum b j ≤ finPrefixSum a j) at hN
  rw [hH, hN]
  exact ⟨fun ⟨heq, hall⟩ ↦ ⟨fun j ↦ hall j j.isLt, by omega⟩,
    fun ⟨hall, heq⟩ ↦ ⟨by omega, fun j _ ↦ hall j⟩⟩

/-- A run-length sequence in `D_{n,k,0}` parses into exactly `k + 1` peak blocks. -/
theorem parseZeroBlocks_length_of_ddu_udu {k : ℕ} {rs : List ℕ} (hne : rs ≠ [])
    (hdy : IsDyckList (runSeqToSteps rs))
    (hddu : #{i : Fin rs.length | 2 ≤ rs[i.1] ∧ i.1 + 1 < rs.length} = k)
    (hudu : #{i : Fin rs.length | rs[i.1] = 1 ∧ i.1 + 1 < rs.length} = 0) :
    (parseZeroBlocks rs).length = k + 1 := by
  have hlast : ∀ h : rs ≠ [], 1 ≤ rs.getLast h :=
    fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h hdy
  rw [← countP_eq_card_filter_lt_sub_one rs (fun x ↦ 2 ≤ x)] at hddu
  rw [← countP_eq_card_filter_lt_sub_one rs (fun x ↦ x = 1)] at hudu
  have hcnt1 : rs.countP (fun x ↦ decide (1 ≤ x)) =
      rs.dropLast.countP (fun x ↦ decide (1 ≤ x)) + 1 := by
    have hsp := List.dropLast_append_getLast hne
    conv_lhs => rw [← hsp, List.countP_append]; simp [hlast hne]
  have hcongr : rs.dropLast.countP (fun x ↦ decide (1 ≤ x)) =
      rs.dropLast.countP (fun x ↦ decide (2 ≤ x)) :=
    List.countP_congr fun x hx ↦ by
      have hne1 : x ≠ 1 := by
        rintro rfl
        have hpos := (List.countP_pos_iff (p := fun y ↦ decide (y = 1))).mpr ⟨1, hx, by decide⟩
        omega
      simp only [decide_eq_true_eq]; omega
  rw [length_parseZeroBlocks hlast, hcnt1, hcongr, hddu]

/-- Forward map from `D_{n,k,0}` run sequences to `ValidAB n k`. -/
def runSeqToValidAB {n k : ℕ} (hk : 2 * k + 1 ≤ n)
    (rs : {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = 0}) :
    ValidAB n k :=
  have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
  have hlast : ∀ h : rs.1.1 ≠ [], 1 ≤ rs.1.1.getLast h :=
    fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h rs.1.2.2
  have hplen : (parseZeroBlocks rs.1.1).length = k + 1 :=
    parseZeroBlocks_length_of_ddu_udu hne rs.1.2.2 rs.2.1 rs.2.2
  let a : Fin (k + 1) → ℕ := fun i ↦ ((parseZeroBlocks rs.1.1)[i.1]'(by omega)).1
  let b : Fin (k + 1) → ℕ := fun i ↦ ((parseZeroBlocks rs.1.1)[i.1]'(by omega)).2
  have hround : zeroBlocksToList (parseZeroBlocks rs.1.1) = rs.1.1 :=
    zeroBlocksToList_parseZeroBlocks hlast
  have hps_eq : List.ofFn (fun i : Fin (k + 1) ↦ (a i, b i)) = parseZeroBlocks rs.1.1 :=
    List.ext_getElem (by simp [hplen]) fun i _ _ ↦ by simp only [List.getElem_ofFn, a, b]
  have hsteps : peakBlocksToSteps a b = runSeqToSteps rs.1.1 := by
    rw [← hround, runSeqToSteps_zeroBlocksToList, ← hps_eq, peakBlocksToSteps, List.ofFn_eq_map,
      List.map_map]; rfl
  have hdy_ab := (isDyckList_peakBlocksToSteps_iff a b).mp (hsteps ▸ rs.1.2.2)
  have hfst : ((parseZeroBlocks rs.1.1).map Prod.fst).sum = ∑ i : Fin (k + 1), a i := by
    rw [← hps_eq, show (List.ofFn fun i ↦ (a i, b i)).map Prod.fst = List.ofFn a by
      simp [List.ofFn_eq_map, Function.comp_def], sum_ofFn_nat]
  have hlen_n : n = (∑ i : Fin (k + 1), a i) + (k + 1) := by
    have hl := length_zeroBlocksToList (parseZeroBlocks rs.1.1)
    rw [hround, rs.1.2.1, hfst, hplen] at hl; exact hl
  have hsum_eq := hdy_ab.2
  ⟨(a, b), fun i ↦ by
    have hddu := rs.2.1; rw [← countP_eq_card_filter_lt_sub_one rs.1.1 (fun x ↦ 2 ≤ x)] at hddu
    rw [← hround, countP_dropLast_zeroBlocksToList _ (fun x ↦ 2 ≤ x) (by decide)] at hddu
    have hcnt_all : (parseZeroBlocks rs.1.1).dropLast.countP (fun p ↦ decide (2 ≤ p.2 + 1)) =
        (parseZeroBlocks rs.1.1).dropLast.length := by
      rw [hddu, List.length_dropLast, hplen]; omega
    have hmem : (parseZeroBlocks rs.1.1)[i.1]'(by omega) ∈ (parseZeroBlocks rs.1.1).dropLast := by
      rw [List.dropLast_eq_take, List.mem_iff_getElem]; exact ⟨i.1, by simp [hplen], by simp⟩
    have hp := (List.countP_eq_length.mp hcnt_all) _ hmem
    simp only [decide_eq_true_eq] at hp
    have hi := i.isLt; dsimp [b] at hp ⊢; omega,
   hdy_ab.1, by dsimp only; omega, by dsimp only; omega⟩

/-- Inverse map from `ValidAB n k` to `D_{n,k,0}` run sequences. -/
def validABToRunSeq {n k : ℕ} (hk : 2 * k + 1 ≤ n) (ab : ValidAB n k) :
    {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = 0} :=
  let ps := List.ofFn (fun i : Fin (k + 1) ↦ (ab.1.1 i, ab.1.2 i))
  have hpsl : ps.length = k + 1 := List.length_ofFn
  have hsteps : runSeqToSteps (zeroBlocksToList ps) = peakBlocksToSteps ab.1.1 ab.1.2 := by
    rw [runSeqToSteps_zeroBlocksToList, peakBlocksToSteps]; congr 1
    dsimp only [ps]; rw [List.ofFn_eq_map, List.map_map]; rfl
  have hfst : (ps.map Prod.fst).sum = ∑ i : Fin (k + 1), ab.1.1 i := by
    rw [show ps.map Prod.fst = List.ofFn ab.1.1 by
      simp [ps, List.ofFn_eq_map, Function.comp_def], sum_ofFn_nat]
  have hdrop_all : ∀ p ∈ ps.dropLast, 1 ≤ p.2 := by
    intro p hp; rw [List.dropLast_eq_take, List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hilt : i < k := by rw [List.length_take, hpsl] at hi; omega
    have hget : (ps.take (ps.length - 1))[i] =
        (ab.1.1 ⟨i, by omega⟩, ab.1.2 ⟨i, by omega⟩) := by
      rw [List.getElem_take]; simp only [ps, List.getElem_ofFn]
    rw [hget]; exact ab.2.1 ⟨i, hilt⟩
  ⟨⟨zeroBlocksToList ps, by rw [length_zeroBlocksToList, hfst, ab.2.2.2.1, hpsl]; omega,
    by rw [hsteps]
       exact (isDyckList_peakBlocksToSteps_iff _ _).mpr
         ⟨ab.2.2.1, ab.2.2.2.1.trans ab.2.2.2.2.symm⟩⟩,
   by rw [← countP_eq_card_filter_lt_sub_one _ (fun x ↦ 2 ≤ x)]
      rw [countP_dropLast_zeroBlocksToList ps (fun x ↦ 2 ≤ x) (by decide),
        List.countP_eq_length.mpr fun p hp ↦ decide_eq_true (by have := hdrop_all p hp; omega)]
      simp [hpsl],
   by rw [← countP_eq_card_filter_lt_sub_one _ (fun x ↦ x = 1)]
      rw [countP_dropLast_zeroBlocksToList ps (fun x ↦ x = 1) (by decide)]
      exact List.countP_eq_zero.mpr fun p hp ↦ by
        have := hdrop_all p hp; simp only [decide_eq_true_eq]; omega⟩

private theorem val_validABToRunSeq {n k : ℕ} (hk : 2 * k + 1 ≤ n) (ab : ValidAB n k) :
    (validABToRunSeq hk ab).1.1 =
      zeroBlocksToList (List.ofFn (fun i : Fin (k + 1) ↦ (ab.1.1 i, ab.1.2 i))) := rfl

private theorem val_runSeqToValidAB_fst {n k : ℕ} (hk : 2 * k + 1 ≤ n)
    (rs : {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = 0})
    (i : Fin (k + 1)) (hi : i.1 < (parseZeroBlocks rs.1.1).length) :
    (runSeqToValidAB hk rs).1.1 i = ((parseZeroBlocks rs.1.1)[i.1]'hi).1 := rfl

private theorem val_runSeqToValidAB_snd {n k : ℕ} (hk : 2 * k + 1 ≤ n)
    (rs : {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = 0})
    (i : Fin (k + 1)) (hi : i.1 < (parseZeroBlocks rs.1.1).length) :
    (runSeqToValidAB hk rs).1.2 i = ((parseZeroBlocks rs.1.1)[i.1]'hi).2 := rfl

/-- Equivalence between run sequences of `D_{n,k,0}` and `ValidAB n k` (`2 * k + 1 ≤ n`). -/
def runSeqDDUZeroEquivValidAB {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    {rs : DyckRunSeq n //
      #{i : Fin rs.1.length | 2 ≤ rs.1[i.1] ∧ i.1 + 1 < rs.1.length} = k ∧
      #{i : Fin rs.1.length | rs.1[i.1] = 1 ∧ i.1 + 1 < rs.1.length} = 0} ≃
      ValidAB n k where
  toFun := runSeqToValidAB hk
  invFun := validABToRunSeq hk
  left_inv rs := by
    apply Subtype.ext; apply Subtype.ext
    rw [val_validABToRunSeq]
    have hne : rs.1.1 ≠ [] := by intro h0; have := rs.1.2.1; rw [h0] at this; simp at this; omega
    have hlast : ∀ h : rs.1.1 ≠ [], 1 ≤ rs.1.1.getLast h :=
      fun h ↦ one_le_getLast_of_isDyckList_runSeqToSteps h rs.1.2.2
    have hplen := parseZeroBlocks_length_of_ddu_udu hne rs.1.2.2 rs.2.1 rs.2.2
    have hps_eq : List.ofFn (fun i : Fin (k + 1) ↦
        ((runSeqToValidAB hk rs).1.1 i, (runSeqToValidAB hk rs).1.2 i)) =
        parseZeroBlocks rs.1.1 :=
      List.ext_getElem (by simp [hplen]) fun i hi _ ↦ by
        have hi' : i < (parseZeroBlocks rs.1.1).length := by simp at hi; omega
        rw [List.getElem_ofFn, val_runSeqToValidAB_fst hk rs ⟨i, by omega⟩ hi',
          val_runSeqToValidAB_snd hk rs ⟨i, by omega⟩ hi']
    rw [hps_eq, zeroBlocksToList_parseZeroBlocks hlast]
  right_inv ab := by
    apply Subtype.ext
    have hp : parseZeroBlocks (validABToRunSeq hk ab).1.1 =
        List.ofFn fun i : Fin (k + 1) ↦ (ab.1.1 i, ab.1.2 i) := by
      rw [val_validABToRunSeq]; exact parseZeroBlocks_zeroBlocksToList _
    ext1 <;> funext i
    · rw [val_runSeqToValidAB_fst hk _ i (by rw [hp, List.length_ofFn]; exact i.isLt)]
      have h1 := (List.getElem_of_eq hp (by rw [hp, List.length_ofFn]; exact i.isLt)).trans
        (List.getElem_ofFn (h := by rw [List.length_ofFn]; exact i.isLt))
      exact congrArg Prod.fst h1
    · rw [val_runSeqToValidAB_snd hk _ i (by rw [hp, List.length_ofFn]; exact i.isLt)]
      have h2 := (List.getElem_of_eq hp (by rw [hp, List.length_ofFn]; exact i.isLt)).trans
        (List.getElem_ofFn (h := by rw [List.length_ofFn]; exact i.isLt))
      exact congrArg Prod.snd h2

/-- Peak-block bijection `DyckWithDDUAndUDU n k 0 ≃ ValidAB n k` (`2 * k + 1 ≤ n`). -/
def dyckWithDDUAndUDUZeroEquivValidAB {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    DyckWithDDUAndUDU n k 0 ≃ ValidAB n k :=
  (dyckWithDDUAndUDUEquivRunSeq n k 0).trans (runSeqDDUZeroEquivValidAB hk)

private theorem finPrefixSum_rev_le_of_le {k : ℕ} {a b : Fin (k + 1) → ℕ}
    (hsum : ∑ i : Fin (k + 1), a i = ∑ i : Fin (k + 1), b i)
    (hall : ∀ j : Fin (k + 1), finPrefixSum a j ≤ finPrefixSum b j) :
    ∀ j : Fin (k + 1), finPrefixSum (b ∘ Fin.rev) j ≤ finPrefixSum (a ∘ Fin.rev) j := by
  have hcomp (f : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
      finPrefixSum (f ∘ Fin.rev) j + ∑ i : Fin (k + 1) with i < j.rev, f i =
        ∑ i : Fin (k + 1), f i := by
    rw [finPrefixSum_def]
    have hreidx : ∑ i : Fin (k + 1) with i ≤ j, (f ∘ Fin.rev) i =
        ∑ i : Fin (k + 1) with j.rev ≤ i, f i := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (Equiv.sum_comp Fin.revPerm fun l ↦ if j.rev ≤ l then f l else 0)
      have hiff : (i ≤ j) ↔ (j.rev ≤ i.rev) := by simp only [Fin.le_def, Fin.val_rev]; omega
      simp only [Function.comp_apply, Fin.revPerm_apply, hiff]
    rw [hreidx, add_comm]
    simpa [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ (· < j.rev) f
  intro j; rcases eq_or_ne j (Fin.last k) with rfl | hne
  · have ha := hcomp a (Fin.last k); have hb := hcomp b (Fin.last k)
    have hlast : (Fin.last k).rev = 0 := by ext; simp
    rw [hlast] at ha hb; simp only [Fin.not_lt_zero, Finset.filter_false, Finset.sum_empty,
      add_zero] at ha hb; omega
  · have hjne : j.1 ≠ k := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last k).symm))
    have hjlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjne
    let m : Fin (k + 1) := ⟨k - 1 - j.1, by omega⟩
    let m1 : Fin (k + 1) := ⟨m.1 + 1, by dsimp [m]; omega⟩
    have hrev_eq : j.rev = m1 := by ext; simp [Fin.rev, m, m1]; omega
    have hca := hcomp a j; have hcb := hcomp b j; rw [hrev_eq] at hca hcb
    have hlt_eq (f : Fin (k + 1) → ℕ) :
        ∑ i : Fin (k + 1) with i < m1, f i = finPrefixSum f m := by rw [finPrefixSum_def]; congr 1
    rw [hlt_eq] at hca hcb; have hm := hall m; omega

/-- Reversal symmetry of prefix-sum dominance under `Fin.rev` when total sums agree. -/
theorem finPrefixSum_rev_le_iff {k : ℕ} {a b : Fin (k + 1) → ℕ}
    (hsum : ∑ i : Fin (k + 1), a i = ∑ i : Fin (k + 1), b i) :
    (∀ j : Fin (k + 1), finPrefixSum (b ∘ Fin.rev) j ≤ finPrefixSum (a ∘ Fin.rev) j) ↔
      (∀ j : Fin (k + 1), finPrefixSum a j ≤ finPrefixSum b j) :=
  ⟨fun hrev ↦ by
    have h1 := finPrefixSum_rev_le_of_le
      ((Equiv.sum_comp Fin.revPerm b).trans (hsum.symm.trans (Equiv.sum_comp Fin.revPerm a).symm))
      hrev
    have ha_eq : ((fun i ↦ a (Fin.revPerm i)) ∘ Fin.rev) = a := funext fun i ↦ by simp
    have hb_eq : ((fun i ↦ b (Fin.revPerm i)) ∘ Fin.rev) = b := funext fun i ↦ by simp
    intro j; have h2 := h1 j; rwa [ha_eq, hb_eq] at h2,
   finPrefixSum_rev_le_of_le hsum⟩

/-- Index-reversal equivalence `ValidAB n k ≃ ValidUV n k`. -/
def validABEquivValidUV (n k : ℕ) : ValidAB n k ≃ ValidUV n k where
  toFun ab := ⟨(ab.1.1 ∘ Fin.rev, ab.1.2 ∘ Fin.rev),
    fun i ↦ by
      have h : i.succ.rev = (Fin.rev i).castSucc := Fin.ext (by simp [Fin.rev])
      dsimp only [Function.comp_apply]; rw [h]; exact ab.2.1 (Fin.rev i),
    (finPrefixSum_rev_le_iff (ab.2.2.2.2.trans ab.2.2.2.1.symm)).mpr ab.2.2.1,
    (Equiv.sum_comp Fin.revPerm ab.1.1).trans ab.2.2.2.1,
    (Equiv.sum_comp Fin.revPerm ab.1.2).trans ab.2.2.2.2⟩
  invFun uv := ⟨(uv.1.1 ∘ Fin.rev, uv.1.2 ∘ Fin.rev),
    fun i ↦ by
      have h : i.castSucc.rev = (Fin.rev i).succ := Fin.ext (by simp [Fin.rev]; omega)
      dsimp only [Function.comp_apply]; rw [h]; exact uv.2.1 (Fin.rev i),
    (finPrefixSum_rev_le_iff (uv.2.2.2.1.trans uv.2.2.2.2.symm)).mpr uv.2.2.1,
    (Equiv.sum_comp Fin.revPerm uv.1.1).trans uv.2.2.2.1,
    (Equiv.sum_comp Fin.revPerm uv.1.2).trans uv.2.2.2.2⟩
  left_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))
  right_inv _ := Subtype.ext (Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp))

/-- Enumeration of `SlotPair n k`: `|SlotPair n k| = (n - 1).choose k * (n - k - 1).choose k`. -/
theorem card_slotPair {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    Fintype.card (SlotPair n k) = (n - 1).choose k * (n - k - 1).choose k := by
  rw [Fintype.card_congr (slotPairEquivProd n k), Fintype.card_prod, card_weakComp,
    card_posComp (by omega)]
  congr 1; congr 1; omega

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

/-- Raney orbit-decomposition bijection `ValidUV n k × Fin (k + 1) ≃ SlotPair n k` (`2 * k + 1 ≤ n`)
using `raneyActionEquiv` from `PaperLib.Combinatorics.LatticePath.Raney`. -/
def validUVProdFinEquivSlotPair {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    ValidUV n k × Fin (k + 1) ≃ SlotPair n k :=
  let w : ℕ × ℕ → ℤ := fun p ↦ (p.2 : ℤ) - (p.1 : ℤ)
  let P : (Fin (k + 1) → ℕ × ℕ) → Prop := fun x ↦
    (∀ i : Fin (k + 1), 1 ≤ (x i).2) ∧
    ∑ i : Fin (k + 1), (x i).1 = n - k - 1 ∧ ∑ i : Fin (k + 1), (x i).2 = n - k
  have hrot : ∀ x, P x → ∀ r : Fin (k + 1), P (x ∘ finCycle r) := by
    rintro x ⟨hz, hsy, hsz⟩ r
    exact ⟨fun i ↦ hz (finCycle r i),
      (Equiv.sum_comp (finCycle r) fun i ↦ (x i).1).trans hsy,
      (Equiv.sum_comp (finCycle r) fun i ↦ (x i).2).trans hsz⟩
  have hsum : ∀ x, P x → ∑ i : Fin (k + 1), w (x i) = 1 := by
    rintro x ⟨_, hsy, hsz⟩; simp only [w, Finset.sum_sub_distrib, ← Nat.cast_sum, hsy, hsz]; omega
  let eLeft : ValidUV n k ≃
      {x : Fin (k + 1) → ℕ × ℕ // P x ∧ ∀ j : Fin (k + 1), 0 < finPrefixSum (w ∘ x) j} :=
    { toFun := fun uv ↦
        ⟨fun i ↦ (uv.1.1 i, if i = 0 then uv.1.2 0 + 1 else uv.1.2 i),
          ⟨⟨fun i ↦ by
              dsimp only; split_ifs with h0
              · omega
              · rcases i with ⟨_ | m, hm⟩
                · exact absurd rfl h0
                · exact uv.2.1 ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
            uv.2.2.2.1,
            by have hfl := finPrefixSum_update_zero_add_one uv.1.2 (Fin.last k)
               simp only [finPrefixSum_last] at hfl; rw [hfl, uv.2.2.2.2]; omega⟩,
          fun j ↦ by
            have hp : finPrefixSum
                (w ∘ fun i ↦ (uv.1.1 i, if i = 0 then uv.1.2 0 + 1 else uv.1.2 i)) j =
                ((finPrefixSum (fun i ↦ if i = 0 then uv.1.2 0 + 1 else uv.1.2 i) j : ℕ) : ℤ) -
                  ((finPrefixSum uv.1.1 j : ℕ) : ℤ) := by
              simp only [finPrefixSum_def, Function.comp_apply, w, Finset.sum_sub_distrib,
                ← Nat.cast_sum]
            have hle := uv.2.2.1 j; rw [hp, finPrefixSum_update_zero_add_one]; omega⟩⟩
      invFun := fun x ↦
        ⟨(fun i ↦ (x.1 i).1, fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2),
          ⟨fun i ↦ by simpa [Fin.succ_ne_zero i] using x.2.1.1 i.succ,
          fun j ↦ by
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
                exact congrArg (finPrefixSum · j) (update_zero_sub_one_add_one (x.2.1.1 0)).symm
              rw [hnat]; push_cast; rfl
            rw [hp, hcast2] at hpos; omega,
          x.2.1.2.1,
          by let v : Fin (k + 1) → ℕ := fun i ↦ if i = 0 then (x.1 0).2 - 1 else (x.1 i).2
             have hv_eq : (fun i ↦ if i = 0 then v 0 + 1 else v i) = fun i ↦ (x.1 i).2 :=
               update_zero_sub_one_add_one (x.2.1.1 0)
             have hfl := finPrefixSum_update_zero_add_one v (Fin.last k)
             simp only [finPrefixSum_last, hv_eq, x.2.1.2.2] at hfl
             change ∑ i, v i = n - k - 1; omega⟩⟩
      left_inv := fun uv ↦ by
        apply Subtype.ext; ext1; · rfl
        · funext i; dsimp only; split_ifs <;> simp_all
      right_inv := fun x ↦ by
        apply Subtype.ext; funext i; ext1
        · rfl
        · dsimp only; exact congrFun (update_zero_sub_one_add_one (x.2.1.1 0)) i }
  let eRight : {x : Fin (k + 1) → ℕ × ℕ // P x} ≃ SlotPair n k :=
    { toFun := fun x ↦ ⟨(fun i ↦ (x.1 i).1, fun i ↦ (x.1 i).2), x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun s ↦ ⟨fun i ↦ (s.1.1 i, s.1.2 i), s.2.1, s.2.2.1, s.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ((Equiv.prodCongrLeft fun _ ↦ eLeft).trans (raneyActionEquiv w P hrot hsum)).trans eRight

/-- Raney enumeration of `D_{n,k,0}` (`2 * k + 1 ≤ n`):
`(k + 1) * |D_{n,k,0}| = (n - 1).choose k * (n - k - 1).choose k`. -/
theorem mul_card_dyckWithDDUAndUDU_zero {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    (k + 1) * Fintype.card (DyckWithDDUAndUDU n k 0) =
      (n - 1).choose k * (n - k - 1).choose k := by
  have e := ((Equiv.prodCongrLeft fun _ ↦
    (dyckWithDDUAndUDUZeroEquivValidAB hk).trans (validABEquivValidUV n k)).trans
      (validUVProdFinEquivSlotPair hk))
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_fin, card_slotPair hk] at hcard; rwa [Nat.mul_comm]

/-- Exact divisibility `(k + 1) ∣ (n - 1).choose k * (n - k - 1).choose k` for `2 * k + 1 ≤ n`. -/
theorem dvd_mul_choose_raney {n k : ℕ} (hk : 2 * k + 1 ≤ n) :
    (k + 1) ∣ (n - 1).choose k * (n - k - 1).choose k :=
  ⟨Fintype.card (DyckWithDDUAndUDU n k 0), (mul_card_dyckWithDDUAndUDU_zero hk).symm⟩

end Papers.arxiv_2512_07008
