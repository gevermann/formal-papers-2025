module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah D. Tillman, "How Prime Factors Form
   Fractals", arXiv:2502.15743 (v1), https://arxiv.org/abs/2502.15743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15743.FractalSequences
public import Papers.arxiv_2502_15743.LevyDragon
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The Heighway Dragon and the Odd Part of $n$

This module formalizes Section 6 ("Appendix: The Heighway Dragon and the odd part of $n$",
lines 724–943 of `primefactors.tex`, including `figure13.png`–`figure20.png`) of Micah D.
Tillman's paper *How Prime Factors Form Fractals* (`arXiv:2502.15743v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `evenPart`, `oddPart`, `oddPartSeq`, `evenPart_mul_oddPart`, `oddPart_odd`,
  `oddPart_two_pow_mul_odd`, `oddPart_eq_factorization_prod`, `pnat_eq_evenPart_mul_oddPart`:
  the even part $2^{v_2(n)}$ and odd part $o(n) = \mathrm{ordCompl}_2(n)$ of a natural number,
  their factorization and division characterizations, and the 1-indexed odd-part sequence
  $o\langle\rangle$ (`primefactors.tex:725–729, 941–942`).
- `oddPartSeq_decimation`, `oddPartSeq_iter_decimation`, `oddPartReconstructUpTo`,
  `oddPartReconstructUpTo_eq_some_iff`, `oddPartSeq_isPredictablySelfContaining`,
  `oddPartSeq_isAperiodic`, `oddPartSeq_isFractal`: decimation by discarding odd-indexed terms,
  iterative reconstruction by placing $o$ at index $o \cdot 2^j$, and proof that $o\langle\rangle$
  is a fractal sequence (`primefactors.tex:851–890`).
- `heighwayInsertAux`, `heighwayInsert`, `heighwayRawIter`, `heighwayTurns`, `heighwayTurnSeq`,
  `heighwayMidpointRight`, `heighwayMidpointLeft`, `heighwaySubdivideAux`, `heighwaySubdivide`,
  `heighwayCurve`, `heighwayOrientedEdges`, `heighwayCurve_orientedTurnCounts_eq_heighwayTurns`,
  `heighwayCurve_getElem_eq_scaled_turtleWalk`: the alternating `1`/`3` insertion algorithm and
  geometric paper-folding construction of the Heighway Dragon (`primefactors.tex:731–838`,
  `figure13.png`–`figure20.png`).
- `odd_mod_four_eq`, `heighwayTurns_getElem_eq_oddPart_mod_four`, `heighwayTurns_isPrefix`,
  `heighwayTurnSeq_eq_oddPartSeq_mod_four`, `turtleWalk_oddPartSeq_eq_heighway`: equivalence
  between the Heighway Dragon turn sequence and $o\langle\rangle \bmod 4$, showing that both
  produce the same right-angle turtle walk (`primefactors.tex:893–942`).

## Source correspondence

- `arXiv:2502.15743v1`, Section 6 (`primefactors.tex`, lines 724–943):
  - Even and odd parts (`primefactors.tex:725–729`, `941–942`) $\mapsto$ `evenPart`, `oddPart`,
    `oddPartSeq`, `evenPart_mul_oddPart`, `oddPart_eq_factorization_prod`,
    `pnat_eq_evenPart_mul_oddPart`
  - Paper-folding geometry and turn algorithm (`primefactors.tex:731–838`,
    `figure13.png`–`figure20.png`) $\mapsto$ `heighwayInsertAux`, `heighwayInsert`,
    `heighwayRawIter`, `heighwayTurns`, `heighwayMidpointRight`, `heighwayMidpointLeft`,
    `heighwaySubdivideAux`, `heighwaySubdivide`, `heighwayCurve`, `heighwayOrientedEdges`,
    `heighwayCurve_orientedTurnCounts_eq_heighwayTurns`,
    `heighwayCurve_getElem_eq_scaled_turtleWalk`
  - Decimation, reconstruction, and fractality of $o\langle\rangle$ (`primefactors.tex:851–890`)
    $\mapsto$ `oddPartSeq_decimation`, `oddPartSeq_iter_decimation`, `oddPartReconstructUpTo`,
    `oddPartReconstructUpTo_eq_some_iff`, `oddPartSeq_isPredictablySelfContaining`,
    `oddPartSeq_isAperiodic`, `oddPartSeq_isFractal`
  - Equivalence of $o\langle\rangle \bmod 4$ and Heighway Dragon turns
    (`primefactors.tex:893–942`) $\mapsto$ `odd_mod_four_eq`,
    `heighwayTurns_getElem_eq_oddPart_mod_four`, `heighwayTurns_isPrefix`,
    `heighwayTurnSeq_eq_oddPartSeq_mod_four`, `turtleWalk_oddPartSeq_eq_heighway`
-/

public section

namespace Papers.arxiv_2502_15743

/-! ### Even and odd parts of natural numbers -/

/-- The even part $2^{v_2(n)}$ of a natural number `n` (`primefactors.tex:725`). -/
@[expose] def evenPart (n : ℕ) : ℕ := 2 ^ padicValNat 2 n

/-- Unapplied unfolding lemma for `evenPart`. -/
theorem evenPart_def : evenPart = fun n ↦ 2 ^ padicValNat 2 n := rfl

/-- Evaluation of `evenPart` at `n : ℕ`. -/
@[simp]
theorem evenPart_apply (n : ℕ) : evenPart n = 2 ^ padicValNat 2 n := rfl

/-- The even part $2^{v_2(n)}$ coincides with Mathlib's prime-power projection `ordProj[2] n`. -/
theorem evenPart_eq_ordProj (n : ℕ) : evenPart n = ordProj[2] n := by
  rw [evenPart_apply, Nat.factorization_def n Nat.prime_two, Nat.padicValNat_def]

/-- The odd part $o(n)$ of a natural number `n`, defined as Mathlib's prime-power complement
`ordCompl[2] n` (`primefactors.tex:727–729`). -/
@[expose] def oddPart (n : ℕ) : ℕ := ordCompl[2] n

/-- Unapplied unfolding lemma for `oddPart`. -/
theorem oddPart_def : oddPart = fun n ↦ ordCompl[2] n := rfl

/-- Evaluation of `oddPart` at `n : ℕ`. -/
@[simp]
theorem oddPart_apply (n : ℕ) : oddPart n = ordCompl[2] n := rfl

/-- The odd part of `n` equals `n` divided by its even part (`primefactors.tex:727, 853`). -/
theorem oddPart_eq_div (n : ℕ) : oddPart n = n / evenPart n := by
  rw [oddPart_apply, evenPart_eq_ordProj]

/-- Every natural number `n` factors as `evenPart n * oddPart n` (`primefactors.tex:942`). -/
theorem evenPart_mul_oddPart (n : ℕ) : evenPart n * oddPart n = n := by
  rw [evenPart_eq_ordProj, oddPart_apply, Nat.ordProj_mul_ordCompl_eq_self]

/-- For every nonzero `n`, `oddPart n` is odd (`primefactors.tex:727`). -/
theorem oddPart_odd {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) := by
  rw [oddPart_apply, Nat.odd_iff]
  have hndvd := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

/-- For any odd `o` and exponent `j`, `oddPart (2 ^ j * o) = o` (`primefactors.tex:887`). -/
theorem oddPart_two_pow_mul_odd {j o : ℕ} (ho : Odd o) : oddPart (2 ^ j * o) = o := by
  rw [oddPart_apply]
  exact Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two (by have := Nat.odd_iff.mp ho; omega)

/-- For nonzero `n`, `oddPart n` is the product of all prime-power factors $p^{v_p(n)}$ with odd
prime base $p \ne 2$ (`primefactors.tex:727`). -/
theorem oddPart_eq_factorization_prod {n : ℕ} (hn : n ≠ 0) :
    oddPart n = n.factorization.prod (fun p k ↦ if p = 2 then 1 else p ^ k) := by
  have hpos : ordCompl[2] n ≠ 0 := (Nat.ordCompl_pos 2 hn).ne'
  rw [oddPart_apply, ← Nat.prod_factorization_pow_eq_self hpos, Nat.factorization_ordCompl n 2]
  simp only [Finsupp.prod, Finsupp.support_erase]
  by_cases h2 : 2 ∈ n.factorization.support
  · have hprod := Finset.mul_prod_erase n.factorization.support
      (fun p ↦ if p = 2 then 1 else p ^ n.factorization p) h2
    simp only [↓reduceIte, one_mul] at hprod
    rw [← hprod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    rw [Finsupp.erase_ne hp2, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]
  · have herase : n.factorization.support.erase 2 = n.factorization.support :=
      Finset.erase_eq_of_notMem h2
    rw [herase]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
    rw [Finsupp.erase_ne hp2, ite_eq_right_iff.mpr (fun h ↦ absurd h hp2)]

/-- The 1-indexed sequence $o\langle\rangle$ of odd parts of positive integers
(`primefactors.tex:729`). -/
@[expose] def oddPartSeq : ℕ+ → ℕ := fun n ↦ oddPart (n : ℕ)

/-- Unapplied unfolding lemma for `oddPartSeq`. -/
theorem oddPartSeq_def : oddPartSeq = fun n : ℕ+ ↦ oddPart (n : ℕ) := rfl

/-- Evaluation of `oddPartSeq` at `n : ℕ+`. -/
@[simp]
theorem oddPartSeq_apply (n : ℕ+) : oddPartSeq n = oddPart (n : ℕ) := rfl

/-- Every positive integer `n : ℕ+` is the product `evenPart n * oddPart n`
(`primefactors.tex:942`). -/
theorem pnat_eq_evenPart_mul_oddPart (n : ℕ+) :
    (n : ℕ) = evenPart (n : ℕ) * oddPart (n : ℕ) :=
  (evenPart_mul_oddPart (n : ℕ)).symm

/-! ### Fractal nature and iterative reconstruction of `oddPartSeq` -/

/-- Decimating `oddPartSeq` by discarding odd-indexed terms and retaining even-indexed terms
(`decimationIndex 1 f = 2 * f`) leaves `oddPartSeq` invariant (`primefactors.tex:855–866`). -/
theorem oddPartSeq_decimation (f : ℕ+) :
    oddPartSeq (decimationIndex 1 f) = oddPartSeq f := by
  rw [oddPartSeq_apply, oddPartSeq_apply, decimationIndex_coe, oddPart_apply, oddPart_apply]
  have h2 : (1 + 1) * (f : ℕ) = 2 ^ 1 * (f : ℕ) := by ring
  rw [h2, Nat.ordCompl_self_pow_mul (f : ℕ) 1 Nat.prime_two]

/-- At the `j`-th decimation step, the removed term at index $o \cdot 2^j$ (`o` odd) equals `o`
(`primefactors.tex:862–866`). -/
theorem oddPartSeq_iter_decimation (j : ℕ) (o : ℕ+) (ho : Odd (o : ℕ)) :
    oddPartSeq
      (Nat.toPNat ((o : ℕ) * 2 ^ j) (Nat.mul_pos o.pos (Nat.pow_pos (by decide)))) =
      (o : ℕ) := by
  rw [oddPartSeq_apply]
  simp only [Nat.toPNat, PNat.mk_coe]
  rw [Nat.mul_comm]
  exact oddPart_two_pow_mul_odd ho

/-- Iterative bottom-up reconstruction of `oddPartSeq` through stage `J`
(`primefactors.tex:868–889`): stage `0` places odd `o` at `o * 2^0`, and stage `J + 1` extends
stage `J` by placing odd `o` at `o * 2^(J + 1)`. -/
@[expose] def oddPartReconstructUpTo : ℕ → ℕ+ → Option ℕ
  | 0, n => if (n : ℕ) % 2 = 1 then some (n : ℕ) else none
  | J + 1, n =>
    match oddPartReconstructUpTo J n with
    | some v => some v
    | none =>
      if 2 ^ (J + 1) ∣ (n : ℕ) ∧ Odd ((n : ℕ) / 2 ^ (J + 1)) then
        some ((n : ℕ) / 2 ^ (J + 1))
      else
        none

/-- Unapplied unfolding lemma for `oddPartReconstructUpTo`. -/
theorem oddPartReconstructUpTo_def :
    oddPartReconstructUpTo = fun J n ↦ Nat.rec
      (fun m ↦ if (m : ℕ) % 2 = 1 then some (m : ℕ) else none)
      (fun J' rec m ↦
        match rec m with
        | some v => some v
        | none =>
          if 2 ^ (J' + 1) ∣ (m : ℕ) ∧ Odd ((m : ℕ) / 2 ^ (J' + 1)) then
            some ((m : ℕ) / 2 ^ (J' + 1))
          else
            none) J n := by
  funext J n
  induction J generalizing n with
  | zero => rfl
  | succ J ih =>
    change (match oddPartReconstructUpTo J n with
      | some v => some v
      | none =>
        if 2 ^ (J + 1) ∣ (n : ℕ) ∧ Odd ((n : ℕ) / 2 ^ (J + 1)) then
          some ((n : ℕ) / 2 ^ (J + 1))
        else
          none) = _
    rw [ih]

/-- Stage-`0` evaluation of `oddPartReconstructUpTo`. -/
@[simp]
theorem oddPartReconstructUpTo_zero (n : ℕ+) :
    oddPartReconstructUpTo 0 n = if (n : ℕ) % 2 = 1 then some (n : ℕ) else none := rfl

/-- Stage-`(J + 1)` evaluation of `oddPartReconstructUpTo`. -/
@[simp]
theorem oddPartReconstructUpTo_succ (J : ℕ) (n : ℕ+) :
    oddPartReconstructUpTo (J + 1) n =
      match oddPartReconstructUpTo J n with
      | some v => some v
      | none =>
        if 2 ^ (J + 1) ∣ (n : ℕ) ∧ Odd ((n : ℕ) / 2 ^ (J + 1)) then
          some ((n : ℕ) / 2 ^ (J + 1))
        else
          none := rfl

private theorem padicValNat_two_two_pow_mul_odd {j o : ℕ} (ho : Odd o) :
    padicValNat 2 (2 ^ j * o) = j := by
  rw [Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.ne_of_gt (Nat.pow_pos (by decide))) ho.pos.ne',
    multiplicity_base_pow (by decide) j,
    multiplicity_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp ho; omega), add_zero]

private theorem two_pow_dvd_and_odd_div_iff {n k : ℕ} (hn : n ≠ 0) :
    (2 ^ k ∣ n ∧ Odd (n / 2 ^ k)) ↔ padicValNat 2 n = k := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  rw [padicValNat_two_two_pow_mul_odd ho]
  constructor
  · rintro ⟨hdvd, hodd⟩
    by_cases hkv : k = v
    · exact hkv.symm
    · have hle : k ≤ v := by
        by_contra hgt
        have hlt : v < k := by omega
        have hpow_dvd : 2 ^ (v + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        have h2v : 2 ^ (v + 1) ∣ 2 ^ v * o := dvd_trans hpow_dvd hdvd
        rw [pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))] at h2v
        have := Nat.odd_iff.mp ho
        omega
      have hlt : k < v := by omega
      have hsub : v = k + (v - k) := by omega
      have hdiv : 2 ^ v * o / 2 ^ k = 2 ^ (v - k) * o := by
        calc 2 ^ v * o / 2 ^ k
            = (2 ^ k * 2 ^ (v - k)) * o / 2 ^ k := by rw [← pow_add, ← hsub]
          _ = 2 ^ k * (2 ^ (v - k) * o) / 2 ^ k := by rw [mul_assoc]
          _ = 2 ^ (v - k) * o := Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
      rw [hdiv] at hodd
      have h2_dvd : 2 ∣ 2 ^ (v - k) * o :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) o
      have := Nat.odd_iff.mp hodd
      omega
  · rintro rfl
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    exact ho

/-- Stage `J` of `oddPartReconstructUpTo` fills index `n` with `o` if and only if
$v_2(n) \le J$ and $o = o(n)$ (`primefactors.tex:883–889`). -/
theorem oddPartReconstructUpTo_eq_some_iff (J : ℕ) (n : ℕ+) (o : ℕ) :
    oddPartReconstructUpTo J n = some o ↔ padicValNat 2 (n : ℕ) ≤ J ∧ o = oddPartSeq n := by
  induction J generalizing o with
  | zero =>
    simp only [oddPartReconstructUpTo_zero, Nat.le_zero]
    by_cases hmod : (n : ℕ) % 2 = 1
    · have hodd : Odd (n : ℕ) := Nat.odd_iff.mpr hmod
      have hv0 : padicValNat 2 (n : ℕ) = 0 := by
        simpa using padicValNat_two_two_pow_mul_odd (j := 0) hodd
      have ho0 : oddPartSeq n = (n : ℕ) := by
        rw [oddPartSeq_apply]
        simpa using oddPart_two_pow_mul_odd (j := 0) hodd
      simp only [hmod, ↓reduceIte, Option.some.injEq, hv0, ho0, true_and, eq_comm]
    · have hv_ne : padicValNat 2 (n : ℕ) ≠ 0 := by
        intro hv0
        have h := (two_pow_dvd_and_odd_div_iff n.ne_zero).mpr hv0
        simp only [pow_zero, Nat.div_one] at h
        exact hmod (Nat.odd_iff.mp h.2)
      simp only [hmod, ↓reduceIte, reduceCtorEq, hv_ne, false_and]
  | succ J ih =>
    simp only [oddPartReconstructUpTo_succ]
    cases hprev : oddPartReconstructUpTo J n with
    | some v =>
      obtain ⟨hv_le, rfl⟩ := (ih v).mp hprev
      have hv_le' : padicValNat 2 (n : ℕ) ≤ J + 1 := Nat.le_succ_of_le hv_le
      simp only [Option.some.injEq, hv_le', true_and, eq_comm]
    | none =>
      have hnot_le : ¬ padicValNat 2 (n : ℕ) ≤ J := fun hle ↦ by
        have hsome := (ih (oddPartSeq n)).mpr ⟨hle, rfl⟩
        rw [hprev] at hsome
        cases hsome
      by_cases hcond : 2 ^ (J + 1) ∣ (n : ℕ) ∧ Odd ((n : ℕ) / 2 ^ (J + 1))
      · have hv_eq : padicValNat 2 (n : ℕ) = J + 1 :=
          (two_pow_dvd_and_odd_div_iff n.ne_zero).mp hcond
        have ho_eq : (n : ℕ) / 2 ^ (J + 1) = oddPartSeq n := by
          rw [oddPartSeq_apply, oddPart_eq_div, evenPart_apply, hv_eq]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Option.some.injEq, hv_eq, ho_eq]
        exact ⟨fun h ↦ ⟨le_rfl, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩
      · have hv_ne : padicValNat 2 (n : ℕ) ≠ J + 1 := fun heq ↦
          hcond ((two_pow_dvd_and_odd_div_iff n.ne_zero).mpr heq)
        have hnot_le' : ¬ padicValNat 2 (n : ℕ) ≤ J + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        simp only [reduceCtorEq, hnot_le', false_and]

/-- At index $o \cdot 2^j$ with `o` odd and $j \le J$, `oddPartReconstructUpTo J` equals
`some o` (`primefactors.tex:869, 885–888`). -/
theorem oddPartReconstructUpTo_two_pow_mul_odd {J j o : ℕ} (ho : Odd o) (hj : j ≤ J) :
    oddPartReconstructUpTo J
      (Nat.toPNat (o * 2 ^ j) (Nat.mul_pos ho.pos (Nat.pow_pos (by decide)))) = some o := by
  rw [oddPartReconstructUpTo_eq_some_iff, oddPartSeq_apply]
  simp only [Nat.toPNat, PNat.mk_coe]
  rw [Nat.mul_comm, padicValNat_two_two_pow_mul_odd ho, oddPart_two_pow_mul_odd ho]
  exact ⟨hj, rfl⟩

/-- At stage $J = v_2(n)$, `oddPartReconstructUpTo` reconstructs `oddPartSeq n`
(`primefactors.tex:889`). -/
theorem oddPartReconstructUpTo_padicVal (n : ℕ+) :
    oddPartReconstructUpTo (padicValNat 2 (n : ℕ)) n = some (oddPartSeq n) :=
  (oddPartReconstructUpTo_eq_some_iff _ _ _).mpr ⟨le_rfl, rfl⟩

/-- The sequence `oddPartSeq` is predictably self-containing via `decimationIndex 1`
(`primefactors.tex:855–866, 889`). -/
theorem oddPartSeq_isPredictablySelfContaining : IsPredictablySelfContaining oddPartSeq := by
  rw [isPredictablySelfContaining_iff]
  exact ⟨decimationIndex 1, decimationIndex_computable 1,
    decimationIndex_isProperSubseqIndex (le_rfl : 1 ≤ 1), oddPartSeq_decimation⟩

/-- The sequence `oddPartSeq` is aperiodic (`primefactors.tex:889`). -/
theorem oddPartSeq_isAperiodic : IsAperiodicSeq oddPartSeq := by
  rw [isAperiodicSeq_iff_no_period]
  rintro ⟨q, hq, hper⟩
  let n1 : ℕ+ := Nat.toPNat (1 + q) (Nat.add_pos_left (by decide) q)
  let n2 : ℕ+ := Nat.toPNat ((1 + q) + q) (Nat.add_pos_left n1.pos q)
  have h1 : oddPartSeq n1 = oddPartSeq 1 := hper 1
  have h2 : oddPartSeq n2 = oddPartSeq n1 := hper n1
  have hodd : Odd ((1 + q) + q) := ⟨q, by omega⟩
  have ho_lhs : oddPartSeq n2 = (1 + q) + q := by
    have hn2 : (n2 : ℕ) = (1 + q) + q := rfl
    have h0 := oddPart_two_pow_mul_odd (j := 0) hodd
    rw [oddPartSeq_apply, hn2]
    simpa only [pow_zero, one_mul] using h0
  have ho_rhs : oddPartSeq 1 = 1 := by
    rw [oddPartSeq_apply]
    have h0 := oddPart_two_pow_mul_odd (j := 0) (o := 1) odd_one
    simpa only [PNat.val_ofNat, pow_zero, one_mul] using h0
  rw [ho_lhs, h1, ho_rhs] at h2
  omega

/-- The odd-part sequence $o\langle\rangle$ is a fractal sequence (`primefactors.tex:889`). -/
theorem oddPartSeq_isFractal : IsFractalSeq oddPartSeq := by
  rw [isFractalSeq_iff]
  exact ⟨oddPartSeq_isPredictablySelfContaining, oddPartSeq_isAperiodic⟩

/-! ### Heighway Dragon turn algorithm and paper-folding geometry -/

/-- Auxiliary insertion pass for the Heighway Dragon turn algorithm (`primefactors.tex:802–806`):
between each adjacent pair, inserts `1` when `b = true` and `3` when `b = false`, flipping `b`
after each insertion. -/
@[expose] def heighwayInsertAux : Bool → List ℕ → List ℕ
  | _, [] => []
  | _, [x] => [x]
  | b, x :: y :: xs => x :: (if b then 1 else 3) :: heighwayInsertAux (!b) (y :: xs)

/-- One insertion iteration of the Heighway Dragon turn algorithm, starting with `1` at the first
gap (`primefactors.tex:803`). -/
@[expose] def heighwayInsert (xs : List ℕ) : List ℕ := heighwayInsertAux true xs

/-- Unapplied unfolding lemma for `heighwayInsert`. -/
theorem heighwayInsert_def : heighwayInsert = fun xs ↦ heighwayInsertAux true xs := rfl

/-- Evaluation of `heighwayInsert` at `xs : List ℕ`. -/
@[simp]
theorem heighwayInsert_apply (xs : List ℕ) : heighwayInsert xs = heighwayInsertAux true xs := rfl

/-- Raw `j`-th list in the Heighway Dragon turn algorithm, starting from `[0, 0]` and applying
`heighwayInsert` `j` times (`primefactors.tex:800–818`). -/
@[expose] def heighwayRawIter : ℕ → List ℕ
  | 0 => [0, 0]
  | j + 1 => heighwayInsert (heighwayRawIter j)

/-- Sequence of interior counterclockwise 90-degree turn counts after `j` folds of the Heighway
Dragon, obtained by stripping the leading and trailing `0`s from `heighwayRawIter j`
(`primefactors.tex:805–822`). -/
@[expose] def heighwayTurns (j : ℕ) : List ℕ := (heighwayRawIter j).tail.dropLast

/-- Unapplied unfolding lemma for `heighwayTurns`. -/
theorem heighwayTurns_def : heighwayTurns = fun j ↦ (heighwayRawIter j).tail.dropLast := rfl

/-- Evaluation of `heighwayTurns` at `j : ℕ`. -/
@[simp]
theorem heighwayTurns_apply (j : ℕ) : heighwayTurns j = (heighwayRawIter j).tail.dropLast := rfl

private theorem heighwayInsertAux_length (b : Bool) (xs : List ℕ) :
    (heighwayInsertAux b xs).length = 2 * xs.length - 1 := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hrec := ih (!b)
      simp only [List.length_cons] at hrec
      simp only [heighwayInsertAux, List.length_cons]
      omega

private theorem heighwayInsertAux_cons_append_singleton (b : Bool) (a : ℕ) (mid : List ℕ)
    (c : ℕ) : ∃ mid' : List ℕ, heighwayInsertAux b (a :: mid ++ [c]) = a :: mid' ++ [c] := by
  induction mid generalizing b a with
  | nil => exact ⟨[if b then 1 else 3], rfl⟩
  | cons x xs ih =>
    obtain ⟨mid', hmid'⟩ := ih (!b) x
    refine ⟨(if b then 1 else 3) :: x :: mid', ?_⟩
    simp only [List.cons_append, heighwayInsertAux]
    rw [← List.cons_append, hmid']
    rfl

private theorem dropLast_append_singleton (xs : List ℕ) (c : ℕ) :
    (xs ++ [c]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : xs ++ [c] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil c [])
    simp only [List.cons_append, List.dropLast_cons_of_ne_nil hne, ih]

/-- Every raw iteration `heighwayRawIter j` has leading and trailing sentinel `0`s flanking
`heighwayTurns j` (`primefactors.tex:813–818, 918–922`). -/
theorem heighwayRawIter_eq_zero_cons_append_zero (j : ℕ) :
    heighwayRawIter j = 0 :: heighwayTurns j ++ [0] := by
  have hex : ∀ n : ℕ, ∃ mid : List ℕ, heighwayRawIter n = 0 :: mid ++ [0] := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨mid, hmid⟩ := ih
      obtain ⟨mid', hmid'⟩ := heighwayInsertAux_cons_append_singleton true 0 mid 0
      exact ⟨mid', by simpa [heighwayRawIter, heighwayInsert_apply, hmid] using hmid'⟩
  obtain ⟨mid, hmid⟩ := hex j
  have hturns : heighwayTurns j = mid := by
    rw [heighwayTurns_apply, hmid]
    exact dropLast_append_singleton mid 0
  rw [hturns, hmid]

/-- Length of `heighwayRawIter j`: `(heighwayRawIter j).length = 2 ^ j + 1`. -/
@[simp]
theorem heighwayRawIter_length (j : ℕ) : (heighwayRawIter j).length = 2 ^ j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [heighwayRawIter, heighwayInsert_apply, heighwayInsertAux_length, ih, pow_succ']
    omega

/-- Length of `heighwayTurns j`: `(heighwayTurns j).length = 2 ^ j - 1`. -/
theorem heighwayTurns_length (j : ℕ) : (heighwayTurns j).length = 2 ^ j - 1 := by
  have hlen := congrArg List.length (heighwayRawIter_eq_zero_cons_append_zero j)
  rw [heighwayRawIter_length] at hlen
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  omega

/-- After four iterations, the Heighway Dragon turn list is
`[1, 1, 3, 1, 1, 3, 3, 1, 1, 1, 3, 3, 1, 3, 3]` (`primefactors.tex:822`). -/
theorem heighwayTurns_four :
    heighwayTurns 4 = [1, 1, 3, 1, 1, 3, 3, 1, 1, 1, 3, 3, 1, 3, 3] := rfl

private theorem heighwayInsertAux_getElem_two_mul (b : Bool) (xs : List ℕ) (m : ℕ)
    (hm : m < xs.length) :
    (heighwayInsertAux b xs)[2 * m]'(by
      rw [heighwayInsertAux_length]; omega) = xs[m] := by
  induction xs generalizing b m with
  | nil => simp at hm
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.length_singleton] at hm
      have hm0 : m = 0 := by omega
      subst hm0; rfl
    | cons y ys =>
      cases m with
      | zero => rfl
      | succ m =>
        have hm' : m < (y :: ys).length := by simp only [List.length_cons] at hm ⊢; omega
        simpa [heighwayInsertAux, Nat.mul_add] using ih (!b) m hm'

private theorem heighwayInsertAux_getElem_two_mul_add_one (b : Bool) (xs : List ℕ) (m : ℕ)
    (hm : m + 1 < xs.length) :
    (heighwayInsertAux b xs)[2 * m + 1]'(by
      rw [heighwayInsertAux_length]; omega) =
      if m % 2 = 0 then (if b then 1 else 3) else (if b then 3 else 1) := by
  induction xs generalizing b m with
  | nil => simp at hm
  | cons x xs ih =>
    cases xs with
    | nil => simp at hm
    | cons y ys =>
      cases m with
      | zero => rfl
      | succ m =>
        have hmod : (m + 1) % 2 = if m % 2 = 0 then 1 else 0 := by
          by_cases hpar : m % 2 = 0 <;> simp [hpar] <;> omega
        have hm' : m + 1 < (y :: ys).length := by simp only [List.length_cons] at hm ⊢; omega
        have hstep := ih (!b) m hm'
        have hflip :
            (if m % 2 = 0 then (if !b then 1 else 3) else (if !b then 3 else 1)) =
              if (m + 1) % 2 = 0 then (if b then 1 else 3) else (if b then 3 else 1) := by
          cases b <;> by_cases hpar : m % 2 = 0 <;> simp [hpar, hmod]
        simpa [heighwayInsertAux, Nat.mul_add] using hstep.trans hflip

private theorem heighwayRawIter_getElem_turns {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ 2 ^ n - 1) :
    (heighwayRawIter n)[i]'(by rw [heighwayRawIter_length]; omega) =
      (heighwayTurns n)[i - 1]'(by rw [heighwayTurns_length]; omega) := by
  have hraw := heighwayRawIter_eq_zero_cons_append_zero n
  have hidx : i - 1 < (heighwayTurns n).length := by rw [heighwayTurns_length]; omega
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [hraw, Nat.add_sub_cancel]
  exact List.getElem_append_left hidx

/-- Right-fold midpoint erecting an isosceles right triangle on the right of `P → Q`
(`primefactors.tex:742–756`, `figure13.png`–`figure15.png`). -/
@[expose] noncomputable def heighwayMidpointRight (P Q : ℂ) : ℂ :=
  (P + Q) / 2 - Complex.I * (Q - P) / 2

/-- Unapplied unfolding lemma for `heighwayMidpointRight`. -/
theorem heighwayMidpointRight_def :
    heighwayMidpointRight = fun P Q ↦ (P + Q) / 2 - Complex.I * (Q - P) / 2 := rfl

/-- Evaluation of `heighwayMidpointRight` at `P, Q : ℂ`. -/
@[simp]
theorem heighwayMidpointRight_apply (P Q : ℂ) :
    heighwayMidpointRight P Q = (P + Q) / 2 - Complex.I * (Q - P) / 2 := rfl

/-- Left-fold midpoint erecting an isosceles right triangle on the left of `P → Q`
(`primefactors.tex:768–790`, `figure17.png`–`figure19.png`). -/
@[expose] noncomputable def heighwayMidpointLeft (P Q : ℂ) : ℂ :=
  (P + Q) / 2 + Complex.I * (Q - P) / 2

/-- Unapplied unfolding lemma for `heighwayMidpointLeft`. -/
theorem heighwayMidpointLeft_def :
    heighwayMidpointLeft = fun P Q ↦ (P + Q) / 2 + Complex.I * (Q - P) / 2 := rfl

/-- Evaluation of `heighwayMidpointLeft` at `P, Q : ℂ`. -/
@[simp]
theorem heighwayMidpointLeft_apply (P Q : ℂ) :
    heighwayMidpointLeft P Q = (P + Q) / 2 + Complex.I * (Q - P) / 2 := rfl

/-- One geometric subdivision pass on a polygonal vertex list in `ℂ` with alternating right/left
fold orientations (`primefactors.tex:794–798`). -/
@[expose] noncomputable def heighwaySubdivideAux : Bool → List ℂ → List ℂ
  | _, [] => []
  | _, [P] => [P]
  | b, P :: Q :: rest =>
    P :: (if b then heighwayMidpointRight P Q else heighwayMidpointLeft P Q) ::
      heighwaySubdivideAux (!b) (Q :: rest)

/-- One geometric paper-folding subdivision step starting with a right fold (`b = true`). -/
@[expose] noncomputable def heighwaySubdivide (pts : List ℂ) : List ℂ :=
  heighwaySubdivideAux true pts

/-- Unapplied unfolding lemma for `heighwaySubdivide`. -/
theorem heighwaySubdivide_def : heighwaySubdivide = fun pts ↦ heighwaySubdivideAux true pts := rfl

/-- Evaluation of `heighwaySubdivide` at `pts : List ℂ`. -/
@[simp]
theorem heighwaySubdivide_apply (pts : List ℂ) :
    heighwaySubdivide pts = heighwaySubdivideAux true pts := rfl

/-- Vertex list in `ℂ` of the `j`-th geometric iteration of the Heighway Dragon starting from
`[0, 1]` (`primefactors.tex:734–790, 824–828`, `figure13.png`–`figure20.png`). -/
@[expose] noncomputable def heighwayCurve : ℕ → List ℂ
  | 0 => [0, 1]
  | j + 1 => heighwaySubdivide (heighwayCurve j)

/-- Length of `heighwaySubdivideAux b pts`. -/
@[simp]
theorem heighwaySubdivideAux_length (b : Bool) (pts : List ℂ) :
    (heighwaySubdivideAux b pts).length = 2 * pts.length - 1 := by
  induction pts generalizing b with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest =>
      have hrec := ih (!b)
      simp only [List.length_cons] at hrec
      simp only [heighwaySubdivideAux, List.length_cons]
      omega

/-- Length of `heighwayCurve j`: `(heighwayCurve j).length = 2 ^ j + 1`. -/
@[simp]
theorem heighwayCurve_length (j : ℕ) : (heighwayCurve j).length = 2 ^ j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [heighwayCurve, heighwaySubdivide_apply, heighwaySubdivideAux_length, ih, pow_succ']
    omega

/-- One subdivision step on tracked edge triples `(e, ang, b)` recording the edge vector `e : ℂ`,
cumulative angle `ang : ℤ` in multiples of `π / 4`, and fold direction `b : Bool`. -/
@[expose] noncomputable def heighwaySubdivideOrientedEdges :
    List (ℂ × ℤ × Bool) → List (ℂ × ℤ × Bool)
  | [] => []
  | (e, ang, b) :: es =>
    if b then
      (((1 - Complex.I) / 2) * e, ang - 1, true) ::
        (((1 + Complex.I) / 2) * e, ang + 1, false) ::
        heighwaySubdivideOrientedEdges es
    else
      (((1 + Complex.I) / 2) * e, ang + 1, true) ::
        (((1 - Complex.I) / 2) * e, ang - 1, false) ::
        heighwaySubdivideOrientedEdges es

/-- Oriented edges `(e, ang, b)` of `heighwayCurve j`. -/
@[expose] noncomputable def heighwayOrientedEdges : ℕ → List (ℂ × ℤ × Bool)
  | 0 => [(1, 0, true)]
  | j + 1 => heighwaySubdivideOrientedEdges (heighwayOrientedEdges j)

private def heighwayInsertInterior : Bool → List ℕ → List ℕ
  | b, [] => [if b then 1 else 3]
  | b, t :: ts => (if b then 1 else 3) :: t :: heighwayInsertInterior (!b) ts

private theorem heighwayInsertAux_tail_dropLast (b : Bool) (ts : List ℕ) :
    (heighwayInsertAux b (0 :: ts ++ [0])).tail.dropLast = heighwayInsertInterior b ts := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    have hsplit : 0 :: (t :: ts) ++ [0] = 0 :: t :: (ts ++ [0]) := rfl
    rw [hsplit]
    have hstep : heighwayInsertAux b (0 :: t :: (ts ++ [0])) =
        0 :: (if b then 1 else 3) :: t :: (heighwayInsertAux (!b) (0 :: ts ++ [0])).tail := by
      cases ts with
      | nil => rfl
      | cons t₂ ts₂ => rfl
    rw [hstep, List.tail_cons, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_cons_of_ne_nil]
    · exact congrArg (fun l ↦ (if b then 1 else 3) :: t :: l) (ih (!b))
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_tail, heighwayInsertAux_length, List.length_cons, List.length_append,
        List.length_nil] at hlen
      omega

private def ValidHeighwayChain : Bool → List (ℂ × ℤ × Bool) → Prop
  | _, [] => True
  | b, [(e, _, dir)] => dir = b ∧ e ≠ 0
  | b, (e₁, ang₁, dir₁) :: (e₂, ang₂, dir₂) :: rest =>
    dir₁ = b ∧ e₁ ≠ 0 ∧ (ang₂ - ang₁ = 2 ∨ ang₂ - ang₁ = -2) ∧
      e₂ / e₁ = Complex.I ^ (Int.toNat ((8 + ang₂ - ang₁) / 2) % 4) ∧
      ValidHeighwayChain (!b) ((e₂, ang₂, dir₂) :: rest)

private theorem validHeighwayChain_subdivide {b : Bool} {es : List (ℂ × ℤ × Bool)}
    (h : ValidHeighwayChain b es) :
    ValidHeighwayChain true (heighwaySubdivideOrientedEdges es) := by
  have h1p : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (by linear_combination 2 * h0 : (1 + Complex.I : ℂ) = 0)
    simp at him
  have h1m : ((1 - Complex.I) / 2 : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (by linear_combination 2 * h0 : (1 - Complex.I : ℂ) = 0)
    simp at him
  have hratio3 : ((1 - Complex.I) / 2 : ℂ) / ((1 + Complex.I) / 2) = Complex.I ^ 3 := by
    have hmul : ((1 - Complex.I) / 2 : ℂ) = ((1 + Complex.I) / 2) * Complex.I ^ 3 := by
      apply Complex.ext <;> simp; ring
    rw [hmul, mul_div_cancel_left₀ _ h1p]
  have hratio1 : ((1 + Complex.I) / 2 : ℂ) / ((1 - Complex.I) / 2) = Complex.I ^ 1 := by
    have hmul : ((1 + Complex.I) / 2 : ℂ) = ((1 - Complex.I) / 2) * Complex.I ^ 1 := by
      apply Complex.ext <;> simp; ring
    rw [hmul, mul_div_cancel_left₀ _ h1m]
  induction es generalizing b with
  | nil => trivial
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁, dir₁⟩
    cases es with
    | nil =>
      rcases h with ⟨rfl, he₁⟩
      cases dir₁ <;> simp only [heighwaySubdivideOrientedEdges, ↓reduceIte,
        Bool.false_eq_true, ValidHeighwayChain, Bool.not_true]
      · refine ⟨trivial, mul_ne_zero h1p he₁, Or.inr (by omega), ?_, trivial, mul_ne_zero h1m he₁⟩
        have hidx : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) % 4 = 3 := by omega
        rw [hidx, mul_div_mul_right _ _ he₁, hratio3]
      · refine ⟨trivial, mul_ne_zero h1m he₁, Or.inl (by omega), ?_, trivial, mul_ne_zero h1p he₁⟩
        have hidx : Int.toNat ((8 + (ang₁ + 1) - (ang₁ - 1)) / 2) % 4 = 1 := by omega
        rw [hidx, mul_div_mul_right _ _ he₁, hratio1]
    | cons q rest =>
      rcases q with ⟨e₂, ang₂, dir₂⟩
      rcases h with ⟨rfl, he₁, hang, hrat, hrest⟩
      have hdir₂ : dir₂ = !dir₁ := by
        cases rest with | nil => exact hrest.1 | cons r rest' => exact hrest.1
      have hsub := ih hrest
      cases dir₁ <;> simp only [heighwaySubdivideOrientedEdges, hdir₂, Bool.not_false,
        Bool.not_true, ↓reduceIte, Bool.false_eq_true, ValidHeighwayChain] at hsub ⊢
      · refine ⟨trivial, mul_ne_zero h1p he₁, Or.inr (by omega), ?_, trivial, mul_ne_zero h1m he₁,
          ?_, ?_, hsub⟩
        · have hidx : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) % 4 = 3 := by omega
          rw [hidx, mul_div_mul_right _ _ he₁, hratio3]
        · omega
        · have hidx : Int.toNat ((8 + (ang₂ - 1) - (ang₁ - 1)) / 2) % 4 =
              Int.toNat ((8 + ang₂ - ang₁) / 2) % 4 := by
            congr 2; omega
          rw [hidx, mul_div_mul_left _ _ h1m, hrat]
      · refine ⟨trivial, mul_ne_zero h1m he₁, Or.inl (by omega), ?_, trivial, mul_ne_zero h1p he₁,
          ?_, ?_, hsub⟩
        · have hidx : Int.toNat ((8 + (ang₁ + 1) - (ang₁ - 1)) / 2) % 4 = 1 := by omega
          rw [hidx, mul_div_mul_right _ _ he₁, hratio1]
        · omega
        · have hidx : Int.toNat ((8 + (ang₂ + 1) - (ang₁ + 1)) / 2) % 4 =
              Int.toNat ((8 + ang₂ - ang₁) / 2) % 4 := by
            congr 2; omega
          rw [hidx, mul_div_mul_left _ _ h1p, hrat]

private theorem heighwayOrientedEdges_valid (j : ℕ) :
    ValidHeighwayChain true (heighwayOrientedEdges j) := by
  induction j with
  | zero => simp [heighwayOrientedEdges, ValidHeighwayChain]
  | succ j ih => exact validHeighwayChain_subdivide ih

private theorem orientedTurnCounts_singleton (p : ℂ × ℤ) :
    orientedTurnCounts [p] = [] := rfl

private theorem orientedTurnCounts_cons_cons (p₁ p₂ : ℂ × ℤ) (rest : List (ℂ × ℤ)) :
    orientedTurnCounts (p₁ :: p₂ :: rest) =
      Int.toNat ((8 + p₂.2 - p₁.2) / 2) :: orientedTurnCounts (p₂ :: rest) := rfl

private theorem edgeVectors_singleton (P : ℂ) : edgeVectors [P] = [] := rfl

private theorem edgeVectors_cons_cons (P Q : ℂ) (rest : List ℂ) :
    edgeVectors (P :: Q :: rest) = (Q - P) :: edgeVectors (Q :: rest) := rfl

private theorem turtleStateRightAngle_zero (a : ℕ+ → ℕ) :
    turtleStateRightAngle a 0 = (0, 1) := rfl

private theorem turtleStateRightAngle_succ (a : ℕ+ → ℕ) (k : ℕ) :
    turtleStateRightAngle a (k + 1) =
      let st := turtleStateRightAngle a k
      (st.1 + st.2, st.2 * Complex.I ^ (a ⟨k + 1, Nat.succ_pos k⟩)) := rfl

private theorem heighwayTurnCounts_subdivide {b : Bool} {es : List (ℂ × ℤ × Bool)}
    (hne : es ≠ []) (h : ValidHeighwayChain b es) :
    (orientedTurnCounts ((heighwaySubdivideOrientedEdges es).map (fun x ↦ (x.1, x.2.1)))).map
        (· % 4) =
      heighwayInsertInterior b
        ((orientedTurnCounts (es.map (fun x ↦ (x.1, x.2.1)))).map (· % 4)) := by
  induction es generalizing b with
  | nil => exact absurd rfl hne
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁, dir₁⟩
    cases es with
    | nil =>
      rcases h with ⟨rfl, _⟩
      cases dir₁ <;>
        simp [heighwaySubdivideOrientedEdges, orientedTurnCounts_singleton,
          orientedTurnCounts_cons_cons, heighwayInsertInterior] <;> omega
    | cons q rest =>
      rcases q with ⟨e₂, ang₂, dir₂⟩
      rcases h with ⟨rfl, _, hang, _, hrest⟩
      have hdir₂ : dir₂ = !dir₁ := by
        cases rest with | nil => exact hrest.1 | cons r rest' => exact hrest.1
      have hrec := ih (List.cons_ne_nil _ _) hrest
      cases dir₁
      · have hidx1 : Int.toNat ((8 + (ang₁ - 1) - (ang₁ + 1)) / 2) % 4 = 3 := by omega
        have hidx2 : Int.toNat ((8 + (ang₂ - 1) - (ang₁ - 1)) / 2) % 4 =
            Int.toNat ((8 + ang₂ - ang₁) / 2) % 4 := by
          congr 2; omega
        simpa [heighwaySubdivideOrientedEdges, hdir₂, orientedTurnCounts_cons_cons,
          heighwayInsertInterior, hidx1, hidx2] using hrec
      · have hidx1 : Int.toNat ((8 + (ang₁ + 1) - (ang₁ - 1)) / 2) % 4 = 1 := by omega
        have hidx2 : Int.toNat ((8 + (ang₂ + 1) - (ang₁ + 1)) / 2) % 4 =
            Int.toNat ((8 + ang₂ - ang₁) / 2) % 4 := by
          congr 2; omega
        simpa [heighwaySubdivideOrientedEdges, hdir₂, orientedTurnCounts_cons_cons,
          heighwayInsertInterior, hidx1, hidx2] using hrec

private theorem heighwayOrientedEdges_ne_nil (j : ℕ) : heighwayOrientedEdges j ≠ [] := by
  induction j with
  | zero => simp [heighwayOrientedEdges]
  | succ j ih =>
    cases h : heighwayOrientedEdges j with
    | nil => exact absurd h ih
    | cons p es =>
      rcases p with ⟨e, ang, b⟩
      cases b <;> simp [heighwayOrientedEdges, h, heighwaySubdivideOrientedEdges]

/-- The interior counterclockwise 90-degree turn counts of the `j`-th geometric Heighway Dragon
curve equal `heighwayTurns j` (`primefactors.tex:794–822`). -/
theorem heighwayCurve_orientedTurnCounts_eq_heighwayTurns (j : ℕ) :
    (orientedTurnCounts ((heighwayOrientedEdges j).map (fun x ↦ (x.1, x.2.1)))).map (· % 4) =
      heighwayTurns j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [heighwayOrientedEdges,
      heighwayTurnCounts_subdivide (heighwayOrientedEdges_ne_nil j)
        (heighwayOrientedEdges_valid j),
      ih, ← heighwayInsertAux_tail_dropLast true (heighwayTurns j),
      ← heighwayRawIter_eq_zero_cons_append_zero j]
    rfl

private def zipAltBool {α : Type*} : Bool → List α → List (α × Bool)
  | _, [] => []
  | b, x :: xs => (x, b) :: zipAltBool (!b) xs

private theorem zipAltBool_map_fst {α : Type*} (b : Bool) (xs : List α) :
    (zipAltBool b xs).map Prod.fst = xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [zipAltBool, ih]

private theorem zipAltBool_flatMap_pair {α β : Type*} (b : Bool) (xs : List α)
    (f g : α → β) :
    zipAltBool b (xs.flatMap (fun x ↦ [f x, g x])) =
      xs.flatMap (fun x ↦ [(f x, b), (g x, !b)]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [zipAltBool, ih]

private theorem heighwaySubdivideAux_cons_head (b : Bool) (P : ℂ) (rest : List ℂ) :
    ∃ tail, heighwaySubdivideAux b (P :: rest) = P :: tail := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons Q rest => exact ⟨_, rfl⟩

private theorem edgeVectors_heighwaySubdivideAux (b : Bool) (pts : List ℂ) :
    edgeVectors (heighwaySubdivideAux b pts) =
      (zipAltBool b (edgeVectors pts)).flatMap (fun p ↦
        if p.2 then
          [((1 - Complex.I) / 2) * p.1, ((1 + Complex.I) / 2) * p.1]
        else
          [((1 + Complex.I) / 2) * p.1, ((1 - Complex.I) / 2) * p.1]) := by
  induction pts generalizing b with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest =>
      obtain ⟨tail, htail⟩ := heighwaySubdivideAux_cons_head (!b) Q rest
      have hrec := ih (!b)
      rw [htail] at hrec
      simp only [heighwaySubdivideAux, htail, edgeVectors_cons_cons, zipAltBool,
        List.flatMap_cons]
      rw [hrec]
      cases b <;> simp <;> constructor <;> ring

private theorem heighwayOrientedEdges_map_fst_dir (j : ℕ) :
    (heighwayOrientedEdges j).map (fun p ↦ (p.1, p.2.2)) =
      zipAltBool true (edgeVectors (heighwayCurve j)) := by
  induction j with
  | zero =>
    simp [heighwayOrientedEdges, heighwayCurve, edgeVectors_cons_cons, edgeVectors_singleton,
      zipAltBool]
  | succ j ih =>
    simp only [heighwayOrientedEdges, heighwayCurve, heighwaySubdivide_apply,
      edgeVectors_heighwaySubdivideAux, ← ih]
    have hfn :
        (fun p : ℂ × Bool ↦
          if p.2 then [((1 - Complex.I) / 2) * p.1, ((1 + Complex.I) / 2) * p.1]
          else [((1 + Complex.I) / 2) * p.1, ((1 - Complex.I) / 2) * p.1]) =
        fun p : ℂ × Bool ↦
          [if p.2 then ((1 - Complex.I) / 2) * p.1 else ((1 + Complex.I) / 2) * p.1,
           if p.2 then ((1 + Complex.I) / 2) * p.1 else ((1 - Complex.I) / 2) * p.1] := by
      funext p; cases p.2 <;> rfl
    rw [hfn, zipAltBool_flatMap_pair]
    generalize heighwayOrientedEdges j = es
    induction es with
    | nil => rfl
    | cons p es ihes =>
      rcases p with ⟨e, ang, b⟩
      cases b <;> simp [heighwaySubdivideOrientedEdges, ihes]

private theorem heighwayOrientedEdges_fst (j : ℕ) :
    (heighwayOrientedEdges j).map Prod.fst = edgeVectors (heighwayCurve j) := by
  have h := congrArg (List.map Prod.fst) (heighwayOrientedEdges_map_fst_dir j)
  simpa [List.map_map, Function.comp_def, zipAltBool_map_fst] using h

private theorem heighwayOrientedTurnCounts_length (es : List (ℂ × ℤ × Bool)) :
    ((orientedTurnCounts (es.map (fun x ↦ (x.1, x.2.1)))).map (· % 4)).length =
      es.length - 1 := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    cases es with
    | nil => rfl
    | cons q rest => simp [orientedTurnCounts_cons_cons] at ih ⊢; omega

private theorem heighwayEdgeVectors_length (pts : List ℂ) :
    (edgeVectors pts).length = pts.length - 1 := by
  induction pts with
  | nil => rfl
  | cons P rest ih =>
    cases rest with
    | nil => rfl
    | cons Q rest => simp [edgeVectors_cons_cons] at ih ⊢; omega

private theorem heighwayEdgeVectors_getElem (pts : List ℂ) (k : ℕ) (hk : k + 1 < pts.length) :
    (edgeVectors pts)[k]'(by rw [heighwayEdgeVectors_length]; omega) = pts[k + 1] - pts[k] := by
  induction pts generalizing k with
  | nil => simp at hk
  | cons P rest ih =>
    cases rest with
    | nil => simp at hk
    | cons Q rest =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : k + 1 < (Q :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
        exact ih k hk'

private theorem validHeighwayChain_getElem {b : Bool} {es : List (ℂ × ℤ × Bool)}
    (h : ValidHeighwayChain b es) (k : ℕ) (hk : k + 1 < es.length) :
    es[k].1 ≠ 0 ∧ es[k + 1].1 ≠ 0 ∧
      es[k + 1].1 / es[k].1 =
        Complex.I ^
          (((orientedTurnCounts (es.map (fun x ↦ (x.1, x.2.1)))).map (· % 4))[k]'(by
            rw [heighwayOrientedTurnCounts_length]; omega)) := by
  induction es generalizing b k with
  | nil => simp at hk
  | cons p es ih =>
    rcases p with ⟨e₁, ang₁, dir₁⟩
    cases es with
    | nil => simp at hk
    | cons q rest =>
      rcases q with ⟨e₂, ang₂, dir₂⟩
      rcases h with ⟨_, he₁, _, hrat, hrest⟩
      cases k with
      | zero =>
        have he₂ : e₂ ≠ 0 := by
          cases rest with | nil => exact hrest.2 | cons r rest' => exact hrest.2.1
        exact ⟨he₁, he₂, hrat⟩
      | succ k =>
        have hk' : k + 1 < ((e₂, ang₂, dir₂) :: rest).length := by
          simp only [List.length_cons] at hk ⊢; omega
        exact ih hrest k hk'

private theorem heighwayCurve_head_two (j : ℕ) :
    ∃ q rest, heighwayCurve j = 0 :: q :: rest ∧ q = ((1 - Complex.I) / 2) ^ j := by
  induction j with
  | zero => exact ⟨1, [], rfl, (pow_zero _).symm⟩
  | succ j ih =>
    rcases ih with ⟨q, rest, hcurve, rfl⟩
    refine ⟨heighwayMidpointRight 0 (((1 - Complex.I) / 2) ^ j),
      heighwaySubdivideAux false (((1 - Complex.I) / 2) ^ j :: rest), ?_, ?_⟩
    · simp only [heighwayCurve, heighwaySubdivide_apply, hcurve, heighwaySubdivideAux,
        ↓reduceIte, Bool.not_true]
    · simp only [heighwayMidpointRight_apply, zero_add, sub_zero]
      rw [pow_succ']; ring

/-! ### Connecting `oddPartSeq` to the Heighway Dragon -/

/-- Every odd positive integer `2 * m + 1` reduces modulo `4` to `1` when `m` is even and `3`
when `m` is odd (`primefactors.tex:931–935`). -/
theorem odd_mod_four_eq (m : ℕ) :
    (2 * m + 1) % 4 = if m % 2 = 0 then 1 else 3 := by
  by_cases hm : m % 2 = 0 <;> simp [hm] <;> omega

/-- At 1-based index `1 ≤ i ≤ 2 ^ j - 1`, `(heighwayTurns j)[i - 1]` equals `oddPart i % 4`
(`primefactors.tex:893–939`). -/
theorem heighwayTurns_getElem_eq_oddPart_mod_four (j i : ℕ) (hi1 : 1 ≤ i) (hij : i ≤ 2 ^ j - 1) :
    (heighwayTurns j)[i - 1]'(by rw [heighwayTurns_length]; omega) = oddPart i % 4 := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : i ≠ 0)
  rw [oddPart_two_pow_mul_odd ho]
  induction v generalizing j with
  | zero =>
    obtain ⟨m, rfl⟩ := ho
    simp only [pow_zero, one_mul] at hi1 hij ⊢
    cases j with
    | zero => simp at hij
    | succ j =>
      have hm_lt : m + 1 < (heighwayRawIter j).length := by
        rw [heighwayRawIter_length]; rw [pow_succ'] at hij; omega
      have hidx : 2 * m + 1 - 1 = 2 * m := by omega
      have hraw := heighwayRawIter_getElem_turns (n := j + 1) (i := 2 * m + 1)
        (by omega) hij
      simp only [hidx] at hraw ⊢
      rw [← hraw]
      simp only [heighwayRawIter, heighwayInsert_apply]
      rw [heighwayInsertAux_getElem_two_mul_add_one true (heighwayRawIter j) m hm_lt]
      simp only [↓reduceIte, odd_mod_four_eq]
  | succ v ih =>
    have ho_pos : 1 ≤ o := ho.pos
    have hprod_pos : 1 ≤ 2 ^ v * o := Nat.mul_pos Nat.one_le_two_pow ho_pos
    cases j with
    | zero =>
      simp only [pow_zero, Nat.sub_self] at hij
      have hpos : 1 ≤ 2 ^ (v + 1) * o := Nat.mul_pos Nat.one_le_two_pow ho_pos
      omega
    | succ j =>
      have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
      have h1 : 2 ^ (v + 1) * o = 2 * (2 ^ v * o) := by rw [pow_succ', mul_assoc]
      have hij' : 2 ^ v * o ≤ 2 ^ j - 1 := by omega
      have hk_lt : 2 ^ v * o < (heighwayRawIter j).length := by
        rw [heighwayRawIter_length]; omega
      have hidx : 2 ^ (v + 1) * o - 1 = 2 * (2 ^ v * o) - 1 := by rw [h1]
      have hraw := heighwayRawIter_getElem_turns (n := j + 1) (i := 2 * (2 ^ v * o))
        (by omega) (by omega)
      simp only [hidx]
      rw [← hraw]
      simp only [heighwayRawIter, heighwayInsert_apply]
      rw [heighwayInsertAux_getElem_two_mul true (heighwayRawIter j) (2 ^ v * o) hk_lt,
        heighwayRawIter_getElem_turns hprod_pos hij', ih j hprod_pos hij']

private theorem list_isPrefix_of_getElem {l₁ l₂ : List ℕ} (hlen : l₁.length ≤ l₂.length)
    (h : ∀ m (hm : m < l₁.length), l₁[m] = l₂[m]'(lt_of_lt_of_le hm hlen)) :
    l₁ <+: l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.nil_prefix
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons y ys =>
      have hxy : x = y := h 0 (Nat.succ_pos _)
      subst hxy
      refine List.cons_prefix_cons.mpr ⟨rfl, ih (by simp at hlen; omega) fun m hm ↦ ?_⟩
      simpa using h (m + 1) (Nat.succ_lt_succ hm)

/-- Every `heighwayTurns j` is a prefix of `heighwayTurns n` whenever `j ≤ n`. -/
theorem heighwayTurns_isPrefix {j n : ℕ} (hjn : j ≤ n) :
    heighwayTurns j <+: heighwayTurns n := by
  have hpow : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hjn
  have hlen : (heighwayTurns j).length ≤ (heighwayTurns n).length := by
    rw [heighwayTurns_length, heighwayTurns_length]; omega
  refine list_isPrefix_of_getElem hlen fun m hm ↦ ?_
  have hm_j : m < 2 ^ j - 1 := by rwa [heighwayTurns_length] at hm
  have hm_n : m < 2 ^ n - 1 := by omega
  have h1 : (heighwayTurns j)[m]'hm = oddPart (m + 1) % 4 := by
    simpa using heighwayTurns_getElem_eq_oddPart_mod_four j (m + 1) (Nat.succ_pos m) (by omega)
  have h2 : (heighwayTurns n)[m]'(lt_of_lt_of_le hm hlen) = oddPart (m + 1) % 4 := by
    simpa using heighwayTurns_getElem_eq_oddPart_mod_four n (m + 1) (Nat.succ_pos m) (by omega)
  exact h1.trans h2.symm

private theorem heighway_nat_le_two_pow_sub_one (n : ℕ) : n ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- The infinite 1-indexed Heighway Dragon turn sequence (`primefactors.tex:830–838`). -/
@[expose] def heighwayTurnSeq (i : ℕ+) : ℕ :=
  (heighwayTurns (i : ℕ))[(i : ℕ) - 1]'(by
    rw [heighwayTurns_length]
    have hi : 1 ≤ (i : ℕ) := i.pos
    have hbound := heighway_nat_le_two_pow_sub_one (i : ℕ)
    omega)

/-- Unapplied unfolding lemma for `heighwayTurnSeq`. -/
theorem heighwayTurnSeq_def :
    heighwayTurnSeq = fun i : ℕ+ ↦
      (heighwayTurns (i : ℕ))[(i : ℕ) - 1]'(by
        rw [heighwayTurns_length]
        have hi : 1 ≤ (i : ℕ) := i.pos
        have hbound := heighway_nat_le_two_pow_sub_one (i : ℕ)
        omega) := rfl

/-- Evaluation of `heighwayTurnSeq` at `i : ℕ+`. -/
@[simp]
theorem heighwayTurnSeq_apply (i : ℕ+) :
    heighwayTurnSeq i =
      (heighwayTurns (i : ℕ))[(i : ℕ) - 1]'(by
        rw [heighwayTurns_length]
        have hi : 1 ≤ (i : ℕ) := i.pos
        have hbound := heighway_nat_le_two_pow_sub_one (i : ℕ)
        omega) := rfl

/-- Any entry `1 ≤ i ≤ 2 ^ j - 1` of `heighwayTurns j` equals
`heighwayTurnSeq (Nat.toPNat i hi)`. -/
theorem heighwayTurns_getElem_eq_heighwayTurnSeq {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ 2 ^ j - 1) :
    (heighwayTurns j)[i - 1]'(by rw [heighwayTurns_length]; omega) =
      heighwayTurnSeq (Nat.toPNat i hi) := by
  rw [heighwayTurnSeq_apply]
  by_cases hji : j ≤ i
  · exact (heighwayTurns_isPrefix hji).getElem (by rw [heighwayTurns_length]; omega)
  · exact ((heighwayTurns_isPrefix (by omega : i ≤ j)).getElem
      (by rw [heighwayTurns_length]; have := heighway_nat_le_two_pow_sub_one i; omega)).symm

/-- At every interior vertex `k + 1` of `heighwayCurve j`, the incoming edge vector `V - P` is
nonzero and the outgoing edge vector `Q - V` equals `Complex.I ^ (heighwayTurns j)[k] * (V - P)`.
-/
theorem heighwayCurve_interior_edge_ratio (j k : ℕ) (hk : k < (heighwayTurns j).length) :
    let pts := heighwayCurve j
    have hk2 : k + 2 < pts.length := by
      dsimp only [pts]
      have hor := heighwayOrientedTurnCounts_length (heighwayOrientedEdges j)
      rw [heighwayCurve_orientedTurnCounts_eq_heighwayTurns] at hor
      have hf := congrArg List.length (heighwayOrientedEdges_fst j)
      rw [List.length_map, heighwayEdgeVectors_length] at hf
      omega
    pts[k + 1] - pts[k] ≠ 0 ∧
      pts[k + 2] - pts[k + 1] = Complex.I ^ ((heighwayTurns j)[k]) * (pts[k + 1] - pts[k]) := by
  intro pts hk2
  have hk1 : k + 1 < (heighwayOrientedEdges j).length := by
    have hor := heighwayOrientedTurnCounts_length (heighwayOrientedEdges j)
    rw [heighwayCurve_orientedTurnCounts_eq_heighwayTurns] at hor
    omega
  obtain ⟨he1, _, hrat⟩ := validHeighwayChain_getElem (heighwayOrientedEdges_valid j) k hk1
  have hf : (heighwayOrientedEdges j).map Prod.fst = edgeVectors pts :=
    heighwayOrientedEdges_fst j
  have hlen_e : (edgeVectors pts).length = (heighwayOrientedEdges j).length := by
    rw [← hf, List.length_map]
  have he_k : (heighwayOrientedEdges j)[k].1 = pts[k + 1] - pts[k] := by
    have h1 := congrArg (fun l : List ℂ ↦ l[k]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk1),
      List.getElem?_eq_getElem (by omega : k < (edgeVectors pts).length),
      Option.map_some, Option.some.injEq] at h1
    rw [h1, heighwayEdgeVectors_getElem pts k (by omega)]
  have he_k1 : (heighwayOrientedEdges j)[k + 1].1 = pts[k + 2] - pts[k + 1] := by
    have h1 := congrArg (fun l : List ℂ ↦ l[k + 1]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem (by omega : k + 1 < (edgeVectors pts).length),
      Option.map_some, Option.some.injEq] at h1
    rw [h1, heighwayEdgeVectors_getElem pts (k + 1) hk2]
  have hturn :
      ((orientedTurnCounts ((heighwayOrientedEdges j).map (fun x ↦ (x.1, x.2.1)))).map
        (· % 4))[k]'(by
          rw [heighwayCurve_orientedTurnCounts_eq_heighwayTurns]; exact hk) =
      (heighwayTurns j)[k] := by
    simp [heighwayCurve_orientedTurnCounts_eq_heighwayTurns]
  rw [he_k] at he1 hrat
  rw [he_k1, hturn] at hrat
  exact ⟨he1, (div_eq_iff he1).mp hrat⟩

/-- Every vertex of the geometric paper-folding curve `heighwayCurve j` equals
`((1 - Complex.I) / 2) ^ j` times the corresponding vertex of `turtleWalkRightAngle` for
`heighwayTurnSeq` (`primefactors.tex:734–838`). -/
theorem heighwayCurve_getElem_eq_scaled_turtleWalk (j k : ℕ)
    (hk : k < (heighwayCurve j).length) :
    (heighwayCurve j)[k]'hk =
      ((1 - Complex.I) / 2) ^ j *
        turtleWalkRightAngle heighwayTurnSeq (2 ^ j)
          ⟨k, lt_of_lt_of_eq hk (heighwayCurve_length j)⟩ := by
  let pts := heighwayCurve j
  let c : ℂ := ((1 - Complex.I) / 2) ^ j
  have hmain : ∀ m : ℕ,
      (∀ hm : m < pts.length,
        pts[m]'hm = c * (turtleStateRightAngle heighwayTurnSeq m).1) ∧
      (∀ hm1 : m + 1 < pts.length,
        pts[m + 1]'hm1 - pts[m]'(Nat.lt_of_succ_lt hm1) =
          c * (turtleStateRightAngle heighwayTurnSeq m).2) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨q, rest, hcurve, hq⟩ := heighwayCurve_head_two j
      refine ⟨fun hm ↦ ?_, fun hm1 ↦ ?_⟩
      · simp only [pts, hcurve, List.getElem_cons_zero, turtleStateRightAngle_zero, mul_zero]
      · simp only [pts, hcurve, List.getElem_cons_succ, List.getElem_cons_zero, hq,
          sub_zero, turtleStateRightAngle_zero, mul_one, c]
    | succ m ih =>
      obtain ⟨ih_pos, ih_edge⟩ := ih
      refine ⟨fun hm ↦ ?_, fun hm1 ↦ ?_⟩
      · have hprev_edge := ih_edge hm
        have hprev_pos := ih_pos (Nat.lt_of_succ_lt hm)
        calc pts[m + 1]'hm
            = pts[m]'(Nat.lt_of_succ_lt hm) +
                (pts[m + 1]'hm - pts[m]'(Nat.lt_of_succ_lt hm)) := by ring
          _ = c * (turtleStateRightAngle heighwayTurnSeq m).1 +
                c * (turtleStateRightAngle heighwayTurnSeq m).2 := by rw [hprev_edge, hprev_pos]
          _ = c * (turtleStateRightAngle heighwayTurnSeq (m + 1)).1 := by
              simp only [turtleStateRightAngle_succ]; ring
      · have hlen : pts.length = 2 ^ j + 1 := heighwayCurve_length j
        have hm_iter : m < (heighwayTurns j).length := by rw [heighwayTurns_length]; omega
        have hratio := (heighwayCurve_interior_edge_ratio j m hm_iter).2
        have hm_bound : m + 1 ≤ 2 ^ j - 1 := by rw [heighwayTurns_length] at hm_iter; omega
        have hturn : (heighwayTurns j)[m]'hm_iter = heighwayTurnSeq ⟨m + 1, Nat.succ_pos m⟩ :=
          heighwayTurns_getElem_eq_heighwayTurnSeq (Nat.succ_pos m) hm_bound
        have hprev_edge := ih_edge (Nat.lt_of_succ_lt hm1)
        calc pts[m + 2]'hm1 - pts[m + 1]'(Nat.lt_of_succ_lt hm1)
            = Complex.I ^ (heighwayTurns j)[m]'hm_iter *
                (pts[m + 1]'(Nat.lt_of_succ_lt hm1) -
                  pts[m]'(Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm1))) := hratio
          _ = Complex.I ^ heighwayTurnSeq ⟨m + 1, Nat.succ_pos m⟩ *
                (c * (turtleStateRightAngle heighwayTurnSeq m).2) := by
              rw [hturn, hprev_edge]
          _ = c * (turtleStateRightAngle heighwayTurnSeq (m + 1)).2 := by
              simp only [turtleStateRightAngle_succ]; ring
  simpa [turtleWalkRightAngle_apply, pts, c] using (hmain k).1 hk

/-- Every `i`-th term of the Heighway Dragon turn sequence equals `oddPartSeq i % 4`
(`primefactors.tex:830–838, 893–939`). -/
theorem heighwayTurnSeq_eq_oddPartSeq_mod_four (i : ℕ+) :
    heighwayTurnSeq i = oddPartSeq i % 4 := by
  rw [heighwayTurnSeq_apply, oddPartSeq_apply]
  exact heighwayTurns_getElem_eq_oddPart_mod_four (i : ℕ) (i : ℕ) i.pos
    (heighway_nat_le_two_pow_sub_one (i : ℕ))

/-- Interpreting `oddPartSeq` or `heighwayTurnSeq` as counterclockwise 90-degree turn counts
produces the exact same planar turtle walk (`primefactors.tex:937–939`). -/
theorem turtleWalk_oddPartSeq_eq_heighway (N : ℕ) :
    turtleWalkRightAngle oddPartSeq N = turtleWalkRightAngle heighwayTurnSeq N := by
  rw [turtleWalkRightAngle_eq_mod_four oddPartSeq N]
  congr 1
  funext i
  exact (heighwayTurnSeq_eq_oddPartSeq_mod_four i).symm

/-- Every vertex of the geometric paper-folding curve `heighwayCurve j` equals
`((1 - Complex.I) / 2) ^ j` times the corresponding vertex of `turtleWalkRightAngle` for
`oddPartSeq` (`primefactors.tex:939`). -/
theorem heighwayCurve_getElem_eq_scaled_oddPart_turtleWalk (j k : ℕ)
    (hk : k < (heighwayCurve j).length) :
    (heighwayCurve j)[k]'hk =
      ((1 - Complex.I) / 2) ^ j *
        turtleWalkRightAngle oddPartSeq (2 ^ j)
          ⟨k, lt_of_lt_of_eq hk (heighwayCurve_length j)⟩ := by
  rw [heighwayCurve_getElem_eq_scaled_turtleWalk j k hk, turtleWalk_oddPartSeq_eq_heighway]

end Papers.arxiv_2502_15743
