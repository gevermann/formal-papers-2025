module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnupriya Anupindi, Peter Kritzer,
   "Reduced digital nets", arXiv:2501.13659, https://arxiv.org/abs/2501.13659. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13659.Defs
import Papers.arxiv_2501_13659.ColRowReduced

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-Net Counterexample and Sharp Repair for Column-Row Reduced Digital Nets

This module formalizes the counterexample and sharp repair for the strict-net claim in
Section 3, Lemma 1 (`\eqref{AKeq:claim_rho_CT_strict}`) of Anupindi and Kritzer,
*Reduced digital nets* (`arXiv:2501.13659v1`):
- Source erratum on Lemma 1, second claim (`\eqref{AKeq:claim_rho_CT_strict}`): the paper asserts
  that when `P` is a strict digital `(t, m, s)`-net, `ρ_m(C̃) ≤ max(0, m - max(t, w_{s-1}))`.
  We construct an explicit counterexample over `ZMod 2` (`b = 2, m = 3, t = 2, s = 2, w = ![0, 1]`)
  derived from a digital `(2, 2)`-sequence (`colRowReduce_strict_counterexample`) where `P` is a
  strict digital `(2, 3, 2)`-net (`ρ_3(C) = 1`) yet `ρ_3(C̃) = 2 > 1 = max(0, 3 - max(2, 1))`,
  together with the sharp upper bound `linearIndepParam_colRowReduceMatrices_strict_repair`.

## Main declarations

- `Papers.arxiv_2501_13659.counterexampleSeqMatrices`,
  `Papers.arxiv_2501_13659.colRowReduce_strict_counterexample`,
  `Papers.arxiv_2501_13659.linearIndepParam_colRowReduceMatrices_strict_repair`:
  counterexample disproving `\eqref{AKeq:claim_rho_CT_strict}` and sharp repair.

## Source correspondence

- `Row_red_250123_arXiv.tex`:
  Section 3, Lemma 1 (`\eqref{AKeq:claim_rho_CT_strict}`).

## Formalization Notes

- Lemma 1 (`\eqref{AKeq:claim_rho_CT_strict}`): the strict-net upper bound
  `ρ_m(C̃_1^{(m)}, …, C̃_s^{(m)}) ≤ max{0, m - max{t, w_s}}` is false when `0 < w_s < t`. See
  `colRowReduce_strict_counterexample` and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_13659

private lemma digit_mul_pow_add_lt {b m' k r l : ℕ} (hb : 1 < b) (_hr : r < b ^ m') (hl : l < m') :
    QMC.digit b (k * b ^ m' + r) l = QMC.digit b r l := by
  rw [QMC.digit_def, QMC.digit_def]
  have hexp : b ^ m' = b ^ l * b ^ (m' - l) := by rw [← pow_add]; congr 1; omega
  have hexp2 : b ^ (m' - l) = b * b ^ (m' - l - 1) := by rw [← pow_succ']; congr 1; omega
  have hbl_pos : 0 < b ^ l := pow_pos (by omega) l
  rw [hexp, ← mul_assoc, mul_comm k (b ^ l), mul_assoc (b ^ l), Nat.mul_add_div hbl_pos,
    hexp2, ← mul_assoc, mul_comm k b, mul_assoc b, Nat.mul_add_mod]

private lemma digit_mul_pow_add_ge {b m' k r l : ℕ} (hb : 1 < b) (hr : r < b ^ m') (hl : m' ≤ l) :
    QMC.digit b (k * b ^ m' + r) l = QMC.digit b k (l - m') := by
  rw [QMC.digit_def, QMC.digit_def]
  have hexp : b ^ l = b ^ m' * b ^ (l - m') := by rw [← pow_add]; congr 1; omega
  have hbm_pos : 0 < b ^ m' := pow_pos (by omega) m'
  rw [hexp, ← Nat.div_div_eq_div_mul, mul_comm k (b ^ m'), Nat.mul_add_div hbm_pos,
    Nat.div_eq_of_lt hr, add_zero]

private lemma card_filter_mulVec_eq_target {b m : ℕ} [Fact b.Prime] {I : Type*} [Fintype I]
    {M : Matrix I (Fin m) (ZMod b)} (hsurj : M.mulVec.Surjective)
    (hcard : Fintype.card I ≤ m) (y : I → ZMod b) :
    (Finset.univ.filter fun v : Fin m → ZMod b ↦ M.mulVec v = y).card =
      b ^ (m - Fintype.card I) := by
  classical
  let : DecidableEq I := Classical.decEq I
  obtain ⟨v₀, hv₀⟩ := hsurj y
  let L : (Fin m → ZMod b) →ₗ[ZMod b] (I → ZMod b) := M.mulVecLin
  have hbij : (Finset.univ.filter fun v : Fin m → ZMod b ↦ M.mulVec v = y).card =
      (Finset.univ.filter fun w : Fin m → ZMod b ↦ M.mulVec w = 0).card := by
    refine Finset.card_bij (fun v _ ↦ v - v₀) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Matrix.mulVec_sub, hv, hv₀, sub_self]
    · intro _ _ _ _ h
      exact sub_left_inj.1 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w + v₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right w v₀⟩
      rw [Matrix.mulVec_add, hw, hv₀, zero_add]
  have hker_card : (Finset.univ.filter fun w : Fin m → ZMod b ↦ M.mulVec w = 0).card =
      Fintype.card (LinearMap.ker L) := by
    rw [Fintype.card_subtype]
    congr 1; ext w
    simp [L, LinearMap.mem_ker]
  have hrange_top : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hfin_dom : Module.finrank (ZMod b) (Fin m → ZMod b) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hfin_ran : Module.finrank (ZMod b) (LinearMap.range L) = Fintype.card I := by
    rw [hrange_top, finrank_top, Module.finrank_pi]
  have hfin_ker : Module.finrank (ZMod b) (LinearMap.ker L) = m - Fintype.card I := by omega
  rw [hbij, hker_card, Module.card_eq_pow_finrank (K := ZMod b), ZMod.card, hfin_ker]

private lemma card_filter_digitVec_eq_pred {b m : ℕ} [NeZero b] (hb : 1 < b)
    (P : (Fin m → ZMod b) → Prop) [DecidablePred P]
    [DecidablePred fun k : Fin (b ^ m) ↦ P (QMC.digitVec b m k.1)] :
    (Finset.univ.filter fun k : Fin (b ^ m) ↦ P (QMC.digitVec b m k.1)).card =
      (Finset.univ.filter P).card := by
  let e := QMC.digitVecEquiv b m hb
  refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    simpa [e] using hk
  · intro _ _ _ _ h
    exact e.injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨e.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
    have he : QMC.digitVec b m (e.symm v).1 = v := e.apply_symm_apply v
    rw [he]; exact hv

private lemma isDigitalTSSequence_of_isLinearIndepRows {b t s : ℕ} [hp : Fact b.Prime] (hs : 1 ≤ s)
    {C : Fin s → ℕ → ℕ → ZMod b} (hsupp : ∀ j r, ∃ I, ∀ i ≥ I, C j i r = 0)
    (hli : ∀ m' ≥ t, QMC.IsLinearIndepRows (fun j ↦ QMC.subMatrix (C j) m') (m' - t)) :
    QMC.IsDigitalTSSequence b t s C := by
  classical
  have : NeZero b := ⟨hp.out.ne_zero⟩
  have hnd := QMC.isDigitalSeqNonDegenerate_of_finite_col_support hp.out.one_lt hsupp
  rw [QMC.isDigitalTSSequence_iff]
  refine ⟨hnd, (QMC.isTSSequence_iff b t s (QMC.digitalSeqPoint b s C)).2 ⟨hs, fun m' hm' k ↦ ?_⟩⟩
  refine (QMC.isTMSNet_iff b t m' s _).2 ⟨hs, hm',
    fun r ↦ QMC.digitalSeqPoint_mem_halfOpenUnitCube hp.out.one_lt C hnd _, fun a d ha hd ↦ ?_⟩
  have hd_le : ∀ j, d j ≤ m' := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (hd.symm ▸ Nat.sub_le m' t)
  obtain ⟨_, hlin⟩ := hli m' hm' d hd
  let I := (j : Fin s) × Fin (d j)
  let M : Matrix I (Fin m') (ZMod b) := Matrix.of fun p r ↦
    QMC.subMatrix (C p.1) m' ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hd_le p.1)⟩ r
  obtain ⟨Mlen, hMlen⟩ :
      ∃ Mlen : ℕ, m' ≤ Mlen ∧ ∀ r : Fin (b ^ m'), k * b ^ m' + r.1 < b ^ Mlen := by
    let L := (k + 1) * b ^ m'
    have hL : L < b ^ L := Nat.lt_pow_self hp.out.one_lt
    refine ⟨max m' L, le_max_left _ _, fun r ↦ ?_⟩
    have hlt1 : k * b ^ m' + r.1 < L := by
      dsimp only [L]; have := r.2; nlinarith [pow_pos hp.out.pos m']
    exact hlt1.trans (hL.trans_le (Nat.pow_le_pow_right hp.out.pos (le_max_right _ _)))
  let offset : I → ZMod b := fun p ↦
    ∑ l ∈ Finset.Ico m' Mlen, C p.1 p.2.1 l * (QMC.digit b k (l - m') : ZMod b)
  let y : I → ZMod b := fun p ↦
    (QMC.digit b (a p.1) (d p.1 - 1 - p.2.1) : ZMod b) - offset p
  have hdig_split : ∀ (r : Fin (b ^ m')) (p : I),
      QMC.digitalSeqDigit b (C p.1) (k * b ^ m' + r.1) p.2.1 =
        M.mulVec (QMC.digitVec b m' r.1) p + offset p := by
    intro r p
    rw [QMC.digitalSeqDigit_eq_sum_range hp.out.one_lt (C p.1) (hMlen.2 r)]
    have hpart : Finset.range Mlen = Finset.range m' ∪ Finset.Ico m' Mlen := by
      ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m') (Finset.Ico m' Mlen) := by
      rw [Finset.disjoint_left]; intro l h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    · rw [Matrix.mulVec_apply, dotProduct, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [M, QMC.subMatrix_apply, QMC.digitVec_apply]
      congr 2
      exact digit_mul_pow_add_lt hp.out.one_lt r.2 l.2
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      congr 2
      exact digit_mul_pow_add_ge hp.out.one_lt r.2 (Finset.mem_Ico.1 hl).1
  have hfilt :
      Finset.univ.filter (fun r : Fin (b ^ m') ↦
          QMC.digitalSeqPoint b s C (k * b ^ m' + r.1) ∈ QMC.elemInterval b s a d) =
        Finset.univ.filter (fun r : Fin (b ^ m') ↦ M.mulVec (QMC.digitVec b m' r.1) = y) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [QMC.mem_elemInterval_iff_realDigit hp.out.one_lt ha
      (QMC.digitalSeqPoint_mem_halfOpenUnitCube hp.out.one_lt C hnd _)]
    constructor
    · intro h
      ext p
      have hdig := h p.1 p.2
      rw [QMC.digitalSeqPoint_apply,
        QMC.realDigit_digitalSeqCoord hp.out.one_lt _ _ (hnd p.1 _)] at hdig
      have hz : (QMC.digitalSeqDigit b (C p.1) (k * b ^ m' + r.1) p.2.1).val =
          ((QMC.digit b (a p.1) (d p.1 - 1 - p.2.1) : ZMod b)).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (QMC.digit_lt hp.out.pos _ _)]
        exact hdig
      have heq := ZMod.val_injective b hz
      rw [hdig_split r p] at heq
      dsimp only [y]
      exact eq_sub_of_add_eq heq
    · intro h j u
      have heq := congr_fun h ⟨j, u⟩
      dsimp only [y] at heq
      have heq2 : QMC.digitalSeqDigit b (C j) (k * b ^ m' + r.1) u.1 =
          (QMC.digit b (a j) (d j - 1 - u.1) : ZMod b) := by
        rw [hdig_split r ⟨j, u⟩, heq, sub_add_cancel]
      rw [QMC.digitalSeqPoint_apply,
        QMC.realDigit_digitalSeqCoord hp.out.one_lt _ _ (hnd j _), heq2,
        ZMod.val_natCast, Nat.mod_eq_of_lt (QMC.digit_lt hp.out.pos _ _)]
  have hcard : Fintype.card I = m' - t := by simp [I, Fintype.card_sigma, hd]
  have hsurj : M.mulVec.Surjective := hlin.mulVec_surjective
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
    card_filter_digitVec_eq_pred hp.out.one_lt (fun v ↦ M.mulVec v = y),
    card_filter_mulVec_eq_target hsurj (by rw [hcard]; omega), hcard,
    show m' - (m' - t) = t by omega]

/-- Infinite generating matrices `(C₀, C₁)` over `ZMod 2` forming a digital `(2, 2)`-sequence
whose `3 × 3` leading submatrices generate a strict digital `(2, 3, 2)`-net, while column-row
reduction with `w = ![0, 1]` increases `ρ_3` from `1` to `2`. -/
def counterexampleSeqMatrices : Fin 2 → ℕ → ℕ → ZMod 2
  | ⟨0, _⟩, 0, r => if r = 0 ∨ r = 2 then 1 else 0
  | ⟨0, _⟩, 1, r => if r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 then 1 else 0
  | ⟨0, _⟩, 2, r => if r = 2 ∨ r = 3 then 1 else 0
  | ⟨0, _⟩, i + 3, r => if r = i + 5 ∨ r = i + 7 then 1 else 0
  | ⟨1, _⟩, 0, r => if r = 0 ∨ r = 2 ∨ r = 3 then 1 else 0
  | ⟨1, _⟩, 1, r => if r = 1 then 1 else 0
  | ⟨1, _⟩, 2, r => if r = 2 ∨ r = 4 ∨ r = 6 then 1 else 0
  | ⟨1, _⟩, 3, r => if r = 4 then 1 else 0
  | ⟨1, _⟩, i + 4, r => if 6 ≤ r then (Nat.choose (r - 6) i : ZMod 2) else 0

private lemma counterexampleSeqMatrices_finite_col_support (j : Fin 2) (r : ℕ) :
    ∃ I, ∀ i ≥ I, counterexampleSeqMatrices j i r = 0 := by
  refine ⟨r + 4, fun i hi ↦ ?_⟩
  fin_cases j
  · rcases i with _ | _ | _ | k
    · omega
    · omega
    · omega
    · rcases k with _ | k' <;> simp [counterexampleSeqMatrices] <;> omega
  · rcases i with _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · simp only [counterexampleSeqMatrices]
      split_ifs with hr
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · rfl

private lemma pascal_linearIndependent (b a : ℕ) :
    LinearIndependent (ZMod 2)
      (fun (k : Fin a) (j : Fin a) ↦ (Nat.choose (b + j.1) k.1 : ZMod 2)) := by
  induction a generalizing b with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro _ _ k
    exact Fin.elim0 k
  | succ a ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcol : ∀ j : Fin (a + 1),
        ∑ k : Fin (a + 1), c k * (Nat.choose (b + j.1) k.1 : ZMod 2) = 0 := by
      intro j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc j
    have hsucc : ∀ k' : Fin a, c k'.succ = 0 := by
      have hli := Fintype.linearIndependent_iff.1 (ih b) (fun k' : Fin a ↦ c k'.succ)
      refine hli ?_
      ext j'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hdiff := sub_eq_zero.2 (congr_arg₂ (· - ·) (hcol j'.succ) (hcol j'.castSucc))
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ] at hdiff
      simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self,
        zero_add, Fin.val_succ, Fin.val_castSucc, sub_zero] at hdiff
      rw [← hdiff]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← mul_sub, ← Nat.cast_sub (Nat.choose_le_choose _ (by omega)),
        ← add_assoc b j'.1 1, Nat.choose_succ_succ (b + j'.1) k'.1, Nat.add_sub_cancel]
    intro k
    refine Fin.cases ?_ hsucc k
    have h0 := hcol 0
    rw [Fin.sum_univ_succ] at h0
    simp only [Fin.val_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      hsucc, zero_mul, Finset.sum_const_zero] at h0
    exact h0

private lemma counterexample_m3_linearIndep :
    QMC.linearIndepParam (fun j ↦ QMC.subMatrix (counterexampleSeqMatrices j) 3) = 1 := by
  let C3 : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    fun j ↦ QMC.subMatrix (counterexampleSeqMatrices j) 3
  have h1 : QMC.IsLinearIndepRows C3 1 := by
    intro dv hdv
    rw [Fin.sum_univ_two] at hdv
    have hdv0_le : dv 0 ≤ 1 := by omega
    have hdv1_le : dv 1 ≤ 1 := by omega
    have hd_le : ∀ j, dv j ≤ 3 := fun j ↦ by fin_cases j <;> dsimp <;> omega
    refine ⟨hd_le, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h0 := congr_fun hc 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_sigma, Fin.sum_univ_two] at h0
    rcases p with ⟨j, i⟩
    fin_cases j
    · dsimp only [Fin.zero_eta] at i ⊢
      have hi0 : i.1 = 0 := by have := i.2; omega
      have hdv1 : dv 1 = 0 := by have := i.2; omega
      have hsum1 : ∑ x : Fin (dv 1), c ⟨1, x⟩ * C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 0 =
          0 := Finset.sum_eq_zero fun x _ ↦ by have := x.2; omega
      have hsum0 : ∑ x : Fin (dv 0), c ⟨0, x⟩ * C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 0 =
          c ⟨0, i⟩ := by
        rw [Fintype.sum_eq_single i]
        · simp [C3, QMC.subMatrix_apply, counterexampleSeqMatrices, hi0]
        · intro x hne
          have hx0 : x.1 = 0 := by have := x.2; omega
          exact absurd (Fin.ext (hx0.trans hi0.symm)) hne
      rw [hsum0, hsum1, add_zero] at h0
      exact h0
    · dsimp only [Fin.mk_one] at i ⊢
      have hi0 : i.1 = 0 := by have := i.2; omega
      have hdv0 : dv 0 = 0 := by have := i.2; omega
      have hsum0 : ∑ x : Fin (dv 0), c ⟨0, x⟩ * C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 0 =
          0 := Finset.sum_eq_zero fun x _ ↦ by have := x.2; omega
      have hsum1 : ∑ x : Fin (dv 1), c ⟨1, x⟩ * C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 0 =
          c ⟨1, i⟩ := by
        rw [Fintype.sum_eq_single i]
        · simp [C3, QMC.subMatrix_apply, counterexampleSeqMatrices, hi0]
        · intro x hne
          have hx0 : x.1 = 0 := by have := x.2; omega
          exact absurd (Fin.ext (hx0.trans hi0.symm)) hne
      rw [hsum0, zero_add, hsum1] at h0
      exact h0
  have hnot2 : ¬ QMC.IsLinearIndepRows C3 2 := by
    intro h2
    let dv : Fin 2 → ℕ := ![1, 1]
    obtain ⟨_, hli⟩ := h2 dv (by simp [dv])
    rw [Fintype.linearIndependent_iff] at hli
    let c : (j : Fin 2) × Fin (dv j) → ZMod 2 := fun _ ↦ 1
    have hc : ∑ p : (j : Fin 2) × Fin (dv j),
        c p • (C3 p.1).row ⟨p.2.1, by
          rcases p with ⟨j, i⟩
          fin_cases j
          · dsimp only [Fin.zero_eta] at i ⊢
            have hi := i.2; simp only [dv, Matrix.cons_val_zero] at hi; omega
          · dsimp only [Fin.mk_one] at i ⊢
            have hi := i.2; simp [dv] at hi; omega⟩ = 0 := by
      ext r
      fin_cases r
      · simp only [Fin.zero_eta, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, Fintype.sum_sigma, Fin.sum_univ_two, c, C3, QMC.subMatrix_apply,
          counterexampleSeqMatrices, one_mul]
        decide
      · simp only [Fin.mk_one, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, Fintype.sum_sigma, Fin.sum_univ_two, c, C3, QMC.subMatrix_apply,
          counterexampleSeqMatrices, one_mul]
        decide
      · simp only [Fin.reduceFinMk, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
          Pi.zero_apply, Fintype.sum_sigma, Fin.sum_univ_two, c, C3, QMC.subMatrix_apply,
          counterexampleSeqMatrices, one_mul]
        decide
    have h10 := hli c hc ⟨0, ⟨0, by simp [dv]⟩⟩
    simp [c] at h10
  have hle1 : QMC.linearIndepParam C3 ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ QMC.linearIndepParam C3 := by omega
    exact hnot2 ((QMC.isLinearIndepRows_iff_le_linearIndepParam (by omega) C3 2).2 hge2)
  exact le_antisymm hle1
    ((QMC.isLinearIndepRows_iff_le_linearIndepParam (by omega) C3 1).1 h1)

private lemma counterexample_m_ge_4_linearIndep (m' : ℕ) (hm' : 4 ≤ m') :
    QMC.IsLinearIndepRows (fun j ↦ QMC.subMatrix (counterexampleSeqMatrices j) m') (m' - 2) := by
  intro dv hdv
  rw [Fin.sum_univ_two] at hdv
  have hd_le : ∀ j, dv j ≤ m' := fun j ↦ by fin_cases j <;> dsimp <;> omega
  refine ⟨hd_le, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have hcol : ∀ col : Fin m',
      (∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 col.1) +
      (∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 col.1) = 0 := by
    intro col
    have h := congr_fun hc col
    simpa [Fintype.sum_sigma, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      QMC.subMatrix_apply] using h
  have hrel_0 : (if h : 0 < dv 0 then c ⟨0, ⟨0, h⟩⟩ else 0) =
      (if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) := by
    have h0c := hcol ⟨0, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 0 =
        if h : 0 < dv 0 then c ⟨0, ⟨0, h⟩⟩ else 0 := by
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨0, h⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | k, _⟩
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | _ | _ | k, hi⟩ <;> omega
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 0 =
        if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0 := by
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨0, h⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | _ | k, _⟩
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | _ | _ | k, hi⟩ <;> omega
    rw [hs0, hs1] at h0c
    exact CharTwo.add_eq_zero.1 h0c
  have hrel_1 : (if h : 1 < dv 0 then c ⟨0, ⟨1, h⟩⟩ else 0) =
      (if h : 1 < dv 1 then c ⟨1, ⟨1, h⟩⟩ else 0) := by
    have h1c := hcol ⟨1, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 1 =
        if h : 1 < dv 0 then c ⟨0, ⟨1, h⟩⟩ else 0 := by
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨1, h⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | k, _⟩
          · simp [counterexampleSeqMatrices]
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | _ | _ | k, hi⟩
        · simp [counterexampleSeqMatrices]
        · exfalso; omega
        · simp [counterexampleSeqMatrices]
        · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 1 =
        if h : 1 < dv 1 then c ⟨1, ⟨1, h⟩⟩ else 0 := by
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨1, h⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | _ | k, _⟩
          · simp [counterexampleSeqMatrices]
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | _ | _ | _ | k, hi⟩ <;> simp [counterexampleSeqMatrices]; omega
    rw [hs0, hs1] at h1c
    exact CharTwo.add_eq_zero.1 h1c
  have hrel_2 : (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) =
      (if h : 2 < dv 1 then c ⟨1, ⟨2, h⟩⟩ else 0) := by
    have h2c := hcol ⟨2, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 2 =
        (if h : 0 < dv 0 then c ⟨0, ⟨0, h⟩⟩ else 0) +
          (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) := by
      have ha : ∀ i : Fin (dv 0), i.1 ≠ 0 → i.1 ≠ 2 →
          c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 2 = 0 := by
        intro i hi0 hi2
        rcases i with ⟨_ | _ | _ | k, _⟩
        · exact absurd rfl hi0
        · simp [counterexampleSeqMatrices]
        · exact absurd rfl hi2
        · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 0 ∨ i.1 = 2)
        (Finset.subset_univ _)]
      · rcases Nat.eq_zero_or_pos (dv 0) with h0 | h0
        · simp [h0]
        · rcases lt_or_ge 2 (dv 0) with h2 | h2
          · have hset : (Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 0 ∨ i.1 = 2) =
                {⟨0, h0⟩, ⟨2, h2⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.sum_pair (by intro h; cases h), dite_eq_left h0, dite_eq_left h2]
            simp [counterexampleSeqMatrices]
          · have hset : (Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 0 ∨ i.1 = 2) =
                {⟨0, h0⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hset, Finset.sum_singleton, dite_eq_left h0, dite_eq_right (by omega), add_zero]
            simp [counterexampleSeqMatrices]
      · intro i _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact ha i hnot.1 hnot.2
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 2 =
        (if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) +
          (if h : 2 < dv 1 then c ⟨1, ⟨2, h⟩⟩ else 0) := by
      have ha : ∀ i : Fin (dv 1), i.1 ≠ 0 → i.1 ≠ 2 →
          c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 2 = 0 := by
        intro i hi0 hi2
        rcases i with ⟨_ | _ | _ | _ | k, _⟩ <;> simp [counterexampleSeqMatrices] at *
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 0 ∨ i.1 = 2)
        (Finset.subset_univ _)]
      · rcases Nat.eq_zero_or_pos (dv 1) with h0 | h0
        · simp [h0]
        · rcases lt_or_ge 2 (dv 1) with h2 | h2
          · have hset : (Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 0 ∨ i.1 = 2) =
                {⟨0, h0⟩, ⟨2, h2⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.sum_pair (by intro h; cases h), dite_eq_left h0, dite_eq_left h2]
            simp [counterexampleSeqMatrices]
          · have hset : (Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 0 ∨ i.1 = 2) =
                {⟨0, h0⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hset, Finset.sum_singleton, dite_eq_left h0, dite_eq_right (by omega), add_zero]
            simp [counterexampleSeqMatrices]
      · intro i _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact ha i hnot.1 hnot.2
    rw [hs0, hs1, hrel_0] at h2c
    have hcancel : (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) +
        (if h : 2 < dv 1 then c ⟨1, ⟨2, h⟩⟩ else 0) = 0 := by
      have hcomm : (if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) +
          (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) +
          ((if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) +
            (if h : 2 < dv 1 then c ⟨1, ⟨2, h⟩⟩ else 0)) =
          ((if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) +
            (if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0)) +
          ((if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) +
            (if h : 2 < dv 1 then c ⟨1, ⟨2, h⟩⟩ else 0)) := by ring
      rw [hcomm, CharTwo.add_self_eq_zero, zero_add] at h2c
      exact h2c
    exact CharTwo.add_eq_zero.1 hcancel
  have hrel_3 : (if h : 1 < dv 0 then c ⟨0, ⟨1, h⟩⟩ else 0) +
      (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) =
      (if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0) := by
    have h3c := hcol ⟨3, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 3 =
        (if h : 1 < dv 0 then c ⟨0, ⟨1, h⟩⟩ else 0) +
          (if h : 2 < dv 0 then c ⟨0, ⟨2, h⟩⟩ else 0) := by
      have ha : ∀ i : Fin (dv 0), i.1 ≠ 1 → i.1 ≠ 2 →
          c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 3 = 0 := by
        intro i hi1 hi2
        rcases i with ⟨_ | _ | _ | k, _⟩
        · simp [counterexampleSeqMatrices]
        · exact absurd rfl hi1
        · exact absurd rfl hi2
        · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 1 ∨ i.1 = 2)
        (Finset.subset_univ _)]
      · rcases le_or_gt (dv 0) 1 with hle1 | hgt1
        · have hempty : (Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 1 ∨ i.1 = 2) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]; omega
          rw [hempty, Finset.sum_empty, dite_eq_right (by omega), dite_eq_right (by omega),
            add_zero]
        · rcases lt_or_ge 2 (dv 0) with h2 | h2
          · have hset : (Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 1 ∨ i.1 = 2) =
                {⟨1, hgt1⟩, ⟨2, h2⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.sum_pair (by intro h; cases h), dite_eq_left hgt1, dite_eq_left h2]
            simp [counterexampleSeqMatrices]
          · have hset : (Finset.univ.filter fun i : Fin (dv 0) ↦ i.1 = 1 ∨ i.1 = 2) =
                {⟨1, hgt1⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hset, Finset.sum_singleton, dite_eq_left hgt1, dite_eq_right (by omega), add_zero]
            simp [counterexampleSeqMatrices]
      · intro i _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        exact ha i hnot.1 hnot.2
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 3 =
        if h : 0 < dv 1 then c ⟨1, ⟨0, h⟩⟩ else 0 := by
      split_ifs with h
      · rw [Fintype.sum_eq_single ⟨0, h⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | _ | k, _⟩
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases i with ⟨_ | _ | _ | k, hi⟩ <;> omega
    rw [hs0, hs1] at h3c
    exact CharTwo.add_eq_zero.1 h3c
  have htop_zero :
      (∀ h0 : 0 < dv 0, c ⟨0, ⟨0, h0⟩⟩ = 0) ∧
      (∀ h1 : 1 < dv 0, c ⟨0, ⟨1, h1⟩⟩ = 0) ∧
      (∀ h2 : 2 < dv 0, c ⟨0, ⟨2, h2⟩⟩ = 0) ∧
      (∀ h0 : 0 < dv 1, c ⟨1, ⟨0, h0⟩⟩ = 0) ∧
      (∀ h1 : 1 < dv 1, c ⟨1, ⟨1, h1⟩⟩ = 0) ∧
      (∀ h2 : 2 < dv 1, c ⟨1, ⟨2, h2⟩⟩ = 0) := by
    by_cases hboth2 : 2 < dv 0 ∧ 2 < dv 1
    · obtain ⟨hu2, hv2⟩ := hboth2
      have hm8 : 8 ≤ m' := by omega
      have h4c := hcol ⟨4, by omega⟩
      have hs0_4 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 4 =
          c ⟨0, ⟨1, by omega⟩⟩ := by
        rw [Fintype.sum_eq_single ⟨1, by omega⟩]
        · simp [counterexampleSeqMatrices]
        · intro i hne
          rcases i with ⟨_ | _ | _ | k, _⟩
          · simp [counterexampleSeqMatrices]
          · exact absurd rfl hne
          · simp [counterexampleSeqMatrices]
          · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
      have hs1_4 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 4 =
          c ⟨1, ⟨2, hv2⟩⟩ + (if h3 : 3 < dv 1 then c ⟨1, ⟨3, h3⟩⟩ else 0) := by
        have ha : ∀ i : Fin (dv 1), i.1 ≠ 2 → i.1 ≠ 3 →
            c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 4 = 0 := by
          intro i hi2 hi3
          rcases i with ⟨_ | _ | _ | _ | k, _⟩ <;> simp [counterexampleSeqMatrices] at *
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 2 ∨ i.1 = 3)
          (Finset.subset_univ _)]
        · rcases lt_or_ge 3 (dv 1) with h3 | h3
          · have hset : (Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 2 ∨ i.1 = 3) =
                {⟨2, hv2⟩, ⟨3, h3⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rw [hset, Finset.sum_pair (by intro h; cases h), dite_eq_left h3]
            simp [counterexampleSeqMatrices]
          · have hset : (Finset.univ.filter fun i : Fin (dv 1) ↦ i.1 = 2 ∨ i.1 = 3) =
                {⟨2, hv2⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hset, Finset.sum_singleton, dite_eq_right (by omega), add_zero]
            simp [counterexampleSeqMatrices]
        · intro i _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          exact ha i hnot.1 hnot.2
      rw [hs0_4, hs1_4] at h4c
      have heq22 : c ⟨0, ⟨2, hu2⟩⟩ = c ⟨1, ⟨2, hv2⟩⟩ := by
        have := hrel_2; rw [dite_eq_left hu2, dite_eq_left hv2] at this; exact this
      let a := dv 0 - 3
      let b := dv 1 - 4
      have hli := Fintype.linearIndependent_iff.1 (pascal_linearIndependent (a + 1) b)
        (fun l : Fin b ↦ c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩)
      have hc1_tail : ∀ l : Fin b, c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩ = 0 := by
        refine hli ?_
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
        have hcol_lt : 7 + a + j.1 < m' := by
          have := j.2
          dsimp only [a, b] at *
          omega
        have hjc := hcol ⟨7 + a + j.1, hcol_lt⟩
        have hs0' : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 (7 + a + j.1) =
            0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases i with ⟨_ | _ | _ | k, hi⟩
          · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
          · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
          · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
          · rcases k with _ | k' <;> simp [counterexampleSeqMatrices] <;>
              dsimp only [a] at * <;> omega
        have hs1' : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 (7 + a + j.1) =
            ∑ l : Fin b, c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩ *
              (Nat.choose (a + 1 + j.1) l.1 : ZMod 2) := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun l : Fin b ↦
              (⟨l.1 + 4, by have := l.2; omega⟩ : Fin (dv 1))) (Finset.subset_univ _)]
          · rw [Finset.sum_image (by intro _ _ _ _ h; exact Fin.ext (by injection h; omega))]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [counterexampleSeqMatrices, show 6 ≤ 7 + a + j.1 by omega, ↓reduceIte,
              show 7 + a + j.1 - 6 = a + 1 + j.1 by omega]
          · intro i _ hnot
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
            · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
            · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
            · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
            · exfalso
              apply hnot
              refine Finset.mem_image.2 ⟨⟨l, by dsimp only [b]; omega⟩, Finset.mem_univ _,
                Fin.ext rfl⟩
        rw [hs0', zero_add, hs1'] at hjc
        exact hjc
      have hc0_ge3 : ∀ (d k : ℕ) (hk : k + 3 < dv 0),
          dv 0 - 1 - (k + 3) = d → c ⟨0, ⟨k + 3, hk⟩⟩ = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro k hk hd
          have hkc := hcol ⟨k + 7, by omega⟩
          have hs0' : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 (k + 7) =
              c ⟨0, ⟨k + 3, hk⟩⟩ := by
            rw [Fintype.sum_eq_single ⟨k + 3, hk⟩]
            · simp [counterexampleSeqMatrices]
            · intro i hne
              rcases i with ⟨_ | _ | _ | l, hi⟩
              · simp [counterexampleSeqMatrices]
              · simp [counterexampleSeqMatrices]
              · simp [counterexampleSeqMatrices]
              · by_cases hlk : l = k
                · subst hlk
                  exact False.elim (hne (Fin.ext rfl))
                · by_cases hgt : k < l
                  · have hd_lt : dv 0 - 1 - (l + 3) < d := by omega
                    have hidx : (⟨l + 1 + 1 + 1, hi⟩ : Fin (dv 0)) = ⟨l + 3, hi⟩ := Fin.ext rfl
                    rw [hidx, ih (dv 0 - 1 - (l + 3)) hd_lt l hi rfl, zero_mul]
                  · simp only [counterexampleSeqMatrices]
                    split_ifs with h
                    · exfalso; omega
                    · exact mul_zero _
          have hs1' : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 (k + 7) =
              0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · simp [counterexampleSeqMatrices]
            · simp [counterexampleSeqMatrices]
            · simp [counterexampleSeqMatrices]
            · simp [counterexampleSeqMatrices]
            · rw [hc1_tail ⟨l, by dsimp only [b]; omega⟩, zero_mul]
          rw [hs0', hs1', add_zero] at hkc
          exact hkc
      have hc12_zero : c ⟨1, ⟨2, hv2⟩⟩ = 0 := by
        have h6c := hcol ⟨6, by omega⟩
        have hs0_6 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 6 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases i with ⟨_ | _ | _ | l, hi⟩
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · have hidx : (⟨l + 1 + 1 + 1, hi⟩ : Fin (dv 0)) = ⟨l + 3, hi⟩ := Fin.ext rfl
            rw [hidx, hc0_ge3 (dv 0 - 1 - (l + 3)) l hi rfl, zero_mul]
        have hs1_6 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 6 =
            c ⟨1, ⟨2, hv2⟩⟩ := by
          rw [Fintype.sum_eq_single ⟨2, hv2⟩]
          · simp [counterexampleSeqMatrices]
          · intro i hne
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · simp [counterexampleSeqMatrices]
            · simp [counterexampleSeqMatrices]
            · exact absurd rfl hne
            · simp [counterexampleSeqMatrices]
            · rw [hc1_tail ⟨l, by dsimp only [b]; omega⟩, zero_mul]
        rw [hs0_6, hs1_6, zero_add] at h6c
        exact h6c
      have hc01_zero : c ⟨0, ⟨1, by omega⟩⟩ = 0 := by
        have h5c := hcol ⟨5, by omega⟩
        have hs0_5 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 5 =
            c ⟨0, ⟨1, by omega⟩⟩ := by
          rw [Fintype.sum_eq_single ⟨1, by omega⟩]
          · simp [counterexampleSeqMatrices]
          · intro i hne
            rcases i with ⟨_ | _ | _ | l, hi⟩
            · simp [counterexampleSeqMatrices]
            · exact absurd rfl hne
            · simp [counterexampleSeqMatrices]
            · have hidx : (⟨l + 1 + 1 + 1, hi⟩ : Fin (dv 0)) = ⟨l + 3, hi⟩ := Fin.ext rfl
              rw [hidx, hc0_ge3 (dv 0 - 1 - (l + 3)) l hi rfl, zero_mul]
        have hs1_5 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 5 = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases i with ⟨_ | _ | _ | _ | l, hi⟩
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
          · simp [counterexampleSeqMatrices]
        rw [hs0_5, hs1_5, add_zero] at h5c
        exact h5c
      have hc11_zero : c ⟨1, ⟨1, by omega⟩⟩ = 0 := by
        have := hrel_1
        rw [dite_eq_left (show 1 < dv 0 by omega), dite_eq_left (show 1 < dv 1 by omega)] at this
        rw [← this, hc01_zero]
      have hc02_zero : c ⟨0, ⟨2, hu2⟩⟩ = 0 := by rw [heq22, hc12_zero]
      have hc10_zero : c ⟨1, ⟨0, by omega⟩⟩ = 0 := by
        have := hrel_3; rw [dite_eq_left (show 1 < dv 0 by omega), dite_eq_left hu2,
          dite_eq_left (show 0 < dv 1 by omega), hc01_zero, hc02_zero, zero_add] at this
        exact this.symm
      have hc00_zero : c ⟨0, ⟨0, by omega⟩⟩ = 0 := by
        have := hrel_0
        rw [dite_eq_left (show 0 < dv 0 by omega), dite_eq_left (show 0 < dv 1 by omega)] at this
        rw [this, hc10_zero]
      exact ⟨fun _ ↦ hc00_zero, fun _ ↦ hc01_zero, fun _ ↦ hc02_zero,
        fun _ ↦ hc10_zero, fun _ ↦ hc11_zero, fun _ ↦ hc12_zero⟩
    · rw [not_and_or] at hboth2
      have h2_zero : (∀ h2 : 2 < dv 0, c ⟨0, ⟨2, h2⟩⟩ = 0) ∧
          (∀ h2 : 2 < dv 1, c ⟨1, ⟨2, h2⟩⟩ = 0) := by
        rcases hboth2 with hle0 | hle1
        · refine ⟨fun h2 ↦ absurd h2 hle0, fun h2 ↦ ?_⟩
          have := hrel_2; rw [dite_eq_right hle0, dite_eq_left h2] at this; exact this.symm
        · refine ⟨fun h2 ↦ ?_, fun h2 ↦ absurd h2 hle1⟩
          have := hrel_2; rw [dite_eq_left h2, dite_eq_right hle1] at this; exact this
      have hc01_zero : ∀ h1 : 1 < dv 0, c ⟨0, ⟨1, h1⟩⟩ = 0 := by
        intro h1
        by_cases hv1 : 1 < dv 1
        · by_cases hv2' : 2 < dv 1
          · have hle0 : ¬ 2 < dv 0 := by
              rcases hboth2 with h0 | h1'
              · exact h0
              · exact absurd hv2' h1'
            have hdv0_le2 : dv 0 ≤ 2 := by omega
            have hdv1_ge3 : 3 ≤ dv 1 := hv2'
            have hm7 : 7 ≤ m' := by omega
            have h5c := hcol ⟨5, by omega⟩
            have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 5 =
                c ⟨0, ⟨1, h1⟩⟩ := by
              rw [Fintype.sum_eq_single ⟨1, h1⟩]
              · simp [counterexampleSeqMatrices]
              · intro i hne
                rcases i with ⟨_ | _ | k, hi⟩
                · simp [counterexampleSeqMatrices]
                · exact absurd rfl hne
                · omega
            have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 5 = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rcases i with ⟨_ | _ | _ | _ | k, hi⟩ <;> simp [counterexampleSeqMatrices]
            rw [hs0, hs1, add_zero] at h5c
            exact h5c
          · have hdv0_ge2 : 2 ≤ dv 0 := h1
            have hdv1_le2 : dv 1 ≤ 2 := by omega
            have hdv1_ge2 : 2 ≤ dv 1 := hv1
            have hm6 : 6 ≤ m' := by omega
            have h4c := hcol ⟨4, by omega⟩
            have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 4 =
                c ⟨0, ⟨1, h1⟩⟩ := by
              rw [Fintype.sum_eq_single ⟨1, h1⟩]
              · simp [counterexampleSeqMatrices]
              · intro i hne
                rcases i with ⟨_ | _ | _ | k, hi⟩
                · simp [counterexampleSeqMatrices]
                · exact absurd rfl hne
                · simp [counterexampleSeqMatrices]
                · rcases k with _ | k' <;> simp [counterexampleSeqMatrices]
            have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 4 = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rcases i with ⟨_ | _ | k, hi⟩
              · simp [counterexampleSeqMatrices]
              · simp [counterexampleSeqMatrices]
              · omega
            rw [hs0, hs1, add_zero] at h4c
            exact h4c
        · have := hrel_1
          rw [dite_eq_left h1, dite_eq_right hv1] at this
          exact this
      have hc11_zero : ∀ h1 : 1 < dv 1, c ⟨1, ⟨1, h1⟩⟩ = 0 := by
        intro h1
        have := hrel_1
        rw [dite_eq_left h1] at this
        split_ifs at this with h0
        · rw [← this, hc01_zero h0]
        · exact this.symm
      have hc10_zero : ∀ h0 : 0 < dv 1, c ⟨1, ⟨0, h0⟩⟩ = 0 := by
        intro h0
        have := hrel_3
        rw [dite_eq_left h0] at this
        by_cases h1 : 1 < dv 0
        · by_cases h2 : 2 < dv 0
          · rw [dite_eq_left h1, dite_eq_left h2, hc01_zero h1, h2_zero.1 h2, zero_add] at this
            exact this.symm
          · rw [dite_eq_left h1, dite_eq_right h2, hc01_zero h1, add_zero] at this
            exact this.symm
        · have h2 : ¬ 2 < dv 0 := by omega
          rw [dite_eq_right h1, dite_eq_right h2, zero_add] at this
          exact this.symm
      have hc00_zero : ∀ h0 : 0 < dv 0, c ⟨0, ⟨0, h0⟩⟩ = 0 := by
        intro h0
        have := hrel_0
        rw [dite_eq_left h0] at this
        split_ifs at this with h1
        · rw [this, hc10_zero h1]
        · exact this
      exact ⟨hc00_zero, hc01_zero, h2_zero.1, hc10_zero, hc11_zero, h2_zero.2⟩
  obtain ⟨hc00, hc01, hc02, hc10, hc11, hc12⟩ := htop_zero
  let a := dv 0 - 3
  let b := dv 1 - 4
  have hc1_tail : ∀ l : Fin b, c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩ = 0 := by
    by_cases hb0 : b = 0
    · intro l; have := l.2; omega
    · by_cases hdv0_ge4 : 4 ≤ dv 0
      · have hli := Fintype.linearIndependent_iff.1 (pascal_linearIndependent (a + 1) b)
          (fun l : Fin b ↦ c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩)
        refine hli ?_
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcol_lt : 7 + a + j.1 < m' := by
          have := j.2
          dsimp only [a, b] at *
          omega
        have hjc := hcol ⟨7 + a + j.1, hcol_lt⟩
        have hs0' : ∑ i : Fin (dv 0),
            c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 (7 + a + j.1) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases i with ⟨_ | _ | _ | k, hi⟩
          · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
          · rw [hc01 hi, zero_mul]
          · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
          · rcases k with _ | k' <;> simp [counterexampleSeqMatrices] <;>
              dsimp only [a] at * <;> omega
        have hs1' : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 (7 + a + j.1) =
            ∑ l : Fin b, c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩ *
              (Nat.choose (a + 1 + j.1) l.1 : ZMod 2) := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun l : Fin b ↦
              (⟨l.1 + 4, by have := l.2; omega⟩ : Fin (dv 1))) (Finset.subset_univ _)]
          · rw [Finset.sum_image (by intro _ _ _ _ h; exact Fin.ext (by injection h; omega))]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [counterexampleSeqMatrices, show 6 ≤ 7 + a + j.1 by omega, ↓reduceIte,
              show 7 + a + j.1 - 6 = a + 1 + j.1 by omega]
          · intro i _ hnot
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · rw [hc10 hi, zero_mul]
            · rw [hc11 hi, zero_mul]
            · rw [hc12 hi, zero_mul]
            · simp [counterexampleSeqMatrices]; dsimp only [a]; omega
            · exfalso
              apply hnot
              refine Finset.mem_image.2 ⟨⟨l, by dsimp only [b]; omega⟩, Finset.mem_univ _,
                Fin.ext rfl⟩
        rw [hs0', zero_add, hs1'] at hjc
        exact hjc
      · have hli := Fintype.linearIndependent_iff.1 (pascal_linearIndependent 0 b)
          (fun l : Fin b ↦ c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩)
        refine hli ?_
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcol_lt : 6 + j.1 < m' := by
          have := j.2
          dsimp only [b] at *
          omega
        have hjc := hcol ⟨6 + j.1, hcol_lt⟩
        have hs0' : ∑ i : Fin (dv 0),
            c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 (6 + j.1) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rcases i with ⟨_ | _ | _ | k, hi⟩
          · simp [counterexampleSeqMatrices]; omega
          · rw [hc01 hi, zero_mul]
          · simp [counterexampleSeqMatrices]; omega
          · omega
        have hs1' : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 (6 + j.1) =
            ∑ l : Fin b, c ⟨1, ⟨l.1 + 4, by have := l.2; omega⟩⟩ *
              (Nat.choose (0 + j.1) l.1 : ZMod 2) := by
          rw [← Finset.sum_subset (s₁ := Finset.univ.image fun l : Fin b ↦
              (⟨l.1 + 4, by have := l.2; omega⟩ : Fin (dv 1))) (Finset.subset_univ _)]
          · rw [Finset.sum_image (by intro _ _ _ _ h; exact Fin.ext (by injection h; omega))]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [counterexampleSeqMatrices, show 6 ≤ 6 + j.1 by omega, ↓reduceIte,
              show 6 + j.1 - 6 = 0 + j.1 by omega]
          · intro i _ hnot
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · rw [hc10 hi, zero_mul]
            · rw [hc11 hi, zero_mul]
            · rw [hc12 hi, zero_mul]
            · simp [counterexampleSeqMatrices]; omega
            · exfalso
              apply hnot
              refine Finset.mem_image.2 ⟨⟨l, by dsimp only [b]; omega⟩, Finset.mem_univ _,
                Fin.ext rfl⟩
        rw [hs0', zero_add, hs1'] at hjc
        exact hjc
  have hc13_zero : ∀ h3 : 3 < dv 1, c ⟨1, ⟨3, h3⟩⟩ = 0 := by
    intro h3
    have h4c := hcol ⟨4, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 4 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases i with ⟨_ | _ | _ | l, hi⟩
      · simp [counterexampleSeqMatrices]
      · rw [hc01 hi, zero_mul]
      · simp [counterexampleSeqMatrices]
      · rcases l with _ | l' <;> simp [counterexampleSeqMatrices]
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 4 =
        c ⟨1, ⟨3, h3⟩⟩ := by
      rw [Fintype.sum_eq_single ⟨3, h3⟩]
      · simp [counterexampleSeqMatrices]
      · intro i hne
        rcases i with ⟨_ | _ | _ | _ | l, hi⟩
        · simp [counterexampleSeqMatrices]
        · simp [counterexampleSeqMatrices]
        · rw [hc12 hi, zero_mul]
        · exact False.elim (hne (Fin.ext rfl))
        · simp [counterexampleSeqMatrices]
    rw [hs0, hs1, zero_add] at h4c
    exact h4c
  have hc03_zero : ∀ h3 : 3 < dv 0, c ⟨0, ⟨3, h3⟩⟩ = 0 := by
    intro h3
    have h5c := hcol ⟨5, by omega⟩
    have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 5 =
        c ⟨0, ⟨3, h3⟩⟩ := by
      rw [Fintype.sum_eq_single ⟨3, h3⟩]
      · simp [counterexampleSeqMatrices]
      · intro i hne
        rcases i with ⟨_ | _ | _ | l, hi⟩
        · simp [counterexampleSeqMatrices]
        · rw [hc01 hi, zero_mul]
        · simp [counterexampleSeqMatrices]
        · rcases l with _ | l'
          · exact False.elim (hne (Fin.ext rfl))
          · simp [counterexampleSeqMatrices]
    have hs1 : ∑ i : Fin (dv 1), c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 5 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases i with ⟨_ | _ | _ | _ | l, hi⟩
      · simp [counterexampleSeqMatrices]
      · simp [counterexampleSeqMatrices]
      · simp [counterexampleSeqMatrices]
      · simp [counterexampleSeqMatrices]
      · simp [counterexampleSeqMatrices]
    rw [hs0, hs1, add_zero] at h5c
    exact h5c
  rcases p with ⟨j, i⟩
  fin_cases j
  · dsimp only [Fin.zero_eta] at i ⊢
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · exact hc00 hk
    · exact hc01 hk
    · exact hc02 hk
    · rcases k with _ | k'
      · exact hc03_zero hk
      · induction k' using Nat.strong_induction_on with
        | ind k' ihk =>
          have hcol_lt : k' + 1 + 5 < m' := by omega
          have h5 := hcol ⟨k' + 1 + 5, hcol_lt⟩
          have hs0 : ∑ i : Fin (dv 0), c ⟨0, i⟩ * counterexampleSeqMatrices 0 i.1 (k' + 1 + 5) =
              c ⟨0, ⟨k' + 1 + 3, hk⟩⟩ := by
            rw [Fintype.sum_eq_single ⟨k' + 1 + 3, hk⟩]
            · simp [counterexampleSeqMatrices]
            · intro i hne
              rcases i with ⟨_ | _ | _ | l, hi⟩
              · simp [counterexampleSeqMatrices]
              · rw [hc01 hi, zero_mul]
              · simp [counterexampleSeqMatrices]
              · rcases l with _ | l'
                · rw [hc03_zero hi, zero_mul]
                · by_cases hlk : l' = k'
                  · subst hlk
                    exact False.elim (hne (Fin.ext rfl))
                  · by_cases hlk2 : l' + 2 = k'
                    · subst hlk2
                      have hidx : (⟨l' + 1 + 1 + 1 + 1, hi⟩ : Fin (dv 0)) =
                          ⟨l' + 1 + 3, hi⟩ := Fin.ext rfl
                      rw [hidx, ihk l' (by omega) hi, zero_mul]
                    · simp only [counterexampleSeqMatrices]
                      split_ifs with h
                      · exfalso; omega
                      · exact mul_zero _
          have hs1 : ∑ i : Fin (dv 1),
              c ⟨1, i⟩ * counterexampleSeqMatrices 1 i.1 (k' + 1 + 5) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rcases i with ⟨_ | _ | _ | _ | l, hi⟩
            · simp [counterexampleSeqMatrices]
            · simp [counterexampleSeqMatrices]
            · rw [hc12 hi, zero_mul]
            · rw [hc13_zero hi, zero_mul]
            · rw [hc1_tail ⟨l, by dsimp only [b]; omega⟩, zero_mul]
          rw [hs0, hs1, add_zero] at h5
          exact h5
  · dsimp only [Fin.mk_one] at i ⊢
    rcases i with ⟨_ | _ | _ | _ | k, hk⟩
    · exact hc10 hk
    · exact hc11 hk
    · exact hc12 hk
    · exact hc13_zero hk
    · exact hc1_tail ⟨k, by dsimp only [b]; omega⟩

/-- Concrete counterexample refuting Lemma 1's strict-net claim `\eqref{AKeq:claim_rho_CT_strict}`:
for `b = 2, m = 3, t = 2, s = 2, w = ![0, 1]`, `counterexampleSeqMatrices` is a digital
`(2, 2)`-sequence over `ZMod 2` whose `3 × 3` submatrices generate a strict digital `(2, 3, 2)`-net
(`ρ_3 = 1`), yet the column-row-reduced matrices satisfy
`ρ_3(C̃) = 2 > 1 = max(0, 3 - max(2, 1))`. -/
theorem colRowReduce_strict_counterexample :
    let w : Fin 2 → ℕ := ![0, 1]
    let C3 : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
      fun j ↦ QMC.subMatrix (counterexampleSeqMatrices j) 3
    QMC.IsDigitalTSSequence 2 2 2 counterexampleSeqMatrices ∧
      IsReductionIndices w ∧
      QMC.IsStrictTMSNet 2 2 3 2 (QMC.digitalNetPoint 2 3 2 C3) ∧
      QMC.linearIndepParam (colRowReduceMatrices w C3) = 2 ∧
      max 0 (3 - max 2 (w ⟨1, by omega⟩)) <
        QMC.linearIndepParam (colRowReduceMatrices w C3) := by
  intro w C3
  have hseq : QMC.IsDigitalTSSequence 2 2 2 counterexampleSeqMatrices := by
    refine isDigitalTSSequence_of_isLinearIndepRows (by omega)
      counterexampleSeqMatrices_finite_col_support fun m' hm' ↦ ?_
    rcases Nat.lt_trichotomy m' 3 with hm2 | rfl | hm4
    · have hm'2 : m' = 2 := by omega
      subst hm'2
      simpa using
        QMC.isLinearIndepRows_zero (fun j ↦ QMC.subMatrix (counterexampleSeqMatrices j) 2)
    · rw [show 3 - 2 = 1 by omega]
      exact (QMC.isLinearIndepRows_iff_le_linearIndepParam (by omega) C3 1).2
        (by rw [counterexample_m3_linearIndep])
    · exact counterexample_m_ge_4_linearIndep m' hm4
  have hw : IsReductionIndices w :=
    (isReductionIndices_iff w).2
      ⟨fun _ ↦ rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [w]⟩
  have hstrict : QMC.IsStrictTMSNet 2 2 3 2 (QMC.digitalNetPoint 2 3 2 C3) :=
    (QMC.isStrictTMSNet_digitalNetPoint_iff (by omega) C3).2
      ⟨by omega, counterexample_m3_linearIndep⟩
  have hred2 : QMC.linearIndepParam (colRowReduceMatrices w C3) = 2 := by
    have hle2 : QMC.linearIndepParam (colRowReduceMatrices w C3) ≤ 2 := by
      have := (linearIndepParam_colRowReduceMatrices_bounds hseq (by omega : 2 ≤ 3) w hw).2
      simpa [w, C3] using this
    have hge2 : QMC.IsLinearIndepRows (colRowReduceMatrices w C3) 2 := by
      intro dv hdv
      rw [Fin.sum_univ_two] at hdv
      have hdv0_le : dv 0 ≤ 2 := by omega
      have hdv1_le : dv 1 ≤ 2 := by omega
      have hd_le : ∀ j, dv j ≤ 3 := fun j ↦ by fin_cases j <;> dsimp <;> omega
      refine ⟨hd_le, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      have hcol : ∀ col : Fin 3,
          (∑ x : Fin (dv 0), c ⟨0, x⟩ *
            colRowReduceMatrices w C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ col) +
          (∑ x : Fin (dv 1), c ⟨1, x⟩ *
            colRowReduceMatrices w C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ col) = 0 := by
        intro col
        have h := congr_fun hc col
        simpa [Fintype.sum_sigma, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using h
      have h2 := hcol 2
      have h1 := hcol 1
      have h0 := hcol 0
      have hs1_2 : ∑ x : Fin (dv 1), c ⟨1, x⟩ *
          colRowReduceMatrices w C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 2 = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w]
      have hs0_2 : ∑ x : Fin (dv 0), c ⟨0, x⟩ *
          colRowReduceMatrices w C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 2 =
          ∑ x : Fin (dv 0), if x.1 = 0 then c ⟨0, x⟩ else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases x with ⟨_ | _ | k, hx⟩
        · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
            QMC.subMatrix_apply, counterexampleSeqMatrices]
        · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
            QMC.subMatrix_apply, counterexampleSeqMatrices]
        · omega
      have hc00_zero : ∀ h0 : 0 < dv 0, c ⟨0, ⟨0, h0⟩⟩ = 0 := by
        intro h0
        rw [hs0_2, hs1_2, add_zero, Fintype.sum_eq_single ⟨0, h0⟩] at h2
        · simpa using h2
        · intro x hne
          have hx0 : x.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [hx0]
      rcases p with ⟨j, i⟩
      fin_cases j
      · dsimp only [Fin.zero_eta] at i ⊢
        rcases i with ⟨_ | _ | k, hk⟩
        · exact hc00_zero hk
        · have hdv1 : dv 1 = 0 := by have := hk; omega
          have hs0_1 : ∑ x : Fin (dv 0), c ⟨0, x⟩ *
              colRowReduceMatrices w C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 1 =
              c ⟨0, ⟨1, hk⟩⟩ := by
            rw [Fintype.sum_eq_single ⟨1, hk⟩]
            · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                QMC.subMatrix_apply, counterexampleSeqMatrices]
            · intro x hne
              rcases x with ⟨_ | _ | l, _⟩
              · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                  QMC.subMatrix_apply, counterexampleSeqMatrices]
              · exact absurd rfl hne
              · omega
          have hs1_1 : ∑ x : Fin (dv 1), c ⟨1, x⟩ *
              colRowReduceMatrices w C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 1 = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by have := x.2; omega
          rw [hs0_1, hs1_1, add_zero] at h1
          exact h1
        · omega
      · dsimp only [Fin.mk_one] at i ⊢
        rcases i with ⟨_ | _ | k, hk⟩
        · have hs0_0 : ∑ x : Fin (dv 0), c ⟨0, x⟩ *
              colRowReduceMatrices w C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 0 = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rcases x with ⟨_ | _ | l, hx⟩
            · rw [hc00_zero hx, zero_mul]
            · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                QMC.subMatrix_apply, counterexampleSeqMatrices]
            · omega
          have hs1_0 : ∑ x : Fin (dv 1), c ⟨1, x⟩ *
              colRowReduceMatrices w C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 0 =
              c ⟨1, ⟨0, hk⟩⟩ := by
            rw [Fintype.sum_eq_single ⟨0, hk⟩]
            · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                QMC.subMatrix_apply, counterexampleSeqMatrices]
            · intro x hne
              rcases x with ⟨_ | _ | l, _⟩
              · exact absurd rfl hne
              · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                  QMC.subMatrix_apply, counterexampleSeqMatrices]
              · omega
          rw [hs0_0, zero_add, hs1_0] at h0
          exact h0
        · have hdv0 : dv 0 = 0 := by have := hk; omega
          have hs0_1 : ∑ x : Fin (dv 0), c ⟨0, x⟩ *
              colRowReduceMatrices w C3 0 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 0)⟩ 1 = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by have := x.2; omega
          have hs1_1 : ∑ x : Fin (dv 1), c ⟨1, x⟩ *
              colRowReduceMatrices w C3 1 ⟨x.1, Nat.lt_of_lt_of_le x.2 (hd_le 1)⟩ 1 =
              c ⟨1, ⟨1, hk⟩⟩ := by
            rw [Fintype.sum_eq_single ⟨1, hk⟩]
            · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                QMC.subMatrix_apply, counterexampleSeqMatrices]
            · intro x hne
              rcases x with ⟨_ | _ | l, _⟩
              · simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, w, C3,
                  QMC.subMatrix_apply, counterexampleSeqMatrices]
              · exact absurd rfl hne
              · omega
          rw [hs0_1, zero_add, hs1_1] at h1
          exact h1
        · omega
    exact le_antisymm hle2
      ((QMC.isLinearIndepRows_iff_le_linearIndepParam (by omega) _ 2).1 hge2)
  refine ⟨hseq, hw, hstrict, hred2, ?_⟩
  simp [w, hred2]

/-- Sharp repair for `\eqref{AKeq:claim_rho_CT_strict}`: for any strict digital `(t, m, s)`-net
derived from a digital `(t, s)`-sequence over `ZMod b` (`[Fact b.Prime]`, `m ≥ t`),
`ρ_m(C̃) ≤ max(0, m - w_{s-1})`, and when `w_{s-1} = 0` we have
`ρ_m(C̃) = max(0, m - max(t, w_{s-1}))`. -/
theorem linearIndepParam_colRowReduceMatrices_strict_repair {b t m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → ℕ → ℕ → ZMod b} (hC : QMC.IsDigitalTSSequence b t s C) (hm : t ≤ m)
    (hstrict : QMC.IsStrictTMSNet b t m s
      (QMC.digitalNetPoint b m s (fun j ↦ QMC.subMatrix (C j) m)))
    (w : Fin s → ℕ) (hw : IsReductionIndices w) :
    let wLast : Fin s := ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩
    let Cm : Fin s → Matrix (Fin m) (Fin m) (ZMod b) := fun j ↦ QMC.subMatrix (C j) m
    QMC.linearIndepParam (colRowReduceMatrices w Cm) ≤ max 0 (m - w wLast) ∧
      (w wLast = 0 →
        QMC.linearIndepParam (colRowReduceMatrices w Cm) = max 0 (m - max t (w wLast))) := by
  intro wLast Cm
  have hbds := linearIndepParam_colRowReduceMatrices_bounds hC hm w hw
  dsimp only [wLast, Cm] at hbds ⊢
  refine ⟨hbds.2, fun hw0 ↦ ?_⟩
  rw [isReductionIndices_iff] at hw
  have hred_eq : colRowReduceMatrices w Cm = Cm := by
    ext j i r
    have hwj : w j = 0 := by
      have hle := hw.2 (show j ≤ ⟨s - 1, Nat.sub_lt hC.2.one_le_dim Nat.one_pos⟩ by
        simp [Fin.le_def]; omega)
      omega
    have hi_lt : i.1 < m - min m (w j) := by have := i.2; omega
    have hr_lt : r.1 < m - min m (w j) := by have := r.2; omega
    simp [colRowReduceMatrices_apply, colRowReduceMatrix_apply, hi_lt, hr_lt]
  have hrho_strict : QMC.linearIndepParam Cm = m - t :=
    ((QMC.isStrictTMSNet_digitalNetPoint_iff hC.2.one_le_dim Cm).1 hstrict).2
  rw [hred_eq, hrho_strict, hw0]
  have ht0 : max t 0 = t := Nat.max_eq_left (Nat.zero_le t)
  rw [ht0]
  omega

end Papers.arxiv_2501_13659
