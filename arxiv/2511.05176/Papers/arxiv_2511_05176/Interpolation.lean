module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateResultantExt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2511_05176.LinearAlgebraAlg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Sudan and Guruswami--Sudan Bivariate Interpolation

Deterministic bivariate interpolation procedures in `FieldProg F` for Sudan's decoder (Section 4)
and the Guruswami--Sudan decoder (Section 5.1), together with exact weighted-monomial counting,
`Real.sqrt` ↔ `Nat.sqrt` agreement bridges, and root-containment divisibility theorems over
arbitrary fields under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.wordAgreeSet`, `Papers.arxiv_2511_05176.wordAgreement`: received-word
  agreement locus and count, with `Real.sqrt` ↔ `Nat.sqrt` bridges (`nat_gt_sqrt_iff`,
  `agree_gt_gs_sqrt_iff`, `agree_gt_sudan_sqrt_iff`).
* `Papers.arxiv_2511_05176.weightedMonomFinset`,
  `Papers.arxiv_2511_05176.sq_lt_two_mul_b_mul_card_weightedMonomFinset`: `(1, b)`-weighted
  monomial set and exact quadratic lower bound `(D + 1) ^ 2 < 2 * b * card`.
* `Papers.arxiv_2511_05176.eval_eq_zero_of_agree_gt_sudan`,
  `Papers.arxiv_2511_05176.Y_sub_C_dvd_of_agree_gt_sudan`,
  `Papers.arxiv_2511_05176.sudanInterpolateProg`: Claim 4.2 and deterministic Sudan interpolation
  (`sudanInterpolateProg_spec`, `cost_sudanInterpolateProg`, `bitCost_sudanInterpolateProg`).
* `Papers.arxiv_2511_05176.gsMult`, `Papers.arxiv_2511_05176.gsDeg`,
  `Papers.arxiv_2511_05176.gsInterpolateProg`,
  `Papers.arxiv_2511_05176.eval_eq_zero_and_Y_sub_C_dvd_of_gs`: Lemma 5.1 and Lemma 5.2
  deterministic Guruswami--Sudan interpolation and root containment (`gsInterpolateProg_spec`,
  `cost_gsInterpolateProg`, `bitCost_gsInterpolateProg`).

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  Section 4 and Section 5.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial Polynomial.Bivariate
open scoped Polynomial Polynomial.Bivariate

universe u

/-! ### 1. Received-Word Agreement and `Real.sqrt` ↔ `Nat.sqrt` Bridges -/

/-- Set of coordinate indices `j : Fin n` where `f` agrees with the received word `w`. -/
def wordAgreeSet {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ f.eval (w j).1 = (w j).2

theorem wordAgreeSet_def {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) :
    wordAgreeSet w f = Finset.univ.filter fun j ↦ f.eval (w j).1 = (w j).2 := by rfl

@[simp]
theorem mem_wordAgreeSet {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    {w : Fin n → F × F} {f : F[X]} {j : Fin n} :
    j ∈ wordAgreeSet w f ↔ f.eval (w j).1 = (w j).2 := by simp [wordAgreeSet]

/-- Number of coordinates `j : Fin n` at which `f.eval (w j).1 = (w j).2`. -/
def wordAgreement {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) : ℕ :=
  (wordAgreeSet w f).card

theorem wordAgreement_def {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) : wordAgreement w f = (wordAgreeSet w f).card := by rfl

/-- Agreement with a received word of length `n` never exceeds `n`. -/
theorem wordAgreement_le {F : Type*} [Semiring F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (f : F[X]) : wordAgreement w f ≤ n := by
  simpa [wordAgreement] using (wordAgreeSet w f).card_le_univ

/-- Exact square reformulation of `(M : ℝ).sqrt < (a : ℝ)` for natural numbers `a, M : ℕ`. -/
theorem nat_gt_sqrt_iff_sq {a M : ℕ} : (M : ℝ).sqrt < (a : ℝ) ↔ M < a ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [not_lt_of_ge (Real.sqrt_nonneg M)]
  · rw [Real.sqrt_lt (Nat.cast_nonneg M) (Nat.cast_nonneg a)]
    exact_mod_cast Iff.rfl

/-- Exact `Nat.sqrt` threshold equivalence `(M : ℝ).sqrt < (a : ℝ) ↔ Nat.sqrt M + 1 ≤ a`. -/
theorem nat_gt_sqrt_iff {a M : ℕ} : (M : ℝ).sqrt < (a : ℝ) ↔ Nat.sqrt M + 1 ≤ a := by
  rw [nat_gt_sqrt_iff_sq, ← Nat.sqrt_lt']
  omega

/-- Guruswami--Sudan agreement threshold bridge holding uniformly for all `k, n, a : ℕ`
(including `k = 0`, where `Real.sqrt` of a nonpositive real and `0 - 1 : ℕ` both vanish). -/
theorem agree_gt_gs_sqrt_iff {k n a : ℕ} :
    (((k : ℝ) - 1) * (n : ℝ)).sqrt < (a : ℝ) ↔ Nat.sqrt ((k - 1) * n) + 1 ≤ a := by
  rcases k with _ | k
  · have hnp : (((0 : ℕ) : ℝ) - 1) * (n : ℝ) ≤ 0 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; linarith
    rw [Real.sqrt_eq_zero_of_nonpos hnp]
    simp only [Nat.zero_sub, zero_mul, Nat.sqrt_zero, zero_add, Nat.cast_pos]; omega
  · have hcast : (((k + 1 : ℕ) : ℝ) - 1) * (n : ℝ) = ((k * n : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Nat.add_sub_cancel, nat_gt_sqrt_iff]

/-- Sudan agreement threshold bridge holding uniformly for all `k, n, a : ℕ`. -/
theorem agree_gt_sudan_sqrt_iff {k n a : ℕ} :
    (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (a : ℝ) ↔ Nat.sqrt (2 * (k - 1) * n) + 1 ≤ a := by
  rcases k with _ | k
  · have hnp : 2 * (((0 : ℕ) : ℝ) - 1) * (n : ℝ) ≤ 0 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; linarith
    rw [Real.sqrt_eq_zero_of_nonpos hnp]
    simp only [Nat.zero_sub, mul_zero, zero_mul, Nat.sqrt_zero, zero_add, Nat.cast_pos]; omega
  · have hcast : 2 * (((k + 1 : ℕ) : ℝ) - 1) * (n : ℝ) = ((2 * k * n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, Nat.add_sub_cancel, nat_gt_sqrt_iff]

private lemma natDegree_le_pred_of_mem_degreeLT {F : Type*} [Semiring F] {f : F[X]} {k : ℕ}
    (hf : f ∈ Polynomial.degreeLT F k) : f.natDegree ≤ k - 1 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hlt : f.degree < k := Polynomial.mem_degreeLT.mp hf
    rw [Polynomial.degree_eq_natDegree hf0, Nat.cast_lt] at hlt; omega

/-! ### 2. Weighted Monomial Set, Exact Quadratic Counting, and Bivariate Jet Engine -/

/-- Finite set of exponent pairs `(i, j)` of `(1, b)`-weighted degree `i + b * j ≤ D`. -/
def weightedMonomFinset (b D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic D ×ˢ Finset.Iic (D / b)).filter fun p ↦ p.1 + b * p.2 ≤ D

theorem weightedMonomFinset_def (b D : ℕ) :
    weightedMonomFinset b D =
      (Finset.Iic D ×ˢ Finset.Iic (D / b)).filter fun p ↦ p.1 + b * p.2 ≤ D := by rfl

@[simp]
theorem mem_weightedMonomFinset {b D : ℕ} (hb : 1 ≤ b) {p : ℕ × ℕ} :
    p ∈ weightedMonomFinset b D ↔ p.1 + b * p.2 ≤ D := by
  simp only [weightedMonomFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, (Nat.le_div_iff_mul_le hb).mpr (by linarith)⟩, h⟩⟩

private def weightedMonomList (b D : ℕ) : List (ℕ × ℕ) :=
  (List.range (D / b + 1)).flatMap fun j ↦ (List.range (D - b * j + 1)).map (·, j)

private theorem nodup_weightedMonomList (b D : ℕ) : (weightedMonomList b D).Nodup := by
  rw [weightedMonomList, List.nodup_flatMap]
  refine ⟨fun j _ ↦ List.Nodup.map (fun _ _ h ↦ (Prod.mk.inj h).1) List.nodup_range, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne p hp₁ hp₂ ↦ hne ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, heq⟩ := List.mem_map.mp hp₂
  exact (Prod.mk.inj heq).2.symm

private theorem mem_weightedMonomList_iff {b D : ℕ} (hb : 1 ≤ b) {p : ℕ × ℕ} :
    p ∈ weightedMonomList b D ↔ p.1 + b * p.2 ≤ D := by
  simp only [weightedMonomList, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, i, hi, rfl⟩
    have hbj : b * j ≤ D := Nat.mul_comm j b ▸ (Nat.le_div_iff_mul_le hb).mp (Nat.le_of_lt_succ hj)
    dsimp only; omega
  · intro h
    have hj : p.2 ≤ D / b := (Nat.le_div_iff_mul_le hb).mpr (by linarith)
    exact ⟨p.2, Nat.lt_succ_of_le hj, p.1, by omega, Prod.mk.eta⟩

private theorem toFinset_weightedMonomList {b D : ℕ} (hb : 1 ≤ b) :
    (weightedMonomList b D).toFinset = weightedMonomFinset b D := by
  ext p; rw [List.mem_toFinset, mem_weightedMonomList_iff hb, mem_weightedMonomFinset hb]

private lemma length_weightedMonomList_le {b D : ℕ} (hb : 1 ≤ b) :
    (weightedMonomList b D).length ≤ (D + 1) * (D / b + 1) := by
  rw [← List.toFinset_card_of_nodup (nodup_weightedMonomList b D),
    toFinset_weightedMonomList hb, weightedMonomFinset]
  simpa using Finset.card_filter_le (Finset.Iic D ×ˢ Finset.Iic (D / b))
    (fun p ↦ p.1 + b * p.2 ≤ D)

private lemma two_mul_sum_arith (b D : ℕ) :
    ∀ L : ℕ, b * L ≤ D →
      2 * ((List.range (L + 1)).map fun j ↦ D - b * j + 1).sum =
        (L + 1) * (2 * D + 2 - b * L)
  | 0, _ => by simp; omega
  | L + 1, hL => by
    have hL' : b * L ≤ D := le_trans (Nat.mul_le_mul_left b (Nat.le_succ L)) hL
    have ih := two_mul_sum_arith b D L hL'
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.mul_add, ih]
    zify [show b * L ≤ 2 * D + 2 by omega, hL, show b * (L + 1) ≤ 2 * D + 2 by omega]
    ring

/-- Exact quadratic lower bound on the number of `(1, b)`-weighted monomials of degree `≤ D`:
for every `1 ≤ b` and `D : ℕ`, `(D + 1) ^ 2 < 2 * b * (weightedMonomFinset b D).card`. -/
theorem sq_lt_two_mul_b_mul_card_weightedMonomFinset {b D : ℕ} (hb : 1 ≤ b) :
    (D + 1) ^ 2 < 2 * b * (weightedMonomFinset b D).card := by
  have hcard : (weightedMonomFinset b D).card = (weightedMonomList b D).length := by
    rw [← toFinset_weightedMonomList hb, List.toFinset_card_of_nodup (nodup_weightedMonomList b D)]
  have hlen : (weightedMonomList b D).length =
      ((List.range (D / b + 1)).map fun j ↦ D - b * j + 1).sum := by
    simp [weightedMonomList, List.length_flatMap]
  set L := D / b
  set r := D % b
  have hdiv : b * L + r = D := Nat.div_add_mod D b
  have hr_lt : r < b := Nat.mod_lt D hb
  have hsum := two_mul_sum_arith b D L (by omega)
  have h2b : 2 * b * (weightedMonomFinset b D).card = (b * L + b) * (b * L + 2 * r + 2) := by
    calc 2 * b * (weightedMonomFinset b D).card
        = b * (2 * ((List.range (L + 1)).map fun j ↦ D - b * j + 1).sum) := by
            rw [hcard, hlen]; ring
      _ = b * ((L + 1) * (2 * D + 2 - b * L)) := by rw [hsum]
      _ = (b * L + b) * (b * L + 2 * r + 2) := by
            rw [show 2 * D + 2 - b * L = b * L + 2 * r + 2 by omega]; ring
  rw [h2b, ← hdiv]; nlinarith

private noncomputable def bivarOfMonoms {F : Type u} [Semiring F]
    (monoms : List (ℕ × ℕ)) (x : Fin monoms.length → F) : F[X][Y] :=
  ∑ col : Fin monoms.length,
    let ij := monoms[col.val]'col.isLt
    Polynomial.monomial ij.2 (Polynomial.monomial ij.1 (x col))

private theorem coeff_coeff_bivarOfMonoms {F : Type u} [Semiring F]
    {monoms : List (ℕ × ℕ)} (hnd : monoms.Nodup) (x : Fin monoms.length → F)
    (col : Fin monoms.length) :
    let ij := monoms[col.val]'col.isLt
    (((bivarOfMonoms monoms x).coeff ij.2).coeff ij.1) = x col := by
  dsimp only [bivarOfMonoms]
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single col]
  · simp
  · intro col' _ hne
    have hneq : (monoms[col'.val]'col'.isLt) ≠ (monoms[col.val]'col.isLt) := fun heq ↦
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq))
    by_cases h2 : (monoms[col'.val]'col'.isLt).2 = (monoms[col.val]'col.isLt).2
    · have h1 : (monoms[col'.val]'col'.isLt).1 ≠ (monoms[col.val]'col.isLt).1 :=
        fun h1 ↦ hneq (Prod.ext h1 h2)
      simp [Polynomial.coeff_monomial, h2, h1]
    · simp [Polynomial.coeff_monomial, h2]
  · exact fun h ↦ absurd (Finset.mem_univ col) h

private theorem bivarOfMonoms_ne_zero {F : Type u} [Semiring F]
    {monoms : List (ℕ × ℕ)} (hnd : monoms.Nodup) {x : Fin monoms.length → F} (hx : x ≠ 0) :
    bivarOfMonoms monoms x ≠ 0 := by
  intro h0; apply hx; funext col
  have hc := coeff_coeff_bivarOfMonoms hnd x col
  dsimp only at hc; rw [h0] at hc; simpa using hc.symm

private lemma weightedDeg_monomial_monomial_le {F : Type u} [Semiring F]
    (b i j : ℕ) (r : F) :
    weightedDeg 1 b (Polynomial.monomial j (Polynomial.monomial i r)) ≤ i + b * j := by
  rw [weightedDeg_le_iff]
  intro k hk
  have hne : (Polynomial.monomial j (Polynomial.monomial i r)).coeff k ≠ 0 :=
    Polynomial.mem_support_iff.mp hk
  have hkj : j = k := by by_contra h; exact hne (by simp [Polynomial.coeff_monomial, h])
  subst hkj; rw [Polynomial.coeff_monomial_same, one_mul]
  exact Nat.add_le_add_right (Polynomial.natDegree_monomial_le r) (b * j)

private theorem weightedDeg_bivarOfMonoms_le {F : Type u} [Semiring F]
    (monoms : List (ℕ × ℕ)) (x : Fin monoms.length → F) {b D : ℕ}
    (hD : ∀ p ∈ monoms, p.1 + b * p.2 ≤ D) :
    weightedDeg 1 b (bivarOfMonoms monoms x) ≤ D := by
  rw [bivarOfMonoms]
  suffices ∀ s : Finset (Fin monoms.length),
      weightedDeg 1 b (∑ col ∈ s,
        Polynomial.monomial (monoms[col.val]'col.isLt).2
          (Polynomial.monomial (monoms[col.val]'col.isLt).1 (x col))) ≤ D from this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simp
  | cons col s _ ih =>
    rw [Finset.sum_cons]
    exact (weightedDeg_add_le 1 b _ _).trans (max_le
      ((weightedDeg_monomial_monomial_le b _ _ _).trans (hD _ (List.getElem_mem col.isLt))) ih)

private theorem natDegree_bivarOfMonoms_le {F : Type u} [Semiring F]
    (monoms : List (ℕ × ℕ)) (x : Fin monoms.length → F) {dY : ℕ}
    (hdY : ∀ p ∈ monoms, p.2 ≤ dY) :
    (bivarOfMonoms monoms x).natDegree ≤ dY := by
  rw [bivarOfMonoms]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun col _ ↦
    (Polynomial.natDegree_monomial_le _).trans (hdY _ (List.getElem_mem col.isLt))

private theorem degX_bivarOfMonoms_le {F : Type u} [Semiring F]
    (monoms : List (ℕ × ℕ)) (x : Fin monoms.length → F) {dX : ℕ}
    (hdX : ∀ p ∈ monoms, p.1 ≤ dX) :
    degX (bivarOfMonoms monoms x) ≤ dX := by
  rw [bivarOfMonoms]
  suffices ∀ s : Finset (Fin monoms.length),
      degX (∑ col ∈ s,
        Polynomial.monomial (monoms[col.val]'col.isLt).2
          (Polynomial.monomial (monoms[col.val]'col.isLt).1 (x col))) ≤ dX from this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simp
  | cons col s _ ih =>
    rw [Finset.sum_cons]
    exact (degX_add_le _ _).trans (max_le ((degX_monomial_le _ _).trans
      ((Polynomial.natDegree_monomial_le _).trans (hdX _ (List.getElem_mem col.isLt)))) ih)

private lemma evalEval_finset_sum {F : Type u} [CommSemiring F] {ι : Type*}
    (s : Finset ι) (g : ι → F[X][Y]) (α β : F) :
    (∑ k ∈ s, g k).evalEval α β = ∑ k ∈ s, (g k).evalEval α β := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.evalEval_add, ih]

private lemma bivarHasseDeriv_bivarOfMonoms_evalEval {F : Type u} [CommSemiring F]
    (monoms : List (ℕ × ℕ)) (x : Fin monoms.length → F) (e₁ e₂ : ℕ) (α β : F) :
    (bivarHasseDeriv e₁ e₂ (bivarOfMonoms monoms x)).evalEval α β =
      ∑ col : Fin monoms.length,
        let ij := monoms[col.val]'col.isLt
        (((ij.1.choose e₁ * ij.2.choose e₂ : ℕ) : F) *
          α ^ (ij.1 - e₁) * β ^ (ij.2 - e₂)) * x col := by
  rw [bivarOfMonoms, map_sum, evalEval_finset_sum]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [bivarHasseDeriv_monomial, Polynomial.hasseDeriv_monomial, ← Polynomial.C_eq_natCast,
    Polynomial.C_mul_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_monomial,
    Polynomial.evalEval_pow, Polynomial.evalEval_X, Nat.cast_mul]
  ring

private def jetPairs : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 => jetPairs s ++ (List.range (s + 1)).map fun e₁ ↦ (e₁, s - e₁)

private lemma mem_jetPairs_iff {m : ℕ} {p : ℕ × ℕ} :
    p ∈ jetPairs m ↔ p.1 + p.2 < m := by
  induction m with
  | zero => simp [jetPairs]
  | succ s ih =>
    simp only [jetPairs, List.mem_append, ih, List.mem_map, List.mem_range]
    exact ⟨fun h ↦ h.elim (by omega) (fun ⟨e₁, _, heq⟩ ↦ by rw [← heq]; omega),
      fun hlt ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim Or.inl
        (fun _ ↦ Or.inr ⟨p.1, by omega, Prod.ext rfl (by omega)⟩)⟩

private lemma two_mul_length_jetPairs (m : ℕ) :
    2 * (jetPairs m).length = m * (m + 1) := by
  induction m with
  | zero => simp [jetPairs]
  | succ s ih =>
    simp only [jetPairs, List.length_append, List.length_map, List.length_range]
    linarith

private def jetEntryProg {F : Type u} [Field F] (α β : F) (e₁ e₂ i d : ℕ) : FieldProg F F :=
  (fieldPowProg α (i - e₁)).bind fun pα ↦
    (fieldPowProg β (d - e₂)).bind fun pβ ↦
      (FieldProg.mulOp (((i.choose e₁ * d.choose e₂ : ℕ) : F)) pα).bind fun t ↦
        FieldProg.mulOp t pβ

private theorem jetEntryProg_spec {F : Type u} [Field F] [DecidableEq F]
    (α β : F) (e₁ e₂ i d : ℕ) :
    (jetEntryProg α β e₁ e₂ i d).eval =
      ((i.choose e₁ * d.choose e₂ : ℕ) : F) * α ^ (i - e₁) * β ^ (d - e₂) ∧
      (jetEntryProg α β e₁ e₂ i d).cost ≤ 4 * i + 4 * d + 10 := by
  refine ⟨by simp [jetEntryProg], ?_⟩
  rw [jetEntryProg, FieldProg.cost_bind, eval_fieldPowProg,
    FieldProg.cost_bind, eval_fieldPowProg,
    FieldProg.cost_bind, FieldProg.cost_mulOp, FieldProg.eval_mulOp, FieldProg.cost_mulOp]
  have h1 := cost_fieldPowProg α (i - e₁)
  have h2 := cost_fieldPowProg β (d - e₂)
  have hl1 : Nat.log 2 (i - e₁) ≤ i := (Nat.log_le_self 2 (i - e₁)).trans (Nat.sub_le i e₁)
  have hl2 : Nat.log 2 (d - e₂) ≤ d := (Nat.log_le_self 2 (d - e₂)).trans (Nat.sub_le d e₂)
  omega

private noncomputable def jetMatrixProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (constraints : List (Fin n × (ℕ × ℕ))) (monoms : List (ℕ × ℕ)) :
    FieldProg F (Matrix (Fin constraints.length) (Fin monoms.length) F) :=
  (FieldProg.listMapProg (fun r : Fin constraints.length ↦
    let c := constraints[r.val]'r.isLt
    let pt := w c.1
    (FieldProg.listMapProg (fun col : Fin monoms.length ↦
      let ij := monoms[col.val]'col.isLt
      jetEntryProg pt.1 pt.2 c.2.1 c.2.2 ij.1 ij.2)
      (List.finRange monoms.length)).map fun row (col : Fin monoms.length) ↦
        row.getD col.val 0)
    (List.finRange constraints.length)).map fun rows ↦
      Matrix.of fun (r : Fin constraints.length) ↦ rows.getD r.val (fun _ ↦ 0)

private theorem jetMatrixProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (constraints : List (Fin n × (ℕ × ℕ))) (monoms : List (ℕ × ℕ))
    {B : ℕ} (hB : ∀ p ∈ monoms, p.1 ≤ B ∧ p.2 ≤ B) :
    ((jetMatrixProg w constraints monoms).eval =
      Matrix.of fun (r : Fin constraints.length) (col : Fin monoms.length) ↦
        let c := constraints[r.val]'r.isLt
        let ij := monoms[col.val]'col.isLt
        ((ij.1.choose c.2.1 * ij.2.choose c.2.2 : ℕ) : F) *
          (w c.1).1 ^ (ij.1 - c.2.1) * (w c.1).2 ^ (ij.2 - c.2.2)) ∧
      (jetMatrixProg w constraints monoms).cost ≤
        constraints.length * (monoms.length * (10 * (B + 1))) := by
  refine ⟨?_, ?_⟩
  · ext r col
    rw [jetMatrixProg, FieldProg.eval_map, FieldProg.eval_listMapProg]
    simp [Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem_finRange,
      (jetEntryProg_spec _ _ _ _ _ _).1]
  · rw [jetMatrixProg, FieldProg.cost_map]
    simpa using FieldProg.cost_listMapProg_le _ (List.finRange constraints.length)
      (monoms.length * (10 * (B + 1))) fun r _ ↦ by
        rw [FieldProg.cost_map]
        simpa using FieldProg.cost_listMapProg_le _ (List.finRange monoms.length)
          (10 * (B + 1)) fun col _ ↦ by
            have h := (jetEntryProg_spec (w (constraints[r.val]'r.isLt).1).1
              (w (constraints[r.val]'r.isLt).1).2
              (constraints[r.val]'r.isLt).2.1 (constraints[r.val]'r.isLt).2.2
              (monoms[col.val]'col.isLt).1 (monoms[col.val]'col.isLt).2).2
            obtain ⟨hb1, hb2⟩ := hB _ (List.getElem_mem col.isLt); omega

private noncomputable def jetInterpolateProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (monoms : List (ℕ × ℕ)) (m : ℕ) : FieldProg F F[X][Y] :=
  let constraints := (List.finRange n).flatMap fun j ↦ (jetPairs m).map (j, ·)
  (jetMatrixProg w constraints monoms).bind fun A ↦
    (solveHomogProg A).map fun optX ↦
      match optX with
      | some x => bivarOfMonoms monoms x
      | none => 1

private theorem jetInterpolateProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (monoms : List (ℕ × ℕ)) (m : ℕ)
    (hnd : monoms.Nodup) (hlt : n * (jetPairs m).length < monoms.length)
    {b D dY dX B M : ℕ}
    (hwdeg : ∀ p ∈ monoms, p.1 + b * p.2 ≤ D)
    (hdY : ∀ p ∈ monoms, p.2 ≤ dY)
    (hdX : ∀ p ∈ monoms, p.1 ≤ dX)
    (hB : ∀ p ∈ monoms, p.1 ≤ B ∧ p.2 ≤ B)
    (_hM1 : 1 ≤ M) (hcM : n * (jetPairs m).length ≤ M)
    (hmM : monoms.length ≤ M) (hBM : B + 1 ≤ M) :
    let Q := (jetInterpolateProg w monoms m).eval
    Q ≠ 0 ∧ weightedDeg 1 b Q ≤ D ∧ Q.natDegree ≤ dY ∧ degX Q ≤ dX ∧
      (∀ j : Fin n, VanishesWithMult Q (w j).1 (w j).2 m) ∧
      (jetInterpolateProg w monoms m).cost ≤ 145 * M ^ 3 := by
  set constraints := (List.finRange n).flatMap fun j ↦ (jetPairs m).map (j, ·)
  have hclen : constraints.length = n * (jetPairs m).length := by
    simp [constraints, List.length_flatMap]
  obtain ⟨hA_ev, hA_cost⟩ := jetMatrixProg_spec w constraints monoms hB
  set A := (jetMatrixProg w constraints monoms).eval
  obtain ⟨x, hx_some, hx_ne, hx_ker⟩ := solveHomogProg_isSome_of_lt A (hclen ▸ hlt)
  have hev : (jetInterpolateProg w monoms m).eval = bivarOfMonoms monoms x := by
    simp [jetInterpolateProg, constraints, A, hx_some]
  refine ⟨hev ▸ bivarOfMonoms_ne_zero hnd hx_ne,
    hev ▸ weightedDeg_bivarOfMonoms_le monoms x hwdeg,
    hev ▸ natDegree_bivarOfMonoms_le monoms x hdY,
    hev ▸ degX_bivarOfMonoms_le monoms x hdX, fun j ↦ ?_, ?_⟩
  · rw [hev, vanishesWithMult_iff]
    intro e₁ e₂ he
    have hmem : (j, (e₁, e₂)) ∈ constraints := by
      simp only [constraints, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨j, (e₁, e₂), mem_jetPairs_iff.mpr he, rfl⟩
    obtain ⟨r_idx, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hmem
    have hrow := congrFun hx_ker ⟨r_idx, hr_lt⟩
    simp only [Matrix.mulVec, dotProduct, A, hA_ev, Matrix.of_apply, Pi.zero_apply] at hrow
    rw [bivarHasseDeriv_bivarOfMonoms_evalEval]
    simpa [hr_eq] using hrow
  · have hcM' : constraints.length ≤ M := hclen ▸ hcM
    have hmat : constraints.length * (monoms.length * (10 * (B + 1))) ≤ 10 * M ^ 3 := by
      calc constraints.length * (monoms.length * (10 * (B + 1)))
          ≤ M * (M * (10 * M)) :=
            Nat.mul_le_mul hcM' (Nat.mul_le_mul hmM (Nat.mul_le_mul_left 10 hBM))
        _ = 10 * M ^ 3 := by ring
    have hsol : (solveHomogProg A).cost ≤ 135 * M ^ 3 := by
      have hs := cost_solveHomogProg A
      have h3M : constraints.length + monoms.length + 1 ≤ 3 * M := by omega
      calc (solveHomogProg A).cost
          ≤ 5 * (constraints.length + monoms.length + 1) ^ 3 := hs
        _ ≤ 5 * (3 * M) ^ 3 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h3M 3)
        _ = 135 * M ^ 3 := by ring
    rw [jetInterpolateProg, FieldProg.cost_bind, FieldProg.cost_map]
    exact (Nat.add_le_add hA_cost hsol).trans (by linarith)

private def interpMonoms (n k D : ℕ) : List (ℕ × ℕ) :=
  if k ≤ 1 then (List.range (n + 1)).map (0, ·) else weightedMonomList (k - 1) D

private lemma interpMonoms_basic (n k D : ℕ) :
    (interpMonoms n k D).Nodup ∧
      (∀ p ∈ interpMonoms n k D, p.1 + (k - 1) * p.2 ≤ D) ∧
      (∀ p ∈ interpMonoms n k D, p.1 ≤ D) ∧
      (∀ p ∈ interpMonoms n k D, p.1 ≤ n + D ∧ p.2 ≤ n + D) := by
  by_cases hk : k ≤ 1
  · have hkm1 : k - 1 = 0 := by omega
    simp only [interpMonoms, hk, ↓reduceIte]
    refine ⟨List.Nodup.map (fun _ _ h ↦ (Prod.mk.inj h).2) List.nodup_range, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; simp [hkm1]
    · intro p hp; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; simp
    · intro p hp; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hj; exact ⟨Nat.zero_le _, by omega⟩
  · have hb : 1 ≤ k - 1 := by omega
    simp only [interpMonoms, hk, ↓reduceIte]
    refine ⟨nodup_weightedMonomList (k - 1) D,
      fun p hp ↦ (mem_weightedMonomList_iff hb).mp hp,
      fun p hp ↦ by have := (mem_weightedMonomList_iff hb).mp hp; omega, fun p hp ↦ ?_⟩
    have h := (mem_weightedMonomList_iff hb).mp hp
    have hbp : p.2 ≤ (k - 1) * p.2 := Nat.le_mul_of_pos_left p.2 hb
    exact ⟨by omega, by omega⟩

/-! ### 3. Deterministic Sudan Interpolation and Claim 4.2 -/

/-- Sudan root-containment claim: if
`f ∈ Polynomial.degreeLT F k` agrees with a received word `w` (with distinct evaluation abscissae)
on strictly more than `√(2 * (k - 1) * n)` coordinates, and `R : F[X][Y]` has `(1, k - 1)`-weighted
degree `≤ Nat.sqrt (2 * (k - 1) * n)` while vanishing on every agreement point of `f`, then
`R.eval f = 0`. -/
theorem eval_eq_zero_of_agree_gt_sudan {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (hagree : (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ))
    {R : F[X][Y]}
    (hR_deg : weightedDeg 1 (k - 1) R ≤ Nat.sqrt (2 * (k - 1) * n))
    (hR_van : ∀ j ∈ wordAgreeSet w f, R.evalEval (w j).1 (w j).2 = 0) :
    R.eval f = 0 := by
  have hf_deg : f.natDegree ≤ k - 1 := natDegree_le_pred_of_mem_degreeLT hf
  have hag_nat : Nat.sqrt (2 * (k - 1) * n) + 1 ≤ wordAgreement w f :=
    agree_gt_sudan_sqrt_iff.mp hagree
  let S : Finset F := (wordAgreeSet w f).image fun j ↦ (w j).1
  have hS_card : S.card = wordAgreement w f := Finset.card_image_of_injective _ hα
  refine eval_eq_zero_of_sum_vanishesWithMult_gt_weightedDeg S (fun _ ↦ 1) hf_deg ?_ ?_
  · intro α hαS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hαS
    rw [vanishesWithMult_one_iff, mem_wordAgreeSet.mp hj]
    exact hR_van j hj
  · simp only [Finset.sum_const, smul_eq_mul, mul_one, hS_card]; omega

/-- Linear-factor divisibility form of `eval_eq_zero_of_agree_gt_sudan`: under its hypotheses,
`Y - C f` divides `R` in `F[X][Y]`. -/
theorem Y_sub_C_dvd_of_agree_gt_sudan {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (hagree : (2 * ((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ))
    {R : F[X][Y]}
    (hR_deg : weightedDeg 1 (k - 1) R ≤ Nat.sqrt (2 * (k - 1) * n))
    (hR_van : ∀ j ∈ wordAgreeSet w f, R.evalEval (w j).1 (w j).2 = 0) :
    Y - C f ∣ R :=
  Polynomial.dvd_iff_isRoot.mpr (eval_eq_zero_of_agree_gt_sudan hα hf hagree hR_deg hR_van)

/-- Deterministic Sudan interpolation step: constructs a nonzero bivariate
polynomial `Q ∈ F[X][Y]` of `(1, k - 1)`-weighted degree at most `Nat.sqrt (2 * (k - 1) * n)`
vanishing at every received point `(w j).1, (w j).2`. -/
noncomputable def sudanInterpolateProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) : FieldProg F F[X][Y] :=
  jetInterpolateProg w (interpMonoms n k (Nat.sqrt (2 * (k - 1) * n))) 1

private lemma sudan_jet_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) :
    let Q := (sudanInterpolateProg w k).eval
    let D := Nat.sqrt (2 * (k - 1) * n)
    Q ≠ 0 ∧ weightedDeg 1 (k - 1) Q ≤ D ∧ Q.natDegree ≤ n + D ∧ degX Q ≤ D ∧
      (∀ j : Fin n, Q.evalEval (w j).1 (w j).2 = 0) ∧
      (sudanInterpolateProg w k).cost ≤ 145 * (2 * (n + k + 1) ^ 2) ^ 3 := by
  set D := Nat.sqrt (2 * (k - 1) * n)
  obtain ⟨hnd, hwdeg, hdX, hB⟩ := interpMonoms_basic n k D
  have hj1 : (jetPairs 1).length = 1 := by decide
  have hD_le : D ≤ n + k :=
    (Nat.sqrt_le_sqrt (show 2 * (k - 1) * n ≤ (n + k) ^ 2 by nlinarith [Nat.sub_le k 1])).trans_eq
      (Nat.sqrt_eq' (n + k))
  have hlt : n * (jetPairs 1).length < (interpMonoms n k D).length := by
    rw [hj1, mul_one]
    by_cases hk : k ≤ 1
    · simp [interpMonoms, hk]
    · have hb : 1 ≤ k - 1 := by omega
      simp only [interpMonoms, hk, ↓reduceIte]
      have hsq1 : 2 * (k - 1) * n < (D + 1) ^ 2 := Nat.lt_succ_sqrt' (2 * (k - 1) * n)
      have hsq2 := sq_lt_two_mul_b_mul_card_weightedMonomFinset (D := D) hb
      rw [← toFinset_weightedMonomList hb,
        List.toFinset_card_of_nodup (nodup_weightedMonomList (k - 1) D)] at hsq2
      nlinarith
  have hmM : (interpMonoms n k D).length ≤ 2 * (n + k + 1) ^ 2 := by
    by_cases hk : k ≤ 1
    · simp only [interpMonoms, hk, ↓reduceIte, List.length_map, List.length_range]; nlinarith
    · have hb : 1 ≤ k - 1 := by omega
      simp only [interpMonoms, hk, ↓reduceIte]
      have h1 := length_weightedMonomList_le (D := D) hb
      have hdiv : D / (k - 1) ≤ D := Nat.div_le_self D _
      nlinarith
  obtain ⟨hne, hwd, hdegY, hdegX, hvan, hcost⟩ :=
    jetInterpolateProg_spec w (interpMonoms n k D) 1 hnd hlt hwdeg
      (fun p hp ↦ (hB p hp).2) hdX hB
      (M := 2 * (n + k + 1) ^ 2) (by nlinarith) (by rw [hj1]; nlinarith) hmM (by nlinarith)
  exact ⟨hne, hwd, hdegY, hdegX, fun j ↦ vanishesWithMult_one_iff.mp (hvan j), hcost⟩

/-- Correctness of `sudanInterpolateProg`: returns a nonzero bivariate polynomial of
`(1, k - 1)`-weighted degree `≤ Nat.sqrt (2 * (k - 1) * n)`, `Y`-degree `≤ n + D`, and `X`-degree
`≤ D` vanishing at every point of `w`. -/
theorem sudanInterpolateProg_spec {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) :
    let Q := (sudanInterpolateProg w k).eval
    Q ≠ 0 ∧ weightedDeg 1 (k - 1) Q ≤ Nat.sqrt (2 * (k - 1) * n) ∧
      Q.natDegree ≤ n + Nat.sqrt (2 * (k - 1) * n) ∧
      degX Q ≤ Nat.sqrt (2 * (k - 1) * n) ∧
      (∀ j : Fin n, Q.evalEval (w j).1 (w j).2 = 0) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := sudan_jet_spec w k; exact ⟨h1, h2, h3, h4, h5⟩

/-- Sudan interpolation `sudanInterpolateProg w k` uses at most `1160 * (n + k + 1) ^ 7` field
operations. -/
theorem cost_sudanInterpolateProg {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) :
    (sudanInterpolateProg w k).cost ≤ 1160 * (n + k + 1) ^ 7 := by
  have hp : (n + k + 1) ^ 6 ≤ (n + k + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  calc (sudanInterpolateProg w k).cost
      ≤ 145 * (2 * (n + k + 1) ^ 2) ^ 3 := (sudan_jet_spec w k).2.2.2.2.2
    _ = 1160 * (n + k + 1) ^ 6 := by ring
    _ ≤ 1160 * (n + k + 1) ^ 7 := Nat.mul_le_mul_left 1160 hp

/-- Finite-field bit-complexity bound for `sudanInterpolateProg`. -/
theorem bitCost_sudanInterpolateProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) :
    (sudanInterpolateProg w k).bitCost ≤ 1161 * (n + k + 1) ^ 7 * (fieldBitLen F) ^ 2 := by
  refine (FieldProg.bitCost_le_of_cost_le _ (cost_sudanInterpolateProg w k)).trans
    (Nat.mul_le_mul_right _ ?_)
  have h1 : 1 ≤ (n + k + 1) ^ 7 := one_le_pow₀ (by omega); linarith

/-! ### 4. Guruswami--Sudan Interpolation and Root Containment -/

/-- Multiplicity parameter `m = max 1 ((k - 1) * n)`. -/
def gsMult (n k : ℕ) : ℕ := max 1 ((k - 1) * n)

theorem gsMult_def (n k : ℕ) : gsMult n k = max 1 ((k - 1) * n) := by rfl

/-- Weighted-degree parameter `D = gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) - 1`. -/
def gsDeg (n k : ℕ) : ℕ := gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) - 1

theorem gsDeg_def (n k : ℕ) :
    gsDeg n k = gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) - 1 := by rfl

private lemma gsDeg_add_one (n k : ℕ) :
    gsDeg n k + 1 = gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) := by
  have hpos : 1 ≤ gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) :=
    Nat.mul_pos (le_max_left 1 _) (Nat.succ_pos _)
  rw [gsDeg]; omega

/-- Deterministic Guruswami--Sudan interpolation. -/
noncomputable def gsInterpolateProg {F : Type u} [Field F] {n : ℕ}
    (w : Fin n → F × F) (k : ℕ) : FieldProg F F[X][Y] :=
  jetInterpolateProg w (interpMonoms n k (gsDeg n k)) (gsMult n k)

private lemma gs_jet_spec {F : Type u} [Field F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) (hk : k < n) :
    let Q := (gsInterpolateProg w k).eval
    Q ≠ 0 ∧ weightedDeg 1 (k - 1) Q ≤ gsDeg n k ∧
      Q.natDegree ≤ n * (Nat.sqrt ((k - 1) * n) + 1) ∧ degX Q ≤ gsDeg n k ∧
      (∀ j : Fin n, VanishesWithMult Q (w j).1 (w j).2 (gsMult n k)) ∧
      (gsInterpolateProg w k).cost ≤ 145 * (2 * (n + 1) ^ 5) ^ 3 := by
  set m := gsMult n k; set D := gsDeg n k
  set s := Nat.sqrt ((k - 1) * n); set dY := n * (s + 1)
  obtain ⟨hnd, hwdeg, hdX, hB⟩ := interpMonoms_basic n k D
  have hp15 : n + 1 ≤ (n + 1) ^ 5 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (by decide : 1 ≤ 5)
  have hM1 : 1 ≤ 2 * (n + 1) ^ 5 := by omega
  by_cases hk1 : k ≤ 1
  · have hkm1 : k - 1 = 0 := by omega
    have hm1 : m = 1 := by simp [m, gsMult, hkm1]
    have hD0 : D = 0 := by simp [D, gsDeg, gsMult, hkm1]
    have hs0 : s = 0 := by simp [s, hkm1]
    have hj1 : (jetPairs m).length = 1 := by rw [hm1]; decide
    have hdY_all : ∀ p ∈ interpMonoms n k D, p.2 ≤ dY := fun p hp ↦ by
      simp only [interpMonoms, hk1, ↓reduceIte] at hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hj; simp [dY, hs0]; omega
    have hmM : (interpMonoms n k D).length ≤ 2 * (n + 1) ^ 5 := by
      simp only [interpMonoms, hk1, ↓reduceIte, List.length_map, List.length_range]; omega
    exact jetInterpolateProg_spec w (interpMonoms n k D) m hnd
      (by simp [interpMonoms, hk1, hj1]) hwdeg hdY_all hdX hB
      (M := 2 * (n + 1) ^ 5) hM1 (by rw [hj1]; omega) hmM (by rw [hD0]; omega)
  · have hb : 1 ≤ k - 1 := by omega
    set b := k - 1
    have hm_eq : m = b * n := max_eq_right (Nat.mul_pos hb (by omega))
    have hD1 : D + 1 = m * (s + 1) := gsDeg_add_one n k
    have hs_le : s ≤ n :=
      (Nat.sqrt_le_sqrt (by rw [sq]; exact Nat.mul_le_mul_right n (by omega))).trans_eq
        (Nat.sqrt_eq' n)
    have hlt : n * (jetPairs m).length < (interpMonoms n k D).length := by
      simp only [interpMonoms, hk1, ↓reduceIte]
      have hj2 := two_mul_length_jetPairs m
      have hs_sq : b * n + 1 ≤ (s + 1) ^ 2 := Nat.succ_le_succ_sqrt' (b * n)
      have hlhs : 2 * b * (n * (jetPairs m).length) ≤ (D + 1) ^ 2 := by
        calc 2 * b * (n * (jetPairs m).length)
            = (b * n) * (2 * (jetPairs m).length) := by ring
          _ = m * (m * (m + 1)) := by rw [← hm_eq, hj2]
          _ = m ^ 2 * (b * n + 1) := by rw [hm_eq]; ring
          _ ≤ m ^ 2 * (s + 1) ^ 2 := Nat.mul_le_mul_left (m ^ 2) hs_sq
          _ = (D + 1) ^ 2 := by rw [hD1]; ring
      have hrhs := sq_lt_two_mul_b_mul_card_weightedMonomFinset (D := D) hb
      rw [← toFinset_weightedMonomList hb,
        List.toFinset_card_of_nodup (nodup_weightedMonomList b D)] at hrhs
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hlhs hrhs)
    have hdY_all : ∀ p ∈ interpMonoms n k D, p.2 ≤ dY := fun p hp ↦ by
      simp only [interpMonoms, hk1, ↓reduceIte] at hp
      have h := (mem_weightedMonomList_iff hb).mp hp
      refine Nat.le_of_mul_le_mul_left (c := b) ?_ hb
      calc b * p.2 ≤ p.1 + b * p.2 := Nat.le_add_left _ _
        _ ≤ D + 1 := Nat.le_succ_of_le h
        _ = b * dY := by rw [hD1, hm_eq]; ring
    have hm_N2 : m + 1 ≤ (n + 1) ^ 2 := by
      rw [hm_eq]; have := Nat.mul_le_mul_right n (by omega : b ≤ n); nlinarith
    have hD1_N3 : D + 1 ≤ (n + 1) ^ 3 := by
      rw [hD1]
      calc m * (s + 1) ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (n + 1) ^ 3 := by ring
    have hcM : n * (jetPairs m).length ≤ 2 * (n + 1) ^ 5 := by
      have hj_le : (jetPairs m).length ≤ (n + 1) ^ 4 := by
        have hj2 := two_mul_length_jetPairs m
        have hprod := Nat.mul_le_mul (by omega : m ≤ (n + 1) ^ 2) hm_N2; nlinarith
      calc n * (jetPairs m).length ≤ (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul (by omega) hj_le
        _ ≤ 2 * (n + 1) ^ 5 := by linarith [show (n + 1) * (n + 1) ^ 4 = (n + 1) ^ 5 by ring]
    have hmM : (interpMonoms n k D).length ≤ 2 * (n + 1) ^ 5 := by
      simp only [interpMonoms, hk1, ↓reduceIte]
      have hdY_div : D / b ≤ n * (s + 1) := by
        rw [Nat.div_le_iff_le_mul_add_pred hb]
        have : D + 1 = b * (n * (s + 1)) := by rw [hD1, hm_eq]; ring
        omega
      calc (weightedMonomList b D).length
          ≤ (D + 1) * (D / b + 1) := length_weightedMonomList_le hb
        _ ≤ (n + 1) ^ 3 * (n + 1) ^ 2 := Nat.mul_le_mul hD1_N3 (by nlinarith)
        _ ≤ 2 * (n + 1) ^ 5 := by linarith [show (n + 1) ^ 3 * (n + 1) ^ 2 = (n + 1) ^ 5 by ring]
    have hD1_N5 : D + 1 ≤ (n + 1) ^ 5 :=
      hD1_N3.trans (Nat.pow_le_pow_right (by omega) (by decide))
    exact jetInterpolateProg_spec w (interpMonoms n k D) m hnd hlt hwdeg hdY_all hdX hB
      (M := 2 * (n + 1) ^ 5) hM1 hcM hmM (by omega)

/-- Guruswami--Sudan interpolation guarantee: for `k < n`,
`gsInterpolateProg w k` deterministically computes a nonzero `Q ∈ F[X][Y]` of
`(1, k - 1)`-weighted degree `≤ gsDeg n k`, `Y`-degree `≤ n * (Nat.sqrt ((k - 1) * n) + 1)`, and
`X`-degree `≤ gsDeg n k` vanishing at every `(w j)` with Hasse multiplicity `gsMult n k`. -/
theorem gsInterpolateProg_spec {F : Type u} [Field F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) (hk : k < n) :
    let Q := (gsInterpolateProg w k).eval
    Q ≠ 0 ∧ weightedDeg 1 (k - 1) Q ≤ gsDeg n k ∧
      Q.natDegree ≤ n * (Nat.sqrt ((k - 1) * n) + 1) ∧ degX Q ≤ gsDeg n k ∧
      (∀ j : Fin n, VanishesWithMult Q (w j).1 (w j).2 (gsMult n k)) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := gs_jet_spec w hk; exact ⟨h1, h2, h3, h4, h5⟩

/-- Deterministic Guruswami--Sudan interpolation `gsInterpolateProg w k` (`k < n`) executes at most
`1160 * (n + 1) ^ 16` elementary field operations. -/
theorem cost_gsInterpolateProg {F : Type u} [Field F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) (hk : k < n) :
    (gsInterpolateProg w k).cost ≤ 1160 * (n + 1) ^ 16 := by
  have hp : (n + 1) ^ 15 ≤ (n + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
  calc (gsInterpolateProg w k).cost
      ≤ 145 * (2 * (n + 1) ^ 5) ^ 3 := (gs_jet_spec w hk).2.2.2.2.2
    _ = 1160 * (n + 1) ^ 15 := by ring
    _ ≤ 1160 * (n + 1) ^ 16 := Nat.mul_le_mul_left 1160 hp

/-- Finite-field bit-complexity bound for `gsInterpolateProg` (`k < n`). -/
theorem bitCost_gsInterpolateProg {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ}
    (w : Fin n → F × F) (hk : k < n) :
    (gsInterpolateProg w k).bitCost ≤ 1161 * (n + 1) ^ 16 * (fieldBitLen F) ^ 2 := by
  refine (FieldProg.bitCost_le_of_cost_le _ (cost_gsInterpolateProg w hk)).trans
    (Nat.mul_le_mul_right _ ?_)
  have h1 : 1 ≤ (n + 1) ^ 16 := one_le_pow₀ (by omega); linarith

/-- Guruswami--Sudan root containment: for
any `Q : F[X][Y]` of `(1, k - 1)`-weighted degree at most `gsDeg n k` vanishing at every point
`(w j).1, (w j).2` with multiplicity `gsMult n k`, if `w` has distinct evaluation abscissae and
`f ∈ Polynomial.degreeLT F k` agrees with `w` on strictly more than `√((k - 1) * n)` coordinates,
then `Q.eval f = 0` and `Y - C f` divides `Q`. -/
theorem eval_eq_zero_and_Y_sub_C_dvd_of_gs {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    {w : Fin n → F × F} (hα : Function.Injective fun j ↦ (w j).1)
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k)
    (hagree : (((k : ℝ) - 1) * (n : ℝ)).sqrt < (wordAgreement w f : ℝ))
    {Q : F[X][Y]}
    (hQ_deg : weightedDeg 1 (k - 1) Q ≤ gsDeg n k)
    (hQ_van : ∀ j : Fin n, VanishesWithMult Q (w j).1 (w j).2 (gsMult n k)) :
    Q.eval f = 0 ∧ Y - C f ∣ Q := by
  have hf_deg : f.natDegree ≤ k - 1 := natDegree_le_pred_of_mem_degreeLT hf
  have hag_nat : Nat.sqrt ((k - 1) * n) + 1 ≤ wordAgreement w f :=
    agree_gt_gs_sqrt_iff.mp hagree
  let S : Finset F := (wordAgreeSet w f).image fun j ↦ (w j).1
  have hS_card : S.card = wordAgreement w f := Finset.card_image_of_injective _ hα
  have hmult : ∀ α ∈ S, VanishesWithMult Q α (f.eval α) (gsMult n k) := by
    intro α hαS
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hαS
    rw [mem_wordAgreeSet.mp hj]; exact hQ_van j
  have hlt : weightedDeg 1 (k - 1) Q < ∑ _ ∈ S, gsMult n k := by
    simp only [Finset.sum_const, smul_eq_mul, hS_card]
    have hD1 := gsDeg_add_one n k
    have hmul : gsMult n k * (Nat.sqrt ((k - 1) * n) + 1) ≤ wordAgreement w f * gsMult n k := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right (gsMult n k) hag_nat
    omega
  have hev : Q.eval f = 0 :=
    eval_eq_zero_of_sum_vanishesWithMult_gt_weightedDeg S (fun _ ↦ gsMult n k) hf_deg hmult hlt
  exact ⟨hev, Polynomial.dvd_iff_isRoot.mpr hev⟩

end Papers.arxiv_2511_05176
