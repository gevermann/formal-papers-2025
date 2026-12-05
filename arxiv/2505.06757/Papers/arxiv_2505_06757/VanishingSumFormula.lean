module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.RatModInt
public import PaperLib.NumberTheory.Cyclotomic.MinimalVanishingSum
public import PaperLib.RingTheory.RootsOfUnity.VanishingSum

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# First-Order Vanishing Sums of Roots of Unity and Szmielew Decidability (`arXiv:2505.06757v1`)

Formalizes Section 5 (Lemma 5.1, Corollary 5.2, Theorem 5.4) from Rachel Greenfeld and
Terence Tao, *Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`). All
declarations hold under standard Lean axioms.

## Main declarations

* `IsVanishingRatModIntSum`, `IsMinimalVanishingRatModIntSum`,
  `exists_shift_nsmul_primorial_eq_zero_ratModInt`,
  `exists_squarefree_shift_nsmul_eq_zero_ratModInt`.
* `omegaMin`, `minimalVanishingSumFormula`, `vanishingSumFormula`,
  `realize_minimalVanishingSumFormula_iff`, `realize_vanishingSumFormula_iff`,
  `computable_encodeBoundedFormula_vanishingSumFormula`,
  `computable_encodeBoundedFormula_minimalVanishingSumFormula`.
* `szmielew_ratModInt_decidable`, `szmielew_ratModIntWithConstants_decidable`,
  `szmielew_ratModIntGrp_decidable`, `decideRatModIntSentence`, `decideRatModIntSentence_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

open FirstOrder FirstOrder.Language BoundedFormula
open FirstOrder.Language.group (RatModInt ratModIntLang ratModIntEffectiveQE)

/-! ### 1. Vanishing Sums in `RatModInt` and Lemma 5.1 -/

/-- Canonical complex root of unity `exp(2πi ξ)` attached to `ξ : RatModInt`. -/
noncomputable def ratModIntAngle (ξ : RatModInt) : Circle :=
  AddCircle.RatModInt.toCircle (RatModInt.equivQuotient ξ)

lemma ratModIntAngle_def (ξ : RatModInt) :
    ratModIntAngle ξ = AddCircle.RatModInt.toCircle (RatModInt.equivQuotient ξ) := by
  rw [ratModIntAngle]

@[simp] lemma ratModIntAngle_add (ξ η : RatModInt) :
    ratModIntAngle (ξ + η) = ratModIntAngle ξ * ratModIntAngle η := by
  simp only [ratModIntAngle_def, map_add, AddCircle.RatModInt.toCircle_add]
@[simp] lemma ratModIntAngle_zero : ratModIntAngle 0 = 1 := by
  simp only [ratModIntAngle_def, map_zero, AddCircle.RatModInt.toCircle_zero]
@[simp] lemma ratModIntAngle_neg (ξ : RatModInt) :
    ratModIntAngle (-ξ) = (ratModIntAngle ξ)⁻¹ := by
  simp only [ratModIntAngle_def, map_neg, AddCircle.RatModInt.toCircle_neg]
@[simp] lemma ratModIntAngle_nsmul (m : ℕ) (ξ : RatModInt) :
    ratModIntAngle (m • ξ) = (ratModIntAngle ξ) ^ m := by
  simp only [ratModIntAngle_def, map_nsmul, AddCircle.RatModInt.toCircle_nsmul]
@[simp] lemma ratModIntAngle_zsmul (z : ℤ) (ξ : RatModInt) :
    ratModIntAngle (z • ξ) = (ratModIntAngle ξ) ^ z := by
  simp only [ratModIntAngle_def, map_zsmul, AddCircle.RatModInt.toCircle_zsmul]

/-- Predicate $P_n(\xi_1, \dots, \xi_n)$ on `FirstOrder.Language.group.RatModInt`. -/
def IsVanishingRatModIntSum {n : ℕ} (ξ : Fin n → RatModInt) : Prop :=
  rootsOfUnity.IsRatAngleVanishingSum (fun i ↦ RatModInt.equivQuotient (ξ i))
lemma isVanishingRatModIntSum_def {n : ℕ} (ξ : Fin n → RatModInt) : IsVanishingRatModIntSum ξ =
    rootsOfUnity.IsRatAngleVanishingSum (fun i ↦ RatModInt.equivQuotient (ξ i)) := by
  rw [IsVanishingRatModIntSum]
@[simp] theorem isVanishingRatModIntSum_iff {n : ℕ} {ξ : Fin n → RatModInt} :
    IsVanishingRatModIntSum ξ ↔ ∑ i : Fin n, (ratModIntAngle (ξ i) : ℂ) = 0 := by
  rw [isVanishingRatModIntSum_def, rootsOfUnity.isRatAngleVanishingSum_iff]; rfl

/-- Predicate $P_{n,\min}(\xi_1, \dots, \xi_n)$ on `FirstOrder.Language.group.RatModInt`. -/
def IsMinimalVanishingRatModIntSum {n : ℕ} (ξ : Fin n → RatModInt) : Prop :=
  rootsOfUnity.IsMinimalRatAngleVanishingSum (fun i ↦ RatModInt.equivQuotient (ξ i))
lemma isMinimalVanishingRatModIntSum_def {n : ℕ} (ξ : Fin n → RatModInt) :
    IsMinimalVanishingRatModIntSum ξ =
      rootsOfUnity.IsMinimalRatAngleVanishingSum (fun i ↦ RatModInt.equivQuotient (ξ i)) := by
  rw [IsMinimalVanishingRatModIntSum]
@[simp] theorem isMinimalVanishingRatModIntSum_iff {n : ℕ} {ξ : Fin n → RatModInt} :
    IsMinimalVanishingRatModIntSum ξ ↔ IsVanishingRatModIntSum ξ ∧
      ∀ s : Finset (Fin n), s.Nonempty → s ≠ Finset.univ →
        ∑ i ∈ s, (ratModIntAngle (ξ i) : ℂ) ≠ 0 := by
  rw [isMinimalVanishingRatModIntSum_def, rootsOfUnity.isMinimalRatAngleVanishingSum_iff,
    isVanishingRatModIntSum_def]; rfl
theorem isMinimalVanishingRatModIntSum_add_right_iff {n : ℕ} {ξ : Fin n → RatModInt}
    (ρ : RatModInt) :
    IsMinimalVanishingRatModIntSum (fun i ↦ ξ i + ρ) ↔ IsMinimalVanishingRatModIntSum ξ := by
  rw [isMinimalVanishingRatModIntSum_def, isMinimalVanishingRatModIntSum_def]
  simpa only [map_add] using rootsOfUnity.isMinimalRatAngleVanishingSum_add_right_iff
    (ξ := fun i ↦ RatModInt.equivQuotient (ξ i)) (RatModInt.equivQuotient ρ)

/-- **Lemma 5.1**: any minimal rational-angle vanishing sum in `RatModInt^n`
can be translated by some `ρ : RatModInt` into the `primorial n`-torsion subgroup. -/
theorem exists_shift_nsmul_primorial_eq_zero_ratModInt {n : ℕ} {ξ : Fin n → RatModInt}
    (hξ : IsMinimalVanishingRatModIntSum ξ) :
    ∃ ρ : RatModInt, ∀ i : Fin n, primorial n • (ξ i + ρ) = 0 := by
  rw [isMinimalVanishingRatModIntSum_def] at hξ
  obtain ⟨ρq, hρq⟩ := rootsOfUnity.exists_shift_nsmul_primorial_eq_zero hξ
  refine ⟨RatModInt.equivQuotient.symm ρq, fun i ↦ RatModInt.equivQuotient.injective ?_⟩
  simpa only [map_nsmul, map_add, AddEquiv.apply_symm_apply, map_zero] using hρq i

/-- Squarefree-modulus form of **Lemma 5.1**. -/
theorem exists_squarefree_shift_nsmul_eq_zero_ratModInt {n : ℕ} {ξ : Fin n → RatModInt}
    (hξ : IsMinimalVanishingRatModIntSum ξ) :
    ∃ m : ℕ, Squarefree m ∧ ∃ ρ : RatModInt, ∀ i : Fin n, m • (ξ i + ρ) = 0 :=
  ⟨primorial n, squarefree_primorial n, exists_shift_nsmul_primorial_eq_zero_ratModInt hξ⟩

/-! ### 2. Computable Cyclotomic Division and Formulas -/

private noncomputable def evalListPoly (p : List ℤ) : Polynomial ℤ :=
  p.foldr (fun c q ↦ Polynomial.C c + Polynomial.X * q) 0
private lemma evalListPoly_coeff (p : List ℤ) (k : ℕ) :
    (evalListPoly p).coeff k = p[k]?.getD 0 := by
  induction p generalizing k with
  | nil => simp [evalListPoly]
  | cons c t ih =>
    cases k with | zero => simp [evalListPoly] | succ k =>
      rw [evalListPoly, List.foldr_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ← evalListPoly, ih]; rfl
private lemma evalListPoly_natDegree_le (p : List ℤ) (_ : 0 < p.length) :
    (evalListPoly p).natDegree ≤ p.length - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [evalListPoly_coeff, List.getElem?_eq_none (by omega), Option.getD_none]

private def polyTrim (p : List ℤ) : List ℤ :=
  p.foldr (fun c acc ↦ if c = 0 ∧ acc = [] then [] else c :: acc) []
private lemma polyTrim_getElem? (p : List ℤ) (k : ℕ) :
    (polyTrim p)[k]?.getD 0 = p[k]?.getD 0 := by
  induction p generalizing k with
  | nil => rfl
  | cons a t ih =>
    change (if a = 0 ∧ polyTrim t = [] then [] else a :: polyTrim t)[k]?.getD 0 = _
    split_ifs with h
    · cases k with | zero => simp [h.1] | succ k => simp [← ih k, h.2]
    · cases k with | zero => simp | succ k => simpa using ih k
private lemma evalListPoly_polyTrim (p : List ℤ) : evalListPoly (polyTrim p) = evalListPoly p := by
  ext k; simp only [evalListPoly_coeff, polyTrim_getElem?]
private lemma polyTrim_last_one_of_monic (l : List ℤ) (hm : (evalListPoly l).Monic) :
    0 < (polyTrim l).length ∧ (polyTrim l)[(polyTrim l).length - 1]?.getD 0 = 1 := by
  have hlast : ∀ p : List ℤ, polyTrim p ≠ [] →
      (polyTrim p)[(polyTrim p).length - 1]?.getD 0 ≠ 0 := fun p h ↦ by
    induction p with
    | nil => exact absurd rfl h
    | cons a t ih =>
      rw [show polyTrim (a :: t) =
        if a = 0 ∧ polyTrim t = [] then [] else a :: polyTrim t from rfl] at h ⊢
      by_cases hc : a = 0 ∧ polyTrim t = []
      · simp [hc] at h
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hc]
        cases ht : polyTrim t with
        | nil => simpa using fun ha0 ↦ hc ⟨ha0, ht⟩
        | cons b bs => have ih' := ih (by simp [ht]); rw [ht] at ih'; simpa using ih'
  have hne : polyTrim l ≠ [] := fun hn ↦ hm.ne_zero (by rw [← evalListPoly_polyTrim, hn]; rfl)
  have hpos : 0 < (polyTrim l).length := List.length_pos_iff.mpr hne
  have hdeg := le_antisymm (evalListPoly_natDegree_le _ hpos)
    (Polynomial.le_natDegree_of_ne_zero (by rw [evalListPoly_coeff]; exact hlast _ hne))
  refine ⟨hpos, ?_⟩; rw [← evalListPoly_coeff, ← hdeg, evalListPoly_polyTrim]; exact hm.leadingCoeff

private def polyAdd (p q : List ℤ) : List ℤ :=
  (List.range (max p.length q.length)).map fun i ↦ p[i]?.getD 0 + q[i]?.getD 0
private def polyShift (k : ℕ) (p : List ℤ) : List ℤ := List.replicate k 0 ++ p
private def polyMul (p q : List ℤ) : List ℤ := (List.range (p.length + q.length)).map fun k ↦
  ((List.range (k + 1)).map fun i ↦ p[i]?.getD 0 * q[k - i]?.getD 0).sum
private def polySubShift (r d : List ℤ) (s : ℕ) (c : ℤ) : List ℤ :=
  (List.range (r.length - 1)).map fun i ↦ r[i]?.getD 0 - c * (if i < s then 0 else d[i - s]?.getD 0)

private lemma evalListPoly_polyAdd (p q : List ℤ) :
    evalListPoly (polyAdd p q) = evalListPoly p + evalListPoly q := by
  ext k; simp only [evalListPoly_coeff, Polynomial.coeff_add, polyAdd]
  by_cases hk : k < max p.length q.length
  · simp [hk]
  · simp [hk, List.getElem?_eq_none ((le_max_left _ _).trans (not_lt.mp hk)),
      List.getElem?_eq_none ((le_max_right _ _).trans (not_lt.mp hk))]
private lemma evalListPoly_polyShift (k : ℕ) (p : List ℤ) :
    evalListPoly (polyShift k p) = Polynomial.X ^ k * evalListPoly p := by
  ext i; simp only [evalListPoly_coeff, Polynomial.coeff_X_pow_mul', polyShift]
  by_cases hi : i < k
  · simp [List.getElem?_append_left, hi]
  · rw [List.getElem?_append_right (by simpa using not_lt.mp hi)]
    simp [show (List.replicate k (0 : ℤ)).length = k from List.length_replicate, not_lt.mp hi]
private lemma evalListPoly_polyMul (p q : List ℤ) :
    evalListPoly (polyMul p q) = evalListPoly p * evalListPoly q := by
  have hsum : ∀ (n : ℕ) (f : ℕ → ℤ), ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
    fun n f ↦ by induction n with | zero => simp | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  ext k; rw [evalListPoly_coeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (evalListPoly p).coeff i * (evalListPoly q).coeff j)]
  dsimp only [polyMul]; by_cases hk : k < p.length + q.length
  · simp [hk, hsum, evalListPoly_coeff]
  · rw [List.getElem?_eq_none (by simpa using not_lt.mp hk), Option.getD_none, eq_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; simp only [evalListPoly_coeff]
    by_cases hip : i < p.length
    · rw [List.getElem?_eq_none (by omega : q.length ≤ k - i), Option.getD_none, mul_zero]
    · rw [List.getElem?_eq_none (not_lt.mp hip), Option.getD_none, zero_mul]
private lemma evalListPoly_polySubShift {r d : List ℤ} (_ : 0 < d.length)
    (hle : d.length ≤ r.length) (hl : d[d.length - 1]?.getD 0 = 1) :
    evalListPoly (polySubShift r d (r.length - d.length) (r[r.length - 1]?.getD 0)) =
      evalListPoly r - Polynomial.C (r[r.length - 1]?.getD 0) *
        Polynomial.X ^ (r.length - d.length) * evalListPoly d := by
  ext k; simp only [evalListPoly_coeff, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', polySubShift]
  rcases lt_trichotomy k (r.length - 1) with hk | rfl | hk
  · simp only [List.getElem?_map, List.getElem?_range, hk, Option.map_some, Option.getD_some]
    by_cases h1 : k < r.length - d.length
    · simp [h1, show ¬ (r.length - d.length ≤ k) by omega]
    · simp [h1, show r.length - d.length ≤ k by omega]
  · rw [List.getElem?_eq_none (by simp), Option.getD_none,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r.length - d.length ≤ r.length - 1) h,
      show r.length - 1 - (r.length - d.length) = d.length - 1 by omega, hl, mul_one, sub_self]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getElem?_eq_none (by omega : r.length ≤ k), Option.getD_none]
    by_cases h1 : r.length - d.length ≤ k
    · simp [h1, List.getElem?_eq_none (by omega : d.length ≤ k - (r.length - d.length))]
    · simp [h1]

private def polyDivStep (d : List ℤ) (st : List ℤ × List ℤ) : List ℤ × List ℤ :=
  if d.length = 0 ∨ st.2.length < d.length then st
  else (polyAdd st.1 (polyShift (st.2.length - d.length) [st.2[st.2.length - 1]?.getD 0]),
    polySubShift st.2 d (st.2.length - d.length) (st.2[st.2.length - 1]?.getD 0))
private def polyDivModMonic (a d : List ℤ) : List ℤ × List ℤ :=
  Nat.iterate (polyDivStep d) (a.length + 1) ([], a)

private lemma polyDivModMonic_spec (a d : List ℤ) (hd : 0 < d.length)
    (hl : d[d.length - 1]?.getD 0 = 1) :
    evalListPoly a = evalListPoly (polyDivModMonic a d).1 * evalListPoly d +
      evalListPoly (polyDivModMonic a d).2 ∧ (polyDivModMonic a d).2.length < d.length := by
  have hall : ∀ k, let st := Nat.iterate (polyDivStep d) k ([], a)
      evalListPoly a = evalListPoly st.1 * evalListPoly d + evalListPoly st.2 ∧
        (st.2.length < d.length ∨ st.2.length + k ≤ a.length) := fun k ↦ by
    induction k with | zero => simp [evalListPoly] | succ k ih =>
      rcases ih with ⟨hsum, hlen⟩; rw [Function.iterate_succ_apply']
      set st := Nat.iterate (polyDivStep d) k ([], a); dsimp only [polyDivStep]; split_ifs with h
      · exact ⟨hsum, hlen.elim .inl (fun _ ↦ .inl (by omega))⟩
      · have hc : evalListPoly [st.2[st.2.length - 1]?.getD 0] =
            Polynomial.C (st.2[st.2.length - 1]?.getD 0) := by simp [evalListPoly]
        refine ⟨?_, .inr (by simp [polySubShift]; omega)⟩
        rw [evalListPoly_polyAdd, evalListPoly_polyShift, hc,
          evalListPoly_polySubShift hd (by omega) hl]; linear_combination hsum
  rcases hall (a.length + 1) with ⟨hsum, hlen⟩; exact ⟨hsum, hlen.elim id (fun h ↦ by omega)⟩

private lemma polyDivModMonic_rem_eq_zero_of_dvd {a d : List ℤ} {Q : Polynomial ℤ}
    (hd : 0 < d.length) (hl : d[d.length - 1]?.getD 0 = 1)
    (ha : evalListPoly a = Q * evalListPoly d) :
    evalListPoly (polyDivModMonic a d).1 = Q ∧ evalListPoly (polyDivModMonic a d).2 = 0 := by
  obtain ⟨hsum, _⟩ := polyDivModMonic_spec a d hd hl
  have hc : (evalListPoly d).coeff (d.length - 1) = 1 := by rw [evalListPoly_coeff, hl]
  have hdeg := le_antisymm (evalListPoly_natDegree_le d hd)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  have hmon : (evalListPoly d).Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hc]
  set q₁ := (polyDivModMonic a d).1; set r₁ := (polyDivModMonic a d).2
  have hdiff : (Q - evalListPoly q₁) * evalListPoly d = evalListPoly r₁ := by
    linear_combination -ha + hsum
  have hq : Q - evalListPoly q₁ = 0 := by
    by_contra hne; rcases Nat.eq_zero_or_pos r₁.length with hr0 | hr_pos
    · rw [List.length_eq_zero_iff.mp hr0, show evalListPoly [] = 0 from rfl] at hdiff
      exact hne ((mul_eq_zero.mp hdiff).resolve_right hmon.ne_zero)
    · have hnd : ((Q - evalListPoly q₁) * evalListPoly d).natDegree =
          (Q - evalListPoly q₁).natDegree + (evalListPoly d).natDegree := by
        rw [mul_comm, hmon.natDegree_mul' hne, add_comm]
      have := evalListPoly_natDegree_le r₁ hr_pos; rw [hdiff, hdeg] at hnd; omega
  exact ⟨(sub_eq_zero.mp hq).symm, by rw [← hdiff, hq, zero_mul]⟩

private lemma polyDivModMonic_rem_all_zero_iff_dvd (a d : List ℤ)
    (hd : 0 < d.length) (hl : d[d.length - 1]?.getD 0 = 1) :
    (polyDivModMonic a d).2.all (· == 0) = true ↔ evalListPoly d ∣ evalListPoly a := by
  have hall : (polyDivModMonic a d).2.all (· == 0) = true ↔
      evalListPoly (polyDivModMonic a d).2 = 0 := by
    rw [List.all_eq_true, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    simp only [beq_iff_eq, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    change _ ↔ ∀ k : ℕ, (evalListPoly (polyDivModMonic a d).2).coeff k = 0
    simp only [evalListPoly_coeff]
    refine ⟨fun h k ↦ ?_, fun h x hx ↦ ?_⟩
    · by_cases hk : k < (polyDivModMonic a d).2.length
      · rw [List.getElem?_eq_getElem hk, Option.getD_some]; exact h _ (List.getElem_mem hk)
      · rw [List.getElem?_eq_none (not_lt.mp hk), Option.getD_none]
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      simpa [List.getElem?_eq_getElem hk] using h k
  rw [hall]; constructor
  · intro hr0; obtain ⟨hsum, _⟩ := polyDivModMonic_spec a d hd hl
    rw [hr0, add_zero] at hsum; exact ⟨evalListPoly (polyDivModMonic a d).1, by rw [hsum, mul_comm]⟩
  · rintro ⟨Q, hQ⟩; exact (polyDivModMonic_rem_eq_zero_of_dvd hd hl (by rw [hQ, mul_comm])).2

private def cycloProdStep (n : ℕ) (prev : List (List ℤ)) (d : ℕ) (acc : List ℤ) : List ℤ :=
  if 0 < d ∧ n % d = 0 then polyMul (prev[d]?.getD [1]) acc else acc
private def cycloProdProper (n : ℕ) (prev : List (List ℤ)) (k : ℕ) : List ℤ :=
  @Nat.rec (fun _ ↦ List ℤ) [1] (cycloProdStep n prev) k
private def cycloStep (n : ℕ) (prev : List (List ℤ)) : List ℤ :=
  if n = 0 then [1] else polyTrim (polyDivModMonic (polyAdd (polyShift n [1]) [-1])
    (polyTrim (cycloProdProper n prev n))).1
private def cycloListAux : ℕ → List (List ℤ)
  | 0 => [ [1] ] | n + 1 => let prev := cycloListAux n; prev ++ [cycloStep (n + 1) prev]
private def cycloList (n : ℕ) : List ℤ := (cycloListAux n)[n]?.getD [1]
private lemma cycloListAux_length (n : ℕ) : (cycloListAux n).length = n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [cycloListAux, ih]
private lemma cycloListAux_getElem? {k n : ℕ} (hk : k ≤ n) :
    (cycloListAux n)[k]? = some (cycloList k) := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
  | succ n ih =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [cycloListAux, List.getElem?_append_left (by rw [cycloListAux_length]; omega)]
      exact ih (Nat.lt_succ_iff.mp hlt)
    · have hlen := cycloListAux_length n; simp only [cycloList, cycloListAux]
      rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self]; rfl

private lemma cycloList_spec (n : ℕ) : evalListPoly (cycloList n) = Polynomial.cyclotomic n ℤ ∧
    0 < (cycloList n).length ∧ (cycloList n)[(cycloList n).length - 1]?.getD 0 = 1 := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    cases n with
    | zero => simp [cycloList, cycloListAux, evalListPoly, Polynomial.cyclotomic_zero]
    | succ m =>
      have hn0 : m + 1 ≠ 0 := Nat.succ_ne_zero m; set prev := cycloListAux m
      have hprod : ∀ k ≤ m + 1, evalListPoly (cycloProdProper (m + 1) prev k) =
          ∏ d ∈ (Finset.range k).filter (fun d ↦ 0 < d ∧ (m + 1) % d = 0),
            Polynomial.cyclotomic d ℤ := fun k hk ↦ by
        induction k with | zero => simp [cycloProdProper, evalListPoly] | succ k ihk =>
          have hev := ihk (Nat.le_of_lt hk)
          change evalListPoly (cycloProdStep (m + 1) prev k (cycloProdProper (m + 1) prev k)) = _
          dsimp only [cycloProdStep]; by_cases hc : 0 < k ∧ (m + 1) % k = 0
          · have hpk : prev[k]?.getD [1] = cycloList k := by
              rw [cycloListAux_getElem? (Nat.lt_succ_iff.mp hk), Option.getD_some]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), Finset.range_add_one,
              Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hc h),
              Finset.prod_insert (by simp), evalListPoly_polyMul, hpk, (ih k hk).1, hev]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), Finset.range_add_one,
              Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]; exact hev
      have hfilt : (Finset.range (m + 1)).filter (fun d ↦ 0 < d ∧ (m + 1) % d = 0) =
          (m + 1).properDivisors := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_properDivisors,
          Nat.dvd_iff_mod_eq_zero]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h3, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, Nat.pos_of_ne_zero fun hd0 ↦ by
          rw [hd0, Nat.mod_zero] at h1; exact hn0 h1, h1⟩⟩
      have hdiv : Polynomial.cyclotomic (m + 1) ℤ *
          (∏ d ∈ (m + 1).properDivisors, Polynomial.cyclotomic d ℤ) =
            Polynomial.X ^ (m + 1) - 1 := by
        have her : (m + 1).divisors.erase (m + 1) = (m + 1).properDivisors := by
          ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
          exact ⟨fun ⟨hne, hd, _⟩ ↦ ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos m) hd) hne⟩,
            fun ⟨hd, hlt⟩ ↦ ⟨hlt.ne, hd, hn0⟩⟩
        rw [← her, Finset.mul_prod_erase (m + 1).divisors (fun d ↦ Polynomial.cyclotomic d ℤ)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)]
        exact Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos m) ℤ
      set prodTrim := polyTrim (cycloProdProper (m + 1) prev (m + 1))
      have hpt_ev : evalListPoly prodTrim =
          ∏ d ∈ (m + 1).properDivisors, Polynomial.cyclotomic d ℤ := by
        rw [evalListPoly_polyTrim, hprod (m + 1) le_rfl, hfilt]
      obtain ⟨hpt_pos, hpt_last⟩ := polyTrim_last_one_of_monic _ (by
        rw [← evalListPoly_polyTrim]; exact hpt_ev ▸
          Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.cyclotomic.monic d ℤ)
      have hev_step : cycloList (m + 1) =
          polyTrim (polyDivModMonic (polyAdd (polyShift (m + 1) [1]) [-1]) prodTrim).1 := by
        have hlen := cycloListAux_length m
        change (cycloListAux m ++ [cycloStep (m + 1) prev])[m + 1]?.getD [1] = _
        rw [List.getElem?_append_right hlen.le, hlen, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some, cycloStep]; simp [prodTrim]
      rw [hev_step]
      set qRaw := (polyDivModMonic (polyAdd (polyShift (m + 1) [1]) [-1]) prodTrim).1
      have hq_ev : evalListPoly (polyTrim qRaw) = Polynomial.cyclotomic (m + 1) ℤ := by
        have hX : evalListPoly (polyAdd (polyShift (m + 1) [1]) [-1]) =
            Polynomial.X ^ (m + 1) - 1 := by
          rw [evalListPoly_polyAdd, evalListPoly_polyShift]; simp [evalListPoly, sub_eq_add_neg]
        rw [evalListPoly_polyTrim]
        exact (polyDivModMonic_rem_eq_zero_of_dvd hpt_pos hpt_last (by rw [hX, hpt_ev, hdiv])).1
      exact ⟨hq_ev, polyTrim_last_one_of_monic qRaw
        (by rw [← evalListPoly_polyTrim, hq_ev]; exact Polynomial.cyclotomic.monic (m + 1) ℤ)⟩

lemma primrec_getElemD {α : Type*} [Primcodable α] (d : α) :
    Primrec₂ (fun (l : List α) (n : ℕ) ↦ l[n]?.getD d) :=
  (Primrec.list_getD d).of_eq fun _ _ ↦ List.getD_eq_getElem?_getD
lemma primrec_list_replicate {β : Type*} [Primcodable β] :
    Primrec₂ (List.replicate : ℕ → β → List β) :=
  ((Primrec.nat_rec (.const ([] : List β))
    (Primrec.list_cons.comp .fst (Primrec.snd.comp .snd)).to₂).comp .snd .fst).to₂.of_eq
    fun n b ↦ by induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, ih]
private lemma primrec_list_sum_int : Primrec (List.sum : List ℤ → ℤ) :=
  (Primrec.list_foldl .id (.const (0 : ℤ)) (Computability.primrec_int_add.comp
    (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun l ↦ l.sum_eq_foldl.symm
private lemma primrec_primorial : Primrec primorial := by
  refine (Primrec.finset_prod_range_succ .id
    (Primrec.ite (Primrec.nat_prime.comp .snd) .snd (.const 1)).to₂).of_eq fun n ↦ ?_
  rw [primorial_eq_prod_primesLE, show n.primesLE = (Finset.range (n + 1)).filter Nat.Prime by
    ext p; simp [Nat.mem_primesLE], Finset.prod_filter]; rfl
private lemma primrec_polyAdd : Primrec₂ polyAdd := by
  open Primrec Computability in
  exact (list_map (list_range.comp (nat_max.comp (list_length.comp fst) (list_length.comp snd)))
    (primrec_int_add.comp ((primrec_getElemD (0 : ℤ)).comp (fst.comp fst) snd)
      ((primrec_getElemD (0 : ℤ)).comp (snd.comp fst) snd)).to₂).to₂.of_eq fun _ _ ↦ rfl
private lemma primrec_polyShift : Primrec₂ polyShift :=
  (Primrec.list_append.comp (primrec_list_replicate.comp .fst (.const (0 : ℤ))) .snd).to₂.of_eq
    fun _ _ ↦ rfl
private lemma primrec_polyTrim : Primrec polyTrim := by
  open Primrec in
  exact (list_foldr Primrec.id (const ([] : List ℤ))
    (ite (PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (const (0 : ℤ)))
      (Primrec.eq.comp (snd.comp snd) (const ([] : List ℤ))))
      (const ([] : List ℤ)) (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂).of_eq
    fun _ ↦ rfl

private lemma primrec_polyDivModMonic : Primrec₂ polyDivModMonic := by
  open Primrec Computability in
  have hsub : Primrec fun q : ((List ℤ × List ℤ) × ℕ) × ℤ ↦
      polySubShift q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    (list_map (list_range.comp (nat_sub.comp (list_length.comp (fst.comp (fst.comp fst)))
      (const 1))) (primrec_int_sub.comp
        ((primrec_getElemD 0).comp (fst.comp (fst.comp (fst.comp fst))) snd)
        (primrec_int_mul.comp (snd.comp fst) (ite (nat_lt.comp snd (snd.comp (fst.comp fst)))
          (const 0) ((primrec_getElemD 0).comp (snd.comp (fst.comp (fst.comp fst)))
            (nat_sub.comp snd (snd.comp (fst.comp fst))))))).to₂).of_eq fun _ ↦ rfl
  have hds : Primrec₂ polyDivStep :=
    let hs := nat_sub.comp (list_length.comp (snd.comp snd)) (list_length.comp fst)
    let hc := (primrec_getElemD (0 : ℤ)).comp (snd.comp snd)
      (nat_sub.comp (list_length.comp (snd.comp snd)) (const 1))
    (ite (PrimrecPred.or (Primrec.eq.comp (list_length.comp fst) (const 0))
      (nat_lt.comp (list_length.comp (snd.comp snd)) (list_length.comp fst))) snd
      (pair (primrec_polyAdd.comp (fst.comp snd)
        (primrec_polyShift.comp hs (list_cons.comp hc (const []))))
        (hsub.comp (((snd.comp snd).pair fst).pair hs |>.pair hc)))).to₂.of_eq fun _ _ ↦ rfl
  exact (nat_iterate (succ.comp (list_length.comp fst)) ((const ([] : List ℤ)).pair fst)
    (hds.comp (snd.comp fst) snd).to₂).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_cycloList : Primrec cycloList := by
  open Primrec Computability in
  have hmul : Primrec₂ polyMul :=
    let ht : Primrec₂ fun (p : (List ℤ × List ℤ) × ℕ) (i : ℕ) ↦
        p.1.1[i]?.getD 0 * p.1.2[p.2 - i]?.getD 0 :=
      (primrec_int_mul.comp ((primrec_getElemD 0).comp (fst.comp (fst.comp fst)) snd)
        ((primrec_getElemD 0).comp (snd.comp (fst.comp fst))
          (nat_sub.comp (snd.comp fst) snd))).to₂
    (list_map (list_range.comp (nat_add.comp (list_length.comp fst) (list_length.comp snd)))
      (primrec_list_sum_int.comp (list_map (list_range.comp (succ.comp snd)) ht)).to₂).to₂.of_eq
      fun _ _ ↦ rfl
  have hprod : Primrec₂ (fun prev n ↦ cycloProdProper n prev n) :=
    (nat_rec' snd (const ([1] : List ℤ))
      (ite (PrimrecPred.and (nat_lt.comp (const 0) (fst.comp snd))
        (Primrec.eq.comp (nat_mod.comp (snd.comp fst) (fst.comp snd)) (const 0)))
        (hmul.comp ((primrec_getElemD [1]).comp (fst.comp fst) (fst.comp snd)) (snd.comp snd))
        (snd.comp snd)).to₂).to₂.of_eq fun _ _ ↦ rfl
  have hstep : Primrec fun prev : List (List ℤ) ↦ cycloStep prev.length prev :=
    (ite (Primrec.eq.comp list_length (const 0)) (const [1])
      (primrec_polyTrim.comp <| fst.comp <| primrec_polyDivModMonic.comp
        (primrec_polyAdd.comp (primrec_polyShift.comp list_length (const [1])) (const [-1]))
        (primrec_polyTrim.comp (hprod.comp Primrec.id list_length)))).of_eq fun _ ↦ rfl
  have haux : Primrec cycloListAux :=
    (nat_rec₁ ([ [(1 : ℤ)] ] : List (List ℤ))
      (list_append.comp snd (list_cons.comp (hstep.comp snd) (const []))).to₂).of_eq fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => dsimp only at ih ⊢; rw [ih, cycloListAux, cycloListAux_length]
  exact ((primrec_getElemD ([1] : List ℤ)).comp haux Primrec.id).of_eq fun _ ↦ rfl

private def sumXpowList (rs : List ℕ) : List ℤ :=
  rs.foldr (fun a acc ↦ polyAdd (polyShift a [1]) acc) []
private lemma evalListPoly_sumXpowList (rs : List ℕ) :
    evalListPoly (sumXpowList rs) = ∑ i : Fin rs.length, (Polynomial.X : Polynomial ℤ) ^ rs[i] := by
  induction rs with
  | nil => simp [sumXpowList, evalListPoly]
  | cons a t ih =>
    rw [show sumXpowList (a :: t) = polyAdd (polyShift a [1]) (sumXpowList t) from rfl,
      evalListPoly_polyAdd, evalListPoly_polyShift, show evalListPoly [1] = 1 by
      simp [evalListPoly], mul_one, ih]; simp only [List.length_cons, Fin.sum_univ_succ]; rfl

private def isVanishingList (M : ℕ) (rs : List ℕ) : Bool :=
  (polyDivModMonic (sumXpowList rs) (cycloList M)).2.all (· == 0)
private lemma primrec_isVanishingList : Primrec₂ isVanishingList := by
  open Primrec in
  have hsum : Primrec sumXpowList := (list_foldr Primrec.id (const ([] : List ℤ))
    (primrec_polyAdd.comp (primrec_polyShift.comp (fst.comp snd) (const [1]))
      (snd.comp snd)).to₂).of_eq fun _ ↦ rfl
  have hall : PrimrecPred fun l : List ℤ ↦ ∀ x ∈ l, x = 0 :=
    (PrimrecRel.forall_mem_list (Primrec.eq.comp fst (const (0 : ℤ))).primrecRel).comp
      Primrec.id Primrec.id
  exact (hall.decide.comp (snd.comp (primrec_polyDivModMonic.comp (hsum.comp snd)
    (primrec_cycloList.comp fst)))).to₂.of_eq fun _ _ ↦ by
    rw [Bool.eq_iff_iff]; simp [isVanishingList, List.all_eq_true]

private def sublistMask (n : ℕ) (w : List Bool) (rs : List ℕ) : List ℕ :=
  (List.range n).foldr (fun i acc ↦ if w[i]?.getD false then rs[i]?.getD 0 :: acc else acc) []
private def isMinVanishingList (n M : ℕ) (rs : List ℕ) : Bool :=
  isVanishingList M rs && (Computability.allBinaryWords n).all fun w ↦
    !(decide (true ∈ w) && decide (false ∈ w) && isVanishingList M (sublistMask n w rs))

private lemma primrec_isMinVanishingList :
    Primrec fun p : (ℕ × ℕ) × List ℕ ↦ isMinVanishingList p.1.1 p.1.2 p.2 := by
  open Primrec in
  have hmask : Primrec fun p : (ℕ × List Bool) × List ℕ ↦ sublistMask p.1.1 p.1.2 p.2 :=
    (list_foldr (list_range.comp (fst.comp fst)) (const [])
      (ite (Primrec.eq.comp ((primrec_getElemD false).comp (snd.comp (fst.comp fst)) (fst.comp snd))
          (const true))
        (list_cons.comp ((primrec_getElemD 0).comp (snd.comp fst) (fst.comp snd)) (snd.comp snd))
        (snd.comp snd)).to₂).of_eq fun _ ↦ rfl
  have hmem (b : Bool) : PrimrecPred (fun w : List Bool ↦ b ∈ w) :=
    (PrimrecPred.exists_mem_list (p := fun a : Bool ↦ a = b)
      (Primrec.eq.comp Primrec.id (const b))).of_eq fun _ ↦ by simp
  have hsubVan : PrimrecRel fun (w : List Bool) (p : (ℕ × ℕ) × List ℕ) ↦
      true ∈ w ∧ false ∈ w ∧ isVanishingList p.1.2 (sublistMask p.1.1 w p.2) = true :=
    (PrimrecPred.and ((hmem true).comp fst) (PrimrecPred.and ((hmem false).comp fst)
      (Primrec.eq.comp (primrec_isVanishingList.comp (snd.comp (fst.comp snd))
        (hmask.comp (((fst.comp (fst.comp snd)).pair fst).pair (snd.comp snd))))
        (const true)))).primrecRel
  have hall : PrimrecPred fun p : (ℕ × ℕ) × List ℕ ↦ ∀ w ∈ Computability.allBinaryWords p.1.1,
      ¬ (true ∈ w ∧ false ∈ w ∧ isVanishingList p.1.2 (sublistMask p.1.1 w p.2) = true) :=
    (PrimrecRel.forall_mem_list hsubVan.not).comp
      (Computability.primrec_allBinaryWords.comp (fst.comp fst)) Primrec.id
  refine (Primrec.and.comp (primrec_isVanishingList.comp (snd.comp fst) snd)
    hall.decide).of_eq fun ⟨⟨n, M⟩, rs⟩ ↦ ?_
  rw [Bool.eq_iff_iff]; simp only [isMinVanishingList, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  refine and_congr Iff.rfl (forall_congr' fun w ↦ forall_congr' fun _ ↦ ?_)
  by_cases h1 : true ∈ w <;> by_cases h2 : false ∈ w <;>
    cases h3 : isVanishingList M (sublistMask n w rs) <;> simp [h1, h2]

private def finTuples (n M : ℕ) : List (List ℕ) :=
  Nat.iterate (fun acc ↦ (List.range M).flatMap fun a ↦ acc.map fun tl ↦ a :: tl) n [ [] ]
private lemma primrec_finTuples : Primrec₂ finTuples := by
  open Primrec in
  have hstep : Primrec₂ fun (M : ℕ) (acc : List (List ℕ)) ↦
      (List.range M).flatMap fun a ↦ acc.map fun tl ↦ a :: tl :=
    (list_flatMap (list_range.comp fst) (list_map (snd.comp fst)
      (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂.of_eq fun _ _ ↦ rfl
  exact (nat_iterate fst (const ([ [] ] : List (List ℕ)))
    (hstep.comp (snd.comp fst) snd).to₂).to₂.of_eq fun _ _ ↦ rfl
private lemma mem_finTuples_iff {n M : ℕ} {rs : List ℕ} :
    rs ∈ finTuples n M ↔ rs.length = n ∧ ∀ a ∈ rs, a < M := by
  induction n generalizing rs with
  | zero =>
    simp only [finTuples, Function.iterate_zero, id_eq, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨h, _⟩ ↦ List.length_eq_zero_iff.mp h⟩
  | succ n ih =>
    rw [finTuples, Function.iterate_succ_apply']
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]; constructor
    · rintro ⟨a, ha, tl, htl, rfl⟩; obtain ⟨h1, h2⟩ := (ih (rs := tl)).mp htl
      exact ⟨by simp [h1], fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (h2 x)⟩
    · rintro ⟨hlen, hlt⟩; cases rs with
      | nil => simp at hlen
      | cons a tl =>
        exact ⟨a, hlt a List.mem_cons_self, tl, (ih (rs := tl)).mpr
          ⟨by simp at hlen; omega, fun x hx ↦ hlt x (List.mem_cons_of_mem a hx)⟩, rfl⟩

/-- Computable coordinate tuples in `{0, ..., primorial n - 1}^n` representing $\Omega_n$. -/
def omegaMinCoords (n : ℕ) : List (List ℕ) :=
  (finTuples n (primorial n)).filter (isMinVanishingList n (primorial n))
private lemma primrec_omegaMinCoords : Primrec omegaMinCoords :=
  have hR : PrimrecRel fun (rs : List ℕ) (n : ℕ) ↦ isMinVanishingList n (primorial n) rs = true :=
    (Primrec.eq.comp (primrec_isMinVanishingList.comp
      ((Primrec.snd.pair (primrec_primorial.comp .snd)).pair .fst)) (.const true)).primrecRel
  ((PrimrecRel.listFilter hR).comp (primrec_finTuples.comp .id primrec_primorial) .id).of_eq
    fun _ ↦ rfl

/-- The computable finite list $\Omega_n \subset (\mathbb{Q}/\mathbb{Z})^n$ of all minimal
vanishing rational-angle tuples of order dividing `primorial n` (`ptc_variants.tex:574`). -/
def omegaMin (n : ℕ) : List (Fin n → RatModInt) := (omegaMinCoords n).map fun rs i ↦
  RatModInt.ofRat (((rs[i.1]?.getD 0 : ℕ) : ℚ) / (primorial n : ℚ))
lemma omegaMin_def (n : ℕ) : omegaMin n = (omegaMinCoords n).map fun rs i ↦
    RatModInt.ofRat (((rs[i.1]?.getD 0 : ℕ) : ℚ) / (primorial n : ℚ)) := by rw [omegaMin]

private noncomputable def primRootExp (M : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
private lemma ratModIntAngle_ofRat_div (M a : ℕ) :
    (ratModIntAngle (RatModInt.ofRat ((a : ℚ) / (M : ℚ))) : ℂ) = primRootExp M ^ a := by
  rw [ratModIntAngle_def, RatModInt.equivQuotient_ofRat, AddCircle.RatModInt.toCircle_mk,
    Circle.coe_exp, primRootExp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
private lemma isVanishingList_iff_of_isPrimitiveRoot {M : ℕ} (hM : 0 < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) (rs : List ℕ) :
    isVanishingList M rs = true ↔ ∑ i : Fin rs.length, ζ ^ rs[i.1] = 0 := by
  obtain ⟨hcyc_eq, hcyc_pos, hcyc_last⟩ := cycloList_spec M; dsimp only [isVanishingList]
  rw [polyDivModMonic_rem_all_zero_iff_dvd _ _ hcyc_pos hcyc_last, hcyc_eq,
    evalListPoly_sumXpowList]
  exact (hζ.sum_pow_eq_zero_iff_cyclotomic_int_dvd hM.ne' (fun i ↦ rs[i.1])).symm

private lemma sum_fin_eq_sum_toFinset {α : Type*} [AddCommMonoid α] (l : List ℕ) (hl : l.Nodup)
    (f : ℕ → α) : ∑ k : Fin l.length, f l[k.1] = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl; simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hl.1), ih hl.2]

private lemma sublistMask_sum_eq {n : ℕ} {w : List Bool} {rs : List ℕ} (g : ℕ → ℂ) :
    ∑ j : Fin (sublistMask n w rs).length, g (sublistMask n w rs)[j.1] =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ w[i.1]?.getD false = true),
        g (rs[i.1]?.getD 0) := by
  have hfold : ∀ l : List ℕ, l.Nodup → ((l.foldr (fun i acc ↦
      if w[i]?.getD false then rs[i]?.getD 0 :: acc else acc) []).map g).sum =
        ∑ i ∈ l.toFinset.filter (fun i ↦ w[i]?.getD false = true), g (rs[i]?.getD 0) :=
    fun l hnd ↦ by induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd; simp only [List.foldr_cons, List.toFinset_cons,
        Finset.filter_insert]
      by_cases hw : w[a]?.getD false = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by simpa using hw) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hw h), List.map_cons, List.sum_cons,
          Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h) hw),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hw)]; exact ih hnd.2
  have hlist : ∀ l : List ℕ, ∑ j : Fin l.length, g l[j.1] = (l.map g).sum := fun l ↦ by
    induction l with | nil => simp | cons a t ih => simp [Fin.sum_univ_succ, ih]
  rw [hlist, sublistMask, hfold (List.range n) List.nodup_range]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, by simpa [List.toFinset_range] using
      (Finset.mem_filter.mp hi).1⟩) (fun i hi ↦ by simp [Finset.mem_filter,
      (Finset.mem_filter.mp hi).2]) (fun _ _ _ _ h ↦ congrArg Fin.val h) (fun i hi ↦ ⟨i.1,
      Finset.mem_filter.mpr ⟨by simp [List.toFinset_range, i.2], (Finset.mem_filter.mp hi).2⟩,
      Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private lemma isMinVanishingList_iff_of_isPrimitiveRoot {n M : ℕ} (hM : 0 < M) {g : RatModInt}
    (hg : IsPrimitiveRoot (ratModIntAngle g : ℂ) M) {rs : List ℕ} (hlen : rs.length = n) :
    isMinVanishingList n M rs = true ↔
      IsMinimalVanishingRatModIntSum (fun i : Fin n ↦ (rs[i.1]?.getD 0) • g) := by
  let ζ : ℂ := (ratModIntAngle g : ℂ)
  let ξ : Fin n → RatModInt := fun i ↦ (rs[i.1]?.getD 0) • g
  have hξ_coe : ∀ a : ℕ, (ratModIntAngle (a • g) : ℂ) = ζ ^ a := fun a ↦ by
    rw [ratModIntAngle_nsmul, Circle.coe_pow]
  have hvan_eq : ∑ i : Fin rs.length, ζ ^ rs[i.1] = ∑ i : Fin n, (ratModIntAngle (ξ i) : ℂ) := by
    rw [← Equiv.sum_comp (finCongr hlen)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < rs.length := hlen.symm ▸ i.2
    simp only [ξ, hξ_coe, finCongr_apply, Fin.val_cast, List.getElem?_eq_getElem hi,
      Option.getD_some]
  dsimp only [isMinVanishingList]
  rw [Bool.and_eq_true, List.all_eq_true, isVanishingList_iff_of_isPrimitiveRoot hM hg rs, hvan_eq,
    isMinimalVanishingRatModIntSum_iff, isVanishingRatModIntSum_iff]
  refine and_congr Iff.rfl ⟨fun hall S hSne hSuniv ↦ ?_, fun hmin w hw ↦ ?_⟩
  · let w : List Bool := List.ofFn fun i : Fin n ↦ decide (i ∈ S)
    have hwT : true ∈ w := by obtain ⟨i, hi⟩ := hSne; exact List.mem_ofFn.mpr ⟨i, by simp [hi]⟩
    have hwF : false ∈ w := by
      obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ S := by
        by_contra hno; push Not at hno; exact hSuniv (Finset.eq_univ_iff_forall.mpr hno)
      exact List.mem_ofFn.mpr ⟨i, by simp [hi]⟩
    have hchk := hall w (Computability.mem_allBinaryWords_iff.mpr (by simp [w]))
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, hwT, hwF] at hchk
    have hvanF : isVanishingList M (sublistMask n w rs) = false := by
      rcases hchk with (h | h) | h <;> first | exact absurd h (by decide) | exact h
    intro hsum; have hsub : ∑ j : Fin (sublistMask n w rs).length,
        ζ ^ (sublistMask n w rs)[j.1] = 0 := by
      rw [sublistMask_sum_eq (fun a ↦ ζ ^ a), (show Finset.univ.filter
        (fun i : Fin n ↦ w[i.1]?.getD false = true) = S by ext i; simp [w])]
      simpa only [ξ, hξ_coe] using hsum
    exact Bool.false_ne_true
      (hvanF.symm.trans ((isVanishingList_iff_of_isPrimitiveRoot hM hg _).mpr hsub))
  · rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff]
    by_cases hTF : true ∈ w ∧ false ∈ w
    · right; have hw_len : w.length = n := Computability.mem_allBinaryWords_iff.mp hw
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ w[i.1]?.getD false = true
      have hSne : S.Nonempty := by
        obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hTF.1
        exact ⟨⟨k, hw_len ▸ hk⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [List.getElem?_eq_getElem hk, hwk]⟩⟩
      have hSuniv : S ≠ Finset.univ := by
        obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hTF.2; intro heq
        have hmem := Finset.mem_filter.mp (heq.symm ▸ Finset.mem_univ (⟨k, hw_len ▸ hk⟩ : Fin n))
        simp [List.getElem?_eq_getElem hk, hwk] at hmem
      have hsub : ∑ j : Fin (sublistMask n w rs).length, ζ ^ (sublistMask n w rs)[j.1] ≠ 0 := by
        rw [sublistMask_sum_eq (fun a ↦ ζ ^ a)]; simpa only [ξ, hξ_coe] using hmin S hSne hSuniv
      by_contra hvan; simp only [Bool.not_eq_false] at hvan
      exact hsub ((isVanishingList_iff_of_isPrimitiveRoot hM hg _).mp hvan)
    · left; simp only [decide_eq_false_iff_not, not_and] at hTF ⊢
      by_cases hT : true ∈ w <;> [exact Or.inr (by simp [hTF hT]); exact Or.inl (by simp [hT])]

/-- Completeness and soundness of `omegaMin n` (`ptc_variants.tex:574`). -/
theorem mem_omegaMin_iff {n : ℕ} {ξ : Fin n → RatModInt} :
    ξ ∈ omegaMin n ↔ IsMinimalVanishingRatModIntSum ξ ∧ ∀ i : Fin n, primorial n • ξ i = 0 := by
  classical
  set M := primorial n; have hM : 0 < M := primorial_pos n
  let g₀ := RatModInt.ofRat ((1 : ℚ) / (M : ℚ))
  have hg₀ : IsPrimitiveRoot (ratModIntAngle g₀ : ℂ) M := by
    rw [show (ratModIntAngle g₀ : ℂ) = primRootExp M by
      simpa [g₀] using ratModIntAngle_ofRat_div M 1]
    simpa [primRootExp] using Complex.isPrimitiveRoot_exp M hM.ne'
  have hsmul_eq : ∀ rs : List ℕ, (fun i : Fin n ↦
      RatModInt.ofRat (((rs[i.1]?.getD 0 : ℕ) : ℚ) / (M : ℚ))) =
      fun i : Fin n ↦ (rs[i.1]?.getD 0) • g₀ := fun rs ↦ funext fun i ↦ by
    dsimp only [g₀]; rw [← RatModInt.ofRat_nsmul, nsmul_eq_mul, mul_one_div]
  constructor
  · rw [omegaMin_def, List.mem_map]; rintro ⟨rs, hrs, rfl⟩
    rw [omegaMinCoords, List.mem_filter, mem_finTuples_iff] at hrs
    refine ⟨(hsmul_eq rs) ▸ (isMinVanishingList_iff_of_isPrimitiveRoot hM hg₀ hrs.1.1).mp hrs.2,
      fun i ↦ ?_⟩
    have hi : i.1 < rs.length := hrs.1.1.symm ▸ i.2
    have hlt : rs[i.1]?.getD 0 < M := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]; exact hrs.1.2 _ (List.getElem_mem hi)
    simpa [RatModInt.ofFinTorsion_def] using RatModInt.nsmul_ofFinTorsion M ⟨rs[i.1]?.getD 0, hlt⟩
  · rintro ⟨hmin, htor⟩
    have hfin : ∀ i : Fin n, ∃ k : Fin M, ξ i = RatModInt.ofFinTorsion M k := fun i ↦
      (RatModInt.nsmul_eq_zero_iff hM (ξ i)).mp (htor i)
    let rs : List ℕ := List.ofFn fun i : Fin n ↦ (Classical.choose (hfin i)).1
    have hrs_len : rs.length = n := by simp [rs]
    have hrs_eq : (fun i : Fin n ↦
        RatModInt.ofRat (((rs[i.1]?.getD 0 : ℕ) : ℚ) / (M : ℚ))) = ξ := funext fun i ↦ by
      have hi : i.1 < rs.length := by rw [hrs_len]; exact i.2
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      simp only [rs, List.getElem_ofFn, ← RatModInt.ofFinTorsion_def]
      exact (Classical.choose_spec (hfin i)).symm
    have hrs_mem : rs ∈ omegaMinCoords n := by
      rw [omegaMinCoords, List.mem_filter, mem_finTuples_iff]
      refine ⟨⟨hrs_len, fun a ha ↦ ?_⟩,
        (isMinVanishingList_iff_of_isPrimitiveRoot hM hg₀ hrs_len).mpr ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (Classical.choose (hfin i)).2
      · rw [← hsmul_eq rs, hrs_eq]; exact hmin
    rw [omegaMin_def, List.mem_map]; exact ⟨rs, hrs_mem, hrs_eq⟩

private def primeLeList (m : ℕ) : List ℕ := (List.range (m + 1)).filter fun p ↦ decide p.Prime
private lemma primrec_primeLeList : Primrec primeLeList :=
  (Primrec.listFilter Primrec.nat_prime).comp (Primrec.list_range.comp Primrec.succ)

private lemma isPrimitiveRoot_of_torsion_order {m : ℕ} {g : RatModInt}
    (hm : primorial m • g = 0) (hprime : ∀ p ∈ primeLeList m, (primorial m / p) • g ≠ 0) :
    IsPrimitiveRoot (ratModIntAngle g : ℂ) (primorial m) := by
  classical
  set M := primorial m; have hM : 0 < M := primorial_pos m
  obtain ⟨u, hu⟩ := (RatModInt.nsmul_eq_zero_iff hM g).mp hm
  have hu_eq : g = RatModInt.ofRat ((u.1 : ℚ) / (M : ℚ)) := by
    simpa [RatModInt.ofFinTorsion_def] using hu
  have hcop : Nat.Coprime u.1 M := by
    by_contra hncop; set d := Nat.gcd u.1 M; have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hM
    have hd_gt : 1 < d := by have : d ≠ 1 := hncop; omega
    set p := d.minFac; have hp : p.Prime := Nat.minFac_prime hd_gt.ne'
    have hprime_dvd : ∀ s : Finset ℕ, p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := fun s h ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.prod_empty] at h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha] at h
        exact (hp.dvd_mul.mp h).elim (fun hpa ↦ ⟨a, Finset.mem_insert_self a s, hpa⟩)
          fun hps ↦ let ⟨q, hqs, hq⟩ := ih hps; ⟨q, Finset.mem_insert_of_mem hqs, hq⟩
    obtain ⟨q, hqm, hpq⟩ := hprime_dvd m.primesLE (by
      rw [← primorial_eq_prod_primesLE m]; exact (Nat.minFac_dvd d).trans (Nat.gcd_dvd_right u.1 M))
    have hq_mem := Nat.mem_primesLE.mp hqm
    have hp_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_mem.2).mp hpq
    apply hprime p (by simp [primeLeList, hp_eq ▸ hq_mem.1, hp])
    obtain ⟨u', hu'⟩ := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_left u.1 M)
    obtain ⟨k, hk⟩ := (Nat.minFac_dvd d).trans (Nat.gcd_dvd_right u.1 M)
    have hdiv : M / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp.pos]
    have hrat : (k : ℚ) * ((u.1 : ℚ) / (M : ℚ)) = (u' : ℚ) := by
      have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hkp : (k : ℚ) * (p : ℚ) = (M : ℚ) := by exact_mod_cast (mul_comm p k ▸ hk.symm)
      rw [hu']; push_cast
      rw [show (k : ℚ) * (((p : ℚ) * (u' : ℚ)) / (M : ℚ)) =
        ((k : ℚ) * (p : ℚ)) * (u' : ℚ) / (M : ℚ) by ring, hkp, mul_div_cancel_left₀ _ hM_ne]
    rw [hu_eq, ← RatModInt.ofRat_nsmul, nsmul_eq_mul, hdiv, hrat, RatModInt.ofRat_natCast]
  have hprim : IsPrimitiveRoot (primRootExp M) M := by
    simpa [primRootExp] using Complex.isPrimitiveRoot_exp M hM.ne'
  rw [hu_eq, ratModIntAngle_ofRat_div]; exact hprim.pow_of_coprime u.1 hcop

/-- Term referencing free variable $i$ if $i < n$, or `1` otherwise. -/
def blockTerm (n i : ℕ) : ratModIntLang.Term (Empty ⊕ Fin n) :=
  if h : i < n then &(⟨i, h⟩) else 1

@[simp] lemma realize_blockTerm_of_lt {n i : ℕ} (hi : i < n)
    (xs : Fin n → Multiplicative RatModInt) :
    (blockTerm n i).realize (Sum.elim Empty.elim xs) = xs ⟨i, hi⟩ := by
  simp [blockTerm, hi]
private def mbGSpec (n m : ℕ) : ratModIntLang.BoundedFormula Empty (n + 2) :=
  let gVar : ratModIntLang.Term (Empty ⊕ Fin (n + 2)) := &(Fin.last (n + 1))
  ((gVar ^ primorial m) =' 1) ⊓
    listInf ((primeLeList m).map fun p ↦ ∼((gVar ^ (primorial m / p)) =' 1))
private def mbRow (n : ℕ) (B rs : List ℕ) : ratModIntLang.BoundedFormula Empty (n + 2) :=
  listInf ((List.range B.length).map fun k ↦
    (blockTerm (n + 2) (B[k]?.getD 0) * &(⟨n, by omega⟩)) ='
      (&(Fin.last (n + 1)) ^ (rs[k]?.getD 0)))
private def minimalBlockFormula (n : ℕ) (B : List ℕ) : ratModIntLang.BoundedFormula Empty n :=
  (mbGSpec n B.length ⊓ listSup ((omegaMinCoords B.length).map (mbRow n B))).ex.ex

private lemma realize_minimalBlockFormula_iff {n : ℕ} {B : List ℕ} (hB : ∀ i ∈ B, i < n)
    (xs : Fin n → Multiplicative RatModInt) :
    (minimalBlockFormula n B).Realize Empty.elim xs ↔
      IsMinimalVanishingRatModIntSum (fun k : Fin B.length ↦
        Multiplicative.toAdd (xs ⟨B[k.1], hB _ (List.getElem_mem k.2)⟩)) := by
  set M := primorial B.length; have hM : 0 < M := primorial_pos B.length
  have hsnoc_lt : ∀ (ρ g : Multiplicative RatModInt) {i : ℕ} (hi : i < n),
      (Fin.snoc (Fin.snoc xs ρ) g : Fin (n + 2) → Multiplicative RatModInt)
        (Fin.castSucc (Fin.castSucc ⟨i, hi⟩)) = xs ⟨i, hi⟩ :=
    fun _ _ _ _ ↦ by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hsnoc_mid : ∀ (ρ g : Multiplicative RatModInt),
      (Fin.snoc (Fin.snoc xs ρ) g : Fin (n + 2) → Multiplicative RatModInt) ⟨n, by omega⟩ = ρ :=
    fun _ _ ↦ by
      rw [show (⟨n, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) from rfl,
        Fin.snoc_castSucc, Fin.snoc_last]
  have hbt : ∀ (ρ g : Multiplicative RatModInt) (k : Fin B.length),
      (blockTerm (n + 2) (B[k.1]?.getD 0)).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc xs ρ) g)) =
        xs ⟨B[k.1], hB _ (List.getElem_mem k.2)⟩ := fun ρ g k ↦ by
    have hlt : B[k.1] < n := hB _ (List.getElem_mem k.2)
    have hBk : B[k.1]?.getD 0 = B[k.1] := by simp
    simp only [blockTerm, hBk, show B[k.1] < n + 2 by omega, ↓reduceDIte, Function.comp_apply,
      Term.realize_var, Sum.elim_inr]; exact hsnoc_lt ρ g hlt
  have hgSpec : ∀ ρ g, (mbGSpec n B.length).Realize Empty.elim (Fin.snoc (Fin.snoc xs ρ) g) ↔
      g ^ M = 1 ∧ ∀ p ∈ primeLeList B.length, g ^ (M / p) ≠ 1 := fun ρ g ↦ by
    simp only [mbGSpec, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      FirstOrder.Language.group.realize_ratModIntTermNpow, Function.comp_apply, Term.realize_var,
      Sum.elim_inr, Fin.snoc_last, TauCeti.Group.realize_coeff_one, realize_listInf, List.mem_map]
    refine and_congr Iff.rfl ⟨fun h p hp ↦ ?_, ?_⟩
    · simpa only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        FirstOrder.Language.group.realize_ratModIntTermNpow, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, TauCeti.Group.realize_coeff_one] using h _ ⟨p, hp, rfl⟩
    · rintro h _ ⟨p, hp, rfl⟩
      simpa only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        FirstOrder.Language.group.realize_ratModIntTermNpow, Term.realize_var, Sum.elim_inr,
        Fin.snoc_last, TauCeti.Group.realize_coeff_one] using h p hp
  have hrow : ∀ ρ g rs, (mbRow n B rs).Realize Empty.elim (Fin.snoc (Fin.snoc xs ρ) g) ↔
      ∀ k : Fin B.length,
        xs ⟨B[k.1], hB _ (List.getElem_mem k.2)⟩ * ρ = g ^ (rs[k.1]?.getD 0) :=
    fun ρ g rs ↦ by
    simp only [mbRow, realize_listInf, List.mem_map, List.mem_range]; constructor
    · intro h k; simpa only [BoundedFormula.realize_bdEqual, TauCeti.Group.realize_coeff_mul,
        hbt ρ g k, Function.comp_apply, Term.realize_var, Sum.elim_inr, hsnoc_mid ρ g,
        FirstOrder.Language.group.realize_ratModIntTermNpow, Fin.snoc_last]
        using h _ ⟨k.1, k.2, rfl⟩
    · rintro h _ ⟨k, hk, rfl⟩; simpa only [BoundedFormula.realize_bdEqual,
        TauCeti.Group.realize_coeff_mul, hbt ρ g ⟨k, hk⟩, Function.comp_apply, Term.realize_var,
        Sum.elim_inr, hsnoc_mid ρ g, FirstOrder.Language.group.realize_ratModIntTermNpow,
        Fin.snoc_last] using h ⟨k, hk⟩
  simp only [minimalBlockFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_listSup, List.mem_map]; constructor
  · rintro ⟨ρ, g, ⟨hg, _, ⟨rs, hrs, rfl⟩, hrows⟩⟩
    obtain ⟨hgM, hgP⟩ := (hgSpec ρ g).mp hg
    have hrs_len : rs.length = B.length := (mem_finTuples_iff.mp (List.mem_filter.mp hrs).1).1
    have hg_prim := isPrimitiveRoot_of_torsion_order
      (by simpa [toAdd_pow] using congrArg Multiplicative.toAdd hgM)
      fun p hp h0 ↦ hgP p hp (Multiplicative.toAdd.injective (by simpa [toAdd_pow] using h0))
    have hmin_g := (isMinVanishingList_iff_of_isPrimitiveRoot hM hg_prim hrs_len).mp
      (List.mem_filter.mp hrs).2
    refine (isMinimalVanishingRatModIntSum_add_right_iff (Multiplicative.toAdd ρ)).mp ?_
    have heq : (fun k : Fin B.length ↦
        Multiplicative.toAdd (xs ⟨B[k.1], hB _ (List.getElem_mem k.2)⟩) +
          Multiplicative.toAdd ρ) = fun k : Fin B.length ↦
        (rs[k.1]?.getD 0) • Multiplicative.toAdd g := funext fun k ↦ by
      simpa [toAdd_mul, toAdd_pow] using congrArg Multiplicative.toAdd ((hrow ρ g rs).mp hrows k)
    rw [heq]; exact hmin_g
  · intro hmin
    obtain ⟨ρ', hρ'⟩ := exists_shift_nsmul_primorial_eq_zero_ratModInt hmin
    obtain ⟨rs, hrs, hrs_eq⟩ : ∃ rs ∈ omegaMinCoords B.length, (fun i : Fin B.length ↦
        RatModInt.ofRat (((rs[i.1]?.getD 0 : ℕ) : ℚ) / (primorial B.length : ℚ))) =
          fun i ↦ Multiplicative.toAdd (xs ⟨B[i.1], hB _ (List.getElem_mem i.2)⟩) + ρ' := by
      simpa [omegaMin_def, List.mem_map] using
        mem_omegaMin_iff.mpr ⟨(isMinimalVanishingRatModIntSum_add_right_iff ρ').mpr hmin, hρ'⟩
    let g₀ := RatModInt.ofRat ((1 : ℚ) / (M : ℚ))
    refine ⟨Multiplicative.ofAdd ρ', Multiplicative.ofAdd g₀, ⟨(hgSpec _ _).mpr ⟨?_, fun p hp ↦ ?_⟩,
      mbRow n B rs, ⟨rs, hrs, rfl⟩, (hrow _ _ _).mpr fun k ↦ ?_⟩⟩
    · exact Multiplicative.toAdd.injective (by simp [g₀, toAdd_pow, ← RatModInt.ofRat_nsmul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne' : (M : ℚ) ≠ 0)])
    · simp only [primeLeList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
      have hp_dvd : p ∣ M := by
        rw [show M = primorial B.length from rfl, primorial_eq_prod_primesLE]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨by omega, hp.2⟩)
      have hdiv_pos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd hM hp_dvd) hp.2.pos
      have hdiv_lt : M / p < M := Nat.div_lt_self hM hp.2.one_lt
      intro heq
      have h0 : RatModInt.ofFinTorsion M ⟨M / p, hdiv_lt⟩ = RatModInt.ofFinTorsion M ⟨0, hM⟩ := by
        simpa [g₀, toAdd_pow, RatModInt.ofFinTorsion_def, ← RatModInt.ofRat_nsmul, div_eq_mul_inv]
          using congrArg Multiplicative.toAdd heq
      exact hdiv_pos.ne' (congrArg Fin.val (RatModInt.ofFinTorsion_injective M h0))
    · apply Multiplicative.toAdd.injective
      have hrhs : Multiplicative.toAdd ((Multiplicative.ofAdd g₀) ^ (rs[k.1]?.getD 0)) =
          RatModInt.ofRat (((rs[k.1]?.getD 0 : ℕ) : ℚ) / (M : ℚ)) := by
        simp [g₀, toAdd_pow, ← RatModInt.ofRat_nsmul, div_eq_mul_inv]
      rw [toAdd_mul, toAdd_ofAdd, hrhs, congrFun hrs_eq k]

/-- First-order formula expressing $P_{n,\min}(\xi_1, \dots, \xi_n)$ in `ratModIntLang`
(`ptc_variants.tex:574`). -/
def minimalVanishingSumFormula (n : ℕ) : ratModIntLang.BoundedFormula Empty n :=
  minimalBlockFormula n (List.range n)

theorem realize_minimalVanishingSumFormula_iff {n : ℕ} (xs : Fin n → Multiplicative RatModInt) :
    (minimalVanishingSumFormula n).Realize Empty.elim xs ↔
      IsMinimalVanishingRatModIntSum (fun i : Fin n ↦ Multiplicative.toAdd (xs i)) := by
  have hB : ∀ i ∈ List.range n, i < n := fun i hi ↦ List.mem_range.mp hi
  rw [minimalVanishingSumFormula, realize_minimalBlockFormula_iff hB xs,
    isMinimalVanishingRatModIntSum_def, isMinimalVanishingRatModIntSum_def]
  have heq : (fun k : Fin (List.range n).length ↦ RatModInt.equivQuotient
      (Multiplicative.toAdd (xs ⟨(List.range n)[k.1], hB _ (List.getElem_mem k.2)⟩))) =
      (fun i : Fin n ↦ RatModInt.equivQuotient (Multiplicative.toAdd (xs i))) ∘
        (finCongr List.length_range) :=
    funext fun k ↦ congrArg (fun i ↦ RatModInt.equivQuotient (Multiplicative.toAdd (xs i)))
      (Fin.ext (by simp))
  rw [heq]; exact rootsOfUnity.isMinimalRatAngleVanishingSum_comp_equiv_iff _

private def blocks (n : ℕ) (c : List ℕ) : List (List ℕ) :=
  ((List.range n).map fun b ↦
    (List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)).filter fun B ↦ !B.isEmpty
/-- First-order formula expressing vanishing of the first $n$ of $K$ variables in
`ratModIntLang`. -/
def vanishingSumFormulaOn (K n : ℕ) : ratModIntLang.BoundedFormula Empty K :=
  listSup ((finTuples n n).map fun c ↦ listInf ((blocks n c).map (minimalBlockFormula K)))

/-- First-order formula expressing $P_n(\xi_1, \dots, \xi_n)$ in `ratModIntLang`
(`ptc_variants.tex:572-574`). -/
def vanishingSumFormula (n : ℕ) : ratModIntLang.BoundedFormula Empty n := vanishingSumFormulaOn n n

theorem realize_vanishingSumFormulaOn_iff {K n : ℕ} (hn : n ≤ K)
    (xs : Fin K → Multiplicative RatModInt) :
    (vanishingSumFormulaOn K n).Realize Empty.elim xs ↔
      IsVanishingRatModIntSum (fun i : Fin n ↦
        Multiplicative.toAdd (xs ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) := by
  classical
  let ξ : Fin n → RatModInt := fun i ↦ Multiplicative.toAdd (xs ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
  let g : ℕ → ℂ := fun i ↦ if h : i < n then (ratModIntAngle (ξ ⟨i, h⟩) : ℂ) else 0
  have hblocks_n : ∀ (c B : List ℕ), B ∈ blocks n c → ∀ i ∈ B, i < n := fun c B hB i hi ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hB).1
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have hblocks_K : ∀ (c B : List ℕ), B ∈ blocks n c → ∀ i ∈ B, i < K := fun c B hB i hi ↦
    lt_of_lt_of_le (hblocks_n c B hB i hi) hn
  simp only [vanishingSumFormulaOn, realize_listSup, List.mem_map, isVanishingRatModIntSum_iff]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hrows⟩
    rw [realize_listInf] at hrows; have hc_lt := mem_finTuples_iff.mp hc
    have hb_sum : ∀ b ∈ Finset.range n,
        ∑ i ∈ ((List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)).toFinset, g i = 0 := by
      intro b hb; set B := (List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)
      by_cases hBne : B.isEmpty
      · rw [List.isEmpty_iff.mp hBne, List.toFinset_nil, Finset.sum_empty]
      · have hB_mem : B ∈ blocks n c := List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨b, List.mem_range.mpr (Finset.mem_range.mp hb), rfl⟩, by simp [hBne]⟩
        have hminB := (realize_minimalBlockFormula_iff (hblocks_K c B hB_mem) xs).mp
          (hrows _ (List.mem_map.mpr ⟨B, hB_mem, rfl⟩))
        rw [← sum_fin_eq_sum_toFinset B (List.Nodup.filter _ List.nodup_range) g,
          ← isVanishingRatModIntSum_iff.mp (isMinimalVanishingRatModIntSum_iff.mp hminB).1]
        exact Finset.sum_congr rfl fun k _ ↦ by
          simp [g, hblocks_n c B hB_mem _ (List.getElem_mem k.2), ξ]
    have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint fun b ↦
        ((List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)).toFinset := by
      intro b₁ _ b₂ _ hne s hs₁ hs₂ i hi; simp only [Finset.bot_eq_empty, Finset.notMem_empty]
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp (hs₁ hi))).2
      have h2 := (List.mem_filter.mp (List.mem_toFinset.mp (hs₂ hi))).2
      exact hne (by simpa using (decide_eq_true_eq.mp h1).symm.trans (decide_eq_true_eq.mp h2))
    have hbiu : (Finset.range n).biUnion (fun b ↦
        ((List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)).toFinset) = Finset.range n := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq]
      refine ⟨fun ⟨_, _, hi, _⟩ ↦ List.mem_range.mp hi, fun hi ↦ ?_⟩
      have hic : i < c.length := hc_lt.1.symm ▸ hi
      refine ⟨c[i]?.getD 0, ?_, List.mem_range.mpr hi, rfl⟩
      rw [List.getElem?_eq_getElem hic, Option.getD_some]; exact hc_lt.2 _ (List.getElem_mem hic)
    rw [show (∑ i : Fin n, (ratModIntAngle (ξ i) : ℂ)) = ∑ i ∈ Finset.range n, g i from
      Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩,
          Finset.mem_univ _, rfl⟩) (fun i _ ↦ by simp [g, ξ]), ← hbiu, Finset.sum_biUnion hdisj]
    exact Finset.sum_eq_zero hb_sum
  · intro hvan
    obtain ⟨P, hP_ne, hP_disj, hP_cov, hP_min⟩ :=
      rootsOfUnity.isRatAngleVanishingSum_iff_exists_partition.mp
        (isVanishingRatModIntSum_iff.mpr hvan)
    have hmem_P : ∀ i : Fin n, ∃ S ∈ P, i ∈ S := fun i ↦
      Finset.mem_biUnion.mp (hP_cov.symm ▸ Finset.mem_univ i)
    let block : Fin n → Finset (Fin n) := fun i ↦ Classical.choose (hmem_P i)
    have hblk : ∀ i : Fin n, block i ∈ P ∧ i ∈ block i := fun i ↦ Classical.choose_spec (hmem_P i)
    have hblk_eq : ∀ i j : Fin n, i ∈ block j → block i = block j := fun i j hij ↦ by
      by_contra hne
      exact (Finset.disjoint_left.mp (hP_disj (hblk i).1 (hblk j).1 hne)) (hblk i).2 hij
    let rep : Fin n → ℕ := fun i ↦ ((block i).min' (hP_ne _ (hblk i).1)).1
    let c : List ℕ := List.ofFn rep
    refine ⟨_, ⟨c, mem_finTuples_iff.mpr ⟨by simp [c], fun a ha ↦ ?_⟩, rfl⟩, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact ((block i).min' (hP_ne _ (hblk i).1)).2
    · rw [realize_listInf]; intro φ hφ; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hφ
      have hB_n := hblocks_n c B hB; have hB_K := hblocks_K c B hB
      rw [realize_minimalBlockFormula_iff hB_K xs]; rw [blocks, List.mem_filter] at hB
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hB.1
      have hneB : ((List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)) ≠ [] := fun h0 ↦ by
        simp [h0] at hB
      obtain ⟨i₀, hi₀_mem⟩ := List.exists_mem_of_ne_nil _ hneB
      have hi₀_lt : i₀ < n := List.mem_range.mp (List.mem_filter.mp hi₀_mem).1
      have hi₀_eq : rep ⟨i₀, hi₀_lt⟩ = b := by
        simpa [c, hi₀_lt] using decide_eq_true_eq.mp (List.mem_filter.mp hi₀_mem).2
      let S := block ⟨i₀, hi₀_lt⟩
      have hB_iff : ∀ j : Fin n,
          j.1 ∈ (List.range n).filter (fun i ↦ decide (c[i]?.getD 0 = b)) ↔ j ∈ S := by
        intro j; rw [List.mem_filter, List.mem_range, decide_eq_true_eq,
          show c[j.1]?.getD 0 = rep j by simp [c, j.2], ← hi₀_eq, and_iff_right j.2]
        refine ⟨fun hrep ↦ ?_, fun hjS ↦ by simp [rep, hblk_eq j ⟨i₀, hi₀_lt⟩ hjS]⟩
        by_contra hjS
        have hdis := hP_disj (hblk j).1 (hblk ⟨i₀, hi₀_lt⟩).1 fun heq ↦ hjS (by
          change j ∈ block ⟨i₀, hi₀_lt⟩; rw [← heq]; exact (hblk j).2)
        have hmin_mem : (block j).min' (hP_ne _ (hblk j).1) ∈ S := by
          rw [Fin.ext hrep]; exact Finset.min'_mem S (hP_ne _ (hblk ⟨i₀, hi₀_lt⟩).1)
        exact Finset.disjoint_left.mp hdis (Finset.min'_mem _ _) hmin_mem
      set B₀ := (List.range n).filter fun i ↦ decide (c[i]?.getD 0 = b)
      let f : Fin B₀.length → S := fun k ↦ ⟨⟨B₀[k.1], hB_n _ (List.getElem_mem k.2)⟩,
        (hB_iff ⟨B₀[k.1], hB_n _ (List.getElem_mem k.2)⟩).mp (List.getElem_mem k.2)⟩
      have hf_bij : Function.Bijective f :=
        ⟨fun k₁ k₂ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff
            (List.Nodup.filter _ List.nodup_range)).mp (congrArg (fun x : S ↦ x.1.1) h)),
          fun ⟨j, hjS⟩ ↦ let ⟨k, hk, hBk⟩ := List.mem_iff_getElem.mp ((hB_iff j).mpr hjS)
            ⟨⟨k, hk⟩, Subtype.ext (Fin.ext hBk)⟩⟩
      let e : Fin B₀.length ≃ Fin S.card :=
        (Equiv.ofBijective f hf_bij).trans (S.orderIsoOfFin rfl).toEquiv.symm
      have he_eq : (fun k : Fin B₀.length ↦ RatModInt.equivQuotient
          (Multiplicative.toAdd (xs ⟨B₀[k.1], hB_K _ (List.getElem_mem k.2)⟩))) =
          (fun j : Fin S.card ↦ RatModInt.equivQuotient (ξ (S.orderEmbOfFin rfl j))) ∘ e :=
        funext fun k ↦ by
          simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.ofBijective_apply]
          rw [← Finset.coe_orderIsoOfFin_apply S rfl]
          have hiso : (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).toEquiv.symm (f k))).1 =
              (f k).1 := congrArg Subtype.val ((S.orderIsoOfFin rfl).toEquiv.apply_symm_apply (f k))
          change RatModInt.equivQuotient (ξ (f k).1) = RatModInt.equivQuotient
            (ξ (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).toEquiv.symm (f k))).1)
          rw [hiso]
      rw [isMinimalVanishingRatModIntSum_def, he_eq]
      exact (rootsOfUnity.isMinimalRatAngleVanishingSum_comp_equiv_iff e).mpr
        (hP_min S (hblk ⟨i₀, hi₀_lt⟩).1)

theorem realize_vanishingSumFormula_iff {n : ℕ} (xs : Fin n → Multiplicative RatModInt) :
    (vanishingSumFormula n).Realize Empty.elim xs ↔
      IsVanishingRatModIntSum (fun i : Fin n ↦ Multiplicative.toAdd (xs i)) := by
  simpa [vanishingSumFormula] using realize_vanishingSumFormulaOn_iff (le_refl n) xs

private abbrev rmiLhom :=
  FirstOrder.Language.lhomWithConstants Language.group (Multiplicative RatModInt)
private def rmiSym {n : ℕ} (f : Language.group.Functions n) : ℕ :=
  ComputableLanguage.encodeFunc (rmiLhom.onFunction f)
/-- Gödel code of the identity term `1` in `ratModIntLang`. -/
def rmiOneCode : ℕ :=
  funcCode 0 (rmiSym TauCeti.Group.oneFunc) (Encodable.encode ([] : List ℕ))
private def rmiInvCode (c : ℕ) : ℕ :=
  funcCode 1 (rmiSym TauCeti.Group.invFunc) (Encodable.encode [c])
/-- Gödel code of the product term `t₁ * t₂` in `ratModIntLang`. -/
def rmiMulCode (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (rmiSym TauCeti.Group.mulFunc) (Encodable.encode [c₁, c₂])
private lemma primrec_rmiInvCode : Primrec rmiInvCode :=
  primrec_funcCode.comp (((Primrec.const 1).pair (.const _)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp .id (.const ([] : List ℕ)))))
lemma primrec_rmiMulCode : Primrec₂ rmiMulCode :=
  (primrec_funcCode.comp (((Primrec.const 2).pair (.const _)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp .fst
      (Primrec.list_cons.comp .snd (.const ([] : List ℕ))))))).to₂

lemma encodeTerm_rmiOne {k : ℕ} :
    encodeTerm (1 : ratModIntLang.Term (Empty ⊕ Fin k)) = rmiOneCode := by
  have h : (1 : ratModIntLang.Term (Empty ⊕ Fin k)) =
      Term.func (rmiLhom.onFunction TauCeti.Group.oneFunc) Fin.elim0 := rfl
  rw [h, encodeTerm_func]; rfl
private lemma encodeTerm_rmiInv {k : ℕ} (t : ratModIntLang.Term (Empty ⊕ Fin k)) :
    encodeTerm t⁻¹ = rmiInvCode (encodeTerm t) := by
  have h : t⁻¹ = Term.func (rmiLhom.onFunction TauCeti.Group.invFunc) ![t] := rfl
  rw [h, encodeTerm_func]; rfl
lemma encodeTerm_rmiMul {k : ℕ} (t₁ t₂ : ratModIntLang.Term (Empty ⊕ Fin k)) :
    encodeTerm (t₁ * t₂) = rmiMulCode (encodeTerm t₁) (encodeTerm t₂) := by
  have h : t₁ * t₂ = Term.func (rmiLhom.onFunction TauCeti.Group.mulFunc) ![t₁, t₂] := rfl
  rw [h, encodeTerm_func]; rfl
private lemma encodeTerm_rmiVar {k : ℕ} (j : Fin k) :
    encodeTerm (&j : ratModIntLang.Term (Empty ⊕ Fin k)) = varCode (2 * j.1 + 1) := by
  change encodeTerm (Term.var (Sum.inr j)) = _; rw [encodeTerm_var]; rfl

/-- Gödel code of natural-number power `t ^ n` in `ratModIntLang`. -/
def npowTermCode (base : ℕ) : ℕ → ℕ
  | 0 => rmiOneCode | n + 1 => rmiMulCode (npowTermCode base n) base
lemma primrec_npowTermCode : Primrec₂ npowTermCode :=
  (Primrec.nat_rec (.const rmiOneCode)
    (primrec_rmiMulCode.comp (Primrec.snd.comp .snd) .fst).to₂).of_eq fun _ n ↦ by
    induction n with | zero => rfl | succ n ih => dsimp only [npowTermCode] at ih ⊢; rw [ih]
lemma encodeTerm_npow {k : ℕ} (t : ratModIntLang.Term (Empty ⊕ Fin k)) (n : ℕ) :
    encodeTerm (t ^ n) = npowTermCode (encodeTerm t) n := by
  rw [FirstOrder.Language.group.ratModIntTermNpow_def]; induction n with
  | zero => rw [FirstOrder.Language.group.ratModIntTermNpow_zero, encodeTerm_rmiOne, npowTermCode]
  | succ n ih =>
    rw [FirstOrder.Language.group.ratModIntTermNpow_succ, encodeTerm_rmiMul, ih, npowTermCode]

/-- Gödel code of integer power `t ^ z` in `ratModIntLang`. -/
def zpowTermCode (base : ℕ) : ℤ → ℕ
  | .ofNat n => npowTermCode base n | .negSucc n => rmiInvCode (npowTermCode base (n + 1))
lemma primrec_zpowTermCode : Primrec₂ zpowTermCode :=
  (Primrec.sumCasesOn (Computability.primrec_intEquivNatSumNat.comp .snd)
    (primrec_npowTermCode.comp (Primrec.fst.comp .fst) .snd).to₂
    (primrec_rmiInvCode.comp (primrec_npowTermCode.comp (Primrec.fst.comp .fst)
      (Primrec.succ.comp .snd))).to₂).to₂.of_eq fun _ z ↦ by cases z <;> rfl
lemma encodeTerm_zpow {k : ℕ} (t : ratModIntLang.Term (Empty ⊕ Fin k)) (z : ℤ) :
    encodeTerm (t ^ z) = zpowTermCode (encodeTerm t) z := by
  rw [FirstOrder.Language.group.ratModIntTermZpow_def]; cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, FirstOrder.Language.group.ratModIntTermZpow_natCast,
      ← FirstOrder.Language.group.ratModIntTermNpow_def, encodeTerm_npow]; rfl
  | negSucc n =>
    rw [FirstOrder.Language.group.ratModIntTermZpow_negSucc, encodeTerm_rmiInv,
      ← FirstOrder.Language.group.ratModIntTermNpow_def, encodeTerm_npow]; rfl

/-- Gödel code of iterated conjunction of encoded formulas. -/
def listInfCode (cs : List ℕ) : ℕ := cs.foldr andCode topCode
private def listSupCode (cs : List ℕ) : ℕ := cs.foldr orCode falsumCode
lemma primrec_listInfCode {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a ↦ listInfCode (f a) :=
  (Primrec.list_foldr hf (.const topCode)
    (primrec₂_andCode.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun _ ↦ rfl
private lemma primrec_listSupCode {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a ↦ listSupCode (f a) :=
  (Primrec.list_foldr hf (.const falsumCode)
    (primrec₂_orCode.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq fun _ ↦ rfl

lemma encodeBoundedFormula_listInf {k : ℕ}
    (l : List (ratModIntLang.BoundedFormula Empty k)) :
    encodeBoundedFormula (listInf l) = listInfCode (l.map encodeBoundedFormula) := by
  induction l with
  | nil => rw [listInf_nil, List.map_nil, encodeBoundedFormula_top]; rfl
  | cons φ ls ih => rw [listInf_cons, List.map_cons, encodeBoundedFormula_inf, ih]; rfl
private lemma encodeBoundedFormula_listSup {k : ℕ}
    (l : List (ratModIntLang.BoundedFormula Empty k)) :
    encodeBoundedFormula (listSup l) = listSupCode (l.map encodeBoundedFormula) := by
  induction l with
  | nil => rw [listSup_nil, List.map_nil, encodeBoundedFormula_bot]; rfl
  | cons φ ls ih => rw [listSup_cons, List.map_cons, encodeBoundedFormula_sup, ih]; rfl

/-- Gödel code of `blockTerm n i` in `ratModIntLang`. -/
def bTermCode (n i : ℕ) : ℕ := if i < n then varCode (2 * i + 1) else rmiOneCode
lemma primrec_bTermCode : Primrec₂ bTermCode :=
  (Primrec.ite (Primrec.nat_lt.comp .snd .fst)
    (primrec_varCode.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .snd) (.const 1)))
    (.const rmiOneCode)).to₂
lemma encodeTerm_blockTerm (n i : ℕ) : encodeTerm (blockTerm n i) = bTermCode n i := by
  dsimp only [blockTerm, bTermCode]
  split_ifs with h <;> [exact encodeTerm_rmiVar ⟨i, h⟩; exact encodeTerm_rmiOne]

private def mbGSpecCode (n m : ℕ) : ℕ :=
  andCode (equalCode (npowTermCode (varCode (2 * (n + 1) + 1)) (primorial m)) rmiOneCode)
    (listInfCode ((primeLeList m).map fun p ↦ negCode (equalCode
      (npowTermCode (varCode (2 * (n + 1) + 1)) (primorial m / p)) rmiOneCode)))
private def mbRowCode (n : ℕ) (B rs : List ℕ) : ℕ :=
  listInfCode ((List.range B.length).map fun k ↦
    equalCode (rmiMulCode (bTermCode (n + 2) (B[k]?.getD 0)) (varCode (2 * n + 1)))
      (npowTermCode (varCode (2 * (n + 1) + 1)) (rs[k]?.getD 0)))
private def minimalBlockCode (n : ℕ) (B : List ℕ) : ℕ :=
  exCode (exCode (andCode (mbGSpecCode n B.length)
    (listSupCode ((omegaMinCoords B.length).map (mbRowCode n B)))))

private lemma primrec_minimalBlockCode : Primrec₂ minimalBlockCode := by
  open Primrec in
  have hvar : Primrec fun i : ℕ ↦ varCode (2 * i + 1) :=
    primrec_varCode.comp (nat_add.comp (nat_mul.comp (const 2) Primrec.id) (const 1))
  have hg : Primrec₂ mbGSpecCode :=
    let hp : Primrec₂ fun (nm : ℕ × ℕ) (p : ℕ) ↦ negCode (equalCode
        (npowTermCode (varCode (2 * (nm.1 + 1) + 1)) (primorial nm.2 / p)) rmiOneCode) :=
      (primrec_negCode.comp (primrec₂_equalCode.comp
        (primrec_npowTermCode.comp (hvar.comp (succ.comp (fst.comp fst)))
          (nat_div.comp (primrec_primorial.comp (snd.comp fst)) snd)) (const rmiOneCode))).to₂
    (primrec₂_andCode.comp (primrec₂_equalCode.comp
      (primrec_npowTermCode.comp (hvar.comp (succ.comp fst)) (primrec_primorial.comp snd))
      (const rmiOneCode)) (primrec_listInfCode (list_map (primrec_primeLeList.comp snd) hp))).to₂
  have hrow : Primrec₂ fun (nB : ℕ × List ℕ) (rs : List ℕ) ↦ mbRowCode nB.1 nB.2 rs :=
    let ha : Primrec₂ fun (q : (ℕ × List ℕ) × List ℕ) (k : ℕ) ↦
        equalCode (rmiMulCode (bTermCode (q.1.1 + 2) (q.1.2[k]?.getD 0)) (varCode (2 * q.1.1 + 1)))
          (npowTermCode (varCode (2 * (q.1.1 + 1) + 1)) (q.2[k]?.getD 0)) :=
      (primrec₂_equalCode.comp (primrec_rmiMulCode.comp
        (primrec_bTermCode.comp (nat_add.comp (fst.comp (fst.comp fst)) (const 2))
          ((primrec_getElemD 0).comp (snd.comp (fst.comp fst)) snd))
        (hvar.comp (fst.comp (fst.comp fst))))
        (primrec_npowTermCode.comp (hvar.comp (succ.comp (fst.comp (fst.comp fst))))
          ((primrec_getElemD 0).comp (snd.comp fst) snd))).to₂
    (primrec_listInfCode (list_map (list_range.comp (list_length.comp (snd.comp fst))) ha)).to₂
  exact (primrec_exCode.comp (primrec_exCode.comp (primrec₂_andCode.comp
    (hg.comp fst (list_length.comp snd))
    (primrec_listSupCode (list_map (primrec_omegaMinCoords.comp (list_length.comp snd))
      hrow))))).to₂.of_eq fun _ _ ↦ rfl

private lemma encodeBoundedFormula_minimalBlockFormula (n : ℕ) (B : List ℕ) :
    encodeBoundedFormula (minimalBlockFormula n B) = minimalBlockCode n B := by
  have hg : encodeBoundedFormula (mbGSpec n B.length) = mbGSpecCode n B.length := by
    rw [mbGSpec, encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, encodeTerm_npow,
      encodeTerm_rmiVar, encodeTerm_rmiOne, encodeBoundedFormula_listInf, List.map_map]
    refine congrArg (andCode _) (congrArg listInfCode (List.map_congr_left fun p _ ↦ ?_))
    rw [Function.comp_apply, encodeBoundedFormula_not, encodeBoundedFormula_bdEqual,
      encodeTerm_npow, encodeTerm_rmiVar, encodeTerm_rmiOne]; rfl
  have hr : ∀ rs, encodeBoundedFormula (mbRow n B rs) = mbRowCode n B rs := fun rs ↦ by
    rw [mbRow, encodeBoundedFormula_listInf, List.map_map]
    refine congrArg listInfCode (List.map_congr_left fun k _ ↦ ?_)
    rw [Function.comp_apply, encodeBoundedFormula_bdEqual, encodeTerm_rmiMul,
      encodeTerm_blockTerm, encodeTerm_rmiVar, encodeTerm_npow, encodeTerm_rmiVar]; rfl
  rw [minimalBlockFormula, encodeBoundedFormula_ex, encodeBoundedFormula_ex,
    encodeBoundedFormula_inf, hg, encodeBoundedFormula_listSup, List.map_map]
  simp_rw [Function.comp_def, hr]; rfl

/-- Gödel code of `vanishingSumFormulaOn K n`. -/
def vanishingSumOnCode (K n : ℕ) : ℕ :=
  listSupCode ((finTuples n n).map fun c ↦ listInfCode ((blocks n c).map (minimalBlockCode K)))

lemma primrec_vanishingSumOnCode : Primrec₂ vanishingSumOnCode := by
  open Primrec in
  have hblocks : Primrec₂ blocks :=
    have hR : PrimrecRel fun (i : ℕ) (q : (ℕ × List ℕ) × ℕ) ↦ q.1.2[i]?.getD 0 = q.2 :=
      (Primrec.eq.comp ((primrec_getElemD 0).comp (snd.comp (fst.comp snd)) fst)
        (snd.comp snd)).primrecRel
    have hbf : Primrec₂ fun (nc : ℕ × List ℕ) (b : ℕ) ↦
        (List.range nc.1).filter fun i ↦ decide (nc.2[i]?.getD 0 = b) :=
      ((PrimrecRel.listFilter hR).comp (list_range.comp (fst.comp fst)) Primrec.id).to₂
    have hne : PrimrecRel fun (B : List ℕ) (_ : ℕ × List ℕ) ↦ B.length ≠ 0 :=
      (Primrec.eq.comp (list_length.comp fst) (const 0)).not.primrecRel
    ((PrimrecRel.listFilter hne).comp (list_map (list_range.comp fst) hbf) Primrec.id).to₂.of_eq
      fun _ _ ↦ by dsimp only [blocks]; congr 1; funext B; rw [Bool.eq_iff_iff]; simp
  have hconj : Primrec₂ fun (Kn : ℕ × ℕ) (c : List ℕ) ↦
      listInfCode ((blocks Kn.2 c).map (minimalBlockCode Kn.1)) :=
    (primrec_listInfCode (list_map (hblocks.comp (snd.comp fst) snd)
      (primrec_minimalBlockCode.comp (fst.comp (fst.comp fst)) snd).to₂)).to₂
  exact (primrec_listSupCode (list_map (primrec_finTuples.comp snd snd) hconj)).to₂.of_eq
    fun _ _ ↦ rfl

lemma encodeBoundedFormula_vanishingSumFormulaOn (K n : ℕ) :
    encodeBoundedFormula (vanishingSumFormulaOn K n) = vanishingSumOnCode K n := by
  rw [vanishingSumFormulaOn, encodeBoundedFormula_listSup, List.map_map, vanishingSumOnCode]
  refine congrArg listSupCode (List.map_congr_left fun c _ ↦ ?_)
  rw [Function.comp_apply, encodeBoundedFormula_listInf, List.map_map]
  simp_rw [Function.comp_def, encodeBoundedFormula_minimalBlockFormula]

/-- Computability of Gödel codes of $P_n$ (`ptc_variants.tex:569-575`). -/
theorem computable_encodeBoundedFormula_vanishingSumFormula :
    Computable fun n : ℕ ↦ encodeBoundedFormula (vanishingSumFormula n) :=
  (primrec_vanishingSumOnCode.comp .id .id).to_comp.of_eq fun n ↦
    (encodeBoundedFormula_vanishingSumFormulaOn n n).symm

/-- Computability of Gödel codes of $P_{n,\min}$ (`ptc_variants.tex:569-575`). -/
theorem computable_encodeBoundedFormula_minimalVanishingSumFormula :
    Computable fun n : ℕ ↦ encodeBoundedFormula (minimalVanishingSumFormula n) :=
  (primrec_minimalBlockCode.comp .id Primrec.list_range).to_comp.of_eq fun n ↦
    (encodeBoundedFormula_minimalBlockFormula n (List.range n)).symm

/-! ### 3. Szmielew Decidability of `ℚ / ℤ` -/

/-- **Theorem 5.4** (`\label{sz}`, `ptc_variants.tex:582-586`): the first-order theory of
`Multiplicative RatModInt` in `Language.group` is Turing decidable. -/
theorem szmielew_ratModInt_decidable :
    (Language.group.completeTheory (Multiplicative RatModInt)).IsDecidable :=
  FirstOrder.Language.group.isDecidable_completeTheory_ratModInt

/-- **Theorem 5.4** (`\label{sz}`, constant-expanded language): the complete `ratModIntLang`-theory
of `Multiplicative RatModInt` is Turing decidable. -/
theorem szmielew_ratModIntWithConstants_decidable :
    (ratModIntLang.completeTheory (Multiplicative RatModInt)).IsDecidable :=
  FirstOrder.Language.group.isDecidable_completeTheory_ratModIntWithConstants

section RatModIntGrpDecidable
attribute [local instance] TauCeti.Group.structureOfGroup
/-- **Theorem 5.4** (`\label{sz}`, quotient carrier `ℚ ⧸ ℤ`). -/
theorem szmielew_ratModIntGrp_decidable :
    (Language.group.completeTheory FirstOrder.Language.group.RatModIntGrp).IsDecidable :=
  FirstOrder.Language.group.isDecidable_completeTheory_ratModIntGrp
end RatModIntGrpDecidable

/-- Effective decision procedure for `ratModIntLang`-sentences in `Multiplicative RatModInt`. -/
def decideRatModIntSentence (φ : ratModIntLang.Sentence) : Bool :=
  ratModIntEffectiveQE.decideSentence φ
lemma decideRatModIntSentence_def (φ : ratModIntLang.Sentence) :
    decideRatModIntSentence φ = ratModIntEffectiveQE.decideSentence φ := by
  rw [decideRatModIntSentence]
theorem decideRatModIntSentence_iff (φ : ratModIntLang.Sentence) :
    Multiplicative RatModInt ⊨ φ ↔ decideRatModIntSentence φ = true :=
  FirstOrder.Language.group.realize_sentence_multiplicative_ratModInt_iff_decideSentence φ


end Papers.arxiv_2505_06757
