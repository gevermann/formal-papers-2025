module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2507_19047.NormDurfeeRationality

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Parity Evaluations and Modular Congruences for $R_k(n)$

Formalizes Section 6 of Guru Sharan and Straub (`arXiv:2507.19047`) under standard Lean axioms:
`phiPoly_eval_neg_one_of_alphaPoly_parity`, `durfeeTriangleCount_modEq_of_residue_polys`,
`durfeeTriangleCount_modEq_of_checkModDiv`, and Example 6.1 (`k = 3, 4, 5, 6`), matching
`partitions-rook-decomposition.tex` (lines 1149–1157, 1204–1227).
Errata: None.
-/

public section

namespace Papers.arxiv_2507_19047

open Finset
open scoped Polynomial

/-! ### Conditional parity evaluation of $\varphi_k(-1)$ -/

private lemma qBinom_neg_one_two_mul (m : ℕ) :
    (∀ j : ℕ, QAnalogue.qBinom (-1 : ℤ) (2 * m) (2 * j) = (Nat.choose m j : ℤ)) ∧
      (∀ j : ℕ, QAnalogue.qBinom (-1 : ℤ) (2 * m) (2 * j + 1) = 0) := by
  have hodd (t : ℕ) : (-1 : ℤ) ^ (2 * t + 1) = -1 := by simp [pow_add, pow_mul]
  have heven (t : ℕ) : (-1 : ℤ) ^ (2 * t + 1 + 1) = 1 := by simp [pow_add, pow_mul]
  induction m with
  | zero =>
    refine ⟨fun j ↦ ?_, fun _ ↦ by simp⟩
    cases j with | zero => simp | succ j =>
      rw [Nat.mul_zero, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        QAnalogue.qBinom_zero_left_succ]; simp
  | succ m ih =>
    rcases ih with ⟨ihe, iho⟩
    have ho (j) : QAnalogue.qBinom (-1 : ℤ) (2 * m + 1) (2 * j + 1) = (Nat.choose m j : ℤ) := by
      rw [QAnalogue.qBinom_succ_succ, hodd, iho j, ihe j]; ring
    have he (j) : QAnalogue.qBinom (-1 : ℤ) (2 * m + 1) (2 * j) = (Nat.choose m j : ℤ) := by
      cases j with | zero => simp | succ j =>
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QAnalogue.qBinom_succ_succ, heven,
          show 2 * j + 1 + 1 = 2 * (j + 1) by omega, ihe (j + 1), iho j]; ring
    refine ⟨fun j ↦ ?_, fun j ↦ by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, QAnalogue.qBinom_succ_succ, hodd,
        ho j, he j]; ring⟩
    cases j with | zero => simp | succ j =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, show 2 * (j + 1) = (2 * j + 1) + 1
        by omega, QAnalogue.qBinom_succ_succ, heven, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        he (j + 1), ho j, Nat.choose_succ_succ, Nat.cast_add]; ring

private lemma sum_range_two_mul_add_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ d ∈ Finset.range (2 * m + 1), f d =
      (∑ j ∈ Finset.range (m + 1), f (2 * j)) + ∑ j ∈ Finset.range m, f (2 * j + 1) := by
  induction m with | zero => simp | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      Finset.sum_range_succ (fun j ↦ f (2 * j)) (m + 1),
      Finset.sum_range_succ (fun j ↦ f (2 * j + 1)) m]; abel

/-- Section 6 conditional parity evaluation (lines 1149–1157): if
$\alpha_d(-1) = (-1)^{\lfloor d/2 \rfloor}$ for all $d \le k$, then $\varphi_k(-1)$ equals
$(-2)^{k/2}$ when $k$ is even and $0$ when $k$ is odd. -/
theorem phiPoly_eval_neg_one_of_alphaPoly_parity {k : ℕ}
    (hα : ∀ d ≤ k, (alphaPoly ℤ d).eval (-1) = (-1 : ℤ) ^ (d / 2)) :
    (phiPoly ℤ k).eval (-1) = if Even k then (-2 : ℤ) ^ (k / 2) else 0 := by
  by_cases hk : Even k
  · obtain ⟨m, rfl⟩ := hk
    rw [← two_mul, ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h),
      Nat.mul_div_right m (by decide : 0 < 2), phiPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, QAnalogue.eval_polyQBinom]
    rw [sum_range_two_mul_add_one, add_comm,
      Finset.sum_eq_zero fun j _ ↦ by rw [(qBinom_neg_one_two_mul m).2 j]; ring, zero_add]
    have heven : ∑ j ∈ Finset.range (m + 1), QAnalogue.qBinom (-1 : ℤ) (2 * m) (2 * j) *
        (-1 : ℤ) ^ (2 * j) * (alphaPoly ℤ (2 * j)).eval (-1) *
        (alphaPoly ℤ (2 * m - 2 * j)).eval (-1) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℤ) * (-1 : ℤ) ^ m :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [(qBinom_neg_one_two_mul m).1 j, hα (2 * j) (by omega),
          show 2 * m - 2 * j = 2 * (m - j) by omega, hα (2 * (m - j)) (by omega),
          Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
          show (-1 : ℤ) ^ (2 * j) = 1 by simp [pow_mul], mul_one, mul_assoc (Nat.choose m j : ℤ),
          ← pow_add, Nat.add_sub_cancel' hjm]
    rw [heven, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    exact phiPoly_eval_neg_one_of_odd ℤ (Nat.not_even_iff_odd.mp hk)

/-! ### Section 6 general modular congruence lemma -/

/-- Section 6 period bound (lines 1204–1216): if for every residue class `r : Fin Q`,
$R_k(m Q + r)$ agrees for $m Q + r > k^2$ with a polynomial $P_r(m) \in \mathbb{Q}[X]$ whose
coefficients have denominator dividing $d_r$ coprime to $M$, then
$R_k(n + M Q) \equiv R_k(n) \pmod{M}$ for all $n > k^2$. -/
theorem durfeeTriangleCount_modEq_of_residue_polys {k Q M : ℕ} (hQ : 0 < Q)
    (P : Fin Q → ℚ[X]) (d_den : Fin Q → ℕ)
    (hd_coprime : ∀ r : Fin Q, Nat.Coprime (d_den r) M)
    (hP_int : ∀ r : Fin Q, ∀ j : ℕ, ∃ c : ℤ, ((d_den r : ℚ) * (P r).coeff j) = (c : ℚ))
    (hP : ∀ n : ℕ, k ^ 2 < n → (durfeeTriangleCount k n : ℚ) =
      (P ⟨(n % Q), Nat.mod_lt n hQ⟩).eval ((n / Q : ℕ) : ℚ)) :
    ∀ n : ℕ, k ^ 2 < n → durfeeTriangleCount k (n + M * Q) ≡ durfeeTriangleCount k n [MOD M] := by
  intro n hn; let r : Fin Q := ⟨n % Q, Nat.mod_lt n hQ⟩; choose c hc using hP_int r
  have hval (x : ℕ) (hx : k ^ 2 < x) (hxq : x % Q = n % Q) :
      ((d_den r * durfeeTriangleCount k x : ℕ) : ℤ) =
        ∑ j ∈ Finset.range ((P r).natDegree + 1), c j * ((x / Q : ℕ) : ℤ) ^ j :=
    Int.cast_injective (α := ℚ) (by
      rw [Int.cast_natCast, Nat.cast_mul, hP x hx,
        show (⟨x % Q, Nat.mod_lt x hQ⟩ : Fin Q) = r from Fin.ext hxq,
        Polynomial.eval_eq_sum_range, Finset.mul_sum]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hc j])
  have hmodz : ((d_den r * durfeeTriangleCount k (n + M * Q) : ℕ) : ℤ) ≡
      ((d_den r * durfeeTriangleCount k n : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    rw [hval (n + M * Q) (by omega) (Nat.add_mul_mod_self_right n M Q),
      Nat.add_mul_div_right n M hQ, hval n hn rfl, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    simp only [Nat.cast_add]; refine Finset.dvd_sum fun j _ ↦ ?_
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp
      ((Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩ : (((n / Q : ℕ) : ℤ) + M) ≡ _ [ZMOD M]).pow j)) _
  exact (Int.natCast_modEq_iff.mp hmodz).cancel_left_of_coprime (hd_coprime r).symm

/-! ### Geometric series polynomials and $Q$-bucketed $\mathbb{Z}[X]$ arithmetic -/

private noncomputable def geomPoly (r c : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range c, Polynomial.X ^ (i * r)
private lemma geomPoly_two_mul (r m : ℕ) :
    geomPoly r (2 * m) = geomPoly r m + Polynomial.X ^ (m * r) * geomPoly r m := by
  simp only [geomPoly, two_mul, Finset.sum_range_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_mul, pow_add]

private lemma natDegree_geomPoly_le {r c : ℕ} : (geomPoly r c).natDegree ≤ (c - 1) * r :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    simp only [geomPoly, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right r (by have := Finset.mem_range.mp hi; omega)) hm

private lemma polyQPochhammer_mul_prod_geomPoly {k Q : ℕ}
    (hdvd : ∀ r ∈ Finset.Icc 1 k, r ∣ Q) :
    QAnalogue.polyQPochhammer ℤ k * ∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r) =
      (1 - Polynomial.X ^ Q) ^ k := by
  have hIcc (f : ℕ → ℤ[X]) (n : ℕ) :
      ∏ i ∈ Finset.range n, f (i + 1) = ∏ r ∈ Finset.Icc 1 n, f r := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by omega)]
  have h1 (r c : ℕ) : (1 - Polynomial.X ^ r) * geomPoly r c = 1 - Polynomial.X ^ (c * r) := by
    induction c with | zero => simp [geomPoly] | succ c ih =>
      rw [geomPoly, Finset.sum_range_succ, ← geomPoly, mul_add, ih, Nat.succ_mul, pow_add]; ring
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
    hIcc (fun r ↦ (1 - Polynomial.X ^ r : ℤ[X])) k, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun r hr ↦ by rw [h1, Nat.div_mul_cancel (hdvd r hr)],
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

private lemma natDegree_N_poly_le {k Q : ℕ} (hQ : 0 < Q)
    (hdvd : ∀ r ∈ Finset.Icc 1 k, r ∣ Q) :
    (Polynomial.X ^ triangularNumber k * phiPoly ℤ k *
        ∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r)).natDegree ≤ k ^ 2 + k * Q := by
  have hprod : (∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r)).natDegree +
      triangularNumber k ≤ k * Q := by
    induction k with | zero => simp | succ k ih =>
      have hkd := hdvd (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hdk : (geomPoly (k + 1) (Q / (k + 1))).natDegree ≤ Q - (k + 1) :=
        natDegree_geomPoly_le.trans (by rw [Nat.sub_one_mul, Nat.div_mul_cancel hkd])
      have ih' := ih fun r hr ↦ hdvd r (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ k)⟩)
      rw [Finset.prod_Icc_succ_top (by omega), triangularNumber_succ, Nat.succ_mul]
      have := Polynomial.natDegree_mul_le (p := ∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r))
        (q := geomPoly (k + 1) (Q / (k + 1)))
      have : k + 1 ≤ Q := Nat.le_of_dvd hQ hkd; omega
  refine (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add_right Polynomial.natDegree_mul_le _)).trans ?_
  rw [Polynomial.natDegree_X_pow, natDegree_phiPoly]; omega

private noncomputable def listToPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * listToPoly as
private lemma coeff_listToPoly (l : List ℤ) (n : ℕ) : (listToPoly l).coeff n = l.getD n 0 := by
  induction l generalizing n with | nil => simp [listToPoly] | cons a as ih =>
    cases n with | zero => simp [listToPoly] | succ n =>
      rw [listToPoly, Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (by omega), zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

private lemma listToPoly_replicate_append (s : ℕ) (p : List ℤ) :
    listToPoly (List.replicate s 0 ++ p) = Polynomial.X ^ s * listToPoly p := by
  induction s with | zero => simp | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, map_zero, zero_add, ih,
      pow_succ']; ring

private def listAdd : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: listAdd as bs
private lemma listToPoly_listAdd (as bs : List ℤ) :
    listToPoly (listAdd as bs) = listToPoly as + listToPoly bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [listAdd, listToPoly]
  | cons a as ih => cases bs <;> simp [listAdd, listToPoly, ih]; ring

private def mulOneSub (prev : ℤ) : List ℤ → List ℤ
  | [] => if prev = 0 then [] else [-prev]
  | a :: as => (a - prev) :: mulOneSub a as
private lemma listToPoly_mulOneSub (prev : ℤ) (l : List ℤ) :
    listToPoly (mulOneSub prev l) = (1 - Polynomial.X) * listToPoly l - Polynomial.C prev := by
  induction l generalizing prev with
  | nil => rw [mulOneSub]; split_ifs with h <;> simp [listToPoly, *]
  | cons a as ih => simp only [mulOneSub, listToPoly, ih, map_sub]; ring

private def taylorAtOne : List ℤ → List ℤ
  | [] => []
  | c :: cs => listAdd [c] (mulOneSub 0 (taylorAtOne cs))
private lemma listToPoly_taylorAtOne (l : List ℤ) :
    listToPoly (taylorAtOne l) = (listToPoly l).comp (1 - Polynomial.X) := by
  induction l with | nil => simp [taylorAtOne, listToPoly] | cons c cs ih =>
    rw [taylorAtOne, listToPoly_listAdd, listToPoly_mulOneSub, ih]; simp [listToPoly]

private lemma getD_drop (l : List ℤ) (k i : ℕ) : (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  induction k generalizing l with | zero => simp | succ k _ => cases l <;> simp [Nat.succ_add]

private lemma listToPoly_split_drop (u : List ℤ) (k : ℕ) :
    listToPoly u = (∑ j ∈ Finset.range k, Polynomial.C (u.getD j 0) * Polynomial.X ^ j) +
      Polynomial.X ^ k * listToPoly (u.drop k) := by
  ext i; rw [Polynomial.coeff_add, coeff_listToPoly, Polynomial.coeff_X_pow_mul',
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range, coeff_listToPoly, getD_drop]
  split_ifs <;> first | omega | (simp; done) | simp [Nat.add_sub_cancel' (by omega)]

private def checkResidueList (k Mmult : ℕ) (nr : List ℤ) : Bool :=
  (List.range k).all fun j ↦
    ((Mmult : ℤ) * (taylorAtOne nr).getD j 0) % ((k - 1 - j).factorial : ℤ) == 0

/-- Decidable verification over all buckets in `B` that the `j`-th coefficient at `t = 1 - u` of
each residue numerator polynomial satisfies `(k - 1 - j)! ∣ Mmult * b_{r, j}`. -/
def checkAllBuckets (k Mmult : ℕ) (B : List (List ℤ)) : Bool := B.all (checkResidueList k Mmult)

private lemma checkAllBuckets_getD {k Q Mmult : ℕ} {B : List (List ℤ)} (hB : B.length = Q)
    (h : checkAllBuckets k Mmult B = true) {r : ℕ} (hr : r < Q) {j : ℕ} (hj : j < k) :
    ((k - 1 - j).factorial : ℤ) ∣ (Mmult : ℤ) * (taylorAtOne (B.getD r [])).getD j 0 := by
  simp only [checkAllBuckets, checkResidueList, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [List.getD_eq_getElem B [] (hB ▸ hr)]
  exact Int.dvd_of_emod_eq_zero (h _ (List.getElem_mem _) j hj)

private def takeEveryAux (Q : ℕ) : ℕ → List ℤ → List ℤ
  | 0, _ => []
  | _, [] => []
  | fuel + 1, a :: as => a :: takeEveryAux Q fuel (as.drop (Q - 1))
private lemma getD_takeEveryAux {Q : ℕ} (hQ : 0 < Q) (fuel : ℕ) (l : List ℤ)
    (hl : l.length ≤ fuel) (m : ℕ) : (takeEveryAux Q fuel l).getD m 0 = l.getD (m * Q) 0 := by
  induction fuel generalizing l m with
  | zero => rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]; simp [takeEveryAux]
  | succ fuel ih => cases l with | nil => simp [takeEveryAux] | cons a as =>
    have hdrop : (as.drop (Q - 1)).length ≤ fuel := by simp at *; omega
    rw [takeEveryAux]; cases m with | zero => simp | succ m =>
      rw [List.getD_cons_succ, ih _ hdrop m, getD_drop,
        show (m + 1) * Q = (Q - 1 + m * Q) + 1 by rw [Nat.succ_mul]; omega, List.getD_cons_succ]

private def bucketsOfList (Q : ℕ) (p : List ℤ) : List (List ℤ) :=
  (List.range Q).map fun r ↦ takeEveryAux Q p.length (p.drop r)
private lemma length_bucketsOfList (Q : ℕ) (p : List ℤ) : (bucketsOfList Q p).length = Q := by
  simp [bucketsOfList]

/-- Evaluate `Q` residue buckets `B` to $\sum_{r=0}^{Q-1} X^r B_r(X^Q) \in \mathbb{Z}[X]$. -/
noncomputable def evalBuckets (Q : ℕ) (B : List (List ℤ)) : ℤ[X] :=
  ∑ r ∈ Finset.range Q, Polynomial.X ^ r * (listToPoly (B.getD r [])).comp (Polynomial.X ^ Q)

private lemma coeff_comp_X_pow (g : ℤ[X]) {Q : ℕ} (hQ : 0 < Q) (i : ℕ) :
    (g.comp (Polynomial.X ^ Q)).coeff i = if Q ∣ i then g.coeff (i / Q) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hdvd
  · rw [Finset.sum_eq_single (i / Q) (fun a _ ha ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (by rw [h, Nat.mul_div_cancel_left a hQ]) ha)
      (fun h ↦ by simp only [Polynomial.mem_support_iff, not_not] at h; rw [h, ite_self])]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mul_div_cancel' hdvd).symm h
  · exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨a, h⟩ hdvd

private lemma coeff_evalBuckets {Q : ℕ} (hQ : 0 < Q) (B : List (List ℤ)) (m : ℕ)
    {r : ℕ} (hr : r < Q) : (evalBuckets Q B).coeff (m * Q + r) = (B.getD r []).getD m 0 := by
  rw [evalBuckets, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul']
  refine (Finset.sum_eq_single r (fun u hu hne ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot)).trans ?_
  · have huQ := Finset.mem_range.mp hu; split_ifs with hle <;> try rfl
    rw [coeff_comp_X_pow _ hQ]; split_ifs with hdvd <;> try rfl
    obtain ⟨k, _⟩ := hdvd; have hmod := congrArg (· % Q) (show m * Q + r = Q * k + u by omega)
    rw [mul_comm m Q, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
      Nat.mod_eq_of_lt huQ] at hmod; exact absurd hmod.symm hne
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left r (m * Q)) h), Nat.add_sub_cancel,
      coeff_comp_X_pow _ hQ, ite_eq_left_iff.mpr (fun h ↦ absurd (dvd_mul_left Q m) h),
      Nat.mul_div_left m hQ, coeff_listToPoly]

private lemma evalBuckets_bucketsOfList {Q : ℕ} (hQ : 0 < Q) (p : List ℤ) :
    evalBuckets Q (bucketsOfList Q p) = listToPoly p := by
  ext n; set r := n % Q; have hr : r < Q := Nat.mod_lt n hQ
  rw [← Nat.div_add_mod' n Q, coeff_evalBuckets hQ _ (n / Q) hr, bucketsOfList,
    List.getD_eq_getElem _ [] (by simp [hr]), List.getElem_map, List.getElem_range,
    getD_takeEveryAux hQ p.length (p.drop r) (by simp), getD_drop, add_comm r _, coeff_listToPoly]

private def addBuckets := List.zipWith listAdd
private lemma length_addBuckets {Q : ℕ} {A B : List (List ℤ)} (hA : A.length = Q)
    (hB : B.length = Q) : (addBuckets A B).length = Q := by simp [addBuckets, hA, hB]

private lemma evalBuckets_addBuckets (Q : ℕ) {A B : List (List ℤ)} (hA : A.length = Q)
    (hB : B.length = Q) : evalBuckets Q (addBuckets A B) = evalBuckets Q A + evalBuckets Q B := by
  rw [evalBuckets, evalBuckets, evalBuckets, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; have hrQ := Finset.mem_range.mp hr
  rw [show (addBuckets A B).getD r [] = listAdd (A.getD r []) (B.getD r []) by
      rw [addBuckets, List.getD_eq_getElem _ [] (by simp [hA, hB]; omega), List.getElem_zipWith,
        List.getD_eq_getElem A [] (hA ▸ hrQ), List.getD_eq_getElem B [] (hB ▸ hrQ)],
    listToPoly_listAdd, Polynomial.add_comp, mul_add]

private def shiftBuckets (Q s : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  (B.drop (Q - s)).map (0 :: ·) ++ B.take (Q - s)
private lemma length_shiftBuckets {Q s : ℕ} {B : List (List ℤ)} (hB : B.length = Q) :
    (shiftBuckets Q s B).length = Q := by simp [shiftBuckets, hB]

private lemma getD_shiftBuckets {Q s r : ℕ} (hs : s ≤ Q) (hr : r < Q) {B : List (List ℤ)}
    (hB : B.length = Q) : (shiftBuckets Q s B).getD r [] =
      if r < s then 0 :: B.getD (Q - s + r) [] else B.getD (r - s) [] := by
  have hdl : ((B.drop (Q - s)).map (0 :: ·)).length = s := by simp [hB]; omega
  rw [shiftBuckets, List.getD_eq_getElem _ [] (by simp [hB]; omega)]; split_ifs with hrs
  · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_drop,
      List.getD_eq_getElem B [] (by omega)]
  · rw [List.getElem_append_right (by omega)]; simp_rw [hdl]
    rw [List.getElem_take, List.getD_eq_getElem B [] (by omega)]

private lemma evalBuckets_shiftBuckets {Q s : ℕ} (hQ : 0 < Q) (hs : s ≤ Q) {B : List (List ℤ)}
    (hB : B.length = Q) :
    evalBuckets Q (shiftBuckets Q s B) = Polynomial.X ^ s * evalBuckets Q B := by
  ext n; set q := n / Q; set rem := n % Q
  have hn : q * Q + rem = n := Nat.div_add_mod' n Q; have hr : rem < Q := Nat.mod_lt n hQ
  conv_lhs => rw [← hn]
  rw [coeff_evalBuckets hQ _ q hr, getD_shiftBuckets hs hr hB, Polynomial.coeff_X_pow_mul']
  split_ifs with hrs hle hle
  · have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul, zero_add] at hn; omega
    have hqQ : Q ≤ q * Q := Nat.le_mul_of_pos_left Q hq0
    rw [show q = (q - 1) + 1 by omega, List.getD_cons_succ,
      ← coeff_evalBuckets hQ B (q - 1) (by omega)]
    congr 1; rw [Nat.sub_mul, one_mul]; zify [hqQ, hs, hle]
    linarith [show (q * Q : ℤ) + rem = n by exact_mod_cast hn]
  · rw [show q = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_not_lt fun hq ↦ by
      have := Nat.le_mul_of_pos_left Q hq; omega)]; simp
  · rw [← coeff_evalBuckets hQ B q (by omega)]; congr 1; rw [← hn]; omega
  · rw [← hn] at hle; omega

private def mulGeomBucketsAux (Q r : ℕ) : ℕ → ℕ → List (List ℤ) → List (List ℤ)
  | 0, _, _ => List.replicate Q []
  | _ + 1, 0, _ => List.replicate Q []
  | _ + 1, 1, B => B
  | fuel + 1, c + 2, B =>
    let m := (c + 2) / 2; let h := mulGeomBucketsAux Q r fuel m B
    let dbl := addBuckets h (shiftBuckets Q (m * r) h)
    if (c + 2) % 2 = 0 then dbl else addBuckets dbl (shiftBuckets Q ((c + 1) * r) B)

private lemma mulGeomBucketsAux_spec {Q : ℕ} (hQ : 0 < Q) (r fuel c : ℕ) (hc : c ≤ fuel)
    (hcr : c * r ≤ Q) (B : List (List ℤ)) (hB : B.length = Q) :
    (mulGeomBucketsAux Q r fuel c B).length = Q ∧
      evalBuckets Q (mulGeomBucketsAux Q r fuel c B) = geomPoly r c * evalBuckets Q B := by
  have hzero : evalBuckets Q (List.replicate Q []) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simp [Finset.mem_range.mp hi]), List.getElem_replicate]
    simp [listToPoly]
  induction fuel generalizing c with
  | zero => obtain rfl : c = 0 := by omega
            exact ⟨List.length_replicate, by simp [mulGeomBucketsAux, geomPoly, hzero]⟩
  | succ fuel ih => match c with
    | 0 => exact ⟨List.length_replicate, by simp [mulGeomBucketsAux, geomPoly, hzero]⟩
    | 1 => exact ⟨hB, by simp [mulGeomBucketsAux, geomPoly]⟩
    | c + 2 =>
      set m := (c + 2) / 2
      have hmr : m * r ≤ Q := (Nat.mul_le_mul_right r (Nat.div_le_self (c + 2) 2)).trans hcr
      obtain ⟨hlh, heh⟩ := ih m (by omega) hmr; rw [mulGeomBucketsAux]
      set h := mulGeomBucketsAux Q r fuel m B; set dbl := addBuckets h (shiftBuckets Q (m * r) h)
      have hld := length_addBuckets hlh (length_shiftBuckets (s := m * r) hlh)
      have hed : evalBuckets Q dbl = geomPoly r (2 * m) * evalBuckets Q B := by
        rw [evalBuckets_addBuckets Q hlh (length_shiftBuckets hlh),
          evalBuckets_shiftBuckets hQ hmr hlh, heh, geomPoly_two_mul]; ring
      split_ifs with hev
      · exact ⟨hld, by rw [hed, show 2 * m = c + 2 by omega]⟩
      · have hcr1 : (c + 1) * r ≤ Q := by nlinarith
        refine ⟨length_addBuckets hld (length_shiftBuckets hB), ?_⟩
        rw [evalBuckets_addBuckets Q hld (length_shiftBuckets hB),
          evalBuckets_shiftBuckets hQ hcr1 hB, hed, show 2 * m = c + 1 by omega]
        (conv_rhs => rw [show c + 2 = (c + 1) + 1 by omega, geomPoly, Finset.sum_range_succ,
          ← geomPoly]); ring

private def mulGeomBucketsProd (Q : ℕ) : ℕ → List (List ℤ) → List (List ℤ)
  | 0, B => B
  | k + 1, B =>
    mulGeomBucketsProd Q k (mulGeomBucketsAux Q (k + 1) (Q / (k + 1)) (Q / (k + 1)) B)
private lemma mulGeomBucketsProd_spec {Q k : ℕ} (hQ : 0 < Q) (B : List (List ℤ))
    (hB : B.length = Q) : (mulGeomBucketsProd Q k B).length = Q ∧
      evalBuckets Q (mulGeomBucketsProd Q k B) =
        evalBuckets Q B * ∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r) := by
  induction k generalizing B with
  | zero => exact ⟨hB, by simp [mulGeomBucketsProd]⟩
  | succ k ih =>
    obtain ⟨hl1, he1⟩ :=
      mulGeomBucketsAux_spec hQ (k + 1) _ _ le_rfl (Nat.div_mul_le_self Q (k + 1)) B hB
    obtain ⟨hl2, he2⟩ := ih _ hl1
    exact ⟨hl2, by rw [mulGeomBucketsProd, he2, he1, Finset.prod_Icc_succ_top (by omega)]; ring⟩

/-! ### General residue-inversion bridge theorem -/

private noncomputable def fallPoly (t : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.Icc 1 t, (Polynomial.X + Polynomial.C (i : ℤ))
private lemma eval_fallPoly (t m : ℕ) :
    (fallPoly t).eval (m : ℤ) = ((t.factorial * Nat.choose (m + t) t : ℕ) : ℤ) := by
  induction t with | zero => simp [fallPoly] | succ t ih =>
    rw [fallPoly, Finset.prod_Icc_succ_top (by omega), ← fallPoly, Polynomial.eval_mul, ih,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    norm_cast; refine Nat.mul_right_cancel (Nat.factorial_pos m) ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial (show t ≤ m + t by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show t + 1 ≤ m + (t + 1) by omega)
    rw [Nat.add_sub_cancel] at h1 h2
    rw [mul_right_comm _ (m + (t + 1)) m.factorial, mul_comm t.factorial, h1,
      mul_comm _ (m + (t + 1)), ← add_assoc, ← Nat.factorial_succ, add_assoc, ← h2]; ring

private noncomputable def extractRes (Q r : ℕ) (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ f.coeff (m * Q + r)
private lemma coeff_extractRes (Q r m : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff m (extractRes Q r f) = PowerSeries.coeff (m * Q + r) f :=
  PowerSeries.coeff_mk m _

private lemma extractRes_comp_X_pow_mul {Q r : ℕ} (hr : r < Q) (g : ℤ[X])
    (f : PowerSeries ℤ) :
    extractRes Q r (((g.comp (Polynomial.X ^ Q) : ℤ[X]) : PowerSeries ℤ) * f) =
      (g : PowerSeries ℤ) * extractRes Q r f := by
  have hx1 (u : PowerSeries ℤ) :
      extractRes Q r (PowerSeries.X ^ Q * u) = PowerSeries.X * extractRes Q r u := by
    ext m; rw [coeff_extractRes, PowerSeries.coeff_X_pow_mul']; cases m with
    | zero => simp [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hr))]
    | succ m => rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [Nat.succ_mul]; omega) h),
        PowerSeries.coeff_succ_X_mul, coeff_extractRes,
        show (m + 1) * Q + r - Q = m * Q + r by rw [Nat.succ_mul]; omega]
  induction g using Polynomial.induction_on generalizing f with
  | C a => rw [Polynomial.C_comp, Polynomial.coe_C]; ext m; simp [coeff_extractRes]
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coe_add, add_mul, show ∀ u v : PowerSeries ℤ,
      extractRes Q r (u + v) = extractRes Q r u + extractRes Q r v from fun u v ↦ by
        ext m; simp [coeff_extractRes], ihp, ihq, Polynomial.coe_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, ih (PowerSeries.X ^ Q * f), hx1]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]; ring

private lemma one_sub_X_pow_mul_natDegree (k : ℕ) {H : ℤ[X]} (hH : H ≠ 0) :
    (1 - Polynomial.X : ℤ[X]) ^ k * H ≠ 0 ∧
      ((1 - Polynomial.X : ℤ[X]) ^ k * H).natDegree = k + H.natDegree := by
  have hneg : ∀ p : ℤ[X], ((-1 : ℤ[X]) ^ k * p).natDegree = p.natDegree := fun p ↦ by
    induction k with | zero => simp | succ k ih => simp [pow_succ', ih]
  have hmon : ((Polynomial.X - 1 : ℤ[X]) ^ k).Monic := (Polynomial.monic_X_sub_C _).pow k
  have hmul : (-1 : ℤ[X]) ^ k * ((1 - Polynomial.X : ℤ[X]) ^ k * H) =
      (Polynomial.X - 1 : ℤ[X]) ^ k * H := by rw [← mul_assoc, ← mul_pow]; congr 2; ring
  refine ⟨fun hz ↦ mul_ne_zero hmon.ne_zero hH (by rw [← hmul, hz, mul_zero]), ?_⟩
  rw [← hneg, hmul, hmon.natDegree_mul' hH, Polynomial.natDegree_pow, ← Polynomial.C_1,
    Polynomial.natDegree_X_sub_C, mul_one]

/-- Single general bridge theorem for Section 6 congruences: if `B` is a list of `Q` residue
buckets whose `evalBuckets Q B` gives the numerator of $((1 - X^Q)^k) \mathcal{F}_k(X)$ of
degree $\le k^2 + k Q$ and `checkAllBuckets k Mmult B` evaluates to `true`, then
$R_k(n + Q M) \equiv R_k(n) \pmod{M}$ for every $n > k^2$ and `Nat.Coprime M Mmult`. -/
theorem durfeeTriangleCount_modEq_of_checkModDiv {k Q Mmult : ℕ} (hQ : 0 < Q)
    (hMmult : 0 < Mmult) (B : List (List ℤ)) (hB : B.length = Q)
    (hprod : ((1 - PowerSeries.X ^ Q) ^ k : PowerSeries ℤ) * durfeeTriangleSeries ℤ k =
      (evalBuckets Q B : PowerSeries ℤ))
    (hdeg : (evalBuckets Q B).natDegree ≤ k ^ 2 + k * Q)
    (hcheck : checkAllBuckets k Mmult B = true) :
    ∀ {M n : ℕ}, Nat.Coprime M Mmult → k ^ 2 < n →
      durfeeTriangleCount k (n + Q * M) ≡ durfeeTriangleCount k n [MOD M] := by
  intro M n hM hn
  let b : Fin Q → ℕ → ℤ := fun r j ↦ (taylorAtOne (B.getD r.1 [])).getD j 0
  let Qpoly : Fin Q → ℤ[X] := fun r ↦ ∑ j ∈ Finset.range k,
    Polynomial.C (((Mmult : ℤ) * b r j) / ((k - 1 - j).factorial : ℤ)) * fallPoly (k - 1 - j)
  let P : Fin Q → ℚ[X] := fun r ↦ Polynomial.C (Mmult : ℚ)⁻¹ * (Qpoly r).map (Int.castRingHom ℚ)
  have hM0 : (Mmult : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMmult.ne'
  have hP_int : ∀ r : Fin Q, ∀ j : ℕ, ∃ z : ℤ, ((Mmult : ℚ) * (P r).coeff j) = (z : ℚ) :=
    fun r j ↦ ⟨(Qpoly r).coeff j, by simp [P, ← mul_assoc, mul_inv_cancel₀ hM0]⟩
  have hP_eval : ∀ n₀ : ℕ, k ^ 2 < n₀ → (durfeeTriangleCount k n₀ : ℚ) =
      (P ⟨(n₀ % Q), Nat.mod_lt n₀ hQ⟩).eval ((n₀ / Q : ℕ) : ℚ) := by
    intro n₀ hn₀
    let r : Fin Q := ⟨n₀ % Q, Nat.mod_lt n₀ hQ⟩; let m : ℕ := n₀ / Q
    have hdecomp : m * Q + r.1 = n₀ := Nat.div_add_mod' n₀ Q
    let Nr : ℤ[X] := listToPoly (B.getD r.1 [])
    let Hr : ℤ[X] := (listToPoly ((taylorAtOne (B.getD r.1 [])).drop k)).comp (1 - Polynomial.X)
    let Rr : ℤ[X] := ∑ j ∈ Finset.range k, Polynomial.C (b r j) * (1 - Polynomial.X) ^ j
    have hNr_eq : Nr = Rr + (1 - Polynomial.X) ^ k * Hr := by
      have h := congrArg (·.comp (1 - Polynomial.X))
        (listToPoly_split_drop (taylorAtOne (B.getD r.1 [])) k)
      rw [listToPoly_taylorAtOne, Polynomial.comp_assoc, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel, Polynomial.comp_X] at h
      simpa only [Nr, Rr, Hr, b, Polynomial.add_comp, Polynomial.sum_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.X_comp] using h
    have hNr_coeff (i : ℕ) : Nr.coeff i = (evalBuckets Q B).coeff (i * Q + r.1) := by
      rw [coeff_listToPoly, coeff_evalBuckets hQ B i r.2]
    have hHr_zero : Hr.coeff m = 0 := by
      by_contra hnz; set d := Hr.natDegree; have hmd := Polynomial.le_natDegree_of_ne_zero hnz
      have hNr0 : Nr.coeff (k + d) = 0 := by
        rw [hNr_coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg; nlinarith [hdecomp])
      have hRr0 : Rr.coeff (k + d) = 0 := by
        have h1x : (1 - Polynomial.X : ℤ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have := Polynomial.natDegree_C_mul_le (b r j) ((1 - Polynomial.X : ℤ[X]) ^ j)
        have := Polynomial.natDegree_pow_le (p := (1 - Polynomial.X : ℤ[X])) (n := j)
        have := Finset.mem_range.mp hj; nlinarith
      obtain ⟨hne, hdeg_H⟩ := one_sub_X_pow_mul_natDegree k (H := Hr)
        (fun h0 ↦ hnz (by rw [h0, Polynomial.coeff_zero]))
      rw [hNr_eq, Polynomial.coeff_add, hRr0, zero_add] at hNr0
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rwa [Polynomial.leadingCoeff, hdeg_H])
    have hres_eq : ((1 - PowerSeries.X : PowerSeries ℤ) ^ k) *
        extractRes Q r.1 (durfeeTriangleSeries ℤ k) = (Nr : PowerSeries ℤ) := by
      have h1 := extractRes_comp_X_pow_mul r.2 ((1 - Polynomial.X : ℤ[X]) ^ k)
        (durfeeTriangleSeries ℤ k)
      rw [show (((((1 - Polynomial.X : ℤ[X]) ^ k).comp (Polynomial.X ^ Q)) : ℤ[X]) :
            PowerSeries ℤ) = ((1 - PowerSeries.X ^ Q) ^ k : PowerSeries ℤ) by
          simp [Polynomial.pow_comp, Polynomial.sub_comp], hprod] at h1
      simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
        at h1
      rw [← h1]; ext i; simp [coeff_extractRes, hNr_coeff]
    have hinv_k : (PowerSeries.invOneSubPow ℤ k).val * (1 - PowerSeries.X) ^ k = 1 := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
      exact (PowerSeries.invOneSubPow ℤ k).val_inv
    have hm_int : (durfeeTriangleCount k n₀ : ℤ) =
        ∑ j ∈ Finset.range k, b r j * (Nat.choose (m + (k - 1 - j)) (k - 1 - j) : ℤ) := by
      have hm_c := congrArg
        (fun p ↦ PowerSeries.coeff m ((PowerSeries.invOneSubPow ℤ k).val * p)) hres_eq
      rw [← mul_assoc, hinv_k, one_mul, coeff_extractRes, hdecomp, coeff_durfeeTriangleSeries,
        hNr_eq, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, mul_add, ← mul_assoc, hinv_k, one_mul, map_add,
        Polynomial.coeff_coe, hHr_zero, add_zero] at hm_c
      have hRr_ps : ((Rr : ℤ[X]) : PowerSeries ℤ) =
          ∑ j ∈ Finset.range k, PowerSeries.C (b r j) * (1 - PowerSeries.X) ^ j := by
        change (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) Rr = _; rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_sub,
          Polynomial.coe_one, Polynomial.coe_X]
      rw [hm_c, hRr_ps, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk := Finset.mem_range.mp hj
      rw [show (PowerSeries.invOneSubPow ℤ k).val * (PowerSeries.C (b r j) * (1 - PowerSeries.X)
            ^ j) = PowerSeries.C (b r j) * ((1 - PowerSeries.X) ^ j * (PowerSeries.invOneSubPow ℤ
            ((k - j) + j)).val) by rw [Nat.sub_add_cancel hjk.le]; ring,
        PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val,
        PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (k - j)
          (Nat.sub_pos_of_lt hjk), PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
        show k - j - 1 = k - 1 - j by omega, add_comm (k - 1 - j) m]
    have hscaled : ((Mmult : ℤ) * (durfeeTriangleCount k n₀ : ℤ)) = (Qpoly r).eval (m : ℤ) := by
      rw [hm_int, Finset.mul_sum, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfac : ((Mmult : ℤ) * b r j) / ((k - 1 - j).factorial : ℤ) *
          ((k - 1 - j).factorial : ℤ) = (Mmult : ℤ) * b r j :=
        Int.ediv_mul_cancel (checkAllBuckets_getD hB hcheck r.2 (Finset.mem_range.mp hj))
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        eval_fallPoly]
      push_cast; rw [← mul_assoc]; (conv_lhs => rw [← hfac]); ring
    have hq := congrArg (Int.cast (R := ℚ)) hscaled
    have hmap := Polynomial.eval_map_apply (p := Qpoly r) (f := Int.castRingHom ℚ) (m : ℤ)
    simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_mul] at hmap hq
    exact (by simp only [P, Polynomial.eval_mul, Polynomial.eval_C, hmap, ← hq, ← mul_assoc,
      inv_mul_cancel₀ hM0, one_mul] : (durfeeTriangleCount k n₀ : ℚ) = (P r).eval (m : ℚ))
  rw [Nat.mul_comm Q M]
  exact durfeeTriangleCount_modEq_of_residue_polys hQ P (fun _ ↦ Mmult) (fun _ ↦ hM.symm)
    hP_int hP_eval n hn

/-! ### Example 6.1: modular congruences for $k = 3, 4, 5, 6$ -/

private lemma durfeeTriangleCount_modEq_of_phiList {k Q Mmult tk : ℕ} (hQ : 0 < Q)
    (hMmult : 0 < Mmult) (htk : tk = triangularNumber k)
    (hdvd : ∀ r ∈ Finset.Icc 1 k, r ∣ Q) {l : List ℤ} (hl : listToPoly l = phiPoly ℤ k)
    (hcheck : checkAllBuckets k Mmult
      (mulGeomBucketsProd Q k (bucketsOfList Q (List.replicate tk 0 ++ l))) = true) :
    ∀ {M n : ℕ}, Nat.Coprime M Mmult → k ^ 2 < n →
      durfeeTriangleCount k (n + Q * M) ≡ durfeeTriangleCount k n [MOD M] := by
  intro M n hM hn
  obtain ⟨hlen, heval⟩ := mulGeomBucketsProd_spec hQ (k := k)
    (bucketsOfList Q (List.replicate tk 0 ++ l)) (length_bucketsOfList Q _)
  have hpoly : evalBuckets Q (mulGeomBucketsProd Q k (bucketsOfList Q
      (List.replicate tk 0 ++ l))) = Polynomial.X ^ triangularNumber k * phiPoly ℤ k *
        ∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r) := by
    rw [heval, evalBuckets_bucketsOfList hQ, listToPoly_replicate_append, htk, hl, mul_assoc]
  refine durfeeTriangleCount_modEq_of_checkModDiv hQ hMmult _ hlen ?_
    (hpoly ▸ natDegree_N_poly_le hQ hdvd) hcheck hM hn
  rw [← show ((QAnalogue.polyQPochhammer ℤ k : ℤ[X]) : PowerSeries ℤ) *
        ((∏ r ∈ Finset.Icc 1 k, geomPoly r (Q / r) : ℤ[X]) : PowerSeries ℤ) =
        ((1 - PowerSeries.X ^ Q) ^ k : PowerSeries ℤ) by
      rw [← Polynomial.coe_mul, polyQPochhammer_mul_prod_geomPoly hdvd]; simp,
    mul_comm ((QAnalogue.polyQPochhammer ℤ k : ℤ[X]) : PowerSeries ℤ), mul_assoc,
    polyQPochhammer_mul_durfeeTriangleSeries ℤ k, hpoly]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]; ring

private def phi3RedList : List ℤ := [1, 2, 1, 2, -1, 0, -1, -1, 1]
private def phi4List : List ℤ := [1, 4, 6, 7, 6, 2, 0, -5, -5, -5, 0, 1, 3, 2, 0, 0, -1]
private def phi5List : List ℤ :=
  [1, 5, 10, 14, 16, 12, 8, -1, -10, -15, -17, -12, -5, 4, 10, 13, 7, 2, -2, -5, -2, -2, 0, 0,
    0, 1]
private def phi6List : List ℤ :=
  [1, 6, 15, 25, 34, 35, 31, 20, 0, -19, -39, -48, -50, -36, -19, 13, 30, 45, 42, 28, 11, -8,
    -21, -24, -15, -9, 2, 3, 5, 3, 2, 2, 0, 0, 0, 0, -1]

private lemma listToPoly_phi4 : listToPoly phi4List = phiPoly ℤ 4 := by
  rw [phiPoly_four]; simp only [phi4List, listToPoly, map_zero, map_neg, map_ofNat, map_one]; ring
private lemma listToPoly_phi5 : listToPoly phi5List = phiPoly ℤ 5 := by
  rw [phiPoly_five]; simp only [phi5List, listToPoly, map_zero, map_neg, map_ofNat, map_one]; ring
private lemma listToPoly_phi6 : listToPoly phi6List = phiPoly ℤ 6 := by
  rw [phiPoly_six]; simp only [phi6List, listToPoly, map_zero, map_neg, map_ofNat, map_one]; ring

/-- **Example 6.1** (lines 1218–1220): $R_3(n + 3 M) \equiv R_3(n) \pmod{M}$ for all
$n > 9$ and every $M \in \mathbb{N}$. -/
theorem durfeeTriangleCount_three_modEq (M : ℕ) {n : ℕ} (hn : 9 < n) :
    durfeeTriangleCount 3 (n + 3 * M) ≡ durfeeTriangleCount 3 n [MOD M] := by
  let B3 := mulGeomBucketsAux 3 1 3 3 (mulGeomBucketsAux 3 1 3 3
    (bucketsOfList 3 (List.replicate 6 0 ++ phi3RedList)))
  obtain ⟨hb1, he1⟩ := mulGeomBucketsAux_spec (Q := 3) (by decide) 1 3 3 le_rfl (by decide) _
    (length_bucketsOfList 3 _)
  obtain ⟨hB3, he3⟩ := mulGeomBucketsAux_spec (Q := 3) (by decide) 1 3 3 le_rfl (by decide) _ hb1
  have hB3_poly : evalBuckets 3 B3 =
      Polynomial.X ^ 6 * ((geomPoly 1 3 : ℤ[X]) ^ 2 * listToPoly phi3RedList) := by
    rw [he3, he1, evalBuckets_bucketsOfList (by decide), listToPoly_replicate_append]; ring
  have hred : listToPoly phi3RedList = 1 + 2 * Polynomial.X + Polynomial.X ^ 2 +
      2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 - Polynomial.X ^ 6 - Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
    simp only [phi3RedList, listToPoly, map_zero, map_neg, map_ofNat, map_one]; ring
  refine durfeeTriangleCount_modEq_of_checkModDiv (k := 3) (Q := 3) (Mmult := 1) (by decide)
    (by decide) B3 hB3 ?_ ?_ (by decide) (Nat.coprime_one_right M) (by omega)
  · rw [show ((1 - PowerSeries.X ^ 3) ^ 3 : PowerSeries ℤ) =
          ((geomPoly 1 3 : ℤ[X]) : PowerSeries ℤ) ^ 2 *
            ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) by
          simp [geomPoly, Finset.sum_range_succ, Polynomial.coe_add, Polynomial.coe_pow]; ring,
      durfeeTriangleSeries_eq_X_pow_mul_norm, show triangularNumber 3 = 6 by
        have := two_mul_triangularNumber 3; omega,
      show ∀ a b c d : PowerSeries ℤ, (a * b) * (c * d) = a * c * (b * d) by intros; ring,
      normDurfeeTriangleSeries_three_reduced, hB3_poly, hred]
    change _ = (Polynomial.coeToPowerSeries.ringHom (R := ℤ) _)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]; ring
  · have hg : (geomPoly 1 3).natDegree ≤ 2 := natDegree_geomPoly_le.trans (by norm_num)
    have hp : (listToPoly phi3RedList).natDegree ≤ 8 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
        rw [coeff_listToPoly, List.getD_eq_default _ _ (by simp [phi3RedList]; omega)]
    rw [hB3_poly]; refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X_pow]
    have := Polynomial.natDegree_mul_le (p := (geomPoly 1 3) ^ 2) (q := listToPoly phi3RedList)
    have := Polynomial.natDegree_pow_le (p := geomPoly 1 3) (n := 2); omega

/-- **Example 6.1** (lines 1220–1221): $R_4(n + 12 M) \equiv R_4(n) \pmod{M}$ for all
$n > 16$ and every $M \in \mathbb{N}$. -/
theorem durfeeTriangleCount_four_modEq (M : ℕ) {n : ℕ} (hn : 16 < n) :
    durfeeTriangleCount 4 (n + 12 * M) ≡ durfeeTriangleCount 4 n [MOD M] :=
  durfeeTriangleCount_modEq_of_phiList (k := 4) (Q := 12) (Mmult := 1) (tk := 10) (by decide)
    (by decide) (by have := two_mul_triangularNumber 4; omega) (by decide) listToPoly_phi4
    (by decide) (Nat.coprime_one_right M) (by omega)

/-- **Example 6.1** (lines 1221–1222): $R_5(n + 60 M) \equiv R_5(n) \pmod{M}$ for all
$n > 25$ and every $M \in \mathbb{N}$. -/
theorem durfeeTriangleCount_five_modEq (M : ℕ) {n : ℕ} (hn : 25 < n) :
    durfeeTriangleCount 5 (n + 60 * M) ≡ durfeeTriangleCount 5 n [MOD M] :=
  durfeeTriangleCount_modEq_of_phiList (k := 5) (Q := 60) (Mmult := 1) (tk := 15) (by decide)
    (by decide) (by have := two_mul_triangularNumber 5; omega) (by decide) listToPoly_phi5
    (by decide) (Nat.coprime_one_right M) (by omega)

/-- **Example 6.1** (lines 1224–1226): $R_6(n + 60 M) \equiv R_6(n) \pmod{M}$ for all
$n > 36$ whenever $\gcd(M, 3) = 1$. -/
theorem durfeeTriangleCount_six_modEq {M : ℕ} (hM : Nat.Coprime M 3) {n : ℕ} (hn : 36 < n) :
    durfeeTriangleCount 6 (n + 60 * M) ≡ durfeeTriangleCount 6 n [MOD M] :=
  durfeeTriangleCount_modEq_of_phiList (k := 6) (Q := 60) (Mmult := 3) (tk := 21) (by decide)
    (by decide) (by have := two_mul_triangularNumber 6; omega) (by decide) listToPoly_phi6
    (by decide) hM (by omega)

end Papers.arxiv_2507_19047
