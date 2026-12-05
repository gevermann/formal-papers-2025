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
public import Papers.arxiv_2507_19047.Asymptotics
public import Papers.arxiv_2507_19047.StepRationality

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Generating Functions for Fixed Durfee Triangles

Proves Corollary 3.7 (`cor:alphad:1`), Theorem 4.1 (`thm:Fk:denom`), Lemma 4.2
(`lem:Fk:denom:odd`), Theorem 1.1 (`thm:Rk:gf:rat:intro`), and $\varphi_k(1) = 2^k$ from Guru
Sharan and Straub (`arXiv:2507.19047`), plus Figure 1 (`fig:durfee`) and explicit $k = 1..6$
formulas (`phiPoly_one..six`, Example 4.3; `normDurfeeTriangleSeries_one..four`). All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Compiled `partitions-rook-decomposition.tex` (`arXiv:2507.19047`):
Figure 1, Theorem 1.1, Corollary 3.7, Section 4 (Theorem 4.1, Lemma 4.2, Example 4.3), and
Section 5. Errata: none.
-/

public section

namespace Papers.arxiv_2507_19047

open Filter Finset
open scoped Polynomial

/-! ### Figure 1 sanity check -/

/-- The Figure 1 partition $\lambda = (6, 4, 2, 1)$ of $13$. -/
def fig1Partition : Nat.Partition 13 := Nat.Partition.ofSums 13 {6, 4, 2, 1} rfl

private lemma fig1Partition_rowLen (j : ℕ) :
    (YoungDiagram.ofPartition fig1Partition).rowLen j = [6, 4, 2, 1].getD j 0 := by
  have hparts : fig1Partition.parts = ({6, 4, 2, 1} : Multiset ℕ) := by
    simp [fig1Partition, Nat.Partition.ofSums]
  have hsort : ({6, 4, 2, 1} : Multiset ℕ).sort (· ≥ ·) = [6, 4, 2, 1] :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ Nat.le_antisymm hba hab)
      (Multiset.pairwise_sort _ _) (by decide)
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq ({6, 4, 2, 1} : Multiset ℕ) (· ≥ ·)))
  rw [YoungDiagram.rowLen_ofPartition, hparts, hsort]

/-- Figure 1: the Durfee triangle size of $\lambda = (6, 4, 2, 1)$ equals `4`
(`\label{fig:durfee}`). -/
theorem durfeeTriangle_fig1 : durfeeTriangle fig1Partition = 4 := by
  rw [durfeeTriangle_eq_iff]; simp_rw [fig1Partition_rowLen]
  refine ⟨fun j hj ↦ ?_, fun h ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide
  · have h2 := h 2 (by omega); revert h2; decide

/-- Figure 1: the Durfee square size of $\lambda = (6, 4, 2, 1)$ equals `2`
(`\label{fig:durfee}`). -/
theorem durfeeSquare_fig1 :
    (∀ j < 2, 2 ≤ (YoungDiagram.ofPartition fig1Partition).rowLen j) ∧
      ¬ (∀ j < 3, 3 ≤ (YoungDiagram.ofPartition fig1Partition).rowLen j) := by
  simp_rw [fig1Partition_rowLen]
  refine ⟨fun j hj ↦ ?_, fun h ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
  · have h2 := h 2 (by omega); revert h2; decide

/-! ### Corollary 3.7: $\alpha_d(1) = 1$ -/

private lemma alphaPoly_eval_one_rat {d : ℕ} (hd : 1 ≤ d) : (alphaPoly ℚ d).eval 1 = 1 := by
  have hmk : stepSeries ℚ d = PowerSeries.mk fun n ↦ (stepCount d n : ℚ) := by
    ext n; rw [coeff_stepSeries, PowerSeries.coeff_mk]
  have hrat := qPochhammer_rational_coeff_isBigO hd (alphaPoly ℚ d)
    (fun n ↦ (stepCount d n : ℚ)) (by rw [← hmk]; exact polyQPochhammer_mul_stepSeries ℚ d)
  set a : ℝ := (((alphaPoly ℚ d).eval 1 : ℚ) : ℝ)
  set denom : ℝ := (d.factorial : ℝ) * ((d - 1).factorial : ℝ)
  have hdenom_pos : 0 < denom := by positivity
  have hsub : (fun n : ℕ ↦ ((a - 1) / denom) * (n : ℝ) ^ (d - 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℤ) - 2)) :=
    ((stepCount_isBigO hd).sub hrat).congr
      (fun n ↦ by simp only [a, denom, Rat.cast_natCast]; ring) (fun _ ↦ rfl)
  by_contra hne
  have hne_real : a ≠ 1 := fun h ↦ hne (Rat.cast_injective (by simpa [a] using h))
  set K : ℝ := (a - 1) / denom
  have hK_pos : 0 < |K| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne_real) hdenom_pos.ne')
  obtain ⟨C, hbound⟩ := hsub.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  obtain ⟨M, hM⟩ := exists_nat_gt (C / |K|)
  set n : ℕ := max (max N 1) M
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ M)
  have hn_gt : C < |K| * (n : ℝ) :=
    (div_lt_iff₀' hK_pos).mp (lt_of_lt_of_le hM (by exact_mod_cast le_max_right (max N 1) M))
  have hpow : (n : ℝ) ^ (d - 1) = (n : ℝ) * (n : ℝ) ^ ((d : ℤ) - 2) := by
    rw [← zpow_natCast, show ((d - 1 : ℕ) : ℤ) = 1 + ((d : ℤ) - 2) by omega,
      zpow_add₀ hn_pos.ne', zpow_one]
  have hle := hN n (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (d - 1)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((d : ℤ) - 2)), hpow, ← mul_assoc] at hle
  linarith [le_of_mul_le_mul_right hle (by positivity : (0 : ℝ) < (n : ℝ) ^ ((d : ℤ) - 2))]

/-- **Corollary 3.7** (`\label{cor:alphad:1}`): $\alpha_d(1) = 1$ for all $d \in \mathbb{N}$. -/
theorem alphaPoly_eval_one (R : Type*) [CommRing R] (d : ℕ) : (alphaPoly R d).eval 1 = 1 := by
  have hint : (alphaPoly ℤ d).eval 1 = 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hmap := Polynomial.eval_map_apply (p := alphaPoly ℤ d) (f := Int.castRingHom ℚ) 1
      rw [map_alphaPoly, map_one, alphaPoly_eval_one_rat hd] at hmap
      exact (Int.cast_injective (α := ℚ)) (by simpa using hmap.symm)
  rw [← map_alphaPoly (Int.castRingHom R) d, ← (Int.castRingHom R).map_one,
    Polynomial.eval_map_apply, hint, map_one]

/-! ### Gaussian binomial polynomial API -/

/-- Denominator-cleared $q$-binomial identity in $R[X]$:
for $d \le k$, $\binom{k}{d}_X (X; X)_d (X; X)_{k - d} = (X; X)_k$. -/
theorem polyQBinom_mul_polyQPochhammer (R : Type*) [CommRing R] {k d : ℕ} (hd : d ≤ k) :
    QAnalogue.polyQBinom R k d *
        (QAnalogue.polyQPochhammer R d * QAnalogue.polyQPochhammer R (k - d)) =
      QAnalogue.polyQPochhammer R k := by
  simp only [QAnalogue.polyQBinom_def, QAnalogue.polyQPochhammer_def,
    QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  calc QAnalogue.qBinom (Polynomial.X : R[X]) k d * ((1 - Polynomial.X) ^ d *
        QAnalogue.qFactorial Polynomial.X d * ((1 - Polynomial.X) ^ (k - d) *
        QAnalogue.qFactorial Polynomial.X (k - d)))
      = (1 - Polynomial.X) ^ d * (1 - Polynomial.X) ^ (k - d) *
          (QAnalogue.qBinom Polynomial.X k d * (QAnalogue.qFactorial Polynomial.X d *
          QAnalogue.qFactorial Polynomial.X (k - d))) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hd, QAnalogue.qBinom_mul_qFactorial _ hd]

/-- For $d \le k$, the Gaussian $q$-binomial polynomial $\binom{k}{d}_X \in R[X]$ is monic. -/
theorem monic_polyQBinom (R : Type*) [CommRing R] {k d : ℕ} (hd : d ≤ k) :
    (QAnalogue.polyQBinom R k d).Monic := by
  refine Polynomial.Monic.of_mul_monic_right
    ((QAnalogue.monic_polyQFactorial R d).mul (QAnalogue.monic_polyQFactorial R (k - d))) ?_
  simpa only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def,
    QAnalogue.qBinom_mul_qFactorial Polynomial.X hd] using QAnalogue.monic_polyQFactorial R k

/-- Over a nontrivial commutative ring, $\deg \binom{k}{d}_X = d(k - d)$ for $d \le k$. -/
theorem natDegree_polyQBinom (R : Type*) [CommRing R] [Nontrivial R] {k d : ℕ} (hd : d ≤ k) :
    (QAnalogue.polyQBinom R k d).natDegree = d * (k - d) := by
  have hmul : QAnalogue.polyQBinom R k d *
      (QAnalogue.polyQFactorial R d * QAnalogue.polyQFactorial R (k - d)) =
      QAnalogue.polyQFactorial R k := by
    simp only [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def,
      QAnalogue.qBinom_mul_qFactorial Polynomial.X hd]
  have hdeg := congrArg Polynomial.natDegree hmul
  have hmd := QAnalogue.monic_polyQFactorial R d
  have hmkd := QAnalogue.monic_polyQFactorial R (k - d)
  rw [(monic_polyQBinom R hd).natDegree_mul (hmd.mul hmkd), hmd.natDegree_mul hmkd,
    QAnalogue.natDegree_polyQFactorial, QAnalogue.natDegree_polyQFactorial,
    QAnalogue.natDegree_polyQFactorial] at hdeg
  have h2 (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; obtain ⟨m, hm⟩ := Nat.even_mul_pred_self n; omega
  set m := k - d
  have hkm : k = d + m := (Nat.add_sub_cancel' hd).symm
  have hsum : k * (k - 1) = d * (d - 1) + m * (m - 1) + 2 * (d * m) := by
    rw [hkm]; cases d <;> cases m <;>
      simp [show ∀ x y : ℕ, x + 1 + (y + 1) - 1 = x + y + 1 from fun _ _ ↦ by omega]; ring
  have ha := h2 d; have hb := h2 m; have hab := h2 k; omega

/-! ### Section 4: $\varphi_k(q)$, Theorem 4.1, Lemma 4.2, Theorem 1.1, and $\varphi_k(1) = 2^k$ -/

/-- The numerator polynomial $\varphi_k(q) = \sum_{d=0}^k \binom{k}{d}_q q^d \alpha_d(q)
\alpha_{k - d}(q) \in R[X]$ (`\label{eq:phik:alpha}`). -/
noncomputable def phiPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∑ d ∈ Finset.range (k + 1),
    QAnalogue.polyQBinom R k d * Polynomial.X ^ d * alphaPoly R d * alphaPoly R (k - d)

/-- Unfolding of `phiPoly`. -/
theorem phiPoly_def (R : Type*) [CommRing R] (k : ℕ) :
    phiPoly R k = ∑ d ∈ Finset.range (k + 1),
      QAnalogue.polyQBinom R k d * Polynomial.X ^ d * alphaPoly R d * alphaPoly R (k - d) := by
  unfold phiPoly; rfl

/-- Mapping coefficients along a ring homomorphism `f : R →+* S` preserves `phiPoly`. -/
@[simp, grind =]
theorem map_phiPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (phiPoly R k).map f = phiPoly S k := by
  rw [phiPoly_def, phiPoly_def, ← Polynomial.coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    QAnalogue.map_polyQBinom, map_alphaPoly]

/-- Base case $\varphi_0(q) = 1$. -/
@[simp, grind =]
theorem phiPoly_zero (R : Type*) [CommRing R] : phiPoly R 0 = 1 := by simp [phiPoly_def]

private lemma normDurfeeTriangleSeries_eq_sum (R : Type*) [Semiring R] (k : ℕ) :
    normDurfeeTriangleSeries R k =
      ∑ d ∈ Finset.range (k + 1), PowerSeries.X ^ d * stepSeries R d * stepSeries R (k - d) := by
  ext n
  have h := congrArg (PowerSeries.coeff (n + triangularNumber k)) (durfeeTriangleSeries_eq_sum R k)
  rw [durfeeTriangleSeries_eq_X_pow_mul_norm, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul'] at h
  simpa [Nat.le_add_left _ _, Nat.add_sub_cancel] using h

/-- **Theorem 4.1** (`\label{thm:Fk:denom}`, `\label{eq:Fk:denom}`):
$(q; q)_k F_k(q) = \varphi_k(q)$ in `PowerSeries R`. -/
theorem polyQPochhammer_mul_normDurfeeTriangleSeries (R : Type*) [CommRing R] (k : ℕ) :
    (QAnalogue.polyQPochhammer R k : PowerSeries R) * normDurfeeTriangleSeries R k =
      (phiPoly R k : PowerSeries R) := by
  rw [normDurfeeTriangleSeries_eq_sum, Finset.mul_sum]
  change _ = (Polynomial.coeToPowerSeries.ringHom (R := R)) (phiPoly R k)
  rw [phiPoly_def, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hpoch := congrArg (Polynomial.coeToPowerSeries.ringHom (R := R))
    (polyQBinom_mul_polyQPochhammer R hdk)
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul] at hpoch
  have hreassoc : ∀ a b c x y z : PowerSeries R,
      a * (b * c) * (x * y * z) = a * x * (b * y) * (c * z) := fun _ _ _ _ _ _ ↦ by ring
  rw [← hpoch, hreassoc, polyQPochhammer_mul_stepSeries, polyQPochhammer_mul_stepSeries]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_X]

/-- Constant term $\varphi_k(0) = 1$ (Theorem 4.1). -/
@[simp, grind =]
theorem constantCoeff_phiPoly (R : Type*) [CommRing R] (k : ℕ) :
    (phiPoly R k).coeff 0 = 1 := by
  rw [phiPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  rw [Finset.sum_eq_single 0]
  · simp [QAnalogue.polyQBinom_def]
  · intro d _ hd0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    simp [Polynomial.mul_coeff_zero, Polynomial.coeff_X_pow]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

private lemma natDegree_phiTerm_lt {R : Type*} [CommRing R] [Nontrivial R] {k d : ℕ}
    (hdk : d < k) :
    (QAnalogue.polyQBinom R k d * Polynomial.X ^ d *
        alphaPoly R d * alphaPoly R (k - d)).natDegree < k ^ 2 := by
  have h1 : (QAnalogue.polyQBinom R k d * Polynomial.X ^ d * alphaPoly R d *
      alphaPoly R (k - d)).natDegree ≤ (QAnalogue.polyQBinom R k d).natDegree +
      (Polynomial.X ^ d : R[X]).natDegree + (alphaPoly R d).natDegree +
      (alphaPoly R (k - d)).natDegree :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)) _)
  rw [natDegree_polyQBinom R hdk.le, Polynomial.natDegree_X_pow,
    natDegree_alphaPoly, natDegree_alphaPoly] at h1
  set m := k - d; have hkm : k = d + m := by omega
  have hlt : d * m + d + (d - 1) * d + (m - 1) * m < (d + m) ^ 2 := by
    rcases d with _ | d <;> rcases m with _ | m <;> simp only [Nat.zero_mul, Nat.zero_add,
      Nat.add_zero, Nat.succ_sub_one] <;> nlinarith
  rw [← hkm] at hlt; omega

/-- Vanishing of coefficients of $\varphi_k(q)$ above degree $k^2$ (Theorem 4.1). -/
theorem coeff_phiPoly_eq_zero_of_lt (R : Type*) [CommRing R] (k : ℕ) {n : ℕ} (hn : k ^ 2 < n) :
    (phiPoly R k).coeff n = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [phiPoly_def, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Polynomial.lcoeff_apply]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) with rfl | hlt
    · have htop : (QAnalogue.polyQBinom R d d * Polynomial.X ^ d *
          alphaPoly R d * alphaPoly R 0).natDegree ≤ d ^ 2 := by
        simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, one_mul, alphaPoly_zero,
          mul_one]
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X_pow, natDegree_alphaPoly]
        cases d with | zero => simp | succ d => simp only [Nat.succ_sub_one]; nlinarith
      rw [Nat.sub_self]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (htop.trans_lt hn)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_phiTerm_lt hlt).trans hn)

/-- Coefficient of $q^{k^2}$ in $\varphi_k(q)$ equals $(-1)^{k - 1}$ (Theorem 4.1). -/
theorem coeff_top_phiPoly (R : Type*) [CommRing R] (k : ℕ) :
    (phiPoly R k).coeff (k ^ 2) = (-1 : R) ^ (k - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [phiPoly_def, ← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single k (fun d hd hne ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
        (natDegree_phiTerm_lt (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)) hne)))
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h)]
    simp only [Nat.sub_self, QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, one_mul,
      alphaPoly_zero, mul_one]
    have hk2 : k ^ 2 = (k - 1) * k + k := by
      cases k with | zero => simp | succ k => simp; nlinarith
    rw [hk2, Polynomial.coeff_X_pow_mul, coeff_top_alphaPoly]

/-- Exact degree $\deg \varphi_k = k^2$ over any nontrivial commutative ring (Theorem 4.1). -/
@[simp, grind =]
theorem natDegree_phiPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (phiPoly R k).natDegree = k ^ 2 := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦
    coeff_phiPoly_eq_zero_of_lt R k hn) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_top_phiPoly]; exact (isUnit_one.neg.pow (k - 1)).ne_zero

/-- Leading coefficient of $\varphi_k(q)$ equals $(-1)^{k - 1}$ (Theorem 4.1). -/
theorem leadingCoeff_phiPoly_eq (R : Type*) [CommRing R] (k : ℕ) :
    (phiPoly R k).leadingCoeff = (-1 : R) ^ (k - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [Polynomial.leadingCoeff, natDegree_phiPoly, coeff_top_phiPoly]

/-- **Lemma 4.2** (`\label{lem:Fk:denom:odd}`): for odd $k$, $\varphi_k(-1) = 0$ over any
commutative ring `R` (including characteristic `2`). -/
theorem phiPoly_eval_neg_one_of_odd (R : Type*) [CommRing R] {k : ℕ} (hk : Odd k) :
    (phiPoly R k).eval (-1) = 0 := by
  have hint : (phiPoly ℤ k).eval (-1) = 0 := by
    let f : ℕ → ℤ := fun d ↦ (QAnalogue.polyQBinom ℤ k d).eval (-1) * (-1 : ℤ) ^ d *
      (alphaPoly ℤ d).eval (-1) * (alphaPoly ℤ (k - d)).eval (-1)
    have heval : (phiPoly ℤ k).eval (-1) = ∑ d ∈ Finset.range (k + 1), f d := by
      rw [phiPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [f]
    have href : ∑ d ∈ Finset.range (k + 1), f (k - d) = ∑ d ∈ Finset.range (k + 1), f d := by
      simpa [Nat.add_sub_cancel] using Finset.sum_range_reflect f (k + 1)
    have hneg : ∑ d ∈ Finset.range (k + 1), f (k - d) = - ∑ d ∈ Finset.range (k + 1), f d := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdk : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hbin : QAnalogue.polyQBinom ℤ k (k - d) = QAnalogue.polyQBinom ℤ k d := by
        rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def, QAnalogue.qBinom_sub_self _ hdk]
      have hpow : (-1 : ℤ) ^ (k - d) = -((-1 : ℤ) ^ d) := by
        have hz : ((-1 : ℤ) ^ d) ≠ 0 := pow_ne_zero _ (by decide)
        rw [← mul_right_inj' hz, ← pow_add, Nat.add_sub_cancel' hdk, hk.neg_one_pow, mul_neg,
          ← mul_pow, neg_one_mul, neg_neg, one_pow]
      simp only [f, hbin, Nat.sub_sub_self hdk, hpow]; ring
    linarith [heval, href, hneg]
  rw [← map_phiPoly (Int.castRingHom R) k, show (-1 : R) = (Int.castRingHom R) (-1) by simp,
    Polynomial.eval_map_apply, hint, map_zero]

/-- **Lemma 4.2** (`\label{eq:phik:1q}`): for odd $k$, $1 + X \mid \varphi_k(X)$ in $R[X]$. -/
theorem one_add_X_dvd_phiPoly_of_odd (R : Type*) [CommRing R] {k : ℕ} (hk : Odd k) :
    1 + Polynomial.X ∣ phiPoly R k := by
  rw [show (1 + Polynomial.X : R[X]) = Polynomial.X - Polynomial.C (-1) by simp [add_comm],
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  exact phiPoly_eval_neg_one_of_odd R hk

/-- **Theorem 1.1** (`\label{thm:Rk:gf:rat:intro}`, `\label{eq:Rk:gf:rat:intro}`):
$(q; q)_k \mathcal{F}_k(q) = q^{T_k} \varphi_k(q)$ in `PowerSeries R`. -/
theorem polyQPochhammer_mul_durfeeTriangleSeries (R : Type*) [CommRing R] (k : ℕ) :
    (QAnalogue.polyQPochhammer R k : PowerSeries R) * durfeeTriangleSeries R k =
      PowerSeries.X ^ triangularNumber k * (phiPoly R k : PowerSeries R) := by
  rw [durfeeTriangleSeries_eq_X_pow_mul_norm, mul_left_comm,
    polyQPochhammer_mul_normDurfeeTriangleSeries]

/-- Section 5 (`\label{thm:Rk:asy}` proof, lines 1013–1019): $\varphi_k(1) = 2^k$. -/
theorem phiPoly_eval_one (R : Type*) [CommRing R] (k : ℕ) :
    (phiPoly R k).eval 1 = (2 : R) ^ k := by
  rw [phiPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, QAnalogue.polyQBinom_eval_one, alphaPoly_eval_one, one_pow, mul_one]
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Bivariate specialization and explicit small-$k$ formulas (Example 4.3) -/

private noncomputable def bivarBetaStep {R : Type*} [CommRing R] (m : ℕ)
    (q : (R[X])[X]) : (R[X])[X] :=
  (1 - Polynomial.C (Polynomial.X ^ (m + 1)) * Polynomial.X) * Polynomial.C (q.eval Polynomial.X) -
    Polynomial.X ^ 2 * Polynomial.C (1 - Polynomial.X ^ (m + 1)) *
      q.comp (Polynomial.C Polynomial.X * Polynomial.X)

/-- Bivariate specialization $\alpha_d(q, \dots, q, y) \in (R[q])[y]$ sending
$(x_1, \dots, x_{d-1}, x_d) \mapsto (q, \dots, q, y)$. -/
noncomputable def bivarAlphaPoly (R : Type*) [CommRing R] : ℕ → (R[X])[X]
  | 0 => 1
  | 1 => 1
  | m + 2 => -(bivarBetaStep m (bivarAlphaPoly R (m + 1))).divByMonic (Polynomial.X - 1)

/-- Base case `bivarAlphaPoly R 0 = 1`. -/
@[simp, grind =]
theorem bivarAlphaPoly_zero (R : Type*) [CommRing R] : bivarAlphaPoly R 0 = 1 := by
  unfold bivarAlphaPoly; rfl

/-- Base case `bivarAlphaPoly R 1 = 1`. -/
@[simp, grind =]
theorem bivarAlphaPoly_one (R : Type*) [CommRing R] : bivarAlphaPoly R 1 = 1 := by
  unfold bivarAlphaPoly; rfl

/-- Multiplicative recurrence for `bivarAlphaPoly`. -/
theorem one_sub_X_mul_bivarAlphaPoly (R : Type*) [CommRing R] (m : ℕ) :
    (1 - Polynomial.X) * bivarAlphaPoly R (m + 2) =
      (1 - Polynomial.C (Polynomial.X ^ (m + 1)) * Polynomial.X) *
          Polynomial.C ((bivarAlphaPoly R (m + 1)).eval Polynomial.X) -
        Polynomial.X ^ 2 * Polynomial.C (1 - Polynomial.X ^ (m + 1)) *
          (bivarAlphaPoly R (m + 1)).comp (Polynomial.C Polynomial.X * Polynomial.X) := by
  let q := bivarAlphaPoly R (m + 1)
  change (1 - Polynomial.X) * bivarAlphaPoly R (m + 2) = bivarBetaStep m q
  have hmod : (bivarBetaStep m q) %ₘ (Polynomial.X - 1) = 0 := by
    rw [← Polynomial.C_1, Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C _),
      Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, bivarBetaStep]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_comp]; ring
  have hdiv := Polynomial.modByMonic_add_div (bivarBetaStep m q) (Polynomial.X - 1)
  rw [hmod, zero_add] at hdiv
  rw [show bivarAlphaPoly R (m + 2) = -(bivarBetaStep m q).divByMonic (Polynomial.X - 1) by
    conv_lhs => unfold bivarAlphaPoly; rfl,
    show (1 - Polynomial.X) * -(bivarBetaStep m q).divByMonic (Polynomial.X - 1) =
      (Polynomial.X - 1) * ((bivarBetaStep m q).divByMonic (Polynomial.X - 1)) by ring, hdiv]

private lemma bivarAlphaPoly_eq_of_one_sub_X_mul {R : Type*} [CommRing R] {m : ℕ}
    {a : (R[X])[X]} (ha : (1 - Polynomial.X) * a = bivarBetaStep m (bivarAlphaPoly R (m + 1))) :
    bivarAlphaPoly R (m + 2) = a := by
  have hmon : (Polynomial.X - (1 : (R[X])[X])).Monic := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C _
  rw [show bivarAlphaPoly R (m + 2) =
      -(bivarBetaStep m (bivarAlphaPoly R (m + 1))).divByMonic (Polynomial.X - 1) by
    conv_lhs => unfold bivarAlphaPoly; rfl,
    show bivarBetaStep m (bivarAlphaPoly R (m + 1)) = (Polynomial.X - 1) * (-a) by rw [← ha]; ring,
    Polynomial.mul_divByMonic_cancel_left (-a) hmon, neg_neg]

private noncomputable def bivarEval (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial (Fin d) R →+* (R[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) fun i : Fin d ↦
    if i.1 + 1 = d then Polynomial.X else Polynomial.C Polynomial.X

private lemma bivarEval_X {R : Type*} [CommRing R] (d : ℕ) (i : Fin d) :
    bivarEval R d (MvPolynomial.X i) =
      if i.1 + 1 = d then Polynomial.X else Polynomial.C Polynomial.X := by simp [bivarEval]

private lemma bivarAlphaPoly_eq_bivarEval (R : Type*) [CommRing R] (d : ℕ) :
    bivarAlphaPoly R d = bivarEval R d (mvAlphaPoly R d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ m =>
      refine bivarAlphaPoly_eq_of_one_sub_X_mul (R := R) ?_
      let r1 : MvPolynomial (Fin (m + 1)) R →+* (R[X])[X] :=
        (bivarEval R (m + 2)).comp (MvPolynomial.rename (R := R) Fin.castSucc).toRingHom
      let r2 : MvPolynomial (Fin (m + 1)) R →+* (R[X])[X] :=
        (Polynomial.C.comp (Polynomial.evalRingHom Polynomial.X)).comp (bivarEval R (m + 1))
      have hren (p : MvPolynomial (Fin (m + 1)) R) :
          bivarEval R (m + 2) (MvPolynomial.rename Fin.castSucc p) =
            Polynomial.C ((bivarEval R (m + 1) p).eval Polynomial.X) := by
        change r1 p = r2 p
        refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp [r1, r2, bivarEval])
          fun i ↦ ?_) p
        have hi : i.1 + 1 ≠ m + 2 := by omega
        simp only [r1, r2, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.rename_X, bivarEval_X, Fin.val_castSucc,
          Polynomial.coe_evalRingHom, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        split_ifs <;> simp
      let s1 : MvPolynomial (Fin (m + 1)) R →+* (R[X])[X] :=
        (bivarEval R (m + 2)).comp (MvPolynomial.aeval (R := R) fun i : Fin (m + 1) ↦
          if i = Fin.last m then
            MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
          else MvPolynomial.X i.castSucc).toRingHom
      let s2 : MvPolynomial (Fin (m + 1)) R →+* (R[X])[X] :=
        (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Polynomial.X * Polynomial.X)).comp
          (bivarEval R (m + 1))
      have hsh (p : MvPolynomial (Fin (m + 1)) R) :
          bivarEval R (m + 2) (MvPolynomial.aeval (fun i : Fin (m + 1) ↦
            if i = Fin.last m then
              MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
            else MvPolynomial.X i.castSucc) p) =
            (bivarEval R (m + 1) p).comp (Polynomial.C Polynomial.X * Polynomial.X) := by
        change s1 p = s2 p
        refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp [s1, s2, bivarEval])
          fun i ↦ ?_) p
        simp only [s1, s2, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, Polynomial.coe_eval₂RingHom]
        by_cases hi : i = Fin.last m
        · subst hi
          have hb1 : bivarEval R (m + 2) (MvPolynomial.X (Fin.last m).castSucc) =
              Polynomial.C Polynomial.X := by
            rw [bivarEval_X, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)]
          have hb2 : bivarEval R (m + 2) (MvPolynomial.X (Fin.last (m + 1))) = Polynomial.X := by
            rw [bivarEval_X, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
          have hb3 : bivarEval R (m + 1) (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
            rw [bivarEval_X, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
          simp only [↓reduceIte, map_mul, hb1, hb2, hb3, Polynomial.eval₂_X]
        · have hi1 : i.1 + 1 ≠ m + 1 := fun h ↦ hi (Fin.ext (by simp; omega))
          have hi2 : i.castSucc.1 + 1 ≠ m + 2 := by simp; omega
          simp only [hi, ↓reduceIte, bivarEval_X, ite_eq_right_iff.mpr fun h ↦ absurd h hi1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi2, Polynomial.eval₂_C]
      have h1 := congrArg (bivarEval R (m + 2)) (one_sub_X_last_mul_mvAlphaPoly R m)
      have hlast : (Fin.last (m + 1)).1 + 1 = m + 2 := by simp
      have hcast : (∏ i : Fin (m + 1), bivarEval R (m + 2) (MvPolynomial.X i.castSucc)) =
          Polynomial.C (Polynomial.X ^ (m + 1)) := by
        rw [Finset.prod_congr rfl fun i _ ↦ by
            rw [bivarEval_X, ite_eq_right_iff.mpr fun h ↦ absurd h (by simp; omega)],
          Finset.prod_const, Finset.card_fin, ← map_pow]
      have hprod1 : (∏ i : Fin (m + 2), bivarEval R (m + 2) (MvPolynomial.X i)) =
          Polynomial.C (Polynomial.X ^ (m + 1)) * Polynomial.X := by
        rw [Fin.prod_univ_castSucc, bivarEval_X, ite_eq_left_iff.mpr fun h ↦ absurd hlast h,
          hcast]
      simp only [map_mul, map_sub, map_one, map_pow, map_prod] at h1
      rw [hprod1, hcast, bivarEval_X, ite_eq_left_iff.mpr fun h ↦ absurd hlast h, hren, hsh,
        ← ih, ← map_one Polynomial.C, ← map_sub] at h1; exact h1

/-- Diagonal specialization `y = q` recovers `alphaPoly R d`. -/
theorem bivarAlphaPoly_eval_X (R : Type*) [CommRing R] (d : ℕ) :
    (bivarAlphaPoly R d).eval Polynomial.X = alphaPoly R d := by
  rw [bivarAlphaPoly_eq_bivarEval, alphaPoly_def]
  let φ₁ := (Polynomial.evalRingHom (Polynomial.X : R[X])).comp (bivarEval R d)
  let φ₂ : MvPolynomial (Fin d) R →+* R[X] :=
    (MvPolynomial.aeval (R := R) fun _ : Fin d ↦ (Polynomial.X : R[X])).toRingHom
  change φ₁ (mvAlphaPoly R d) = φ₂ (mvAlphaPoly R d)
  refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ by simp [φ₁, φ₂, bivarEval])
    fun i ↦ ?_) (mvAlphaPoly R d)
  simp only [φ₁, φ₂, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_evalRingHom,
    bivarEval_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  split_ifs <;> simp

private lemma bivar_step_eq {R : Type*} [CommRing R] {m : ℕ} {P Q : (R[X])[X]}
    (hP : bivarAlphaPoly R (m + 1) = P)
    (h : (1 - Polynomial.X) * Q = (1 - Polynomial.C Polynomial.X ^ (m + 1) * Polynomial.X) *
        (Polynomial.C.comp (Polynomial.evalRingHom (Polynomial.X : R[X]))) P -
      Polynomial.X ^ 2 * (1 - Polynomial.C Polynomial.X ^ (m + 1)) *
        Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Polynomial.X * Polynomial.X) P) :
    bivarAlphaPoly R (m + 2) = Q := by
  refine bivarAlphaPoly_eq_of_one_sub_X_mul ?_; rw [bivarBetaStep, hP]
  change _ = (1 - Polynomial.C (Polynomial.X ^ (m + 1)) * Polynomial.X) *
      (Polynomial.C.comp (Polynomial.evalRingHom (Polynomial.X : R[X]))) P -
    Polynomial.X ^ 2 * Polynomial.C (1 - Polynomial.X ^ (m + 1)) *
      Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Polynomial.X * Polynomial.X) P
  rw [map_pow, map_sub, map_one, map_pow]; exact h

private lemma bivarAlphaPoly_two (R : Type*) [CommRing R] : bivarAlphaPoly R 2 =
    Polynomial.X * (1 - Polynomial.C Polynomial.X) + 1 := by
  refine bivar_step_eq (bivarAlphaPoly_one R) ?_; simp only [map_one]; ring

private lemma bivarAlphaPoly_three (R : Type*) [CommRing R] :
    bivarAlphaPoly R 3 =
      let q : (R[X])[X] := Polynomial.C Polynomial.X; let y : (R[X])[X] := Polynomial.X
      (1 + q - q ^ 2) + y ^ 2 * (q ^ 4 - q ^ 3 - q ^ 2 + q) +
        y * (q ^ 4 - q ^ 3 - 2 * q ^ 2 + q + 1) := by
  refine bivar_step_eq (bivarAlphaPoly_two R) ?_
  simp only [map_add, map_sub, map_mul, map_one, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; ring

private lemma bivarAlphaPoly_four (R : Type*) [CommRing R] :
    bivarAlphaPoly R 4 =
      let q : (R[X])[X] := Polynomial.C Polynomial.X; let y : (R[X])[X] := Polynomial.X
      (1 + 2 * q - q ^ 3 - 2 * q ^ 4 + q ^ 6) +
        y ^ 3 * (-q ^ 9 + q ^ 8 + q ^ 7 - q ^ 5 - q ^ 4 + q ^ 3) +
        y ^ 2 * (-q ^ 9 + 2 * q ^ 7 + 2 * q ^ 6 - q ^ 5 - 3 * q ^ 4 - q ^ 3 + q ^ 2 + q) +
        y * (-q ^ 9 + 2 * q ^ 7 + 2 * q ^ 6 - 4 * q ^ 4 - 2 * q ^ 3 + 2 * q + 1) := by
  refine bivar_step_eq (bivarAlphaPoly_three R) ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RingHom.coe_comp,
    Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; ring

private lemma bivarAlphaPoly_five (R : Type*) [CommRing R] :
    bivarAlphaPoly R 5 =
      let q : (R[X])[X] := Polynomial.C Polynomial.X; let y : (R[X])[X] := Polynomial.X
      (1 + 3 * q + 2 * q ^ 2 - 3 * q ^ 4 - 5 * q ^ 5 - q ^ 6 + 3 * q ^ 8 + 2 * q ^ 9 - q ^ 12) +
        y ^ 4 * (q ^ 16 - q ^ 15 - q ^ 14 + 2 * q ^ 11 - q ^ 8 - q ^ 7 + q ^ 6) +
        y ^ 3 * (q ^ 16 - q ^ 14 - 2 * q ^ 13 - 2 * q ^ 12 + 2 * q ^ 11 + 3 * q ^ 10 + 3 * q ^ 9 -
          3 * q ^ 7 - 2 * q ^ 6 - q ^ 5 + q ^ 4 + q ^ 3) +
        y ^ 2 * (q ^ 16 - 2 * q ^ 13 - 4 * q ^ 12 + 2 * q ^ 10 + 7 * q ^ 9 + 4 * q ^ 8 - q ^ 7 -
          4 * q ^ 6 - 6 * q ^ 5 - q ^ 4 + q ^ 3 + 2 * q ^ 2 + q) +
        y * (q ^ 16 - 2 * q ^ 13 - 4 * q ^ 12 + q ^ 10 + 7 * q ^ 9 + 6 * q ^ 8 - 3 * q ^ 6 -
          8 * q ^ 5 - 4 * q ^ 4 + 2 * q ^ 2 + 3 * q + 1) := by
  refine bivar_step_eq (bivarAlphaPoly_four R) ?_
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, RingHom.coe_comp,
    Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; ring

private lemma bivarAlphaPoly_six (R : Type*) [CommRing R] :
    bivarAlphaPoly R 6 =
      let q : (R[X])[X] := Polynomial.C Polynomial.X; let y : (R[X])[X] := Polynomial.X
      (1 + 4 * q + 5 * q ^ 2 + 3 * q ^ 3 - q ^ 4 - 8 * q ^ 5 - 9 * q ^ 6 - 8 * q ^ 7 -
          2 * q ^ 8 + 5 * q ^ 9 + 9 * q ^ 10 + 7 * q ^ 11 + 3 * q ^ 12 - q ^ 13 - 4 * q ^ 14 -
          2 * q ^ 15 - 2 * q ^ 16 + q ^ 20) +
        y ^ 5 * (-q ^ 25 + q ^ 24 + q ^ 23 - q ^ 20 - q ^ 19 - q ^ 18 + q ^ 17 + q ^ 16 +
          q ^ 15 - q ^ 12 - q ^ 11 + q ^ 10) +
        y ^ 4 * (-q ^ 25 + q ^ 23 + q ^ 22 + 2 * q ^ 21 + q ^ 20 - 2 * q ^ 19 - 4 * q ^ 18 -
          3 * q ^ 17 - q ^ 16 + 2 * q ^ 15 + 4 * q ^ 14 + 4 * q ^ 13 + q ^ 12 - 2 * q ^ 11 -
          2 * q ^ 10 - 2 * q ^ 9 - q ^ 8 + q ^ 7 + q ^ 6) +
        y ^ 3 * (-q ^ 25 + q ^ 22 + 2 * q ^ 21 + 3 * q ^ 20 + 2 * q ^ 19 - 3 * q ^ 18 -
          5 * q ^ 17 - 8 * q ^ 16 - 4 * q ^ 15 + q ^ 14 + 8 * q ^ 13 + 9 * q ^ 12 + 6 * q ^ 11 +
          q ^ 10 - 5 * q ^ 9 - 6 * q ^ 8 - 5 * q ^ 7 + q ^ 5 + 2 * q ^ 4 + q ^ 3) +
        y ^ 2 * (-q ^ 25 + 2 * q ^ 21 + 3 * q ^ 20 + 4 * q ^ 19 + q ^ 18 - 4 * q ^ 17 -
          9 * q ^ 16 - 11 * q ^ 15 - 7 * q ^ 14 + 4 * q ^ 13 + 12 * q ^ 12 + 15 * q ^ 11 +
          12 * q ^ 10 + q ^ 9 - 8 * q ^ 8 - 11 * q ^ 7 - 9 * q ^ 6 - 3 * q ^ 5 + 2 * q ^ 4 +
          3 * q ^ 3 + 3 * q ^ 2 + q) +
        y * (-q ^ 25 + 2 * q ^ 21 + 3 * q ^ 20 + 4 * q ^ 19 + q ^ 18 - 3 * q ^ 17 - 9 * q ^ 16 -
          11 * q ^ 15 - 9 * q ^ 14 + q ^ 13 + 11 * q ^ 12 + 16 * q ^ 11 + 17 * q ^ 10 + 6 * q ^ 9 -
          5 * q ^ 8 - 13 * q ^ 7 - 13 * q ^ 6 - 9 * q ^ 5 - q ^ 4 + 3 * q ^ 3 + 5 * q ^ 2 +
          4 * q + 1) := by
  refine bivar_step_eq (bivarAlphaPoly_five R) ?_
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, RingHom.coe_comp,
    Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]; ring

/-- Explicit formula for $\alpha_5(q)$. -/
theorem alphaPoly_five (R : Type*) [CommRing R] :
    alphaPoly R 5 = 1 + 4 * Polynomial.X + 5 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 -
      Polynomial.X ^ 4 - 8 * Polynomial.X ^ 5 - 9 * Polynomial.X ^ 6 - 8 * Polynomial.X ^ 7 -
      2 * Polynomial.X ^ 8 + 5 * Polynomial.X ^ 9 + 9 * Polynomial.X ^ 10 +
      7 * Polynomial.X ^ 11 + 3 * Polynomial.X ^ 12 - Polynomial.X ^ 13 - 4 * Polynomial.X ^ 14 -
      2 * Polynomial.X ^ 15 - 2 * Polynomial.X ^ 16 + Polynomial.X ^ 20 := by
  rw [← bivarAlphaPoly_eval_X, bivarAlphaPoly_five]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Explicit formula for $\alpha_6(q)$. -/
theorem alphaPoly_six (R : Type*) [CommRing R] :
    alphaPoly R 6 = 1 + 5 * Polynomial.X + 9 * Polynomial.X ^ 2 + 9 * Polynomial.X ^ 3 +
      5 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 5 - 15 * Polynomial.X ^ 6 -
      22 * Polynomial.X ^ 7 - 23 * Polynomial.X ^ 8 - 11 * Polynomial.X ^ 9 +
      3 * Polynomial.X ^ 10 + 20 * Polynomial.X ^ 11 + 25 * Polynomial.X ^ 12 +
      24 * Polynomial.X ^ 13 + 13 * Polynomial.X ^ 14 + Polynomial.X ^ 15 -
      12 * Polynomial.X ^ 16 - 16 * Polynomial.X ^ 17 - 12 * Polynomial.X ^ 18 -
      9 * Polynomial.X ^ 19 + Polynomial.X ^ 20 + 2 * Polynomial.X ^ 21 +
      4 * Polynomial.X ^ 22 + 2 * Polynomial.X ^ 23 + 2 * Polynomial.X ^ 24 +
      2 * Polynomial.X ^ 25 - Polynomial.X ^ 30 := by
  rw [← bivarAlphaPoly_eval_X, bivarAlphaPoly_six]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_C,
    Polynomial.eval_X]; ring

private lemma polyQBinom_self_eq_one (R : Type*) [CommRing R] (k : ℕ) :
    QAnalogue.polyQBinom R k k = 1 := by rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self]

private lemma polyQBinom_symm (R : Type*) [CommRing R] {k d : ℕ} (hd : d ≤ k) :
    QAnalogue.polyQBinom R k (k - d) = QAnalogue.polyQBinom R k d := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def, QAnalogue.qBinom_sub_self _ hd]

private lemma polyQBinom_one_right_eq (R : Type*) [CommRing R] (n : ℕ) :
    QAnalogue.polyQBinom R n 1 = ∑ i ∈ Finset.range n, Polynomial.X ^ i := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, QAnalogue.qInt_def]

private lemma polyQBinom_four_two (R : Type*) [CommRing R] : QAnalogue.polyQBinom R 4 2 =
    1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, ← QAnalogue.polyQBinom_def,
    ← QAnalogue.polyQBinom_def, polyQBinom_symm R (by decide : 1 ≤ 3), polyQBinom_one_right_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma polyQBinom_five_two (R : Type*) [CommRing R] :
    QAnalogue.polyQBinom R 5 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      2 * Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, ← QAnalogue.polyQBinom_def,
    ← QAnalogue.polyQBinom_def, polyQBinom_four_two, polyQBinom_one_right_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma polyQBinom_six_two (R : Type*) [CommRing R] :
    QAnalogue.polyQBinom R 6 2 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 6 + Polynomial.X ^ 7 +
      Polynomial.X ^ 8 := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, ← QAnalogue.polyQBinom_def,
    ← QAnalogue.polyQBinom_def, polyQBinom_five_two, polyQBinom_one_right_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma polyQBinom_six_three (R : Type*) [CommRing R] :
    QAnalogue.polyQBinom R 6 3 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
      3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 2 * Polynomial.X ^ 7 +
      Polynomial.X ^ 8 + Polynomial.X ^ 9 := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, ← QAnalogue.polyQBinom_def,
    ← QAnalogue.polyQBinom_def, polyQBinom_symm R (by decide : 2 ≤ 5), polyQBinom_five_two]; ring

/-- Explicit formula $\varphi_1(q) = 1 + q$. -/
theorem phiPoly_one (R : Type*) [CommRing R] : phiPoly R 1 = 1 + Polynomial.X := by
  rw [phiPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, QAnalogue.polyQBinom_zero_right, polyQBinom_self_eq_one,
    pow_zero, pow_one, one_mul, mul_one, alphaPoly_zero, alphaPoly_one]

/-- Explicit formula $\varphi_2(q) = 1 + 2 q + q^2 + q^3 - q^4$. -/
theorem phiPoly_two (R : Type*) [CommRing R] :
    phiPoly R 2 =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 - Polynomial.X ^ 4 := by
  rw [phiPoly_def]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [polyQBinom_self_eq_one, QAnalogue.polyQBinom_zero_right, polyQBinom_one_right_eq,
    alphaPoly_zero, alphaPoly_one, alphaPoly_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

/-- Explicit formula $\varphi_3(q) = 1 + 3 q + 3 q^2 + 3 q^3 + q^4 - q^5 - q^6 - 2 q^7 + q^9$. -/
theorem phiPoly_three (R : Type*) [CommRing R] :
    phiPoly R 3 = 1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 - Polynomial.X ^ 5 - Polynomial.X ^ 6 - 2 * Polynomial.X ^ 7 +
      Polynomial.X ^ 9 := by
  rw [phiPoly_def]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [polyQBinom_symm R (by decide : 1 ≤ 3), polyQBinom_self_eq_one,
    QAnalogue.polyQBinom_zero_right, polyQBinom_one_right_eq, alphaPoly_zero, alphaPoly_one,
    alphaPoly_two, alphaPoly_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

/-- Explicit formula for $\varphi_4(q)$. -/
theorem phiPoly_four (R : Type*) [CommRing R] :
    phiPoly R 4 = 1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
      6 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 - 5 * Polynomial.X ^ 7 - 5 * Polynomial.X ^ 8 -
      5 * Polynomial.X ^ 9 + Polynomial.X ^ 11 + 3 * Polynomial.X ^ 12 + 2 * Polynomial.X ^ 13 -
      Polynomial.X ^ 16 := by
  rw [phiPoly_def]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [polyQBinom_symm R (by decide : 1 ≤ 4), polyQBinom_self_eq_one,
    QAnalogue.polyQBinom_zero_right, polyQBinom_four_two, polyQBinom_one_right_eq,
    alphaPoly_zero, alphaPoly_one, alphaPoly_two, alphaPoly_three, alphaPoly_four]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

/-- Explicit formula for $\varphi_5(q)$. -/
theorem phiPoly_five (R : Type*) [CommRing R] :
    phiPoly R 5 = 1 + 5 * Polynomial.X + 10 * Polynomial.X ^ 2 + 14 * Polynomial.X ^ 3 +
      16 * Polynomial.X ^ 4 + 12 * Polynomial.X ^ 5 + 8 * Polynomial.X ^ 6 - Polynomial.X ^ 7 -
      10 * Polynomial.X ^ 8 - 15 * Polynomial.X ^ 9 - 17 * Polynomial.X ^ 10 -
      12 * Polynomial.X ^ 11 - 5 * Polynomial.X ^ 12 + 4 * Polynomial.X ^ 13 +
      10 * Polynomial.X ^ 14 + 13 * Polynomial.X ^ 15 + 7 * Polynomial.X ^ 16 +
      2 * Polynomial.X ^ 17 - 2 * Polynomial.X ^ 18 - 5 * Polynomial.X ^ 19 -
      2 * Polynomial.X ^ 20 - 2 * Polynomial.X ^ 21 + Polynomial.X ^ 25 := by
  rw [phiPoly_def]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [polyQBinom_symm R (by decide : 2 ≤ 5), polyQBinom_symm R (by decide : 1 ≤ 5),
    polyQBinom_self_eq_one, QAnalogue.polyQBinom_zero_right, polyQBinom_five_two,
    polyQBinom_one_right_eq, alphaPoly_zero, alphaPoly_one, alphaPoly_two, alphaPoly_three,
    alphaPoly_four, alphaPoly_five]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

/-- **Example 4.3** (lines 807–821): explicit degree-$36$ numerator polynomial $\varphi_6(q)$. -/
theorem phiPoly_six (R : Type*) [CommRing R] :
    phiPoly R 6 = 1 + 6 * Polynomial.X + 15 * Polynomial.X ^ 2 + 25 * Polynomial.X ^ 3 +
      34 * Polynomial.X ^ 4 + 35 * Polynomial.X ^ 5 + 31 * Polynomial.X ^ 6 +
      20 * Polynomial.X ^ 7 - 19 * Polynomial.X ^ 9 - 39 * Polynomial.X ^ 10 -
      48 * Polynomial.X ^ 11 - 50 * Polynomial.X ^ 12 - 36 * Polynomial.X ^ 13 -
      19 * Polynomial.X ^ 14 + 13 * Polynomial.X ^ 15 + 30 * Polynomial.X ^ 16 +
      45 * Polynomial.X ^ 17 + 42 * Polynomial.X ^ 18 + 28 * Polynomial.X ^ 19 +
      11 * Polynomial.X ^ 20 - 8 * Polynomial.X ^ 21 - 21 * Polynomial.X ^ 22 -
      24 * Polynomial.X ^ 23 - 15 * Polynomial.X ^ 24 - 9 * Polynomial.X ^ 25 +
      2 * Polynomial.X ^ 26 + 3 * Polynomial.X ^ 27 + 5 * Polynomial.X ^ 28 +
      3 * Polynomial.X ^ 29 + 2 * Polynomial.X ^ 30 + 2 * Polynomial.X ^ 31 -
      Polynomial.X ^ 36 := by
  rw [phiPoly_def]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [polyQBinom_symm R (by decide : 2 ≤ 6), polyQBinom_symm R (by decide : 1 ≤ 6),
    polyQBinom_self_eq_one, QAnalogue.polyQBinom_zero_right, polyQBinom_six_two,
    polyQBinom_six_three, polyQBinom_one_right_eq, alphaPoly_zero, alphaPoly_one, alphaPoly_two,
    alphaPoly_three, alphaPoly_four, alphaPoly_five, alphaPoly_six]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring

private lemma polyQPochhammer_eq_prod (R : Type*) [CommRing R] (k : ℕ) :
    (QAnalogue.polyQPochhammer R k : PowerSeries R) =
      ∏ i ∈ Finset.range k, (1 - PowerSeries.X ^ (i + 1)) := by
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]

private lemma mul_normDurfee_of_coe {R : Type*} [CommRing R] {k : ℕ} {D N : PowerSeries R}
    {P : R[X]} (hD : ∏ i ∈ Finset.range k, (1 - PowerSeries.X ^ (i + 1)) = D)
    (hP : phiPoly R k = P) (hN : (Polynomial.coeToPowerSeries.ringHom (R := R)) P = N) :
    D * normDurfeeTriangleSeries R k = N := by
  rw [← hD, ← polyQPochhammer_eq_prod, ← hN, Polynomial.coeToPowerSeries.ringHom_apply, ← hP,
    polyQPochhammer_mul_normDurfeeTriangleSeries]

/-- Explicit rational generating function $F_1(q) = (1 + q) / (1 - q)$ (Section 4, line 701). -/
theorem normDurfeeTriangleSeries_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X : PowerSeries R) * normDurfeeTriangleSeries R 1 = 1 + PowerSeries.X :=
  mul_normDurfee_of_coe (by simp) (phiPoly_one R)
    (by simp only [map_add, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X])

/-- Explicit rational generating function $F_2(q)$ (Section 4, line 703). -/
theorem normDurfeeTriangleSeries_two (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) : PowerSeries R) *
        normDurfeeTriangleSeries R 2 =
      1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 4 :=
  mul_normDurfee_of_coe
    (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring) (phiPoly_two R)
    (by simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X])

/-- Reduced explicit rational generating function $F_3(q)$ with the $(1 + q)$ factor cancelled
(Section 4, lines 704–705). -/
theorem normDurfeeTriangleSeries_three_reduced (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries R) *
        normDurfeeTriangleSeries R 3 =
      1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 -
        PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8 := by
  have h := mul_normDurfee_of_coe (k := 3) (R := R) (D := (1 + PowerSeries.X) *
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2)))
    (N := (1 + PowerSeries.X) * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
      2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 +
      PowerSeries.X ^ 8))
    (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring)
    (phiPoly_three R) (by simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]; ring)
  rw [mul_assoc] at h
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).mul_left_cancel h

/-- Explicit rational generating function $F_4(q)$ (Section 4, lines 706–708). -/
theorem normDurfeeTriangleSeries_four (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2) : PowerSeries R) *
        normDurfeeTriangleSeries R 4 =
      1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
        6 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 5 - 5 * PowerSeries.X ^ 7 -
        5 * PowerSeries.X ^ 8 - 5 * PowerSeries.X ^ 9 + PowerSeries.X ^ 11 +
        3 * PowerSeries.X ^ 12 + 2 * PowerSeries.X ^ 13 - PowerSeries.X ^ 16 :=
  mul_normDurfee_of_coe
    (by simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring)
    (phiPoly_four R) (by simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X])

end Papers.arxiv_2507_19047
