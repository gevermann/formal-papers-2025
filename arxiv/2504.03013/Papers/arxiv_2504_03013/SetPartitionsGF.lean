module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.SetPartitionsGFTheorem
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Distribution of $a(a+s)$ on Set Partitions

This module completes Section 4 (Part 1) of `main.tex`
(`arXiv:2504.03013`), publicly re-exporting `SetPartitionsGFDecomp` and `SetPartitionsGFTheorem`
and proving the $q$-derivative generating function identity `\eqref{totogf}`, the column
recurrence for the total-occurrence generating functions $P_k(x)$, and Corollary 4.2 for the
total number of occurrences of $a(a+s)$ across $k$-block set partitions of $[n]$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial PowerSeries

private theorem smul_X_eq_C_mul_X {R : Type*} [CommSemiring R] (c : R) :
    c • (PowerSeries.X : R⟦X⟧) = PowerSeries.C c * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_C_mul]

private theorem geomSeries_mul_one_sub {R : Type*} [CommRing R] (j : ℕ) :
    (1 - (j : R) • PowerSeries.X) * PowerSeries.mk (fun t ↦ (j : R) ^ t) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, smul_X_eq_C_mul_X, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_mk, pow_zero,
      PowerSeries.coeff_zero_one]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, smul_X_eq_C_mul_X, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ',
      sub_self, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]

private theorem inv_one_sub_eq_geomSeries {K : Type*} [Field K] (j : ℕ) :
    (1 - (j : K) • (PowerSeries.X : K⟦X⟧))⁻¹ = PowerSeries.mk (fun t ↦ (j : K) ^ t) := by
  have hc : PowerSeries.constantCoeff (1 - (j : K) • (PowerSeries.X : K⟦X⟧)) ≠ 0 := by
    simp [smul_X_eq_C_mul_X]
  calc
    (1 - (j : K) • (PowerSeries.X : K⟦X⟧))⁻¹
        = (1 - (j : K) • PowerSeries.X)⁻¹ * 1 := (mul_one _).symm
    _ = (1 - (j : K) • PowerSeries.X)⁻¹ *
          ((1 - (j : K) • PowerSeries.X) * PowerSeries.mk (fun t ↦ (j : K) ^ t)) := by
        rw [geomSeries_mul_one_sub]
    _ = ((1 - (j : K) • PowerSeries.X)⁻¹ * (1 - (j : K) • PowerSeries.X)) *
          PowerSeries.mk (fun t ↦ (j : K) ^ t) := by ring
    _ = PowerSeries.mk (fun t ↦ (j : K) ^ t) := by
        rw [PowerSeries.inv_mul_cancel _ hc, one_mul]

/-! ## Total occurrences and generating function $P_k(x)$ -/

/-- Total number of occurrences of $a(a+s)$ across all $k$-block set partitions of `Fin n`. -/
noncomputable def totalPartitionAscDiff (n k s : ℕ) : ℕ :=
  ∑ P ∈ Finset.univ.filter
    (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
    partitionAscDiffCount s P

theorem totalPartitionAscDiff_def (n k s : ℕ) :
    totalPartitionAscDiff n k s =
      ∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
        partitionAscDiffCount s P :=
  (rfl)

theorem totalPartitionAscDiff_eq_zero_of_le {n k s : ℕ} (hk : k ≤ s) :
    totalPartitionAscDiff n k s = 0 := by
  rw [totalPartitionAscDiff_def]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
  rw [partitionAscDiffCount_def]
  refine rgfAscDiffCount_eq_zero_of_numBlocks_le _ ?_
  rw [Finpartition.numBlocks_equivRestrictedGrowthSeq, hP]
  exact hk

/-- Ordinary generating function $P_k(x)$ for the total number of occurrences of $a(a+s)$ across
all $k$-block set partitions of $[n]$. -/
noncomputable def totalPartitionAscGenFun (R : Type*) [CommSemiring R] (k s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (totalPartitionAscDiff n k s : R)

theorem totalPartitionAscGenFun_def (R : Type*) [CommSemiring R] (k s : ℕ) :
    totalPartitionAscGenFun R k s = PowerSeries.mk fun n ↦ (totalPartitionAscDiff n k s : R) :=
  (rfl)

@[simp]
theorem coeff_totalPartitionAscGenFun (R : Type*) [CommSemiring R] (k s n : ℕ) :
    PowerSeries.coeff n (totalPartitionAscGenFun R k s) = (totalPartitionAscDiff n k s : R) := by
  rw [totalPartitionAscGenFun_def, PowerSeries.coeff_mk]

theorem totalPartitionAscGenFun_eq_zero_of_le (R : Type*) [CommSemiring R] {k s : ℕ} (hk : k ≤ s) :
    totalPartitionAscGenFun R k s = 0 := by
  ext n
  rw [coeff_totalPartitionAscGenFun, totalPartitionAscDiff_eq_zero_of_le hk, Nat.cast_zero,
    map_zero]

/-! ## Coefficient-wise $q$-evaluation and $q$-differentiation at $q = 1$ -/

private noncomputable def evalOne {R : Type*} [CommRing R] (f : (R[X])⟦X⟧) : R⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom 1) f

private noncomputable def evalDerivOne {R : Type*} [CommRing R] (f : (R[X])⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (Polynomial.derivative (PowerSeries.coeff n f)).eval 1

private theorem evalOne_X {R : Type*} [CommRing R] :
    evalOne (PowerSeries.X : (R[X])⟦X⟧) = PowerSeries.X := by
  simp [evalOne]

private theorem evalOne_mul {R : Type*} [CommRing R] (f g : (R[X])⟦X⟧) :
    evalOne (f * g) = evalOne f * evalOne g :=
  map_mul _ f g

private theorem evalOne_pow {R : Type*} [CommRing R] (f : (R[X])⟦X⟧) (m : ℕ) :
    evalOne (f ^ m) = evalOne f ^ m :=
  map_pow _ f m

private theorem evalOne_C_natCast_mul_X {R : Type*} [CommRing R] (j : ℕ) :
    evalOne (PowerSeries.C (j : R[X]) * PowerSeries.X) = (j : R) • PowerSeries.X := by
  rw [evalOne, map_mul, PowerSeries.map_C, PowerSeries.map_X, Polynomial.coe_evalRingHom,
    Polynomial.eval_natCast, smul_X_eq_C_mul_X]

private theorem evalDerivOne_C_natCast_mul_X {R : Type*} [CommRing R] (j : ℕ) :
    evalDerivOne (PowerSeries.C (j : R[X]) * PowerSeries.X) = 0 := by
  ext n
  cases n with
  | zero => simp [evalDerivOne]
  | succ m =>
    rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_zero,
      Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add]
    cases m with
    | zero => simp
    | succ r => simp [PowerSeries.coeff_X]

private theorem evalDerivOne_add {R : Type*} [CommRing R] (f g : (R[X])⟦X⟧) :
    evalDerivOne (f + g) = evalDerivOne f + evalDerivOne g := by
  ext n
  simp [evalDerivOne]

private theorem evalDerivOne_sub {R : Type*} [CommRing R] (f g : (R[X])⟦X⟧) :
    evalDerivOne (f - g) = evalDerivOne f - evalDerivOne g := by
  ext n
  simp [evalDerivOne]

private theorem evalDerivOne_one {R : Type*} [CommRing R] :
    evalDerivOne (1 : (R[X])⟦X⟧) = 0 := by
  ext n
  cases n <;> simp [evalDerivOne]

private theorem evalDerivOne_X {R : Type*} [CommRing R] :
    evalDerivOne (PowerSeries.X : (R[X])⟦X⟧) = 0 := by
  ext n
  cases n with
  | zero => simp [evalDerivOne]
  | succ m =>
    cases m with
    | zero => simp [evalDerivOne]
    | succ r => simp [evalDerivOne, PowerSeries.coeff_X]

private theorem evalDerivOne_C {R : Type*} [CommRing R] (p : R[X]) :
    evalDerivOne (PowerSeries.C p) = PowerSeries.C (p.derivative.eval 1) := by
  ext n
  cases n <;> simp [evalDerivOne]

private theorem evalDerivOne_mul {R : Type*} [CommRing R] (f g : (R[X])⟦X⟧) :
    evalDerivOne (f * g) = evalDerivOne f * evalOne g + evalOne f * evalDerivOne g := by
  ext n
  rw [evalDerivOne, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum,
    ← Polynomial.coe_evalRingHom, map_sum]
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [evalDerivOne, evalOne, Polynomial.derivative_mul]

private theorem evalDerivOne_pow {R : Type*} [CommRing R] (f : (R[X])⟦X⟧) (m : ℕ) :
    evalDerivOne (f ^ m) = (m : R) • (evalOne f ^ (m - 1) * evalDerivOne f) := by
  induction m with
  | zero =>
    rw [pow_zero, evalDerivOne_one, Nat.cast_zero, zero_smul]
  | succ m ih =>
    rw [pow_succ, evalDerivOne_mul, ih, evalOne_pow]
    cases m with
    | zero =>
      simp
    | succ r =>
      have hsr : r + 1 - 1 = r := Nat.add_sub_cancel r 1
      have hsr2 : r + 1 + 1 - 1 = r + 1 := Nat.add_sub_cancel (r + 1) 1
      rw [hsr, hsr2]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      have hmul : evalOne f ^ r * evalDerivOne f * evalOne f =
          evalOne f ^ (r + 1) * evalDerivOne f := by
        rw [pow_succ]; ring
      rw [add_mul, Algebra.smul_mul_assoc, hmul]

private theorem evalDerivOne_pow_eq_zero_of_evalOne_zero {R : Type*} [CommRing R]
    {f : (R[X])⟦X⟧} (hf : evalOne f = 0) {m : ℕ} (hm : 2 ≤ m) :
    evalDerivOne (f ^ m) = 0 := by
  rw [evalDerivOne_pow, hf, zero_pow (by omega), zero_mul, smul_zero]

private theorem evalDerivOne_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → (R[X])⟦X⟧) :
    evalDerivOne (∏ i ∈ S, f i) =
      ∑ i ∈ S, evalDerivOne (f i) * ∏ j ∈ S.erase i, evalOne (f j) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, evalDerivOne_one, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, evalDerivOne_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, evalOne, map_prod, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    dsimp only [evalOne]
    ring

private theorem evalDerivOne_prod_of_inv {R : Type*} [CommRing R] {ι : Type*}
    (S : Finset ι) (f : ι → (R[X])⟦X⟧) (g : ι → R⟦X⟧)
    (hg : ∀ i ∈ S, evalOne (f i) * g i = 1) :
    evalDerivOne (∏ i ∈ S, f i) =
      (∏ j ∈ S, evalOne (f j)) * ∑ i ∈ S, evalDerivOne (f i) * g i := by
  classical
  rw [evalDerivOne_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hprod : (∏ j ∈ S, evalOne (f j)) = evalOne (f i) * ∏ j ∈ S.erase i, evalOne (f j) :=
    (Finset.mul_prod_erase S (fun j ↦ evalOne (f j)) hi).symm
  rw [hprod]
  calc
    evalDerivOne (f i) * ∏ j ∈ S.erase i, evalOne (f j)
        = (evalOne (f i) * g i) * (evalDerivOne (f i) * ∏ j ∈ S.erase i, evalOne (f j)) := by
          rw [hg i hi, one_mul]
    _ = evalOne (f i) * (∏ j ∈ S.erase i, evalOne (f j)) * (evalDerivOne (f i) * g i) := by
          ring

private theorem evalOne_partitionAscGenFun {R : Type*} [CommRing R] (k s : ℕ) :
    evalOne (partitionAscGenFun (R[X]) k s Polynomial.X) =
      PowerSeries.stirlingSecondOrdSeries R k := by
  rw [← partitionAscGenFun_one R k s]
  ext n
  rw [evalOne, PowerSeries.coeff_map, coeff_partitionAscGenFun, coeff_partitionAscGenFun,
    partitionAscPoly_def, partitionAscPoly_def, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp

private theorem evalDerivOne_partitionAscGenFun {R : Type*} [CommRing R] (k s : ℕ) :
    evalDerivOne (partitionAscGenFun (R[X]) k s Polynomial.X) =
      totalPartitionAscGenFun R k s := by
  ext n
  rw [evalDerivOne, PowerSeries.coeff_mk, coeff_partitionAscGenFun, coeff_totalPartitionAscGenFun,
    partitionAscPoly_def, totalPartitionAscDiff_def, map_sum, ← Polynomial.coe_evalRingHom,
    map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp [Polynomial.derivative_X_pow]

private theorem evalOne_partDenomD {R : Type*} [CommRing R] {j s : ℕ}
    (hs : 1 ≤ s) (hj : s + 1 ≤ j) :
    evalOne (partDenomD (R[X]) j s Polynomial.X) = 1 - (j : R) • PowerSeries.X := by
  let j' := (j - 1) % s + 1
  let j'' := (j - 1) / s
  have hj'1 : 1 ≤ j' := Nat.succ_le_succ (Nat.zero_le _)
  have hj's : j' ≤ s := Nat.succ_le_of_lt (Nat.mod_lt _ hs)
  have hj'' : 1 ≤ j'' := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hdecomp : j = j' + s * j'' := by
    have hdm : s * j'' + (j - 1) % s = j - 1 := Nat.div_add_mod (j - 1) s
    dsimp only [j', j''] at *
    omega
  rw [partDenomD_eq_of_decomp hs hj'1 hj's hdecomp Polynomial.X]
  simp only [evalOne, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_C,
    PowerSeries.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_natCast, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  rw [smul_X_eq_C_mul_X, sub_self, zero_mul, zero_pow (by omega)]
  ring

private theorem evalDerivOne_partDenomD {R : Type*} [CommRing R] {j s : ℕ}
    (hs : 1 ≤ s) (hj : s + 1 ≤ j) :
    evalDerivOne (partDenomD (R[X]) j s Polynomial.X) =
      -(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2 := by
  let j' := (j - 1) % s + 1
  let j'' := (j - 1) / s
  have hj'1 : 1 ≤ j' := Nat.succ_le_succ (Nat.zero_le _)
  have hj's : j' ≤ s := Nat.succ_le_of_lt (Nat.mod_lt _ hs)
  have hj'' : 1 ≤ j'' := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hdecomp : j = j' + s * j'' := by
    have hdm : s * j'' + (j - 1) % s = j - 1 := Nat.div_add_mod (j - 1) s
    dsimp only [j', j''] at *
    omega
  rw [partDenomD_eq_of_decomp hs hj'1 hj's hdecomp Polynomial.X]
  have htail0 : evalOne (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) = 0 := by
    rw [evalOne, map_mul, PowerSeries.map_C, Polynomial.coe_evalRingHom]
    simp
  have htail_pow0 :
      evalOne ((PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (j'' + 1)) = 0 := by
    rw [evalOne_pow, htail0, zero_pow (by omega)]
  have htail_deriv0 :
      evalDerivOne ((PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (j'' + 1)) = 0 :=
    evalDerivOne_pow_eq_zero_of_evalOne_zero htail0 (by omega)
  have hd_X2 : evalDerivOne ((PowerSeries.X : (R[X])⟦X⟧) ^ 2) = 0 := by
    rw [evalDerivOne_pow, evalDerivOne_X, mul_zero, smul_zero]
  rw [evalDerivOne_add, evalDerivOne_sub, evalDerivOne_sub, evalDerivOne_one,
    evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_X, hd_X2,
    htail_pow0, htail_deriv0, evalDerivOne_C, evalDerivOne_C, evalOne_X, evalOne_pow, evalOne_X]
  have hp1 : (((j : R[X]) - 2 + 2 * Polynomial.X).derivative.eval 1 : R) = 2 := by
    simp [Polynomial.derivative_mul]
  have hp2 : ((((j : R[X]) + (s : R[X]) - 1 + Polynomial.X) *
      (1 - Polynomial.X)).derivative.eval 1 : R) = -((j : R) + (s : R)) := by
    rw [Polynomial.derivative_mul]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_natCast,
      Polynomial.derivative_one, Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_zero]
    ring
  rw [hp1, hp2, map_neg, map_ofNat]
  ring

/-! ## The $q$-derivative generating function and column recurrence -/

private theorem prod_formula_C_form (S : Type*) [CommRing S] {k s k' k'' : ℕ}
    (hs : 2 ≤ s) (hk'1 : 1 ≤ k') (hk's : k' ≤ s) (hk'' : 1 ≤ k'') (hk : k = k' + s * k'')
    (q : S) :
    (∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.C (j : S) * PowerSeries.X)) *
      (∏ j ∈ Finset.Icc (s + 1) k, partDenomD S j s q) * partitionAscGenFun S k s q =
      PowerSeries.X ^ k * (1 + PowerSeries.C (q - 1) * PowerSeries.X) *
        (1 + PowerSeries.C (1 - q) * PowerSeries.X) ^ (k - s + 1) *
        (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1) *
        ∏ l ∈ Finset.Icc 1 (k'' - 1),
          ((1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (q - 1) * PowerSeries.X) ^ (l + 2))) := by
  have h := partitionAscGenFun_prod_formula S hs hk'1 hk's hk'' hk q
  have hprod :
      (∏ j ∈ Finset.Icc 1 s, (1 - (j : S) • (PowerSeries.X : S⟦X⟧))) =
      ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.C (j : S) * PowerSeries.X) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [smul_X_eq_C_mul_X]
  rwa [hprod] at h

/-- The $q$-derivative generating function identity in denominator-free form over any commutative
ring $R$, valid for all $s \ge 2$ and $k \ge s$. -/
theorem prod_one_sub_mul_totalPartitionAscGenFun (R : Type*) [CommRing R] {k s : ℕ}
    (hs : 2 ≤ s) (hk : s ≤ k) :
    (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) * totalPartitionAscGenFun R k s =
      PowerSeries.X ^ k *
        (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
          ∑ j ∈ Finset.Icc (s + 1) k,
            (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by
  by_cases hkeq : k = s
  · subst hkeq
    rw [totalPartitionAscGenFun_eq_zero_of_le R le_rfl, mul_zero, Nat.sub_self, Nat.cast_zero,
      map_zero, neg_zero, zero_mul, zero_add]
    have hempty : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, mul_zero]
  · have hsk : s + 1 ≤ k := by omega
    let k' := (k - 1) % s + 1
    let k'' := (k - 1) / s
    have hk'1 : 1 ≤ k' := Nat.succ_le_succ (Nat.zero_le _)
    have hk's : k' ≤ s := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega : 0 < s))
    have hk'' : 1 ≤ k'' := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by omega)
    have hdecomp : k = k' + s * k'' := by
      have hdm : s * k'' + (k - 1) % s = k - 1 := Nat.div_add_mod (k - 1) s
      dsimp only [k', k''] at *
      omega
    have h41 := prod_formula_C_form (R[X]) hs hk'1 hk's hk'' hdecomp Polynomial.X
    have hd := congrArg evalDerivOne h41
    let A : (R[X])⟦X⟧ := ∏ j ∈ Finset.Icc 1 s, (1 - PowerSeries.C (j : R[X]) * PowerSeries.X)
    let B : (R[X])⟦X⟧ := ∏ j ∈ Finset.Icc (s + 1) k, partDenomD (R[X]) j s Polynomial.X
    let P : (R[X])⟦X⟧ := partitionAscGenFun (R[X]) k s Polynomial.X
    let F0 : (R[X])⟦X⟧ := PowerSeries.X ^ k
    let F1 : (R[X])⟦X⟧ := 1 + PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X
    let F2 : (R[X])⟦X⟧ :=
      (1 + PowerSeries.C (1 - Polynomial.X : R[X]) * PowerSeries.X) ^ (k - s + 1)
    let F3 : (R[X])⟦X⟧ :=
      (1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (k'' + 1)) ^ (k' - 1)
    let F4 : (R[X])⟦X⟧ :=
      ∏ l ∈ Finset.Icc 1 (k'' - 1),
        ((1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
          (1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (l + 2)))
    have hA_one : evalOne A = ∏ j ∈ Finset.Icc 1 s, (1 - (j : R) • PowerSeries.X) := by
      dsimp only [A]
      rw [evalOne, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_sub, map_one]
      exact congrArg (1 - ·) (evalOne_C_natCast_mul_X j)
    have hA_deriv : evalDerivOne A = 0 := by
      dsimp only [A]
      rw [evalDerivOne_prod]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : evalDerivOne (1 - PowerSeries.C (j : R[X]) * PowerSeries.X) = 0 := by
        rw [evalDerivOne_sub, evalDerivOne_one, evalDerivOne_C_natCast_mul_X, sub_self]
      rw [hj, zero_mul]
    have hB_one : evalOne B = ∏ j ∈ Finset.Icc (s + 1) k, (1 - (j : R) • PowerSeries.X) := by
      dsimp only [B]
      rw [evalOne, map_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      exact evalOne_partDenomD (by omega) hj.1
    have hAB_one : evalOne A * evalOne B =
        ∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X) := by
      rw [hA_one, hB_one, ← Finset.prod_union]
      · congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2
        omega
    have hB_deriv : evalDerivOne B = evalOne B *
        ∑ j ∈ Finset.Icc (s + 1) k,
          (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
            PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
      dsimp only [B]
      rw [evalDerivOne_prod_of_inv (Finset.Icc (s + 1) k)
        (fun j ↦ partDenomD (R[X]) j s Polynomial.X)
        (fun j ↦ PowerSeries.mk fun t ↦ (j : R) ^ t)
        (fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj
          rw [evalOne_partDenomD (by omega) hj.1, geomSeries_mul_one_sub])]
      rw [evalOne, map_prod]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [evalDerivOne_partDenomD (by omega) hj.1]
    have hLHS : evalDerivOne (A * B * P) =
        PowerSeries.X ^ k *
          (∑ j ∈ Finset.Icc (s + 1) k,
            (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (j : R) ^ t)) +
        (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) *
          totalPartitionAscGenFun R k s := by
      rw [evalDerivOne_mul, evalDerivOne_mul, hA_deriv, zero_mul, zero_add,
        evalOne_mul, hAB_one, evalOne_partitionAscGenFun, evalDerivOne_partitionAscGenFun,
        hB_deriv]
      have hstirl := PowerSeries.prod_one_sub_mul_stirlingSecondOrdSeries R k
      calc
        evalOne A * (evalOne B *
            ∑ j ∈ Finset.Icc (s + 1) k,
              (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                PowerSeries.mk (fun t ↦ (j : R) ^ t)) *
            PowerSeries.stirlingSecondOrdSeries R k +
            (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) *
              totalPartitionAscGenFun R k s
            = ((evalOne A * evalOne B) * PowerSeries.stirlingSecondOrdSeries R k) *
                (∑ j ∈ Finset.Icc (s + 1) k,
                  (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                    PowerSeries.mk (fun t ↦ (j : R) ^ t)) +
                (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) *
                  totalPartitionAscGenFun R k s := by ring
        _ = _ := by rw [hAB_one, hstirl]
    have hq_sub1_one : evalOne (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) = 0 := by
      rw [evalOne, map_mul, PowerSeries.map_C, Polynomial.coe_evalRingHom]
      simp
    have h1_sub_q_one : evalOne (PowerSeries.C (1 - Polynomial.X : R[X]) * PowerSeries.X) = 0 := by
      rw [evalOne, map_mul, PowerSeries.map_C, Polynomial.coe_evalRingHom]
      simp
    have hF0_one : evalOne F0 = PowerSeries.X ^ k := by
      dsimp only [F0]; rw [evalOne_pow, evalOne_X]
    have hF0_deriv : evalDerivOne F0 = 0 := by
      dsimp only [F0]; rw [evalDerivOne_pow, evalDerivOne_X, mul_zero, smul_zero]
    have hF1_one : evalOne F1 = 1 := by
      dsimp only [F1]
      rw [evalOne, map_add, map_one]
      change 1 + evalOne (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) = 1
      rw [hq_sub1_one, add_zero]
    have hF1_deriv : evalDerivOne F1 = PowerSeries.X := by
      dsimp only [F1]
      rw [evalDerivOne_add, evalDerivOne_one, zero_add, evalDerivOne_mul, evalDerivOne_C,
        evalDerivOne_X, evalOne_X]
      simp
    have hf2_base_one :
        evalOne (1 + PowerSeries.C (1 - Polynomial.X : R[X]) * PowerSeries.X) = 1 := by
      rw [evalOne, map_add, map_one]
      change 1 + evalOne (PowerSeries.C (1 - Polynomial.X : R[X]) * PowerSeries.X) = 1
      rw [h1_sub_q_one, add_zero]
    have hf2_base_deriv :
        evalDerivOne (1 + PowerSeries.C (1 - Polynomial.X : R[X]) * PowerSeries.X) =
          -PowerSeries.X := by
      rw [evalDerivOne_add, evalDerivOne_one, zero_add, evalDerivOne_mul, evalDerivOne_C,
        evalDerivOne_X, evalOne_X]
      simp
    have hF2_one : evalOne F2 = 1 := by
      dsimp only [F2]; rw [evalOne_pow, hf2_base_one, one_pow]
    have hF2_deriv : evalDerivOne F2 = -PowerSeries.C (((k - s + 1 : ℕ) : R)) * PowerSeries.X := by
      dsimp only [F2]
      rw [evalDerivOne_pow, hf2_base_one, one_pow, one_mul, hf2_base_deriv, smul_neg,
        smul_X_eq_C_mul_X]
      ring
    have hpow_one_and_deriv : ∀ {m : ℕ} (_ : 2 ≤ m),
        evalOne (1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ m) = 1 ∧
        evalDerivOne (1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ m) = 0 := by
      intro m hm
      constructor
      · rw [evalOne, map_sub, map_one]
        change 1 - evalOne ((PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ m) = 1
        rw [evalOne_pow, hq_sub1_one, zero_pow (by omega), sub_zero]
      · rw [evalDerivOne_sub, evalDerivOne_one,
          evalDerivOne_pow_eq_zero_of_evalOne_zero hq_sub1_one hm, sub_self]
    have hF3_one : evalOne F3 = 1 := by
      dsimp only [F3]
      rw [evalOne_pow, (hpow_one_and_deriv (by omega)).1, one_pow]
    have hF3_deriv : evalDerivOne F3 = 0 := by
      dsimp only [F3]
      rw [evalDerivOne_pow, (hpow_one_and_deriv (by omega)).2, mul_zero, smul_zero]
    have hF4_one : evalOne F4 = 1 := by
      dsimp only [F4]
      rw [evalOne, map_prod]
      refine Finset.prod_eq_one fun l hl ↦ ?_
      simp only [Finset.mem_Icc] at hl
      change evalOne _ = 1
      rw [evalOne_mul, evalOne_pow, (hpow_one_and_deriv (by omega)).1,
        (hpow_one_and_deriv (by omega)).1, one_pow, mul_one]
    have hF4_deriv : evalDerivOne F4 = 0 := by
      dsimp only [F4]
      rw [evalDerivOne_prod]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      simp only [Finset.mem_Icc] at hl
      have hterm : evalDerivOne
          ((1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (l + 1)) ^ (s - 1) *
            (1 - (PowerSeries.C (Polynomial.X - 1 : R[X]) * PowerSeries.X) ^ (l + 2))) = 0 := by
        rw [evalDerivOne_mul, evalDerivOne_pow, (hpow_one_and_deriv (by omega)).2,
          (hpow_one_and_deriv (by omega)).2, mul_zero, smul_zero, zero_mul, mul_zero, add_zero]
      rw [hterm, zero_mul]
    have hRHS : evalDerivOne (F0 * F1 * F2 * F3 * F4) =
        PowerSeries.X ^ k * (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X) := by
      rw [evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_mul, evalDerivOne_mul,
        evalOne_mul, evalOne_mul, evalOne_mul, hF0_one, hF0_deriv, hF1_one, hF1_deriv,
        hF2_one, hF2_deriv, hF3_one, hF3_deriv, hF4_one, hF4_deriv,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    dsimp only [A, B, P] at hLHS
    dsimp only [F0, F1, F2, F3, F4] at hRHS
    rw [hLHS, hRHS] at hd
    have hsum_neg :
        -(∑ j ∈ Finset.Icc (s + 1) k,
            (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (j : R) ^ t)) =
        ∑ j ∈ Finset.Icc (s + 1) k,
          (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
            PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc
      (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) * totalPartitionAscGenFun R k s
          = (PowerSeries.X ^ k *
              (∑ j ∈ Finset.Icc (s + 1) k,
                (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (j : R) ^ t)) +
              (∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)) *
                totalPartitionAscGenFun R k s) -
            PowerSeries.X ^ k *
              (∑ j ∈ Finset.Icc (s + 1) k,
                (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by ring
      _ = PowerSeries.X ^ k * (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X) +
            PowerSeries.X ^ k * (-(∑ j ∈ Finset.Icc (s + 1) k,
              (-(2 * PowerSeries.X) + PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                PowerSeries.mk (fun t ↦ (j : R) ^ t))) := by rw [hd]; ring
      _ = PowerSeries.X ^ k *
            (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
              ∑ j ∈ Finset.Icc (s + 1) k,
                (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by rw [hsum_neg]; ring

/-- The $q$-derivative generating function identity in inverse form over a field $K$, valid for
all $s \ge 2$ and $k \ge s$. -/
theorem totalPartitionAscGenFun_eq_field (K : Type*) [Field K] {k s : ℕ}
    (hs : 2 ≤ s) (hk : s ≤ k) :
    totalPartitionAscGenFun K k s =
      PowerSeries.X ^ k * (∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • PowerSeries.X))⁻¹ *
        (-PowerSeries.C ((k - s : ℕ) : K) * PowerSeries.X +
          ∑ j ∈ Finset.Icc (s + 1) k,
            (2 * PowerSeries.X - PowerSeries.C ((j : K) + (s : K)) * PowerSeries.X ^ 2) *
              (1 - (j : K) • PowerSeries.X)⁻¹) := by
  have hc : PowerSeries.constantCoeff
      (∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • (PowerSeries.X : K⟦X⟧))) ≠ 0 := by
    rw [map_prod]
    have : (∏ i ∈ Finset.Icc 1 k,
        PowerSeries.constantCoeff (1 - (i : K) • (PowerSeries.X : K⟦X⟧))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [smul_X_eq_C_mul_X]
    rw [this]
    exact one_ne_zero
  have hprod := prod_one_sub_mul_totalPartitionAscGenFun K hs hk
  have hsum :
      (∑ j ∈ Finset.Icc (s + 1) k,
        (2 * PowerSeries.X - PowerSeries.C ((j : K) + (s : K)) * PowerSeries.X ^ 2) *
          (1 - (j : K) • PowerSeries.X)⁻¹) =
      ∑ j ∈ Finset.Icc (s + 1) k,
        (2 * PowerSeries.X - PowerSeries.C ((j : K) + (s : K)) * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun t ↦ (j : K) ^ t) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [inv_one_sub_eq_geomSeries]
  rw [hsum]
  calc
    totalPartitionAscGenFun K k s
        = ((∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • PowerSeries.X))⁻¹ *
            (∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • PowerSeries.X))) *
            totalPartitionAscGenFun K k s := by
          rw [PowerSeries.inv_mul_cancel _ hc, one_mul]
    _ = (∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • PowerSeries.X))⁻¹ *
          ((∏ i ∈ Finset.Icc 1 k, (1 - (i : K) • PowerSeries.X)) *
            totalPartitionAscGenFun K k s) := by ring
    _ = _ := by rw [hprod]; ring

/-- Column recurrence for the total-occurrence generating functions $P_k(x)$ over any commutative
ring $R$: $(1 - k x) P_k(x) - x P_{k-1}(x) = (1 - s x) x \sum_{n \ge 0} S(n, k) x^n$ for
$s \ge 2$ and $k \ge s + 1$. -/
theorem one_sub_mul_totalPartitionAscGenFun_sub (R : Type*) [CommRing R] {k s : ℕ}
    (hs : 2 ≤ s) (hk : s + 1 ≤ k) :
    (1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
        PowerSeries.X * totalPartitionAscGenFun R (k - 1) s =
      (1 - (s : R) • PowerSeries.X) * PowerSeries.X *
        PowerSeries.stirlingSecondOrdSeries R k := by
  let Pprod : ℕ → R⟦X⟧ := fun m ↦ ∏ i ∈ Finset.Icc 1 m, (1 - (i : R) • PowerSeries.X)
  let Pinv : ℕ → R⟦X⟧ := fun m ↦ ∏ i ∈ Finset.Icc 1 m, PowerSeries.mk (fun t ↦ (i : R) ^ t)
  have hP_inv : Pinv k * Pprod k = 1 := by
    dsimp only [Pprod, Pinv]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [mul_comm, geomSeries_mul_one_sub]
  have hP_step : Pprod k = (1 - (k : R) • PowerSeries.X) * Pprod (k - 1) := by
    dsimp only [Pprod]
    have hI : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  have hk_eq := prod_one_sub_mul_totalPartitionAscGenFun R hs (by omega : s ≤ k)
  have hkm1_eq := prod_one_sub_mul_totalPartitionAscGenFun R hs (by omega : s ≤ k - 1)
  have hsum_split :
      (∑ j ∈ Finset.Icc (s + 1) k,
        (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun t ↦ (j : R) ^ t)) =
      (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
          PowerSeries.mk (fun t ↦ (k : R) ^ t) +
        ∑ j ∈ Finset.Icc (s + 1) (k - 1),
          (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
            PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
    have hI : Finset.Icc (s + 1) k = insert k (Finset.Icc (s + 1) (k - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hks_cast : ((k - s : ℕ) : R) = ((k - 1 - s : ℕ) : R) + 1 := by
    have : k - s = (k - 1 - s) + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one]
  have hpow_k : PowerSeries.X * (PowerSeries.X : R⟦X⟧) ^ (k - 1) = PowerSeries.X ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hdiff :
      Pprod (k - 1) * ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
          PowerSeries.X * totalPartitionAscGenFun R (k - 1) s) =
        PowerSeries.X ^ k *
          (-PowerSeries.X +
            (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (k : R) ^ t)) := by
    calc
      Pprod (k - 1) * ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
          PowerSeries.X * totalPartitionAscGenFun R (k - 1) s)
          = ((1 - (k : R) • PowerSeries.X) * Pprod (k - 1)) * totalPartitionAscGenFun R k s -
              PowerSeries.X * (Pprod (k - 1) * totalPartitionAscGenFun R (k - 1) s) := by ring
      _ = Pprod k * totalPartitionAscGenFun R k s -
            PowerSeries.X * (Pprod (k - 1) * totalPartitionAscGenFun R (k - 1) s) := by
          rw [← hP_step]
      _ = PowerSeries.X ^ k *
            (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
              ((2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
                PowerSeries.mk (fun t ↦ (k : R) ^ t) +
              ∑ j ∈ Finset.Icc (s + 1) (k - 1),
                (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (j : R) ^ t))) -
          (PowerSeries.X * PowerSeries.X ^ (k - 1)) *
            (-PowerSeries.C ((k - 1 - s : ℕ) : R) * PowerSeries.X +
              ∑ j ∈ Finset.Icc (s + 1) (k - 1),
                (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by
          dsimp only [Pprod]; rw [hk_eq, hkm1_eq, hsum_split]; ring
      _ = PowerSeries.X ^ k *
            (-PowerSeries.X +
              (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
                PowerSeries.mk (fun t ↦ (k : R) ^ t)) := by
          rw [hpow_k, hks_cast, map_add, map_one]; ring
  have hmul_k :
      Pprod k * ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
          PowerSeries.X * totalPartitionAscGenFun R (k - 1) s) =
        Pprod k * ((1 - (s : R) • PowerSeries.X) * PowerSeries.X *
          PowerSeries.stirlingSecondOrdSeries R k) := by
    have hsimp :
        (1 - (k : R) • PowerSeries.X) *
          (-PowerSeries.X +
            (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (k : R) ^ t)) =
        (1 - (s : R) • PowerSeries.X) * PowerSeries.X := by
      calc
        (1 - (k : R) • PowerSeries.X) *
            (-PowerSeries.X +
              (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
                PowerSeries.mk (fun t ↦ (k : R) ^ t))
            = (1 - (k : R) • PowerSeries.X) * (-PowerSeries.X) +
                (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
                  ((1 - (k : R) • PowerSeries.X) * PowerSeries.mk (fun t ↦ (k : R) ^ t)) := by
              ring
        _ = (1 - (k : R) • PowerSeries.X) * (-PowerSeries.X) +
              (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) * 1 := by
              rw [geomSeries_mul_one_sub]
        _ = (1 - (s : R) • PowerSeries.X) * PowerSeries.X := by
              rw [smul_X_eq_C_mul_X, smul_X_eq_C_mul_X, map_add]; ring
    have hstirl : Pprod k * PowerSeries.stirlingSecondOrdSeries R k = PowerSeries.X ^ k :=
      PowerSeries.prod_one_sub_mul_stirlingSecondOrdSeries R k
    calc
      Pprod k * ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
            PowerSeries.X * totalPartitionAscGenFun R (k - 1) s)
          = (1 - (k : R) • PowerSeries.X) *
              (Pprod (k - 1) * ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
                PowerSeries.X * totalPartitionAscGenFun R (k - 1) s)) := by
            rw [hP_step]; ring
      _ = PowerSeries.X ^ k *
            ((1 - (k : R) • PowerSeries.X) *
              (-PowerSeries.X +
                (2 * PowerSeries.X - PowerSeries.C ((k : R) + (s : R)) * PowerSeries.X ^ 2) *
                  PowerSeries.mk (fun t ↦ (k : R) ^ t))) := by
            rw [hdiff]; ring
      _ = PowerSeries.X ^ k * ((1 - (s : R) • PowerSeries.X) * PowerSeries.X) := by rw [hsimp]
      _ = Pprod k * ((1 - (s : R) • PowerSeries.X) * PowerSeries.X *
            PowerSeries.stirlingSecondOrdSeries R k) := by rw [← hstirl]; ring
  calc
    (1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
        PowerSeries.X * totalPartitionAscGenFun R (k - 1) s
        = (Pinv k * Pprod k) *
            ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
              PowerSeries.X * totalPartitionAscGenFun R (k - 1) s) := by
          rw [hP_inv, one_mul]
    _ = Pinv k * (Pprod k *
          ((1 - (k : R) • PowerSeries.X) * totalPartitionAscGenFun R k s -
            PowerSeries.X * totalPartitionAscGenFun R (k - 1) s)) := by ring
    _ = Pinv k * (Pprod k * ((1 - (s : R) • PowerSeries.X) * PowerSeries.X *
          PowerSeries.stirlingSecondOrdSeries R k)) := by rw [hmul_k]
    _ = (Pinv k * Pprod k) * ((1 - (s : R) • PowerSeries.X) * PowerSeries.X *
          PowerSeries.stirlingSecondOrdSeries R k) := by ring
    _ = (1 - (s : R) • PowerSeries.X) * PowerSeries.X *
          PowerSeries.stirlingSecondOrdSeries R k := by rw [hP_inv, one_mul]

/-! ## Explicit formula for total occurrences -/

/-- Simplified Stirling-factorized form of the total-occurrence generating function $P_k(x)$ over
any commutative ring $R$. -/
theorem totalPartitionAscGenFun_eq_stirling_mul (R : Type*) [CommRing R] {k s : ℕ}
    (hs : 2 ≤ s) (hk : s ≤ k) :
    totalPartitionAscGenFun R k s =
      PowerSeries.stirlingSecondOrdSeries R k *
        (PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
          ∑ j ∈ Finset.Icc (s + 1) k,
            PowerSeries.C ((j - s : ℕ) : R) * PowerSeries.X ^ 2 *
              PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by
  let Pprod : R⟦X⟧ := ∏ i ∈ Finset.Icc 1 k, (1 - (i : R) • PowerSeries.X)
  let Pinv : R⟦X⟧ := ∏ i ∈ Finset.Icc 1 k, PowerSeries.mk (fun t ↦ (i : R) ^ t)
  have hP_inv : Pinv * Pprod = 1 := by
    dsimp only [Pprod, Pinv]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [mul_comm, geomSeries_mul_one_sub]
  have hterm : ∀ j ∈ Finset.Icc (s + 1) k,
      (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun t ↦ (j : R) ^ t) =
      2 * PowerSeries.X +
        PowerSeries.C ((j - s : ℕ) : R) * PowerSeries.X ^ 2 *
          PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hsub : ((j - s : ℕ) : R) = (j : R) - (s : R) := Nat.cast_sub (by omega)
    have h2 : 2 * PowerSeries.X =
        (2 * PowerSeries.X * (1 - (j : R) • PowerSeries.X)) *
          PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
      calc
        2 * PowerSeries.X = 2 * PowerSeries.X * 1 := (mul_one _).symm
        _ = 2 * PowerSeries.X *
              ((1 - (j : R) • PowerSeries.X) * PowerSeries.mk (fun t ↦ (j : R) ^ t)) := by
            rw [geomSeries_mul_one_sub]
        _ = _ := by ring
    conv_rhs => rw [h2]
    rw [hsub, smul_X_eq_C_mul_X, map_add, map_sub]
    ring
  have hsum :
      -PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
          ∑ j ∈ Finset.Icc (s + 1) k,
            (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (j : R) ^ t) =
      PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
        ∑ j ∈ Finset.Icc (s + 1) k,
          PowerSeries.C ((j - s : ℕ) : R) * PowerSeries.X ^ 2 *
            PowerSeries.mk (fun t ↦ (j : R) ^ t) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : k + 1 - (s + 1) = k - s := by omega
    rw [hcard, nsmul_eq_mul, ← map_natCast PowerSeries.C]
    ring
  have hprod : Pprod * totalPartitionAscGenFun R k s =
      PowerSeries.X ^ k *
        (-PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
          ∑ j ∈ Finset.Icc (s + 1) k,
            (2 * PowerSeries.X - PowerSeries.C ((j : R) + (s : R)) * PowerSeries.X ^ 2) *
              PowerSeries.mk (fun t ↦ (j : R) ^ t)) :=
    prod_one_sub_mul_totalPartitionAscGenFun R hs hk
  rw [hsum] at hprod
  have hstirl : Pprod * PowerSeries.stirlingSecondOrdSeries R k = PowerSeries.X ^ k :=
    PowerSeries.prod_one_sub_mul_stirlingSecondOrdSeries R k
  calc
    totalPartitionAscGenFun R k s
        = (Pinv * Pprod) * totalPartitionAscGenFun R k s := by rw [hP_inv, one_mul]
    _ = Pinv * (Pprod * totalPartitionAscGenFun R k s) := by ring
    _ = Pinv * ((Pprod * PowerSeries.stirlingSecondOrdSeries R k) *
          (PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
            ∑ j ∈ Finset.Icc (s + 1) k,
              PowerSeries.C ((j - s : ℕ) : R) * PowerSeries.X ^ 2 *
                PowerSeries.mk (fun t ↦ (j : R) ^ t))) := by rw [hprod, ← hstirl]
    _ = (Pinv * Pprod) * (PowerSeries.stirlingSecondOrdSeries R k *
          (PowerSeries.C ((k - s : ℕ) : R) * PowerSeries.X +
            ∑ j ∈ Finset.Icc (s + 1) k,
              PowerSeries.C ((j - s : ℕ) : R) * PowerSeries.X ^ 2 *
                PowerSeries.mk (fun t ↦ (j : R) ^ t))) := by ring
    _ = _ := by rw [hP_inv, one_mul]

/-- Explicit formula for the total number of occurrences of $a(a+s)$ across all $k$-block set
partitions of $[n]$ for $s \ge 2$, $k \ge s + 1$, and $n \ge k + 1$. -/
theorem totalPartitionAscDiff_eq {n k s : ℕ} (hs : 2 ≤ s) (hk : s + 1 ≤ k) (hn : k + 1 ≤ n) :
    totalPartitionAscDiff n k s =
      (k - s) * (n - 1).stirlingSecond k +
        ∑ j ∈ Finset.Icc (s + 1) k,
          ∑ t ∈ Finset.range (n - k - 1), (n - t - 2).stirlingSecond k * j ^ t * (j - s) := by
  have hgf := totalPartitionAscGenFun_eq_stirling_mul ℤ hs (by omega : s ≤ k)
  have hcoeff := congrArg (PowerSeries.coeff n) hgf
  rw [coeff_totalPartitionAscGenFun, mul_add, map_add, Finset.mul_sum, map_sum] at hcoeff
  have hterm1 :
      PowerSeries.coeff n (PowerSeries.stirlingSecondOrdSeries ℤ k *
        (PowerSeries.C ((k - s : ℕ) : ℤ) * PowerSeries.X)) =
      (((k - s) * (n - 1).stirlingSecond k : ℕ) : ℤ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    have hre : PowerSeries.stirlingSecondOrdSeries ℤ k *
          (PowerSeries.C ((k - s : ℕ) : ℤ) * PowerSeries.X) =
        PowerSeries.C ((k - s : ℕ) : ℤ) *
          (PowerSeries.X * PowerSeries.stirlingSecondOrdSeries ℤ k) := by ring
    rw [hre, PowerSeries.coeff_C_mul, hn1, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_stirlingSecondOrdSeries]
    push_cast
    rfl
  have hterm2 : ∀ j ∈ Finset.Icc (s + 1) k,
      PowerSeries.coeff n (PowerSeries.stirlingSecondOrdSeries ℤ k *
        (PowerSeries.C ((j - s : ℕ) : ℤ) * PowerSeries.X ^ 2 *
          PowerSeries.mk (fun t ↦ (j : ℤ) ^ t))) =
      ((∑ t ∈ Finset.range (n - k - 1),
        (n - t - 2).stirlingSecond k * j ^ t * (j - s) : ℕ) : ℤ) := by
    intro j _
    have hre : PowerSeries.stirlingSecondOrdSeries ℤ k *
          (PowerSeries.C ((j - s : ℕ) : ℤ) * PowerSeries.X ^ 2 *
            PowerSeries.mk (fun t ↦ (j : ℤ) ^ t)) =
        PowerSeries.C ((j - s : ℕ) : ℤ) *
          (PowerSeries.X * (PowerSeries.X *
            (PowerSeries.mk (fun t ↦ (j : ℤ) ^ t) *
              PowerSeries.stirlingSecondOrdSeries ℤ k))) := by
      ring
    rw [hre, PowerSeries.coeff_C_mul]
    have hstep : PowerSeries.coeff n (PowerSeries.X * (PowerSeries.X *
          (PowerSeries.mk (fun t ↦ (j : ℤ) ^ t) * PowerSeries.stirlingSecondOrdSeries ℤ k))) =
        PowerSeries.coeff (n - 2)
          (PowerSeries.mk (fun t ↦ (j : ℤ) ^ t) * PowerSeries.stirlingSecondOrdSeries ℤ k) := by
      have h1 : n = (n - 2 + 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    rw [hstep, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum_range :
        (∑ t ∈ Finset.range (n - 2).succ,
          PowerSeries.coeff (t, n - 2 - t).1 (PowerSeries.mk fun m ↦ (j : ℤ) ^ m) *
            PowerSeries.coeff (t, n - 2 - t).2 (PowerSeries.stirlingSecondOrdSeries ℤ k)) =
        ∑ t ∈ Finset.range (n - k - 1),
          (j : ℤ) ^ t * ((n - t - 2).stirlingSecond k : ℤ) := by
      have hsub : Finset.range (n - k - 1) ⊆ Finset.range (n - 2).succ :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_stirlingSecondOrdSeries, Nat.sub_right_comm]
      · intro t ht hnot
        simp only [Finset.mem_range] at ht hnot
        rw [PowerSeries.coeff_stirlingSecondOrdSeries,
          Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    rw [hsum_range, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    ring
  rw [hterm1, Finset.sum_congr rfl hterm2, ← Nat.cast_sum, ← Nat.cast_add] at hcoeff
  exact Int.ofNat.inj hcoeff

end Papers.arxiv_2504_03013
