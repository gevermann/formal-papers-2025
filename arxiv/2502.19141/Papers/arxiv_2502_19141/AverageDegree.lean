module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.MainTheoremCore

import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2502_19141.RemarkLinearLower

/-!
# Average Degree of Irreducible Factors of Iterated Affine Polynomials

This module formalizes Definition 1.5 and Theorem 1.6 (`\label{thm:main2}`) of Reis
(arXiv:2502.19141) under standard Lean axioms:

* `distinctIrredFactors`, `numDistinctIrredFactors`, `avgIrredFactorDeg`: the finset of normalized
  irreducible factors of a polynomial, the count $N_F(n)$ of distinct irreducible factors of
  $F^{(n)}$, and the average degree $\rho_F(n)$ of those factors.
* `avgIrredFactorDeg_eq_of_separable_pow`: identity `\label{eq:av}` relating $\rho_F(n)$ to the
  degree of a separable power-root of $F^{(n)}$ divided by $N_F(n)$.
* `theorem_main2`: for non-exceptional additive $A \in K[X]$ and $b \in K$, setting
  $B = A + C\,b$, there exist $0 < \alpha \le \beta$ such that
  $\rho_B(n) / n \in [\alpha, \beta]$ for all $n \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. Distinct Irreducible Factors and Average Degree -/

section AverageDegreeDefs

/-- The finite set of distinct normalized irreducible factors of a polynomial $P \in K[X]$. -/
noncomputable def distinctIrredFactors (K : Type*) [Field K] (P : K[X]) : Finset K[X] := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors P).toFinset

/-- Definitional unfolding of `distinctIrredFactors`. -/
theorem distinctIrredFactors_def (K : Type*) [Field K] [DecidableEq K] (P : K[X]) :
    distinctIrredFactors K P = (UniqueFactorizationMonoid.normalizedFactors P).toFinset := by
  ext f; simp only [distinctIrredFactors, Multiset.mem_toFinset]; convert Iff.rfl

/-- For nonzero $P \in K[X]$, $f$ lies in `distinctIrredFactors K P` iff $f$ is irreducible,
monic, and divides $P$. -/
theorem mem_distinctIrredFactors {K : Type*} [Field K] {P f : K[X]} (hP : P ≠ 0) :
    f ∈ distinctIrredFactors K P ↔ Irreducible f ∧ f.Monic ∧ f ∣ P := by
  classical
  rw [distinctIrredFactors_def, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hP]

/-- Every element of `distinctIrredFactors K P` is irreducible. -/
theorem irreducible_of_mem_distinctIrredFactors {K : Type*} [Field K] {P f : K[X]}
    (hf : f ∈ distinctIrredFactors K P) : Irreducible f := by
  classical
  exact UniqueFactorizationMonoid.irreducible_of_normalized_factor f
    (by rwa [distinctIrredFactors_def, Multiset.mem_toFinset] at hf)

/-- Every element of `distinctIrredFactors K P` divides $P$. -/
theorem dvd_of_mem_distinctIrredFactors {K : Type*} [Field K] {P f : K[X]}
    (hf : f ∈ distinctIrredFactors K P) : f ∣ P := by
  classical
  exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
    (by rwa [distinctIrredFactors_def, Multiset.mem_toFinset] at hf)

/-- Raising $P$ to a positive power does not change `distinctIrredFactors K P`. -/
theorem distinctIrredFactors_pow {K : Type*} [Field K] (P : K[X]) {k : ℕ} (hk : 1 ≤ k) :
    distinctIrredFactors K (P ^ k) = distinctIrredFactors K P := by
  classical
  ext f; simp only [distinctIrredFactors_def, Multiset.mem_toFinset,
    UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.mem_nsmul]
  exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦ ⟨Nat.ne_of_gt hk, hf⟩⟩

/-- For a separable polynomial $P \in K[X]$, `P.natDegree` equals the sum of the degrees of its
distinct irreducible factors. -/
theorem natDegree_eq_sum_distinctIrredFactors_of_separable {K : Type*} [Field K] {P : K[X]}
    (hP : P.Separable) : P.natDegree = ∑ f ∈ distinctIrredFactors K P, f.natDegree := by
  classical
  have hnodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hP.ne_zero).mp hP.squarefree
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP.ne_zero
  have hprod0 := Multiset.prod_ne_zero (UniqueFactorizationMonoid.zero_notMem_normalizedFactors P)
  have hdeg : (UniqueFactorizationMonoid.normalizedFactors P).prod.natDegree = P.natDegree := by
    conv_rhs => rw [← hu]
    rw [natDegree_mul hprod0 u.ne_zero, natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  rw [← hdeg, natDegree_multiset_prod _ (UniqueFactorizationMonoid.zero_notMem_normalizedFactors P),
    distinctIrredFactors_def, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup]

/-- The number $N_F(n)$ of distinct irreducible factors of $F^{(n)}$ over $K$. -/
noncomputable def numDistinctIrredFactors (K : Type*) [Field K] (F : K[X]) (n : ℕ) : ℕ :=
  (distinctIrredFactors K (F.polyIterate n)).card

/-- Definitional unfolding of `numDistinctIrredFactors`. -/
theorem numDistinctIrredFactors_def (K : Type*) [Field K] (F : K[X]) (n : ℕ) :
    numDistinctIrredFactors K F n = (distinctIrredFactors K (F.polyIterate n)).card := rfl

/-- For nonconstant $F \in K[X]$ and $n \in \mathbb{N}$, $N_F(n) > 0$. -/
theorem numDistinctIrredFactors_pos {K : Type*} [Field K] {F : K[X]}
    (hF : 1 ≤ F.natDegree) (n : ℕ) : 0 < numDistinctIrredFactors K F n := by
  classical
  have hdeg := (natDegree_polyIterate F n).symm ▸ Nat.one_le_pow n F.natDegree hF
  obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors (x := F.polyIterate n)
    (fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega)
    (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega)
  rw [numDistinctIrredFactors_def, distinctIrredFactors_def]
  exact Finset.card_pos.mpr ⟨f, Multiset.mem_toFinset.mpr hf⟩

/-- The average degree $\rho_F(n)$ of the distinct irreducible factors of $F^{(n)}$ over $K$. -/
noncomputable def avgIrredFactorDeg (K : Type*) [Field K] (F : K[X]) (n : ℕ) : ℝ :=
  (∑ f ∈ distinctIrredFactors K (F.polyIterate n), (f.natDegree : ℝ)) /
    numDistinctIrredFactors K F n

/-- Definitional unfolding of `avgIrredFactorDeg`. -/
theorem avgIrredFactorDeg_def (K : Type*) [Field K] (F : K[X]) (n : ℕ) :
    avgIrredFactorDeg K F n =
      (∑ f ∈ distinctIrredFactors K (F.polyIterate n), (f.natDegree : ℝ)) /
        numDistinctIrredFactors K F n := rfl

/-- For nonconstant $F \in K[X]$ and $n \in \mathbb{N}$, the average irreducible factor degree
satisfies $\rho_F(n) \ge 1$. -/
theorem one_le_avgIrredFactorDeg {K : Type*} [Field K] {F : K[X]}
    (hF : 1 ≤ F.natDegree) (n : ℕ) : 1 ≤ avgIrredFactorDeg K F n := by
  rw [avgIrredFactorDeg_def,
    one_le_div (Nat.cast_pos.mpr (numDistinctIrredFactors_pos hF n)), numDistinctIrredFactors_def]
  exact_mod_cast (by simpa using Finset.sum_le_sum fun f hf ↦
    Nat.succ_le_of_lt (irreducible_of_mem_distinctIrredFactors hf).natDegree_pos :
    (distinctIrredFactors K (F.polyIterate n)).card ≤ _)

end AverageDegreeDefs

/-! ### 2. Separable Power Average-Degree Formula (`eq:av`) and Upper Bound -/

section EquationAvAndUpper

/-- If $F^{(n)} = B_n^k$ for $k \ge 1$ and separable $B_n \in K[X]$, then
$\rho_F(n) = \deg(B_n) / N_F(n)$. -/
theorem avgIrredFactorDeg_eq_of_separable_pow {K : Type*} [Field K] {F Bₙ : K[X]} {n k : ℕ}
    (hk : 1 ≤ k) (hBₙ : Bₙ.Separable) (hF : F.polyIterate n = Bₙ ^ k) :
    avgIrredFactorDeg K F n = (Bₙ.natDegree : ℝ) / numDistinctIrredFactors K F n := by
  rw [avgIrredFactorDeg_def, hF, distinctIrredFactors_pow Bₙ hk, ← Nat.cast_sum,
    ← natDegree_eq_sum_distinctIrredFactors_of_separable hBₙ]

/-- For non-exceptional additive $A \in K[X]$ and $b \in K$, there exists $d \ge 1$ such that
$\rho_{A + C\,b}(n) = \mathrm{ringChar}(K)^{dn} / N_{A + C\,b}(n)$ for all $n$. -/
theorem exists_avgIrredFactorDeg_affine_eq {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, avgIrredFactorDeg K (A + C b) n =
        (ringChar K : ℝ) ^ (d * n) / numDistinctIrredFactors K (A + C b) n := by
  have hp := CharP.prime_ringChar K
  obtain ⟨_, d, hd, hiter⟩ := exists_separable_affine_polyIterate hA hne b
  refine ⟨d, hd, fun n ↦ ?_⟩; obtain ⟨Bₙ, _, hBₙ_sep, hBₙ_deg, hBₙ_eq⟩ := hiter n
  rw [avgIrredFactorDeg_eq_of_separable_pow (Nat.one_le_pow _ _ hp.pos) hBₙ_sep hBₙ_eq, hBₙ_deg]
  push_cast; rfl

private lemma natDegree_dvd_splittingDeg_of_irreducible_dvd {K : Type*} [Field K] [Finite K]
    {P f : K[X]} (hP0 : P ≠ 0) (hf_irr : Irreducible f) (hf_dvd : f ∣ P) :
    f.natDegree ∣ splittingDeg K P := by
  set s := splittingDeg K P; have hs : 1 ≤ s := splittingDeg_pos K P
  obtain ⟨y, hy⟩ := ((splits_extField_splittingDeg K P).of_dvd (map_ne_zero hP0)
    (Polynomial.map_dvd _ hf_dvd)).exists_eval_eq_zero ((natDegree_pos_iff_degree_pos.mp (by
      rw [natDegree_map_eq_of_injective (algebraMap K (extField K s)).injective]
      exact hf_irr.natDegree_pos)).ne')
  have hy_eval : aeval y f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hy_int : IsIntegral K y := isAlgebraic_iff_isIntegral.mp ⟨f, hf_irr.ne_zero, hy_eval⟩
  obtain ⟨q, hq⟩ := minpoly.dvd K y hy_eval
  have hq_unit : IsUnit q := hf_irr.isUnit_or_isUnit hq |>.elim
    (fun hm ↦ absurd (natDegree_eq_zero_of_isUnit hm) (minpoly.natDegree_pos hy_int).ne') id
  have hdeg_eq : f.natDegree = (minpoly K y).natDegree := by
    rw [hq, natDegree_mul (minpoly.ne_zero hy_int) hq_unit.ne_zero,
      natDegree_eq_zero_of_isUnit hq_unit, add_zero]
  let E' := IntermediateField.adjoin K ({y} : Set (extField K s))
  have _ : FiniteDimensional K E' := IntermediateField.adjoin.finiteDimensional hy_int
  have _ : Finite E' := Module.finite_of_finite K
  have _ : Finite (extField K s) := finite_extField K hs
  have hdvd := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨E'.val⟩
  rwa [IntermediateField.adjoin.finrank hy_int, ← hdeg_eq, finrank_extField K hs] at hdvd

/-- For non-exceptional additive $A \in K[X]$ and $b \in K$, there exists $\beta > 0$ such that
$\rho_{A + C\,b}(n) / n \le \beta$ for every $n \ge 1$. -/
theorem avgIrredFactorDeg_div_le_of_not_exceptional {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, 1 ≤ n → avgIrredFactorDeg K (A + C b) n / n ≤ β := by
  have hp := CharP.prime_ringChar K; have hA0 := ne_zero_of_not_exceptionalAdditive hne
  have hBdeg : 1 ≤ (A + C b).natDegree := by
    rw [natDegree_add_C]; exact one_le_natDegree_of_not_exceptionalAdditive hA hne
  set β : ℝ := (splittingDegIter K A 1 : ℝ) * (ringChar K : ℝ) ^ 2
  refine ⟨β, mul_pos (Nat.cast_pos.mpr (splittingDeg_pos K _))
    (pow_pos (Nat.cast_pos.mpr hp.pos) 2), fun n hn ↦ ?_⟩
  have hBn_deg := (natDegree_polyIterate (A + C b) n).symm ▸ Nat.one_le_pow n _ hBdeg
  have hBn0 : (A + C b).polyIterate n ≠ 0 :=
    fun h0 ↦ by rw [h0, natDegree_zero] at hBn_deg; omega
  have hs_le : (splittingDegIter K (A + C b) n : ℝ) ≤ β * n := by
    have hr := splittingRatio_add_C_le_mul_char_sq hA hA0 b n
    rw [splittingRatio_def] at hr; exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hr
  have hsum_le : ∑ f ∈ distinctIrredFactors K ((A + C b).polyIterate n), (f.natDegree : ℝ) ≤
      (numDistinctIrredFactors K (A + C b) n : ℝ) * (β * n) := by
    rw [numDistinctIrredFactors_def, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun f hf ↦ (Nat.cast_le.mpr (Nat.le_of_dvd (splittingDeg_pos K _)
      (natDegree_dvd_splittingDeg_of_irreducible_dvd hBn0
        (irreducible_of_mem_distinctIrredFactors hf)
        (dvd_of_mem_distinctIrredFactors hf)))).trans hs_le
  have hN_pos : (0 : ℝ) < numDistinctIrredFactors K (A + C b) n :=
    Nat.cast_pos.mpr (numDistinctIrredFactors_pos hBdeg n)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), avgIrredFactorDeg_def, div_le_iff₀ hN_pos]; linarith

end EquationAvAndUpper

/-! ### 3. Additive Root Subgroups, Stratum Counting (`eq:ineq`), and Main Lower Bound -/

section LowerBoundHelpers

private lemma exists_splittingDegIter_affine_eq_mul_char_pow {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : ℕ, (t : ℝ) < Real.logb (ringChar K) n + 2 ∧
      splittingDegIter K (A + C b) n = splittingDegIter K (A + C b) 1 * ringChar K ^ t ∧
      (splittingDegIter K A n = splittingDegIter K (A + C b) 1 * ringChar K ^ t ∨
        ringChar K * splittingDegIter K A n =
          splittingDegIter K (A + C b) 1 * ringChar K ^ t) := by
  have hp := CharP.prime_ringChar K; have hA0 := ne_zero_of_not_exceptionalAdditive hne
  have hM_A : 1 ≤ splittingDegIter K A 1 := splittingDeg_pos K (A.polyIterate 1)
  obtain ⟨i, hi_lt, hi_eq⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 hn
  have hM_dvd := splittingDegIter_dvd_of_le_affine (IsAffinePoly.add_C hA b) le_rfl hn
  rcases splittingDegIter_add_C_mem hA hA0 b le_rfl with hM_eq | hM_eq <;>
    rcases splittingDegIter_add_C_mem hA hA0 b hn with hSn_eq | hSn_eq
  · exact ⟨i, by linarith, by rw [hSn_eq, hi_eq, hM_eq], Or.inl (by rw [hi_eq, hM_eq])⟩
  · refine ⟨i + 1, by push_cast; linarith, ?_, Or.inr ?_⟩
    · rw [hSn_eq, hi_eq, hM_eq, pow_succ']; ring
    · rw [hi_eq, hM_eq, pow_succ']; ring
  · have hp_dvd : ringChar K ∣ ringChar K ^ i := Nat.dvd_of_mul_dvd_mul_left hM_A
      (by simpa [mul_comm] using (by rwa [← hM_eq, ← hi_eq, ← hSn_eq] :
        ringChar K * splittingDegIter K A 1 ∣ splittingDegIter K A 1 * ringChar K ^ i))
    have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero fun h0 ↦ hp.not_dvd_one (by simpa [h0] using hp_dvd)
    refine ⟨i - 1, lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le i 1)) (by linarith), ?_, Or.inl ?_⟩
    · rw [hSn_eq, hi_eq, hM_eq]; (conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ]); ring
    · rw [hi_eq, hM_eq]; (conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ]); ring
  · exact ⟨i, by linarith, by rw [hSn_eq, hi_eq, hM_eq]; ring, Or.inr (by rw [hi_eq, hM_eq]; ring)⟩

private def kerExtSubgroup {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (n m : ℕ) : AddSubgroup (AlgebraicClosure K) where
  carrier := {w : AlgebraicClosure K | w ∈ extField K m ∧ aeval w (A.polyIterate n) = 0}
  zero_mem' := ⟨zero_mem _, by
    rw [aeval_def, eval₂_at_zero, (hA.polyIterate n).coeff_zero_eq_zero, map_zero]⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [(hA.polyIterate n).aeval_add, hx.2, hy.2, add_zero]⟩
  neg_mem' {x} hx := ⟨neg_mem hx.1, by
    have hsum := (hA.polyIterate n).aeval_add (-x) x
    rw [neg_add_cancel, aeval_def, eval₂_at_zero, (hA.polyIterate n).coeff_zero_eq_zero,
      map_zero, hx.2, add_zero] at hsum; exact hsum.symm⟩

private lemma exists_natCard_addSubgroup_eq_char_pow {K : Type*} [Field K] [Finite K]
    {m : ℕ} (hm : 1 ≤ m) (H : AddSubgroup (AlgebraicClosure K))
    (hle : ∀ x ∈ H, x ∈ extField K m) :
    ∃ δ : ℕ, Nat.card H = ringChar K ^ δ ∧ ∀ R : ℕ, Nat.card K = ringChar K ^ R → δ ≤ R * m := by
  have hp : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  have : NeZero (ringChar K) := ⟨hp.out.ne_zero⟩
  have hchar : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective (ringChar K)
  let f : H → extField K m := fun x ↦ ⟨x.1, hle x.1 x.2⟩
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have _ : Finite (extField K m) := finite_extField K hm
  have _ : Finite H := Finite.of_injective f hf_inj
  have hsmul : ∀ x : H, ringChar K • x = 0 := fun x ↦ Subtype.ext (by
    rw [AddSubgroupClass.coe_nsmul, ZeroMemClass.coe_zero, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul])
  let _ : Module (ZMod (ringChar K)) H := AddCommGroup.zmodModule hsmul
  let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite (extField K m)
  have hcard : Nat.card H = ringChar K ^ Module.finrank (ZMod (ringChar K)) H := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod (ringChar K)) (V := H),
      ZMod.card]
  refine ⟨Module.finrank (ZMod (ringChar K)) H, hcard, fun R hKR ↦ ?_⟩
  have hle_card : Nat.card H ≤ Nat.card (extField K m) := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf_inj
  rw [hcard, natCard_extField K hm, hKR, ← pow_mul] at hle_card
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle_card

private noncomputable def kerExtDim {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (n m : ℕ) : ℕ :=
  (Nat.card (kerExtSubgroup hA n m)).factorization (ringChar K)

private lemma natCard_kerExtSubgroup {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (kerExtSubgroup hA n m) = ringChar K ^ kerExtDim hA n m ∧
      ∀ R : ℕ, Nat.card K = ringChar K ^ R → kerExtDim hA n m ≤ R * m := by
  have hp := CharP.prime_ringChar K
  obtain ⟨δ, hcard, hle⟩ :=
    exists_natCard_addSubgroup_eq_char_pow hm (kerExtSubgroup hA n m) (fun _ hx ↦ hx.1)
  have hδ : kerExtDim hA n m = δ := by rw [kerExtDim, hcard, hp.factorization_pow]; simp
  exact ⟨hδ ▸ hcard, fun R hR ↦ hδ ▸ hle R hR⟩

private lemma mem_extField_iff_natDegree_dvd_of_mem_rootSet {K : Type*} [Field K] [Finite K]
    {f : K[X]} (hf : Irreducible f) {α : AlgebraicClosure K}
    (hα : α ∈ f.rootSet (AlgebraicClosure K)) {m : ℕ} (hm : 1 ≤ m) :
    α ∈ extField K m ↔ f.natDegree ∣ m := by
  have hα_eval : aeval α f = 0 := (mem_rootSet.mp hα).2
  have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hf.ne_zero, hα_eval⟩
  let E := IntermediateField.adjoin K ({α} : Set (AlgebraicClosure K))
  have _ : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hα_int
  have _ : Finite E := Module.finite_of_finite K
  have hfinrank : Module.finrank K E = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hα_int]
    conv_rhs => rw [minpoly.Irreducible.eq_minpoly hf hα_eval]
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hf.ne_zero)]
  constructor
  · intro hmem; have _ : Finite (extField K m) := finite_extField K hm
    have hdvd := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨IntermediateField.inclusion
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem))⟩
    rwa [hfinrank, finrank_extField K hm] at hdvd
  · intro hdvd
    have hpow : (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : E) ^ Nat.card E =
        ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ := by
      let _ := Fintype.ofFinite E; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
    have hpow_coe : α ^ Nat.card K ^ f.natDegree = α := by
      simpa only [SubmonoidClass.coe_pow, Module.natCard_eq_pow_finrank (K := K) (V := E),
        hfinrank] using congrArg Subtype.val hpow
    exact (extField_le_iff hf.natDegree_pos hm).mpr hdvd (mem_extField.mpr hpow_coe)

private lemma prime_pow_dvd_of_dvd_of_not_dvd {p j M d : ℕ} (hp : Nat.Prime p)
    (hj : 1 ≤ j) (hdvd : d ∣ M * p ^ j) (hndvd : ¬ d ∣ M * p ^ (j - 1)) : p ^ j ∣ d := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_ndvd : ¬ p ∣ q := fun ⟨q', hq'⟩ ↦ hndvd ⟨q', mul_right_cancel₀ hp.ne_zero (by
    calc M * p ^ (j - 1) * p = M * p ^ j := by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
      _ = (d * q') * p := by rw [hq, hq']; ring)⟩
  exact ((hp.coprime_iff_not_dvd.mpr hq_ndvd).pow_left j).dvd_of_dvd_mul_right
    (hq ▸ dvd_mul_left (p ^ j) M)

private lemma ncard_rootSet_of_separable {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) : (f.rootSet (AlgebraicClosure K)).ncard = f.natDegree := by
  classical
  let L := AlgebraicClosure K
  have hsp : (f.map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have htoFinset : (rootSet_finite f L).toFinset = (f.aroots L).toFinset := by
    ext x; simp only [Set.Finite.mem_toFinset, mem_rootSet', ne_eq, Multiset.mem_toFinset,
      mem_aroots']
  rw [Set.ncard_eq_toFinset_card _ (rootSet_finite f L), htoFinset, aroots_def,
    Multiset.toFinset_card_of_nodup (nodup_roots hf.map), ← hsp.natDegree_eq_card_roots,
    natDegree_map_eq_of_injective (algebraMap K L).injective]

private lemma aeval_polyIterate_eq_zero_of_le {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : K[X]} (hA : IsAdditivePoly K A) [Finite K] {r n : ℕ} (hrn : r ≤ n) {w : L}
    (hw : aeval w (A.polyIterate r) = 0) : aeval w (A.polyIterate n) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrn
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [← add_assoc, polyIterate_succ, aeval_comp, ih (by omega), aeval_def, eval₂_at_zero,
      hA.coeff_zero_eq_zero, map_zero]

private lemma kerExtDim_le_of_dvd {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (n : ℕ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hdvd : m₁ ∣ m₂) : kerExtDim hA n m₁ ≤ kerExtDim hA n m₂ := by
  have hp := CharP.prime_ringChar K; have hsub := (extField_le_iff (K := K) hm₁ hm₂).mpr hdvd
  have _ : Finite (extField K m₂) := finite_extField K hm₂
  have hle_ncard := Set.ncard_le_ncard
    (show (kerExtSubgroup hA n m₁ : Set (AlgebraicClosure K)) ⊆
      (kerExtSubgroup hA n m₂ : Set (AlgebraicClosure K)) from fun _ hx ↦ ⟨hsub hx.1, hx.2⟩)
    ((Set.toFinite _).subset fun _ hx ↦ hx.1)
  rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
    (natCard_kerExtSubgroup hA n hm₁).1, (natCard_kerExtSubgroup hA n hm₂).1] at hle_ncard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_ncard

private lemma kerExtDim_lt_succ_of_le_splittingDegIter {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K)
    {n j : ℕ} (hn : 1 ≤ n)
    (hle : splittingDegIter K (A + C b) 1 * ringChar K ^ (j + 1) ≤ splittingDegIter K A n) :
    kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ j) <
      kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ (j + 1)) := by
  have hp := CharP.prime_ringChar K; have hA0 := ne_zero_of_not_exceptionalAdditive hne
  set p := ringChar K; set M := splittingDegIter K (A + C b) 1; set M_A := splittingDegIter K A 1
  have hM : 1 ≤ M := splittingDeg_pos K _; have hM_A : 1 ≤ M_A := splittingDeg_pos K _
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M * p ^ j = M_A * p ^ k := by
    rcases splittingDegIter_add_C_mem hA hA0 b le_rfl with hM_eq | hM_eq
    · exact ⟨j, by rw [show M = M_A from hM_eq]⟩
    · exact ⟨j + 1, by rw [show M = p * M_A from hM_eq, pow_succ']; ring⟩
  have hex : ∃ r, 1 ≤ r ∧ r ≤ n ∧ M * p ^ j < splittingDegIter K A r := ⟨n, hn, le_rfl,
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one j)) hM) hle⟩
  classical
  let r := Nat.find hex
  obtain ⟨hr_pos, hr_le, hr_gt⟩ : 1 ≤ r ∧ r ≤ n ∧ M * p ^ j < splittingDegIter K A r :=
    Nat.find_spec hex
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt; have hr1 : r = 1 := by omega
    rw [hr1] at hr_gt; exact not_lt_of_ge (hk ▸ Nat.le_mul_of_pos_right _ (pow_pos hp.pos k)) hr_gt
  have hr1_le : splittingDegIter K A (r - 1) ≤ M * p ^ j := by
    by_contra hgt; exact Nat.find_min hex (by omega) ⟨by omega, by omega, not_le.mp hgt⟩
  obtain ⟨a, _, ha⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 (by omega : 1 ≤ r - 1)
  obtain ⟨c, _, hc⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 hr_pos
  have hak : a ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_mul_le_mul_left (by rw [← ha, ← hk]; exact hr1_le) hM_A)
  have hkc : k < c := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (Nat.lt_of_mul_lt_mul_left (by rw [← hk, ← hc]; exact hr_gt))
  have hca : c ≤ a + 1 := by
    have hdvd_mul := splittingDegIter_dvd_of_le hA.eval_zero hr_pos
      ((by omega : r ≤ (r - 1) * 2).trans (Nat.mul_le_mul_left (r - 1) hp.two_le))
    have hmul_le : splittingDegIter K A ((r - 1) * p) ≤ p * splittingDegIter K A (r - 1) := by
      rcases splittingDegIter_mul_char hA hA0 (by omega : 1 ≤ r - 1) with h | h <;>
        [exact h ▸ Nat.le_mul_of_pos_left _ hp.pos; exact h.le]
    have hpow_le : M_A * p ^ c ≤ M_A * p ^ (a + 1) :=
      hc.symm.trans_le ((Nat.le_of_dvd (splittingDeg_pos K _) hdvd_mul).trans
        (hmul_le.trans_eq (by rw [ha, pow_succ']; ring)))
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_mul_le_mul_left hpow_le hM_A)
  have hsr_eq : splittingDegIter K A r = M * p ^ (j + 1) := by
    rw [hc, show c = k + 1 by omega, pow_succ, ← mul_assoc, ← hk, mul_assoc, ← pow_succ]
  have hm_j : 1 ≤ M * p ^ j := Nat.mul_pos hM (pow_pos hp.pos j)
  have hm_j1 : 1 ≤ M * p ^ (j + 1) := Nat.mul_pos hM (pow_pos hp.pos (j + 1))
  let L := AlgebraicClosure K
  have hsub_j1 : (A.polyIterate r).rootSet L ⊆ (extField K (M * p ^ (j + 1)) : Set L) :=
    (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp
      (hsr_eq ▸ splits_extField_splittingDeg K (A.polyIterate r))
  have hnot_sub : ¬ (A.polyIterate r).rootSet L ⊆ (extField K (M * p ^ j) : Set L) := fun hsub ↦ by
    have hdvd := (splittingDeg_dvd_iff hm_j).mpr
      ((IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mpr hsub)
    rw [← splittingDegIter_def, hsr_eq] at hdvd
    exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_add_one j))
      hM).not_ge (Nat.le_of_dvd hm_j hdvd)
  obtain ⟨w, hw_rt, hw_not⟩ := Set.not_subset.mp hnot_sub
  have hw_mem1 : w ∈ kerExtSubgroup hA n (M * p ^ (j + 1)) :=
    ⟨hsub_j1 hw_rt, aeval_polyIterate_eq_zero_of_le hA hr_le (mem_rootSet.mp hw_rt).2⟩
  have hsub_ext := (extField_le_iff (K := K) hm_j hm_j1).mpr ⟨p, by rw [pow_succ, mul_assoc]⟩
  have _ : Finite (extField K (M * p ^ (j + 1))) := finite_extField K hm_j1
  have hssub : (kerExtSubgroup hA n (M * p ^ j) : Set L) ⊂
      (kerExtSubgroup hA n (M * p ^ (j + 1)) : Set L) :=
    Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx ↦ ⟨hsub_ext hx.1, hx.2⟩, fun heq ↦
      hw_not (heq ▸ hw_mem1 : w ∈ (kerExtSubgroup hA n (M * p ^ j) : Set L)).1⟩
  have hlt_ncard := Set.ncard_lt_ncard hssub ((Set.toFinite _).subset fun _ hx ↦ hx.1)
  rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe,
    (natCard_kerExtSubgroup hA n hm_j).1, (natCard_kerExtSubgroup hA n hm_j1).1] at hlt_ncard
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt_ncard

private lemma kerExtDim_add_le_of_le_splittingDegIter {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K)
    {n j k : ℕ} (hn : 1 ≤ n)
    (hle : splittingDegIter K (A + C b) 1 * ringChar K ^ (j + k) ≤ splittingDegIter K A n) :
    kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ j) + k ≤
      kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ (j + k)) := by
  have hp := CharP.prime_ringChar K
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := kerExtDim_lt_succ_of_le_splittingDegIter hA hne b hn (j := j + k)
      (by rw [add_assoc]; exact hle)
    rw [add_assoc j k 1] at hlt
    have := ih ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))).trans hle)
    omega

private lemma rootSet_polyIterate_add_C_equiv_kerExtSubgroup {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (b : K)
    {n m : ℕ} (hBdeg : 1 ≤ ((A + C b).polyIterate n).natDegree)
    {u₀ : AlgebraicClosure K}
    (hu₀ : u₀ ∈ ((A + C b).polyIterate n).rootSet (AlgebraicClosure K) ∩
      (extField K m : Set (AlgebraicClosure K))) :
    Nonempty (↥(((A + C b).polyIterate n).rootSet (AlgebraicClosure K) ∩
      (extField K m : Set (AlgebraicClosure K))) ≃ kerExtSubgroup hA n m) := by
  let L := AlgebraicClosure K
  have hBn0 : (A + C b).polyIterate n ≠ 0 :=
    fun h0 ↦ by rw [h0, natDegree_zero] at hBdeg; omega
  obtain ⟨β, hβ⟩ := exists_polyIterate_eq_add_C hA b; have hβn := hβ n
  have hu₀_add : aeval u₀ (A.polyIterate n) + algebraMap K L (β n) = 0 := by
    simpa only [hβn, map_add, aeval_C] using (mem_rootSet.mp hu₀.1).2
  refine ⟨{
    toFun := fun ⟨z, hz_rt, hz_ext⟩ ↦ ⟨z - u₀, sub_mem hz_ext hu₀.2, by
      have hz_add : aeval z (A.polyIterate n) + algebraMap K L (β n) = 0 := by
        simpa only [hβn, map_add, aeval_C] using (mem_rootSet.mp hz_rt).2
      have hsum := (hA.polyIterate n).aeval_add (z - u₀) u₀
      rw [sub_add_cancel] at hsum; linear_combination hz_add - hu₀_add - hsum⟩
    invFun := fun ⟨w, hw_ext, hw_eval⟩ ↦ ⟨w + u₀, mem_rootSet.mpr ⟨hBn0, by
      rw [hβn, map_add, (hA.polyIterate n).aeval_add, hw_eval, zero_add, aeval_C, hu₀_add]⟩,
      add_mem hw_ext hu₀.2⟩
    left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (sub_add_cancel z u₀)
    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (add_sub_cancel_right w u₀)
  }⟩

private lemma ncard_rootSet_inter_extField_le {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (b : K)
    {n m : ℕ} (hm : 1 ≤ m) (hBdeg : 1 ≤ ((A + C b).polyIterate n).natDegree) :
    (((A + C b).polyIterate n).rootSet (AlgebraicClosure K) ∩
      (extField K m : Set (AlgebraicClosure K))).ncard ≤ ringChar K ^ kerExtDim hA n m := by
  by_cases hU : (((A + C b).polyIterate n).rootSet (AlgebraicClosure K) ∩
      (extField K m : Set (AlgebraicClosure K))).Nonempty
  · obtain ⟨e⟩ := rootSet_polyIterate_add_C_equiv_kerExtSubgroup hA b hBdeg hU.some_mem
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, (natCard_kerExtSubgroup hA n hm).1]
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.ncard_empty]; exact Nat.zero_le _

private lemma eq_ineq_and_dim_bounds {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K)
    {n t d h : ℕ} {Bₙ : K[X]} (hn : 1 ≤ n)
    (hsB : splittingDegIter K (A + C b) n = splittingDegIter K (A + C b) 1 * ringChar K ^ t)
    (hsAB : splittingDegIter K A n = splittingDegIter K (A + C b) 1 * ringChar K ^ t ∨
      ringChar K * splittingDegIter K A n =
        splittingDegIter K (A + C b) 1 * ringChar K ^ t)
    (hBₙ_sep : Bₙ.Separable) (hBₙ_deg : Bₙ.natDegree = ringChar K ^ (d * n))
    (hBₙ_eq : (A + C b).polyIterate n = Bₙ ^ (ringChar K ^ (h * n))) :
    (numDistinctIrredFactors K (A + C b) n : ℝ) ≤
      ∑ j ∈ Finset.range (t + 1),
        (ringChar K : ℝ) ^
          ((kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ j) : ℤ) - j) ∧
    ∀ j ≤ t,
      (kerExtDim hA n (splittingDegIter K (A + C b) 1 * ringChar K ^ j) : ℤ) - j ≤
        (d * n : ℤ) - t + 1 := by
  classical
  have hp := CharP.prime_ringChar K
  set p := ringChar K; set B := A + C b; set M := splittingDegIter K B 1
  have hM : 1 ≤ M := splittingDeg_pos K (B.polyIterate 1)
  have hBdeg : 1 ≤ B.natDegree := by
    rw [natDegree_add_C]; exact one_le_natDegree_of_not_exceptionalAdditive hA hne
  have hBn_deg := (natDegree_polyIterate B n).symm ▸ Nat.one_le_pow n _ hBdeg
  have hBn0 : B.polyIterate n ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hBn_deg; omega
  have hpow_pos : 1 ≤ p ^ (h * n) := Nat.one_le_pow _ _ hp.pos
  let L := AlgebraicClosure K
  have hrt_eq : (B.polyIterate n).rootSet L = Bₙ.rootSet L := by
    ext x; rw [mem_rootSet_of_ne hBn0, mem_rootSet_of_ne hBₙ_sep.ne_zero, hBₙ_eq, map_pow,
      pow_eq_zero_iff (Nat.ne_of_gt hpow_pos)]
  have hm_t : 1 ≤ M * p ^ t := Nat.mul_pos hM (pow_pos hp.pos t)
  have hsub_t : (B.polyIterate n).rootSet L ⊆ (extField K (M * p ^ t) : Set L) :=
    (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp
      (hsB ▸ splits_extField_splittingDeg K (B.polyIterate n))
  have hcard_rt : ((B.polyIterate n).rootSet L).ncard = p ^ (d * n) := by
    rw [hrt_eq, ncard_rootSet_of_separable hBₙ_sep, hBₙ_deg]
  obtain ⟨u₀, hu₀⟩ := (Set.ncard_pos (rootSet_finite _ L)).mp (hcard_rt ▸ pow_pos hp.pos (d * n))
  obtain ⟨e_t⟩ := rootSet_polyIterate_add_C_equiv_kerExtSubgroup hA b hBn_deg ⟨hu₀, hsub_t hu₀⟩
  have hdim_t : kerExtDim hA n (M * p ^ t) = d * n := Nat.pow_right_injective hp.one_lt (by
    change p ^ kerExtDim hA n (M * p ^ t) = p ^ (d * n)
    rw [← (natCard_kerExtSubgroup hA n hm_t).1, ← Nat.card_congr e_t,
      Set.inter_eq_left.mpr hsub_t, Nat.card_coe_set_eq, hcard_rt])
  set S := distinctIrredFactors K (B.polyIterate n)
  have hS_sub : ∀ f ∈ S, f ∈ distinctIrredFactors K Bₙ := fun f hf ↦ by
    simpa only [S, hBₙ_eq, distinctIrredFactors_pow Bₙ hpow_pos] using hf
  have hrt_sub : ∀ f ∈ S, f.rootSet L ⊆ (B.polyIterate n).rootSet L := fun f hf x hx ↦ by
    obtain ⟨q, hq⟩ := dvd_of_mem_distinctIrredFactors (hS_sub f hf)
    rw [hrt_eq, mem_rootSet_of_ne hBₙ_sep.ne_zero, hq, map_mul, (mem_rootSet.mp hx).2, zero_mul]
  have hf_dvd_t : ∀ f ∈ S, f.natDegree ∣ M * p ^ t := fun f hf ↦ by
    obtain ⟨α, hα⟩ := (Set.ncard_pos (rootSet_finite f L)).mp ((ncard_rootSet_of_separable
      (hBₙ_sep.of_dvd (dvd_of_mem_distinctIrredFactors (hS_sub f hf)))).symm ▸
      (irreducible_of_mem_distinctIrredFactors hf).natDegree_pos)
    exact (mem_extField_iff_natDegree_dvd_of_mem_rootSet
      (irreducible_of_mem_distinctIrredFactors hf) hα hm_t).mp (hsub_t (hrt_sub f hf hα))
  have hex_j : ∀ f : K[X], ∃ j : ℕ, f ∈ S → f.natDegree ∣ M * p ^ j := fun f ↦
    if h : f ∈ S then ⟨t, fun _ ↦ hf_dvd_t f h⟩ else ⟨0, fun h' ↦ absurd h' h⟩
  let jOf : K[X] → ℕ := fun f ↦ Nat.find (hex_j f)
  have hjOf_le : ∀ f ∈ S, jOf f ≤ t := fun f hf ↦ Nat.find_le (fun _ ↦ hf_dvd_t f hf)
  have hjOf_dvd : ∀ f ∈ S, f.natDegree ∣ M * p ^ (jOf f) :=
    fun f hf ↦ Nat.find_spec (hex_j f) hf
  have hjOf_pow_le : ∀ f ∈ S, p ^ (jOf f) ≤ f.natDegree := fun f hf ↦ by
    have hf_irr := irreducible_of_mem_distinctIrredFactors hf
    rcases Nat.eq_zero_or_pos (jOf f) with hj0 | hj_pos
    · exact hj0 ▸ (pow_zero p).symm ▸ hf_irr.natDegree_pos
    · exact Nat.le_of_dvd hf_irr.natDegree_pos (prime_pow_dvd_of_dvd_of_not_dvd hp hj_pos
        (hjOf_dvd f hf) fun hd ↦ Nat.find_min (hex_j f) (Nat.sub_lt hj_pos Nat.one_pos)
          fun _ ↦ hd)
  have hfiber : ∀ j ∈ Finset.range (t + 1), ((S.filter (fun f ↦ jOf f = j)).card : ℝ) ≤
      (p : ℝ) ^ ((kerExtDim hA n (M * p ^ j) : ℤ) - j) := fun j _ ↦ by
    set S_j := S.filter (fun f ↦ jOf f = j)
    let U_j := (B.polyIterate n).rootSet L ∩ (extField K (M * p ^ j) : Set L)
    have hm_j : 1 ≤ M * p ^ j := Nat.mul_pos hM (pow_pos hp.pos j)
    have _ : Finite (extField K (M * p ^ j)) := finite_extField K hm_j
    have hU_fin : U_j.Finite := (Set.toFinite _).subset fun _ hx ↦ hx.2
    have hsub_rt : ∀ f ∈ S_j, (rootSet_finite f L).toFinset ⊆ hU_fin.toFinset := fun f hf x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢; have hfS := (Finset.mem_filter.mp hf).1
      refine ⟨hrt_sub f hfS hx, ?_⟩; change x ∈ extField K (M * p ^ j)
      rw [mem_extField_iff_natDegree_dvd_of_mem_rootSet
        (irreducible_of_mem_distinctIrredFactors hfS) hx hm_j, ← (Finset.mem_filter.mp hf).2]
      exact hjOf_dvd f hfS
    have hdisj : Set.PairwiseDisjoint (S_j : Set K[X])
        (fun f ↦ (rootSet_finite f L).toFinset) := fun f hf g hg hfg ↦ by
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro α hαf hαg
      rw [Set.Finite.mem_toFinset, mem_rootSet] at hαf hαg
      have hfS := (Finset.mem_filter.mp hf).1; have hgS := (Finset.mem_filter.mp hg).1
      have hα_int : IsIntegral K α := isAlgebraic_iff_isIntegral.mp ⟨f, hαf.1, hαf.2⟩
      exact hfg (eq_of_monic_of_associated ((mem_distinctIrredFactors hBn0).mp hfS).2.1
        ((mem_distinctIrredFactors hBn0).mp hgS).2.1
        (((minpoly.irreducible hα_int).associated_of_dvd
          (irreducible_of_mem_distinctIrredFactors hfS) (minpoly.dvd K α hαf.2)).symm.trans
          ((minpoly.irreducible hα_int).associated_of_dvd
            (irreducible_of_mem_distinctIrredFactors hgS) (minpoly.dvd K α hαg.2))))
    have hsum_deg : ∑ f ∈ S_j, f.natDegree ≤ p ^ kerExtDim hA n (M * p ^ j) := by
      have h1 : ∑ f ∈ S_j, f.natDegree =
          (S_j.biUnion fun f ↦ (rootSet_finite f L).toFinset).card := by
        rw [Finset.card_biUnion hdisj]; refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [← Set.ncard_eq_toFinset_card _ (rootSet_finite f L), ncard_rootSet_of_separable
          (hBₙ_sep.of_dvd (dvd_of_mem_distinctIrredFactors (hS_sub f (Finset.mem_filter.mp hf).1)))]
      have h3 : hU_fin.toFinset.card ≤ p ^ kerExtDim hA n (M * p ^ j) := by
        rw [← Set.ncard_eq_toFinset_card _ hU_fin]
        exact ncard_rootSet_inter_extField_le hA b hm_j hBn_deg
      exact h1.symm ▸ (Finset.card_le_card (Finset.biUnion_subset.mpr hsub_rt)).trans h3
    have hcard_mul : S_j.card * p ^ j ≤ p ^ kerExtDim hA n (M * p ^ j) := by
      have hle : S_j.card * p ^ j ≤ ∑ f ∈ S_j, f.natDegree := by
        rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun f hf ↦
          (Finset.mem_filter.mp hf).2 ▸ hjOf_pow_le f (Finset.mem_filter.mp hf).1
      exact hle.trans hsum_deg
    have h1 : (S_j.card : ℝ) ≤ (p : ℝ) ^ kerExtDim hA n (M * p ^ j) / (p : ℝ) ^ j :=
      (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) j)).mpr (by exact_mod_cast hcard_mul)
    rwa [← zpow_natCast (p : ℝ) _, ← zpow_natCast (p : ℝ) j,
      ← zpow_sub₀ (Nat.cast_pos.mpr hp.pos).ne'] at h1
  constructor
  · have hsplit := Finset.card_eq_sum_card_fiberwise
      (fun f (hf : f ∈ S) ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hjOf_le f hf)))
    rw [numDistinctIrredFactors_def, show distinctIrredFactors K (B.polyIterate n) = S from rfl,
      hsplit, Nat.cast_sum]
    exact Finset.sum_le_sum hfiber
  · intro j hj; dsimp only [M, B, p] at hdim_t ⊢
    rcases hsAB with hs_eq | hs_eq
    · have hle_t := kerExtDim_add_le_of_le_splittingDegIter hA hne b (j := j) (k := t - j) hn
        (by rw [Nat.add_sub_cancel' hj, ← hs_eq])
      rw [Nat.add_sub_cancel' hj, hdim_t] at hle_t; omega
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [hdim_t]; omega
      · have ht_pos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        have hsA_eq : splittingDegIter K A n = M * p ^ (t - 1) := mul_left_cancel₀ hp.ne_zero (by
          rw [hs_eq]; conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ']
          ring)
        have hle_t1 := kerExtDim_add_le_of_le_splittingDegIter hA hne b (j := j)
          (k := t - 1 - j) hn (by rw [Nat.add_sub_cancel' (by omega), ← hsA_eq])
        rw [Nat.add_sub_cancel' (by omega)] at hle_t1
        have hle_t := kerExtDim_le_of_dvd hA n (Nat.mul_pos hM (pow_pos hp.pos (t - 1))) hm_t
          ⟨p, by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel ht_pos]⟩
        dsimp only [M, B, p] at hle_t; rw [hdim_t] at hle_t; omega

end LowerBoundHelpers

/-! ### 4. Main Theorem (`thm:main2`) -/

section MainTheorem2

private lemma four_mul_add_two_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 4 * (k + 2) ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    have := (show 4 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show m + 1 + 5 = (m + 5) + 1 by omega, pow_succ]; omega

private lemma sum_pow_mul_char_pow_le {p C : ℕ} (hp : 2 ≤ p) (hC : 1 ≤ C) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (p : ℝ) ^ (C * p ^ j) ≤ 2 * (p : ℝ) ^ (C * p ^ m) := by
  suffices h : ∑ j ∈ Finset.range (m + 1), p ^ (C * p ^ j) ≤ 2 * p ^ (C * p ^ m) by exact_mod_cast h
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpos : 1 ≤ C * p ^ m := Nat.mul_pos hC (pow_pos (by omega) m)
    have hle_exp : C * p ^ m + 1 ≤ C * p ^ (m + 1) := by
      have hmul : C * p ^ m * 2 ≤ C * p ^ m * p := Nat.mul_le_mul_left _ hp
      rw [mul_assoc C (p ^ m) p, ← pow_succ] at hmul; omega
    have hstep : 2 * p ^ (C * p ^ m) ≤ p ^ (C * p ^ (m + 1)) :=
      (Nat.mul_le_mul_right _ hp).trans_eq (pow_succ' p _).symm |>.trans
        (Nat.pow_le_pow_right (by omega) hle_exp)
    omega

/-- For non-exceptional additive $A \in K[X]$ and $b \in K$, there exists $\alpha > 0$ such that
$\alpha \le \rho_{A + C\,b}(n) / n$ for every $n \ge 1$. -/
theorem avgIrredFactorDeg_div_ge_of_not_exceptional {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n → α ≤ avgIrredFactorDeg K (A + C b) n / n := by
  have hp := CharP.prime_ringChar K
  have hBdeg : 1 ≤ (A + C b).natDegree := by
    rw [natDegree_add_C]; exact one_le_natDegree_of_not_exceptionalAdditive hA hne
  set p := ringChar K; set B := A + C b; set M := splittingDegIter K B 1
  have hM : 1 ≤ M := splittingDeg_pos K (B.polyIterate 1)
  let _ := Fintype.ofFinite K; obtain ⟨r, _, hcard⟩ := FiniteField.card K p
  let R : ℕ := r; have hR : 1 ≤ R := r.pos
  have hKR : Nat.card K = p ^ R := (Nat.card_eq_fintype_card (α := K)).trans hcard
  obtain ⟨_, d, hd, hiter⟩ := exists_separable_affine_polyIterate hA hne b
  obtain ⟨c₀, hc₀_pos, hc₀_low⟩ := exists_splittingDegIter_div_ge_of_not_exceptional hBdeg
    (not_isExceptionalIterPoly_of_affine hA hne b)
  set c : ℕ := 2 * R * M * p ^ 2
  have hc_pow : 2 * R * M * p ^ 2 ≤ p ^ c :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := c))).trans (Nat.pow_le_pow_left hp.two_le c)
  set N₀ : ℕ := max (2 * R * M) (Nat.ceil ((M : ℝ) * (p : ℝ) ^ (c + 7) / c₀) + 1)
  set α₁ : ℝ := c₀ / ((M : ℝ) * ((c : ℝ) * (p : ℝ) + 2)); set α₂ : ℝ := 1 / (N₀ : ℝ)
  have hα_pos : 0 < min α₁ α₂ := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (le_trans (Nat.le_add_left 1 _) (le_max_right _ _))
    exact lt_min (by positivity) (by positivity)
  refine ⟨min α₁ α₂, hα_pos, fun n hn ↦ ?_⟩
  by_cases hn_big : N₀ ≤ n
  · obtain ⟨Bₙ, _, hBₙ_sep, hBₙ_deg, hBₙ_eq⟩ := hiter n
    obtain ⟨t, ht_lt, hsB, hsAB⟩ := exists_splittingDegIter_affine_eq_mul_char_pow hA hne b hn
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp1
    have hn_pos : (0 : ℝ) < n := (by positivity); have hM_pos : (0 : ℝ) < M := (by positivity)
    have hlow_n : c₀ * n ≤ (M : ℝ) * (p : ℝ) ^ t := by
      have h1 := (le_div_iff₀ hn_pos).mp (hc₀_low n hn); rw [hsB] at h1; exact_mod_cast h1
    have ht_gt : c + 7 < t := by
      have h1 := (le_max_right (2 * R * M) _).trans hn_big
      have hN_ce : (M : ℝ) * (p : ℝ) ^ (c + 7) / c₀ < (n : ℝ) := (Nat.le_ceil _).trans_lt
        (by exact_mod_cast (by omega : Nat.ceil ((M : ℝ) * (p : ℝ) ^ (c + 7) / c₀) < n))
      have hlt_pow : (M : ℝ) * (p : ℝ) ^ (c + 7) < (M : ℝ) * (p : ℝ) ^ t :=
        lt_of_lt_of_le ((div_lt_iff₀ hc₀_pos).mp hN_ce) (by rw [mul_comm] at hlow_n; exact hlow_n)
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp
        (by exact_mod_cast lt_of_mul_lt_mul_left hlt_pow hM_pos.le)
    have hpt_lt_n : (p : ℝ) ^ t < (n : ℝ) * (p : ℝ) ^ 2 := by
      have hrp := Real.rpow_lt_rpow_of_exponent_lt hp1 ht_lt
      rwa [Real.rpow_add hp_pos, Real.rpow_logb hp_pos hp1.ne' hn_pos, Real.rpow_natCast,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hrp
    have h4t_lt_n : 4 * t < n := by
      have hpt2 : p ^ (t - 2) < n := by
        have hrp := Real.rpow_lt_rpow_of_exponent_lt hp1 (show ((t - 2 : ℕ) : ℝ) < Real.logb p n by
          rw [Nat.cast_sub (by omega)]; push_cast; linarith)
        rw [Real.rpow_logb hp_pos hp1.ne' hn_pos, Real.rpow_natCast] at hrp; exact_mod_cast hrp
      have h4 := four_mul_add_two_le_two_pow (show 5 ≤ t - 2 by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ t)] at h4
      exact lt_of_le_of_lt (h4.trans (Nat.pow_le_pow_left hp.two_le (t - 2))) hpt2
    have hRM_exp : R * M * p ^ (t - c) ≤ d * n - t := by
      have hpt_nat : p ^ t < n * p ^ 2 := by exact_mod_cast hpt_lt_n
      have hdn_t : n ≤ 2 * (d * n - t) := by have := Nat.le_mul_of_pos_left n hd; omega
      have hmul : R * M * p ^ (t - c) * p ^ c ≤ (d * n - t) * p ^ c := calc
        R * M * p ^ (t - c) * p ^ c
          = R * M * p ^ t := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : c ≤ t)]
        _ ≤ R * M * (2 * (d * n - t) * p ^ 2) :=
            Nat.mul_le_mul_left _ (hpt_nat.le.trans (Nat.mul_le_mul_right _ hdn_t))
        _ = (d * n - t) * (2 * R * M * p ^ 2) := by ring
        _ ≤ (d * n - t) * p ^ c := Nat.mul_le_mul_left _ hc_pow
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos c)
    obtain ⟨hineq, hdim⟩ := eq_ineq_and_dim_bounds hA hne b hn hsB hsAB hBₙ_sep hBₙ_deg hBₙ_eq
    set m : ℕ := t - c
    have hsum_split : (numDistinctIrredFactors K B n : ℝ) ≤
        ((c : ℝ) * (p : ℝ) + 2) * (p : ℝ) ^ ((d * n : ℤ) - t) := by
      set g : ℕ → ℝ := fun j ↦ (p : ℝ) ^ ((kerExtDim hA n (M * p ^ j) : ℤ) - j)
      have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hpart1 : ∑ j ∈ Finset.range (m + 1), g j ≤ 2 * (p : ℝ) ^ ((d * n : ℤ) - t) := by
        have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (m + 1)) ↦ by
          have hm_j : 1 ≤ M * p ^ j := Nat.mul_pos hM (pow_pos hp.pos j)
          have hdim_j := (natCard_kerExtSubgroup hA n hm_j).2 R hKR
          have hle_z : (kerExtDim hA n (M * p ^ j) : ℤ) - j ≤ ((R * M * p ^ j : ℕ) : ℤ) := by
            push_cast; linarith [show kerExtDim hA n (M * p ^ j) ≤ R * M * p ^ j by
              simpa [mul_assoc] using hdim_j]
          exact (zpow_le_zpow_right₀ hp_ge1 hle_z).trans_eq (zpow_natCast (p : ℝ) _)
        have hle_m : R * M * p ^ m + t ≤ d * n :=
          Nat.add_le_of_le_sub ((by omega : t ≤ n).trans (Nat.le_mul_of_pos_left n hd)) hRM_exp
        have hpow_le : (p : ℝ) ^ (R * M * p ^ m) ≤ (p : ℝ) ^ ((d * n : ℤ) - t) := by
          rw [← zpow_natCast (p : ℝ) (R * M * p ^ m)]
          exact zpow_le_zpow_right₀ hp_ge1
            (by have h1 := Int.ofNat_le.mpr hle_m; push_cast at h1 ⊢; linarith)
        linarith [sum_pow_mul_char_pow_le hp.two_le (Nat.mul_pos hR hM) m]
      have hpart2 : ∑ j ∈ Finset.range c, g (m + 1 + j) ≤
          (c : ℝ) * (p : ℝ) * (p : ℝ) ^ ((d * n : ℤ) - t) := by
        have hsum2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range c) ↦ by
          have hz := zpow_le_zpow_right₀ hp_ge1
            (hdim (m + 1 + j) (by have := Finset.mem_range.mp hj; omega))
          rwa [zpow_add₀ hp_pos.ne', zpow_one, mul_comm _ (p : ℝ)] at hz
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum2; linarith
      rw [show t + 1 = (m + 1) + c by omega, Finset.sum_range_add] at hineq
      change (numDistinctIrredFactors K B n : ℝ) ≤
        (∑ j ∈ Finset.range (m + 1), g j) + ∑ j ∈ Finset.range c, g (m + 1 + j) at hineq
      linarith
    have hN_pos : (0 : ℝ) < numDistinctIrredFactors K B n :=
      Nat.cast_pos.mpr (numDistinctIrredFactors_pos hBdeg n)
    have hpt_eq : (p : ℝ) ^ (d * n) / (p : ℝ) ^ ((d * n : ℤ) - t) = (p : ℝ) ^ t := by
      rw [← zpow_natCast (p : ℝ) (d * n), ← zpow_sub₀ hp_pos.ne',
        show ((d * n : ℕ) : ℤ) - ((d : ℤ) * n - t) = (t : ℤ) by push_cast; ring, zpow_natCast]
    have havg_ge_pow : (p : ℝ) ^ t / ((c : ℝ) * (p : ℝ) + 2) ≤ avgIrredFactorDeg K B n := by
      rw [avgIrredFactorDeg_eq_of_separable_pow (Nat.one_le_pow _ _ hp.pos) hBₙ_sep hBₙ_eq,
        hBₙ_deg, Nat.cast_pow, ← hpt_eq, div_div, mul_comm _ ((c : ℝ) * (p : ℝ) + 2)]
      exact div_le_div_of_nonneg_left (pow_nonneg hp_pos.le _) hN_pos hsum_split
    refine (min_le_left α₁ α₂).trans ((le_div_iff₀ hn_pos).mpr (le_trans ?_ havg_ge_pow))
    rw [le_div_iff₀ (by positivity)]
    exact (show α₁ * n * ((c : ℝ) * (p : ℝ) + 2) = c₀ * n / M by
      dsimp only [α₁]; field_simp [hM_pos.ne']).trans_le
      ((div_le_div_of_nonneg_right hlow_n hM_pos.le).trans_eq (by field_simp [hM_pos.ne']))
  · exact (min_le_right α₁ α₂).trans ((div_le_div_of_nonneg_left zero_le_one
      (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.le_of_not_ge hn_big))).trans
      (div_le_div_of_nonneg_right (one_le_avgIrredFactorDeg hBdeg n) (Nat.cast_nonneg n)))

/-- For non-exceptional additive $A \in K[X]$ over a finite field $K$ and $b \in K$, setting
$B = A + C\,b$, there exist real constants $\alpha, \beta > 0$ such that
$\rho_B(n) / n \in [\alpha, \beta]$ for every $n \ge 1$. -/
theorem theorem_main2 {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ n : ℕ, 1 ≤ n → avgIrredFactorDeg K (A + C b) n / n ∈ Set.Icc α β := by
  obtain ⟨α, hα, hlo⟩ := avgIrredFactorDeg_div_ge_of_not_exceptional hA hne b
  obtain ⟨β, hβ, hhi⟩ := avgIrredFactorDeg_div_le_of_not_exceptional hA hne b
  exact ⟨α, β, hα, hβ, fun n hn ↦ ⟨hlo n hn, hhi n hn⟩⟩

end MainTheorem2

end Papers.arxiv_2502_19141
