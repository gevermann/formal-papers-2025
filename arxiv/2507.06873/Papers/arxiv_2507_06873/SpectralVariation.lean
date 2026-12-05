module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan L. Merzel, Ján Mináč, Tung T.
   Nguyen, Nguyễn Duy Tân, "On divisibility relation graphs", arXiv:2507.06873,
   https://arxiv.org/abs/2507.06873v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Papers.arxiv_2507_06873.Basic
public import Papers.arxiv_2507_06873.CharpolyVariation
public import Papers.arxiv_2507_06873.ZeroUpDownSpace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Special Eigenvalues and Nullity Lower Bounds for Divisibility Relation Graphs

This file formalizes Section 3.2 of *On divisibility relation graphs* (`arXiv:2507.06873v1`)
under standard Lean axioms, building on the characteristic polynomial variation theorems in
`Papers.arxiv_2507_06873.CharpolyVariation` and the hypercube zero up/down filtration
$V_m \subseteq \mathbb{C}^{\{0, 1\}^{2m}}$ in `Papers.arxiv_2507_06873.ZeroUpDownSpace`.

Specifically, we prove:
* special eigenvalue $-2$ via the truncated Möbius eigenvector `moebiusEigenvector` when
  $\mu(n) = -1$ and $\Omega(n) \ge 2$, together with the prime counterexample $n = p$;
* special eigenvalue $-1$ for graphs containing a clique module of size at least $2$, with the
  $|X| = 1$ counterexample $K_1 \nabla \overline{K_2} \cong P_3$ and the sharp characterization
  that $-1$ is an eigenvalue of $D_n$ ($n \ge 1$) if and only if $n \ge 2$;
* special eigenvalues $1$ when $\mu(n) = -1$ and $0$ when $\mu(n) = 1$;
* the nullity lower bound $\dim_{\mathbb{C}} V_m \le \dim_{\mathbb{C}} \ker(A_{D_n})$ for
  squarefree integers $n$ with $\omega(n) = 2m$.

## Main declarations

* `moebiusEigenvector`, `moebiusEigenvector_prime_counterexample`,
  `not_hasGraphEigenvalue_neg_two_divisibilityGraph_two`,
  `hasGraphEigenvalue_neg_two_of_moebius_eq_neg_one`
* `pow_X_add_one_dvd_charpoly_of_isClique_isModule`,
  `hasGraphEigenvalue_neg_one_of_isClique_isModule`, `clique_isModule_card_one_counterexample`,
  `not_hasGraphEigenvalue_neg_one_divisibilityGraph_one`,
  `hasGraphEigenvalue_neg_one_divisibilityGraph`, `hasGraphEigenvalue_neg_one_divisibilityGraph_iff`
* `hasGraphEigenvalue_one_of_moebius_eq_neg_one`, `hasGraphEigenvalue_zero_of_moebius_eq_one`
* `finrank_zeroUpDownSpace_le_nullity_divisibilityGraph`

## Source correspondence

* Section 3.2, Proposition 3.7, Lemma 3.9, Corollary 3.10, Propositions 3.11–3.12, and
  Corollary 3.15 (`arxiv_version.tex`, lines 1152–1301).

## Formalization notes

* Proposition 3.7 (`arXiv:2507.06873v1`, lines 1171–1182) omits $\Omega(n) \ge 2$ from Theorem 1.2
  (4) (`line 293`): for prime $n = p$, $\mu(p) = -1$ holds, yet $v = 0$ and $-2$ is not an
  eigenvalue of $D_p \cong K_2$ (`moebiusEigenvector_prime_counterexample`).
* Lemma 3.9 (`arXiv:2507.06873v1`, lines 1212–1214) omits $|X| \ge 2$: for $|X| = 1$ on
  $G = K_1 \nabla \overline{K_2} \cong P_3$, $-1$ is not an eigenvalue
  (`clique_isModule_card_one_counterexample`). Likewise Theorem 1.2 (3) (`line 292`) requires
  $n \ge 2$ as in Corollary 3.10 (`line 1224`)
  (`not_hasGraphEigenvalue_neg_one_divisibilityGraph_one`).
-/

public section

namespace Papers.arxiv_2507_06873

open Finset BigOperators
open scoped Matrix Polynomial Papers.arxiv_2507_06873

/-! ### 1. Special eigenvalue $-2$ and the truncated Möbius eigenvector (Section 3.2.1) -/

section EigenvalueNegTwo

/-- Truncated Möbius vector on `n.divisors`, equal to `0` at `1` and `n` and $\mu(d)$ elsewhere. -/
@[expose] def moebiusEigenvector (n : ℕ) (d : n.divisors) : ℝ :=
  if (d : ℕ) = 1 ∨ (d : ℕ) = n then 0 else (ArithmeticFunction.moebius (d : ℕ) : ℝ)

/-- Explicit definition of `moebiusEigenvector`. -/
theorem moebiusEigenvector_def (n : ℕ) :
    moebiusEigenvector n = fun d : n.divisors ↦
      if (d : ℕ) = 1 ∨ (d : ℕ) = n then 0 else (ArithmeticFunction.moebius (d : ℕ) : ℝ) := rfl

@[simp, grind =]
theorem moebiusEigenvector_apply (n : ℕ) (d : n.divisors) :
    moebiusEigenvector n d =
      if (d : ℕ) = 1 ∨ (d : ℕ) = n then 0 else (ArithmeticFunction.moebius (d : ℕ) : ℝ) := rfl

private theorem prime_divisors_eq_or {p : ℕ} (hp : p.Prime) (x : p.divisors) :
    x = ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩ ∨
      x = ⟨p, Nat.mem_divisors_self p hp.ne_zero⟩ :=
  (by simpa [hp.divisors] using x.2 : (x : ℕ) = 1 ∨ (x : ℕ) = p).imp Subtype.ext Subtype.ext

private theorem sum_neighborFinset_divisibilityGraph_prime {p : ℕ} (hp : p.Prime)
    (v : p.divisors → ℝ) :
    (∑ x ∈ (divisibilityGraph p).neighborFinset ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩, v x =
        v ⟨p, Nat.mem_divisors_self p hp.ne_zero⟩) ∧
      (∑ x ∈ (divisibilityGraph p).neighborFinset ⟨p, Nat.mem_divisors_self p hp.ne_zero⟩, v x =
        v ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩) := by
  let d₁ : p.divisors := ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩
  let dp : p.divisors := ⟨p, Nat.mem_divisors_self p hp.ne_zero⟩
  have hne : d₁ ≠ dp := fun h ↦ hp.ne_one.symm (congr_arg Subtype.val h)
  have hn1 : (divisibilityGraph p).neighborFinset d₁ = {dp} := by
    ext x; rcases prime_divisors_eq_or hp x with rfl | rfl
    · simp [d₁, hne]
    · simp [SimpleGraph.mem_neighborFinset, divisibilityGraph_adj, d₁, dp, hp.ne_one.symm]
  have hnp : (divisibilityGraph p).neighborFinset dp = {d₁} := by
    ext x; rcases prime_divisors_eq_or hp x with rfl | rfl
    · simp [SimpleGraph.mem_neighborFinset, divisibilityGraph_adj, d₁, dp, hp.ne_one]
    · simp [dp, hne.symm]
  exact ⟨by simp [d₁, dp, hn1], by simp [d₁, dp, hnp]⟩

/-- Boundary counterexample at any prime `p`: `ArithmeticFunction.moebius p = -1`, yet
`moebiusEigenvector p = 0` and `-2` is not an eigenvalue of `divisibilityGraph p`. -/
theorem moebiusEigenvector_prime_counterexample {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.moebius p = -1 ∧
      moebiusEigenvector p = 0 ∧
      ¬ HasGraphEigenvalue (divisibilityGraph p) (-2) := by
  refine ⟨ArithmeticFunction.moebius_apply_prime hp, ?_, ?_⟩
  · ext d
    have hd : (d : ℕ) = 1 ∨ (d : ℕ) = p := by simpa [hp.divisors] using d.2
    simp [moebiusEigenvector_apply, hd]
  · rw [hasGraphEigenvalue_iff_exists_sum_neighborFinset]
    rintro ⟨v, hv0, hsum⟩
    let d₁ : p.divisors := ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩
    let dp : p.divisors := ⟨p, Nat.mem_divisors_self p hp.ne_zero⟩
    obtain ⟨hn1, hnp⟩ := sum_neighborFinset_divisibilityGraph_prime hp v
    have eq1 := hsum d₁; have eqp := hsum dp
    rw [hn1] at eq1; rw [hnp] at eqp
    have hv1 : v d₁ = 0 := by linarith
    have hvp : v dp = 0 := by linarith
    apply hv0; ext x
    rcases prime_divisors_eq_or hp x with rfl | rfl <;> simp [d₁, dp, hv1, hvp]

/-- Concrete prime specialization at `n = 2`: `ArithmeticFunction.moebius 2 = -1`, yet `-2` is not
an eigenvalue of `divisibilityGraph 2`. -/
theorem not_hasGraphEigenvalue_neg_two_divisibilityGraph_two :
    ArithmeticFunction.moebius 2 = -1 ∧
      moebiusEigenvector 2 = 0 ∧
      ¬ HasGraphEigenvalue (divisibilityGraph 2) (-2) :=
  moebiusEigenvector_prime_counterexample Nat.prime_two

private theorem sum_divisors_moebius_real (m : ℕ) :
    m ≠ 0 → (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  intro _
  have h1 : ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) m = (1 : ArithmeticFunction ℝ) m := by
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h1
  simpa using h1

private theorem sum_dvd_add_sum_multiple_eq {n : ℕ} (w : n.divisors → ℝ) (d : n.divisors) :
    (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (m : ℕ) ∣ (d : ℕ)), w m) +
        (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (d : ℕ) ∣ (m : ℕ)), w m) =
      (∑ m ∈ (divisibilityGraph n).neighborFinset d, w m) + 2 * w d := by
  have hwd : 2 * w d = ∑ m : n.divisors, if m = d then 2 * w d else 0 := by simp
  rw [Finset.sum_filter, Finset.sum_filter, SimpleGraph.neighborFinset_eq_filter,
    Finset.sum_filter, hwd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmd : m = d
  · subst hmd; simp; ring
  · have hne : (d : ℕ) ≠ (m : ℕ) := Subtype.coe_ne_coe.mpr (Ne.symm hmd)
    by_cases h1 : (m : ℕ) ∣ (d : ℕ)
    · have h2 : ¬ (d : ℕ) ∣ (m : ℕ) := fun hd ↦ hne (Nat.dvd_antisymm hd h1)
      simp [divisibilityGraph_adj, hmd, hne, h1, h2]
    · by_cases h2 : (d : ℕ) ∣ (m : ℕ) <;> simp [divisibilityGraph_adj, hmd, hne, h1, h2]

/-- Matrix-vector equation `(A_{D_n}) *ᵥ moebiusEigenvector n = (-2 : ℝ) • moebiusEigenvector n`
whenever `ArithmeticFunction.moebius n = -1`. -/
theorem mulVec_moebiusEigenvector {n : ℕ} (hμ : ArithmeticFunction.moebius n = -1) :
    ((divisibilityGraph n).adjMatrix ℝ) *ᵥ moebiusEigenvector n =
      (-2 : ℝ) • moebiusEigenvector n := by
  have hsq : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn1 : n ≠ 1 := fun h ↦ by rw [h, ArithmeticFunction.moebius_apply_one] at hμ; omega
  ext d; rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  suffices hzero :
      (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (m : ℕ) ∣ (d : ℕ)), moebiusEigenvector n m) +
      (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (d : ℕ) ∣ (m : ℕ)), moebiusEigenvector n m) =
        0 by
    have hrel := sum_dvd_add_sum_multiple_eq (moebiusEigenvector n) d; linarith
  have hd_dvd : (d : ℕ) ∣ n := Nat.dvd_of_mem_divisors d.2
  have hd_pos : 0 < (d : ℕ) := Nat.pos_of_mem_divisors d.2
  let f : ℕ → ℝ := fun k ↦
    (ArithmeticFunction.moebius k : ℝ) - (if k = 1 then 1 else 0) + (if k = n then 1 else 0)
  have hdecomp : ∀ m : n.divisors, moebiusEigenvector n m = f (m : ℕ) := fun m ↦ by
    by_cases hm1 : (m : ℕ) = 1
    · simp [moebiusEigenvector_apply, f, hm1, hn1.symm]
    · by_cases hmn : (m : ℕ) = n <;> simp [moebiusEigenvector_apply, f, hm1, hmn, hn1, hμ]
  have hlow_eq :
      (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (m : ℕ) ∣ (d : ℕ)), moebiusEigenvector n m) =
        ∑ k ∈ (d : ℕ).divisors, f k := by
    rw [Finset.sum_filter]; simp_rw [hdecomp]
    rw [Finset.sum_coe_sort n.divisors (fun k ↦ if k ∣ (d : ℕ) then f k else 0),
      ← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext k; simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h, hd_pos.ne'⟩, fun ⟨h, _⟩ ↦ ⟨⟨h.trans hd_dvd, hn0⟩, h⟩⟩) fun _ _ ↦ rfl
  have hsum_low : ∑ k ∈ (d : ℕ).divisors, f k =
      (if (d : ℕ) = 1 then (1 : ℝ) else 0) - 1 + (if (d : ℕ) = n then 1 else 0) := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_divisors_moebius_real (d : ℕ) hd_pos.ne', Finset.sum_ite_eq',
      ite_eq_left (Nat.one_mem_divisors.mpr hd_pos.ne')]
    have hiff : n ∈ (d : ℕ).divisors ↔ (d : ℕ) = n := by
      rw [Nat.mem_divisors]
      exact ⟨fun ⟨hnd, _⟩ ↦ Nat.dvd_antisymm hd_dvd hnd, fun heq ↦ ⟨by rw [heq], hd_pos.ne'⟩⟩
    simp [hiff]
  let q := n / (d : ℕ)
  have hmul_dq : (d : ℕ) * q = n := Nat.mul_div_cancel' hd_dvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hn0 (by rw [← hmul_dq, hq0, mul_zero])
  have hdtn_of_mem : ∀ {t : ℕ}, t ∈ q.divisors → (d : ℕ) * t ∣ n := fun ht ↦ by
    have hdtn := mul_dvd_mul_left (d : ℕ) (Nat.dvd_of_mem_divisors ht); rwa [hmul_dq] at hdtn
  have hhigh_eq :
      (∑ m ∈ Finset.univ.filter (fun m : n.divisors ↦ (d : ℕ) ∣ (m : ℕ)), moebiusEigenvector n m) =
        ∑ t ∈ q.divisors, f ((d : ℕ) * t) := by
    rw [Finset.sum_filter]; simp_rw [hdecomp]
    rw [Finset.sum_coe_sort n.divisors (fun k ↦ if (d : ℕ) ∣ k then f k else 0),
      ← Finset.sum_filter]
    have himg : ({k ∈ n.divisors | (d : ℕ) ∣ k} : Finset ℕ) = q.divisors.image ((d : ℕ) * ·) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      refine ⟨fun ⟨⟨hkn, _⟩, t, hkt⟩ ↦ ⟨t, ⟨?_, hq_pos.ne'⟩, hkt.symm⟩, ?_⟩
      · rw [← hmul_dq, hkt] at hkn; exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hkn
      · rintro ⟨t, ⟨htq, hq0⟩, rfl⟩
        exact ⟨⟨hdtn_of_mem (Nat.mem_divisors.mpr ⟨htq, hq0⟩), hn0⟩, dvd_mul_right _ _⟩
    rw [himg, Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h]
  have hsum_high : ∑ t ∈ q.divisors, f ((d : ℕ) * t) =
      -(if (d : ℕ) = n then (1 : ℝ) else 0) - (if (d : ℕ) = 1 then 1 else 0) + 1 := by
    have hmu_prod : (∑ t ∈ q.divisors, (ArithmeticFunction.moebius ((d : ℕ) * t) : ℝ)) =
        -(if (d : ℕ) = n then (1 : ℝ) else 0) := by
      have hcop_sum : (∑ t ∈ q.divisors, (ArithmeticFunction.moebius ((d : ℕ) * t) : ℝ)) =
          (ArithmeticFunction.moebius (d : ℕ) : ℝ) *
            ∑ t ∈ q.divisors, (ArithmeticFunction.moebius t : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hcop_dt : Nat.Coprime (d : ℕ) t :=
          Nat.coprime_of_squarefree_mul (hsq.squarefree_of_dvd (hdtn_of_mem ht))
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_dt, Int.cast_mul]
      have hq1_iff : q = 1 ↔ (d : ℕ) = n :=
        ⟨fun hq1 ↦ calc (d : ℕ) = (d : ℕ) * 1 := (mul_one _).symm
            _ = (d : ℕ) * q := by rw [hq1]
            _ = n := hmul_dq,
         fun hdn ↦ Nat.eq_of_mul_eq_mul_left hd_pos (by rw [hmul_dq, hdn, mul_one])⟩
      rw [hcop_sum, sum_divisors_moebius_real q hq_pos.ne']
      by_cases hdn : (d : ℕ) = n
      · simp [hdn, hq1_iff.mpr hdn, hμ]
      · have hq_ne1 : q ≠ 1 := fun h ↦ hdn (hq1_iff.mp h); simp [hdn, hq_ne1]
    have hc1 : (∑ t ∈ q.divisors, if (d : ℕ) * t = 1 then (1 : ℝ) else 0) =
        if (d : ℕ) = 1 then 1 else 0 := by
      by_cases hd1 : (d : ℕ) = 1
      · simp [hd1, Finset.sum_ite_eq', Nat.one_mem_divisors.mpr hq_pos.ne']
      · simp only [hd1, ↓reduceIte]; refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hne1 : (d : ℕ) * t ≠ 1 := fun h ↦ hd1 (Nat.eq_one_of_mul_eq_one_right h); simp [hne1]
    have hcn : (∑ t ∈ q.divisors, if (d : ℕ) * t = n then (1 : ℝ) else 0) = 1 := by
      have hiff : ∀ t : ℕ, (d : ℕ) * t = n ↔ t = q := fun t ↦
        ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hd_pos (h.trans hmul_dq.symm),
         fun h ↦ by rw [h, hmul_dq]⟩
      simp_rw [hiff]; rw [Finset.sum_ite_eq', ite_eq_left (Nat.mem_divisors_self q hq_pos.ne')]
    simp only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmu_prod, hc1, hcn]
  rw [hlow_eq, hsum_low, hhigh_eq, hsum_high]; ring

/-- When `ArithmeticFunction.moebius n = -1` and `2 ≤ ArithmeticFunction.cardFactors n`, the
truncated Möbius vector `moebiusEigenvector n` is nonzero. -/
theorem moebiusEigenvector_ne_zero {n : ℕ} (hμ : ArithmeticFunction.moebius n = -1)
    (hΩ : 2 ≤ ArithmeticFunction.cardFactors n) : moebiusEigenvector n ≠ 0 := by
  have hsq : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn1 : n ≠ 1 := fun h ↦ by rw [h, ArithmeticFunction.moebius_apply_one] at hμ; omega
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hpn_ne : n.minFac ≠ n := fun hpeq ↦ by
    rw [← hpeq, ArithmeticFunction.cardFactors_apply_prime hp] at hΩ; omega
  intro hzero
  have hval := congr_fun hzero ⟨n.minFac, Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n, hn0⟩⟩
  simp [moebiusEigenvector_apply, hp.ne_one, hpn_ne,
    ArithmeticFunction.moebius_apply_prime hp] at hval

/-- Repaired eigenvalue-`(-2)` theorem: if `ArithmeticFunction.moebius n = -1` and
`2 ≤ ArithmeticFunction.cardFactors n`, then `-2` is an eigenvalue of `divisibilityGraph n`. -/
theorem hasGraphEigenvalue_neg_two_of_moebius_eq_neg_one {n : ℕ}
    (hμ : ArithmeticFunction.moebius n = -1) (hΩ : 2 ≤ ArithmeticFunction.cardFactors n) :
    HasGraphEigenvalue (divisibilityGraph n) (-2) :=
  (hasGraphEigenvalue_iff_exists_mulVec _ _).mpr
    ⟨moebiusEigenvector n, moebiusEigenvector_ne_zero hμ hΩ, mulVec_moebiusEigenvector hμ⟩

end EigenvalueNegTwo

/-! ### 2. Special eigenvalue $-1$, clique modules, and $D_n$ for $n \ge 2$ (Section 3.2.2) -/

section EigenvalueNegOne

private theorem connected_of_forall_reachable {V : Type*} {G : SimpleGraph V} (u₀ : V)
    (h : ∀ y : V, G.Reachable u₀ y) : G.Connected :=
  { preconnected := fun x y ↦ (h x).symm.trans (h y), nonempty := ⟨u₀⟩ }

/-- Polynomial-divisibility form of the clique-module eigenvalue lemma over any commutative ring
`R`: if `K : Finset V` is both a clique and a module (`SimpleGraph.IsModule`) of `G`, then
`(X + 1) ^ (K.card - 1)` divides `(G.adjMatrix R).charpoly`. -/
theorem pow_X_add_one_dvd_charpoly_of_isClique_isModule (R : Type*) [CommRing R] {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hclique : G.IsClique (K : Set V)) (hmod : G.IsModule (K : Set V)) :
    (Polynomial.X + 1) ^ (K.card - 1) ∣ (G.adjMatrix R).charpoly := by
  by_cases hcard : K.card ≤ 1
  · rw [show K.card - 1 = 0 by omega, pow_zero]; exact one_dvd _
  · obtain ⟨x₀, hx₀⟩ : K.Nonempty := Finset.card_pos.mp (by omega)
    let S := K.erase x₀; let U := {x : V // x ∈ S}
    let e : U ⊕ {x : V // x ∉ S} ≃ V := Equiv.sumCompl (fun x ↦ x ∈ S)
    let M : Matrix U U R := Matrix.diagonal fun _ ↦ (-1 : R)
    let E : Matrix V U R := Matrix.of fun v u ↦ if v = u.1 then 1 else if v = x₀ then -1 else 0
    have hinter : G.adjMatrix R * E = E * M := by
      ext v u
      have hu_mem : u.1 ∈ K := Finset.mem_of_mem_erase u.2
      have hu_ne : u.1 ≠ x₀ := Finset.ne_of_mem_erase u.2
      have hlhs : (G.adjMatrix R * E) v u =
          (if G.Adj v u.1 then (1 : R) else 0) - (if G.Adj v x₀ then (1 : R) else 0) := by
        rw [Matrix.mul_apply]
        have hsplit : (∑ w : V, G.adjMatrix R v w * E w u) =
            (∑ w : V, if w = u.1 then (if G.Adj v w then (1 : R) else 0) else 0) -
            (∑ w : V, if w = x₀ then (if G.Adj v w then (1 : R) else 0) else 0) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hwu : w = u.1
          · subst hwu; simp [E, hu_ne]
          · by_cases hw0 : w = x₀
            · subst hw0; simp [E, hwu]
            · simp [E, hwu, hw0]
        rw [hsplit, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
      rw [hlhs, show (E * M) v u = -E v u by simp [M, Matrix.mul_diagonal]]
      by_cases hvu : v = u.1
      · rw [hvu]; simp [E, hclique hu_mem hx₀ hu_ne]
      · by_cases hv0 : v = x₀
        · rw [hv0]; simp [E, hu_ne.symm, hclique hx₀ hu_mem hu_ne.symm]
        · by_cases hvK : v ∈ K
          · simp [E, hvu, hv0, hclique hvK hu_mem hvu, hclique hvK hx₀ hv0]
          · simp [E, hvu, hv0, hmod.adj_iff hvK hu_mem hx₀]
    have h1 : (Matrix.of fun u₁ u₂ ↦ E (e (.inl u₁)) u₂) = (1 : Matrix U U R) := by
      ext u₁ u₂
      have hu1_ne : u₁.1 ≠ x₀ := Finset.ne_of_mem_erase u₁.2
      change (if u₁.1 = u₂.1 then (1 : R) else if u₁.1 = x₀ then -1 else 0) =
        if u₁ = u₂ then 1 else 0
      simp only [Subtype.coe_inj]
      by_cases h12 : u₁ = u₂
      · subst h12; simp
      · simp [h12, hu1_ne]
    have hdvd := charpoly_dvd_of_intertwining e hinter (by rw [h1, Matrix.mul_one])
    have hM_char : M.charpoly = (Polynomial.X + 1) ^ (K.card - 1) := by
      rw [Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_erase_of_mem hx₀]
      simp [sub_neg_eq_add]
    rwa [hM_char] at hdvd

/-- Repaired clique-module eigenvalue lemma (`2 ≤ K.card`): for any clique module `K` of a finite
graph `G` with `2 ≤ K.card` (without needing `G.Connected` or `G.IsModule (K : Set V)ᶜ`), `-1` is
an eigenvalue of `G` with root multiplicity at least `K.card - 1` in `(G.adjMatrix ℝ).charpoly`. -/
theorem hasGraphEigenvalue_neg_one_of_isClique_isModule {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V}
    (hclique : G.IsClique (K : Set V)) (hK : G.IsModule (K : Set V)) (hcard : 2 ≤ K.card) :
    HasGraphEigenvalue G (-1) ∧
      K.card - 1 ≤ ((G.adjMatrix ℝ).charpoly).rootMultiplicity (-1) := by
  have hdvd : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (K.card - 1) ∣ (G.adjMatrix ℝ).charpoly := by
    simpa [sub_neg_eq_add] using pow_X_add_one_dvd_charpoly_of_isClique_isModule ℝ G K hclique hK
  have hne0 : (G.adjMatrix ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hmult : K.card - 1 ≤ ((G.adjMatrix ℝ).charpoly).rootMultiplicity (-1) :=
    (Polynomial.le_rootMultiplicity_iff hne0).mpr hdvd
  have hpos : 1 ≤ K.card - 1 := by omega
  have hdvd1 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ∣ (G.adjMatrix ℝ).charpoly := by
    simpa using (pow_dvd_pow (Polynomial.X - Polynomial.C (-1 : ℝ)) hpos).trans hdvd
  exact ⟨(hasGraphEigenvalue_iff_isRoot_charpoly G (-1)).mpr (Polynomial.dvd_iff_isRoot.mp hdvd1),
    hmult⟩

/-- Counterexample when `K.card = 1`: on $G = K_1 \nabla \overline{K_2} \cong P_3$, `K = {.inl 0}`
is a clique with `K` and `Kᶜ` modules, yet `-1` is not an eigenvalue of `G`. -/
theorem clique_isModule_card_one_counterexample :
    let G : SimpleGraph (Fin 1 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))
    let K : Finset (Fin 1 ⊕ Fin 2) := {.inl 0}
    G.Connected ∧ G.IsClique (K : Set (Fin 1 ⊕ Fin 2)) ∧
      G.IsModule (K : Set (Fin 1 ⊕ Fin 2)) ∧ G.IsModule (K : Set (Fin 1 ⊕ Fin 2))ᶜ ∧
      K.card = 1 ∧ ¬ HasGraphEigenvalue G (-1) := by
  let G : SimpleGraph (Fin 1 ⊕ Fin 2) := (⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))
  let K : Finset (Fin 1 ⊕ Fin 2) := {.inl 0}
  have hKset : (K : Set (Fin 1 ⊕ Fin 2)) = Set.range Sum.inl := by
    ext (a | b); · fin_cases a; simp [K]
    · simp [K]
  have hKcset : (K : Set (Fin 1 ⊕ Fin 2))ᶜ = Set.range Sum.inr := by
    ext (a | b); · fin_cases a; simp [K]
    · simp [K]
  refine ⟨connected_of_forall_reachable (Sum.inl 0) fun y ↦ ?_, by simp,
    hKset ▸ SimpleGraph.isModule_join_range_inl _ _,
    hKcset ▸ SimpleGraph.isModule_join_range_inr _ _, rfl, ?_⟩
  · rcases y with a | b
    · fin_cases a; exact SimpleGraph.Reachable.refl (Sum.inl 0)
    · exact SimpleGraph.Adj.reachable (SimpleGraph.join_adj_inl_inr 0 b)
  · rw [hasGraphEigenvalue_iff_exists_sum_neighborFinset]; rintro ⟨v, hv0, hsum⟩
    have hn_r : ∀ b : Fin 2, G.neighborFinset (.inr b) = {.inl 0} := fun b ↦ by
      ext (a | c); · fin_cases a; simp [G, SimpleGraph.mem_neighborFinset]
      · simp [G, SimpleGraph.mem_neighborFinset]
    have hn_l0 : G.neighborFinset (.inl 0) = {.inr 0, .inr 1} := by
      ext (a | c); · fin_cases a; simp [G, SimpleGraph.mem_neighborFinset]
      · fin_cases c <;> simp [G, SimpleGraph.mem_neighborFinset]
    have e0 := hsum (.inr 0); have e1 := hsum (.inr 1); have el := hsum (.inl 0)
    rw [hn_r 0, Finset.sum_singleton] at e0; rw [hn_r 1, Finset.sum_singleton] at e1
    rw [hn_l0, Finset.sum_pair (by decide)] at el
    have hvl : v (.inl 0) = 0 := by linarith
    have hvr0 : v (.inr 0) = 0 := by linarith
    have hvr1 : v (.inr 1) = 0 := by linarith
    apply hv0; ext (a | b)
    · rw [Fin.eq_zero a]; exact hvl
    · fin_cases b; exacts [hvr0, hvr1]

private theorem neighborFinset_divisibilityGraph_one (x : (1 : ℕ).divisors) :
    (divisibilityGraph 1).neighborFinset x = ∅ := by
  ext y
  have hx : (x : ℕ) = 1 := by simpa using x.2
  have hy : (y : ℕ) = 1 := by simpa using y.2
  simp [SimpleGraph.mem_neighborFinset, divisibilityGraph_adj, hx, hy]

/-- Boundary counterexample at `n = 1`: `0 < 1`, yet `-1` is not an eigenvalue of `D₁`. -/
theorem not_hasGraphEigenvalue_neg_one_divisibilityGraph_one :
    0 < 1 ∧ ¬ HasGraphEigenvalue (divisibilityGraph 1) (-1) := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  rw [hasGraphEigenvalue_iff_exists_sum_neighborFinset]; rintro ⟨v, hv0, hsum⟩
  apply hv0; ext x; have heq := hsum x
  rw [neighborFinset_divisibilityGraph_one x, Finset.sum_empty] at heq
  rw [Pi.zero_apply]; linarith

/-- For every integer `n ≥ 2`, `-1` is an eigenvalue of `divisibilityGraph n`. -/
theorem hasGraphEigenvalue_neg_one_divisibilityGraph {n : ℕ} (hn : 2 ≤ n) :
    HasGraphEigenvalue (divisibilityGraph n) (-1) := by
  have hn0 : n ≠ 0 := by omega
  let d₁ : n.divisors := ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  let dn : n.divisors := ⟨n, Nat.mem_divisors_self n hn0⟩
  let K : Finset n.divisors := {d₁, dn}
  have hne : d₁ ≠ dn := fun h ↦ by have hv : (1 : ℕ) = n := congr_arg Subtype.val h; omega
  have hclique : (divisibilityGraph n).IsClique (K : Set n.divisors) := by
    rintro a ha b hb hab
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact divisibilityGraph_adj_iff_ne.mpr ⟨hne, Or.inl (one_dvd _)⟩
    · exact divisibilityGraph_adj_iff_ne.mpr ⟨hne.symm, Or.inr (one_dvd _)⟩
    · exact (hab rfl).elim
  have hall_adj : ∀ x : n.divisors, x ∉ (K : Set n.divisors) →
      (divisibilityGraph n).Adj x d₁ ∧ (divisibilityGraph n).Adj x dn := fun x hx ↦
    ⟨divisibilityGraph_adj_iff_ne.mpr ⟨fun h ↦ hx (by simp [K, h]), Or.inr (one_dvd _)⟩,
     divisibilityGraph_adj_iff_ne.mpr
       ⟨fun h ↦ hx (by simp [K, h]), Or.inl (Nat.dvd_of_mem_divisors x.2)⟩⟩
  have hK : (divisibilityGraph n).IsModule (K : Set n.divisors) := by
    rw [SimpleGraph.isModule_iff]; intro x hx u v hu hv; have hadj := hall_adj x hx
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Iff.rfl
    · exact iff_of_true hadj.1 hadj.2
    · exact iff_of_true hadj.2 hadj.1
    · exact Iff.rfl
  exact (hasGraphEigenvalue_neg_one_of_isClique_isModule hclique hK
    (by rw [Finset.card_pair hne])).1

/-- Sharp threshold for `-1` on `divisibilityGraph n` (`0 < n`):
`HasGraphEigenvalue (divisibilityGraph n) (-1) ↔ 2 ≤ n`. -/
theorem hasGraphEigenvalue_neg_one_divisibilityGraph_iff {n : ℕ} (hn : 0 < n) :
    HasGraphEigenvalue (divisibilityGraph n) (-1) ↔ 2 ≤ n := by
  refine ⟨fun h ↦ ?_, hasGraphEigenvalue_neg_one_divisibilityGraph⟩
  by_contra hlt; have hn1 : n = 1 := by omega
  subst hn1; exact not_hasGraphEigenvalue_neg_one_divisibilityGraph_one.2 h

end EigenvalueNegOne

/-! ### 3. Special eigenvalues $1$ and $0$ for squarefree integers (Section 3.2.3) -/

section EigenvaluesOneAndZero

private theorem peel_two_primes_of_squarefree {n : ℕ} (hsq : Squarefree n) (hn : 1 < n)
    (hm_ne_one : n / n.minFac ≠ 1) :
    ∃ k q p : ℕ, p.Prime ∧ q.Prime ∧ q ≠ p ∧ Nat.Coprime k (q * p) ∧
      k < n ∧ n = k * q * p ∧ ArithmeticFunction.moebius k = ArithmeticFunction.moebius n := by
  let p := n.minFac; have hp : p.Prime := Nat.minFac_prime hn.ne'; let m := n / p
  have hmp : m * p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hm0 : m ≠ 0 := fun h ↦ by rw [h, zero_mul] at hmp; omega
  have hsq_m : Squarefree m := hsq.squarefree_of_dvd ⟨p, hmp.symm⟩
  have hnot_pm : ¬ p ∣ m := fun ⟨t, ht⟩ ↦
    hp.ne_one (Nat.isUnit_iff.mp (hsq p ⟨t, by rw [← hmp, ht]; ring⟩))
  let q := m.minFac; have hq : q.Prime := Nat.minFac_prime hm_ne_one
  have hqm : q ∣ m := Nat.minFac_dvd m; let k := m / q
  have hkq : k * q = m := Nat.div_mul_cancel hqm
  have hnot_qk : ¬ q ∣ k := fun ⟨t, ht⟩ ↦
    hq.ne_one (Nat.isUnit_iff.mp (hsq_m q ⟨t, by rw [← hkq, ht]; ring⟩))
  have hcop_kq : Nat.Coprime k q := (hq.coprime_iff_not_dvd.mpr hnot_qk).symm
  have hnot_pk : ¬ p ∣ k := fun hdvd ↦ hnot_pm (hdvd.trans ⟨q, by rw [← hkq, mul_comm]⟩)
  have hcop_mp : Nat.Coprime (k * q) p := hkq.symm ▸ (hp.coprime_iff_not_dvd.mpr hnot_pm).symm
  have hlt : k < n := (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hq.one_lt).trans
    (Nat.div_lt_self (by omega) hp.one_lt)
  have hn_eq : n = k * q * p := by rw [hkq, hmp]
  have hmu : ArithmeticFunction.moebius k = ArithmeticFunction.moebius n := by
    rw [hn_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_kq,
      ArithmeticFunction.moebius_apply_prime hq, ArithmeticFunction.moebius_apply_prime hp]; ring
  exact ⟨k, q, p, hp, hq, fun h ↦ hnot_pm (h ▸ hqm),
    Nat.coprime_mul_iff_right.mpr ⟨hcop_kq, (hp.coprime_iff_not_dvd.mpr hnot_pk).symm⟩,
    hlt, hn_eq, hmu⟩

/-- If `ArithmeticFunction.moebius n = -1`, then `1` is an eigenvalue of `divisibilityGraph n`. -/
theorem hasGraphEigenvalue_one_of_moebius_eq_neg_one {n : ℕ}
    (hμ : ArithmeticFunction.moebius n = -1) : HasGraphEigenvalue (divisibilityGraph n) 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsq : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)
    have hn0 : n ≠ 0 := hsq.ne_zero
    have hn1 : 1 < n := by
      have hne1 : n ≠ 1 := fun h ↦ by rw [h, ArithmeticFunction.moebius_apply_one] at hμ; omega
      omega
    by_cases hm1 : n / n.minFac = 1
    · have hp : n.Prime := by
        have hmin : n.minFac.Prime := Nat.minFac_prime hn1.ne'
        have hmul : (n / n.minFac) * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
        rw [hm1, one_mul] at hmul; exact hmul ▸ hmin
      rw [hasGraphEigenvalue_iff_exists_sum_neighborFinset]
      refine ⟨fun _ ↦ 1, fun h0 ↦ ?_, fun x ↦ ?_⟩
      · have hv := congr_fun h0 ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero⟩; norm_num at hv
      · obtain ⟨hn_1, hn_p⟩ := sum_neighborFinset_divisibilityGraph_prime hp (fun _ ↦ 1)
        rcases prime_divisors_eq_or hp x with rfl | rfl <;> [simpa using hn_1; simpa using hn_p]
    · obtain ⟨k, q, p, hp, hq, hqp, hcop, hlt, hn_eq, hmu_eq⟩ :=
        peel_two_primes_of_squarefree hsq hn1 hm1
      have hdvd := divisibilityCharpoly_dvd_mul_primes ℝ hq hp hqp hcop; rw [← hn_eq] at hdvd
      exact hasGraphEigenvalue_of_charpoly_dvd hdvd (ih k hlt (hmu_eq.trans hμ))

/-- If `ArithmeticFunction.moebius n = 1`, then `0` is an eigenvalue of `divisibilityGraph n`. -/
theorem hasGraphEigenvalue_zero_of_moebius_eq_one {n : ℕ}
    (hμ : ArithmeticFunction.moebius n = 1) : HasGraphEigenvalue (divisibilityGraph n) 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsq : Squarefree n := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)
    have hn0 : n ≠ 0 := hsq.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; rw [hasGraphEigenvalue_iff_exists_sum_neighborFinset]
      refine ⟨fun _ ↦ 1, fun h0 ↦ ?_, fun x ↦ by simp [neighborFinset_divisibilityGraph_one x]⟩
      have hv := congr_fun h0 ⟨1, by decide⟩; norm_num at hv
    · have h1lt : 1 < n := by omega
      have hm_ne_one : n / n.minFac ≠ 1 := fun hm1 ↦ by
        have hmin : n.minFac.Prime := Nat.minFac_prime h1lt.ne'
        have hmul : (n / n.minFac) * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
        rw [hm1, one_mul] at hmul
        rw [ArithmeticFunction.moebius_apply_prime (hmul ▸ hmin)] at hμ; omega
      obtain ⟨k, q, p, hp, hq, hqp, hcop, hlt, hn_eq, hmu_eq⟩ :=
        peel_two_primes_of_squarefree hsq h1lt hm_ne_one
      have hdvd := divisibilityCharpoly_dvd_mul_primes ℝ hq hp hqp hcop; rw [← hn_eq] at hdvd
      exact hasGraphEigenvalue_of_charpoly_dvd hdvd (ih k hlt (hmu_eq.trans hμ))

end EigenvaluesOneAndZero

/-! ### 4. Nullity lower bound for squarefree divisibility graphs (Section 3.2.4) -/

section ZeroUpDownNullityBridge

/-- For squarefree `0 < n` with `ArithmeticFunction.cardDistinctFactors n = 2 * m`,
`Module.finrank ℂ (zeroUpDownSpace m)` bounds from below the nullity of `divisibilityGraph n`. -/
theorem finrank_zeroUpDownSpace_le_nullity_divisibilityGraph {n m : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) (hω : ArithmeticFunction.cardDistinctFactors n = 2 * m) :
    Module.finrank ℂ (zeroUpDownSpace m) ≤
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ((divisibilityGraph n).adjMatrix ℂ))) := by
  have hlen : (factorizationType n).length = 2 * m := by rw [length_factorizationType, hω]
  have hall1 : ∀ i : Fin (factorizationType n).length, (factorizationType n).get i = 1 := fun i ↦ by
    let a := (factorizationType n).get i
    have hmem : a ∈ factorizationType n := List.get_mem _ _
    rw [factorizationType_def, List.mem_map] at hmem; rcases hmem with ⟨p, hp, hfac⟩
    rw [mem_canonicalPrimeFactors, Nat.mem_primeFactors] at hp
    exact hfac.symm.trans (Nat.factorization_eq_one_of_squarefree hsq hp.1 hp.2.1)
  let ePoset : ((i : Fin (factorizationType n).length) → Fin ((factorizationType n).get i + 1)) ≃o
      (Fin (2 * m) → Fin 2) :=
    { toEquiv :=
        { toFun := fun f j ↦ Fin.cast (by rw [hall1 (j.cast hlen.symm)]) (f (j.cast hlen.symm))
          invFun := fun g i ↦ Fin.cast (by rw [hall1 i]) (g (i.cast hlen))
          left_inv := fun _ ↦ by funext i; ext; simp
          right_inv := fun _ ↦ by funext j; ext; simp }
      map_rel_iff' := fun {_ _} ↦ by
        simp only [Equiv.coe_fn_mk, Pi.le_def, Fin.le_def]
        exact ⟨fun h i ↦ by simpa using h (i.cast hlen),
          fun h j ↦ by simpa using h (j.cast hlen.symm)⟩ }
  let gIso : divisibilityGraph n ≃g Order.comparabilityGraph (Fin (2 * m) → Fin 2) :=
    (divisibilityGraphIsoCanonicalChainProd hn).trans (comparabilityGraphIsoOfOrderIso ePoset)
  let φ : ((Fin (2 * m) → Fin 2) → ℂ) ≃ₗ[ℂ] (n.divisors → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ gIso
  have hmap : ∀ f ∈ zeroUpDownSpace m,
      φ f ∈ LinearMap.ker (Matrix.toLin' ((divisibilityGraph n).adjMatrix ℂ)) := fun f hf ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]; ext d
    change (((divisibilityGraph n).adjMatrix ℂ) *ᵥ (f ∘ gIso)) d = 0
    rw [adjMatrix_mulVec_comp_iso gIso f d,
      adjMatrix_mulVec_eq_zero_of_mem_zeroUpDownSpace hf, Pi.zero_apply]
  let ψ : zeroUpDownSpace m →ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' ((divisibilityGraph n).adjMatrix ℂ)) :=
    { toFun := fun x ↦ ⟨φ x.1, hmap x.1 x.2⟩, map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  exact (LinearEquiv.ofInjective ψ fun _ _ hxy ↦
    Subtype.ext (φ.injective (congr_arg Subtype.val hxy))).finrank_eq.trans_le
    (Submodule.finrank_le _)

end ZeroUpDownNullityBridge

end Papers.arxiv_2507_06873

end
