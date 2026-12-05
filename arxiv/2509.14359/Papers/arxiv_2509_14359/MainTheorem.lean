module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.StepFiveProjection

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Characterization of $n$-Solvable Hermite Schemes with $\sum n_i \le 2n + 2$

This module proves the main theorem (`Theorem \ref{th:2n+2}`) of Hakopian and Khachatryan (*On the
extension of a class of Hermite multivariate interpolation problems*, `arXiv:2509.14359`) across
all ambient dimensions $k \ge 2$: for a bivariate $(\le)$-scheme $\mathcal{N}^2$ satisfying
$\sum_{i=1}^s n_i \le 2n + 2$, the Hermite interpolation problem $(\mathcal{N}, \mathcal{X})^k$ is
$n$-solvable if and only if both the $l/(n+1)$-condition and the $c/(2n+1)$-condition hold.

The proof follows Steps 1–4 of Section 2 in dimension $k = 2$ by strong induction on the degree $n$,
and completes Step 5 for all $k \ge 3$ via generic projection to $k = 3$ together with planar Horace
reduction:
* **Step 1 (`bivariate_2n2_base_two`)**: $n = 1$ is impossible and $n = 2$ reduces to the exact
  six-point scheme $\{1, 1, 1, 1, 1, 1; 2\}^2$.
* **Step 2 (`bivariate_2n2_step_max_line`)**: if some line $\alpha^0$ passes through $n + 1$
  points with multiplicity, subtracting $\Delta^{\alpha^0}_{\mathcal{X}}$ preserves the
  $(\le)$-scheme, $2(n-1)+2$, $l/n$, and $c/(2n-1)$ conditions, allowing induction and
  `Corollary \ref{cor:line+}`.
* **Step 3 (`bivariate_2n2_step_three_collinear`)**: otherwise $l/n$ holds; if some line $\alpha^0$
  passes through at least $3$ points of $\mathcal{X}$, subtracting $\Delta^{\alpha^0}_{\mathcal{X}}$
  reduces the multiplicity sum to $\le 2(n-1)+1$ (`Theorem \ref{th:2n+1}`), and extending by
  simple points off and on $\alpha^0$ yields $n$-correctness via `Proposition \ref{prop:line}`.
* **Step 4 (`bivariate_2n2_step_no_three_collinear`)**: if no three points of $\mathcal{X}$ are
  collinear, the conic $\beta^0$ through five points is irreducible, subtracting
  $\Delta^{\beta^0}_{\mathcal{X}}$ yields $\le 2(n-2)+1$ (`Theorem \ref{th:2n+1}`), and extending
  by simple points off and on $\beta^0$ yields $n$-correctness via `Proposition \ref{prop:conic}`.
* **Step 5 (`isNSolvable_three_of_sum_le_two_mul_add_two`, `isNSolvable_of_sum_le_two_mul_add_two`,
  `isNSolvable_iff_of_sum_le_two_mul_add_two`)**: reduces any $k \ge 3$ to $k = 3$ by generic linear
  projection (`exists_dim_three_reduction_of_ge_three`), splits $k = 3$ into coplanar configurations
  (`exists_coplanar_two_reduction`) and non-coplanar configurations solved by planar Horace
  reduction (`isNSolvable_three_of_not_coplanar`), proving the equivalence for all $k \ge 2$.

## Main declarations

* `Papers.arxiv_2509_14359.isNSolvable_two_of_sum_le_two_mul_add_two`: sufficient direction of
  `Theorem \ref{th:2n+2}` in dimension $k = 2$.
* `Papers.arxiv_2509_14359.isNSolvable_two_iff_of_sum_le_two_mul_add_two`: full characterization
  (`Theorem \ref{th:2n+2}` for $k = 2$) on any finite index set.
* `Papers.arxiv_2509_14359.isNSolvable_three_of_sum_le_two_mul_add_two`: sufficient direction of
  `Theorem \ref{th:2n+2}` in dimension $k = 3$.
* `Papers.arxiv_2509_14359.isNSolvable_of_sum_le_two_mul_add_two`: sufficient direction of
  `Theorem \ref{th:2n+2}` in all dimensions $k \ge 2$.
* `Papers.arxiv_2509_14359.isNSolvable_iff_of_sum_le_two_mul_add_two`: full characterization
  (`Theorem \ref{th:2n+2}`) for all dimensions $k \ge 2$ on any finite index set.
* `Papers.arxiv_2509_14359.witness_main_theorem_two`,
  `Papers.arxiv_2509_14359.witness_main_theorem_three`: positive non-vacuity witnesses for
  `Theorem \ref{th:2n+2}` ($n = 3$, multiplicities $(2, 2, 1, 1, 1, 1)$) in dimensions $k = 2, 3$.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\label{th:2n+2}` —
    `Papers.arxiv_2509_14359.isNSolvable_two_of_sum_le_two_mul_add_two`,
    `Papers.arxiv_2509_14359.isNSolvable_two_iff_of_sum_le_two_mul_add_two`,
    `Papers.arxiv_2509_14359.isNSolvable_three_of_sum_le_two_mul_add_two`,
    `Papers.arxiv_2509_14359.isNSolvable_of_sum_le_two_mul_add_two`,
    `Papers.arxiv_2509_14359.isNSolvable_iff_of_sum_le_two_mul_add_two`

## Formalization notes

In Step 5 (`2n+2_journal.2.tex:671-677`), the linear-projection step from $k = 3$ to $k = 2$ does
not preserve injectivity together with the $l/(n+1)$- and $c/(2n+1)$-conditions on six points placed
three each on two skew lines (`step_five_dim_three_skew_lines_obstruction` in
`StepFiveProjection.lean`). The $k = 3$ case of `Theorem \ref{th:2n+2}` holds nonetheless via
`exists_coplanar_two_reduction` and `isNSolvable_three_of_not_coplanar`, establishing
`Theorem \ref{th:2n+2}` for all $k \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section BivariateMainTheorem

private lemma mul_line_totalDegree_two {K : Type*} [Field K]
    (α₁ α₂ : MvPolynomial (Fin 2) K) (hα₁ : α₁.totalDegree = 1) (hα₂ : α₂.totalDegree = 1) :
    (α₁ * α₂).totalDegree = 2 := by
  have h1 : α₁ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₁; omega
  have h2 : α₂ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₂; omega
  rw [totalDegree_mul_of_isDomain h1 h2, hα₁, hα₂]

private lemma curveCount_mul_ge_of_disjoint {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin 2 → K)) (α₁ α₂ : MvPolynomial (Fin 2) K)
    (hdisj : ∀ i, eval (x i) α₁ = 0 → eval (x i) α₂ = 0 → False) :
    curveCount m x α₁ + curveCount m x α₂ ≤ curveCount m x (α₁ * α₂) := by
  classical
  rw [curveCount_def, curveCount_def, curveCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h1 : eval (x i) α₁ = 0 <;> by_cases h2 : eval (x i) α₂ = 0
  · exact absurd h2 (hdisj i h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma bivariate_2n2_scheme_bounds {s n : ℕ} {K : Type*} [Field K]
    (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hm : Antitone m)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2)
    (x : Fin s → (Fin 2 → K)) (hline : SatisfiesLineCond 2 n m x) :
    ∃ (hs0 : 0 < s) (hs1 : 1 < s),
      m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤ n + 1 ∧ 2 ≤ n ∧ m ⟨0, hs0⟩ ≤ n - 1 := by
  classical
  have hline' := (satisfiesLineCond_two_iff n m x).mp hline
  have hs2 : 2 ≤ s := by
    by_contra hlt2
    rcases eq_or_ne s 0 with rfl | hs_ne0
    · simp at hsum
    · have hs_eq : s = 1 := by omega
      have hs0 : 0 < s := by omega
      obtain ⟨α, hα, ha, _⟩ := exists_line_through_two (x ⟨0, hs0⟩) (x ⟨0, hs0⟩)
      have hcnt := hline' α hα
      rw [curveCount_def] at hcnt
      have huniv : (Finset.univ : Finset (Fin s)) = {⟨0, hs0⟩} := by
        ext i; simp [Fin.ext_iff]; omega
      have hsum_cnt : (∑ i : Fin s, if eval (x i) α = 0 then m i else 0) = m ⟨0, hs0⟩ := by
        simp [huniv, ha]
      have hsum_m : ∑ i : Fin s, m i = m ⟨0, hs0⟩ := by
        simp [huniv]
      omega
  have hs0 : 0 < s := by omega
  have hs1 : 1 < s := by omega
  have hm01 : m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤ n + 1 := by
    obtain ⟨α, hα, ha, hb⟩ := exists_line_through_two (x ⟨0, hs0⟩) (x ⟨1, hs1⟩)
    have hcnt := hline' α hα
    rw [curveCount_def] at hcnt
    have hsub : m ⟨0, hs0⟩ + m ⟨1, hs1⟩ ≤
        ∑ i : Fin s, if eval (x i) α = 0 then m i else 0 := by
      have hs01 : ({⟨0, hs0⟩, ⟨1, hs1⟩} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      have hle_sum := Finset.sum_le_sum_of_subset
        (f := fun i ↦ if eval (x i) α = 0 then m i else 0) hs01
      rw [Finset.sum_pair (by intro h; have := Fin.ext_iff.mp h; simp at this)] at hle_sum
      simpa [ha, hb] using hle_sum
    omega
  have hn2 : 2 ≤ n := by
    by_contra hltn2
    rcases hn_eq : n with _ | _ | k
    · have := hpos ⟨0, hs0⟩
      have := hpos ⟨1, hs1⟩
      omega
    · have h0 := hpos ⟨0, hs0⟩
      have h1 := hpos ⟨1, hs1⟩
      have hm_one : ∀ i : Fin s, m i = 1 := fun i ↦ by
        have hle0 := hm (show (⟨0, hs0⟩ : Fin s) ≤ i from Nat.zero_le i.1)
        have hpos_i := hpos i
        omega
      have hs_eq : s = 4 := by
        have hsum4 : ∑ _ : Fin s, (1 : ℕ) = 4 := by
          simpa [hm_one, hn_eq] using hsum
        simpa using hsum4
      have hcard4 : schemeCard 2 m = 4 := by
        simp [schemeCard_def, hm_one, hs_eq]
      have hchoose1 : (n + 2).choose 2 = 3 := by rw [hn_eq]; decide
      omega
    · omega
  have hm0_le : m ⟨0, hs0⟩ ≤ n - 1 := by
    by_contra hgt
    rcases eq_or_lt_of_le (show n ≤ m ⟨0, hs0⟩ by omega) with hm0_eq | hm0_gt
    · have hm1_le1 : m ⟨1, hs1⟩ ≤ 1 := by omega
      have htail_one : ∀ i : Fin s, 1 ≤ i.1 → m i = 1 := fun i hi1 ↦ by
        have hle1 := hm (by omega : (⟨1, hs1⟩ : Fin s) ≤ i)
        have hpos_i := hpos i
        omega
      have hsplit : ∑ i : Fin s, m i = m ⟨0, hs0⟩ + ∑ i ∈ Finset.univ.erase ⟨0, hs0⟩, m i :=
        (Finset.add_sum_erase Finset.univ m (Finset.mem_univ ⟨0, hs0⟩)).symm
      have herase_sum : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), m i = s - 1 := by
        have hconst : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), m i =
            ∑ _ ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), (1 : ℕ) :=
          Finset.sum_congr rfl fun (i : Fin s) hi ↦ htail_one i (by
            have hne : i.1 ≠ 0 := fun h0 ↦
              (Finset.mem_erase.mp hi).1 (Fin.ext h0 : i = ⟨0, hs0⟩)
            omega)
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hs_eq : s = n + 3 := by omega
      have hcard_split : schemeCard 2 m =
          pointParamCount 2 (m ⟨0, hs0⟩) +
            ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) := by
        rw [schemeCard_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hs0⟩ : Fin s))]
      have herase_card :
          ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) = n + 2 := by
        have hconst : ∑ i ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), pointParamCount 2 (m i) =
            ∑ _ ∈ Finset.univ.erase (⟨0, hs0⟩ : Fin s), (1 : ℕ) :=
          Finset.sum_congr rfl fun (i : Fin s) hi ↦ by
            have h1 := htail_one i (by
              have hne : i.1 ≠ 0 := fun h0 ↦
                (Finset.mem_erase.mp hi).1 (Fin.ext h0 : i = ⟨0, hs0⟩)
              omega)
            simp [h1]
        rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      rw [hcard_split, ← hm0_eq, herase_card, pointParamCount_two, ← tri_eq_choose, tri_succ] at hle
      omega
    · have hge_succ : n + 1 ≤ m ⟨0, hs0⟩ := by omega
      have hcard_ge : (n + 2).choose 2 + 1 ≤ schemeCard 2 m := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin s ↦ pointParamCount 2 (m i))
          (Finset.mem_univ ⟨0, hs0⟩)
        have h0_ge : (n + 2).choose 2 ≤ pointParamCount 2 (m ⟨0, hs0⟩) := by
          have h1 := pointParamCount_mono_right 2 hge_succ
          rw [pointParamCount_two] at h1
          have h2 : (n + 2).choose 2 = tri (n + 1) := by
            have : n + 2 = (n + 1) + 1 := by omega
            rw [this, tri_eq_choose]
          omega
        have h1_ge : 1 ≤ ∑ i ∈ Finset.univ.erase ⟨0, hs0⟩, pointParamCount 2 (m i) := by
          have hmem : (⟨1, hs1⟩ : Fin s) ∈ Finset.univ.erase ⟨0, hs0⟩ :=
            Finset.mem_erase.mpr ⟨by intro h; have := Fin.ext_iff.mp h; simp at this,
              Finset.mem_univ _⟩
          have hle_s := Finset.single_le_sum
            (f := fun i : Fin s ↦ pointParamCount 2 (m i)) (fun _ _ ↦ Nat.zero_le _) hmem
          have h1 := le_pointParamCount (by norm_num : 1 ≤ 2) (m ⟨1, hs1⟩)
          have := hpos ⟨1, hs1⟩
          omega
        rw [← schemeCard_def] at hsplit
        omega
      omega
  exact ⟨hs0, hs1, hm01, hn2, hm0_le⟩

/-- **Step 1 (`n = 2`)** of `Theorem \ref{th:2n+2}`. -/
private lemma bivariate_2n2_base_two {s : ℕ} {K : Type*} [Field K]
    (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hm : Antitone m) (hsum : ∑ i, m i = 6)
    (x : Fin s → (Fin 2 → K)) (hm0 : ∀ hs0 : 0 < s, m ⟨0, hs0⟩ ≤ 1)
    (hline : SatisfiesLineCond 2 2 m x) (hconic : SatisfiesConicCond 2 2 m x) :
    IsNSolvable 2 2 m x := by
  classical
  have hm_one : ∀ i : Fin s, m i = 1 := fun i ↦ by
    have hs0 : 0 < s := Fin.pos i
    have hle0 := hm (show (⟨0, hs0⟩ : Fin s) ≤ i from Nat.zero_le i.1)
    have h0 := hm0 hs0
    have hi := hpos i
    omega
  have hs6 : s = 6 := by
    have hsum6 : ∑ _ : Fin s, (1 : ℕ) = 6 := by simpa [hm_one] using hsum
    simpa using hsum6
  have hexact : schemeCard 2 m = (2 + 2).choose 2 := by
    have h1 : schemeCard 2 m = 6 := by simp [schemeCard_def, hm_one, hs6]
    rw [h1]
    decide
  have hline' := (satisfiesLineCond_two_iff 2 m x).mp hline
  have hconic' := (satisfiesConicCond_two_iff 2 m x).mp hconic
  have hcorr : IsNCorrect 2 2 m x := by
    refine ((isNCorrect_tfae_of_exact m x hexact).out 1 3).mpr fun p hp_deg hp_van ↦ ?_
    by_contra hp_ne
    have hdeg_le : p.totalDegree ≤ 2 := (mem_restrictTotalDegree _ _ _).mp hp_deg
    have hp_all_zero : ∀ i : Fin s, eval (x i) p = 0 := fun i ↦ by
      have hv := hp_van i 0 (by simp [hm_one i])
      simpa using hv
    have hcnt6 : curveCount m x p = 6 := by
      rw [curveCount_def]
      have h1 : (∑ i : Fin s, if eval (x i) p = 0 then m i else 0) = ∑ i : Fin s, m i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [hp_all_zero i]
      rw [h1, hsum]
    rcases hd : p.totalDegree with _ | _ | _ | k
    · rw [totalDegree_eq_zero_iff_eq_C] at hd
      have h0 : p.coeff 0 = 0 := by
        have hv := hp_all_zero ⟨0, by omega⟩
        conv_lhs at hv => rw [hd]
        simpa using hv
      exact hp_ne (by rw [hd, h0, map_zero])
    · have := hline' p hd
      omega
    · have := hconic' p hd
      omega
    · omega
  exact ((isNCorrect_tfae_of_exact m x hexact).out 1 2).mp hcorr

/-- **Step 2** of `Theorem \ref{th:2n+2}`: when some line passes through `n + 1` points with
multiplicity, induction on `n - 1` and `Corollary \ref{cor:line+}` apply. -/
private lemma bivariate_2n2_step_max_line {s n : ℕ} (hn3 : 3 ≤ n) {K : Type*} [Field K]
    [CharZero K] (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2)
    (hm_max : ∀ i : Fin s, m i ≤ n - 1)
    (x : Fin s → (Fin 2 → K)) (hx : Function.Injective x)
    (hline : SatisfiesLineCond 2 n m x) (hconic : SatisfiesConicCond 2 n m x)
    (α₀ : MvPolynomial (Fin 2) K) (hα₀ : α₀.totalDegree = 1) (hcnt₀ : curveCount m x α₀ = n + 1)
    (ih : ∀ m' : Fin s → ℕ, schemeCard 2 m' ≤ (n - 1 + 2).choose 2 →
      ∑ i, m' i ≤ 2 * (n - 1) + 2 → SatisfiesLineCond 2 (n - 1) m' x →
      SatisfiesConicCond 2 (n - 1) m' x → IsNSolvable 2 (n - 1) m' x) :
    IsNSolvable 2 n m x := by
  classical
  let m₀ : Fin s → ℕ := fun i ↦ m i - curveDelta x α₀ i
  have hcard_rel : schemeCard 2 m₀ + (n + 1) = schemeCard 2 m := by
    rw [← hcnt₀]
    exact schemeCard_sub_curveDelta_add m x α₀
  have hcard0 : schemeCard 2 m₀ ≤ (n - 1 + 2).choose 2 := by
    have htri : (n + 2).choose 2 = (n - 1 + 2).choose 2 + (n + 1) := by
      rw [← tri_eq_choose, ← tri_eq_choose, tri_succ]
      have : n - 1 + 1 = n := by omega
      rw [this]
    omega
  have hpts_ge2 : 2 ≤ (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card := by
    by_contra hlt2
    have hle1 : (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card ≤ 1 := by omega
    have hbound : curveCount m x α₀ ≤ (n - 1) *
        (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card := by
      rw [curveCount_def, ← Finset.sum_filter]
      calc
        (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ eval (x i) α₀ = 0), m i)
            ≤ ∑ _ ∈ Finset.univ.filter (fun i : Fin s ↦ eval (x i) α₀ = 0), (n - 1) :=
          Finset.sum_le_sum fun i _ ↦ hm_max i
        _ = (n - 1) * (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hmul1 : (n - 1) * (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card ≤
        (n - 1) * 1 := Nat.mul_le_mul_left (n - 1) hle1
    omega
  have hsum_rel : ∑ i, m₀ i + (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card =
      ∑ i, m i := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hpos i
    by_cases hev : eval (x i) α₀ = 0
    · have hd : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr hev
      simp [m₀, hd, hev]
      omega
    · have hd : curveDelta x α₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
      simp [m₀, hd, hev]
  have hsum0 : ∑ i, m₀ i ≤ 2 * (n - 1) + 2 := by omega
  have hline' := (satisfiesLineCond_two_iff n m x).mp hline
  have hconic' := (satisfiesConicCond_two_iff n m x).mp hconic
  have hline0 : SatisfiesLineCond 2 (n - 1) m₀ x := by
    rw [satisfiesLineCond_two_iff]
    intro α hα
    by_contra hgt
    have hge : n + 1 ≤ curveCount m₀ x α := by omega
    have hcnt_eq : curveCount m x α = n + 1 := by
      have hle_m := hline' α hα
      have hmono : curveCount m₀ x α ≤ curveCount m x α := by
        rw [curveCount_def, curveCount_def]
        refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [m₀]
      omega
    have hdisj : ∀ i, eval (x i) α₀ = 0 → eval (x i) α = 0 → False := fun i h1 h2 ↦ by
      have hlt : curveCount m₀ x α < curveCount m x α := by
        rw [curveCount_def, curveCount_def]
        refine Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> simp [m₀]) ⟨i, Finset.mem_univ i, ?_⟩
        have hd : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr h1
        have hi := hpos i
        simp only [h2, ↓reduceIte, m₀, hd]
        omega
      omega
    have hred := hconic' (α₀ * α) (mul_line_totalDegree_two α₀ α hα₀ hα)
    have hge_mul := curveCount_mul_ge_of_disjoint m x α₀ α hdisj
    omega
  have hconic0 : SatisfiesConicCond 2 (n - 1) m₀ x := by
    rw [satisfiesConicCond_two_iff]
    intro β hβ
    by_contra hgt
    have hge : 2 * (n - 1) + 2 ≤ curveCount m₀ x β := by omega
    have hcard_on : (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card = 2 := by
      have hcnt_le_sum : curveCount m₀ x β ≤ ∑ i, m₀ i := by
        rw [curveCount_def]
        refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
      omega
    obtain ⟨q, r, hqr_ne, hfilter_eq⟩ := Finset.card_eq_two.mp hcard_on
    have hsum0_eq : ∑ i, m₀ i = 2 * (n - 1) + 2 := by omega
    have hq_mem : q ∈ Finset.univ.filter (fun i : Fin s ↦ eval (x i) α₀ = 0) := by
      rw [hfilter_eq]; simp
    have hr_mem : r ∈ Finset.univ.filter (fun i : Fin s ↦ eval (x i) α₀ = 0) := by
      rw [hfilter_eq]; simp
    have hq_on : eval (x q) α₀ = 0 := (Finset.mem_filter.mp hq_mem).2
    have hr_on : eval (x r) α₀ = 0 := (Finset.mem_filter.mp hr_mem).2
    have hqr_sum : m q + m r = n + 1 := by
      rw [curveCount_def, ← Finset.sum_filter, hfilter_eq, Finset.sum_pair hqr_ne] at hcnt₀
      exact hcnt₀
    have hm₀_pos : ∀ i : Fin s, 1 ≤ m₀ i := fun i ↦ by
      by_cases hev : eval (x i) α₀ = 0
      · have hi_mem : i ∈ ({q, r} : Finset (Fin s)) := by
          rw [← hfilter_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hev⟩
        have hd : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr hev
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl
        · have := hm_max r; simp only [m₀, hd]; omega
        · have := hm_max q; simp only [m₀, hd]; omega
      · have hd : curveDelta x α₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
        have hi := hpos i
        simp only [m₀, hd]; omega
    have hall_on_β : ∀ i : Fin s, eval (x i) β = 0 := fun i ↦ by
      by_contra hnot
      have hlt : curveCount m₀ x β < ∑ i, m₀ i := by
        rw [curveCount_def]
        refine Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> omega) ⟨i, Finset.mem_univ i, ?_⟩
        have := hm₀_pos i
        simp only [hnot, ↓reduceIte]
        omega
      omega
    have hcnt_β : curveCount m x β = 2 * n + 2 := by
      rw [curveCount_def]
      have h1 : (∑ i : Fin s, if eval (x i) β = 0 then m i else 0) = ∑ i : Fin s, m i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [hall_on_β i]
      rw [h1, hsum]
    have := hconic' β hβ
    omega
  have hsol0 := ih m₀ hcard0 hsum0 hline0 hconic0
  exact (isNSolvable_iff_sub_lineDelta m x hx hle α₀ hα₀ hcnt₀).mpr hsol0

/-- **Step 3** of `Theorem \ref{th:2n+2}`: when $l/n$ holds and some line passes through at least
$3$ points of $\mathcal{X}$. -/
private lemma bivariate_2n2_step_three_collinear {s n : ℕ} (hn3 : 3 ≤ n) {K : Type*} [Field K]
    [CharZero K] [DecidableEq K] (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i)
    (hsum : ∑ i, m i = 2 * n + 2)
    (x : Fin s → (Fin 2 → K)) (hx : Function.Injective x)
    (hline_prev : SatisfiesLineCond 2 (n - 1) m x)
    (α₀ : MvPolynomial (Fin 2) K) (hα₀ : α₀.totalDegree = 1)
    (hpts3 : 3 ≤ (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card) :
    IsNSolvable 2 n m x := by
  classical
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hα₀; omega
  let m₀ : Fin s → ℕ := fun i ↦ m i - curveDelta x α₀ i
  have hsum_rel : ∑ i, m₀ i + (Finset.univ.filter fun i : Fin s ↦ eval (x i) α₀ = 0).card =
      ∑ i, m i := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hpos i
    by_cases hev : eval (x i) α₀ = 0
    · have hd : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr hev
      simp [m₀, hd, hev]; omega
    · have hd : curveDelta x α₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
      simp [m₀, hd, hev]
  have hsum0 : ∑ i, m₀ i ≤ 2 * (n - 1) + 1 := by omega
  have hline0 : SatisfiesLineCond 2 (n - 1) m₀ x := fun L hL ↦ by
    have hle_cnt : affineSubspaceCount m₀ x L ≤ affineSubspaceCount m x L := by
      rw [affineSubspaceCount_def, affineSubspaceCount_def]
      refine Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [m₀]
    exact hle_cnt.trans (hline_prev L hL)
  have hsol0 : IsNSolvable 2 (n - 1) m₀ x :=
    isNSolvable_two_of_satisfiesLineCond_of_sum_le m₀ x hx hsum0 hline0
  obtain ⟨S₀, hS₀_inj, hS₀_avoid, hS₀_corr⟩ :=
    (exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m₀ x hx hα₀_ne).mp hsol0
  let r₀ := (n - 1 + 2).choose 2 - schemeCard 2 m₀
  let r₁ := (n + 1) - curveCount m x α₀
  let F : Finset (Fin 2 → K) := (Finset.univ.image x) ∪ (Finset.univ.image S₀)
  obtain ⟨S₁, hS₁_inj, hS₁_on, hS₁_avoid⟩ :=
    exists_inj_eval_zero_avoiding_of_line α₀ hα₀ F r₁
  have hcard0_le : schemeCard 2 m₀ ≤ (n - 1 + 2).choose 2 :=
    schemeCard_le_of_isNSolvable m₀ x hsol0
  have hcnt_le : curveCount m x α₀ ≤ n :=
    (satisfiesLineCond_two_iff (n - 1) m x).mp hline_prev α₀ hα₀ |> fun h ↦ by omega
  have hcard_add : schemeCard 2 m₀ + curveCount m x α₀ = schemeCard 2 m :=
    schemeCard_sub_curveDelta_add m x α₀
  let m_ext := Sum.elim m (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1)
  let x_ext := Sum.elim x (Sum.elim S₀ S₁)
  have hexact : schemeCard 2 m_ext = (n + 2).choose 2 := by
    have htri : (n + 2).choose 2 = (n - 1 + 2).choose 2 + (n + 1) := by
      rw [← tri_eq_choose, ← tri_eq_choose, tri_succ]
      have : n - 1 + 1 = n := by omega
      rw [this]
    rw [schemeCard_sumElim]
    have hsr : schemeCard 2 (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1) = r₀ + r₁ := by simp [schemeCard_def]
    rw [hsr]
    omega
  have hx_ext_inj : Function.Injective x_ext := by
    rintro (i | (j₀ | j₁)) (i' | (j₀' | j₁')) h
    · exact congrArg Sum.inl (hx h)
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inl i) = Sum.elim x S₀ (Sum.inr j₀'))
      cases this
    · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = x i) fun heq ↦
        hS₁_avoid j₁' (Finset.mem_union_left _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inr j₀) = Sum.elim x S₀ (Sum.inl i'))
      cases this
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inr j₀) = Sum.elim x S₀ (Sum.inr j₀'))
      exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj this)
    · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = S₀ j₀) fun heq ↦
        hS₁_avoid j₁' (Finset.mem_union_right _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
    · exact absurd (by simpa [x_ext] using h : S₁ j₁ = x i') fun heq ↦
        hS₁_avoid j₁ (Finset.mem_union_left _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i')))
    · exact absurd (by simpa [x_ext] using h : S₁ j₁ = S₀ j₀') fun heq ↦
        hS₁_avoid j₁ (Finset.mem_union_right _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀')))
    · exact congrArg (Sum.inr ∘ Sum.inr) (hS₁_inj h)
  have hcorr : IsNCorrect 2 n m_ext x_ext := by
    refine ((isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 3).mpr fun p hp_deg hp_van ↦ ?_
    let ι_on := {u : Fin s ⊕ (Fin r₀ ⊕ Fin r₁) // eval (x_ext u) α₀ = 0}
    have hsum_on : ∑ u : ι_on, m_ext u.1 = n + 1 := by
      have hpart : ∑ u : ι_on, m_ext u.1 =
          ∑ u : Fin s ⊕ (Fin r₀ ⊕ Fin r₁), if eval (x_ext u) α₀ = 0 then m_ext u else 0 := by
        rw [← Finset.sum_filter (p := fun u ↦ eval (x_ext u) α₀ = 0),
          ← Finset.sum_coe_sort (Finset.univ.filter fun u ↦ eval (x_ext u) α₀ = 0)]
        exact Fintype.sum_equiv
          { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
            invFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
      rw [hpart, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h0_S₀ : ∑ j : Fin r₀,
          (if eval (x_ext (Sum.inr (Sum.inl j))) α₀ = 0 then
            m_ext (Sum.inr (Sum.inl j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [x_ext, hS₀_avoid j]
      have h1_S₁ : ∑ j : Fin r₁,
          (if eval (x_ext (Sum.inr (Sum.inr j))) α₀ = 0 then
            m_ext (Sum.inr (Sum.inr j)) else 0) = r₁ := by
        simp [x_ext, m_ext, hS₁_on]
      rw [h0_S₀, h1_S₁, zero_add]
      have hsum_x : (∑ a₁ : Fin s,
          if eval (x_ext (Sum.inl a₁)) α₀ = 0 then m_ext (Sum.inl a₁) else 0) =
          curveCount m x α₀ := by
        rw [curveCount_def]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [x_ext, m_ext]
        split_ifs with h <;> simp [h]
      rw [hsum_x]
      omega
    obtain ⟨q, hq_deg, hmul, hq_on⟩ :=
      vanish_eq_mul_of_collinear_sum_eq (fun u : ι_on ↦ m_ext u.1)
        (fun u : ι_on ↦ x_ext u.1) (hx_ext_inj.comp Subtype.val_injective) α₀ hα₀
        hsum_on (fun u ↦ u.2) hp_deg (fun u γ hγ ↦ hp_van u.1 γ hγ)
    have hq_van : ∀ u (γ : Fin 2 →₀ ℕ),
        γ.degree < Sum.elim m₀ (fun _ : Fin r₀ ↦ 1) u →
          eval (Sum.elim x S₀ u) (multiPDeriv γ q) = 0 := by
      rintro (i | j) γ hγ
      · simp only [Sum.elim_inl] at hγ ⊢
        by_cases hev : eval (x i) α₀ = 0
        · have hδ : curveDelta x α₀ i = 1 := curveDelta_eq_one_iff.mpr hev
          exact hq_on ⟨Sum.inl i, hev⟩ γ (by simpa [m₀, hδ, m_ext] using hγ)
        · have hδ : curveDelta x α₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
          have hm₀_eq : m₀ i = m i := by simp [m₀, hδ]
          refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
          have hp_ord : (m i : ℕ∞) ≤ p.orderAt (x i) :=
            forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp
              (fun β hβ ↦ hp_van (Sum.inl i) β hβ)
          rw [hmul, orderAt_mul, orderAt_eq_zero_iff.mpr hev, zero_add] at hp_ord
          simpa [hm₀_eq] using hp_ord
      · simp only [Sum.elim_inr] at hγ ⊢
        have hγ0 : γ = 0 := Finsupp.ext fun r ↦
          Nat.eq_zero_of_le_zero ((Finsupp.le_degree r γ).trans (by omega))
        subst hγ0
        have hpj := hp_van (Sum.inr (Sum.inl j)) 0 (by simp [m_ext])
        simp only [multiPDeriv_zero, x_ext, Sum.elim_inr, Sum.elim_inl, hmul, eval_mul] at hpj
        simpa using (mul_eq_zero.mp hpj).resolve_left (hS₀_avoid j)
    have hexact0 : schemeCard 2 (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1)) = (n - 1 + 2).choose 2 := by
      rw [schemeCard_sumElim]
      have hsr : schemeCard 2 (fun _ : Fin r₀ ↦ 1) = r₀ := by simp [schemeCard_def]
      rw [hsr]
      omega
    have htfae0 := (isNCorrect_tfae_of_exact (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1))
      (Sum.elim x S₀) hexact0).out 1 3
    have hq0 : q = 0 := htfae0.mp hS₀_corr q hq_deg hq_van
    rw [hmul, hq0, mul_zero]
  have hsol_ext : IsNSolvable 2 n m_ext x_ext :=
    ((isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 2).mp hcorr
  rw [isNSolvable_iff] at hsol_ext ⊢
  intro Λ
  obtain ⟨p, hp_deg, hp⟩ := hsol_ext fun u α hα ↦
    match u with
    | Sum.inl i => Λ i α hα
    | Sum.inr _ => 0
  exact ⟨p, hp_deg, fun i α hα ↦ hp (Sum.inl i) α hα⟩

/-- **Step 4** of `Theorem \ref{th:2n+2}`: when no three points of $\mathcal{X}$ are collinear,
passing an irreducible conic through five points reduces via `Proposition \ref{prop:conic}`. -/
private lemma bivariate_2n2_step_no_three_collinear {s n : ℕ} (hn3 : 3 ≤ n) {K : Type*} [Field K]
    [CharZero K] [DecidableEq K] (m : Fin s → ℕ) (hpos : ∀ i, 1 ≤ m i) (hm : Antitone m)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i = 2 * n + 2)
    (x : Fin s → (Fin 2 → K)) (hx : Function.Injective x)
    (hline_prev : SatisfiesLineCond 2 (n - 1) m x) (hconic : SatisfiesConicCond 2 n m x)
    (hno3 : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
      (Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0).card ≤ 2) :
    IsNSolvable 2 n m x := by
  classical
  have hconic' := (satisfiesConicCond_two_iff n m x).mp hconic
  have hs6 : 6 ≤ s := by
    by_contra hlt6
    have hle5 : s ≤ 5 := by omega
    let y : Fin 5 → (Fin 2 → K) := fun j ↦ if h : j.1 < s then x ⟨j.1, h⟩ else 0
    obtain ⟨β, hβ, hy⟩ := exists_conic_through_five y
    have hcnt := hconic' β hβ
    have hall : ∀ i : Fin s, eval (x i) β = 0 := fun i ↦ by
      have hi5 : i.1 < 5 := by omega
      have hyi := hy ⟨i.1, hi5⟩
      dsimp only [y] at hyi
      simp only [i.2, ↓reduceDIte] at hyi
      exact hyi
    have hcnt' : (∑ i : Fin s, if eval (x i) β = 0 then m i else 0) ≤ 2 * n + 1 := by
      have heq : (∑ i : Fin s, if eval (x i) β = 0 then m i else 0) = curveCount m x β := by
        rw [curveCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> rfl
      omega
    have hsum_eq : (∑ i : Fin s, if eval (x i) β = 0 then m i else 0) = ∑ i : Fin s, m i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [hall i]
    omega
  obtain ⟨β₀, hβ₀, hβ₀_five⟩ := exists_conic_through_five fun j : Fin 5 ↦ x ⟨j.1, by omega⟩
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ by rw [h0, totalDegree_zero] at hβ₀; omega
  have hβ₀_irr : Irreducible β₀ := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · obtain ⟨v, hv⟩ := hu
      have h1 : (v : MvPolynomial (Fin 2) K) * ↑v⁻¹ = 1 := v.val_inv
      rw [hv] at h1
      have hv0 : (v⁻¹ : (MvPolynomial (Fin 2) K)ˣ).1 ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      have hdeg := totalDegree_mul_of_isDomain hβ₀_ne hv0
      rw [h1, totalDegree_one, hβ₀] at hdeg
      omega
    · have ha0 : a ≠ 0 := fun h0 ↦ hβ₀_ne (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ hβ₀_ne (by rw [hab, h0, mul_zero])
      have hdeg_add : a.totalDegree + b.totalDegree = 2 := by
        rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab, hβ₀]
      rcases ha_deg : a.totalDegree with _ | _ | _ | k
      · left
        rw [totalDegree_eq_zero_iff_eq_C] at ha_deg
        have hc0 : a.coeff 0 ≠ 0 := fun hc0 ↦ ha0 (by rw [ha_deg, hc0, map_zero])
        rw [ha_deg]
        exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)
      · have hb_deg : b.totalDegree = 1 := by omega
        exfalso
        let Sa := Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) a = 0
        let Sb := Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) b = 0
        have hunion : Sa ∪ Sb = Finset.univ := by
          ext j
          simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          have hv := hβ₀_five j
          rw [hab, eval_mul, mul_eq_zero] at hv
          exact hv
        have hcard_le : 5 ≤ Sa.card + Sb.card := by
          calc
            5 = (Finset.univ : Finset (Fin 5)).card := (Fintype.card_fin 5).symm
            _ = (Sa ∪ Sb).card := by rw [hunion]
            _ ≤ Sa.card + Sb.card := Finset.card_union_le Sa Sb
        have hle_two (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree = 1) :
            (Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) f = 0).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun j : Fin 5 ↦
              eval (x ⟨j.1, by omega⟩) f = 0).image (fun j : Fin 5 ↦ (⟨j.1, by omega⟩ : Fin s)) ⊆
              Finset.univ.filter fun i : Fin s ↦ eval (x i) f = 0 := by
            intro i hi
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          have hinj_j : Set.InjOn (fun j : Fin 5 ↦ (⟨j.1, by omega⟩ : Fin s))
              ((Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) f = 0) :
                Set (Fin 5)) := fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
          calc
            (Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) f = 0).card
                = ((Finset.univ.filter fun j : Fin 5 ↦ eval (x ⟨j.1, by omega⟩) f = 0).image
                    (fun j : Fin 5 ↦ (⟨j.1, by omega⟩ : Fin s))).card :=
                  (Finset.card_image_of_injOn hinj_j).symm
            _ ≤ (Finset.univ.filter fun i : Fin s ↦ eval (x i) f = 0).card :=
                  Finset.card_le_card hsub
            _ ≤ 2 := hno3 f hf
        have hSa : Sa.card ≤ 2 := hle_two a ha_deg
        have hSb : Sb.card ≤ 2 := hle_two b hb_deg
        omega
      · right
        have hb_deg : b.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C] at hb_deg
        have hc0 : b.coeff 0 ≠ 0 := fun hc0 ↦ hb0 (by rw [hb_deg, hc0, map_zero])
        rw [hb_deg]
        exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)
      · omega
  let m₀ : Fin s → ℕ := fun i ↦ m i - curveDelta x β₀ i
  have hfive_ge : 5 ≤ (Finset.univ.filter fun i : Fin s ↦ eval (x i) β₀ = 0).card := by
    let emb : Fin 5 → Fin s := fun j ↦ ⟨j.1, by omega⟩
    have hemb : Function.Injective emb := fun j₁ j₂ h ↦
      Fin.ext (by simpa [emb] using congrArg Fin.val h)
    have hsub : Finset.univ.image emb ⊆
        Finset.univ.filter fun i : Fin s ↦ eval (x i) β₀ = 0 := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ₀_five j⟩
    have h5 : (Finset.univ.image emb).card = 5 := by
      simp [Finset.card_image_of_injective _ hemb]
    exact h5 ▸ Finset.card_le_card hsub
  have hsum_rel : ∑ i, m₀ i + (Finset.univ.filter fun i : Fin s ↦ eval (x i) β₀ = 0).card =
      ∑ i, m i := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hpos i
    by_cases hev : eval (x i) β₀ = 0
    · have hd : curveDelta x β₀ i = 1 := curveDelta_eq_one_iff.mpr hev
      simp [m₀, hd, hev]; omega
    · have hd : curveDelta x β₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
      simp [m₀, hd, hev]
  have hsum0 : ∑ i, m₀ i ≤ 2 * (n - 2) + 1 := by omega
  have hm01_le : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≤ n := by
    obtain ⟨α, hα, ha, hb⟩ := exists_line_through_two (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    have hcnt := (satisfiesLineCond_two_iff (n - 1) m x).mp hline_prev α hα
    have hcnt' : (∑ i : Fin s, if eval (x i) α = 0 then m i else 0) ≤ n - 1 + 1 := by
      have heq : (∑ i : Fin s, if eval (x i) α = 0 then m i else 0) = curveCount m x α := by
        rw [curveCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> rfl
      omega
    have hsub : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ ≤
        ∑ i : Fin s, if eval (x i) α = 0 then m i else 0 := by
      have hs01 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin s)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle_sum := Finset.sum_le_sum_of_subset
        (f := fun i ↦ if eval (x i) α = 0 then m i else 0) hs01
      rw [Finset.sum_pair (by intro h; have := Fin.ext_iff.mp h; simp at this)] at hle_sum
      simpa [ha, hb] using hle_sum
    omega
  have hline0 : SatisfiesLineCond 2 (n - 2) m₀ x := by
    rw [satisfiesLineCond_two_iff]
    intro α hα
    let S := Finset.univ.filter fun i : Fin s ↦ eval (x i) α = 0
    have hS_card : S.card ≤ 2 := hno3 α hα
    have hcnt_S : curveCount m₀ x α = ∑ i ∈ S, m₀ i := by
      rw [curveCount_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    rw [hcnt_S]
    rcases hSc : S.card with _ | _ | _ | r
    · have hS0 := Finset.card_eq_zero.mp hSc; rw [hS0]; simp
    · obtain ⟨i₀, hS1⟩ := Finset.card_eq_one.mp hSc
      rw [hS1, Finset.sum_singleton]
      have hle0 : m i₀ ≤ m ⟨0, by omega⟩ := hm (Nat.zero_le i₀.1)
      have h1 := hpos ⟨1, by omega⟩
      dsimp only [m₀]
      omega
    · obtain ⟨i₁, i₂, hne12, hS2⟩ := Finset.card_eq_two.mp hSc
      rw [hS2, Finset.sum_pair hne12]
      have hpair_le (a b : Fin s) (hab : a.1 < b.1) : m₀ a + m₀ b ≤ (n - 2) + 1 := by
        by_cases ha5 : a.1 < 5
        · have ha_on : eval (x a) β₀ = 0 := hβ₀_five ⟨a.1, ha5⟩
          have hd : curveDelta x β₀ a = 1 := curveDelta_eq_one_iff.mpr ha_on
          have h1 : m a ≤ m ⟨0, by omega⟩ := hm (Nat.zero_le a.1)
          have h2 : m b ≤ m ⟨1, by omega⟩ := hm (Fin.mk_le_mk.mpr (by omega))
          have ha_pos := hpos a
          dsimp only [m₀]
          omega
        · have hge5 : 5 ≤ a.1 := by omega
          have hge6 : 6 ≤ b.1 := by omega
          have hle4 : m a ≤ m ⟨4, by omega⟩ := hm (Fin.mk_le_mk.mpr (by omega))
          have hle5 : m b ≤ m ⟨5, by omega⟩ := hm (Fin.mk_le_mk.mpr (by omega))
          have h01 : m ⟨4, by omega⟩ + m ⟨5, by omega⟩ ≤ m ⟨0, by omega⟩ + m ⟨1, by omega⟩ :=
            Nat.add_le_add (hm (Fin.mk_le_mk.mpr (by omega))) (hm (Fin.mk_le_mk.mpr (by omega)))
          have h23 : m ⟨4, by omega⟩ + m ⟨5, by omega⟩ ≤ m ⟨2, by omega⟩ + m ⟨3, by omega⟩ :=
            Nat.add_le_add (hm (Fin.mk_le_mk.mpr (by omega))) (hm (Fin.mk_le_mk.mpr (by omega)))
          have hsum6 : m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ +
              m ⟨3, by omega⟩ + m ⟨4, by omega⟩ + m ⟨5, by omega⟩ ≤ ∑ i : Fin s, m i := by
            have hsub6 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin s)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle_s := Finset.sum_le_sum_of_subset (f := m) hsub6
            rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp), Finset.sum_singleton] at hle_s
            omega
          dsimp only [m₀]
          omega
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne12) with hlt | hgt
      · exact hpair_le i₁ i₂ hlt
      · rw [add_comm]
        exact hpair_le i₂ i₁ hgt
    · omega
  have hsol0 : IsNSolvable 2 (n - 2) m₀ x :=
    isNSolvable_two_of_satisfiesLineCond_of_sum_le m₀ x hx hsum0 hline0
  obtain ⟨S₀, hS₀_inj, hS₀_avoid, hS₀_corr⟩ :=
    (exists_exact_extension_avoiding (by norm_num : 1 ≤ 2) m₀ x hx hβ₀_ne).mp hsol0
  let r₀ := (n - 2 + 2).choose 2 - schemeCard 2 m₀
  let r₁ := (2 * n + 1) - curveCount m x β₀
  let F : Finset (Fin 2 → K) := (Finset.univ.image x) ∪ (Finset.univ.image S₀)
  have hx01 : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ := fun h ↦ by
    have := Fin.ext_iff.mp (hx h); simp at this
  obtain ⟨S₁, hS₁_inj, hS₁_on, hS₁_avoid⟩ :=
    exists_inj_eval_zero_avoiding_of_conic β₀ hβ₀ hx01
      (hβ₀_five ⟨0, by decide⟩) (hβ₀_five ⟨1, by decide⟩) F r₁
  have hcard0_le : schemeCard 2 m₀ ≤ (n - 2 + 2).choose 2 :=
    schemeCard_le_of_isNSolvable m₀ x hsol0
  have hcnt_le : curveCount m x β₀ ≤ 2 * n + 1 := hconic' β₀ hβ₀
  have hcard_add : schemeCard 2 m₀ + curveCount m x β₀ = schemeCard 2 m :=
    schemeCard_sub_curveDelta_add m x β₀
  let m_ext := Sum.elim m (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1)
  let x_ext := Sum.elim x (Sum.elim S₀ S₁)
  have hexact : schemeCard 2 m_ext = (n + 2).choose 2 := by
    have htri : (n + 2).choose 2 = (n - 2 + 2).choose 2 + (2 * n + 1) := by
      have hmul : (n + 2) * (n + 2 - 1) =
          (n - 2 + 2) * (n - 2 + 2 - 1) + 2 * (2 * n + 1) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hn3
        have h1 : 3 + m' + 2 - 1 = m' + 4 := by omega
        have h2 : 3 + m' - 2 + 2 = m' + 3 := by omega
        have h3 : m' + 3 - 1 = m' + 2 := by omega
        rw [h1, h2, h3]
        ring
      rw [Nat.choose_two_right, Nat.choose_two_right, hmul,
        Nat.add_mul_div_left _ _ (by norm_num)]
    rw [schemeCard_sumElim]
    have hsr : schemeCard 2 (fun _ : Fin r₀ ⊕ Fin r₁ ↦ 1) = r₀ + r₁ := by simp [schemeCard_def]
    rw [hsr]
    omega
  have hx_ext_inj : Function.Injective x_ext := by
    rintro (i | (j₀ | j₁)) (i' | (j₀' | j₁')) h
    · exact congrArg Sum.inl (hx h)
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inl i) = Sum.elim x S₀ (Sum.inr j₀'))
      cases this
    · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = x i) fun heq ↦
        hS₁_avoid j₁' (Finset.mem_union_left _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inr j₀) = Sum.elim x S₀ (Sum.inl i'))
      cases this
    · have := hS₀_inj (by simpa [x_ext] using h :
        Sum.elim x S₀ (Sum.inr j₀) = Sum.elim x S₀ (Sum.inr j₀'))
      exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj this)
    · exact absurd (by simpa [x_ext] using h.symm : S₁ j₁' = S₀ j₀) fun heq ↦
        hS₁_avoid j₁' (Finset.mem_union_right _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
    · exact absurd (by simpa [x_ext] using h : S₁ j₁ = x i') fun heq ↦
        hS₁_avoid j₁ (Finset.mem_union_left _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i')))
    · exact absurd (by simpa [x_ext] using h : S₁ j₁ = S₀ j₀') fun heq ↦
        hS₁_avoid j₁ (Finset.mem_union_right _
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₀')))
    · exact congrArg (Sum.inr ∘ Sum.inr) (hS₁_inj h)
  have hcorr : IsNCorrect 2 n m_ext x_ext := by
    refine ((isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 3).mpr fun p hp_deg hp_van ↦ ?_
    let ι_on := {u : Fin s ⊕ (Fin r₀ ⊕ Fin r₁) // eval (x_ext u) β₀ = 0}
    let s_on := Fintype.card ι_on
    let e_on : Fin s_on ≃ ι_on := (Fintype.equivFin ι_on).symm
    let m_on_raw : Fin s_on → ℕ := fun a ↦ m_ext (e_on a).1
    let x_on_raw : Fin s_on → (Fin 2 → K) := fun a ↦ x_ext (e_on a).1
    let σ : Equiv.Perm (Fin s_on) := Fin.revPerm.trans (Tuple.sort m_on_raw)
    let m_on : Fin s_on → ℕ := m_on_raw ∘ σ
    let x_on : Fin s_on → (Fin 2 → K) := x_on_raw ∘ σ
    have hm_on_anti : Antitone m_on := fun a b hab ↦ by
      dsimp only [m_on, σ, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply]
      exact Tuple.monotone_sort m_on_raw (Fin.rev_le_rev.mpr hab)
    have hsum_on : ∑ a : Fin s_on, m_on a = 2 * n + 1 := by
      simp only [m_on, Function.comp_apply]
      rw [Equiv.sum_comp σ m_on_raw]
      dsimp only [m_on_raw]
      rw [Equiv.sum_comp e_on (fun u : ι_on ↦ m_ext u.1)]
      have hpart : ∑ u : ι_on, m_ext u.1 =
          ∑ u : Fin s ⊕ (Fin r₀ ⊕ Fin r₁), if eval (x_ext u) β₀ = 0 then m_ext u else 0 := by
        rw [← Finset.sum_filter (p := fun u ↦ eval (x_ext u) β₀ = 0),
          ← Finset.sum_coe_sort (Finset.univ.filter fun u ↦ eval (x_ext u) β₀ = 0)]
        exact Fintype.sum_equiv
          { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
            invFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
      rw [hpart, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h0_S₀ : ∑ j : Fin r₀,
          (if eval (x_ext (Sum.inr (Sum.inl j))) β₀ = 0 then
            m_ext (Sum.inr (Sum.inl j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [x_ext, hS₀_avoid j]
      have h1_S₁ : ∑ j : Fin r₁,
          (if eval (x_ext (Sum.inr (Sum.inr j))) β₀ = 0 then
            m_ext (Sum.inr (Sum.inr j)) else 0) = r₁ := by
        simp [x_ext, m_ext, hS₁_on]
      rw [h0_S₀, h1_S₁, zero_add]
      have hsum_x : (∑ a₁ : Fin s,
          if eval (x_ext (Sum.inl a₁)) β₀ = 0 then m_ext (Sum.inl a₁) else 0) =
          curveCount m x β₀ := by
        rw [curveCount_def]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [x_ext, m_ext]
        split_ifs with h <;> simp [h]
      rw [hsum_x]
      omega
    have hm_on12 : schemeMult m_on 0 + schemeMult m_on 1 ≤ n + 1 := by
      have ha0 : ∀ a : Fin s_on, m_on a ≤ m ⟨0, by omega⟩ := fun a ↦ by
        rcases hu : (e_on (σ a)).1 with i | (j₀ | j₁)
        · dsimp only [m_on, m_on_raw, Function.comp_apply]
          rw [hu]
          exact hm (Nat.zero_le i.1)
        · dsimp only [m_on, m_on_raw, Function.comp_apply]
          rw [hu]
          exact hpos ⟨0, by omega⟩
        · dsimp only [m_on, m_on_raw, Function.comp_apply]
          rw [hu]
          exact hpos ⟨0, by omega⟩
      by_cases hs0_eq : s_on = 0
      · simp [schemeMult_of_le, hs0_eq]
      · by_cases hs1_eq : s_on = 1
        · simp only [schemeMult_lt _ (by omega : 0 < s_on),
            schemeMult_of_le _ (by omega : s_on ≤ 1)]
          have := ha0 ⟨0, by omega⟩
          have := hpos ⟨1, by omega⟩
          omega
        · simp only [schemeMult_lt _ (by omega : 0 < s_on),
            schemeMult_lt _ (by omega : 1 < s_on)]
          have h_eq := e_on.injective.comp σ.injective
          have hne01 : (e_on (σ ⟨0, by omega⟩)).1 ≠ (e_on (σ ⟨1, by omega⟩)).1 := fun h ↦ by
            have := h_eq (Subtype.ext h)
            have := Fin.ext_iff.mp this
            simp at this
          have hpair_le (u₁ u₂ : Fin s ⊕ (Fin r₀ ⊕ Fin r₁)) (hne : u₁ ≠ u₂) :
              m_ext u₁ + m_ext u₂ ≤ m ⟨0, by omega⟩ + m ⟨1, by omega⟩ := by
            rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
            · have hne_i : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
              · exact Nat.add_le_add (hm (Nat.zero_le i₁.1)) (hm (Fin.mk_le_mk.mpr (by omega)))
              · rw [add_comm]
                exact Nat.add_le_add (hm (Nat.zero_le i₂.1)) (hm (Fin.mk_le_mk.mpr (by omega)))
            · exact Nat.add_le_add (hm (Nat.zero_le i₁.1)) (hpos ⟨1, by omega⟩)
            · rw [add_comm]
              exact Nat.add_le_add (hm (Nat.zero_le i₂.1)) (hpos ⟨1, by omega⟩)
            · have h1 := hpos ⟨0, by omega⟩
              have h2 := hpos ⟨1, by omega⟩
              simp only [m_ext, Sum.elim_inr]
              omega
          have := hpair_le _ _ hne01
          change m_ext (e_on (σ ⟨0, by omega⟩)).1 + m_ext (e_on (σ ⟨1, by omega⟩)).1 ≤ n + 1
          omega
    have hx_on_inj : Function.Injective x_on :=
      hx_ext_inj.comp (Subtype.val_injective.comp (e_on.injective.comp σ.injective))
    obtain ⟨q, hq_deg, hmul, hq_on⟩ :=
      vanish_eq_mul_of_irreducible_conic m_on hm_on_anti hm_on12 hsum_on
        x_on hx_on_inj β₀ hβ₀ hβ₀_irr (fun a ↦ (e_on (σ a)).2) hp_deg
        (fun a γ hγ ↦ hp_van (e_on (σ a)).1 γ hγ)
    have hq_van : ∀ u (γ : Fin 2 →₀ ℕ),
        γ.degree < Sum.elim m₀ (fun _ : Fin r₀ ↦ 1) u →
          eval (Sum.elim x S₀ u) (multiPDeriv γ q) = 0 := by
      rintro (i | j) γ hγ
      · simp only [Sum.elim_inl] at hγ ⊢
        by_cases hev : eval (x i) β₀ = 0
        · have hδ : curveDelta x β₀ i = 1 := curveDelta_eq_one_iff.mpr hev
          let a : Fin s_on := σ.symm (e_on.symm ⟨Sum.inl i, hev⟩)
          have ha_eq : (e_on (σ a)).1 = Sum.inl i := by
            simp [a]
          have hγ' : γ.degree < m_on a - 1 := by
            have : m_on a = m i := by
              dsimp only [m_on, m_on_raw, Function.comp_apply]
              rw [ha_eq]; rfl
            simpa [this, m₀, hδ] using hγ
          have hq_a := hq_on a γ hγ'
          dsimp only [x_on, x_on_raw, Function.comp_apply] at hq_a
          rw [ha_eq] at hq_a
          exact hq_a
        · have hδ : curveDelta x β₀ i = 0 := curveDelta_eq_zero_iff.mpr hev
          have hm₀_eq : m₀ i = m i := by simp [m₀, hδ]
          refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ γ hγ
          have hp_ord : (m i : ℕ∞) ≤ p.orderAt (x i) :=
            forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp
              (fun β hβ ↦ hp_van (Sum.inl i) β hβ)
          rw [hmul, orderAt_mul, orderAt_eq_zero_iff.mpr hev, zero_add] at hp_ord
          simpa [hm₀_eq] using hp_ord
      · simp only [Sum.elim_inr] at hγ ⊢
        have hγ0 : γ = 0 := Finsupp.ext fun r ↦
          Nat.eq_zero_of_le_zero ((Finsupp.le_degree r γ).trans (by omega))
        subst hγ0
        have hpj := hp_van (Sum.inr (Sum.inl j)) 0 (by simp [m_ext])
        simp only [multiPDeriv_zero, x_ext, Sum.elim_inr, Sum.elim_inl, hmul, eval_mul] at hpj
        simpa using (mul_eq_zero.mp hpj).resolve_left (hS₀_avoid j)
    have hexact0 : schemeCard 2 (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1)) = (n - 2 + 2).choose 2 := by
      rw [schemeCard_sumElim]
      have hsr : schemeCard 2 (fun _ : Fin r₀ ↦ 1) = r₀ := by simp [schemeCard_def]
      rw [hsr]
      omega
    have htfae0 := (isNCorrect_tfae_of_exact (Sum.elim m₀ (fun _ : Fin r₀ ↦ 1))
      (Sum.elim x S₀) hexact0).out 1 3
    have hq0 : q = 0 := htfae0.mp hS₀_corr q hq_deg hq_van
    rw [hmul, hq0, mul_zero]
  have hsol_ext : IsNSolvable 2 n m_ext x_ext :=
    ((isNCorrect_tfae_of_exact m_ext x_ext hexact).out 1 2).mp hcorr
  rw [isNSolvable_iff] at hsol_ext ⊢
  intro Λ
  obtain ⟨p, hp_deg, hp⟩ := hsol_ext fun u α hα ↦
    match u with
    | Sum.inl i => Λ i α hα
    | Sum.inr _ => 0
  exact ⟨p, hp_deg, fun i α hα ↦ hp (Sum.inl i) α hα⟩

/-- **Bivariate Theorem 2.1 (`\label{th:2n+2}` for $k = 2$, sufficient direction)**: if
$\mathcal{N}^2$ is a $(\le)$-scheme with $\sum_{i \in \iota} n_i \le 2n + 2$ satisfying both the
$l/(n+1)$-condition and the $c/(2n+1)$-condition, then $(\mathcal{N}, \mathcal{X})^2$ is
$n$-solvable. -/
theorem isNSolvable_two_of_sum_le_two_mul_add_two {n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i ≤ 2 * n + 2)
    (hline : SatisfiesLineCond 2 n m x) (hconic : SatisfiesConicCond 2 n m x) :
    IsNSolvable 2 n m x := by
  classical
  refine (isNSolvable_filter_pos m x).mp ?_
  let ι₀ := {i : ι // 0 < m i}
  let s := Fintype.card ι₀
  let e₀ : Fin s ≃ ι₀ := (Fintype.equivFin ι₀).symm
  let m₁ : Fin s → ℕ := fun j ↦ (m (e₀ j).1)
  let x₁ : Fin s → (Fin 2 → K) := fun j ↦ x (e₀ j).1
  let σ : Equiv.Perm (Fin s) := Fin.revPerm.trans (Tuple.sort m₁)
  rw [← isNSolvable_congr_equiv e₀, ← isNSolvable_congr_equiv σ]
  have hpos_sort : ∀ j : Fin s, 1 ≤ (m₁ ∘ σ) j := fun j ↦ (e₀ (σ j)).2
  have hanti_sort : Antitone (m₁ ∘ σ) := fun a b hab ↦ by
    dsimp only [σ, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply]
    exact Tuple.monotone_sort m₁ (Fin.rev_le_rev.mpr hab)
  have hcard_sort : schemeCard 2 (m₁ ∘ σ) ≤ (n + 2).choose 2 := by
    have h1 : schemeCard 2 (m₁ ∘ σ) = schemeCard 2 m₁ := schemeCard_equiv 2 σ m₁
    have h2 : schemeCard 2 m₁ = schemeCard 2 m :=
      (schemeCard_equiv 2 e₀ (fun i : ι₀ ↦ m i.1)).trans (schemeCard_filter_pos 2 m)
    omega
  have hsum_sort : ∑ j : Fin s, (m₁ ∘ σ) j ≤ 2 * n + 2 := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ m₁]
    dsimp only [m₁]
    rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ m i.1)]
    have hle_sub : ∑ i : ι₀, m i.1 ≤ ∑ i : ι, m i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < m i),
        ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ 0 < m i)]
      have heq : (∑ i : ι₀, m i.1) = ∑ i : ↥(Finset.univ.filter fun i : ι ↦ 0 < m i), m i.1 :=
        Fintype.sum_equiv
          { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
            invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
      rw [heq]
      omega
    exact hle_sub.trans hsum
  have hx_sort : Function.Injective (x₁ ∘ σ) :=
    hx.comp (Subtype.val_injective.comp (e₀.injective.comp σ.injective))
  have hline_sort : SatisfiesLineCond 2 n (m₁ ∘ σ) (x₁ ∘ σ) := by
    intro L hL
    rw [affineSubspaceCount_def]
    calc
      (∑ j : Fin s, if (x₁ ∘ σ) j ∈ L then (m₁ ∘ σ) j else 0)
          = ∑ i : ι₀, if x i.1 ∈ L then m i.1 else 0 := by
            simp only [Function.comp_apply]
            rw [Equiv.sum_comp σ (fun j ↦ if x₁ j ∈ L then m₁ j else 0)]
            dsimp only [x₁, m₁]
            rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ if x i.1 ∈ L then m i.1 else 0)]
      _ ≤ affineSubspaceCount m x L := by
            rw [affineSubspaceCount_def,
              ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < m i),
              ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ 0 < m i)]
            have heq : (∑ i : ι₀, if x i.1 ∈ L then m i.1 else 0) =
                ∑ i : ↥(Finset.univ.filter fun i : ι ↦ 0 < m i),
                  if x i.1 ∈ L then m i.1 else 0 :=
              Fintype.sum_equiv
                { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
                  invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
            rw [heq]
            omega
      _ ≤ n + 1 := hline L hL
  have hconic_sort : SatisfiesConicCond 2 n (m₁ ∘ σ) (x₁ ∘ σ) := by
    intro φ hφ β hβ
    rw [planeCurveCount_def]
    calc
      (∑ j : Fin s, if OnPlaneCurve φ β ((x₁ ∘ σ) j) then (m₁ ∘ σ) j else 0)
          = ∑ i : ι₀, if OnPlaneCurve φ β (x i.1) then m i.1 else 0 := by
            simp only [Function.comp_apply]
            rw [Equiv.sum_comp σ (fun j ↦ if OnPlaneCurve φ β (x₁ j) then m₁ j else 0)]
            dsimp only [x₁, m₁]
            rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ if OnPlaneCurve φ β (x i.1) then m i.1 else 0)]
      _ ≤ planeCurveCount m x φ β := by
            rw [planeCurveCount_def,
              ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < m i),
              ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ 0 < m i)]
            have heq : (∑ i : ι₀, if OnPlaneCurve φ β (x i.1) then m i.1 else 0) =
                ∑ i : ↥(Finset.univ.filter fun i : ι ↦ 0 < m i),
                  if OnPlaneCurve φ β (x i.1) then m i.1 else 0 :=
              Fintype.sum_equiv
                { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
                  invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
            rw [heq]
            omega
      _ ≤ 2 * n + 1 := hconic φ hφ β hβ
  have hmain : ∀ n : ℕ, ∀ s₀ : ℕ, ∀ m' : Fin s₀ → ℕ, ∀ x' : Fin s₀ → (Fin 2 → K),
      Function.Injective x' → schemeCard 2 m' ≤ (n + 2).choose 2 →
      ∑ j, m' j ≤ 2 * n + 2 → SatisfiesLineCond 2 n m' x' →
      SatisfiesConicCond 2 n m' x' → IsNSolvable 2 n m' x' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s₀ m' x' hx' hcard' hsum' hline' hconic'
      rcases le_or_gt (∑ j, m' j) (2 * n + 1) with hle21 | heq22
      · exact isNSolvable_two_of_satisfiesLineCond_of_sum_le m' x' hx' hle21 hline'
      · have hsum_eq : ∑ j, m' j = 2 * n + 2 := by omega
        refine (isNSolvable_filter_pos m' x').mp ?_
        let ι' := {j : Fin s₀ // 0 < m' j}
        let s' := Fintype.card ι'
        let e' : Fin s' ≃ ι' := (Fintype.equivFin ι').symm
        let m'' : Fin s' → ℕ := fun a ↦ m' (e' a).1
        let x'' : Fin s' → (Fin 2 → K) := fun a ↦ x' (e' a).1
        let τ : Equiv.Perm (Fin s') := Fin.revPerm.trans (Tuple.sort m'')
        rw [← isNSolvable_congr_equiv e', ← isNSolvable_congr_equiv τ]
        have hpos'' : ∀ a : Fin s', 1 ≤ (m'' ∘ τ) a := fun a ↦ (e' (τ a)).2
        have hanti'' : Antitone (m'' ∘ τ) := fun a b hab ↦ by
          dsimp only [τ, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply]
          exact Tuple.monotone_sort m'' (Fin.rev_le_rev.mpr hab)
        have hx'' : Function.Injective (x'' ∘ τ) :=
          hx'.comp (Subtype.val_injective.comp (e'.injective.comp τ.injective))
        have hcard'' : schemeCard 2 (m'' ∘ τ) ≤ (n + 2).choose 2 := by
          have h1 : schemeCard 2 (m'' ∘ τ) = schemeCard 2 m'' := schemeCard_equiv 2 τ m''
          have h2 : schemeCard 2 m'' = schemeCard 2 m' :=
            (schemeCard_equiv 2 e' (fun j : ι' ↦ m' j.1)).trans (schemeCard_filter_pos 2 m')
          omega
        have hsum'' : ∑ a : Fin s', (m'' ∘ τ) a = 2 * n + 2 := by
          simp only [Function.comp_apply]
          rw [Equiv.sum_comp τ m'']
          dsimp only [m'']
          rw [Equiv.sum_comp e' (fun j : ι' ↦ m' j.1),
            ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s₀ ↦ 0 < m' j),
            ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j)] at *
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin s₀ ↦ ¬ 0 < m' j), m' j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega
          have heq : (∑ j : ι', m' j.1) = ∑ j : ↥(Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j),
              m' j.1 :=
            Fintype.sum_equiv
              { toFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
                invFun := fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
          omega
        have hline'' : SatisfiesLineCond 2 n (m'' ∘ τ) (x'' ∘ τ) := by
          intro L hL
          rw [affineSubspaceCount_def]
          calc
            (∑ a : Fin s', if (x'' ∘ τ) a ∈ L then (m'' ∘ τ) a else 0)
                = ∑ j : ι', if x' j.1 ∈ L then m' j.1 else 0 := by
                  simp only [Function.comp_apply]
                  rw [Equiv.sum_comp τ (fun a ↦ if x'' a ∈ L then m'' a else 0)]
                  dsimp only [x'', m'']
                  rw [Equiv.sum_comp e' (fun j : ι' ↦ if x' j.1 ∈ L then m' j.1 else 0)]
            _ ≤ affineSubspaceCount m' x' L := by
                  rw [affineSubspaceCount_def,
                    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s₀ ↦ 0 < m' j),
                    ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j)]
                  have heq : (∑ j : ι', if x' j.1 ∈ L then m' j.1 else 0) =
                      ∑ j : ↥(Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j),
                        if x' j.1 ∈ L then m' j.1 else 0 :=
                    Fintype.sum_equiv
                      { toFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
                        invFun := fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩
                        left_inv := fun _ ↦ rfl
                        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
                  rw [heq]
                  omega
            _ ≤ n + 1 := hline' L hL
        have hconic'' : SatisfiesConicCond 2 n (m'' ∘ τ) (x'' ∘ τ) := by
          intro φ hφ β hβ
          rw [planeCurveCount_def]
          calc
            (∑ a : Fin s', if OnPlaneCurve φ β ((x'' ∘ τ) a) then (m'' ∘ τ) a else 0)
                = ∑ j : ι', if OnPlaneCurve φ β (x' j.1) then m' j.1 else 0 := by
                  simp only [Function.comp_apply]
                  rw [Equiv.sum_comp τ (fun a ↦ if OnPlaneCurve φ β (x'' a) then m'' a else 0)]
                  dsimp only [x'', m'']
                  rw [Equiv.sum_comp e'
                    (fun j : ι' ↦ if OnPlaneCurve φ β (x' j.1) then m' j.1 else 0)]
            _ ≤ planeCurveCount m' x' φ β := by
                  rw [planeCurveCount_def,
                    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s₀ ↦ 0 < m' j),
                    ← Finset.sum_coe_sort (Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j)]
                  have heq : (∑ j : ι', if OnPlaneCurve φ β (x' j.1) then m' j.1 else 0) =
                      ∑ j : ↥(Finset.univ.filter fun j : Fin s₀ ↦ 0 < m' j),
                        if OnPlaneCurve φ β (x' j.1) then m' j.1 else 0 :=
                    Fintype.sum_equiv
                      { toFun := fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
                        invFun := fun ⟨j, hj⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩
                        left_inv := fun _ ↦ rfl
                        right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
                  rw [heq]
                  omega
            _ ≤ 2 * n + 1 := hconic' φ hφ β hβ
        obtain ⟨hs0'', hs1'', _, hn2, hm0_le⟩ :=
          bivariate_2n2_scheme_bounds (m'' ∘ τ) hpos'' hanti'' hcard'' hsum'' (x'' ∘ τ) hline''
        rcases eq_or_lt_of_le hn2 with rfl | hn3
        · exact bivariate_2n2_base_two (m'' ∘ τ) hpos'' hanti'' hsum'' (x'' ∘ τ)
            (fun _ ↦ hm0_le) hline'' hconic''
        · have hm_max : ∀ a : Fin s', (m'' ∘ τ) a ≤ n - 1 := fun a ↦
            (hanti'' (show (⟨0, hs0''⟩ : Fin s') ≤ a from Nat.zero_le a.1)).trans hm0_le
          by_cases hex_max_line : ∃ α₀ : MvPolynomial (Fin 2) K,
              α₀.totalDegree = 1 ∧ curveCount (m'' ∘ τ) (x'' ∘ τ) α₀ = n + 1
          · obtain ⟨α₀, hα₀, hcnt₀⟩ := hex_max_line
            exact bivariate_2n2_step_max_line hn3 (m'' ∘ τ) hpos'' hcard'' hsum'' hm_max
              (x'' ∘ τ) hx'' hline'' hconic'' α₀ hα₀ hcnt₀
              (fun m_sub hc hs hl hco ↦
                ih (n - 1) (by omega) s' m_sub (x'' ∘ τ) hx'' hc hs hl hco)
          · have hline_prev : SatisfiesLineCond 2 (n - 1) (m'' ∘ τ) (x'' ∘ τ) := by
              rw [satisfiesLineCond_two_iff] at hline'' ⊢
              intro α hα
              have hle_n := hline'' α hα
              have hne_n1 : curveCount (m'' ∘ τ) (x'' ∘ τ) α ≠ n + 1 :=
                fun h ↦ hex_max_line ⟨α, hα, h⟩
              omega
            by_cases hex_3col : ∃ α₀ : MvPolynomial (Fin 2) K,
                α₀.totalDegree = 1 ∧
                  3 ≤ (Finset.univ.filter fun a : Fin s' ↦ eval ((x'' ∘ τ) a) α₀ = 0).card
            · obtain ⟨α₀, hα₀, hpts3⟩ := hex_3col
              exact bivariate_2n2_step_three_collinear hn3 (m'' ∘ τ) hpos'' hsum''
                (x'' ∘ τ) hx'' hline_prev α₀ hα₀ hpts3
            · have hno3 : ∀ α : MvPolynomial (Fin 2) K, α.totalDegree = 1 →
                  (Finset.univ.filter fun a : Fin s' ↦ eval ((x'' ∘ τ) a) α = 0).card ≤ 2 := by
                intro α hα
                by_contra hgt2
                exact hex_3col ⟨α, hα, by omega⟩
              exact bivariate_2n2_step_no_three_collinear hn3 (m'' ∘ τ) hpos'' hanti'' hcard''
                hsum'' (x'' ∘ τ) hx'' hline_prev hconic'' hno3
  exact hmain n s (m₁ ∘ σ) (x₁ ∘ σ) hx_sort hcard_sort hsum_sort hline_sort hconic_sort

/-- **Bivariate Theorem 2.1 (`\label{th:2n+2}` for $k = 2$)**: let $\mathcal{N}^2$ be a
$(\le)$-scheme satisfying $\sum_{i \in \iota} n_i \le 2n + 2$. Then $(\mathcal{N}, \mathcal{X})^2$
is $n$-solvable if and only if no line passes through more than $n + 1$ points of
$(\mathcal{N}, \mathcal{X})^2$ and no conic passes through more than $2n + 1$ points of
$(\mathcal{N}, \mathcal{X})^2$. -/
theorem isNSolvable_two_iff_of_sum_le_two_mul_add_two {n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin 2 → K)) (hx : Function.Injective x)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i ≤ 2 * n + 2) :
    IsNSolvable 2 n m x ↔ SatisfiesLineCond 2 n m x ∧ SatisfiesConicCond 2 n m x :=
  ⟨fun hsol ↦ satisfiesLineCond_and_conicCond_of_isNSolvable (le_refl 2) m x hx hsol,
    fun ⟨hline, hconic⟩ ↦
      isNSolvable_two_of_sum_le_two_mul_add_two m x hx hle hsum hline hconic⟩

end BivariateMainTheorem

section MultivariateMainTheorem

private lemma sum_subtype_eq_sum_ite_main {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (f : ι → ℕ) :
    (∑ i : {i : ι // p i}, f i.1) = ∑ i : ι, if p i then f i else 0 := by
  rw [← Finset.sum_filter (p := p), ← Finset.sum_coe_sort (Finset.univ.filter p)]
  exact Fintype.sum_equiv
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- For any bivariate $(\le)$-scheme with $\sum_{i \in \iota} m_i \le 2n + 2$, if an injective
configuration $x : \iota \to (\mathrm{Fin}\,3 \to \mathbb{K})$ over a characteristic-zero field
satisfies both the $l/(n+1)$-condition and the $c/(2n+1)$-condition, then
$(\mathcal{N}, \mathcal{X})^3$ is $n$-solvable. -/
theorem isNSolvable_three_of_sum_le_two_mul_add_two {n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin 3 → K)) (hx : Function.Injective x)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i ≤ 2 * n + 2)
    (hline : SatisfiesLineCond 3 n m x) (hconic : SatisfiesConicCond 3 n m x) :
    IsNSolvable 3 n m x := by
  classical
  rcases le_or_gt (∑ i, m i) (2 * n + 1) with hle21 | hgt21
  · exact
      (isNSolvable_iff_satisfiesLineCond_of_sum_le (by norm_num : 2 ≤ 3) m x hx hle21).mpr hline
  · have hsum_eq : ∑ i, m i = 2 * n + 2 := by omega
    refine (isNSolvable_filter_pos m x).mp ?_
    let ι₀ := {i : ι // 0 < m i}
    let s := Fintype.card ι₀
    let e₀ : Fin s ≃ ι₀ := (Fintype.equivFin ι₀).symm
    let m₁ : Fin s → ℕ := fun j ↦ m (e₀ j).1
    let x₁ : Fin s → (Fin 3 → K) := fun j ↦ x (e₀ j).1
    let σ : Equiv.Perm (Fin s) := Fin.revPerm.trans (Tuple.sort m₁)
    rw [← isNSolvable_congr_equiv e₀, ← isNSolvable_congr_equiv σ]
    have hpos_sort : ∀ j : Fin s, 1 ≤ (m₁ ∘ σ) j := fun j ↦ (e₀ (σ j)).2
    have hanti_sort : Antitone (m₁ ∘ σ) := fun a b hab ↦ by
      dsimp only [σ, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply]
      exact Tuple.monotone_sort m₁ (Fin.rev_le_rev.mpr hab)
    have hcard_sort : schemeCard 2 (m₁ ∘ σ) ≤ (n + 2).choose 2 := by
      have h1 : schemeCard 2 (m₁ ∘ σ) = schemeCard 2 m₁ := schemeCard_equiv 2 σ m₁
      have h2 : schemeCard 2 m₁ = schemeCard 2 m :=
        (schemeCard_equiv 2 e₀ (fun i : ι₀ ↦ m i.1)).trans (schemeCard_filter_pos 2 m)
      omega
    have hsum_sort : ∑ j : Fin s, (m₁ ∘ σ) j = 2 * n + 2 := by
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp σ m₁]
      dsimp only [m₁]
      rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ m i.1),
        sum_subtype_eq_sum_ite_main (fun i : ι ↦ 0 < m i) m]
      have heq : (∑ i : ι, if 0 < m i then m i else 0) = ∑ i : ι, m i :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> omega
      omega
    have hx_sort : Function.Injective (x₁ ∘ σ) :=
      hx.comp (Subtype.val_injective.comp (e₀.injective.comp σ.injective))
    have hline_sort : SatisfiesLineCond 3 n (m₁ ∘ σ) (x₁ ∘ σ) := by
      intro L hL
      rw [affineSubspaceCount_def]
      calc
        (∑ j : Fin s, if (x₁ ∘ σ) j ∈ L then (m₁ ∘ σ) j else 0)
            = ∑ i : ι₀, if x i.1 ∈ L then m i.1 else 0 := by
              simp only [Function.comp_apply]
              rw [Equiv.sum_comp σ (fun j ↦ if x₁ j ∈ L then m₁ j else 0)]
              dsimp only [x₁, m₁]
              rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ if x i.1 ∈ L then m i.1 else 0)]
        _ ≤ affineSubspaceCount m x L := by
              rw [sum_subtype_eq_sum_ite_main (fun i : ι ↦ 0 < m i)
                (fun i ↦ if x i ∈ L then m i else 0), affineSubspaceCount_def]
              exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ ≤ n + 1 := hline L hL
    have hconic_sort : SatisfiesConicCond 3 n (m₁ ∘ σ) (x₁ ∘ σ) := by
      intro φ hφ β hβ
      rw [planeCurveCount_def]
      calc
        (∑ j : Fin s, if OnPlaneCurve φ β ((x₁ ∘ σ) j) then (m₁ ∘ σ) j else 0)
            = ∑ i : ι₀, if OnPlaneCurve φ β (x i.1) then m i.1 else 0 := by
              simp only [Function.comp_apply]
              rw [Equiv.sum_comp σ (fun j ↦ if OnPlaneCurve φ β (x₁ j) then m₁ j else 0)]
              dsimp only [x₁, m₁]
              rw [Equiv.sum_comp e₀ (fun i : ι₀ ↦ if OnPlaneCurve φ β (x i.1) then m i.1 else 0)]
        _ ≤ planeCurveCount m x φ β := by
              rw [sum_subtype_eq_sum_ite_main (fun i : ι ↦ 0 < m i)
                (fun i ↦ if OnPlaneCurve φ β (x i) then m i else 0), planeCurveCount_def]
              exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ ≤ 2 * n + 1 := hconic φ hφ β hβ
    by_cases hcop : Coplanar K (Set.range (x₁ ∘ σ))
    · have hs_pos : 0 < s := by
        rcases Nat.eq_zero_or_pos s with hs0 | hpos
        · have hempty : IsEmpty (Fin s) := ⟨fun j ↦ by have := j.2; omega⟩
          have hzero : ∑ j : Fin s, (m₁ ∘ σ) j = 0 := by simp
          omega
        · exact hpos
      have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
      obtain ⟨y, hy_inj, hy_line, hy_conic, hlift⟩ :=
        exists_coplanar_two_reduction (m₁ ∘ σ) (x₁ ∘ σ) hx_sort hcop hline_sort hconic_sort
      exact hlift (isNSolvable_two_of_sum_le_two_mul_add_two (m₁ ∘ σ) y hy_inj hcard_sort
        hsum_sort.le hy_line hy_conic)
    · exact isNSolvable_three_of_not_coplanar (m₁ ∘ σ) hpos_sort hanti_sort hcard_sort hsum_sort
        (x₁ ∘ σ) hx_sort hline_sort hcop

/-- For any ambient dimension $k \ge 2$ and bivariate $(\le)$-scheme with
$\sum_{i \in \iota} m_i \le 2n + 2$, if an injective configuration
$x : \iota \to (\mathrm{Fin}\,k \to \mathbb{K})$ over a characteristic-zero field satisfies both
the $l/(n+1)$-condition and the $c/(2n+1)$-condition, then $(\mathcal{N}, \mathcal{X})^k$ is
$n$-solvable. -/
theorem isNSolvable_of_sum_le_two_mul_add_two {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x)
    (hle : schemeCard 2 m ≤ (n + 2).choose 2) (hsum : ∑ i, m i ≤ 2 * n + 2)
    (hline : SatisfiesLineCond k n m x) (hconic : SatisfiesConicCond k n m x) :
    IsNSolvable k n m x := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact isNSolvable_two_of_sum_le_two_mul_add_two m x hx hle hsum hline hconic
  · obtain ⟨y, hy_inj, hy_line, hy_conic, hlift⟩ :=
      exists_dim_three_reduction_of_ge_three hk3 m x hx hline hconic
    exact hlift
      (isNSolvable_three_of_sum_le_two_mul_add_two m y hy_inj hle hsum hy_line hy_conic)

/-- Characterization of $n$-solvability in all dimensions $k \ge 2$ for bivariate $(\le)$-schemes
satisfying $\sum_{i \in \iota} m_i \le 2n + 2$: for any injective configuration
$x : \iota \to (\mathrm{Fin}\,k \to \mathbb{K})$ over a characteristic-zero field,
$(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable if and only if no affine line passes through more
than $n + 1$ points of $(\mathcal{N}, \mathcal{X})^k$ and no plane conic passes through more than
$2n + 1$ points of $(\mathcal{N}, \mathcal{X})^k$. -/
theorem isNSolvable_iff_of_sum_le_two_mul_add_two {k n : ℕ} (hk : 2 ≤ k) {ι K : Type*}
    [Fintype ι] [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K))
    (hx : Function.Injective x) (hle : schemeCard 2 m ≤ (n + 2).choose 2)
    (hsum : ∑ i, m i ≤ 2 * n + 2) :
    IsNSolvable k n m x ↔ SatisfiesLineCond k n m x ∧ SatisfiesConicCond k n m x :=
  ⟨fun hsol ↦ satisfiesLineCond_and_conicCond_of_isNSolvable hk m x hx hsol,
    fun ⟨hline, hconic⟩ ↦
      isNSolvable_of_sum_le_two_mul_add_two hk m x hx hle hsum hline hconic⟩

private def wPts2 (K : Type*) [Semiring K] (i : Fin 6) : Fin 2 → K :=
  if i.1 < 5 then ![(i.1 : K), (i.1 : K) ^ 2] else ![0, 1]

private lemma wPts2_inj (K : Type*) [Field K] [CharZero K] : Function.Injective (wPts2 K) := by
  intro i j hij; have h0 := congrFun hij 0; have h1 := congrFun hij 1
  by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5 <;>
    simp only [wPts2, hi, hj, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  · exact Fin.ext (Nat.cast_injective h0)
  · simp [Nat.cast_eq_zero.mp h0] at h1
  · simp [Nat.cast_eq_zero.mp h0.symm] at h1
  · exact Fin.ext (by omega)

private lemma wPts2_sum_le_four {K : Type*} [Field K] [CharZero K]
    (W : Submodule K (Fin 2 → K)) (hW : Module.finrank K W ≤ 1) (p : Fin 6 → Prop)
    [DecidablePred p] (hp : ∀ i, p i → ∀ j, p j → wPts2 K j - wPts2 K i ∈ W) :
    (∑ i : Fin 6, if p i then (![2, 2, 1, 1, 1, 1] : Fin 6 → ℕ) i else 0) ≤ 4 := by
  let S := Finset.univ.filter p
  have hS : S.card ≤ 2 := by
    by_contra hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := (Finset.two_lt_card (s := S)).mp (by omega)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
    let u := wPts2 K j - wPts2 K i; let v := wPts2 K k - wPts2 K i
    have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
      have hn {a b : Fin 6} (h : a ≠ b) : (a.1 : K) - b.1 ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h)
      have h5 {a b : Fin 6} (h : a ≠ b) : ((b.1 : K) - a.1) * ((a.1 * b.1 + 1 : ℕ) : K) ≠ 0 :=
        mul_ne_zero (hn h.symm) (Nat.cast_ne_zero.mpr (by omega))
      by_cases hi5 : i.1 < 5 <;> by_cases hj5 : j.1 < 5 <;> by_cases hk5 : k.1 < 5
      all_goals simp only [u, v, Pi.sub_apply, wPts2, hi5, hj5, hk5, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      · convert mul_ne_zero (mul_ne_zero (hn hij.symm) (hn hik.symm)) (hn hjk.symm) using 1; ring
      · convert h5 hij using 1; push_cast; ring
      · convert neg_ne_zero.mpr (h5 hik) using 1; push_cast; ring
      · exact absurd (Fin.ext (by omega)) hjk
      · convert h5 hjk using 1; push_cast; ring
      · exact absurd (Fin.ext (by omega)) hik
      all_goals exact absurd (Fin.ext (by omega)) hij
    have hli : LinearIndependent K ![⟨u, hp i hi j hj⟩, (⟨v, hp i hi k hk⟩ : W)] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hc (r : Fin 2) := congrFun (congrArg Subtype.val hg) r
      have h0 : g 0 * u 0 + g 1 * v 0 = 0 := by simpa [Fin.sum_univ_two] using hc 0
      have h1 : g 0 * u 1 + g 1 * v 1 = 0 := by simpa [Fin.sum_univ_two] using hc 1
      have hg0 : g 0 = 0 := mul_right_cancel₀ hd (by linear_combination v 1 * h0 - v 0 * h1)
      have hg1 : g 1 = 0 := mul_right_cancel₀ hd (by linear_combination u 0 * h1 - u 1 * h0)
      intro a; fin_cases a <;> assumption
    exact absurd (by simpa using hli.fintype_card_le_finrank : 2 ≤ Module.finrank K W) (by omega)
  rw [← Finset.sum_filter p]
  exact (Finset.sum_le_sum fun i _ ↦ (by fin_cases i <;> decide : _ ≤ 2)).trans
    (by simpa only [Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_right 2 hS)

/-- Positive non-vacuity witness for `\label{th:2n+2}` ($k = 2, n = 3$, $m = (2,2,1,1,1,1)$):
five points on $y = x^2$ plus $(0, 1)$ satisfy $l/4$, $c/7$, and $3$-solvability. -/
theorem witness_main_theorem_two (K : Type*) [Field K] [CharZero K] :
    ∃ (m : Fin 6 → ℕ) (x : Fin 6 → (Fin 2 → K)), m = ![2, 2, 1, 1, 1, 1] ∧ Function.Injective x ∧
      schemeCard 2 m ≤ (3 + 2).choose 2 ∧ (∑ i, m i) = 2 * 3 + 2 ∧ SatisfiesLineCond 2 3 m x ∧
      SatisfiesConicCond 2 3 m x ∧ IsNSolvable 2 3 m x := by
  let m : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]
  have hline : SatisfiesLineCond 2 3 m (wPts2 K) := fun L hL ↦ by classical
    exact (affineSubspaceCount_def m _ L).symm ▸ wPts2_sum_le_four L.direction hL.le
      (fun i ↦ wPts2 K i ∈ L) (fun i _ j hj ↦ AffineSubspace.vsub_mem_direction hj ‹_›)
  have hconic : SatisfiesConicCond 2 3 m (wPts2 K) := by classical
    rw [satisfiesConicCond_two_iff]; intro β hβ; by_contra hgt
    have hall (i₀ : Fin 6) : eval (wPts2 K i₀) β = 0 := by_contra fun hne ↦ by
      have h8 : ∑ i : Fin 6, m i = 8 := by decide
      have : curveCount m (wPts2 K) β < ∑ i : Fin 6, m i := (curveCount_def m _ β).symm ▸
        Finset.sum_lt_sum (fun i _ ↦ by split_ifs <;> omega) ⟨i₀, Finset.mem_univ _, by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; fin_cases i₀ <;> decide⟩
      omega
    obtain ⟨_, _, β₀, _, hβ₀_eq, _, _, _, _, hβ₀_deg, hβ₀_irr, _⟩ := witness_prop_conic_five K
    obtain ⟨q, hq_deg, hmul, _⟩ := vanish_eq_mul_of_irreducible_conic (fun _ : Fin 5 ↦ 1)
      (fun _ _ _ ↦ le_rfl) (by simp [schemeMult_lt]) (by decide : (∑ _ : Fin 5, 1) = 2 * 2 + 1)
      (wPts2 K ∘ Fin.castSucc) ((wPts2_inj K).comp (Fin.castSucc_injective 5)) β₀ hβ₀_deg hβ₀_irr
      (fun i ↦ by simp [wPts2, hβ₀_eq]) ((mem_restrictTotalDegree _ _ _).mpr hβ.le)
      (fun i α hα ↦ by
        have hα0 : α = 0 := Finsupp.ext fun r ↦ Nat.eq_zero_of_le_zero
          ((Finsupp.le_degree r α).trans (Nat.lt_succ_iff.mp hα))
        simpa [hα0] using hall i.castSucc)
    have hq0 : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero ((mem_restrictTotalDegree _ _ _).mp hq_deg))
    have hc0 : q.coeff 0 = 0 := by
      have h5 := hall 5; rw [hmul, hq0, hβ₀_eq] at h5; simpa [wPts2] using h5
    rw [hmul, hq0, hc0, map_zero, mul_zero, totalDegree_zero] at hβ; omega
  exact ⟨m, wPts2 K, rfl, wPts2_inj K, by decide, by decide, hline, hconic,
    isNSolvable_two_of_sum_le_two_mul_add_two m (wPts2 K) (wPts2_inj K) (by decide) (by decide)
      hline hconic⟩

/-- Positive non-vacuity witness for `\label{th:2n+2}` ($k = 3, n = 3$, $m = (2,2,1,1,1,1)$):
five points on $y = x^2, z = 0$ plus $(0, 1, 1)$ are non-coplanar and $3$-solvable. -/
theorem witness_main_theorem_three (K : Type*) [Field K] [CharZero K] :
    ∃ (m : Fin 6 → ℕ) (x : Fin 6 → (Fin 3 → K)), m = ![2, 2, 1, 1, 1, 1] ∧
      ¬Coplanar K (Set.range x) ∧ Function.Injective x ∧ schemeCard 2 m ≤ (3 + 2).choose 2 ∧
      (∑ i, m i) = 2 * 3 + 2 ∧ SatisfiesLineCond 3 3 m x ∧ SatisfiesConicCond 3 3 m x ∧
      IsNSolvable 3 3 m x := by
  let m : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]
  let x (i : Fin 6) : Fin 3 → K := if i.1 < 5 then ![(i.1 : K), (i.1 : K) ^ 2, 0] else ![0, 1, 1]
  let π : (Fin 3 → K) →ₗ[K] (Fin 2 → K) := LinearMap.funLeft K K Fin.castSucc
  have hπ (i : Fin 6) : π (x i) = wPts2 K i := by
    ext r; simp only [π, x, wPts2, LinearMap.funLeft_apply]; split_ifs <;> fin_cases r <;> rfl
  have hx : Function.Injective x := fun i j h ↦ wPts2_inj K (by simpa [hπ] using congrArg π h)
  have hline : SatisfiesLineCond 3 3 m x := fun L hL ↦ by classical
    exact (affineSubspaceCount_def m x L).symm ▸ wPts2_sum_le_four (L.direction.map π)
      ((Submodule.finrank_map_le π L.direction).trans hL.le) (fun i ↦ x i ∈ L) fun i hi j hj ↦
        ⟨x j - x i, AffineSubspace.vsub_mem_direction hj hi, by rw [map_sub, hπ, hπ]⟩
  have hncop : ¬Coplanar K (Set.range x) := fun hcop ↦ by
    have hv (k : Fin 6) : x k - x 0 ∈ vectorSpan K (Set.range x) :=
      vsub_mem_vectorSpan K (Set.mem_range_self k) (Set.mem_range_self 0)
    have hli : LinearIndependent K ![⟨x 1 - x 0, hv 1⟩, ⟨x 2 - x 0, hv 2⟩,
        (⟨x 5 - x 0, hv 5⟩ : vectorSpan K (Set.range x))] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hc (r : Fin 3) := congrFun (congrArg Subtype.val hg) r
      have hc0 : g 0 + g 1 * 2 = 0 := by simpa [x, Fin.sum_univ_three] using hc 0
      have hc1 : g 0 + g 1 * 2 ^ 2 + g 2 = 0 := by simpa [x, Fin.sum_univ_three] using hc 1
      have hc2 : g 2 = 0 := by simpa [x, Fin.sum_univ_three] using hc 2
      have hg1 : g 1 = 0 := mul_right_cancel₀ two_ne_zero (by linear_combination hc1 - hc0 - hc2)
      have hg0 : g 0 = 0 := by linear_combination hc0 - 2 * hg1
      intro a; fin_cases a <;> assumption
    have h2 : Module.finrank K _ ≤ 2 :=
      Module.finrank_le_of_rank_le (by simpa [Coplanar] using hcop)
    exact absurd (by simpa using hli.fintype_card_le_finrank : 3 ≤ _) (by omega)
  have hsol := isNSolvable_three_of_not_coplanar m (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide) (by decide) x hx hline hncop
  exact ⟨m, x, rfl, hncop, hx, by decide, by decide, hline,
    (satisfiesLineCond_and_conicCond_of_isNSolvable (by norm_num : 2 ≤ 3) m x hx hsol).2, hsol⟩

end MultivariateMainTheorem

end Papers.arxiv_2509_14359
