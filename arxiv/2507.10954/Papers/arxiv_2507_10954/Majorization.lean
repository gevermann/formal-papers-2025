module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.StrictMajorization

/-!
# Antitone Majorization, Inductive Decomposition, and Convex Inequalities

This module formalizes the antitone majorization framework, inductive vector-splitting lemmas,
and Hardy–Littlewood–Pólya convex inequality proof from Zhen-Hang Yang, *Extension of a complete
monotonicity theorem with applications* (`arXiv:2507.10954v1`):

1. **Antitone majorization on `Fin n → ℝ`**: `AntitoneMajorized` and `StrictAntitoneMajorized`,
   equivalence with `TauCeti.MajorizedBy` on antitone tuples (`antitoneMajorized_iff_majorizedBy`),
   endpoint ordering (`antitoneMajorized_endpoints`), and `Fin 2` characterization
   (`antitoneMajorized_fin2_iff`).
2. **Inductive majorization decomposition**: `starLeft`, `starRight`, `primeLeft`, `primeRight`,
   preservation of antitone majorization (`lemma1_star_prime`, `exists_lemma1_step`), convex
   interval containment (`starRight_mem_of_convex`, `primeLeft_mem_of_convex`), strictness
   preservation (`strict_of_ne_of_lemma1`), and product difference decomposition
   (`prod_sub_prod_decomp`).
3. **Inductive abstract closure criterion**: `lemma2_crit` (and its one-step algebraic helper
   `lemma2_crit_step`) for predicates on `ℝ → ℝ` closed under three binary operations over
   antitone-majorized `n`-tuples (`n ≥ 2`) in a convex set.
4. **Hardy–Littlewood–Pólya convex and concave inequalities**: inductive proof of
   `hardyLittlewoodPolya_ineq` via `exists_lemma1_step`, unsorted extension
   `hardyLittlewoodPolya_of_majorizedBy`, strict convex/concave inequalities
   (`sum_comp_lt_of_antitoneMajorized_strictConvexOn`,
   `sum_comp_gt_of_antitoneMajorized_strictConcaveOn`), and a concrete `Fin 3` witness
   (`exists_strictAntitoneMajorized_lemma1_fin3`).

## Main declarations

* `Papers.arxiv_2507_10954.AntitoneMajorized`,
  `Papers.arxiv_2507_10954.StrictAntitoneMajorized`,
  `Papers.arxiv_2507_10954.antitoneMajorized_def`,
  `Papers.arxiv_2507_10954.antitoneMajorized_iff_majorizedBy`,
  `Papers.arxiv_2507_10954.antitoneMajorized_endpoints`,
  `Papers.arxiv_2507_10954.antitoneMajorized_fin2_iff`
* `Papers.arxiv_2507_10954.starLeft`, `Papers.arxiv_2507_10954.starRight`,
  `Papers.arxiv_2507_10954.primeLeft`, `Papers.arxiv_2507_10954.primeRight`,
  `Papers.arxiv_2507_10954.lemma1_star_prime`,
  `Papers.arxiv_2507_10954.exists_lemma1_step`,
  `Papers.arxiv_2507_10954.starRight_mem_of_convex`,
  `Papers.arxiv_2507_10954.primeLeft_mem_of_convex`,
  `Papers.arxiv_2507_10954.strict_of_ne_of_lemma1`,
  `Papers.arxiv_2507_10954.prod_sub_prod_decomp`
* `Papers.arxiv_2507_10954.lemma2_crit_step`, `Papers.arxiv_2507_10954.lemma2_crit`
* `Papers.arxiv_2507_10954.hardyLittlewoodPolya_ineq`,
  `Papers.arxiv_2507_10954.hardyLittlewoodPolya_of_majorizedBy`,
  `Papers.arxiv_2507_10954.sum_comp_lt_of_antitoneMajorized_strictConvexOn`,
  `Papers.arxiv_2507_10954.sum_comp_gt_of_antitoneMajorized_strictConcaveOn`,
  `Papers.arxiv_2507_10954.exists_strictAntitoneMajorized_lemma1_fin3`,
  `Papers.arxiv_2507_10954.not_both_strictAntitoneMajorized_lemma1`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 1 (majorization definition): `AntitoneMajorized`, `StrictAntitoneMajorized`,
  `antitoneMajorized_def`, `antitoneMajorized_iff_majorizedBy`, `antitoneMajorized_endpoints`,
  `antitoneMajorized_fin2_iff`.
* Section 2, `\label{L-p,qn*,p,q2'}`: `starLeft`, `starRight`, `primeLeft`, `primeRight`,
  `lemma1_star_prime`, `exists_lemma1_step`, `starRight_mem_of_convex`,
  `primeLeft_mem_of_convex`, `strict_of_ne_of_lemma1`, `not_both_strictAntitoneMajorized_lemma1`.
* Section 2, `\label{Crit}`: `lemma2_crit_step`, `lemma2_crit`.
* Section 3, `\label{Dp,qn+1-Dp,qn,2}`: `prod_sub_prod_decomp`.
* Section 5, `\label{Hardy-I-CUP-1952}`: `hardyLittlewoodPolya_ineq`,
  `hardyLittlewoodPolya_of_majorizedBy`, `sum_comp_lt_of_antitoneMajorized_strictConvexOn`,
  `sum_comp_gt_of_antitoneMajorized_strictConcaveOn`.

## Formalization notes

In `arXiv:2507.10954v1` Section 1 (lines 126–137), `p ≺ q` is defined as strict antitone
majorization (`p ≠ q`). In Section 2 `\label{L-p,qn*,p,q2'}` (lines 279–373), even when
`StrictAntitoneMajorized p q` and the bracketing inequalities hold, one of the two reduced pairs
`(starLeft p, starRight p q k)` or `(primeLeft p q k, primeRight q k)` can coincide (for instance
`p = ![3, 2, 1]` and `q = ![4, 1, 1]` or `q = ![3, 3, 0]` at `k = 0`; see
`not_both_strictAntitoneMajorized_lemma1` and `Papers/arxiv_2507_10954/README.md`
(`## Formalization Notes`)). Both reduced pairs always satisfy weak antitone majorization
(`lemma1_star_prime`) and at least one is distinct (`strict_of_ne_of_lemma1`), which suffices for
all downstream inductive arguments.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

/-! ### 1. Antitone Majorization -/

section AntitoneMajorization

/-- Antitone majorization `p ≺ q` on `Fin n → ℝ`: both `p` and `q` are nonincreasing, every
initial partial sum of `p` is at most the corresponding partial sum of `q`, and the total sums
coincide. -/
def AntitoneMajorized {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  Antitone p ∧ Antitone q ∧
    (∀ k : Fin n, ∑ j : Fin n with j ≤ k, p j ≤ ∑ j : Fin n with j ≤ k, q j) ∧
    ∑ j : Fin n, p j = ∑ j : Fin n, q j

/-- Strict antitone majorization: `AntitoneMajorized p q` together with `p ≠ q`. -/
def StrictAntitoneMajorized {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  AntitoneMajorized p q ∧ p ≠ q

/-- Defining equivalence for `AntitoneMajorized`. -/
theorem antitoneMajorized_def {n : ℕ} {p q : Fin n → ℝ} :
    AntitoneMajorized p q ↔
      Antitone p ∧ Antitone q ∧
        (∀ k : Fin n, ∑ j : Fin n with j ≤ k, p j ≤ ∑ j : Fin n with j ≤ k, q j) ∧
        ∑ j : Fin n, p j = ∑ j : Fin n, q j := by
  rw [AntitoneMajorized]

/-- Defining equivalence for `StrictAntitoneMajorized`. -/
@[simp, grind =]
theorem strictAntitoneMajorized_def {n : ℕ} {p q : Fin n → ℝ} :
    StrictAntitoneMajorized p q ↔ AntitoneMajorized p q ∧ p ≠ q := by
  rw [StrictAntitoneMajorized]

/-- `AntitoneMajorized p q` holds iff `p` and `q` are both antitone and `TauCeti.MajorizedBy p q`
holds. -/
theorem antitoneMajorized_iff_majorizedBy {n : ℕ} {p q : Fin n → ℝ} :
    AntitoneMajorized p q ↔ Antitone p ∧ Antitone q ∧ TauCeti.MajorizedBy p q := by
  rw [antitoneMajorized_def, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin]
  have hfilter (x : Fin n → ℝ) (k : Fin n) :
      ∑ j ∈ Finset.Iic k, x j = ∑ j : Fin n with j ≤ k, x j := by
    congr 1
    ext j
    simp
  refine ⟨fun ⟨hp, hq, hpref, hsum⟩ ↦ ⟨hp, hq, fun k ↦ ?_, hsum⟩,
    fun ⟨hp, hq, hpref, hsum⟩ ↦ ⟨hp, hq, fun k ↦ ?_, hsum⟩⟩
  · rw [TauCeti.decSort_eq_self_of_antitone hp, TauCeti.decSort_eq_self_of_antitone hq,
      hfilter, hfilter]
    exact hpref k
  · have hk := hpref k
    rw [TauCeti.decSort_eq_self_of_antitone hp, TauCeti.decSort_eq_self_of_antitone hq,
      hfilter, hfilter] at hk
    exact hk

/-- Endpoint comparison under antitone majorization: for `0 < n`, `p 0 ≤ q 0` and
`q (n - 1) ≤ p (n - 1)`. -/
theorem antitoneMajorized_endpoints {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ}
    (h : AntitoneMajorized p q) :
    p ⟨0, hn⟩ ≤ q ⟨0, hn⟩ ∧
      q ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  obtain ⟨_, _, hpref, hsum⟩ := antitoneMajorized_def.mp h
  refine ⟨?_, ?_⟩
  · have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ (⟨0, hn⟩ : Fin n)) = {⟨0, hn⟩} := by
      ext j
      simp [Fin.le_def, Fin.ext_iff]
    have h0 := hpref ⟨0, hn⟩
    rw [hset, Finset.sum_singleton, Finset.sum_singleton] at h0
    exact h0
  · set last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1
      have huniv : (Finset.univ : Finset (Fin 1)) = {last} := by
        ext j
        simp [last, Fin.ext_iff]
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton] at hsum
      exact hsum.ge
    · set prev : Fin n := ⟨n - 2, by omega⟩
      have hset : (Finset.univ.filter fun j : Fin n ↦ j ≤ prev) = Finset.univ.erase last := by
        ext j
        rw [Finset.mem_filter, eq_true (Finset.mem_univ j), true_and, Finset.mem_erase,
          and_comm, eq_true (Finset.mem_univ j), true_and, Fin.le_def, ne_eq, Fin.ext_iff]
        dsimp only [prev, last]
        omega
      have hprev := hpref prev
      rw [hset] at hprev
      have hp_split := Finset.add_sum_erase Finset.univ p (Finset.mem_univ last)
      have hq_split := Finset.add_sum_erase Finset.univ q (Finset.mem_univ last)
      linarith

/-- Explicit characterization of antitone majorization on `Fin 2`. -/
theorem antitoneMajorized_fin2_iff {p q : Fin 2 → ℝ} :
    AntitoneMajorized p q ↔
      q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1 := by
  rw [antitoneMajorized_def]
  have h0 : (Finset.univ.filter fun j : Fin 2 ↦ j ≤ 0) = {0} := by decide
  have h1 : (Finset.univ.filter fun j : Fin 2 ↦ j ≤ 1) = Finset.univ := by decide
  constructor
  · rintro ⟨hp, _, hpref, hsum⟩
    have hp01 : p 1 ≤ p 0 := hp (by decide)
    have hq0p0 : p 0 ≤ q 0 := by
      have h := hpref 0
      rw [h0, Finset.sum_singleton, Finset.sum_singleton] at h
      exact h
    have hsum' : p 0 + p 1 = q 0 + q 1 := by simpa [Fin.sum_univ_two] using hsum
    exact ⟨hq0p0, hp01, by linarith, hsum'⟩
  · rintro ⟨hq0p0, hp01, hp1q1, hsum⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun k ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> fin_cases j <;> simp_all; linarith
    · fin_cases k
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 0), p j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 0), q j
        rw [h0, Finset.sum_singleton, Finset.sum_singleton]
        exact hq0p0
      · change (∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 1), p j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 1), q j
        rw [h1, Fin.sum_univ_two, Fin.sum_univ_two]
        exact hsum.le
    · simp [Fin.sum_univ_two, hsum]

end AntitoneMajorization

/-! ### 2. Inductive Majorization Decomposition -/

section InductiveDecomposition

/-- Left reduced `n`-tuple `p*` obtained by dropping the first coordinate `p 0`. -/
def starLeft {n : ℕ} (p : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j ↦ p j.succ

/-- Right reduced `n`-tuple `q*` obtained by merging `q k.castSucc` and `q k.succ` into
`q k.castSucc + q k.succ - p 0` at index `k`. -/
noncomputable def starRight {n : ℕ} (p q : Fin (n + 1) → ℝ) (k : Fin n) : Fin n → ℝ :=
  fun j ↦ if j < k then q j.castSucc else if j = k then q k.castSucc + q k.succ - p 0 else q j.succ

/-- Left `2`-tuple `p'` formed by sorting `{p 0, q k.castSucc + q k.succ - p 0}` in nonincreasing
order. -/
noncomputable def primeLeft {n : ℕ} (p q : Fin (n + 1) → ℝ) (k : Fin n) : Fin 2 → ℝ :=
  if q k.castSucc + q k.succ - p 0 ≤ p 0 then
    ![p 0, q k.castSucc + q k.succ - p 0]
  else
    ![q k.castSucc + q k.succ - p 0, p 0]

/-- Right `2`-tuple `q'` formed by `(q k.castSucc, q k.succ)`. -/
def primeRight {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin n) : Fin 2 → ℝ :=
  ![q k.castSucc, q k.succ]

@[simp, grind =]
theorem starLeft_apply {n : ℕ} (p : Fin (n + 1) → ℝ) (j : Fin n) :
    starLeft p j = p j.succ := rfl

theorem starRight_def {n : ℕ} (p q : Fin (n + 1) → ℝ) (k j : Fin n) :
    starRight p q k j =
      if j < k then q j.castSucc
      else if j = k then q k.castSucc + q k.succ - p 0 else q j.succ := rfl

@[simp]
theorem starRight_apply_lt {n : ℕ} (p q : Fin (n + 1) → ℝ) {k j : Fin n} (h : j < k) :
    starRight p q k j = q j.castSucc := by
  simp [starRight_def, h]

@[simp]
theorem starRight_apply_self {n : ℕ} (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    starRight p q k k = q k.castSucc + q k.succ - p 0 := by
  simp [starRight_def]

@[simp]
theorem starRight_apply_gt {n : ℕ} (p q : Fin (n + 1) → ℝ) {k j : Fin n} (h : k < j) :
    starRight p q k j = q j.succ := by
  simp [starRight_def, h.not_gt, h.ne']

theorem primeLeft_def {n : ℕ} (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    primeLeft p q k =
      if q k.castSucc + q k.succ - p 0 ≤ p 0 then
        ![p 0, q k.castSucc + q k.succ - p 0]
      else
        ![q k.castSucc + q k.succ - p 0, p 0] := rfl

theorem primeRight_def {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin n) :
    primeRight q k = ![q k.castSucc, q k.succ] := rfl

@[simp, grind =]
theorem primeRight_apply_zero {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin n) :
    primeRight q k 0 = q k.castSucc := rfl

@[simp, grind =]
theorem primeRight_apply_one {n : ℕ} (q : Fin (n + 1) → ℝ) (k : Fin n) :
    primeRight q k 1 = q k.succ := rfl

private lemma starRight_antitone {n : ℕ} {p q : Fin (n + 1) → ℝ} (hq : Antitone q) (k : Fin n)
    (hk_ge : p 0 ≤ q k.castSucc) (hk_le : q k.succ ≤ p 0) :
    Antitone (starRight p q k) := by
  intro i j hij
  rcases lt_trichotomy i k with hik | hik | hki <;>
    rcases lt_trichotomy j k with hjk | hjk | hkj
  · rw [starRight_apply_lt p q hik, starRight_apply_lt p q hjk]
    exact hq (Fin.castSucc_le_castSucc_iff.mpr hij)
  · subst hjk
    rw [starRight_apply_lt p q hik, starRight_apply_self]
    linarith [hq (Fin.castSucc_le_castSucc_iff.mpr hij)]
  · rw [starRight_apply_lt p q hik, starRight_apply_gt p q hkj]
    exact hq (Fin.le_def.mpr (by simp; omega))
  · exact absurd (hik ▸ hij) hjk.not_ge
  · subst hik hjk
    exact le_rfl
  · subst hik
    rw [starRight_apply_self, starRight_apply_gt p q hkj]
    linarith [hq (Fin.succ_le_succ_iff.mpr hij)]
  · exact absurd (hki.trans_le hij) hjk.asymm
  · subst hjk
    exact absurd hij hki.not_ge
  · rw [starRight_apply_gt p q hki, starRight_apply_gt p q hkj]
    exact hq (Fin.succ_le_succ_iff.mpr hij)

private lemma sum_Iic_succ_starLeft {n : ℕ} (f : Fin (n + 1) → ℝ) (ℓ : Fin n) :
    ∑ i : Fin (n + 1) with i ≤ ℓ.succ, f i =
      f 0 + ∑ j : Fin n with j ≤ ℓ, starLeft f j := by
  have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.succ) =
      insert 0 ((Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ).map (Fin.succEmb n)) := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_le_succ_iff]
  have hnotmem : (0 : Fin (n + 1)) ∉
      (Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ).map (Fin.succEmb n) := by
    simp
  rw [hset, Finset.sum_insert hnotmem, Finset.sum_map]
  rfl

private lemma sum_Iic_starRight_of_lt {n : ℕ} (p q : Fin (n + 1) → ℝ) {k ℓ : Fin n}
    (hℓk : ℓ < k) :
    ∑ j : Fin n with j ≤ ℓ, starRight p q k j =
      ∑ i : Fin (n + 1) with i ≤ ℓ.castSucc, q i := by
  have hcongr : ∑ j : Fin n with j ≤ ℓ, starRight p q k j =
      ∑ j : Fin n with j ≤ ℓ, q j.castSucc := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact starRight_apply_lt p q ((Finset.mem_filter.mp hj).2.trans_lt hℓk)
  have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.castSucc) =
      (Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ).map Fin.castSuccEmb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    constructor
    · intro hi
      have hin : i.val < n := lt_of_le_of_lt (Fin.le_def.mp hi) ℓ.isLt
      exact ⟨⟨i.val, hin⟩, Fin.le_def.mpr hi, Fin.ext rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact Fin.castSucc_le_castSucc_iff.mpr hj
  rw [hcongr, hset, Finset.sum_map]
  rfl

private lemma sum_Iic_succ_eq_sum_Iic_castSucc_add {n : ℕ} (p : Fin (n + 1) → ℝ) (ℓ : Fin n) :
    ∑ i : Fin (n + 1) with i ≤ ℓ.succ, p i =
      (∑ i : Fin (n + 1) with i ≤ ℓ.castSucc, p i) + p ℓ.succ := by
  have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.succ) =
      insert ℓ.succ (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.castSucc) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    omega
  have hnotmem : ℓ.succ ∉ (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.castSucc) := by
    simp [Fin.le_def]
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma sum_Iic_starRight_of_le {n : ℕ} (p q : Fin (n + 1) → ℝ) {k ℓ : Fin n}
    (hkℓ : k ≤ ℓ) :
    p 0 + ∑ j : Fin n with j ≤ ℓ, starRight p q k j =
      ∑ i : Fin (n + 1) with i ≤ ℓ.succ, q i := by
  set S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkℓ⟩
  have hsplit : ∑ j ∈ S, starRight p q k j =
      (q k.castSucc + q k.succ - p 0) + ∑ j ∈ S.erase k, q (k.succ.succAbove j) := by
    rw [← Finset.add_sum_erase S (starRight p q k) hkS, starRight_apply_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [starRight_apply_lt p q hlt,
        Fin.succAbove_of_castSucc_lt k.succ j (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
    · rw [starRight_apply_gt p q hgt,
        Fin.succAbove_of_le_castSucc k.succ j (Fin.succ_le_castSucc_iff.mpr hgt)]
  let emb : Fin n ↪ Fin (n + 1) := ⟨k.succ.succAbove, Fin.succAbove_right_injective⟩
  have hemb (x : Fin n) : emb x = k.succ.succAbove x := rfl
  have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ.succ) =
      insert k.succ (insert (emb k) ((S.erase k).map emb)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, hemb, S, Finset.mem_erase]
    rcases eq_or_ne i k.succ with rfl | hik
    · simp [Fin.succ_le_succ_iff.mpr hkℓ]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
      have hne_succ : k.succ.succAbove j ≠ k.succ := Fin.succAbove_ne k.succ j
      simp only [hne_succ, Fin.succAbove_right_injective.eq_iff, exists_eq_right, false_or]
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · have hlt' : j.castSucc < k.succ := Fin.castSucc_lt_succ_iff.mpr hjk.le
        have hle1 : j.castSucc ≤ ℓ.succ :=
          Fin.le_def.mpr (by simp; have := Fin.le_def.mp (hjk.le.trans hkℓ); omega)
        have hle2 : j ≤ ℓ := hjk.le.trans hkℓ
        simp [Fin.succAbove_of_castSucc_lt k.succ j hlt', hle1, hle2, hjk.ne]
      · have hle_self : j.castSucc ≤ ℓ.succ :=
          Fin.le_def.mpr
            (by simp only [Fin.val_castSucc, Fin.val_succ]; have := Fin.le_def.mp hkℓ; omega)
        simp [Fin.succAbove_of_castSucc_lt j.succ j Fin.castSucc_lt_succ, hle_self]
      · have hle' : k.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hkj
        simp [Fin.succAbove_of_le_castSucc k.succ j hle', Fin.succ_le_succ_iff, hkj.ne']
  have hnotmem1 : emb k ∉ (S.erase k).map emb := by simp
  have hne_cs : k.succ ≠ k.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
  have hnotmem2 : k.succ ∉ insert (emb k) ((S.erase k).map emb) := by
    simp [hemb, Fin.succAbove_ne, hne_cs]
  have hembk : q (emb k) = q k.castSucc := by
    rw [hemb, Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ]
  rw [hset, Finset.sum_insert hnotmem2, Finset.sum_insert hnotmem1, Finset.sum_map, hembk,
    hsplit]
  simp only [hemb]
  ring

private lemma sum_univ_starRight {n : ℕ} (f : ℝ → ℝ) (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    (∑ j ∈ Finset.univ.erase k, f (starRight p q k j)) +
        (f (q k.castSucc) + f (q k.succ)) =
      ∑ i : Fin (n + 1), f (q i) := by
  have hcongr : ∑ j ∈ Finset.univ.erase k, f (starRight p q k j) =
      ∑ j ∈ Finset.univ.erase k, f (q (k.succ.succAbove j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [starRight_apply_lt p q hlt,
        Fin.succAbove_of_castSucc_lt k.succ j (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
    · rw [starRight_apply_gt p q hgt,
        Fin.succAbove_of_le_castSucc k.succ j (Fin.succ_le_castSucc_iff.mpr hgt)]
  have hk_above : k.succ.succAbove k = k.castSucc :=
    Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
  rw [hcongr]
  calc (∑ j ∈ Finset.univ.erase k, f (q (k.succ.succAbove j))) +
        (f (q k.castSucc) + f (q k.succ))
      = f (q k.succ) + (f (q (k.succ.succAbove k)) +
          ∑ j ∈ Finset.univ.erase k, f (q (k.succ.succAbove j))) := by
        rw [hk_above]; ring
    _ = f (q k.succ) + ∑ j : Fin n, f (q (k.succ.succAbove j)) := by
        rw [Finset.add_sum_erase Finset.univ (fun j ↦ f (q (k.succ.succAbove j)))
          (Finset.mem_univ k)]
    _ = ∑ i : Fin (n + 1), f (q i) :=
        (Fin.sum_univ_succAbove (fun i ↦ f (q i)) k.succ).symm

/-- Inductive majorization decomposition: if `p ≺ q` on `Fin (n + 1)` with `2 ≤ n` and `k : Fin n`
brackets `p 0` between `q k.succ` and `q k.castSucc`, then `starLeft p ≺ starRight p q k` and
`primeLeft p q k ≺ primeRight q k`. -/
theorem lemma1_star_prime {n : ℕ} (hn : 2 ≤ n) {p q : Fin (n + 1) → ℝ}
    (hpq : AntitoneMajorized p q) (k : Fin n)
    (hk_ge : p 0 ≤ q k.castSucc) (hk_le : q k.succ ≤ p 0) :
    AntitoneMajorized (starLeft p) (starRight p q k) ∧
      AntitoneMajorized (primeLeft p q k) (primeRight q k) := by
  obtain ⟨hp, hq, hpref, hsum⟩ := antitoneMajorized_def.mp hpq
  refine ⟨antitoneMajorized_def.mpr ⟨?_, starRight_antitone hq k hk_ge hk_le, fun ℓ ↦ ?_, ?_⟩,
    antitoneMajorized_fin2_iff.mpr ?_⟩
  · intro i j hij
    exact hp (Fin.succ_le_succ_iff.mpr hij)
  · rcases lt_or_ge ℓ k with hℓk | hkℓ
    · rw [sum_Iic_starRight_of_lt p q hℓk]
      have h1 := sum_Iic_succ_starLeft p ℓ
      rw [sum_Iic_succ_eq_sum_Iic_castSucc_add p ℓ] at h1
      have hpℓ : p ℓ.succ ≤ p 0 := hp (Fin.zero_le ℓ.succ)
      linarith [hpref ℓ.castSucc]
    · have h1 := sum_Iic_succ_starLeft p ℓ
      have h2 := sum_Iic_starRight_of_le p q hkℓ
      linarith [hpref ℓ.succ]
  · have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_two hn
    set ℓ_last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    have hk_le_last : k ≤ ℓ_last := Fin.le_def.mpr (by simp [ℓ_last]; omega)
    have h1 := sum_Iic_succ_starLeft p ℓ_last
    have h2 := sum_Iic_starRight_of_le p q hk_le_last
    have huniv_n : (Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ_last) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, ℓ_last]
      omega
    have huniv_succ :
        (Finset.univ.filter fun i : Fin (n + 1) ↦ i ≤ ℓ_last.succ) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def,
        Fin.val_succ, ℓ_last]
      omega
    rw [huniv_n, huniv_succ] at h1 h2
    linarith
  · rw [primeLeft_def]
    split_ifs with hle <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      primeRight_apply_zero, primeRight_apply_one]
    · exact ⟨hk_ge, hle, by linarith, by ring⟩
    · have hlt : p 0 < q k.castSucc + q k.succ - p 0 := lt_of_not_ge hle
      exact ⟨by linarith, hlt.le, hk_le, by ring⟩

/-- Existence of a valid splitting index `k : Fin n` for `AntitoneMajorized p q` when `2 ≤ n`,
obtained by taking the minimal `k` with `q k.succ ≤ p 0`. -/
theorem exists_lemma1_step {n : ℕ} (hn : 2 ≤ n) {p q : Fin (n + 1) → ℝ}
    (hpq : AntitoneMajorized p q) :
    ∃ k : Fin n, p 0 ≤ q k.castSucc ∧ q k.succ ≤ p 0 ∧
      AntitoneMajorized (starLeft p) (starRight p q k) ∧
      AntitoneMajorized (primeLeft p q k) (primeRight q k) := by
  have hn_pos : 0 < n := by omega
  have hend := antitoneMajorized_endpoints (Nat.succ_pos n) hpq
  set S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ q k.succ ≤ p 0
  have hS : S.Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hlast : (⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ : Fin n).succ =
        ⟨Nat.succ n - 1, Nat.sub_lt (Nat.succ_pos n) zero_lt_one⟩ :=
      Fin.ext (by simp; omega)
    rw [hlast]
    exact hend.2.trans (hpq.1 (Fin.zero_le _))
  set k : Fin n := S.min' hS
  have hk_le : q k.succ ≤ p 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hk_ge : p 0 ≤ q k.castSucc := by
    rcases eq_or_ne k ⟨0, hn_pos⟩ with hk0 | hk0
    · have hcast0 : k.castSucc = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by simp [hk0])
      rw [hcast0]
      exact hend.1
    · have hk_val_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      set k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk'lt : k' < k := Fin.lt_def.mpr (by simp [k']; omega)
      have hk'notS : k' ∉ S := fun hmem ↦ hk'lt.not_ge (S.min'_le k' hmem)
      have hk'gt : p 0 < q k'.succ := by
        simpa [S] using hk'notS
      have hsucc_eq : k'.succ = k.castSucc := by
        ext
        simp [k']
        omega
      rw [← hsucc_eq]
      exact hk'gt.le
  exact ⟨k, hk_ge, hk_le, lemma1_star_prime hn hpq k hk_ge hk_le⟩

/-- Convexity preserves coordinate membership in `starRight p q k`. -/
theorem starRight_mem_of_convex {n : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {p q : Fin (n + 1) → ℝ} (hqI : ∀ i, q i ∈ I) (k : Fin n)
    (hk_ge : p 0 ≤ q k.castSucc) (hk_le : q k.succ ≤ p 0) :
    ∀ j, starRight p q k j ∈ I := by
  intro j
  rcases lt_trichotomy j k with hjk | hjk | hkj
  · rw [starRight_apply_lt p q hjk]
    exact hqI j.castSucc
  · subst hjk
    rw [starRight_apply_self]
    exact hI.ordConnected.out (hqI j.succ) (hqI j.castSucc) ⟨by linarith, by linarith⟩
  · rw [starRight_apply_gt p q hkj]
    exact hqI j.succ

/-- Convexity preserves coordinate membership in `primeLeft p q k`. -/
theorem primeLeft_mem_of_convex {n : ℕ} {I : Set ℝ} (hI : Convex ℝ I)
    {p q : Fin (n + 1) → ℝ} (hpI : ∀ i, p i ∈ I) (hqI : ∀ i, q i ∈ I) (k : Fin n)
    (hk_ge : p 0 ≤ q k.castSucc) (hk_le : q k.succ ≤ p 0) :
    ∀ j, primeLeft p q k j ∈ I := by
  have hmid : q k.castSucc + q k.succ - p 0 ∈ I :=
    hI.ordConnected.out (hqI k.succ) (hqI k.castSucc) ⟨by linarith, by linarith⟩
  intro j
  rw [primeLeft_def]
  split_ifs <;> fin_cases j
  · exact hpI 0
  · exact hmid
  · exact hmid
  · exact hpI 0

/-- Strictness preservation: if `p` and `q` are antitone and distinct, then at least one of the
two reduced pairs `(starLeft p, starRight p q k)` or `(primeLeft p q k, primeRight q k)` is
distinct. -/
theorem strict_of_ne_of_lemma1 {n : ℕ} {p q : Fin (n + 1) → ℝ}
    (hp : Antitone p) (hq : Antitone q) (k : Fin n)
    (hk_ge : p 0 ≤ q k.castSucc) (hk_le : q k.succ ≤ p 0) (hne : p ≠ q) :
    starLeft p ≠ starRight p q k ∨ primeLeft p q k ≠ primeRight q k := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hstar, hprime⟩
  have h0_cases : p 0 = q k.castSucc ∨ p 0 = q k.succ := by
    rw [primeLeft_def] at hprime
    split_ifs at hprime
    · left
      exact le_antisymm hk_ge (by simpa using (congr_fun hprime 0).ge)
    · right
      exact (le_antisymm hk_le (by simpa using (congr_fun hprime 1).le)).symm
  have hn_pos : 0 < n := k.pos
  have h1_lt : 1 < n + 1 := Nat.succ_lt_succ hn_pos
  have hsucc1 : (⟨0, hn_pos⟩ : Fin n).succ = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt h1_lt])
  have hcast0 : (⟨0, hn_pos⟩ : Fin n).castSucc = 0 := Fin.ext (by simp)
  have hp01 : p 1 ≤ p 0 := hp (Fin.zero_le 1)
  have hq01 : q 1 ≤ q 0 := hq (Fin.zero_le 1)
  have hq0k : q k.castSucc ≤ q 0 := hq (Fin.zero_le k.castSucc)
  have hp0q0 : p 0 = q 0 := by
    rcases h0_cases with h0k | h0k1
    · rcases eq_or_ne k ⟨0, hn_pos⟩ with hk0 | hk0
      · subst hk0
        rwa [← hcast0]
      · have hk_val_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hlt0 : (⟨0, hn_pos⟩ : Fin n) < k := Fin.lt_def.mpr hk_val_pos
        have h1 := congr_fun hstar ⟨0, hn_pos⟩
        rw [starLeft_apply, starRight_apply_lt p q hlt0, hsucc1, hcast0] at h1
        linarith
    · rcases eq_or_ne k ⟨0, hn_pos⟩ with hk0 | hk0
      · have h1 := congr_fun hstar ⟨0, hn_pos⟩
        rw [starLeft_apply, hk0, starRight_apply_self, hcast0, hsucc1] at h1
        rw [hk0, hsucc1] at h0k1
        linarith
      · have hk_val_pos : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hlt0 : (⟨0, hn_pos⟩ : Fin n) < k := Fin.lt_def.mpr hk_val_pos
        have h1 := congr_fun hstar ⟨0, hn_pos⟩
        rw [starLeft_apply, starRight_apply_lt p q hlt0, hsucc1, hcast0] at h1
        have hqkk1 : q k.succ ≤ q k.castSucc := hq (Fin.castSucc_le_succ k)
        linarith
  have hp0qk : p 0 = q k.castSucc := by linarith
  have hq_const : ∀ i : Fin (n + 1), i ≤ k.castSucc → q i = p 0 := fun i hik ↦ by
    have hi0 : q i ≤ q 0 := hq (Fin.zero_le i)
    have hik' : q k.castSucc ≤ q i := hq hik
    linarith
  apply hne
  ext i
  induction i using Fin.cases with
  | zero => exact hp0q0
  | succ j =>
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have h1 := congr_fun hstar j
      rw [starLeft_apply, starRight_apply_lt p q hjk] at h1
      have hjc : j.castSucc ≤ k.castSucc := Fin.castSucc_le_castSucc_iff.mpr hjk.le
      have hjs : j.succ ≤ k.castSucc := by
        rw [Fin.le_def]
        simp only [Fin.val_succ, Fin.val_castSucc, Order.add_one_le_iff, Fin.val_fin_lt]
        exact hjk
      rw [h1, hq_const j.castSucc hjc, hq_const j.succ hjs]
    · have h1 := congr_fun hstar j
      rw [starLeft_apply, starRight_apply_self] at h1
      linarith
    · have h1 := congr_fun hstar j
      rwa [starLeft_apply, starRight_apply_gt p q hkj] at h1

private lemma prod_univ_starRight {n : ℕ} (Φ : ℝ → ℝ) (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    (∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j)) *
        (Φ (q k.castSucc) * Φ (q k.succ)) =
      ∏ i : Fin (n + 1), Φ (q i) := by
  have hcongr : ∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j) =
      ∏ j ∈ Finset.univ.erase k, Φ (q (k.succ.succAbove j)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [starRight_apply_lt p q hlt,
        Fin.succAbove_of_castSucc_lt k.succ j (Fin.castSucc_lt_succ_iff.mpr hlt.le)]
    · rw [starRight_apply_gt p q hgt,
        Fin.succAbove_of_le_castSucc k.succ j (Fin.succ_le_castSucc_iff.mpr hgt)]
  have hk_above : k.succ.succAbove k = k.castSucc :=
    Fin.succAbove_of_castSucc_lt k.succ k Fin.castSucc_lt_succ
  rw [hcongr]
  calc (∏ j ∈ Finset.univ.erase k, Φ (q (k.succ.succAbove j))) *
        (Φ (q k.castSucc) * Φ (q k.succ))
      = Φ (q k.succ) * (Φ (q (k.succ.succAbove k)) *
          ∏ j ∈ Finset.univ.erase k, Φ (q (k.succ.succAbove j))) := by
        rw [hk_above]; ring
    _ = Φ (q k.succ) * ∏ j : Fin n, Φ (q (k.succ.succAbove j)) := by
        rw [Finset.mul_prod_erase Finset.univ (fun j ↦ Φ (q (k.succ.succAbove j)))
          (Finset.mem_univ k)]
    _ = ∏ i : Fin (n + 1), Φ (q i) :=
        (Fin.prod_univ_succAbove (fun i ↦ Φ (q i)) k.succ).symm

/-- Multiplicative difference decomposition along `(starLeft p, starRight p q k)` and
`(primeLeft p q k, primeRight q k)`. -/
theorem prod_sub_prod_decomp {n : ℕ} (Φ : ℝ → ℝ) (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    (∏ j : Fin (n + 1), Φ (p j)) - (∏ j : Fin (n + 1), Φ (q j)) =
      Φ (p 0) *
          ((∏ j : Fin n, Φ (starLeft p j)) - (∏ j : Fin n, Φ (starRight p q k j))) +
        (∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j)) *
          ((∏ j : Fin 2, Φ (primeLeft p q k j)) - (∏ j : Fin 2, Φ (primeRight q k j))) := by
  have hp_prod : ∏ j : Fin (n + 1), Φ (p j) =
      Φ (p 0) * ∏ j : Fin n, Φ (starLeft p j) :=
    Fin.prod_univ_succ (fun j ↦ Φ (p j))
  have hstarR_prod : ∏ j : Fin n, Φ (starRight p q k j) =
      Φ (q k.castSucc + q k.succ - p 0) *
        ∏ j ∈ Finset.univ.erase k, Φ (starRight p q k j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Φ (starRight p q k j)) (Finset.mem_univ k),
      starRight_apply_self]
  have hprimeL_prod : ∏ j : Fin 2, Φ (primeLeft p q k j) =
      Φ (p 0) * Φ (q k.castSucc + q k.succ - p 0) := by
    rw [primeLeft_def]
    split_ifs <;> simp [Fin.prod_univ_two, mul_comm]
  have hprimeR_prod : ∏ j : Fin 2, Φ (primeRight q k j) =
      Φ (q k.castSucc) * Φ (q k.succ) := by
    simp [Fin.prod_univ_two]
  have hq_prod := prod_univ_starRight Φ p q k
  rw [hp_prod, hstarR_prod, hprimeL_prod, hprimeR_prod, ← hq_prod]
  ring

end InductiveDecomposition

/-! ### 3. Abstract Closure Criterion -/

section AbstractCriterion

/-- One-step algebraic closure helper: if a predicate `P` on `ℝ → ℝ` is closed under three binary
operations `op₁`, `op₂`, `op₃`, and `y_np1 = op₂ (op₁ A y_prime) (op₃ y_star B)` where
`A`, `B`, `y_prime`, `y_star` satisfy `P`, then `y_np1` satisfies `P`. -/
theorem lemma2_crit_step (P : (ℝ → ℝ) → Prop)
    (op₁ op₂ op₃ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ))
    (hop₁ : ∀ f g, P f → P g → P (op₁ f g))
    (hop₂ : ∀ f g, P f → P g → P (op₂ f g))
    (hop₃ : ∀ f g, P f → P g → P (op₃ f g))
    (A B y_prime y_star y_np1 : ℝ → ℝ)
    (hdecomp : y_np1 = op₂ (op₁ A y_prime) (op₃ y_star B))
    (hA : P A) (hB : P B) (hprime : P y_prime) (hstar : P y_star) :
    P y_np1 := by
  rw [hdecomp]
  exact hop₂ (op₁ A y_prime) (op₃ y_star B)
    (hop₁ A y_prime hA hprime) (hop₃ y_star B hstar hB)

/-- Inductive abstract closure criterion: if a predicate `P` on `ℝ → ℝ` is closed under three
binary operations `op₁`, `op₂`, `op₃`, `y p q` satisfies `P` for all antitone-majorized `2`-tuples
in a convex set `I`, and every antitone-majorized `(m + 1)`-tuple (`2 ≤ m`) decomposes via `op₁`,
`op₂`, `op₃` into `y` on `(primeLeft p q k, primeRight q k)` and `(starLeft p, starRight p q k)`
with factors `A`, `B` satisfying `P` at any bracketing index `k`, then `P (y p q)` holds for all
`n ≥ 2` and all antitone-majorized `n`-tuples in `I`. -/
theorem lemma2_crit {I : Set ℝ} (hI : Convex ℝ I) (P : (ℝ → ℝ) → Prop)
    (op₁ op₂ op₃ : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ))
    (hop₁ : ∀ f g, P f → P g → P (op₁ f g))
    (hop₂ : ∀ f g, P f → P g → P (op₂ f g))
    (hop₃ : ∀ f g, P f → P g → P (op₃ f g))
    (y : ∀ {n : ℕ}, (Fin n → ℝ) → (Fin n → ℝ) → (ℝ → ℝ))
    (hbase : ∀ {p q : Fin 2 → ℝ}, (∀ j, p j ∈ I) → (∀ j, q j ∈ I) →
      AntitoneMajorized p q → P (y p q))
    (hstep : ∀ {m : ℕ} (_ : 2 ≤ m) {p q : Fin (m + 1) → ℝ},
      (∀ j, p j ∈ I) → (∀ j, q j ∈ I) → AntitoneMajorized p q →
      ∀ (k : Fin m), p 0 ≤ q k.castSucc → q k.succ ≤ p 0 →
      ∃ A B : ℝ → ℝ, P A ∧ P B ∧
        y p q = op₂ (op₁ A (y (primeLeft p q k) (primeRight q k)))
          (op₃ (y (starLeft p) (starRight p q k)) B))
    {n : ℕ} (hn : 2 ≤ n) {p q : Fin n → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) :
    P (y p q) := by
  induction n, hn using Nat.le_induction with
  | base => exact hbase hpI hqI hpq
  | succ m hm ih =>
    obtain ⟨k, hk_ge, hk_le, hstar, hprime⟩ := exists_lemma1_step hm hpq
    obtain ⟨A, B, hA, hB, hdecomp⟩ := hstep hm hpI hqI hpq k hk_ge hk_le
    have hstarL_I : ∀ j : Fin m, starLeft p j ∈ I := fun j ↦ hpI j.succ
    have hstarR_I : ∀ j : Fin m, starRight p q k j ∈ I :=
      starRight_mem_of_convex hI hqI k hk_ge hk_le
    have hprimeL_I : ∀ j : Fin 2, primeLeft p q k j ∈ I :=
      primeLeft_mem_of_convex hI hpI hqI k hk_ge hk_le
    have hprimeR_I : ∀ j : Fin 2, primeRight q k j ∈ I := fun j ↦ by
      fin_cases j
      · exact hqI k.castSucc
      · exact hqI k.succ
    exact lemma2_crit_step P op₁ op₂ op₃ hop₁ hop₂ hop₃ A B
      (y (primeLeft p q k) (primeRight q k)) (y (starLeft p) (starRight p q k)) (y p q)
      hdecomp hA hB (hbase hprimeL_I hprimeR_I hprime) (ih hstarL_I hstarR_I hstar)

end AbstractCriterion

/-! ### 4. Hardy–Littlewood–Pólya Convexity Inequalities -/

section HardyLittlewoodPolya

private lemma hardyLittlewoodPolya_fin2_interior {I : Set ℝ} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ I φ) {p q : Fin 2 → ℝ} (hqI : ∀ j, q j ∈ I)
    (hq0p0 : p 0 < q 0) (hp01 : p 1 ≤ p 0) (hp1q1 : q 1 < p 1)
    (hsum : p 0 + p 1 = q 0 + q 1) :
    φ (p 0) + φ (p 1) ≤ φ (q 0) + φ (q 1) := by
  have hpos : 0 < q 0 - q 1 := by linarith
  set t : ℝ := (p 0 - q 1) / (q 0 - q 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have h1t0 : 0 ≤ 1 - t := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (by linarith) hpos.le
  have hsum_t : t + (1 - t) = 1 := add_sub_cancel t 1
  have hsum_t' : (1 - t) + t = 1 := sub_add_cancel 1 t
  have hp0_comb : p 0 = t • q 0 + (1 - t) • q 1 := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hp1_eq : p 1 = q 0 + q 1 - p 0 := by linarith
  have hp1_comb : p 1 = (1 - t) • q 0 + t • q 1 := by
    rw [hp1_eq]
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hφ0 : φ (p 0) ≤ t * φ (q 0) + (1 - t) * φ (q 1) := by
    rw [hp0_comb]
    simpa only [smul_eq_mul] using hconv.2 (hqI 0) (hqI 1) ht0 h1t0 hsum_t
  have hφ1 : φ (p 1) ≤ (1 - t) * φ (q 0) + t * φ (q 1) := by
    rw [hp1_comb]
    simpa only [smul_eq_mul] using hconv.2 (hqI 0) (hqI 1) h1t0 ht0 hsum_t'
  linarith

private lemma hardyLittlewoodPolya_fin2 {I : Set ℝ} (hI : Convex ℝ I) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ I) (hconv : ConvexOn ℝ I φ) {p q : Fin 2 → ℝ}
    (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) :
    ∑ j : Fin 2, φ (p j) ≤ ∑ j : Fin 2, φ (q j) := by
  obtain ⟨hq0p0, hp01, hp1q1, hsum⟩ := antitoneMajorized_fin2_iff.mp hpq
  simp only [Fin.sum_univ_two]
  rcases eq_or_lt_of_le (show q 1 ≤ q 0 by linarith) with hq_eq | hq_lt
  · have hp0_eq : p 0 = q 0 := by linarith
    have hp1_eq : p 1 = q 1 := by linarith
    rw [hp0_eq, hp1_eq]
  · set ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    set μ : ℝ := (q 0 + q 1) / 2
    set p₀ : ℕ → ℝ := fun m ↦ (1 - ε m) * p 0 + ε m * μ
    set p₁ : ℕ → ℝ := fun m ↦ (1 - ε m) * p 1 + ε m * μ
    have hε_pos : ∀ m : ℕ, 0 < ε m := fun m ↦ by positivity
    have hε_lt : ∀ m : ℕ, ε m < 1 := fun m ↦ by
      rw [div_lt_one (by positivity)]
      linarith
    have hbound : ∀ m : ℕ, φ (p₀ m) + φ (p₁ m) ≤ φ (q 0) + φ (q 1) := fun m ↦ by
      have h1 : 0 < ε m := hε_pos m
      have h2 : 0 < 1 - ε m := sub_pos.mpr (hε_lt m)
      have hp₀_lt : p₀ m < q 0 := by
        have hsub : q 0 - p₀ m = (1 - ε m) * (q 0 - p 0) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₀, μ]; ring
        have ha : 0 ≤ (1 - ε m) * (q 0 - p 0) := mul_nonneg h2.le (by linarith)
        have hb : 0 < ε m * ((q 0 - q 1) / 2) := mul_pos h1 (by linarith)
        linarith
      have hp₁_gt : q 1 < p₁ m := by
        have hsub : p₁ m - q 1 = (1 - ε m) * (p 1 - q 1) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₁, μ]; ring
        have ha : 0 ≤ (1 - ε m) * (p 1 - q 1) := mul_nonneg h2.le (by linarith)
        have hb : 0 < ε m * ((q 0 - q 1) / 2) := mul_pos h1 (by linarith)
        linarith
      have hp₀₁_le : p₁ m ≤ p₀ m := by
        have hsub : p₀ m - p₁ m = (1 - ε m) * (p 0 - p 1) := by simp only [p₀, p₁]; ring
        have ha : 0 ≤ (1 - ε m) * (p 0 - p 1) := mul_nonneg h2.le (by linarith)
        linarith
      have hsum_m : p₀ m + p₁ m = q 0 + q 1 := by
        calc p₀ m + p₁ m
            = (1 - ε m) * (p 0 + p 1) + ε m * (q 0 + q 1) := by simp only [p₀, p₁, μ]; ring
          _ = q 0 + q 1 := by rw [hsum]; ring
      exact hardyLittlewoodPolya_fin2_interior hconv hqI (p := ![p₀ m, p₁ m])
        hp₀_lt hp₀₁_le hp₁_gt hsum_m
    have hp₀_mem : ∀ m : ℕ, p₀ m ∈ I := fun m ↦ by
      have h1 : 0 < ε m := hε_pos m
      have h2 : 0 < 1 - ε m := sub_pos.mpr (hε_lt m)
      have hlo : q 1 ≤ p₀ m := by
        have hsub : p₀ m - q 1 = (1 - ε m) * (p 0 - q 1) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₀, μ]; ring
        nlinarith
      have hhi : p₀ m ≤ q 0 := by
        have hsub : q 0 - p₀ m = (1 - ε m) * (q 0 - p 0) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₀, μ]; ring
        nlinarith
      exact hI.ordConnected.out (hqI 1) (hqI 0) ⟨hlo, hhi⟩
    have hp₁_mem : ∀ m : ℕ, p₁ m ∈ I := fun m ↦ by
      have h1 : 0 < ε m := hε_pos m
      have h2 : 0 < 1 - ε m := sub_pos.mpr (hε_lt m)
      have hlo : q 1 ≤ p₁ m := by
        have hsub : p₁ m - q 1 = (1 - ε m) * (p 1 - q 1) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₁, μ]; ring
        nlinarith
      have hhi : p₁ m ≤ q 0 := by
        have hsub : q 0 - p₁ m = (1 - ε m) * (q 0 - p 1) + ε m * ((q 0 - q 1) / 2) := by
          simp only [p₁, μ]; ring
        nlinarith
      exact hI.ordConnected.out (hqI 1) (hqI 0) ⟨hlo, hhi⟩
    have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hp₀_lim : Filter.Tendsto p₀ Filter.atTop (nhds (p 0)) := by
      have hlim : Filter.Tendsto (fun m ↦ (1 - ε m) * p 0 + ε m * μ) Filter.atTop
          (nhds ((1 - 0) * p 0 + 0 * μ)) :=
        ((tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds).add
          (hε_lim.mul tendsto_const_nhds)
      simpa using hlim
    have hp₁_lim : Filter.Tendsto p₁ Filter.atTop (nhds (p 1)) := by
      have hlim : Filter.Tendsto (fun m ↦ (1 - ε m) * p 1 + ε m * μ) Filter.atTop
          (nhds ((1 - 0) * p 1 + 0 * μ)) :=
        ((tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds).add
          (hε_lim.mul tendsto_const_nhds)
      simpa using hlim
    have hφ₀_lim : Filter.Tendsto (fun m ↦ φ (p₀ m)) Filter.atTop (nhds (φ (p 0))) :=
      (hcont (p 0) (hpI 0)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₀_lim
          (Filter.Eventually.of_forall hp₀_mem))
    have hφ₁_lim : Filter.Tendsto (fun m ↦ φ (p₁ m)) Filter.atTop (nhds (φ (p 1))) :=
      (hcont (p 1) (hpI 1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp₁_lim
          (Filter.Eventually.of_forall hp₁_mem))
    exact le_of_tendsto (hφ₀_lim.add hφ₁_lim) (Filter.Eventually.of_forall hbound)

private lemma sum_sub_sum_decomp {n : ℕ} (φ : ℝ → ℝ) (p q : Fin (n + 1) → ℝ) (k : Fin n) :
    (∑ j : Fin (n + 1), φ (p j)) - (∑ j : Fin (n + 1), φ (q j)) =
      ((∑ j : Fin 2, φ (primeLeft p q k j)) - (∑ j : Fin 2, φ (primeRight q k j))) +
        ((∑ j : Fin n, φ (starLeft p j)) - (∑ j : Fin n, φ (starRight p q k j))) := by
  have hp_sum : ∑ j : Fin (n + 1), φ (p j) =
      φ (p 0) + ∑ j : Fin n, φ (starLeft p j) :=
    Fin.sum_univ_succ (fun j ↦ φ (p j))
  have hstarR_sum : ∑ j : Fin n, φ (starRight p q k j) =
      φ (q k.castSucc + q k.succ - p 0) +
        ∑ j ∈ Finset.univ.erase k, φ (starRight p q k j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ φ (starRight p q k j)) (Finset.mem_univ k),
      starRight_apply_self]
  have hprimeL_sum : ∑ j : Fin 2, φ (primeLeft p q k j) =
      φ (p 0) + φ (q k.castSucc + q k.succ - p 0) := by
    rw [primeLeft_def]
    split_ifs <;> simp [Fin.sum_univ_two, add_comm]
  have hprimeR_sum : ∑ j : Fin 2, φ (primeRight q k j) =
      φ (q k.castSucc) + φ (q k.succ) := by
    simp [Fin.sum_univ_two]
  have hq_sum := sum_univ_starRight φ p q k
  linarith

/-- **Hardy–Littlewood–Pólya inequality** for antitone majorization: if `φ` is continuous and
convex on a convex set `I ⊆ ℝ` containing the coordinates of `p, q : Fin n → ℝ` (`2 ≤ n`) with
`AntitoneMajorized p q`, then `∑ j, φ (p j) ≤ ∑ j, φ (q j)`. -/
theorem hardyLittlewoodPolya_ineq {I : Set ℝ} (hI : Convex ℝ I) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ I) (hconv : ConvexOn ℝ I φ) {n : ℕ} (hn : 2 ≤ n)
    {p q : Fin n → ℝ} (hpI : ∀ j, p j ∈ I) (hqI : ∀ j, q j ∈ I)
    (hpq : AntitoneMajorized p q) :
    ∑ j, φ (p j) ≤ ∑ j, φ (q j) := by
  induction n, hn using Nat.le_induction with
  | base => exact hardyLittlewoodPolya_fin2 hI hcont hconv hpI hqI hpq
  | succ m hm ih =>
    obtain ⟨k, hk_ge, hk_le, hstar, hprime⟩ := exists_lemma1_step hm hpq
    have hstarL_I : ∀ j : Fin m, starLeft p j ∈ I := fun j ↦ hpI j.succ
    have hstarR_I : ∀ j : Fin m, starRight p q k j ∈ I :=
      starRight_mem_of_convex hI hqI k hk_ge hk_le
    have hprimeL_I : ∀ j : Fin 2, primeLeft p q k j ∈ I :=
      primeLeft_mem_of_convex hI hpI hqI k hk_ge hk_le
    have hprimeR_I : ∀ j : Fin 2, primeRight q k j ∈ I := fun j ↦ by
      fin_cases j <;> simp [hqI k.castSucc, hqI k.succ]
    have hle_star : ∑ j : Fin m, φ (starLeft p j) ≤ ∑ j : Fin m, φ (starRight p q k j) :=
      ih hstarL_I hstarR_I hstar
    have hle_prime : ∑ j : Fin 2, φ (primeLeft p q k j) ≤
        ∑ j : Fin 2, φ (primeRight q k j) :=
      hardyLittlewoodPolya_fin2 hI hcont hconv hprimeL_I hprimeR_I hprime
    linarith [sum_sub_sum_decomp φ p q k]

/-- **Hardy–Littlewood–Pólya inequality** for general (unsorted) majorization `TauCeti.MajorizedBy`:
if `φ` is convex on a set `I` containing all coordinates of `q` and `TauCeti.MajorizedBy p q`,
then `∑ j, φ (p j) ≤ ∑ j, φ (q j)`. -/
theorem hardyLittlewoodPolya_of_majorizedBy {I : Set ℝ} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ I φ) {n : ℕ} {p q : Fin n → ℝ}
    (hqI : ∀ j, q j ∈ I) (hpq : TauCeti.MajorizedBy p q) :
    ∑ j, φ (p j) ≤ ∑ j, φ (q j) :=
  hpq.sum_comp_le_of_convexOn hconv hqI

/-- **Strict Hardy–Littlewood–Pólya inequality** for strictly convex functions under
`AntitoneMajorized`: if `φ` is strictly convex on a convex set `I` containing all coordinates of
`q`, `AntitoneMajorized p q`, and `p ≠ q`, then `∑ j, φ (p j) < ∑ j, φ (q j)`. -/
theorem sum_comp_lt_of_antitoneMajorized_strictConvexOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ I φ) {n : ℕ} {p q : Fin n → ℝ}
    (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) (hne : p ≠ q) :
    ∑ j, φ (p j) < ∑ j, φ (q j) := by
  obtain ⟨hp, hq, hmaj⟩ := antitoneMajorized_iff_majorizedBy.mp hpq
  exact hmaj.sum_comp_lt_of_strictConvexOn hconv hqI (by
    rwa [TauCeti.decSort_eq_self_of_antitone hp, TauCeti.decSort_eq_self_of_antitone hq])

/-- **Strict Hardy–Littlewood–Pólya inequality** for strictly concave functions under
`AntitoneMajorized`: if `φ` is strictly concave on a convex set `I` containing all coordinates of
`q`, `AntitoneMajorized p q`, and `p ≠ q`, then `∑ j, φ (q j) < ∑ j, φ (p j)`. -/
theorem sum_comp_gt_of_antitoneMajorized_strictConcaveOn {I : Set ℝ} {φ : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ I φ) {n : ℕ} {p q : Fin n → ℝ}
    (hqI : ∀ j, q j ∈ I) (hpq : AntitoneMajorized p q) (hne : p ≠ q) :
    ∑ j, φ (q j) < ∑ j, φ (p j) := by
  have hneg := sum_comp_lt_of_antitoneMajorized_strictConvexOn hconc.neg hqI hpq hne
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_lt_neg_iff] at hneg
  exact hneg

private lemma antitoneMajorized_fin3_witness :
    AntitoneMajorized (![3, 2, 2] : Fin 3 → ℝ) ![4, 4, -1] := by
  rw [antitoneMajorized_def]
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num,
    fun k ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases k
  · have h0 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 0) = {0} := by decide
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![3, 2, 2] : Fin 3 → ℝ) j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![4, 4, -1] : Fin 3 → ℝ) j
    rw [h0, Finset.sum_singleton, Finset.sum_singleton]
    norm_num
  · have h1 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 1) = {0, 1} := by decide
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![3, 2, 2] : Fin 3 → ℝ) j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![4, 4, -1] : Fin 3 → ℝ) j
    rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num
  · have h2 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 2) = Finset.univ := by decide
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![3, 2, 2] : Fin 3 → ℝ) j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![4, 4, -1] : Fin 3 → ℝ) j
    rw [h2, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

/-- Non-vacuity witness on `Fin 3`: `p = ![3, 2, 2]` and `q = ![4, 4, -1]` satisfy
`StrictAntitoneMajorized p q` and decompose at `k = 1` into `![2, 2] ≺ ![4, 0]` and
`![3, 0] ≺ ![4, -1]`. -/
theorem exists_strictAntitoneMajorized_lemma1_fin3 :
    ∃ (p q : Fin 3 → ℝ) (k : Fin 2),
      StrictAntitoneMajorized p q ∧
        p 0 ≤ q k.castSucc ∧ q k.succ ≤ p 0 ∧
        AntitoneMajorized (starLeft p) (starRight p q k) ∧
        AntitoneMajorized (primeLeft p q k) (primeRight q k) := by
  refine ⟨![3, 2, 2], ![4, 4, -1], 1, ⟨antitoneMajorized_fin3_witness, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · norm_num
  · norm_num
  · exact lemma1_star_prime le_rfl antitoneMajorized_fin3_witness 1 (by norm_num) (by norm_num)

/-- Counterexamples showing that under `StrictAntitoneMajorized p q` and the bracketing
inequalities `p 0 ≤ q k.castSucc` and `q k.succ ≤ p 0` on `Fin 3`, either reduced pair
`(starLeft p, starRight p q k)` or `(primeLeft p q k, primeRight q k)` can be equal:
`p = ![3, 2, 1], q = ![4, 1, 1], k = 0` yields `starLeft p = starRight p q 0`, while
`p = ![3, 2, 1], q = ![3, 3, 0], k = 0` yields `primeLeft p q 0 = primeRight q 0`. -/
theorem not_both_strictAntitoneMajorized_lemma1 :
    (∃ (p q : Fin 3 → ℝ) (k : Fin 2),
      StrictAntitoneMajorized p q ∧
        (∀ i j, i ≤ j → q j ≤ q i) ∧ p 0 ≤ q k.castSucc ∧ q 2 ≤ p 2 ∧ q k.succ ≤ p 0 ∧
        ¬ StrictAntitoneMajorized (starLeft p) (starRight p q k)) ∧
    (∃ (p q : Fin 3 → ℝ) (k : Fin 2),
      StrictAntitoneMajorized p q ∧
        (∀ i j, i ≤ j → q j ≤ q i) ∧ p 0 ≤ q k.castSucc ∧ q 2 ≤ p 2 ∧ q k.succ ≤ p 0 ∧
        ¬ StrictAntitoneMajorized (primeLeft p q k) (primeRight q k)) := by
  constructor
  · refine ⟨![3, 2, 1], ![4, 1, 1], 0, ⟨?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [antitoneMajorized_def]
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        fun ℓ ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
      fin_cases ℓ
      · have h0 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 0) = {0} := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![4, 1, 1] : Fin 3 → ℝ) j
        rw [h0, Finset.sum_singleton, Finset.sum_singleton]; norm_num
      · have h1 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 1) = {0, 1} := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![4, 1, 1] : Fin 3 → ℝ) j
        rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num
      · have h2 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 2) = Finset.univ := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![4, 1, 1] : Fin 3 → ℝ) j
        rw [h2, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
    · intro h; have h0 := congr_fun h 0; norm_num at h0
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro hst
      apply hst.2
      ext j; fin_cases j <;> simp [starLeft_apply]; norm_num
  · refine ⟨![3, 2, 1], ![3, 3, 0], 0, ⟨?_, ?_⟩, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
    · rw [antitoneMajorized_def]
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        fun ℓ ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
      fin_cases ℓ
      · have h0 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 0) = {0} := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 0), (![3, 3, 0] : Fin 3 → ℝ) j
        rw [h0, Finset.sum_singleton, Finset.sum_singleton]; norm_num
      · have h1 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 1) = {0, 1} := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1), (![3, 3, 0] : Fin 3 → ℝ) j
        rw [h1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; norm_num
      · have h2 : (Finset.univ.filter fun j : Fin 3 ↦ j ≤ 2) = Finset.univ := by decide
        change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![3, 2, 1] : Fin 3 → ℝ) j) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 2), (![3, 3, 0] : Fin 3 → ℝ) j
        rw [h2, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
    · intro h; have h1 := congr_fun h 1; norm_num at h1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro hpr
      apply hpr.2
      ext j; fin_cases j <;> simp [primeLeft_def]

end HardyLittlewoodPolya

end Papers.arxiv_2507_10954
