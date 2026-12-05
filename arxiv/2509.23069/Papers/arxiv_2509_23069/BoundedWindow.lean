module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import Papers.arxiv_2509_23069.FITChain

/-!
# Deterministic Target Profiles and Bounded-Window Mixing Realization

This module formalizes the deterministic fruit-hitting probability mass function $g$, cumulative
distribution function $G$, and target total-variation profile $F = 1 - G$ of a
fruit-inosculated-tree (FIT) parameter tuple $(k, \ell, \rho)$, together with the discrete-time
bounded-window profile classes $\mathcal{A}$ and $\mathcal{B}$, their guarded plateau, support, and
window functionals $L(f)$, $M(f)$, and $W(f)$, and the realization theory connecting bounded-window
profiles to weak and strict FIT parameter tuples.

## Main declarations

* `fitHitPMF`, `fitHitCDF`, `fitTargetProfile`: deterministic fruit-hitting mass function $g$,
  cumulative distribution function $G$, and target profile $F = 1 - G$, with summation,
  monotonicity, range, initial-plateau, and eventual-absorption APIs.
* `IsBoundedWindowCandidate`, `isBoundedWindowCandidate_iff_exists`, `plateauEnd`, `supportEnd`,
  `windowLength`, `IsBoundedWindowProfile`: candidate class $\mathcal{A}$, guarded functionals
  $L(f)$, $M(f)$, and $W(f) = M(f) - L(f)$, and bounded-window class
  $\mathcal{B} = \{f \in \mathcal{A} \mid W(f) \le L(f)\}$.
* `isBoundedWindowCandidate_fitTargetProfile`, `plateauEnd_fitTargetProfile`,
  `supportEnd_fitTargetProfile`, `windowLength_fitTargetProfile`,
  `windowLength_add_one_le_plateauEnd_of_isFITParams`: formulas $L(F) = \ell_0 + \ell_1 - 1$,
  $M(F) = \ell_0 + \ell_k - 1$, $W(F) = \ell_k - \ell_1$, and strict bound $W(F) + 1 \le L(F)$ for
  $(k, \ell, \rho) \in \mathcal{P}$.
* `boundedWindowBoundaryCounterexample`,
  `isBoundedWindowProfile_boundedWindowBoundaryCounterexample`,
  `not_exists_isFITParams_boundedWindowBoundaryCounterexample`,
  `not_forall_isBoundedWindowProfile_exists_isFITParams`: boundary profile in $\mathcal{B}$
  ($L(f) = W(f) = 1$) refuting strict $\mathcal{P}$-realization on $\mathcal{B}$.
* `exists_isWeakFITParams_fitTargetProfile_eq`, `exists_isFITParams_fitTargetProfile_eq_iff`:
  weak-parameter realization of every $f \in \mathcal{B}$ with $\ell_0 = L(f)$, and exact criterion
  $W(f) + 1 \le L(f)$ for strict `IsFITParams` realization on $\mathcal{A}$.
* `canonicalBoundedWindowProfile`, `isBoundedWindowProfile_canonicalBoundedWindowProfile`,
  `windowLength_add_one_le_plateauEnd_canonicalBoundedWindowProfile`,
  `exists_isFITParams_canonicalBoundedWindowProfile`: $4$-value witness in $\mathcal{B}$ satisfying
  $W(f) + 1 \le L(f)$.

## Source correspondence

`main.tex`:
* Section 3.3 (`main.tex:605-610`): `fitHitPMF`, `fitHitCDF`, `fitTargetProfile`,
  `fitHitPMF_apply_add_ell_succ`, `fitHitPMF_eq_zero_of_forall_ne`, `fitHitPMF_nonneg`,
  `fitHitCDF_nat_apply`, `fitHitCDF_nat_eq_sum_filter`, `fitTargetProfile_nat_eq_sum_filter`,
  `monotone_fitHitCDF`, `antitone_fitTargetProfile`, `fitHitCDF_mem_Icc`,
  `fitTargetProfile_mem_Icc`, `fitHitCDF_eq_zero_of_le_ell_zero`,
  `fitTargetProfile_eq_one_of_le_ell_zero`, `fitHitCDF_eq_one_of_ge`,
  `fitTargetProfile_eq_zero_of_ge`.
* Section 3.4 (`main.tex:691-695`): `IsBoundedWindowCandidate`,
  `isBoundedWindowCandidate_iff_exists`, `plateauEnd`, `supportEnd`, `windowLength`,
  `apply_plateauEnd_eq_one`, `plateauEnd_eq_iff`, `apply_supportEnd_pos`, `supportEnd_eq_iff`,
  `plateauEnd_lt_supportEnd`, `one_le_windowLength`, `plateauEnd_add_windowLength`,
  `IsBoundedWindowProfile`.
* `\label{lem: existence of triplets associated to a function f}` (`main.tex:699-713`):
  `isBoundedWindowCandidate_fitTargetProfile`, `plateauEnd_fitTargetProfile`,
  `supportEnd_fitTargetProfile`, `windowLength_fitTargetProfile`,
  `windowLength_add_one_le_plateauEnd_of_isFITParams`, `boundedWindowBoundaryCounterexample`,
  `isBoundedWindowProfile_boundedWindowBoundaryCounterexample`,
  `not_exists_isFITParams_boundedWindowBoundaryCounterexample`,
  `not_forall_isBoundedWindowProfile_exists_isFITParams`,
  `exists_isWeakFITParams_fitTargetProfile_eq`, `exists_isFITParams_fitTargetProfile_eq_iff`,
  `canonicalBoundedWindowProfile`, `isBoundedWindowProfile_canonicalBoundedWindowProfile`,
  `windowLength_add_one_le_plateauEnd_canonicalBoundedWindowProfile`,
  `exists_isFITParams_canonicalBoundedWindowProfile`.

## Formalization notes

* `\label{lem: existence of triplets associated to a function f}` (`main.tex:699-713`) asserts that
  every $f \in \mathcal{B}$ ($W(f) \le L(f)$) equals $F_{(k, \ell, \rho)}$ for some strict tuple
  $(k, \ell, \rho) \in \mathcal{P}$ ($\ell_k \le \ell_0$). In `main.tex:703-707`, the first time
  $t_k$ with $f(t_k) = 0$ is $M(f) + 1$, giving $\ell_k = t_k - L(f) = W(f) + 1 = \ell_0 + 1$ when
  $W(f) = L(f)$. More generally, every $(k, \ell, \rho) \in \mathcal{P}$ satisfies
  $W(F) + 1 \le L(F)$ (`windowLength_add_one_le_plateauEnd_of_isFITParams`), so
  `boundedWindowBoundaryCounterexample` ($1, 1, 1/2, 0, \dots$) lies in $\mathcal{B}$ yet admits no
  strict realization in $\mathcal{P}$ (`not_exists_isFITParams_boundedWindowBoundaryCounterexample`,
  `not_forall_isBoundedWindowProfile_exists_isFITParams`). Both sharp repairs are proved: every
  $f \in \mathcal{B}$ is realized by `IsWeakFITParams` with $\ell_0 = L(f)$
  (`exists_isWeakFITParams_fitTargetProfile_eq`), and $f \in \mathcal{A}$ is realized by
  `IsFITParams` iff $W(f) + 1 \le L(f)$ (`exists_isFITParams_fitTargetProfile_eq_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Finset Set ProbabilityTheory
open scoped BigOperators

/-! ### 1. Deterministic fruit-hitting target profile -/

section TargetProfile

/-- Deterministic fruit-hitting mass function $g_{(k, \ell, \rho)} : \mathbb{N} \to \mathbb{R}$,
assigning mass $\rho_i$ at $t_i = \ell_0 + \ell_{i+1}$ and $0$ elsewhere. -/
noncomputable def fitHitPMF (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin k, if ℓ 0 + ℓ i.succ = t then ρ i else 0

lemma fitHitPMF_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (t : ℕ) :
    fitHitPMF k ℓ ρ t = ∑ i : Fin k, if ℓ 0 + ℓ i.succ = t then ρ i else 0 := rfl

/-- Deterministic fruit-hitting cumulative distribution function
$G_{(k, \ell, \rho)} : \mathbb{R} \to \mathbb{R}$, equal to
$\sum_{t=0}^{\lfloor x \rfloor} g_{(k, \ell, \rho)}(t)$ for $x \ge 0$ and $0$ for $x < 0$. -/
noncomputable def fitHitCDF (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then 0 else ∑ t ∈ Finset.range (⌊x⌋₊ + 1), fitHitPMF k ℓ ρ t

lemma fitHitCDF_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (x : ℝ) :
    fitHitCDF k ℓ ρ x =
      if x < 0 then 0 else ∑ t ∈ Finset.range (⌊x⌋₊ + 1), fitHitPMF k ℓ ρ t := rfl

/-- Deterministic target total-variation profile
$F_{(k, \ell, \rho)}(x) = 1 - G_{(k, \ell, \rho)}(x)$ associated with a FIT parameter tuple. -/
noncomputable def fitTargetProfile (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (x : ℝ) : ℝ :=
  1 - fitHitCDF k ℓ ρ x

lemma fitTargetProfile_def (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ) (x : ℝ) :
    fitTargetProfile k ℓ ρ x = 1 - fitHitCDF k ℓ ρ x := rfl

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}

/-- Outside the deterministic branch hitting times $\ell_0 + \ell_{i+1}$, `fitHitPMF` vanishes. -/
theorem fitHitPMF_eq_zero_of_forall_ne {t : ℕ} (ht : ∀ i : Fin k, ℓ 0 + ℓ i.succ ≠ t) :
    fitHitPMF k ℓ ρ t = 0 := by
  rw [fitHitPMF_def]; exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (ht i)

lemma fitHitCDF_of_neg {x : ℝ} (hx : x < 0) : fitHitCDF k ℓ ρ x = 0 := by
  rw [fitHitCDF_def, ite_eq_left hx]

lemma fitHitCDF_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    fitHitCDF k ℓ ρ x = ∑ t ∈ Finset.range (⌊x⌋₊ + 1), fitHitPMF k ℓ ρ t := by
  rw [fitHitCDF_def, ite_eq_right (not_lt.mpr hx)]

@[simp, grind =]
theorem fitHitCDF_nat_apply (t : ℕ) :
    fitHitCDF k ℓ ρ (t : ℝ) = ∑ s ∈ Finset.range (t + 1), fitHitPMF k ℓ ρ s := by
  rw [fitHitCDF_of_nonneg (Nat.cast_nonneg t), Nat.floor_natCast]

lemma fitHitCDF_eq_fitHitCDF_nat_floor {x : ℝ} (hx : 0 ≤ x) :
    fitHitCDF k ℓ ρ x = fitHitCDF k ℓ ρ (⌊x⌋₊ : ℝ) := by
  rw [fitHitCDF_of_nonneg hx, fitHitCDF_nat_apply]

/-- At natural times $t$, `fitHitCDF` sums the weights $\rho_i$ with $\ell_0 + \ell_{i+1} \le t$. -/
theorem fitHitCDF_nat_eq_sum_filter (t : ℕ) :
    fitHitCDF k ℓ ρ (t : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ℓ 0 + ℓ i.succ ≤ t), ρ i := by
  rw [fitHitCDF_nat_apply]; simp only [fitHitPMF_def]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff, ← Finset.sum_filter]

private lemma first_branch_succ_eq_one (hP : IsWeakFITParams k ℓ ρ) :
    (⟨0, hP.k_pos⟩ : Fin k).succ = (1 : Fin (k + 1)) := by
  have hk : 1 < k + 1 := by have := hP.two_le_k; omega
  ext; simp [Nat.mod_eq_of_lt hk]

private lemma last_branch_succ_eq_last (hP : IsWeakFITParams k ℓ ρ) :
    (⟨k - 1, Nat.sub_lt hP.k_pos Nat.zero_lt_one⟩ : Fin k).succ = Fin.last k := by
  have := hP.k_pos; ext; simp only [Fin.val_succ, Fin.val_last]; omega

private lemma ell_one_le_ell_succ (hP : IsWeakFITParams k ℓ ρ) (i : Fin k) : ℓ 1 ≤ ℓ i.succ := by
  rw [← first_branch_succ_eq_one hP]; exact hP.strictMono_ell_succ.monotone (Nat.zero_le (i : ℕ))

private lemma ell_succ_le_ell_last (hP : IsWeakFITParams k ℓ ρ) (i : Fin k) :
    ℓ i.succ ≤ ℓ (Fin.last k) := by
  rw [← last_branch_succ_eq_last hP]
  exact hP.strictMono_ell_succ.monotone (Nat.le_sub_one_of_lt i.2)

private lemma ell_one_lt_ell_last (hP : IsWeakFITParams k ℓ ρ) : ℓ 1 < ℓ (Fin.last k) := by
  rw [← first_branch_succ_eq_one hP, ← last_branch_succ_eq_last hP]
  exact hP.strictMono_ell_succ (show 0 < k - 1 by have := hP.two_le_k; omega)

/-- Under `IsWeakFITParams`, `fitHitPMF` evaluates to $\rho_i$ at $t_i = \ell_0 + \ell_{i+1}$. -/
theorem fitHitPMF_apply_add_ell_succ (hP : IsWeakFITParams k ℓ ρ) (i : Fin k) :
    fitHitPMF k ℓ ρ (ℓ 0 + ℓ i.succ) = ρ i := by
  rw [fitHitPMF_def, Finset.sum_eq_single i]
  · simp
  · exact fun j _ hji ↦ ite_eq_right fun h ↦ hji (hP.injective_ell_succ (Nat.add_left_cancel h))
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Under `IsWeakFITParams`, `fitHitPMF` is nonnegative everywhere. -/
theorem fitHitPMF_nonneg (hP : IsWeakFITParams k ℓ ρ) (t : ℕ) : 0 ≤ fitHitPMF k ℓ ρ t := by
  rw [fitHitPMF_def]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hP.rho_nonneg i; exact le_rfl]

/-- Under `IsWeakFITParams`, at natural times $t$, `fitTargetProfile` sums the weights $\rho_i$ of
branches with $\ell_0 + \ell_{i+1} > t$. -/
theorem fitTargetProfile_nat_eq_sum_filter (hP : IsWeakFITParams k ℓ ρ) (t : ℕ) :
    fitTargetProfile k ℓ ρ (t : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ t < ℓ 0 + ℓ i.succ), ρ i := by
  rw [fitTargetProfile_def, fitHitCDF_nat_eq_sum_filter, ← hP.sum_rho]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i : Fin k ↦ ℓ 0 + ℓ i.succ ≤ t) ρ
  simp only [not_le] at hsplit; linarith

/-- Under `IsWeakFITParams`, `fitHitCDF` is monotone on $\mathbb{R}$. -/
theorem monotone_fitHitCDF (hP : IsWeakFITParams k ℓ ρ) : Monotone (fitHitCDF k ℓ ρ) := by
  intro x y hxy
  by_cases hy : y < 0
  · rw [fitHitCDF_of_neg (hxy.trans_lt hy), fitHitCDF_of_neg hy]
  · rw [not_lt] at hy
    by_cases hx : x < 0
    · rw [fitHitCDF_of_neg hx, fitHitCDF_of_nonneg hy]
      exact Finset.sum_nonneg fun t _ ↦ fitHitPMF_nonneg hP t
    · rw [fitHitCDF_of_nonneg (not_lt.mp hx), fitHitCDF_of_nonneg hy]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
        fun t _ _ ↦ fitHitPMF_nonneg hP t

/-- Under `IsWeakFITParams`, `fitTargetProfile` is antitone on $\mathbb{R}$. -/
theorem antitone_fitTargetProfile (hP : IsWeakFITParams k ℓ ρ) :
    Antitone (fitTargetProfile k ℓ ρ) :=
  fun _ _ hxy ↦ sub_le_sub_left (monotone_fitHitCDF hP hxy) 1

/-- Under `IsWeakFITParams`, `fitHitCDF` takes values in $[0, 1]$. -/
theorem fitHitCDF_mem_Icc (hP : IsWeakFITParams k ℓ ρ) (x : ℝ) :
    fitHitCDF k ℓ ρ x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x < 0
  · rw [fitHitCDF_of_neg hx]; exact ⟨le_rfl, zero_le_one⟩
  · rw [fitHitCDF_eq_fitHitCDF_nat_floor (not_lt.mp hx), fitHitCDF_nat_eq_sum_filter]
    refine ⟨Finset.sum_nonneg fun i _ ↦ hP.rho_nonneg i, hP.sum_rho ▸ ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ hP.rho_nonneg i

/-- Under `IsWeakFITParams`, `fitTargetProfile` takes values in $[0, 1]$. -/
theorem fitTargetProfile_mem_Icc (hP : IsWeakFITParams k ℓ ρ) (x : ℝ) :
    fitTargetProfile k ℓ ρ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hG := fitHitCDF_mem_Icc hP x
  rw [fitTargetProfile_def]; exact ⟨sub_nonneg.mpr hG.2, by linarith [hG.1]⟩

/-- Under `IsWeakFITParams`, `fitHitCDF` vanishes on $(-\infty, \ell_0]$. -/
theorem fitHitCDF_eq_zero_of_le_ell_zero (hP : IsWeakFITParams k ℓ ρ) {x : ℝ} (hx : x ≤ ℓ 0) :
    fitHitCDF k ℓ ρ x = 0 := by
  by_cases hx0 : x < 0
  · exact fitHitCDF_of_neg hx0
  · have hfl : ⌊x⌋₊ ≤ ℓ 0 := Nat.floor_le_of_le hx
    rw [fitHitCDF_eq_fitHitCDF_nat_floor (not_lt.mp hx0), fitHitCDF_nat_eq_sum_filter]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := (Finset.mem_filter.mp hi).2; have := hP.one_le_ell i.succ; omega

/-- Under `IsWeakFITParams`, `fitTargetProfile` equals $1$ on $(-\infty, \ell_0]$. -/
theorem fitTargetProfile_eq_one_of_le_ell_zero (hP : IsWeakFITParams k ℓ ρ) {x : ℝ}
    (hx : x ≤ ℓ 0) : fitTargetProfile k ℓ ρ x = 1 := by
  rw [fitTargetProfile_def, fitHitCDF_eq_zero_of_le_ell_zero hP hx, sub_zero]

/-- Under `IsWeakFITParams`, `fitHitCDF` equals $1$ on $[\ell_0 + \ell_k, \infty)$. -/
theorem fitHitCDF_eq_one_of_ge (hP : IsWeakFITParams k ℓ ρ) {x : ℝ}
    (hx : (ℓ 0 + ℓ (Fin.last k) : ℝ) ≤ x) : fitHitCDF k ℓ ρ x = 1 := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hfl : ℓ 0 + ℓ (Fin.last k) ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; exact hx)
  rw [fitHitCDF_eq_fitHitCDF_nat_floor hx0, fitHitCDF_nat_eq_sum_filter,
    Finset.filter_eq_self.mpr fun i _ ↦
      (Nat.add_le_add_left (ell_succ_le_ell_last hP i) (ℓ 0)).trans hfl, hP.sum_rho]

/-- Under `IsWeakFITParams`, `fitTargetProfile` vanishes on $[\ell_0 + \ell_k, \infty)$. -/
theorem fitTargetProfile_eq_zero_of_ge (hP : IsWeakFITParams k ℓ ρ) {x : ℝ}
    (hx : (ℓ 0 + ℓ (Fin.last k) : ℝ) ≤ x) : fitTargetProfile k ℓ ρ x = 0 := by
  rw [fitTargetProfile_def, fitHitCDF_eq_one_of_ge hP hx, sub_self]

end TargetProfile

/-! ### 2. Bounded-window profile classes and guarded window functionals -/

section BoundedWindowClasses

/-- Candidate bounded-window profile predicate $\mathcal{A}$: antitone functions
$f : \mathbb{N} \to [0, 1]$ whose range strictly contains $\{0, 1\}$. -/
def IsBoundedWindowCandidate (f : ℕ → ℝ) : Prop :=
  Antitone f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧ ({(0 : ℝ), 1} : Set ℝ) ⊂ Set.range f

lemma isBoundedWindowCandidate_def (f : ℕ → ℝ) :
    IsBoundedWindowCandidate f =
      (Antitone f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧ ({(0 : ℝ), 1} : Set ℝ) ⊂ Set.range f) := rfl

@[simp, grind =]
lemma isBoundedWindowCandidate_iff {f : ℕ → ℝ} :
    IsBoundedWindowCandidate f ↔
      Antitone f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧ ({(0 : ℝ), 1} : Set ℝ) ⊂ Set.range f :=
  Iff.rfl

/-- Explicit witness characterization of `IsBoundedWindowCandidate`: $f$ is antitone into $[0, 1]$
with $f(0) = 1$, attains at least one value in $(0, 1)$, and eventually hits $0$. -/
theorem isBoundedWindowCandidate_iff_exists {f : ℕ → ℝ} :
    IsBoundedWindowCandidate f ↔
      Antitone f ∧ (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) ∧ f 0 = 1 ∧
        (∃ t, 0 < f t ∧ f t < 1) ∧ (∃ t, f t = 0) := by
  rw [isBoundedWindowCandidate_iff]
  refine and_congr_right fun hanti ↦ and_congr_right fun hIcc ↦ ⟨fun hssub ↦ ?_, ?_⟩
  · obtain ⟨t₁, ht₁⟩ : (1 : ℝ) ∈ Set.range f := hssub.subset (by simp)
    obtain ⟨t₀, ht₀⟩ : (0 : ℝ) ∈ Set.range f := hssub.subset (by simp)
    obtain ⟨y, ⟨tm, rfl⟩, hymem⟩ := Set.exists_of_ssubset hssub
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hymem
    exact ⟨le_antisymm (hIcc 0).2 (ht₁ ▸ hanti (Nat.zero_le t₁)),
      ⟨tm, lt_of_le_of_ne (hIcc tm).1 (Ne.symm hymem.1), lt_of_le_of_ne (hIcc tm).2 hymem.2⟩,
      ⟨t₀, ht₀⟩⟩
  · rintro ⟨hf0, ⟨tm, hpos, hlt1⟩, ⟨t₀, ht₀⟩⟩
    refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro y (rfl | rfl) <;> [exact ⟨t₀, ht₀⟩; exact ⟨0, hf0⟩]
    · rcases hsub (Set.mem_range_self tm) with h0 | h1 <;> simp_all

/-- Guarded plateau end $L(f) = \sup\{t \in \mathbb{N} \mid f(t) = 1\}$ (defaulting to $0$ when the
set is empty or unbounded above). -/
noncomputable def plateauEnd (f : ℕ → ℝ) : ℕ := by
  classical
  exact if {t : ℕ | f t = 1}.Nonempty ∧ BddAbove {t : ℕ | f t = 1} then sSup {t : ℕ | f t = 1}
    else 0

lemma plateauEnd_def (f : ℕ → ℝ) :
    plateauEnd f = by
      classical
      exact if {t : ℕ | f t = 1}.Nonempty ∧ BddAbove {t : ℕ | f t = 1} then sSup {t : ℕ | f t = 1}
        else 0 := rfl

/-- Guarded support end $M(f) = \sup\{t \in \mathbb{N} \mid f(t) > 0\}$ (defaulting to $0$ when the
set is empty or unbounded above). -/
noncomputable def supportEnd (f : ℕ → ℝ) : ℕ := by
  classical
  exact if {t : ℕ | 0 < f t}.Nonempty ∧ BddAbove {t : ℕ | 0 < f t} then sSup {t : ℕ | 0 < f t}
    else 0

lemma supportEnd_def (f : ℕ → ℝ) :
    supportEnd f = by
      classical
      exact if {t : ℕ | 0 < f t}.Nonempty ∧ BddAbove {t : ℕ | 0 < f t} then sSup {t : ℕ | 0 < f t}
        else 0 := rfl

/-- Mixing-window length $W(f) = M(f) - L(f)$ of a discrete profile $f : \mathbb{N} \to \mathbb{R}$.
-/
noncomputable def windowLength (f : ℕ → ℝ) : ℕ := supportEnd f - plateauEnd f

lemma windowLength_def (f : ℕ → ℝ) : windowLength f = supportEnd f - plateauEnd f := rfl

variable {f : ℕ → ℝ}

/-- For $f \in \mathcal{A}$, the level set $\{t \in \mathbb{N} \mid f(t) = 1\}$ is nonempty. -/
theorem nonempty_setOf_eq_one (hf : IsBoundedWindowCandidate f) : {t : ℕ | f t = 1}.Nonempty :=
  ⟨0, (isBoundedWindowCandidate_iff_exists.mp hf).2.2.1⟩

/-- For $f \in \mathcal{A}$, the support $\{t \in \mathbb{N} \mid 0 < f(t)\}$ is nonempty. -/
theorem nonempty_setOf_pos (hf : IsBoundedWindowCandidate f) : {t : ℕ | 0 < f t}.Nonempty := by
  obtain ⟨_, _, hf0, _, _⟩ := isBoundedWindowCandidate_iff_exists.mp hf; exact ⟨0, by simp [hf0]⟩

/-- For $f \in \mathcal{A}$, the support $\{t \in \mathbb{N} \mid 0 < f(t)\}$ is bounded above. -/
theorem bddAbove_setOf_pos (hf : IsBoundedWindowCandidate f) : BddAbove {t : ℕ | 0 < f t} := by
  obtain ⟨hanti, _, _, _, ⟨t₀, ht₀⟩⟩ := isBoundedWindowCandidate_iff_exists.mp hf
  exact ⟨t₀, fun t (ht : 0 < f t) ↦ le_of_not_gt fun hlt ↦ by linarith [hanti hlt.le]⟩

/-- For $f \in \mathcal{A}$, the level set $\{t \in \mathbb{N} \mid f(t) = 1\}$ is bounded above. -/
theorem bddAbove_setOf_eq_one (hf : IsBoundedWindowCandidate f) : BddAbove {t : ℕ | f t = 1} :=
  (bddAbove_setOf_pos hf).mono fun _ (ht : f _ = 1) ↦ by simp [ht]

lemma plateauEnd_eq_sSup (hf : IsBoundedWindowCandidate f) :
    plateauEnd f = sSup {t : ℕ | f t = 1} := by
  classical rw [plateauEnd_def, ite_eq_left ⟨nonempty_setOf_eq_one hf, bddAbove_setOf_eq_one hf⟩]

lemma supportEnd_eq_sSup (hf : IsBoundedWindowCandidate f) :
    supportEnd f = sSup {t : ℕ | 0 < f t} := by
  classical rw [supportEnd_def, ite_eq_left ⟨nonempty_setOf_pos hf, bddAbove_setOf_pos hf⟩]

/-- For $f \in \mathcal{A}$, $f(L(f)) = 1$. -/
theorem apply_plateauEnd_eq_one (hf : IsBoundedWindowCandidate f) : f (plateauEnd f) = 1 := by
  rw [plateauEnd_eq_sSup hf]
  exact Nat.sSup_mem (nonempty_setOf_eq_one hf) (bddAbove_setOf_eq_one hf)

/-- For $f \in \mathcal{A}$ and $t \le L(f)$, $f(t) = 1$. -/
theorem eq_one_of_le_plateauEnd (hf : IsBoundedWindowCandidate f) {t : ℕ} (ht : t ≤ plateauEnd f) :
    f t = 1 := le_antisymm (hf.2.1 t).2 ((apply_plateauEnd_eq_one hf) ▸ hf.1 ht)

/-- For $f \in \mathcal{A}$ and $L(f) < t$, $f(t) < 1$. -/
theorem lt_one_of_plateauEnd_lt (hf : IsBoundedWindowCandidate f) {t : ℕ} (ht : plateauEnd f < t) :
    f t < 1 := by
  refine lt_of_le_of_ne (hf.2.1 t).2 fun h1 ↦ ht.not_ge ?_
  rw [plateauEnd_eq_sSup hf]; exact le_csSup (bddAbove_setOf_eq_one hf) h1

/-- Characterization of the plateau end $L(f)$ via the transition from $1$ to $< 1$. -/
theorem plateauEnd_eq_iff (hf : IsBoundedWindowCandidate f) {L : ℕ} :
    plateauEnd f = L ↔ f L = 1 ∧ f (L + 1) < 1 := by
  refine ⟨fun h ↦ h ▸ ⟨apply_plateauEnd_eq_one hf, lt_one_of_plateauEnd_lt hf (Nat.lt_succ_self _)⟩,
    fun ⟨hL, hL1⟩ ↦ ?_⟩
  have hle : L ≤ plateauEnd f :=
    (plateauEnd_eq_sSup hf).symm ▸ le_csSup (bddAbove_setOf_eq_one hf) hL
  have hlt : ¬ L + 1 ≤ plateauEnd f := fun h ↦ hL1.ne (eq_one_of_le_plateauEnd hf h)
  omega

/-- For $f \in \mathcal{A}$, $0 < f(M(f))$. -/
theorem apply_supportEnd_pos (hf : IsBoundedWindowCandidate f) : 0 < f (supportEnd f) := by
  rw [supportEnd_eq_sSup hf]; exact Nat.sSup_mem (nonempty_setOf_pos hf) (bddAbove_setOf_pos hf)

/-- For $f \in \mathcal{A}$ and $t \le M(f)$, $0 < f(t)$. -/
theorem pos_of_le_supportEnd (hf : IsBoundedWindowCandidate f) {t : ℕ} (ht : t ≤ supportEnd f) :
    0 < f t := (apply_supportEnd_pos hf).trans_le (hf.1 ht)

/-- For $f \in \mathcal{A}$ and $M(f) < t$, $f(t) = 0$. -/
theorem eq_zero_of_supportEnd_lt (hf : IsBoundedWindowCandidate f) {t : ℕ}
    (ht : supportEnd f < t) : f t = 0 := by
  refine le_antisymm (le_of_not_gt fun hpos ↦ ht.not_ge ?_) (hf.2.1 t).1
  rw [supportEnd_eq_sSup hf]; exact le_csSup (bddAbove_setOf_pos hf) hpos

/-- Characterization of the support end $M(f)$ via the transition from $> 0$ to $0$. -/
theorem supportEnd_eq_iff (hf : IsBoundedWindowCandidate f) {M : ℕ} :
    supportEnd f = M ↔ 0 < f M ∧ f (M + 1) = 0 := by
  refine ⟨fun h ↦ h ▸ ⟨apply_supportEnd_pos hf, eq_zero_of_supportEnd_lt hf (Nat.lt_succ_self _)⟩,
    fun ⟨hM, hM1⟩ ↦ ?_⟩
  have hle : M ≤ supportEnd f :=
    (supportEnd_eq_sSup hf).symm ▸ le_csSup (bddAbove_setOf_pos hf) hM
  have hlt : ¬ M + 1 ≤ supportEnd f := fun h ↦ (pos_of_le_supportEnd hf h).ne' hM1
  omega

/-- Every candidate profile $f \in \mathcal{A}$ satisfies $L(f) < M(f)$. -/
theorem plateauEnd_lt_supportEnd (hf : IsBoundedWindowCandidate f) :
    plateauEnd f < supportEnd f := by
  obtain ⟨_, _, _, ⟨tm, hpos, hlt1⟩, _⟩ := isBoundedWindowCandidate_iff_exists.mp hf
  exact (lt_of_not_ge fun hge ↦ hlt1.ne (eq_one_of_le_plateauEnd hf hge)).trans_le
    ((supportEnd_eq_sSup hf).symm ▸ le_csSup (bddAbove_setOf_pos hf) hpos)

/-- Every candidate profile $f \in \mathcal{A}$ has window length $W(f) \ge 1$. -/
theorem one_le_windowLength (hf : IsBoundedWindowCandidate f) : 1 ≤ windowLength f := by
  have := plateauEnd_lt_supportEnd hf; rw [windowLength_def]; omega

/-- Guarded cancellation identity $L(f) + W(f) = M(f)$ for $f \in \mathcal{A}$. -/
theorem plateauEnd_add_windowLength (hf : IsBoundedWindowCandidate f) :
    plateauEnd f + windowLength f = supportEnd f := by
  have := plateauEnd_lt_supportEnd hf; rw [windowLength_def]; omega

/-- Bounded-window profile predicate $\mathcal{B} = \{f \in \mathcal{A} \mid W(f) \le L(f)\}$. -/
def IsBoundedWindowProfile (f : ℕ → ℝ) : Prop :=
  IsBoundedWindowCandidate f ∧ windowLength f ≤ plateauEnd f

lemma isBoundedWindowProfile_def (f : ℕ → ℝ) :
    IsBoundedWindowProfile f = (IsBoundedWindowCandidate f ∧ windowLength f ≤ plateauEnd f) := rfl

@[simp, grind =]
lemma isBoundedWindowProfile_iff {f : ℕ → ℝ} :
    IsBoundedWindowProfile f ↔ IsBoundedWindowCandidate f ∧ windowLength f ≤ plateauEnd f :=
  Iff.rfl

end BoundedWindowClasses

/-! ### 3. Parameter realization, boundary disproof, and sharp repairs -/

section Realization

section FITProfileProperties

variable {k : ℕ} {ℓ : Fin (k + 1) → ℕ} {ρ : Fin k → ℝ}

private lemma fitTargetProfile_pos_at_add_ell_one (hP : IsWeakFITParams k ℓ ρ) :
    0 < fitTargetProfile k ℓ ρ ((ℓ 0 + ℓ 1 : ℕ) : ℝ) := by
  rw [fitTargetProfile_nat_eq_sum_filter hP]
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hP.k_pos Nat.zero_lt_one⟩
  have hmem : ilast ∈ Finset.univ.filter (fun i : Fin k ↦ ℓ 0 + ℓ 1 < ℓ 0 + ℓ i.succ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [last_branch_succ_eq_last hP]; exact Nat.add_lt_add_left (ell_one_lt_ell_last hP) (ℓ 0)
  exact (hP.rho_pos ilast).trans_le (Finset.single_le_sum (fun i _ ↦ hP.rho_nonneg i) hmem)

private lemma fitTargetProfile_lt_one_at_add_ell_one (hP : IsWeakFITParams k ℓ ρ) :
    fitTargetProfile k ℓ ρ ((ℓ 0 + ℓ 1 : ℕ) : ℝ) < 1 := by
  rw [fitTargetProfile_def, sub_lt_self_iff, fitHitCDF_nat_eq_sum_filter]
  let i₀ : Fin k := ⟨0, hP.k_pos⟩
  have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ ℓ 0 + ℓ i.succ ≤ ℓ 0 + ℓ 1) := by
    simp [i₀, first_branch_succ_eq_one hP]
  exact (hP.rho_pos i₀).trans_le (Finset.single_le_sum (fun i _ ↦ hP.rho_nonneg i) hmem)

/-- For any weak FIT tuple, $t \mapsto F_{(k, \ell, \rho)}(t)$ belongs to $\mathcal{A}$. -/
theorem isBoundedWindowCandidate_fitTargetProfile (hP : IsWeakFITParams k ℓ ρ) :
    IsBoundedWindowCandidate (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) := by
  rw [isBoundedWindowCandidate_iff_exists]
  exact ⟨(antitone_fitTargetProfile hP).comp_monotone Nat.mono_cast,
    fun t ↦ fitTargetProfile_mem_Icc hP (t : ℝ),
    fitTargetProfile_eq_one_of_le_ell_zero hP (Nat.cast_le.mpr (Nat.zero_le _)),
    ⟨ℓ 0 + ℓ 1, fitTargetProfile_pos_at_add_ell_one hP, fitTargetProfile_lt_one_at_add_ell_one hP⟩,
    ⟨ℓ 0 + ℓ (Fin.last k), fitTargetProfile_eq_zero_of_ge hP (by push_cast; exact le_rfl)⟩⟩

/-- For any weak FIT tuple, the plateau end of $t \mapsto F_{(k, \ell, \rho)}(t)$ is
$\ell_0 + \ell_1 - 1$. -/
theorem plateauEnd_fitTargetProfile (hP : IsWeakFITParams k ℓ ρ) :
    plateauEnd (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) = ℓ 0 + ℓ 1 - 1 := by
  rw [plateauEnd_eq_iff (isBoundedWindowCandidate_fitTargetProfile hP)]
  have hsucc : ℓ 0 + ℓ 1 - 1 + 1 = ℓ 0 + ℓ 1 := by have := hP.one_le_ell 1; omega
  refine ⟨?_, hsucc.symm ▸ fitTargetProfile_lt_one_at_add_ell_one hP⟩
  rw [fitTargetProfile_nat_eq_sum_filter hP, Finset.filter_eq_self.mpr fun i _ ↦ by
    have := hP.one_le_ell 1; have := ell_one_le_ell_succ hP i; omega, hP.sum_rho]

/-- For any weak FIT tuple, the support end of $t \mapsto F_{(k, \ell, \rho)}(t)$ is
$\ell_0 + \ell_k - 1$. -/
theorem supportEnd_fitTargetProfile (hP : IsWeakFITParams k ℓ ρ) :
    supportEnd (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) = ℓ 0 + ℓ (Fin.last k) - 1 := by
  rw [supportEnd_eq_iff (isBoundedWindowCandidate_fitTargetProfile hP)]
  have hlast_pos : 1 ≤ ℓ (Fin.last k) := hP.one_le_ell (Fin.last k)
  have hsucc : ℓ 0 + ℓ (Fin.last k) - 1 + 1 = ℓ 0 + ℓ (Fin.last k) := by omega
  refine ⟨?_, hsucc.symm ▸ fitTargetProfile_eq_zero_of_ge hP (by push_cast; exact le_rfl)⟩
  rw [fitTargetProfile_nat_eq_sum_filter hP]
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hP.k_pos Nat.zero_lt_one⟩
  have hmem : ilast ∈ Finset.univ.filter
      (fun i : Fin k ↦ ℓ 0 + ℓ (Fin.last k) - 1 < ℓ 0 + ℓ i.succ) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [last_branch_succ_eq_last hP]; omega
  exact (hP.rho_pos ilast).trans_le (Finset.single_le_sum (fun i _ ↦ hP.rho_nonneg i) hmem)

/-- For any weak FIT tuple, the window length of $t \mapsto F_{(k, \ell, \rho)}(t)$ is
$\ell_k - \ell_1$. -/
theorem windowLength_fitTargetProfile (hP : IsWeakFITParams k ℓ ρ) :
    windowLength (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) = ℓ (Fin.last k) - ℓ 1 := by
  rw [windowLength_def, supportEnd_fitTargetProfile hP, plateauEnd_fitTargetProfile hP]
  have := hP.one_le_ell 1; have := ell_one_lt_ell_last hP; omega

/-- Every strict FIT parameter tuple $(k, \ell, \rho) \in \mathcal{P}$ forces the strict window
inequality $W(F_{(k, \ell, \rho)}) + 1 \le L(F_{(k, \ell, \rho)})$. -/
theorem windowLength_add_one_le_plateauEnd_of_isFITParams (hP : IsFITParams k ℓ ρ) :
    windowLength (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) + 1 ≤
      plateauEnd (fun t : ℕ ↦ fitTargetProfile k ℓ ρ (t : ℝ)) := by
  have hW := hP.isWeakFITParams
  rw [windowLength_fitTargetProfile hW, plateauEnd_fitTargetProfile hW]
  have := hW.one_le_ell 1; have := ell_one_lt_ell_last hW
  have hlast_le : ℓ (Fin.last k) ≤ ℓ 0 := by
    rw [← last_branch_succ_eq_last hW]
    exact (isFITParams_iff.mp hP).2.2.1 ⟨k - 1, Nat.sub_lt hW.k_pos Nat.zero_lt_one⟩
  omega

end FITProfileProperties

/-! #### Erratum counterexample and disproof on the boundary $W(f) = L(f)$ -/

/-- Boundary profile $f : \mathbb{N} \to \mathbb{R}$ taking values $1, 1, 1/2, 0, 0, \dots$, with
$L(f) = 1$, $M(f) = 2$, and $W(f) = 1 = L(f)$. -/
noncomputable def boundedWindowBoundaryCounterexample : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1 / 2
  | _ + 3 => 0

lemma boundedWindowBoundaryCounterexample_def :
    boundedWindowBoundaryCounterexample = fun | 0 => 1 | 1 => 1 | 2 => 1 / 2 | _ + 3 => 0 := rfl

@[simp, grind =] lemma boundedWindowBoundaryCounterexample_zero :
    boundedWindowBoundaryCounterexample 0 = 1 := rfl
@[simp, grind =] lemma boundedWindowBoundaryCounterexample_one :
    boundedWindowBoundaryCounterexample 1 = 1 := rfl
@[simp, grind =] lemma boundedWindowBoundaryCounterexample_two :
    boundedWindowBoundaryCounterexample 2 = 1 / 2 := rfl
@[simp, grind =] lemma boundedWindowBoundaryCounterexample_add_three (n : ℕ) :
    boundedWindowBoundaryCounterexample (n + 3) = 0 := rfl

lemma isBoundedWindowCandidate_boundedWindowBoundaryCounterexample :
    IsBoundedWindowCandidate boundedWindowBoundaryCounterexample := by
  rw [isBoundedWindowCandidate_iff_exists]
  refine ⟨antitone_nat_of_succ_le fun n ↦ ?_, fun t ↦ ?_, rfl, ⟨2, by norm_num⟩, ⟨3, rfl⟩⟩
  · rcases n with _ | _ | _ | n <;> dsimp only [boundedWindowBoundaryCounterexample] <;> norm_num
  · rcases t with _ | _ | _ | t <;> dsimp only [boundedWindowBoundaryCounterexample] <;> norm_num

@[simp, grind =] lemma plateauEnd_boundedWindowBoundaryCounterexample :
    plateauEnd boundedWindowBoundaryCounterexample = 1 := by
  rw [plateauEnd_eq_iff isBoundedWindowCandidate_boundedWindowBoundaryCounterexample]; norm_num

@[simp, grind =] lemma supportEnd_boundedWindowBoundaryCounterexample :
    supportEnd boundedWindowBoundaryCounterexample = 2 := by
  rw [supportEnd_eq_iff isBoundedWindowCandidate_boundedWindowBoundaryCounterexample]
  exact ⟨by norm_num, rfl⟩

@[simp, grind =] lemma windowLength_boundedWindowBoundaryCounterexample :
    windowLength boundedWindowBoundaryCounterexample = 1 := by
  rw [windowLength_def, supportEnd_boundedWindowBoundaryCounterexample,
    plateauEnd_boundedWindowBoundaryCounterexample]

/-- `boundedWindowBoundaryCounterexample` belongs to the bounded-window class $\mathcal{B}$. -/
theorem isBoundedWindowProfile_boundedWindowBoundaryCounterexample :
    IsBoundedWindowProfile boundedWindowBoundaryCounterexample :=
  ⟨isBoundedWindowCandidate_boundedWindowBoundaryCounterexample, by simp⟩

/-- `boundedWindowBoundaryCounterexample` cannot be realized as $F_{(k, \ell, \rho)}$ on
$\mathbb{N}$ for any strict FIT parameter tuple $(k, \ell, \rho) \in \mathcal{P}$. -/
theorem not_exists_isFITParams_boundedWindowBoundaryCounterexample :
    ¬ ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ),
      IsFITParams k ℓ ρ ∧
        ∀ t : ℕ, boundedWindowBoundaryCounterexample t = fitTargetProfile k ℓ ρ (t : ℝ) := by
  rintro ⟨k, ℓ, ρ, hP, hfeq⟩
  have hle := windowLength_add_one_le_plateauEnd_of_isFITParams hP
  rw [← funext hfeq, windowLength_boundedWindowBoundaryCounterexample,
    plateauEnd_boundedWindowBoundaryCounterexample] at hle
  omega

/-- Refutation of universal strict `IsFITParams` realization across all $f \in \mathcal{B}$. -/
theorem not_forall_isBoundedWindowProfile_exists_isFITParams :
    ¬ ∀ f : ℕ → ℝ, IsBoundedWindowProfile f →
      ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ),
        IsFITParams k ℓ ρ ∧ ∀ t : ℕ, f t = fitTargetProfile k ℓ ρ (t : ℝ) :=
  fun h ↦ not_exists_isFITParams_boundedWindowBoundaryCounterexample
    (h _ isBoundedWindowProfile_boundedWindowBoundaryCounterexample)

/-! #### Sharp repairs on $\mathcal{B}$ and $\mathcal{A}$ -/

private lemma sum_filter_le_castSucc_sub_succ :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℝ) (m : Fin (n + 1)),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (m : ℕ) ≤ (i : ℕ)),
        (g i.castSucc - g i.succ) = g m - g (Fin.last n)
  | 0, g, m => by rw [Fin.eq_zero m]; simp
  | n + 1, g, m => by
      refine Fin.lastCases ?_ (fun m' ↦ ?_) m
      · rw [Finset.filter_eq_empty_iff.mpr fun i _ ↦ not_le.mpr i.2, Finset.sum_empty, sub_self]
      · rw [Finset.sum_filter, Fin.sum_univ_castSucc]
        have hprev := sum_filter_le_castSucc_sub_succ n (fun j : Fin (n + 1) ↦ g j.castSucc) m'
        rw [Finset.sum_filter] at hprev
        simp only [Fin.val_castSucc, Fin.castSucc_succ, Fin.val_last] at hprev ⊢
        rw [hprev, ite_eq_left (Nat.le_of_lt_succ m'.2), Fin.succ_last]; ring

private lemma sum_castSucc_sub_succ (n : ℕ) (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.castSucc - g i.succ) = g 0 - g (Fin.last n) := by
  have h := sum_filter_le_castSucc_sub_succ n g 0
  have hf : Finset.univ.filter (fun i : Fin n ↦ ((0 : Fin (n + 1)) : ℕ) ≤ (i : ℕ)) =
      Finset.univ := Finset.filter_eq_self.mpr fun i _ ↦ Nat.zero_le _
  rwa [hf] at h

/-- **Sharp Repair A**: Every bounded-window profile $f \in \mathcal{B}$ is realized on
$\mathbb{N}$ by a weak FIT parameter tuple $(k, \ell, \rho)$ (`IsWeakFITParams`,
$\ell_{i+1} \le \ell_0 + 1$) with trunk length $\ell_0 = L(f)$. -/
theorem exists_isWeakFITParams_fitTargetProfile_eq {f : ℕ → ℝ} (hf : IsBoundedWindowProfile f) :
    ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ),
      IsWeakFITParams k ℓ ρ ∧ ℓ 0 = plateauEnd f ∧
        ∀ t : ℕ, f t = fitTargetProfile k ℓ ρ (t : ℝ) := by
  classical
  obtain ⟨hf_cand, hWL⟩ := isBoundedWindowProfile_iff.mp hf
  obtain ⟨hanti, hIcc, hf0, ⟨tm, htm_pos, htm_lt1⟩, _⟩ :=
    isBoundedWindowCandidate_iff_exists.mp hf_cand
  let L := plateauEnd f
  let M := supportEnd f
  have h1L : 1 ≤ L := (one_le_windowLength hf_cand).trans hWL
  have hM1 : f (M + 1) = 0 := eq_zero_of_supportEnd_lt hf_cand (Nat.lt_succ_self M)
  let V : Finset ℝ := (Finset.range (M + 2)).image f
  have hmem_V (t : ℕ) : f t ∈ V := by
    by_cases ht : t < M + 2
    · exact Finset.mem_image_of_mem f (Finset.mem_range.mpr ht)
    · rw [eq_zero_of_supportEnd_lt hf_cand (by omega), ← hM1]
      exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))
  have hcard_ge : 3 ≤ V.card := by
    have hsub : ({0, f tm, 1} : Finset ℝ) ⊆ V := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hM1 ▸ hmem_V (M + 1)
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hmem_V tm
        · exact (Finset.mem_singleton.mp hx).symm ▸ hf0 ▸ hmem_V 0
    have hcardS : ({0, f tm, 1} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htm_pos.ne]),
        Finset.card_insert_of_notMem (by simp [htm_lt1.ne]), Finset.card_singleton]
    exact hcardS ▸ Finset.card_le_card hsub
  let k := V.card - 1
  have hk2 : 2 ≤ k := by omega
  have hk_card : V.card = k + 1 := by omega
  let emb := V.orderEmbOfFin hk_card
  let α : Fin (k + 1) → ℝ := fun i ↦ emb i.rev
  have hα_anti : StrictAnti α := fun i j hij ↦ emb.strictMono (Fin.rev_lt_rev.mpr hij)
  have hV_sub_range : ∀ y ∈ V, ∃ i : Fin (k + 1), α i = y := fun y hy ↦ by
    obtain ⟨j, rfl⟩ : y ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin V hk_card]
    exact ⟨j.rev, by simp [α]⟩
  have hα_ex (i : Fin (k + 1)) : ∃ t : ℕ, f t = α i := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem V hk_card i.rev)
    exact ⟨t, ht⟩
  have hα_zero : α 0 = 1 := by
    obtain ⟨t, ht⟩ := hα_ex 0; obtain ⟨i₁, hi₁⟩ := hV_sub_range 1 (hf0 ▸ hmem_V 0)
    exact le_antisymm (ht ▸ (hIcc t).2) (hi₁ ▸ hα_anti.antitone (Fin.zero_le i₁))
  have hα_last : α (Fin.last k) = 0 := by
    obtain ⟨t, ht⟩ := hα_ex (Fin.last k)
    obtain ⟨i₀, hi₀⟩ := hV_sub_range 0 (hM1 ▸ hmem_V (M + 1))
    exact le_antisymm (hi₀ ▸ hα_anti.antitone (Fin.le_last i₀)) (ht ▸ (hIcc t).1)
  let tau : Fin k → ℕ := fun i ↦ Nat.find (hα_ex i.succ)
  have htau_spec (i : Fin k) : f (tau i) = α i.succ := Nat.find_spec (hα_ex i.succ)
  have hlt_tau_iff (i : Fin k) (t : ℕ) : t < tau i ↔ α i.succ < f t :=
    ⟨fun ht ↦ lt_of_le_of_ne (htau_spec i ▸ hanti ht.le)
      fun heq ↦ Nat.find_min (hα_ex i.succ) ht heq.symm,
      fun hlt ↦ lt_of_not_ge fun hge ↦ hlt.not_ge (htau_spec i ▸ hanti hge)⟩
  have hL_lt_tau (i : Fin k) : L < tau i := by
    rw [hlt_tau_iff, apply_plateauEnd_eq_one hf_cand, ← hα_zero]; exact hα_anti (Fin.succ_pos i)
  have htau_le_M_succ (i : Fin k) : tau i ≤ M + 1 :=
    le_of_not_gt fun hlt ↦ (not_le_of_gt (by
      have hpos := (hlt_tau_iff i (M + 1)).mp hlt; rwa [hM1, ← hα_last] at hpos))
      (hα_anti.antitone (Fin.le_last i.succ))
  let ℓ : Fin (k + 1) → ℕ := Fin.cases L (fun i : Fin k ↦ tau i - L)
  let ρ : Fin k → ℝ := fun i ↦ α i.castSucc - α i.succ
  have hℓ0 : ℓ 0 = L := rfl
  have hℓ_succ (i : Fin k) : ℓ i.succ = tau i - L := Fin.cases_succ i
  have hWeak : IsWeakFITParams k ℓ ρ := isWeakFITParams_iff.mpr
    ⟨hk2, Fin.cases h1L fun i ↦ by rw [hℓ_succ]; have := hL_lt_tau i; omega,
      fun i ↦ by
        rw [hℓ0, hℓ_succ]
        have := htau_le_M_succ i; have := plateauEnd_add_windowLength hf_cand; omega,
      fun i j hij ↦ by
        dsimp only; rw [hℓ_succ, hℓ_succ]
        have hlt : tau i < tau j :=
          (hlt_tau_iff j (tau i)).mpr (htau_spec i ▸ hα_anti (Fin.succ_lt_succ_iff.mpr hij))
        have := hL_lt_tau i; omega,
      fun i ↦ sub_pos.mpr (hα_anti Fin.castSucc_lt_succ),
      by dsimp only [ρ]; rw [sum_castSucc_sub_succ k α, hα_zero, hα_last, sub_zero]⟩
  refine ⟨k, ℓ, ρ, hWeak, hℓ0, fun t ↦ ?_⟩
  obtain ⟨m, hm⟩ := hV_sub_range (f t) (hmem_V t)
  rw [fitTargetProfile_nat_eq_sum_filter hWeak t]
  have hfilter : Finset.univ.filter (fun i : Fin k ↦ t < ℓ 0 + ℓ i.succ) =
      Finset.univ.filter (fun i : Fin k ↦ (m : ℕ) ≤ (i : ℕ)) := by
    ext i
    have hadd : ℓ 0 + ℓ i.succ = tau i := by rw [hℓ0, hℓ_succ]; have := hL_lt_tau i; omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadd, hlt_tau_iff, ← hm,
      hα_anti.lt_iff_gt, Fin.lt_def, Fin.val_succ]
    omega
  rw [hfilter]; dsimp only [ρ]
  rw [sum_filter_le_castSucc_sub_succ k α m, hα_last, sub_zero, hm]

/-- **Sharp Repair B**: For any candidate profile $f \in \mathcal{A}$, $f$ is realized on
$\mathbb{N}$ by a strict FIT parameter tuple $(k, \ell, \rho) \in \mathcal{P}$ (`IsFITParams`) if
and only if $W(f) + 1 \le L(f)$. -/
theorem exists_isFITParams_fitTargetProfile_eq_iff {f : ℕ → ℝ} (hf : IsBoundedWindowCandidate f) :
    (∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ),
      IsFITParams k ℓ ρ ∧ ∀ t : ℕ, f t = fitTargetProfile k ℓ ρ (t : ℝ)) ↔
      windowLength f + 1 ≤ plateauEnd f := by
  refine ⟨fun ⟨k, ℓ, ρ, hP, hfeq⟩ ↦ ?_, fun hWL1 ↦ ?_⟩
  · simpa [← funext hfeq] using windowLength_add_one_le_plateauEnd_of_isFITParams hP
  · obtain ⟨k, ℓ, ρ, hWeak, hℓ0, hfeq⟩ :=
      exists_isWeakFITParams_fitTargetProfile_eq ⟨hf, by omega⟩
    have hsup : supportEnd f = ℓ 0 + ℓ (Fin.last k) - 1 := by
      rw [funext hfeq, supportEnd_fitTargetProfile hWeak]
    have := plateauEnd_add_windowLength hf; have := hWeak.one_le_ell (Fin.last k)
    have hlast_le : ℓ (Fin.last k) ≤ ℓ 0 := by omega
    exact ⟨k, ℓ, ρ, isFITParams_iff.mpr ⟨hWeak.two_le_k, hWeak.one_le_ell,
      fun i ↦ (ell_succ_le_ell_last hWeak i).trans hlast_le,
      hWeak.strictMono_ell_succ, hWeak.rho_pos, hWeak.sum_rho⟩, hfeq⟩

/-! #### Intended-domain 4-value canonical witness -/

/-- Intended-domain $4$-value bounded-window profile taking values $1, 2/3, 1/3, 0$, with
$L(f) = 3$, $M(f) = 5$, and $W(f) = 2$ satisfying $W(f) + 1 \le L(f)$. -/
noncomputable def canonicalBoundedWindowProfile : ℕ → ℝ
  | 0 | 1 | 2 | 3 => 1
  | 4 => 2 / 3
  | 5 => 1 / 3
  | _ + 6 => 0

lemma canonicalBoundedWindowProfile_def :
    canonicalBoundedWindowProfile = fun
      | 0 | 1 | 2 | 3 => 1 | 4 => 2 / 3 | 5 => 1 / 3 | _ + 6 => 0 := rfl

@[simp, grind =] lemma canonicalBoundedWindowProfile_zero :
    canonicalBoundedWindowProfile 0 = 1 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_one :
    canonicalBoundedWindowProfile 1 = 1 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_two :
    canonicalBoundedWindowProfile 2 = 1 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_three :
    canonicalBoundedWindowProfile 3 = 1 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_four :
    canonicalBoundedWindowProfile 4 = 2 / 3 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_five :
    canonicalBoundedWindowProfile 5 = 1 / 3 := rfl
@[simp, grind =] lemma canonicalBoundedWindowProfile_add_six (n : ℕ) :
    canonicalBoundedWindowProfile (n + 6) = 0 := rfl

lemma isBoundedWindowCandidate_canonicalBoundedWindowProfile :
    IsBoundedWindowCandidate canonicalBoundedWindowProfile := by
  rw [isBoundedWindowCandidate_iff_exists]
  refine ⟨antitone_nat_of_succ_le fun n ↦ ?_, fun t ↦ ?_, rfl, ⟨4, by norm_num⟩, ⟨6, rfl⟩⟩
  · rcases n with _ | _ | _ | _ | _ | _ | n <;>
      dsimp only [canonicalBoundedWindowProfile] <;> norm_num
  · rcases t with _ | _ | _ | _ | _ | _ | t <;>
      dsimp only [canonicalBoundedWindowProfile] <;> norm_num

@[simp, grind =] lemma plateauEnd_canonicalBoundedWindowProfile :
    plateauEnd canonicalBoundedWindowProfile = 3 := by
  rw [plateauEnd_eq_iff isBoundedWindowCandidate_canonicalBoundedWindowProfile]; norm_num

@[simp, grind =] lemma supportEnd_canonicalBoundedWindowProfile :
    supportEnd canonicalBoundedWindowProfile = 5 := by
  rw [supportEnd_eq_iff isBoundedWindowCandidate_canonicalBoundedWindowProfile]
  exact ⟨by norm_num, rfl⟩

@[simp, grind =] lemma windowLength_canonicalBoundedWindowProfile :
    windowLength canonicalBoundedWindowProfile = 2 := by
  rw [windowLength_def, supportEnd_canonicalBoundedWindowProfile,
    plateauEnd_canonicalBoundedWindowProfile]

/-- `canonicalBoundedWindowProfile` belongs to $\mathcal{B}$. -/
theorem isBoundedWindowProfile_canonicalBoundedWindowProfile :
    IsBoundedWindowProfile canonicalBoundedWindowProfile :=
  ⟨isBoundedWindowCandidate_canonicalBoundedWindowProfile, by simp⟩

/-- `canonicalBoundedWindowProfile` satisfies $W(f) + 1 \le L(f)$. -/
theorem windowLength_add_one_le_plateauEnd_canonicalBoundedWindowProfile :
    windowLength canonicalBoundedWindowProfile + 1 ≤ plateauEnd canonicalBoundedWindowProfile := by
  simp

/-- `canonicalBoundedWindowProfile` admits a strict FIT parameter realization in $\mathcal{P}$. -/
theorem exists_isFITParams_canonicalBoundedWindowProfile :
    ∃ (k : ℕ) (ℓ : Fin (k + 1) → ℕ) (ρ : Fin k → ℝ),
      IsFITParams k ℓ ρ ∧
        ∀ t : ℕ, canonicalBoundedWindowProfile t = fitTargetProfile k ℓ ρ (t : ℝ) :=
  (exists_isFITParams_fitTargetProfile_eq_iff
    isBoundedWindowCandidate_canonicalBoundedWindowProfile).mpr
    windowLength_add_one_le_plateauEnd_canonicalBoundedWindowProfile

end Realization

end Papers.arxiv_2509_23069
