module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuf Amidu, Khaled Elbassioni, Adriana F.
   Gabor, "Online Multiple Resource Allocation Problems with Departures via the Primal-Dual
   Approach", arXiv:2510.04737 (v1), https://arxiv.org/abs/2510.04737v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Shared Foundations for Primal-Dual Online Resource Allocation with Departures

This module provides the shared discrete-time interval infrastructure, interval-halving overlap
lemmas, exponential primal-dual update identities and logarithmic competitive-ratio inequalities,
and the bipartite degree-constrained matching LP integrality and strong duality theorem used across
all three variants of online multiple resource allocation with departures (`arXiv:2510.04737v1`):

- **Discrete occupation intervals**: `slotInterval s d` representing
  $\{s, s + 1, \dots, s + d - 1\} \subseteq \mathbb{Z}$ with exact cardinality $d$.
- **Interval-halving overlap lemma**: partitioning requests occupying slot $t_0$ into left-heavy
  ($t_0 - s_i \ge d_i / 2$) and right-heavy ($t_0 - s_i < d_i / 2$) subsets yields a subcollection
  carrying more than $C / 2$ weight whose occupation intervals share a common window $T_0$ of
  cardinality at least $d_{\min} / 2$.
- **Exponential update & linearization bounds**: exact invariance of
  $\theta_{\min} (e^{\gamma z / C} - 1)$ under multiplicative-additive price updates, linear upper
  bounds for $e^{x \ln 2} - 1$ on $[0, 1]$, and $O(\log(\cdot))$ competitive-ratio bounds.
- **Batch matching LP integrality and strong duality**: unconditional existence of binary primal
  and nonnegative dual optimal solutions with zero duality gap for per-batch load-constrained
  assignment LPs via Poincaré–Heller–Tompkins total unimodularity, Hoffman–Kruskal extreme-point
  integrality, and inequality-form LP strong duality.

## Main declarations

- `slotInterval`, `slotInterval_def`, `mem_slotInterval_iff`, `card_slotInterval`,
  `slotInterval_zero`: discrete half-open occupation intervals on $\mathbb{Z}$.
- `leftHeavySubset`, `rightHeavySubset`, `exists_leftHeavy_overlap`, `exists_rightHeavy_overlap`,
  `exists_half_overlap_of_sum_gt`: interval-halving overlap theorem for overloaded time slots.
- `exp_update_invariant`, `le_exp_update`, `exp_update_nonneg`, `one_add_div_le_exp_mul`,
  `exp_mul_log_two_sub_one_le`, `exp_div_sub_one_le`, `exp_half_gamma_sub_one_eq`,
  `exp_half_gamma_mmd_sub_one_eq`, `competitive_ratio_log_bound`,
  `competitive_ratio_pure_log_bound`, `mmd_competitive_ratio_log_bound`,
  `mmd_competitive_ratio_pure_log_bound`: exponential potential identities and logarithmic bounds.
- `exists_bipartiteMatching_primal_dual_optimal`, `batchPrimalOpt`, `batchDualU`, `batchDualH`,
  `batchPrimal_dual_strong_duality`: exact integer primal and dual optimal batch matching solver.

## Source correspondence

- `main_manuscript.tex`: Section 3, Lemma 1, Lemma 2, Lemma 3, Figure 1, Section 5, and Section 6.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_04737

/-! ### Discrete Time-Slot Occupation Intervals -/

/-- The discrete time-slot interval `{s, s + 1, ..., s + d - 1}` of duration `d` starting at
slot `s`. -/
def slotInterval (s : ℤ) (d : ℕ) : Finset ℤ :=
  Finset.Ico s (s + (d : ℤ))

/-- Definitional unfolding of `slotInterval`. -/
lemma slotInterval_def (s : ℤ) (d : ℕ) :
    slotInterval s d = Finset.Ico s (s + (d : ℤ)) :=
  rfl

@[simp, grind =]
lemma mem_slotInterval_iff (s : ℤ) (d : ℕ) (t : ℤ) :
    t ∈ slotInterval s d ↔ s ≤ t ∧ t < s + (d : ℤ) :=
  Finset.mem_Ico

@[simp, grind =]
lemma card_slotInterval (s : ℤ) (d : ℕ) :
    (slotInterval s d).card = d := by
  rw [slotInterval_def, Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

@[simp, grind =]
lemma slotInterval_zero (s : ℤ) :
    slotInterval s 0 = ∅ := by
  simp [slotInterval_def]

/-- Any slot `t` inside `slotInterval s d` witnesses a strictly positive duration `0 < d`. -/
lemma pos_duration_of_mem_slotInterval {s : ℤ} {d : ℕ} {t : ℤ}
    (ht : t ∈ slotInterval s d) : 0 < d := by
  rw [mem_slotInterval_iff] at ht
  omega

/-- Any slot `t` inside `slotInterval s d` satisfies `s ≤ t`. -/
lemma le_of_mem_slotInterval {s : ℤ} {d : ℕ} {t : ℤ}
    (ht : t ∈ slotInterval s d) : s ≤ t :=
  (mem_slotInterval_iff s d t).mp ht |>.1

/-- Any slot `t` inside `slotInterval s d` satisfies `t + 1 ≤ s + d`. -/
lemma add_one_le_add_of_mem_slotInterval {s : ℤ} {d : ℕ} {t : ℤ}
    (ht : t ∈ slotInterval s d) : t + 1 ≤ s + (d : ℤ) := by
  have hlt : t < s + (d : ℤ) := (mem_slotInterval_iff s d t).mp ht |>.2
  omega

/-! ### Interval-Halving Overlap Theorem for Overloaded Slots -/

/-- Requests occupying slot `t₀` whose elapsed duration `t₀ - sᵢ` is at least half their total
duration `dᵢ / 2` (the left-heavy subset `I₁`). -/
def leftHeavySubset {ι : Type*} [Fintype ι] (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ (d i : ℤ) ≤ 2 * (t₀ - s i)

/-- Definitional unfolding of `leftHeavySubset`. -/
lemma leftHeavySubset_def {ι : Type*} [Fintype ι] (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) :
    leftHeavySubset s d t₀ = Finset.univ.filter fun i ↦ (d i : ℤ) ≤ 2 * (t₀ - s i) :=
  rfl

/-- Requests occupying slot `t₀` whose elapsed duration `t₀ - sᵢ` is strictly less than half
their total duration `dᵢ / 2` (the right-heavy subset `I₂`). -/
def rightHeavySubset {ι : Type*} [Fintype ι] (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) : Finset ι :=
  Finset.univ.filter fun i ↦ 2 * (t₀ - s i) < (d i : ℤ)

/-- Definitional unfolding of `rightHeavySubset`. -/
lemma rightHeavySubset_def {ι : Type*} [Fintype ι] (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) :
    rightHeavySubset s d t₀ = Finset.univ.filter fun i ↦ 2 * (t₀ - s i) < (d i : ℤ) :=
  rfl

/-- Total weight over `ι` decomposes into the sum over `leftHeavySubset` and
`rightHeavySubset`. -/
lemma sum_leftHeavy_add_sum_rightHeavy {ι : Type*} [Fintype ι]
    (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) (w : ι → ℝ) :
    (∑ i ∈ leftHeavySubset s d t₀, w i) + (∑ i ∈ rightHeavySubset s d t₀, w i) = ∑ i, w i := by
  classical
  rw [leftHeavySubset_def, rightHeavySubset_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : ι ↦ (d i : ℤ) ≤ 2 * (t₀ - s i)) w
  have hfilt : Finset.univ.filter (fun i : ι ↦ ¬ ((d i : ℤ) ≤ 2 * (t₀ - s i))) =
      Finset.univ.filter (fun i : ι ↦ 2 * (t₀ - s i) < (d i : ℤ)) := by
    ext i
    simp [not_le]
  rw [hfilt] at hsplit
  exact hsplit

/-- For any nonempty left-heavy collection `I₁` of intervals containing `t₀` with durations at
least `dmin`, their common intersection contains a window `T₀` around `t₀` of size exceeding
`dmin / 2`. -/
theorem exists_leftHeavy_overlap {ι : Type*} [Fintype ι]
    (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) (dmin : ℝ)
    (hne : (leftHeavySubset s d t₀).Nonempty)
    (hmem : ∀ i ∈ leftHeavySubset s d t₀, t₀ ∈ slotInterval (s i) (d i))
    (hd : ∀ i ∈ leftHeavySubset s d t₀, dmin ≤ (d i : ℝ)) :
    ∃ T₀ : Finset ℤ,
      t₀ ∈ T₀ ∧
      (∀ i ∈ leftHeavySubset s d t₀, ∀ t ∈ T₀, t ∈ slotInterval (s i) (d i)) ∧
      dmin / 2 + 1 ≤ (T₀.card : ℝ) := by
  obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ := Finset.exists_mem_eq_sup' hne s
  set smax : ℤ := (leftHeavySubset s d t₀).sup' hne s
  have hi₁_le : smax ≤ t₀ := by
    rw [hi₁_eq]
    exact le_of_mem_slotInterval (hmem i₁ hi₁_mem)
  refine ⟨Finset.Ico smax (t₀ + 1), Finset.mem_Ico.mpr ⟨hi₁_le, lt_add_one t₀⟩, ?_, ?_⟩
  · intro i hi t ht
    rw [Finset.mem_Ico] at ht
    rw [mem_slotInterval_iff]
    have hsi : s i ≤ smax := Finset.le_sup' s hi
    have hti : t₀ < s i + (d i : ℤ) := (mem_slotInterval_iff (s i) (d i) t₀).mp (hmem i hi) |>.2
    omega
  · have hcard : (Finset.Ico smax (t₀ + 1)).card = (t₀ + 1 - smax).toNat := Int.card_Ico smax _
    have hnonneg : (0 : ℤ) ≤ t₀ + 1 - smax := by omega
    have hcard_cast : ((Finset.Ico smax (t₀ + 1)).card : ℝ) = ((t₀ + 1 - smax : ℤ) : ℝ) := by
      rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hcard_cast]
    have hf : (d i₁ : ℤ) ≤ 2 * (t₀ - s i₁) := (Finset.mem_filter.mp hi₁_mem).2
    have hleft : (d i₁ : ℤ) ≤ 2 * (t₀ - smax) := by
      rw [hi₁_eq]
      exact hf
    have hleft_real : (d i₁ : ℝ) ≤ 2 * ((t₀ - smax : ℤ) : ℝ) := by exact_mod_cast hleft
    have hdi₁ : dmin ≤ (d i₁ : ℝ) := hd i₁ hi₁_mem
    have hcast : ((t₀ + 1 - smax : ℤ) : ℝ) = ((t₀ - smax : ℤ) : ℝ) + 1 := by
      push_cast
      ring
    linarith

/-- For any nonempty right-heavy collection `I₂` of intervals containing `t₀` with durations at
least `dmin`, their common intersection contains a window `T₀` starting at `t₀` of size strictly
exceeding `dmin / 2`. -/
theorem exists_rightHeavy_overlap {ι : Type*} [Fintype ι]
    (s : ι → ℤ) (d : ι → ℕ) (t₀ : ℤ) (dmin : ℝ)
    (hne : (rightHeavySubset s d t₀).Nonempty)
    (hmem : ∀ i ∈ rightHeavySubset s d t₀, t₀ ∈ slotInterval (s i) (d i))
    (hd : ∀ i ∈ rightHeavySubset s d t₀, dmin ≤ (d i : ℝ)) :
    ∃ T₀ : Finset ℤ,
      t₀ ∈ T₀ ∧
      (∀ i ∈ rightHeavySubset s d t₀, ∀ t ∈ T₀, t ∈ slotInterval (s i) (d i)) ∧
      dmin / 2 < (T₀.card : ℝ) := by
  let endSlot : ι → ℤ := fun i ↦ s i + (d i : ℤ)
  obtain ⟨i₂, hi₂_mem, hi₂_eq⟩ := Finset.exists_mem_eq_inf' hne endSlot
  set emin : ℤ := (rightHeavySubset s d t₀).inf' hne endSlot
  have hi₂_gt : t₀ < emin := by
    rw [hi₂_eq]
    exact (mem_slotInterval_iff (s i₂) (d i₂) t₀).mp (hmem i₂ hi₂_mem) |>.2
  refine ⟨Finset.Ico t₀ emin, Finset.mem_Ico.mpr ⟨le_rfl, hi₂_gt⟩, ?_, ?_⟩
  · intro i hi t ht
    rw [Finset.mem_Ico] at ht
    rw [mem_slotInterval_iff]
    have hsi : s i ≤ t₀ := le_of_mem_slotInterval (hmem i hi)
    have hei : emin ≤ s i + (d i : ℤ) := Finset.inf'_le endSlot hi
    omega
  · have hcard : (Finset.Ico t₀ emin).card = (emin - t₀).toNat := Int.card_Ico t₀ emin
    have hnonneg : (0 : ℤ) ≤ emin - t₀ := by omega
    have hcard_cast : ((Finset.Ico t₀ emin).card : ℝ) = ((emin - t₀ : ℤ) : ℝ) := by
      rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    rw [hcard_cast]
    have hright : 2 * (t₀ - s i₂) < (d i₂ : ℤ) := (Finset.mem_filter.mp hi₂_mem).2
    have heq : emin = s i₂ + (d i₂ : ℤ) := hi₂_eq
    have hdiff : (d i₂ : ℤ) < 2 * (emin - t₀) := by omega
    have hdiff_real : (d i₂ : ℝ) < 2 * ((emin - t₀ : ℤ) : ℝ) := by exact_mod_cast hdiff
    have hdi₂ : dmin ≤ (d i₂ : ℝ) := hd i₂ hi₂_mem
    linarith

/-- Whenever a finite collection of intervals occupying `t₀` with durations at least `dmin` has
total weight strictly greater than `C ≥ 0`, some nonempty subcollection `J` carries weight
strictly exceeding `C / 2` and shares a common intersection window `T₀` containing `t₀` with
`dmin / 2 ≤ T₀.card`. -/
theorem exists_half_overlap_of_sum_gt {ι : Type*} [Fintype ι]
    (s : ι → ℤ) (d : ι → ℕ) (w : ι → ℝ) (t₀ : ℤ) (C dmin : ℝ)
    (hC : 0 ≤ C)
    (hmem : ∀ i, t₀ ∈ slotInterval (s i) (d i))
    (hd : ∀ i, dmin ≤ (d i : ℝ))
    (hsum : C < ∑ i, w i) :
    ∃ (J : Finset ι) (T₀ : Finset ℤ),
      J.Nonempty ∧
      t₀ ∈ T₀ ∧
      C / 2 < ∑ i ∈ J, w i ∧
      (∀ i ∈ J, ∀ t ∈ T₀, t ∈ slotInterval (s i) (d i)) ∧
      dmin / 2 ≤ (T₀.card : ℝ) := by
  have hsplit := sum_leftHeavy_add_sum_rightHeavy s d t₀ w
  rcases le_total (∑ i ∈ leftHeavySubset s d t₀, w i) (∑ i ∈ rightHeavySubset s d t₀, w i) with
    hle | hge
  · have hgt : C / 2 < ∑ i ∈ rightHeavySubset s d t₀, w i := by linarith
    have hne : (rightHeavySubset s d t₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hgt
      linarith
    obtain ⟨T₀, ht₀, hsub, hcard⟩ :=
      exists_rightHeavy_overlap s d t₀ dmin hne (fun i _ ↦ hmem i) (fun i _ ↦ hd i)
    exact ⟨rightHeavySubset s d t₀, T₀, hne, ht₀, hgt, hsub, hcard.le⟩
  · have hgt : C / 2 < ∑ i ∈ leftHeavySubset s d t₀, w i := by linarith
    have hne : (leftHeavySubset s d t₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hgt
      linarith
    obtain ⟨T₀, ht₀, hsub, hcard⟩ :=
      exists_leftHeavy_overlap s d t₀ dmin hne (fun i _ ↦ hmem i) (fun i _ ↦ hd i)
    exact ⟨leftHeavySubset s d t₀, T₀, hne, ht₀, hgt, hsub, by linarith⟩

/-! ### Exponential Update Identities and Logarithmic Competitive-Ratio Bounds -/

/-- Exact exponential price invariant under a single multiplicative-additive update step
`p ↦ exp(w * γ / C) * p + θmin * (exp(w * γ / C) - 1)`. -/
theorem exp_update_invariant (θmin γ z w C : ℝ) (hC : C ≠ 0) :
    Real.exp (w * γ / C) * (θmin * (Real.exp (γ * z / C) - 1)) +
        θmin * (Real.exp (w * γ / C) - 1) =
      θmin * (Real.exp (γ * (z + w) / C) - 1) := by
  have hexp : Real.exp (w * γ / C) * Real.exp (γ * z / C) = Real.exp (γ * (z + w) / C) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc
    Real.exp (w * γ / C) * (θmin * (Real.exp (γ * z / C) - 1)) +
        θmin * (Real.exp (w * γ / C) - 1)
      = θmin * (Real.exp (w * γ / C) * Real.exp (γ * z / C) - 1) := by ring
    _ = θmin * (Real.exp (γ * (z + w) / C) - 1) := by rw [hexp]

/-- A single exponential price update is monotone non-decreasing for nonnegative prices and
weights. -/
theorem le_exp_update {p w γ C θmin : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hC : 0 < C) (hθ : 0 ≤ θmin) :
    p ≤ Real.exp (w * γ / C) * p + θmin * (Real.exp (w * γ / C) - 1) := by
  have harg : 0 ≤ w * γ / C := div_nonneg (mul_nonneg hw hγ) hC.le
  have hge1 : 1 ≤ Real.exp (w * γ / C) := Real.one_le_exp harg
  have hmul : p ≤ Real.exp (w * γ / C) * p := le_mul_of_one_le_left hp hge1
  have hbeta : 0 ≤ θmin * (Real.exp (w * γ / C) - 1) := mul_nonneg hθ (sub_nonneg.mpr hge1)
  linarith

/-- Exponential price updates preserve nonnegativity. -/
theorem exp_update_nonneg {p w γ C θmin : ℝ}
    (hp : 0 ≤ p) (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hC : 0 < C) (hθ : 0 ≤ θmin) :
    0 ≤ Real.exp (w * γ / C) * p + θmin * (Real.exp (w * γ / C) - 1) :=
  hp.trans (le_exp_update hp hw hγ hC hθ)

/-- Lower bound `1 + w / C ≤ exp(w * γ / C)` whenever `γ ≥ 1`, `w ≥ 0`, and `C > 0`. -/
theorem one_add_div_le_exp_mul {w γ C : ℝ}
    (hw : 0 ≤ w) (hγ : 1 ≤ γ) (hC : 0 < C) :
    1 + w / C ≤ Real.exp (w * γ / C) := by
  have hdiv : w / C ≤ w * γ / C :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hw hγ) hC.le
  linarith [Real.add_one_le_exp (w * γ / C)]

/-- Convexity bound `exp(x * log 2) - 1 ≤ x` for all `x ∈ [0, 1]`. -/
theorem exp_mul_log_two_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x * Real.log 2) - 1 ≤ x := by
  have hconv : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
  have ha : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hab : (1 - x) + x = 1 := sub_add_cancel 1 x
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2)) ha hx0 hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hineq
  linarith

/-- Linear upper bound `exp(w * γ / C) - 1 ≤ w * γ / (C * log 2)` when
`0 ≤ w * γ ≤ C * log 2` and `0 < C`. -/
theorem exp_div_sub_one_le {w γ C : ℝ}
    (hw : 0 ≤ w) (hγ : 0 ≤ γ) (hC : 0 < C) (hle : w * γ ≤ C * Real.log 2) :
    Real.exp (w * γ / C) - 1 ≤ w * γ / (C * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hClog2 : 0 < C * Real.log 2 := mul_pos hC hlog2
  let x : ℝ := w * γ / (C * Real.log 2)
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hw hγ) hClog2.le
  have hx1 : x ≤ 1 := (div_le_one hClog2).mpr hle
  have hexp : x * Real.log 2 = w * γ / C := by
    simp only [x]
    field_simp
  have hbound := exp_mul_log_two_sub_one_le hx0 hx1
  rwa [hexp] at hbound

/-- Exact algebraic simplification `exp((2 * log(2 + 4 * M)) / 2 - log 2) - 1 = 2 * M`. -/
theorem exp_half_gamma_sub_one_eq (M : ℝ) (hM : 0 < 2 + 4 * M) :
    Real.exp ((2 * Real.log (2 + 4 * M)) / 2 - Real.log 2) - 1 = 2 * M := by
  have harg : (2 * Real.log (2 + 4 * M)) / 2 - Real.log 2 = Real.log ((2 + 4 * M) / 2) := by
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.log_div hM.ne' (by norm_num)]
  rw [harg, Real.exp_log (by positivity)]
  ring

/-- Exact algebraic simplification `exp((2 * log(4 * M + 2)) / 2 - log 2) - 1 = 2 * M`. -/
theorem exp_half_gamma_mmd_sub_one_eq (M : ℝ) (hM : 0 < 4 * M + 2) :
    Real.exp ((2 * Real.log (4 * M + 2)) / 2 - Real.log 2) - 1 = 2 * M := by
  have hcomm : 4 * M + 2 = 2 + 4 * M := by ring
  rw [hcomm]
  exact exp_half_gamma_sub_one_eq M (by linarith)

/-- For all `x ≥ 1`, `log(2 + 4 * x) ≤ log 6 * (1 + log x)`. -/
theorem log_two_add_four_mul_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log (2 + 4 * x) ≤ Real.log 6 * (1 + Real.log x) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hle6x : 2 + 4 * x ≤ 6 * x := by linarith
  have hlog_le : Real.log (2 + 4 * x) ≤ Real.log (6 * x) :=
    Real.log_le_log (by positivity) hle6x
  rw [Real.log_mul (by norm_num) hxpos.ne'] at hlog_le
  have hlog6_ge1 : 1 ≤ Real.log 6 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

/-- Explicit logarithmic bound on the competitive ratio `4 * log(2 + 4 * x) / log 2` for all
`x ≥ 1`. -/
theorem competitive_ratio_log_bound {x : ℝ} (hx : 1 ≤ x) :
    4 * Real.log (2 + 4 * x) / Real.log 2 ≤ (4 * Real.log 6 / Real.log 2) * (1 + Real.log x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := log_two_add_four_mul_le hx
  calc
    4 * Real.log (2 + 4 * x) / Real.log 2
      ≤ 4 * (Real.log 6 * (1 + Real.log x)) / Real.log 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hlog2.le
    _ = (4 * Real.log 6 / Real.log 2) * (1 + Real.log x) := by ring

/-- Pure `O(log x)` bound on `4 * log(2 + 4 * x) / log 2` whenever `x ≥ 2`. -/
theorem competitive_ratio_pure_log_bound {x : ℝ} (hx : 2 ≤ x) :
    4 * Real.log (2 + 4 * x) / Real.log 2 ≤
      (4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hcr := competitive_ratio_log_bound (by linarith : 1 ≤ x)
  have h1 : 1 + Real.log x ≤ (1 / Real.log 2 + 1) * Real.log x := by
    have hdiv1 : 1 ≤ (1 / Real.log 2) * Real.log x := by
      rw [one_div_mul_eq_div, one_le_div hlog2]
      exact hlogx
    linarith
  have hcoeff_nonneg : 0 ≤ 4 * Real.log 6 / Real.log 2 := by positivity
  calc
    4 * Real.log (2 + 4 * x) / Real.log 2
      ≤ (4 * Real.log 6 / Real.log 2) * (1 + Real.log x) := hcr
    _ ≤ (4 * Real.log 6 / Real.log 2) * ((1 / Real.log 2 + 1) * Real.log x) :=
      mul_le_mul_of_nonneg_left h1 hcoeff_nonneg
    _ = (4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) * Real.log x := by ring

/-- Explicit logarithmic bound on `4 * log(4 * x + 2) / log 2` for all `x ≥ 1`. -/
theorem mmd_competitive_ratio_log_bound {x : ℝ} (hx : 1 ≤ x) :
    4 * Real.log (4 * x + 2) / Real.log 2 ≤ (4 * Real.log 6 / Real.log 2) * (1 + Real.log x) := by
  have hcomm : 4 * x + 2 = 2 + 4 * x := by ring
  rw [hcomm]
  exact competitive_ratio_log_bound hx

/-- Pure `O(log x)` bound on `4 * log(4 * x + 2) / log 2` whenever `x ≥ 2`. -/
theorem mmd_competitive_ratio_pure_log_bound {x : ℝ} (hx : 2 ≤ x) :
    4 * Real.log (4 * x + 2) / Real.log 2 ≤
      (4 * Real.log 6 / Real.log 2) * (1 / Real.log 2 + 1) * Real.log x := by
  have hcomm : 4 * x + 2 = 2 + 4 * x := by ring
  rw [hcomm]
  exact competitive_ratio_pure_log_bound hx

/-! ### Bipartite Degree-Constrained Matching LP Integrality and Strong Duality -/

/-- The integer incidence matrix of the complete bipartite graph on `B × K` with rows indexed by
`B ⊕ K` and columns indexed by `B × K`. -/
private def bipartiteIncidenceInt (B K : Type*) [DecidableEq B] [DecidableEq K] :
    Matrix (B ⊕ K) (B × K) ℤ :=
  Matrix.of fun r e ↦
    match r with
    | Sum.inl n => if n = e.1 then 1 else 0
    | Sum.inr k => if k = e.2 then 1 else 0

private lemma isTotallyUnimodular_bipartiteIncidenceInt
    (B K : Type*) [DecidableEq B] [DecidableEq K] :
    (bipartiteIncidenceInt B K).IsTotallyUnimodular := by
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  let s : B ⊕ K → SignType := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have htu_scaled :
      (Matrix.of fun e : B × K ↦ fun r : B ⊕ K ↦
        (bipartiteIncidenceInt B K)ᵀ e r * (s r : ℤ)).IsTotallyUnimodular := by
    have heq : (Matrix.of fun e : B × K ↦ fun r : B ⊕ K ↦
        (bipartiteIncidenceInt B K)ᵀ e r * (s r : ℤ)) =
        Matrix.of fun e : B × K ↦
          Pi.single (Sum.inl e.1) (1 : ℤ) - Pi.single (Sum.inr e.2) (1 : ℤ) := by
      ext e r
      rcases r with n | k <;> simp [bipartiteIncidenceInt, s, Pi.single_apply, eq_comm]
    rw [heq]
    exact Matrix.isTotallyUnimodular_of_single_sub_single
      (fun e : B × K ↦ Sum.inl e.1) (fun e : B × K ↦ Sum.inr e.2)
  have hback : (bipartiteIncidenceInt B K)ᵀ =
      Matrix.of fun e : B × K ↦ fun r : B ⊕ K ↦
        ((bipartiteIncidenceInt B K)ᵀ e r * (s r : ℤ)) * (s r : ℤ) := by
    ext e r
    rcases r with n | k <;> simp [s, mul_assoc]
  rw [hback]
  exact htu_scaled.mul_col_sign s

private lemma bipartiteIncidenceInt_mulVec_inl
    {B K : Type*} [Fintype B] [Fintype K] [DecidableEq B] [DecidableEq K]
    (x : B × K → ℝ) (n : B) :
    ((bipartiteIncidenceInt B K).map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl n) =
      ∑ k : K, x (n, k) := by
  simp only [bipartiteIncidenceInt, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.map_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp

private lemma bipartiteIncidenceInt_mulVec_inr
    {B K : Type*} [Fintype B] [Fintype K] [DecidableEq B] [DecidableEq K]
    (x : B × K → ℝ) (k : K) :
    ((bipartiteIncidenceInt B K).map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inr k) =
      ∑ n : B, x (n, k) := by
  simp [bipartiteIncidenceInt, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Unconditional existence of an integral binary primal optimal solution `x` and nonnegative dual
optimal solution `(u, h)` with zero duality gap for the per-batch load-balancing LP `(Pᵢ, Dᵢ)`. -/
theorem exists_bipartiteMatching_primal_dual_optimal
    {B K : Type*} [Fintype B] [Fintype K] (q : K → ℕ) (r : B → K → ℝ) :
    ∃ (x : B → K → ℝ) (u : B → ℝ) (h : K → ℝ),
      (∀ n k, x n k = 0 ∨ x n k = 1) ∧
      (∀ n k, r n k ≤ 0 → x n k = 0) ∧
      (∀ n, ∑ k, x n k ≤ 1) ∧
      (∀ k, ∑ n, x n k ≤ (q k : ℝ)) ∧
      (∀ n, 0 ≤ u n) ∧
      (∀ k, 0 ≤ h k) ∧
      (∀ n k, 0 < r n k → r n k ≤ u n + h k) ∧
      ∑ n, ∑ k, r n k * x n k = (∑ n, u n) + ∑ k, (q k : ℝ) * h k := by
  classical
  let A : Matrix (B ⊕ K) (B × K) ℤ := bipartiteIncidenceInt B K
  let A_ℝ : Matrix (B ⊕ K) (B × K) ℝ := A.map (Int.cast : ℤ → ℝ)
  let U : B × K → ℤ := fun e ↦ if 0 < r e.1 e.2 then 1 else 0
  let b₂ : B ⊕ K → ℤ := Sum.elim (fun _ ↦ 1) (fun k ↦ (q k : ℤ))
  let P : Set (B × K → ℝ) :=
    {x | (fun i ↦ ((0 : B × K → ℤ) i : ℝ)) ≤ x ∧ x ≤ (fun e ↦ (U e : ℝ)) ∧
      (fun i ↦ ((0 : B ⊕ K → ℤ) i : ℝ)) ≤ A_ℝ *ᵥ x ∧ A_ℝ *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))}
  let c_vec : B × K → ℝ := fun e ↦ r e.1 e.2
  have h0_mem : (0 : B × K → ℝ) ∈ P := by
    refine ⟨fun e ↦ by simp, fun e ↦ ?_, fun i ↦ by simp, fun i ↦ ?_⟩
    · simp only [Pi.zero_apply, U]
      split_ifs <;> norm_num
    · rcases i with n | k <;> simp [b₂]
  have hP_sub_box : P ⊆ Set.pi Set.univ fun e : B × K ↦ Set.Icc (0 : ℝ) (U e : ℝ) := by
    rintro x ⟨hx0, hxU, -, -⟩ e -
    exact ⟨by simpa using hx0 e, hxU e⟩
  have hP_bdd : Bornology.IsBounded P :=
    (isCompact_univ_pi fun e : B × K ↦ isCompact_Icc).isBounded.subset hP_sub_box
  let M_top : Matrix ((B ⊕ K) ⊕ (B ⊕ K)) (B × K) ℝ := Matrix.fromRows A_ℝ (-A_ℝ)
  let M_bot : Matrix ((B × K) ⊕ (B × K)) (B × K) ℝ :=
    Matrix.fromRows (1 : Matrix (B × K) (B × K) ℝ) (-(1 : Matrix (B × K) (B × K) ℝ))
  let M_all : Matrix (((B ⊕ K) ⊕ (B ⊕ K)) ⊕ ((B × K) ⊕ (B × K))) (B × K) ℝ :=
    Matrix.fromRows M_top M_bot
  let rhs_top : (B ⊕ K) ⊕ (B ⊕ K) → ℝ := Sum.elim (fun i ↦ (b₂ i : ℝ)) 0
  let rhs_bot : (B × K) ⊕ (B × K) → ℝ := Sum.elim (fun e ↦ (U e : ℝ)) 0
  let rhs_all : ((B ⊕ K) ⊕ (B ⊕ K)) ⊕ ((B × K) ⊕ (B × K)) → ℝ :=
    Sum.elim rhs_top rhs_bot
  have hP_half : P = M_all.halfspacePolyhedron rhs_all := by
    ext x
    rw [Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [M_all, M_top, M_bot, rhs_all, rhs_top, rhs_bot, Pi.le_def, Pi.zero_apply,
      Int.cast_zero, Sum.forall, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      Pi.neg_apply, Sum.elim_inl, Sum.elim_inr, neg_nonpos]
    tauto
  have hfin_ext : (Set.extremePoints ℝ P).Finite := by
    rw [hP_half]
    exact M_all.finite_extremePoints_halfspacePolyhedron rhs_all
  have hconv_ext : convexHull ℝ (Set.extremePoints ℝ P) = P := by
    rw [hP_half] at hP_bdd ⊢
    exact M_all.convexHull_extremePoints_halfspacePolyhedron hP_bdd
  have hcomp_P : IsCompact P := by
    rw [hP_half] at hP_bdd ⊢
    exact Metric.isCompact_of_isClosed_isBounded (M_all.isClosed_halfspacePolyhedron rhs_all) hP_bdd
  have hext_ne : (Set.extremePoints ℝ P).Nonempty := hcomp_P.extremePoints_nonempty ⟨0, h0_mem⟩
  obtain ⟨x_opt, hx_ext_mem, hx_max⟩ :=
    hfin_ext.toFinset.exists_max_image (fun y ↦ c_vec ⬝ᵥ y)
      (hfin_ext.toFinset_nonempty.mpr hext_ne)
  have hx_ext : x_opt ∈ Set.extremePoints ℝ P := hfin_ext.mem_toFinset.mp hx_ext_mem
  have hx_max_P : IsMaxOn (fun y ↦ c_vec ⬝ᵥ y) P x_opt := by
    have hhalf_conv : Convex ℝ {y : B × K → ℝ | c_vec ⬝ᵥ y ≤ c_vec ⬝ᵥ x_opt} := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at hy₁ hy₂ ⊢
      calc
        a * (c_vec ⬝ᵥ y₁) + b * (c_vec ⬝ᵥ y₂) ≤ a * (c_vec ⬝ᵥ x_opt) + b * (c_vec ⬝ᵥ x_opt) :=
          add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
        _ = (a + b) * (c_vec ⬝ᵥ x_opt) := (add_mul a b _).symm
        _ = c_vec ⬝ᵥ x_opt := by rw [hab, one_mul]
    have hsub : P ⊆ {y : B × K → ℝ | c_vec ⬝ᵥ y ≤ c_vec ⬝ᵥ x_opt} := by
      rw [← hconv_ext]
      exact convexHull_min (fun z hz ↦ hx_max z (hfin_ext.mem_toFinset.mpr hz)) hhalf_conv
    exact fun y hy ↦ hsub hy
  have hx_int : x_opt ∈ intPoints (B × K) :=
    (isTotallyUnimodular_bipartiteIncidenceInt B K).extremePoints_box_inter_subset_intPoints
      0 U 0 b₂ hx_ext
  have hx_P : x_opt ∈ P := extremePoints_subset hx_ext
  have hx_nonneg : ∀ e : B × K, 0 ≤ x_opt e := fun e ↦ by simpa using hx_P.1 e
  have hx_bin : ∀ e : B × K, x_opt e = 0 ∨ x_opt e = 1 := by
    intro e
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx_int e
    have hlo : 0 ≤ x_opt e := hx_nonneg e
    have hhi : x_opt e ≤ (U e : ℝ) := hx_P.2.1 e
    have hU1 : U e ≤ 1 := by
      simp only [U]
      split_ifs <;> norm_num
    rw [← hz] at hlo hhi ⊢
    have hz_lo : 0 ≤ z := by exact_mod_cast hlo
    have hz_hi : z ≤ 1 := (by exact_mod_cast hhi : z ≤ U e).trans hU1
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl <;> simp
  have hx_nonpos : ∀ e : B × K, r e.1 e.2 ≤ 0 → x_opt e = 0 := by
    intro e hle
    have hU0 : U e = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hle h)
    have hlo : 0 ≤ x_opt e := hx_nonneg e
    have hhi : x_opt e ≤ 0 := by simpa [hU0] using hx_P.2.1 e
    linarith
  have hx_row : ∀ n : B, ∑ k : K, x_opt (n, k) ≤ 1 := fun n ↦ by
    have h := hx_P.2.2.2 (Sum.inl n)
    rw [bipartiteIncidenceInt_mulVec_inl] at h
    simpa [b₂] using h
  have hx_col : ∀ k : K, ∑ n : B, x_opt (n, k) ≤ (q k : ℝ) := fun k ↦ by
    have h := hx_P.2.2.2 (Sum.inr k)
    rw [bipartiteIncidenceInt_mulVec_inr] at h
    simpa [b₂] using h
  let r_pos : B × K → ℝ := fun e ↦ max (r e.1 e.2) 0
  let cost : B ⊕ K → ℝ := Sum.elim (fun _ ↦ 1) (fun k ↦ (q k : ℝ))
  have hcost_eq : (fun i ↦ (b₂ i : ℝ)) = cost := by
    ext i
    rcases i with n | k <;> simp [b₂, cost]
  have hx_dual_opt : LinearProgramming.IsIneqDualOptimal A_ℝᵀ r_pos cost x_opt := by
    refine ⟨⟨fun e ↦ ?_, hx_nonneg⟩, fun x' hx' ↦ ?_⟩
    · rw [Matrix.transpose_transpose, ← hcost_eq]
      exact hx_P.2.2.2 e
    · let x'' : B × K → ℝ := fun e ↦ if 0 < r e.1 e.2 then x' e else 0
      have hx''_P : x'' ∈ P := by
        refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · simp only [Int.cast_zero, Pi.zero_apply, x'']
          split_ifs
          · exact hx'.nonneg e
          · exact le_rfl
        · simp only [x'', U]
          split_ifs with hpos
          · have hrow1 : (A_ℝ *ᵥ x') (Sum.inl e.1) ≤ cost (Sum.inl e.1) := by
              have h := hx'.le (Sum.inl e.1)
              rwa [Matrix.transpose_transpose] at h
            rw [bipartiteIncidenceInt_mulVec_inl] at hrow1
            have hle_sum : x' e ≤ ∑ k : K, x' (e.1, k) :=
              Finset.single_le_sum (fun k _ ↦ hx'.nonneg (e.1, k)) (Finset.mem_univ e.2)
            have hcost1 : cost (Sum.inl e.1) = 1 := rfl
            have hle1 : x' e ≤ 1 := hle_sum.trans (hrow1.trans_eq hcost1)
            simpa using hle1
          · norm_num
        · simp only [Pi.zero_apply, Int.cast_zero]
          rcases i with n | k
          · rw [bipartiteIncidenceInt_mulVec_inl]
            exact Finset.sum_nonneg fun k _ ↦ by
              simp only [x'']
              split_ifs <;> [exact hx'.nonneg (n, k); exact le_rfl]
          · rw [bipartiteIncidenceInt_mulVec_inr]
            exact Finset.sum_nonneg fun n _ ↦ by
              simp only [x'']
              split_ifs <;> [exact hx'.nonneg (n, k); exact le_rfl]
        · have hle_x' : ∀ e, x'' e ≤ x' e := fun e ↦ by
            simp only [x'']
            split_ifs <;> [exact le_rfl; exact hx'.nonneg e]
          have hAx : (A_ℝ *ᵥ x'') i ≤ (A_ℝ *ᵥ x') i := by
            rcases i with n | k
            · rw [bipartiteIncidenceInt_mulVec_inl, bipartiteIncidenceInt_mulVec_inl]
              exact Finset.sum_le_sum fun k _ ↦ hle_x' (n, k)
            · rw [bipartiteIncidenceInt_mulVec_inr, bipartiteIncidenceInt_mulVec_inr]
              exact Finset.sum_le_sum fun n _ ↦ hle_x' (n, k)
          have hAx' : (A_ℝ *ᵥ x') i ≤ cost i := by
            have h := hx'.le i
            rwa [Matrix.transpose_transpose] at h
          exact hAx.trans (hAx'.trans_eq (congrFun hcost_eq.symm i))
      have hobj_x' : r_pos ⬝ᵥ x' = c_vec ⬝ᵥ x'' := by
        simp only [dotProduct, r_pos, c_vec, x'']
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs with hpos
        · rw [max_eq_left hpos.le]
        · rw [max_eq_right (not_lt.mp hpos), zero_mul, mul_zero]
      have hobj_opt : r_pos ⬝ᵥ x_opt = c_vec ⬝ᵥ x_opt := by
        simp only [dotProduct, r_pos, c_vec]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hpos : 0 < r e.1 e.2
        · rw [max_eq_left hpos.le]
        · have h0 : x_opt e = 0 := hx_nonpos e (not_lt.mp hpos)
          simp [h0]
      rw [hobj_x', hobj_opt]
      exact hx_max_P hx''_P
  let y₀ : B ⊕ K → ℝ := Sum.elim (fun n ↦ ∑ k : K, r_pos (n, k)) (fun _ ↦ 0)
  have hy₀_feas : LinearProgramming.IsIneqPrimalFeasible A_ℝᵀ r_pos y₀ := by
    refine ⟨fun e ↦ ?_, fun i ↦ ?_⟩
    · have heval : (A_ℝᵀ *ᵥ y₀) e = y₀ (Sum.inl e.1) + y₀ (Sum.inr e.2) := by
        simp [A_ℝ, A, bipartiteIncidenceInt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [heval]
      simp only [y₀, Sum.elim_inl, Sum.elim_inr, add_zero]
      exact Finset.single_le_sum (fun k _ ↦ le_max_right _ _) (Finset.mem_univ e.2)
    · rcases i with n | k
      · exact Finset.sum_nonneg fun k _ ↦ le_max_right _ _
      · exact le_rfl
  obtain ⟨y, x', hy_opt, hx'_opt, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      ⟨y₀, hy₀_feas⟩ ⟨x_opt, hx_dual_opt.isIneqDualFeasible⟩
  have hobj_eq : r_pos ⬝ᵥ x' = r_pos ⬝ᵥ x_opt :=
    le_antisymm (hx_dual_opt.dotProduct_le hx'_opt.isIneqDualFeasible)
      (hx'_opt.dotProduct_le hx_dual_opt.isIneqDualFeasible)
  refine ⟨fun n k ↦ x_opt (n, k), fun n ↦ y (Sum.inl n), fun k ↦ y (Sum.inr k),
    fun n k ↦ hx_bin (n, k), fun n k hle ↦ hx_nonpos (n, k) hle, hx_row, hx_col,
    fun n ↦ hy_opt.isIneqPrimalFeasible.nonneg (Sum.inl n),
    fun k ↦ hy_opt.isIneqPrimalFeasible.nonneg (Sum.inr k),
    fun n k hpos ↦ ?_, ?_⟩
  · have hmul := hy_opt.isIneqPrimalFeasible.le_mulVec (n, k)
    have heval : (A_ℝᵀ *ᵥ y) (n, k) = y (Sum.inl n) + y (Sum.inr k) := by
      simp [A_ℝ, A, bipartiteIncidenceInt, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hrpos : r_pos (n, k) = r n k := max_eq_left hpos.le
    linarith
  · have hprimal_eq : ∑ n : B, ∑ k : K, r n k * x_opt (n, k) = r_pos ⬝ᵥ x_opt := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hpos : 0 < r e.1 e.2
      · simp [r_pos, hpos.le]
      · simp [hx_nonpos e (not_lt.mp hpos)]
    have hdual_eq : cost ⬝ᵥ y = (∑ n : B, y (Sum.inl n)) + ∑ k : K, (q k : ℝ) * y (Sum.inr k) := by
      simp [cost, dotProduct, Fintype.sum_sum_type]
    rw [hprimal_eq, ← hobj_eq, ← hgap, hdual_eq]

/-- Chosen integral primal and dual optimal triple `(x̄, ū, h̄)` for `(Pᵢ, Dᵢ)`. -/
protected noncomputable def batchChoice {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) :
    (B → K → ℝ) × (B → ℝ) × (K → ℝ) :=
  let h := exists_bipartiteMatching_primal_dual_optimal q r
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

private lemma batchChoice_spec {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) :
    (∀ n k, (Papers.arxiv_2510_04737.batchChoice q r).1 n k = 0 ∨
      (Papers.arxiv_2510_04737.batchChoice q r).1 n k = 1) ∧
    (∀ n k, r n k ≤ 0 → (Papers.arxiv_2510_04737.batchChoice q r).1 n k = 0) ∧
    (∀ n, ∑ k, (Papers.arxiv_2510_04737.batchChoice q r).1 n k ≤ 1) ∧
    (∀ k, ∑ n, (Papers.arxiv_2510_04737.batchChoice q r).1 n k ≤ (q k : ℝ)) ∧
    (∀ n, 0 ≤ (Papers.arxiv_2510_04737.batchChoice q r).2.1 n) ∧
    (∀ k, 0 ≤ (Papers.arxiv_2510_04737.batchChoice q r).2.2 k) ∧
    (∀ n k, 0 < r n k →
      r n k ≤ (Papers.arxiv_2510_04737.batchChoice q r).2.1 n +
        (Papers.arxiv_2510_04737.batchChoice q r).2.2 k) ∧
    ∑ n, ∑ k, r n k * (Papers.arxiv_2510_04737.batchChoice q r).1 n k =
      (∑ n, (Papers.arxiv_2510_04737.batchChoice q r).2.1 n) +
        ∑ k, (q k : ℝ) * (Papers.arxiv_2510_04737.batchChoice q r).2.2 k :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_bipartiteMatching_primal_dual_optimal q r)))

/-- Canonical binary primal optimal assignment `x̄` for the per-batch load-balancing LP `(Pᵢ)`. -/
noncomputable def batchPrimalOpt {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) : B → K → ℝ :=
  (Papers.arxiv_2510_04737.batchChoice q r).1

/-- Canonical nonnegative dual variable `ū` for requests in the per-batch LP `(Dᵢ)`. -/
noncomputable def batchDualU {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) : B → ℝ :=
  (Papers.arxiv_2510_04737.batchChoice q r).2.1

/-- Canonical nonnegative dual variable `h̄` for resource batch bounds in `(Dᵢ)`. -/
noncomputable def batchDualH {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) : K → ℝ :=
  (Papers.arxiv_2510_04737.batchChoice q r).2.2

/-- Every entry of `batchPrimalOpt q r` lies in `{0, 1}`. -/
theorem batchPrimalOpt_binary {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) (n : B) (k : K) :
    batchPrimalOpt q r n k = 0 ∨ batchPrimalOpt q r n k = 1 :=
  (batchChoice_spec q r).1 n k

/-- `batchPrimalOpt q r` vanishes on pairs with nonpositive reduced profit `r n k ≤ 0`. -/
theorem batchPrimalOpt_eq_zero_of_nonpos {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) {n : B} {k : K} (hr : r n k ≤ 0) :
    batchPrimalOpt q r n k = 0 :=
  (batchChoice_spec q r).2.1 n k hr

/-- `batchPrimalOpt q r` assigns each request `n` to at most one resource. -/
theorem batchPrimalOpt_row_sum_le {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) (n : B) :
    ∑ k, batchPrimalOpt q r n k ≤ 1 :=
  (batchChoice_spec q r).2.2.1 n

/-- `batchPrimalOpt q r` assigns at most `q k` batch requests to resource `k`. -/
theorem batchPrimalOpt_col_sum_le {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) (k : K) :
    ∑ n, batchPrimalOpt q r n k ≤ (q k : ℝ) :=
  (batchChoice_spec q r).2.2.2.1 k

/-- `batchDualU q r` is entrywise nonnegative. -/
theorem batchDualU_nonneg {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) (n : B) :
    0 ≤ batchDualU q r n :=
  (batchChoice_spec q r).2.2.2.2.1 n

/-- `batchDualH q r` is entrywise nonnegative. -/
theorem batchDualH_nonneg {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) (k : K) :
    0 ≤ batchDualH q r k :=
  (batchChoice_spec q r).2.2.2.2.2.1 k

/-- `(batchDualU q r, batchDualH q r)` satisfies `r n k ≤ ū n + h̄ k` whenever `0 < r n k`. -/
theorem batchDual_feasible_of_pos {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) {n : B} {k : K} (hr : 0 < r n k) :
    r n k ≤ batchDualU q r n + batchDualH q r k :=
  (batchChoice_spec q r).2.2.2.2.2.2.1 n k hr

/-- Strong LP duality between `batchPrimalOpt q r` and `(batchDualU q r, batchDualH q r)`. -/
theorem batchPrimal_dual_strong_duality {B K : Type*} [Fintype B] [Fintype K]
    (q : K → ℕ) (r : B → K → ℝ) :
    ∑ n, ∑ k, r n k * batchPrimalOpt q r n k =
      (∑ n, batchDualU q r n) + ∑ k, (q k : ℝ) * batchDualH q r k :=
  (batchChoice_spec q r).2.2.2.2.2.2.2

/-! ### Shared Finite Argmax, Finset Overlap, and Price Lower-Bound Helpers -/

/-- An element maximizing `f : K → ℝ` over a finite nonempty type `K`. -/
noncomputable def argmaxFinset {K : Type*} [Fintype K] [Nonempty K] (f : K → ℝ) : K :=
  Classical.choose (Finset.exists_mem_eq_sup' Finset.univ_nonempty f)

/-- Every element `k : K` has objective value at most `f (argmaxFinset f)`. -/
theorem le_argmaxFinset {K : Type*} [Fintype K] [Nonempty K] (f : K → ℝ) (k : K) :
    f k ≤ f (argmaxFinset f) :=
  (Finset.le_sup' f (Finset.mem_univ k)).trans_eq
    (Classical.choose_spec (Finset.exists_mem_eq_sup' Finset.univ_nonempty f)).2

/-- Finset-indexed form of `exists_half_overlap_of_sum_gt`. -/
theorem exists_half_overlap_finset_of_sum_gt {α : Type*}
    (I : Finset α) (s : α → ℤ) (d : α → ℕ) (w : α → ℝ) (t₀ : ℤ) (C dmin : ℝ)
    (hC : 0 ≤ C)
    (hmem : ∀ i ∈ I, t₀ ∈ slotInterval (s i) (d i))
    (hd : ∀ i ∈ I, dmin ≤ (d i : ℝ))
    (hsum : C < ∑ i ∈ I, w i) :
    ∃ (J : Finset α) (T₀ : Finset ℤ),
      J ⊆ I ∧
      J.Nonempty ∧
      t₀ ∈ T₀ ∧
      C / 2 < ∑ i ∈ J, w i ∧
      (∀ i ∈ J, ∀ t ∈ T₀, t ∈ slotInterval (s i) (d i)) ∧
      dmin / 2 ≤ (T₀.card : ℝ) := by
  classical
  have hsum_sub : C < ∑ i : I, w i.1 := by
    rwa [← Finset.sum_coe_sort I w] at hsum
  obtain ⟨Jsub, T₀, hJ_ne, ht₀, hJ_sum, hsub, hcard⟩ :=
    exists_half_overlap_of_sum_gt (fun i : I ↦ s i.1) (fun i : I ↦ d i.1)
      (fun i : I ↦ w i.1) t₀ C dmin hC (fun i ↦ hmem i.1 i.2) (fun i ↦ hd i.1 i.2) hsum_sub
  refine ⟨Jsub.image Subtype.val, T₀, ?_, hJ_ne.image Subtype.val, ht₀, ?_, ?_, hcard⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
    exact x.2
  · rwa [Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)]
  · intro i hi t ht
    rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
    exact hsub x hx t ht

/-- Shared price lower bound on an overlap window `T₀ ⊆ Tslot` when utilization on `T₀` exceeds
`C / 2 - C * log 2 / γ`. -/
theorem sum_price_gt_of_overlap {Tslot T₀ : Finset ℤ} {t₀ : ℤ}
    {p z : ℤ → ℝ} {θmin dmin γ C M : ℝ}
    (ht₀ : t₀ ∈ T₀) (hsub : T₀ ⊆ Tslot)
    (hp_nonneg : ∀ t ∈ Tslot, 0 ≤ p t)
    (hp_eq : ∀ t, p t = θmin * (Real.exp (γ * z t / C) - 1))
    (hz_gt : ∀ t ∈ T₀, C / 2 - C * Real.log 2 / γ < z t)
    (hT₀_card : dmin / 2 ≤ (T₀.card : ℝ))
    (hγ_eq : Real.exp (γ / 2 - Real.log 2) - 1 = 2 * M)
    (hθmin : 0 < θmin) (hγ : 0 < γ) (hC : 0 < C) (hM : 0 < M) :
    θmin * dmin * M < ∑ t ∈ Tslot, p t := by
  have hsum_sub : ∑ t ∈ T₀, p t ≤ ∑ t ∈ Tslot, p t :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun t ht _ ↦ hp_nonneg t ht
  have hterm : ∀ t ∈ T₀, θmin * (2 * M) < p t := by
    intro t ht
    have hlt : C / 2 - C * Real.log 2 / γ < z t := hz_gt t ht
    have hexp_arg : γ / 2 - Real.log 2 < γ * z t / C := by
      have hmul : γ * (C / 2 - C * Real.log 2 / γ) / C < γ * z t / C :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hγ) hC
      have heq : γ * (C / 2 - C * Real.log 2 / γ) / C = γ / 2 - Real.log 2 := by
        field_simp
      rwa [heq] at hmul
    have hexp : 2 * M < Real.exp (γ * z t / C) - 1 := by
      rw [← hγ_eq]
      exact sub_lt_sub_right (Real.exp_lt_exp.mpr hexp_arg) 1
    rw [hp_eq t]
    exact mul_lt_mul_of_pos_left hexp hθmin
  have hsum_T₀ : (T₀.card : ℝ) * (θmin * (2 * M)) < ∑ t ∈ T₀, p t := by
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨t₀, ht₀⟩ hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using hlt
  have hbase : θmin * dmin * M ≤ (T₀.card : ℝ) * (θmin * (2 * M)) := by
    have hpos : 0 ≤ θmin * (2 * M) := by positivity
    calc
      θmin * dmin * M = (dmin / 2) * (θmin * (2 * M)) := by ring
      _ ≤ (T₀.card : ℝ) * (θmin * (2 * M)) := mul_le_mul_of_nonneg_right hT₀_card hpos
  exact hbase.trans_lt (hsum_T₀.trans_le hsum_sub)

end Papers.arxiv_2510_04737
