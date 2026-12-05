module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Difference Operators and Maximum Principles

1D discrete difference operators ($D^-$, $D^+$, $\Delta$) on $\mathbb{N} \to \mathbb{R}$,
telescoping sums, discrete integration by parts on $\{0, \ldots, T\}$, monotonicity, and discrete
weak, strong, and comparison maximum principles (`arXiv:2503.21039`).

## Main declarations

- `Papers.arxiv_2503_21039.diffBack`, `Papers.arxiv_2503_21039.diffFwd`,
  `Papers.arxiv_2503_21039.laplacian1D`,
  `Papers.arxiv_2503_21039.diffFwd_diffBack_eq_laplacian1D`,
  `Papers.arxiv_2503_21039.diffBack_diffFwd_eq_laplacian1D`,
  `Papers.arxiv_2503_21039.sum_diffBack_eq`, `Papers.arxiv_2503_21039.sum_diffFwd_eq`,
  `Papers.arxiv_2503_21039.sum_mul_diffBack_eq`, `Papers.arxiv_2503_21039.sum_mul_diffFwd_eq`,
  `Papers.arxiv_2503_21039.sum_diffBack_mul_diffBack_eq`,
  `Papers.arxiv_2503_21039.nonincreasing_of_diffBack_nonpos`,
  `Papers.arxiv_2503_21039.nonincreasing_of_diffFwd_nonpos`,
  `Papers.arxiv_2503_21039.nonneg_of_diffBack_nonpos`.
- `Papers.arxiv_2503_21039.discrete_weak_maximum_principle`,
  `Papers.arxiv_2503_21039.discrete_strong_maximum_principle`,
  `Papers.arxiv_2503_21039.discrete_weak_maximum_principle_nat`,
  `Papers.arxiv_2503_21039.discrete_strong_maximum_principle_nat`,
  `Papers.arxiv_2503_21039.discrete_comparison_principle_nat`,
  `Papers.arxiv_2503_21039.strong_maximum_principle_boundary_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2503.21039v1`):
- Lines 2145–2147 (`D^- j`), 2224–2233 (`D^+`, `\Delta`), 2600–2622 (IBP on $\{0,\ldots,T\}$):
  `diffBack`, `diffFwd`, `laplacian1D`, `diffFwd_diffBack_eq_laplacian1D`, `sum_diffBack_eq`,
  `sum_mul_diffBack_eq`, `sum_mul_diffFwd_eq`, `sum_diffBack_mul_diffBack_eq`,
  `nonincreasing_of_diffBack_nonpos`.
- Lines 3614–3635: `discrete_weak_maximum_principle`,
  `discrete_strong_maximum_principle`, `discrete_weak_maximum_principle_nat`,
  `discrete_strong_maximum_principle_nat`, `discrete_comparison_principle_nat`,
  `strong_maximum_principle_boundary_counterexample`.

## Formalization Notes

- Lemma `\label{lem:mp}` prints the zero-witness range as $\{(t_0 - 1), \ldots, (t_1 + 1)\}$
  instead of $\{(t_0 + 1), \ldots, (t_1 - 1)\}$; boundary vanishing does not force $u \equiv 0$
  (`strong_maximum_principle_boundary_counterexample`). `discrete_strong_maximum_principle`
  repairs this to $t_0 < t_2 < t_1$.
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

/-! ### 1. Discrete 1D Difference Operators -/

section DiscreteDifferences

/-- Backward discrete difference $D^- j(t) = j(t) - j(t - 1)$ on $\mathbb{N} \to \mathbb{R}$. -/
def diffBack (j : ℕ → ℝ) (t : ℕ) : ℝ := j t - j (t - 1)
lemma diffBack_def (j : ℕ → ℝ) : diffBack j = fun t ↦ j t - j (t - 1) := rfl
@[simp, grind =] lemma diffBack_apply (j : ℕ → ℝ) (t : ℕ) :
    diffBack j t = j t - j (t - 1) := rfl
@[simp] lemma diffBack_const (c : ℝ) : diffBack (fun _ ↦ c) = 0 := by ext t; simp
lemma diffBack_zero (j : ℕ → ℝ) : diffBack j 0 = 0 := by simp
lemma diffBack_add (v w : ℕ → ℝ) (t : ℕ) :
    diffBack (fun s ↦ v s + w s) t = diffBack v t + diffBack w t := by simp; ring
lemma diffBack_sub (v w : ℕ → ℝ) (t : ℕ) :
    diffBack (fun s ↦ v s - w s) t = diffBack v t - diffBack w t := by simp; ring
lemma diffBack_smul (c : ℝ) (j : ℕ → ℝ) (t : ℕ) :
    diffBack (fun s ↦ c * j s) t = c * diffBack j t := by simp; ring

/-- Forward discrete difference $D^+ j(t) = j(t + 1) - j(t)$ on $\mathbb{N} \to \mathbb{R}$. -/
def diffFwd (j : ℕ → ℝ) (t : ℕ) : ℝ := j (t + 1) - j t
lemma diffFwd_def (j : ℕ → ℝ) : diffFwd j = fun t ↦ j (t + 1) - j t := rfl
@[simp, grind =] lemma diffFwd_apply (j : ℕ → ℝ) (t : ℕ) :
    diffFwd j t = j (t + 1) - j t := rfl
@[simp] lemma diffFwd_const (c : ℝ) : diffFwd (fun _ ↦ c) = 0 := by ext t; simp
lemma diffBack_succ (j : ℕ → ℝ) (t : ℕ) : diffBack j (t + 1) = diffFwd j t := by simp
lemma diffFwd_add (v w : ℕ → ℝ) (t : ℕ) :
    diffFwd (fun s ↦ v s + w s) t = diffFwd v t + diffFwd w t := by simp; ring
lemma diffFwd_sub (v w : ℕ → ℝ) (t : ℕ) :
    diffFwd (fun s ↦ v s - w s) t = diffFwd v t - diffFwd w t := by simp; ring
lemma diffFwd_smul (c : ℝ) (j : ℕ → ℝ) (t : ℕ) :
    diffFwd (fun s ↦ c * j s) t = c * diffFwd j t := by simp; ring

/-- One-dimensional discrete Laplacian $\Delta j(t) = j(t + 1) - 2 j(t) + j(t - 1)$. -/
def laplacian1D (j : ℕ → ℝ) (t : ℕ) : ℝ := j (t + 1) - 2 * j t + j (t - 1)
lemma laplacian1D_def (j : ℕ → ℝ) :
    laplacian1D j = fun t ↦ j (t + 1) - 2 * j t + j (t - 1) := rfl
@[simp, grind =] lemma laplacian1D_apply (j : ℕ → ℝ) (t : ℕ) :
    laplacian1D j t = j (t + 1) - 2 * j t + j (t - 1) := rfl
@[simp] lemma laplacian1D_const (c : ℝ) : laplacian1D (fun _ ↦ c) = 0 := by ext t; simp; ring
lemma laplacian1D_add (v w : ℕ → ℝ) (t : ℕ) :
    laplacian1D (fun s ↦ v s + w s) t = laplacian1D v t + laplacian1D w t := by simp; ring
lemma laplacian1D_sub (v w : ℕ → ℝ) (t : ℕ) :
    laplacian1D (fun s ↦ v s - w s) t = laplacian1D v t - laplacian1D w t := by simp; ring
lemma laplacian1D_smul (c : ℝ) (j : ℕ → ℝ) (t : ℕ) :
    laplacian1D (fun s ↦ c * j s) t = c * laplacian1D j t := by simp; ring

/-- For $1 \le t$, the discrete Laplacian equals $D^+ D^- j(t)$. -/
lemma diffFwd_diffBack_eq_laplacian1D (j : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    diffFwd (diffBack j) t = laplacian1D j t := by
  cases t with | zero => exact absurd ht (by decide) | succ k => simp; ring

/-- For $1 \le t$, the discrete Laplacian also equals $D^- D^+ j(t)$. -/
lemma diffBack_diffFwd_eq_laplacian1D (j : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    diffBack (diffFwd j) t = laplacian1D j t := by
  cases t with | zero => exact absurd ht (by decide) | succ k => simp; ring

/-- Telescoping sum for the backward difference: $\sum_{t=1}^T D^- j(t) = j(T) - j(0)$. -/
theorem sum_diffBack_eq (j : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, diffBack j t = j T - j 0 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, diffBack_succ, diffFwd_apply]; ring

/-- Telescoping sum for the forward difference: $\sum_{t=0}^{T-1} D^+ j(t) = j(T) - j(0)$. -/
theorem sum_diffFwd_eq (j : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, diffFwd j t = j T - j 0 := by
  simp only [diffFwd_apply]; exact Finset.sum_range_sub j T

/-- Discrete integration by parts on $\{0, \ldots, T\}$ ($1 \le T$) pairing $a$ with $D^- j$. -/
theorem sum_mul_diffBack_eq (a j : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, a t * diffBack j t =
      a T * j T - a 1 * j 0 - ∑ t ∈ Finset.Icc 1 (T - 1), diffFwd a t * j t := by
  induction T, hT using Nat.le_induction with
  | base => simp [diffBack_apply]; ring
  | succ k hk ih =>
    have hsplit : ∑ t ∈ Finset.Icc 1 k, diffFwd a t * j t =
        (∑ t ∈ Finset.Icc 1 (k - 1), diffFwd a t * j t) + diffFwd a k * j k := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1)]
      rw [Nat.sub_add_cancel hk]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.add_sub_cancel, hsplit,
      diffBack_succ, diffFwd_apply, diffFwd_apply]
    ring

/-- Discrete integration by parts on $\{0, \ldots, T\}$ ($1 \le T$) pairing $a$ with $D^+ j$. -/
theorem sum_mul_diffFwd_eq (a j : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, a t * diffFwd j t =
      a (T - 1) * j T - a 0 * j 0 - ∑ t ∈ Finset.Icc 1 (T - 1), diffBack a t * j t := by
  have hibp := sum_mul_diffBack_eq (fun t ↦ a (t - 1)) j hT
  have hL : ∑ t ∈ Finset.Icc 1 T, a (t - 1) * diffBack j t =
      ∑ t ∈ Finset.range T, a t * diffFwd j t := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_add_right_sub_eq (f := fun t ↦ a t * diffFwd j t) 0 T 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [diffBack_apply, diffFwd_apply, Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1]
  have hR : ∑ t ∈ Finset.Icc 1 (T - 1), diffFwd (fun s ↦ a (s - 1)) t * j t =
      ∑ t ∈ Finset.Icc 1 (T - 1), diffBack a t * j t :=
    Finset.sum_congr rfl fun t _ ↦ by simp [diffFwd_apply, diffBack_apply]
  rw [hL, hR] at hibp; simpa using hibp

/-- Discrete Green's identity on $\{0, \ldots, T\}$ ($1 \le T$). -/
theorem sum_diffBack_mul_diffBack_eq (u j : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, diffBack u t * diffBack j t =
      diffBack u T * j T - diffBack u 1 * j 0 -
        ∑ t ∈ Finset.Icc 1 (T - 1), laplacian1D u t * j t := by
  rw [sum_mul_diffBack_eq (diffBack u) j hT]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦
    by rw [diffFwd_diffBack_eq_laplacian1D u (Finset.mem_Icc.mp ht).1])

/-- A function $j : \mathbb{N} \to \mathbb{R}$ with $D^- j \le 0$ on $\{1, \ldots, T\}$ is
nonincreasing on $\{0, \ldots, T\}$. -/
theorem nonincreasing_of_diffBack_nonpos {j : ℕ → ℝ} {T : ℕ}
    (h : ∀ t, 1 ≤ t → t ≤ T → diffBack j t ≤ 0) :
    ∀ ⦃s t : ℕ⦄, s ≤ t → t ≤ T → j t ≤ j s := by
  intro s t hst htT
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep := h (m + 1) (by omega) htT
    simp only [diffBack_succ, diffFwd_apply] at hstep
    linarith [ih (Nat.le_of_succ_le htT)]

/-- A function $j : \mathbb{N} \to \mathbb{R}$ with $D^+ j \le 0$ on $\{0, \ldots, T - 1\}$ is
nonincreasing on $\{0, \ldots, T\}$. -/
theorem nonincreasing_of_diffFwd_nonpos {j : ℕ → ℝ} {T : ℕ}
    (h : ∀ t, t < T → diffFwd j t ≤ 0) :
    ∀ ⦃s t : ℕ⦄, s ≤ t → t ≤ T → j t ≤ j s := by
  refine nonincreasing_of_diffBack_nonpos fun t ht1 htT ↦ ?_
  cases t with | zero => exact absurd ht1 (by omega) | succ k => ?_
  rw [diffBack_succ]; exact h k (by omega)

/-- If $D^- j \le 0$ on $\{1, \ldots, T\}$ and $0 \le j(T)$, then $0 \le j(t)$ for all $t \le T$. -/
theorem nonneg_of_diffBack_nonpos {j : ℕ → ℝ} {T : ℕ}
    (h : ∀ t, 1 ≤ t → t ≤ T → diffBack j t ≤ 0) (hT : 0 ≤ j T) :
    ∀ ⦃t : ℕ⦄, t ≤ T → 0 ≤ j t :=
  fun _ htT ↦ le_trans hT (nonincreasing_of_diffBack_nonpos h htT le_rfl)

end DiscreteDifferences

/-! ### 2. Discrete Maximum Principles (Appendix Lemma `lem:mp`) -/

section MaximumPrinciple

/-- Discrete weak maximum principle on $\mathbb{Z}$: if $b \ge 1$, $t_0 < t_1$,
$u(t + 1) - 2 b u(t) + u(t - 1) \ge 0$ for $t \in (t_0, t_1)$, and $u(t_0), u(t_1) \le 0$, then
$u(t) \le 0$ for all $t \in [t_0, t_1]$. -/
theorem discrete_weak_maximum_principle {b : ℝ} (hb : 1 ≤ b) {t₀ t₁ : ℤ} (ht : t₀ < t₁)
    {u : ℤ → ℝ}
    (hsub : ∀ t : ℤ, t₀ < t → t < t₁ → 0 ≤ u (t + 1) - 2 * b * u t + u (t - 1))
    (h0 : u t₀ ≤ 0) (h1 : u t₁ ≤ 0) :
    ∀ t : ℤ, t₀ ≤ t → t ≤ t₁ → u t ≤ 0 := by
  classical
  by_contra hneg; push Not at hneg
  obtain ⟨t_pos, ht0, ht1, hpos⟩ := hneg
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ := Finset.exists_max_image (Finset.Icc t₀ t₁) u
    ⟨t₀, Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt ht⟩⟩
  let M : ℝ := u t_max
  have hM_pos : 0 < M := lt_of_lt_of_le hpos (ht_max_ge t_pos (Finset.mem_Icc.mpr ⟨ht0, ht1⟩))
  let T : Finset ℤ := (Finset.Icc t₀ t₁).filter (fun t ↦ u t = M)
  have hT_ne : T.Nonempty := ⟨t_max, Finset.mem_filter.mpr ⟨ht_max_mem, rfl⟩⟩
  let tStar : ℤ := T.min' hT_ne
  have htStar := Finset.mem_filter.mp (Finset.min'_mem T hT_ne)
  have huStar : u tStar = M := htStar.2; have htStar_bounds := Finset.mem_Icc.mp htStar.1
  have htStar_gt0 : t₀ < tStar :=
    lt_of_le_of_ne htStar_bounds.1 fun (heq : t₀ = tStar) ↦ by linarith [heq ▸ h0]
  have htStar_lt1 : tStar < t₁ :=
    lt_of_le_of_ne htStar_bounds.2 fun (heq : tStar = t₁) ↦ by linarith [heq ▸ h1]
  have h_rhs_le := ht_max_ge (tStar + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h_lhs_lt : u (tStar - 1) < M := lt_of_le_of_ne
    (ht_max_ge (tStar - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) fun heq ↦ by
      have hle := Finset.min'_le T (tStar - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, heq⟩); omega
  have h_op := hsub tStar htStar_gt0 htStar_lt1
  have h_mul := le_mul_of_one_le_left (by linarith : 0 ≤ u tStar) hb
  have h_assoc : 2 * b * u tStar = 2 * (b * u tStar) := mul_assoc 2 b (u tStar); linarith

/-- Discrete strong maximum principle on $\mathbb{Z}$ (repaired interior zero-witness condition):
under the hypotheses of `discrete_weak_maximum_principle`, if $u(t_2) = 0$ at some interior point
$t_2 \in (t_0, t_1)$, then $u(t) = 0$ for all $t \in [t_0, t_1]$. -/
theorem discrete_strong_maximum_principle {b : ℝ} (hb : 1 ≤ b) {t₀ t₁ : ℤ} (ht : t₀ < t₁)
    {u : ℤ → ℝ}
    (hsub : ∀ t : ℤ, t₀ < t → t < t₁ → 0 ≤ u (t + 1) - 2 * b * u t + u (t - 1))
    (h0 : u t₀ ≤ 0) (h1 : u t₁ ≤ 0)
    (hint : ∃ t₂ : ℤ, t₀ < t₂ ∧ t₂ < t₁ ∧ u t₂ = 0) :
    ∀ t : ℤ, t₀ ≤ t → t ≤ t₁ → u t = 0 := by
  have hweak := discrete_weak_maximum_principle hb ht hsub h0 h1
  have hstep : ∀ s : ℤ, t₀ < s → s < t₁ → u s = 0 → u (s - 1) = 0 ∧ u (s + 1) = 0 :=
    fun s hs0 hs1 hus ↦ by
      have hs_op := hsub s hs0 hs1; rw [hus, mul_zero, sub_zero] at hs_op
      have hm := hweak (s - 1) (by omega) (by omega); have hp := hweak (s + 1) (by omega) (by omega)
      exact ⟨by linarith, by linarith⟩
  obtain ⟨t₂, ht₂₀, ht₂₁, hu₂⟩ := hint
  have hleft : ∀ k : ℕ, t₀ ≤ t₂ - (k : ℤ) → u (t₂ - k) = 0 := fun k ↦ by
    induction k with
    | zero => intro _; simpa using hu₂
    | succ k ih =>
      intro hk; rw [show t₂ - ((k + 1 : ℕ) : ℤ) = t₂ - (k : ℤ) - 1 by push_cast; ring]
      exact (hstep (t₂ - k) (by omega) (by omega) (ih (by omega))).1
  have hright : ∀ k : ℕ, t₂ + (k : ℤ) ≤ t₁ → u (t₂ + k) = 0 := fun k ↦ by
    induction k with
    | zero => intro _; simpa using hu₂
    | succ k ih =>
      intro hk; rw [show t₂ + ((k + 1 : ℕ) : ℤ) = t₂ + (k : ℤ) + 1 by push_cast; ring]
      exact (hstep (t₂ + k) (by omega) (by omega) (ih (by omega))).2
  intro t ht0 ht1
  rcases le_or_gt t t₂ with _ | _
  · rw [show t = t₂ - ((t₂ - t).toNat : ℤ) by omega]; exact hleft (t₂ - t).toNat (by omega)
  · rw [show t = t₂ + ((t - t₂).toNat : ℤ) by omega]; exact hright (t - t₂).toNat (by omega)

private lemma nat_subsolution_to_int {β : ℝ} {t₀ t₁ : ℕ} {u : ℕ → ℝ}
    (hsub : ∀ t : ℕ, t₀ < t → t < t₁ → 0 ≤ laplacian1D u t - β * u t) :
    ∀ z : ℤ, (t₀ : ℤ) < z → z < (t₁ : ℤ) →
      0 ≤ u (z + 1).toNat - 2 * (1 + β / 2) * u z.toNat + u (z - 1).toNat := by
  intro z hz0 hz1
  rw [show (z + 1).toNat = z.toNat + 1 by omega, show (z - 1).toNat = z.toNat - 1 by omega]
  have hz_ineq := hsub z.toNat (by omega) (by omega)
  rw [laplacian1D_apply] at hz_ineq; linarith

/-- Natural-number specialization of `discrete_weak_maximum_principle`: if $\beta \ge 0$,
$t_0 < t_1$, $\Delta u(t) - \beta u(t) \ge 0$ on $(t_0, t_1)$, and $u(t_0), u(t_1) \le 0$, then
$u(t) \le 0$ for all $t \in \mathrm{Icc}\, t_0\, t_1$. -/
theorem discrete_weak_maximum_principle_nat {β : ℝ} (hβ : 0 ≤ β) {t₀ t₁ : ℕ} (ht : t₀ < t₁)
    {u : ℕ → ℝ} (hsub : ∀ t : ℕ, t₀ < t → t < t₁ → 0 ≤ laplacian1D u t - β * u t)
    (h0 : u t₀ ≤ 0) (h1 : u t₁ ≤ 0) : ∀ t ∈ Finset.Icc t₀ t₁, u t ≤ 0 := fun t hm ↦ by
  obtain ⟨hmt0, hmt1⟩ := Finset.mem_Icc.mp hm
  simpa using discrete_weak_maximum_principle (b := 1 + β / 2) (by linarith)
    (t₀ := (t₀ : ℤ)) (t₁ := (t₁ : ℤ)) (by exact_mod_cast ht) (u := fun z : ℤ ↦ u z.toNat)
    (nat_subsolution_to_int hsub) (by simpa using h0) (by simpa using h1)
    (t : ℤ) (by exact_mod_cast hmt0) (by exact_mod_cast hmt1)

/-- Natural-number specialization of `discrete_strong_maximum_principle`: if $\beta \ge 0$,
$t_0 < t_1$, $\Delta u(t) - \beta u(t) \ge 0$ on $(t_0, t_1)$, $u(t_0), u(t_1) \le 0$, and
$u(t_2) = 0$ at some interior point $t_2 \in (t_0, t_1)$, then $u(t) = 0$ on
$\mathrm{Icc}\, t_0\, t_1$. -/
theorem discrete_strong_maximum_principle_nat {β : ℝ} (hβ : 0 ≤ β) {t₀ t₁ : ℕ} (ht : t₀ < t₁)
    {u : ℕ → ℝ} (hsub : ∀ t : ℕ, t₀ < t → t < t₁ → 0 ≤ laplacian1D u t - β * u t)
    (h0 : u t₀ ≤ 0) (h1 : u t₁ ≤ 0) (hint : ∃ t₂ : ℕ, t₀ < t₂ ∧ t₂ < t₁ ∧ u t₂ = 0) :
    ∀ t ∈ Finset.Icc t₀ t₁, u t = 0 := fun t hm ↦ by
  obtain ⟨hmt0, hmt1⟩ := Finset.mem_Icc.mp hm; obtain ⟨t₂, ht₂₀, ht₂₁, hu₂⟩ := hint
  simpa using discrete_strong_maximum_principle (b := 1 + β / 2) (by linarith)
    (t₀ := (t₀ : ℤ)) (t₁ := (t₁ : ℤ)) (by exact_mod_cast ht) (u := fun z : ℤ ↦ u z.toNat)
    (nat_subsolution_to_int hsub) (by simpa using h0) (by simpa using h1)
    ⟨(t₂ : ℤ), by exact_mod_cast ht₂₀, by exact_mod_cast ht₂₁, by simpa using hu₂⟩
    (t : ℤ) (by exact_mod_cast hmt0) (by exact_mod_cast hmt1)

/-- Discrete comparison principle on $\mathbb{N}$: if $\beta \ge 0$, $t_0 < t_1$,
$\Delta v(t) - \beta v(t) \le \Delta w(t) - \beta w(t)$ for $t \in (t_0, t_1)$, and
$w(t_0) \le v(t_0)$, $w(t_1) \le v(t_1)$, then $w \le v$ on $\mathrm{Icc}\, t_0\, t_1$, and if
equality holds at any interior point $t_2 \in (t_0, t_1)$, then $w = v$ on
$\mathrm{Icc}\, t_0\, t_1$. -/
theorem discrete_comparison_principle_nat {β : ℝ} (hβ : 0 ≤ β) {t₀ t₁ : ℕ} (ht : t₀ < t₁)
    {v w : ℕ → ℝ}
    (hdiff : ∀ t : ℕ, t₀ < t → t < t₁ → laplacian1D v t - β * v t ≤ laplacian1D w t - β * w t)
    (h0 : w t₀ ≤ v t₀) (h1 : w t₁ ≤ v t₁) :
    (∀ t ∈ Finset.Icc t₀ t₁, w t ≤ v t) ∧
      ((∃ t₂ : ℕ, t₀ < t₂ ∧ t₂ < t₁ ∧ w t₂ = v t₂) → ∀ t ∈ Finset.Icc t₀ t₁, w t = v t) := by
  let u : ℕ → ℝ := fun t ↦ w t - v t
  have hsub : ∀ t : ℕ, t₀ < t → t < t₁ → 0 ≤ laplacian1D u t - β * u t := fun t ht0 ht1 ↦ by
    have hd := hdiff t ht0 ht1
    change 0 ≤ laplacian1D (fun s ↦ w s - v s) t - β * (w t - v t); rw [laplacian1D_sub]; linarith
  refine ⟨fun t hm ↦ sub_nonpos.mp (discrete_weak_maximum_principle_nat hβ ht hsub
      (sub_nonpos.mpr h0) (sub_nonpos.mpr h1) t hm),
    fun ⟨t₂, ht₂₀, ht₂₁, heq⟩ t hm ↦ sub_eq_zero.mp (discrete_strong_maximum_principle_nat
      hβ ht hsub (sub_nonpos.mpr h0) (sub_nonpos.mpr h1) ⟨t₂, ht₂₀, ht₂₁, sub_eq_zero.mpr heq⟩
      t hm)⟩

/-- Counterexample showing that the preprint's extended zero-witness range
$\{(t_0 - 1), \ldots, (t_1 + 1)\}$ in Lemma `\label{lem:mp}` is too broad: for $b = 1$,
$t_0 = 0$, $t_1 = 2$, and $u(t) = -t$, all hypotheses hold and $u(0) = 0$, yet $u(1) = -1 \ne 0$. -/
theorem strong_maximum_principle_boundary_counterexample :
    ∃ (b : ℝ) (t₀ t₁ : ℤ) (u : ℤ → ℝ),
      1 ≤ b ∧ t₀ < t₁ ∧
      (∀ t : ℤ, t₀ < t → t < t₁ → 0 ≤ u (t + 1) - 2 * b * u t + u (t - 1)) ∧
      u t₀ ≤ 0 ∧ u t₁ ≤ 0 ∧ (∃ t₂ : ℤ, t₀ - 1 ≤ t₂ ∧ t₂ ≤ t₁ + 1 ∧ u t₂ = 0) ∧
      ¬ ∀ t : ℤ, t₀ ≤ t → t ≤ t₁ → u t = 0 := by
  refine ⟨1, 0, 2, fun t ↦ -(t : ℝ), le_rfl, by omega, ?_, by simp, by norm_num,
    ⟨0, by omega, by omega, by simp⟩, ?_⟩
  · intro t _ _; dsimp only; push_cast; linarith
  · intro h; have h1 := h 1 (by omega) (by omega); norm_num at h1

end MaximumPrinciple

end Papers.arxiv_2503_21039
