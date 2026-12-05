module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2508_05471.RPP
public import Papers.arxiv_2508_05471.TourBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Analysis, Theorem 1, Remark 1, and Section 6

This module completes the formalization of Jingyang Zhao and Mingyu Xiao, *An Improved
Approximation Algorithm for the Capacitated Arc Routing Problem* (`arXiv:2508.05471`), proving:

* **Lemma 7**: upper bound on the approximation ratio in terms of
  `sup_{l ≥ 1, α ∈ [0, 1]} min (τ(α, l), η(α, l))` and exact equality (`iratio3`) with the
  supremum over arbitrary parameter sequences `(α₁, ..., α_t)`.
* **Theorem 1**: closed-form approximation ratio
  `5 / 2 - (2 l̃² + 10 l̃ + k - 4) / (2 k (4 l̃ - 1))` with `l̃ = ⌈(√(8k - 7) - 1) / 4⌉` for both
  the parametric (`carpAlgorithmWith`) and unconditional (`carpAlgorithm`) instantiations of
  Algorithm 1.
* **Section 6 single-tour theorem**: the exact same ratio is achieved using only `H₁` followed by
  JITP (`I.jitp I.rppTourH1`).
* **Asymptotics, Jansen comparison, Table 1, and Remark 1**:
  `5 / 2 - approxRatio k = Θ(1 / √k)`, `approxRatio k < 5 / 2 - 3 / (2k)` for all `k ≥ 2`, exact
  rational Table 1 values for `k = 3, ..., 8`, and the CVRP `α = 1` ratio from Remark 1.
* **Joint non-vacuity witness**: a concrete non-degenerate unit-demand metric CARP instance on
  `Fin 6` (`3` customers, capacity `k = 2`, strictly positive `optCARPCost`) exercising Theorem 1.

## Proof note

Rather than distributing `min` inside the tour sum (`main.tex:430`) or reducing to uniform
sequences via piecewise linearity at fixed `α` (`main.tex:498-500`), the proof uses the exact
Lagrangian convex combination `λ(k) f(α⃗) + (1 - λ(k)) g(α⃗)` with
`λ(k) = 2 (2k l̃ - l̃² - l̃ - k + 1) / ((k - 1) (4 l̃ - 1)) ∈ (0, 1)` (for `k ≥ 2`), which
algebraically bounds every tour simultaneously via a nonnegative convex combination of two
rearrangement identities at `l̃` and `l̃ + 1`.
-/

public section

namespace Papers.arxiv_2508_05471

open Asymptotics Filter Finset

/-! ### Ratio functions, discrete parameters, and closed forms -/

/-- Function `τ(α, l) = (5k - 3) / (2k) - (2l² - 2l + k - 1) α / (2kl)` from Lemma 7. -/
@[expose] noncomputable def tau (k : ℕ) (α : ℝ) (l : ℕ) : ℝ :=
  (5 * (k : ℝ) - 3) / (2 * (k : ℝ)) -
    (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) * α / (2 * (k : ℝ) * (l : ℝ))

/-- Function `η(α, l) = (2k - 1) / k - (l² + l - 2kl + k - 1) α / (kl)` from Lemma 7. -/
@[expose] noncomputable def eta (k : ℕ) (α : ℝ) (l : ℕ) : ℝ :=
  (2 * (k : ℝ) - 1) / (k : ℝ) -
    ((l : ℝ) ^ 2 + (l : ℝ) - 2 * (k : ℝ) * (l : ℝ) + (k : ℝ) - 1) * α / ((k : ℝ) * (l : ℝ))

/-- Optimal discrete parameter `l̃ = ⌈(√(8k - 7) - 1) / 4⌉` from Theorem 1. -/
@[expose] noncomputable def lTilde (k : ℕ) : ℕ :=
  Nat.ceil ((Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4)

/-- Closed-form approximation ratio from Theorem 1:
`5 / 2 - (2 l̃² + 10 l̃ + k - 4) / (2 k (4 l̃ - 1))`. -/
@[expose] noncomputable def approxRatio (k : ℕ) : ℝ :=
  5 / 2 - (2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4) /
    (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1))

/-- Supremum `sup_{l ≥ 1, α ∈ [0, 1]} min (τ(α, l), η(α, l))` from Lemma 7. -/
@[expose] noncomputable def optRatioSup (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ l : ℕ, 1 ≤ l ∧ ∃ α ∈ Set.Icc (0 : ℝ) 1, r = min (tau k α l) (eta k α l) }

/-- Per-tour objective `f(α⃗)` from Equation of `arXiv:2508.05471`. -/
@[expose] noncomputable def fObj (k t : ℕ) (α : ℕ → ℝ) (ht : 1 ≤ t) : ℝ :=
  let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  let α_tot := ∑ i ∈ Finset.Icc 1 t, α i
  let M := (Finset.Icc 1 t).sup' hne α
  (5 * (k : ℝ) - 3) / (2 * (k : ℝ)) +
    (2 / (k : ℝ)) * (α_tot - ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) -
    (((k : ℝ) - 1) / (2 * (k : ℝ))) * M

/-- Per-tour objective `g(α⃗)` from Equation of `arXiv:2508.05471`. -/
@[expose] noncomputable def gObj (k t : ℕ) (α : ℕ → ℝ) (ht : 1 ≤ t) : ℝ :=
  let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  let α_tot := ∑ i ∈ Finset.Icc 1 t, α i
  let M := (Finset.Icc 1 t).sup' hne α
  (2 * (k : ℝ) - 1) / (k : ℝ) +
    (2 * α_tot - (2 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) -
    (((k : ℝ) - 1) / (k : ℝ)) * M

/-- CVRP parameter `l̂ = ⌈(√(2k - 1) - 1) / 2⌉` from Remark 1 (`main.tex:667`). -/
@[expose] noncomputable def lHat (k : ℕ) : ℕ :=
  Nat.ceil ((Real.sqrt (2 * (k : ℝ) - 1) - 1) / 2)

/-- Closed-form CVRP approximation ratio from Remark 1 (`main.tex:667`):
`(5k - 3) / (2k) - (2 l̂² - 2 l̂ + k - 1) / (2 k l̂)`. -/
@[expose] noncomputable def cvrpRatio (k : ℕ) : ℝ :=
  tau k 1 (lHat k)

/-! ### Exact properties of `lTilde`, `tau`, `eta`, and the Lagrangian identity -/

/-- For `k = 1`, `lTilde 1 = 0`. -/
theorem lTilde_one : lTilde 1 = 0 := by
  unfold lTilde
  norm_num

/-- For `k = 1`, `approxRatio 1 = 1`. -/
theorem approxRatio_one : approxRatio 1 = 1 := by
  unfold approxRatio
  rw [lTilde_one]
  norm_num

/-- For `k ≥ 2`, `1 ≤ lTilde k`. -/
theorem one_le_lTilde {k : ℕ} (hk : 2 ≤ k) : 1 ≤ lTilde k := by
  unfold lTilde
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hle : (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 ≤ 0 := Nat.ceil_eq_zero.mp h0
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt : (3 : ℝ) ≤ Real.sqrt (8 * (k : ℝ) - 7) := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Upper quadratic inequality for `lTilde k` (`k ≥ 1`): `k - 1 ≤ 2 l̃² + l̃`. -/
theorem lTilde_upper_quad {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) - 1 ≤ 2 * (lTilde k : ℝ) ^ 2 + (lTilde k : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle : (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 ≤ (lTilde k : ℝ) := Nat.le_ceil _
  have h1 : Real.sqrt (8 * (k : ℝ) - 7) ≤ 4 * (lTilde k : ℝ) + 1 := by linarith
  have hnn : 0 ≤ Real.sqrt (8 * (k : ℝ) - 7) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (8 * (k : ℝ) - 7)) ^ 2 ≤ (4 * (lTilde k : ℝ) + 1) ^ 2 :=
    sq_le_sq' (by linarith) h1
  rw [Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- Lower quadratic inequality for `lTilde k` (`k ≥ 2`): `2 l̃² - 3 l̃ + 1 < k - 1`. -/
theorem lTilde_lower_quad {k : ℕ} (hk : 2 ≤ k) :
    2 * (lTilde k : ℝ) ^ 2 - 3 * (lTilde k : ℝ) + 1 < (k : ℝ) - 1 := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hl1 : 1 ≤ lTilde k := one_le_lTilde hk
  by_cases h1 : lTilde k = 1
  · rw [h1]; norm_num; linarith
  · have hl2 : 2 ≤ lTilde k := by omega
    have hlt : ((lTilde k - 1 : ℕ) : ℝ) < (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 := by
      have hpos : 0 < lTilde k := by omega
      have := Nat.lt_ceil.mp (show lTilde k - 1 < lTilde k by omega)
      exact this
    have hsub : ((lTilde k - 1 : ℕ) : ℝ) = (lTilde k : ℝ) - 1 := by
      rw [Nat.cast_sub hl1, Nat.cast_one]
    rw [hsub] at hlt
    have h2 : 4 * (lTilde k : ℝ) - 3 < Real.sqrt (8 * (k : ℝ) - 7) := by linarith
    have hl2' : (2 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hl2
    have hsq : (4 * (lTilde k : ℝ) - 3) ^ 2 < (Real.sqrt (8 * (k : ℝ) - 7)) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith

/-- At the ridge `α = l / (4l - 1)`, `τ(α, l) = η(α, l)`. -/
theorem tau_eq_eta_at_ridge {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    tau k ((l : ℝ) / (4 * (l : ℝ) - 1)) l = eta k ((l : ℝ) / (4 * (l : ℝ) - 1)) l := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  unfold tau eta
  set d := 4 * (l : ℝ) - 1 with hd_eq
  have hd : d ≠ 0 := by linarith
  field_simp
  rw [hd_eq]
  ring

/-- Closed-form identity at the ridge `α = l / (4l - 1)` (`main.tex:655`). -/
theorem eta_at_ridge_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    eta k ((l : ℝ) / (4 * (l : ℝ) - 1)) l =
      5 / 2 - (2 * (l : ℝ) ^ 2 + 10 * (l : ℝ) + (k : ℝ) - 4) /
        (2 * (k : ℝ) * (4 * (l : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  unfold eta
  set d := 4 * (l : ℝ) - 1 with hd_eq
  have hd : d ≠ 0 := by linarith
  field_simp
  rw [hd_eq]
  ring

/-- Exact discrete difference of ridge values (`main.tex:583`, Equation `1case6`). -/
theorem eta_at_ridge_diff {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    eta k ((l : ℝ) / (4 * (l : ℝ) - 1)) l -
      eta k (((l + 1 : ℕ) : ℝ) / (4 * ((l + 1 : ℕ) : ℝ) - 1)) (l + 1) =
    2 * (2 * (l : ℝ) ^ 2 + (l : ℝ) - (k : ℝ) + 1) /
      ((k : ℝ) * (4 * (l : ℝ) - 1) * (4 * (l : ℝ) + 3)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  rw [eta_at_ridge_eq hk hl, eta_at_ridge_eq hk (by omega)]
  push_cast
  have hden : 4 * ((l : ℝ) + 1) - 1 = 4 * (l : ℝ) + 3 := by ring
  rw [hden]
  set d₁ := 4 * (l : ℝ) - 1 with hd₁_eq
  set d₂ := 4 * (l : ℝ) + 3 with hd₂_eq
  have hd₁ : d₁ ≠ 0 := by linarith
  have hd₂ : d₂ ≠ 0 := by linarith
  field_simp
  rw [hd₁_eq, hd₂_eq]
  ring

/-- Discrete unimodality: for `k ≥ 2` and all `l ≥ 1`, `η(l / (4l - 1), l) ≤ approxRatio k`. -/
theorem eta_at_ridge_le_approxRatio {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    eta k ((l : ℝ) / (4 * (l : ℝ) - 1)) l ≤ approxRatio k := by
  have hk1 : 1 ≤ k := by omega
  have hlt1 : 1 ≤ lTilde k := one_le_lTilde hk
  rw [approxRatio, ← eta_at_ridge_eq hk1 hlt1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Show `h(j) ≤ h(j+1)` for `1 ≤ j < lTilde k` and `h(j+1) ≤ h(j)` for `lTilde k ≤ j`.
  have hinc : ∀ j : ℕ, 1 ≤ j → j < lTilde k →
      eta k ((j : ℝ) / (4 * (j : ℝ) - 1)) j ≤
        eta k (((j + 1 : ℕ) : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) - 1)) (j + 1) := by
    intro j hj1 hjlt
    have hdiff := eta_at_ridge_diff hk1 hj1
    have hj_lt : (j : ℝ) < (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 := Nat.lt_ceil.mp hjlt
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hsq : (4 * (j : ℝ) + 1) ^ 2 < (Real.sqrt (8 * (k : ℝ) - 7)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by linarith)] at hsq
    have hnum : 2 * (j : ℝ) ^ 2 + (j : ℝ) - (k : ℝ) + 1 ≤ 0 := by linarith
    have h4j : 0 < 4 * (j : ℝ) - 1 := by linarith
    have hden : 0 < (k : ℝ) * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3) := by positivity
    have hdiv : 2 * (2 * (j : ℝ) ^ 2 + (j : ℝ) - (k : ℝ) + 1) /
        ((k : ℝ) * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    linarith
  have hdec : ∀ j : ℕ, lTilde k ≤ j →
      eta k (((j + 1 : ℕ) : ℝ) / (4 * ((j + 1 : ℕ) : ℝ) - 1)) (j + 1) ≤
        eta k ((j : ℝ) / (4 * (j : ℝ) - 1)) j := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hlt1 hj
    have hdiff := eta_at_ridge_diff hk1 hj1
    have hj' : (lTilde k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hl' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hlt1
    have hq := lTilde_upper_quad hk1
    have hnum : 0 ≤ 2 * (j : ℝ) ^ 2 + (j : ℝ) - (k : ℝ) + 1 := by nlinarith
    have h4j : 0 < 4 * (j : ℝ) - 1 := by linarith
    have hden : 0 < (k : ℝ) * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3) := by
      have : (1 : ℝ) ≤ (j : ℝ) := by linarith
      positivity
    have hdiv : 0 ≤ 2 * (2 * (j : ℝ) ^ 2 + (j : ℝ) - (k : ℝ) + 1) /
        ((k : ℝ) * (4 * (j : ℝ) - 1) * (4 * (j : ℝ) + 3)) :=
      div_nonneg (by linarith) hden.le
    linarith
  by_cases hle : l ≤ lTilde k
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hstep : ∀ m : ℕ, l + m ≤ lTilde k →
        eta k ((l : ℝ) / (4 * (l : ℝ) - 1)) l ≤
          eta k (((l + m : ℕ) : ℝ) / (4 * ((l + m : ℕ) : ℝ) - 1)) (l + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hinc (l + m) (by omega) (by omega)
        have heq : l + (m + 1) = (l + m) + 1 := by omega
        rw [heq]
        exact h1.trans h2
    have := hstep d (by omega)
    simpa [hd] using this
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show lTilde k ≤ l by omega)
    rw [hd]
    clear hle hd hl
    induction d with
    | zero => simp
    | succ d ih =>
      have h2 := hdec (lTilde k + d) (by omega)
      have heq : lTilde k + (d + 1) = (lTilde k + d) + 1 := by omega
      rw [heq]
      exact h2.trans ih

/-- Every pair `(l ≥ 1, α ≥ 0)` satisfies `min (τ(α, l), η(α, l)) ≤ approxRatio k`. -/
theorem min_tau_eta_le_approxRatio {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {α : ℝ} (hα0 : 0 ≤ α) :
    min (tau k α l) (eta k α l) ≤ approxRatio k := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [approxRatio_one]
    refine (min_le_left _ _).trans ?_
    unfold tau
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have hl0 : (l : ℝ) ≠ 0 := by linarith
    have hsimp : (5 * (1 : ℝ) - 3) / (2 * (1 : ℝ)) -
        (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (1 : ℝ) - 1) * α / (2 * (1 : ℝ) * (l : ℝ)) =
        1 - ((l : ℝ) - 1) * α := by
      field_simp; ring
    rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hsimp]
    nlinarith
  · have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have h4l_pos : (0 : ℝ) < 4 * (l : ℝ) - 1 := by linarith
    let r := (l : ℝ) / (4 * (l : ℝ) - 1)
    by_cases hαr : α ≤ r
    · refine (min_le_right _ _).trans ?_
      have hr_le : eta k r l ≤ approxRatio k := eta_at_ridge_le_approxRatio hk2 hl
      have h0_le : eta k 0 l ≤ approxRatio k := by
        have h1 : eta k ((1 : ℕ) / (4 * (1 : ℕ) - 1 : ℝ)) 1 ≤ approxRatio k :=
          eta_at_ridge_le_approxRatio hk2 le_rfl
        have h2 : eta k 0 l ≤ eta k ((1 : ℕ) / (4 * (1 : ℕ) - 1 : ℝ)) 1 := by
          have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have hdiff : eta k ((1 : ℕ) / (4 * (1 : ℕ) - 1 : ℝ)) 1 - eta k 0 l =
              ((k : ℝ) - 1) / (3 * (k : ℝ)) := by
            unfold eta; push_cast; field_simp; ring
          have hnn : 0 ≤ ((k : ℝ) - 1) / (3 * (k : ℝ)) := by
            have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            exact div_nonneg (by linarith) (by linarith)
          linarith
        exact h2.trans h1
      -- `eta k α l` is affine in `α` on `[0, r]`.
      have haff : eta k α l = (1 - α / r) * eta k 0 l + (α / r) * eta k r l := by
        have hr_ne : r ≠ 0 := div_ne_zero (by linarith) (ne_of_gt h4l_pos)
        unfold eta
        have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have hl0 : (l : ℝ) ≠ 0 := by linarith
        dsimp only [r]
        set d := 4 * (l : ℝ) - 1 with hd_eq
        have hd : d ≠ 0 := ne_of_gt h4l_pos
        field_simp
        rw [hd_eq]
        ring
      have hr_pos : 0 < r := div_pos (by linarith) h4l_pos
      have ht0 : 0 ≤ α / r := div_nonneg hα0 hr_pos.le
      have ht1 : α / r ≤ 1 := (div_le_one hr_pos).mpr hαr
      nlinarith
    · refine (min_le_left _ _).trans ?_
      have hge : r ≤ α := le_of_not_ge hαr
      have hcoeff_nn : 0 ≤ (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) /
          (2 * (k : ℝ) * (l : ℝ)) := by
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hnum : 0 ≤ 2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1 := by nlinarith
        positivity
      have hτ_dec : tau k α l ≤ tau k r l := by
        unfold tau
        have h1 : (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) * r / (2 * (k : ℝ) * (l : ℝ)) ≤
            (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) * α / (2 * (k : ℝ) * (l : ℝ)) := by
          have : ∀ x : ℝ, (2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) * x /
              (2 * (k : ℝ) * (l : ℝ)) =
              ((2 * (l : ℝ) ^ 2 - 2 * (l : ℝ) + (k : ℝ) - 1) / (2 * (k : ℝ) * (l : ℝ))) * x :=
            fun x => by ring
          rw [this r, this α]
          exact mul_le_mul_of_nonneg_left hge hcoeff_nn
        linarith
      rw [tau_eq_eta_at_ridge hk hl] at hτ_dec
      exact hτ_dec.trans (eta_at_ridge_le_approxRatio hk2 hl)

/-- Exact closed form of the Lemma 7 supremum: `optRatioSup k = approxRatio k` for all `k ≥ 1`. -/
theorem optRatioSup_eq_approxRatio {k : ℕ} (hk : 1 ≤ k) : optRatioSup k = approxRatio k := by
  unfold optRatioSup
  have hmem : approxRatio k ∈
      { r : ℝ | ∃ l : ℕ, 1 ≤ l ∧ ∃ α ∈ Set.Icc (0 : ℝ) 1, r = min (tau k α l) (eta k α l) } := by
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, le_rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [approxRatio_one]
      unfold tau eta
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hlt1 : 1 ≤ lTilde k := one_le_lTilde hk2
      have hlt1' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hlt1
      let r := (lTilde k : ℝ) / (4 * (lTilde k : ℝ) - 1)
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hr1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨lTilde k, hlt1, r, ⟨hr0, hr1⟩, ?_⟩
      rw [tau_eq_eta_at_ridge hk hlt1, min_self, eta_at_ridge_eq hk hlt1, approxRatio]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨approxRatio k, hmem⟩ ?_
    rintro r ⟨l, hl, α, ⟨hα0, _⟩, rfl⟩
    exact min_tau_eta_le_approxRatio hk hl hα0
  · refine le_csSup ?_ hmem
    refine ⟨approxRatio k, ?_⟩
    rintro r ⟨l, hl, α, ⟨hα0, _⟩, rfl⟩
    exact min_tau_eta_le_approxRatio hk hl hα0

/-! ### Rearrangement bound and exact Lagrangian convex combination -/

/-- Elementary rearrangement inequality (no sorting required): for any integer `l ≥ 1`, any `t ≥ 1`,
and any nonnegative `α : ℕ → ℝ` bounded above by `M` on `Icc 1 t`,
`∑_{i=1}^t i α_i ≥ l (∑_{i=1}^t α_i) - ((l - 1) l / 2) M`. -/
theorem rearrangement_lower_bound {t l : ℕ} (hl : 1 ≤ l) {α : ℕ → ℝ} {M : ℝ}
    (hnn : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) (hle : ∀ i ∈ Finset.Icc 1 t, α i ≤ M)
    (hM_nn : 0 ≤ M) :
    (l : ℝ) * (∑ i ∈ Finset.Icc 1 t, α i) - (((l : ℝ) - 1) * (l : ℝ) / 2) * M ≤
      ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i := by
  let N := max t l
  let β : ℕ → ℝ := fun i => if i ≤ t then α i else 0
  have hβ_nn : ∀ i ∈ Finset.Icc 1 N, 0 ≤ β i := by
    intro i hi; rw [Finset.mem_Icc] at hi; dsimp only [β]
    split_ifs with h
    · exact hnn i (Finset.mem_Icc.mpr ⟨hi.1, h⟩)
    · exact le_rfl
  have hβ_le : ∀ i ∈ Finset.Icc 1 N, β i ≤ M := by
    intro i hi; rw [Finset.mem_Icc] at hi; dsimp only [β]
    split_ifs with h
    · exact hle i (Finset.mem_Icc.mpr ⟨hi.1, h⟩)
    · exact hM_nn
  have hsum_β : ∑ i ∈ Finset.Icc 1 N, β i = ∑ i ∈ Finset.Icc 1 t, α i := by
    have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (le_max_left t l)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi; simp [β, hi.2]
    · intro i hi hni
      rw [Finset.mem_Icc] at hi hni
      have hgt : ¬ i ≤ t := fun h => hni ⟨hi.1, h⟩
      simp [β, hgt]
  have hsum_iβ : ∑ i ∈ Finset.Icc 1 N, (i : ℝ) * β i = ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i := by
    have hsub : Finset.Icc 1 t ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (le_max_left t l)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Icc] at hi; simp [β, hi.2]
    · intro i hi hni
      rw [Finset.mem_Icc] at hi hni
      have hgt : ¬ i ≤ t := fun h => hni ⟨hi.1, h⟩
      simp [β, hgt]
  rw [← hsum_β, ← hsum_iβ]
  -- Split `Icc 1 N` into `Icc 1 (l - 1)` and `Icc l N`.
  have hdisj : Disjoint (Finset.Icc 1 (l - 1)) (Finset.Icc l N) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 (l - 1) ∪ Finset.Icc l N = Finset.Icc 1 N := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have htri : ∑ i ∈ Finset.Icc 1 (l - 1), ((l : ℝ) - (i : ℝ)) =
      ((l : ℝ) - 1) * (l : ℝ) / 2 := by
    clear hβ_nn hβ_le hsum_β hsum_iβ hdisj hunion β N
    induction l with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ n =>
        have hih := ih (by omega)
        have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        change ∑ i ∈ Finset.Icc 1 (n + 1), (((n + 2 : ℕ) : ℝ) - (i : ℝ)) = _
        rw [hs, Finset.sum_insert (by simp)]
        have hcongr : ∑ i ∈ Finset.Icc 1 n, (((n + 2 : ℕ) : ℝ) - (i : ℝ)) =
            (∑ i ∈ Finset.Icc 1 n, (((n + 1 : ℕ) : ℝ) - (i : ℝ))) +
              ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by push_cast; ring
        simp only [Nat.add_sub_cancel] at hih
        rw [hcongr, hih, Finset.sum_const, Nat.card_Icc]
        simp only [nsmul_eq_mul, mul_one]
        have hsub : n + 1 - 1 = n := by omega
        rw [hsub]
        push_cast
        ring
  have hpart1 : 0 ≤ ∑ i ∈ Finset.Icc 1 (l - 1), ((l : ℝ) - (i : ℝ)) * (M - β i) := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hli : (0 : ℝ) ≤ (l : ℝ) - (i : ℝ) := by
      have : (i : ℝ) ≤ (l : ℝ) := by exact_mod_cast (by omega : i ≤ l)
      linarith
    have hMb : 0 ≤ M - β i := sub_nonneg.mpr (hβ_le i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩))
    exact mul_nonneg hli hMb
  have hpart2 : 0 ≤ ∑ i ∈ Finset.Icc l N, ((i : ℝ) - (l : ℝ)) * β i := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hil : (0 : ℝ) ≤ (i : ℝ) - (l : ℝ) := by
      have : (l : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
      linarith
    exact mul_nonneg hil (hβ_nn i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩))
  have hid1 : ∑ i ∈ Finset.Icc 1 (l - 1), ((l : ℝ) - (i : ℝ)) * (M - β i) =
      (((l : ℝ) - 1) * (l : ℝ) / 2) * M +
        ∑ i ∈ Finset.Icc 1 (l - 1), ((i : ℝ) - (l : ℝ)) * β i := by
    have h1 : ∀ i ∈ Finset.Icc 1 (l - 1),
        ((l : ℝ) - (i : ℝ)) * (M - β i) =
          ((l : ℝ) - (i : ℝ)) * M + ((i : ℝ) - (l : ℝ)) * β i := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, htri]
  have hid2 : (∑ i ∈ Finset.Icc 1 (l - 1), ((i : ℝ) - (l : ℝ)) * β i) +
      (∑ i ∈ Finset.Icc l N, ((i : ℝ) - (l : ℝ)) * β i) =
      (∑ i ∈ Finset.Icc 1 N, (i : ℝ) * β i) - (l : ℝ) * (∑ i ∈ Finset.Icc 1 N, β i) := by
    rw [← Finset.sum_union hdisj, hunion]
    have h1 : ∀ i ∈ Finset.Icc 1 N,
        ((i : ℝ) - (l : ℝ)) * β i = (i : ℝ) * β i - (l : ℝ) * β i := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Exact Lagrangian multiplier `λ(k) ∈ (0, 1)` for `k ≥ 2`:
`λ(k) = 2 (2k l̃ - l̃² - l̃ - k + 1) / ((k - 1) (4 l̃ - 1))`. -/
noncomputable def lagrangeLambda (k : ℕ) : ℝ :=
  let l := (lTilde k : ℝ)
  2 * (2 * (k : ℝ) * l - l ^ 2 - l - (k : ℝ) + 1) / (((k : ℝ) - 1) * (4 * l - 1))

/-- For `k ≥ 2`, `0 ≤ lagrangeLambda k ≤ 1`. -/
theorem lagrangeLambda_mem_Icc {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ lagrangeLambda k ∧ lagrangeLambda k ≤ 1 := by
  have hl1 : 1 ≤ lTilde k := one_le_lTilde hk
  have hl1' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hl1
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < ((k : ℝ) - 1) * (4 * (lTilde k : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  have hlo := lTilde_lower_quad hk
  have hnum_nn : 0 ≤ 2 * (2 * (k : ℝ) * (lTilde k : ℝ) - (lTilde k : ℝ) ^ 2 -
      (lTilde k : ℝ) - (k : ℝ) + 1) := by
    -- `(k - 1)(2l - 1) - l(l - 1) ≥ (2l² - 3l + 1)(2l - 1) - l(l - 1) = (l - 1)(4l² - 5l + 1) ≥ 0`.
    have h1 : 2 * (k : ℝ) * (lTilde k : ℝ) - (lTilde k : ℝ) ^ 2 - (lTilde k : ℝ) - (k : ℝ) + 1 =
        ((k : ℝ) - 1) * (2 * (lTilde k : ℝ) - 1) - (lTilde k : ℝ) * ((lTilde k : ℝ) - 1) := by ring
    have h2 : (2 * (lTilde k : ℝ) ^ 2 - 3 * (lTilde k : ℝ) + 1) * (2 * (lTilde k : ℝ) - 1) -
        (lTilde k : ℝ) * ((lTilde k : ℝ) - 1) =
        ((lTilde k : ℝ) - 1) * (4 * (lTilde k : ℝ) ^ 2 - 5 * (lTilde k : ℝ) + 1) := by ring
    have h3 : 0 ≤ ((lTilde k : ℝ) - 1) * (4 * (lTilde k : ℝ) ^ 2 - 5 * (lTilde k : ℝ) + 1) := by
      have : 4 * (lTilde k : ℝ) ^ 2 - 5 * (lTilde k : ℝ) + 1 =
          ((lTilde k : ℝ) - 1) * (4 * (lTilde k : ℝ) - 1) := by ring
      rw [this]
      exact mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hnum_le : 2 * (2 * (k : ℝ) * (lTilde k : ℝ) - (lTilde k : ℝ) ^ 2 -
      (lTilde k : ℝ) - (k : ℝ) + 1) ≤ ((k : ℝ) - 1) * (4 * (lTilde k : ℝ) - 1) := by
    nlinarith
  unfold lagrangeLambda
  exact ⟨div_nonneg hnum_nn hden.le, (div_le_one hden).mpr hnum_le⟩

/-- **Exact Lagrangian bound**: for `k ≥ 2` and ANY nonnegative sequence `α` on `Icc 1 t` (`t ≥ 1`),
`λ(k) f(α⃗) + (1 - λ(k)) g(α⃗) ≤ approxRatio k`! -/
theorem lagrange_fObj_gObj_le_approxRatio {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {α : ℕ → ℝ} (hnn : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) :
    lagrangeLambda k * fObj k t α ht + (1 - lagrangeLambda k) * gObj k t α ht ≤
      approxRatio k := by
  have hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  set l := lTilde k
  have hl1 : 1 ≤ l := one_le_lTilde hk
  have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set M := (Finset.Icc 1 t).sup' hne α
  set S := ∑ i ∈ Finset.Icc 1 t, α i
  set W := ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i
  have hM_nn : 0 ≤ M := le_trans (hnn 1 (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
    (Finset.le_sup' α (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩))
  have hle_M : ∀ i ∈ Finset.Icc 1 t, α i ≤ M := fun i hi => Finset.le_sup' α hi
  -- Rearrangement lower bounds at `l` and `l + 1`.
  have hr1 : (l : ℝ) * S - (((l : ℝ) - 1) * (l : ℝ) / 2) * M ≤ W :=
    rearrangement_lower_bound hl1 hnn hle_M hM_nn
  have hr2 : ((l + 1 : ℕ) : ℝ) * S - ((((l + 1 : ℕ) : ℝ) - 1) * ((l + 1 : ℕ) : ℝ) / 2) * M ≤ W :=
    rearrangement_lower_bound (by omega) hnn hle_M hM_nn
  push_cast at hr2
  -- Convex combination weight `p = (k - 2 - 2l² + 3l) / (4l - 1) ∈ [0, 1]`.
  let p : ℝ := ((k : ℝ) - 2 - 2 * (l : ℝ) ^ 2 + 3 * (l : ℝ)) / (4 * (l : ℝ) - 1)
  have h4l : (0 : ℝ) < 4 * (l : ℝ) - 1 := by linarith
  have hp0 : 0 ≤ p := div_nonneg (by linarith [lTilde_lower_quad hk]) h4l.le
  have hp1 : p ≤ 1 := (div_le_one h4l).mpr (by linarith [lTilde_upper_quad (by omega : 1 ≤ k)])
  have hcomb : 0 ≤ (1 - p) * (W - (l : ℝ) * S + (((l : ℝ) - 1) * (l : ℝ) / 2) * M) +
      p * (W - ((l : ℝ) + 1) * S + ((l : ℝ) * ((l : ℝ) + 1) / 2) * M) := by
    have hA : 0 ≤ W - (l : ℝ) * S + (((l : ℝ) - 1) * (l : ℝ) / 2) * M := by linarith
    have hB : 0 ≤ W - ((l : ℝ) + 1) * S + ((l : ℝ) * ((l : ℝ) + 1) / 2) * M := by linarith
    nlinarith
  -- Exact polynomial identity tying `approxRatio k - (λ f + (1 - λ) g)` to `(2 / k) * hcomb`.
  have hid : approxRatio k - (lagrangeLambda k * fObj k t α ht +
      (1 - lagrangeLambda k) * gObj k t α ht) =
      (2 / (k : ℝ)) * ((1 - p) * (W - (l : ℝ) * S + (((l : ℝ) - 1) * (l : ℝ) / 2) * M) +
        p * (W - ((l : ℝ) + 1) * S + ((l : ℝ) * ((l : ℝ) + 1) / 2) * M)) := by
    unfold approxRatio lagrangeLambda fObj gObj
    dsimp only [p, l, M, S, W]
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    set km1 := (k : ℝ) - 1 with hkm1_eq
    set d := 4 * (lTilde k : ℝ) - 1 with hd_eq
    have hkm1 : km1 ≠ 0 := by linarith
    have hd : d ≠ 0 := ne_of_gt h4l
    field_simp
    rw [hkm1_eq, hd_eq]
    ring
  have h2k_nn : 0 ≤ 2 / (k : ℝ) := by positivity
  linarith [mul_nonneg h2k_nn hcomb]

/-- **Equation**: for all `k ≥ 1`, the supremum of `min (f(α⃗), g(α⃗))` over
all finite-support nonnegative parameter sequences with `∑ α_i ≤ 1` equals `optRatioSup k`. -/
theorem sSup_min_fObj_gObj_eq_optRatioSup {k : ℕ} (hk : 1 ≤ k) :
    sSup { r : ℝ | ∃ (t : ℕ) (ht : 1 ≤ t) (α : ℕ → ℝ),
      (∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) ∧ (∑ i ∈ Finset.Icc 1 t, α i) ≤ 1 ∧
      r = min (fObj k t α ht) (gObj k t α ht) } = optRatioSup k := by
  rw [optRatioSup_eq_approxRatio hk]
  -- Every `(l ≥ 1, α ∈ [0, 1])` realizes `min (tau k α l) (eta k α l)` via `α_i = α / l`.
  have hrealize : ∀ (l : ℕ) (hl : 1 ≤ l) (a : ℝ), 0 ≤ a → a ≤ 1 →
      min (tau k a l) (eta k a l) ∈
        { r : ℝ | ∃ (t : ℕ) (ht : 1 ≤ t) (α : ℕ → ℝ),
          (∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) ∧ (∑ i ∈ Finset.Icc 1 t, α i) ≤ 1 ∧
          r = min (fObj k t α ht) (gObj k t α ht) } := by
    intro l hl a ha0 ha1
    refine ⟨l, hl, fun _ => a / (l : ℝ), fun _ _ => div_nonneg ha0 (by positivity), ?_, ?_⟩
    · rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 1 = l by omega, nsmul_eq_mul]
      have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      rw [mul_div_cancel₀ _ hl0]
      exact ha1
    · have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hne : (Finset.Icc 1 l).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl⟩⟩
      have hsup : (Finset.Icc 1 l).sup' hne (fun _ => a / (l : ℝ)) = a / (l : ℝ) := by
        apply le_antisymm
        · exact Finset.sup'_le hne _ fun _ _ => le_rfl
        · exact Finset.le_sup' (fun _ => a / (l : ℝ)) (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩)
      have hS : ∑ _i ∈ Finset.Icc 1 l, (a / (l : ℝ)) = a := by
        rw [Finset.sum_const, Nat.card_Icc, show l + 1 - 1 = l by omega, nsmul_eq_mul,
          mul_div_cancel₀ _ hl0]
      have hW : ∑ i ∈ Finset.Icc 1 l, (i : ℝ) * (a / (l : ℝ)) = ((l : ℝ) + 1) * a / 2 := by
        rw [← Finset.sum_mul]
        have hsum_i : ∑ i ∈ Finset.Icc 1 l, (i : ℝ) = (l : ℝ) * ((l : ℝ) + 1) / 2 := by
          clear hne hsup hS hl0
          induction l with
          | zero => omega
          | succ n ih =>
            cases n with
            | zero => simp
            | succ m =>
              have hs : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hs, Finset.sum_insert (by simp), ih (by omega)]
              push_cast; ring
        rw [hsum_i]; field_simp
      have hf : fObj k l (fun _ => a / (l : ℝ)) hl = tau k a l := by
        unfold fObj tau; dsimp only; rw [hsup, hS, hW]; field_simp; ring
      have hg : gObj k l (fun _ => a / (l : ℝ)) hl = eta k a l := by
        unfold gObj eta; dsimp only; rw [hsup, hS, hW]; field_simp; ring
      rw [hf, hg]
  have hmem : approxRatio k ∈
      { r : ℝ | ∃ (t : ℕ) (ht : 1 ≤ t) (α : ℕ → ℝ),
        (∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) ∧ (∑ i ∈ Finset.Icc 1 t, α i) ≤ 1 ∧
        r = min (fObj k t α ht) (gObj k t α ht) } := by
    by_cases hk1 : k = 1
    · subst hk1
      have h := hrealize 1 le_rfl 0 le_rfl zero_le_one
      have heq : min (tau 1 0 1) (eta 1 0 1) = approxRatio 1 := by
        rw [approxRatio_one]; unfold tau eta; norm_num
      rwa [heq] at h
    · have hk2 : 2 ≤ k := by omega
      have hlt1 : 1 ≤ lTilde k := one_le_lTilde hk2
      have hlt1' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hlt1
      let r := (lTilde k : ℝ) / (4 * (lTilde k : ℝ) - 1)
      have h := hrealize (lTilde k) hlt1 r (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
      have heq : min (tau k r (lTilde k)) (eta k r (lTilde k)) = approxRatio k := by
        rw [tau_eq_eta_at_ridge hk hlt1, min_self, eta_at_ridge_eq hk hlt1, approxRatio]
      rwa [heq] at h
  have hub : ∀ r ∈ { r : ℝ | ∃ (t : ℕ) (ht : 1 ≤ t) (α : ℕ → ℝ),
      (∀ i ∈ Finset.Icc 1 t, 0 ≤ α i) ∧ (∑ i ∈ Finset.Icc 1 t, α i) ≤ 1 ∧
      r = min (fObj k t α ht) (gObj k t α ht) }, r ≤ approxRatio k := by
    rintro r ⟨t, ht, α, hnn, _, rfl⟩
    by_cases hk1 : k = 1
    · subst hk1
      rw [approxRatio_one]
      refine (min_le_left _ _).trans ?_
      unfold fObj
      simp only [Nat.cast_one]
      have hle : ∑ i ∈ Finset.Icc 1 t, α i ≤ ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_Icc] at hi
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi.1
        nlinarith [hnn i (Finset.mem_Icc.mpr hi)]
      linarith
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨hlam0, hlam1⟩ := lagrangeLambda_mem_Icc hk2
      have hmin : min (fObj k t α ht) (gObj k t α ht) ≤
          lagrangeLambda k * fObj k t α ht + (1 - lagrangeLambda k) * gObj k t α ht := by
        have h1 : min (fObj k t α ht) (gObj k t α ht) ≤ fObj k t α ht := min_le_left _ _
        have h2 : min (fObj k t α ht) (gObj k t α ht) ≤ gObj k t α ht := min_le_right _ _
        nlinarith
      exact hmin.trans (lagrange_fObj_gObj_le_approxRatio hk2 ht hnn)
  exact le_antisymm (csSup_le ⟨approxRatio k, hmem⟩ hub) (le_csSup ⟨approxRatio k, hub⟩ hmem)

/-! ### Core CARP upper bound uniting Lemmas 1–6 and the Lagrangian combination -/

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-- Core theorem: for any unit-demand CARP instance `I`, the combined RPP + JITP expression
`(2 / k) δ(E*) + ((k - 1) / k) min (MST + OPT / 2, OPT + 2 MST - 2 c(E*))` is at most
`approxRatio k * OPT`. -/
theorem jitp_min_bound_le_approxRatio (hu : I.IsUnitDemand) :
    (2 / (I.capacity : ℝ)) * I.delta I.customers +
      (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
        min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
          (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) ≤
      approxRatio I.capacity * I.optCARPCost := by
  by_cases hk1 : I.capacity = 1
  · rw [hk1, approxRatio_one, one_mul]
    simp only [Nat.cast_one, sub_self, zero_div, zero_mul, add_zero]
    have h2 := I.two_div_capacity_mul_delta_le_opt hu
    simpa [hk1] using h2
  · have hk2 : 2 ≤ I.capacity := by have := I.capacity_pos; omega
    have hk_pos : (0 : ℝ) < (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
    have hk_sub_nn : 0 ≤ ((I.capacity : ℝ) - 1) / (I.capacity : ℝ) := by
      have : (2 : ℝ) ≤ (I.capacity : ℝ) := by exact_mod_cast hk2
      exact div_nonneg (by linarith) hk_pos.le
    obtain ⟨seqs, hsol, hopt⟩ := I.exists_optimal_canonical_solution
    have hδ_sum := I.delta_eq_sum_canonical hsol
    have hcust_sum := I.customersCost_eq_sum_canonical hsol
    have hmst_sum := I.mstCost_le_sum_mstTourCost hsol
    have hopt_sum : I.optCARPCost = (seqs.map fun s => walkCost I.cost (tourOfPairs s)).sum := by
      rw [← hopt, I.solCost_eq_sum, List.map_map]
      rfl
    -- Step 1: Bound the global `min` via the Lagrangian combination `λ A + (1 - λ) B`.
    let lam := lagrangeLambda I.capacity
    obtain ⟨hlam0, hlam1⟩ := lagrangeLambda_mem_Icc hk2
    let A := (2 / (I.capacity : ℝ)) * I.delta I.customers +
      (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) * (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
    let B := (2 / (I.capacity : ℝ)) * I.delta I.customers +
      (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
        (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers)
    have hlhs_le : (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) ≤
        lam * A + (1 - lam) * B := by
      have h1 : (2 / (I.capacity : ℝ)) * I.delta I.customers +
          (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
            min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
              (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) ≤ A := by
        have := mul_le_mul_of_nonneg_left
          (min_le_left (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers)) hk_sub_nn
        dsimp only [A]; linarith
      have h2 : (2 / (I.capacity : ℝ)) * I.delta I.customers +
          (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
            min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
              (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) ≤ B := by
        have := mul_le_mul_of_nonneg_left
          (min_le_right (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers)) hk_sub_nn
        dsimp only [B]; linarith
      nlinarith
    -- Step 2: Decompose `A` and `B` across tours `s ∈ seqs` using Lemma 5.
    let A_s (s : List (V × V)) : ℝ :=
      (2 / (I.capacity : ℝ)) * I.delta (tourEdgeSet s) +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          (I.mstTourCost s + (1 / 2 : ℝ) * walkCost I.cost (tourOfPairs s))
    let B_s (s : List (V × V)) : ℝ :=
      (2 / (I.capacity : ℝ)) * I.delta (tourEdgeSet s) +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          (walkCost I.cost (tourOfPairs s) + 2 * I.mstTourCost s -
            2 * I.customersCost (tourEdgeSet s))
    have hsum_linear : ∀ (L : List (List (V × V))) (f₁ f₂ : List (V × V) → ℝ) (c₁ c₂ : ℝ),
        (L.map fun s => c₁ * f₁ s + c₂ * f₂ s).sum =
          c₁ * (L.map f₁).sum + c₂ * (L.map f₂).sum := by
      intro L f₁ f₂ c₁ c₂
      induction L with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]; ring
    have hA_le : A ≤ (seqs.map A_s).sum := by
      have heq : (seqs.map A_s).sum =
          (2 / (I.capacity : ℝ)) * (seqs.map fun s => I.delta (tourEdgeSet s)).sum +
            (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
              ((seqs.map I.mstTourCost).sum +
                (1 / 2 : ℝ) * (seqs.map fun s => walkCost I.cost (tourOfPairs s)).sum) := by
        have h1 : ∀ L : List (List (V × V)), (L.map A_s).sum =
            (2 / (I.capacity : ℝ)) * (L.map fun s => I.delta (tourEdgeSet s)).sum +
              (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
                ((L.map I.mstTourCost).sum +
                  (1 / 2 : ℝ) * (L.map fun s => walkCost I.cost (tourOfPairs s)).sum) := by
          intro L; induction L with
          | nil => simp
          | cons s rest ih => simp only [List.map_cons, List.sum_cons, ih, A_s]; ring
        exact h1 seqs
      rw [heq, ← hδ_sum, ← hopt_sum]
      dsimp only [A]
      nlinarith
    have hB_le : B ≤ (seqs.map B_s).sum := by
      have heq : (seqs.map B_s).sum =
          (2 / (I.capacity : ℝ)) * (seqs.map fun s => I.delta (tourEdgeSet s)).sum +
            (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
              ((seqs.map fun s => walkCost I.cost (tourOfPairs s)).sum +
                2 * (seqs.map I.mstTourCost).sum -
                2 * (seqs.map fun s => I.customersCost (tourEdgeSet s)).sum) := by
        have h1 : ∀ L : List (List (V × V)), (L.map B_s).sum =
            (2 / (I.capacity : ℝ)) * (L.map fun s => I.delta (tourEdgeSet s)).sum +
              (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
                ((L.map fun s => walkCost I.cost (tourOfPairs s)).sum +
                  2 * (L.map I.mstTourCost).sum -
                  2 * (L.map fun s => I.customersCost (tourEdgeSet s)).sum) := by
          intro L; induction L with
          | nil => simp
          | cons s rest ih => simp only [List.map_cons, List.sum_cons, ih, B_s]; ring
        exact h1 seqs
      rw [heq, ← hδ_sum, ← hopt_sum, ← hcust_sum]
      dsimp only [B]
      nlinarith
    -- Step 3: Bound `lam * A_s s + (1 - lam) * B_s s ≤ approxRatio k * c(s)` for each `s ∈ seqs`.
    have hper_tour : ∀ s ∈ seqs,
        lam * A_s s + (1 - lam) * B_s s ≤
          approxRatio I.capacity * walkCost I.cost (tourOfPairs s) := by
      intro s hs
      have hcan : I.IsCanonicalTour s := (hsol.all_canonical s hs).2
      have hlen : s.length ≤ I.capacity := by
        have hcap := hsol.isValid.capacity_bound (tourOfPairs s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
        rw [I.tourCustomers_tourOfPairs hcan] at hcap
        have hsum_dem : ∑ e ∈ tourEdgeSet s, I.demand e = (tourEdgeSet s).card := by
          have h1 : ∀ e ∈ tourEdgeSet s, I.demand e = 1 := fun e he => by
            apply hu.demand_eq_one
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            exact hcan.mem_customers p hp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hcard : (tourEdgeSet s).card = s.length :=
          card_tourEdgeSet_of_nodup hcan.nodup_edges
        omega
      have hparams := I.exists_tour_params hcan hlen
      set t := tourParamCount s
      have ht : 1 ≤ t := one_le_tourParamCount s
      have hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
      set α := I.tourAlpha s
      set α_tot := ∑ i ∈ Finset.Icc 1 t, α i
      set M := (Finset.Icc 1 t).sup' hne α
      set cT := walkCost I.cost (tourOfPairs s)
      have hcT_nn : 0 ≤ cT := walkCost_nonneg I.cost_nonneg _
      have hα_nn : ∀ i ∈ Finset.Icc 1 t, 0 ≤ α i := fun i _ => (hparams.2.1 i).1
      have hcust_eq : I.customersCost (tourEdgeSet s) = (1 - α_tot) * cT := hparams.2.2.2.1
      have hδ_le : I.delta (tourEdgeSet s) ≤
          ((I.capacity : ℝ) / 2 + α_tot - ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) * cT :=
        hparams.2.2.2.2.2
      have hmst_le : I.mstTourCost s ≤ (1 - (1 / 2 : ℝ) * M) * cT := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne α
        have hm := hparams.2.2.2.2.1 i₀
        dsimp only [M]
        rw [hi₀]
        exact hm
      have hAs_le : A_s s ≤ fObj I.capacity t α ht * cT := by
        have hid : fObj I.capacity t α ht * cT =
            (2 / (I.capacity : ℝ)) *
              (((I.capacity : ℝ) / 2 + α_tot - ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) * cT) +
            (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
              ((1 - (1 / 2 : ℝ) * M) * cT + (1 / 2 : ℝ) * cT) := by
          unfold fObj; dsimp only [α_tot, M]
          have hk0 : (I.capacity : ℝ) ≠ 0 := ne_of_gt hk_pos
          field_simp; ring
        rw [hid]
        dsimp only [A_s, cT]
        have h2k : (0 : ℝ) ≤ 2 / (I.capacity : ℝ) := by positivity
        nlinarith
      have hBs_le : B_s s ≤ gObj I.capacity t α ht * cT := by
        have hid : gObj I.capacity t α ht * cT =
            (2 / (I.capacity : ℝ)) *
              (((I.capacity : ℝ) / 2 + α_tot - ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * α i) * cT) +
            (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
              (cT + 2 * ((1 - (1 / 2 : ℝ) * M) * cT) - 2 * ((1 - α_tot) * cT)) := by
          unfold gObj; dsimp only [α_tot, M]
          have hk0 : (I.capacity : ℝ) ≠ 0 := ne_of_gt hk_pos
          field_simp; ring
        rw [hid]
        dsimp only [B_s, cT]
        rw [hcust_eq]
        have h2k : (0 : ℝ) ≤ 2 / (I.capacity : ℝ) := by positivity
        nlinarith
      have hlag := lagrange_fObj_gObj_le_approxRatio hk2 ht hα_nn
      have hlag_mul : (lam * fObj I.capacity t α ht + (1 - lam) * gObj I.capacity t α ht) * cT ≤
          approxRatio I.capacity * cT := mul_le_mul_of_nonneg_right hlag hcT_nn
      nlinarith
    -- Step 4: Sum over `s ∈ seqs`.
    have hsum_tours : (seqs.map fun s => lam * A_s s + (1 - lam) * B_s s).sum ≤
        approxRatio I.capacity * (seqs.map fun s => walkCost I.cost (tourOfPairs s)).sum := by
      have haux : ∀ L : List (List (V × V)), (∀ s ∈ L, s ∈ seqs) →
          (L.map fun s => lam * A_s s + (1 - lam) * B_s s).sum ≤
            approxRatio I.capacity * (L.map fun s => walkCost I.cost (tourOfPairs s)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons s rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_add]
          have hs := hper_tour s (hL s List.mem_cons_self)
          have hr := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
          linarith
      exact haux seqs fun _ h => h
    rw [hsum_linear seqs A_s B_s lam (1 - lam), ← hopt_sum] at hsum_tours
    nlinarith

/-! ### Lemma 7, Theorem 1, and Section 6 -/

/-- **Lemma 7 (`\label{opt}`, parametric)**: Algorithm 1 with any minimum-cost perfect matching
subroutines achieves ratio at most `optRatioSup k = sup_{l ≥ 1, α ∈ [0, 1]} min (τ(α, l), η(α, l))`.
-/
theorem solCost_carpAlgorithmWith_le_optRatioSup (hu : I.IsUnitDemand)
    {Mstar : List (Option V × Option V)} {M : List (V × V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar)
    (hM : IsMinPerfectMatchingOn I.costV I.allVertsV M) :
    I.solCost (I.carpAlgorithmWith Mstar M) ≤ optRatioSup I.capacity * I.optCARPCost := by
  rw [optRatioSup_eq_approxRatio I.capacity_pos]
  exact (I.solCost_carpAlgorithmWith_le hMstar hM).trans (I.jitp_min_bound_le_approxRatio hu)

/-- **Lemma 7**: Algorithm 1 achieves approximation ratio at most
`optRatioSup k = sup_{l ≥ 1, α ∈ [0, 1]} min (τ(α, l), η(α, l))`. -/
theorem solCost_carpAlgorithm_le_optRatioSup (hu : I.IsUnitDemand) :
    I.solCost I.carpAlgorithm ≤ optRatioSup I.capacity * I.optCARPCost := by
  rw [optRatioSup_eq_approxRatio I.capacity_pos]
  exact I.solCost_carpAlgorithm_le.trans (I.jitp_min_bound_le_approxRatio hu)

/-- **Theorem 1 (`\label{mainres}`, parametric)**: for any unit-demand CARP instance and any
minimum-cost perfect matching subroutines `M*` (on odd-degree vertices of `T*`) and `M` (on `G[V]`),
Algorithm 1 produces a valid CARP solution of cost at most `approxRatio k * OPT`, where
`approxRatio k = 5 / 2 - (2 l̃² + 10 l̃ + k - 4) / (2 k (4 l̃ - 1))` and
`l̃ = ⌈(√(8k - 7) - 1) / 4⌉`. -/
theorem carpAlgorithmWith_approx_ratio (hu : I.IsUnitDemand)
    {Mstar : List (Option V × Option V)} {M : List (V × V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar)
    (hM : IsMinPerfectMatchingOn I.costV I.allVertsV M) :
    I.IsValidCARPSolution (I.carpAlgorithmWith Mstar M) ∧
      I.solCost (I.carpAlgorithmWith Mstar M) ≤ approxRatio I.capacity * I.optCARPCost :=
  ⟨I.carpAlgorithmWith_isValid hu hMstar.endpoints_perm hM.endpoints_perm,
   (I.solCost_carpAlgorithmWith_le hMstar hM).trans (I.jitp_min_bound_le_approxRatio hu)⟩

/-- **Theorem 1**: for any unit-demand CARP instance, Algorithm 1 produces a
valid CARP solution of cost at most `approxRatio k * OPT`. -/
theorem carpAlgorithm_approx_ratio (hu : I.IsUnitDemand) :
    I.IsValidCARPSolution I.carpAlgorithm ∧
      I.solCost I.carpAlgorithm ≤ approxRatio I.capacity * I.optCARPCost :=
  ⟨I.carpAlgorithm_isValid hu,
   I.solCost_carpAlgorithm_le.trans (I.jitp_min_bound_le_approxRatio hu)⟩

/-- **Section 6 single-tour theorem (parametric)**: running JITP on the single RPP tour `H₁` alone
already achieves the full Theorem 1 approximation ratio `approxRatio k` (using Lemma 8). -/
theorem single_tour_H1With_approx_ratio (hu : I.IsUnitDemand)
    {Mstar : List (Option V × Option V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    I.IsValidCARPSolution (I.jitp (I.rppTourH1With Mstar)) ∧
      I.solCost (I.jitp (I.rppTourH1With Mstar)) ≤ approxRatio I.capacity * I.optCARPCost :=
  ⟨I.jitp_isValid hu (I.rppTourH1With_isRPPTour hMstar.endpoints_perm),
   (I.solCost_jitp_rppTourH1With_le hMstar).trans (I.jitp_min_bound_le_approxRatio hu)⟩

/-- **Section 6 single-tour theorem**: running JITP on `I.rppTourH1` alone produces a valid CARP
solution of cost at most `approxRatio k * OPT`. -/
theorem single_tour_H1_approx_ratio (hu : I.IsUnitDemand) :
    I.IsValidCARPSolution (I.jitp I.rppTourH1) ∧
      I.solCost (I.jitp I.rppTourH1) ≤ approxRatio I.capacity * I.optCARPCost :=
  ⟨I.jitp_isValid hu I.rppTourH1_isRPPTour,
   I.solCost_jitp_rppTourH1_le.trans (I.jitp_min_bound_le_approxRatio hu)⟩

end CARPInstance

/-! ### Improvement over Jansen's bound, `5/2 - Θ(1 / √k)` asymptotics, Table 1, and Remark 1 -/

/-- Strict improvement over Jansen's classic `5 / 2 - 3 / (2k)` ratio (`jansen1993bounds`) for
every vehicle capacity `k ≥ 2`. -/
theorem approxRatio_lt_jansen {k : ℕ} (hk : 2 ≤ k) :
    approxRatio k < 5 / 2 - 3 / (2 * (k : ℝ)) := by
  have hl1 : 1 ≤ lTilde k := one_le_lTilde hk
  have hl1' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hl1
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4l_pos : 0 < 4 * (lTilde k : ℝ) - 1 := by linarith
  have hden : 0 < 2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1) := by positivity
  unfold approxRatio
  have hdiff : (5 / 2 - 3 / (2 * (k : ℝ))) -
      (5 / 2 - (2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4) /
        (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1))) =
      (2 * (lTilde k : ℝ) ^ 2 - 2 * (lTilde k : ℝ) + (k : ℝ) - 1) /
        (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1)) := by
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    set d := 4 * (lTilde k : ℝ) - 1 with hd_eq
    have hd : d ≠ 0 := ne_of_gt h4l_pos
    field_simp
    rw [hd_eq]
    ring
  have hnum_pos : 0 < 2 * (lTilde k : ℝ) ^ 2 - 2 * (lTilde k : ℝ) + (k : ℝ) - 1 := by nlinarith
  have hpos := div_pos hnum_pos hden
  linarith

/-- Explicit two-sided `Θ(1 / √k)` bounds on `5 / 2 - approxRatio k` for all `k ≥ 3`. -/
theorem five_halves_sub_approxRatio_bounds {k : ℕ} (hk : 3 ≤ k) :
    (1 / 10 : ℝ) * (1 / Real.sqrt k) ≤ 5 / 2 - approxRatio k ∧
      5 / 2 - approxRatio k ≤ 14 * (1 / Real.sqrt k) := by
  have hk2 : 2 ≤ k := by omega
  have hl1 : 1 ≤ lTilde k := one_le_lTilde hk2
  have hl1' : (1 : ℝ) ≤ (lTilde k : ℝ) := by exact_mod_cast hl1
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsk1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have : Real.sqrt 1 ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
    simpa using this
  have hsk_sq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
  have h8k_lt : Real.sqrt (8 * (k : ℝ) - 7) < 3 * Real.sqrt (k : ℝ) := by
    have h1 : Real.sqrt (8 * (k : ℝ) - 7) < Real.sqrt (9 * (k : ℝ)) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have h9 : Real.sqrt 9 = (3 : ℝ) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h9] at h1
    exact h1
  have h8k_ge : Real.sqrt (k : ℝ) + 2 ≤ Real.sqrt (8 * (k : ℝ) - 7) := by
    have hsq : (Real.sqrt (k : ℝ) + 2) ^ 2 ≤ (Real.sqrt (8 * (k : ℝ) - 7)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have hsk_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith
      nlinarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hl_le : (lTilde k : ℝ) ≤ (Real.sqrt (8 * (k : ℝ) - 7) + 3) / 4 := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 by
      have : (1 : ℝ) ≤ Real.sqrt (8 * (k : ℝ) - 7) := by linarith
      linarith)
    change (lTilde k : ℝ) < (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 + 1 at hlt
    linarith
  have hl_ge : (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 ≤ (lTilde k : ℝ) := Nat.le_ceil _
  have h4l_upper : 4 * (lTilde k : ℝ) - 1 ≤ 5 * Real.sqrt (k : ℝ) := by linarith
  have h4l_lower : Real.sqrt (k : ℝ) ≤ 4 * (lTilde k : ℝ) - 1 := by linarith
  have h4l_pos : 0 < 4 * (lTilde k : ℝ) - 1 := by linarith
  have hsub : 5 / 2 - approxRatio k =
      (2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4) /
        (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1)) := by
    unfold approxRatio; ring
  rw [hsub]
  have hq_up := lTilde_upper_quad (by omega : 1 ≤ k)
  have hq_lo := lTilde_lower_quad hk2
  have hden_pos : 0 < 2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1) := by positivity
  constructor
  · have hnum : (k : ℝ) ≤ 2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4 := by
      linarith
    have h1 : (k : ℝ) / (2 * (k : ℝ) * (5 * Real.sqrt (k : ℝ))) ≤
        (2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4) /
          (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hm := mul_le_mul hnum h4l_upper h4l_pos.le (by linarith)
      have h2k : (0 : ℝ) < 2 * (k : ℝ) := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hm h2k.le
      linarith
    have h2 : (1 / 10 : ℝ) * (1 / Real.sqrt (k : ℝ)) =
        (k : ℝ) / (2 * (k : ℝ) * (5 * Real.sqrt (k : ℝ))) := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hsk0 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsk_pos
      field_simp; ring
    linarith
  · have hsk_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith
    have hnum : 2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4 ≤ 28 * (k : ℝ) := by
      linarith
    have h1 : (2 * (lTilde k : ℝ) ^ 2 + 10 * (lTilde k : ℝ) + (k : ℝ) - 4) /
          (2 * (k : ℝ) * (4 * (lTilde k : ℝ) - 1)) ≤
        (28 * (k : ℝ)) / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have hm := mul_le_mul hnum h4l_lower hsk_pos.le (by linarith)
      have h2k : (0 : ℝ) < 2 * (k : ℝ) := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hm h2k.le
      linarith
    have h2 : (28 * (k : ℝ)) / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) =
        14 * (1 / Real.sqrt (k : ℝ)) := by
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hsk0 : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsk_pos
      field_simp; ring
    linarith

/-- **Asymptotic improvement (`main.tex:140, 655`)**:
`5 / 2 - approxRatio k = Θ(1 / √k)` as `k → ∞`. -/
theorem five_halves_sub_approxRatio_isTheta :
    (fun k : ℕ => 5 / 2 - approxRatio k) =Θ[atTop] (fun k : ℕ => (1 : ℝ) / Real.sqrt (k : ℝ)) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨14, Filter.eventually_atTop.mpr ⟨3, fun k hk => ?_⟩⟩
    have hb := five_halves_sub_approxRatio_bounds hk
    have hsk_nn : 0 ≤ (1 : ℝ) / Real.sqrt (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hsk_nn]
    exact hb.2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨10, Filter.eventually_atTop.mpr ⟨3, fun k hk => ?_⟩⟩
    have hb := five_halves_sub_approxRatio_bounds hk
    have hsk_nn : 0 ≤ (1 : ℝ) / Real.sqrt (k : ℝ) := by positivity
    rw [Real.norm_of_nonneg hsk_nn, Real.norm_of_nonneg (by linarith)]
    linarith

/-- **Remark 1 (`main.tex:662-670`)**: in the CVRP special case (`α = 1`), the supremum
`sup_{l ≥ 1} τ(1, l)` equals `cvrpRatio k = (5k - 3) / (2k) - (2 l̂² - 2 l̂ + k - 1) / (2 k l̂)`
where `l̂ = ⌈(√(2k - 1) - 1) / 2⌉`, for all `k ≥ 2`. -/
theorem remark1_cvrp_ratio {k : ℕ} (hk : 2 ≤ k) :
    sSup { r : ℝ | ∃ l : ℕ, 1 ≤ l ∧ r = tau k 1 l } = cvrpRatio k := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlh1 : 1 ≤ lHat k := by
    unfold lHat
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hle : (Real.sqrt (2 * (k : ℝ) - 1) - 1) / 2 ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hsqrt : (1 : ℝ) < Real.sqrt (2 * (k : ℝ) - 1) := by
      have : Real.sqrt 1 < Real.sqrt (2 * (k : ℝ) - 1) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      simpa using this
    linarith
  have hdiff : ∀ j : ℕ, 1 ≤ j →
      tau k 1 j - tau k 1 (j + 1) =
        (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) - (k : ℝ) + 1) /
          (2 * (k : ℝ) * (j : ℝ) * ((j : ℝ) + 1)) := by
    intro j hj
    unfold tau
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hj0 : (j : ℝ) ≠ 0 := by linarith
    have hj10 : (j : ℝ) + 1 ≠ 0 := by linarith
    push_cast; field_simp; ring
  have hupper : (k : ℝ) - 1 ≤ 2 * (lHat k : ℝ) ^ 2 + 2 * (lHat k : ℝ) := by
    have hle : (Real.sqrt (2 * (k : ℝ) - 1) - 1) / 2 ≤ (lHat k : ℝ) := Nat.le_ceil _
    have hsq : (Real.sqrt (2 * (k : ℝ) - 1)) ^ 2 ≤ (2 * (lHat k : ℝ) + 1) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (k : ℝ) - 1)]) (by linarith)
    rw [Real.sq_sqrt (by linarith)] at hsq
    linarith
  have hinc : ∀ j : ℕ, 1 ≤ j → j < lHat k → tau k 1 j ≤ tau k 1 (j + 1) := by
    intro j hj1 hjlt
    have hlt : (j : ℝ) < (Real.sqrt (2 * (k : ℝ) - 1) - 1) / 2 := Nat.lt_ceil.mp hjlt
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hsq : (2 * (j : ℝ) + 1) ^ 2 < (Real.sqrt (2 * (k : ℝ) - 1)) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by linarith)] at hsq
    have hden : 0 < 2 * (k : ℝ) * (j : ℝ) * ((j : ℝ) + 1) := by positivity
    have hd := hdiff j hj1
    have hdiv : (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) - (k : ℝ) + 1) /
        (2 * (k : ℝ) * (j : ℝ) * ((j : ℝ) + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
    linarith
  have hdec : ∀ j : ℕ, lHat k ≤ j → tau k 1 (j + 1) ≤ tau k 1 j := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hlh1 hj
    have hj' : (lHat k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hl' : (1 : ℝ) ≤ (lHat k : ℝ) := by exact_mod_cast hlh1
    have hden : 0 < 2 * (k : ℝ) * (j : ℝ) * ((j : ℝ) + 1) := by
      have : (1 : ℝ) ≤ (j : ℝ) := by linarith
      positivity
    have hd := hdiff j hj1
    have hdiv : 0 ≤ (2 * (j : ℝ) ^ 2 + 2 * (j : ℝ) - (k : ℝ) + 1) /
        (2 * (k : ℝ) * (j : ℝ) * ((j : ℝ) + 1)) :=
      div_nonneg (by nlinarith) hden.le
    linarith
  have hle_all : ∀ l : ℕ, 1 ≤ l → tau k 1 l ≤ cvrpRatio k := by
    intro l hl
    unfold cvrpRatio
    by_cases hle : l ≤ lHat k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hstep : ∀ m : ℕ, l + m ≤ lHat k → tau k 1 l ≤ tau k 1 (l + m) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show l + (m + 1) = (l + m) + 1 by omega]
          exact (ih (by omega)).trans (hinc (l + m) (by omega) (by omega))
      have := hstep d (by omega)
      simpa [hd] using this
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show lHat k ≤ l by omega)
      rw [hd]; clear hle hd hl
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show lHat k + (d + 1) = (lHat k + d) + 1 by omega]
        exact (hdec (lHat k + d) (by omega)).trans ih
  have hmem : cvrpRatio k ∈ { r : ℝ | ∃ l : ℕ, 1 ≤ l ∧ r = tau k 1 l } :=
    ⟨lHat k, hlh1, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨cvrpRatio k, hmem⟩ ?_
    rintro r ⟨l, hl, rfl⟩; exact hle_all l hl
  · refine le_csSup ?_ hmem
    refine ⟨cvrpRatio k, ?_⟩
    rintro r ⟨l, hl, rfl⟩; exact hle_all l hl

/-! ### Exact Table 1 values (`main.tex:204-220`) -/

private theorem lTilde_eq_of_bounds {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hlo : (4 * (n : ℝ) - 3) ^ 2 < 8 * (k : ℝ) - 7)
    (hhi : 8 * (k : ℝ) - 7 ≤ (4 * (n : ℝ) + 1) ^ 2) :
    lTilde k = n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 4 * (n : ℝ) - 3 < Real.sqrt (8 * (k : ℝ) - 7) := by
    have : 4 * (n : ℝ) - 3 = Real.sqrt ((4 * (n : ℝ) - 3) ^ 2) :=
      (Real.sqrt_sq (by linarith)).symm
    rw [this]; exact Real.sqrt_lt_sqrt (by positivity) hlo
  have h2 : Real.sqrt (8 * (k : ℝ) - 7) ≤ 4 * (n : ℝ) + 1 := by
    have : 4 * (n : ℝ) + 1 = Real.sqrt ((4 * (n : ℝ) + 1) ^ 2) :=
      (Real.sqrt_sq (by linarith)).symm
    rw [this]; exact Real.sqrt_le_sqrt hhi
  unfold lTilde
  refine le_antisymm ?_ ?_
  · exact Nat.ceil_le.mpr (by linarith)
  · have hlt : ((n - 1 : ℕ) : ℝ) < (Real.sqrt (8 * (k : ℝ) - 7) - 1) / 4 := by
      rw [Nat.cast_sub hn, Nat.cast_one]; linarith
    have := Nat.lt_ceil.mpr hlt
    omega

/-- Exact value for `k = 2`: `approxRatio 2 = 5 / 3`. -/
theorem approxRatio_two : approxRatio 2 = 5 / 3 := by
  have hl : lTilde 2 = 1 := lTilde_eq_of_bounds (by omega) le_rfl (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 3`): `approxRatio 3 = 17 / 9 ≈ 1.889`. -/
theorem approxRatio_three : approxRatio 3 = 17 / 9 := by
  have hl : lTilde 3 = 1 := lTilde_eq_of_bounds (by omega) le_rfl (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 4`): `approxRatio 4 = 2`. -/
theorem approxRatio_four : approxRatio 4 = 2 := by
  have hl : lTilde 4 = 1 := lTilde_eq_of_bounds (by omega) le_rfl (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 5`): `approxRatio 5 = 73 / 35 ≈ 2.086`. -/
theorem approxRatio_five : approxRatio 5 = 73 / 35 := by
  have hl : lTilde 5 = 2 := lTilde_eq_of_bounds (by omega) (by omega) (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 6`): `approxRatio 6 = 15 / 7 ≈ 2.143`. -/
theorem approxRatio_six : approxRatio 6 = 15 / 7 := by
  have hl : lTilde 6 = 2 := lTilde_eq_of_bounds (by omega) (by omega) (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 7`): `approxRatio 7 = 107 / 49 ≈ 2.184`. -/
theorem approxRatio_seven : approxRatio 7 = 107 / 49 := by
  have hl : lTilde 7 = 2 := lTilde_eq_of_bounds (by omega) (by omega) (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-- Table 1 (`k = 8`): `approxRatio 8 = 31 / 14 ≈ 2.2143` (rounded up to `2.215` in Table 1). -/
theorem approxRatio_eight : approxRatio 8 = 31 / 14 := by
  have hl : lTilde 8 = 2 := lTilde_eq_of_bounds (by omega) (by omega) (by norm_num) (by norm_num)
  unfold approxRatio; rw [hl]; norm_num

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

/-- Position embedding on `ℝ` for a concrete non-degenerate 3-customer unit-demand CARP instance
with capacity `k = 2` on `V = Fin 6`: depot at `0`, customers at `(1, 2)`, `(4, 6)`, `(-1, -3)`.
-/
private def witnessPos : Option (Fin 6) → ℝ
  | none => 0
  | some ⟨0, _⟩ => 1
  | some ⟨1, _⟩ => 2
  | some ⟨2, _⟩ => 4
  | some ⟨3, _⟩ => 6
  | some ⟨4, _⟩ => -1
  | some ⟨5, _⟩ => -3

/-- Concrete non-degenerate unit-demand metric CARP instance on `Fin 6` with `3` vertex-disjoint
customer edges, capacity `k = 2`, and strictly positive metric costs. -/
noncomputable def sampleCARPInstance : CARPInstance (Fin 6) where
  cost x y := |witnessPos x - witnessPos y|
  cost_self x := by simp
  cost_symm x y := abs_sub_comm _ _
  cost_triangle x y z := abs_sub_le _ _ _
  customers := {s(0, 1), s(2, 3), s(4, 5)}
  customers_loopless := by decide
  customers_partition := by
    intro v
    fin_cases v
    · exact ⟨s(0, 1), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
    · exact ⟨s(0, 1), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
    · exact ⟨s(2, 3), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
    · exact ⟨s(2, 3), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
    · exact ⟨s(4, 5), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
    · exact ⟨s(4, 5), ⟨by decide, by decide⟩, fun e ⟨he, hv⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> first | rfl | (simp at hv)⟩
  demand _ := 1
  demand_pos _ _ := by omega
  capacity := 2
  capacity_pos := by omega
  demand_le_capacity _ _ := by omega

/-- Joint non-vacuity witness for Theorem 1 (`carpAlgorithm_approx_ratio`): `sampleCARPInstance` is
a non-degenerate unit-demand metric CARP instance with `3` customers, `0 < optCARPCost`, and a
valid Algorithm 1 solution satisfying the `5 / 3` ratio bound. -/
theorem theorem1_nonvacuous_witness :
    sampleCARPInstance.IsUnitDemand ∧
    sampleCARPInstance.customers.card = 3 ∧
    0 < sampleCARPInstance.optCARPCost ∧
    sampleCARPInstance.IsValidCARPSolution sampleCARPInstance.carpAlgorithm ∧
    sampleCARPInstance.solCost sampleCARPInstance.carpAlgorithm ≤
      (5 / 3 : ℝ) * sampleCARPInstance.optCARPCost := by
  have hu : sampleCARPInstance.IsUnitDemand := ⟨fun _ _ => rfl⟩
  have hcard : sampleCARPInstance.customers.card = 3 := by decide
  have hopt_pos : 0 < sampleCARPInstance.optCARPCost := by
    have h2 := sampleCARPInstance.two_div_capacity_mul_delta_le_opt hu
    have hcap : (sampleCARPInstance.capacity : ℝ) = 2 := by norm_num [sampleCARPInstance]
    have hδ_ge : sampleCARPInstance.edgeDelta s(0, 1) ≤
        sampleCARPInstance.delta sampleCARPInstance.customers := by
      rw [sampleCARPInstance.delta_eq_sum]
      exact Finset.single_le_sum (fun e _ => sampleCARPInstance.edgeDelta_nonneg e) (by decide)
    have he1 : sampleCARPInstance.edgeDelta s(0, 1) = 2 := by
      rw [sampleCARPInstance.edgeDelta_mk]
      change (|witnessPos none - witnessPos (some 0)| +
        |witnessPos (some 0) - witnessPos (some 1)| +
        |witnessPos none - witnessPos (some 1)|) / 2 = 2
      norm_num [witnessPos]
    rw [hcap] at h2
    linarith
  have hthm := sampleCARPInstance.carpAlgorithm_approx_ratio hu
  have hrat : approxRatio sampleCARPInstance.capacity = 5 / 3 := approxRatio_two
  rw [hrat] at hthm
  exact ⟨hu, hcard, hopt_pos, hthm.1, hthm.2⟩

end Papers.arxiv_2508_05471
