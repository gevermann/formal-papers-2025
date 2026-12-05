module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03955.StripBanach
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import all Papers.arxiv_2502_03955.StripBanach
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.UniformLimit


/-!
# Left-Strip Banach Contraction and Global Solutions for `‖lam‖ > 1`

Shared nonlinear remainder estimates, strip Banach contraction solver, and global meromorphic
existence and uniqueness for non-autonomous rational first-order difference equations `(2.1)` with
`1 < ‖lam‖` (`arXiv:2502.03955v1`), proved under standard Lean axioms:

- `nonAuto_neg_existsUnique_of_bound` and `nonAuto_neg_eq_of_tendsto_strip`: generalized
  left-strip Banach contraction and global meromorphic continuation for `1 < ‖lam‖`,
  `0 < ν < ‖lam‖`, and `0 ≤ M`, working directly on `nonAutoStep` without expanding the formal
  series `c_j`.
- `th2_2`: Theorem 2.2 (`HalburdKLM.tex:189-199`), obtained by specializing `M = 1`.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped BoundedContinuousFunction Manifold NNReal OnePoint Polynomial

section CommonHelpers

private lemma nonAutoStep_eq (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u : ℂ) :
    nonAutoStep lam p q a b z u =
      (lam * u + ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u ^ j) /
        (1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k) := rfl

private lemma ratShiftPolyNum_eq (R : RatFunc ℂ) (γ : ℂ) :
    ratShiftPolyNum R γ = R.num.comp (Polynomial.X + Polynomial.C γ) -
      Polynomial.C γ * R.denom.comp (Polynomial.X + Polynomial.C γ) := rfl

private lemma ratShiftPolyDen_eq (R : RatFunc ℂ) (γ : ℂ) :
    ratShiftPolyDen R γ = R.denom.comp (Polynomial.X + Polynomial.C γ) := rfl

private noncomputable def nonAutoG (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u : ℂ) : ℂ :=
  (∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u ^ j -
    lam * u * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k) /
    (1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k)

private lemma add_nonAutoG_eq_nonAutoStep (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u : ℂ)
    (hden : 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k ≠ 0) :
    lam * u + nonAutoG lam p q a b z u = nonAutoStep lam p q a b z u := by
  rw [nonAutoG, nonAutoStep_eq, add_div' _ _ _ hden]
  congr 1
  ring

private lemma norm_pow_sub_pow_le {u v : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ∀ m : ℕ, ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * r ^ (m - 1) * ‖u - v‖ := by
  intro m
  have hr : 0 ≤ r := (norm_nonneg u).trans hu
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hid : u ^ (k + 2) - v ^ (k + 2) =
          u ^ (k + 1) * (u - v) + (u ^ (k + 1) - v ^ (k + 1)) * v := by ring
      rw [hid]
      have h1 : ‖u ^ (k + 1) * (u - v)‖ ≤ r ^ (k + 1) * ‖u - v‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
      have h2 : ‖(u ^ (k + 1) - v ^ (k + 1)) * v‖ ≤
          ((k + 1 : ℕ) : ℝ) * r ^ k * ‖u - v‖ * r := by
        rw [norm_mul]
        exact mul_le_mul (by simpa using ih) hv (norm_nonneg _) (by positivity)
      calc
        ‖u ^ (k + 1) * (u - v) + (u ^ (k + 1) - v ^ (k + 1)) * v‖
            ≤ r ^ (k + 1) * ‖u - v‖ + ((k + 1 : ℕ) : ℝ) * r ^ k * ‖u - v‖ * r :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = ((k + 2 : ℕ) : ℝ) * r ^ (k + 1) * ‖u - v‖ := by push_cast; rw [pow_succ]; ring

private lemma norm_sum_Icc_le {m n : ℕ} {f : ℕ → ℂ} (C : ℝ)
    (hf : ∀ i ∈ Finset.Icc m n, ‖f i‖ ≤ C) :
    ‖∑ i ∈ Finset.Icc m n, f i‖ ≤ ((n + 1 - m : ℕ) : ℝ) * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]

private lemma norm_sum_b_le {q : ℕ} {b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {z u : ℂ} {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ‖u‖ ≤ r)
    (hb : ∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart z‖ ≤ B) :
    ‖∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ ≤ (q : ℝ) * B * r := by
  refine (norm_sum_Icc_le (B * r) fun k hk ↦ ?_).trans_eq (by simp; ring)
  rw [norm_mul, norm_pow]
  have hp : ‖u‖ ^ k ≤ r := (pow_le_pow_left₀ (norm_nonneg _) hu k).trans
    ((pow_le_pow_of_le_one hr0 hr1 (Finset.mem_Icc.mp hk).1).trans_eq (pow_one r))
  exact mul_le_mul (hb k hk) hp (by positivity) hB

private lemma norm_den_ge_half {q : ℕ} {b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {z u : ℂ} {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ‖u‖ ≤ r)
    (hb : ∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart z‖ ≤ B) (hq : (q : ℝ) * B * r ≤ 1 / 2) :
    1 / 2 ≤ ‖1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ := by
  have hs := (norm_sum_b_le hB hr0 hr1 hu hb).trans hq
  have htri : ‖(1 : ℂ)‖ - ‖∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ ≤
      ‖1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ := by
    simpa [sub_neg_eq_add, norm_neg] using
      norm_sub_norm_le (1 : ℂ) (-∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k)
  norm_num at htri
  linarith

private lemma norm_num_nonAutoG_le (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u : ℂ) {B r : ℝ}
    (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ‖u‖ ≤ r)
    (ha : ∀ j ∈ Finset.Icc 2 p, ‖(a j).finitePart z‖ ≤ B)
    (hb : ∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart z‖ ≤ B) :
    ‖∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u ^ j -
        lam * u * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ ≤
      ((p : ℝ) + ‖lam‖ * q) * B * r ^ 2 := by
  have hA : ‖∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u ^ j‖ ≤ (p : ℝ) * B * r ^ 2 := by
    refine (norm_sum_Icc_le (B * r ^ 2) fun j hj ↦ ?_).trans ?_
    · rw [norm_mul, norm_pow]
      exact mul_le_mul (ha j hj) ((pow_le_pow_left₀ (norm_nonneg _) hu j).trans
        (pow_le_pow_of_le_one hr0 hr1 (Finset.mem_Icc.mp hj).1)) (by positivity) hB
    · have hc : ((p + 1 - 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : p + 1 - 2 ≤ p)
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  have hBsum : ‖lam * u * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k‖ ≤
      ‖lam‖ * q * B * r ^ 2 := by
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (norm_nonneg lam))
      (norm_sum_b_le hB hr0 hr1 hu hb) (norm_nonneg _)
      (mul_nonneg (norm_nonneg lam) hr0)).trans_eq (by ring)
  exact (norm_sub_le _ _).trans ((add_le_add hA hBsum).trans_eq (by ring))

private lemma nonAutoG_norm_le (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u : ℂ) {B r : ℝ}
    (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : ‖u‖ ≤ r)
    (ha : ∀ j ∈ Finset.Icc 2 p, ‖(a j).finitePart z‖ ≤ B)
    (hb : ∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart z‖ ≤ B) (hq : (q : ℝ) * B * r ≤ 1 / 2) :
    ‖nonAutoG lam p q a b z u‖ ≤ 2 * ((p : ℝ) + ‖lam‖ * q) * B * r ^ 2 := by
  rw [nonAutoG, norm_div]
  have hden := norm_den_ge_half hB hr0 hr1 hu hb hq
  have hnum := norm_num_nonAutoG_le lam p q a b z u hB hr0 hr1 hu ha hb
  rw [div_le_iff₀ (by linarith)]
  exact hnum.trans ((by ring : ((p : ℝ) + ‖lam‖ * q) * B * r ^ 2 =
    (2 * ((p : ℝ) + ‖lam‖ * q) * B * r ^ 2) * (1 / 2)).trans_le
    (mul_le_mul_of_nonneg_left hden (by positivity)))

private lemma nonAutoG_sub_norm_le (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z u₁ u₂ : ℂ) {B r : ℝ}
    (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu₁ : ‖u₁‖ ≤ r) (hu₂ : ‖u₂‖ ≤ r)
    (ha : ∀ j ∈ Finset.Icc 2 p, ‖(a j).finitePart z‖ ≤ B)
    (hb : ∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart z‖ ≤ B) (hq : (q : ℝ) * B * r ≤ 1 / 2) :
    ‖nonAutoG lam p q a b z u₁ - nonAutoG lam p q a b z u₂‖ ≤
      4 * ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) +
        ((p : ℝ) + ‖lam‖ * q) * q) * B * r * ‖u₁ - u₂‖ := by
  set N₁ := ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u₁ ^ j -
    lam * u₁ * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u₁ ^ k
  set N₂ := ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u₂ ^ j -
    lam * u₂ * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u₂ ^ k
  set D₁ := 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u₁ ^ k
  set D₂ := 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u₂ ^ k
  have hD₁_half : 1 / 2 ≤ ‖D₁‖ := norm_den_ge_half hB hr0 hr1 hu₁ hb hq
  have hD₂_half : 1 / 2 ≤ ‖D₂‖ := norm_den_ge_half hB hr0 hr1 hu₂ hb hq
  have hD₁ : D₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hD₂ : D₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiv : nonAutoG lam p q a b z u₁ - nonAutoG lam p q a b z u₂ =
      ((N₁ - N₂) * D₂ - N₂ * (D₁ - D₂)) / (D₁ * D₂) := by
    change N₁ / D₁ - N₂ / D₂ = _; field_simp [hD₁, hD₂]; ring
  rw [hdiv, norm_div, norm_mul]
  have hN₁₂ : ‖N₁ - N₂‖ ≤ ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) * B * r * ‖u₁ - u₂‖ := by
    have hA : ‖∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * (u₁ ^ j - u₂ ^ j)‖ ≤
        (p : ℝ) ^ 2 * B * r * ‖u₁ - u₂‖ := by
      refine (norm_sum_Icc_le ((p : ℝ) * B * r * ‖u₁ - u₂‖) fun j hj ↦ ?_).trans ?_
      · obtain ⟨hj2, hjp⟩ := Finset.mem_Icc.mp hj
        rw [norm_mul]
        have hr_le : r ^ (j - 1) ≤ r :=
          (pow_le_pow_of_le_one hr0 hr1 (by omega : 1 ≤ j - 1)).trans_eq (pow_one r)
        have hdiff : ‖u₁ ^ j - u₂ ^ j‖ ≤ (p : ℝ) * r * ‖u₁ - u₂‖ :=
          (norm_pow_sub_pow_le hu₁ hu₂ j).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (Nat.cast_le.mpr hjp) hr_le (pow_nonneg hr0 _) (Nat.cast_nonneg _))
            (norm_nonneg _))
        exact (mul_le_mul (ha j hj) hdiff (norm_nonneg _) hB).trans_eq (by ring)
      · have hc : ((p + 1 - 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : p + 1 - 2 ≤ p)
        exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
    have hBdiff : ‖lam * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z *
          (u₁ ^ (k + 1) - u₂ ^ (k + 1))‖ ≤
        ‖lam‖ * q * (q + 1) * B * r * ‖u₁ - u₂‖ := by
      rw [norm_mul]
      have hsum_b : ‖∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (u₁ ^ (k + 1) - u₂ ^ (k + 1))‖ ≤
          (q : ℝ) * ((q : ℝ) + 1) * B * r * ‖u₁ - u₂‖ := by
        refine (norm_sum_Icc_le (((q : ℝ) + 1) * B * r * ‖u₁ - u₂‖) fun k hk ↦ ?_).trans_eq ?_
        · obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
          rw [norm_mul]
          have hr_le : r ^ k ≤ r := by simpa using pow_le_pow_of_le_one hr0 hr1 hk1
          have hkq1 : ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkq
          have hdiff : ‖u₁ ^ (k + 1) - u₂ ^ (k + 1)‖ ≤ ((q : ℝ) + 1) * r * ‖u₁ - u₂‖ :=
            (norm_pow_sub_pow_le hu₁ hu₂ (k + 1)).trans (mul_le_mul_of_nonneg_right
              (by simpa using mul_le_mul hkq1 hr_le (pow_nonneg hr0 _) (by positivity))
              (norm_nonneg _))
          exact (mul_le_mul (hb k hk) hdiff (norm_nonneg _) hB).trans_eq (by ring)
        · simp only [Nat.add_sub_cancel]; ring
      exact (mul_le_mul_of_nonneg_left hsum_b (norm_nonneg lam)).trans_eq (by ring)
    have hrew : N₁ - N₂ = ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * (u₁ ^ j - u₂ ^ j) -
        lam * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (u₁ ^ (k + 1) - u₂ ^ (k + 1)) := by
      dsimp [N₁, N₂]
      rw [← sub_sub_sub_comm, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ', pow_succ']; ring
    rw [hrew]
    exact (norm_sub_le _ _).trans ((add_le_add hA hBdiff).trans_eq (by ring))
  have hD₂_le : ‖D₂‖ ≤ 3 / 2 := by
    have hs := (norm_sum_b_le hB hr0 hr1 hu₂ hb).trans hq
    exact (norm_add_le (1 : ℂ) _).trans (by norm_num; linarith)
  have hN₂_le := norm_num_nonAutoG_le lam p q a b z u₂ hB hr0 hr1 hu₂ ha hb
  have hND : ‖N₂ * (D₁ - D₂)‖ ≤ ((p : ℝ) + ‖lam‖ * q) * q * B * r * ‖u₁ - u₂‖ := by
    have hD₁₂ : ‖D₁ - D₂‖ ≤ (q : ℝ) ^ 2 * B * ‖u₁ - u₂‖ := by
      have hrew : D₁ - D₂ = ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (u₁ ^ k - u₂ ^ k) := by
        simp only [D₁, D₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrew]
      refine (norm_sum_Icc_le ((q : ℝ) * B * ‖u₁ - u₂‖) fun k hk ↦ ?_).trans_eq (by simp; ring)
      rw [norm_mul]
      have hdiff : ‖u₁ ^ k - u₂ ^ k‖ ≤ (q : ℝ) * ‖u₁ - u₂‖ :=
        (norm_pow_sub_pow_le hu₁ hu₂ k).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) (pow_le_one₀ hr0 hr1)
            (pow_nonneg hr0 _) (Nat.cast_nonneg _)).trans_eq (mul_one _)) (norm_nonneg _))
      exact (mul_le_mul (hb k hk) hdiff (norm_nonneg _) hB).trans_eq (by ring)
    rw [norm_mul]
    calc
      ‖N₂‖ * ‖D₁ - D₂‖
          ≤ (((p : ℝ) + ‖lam‖ * q) * B * r ^ 2) * ((q : ℝ) ^ 2 * B * ‖u₁ - u₂‖) :=
        mul_le_mul hN₂_le hD₁₂ (norm_nonneg _) (by positivity)
      _ = (((p : ℝ) + ‖lam‖ * q) * q * B * r * ‖u₁ - u₂‖) * ((q : ℝ) * B * r) := by ring
      _ ≤ (((p : ℝ) + ‖lam‖ * q) * q * B * r * ‖u₁ - u₂‖) * 1 :=
        mul_le_mul_of_nonneg_left (hq.trans (by norm_num)) (by positivity)
      _ = ((p : ℝ) + ‖lam‖ * q) * q * B * r * ‖u₁ - u₂‖ := mul_one _
  have hnumer : ‖(N₁ - N₂) * D₂ - N₂ * (D₁ - D₂)‖ ≤
      ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) +
        ((p : ℝ) + ‖lam‖ * q) * q) * B * r * ‖u₁ - u₂‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul hN₁₂ hD₂_le (norm_nonneg _) (by positivity)) hND).trans_eq
      (by ring)
  rw [div_eq_mul_inv]
  have hdenom : (‖D₁‖ * ‖D₂‖)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  exact (mul_le_mul hnumer hdenom (by positivity) (by positivity)).trans_eq (by ring)

private lemma norm_cpow_strip_le {lam : ℂ} (hlam : lam ≠ 0) {σ : ℝ}
    {z : ℂ} (hz : |z.im| < σ) :
    ‖lam ^ z‖ ≤ Real.exp (Real.pi * σ) * ‖lam‖ ^ z.re := by
  rw [Complex.norm_cpow_of_ne_zero hlam z, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg lam) _)
  rw [Real.exp_le_exp]
  have h1 : |Complex.arg lam * z.im| ≤ Real.pi * σ := by
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_arg_le_pi lam) hz.le (abs_nonneg _) Real.pi_pos.le
  linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]

private lemma norm_cpow_shift_neg_le {lam : ℂ} (hlam : lam ≠ 0) {σ : ℝ}
    {z : ℂ} (hz : |z.im| < σ) :
    ‖lam ^ (-(z + 1))‖ ≤ ‖lam‖⁻¹ * Real.exp (Real.pi * σ) * ‖lam‖ ^ (-z.re) := by
  have hz' : |(-z).im| < σ := by simpa using hz
  rw [show -(z + 1) = (-1 : ℂ) + (-z) by ring, Complex.cpow_add (-1) (-z) hlam,
    Complex.cpow_neg_one, norm_mul, norm_inv]
  exact (mul_le_mul_of_nonneg_left (by simpa using norm_cpow_strip_le hlam hz')
    (inv_nonneg.mpr (norm_nonneg lam))).trans_eq (by ring)

private lemma tendsto_sub_natCast_stripNegFilter (z : ℂ) {σ : ℝ} (hz : |z.im| < σ) :
    Tendsto (fun N : ℕ ↦ z - (N : ℂ)) atTop (stripNegFilter σ) := by
  rw [stripNegFilter_def, Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_principal]
  refine ⟨Filter.tendsto_atBot.mpr fun b ↦ ?_, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  · refine eventually_atTop.mpr ⟨Nat.ceil (z.re - b), fun N hN ↦ ?_⟩
    change (z - (N : ℂ)).re ≤ b
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith [Nat.le_ceil (z.re - b), (Nat.cast_le (α := ℝ)).mpr hN]
  · simpa [mem_horizStrip_iff] using hz

private lemma tendsto_add_natCast_stripPosFilter (z : ℂ) {σ : ℝ} (hz : |z.im| < σ) :
    Tendsto (fun N : ℕ ↦ z + (N : ℂ)) atTop (stripPosFilter σ) := by
  rw [stripPosFilter_def, Filter.tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_principal]
  refine ⟨?_, Filter.Eventually.of_forall fun _ ↦ ?_⟩
  · change Tendsto (fun N : ℕ ↦ (z + (N : ℂ)).re) atTop atTop
    simp only [Complex.add_re, Complex.natCast_re]
    exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  · simpa [mem_horizStrip_iff] using hz

private lemma exists_rpow_mul_le {q K : ℝ} (ρ₀ : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ρ ≥ max ρ₀ 1, K * q ^ ρ ≤ 1 := by
  have hlim : Tendsto (fun x : ℝ ↦ K * q ^ x) atTop (𝓝 (K * 0)) :=
    tendsto_const_nhds.mul (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq1)
  rw [mul_zero] at hlim
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨max R (max ρ₀ 1), le_max_right _ _, (hR _ (le_max_left _ _)).le⟩

private lemma ne_infty_of_bounded_finitePart {f : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {B : ℝ}
    (hB : ∀ z ∈ U, ‖f.finitePart z‖ ≤ B) : f z₀ ≠ ∞ := by
  intro hinf
  have h0 : f⁻¹ z₀ = ((0 : ℂ) : OnePoint ℂ) :=
    TauCeti.RiemannSurface.MeromorphicFunction.inv_apply_of_eq_infty hinf
  have hfin_inv : (f⁻¹).finitePart z₀ = 0 :=
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe h0
  have hcont : ContinuousAt (f⁻¹).finitePart z₀ :=
    TauCeti.RiemannSurface.MeromorphicFunction.continuousAt_finitePart (by simp [h0])
  have hev_lt : ∀ᶠ w in 𝓝 z₀, ‖(f⁻¹).finitePart w‖ < (max B 0 + 1)⁻¹ := by
    have hlim := hcont.norm.tendsto
    rw [hfin_inv, norm_zero] at hlim
    exact hlim.eventually (gt_mem_nhds (by positivity))
  have hev_ne0 : ∀ᶠ w in 𝓝 z₀, f w ≠ ((0 : ℂ) : OnePoint ℂ) :=
    f.continuous.continuousAt.eventually_ne (by simp [hinf])
  have hcomb : ∀ᶠ w in 𝓝[≠] z₀,
      ‖(f⁻¹).finitePart w‖ < (max B 0 + 1)⁻¹ ∧
      f w ≠ ∞ ∧ (f⁻¹).finitePart w = (f.finitePart w)⁻¹ ∧
      f w ≠ ((0 : ℂ) : OnePoint ℂ) ∧ w ∈ U := by
    filter_upwards [nhdsWithin_le_nhds hev_lt, f.eventually_ne_infty z₀,
      nhdsWithin_le_nhds hev_ne0, nhdsWithin_le_nhds (hU.mem_nhds hz₀)] with
      w hw_lt hwinf hw0 hwU
    exact ⟨hw_lt, hwinf, TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.inv_apply hwinf hw0), hw0, hwU⟩
  obtain ⟨w, hw_lt, hwinf, hw_inv, hw_ne0, hw_U⟩ := hcomb.exists
  have hfp_ne0 : f.finitePart w ≠ 0 := fun h ↦ hw_ne0 <| by
    rw [← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart hwinf, h]
  have hfp_pos : 0 < ‖f.finitePart w‖ := norm_pos_iff.mpr hfp_ne0
  have hfp_lt : ‖f.finitePart w‖ < max B 0 + 1 :=
    lt_of_le_of_lt ((hB w hw_U).trans (le_max_left B 0)) (lt_add_one _)
  have hinv_gt : (max B 0 + 1)⁻¹ < ‖(f⁻¹).finitePart w‖ := by
    rw [hw_inv, norm_inv]
    simpa [one_div] using one_div_lt_one_div_of_lt hfp_pos hfp_lt
  linarith

private lemma analyticOnNhd_finitePart_of_ne_infty
    {f : TauCeti.RiemannSurface.MeromorphicFunction ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, f z ≠ ∞) : AnalyticOnNhd ℂ f.finitePart U := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
  exact (mdifferentiableAt_iff_differentiableAt.mp
    (f.mdifferentiableAt_finitePart (hf z hz))).differentiableWithinAt

private lemma analyticOnNhd_const_cpow {lam : ℂ} (hlam : lam ≠ 0) {g : ℂ → ℂ} {U : Set ℂ}
    (hg : AnalyticOnNhd ℂ g U) : AnalyticOnNhd ℂ (fun z ↦ lam ^ g z) U := by
  have heq : (fun z ↦ lam ^ g z) = fun z ↦ Complex.exp (Complex.log lam * g z) :=
    funext fun z ↦ Complex.cpow_def_of_ne_zero hlam (g z)
  rw [heq]
  exact fun z hz ↦ (analyticAt_const.mul (hg z hz)).cexp

private lemma analyticOnNhd_nonAutoG {lam : ℂ} {p q : ℕ}
    {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ} {U : Set ℂ}
    {g u : ℂ → ℂ} (hgU : MapsTo g U U) (hg : AnalyticOnNhd ℂ g U) (hu : AnalyticOnNhd ℂ u U)
    (ha : ∀ j ∈ Finset.Icc 2 p, AnalyticOnNhd ℂ (a j).finitePart U)
    (hb : ∀ k ∈ Finset.Icc 1 q, AnalyticOnNhd ℂ (b k).finitePart U)
    (hden : ∀ z ∈ U, 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart (g z) * u z ^ k ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ nonAutoG lam p q a b (g z) (u z)) U := by
  have ha_g : ∀ j ∈ Finset.Icc 2 p, AnalyticOnNhd ℂ (fun w ↦ (a j).finitePart (g w)) U :=
    fun j hj ↦ (ha j hj).comp hg hgU
  have hb_g : ∀ k ∈ Finset.Icc 1 q, AnalyticOnNhd ℂ (fun w ↦ (b k).finitePart (g w)) U :=
    fun k hk ↦ (hb k hk).comp hg hgU
  intro z hz
  have hnum : AnalyticAt ℂ (fun w ↦
      ∑ j ∈ Finset.Icc 2 p, (a j).finitePart (g w) * u w ^ j -
        lam * u w * ∑ k ∈ Finset.Icc 1 q, (b k).finitePart (g w) * u w ^ k) z :=
    (Finset.analyticAt_fun_sum _ fun j hj ↦ (ha_g j hj z hz).mul ((hu z hz).pow j)).sub
      ((analyticAt_const.mul (hu z hz)).mul
        (Finset.analyticAt_fun_sum _ fun k hk ↦ (hb_g k hk z hz).mul ((hu z hz).pow k)))
  have hd : AnalyticAt ℂ (fun w ↦
      1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart (g w) * u w ^ k) z :=
    analyticAt_const.add
      (Finset.analyticAt_fun_sum _ fun k hk ↦ (hb_g k hk z hz).mul ((hu z hz).pow k))
  exact hnum.div hd (hden z hz)

private lemma bounded_cpow_on_ball {lam : ℂ} (hlam : lam ≠ 0) (z₀ : ℂ) :
    ∃ B > 0, ∀ z ∈ Metric.ball z₀ 1, ‖lam ^ z‖ ≤ B := by
  let C : ℝ := Real.exp (Real.pi * (|z₀.im| + 1)) *
    max (‖lam‖ ^ (z₀.re - 1)) (‖lam‖ ^ (z₀.re + 1))
  refine ⟨max C 1, by positivity, fun z hz ↦ ?_⟩
  have hnorm : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
  have hre_abs : |z.re - z₀.re| < 1 := (Complex.abs_re_le_norm (z - z₀)).trans_lt hnorm
  have him_abs : |z.im - z₀.im| < 1 := (Complex.abs_im_le_norm (z - z₀)).trans_lt hnorm
  have him : |z.im| < |z₀.im| + 1 := by
    have h1 := abs_add_le (z.im - z₀.im) z₀.im
    rw [sub_add_cancel] at h1
    linarith [(abs_lt.mp him_abs).2]
  have hcp := norm_cpow_strip_le hlam him
  have hre_le : ‖lam‖ ^ z.re ≤ max (‖lam‖ ^ (z₀.re - 1)) (‖lam‖ ^ (z₀.re + 1)) := by
    rcases le_total 1 ‖lam‖ with hlam1 | hlam1
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hlam1
        (by linarith [(abs_lt.mp hre_abs).2])) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hlam) hlam1
        (by linarith [(abs_lt.mp hre_abs).1])) (le_max_left _ _)
  exact (hcp.trans (mul_le_mul_of_nonneg_left hre_le (Real.exp_pos _).le)).trans (le_max_left _ _)

private lemma mem_stripNegFilter_ne_infty_of_tendsto {lam : ℂ} (hlam : lam ≠ 0)
    {y : TauCeti.RiemannSurface.MeromorphicFunction ℂ} {σ : ℝ} {γ α : ℂ}
    (htend : Tendsto (fun z ↦ (y.finitePart z - γ) * lam ^ (-z)) (stripNegFilter σ) (𝓝 α)) :
    ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      y z ≠ ∞ ∧ ‖(y.finitePart z - γ) * lam ^ (-z) - α‖ ≤ 1 := by
  have hev : ∀ᶠ z in stripNegFilter σ, ‖(y.finitePart z - γ) * lam ^ (-z) - α‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      htend.eventually (Metric.closedBall_mem_nhds α zero_lt_one)
  obtain ⟨ρ, hρ, hbound⟩ := eventually_stripNegFilter_iff.mp hev
  refine ⟨ρ, hρ, fun z hz ↦ ⟨?_, hbound z hz⟩⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_negStrip ρ σ) z hz
  obtain ⟨B, hBpos, hB⟩ := bounded_cpow_on_ball hlam z
  refine ne_infty_of_bounded_finitePart (U := Metric.ball z (min r 1)) Metric.isOpen_ball
    (Metric.mem_ball_self (lt_min hr zero_lt_one)) (B := ‖γ‖ + (‖α‖ + 1) * B) fun w hw ↦ ?_
  have hwU : w ∈ negStrip ρ σ := hr_sub (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hw1 : w ∈ Metric.ball z 1 := Metric.ball_subset_ball (min_le_right _ _) hw
  have hsub : y.finitePart w - γ = ((y.finitePart w - γ) * lam ^ (-w)) * lam ^ w := by
    rw [mul_assoc, ← Complex.cpow_add _ _ hlam, neg_add_cancel, Complex.cpow_zero, mul_one]
  have h1 : ‖(y.finitePart w - γ) * lam ^ (-w)‖ ≤ ‖α‖ + 1 := by
    have h := norm_add_le ((y.finitePart w - γ) * lam ^ (-w) - α) α
    rw [sub_add_cancel] at h
    linarith [hbound w hwU]
  have h2 : ‖y.finitePart w - γ‖ ≤ (‖α‖ + 1) * B := by
    rw [hsub, norm_mul]
    exact mul_le_mul h1 (hB w hw1) (norm_nonneg _) (by positivity)
  have h3 := norm_add_le γ (y.finitePart w - γ)
  rw [add_sub_cancel] at h3
  linarith

private noncomputable def seriesTerm (pre shift : ℕ → ℂ → ℂ) (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (w : ℂ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  pre k z * nonAutoG lam p q a b (shift k z) (lam ^ (shift k z) * w (shift k z))

private noncomputable def rawSeries (pre shift : ℕ → ℂ → ℂ) (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (α : ℂ) (w : ℂ → ℂ) (z : ℂ) : ℂ :=
  α + ∑' k : ℕ, seriesTerm pre shift lam p q a b w z k

/-- Unified Banach contraction solver on the unit analytic ball around `α` over an open strip `U`
for operators `α + ∑' k, pre k z * nonAutoG(shift k z, lam ^ (shift k z) * w(shift k z))`. -/
private lemma strip_series_ball_solution {U : Set ℂ} (hU_open : IsOpen U)
    {pre shift : ℕ → ℂ → ℂ} (hpre_an : ∀ k, AnalyticOnNhd ℂ (pre k) U)
    (hsh_an : ∀ k, AnalyticOnNhd ℂ (shift k) U) (hsh_maps : ∀ k, MapsTo (shift k) U U)
    {lam : ℂ} (hlam0 : lam ≠ 0) {p q : ℕ}
    {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    (ha_an : ∀ j ∈ Finset.Icc 2 p, AnalyticOnNhd ℂ (a j).finitePart U)
    (hb_an : ∀ k ∈ Finset.Icc 1 q, AnalyticOnNhd ℂ (b k).finitePart U)
    (decay : ℂ → ℝ) {ρ qrat K_self K_lip : ℝ} {c_k : ℕ → ℝ}
    (hq0 : 0 < qrat) (hq1 : qrat < 1) (hKself_nn : 0 ≤ K_self) (hKlip_nn : 0 ≤ K_lip)
    (hc_nn : ∀ k, 0 ≤ c_k k) (hc_sum : Summable c_k)
    (hdecay : ∀ z ∈ U, ρ ≤ decay z)
    (hKself_half : K_self * (∑' k, c_k k) * qrat ^ ρ ≤ 1 / 2)
    (hKlip_half : K_lip * (∑' k, c_k k) * qrat ^ ρ ≤ 1 / 2)
    (α : ℂ)
    (hden : ∀ z ∈ U, ∀ w : ℂ → ℂ, ‖w z - α‖ ≤ 1 →
      1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (lam ^ z * w z) ^ k ≠ 0)
    (hterm_self : ∀ (w : ℂ → ℂ), (∀ z ∈ U, ‖w z - α‖ ≤ 1) → ∀ z ∈ U, ∀ k : ℕ,
      ‖seriesTerm pre shift lam p q a b w z k‖ ≤ K_self * qrat ^ (decay z) * c_k k)
    (hterm_lip : ∀ (w₁ w₂ : ℂ → ℂ) (d : ℝ), 0 ≤ d →
      (∀ z ∈ U, ‖w₁ z - α‖ ≤ 1) → (∀ z ∈ U, ‖w₂ z - α‖ ≤ 1) →
      (∀ z ∈ U, ‖w₁ z - w₂ z‖ ≤ d) → ∀ z ∈ U, ∀ k : ℕ,
      ‖seriesTerm pre shift lam p q a b w₁ z k - seriesTerm pre shift lam p q a b w₂ z k‖ ≤
        K_lip * qrat ^ (decay z) * d * c_k k) :
    ∃ w : ℂ → ℂ,
      AnalyticOnNhd ℂ w U ∧
      (∀ z ∈ U, ‖w z - α‖ ≤ 1) ∧
      (∀ z ∈ U, w z = rawSeries pre shift lam p q a b α w z) ∧
      (∀ z ∈ U, ‖w z - α‖ ≤ K_self * (∑' k, c_k k) * qrat ^ (decay z)) ∧
      (∀ w' : ℂ → ℂ, AnalyticOnNhd ℂ w' U → (∀ z ∈ U, ‖w' z - α‖ ≤ 1) →
        (∀ z ∈ U, w' z = rawSeries pre shift lam p q a b α w' z) → Set.EqOn w' w U) := by
  let S : Set (U →ᵇ ℂ) := {f : U →ᵇ ℂ |
    AnalyticOnNhd ℂ (extendZero U f) U ∧ ∀ z : U, ‖f z - α‖ ≤ 1}
  have hS_closed : IsClosed S := isClosed_analytic_weighted_ball hU_open (fun _ ↦ α) (fun _ ↦ 1)
  have hS_complete : CompleteSpace S := hS_closed.completeSpace_coe
  have hconst_mem : BoundedContinuousFunction.const U α ∈ S := by
    refine ⟨?_, fun _ ↦ by simp⟩
    have heq : Set.EqOn (extendZero U (BoundedContinuousFunction.const U α)) (fun _ ↦ α) U :=
      fun _ hz ↦ by simp [extendZero_apply hz]
    exact (analyticOnNhd_const.differentiableOn.congr heq).analyticOnNhd hU_open
  have hS_nonempty : Nonempty S := ⟨⟨BoundedContinuousFunction.const U α, hconst_mem⟩⟩
  have htsum_nn : 0 ≤ ∑' k, c_k k := tsum_nonneg hc_nn
  have hf_bound : ∀ f : S, ∀ z ∈ U, ‖extendZero U f.1 z - α‖ ≤ 1 := fun f z hz ↦ by
    rw [extendZero_apply hz]; exact f.2.2 ⟨z, hz⟩
  have hT_map : ∀ f : S,
      AnalyticOnNhd ℂ (rawSeries pre shift lam p q a b α (extendZero U f.1)) U ∧
      ∀ z ∈ U, ‖rawSeries pre shift lam p q a b α (extendZero U f.1) z - α‖ ≤
        K_self * (∑' k, c_k k) * qrat ^ (decay z) := fun f ↦ by
    have hterm_an : ∀ k : ℕ,
        AnalyticOnNhd ℂ (fun z ↦ seriesTerm pre shift lam p q a b (extendZero U f.1) z k) U :=
      fun k ↦ by
        have hw_an : AnalyticOnNhd ℂ (fun z ↦ extendZero U f.1 (shift k z)) U :=
          f.2.1.comp (hsh_an k) (hsh_maps k)
        have hu_an : AnalyticOnNhd ℂ
            (fun z ↦ lam ^ (shift k z) * extendZero U f.1 (shift k z)) U :=
          (analyticOnNhd_const_cpow hlam0 (hsh_an k)).mul hw_an
        have hG_an := analyticOnNhd_nonAutoG (lam := lam) (hsh_maps k) (hsh_an k) hu_an ha_an
          hb_an fun z hz ↦ hden (shift k z) (hsh_maps k hz) (extendZero U f.1)
            (hf_bound f (shift k z) (hsh_maps k hz))
        exact (hpre_an k).mul hG_an
    have hM_sum : Summable (fun k : ℕ ↦ K_self * qrat ^ ρ * c_k k) := hc_sum.mul_left _
    have hM_le : ∀ k : ℕ, ∀ z ∈ U,
        ‖seriesTerm pre shift lam p q a b (extendZero U f.1) z k‖ ≤
          K_self * qrat ^ ρ * c_k k := fun k z hz ↦ by
      refine (hterm_self (extendZero U f.1) (hf_bound f) z hz k).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hdecay z hz)) hKself_nn) (hc_nn k)
    have hunif := tendstoUniformlyOn_tsum_nat hM_sum hM_le
    have hdiff_N : ∀ N : ℕ, DifferentiableOn ℂ
        (fun z ↦ ∑ k ∈ Finset.range N,
          seriesTerm pre shift lam p q a b (extendZero U f.1) z k) U :=
      fun N ↦ (Finset.analyticOnNhd_fun_sum _ fun k _ ↦ hterm_an k).differentiableOn
    have hsum_an := (TendstoUniformlyOn.differentiableOn hunif
      (Filter.Eventually.of_forall hdiff_N) hU_open).analyticOnNhd hU_open
    refine ⟨analyticOnNhd_const.add hsum_an, fun z hz ↦ ?_⟩
    change ‖α + (∑' k : ℕ, seriesTerm pre shift lam p q a b (extendZero U f.1) z k) - α‖ ≤ _
    rw [add_sub_cancel_left]
    have hsumm_z : Summable
        (fun k : ℕ ↦ ‖seriesTerm pre shift lam p q a b (extendZero U f.1) z k‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hM_le k z hz) hM_sum
    refine (norm_tsum_le_tsum_norm hsumm_z).trans ?_
    refine (hsumm_z.tsum_le_tsum (hterm_self (extendZero U f.1) (hf_bound f) z hz)
      (hc_sum.mul_left _)).trans_eq ?_
    rw [tsum_mul_left]; ring
  let toS : S → S := fun f ↦ by
    let raw := rawSeries pre shift lam p q a b α (extendZero U f.1)
    have hraw := hT_map f
    have hraw_b : ∀ z : U, ‖raw z.1 - α‖ ≤ 1 := fun z ↦
      ((hraw.2 z.1 z.2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hdecay z.1 z.2))
        (mul_nonneg hKself_nn htsum_nn))).trans (hKself_half.trans (by norm_num))
    let g : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      (⟨fun z ↦ raw z.1, hraw.1.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2⟩)
      (2 * (1 + ‖α‖)) fun x y ↦ by
        dsimp
        have hx : ‖raw x.1‖ ≤ 1 + ‖α‖ := by
          have h1 := norm_add_le (raw x.1 - α) α
          rw [sub_add_cancel] at h1
          exact h1.trans (add_le_add_left (hraw_b x) ‖α‖)
        have hy : ‖raw y.1‖ ≤ 1 + ‖α‖ := by
          have h1 := norm_add_le (raw y.1 - α) α
          rw [sub_add_cancel] at h1
          exact h1.trans (add_le_add_left (hraw_b y) ‖α‖)
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨g, ?_, hraw_b⟩
    have heq : Set.EqOn (extendZero U g) raw U := fun z hz ↦ by rw [extendZero_apply hz]; rfl
    exact (hraw.1.differentiableOn.congr heq).analyticOnNhd hU_open
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) toS := by
    refine ⟨by norm_num, fun f₁ f₂ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist, ENNReal.coe_nnreal_eq,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ ?_
    change dist (rawSeries pre shift lam p q a b α (extendZero U f₁.1) z.1)
      (rawSeries pre shift lam p q a b α (extendZero U f₂.1) z.1) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist f₁.1 f₂.1
    rw [dist_eq_norm, rawSeries, rawSeries, add_sub_add_left_eq_sub]
    have hf_d : ∀ ζ ∈ U, ‖extendZero U f₁.1 ζ - extendZero U f₂.1 ζ‖ ≤ dist f₁.1 f₂.1 :=
      fun ζ hζ ↦ by
        rw [extendZero_apply hζ, extendZero_apply hζ, ← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (⟨ζ, hζ⟩ : U)
    have hdiff_k : ∀ k : ℕ,
        ‖seriesTerm pre shift lam p q a b (extendZero U f₁.1) z.1 k -
          seriesTerm pre shift lam p q a b (extendZero U f₂.1) z.1 k‖ ≤
          K_lip * qrat ^ ρ * dist f₁.1 f₂.1 * c_k k := fun k ↦ by
      refine (hterm_lip (extendZero U f₁.1) (extendZero U f₂.1) (dist f₁.1 f₂.1) dist_nonneg
        (hf_bound f₁) (hf_bound f₂) hf_d z.1 z.2 k).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (hdecay z.1 z.2)) hKlip_nn) dist_nonneg)
        (hc_nn k)
    have hs1 : Summable (fun k : ℕ ↦
        seriesTerm pre shift lam p q a b (extendZero U f₁.1) z.1 k) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hterm_self (extendZero U f₁.1) (hf_bound f₁) z.1 z.2) (hc_sum.mul_left _))
    have hs2 : Summable (fun k : ℕ ↦
        seriesTerm pre shift lam p q a b (extendZero U f₂.1) z.1 k) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hterm_self (extendZero U f₂.1) (hf_bound f₂) z.1 z.2) (hc_sum.mul_left _))
    rw [← hs1.tsum_sub hs2]
    have hsumm_norm : Summable (fun k : ℕ ↦
        ‖seriesTerm pre shift lam p q a b (extendZero U f₁.1) z.1 k -
          seriesTerm pre shift lam p q a b (extendZero U f₂.1) z.1 k‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdiff_k (hc_sum.mul_left _)
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine (hsumm_norm.tsum_le_tsum hdiff_k (hc_sum.mul_left _)).trans ?_
    rw [tsum_mul_left]
    calc
      K_lip * qrat ^ ρ * dist f₁.1 f₂.1 * (∑' k, c_k k)
          = (K_lip * (∑' k, c_k k) * qrat ^ ρ) * dist f₁.1 f₂.1 := by ring
      _ ≤ (1 / 2 : ℝ) * dist f₁.1 f₂.1 := mul_le_mul_of_nonneg_right hKlip_half dist_nonneg
      _ = ((1 / 2 : ℝ≥0) : ℝ) * dist f₁.1 f₂.1 := by norm_num
  obtain ⟨w_fp, hw_fix, hw_uniq⟩ := th3_1 hcontract
  let w : ℂ → ℂ := extendZero U w_fp.1
  have hw_raw : ∀ z ∈ U, w z = rawSeries pre shift lam p q a b α w z := fun z hz ↦ by
    have hfix := congrArg (fun f : S ↦ f.1 ⟨z, hz⟩) hw_fix
    exact (extendZero_apply hz).trans (hfix.symm.trans rfl)
  refine ⟨w, w_fp.2.1, hf_bound w_fp, hw_raw, fun z hz ↦ ?_,
    fun w' hw'_an hw'_b hw'_fix ↦ ?_⟩
  · rw [hw_raw z hz]; exact (hT_map w_fp).2 z hz
  · let g' : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
      (⟨fun z ↦ w' z.1, hw'_an.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2⟩)
      (2 * (1 + ‖α‖)) fun x y ↦ by
        dsimp
        have hx : ‖w' x.1‖ ≤ 1 + ‖α‖ := by
          have h1 := norm_add_le (w' x.1 - α) α
          rw [sub_add_cancel] at h1
          exact h1.trans (add_le_add_left (hw'_b x.1 x.2) ‖α‖)
        have hy : ‖w' y.1‖ ≤ 1 + ‖α‖ := by
          have h1 := norm_add_le (w' y.1 - α) α
          rw [sub_add_cancel] at h1
          exact h1.trans (add_le_add_left (hw'_b y.1 y.2) ‖α‖)
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith)
    have hg'_eq : Set.EqOn (extendZero U g') w' U := fun z hz ↦ extendZero_apply hz
    have hg'_mem : g' ∈ S := ⟨(hw'_an.differentiableOn.congr hg'_eq).analyticOnNhd hU_open,
      fun z ↦ hw'_b z.1 z.2⟩
    have hg'_fp : toS ⟨g', hg'_mem⟩ = ⟨g', hg'_mem⟩ := by
      apply Subtype.ext; ext z
      change rawSeries pre shift lam p q a b α (extendZero U g') z.1 = w' z.1
      have hcongr : ∀ k, seriesTerm pre shift lam p q a b (extendZero U g') z.1 k =
          seriesTerm pre shift lam p q a b w' z.1 k := fun k ↦ by
        simp only [seriesTerm, hg'_eq (hsh_maps k z.2)]
      rw [rawSeries, tsum_congr hcongr, ← rawSeries, ← hw'_fix z.1 z.2]
    have heqS := hw_uniq ⟨g', hg'_mem⟩ hg'_fp
    intro z hz
    have hval : g' ⟨z, hz⟩ = w_fp.1 ⟨z, hz⟩ := congrArg (fun s : S ↦ s.1 ⟨z, hz⟩) heqS
    rw [← extendZero_apply hz, hg'_eq hz] at hval
    exact hval.trans (extendZero_apply hz).symm

end CommonHelpers

section LeftStripAndGlobal

private noncomputable def negPre (lam : ℂ) (k : ℕ) (z : ℂ) : ℂ := lam ^ (-(z - (k : ℂ)))
private def negShift (k : ℕ) (z : ℂ) : ℂ := z - ((k + 1 : ℕ) : ℂ)

private noncomputable abbrev negTerm (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (w : ℂ → ℂ) (z : ℂ) (k : ℕ) : ℂ :=
  seriesTerm (negPre lam) negShift lam p q a b w z k

private lemma negTerm_shift_one (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (w : ℂ → ℂ) (z : ℂ) (k : ℕ) :
    negTerm lam p q a b w (z + 1) (k + 1) = negTerm lam p q a b w z k := by
  simp only [negTerm, seriesTerm, negPre, negShift, Nat.cast_add, Nat.cast_one]
  have h1 : z + 1 - ((k : ℂ) + 1) = z - (k : ℂ) := by ring
  have h2 : z + 1 - ((k : ℂ) + 1 + 1) = z - ((k : ℂ) + 1) := by ring
  rw [h1, h2]

private lemma negTerm_zero (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (w : ℂ → ℂ) (z : ℂ) :
    negTerm lam p q a b w (z + 1) 0 =
      lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) := by
  simp [negTerm, seriesTerm, negPre, negShift]

private lemma nu_rpow_norm_neg_le {ν μ σ : ℝ} (hν0 : 0 < ν) (hνμ : ν ≤ μ) (hμ1 : 1 ≤ μ)
    {z : ℂ} (hz_re : z.re < 0) (hz_im : |z.im| < σ) :
    ν ^ ‖z‖ ≤ μ ^ σ * μ ^ (-z.re) := by
  have hμ_pos : 0 < μ := by linarith
  have h1 : ν ^ ‖z‖ ≤ μ ^ ‖z‖ := Real.rpow_le_rpow hν0.le hνμ (norm_nonneg z)
  have hnorm : ‖z‖ ≤ -z.re + σ := by
    have hre : |z.re| = -z.re := abs_of_neg hz_re
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have h2 : μ ^ ‖z‖ ≤ μ ^ (-z.re + σ) := Real.rpow_le_rpow_of_exponent_le hμ1 hnorm
  rw [Real.rpow_add hμ_pos, mul_comm] at h2
  exact h1.trans h2

private noncomputable def negQrat (lam : ℂ) (ν : ℝ) : ℝ := max 1 ν / ‖lam‖

private noncomputable def negKConsts (lam : ℂ) (ν M σ : ℝ) (p q : ℕ) (α : ℂ) :
    ℝ × ℝ × ℝ × ℝ :=
  let μ := max 1 ν
  let C_arg := Real.exp (Real.pi * σ)
  let C_ν := M * μ ^ σ
  let C_clip :=
    4 * ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) + ((p : ℝ) + ‖lam‖ * q) * q)
  let K_r := C_arg * (‖α‖ + 1)
  (K_r, (q : ℝ) * C_ν * K_r,
    2 * ((p : ℝ) + ‖lam‖ * q) * C_ν * ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) ^ 2,
    ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) * C_clip * C_ν)

private noncomputable def negKTot (lam : ℂ) (ν M σ : ℝ) (p q : ℕ) (α : ℂ) : ℝ :=
  let (K_r, K_den, K_self, K_lip) := negKConsts lam ν M σ p q α
  let qr := negQrat lam ν
  K_r + 2 * K_den + 2 * (K_self * (qr / (1 - qr))) + 2 * (K_lip * (qr / (1 - qr))) + 1

private lemma neg_step_estimates {lam : ℂ} (hlam : 1 < ‖lam‖) {ν M σ : ℝ}
    (hν0 : 0 < ν) (hν : ν < ‖lam‖) (hM : 0 ≤ M)
    {p q : ℕ} {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {ρ_c ρ : ℝ} (hρ : ρ_c ≤ ρ) (hρ_pos : 0 < ρ)
    (hcoeff : ∀ z ∈ negStrip ρ_c σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    {α : ℂ} (hK : negKTot lam ν M σ p q α * (negQrat lam ν) ^ ρ ≤ 1) :
    let qr := negQrat lam ν
    let (_, _, K_self, K_lip) := negKConsts lam ν M σ p q α
    (0 < qr ∧ qr < 1 ∧
      K_self * (qr / (1 - qr)) * qr ^ ρ ≤ 1 / 2 ∧
      K_lip * (qr / (1 - qr)) * qr ^ ρ ≤ 1 / 2) ∧
    (∀ ζ ∈ negStrip ρ σ, ∀ w : ℂ → ℂ, ‖w ζ - α‖ ≤ 1 →
      1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart ζ * (lam ^ ζ * w ζ) ^ k ≠ 0 ∧
      ‖lam ^ (-(ζ + 1)) * nonAutoG lam p q a b ζ (lam ^ ζ * w ζ)‖ ≤
        K_self * qr ^ (-ζ.re)) ∧
    (∀ ζ ∈ negStrip ρ σ, ∀ (w₁ w₂ : ℂ → ℂ) (d : ℝ), 0 ≤ d →
      ‖w₁ ζ - α‖ ≤ 1 → ‖w₂ ζ - α‖ ≤ 1 → ‖w₁ ζ - w₂ ζ‖ ≤ d →
      ‖lam ^ (-(ζ + 1)) * (nonAutoG lam p q a b ζ (lam ^ ζ * w₁ ζ) -
          nonAutoG lam p q a b ζ (lam ^ ζ * w₂ ζ))‖ ≤
        K_lip * qr ^ (-ζ.re) * d) := by
  dsimp only [negKTot, negKConsts] at hK ⊢
  set μ := max 1 ν
  set qr := negQrat lam ν
  set C_arg := Real.exp (Real.pi * σ)
  set C_ν := M * μ ^ σ
  set C_clip :=
    4 * ((3 / 2 : ℝ) * ((p : ℝ) ^ 2 + ‖lam‖ * q * (q + 1)) + ((p : ℝ) + ‖lam‖ * q) * q)
  set K_r := C_arg * (‖α‖ + 1)
  set K_den := (q : ℝ) * C_ν * K_r
  set K_self := 2 * ((p : ℝ) + ‖lam‖ * q) * C_ν * ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) ^ 2
  set K_lip := ‖lam‖⁻¹ * C_arg ^ 3 * (‖α‖ + 1) * C_clip * C_ν
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hμ1 : 1 ≤ μ := le_max_left 1 ν
  have hνμ : ν ≤ μ := le_max_right 1 ν
  have hμ_pos : 0 < μ := by linarith
  have hq0 : 0 < qr := div_pos hμ_pos (by linarith)
  have hq1 : qr < 1 := (div_lt_one (by linarith)).mpr (max_lt hlam hν)
  have hqpow_nn : 0 ≤ qr ^ ρ := Real.rpow_nonneg hq0.le _
  have hKr_nn : 0 ≤ K_r := by positivity
  have hKden_nn : 0 ≤ K_den := by positivity
  have hKself_nn : 0 ≤ K_self := by positivity
  have hKlip_nn : 0 ≤ K_lip := by positivity
  have hqr_sub : 0 ≤ qr / (1 - qr) := div_nonneg hq0.le (by linarith)
  have hself_sub : 0 ≤ K_self * (qr / (1 - qr)) := mul_nonneg hKself_nn hqr_sub
  have hlip_sub : 0 ≤ K_lip * (qr / (1 - qr)) := mul_nonneg hKlip_nn hqr_sub
  have hKr_le : K_r * qr ^ ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hqpow_nn).trans hK
  have hKden_le : 2 * K_den * qr ^ ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hqpow_nn).trans hK
  have hKself_half : K_self * (qr / (1 - qr)) * qr ^ ρ ≤ 1 / 2 := by
    linarith [(mul_le_mul_of_nonneg_right (by linarith : 2 * (K_self * (qr / (1 - qr))) ≤ _)
      hqpow_nn).trans hK]
  have hKlip_half : K_lip * (qr / (1 - qr)) * qr ^ ρ ≤ 1 / 2 := by
    linarith [(mul_le_mul_of_nonneg_right (by linarith : 2 * (K_lip * (qr / (1 - qr))) ≤ _)
      hqpow_nn).trans hK]
  have hq_exp_le : ∀ {ζ : ℂ}, ζ ∈ negStrip ρ σ → qr ^ (-ζ.re) ≤ qr ^ ρ := fun hζ ↦
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by rw [mem_negStrip_iff] at hζ; linarith [hζ.1])
  have hinv_exp_le : ∀ {ζ : ℂ}, ζ ∈ negStrip ρ σ → ‖lam‖ ^ ζ.re ≤ qr ^ (-ζ.re) := fun {ζ} hζ ↦ by
    have hinv_le : ‖lam‖⁻¹ ≤ qr := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hμ1 (by linarith)
    rw [show ‖lam‖ ^ ζ.re = (‖lam‖⁻¹) ^ (-ζ.re) by
      rw [Real.inv_rpow (norm_nonneg lam), Real.rpow_neg (norm_nonneg lam) ζ.re, inv_inv]]
    exact Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg lam)) hinv_le
      (by rw [mem_negStrip_iff] at hζ; linarith [hζ.1, hρ_pos])
  have hBr_eq : ∀ ζ : ℂ, C_ν * μ ^ (-ζ.re) * (K_r * ‖lam‖ ^ ζ.re) = (C_ν * K_r) * qr ^ (-ζ.re) :=
    fun ζ ↦ by
      have hpow : μ ^ (-ζ.re) * ‖lam‖ ^ ζ.re = qr ^ (-ζ.re) := by
        rw [show qr = μ * ‖lam‖⁻¹ from div_eq_mul_inv _ _,
          Real.mul_rpow hμ_pos.le (inv_nonneg.mpr (norm_nonneg lam)),
          Real.inv_rpow (norm_nonneg lam), Real.rpow_neg (norm_nonneg lam) ζ.re, inv_inv]
      calc
        C_ν * μ ^ (-ζ.re) * (K_r * ‖lam‖ ^ ζ.re)
            = C_ν * K_r * (μ ^ (-ζ.re) * ‖lam‖ ^ ζ.re) := by ring
        _ = (C_ν * K_r) * qr ^ (-ζ.re) := by rw [hpow]
  have hpoint : ∀ {ζ : ℂ}, ζ ∈ negStrip ρ σ → ∀ {w : ℂ → ℂ}, ‖w ζ - α‖ ≤ 1 →
      ‖lam ^ ζ * w ζ‖ ≤ K_r * ‖lam‖ ^ ζ.re ∧ K_r * ‖lam‖ ^ ζ.re ≤ 1 ∧
      (q : ℝ) * (C_ν * μ ^ (-ζ.re)) * (K_r * ‖lam‖ ^ ζ.re) ≤ 1 / 2 ∧
      (∀ j ∈ Finset.Icc 2 p, ‖(a j).finitePart ζ‖ ≤ C_ν * μ ^ (-ζ.re)) ∧
      (∀ k ∈ Finset.Icc 1 q, ‖(b k).finitePart ζ‖ ≤ C_ν * μ ^ (-ζ.re)) := by
    intro ζ hζ w hw
    have hz_re : ζ.re < 0 := by rw [mem_negStrip_iff] at hζ; linarith [hζ.1, hρ_pos]
    have hz_im : |ζ.im| < σ := (mem_negStrip_iff.mp hζ).2
    have hw_norm : ‖w ζ‖ ≤ ‖α‖ + 1 := by
      have h1 := norm_add_le (w ζ - α) α; rw [sub_add_cancel] at h1; linarith
    have hu_le : ‖lam ^ ζ * w ζ‖ ≤ K_r * ‖lam‖ ^ ζ.re := by
      rw [norm_mul]
      exact (mul_le_mul (norm_cpow_strip_le hlam0 hz_im) hw_norm (norm_nonneg _)
        (by positivity)).trans_eq (by dsimp [K_r]; ring)
    have hr1 : K_r * ‖lam‖ ^ ζ.re ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hinv_exp_le hζ) hKr_nn).trans
        ((mul_le_mul_of_nonneg_left (hq_exp_le hζ) hKr_nn).trans hKr_le)
    have hq_den : (q : ℝ) * (C_ν * μ ^ (-ζ.re)) * (K_r * ‖lam‖ ^ ζ.re) ≤ 1 / 2 := by
      rw [show (q : ℝ) * (C_ν * μ ^ (-ζ.re)) * (K_r * ‖lam‖ ^ ζ.re) = K_den * qr ^ (-ζ.re) by
        rw [mul_assoc (q : ℝ), hBr_eq]; dsimp [K_den]; ring]
      exact (mul_le_mul_of_nonneg_left (hq_exp_le hζ) hKden_nn).trans (by linarith [hKden_le])
    have hζc : ζ ∈ negStrip ρ_c σ := negStrip_mono hρ le_rfl hζ
    have hnu : M * ν ^ ‖ζ‖ ≤ C_ν * μ ^ (-ζ.re) :=
      (mul_le_mul_of_nonneg_left (nu_rpow_norm_neg_le hν0 hνμ hμ1 hz_re hz_im) hM).trans_eq
        (by dsimp [C_ν]; ring)
    exact ⟨hu_le, hr1, hq_den, fun j hj ↦ ((hcoeff ζ hζc).1 j hj).2.trans hnu,
      fun k hk ↦ ((hcoeff ζ hζc).2 k hk).2.trans hnu⟩
  have hcan : ∀ ζ : ℂ, ‖lam‖ ^ (-ζ.re) * ‖lam‖ ^ ζ.re = 1 := fun ζ ↦ by
    rw [← Real.rpow_add (norm_pos_iff.mpr hlam0), neg_add_cancel, Real.rpow_zero]
  refine ⟨⟨hq0, hq1, hKself_half, hKlip_half⟩, ?_, ?_⟩
  · intro ζ hζ w hw
    obtain ⟨hu_le, hr1, hq_den, ha, hb⟩ := hpoint hζ hw
    have hden_ge := norm_den_ge_half (by positivity) (by positivity) hr1 hu_le hb hq_den
    have hG := nonAutoG_norm_le lam p q a b ζ (lam ^ ζ * w ζ)
      (by positivity) (by positivity) hr1 hu_le ha hb hq_den
    refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
    rw [norm_mul]
    calc
      ‖lam ^ (-(ζ + 1))‖ * ‖nonAutoG lam p q a b ζ (lam ^ ζ * w ζ)‖
          ≤ (‖lam‖⁻¹ * C_arg * ‖lam‖ ^ (-ζ.re)) *
            (2 * ((p : ℝ) + ‖lam‖ * q) * (C_ν * μ ^ (-ζ.re)) * (K_r * ‖lam‖ ^ ζ.re) ^ 2) :=
        mul_le_mul (norm_cpow_shift_neg_le hlam0 (mem_negStrip_iff.mp hζ).2) hG
          (norm_nonneg _) (by positivity)
      _ = 2 * ((p : ℝ) + ‖lam‖ * q) * ‖lam‖⁻¹ * C_arg * K_r *
          (C_ν * μ ^ (-ζ.re) * (K_r * ‖lam‖ ^ ζ.re)) * (‖lam‖ ^ (-ζ.re) * ‖lam‖ ^ ζ.re) := by ring
      _ = K_self * qr ^ (-ζ.re) := by rw [hBr_eq, hcan, mul_one]; dsimp [K_self]; ring
  · intro ζ hζ w₁ w₂ d hd hw₁ hw₂ hdiff
    obtain ⟨hu₁, hr1, hq_den, ha, hb⟩ := hpoint hζ hw₁
    obtain ⟨hu₂, _, _, _, _⟩ := hpoint hζ hw₂
    have hGsub := nonAutoG_sub_norm_le lam p q a b ζ (lam ^ ζ * w₁ ζ) (lam ^ ζ * w₂ ζ)
      (by positivity) (by positivity) hr1 hu₁ hu₂ ha hb hq_den
    have hudiff : ‖lam ^ ζ * w₁ ζ - lam ^ ζ * w₂ ζ‖ ≤ C_arg * ‖lam‖ ^ ζ.re * d := by
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (norm_cpow_strip_le hlam0 (mem_negStrip_iff.mp hζ).2) hdiff
        (norm_nonneg _) (by positivity)
    rw [norm_mul]
    calc
      ‖lam ^ (-(ζ + 1))‖ * ‖nonAutoG lam p q a b ζ (lam ^ ζ * w₁ ζ) -
          nonAutoG lam p q a b ζ (lam ^ ζ * w₂ ζ)‖
          ≤ (‖lam‖⁻¹ * C_arg * ‖lam‖ ^ (-ζ.re)) *
            (C_clip * (C_ν * μ ^ (-ζ.re)) * (K_r * ‖lam‖ ^ ζ.re) *
              (C_arg * ‖lam‖ ^ ζ.re * d)) :=
        mul_le_mul (norm_cpow_shift_neg_le hlam0 (mem_negStrip_iff.mp hζ).2)
          (hGsub.trans (mul_le_mul_of_nonneg_left hudiff (by positivity)))
          (norm_nonneg _) (by positivity)
      _ = ‖lam‖⁻¹ * C_arg ^ 2 * C_clip * (C_ν * μ ^ (-ζ.re) * (K_r * ‖lam‖ ^ ζ.re)) *
          (‖lam‖ ^ (-ζ.re) * ‖lam‖ ^ ζ.re) * d := by ring
      _ = K_lip * qr ^ (-ζ.re) * d := by rw [hBr_eq, hcan, mul_one]; dsimp [K_lip]; ring

private lemma exists_neg_rho_of_bound {lam : ℂ} (hlam : 1 < ‖lam‖) {ν M σ : ℝ}
    (hν : ν < ‖lam‖) (hσ : 0 < σ)
    {p q : ℕ} {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    (hcoeff : ∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) (ρ_min : ℝ) :
    ∃ ρ_c ρ : ℝ, 0 < ρ_c ∧ ρ_min ≤ ρ ∧ ρ_c ≤ ρ ∧ 0 < ρ ∧
      (∀ z ∈ negStrip ρ_c σ,
        (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
        (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖)) ∧
      negKTot lam ν M σ p q α * (negQrat lam ν) ^ ρ ≤ 1 := by
  obtain ⟨ρ_c, hρ_c_pos, hρ_c⟩ := hcoeff σ hσ
  have hq0 : 0 < negQrat lam ν := div_pos (by linarith [le_max_left (1 : ℝ) ν]) (by linarith)
  have hq1 : negQrat lam ν < 1 := (div_lt_one (by linarith)).mpr (max_lt hlam hν)
  obtain ⟨ρ₀, hρ₀_ge, hK₀⟩ :=
    exists_rpow_mul_le (K := negKTot lam ν M σ p q α) (max ρ_c ρ_min) hq0 hq1
  have hρc : ρ_c ≤ ρ₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ₀_ge)
  exact ⟨ρ_c, ρ₀, hρ_c_pos, (le_max_right _ _).trans ((le_max_left _ _).trans hρ₀_ge),
    hρc, lt_of_lt_of_le hρ_c_pos hρc, hρ_c, hK₀⟩

private lemma negStrip_ball_solution {lam : ℂ} (hlam : 1 < ‖lam‖) {ν M σ : ℝ}
    (hν0 : 0 < ν) (hν : ν < ‖lam‖) (hM : 0 ≤ M)
    {p q : ℕ} {a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {ρ_c ρ : ℝ} (hρ : ρ_c ≤ ρ) (hρ_pos : 0 < ρ)
    (hcoeff : ∀ z ∈ negStrip ρ_c σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) (hK : negKTot lam ν M σ p q α * (negQrat lam ν) ^ ρ ≤ 1) :
    ∃ w : ℂ → ℂ,
      AnalyticOnNhd ℂ w (negStrip ρ σ) ∧
      (∀ z ∈ negStrip ρ σ, ‖w z - α‖ ≤ 1) ∧
      (∀ z ∈ negStrip ρ σ,
        1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * (lam ^ z * w z) ^ k ≠ 0) ∧
      (∀ z ∈ negStrip (ρ + 1) σ,
        lam ^ (z + 1) * w (z + 1) = nonAutoStep lam p q a b z (lam ^ z * w z)) ∧
      Tendsto w (stripNegFilter σ) (𝓝 α) ∧
      (∀ w' : ℂ → ℂ, AnalyticOnNhd ℂ w' (negStrip ρ σ) →
        (∀ z ∈ negStrip ρ σ, ‖w' z - α‖ ≤ 1) →
        (∀ z ∈ negStrip ρ σ,
          lam ^ (z + 1) * w' (z + 1) = nonAutoStep lam p q a b z (lam ^ z * w' z)) →
        Tendsto w' (stripNegFilter σ) (𝓝 α) →
        Set.EqOn w' w (negStrip ρ σ)) := by
  set qr := negQrat lam ν
  set K_self := (negKConsts lam ν M σ p q α).2.2.1
  set K_lip := (negKConsts lam ν M σ p q α).2.2.2
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨⟨hq0, hq1, hKself_half, hKlip_half⟩, hself_est, hcontr_est⟩ :=
    neg_step_estimates hlam hν0 hν hM hρ hρ_pos hcoeff hK
  have hKself_nn : 0 ≤ K_self := by dsimp [K_self, negKConsts]; positivity
  have hKlip_nn : 0 ≤ K_lip := by dsimp [K_lip, negKConsts]; positivity
  have hc_sum : Summable (fun k : ℕ ↦ qr ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective
  have htsum_c : ∑' k : ℕ, qr ^ (k + 1) = qr / (1 - qr) := by
    simp only [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
  have hqpow_split : ∀ z : ℂ, ∀ k : ℕ,
      qr ^ (-(negShift k z).re) = qr ^ (-z.re) * qr ^ (k + 1) := fun z k ↦ by
    have hre : -(negShift k z).re = -z.re + ((k + 1 : ℕ) : ℝ) := by
      simp only [negShift, Complex.sub_re, Complex.natCast_re]; ring
    rw [hre, Real.rpow_add hq0, Real.rpow_natCast]
  have hexp_eq : ∀ z : ℂ, ∀ k : ℕ, -(z - (k : ℂ)) = -(negShift k z + 1) := fun z k ↦ by
    simp only [negShift]; push_cast; ring
  have hself_term : ∀ (w : ℂ → ℂ), (∀ z ∈ negStrip ρ σ, ‖w z - α‖ ≤ 1) →
      ∀ z ∈ negStrip ρ σ, ∀ k : ℕ,
      ‖negTerm lam p q a b w z k‖ ≤ K_self * qr ^ (-z.re) * qr ^ (k + 1) := by
    intro w hw z hz k
    have hζ := sub_nat_mem_negStrip hz (k + 1)
    have hb := (hself_est _ hζ w (hw _ hζ)).2
    change ‖lam ^ (-(z - (k : ℂ))) *
      nonAutoG lam p q a b (negShift k z) (lam ^ (negShift k z) * w (negShift k z))‖ ≤ _
    rw [hexp_eq z k]
    calc
      ‖lam ^ (-(negShift k z + 1)) *
          nonAutoG lam p q a b (negShift k z) (lam ^ (negShift k z) * w (negShift k z))‖
          ≤ K_self * qr ^ (-(negShift k z).re) := hb
      _ = K_self * qr ^ (-z.re) * qr ^ (k + 1) := by rw [hqpow_split z k]; ring
  obtain ⟨w, hw_an, hw_b, hw_fix, hw_est, hw_uniq_raw⟩ := strip_series_ball_solution
    (pre := negPre lam) (shift := negShift) (decay := fun z ↦ -z.re) (ρ := ρ)
    (isOpen_negStrip ρ σ)
    (fun k ↦ analyticOnNhd_const_cpow hlam0 fun _ _ ↦ (analyticAt_id.sub analyticAt_const).neg)
    (fun k _ _ ↦ analyticAt_id.sub analyticAt_const)
    (fun k _ hz ↦ sub_nat_mem_negStrip hz (k + 1))
    hlam0
    (fun j hj ↦ analyticOnNhd_finitePart_of_ne_infty (isOpen_negStrip ρ σ) fun z hz ↦
      ((hcoeff z (negStrip_mono hρ le_rfl hz)).1 j hj).1)
    (fun k hk ↦ analyticOnNhd_finitePart_of_ne_infty (isOpen_negStrip ρ σ) fun z hz ↦
      ((hcoeff z (negStrip_mono hρ le_rfl hz)).2 k hk).1)
    hq0 hq1 hKself_nn hKlip_nn (fun _ ↦ pow_nonneg hq0.le _) hc_sum
    (fun z hz ↦ by rw [mem_negStrip_iff] at hz; linarith [hz.1])
    (by rwa [htsum_c]) (by rwa [htsum_c]) α
    (fun z hz w hw ↦ (hself_est z hz w hw).1)
    hself_term
    (fun w₁ w₂ d hd hw₁ hw₂ hdiff z hz k ↦ by
      have hζ := sub_nat_mem_negStrip hz (k + 1)
      have hl := hcontr_est _ hζ w₁ w₂ d hd (hw₁ _ hζ) (hw₂ _ hζ) (hdiff _ hζ)
      have hexp' : -(z - (k : ℂ)) = -(negShift k z + 1) := hexp_eq z k
      dsimp only [seriesTerm, negPre]
      rw [hexp', ← mul_sub]
      calc
        ‖lam ^ (-(negShift k z + 1)) * _‖ ≤ K_lip * qr ^ (-(negShift k z).re) * d := hl
        _ = K_lip * qr ^ (-z.re) * d * qr ^ (k + 1) := by rw [hqpow_split z k]; ring)
  refine ⟨w, hw_an, hw_b, fun z hz ↦ (hself_est z hz w (hw_b z hz)).1, fun z hz ↦ ?_, ?_, ?_⟩
  · have hzρ : z ∈ negStrip ρ σ := negStrip_mono (by linarith) le_rfl hz
    have hz1ρ : z + 1 ∈ negStrip ρ σ := by
      rw [mem_negStrip_iff] at hz ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      exact ⟨by linarith [hz.1], hz.2⟩
    have hsum : Summable (negTerm lam p q a b w (z + 1)) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hself_term w hw_b (z + 1) hz1ρ) (hc_sum.mul_left _))
    have htsum_split : rawSeries (negPre lam) negShift lam p q a b α w (z + 1) =
        negTerm lam p q a b w (z + 1) 0 + rawSeries (negPre lam) negShift lam p q a b α w z := by
      rw [rawSeries, rawSeries, hsum.tsum_eq_zero_add,
        tsum_congr fun k ↦ negTerm_shift_one lam p q a b w z k]
      ring
    have hw_step :
        w (z + 1) = lam ^ (-(z + 1)) * nonAutoG lam p q a b z (lam ^ z * w z) + w z := by
      have h1 := hw_fix (z + 1) hz1ρ
      rwa [htsum_split, negTerm_zero, ← hw_fix z hzρ] at h1
    have hden := (hself_est z hzρ w (hw_b z hzρ)).1
    calc
      lam ^ (z + 1) * w (z + 1)
          = (lam ^ (z + 1) * lam ^ (-(z + 1))) * nonAutoG lam p q a b z (lam ^ z * w z) +
            (lam ^ (z + 1) * w z) := by rw [hw_step]; ring
      _ = nonAutoG lam p q a b z (lam ^ z * w z) + lam * (lam ^ z * w z) := by
        have h1 : lam ^ (z + 1) * lam ^ (-(z + 1)) = 1 := by
          rw [← Complex.cpow_add _ _ hlam0, add_neg_cancel, Complex.cpow_zero]
        have h2 : lam ^ (z + 1) = lam * lam ^ z := by
          rw [add_comm z 1, Complex.cpow_add 1 z hlam0, Complex.cpow_one]
        rw [h1, one_mul, h2]; ring
      _ = nonAutoStep lam p q a b z (lam ^ z * w z) := by
        rw [add_comm]; exact add_nonAutoG_eq_nonAutoStep lam p q a b z (lam ^ z * w z) hden
  · rw [tendsto_stripNegFilter_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hlim : Tendsto (fun x : ℝ ↦ (K_self * (∑' k, qr ^ (k + 1))) * qr ^ x)
        atTop (𝓝 ((K_self * (∑' k, qr ^ (k + 1))) * 0)) :=
      tendsto_const_nhds.mul (tendsto_rpow_atTop_of_base_lt_one qr (by linarith) hq1)
    rw [mul_zero] at hlim
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max R ρ, lt_of_lt_of_le hρ_pos (le_max_right R ρ), fun z hz ↦ ?_⟩
    have hzU := negStrip_mono (le_max_right R ρ) le_rfl hz
    have hzR : R ≤ -z.re := by rw [mem_negStrip_iff] at hz; linarith [le_max_left R ρ, hz.1]
    exact hball ((dist_eq_norm _ _).trans_lt ((hw_est z hzU).trans_lt (hR (-z.re) hzR)))
  · intro w' hw'_an hw'_b hw'_eq hw'_lim
    refine hw_uniq_raw w' hw'_an hw'_b fun z hz ↦ ?_
    have hstep_k : ∀ k : ℕ, w' (z - (k : ℂ)) - w' (z - ((k + 1 : ℕ) : ℂ)) =
        negTerm lam p q a b w' z k := fun k ↦ by
      have hζ := sub_nat_mem_negStrip hz (k + 1)
      have hstep := hw'_eq (z - ((k + 1 : ℕ) : ℂ)) hζ
      have hden := (hself_est _ hζ w' (hw'_b _ hζ)).1
      have hadd_eq : z - ((k + 1 : ℕ) : ℂ) + 1 = z - (k : ℂ) := by push_cast; ring
      rw [hadd_eq, ← add_nonAutoG_eq_nonAutoStep lam p q a b _ _ hden] at hstep
      have hmul := congrArg (fun t : ℂ ↦ lam ^ (-(z - (k : ℂ))) * t) hstep
      have h1 : lam ^ (-(z - (k : ℂ))) * (lam ^ (z - (k : ℂ)) * w' (z - (k : ℂ))) =
          w' (z - (k : ℂ)) := by
        rw [← mul_assoc, ← Complex.cpow_add _ _ hlam0, neg_add_cancel, Complex.cpow_zero, one_mul]
      have h2 : lam ^ (-(z - (k : ℂ))) * (lam * (lam ^ (z - ((k + 1 : ℕ) : ℂ)) *
          w' (z - ((k + 1 : ℕ) : ℂ)))) = w' (z - ((k + 1 : ℕ) : ℂ)) := by
        have hexp : -(z - (k : ℂ)) + (1 + (z - ((k + 1 : ℕ) : ℂ))) = 0 := by push_cast; ring
        calc
          lam ^ (-(z - (k : ℂ))) * (lam * (lam ^ (z - ((k + 1 : ℕ) : ℂ)) *
              w' (z - ((k + 1 : ℕ) : ℂ))))
              = (lam ^ (-(z - (k : ℂ))) * (lam ^ (1 : ℂ) * lam ^ (z - ((k + 1 : ℕ) : ℂ)))) *
                w' (z - ((k + 1 : ℕ) : ℂ)) := by rw [Complex.cpow_one]; ring
          _ = lam ^ (-(z - (k : ℂ)) + (1 + (z - ((k + 1 : ℕ) : ℂ)))) *
              w' (z - ((k + 1 : ℕ) : ℂ)) := by
            rw [← Complex.cpow_add _ _ hlam0, ← Complex.cpow_add _ _ hlam0]
          _ = w' (z - ((k + 1 : ℕ) : ℂ)) := by rw [hexp, Complex.cpow_zero, one_mul]
      rw [mul_add, h1, h2] at hmul
      exact (eq_sub_of_add_eq' hmul.symm).symm
    have hsum_N : ∀ N : ℕ, w' z - w' (z - (N : ℂ)) =
        ∑ k ∈ Finset.range N, negTerm lam p q a b w' z k := fun N ↦ by
      have htele := Finset.sum_range_sub' (fun k : ℕ ↦ w' (z - (k : ℂ))) N
      simp only [Nat.cast_zero, sub_zero] at htele
      exact htele.symm.trans (Finset.sum_congr rfl fun k _ ↦ hstep_k k)
    have hs : Summable (negTerm lam p q a b w' z) :=
      .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (hself_term w' hw'_b z hz) (hc_sum.mul_left _))
    have hlim_lhs : Tendsto (fun N : ℕ ↦ w' z - w' (z - (N : ℂ))) atTop (𝓝 (w' z - α)) :=
      tendsto_const_nhds.sub (hw'_lim.comp (tendsto_sub_natCast_stripNegFilter z
        (mem_negStrip_iff.mp hz).2))
    have heq : w' z - α = ∑' k : ℕ, negTerm lam p q a b w' z k :=
      tendsto_nhds_unique (hlim_lhs.congr hsum_N) hs.hasSum.tendsto_sum_nat
    change w' z = rawSeries (negPre lam) negShift lam p q a b α w' z
    rw [rawSeries]
    exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)

/-- Global uniqueness of meromorphic solutions of the non-autonomous difference equation `(2.1)`
satisfying `y(z) * lam ^ (-z) → α` along any single horizontal strip `stripNegFilter σ`
(`1 < ‖lam‖`, `0 < ν < ‖lam‖`, `0 ≤ M`). -/
theorem nonAuto_neg_eq_of_tendsto_strip (lam : ℂ) (hlam : 1 < ‖lam‖)
    (ν : ℝ) (hν0 : 0 < ν) (hν : ν < ‖lam‖) (M : ℝ) (hM : 0 ≤ M) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (hcoeff : ∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) (σ : ℝ) (hσ : 0 < σ)
    {y₁ y₂ : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    (hy₁_eq : TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y₁ =
      (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y₁ +
        ∑ j ∈ Finset.Icc 2 p, a j * y₁ ^ j) /
      (1 + ∑ k ∈ Finset.Icc 1 q, b k * y₁ ^ k))
    (hy₂_eq : TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y₂ =
      (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y₂ +
        ∑ j ∈ Finset.Icc 2 p, a j * y₂ ^ j) /
      (1 + ∑ k ∈ Finset.Icc 1 q, b k * y₂ ^ k))
    (hy₁_lim : Tendsto (fun z ↦ y₁.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α))
    (hy₂_lim : Tendsto (fun z ↦ y₂.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α)) :
    y₁ = y₂ := by
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨ρ₁, _, hρ₁⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (γ := 0)
    (by simpa using hy₁_lim)
  obtain ⟨ρ₂, _, hρ₂⟩ := mem_stripNegFilter_ne_infty_of_tendsto hlam0 (γ := 0)
    (by simpa using hy₂_lim)
  obtain ⟨ρ_c, R, _, hR_ge, hRc, hR_pos, hρ_c, hKR⟩ :=
    exists_neg_rho_of_bound hlam hν hσ hcoeff α (max (ρ₁ + 1) (ρ₂ + 1))
  obtain ⟨_, hself_est, _⟩ := neg_step_estimates hlam hν0 hν hM hRc hR_pos hρ_c hKR
  obtain ⟨w, _, _, _, _, _, hw_uniq⟩ :=
    negStrip_ball_solution hlam hν0 hν hM hRc hR_pos hρ_c α hKR
  have hR_ρ₁ : ρ₁ ≤ R := le_trans (by linarith) (le_trans (le_max_left _ _) hR_ge)
  have hR_ρ₂ : ρ₂ ≤ R := le_trans (by linarith) (le_trans (le_max_right _ _) hR_ge)
  have hU_open := isOpen_negStrip R σ
  have hcan : ∀ (u : ℂ) (z : ℂ), lam ^ z * (u * lam ^ (-z)) = u := fun u z ↦ by
    rw [mul_left_comm, ← Complex.cpow_add _ _ hlam0, add_neg_cancel, Complex.cpow_zero, mul_one]
  have huniq_y : ∀ (y : TauCeti.RiemannSurface.MeromorphicFunction ℂ) (ρy : ℝ),
      ρy + 1 ≤ R →
      (∀ z ∈ negStrip ρy σ, y z ≠ ∞ ∧ ‖y.finitePart z * lam ^ (-z) - α‖ ≤ 1) →
      TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y =
        (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
          ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) /
        (1 + ∑ k ∈ Finset.Icc 1 q, b k * y ^ k) →
      Tendsto (fun z ↦ y.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) →
      Set.EqOn (fun z ↦ y.finitePart z * lam ^ (-z)) w (negStrip R σ) := by
    intro y ρy hρyR hρy hy_eq hy_lim
    refine hw_uniq _
      ((analyticOnNhd_finitePart_of_ne_infty hU_open fun z hz ↦
        (hρy z (negStrip_mono (by linarith) le_rfl hz)).1).mul
        (analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id.neg))
      (fun z hz ↦ (hρy z (negStrip_mono (by linarith) le_rfl hz)).2) (fun z hz ↦ ?_) hy_lim
    have hz1 : z + 1 ∈ negStrip ρy σ := by
      rw [mem_negStrip_iff] at hz ⊢
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      exact ⟨by linarith [hz.1], hz.2⟩
    have hz0 : z ∈ negStrip ρy σ := negStrip_mono (by linarith) le_rfl hz
    have hzc : z ∈ negStrip ρ_c σ := negStrip_mono hRc le_rfl hz
    have hy_coe : y z = (y.finitePart z : OnePoint ℂ) :=
      (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρy z hz0).1).symm
    have hden_ne : 1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * y.finitePart z ^ k ≠ 0 := by
      have hden := (hself_est z hz (fun ζ ↦ y.finitePart ζ * lam ^ (-ζ)) (hρy z hz0).2).1
      rwa [hcan] at hden
    have hnum_val : (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
        ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) z =
        ((lam * y.finitePart z +
          ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * y.finitePart z ^ j : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
          (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap lam) z) hy_coe)
        (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun j hj ↦
          TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
            (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart
              ((hρ_c z hzc).1 j hj).1).symm
            (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hy_coe j))
    have hden_val : (1 + ∑ k ∈ Finset.Icc 1 q, b k * y ^ k) z =
        ((1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * y.finitePart z ^ k : ℂ) : OnePoint ℂ) :=
      TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
        (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one z)
        (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe fun k hk ↦
          TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
            (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart
              ((hρ_c z hzc).2 k hk).1).symm
            (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hy_coe k))
    have hpt := DFunLike.congr_fun hy_eq z
    rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply,
      ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hρy (z + 1) hz1).1,
      div_eq_mul_inv, TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hnum_val
        (TauCeti.RiemannSurface.MeromorphicFunction.inv_apply_of_eq_coe hden_val hden_ne),
      ← div_eq_mul_inv, ← nonAutoStep_eq] at hpt
    rw [hcan, hcan, OnePoint.coe_injective hpt]
  have heq₁ := huniq_y y₁ ρ₁ (le_trans (le_max_left _ _) hR_ge)
    (fun z hz ↦ by simpa using hρ₁ z hz) hy₁_eq hy₁_lim
  have heq₂ := huniq_y y₂ ρ₂ (le_trans (le_max_right _ _) hR_ge)
    (fun z hz ↦ by simpa using hρ₂ z hz) hy₂_eq hy₂_lim
  refine meromorphicFunction_eq_of_eqOn_open hU_open (nonempty_negStrip hσ) fun z hz ↦ ?_
  rw [← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart
      (hρ₁ z (negStrip_mono hR_ρ₁ le_rfl hz)).1,
    ← TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart
      (hρ₂ z (negStrip_mono hR_ρ₂ le_rfl hz)).1]
  congr 1
  rw [← hcan (y₁.finitePart z) z, ← hcan (y₂.finitePart z) z]
  exact congrArg (lam ^ z * ·) ((heq₁ hz).trans (heq₂ hz).symm)

/-- Generalized left-strip existence and uniqueness for the non-autonomous difference equation
`(2.1)` (`1 < ‖lam‖`, `0 < ν < ‖lam‖`, `0 ≤ M`), proved directly on `nonAutoStep`. -/
theorem nonAuto_neg_existsUnique_of_bound (lam : ℂ) (hlam : 1 < ‖lam‖)
    (ν : ℝ) (hν0 : 0 < ν) (hν : ν < ‖lam‖) (M : ℝ) (hM : 0 ≤ M) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (hcoeff : ∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ M * ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ M * ν ^ ‖z‖))
    (α : ℂ) :
    ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (1 + ∑ k ∈ Finset.Icc 1 q,
        b k * y ^ k : TauCeti.RiemannSurface.MeromorphicFunction ℂ) ≠ 0 ∧
      TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y =
        (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
          ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) /
        (1 + ∑ k ∈ Finset.Icc 1 q, b k * y ^ k) ∧
      ∀ σ > 0, Tendsto (fun z ↦ y.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (by linarith)
  have hstrip : ∀ σ : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ y₀ : ℂ → ℂ, 0 < σ →
      AnalyticOnNhd ℂ y₀ (negStrip (ρ + 1) σ) ∧
      (∀ z ∈ negStrip (ρ + 1) σ, y₀ (z + 1) = nonAutoStep lam p q a b z (y₀ z)) ∧
      (∀ z ∈ negStrip (ρ + 1) σ,
        (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞) ∧ (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞)) ∧
      (∀ z ∈ negStrip (ρ + 1) σ,
        1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * y₀ z ^ k ≠ 0) ∧
      (∀ z ∈ negStrip (ρ + 1) σ, ‖y₀ z * lam ^ (-z) - α‖ ≤ 1) ∧
      Tendsto (fun z ↦ y₀ z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
    intro σ
    by_cases hσ : 0 < σ
    · obtain ⟨ρ_c, ρ, _, _, hρc, hρ_pos, hρ_c, hK⟩ :=
        exists_neg_rho_of_bound hlam hν hσ hcoeff α 1
      obtain ⟨w, hw_an, hw_b, hw_den, hw_step, hw_lim, _⟩ :=
        negStrip_ball_solution hlam hν0 hν hM hρc hρ_pos hρ_c α hK
      let y₀ : ℂ → ℂ := fun z ↦ lam ^ z * w z
      have hcan : ∀ z : ℂ, y₀ z * lam ^ (-z) = w z := fun z ↦ by
        dsimp [y₀]
        rw [mul_comm (lam ^ z), mul_assoc, ← Complex.cpow_add _ _ hlam0, add_neg_cancel,
          Complex.cpow_zero, mul_one]
      have hsub_ρ : negStrip (ρ + 1) σ ⊆ negStrip ρ σ := fun _ hz ↦ by
        rw [mem_negStrip_iff] at hz ⊢; exact ⟨by linarith [hz.1], hz.2⟩
      refine ⟨ρ, hρ_pos, y₀, fun _ ↦ ⟨?_, hw_step, ?_, ?_, ?_, by simpa [hcan] using hw_lim⟩⟩
      · exact ((analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id).mul hw_an).mono hsub_ρ
      · intro z hz
        have hzc := negStrip_mono hρc le_rfl (hsub_ρ hz)
        exact ⟨fun j hj ↦ ((hρ_c z hzc).1 j hj).1, fun k hk ↦ ((hρ_c z hzc).2 k hk).1⟩
      · exact fun z hz ↦ hw_den z (hsub_ρ hz)
      · exact fun z hz ↦ by rw [hcan z]; exact hw_b z (hsub_ρ hz)
    · exact ⟨1, zero_lt_one, fun _ ↦ 0, fun h ↦ absurd h hσ⟩
  choose ρ_fn hρ_pos yStrip hy_data using hstrip
  have hy_compat : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ ≤ σ₂ →
      ∃ ρ₀ ≥ max (ρ_fn σ₁ + 1) (ρ_fn σ₂ + 1),
        ∀ z ∈ negStrip ρ₀ σ₁, yStrip σ₁ z = yStrip σ₂ z := by
    intro σ₁ σ₂ hσ₁ hσ₁₂
    have hσ₂ : 0 < σ₂ := lt_of_lt_of_le hσ₁ hσ₁₂
    obtain ⟨ρ_c, ρ₀, _, hρ₀_ge, hρ₀_c, hρ₀_pos, hρ_c, hK₀⟩ :=
      exists_neg_rho_of_bound hlam hν hσ₁ hcoeff α (max (ρ_fn σ₁ + 1) (ρ_fn σ₂ + 1))
    obtain ⟨w, _, _, _, _, _, hw_uniq⟩ :=
      negStrip_ball_solution hlam hν0 hν hM hρ₀_c hρ₀_pos hρ_c α hK₀
    have hsub₁ : negStrip ρ₀ σ₁ ⊆ negStrip (ρ_fn σ₁ + 1) σ₁ :=
      negStrip_mono (le_trans (le_max_left _ _) hρ₀_ge) le_rfl
    have hsub₂ : negStrip ρ₀ σ₁ ⊆ negStrip (ρ_fn σ₂ + 1) σ₂ :=
      negStrip_mono (le_trans (le_max_right _ _) hρ₀_ge) hσ₁₂
    have hcan : ∀ (g : ℂ → ℂ) (z : ℂ), lam ^ z * (g z * lam ^ (-z)) = g z := fun g z ↦ by
      rw [mul_left_comm, ← Complex.cpow_add _ _ hlam0, add_neg_cancel, Complex.cpow_zero, mul_one]
    have hflt : stripNegFilter σ₁ ≤ stripNegFilter σ₂ := by
      rw [stripNegFilter_def, stripNegFilter_def]
      exact inf_le_inf_left _ (Filter.principal_mono.mpr fun z hz ↦
        mem_horizStrip_iff.mpr (lt_of_lt_of_le (mem_horizStrip_iff.mp hz) hσ₁₂))
    have heq₁ := hw_uniq (fun z ↦ yStrip σ₁ z * lam ^ (-z))
      (((hy_data σ₁ hσ₁).1.mono hsub₁).mul
        (analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id.neg))
      (fun z hz ↦ (hy_data σ₁ hσ₁).2.2.2.2.1 z (hsub₁ hz))
      (fun z hz ↦ by
        rw [hcan (yStrip σ₁), hcan (yStrip σ₁)]; exact (hy_data σ₁ hσ₁).2.1 z (hsub₁ hz))
      (hy_data σ₁ hσ₁).2.2.2.2.2
    have heq₂ := hw_uniq (fun z ↦ yStrip σ₂ z * lam ^ (-z))
      (((hy_data σ₂ hσ₂).1.mono hsub₂).mul
        (analyticOnNhd_const_cpow hlam0 fun _ _ ↦ analyticAt_id.neg))
      (fun z hz ↦ (hy_data σ₂ hσ₂).2.2.2.2.1 z (hsub₂ hz))
      (fun z hz ↦ by
        rw [hcan (yStrip σ₂), hcan (yStrip σ₂)]; exact (hy_data σ₂ hσ₂).2.1 z (hsub₂ hz))
      ((hy_data σ₂ hσ₂).2.2.2.2.2.mono_left hflt)
    refine ⟨ρ₀, hρ₀_ge, fun z hz ↦ ?_⟩
    rw [← hcan (yStrip σ₁) z, ← hcan (yStrip σ₂) z]
    exact congrArg (lam ^ z * ·) ((heq₁ hz).trans (heq₂ hz).symm)
  obtain ⟨y, hy_den, hy_eq, hy_strip⟩ :=
    exists_meromorphicFunction_nonautonomous_of_strips lam p q a b (fun σ ↦ ρ_fn σ + 1) yStrip
      (fun σ hσ ↦ (hy_data σ hσ).1)
      (fun σ hσ ↦ (hy_data σ hσ).2.1)
      hy_compat
      (fun σ hσ ↦ (hy_data σ hσ).2.2.1)
      (fun σ hσ ↦ (hy_data σ hσ).2.2.2.1)
  have hy_lim : ∀ σ > 0,
      Tendsto (fun z ↦ y.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) := by
    intro σ hσ
    obtain ⟨ρ', _, hρ'⟩ := hy_strip σ hσ
    have hev : (fun z ↦ y.finitePart z * lam ^ (-z)) =ᶠ[stripNegFilter σ]
        fun z ↦ yStrip σ z * lam ^ (-z) := by
      rw [Filter.EventuallyEq, eventually_stripNegFilter_iff]
      refine ⟨max ρ' 1, by positivity, fun z hz ↦ ?_⟩
      rw [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
        (hρ' z (negStrip_mono (le_max_left _ _) le_rfl hz))]
    exact (hy_data σ hσ).2.2.2.2.2.congr' hev.symm
  refine ⟨y, ⟨hy_den, hy_eq, hy_lim⟩, fun y' ⟨_, hy'_eq, hy'_lim⟩ ↦ ?_⟩
  exact nonAuto_neg_eq_of_tendsto_strip lam hlam ν hν0 hν M hM p q a b hcoeff α 1 zero_lt_one
    hy'_eq hy_eq (hy'_lim 1 zero_lt_one) (hy_lim 1 zero_lt_one)

/-- Theorem 2.2 (`HalburdKLM.tex:189-199`): for `1 < ‖lam‖` and `0 < ν < ‖lam‖`, if the
meromorphic coefficients `a_j, b_k` satisfy `‖a_j(z)‖ ≤ ν ^ ‖z‖` and `‖b_k(z)‖ ≤ ν ^ ‖z‖` on
`negStrip ρ σ` (`D(ρ, σ)`), then for every `α : ℂ` equation `(2.1)` has a unique global
meromorphic solution `y` satisfying `y(z) * lam ^ (-z) → α` along `stripNegFilter σ`. -/
theorem th2_2 (lam : ℂ) (hlam : 1 < ‖lam‖) (ν : ℝ) (hν0 : 0 < ν) (hν : ν < ‖lam‖)
    (p q : ℕ) (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (hcoeff : ∀ σ > 0, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞ ∧ ‖(a j).finitePart z‖ ≤ ν ^ ‖z‖) ∧
      (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞ ∧ ‖(b k).finitePart z‖ ≤ ν ^ ‖z‖))
    (α : ℂ) :
    ∃! y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (1 + ∑ k ∈ Finset.Icc 1 q,
        b k * y ^ k : TauCeti.RiemannSurface.MeromorphicFunction ℂ) ≠ 0 ∧
      TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y =
        (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
          ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) /
        (1 + ∑ k ∈ Finset.Icc 1 q, b k * y ^ k) ∧
      ∀ σ > 0, Tendsto (fun z ↦ y.finitePart z * lam ^ (-z)) (stripNegFilter σ) (𝓝 α) :=
  nonAuto_neg_existsUnique_of_bound lam hlam ν hν0 hν 1 zero_le_one p q a b
    (by simpa only [one_mul] using hcoeff) α

end LeftStripAndGlobal

end Papers.arxiv_2502_03955
