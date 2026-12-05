/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.IntermittentRatchetQualitative

/-!
# Intermittent Piecewise-Linear Potential: Fig. 5 Joint Regimes and Fig. 6 Non-Monotonicity

Formalization of the qualitative analytical properties in Section 4.2 (`\label{ss:intermittent}`,
lines 608--609 and 622--625, Figures 5 and 6) of Sezik, Knight, Alston, Roberts, Bertrand,
Pruessner, and Cocconi, *Conditional splitting probabilities for hidden-state inference in
drift-diffusive processes* (arXiv:2508.07386):

1. Repulsive-potential (`h = 5 > 0`) joint crossover (`main.tex:608`, Fig. 5a--c):
   `\pi_1(x, 1) > \pi_1(x, 0)` for `x < a` flipping to `\pi_1(x, 1) < \pi_1(x, 0)` for `x > a`
   beyond the crossover, verified across `a ∈ {-3 / 2, 0, 3 / 2}`.
2. Confining-potential (`h = -5 < 0`) off-phase exit dominance and marginal escape shift
   (`main.tex:609`, Fig. 5d--f): `\pi_1(0, y_0) < \pi_0(0, y_0)` for `y_0 ∈ {true, false}` and
   decrease of `marginalSplit ... .left 0 y_0` as `a` moves toward `L / 2`.
3. Non-monotonicity of `a ↦ \Pi(\mathrm{on} \mid -L / 2, x = 0)` on `(-L / 2, L / 2)` for both
   fixed `h = -5 < 0` (`main.tex:622--623`, Fig. 6) and fixed `h = 5 > 0` (`main.tex:624--625`,
   Fig. 6), together with a nonzero-`h` conditional non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2508.07386».ratchet_fig5_pos_h_crossover`,
  `Papers.«arxiv-2508.07386».ratchet_fig5_neg_h_off_dominance_and_marginal`,
  `Papers.«arxiv-2508.07386».ratchet_fig6_neg_h_nonmonotone`,
  `Papers.«arxiv-2508.07386».ratchet_fig6_pos_h_nonmonotone`,
  `Papers.«arxiv-2508.07386».exists_intermittentRatchet_fig5_fig6_witness`.

## Source correspondence

* `main.tex` (`\label{ss:intermittent}`, lines 608--609,
  622--625, Figs. 5--6).

## Formalization notes

See `README.md#formalization-notes` (Section 6) and `RatchetErrataCounterexamples.lean` for
the unrestricted `h < 0` `< 1 / 2` counterexample at asymmetric apex `a ∈ (-L / 2, 0)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma sum_bool_regimes (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by simp

/-! ### 1. Exact Degree-10 Bernstein Piecewise Comparison Verifier -/

private def bernBasis (n j : ℕ) (w : ℝ) : ℝ :=
  (Nat.choose n j : ℝ) * w ^ j * (1 - w) ^ (n - j)

private def bernPoly (n : ℕ) (c : Fin (n + 1) → ℝ) (w : ℝ) : ℝ :=
  ∑ j : Fin (n + 1), c j * bernBasis n j w

private def bernD1 {α : Type*} [Ring α] (n : ℕ) (c : Fin (n + 1) → α)
    (j : Fin (n + 1)) : α :=
  (if hj : 0 < (j : ℕ) then (j : α) * (c j - c ⟨j - 1, by omega⟩) else 0) +
    (if hj : (j : ℕ) < n then ((n - (j : ℕ) : ℕ) : α) * (c ⟨j + 1, by omega⟩ - c j) else 0)

private lemma bernD1_intCast (n : ℕ) (c : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    ((bernD1 n c j : ℤ) : ℝ) = bernD1 n (fun i ↦ (c i : ℝ)) j := by
  simp only [bernD1]; split_ifs <;> push_cast <;> ring

private lemma contDiff_bernPoly (n : ℕ) (c : Fin (n + 1) → ℝ) :
    ContDiff ℝ 2 (bernPoly n c) := by
  unfold bernPoly bernBasis
  exact ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow _)).mul
      ((contDiff_const.sub contDiff_id).pow _))

private lemma bernPoly_zero (n : ℕ) (c : Fin (n + 1) → ℝ) : bernPoly n c 0 = c 0 := by
  unfold bernPoly
  rw [Fin.sum_univ_succ]
  simp [bernBasis, Fin.val_succ, zero_pow (Nat.succ_ne_zero _)]

private lemma bernPoly_one (n : ℕ) (c : Fin (n + 1) → ℝ) :
    bernPoly n c 1 = c (Fin.last n) := by
  unfold bernPoly
  rw [Fin.sum_univ_castSucc]
  have hz : ∀ k : Fin n, bernBasis n k.castSucc 1 = 0 := fun k ↦ by
    simp [bernBasis, sub_self, zero_pow (Nat.sub_ne_zero_of_lt k.isLt)]
  simp only [Fin.val_last, hz, mul_zero, Finset.sum_const_zero, zero_add]
  simp [bernBasis]

private lemma bernPoly_nonneg_of_nonneg (n : ℕ) {c : Fin (n + 1) → ℝ}
    (hc : ∀ j, 0 ≤ c j) {w : ℝ} (hw : w ∈ Icc 0 1) : 0 ≤ bernPoly n c w := by
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) ?_
  have hw0 : 0 ≤ w := hw.1
  have hw1 : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  unfold bernBasis
  positivity

private lemma bernBasis_elevate (m : ℕ) (k : Fin (m + 1)) (w : ℝ) :
    ((m + 1 : ℕ) : ℝ) * bernBasis m k w =
      ((k + 1 : ℕ) : ℝ) * bernBasis (m + 1) (k + 1) w +
        ((m + 1 - k : ℕ) : ℝ) * bernBasis (m + 1) k w := by
  have h1 : (m + 1) * Nat.choose m k = Nat.choose (m + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq m k
  have h2 : (m + 1) * Nat.choose m k = (m + 1 - k) * Nat.choose (m + 1) k :=
    calc (m + 1) * Nat.choose m k = Nat.choose m k * (m + 1) := mul_comm _ _
      _ = Nat.choose (m + 1) k * (m + 1 - k) := Nat.choose_mul_succ_eq m k
      _ = (m + 1 - k) * Nat.choose (m + 1) k := mul_comm _ _
  have h1R : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
      ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) := by
    exact_mod_cast h1.trans (mul_comm _ _)
  have h2R : ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) =
      ((m + 1 - k : ℕ) : ℝ) * (Nat.choose (m + 1) k : ℝ) := by exact_mod_cast h2
  have hk_le : (k : ℕ) ≤ m := Nat.le_of_lt_succ k.isLt
  have hsub1 : m + 1 - ((k : ℕ) + 1) = m - k := by omega
  have hsub2 : m + 1 - (k : ℕ) = (m - k) + 1 := by omega
  have hpow1 : w ^ ((k : ℕ) + 1) = w ^ (k : ℕ) * w := pow_succ w k
  have hpow2 : (1 - w) ^ (m + 1 - (k : ℕ)) = (1 - w) ^ (m - k) * (1 - w) := by
    rw [hsub2, pow_succ]
  unfold bernBasis
  rw [hsub1, hpow1, hpow2]
  calc ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * w ^ (k : ℕ) * (1 - w) ^ (m - k))
      = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * w ^ (k : ℕ) * (1 - w) ^ (m - k) *
          (w + (1 - w)) := by ring
    _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * (w ^ (k : ℕ) * w) * (1 - w) ^ (m - k) +
          (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * w ^ (k : ℕ) *
            ((1 - w) ^ (m - k) * (1 - w)) := by ring
    _ = ((k + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * (w ^ (k : ℕ) * w) *
            (1 - w) ^ (m - k)) +
          ((m + 1 - k : ℕ) : ℝ) * ((Nat.choose (m + 1) k : ℝ) * w ^ (k : ℕ) *
            ((1 - w) ^ (m - k) * (1 - w))) := by
        conv_lhs => arg 1; rw [h1R]
        conv_lhs => arg 2; rw [h2R]
        ring

private lemma hasDerivAt_bernBasis (m : ℕ) (j : Fin (m + 2)) (w : ℝ) :
    HasDerivAt (fun t ↦ bernBasis (m + 1) j t)
      ((if 0 < (j : ℕ) then ((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w else 0) -
        (if (j : ℕ) < m + 1 then ((m + 1 : ℕ) : ℝ) * bernBasis m j w else 0)) w := by
  have hf1 : HasDerivAt (fun t ↦ (Nat.choose (m + 1) j : ℝ) * t ^ (j : ℕ))
      ((Nat.choose (m + 1) j : ℝ) * ((j : ℝ) * w ^ ((j : ℕ) - 1))) w :=
    (hasDerivAt_pow (j : ℕ) w).const_mul _
  have hf2 : HasDerivAt (fun t ↦ (1 - t) ^ (m + 1 - (j : ℕ)))
      (-(((m + 1 - (j : ℕ) : ℕ) : ℝ) * (1 - w) ^ (m + 1 - (j : ℕ) - 1))) w := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℝ)).fun_sub (hasDerivAt_id w)
    exact (hlin.pow (m + 1 - (j : ℕ))).congr_deriv (by ring)
  have hmul : HasDerivAt (fun t ↦ bernBasis (m + 1) j t)
      (((Nat.choose (m + 1) j : ℝ) * ((j : ℝ) * w ^ ((j : ℕ) - 1))) *
          (1 - w) ^ (m + 1 - (j : ℕ)) +
        ((Nat.choose (m + 1) j : ℝ) * w ^ (j : ℕ)) *
          (-(((m + 1 - (j : ℕ) : ℕ) : ℝ) * (1 - w) ^ (m + 1 - (j : ℕ) - 1)))) w := by
    simpa [bernBasis] using hf1.fun_mul hf2
  refine hmul.congr_deriv ?_
  have hterm1 : (Nat.choose (m + 1) j : ℝ) * ((j : ℝ) * w ^ ((j : ℕ) - 1)) *
      (1 - w) ^ (m + 1 - (j : ℕ)) =
      if 0 < (j : ℕ) then ((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w else 0 := by
    split_ifs with hj
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have hch : Nat.choose (m + 1) (k + 1) * (k + 1) = (m + 1) * Nat.choose m k :=
        (Nat.add_one_mul_choose_eq m k).symm
      have hchR : (Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hk, Nat.add_one_sub_one, hsub]
      unfold bernBasis
      calc (Nat.choose (m + 1) (k + 1) : ℝ) * ((↑(k + 1) : ℝ) * w ^ k) * (1 - w) ^ (m - k)
          = ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * w ^ k *
              (1 - w) ^ (m - k) := by ring
        _ = ((m + 1 : ℕ) : ℝ) * ((Nat.choose m k : ℝ) * w ^ k * (1 - w) ^ (m - k)) := by
            rw [hchR]; ring
    · have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hj
      simp [hj0]
  have hterm2 : -((Nat.choose (m + 1) j : ℝ) * w ^ (j : ℕ) *
      (((m + 1 - (j : ℕ) : ℕ) : ℝ) * (1 - w) ^ (m + 1 - (j : ℕ) - 1))) =
      -(if (j : ℕ) < m + 1 then ((m + 1 : ℕ) : ℝ) * bernBasis m j w else 0) := by
    split_ifs with hj
    · have hch : Nat.choose (m + 1) j * (m + 1 - j) = Nat.choose m j * (m + 1) :=
        (Nat.choose_mul_succ_eq m j).symm
      have hchR : (Nat.choose (m + 1) j : ℝ) * ((m + 1 - (j : ℕ) : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
        exact_mod_cast hch.trans (mul_comm _ _)
      have hsub : m + 1 - (j : ℕ) - 1 = m - (j : ℕ) := by omega
      rw [hsub]
      unfold bernBasis
      calc -((Nat.choose (m + 1) j : ℝ) * w ^ (j : ℕ) *
              (((m + 1 - (j : ℕ) : ℕ) : ℝ) * (1 - w) ^ (m - (j : ℕ))))
          = -(((Nat.choose (m + 1) j : ℝ) * ((m + 1 - (j : ℕ) : ℕ) : ℝ)) *
              w ^ (j : ℕ) * (1 - w) ^ (m - (j : ℕ))) := by ring
        _ = -(((m + 1 : ℕ) : ℝ) * ((Nat.choose m j : ℝ) * w ^ (j : ℕ) *
              (1 - w) ^ (m - (j : ℕ)))) := by rw [hchR]; ring
    · have hsub0 : m + 1 - (j : ℕ) = 0 := by omega
      simp [hsub0]
  linarith

private lemma hasDerivAt_bernPoly (m : ℕ) (c : Fin (m + 2) → ℝ) (w : ℝ) :
    HasDerivAt (bernPoly (m + 1) c) (bernPoly (m + 1) (bernD1 (m + 1) c) w) w := by
  have hs : HasDerivAt (bernPoly (m + 1) c)
      (∑ j : Fin (m + 2), c j *
        ((if 0 < (j : ℕ) then ((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w else 0) -
         (if (j : ℕ) < m + 1 then ((m + 1 : ℕ) : ℝ) * bernBasis m j w else 0))) w :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_bernBasis m j w).const_mul (c j)
  refine hs.congr_deriv ?_
  have hsub_sum : (∑ j : Fin (m + 2), c j *
        ((if 0 < (j : ℕ) then ((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w else 0) -
         (if (j : ℕ) < m + 1 then ((m + 1 : ℕ) : ℝ) * bernBasis m j w else 0))) =
      (∑ j : Fin (m + 2), if 0 < (j : ℕ) then
          c j * (((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w) else 0) -
        (∑ j : Fin (m + 2), if (j : ℕ) < m + 1 then
          c j * (((m + 1 : ℕ) : ℝ) * bernBasis m j w) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hs1 : (∑ j : Fin (m + 2), if 0 < (j : ℕ) then
        c j * (((m + 1 : ℕ) : ℝ) * bernBasis m (j - 1) w) else 0) =
      ∑ k : Fin (m + 1), c k.succ * (((m + 1 : ℕ) : ℝ) * bernBasis m k w) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd (Nat.succ_pos (k : ℕ)) h
  have hs2 : (∑ j : Fin (m + 2), if (j : ℕ) < m + 1 then
        c j * (((m + 1 : ℕ) : ℝ) * bernBasis m j w) else 0) =
      ∑ k : Fin (m + 1), c k.castSucc * (((m + 1 : ℕ) : ℝ) * bernBasis m k w) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (m + 1) : ℕ) < m + 1) := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · exact absurd k.isLt h
  have hd_mid : (∑ k : Fin (m + 1), (c k.succ - c k.castSucc) *
        (((m + 1 : ℕ) : ℝ) * bernBasis m k w)) =
      bernPoly (m + 1) (bernD1 (m + 1) c) w := by
    have hsplit : (∑ k : Fin (m + 1), (c k.succ - c k.castSucc) *
          (((m + 1 : ℕ) : ℝ) * bernBasis m k w)) =
        (∑ k : Fin (m + 1), ((k + 1 : ℕ) : ℝ) * (c k.succ - c k.castSucc) *
            bernBasis (m + 1) (k + 1) w) +
          (∑ k : Fin (m + 1), ((m + 1 - k : ℕ) : ℝ) * (c k.succ - c k.castSucc) *
            bernBasis (m + 1) k w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bernBasis_elevate m k w]; ring
    have ha1 : (∑ k : Fin (m + 1), ((k + 1 : ℕ) : ℝ) * (c k.succ - c k.castSucc) *
          bernBasis (m + 1) (k + 1) w) =
        ∑ j : Fin (m + 2), (if hj : 0 < (j : ℕ) then
          (j : ℝ) * (c j - c ⟨j - 1, by omega⟩) else 0) * bernBasis (m + 1) j w := by
      symm; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · have hc0 : c ⟨(k.succ : ℕ) - 1, by omega⟩ = c k.castSucc :=
          congrArg c (Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc]))
        rw [hc0]; simp [Fin.val_succ]
      · exact absurd (Nat.succ_pos k) h
    have ha2 : (∑ k : Fin (m + 1), ((m + 1 - k : ℕ) : ℝ) * (c k.succ - c k.castSucc) *
          bernBasis (m + 1) k w) =
        ∑ j : Fin (m + 2), (if hj : (j : ℕ) < m + 1 then
          ((m + 1 - (j : ℕ) : ℕ) : ℝ) * (c ⟨j + 1, by omega⟩ - c j) else 0) *
          bernBasis (m + 1) j w := by
      symm; rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last (m + 1) : ℕ) < m + 1) := by simp
      rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlast), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · have hc1 : c ⟨(k.castSucc : ℕ) + 1, by omega⟩ = c k.succ :=
          congrArg c (Fin.ext (by simp [Fin.val_castSucc, Fin.val_succ]))
        rw [hc1]; simp [Fin.val_castSucc]
      · exact absurd k.isLt h
    rw [hsplit, ha1, ha2, ← Finset.sum_add_distrib]
    unfold bernPoly bernD1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub_sum, hs1, hs2, ← Finset.sum_sub_distrib]
  calc (∑ k : Fin (m + 1), (c k.succ * (((m + 1 : ℕ) : ℝ) * bernBasis m k w) -
          c k.castSucc * (((m + 1 : ℕ) : ℝ) * bernBasis m k w)))
      = ∑ k : Fin (m + 1), (c k.succ - c k.castSucc) *
          (((m + 1 : ℕ) : ℝ) * bernBasis m k w) :=
        Finset.sum_congr rfl fun k _ ↦ by ring
    _ = bernPoly (m + 1) (bernD1 (m + 1) c) w := hd_mid

private structure RatchetBernsteinCert where
  isSub : Bool
  y1 : Bool
  m1 : ℕ
  m2 : ℕ
  h : ℤ
  pOn : Fin 11 → ℤ
  pOff : Fin 11 → ℤ
  qOn : Fin 11 → ℤ
  qOff : Fin 11 → ℤ

private def certSignOk (isSub : Bool) (v : Fin 11 → ℤ) : Bool :=
  (List.finRange 11).all fun j ↦ if isSub then decide (0 ≤ v j) else decide (v j ≤ 0)

private lemma certSignOk_iff (isSub : Bool) (v : Fin 11 → ℤ) :
    certSignOk isSub v = true ↔ ∀ j : Fin 11, if isSub then 0 ≤ v j else v j ≤ 0 := by
  simp only [certSignOk, List.all_eq_true, List.mem_finRange, forall_true_left]
  constructor <;> intro h j <;> have hj := h j <;> cases isSub <;> simpa using hj

private def checkBernsteinCert (c : RatchetBernsteinCert) : Bool :=
  let S : ℤ := 1000000
  let pOn1 := bernD1 10 c.pOn
  let pOn2 := bernD1 10 pOn1
  let pOff2 := bernD1 10 (bernD1 10 c.pOff)
  let qOn1 := bernD1 10 c.qOn
  let qOn2 := bernD1 10 qOn1
  let qOff2 := bernD1 10 (bernD1 10 c.qOff)
  let m1z : ℤ := c.m1
  let m2z : ℤ := c.m2
  decide (0 < c.m1) && decide (0 < c.m2) && decide (c.m1 + c.m2 = 8) &&
    decide (c.pOn 0 = c.qOn 0) && decide (c.pOff 0 = c.qOff 0) &&
    decide (m2z * (c.pOn 1 - c.pOn 0) + m1z * (c.qOn 1 - c.qOn 0) = 0) &&
    decide (m2z * (c.pOff 1 - c.pOff 0) + m1z * (c.qOff 1 - c.qOff 0) = 0) &&
    (if c.isSub then
      decide (c.pOn 10 ≤ if c.y1 then S else 0) &&
        decide (c.pOff 10 ≤ if c.y1 then 0 else S) &&
        decide (c.qOn 10 ≤ 0) && decide (c.qOff 10 ≤ 0)
    else
      decide ((if c.y1 then S else 0) ≤ c.pOn 10) &&
        decide ((if c.y1 then 0 else S) ≤ c.pOff 10) &&
        decide (0 ≤ c.qOn 10) && decide (0 ≤ c.qOff 10)) &&
    certSignOk c.isSub (fun j ↦ 4 * pOn2 j + 4 * c.h * pOn1 j + m1z ^ 2 * (c.pOff j - c.pOn j)) &&
    certSignOk c.isSub (fun j ↦ 4 * pOff2 j + m1z ^ 2 * (c.pOn j - c.pOff j)) &&
    certSignOk c.isSub (fun j ↦ 4 * qOn2 j + 4 * c.h * qOn1 j + m2z ^ 2 * (c.qOff j - c.qOn j)) &&
    certSignOk c.isSub (fun j ↦ 4 * qOff2 j + m2z ^ 2 * (c.qOn j - c.qOff j))

private noncomputable def certEval (c : RatchetBernsteinCert) (x : ℝ) (y₀ : Bool) : ℝ :=
  let a : ℝ := ((c.m1 : ℝ) - 4) / 2
  if x ≤ a then
    bernPoly 10 (fun j ↦ ((if y₀ then c.pOn j else c.pOff j) : ℝ)) (2 * (a - x) / c.m1) / 1000000
  else
    bernPoly 10 (fun j ↦ ((if y₀ then c.qOn j else c.qOff j) : ℝ)) (2 * (x - a) / c.m2) / 1000000

private def certEvalNum (v : Fin 11 → ℤ) (num den : ℤ) : ℤ :=
  ∑ j : Fin 11, v j * (Nat.choose 10 j : ℤ) * num ^ (j : ℕ) * (den - num) ^ (10 - (j : ℕ))

private lemma bernPoly_div_eq (v : Fin 11 → ℤ) (num : ℤ) {den : ℤ} (hden : (den : ℝ) ≠ 0) :
    bernPoly 10 (fun j ↦ (v j : ℝ)) ((num : ℝ) / (den : ℝ)) / 1000000 =
      (certEvalNum v num den : ℝ) / (1000000 * (den : ℝ) ^ 10) := by
  unfold bernPoly bernBasis certEvalNum
  push_cast
  have hterm : ∀ j : Fin 11,
      (v j : ℝ) * ((Nat.choose 10 j : ℝ) * ((num : ℝ) / (den : ℝ)) ^ (j : ℕ) *
        (1 - (num : ℝ) / (den : ℝ)) ^ (10 - (j : ℕ))) =
      ((v j : ℝ) * (Nat.choose 10 j : ℝ) * (num : ℝ) ^ (j : ℕ) *
        ((den : ℝ) - (num : ℝ)) ^ (10 - (j : ℕ))) / (den : ℝ) ^ 10 := fun j ↦ by
    have hj : (j : ℕ) + (10 - (j : ℕ)) = 10 := by omega
    rw [div_pow, show (1 - (num : ℝ) / (den : ℝ)) = ((den : ℝ) - num) / den by
      field_simp, div_pow]
    calc (v j : ℝ) * ((Nat.choose 10 j : ℝ) * ((num : ℝ) ^ (j : ℕ) / (den : ℝ) ^ (j : ℕ)) *
            (((den : ℝ) - num) ^ (10 - (j : ℕ)) / (den : ℝ) ^ (10 - (j : ℕ))))
        = ((v j : ℝ) * (Nat.choose 10 j : ℝ) * (num : ℝ) ^ (j : ℕ) *
            ((den : ℝ) - num) ^ (10 - (j : ℕ))) /
            ((den : ℝ) ^ (j : ℕ) * (den : ℝ) ^ (10 - (j : ℕ))) := by ring
      _ = _ := by rw [← pow_add, hj]
  simp_rw [hterm, ← Finset.sum_div]
  ring

private lemma bernD2_intCast (n : ℕ) (c : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    bernD1 n (bernD1 n (fun i ↦ (c i : ℝ))) j = ((bernD1 n (bernD1 n c) j : ℤ) : ℝ) := by
  rw [show (bernD1 n fun i ↦ (c i : ℝ)) = fun i ↦ ((bernD1 n c i : ℤ) : ℝ) from
    funext fun i ↦ (bernD1_intCast n c i).symm]
  exact (bernD1_intCast n (bernD1 n c) j).symm

private lemma ratchetLeft_bound_of_cert (c : RatchetBernsteinCert)
    (hc : checkBernsteinCert c = true) :
    ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y₀ : Bool,
      if c.isSub then
        certEval c x y₀ ≤ ratchetJointLeft 1 1 4 (((c.m1 : ℝ) - 4) / 2) c.h c.y1 x y₀
      else
        ratchetJointLeft 1 1 4 (((c.m1 : ℝ) - 4) / 2) c.h c.y1 x y₀ ≤ certEval c x y₀ := by
  simp only [checkBernsteinCert, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1_pos, hm2_pos⟩, hm_sum⟩, hpqOn⟩, hpqOff⟩, hglOn⟩, hglOff⟩,
    hbc⟩, hL1On⟩, hL1Off⟩, hL2On⟩, hL2Off⟩ := hc
  have hm1_ne : (c.m1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm1_pos.ne'
  have hm2_ne : (c.m2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm2_pos.ne'
  let a : ℝ := ((c.m1 : ℝ) - 4) / 2
  have ha : a ∈ Ioo (-4 / 2 : ℝ) (4 / 2) := by
    have h1 : (0 : ℝ) < c.m1 := Nat.cast_pos.mpr hm1_pos
    have h2 : (c.m1 : ℝ) < 8 := by exact_mod_cast (by omega : c.m1 < 8)
    constructor <;> dsimp [a] <;> linarith
  have hLa : (4 : ℝ) / 2 + a = (c.m1 : ℝ) / 2 := by dsimp [a]; ring
  have hRa : (4 : ℝ) / 2 - a = (c.m2 : ℝ) / 2 := by
    have hs : (c.m1 : ℝ) + c.m2 = 8 := by exact_mod_cast hm_sum
    dsimp [a]; linarith
  let pR : Bool → Fin 11 → ℝ := fun y₀ j ↦ ((if y₀ then c.pOn j else c.pOff j : ℤ) : ℝ)
  let qR : Bool → Fin 11 → ℝ := fun y₀ j ↦ ((if y₀ then c.qOn j else c.qOff j : ℤ) : ℝ)
  let w1 : ℝ → ℝ := fun x ↦ 2 * (a - x) / c.m1
  let w2 : ℝ → ℝ := fun x ↦ 2 * (x - a) / c.m2
  let u1 : ℝ → Bool → ℝ := fun x y₀ ↦ bernPoly 10 (pR y₀) (w1 x) / 1000000
  let u2 : ℝ → Bool → ℝ := fun x y₀ ↦ bernPoly 10 (qR y₀) (w2 x) / 1000000
  have hw1_cd : ContDiff ℝ 2 w1 :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _
  have hw2_cd : ContDiff ℝ 2 w2 :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _
  have hu1_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u1 x y₀) := fun y₀ ↦
    ((contDiff_bernPoly 10 (pR y₀)).comp hw1_cd).div_const _
  have hu2_cd : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u2 x y₀) := fun y₀ ↦
    ((contDiff_bernPoly 10 (qR y₀)).comp hw2_cd).div_const _
  have hw1_hd : ∀ x, HasDerivAt w1 (-2 / c.m1) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (a - t)) (-2) x := by
      simpa using ((hasDerivAt_const x a).fun_sub (hasDerivAt_id x)).const_mul 2
    exact (hlin.div_const (c.m1 : ℝ)).congr_deriv (by ring)
  have hw2_hd : ∀ x, HasDerivAt w2 (2 / c.m2) x := fun x ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - a)) 2 x := by
      simpa using ((hasDerivAt_id x).fun_sub (hasDerivAt_const x a)).const_mul 2
    exact (hlin.div_const (c.m2 : ℝ)).congr_deriv (by ring)
  have hu1_hd1 : ∀ y₀ x, HasDerivAt (fun t ↦ u1 t y₀)
      ((-2 / c.m1) * bernPoly 10 (bernD1 10 (pR y₀)) (w1 x) / 1000000) x := fun y₀ x ↦ by
    have hcomp := (hasDerivAt_bernPoly 9 (pR y₀) (w1 x)).comp x (hw1_hd x)
    exact (hcomp.div_const 1000000).congr_deriv (by ring)
  have hu1_hd2 : ∀ y₀ x, HasDerivAt (deriv (fun t ↦ u1 t y₀))
      ((4 / (c.m1 : ℝ) ^ 2) * bernPoly 10 (bernD1 10 (bernD1 10 (pR y₀))) (w1 x) / 1000000) x :=
    fun y₀ x ↦ by
    rw [show deriv (fun t ↦ u1 t y₀) = fun t ↦
        (-2 / c.m1) * bernPoly 10 (bernD1 10 (pR y₀)) (w1 t) / 1000000 from
      funext fun t ↦ (hu1_hd1 y₀ t).deriv]
    have hcomp := (hasDerivAt_bernPoly 9 (bernD1 10 (pR y₀)) (w1 x)).comp x (hw1_hd x)
    exact ((hcomp.const_mul (-2 / (c.m1 : ℝ))).div_const 1000000).congr_deriv (by ring)
  have hu2_hd1 : ∀ y₀ x, HasDerivAt (fun t ↦ u2 t y₀)
      ((2 / c.m2) * bernPoly 10 (bernD1 10 (qR y₀)) (w2 x) / 1000000) x := fun y₀ x ↦ by
    have hcomp := (hasDerivAt_bernPoly 9 (qR y₀) (w2 x)).comp x (hw2_hd x)
    exact (hcomp.div_const 1000000).congr_deriv (by ring)
  have hu2_hd2 : ∀ y₀ x, HasDerivAt (deriv (fun t ↦ u2 t y₀))
      ((4 / (c.m2 : ℝ) ^ 2) * bernPoly 10 (bernD1 10 (bernD1 10 (qR y₀))) (w2 x) / 1000000) x :=
    fun y₀ x ↦ by
    rw [show deriv (fun t ↦ u2 t y₀) = fun t ↦
        (2 / c.m2) * bernPoly 10 (bernD1 10 (qR y₀)) (w2 t) / 1000000 from
      funext fun t ↦ (hu2_hd1 y₀ t).deriv]
    have hcomp := (hasDerivAt_bernPoly 9 (bernD1 10 (qR y₀)) (w2 x)).comp x (hw2_hd x)
    exact ((hcomp.const_mul (2 / (c.m2 : ℝ))).div_const 1000000).congr_deriv (by ring)
  have hglue_val : ∀ y₀, u1 a y₀ = u2 a y₀ := fun y₀ ↦ by
    have hw1a : w1 a = 0 := by simp [w1]
    have hw2a : w2 a = 0 := by simp [w2]
    simp only [u1, u2, hw1a, hw2a, bernPoly_zero]
    cases y₀ <;> simp [pR, qR, hpqOn, hpqOff]
  have hglue_deriv : ∀ y₀, deriv (fun t ↦ u1 t y₀) a = deriv (fun t ↦ u2 t y₀) a := fun y₀ ↦ by
    have hw1a : w1 a = 0 := by simp [w1]
    have hw2a : w2 a = 0 := by simp [w2]
    rw [(hu1_hd1 y₀ a).deriv, (hu2_hd1 y₀ a).deriv, hw1a, hw2a, bernPoly_zero, bernPoly_zero]
    have hd0 : ∀ f : Fin 11 → ℝ, bernD1 10 f 0 = 10 * (f 1 - f 0) := fun f ↦ by
      simp [bernD1]
    rw [hd0, hd0]
    have hgl : (c.m2 : ℝ) * (pR y₀ 1 - pR y₀ 0) + (c.m1 : ℝ) * (qR y₀ 1 - qR y₀ 0) = 0 := by
      dsimp only [pR, qR]
      cases y₀
      · exact_mod_cast hglOff
      · exact_mod_cast hglOn
    have hcross : (-2 / (c.m1 : ℝ)) * (10 * (pR y₀ 1 - pR y₀ 0)) =
        (2 / (c.m2 : ℝ)) * (10 * (qR y₀ 1 - qR y₀ 0)) := by
      field_simp; linarith
    rw [hcross]
  have hw1_L : w1 (-4 / 2) = 1 := by
    dsimp only [w1]; change 2 * ((((c.m1 : ℝ) - 4) / 2) - (-4 / 2)) / c.m1 = 1
    field_simp; ring
  have hw2_R : w2 (4 / 2) = 1 := by
    have hs : (c.m1 : ℝ) + c.m2 = 8 := by exact_mod_cast hm_sum
    dsimp only [w2]; change 2 * ((4 / 2 : ℝ) - (((c.m1 : ℝ) - 4) / 2)) / c.m2 = 1
    field_simp; linarith
  have hL1_rew : ∀ x y₀,
      1 * deriv (deriv (fun z ↦ u1 z y₀)) x +
        (if y₀ then -((c.h : ℝ) / ((4 : ℝ) / 2 + a)) else 0) * deriv (fun z ↦ u1 z y₀) x +
        ∑ y', ratchetGenerator 1 y₀ y' * u1 x y' =
      (if y₀ then
        bernPoly 10 (fun j ↦ ((4 * bernD1 10 (bernD1 10 c.pOn) j + 4 * c.h * bernD1 10 c.pOn j +
          (c.m1 : ℤ) ^ 2 * (c.pOff j - c.pOn j) : ℤ) : ℝ)) (w1 x)
      else
        bernPoly 10 (fun j ↦ ((4 * bernD1 10 (bernD1 10 c.pOff) j +
          (c.m1 : ℤ) ^ 2 * (c.pOn j - c.pOff j) : ℤ) : ℝ)) (w1 x)) / (1000000 * (c.m1 : ℝ) ^ 2) :=
    fun x y₀ ↦ by
    rw [(hu1_hd2 y₀ x).deriv, (hu1_hd1 y₀ x).deriv, sum_bool_regimes, hLa]
    have hpT : pR true = fun j ↦ (c.pOn j : ℝ) := rfl
    have hpF : pR false = fun j ↦ (c.pOff j : ℝ) := rfl
    cases y₀
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, ratchetGenerator_apply]
      simp only [u1, hpT, hpF, bernPoly]
      simp_rw [bernD2_intCast 10 c.pOff]
      rw [eq_div_iff (by positivity)]
      simp_rw [add_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; field_simp; ring
    · simp only [↓reduceIte, ratchetGenerator_apply, Bool.true_eq_false]
      simp only [u1, hpT, hpF, bernPoly]
      simp_rw [bernD2_intCast 10 c.pOn, ← bernD1_intCast 10 c.pOn]
      rw [eq_div_iff (by positivity)]
      simp_rw [add_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; field_simp; ring
  have hL2_rew : ∀ x y₀,
      1 * deriv (deriv (fun z ↦ u2 z y₀)) x +
        (if y₀ then (c.h : ℝ) / ((4 : ℝ) / 2 - a) else 0) * deriv (fun z ↦ u2 z y₀) x +
        ∑ y', ratchetGenerator 1 y₀ y' * u2 x y' =
      (if y₀ then
        bernPoly 10 (fun j ↦ ((4 * bernD1 10 (bernD1 10 c.qOn) j + 4 * c.h * bernD1 10 c.qOn j +
          (c.m2 : ℤ) ^ 2 * (c.qOff j - c.qOn j) : ℤ) : ℝ)) (w2 x)
      else
        bernPoly 10 (fun j ↦ ((4 * bernD1 10 (bernD1 10 c.qOff) j +
          (c.m2 : ℤ) ^ 2 * (c.qOn j - c.qOff j) : ℤ) : ℝ)) (w2 x)) / (1000000 * (c.m2 : ℝ) ^ 2) :=
    fun x y₀ ↦ by
    rw [(hu2_hd2 y₀ x).deriv, (hu2_hd1 y₀ x).deriv, sum_bool_regimes, hRa]
    have hqT : qR true = fun j ↦ (c.qOn j : ℝ) := rfl
    have hqF : qR false = fun j ↦ (c.qOff j : ℝ) := rfl
    cases y₀
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, ratchetGenerator_apply]
      simp only [u2, hqT, hqF, bernPoly]
      simp_rw [bernD2_intCast 10 c.qOff]
      rw [eq_div_iff (by positivity)]
      simp_rw [add_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; field_simp; ring
    · simp only [↓reduceIte, ratchetGenerator_apply, Bool.true_eq_false]
      simp only [u2, hqT, hqF, bernPoly]
      simp_rw [bernD2_intCast 10 c.qOn, ← bernD1_intCast 10 c.qOn]
      rw [eq_div_iff (by positivity)]
      simp_rw [add_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; field_simp; ring
  have hw1_mem : ∀ x ∈ Ioo (-4 / 2 : ℝ) a, w1 x ∈ Icc 0 1 := fun x hx ↦ by
    have hm1_p : (0 : ℝ) < c.m1 := Nat.cast_pos.mpr hm1_pos
    rw [mem_Icc]; dsimp only [w1]; rw [le_div_iff₀ hm1_p, div_le_iff₀ hm1_p]
    constructor <;> linarith [hx.1, hx.2, hLa]
  have hw2_mem : ∀ x ∈ Icc a (4 / 2 : ℝ), w2 x ∈ Icc 0 1 := fun x hx ↦ by
    have hm2_p : (0 : ℝ) < c.m2 := Nat.cast_pos.mpr hm2_pos
    rw [mem_Icc]; dsimp only [w2]; rw [le_div_iff₀ hm2_p, div_le_iff₀ hm2_p]
    constructor <;> linarith [hx.1, hx.2, hRa]
  have hcert_eval : ∀ x y₀, certEval c x y₀ = if x ≤ a then u1 x y₀ else u2 x y₀ := fun x y₀ ↦ by
    simp only [certEval, u1, u2, pR, qR, w1, w2]; split_ifs with hxa <;> cases y₀ <;> rfl
  by_cases hsub : c.isSub = true
  · simp only [hsub, ↓reduceIte] at hbc hL1On hL1Off hL2On hL2Off ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc
    rcases hbc with ⟨⟨⟨hbc1, hbc2⟩, hbc3⟩, hbc4⟩
    have hge_zero : ∀ {v : Fin 11 → ℤ}, certSignOk true v = true →
        ∀ j, 0 ≤ (v j : ℝ) := fun hsv j ↦ by
      have hj := (certSignOk_iff true _).mp hsv j
      simp only [↓reduceIte] at hj
      exact_mod_cast hj
    have hsubp := le_ratchetJointLeft_of_piecewise_subsolution (D := 1) (r := 1) (L := 4) (a := a)
      (h := (c.h : ℝ)) one_pos one_pos ha c.y1 hu1_cd hu2_cd
      (fun x hx y₀ ↦ by
        rw [hL1_rew x y₀]
        refine div_nonneg ?_ (by positivity)
        cases y₀
        · exact bernPoly_nonneg_of_nonneg 10 (hge_zero hL1Off) (hw1_mem x hx)
        · exact bernPoly_nonneg_of_nonneg 10 (hge_zero hL1On) (hw1_mem x hx))
      (fun x hx y₀ ↦ by
        rw [hL2_rew x y₀]
        refine div_nonneg ?_ (by positivity)
        cases y₀
        · exact bernPoly_nonneg_of_nonneg 10 (hge_zero hL2Off) (hw2_mem x hx)
        · exact bernPoly_nonneg_of_nonneg 10 (hge_zero hL2On) (hw2_mem x hx))
      hglue_val hglue_deriv
      (fun y₀ ↦ by
        simp only [u1, hw1_L, bernPoly_one, pR, Fin.last]
        rw [div_le_iff₀ (by norm_num)]
        cases y₀ <;> by_cases hy : c.y1 = true
        · simp only [hy, Bool.true_eq_false, ↓reduceIte] at hbc2 ⊢; norm_num; exact_mod_cast hbc2
        · have hyf : c.y1 = false := Bool.eq_false_iff.mpr hy
          simp only [hyf, ↓reduceIte] at hbc2 ⊢; norm_num; exact_mod_cast hbc2
        · simp only [hy, ↓reduceIte] at hbc1 ⊢; norm_num; exact_mod_cast hbc1
        · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hbc1 ⊢; norm_num; exact_mod_cast hbc1)
      (fun y₀ ↦ by
        simp only [u2, hw2_R, bernPoly_one, qR, Fin.last]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
        cases y₀
        · exact_mod_cast hbc4
        · exact_mod_cast hbc3)
    intro x hx y₀
    rw [hcert_eval x y₀]
    rcases le_or_gt x a with hxa | hxa
    · simp only [hxa, ↓reduceIte]
      exact hsubp.1 x ⟨by linarith [hx.1], hxa⟩ y₀
    · simp only [not_le.mpr hxa, ↓reduceIte]
      exact hsubp.2 x ⟨hxa.le, by linarith [hx.2]⟩ y₀
  · have hsubf : c.isSub = false := Bool.eq_false_iff.mpr hsub
    simp only [hsubf, Bool.false_eq_true, ↓reduceIte] at hbc hL1On hL1Off hL2On hL2Off ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbc
    rcases hbc with ⟨⟨⟨hbc1, hbc2⟩, hbc3⟩, hbc4⟩
    have hle_zero : ∀ {v : Fin 11 → ℤ}, certSignOk false v = true →
        ∀ j, (v j : ℝ) ≤ 0 := fun hsv j ↦ by
      have hj := (certSignOk_iff false _).mp hsv j
      simp only [Bool.false_eq_true, ↓reduceIte] at hj
      exact_mod_cast hj
    have hsup := ratchetJointLeft_le_of_piecewise_supersolution (D := 1) (r := 1) (L := 4) (a := a)
      (h := (c.h : ℝ)) one_pos one_pos ha c.y1 hu1_cd hu2_cd
      (fun x hx y₀ ↦ by
        rw [hL1_rew x y₀]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hnn : ∀ {v : Fin 11 → ℤ}, (∀ j, (v j : ℝ) ≤ 0) →
            bernPoly 10 (fun j ↦ (v j : ℝ)) (w1 x) ≤ 0 := fun {v} hv ↦ by
          have := bernPoly_nonneg_of_nonneg 10 (c := fun j ↦ -(v j : ℝ))
            (fun j ↦ neg_nonneg.mpr (hv j)) (hw1_mem x hx)
          unfold bernPoly at this ⊢; simpa [neg_mul] using this
        cases y₀
        · exact hnn (hle_zero hL1Off)
        · exact hnn (hle_zero hL1On))
      (fun x hx y₀ ↦ by
        rw [hL2_rew x y₀]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hnn : ∀ {v : Fin 11 → ℤ}, (∀ j, (v j : ℝ) ≤ 0) →
            bernPoly 10 (fun j ↦ (v j : ℝ)) (w2 x) ≤ 0 := fun {v} hv ↦ by
          have := bernPoly_nonneg_of_nonneg 10 (c := fun j ↦ -(v j : ℝ))
            (fun j ↦ neg_nonneg.mpr (hv j)) (hw2_mem x hx)
          unfold bernPoly at this ⊢; simpa [neg_mul] using this
        cases y₀
        · exact hnn (hle_zero hL2Off)
        · exact hnn (hle_zero hL2On))
      hglue_val hglue_deriv
      (fun y₀ ↦ by
        simp only [u1, hw1_L, bernPoly_one, pR, Fin.last]
        rw [le_div_iff₀ (by norm_num)]
        cases y₀ <;> by_cases hy : c.y1 = true
        · simp only [hy, Bool.true_eq_false, ↓reduceIte] at hbc2 ⊢; norm_num; exact_mod_cast hbc2
        · have hyf : c.y1 = false := Bool.eq_false_iff.mpr hy
          simp only [hyf, ↓reduceIte] at hbc2 ⊢; norm_num; exact_mod_cast hbc2
        · simp only [hy, ↓reduceIte] at hbc1 ⊢; norm_num; exact_mod_cast hbc1
        · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hbc1 ⊢; norm_num; exact_mod_cast hbc1)
      (fun y₀ ↦ by
        simp only [u2, hw2_R, bernPoly_one, qR, Fin.last]
        refine div_nonneg ?_ (by norm_num)
        cases y₀
        · exact_mod_cast hbc4
        · exact_mod_cast hbc3)
    intro x hx y₀
    rw [hcert_eval x y₀]
    rcases le_or_gt x a with hxa | hxa
    · simp only [hxa, ↓reduceIte]
      exact hsup.1 x ⟨by linarith [hx.1], hxa⟩ y₀
    · simp only [not_le.mpr hxa, ↓reduceIte]
      exact hsup.2 x ⟨hxa.le, by linarith [hx.2]⟩ y₀

private def binom10 : ℕ → ℤ
  | 0 => 1 | 1 => 10 | 2 => 45 | 3 => 120 | 4 => 210 | 5 => 252
  | 6 => 210 | 7 => 120 | 8 => 45 | 9 => 10 | 10 => 1 | _ => 0

private lemma binom10_eq (j : Fin 11) : (Nat.choose 10 j : ℤ) = binom10 j := by
  fin_cases j <;> decide

private def certEvalFastAux (v : Fin 11 → ℤ) (num den : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
    if hk : k < 11 then
      certEvalFastAux v num den k +
        v ⟨k, hk⟩ * binom10 k * num ^ k * (den - num) ^ (10 - k)
    else 0

private lemma certEvalNum_eq_fast (v : Fin 11 → ℤ) (num den : ℤ) :
    certEvalNum v num den = certEvalFastAux v num den 11 := by
  have hterm : ∀ j : Fin 11, v j * (Nat.choose 10 j : ℤ) * num ^ (j : ℕ) *
      (den - num) ^ (10 - (j : ℕ)) =
      v j * binom10 j * num ^ (j : ℕ) * (den - num) ^ (10 - (j : ℕ)) := fun j ↦ by
    rw [binom10_eq]
  simp_rw [certEvalNum, hterm]
  simp only [certEvalFastAux, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private lemma bernPoly_div_fast (v : Fin 11 → ℤ) (num : ℤ) {den : ℤ} (hden : (den : ℝ) ≠ 0) :
    bernPoly 10 (fun j ↦ (v j : ℝ)) ((num : ℝ) / (den : ℝ)) / 1000000 =
      (certEvalFastAux v num den 11 : ℝ) / (1000000 * (den : ℝ) ^ 10) := by
  rw [bernPoly_div_eq v num hden, certEvalNum_eq_fast]

private lemma ratchetLeft_ge_of_cert_left (c : RatchetBernsteinCert)
    (hc : checkBernsteinCert c = true) (hsub : c.isSub = true)
    {a h : ℝ} {y₁ : Bool} (ha : ((c.m1 : ℝ) - 4) / 2 = a) (hh : (c.h : ℝ) = h)
    (hy1 : c.y1 = y₁) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hxa : x ≤ a)
    (y₀ : Bool) (num den qNum qDen : ℤ) (hden : 0 < den) (hqDen : 0 < qDen)
    (hw : 2 * (a - x) / c.m1 = (num : ℝ) / (den : ℝ))
    (hdec : qNum * (1000000 * den ^ 10) ≤
      certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 * qDen) :
    (qNum : ℝ) / (qDen : ℝ) ≤ ratchetJointLeft 1 1 4 a h y₁ x y₀ := by
  subst ha hh hy1
  have hb := ratchetLeft_bound_of_cert c hc x hx y₀
  simp only [hsub, ↓reduceIte, certEval, hxa] at hb
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hqDenR : (0 : ℝ) < qDen := by exact_mod_cast hqDen
  rw [hw] at hb
  have hq : (qNum : ℝ) / (qDen : ℝ) ≤
      (certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 : ℝ) /
        (1000000 * (den : ℝ) ^ 10) := by
    rw [div_le_div_iff₀ hqDenR (by positivity)]
    exact_mod_cast hdec
  cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb hq ⊢ <;>
    rw [bernPoly_div_fast _ num hdenR.ne'] at hb
  · exact hq.trans hb
  · exact hq.trans hb

private lemma ratchetLeft_le_of_cert_left (c : RatchetBernsteinCert)
    (hc : checkBernsteinCert c = true) (hsub : c.isSub = false)
    {a h : ℝ} {y₁ : Bool} (ha : ((c.m1 : ℝ) - 4) / 2 = a) (hh : (c.h : ℝ) = h)
    (hy1 : c.y1 = y₁) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hxa : x ≤ a)
    (y₀ : Bool) (num den qNum qDen : ℤ) (hden : 0 < den) (hqDen : 0 < qDen)
    (hw : 2 * (a - x) / c.m1 = (num : ℝ) / (den : ℝ))
    (hdec : certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 * qDen ≤
      qNum * (1000000 * den ^ 10)) :
    ratchetJointLeft 1 1 4 a h y₁ x y₀ ≤ (qNum : ℝ) / (qDen : ℝ) := by
  subst ha hh hy1
  have hb := ratchetLeft_bound_of_cert c hc x hx y₀
  simp only [hsub, Bool.false_eq_true, ↓reduceIte, certEval, hxa] at hb
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hqDenR : (0 : ℝ) < qDen := by exact_mod_cast hqDen
  rw [hw] at hb
  have hq : (certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 : ℝ) /
        (1000000 * (den : ℝ) ^ 10) ≤ (qNum : ℝ) / (qDen : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqDenR]
    exact_mod_cast hdec
  cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb hq ⊢ <;>
    rw [bernPoly_div_fast _ num hdenR.ne'] at hb
  · exact hb.trans hq
  · exact hb.trans hq

private lemma ratchetLeft_ge_of_cert_right (c : RatchetBernsteinCert)
    (hc : checkBernsteinCert c = true) (hsub : c.isSub = true)
    {a h : ℝ} {y₁ : Bool} (ha : ((c.m1 : ℝ) - 4) / 2 = a) (hh : (c.h : ℝ) = h)
    (hy1 : c.y1 = y₁) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hxa : a < x)
    (y₀ : Bool) (num den qNum qDen : ℤ) (hden : 0 < den) (hqDen : 0 < qDen)
    (hw : 2 * (x - a) / c.m2 = (num : ℝ) / (den : ℝ))
    (hdec : qNum * (1000000 * den ^ 10) ≤
      certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 * qDen) :
    (qNum : ℝ) / (qDen : ℝ) ≤ ratchetJointLeft 1 1 4 a h y₁ x y₀ := by
  subst ha hh hy1
  have hb := ratchetLeft_bound_of_cert c hc x hx y₀
  simp only [hsub, ↓reduceIte, certEval, not_le.mpr hxa] at hb
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hqDenR : (0 : ℝ) < qDen := by exact_mod_cast hqDen
  rw [hw] at hb
  have hq : (qNum : ℝ) / (qDen : ℝ) ≤
      (certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 : ℝ) /
        (1000000 * (den : ℝ) ^ 10) := by
    rw [div_le_div_iff₀ hqDenR (by positivity)]
    exact_mod_cast hdec
  cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb hq ⊢ <;>
    rw [bernPoly_div_fast _ num hdenR.ne'] at hb
  · exact hq.trans hb
  · exact hq.trans hb

private lemma ratchetLeft_le_of_cert_right (c : RatchetBernsteinCert)
    (hc : checkBernsteinCert c = true) (hsub : c.isSub = false)
    {a h : ℝ} {y₁ : Bool} (ha : ((c.m1 : ℝ) - 4) / 2 = a) (hh : (c.h : ℝ) = h)
    (hy1 : c.y1 = y₁) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (hxa : a < x)
    (y₀ : Bool) (num den qNum qDen : ℤ) (hden : 0 < den) (hqDen : 0 < qDen)
    (hw : 2 * (x - a) / c.m2 = (num : ℝ) / (den : ℝ))
    (hdec : certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 * qDen ≤
      qNum * (1000000 * den ^ 10)) :
    ratchetJointLeft 1 1 4 a h y₁ x y₀ ≤ (qNum : ℝ) / (qDen : ℝ) := by
  subst ha hh hy1
  have hb := ratchetLeft_bound_of_cert c hc x hx y₀
  simp only [hsub, Bool.false_eq_true, ↓reduceIte, certEval, not_le.mpr hxa] at hb
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hqDenR : (0 : ℝ) < qDen := by exact_mod_cast hqDen
  rw [hw] at hb
  have hq : (certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 : ℝ) /
        (1000000 * (den : ℝ) ^ 10) ≤ (qNum : ℝ) / (qDen : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqDenR]
    exact_mod_cast hdec
  cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at hb hq ⊢ <;>
    rw [bernPoly_div_fast _ num hdenR.ne'] at hb
  · exact hb.trans hq
  · exact hb.trans hq

/-! ### 2. Exact Degree-10 Bernstein Certificates (L = 4, D = 1, r = 1) -/

private def cert_h5_am15_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 1; m2 := 7; h := 5
  pOn := ![825915, 896775, 930127, 949632, 962072, 971016,
    978069, 984103, 989601, 994843, 1000000]
  pOff := ![172403, 165104, 156016, 144836, 131462, 115795,
    97757, 77257, 54203, 28490, 0]
  qOn := ![825915, 329895, 198418, 126602, 85247, 57637,
    38109, 23710, 12942, 5064, 0]
  qOff := ![172403, 223496, 185640, 151921, 116970, 90047,
    66002, 46591, 29936, 14967, 0]

private def cert_h5_am15_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 1; m2 := 7; h := 5
  pOn := ![830020, 899049, 931542, 950520, 962611, 971380,
    978290, 984233, 989670, 994872, 1000000]
  pOff := ![176784, 169079, 159533, 147911, 134092, 117986,
    99509, 78573, 55082, 28931, 0]
  qOn := ![830020, 346817, 220924, 137693, 93834, 63346,
    41938, 26115, 14263, 5582, 0]
  qOff := ![176784, 230719, 195711, 163185, 126900, 97728,
    72176, 51513, 33099, 16550, 0]

private def cert_h5_am15_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 1; m2 := 7; h := 5
  pOn := ![64208, 46912, 37623, 31182, 26146, 21674,
    17459, 13254, 8998, 4570, 0]
  pOff := ![641522, 668458, 696999, 727299, 759482, 793677,
    830016, 868639, 909705, 953349, 1000000]
  qOn := ![64208, 185280, 160558, 133785, 102222, 75099,
    52166, 33420, 18515, 7245, 0]
  qOff := ![641522, 452970, 343019, 258965, 197221, 147753,
    108514, 75933, 48682, 24340, 0]

private def cert_h5_a0_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 4; m2 := 4; h := 5
  pOn := ![386071, 566278, 650472, 706525, 748043, 783851,
    818033, 853674, 893593, 940971, 1000000]
  pOff := ![294763, 332476, 366155, 387855, 396237, 389418,
    365346, 320728, 250612, 147527, 0]
  qOn := ![386071, 205864, 129832, 85032, 58140, 39195,
    25855, 15970, 8636, 3379, 0]
  qOff := ![294763, 257050, 215280, 177370, 143601, 113937,
    87558, 63815, 41891, 20945, 0]

private def cert_h5_a0_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 4; m2 := 4; h := 5
  pOn := ![387790, 567968, 652118, 708088, 748912, 784633,
    818511, 853955, 893742, 941030, 1000000]
  pOff := ![296160, 333868, 367502, 389148, 397360, 390339,
    366092, 321280, 250978, 147712, 0]
  qOn := ![387790, 207612, 131560, 86695, 59059, 40027,
    26362, 16268, 8794, 3442, 0]
  qOff := ![296160, 258452, 216649, 178692, 144759, 114886,
    88330, 64386, 42270, 21136, 0]

private def cert_h5_a05_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 5; m2 := 3; h := 5
  pOn := ![269473, 477513, 571094, 635075, 682311, 723380,
    762535, 804507, 853495, 915497, 1000000]
  pOff := ![253953, 307953, 360904, 399401, 422738, 428538,
    414388, 375517, 304089, 186766, 0]
  qOn := ![269473, 144649, 89561, 57736, 38713, 25708,
    16740, 10152, 5457, 2135, 0]
  qOff := ![253953, 221553, 188766, 158481, 130769, 105527,
    82234, 60583, 39888, 19943, 0]

private def cert_h5_a05_y0_sup : RatchetBernsteinCert where
  isSub := false; y1 := false; m1 := 5; m2 := 3; h := 5
  pOn := ![94147, 157902, 182210, 194066, 196565, 192362,
    180617, 159897, 127089, 76905, 0]
  pOff := ![152119, 187879, 227636, 268994, 314363, 366639,
    430656, 512869, 623167, 776862, 1000000]
  qOn := ![94147, 55894, 37402, 25846, 18140, 12564,
    8390, 5217, 2828, 1107, 0]
  qOff := ![152119, 130663, 110630, 92575, 76279, 61504,
    47949, 35322, 23330, 11665, 0]

private def cert_h5_a15_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 7; m2 := 1; h := 5
  pOn := ![73636, 326763, 433346, 513272, 571373, 620789,
    666440, 714871, 774277, 858412, 1000000]
  pOff := ![117127, 203934, 296695, 367071, 420136, 452493,
    463157, 445685, 387479, 261794, 0]
  qOn := ![73636, 37475, 21284, 12579, 7677, 4709,
    2858, 1657, 863, 337, 0]
  qOff := ![117127, 104726, 92472, 80417, 68563, 56886,
    45356, 33940, 22600, 11299, 0]

private def cert_h5_a15_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 7; m2 := 1; h := 5
  pOn := ![75309, 333203, 441842, 517518, 574801, 623046,
    668179, 715962, 774876, 858648, 1000000]
  pOff := ![119011, 206847, 300600, 371374, 424169, 455597,
    465791, 447869, 388884, 262498, 0]
  qOn := ![75309, 38467, 21929, 12971, 7926, 4877,
    2963, 1721, 898, 352, 0]
  qOff := ![119011, 106463, 94011, 81769, 69724, 57857,
    46136, 34528, 22994, 11498, 0]

private def cert_h5_a15_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 7; m2 := 1; h := 5
  pOn := ![31962, 140945, 185043, 215156, 232411, 240738,
    239226, 225456, 192870, 128731, 0]
  pOff := ![64162, 112021, 164291, 210539, 255534, 301793,
    355976, 426705, 530631, 697259, 1000000]
  qOn := ![31962, 16393, 9385, 5558, 3411, 2080,
    1254, 691, 341, 96, 0]
  qOff := ![64162, 57325, 50579, 43954, 37442, 31032,
    24703, 18436, 12217, 5997, 0]

private def cert_hm5_am15_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 1; m2 := 7; h := -5
  pOn := ![157892, 160113, 163855, 170086, 180479, 197994,
    228068, 281149, 379057, 567255, 1000000]
  pOff := ![55194, 51815, 48152, 44186, 39889, 35220,
    30111, 24444, 17995, 10255, 0]
  qOn := ![157892, 142345, 132143, 123953, 116293, 108147,
    98677, 86843, 70944, 47195, 0]
  qOff := ![55194, 78847, 88536, 90913, 88475, 82264,
    72661, 59462, 42579, 21289, 0]

private def cert_hm5_am15_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 1; m2 := 7; h := -5
  pOn := ![160953, 163204, 166988, 173290, 183798, 201507,
    231912, 285491, 384122, 575124, 1000000]
  pOff := ![56647, 53202, 49443, 45378, 40972, 36187,
    30950, 25149, 18537, 10658, 0]
  qOn := ![160953, 145196, 134871, 126603, 118886, 110697,
    101173, 89397, 73522, 50901, 0]
  qOff := ![56647, 80762, 90654, 93137, 90686, 84437,
    74720, 61379, 44188, 22095, 0]

private def cert_hm5_am15_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 1; m2 := 7; h := -5
  pOn := ![690676, 689257, 686607, 681909, 673760, 659665,
    635049, 591114, 509875, 351368, 0]
  pOff := ![850676, 862470, 874710, 887441, 900718, 914606,
    929194, 944613, 961097, 979059, 1000000]
  qOn := ![690676, 700609, 694286, 677282, 650833, 614441,
    565874, 500904, 410175, 274116, 0]
  qOff := ![850676, 768118, 707339, 652603, 596570, 533776,
    460191, 370944, 263446, 131722, 0]

private def cert_hm5_am15_y0_sup : RatchetBernsteinCert where
  isSub := false; y1 := false; m1 := 1; m2 := 7; h := -5
  pOn := ![694580, 693181, 690564, 685923, 677868, 663934,
    639343, 595961, 514532, 358139, 0]
  pOff := ![852679, 864357, 876448, 889029, 902142, 915854,
    930261, 945476, 961751, 979487, 1000000]
  qOn := ![694580, 704373, 698068, 681200, 655006, 619026,
    570994, 507304, 418342, 289622, 0]
  qOff := ![852679, 770933, 710691, 656396, 600694, 538295,
    464993, 376193, 268424, 134213, 0]

private def cert_hm5_am10_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 2; m2 := 6; h := -5
  pOn := ![110848, 112711, 116043, 121826, 131758, 148900,
    178962, 232606, 334732, 531738, 1000000]
  pOff := ![70578, 68945, 66838, 64240, 61059, 57157,
    52268, 45973, 37202, 24157, 0]
  qOn := ![110848, 105259, 100575, 96070, 91270, 85759,
    79025, 70411, 58398, 40431, 0]
  qOff := ![70578, 75477, 76326, 74463, 70395, 64280,
    56055, 45479, 32342, 16172, 0]

private def cert_hm5_am10_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 2; m2 := 6; h := -5
  pOn := ![636907, 637175, 636692, 634733, 630025, 620265,
    601148, 564231, 491891, 344081, 0]
  pOff := ![717998, 736723, 756350, 777137, 799367, 823381,
    849615, 878679, 911590, 950186, 1000000]
  qOn := ![636907, 636103, 626755, 610431, 587157, 555930,
    514511, 458617, 379130, 254878, 0]
  qOff := ![717998, 661823, 613782, 566925, 517018, 460671,
    394879, 316281, 222809, 111404, 0]

private def cert_hm5_a0_y1_sub : RatchetBernsteinCert where
  isSub := true; y1 := true; m1 := 4; m2 := 4; h := -5
  pOn := ![85427, 86920, 89748, 94603, 102824, 116959,
    142036, 188461, 280551, 471106, 1000000]
  pOff := ![74380, 78135, 81400, 84302, 86835, 88970,
    89761, 88720, 81666, 63054, 0]
  qOn := ![85427, 83934, 82104, 79852, 77042, 73453,
    68694, 62020, 51913, 34398, 0]
  qOff := ![74380, 70625, 66384, 61526, 55918, 49406,
    41827, 33016, 22860, 11429, 0]

private def cert_hm5_a0_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 4; m2 := 4; h := -5
  pOn := ![89156, 90690, 93575, 98543, 106964, 121457,
    147187, 193854, 288871, 476912, 1000000]
  pOff := ![77595, 81447, 84761, 87694, 90232, 92183,
    92894, 91431, 83654, 64050, 0]
  qOn := ![89156, 87622, 85748, 83451, 80574, 76938,
    72049, 65423, 54990, 38071, 0]
  qOff := ![77595, 73743, 69357, 64331, 58516, 51758,
    43877, 34705, 24102, 12052, 0]

private def cert_hm5_a0_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 4; m2 := 4; h := -5
  pOn := ![410989, 414783, 420182, 426687, 433537, 439277,
    440907, 432006, 397127, 299143, 0]
  pOff := ![422531, 453150, 484283, 517421, 553976, 595472,
    643792, 701357, 772519, 864037, 1000000]
  qOn := ![410989, 407195, 400783, 391606, 379188, 362580,
    339995, 307962, 259020, 175697, 0]
  qOff := ![422531, 391912, 361807, 330727, 297404, 260668,
    219403, 172496, 119294, 59646, 0]

private def cert_hm5_a15_y1_sup : RatchetBernsteinCert where
  isSub := false; y1 := true; m1 := 7; m2 := 1; h := -5
  pOn := ![41101, 42676, 47398, 54972, 66058, 82348,
    107584, 150143, 232000, 412926, 1000000]
  pOff := ![24297, 39270, 51954, 64630, 78302, 93792,
    110578, 129310, 140067, 138090, 0]
  qOn := ![41101, 40876, 40560, 40117, 39467, 38474,
    36858, 34191, 29336, 20311, 0]
  qOff := ![24297, 22158, 19946, 17686, 15362, 12971,
    10508, 7968, 5354, 2678, 0]

private def cert_hm5_a15_y0_sub : RatchetBernsteinCert where
  isSub := true; y1 := false; m1 := 7; m2 := 1; h := -5
  pOn := ![107592, 111848, 123798, 141542, 164690, 193085,
    226043, 260538, 285504, 265365, 0]
  pOff := ![68556, 112138, 150408, 190057, 235002, 288608,
    355224, 439167, 553159, 708523, 1000000]
  qOn := ![107592, 106984, 106148, 104961, 103212, 100527,
    96219, 88973, 76125, 51479, 0]
  qOff := ![68556, 62330, 55997, 49537, 42932, 36164,
    29217, 22081, 14764, 7274, 0]

private lemma ok_h5_am15_y1_sub : checkBernsteinCert cert_h5_am15_y1_sub = true := by decide
private lemma ok_h5_am15_y1_sup : checkBernsteinCert cert_h5_am15_y1_sup = true := by decide
private lemma ok_h5_am15_y0_sub : checkBernsteinCert cert_h5_am15_y0_sub = true := by decide
private lemma ok_h5_a0_y1_sub : checkBernsteinCert cert_h5_a0_y1_sub = true := by decide
private lemma ok_h5_a0_y1_sup : checkBernsteinCert cert_h5_a0_y1_sup = true := by decide
private lemma ok_h5_a05_y1_sub : checkBernsteinCert cert_h5_a05_y1_sub = true := by decide
private lemma ok_h5_a05_y0_sup : checkBernsteinCert cert_h5_a05_y0_sup = true := by decide
private lemma ok_h5_a15_y1_sub : checkBernsteinCert cert_h5_a15_y1_sub = true := by decide
private lemma ok_h5_a15_y1_sup : checkBernsteinCert cert_h5_a15_y1_sup = true := by decide
private lemma ok_h5_a15_y0_sub : checkBernsteinCert cert_h5_a15_y0_sub = true := by decide
private lemma ok_hm5_am15_y1_sub : checkBernsteinCert cert_hm5_am15_y1_sub = true := by decide
private lemma ok_hm5_am15_y1_sup : checkBernsteinCert cert_hm5_am15_y1_sup = true := by decide
private lemma ok_hm5_am15_y0_sub : checkBernsteinCert cert_hm5_am15_y0_sub = true := by decide
private lemma ok_hm5_am15_y0_sup : checkBernsteinCert cert_hm5_am15_y0_sup = true := by decide
private lemma ok_hm5_am10_y1_sup : checkBernsteinCert cert_hm5_am10_y1_sup = true := by decide
private lemma ok_hm5_am10_y0_sub : checkBernsteinCert cert_hm5_am10_y0_sub = true := by decide
private lemma ok_hm5_a0_y1_sub : checkBernsteinCert cert_hm5_a0_y1_sub = true := by decide
private lemma ok_hm5_a0_y1_sup : checkBernsteinCert cert_hm5_a0_y1_sup = true := by decide
private lemma ok_hm5_a0_y0_sub : checkBernsteinCert cert_hm5_a0_y0_sub = true := by decide
private lemma ok_hm5_a15_y1_sup : checkBernsteinCert cert_hm5_a15_y1_sup = true := by decide
private lemma ok_hm5_a15_y0_sub : checkBernsteinCert cert_hm5_a15_y0_sub = true := by decide

private lemma cert_ge_L (c : RatchetBernsteinCert) (hc : checkBernsteinCert c = true)
    (a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) (num den qNum qDen : ℤ)
    (hcond : c.isSub = true ∧ ((c.m1 : ℝ) - 4) / 2 = a ∧ (c.h : ℝ) = h ∧ c.y1 = y₁ ∧
      -2 ≤ x ∧ x ≤ 2 ∧ x ≤ a ∧ 0 < den ∧ 0 < qDen ∧
      2 * (a - x) / c.m1 = (num : ℝ) / (den : ℝ))
    (hdec : qNum * (1000000 * den ^ 10) ≤
      certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 * qDen) :
    (qNum : ℝ) / (qDen : ℝ) ≤ ratchetJointLeft 1 1 4 a h y₁ x y₀ := by
  rcases hcond with ⟨hsub, ha, hh, hy1, hx1, hx2, hxa, hden, hqDen, hw⟩
  exact ratchetLeft_ge_of_cert_left c hc hsub ha hh hy1 x ⟨hx1, hx2⟩ hxa y₀ num den qNum qDen
    hden hqDen hw hdec

private lemma cert_le_L (c : RatchetBernsteinCert) (hc : checkBernsteinCert c = true)
    (a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) (num den qNum qDen : ℤ)
    (hcond : c.isSub = false ∧ ((c.m1 : ℝ) - 4) / 2 = a ∧ (c.h : ℝ) = h ∧ c.y1 = y₁ ∧
      -2 ≤ x ∧ x ≤ 2 ∧ x ≤ a ∧ 0 < den ∧ 0 < qDen ∧
      2 * (a - x) / c.m1 = (num : ℝ) / (den : ℝ))
    (hdec : certEvalFastAux (if y₀ then c.pOn else c.pOff) num den 11 * qDen ≤
      qNum * (1000000 * den ^ 10)) :
    ratchetJointLeft 1 1 4 a h y₁ x y₀ ≤ (qNum : ℝ) / (qDen : ℝ) := by
  rcases hcond with ⟨hsub, ha, hh, hy1, hx1, hx2, hxa, hden, hqDen, hw⟩
  exact ratchetLeft_le_of_cert_left c hc hsub ha hh hy1 x ⟨hx1, hx2⟩ hxa y₀ num den qNum qDen
    hden hqDen hw hdec

private lemma cert_ge_R (c : RatchetBernsteinCert) (hc : checkBernsteinCert c = true)
    (a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) (num den qNum qDen : ℤ)
    (hcond : c.isSub = true ∧ ((c.m1 : ℝ) - 4) / 2 = a ∧ (c.h : ℝ) = h ∧ c.y1 = y₁ ∧
      -2 ≤ x ∧ x ≤ 2 ∧ a < x ∧ 0 < den ∧ 0 < qDen ∧
      2 * (x - a) / c.m2 = (num : ℝ) / (den : ℝ))
    (hdec : qNum * (1000000 * den ^ 10) ≤
      certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 * qDen) :
    (qNum : ℝ) / (qDen : ℝ) ≤ ratchetJointLeft 1 1 4 a h y₁ x y₀ := by
  rcases hcond with ⟨hsub, ha, hh, hy1, hx1, hx2, hxa, hden, hqDen, hw⟩
  exact ratchetLeft_ge_of_cert_right c hc hsub ha hh hy1 x ⟨hx1, hx2⟩ hxa y₀ num den qNum qDen
    hden hqDen hw hdec

private lemma cert_le_R (c : RatchetBernsteinCert) (hc : checkBernsteinCert c = true)
    (a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) (num den qNum qDen : ℤ)
    (hcond : c.isSub = false ∧ ((c.m1 : ℝ) - 4) / 2 = a ∧ (c.h : ℝ) = h ∧ c.y1 = y₁ ∧
      -2 ≤ x ∧ x ≤ 2 ∧ a < x ∧ 0 < den ∧ 0 < qDen ∧
      2 * (x - a) / c.m2 = (num : ℝ) / (den : ℝ))
    (hdec : certEvalFastAux (if y₀ then c.qOn else c.qOff) num den 11 * qDen ≤
      qNum * (1000000 * den ^ 10)) :
    ratchetJointLeft 1 1 4 a h y₁ x y₀ ≤ (qNum : ℝ) / (qDen : ℝ) := by
  rcases hcond with ⟨hsub, ha, hh, hy1, hx1, hx2, hxa, hden, hqDen, hw⟩
  exact ratchetLeft_le_of_cert_right c hc hsub ha hh hy1 x ⟨hx1, hx2⟩ hxa y₀ num den qNum qDen
    hden hqDen hw hdec

private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

private lemma condSplitPrior_ratchetJoint_center_symm_eq {D r L : ℝ} (h : ℝ)
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L 0 h) s true =
      ratchetJoint D r L 0 h .left true 0 true +
        ratchetJoint D r L 0 h .left true 0 false := by
  have ha0 : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hx0 : (0 : ℝ) ∈ Icc (-L / 2) (L / 2) := Ioo_subset_Icc_self ha0
  have hsym_s : ∀ y₁ y₀, ratchetJoint D r L 0 h s y₁ 0 y₀ =
      ratchetJoint D r L 0 h .left y₁ 0 y₀ := fun y₁ y₀ ↦ by cases s <;> simp [ratchetJoint_apply]
  have hrow : ∀ y₀, ratchetJoint D r L 0 h .left true 0 y₀ +
      ratchetJoint D r L 0 h .left false 0 y₀ = 1 / 2 := fun y₀ ↦ by
    have hsum := sum_ratchetJoint_eq_one h hD hr ha0 hx0 y₀
    rw [sum_splitSide, sum_bool_regimes, sum_bool_regimes] at hsum
    have hr0 : ∀ y₁, ratchetJoint D r L 0 h .right y₁ 0 y₀ =
        ratchetJoint D r L 0 h .left y₁ 0 y₀ := fun y₁ ↦ by simp [ratchetJoint_apply]
    rw [hr0 true, hr0 false] at hsum; linarith
  have hnum : ratchetJoint D r L 0 h s true 0 true + ratchetJoint D r L 0 h s true 0 false =
      ratchetJoint D r L 0 h .left true 0 true + ratchetJoint D r L 0 h .left true 0 false := by
    rw [hsym_s true true, hsym_s true false]
  have hden : marginalSplit Measure.count (ratchetJoint D r L 0 h) s 0 true +
      marginalSplit Measure.count (ratchetJoint D r L 0 h) s 0 false = 1 := by
    simp only [marginalSplit_apply, integral_count, sum_bool_regimes, hsym_s]
    linarith [hrow true, hrow false]
  rw [condSplitPrior_ratchetJoint_uniform_center, hnum, hden, div_one]

private lemma condSplitPrior_ratchet_left_center (a h : ℝ) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint 1 1 4 a h) .left true =
      (ratchetJointLeft 1 1 4 a h true 0 true + ratchetJointLeft 1 1 4 a h true 0 false) /
        ((ratchetJointLeft 1 1 4 a h true 0 true + ratchetJointLeft 1 1 4 a h true 0 false) +
          (ratchetJointLeft 1 1 4 a h false 0 true +
            ratchetJointLeft 1 1 4 a h false 0 false)) := by
  rw [condSplitPrior_ratchetJoint_uniform_center]
  simp only [marginalSplit_apply, integral_count, sum_bool_regimes, ratchetJoint_apply]
  ring

private lemma condSplit_center_lt_of_bounds {a h N_ub D0_lb p q : ℝ}
    (ha : a ∈ Ioo (-2 : ℝ) 2) (hD0_pos : 0 < D0_lb) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hN : ratchetJointLeft 1 1 4 a h true 0 true +
      ratchetJointLeft 1 1 4 a h true 0 false ≤ N_ub)
    (hD0 : D0_lb ≤ ratchetJointLeft 1 1 4 a h false 0 true +
      ratchetJointLeft 1 1 4 a h false 0 false)
    (hineq : (q - p) * N_ub < p * D0_lb) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint 1 1 4 a h) .left true < p / q := by
  have ha4 : a ∈ Ioo (-(4 : ℝ) / 2) (4 / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hx0 : (0 : ℝ) ∈ Icc (-(4 : ℝ) / 2) (4 / 2) := by constructor <;> norm_num
  have hnn1 :=
    ratchetJointLeft_nonneg (D := 1) (r := 1) (L := 4) h one_pos one_pos ha4 true hx0 true
  have hnn2 :=
    ratchetJointLeft_nonneg (D := 1) (r := 1) (L := 4) h one_pos one_pos ha4 true hx0 false
  have hden_pos : 0 < (ratchetJointLeft 1 1 4 a h true 0 true +
      ratchetJointLeft 1 1 4 a h true 0 false) +
      (ratchetJointLeft 1 1 4 a h false 0 true +
      ratchetJointLeft 1 1 4 a h false 0 false) := by linarith
  rw [condSplitPrior_ratchet_left_center, div_lt_div_iff₀ hden_pos hq]
  have h1 := mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hpq)
  have h2 := mul_le_mul_of_nonneg_left hD0 hp
  linarith

private lemma condSplit_center_gt_of_bounds {a h N_lb D0_ub p q : ℝ}
    (ha : a ∈ Ioo (-2 : ℝ) 2) (hN_pos : 0 < N_lb) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hN : N_lb ≤ ratchetJointLeft 1 1 4 a h true 0 true +
      ratchetJointLeft 1 1 4 a h true 0 false)
    (hD0 : ratchetJointLeft 1 1 4 a h false 0 true +
      ratchetJointLeft 1 1 4 a h false 0 false ≤ D0_ub)
    (hineq : p * D0_ub < (q - p) * N_lb) :
    p / q < condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
      (ratchetJoint 1 1 4 a h) .left true := by
  have ha4 : a ∈ Ioo (-(4 : ℝ) / 2) (4 / 2) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hx0 : (0 : ℝ) ∈ Icc (-(4 : ℝ) / 2) (4 / 2) := by constructor <;> norm_num
  have hnn1 :=
    ratchetJointLeft_nonneg (D := 1) (r := 1) (L := 4) h one_pos one_pos ha4 false hx0 true
  have hnn2 :=
    ratchetJointLeft_nonneg (D := 1) (r := 1) (L := 4) h one_pos one_pos ha4 false hx0 false
  have hden_pos : 0 < (ratchetJointLeft 1 1 4 a h true 0 true +
      ratchetJointLeft 1 1 4 a h true 0 false) +
      (ratchetJointLeft 1 1 4 a h false 0 true +
      ratchetJointLeft 1 1 4 a h false 0 false) := by linarith
  rw [condSplitPrior_ratchet_left_center, div_lt_div_iff₀ hq hden_pos]
  have h1 := mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hpq)
  have h2 := mul_le_mul_of_nonneg_left hD0 hp
  linarith

/-! ### 3. Section 4.2 Figure 5 and Figure 6 Qualitative Theorems -/

/-- **Figure 5a–c (`h = 5 > 0`, `D = 1, r = 1, L = 4`) spatial crossover (`main.tex:608`)**:
across `a ∈ {-3 / 2, 0, 3 / 2}`, `\pi_1(x, 1) > \pi_1(x, 0)` on the left side `x < a` flips to
`\pi_1(x, 1) < \pi_1(x, 0)` past the crossover for `x > a`. -/
theorem ratchet_fig5_pos_h_crossover :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4; let h : ℝ := 5
    ratchetJointLeft D r L (-3 / 2) h true (-7 / 4) false <
        ratchetJointLeft D r L (-3 / 2) h true (-7 / 4) true ∧
      ratchetJointLeft D r L (-3 / 2) h true 0 true <
        ratchetJointLeft D r L (-3 / 2) h true 0 false ∧
      ratchetJointLeft D r L (-3 / 2) h true 1 true <
        ratchetJointLeft D r L (-3 / 2) h true 1 false ∧
      ratchetJointLeft D r L 0 h true (-1) false <
        ratchetJointLeft D r L 0 h true (-1) true ∧
      ratchetJointLeft D r L 0 h true 1 true <
        ratchetJointLeft D r L 0 h true 1 false ∧
      ratchetJointLeft D r L (3 / 2) h true 0 false <
        ratchetJointLeft D r L (3 / 2) h true 0 true ∧
      ratchetJointLeft D r L (3 / 2) h true (7 / 4) true <
        ratchetJointLeft D r L (3 / 2) h true (7 / 4) false := by
  intro D r L h
  dsimp only [D, r, L, h]
  have h1a := cert_le_L cert_h5_am15_y1_sup ok_h5_am15_y1_sup (-3 / 2) 5 true (-7 / 4)
    false 1 2 116 1000 (by norm_num [cert_h5_am15_y1_sup]) (by decide)
  have h1b := cert_ge_L cert_h5_am15_y1_sub ok_h5_am15_y1_sub (-3 / 2) 5 true (-7 / 4)
    true 1 2 968 1000 (by norm_num [cert_h5_am15_y1_sub]) (by decide)
  have h2a := cert_le_R cert_h5_am15_y1_sup ok_h5_am15_y1_sup (-3 / 2) 5 true 0
    true 3 7 105 1000 (by norm_num [cert_h5_am15_y1_sup]) (by decide)
  have h2b := cert_ge_R cert_h5_am15_y1_sub ok_h5_am15_y1_sub (-3 / 2) 5 true 0
    false 3 7 114 1000 (by norm_num [cert_h5_am15_y1_sub]) (by decide)
  have h3a := cert_le_R cert_h5_am15_y1_sup ok_h5_am15_y1_sup (-3 / 2) 5 true 1
    true 5 7 29 1000 (by norm_num [cert_h5_am15_y1_sup]) (by decide)
  have h3b := cert_ge_R cert_h5_am15_y1_sub ok_h5_am15_y1_sub (-3 / 2) 5 true 1
    false 5 7 46 1000 (by norm_num [cert_h5_am15_y1_sub]) (by decide)
  have h4a := cert_le_L cert_h5_a0_y1_sup ok_h5_a0_y1_sup 0 5 true (-1)
    false 1 2 37 100 (by norm_num [cert_h5_a0_y1_sup]) (by decide)
  have h4b := cert_ge_L cert_h5_a0_y1_sub ok_h5_a0_y1_sub 0 5 true (-1)
    true 1 2 78 100 (by norm_num [cert_h5_a0_y1_sub]) (by decide)
  have h5a := cert_le_R cert_h5_a0_y1_sup ok_h5_a0_y1_sup 0 5 true 1
    true 1 2 49 1000 (by norm_num [cert_h5_a0_y1_sup]) (by decide)
  have h5b := cert_ge_R cert_h5_a0_y1_sub ok_h5_a0_y1_sub 0 5 true 1
    false 1 2 118 1000 (by norm_num [cert_h5_a0_y1_sub]) (by decide)
  have h6a := cert_le_L cert_h5_a15_y1_sup ok_h5_a15_y1_sup (3 / 2) 5 true 0
    false 3 7 41 100 (by norm_num [cert_h5_a15_y1_sup]) (by decide)
  have h6b := cert_ge_L cert_h5_a15_y1_sub ok_h5_a15_y1_sub (3 / 2) 5 true 0
    true 3 7 57 100 (by norm_num [cert_h5_a15_y1_sub]) (by decide)
  have h7a := cert_le_R cert_h5_a15_y1_sup ok_h5_a15_y1_sup (3 / 2) 5 true (7 / 4)
    true 1 2 7 1000 (by norm_num [cert_h5_a15_y1_sup]) (by decide)
  have h7b := cert_ge_R cert_h5_a15_y1_sub ok_h5_a15_y1_sub (3 / 2) 5 true (7 / 4)
    false 1 2 57 1000 (by norm_num [cert_h5_a15_y1_sub]) (by decide)
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- **Figure 5d–f (`h = -5 < 0`, `D = 1, r = 1, L = 4`) off-phase dominance and marginal shift
(`main.tex:609`)**: at `x = 0`, `\pi_1(0, y_0) < \pi_0(0, y_0)` for all `a ∈ {-3 / 2, 0, 3 / 2}`
and `y_0 ∈ {true, false}`, and shifting `a` rightward decreases the marginal left-exit probability
`marginalSplit Measure.count (ratchetJoint 1 1 4 a (-5)) .left 0 y_0`. -/
theorem ratchet_fig5_neg_h_off_dominance_and_marginal :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4; let h : ℝ := -5
    (∀ y₀ : Bool,
      ratchetJointLeft D r L (-3 / 2) h true 0 y₀ <
        ratchetJointLeft D r L (-3 / 2) h false 0 y₀) ∧
    (∀ y₀ : Bool,
      ratchetJointLeft D r L 0 h true 0 y₀ <
        ratchetJointLeft D r L 0 h false 0 y₀) ∧
    (∀ y₀ : Bool,
      ratchetJointLeft D r L (3 / 2) h true 0 y₀ <
        ratchetJointLeft D r L (3 / 2) h false 0 y₀) ∧
    (∀ y₀ : Bool,
      marginalSplit Measure.count (ratchetJoint D r L (3 / 2) h) .left 0 y₀ < 1 / 2 ∧
        marginalSplit Measure.count (ratchetJoint D r L 0 h) .left 0 y₀ = 1 / 2 ∧
        1 / 2 < marginalSplit Measure.count (ratchetJoint D r L (-3 / 2) h) .left 0 y₀) := by
  intro D r L h
  dsimp only [D, r, L, h]
  have hm15_1T_ub := cert_le_R cert_hm5_am15_y1_sup ok_hm5_am15_y1_sup (-3 / 2) (-5) true 0
    true 3 7 116 1000 (by norm_num [cert_hm5_am15_y1_sup]) (by decide)
  have hm15_1F_ub := cert_le_R cert_hm5_am15_y1_sup ok_hm5_am15_y1_sup (-3 / 2) (-5) true 0
    false 3 7 85 1000 (by norm_num [cert_hm5_am15_y1_sup]) (by decide)
  have hm15_1T_lb := cert_ge_R cert_hm5_am15_y1_sub ok_hm5_am15_y1_sub (-3 / 2) (-5) true 0
    true 3 7 113 1000 (by norm_num [cert_hm5_am15_y1_sub]) (by decide)
  have hm15_1F_lb := cert_ge_R cert_hm5_am15_y1_sub ok_hm5_am15_y1_sub (-3 / 2) (-5) true 0
    false 3 7 82 1000 (by norm_num [cert_hm5_am15_y1_sub]) (by decide)
  have hm15_0T_lb := cert_ge_R cert_hm5_am15_y0_sub ok_hm5_am15_y0_sub (-3 / 2) (-5) false 0
    true 3 7 627 1000 (by norm_num [cert_hm5_am15_y0_sub]) (by decide)
  have hm15_0F_lb := cert_ge_R cert_hm5_am15_y0_sub ok_hm5_am15_y0_sub (-3 / 2) (-5) false 0
    false 3 7 569 1000 (by norm_num [cert_hm5_am15_y0_sub]) (by decide)
  have h0_1T_ub := cert_le_L cert_hm5_a0_y1_sup ok_hm5_a0_y1_sup 0 (-5) true 0
    true 0 1 90 1000 (by norm_num [cert_hm5_a0_y1_sup]) (by decide)
  have h0_1F_ub := cert_le_L cert_hm5_a0_y1_sup ok_hm5_a0_y1_sup 0 (-5) true 0
    false 0 1 78 1000 (by norm_num [cert_hm5_a0_y1_sup]) (by decide)
  have h0_0T_lb := cert_ge_L cert_hm5_a0_y0_sub ok_hm5_a0_y0_sub 0 (-5) false 0
    true 0 1 410 1000 (by norm_num [cert_hm5_a0_y0_sub]) (by decide)
  have h0_0F_lb := cert_ge_L cert_hm5_a0_y0_sub ok_hm5_a0_y0_sub 0 (-5) false 0
    false 0 1 422 1000 (by norm_num [cert_hm5_a0_y0_sub]) (by decide)
  have h15_1T_ub := cert_le_L cert_hm5_a15_y1_sup ok_hm5_a15_y1_sup (3 / 2) (-5) true 0
    true 3 7 80 1000 (by norm_num [cert_hm5_a15_y1_sup]) (by decide)
  have h15_1F_ub := cert_le_L cert_hm5_a15_y1_sup ok_hm5_a15_y1_sup (3 / 2) (-5) true 0
    false 3 7 85 1000 (by norm_num [cert_hm5_a15_y1_sup]) (by decide)
  have h15_0T_lb := cert_ge_L cert_hm5_a15_y0_sub ok_hm5_a15_y0_sub (3 / 2) (-5) false 0
    true 3 7 177 1000 (by norm_num [cert_hm5_a15_y0_sub]) (by decide)
  have h15_0F_lb := cert_ge_L cert_hm5_a15_y0_sub ok_hm5_a15_y0_sub (3 / 2) (-5) false 0
    false 3 7 262 1000 (by norm_num [cert_hm5_a15_y0_sub]) (by decide)
  have hmarg_m15 : ∀ y₀ : Bool,
      1 / 2 < marginalSplit Measure.count (ratchetJoint 1 1 4 (-3 / 2) (-5)) .left 0 y₀ :=
    fun y₀ ↦ by
    simp only [marginalSplit_apply, integral_count, sum_bool_regimes, ratchetJoint_apply]
    cases y₀ <;> linarith
  have hmarg_p15 : ∀ y₀ : Bool,
      marginalSplit Measure.count (ratchetJoint 1 1 4 (3 / 2) (-5)) .left 0 y₀ < 1 / 2 :=
    fun y₀ ↦ by
    have ha : (-3 / 2 : ℝ) ∈ Ioo (-(4 : ℝ) / 2) (4 / 2) := by constructor <;> norm_num
    have hx : (0 : ℝ) ∈ Icc (-(4 : ℝ) / 2) (4 / 2) := by constructor <;> norm_num
    have hsum := sum_marginalSplit_ratchetJoint_eq_one (-5) one_pos one_pos ha hx y₀
    rw [sum_splitSide] at hsum
    have hsym : marginalSplit Measure.count (ratchetJoint 1 1 4 (3 / 2) (-5)) .left 0 y₀ =
        marginalSplit Measure.count (ratchetJoint 1 1 4 (-3 / 2) (-5)) .right 0 y₀ := by
      simp only [marginalSplit_apply, integral_count, sum_bool_regimes, ratchetJoint_apply,
        neg_zero]
      norm_num
    rw [hsym]; linarith [hmarg_m15 y₀]
  refine ⟨fun y₀ ↦ by cases y₀ <;> linarith, fun y₀ ↦ by cases y₀ <;> linarith,
    fun y₀ ↦ by cases y₀ <;> linarith,
    fun y₀ ↦ ⟨hmarg_p15 y₀,
      marginalSplit_ratchetJoint_symm_center (-5) one_pos one_pos (by norm_num) .left y₀,
      hmarg_m15 y₀⟩⟩

/-- **Figure 6 (`h = -5 < 0`, `D = 1, r = 1, L = 4, x_0 = 0`) non-monotonicity in `a`
(`main.tex:622--623`)**: `a ↦ \Pi(\mathrm{on} \mid -L / 2, x_0 = 0)` dips from above `13 / 100` at
`a = -3 / 2` to below `13 / 100` at `a = -1`, then rises back above `13 / 100` at `a = 0`, so it is
neither monotone nor antitone on `(-L / 2, L / 2)`. -/
theorem ratchet_fig6_neg_h_nonmonotone :
    let f : ℝ → ℝ := fun a ↦
      condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint 1 1 4 a (-5)) .left true
    f (-1) < 13 / 100 ∧ 13 / 100 < f (-3 / 2) ∧ 13 / 100 < f 0 ∧ f 0 < 1 / 2 ∧
      ¬ MonotoneOn f (Ioo (-2) 2) ∧ ¬ AntitoneOn f (Ioo (-2) 2) := by
  intro f
  have hm1_1T := cert_le_R cert_hm5_am10_y1_sup ok_hm5_am10_y1_sup (-1) (-5) true 0
    true 1 3 940 10000 (by norm_num [cert_hm5_am10_y1_sup]) (by decide)
  have hm1_1F := cert_le_R cert_hm5_am10_y1_sup ok_hm5_am10_y1_sup (-1) (-5) true 0
    false 1 3 709 10000 (by norm_num [cert_hm5_am10_y1_sup]) (by decide)
  have hm1_0T := cert_ge_R cert_hm5_am10_y0_sub ok_hm5_am10_y0_sub (-1) (-5) false 0
    true 1 3 5947 10000 (by norm_num [cert_hm5_am10_y0_sub]) (by decide)
  have hm1_0F := cert_ge_R cert_hm5_am10_y0_sub ok_hm5_am10_y0_sub (-1) (-5) false 0
    false 1 3 5459 10000 (by norm_num [cert_hm5_am10_y0_sub]) (by decide)
  have hfm1 : f (-1) < 13 / 100 := condSplit_center_lt_of_bounds (a := -1) (h := -5)
    (N_ub := 1649 / 10000) (D0_lb := 11406 / 10000) (p := 13) (q := 100)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  have hm15_1T := cert_ge_R cert_hm5_am15_y1_sub ok_hm5_am15_y1_sub (-3 / 2) (-5) true 0
    true 3 7 1131 10000 (by norm_num [cert_hm5_am15_y1_sub]) (by decide)
  have hm15_1F := cert_ge_R cert_hm5_am15_y1_sub ok_hm5_am15_y1_sub (-3 / 2) (-5) true 0
    false 3 7 822 10000 (by norm_num [cert_hm5_am15_y1_sub]) (by decide)
  have hm15_0T := cert_le_R cert_hm5_am15_y0_sup ok_hm5_am15_y0_sup (-3 / 2) (-5) false 0
    true 3 7 6320 10000 (by norm_num [cert_hm5_am15_y0_sup]) (by decide)
  have hm15_0F := cert_le_R cert_hm5_am15_y0_sup ok_hm5_am15_y0_sup (-3 / 2) (-5) false 0
    false 3 7 5742 10000 (by norm_num [cert_hm5_am15_y0_sup]) (by decide)
  have hfm15 : 13 / 100 < f (-3 / 2) := condSplit_center_gt_of_bounds (a := -3 / 2) (h := -5)
    (N_lb := 1953 / 10000) (D0_ub := 12062 / 10000) (p := 13) (q := 100)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  have h0_1T := cert_ge_L cert_hm5_a0_y1_sub ok_hm5_a0_y1_sub 0 (-5) true 0
    true 0 1 854 10000 (by norm_num [cert_hm5_a0_y1_sub]) (by decide)
  have h0_1F := cert_ge_L cert_hm5_a0_y1_sub ok_hm5_a0_y1_sub 0 (-5) true 0
    false 0 1 743 10000 (by norm_num [cert_hm5_a0_y1_sub]) (by decide)
  have hf0_gt : 13 / 100 < f 0 := by
    have hsym := condSplitPrior_ratchetJoint_center_symm_eq (-5) one_pos one_pos
      (by norm_num : (0 : ℝ) < 4) .left
    simp only [ratchetJoint_apply] at hsym
    dsimp only [f]
    rw [hsym]
    linarith
  have hf0_lt : f 0 < 1 / 2 :=
    condSplitPrior_ratchetJoint_center_neg_h_lt_half one_pos one_pos (by norm_num : (0 : ℝ) < 4)
      (by norm_num) .left
  refine ⟨hfm1, hfm15, hf0_gt, hf0_lt, ?_, ?_⟩
  · intro hm
    have hle := hm (by constructor <;> norm_num : (-3 / 2 : ℝ) ∈ Ioo (-2) 2)
      (by constructor <;> norm_num : (-1 : ℝ) ∈ Ioo (-2) 2) (by norm_num)
    linarith
  · intro ha
    have hle := ha (by constructor <;> norm_num : (-1 : ℝ) ∈ Ioo (-2) 2)
      (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-2) 2) (by norm_num)
    linarith

/-- **Figure 6 (`h = 5 > 0`, `D = 1, r = 1, L = 4, x_0 = 0`) non-monotonicity in `a`
(`main.tex:624--625`)**: `a ↦ \Pi(\mathrm{on} \mid -L / 2, x_0 = 0)` lies below `1 / 2` at
`a = -3 / 2`, rises from `(67 / 100, 685 / 1000)` at `a = 0` to above `685 / 1000` at `a = 1 / 2`,
and drops back below `67 / 100` at `a = 3 / 2`, so it is neither monotone nor antitone on
`(-L / 2, L / 2)`. -/
theorem ratchet_fig6_pos_h_nonmonotone :
    let f : ℝ → ℝ := fun a ↦
      condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint 1 1 4 a 5) .left true
    f (-3 / 2) < 1 / 2 ∧ f (3 / 2) < 67 / 100 ∧ 67 / 100 < f 0 ∧ f 0 < 685 / 1000 ∧
      685 / 1000 < f (1 / 2) ∧ ¬ MonotoneOn f (Ioo (-2) 2) ∧ ¬ AntitoneOn f (Ioo (-2) 2) := by
  intro f
  have hm15_1T := cert_le_R cert_h5_am15_y1_sup ok_h5_am15_y1_sup (-3 / 2) 5 true 0
    true 3 7 1043 10000 (by norm_num [cert_h5_am15_y1_sup]) (by decide)
  have hm15_1F := cert_le_R cert_h5_am15_y1_sup ok_h5_am15_y1_sup (-3 / 2) 5 true 0
    false 3 7 1229 10000 (by norm_num [cert_h5_am15_y1_sup]) (by decide)
  have hm15_0T := cert_ge_R cert_h5_am15_y0_sub ok_h5_am15_y0_sub (-3 / 2) 5 false 0
    true 3 7 970 10000 (by norm_num [cert_h5_am15_y0_sub]) (by decide)
  have hm15_0F := cert_ge_R cert_h5_am15_y0_sub ok_h5_am15_y0_sub (-3 / 2) 5 false 0
    false 3 7 1977 10000 (by norm_num [cert_h5_am15_y0_sub]) (by decide)
  have hfm15 : f (-3 / 2) < 1 / 2 := condSplit_center_lt_of_bounds (a := -3 / 2) (h := 5)
    (N_ub := 2272 / 10000) (D0_lb := 2947 / 10000) (p := 1) (q := 2)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  have hp15_1T := cert_le_L cert_h5_a15_y1_sup ok_h5_a15_y1_sup (3 / 2) 5 true 0
    true 3 7 5793 10000 (by norm_num [cert_h5_a15_y1_sup]) (by decide)
  have hp15_1F := cert_le_L cert_h5_a15_y1_sup ok_h5_a15_y1_sup (3 / 2) 5 true 0
    false 3 7 4085 10000 (by norm_num [cert_h5_a15_y1_sup]) (by decide)
  have hp15_0T := cert_ge_L cert_h5_a15_y0_sub ok_h5_a15_y0_sub (3 / 2) 5 false 0
    true 3 7 2228 10000 (by norm_num [cert_h5_a15_y0_sub]) (by decide)
  have hp15_0F := cert_ge_L cert_h5_a15_y0_sub ok_h5_a15_y0_sub (3 / 2) 5 false 0
    false 3 7 2741 10000 (by norm_num [cert_h5_a15_y0_sub]) (by decide)
  have hf15 : f (3 / 2) < 67 / 100 := condSplit_center_lt_of_bounds (a := 3 / 2) (h := 5)
    (N_ub := 9878 / 10000) (D0_lb := 4969 / 10000) (p := 67) (q := 100)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  have h0_1T_lb := cert_ge_L cert_h5_a0_y1_sub ok_h5_a0_y1_sub 0 5 true 0
    true 0 1 3860 10000 (by norm_num [cert_h5_a0_y1_sub]) (by decide)
  have h0_1F_lb := cert_ge_L cert_h5_a0_y1_sub ok_h5_a0_y1_sub 0 5 true 0
    false 0 1 2947 10000 (by norm_num [cert_h5_a0_y1_sub]) (by decide)
  have h0_1T_ub := cert_le_L cert_h5_a0_y1_sup ok_h5_a0_y1_sup 0 5 true 0
    true 0 1 3878 10000 (by norm_num [cert_h5_a0_y1_sup]) (by decide)
  have h0_1F_ub := cert_le_L cert_h5_a0_y1_sup ok_h5_a0_y1_sup 0 5 true 0
    false 0 1 2962 10000 (by norm_num [cert_h5_a0_y1_sup]) (by decide)
  have hsym0 : f 0 = ratchetJointLeft 1 1 4 0 5 true 0 true +
      ratchetJointLeft 1 1 4 0 5 true 0 false := by
    have hs := condSplitPrior_ratchetJoint_center_symm_eq 5 one_pos one_pos
      (by norm_num : (0 : ℝ) < 4) .left
    simpa only [ratchetJoint_apply] using hs
  have hf0_gt : 67 / 100 < f 0 := by rw [hsym0]; linarith
  have hf0_lt : f 0 < 685 / 1000 := by rw [hsym0]; linarith
  have h05_1T := cert_ge_L cert_h5_a05_y1_sub ok_h5_a05_y1_sub (1 / 2) 5 true 0
    true 1 5 5415 10000 (by norm_num [cert_h5_a05_y1_sub]) (by decide)
  have h05_1F := cert_ge_L cert_h5_a05_y1_sub ok_h5_a05_y1_sub (1 / 2) 5 true 0
    false 1 5 3504 10000 (by norm_num [cert_h5_a05_y1_sub]) (by decide)
  have h05_0T := cert_le_L cert_h5_a05_y0_sup ok_h5_a05_y0_sup (1 / 2) 5 false 0
    true 1 5 1702 10000 (by norm_num [cert_h5_a05_y0_sup]) (by decide)
  have h05_0F := cert_le_L cert_h5_a05_y0_sup ok_h5_a05_y0_sup (1 / 2) 5 false 0
    false 1 5 2299 10000 (by norm_num [cert_h5_a05_y0_sup]) (by decide)
  have hf05 : 685 / 1000 < f (1 / 2) := condSplit_center_gt_of_bounds (a := 1 / 2) (h := 5)
    (N_lb := 8919 / 10000) (D0_ub := 4001 / 10000) (p := 685) (q := 1000)
    (by constructor <;> norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)
  refine ⟨hfm15, hf15, hf0_gt, hf0_lt, hf05, ?_, ?_⟩
  · intro hm
    have hle := hm (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (-2) 2)
      (by constructor <;> norm_num : (3 / 2 : ℝ) ∈ Ioo (-2) 2) (by norm_num)
    linarith
  · intro ha
    have hle := ha (by constructor <;> norm_num : (0 : ℝ) ∈ Ioo (-2) 2)
      (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Ioo (-2) 2) (by norm_num)
    linarith

/-- **Nonzero-`h` Fig. 5 / Fig. 6 non-vacuity witness (`D = 1, r = 1, L = 4`, `h = ±5`)**:
simultaneously certifies the piecewise-linear ratchet BCs, marginalization, `[0, 1]` conditional
normalization at nonzero `h = 5`, symmetric-apex (`a = 0`) directional bias (`h = -5` vs `h = 5`),
asymmetric-apex (`a = -3 / 2`) below-`1 / 2` crossing at `h = 5`, and non-monotonicity of
`a ↦ \Pi(\mathrm{on} \mid -L / 2, x = 0)` on `(-L / 2, L / 2)` for both `h = -5` and `h = 5`. -/
theorem exists_intermittentRatchet_fig5_fig6_witness :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4
    let cond : ℝ → ℝ → ℝ := fun a h ↦
      condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a h) .left true
    Continuous (ratchetPotential L (1 / 2) 5) ∧
      ratchetPotential L (1 / 2) 5 (1 / 2) = 5 ∧
      (ratchetGenerator r).IsMarkovGenerator ∧
      (∀ y₁ y₀, IsDirichletSplitBC (-L / 2) (L / 2) (if y₁ = y₀ then 1 else 0)
        (fun s x ↦ ratchetJoint D r L (1 / 2) 5 s y₁ x y₀)) ∧
      (∀ y₀, ∑ s : SplitSide, marginalSplit Measure.count (ratchetJoint D r L (1 / 2) 5) s 0 y₀ =
        1) ∧
      (0 ≤ cond (1 / 2) 5 ∧ cond (1 / 2) 5 ≤ 1) ∧
      (condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
          (ratchetJoint D r L (1 / 2) 5) .left true +
        condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
          (ratchetJoint D r L (1 / 2) 5) .left false = 1) ∧
      cond 0 (-5) < 1 / 2 ∧ 1 / 2 < cond 0 5 ∧ cond (-3 / 2) 5 < 1 / 2 ∧
      (¬ MonotoneOn (fun a ↦ cond a (-5)) (Ioo (-L / 2) (L / 2)) ∧
        ¬ AntitoneOn (fun a ↦ cond a (-5)) (Ioo (-L / 2) (L / 2))) ∧
      (¬ MonotoneOn (fun a ↦ cond a 5) (Ioo (-L / 2) (L / 2)) ∧
        ¬ AntitoneOn (fun a ↦ cond a 5) (Ioo (-L / 2) (L / 2))) := by
  intro D r L cond
  have ha05 : (1 / 2 : ℝ) ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L]
  have hx0_Ioo : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num [L]
  have hx0_Icc : (0 : ℝ) ∈ Icc (-L / 2) (L / 2) := Ioo_subset_Icc_self hx0_Ioo
  have hneg := ratchet_fig6_neg_h_nonmonotone
  have hpos := ratchet_fig6_pos_h_nonmonotone
  have hIoo : Ioo (-L / 2) (L / 2) = Ioo (-2 : ℝ) 2 := by norm_num [L]
  refine ⟨continuous_ratchetPotential 5 ha05, ratchetPotential_apex 5 ha05,
    isMarkovGenerator_ratchetGenerator one_pos.le,
    fun y₁ y₀ ↦ isDirichletSplitBC_ratchetJoint 5 one_pos one_pos ha05 y₁ y₀,
    fun y₀ ↦ sum_marginalSplit_ratchetJoint_eq_one 5 one_pos one_pos ha05 hx0_Icc y₀,
    ⟨condSplitPrior_ratchetJoint_dirac_nonneg rntUniformBoolPrior 5 one_pos one_pos ha05 hx0_Icc
        .left true,
      condSplitPrior_ratchetJoint_dirac_le_one rntUniformBoolPrior 5 one_pos one_pos ha05 hx0_Icc
        .left true⟩,
    condSplitPrior_ratchetJoint_dirac_true_add_false rntUniformBoolPrior 5 one_pos one_pos ha05
      hx0_Ioo .left,
    hneg.2.2.2.1,
    condSplitPrior_ratchetJoint_center_pos_h_gt_half one_pos one_pos (by norm_num : (0 : ℝ) < L)
      (by norm_num) .left,
    hpos.1,
    ⟨by rw [hIoo]; exact hneg.2.2.2.2.1, by rw [hIoo]; exact hneg.2.2.2.2.2⟩,
    ⟨by rw [hIoo]; exact hpos.2.2.2.2.2.1, by rw [hIoo]; exact hpos.2.2.2.2.2.2⟩⟩

end Papers.arxiv_2508_07386

end
