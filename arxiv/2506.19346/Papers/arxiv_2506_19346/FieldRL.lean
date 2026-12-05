module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19346.Defs
public import Papers.arxiv_2506_19346.CodingPrelims
public import Papers.arxiv_2506_19346.SubsetSumVanishing
public import Papers.arxiv_2506_19346.DualWeightCount

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Roth-Lempel Codes over Full Finite Fields: NMDS and Boundary MDS Regimes

This module formalizes Section 4 of Zhonghao Liang and Qunying Liao,
*"Two classes of NMDS codes from Roth-Lempel codes"* (`arXiv:2506.19346v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19346.hammingMinDist_rothLempelCode_field_euclideanDual`,
  `Papers.arxiv_2506_19346.weightDistribution_rothLempelCode_field_euclideanDual_eq_of_not_dvd`,
  `Papers.arxiv_2506_19346.weightDistribution_rothLempelCode_field_euclideanDual_eq_of_dvd`:
  minimum distance `k` and exact `7`-case formula for `A_k^⊥` of the Euclidean dual of
  `RL_k(𝔽_q, M)`.
* `Papers.arxiv_2506_19346.isNMDS_rothLempelCode_field`,
  `Papers.arxiv_2506_19346.weightDistribution_min_rothLempelCode_field_eq_of_not_dvd`,
  `Papers.arxiv_2506_19346.weightDistribution_min_rothLempelCode_field_eq_of_dvd`:
  proof that `RL_k(𝔽_q, M)` is a `[q + 2, k, q + 2 - k]_q` NMDS code together with its exact
  minimum-weight multiplicity `A_{q + 2 - k}`.
* `Papers.arxiv_2506_19346.isMDS_rothLempelCode_field_three_of_char_two`,
  `Papers.arxiv_2506_19346.isMDS_rothLempelCode_field_pred_of_char_two`,
  `Papers.arxiv_2506_19346.isMDS_rothLempelCode_field_rothLempelZeroMat`:
  proof that `RL_k(𝔽_q, M_0)` is MDS with parameters `[q + 2, 3, q]_q` or `[q + 2, q - 1, 4]_q`
  when `char(𝔽_q) = 2` and `k ∈ {3, q - 1}`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2506_19346

section FieldNMDS

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
private lemma field_range_bounds {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2)) :
    3 ≤ k ∧ k ≤ Fintype.card F ∧ 3 ≤ Fintype.card F := by
  rcases hk with ⟨hk4, hkq, _⟩ | ⟨hk3, hkq, _⟩ <;> omega

private lemma subsetSumCount_univ_sub_one_ne_zero {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    (b : F) :
    subsetSumCount (Finset.univ : Finset F) (k - 1) b ≠ 0 := by
  set p := ringChar F
  set q := Fintype.card F
  have hp : p.Prime := CharP.char_is_prime F p
  have hp_dvd : p ∣ q := ringChar_dvd_card
  rcases hk with ⟨hk4, hkq, hp2⟩ | ⟨hk3, hkq, hp_ne⟩
  · intro h0
    have hiff := (subsetSumCount_field_eq_zero_iff (by omega : 2 ≤ k - 1)
      (by omega : k - 1 ≤ q - 2) b).mp h0
    rcases hiff with ⟨_, ⟨hk_eq, _⟩ | ⟨hk_eq, _⟩⟩ <;> omega
  · by_cases hlt : k < q
    · intro h0
      have hiff := (subsetSumCount_field_eq_zero_iff (by omega : 2 ≤ k - 1)
        (by omega : k - 1 ≤ q - 2) b).mp h0
      rcases hiff with ⟨hev, _⟩
      have h2_dvd : 2 ∣ q := even_iff_two_dvd.mp hev
      have hchar_p : CharP F p := ringChar.charP F
      have : Fact p.Prime := ⟨hp⟩
      let _alg : Algebra (ZMod p) F := ZMod.algebra F p
      have hpow : q = p ^ Module.finrank (ZMod p) F := by
        simpa [q, ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := F))
      rw [hpow] at h2_dvd
      have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd
      have hp_eq2 : p = 2 := (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h2p
      exact hp_ne hp_eq2
    · have hkq_eq : k = q := by omega
      subst hkq_eq
      have hnot_dvd : ¬ (p ∣ q - 1) := by
        intro hdvd
        have h1 : p ∣ q - (q - 1) := Nat.dvd_sub hp_dvd hdvd
        have hq1 : 1 ≤ q := Fintype.card_pos
        rw [show q - (q - 1) = 1 by omega] at h1
        exact hp.not_dvd_one h1
      have hf := subsetSumCount_field_eq (by omega : q - 1 ≤ q) b
      have hnot_dvd' : ¬ ringChar F ∣ q - 1 := hnot_dvd
      rw [ite_eq_left hnot_dvd'] at hf
      have hch : q.choose (q - 1) = q := by
        rw [Nat.choose_symm_of_eq_add (by omega : q = (q - 1) + 1), Nat.choose_one_right]
      rw [hch] at hf
      intro h0
      rw [h0, Nat.cast_zero, mul_zero] at hf
      have hq_pos : (0 : ℤ) < q := by exact_mod_cast Fintype.card_pos
      omega

private lemma weightDistribution_field_dual_k_pos {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    0 < ((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution
      k := by
  obtain ⟨hk3, _, hq3⟩ := field_range_bounds hk
  rw [weightDistribution_rothLempelCode_euclideanDual_k_eq Function.injective_id hk3 hM]
  simp only [Finset.image_id]
  have hq1 : 0 < Fintype.card F - 1 := by omega
  have hcol : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [Matrix.det_fin_two, h.1, h.2] at hM
    simp at hM
  refine Nat.mul_pos hq1 ?_
  rcases hcol with h00 | h01
  · simp only [h00, ↓reduceIte]
    exact Nat.add_pos_left (Nat.pos_of_ne_zero (subsetSumCount_univ_sub_one_ne_zero hk _)) _
  · simp only [h01, ↓reduceIte]
    exact Nat.add_pos_right _ (Nat.pos_of_ne_zero (subsetSumCount_univ_sub_one_ne_zero hk _))

private lemma field_dual_k_formula_step {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (Fintype.card F : ℤ) *
        (((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution
          k : ℤ) =
      ((Fintype.card F : ℤ) - 1) *
        ((if M 0 0 = 0 then 0
          else (Fintype.card F : ℤ) *
            (subsetSumCount (Finset.univ : Finset F) (k - 1) (M 1 0 / M 0 0) : ℤ)) +
         (if M 0 1 = 0 then 0
          else (Fintype.card F : ℤ) *
            (subsetSumCount (Finset.univ : Finset F) (k - 1) (M 1 1 / M 0 1) : ℤ))) := by
  obtain ⟨hk3, _, hq3⟩ := field_range_bounds hk
  rw [weightDistribution_rothLempelCode_euclideanDual_k_eq Function.injective_id hk3 hM]
  simp only [Finset.image_id]
  push_cast [show 1 ≤ Fintype.card F by omega]
  split_ifs <;> ring

omit [Fintype F] [DecidableEq F] in
private lemma field_matrix_case_split {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) ∨
    (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
    (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) ∨
    (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
    (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) ∨
    (M 0 1 * M 1 0 ≠ 0 ∧ M 0 0 = 0 ∧ M 1 1 = 0) ∨
    (M 1 1 * M 0 0 ≠ 0 ∧ M 1 0 = 0 ∧ M 0 1 = 0) := by
  rw [Matrix.det_fin_two] at hM
  by_cases h00 : M 0 0 = 0 <;> by_cases h01 : M 0 1 = 0 <;>
    by_cases h10 : M 1 0 = 0 <;> by_cases h11 : M 1 1 = 0
  all_goals simp [h00, h01, h10, h11] at hM ⊢

/-- **Dual minimum distance (`\label{C3dualweight}`, first part)**: For `4 ≤ k ≤ q - 2` with
`char(𝔽_q) = 2`, or `3 ≤ k ≤ q` with `char(𝔽_q) ≠ 2`, and `M ∈ GL_2(𝔽_q)`, the Euclidean dual of
`RL_k(𝔽_q, M)` has minimum Hamming distance `k`. -/
theorem hammingMinDist_rothLempelCode_field_euclideanDual {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    ((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).hammingMinDist = k := by
  obtain ⟨hk3, hkq, _⟩ := field_range_bounds hk
  have hnmds := isNMDS_rothLempelCode_of_weight_k_dual_pos Function.injective_id hk3 hkq hM
    (weightDistribution_field_dual_k_pos hk hM)
  rw [hnmds.hammingMinDist_euclideanDual_eq, finrank_rothLempelCode Function.injective_id hkq M]

/-- **Dual minimum-weight count (`\label{C3dualweight}`, case `p ∤ k - 1`)**: When
`ringChar F ∤ k - 1`, `q · A_k^⊥` equals `2(q - 1) binom(q, k - 1)` when `M_{0,0} M_{0,1} ≠ 0`, and
`(q - 1) binom(q, k - 1)` otherwise. -/
theorem weightDistribution_rothLempelCode_field_euclideanDual_eq_of_not_dvd {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hndvd : ¬ (ringChar F ∣ k - 1)) :
    (Fintype.card F : ℤ) *
        (((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution
          k : ℤ) =
      if (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
          (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) := by
  obtain ⟨_, hkq, _⟩ := field_range_bounds hk
  rw [field_dual_k_formula_step hk hM]
  have hf1 := subsetSumCount_field_eq (by omega : k - 1 ≤ Fintype.card F) (M 1 0 / M 0 0)
  have hf2 := subsetSumCount_field_eq (by omega : k - 1 ≤ Fintype.card F) (M 1 1 / M 0 1)
  have hndvd' : ¬ ringChar F ∣ k - 1 := hndvd
  rw [hf1, hf2]
  rcases field_matrix_case_split hM with h1 | ⟨h2, e2⟩ | ⟨h3, e3⟩ | ⟨h4, e4⟩ |
    ⟨h5, e5⟩ | ⟨h6, e6a, e6b⟩ | ⟨h7, e7a, e7b⟩
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h1
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h1
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h1
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h1
    have hcond : (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) :=
      Or.inl (mul_ne_zero (mul_ne_zero (mul_ne_zero h00 h01) h10) h11)
    rw [ite_eq_left hndvd, ite_eq_left hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_left hcond]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h2
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h2
    have hcond : (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) :=
      Or.inr (Or.inl ⟨h2, e2⟩)
    rw [ite_eq_left hndvd, ite_eq_left hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_left hcond]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h3
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h3
    have hcond : (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) :=
      Or.inr (Or.inr ⟨h3, e3⟩)
    rw [ite_eq_left hndvd, ite_eq_left hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_left hcond]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h4
    have hcond : ¬ ((M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by
      simp [e4]
    rw [ite_eq_left hndvd,
      ite_eq_right h00, ite_eq_left e4, ite_eq_right hcond]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h5
    have hcond : ¬ ((M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by
      simp [e5]
    rw [ite_eq_left e5, ite_eq_right h01, ite_eq_left hndvd, ite_eq_right hcond]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h6
    have hcond : ¬ ((M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by
      simp [e6a]
    rw [ite_eq_left e6a, ite_eq_right h01, ite_eq_left hndvd, ite_eq_right hcond]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h7
    have hcond : ¬ ((M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
        (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by
      simp [e7b]
    rw [ite_eq_right h00, ite_eq_left e7b, ite_eq_left hndvd, ite_eq_right hcond]
    ring

/-- **Dual minimum-weight count (`\label{C3dualweight}`, case `p ∣ k - 1`)**: Exact `7`-case
formula for `q · A_k^⊥` when `ringChar F ∣ k - 1`. -/
theorem weightDistribution_rothLempelCode_field_euclideanDual_eq_of_dvd {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hdvd : ringChar F ∣ k - 1) :
    (Fintype.card F : ℤ) *
        (((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution
          k : ℤ) =
      if M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * (2 * ((Fintype.card F : ℤ) - 1)) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) *
            ((Fintype.card F : ℤ) ^ 2 - 3 * (Fintype.card F : ℤ) + 2) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
          (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) then
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) ^ 2 *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ) := by
  obtain ⟨_, hkq, _⟩ := field_range_bounds hk
  rw [field_dual_k_formula_step hk hM]
  have hf1 := subsetSumCount_field_eq (by omega : k - 1 ≤ Fintype.card F) (M 1 0 / M 0 0)
  have hf2 := subsetSumCount_field_eq (by omega : k - 1 ≤ Fintype.card F) (M 1 1 / M 0 1)
  rw [hf1, hf2]
  have hndvd : ¬ ¬ ringChar F ∣ k - 1 := not_not.mpr hdvd
  have hsign_flip :
      (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) = -((-1 : ℤ) ^ (k + (k - 1) / ringChar F)) := by
    rw [show k + (k - 1) / ringChar F = (k - 1 + (k - 1) / ringChar F) + 1 by omega, pow_succ]
    ring
  rcases field_matrix_case_split hM with h1 | ⟨h2, e2⟩ | ⟨h3, e3⟩ | ⟨h4, e4⟩ |
    ⟨h5, e5⟩ | ⟨h6, e6a, e6b⟩ | ⟨h7, e7a, e7b⟩
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h1
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h1
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h1
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h1
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    rw [ite_eq_right hndvd, ite_eq_right hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_left h1, hli1, hli2, hsign_flip]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h2
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h2
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h2
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hli2 : liWanWeight (M 1 1 / M 0 1) = (Fintype.card F : ℤ) - 1 := by
      rw [e2, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e2]
    have hc2 : (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) := Or.inl ⟨h2, e2⟩
    rw [ite_eq_right hndvd, ite_eq_right hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_right hc1, ite_eq_left hc2,
      hli1, hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h3
    have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h3
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h3
    have hli1 : liWanWeight (M 1 0 / M 0 0) = (Fintype.card F : ℤ) - 1 := by
      rw [e3, zero_div, liWanWeight_zero]
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e3]
    have hc2 : (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) := Or.inr ⟨h3, e3⟩
    rw [ite_eq_right hndvd, ite_eq_right hndvd,
      ite_eq_right h00, ite_eq_right h01, ite_eq_right hc1, ite_eq_left hc2,
      hli1, hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h4
    have h10 : M 1 0 ≠ 0 := by intro h; simp [h] at h4
    have hli1 : liWanWeight (M 1 0 / M 0 0) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h10 h00)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e4]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e4]
    have hc3 : (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) := Or.inl ⟨h4, e4⟩
    rw [ite_eq_right hndvd, ite_eq_right h00, ite_eq_left e4,
      ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, hli1, hsign_flip]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h5
    have h11 : M 1 1 ≠ 0 := by intro h; simp [h] at h5
    have hli2 : liWanWeight (M 1 1 / M 0 1) = -1 :=
      liWanWeight_of_ne_zero (div_ne_zero h11 h01)
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e5]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e5]
    have hc3 : (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) := Or.inr ⟨h5, e5⟩
    rw [ite_eq_left e5, ite_eq_right h01, ite_eq_right hndvd,
      ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc3, hli2, hsign_flip]
    ring
  · have h01 : M 0 1 ≠ 0 := by intro h; simp [h] at h6
    have hli2 : liWanWeight (M 1 1 / M 0 1) = (Fintype.card F : ℤ) - 1 := by
      rw [e6b, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e6a]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e6a]
    have hc3 : ¬ ((M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0)) := by simp [e6b]
    rw [ite_eq_left e6a, ite_eq_right h01, ite_eq_right hndvd,
      ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, hli2]
    ring
  · have h00 : M 0 0 ≠ 0 := by intro h; simp [h] at h7
    have hli1 : liWanWeight (M 1 0 / M 0 0) = (Fintype.card F : ℤ) - 1 := by
      rw [e7a, zero_div, liWanWeight_zero]
    have hc1 : ¬ (M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0) := by simp [e7a]
    have hc2 : ¬ ((M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
        (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0)) := by simp [e7b]
    have hc3 : ¬ ((M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
        (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0)) := by simp [e7a]
    rw [ite_eq_right h00, ite_eq_left e7b, ite_eq_right hndvd,
      ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3, hli1]
    ring

/-- **Main NMDS theorem over `𝔽_q` (`\label{RL2}`, NMDS property)**: For `4 ≤ k ≤ q - 2` with
`char(𝔽_q) = 2`, or `3 ≤ k ≤ q` with `char(𝔽_q) ≠ 2`, and `M ∈ GL_2(𝔽_q)`, the Roth-Lempel code
`RL_k(𝔽_q, M)` is NMDS with parameters `[q + 2, k, q + 2 - k]_q`. -/
theorem isNMDS_rothLempelCode_field {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    TauCeti.IsNMDS (rothLempelCode (id : F → F) k M) := by
  obtain ⟨hk3, hkq, _⟩ := field_range_bounds hk
  exact isNMDS_rothLempelCode_of_weight_k_dual_pos Function.injective_id hk3 hkq hM
    (weightDistribution_field_dual_k_pos hk hM)

private lemma weightDistribution_field_min_eq_dual {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0) :
    (rothLempelCode (id : F → F) k M : Set (F ⊕ Fin 2 → F)).weightDistribution
        (Fintype.card F + 2 - k) =
      ((rothLempelCode (id : F → F) k M).euclideanDual : Set (F ⊕ Fin 2 → F)).weightDistribution
        k := by
  obtain ⟨hk3, hkq, _⟩ := field_range_bounds hk
  have hnmds := isNMDS_rothLempelCode_field hk hM
  have hdim := finrank_rothLempelCode Function.injective_id hkq M
  have hcard : Fintype.card (F ⊕ Fin 2) = Fintype.card F + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have hd : (rothLempelCode (id : F → F) k M : Set (F ⊕ Fin 2 → F)).hammingMinDist =
      Fintype.card (F ⊕ Fin 2) - k := by
    rw [hnmds.hammingMinDist_eq, hdim]
  have hd_dual := hammingMinDist_rothLempelCode_field_euclideanDual hk hM
  simpa [hcard] using weightDistribution_min_eq_euclideanDual hnmds.ne_bot hnmds.ne_top
    hdim hd hd_dual

/-- **Minimum-weight multiplicity of `RL_k(𝔽_q, M)` (`\label{RL2}`, case `p ∤ k - 1`)**: Exact
formula for `q · A_{q + 2 - k}` when `ringChar F ∤ k - 1`. -/
theorem weightDistribution_min_rothLempelCode_field_eq_of_not_dvd {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hndvd : ¬ (ringChar F ∣ k - 1)) :
    (Fintype.card F : ℤ) *
        ((rothLempelCode (id : F → F) k M : Set (F ⊕ Fin 2 → F)).weightDistribution
          (Fintype.card F + 2 - k) : ℤ) =
      if (M 0 0 * M 0 1 * M 1 0 * M 1 1 ≠ 0) ∨
          (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) := by
  rw [weightDistribution_field_min_eq_dual hk hM]
  exact weightDistribution_rothLempelCode_field_euclideanDual_eq_of_not_dvd hk hM hndvd

/-- **Minimum-weight multiplicity of `RL_k(𝔽_q, M)` (`\label{RL2}`, case `p ∣ k - 1`)**: Exact
`7`-case formula for `q · A_{q + 2 - k}` when `ringChar F ∣ k - 1`. -/
theorem weightDistribution_min_rothLempelCode_field_eq_of_dvd {k : ℕ}
    (hk : (4 ≤ k ∧ k ≤ Fintype.card F - 2 ∧ ringChar F = 2) ∨
      (3 ≤ k ∧ k ≤ Fintype.card F ∧ ringChar F ≠ 2))
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.det ≠ 0)
    (hdvd : ringChar F ∣ k - 1) :
    (Fintype.card F : ℤ) *
        ((rothLempelCode (id : F → F) k M : Set (F ⊕ Fin 2 → F)).weightDistribution
          (Fintype.card F + 2 - k) : ℤ) =
      if M 0 0 * M 1 0 * M 0 1 * M 1 1 ≠ 0 then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * (2 * ((Fintype.card F : ℤ) - 1)) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 0 1 * M 1 0 ≠ 0 ∧ M 1 1 = 0) ∨
          (M 0 0 * M 0 1 * M 1 1 ≠ 0 ∧ M 1 0 = 0) then
        2 * ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) *
            ((Fintype.card F : ℤ) ^ 2 - 3 * (Fintype.card F : ℤ) + 2) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else if (M 0 0 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 1 = 0) ∨
          (M 0 1 * M 1 0 * M 1 1 ≠ 0 ∧ M 0 0 = 0) then
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ)
      else
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F).choose (k - 1) : ℤ) +
          (-1 : ℤ) ^ (k - 1 + (k - 1) / ringChar F) * ((Fintype.card F : ℤ) - 1) ^ 2 *
            ((Fintype.card F / ringChar F).choose ((k - 1) / ringChar F) : ℤ) := by
  rw [weightDistribution_field_min_eq_dual hk hM]
  exact weightDistribution_rothLempelCode_field_euclideanDual_eq_of_dvd hk hM hdvd

end FieldNMDS

/-! ### Boundary MDS codes in characteristic `2` -/

section CharacteristicTwoBoundaryMDS

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
private lemma linearIndependent_cols_of_det_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) F}
    (hdet : A.det ≠ 0) :
    LinearIndependent F A.col := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  exact fun j ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul) j

omit [Fintype F] [DecidableEq F] in
private lemma linearIndepOn_col_of_submatrix_det_ne_zero {κ ι : Type*} {m : ℕ}
    {G : Matrix κ ι F} {s : Set ι} (r : Fin m → κ) (c : Fin m → ι)
    (hcrange : Set.range c = s)
    (hdet : (G.submatrix r c).det ≠ 0) :
    LinearIndepOn F G.col s := by
  have hli : LinearIndependent F (fun j : Fin m ↦ fun i : Fin m ↦ G (r i) (c j)) :=
    linearIndependent_cols_of_det_ne_zero hdet
  have hli_full : LinearIndependent F (G.col ∘ c) :=
    hli.of_comp (LinearMap.pi fun i ↦ LinearMap.proj (r i))
  rw [← hcrange, ← Set.image_univ]
  exact LinearIndepOn.image_of_comp c G.col (linearIndepOn_univ_iff.mpr hli_full)

omit [Fintype F] [DecidableEq F] in
private lemma vandermonde_transpose_det_ne_zero {n : ℕ} {x : Fin n → F}
    (hx : Function.Injective x) :
    (Matrix.vandermonde x)ᵀ.det ≠ 0 := by
  rw [Matrix.det_transpose, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact sub_ne_zero.mpr (fun h ↦ hij (hx h).symm)

private lemma split_finset_sum_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (S : Finset (α ⊕ β)) :
    let sL := Finset.univ.filter fun a : α ↦ Sum.inl a ∈ S
    let sR := Finset.univ.filter fun b : β ↦ Sum.inr b ∈ S
    sL.card + sR.card = S.card ∧
      ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x) := by
  intro sL sR
  have hbij : S.card = (sL.image Sum.inl ∪ sR.image Sum.inr).card := by
    congr 1
    ext x
    cases x <;> simp [sL, sR]
  have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
    cases h
  rw [hbij, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  refine ⟨rfl, fun x ↦ ?_⟩
  cases x <;> simp [sL, sR]

private lemma isMDS_rothLempelCode_field_three_antiDiag (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else a) else (if j = 0 then b else 0)
    TauCeti.IsMDS (rothLempelCode (id : F → F) 3 M) := by
  intro M
  have hchar : CharP F 2 := hp ▸ ringChar.charP F
  have hbot : rothLempelCode (id : F → F) 3 M ≠ ⊥ := by
    rw [rothLempelCode_def]
    exact grlCode_ne_bot Function.injective_id 1 (by norm_num) (by omega) 2 M
  have hG := isGeneratorMatrix_rothLempelGeneratorMatrix (id : F → F) (by norm_num : 2 ≤ 3) M
  have hli : LinearIndependent F (rothLempelGeneratorMatrix (id : F → F) 3 M).row := by
    rw [rothLempelGeneratorMatrix_def]
    exact linearIndependent_row_grlGeneratorMatrix Function.injective_id 1
      (by norm_num : 2 ≤ 3) (by omega : 3 ≤ Fintype.card F) M
  have htfae := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hbot hG hli
  rw [htfae, finrank_rothLempelCode Function.injective_id (by omega) M]
  intro s hs
  have hsfin : s.Finite := Set.toFinite s
  let S : Finset (F ⊕ Fin 2) := hsfin.toFinset
  have hScard : S.card = 3 := by simpa [S, Set.ncard_eq_toFinset_card s hsfin] using hs
  let sL := Finset.univ.filter fun u : F ↦ Sum.inl u ∈ S
  let sR := Finset.univ.filter fun j : Fin 2 ↦ Sum.inr j ∈ S
  have hsum_card : sL.card + sR.card = 3 := (split_finset_sum_univ S).1.trans hScard
  have hmem_S : ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x) :=
    (split_finset_sum_univ S).2
  have hsR_le : sR.card ≤ 2 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ sR
  have hrow0 : ∀ y, rothLempelGeneratorMatrix (id : F → F) 3 M 0 y =
      Sum.elim (fun _ : F ↦ (1 : F)) (fun _ : Fin 2 ↦ (0 : F)) y := by
    intro y; cases y <;> simp [rothLempelGeneratorMatrix_apply_inr_of_lt]
  have hrow1 : ∀ y, rothLempelGeneratorMatrix (id : F → F) 3 M 1 y =
      Sum.elim (fun x : F ↦ x) (fun j : Fin 2 ↦ M 0 j) y := by
    intro y
    simpa using congrFun (rothLempelGeneratorMatrix_row_sub_two (id : F → F) (by norm_num : 2 ≤ 3) M
      (r := (1 : Fin 3)) rfl) y
  have hrow2 : ∀ y, rothLempelGeneratorMatrix (id : F → F) 3 M 2 y =
      Sum.elim (fun x : F ↦ x ^ 2) (fun j : Fin 2 ↦ M 1 j) y := by
    intro y
    simpa using congrFun (rothLempelGeneratorMatrix_row_sub_one (id : F → F) (by norm_num : 2 ≤ 3) M
      (r := (2 : Fin 3)) rfl) y
  have hM00 : M 0 0 = 0 := by simp [M]
  have hM01 : M 0 1 = a := by simp [M]
  have hM10 : M 1 0 = b := by simp [M]
  have hM11 : M 1 1 = 0 := by simp [M]
  have hs_eq : (S : Set (F ⊕ Fin 2)) = s := Set.Finite.coe_toFinset hsfin
  rcases (by omega : sR.card = 0 ∨ sR.card = 1 ∨ sR.card = 2) with hR0 | hR1 | hR2
  · have hL3 : sL.card = 3 := by omega
    obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hsL⟩ := Finset.card_eq_three.mp hL3
    let c : Fin 3 → F ⊕ Fin 2 := ![Sum.inl u₀, Sum.inl u₁, Sum.inl u₂]
    have hcrange : Set.range c = s := by
      rw [← hs_eq]
      ext x
      rw [Set.mem_range, Finset.mem_coe, hmem_S, hsL]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [c]
      · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, _⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · have hj' : j ∈ (∅ : Finset (Fin 2)) := Finset.card_eq_zero.mp hR0 ▸ hj
          exact absurd hj' (Finset.notMem_empty j)
    refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
    let A : Matrix (Fin 3) (Fin 3) F :=
      ![![1, 1, 1], ![u₀, u₁, u₂], ![u₀ ^ 2, u₁ ^ 2, u₂ ^ 2]]
    have hsub : (rothLempelGeneratorMatrix (id : F → F) 3 M).submatrix id c = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, c, hrow0, hrow1, hrow2]
    have hdet_eq : A.det = (u₁ - u₀) * (u₂ - u₀) * (u₂ - u₁) := by
      rw [Matrix.det_fin_three]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsub, hdet_eq]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hu01.symm)
      (sub_ne_zero.mpr hu02.symm)) (sub_ne_zero.mpr hu12.symm)
  · have hL2 : sL.card = 2 := by omega
    obtain ⟨u₀, u₁, hu01, hsL⟩ := Finset.card_eq_two.mp hL2
    obtain ⟨j₀, hsR⟩ := Finset.card_eq_one.mp hR1
    let c : Fin 3 → F ⊕ Fin 2 := ![Sum.inl u₀, Sum.inl u₁, Sum.inr j₀]
    have hcrange : Set.range c = s := by
      rw [← hs_eq]
      ext x
      rw [Set.mem_range, Finset.mem_coe, hmem_S, hsL, hsR]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [c]
      · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · simp only [Finset.mem_singleton] at hj
          subst hj
          exact ⟨2, rfl⟩
    refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
    fin_cases j₀
    · let A : Matrix (Fin 3) (Fin 3) F :=
        ![![1, 1, 0], ![u₀, u₁, 0], ![u₀ ^ 2, u₁ ^ 2, b]]
      have hsub : (rothLempelGeneratorMatrix (id : F → F) 3 M).submatrix id c = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, c, hrow0, hrow1, hrow2, hM00, hM10]
      have hdet_eq : A.det = b * (u₁ - u₀) := by
        rw [Matrix.det_fin_three]
        simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        ring
      rw [hsub, hdet_eq]
      exact mul_ne_zero hb (sub_ne_zero.mpr hu01.symm)
    · let A : Matrix (Fin 3) (Fin 3) F :=
        ![![1, 1, 0], ![u₀, u₁, a], ![u₀ ^ 2, u₁ ^ 2, 0]]
      have hsub : (rothLempelGeneratorMatrix (id : F → F) 3 M).submatrix id c = A := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, c, hrow0, hrow1, hrow2, hM01, hM11]
      have hdet_eq : A.det = -a * ((u₁ - u₀) * (u₁ + u₀)) := by
        rw [Matrix.det_fin_three]
        simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        ring
      have hadd_eq_sub : u₁ + u₀ = u₁ - u₀ := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      rw [hsub, hdet_eq, hadd_eq_sub]
      exact mul_ne_zero (neg_ne_zero.mpr ha)
        (mul_ne_zero (sub_ne_zero.mpr hu01.symm) (sub_ne_zero.mpr hu01.symm))
  · have hL1 : sL.card = 1 := by omega
    obtain ⟨u₀, hsL⟩ := Finset.card_eq_one.mp hL1
    have hsR_univ : sR = Finset.univ := Finset.eq_univ_of_card sR (by simpa using hR2)
    let c : Fin 3 → F ⊕ Fin 2 := ![Sum.inl u₀, Sum.inr 0, Sum.inr 1]
    have hcrange : Set.range c = s := by
      rw [← hs_eq]
      ext x
      rw [Set.mem_range, Finset.mem_coe, hmem_S, hsL, hsR_univ]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [c]
      · rintro (⟨u, hu, rfl⟩ | ⟨j, _, rfl⟩)
        · simp only [Finset.mem_singleton] at hu
          subst hu
          exact ⟨0, rfl⟩
        · fin_cases j
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
    refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
    let A : Matrix (Fin 3) (Fin 3) F :=
      ![![1, 0, 0], ![u₀, 0, a], ![u₀ ^ 2, b, 0]]
    have hsub : (rothLempelGeneratorMatrix (id : F → F) 3 M).submatrix id c = A := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, c, hrow0, hrow1, hrow2, hM00, hM01, hM10, hM11]
    have hdet_eq : A.det = -(a * b) := by
      rw [Matrix.det_fin_three]
      simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    rw [hsub, hdet_eq]
    exact neg_ne_zero.mpr (mul_ne_zero ha hb)

omit [Fintype F] [DecidableEq F] in
private lemma field_pred_antiDiag_case0 {m : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    {S : Finset (F ⊕ Fin 2)} {sL : Finset F} {sR : Finset (Fin 2)}
    (hL : sL.card = m + 3) (hR0 : sR.card = 0)
    (hmem_S : ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x)) :
    LinearIndepOn F (rothLempelGeneratorMatrix (id : F → F) (m + 3) M).col
      (S : Set (F ⊕ Fin 2)) := by
  let e : Fin (m + 3) ≃ sL := (Fintype.equivFinOfCardEq (by simp [hL])).symm
  let x : Fin (m + 3) → F := fun r ↦ (e r).1
  have hxinj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  let c : Fin (m + 3) → F ⊕ Fin 2 := fun r ↦ Sum.inl (x r)
  have hcrange : Set.range c = (S : Set (F ⊕ Fin 2)) := by
    ext y
    rw [Set.mem_range, Finset.mem_coe, hmem_S]
    constructor
    · rintro ⟨r, rfl⟩
      exact Or.inl ⟨x r, (e r).2, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, _⟩)
      · exact ⟨e.symm ⟨u, hu⟩, by simp [c, x]⟩
      · have hj' : j ∈ (∅ : Finset (Fin 2)) := Finset.card_eq_zero.mp hR0 ▸ hj
        exact absurd hj' (Finset.notMem_empty j)
  refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
  have hsub : (rothLempelGeneratorMatrix (id : F → F) (m + 3) M).submatrix id c =
      (Matrix.vandermonde x)ᵀ := by
    ext r t
    simp [c, Matrix.vandermonde_apply]
  rw [hsub]
  exact vandermonde_transpose_det_ne_zero hxinj

omit [DecidableEq F] in
private lemma field_pred_antiDiag_case1 (hp : ringChar F = 2) {m : ℕ}
    (hq : Fintype.card F = m + 4) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) F} (hM00 : M 0 0 = 0) (hM01 : M 0 1 = a)
    (hM10 : M 1 0 = b) (hM11 : M 1 1 = 0)
    {S : Finset (F ⊕ Fin 2)} {sL : Finset F} {sR : Finset (Fin 2)}
    (hL : sL.card = m + 2) (hR1 : sR.card = 1)
    (hmem_S : ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x)) :
    LinearIndepOn F (rothLempelGeneratorMatrix (id : F → F) (m + 3) M).col
      (S : Set (F ⊕ Fin 2)) := by
  classical
  obtain ⟨j₀, hsR⟩ := Finset.card_eq_one.mp hR1
  let e : Fin (m + 2) ≃ sL := (Fintype.equivFinOfCardEq (by simp [hL])).symm
  let x : Fin (m + 2) → F := fun r ↦ (e r).1
  have hxinj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  let c : Fin ((m + 2) + 1) → F ⊕ Fin 2 := Fin.snoc (fun t ↦ Sum.inl (x t)) (Sum.inr j₀)
  have hcrange : Set.range c = (S : Set (F ⊕ Fin 2)) := by
    ext y
    rw [Set.mem_range, Finset.mem_coe, hmem_S, hsR]
    constructor
    · rintro ⟨t, rfl⟩
      refine Fin.lastCases ?_ (fun r ↦ ?_) t
      · simp [c]
      · exact Or.inl ⟨x r, (e r).2, by simp [c]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨(e.symm ⟨u, hu⟩).castSucc, by simp [c, x]⟩
      · simp only [Finset.mem_singleton] at hj
        subst hj
        exact ⟨Fin.last (m + 2), by simp [c]⟩
  refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
  let G := rothLempelGeneratorMatrix (id : F → F) (m + 3) M
  let A : Matrix (Fin ((m + 2) + 1)) (Fin ((m + 2) + 1)) F := G.submatrix id c
  have hA_eq := Matrix.det_succ_column A (Fin.last (m + 2))
  have hk2 : 2 ≤ m + 3 := by omega
  fin_cases j₀
  · rw [hA_eq]
    have hterm : ∀ i : Fin ((m + 2) + 1),
        (-1 : F) ^ ((i : ℕ) + (Fin.last (m + 2) : ℕ)) * A i (Fin.last (m + 2)) *
          (A.submatrix i.succAbove (Fin.last (m + 2)).succAbove).det =
        if i = Fin.last (m + 2) then
          (-1 : F) ^ ((m + 2) + (m + 2)) * b * (Matrix.vandermonde x)ᵀ.det
        else 0 := by
      intro i
      have hcol_last : c (Fin.last (m + 2)) = Sum.inr 0 := by simp [c]
      by_cases hi : i = Fin.last (m + 2)
      · subst hi
        have hA_entry : A (Fin.last (m + 2)) (Fin.last (m + 2)) = b := by
          simp only [A, Matrix.submatrix_apply, id_eq, hcol_last]
          have hr1 := congrFun (rothLempelGeneratorMatrix_row_sub_one (id : F → F) hk2 M
            (r := Fin.last (m + 2)) (by simp)) (Sum.inr 0)
          simpa [G, hM10] using hr1
        have hA_sub : A.submatrix (Fin.last (m + 2)).succAbove (Fin.last (m + 2)).succAbove =
            (Matrix.vandermonde x)ᵀ := by
          ext r t
          simp [A, G, c, Matrix.vandermonde_apply]
        rw [hA_entry, hA_sub]
        simp
      · simp only [hi, ↓reduceIte]
        have hi_lt : (i : ℕ) < m + 2 := Fin.lt_last_iff_ne_last.mpr hi
        have hzero : A i (Fin.last (m + 2)) = 0 := by
          simp only [A, Matrix.submatrix_apply, id_eq, hcol_last]
          by_cases hi2 : (i : ℕ) < m + 1
          · exact rothLempelGeneratorMatrix_apply_inr_of_lt (id : F → F) (m + 3) M hi2 0
          · have hi_eq : (i : ℕ) = (m + 3) - 2 := by omega
            have hr2 := congrFun (rothLempelGeneratorMatrix_row_sub_two (id : F → F) hk2 M
              (r := i) hi_eq) (Sum.inr 0)
            simpa [hM00] using hr2
        rw [hzero, mul_zero, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last (m + 2)) _]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hb)
      (vandermonde_transpose_det_ne_zero hxinj)
  · rw [hA_eq]
    let i₀ : Fin ((m + 2) + 1) := (Fin.last (m + 1)).castSucc
    have hterm : ∀ i : Fin ((m + 2) + 1),
        (-1 : F) ^ ((i : ℕ) + (Fin.last (m + 2) : ℕ)) * A i (Fin.last (m + 2)) *
          (A.submatrix i.succAbove (Fin.last (m + 2)).succAbove).det =
        if i = i₀ then
          (-1 : F) ^ ((m + 1) + (m + 2)) * a * (vandermondeSkipLast x).det
        else 0 := by
      intro i
      have hcol_last : c (Fin.last (m + 2)) = Sum.inr 1 := by simp [c]
      by_cases hi : i = i₀
      · subst hi
        have hA_entry : A i₀ (Fin.last (m + 2)) = a := by
          simp only [A, Matrix.submatrix_apply, id_eq, hcol_last]
          have hr2 := congrFun (rothLempelGeneratorMatrix_row_sub_two (id : F → F) hk2 M
            (r := i₀) (by simp [i₀])) (Sum.inr 1)
          simpa [G, hM01] using hr2
        have hA_sub : A.submatrix i₀.succAbove (Fin.last (m + 2)).succAbove =
            vandermondeSkipLast x := by
          ext r t
          simp only [A, Matrix.submatrix_apply, id_eq, Fin.succAbove_last, c, Fin.snoc_castSucc,
            G, rothLempelGeneratorMatrix_apply_inl, vandermondeSkipLast_apply]
          by_cases hr_lt : (r : ℕ) < (m + 2) - 1
          · have hlt' : r.castSucc < i₀ := by
              simp only [i₀, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
              omega
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.val_castSucc]
            simp only [hr_lt, ↓reduceIte]
          · have hle' : i₀ ≤ r.castSucc := by
              simp only [i₀, Fin.le_def, Fin.val_castSucc, Fin.val_last]
              omega
            have hr_eq : (r : ℕ) + 1 = m + 2 := by
              have := r.isLt; omega
            rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.val_succ, hr_eq]
            simp only [hr_lt, ↓reduceIte]
        rw [hA_entry, hA_sub]
        simp [i₀]
      · simp only [hi, ↓reduceIte]
        have hzero : A i (Fin.last (m + 2)) = 0 := by
          simp only [A, Matrix.submatrix_apply, id_eq, hcol_last]
          by_cases hi_lt : (i : ℕ) < m + 1
          · exact rothLempelGeneratorMatrix_apply_inr_of_lt (id : F → F) (m + 3) M hi_lt 1
          · have hi_ne : (i : ℕ) ≠ m + 1 := fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
            have hi_eq : (i : ℕ) = (m + 3) - 1 := by
              have := i.isLt; omega
            have hr1 := congrFun (rothLempelGeneratorMatrix_row_sub_one (id : F → F) hk2 M
              (r := i) hi_eq) (Sum.inr 1)
            simpa [hM11] using hr1
        rw [hzero, mul_zero, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ i₀ _]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [det_vandermondeSkipLast (by omega : 1 ≤ m + 2)]
    have hsum_ne : ∑ t : Fin (m + 2), x t ≠ 0 := by
      have hsum_eq : ∑ t : Fin (m + 2), x t = ∑ u ∈ sL, u := by
        rw [← Finset.sum_coe_sort sL]
        exact Fintype.sum_equiv e (fun t ↦ (e t).1) (fun u ↦ (u : F)) (fun _ ↦ rfl)
      rw [hsum_eq]
      have hcompl_card : (Finset.univ \ sL).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hq, hL]
        omega
      obtain ⟨u₁, u₂, hu12, hcompl⟩ := Finset.card_eq_two.mp hcompl_card
      have huniv_sum : ∑ u : F, u = 0 := by
        simpa using FiniteField.sum_pow_lt_card_sub_one (K := F) 1 (by omega)
      have hadd := Finset.sum_sdiff (Finset.subset_univ sL) (f := fun u : F ↦ u)
      rw [hcompl, Finset.sum_pair hu12, huniv_sum] at hadd
      have hchar : CharP F 2 := hp ▸ ringChar.charP F
      have hsum_sL : ∑ u ∈ sL, u = u₁ - u₂ := by
        have h1 : (∑ u ∈ sL, u) + (u₁ + u₂) = 0 := by simpa [add_comm] using hadd
        have h2 : (∑ u ∈ sL, u) + (u₁ + u₂) + (u₁ + u₂) = 0 + (u₁ + u₂) :=
          congrArg (· + (u₁ + u₂)) h1
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h2
        rw [h2, sub_eq_add_neg, CharTwo.neg_eq]
      rw [hsum_sL]
      exact sub_ne_zero.mpr hu12
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ha) (mul_ne_zero hsum_ne ?_)
    have hv := vandermonde_transpose_det_ne_zero hxinj
    rwa [Matrix.det_transpose] at hv

omit [Fintype F] [DecidableEq F] in
private lemma field_pred_antiDiag_case2 {m : ℕ} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {M : Matrix (Fin 2) (Fin 2) F} (hM00 : M 0 0 = 0) (hM01 : M 0 1 = a)
    (hM10 : M 1 0 = b) (hM11 : M 1 1 = 0)
    {S : Finset (F ⊕ Fin 2)} {sL : Finset F} {sR : Finset (Fin 2)}
    (hL : sL.card = m + 1) (hR2 : sR.card = 2)
    (hmem_S : ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x)) :
    LinearIndepOn F (rothLempelGeneratorMatrix (id : F → F) (m + 3) M).col
      (S : Set (F ⊕ Fin 2)) := by
  have hsR_univ : sR = Finset.univ := Finset.eq_univ_of_card sR (by simpa using hR2)
  let e : Fin (m + 1) ≃ sL := (Fintype.equivFinOfCardEq (by simp [hL])).symm
  let x : Fin (m + 1) → F := fun r ↦ (e r).1
  have hxinj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  let fidx : Fin ((m + 1) + 2) ≃ Fin (m + 1) ⊕ Fin 2 := finSumFinEquiv.symm
  let c : Fin (m + 3) → F ⊕ Fin 2 := fun t ↦ Sum.map x id (fidx t)
  have hcrange : Set.range c = (S : Set (F ⊕ Fin 2)) := by
    ext y
    rw [Set.mem_range, Finset.mem_coe, hmem_S, hsR_univ]
    constructor
    · rintro ⟨t, rfl⟩
      cases ht : fidx t with
      | inl r => exact Or.inl ⟨x r, (e r).2, by simp [c, ht]⟩
      | inr j => exact Or.inr ⟨j, Finset.mem_univ j, by simp [c, ht]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨j, _, rfl⟩)
      · refine ⟨fidx.symm (Sum.inl (e.symm ⟨u, hu⟩)), ?_⟩
        simp [c, x]
      · refine ⟨fidx.symm (Sum.inr j), ?_⟩
        simp [c]
  refine linearIndepOn_col_of_submatrix_det_ne_zero id c hcrange ?_
  let G := rothLempelGeneratorMatrix (id : F → F) (m + 3) M
  let B : Matrix (Fin (m + 1) ⊕ Fin 2) (Fin (m + 1) ⊕ Fin 2) F :=
    G.submatrix fidx.symm (Sum.map x id)
  have hdet_eq : (G.submatrix id c).det = B.det := by
    have hsub_eq : G.submatrix id c = B.submatrix fidx fidx := by
      ext r t
      simp [B, c]
    rw [hsub_eq, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  have hk2 : 2 ≤ m + 3 := by omega
  have hblocks : B = Matrix.fromBlocks (Matrix.vandermonde x)ᵀ 0
      (Matrix.of fun (s' : Fin 2) (t : Fin (m + 1)) ↦ (x t) ^ ((m + 1) + (s' : ℕ))) M := by
    ext i j
    have hfidx_val : ∀ z : Fin (m + 1) ⊕ Fin 2,
        (fidx.symm z : ℕ) = Sum.elim (fun r : Fin (m + 1) ↦ (r : ℕ))
          (fun s' : Fin 2 ↦ (m + 1) + (s' : ℕ)) z := by
      intro z
      cases z <;> simp [fidx]
    cases i with
    | inl r =>
      cases j with
      | inl t =>
        simp [B, G, hfidx_val, Matrix.vandermonde_apply]
      | inr j' =>
        simp only [B, Matrix.submatrix_apply, Sum.map_inr, id_eq, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, G]
        exact rothLempelGeneratorMatrix_apply_inr_of_lt (id : F → F) (m + 3) M
          (by rw [hfidx_val]; simp; omega) j'
    | inr s' =>
      cases j with
      | inl t =>
        simp [B, G, hfidx_val]
      | inr j' =>
        simp only [B, Matrix.submatrix_apply, Sum.map_inr, id_eq, Matrix.fromBlocks_apply₂₂, G]
        fin_cases s'
        · have hr2 := congrFun (rothLempelGeneratorMatrix_row_sub_two (id : F → F) hk2 M
            (r := fidx.symm (Sum.inr 0)) (by rw [hfidx_val]; simp)) (Sum.inr j')
          simpa using hr2
        · have hr1 := congrFun (rothLempelGeneratorMatrix_row_sub_one (id : F → F) hk2 M
            (r := fidx.symm (Sum.inr 1)) (by rw [hfidx_val]; simp)) (Sum.inr j')
          simpa using hr1
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, hM00, hM01, hM10, hM11]
  have hMdet : (0 : F) * 0 - a * b ≠ 0 := by
    rw [zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero ha hb)
  exact mul_ne_zero (vandermonde_transpose_det_ne_zero hxinj) hMdet

private lemma isMDS_rothLempelCode_field_pred_antiDiag (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else a) else (if j = 0 then b else 0)
    TauCeti.IsMDS (rothLempelCode (id : F → F) (Fintype.card F - 1) M) := by
  intro M
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card F = m + 4 := ⟨Fintype.card F - 4, by omega⟩
  rw [hm, show m + 4 - 1 = m + 3 by omega]
  have hk2 : 2 ≤ m + 3 := by omega
  have hkq : m + 3 ≤ Fintype.card F := by omega
  have hbot : rothLempelCode (id : F → F) (m + 3) M ≠ ⊥ := by
    rw [rothLempelCode_def]
    exact grlCode_ne_bot Function.injective_id 1 (by omega) hkq 2 M
  have hG := isGeneratorMatrix_rothLempelGeneratorMatrix (id : F → F) hk2 M
  have hli : LinearIndependent F (rothLempelGeneratorMatrix (id : F → F) (m + 3) M).row := by
    rw [rothLempelGeneratorMatrix_def]
    exact linearIndependent_row_grlGeneratorMatrix Function.injective_id 1 hk2 hkq M
  have htfae := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hbot hG hli
  rw [htfae, finrank_rothLempelCode Function.injective_id hkq M]
  intro s hs
  have hsfin : s.Finite := Set.toFinite s
  let S : Finset (F ⊕ Fin 2) := hsfin.toFinset
  have hScard : S.card = m + 3 := by simpa [S, Set.ncard_eq_toFinset_card s hsfin] using hs
  let sL := Finset.univ.filter fun u : F ↦ Sum.inl u ∈ S
  let sR := Finset.univ.filter fun j : Fin 2 ↦ Sum.inr j ∈ S
  have hsum_card : sL.card + sR.card = m + 3 := (split_finset_sum_univ S).1.trans hScard
  have hmem_S : ∀ x, x ∈ S ↔ (∃ a ∈ sL, Sum.inl a = x) ∨ (∃ b ∈ sR, Sum.inr b = x) :=
    (split_finset_sum_univ S).2
  have hsR_le : sR.card ≤ 2 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ sR
  have hM00 : M 0 0 = 0 := by simp [M]
  have hM01 : M 0 1 = a := by simp [M]
  have hM10 : M 1 0 = b := by simp [M]
  have hM11 : M 1 1 = 0 := by simp [M]
  rw [← Set.Finite.coe_toFinset hsfin]
  rcases (by omega : sR.card = 0 ∨ sR.card = 1 ∨ sR.card = 2) with hR0 | hR1 | hR2
  · exact field_pred_antiDiag_case0 (by omega) hR0 hmem_S
  · exact field_pred_antiDiag_case1 hp hm ha hb hM00 hM01 hM10 hM11 (by omega) hR1 hmem_S
  · exact field_pred_antiDiag_case2 ha hb hM00 hM01 hM10 hM11 (by omega) hR2 hmem_S

/-- **Anti-diagonal boundary MDS criterion in characteristic `2`**:
Over a finite field `𝔽_q` of characteristic `2` with `4 ≤ q`, for `k ∈ {3, q - 1}` and any
anti-diagonal invertible `2 × 2` matrix `M = [[0, a], [b, 0]]` (`a, b ≠ 0`), `RL_k(𝔽_q, M)` is
MDS. -/
theorem isMDS_rothLempelCode_field_of_antiDiag (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : k = 3 ∨ k = Fintype.card F - 1)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    let M : Matrix (Fin 2) (Fin 2) F :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else a) else (if j = 0 then b else 0)
    TauCeti.IsMDS (rothLempelCode (id : F → F) k M) := by
  rcases hk with rfl | rfl
  · exact isMDS_rothLempelCode_field_three_antiDiag hp hq ha hb
  · exact isMDS_rothLempelCode_field_pred_antiDiag hp hq ha hb

/-- **Boundary MDS theorem (`\label{k3q-1p2FqMDS}`, case `k = 3`)**: Over a finite field `𝔽_q` of
characteristic `2` with `4 ≤ q`, `RL_3(𝔽_q, M_0)` is MDS with parameters `[q + 2, 3, q]_q`. -/
theorem isMDS_rothLempelCode_field_three_of_char_two (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) :
    TauCeti.IsMDS (rothLempelCode (id : F → F) 3 (rothLempelZeroMat F)) := by
  have hM0 : rothLempelZeroMat F =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else (1 : F)) else (if j = 0 then (1 : F) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rothLempelZeroMat_def]
  rw [hM0]
  exact isMDS_rothLempelCode_field_three_antiDiag hp hq one_ne_zero one_ne_zero

/-- **Boundary MDS theorem (`\label{k3q-1p2FqMDS}`, case `k = q - 1`)**: Over a finite field `𝔽_q`
of characteristic `2` with `4 ≤ q`, `RL_{q - 1}(𝔽_q, M_0)` is MDS with parameters
`[q + 2, q - 1, 4]_q`. -/
theorem isMDS_rothLempelCode_field_pred_of_char_two (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) :
    TauCeti.IsMDS (rothLempelCode (id : F → F) (Fintype.card F - 1) (rothLempelZeroMat F)) := by
  have hM0 : rothLempelZeroMat F =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else (1 : F)) else (if j = 0 then (1 : F) else 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rothLempelZeroMat_def]
  rw [hM0]
  exact isMDS_rothLempelCode_field_pred_antiDiag hp hq one_ne_zero one_ne_zero

/-- **Boundary MDS theorem (`\label{k3q-1p2FqMDS}`, combined)**: Over a finite field `𝔽_q` of
characteristic `2` with `4 ≤ q`, for `k = 3` or `k = q - 1`, `RL_k(𝔽_q, M_0)` is MDS. -/
theorem isMDS_rothLempelCode_field_rothLempelZeroMat (hp : ringChar F = 2)
    (hq : 4 ≤ Fintype.card F) {k : ℕ} (hk : k = 3 ∨ k = Fintype.card F - 1) :
    TauCeti.IsMDS (rothLempelCode (id : F → F) k (rothLempelZeroMat F)) := by
  rcases hk with rfl | rfl
  · exact isMDS_rothLempelCode_field_three_of_char_two hp hq
  · exact isMDS_rothLempelCode_field_pred_of_char_two hp hq

end CharacteristicTwoBoundaryMDS

end Papers.arxiv_2506_19346
