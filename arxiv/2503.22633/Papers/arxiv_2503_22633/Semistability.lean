module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.UniformMarginals

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Marginals and Semistability

This module formalizes Section 2.1 (uniform marginals characterization `theorem_uniform_marginals`,
Theorem 2.3), Remark 2.8 (`isConcise3_of_isSLSemistable3`), openness of `SL`-semistability
(`isOpen_isSLSemistable3`), and Section 3.1 (`lemma_tensor_semistability`, Lemma 3.1) of
`arXiv:2503.22633`.
-/

public section

namespace Papers.arxiv_2503_22633

open scoped Matrix ComplexOrder
open Filter Topology


/-! ### Minimal-Norm Points Have Uniform Marginals & Openness of Semistability -/

private theorem det_one_add_mul_single {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (c : ℂ) :
    (Matrix.of fun i j : Fin n => if i = j then 1 else if i = p ∧ j = q then c else 0).det = 1 := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => if i = j then 1 else if i = p ∧ j = q then c else 0
  change A.det = 1
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → (Equiv.Perm.sign σ : ℂ) * ∏ i, A (σ i) i = 0 := by
    intro σ hσ
    have hex : ∃ k : Fin n, σ k ≠ k := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    by_cases hqk : σ q = q
    · have hex' : ∃ i : Fin n, i ≠ q ∧ σ i ≠ i := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, fun heq => hk (by rw [heq]; exact hqk), hk⟩
      rcases hex' with ⟨i, hiq, hsi⟩
      have hA0 : A (σ i) i = 0 := by simp [A, hsi, hiq]
      have hprod0 : (∏ j : Fin n, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hA0
      rw [hprod0, mul_zero]
    · by_cases hsp : σ q = p
      · have h_bij : ∃ k, k ≠ q ∧ σ k ≠ k := by
          by_contra h
          push Not at h
          have h1 : σ p = p := h p hpq
          exact hpq (σ.injective (hsp.trans h1.symm)).symm
        rcases h_bij with ⟨k, hkq, hsk⟩
        have hA0 : A (σ k) k = 0 := by simp [A, hsk, hkq]
        have hprod0 : (∏ j : Fin n, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hA0
        rw [hprod0, mul_zero]
      · have hA0 : A (σ q) q = 0 := by simp [A, hqk, hsp]
        have hprod0 : (∏ j : Fin n, A (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ q) hA0
        rw [hprod0, mul_zero]
  rw [Finset.sum_eq_single 1 (fun σ _ hσ => hterm σ hσ) (by simp)]
  simp [A]

private theorem momentMarginal1_eq_uniform_of_min {a b c : ℕ} {S : Tensor3 a b c}
    (hS_ne : S ≠ 0) (hmin : ∀ g : Matrix.SpecialLinearGroup (Fin a) ℂ,
      normSq3 S ≤ normSq3 (map3 g.1 (1 : Matrix (Fin b) (Fin b) ℂ)
        (1 : Matrix (Fin c) (Fin c) ℂ) S)) :
    momentMarginal1 S = ((a : ℂ)⁻¹) • (1 : Matrix (Fin a) (Fin a) ℂ) := by
  rcases exists_pos_dims_of_ne_zero hS_ne with ⟨ha, _, _⟩
  have hS_pos : 0 < normSq3 S := normSq3_pos_iff.mpr hS_ne
  have hoff : ∀ p q : Fin a, p ≠ q →
      (∑ j : Fin b, ∑ k : Fin c, star (S p j k) * S q j k) = 0 := by
    intro p q hpq
    let target : ℂ := ∑ j : Fin b, ∑ k : Fin c, star (S p j k) * S q j k
    let z : ℂ := star target
    have hquad : ∀ t : ℝ,
        0 ≤ t ^ 2 * (∑ j : Fin b, ∑ k : Fin c, ‖z * S q j k‖ ^ 2) +
          t * (2 * (∑ j : Fin b, ∑ k : Fin c, star (S p j k) * (z * S q j k)).re) := by
      intro t
      let A : Matrix (Fin a) (Fin a) ℂ :=
        Matrix.of fun i j => if i = j then 1 else if i = p ∧ j = q then (t : ℂ) * z else 0
      let g : Matrix.SpecialLinearGroup (Fin a) ℂ := ⟨A, det_one_add_mul_single hpq ((t : ℂ) * z)⟩
      have hg := hmin g
      have hmap : ∀ i j k, map3 A (1 : Matrix (Fin b) (Fin b) ℂ)
          (1 : Matrix (Fin c) (Fin c) ℂ) S i j k =
          if i = p then S p j k + (t : ℂ) * z * S q j k else S i j k := by
        intro i j k
        simp only [map3_apply, Matrix.one_apply]
        have hjk : ∀ i', (∑ j' : Fin b, ∑ k' : Fin c,
            A i i' * (if j = j' then 1 else 0) * (if k = k' then 1 else 0) * S i' j' k') =
            A i i' * S i' j k := fun i' => by
          rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp),
            Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
          simp
        simp_rw [hjk]
        split_ifs with hip
        · rw [hip]
          have hsum_pq : (∑ x : Fin a, A p x * S x j k) = S p j k + (t : ℂ) * z * S q j k := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
            have hq_mem : q ∈ Finset.univ.erase p :=
              Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
            rw [← Finset.add_sum_erase _ _ hq_mem]
            have h0 : ∑ x ∈ (Finset.univ.erase p).erase q, A p x * S x j k = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
              have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [A, hxp.symm, hxq]
            rw [h0, add_zero]
            simp [A, hpq]
          exact hsum_pq
        · rw [Finset.sum_eq_single i]
          · simp [A]
          · intro i' _ hi'
            simp [A, Ne.symm hi', hip]
          · simp
      have hdiff : normSq3 (map3 A (1 : Matrix (Fin b) (Fin b) ℂ)
          (1 : Matrix (Fin c) (Fin c) ℂ) S) - normSq3 S =
          ∑ j : Fin b, ∑ k : Fin c, (‖S p j k + (t : ℂ) * z * S q j k‖ ^ 2 - ‖S p j k‖ ^ 2) := by
        simp only [normSq3_eq, hmap]
        have hf : (fun i : Fin a => ∑ j : Fin b, ∑ k : Fin c,
            ‖if i = p then S p j k + (t : ℂ) * z * S q j k else S i j k‖ ^ 2) =
            fun i => if i = p then ∑ j : Fin b, ∑ k : Fin c,
              ‖S p j k + (t : ℂ) * z * S q j k‖ ^ 2
            else ∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2 := by
          ext i; split_ifs <;> rfl
        rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase Finset.univ (fun i => ∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2)
            (Finset.mem_univ p)]
        have hrest :
            (∑ x ∈ Finset.univ.erase p,
              if x = p then ∑ j : Fin b, ∑ k : Fin c, ‖S p j k + (t : ℂ) * z * S q j k‖ ^ 2
              else ∑ j : Fin b, ∑ k : Fin c, ‖S x j k‖ ^ 2) =
            ∑ x ∈ Finset.univ.erase p, ∑ j : Fin b, ∑ k : Fin c, ‖S x j k‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        simp only [↓reduceIte]
        rw [hrest, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_sub_distrib]
      have hexpand : ∀ j k,
          ‖S p j k + (t : ℂ) * z * S q j k‖ ^ 2 - ‖S p j k‖ ^ 2 =
          t ^ 2 * ‖z * S q j k‖ ^ 2 + t * (2 * (star (S p j k) * (z * S q j k)).re) := by
        intro j k
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum] at hdiff
      have hre_sum : (∑ j : Fin b, ∑ k : Fin c, (star (S p j k) * (z * S q j k)).re) =
          (∑ j : Fin b, ∑ k : Fin c, star (S p j k) * (z * S q j k)).re := by
        simp [Complex.re_sum]
      rw [hre_sum] at hdiff
      linarith [hg]
    let C : ℝ := ∑ j : Fin b, ∑ k : Fin c, ‖z * S q j k‖ ^ 2
    let B : ℝ := 2 * (∑ j : Fin b, ∑ k : Fin c, star (S p j k) * (z * S q j k)).re
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB0 : B = 0 := by
      let t₀ : ℝ := -B / (2 * (C + 1))
      have hq := hquad t₀
      have hdenom : 0 < C + 1 := by linarith
      have hcalc : t₀ ^ 2 * C + t₀ * B = -(B ^ 2 * (C + 2)) / (4 * (C + 1) ^ 2) := by
        dsimp only [t₀]; field_simp [ne_of_gt hdenom]; ring
      rw [hcalc] at hq
      have hle : B ^ 2 * (C + 2) ≤ 0 := by
        rw [div_nonneg_iff] at hq
        rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · have hpos : 0 < 4 * (C + 1) ^ 2 := by positivity
          linarith
      have hBsq : B ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hBsq (sq_nonneg B))
    have hre0 : (∑ j : Fin b, ∑ k : Fin c, star (S p j k) * (z * S q j k)).re = 0 := by
      dsimp only [B] at hB0; linarith
    have hnsq : (z * target).re = 0 := by
      have hzt : z * target = ∑ j : Fin b, ∑ k : Fin c, star (S p j k) * (z * S q j k) := by
        simp only [target, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hzt, hre0]
    have hnorm0 : ‖target‖ ^ 2 = 0 := by
      have heq : (star target * target).re = ‖target‖ ^ 2 := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [← heq]
      exact hnsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hdiag_eq : ∀ p q : Fin a, p ≠ q →
      (∑ j : Fin b, ∑ k : Fin c, ‖S p j k‖ ^ 2) = ∑ j : Fin b, ∑ k : Fin c, ‖S q j k‖ ^ 2 := by
    intro p q hpq
    let Mp : ℝ := ∑ j : Fin b, ∑ k : Fin c, ‖S p j k‖ ^ 2
    let Mq : ℝ := ∑ j : Fin b, ∑ k : Fin c, ‖S q j k‖ ^ 2
    have hMp_nn : 0 ≤ Mp := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hMq_nn : 0 ≤ Mq := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hineq : ∀ t : ℝ, |t| < 1 / 2 → 0 ≤ t * (2 + t) * ((1 + t) ^ 2 * Mp - Mq) := by
      intro t ht
      have h1t : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
      let dvec : Fin a → ℂ := fun i =>
        if i = p then ((1 + t : ℝ) : ℂ) else if i = q then (((1 + t)⁻¹ : ℝ) : ℂ) else 1
      let A : Matrix (Fin a) (Fin a) ℂ := Matrix.diagonal dvec
      have hAdet : A.det = 1 := by
        rw [Matrix.det_diagonal]
        rw [← Finset.mul_prod_erase Finset.univ dvec (Finset.mem_univ p)]
        have hq_mem : q ∈ Finset.univ.erase p :=
          Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase p) dvec hq_mem]
        have hones : ∏ i ∈ (Finset.univ.erase p).erase q, dvec i = 1 :=
          Finset.prod_eq_one fun i hi => by
            have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
            have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [dvec, hip, hiq]
        rw [hones, mul_one]
        simp only [dvec, ↓reduceIte, hpq.symm]
        have h1tc : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h1t
        push_cast
        exact mul_inv_cancel₀ h1tc
      have hg := hmin ⟨A, hAdet⟩
      have hdiff : normSq3 (map3 A (1 : Matrix (Fin b) (Fin b) ℂ)
          (1 : Matrix (Fin c) (Fin c) ℂ) S) - normSq3 S =
          ((1 + t) ^ 2 - 1) * Mp + (((1 + t)⁻¹) ^ 2 - 1) * Mq := by
        have hmap : ∀ i j k, map3 A (1 : Matrix (Fin b) (Fin b) ℂ)
            (1 : Matrix (Fin c) (Fin c) ℂ) S i j k = dvec i * S i j k := by
          intro i j k
          simp only [map3_apply, A, Matrix.one_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp),
            Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp),
            Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
          simp
        simp only [normSq3_eq, hmap, norm_mul, mul_pow]
        have hf : (fun i : Fin a => ∑ j : Fin b, ∑ k : Fin c, ‖dvec i‖ ^ 2 * ‖S i j k‖ ^ 2) =
            fun i => ‖dvec i‖ ^ 2 * ∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2 := by
          ext i; simp only [Finset.mul_sum]
        rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase Finset.univ (fun i => ∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2)
            (Finset.mem_univ p)]
        have hq_er : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
        rw [← Finset.add_sum_erase _ _ hq_er,
          ← Finset.add_sum_erase (Finset.univ.erase p)
            (fun i => ∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2) hq_er]
        have hrest :
            ∑ x ∈ (Finset.univ.erase p).erase q, ‖dvec x‖ ^ 2 *
              ∑ j : Fin b, ∑ k : Fin c, ‖S x j k‖ ^ 2 =
            ∑ x ∈ (Finset.univ.erase p).erase q, ∑ j : Fin b, ∑ k : Fin c, ‖S x j k‖ ^ 2 :=
          Finset.sum_congr rfl fun x hx => by
            have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
            have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [dvec, hxp, hxq]
        rw [hrest]
        have hnormp : ‖dvec p‖ ^ 2 = (1 + t) ^ 2 := by
          simp only [dvec, ↓reduceIte]
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1t)]
        have hnormq : ‖dvec q‖ ^ 2 = ((1 + t)⁻¹) ^ 2 := by
          simp only [dvec, hpq.symm, ↓reduceIte]
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h1t))]
        rw [hnormp, hnormq]
        dsimp only [Mp, Mq]
        ring
      have hnn : 0 ≤ ((1 + t) ^ 2 - 1) * Mp + (((1 + t)⁻¹) ^ 2 - 1) * Mq := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnn (sq_nonneg (1 + t))
      have halg : (((1 + t) ^ 2 - 1) * Mp + (((1 + t)⁻¹) ^ 2 - 1) * Mq) * (1 + t) ^ 2 =
          t * (2 + t) * ((1 + t) ^ 2 * Mp - Mq) := by
        field_simp [ne_of_gt h1t]; ring
      linarith [hmul, halg]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let t : ℝ := min (1 / 4) ((Mq - Mp) / (6 * Mp + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have ht_le : t ≤ 1 / 4 := min_le_left _ _
      have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hi := hineq t ht_abs
      have h2t : 0 < 2 + t := by linarith
      have h2t_le : 2 + t ≤ 3 := by linarith
      have ht_bound : t * (2 + t) * Mp ≤ (Mq - Mp) / 2 := by
        have ht2 : t ≤ (Mq - Mp) / (6 * Mp + 1) := min_le_right _ _
        have h3 : t * (2 + t) * Mp ≤ t * 3 * Mp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2t_le (le_of_lt ht_pos)) hMp_nn
        have h4 : t * 3 * Mp ≤ ((Mq - Mp) / (6 * Mp + 1)) * 3 * Mp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 (by norm_num)) hMp_nn
        have h5 : ((Mq - Mp) / (6 * Mp + 1)) * 3 * Mp ≤ (Mq - Mp) / 2 := by
          rw [mul_assoc, mul_comm 3 Mp, div_mul_eq_mul_div,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hfac_neg : (1 + t) ^ 2 * Mp - Mq < 0 := by
        have : (1 + t) ^ 2 * Mp - Mq = -(Mq - Mp) + t * (2 + t) * Mp := by ring
        linarith
      have hneg : t * (2 + t) * ((1 + t) ^ 2 * Mp - Mq) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos ht_pos h2t) hfac_neg
      linarith
    · let t : ℝ := -min (1 / 4) ((Mp - Mq) / (4 * Mp + 1))
      have ht_neg : t < 0 := by
        have : 0 < min (1 / 4) ((Mp - Mq) / (4 * Mp + 1)) :=
          lt_min (by norm_num) (div_pos (by linarith) (by positivity))
        linarith
      have ht_ge : -(1 / 4 : ℝ) ≤ t := by
        have := min_le_left (1 / 4 : ℝ) ((Mp - Mq) / (4 * Mp + 1))
        linarith
      have ht_abs : |t| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hi := hineq t ht_abs
      have h2t : 0 < 2 + t := by linarith
      have h2t_le : 2 + t ≤ 2 := by linarith
      have ht_bound : (-t) * (2 + t) * Mp ≤ (Mp - Mq) / 2 := by
        have ht2 : -t ≤ (Mp - Mq) / (4 * Mp + 1) := by
          have := min_le_right (1 / 4 : ℝ) ((Mp - Mq) / (4 * Mp + 1))
          linarith
        have h3 : (-t) * (2 + t) * Mp ≤ (-t) * 2 * Mp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2t_le (by linarith)) hMp_nn
        have h4 : (-t) * 2 * Mp ≤ ((Mp - Mq) / (4 * Mp + 1)) * 2 * Mp :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 (by norm_num)) hMp_nn
        have h5 : ((Mp - Mq) / (4 * Mp + 1)) * 2 * Mp ≤ (Mp - Mq) / 2 := by
          rw [mul_assoc, mul_comm 2 Mp, div_mul_eq_mul_div,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have hfac_pos : 0 < (1 + t) ^ 2 * Mp - Mq := by
        have : (1 + t) ^ 2 * Mp - Mq = (Mp - Mq) - (-t) * (2 + t) * Mp := by ring
        linarith
      have hneg : t * (2 + t) * ((1 + t) ^ 2 * Mp - Mq) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht_neg h2t) hfac_pos
      linarith
  have hdiag_const : ∀ p : Fin a,
      (∑ j : Fin b, ∑ k : Fin c, ‖S p j k‖ ^ 2) = normSq3 S / a := by
    intro p
    have hsum : (∑ q : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖S q j k‖ ^ 2) =
        ∑ _q : Fin a, (∑ j : Fin b, ∑ k : Fin c, ‖S p j k‖ ^ 2) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : q = p
      · subst hqp; rfl
      · exact hdiag_eq q p hqp
    have hS_eq : (∑ q : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖S q j k‖ ^ 2) = normSq3 S := rfl
    rw [hS_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    field_simp [ne_of_gt ha_pos]
    linarith
  ext i i'
  simp only [momentMarginal1_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flattening1_apply, Fintype.sum_prod_type, Complex.real_smul, Matrix.one_apply, smul_eq_mul]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, mul_one]
    have hnorm_sum : (∑ j : Fin b, ∑ k : Fin c, star (S i j k) * S i j k) =
        ((∑ j : Fin b, ∑ k : Fin c, ‖S i j k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hnorm_sum, hdiag_const i]
    push_cast
    have hSc : (normSq3 S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hS_pos)
    have hac : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
    field_simp [hSc, hac]
  · simp only [hii', ↓reduceIte, mul_zero]
    rw [hoff i i' hii', mul_zero]

private def swap12 {a b c : ℕ} (T : Tensor3 a b c) : Tensor3 b a c := fun j i k => T i j k
private def swap13 {a b c : ℕ} (T : Tensor3 a b c) : Tensor3 c b a := fun k j i => T i j k

private theorem normSq3_swap12 {a b c : ℕ} (T : Tensor3 a b c) : normSq3 (swap12 T) =
    normSq3 T := by
  rw [normSq3_eq, normSq3_eq]
  unfold swap12
  rw [Finset.sum_comm]

private theorem normSq3_swap13 {a b c : ℕ} (T : Tensor3 a b c) : normSq3 (swap13 T) =
    normSq3 T := by
  rw [normSq3_eq, normSq3_eq]
  unfold swap13
  calc
    ∑ k : Fin c, ∑ j : Fin b, ∑ i : Fin a, ‖T i j k‖ ^ 2
        = ∑ k : Fin c, ∑ i : Fin a, ∑ j : Fin b, ‖T i j k‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b, ‖T i j k‖ ^ 2 := Finset.sum_comm
    _ = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ‖T i j k‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem momentMarginal2_eq_swap12 {a b c : ℕ} (T : Tensor3 a b c) :
    momentMarginal2 T = momentMarginal1 (swap12 T) := by
  ext j j'
  simp [momentMarginal2_eq, momentMarginal1_eq, normSq3_swap12, flattening2_apply,
    flattening1_apply, swap12, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]

private theorem momentMarginal3_eq_swap13 {a b c : ℕ} (T : Tensor3 a b c) :
    momentMarginal3 T = momentMarginal1 (swap13 T) := by
  ext k k'
  simp only [momentMarginal3_eq, momentMarginal1_eq, normSq3_swap13, flattening3_apply,
    flattening1_apply, swap13, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

private theorem swap12_map3 {a b c : ℕ} (B : Matrix (Fin b) (Fin b) ℂ) (T : Tensor3 a b c) :
    map3 B (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin c) (Fin c) ℂ) (swap12 T) =
      swap12 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) B (1 : Matrix (Fin c) (Fin c) ℂ) T) := by
  ext j i k
  simp only [map3_apply, swap12]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

private theorem swap13_map3 {a b c : ℕ} (C : Matrix (Fin c) (Fin c) ℂ) (T : Tensor3 a b c) :
    map3 C (1 : Matrix (Fin b) (Fin b) ℂ) (1 : Matrix (Fin a) (Fin a) ℂ) (swap13 T) =
      swap13 (map3 (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) C T) := by
  ext k j i
  simp only [map3_apply, swap13]
  calc
    ∑ x : Fin c, ∑ x_1 : Fin b, ∑ x_2 : Fin a,
        C k x * (1 : Matrix (Fin b) (Fin b) ℂ) j x_1 *
          (1 : Matrix (Fin a) (Fin a) ℂ) i x_2 * T x_2 x_1 x
        = ∑ x : Fin c, ∑ x_2 : Fin a, ∑ x_1 : Fin b,
            (1 : Matrix (Fin a) (Fin a) ℂ) i x_2 *
              (1 : Matrix (Fin b) (Fin b) ℂ) j x_1 * C k x * T x_2 x_1 x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x_2 : Fin a, ∑ x : Fin c, ∑ x_1 : Fin b,
            (1 : Matrix (Fin a) (Fin a) ℂ) i x_2 *
              (1 : Matrix (Fin b) (Fin b) ℂ) j x_1 * C k x * T x_2 x_1 x := Finset.sum_comm
    _ = ∑ x_2 : Fin a, ∑ x_1 : Fin b, ∑ x : Fin c,
            (1 : Matrix (Fin a) (Fin a) ℂ) i x_2 *
              (1 : Matrix (Fin b) (Fin b) ℂ) j x_1 * C k x * T x_2 x_1 x :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem uniform_marginals_of_min_normSq3 {a b c : ℕ} {S : Tensor3 a b c}
    (hS_ne : S ≠ 0) (hmin : ∀ g : SL3 a b c, normSq3 S ≤ normSq3 (slAction3 g S)) :
    HasUniformMarginals3 S := by
  refine ⟨?_, ?_, ?_⟩
  · exact momentMarginal1_eq_uniform_of_min hS_ne fun g => hmin ⟨g, 1, 1⟩
  · rw [momentMarginal2_eq_swap12]
    refine momentMarginal1_eq_uniform_of_min (fun h0 => hS_ne ?_) fun g => ?_
    · ext i j k; exact congr_fun (congr_fun (congr_fun h0 j) i) k
    · rw [normSq3_swap12, swap12_map3, normSq3_swap12]
      exact hmin ⟨1, g, 1⟩
  · rw [momentMarginal3_eq_swap13]
    refine momentMarginal1_eq_uniform_of_min (fun h0 => hS_ne ?_) fun g => ?_
    · ext i j k; exact congr_fun (congr_fun (congr_fun h0 k) j) i
    · rw [normSq3_swap13, swap13_map3, normSq3_swap13]
      exact hmin ⟨1, 1, g⟩

theorem exists_uniform_marginals_in_closure_slOrbit3 {a b c : ℕ} {T : Tensor3 a b c}
    (hT : IsSLSemistable3 T) :
    ∃ S ∈ closure (slOrbit3 T), S ≠ 0 ∧ HasUniformMarginals3 S := by
  let K : Set (Tensor3 a b c) := closure (slOrbit3 T) ∩ {R | normSq3 R ≤ normSq3 T}
  have hK_closed : IsClosed K :=
    isClosed_closure.inter (isClosed_le (continuous_normSq3 a b c) continuous_const)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let M : ℝ := Real.sqrt (normSq3 T)
    refine ⟨M, fun R hR => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j; rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have hsq : ‖R i j k‖ ^ 2 ≤ normSq3 T := by
      have h1 : ‖R i j k‖ ^ 2 ≤ ∑ k' : Fin c, ‖R i j k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun k' => ‖R i j k'‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : (∑ k' : Fin c, ‖R i j k'‖ ^ 2) ≤ ∑ j' : Fin b, ∑ k' : Fin c, ‖R i j' k'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ∑ k' : Fin c, ‖R i j' k'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h3 : (∑ j' : Fin b, ∑ k' : Fin c, ‖R i j' k'‖ ^ 2) ≤ normSq3 R :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin b, ∑ k' : Fin c, ‖R i' j' k'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact h1.trans (h2.trans (h3.trans hR.2))
    calc
      ‖R i j k‖ = Real.sqrt (‖R i j k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ M := Real.sqrt_le_sqrt hsq
  have hK_comp : IsCompact K := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hK_closed, hK_bdd⟩
  have hT_mem : T ∈ K :=
    ⟨subset_closure (self_mem_slOrbit3 T), show normSq3 T ≤ normSq3 T from le_rfl⟩
  rcases hK_comp.exists_isMinOn ⟨T, hT_mem⟩ (continuous_normSq3 a b c).continuousOn with
    ⟨S, hSK, hSmin⟩
  have hS_ne : S ≠ 0 := by
    intro h0; exact hT (h0 ▸ hSK.1)
  have hS_min_sl : ∀ g : SL3 a b c, normSq3 S ≤ normSq3 (slAction3 g S) := by
    intro g
    have hgS_mem : slAction3 g S ∈ closure (slOrbit3 T) := by
      have hcont : Continuous (fun R : Tensor3 a b c => slAction3 g R) := by
        simp only [slAction3_apply]; exact continuous_map3_tensor _ _ _
      have himg := image_closure_subset_closure_image hcont ⟨S, hSK.1, rfl⟩
      refine closure_minimal (fun R hR => ?_) isClosed_closure himg
      rcases hR with ⟨_, ⟨h, rfl⟩, rfl⟩
      exact subset_closure ⟨g * h, slAction3_mul g h T⟩
    by_cases hle : normSq3 (slAction3 g S) ≤ normSq3 T
    · exact hSmin ⟨hgS_mem, hle⟩
    · have hle' : normSq3 T < normSq3 (slAction3 g S) := lt_of_not_ge hle
      exact hSK.2.trans (le_of_lt hle')
  exact ⟨S, hSK.1, hS_ne, uniform_marginals_of_min_normSq3 hS_ne hS_min_sl⟩

theorem isSLSemistable3_slAction3_iff {a b c : ℕ} (g : SL3 a b c) (T : Tensor3 a b c) :
    IsSLSemistable3 (slAction3 g T) ↔ IsSLSemistable3 T := by
  have hEq : slOrbit3 (slAction3 g T) = slOrbit3 T := by
    ext R
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨h * g, slAction3_mul h g T⟩
    · rintro ⟨h, rfl⟩; exact ⟨h * g⁻¹, by dsimp only; rw [← slAction3_mul, mul_assoc,
      inv_mul_cancel, mul_one]⟩
  simp [isSLSemistable3_iff, hEq]

theorem isSLSemistable3_glAction3_iff {a b c : ℕ} (g : GL3 a b c) (T : Tensor3 a b c) :
    IsSLSemistable3 (glAction3 g T) ↔ IsSLSemistable3 T := by
  have hOrb : ∃ h : Tensor3 a b c → Tensor3 a b c,
      Continuous h ∧ (∀ S, h (glAction3 g S) = S) ∧
      (∀ u : SL3 a b c, ∃ u' : SL3 a b c, glAction3 g (slAction3 u T) =
        slAction3 u' (glAction3 g T)) ∧
      (∀ u' : SL3 a b c, ∃ u : SL3 a b c, slAction3 u' (glAction3 g T) =
        glAction3 g (slAction3 u T)) := by
    have hinv_cont : Continuous (glAction3 g⁻¹) := by
      change Continuous (fun S => map3 (g⁻¹.1.1) (g⁻¹.2.1.1) (g⁻¹.2.2.1) S)
      exact continuous_map3_tensor _ _ _
    refine ⟨glAction3 g⁻¹, hinv_cont,
      fun S => by rw [← glAction3_mul, inv_mul_cancel, glAction3_one], ?_, ?_⟩
    · intro u
      let u₁ : Matrix.SpecialLinearGroup (Fin a) ℂ :=
        ⟨g.1.1 * u.1.1 * g.1⁻¹.1, by
          simp only [Matrix.det_mul]
          have hinv : g.1.1.det * g.1⁻¹.1.det = 1 := by
            rw [← Matrix.det_mul]; simp
          calc g.1.1.det * u.1.1.det * g.1⁻¹.1.det
              = g.1.1.det * 1 * g.1⁻¹.1.det := by rw [u.1.prop]
            _ = g.1.1.det * g.1⁻¹.1.det := by ring
            _ = 1 := hinv⟩
      let u₂ : Matrix.SpecialLinearGroup (Fin b) ℂ :=
        ⟨g.2.1.1 * u.2.1.1 * g.2.1⁻¹.1, by
          simp only [Matrix.det_mul]
          have hinv : g.2.1.1.det * g.2.1⁻¹.1.det = 1 := by rw [← Matrix.det_mul]; simp
          rw [u.2.1.prop, mul_one, hinv]⟩
      let u₃ : Matrix.SpecialLinearGroup (Fin c) ℂ :=
        ⟨g.2.2.1 * u.2.2.1 * g.2.2⁻¹.1, by
          simp only [Matrix.det_mul]
          have hinv : g.2.2.1.det * g.2.2⁻¹.1.det = 1 := by rw [← Matrix.det_mul]; simp
          rw [u.2.2.prop, mul_one, hinv]⟩
      refine ⟨(u₁, u₂, u₃), ?_⟩
      simp only [glAction3_apply, slAction3_apply, map3_comp, u₁, u₂, u₃, Matrix.mul_assoc]
      simp
    · intro u'
      let u₁ : Matrix.SpecialLinearGroup (Fin a) ℂ :=
        ⟨g.1⁻¹.1 * u'.1.1 * g.1.1, by
          simp only [Matrix.det_mul]
          have hinv : g.1⁻¹.1.det * g.1.1.det = 1 := by rw [← Matrix.det_mul]; simp
          rw [u'.1.prop, mul_one, hinv]⟩
      let u₂ : Matrix.SpecialLinearGroup (Fin b) ℂ :=
        ⟨g.2.1⁻¹.1 * u'.2.1.1 * g.2.1.1, by
          simp only [Matrix.det_mul]
          have hinv : g.2.1⁻¹.1.det * g.2.1.1.det = 1 := by rw [← Matrix.det_mul]; simp
          rw [u'.2.1.prop, mul_one, hinv]⟩
      let u₃ : Matrix.SpecialLinearGroup (Fin c) ℂ :=
        ⟨g.2.2⁻¹.1 * u'.2.2.1 * g.2.2.1, by
          simp only [Matrix.det_mul]
          have hinv : g.2.2⁻¹.1.det * g.2.2.1.det = 1 := by rw [← Matrix.det_mul]; simp
          rw [u'.2.2.prop, mul_one, hinv]⟩
      refine ⟨(u₁, u₂, u₃), ?_⟩
      simp only [glAction3_apply, slAction3_apply, map3_comp, u₁, u₂, u₃, ← Matrix.mul_assoc]
      simp
  rcases hOrb with ⟨ginv, hginv_cont, hginv_left, hfwd, hbkwd⟩
  have hg_cont : Continuous (fun S : Tensor3 a b c => glAction3 g S) := by
    simp only [glAction3_apply]; exact continuous_map3_tensor _ _ _
  constructor
  · intro h hg0
    apply h
    have himg := image_closure_subset_closure_image hg_cont ⟨0, hg0, rfl⟩
    change glAction3 g 0 ∈ closure ((fun S => glAction3 g S) '' slOrbit3 T) at himg
    have h0 : glAction3 g (0 : Tensor3 a b c) = 0 := by simp [glAction3_apply, map3_zero]
    rw [h0] at himg
    refine closure_minimal (fun R hR => ?_) isClosed_closure himg
    rcases hR with ⟨_, ⟨u, rfl⟩, rfl⟩
    rcases hfwd u with ⟨u', hu'⟩
    exact subset_closure ⟨u', hu'.symm⟩
  · intro h h0
    apply h
    have himg := image_closure_subset_closure_image hginv_cont ⟨0, h0, rfl⟩
    have hginv0 : ginv 0 = 0 := by
      have hg0 : glAction3 g (0 : Tensor3 a b c) = 0 := by simp [glAction3_apply, map3_zero]
      conv_lhs => rw [← hg0]
      exact hginv_left 0
    rw [hginv0] at himg
    refine closure_minimal (fun R hR => ?_) isClosed_closure himg
    rcases hR with ⟨_, ⟨u', rfl⟩, rfl⟩
    rcases hbkwd u' with ⟨u, hu⟩
    refine subset_closure ⟨u, ?_⟩
    change slAction3 u T = ginv (slAction3 u' (glAction3 g T))
    rw [hu, hginv_left]

/-- The set of `SL`-semistable tensors is Euclidean-open. -/
theorem isOpen_isSLSemistable3 (a b c : ℕ) :
    IsOpen {T : Tensor3 a b c | IsSLSemistable3 T} := by
  rw [isOpen_iff_mem_nhds]
  intro T hT
  rcases exists_uniform_marginals_in_closure_slOrbit3 hT with ⟨S, hS_cl, hS_ne, hS_unif⟩
  rcases exists_ball_isSLSemistable3_of_uniform_marginals hS_ne hS_unif with ⟨δ, hδ_pos, hball⟩
  rcases Metric.mem_closure_iff.mp hS_cl (δ / 2) (half_pos hδ_pos) with ⟨R₀, ⟨g, rfl⟩, hdist⟩
  have hcont : Continuous (fun R : Tensor3 a b c => slAction3 g R) := by
    simp only [slAction3_apply]; exact continuous_map3_tensor _ _ _
  have hmem_ball : slAction3 g T ∈ Metric.ball S δ := by
    rw [Metric.mem_ball, dist_comm]
    linarith [hdist]
  have hnhds : {R : Tensor3 a b c | slAction3 g R ∈ Metric.ball S δ} ∈ 𝓝 T :=
    hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem_ball)
  refine Filter.mem_of_superset hnhds fun R hR => ?_
  exact (isSLSemistable3_slAction3_iff g R).mp (hball _ hR)

/-- Characterization of `SL`-semistability via uniform marginals (Theorem 2.3). -/
theorem theorem_uniform_marginals {a b c : ℕ} (T : Tensor3 a b c) :
    IsSLSemistable3 T ↔ (uniformVec a, uniformVec b, uniformVec c) ∈ momentPolytope3 T := by
  constructor
  · intro hss
    rcases exists_uniform_marginals_in_closure_slOrbit3 hss with ⟨S, hS_cl, hS_ne, hS_unif⟩
    have hS_gl : S ∈ closure (glOrbit3 T) := by
      refine closure_mono ?_ hS_cl
      rintro _ ⟨g, rfl⟩
      exact ⟨(g.1, g.2.1, g.2.2), rfl⟩
    exact ⟨S, hS_gl, hS_ne, (hasUniformMarginals3_iff_specMoment3 S).mp hS_unif⟩
  · rintro ⟨S, hS_cl, hS_ne, hspec⟩
    have hS_unif : HasUniformMarginals3 S := (hasUniformMarginals3_iff_specMoment3 S).mpr hspec
    rcases exists_ball_isSLSemistable3_of_uniform_marginals hS_ne hS_unif with ⟨δ, hδ_pos, hball⟩
    rcases Metric.mem_closure_iff.mp hS_cl δ hδ_pos with ⟨R, ⟨g, rfl⟩, hdist⟩
    rw [dist_comm] at hdist
    exact (isSLSemistable3_glAction3_iff g T).mp (hball _ hdist)

/-- Every `SL`-semistable tensor is concise (Remark 2.8). -/
theorem isConcise3_of_isSLSemistable3 {a b c : ℕ} {T : Tensor3 a b c}
    (hT : IsSLSemistable3 T) : IsConcise3 T := by
  have hmode1 : ∀ {x y z : ℕ} {R : Tensor3 x y z}, IsSLSemistable3 R →
      (flattening1 R).rank = x := by
    intro x y z R hR
    refine le_antisymm (by simpa [Matrix.rank] using Matrix.rank_le_card_width (flattening1 R)) ?_
    by_contra hlt
    have hlt' : (flattening1 R).rank < x := Nat.lt_of_not_ge hlt
    have hker : LinearMap.ker (flattening1 R).mulVecLin ≠ ⊥ := by
      intro hbot
      have h1 := LinearMap.finrank_range_add_finrank_ker (flattening1 R).mulVecLin
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
      have hrk : (flattening1 R).rank =
          Module.finrank ℂ (LinearMap.range (flattening1 R).mulVecLin) := rfl
      omega
    rw [Submodule.ne_bot_iff] at hker
    rcases hker with ⟨v, hv_ker, hv_ne⟩
    have hv_mul : (flattening1 R) *ᵥ v = 0 := hv_ker
    rcases Function.ne_iff.mp hv_ne with ⟨p, hp⟩
    let A : Matrix (Fin x) (Fin x) ℂ := Matrix.of fun i j =>
      if j = p then v i / v p else if i = j then 1 else 0
    have hAdet : A.det = 1 := by
      rw [Matrix.det_apply']
      have hterm : ∀ σ : Equiv.Perm (Fin x), σ ≠ 1 →
          (Equiv.Perm.sign σ : ℂ) * ∏ i, A (σ i) i = 0 := by
        intro σ hσ
        have hex : ∃ k : Fin x, σ k ≠ k := by
          by_contra h; push Not at h; exact hσ (Equiv.ext h)
        by_cases hpk : ∃ k : Fin x, k ≠ p ∧ σ k ≠ k
        · rcases hpk with ⟨k, hkp, hsk⟩
          have h0 : A (σ k) k = 0 := by simp [A, hkp, hsk]
          have hprod0 : (∏ i : Fin x, A (σ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) h0
          rw [hprod0, mul_zero]
        · push Not at hpk
          rcases hex with ⟨k, hsk⟩
          have hkp : k = p := by_contra fun hne => hsk (hpk k hne)
          have hsp : σ p ≠ p := hkp ▸ hsk
          exact absurd (σ.injective (hpk (σ p) hsp)) hsp
      rw [Finset.sum_eq_single 1 (fun σ _ hσ => hterm σ hσ) (by simp)]
      simp [A, div_self hp]
    let g₁ : Matrix.SpecialLinearGroup (Fin x) ℂ := ⟨Aᵀ, by rw [Matrix.det_transpose]; exact hAdet⟩
    let S : Tensor3 x y z := map3 g₁.1 1 1 R
    have hSp : ∀ j k, S p j k = 0 := by
      intro j k
      have hjk := congr_fun hv_mul (j, k)
      simp only [Matrix.mulVec, dotProduct, flattening1_apply, Pi.zero_apply] at hjk
      simp only [S, map3_apply, g₁, Matrix.transpose_apply, Matrix.one_apply, A]
      have hsum : (∑ i : Fin x, ∑ j' : Fin y, ∑ k' : Fin z,
          (Matrix.of (fun i j => if j = p then v i / v p else if i = j then 1 else 0) i p *
            (if j = j' then 1 else 0)) * (if k = k' then 1 else 0) * R i j' k') =
          (v p)⁻¹ * ∑ i : Fin x, R i j k * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp),
          Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
        simp [div_eq_inv_mul]; ring
      rw [hsum, hjk, mul_zero]
    have hS_ss : IsSLSemistable3 S := (isSLSemistable3_slAction3_iff ⟨g₁, 1, 1⟩ R).mpr hR
    apply hS_ss
    let diagSL : ℕ → Matrix.SpecialLinearGroup (Fin x) ℂ := fun n =>
      ⟨Matrix.diagonal (fun i =>
        if i = p then ((n + 1 : ℂ) ^ (x - 1)) else ((n + 1 : ℂ)⁻¹)), by
        rw [Matrix.det_diagonal]
        let dvec : Fin x → ℂ := fun i =>
          if i = p then ((n + 1 : ℂ) ^ (x - 1)) else ((n + 1 : ℂ)⁻¹)
        change (∏ i ∈ Finset.univ, dvec i) = 1
        rw [← Finset.mul_prod_erase Finset.univ dvec (Finset.mem_univ p)]
        have hcon : (∏ i ∈ Finset.univ.erase p, dvec i) =
            ∏ _i ∈ Finset.univ.erase p, ((n + 1 : ℂ)⁻¹) :=
          Finset.prod_congr rfl fun i hi => by
            have hip : i ≠ p := Finset.ne_of_mem_erase hi
            simp [dvec, hip]
        rw [hcon, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p),
          Finset.card_univ, Fintype.card_fin]
        simp only [dvec, ↓reduceIte, ← mul_pow]
        have hn0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [mul_inv_cancel₀ hn0, one_pow]⟩
    have htend : Tendsto (fun n : ℕ => slAction3 (diagSL n, 1, 1) S) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i
      rw [tendsto_pi_nhds]; intro j
      rw [tendsto_pi_nhds]; intro k
      have heval : ∀ n : ℕ,
          slAction3 (diagSL n, 1, 1) S i j k =
          if i = p then 0 else ((n + 1 : ℂ)⁻¹) * S i j k := by
        intro n
        simp only [slAction3_apply, map3_apply, diagSL, Matrix.SpecialLinearGroup.coe_one,
          Matrix.diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
        rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
        rw [Finset.sum_eq_single k (fun k' _ hk' => by simp [Ne.symm hk']) (by simp)]
        simp only [↓reduceIte, mul_one]
        split_ifs with hip
        · rw [hip, hSp j k, mul_zero]
        · rfl
      simp_rw [heval]
      by_cases hip : i = p
      · simp [hip]
      · simp only [hip, ↓reduceIte]
        have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
          have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using hinv.mul tendsto_const_nhds
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n => ⟨_, rfl⟩)
  refine ⟨hmode1 hT, ?_, ?_⟩
  · have hswap : IsSLSemistable3 (swap12 T) := by
      intro h0; apply hT
      have hcont : Continuous (swap12 (a := b) (b := a) (c := c)) := by
        unfold swap12; fun_prop
      have himg := image_closure_subset_closure_image hcont ⟨0, h0, rfl⟩
      have hzero : swap12 (0 : Tensor3 b a c) = 0 := rfl
      rw [hzero] at himg
      refine closure_minimal (fun R hR => ?_) isClosed_closure himg
      rcases hR with ⟨_, ⟨g, rfl⟩, rfl⟩
      refine subset_closure ⟨(g.2.1, g.1, g.2.2), ?_⟩
      ext i j k
      simp only [slAction3_apply, swap12, map3_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
        Finset.sum_congr rfl fun k' _ => by ring
    have hr := hmode1 hswap
    have hfl : flattening1 (swap12 T) = flattening2 T := by ext ik j; rfl
    simpa [hfl] using hr
  · have hswap : IsSLSemistable3 (swap13 T) := by
      intro h0; apply hT
      have hcont : Continuous (swap13 (a := c) (b := b) (c := a)) := by
        unfold swap13; fun_prop
      have himg := image_closure_subset_closure_image hcont ⟨0, h0, rfl⟩
      have hzero : swap13 (0 : Tensor3 c b a) = 0 := rfl
      rw [hzero] at himg
      refine closure_minimal (fun R hR => ?_) isClosed_closure himg
      rcases hR with ⟨_, ⟨g, rfl⟩, rfl⟩
      refine subset_closure ⟨(g.2.2, g.2.1, g.1), ?_⟩
      ext i j k
      simp only [slAction3_apply, swap13, map3_apply]
      calc
        ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
            g.2.2.1 i i' * g.2.1.1 j j' * g.1.1 k k' * T i' j' k'
            = ∑ i' : Fin a, ∑ k' : Fin c, ∑ j' : Fin b,
                g.1.1 k k' * g.2.1.1 j j' * g.2.2.1 i i' * T i' j' k' :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ k' : Fin c, ∑ i' : Fin a, ∑ j' : Fin b,
                g.1.1 k k' * g.2.1.1 j j' * g.2.2.1 i i' * T i' j' k' := Finset.sum_comm
        _ = ∑ k' : Fin c, ∑ j' : Fin b, ∑ i' : Fin a,
                g.1.1 k k' * g.2.1.1 j j' * g.2.2.1 i i' * T i' j' k' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hr := hmode1 hswap
    have hfl : flattening1 (swap13 T) = (flattening3 T).submatrix Prod.swap id := by
      ext ij k; rfl
    have hle : ((flattening3 T).submatrix Prod.swap id).rank ≤ (flattening3 T).rank :=
      Matrix.rank_submatrix_le (flattening3 T) Prod.swap id
    rw [← hfl, hr] at hle
    exact le_antisymm (by simpa [Matrix.rank] using Matrix.rank_le_card_width (flattening3 T)) hle

/-- Equivalence between uniform point membership, `SL`-semistable restriction, and
`SL`-semistable degeneration (Lemma 3.1). -/
theorem lemma_tensor_semistability {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (T : Tensor3 a' b' c') :
    (padPoint3 a' b' c' (uniformVec a, uniformVec b, uniformVec c) ∈ momentPolytope3 T ↔
      ∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ RestrictsTo3 T S) ∧
    ((∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ RestrictsTo3 T S) ↔
      ∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ DegeneratesTo3 T S) := by
  have h12 : padPoint3 a' b' c' (uniformVec a, uniformVec b, uniformVec c) ∈ momentPolytope3 T →
      ∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ RestrictsTo3 T S := by
    rintro ⟨S₀', hS₀'_mem, hS₀'_ne, hspec⟩
    rcases exists_unitary_momentMarginal_eq_diagonal S₀' with
      ⟨U₁, U₂, U₃, hU₁, hU₂, hU₃, hdiag1, hdiag2, hdiag3⟩
    let S'' : Tensor3 a' b' c' := map3 U₁ U₂ U₃ S₀'
    have hS''_ne : S'' ≠ 0 := by
      intro h0
      have hnorm : normSq3 S'' = normSq3 S₀' := normSq3_map3_unitary hU₁ hU₂ hU₃ S₀'
      rw [h0, normSq3_eq_zero_iff.mpr rfl] at hnorm
      exact hS₀'_ne (normSq3_eq_zero_iff.mp hnorm.symm)
    have hS''_mem : S'' ∈ closure (glOrbit3 T) := by
      have himg := image_closure_subset_closure_image
        (continuous_map3_tensor U₁ U₂ U₃) ⟨S₀', hS₀'_mem, rfl⟩
      refine closure_mono ?_ himg
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      have hdet1 : U₁.det ≠ 0 := fun hd => by
        have h := congrArg Matrix.det hU₁
        rw [Matrix.det_mul, Matrix.det_conjTranspose, hd, star_zero, zero_mul, Matrix.det_one] at h
        exact zero_ne_one h
      have hdet2 : U₂.det ≠ 0 := fun hd => by
        have h := congrArg Matrix.det hU₂
        rw [Matrix.det_mul, Matrix.det_conjTranspose, hd, star_zero, zero_mul, Matrix.det_one] at h
        exact zero_ne_one h
      have hdet3 : U₃.det ≠ 0 := fun hd => by
        have h := congrArg Matrix.det hU₃
        rw [Matrix.det_mul, Matrix.det_conjTranspose, hd, star_zero, zero_mul, Matrix.det_one] at h
        exact zero_ne_one h
      let gU : GL3 a' b' c' :=
        (Matrix.GeneralLinearGroup.mkOfDetNeZero U₁ hdet1,
         Matrix.GeneralLinearGroup.mkOfDetNeZero U₂ hdet2,
         Matrix.GeneralLinearGroup.mkOfDetNeZero U₃ hdet3)
      exact ⟨gU * g, by simp [glAction3_apply, map3_comp, gU]⟩
    have hspec_eq := specMoment3_map3_unitary hU₁ hU₂ hU₃ S₀'
    have hS''_spec : specMoment3 S'' =
      padPoint3 a' b' c' (uniformVec a, uniformVec b, uniformVec c) :=
      hspec_eq.trans hspec
    have hnorm_c : ((normSq3 S'' : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (normSq3_pos_iff.mpr hS''_ne)))
    have hspec1 : specHerm (momentMarginal1_isHermitian S₀') = padVec a' (uniformVec a) :=
      congrArg Prod.fst hspec
    have hspec2 : specHerm (momentMarginal2_isHermitian S₀') = padVec b' (uniformVec b) :=
      congrArg (fun x => x.2.1) hspec
    have hspec3 : specHerm (momentMarginal3_isHermitian S₀') = padVec c' (uniformVec c) :=
      congrArg (fun x => x.2.2) hspec
    have hzero1 : ∀ i' : Fin a', a ≤ (i' : ℕ) → S'' i' = 0 := by
      intro i' hi'
      have heig : specHerm (momentMarginal1_isHermitian S₀') i' = 0 := by
        rw [hspec1]; simp [padVec_apply, Nat.not_lt.mpr hi']
      have hdiag_ii := congr_fun (congr_fun hdiag1 i') i'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_ii
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ j' : Fin b', ∑ k' : Fin c',
          ((‖S'' i' j' k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal1_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening1_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_ii
      have hsum0 : (∑ j' : Fin b', ∑ k' : Fin c', ‖S'' i' j' k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      ext j' k'
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 j' (Finset.mem_univ j')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 k' (Finset.mem_univ k')))
    have hzero2 : ∀ (i' : Fin a') (j' : Fin b'), b ≤ (j' : ℕ) → S'' i' j' = 0 := by
      intro i' j' hj'
      have heig : specHerm (momentMarginal2_isHermitian S₀') j' = 0 := by
        rw [hspec2]; simp [padVec_apply, Nat.not_lt.mpr hj']
      have hdiag_jj := congr_fun (congr_fun hdiag2 j') j'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_jj
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ x : Fin a', ∑ k' : Fin c',
          ((‖S'' x j' k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal2_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening2_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_jj
      have hsum0 : (∑ x : Fin a', ∑ k' : Fin c', ‖S'' x j' k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      ext k'
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 i' (Finset.mem_univ i')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 k' (Finset.mem_univ k')))
    have hzero3 : ∀ (i' : Fin a') (j' : Fin b') (k' : Fin c'), c ≤ (k' : ℕ) → S'' i' j' k' = 0 := by
      intro i' j' k' hk'
      have heig : specHerm (momentMarginal3_isHermitian S₀') k' = 0 := by
        rw [hspec3]; simp [padVec_apply, Nat.not_lt.mpr hk']
      have hdiag_kk := congr_fun (congr_fun hdiag3 k') k'
      simp only [Matrix.diagonal_apply_eq, heig, Complex.ofReal_zero] at hdiag_kk
      have hsum : ((normSq3 S'' : ℂ)⁻¹) * ∑ x : Fin a', ∑ y : Fin b',
          ((‖S'' x y k'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        simpa [momentMarginal3_eq, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          flattening3_apply, Fintype.sum_prod_type, Complex.real_smul, Complex.conj_mul',
          Complex.ofReal_pow, Complex.ofReal_inv] using hdiag_kk
      have hsum0 : (∑ x : Fin a', ∑ y : Fin b', ‖S'' x y k'‖ ^ 2) = 0 :=
        Complex.ofReal_injective (by
          simpa [Complex.ofReal_sum] using (mul_eq_zero.mp hsum |>.resolve_left hnorm_c))
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum0 i' (Finset.mem_univ i')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h1 j' (Finset.mem_univ j')))
    let S₀ : Tensor3 a b c := projTensor3 a b c ha hb hc S''
    have hS''_pad : S'' = padTensor3 a' b' c' S₀ := by
      ext i' j' k'
      simp only [padTensor3_apply, S₀, projTensor3_apply]
      split_ifs with h
      · rfl
      · rcases not_and_or.mp h with hi | hjk
        · exact congr_fun (congr_fun (hzero1 i' (Nat.le_of_not_lt hi)) j') k'
        · rcases not_and_or.mp hjk with hj | hk
          · exact congr_fun (hzero2 i' j' (Nat.le_of_not_lt hj)) k'
          · exact hzero3 i' j' k' (Nat.le_of_not_lt hk)
    have hS₀_ne : S₀ ≠ 0 := by
      intro h0; rw [h0] at hS''_pad; apply hS''_ne
      rw [hS''_pad]; ext i' j' k'; simp [padTensor3_apply]
    have hS₀_spec : specMoment3 S₀ = (uniformVec a, uniformVec b, uniformVec c) := by
      have hpad : padPoint3 a' b' c' (specMoment3 S₀) =
          padPoint3 a' b' c' (uniformVec a, uniformVec b, uniformVec c) := by
        rw [← specMoment3_padTensor3 ha hb hc S₀, ← hS''_pad]
        exact hS''_spec
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_))
      · have h := congr_fun (congrArg Prod.fst hpad) (Fin.castLE ha i)
        simpa [padPoint3_eq, padVec_apply, i.isLt] using h
      · have h := congr_fun (congrArg (fun x => x.2.1) hpad) (Fin.castLE hb j)
        simpa [padPoint3_eq, padVec_apply, j.isLt] using h
      · have h := congr_fun (congrArg (fun x => x.2.2) hpad) (Fin.castLE hc k)
        simpa [padPoint3_eq, padVec_apply, k.isLt] using h
    have hS₀_unif : HasUniformMarginals3 S₀ :=
      (hasUniformMarginals3_iff_specMoment3 S₀).mpr hS₀_spec
    rcases exists_ball_isSLSemistable3_of_uniform_marginals hS₀_ne hS₀_unif with ⟨δ, hδ_pos, hball⟩
    have hcont_proj : Continuous (projTensor3 a b c ha hb hc) := by
      simp_rw [funext (projTensor3_eq a b c ha hb hc)]
      fun_prop
    have hpre : projTensor3 a b c ha hb hc ⁻¹' Metric.ball S₀ δ ∈ 𝓝 S'' :=
      hcont_proj.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds S₀ hδ_pos)
    rcases mem_closure_iff_nhds.mp hS''_mem _ hpre with ⟨_, hmem_ball, g, rfl⟩
    refine ⟨projTensor3 a b c ha hb hc (glAction3 g T), hball _ hmem_ball, ?_⟩
    rw [projTensor3_eq_map3 ha hb hc, glAction3_apply, map3_comp]
    exact ⟨_, _, _, rfl⟩
  have h23 : (∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ RestrictsTo3 T S) →
      ∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ DegeneratesTo3 T S :=
    fun ⟨S, hss, hres⟩ => ⟨S, hss, .of_restrictsTo3 hres⟩
  have h31 : (∃ S : Tensor3 a b c, IsSLSemistable3 S ∧ DegeneratesTo3 T S) →
      padPoint3 a' b' c' (uniformVec a, uniformVec b, uniformVec c) ∈ momentPolytope3 T := by
    rintro ⟨S, hss, hdeg⟩
    have hu_S : (uniformVec a, uniformVec b, uniformVec c) ∈ momentPolytope3 S :=
      (theorem_uniform_marginals S).mp hss
    have hmono := proposition_degeneration_monotone ha hb hc hdeg
    exact hmono ⟨_, hu_S, rfl⟩
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end Papers.arxiv_2503_22633

