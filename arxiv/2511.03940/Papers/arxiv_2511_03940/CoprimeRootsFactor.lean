module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Chu, Kang Lyu, Chuan-Fu Yang, "Weak
   separability and partial Fermi isospectrality of discrete periodic Schrödinger operators",
   arXiv:2511.03940, https://arxiv.org/abs/2511.03940. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Root-of-Unity Factoring, Gershgorin Root Extraction, and Asymptotic Injectivity

This module extracts the polynomial factoring, Gershgorin characteristic-polynomial root
extraction, similarity invariance, and coprime root-of-unity asymptotic injectivity lemmas used by
`OneDimComplement.lean` for `Theorem \ref{theoliucpam}` (II) (`arXiv:2511.03940v1`).
-/

public section

namespace Papers.arxiv_2511_03940

open Finset Matrix Polynomial

lemma charpoly_eq_prod_of_roots_subset {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (α : n → ℂ) (hα_inj : Function.Injective α)
    (hα_root : ∀ i : n, A.charpoly.IsRoot (α i)) :
    A.charpoly = ∏ i : n, (X - C (α i)) := by
  classical
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hne : A.charpoly ≠ 0 := hmonic.ne_zero
  let s : Finset ℂ := Finset.univ.image α
  have hs_le : s.1 ≤ A.charpoly.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ s.1
    · have hx_mem : x ∈ s := hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx_mem
      have hcnt_s : s.1.count (α i) ≤ 1 := Multiset.nodup_iff_count_le_one.mp s.nodup (α i)
      have hcnt_r : 1 ≤ A.charpoly.roots.count (α i) :=
        Multiset.count_pos.mpr ((Polynomial.mem_roots hne).mpr (hα_root i))
      omega
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_s : s.1.card = Fintype.card n := by
    change s.card = Fintype.card n
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ]
  have hcard_r : A.charpoly.roots.card ≤ s.1.card := by
    rw [hcard_s, ← Matrix.charpoly_natDegree_eq_dim A]
    exact Polynomial.card_roots' A.charpoly
  have hroots_eq : s.1 = A.charpoly.roots := Multiset.eq_of_le_of_card_le hs_le hcard_r
  have hcard_deg : A.charpoly.roots.card = A.charpoly.natDegree := by
    rw [← hroots_eq, hcard_s, Matrix.charpoly_natDegree_eq_dim A]
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_deg, ← hroots_eq,
    ← Finset.prod_eq_multiset_prod, Finset.prod_image (fun _ _ _ _ h ↦ hα_inj h)]

lemma exists_roots_charpoly_of_pairwise_disjoint_gershgorinDisc {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℂ)
    (hdisj : Pairwise fun i j ↦ Disjoint (A.gershgorinDisc i) (A.gershgorinDisc j)) :
    ∃ α : n → ℂ, Function.Injective α ∧ (∀ i, α i ∈ A.gershgorinDisc i) ∧
      A.charpoly = ∏ i : n, (X - C (α i)) := by
  classical
  have hex : ∀ i : n, ∃ μ : ℂ, μ ∈ A.gershgorinDisc i ∧ A.charpoly.IsRoot μ := fun i ↦
    (Matrix.existsUnique_isRoot_charpoly_mem_gershgorinDisc_of_disjoint
      (fun j hj ↦ hdisj hj.symm)).exists
  choose α hα_disc hα_root using hex
  have hα_inj : Function.Injective α := by
    intro i j hij
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne) (hα_disc i)) (hij ▸ hα_disc j)
  exact ⟨α, hα_inj, hα_disc, charpoly_eq_prod_of_roots_subset A α hα_inj hα_root⟩

/-- Primitive-indexed `q₀`-th root of unity `exp(2π i k / q₀)` for `k : Fin q₀`. -/
noncomputable def rootOfUnityFin (q₀ : ℕ) (k : Fin q₀) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (q₀ : ℂ))

lemma rootOfUnityFin_zero {q₀ : ℕ} (hq₀ : 0 < q₀) :
    rootOfUnityFin q₀ ⟨0, hq₀⟩ = 1 := by
  simp [rootOfUnityFin]

lemma norm_rootOfUnityFin (q₀ : ℕ) (k : Fin q₀) : ‖rootOfUnityFin q₀ k‖ = 1 := by
  rw [rootOfUnityFin, show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) / (q₀ : ℂ) =
      (((2 * Real.pi * ((k : ℕ) : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma rootOfUnityFin_pow_eq_one {q₀ : ℕ} (hq₀ : 0 < q₀) (k : Fin q₀) :
    rootOfUnityFin q₀ k ^ q₀ = 1 := by
  have hq0C : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne'
  rw [rootOfUnityFin, ← Complex.exp_nat_mul,
    show (q₀ : ℂ) * (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (q₀ : ℂ)) =
      ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hq0C],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

lemma rootOfUnityFin_injective {q₀ : ℕ} (hq₀ : 0 < q₀) :
    Function.Injective (rootOfUnityFin q₀) := by
  intro k₁ k₂ heq
  rw [rootOfUnityFin, rootOfUnityFin, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨t, ht⟩ := heq
  have hq0C : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((k₁ : ℕ) : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I) * (((k₂ : ℕ) : ℂ) + (t : ℂ) * (q₀ : ℂ)) := by
    have h1 := congrArg (· * (q₀ : ℂ)) ht
    rw [div_mul_cancel₀ _ hq0C, add_mul, div_mul_cancel₀ _ hq0C] at h1
    linear_combination h1
  have hcast : (((k₁ : ℕ) : ℤ) : ℂ) = ((((k₂ : ℕ) : ℤ) + t * (q₀ : ℤ) : ℤ) : ℂ) := by
    push_cast; exact mul_left_cancel₀ hpi hmul
  have hint : ((k₁ : ℕ) : ℤ) = ((k₂ : ℕ) : ℤ) + t * (q₀ : ℤ) := Int.cast_injective hcast
  have hk₁ : ((k₁ : ℕ) : ℤ) < (q₀ : ℤ) := Int.ofNat_lt.mpr k₁.isLt
  have hk₂ : ((k₂ : ℕ) : ℤ) < (q₀ : ℤ) := Int.ofNat_lt.mpr k₂.isLt
  have ht0 : t = 0 := by
    rcases le_or_gt t (-1) with h1 | h1
    · nlinarith
    · rcases le_or_gt t 0 with h2 | h2
      · omega
      · nlinarith
  subst ht0; ext; omega

lemma X_pow_sub_one_eq_prod {q₀ : ℕ} (hq₀ : 0 < q₀) :
    (X ^ q₀ - 1 : Polynomial ℂ) = ∏ k : Fin q₀, (X - C (rootOfUnityFin q₀ k)) := by
  classical
  have hmonic : (X ^ q₀ - 1 : Polynomial ℂ).Monic := Polynomial.monic_X_pow_sub_C 1 hq₀.ne'
  have hne : (X ^ q₀ - 1 : Polynomial ℂ) ≠ 0 := hmonic.ne_zero
  have hdeg : (X ^ q₀ - 1 : Polynomial ℂ).natDegree = q₀ := Polynomial.natDegree_X_pow_sub_C 1
  let s : Finset ℂ := Finset.univ.image (rootOfUnityFin q₀)
  have hs_le : s.1 ≤ (X ^ q₀ - 1 : Polynomial ℂ).roots := by
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x ∈ s.1
    · have hx_mem : x ∈ s := hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx_mem
      have hcnt_s : s.1.count (rootOfUnityFin q₀ k) ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp s.nodup _
      have hroot : (X ^ q₀ - 1 : Polynomial ℂ).IsRoot (rootOfUnityFin q₀ k) := by
        simp [Polynomial.IsRoot, rootOfUnityFin_pow_eq_one hq₀ k]
      have hcnt_r : 1 ≤ (X ^ q₀ - 1 : Polynomial ℂ).roots.count (rootOfUnityFin q₀ k) :=
        Multiset.count_pos.mpr ((Polynomial.mem_roots hne).mpr hroot)
      omega
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_s : s.1.card = q₀ := by
    change s.card = q₀
    rw [Finset.card_image_of_injective _ (rootOfUnityFin_injective hq₀), Finset.card_univ,
      Fintype.card_fin]
  have hcard_r : (X ^ q₀ - 1 : Polynomial ℂ).roots.card ≤ s.1.card := by
    rw [hcard_s]; conv_rhs => rw [← hdeg]
    exact Polynomial.card_roots' _
  have hroots_eq : s.1 = (X ^ q₀ - 1 : Polynomial ℂ).roots :=
    Multiset.eq_of_le_of_card_le hs_le hcard_r
  have hcard_deg :
      (X ^ q₀ - 1 : Polynomial ℂ).roots.card = (X ^ q₀ - 1 : Polynomial ℂ).natDegree := by
    rw [← hroots_eq, hcard_s, hdeg]
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard_deg, ← hroots_eq,
    ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun _ _ _ _ h ↦ rootOfUnityFin_injective hq₀ h)]

lemma pow_sub_pow_eq_mul_prod_erase {q₀ : ℕ} (hq₀ : 0 < q₀) (w₁ w₂ : ℂ) :
    w₁ ^ q₀ - w₂ ^ q₀ =
      (w₁ - w₂) * ∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀),
        (w₁ - rootOfUnityFin q₀ k * w₂) := by
  by_cases hw₂ : w₂ = 0
  · subst hw₂
    have hq_sub : q₀ = 1 + (q₀ - 1) := by omega
    have hcard : (Finset.univ.erase (⟨0, hq₀⟩ : Fin q₀)).card = q₀ - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp only [zero_pow hq₀.ne', sub_zero, mul_zero, Finset.prod_const, hcard]
    conv_lhs => rw [hq_sub, pow_add, pow_one]
  · have hpoly := congrArg (eval (w₁ / w₂)) (X_pow_sub_one_eq_prod hq₀)
    simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at hpoly
    have hpow_prod : w₂ ^ q₀ = ∏ _k : Fin q₀, w₂ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfull : w₁ ^ q₀ - w₂ ^ q₀ = ∏ k : Fin q₀, (w₁ - rootOfUnityFin q₀ k * w₂) := by
      calc w₁ ^ q₀ - w₂ ^ q₀ = ((w₁ / w₂) ^ q₀ - 1) * w₂ ^ q₀ := by
            rw [sub_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ hw₂]
        _ = (∏ k : Fin q₀, (w₁ / w₂ - rootOfUnityFin q₀ k)) * ∏ _k : Fin q₀, w₂ := by
            rw [hpoly, hpow_prod]
        _ = ∏ k : Fin q₀, ((w₁ / w₂ - rootOfUnityFin q₀ k) * w₂) := Finset.prod_mul_distrib.symm
        _ = ∏ k : Fin q₀, (w₁ - rootOfUnityFin q₀ k * w₂) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [sub_mul, div_mul_cancel₀ _ hw₂]
    rw [hfull, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hq₀⟩ : Fin q₀)),
      rootOfUnityFin_zero hq₀, one_mul]

lemma prod_erase_eq_neg_sum_of_monic_eval_eq {P₀ : Polynomial ℂ} (hmonic : P₀.Monic)
    (hq₀ : 0 < P₀.natDegree) {w₁ w₂ : ℂ} (heval : P₀.eval w₁ = P₀.eval w₂) (hne : w₁ ≠ w₂) :
    (∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
        (w₁ - rootOfUnityFin P₀.natDegree k * w₂)) =
      -∑ j ∈ Finset.range P₀.natDegree,
        P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l) := by
  have hp₁ := congrArg (eval w₁) hmonic.as_sum
  have hp₂ := congrArg (eval w₂) hmonic.as_sum
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at hp₁ hp₂
  have hp : w₁ ^ P₀.natDegree + ∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * w₁ ^ j =
      w₂ ^ P₀.natDegree + ∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * w₂ ^ j := by
    rw [← hp₁, ← hp₂, heval]
  have hdiff : w₁ ^ P₀.natDegree - w₂ ^ P₀.natDegree =
      -∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * (w₁ ^ j - w₂ ^ j) := by
    rw [← Finset.sum_neg_distrib]
    have hsub :
        (∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * w₂ ^ j) -
          ∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * w₁ ^ j =
        ∑ j ∈ Finset.range P₀.natDegree, -(P₀.coeff j * (w₁ ^ j - w₂ ^ j)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linear_combination hp + hsub
  have hfac :
      (w₁ - w₂) *
        ∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
          (w₁ - rootOfUnityFin P₀.natDegree k * w₂) =
      (w₁ - w₂) *
        (-∑ j ∈ Finset.range P₀.natDegree,
          P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)) := by
    calc (w₁ - w₂) *
          ∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
            (w₁ - rootOfUnityFin P₀.natDegree k * w₂)
        = w₁ ^ P₀.natDegree - w₂ ^ P₀.natDegree := (pow_sub_pow_eq_mul_prod_erase hq₀ w₁ w₂).symm
      _ = -∑ j ∈ Finset.range P₀.natDegree, P₀.coeff j * (w₁ ^ j - w₂ ^ j) := hdiff
      _ = -∑ j ∈ Finset.range P₀.natDegree,
            P₀.coeff j * ((∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)) * (w₁ - w₂)) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [geom_sum₂_mul]
      _ = (w₁ - w₂) * (-∑ j ∈ Finset.range P₀.natDegree,
            P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)) := by
          rw [mul_neg, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) hfac

lemma inj_of_monic_eval_eq_of_large
    {P₀ : Polynomial ℂ} (hmonic : P₀.Monic) (hq₀ : 0 < P₀.natDegree)
    {C_P invCop R M₁ : ℝ} (hC_P : 1 + ∑ j ∈ Finset.range P₀.natDegree, ‖P₀.coeff j‖ ≤ C_P)
    (hinv : 1 ≤ invCop) (hM₁ : 0 ≤ M₁)
    (hR_M₁ : 4 * invCop * M₁ ≤ R)
    (hR_big : C_P * (P₀.natDegree : ℝ) * (4 * invCop) ^ (P₀.natDegree - 1) < R)
    {w₁ w₂ ρ₁ ρ₂ zL : ℂ} (hzL : ‖zL‖ = R)
    (hρ₁ : ‖ρ₁‖ = 1) (hρ₂ : ‖ρ₂‖ = 1)
    (hsep : ∀ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
      1 ≤ invCop * ‖ρ₁ - rootOfUnityFin P₀.natDegree k * ρ₂‖)
    (hw₁ : ‖w₁ - ρ₁ * zL‖ ≤ M₁) (hw₂ : ‖w₂ - ρ₂ * zL‖ ≤ M₁)
    (heval : P₀.eval w₁ = P₀.eval w₂) : w₁ = w₂ := by
  by_contra hne
  have hid := prod_erase_eq_neg_sum_of_monic_eval_eq hmonic hq₀ heval hne
  rcases eq_or_ne P₀.natDegree 1 with hdeg1 | hdeg_ne1
  · have hemp : Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, hdeg1]
    rw [hemp, Finset.prod_empty, hdeg1, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, mul_zero, neg_zero] at hid
    exact one_ne_zero hid
  · have hdeg2 : 2 ≤ P₀.natDegree := by omega
    have hC_P_pos : 0 < C_P := by
      have h0 : 0 ≤ ∑ j ∈ Finset.range P₀.natDegree, ‖P₀.coeff j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hterm_nn : 0 ≤ C_P * (P₀.natDegree : ℝ) * (4 * invCop) ^ (P₀.natDegree - 1) := by
      positivity
    have hR_pos : 0 < R := lt_of_le_of_lt hterm_nn hR_big
    have hM₁_le_R : M₁ ≤ R := by
      have h1 : 1 ≤ 4 * invCop := by linarith
      calc M₁ = 1 * M₁ := (one_mul _).symm
        _ ≤ (4 * invCop) * M₁ := mul_le_mul_of_nonneg_right h1 hM₁
        _ ≤ R := hR_M₁
    have hw₁_le : ‖w₁‖ ≤ 2 * R := by
      calc ‖w₁‖ = ‖ρ₁ * zL + (w₁ - ρ₁ * zL)‖ := by ring_nf
        _ ≤ ‖ρ₁ * zL‖ + ‖w₁ - ρ₁ * zL‖ := norm_add_le _ _
        _ ≤ ‖ρ₁‖ * ‖zL‖ + M₁ := by rw [norm_mul]; linarith
        _ = R + M₁ := by rw [hρ₁, one_mul, hzL]
        _ ≤ 2 * R := by linarith
    have hw₂_le : ‖w₂‖ ≤ 2 * R := by
      calc ‖w₂‖ = ‖ρ₂ * zL + (w₂ - ρ₂ * zL)‖ := by ring_nf
        _ ≤ ‖ρ₂ * zL‖ + ‖w₂ - ρ₂ * zL‖ := norm_add_le _ _
        _ ≤ ‖ρ₂‖ * ‖zL‖ + M₁ := by rw [norm_mul]; linarith
        _ = R + M₁ := by rw [hρ₂, one_mul, hzL]
        _ ≤ 2 * R := by linarith
    have hC_P_ge1 : 1 ≤ C_P := by
      have h0 : 0 ≤ ∑ j ∈ Finset.range P₀.natDegree, ‖P₀.coeff j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hR1 : 1 ≤ R := by
      have h1 : 1 ≤ (4 * invCop) ^ (P₀.natDegree - 1) := one_le_pow₀ (by linarith)
      have h2 : (2 : ℝ) ≤ (P₀.natDegree : ℝ) := by exact_mod_cast hdeg2
      have h12 : 1 ≤ C_P * (P₀.natDegree : ℝ) := by nlinarith
      have h1' : 1 ≤ C_P * (P₀.natDegree : ℝ) * (4 * invCop) ^ (P₀.natDegree - 1) := by
        nlinarith
      linarith
    have h2R1 : 1 ≤ 2 * R := by linarith
    have hLHS_factor : ∀ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
        R / (2 * invCop) ≤ ‖w₁ - rootOfUnityFin P₀.natDegree k * w₂‖ := by
      intro k hk
      let ζ := rootOfUnityFin P₀.natDegree k
      have hζ : ‖ζ‖ = 1 := norm_rootOfUnityFin P₀.natDegree k
      have hsep_k : R / invCop ≤ ‖ρ₁ - ζ * ρ₂‖ * R := by
        rw [div_le_iff₀ (by linarith)]
        have hs := hsep k hk
        calc R = 1 * R := (one_mul _).symm
          _ ≤ (invCop * ‖ρ₁ - ζ * ρ₂‖) * R := mul_le_mul_of_nonneg_right hs hR_pos.le
          _ = (‖ρ₁ - ζ * ρ₂‖ * R) * invCop := by ring
      have hsplit : w₁ - ζ * w₂ = (ρ₁ - ζ * ρ₂) * zL + ((w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL)) := by
        ring
      have herr : ‖(w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL)‖ ≤ 2 * M₁ := by
        calc ‖(w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL)‖
            ≤ ‖w₁ - ρ₁ * zL‖ + ‖ζ * (w₂ - ρ₂ * zL)‖ := norm_sub_le _ _
          _ ≤ M₁ + ‖ζ‖ * ‖w₂ - ρ₂ * zL‖ := by rw [norm_mul]; linarith
          _ ≤ M₁ + 1 * M₁ := by rw [hζ]; linarith
          _ = 2 * M₁ := by ring
      have h2M₁ : 2 * M₁ ≤ R / (2 * invCop) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      calc R / (2 * invCop) = R / invCop - R / (2 * invCop) := by ring
        _ ≤ ‖(ρ₁ - ζ * ρ₂) * zL‖ - ‖(w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL)‖ := by
            rw [norm_mul, hzL]; linarith
        _ ≤ ‖(ρ₁ - ζ * ρ₂) * zL + ((w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL))‖ := by
            simpa only [sub_neg_eq_add, norm_neg] using
              norm_sub_norm_le ((ρ₁ - ζ * ρ₂) * zL) (-((w₁ - ρ₁ * zL) - ζ * (w₂ - ρ₂ * zL)))
        _ = ‖w₁ - ζ * w₂‖ := by rw [← hsplit]
    have hcard_erase :
        (Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree)).card = P₀.natDegree - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hLHS_ge : (R / (2 * invCop)) ^ (P₀.natDegree - 1) ≤
        ‖∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
          (w₁ - rootOfUnityFin P₀.natDegree k * w₂)‖ := by
      rw [norm_prod, ← hcard_erase, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg hR_pos.le (by linarith)) hLHS_factor
    have hRHS_le : ‖-∑ j ∈ Finset.range P₀.natDegree,
          P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)‖ ≤
        C_P * (P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2) := by
      rw [norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range P₀.natDegree,
          ‖P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)‖ ≤
            ‖P₀.coeff j‖ * ((P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2)) := by
        intro j hj
        have hj_lt : j < P₀.natDegree := Finset.mem_range.mp hj
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        have hinner : ∀ l ∈ Finset.range j,
            ‖w₁ ^ l * w₂ ^ (j - 1 - l)‖ ≤ (2 * R) ^ (P₀.natDegree - 2) := by
          intro l hl
          have hl_lt : l < j := Finset.mem_range.mp hl
          rw [norm_mul, norm_pow, norm_pow]
          have h1 : ‖w₁‖ ^ l * ‖w₂‖ ^ (j - 1 - l) ≤ (2 * R) ^ l * (2 * R) ^ (j - 1 - l) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw₁_le l)
              (pow_le_pow_left₀ (norm_nonneg _) hw₂_le (j - 1 - l))
              (pow_nonneg (norm_nonneg _) _) (pow_nonneg (by positivity) _)
          rw [← pow_add, show l + (j - 1 - l) = j - 1 by omega] at h1
          exact h1.trans (pow_le_pow_right₀ h2R1 (by omega))
        calc ∑ l ∈ Finset.range j, ‖w₁ ^ l * w₂ ^ (j - 1 - l)‖
            ≤ ∑ _l ∈ Finset.range j, (2 * R) ^ (P₀.natDegree - 2) := Finset.sum_le_sum hinner
          _ = (j : ℝ) * (2 * R) ^ (P₀.natDegree - 2) := by simp [nsmul_eq_mul]
          _ ≤ (P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) (pow_nonneg (by positivity) _)
      calc ∑ j ∈ Finset.range P₀.natDegree,
            ‖P₀.coeff j * ∑ l ∈ Finset.range j, w₁ ^ l * w₂ ^ (j - 1 - l)‖
          ≤ ∑ j ∈ Finset.range P₀.natDegree,
              ‖P₀.coeff j‖ * ((P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.range P₀.natDegree, ‖P₀.coeff j‖) *
              ((P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ C_P * ((P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_P * (P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2) := by ring
    have hcontra : C_P * (P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2) <
        (R / (2 * invCop)) ^ (P₀.natDegree - 1) := by
      have hden_pos : 0 < (2 * invCop) ^ (P₀.natDegree - 1) := pow_pos (by linarith) _
      rw [div_pow, lt_div_iff₀ hden_pos, mul_pow]
      have hpow_R : R ^ (P₀.natDegree - 1) = R * R ^ (P₀.natDegree - 2) := by
        have heq : P₀.natDegree - 1 = (P₀.natDegree - 2) + 1 := by omega
        rw [heq, pow_succ']
      have hpow_mul : 2 ^ (P₀.natDegree - 2) * (2 * invCop) ^ (P₀.natDegree - 1) ≤
          (4 * invCop) ^ (P₀.natDegree - 1) := by
        have h2le : (2 : ℝ) ^ (P₀.natDegree - 2) ≤ (2 : ℝ) ^ (P₀.natDegree - 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        calc (2 : ℝ) ^ (P₀.natDegree - 2) * (2 * invCop) ^ (P₀.natDegree - 1)
            ≤ (2 : ℝ) ^ (P₀.natDegree - 1) * (2 * invCop) ^ (P₀.natDegree - 1) :=
              mul_le_mul_of_nonneg_right h2le hden_pos.le
          _ = (4 * invCop) ^ (P₀.natDegree - 1) := by
              rw [← mul_pow]; ring
      have hpowR_pos : 0 < R ^ (P₀.natDegree - 2) := pow_pos hR_pos _
      calc C_P * (P₀.natDegree : ℝ) * (2 ^ (P₀.natDegree - 2) * R ^ (P₀.natDegree - 2)) *
            (2 * invCop) ^ (P₀.natDegree - 1)
          = C_P * (P₀.natDegree : ℝ) *
              (2 ^ (P₀.natDegree - 2) * (2 * invCop) ^ (P₀.natDegree - 1)) *
              R ^ (P₀.natDegree - 2) := by ring
        _ ≤ C_P * (P₀.natDegree : ℝ) * (4 * invCop) ^ (P₀.natDegree - 1) *
              R ^ (P₀.natDegree - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_mul (by positivity)) hpowR_pos.le
        _ < R * R ^ (P₀.natDegree - 2) := mul_lt_mul_of_pos_right hR_big hpowR_pos
        _ = R ^ (P₀.natDegree - 1) := hpow_R.symm
    have hRHS_le' : ‖∏ k ∈ Finset.univ.erase (⟨0, hq₀⟩ : Fin P₀.natDegree),
          (w₁ - rootOfUnityFin P₀.natDegree k * w₂)‖ ≤
        C_P * (P₀.natDegree : ℝ) * (2 * R) ^ (P₀.natDegree - 2) := by
      rw [hid]; exact hRHS_le
    have hle := hLHS_ge.trans hRHS_le'
    linarith

lemma charpoly_sim_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A M P Pinv : Matrix n n ℂ} (hPPinv : Pinv * P = 1) (hPinvP : P * Pinv = 1)
    (hconj : Pinv * A * P = M) :
    (A.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1).det =
      (M.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1).det := by
  have h1 : Pinv.map Polynomial.C * P.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hPPinv]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h2 : P.map Polynomial.C * Pinv.map Polynomial.C = 1 := by
    rw [← Matrix.map_mul, hPinvP]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have h3 : Pinv.map Polynomial.C * (A.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1) *
      P.map Polynomial.C = M.map Polynomial.C - (Polynomial.X : ℂ[X]) • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1,
      ← Matrix.map_mul, ← Matrix.map_mul, hconj]
  rw [← h3, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1, Matrix.det_one,
    one_mul]

lemma exp_add_inv_injOn_Ioi :
    Set.InjOn (fun r : ℝ ↦ Real.exp r + (Real.exp r)⁻¹) (Set.Ioi (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ heq
  dsimp only at heq
  have ha1 : 1 < Real.exp r₁ := Real.one_lt_exp_iff.mpr hr₁
  have hb1 : 1 < Real.exp r₂ := Real.one_lt_exp_iff.mpr hr₂
  have ha0 : 0 < Real.exp r₁ := Real.exp_pos r₁
  have hb0 : 0 < Real.exp r₂ := Real.exp_pos r₂
  have hfac : (Real.exp r₁ - Real.exp r₂) * (Real.exp r₁ * Real.exp r₂ - 1) = 0 := by
    calc (Real.exp r₁ - Real.exp r₂) * (Real.exp r₁ * Real.exp r₂ - 1)
        = Real.exp r₁ * Real.exp r₂ *
            ((Real.exp r₁ + (Real.exp r₁)⁻¹) - (Real.exp r₂ + (Real.exp r₂)⁻¹)) := by
          field_simp [ha0.ne', hb0.ne']; ring
      _ = 0 := by rw [heq, sub_self, mul_zero]
  have hab_pos : Real.exp r₁ * Real.exp r₂ - 1 ≠ 0 := by nlinarith
  exact Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hab_pos))

end Papers.arxiv_2511_03940
