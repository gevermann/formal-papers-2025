module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.QuasiJordanDer
import Mathlib.Tactic.NoncommRing

/-!
# Brešar's Theorem for Jordan Derivations on Semiprime Algebras

Self-contained Lean 4 proof of Brešar's (1988) theorem (`[Br0]` in
`main.tex`) that every Jordan derivation of a unital semiprime
algebra over a field of characteristic `≠ 2` is an associative derivation, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_19078.jordanDerSubmodule_eq_derSubmodule_of_isSemiprimeRing`:
  Brešar's (1988) theorem `JDer(A) = Der(A)` on unital semiprime algebras.

## Source correspondence

- `main.tex` line 61 (`\cite{Br0}`), line 243,
  and lines 692–696 (Corollary 4.6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

private lemma nsmul_two_cancel_sp {F M : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [AddCommGroup M] [Module F M] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  have h2 : ∀ z : M, (2 : F) • z = (2 : ℕ) • z := fun z ↦ by
    rw [← Nat.cast_ofNat, Nat.cast_smul_eq_nsmul]
  have h' := congrArg (fun z : M ↦ (2 : F)⁻¹ • z) ((h2 x).trans (h.trans (h2 y).symm))
  simpa only [smul_smul, inv_mul_cancel₀ hchar, one_smul] using h'

/-- Brešar's theorem (1988): on a unital semiprime algebra `A` over a field `F` with `2 ≠ 0`,
every Jordan derivation is an associative derivation (`JDer(A) = Der(A)`). -/
theorem jordanDerSubmodule_eq_derSubmodule_of_isSemiprimeRing {F A : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) [Ring A] [Algebra F A] [IsSemiprimeRing A] :
    jordanDerSubmodule F A = derSubmodule F A := by
  refine le_antisymm ?_ derSubmodule_le_jordanDerSubmodule
  intro d hd
  have hdj := mem_jordanDerSubmodule.mp hd
  let φ : A → A → A := fun x y ↦ d (x * y) - d x * y - x * d y
  have hφ_add_left : ∀ x₁ x₂ y : A, φ (x₁ + x₂) y = φ x₁ y + φ x₂ y := fun x₁ x₂ y ↦ by
    simp only [φ, add_mul, map_add]; noncomm_ring
  have hφ_add_right : ∀ x y₁ y₂ : A, φ x (y₁ + y₂) = φ x y₁ + φ x y₂ := fun x y₁ y₂ ↦ by
    simp only [φ, mul_add, map_add]; noncomm_ring
  have hφ_skew : ∀ x y : A, φ y x = -φ x y := fun x y ↦
    eq_neg_of_add_eq_zero_right (by
      calc φ x y + φ y x = d (x ∘ⱼ y) - (d x ∘ⱼ y + x ∘ⱼ d y) := by
            simp only [φ, jordanMul_def, map_add]; abel
        _ = 0 := sub_eq_zero.mpr (hdj x y))
  have hφ_self : ∀ x : A, φ x x = 0 := fun x ↦ by
    simp [φ, jordanDer_map_mul_self hchar hd x, sub_sub]
  have hd_xy : ∀ x y : A, d (x * y) = φ x y + d x * y + x * d y := fun x y ↦ by
    simp only [φ]; abel
  have hd_yx : ∀ x y : A, d (y * x) = -φ x y + d y * x + y * d x := fun x y ↦ by
    rw [← hφ_skew x y]; simp only [φ]; abel
  have hφ_anti_comm : ∀ x y : A, φ x y * ⁅x, y⁆ + ⁅x, y⁆ * φ x y = 0 := fun x y ↦ by
    have h1 := jordanDer_map_mul_self hchar hd (x ∘ⱼ y)
    have h2 := jordanDer_map_mul_self hchar hd (x * y)
    have h3 := jordanDer_map_mul_self hchar hd (y * x)
    have h4 := jordanDer_map_mul_mul_self hchar hd x (y * y)
    have h5 := jordanDer_map_mul_mul_self hchar hd y (x * x)
    rw [jordanDer_map_mul_self hchar hd y] at h4
    rw [jordanDer_map_mul_self hchar hd x] at h5
    have hsplit : (x ∘ⱼ y) * (x ∘ⱼ y) =
        (x * y) * (x * y) + (y * x) * (y * x) + x * (y * y) * x + y * (x * x) * y := by
      simp only [jordanMul_def]; noncomm_ring
    have hcomp := congr_arg d hsplit
    rw [map_add, map_add, map_add, h1, h2, h3, h4, h5, hdj x y, hd_xy x y, hd_yx x y] at hcomp
    calc φ x y * ⁅x, y⁆ + ⁅x, y⁆ * φ x y
        = ((φ x y + d x * y + x * d y) * (x * y) + (x * y) * (φ x y + d x * y + x * d y)) +
            ((-φ x y + d y * x + y * d x) * (y * x) + (y * x) * (-φ x y + d y * x + y * d x)) +
            (d x * (y * y) * x + x * (d y * y + y * d y) * x + x * (y * y) * d x) +
            (d y * (x * x) * y + y * (d x * x + x * d x) * y + y * (x * x) * d y) -
            ((d x ∘ⱼ y + x ∘ⱼ d y) * (x ∘ⱼ y) + (x ∘ⱼ y) * (d x ∘ⱼ y + x ∘ⱼ d y)) := by
            simp only [jordanMul_def, Ring.lie_def]; noncomm_ring
      _ = 0 := sub_eq_zero.mpr hcomp.symm
  have hd_lie : ∀ x y : A, d ⁅x, y⁆ = (2 : ℕ) • φ x y + ⁅d x, y⁆ + ⁅x, d y⁆ := fun x y ↦ by
    calc d ⁅x, y⁆ = d (x * y) - d (y * x) := by simp only [Ring.lie_def, map_sub]
      _ = (φ x y + d x * y + x * d y) - (-φ x y + d y * x + y * d x) := by
          rw [hd_xy x y, hd_yx x y]
      _ = (2 : ℕ) • φ x y + ⁅d x, y⁆ + ⁅x, d y⁆ := by
          simp only [Ring.lie_def, two_nsmul]; noncomm_ring
  have hφ_lie : ∀ x y z : A, φ z ⁅x, y⁆ = ⁅φ x y, z⁆ := fun x y z ↦ by
    have h1 := hdj (x * y) z
    have h2 := jordanDer_map_sandwich_symm hchar hd x y z
    have hsplit : (x * y) ∘ⱼ z = (x * y * z + z * y * x) + z * ⁅x, y⁆ := by
      simp only [jordanMul_def, Ring.lie_def]; noncomm_ring
    have hcomp := congr_arg d hsplit
    rw [map_add, h1, h2, hd_xy x y] at hcomp
    calc φ z ⁅x, y⁆ = d (z * ⁅x, y⁆) - d z * ⁅x, y⁆ - z * d ⁅x, y⁆ := rfl
      _ = (((φ x y + d x * y + x * d y) ∘ⱼ z + (x * y) ∘ⱼ d z) -
            (d x * y * z + x * d y * z + x * y * d z +
              d z * y * x + z * d y * x + z * y * d x)) -
            d z * ⁅x, y⁆ - z * ((2 : ℕ) • φ x y + ⁅d x, y⁆ + ⁅x, d y⁆) := by
            rw [eq_sub_of_add_eq' hcomp.symm, hd_lie x y]
      _ = ⁅φ x y, z⁆ := by
            simp only [jordanMul_def, Ring.lie_def, two_nsmul]; noncomm_ring
  have hφ_comm_lie : ∀ x y : A, φ x y * ⁅x, y⁆ = 0 ∧ ⁅x, y⁆ * φ x y = 0 := fun x y ↦ by
    have h1 : φ x y * ⁅x, y⁆ - ⁅x, y⁆ * φ x y = 0 := by
      have h0 : ⁅φ x y, ⁅x, y⁆⁆ = 0 := by rw [← hφ_lie x y ⁅x, y⁆, hφ_self]
      simpa only [Ring.lie_def] using h0
    have h2 := hφ_anti_comm x y
    have hmul1 : φ x y * ⁅x, y⁆ = 0 := by
      apply nsmul_two_cancel_sp hchar
      calc (2 : ℕ) • (φ x y * ⁅x, y⁆)
          = (φ x y * ⁅x, y⁆ - ⁅x, y⁆ * φ x y) + (φ x y * ⁅x, y⁆ + ⁅x, y⁆ * φ x y) := by
              rw [two_nsmul]; abel
        _ = (2 : ℕ) • (0 : A) := by rw [h1, h2, add_zero, nsmul_zero]
    exact ⟨hmul1, by
      calc ⁅x, y⁆ * φ x y = (φ x y * ⁅x, y⁆ + ⁅x, y⁆ * φ x y) - φ x y * ⁅x, y⁆ := by abel
        _ = 0 := by rw [h2, hmul1, sub_zero]⟩
  have hφ_pol_y : ∀ x y z : A, φ x y * ⁅x, z⁆ + φ x z * ⁅x, y⁆ = 0 := fun x y z ↦ by
    have h := (hφ_comm_lie x (y + z)).1
    have hlie : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by simp only [Ring.lie_def]; noncomm_ring
    rwa [hφ_add_right, hlie, add_mul, mul_add, mul_add, (hφ_comm_lie x y).1,
      (hφ_comm_lie x z).1, zero_add, add_zero] at h
  have hφ_pol_y_rev : ∀ x y z : A, ⁅x, y⁆ * φ x z + ⁅x, z⁆ * φ x y = 0 := fun x y z ↦ by
    have h := (hφ_comm_lie x (y + z)).2
    have hlie : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by simp only [Ring.lie_def]; noncomm_ring
    rwa [hφ_add_right, hlie, add_mul, mul_add, mul_add, (hφ_comm_lie x y).2,
      (hφ_comm_lie x z).2, zero_add, add_zero] at h
  have hφ_same_x : ∀ x y z : A, φ x y * ⁅x, z⁆ = 0 ∧ ⁅x, z⁆ * φ x y = 0 := by
    have hmid_xy : ∀ x y w : A, φ x y * w * ⁅x, y⁆ = 0 := fun x y w ↦ by
      have h1 : ∀ r : A, ⁅φ x y, r⁆ * ⁅⁅x, y⁆, r⁆ = 0 := fun r ↦ by
        have h0 := (hφ_comm_lie ⁅x, y⁆ r).1
        rwa [hφ_skew, hφ_lie, neg_mul, neg_eq_zero] at h0
      have h2 : ∀ r : A, ⁅⁅x, y⁆, r⁆ * ⁅φ x y, r⁆ = 0 := fun r ↦ by
        have h0 := (hφ_comm_lie ⁅x, y⁆ r).2
        rwa [hφ_skew, hφ_lie, mul_neg, neg_eq_zero] at h0
      have h3 : ∀ r : A, φ x y * r * ⁅x, y⁆ * r * φ x y = 0 := fun r ↦ by
        have h0 := congr_arg (fun a : A ↦ a * φ x y) (h1 r)
        rw [zero_mul] at h0
        calc φ x y * r * ⁅x, y⁆ * r * φ x y
            = ⁅φ x y, r⁆ * ⁅⁅x, y⁆, r⁆ * φ x y +
                r * (φ x y * ⁅x, y⁆) * (r * φ x y) +
                (φ x y * r ^ 2 - r * φ x y * r) * (⁅x, y⁆ * φ x y) := by
                simp only [Ring.lie_def]; noncomm_ring
          _ = 0 := by
              rw [h0, (hφ_comm_lie x y).1, (hφ_comm_lie x y).2]; noncomm_ring
      have h4 : ∀ r : A, ⁅x, y⁆ * r * φ x y * r * ⁅x, y⁆ = 0 := fun r ↦ by
        have h0 := congr_arg (fun a : A ↦ a * ⁅x, y⁆) (h2 r)
        rw [zero_mul] at h0
        calc ⁅x, y⁆ * r * φ x y * r * ⁅x, y⁆
            = ⁅⁅x, y⁆, r⁆ * ⁅φ x y, r⁆ * ⁅x, y⁆ +
                r * (⁅x, y⁆ * φ x y) * (r * ⁅x, y⁆) +
                (⁅x, y⁆ * r ^ 2 - r * ⁅x, y⁆ * r) * (φ x y * ⁅x, y⁆) := by
                simp only [Ring.lie_def]; noncomm_ring
          _ = 0 := by
              rw [h0, (hφ_comm_lie x y).1, (hφ_comm_lie x y).2]; noncomm_ring
      have h4_pol : ∀ r t : A,
          ⁅x, y⁆ * r * φ x y * t * ⁅x, y⁆ + ⁅x, y⁆ * t * φ x y * r * ⁅x, y⁆ = 0 := fun r t ↦ by
        have h0 := h4 (r + t)
        calc ⁅x, y⁆ * r * φ x y * t * ⁅x, y⁆ + ⁅x, y⁆ * t * φ x y * r * ⁅x, y⁆
            = ⁅x, y⁆ * (r + t) * φ x y * (r + t) * ⁅x, y⁆ -
                ⁅x, y⁆ * r * φ x y * r * ⁅x, y⁆ - ⁅x, y⁆ * t * φ x y * t * ⁅x, y⁆ := by
                noncomm_ring
          _ = 0 := by rw [h0, h4 r, h4 t]; noncomm_ring
      refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
        (φ x y * w * ⁅x, y⁆) fun t ↦ ?_
      have hswap : ⁅x, y⁆ * t * φ x y * w * ⁅x, y⁆ = -(⁅x, y⁆ * w * φ x y * t * ⁅x, y⁆) :=
        eq_neg_of_add_eq_zero_left (h4_pol t w)
      calc (φ x y * w * ⁅x, y⁆) * t * (φ x y * w * ⁅x, y⁆)
          = φ x y * w * (⁅x, y⁆ * t * φ x y * w * ⁅x, y⁆) := by noncomm_ring
        _ = -(φ x y * w * (⁅x, y⁆ * w * φ x y * t * ⁅x, y⁆)) := by rw [hswap]; noncomm_ring
        _ = -((φ x y * w * ⁅x, y⁆ * w * φ x y) * t * ⁅x, y⁆) := by noncomm_ring
        _ = 0 := by rw [h3 w, zero_mul, zero_mul, neg_zero]
    intro x y z
    refine ⟨?_, ?_⟩
    · refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
        (φ x y * ⁅x, z⁆) fun r ↦ ?_
      have hp : φ x y * ⁅x, z⁆ = -(φ x z * ⁅x, y⁆) :=
        eq_neg_of_add_eq_zero_left (hφ_pol_y x y z)
      calc (φ x y * ⁅x, z⁆) * r * (φ x y * ⁅x, z⁆)
          = (-(φ x z * ⁅x, y⁆)) * r * (φ x y * ⁅x, z⁆) := by rw [hp]
        _ = -(φ x z * (⁅x, y⁆ * r * φ x y) * ⁅x, z⁆) := by noncomm_ring
        _ = 0 := by rw [hmid_xy x z (⁅x, y⁆ * r * φ x y), neg_zero]
    · refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
        (⁅x, z⁆ * φ x y) fun r ↦ ?_
      have hp : ⁅x, z⁆ * φ x y = -(⁅x, y⁆ * φ x z) :=
        eq_neg_of_add_eq_zero_right (hφ_pol_y_rev x y z)
      have hmid' : ∀ a b w : A, ⁅a, b⁆ * w * φ a b = 0 := fun a b w ↦
        (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
          (⁅a, b⁆ * w * φ a b) fun t ↦ by
          calc (⁅a, b⁆ * w * φ a b) * t * (⁅a, b⁆ * w * φ a b)
              = ⁅a, b⁆ * w * (φ a b * t * ⁅a, b⁆) * w * φ a b := by noncomm_ring
            _ = 0 := by rw [hmid_xy a b t, mul_zero, zero_mul, zero_mul]
      calc (⁅x, z⁆ * φ x y) * r * (⁅x, z⁆ * φ x y)
          = (⁅x, z⁆ * φ x y) * r * (-(⁅x, y⁆ * φ x z)) := by rw [hp]
        _ = -(⁅x, z⁆ * (φ x y * r * ⁅x, y⁆) * φ x z) := by noncomm_ring
        _ = 0 := by rw [hmid' x z (φ x y * r * ⁅x, y⁆), neg_zero]
  have hφ_all_lie_left : ∀ x y w z : A, φ x y * ⁅w, z⁆ = 0 := fun x y w z ↦ by
    have hp : φ x y * ⁅w, z⁆ = -(φ w y * ⁅x, z⁆) := by
      have h0 := (hφ_same_x (x + w) y z).1
      have hlie : ⁅x + w, z⁆ = ⁅x, z⁆ + ⁅w, z⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [hφ_add_left, hlie, add_mul, mul_add, mul_add, (hφ_same_x x y z).1,
        (hφ_same_x w y z).1, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
      (φ x y * ⁅w, z⁆) fun r ↦ ?_
    have hmid : ⁅x, z⁆ * r * φ x y = 0 := by
      have hprod : ⁅x, z * r⁆ = ⁅x, z⁆ * r + z * ⁅x, r⁆ := by simp only [Ring.lie_def]; noncomm_ring
      have h0 := (hφ_same_x x y (z * r)).2
      rw [hprod, add_mul] at h0
      have h1 : z * (⁅x, r⁆ * φ x y) = 0 := by rw [(hφ_same_x x y r).2, mul_zero]
      rwa [mul_assoc z, h1, add_zero] at h0
    calc (φ x y * ⁅w, z⁆) * r * (φ x y * ⁅w, z⁆)
        = (-(φ w y * ⁅x, z⁆)) * r * (φ x y * ⁅w, z⁆) := by rw [hp]
      _ = -(φ w y * (⁅x, z⁆ * r * φ x y) * ⁅w, z⁆) := by noncomm_ring
      _ = 0 := by rw [hmid, mul_zero, zero_mul, neg_zero]
  have hφ_all_lie_right : ∀ x y w z : A, ⁅w, z⁆ * φ x y = 0 := fun x y w z ↦ by
    have hp : ⁅w, z⁆ * φ x y = -(⁅x, z⁆ * φ w y) := by
      have h0 := (hφ_same_x (x + w) y z).2
      have hlie : ⁅x + w, z⁆ = ⁅x, z⁆ + ⁅w, z⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [hφ_add_left, hlie, add_mul, mul_add, mul_add, (hφ_same_x x y z).2,
        (hφ_same_x w y z).2, zero_add, add_zero] at h0
      exact eq_neg_of_add_eq_zero_right h0
    refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance
      (⁅w, z⁆ * φ x y) fun r ↦ ?_
    have hmid : φ x y * r * ⁅x, z⁆ = 0 := by
      have hprod : ⁅x, r * z⁆ = ⁅x, r⁆ * z + r * ⁅x, z⁆ := by simp only [Ring.lie_def]; noncomm_ring
      have h0 := (hφ_same_x x y (r * z)).1
      rw [hprod, mul_add] at h0
      have h1 : φ x y * (⁅x, r⁆ * z) = 0 := by
        rw [← mul_assoc, (hφ_same_x x y r).1, zero_mul]
      rw [h1, zero_add] at h0
      rwa [← mul_assoc] at h0
    calc (⁅w, z⁆ * φ x y) * r * (⁅w, z⁆ * φ x y)
        = (⁅w, z⁆ * φ x y) * r * (-(⁅x, z⁆ * φ w y)) := by rw [hp]
      _ = -(⁅w, z⁆ * (φ x y * r * ⁅x, z⁆) * φ w y) := by noncomm_ring
      _ = 0 := by rw [hmid, mul_zero, zero_mul, neg_zero]
  rw [mem_derSubmodule]
  intro x y
  apply sub_eq_zero.mp
  rw [show d (x * y) - (d x * y + x * d y) = φ x y by simp only [φ]; abel]
  let u := φ x y
  let c := ⁅x, y⁆
  have huc : ∀ z : A, u * z * c = 0 := fun z ↦ by
    have h0 := hφ_all_lie_left x y c z
    simp only [Ring.lie_def] at h0
    calc u * z * c = (u * c) * z - u * (c * z - z * c) := by noncomm_ring
      _ = 0 := by rw [hφ_all_lie_left x y x y, h0, zero_mul, sub_zero]
  have hcu : ∀ z : A, c * z * u = 0 := fun z ↦ by
    have h0 := hφ_all_lie_right x y c z
    simp only [Ring.lie_def] at h0
    calc c * z * u = z * (c * u) + (c * z - z * c) * u := by noncomm_ring
      _ = 0 := by rw [hφ_all_lie_right x y x y, h0, mul_zero, zero_add]
  have hquad : ∀ r z : A, u * r * u * z * u = 0 := fun r z ↦ by
    have h0 : d (u * z * c + c * z * u) = 0 := by rw [huc z, hcu z, add_zero, map_zero]
    rw [jordanDer_map_sandwich_symm hchar hd u z c] at h0
    have hmul := congr_arg (fun w : A ↦ u * r * w) h0
    simp only [mul_zero, mul_add] at hmul
    have hmul_lie : ∀ w a b : A, u * w * ⁅a, b⁆ = 0 := fun w a b ↦ by
      have h1 : u * ⁅a, b⁆ = 0 := hφ_all_lie_left x y a b
      have h2 : u * ⁅w, ⁅a, b⁆⁆ = 0 := hφ_all_lie_left x y w ⁅a, b⁆
      simp only [Ring.lie_def] at h1 h2 ⊢
      calc u * w * (a * b - b * a)
          = (u * (a * b - b * a)) * w + u * (w * (a * b - b * a) - (a * b - b * a) * w) := by
              noncomm_ring
        _ = 0 := by rw [h1, h2, zero_mul, add_zero]
    have t1 : u * r * (d u * z * c) = 0 := by simpa only [mul_assoc] using huc (r * d u * z)
    have t2 : u * r * (u * d z * c) = 0 := by simpa only [mul_assoc] using huc (r * u * d z)
    have t5 : u * r * (c * d z * u) = 0 := by
      calc u * r * (c * d z * u) = (u * r * c) * (d z * u) := by simp only [mul_assoc]
        _ = 0 := by rw [huc r, zero_mul]
    have t6 : u * r * (c * z * d u) = 0 := by
      calc u * r * (c * z * d u) = (u * r * c) * (z * d u) := by simp only [mul_assoc]
        _ = 0 := by rw [huc r, zero_mul]
    have t3 : u * r * (u * z * d c) = (2 : ℕ) • (u * r * u * z * u) := by
      rw [hd_lie x y]
      calc u * r * (u * z * ((2 : ℕ) • u + ⁅d x, y⁆ + ⁅x, d y⁆))
          = (2 : ℕ) • (u * r * u * z * u) + (u * (r * u * z) * ⁅d x, y⁆) +
              (u * (r * u * z) * ⁅x, d y⁆) := by simp only [two_nsmul]; noncomm_ring
        _ = (2 : ℕ) • (u * r * u * z * u) := by
            rw [hmul_lie (r * u * z) (d x) y, hmul_lie (r * u * z) x (d y), add_zero, add_zero]
    have t4 : u * r * (d c * z * u) = (2 : ℕ) • (u * r * u * z * u) := by
      rw [hd_lie x y]
      calc u * r * (((2 : ℕ) • u + ⁅d x, y⁆ + ⁅x, d y⁆) * z * u)
          = (2 : ℕ) • (u * r * u * z * u) + (u * r * ⁅d x, y⁆) * z * u +
              (u * r * ⁅x, d y⁆) * z * u := by simp only [two_nsmul]; noncomm_ring
        _ = (2 : ℕ) • (u * r * u * z * u) := by
            rw [hmul_lie r (d x) y, hmul_lie r x (d y), zero_mul, zero_mul, add_zero, add_zero]
    rw [t1, t2, t3, t4, t5, t6, zero_add, zero_add, add_zero, add_zero, ← two_nsmul] at hmul
    exact nsmul_two_cancel_sp hchar
      (nsmul_two_cancel_sp hchar (by simpa only [nsmul_zero] using hmul))
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance u fun z ↦ ?_
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance (u * z * u)
    fun s ↦ ?_
  simpa only [mul_assoc] using hquad (z * u * s) z

end Papers.arxiv_2501_19078
