module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds", arXiv:2507.18635,
   https://arxiv.org/abs/2507.18635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18635.Defs
public import PaperLib.Geometry.SpherePacking.ComplexEquiangular

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Rank-One Linear Independence, Commutative Modular Gerzon Bounds, and Problem NZ

Formalization (under standard Lean axioms) of the rank-one operator linear independence
argument in `C⋆ᵐᵒᵈ(A, Fin d → A)` over any unital `C*`-algebra `A`, the resulting Gerzon
universal bounds `n ≤ d ^ 2` when `A` is commutative and nontrivial, and the modular Zauner
problem (`Problem \ref{NZ}`) and its equivalence with `Projectivization.ZaunerConjecture` at
`A = ℂ`.

## Main declarations

- `Papers.arxiv_2507_18635.rankOneOp`: the modular rank-one operator `x ↦ modInner x τ • τ`
  on `C⋆ᵐᵒᵈ(A, Fin d → A)`.
- `Papers.arxiv_2507_18635.isUnit_pred_mul_add_one`: invertibility of `m • a + 1` for
  positive `a` in a unital `C*`-algebra.
- `Papers.arxiv_2507_18635.linearIndependent_rankOneOp_ab`: left `A`-linear independence of
  `{rankOneOp (τ j)}` for modular `(a, b)`-equiangular lines over any unital `C*`-algebra `A`.
- `Papers.arxiv_2507_18635.linearIndependent_rankOneOp`: left `A`-linear independence of
  `{rankOneOp (τ j)}` for modular `a`-equiangular lines over any unital `C*`-algebra `A`.
- `Papers.arxiv_2507_18635.commutative_modularABGerzonBound`: `n ≤ d ^ 2` for modular
  `(a, b)`-equiangular lines over a nontrivial commutative unital `C*`-algebra.
- `Papers.arxiv_2507_18635.commutative_modularGerzonBound`: `n ≤ d ^ 2` for modular
  `a`-equiangular lines over a nontrivial commutative unital `C*`-algebra.
- `Papers.arxiv_2507_18635.ModularZaunerFor`: existence of `d ^ 2` modular
  `(1 / (d + 1))`-equiangular lines in `C⋆ᵐᵒᵈ(A, Fin d → A)` (`Problem \ref{NZ}`).
- `Papers.arxiv_2507_18635.modularZaunerFor_complex_iff_zaunerConjectureFor` and
  `Papers.arxiv_2507_18635.modularZauner_complex_iff_zaunerConjecture`: equivalence with
  `Projectivization.ZaunerConjectureFor` and `Projectivization.ZaunerConjecture` over `ℂ`.

## Source correspondence

From `MODEQU.tex` (`arXiv:2507.18635`):

- `MODEQU.tex:265-267`: `rankOneOp`.
- `MODEQU.tex:268-298`: `isUnit_pred_mul_add_one`, `linearIndependent_rankOneOp`, and the
  `(a, b)`-generalization `linearIndependent_rankOneOp_ab`.
- `MODEQU.tex:257-262`: `commutative_modularGerzonBound` (positive commutative
  specialization).
- `MODEQU.tex:320-325`: `commutative_modularABGerzonBound` (positive commutative specialization).
- `MODEQU.tex:327-330`: `ModularZaunerFor`,
  `modularZaunerFor_complex_iff_zaunerConjectureFor`,
  `modularZauner_complex_iff_zaunerConjecture`.

## Formalization Notes

The general noncommutative Modular Gerzon Universal Bound and its `(a, b)`-variant fail for
noncommutative unital `C*`-algebras with invariant basis number (see
`Papers/arxiv_2507_18635/ModularGerzonRefutation.lean` and `README.md#formalization-notes`).
The linear independence step holds over any unital `C*`-algebra (using right multiplication by
`(b ^ 2 - a)⁻¹`), and yields `n ≤ d ^ 2` for commutative nontrivial unital `C*`-algebras.
-/

public section

open scoped WithCStarModule

namespace Papers.arxiv_2507_18635

section RankOneLinear

/-- The modular rank-one operator `x ↦ modInner x τ • τ` on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
noncomputable def rankOneOp {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d : ℕ} (τ : C⋆ᵐᵒᵈ(A, Fin d → A)) (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    C⋆ᵐᵒᵈ(A, Fin d → A) :=
  modInner x τ • τ

theorem rankOneOp_def {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d : ℕ} (τ : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    rankOneOp τ = fun x ↦ modInner x τ • τ := by
  rfl

@[simp]
theorem rankOneOp_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d : ℕ} (τ x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    rankOneOp τ x = modInner x τ • τ := by
  rfl

/-- In a unital `C*`-algebra, `m • a + 1` is invertible whenever `0 ≤ a`. -/
theorem isUnit_pred_mul_add_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (m : ℕ) : IsUnit (m • a + 1) := by
  have h_le : (1 : A) ≤ m • a + 1 := le_add_of_nonneg_left (nsmul_nonneg ha m)
  exact CStarAlgebra.isUnit_of_le (1 : A) h_le isStrictlyPositive_one

/-- For modular `(a, b)`-equiangular lines over any unital `C*`-algebra `A`, the rank-one
operators `rankOneOp (τ j)` are left `A`-linearly independent whenever `b ^ 2 - a` and
`(n - 1 : ℕ) • a + b ^ 2` are invertible. -/
theorem linearIndependent_rankOneOp_ab {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) (hba : IsUnit (b ^ 2 - a))
    (hnab : IsUnit ((n - 1 : ℕ) • a + b ^ 2)) (c : Fin n → A)
    (hc : ∀ x, ∑ j : Fin n, c j • rankOneOp (τ j) x = 0) : ∀ j, c j = 0 := by
  have h_inner_term (k j : Fin n) :
      modInner (τ k) (τ j) * modInner (τ j) (τ k) =
        a + if j = k then b ^ 2 - a else 0 := by
    by_cases hjk : j = k
    · subst hjk
      simp [h.inner_self, sq]
    · simp [hjk, h.inner_mul_swap_of_ne (Ne.symm hjk)]
  have h_eval (d' : Fin n → A) (k : Fin n) :
      modInner (∑ j : Fin n, d' j • rankOneOp (τ j) (τ k)) (τ k) =
        ∑ j : Fin n, d' j * (modInner (τ k) (τ j) * modInner (τ j) (τ k)) := by
    simp [rankOneOp_apply]
  let c₀ : A := -(∑ j : Fin n, c j * a) * (hba.unit⁻¹ : Aˣ)
  have hc_eq (k : Fin n) : c k = c₀ := by
    have hk0 : modInner (∑ j : Fin n, c j • rankOneOp (τ j) (τ k)) (τ k) = 0 := by
      rw [hc (τ k), modInner_zero_left]
    rw [h_eval c k] at hk0
    have hk_sum :
        ∑ j : Fin n, c j * (modInner (τ k) (τ j) * modInner (τ j) (τ k)) =
          (∑ j : Fin n, c j * a) + c k * (b ^ 2 - a) := by
      calc
        ∑ j : Fin n, c j * (modInner (τ k) (τ j) * modInner (τ j) (τ k))
          = ∑ j : Fin n, (c j * a + if j = k then c j * (b ^ 2 - a) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [h_inner_term k j, mul_add]
            split_ifs <;> simp
        _ = (∑ j : Fin n, c j * a) + c k * (b ^ 2 - a) := by
            rw [Finset.sum_add_distrib]
            simp
    rw [hk_sum] at hk0
    have hk_mul : c k * (hba.unit : A) = -(∑ j : Fin n, c j * a) := by
      rw [hba.unit_spec]
      exact eq_neg_of_add_eq_zero_right hk0
    calc
      c k = c k * ((hba.unit : A) * (hba.unit⁻¹ : Aˣ)) := by simp
      _ = (c k * (hba.unit : A)) * (hba.unit⁻¹ : Aˣ) := (mul_assoc _ _ _).symm
      _ = c₀ := by rw [hk_mul]
  intro j₀
  have hj₀ : modInner (∑ j : Fin n, c j • rankOneOp (τ j) (τ j₀)) (τ j₀) = 0 := by
    rw [hc (τ j₀), modInner_zero_left]
  rw [h_eval c j₀] at hj₀
  have hc₀_mul : c₀ * ((n - 1 : ℕ) • a + b ^ 2) = 0 := by
    have h_const :
        ∑ j : Fin n, c j * (modInner (τ j₀) (τ j) * modInner (τ j) (τ j₀)) =
          c₀ * ∑ j : Fin n, modInner (τ j₀) (τ j) * modInner (τ j) (τ j₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc_eq j]
    have h_sum_inner :
        ∑ j : Fin n, modInner (τ j₀) (τ j) * modInner (τ j) (τ j₀) =
          (n - 1 : ℕ) • a + b ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have h_diag : modInner (τ j₀) (τ j₀) * modInner (τ j₀) (τ j₀) = b ^ 2 := by
        rw [h.inner_self j₀, sq]
      have h_off :
          ∑ j ∈ Finset.univ.erase j₀,
              modInner (τ j₀) (τ j) * modInner (τ j) (τ j₀) =
            (n - 1 : ℕ) • a := by
        have h_eq :
            ∑ j ∈ Finset.univ.erase j₀,
                modInner (τ j₀) (τ j) * modInner (τ j) (τ j₀) =
              ∑ _ ∈ Finset.univ.erase j₀, a := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact h.inner_mul_swap_of_ne (Finset.ne_of_mem_erase hj).symm
        rw [h_eq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
          Finset.card_univ, Fintype.card_fin]
      rw [h_diag, h_off, add_comm]
    rw [h_const, h_sum_inner] at hj₀
    exact hj₀
  have hc₀_zero : c₀ = 0 := by
    calc
      c₀ = c₀ * ((hnab.unit : A) * (hnab.unit⁻¹ : Aˣ)) := by simp
      _ = (c₀ * (hnab.unit : A)) * (hnab.unit⁻¹ : Aˣ) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hnab.unit_spec, hc₀_mul, zero_mul]
  rw [hc_eq j₀, hc₀_zero]

/-- For modular `a`-equiangular lines over any unital `C*`-algebra `A`, the rank-one operators
`rankOneOp (τ j)` are left `A`-linearly independent whenever `1 - a` is invertible. -/
theorem linearIndependent_rankOneOp {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) (ha : IsUnit (1 - a)) (c : Fin n → A)
    (hc : ∀ x, ∑ j : Fin n, c j • rankOneOp (τ j) x = 0) : ∀ j, c j = 0 := by
  have hba : IsUnit ((1 : A) ^ 2 - a) := by simpa using ha
  have hnab : IsUnit ((n - 1 : ℕ) • a + (1 : A) ^ 2) := by
    simpa using isUnit_pred_mul_add_one h.nonneg (n - 1)
  exact linearIndependent_rankOneOp_ab h.isModularABEquiangular hba hnab c hc

end RankOneLinear

section CommutativeGerzon

/-- Positive commutative specialization of the modular `(a, b)` Gerzon universal bound:
over a nontrivial commutative unital `C*`-algebra, if `b ^ 2 - a` and `(n - 1 : ℕ) • a + b ^ 2`
are invertible, then `n ≤ d ^ 2`. -/
theorem commutative_modularABGerzonBound {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) (hba : IsUnit (b ^ 2 - a))
    (hnab : IsUnit ((n - 1 : ℕ) • a + b ^ 2)) : n ≤ d ^ 2 := by
  let L : (Fin n → A) →ₗ[A] (Fin d × Fin d → A) :=
    { toFun := fun c p ↦ ∑ j : Fin n, c j * (star (τ j p.1) * τ j p.2)
      map_add' := fun c₁ c₂ ↦ by
        ext p
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun α c ↦ by
        ext p
        simp [Finset.mul_sum, mul_assoc] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hcL
    have hc_op : ∀ x, ∑ j : Fin n, c j • rankOneOp (τ j) x = 0 := by
      intro x
      ext s
      have hsum_apply (f : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) :
          (∑ j : Fin n, f j) s = ∑ j : Fin n, f j s := by
        calc
          (∑ j : Fin n, f j) s
            = (WithCStarModule.addEquiv A (Fin d → A) (∑ j : Fin n, f j)) s := rfl
          _ = (∑ j : Fin n, WithCStarModule.addEquiv A (Fin d → A) (f j)) s := by
              rw [map_sum]
          _ = ∑ j : Fin n, f j s := Finset.sum_apply s Finset.univ _
      rw [hsum_apply, WithCStarModule.zero_apply]
      calc
        ∑ j : Fin n, (c j • rankOneOp (τ j) x) s
          = ∑ j : Fin n, c j * ((∑ r : Fin d, x r * star (τ j r)) * τ j s) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [WithCStarModule.smul_apply, smul_eq_mul, rankOneOp_apply,
              WithCStarModule.smul_apply, smul_eq_mul, modInner_apply]
        _ = ∑ j : Fin n, ∑ r : Fin d, x r * (c j * (star (τ j r) * τ j s)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
        _ = ∑ r : Fin d, x r * L c (r, s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.mul_sum]
            rfl
        _ = 0 := by simp [hcL]
    funext j
    exact linearIndependent_rankOneOp_ab h hba hnab c hc_op j
  have hcard := card_le_of_injective A L hL_inj
  simpa [Fintype.card_prod, sq] using hcard

/-- Positive commutative specialization of the modular Gerzon universal bound:
over a nontrivial commutative unital `C*`-algebra, if `1 - a` is invertible, then
`n ≤ d ^ 2`. -/
theorem commutative_modularGerzonBound {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) (ha : IsUnit (1 - a)) : n ≤ d ^ 2 := by
  have hba : IsUnit ((1 : A) ^ 2 - a) := by simpa using ha
  have hnab : IsUnit ((n - 1 : ℕ) • a + (1 : A) ^ 2) := by
    simpa using isUnit_pred_mul_add_one h.nonneg (n - 1)
  exact commutative_modularABGerzonBound h.isModularABEquiangular hba hnab

end CommutativeGerzon

section ModularZauner

open scoped ComplexOrder InnerProductSpace

/-- Modular Zauner existence property in dimension `d` over a unital `C*`-algebra `A`:
existence of `d ^ 2` modular `1 / (d + 1)`-equiangular lines in `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
def ModularZaunerFor (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d : ℕ) : Prop :=
  ∃ τ : Fin (d ^ 2) → C⋆ᵐᵒᵈ(A, Fin d → A),
    IsModularEquiangular τ ((1 / ((d : ℝ) + 1) : ℝ) • (1 : A))

theorem modularZaunerFor_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d : ℕ) :
    ModularZaunerFor A d =
      ∃ τ : Fin (d ^ 2) → C⋆ᵐᵒᵈ(A, Fin d → A),
        IsModularEquiangular τ ((1 / ((d : ℝ) + 1) : ℝ) • (1 : A)) := by
  rfl

@[simp]
theorem modularZaunerFor_iff {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {d : ℕ} :
    ModularZaunerFor A d ↔
      ∃ τ : Fin (d ^ 2) → C⋆ᵐᵒᵈ(A, Fin d → A),
        IsModularEquiangular τ ((1 / ((d : ℝ) + 1) : ℝ) • (1 : A)) := by
  rfl

private lemma euclideanSpace_norm_sq_eq_modInner {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) =
      modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ x i)
        ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ x i) := by
  rw [modInner_apply, EuclideanSpace.norm_sq_eq]
  simp only [WithCStarModule.equiv_symm_pi_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private lemma euclideanSpace_inner_mul_swap_eq_modInner {d : ℕ}
    (x y : EuclideanSpace ℂ (Fin d)) :
    ((‖⟪x, y⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ x i)
          ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ y i) *
        modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ y i)
          ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ x i) := by
  have hinner (a b : EuclideanSpace ℂ (Fin d)) :
      modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ a i)
        ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ b i) = ⟪b, a⟫_ℂ := by
    rw [modInner_apply, PiLp.inner_apply]
    simp only [WithCStarModule.equiv_symm_pi_apply, RCLike.inner_apply, Complex.star_def]
  rw [hinner x y, hinner y x]
  conv_rhs => rw [← inner_conj_symm y x, mul_comm, Complex.mul_conj, ← Complex.sq_norm]

/-- When `A = ℂ`, `ModularZaunerFor ℂ d` is equivalent to
`Projectivization.ZaunerConjectureFor d`. -/
theorem modularZaunerFor_complex_iff_zaunerConjectureFor (d : ℕ) :
    ModularZaunerFor ℂ d ↔ Projectivization.ZaunerConjectureFor d := by
  rw [modularZaunerFor_iff, Projectivization.zaunerConjectureFor_iff_exists_unitVectors]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun j ↦ WithLp.toLp 2 (fun i ↦ τ j i),
      (Projectivization.isComplexEquiangularConfiguration_iff _ _ _ _).mpr ⟨fun j ↦ ?_,
        fun j k hjk ↦ ?_⟩⟩
    · have hτj : ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i) = τ j := by
        ext i
        simp [WithCStarModule.equiv_symm_pi_apply]
      have hnorm_sq : ((‖WithLp.toLp 2 (fun i ↦ τ j i)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        calc
          ((‖WithLp.toLp 2 (fun i ↦ τ j i)‖ ^ 2 : ℝ) : ℂ)
            = modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i)
                ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i) :=
              euclideanSpace_norm_sq_eq_modInner _
          _ = modInner (τ j) (τ j) := by rw [hτj]
          _ = 1 := hτ.inner_self j
      have hre := congrArg Complex.re hnorm_sq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ τ j i))]
    · have hτj : ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i) = τ j := by
        ext i
        simp [WithCStarModule.equiv_symm_pi_apply]
      have hτk : ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ k i) = τ k := by
        ext i
        simp [WithCStarModule.equiv_symm_pi_apply]
      have hswap :
          ((‖⟪WithLp.toLp 2 (fun i ↦ τ j i), WithLp.toLp 2 (fun i ↦ τ k i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
            ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) := by
        calc
          ((‖⟪WithLp.toLp 2 (fun i ↦ τ j i), WithLp.toLp 2 (fun i ↦ τ k i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
            = modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i)
                  ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ k i) *
                modInner ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ k i)
                  ((WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ τ j i) :=
              euclideanSpace_inner_mul_swap_eq_modInner _ _
          _ = modInner (τ j) (τ k) * modInner (τ k) (τ j) := by rw [hτj, hτk]
          _ = ((1 / ((d : ℝ) + 1) : ℝ) : ℂ) := by
              simpa [Complex.real_smul] using hτ.inner_mul_swap_of_ne hjk
      exact Complex.ofReal_injective hswap
  · rintro ⟨x, hx⟩
    let τ : Fin (d ^ 2) → C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ) := fun j ↦
      (WithCStarModule.equiv ℂ (Fin d → ℂ)).symm fun i ↦ x j i
    refine ⟨τ, (isModularEquiangular_iff).mpr ⟨?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · rw [Complex.real_smul, mul_one, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im]
      exact ⟨by positivity, rfl⟩
    · rw [← euclideanSpace_norm_sq_eq_modInner (x j), hx.norm_eq_one j, one_pow]
      simp
    · rw [← euclideanSpace_inner_mul_swap_eq_modInner (x j) (x k),
        hx.norm_inner_sq_eq_of_ne hjk, Complex.real_smul, mul_one]

/-- Over `A = ℂ`, `∀ d ≥ 1, ModularZaunerFor ℂ d` is equivalent to Zauner's conjecture. -/
theorem modularZauner_complex_iff_zaunerConjecture :
    (∀ d : ℕ, 1 ≤ d → ModularZaunerFor ℂ d) ↔ Projectivization.ZaunerConjecture := by
  rw [Projectivization.zaunerConjecture_iff]
  exact forall₂_congr fun d _ ↦ modularZaunerFor_complex_iff_zaunerConjectureFor d

end ModularZauner

end Papers.arxiv_2507_18635
