module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian,
   "Codes over Finite Ring $\mathbb{Z}_k$, MacWilliams Identity and Theta Function",
   arXiv:2504.12604 (v1), https://arxiv.org/abs/2504.12604v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12604.Defs
public import Papers.arxiv_2504_12604.GenusG
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Polynomial Complete and Symmetrized Weight Enumerator MacWilliams Identities

Formalization of the polynomial complete weight enumerator MacWilliams identity over
$\mathbb{Z}_k$ (Section I, `main.tex:84`, obtained as the genus $g = 1$ specialization of
Theorem 3) and Corollary 2 (`main.tex:561-602`), establishing the symmetrized weight enumerator
MacWilliams identities for both odd and even positive moduli $k$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_12604.completeWeightEnum_macWilliams_poly`,
  `Papers.arxiv_2504_12604.completeWeightEnum_macWilliams_poly_psiChar`: Polynomial complete
  weight enumerator MacWilliams identity over $\mathbb{Z}_k$ for arbitrary complex indeterminates.
- `Papers.arxiv_2504_12604.oddSymmLift`, `Papers.arxiv_2504_12604.evenSymmLift`: Symmetric
  extensions of reduced weight vectors on $\mathbb{Z}_k$ for odd and even $k$.
- `Papers.arxiv_2504_12604.symmWeightEnumOdd_eq_completeWeightEnum_oddSymmLift`,
  `Papers.arxiv_2504_12604.symmWeightEnumEven_eq_completeWeightEnum_evenSymmLift`: Reduction of
  symmetrized weight enumerators to complete weight enumerators evaluated at symmetric vectors.
- `Papers.arxiv_2504_12604.corollary2_symmWeightEnumOdd_macWilliams`,
  `Papers.arxiv_2504_12604.corollary2_symmWeightEnumOdd_cosetTheta`: Symmetrized weight
  enumerator MacWilliams identity for odd $k$ (Section III, Corollary 2).
- `Papers.arxiv_2504_12604.corollary2_symmWeightEnumEven_macWilliams`,
  `Papers.arxiv_2504_12604.corollary2_symmWeightEnumEven_cosetTheta`: Symmetrized weight
  enumerator MacWilliams identity for even $k$ (Section III, Corollary 2).

## Source correspondence

- `arXiv:2504.12604v1`, Section I (`main.tex:84`) & Section III (`main.tex:582`):
  `completeWeightEnum_macWilliams_poly`, `completeWeightEnum_macWilliams_poly_psiChar`.
- `arXiv:2504.12604v1`, Section III, Corollary 2 (`main.tex:561-602`):
  `oddSymmLift`, `evenSymmLift`, `symmWeightEnumOdd_eq_completeWeightEnum_oddSymmLift`,
  `symmWeightEnumEven_eq_completeWeightEnum_evenSymmLift`,
  `corollary2_oddSymmLift_macWilliams`, `corollary2_oddSymmLift_cosetTheta`,
  `corollary2_evenSymmLift_macWilliams`, `corollary2_evenSymmLift_cosetTheta`,
  `corollary2_symmWeightEnumOdd_macWilliams`, `corollary2_symmWeightEnumOdd_cosetTheta`,
  `corollary2_symmWeightEnumEven_macWilliams`, `corollary2_symmWeightEnumEven_cosetTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_12604

open scoped BigOperators Matrix UpperHalfPlane

section SymmetrizedWeightEnumerators

private theorem completeWeightEnumGenusG_one_eq {k n : ℕ} [NeZero k]
    (D : TauCeti.LinearCode (ZMod k) (Fin n)) (X : ZMod k → ℂ) :
    completeWeightEnumGenusG (g := 1) D (fun a : Fin 1 → ZMod k ↦ X (a 0)) =
      completeWeightEnum D X := by
  let sD := (Set.toFinite (D : Set (Fin n → ZMod k))).toFinset
  let eSymb : ZMod k ≃ (Fin 1 → ZMod k) := (Equiv.funUnique (Fin 1) (ZMod k)).symm
  let eCode : sD ≃ Fintype.piFinset (fun _ : Fin 1 ↦ sD) :=
    Equiv.ofBijective
      (fun c ↦ ⟨fun _ ↦ c.1, Fintype.mem_piFinset.mpr fun _ ↦ c.2⟩)
      ⟨fun c₁ c₂ h ↦ Subtype.ext (congrFun (congrArg Subtype.val h) 0),
       fun ⟨c, hc⟩ ↦ ⟨⟨c 0, Fintype.mem_piFinset.mp hc 0⟩,
         Subtype.ext (funext fun r ↦ by rw [Subsingleton.elim r 0])⟩⟩
  rw [completeWeightEnumGenusG_def, completeWeightEnum_def, ← Finset.sum_coe_sort sD,
    ← Finset.sum_coe_sort (Fintype.piFinset (fun _ : Fin 1 ↦ sD)), ← eCode.sum_comp]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← eSymb.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hw : genusGWeight (eSymb j) (fun _ : Fin 1 ↦ c.1) = symbolWeight j c.1 := by
    rw [genusGWeight_def, symbolWeight_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eSymb, Equiv.funUnique_symm_apply]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  change X (eSymb j 0) ^ genusGWeight (eSymb j) (fun _ : Fin 1 ↦ c.1) = X j ^ symbolWeight j c.1
  rw [hw]
  rfl

/-- **Polynomial complete weight enumerator MacWilliams identity** (`main.tex:84, 582`),
obtained as the genus `g = 1` specialization of Theorem 3
(`theorem3_completeWeightEnumGenusG_macWilliams`). -/
theorem completeWeightEnum_macWilliams_poly {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : ZMod k → ℂ) :
    completeWeightEnum (dualCode C) X =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (fun m ↦
          ∑ j : ZMod k,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * j.val : ℕ) : ℂ) / (k : ℂ)) *
              X j) := by
  let eSymb : ZMod k ≃ (Fin 1 → ZMod k) := (Equiv.funUnique (Fin 1) (ZMod k)).symm
  let z : (Fin 1 → ZMod k) → ℂ := fun a ↦ X (a 0)
  let Y : ZMod k → ℂ := fun m ↦ ((macWilliamsMatrixGenusG k 1).mulVec z) (eSymb m)
  have hY_eq :
      (fun a : Fin 1 → ZMod k ↦ Y (a 0)) = (macWilliamsMatrixGenusG k 1).mulVec z := by
    ext a
    dsimp only [Y, eSymb]
    congr 1
    ext r
    simp [Subsingleton.elim r 0]
  have h3 := theorem3_completeWeightEnumGenusG_macWilliams C z
  rw [completeWeightEnumGenusG_one_eq (dualCode C) X, pow_one, matrixAct_apply, ← hY_eq,
    completeWeightEnumGenusG_one_eq C Y] at h3
  rw [h3]
  congr 2
  ext m
  dsimp only [Y]
  rw [Matrix.mulVec, dotProduct, ← eSymb.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [macWilliamsMatrixGenusG_eq_psiChar]
  have hdot : eSymb m ⬝ᵥ eSymb j = m * j := by
    simp [dotProduct, eSymb]
  rw [hdot, ← psiChar_apply_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rfl

/-- Polynomial complete weight enumerator MacWilliams identity expressed via `psiChar`. -/
theorem completeWeightEnum_macWilliams_poly_psiChar {k n : ℕ} [NeZero k]
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (X : ZMod k → ℂ) :
    completeWeightEnum (dualCode C) X =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (fun m ↦ ∑ j : ZMod k, psiChar k (m * j) * X j) := by
  rw [completeWeightEnum_macWilliams_poly]
  congr 2
  ext m
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← psiChar_apply_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem cexp_add_cexp_sub_eq_two_cos {k : ℕ} [NeZero k] (m : ZMod k) {a : ℕ} (ha : a ≤ k) :
    Complex.exp (2 * Real.pi * Complex.I * ((m.val * a : ℕ) : ℂ) / (k : ℂ)) +
      Complex.exp (2 * Real.pi * Complex.I * ((m.val * (k - a) : ℕ) : ℂ) / (k : ℂ)) =
      2 * (Real.cos (2 * (m.val : ℝ) * (a : ℝ) * Real.pi / (k : ℝ)) : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hcast : ((k - a : ℕ) : ℂ) = (k : ℂ) - (a : ℂ) := Nat.cast_sub ha
  have hneg_exp :
      Complex.exp (2 * Real.pi * Complex.I * ((m.val * (k - a) : ℕ) : ℂ) / (k : ℂ)) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((m.val * a : ℕ) : ℂ) / (k : ℂ))) := by
    have hexp_eq :
        2 * Real.pi * Complex.I * ((m.val * (k - a) : ℕ) : ℂ) / (k : ℂ) =
          -(2 * Real.pi * Complex.I * ((m.val * a : ℕ) : ℂ) / (k : ℂ)) +
            ((m.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hcast]
      field_simp
      ring
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let θ : ℝ := 2 * (m.val : ℝ) * (a : ℝ) * Real.pi / (k : ℝ)
  have harg :
      2 * Real.pi * Complex.I * ((m.val * a : ℕ) : ℂ) / (k : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp only [θ]
    push_cast
    ring
  rw [hneg_exp, harg, Complex.ofReal_cos, Complex.cos, neg_mul]
  ring

private theorem cos_sub_sub_pi {k : ℕ} [NeZero k] (a b : ℕ) :
    Real.cos (2 * ((k : ℝ) - (a : ℝ)) * (b : ℝ) * Real.pi / (k : ℝ)) =
      Real.cos (2 * (a : ℝ) * (b : ℝ) * Real.pi / (k : ℝ)) := by
  have hk0R : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  let θ : ℝ := 2 * (a : ℝ) * (b : ℝ) * Real.pi / (k : ℝ)
  have hangle :
      2 * ((k : ℝ) - (a : ℝ)) * (b : ℝ) * Real.pi / (k : ℝ) = -θ + (b : ℝ) * (2 * Real.pi) := by
    dsimp only [θ]
    field_simp
    ring
  rw [hangle, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private theorem zmod_prod_odd {k : ℕ} [NeZero k] (hk : Odd k) {R : Type*} [CommMonoid R]
    (f : ZMod k → R) :
    ∏ s : ZMod k, f s =
      f 0 *
        ∏ j : Fin ((k - 1) / 2),
          (f ((j.1 + 1 : ℕ) : ZMod k) * f ((k - (j.1 + 1) : ℕ) : ZMod k)) := by
  have hk_eq : k = 2 * ((k - 1) / 2) + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  let s₀ : Finset (ZMod k) := {(0 : ZMod k)}
  let s₁ : Finset (ZMod k) :=
    Finset.univ.image (fun j : Fin ((k - 1) / 2) ↦ ((j.1 + 1 : ℕ) : ZMod k))
  let s₂ : Finset (ZMod k) :=
    Finset.univ.image (fun j : Fin ((k - 1) / 2) ↦ ((k - (j.1 + 1) : ℕ) : ZMod k))
  have hinj₁ : Function.Injective (fun j : Fin ((k - 1) / 2) ↦ ((j.1 + 1 : ℕ) : ZMod k)) := by
    intro j₁ j₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hinj₂ :
      Function.Injective (fun j : Fin ((k - 1) / 2) ↦ ((k - (j.1 + 1) : ℕ) : ZMod k)) := by
    intro j₁ j₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hdisj₀₁ : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_singleton] at hx₀
    rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₀
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hdisj₀₂ : Disjoint s₀ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₂
    rw [Finset.mem_singleton] at hx₀
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₀
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hdisj₁₂ : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, h⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have huniv : s₀ ∪ (s₁ ∪ s₂) = (Finset.univ : Finset (ZMod k)) := by
    have hc₀ : s₀.card = 1 := Finset.card_singleton _
    have hc₁ : s₁.card = (k - 1) / 2 := by
      rw [Finset.card_image_of_injective _ hinj₁, Finset.card_fin]
    have hc₂ : s₂.card = (k - 1) / 2 := by
      rw [Finset.card_image_of_injective _ hinj₂, Finset.card_fin]
    have hcard : (s₀ ∪ (s₁ ∪ s₂)).card = Fintype.card (ZMod k) := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj₀₁, hdisj₀₂⟩),
        Finset.card_union_of_disjoint hdisj₁₂, hc₀, hc₁, hc₂, ZMod.card k]
      omega
    exact Finset.eq_univ_of_card (s₀ ∪ (s₁ ∪ s₂)) hcard
  rw [← huniv, Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hdisj₀₁, hdisj₀₂⟩),
    Finset.prod_union hdisj₁₂, Finset.prod_singleton,
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj₁ h),
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj₂ h), ← Finset.prod_mul_distrib]

private theorem zmod_prod_even {k : ℕ} [NeZero k] (hk : Even k) {R : Type*} [CommMonoid R]
    (f : ZMod k → R) :
    ∏ s : ZMod k, f s =
      f 0 *
        (∏ j : Fin ((k - 2) / 2),
          (f ((j.1 + 1 : ℕ) : ZMod k) * f ((k - (j.1 + 1) : ℕ) : ZMod k))) *
        f ((k / 2 : ℕ) : ZMod k) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hk_eq : k = 2 * (k / 2) := by
    obtain ⟨m, rfl⟩ := hk
    omega
  let s₀ : Finset (ZMod k) := {(0 : ZMod k)}
  let s₁ : Finset (ZMod k) :=
    Finset.univ.image (fun j : Fin ((k - 2) / 2) ↦ ((j.1 + 1 : ℕ) : ZMod k))
  let s₂ : Finset (ZMod k) :=
    Finset.univ.image (fun j : Fin ((k - 2) / 2) ↦ ((k - (j.1 + 1) : ℕ) : ZMod k))
  let s₃ : Finset (ZMod k) := {((k / 2 : ℕ) : ZMod k)}
  have hinj₁ : Function.Injective (fun j : Fin ((k - 2) / 2) ↦ ((j.1 + 1 : ℕ) : ZMod k)) := by
    intro j₁ j₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hinj₂ :
      Function.Injective (fun j : Fin ((k - 2) / 2) ↦ ((k - (j.1 + 1) : ℕ) : ZMod k)) := by
    intro j₁ j₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    exact Fin.ext (by omega)
  have hdisj₀₁ : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_singleton] at hx₀
    rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₀
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hdisj₀₂ : Disjoint s₀ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₂
    rw [Finset.mem_singleton] at hx₀
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₀
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
    omega
  have hdisj₀₃ : Disjoint s₀ s₃ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₃
    rw [Finset.mem_singleton] at hx₀ hx₃
    subst hx₀
    have hv := congrArg ZMod.val hx₃
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hdisj₁₂ : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, h⟩
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hdisj₁₃ : Disjoint s₁ s₃ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₃
    rw [Finset.mem_singleton] at hx₃
    rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₃
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hdisj₂₃ : Disjoint s₂ s₃ := by
    rw [Finset.disjoint_left]
    intro x hx₂ hx₃
    rw [Finset.mem_singleton] at hx₃
    rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩
    have hv := congrArg ZMod.val hx₃
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have huniv : (s₀ ∪ s₁) ∪ (s₂ ∪ s₃) = (Finset.univ : Finset (ZMod k)) := by
    have hc₀ : s₀.card = 1 := Finset.card_singleton _
    have hc₁ : s₁.card = (k - 2) / 2 := by
      rw [Finset.card_image_of_injective _ hinj₁, Finset.card_fin]
    have hc₂ : s₂.card = (k - 2) / 2 := by
      rw [Finset.card_image_of_injective _ hinj₂, Finset.card_fin]
    have hc₃ : s₃.card = 1 := Finset.card_singleton _
    have hcard : ((s₀ ∪ s₁) ∪ (s₂ ∪ s₃)).card = Fintype.card (ZMod k) := by
      rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_right.mpr ⟨hdisj₀₂, hdisj₀₃⟩,
                Finset.disjoint_union_right.mpr ⟨hdisj₁₂, hdisj₁₃⟩⟩),
        Finset.card_union_of_disjoint hdisj₀₁, Finset.card_union_of_disjoint hdisj₂₃,
        hc₀, hc₁, hc₂, hc₃, ZMod.card k]
      omega
    exact Finset.eq_univ_of_card ((s₀ ∪ s₁) ∪ (s₂ ∪ s₃)) hcard
  rw [← huniv,
    Finset.prod_union
      (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj₀₂, hdisj₀₃⟩,
          Finset.disjoint_union_right.mpr ⟨hdisj₁₂, hdisj₁₃⟩⟩),
    Finset.prod_union hdisj₀₁, Finset.prod_union hdisj₂₃,
    Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj₁ h),
    Finset.prod_image (fun j₁ _ j₂ _ h ↦ hinj₂ h)]
  have hassoc :
      (f 0 * ∏ x : Fin ((k - 2) / 2), f ((x.1 + 1 : ℕ) : ZMod k)) *
          ((∏ x : Fin ((k - 2) / 2), f ((k - (x.1 + 1) : ℕ) : ZMod k)) *
            f ((k / 2 : ℕ) : ZMod k)) =
        f 0 *
          ((∏ x : Fin ((k - 2) / 2), f ((x.1 + 1 : ℕ) : ZMod k)) *
            ∏ x : Fin ((k - 2) / 2), f ((k - (x.1 + 1) : ℕ) : ZMod k)) *
          f ((k / 2 : ℕ) : ZMod k) := by
    simp only [mul_assoc]
  rw [hassoc, ← Finset.prod_mul_distrib]

private theorem zmod_sum_odd {k : ℕ} [NeZero k] (hk : Odd k) (f : ZMod k → ℂ) :
    ∑ s : ZMod k, f s =
      f 0 +
        ∑ j : Fin ((k - 1) / 2),
          (f ((j.1 + 1 : ℕ) : ZMod k) + f ((k - (j.1 + 1) : ℕ) : ZMod k)) := by
  have h := zmod_prod_odd hk (R := Multiplicative ℂ) (fun s ↦ Multiplicative.ofAdd (f s))
  simpa using congrArg Multiplicative.toAdd h

private theorem zmod_sum_even {k : ℕ} [NeZero k] (hk : Even k) (f : ZMod k → ℂ) :
    ∑ s : ZMod k, f s =
      f 0 +
        (∑ j : Fin ((k - 2) / 2),
          (f ((j.1 + 1 : ℕ) : ZMod k) + f ((k - (j.1 + 1) : ℕ) : ZMod k))) +
        f ((k / 2 : ℕ) : ZMod k) := by
  have h := zmod_prod_even hk (R := Multiplicative ℂ) (fun s ↦ Multiplicative.ofAdd (f s))
  simpa using congrArg Multiplicative.toAdd h

/-- Symmetric extension of a reduced odd-modulus weight vector `A : Fin ((k - 1) / 2 + 1) → R`
to `ZMod k` via `s ↦ A (min s.val (k - s.val))`. -/
def oddSymmLift (k : ℕ) {R : Type*}
    (A : Fin ((k - 1) / 2 + 1) → R) (s : ZMod k) : R :=
  if h : s.val ≤ (k - 1) / 2 then
    A ⟨s.val, Nat.lt_succ_of_le h⟩
  else
    A ⟨(k - s.val) % ((k - 1) / 2 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Symmetric extension of a reduced even-modulus weight vector `A : Fin (k / 2 + 1) → R`
to `ZMod k` via `s ↦ A (min s.val (k - s.val))`. -/
def evenSymmLift (k : ℕ) [NeZero k] {R : Type*}
    (A : Fin (k / 2 + 1) → R) (s : ZMod k) : R :=
  if h : s.val ≤ k / 2 then
    A ⟨s.val, Nat.lt_succ_of_le h⟩
  else
    A ⟨k - s.val, by have := NeZero.ne k; have := ZMod.val_lt s; omega⟩

/-- **Corollary 2 (Odd `k`)** (`main.tex:563`): Symmetrized weight enumerator MacWilliams
identity for odd modulus `k` expressed via `oddSymmLift`. -/
theorem corollary2_oddSymmLift_macWilliams {k n : ℕ} [NeZero k] (hk : Odd k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (A : Fin ((k - 1) / 2 + 1) → ℂ) :
    completeWeightEnum (dualCode C) (oddSymmLift k A) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (oddSymmLift k (fun r : Fin ((k - 1) / 2 + 1) ↦
          A ⟨0, Nat.succ_pos _⟩ +
            ∑ j : Fin ((k - 1) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
  have hk_eq : k = 2 * ((k - 1) / 2) + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  rw [completeWeightEnum_macWilliams_poly C (oddSymmLift k A)]
  let B : ZMod k → ℂ := fun m ↦
    A ⟨0, Nat.succ_pos _⟩ +
      ∑ j : Fin ((k - 1) / 2),
        2 * (Real.cos (2 * (m.val : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
          A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have hsum_eq :
      (fun m : ZMod k ↦
          ∑ s : ZMod k,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * s.val : ℕ) : ℂ) / (k : ℂ)) *
              oddSymmLift k A s) = B := by
    ext m
    rw [zmod_sum_odd hk]
    have h0_lift : oddSymmLift k A (0 : ZMod k) = A ⟨0, Nat.succ_pos _⟩ := by
      dsimp only [oddSymmLift]
      rw [dite_eq_left (by simp)]
      simp
    rw [h0_lift]
    simp only [ZMod.val_zero, mul_zero, CharP.cast_eq_zero, zero_div, Complex.exp_zero, one_mul]
    dsimp only [B]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1_lift :
        oddSymmLift k A ((j.1 + 1 : ℕ) : ZMod k) = A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
      dsimp only [oddSymmLift]
      rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
      have hval1 : ((j.1 + 1 : ℕ) : ZMod k).val = j.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      exact congrArg A (Fin.ext (by dsimp only; omega))
    have h2_lift :
        oddSymmLift k A ((k - (j.1 + 1) : ℕ) : ZMod k) = A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
      dsimp only [oddSymmLift]
      rw [dite_eq_right (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
      have hval2 : ((k - (j.1 + 1) : ℕ) : ZMod k).val = k - (j.1 + 1) :=
        ZMod.val_natCast_of_lt (by omega)
      have hsub2 : k - ((k - (j.1 + 1) : ℕ) : ZMod k).val = j.1 + 1 := by omega
      have hmod2 :
          (k - ((k - (j.1 + 1) : ℕ) : ZMod k).val) % ((k - 1) / 2 + 1) = j.1 + 1 := by
        rw [hsub2, Nat.mod_eq_of_lt (by omega)]
      exact congrArg A (Fin.ext (by dsimp only; exact hmod2))
    rw [h1_lift, h2_lift, ← add_mul,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      cexp_add_cexp_sub_eq_two_cos m (by omega)]
  have hB_lift : oddSymmLift k (fun r : Fin ((k - 1) / 2 + 1) ↦ B (r.1 : ZMod k)) = B := by
    ext s
    dsimp only [oddSymmLift]
    split_ifs with hs
    · simp
    · have hlt : s.val < k := ZMod.val_lt s
      have hsub_val : ((k - s.val : ℕ) : ZMod k).val = k - s.val :=
        ZMod.val_natCast_of_lt (by omega)
      have hmod : (k - s.val) % ((k - 1) / 2 + 1) = k - s.val :=
        Nat.mod_eq_of_lt (by omega)
      dsimp only [B]
      rw [hmod, hsub_val]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      rw [Nat.cast_sub (by omega), cos_sub_sub_pi s.val (i.1 + 1)]
  rw [hsum_eq, ← hB_lift]
  congr 3
  ext r
  dsimp only [B]
  rw [ZMod.val_natCast_of_lt (by omega)]

/-- **Corollary 2 (Odd `k`, theta specialization)**: Specialization of the odd-`k` symmetrized
weight enumerator MacWilliams identity to `A_r = cosetTheta k (r : ZMod k) z`. -/
theorem corollary2_oddSymmLift_cosetTheta {k n : ℕ} [NeZero k] (hk : Odd k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    completeWeightEnum (dualCode C)
        (oddSymmLift k (fun r : Fin ((k - 1) / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (oddSymmLift k (fun r : Fin ((k - 1) / 2 + 1) ↦
          cosetTheta k 0 z +
            ∑ j : Fin ((k - 1) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                cosetTheta k ((j.1 + 1 : ℕ) : ZMod k) z)) := by
  simpa using corollary2_oddSymmLift_macWilliams hk C
    (fun r : Fin ((k - 1) / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)

/-- **Corollary 2 (Even `k`)** (`main.tex:567-571`): Symmetrized weight enumerator MacWilliams
identity for even positive modulus `k` expressed via `evenSymmLift`. -/
theorem corollary2_evenSymmLift_macWilliams {k n : ℕ} [NeZero k] (hk : Even k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (A : Fin (k / 2 + 1) → ℂ) :
    completeWeightEnum (dualCode C) (evenSymmLift k A) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (evenSymmLift k (fun r : Fin (k / 2 + 1) ↦
          A ⟨0, Nat.succ_pos _⟩ +
            (∑ j : Fin ((k - 2) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                A ⟨j.1 + 1, by omega⟩) +
            (-1 : ℂ) ^ r.1 * A ⟨k / 2, Nat.lt_succ_self _⟩)) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hk_eq : k = 2 * (k / 2) := by
    obtain ⟨m, rfl⟩ := hk
    omega
  rw [completeWeightEnum_macWilliams_poly C (evenSymmLift k A)]
  let B : ZMod k → ℂ := fun m ↦
    A ⟨0, Nat.succ_pos _⟩ +
      (∑ j : Fin ((k - 2) / 2),
        2 * (Real.cos (2 * (m.val : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
          A ⟨j.1 + 1, by omega⟩) +
      (-1 : ℂ) ^ m.val * A ⟨k / 2, Nat.lt_succ_self _⟩
  have hsum_eq :
      (fun m : ZMod k ↦
          ∑ s : ZMod k,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val * s.val : ℕ) : ℂ) / (k : ℂ)) *
              evenSymmLift k A s) = B := by
    ext m
    rw [zmod_sum_even hk]
    have h0_lift : evenSymmLift k A (0 : ZMod k) = A ⟨0, Nat.succ_pos _⟩ := by
      dsimp only [evenSymmLift]
      rw [dite_eq_left (by simp)]
      simp
    have hmid_lift :
        evenSymmLift k A ((k / 2 : ℕ) : ZMod k) = A ⟨k / 2, Nat.lt_succ_self _⟩ := by
      dsimp only [evenSymmLift]
      rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)])]
      congr 1
      ext
      exact ZMod.val_natCast_of_lt (by omega)
    rw [h0_lift, hmid_lift, ZMod.val_natCast_of_lt (by omega)]
    simp only [ZMod.val_zero, mul_zero, CharP.cast_eq_zero, zero_div, Complex.exp_zero, one_mul]
    have hmid_exp :
        Complex.exp (2 * Real.pi * Complex.I * ((m.val * (k / 2) : ℕ) : ℂ) / (k : ℂ)) =
          (-1 : ℂ) ^ m.val := by
      have hk_half_ne : ((k / 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_cast : (k : ℂ) = 2 * ((k / 2 : ℕ) : ℂ) := by exact_mod_cast hk_eq
      have hexp_eq :
          2 * Real.pi * Complex.I * ((m.val * (k / 2) : ℕ) : ℂ) / (k : ℂ) =
            (m.val : ℂ) * (Real.pi * Complex.I) := by
        rw [hk_cast]
        push_cast
        field_simp
      rw [hexp_eq, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hmid_exp]
    dsimp only [B]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1_lift : evenSymmLift k A ((j.1 + 1 : ℕ) : ZMod k) = A ⟨j.1 + 1, by omega⟩ := by
      dsimp only [evenSymmLift]
      rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
      have hval1 : ((j.1 + 1 : ℕ) : ZMod k).val = j.1 + 1 := ZMod.val_natCast_of_lt (by omega)
      exact congrArg A (Fin.ext (by dsimp only; omega))
    have h2_lift :
        evenSymmLift k A ((k - (j.1 + 1) : ℕ) : ZMod k) = A ⟨j.1 + 1, by omega⟩ := by
      dsimp only [evenSymmLift]
      rw [dite_eq_right (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
      have hval2 : ((k - (j.1 + 1) : ℕ) : ZMod k).val = k - (j.1 + 1) :=
        ZMod.val_natCast_of_lt (by omega)
      exact congrArg A (Fin.ext (by dsimp only; omega))
    rw [h1_lift, h2_lift, ← add_mul,
      ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
      cexp_add_cexp_sub_eq_two_cos m (by omega)]
  have hB_lift : evenSymmLift k (fun r : Fin (k / 2 + 1) ↦ B (r.1 : ZMod k)) = B := by
    ext s
    dsimp only [evenSymmLift]
    split_ifs with hs
    · simp
    · have hlt : s.val < k := ZMod.val_lt s
      have hsub_val : ((k - s.val : ℕ) : ZMod k).val = k - s.val :=
        ZMod.val_natCast_of_lt (by omega)
      dsimp only [B]
      rw [hsub_val]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        rw [Nat.cast_sub (by omega), cos_sub_sub_pi s.val (i.1 + 1)]
      · congr 1
        have hpow_even : (-1 : ℂ) ^ (2 * (k / 2)) = 1 := by
          rw [pow_mul]
          norm_num
        have hsplit_pow : (-1 : ℂ) ^ (k - s.val) * (-1 : ℂ) ^ s.val = 1 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), hk_eq, hpow_even]
        have hinv : (-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        calc
          (-1 : ℂ) ^ (k - s.val)
            = (-1 : ℂ) ^ (k - s.val) * ((-1 : ℂ) ^ s.val * (-1 : ℂ) ^ s.val) := by
              rw [hinv, mul_one]
          _ = ((-1 : ℂ) ^ (k - s.val) * (-1 : ℂ) ^ s.val) * (-1 : ℂ) ^ s.val := by
              ring
          _ = (-1 : ℂ) ^ s.val := by rw [hsplit_pow, one_mul]
  rw [hsum_eq, ← hB_lift]
  congr 3
  ext r
  dsimp only [B]
  rw [ZMod.val_natCast_of_lt (by omega)]

/-- **Corollary 2 (Even `k`, theta specialization)**: Specialization of the even-`k` symmetrized
weight enumerator MacWilliams identity to `A_r = cosetTheta k (r : ZMod k) z`. -/
theorem corollary2_evenSymmLift_cosetTheta {k n : ℕ} [NeZero k] (hk : Even k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    completeWeightEnum (dualCode C)
        (evenSymmLift k (fun r : Fin (k / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)) =
      (Nat.card C : ℂ)⁻¹ *
        completeWeightEnum C (evenSymmLift k (fun r : Fin (k / 2 + 1) ↦
          cosetTheta k 0 z +
            (∑ j : Fin ((k - 2) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                cosetTheta k ((j.1 + 1 : ℕ) : ZMod k) z) +
            (-1 : ℂ) ^ r.1 * cosetTheta k ((k / 2 : ℕ) : ZMod k) z)) := by
  simpa using corollary2_evenSymmLift_macWilliams hk C
    (fun r : Fin (k / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)

/-- For odd `k`, the symmetrized weight enumerator `symmWeightEnumOdd C A` equals
`completeWeightEnum C (oddSymmLift k A)` (`main.tex:579`). -/
theorem symmWeightEnumOdd_eq_completeWeightEnum_oddSymmLift {k n : ℕ} [NeZero k] (hk : Odd k)
    {R : Type*} [CommSemiring R] (C : TauCeti.LinearCode (ZMod k) (Fin n))
    (A : Fin ((k - 1) / 2 + 1) → R) :
    symmWeightEnumOdd C A = completeWeightEnum C (oddSymmLift k A) := by
  have hk_eq : k = 2 * ((k - 1) / 2) + 1 := by
    obtain ⟨m, rfl⟩ := hk
    omega
  rw [symmWeightEnumOdd_def, completeWeightEnum_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [zmod_prod_odd hk]
  have h0 : oddSymmLift k A (0 : ZMod k) = A ⟨0, Nat.succ_pos _⟩ := by
    dsimp only [oddSymmLift]
    rw [dite_eq_left (by simp)]
    simp
  rw [h0]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : oddSymmLift k A ((j.1 + 1 : ℕ) : ZMod k) = A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
    dsimp only [oddSymmLift]
    rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
    exact congrArg A (Fin.ext (by dsimp only; exact ZMod.val_natCast_of_lt (by omega)))
  have h2 :
      oddSymmLift k A ((k - (j.1 + 1) : ℕ) : ZMod k) = A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
    dsimp only [oddSymmLift]
    rw [dite_eq_right (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
    have hval2 : ((k - (j.1 + 1) : ℕ) : ZMod k).val = k - (j.1 + 1) :=
      ZMod.val_natCast_of_lt (by omega)
    have hmod2 : (k - ((k - (j.1 + 1) : ℕ) : ZMod k).val) % ((k - 1) / 2 + 1) = j.1 + 1 := by
      rw [hval2, show k - (k - (j.1 + 1)) = j.1 + 1 by omega, Nat.mod_eq_of_lt (by omega)]
    exact congrArg A (Fin.ext (by dsimp only; exact hmod2))
  rw [h1, h2, ← pow_add]

/-- For even `k`, the symmetrized weight enumerator `symmWeightEnumEven C A` equals
`completeWeightEnum C (evenSymmLift k A)` (`main.tex:601`). -/
theorem symmWeightEnumEven_eq_completeWeightEnum_evenSymmLift {k n : ℕ} [NeZero k] (hk : Even k)
    {R : Type*} [CommSemiring R] (C : TauCeti.LinearCode (ZMod k) (Fin n))
    (A : Fin (k / 2 + 1) → R) :
    symmWeightEnumEven C A = completeWeightEnum C (evenSymmLift k A) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hk_eq : k = 2 * (k / 2) := by
    obtain ⟨m, rfl⟩ := hk
    omega
  rw [symmWeightEnumEven_def, completeWeightEnum_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [zmod_prod_even hk]
  have h0 : evenSymmLift k A (0 : ZMod k) = A ⟨0, Nat.succ_pos _⟩ := by
    dsimp only [evenSymmLift]
    rw [dite_eq_left (by simp)]
    simp
  have hmid : evenSymmLift k A ((k / 2 : ℕ) : ZMod k) = A ⟨k / 2, Nat.lt_succ_self _⟩ := by
    dsimp only [evenSymmLift]
    rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)])]
    exact congrArg A (Fin.ext (by dsimp only; exact ZMod.val_natCast_of_lt (by omega)))
  rw [h0, hmid]
  congr 1
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : evenSymmLift k A ((j.1 + 1 : ℕ) : ZMod k) = A ⟨j.1 + 1, by omega⟩ := by
    dsimp only [evenSymmLift]
    rw [dite_eq_left (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
    exact congrArg A (Fin.ext (by dsimp only; exact ZMod.val_natCast_of_lt (by omega)))
  have h2 :
      evenSymmLift k A ((k - (j.1 + 1) : ℕ) : ZMod k) = A ⟨j.1 + 1, by omega⟩ := by
    dsimp only [evenSymmLift]
    rw [dite_eq_right (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)]
    have hval2 : ((k - (j.1 + 1) : ℕ) : ZMod k).val = k - (j.1 + 1) :=
      ZMod.val_natCast_of_lt (by omega)
    exact congrArg A (Fin.ext (by dsimp only; omega))
  rw [h1, h2, ← pow_add]

/-- **Corollary 2 (Odd `k`)** (`main.tex:563`): Symmetrized weight enumerator MacWilliams
identity for odd modulus `k` stated directly in terms of `symmWeightEnumOdd`. -/
theorem corollary2_symmWeightEnumOdd_macWilliams {k n : ℕ} [NeZero k] (hk : Odd k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (A : Fin ((k - 1) / 2 + 1) → ℂ) :
    symmWeightEnumOdd (dualCode C) A =
      (Nat.card C : ℂ)⁻¹ *
        symmWeightEnumOdd C (fun r : Fin ((k - 1) / 2 + 1) ↦
          A ⟨0, Nat.succ_pos _⟩ +
            ∑ j : Fin ((k - 1) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                A ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) := by
  rw [symmWeightEnumOdd_eq_completeWeightEnum_oddSymmLift hk,
    symmWeightEnumOdd_eq_completeWeightEnum_oddSymmLift hk]
  exact corollary2_oddSymmLift_macWilliams hk C A

/-- **Corollary 2 (Odd `k`, theta specialization)**: Specialization of `symmWeightEnumOdd`
MacWilliams identity to `A_r = cosetTheta k (r : ZMod k) z`. -/
theorem corollary2_symmWeightEnumOdd_cosetTheta {k n : ℕ} [NeZero k] (hk : Odd k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    symmWeightEnumOdd (dualCode C)
        (fun r : Fin ((k - 1) / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z) =
      (Nat.card C : ℂ)⁻¹ *
        symmWeightEnumOdd C (fun r : Fin ((k - 1) / 2 + 1) ↦
          cosetTheta k 0 z +
            ∑ j : Fin ((k - 1) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                cosetTheta k ((j.1 + 1 : ℕ) : ZMod k) z) := by
  simpa using corollary2_symmWeightEnumOdd_macWilliams hk C
    (fun r : Fin ((k - 1) / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)

/-- **Corollary 2 (Even `k`)** (`main.tex:567-571`): Symmetrized weight enumerator MacWilliams
identity for even positive modulus `k` stated directly in terms of `symmWeightEnumEven`. -/
theorem corollary2_symmWeightEnumEven_macWilliams {k n : ℕ} [NeZero k] (hk : Even k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (A : Fin (k / 2 + 1) → ℂ) :
    symmWeightEnumEven (dualCode C) A =
      (Nat.card C : ℂ)⁻¹ *
        symmWeightEnumEven C (fun r : Fin (k / 2 + 1) ↦
          A ⟨0, Nat.succ_pos _⟩ +
            (∑ j : Fin ((k - 2) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                A ⟨j.1 + 1, by omega⟩) +
            (-1 : ℂ) ^ r.1 * A ⟨k / 2, Nat.lt_succ_self _⟩) := by
  rw [symmWeightEnumEven_eq_completeWeightEnum_evenSymmLift hk,
    symmWeightEnumEven_eq_completeWeightEnum_evenSymmLift hk]
  exact corollary2_evenSymmLift_macWilliams hk C A

/-- **Corollary 2 (Even `k`, theta specialization)**: Specialization of `symmWeightEnumEven`
MacWilliams identity to `A_r = cosetTheta k (r : ZMod k) z`. -/
theorem corollary2_symmWeightEnumEven_cosetTheta {k n : ℕ} [NeZero k] (hk : Even k)
    (C : TauCeti.LinearCode (ZMod k) (Fin n)) (z : ℍ) :
    symmWeightEnumEven (dualCode C)
        (fun r : Fin (k / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z) =
      (Nat.card C : ℂ)⁻¹ *
        symmWeightEnumEven C (fun r : Fin (k / 2 + 1) ↦
          cosetTheta k 0 z +
            (∑ j : Fin ((k - 2) / 2),
              2 * (Real.cos (2 * (r.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (k : ℝ)) : ℂ) *
                cosetTheta k ((j.1 + 1 : ℕ) : ZMod k) z) +
            (-1 : ℂ) ^ r.1 * cosetTheta k ((k / 2 : ℕ) : ZMod k) z) := by
  simpa using corollary2_symmWeightEnumEven_macWilliams hk C
    (fun r : Fin (k / 2 + 1) ↦ cosetTheta k (r.1 : ZMod k) z)

end SymmetrizedWeightEnumerators

end Papers.arxiv_2504_12604
