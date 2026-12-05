module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeISymmetry

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Type-I Zero-Mode Propagation, Two-Fold Degeneracy, and Eigenvalue Asymptotics

Decoupled zero-energy propagation equations (`lem:PropagationMat`), finite-dimensionality and
even complex dimension of the zero-energy kernel (`prop:TwoFold`), and eigenvalue separation
$0 < |\lambda_1| < 1 < |\lambda_2|$ with $\ell^2$-decay characterization (`thm:PropagationMat`)
in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized
Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Section 3 and Subsection 3.1).

## Main declarations

* `IsDecoupledZeroModeI`, `mem_kerISubA_iff_decoupled`: decoupled zero-energy system
  `eqn:DecoupleEqn`.
* `decoupled_step_zero`, `decoupled_step_even_pos`, `decoupled_step_odd_fst`,
  `decoupled_step_odd_snd`, `decoupled_step_odd_snd_inv`, `decoupled_back_step_neg_one`,
  `decoupled_back_step_even_neg`, `decoupled_back_step_odd_nonpos`,
  `decoupled_back_step_even_nonpos`: single-step forward and backward transfer relations.
* `decoupled_prop_pos`, `decoupled_prop_neg`: iterated propagation (`lem:PropagationMat`).
* `finiteDimensional_kerISubA`, `finiteDimensional_ker_hamI`, `even_finrank_ker_hamI`:
  `prop:TwoFold`.
* `propMatI_eigenvalues`, `propMatI_l2_decay_iff`: `thm:PropagationMat` and $\ell^2$ decay.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, `L435–640`:
- `L435–437`: `finiteDimensional_ker_hamI`, `even_finrank_ker_hamI` (`prop:TwoFold`).
- `L444–553`: `eqn:DecoupleEqn`, `decoupled_prop_pos`, `decoupled_prop_neg`
  (`lem:PropagationMat`).
- `L555–640`: `re_trace_propMatI_sub_two`, `two_lt_re_trace_propMatI`, `propMatI_eigenvalues`,
  `propMatI_l2_decay_iff` (`thm:PropagationMat`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Decoupled zero-energy system, `lem:PropagationMat`, and `prop:TwoFold` -/

private lemma finrank_eq_of_semilinearEquiv {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ A] (e : A ≃ₛₗ[starRingEnd ℂ] B) :
    FiniteDimensional ℂ B ∧ Module.finrank ℂ A = Module.finrank ℂ B := by
  let b := Module.finBasis ℂ A
  have hli : LinearIndependent ℂ (e ∘ b) := by
    rw [linearIndependent_iff']; intro s g hg i hi
    have hg0 : ∑ j ∈ s, star (g j) • b j = 0 := by
      have h := congrArg e.symm hg
      simp only [map_zero, map_sum, map_smulₛₗ, Function.comp_apply, e.symm_apply_apply] at h
      exact h
    exact star_eq_zero.mp ((linearIndependent_iff'.mp b.linearIndependent) s _ hg0 i hi)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (e ∘ b)) := by
    intro y _
    have hy : e.symm y ∈ Submodule.span ℂ (Set.range b) := b.span_eq ▸ Submodule.mem_top
    have hmap := Submodule.apply_mem_span_image_of_mem_span (e : A →ₛₗ[starRingEnd ℂ] B) hy
    rw [LinearEquiv.coe_coe, ← Set.range_comp, e.apply_symm_apply] at hmap
    exact hmap
  let bB := Module.Basis.mk hli hspan
  exact ⟨Module.Finite.of_basis bB,
    ((Module.finrank_eq_card_basis bB).trans (Fintype.card_fin _)).symm⟩

/-- Decoupled zero-energy equations on $\{3, 4, 5\}$ components of a sequence
`u : ℤ → Fin 6 → ℂ`. -/
def IsDecoupledZeroModeI (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (u : ℤ → Fin 6 → ℂ) : Prop :=
  ∀ n : ℤ,
    (-(bI bPlus bMinus n : ℂ) * u n 3 - (bI bPlus bMinus n : ℂ) * u n 4 -
      (cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
        Complex.exp (-Complex.I * k) * u (n - 1) 5 = 0) ∧
    (-(bI bPlus bMinus n : ℂ) * u n 3 -
      (dI bPlus δPlus bMinus δMinus n : ℂ) * Complex.exp (Complex.I * k) * u n 4 -
      (bI bPlus bMinus n : ℂ) * u n 5 = 0) ∧
    (-(cI bPlus δPlus bMinus δMinus c n : ℂ) * u (n + 1) 3 -
      (bI bPlus bMinus n : ℂ) * u n 4 - (bI bPlus bMinus n : ℂ) * u n 5 = 0)

/-- Definitional characterization of `IsDecoupledZeroModeI`. -/
theorem isDecoupledZeroModeI_iff (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : ℤ → Fin 6 → ℂ) :
    IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u ↔ ∀ n : ℤ,
      (-(bI bPlus bMinus n : ℂ) * u n 3 - (bI bPlus bMinus n : ℂ) * u n 4 -
        (cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          Complex.exp (-Complex.I * k) * u (n - 1) 5 = 0) ∧
      (-(bI bPlus bMinus n : ℂ) * u n 3 -
        (dI bPlus δPlus bMinus δMinus n : ℂ) * Complex.exp (Complex.I * k) * u n 4 -
        (bI bPlus bMinus n : ℂ) * u n 5 = 0) ∧
      (-(cI bPlus δPlus bMinus δMinus c n : ℂ) * u (n + 1) 3 -
        (bI bPlus bMinus n : ℂ) * u n 4 - (bI bPlus bMinus n : ℂ) * u n 5 = 0) := by
  rw [IsDecoupledZeroModeI]

/-- Membership in `kerISubA` is equivalent to satisfying `IsDecoupledZeroModeI` and vanishing
on sublattices `{0, 1, 2}`. -/
theorem mem_kerISubA_iff_decoupled (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) :
    u ∈ kerISubA bPlus δPlus bMinus δMinus c k ↔
      IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k (fun n j ↦ u n j) ∧
        ∀ n : ℤ, u n 0 = 0 ∧ u n 1 = 0 ∧ u n 2 = 0 := by
  constructor
  · intro hu; rw [mem_kerISubA_iff] at hu
    refine ⟨(isDecoupledZeroModeI_iff ..).mpr fun n ↦ ?_, hu.2⟩
    have h0 := hamI_apply bPlus δPlus bMinus δMinus c k u n
    have hker : hamI bPlus δPlus bMinus δMinus c k u = 0 := hu.1
    exact ⟨by rw [← h0.1, hker]; rfl, by rw [← h0.2.1, hker]; rfl,
      by rw [← h0.2.2.1, hker]; rfl⟩
  · rintro ⟨hdec, h012⟩; rw [mem_kerISubA_iff]; refine ⟨?_, h012⟩
    rw [isDecoupledZeroModeI_iff] at hdec
    change hamI bPlus δPlus bMinus δMinus c k u = 0; ext n j
    have h0 := hamI_apply bPlus δPlus bMinus δMinus c k u n
    simp only [lp.coeFn_zero, Pi.zero_apply, PiLp.zero_apply]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0.1]; exact (hdec n).1
    · rw [h0.2.1]; exact (hdec n).2.1
    · rw [h0.2.2.1]; exact (hdec n).2.2
    · rw [h0.2.2.2.1, (h012 n).1, (h012 n).2.1, (h012 (n - 1)).2.2]; simp
    · rw [h0.2.2.2.2.1, (h012 n).1, (h012 n).2.1, (h012 n).2.2]; simp
    · rw [h0.2.2.2.2.2, (h012 (n + 1)).1, (h012 n).2.1, (h012 n).2.2]; simp

private lemma inv_mulVec_neg_eq {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det)
    {x y : Fin 2 → ℂ} (h : M *ᵥ y + x = 0) : -(M⁻¹ *ᵥ x) = y := by
  have hy : M *ᵥ y = -x := eq_neg_of_add_eq_zero_left h
  calc -(M⁻¹ *ᵥ x) = M⁻¹ *ᵥ (-x) := (Matrix.mulVec_neg x M⁻¹).symm
    _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [hy]
    _ = (M⁻¹ * M) *ᵥ y := Matrix.mulVec_mulVec y M⁻¹ M
    _ = y := by rw [Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]

private lemma vec2_zero_iff (a b : ℂ) : (![a, b] = 0) ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨ha, hb⟩ ↦ by
    subst ha hb; ext i; fin_cases i <;> rfl⟩

/-- Forward transfer step at the interface site $n = 0$. -/
theorem decoupled_step_zero {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0) {k : ℂ}
    {u : ℤ → Fin 6 → ℂ} (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) :
    -((matA2 bPlus δPlus k)⁻¹ *ᵥ (matA1Tilde bPlus c k *ᵥ ![u 0 3, u (-1) 5])) =
      ![u 0 5, u 0 4] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA2 hb δPlus k) ?_
  have h := (isDecoupledZeroModeI_iff ..).mp hu 0
  rw [bI_of_nonneg _ _ (le_refl 0), show (0 : ℤ) - 1 = -1 by ring, cI_neg_one,
    dI_of_nonneg _ _ _ _ (le_refl 0)] at h
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA2_def,
      matA1Tilde_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h.2.1) | exact (by linear_combination h.1)

/-- Forward transfer step for even sites $n = 2m$ ($m \ge 1$). -/
theorem decoupled_step_even_pos {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0) {k : ℂ}
    {u : ℤ → Fin 6 → ℂ} (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u)
    {m : ℕ} (hm : 1 ≤ m) :
    -((matA2 bPlus δPlus k)⁻¹ *ᵥ
      (matA1 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ)) 3, u (2 * (m : ℤ) - 1) 5])) =
      ![u (2 * (m : ℤ)) 5, u (2 * (m : ℤ)) 4] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA2 hb δPlus k) ?_
  have h := (isDecoupledZeroModeI_iff ..).mp hu (2 * (m : ℤ))
  rw [bI_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2 * m),
    cI_of_nonneg _ _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m - 1),
    dI_of_nonneg _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m)] at h
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA2_def,
      matA1_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h.2.1) | exact (by linear_combination h.1)

/-- First forward transfer step across odd sites for $m \ge 0$. -/
theorem decoupled_step_odd_fst {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0)
    (hbe : bPlus + δPlus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) (m : ℕ) :
    -((matA4 bPlus δPlus k)⁻¹ *ᵥ
      (matA3 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ)) 5, u (2 * (m : ℤ)) 4])) =
      ![u (2 * (m : ℤ) + 1) 4, u (2 * (m : ℤ) + 1) 3] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA4 hb hbe k) ?_
  have ha := (isDecoupledZeroModeI_iff ..).mp hu (2 * (m : ℤ))
  have hc := (isDecoupledZeroModeI_iff ..).mp hu (2 * (m : ℤ) + 1)
  rw [bI_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2 * m),
    cI_of_nonneg _ _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m)] at ha
  rw [bI_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2 * m + 1), add_sub_cancel_right,
    cI_of_nonneg _ _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m)] at hc
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA4_def,
      matA3_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination hc.1) | exact (by linear_combination ha.2.2)

/-- Second forward transfer step across odd sites for $m \ge 0$. -/
theorem decoupled_step_odd_snd {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0)
    (hbe : bPlus + δPlus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) (m : ℕ) :
    -((matA6 bPlus δPlus k)⁻¹ *ᵥ
      (matA5 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ) + 1) 4, u (2 * (m : ℤ) + 1) 3])) =
      ![u (2 * (m : ℤ) + 2) 3, u (2 * (m : ℤ) + 1) 5] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA6 hb hbe k) ?_
  have hc := (isDecoupledZeroModeI_iff ..).mp hu (2 * (m : ℤ) + 1)
  rw [bI_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 2 * m + 1),
    cI_of_nonneg _ _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m + 1),
    dI_of_nonneg _ _ _ _ (by omega : (0 : ℤ) ≤ 2 * m + 1),
    show 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 by ring] at hc
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA6_def,
      matA5_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination hc.2.2) | exact (by linear_combination hc.2.1)

/-- Inverted form of the second forward transfer step across odd sites. -/
theorem decoupled_step_odd_snd_inv {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0)
    (hbe : bPlus + δPlus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) (m : ℕ) :
    ![u (2 * (m : ℤ) + 1) 4, u (2 * (m : ℤ) + 1) 3] =
      -((matA5 bPlus δPlus k)⁻¹ *ᵥ
        (matA6 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ) + 2) 3, u (2 * (m : ℤ) + 1) 5])) := by
  have h := decoupled_step_odd_snd hb hbe hu m
  have h5 := isUnit_det_matA5 hb δPlus k; have h6 := isUnit_det_matA6 hb hbe k
  have hs : matA5 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ) + 1) 4, u (2 * (m : ℤ) + 1) 3] =
      -(matA6 bPlus δPlus k *ᵥ ![u (2 * (m : ℤ) + 2) 3, u (2 * (m : ℤ) + 1) 5]) := by
    rw [← h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h6,
      Matrix.one_mulVec, neg_neg]
  rw [← Matrix.one_mulVec ![u (2 * (m : ℤ) + 1) 4, u (2 * (m : ℤ) + 1) 3],
    ← Matrix.nonsing_inv_mul _ h5, ← Matrix.mulVec_mulVec, hs, Matrix.mulVec_neg]

/-- Backward transfer step at the interface site $n = -1$. -/
theorem decoupled_back_step_neg_one {bPlus δPlus bMinus δMinus c : ℝ} (hb : bMinus ≠ 0) {k : ℂ}
    {u : ℤ → Fin 6 → ℂ} (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) :
    -((matA5 bMinus δMinus k)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5])) =
      ![u (-1) 4, u (-1) 3] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA5 hb δMinus k) ?_
  have h := (isDecoupledZeroModeI_iff ..).mp hu (-1)
  rw [bI_of_neg _ _ (by omega : (-1 : ℤ) < 0), cI_neg_one,
    dI_of_neg _ _ _ _ (by omega : (-1 : ℤ) < 0), neg_add_cancel] at h
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA5_def,
      matA6Tilde_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h.2.2) | exact (by linear_combination h.2.1)

/-- Backward transfer step for negative even sites $n = -2m$ ($m \ge 1$). -/
theorem decoupled_back_step_even_neg {bPlus δPlus bMinus δMinus c : ℝ} (hb : bMinus ≠ 0) {k : ℂ}
    {u : ℤ → Fin 6 → ℂ} (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u)
    {m : ℕ} (hm : 1 ≤ m) :
    -((matA5 bMinus δMinus k)⁻¹ *ᵥ
      (matA6 bMinus δMinus k *ᵥ ![u (-2 * (m : ℤ)) 3, u (-2 * (m : ℤ) - 1) 5])) =
      ![u (-2 * (m : ℤ) - 1) 4, u (-2 * (m : ℤ) - 1) 3] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA5 hb δMinus k) ?_
  have h := (isDecoupledZeroModeI_iff ..).mp hu (-2 * (m : ℤ) - 1)
  rw [bI_of_neg _ _ (by omega : -2 * (m : ℤ) - 1 < 0),
    cI_of_le_neg_two _ _ _ _ _ (by omega : -2 * (m : ℤ) - 1 ≤ -2),
    dI_of_neg _ _ _ _ (by omega : -2 * (m : ℤ) - 1 < 0),
    show -2 * (m : ℤ) - 1 + 1 = -2 * (m : ℤ) by ring] at h
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA5_def,
      matA6_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h.2.2) | exact (by linear_combination h.2.1)

/-- Backward transfer step across negative odd sites for $m \ge 0$. -/
theorem decoupled_back_step_odd_nonpos {bPlus δPlus bMinus δMinus c : ℝ} (hb : bMinus ≠ 0)
    (hbe : bMinus + δMinus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) (m : ℕ) :
    -((matA3 bMinus δMinus k)⁻¹ *ᵥ
      (matA4 bMinus δMinus k *ᵥ ![u (-2 * (m : ℤ) - 1) 4, u (-2 * (m : ℤ) - 1) 3])) =
      ![u (-2 * (m : ℤ) - 2) 5, u (-2 * (m : ℤ) - 2) 4] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA3 hb hbe k) ?_
  have h1 := (isDecoupledZeroModeI_iff ..).mp hu (-2 * (m : ℤ) - 1)
  have h2 := (isDecoupledZeroModeI_iff ..).mp hu (-2 * (m : ℤ) - 2)
  rw [bI_of_neg _ _ (by omega : -2 * (m : ℤ) - 1 < 0),
    show -2 * (m : ℤ) - 1 - 1 = -2 * (m : ℤ) - 2 by ring,
    cI_of_le_neg_two _ _ _ _ _ (by omega : -2 * (m : ℤ) - 2 ≤ -2)] at h1
  rw [bI_of_neg _ _ (by omega : -2 * (m : ℤ) - 2 < 0),
    cI_of_le_neg_two _ _ _ _ _ (by omega : -2 * (m : ℤ) - 2 ≤ -2),
    show -2 * (m : ℤ) - 2 + 1 = -2 * (m : ℤ) - 1 by ring] at h2
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA3_def,
      matA4_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h1.1) | exact (by linear_combination h2.2.2)

/-- Backward transfer step across negative even sites for $m \ge 0$. -/
theorem decoupled_back_step_even_nonpos {bPlus δPlus bMinus δMinus c : ℝ} (hb : bMinus ≠ 0)
    (hbe : bMinus + δMinus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) (m : ℕ) :
    -((matA1 bMinus δMinus k)⁻¹ *ᵥ
      (matA2 bMinus δMinus k *ᵥ ![u (-2 * (m : ℤ) - 2) 5, u (-2 * (m : ℤ) - 2) 4])) =
      ![u (-2 * (m : ℤ) - 2) 3, u (-2 * (m : ℤ) - 3) 5] := by
  refine inv_mulVec_neg_eq (isUnit_det_matA1 hb hbe k) ?_
  have h2 := (isDecoupledZeroModeI_iff ..).mp hu (-2 * (m : ℤ) - 2)
  rw [bI_of_neg _ _ (by omega : -2 * (m : ℤ) - 2 < 0),
    show -2 * (m : ℤ) - 2 - 1 = -2 * (m : ℤ) - 3 by ring,
    cI_of_le_neg_two _ _ _ _ _ (by omega : -2 * (m : ℤ) - 3 ≤ -2),
    dI_of_neg _ _ _ _ (by omega : -2 * (m : ℤ) - 2 < 0)] at h2
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, matA1_def,
      matA2_def, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    first | exact (by linear_combination h2.2.1) | exact (by linear_combination h2.1)

private lemma propMatI_inv_eq {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℂ) :
    (propMatI b ε k)⁻¹ = -((matA1 b ε k)⁻¹ * matA2 b ε k * (matA3 b ε k)⁻¹ *
      matA4 b ε k * (matA5 b ε k)⁻¹ * matA6 b ε k) := by
  have hP := isUnit_det_propMatI hb hbe k
  have h1 := isUnit_det_matA1 hb hbe k; have h2 := isUnit_det_matA2 hb ε k
  have h3 := isUnit_det_matA3 hb hbe k; have h4 := isUnit_det_matA4 hb hbe k
  have h5 := isUnit_det_matA5 hb ε k; have h6 := isUnit_det_matA6 hb hbe k
  let Q : Matrix (Fin 2) (Fin 2) ℂ := -((matA1 b ε k)⁻¹ * matA2 b ε k *
    (matA3 b ε k)⁻¹ * matA4 b ε k * (matA5 b ε k)⁻¹ * matA6 b ε k)
  have hQP : Q * propMatI b ε k = 1 := by
    dsimp [Q]; rw [propMatI_def, neg_mul_neg]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (matA6 b ε k), Matrix.mul_nonsing_inv _ h6, Matrix.one_mul,
      ← Matrix.mul_assoc (matA5 b ε k)⁻¹, Matrix.nonsing_inv_mul _ h5, Matrix.one_mul,
      ← Matrix.mul_assoc (matA4 b ε k), Matrix.mul_nonsing_inv _ h4, Matrix.one_mul,
      ← Matrix.mul_assoc (matA3 b ε k)⁻¹, Matrix.nonsing_inv_mul _ h3, Matrix.one_mul,
      ← Matrix.mul_assoc (matA2 b ε k), Matrix.mul_nonsing_inv _ h2, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ h1]
  rw [← Matrix.one_mul (propMatI b ε k)⁻¹, ← hQP, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]

/-- Iterated forward propagation for $m \ge 1$. -/
theorem decoupled_prop_pos {bPlus δPlus bMinus δMinus c : ℝ} (hb : bPlus ≠ 0)
    (hbe : bPlus + δPlus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) :
    ∀ {m : ℕ}, 1 ≤ m → ![u (2 * (m : ℤ)) 3, u (2 * (m : ℤ) - 1) 5] =
      (propMatI bPlus δPlus k) ^ m *ᵥ
        ((matA1 bPlus δPlus k)⁻¹ *ᵥ (matA1Tilde bPlus c k *ᵥ ![u 0 3, u (-1) 5])) := by
  intro m hm
  have h1 := isUnit_det_matA1 hb hbe k
  induction m with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp only [zero_add, Nat.cast_one, mul_one, pow_one, show (2 : ℤ) - 1 = 1 by ring]
      have s1 := decoupled_step_zero hb hu
      have s2 := decoupled_step_odd_fst hb hbe hu 0
      have s3 := decoupled_step_odd_snd hb hbe hu 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at s2 s3
      calc ![u 2 3, u 1 5]
          = -(((matA6 bPlus δPlus k)⁻¹ * matA5 bPlus δPlus k * (matA4 bPlus δPlus k)⁻¹ *
              matA3 bPlus δPlus k * (matA2 bPlus δPlus k)⁻¹) *ᵥ
              (matA1Tilde bPlus c k *ᵥ ![u 0 3, u (-1) 5])) := by
            rw [← s3, ← s2, ← s1]
            simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = propMatI bPlus δPlus k *ᵥ
              ((matA1 bPlus δPlus k)⁻¹ *ᵥ (matA1Tilde bPlus c k *ᵥ ![u 0 3, u (-1) 5])) := by
            conv_rhs =>
              rw [propMatI_def, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
                Matrix.mul_nonsing_inv _ h1, Matrix.mul_one]
    · have ih' := ih (by omega)
      have s1 := decoupled_step_even_pos hb hu (by omega : 1 ≤ n + 1)
      have s2 := decoupled_step_odd_fst hb hbe hu (n + 1)
      have s3 := decoupled_step_odd_snd hb hbe hu (n + 1)
      have h2a : 2 * ((n + 1 + 1 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
      have h2b : 2 * ((n + 1 : ℕ) : ℤ) + 2 - 1 = 2 * ((n + 1 : ℕ) : ℤ) + 1 := by ring
      calc ![u (2 * ((n + 1 + 1 : ℕ) : ℤ)) 3, u (2 * ((n + 1 + 1 : ℕ) : ℤ) - 1) 5]
          = ![u (2 * ((n + 1 : ℕ) : ℤ) + 2) 3, u (2 * ((n + 1 : ℕ) : ℤ) + 1) 5] := by
            rw [h2a, h2b]
        _ = propMatI bPlus δPlus k *ᵥ
              ![u (2 * ((n + 1 : ℕ) : ℤ)) 3, u (2 * ((n + 1 : ℕ) : ℤ) - 1) 5] := by
            rw [← s3, ← s2, ← s1, propMatI_def, Matrix.neg_mulVec]
            simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (propMatI bPlus δPlus k) ^ (n + 1 + 1) *ᵥ
              ((matA1 bPlus δPlus k)⁻¹ *ᵥ (matA1Tilde bPlus c k *ᵥ ![u 0 3, u (-1) 5])) := by
            rw [ih', Matrix.mulVec_mulVec, ← pow_succ']

/-- Iterated backward propagation for $m \ge 1$. -/
theorem decoupled_prop_neg {bPlus δPlus bMinus δMinus c : ℝ} (hb : bMinus ≠ 0)
    (hbe : bMinus + δMinus ≠ 0) {k : ℂ} {u : ℤ → Fin 6 → ℂ}
    (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u) :
    ∀ {m : ℕ}, 1 ≤ m → ![u (-2 * (m : ℤ)) 3, u (-2 * (m : ℤ) - 1) 5] =
      ((propMatI bMinus δMinus k)⁻¹) ^ m *ᵥ
        ((matA6 bMinus δMinus k)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5])) := by
  intro m hm
  have h6 := isUnit_det_matA6 hb hbe k; have hinv := propMatI_inv_eq hb hbe k
  induction m with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp only [zero_add, Nat.cast_one, mul_one, pow_one, show (-2 : ℤ) - 1 = -3 by ring]
      have s1 := decoupled_back_step_neg_one hb hu
      have s2 := decoupled_back_step_odd_nonpos hb hbe hu 0
      have s3 := decoupled_back_step_even_nonpos hb hbe hu 0
      simp only [Nat.cast_zero, mul_zero, zero_sub] at s2 s3
      calc ![u (-2) 3, u (-3) 5]
          = -(((matA1 bMinus δMinus k)⁻¹ * matA2 bMinus δMinus k * (matA3 bMinus δMinus k)⁻¹ *
              matA4 bMinus δMinus k * (matA5 bMinus δMinus k)⁻¹) *ᵥ
              (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5])) := by
            rw [← s3, ← s2, ← s1]
            simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (propMatI bMinus δMinus k)⁻¹ *ᵥ
              ((matA6 bMinus δMinus k)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5])) := by
            conv_rhs =>
              rw [hinv, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
                Matrix.mul_nonsing_inv _ h6, Matrix.mul_one]
    · have ih' := ih (by omega)
      have s1 := decoupled_back_step_even_neg hb hu (by omega : 1 ≤ n + 1)
      have s2 := decoupled_back_step_odd_nonpos hb hbe hu (n + 1)
      have s3 := decoupled_back_step_even_nonpos hb hbe hu (n + 1)
      have h2a : -2 * ((n + 1 + 1 : ℕ) : ℤ) = -2 * ((n + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
      have h2b : -2 * ((n + 1 : ℕ) : ℤ) - 2 - 1 = -2 * ((n + 1 : ℕ) : ℤ) - 3 := by ring
      calc ![u (-2 * ((n + 1 + 1 : ℕ) : ℤ)) 3, u (-2 * ((n + 1 + 1 : ℕ) : ℤ) - 1) 5]
          = ![u (-2 * ((n + 1 : ℕ) : ℤ) - 2) 3, u (-2 * ((n + 1 : ℕ) : ℤ) - 3) 5] := by
            rw [h2a, h2b]
        _ = (propMatI bMinus δMinus k)⁻¹ *ᵥ
              ![u (-2 * ((n + 1 : ℕ) : ℤ)) 3, u (-2 * ((n + 1 : ℕ) : ℤ) - 1) 5] := by
            rw [← s3, ← s2, ← s1, hinv, Matrix.neg_mulVec]
            simp only [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = ((propMatI bMinus δMinus k)⁻¹) ^ (n + 1 + 1) *ᵥ
              ((matA6 bMinus δMinus k)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![u 0 3, u (-1) 5])) := by
            rw [ih', Matrix.mulVec_mulVec, ← pow_succ']

/-- Uniqueness of decoupled zero-energy solutions: vanishing of `(u 0 3, u (-1) 5)` forces
`u n j = 0` for all `n : ℤ` and `j ∈ {3, 4, 5}`. -/
theorem decoupled_eq_zero_of_init_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    {k : ℂ} {u : ℤ → Fin 6 → ℂ} (hu : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c k u)
    (hu0 : u 0 3 = 0) (hum1 : u (-1) 5 = 0) :
    ∀ n : ℤ, u n 3 = 0 ∧ u n 4 = 0 ∧ u n 5 = 0 := by
  have hinit : ![u 0 3, u (-1) 5] = 0 := vec2_zero_iff _ _ |>.mpr ⟨hu0, hum1⟩
  have hpos : ∀ m : ℕ, u (2 * m) 3 = 0 ∧ u (2 * m) 4 = 0 ∧ u (2 * m) 5 = 0 ∧
      u (2 * m + 1) 3 = 0 ∧ u (2 * m + 1) 4 = 0 ∧ u (2 * m + 1) 5 = 0 ∧
      u (2 * m + 2) 3 = 0 := by
    intro m; induction m with
    | zero =>
      have s1 := decoupled_step_zero hbP hu
      rw [hinit, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm, vec2_zero_iff] at s1
      have s2 := decoupled_step_odd_fst hbP hbdP hu 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at s2
      rw [(vec2_zero_iff _ _).mpr s1, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s2
      have s3 := decoupled_step_odd_snd hbP hbdP hu 0
      simp only [Nat.cast_zero, mul_zero, zero_add] at s3
      rw [(vec2_zero_iff _ _).mpr s2, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s3
      simpa using ⟨hu0, s1.2, s1.1, s2.2, s2.1, s3.2, s3.1⟩
    | succ m ih =>
      have s1 := decoupled_step_even_pos hbP hu (by omega : 1 ≤ m + 1)
      have hm2 : 2 * ((m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 := by push_cast; ring
      have hm1 : 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 1 := by push_cast; ring
      have hev : ![u (2 * ((m + 1 : ℕ) : ℤ)) 3, u (2 * ((m + 1 : ℕ) : ℤ) - 1) 5] = 0 :=
        (vec2_zero_iff _ _).mpr ⟨hm2 ▸ ih.2.2.2.2.2.2, hm1 ▸ ih.2.2.2.2.2.1⟩
      rw [hev, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm, vec2_zero_iff] at s1
      have s2 := decoupled_step_odd_fst hbP hbdP hu (m + 1)
      rw [(vec2_zero_iff _ _).mpr s1, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s2
      have s3 := decoupled_step_odd_snd hbP hbdP hu (m + 1)
      rw [(vec2_zero_iff _ _).mpr s2, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s3
      exact ⟨hm2 ▸ ih.2.2.2.2.2.2, s1.2, s1.1, s2.2, s2.1, s3.2, s3.1⟩
  have hneg : ∀ m : ℕ, u (-2 * m - 1) 3 = 0 ∧ u (-2 * m - 1) 4 = 0 ∧ u (-2 * m - 1) 5 = 0 ∧
      u (-2 * m - 2) 3 = 0 ∧ u (-2 * m - 2) 4 = 0 ∧ u (-2 * m - 2) 5 = 0 ∧
      u (-2 * m - 3) 5 = 0 := by
    intro m; induction m with
    | zero =>
      have s1 := decoupled_back_step_neg_one hbM hu
      rw [hinit, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm, vec2_zero_iff] at s1
      have s2 := decoupled_back_step_odd_nonpos hbM hbdM hu 0
      simp only [Nat.cast_zero, mul_zero, zero_sub] at s2
      rw [(vec2_zero_iff _ _).mpr s1, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s2
      have s3 := decoupled_back_step_even_nonpos hbM hbdM hu 0
      simp only [Nat.cast_zero, mul_zero, zero_sub] at s3
      rw [(vec2_zero_iff _ _).mpr s2, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s3
      simpa using ⟨s1.2, s1.1, hum1, s3.1, s2.2, s2.1, s3.2⟩
    | succ m ih =>
      have s1 := decoupled_back_step_even_neg hbM hu (by omega : 1 ≤ m + 1)
      have hm2 : -2 * ((m + 1 : ℕ) : ℤ) = -2 * (m : ℤ) - 2 := by push_cast; ring
      have hm3 : -2 * ((m + 1 : ℕ) : ℤ) - 1 = -2 * (m : ℤ) - 3 := by push_cast; ring
      have hev : ![u (-2 * ((m + 1 : ℕ) : ℤ)) 3, u (-2 * ((m + 1 : ℕ) : ℤ) - 1) 5] = 0 :=
        (vec2_zero_iff _ _).mpr ⟨hm2 ▸ ih.2.2.2.1, hm3 ▸ ih.2.2.2.2.2.2⟩
      rw [hev, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm, vec2_zero_iff] at s1
      have s2 := decoupled_back_step_odd_nonpos hbM hbdM hu (m + 1)
      rw [(vec2_zero_iff _ _).mpr s1, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s2
      have s3 := decoupled_back_step_even_nonpos hbM hbdM hu (m + 1)
      rw [(vec2_zero_iff _ _).mpr s2, Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, eq_comm,
        vec2_zero_iff] at s3
      exact ⟨s1.2, s1.1, hm3 ▸ ih.2.2.2.2.2.2, s3.1, s2.2, s2.1, s3.2⟩
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn; rw [hk]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm := hpos m
      have hkm : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
      rw [hkm]; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
    · have hm := hpos m
      have hkm : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
      rw [hkm]; exact ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    rw [show n = -1 - (k : ℤ) by omega]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm := hneg m
      have hkm : -1 - ((m + m : ℕ) : ℤ) = -2 * (m : ℤ) - 1 := by push_cast; ring
      rw [hkm]; exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
    · have hm := hneg m
      have hkm : -1 - ((2 * m + 1 : ℕ) : ℤ) = -2 * (m : ℤ) - 2 := by push_cast; ring
      rw [hkm]; exact ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩

/-- Injectivity of `u ↦ (u 0 3, u (-1) 5)` on `kerISubA`. -/
theorem kerISubA_eq_zero_of_init_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℂ) {u : EdgeState} (hu : u ∈ kerISubA bPlus δPlus bMinus δMinus c k)
    (hu0 : u 0 3 = 0) (hum1 : u (-1) 5 = 0) : u = 0 := by
  obtain ⟨hdec, h012⟩ := (mem_kerISubA_iff_decoupled _ _ _ _ _ _ _).mp hu
  have h345 := decoupled_eq_zero_of_init_zero hbP hbdP hbM hbdM hdec hu0 hum1
  ext n j
  simp only [lp.coeFn_zero, Pi.zero_apply, PiLp.zero_apply]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [(h012 n).1, (h012 n).2.1, (h012 n).2.2, (h345 n).1, (h345 n).2.1, (h345 n).2.2]

/-- Finite-dimensionality of `kerISubA` for nonzero hoppings. -/
theorem finiteDimensional_kerISubA {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℂ) : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c k) := by
  let f : kerISubA bPlus δPlus bMinus δMinus c k →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun u ↦ (u.1 0 3, u.1 (-1) 5)
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun a u ↦ by ext <;> simp }
  refine FiniteDimensional.of_injective f fun u v huv ↦ Subtype.ext (sub_eq_zero.mp ?_)
  exact kerISubA_eq_zero_of_init_zero hbP hbdP hbM hbdM k (Submodule.sub_mem _ u.2 v.2)
    (sub_eq_zero.mpr (congrArg Prod.fst huv)) (sub_eq_zero.mpr (congrArg Prod.snd huv))

/-- For all $k \in \mathbb{R}$ and nonzero hoppings, `ker (hamI ... k)` is finite-dimensional. -/
theorem finiteDimensional_ker_hamI {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℝ) :
    FiniteDimensional ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap) := by
  have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    finiteDimensional_kerISubA hbP hbdP hbM hbdM (k : ℂ)
  have : FiniteDimensional ℂ (kerISubB bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    (finrank_eq_of_semilinearEquiv (kerITimeRevEquiv bPlus δPlus bMinus δMinus c k)).1
  rw [ker_hamI_eq_sup]; exact Submodule.finiteDimensional_sup _ _

/-- For all $k \in \mathbb{R}$ and nonzero hoppings, `ker (hamI ... k)` has even complex
dimension. -/
theorem even_finrank_ker_hamI {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : bPlus ≠ 0) (hbdP : bPlus + δPlus ≠ 0) (hbM : bMinus ≠ 0) (hbdM : bMinus + δMinus ≠ 0)
    (k : ℝ) : Even (Module.finrank ℂ
      (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c (k : ℂ)).toLinearMap)) := by
  have : FiniteDimensional ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) :=
    finiteDimensional_kerISubA hbP hbdP hbM hbdM (k : ℂ)
  have hB := finrank_eq_of_semilinearEquiv (kerITimeRevEquiv bPlus δPlus bMinus δMinus c k)
  have : FiniteDimensional ℂ (kerISubB bPlus δPlus bMinus δMinus c (k : ℂ)) := hB.1
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)) (kerISubB bPlus δPlus bMinus δMinus c (k : ℂ))
  have hinf : kerISubA bPlus δPlus bMinus δMinus c (k : ℂ) ⊓
      kerISubB bPlus δPlus bMinus δMinus c (k : ℂ) = ⊥ :=
    disjoint_iff.mp (disjoint_kerISubA_kerISubB bPlus δPlus bMinus δMinus c (k : ℂ))
  rw [← ker_hamI_eq_sup, hinf, finrank_bot, add_zero, ← hB.2] at hsup
  exact ⟨Module.finrank ℂ (kerISubA bPlus δPlus bMinus δMinus c (k : ℂ)), by omega⟩

/-! ### 2. Eigenvalue separation of $P(b, \varepsilon, k)$ (`thm:PropagationMat`) -/

/-- Polynomial decomposition of $\mathrm{Re}\,\mathrm{tr}\,P(b, \varepsilon, k) - 2$ in terms of
$1 - \cos k$ and $p = 2/r + r^2$. -/
theorem re_trace_propMatI_sub_two {b ε : ℝ} (hb : b ≠ 0) (hbe : b + ε ≠ 0) (k : ℝ) :
    let r : ℝ := (b + ε) / b; let p : ℝ := 2 / r + r ^ 2
    (Matrix.trace (propMatI b ε (k : ℂ))).re - 2 =
      2 * (1 - Real.cos k) ^ 2 + 2 * (p - 1) * (1 - Real.cos k) + (p - 3) * (p + 1) := by
  intro r p
  rw [trace_propMatI hb hbe (k : ℂ)]
  have he1 : Complex.exp (Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
    rw [mul_comm]; simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (k : ℂ)
  have he2 : Complex.exp (-Complex.I * (k : ℂ)) =
      (Real.cos k : ℂ) - (Real.sin k : ℂ) * Complex.I := by
    rw [show -Complex.I * (k : ℂ) = ((-k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simpa [Complex.ofReal_cos, Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      using Complex.exp_mul_I ((-k : ℝ) : ℂ)
  have hpC : 2 * (b : ℂ) / ((b + ε : ℝ) : ℂ) + ((b + ε : ℝ) / (b : ℂ)) ^ 2 = (p : ℂ) := by
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
    have hbeC : ((b + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbe
    dsimp [p, r]; push_cast; field_simp [hbC, hbeC]
  rw [hpC, he1, he2]
  simp only [sq, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  have hsin : Real.sin k * Real.sin k = 1 - Real.cos k * Real.cos k := by
    simpa [sq] using Real.sin_sq k
  linear_combination -hsin

private lemma one_sub_cos_pos_of_mem_Ico {k : ℝ} (hk : k ∈ Set.Ico (-Real.pi) Real.pi)
    (hk0 : k ≠ 0) : 0 < 1 - Real.cos k := by
  rw [sub_pos]
  by_cases hnonneg : 0 ≤ k
  · simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hnonneg, hk.2.le⟩ (lt_of_le_of_ne hnonneg hk0.symm)
  · have hkneg : k < 0 := lt_of_not_ge hnonneg
    simpa [Real.cos_neg] using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by linarith, by linarith [hk.1]⟩ (neg_pos.mpr hkneg)

/-- Strict inequality $2 < \mathrm{Re}\,\mathrm{tr}\,P(b, \varepsilon, k)$ for $b > 0$,
$b + \varepsilon > 0$, $k \in [-\pi, \pi)$, and $k \ne 0$ or $\varepsilon \ne 0$. -/
theorem two_lt_re_trace_propMatI {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) {k : ℝ}
    (hk : k ∈ Set.Ico (-Real.pi) Real.pi) (hne : k ≠ 0 ∨ ε ≠ 0) :
    2 < (Matrix.trace (propMatI b ε (k : ℂ))).re := by
  rw [← sub_pos, re_trace_propMatI_sub_two hb.ne' hbe.ne' k]
  set r : ℝ := (b + ε) / b; set p : ℝ := 2 / r + r ^ 2
  have hrpos : 0 < r := div_pos hbe hb
  have hp3 : p - 3 = (r - 1) ^ 2 * (r + 2) / r := by dsimp [p]; field_simp [hrpos.ne']; ring
  have hp3_nn : 0 ≤ p - 3 := by rw [hp3]; positivity
  have hp1 : 0 < p + 1 := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hcos_nn : 0 ≤ 1 - Real.cos k := sub_nonneg.mpr (Real.cos_le_one k)
  rcases hne with hk0 | hε0
  · have := one_sub_cos_pos_of_mem_Ico hk hk0
    nlinarith [mul_nonneg hpm1.le hcos_nn, mul_nonneg hp3_nn hp1.le]
  · have hr1 : r ≠ 1 := fun h ↦ hε0 (by linarith [(div_eq_one_iff_eq hb.ne').mp h])
    have hp3_pos : 0 < p - 3 := by
      rw [hp3]
      exact div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)) (by linarith)) hrpos
    nlinarith [sq_nonneg (1 - Real.cos k), mul_nonneg hpm1.le hcos_nn, mul_pos hp3_pos hp1]

private lemma exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let r : ℝ := ‖z‖
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [show r = ‖z‖ from rfl, Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_le : |z.re| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg z), sq_abs, hr_sq]; nlinarith [sq_nonneg z.im]
  let a : ℝ := Real.sqrt ((r + z.re) / 2); let b : ℝ := Real.sqrt ((r - z.re) / 2)
  have ha : a ^ 2 = (r + z.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).1])
  have hb : b ^ 2 = (r - z.re) / 2 := Real.sq_sqrt (by linarith [(abs_le.mp hre_le).2])
  have hab : 2 * a * b = |z.im| := by
    rw [← sq_eq_sq₀ (by positivity : 0 ≤ 2 * a * b) (abs_nonneg _), sq_abs]
    have : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, ha, hb]; linarith [hr_sq]
  refine ⟨⟨a, if 0 ≤ z.im then b else -b⟩, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]; split_ifs <;> nlinarith [ha, hb]
  · simp only [sq, Complex.mul_im]
    split_ifs with him
    · linarith [abs_of_nonneg him, hab]
    · linarith [abs_of_neg (lt_of_not_ge him), hab]

private lemma exists_eigvec_fin2 {P : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ}
    (hchar : lam ^ 2 - Matrix.trace P * lam + P.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ P *ᵥ v = lam • v := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := P - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, mul_one, mul_zero, sub_zero, Fin.reduceEq]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hchar; linear_combination hchar
  have hmul : ∀ v : Fin 2 → ℂ, M *ᵥ v = 0 → P *ᵥ v = lam • v := fun v hv ↦ by
    ext i; have hi := congrFun hv i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply, Pi.smul_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero] at hi ⊢
      linear_combination hi
  by_cases hr0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], fun h0 ↦ ?_, hmul _ ?_⟩
    · rw [vec2_zero_iff] at h0
      rcases hr0 with h | h
      · exact h h0.2
      · exact h (neg_eq_zero.mp h0.1)
    · ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linear_combination hdet
  · push Not at hr0
    by_cases hr1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
    · refine ⟨![-M 1 1, M 1 0], fun h0 ↦ ?_, hmul _ ?_⟩
      · rw [vec2_zero_iff] at h0
        rcases hr1 with h | h
        · exact h h0.2
        · exact h (neg_eq_zero.mp h0.1)
      · ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          simp [hr0.1, hr0.2]
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
    · push Not at hr1
      refine ⟨![1, 0], fun h0 ↦ by have := congrFun h0 0; simp at this, hmul _ ?_⟩
      ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        simp [hr0.1, hr0.2, hr1.1, hr1.2]

/-- For $b > 0$, $b + \varepsilon > 0$, $k \in [-\pi, \pi)$, and $k \ne 0$ or $\varepsilon \ne 0$,
$P(b, \varepsilon, k)$ has two distinct eigenvalues $\lambda_1, \lambda_2$ with
$0 < |\lambda_1| < 1 < |\lambda_2|$ and $\lambda_1 \lambda_2 = e^{-2ik}$. -/
theorem propMatI_eigenvalues {b ε : ℝ} (hb : 0 < b) (hbe : 0 < b + ε) {k : ℝ}
    (hk : k ∈ Set.Ico (-Real.pi) Real.pi) (hne : k ≠ 0 ∨ ε ≠ 0) :
    ∃ lam₁ lam₂ : ℂ, ∃ v₁ v₂ : Fin 2 → ℂ, lam₁ ≠ lam₂ ∧ 0 < ‖lam₁‖ ∧ ‖lam₁‖ < 1 ∧ 1 < ‖lam₂‖ ∧
      lam₁ * lam₂ = Complex.exp (-2 * Complex.I * (k : ℂ)) ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      propMatI b ε (k : ℂ) *ᵥ v₁ = lam₁ • v₁ ∧ propMatI b ε (k : ℂ) *ᵥ v₂ = lam₂ • v₂ := by
  set P := propMatI b ε (k : ℂ); set T := Matrix.trace P; set D := Matrix.det P
  have hD : D = Complex.exp (-2 * Complex.I * (k : ℂ)) := det_propMatI hb.ne' hbe.ne' (k : ℂ)
  have hnormD : ‖D‖ = 1 := by
    rw [hD, show -2 * Complex.I * (k : ℂ) = (((-2 * k : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hTnorm : 2 < ‖T‖ := lt_of_lt_of_le (two_lt_re_trace_propMatI hb hbe hk hne)
    (Complex.re_le_norm T)
  obtain ⟨Δ, hΔ⟩ := exists_sq_eq_complex (T ^ 2 - 4 * D)
  set μ₁ := (T - Δ) / 2; set μ₂ := (T + Δ) / 2
  have hsum : μ₁ + μ₂ = T := by dsimp [μ₁, μ₂]; ring
  have hprod : μ₁ * μ₂ = D := by dsimp [μ₁, μ₂]; linear_combination -hΔ / 4
  have hnp : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, hnormD]
  have h1p : 0 < ‖μ₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero, zero_mul] at hnp; norm_num at hnp
  have h2p : 0 < ‖μ₂‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, norm_zero, mul_zero] at hnp; norm_num at hnp
  have hne1 : ‖μ₁‖ ≠ 1 := fun h1 ↦ by
    have h2 : ‖μ₂‖ = 1 := by rw [h1, one_mul] at hnp; exact hnp
    linarith [show ‖T‖ ≤ ‖μ₁‖ + ‖μ₂‖ from hsum ▸ norm_add_le μ₁ μ₂]
  have hchar1 : μ₁ ^ 2 - T * μ₁ + D = 0 := by linear_combination -hprod + μ₁ * hsum
  have hchar2 : μ₂ ^ 2 - T * μ₂ + D = 0 := by linear_combination -hprod + μ₂ * hsum
  obtain ⟨w₁, hw₁_ne, hw₁⟩ := exists_eigvec_fin2 (P := P) (lam := μ₁) hchar1
  obtain ⟨w₂, hw₂_ne, hw₂⟩ := exists_eigvec_fin2 (P := P) (lam := μ₂) hchar2
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · have h2gt : 1 < ‖μ₂‖ := by nlinarith
    exact ⟨μ₁, μ₂, w₁, w₂, fun h ↦ by linarith [congrArg norm h], h1p, hlt, h2gt,
      hprod.trans hD, hw₁_ne, hw₂_ne, hw₁, hw₂⟩
  · have h2lt : ‖μ₂‖ < 1 := by nlinarith
    exact ⟨μ₂, μ₁, w₂, w₁, fun h ↦ by linarith [congrArg norm h], h2p, h2lt, hgt,
      (mul_comm μ₂ μ₁).trans (hprod.trans hD), hw₂_ne, hw₁_ne, hw₂, hw₁⟩

private lemma mulVec_pow_eig {P : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ} {v : Fin 2 → ℂ}
    (h : P *ᵥ v = lam • v) (m : ℕ) : P ^ m *ᵥ v = (lam ^ m) • v := by
  induction m with
  | zero => simp [Matrix.one_mulVec]
  | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul,
      mul_comm, pow_succ']

private lemma eigenvec_det_ne_zero {P : Matrix (Fin 2) (Fin 2) ℂ} {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hne : lam₁ ≠ lam₂) (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0)
    (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂) :
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  intro hd
  have hcomb : ∀ a b : ℂ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    have h1 : P *ᵥ (a • v₁ + b • v₂) = 0 := by rw [hab, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig1, heig2] at h1
    have h2 : (b * (lam₂ - lam₁)) • v₂ = 0 := by
      calc (b * (lam₂ - lam₁)) • v₂
          = (a • (lam₁ • v₁) + b • (lam₂ • v₂)) - lam₁ • (a • v₁ + b • v₂) := by
            ext i; simp; ring
        _ = 0 := by rw [h1, hab, smul_zero, sub_zero]
    rcases smul_eq_zero.mp h2 with hbl | hv20
    · have hb0 : b = 0 := (mul_eq_zero.mp hbl).resolve_right (sub_ne_zero.mpr hne.symm)
      rw [hb0, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hv1, hb0⟩
    · exact absurd hv20 hv2
  have hr0 : v₂ 0 • v₁ + (-v₁ 0) • v₂ = 0 := by
    ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -hd
  have hr1 : v₂ 1 • v₁ + (-v₁ 1) • v₂ = 0 := by
    ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hd
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  apply hv2; ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  exacts [(hcomb _ _ hr0).1, (hcomb _ _ hr1).1]

private lemma expand_in_eigenbasis {P : Matrix (Fin 2) (Fin 2) ℂ} {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hne : lam₁ ≠ lam₂) (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0)
    (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂) (w : Fin 2 → ℂ) :
    ∃ c₁ c₂ : ℂ, w = c₁ • v₁ + c₂ • v₂ := by
  have hd := eigenvec_det_ne_zero hne hv1 hv2 heig1 heig2
  refine ⟨(w 0 * v₂ 1 - w 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0),
    (v₁ 0 * w 1 - v₁ 1 * w 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0), ?_⟩
  ext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]; ring

/-- Forward powers $P^m w \to 0$ if and only if $w$ lies in the contracting eigenspace
$\mathbb{C} v_1$. -/
theorem matrix_pow_tendsto_zero_iff (P : Matrix (Fin 2) (Fin 2) ℂ) {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hne : lam₁ ≠ lam₂) (h1 : ‖lam₁‖ < 1) (h2 : 1 < ‖lam₂‖)
    (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂)
    (w : Fin 2 → ℂ) :
    Tendsto (fun m : ℕ ↦ ‖P ^ m *ᵥ w‖) atTop (𝓝 0) ↔ ∃ c : ℂ, w = c • v₁ := by
  constructor
  · intro htend
    obtain ⟨c₁, c₂, rfl⟩ := expand_in_eigenbasis hne hv1 hv2 heig1 heig2 w
    have hc2 : c₂ = 0 := by
      by_contra hc2_ne
      have hpow1 : Tendsto (fun m : ℕ ↦ ‖c₁‖ * ‖lam₁‖ ^ m * ‖v₁‖) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam₁) h1).const_mul
          ‖c₁‖).mul_const ‖v₁‖)
      have hsum : Tendsto (fun m : ℕ ↦ ‖P ^ m *ᵥ (c₁ • v₁ + c₂ • v₂)‖ +
          ‖c₁‖ * ‖lam₁‖ ^ m * ‖v₁‖) atTop (𝓝 0) := by simpa using htend.add hpow1
      have hlb : ∀ m : ℕ, ‖c₂‖ * ‖v₂‖ ≤
          ‖P ^ m *ᵥ (c₁ • v₁ + c₂ • v₂)‖ + ‖c₁‖ * ‖lam₁‖ ^ m * ‖v₁‖ := fun m ↦ by
        have hdecomp : P ^ m *ᵥ (c₁ • v₁ + c₂ • v₂) =
            (c₁ * lam₁ ^ m) • v₁ + (c₂ * lam₂ ^ m) • v₂ := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            mulVec_pow_eig heig1 m, mulVec_pow_eig heig2 m, smul_smul, smul_smul]
        have htri : ‖(c₂ * lam₂ ^ m) • v₂‖ ≤
            ‖P ^ m *ᵥ (c₁ • v₁ + c₂ • v₂)‖ + ‖(c₁ * lam₁ ^ m) • v₁‖ := by
          rw [show (c₂ * lam₂ ^ m) • v₂ = P ^ m *ᵥ (c₁ • v₁ + c₂ • v₂) - (c₁ * lam₁ ^ m) • v₁ by
            rw [hdecomp]; abel]
          exact norm_sub_le _ _
        have hm2 : ‖c₂‖ * ‖v₂‖ ≤ ‖(c₂ * lam₂ ^ m) • v₂‖ := by
          rw [norm_smul, norm_mul, norm_pow]
          nlinarith [one_le_pow₀ (n := m) h2.le, mul_nonneg (norm_nonneg c₂) (norm_nonneg v₂)]
        have hm1 : ‖(c₁ * lam₁ ^ m) • v₁‖ = ‖c₁‖ * ‖lam₁‖ ^ m * ‖v₁‖ := by
          rw [norm_smul, norm_mul, norm_pow]
        linarith
      linarith [ge_of_tendsto hsum (Filter.Eventually.of_forall hlb),
        mul_pos (norm_pos_iff.mpr hc2_ne) (norm_pos_iff.mpr hv2)]
    exact ⟨c₁, by simp [hc2]⟩
  · rintro ⟨c, rfl⟩
    have hform : (fun m : ℕ ↦ ‖P ^ m *ᵥ (c • v₁)‖) = fun m ↦ ‖c‖ * ‖v₁‖ * ‖lam₁‖ ^ m := by
      ext m; rw [Matrix.mulVec_smul, mulVec_pow_eig heig1 m, norm_smul, norm_smul, norm_pow]; ring
    rw [hform]; simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam₁) h1).const_mul (‖c‖ * ‖v₁‖))

/-- Square-summability of $\|P^m w\|^2$ holds if and only if $w$ lies in the contracting
eigenspace $\mathbb{C} v_1$. -/
theorem matrix_pow_summable_sq_iff (P : Matrix (Fin 2) (Fin 2) ℂ) {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hne : lam₁ ≠ lam₂) (h1 : ‖lam₁‖ < 1) (h2 : 1 < ‖lam₂‖)
    (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂)
    (w : Fin 2 → ℂ) :
    Summable (fun m : ℕ ↦ ‖P ^ m *ᵥ w‖ ^ 2) ↔ ∃ c : ℂ, w = c • v₁ := by
  constructor
  · intro hs
    refine (matrix_pow_tendsto_zero_iff P hne h1 h2 hv1 hv2 heig1 heig2 w).mp ?_
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt
  · rintro ⟨c, rfl⟩
    have hform : (fun m : ℕ ↦ ‖P ^ m *ᵥ (c • v₁)‖ ^ 2) =
        fun m ↦ (‖c‖ * ‖v₁‖) ^ 2 * (‖lam₁‖ ^ 2) ^ m := by
      ext m; rw [Matrix.mulVec_smul, mulVec_pow_eig heig1 m, norm_smul, norm_smul, norm_pow]; ring
    rw [hform]; exact (summable_geometric_of_lt_one (sq_nonneg _)
      (by nlinarith [norm_nonneg lam₁])).mul_left _

/-- Invertibility of a $2 \times 2$ complex matrix admitting two distinct nonzero eigenvalues
with nonzero eigenvectors. -/
theorem isUnit_det_of_eigenpairs (P : Matrix (Fin 2) (Fin 2) ℂ) {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (hne : lam₁ ≠ lam₂) (hlam1 : lam₁ ≠ 0) (hlam2 : lam₂ ≠ 0)
    (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂) :
    IsUnit P.det := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then lam₁ else if i = 1 ∧ j = 1 then lam₂ else 0
  have hPV : P * V = V * D := by
    ext i j; rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, V, D, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun heig1 i
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, V, D, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, Fin.reduceEq]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congrFun heig2 i
  have hdetV : V.det ≠ 0 := fun h ↦ eigenvec_det_ne_zero hne hv1 hv2 heig1 heig2 (by
    rw [Matrix.det_fin_two] at h
    simp only [V, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h
    linear_combination h)
  have hdetD : D.det = lam₁ * lam₂ := by rw [Matrix.det_fin_two]; simp [D]
  have hmul : P.det * V.det = V.det * (lam₁ * lam₂) := by
    rw [← Matrix.det_mul, hPV, Matrix.det_mul, hdetD]
  exact Ne.isUnit fun hP0 ↦ mul_ne_zero hlam1 hlam2
    (mul_left_cancel₀ hdetV (by rw [← hmul, hP0, zero_mul, mul_zero]))

/-- $\ell^2$ and zero-decay characterization for powers of $P$ and $P^{-1}$. -/
theorem propMatI_l2_decay_iff (P : Matrix (Fin 2) (Fin 2) ℂ) {lam₁ lam₂ : ℂ}
    {v₁ v₂ : Fin 2 → ℂ} (h1pos : 0 < ‖lam₁‖) (h1lt : ‖lam₁‖ < 1) (h2gt : 1 < ‖lam₂‖)
    (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (heig1 : P *ᵥ v₁ = lam₁ • v₁) (heig2 : P *ᵥ v₂ = lam₂ • v₂)
    (w : Fin 2 → ℂ) :
    ((Summable (fun m : ℕ ↦ ‖P ^ m *ᵥ w‖ ^ 2) ↔ ∃ c : ℂ, w = c • v₁) ∧
      (Tendsto (fun m : ℕ ↦ ‖P ^ m *ᵥ w‖) atTop (𝓝 0) ↔ ∃ c : ℂ, w = c • v₁)) ∧
    ((Summable (fun m : ℕ ↦ ‖(P⁻¹) ^ m *ᵥ w‖ ^ 2) ↔ ∃ c : ℂ, w = c • v₂) ∧
      (Tendsto (fun m : ℕ ↦ ‖(P⁻¹) ^ m *ᵥ w‖) atTop (𝓝 0) ↔ ∃ c : ℂ, w = c • v₂)) := by
  have hne : lam₁ ≠ lam₂ := fun h ↦ by linarith [congrArg norm h]
  have hlam1 : lam₁ ≠ 0 := norm_pos_iff.mp h1pos
  have hlam2 : lam₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hP := isUnit_det_of_eigenpairs P hne hlam1 hlam2 hv1 hv2 heig1 heig2
  have hinv1 : P⁻¹ *ᵥ v₁ = lam₁⁻¹ • v₁ := by
    calc P⁻¹ *ᵥ v₁ = P⁻¹ *ᵥ (lam₁⁻¹ • (P *ᵥ v₁)) := by rw [heig1, smul_smul, inv_mul_cancel₀ hlam1,
          one_smul]
      _ = lam₁⁻¹ • ((P⁻¹ * P) *ᵥ v₁) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = lam₁⁻¹ • v₁ := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
  have hinv2 : P⁻¹ *ᵥ v₂ = lam₂⁻¹ • v₂ := by
    calc P⁻¹ *ᵥ v₂ = P⁻¹ *ᵥ (lam₂⁻¹ • (P *ᵥ v₂)) := by rw [heig2, smul_smul, inv_mul_cancel₀ hlam2,
          one_smul]
      _ = lam₂⁻¹ • ((P⁻¹ * P) *ᵥ v₂) := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = lam₂⁻¹ • v₂ := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
  have hne_inv : lam₂⁻¹ ≠ lam₁⁻¹ := fun h ↦ hne (inv_injective h.symm)
  have h2inv : ‖lam₂⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h2gt
  have h1inv : 1 < ‖lam₁⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ h1pos).mpr h1lt
  exact ⟨⟨matrix_pow_summable_sq_iff P hne h1lt h2gt hv1 hv2 heig1 heig2 w,
      matrix_pow_tendsto_zero_iff P hne h1lt h2gt hv1 hv2 heig1 heig2 w⟩,
    ⟨matrix_pow_summable_sq_iff P⁻¹ hne_inv h2inv h1inv hv2 hv1 hinv2 hinv1 w,
      matrix_pow_tendsto_zero_iff P⁻¹ hne_inv h2inv h1inv hv2 hv1 hinv2 hinv1 w⟩⟩

end Papers.arxiv_2504_09565

end
