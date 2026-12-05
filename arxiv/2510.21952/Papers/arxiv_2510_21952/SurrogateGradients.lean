module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Operator Sequential Nesting and Sanger Surrogate Gradients

This module formalizes the Fréchet derivatives of the operator sequential nesting and Sanger
surrogate objectives, together with the stop-gradient mismatch in the literal Sanger
surrogate formula and its detached repair:

1. Diagonal equivalence `opOmmSeqSurrogate_self`
   (`\mathcal{L}_{\mathrm{omm}}^{\mathsf{seq}}(f, f) = \mathcal{L}_{\mathrm{omm}}^{(1)}(f)`) and
   exactness of the columnwise Fréchet derivative with respect to `f_i`
   (`hasFDerivAt_opOmmSeqSurrogate_update`).
2. Stop-gradient discrepancy: exact Fréchet derivative of the literal Sanger surrogate
   `opOmmSangerSurrogate` (`hasFDerivAt_opOmmSangerSurrogate_update`), showing the `-4 T f_i`
   factor versus `-2 T f_i` and proving `opOmmSangerSurrogate_grad_ne_sanger` whenever
   `T (f i) ≠ 0`.
3. Repaired detached Sanger surrogate `opOmmSangerDetachedSurrogate`, diagonal agreement
   (`opOmmSangerDetachedSurrogate_self`), and recovery of the exact Sanger update direction
   (`hasFDerivAt_opOmmSangerDetachedSurrogate_update`).

All declarations live in `namespace Papers.«arxiv-2510.21952»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.21952».opOmmSeqSurrogate_self`,
  `Papers.«arxiv-2510.21952».hasFDerivAt_opOmmSeqSurrogate_update`: sequential nesting surrogate
  equivalence and columnwise Fréchet derivative.
* `Papers.«arxiv-2510.21952».hasFDerivAt_opOmmSangerSurrogate_update`,
  `Papers.«arxiv-2510.21952».opOmmSangerSurrogate_grad_ne_sanger`: `-4` vs `-2` stop-gradient
  discrepancy in the literal Sanger surrogate formula.
* `Papers.«arxiv-2510.21952».opOmmSangerDetachedSurrogate`,
  `Papers.«arxiv-2510.21952».opOmmSangerDetachedSurrogate_def`,
  `Papers.«arxiv-2510.21952».opOmmSangerDetachedSurrogate_self`,
  `Papers.«arxiv-2510.21952».hasFDerivAt_opOmmSangerDetachedSurrogate_update`: repaired detached
  Sanger surrogate matching the PyTorch pseudocode.

## Source correspondence

Formalizes `neurips_2025.tex` (`arXiv:2510.21952v1`), Section
2.3.1 (`eq:omm_seq_surrogate`) and Appendix B.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Operator Sequential Nesting and Sanger Surrogates -/

section OperatorGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nominal equivalence of the sequential nesting surrogate objective on the diagonal `fSg = f`:
`\mathcal{L}_{\mathrm{omm}}^{\mathsf{seq}}(f, f) = \mathcal{L}_{\mathrm{omm}}^{(1)}(f)`. -/
theorem opOmmSeqSurrogate_self {k : ℕ} (T : H →ₗ[ℝ] H) (f : Fin k → H) :
    opOmmSeqSurrogate T f f = opOmmOneObj T f := by
  rw [opOmmSeqSurrogate_def, opOmmOneObj_def, seqSecondMoment_self, seqSecondMoment_self]

/-- Repaired detached Sanger surrogate objective `\mathcal{L}_{\mathrm{omm}}^{\mathsf{sanger}}`:
detaching `T \circ fSg` inside `-2 \mathrm{tr}(M[f, T f_{\mathrm{sg}}])` matches the PyTorch
implementation and eliminates the `-4` vs `-2` discrepancy. -/
def opOmmSangerDetachedSurrogate {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) : ℝ :=
  -2 * (secondMoment f (T ∘ fSg)).trace +
    (seqSecondMoment f fSg f fSg * secondMoment fSg (T ∘ fSg)).trace

/-- Definitional unfolding for `opOmmSangerDetachedSurrogate`. -/
theorem opOmmSangerDetachedSurrogate_def {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) :
    opOmmSangerDetachedSurrogate T f fSg =
      -2 * (secondMoment f (T ∘ fSg)).trace +
        (seqSecondMoment f fSg f fSg * secondMoment fSg (T ∘ fSg)).trace :=
  (rfl)

/-- On the diagonal `fSg = f`, `opOmmSangerDetachedSurrogate` equals `opOmmOneObj`. -/
theorem opOmmSangerDetachedSurrogate_self {k : ℕ} (T : H →ₗ[ℝ] H) (f : Fin k → H) :
    opOmmSangerDetachedSurrogate T f f = opOmmOneObj T f := by
  rw [opOmmSangerDetachedSurrogate_def, opOmmOneObj_def, seqSecondMoment_self]

private lemma hasFDerivAt_inner_right_const (y x₀ : H) :
    HasFDerivAt (fun x : H ↦ ⟪x, y⟫_ℝ) (innerSL ℝ y) x₀ := by
  refine ((innerSL ℝ y).hasFDerivAt (x := x₀)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ real_inner_comm y x)

private lemma hasFDerivAt_inner_left_const (y x₀ : H) :
    HasFDerivAt (fun x : H ↦ ⟪y, x⟫_ℝ) (innerSL ℝ y) x₀ :=
  (innerSL ℝ y).hasFDerivAt (x := x₀)

private lemma hasFDerivAt_inner_self (x₀ : H) :
    HasFDerivAt (fun x : H ↦ ⟪x, x⟫_ℝ) (innerSL ℝ ((2 : ℝ) • x₀)) x₀ := by
  have h := (hasFDerivAt_id x₀).inner ℝ (hasFDerivAt_id x₀)
  refine h.congr_fderiv ?_
  ext y
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, coe_innerSL_apply, real_inner_smul_left, id_eq]
  rw [real_inner_comm y x₀]
  ring

private lemma hasFDerivAt_inner_self_symm {T : H →L[ℝ] H}
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (x₀ : H) :
    HasFDerivAt (fun x : H ↦ ⟪x, T x⟫_ℝ) (innerSL ℝ ((2 : ℝ) • T x₀)) x₀ := by
  have h := (hasFDerivAt_id x₀).inner ℝ T.hasFDerivAt
  refine h.congr_fderiv ?_
  ext y
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, coe_innerSL_apply, real_inner_smul_left, id_eq]
  have hsym : ⟪x₀, T y⟫_ℝ = ⟪T x₀, y⟫_ℝ := (hT x₀ y).symm
  rw [hsym, real_inner_comm y (T x₀)]
  ring

private lemma seqSecondMoment_le_le {k : ℕ} (f f' g g' : Fin k → H) {i a b : Fin k}
    (hf : ∀ x ≠ i, f' x = f x) (hg : ∀ x ≠ i, g' x = g x) (ha : a ≤ i) (hb : b ≤ i) :
    seqSecondMoment f' f g' g a b = ⟪f' a, g' b⟫_ℝ := by
  simp only [seqSecondMoment_apply]
  split_ifs with heq hlt
  · rfl
  · rw [hf a (ne_of_lt (lt_of_lt_of_le hlt hb))]
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    rw [hg b (ne_of_lt (lt_of_lt_of_le hba ha))]

private lemma seqSecondMoment_gt {k : ℕ} (f f' g g' : Fin k → H) {i a b : Fin k}
    (hf : ∀ x ≠ i, f' x = f x) (hg : ∀ x ≠ i, g' x = g x) (hgt : ¬ (a ≤ i ∧ b ≤ i)) :
    seqSecondMoment f' f g' g a b = ⟪f a, g b⟫_ℝ := by
  simp only [not_and_or, not_le] at hgt
  simp only [seqSecondMoment_apply]
  rcases hgt with ha | hb
  · rw [hf a ha.ne']
    split_ifs with heq hlt
    · rw [hg b (heq ▸ ha).ne']
    · rw [hg b (lt_trans ha hlt).ne']
    · rfl
  · rw [hg b hb.ne']
    split_ifs with heq hlt
    · rw [hf a (heq ▸ hb).ne']
    · rfl
    · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      rw [hf a (lt_trans hb hba).ne']

private lemma opOmmSeqSurrogate_update_sub_prefix_const {k : ℕ} (T : H →ₗ[ℝ] H)
    (f : Fin k → H) (i : Fin k) (v : H) :
    opOmmSeqSurrogate T (Function.update f i v) f -
      opOmmOneObj T (fun j : Fin (i.1 + 1) ↦ Function.update f i v (Fin.castLE i.2 j)) =
      opOmmSeqSurrogate T f f -
        opOmmOneObj T (fun j : Fin (i.1 + 1) ↦ f (Fin.castLE i.2 j)) := by
  let g := Function.update f i v
  have hg_ne : ∀ x ≠ i, g x = f x := fun x hx ↦ Function.update_of_ne hx v f
  have hTg_ne : ∀ x ≠ i, (T ∘ g) x = (T ∘ f) x := fun x hx ↦ congrArg T (hg_ne x hx)
  have himg1 : Finset.univ.filter (fun a : Fin k ↦ a ≤ i) =
      Finset.image (Fin.castLE i.2) Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ha ↦ ⟨⟨a.1, Nat.lt_succ_of_le ha⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_of_lt_succ j.2⟩
  have himg2 : Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≤ i ∧ p.2 ≤ i) =
      Finset.image (fun p : Fin (i.1 + 1) × Fin (i.1 + 1) ↦
        (Fin.castLE i.2 p.1, Fin.castLE i.2 p.2)) Finset.univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨(⟨a.1, Nat.lt_succ_of_le ha⟩, ⟨b.1, Nat.lt_succ_of_le hb⟩),
      Fin.ext rfl, Fin.ext rfl⟩, fun ⟨⟨j, l⟩, hj, hl⟩ ↦ ⟨hj ▸ Nat.le_of_lt_succ j.2,
      hl ▸ Nat.le_of_lt_succ l.2⟩⟩
  have htr_diff (w : Fin k → H) (hw : ∀ x ≠ i, w x = f x) :
      (seqSecondMoment w f (T ∘ w) (T ∘ f)).trace -
        (secondMoment (fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j))
          (T ∘ fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j))).trace =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ a ≤ i), ⟪f a, T (f a)⟫_ℝ := by
    simp only [Matrix.trace, Matrix.diag_apply, seqSecondMoment_apply, secondMoment_apply,
      Function.comp_apply, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin k ↦ a ≤ i),
      himg1, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective i.2 h)]
    have hr : ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ a ≤ i), ⟪w a, T (w a)⟫_ℝ =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ ¬ a ≤ i), ⟪f a, T (f a)⟫_ℝ :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [hw a (lt_of_not_ge (Finset.mem_filter.mp ha).2).ne']
    rw [hr]
    ring
  have hprod_diff (w : Fin k → H) (hw : ∀ x ≠ i, w x = f x) :
      (seqSecondMoment w f w f * seqSecondMoment w f (T ∘ w) (T ∘ f)).trace -
        (secondMoment (fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j))
          (fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j)) *
          secondMoment (fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j))
            (T ∘ fun j : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 j))).trace =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ ¬ (p.1 ≤ i ∧ p.2 ≤ i)),
          ⟪f p.1, f p.2⟫_ℝ * ⟪f p.2, T (f p.1)⟫_ℝ := by
    have hTw : ∀ x ≠ i, (T ∘ w) x = (T ∘ f) x := fun x hx ↦ congrArg T (hw x hx)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin k × Fin k ↦ p.1 ≤ i ∧ p.2 ≤ i)]
    have hl :
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≤ i ∧ p.2 ≤ i),
          seqSecondMoment w f w f p.1 p.2 * seqSecondMoment w f (T ∘ w) (T ∘ f) p.2 p.1 =
        ∑ j : Fin (i.1 + 1), ∑ l : Fin (i.1 + 1),
          secondMoment (fun m : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 m))
            (fun m : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 m)) j l *
          secondMoment (fun m : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 m))
            (T ∘ fun m : Fin (i.1 + 1) ↦ w (Fin.castLE i.2 m)) l j := by
      rw [himg2, Finset.sum_image, Fintype.sum_prod_type]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hj : Fin.castLE i.2 j ≤ i := Nat.le_of_lt_succ j.2
        have hl : Fin.castLE i.2 l ≤ i := Nat.le_of_lt_succ l.2
        rw [seqSecondMoment_le_le f w f w hw hw hj hl,
          seqSecondMoment_le_le f w (T ∘ f) (T ∘ w) hw hTw hl hj]
        simp only [secondMoment_apply, Function.comp_apply]
      · rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨Fin.castLE_injective i.2 h.1, Fin.castLE_injective i.2 h.2⟩
    have hr :
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ ¬ (p.1 ≤ i ∧ p.2 ≤ i)),
          seqSecondMoment w f w f p.1 p.2 * seqSecondMoment w f (T ∘ w) (T ∘ f) p.2 p.1 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ ¬ (p.1 ≤ i ∧ p.2 ≤ i)),
          ⟪f p.1, f p.2⟫_ℝ * ⟪f p.2, T (f p.1)⟫_ℝ :=
      Finset.sum_congr rfl fun ⟨a, b⟩ hp ↦ by
        have h1 : ¬ (a ≤ i ∧ b ≤ i) := (Finset.mem_filter.mp hp).2
        have h2 : ¬ (b ≤ i ∧ a ≤ i) := fun ⟨hb, ha⟩ ↦ h1 ⟨ha, hb⟩
        rw [seqSecondMoment_gt f w f w hw hw h1, seqSecondMoment_gt f w (T ∘ f) (T ∘ w) hw hTw h2]
        rfl
    rw [hl, hr]
    ring
  rw [opOmmSeqSurrogate_def, opOmmOneObj_def, opOmmSeqSurrogate_def, opOmmOneObj_def]
  have h1 := htr_diff g hg_ne
  have h2 := htr_diff f (fun _ _ ↦ rfl)
  have h3 := hprod_diff g hg_ne
  have h4 := hprod_diff f (fun _ _ ↦ rfl)
  linear_combination -2 * h1 + h3 - (-2 * h2 + h4)

private lemma hasFDerivAt_seqSecondMoment_mul_const_trace [CompleteSpace H] {k : ℕ}
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (f : Fin k → H) (i : Fin k) :
    HasFDerivAt
      (fun v : H ↦
        (seqSecondMoment (Function.update f i v) f (Function.update f i v) f *
          secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace)
      (innerSL ℝ ((2 : ℝ) •
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b))
      (f i) := by
  have hTsym : (T : H →ₗ[ℝ] H).IsSymmetric := hT.isSymmetric
  have heq :
      (fun v : H ↦
        (seqSecondMoment (Function.update f i v) f (Function.update f i v) f *
          secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace) =
      fun v : H ↦ ∑ p : Fin k × Fin k,
        seqSecondMoment (Function.update f i v) f (Function.update f i v) f p.1 p.2 *
          ⟪f p.2, T (f p.1)⟫_ℝ := by
    ext v
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMoment_apply,
      Function.comp_apply, Fintype.sum_prod_type]
    rfl
  rw [heq]
  let termDeriv : Fin k × Fin k → H := fun p ↦
    if p.1 = i ∧ p.2 = i then ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i
    else if p.1 < i ∧ p.2 = i then ⟪f i, T (f p.1)⟫_ℝ • f p.1
    else if p.1 = i ∧ p.2 < i then ⟪f p.2, T (f i)⟫_ℝ • f p.2
    else 0
  have hterm (p : Fin k × Fin k) :
      HasFDerivAt
        (fun v : H ↦
          seqSecondMoment (Function.update f i v) f (Function.update f i v) f p.1 p.2 *
            ⟪f p.2, T (f p.1)⟫_ℝ)
        (innerSL ℝ (termDeriv p)) (f i) := by
    rcases p with ⟨a, b⟩
    by_cases hai : a = i <;> by_cases hbi : b = i
    · subst a; subst b
      have htd : termDeriv (i, i) = ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i := by simp [termDeriv]
      have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
          (Function.update f i v) f i i * ⟪f i, T (f i)⟫_ℝ) =
          fun v : H ↦ ⟪v, v⟫_ℝ * ⟪f i, T (f i)⟫_ℝ := by
        ext v; simp [seqSecondMoment_apply]
      rw [htd, h1]
      refine ((hasFDerivAt_inner_self (f i)).mul_const ⟪f i, T (f i)⟫_ℝ).congr_fderiv ?_
      ext y
      simp only [FunLike.coe_smul, Pi.smul_apply, coe_innerSL_apply, real_inner_smul_left,
        smul_eq_mul]
      ring
    · subst a
      by_cases hba : b < i
      · have htd : termDeriv (i, b) = ⟪f b, T (f i)⟫_ℝ • f b := by
          simp [termDeriv, hbi, hba]
        have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
            (Function.update f i v) f i b * ⟪f b, T (f i)⟫_ℝ) =
            fun v : H ↦ ⟪v, f b⟫_ℝ * ⟪f b, T (f i)⟫_ℝ := by
          ext v; simp [seqSecondMoment_apply, hba.ne', not_lt.mpr hba.le]
        rw [htd, h1]
        refine ((hasFDerivAt_inner_right_const (f b) (f i)).mul_const
          ⟪f b, T (f i)⟫_ℝ).congr_fderiv ?_
        ext y; simp [mul_comm]
      · have hib : i < b := lt_of_le_of_ne (not_lt.mp hba) (Ne.symm hbi)
        have htd : termDeriv (i, b) = 0 := by simp [termDeriv, hbi, hba]
        have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
            (Function.update f i v) f i b * ⟪f b, T (f i)⟫_ℝ) =
            fun _ : H ↦ ⟪f i, f b⟫_ℝ * ⟪f b, T (f i)⟫_ℝ := by
          ext v; simp [seqSecondMoment_apply, hib.ne, hib, Function.update_of_ne hib.ne']
        rw [htd, h1]
        simpa using hasFDerivAt_const (⟪f i, f b⟫_ℝ * ⟪f b, T (f i)⟫_ℝ) (f i)
    · subst b
      by_cases hai_lt : a < i
      · have htd : termDeriv (a, i) = ⟪f i, T (f a)⟫_ℝ • f a := by
          simp [termDeriv, hai, hai_lt]
        have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
            (Function.update f i v) f a i * ⟪f i, T (f a)⟫_ℝ) =
            fun v : H ↦ ⟪f a, v⟫_ℝ * ⟪f i, T (f a)⟫_ℝ := by
          ext v; simp [seqSecondMoment_apply, hai_lt.ne, hai_lt]
        rw [htd, h1]
        refine ((hasFDerivAt_inner_left_const (f a) (f i)).mul_const
          ⟪f i, T (f a)⟫_ℝ).congr_fderiv ?_
        ext y; simp [mul_comm]
      · have hia : i < a := lt_of_le_of_ne (not_lt.mp hai_lt) (Ne.symm hai)
        have htd : termDeriv (a, i) = 0 := by simp [termDeriv, hai, hai_lt]
        have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
            (Function.update f i v) f a i * ⟪f i, T (f a)⟫_ℝ) =
            fun _ : H ↦ ⟪f a, f i⟫_ℝ * ⟪f i, T (f a)⟫_ℝ := by
          ext v; simp [seqSecondMoment_apply, hia.ne', not_lt.mpr hia.le]
        rw [htd, h1]
        simpa using hasFDerivAt_const (⟪f a, f i⟫_ℝ * ⟪f i, T (f a)⟫_ℝ) (f i)
    · have htd : termDeriv (a, b) = 0 := by simp [termDeriv, hai, hbi]
      have h1 : (fun v : H ↦ seqSecondMoment (Function.update f i v) f
          (Function.update f i v) f a b * ⟪f b, T (f a)⟫_ℝ) =
          fun _ : H ↦ ⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ := by
        ext v; simp only [seqSecondMoment_apply]
        split_ifs <;> simp [Function.update_of_ne hai, Function.update_of_ne hbi]
      rw [htd, h1]
      simpa using hasFDerivAt_const (⟪f a, f b⟫_ℝ * ⟪f b, T (f a)⟫_ℝ) (f i)
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hterm p).congr_fderiv ?_
  have hvec : ∑ p : Fin k × Fin k, termDeriv p =
      (2 : ℝ) • ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b := by
    rw [Fintype.sum_prod_type]
    have hsplit_sum :
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b =
          ⟪f i, T (f i)⟫_ℝ • f i +
            ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b < i), ⟪f b, T (f i)⟫_ℝ • f b := by
      have hpart : Finset.univ.filter (fun b : Fin k ↦ b ≤ i) =
          insert i (Finset.univ.filter (fun b : Fin k ↦ b < i)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_lt_or_eq, or_comm]
      rw [hpart, Finset.sum_insert (by simp)]
    have hrow : ∑ b : Fin k, termDeriv (i, b) =
        ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i +
          ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b < i), ⟪f b, T (f i)⟫_ℝ • f b := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : termDeriv (i, i) = ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i := by simp [termDeriv]
      rw [hdiag]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun b : Fin k ↦ b < i)]
      have hz : ∑ b ∈ (Finset.univ.erase i).filter (fun b : Fin k ↦ ¬ b < i),
          termDeriv (i, b) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
          simp [termDeriv, hb.1, hb.2]
      have hflt : (Finset.univ.erase i).filter (fun b : Fin k ↦ b < i) =
          Finset.univ.filter (fun b : Fin k ↦ b < i) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
      rw [hz, add_zero, hflt]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hlt : b < i := (Finset.mem_filter.mp hb).2
      simp [termDeriv, hlt.ne, hlt]
    have hother : ∑ a ∈ Finset.univ.erase i, ∑ b : Fin k, termDeriv (a, b) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a < i), ⟪f a, T (f i)⟫_ℝ • f a := by
      have hcol (a : Fin k) (ha : a ≠ i) : ∑ b : Fin k, termDeriv (a, b) = termDeriv (a, i) := by
        refine Finset.sum_eq_single i (fun b _ hbi ↦ by simp [termDeriv, ha, hbi]) ?_
        intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_congr rfl fun a ha ↦ hcol a (Finset.mem_erase.mp ha).1,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun a : Fin k ↦ a < i)]
      have hz : ∑ a ∈ (Finset.univ.erase i).filter (fun a : Fin k ↦ ¬ a < i),
          termDeriv (a, i) = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha
          simp [termDeriv, ha.1, ha.2]
      have hflt : (Finset.univ.erase i).filter (fun a : Fin k ↦ a < i) =
          Finset.univ.filter (fun a : Fin k ↦ a < i) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
      rw [hz, add_zero, hflt]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hlt : a < i := (Finset.mem_filter.mp ha).2
      have hsym : ⟪f i, T (f a)⟫_ℝ = ⟪f a, T (f i)⟫_ℝ := by
        calc ⟪f i, T (f a)⟫_ℝ = ⟪T (f a), f i⟫_ℝ := real_inner_comm _ _
          _ = ⟪f a, T (f i)⟫_ℝ := hTsym (f a) (f i)
      simp [termDeriv, hlt.ne, hlt, hsym]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hrow, hother, hsplit_sum]
    module
  rw [← map_sum (innerSL ℝ (E := H)), hvec]

/-- Exactness of the operator sequential nesting surrogate gradient (`L414-L416`): for a
self-adjoint bounded linear operator `T` on a real Hilbert space, both `opOmmSeqSurrogate` and
the truncated objective `opOmmOneObj` on `f_{1:i}` have the same Fréchet derivative with respect
to `f_i`. -/
theorem hasFDerivAt_opOmmSeqSurrogate_update [CompleteSpace H] {k : ℕ}
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (f : Fin k → H) (i : Fin k) :
    let gradVec : H := (-2 : ℝ) •
      ((T (f i) - ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i),
          ⟪f b, T (f i)⟫_ℝ • f b) +
        T (f i - ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i),
          ⟪f b, f i⟫_ℝ • f b))
    HasFDerivAt (fun v : H ↦ opOmmSeqSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f)
        (innerSL ℝ gradVec) (f i) ∧
      HasFDerivAt
        (fun v : H ↦
          opOmmOneObj (T : H →ₗ[ℝ] H)
            (fun j : Fin (i.1 + 1) ↦ Function.update f i v (Fin.castLE i.2 j)))
        (innerSL ℝ gradVec) (f i) := by
  intro gradVec
  have hTsym : (T : H →ₗ[ℝ] H).IsSymmetric := hT.isSymmetric
  have hdiff_eq :
      (fun v : H ↦ opOmmSeqSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f) =
        fun v : H ↦
          opOmmOneObj (T : H →ₗ[ℝ] H)
            (fun j : Fin (i.1 + 1) ↦ Function.update f i v (Fin.castLE i.2 j)) +
          (opOmmSeqSurrogate (T : H →ₗ[ℝ] H) f f -
            opOmmOneObj (T : H →ₗ[ℝ] H) (fun j : Fin (i.1 + 1) ↦ f (Fin.castLE i.2 j))) := by
    ext v
    linarith [opOmmSeqSurrogate_update_sub_prefix_const (T : H →ₗ[ℝ] H) f i v]
  let h := fun v (j : Fin (i.1 + 1)) ↦ Function.update f i v (Fin.castLE i.2 j)
  have hlast_eq (v : H) : h v (Fin.last i.1) = v := by
    simp [h, show Fin.castLE i.2 (Fin.last i.1) = i from Fin.ext rfl]
  have hne_last {j : Fin (i.1 + 1)} (hj : j ≠ Fin.last i.1) (v : H) :
      h v j = f (Fin.castLE i.2 j) := by
    have hne : Fin.castLE i.2 j ≠ i := fun heq ↦ by
      have hv : (Fin.castLE i.2 j).1 = i.1 := congrArg Fin.val heq
      exact hj (Fin.ext hv)
    exact Function.update_of_ne hne v f
  have hexpr : (fun v : H ↦ opOmmOneObj (T : H →ₗ[ℝ] H) (h v)) =
      fun v : H ↦ -2 * ∑ j : Fin (i.1 + 1), ⟪h v j, T (h v j)⟫_ℝ +
        ∑ p : Fin (i.1 + 1) × Fin (i.1 + 1), ⟪h v p.1, h v p.2⟫_ℝ * ⟪h v p.2, T (h v p.1)⟫_ℝ := by
    ext v
    simp only [opOmmOneObj_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      secondMoment_apply, Function.comp_apply, Fintype.sum_prod_type, ContinuousLinearMap.coe_coe]
  have htr_deriv :
      HasFDerivAt (fun v : H ↦ -2 * ∑ j : Fin (i.1 + 1), ⟪h v j, T (h v j)⟫_ℝ)
        (innerSL ℝ ((-4 : ℝ) • T (f i))) (f i) := by
    have hsum : HasFDerivAt (fun v : H ↦ ∑ j : Fin (i.1 + 1), ⟪h v j, T (h v j)⟫_ℝ)
        (innerSL ℝ ((2 : ℝ) • T (f i))) (f i) := by
      have hterm (j : Fin (i.1 + 1)) :
          HasFDerivAt (fun v : H ↦ ⟪h v j, T (h v j)⟫_ℝ)
            (if j = Fin.last i.1 then innerSL ℝ ((2 : ℝ) • T (f i)) else 0) (f i) := by
        by_cases hj : j = Fin.last i.1
        · subst j
          simpa only [↓reduceIte, hlast_eq] using hasFDerivAt_inner_self_symm hTsym (f i)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
          have hc : (fun v : H ↦ ⟪h v j, T (h v j)⟫_ℝ) =
              fun _ : H ↦ ⟪f (Fin.castLE i.2 j), T (f (Fin.castLE i.2 j))⟫_ℝ := by
            ext v; rw [hne_last hj]
          rw [hc]
          simpa using hasFDerivAt_const ⟪f (Fin.castLE i.2 j), T (f (Fin.castLE i.2 j))⟫_ℝ (f i)
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
    refine (hsum.const_mul (-2 : ℝ)).congr_fderiv ?_
    ext y; simp; ring
  let qDeriv : Fin (i.1 + 1) × Fin (i.1 + 1) → H := fun p ↦
    if p.1 = Fin.last i.1 ∧ p.2 = Fin.last i.1 then
      ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i + ((2 : ℝ) * ⟪f i, f i⟫_ℝ) • T (f i)
    else if p.1 < Fin.last i.1 ∧ p.2 = Fin.last i.1 then
      ⟪f (Fin.castLE i.2 p.1), T (f i)⟫_ℝ • f (Fin.castLE i.2 p.1) +
        ⟪f (Fin.castLE i.2 p.1), f i⟫_ℝ • T (f (Fin.castLE i.2 p.1))
    else if p.1 = Fin.last i.1 ∧ p.2 < Fin.last i.1 then
      ⟪f (Fin.castLE i.2 p.2), T (f i)⟫_ℝ • f (Fin.castLE i.2 p.2) +
        ⟪f (Fin.castLE i.2 p.2), f i⟫_ℝ • T (f (Fin.castLE i.2 p.2))
    else 0
  have hq_term (p : Fin (i.1 + 1) × Fin (i.1 + 1)) :
      HasFDerivAt (fun v : H ↦ ⟪h v p.1, h v p.2⟫_ℝ * ⟪h v p.2, T (h v p.1)⟫_ℝ)
        (innerSL ℝ (qDeriv p)) (f i) := by
    rcases p with ⟨j, l⟩
    by_cases hj : j = Fin.last i.1 <;> by_cases hl : l = Fin.last i.1
    · subst j; subst l
      have hqd : qDeriv (Fin.last i.1, Fin.last i.1) =
          ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i + ((2 : ℝ) * ⟪f i, f i⟫_ℝ) • T (f i) := by
        simp [qDeriv]
      have hf1 : (fun v : H ↦ ⟪h v (Fin.last i.1), h v (Fin.last i.1)⟫_ℝ *
          ⟪h v (Fin.last i.1), T (h v (Fin.last i.1))⟫_ℝ) =
          fun v : H ↦ ⟪v, v⟫_ℝ * ⟪v, T v⟫_ℝ := by ext v; rw [hlast_eq]
      rw [hqd, hf1]
      refine ((hasFDerivAt_inner_self (f i)).mul
        (hasFDerivAt_inner_self_symm hTsym (f i))).congr_fderiv ?_
      ext y
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, coe_innerSL_apply,
        real_inner_smul_left, inner_add_left, smul_eq_mul]
      ring
    · subst j
      have hlt : l < Fin.last i.1 := Fin.lt_last_iff_ne_last.mpr hl
      have hqd : qDeriv (Fin.last i.1, l) =
          ⟪f (Fin.castLE i.2 l), T (f i)⟫_ℝ • f (Fin.castLE i.2 l) +
            ⟪f (Fin.castLE i.2 l), f i⟫_ℝ • T (f (Fin.castLE i.2 l)) := by
        simp [qDeriv, hl, hlt]
      have hf1 : (fun v : H ↦ ⟪h v (Fin.last i.1), h v l⟫_ℝ *
          ⟪h v l, T (h v (Fin.last i.1))⟫_ℝ) =
          fun v : H ↦ ⟪v, f (Fin.castLE i.2 l)⟫_ℝ * ⟪f (Fin.castLE i.2 l), T v⟫_ℝ := by
        ext v; rw [hlast_eq, hne_last hl]
      rw [hqd, hf1]
      have hd1 := hasFDerivAt_inner_right_const (f (Fin.castLE i.2 l)) (f i)
      have hd2 : HasFDerivAt (fun v : H ↦ ⟪f (Fin.castLE i.2 l), T v⟫_ℝ)
          (innerSL ℝ (T (f (Fin.castLE i.2 l)))) (f i) := by
        refine ((hasFDerivAt_inner_left_const (f (Fin.castLE i.2 l)) (T (f i))).comp (f i)
          T.hasFDerivAt).congr_fderiv ?_
        ext y; simp only [ContinuousLinearMap.comp_apply, coe_innerSL_apply]
        exact (hTsym (f (Fin.castLE i.2 l)) y).symm
      refine (hd1.mul hd2).congr_fderiv ?_
      ext y
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, coe_innerSL_apply,
        inner_add_left, real_inner_smul_left, smul_eq_mul]
      have hsym : ⟪f (Fin.castLE i.2 l), T (f i)⟫_ℝ = ⟪T (f (Fin.castLE i.2 l)), f i⟫_ℝ := by
        simpa using (hTsym (f (Fin.castLE i.2 l)) (f i)).symm
      rw [hsym, real_inner_comm (f i) (f (Fin.castLE i.2 l))]
      ring
    · subst l
      have hlt : j < Fin.last i.1 := Fin.lt_last_iff_ne_last.mpr hj
      have hqd : qDeriv (j, Fin.last i.1) =
          ⟪f (Fin.castLE i.2 j), T (f i)⟫_ℝ • f (Fin.castLE i.2 j) +
            ⟪f (Fin.castLE i.2 j), f i⟫_ℝ • T (f (Fin.castLE i.2 j)) := by
        simp [qDeriv, hj, hlt]
      have hf1 : (fun v : H ↦ ⟪h v j, h v (Fin.last i.1)⟫_ℝ *
          ⟪h v (Fin.last i.1), T (h v j)⟫_ℝ) =
          fun v : H ↦ ⟪f (Fin.castLE i.2 j), v⟫_ℝ * ⟪v, T (f (Fin.castLE i.2 j))⟫_ℝ := by
        ext v; rw [hlast_eq, hne_last hj]
      rw [hqd, hf1]
      have hd1 := hasFDerivAt_inner_left_const (f (Fin.castLE i.2 j)) (f i)
      have hd2 := hasFDerivAt_inner_right_const (T (f (Fin.castLE i.2 j))) (f i)
      refine (hd1.mul hd2).congr_fderiv ?_
      ext y
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, coe_innerSL_apply,
        inner_add_left, real_inner_smul_left, smul_eq_mul]
      have hsym : ⟪f (Fin.castLE i.2 j), T (f i)⟫_ℝ = ⟪f i, T (f (Fin.castLE i.2 j))⟫_ℝ := by
        calc ⟪f (Fin.castLE i.2 j), T (f i)⟫_ℝ
            = ⟪T (f i), f (Fin.castLE i.2 j)⟫_ℝ := real_inner_comm _ _
          _ = ⟪f i, T (f (Fin.castLE i.2 j))⟫_ℝ := hTsym (f i) (f (Fin.castLE i.2 j))
      rw [hsym]
      ring
    · have hqd : qDeriv (j, l) = 0 := by simp [qDeriv, hj, hl]
      have hf1 : (fun v : H ↦ ⟪h v j, h v l⟫_ℝ * ⟪h v l, T (h v j)⟫_ℝ) =
          fun _ : H ↦ ⟪f (Fin.castLE i.2 j), f (Fin.castLE i.2 l)⟫_ℝ *
            ⟪f (Fin.castLE i.2 l), T (f (Fin.castLE i.2 j))⟫_ℝ := by
        ext v; rw [hne_last hj, hne_last hl]
      rw [hqd, hf1]
      simpa using hasFDerivAt_const (⟪f (Fin.castLE i.2 j), f (Fin.castLE i.2 l)⟫_ℝ *
        ⟪f (Fin.castLE i.2 l), T (f (Fin.castLE i.2 j))⟫_ℝ) (f i)
  have hprefix :
      HasFDerivAt (fun v : H ↦ opOmmOneObj (T : H →ₗ[ℝ] H) (h v)) (innerSL ℝ gradVec) (f i) := by
    rw [hexpr]
    refine (htr_deriv.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦
      hq_term p)).congr_fderiv ?_
    have himg : Finset.univ.filter (fun b : Fin k ↦ b ≤ i) =
        Finset.image (Fin.castLE i.2) Finset.univ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hb ↦ ⟨⟨b.1, Nat.lt_succ_of_le hb⟩, Fin.ext rfl⟩,
        fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_of_lt_succ j.2⟩
    have hcast_sum (F : Fin k → H) :
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), F b =
          F i + ∑ j ∈ Finset.univ.filter (fun j : Fin (i.1 + 1) ↦ j < Fin.last i.1),
            F (Fin.castLE i.2 j) := by
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective i.2 h),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last i.1))]
      rw [show Fin.castLE i.2 (Fin.last i.1) = i from Fin.ext rfl]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp [Fin.lt_last_iff_ne_last]
    have hflt : Finset.univ.erase (Fin.last i.1) =
        Finset.univ.filter (fun j : Fin (i.1 + 1) ↦ j < Fin.last i.1) := by
      ext j; simp [Fin.lt_last_iff_ne_last]
    have hq_sum_eq : ∑ p : Fin (i.1 + 1) × Fin (i.1 + 1), qDeriv p =
        ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i + ((2 : ℝ) * ⟪f i, f i⟫_ℝ) • T (f i) +
          (2 : ℝ) • ∑ j ∈ Finset.univ.filter (fun j : Fin (i.1 + 1) ↦ j < Fin.last i.1),
            (⟪f (Fin.castLE i.2 j), T (f i)⟫_ℝ • f (Fin.castLE i.2 j) +
              ⟪f (Fin.castLE i.2 j), f i⟫_ℝ • T (f (Fin.castLE i.2 j))) := by
      rw [Fintype.sum_prod_type,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last i.1))]
      have hrow_last : ∑ l : Fin (i.1 + 1), qDeriv (Fin.last i.1, l) =
          ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i + ((2 : ℝ) * ⟪f i, f i⟫_ℝ) • T (f i) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin (i.1 + 1) ↦ l < Fin.last i.1),
              (⟪f (Fin.castLE i.2 l), T (f i)⟫_ℝ • f (Fin.castLE i.2 l) +
                ⟪f (Fin.castLE i.2 l), f i⟫_ℝ • T (f (Fin.castLE i.2 l))) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last i.1))]
        have hdiag : qDeriv (Fin.last i.1, Fin.last i.1) =
            ((2 : ℝ) * ⟪f i, T (f i)⟫_ℝ) • f i + ((2 : ℝ) * ⟪f i, f i⟫_ℝ) • T (f i) := by
          simp [qDeriv]
        rw [hdiag, hflt]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlt : l < Fin.last i.1 := (Finset.mem_filter.mp hl).2
        simp [qDeriv, hlt.ne, hlt]
      have hcol_other :
          ∑ j ∈ Finset.univ.erase (Fin.last i.1), ∑ l : Fin (i.1 + 1), qDeriv (j, l) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (i.1 + 1) ↦ j < Fin.last i.1),
              (⟪f (Fin.castLE i.2 j), T (f i)⟫_ℝ • f (Fin.castLE i.2 j) +
                ⟪f (Fin.castLE i.2 j), f i⟫_ℝ • T (f (Fin.castLE i.2 j))) := by
        rw [hflt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < Fin.last i.1 := (Finset.mem_filter.mp hj).2
        rw [Finset.sum_eq_single (Fin.last i.1)
          (fun l _ hl ↦ by simp [qDeriv, hlt.ne, hl]) (by simp)]
        simp [qDeriv, hlt.ne, hlt]
      rw [hrow_last, hcol_other, add_assoc]
      congr 1
      exact (two_smul ℝ _).symm
    have hvec : (-4 : ℝ) • T (f i) + ∑ p : Fin (i.1 + 1) × Fin (i.1 + 1), qDeriv p = gradVec := by
      rw [hq_sum_eq]
      dsimp only [gradVec]
      rw [map_sub, map_sum]
      simp_rw [map_smul]
      rw [hcast_sum (fun b ↦ ⟪f b, T (f i)⟫_ℝ • f b),
        hcast_sum (fun b ↦ ⟪f b, f i⟫_ℝ • T (f b)), Finset.sum_add_distrib]
      module
    rw [← map_sum (innerSL ℝ (E := H)), ← map_add (innerSL ℝ (E := H)), hvec]
  refine ⟨?_, hprefix⟩
  rw [hdiff_eq]
  exact hprefix.add_const _

/-- Source note (first part): the literal Sanger surrogate `opOmmSangerSurrogate` in the paper
differentiates the `-2 \mathrm{tr}(M[f, Tf])` term with respect to both slots, producing `-4 T f_i`
instead of `-2 T f_i`. -/
theorem hasFDerivAt_opOmmSangerSurrogate_update [CompleteSpace H] {k : ℕ}
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (f : Fin k → H) (i : Fin k) :
    HasFDerivAt (fun v : H ↦ opOmmSangerSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f)
      (innerSL ℝ ((-4 : ℝ) • T (f i) +
        (2 : ℝ) • ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i),
          ⟪f b, T (f i)⟫_ℝ • f b)) (f i) := by
  have hTsym : (T : H →ₗ[ℝ] H).IsSymmetric := hT.isSymmetric
  have h1 :
      HasFDerivAt
        (fun v : H ↦ -2 * (secondMoment (Function.update f i v)
          ((T : H →ₗ[ℝ] H) ∘ Function.update f i v)).trace)
        (innerSL ℝ ((-4 : ℝ) • T (f i))) (f i) := by
    have htr :
        (fun v : H ↦ -2 * (secondMoment (Function.update f i v)
          ((T : H →ₗ[ℝ] H) ∘ Function.update f i v)).trace) =
          fun v : H ↦ -2 * ∑ a : Fin k,
            ⟪Function.update f i v a, T (Function.update f i v a)⟫_ℝ := by
      ext v
      simp only [Matrix.trace, Matrix.diag_apply, secondMoment_apply, Function.comp_apply,
        ContinuousLinearMap.coe_coe]
    rw [htr]
    have hsum : HasFDerivAt
        (fun v : H ↦ ∑ a : Fin k, ⟪Function.update f i v a, T (Function.update f i v a)⟫_ℝ)
        (innerSL ℝ ((2 : ℝ) • T (f i))) (f i) := by
      have hterm (a : Fin k) :
          HasFDerivAt (fun v : H ↦ ⟪Function.update f i v a, T (Function.update f i v a)⟫_ℝ)
            (if a = i then innerSL ℝ ((2 : ℝ) • T (f i)) else 0) (f i) := by
        by_cases ha : a = i
        · subst a; simpa using hasFDerivAt_inner_self_symm hTsym (f i)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
          have hc : (fun v : H ↦ ⟪Function.update f i v a, T (Function.update f i v a)⟫_ℝ) =
              fun _ : H ↦ ⟪f a, T (f a)⟫_ℝ := by ext v; simp [Function.update_of_ne ha]
          rw [hc]; simpa using hasFDerivAt_const ⟪f a, T (f a)⟫_ℝ (f i)
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
    refine (hsum.const_mul (-2 : ℝ)).congr_fderiv ?_
    ext y; simp; ring
  have h2 := hasFDerivAt_seqSecondMoment_mul_const_trace hT f i
  have hdef : (fun v : H ↦ opOmmSangerSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f) =
      fun v : H ↦
        -2 * (secondMoment (Function.update f i v)
          ((T : H →ₗ[ℝ] H) ∘ Function.update f i v)).trace +
        (seqSecondMoment (Function.update f i v) f (Function.update f i v) f *
          secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace := by
    ext v; exact opOmmSangerSurrogate_def (T : H →ₗ[ℝ] H) (Function.update f i v) f
  rw [hdef]
  simpa only [map_add] using h1.fun_add h2

/-- Source note (second part): whenever `T (f i) ≠ 0`, the literal Sanger surrogate gradient
differs from the intended Sanger update direction
`-2 (T f_i - \sum_{b \le i} \langle f_b, T f_i\rangle f_b)`. -/
theorem opOmmSangerSurrogate_grad_ne_sanger [CompleteSpace H] {k : ℕ}
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (f : Fin k → H) (i : Fin k)
    (hTf : T (f i) ≠ 0) :
    fderiv ℝ (fun v : H ↦ opOmmSangerSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f) (f i) ≠
      innerSL ℝ ((-2 : ℝ) • (T (f i) -
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b)) := by
  rw [(hasFDerivAt_opOmmSangerSurrogate_update hT f i).fderiv]
  intro heq
  let S := ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b
  have hval := DFunLike.congr_fun heq (T (f i))
  simp only [coe_innerSL_apply] at hval
  have hzero : ⟪(-2 : ℝ) • T (f i), T (f i)⟫_ℝ = 0 := by
    have hdiff : ((-4 : ℝ) • T (f i) + (2 : ℝ) • S) - ((-2 : ℝ) • (T (f i) - S)) =
        (-2 : ℝ) • T (f i) := by
      module
    rw [← hdiff, inner_sub_left, hval, sub_self]
  rw [real_inner_smul_left, mul_eq_zero] at hzero
  rcases hzero with h2 | hnorm
  · norm_num at h2
  · exact hTf (inner_self_eq_zero.mp hnorm)

/-- Repaired detached Sanger surrogate: detaching `T ∘ fSg` inside the `-2 \mathrm{tr}(M[f, Tf])`
term recovers the exact Sanger update direction at `fSg = f`. -/
theorem hasFDerivAt_opOmmSangerDetachedSurrogate_update [CompleteSpace H] {k : ℕ}
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (f : Fin k → H) (i : Fin k) :
    HasFDerivAt
      (fun v : H ↦ opOmmSangerDetachedSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f)
      (innerSL ℝ ((-2 : ℝ) • (T (f i) -
        ∑ b ∈ Finset.univ.filter (fun b : Fin k ↦ b ≤ i), ⟪f b, T (f i)⟫_ℝ • f b)))
      (f i) := by
  have h1 :
      HasFDerivAt
        (fun v : H ↦ -2 * (secondMoment (Function.update f i v) ((T : H →ₗ[ℝ] H) ∘ f)).trace)
        (innerSL ℝ ((-2 : ℝ) • T (f i))) (f i) := by
    have htr :
        (fun v : H ↦ -2 * (secondMoment (Function.update f i v) ((T : H →ₗ[ℝ] H) ∘ f)).trace) =
          fun v : H ↦ -2 * ∑ a : Fin k, ⟪Function.update f i v a, T (f a)⟫_ℝ := by
      ext v
      simp only [Matrix.trace, Matrix.diag_apply, secondMoment_apply, Function.comp_apply,
        ContinuousLinearMap.coe_coe]
    rw [htr]
    have hsum : HasFDerivAt
        (fun v : H ↦ ∑ a : Fin k, ⟪Function.update f i v a, T (f a)⟫_ℝ)
        (innerSL ℝ (T (f i))) (f i) := by
      have hterm (a : Fin k) :
          HasFDerivAt (fun v : H ↦ ⟪Function.update f i v a, T (f a)⟫_ℝ)
            (if a = i then innerSL ℝ (T (f i)) else 0) (f i) := by
        by_cases ha : a = i
        · subst a; simpa using hasFDerivAt_inner_right_const (T (f i)) (f i)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
          have hc : (fun v : H ↦ ⟪Function.update f i v a, T (f a)⟫_ℝ) =
              fun _ : H ↦ ⟪f a, T (f a)⟫_ℝ := by ext v; simp [Function.update_of_ne ha]
          rw [hc]; simpa using hasFDerivAt_const ⟪f a, T (f a)⟫_ℝ (f i)
      simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hterm a
    refine (hsum.const_mul (-2 : ℝ)).congr_fderiv ?_
    ext y; simp
  have h2 := hasFDerivAt_seqSecondMoment_mul_const_trace hT f i
  have hdef :
      (fun v : H ↦ opOmmSangerDetachedSurrogate (T : H →ₗ[ℝ] H) (Function.update f i v) f) =
      fun v : H ↦
        -2 * (secondMoment (Function.update f i v) ((T : H →ₗ[ℝ] H) ∘ f)).trace +
        (seqSecondMoment (Function.update f i v) f (Function.update f i v) f *
          secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace := by
    ext v; exact opOmmSangerDetachedSurrogate_def (T : H →ₗ[ℝ] H) (Function.update f i v) f
  rw [hdef]
  refine (h1.fun_add h2).congr_fderiv ?_
  ext y
  simp only [add_apply, coe_innerSL_apply, real_inner_smul_left, inner_sub_left]
  ring

end OperatorGrad

end Papers.arxiv_2510_21952
