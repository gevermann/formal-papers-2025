module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukthesh Mahadev, Marc Gerritsma,
   "Space-time discretization for barotropic flow stemming from a multisymplectic variational
   formulation", arXiv:2512.08841 (v1), https://arxiv.org/abs/2512.08841. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08841.LagrangianContinuum
public import Papers.arxiv_2512_08841.SpaceTimeBasis
public import Papers.arxiv_2512_08841.AlgebraicReduction
public import Papers.arxiv_2512_08841.ConservationLaws
public import Papers.arxiv_2512_08841.DiscreteEnergy
public import Papers.arxiv_2512_08841.PolytropicBenchmarks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples for Section 5–6 Source Discrepancies

This module provides explicit compiling counterexamples (under standard Lean axioms) documenting the
algebraic sign/transpose discrepancies and omitted discrete trace-jump residual in Section 5 and
Section 6 of Mukthesh Mahadev and Marc Gerritsma, *"Space-time discretization for barotropic flow
stemming from a multisymplectic variational formulation"*, `arXiv:2512.08841v1`
(`Papers/arxiv_2512_08841/README.md` under `## Formalization Notes`).

## Main declarations

- `untransposedPKMatrix`, `untransposedPKMatrix_def`, `untransposedPKMatrix_apply`: literal
  untransposed discrete Piola–Kirchhoff operator (`\label{eq:discrete_pk}`, L912 & L916).
- `erratum_untransposedPKMatrix_quad_form`, `erratum_untransposedPKMatrix_not_skewSymm`:
  non-skew-symmetry witness (`1 / 9 ≠ 0`) for `Pw x y t = x` at `N = 1, Nt = 1`.
- `paper_literal_momentum_sign_flips_total`, `erratum_paper_sign_violates_momentum_conservation`:
  momentum sign-flip (`4 ↦ -4`) in `\label{eq:final_mom_eqn}` (L935–936).
- `erratum_trace_energy_requires_zero_momentum_jump`: non-degenerate (`0 < det F`) barotropic
  `N = Nt = 1` isotropic expansion solution for `W = polytropicInternalEnergy 1 1 2` whose trace
  kinetic energy jumps from `4` to `25 / 4` (and spatial $L^2$ trace energy from `12` to `75 / 4`)
  while potential energy changes from `8` to `17` (`Section 6.3`, L1111).
- `erratum_square_system_stress_sign`, `erratum_final_trace_in_initial_constraint`: sign and
  trace-operator counterexamples for `\label{eq:square_discrete_system}` (L1005–1008).

## Source correspondence

- `main.tex`, Section 5.1.2, Section 5.1.4, and Section 6.3
  (L1111): see `Papers/arxiv_2512_08841/README.md` (`## Formalization Notes` items 1–4).
-/

namespace Papers.arxiv_2512_08841

open Matrix MeasureTheory Set
open scoped BigOperators Interval Polynomial

public section

/-! ### Internal `N = 1` GLL Quadrature, Trace, and Barotropic Integral Helpers -/

private lemma integral_cubic_neg_one_one (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ x in (-1 : ℝ)..1, (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) = 2 * c₀ + (2 / 3) * c₂ := by
  let Q : ℝ → ℝ := fun x ↦ c₀ * x + (c₁ / 2) * x ^ 2 + (c₂ / 3) * x ^ 3 + (c₃ / 4) * x ^ 4
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt Q (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) x := fun x _ ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ x := by
      simpa using (hasDerivAt_id x).const_mul c₀
    have h1 : HasDerivAt (fun s : ℝ ↦ (c₁ / 2) * s ^ 2) (c₁ * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (c₁ / 2) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (c₂ / 3) * s ^ 3) (c₂ * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (c₂ / 3) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (c₃ / 4) * s ^ 4) (c₃ * x ^ 3) x := by
      convert (hasDerivAt_pow 4 x).const_mul (c₃ / 4) using 1; ring
    exact ((h0.add h1).add h2).add h3
  have hint : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
      volume (-1) 1 := by
    have hc : Continuous (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) :=
      (((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_id.pow 2))).add
        (continuous_const.mul (continuous_id.pow 3)))
    exact hc.intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [Q]; ring

private lemma integral_eq_cubic {f : ℝ → ℝ} (c₀ c₁ c₂ c₃ : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) :
    ∫ x in (-1 : ℝ)..1, f x = 2 * c₀ + (2 / 3) * c₂ := by
  rw [show f = _ from funext hf, integral_cubic_neg_one_one]

private lemma nodalPoly_symmGLLNodes_one_aux (q : ℝ[X]) (hq : q.natDegree ≤ 1) :
    Polynomial.C (q.eval (-1 : ℝ)) *
        FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 0 +
      Polynomial.C (q.eval (1 : ℝ)) *
        FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 1 = q := by
  have h1 : FiniteElement.symmGLLNodes 1 1 = 1 := FiniteElement.symmGLLNodes_last (p := 1) le_rfl
  have hdeg : q.degree < ((1 + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq))
  have hrep :=
    FiniteElement.nodalPoly_reproduce (FiniteElement.injective_symmGLLNodes 1) q hdeg
  rwa [Fin.sum_univ_two, FiniteElement.symmGLLNodes_zero 1, h1] at hrep

private lemma nodalPoly_symmGLLNodes_one :
    FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 0 =
        Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) ∧
      FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 1 =
        Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
  constructor
  · let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
    have hq : q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans
      (by simpa [q] using (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp))
    have hrep := nodalPoly_symmGLLNodes_one_aux q hq
    have he0 : q.eval (-1 : ℝ) = 1 := by simp [q]; norm_num
    have he1 : q.eval (1 : ℝ) = 0 := by simp [q]
    rwa [he0, he1, map_one, one_mul, map_zero, zero_mul, add_zero] at hrep
  · let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)
    have hq : q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
    have hrep := nodalPoly_symmGLLNodes_one_aux q hq
    have he0 : q.eval (-1 : ℝ) = 0 := by simp [q]
    have he1 : q.eval (1 : ℝ) = 1 := by simp [q]; norm_num
    rwa [he0, he1, map_zero, zero_mul, zero_add, map_one, one_mul] at hrep

private lemma eval_nodalPoly_symmGLLNodes_one_zero (x : ℝ) :
    (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 0).eval x = (1 - x) / 2 := by
  rw [nodalPoly_symmGLLNodes_one.1]; simp; ring

private lemma eval_nodalPoly_symmGLLNodes_one_one (x : ℝ) :
    (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 1).eval x = (1 + x) / 2 := by
  rw [nodalPoly_symmGLLNodes_one.2]; simp; ring

private lemma eval_edgePoly_symmGLLNodes_one (x : ℝ) :
    (FiniteElement.edgePoly (FiniteElement.symmGLLNodes 1) 0).eval x = 1 / 2 := by
  rw [FiniteElement.symmGLLNodes_one_edgePoly]; simp

private lemma dotProduct_single_ite {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (c : ℝ) (f : α → ℝ) :
    (fun a ↦ if a = a₀ then c else 0) ⬝ᵥ f = c * f a₀ := by
  rw [dotProduct, Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [ha]
  · intro h; exact (h (Finset.mem_univ a₀)).elim

private lemma mulVec_single_ite {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (b₀ : β) (d : ℝ) (a : α) :
    (M *ᵥ fun b ↦ if b = b₀ then d else 0) a = M a b₀ * d := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact (h (Finset.mem_univ b₀)).elim

private lemma integral_edgePoly_mul_nodalPoly_one (i : Fin 2) :
    ∫ x in (-1 : ℝ)..1,
      (FiniteElement.edgePoly (FiniteElement.symmGLLNodes 1) 0).eval x *
        (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) i).eval x = 1 / 2 := by
  fin_cases i
  · rw [integral_eq_cubic (1 / 4) (-1 / 4) 0 0 (fun x ↦ by
      simp only [Fin.zero_eta]
      rw [eval_edgePoly_symmGLLNodes_one, eval_nodalPoly_symmGLLNodes_one_zero]; ring)]
    norm_num
  · rw [integral_eq_cubic (1 / 4) (1 / 4) 0 0 (fun x ↦ by
      simp only [Fin.mk_one]
      rw [eval_edgePoly_symmGLLNodes_one, eval_nodalPoly_symmGLLNodes_one_one]; ring)]
    norm_num

private lemma integral_x_mul_edgePoly_nodalPoly_one (i : Fin 2) :
    ∫ x in (-1 : ℝ)..1, x *
      ((FiniteElement.edgePoly (FiniteElement.symmGLLNodes 1) 0).eval x *
        (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) i).eval x) =
      if i = 0 then -1 / 6 else 1 / 6 := by
  fin_cases i
  · rw [integral_eq_cubic 0 (1 / 4) (-1 / 4) 0 (fun x ↦ by
      simp only [Fin.zero_eta]
      rw [eval_edgePoly_symmGLLNodes_one, eval_nodalPoly_symmGLLNodes_one_zero]; ring)]
    norm_num
  · rw [integral_eq_cubic 0 (1 / 4) (1 / 4) 0 (fun x ↦ by
      simp only [Fin.mk_one]
      rw [eval_edgePoly_symmGLLNodes_one, eval_nodalPoly_symmGLLNodes_one_one]; ring)]
    norm_num

private lemma integral_nodalPoly_sq_one_zero :
    ∫ t in (-1 : ℝ)..1,
      (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 0).eval t *
        (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) 0).eval t = 2 / 3 := by
  rw [integral_eq_cubic (1 / 4) (-1 / 2) (1 / 4) 0 (fun t ↦ by
    rw [eval_nodalPoly_symmGLLNodes_one_zero]; ring)]
  norm_num

private lemma transpose_spaceTimeEt_mulVec_const_time {N Nt : ℕ} (p : SpatialNodeIdx N → ℝ) :
    (spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) =
      temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p := by
  suffices h : ∀ ψ : PrimalNodeIdx N Nt → ℝ,
      ψ ⬝ᵥ ((spaceTimeEt N Nt)ᵀ *ᵥ (fun (i, j, _) ↦ p (i, j)) -
        (temporalTraceFinal N Nt *ᵥ p - temporalTraceInit N Nt *ᵥ p)) = 0 from
    sub_eq_zero.mp (dotProduct_self_eq_zero.mp (h _))
  intro ψ
  rw [dotProduct_sub, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose, spaceTimeEt_mulVec, dotProduct_temporalTraceFinal_mulVec,
    dotProduct_temporalTraceInit_mulVec]
  have sum_t : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
      (∑ k : Fin n, (f k.succ - f k.castSucc)) = f (Fin.last n) - f 0 := by
    intro n; induction n with
    | zero => intro f; simp
    | succ m ih =>
      intro f; rw [Fin.sum_univ_castSucc]
      have hstep : (∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc)) =
          ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hstep, ih (fun k ↦ f k.castSucc)]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring
  have hlhs : (FiniteElement.tensorGrad ψ).2.2 ⬝ᵥ (fun (i, j, _) ↦ p (i, j)) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (ψ (i, j, Fin.last Nt) - ψ (i, j, 0)) * p (i, j) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sum_t (fun k ↦ ψ (i, j, k)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [FiniteElement.tensorGrad_snd_snd_apply]
  rw [hlhs, sub_eq_zero, dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuousOn_nodalPoly_one (k : Fin 2) :
    ContinuousOn (fun t ↦ (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t)
      (Set.uIcc (-1) 1) := by
  revert k
  rw [Fin.forall_fin_two]
  exact ⟨by simp_rw [eval_nodalPoly_symmGLLNodes_one_zero]
            exact (continuousOn_const.sub continuousOn_id).div_const 2,
         by simp_rw [eval_nodalPoly_symmGLLNodes_one_one]
            exact (continuousOn_const.add continuousOn_id).div_const 2⟩

private lemma integral_barotropic_expansion_l0 :
    ∫ t in (-1 : ℝ)..1,
      (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 - t) / 2) = -5 / 3 := by
  let Q : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (-32 * (3 + s)⁻¹ ^ 2 + 16 * (3 + s)⁻¹ - 2 * (3 + s) ^ 2 + (3 + s) ^ 3 / 3)
  have hne : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, (3 + t : ℝ) ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt Q ((16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 - t) / 2)) t := fun t ht ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 3
    have hinv : HasDerivAt (fun s : ℝ ↦ (3 + s)⁻¹) (-1 / (3 + t) ^ 2) t :=
      h3.inv (hne t ht)
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (3 + s)⁻¹ ^ 2)
        (2 * (3 + t)⁻¹ ^ 1 * (-1 / (3 + t) ^ 2)) t := hinv.pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 + s) ^ 2) (2 * (3 + t) ^ 1 * 1) t := h3.pow 2
    have h3p : HasDerivAt (fun s : ℝ ↦ (3 + s) ^ 3) (3 * (3 + t) ^ 2 * 1) t := h3.pow 3
    have hcomb := (((((hinv2.const_mul (-32)).add (hinv.const_mul 16)).sub
      (h2.const_mul 2)).add (h3p.div_const 3)).const_mul (1 / 2 : ℝ))
    convert hcomb using 1
    field_simp [hne t ht]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 - t) / 2)) volume (-1) 1 := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 - t) / 2)) (Set.uIcc (-1) 1) :=
      (((continuousOn_const.div ((continuous_const.add continuous_id).pow 4).continuousOn
        fun t ht ↦ pow_ne_zero 4 (hne t ht)).sub continuousOn_const).mul
        (continuous_const.add continuous_id).continuousOn).mul
        (((continuousOn_const.sub continuousOn_id).div_const 2))
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [Q]; norm_num

private lemma integral_barotropic_expansion_l1 :
    ∫ t in (-1 : ℝ)..1,
      (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 + t) / 2) = -17 / 6 := by
  let Q : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * (-16 * (3 + s)⁻¹ + 16 * (3 + s)⁻¹ ^ 2 - (3 + s) ^ 3 / 3 + (3 + s) ^ 2)
  have hne : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, (3 + t : ℝ) ≠ 0 := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt Q ((16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 + t) / 2)) t := fun t ht ↦ by
    have h3 : HasDerivAt (fun s : ℝ ↦ 3 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 3
    have hinv : HasDerivAt (fun s : ℝ ↦ (3 + s)⁻¹) (-1 / (3 + t) ^ 2) t :=
      h3.inv (hne t ht)
    have hinv2 : HasDerivAt (fun s : ℝ ↦ (3 + s)⁻¹ ^ 2)
        (2 * (3 + t)⁻¹ ^ 1 * (-1 / (3 + t) ^ 2)) t := hinv.pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 + s) ^ 2) (2 * (3 + t) ^ 1 * 1) t := h3.pow 2
    have h3p : HasDerivAt (fun s : ℝ ↦ (3 + s) ^ 3) (3 * (3 + t) ^ 2 * 1) t := h3.pow 3
    have hcomb := (((((hinv.const_mul (-16)).add (hinv2.const_mul 16)).sub
      (h3p.div_const 3)).add h2).const_mul (1 / 2 : ℝ))
    convert hcomb using 1
    field_simp [hne t ht]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 + t) / 2)) volume (-1) 1 := by
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 + t) / 2)) (Set.uIcc (-1) 1) :=
      (((continuousOn_const.div ((continuous_const.add continuous_id).pow 4).continuousOn
        fun t ht ↦ pow_ne_zero 4 (hne t ht)).sub continuousOn_const).mul
        (continuous_const.add continuous_id).continuousOn).mul
        (((continuousOn_const.add continuousOn_id).div_const 2))
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [Q]; norm_num

/-! ## 1. Discrete Operator Sign and Transpose Counterexamples (`§5`) -/

/-- Untransposed discrete Piola–Kirchhoff operator appearing in `main.tex` L912, L916, L935–936,
and L1031, where $\mathbb{M}_{P_w}$ is used without transposing in the second term under the
axis-swap index identification `(i, j, k) ↔ (j, i, k)` between `EtaEdgeIdx` and `XiEdgeIdx`. -/
noncomputable def untransposedPKMatrix {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    Matrix (PrimalNodeIdx N Nt) (PrimalNodeIdx N Nt) ℝ :=
  (spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt -
    (spaceTimeEy N Nt)ᵀ *
      (Matrix.of fun (a : EtaEdgeIdx N Nt) (b : XiEdgeIdx N Nt) ↦
        pressureEdgeMatrix ξ η τ Pw (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2)) *
      spaceTimeEx N Nt

/-- Unapplied definitional unfolding of `untransposedPKMatrix`. -/
theorem untransposedPKMatrix_def {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) :
    untransposedPKMatrix ξ η τ Pw =
      (spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt -
        (spaceTimeEy N Nt)ᵀ *
          (Matrix.of fun (a : EtaEdgeIdx N Nt) (b : XiEdgeIdx N Nt) ↦
            pressureEdgeMatrix ξ η τ Pw (a.2.1, a.1, a.2.2) (b.2.1, b.1, b.2.2)) *
          spaceTimeEx N Nt := by rfl

/-- Entrywise evaluation formula for `untransposedPKMatrix`. -/
@[simp, grind =]
theorem untransposedPKMatrix_apply {N Nt : ℕ} (ξ η : Fin (N + 1) → ℝ)
    (τ : Fin (Nt + 1) → ℝ) (Pw : ℝ → ℝ → ℝ → ℝ) (a b : PrimalNodeIdx N Nt) :
    untransposedPKMatrix ξ η τ Pw a b =
      ((spaceTimeEx N Nt)ᵀ * pressureEdgeMatrix ξ η τ Pw * spaceTimeEy N Nt) a b -
        ((spaceTimeEy N Nt)ᵀ *
          (Matrix.of fun (p : EtaEdgeIdx N Nt) (q : XiEdgeIdx N Nt) ↦
            pressureEdgeMatrix ξ η τ Pw (p.2.1, p.1, p.2.2) (q.2.1, q.1, q.2.2)) *
          spaceTimeEx N Nt) a b := by rfl

/-- Exact quadratic-form evaluation for `untransposedPKMatrix` at `N = 1, Nt = 1` with spatially
varying gauge pressure `Pw x y t = x`: `u ⬝ᵥ (untransposedPKMatrix *ᵥ u) = 1 / 9`, whereas the
transposed `discretePKMatrix` gives `0`. -/
theorem erratum_untransposedPKMatrix_quad_form :
    let ξ := FiniteElement.symmGLLNodes 1
    let Pw : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    let u : PrimalNodeIdx 1 1 → ℝ := fun (i, j, k) ↦ if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0
    u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) = 1 / 9 ∧
      u ⬝ᵥ (discretePKMatrix ξ ξ ξ Pw *ᵥ u) = 0 := by
  intro ξ Pw u
  refine ⟨?_, dotProduct_discretePKMatrix_self ξ ξ ξ Pw u⟩
  let M := pressureEdgeMatrix ξ ξ ξ Pw
  let Mswap : Matrix (EtaEdgeIdx 1 1) (XiEdgeIdx 1 1) ℝ :=
    Matrix.of fun p q ↦ M (p.2.1, p.1, p.2.2) (q.2.1, q.1, q.2.2)
  have hEx_u : spaceTimeEx 1 1 *ᵥ u =
      fun a : XiEdgeIdx 1 1 ↦ if a = (0, 1, 0) then (-1 : ℝ) else 0 := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEx_mulVec, FiniteElement.tensorGrad_fst_apply]
    fin_cases i
    fin_cases j <;> fin_cases k <;> simp [u]
  have hEy_u : spaceTimeEy 1 1 *ᵥ u =
      fun b : EtaEdgeIdx 1 1 ↦ if b = (0, 0, 0) then (1 : ℝ) else 0 := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEy_mulVec, FiniteElement.tensorGrad_snd_fst_apply]
    fin_cases i <;> fin_cases j
    all_goals fin_cases k
    all_goals simp [u]
  have hquad : u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) =
      M (0, 0, 0) (1, 0, 0) - M (0, 1, 0) (0, 0, 0) := by
    rw [untransposedPKMatrix_def, Matrix.sub_mulVec, dotProduct_sub]
    have ht1 : u ⬝ᵥ (((spaceTimeEx 1 1)ᵀ * M * spaceTimeEy 1 1) *ᵥ u) =
        -M (0, 1, 0) (0, 0, 0) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hEx_u, hEy_u,
        dotProduct_single_ite, mulVec_single_ite]
      ring
    have ht2 : u ⬝ᵥ (((spaceTimeEy 1 1)ᵀ * Mswap * spaceTimeEx 1 1) *ᵥ u) =
        -M (0, 0, 0) (1, 0, 0) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hEy_u, hEx_u,
        dotProduct_single_ite, mulVec_single_ite]
      dsimp only [Mswap]
      rw [Matrix.of_apply]
      ring
    rw [ht1, ht2]; ring
  have hM_sep : ∀ (a : XiEdgeIdx 1 1) (b : EtaEdgeIdx 1 1), M a b =
      (∫ x in (-1 : ℝ)..1, x * ((FiniteElement.edgePoly ξ a.1).eval x *
        (FiniteElement.nodalPoly ξ b.1).eval x)) *
      (∫ y in (-1 : ℝ)..1, (FiniteElement.edgePoly ξ b.2.1).eval y *
        (FiniteElement.nodalPoly ξ a.2.1).eval y) *
      (∫ t in (-1 : ℝ)..1, (FiniteElement.nodalPoly ξ a.2.2).eval t *
        (FiniteElement.nodalPoly ξ b.2.2).eval t) := by
    intro a b
    dsimp only [M]
    rw [pressureEdgeMatrix_apply]
    have hfun : (fun x y t ↦ Pw x y t * psi1XiBasis ξ ξ ξ a x y t * psi1EtaBasis ξ ξ ξ b x y t) =
        fun x y t ↦
          (x * ((FiniteElement.edgePoly ξ a.1).eval x * (FiniteElement.nodalPoly ξ b.1).eval x)) *
          ((FiniteElement.edgePoly ξ b.2.1).eval y * (FiniteElement.nodalPoly ξ a.2.1).eval y) *
          ((FiniteElement.nodalPoly ξ a.2.2).eval t *
            (FiniteElement.nodalPoly ξ b.2.2).eval t) := by
      ext x y t; simp only [Pw, psi1XiBasis_apply, psi1EtaBasis_apply]; ring
    rw [hfun, spaceTimeRefIntegral_mul]
  have hM1 : M (0, 0, 0) (1, 0, 0) = 1 / 18 := by
    rw [hM_sep]
    dsimp only [ξ]
    rw [integral_x_mul_edgePoly_nodalPoly_one 1, integral_edgePoly_mul_nodalPoly_one 0,
      integral_nodalPoly_sq_one_zero]
    norm_num
  have hM2 : M (0, 1, 0) (0, 0, 0) = -1 / 18 := by
    rw [hM_sep]
    dsimp only [ξ]
    rw [integral_x_mul_edgePoly_nodalPoly_one 0, integral_edgePoly_mul_nodalPoly_one 1,
      integral_nodalPoly_sq_one_zero]
    norm_num
  rw [hquad, hM1, hM2]; norm_num

/-- Counterexample 1 (`arXiv:2512.08841v1` `\label{eq:discrete_pk}`,
L1031): omitting the transpose on $\mathbb{M}_{P_w}$ destroys skew-symmetry of the discrete
Piola–Kirchhoff matrix for `Pw x y t = x` on `N = 1, Nt = 1`. -/
theorem erratum_untransposedPKMatrix_not_skewSymm :
    let ξ := FiniteElement.symmGLLNodes 1
    let Pw : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    (∃ u : PrimalNodeIdx 1 1 → ℝ,
      u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) ≠ 0 ∧
      u ⬝ᵥ (discretePKMatrix ξ ξ ξ Pw *ᵥ u) = 0) ∧
    (untransposedPKMatrix ξ ξ ξ Pw)ᵀ ≠ -untransposedPKMatrix ξ ξ ξ Pw := by
  intro ξ Pw
  let u : PrimalNodeIdx 1 1 → ℝ := fun (i, j, k) ↦ if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0
  obtain ⟨hval, hzero⟩ := erratum_untransposedPKMatrix_quad_form
  have hne : u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) ≠ 0 := by
    change u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) = 1 / 9 at hval
    rw [hval]; norm_num
  refine ⟨⟨u, hne, hzero⟩, fun hskew ↦ hne ?_⟩
  have hself : u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u) =
      -(u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u)) :=
    calc u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u)
        = ((untransposedPKMatrix ξ ξ ξ Pw)ᵀ *ᵥ u) ⬝ᵥ u := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = -(u ⬝ᵥ (untransposedPKMatrix ξ ξ ξ Pw *ᵥ u)) := by
            rw [hskew, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Universal momentum sign-flip of the literal discrete momentum equation
`\label{eq:final_mom_eqn}` (`main.tex` L935–936): with `- (spaceTimeEt)ᵀ *ᵥ πx` and
`+ temporalTraceFinal *ᵥ πhat1_x`, total linear momentum negates across every single element. -/
theorem paper_literal_momentum_sign_flips_total {N Nt : ℕ}
    {ξ η : Fin (N + 1) → ℝ} {τ : Fin (Nt + 1) → ℝ}
    (hξ : Function.Injective ξ) (hη : Function.Injective η)
    (Pw : ℝ → ℝ → ℝ → ℝ) (πx : TauEdgeIdx N Nt → ℝ) (φy : PrimalNodeIdx N Nt → ℝ)
    (πhat0_x πhat1_x : SpatialNodeIdx N → ℝ)
    (heq : -((spaceTimeEt N Nt)ᵀ *ᵥ πx) + discretePKMatrix ξ η τ Pw *ᵥ φy +
        temporalTraceFinal N Nt *ᵥ πhat1_x = -(temporalTraceInit N Nt *ᵥ πhat0_x)) :
    spatialRefIntegral (spatialDualExpand ξ η πhat1_x) =
      -spatialRefIntegral (spatialDualExpand ξ η πhat0_x) := by
  have hdot := congrArg
    (fun v : PrimalNodeIdx N Nt → ℝ ↦ (fun _ : PrimalNodeIdx N Nt ↦ (1 : ℝ)) ⬝ᵥ v) heq
  rw [dotProduct_add, dotProduct_add, dotProduct_neg, dotProduct_neg,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    spaceTimeEt_mulVec_const, zero_dotProduct, neg_zero, zero_add,
    const_dotProduct_discretePKMatrix_mulVec, zero_add,
    const_dotProduct_temporalTraceFinal_mulVec, const_dotProduct_temporalTraceInit_mulVec,
    one_mul, one_mul] at hdot
  rw [spatialRefIntegral_dual_eq_sum hξ hη, spatialRefIntegral_dual_eq_sum hξ hη]
  exact hdot

/-- Counterexample 2 (`arXiv:2512.08841v1` `\label{eq:final_mom_eqn}`, L935–936): at
`N = 1, Nt = 1` with `πhat0_x = 1`, there exists an exact solution of the constitutive equation
and the paper's literal momentum equation whose total linear momentum jumps from `4` to `-4`. -/
theorem erratum_paper_sign_violates_momentum_conservation :
    let ξ := FiniteElement.symmGLLNodes 1
    let πhat0_x : SpatialNodeIdx 1 → ℝ := fun _ ↦ 1
    ∃ (πx : TauEdgeIdx 1 1 → ℝ) (φx : PrimalNodeIdx 1 1 → ℝ) (πhat1_x : SpatialNodeIdx 1 → ℝ),
      (velocityMassMatrix ξ ξ ξ 1)⁻¹ *ᵥ πx - spaceTimeEt 1 1 *ᵥ φx = 0 ∧
      -((spaceTimeEt 1 1)ᵀ *ᵥ πx) +
        discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 0) *ᵥ (fun _ ↦ 0) +
        temporalTraceFinal 1 1 *ᵥ πhat1_x = -(temporalTraceInit 1 1 *ᵥ πhat0_x) ∧
      spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) = 4 ∧
      spatialRefIntegral (spatialDualExpand ξ ξ πhat1_x) = -4 ∧
      spatialRefIntegral (spatialDualExpand ξ ξ πhat1_x) ≠
        spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) := by
  intro ξ πhat0_x
  have hξ := FiniteElement.injective_symmGLLNodes 1
  let πx : TauEdgeIdx 1 1 → ℝ := fun _ ↦ -1
  let φx : PrimalNodeIdx 1 1 → ℝ := fun (_, _, k) ↦ if k = 0 then 0 else -2
  let πhat1_x : SpatialNodeIdx 1 → ℝ := fun _ ↦ -1
  have hEt : spaceTimeEt 1 1 *ᵥ φx = fun _ ↦ -2 := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    fin_cases k; simp [φx]
  have hconst : (velocityMassMatrix ξ ξ ξ 1)⁻¹ *ᵥ πx - spaceTimeEt 1 1 *ᵥ φx = 0 := by
    rw [algebraicConstitutive_iff_eq_mulVec zero_lt_one hξ hξ hξ, hEt]
    ext ⟨i, j, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, velocityMassMatrix_tensor_apply,
      FiniteElement.nodalMass1D_symmGLLNodes_one, FiniteElement.edgeMass1D_symmGLLNodes_one]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [πx, Fin.sum_univ_two] <;> norm_num
  have hmom : -((spaceTimeEt 1 1)ᵀ *ᵥ πx) +
      discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 0) *ᵥ (fun _ ↦ 0) +
      temporalTraceFinal 1 1 *ᵥ πhat1_x = -(temporalTraceInit 1 1 *ᵥ πhat0_x) := by
    rw [discretePKMatrix_zero, Matrix.zero_mulVec, add_zero]
    have hEtT : (spaceTimeEt 1 1)ᵀ *ᵥ πx =
        temporalTraceFinal 1 1 *ᵥ (fun _ ↦ -1) - temporalTraceInit 1 1 *ᵥ (fun _ ↦ -1) :=
      transpose_spaceTimeEt_mulVec_const_time (fun _ ↦ -1)
    rw [hEtT]
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [πhat0_x, πhat1_x, Matrix.mulVec, dotProduct]
  have htot0 : spatialRefIntegral (spatialDualExpand ξ ξ πhat0_x) = 4 := by
    rw [spatialRefIntegral_dual_eq_sum hξ hξ, Fintype.sum_prod_type]
    simp [πhat0_x]; norm_num
  have htot1 : spatialRefIntegral (spatialDualExpand ξ ξ πhat1_x) = -4 :=
    (paper_literal_momentum_sign_flips_total hξ hξ _ πx _ πhat0_x πhat1_x hmom).trans
      (by rw [htot0])
  exact ⟨πx, φx, πhat1_x, hconst, hmom, htot0, htot1, by rw [htot0, htot1]; norm_num⟩

/-! ## 2. Genuine Barotropic Trace-Energy Jump & Assembled System Counterexamples (`§5–6`) -/

/-- Counterexample 3 (`arXiv:2512.08841v1` Section 6.3, L1111): on `N = 1, Nt = 1` Gauss–Lobatto
nodes with physical density `ρ₀ = 1`, ambient pressure `P_ext = 1`, polytropic EOS
`W = polytropicInternalEnergy 1 1 2`, and isotropic expansion
`φ(x, y, t) = ((3 + t) / 2) * (x, y)` (having `det F = ((3 + t) / 2)² ≥ 1 > 0` everywhere on
`[-1, 1]³` and exact barotropic gauge pressure `Pw = P_W(ρ₀, det F) - P_ext`), an exact solution
of `IsDiscreteSpaceTimeSolution` exhibits trace kinetic energy jumping from `4` to `25 / 4` (and
spatial $L^2$ trace energy from `12` to `75 / 4`) while potential energy changes from `8` to `17`,
showing that exact energy balance requires the nonzero boundary momentum jump residual. -/
theorem erratum_trace_energy_requires_zero_momentum_jump :
    let ξ := FiniteElement.symmGLLNodes 1
    let ρ₀ : ℝ := 1
    let P_ext : ℝ := 1
    let W := polytropicInternalEnergy 1 1 2
    let φ0_x : SpatialNodeIdx 1 → ℝ := fun (i, _) ↦ ξ i
    let φ0_y : SpatialNodeIdx 1 → ℝ := fun (_, j) ↦ ξ j
    let φx : PrimalNodeIdx 1 1 → ℝ := fun (i, _, k) ↦ ((3 + ξ k) / 2) * ξ i
    let φy : PrimalNodeIdx 1 1 → ℝ := fun (_, j, k) ↦ ((3 + ξ k) / 2) * ξ j
    let Pw : ℝ → ℝ → ℝ → ℝ := fun x y t ↦
      materialPressure W ρ₀ (discreteGrad2DMatrix ξ ξ ξ φx φy x y t).det - P_ext
    let φ_cont : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t X ↦
      ![psi0Expand ξ ξ ξ φx (X 0) (X 1) t, psi0Expand ξ ξ ξ φy (X 0) (X 1) t]
    (∀ x y : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 < (discreteGrad2DMatrix ξ ξ ξ φx φy x y t).det) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ X : Fin 2 → ℝ,
      jacobianDet φ_cont t X = ((3 + t) / 2) ^ 2 ∧ 0 < jacobianDet φ_cont t X) ∧
    ∃ (πhat0_x πhat0_y πhat1_x πhat1_y : SpatialNodeIdx 1 → ℝ)
      (πx πy : TauEdgeIdx 1 1 → ℝ),
      IsDiscreteSpaceTimeSolution ξ ξ ξ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
        πx πy φx φy πhat1_x πhat1_y ∧
      discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y = 4 ∧
      discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y = 25 / 4 ∧
      discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat0_x πhat0_y = 12 ∧
      discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat1_x πhat1_y = 75 / 4 ∧
      continuousPotentialEnergy W (fun _ ↦ ρ₀) P_ext φ_cont
        (Set.Icc ![-1, -1] ![1, 1]) (-1) = 8 ∧
      continuousPotentialEnergy W (fun _ ↦ ρ₀) P_ext φ_cont
        (Set.Icc ![-1, -1] ![1, 1]) 1 = 17 ∧
      discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y + 17 ≠
        discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y + 8 ∧
      discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat1_x πhat1_y + 17 ≠
        discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat0_x πhat0_y + 8 := by
  intro ξ ρ₀ P_ext W φ0_x φ0_y φx φy Pw φ_cont
  have hξ := FiniteElement.injective_symmGLLNodes 1
  have hξ0 : ξ 0 = -1 := FiniteElement.symmGLLNodes_zero 1
  have hξ1 : ξ 1 = 1 := FiniteElement.symmGLLNodes_last (p := 1) le_rfl
  have hφx_eval : ∀ x y t : ℝ, psi0Expand ξ ξ ξ φx x y t = ((3 + t) / 2) * x := fun x y t ↦ by
    rw [psi0Expand_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    repeat rw [Fin.sum_univ_two]
    simp only [φx, hξ0, hξ1]
    dsimp only [ξ]
    simp only [eval_nodalPoly_symmGLLNodes_one_zero, eval_nodalPoly_symmGLLNodes_one_one]
    ring
  have hφy_eval : ∀ x y t : ℝ, psi0Expand ξ ξ ξ φy x y t = ((3 + t) / 2) * y := fun x y t ↦ by
    rw [psi0Expand_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    repeat rw [Fin.sum_univ_two]
    simp only [φy, hξ0, hξ1]
    dsimp only [ξ]
    simp only [eval_nodalPoly_symmGLLNodes_one_zero, eval_nodalPoly_symmGLLNodes_one_one]
    ring
  have hgrad_eval : ∀ x y t : ℝ,
      discreteGrad2DMatrix ξ ξ ξ φx φy x y t = !![(3 + t) / 2, 0; 0, (3 + t) / 2] :=
    fun x y t ↦ Matrix.ext (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2
        ⟨by rw [discreteGrad2DMatrix_zero_zero]; simp_rw [hφx_eval]; simp,
         by rw [discreteGrad2DMatrix_zero_one]; simp_rw [hφx_eval]; simp⟩,
       Fin.forall_fin_two.2
        ⟨by rw [discreteGrad2DMatrix_one_zero]; simp_rw [hφy_eval]; simp,
         by rw [discreteGrad2DMatrix_one_one]; simp_rw [hφy_eval]; simp⟩⟩)
  have hdet_eval : ∀ x y t : ℝ,
      (discreteGrad2DMatrix ξ ξ ξ φx φy x y t).det = ((3 + t) / 2) ^ 2 := fun x y t ↦ by
    rw [hgrad_eval, Matrix.det_fin_two]; simp; ring
  have hdet_pos : ∀ (x y : ℝ), ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 < (discreteGrad2DMatrix ξ ξ ξ φx φy x y t).det := fun x y t ht ↦ by
    rw [hdet_eval]; have hlin : 0 < (3 + t) / 2 := by linarith [ht.1]
    positivity
  have hφ_cont_eq : ∀ t : ℝ, ∀ X : Fin 2 → ℝ,
      φ_cont t X = affineBarotropicFlow (3 / 2) (3 / 2) (1 / 2) t X := fun t X ↦ by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [φ_cont, Matrix.cons_val_zero, affineBarotropicFlow_apply]
      rw [hφx_eval]; ring
    · simp only [φ_cont, Matrix.cons_val_one, Matrix.cons_val_fin_one, affineBarotropicFlow_apply]
      rw [hφy_eval]; ring
  have hJ_cont : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ X : Fin 2 → ℝ,
      jacobianDet φ_cont t X = ((3 + t) / 2) ^ 2 ∧ 0 < jacobianDet φ_cont t X := fun t ht X ↦ by
    have hfun : φ_cont = affineBarotropicFlow (3 / 2) (3 / 2) (1 / 2) :=
      funext fun s ↦ funext fun Y ↦ hφ_cont_eq s Y
    rw [hfun, jacobianDet_affineBarotropicFlow]
    have heq : (3 / 2 + 1 / 2 * t) * (3 / 2 + 1 / 2 * t) = ((3 + t) / 2) ^ 2 := by ring
    rw [heq]
    have hlin : 0 < (3 + t) / 2 := by linarith [ht.1]
    exact ⟨rfl, by positivity⟩
  have hPw_eq : ∀ (x y : ℝ), ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Pw x y t = 16 / (3 + t) ^ 4 - 1 := fun x y t ht ↦ by
    have hpos : 0 < ((3 + t) / 2) ^ 2 := by linarith [hdet_eval x y t, hdet_pos x y t ht]
    have hne : (3 + t : ℝ) ≠ 0 := by linarith [ht.1]
    dsimp only [Pw, W, ρ₀, P_ext]
    rw [hdet_eval, materialPressure_polytropicInternalEnergy_apply (by norm_num) one_ne_zero
      one_ne_zero hpos, one_mul, div_one]
    norm_num; field_simp [hne]; ring
  let πhat0_x : SpatialNodeIdx 1 → ℝ := fun (i, _) ↦ ξ i
  let πhat0_y : SpatialNodeIdx 1 → ℝ := fun (_, j) ↦ ξ j
  let πhat1_x : SpatialNodeIdx 1 → ℝ := fun (i, _) ↦ -(5 / 4 : ℝ) * ξ i
  let πhat1_y : SpatialNodeIdx 1 → ℝ := fun (_, j) ↦ -(5 / 4 : ℝ) * ξ j
  let πx : TauEdgeIdx 1 1 → ℝ := fun (i, _, _) ↦ (1 / 6 : ℝ) * ξ i
  let πy : TauEdgeIdx 1 1 → ℝ := fun (_, j, _) ↦ (1 / 6 : ℝ) * ξ j
  have hEt_φx : spaceTimeEt 1 1 *ᵥ φx = fun (i, _, _) ↦ ξ i := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    obtain rfl := Fin.eq_zero k
    simp only [φx, Fin.castSucc_zero, Fin.succ_zero_eq_one, hξ1, hξ0]; ring
  have hEt_φy : spaceTimeEt 1 1 *ᵥ φy = fun (_, j, _) ↦ ξ j := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEt_mulVec, FiniteElement.tensorGrad_snd_snd_apply]
    obtain rfl := Fin.eq_zero k
    simp only [φy, Fin.castSucc_zero, Fin.succ_zero_eq_one, hξ1, hξ0]; ring
  have hconst_x : (velocityMassMatrix ξ ξ ξ ρ₀)⁻¹ *ᵥ πx - spaceTimeEt 1 1 *ᵥ φx = 0 := by
    rw [algebraicConstitutive_iff_eq_mulVec zero_lt_one hξ hξ hξ, hEt_φx]
    ext ⟨i, j, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, velocityMassMatrix_tensor_apply,
      FiniteElement.nodalMass1D_symmGLLNodes_one, FiniteElement.edgeMass1D_symmGLLNodes_one]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [πx, hξ0, hξ1, Fin.sum_univ_two] <;> norm_num
  have hconst_y : (velocityMassMatrix ξ ξ ξ ρ₀)⁻¹ *ᵥ πy - spaceTimeEt 1 1 *ᵥ φy = 0 := by
    rw [algebraicConstitutive_iff_eq_mulVec zero_lt_one hξ hξ hξ, hEt_φy]
    ext ⟨i, j, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, velocityMassMatrix_tensor_apply,
      FiniteElement.nodalMass1D_symmGLLNodes_one, FiniteElement.edgeMass1D_symmGLLNodes_one]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [πy, hξ0, hξ1, Fin.sum_univ_two] <;> norm_num
  have hEx_φy : spaceTimeEx 1 1 *ᵥ φy = 0 := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEx_mulVec, FiniteElement.tensorGrad_fst_apply]
    fin_cases i; simp [φy]
  have hEy_φx : spaceTimeEy 1 1 *ᵥ φx = 0 := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEy_mulVec, FiniteElement.tensorGrad_snd_fst_apply]
    fin_cases j; simp [φx]
  have hEy_φy : spaceTimeEy 1 1 *ᵥ φy = fun (_, _, k) ↦ 3 + ξ k := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEy_mulVec, FiniteElement.tensorGrad_snd_fst_apply]
    obtain rfl := Fin.eq_zero j
    simp only [φy, Fin.castSucc_zero, Fin.succ_zero_eq_one, hξ1, hξ0]; ring
  have hEx_φx : spaceTimeEx 1 1 *ᵥ φx = fun (_, _, k) ↦ 3 + ξ k := by
    ext ⟨i, j, k⟩
    rw [spaceTimeEx_mulVec, FiniteElement.tensorGrad_fst_apply]
    obtain rfl := Fin.eq_zero i
    simp only [φx, Fin.castSucc_zero, Fin.succ_zero_eq_one, hξ1, hξ0]; ring
  let M := pressureEdgeMatrix ξ ξ ξ Pw
  let pw_t : ℝ → ℝ := fun t ↦ Pw 0 0 t
  have hPw_indep : ∀ x y t : ℝ, Pw x y t = pw_t t := fun x y t ↦ by
    simp only [Pw, pw_t, hdet_eval]
  have hM_sep : ∀ (a : XiEdgeIdx 1 1) (b : EtaEdgeIdx 1 1), M a b =
      (∫ x in (-1 : ℝ)..1, (FiniteElement.edgePoly ξ a.1).eval x *
        (FiniteElement.nodalPoly ξ b.1).eval x) *
      (∫ y in (-1 : ℝ)..1, (FiniteElement.edgePoly ξ b.2.1).eval y *
        (FiniteElement.nodalPoly ξ a.2.1).eval y) *
      (∫ t in (-1 : ℝ)..1, pw_t t * (FiniteElement.nodalPoly ξ a.2.2).eval t *
        (FiniteElement.nodalPoly ξ b.2.2).eval t) := fun a b ↦ by
    dsimp only [M]
    rw [pressureEdgeMatrix_apply]
    have hfun : (fun x y t ↦ Pw x y t * psi1XiBasis ξ ξ ξ a x y t * psi1EtaBasis ξ ξ ξ b x y t) =
        fun x y t ↦
          ((FiniteElement.edgePoly ξ a.1).eval x * (FiniteElement.nodalPoly ξ b.1).eval x) *
          ((FiniteElement.edgePoly ξ b.2.1).eval y * (FiniteElement.nodalPoly ξ a.2.1).eval y) *
          (pw_t t * (FiniteElement.nodalPoly ξ a.2.2).eval t *
            (FiniteElement.nodalPoly ξ b.2.2).eval t) := by
      ext x y t; simp only [hPw_indep x y t, psi1XiBasis_apply, psi1EtaBasis_apply]; ring
    rw [hfun, spaceTimeRefIntegral_mul]
  have hpw_cont : ContinuousOn pw_t (Set.uIcc (-1) 1) := by
    have heq : Set.EqOn pw_t (fun t ↦ 16 / (3 + t) ^ 4 - 1) (Set.uIcc (-1) 1) := fun t ht ↦
      hPw_eq 0 0 t (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ ht)
    have hne : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, (3 + t : ℝ) ≠ 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      linarith [ht.1]
    have hc : ContinuousOn (fun t : ℝ ↦ 16 / (3 + t) ^ 4 - 1) (Set.uIcc (-1) 1) :=
      (continuousOn_const.div ((continuous_const.add continuous_id).pow 4).continuousOn
        fun t ht ↦ pow_ne_zero 4 (hne t ht)).sub continuousOn_const
    exact hc.congr heq
  have hI_k : ∀ k : Fin 2,
      (∫ t in (-1 : ℝ)..1, pw_t t * (FiniteElement.nodalPoly ξ k).eval t * (3 + t)) =
      if k = 0 then -5 / 3 else -17 / 6 := fun k ↦ by
    have hcongr : (∫ t in (-1 : ℝ)..1, pw_t t * (FiniteElement.nodalPoly ξ k).eval t * (3 + t)) =
        ∫ t in (-1 : ℝ)..1,
          (16 / (3 + t) ^ 4 - 1) * (3 + t) * (FiniteElement.nodalPoly ξ k).eval t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        have ht' : t ∈ Set.Icc (-1 : ℝ) 1 :=
          Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ ht
        dsimp only [pw_t]
        rw [hPw_eq 0 0 t ht']; ring
    rw [hcongr]
    fin_cases k
    · simp only [Fin.zero_eta, ↓reduceIte]
      have hfun : (fun t ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) *
            (FiniteElement.nodalPoly ξ 0).eval t) =
          fun t ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 - t) / 2) :=
        funext fun t ↦ by simp only [ξ, eval_nodalPoly_symmGLLNodes_one_zero]
      rw [hfun, integral_barotropic_expansion_l0]
    · simp only [Fin.mk_one]; split_ifs with h; · exact absurd h (by decide)
      have hfun : (fun t ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) *
            (FiniteElement.nodalPoly ξ 1).eval t) =
          fun t ↦ (16 / (3 + t) ^ 4 - 1) * (3 + t) * ((1 + t) / 2) :=
        funext fun t ↦ by simp only [ξ, eval_nodalPoly_symmGLLNodes_one_one]
      rw [hfun, integral_barotropic_expansion_l1]
  have hM_y : ∀ a : XiEdgeIdx 1 1, (M *ᵥ (spaceTimeEy 1 1 *ᵥ φy)) a =
      if a.2.2 = 0 then -(5 / 6 : ℝ) else -(17 / 12) := fun ⟨i, j, k⟩ ↦ by
    fin_cases i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.zero_eta, hM_sep, hEy_φy]
    dsimp only [ξ]
    simp_rw [integral_edgePoly_mul_nodalPoly_one]
    have hsum_t : (∑ i' : Fin 2, ∑ k' : Fin 2,
        ((1 / 2 : ℝ) * (1 / 2) * ∫ t in (-1 : ℝ)..1,
          pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
            (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) *
          (3 + FiniteElement.symmGLLNodes 1 k')) =
        (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
          pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t * (3 + t) := by
      have hlin : (∑ k' : Fin 2,
          (∫ t in (-1 : ℝ)..1,
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
              (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) *
            (3 + FiniteElement.symmGLLNodes 1 k')) =
          ∫ t in (-1 : ℝ)..1,
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
              (3 + t) := by
        have hterm : ∀ k' : Fin 2,
            (∫ t in (-1 : ℝ)..1,
              pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
                (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) *
              (3 + FiniteElement.symmGLLNodes 1 k') =
            ∫ t in (-1 : ℝ)..1,
              pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
                ((3 + FiniteElement.symmGLLNodes 1 k') *
                  (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) :=
          fun k' ↦ by
            rw [mul_comm, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
        simp_rw [hterm]
        have hi_k : ∀ k' : Fin 2, IntervalIntegrable (fun t ↦
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
              ((3 + FiniteElement.symmGLLNodes 1 k') *
                (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t))
            volume (-1) 1 := fun k' ↦
          ((hpw_cont.mul (continuousOn_nodalPoly_one k)).mul
            (continuousOn_const.mul (continuousOn_nodalPoly_one k'))).intervalIntegrable
        rw [← intervalIntegral.integral_finsetSum (fun k' _ ↦ hi_k k')]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← Finset.mul_sum]
        have h3t : (∑ k' : Fin 2, (3 + FiniteElement.symmGLLNodes 1 k') *
            (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) = 3 + t := by
          have h1 : FiniteElement.symmGLLNodes 1 1 = 1 :=
            FiniteElement.symmGLLNodes_last (p := 1) le_rfl
          rw [Fin.sum_univ_two]
          simp only [FiniteElement.symmGLLNodes_zero 1, h1,
            eval_nodalPoly_symmGLLNodes_one_zero, eval_nodalPoly_symmGLLNodes_one_one]
          ring
        rw [h3t]
      simp_rw [Fin.sum_univ_two] at hlin ⊢
      linarith
    rw [hsum_t]
    have hk := hI_k k
    dsimp only [ξ] at hk
    rw [hk]; fin_cases k <;> norm_num
  have hMT_x : ∀ b : EtaEdgeIdx 1 1, (Mᵀ *ᵥ (spaceTimeEx 1 1 *ᵥ φx)) b =
      if b.2.2 = 0 then -(5 / 6 : ℝ) else -(17 / 12) := fun ⟨i, j, k⟩ ↦ by
    fin_cases j
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.zero_eta, Matrix.transpose_apply,
      hM_sep, hEx_φx]
    dsimp only [ξ]
    simp_rw [integral_edgePoly_mul_nodalPoly_one]
    have hsum_t : (∑ i' : Fin 2, ∑ k' : Fin 2,
        ((1 / 2 : ℝ) * (1 / 2) * ∫ t in (-1 : ℝ)..1,
          pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t *
            (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t) *
          (3 + FiniteElement.symmGLLNodes 1 k')) =
        (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1,
          pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t * (3 + t) := by
      have hlin : (∑ k' : Fin 2,
          (∫ t in (-1 : ℝ)..1,
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t *
              (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t) *
            (3 + FiniteElement.symmGLLNodes 1 k')) =
          ∫ t in (-1 : ℝ)..1,
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
              (3 + t) := by
        have hterm : ∀ k' : Fin 2,
            (∫ t in (-1 : ℝ)..1,
              pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t *
                (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t) *
              (3 + FiniteElement.symmGLLNodes 1 k') =
            ∫ t in (-1 : ℝ)..1,
              pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
                ((3 + FiniteElement.symmGLLNodes 1 k') *
                  (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) :=
          fun k' ↦ by
            rw [mul_comm, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
        simp_rw [hterm]
        have hi_k : ∀ k' : Fin 2, IntervalIntegrable (fun t ↦
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t *
              ((3 + FiniteElement.symmGLLNodes 1 k') *
                (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t))
            volume (-1) 1 := fun k' ↦
          ((hpw_cont.mul (continuousOn_nodalPoly_one k)).mul
            (continuousOn_const.mul (continuousOn_nodalPoly_one k'))).intervalIntegrable
        rw [← intervalIntegral.integral_finsetSum (fun k' _ ↦ hi_k k')]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← Finset.mul_sum]
        have h3t : (∑ k' : Fin 2, (3 + FiniteElement.symmGLLNodes 1 k') *
            (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t) = 3 + t := by
          have h1 : FiniteElement.symmGLLNodes 1 1 = 1 :=
            FiniteElement.symmGLLNodes_last (p := 1) le_rfl
          rw [Fin.sum_univ_two]
          simp only [FiniteElement.symmGLLNodes_zero 1, h1,
            eval_nodalPoly_symmGLLNodes_one_zero, eval_nodalPoly_symmGLLNodes_one_one]
          ring
        rw [h3t]
      have hcomm : (∑ i' : Fin 2, ∑ k' : Fin 2,
          ((1 / 2 : ℝ) * (1 / 2) * ∫ t in (-1 : ℝ)..1,
            pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t *
              (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t) *
            (3 + FiniteElement.symmGLLNodes 1 k')) =
          ∑ k' : Fin 2, ∑ i' : Fin 2,
            ((1 / 2 : ℝ) * (1 / 2) * ∫ t in (-1 : ℝ)..1,
              pw_t t * (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k').eval t *
                (FiniteElement.nodalPoly (FiniteElement.symmGLLNodes 1) k).eval t) *
              (3 + FiniteElement.symmGLLNodes 1 k') := Finset.sum_comm
      rw [hcomm]; simp_rw [Fin.sum_univ_two] at hlin ⊢; linarith
    rw [hsum_t]
    have hk := hI_k k
    dsimp only [ξ] at hk
    rw [hk]; fin_cases k <;> norm_num
  have hDPK_y : discretePKMatrix ξ ξ ξ Pw *ᵥ φy =
      fun (i, _, k) ↦ ξ i * (if k = 0 then -(5 / 6 : ℝ) else -(17 / 12)) := by
    dsimp only [M] at hM_y
    rw [discretePKMatrix_def, Matrix.sub_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    rw [hEx_φy, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    ext ⟨i, j, k⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.transpose_apply,
      spaceTimeEx_apply, hM_y]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hξ0, hξ1, Fin.sum_univ_two, FiniteElement.incidence1D_apply]
  have hDPK_x : discretePKMatrix ξ ξ ξ Pw *ᵥ φx =
      fun (_, j, k) ↦ -(ξ j * (if k = 0 then -(5 / 6 : ℝ) else -(17 / 12))) := by
    dsimp only [M] at hMT_x
    rw [discretePKMatrix_def, Matrix.sub_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    rw [hEy_φx, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_sub]
    ext ⟨i, j, k⟩
    rw [Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.transpose_apply,
      spaceTimeEy_apply, hMT_x]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hξ0, hξ1, Fin.sum_univ_two, FiniteElement.incidence1D_apply]
  have hsol : IsDiscreteSpaceTimeSolution ξ ξ ξ ρ₀ Pw φ0_x φ0_y πhat0_x πhat0_y
      πx πy φx φy πhat1_x πhat1_y := by
    rw [isDiscreteSpaceTimeSolution_iff]
    refine ⟨hconst_x, hconst_y, ?_, ?_, ?_, ?_⟩
    · rw [hDPK_y]
      ext ⟨i, j, k⟩
      rw [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [πx, πhat0_x, πhat1_x, hξ0, hξ1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, spaceTimeEt_apply, temporalTraceFinal_apply, temporalTraceInit_apply,
          FiniteElement.incidence1D_apply] <;>
        norm_num
    · rw [hDPK_x]
      ext ⟨i, j, k⟩
      rw [Pi.sub_apply, Pi.sub_apply, Pi.neg_apply]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [πy, πhat0_y, πhat1_y, hξ0, hξ1, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two, spaceTimeEt_apply, temporalTraceFinal_apply, temporalTraceInit_apply,
          FiniteElement.incidence1D_apply] <;>
        norm_num
    · ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp [φx, φ0_x, hξ0]; norm_num
    · ext ⟨i, j⟩; rw [transpose_temporalTraceInit_mulVec]; simp [φy, φ0_y, hξ0]; norm_num
  have htr0 : discreteTraceKineticEnergy ρ₀ πhat0_x πhat0_y = 4 := by
    rw [discreteTraceKineticEnergy_apply, dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp [ρ₀, πhat0_x, πhat0_y, hξ0, hξ1, Fin.sum_univ_two]; norm_num
  have htr1 : discreteTraceKineticEnergy ρ₀ πhat1_x πhat1_y = 25 / 4 := by
    rw [discreteTraceKineticEnergy_apply, dotProduct, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp [ρ₀, πhat1_x, πhat1_y, hξ0, hξ1, Fin.sum_univ_two]; norm_num
  have hl2_x : ∀ c : ℝ,
      (fun x y : ℝ ↦ spatialDualExpand ξ ξ (fun (i, _) ↦ c * ξ i) x y) = fun x _ ↦ 3 * c * x :=
    fun c ↦ by
      ext x y
      rw [spatialDualExpand_apply, Fintype.sum_prod_type]
      repeat rw [Fin.sum_univ_two]
      simp only [hξ0, hξ1]
      dsimp only [ξ]
      simp [FiniteElement.dualEdgePoly_symmGLLNodes_one.1,
        FiniteElement.dualEdgePoly_symmGLLNodes_one.2]
      ring
  have hl2_y : ∀ c : ℝ,
      (fun x y : ℝ ↦ spatialDualExpand ξ ξ (fun (_, j) ↦ c * ξ j) x y) = fun _ y ↦ 3 * c * y :=
    fun c ↦ by
      ext x y
      rw [spatialDualExpand_apply, Fintype.sum_prod_type]
      repeat rw [Fin.sum_univ_two]
      simp only [hξ0, hξ1]
      dsimp only [ξ]
      simp [FiniteElement.dualEdgePoly_symmGLLNodes_one.1,
        FiniteElement.dualEdgePoly_symmGLLNodes_one.2]
      ring
  have hl2_val : ∀ c : ℝ,
      discreteSpatialL2TraceEnergy ξ ξ ρ₀ (fun (i, _) ↦ c * ξ i) (fun (_, j) ↦ c * ξ j) =
      12 * c ^ 2 := fun c ↦ by
    rw [discreteSpatialL2TraceEnergy_apply, spatialRefIntegral_apply]
    simp_rw [hl2_x c, hl2_y c]
    have hinner : ∀ x : ℝ, (∫ y in (-1 : ℝ)..1, ((3 * c * x) ^ 2 + (3 * c * y) ^ 2)) =
        18 * c ^ 2 * x ^ 2 + 6 * c ^ 2 := fun x ↦ by
      rw [integral_eq_cubic (9 * c ^ 2 * x ^ 2) 0 (9 * c ^ 2) 0 (fun y ↦ by ring)]; ring
    simp_rw [hinner]
    rw [integral_eq_cubic (6 * c ^ 2) 0 (18 * c ^ 2) 0 (fun x ↦ by ring)]
    simp only [ρ₀]; norm_num; ring
  have hl2_0 : discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat0_x πhat0_y = 12 := by
    simpa [πhat0_x, πhat0_y] using hl2_val 1
  have hl2_1 : discreteSpatialL2TraceEnergy ξ ξ ρ₀ πhat1_x πhat1_y = 75 / 4 := by
    have heq := hl2_val (-(5 / 4 : ℝ))
    rw [show 12 * (-(5 / 4 : ℝ)) ^ 2 = 75 / 4 by norm_num] at heq
    exact heq
  have hvol_box : volume.real (Set.Icc ![-1, -1] (![1, 1] : Fin 2 → ℝ)) = 4 := by
    rw [Measure.real, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hpot0 : continuousPotentialEnergy W (fun _ ↦ ρ₀) P_ext φ_cont
      (Set.Icc ![-1, -1] ![1, 1]) (-1) = 8 := by
    rw [continuousPotentialEnergy_apply]
    have hpt : ∀ X : Fin 2 → ℝ,
        ρ₀ * W ρ₀ (jacobianDet φ_cont (-1) X) + P_ext * jacobianDet φ_cont (-1) X = 2 := by
      intro X
      rw [(hJ_cont (-1) ⟨le_rfl, by norm_num⟩ X).1]
      norm_num [ρ₀, P_ext, W, polytropicInternalEnergy_apply]
    simp_rw [hpt, MeasureTheory.setIntegral_const, smul_eq_mul, hvol_box]
    norm_num
  have hpot1 : continuousPotentialEnergy W (fun _ ↦ ρ₀) P_ext φ_cont
      (Set.Icc ![-1, -1] ![1, 1]) 1 = 17 := by
    rw [continuousPotentialEnergy_apply]
    have hpt : ∀ X : Fin 2 → ℝ,
        ρ₀ * W ρ₀ (jacobianDet φ_cont 1 X) + P_ext * jacobianDet φ_cont 1 X = 17 / 4 := by
      intro X
      rw [(hJ_cont 1 ⟨by norm_num, le_rfl⟩ X).1]
      simp only [ρ₀, P_ext, W, polytropicInternalEnergy_apply, one_mul, div_one]
      rw [show (1 : ℝ) - 2 = (-1 : ℤ) by norm_num, Real.rpow_intCast]
      norm_num
    simp_rw [hpt, MeasureTheory.setIntegral_const, smul_eq_mul, hvol_box]
    norm_num
  refine ⟨hdet_pos, hJ_cont, πhat0_x, πhat0_y, πhat1_x, πhat1_y, πx, πy,
    hsol, htr0, htr1, hl2_0, hl2_1, hpot0, hpot1, ?_, ?_⟩
  · rw [htr0, htr1]; norm_num
  · rw [hl2_0, hl2_1]; norm_num

/-- Counterexample 4 (`arXiv:2512.08841v1` `\label{eq:square_discrete_system}`, L1005–1006): on
the reference identity configuration `φ = X` under uniform unit pressure `Pw = 1` (`N = 1,
Nt = 1`), the true stress pairing `φx ⬝ᵥ (discretePKMatrix *ᵥ φy)` equals `8`, whereas the
negated sign `-discretePKMatrix` in row 3 of the assembled matrix system gives `-8`. -/
theorem erratum_square_system_stress_sign :
    let ξ := FiniteElement.symmGLLNodes 1
    let φx : PrimalNodeIdx 1 1 → ℝ := fun (i, _, _) ↦ ξ i
    let φy : PrimalNodeIdx 1 1 → ℝ := fun (_, j, _) ↦ ξ j
    φx ⬝ᵥ (discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 1) *ᵥ φy) = 8 ∧
      φx ⬝ᵥ (-(discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 1) *ᵥ φy)) = -8 := by
  intro ξ φx φy
  have hξ := FiniteElement.injective_symmGLLNodes 1
  have hzero : (0 : PrimalNodeIdx 1 1 → ℝ) ⬝ᵥ
      (discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 1) *ᵥ φx) = 0 := zero_dotProduct _
  have hstress := spaceTimeRefIntegral_pkStress_matInner (N := 1) (Nt := 1)
    (ξ := ξ) (η := ξ) (τ := ξ) hξ hξ (Pw := fun _ _ _ ↦ (1 : ℝ)) continuous_const φx φy φx 0
  rw [hzero, sub_zero] at hstress
  have hid : ∀ x y t : ℝ,
      matInner ((1 : ℝ) • (discreteGrad2DMatrix ξ ξ ξ φx φy x y t).adjugateᵀ)
        (discreteGrad2DMatrix ξ ξ ξ φx 0 x y t) = 1 := fun x y t ↦ by
    have hgrad1 := (discreteGrad2DMatrix_affine_gll_eq_one (N := 1) (Nt := 1)
      le_rfl le_rfl 0 0 x y t).1
    rw [show (fun (i, _, k) ↦ ξ i + 0 * (ξ k + 1) : PrimalNodeIdx 1 1 → ℝ) = φx from
        funext fun ⟨i, _, _⟩ ↦ by ring,
      show (fun (_, j, k) ↦ ξ j + 0 * (ξ k + 1) : PrimalNodeIdx 1 1 → ℝ) = φy from
        funext fun ⟨_, j, _⟩ ↦ by ring] at hgrad1
    have hgrad0 : discreteGrad2DMatrix ξ ξ ξ φx 0 x y t = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j
      · simpa [discreteGrad2DMatrix_zero_zero] using congrFun (congrFun hgrad1 0) 0
      · simpa [discreteGrad2DMatrix_zero_one] using congrFun (congrFun hgrad1 0) 1
      · simp [discreteGrad2DMatrix_one_zero]
      · simp [discreteGrad2DMatrix_one_one]
    rw [hgrad1, hgrad0, Matrix.adjugate_one, Matrix.transpose_one, one_smul,
      matInner_apply, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hval : φx ⬝ᵥ (discretePKMatrix ξ ξ ξ (fun _ _ _ ↦ 1) *ᵥ φy) = 8 := by
    rw [← hstress]
    simp_rw [hid, spaceTimeRefIntegral_apply, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  exact ⟨hval, by rw [dotProduct_neg, hval]⟩

/-- Counterexample 5 (`arXiv:2512.08841v1` `\label{eq:square_discrete_system}`, L1007–1008):
substituting `(temporalTraceFinal N Nt)ᵀ` for `(temporalTraceInit N Nt)ᵀ` in the initial flow-map
constraint fails for every time-varying solution with `u₀ ≠ 0`. -/
theorem erratum_final_trace_in_initial_constraint {N Nt : ℕ} (hNt : 1 ≤ Nt) {u₀ : ℝ}
    (hu₀ : u₀ ≠ 0) :
    let ξ := FiniteElement.symmGLLNodes N
    let τ := FiniteElement.symmGLLNodes Nt
    let φ0_x : SpatialNodeIdx N → ℝ := fun (i, _) ↦ ξ i
    let φx : PrimalNodeIdx N Nt → ℝ := fun (i, _, k) ↦ ξ i + u₀ * (τ k + 1)
    (temporalTraceInit N Nt)ᵀ *ᵥ φx = φ0_x ∧
      (temporalTraceFinal N Nt)ᵀ *ᵥ φx ≠ φ0_x := by
  intro ξ τ φ0_x φx
  constructor
  · ext ⟨i, j⟩
    rw [transpose_temporalTraceInit_mulVec]
    simp [φx, φ0_x, τ, FiniteElement.symmGLLNodes_zero]
  · intro heq
    have h0 := congrFun heq (0, 0)
    rw [transpose_temporalTraceFinal_mulVec] at h0
    simp only [φx, φ0_x, τ, FiniteElement.symmGLLNodes_last hNt] at h0
    exact hu₀ (by linarith)

end

end Papers.arxiv_2512_08841
