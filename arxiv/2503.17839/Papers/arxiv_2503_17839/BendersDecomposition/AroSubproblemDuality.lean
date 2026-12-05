module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17839.BendersDecomposition.AroLpMatrix
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ARO Continuous-Relaxation Subproblem Weak and Strong LP Duality

Formalization of the exact primal-dual equivalence, weak LP duality, and strong LP duality with
simultaneous primal and dual attainment for the continuous-relaxation ARO operational dispatch
subproblem at fixed investment plan `x`, charging-mode indicators `w`, and uncertain realization
`u` (García-Muñoz and Duran-Mateluna, arXiv:2503.17839v1, Section 5.1 `\label{SP_OB}` and
Appendices A--B).

## Main declarations

- `Papers.arxiv_2503_17839.aroDualVarsOfVec`,
  `Papers.arxiv_2503_17839.aroPrimalMatrix_transpose_mulVec`,
  `Papers.arxiv_2503_17839.aroPrimalRhs_dot_eq`,
  `Papers.arxiv_2503_17839.aroPrimalRhs_dot_aroDualVec`.
- `Papers.arxiv_2503_17839.aroPrimal_iff_isUnrestrictedIneqPrimalFeasible`,
  `Papers.arxiv_2503_17839.aroDualFeasible_aroDualVarsOfVec`,
  `Papers.arxiv_2503_17839.aroDual_iff_isUnrestrictedIneqDualFeasible`.
- `Papers.arxiv_2503_17839.aro_single_weak_duality`,
  `Papers.arxiv_2503_17839.aro_single_strong_duality`.

## Source correspondence

Corresponds to Section 5.1 and Appendices A--B of `Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

See `BigMDualSubproblems` and `README.md#formalization-notes` for the Appendix A discharging
upper-bound omission
and the Appendix B dual objective and directed line-incidence errata.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2503_17839

section AroSubproblemLpDuality

variable {B L : Type*} {T : ℕ} {R : Type*}

private def aroContinuousDispatchOfPrimalVec (v : AroPrimalVarIdx B L T → ℝ) :
    ContinuousDispatch B L T :=
  (fun i t ↦ v (.pg i t), fun i t ↦ v (.pv i t), fun i t ↦ v (.ch i t),
   fun i t ↦ v (.ds i t), fun i t ↦ v (.soc i t), fun i t ↦ v (.v i t),
   fun i t ↦ v (.angle i t), fun i t ↦ v (.qg i t),
   fun l t ↦ v (.lineP l t), fun l t ↦ v (.lineQ l t))

private lemma aroPrimalVec_aroContinuousDispatchOfPrimalVec (v : AroPrimalVarIdx B L T → ℝ) :
    aroPrimalVec (aroContinuousDispatchOfPrimalVec v) = v := by
  ext col
  cases col <;> rfl

/-- Extract `AroDualVars` from an inequality-form LP dual vector `y : AroDualRowIdx B L T R → ℝ`. -/
def aroDualVarsOfVec (y : AroDualRowIdx B L T R → ℝ) : AroDualVars B L T R where
  a i t := y (.actBal true i t) - y (.actBal false i t)
  b i t := y (.reactBal true i t) - y (.reactBal false i t)
  c l t := y (.lineVolt true l t) - y (.lineVolt false l t)
  d l t := y (.lineAngle true l t) - y (.lineAngle false l t)
  e l t r := -y (.therm l t r)
  f i t := -y (.pgMax i t)
  gMin i t := y (.qgMin i t)
  gMax i t := -y (.qgMax i t)
  hMin i t := y (.vMin i t)
  hMax i t := -y (.vMax i t)
  iDual i t := -y (.pvMax i t)
  j i t := y (.socDyn true i t) - y (.socDyn false i t)
  kMin i t := y (.socMin i t)
  kMax i t := -y (.socMax i t)
  lDual i t := -y (.chMax i t)
  mDual i t := -y (.dsMax i t)
  nMin i t := y (.angleMin i t)
  nMax i t := -y (.angleMax i t)

theorem aroDualVarsOfVec_def (y : AroDualRowIdx B L T R → ℝ) :
    aroDualVarsOfVec y = {
      a := fun i t ↦ y (.actBal true i t) - y (.actBal false i t),
      b := fun i t ↦ y (.reactBal true i t) - y (.reactBal false i t),
      c := fun l t ↦ y (.lineVolt true l t) - y (.lineVolt false l t),
      d := fun l t ↦ y (.lineAngle true l t) - y (.lineAngle false l t),
      e := fun l t r ↦ -y (.therm l t r),
      f := fun i t ↦ -y (.pgMax i t),
      gMin := fun i t ↦ y (.qgMin i t),
      gMax := fun i t ↦ -y (.qgMax i t),
      hMin := fun i t ↦ y (.vMin i t),
      hMax := fun i t ↦ -y (.vMax i t),
      iDual := fun i t ↦ -y (.pvMax i t),
      j := fun i t ↦ y (.socDyn true i t) - y (.socDyn false i t),
      kMin := fun i t ↦ y (.socMin i t),
      kMax := fun i t ↦ -y (.socMax i t),
      lDual := fun i t ↦ -y (.chMax i t),
      mDual := fun i t ↦ -y (.dsMax i t),
      nMin := fun i t ↦ y (.angleMin i t),
      nMax := fun i t ↦ -y (.angleMax i t) } := rfl

@[simp] theorem aroDualVarsOfVec_a (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).a = fun i t ↦ y (.actBal true i t) - y (.actBal false i t) := rfl
@[simp] theorem aroDualVarsOfVec_b (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).b = fun i t ↦ y (.reactBal true i t) - y (.reactBal false i t) := rfl
@[simp] theorem aroDualVarsOfVec_c (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).c = fun l t ↦ y (.lineVolt true l t) - y (.lineVolt false l t) := rfl
@[simp] theorem aroDualVarsOfVec_d (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).d = fun l t ↦ y (.lineAngle true l t) - y (.lineAngle false l t) := rfl
@[simp] theorem aroDualVarsOfVec_e (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).e = fun l t r ↦ -y (.therm l t r) := rfl
@[simp] theorem aroDualVarsOfVec_f (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).f = fun i t ↦ -y (.pgMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_gMin (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).gMin = fun i t ↦ y (.qgMin i t) := rfl
@[simp] theorem aroDualVarsOfVec_gMax (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).gMax = fun i t ↦ -y (.qgMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_hMin (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).hMin = fun i t ↦ y (.vMin i t) := rfl
@[simp] theorem aroDualVarsOfVec_hMax (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).hMax = fun i t ↦ -y (.vMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_iDual (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).iDual = fun i t ↦ -y (.pvMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_j (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).j = fun i t ↦ y (.socDyn true i t) - y (.socDyn false i t) := rfl
@[simp] theorem aroDualVarsOfVec_kMin (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).kMin = fun i t ↦ y (.socMin i t) := rfl
@[simp] theorem aroDualVarsOfVec_kMax (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).kMax = fun i t ↦ -y (.socMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_lDual (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).lDual = fun i t ↦ -y (.chMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_mDual (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).mDual = fun i t ↦ -y (.dsMax i t) := rfl
@[simp] theorem aroDualVarsOfVec_nMin (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).nMin = fun i t ↦ y (.angleMin i t) := rfl
@[simp] theorem aroDualVarsOfVec_nMax (y : AroDualRowIdx B L T R → ℝ) :
    (aroDualVarsOfVec y).nMax = fun i t ↦ -y (.angleMax i t) := rfl

@[simp] theorem aroDualVarsOfVec_aroDualVec (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) :
    aroDualVarsOfVec (aroDualVec μ slack) = μ := by
  ext <;> simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_b, aroDualVarsOfVec_c,
    aroDualVarsOfVec_d, aroDualVarsOfVec_e, aroDualVarsOfVec_f, aroDualVarsOfVec_gMin,
    aroDualVarsOfVec_gMax, aroDualVarsOfVec_hMin, aroDualVarsOfVec_hMax, aroDualVarsOfVec_iDual,
    aroDualVarsOfVec_j, aroDualVarsOfVec_kMin, aroDualVarsOfVec_kMax, aroDualVarsOfVec_lDual,
    aroDualVarsOfVec_mDual, aroDualVarsOfVec_nMin, aroDualVarsOfVec_nMax,
    aroDualVec_actBal, aroDualVec_reactBal, aroDualVec_lineVolt,
    aroDualVec_lineAngle, aroDualVec_therm, aroDualVec_pgMax, aroDualVec_qgMin,
    aroDualVec_qgMax, aroDualVec_vMin, aroDualVec_vMax, aroDualVec_angleMin, aroDualVec_angleMax,
    aroDualVec_pvMax, aroDualVec_socDyn, aroDualVec_socMin, aroDualVec_socMax,
    aroDualVec_chMax, aroDualVec_dsMax, ↓reduceIte, Bool.false_eq_true, max_sub_neg_max, neg_neg]

private lemma sum_bool_pair_ite_fn
    {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (t₀ : Fin T) (c : α → ℝ) (f : Bool → α → Fin T → ℝ) :
    (∑ p : Bool, ∑ a : α, ∑ t : Fin T,
      (if a₀ = a ∧ t₀ = t then (if p then (1 : ℝ) else -1) * c a else 0) * f p a t) =
      c a₀ * (f true a₀ t₀ - f false a₀ t₀) := by
  have h1 : ∀ p : Bool, (∑ a : α, ∑ t : Fin T,
      (if a₀ = a ∧ t₀ = t then (if p then (1 : ℝ) else -1) * c a else 0) * f p a t) =
      ((if p then (1 : ℝ) else -1) * c a₀) * f p a₀ t₀ := fun p ↦ by
    have hEq : (∑ a : α, ∑ t : Fin T,
        (if a₀ = a ∧ t₀ = t then (if p then (1 : ℝ) else -1) * c a else 0) * f p a t) =
        ∑ a : α, ∑ t : Fin T,
          (if a = a₀ ∧ t = t₀ then (if p then (1 : ℝ) else -1) * c a₀ else 0) * f p a t := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : a₀ = a ∧ t₀ = t
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬(a = a₀ ∧ t = t₀) := fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩
        simp [h, h']
    rw [hEq, sum_ite_pair_mul]
  simp_rw [h1]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

private lemma sum_therm_ite [Fintype L] [Fintype R] [DecidableEq L]
    (l₀ : L) (t₀ : Fin T) (c : R → ℝ) (f : L → Fin T → R → ℝ) :
    (∑ l : L, ∑ t : Fin T, ∑ r : R,
      (if l₀ = l ∧ t₀ = t then c r else 0) * f l t r) =
      ∑ r : R, c r * f l₀ t₀ r := by
  have h : (∑ l : L, ∑ t : Fin T, ∑ r : R,
      (if l₀ = l ∧ t₀ = t then c r else 0) * f l t r) =
      ∑ t : Fin T, ∑ r : R, ∑ l : L,
      (if l = l₀ ∧ t = t₀ then c r else 0) * f l t r := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset (Fin T)))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset L)) (t := (Finset.univ : Finset R))]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [@eq_comm L l₀, @eq_comm (Fin T) t₀]
  have h2 : (∑ t : Fin T, ∑ r : R, ∑ l : L,
      (if l = l₀ ∧ t = t₀ then c r else 0) * f l t r) =
      ∑ r : R, ∑ l : L, ∑ t : Fin T,
      (if l = l₀ ∧ t = t₀ then c r else 0) * f l t r := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin T))) (t := (Finset.univ : Finset R))]
    refine Finset.sum_congr rfl fun r _ ↦
      Finset.sum_comm (s := (Finset.univ : Finset (Fin T))) (t := (Finset.univ : Finset L))
  rw [h, h2]
  exact Finset.sum_congr rfl fun r _ ↦ sum_ite_pair_mul l₀ t₀ (c r) (fun l t ↦ f l t r)

private lemma sum_bool_sign_mul {α : Type*} [Fintype α] (c : α → Fin T → ℝ)
    (f : Bool → α → Fin T → ℝ) :
    (∑ p : Bool, ∑ a : α, ∑ t : Fin T,
      (if p then (1 : ℝ) else -1) * c a t * f p a t) =
      ∑ a : α, ∑ t : Fin T, c a t * (f true a t - f false a t) := by
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma sum_branch_diff_mul' [Fintype L] [DecidableEq B]
    (f₁ f₂ : L → B) (i₀ : B) (t₀ : Fin T) (s : ℝ) (g : L → Fin T → ℝ) :
    (∑ l : L, ∑ t : Fin T,
      (if t₀ = t then (if f₁ l = i₀ then s else 0) - (if f₂ l = i₀ then s else 0) else 0) *
        g l t) =
      s * ((∑ l : L with f₁ l = i₀, g l t₀) - (∑ l : L with f₂ l = i₀, g l t₀)) := by
  simp_rw [@eq_comm (Fin T) t₀, sum_ite_snd_mul, sum_branch_diff_mul]

private lemma sum_bool_branch_ite [Fintype L] [DecidableEq B]
    (f₁ f₂ : L → B) (i₀ : B) (t₀ : Fin T) (g : Bool → L → Fin T → ℝ) :
    (∑ p : Bool, ∑ l : L, ∑ t : Fin T,
      (if t₀ = t then
        (if f₁ l = i₀ then (if p then (1 : ℝ) else -1) else 0) -
        (if f₂ l = i₀ then (if p then (1 : ℝ) else -1) else 0) else 0) * g p l t) =
      (∑ l : L with f₁ l = i₀, (g true l t₀ - g false l t₀)) -
      (∑ l : L with f₂ l = i₀, (g true l t₀ - g false l t₀)) := by
  simp_rw [sum_branch_diff_mul', Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_filter, Finset.sum_sub_distrib]
  ring

private lemma sum_bool_bus_line_ite [Fintype B] [DecidableEq B]
    (b₁ b₂ : B) (t₀ : Fin T) (g : Bool → B → Fin T → ℝ) :
    (∑ p : Bool, ∑ i : B, ∑ t : Fin T,
      (if t₀ = t then
        (if b₁ = i then (if p then (1 : ℝ) else -1) else 0) -
        (if b₂ = i then (if p then (1 : ℝ) else -1) else 0) else 0) * g p i t) =
      (g true b₁ t₀ - g false b₁ t₀) - (g true b₂ t₀ - g false b₂ t₀) := by
  have h1 : ∀ p : Bool, (∑ i : B, ∑ t : Fin T,
      (if t₀ = t then
        (if b₁ = i then (if p then (1 : ℝ) else -1) else 0) -
        (if b₂ = i then (if p then (1 : ℝ) else -1) else 0) else 0) * g p i t) =
      (if p then (1 : ℝ) else -1) * (g p b₁ t₀ - g p b₂ t₀) := fun p ↦ by
    simp_rw [@eq_comm (Fin T) t₀, sum_ite_snd_mul, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul]
    simp [Finset.sum_ite_eq]
    split_ifs <;> ring
  simp_rw [h1]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Explicit column-by-column action of `(aroPrimalMatrix G)ᵀ *ᵥ y`. -/
theorem aroPrimalMatrix_transpose_mulVec [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (y : AroDualRowIdx B L T R → ℝ)
    (col : AroPrimalVarIdx B L T) :
    ((aroPrimalMatrix G)ᵀ *ᵥ y) col =
      let μ := aroDualVarsOfVec y
      match col with
      | .pg i t => -μ.a i t + μ.f i t + y (.pgNonneg i t)
      | .pv i t => -μ.a i t + μ.iDual i t + y (.pvNonneg i t)
      | .ch i t => μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t + y (.chNonneg i t)
      | .ds i t => (G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t + y (.dsNonneg i t)
      | .soc i t =>
          (μ.j i t - (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0)) +
            μ.kMin i t + μ.kMax i t + y (.socNonneg i t)
      | .v i t => μ.hMin i t + μ.hMax i t +
          (∑ l : L with G.toBus l = i, μ.c l t) - (∑ l : L with G.fromBus l = i, μ.c l t)
      | .angle i t => μ.nMin i t + μ.nMax i t +
          (∑ l : L with G.fromBus l = i, μ.d l t) - (∑ l : L with G.toBus l = i, μ.d l t)
      | .qg i t => -μ.b i t + μ.gMin i t + μ.gMax i t
      | .lineP l t =>
          μ.a (G.fromBus l) t - μ.a (G.toBus l) t +
            2 * G.lineRes l * μ.c l t - G.lineReact l * μ.d l t +
            ∑ r : R, G.thermA r * μ.e l t r
      | .lineQ l t =>
          μ.b (G.fromBus l) t - μ.b (G.toBus l) t +
            2 * G.lineReact l * μ.c l t + G.lineRes l * μ.d l t +
            ∑ r : R, G.thermB r * μ.e l t r := by
  rw [Matrix.mulVec, dotProduct, sum_aroDualRowIdx]
  cases col with
  | pg i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_pg, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 := sum_bool_pair_ite_fn i t (fun _ ↦ (-1 : ℝ)) (fun p i₀ t₀ ↦ y (.actBal p i₀ t₀))
    simp only [mul_neg, mul_one] at h1
    rw [h1]; simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_f]; ring
  | pv i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_pv, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 := sum_bool_pair_ite_fn i t (fun _ ↦ (-1 : ℝ)) (fun p i₀ t₀ ↦ y (.actBal p i₀ t₀))
    simp only [mul_neg, mul_one] at h1
    rw [h1]; simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_iDual]; ring
  | ch i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_ch, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 := sum_bool_pair_ite_fn i t (fun _ ↦ (1 : ℝ)) (fun p i₀ t₀ ↦ y (.actBal p i₀ t₀))
    simp only [mul_one] at h1
    rw [h1, sum_bool_pair_ite_fn i t (fun _ ↦ -(G.effCh * G.deltaT))
      (fun p i₀ t₀ ↦ y (.socDyn p i₀ t₀))]
    simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_j, aroDualVarsOfVec_lDual]; ring
  | ds i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_ds, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 := sum_bool_pair_ite_fn i t (fun _ ↦ (-1 : ℝ)) (fun p i₀ t₀ ↦ y (.actBal p i₀ t₀))
    simp only [mul_neg, mul_one] at h1
    rw [h1, sum_bool_pair_ite_fn i t (fun _ ↦ G.deltaT / G.effDs)
      (fun p i₀ t₀ ↦ y (.socDyn p i₀ t₀))]
    simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_j, aroDualVarsOfVec_mDual]; ring
  | soc i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_soc, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hSoc : (∑ p : Bool, ∑ i₀ : B, ∑ t₀ : Fin T,
        (if i = i₀ then (if p then (1 : ℝ) else -1) *
          ((if t = t₀ then (1 : ℝ) else 0) -
            (if h : 0 < t₀.val then if t = ⟨t₀.val - 1, by omega⟩ then 1 else 0 else 0))
          else 0) * y (.socDyn p i₀ t₀)) =
        (y (.socDyn true i t) - y (.socDyn false i t)) -
          if h : t.val + 1 < T then
            y (.socDyn true i ⟨t.val + 1, h⟩) - y (.socDyn false i ⟨t.val + 1, h⟩)
          else 0 := by
      have hInner : ∀ p : Bool, (∑ i₀ : B, ∑ t₀ : Fin T,
          (if i = i₀ then (if p then (1 : ℝ) else -1) *
            ((if t = t₀ then (1 : ℝ) else 0) -
              (if h : 0 < t₀.val then if t = ⟨t₀.val - 1, by omega⟩ then 1 else 0 else 0))
            else 0) * y (.socDyn p i₀ t₀)) =
          (if p then (1 : ℝ) else -1) * (y (.socDyn p i t) -
            if h : t.val + 1 < T then y (.socDyn p i ⟨t.val + 1, h⟩) else 0) := fun p ↦ by
        rw [Finset.sum_comm]
        simp_rw [@eq_comm B i, ite_mul, zero_mul, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        cases p <;> simp only [↓reduceIte, Bool.false_eq_true, mul_sub, sub_mul, mul_assoc] <;>
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_socPrev_backward] <;>
          simp [@eq_comm (Fin T) t, ite_mul]
      simp_rw [hInner]; rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]; split_ifs <;> ring
    rw [hSoc]; simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_j, aroDualVarsOfVec_kMin, aroDualVarsOfVec_kMax]
    split_ifs <;> ring
  | v i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_v, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_bool_branch_ite G.toBus G.fromBus i t (fun p l t₀ ↦ y (.lineVolt p l t₀))]
    simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_hMin, aroDualVarsOfVec_hMax, aroDualVarsOfVec_c]; ring
  | angle i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_angle, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_bool_branch_ite G.fromBus G.toBus i t (fun p l t₀ ↦ y (.lineAngle p l t₀))]
    simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_nMin, aroDualVarsOfVec_nMax, aroDualVarsOfVec_d]; ring
  | qg i t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_qg, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h1 := sum_bool_pair_ite_fn i t (fun _ ↦ (-1 : ℝ)) (fun p i₀ t₀ ↦ y (.reactBal p i₀ t₀))
    simp only [mul_neg, mul_one] at h1
    rw [h1]; simp_rw [@eq_comm B i, @eq_comm (Fin T) t, sum_ite_pair_mul]
    simp only [aroDualVarsOfVec_b, aroDualVarsOfVec_gMin, aroDualVarsOfVec_gMax]; ring
  | lineP l t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_lineP, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [sum_bool_bus_line_ite (G.fromBus l) (G.toBus l) t (fun p i₀ t₀ ↦ y (.actBal p i₀ t₀)),
      sum_bool_pair_ite_fn l t (fun l₀ ↦ 2 * G.lineRes l₀) (fun p l₀ t₀ ↦ y (.lineVolt p l₀ t₀)),
      sum_bool_pair_ite_fn l t (fun l₀ ↦ -G.lineReact l₀)
        (fun p l₀ t₀ ↦ y (.lineAngle p l₀ t₀)),
      sum_therm_ite l t (fun r ↦ -G.thermA r) (fun l₀ t₀ r ↦ y (.therm l₀ t₀ r))]
    simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_c, aroDualVarsOfVec_d, aroDualVarsOfVec_e,
      neg_mul, mul_neg, Finset.sum_neg_distrib]; ring
  | lineQ l t =>
    simp only [Matrix.transpose_apply, aroPrimalMatrix_col_lineQ, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_bool_bus_line_ite (G.fromBus l) (G.toBus l) t
        (fun p i₀ t₀ ↦ y (.reactBal p i₀ t₀)),
      sum_bool_pair_ite_fn l t (fun l₀ ↦ 2 * G.lineReact l₀)
        (fun p l₀ t₀ ↦ y (.lineVolt p l₀ t₀)),
      sum_bool_pair_ite_fn l t (fun l₀ ↦ G.lineRes l₀) (fun p l₀ t₀ ↦ y (.lineAngle p l₀ t₀)),
      sum_therm_ite l t (fun r ↦ -G.thermB r) (fun l₀ t₀ r ↦ y (.therm l₀ t₀ r))]
    simp only [aroDualVarsOfVec_b, aroDualVarsOfVec_c, aroDualVarsOfVec_d, aroDualVarsOfVec_e,
      neg_mul, mul_neg, Finset.sum_neg_distrib]

/-- Dual objective dot product identity `aroPrimalRhs ⬝ᵥ y = aroDualObj ... (aroDualVarsOfVec y)`.
-/
theorem aroPrimalRhs_dot_eq [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (y : AroDualRowIdx B L T R → ℝ) :
    aroPrimalRhs G x w u ⬝ᵥ y = aroDualObj G x w u (aroDualVarsOfVec y) := by
  simp only [dotProduct, sum_aroDualRowIdx, aroPrimalRhs_actBal, aroPrimalRhs_reactBal,
    aroPrimalRhs_lineVolt, aroPrimalRhs_lineAngle, aroPrimalRhs_socDyn, aroPrimalRhs_pgMax,
    aroPrimalRhs_qgMin, aroPrimalRhs_qgMax, aroPrimalRhs_vMin, aroPrimalRhs_vMax,
    aroPrimalRhs_angleMin, aroPrimalRhs_angleMax, aroPrimalRhs_therm, aroPrimalRhs_pvMax,
    aroPrimalRhs_socMin, aroPrimalRhs_socMax, aroPrimalRhs_chMax, aroPrimalRhs_dsMax,
    aroPrimalRhs_pgNonneg, aroPrimalRhs_pvNonneg, aroPrimalRhs_chNonneg, aroPrimalRhs_dsNonneg,
    aroPrimalRhs_socNonneg, zero_mul, Finset.sum_const_zero, add_zero]
  have hSoc : (∑ p : Bool, ∑ i : B, ∑ t : Fin T, (if p then (1 : ℝ) else -1) *
        (if t.val = 0 then G.socInit * x.gammaBat i else 0) * y (.socDyn p i t)) =
      if ht : 0 < T then ∑ i : B, G.socInit * x.gammaBat i * (aroDualVarsOfVec y).j i ⟨0, ht⟩
      else 0 := by
    rw [sum_bool_sign_mul]
    have hIn : ∀ i : B, (∑ t : Fin T, (if t.val = 0 then G.socInit * x.gammaBat i else 0) *
        (y (.socDyn true i t) - y (.socDyn false i t))) =
        if ht : 0 < T then
          G.socInit * x.gammaBat i * (aroDualVarsOfVec y).j i ⟨0, ht⟩ else 0 := fun i ↦ by
      have hEq : (∑ t : Fin T, (if t.val = 0 then G.socInit * x.gammaBat i else 0) *
          (y (.socDyn true i t) - y (.socDyn false i t))) =
          ∑ t : Fin T, (if t.val = 0 then (1 : ℝ) else 0) *
            (G.socInit * x.gammaBat i * (aroDualVarsOfVec y).j i t) :=
        Finset.sum_congr rfl fun t _ ↦ by
          simp only [aroDualVarsOfVec_j]; split_ifs <;> ring
      rw [hEq, sum_fin_val_eq_zero]
    simp_rw [hIn]; split_ifs <;> simp
  rw [sum_bool_sign_mul (fun i t ↦ -u.pl i t) (fun p i t ↦ y (.actBal p i t)),
    sum_bool_sign_mul (fun i t ↦ -G.loadQ i t) (fun p i t ↦ y (.reactBal p i t)),
    hSoc, aroDualObj_apply]
  simp only [aroDualVarsOfVec_a, aroDualVarsOfVec_b, aroDualVarsOfVec_e, aroDualVarsOfVec_f,
    aroDualVarsOfVec_gMin, aroDualVarsOfVec_gMax, aroDualVarsOfVec_hMin, aroDualVarsOfVec_hMax,
    aroDualVarsOfVec_iDual, aroDualVarsOfVec_j, aroDualVarsOfVec_kMin, aroDualVarsOfVec_kMax,
    aroDualVarsOfVec_lDual, aroDualVarsOfVec_mDual, aroDualVarsOfVec_nMin, aroDualVarsOfVec_nMax,
    mul_neg, neg_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_neg]
  ring

/-- Dual objective dot product identity linking `aroPrimalRhs` and `aroDualVec` to
`aroDualObj`. -/
theorem aroPrimalRhs_dot_aroDualVec [Fintype B] [Fintype L] [Fintype R]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (μ : AroDualVars B L T R)
    (slack : Fin 5 → B → Fin T → ℝ) :
    aroPrimalRhs G x w u ⬝ᵥ aroDualVec μ slack = aroDualObj G x w u μ := by
  rw [aroPrimalRhs_dot_eq, aroDualVarsOfVec_aroDualVec]

private lemma forall_bool_sign_mul_le_iff {lhs rhs : ℝ} :
    (∀ p : Bool, (if p then (1 : ℝ) else -1) * rhs ≤ (if p then (1 : ℝ) else -1) * lhs) ↔
      lhs = rhs := by
  rw [Bool.forall_bool]
  simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

private lemma filter_bus_eq [Fintype L] (b₁ b₂ : L → B) (hb : b₁ = b₂) (i : B)
    [d₁ : DecidablePred (fun l ↦ b₁ l = i)] [d₂ : DecidablePred (fun l ↦ b₂ l = i)]
    (f : L → ℝ) :
    @Finset.sum L ℝ _ (@Finset.filter L (fun l ↦ b₁ l = i) d₁ Finset.univ) f =
      @Finset.sum L ℝ _ (@Finset.filter L (fun l ↦ b₂ l = i) d₂ Finset.univ) f := by
  subst hb; rw [Finset.filter_congr_decidable]

/-- Exact equivalence between continuous-relaxation ARO primal dispatch feasibility at fixed
charging-mode indicators `w` and unrestricted-variable inequality LP primal feasibility for
`(aroPrimalMatrix G, aroPrimalRhs G x w u)`. -/
theorem aroPrimal_iff_isUnrestrictedIneqPrimalFeasible [Fintype B] [Fintype L]
    [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (hw : ∀ i t, 0 ≤ w i t ∧ w i t ≤ 1 ∧ w i t ≤ x.nuBat i)
    (u : UncertaintyPoint B T) (z : ContinuousDispatch B L T) :
    IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x
        (DispatchSchedule.ofContinuous w z) ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (aroPrimalMatrix G) (aroPrimalRhs G x w u) (aroPrimalVec z) := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isContinuousDispatchFeasible_iff]
  simp_rw [aroPrimalMatrix_mulVec]
  simp only [DispatchSchedule.ofContinuous_pg, DispatchSchedule.ofContinuous_pv,
    DispatchSchedule.ofContinuous_ch, DispatchSchedule.ofContinuous_ds,
    DispatchSchedule.ofContinuous_soc, DispatchSchedule.ofContinuous_v,
    DispatchSchedule.ofContinuous_angle, DispatchSchedule.ofContinuous_w,
    DispatchSchedule.ofContinuous_qg, DispatchSchedule.ofContinuous_lineP,
    DispatchSchedule.ofContinuous_lineQ, DistributionGrid.withLoadsAndPv_genPmax,
    DistributionGrid.withLoadsAndPv_genQmin, DistributionGrid.withLoadsAndPv_genQmax,
    DistributionGrid.withLoadsAndPv_voltMin, DistributionGrid.withLoadsAndPv_voltMax,
    DistributionGrid.withLoadsAndPv_angleMin, DistributionGrid.withLoadsAndPv_angleMax,
    DistributionGrid.withLoadsAndPv_lineRes, DistributionGrid.withLoadsAndPv_lineReact,
    DistributionGrid.withLoadsAndPv_thermA, DistributionGrid.withLoadsAndPv_thermB,
    DistributionGrid.withLoadsAndPv_lineSmax, DistributionGrid.withLoadsAndPv_thermC,
    DistributionGrid.withLoadsAndPv_pvAvail, DistributionGrid.withLoadsAndPv_socInit,
    DistributionGrid.withLoadsAndPv_effCh, DistributionGrid.withLoadsAndPv_effDs,
    DistributionGrid.withLoadsAndPv_deltaT, DistributionGrid.withLoadsAndPv_socMin,
    DistributionGrid.withLoadsAndPv_socMax, DistributionGrid.withLoadsAndPv_maxBatPower,
    netActiveInj_apply, netReactiveInj_apply,
    DistributionGrid.withLoadsAndPv_loadP, DistributionGrid.withLoadsAndPv_loadQ]
  have hMul : ∀ a b : ℝ, (G.effCh * G.deltaT) * a - (G.deltaT / G.effDs) * b =
      (G.effCh * a - b / G.effDs) * G.deltaT := fun a b ↦ by ring
  constructor
  · rintro ⟨hp, hq, hpg, hqg, hv, hohm, hth, hang, hangB, hpv, hsoc0, hsocS, hsocB, hch, hds,
      -, hpg0, hpv0, hch0, hds0, hsoc00, -⟩ row
    cases row
    case actBal p i t =>
      refine forall_bool_sign_mul_le_iff.mpr ?_ p
      have h := hp i t
      simp only [aroPrimalVec_lineP, aroPrimalVec_pg, aroPrimalVec_pv, aroPrimalVec_ds,
        aroPrimalVec_ch]
      rw [filter_bus_eq (G.withLoadsAndPv u.pl u.pv).fromBus G.fromBus rfl i,
        filter_bus_eq (G.withLoadsAndPv u.pl u.pv).toBus G.toBus rfl i] at h
      linarith
    case reactBal p i t =>
      refine forall_bool_sign_mul_le_iff.mpr ?_ p
      have h := hq i t
      simp only [aroPrimalVec_lineQ, aroPrimalVec_qg]
      rw [filter_bus_eq (G.withLoadsAndPv u.pl u.pv).fromBus G.fromBus rfl i,
        filter_bus_eq (G.withLoadsAndPv u.pl u.pv).toBus G.toBus rfl i] at h
      linarith
    case lineVolt p l t =>
      simp only [aroPrimalRhs_lineVolt]; rw [← mul_zero (if p then (1 : ℝ) else -1)]
      refine forall_bool_sign_mul_le_iff.mpr ?_ p
      simp only [aroPrimalVec_v, aroPrimalVec_lineP, aroPrimalVec_lineQ,
        DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus] at hohm ⊢
      linarith [hohm l t]
    case lineAngle p l t =>
      simp only [aroPrimalRhs_lineAngle]; rw [← mul_zero (if p then (1 : ℝ) else -1)]
      refine forall_bool_sign_mul_le_iff.mpr ?_ p
      simp only [aroPrimalVec_angle, aroPrimalVec_lineP, aroPrimalVec_lineQ,
        DistributionGrid.withLoadsAndPv_fromBus, DistributionGrid.withLoadsAndPv_toBus] at hang ⊢
      linarith [hang l t]
    case socDyn p i t =>
      refine forall_bool_sign_mul_le_iff.mpr ?_ p
      rcases t with ⟨tv, htv⟩
      cases tv with
      | zero =>
        have h := hsoc0 i htv
        simp only [aroPrimalVec_soc, aroPrimalVec_ch, aroPrimalVec_ds,
          ↓reduceIte, lt_self_iff_false, dite_eq_right False.elim]
        linarith [h, hMul (z.2.2.1 i ⟨0, htv⟩) (z.2.2.2.1 i ⟨0, htv⟩)]
      | succ k =>
        have h := hsocS i k htv
        simp only [aroPrimalVec_soc, aroPrimalVec_ch, aroPrimalVec_ds,
          Nat.succ_ne_zero, ↓reduceIte, dite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel]
        linarith [h, hMul (z.2.2.1 i ⟨k + 1, htv⟩) (z.2.2.2.1 i ⟨k + 1, htv⟩)]
    case pgMax i t => simp only [aroPrimalRhs_pgMax, aroPrimalVec_pg]; linarith [hpg i t]
    case qgMin i t => simp only [aroPrimalRhs_qgMin, aroPrimalVec_qg]; exact (hqg i t).1
    case qgMax i t => simp only [aroPrimalRhs_qgMax, aroPrimalVec_qg]; linarith [(hqg i t).2]
    case vMin i t => simp only [aroPrimalRhs_vMin, aroPrimalVec_v]; exact (hv i t).1
    case vMax i t => simp only [aroPrimalRhs_vMax, aroPrimalVec_v]; linarith [(hv i t).2]
    case angleMin i t => simp only [aroPrimalRhs_angleMin, aroPrimalVec_angle]; exact (hangB i t).1
    case angleMax i t =>
      simp only [aroPrimalRhs_angleMax, aroPrimalVec_angle]; linarith [(hangB i t).2]
    case therm l t r =>
      simp only [aroPrimalRhs_therm, aroPrimalVec_lineP, aroPrimalVec_lineQ]; linarith [hth l t r]
    case pvMax i t => simp only [aroPrimalRhs_pvMax, aroPrimalVec_pv]; linarith [hpv i t]
    case socMin i t => simp only [aroPrimalRhs_socMin, aroPrimalVec_soc]; exact (hsocB i t).1
    case socMax i t => simp only [aroPrimalRhs_socMax, aroPrimalVec_soc]; linarith [(hsocB i t).2]
    case chMax i t => simp only [aroPrimalRhs_chMax, aroPrimalVec_ch]; linarith [hch i t]
    case dsMax i t => simp only [aroPrimalRhs_dsMax, aroPrimalVec_ds]; linarith [hds i t]
    case pgNonneg i t => simp only [aroPrimalRhs_pgNonneg, aroPrimalVec_pg]; exact hpg0 i t
    case pvNonneg i t => simp only [aroPrimalRhs_pvNonneg, aroPrimalVec_pv]; exact hpv0 i t
    case chNonneg i t => simp only [aroPrimalRhs_chNonneg, aroPrimalVec_ch]; exact hch0 i t
    case dsNonneg i t => simp only [aroPrimalRhs_dsNonneg, aroPrimalVec_ds]; exact hds0 i t
    case socNonneg i t => simp only [aroPrimalRhs_socNonneg, aroPrimalVec_soc]; exact hsoc00 i t
  · intro hrow
    refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ⟨?_, ?_⟩,
      fun i t ↦ ⟨?_, ?_⟩, fun l t ↦ ?_, fun l t r ↦ ?_, fun l t ↦ ?_,
      fun i t ↦ ⟨?_, ?_⟩, fun i t ↦ ?_, fun i ht ↦ ?_, fun i t ht ↦ ?_, fun i t ↦ ⟨?_, ?_⟩,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ (hw i t).2.2,
      fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
      fun i t ↦ ⟨(hw i t).1, (hw i t).2.1⟩⟩
    · have h := forall_bool_sign_mul_le_iff.mp fun p ↦ hrow (.actBal p i t)
      simp only [aroPrimalVec_lineP, aroPrimalVec_pg, aroPrimalVec_pv, aroPrimalVec_ds,
        aroPrimalVec_ch] at h
      rw [filter_bus_eq (G.withLoadsAndPv u.pl u.pv).fromBus G.fromBus rfl i,
        filter_bus_eq (G.withLoadsAndPv u.pl u.pv).toBus G.toBus rfl i]
      linarith
    · have h := forall_bool_sign_mul_le_iff.mp fun p ↦ hrow (.reactBal p i t)
      simp only [aroPrimalVec_lineQ, aroPrimalVec_qg] at h
      rw [filter_bus_eq (G.withLoadsAndPv u.pl u.pv).fromBus G.fromBus rfl i,
        filter_bus_eq (G.withLoadsAndPv u.pl u.pv).toBus G.toBus rfl i]
      linarith
    · have h := hrow (.pgMax i t); simp at h; linarith
    · have h := hrow (.qgMin i t); simp at h; linarith
    · have h := hrow (.qgMax i t); simp at h; linarith
    · have h := hrow (.vMin i t); simp at h; linarith
    · have h := hrow (.vMax i t); simp at h; linarith
    · have h1 := hrow (.lineVolt true l t); have h2 := hrow (.lineVolt false l t)
      simp only [aroPrimalRhs_lineVolt, aroPrimalVec_v, aroPrimalVec_lineP, aroPrimalVec_lineQ,
        ↓reduceIte, Bool.false_eq_true, DistributionGrid.withLoadsAndPv_fromBus,
        DistributionGrid.withLoadsAndPv_toBus] at h1 h2 ⊢
      linarith
    · have h := hrow (.therm l t r); simp at h; linarith
    · have h1 := hrow (.lineAngle true l t); have h2 := hrow (.lineAngle false l t)
      simp only [aroPrimalRhs_lineAngle, aroPrimalVec_angle, aroPrimalVec_lineP, aroPrimalVec_lineQ,
        ↓reduceIte, Bool.false_eq_true, DistributionGrid.withLoadsAndPv_fromBus,
        DistributionGrid.withLoadsAndPv_toBus] at h1 h2 ⊢
      linarith
    · have h := hrow (.angleMin i t); simp at h; linarith
    · have h := hrow (.angleMax i t); simp at h; linarith
    · have h := hrow (.pvMax i t); simp at h; linarith
    · have h := forall_bool_sign_mul_le_iff.mp fun p ↦ hrow (.socDyn p i ⟨0, ht⟩)
      simp only [aroPrimalVec_soc, aroPrimalVec_ch, aroPrimalVec_ds,
        ↓reduceIte, lt_self_iff_false, dite_eq_right False.elim] at h
      linarith [h, hMul (z.2.2.1 i ⟨0, ht⟩) (z.2.2.2.1 i ⟨0, ht⟩)]
    · have h := forall_bool_sign_mul_le_iff.mp fun p ↦ hrow (.socDyn p i ⟨t + 1, ht⟩)
      simp only [aroPrimalVec_soc, aroPrimalVec_ch, aroPrimalVec_ds,
        Nat.succ_ne_zero, ↓reduceIte, dite_eq_left (Nat.succ_pos t), Nat.add_sub_cancel] at h
      linarith [h, hMul (z.2.2.1 i ⟨t + 1, ht⟩) (z.2.2.2.1 i ⟨t + 1, ht⟩)]
    · have h := hrow (.socMin i t); simp at h; linarith
    · have h := hrow (.socMax i t); simp at h; linarith
    · have h := hrow (.chMax i t); simp at h; linarith
    · have h := hrow (.dsMax i t); simp at h; linarith
    · simpa using hrow (.pgNonneg i t)
    · simpa using hrow (.pvNonneg i t)
    · simpa using hrow (.chNonneg i t)
    · simpa using hrow (.dsNonneg i t)
    · simpa using hrow (.socNonneg i t)

/-- Extract a feasible `AroDualVars` from any dual-feasible inequality vector
`y : AroDualRowIdx B L T R → ℝ`. -/
lemma aroDualFeasible_aroDualVarsOfVec [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) {y : AroDualRowIdx B L T R → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (aroPrimalMatrix G) (aroPrimalCost G) y) :
    AroDualFeasible G (aroDualVarsOfVec y) := by
  have hcol := funext_iff.mp hy.transpose_mulVec_eq
  simp_rw [aroPrimalMatrix_transpose_mulVec] at hcol
  rw [aroDualFeasible_iff]
  refine ⟨fun l t r ↦ neg_nonpos.mpr (hy.nonneg _), fun i t ↦ neg_nonpos.mpr (hy.nonneg _),
    fun i t ↦ hy.nonneg _, fun i t ↦ neg_nonpos.mpr (hy.nonneg _), fun i t ↦ hy.nonneg _,
    fun i t ↦ neg_nonpos.mpr (hy.nonneg _), fun i t ↦ neg_nonpos.mpr (hy.nonneg _),
    fun i t ↦ hy.nonneg _, fun i t ↦ neg_nonpos.mpr (hy.nonneg _),
    fun i t ↦ neg_nonpos.mpr (hy.nonneg _), fun i t ↦ neg_nonpos.mpr (hy.nonneg _),
    fun i t ↦ hy.nonneg _, fun i t ↦ neg_nonpos.mpr (hy.nonneg _),
    fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_,
    fun i t ↦ by simpa using hcol (.qg i t),
    fun i t ↦ by simpa using hcol (.v i t),
    fun i t ↦ by simpa using hcol (.angle i t),
    fun l t ↦ by simpa using hcol (.lineP l t),
    fun l t ↦ by simpa using hcol (.lineQ l t)⟩
  · have h := hcol (.pg i t); have hs := hy.nonneg (.pgNonneg i t); simp at h ⊢; linarith
  · have h := hcol (.pv i t); have hs := hy.nonneg (.pvNonneg i t); simp at h ⊢; linarith
  · have h := hcol (.ds i t); have hs := hy.nonneg (.dsNonneg i t); simp at h ⊢; linarith
  · have h := hcol (.ch i t); have hs := hy.nonneg (.chNonneg i t); simp at h ⊢; linarith
  · have h := hcol (.soc i t); have hs := hy.nonneg (.socNonneg i t)
    simp at h ⊢; split_ifs at h ⊢ <;> linarith

/-- Exact equivalence between `AroDualFeasible G μ` and unrestricted-variable inequality LP
dual feasibility for `(aroPrimalMatrix G, aroPrimalCost G)` with slack multipliers. -/
theorem aroDual_iff_isUnrestrictedIneqDualFeasible [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq B] [DecidableEq L]
    (G : DistributionGrid B L T R) (μ : AroDualVars B L T R) :
    AroDualFeasible G μ ↔
      ∃ slack : Fin 5 → B → Fin T → ℝ,
        LinearProgramming.IsUnrestrictedIneqDualFeasible
          (aroPrimalMatrix G) (aroPrimalCost G) (aroDualVec μ slack) := by
  constructor
  · intro hμ
    rw [aroDualFeasible_iff] at hμ
    rcases hμ with ⟨he, hf, hgMin, hgMax, hhMin, hhMax, hi, hkMin, hkMax, hl, hm, hnMin, hnMax,
      hpg, hpv, hds, hch, hsoc, hqg, hv, hang, hlp, hlq⟩
    let slack : Fin 5 → B → Fin T → ℝ := fun k i t ↦
      match k with
      | 0 => G.gridPrice i t - (-μ.a i t + μ.f i t)
      | 1 => G.pvOpCost - (-μ.a i t + μ.iDual i t)
      | 2 => -(μ.a i t - (G.effCh * G.deltaT) * μ.j i t + μ.lDual i t)
      | 3 => G.batOpCost - ((G.deltaT / G.effDs) * μ.j i t - μ.a i t + μ.mDual i t)
      | 4 => -(μ.j i t - (if h : t.val + 1 < T then μ.j i ⟨t.val + 1, h⟩ else 0) +
          μ.kMin i t + μ.kMax i t)
    refine ⟨slack, LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mpr ⟨funext fun col ↦ ?_,
      fun row ↦ ?_⟩⟩
    · rw [aroPrimalMatrix_transpose_mulVec, aroDualVarsOfVec_aroDualVec]
      cases col with
      | pg i t => simp [slack]
      | pv i t => simp [slack]
      | ch i t => simp [slack]
      | ds i t => simp [slack]
      | soc i t => simp [slack]
      | v i t => simp only [aroPrimalCost_v]; exact hv i t
      | angle i t => simp only [aroPrimalCost_angle]; exact hang i t
      | qg i t => simp only [aroPrimalCost_qg]; exact hqg i t
      | lineP l t => simp only [aroPrimalCost_lineP]; exact hlp l t
      | lineQ l t => simp only [aroPrimalCost_lineQ]; exact hlq l t
    · cases row
      case pgMax i t => simp [hf i t]
      case qgMin i t => simp [hgMin i t]
      case qgMax i t => simp [hgMax i t]
      case vMin i t => simp [hhMin i t]
      case vMax i t => simp [hhMax i t]
      case angleMin i t => simp [hnMin i t]
      case angleMax i t => simp [hnMax i t]
      case therm l t r => simp [he l t r]
      case pvMax i t => simp [hi i t]
      case socMin i t => simp [hkMin i t]
      case socMax i t => simp [hkMax i t]
      case chMax i t => simp [hl i t]
      case dsMax i t => simp [hm i t]
      case pgNonneg i t => simp [slack, sub_nonneg.mpr (hpg i t)]
      case pvNonneg i t => simp [slack, sub_nonneg.mpr (hpv i t)]
      case chNonneg i t => simp [slack]; linarith [hch i t]
      case dsNonneg i t => simp [slack, sub_nonneg.mpr (hds i t)]
      case socNonneg i t => simp [slack]; linarith [hsoc i t]
      all_goals (rename Bool => p; cases p <;> simp)
  · rintro ⟨slack, hy⟩
    have h := aroDualFeasible_aroDualVarsOfVec G hy
    rwa [aroDualVarsOfVec_aroDualVec] at h

private lemma w_bounds_of_isContinuousDispatchFeasible [Fintype L] [DecidableEq B]
    {G : DistributionGrid B L T R} {x : InvestmentPlan B} {y : DispatchSchedule B L T}
    (hy : IsContinuousDispatchFeasible G x y) :
    ∀ i t, 0 ≤ y.w i t ∧ y.w i t ≤ 1 ∧ y.w i t ≤ x.nuBat i := by
  rw [isContinuousDispatchFeasible_iff] at hy
  rcases hy with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -, -, -, -, -, hw01⟩
  exact fun i t ↦ ⟨(hw01 i t).1, (hw01 i t).2, hw i t⟩

private lemma dispatchSchedule_eq_ofContinuous_of_w_eq {B L : Type*} {T : ℕ}
    {w : B → Fin T → ℝ} {y : DispatchSchedule B L T} (hw : y.w = w) :
    DispatchSchedule.ofContinuous w
      (y.pg, y.pv, y.ch, y.ds, y.soc, y.v, y.angle, y.qg, y.lineP, y.lineQ) = y := by
  ext <;> simp [hw]

/-- Weak LP duality for the continuous-relaxation ARO operational subproblem: any dual feasible
`μ` provides a lower bound `aroDualObj G x w u μ` on `totalOpCost` for every continuous-feasible
dispatch schedule `y` with `y.w = w`. -/
theorem aro_single_weak_duality [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T) (y : DispatchSchedule B L T) (μ : AroDualVars B L T R)
    (hy : IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y)
    (hyw : y.w = w) (hμ : AroDualFeasible G μ) :
    aroDualObj G x w u μ ≤ totalOpCost (G.withLoadsAndPv u.pl u.pv) y := by
  classical
  have hw := w_bounds_of_isContinuousDispatchFeasible hy
  rw [hyw] at hw
  let z : ContinuousDispatch B L T :=
    (y.pg, y.pv, y.ch, y.ds, y.soc, y.v, y.angle, y.qg, y.lineP, y.lineQ)
  have hy' : IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x
      (DispatchSchedule.ofContinuous w z) := by
    rwa [dispatchSchedule_eq_ofContinuous_of_w_eq hyw]
  obtain ⟨slack, hslack⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μ).mp hμ
  have hweak := LinearProgramming.unrestrictedIneq_weak_duality
    ((aroPrimal_iff_isUnrestrictedIneqPrimalFeasible G x w hw u z).mp hy') hslack
  rwa [aroPrimalRhs_dot_aroDualVec, aroPrimalCost_dot_aroPrimalVec,
    dispatchSchedule_eq_ofContinuous_of_w_eq hyw] at hweak

/-- Strong LP duality and simultaneous primal/dual attainment for the continuous-relaxation ARO
operational subproblem whenever both primal (with `y.w = w`) and dual are feasible. -/
theorem aro_single_strong_duality [Fintype B] [Fintype L] [Fintype R] [DecidableEq B]
    (G : DistributionGrid B L T R) (x : InvestmentPlan B) (w : B → Fin T → ℝ)
    (u : UncertaintyPoint B T)
    (hP : ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧ y.w = w)
    (hD : ∃ μ : AroDualVars B L T R, AroDualFeasible G μ) :
    sInf { z : ℝ | ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧
      y.w = w ∧ totalOpCost (G.withLoadsAndPv u.pl u.pv) y = z } =
    sSup ((aroDualObj G x w u ·) '' {μ | AroDualFeasible G μ}) ∧
    ∃ (yStar : DispatchSchedule B L T) (μStar : AroDualVars B L T R),
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x yStar ∧
      yStar.w = w ∧ AroDualFeasible G μStar ∧
      totalOpCost (G.withLoadsAndPv u.pl u.pv) yStar = aroDualObj G x w u μStar := by
  classical
  obtain ⟨y₀, hy₀, hy₀w⟩ := hP; obtain ⟨μ₀, hμ₀⟩ := hD
  have hw := w_bounds_of_isContinuousDispatchFeasible hy₀; rw [hy₀w] at hw
  let toZ (y : DispatchSchedule B L T) : ContinuousDispatch B L T :=
    (y.pg, y.pv, y.ch, y.ds, y.soc, y.v, y.angle, y.qg, y.lineP, y.lineQ)
  have hPLP : ∃ v : AroPrimalVarIdx B L T → ℝ, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (aroPrimalMatrix G) (aroPrimalRhs G x w u) v :=
    ⟨aroPrimalVec (toZ y₀), (aroPrimal_iff_isUnrestrictedIneqPrimalFeasible G x w hw u (toZ y₀)).mp
      (by rwa [dispatchSchedule_eq_ofContinuous_of_w_eq hy₀w])⟩
  obtain ⟨slack₀, hslack₀⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μ₀).mp hμ₀
  have hDLP : ∃ y, LinearProgramming.IsUnrestrictedIneqDualFeasible
      (aroPrimalMatrix G) (aroPrimalCost G) y := ⟨aroDualVec μ₀ slack₀, hslack₀⟩
  obtain ⟨vStar, yStarLP, hvOpt, hyOpt, hAttEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hPLP hDLP
  have hPrimalSet : { z : ℝ | ∃ y : DispatchSchedule B L T,
      IsContinuousDispatchFeasible (G.withLoadsAndPv u.pl u.pv) x y ∧
      y.w = w ∧ totalOpCost (G.withLoadsAndPv u.pl u.pv) y = z } =
      (aroPrimalCost G ⬝ᵥ ·) '' { v | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (aroPrimalMatrix G) (aroPrimalRhs G x w u) v } := by
    ext val; simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨y, hy, hyw', rfl⟩
      exact ⟨aroPrimalVec (toZ y), (aroPrimal_iff_isUnrestrictedIneqPrimalFeasible G x w hw u
        (toZ y)).mp (by rwa [dispatchSchedule_eq_ofContinuous_of_w_eq hyw']),
        by rw [aroPrimalCost_dot_aroPrimalVec, dispatchSchedule_eq_ofContinuous_of_w_eq hyw']⟩
    · rintro ⟨v, hv, rfl⟩; rw [← aroPrimalVec_aroContinuousDispatchOfPrimalVec v] at hv ⊢
      exact ⟨DispatchSchedule.ofContinuous w (aroContinuousDispatchOfPrimalVec v),
        (aroPrimal_iff_isUnrestrictedIneqPrimalFeasible G x w hw u _).mpr hv, rfl,
        (aroPrimalCost_dot_aroPrimalVec G u w _).symm⟩
  have hDualSet : ((aroDualObj G x w u ·) '' {μ | AroDualFeasible G μ}) =
      (aroPrimalRhs G x w u ⬝ᵥ ·) '' { y | LinearProgramming.IsUnrestrictedIneqDualFeasible
        (aroPrimalMatrix G) (aroPrimalCost G) y } := by
    ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨μ, hμ, rfl⟩
      obtain ⟨slack, hslack⟩ := (aroDual_iff_isUnrestrictedIneqDualFeasible G μ).mp hμ
      exact ⟨aroDualVec μ slack, hslack, aroPrimalRhs_dot_aroDualVec G x w u μ slack⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨aroDualVarsOfVec y, aroDualFeasible_aroDualVarsOfVec G hy,
        (aroPrimalRhs_dot_eq G x w u y).symm⟩
  rw [hPrimalSet, hDualSet]; refine ⟨?_, ?_⟩
  · exact
      LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible
        hPLP hDLP
  have hvFeas := hvOpt.isUnrestrictedIneqPrimalFeasible
  rw [← aroPrimalVec_aroContinuousDispatchOfPrimalVec vStar] at hvFeas
  refine ⟨DispatchSchedule.ofContinuous w (aroContinuousDispatchOfPrimalVec vStar),
    aroDualVarsOfVec yStarLP,
    (aroPrimal_iff_isUnrestrictedIneqPrimalFeasible G x w hw u _).mpr hvFeas, rfl,
    aroDualFeasible_aroDualVarsOfVec G hyOpt.isUnrestrictedIneqDualFeasible, ?_⟩
  rw [← aroPrimalCost_dot_aroPrimalVec G u w _, aroPrimalVec_aroContinuousDispatchOfPrimalVec,
    hAttEq, aroPrimalRhs_dot_eq]

end AroSubproblemLpDuality

end Papers.arxiv_2503_17839
