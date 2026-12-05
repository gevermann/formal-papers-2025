module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2503_16239.SpectralDecomp

import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Multivariable Partial Derivatives and Spectral Mapping Theorem

This module establishes the multivariable complex Taylor calculus and ordered multivariable
holomorphic matrix functional calculus used for Generalized Double Operator Integrals:

1. **Multivariable partial derivatives (`multivarPartialDeriv`)**: iterated partial derivatives
   in `Fin r → ℂ`, analyticity preservation, index additivity (`multivarPartialDeriv_add_index`),
   bivariate Cauchy estimates (`norm_bivarPartialDeriv_le`), and polydisc Taylor series
   convergence (`hasSum_multivar_taylor`).
2. **Spectral factors and multivariable matrix functional calculus (`spectralFactor`,
   `multivarMatrixFun`, `orderedAnalyticEval`)**: multiplicative orthogonality of spectral factors,
   the `κ`-partition spectral mapping theorem (`multivarMatrixFun_eq_kappa_split`), monomial
   evaluation, and convergent ordered power-series representation
   (`hasSum_multivarMatrixFun_tsum`, `multivarMatrixFun_eq_orderedAnalyticEval`).

## Main declarations

* `Papers.arxiv_2503_16239.multivarPartialDeriv`,
  `Papers.arxiv_2503_16239.analyticAt_multivarPartialDeriv`,
  `Papers.arxiv_2503_16239.analyticOnNhd_multivarPartialDeriv`,
  `Papers.arxiv_2503_16239.multivarPartialDeriv_add_index`,
  `Papers.arxiv_2503_16239.norm_bivarPartialDeriv_le`,
  `Papers.arxiv_2503_16239.hasSum_multivar_taylor`:
  multivariable partial derivatives, Cauchy estimates, and polydisc Taylor series.
* `Papers.arxiv_2503_16239.spectralFactor`,
  `Papers.arxiv_2503_16239.spectralFactor_mul_spectralFactor`,
  `Papers.arxiv_2503_16239.spectralFactor_eq_zero_of_nilpotencyClass_le`,
  `Papers.arxiv_2503_16239.spectralFactor_ne_zero_of_lt_nilpotencyClass`: canonical spectral
  factors.
* `Papers.arxiv_2503_16239.multivarMatrixFun`, `Papers.arxiv_2503_16239.orderedAnalyticEval`,
  `Papers.arxiv_2503_16239.multivarMatrixFun_eq_kappa_split`,
  `Papers.arxiv_2503_16239.multivarMatrixFun_monomial`,
  `Papers.arxiv_2503_16239.hasSum_multivarMatrixFun_tsum`,
  `Papers.arxiv_2503_16239.multivarMatrixFun_eq_orderedAnalyticEval`:
  Theorem 1 (multivariable spectral mapping theorem).

## Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - Theorem 1 (`\label{thm: Spectral Mapping Theorem for r Variables}`, lines 195–228):
    `Papers.arxiv_2503_16239.multivarMatrixFun`,
    `Papers.arxiv_2503_16239.multivarMatrixFun_eq_kappa_split`,
    `Papers.arxiv_2503_16239.hasSum_multivarMatrixFun_tsum`,
    `Papers.arxiv_2503_16239.multivarMatrixFun_eq_orderedAnalyticEval`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix Topology
open scoped ENNReal NNReal

/-! ### 1. Multivariable Partial Derivatives and Polydisc Taylor Expansion -/

section MultivarPartialDeriv

/-- Iterated complex partial derivative `∂_{z₀}^{q₀} ⋯ ∂_{z_{r-1}}^{q_{r-1}} f(z)`. -/
noncomputable def multivarPartialDeriv :
    {r : ℕ} → (Fin r → ℕ) → ((Fin r → ℂ) → ℂ) → (Fin r → ℂ) → ℂ
  | 0, _, f, z => f z
  | _ + 1, q, f, z =>
      iteratedDeriv (q 0)
        (fun w ↦ multivarPartialDeriv (Fin.tail q)
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z)) (z 0)

@[simp, grind =]
theorem multivarPartialDeriv_zero_dim (q : Fin 0 → ℕ) (f : (Fin 0 → ℂ) → ℂ) (z : Fin 0 → ℂ) :
    multivarPartialDeriv q f z = f z := rfl

/-- Recursive unfolding of `multivarPartialDeriv` in dimension `r + 1`. -/
theorem multivarPartialDeriv_succ {r : ℕ} (q : Fin (r + 1) → ℕ) (f : (Fin (r + 1) → ℂ) → ℂ)
    (z : Fin (r + 1) → ℂ) :
    multivarPartialDeriv q f z =
      iteratedDeriv (q 0)
        (fun w ↦ multivarPartialDeriv (Fin.tail q)
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z)) (z 0) := rfl

@[simp, grind =]
theorem multivarPartialDeriv_zero {r : ℕ} (f : (Fin r → ℂ) → ℂ) (z : Fin r → ℂ) :
    multivarPartialDeriv (0 : Fin r → ℕ) f z = f z := by
  induction r with
  | zero => rfl
  | succ n ih =>
    have htz : Fin.tail (0 : Fin (n + 1) → ℕ) = 0 := rfl
    rw [multivarPartialDeriv_succ, Pi.zero_apply, iteratedDeriv_zero, htz, ih, Fin.cons_self_tail]

/-- Constant scalar multiplication commutes with `multivarPartialDeriv`. -/
theorem multivarPartialDeriv_const_mul {r : ℕ} (q : Fin r → ℕ) (c : ℂ)
    (f : (Fin r → ℂ) → ℂ) (z : Fin r → ℂ) :
    multivarPartialDeriv q (fun x ↦ c * f x) z = c * multivarPartialDeriv q f z := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [multivarPartialDeriv_succ, multivarPartialDeriv_succ]
    simp_rw [ih, iteratedDeriv_const_mul_field]

/-- Two-variable `multivarPartialDeriv` agrees with `bivarPartialDeriv`. -/
theorem multivarPartialDeriv_two_eq_bivarPartialDeriv (q₁ q₂ : ℕ) (f : (Fin 2 → ℂ) → ℂ)
    (z₁ z₂ : ℂ) :
    multivarPartialDeriv ![q₁, q₂] f ![z₁, z₂] =
      bivarPartialDeriv q₁ q₂ (fun p ↦ f ![p.1, p.2]) z₁ z₂ := by
  rw [multivarPartialDeriv_succ, bivarPartialDeriv_def]; simp only [Matrix.cons_val_zero]
  congr 1

/-- Three-variable `multivarPartialDeriv` agrees with `trivarPartialDeriv`. -/
theorem multivarPartialDeriv_three_eq_trivarPartialDeriv (q₁ q₂ q₃ : ℕ)
    (f : (Fin 3 → ℂ) → ℂ) (z₁ z₂ z₃ : ℂ) :
    multivarPartialDeriv ![q₁, q₂, q₃] f ![z₁, z₂, z₃] =
      trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ f ![p.1, p.2.1, p.2.2]) z₁ z₂ z₃ := by
  rw [multivarPartialDeriv_succ, trivarPartialDeriv_def]; simp only [Matrix.cons_val_zero]
  congr 1

/-- `multivarPartialDeriv` of a coordinate product factors coordinatewise. -/
theorem multivarPartialDeriv_of_pi {r : ℕ} (q : Fin r → ℕ) (g : Fin r → ℂ → ℂ) (z : Fin r → ℂ) :
    multivarPartialDeriv q (fun x ↦ ∏ l : Fin r, g l (x l)) z =
      ∏ l : Fin r, iteratedDeriv (q l) (g l) (z l) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [multivarPartialDeriv_succ, Fin.prod_univ_succ]
    have hfun : (fun w ↦ multivarPartialDeriv (Fin.tail q)
          (fun y ↦ ∏ l : Fin (n + 1), g l (Fin.cons (α := fun _ ↦ ℂ) w y l)) (Fin.tail z)) =
        fun w ↦ g 0 w * ∏ j : Fin n, iteratedDeriv (q j.succ) (g j.succ) (z j.succ) := by
      ext w
      have hprod : (fun y : Fin n → ℂ ↦
            ∏ l : Fin (n + 1), g l (Fin.cons (α := fun _ ↦ ℂ) w y l)) =
          fun y ↦ g 0 w * ∏ j : Fin n, g j.succ (y j) := by
        ext y; rw [Fin.prod_univ_succ]; rfl
      rw [hprod, multivarPartialDeriv_const_mul, ih]; rfl
    rw [hfun, iteratedDeriv_mul_const_field]

private lemma analyticAt_iteratedDeriv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : E → ℂ} {x₀ : E} (hβ : AnalyticAt ℂ β x₀) (v : E) (q : ℕ) :
    AnalyticAt ℂ (fun p ↦ iteratedDeriv q (fun t : ℂ ↦ β (p + t • v)) 0) x₀ := by
  induction q generalizing β with
  | zero => simpa using hβ
  | succ q ih =>
    have hdir : AnalyticAt ℂ (fun p ↦ deriv (fun t : ℂ ↦ β (p + t • v)) 0) x₀ := by
      obtain ⟨r, hr, hU⟩ := hβ.exists_ball_analyticOnNhd
      have hev : (fun p ↦ deriv (fun t : ℂ ↦ β (p + t • v)) 0) =ᶠ[𝓝 x₀]
          fun p ↦ fderiv ℂ β p v := by
        filter_upwards [Metric.ball_mem_nhds x₀ hr] with p hp
        have hline : HasDerivAt (fun t : ℂ ↦ p + t • v) v (0 : ℂ) := by
          simpa only [zero_add, one_smul] using
            (hasDerivAt_const (0 : ℂ) p).fun_add ((hasDerivAt_id' (0 : ℂ)).smul_const v)
        have hf : HasFDerivAt β (fderiv ℂ β p) (p + (0 : ℂ) • v) := by
          simpa only [zero_smul, add_zero] using (hU p hp).differentiableAt.hasFDerivAt
        exact (hf.comp_hasDerivAt (0 : ℂ) hline).deriv
      exact (((ContinuousLinearMap.apply ℂ ℂ v : (E →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt
        (fderiv ℂ β x₀)).comp hβ.fderiv).congr hev.symm
    refine (ih hdir).congr ?_
    filter_upwards [hβ.eventually_analyticAt] with p _
    rw [iteratedDeriv_succ']; congr 1; ext t
    have ht : (fun u ↦ β (p + (t + u) • v)) = fun u ↦ β ((p + t • v) + u • v) := by
      ext u; rw [add_smul, add_assoc]
    have hs : deriv (fun u ↦ β (p + (t + u) • v)) 0 = deriv (fun s ↦ β (p + s • v)) t := by
      simpa only [add_zero] using (deriv_comp_const_add (fun s ↦ β (p + s • v)) t) (x := 0)
    exact (congrArg (fun g : ℂ → ℂ ↦ deriv g 0) ht).symm.trans hs

private lemma continuous_fin_cons {n : ℕ} :
    Continuous (fun p : ℂ × (Fin n → ℂ) ↦ Fin.cons (α := fun _ ↦ ℂ) p.1 p.2) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun j ↦ (continuous_apply j).comp continuous_snd) i

private def finConsCLM (n : ℕ) : ℂ × (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) where
  toFun p := Fin.cons (α := fun _ ↦ ℂ) p.1 p.2
  map_add' _ _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  map_smul' _ _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  cont := continuous_fin_cons

private lemma analyticAt_param_multivarPartialDeriv {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {r : ℕ} (q : Fin r → ℕ) :
    ∀ {g : P × (Fin r → ℂ) → ℂ} {p₀ : P} {z₀ : Fin r → ℂ},
      AnalyticAt ℂ g (p₀, z₀) →
      AnalyticAt ℂ
        (fun x : P × (Fin r → ℂ) ↦ multivarPartialDeriv q (fun y ↦ g (x.1, y)) x.2)
        (p₀, z₀) := by
  induction r generalizing P with
  | zero => intro g p₀ z₀ hg; simpa only [multivarPartialDeriv_zero_dim] using hg
  | succ n ih =>
    intro g p₀ z₀ hg
    let L : (P × ℂ) × (Fin n → ℂ) →L[ℂ] P × (Fin (n + 1) → ℂ) :=
      { toFun := fun x ↦ (x.1.1, Fin.cons (α := fun _ ↦ ℂ) x.1.2 x.2)
        map_add' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        cont := (continuous_fst.comp continuous_fst).prodMk
          (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) }
    have hg' : AnalyticAt ℂ (g ∘ L) ((p₀, z₀ 0), Fin.tail z₀) :=
      hg.comp_of_eq (L.analyticAt _) (Prod.ext rfl (Fin.cons_self_tail z₀))
    have hH := ih (Fin.tail q) hg'
    have hdir := analyticAt_iteratedDeriv_dir hH (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ)) (q 0)
    let R : P × (Fin (n + 1) → ℂ) →L[ℂ] (P × ℂ) × (Fin n → ℂ) :=
      { toFun := fun x ↦ ((x.1, x.2 0), Fin.tail x.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
          (continuous_pi fun j ↦ (continuous_apply j.succ).comp continuous_snd) }
    refine (hdir.comp_of_eq (R.analyticAt (p₀, z₀)) rfl).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfun : (fun t : ℂ ↦ multivarPartialDeriv (Fin.tail q)
          (fun y ↦ (g ∘ L) ((R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).1, y))
          (R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).2) =
        fun t : ℂ ↦ multivarPartialDeriv (Fin.tail q)
          (fun y ↦ g (x.1, Fin.cons (α := fun _ ↦ ℂ) (x.2 0 + t) y)) (Fin.tail x.2) := by
      ext t
      have h1 : (fun y ↦ (g ∘ L) ((R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).1, y)) =
          fun y ↦ g (x.1, Fin.cons (α := fun _ ↦ ℂ) (x.2 0 + t) y) := by
        have hRx : R x = ((x.1, x.2 0), Fin.tail x.2) := rfl
        have hL : ∀ a b, (g ∘ L) (a, b) = g (a.1, Fin.cons a.2 b) := fun _ _ ↦ rfl
        funext y; rw [hL]; simp [hRx]
      have h2 : (R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).2 = Fin.tail x.2 := by
        have hRx : R x = ((x.1, x.2 0), Fin.tail x.2) := rfl
        simp [hRx]
      rw [h1, h2]
    change iteratedDeriv (q 0) (fun t ↦ multivarPartialDeriv (Fin.tail q)
      (fun y ↦ (g ∘ L) ((R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).1, y))
      (R x + t • (((0 : P), (1 : ℂ)), (0 : Fin n → ℂ))).2) 0 = _
    rw [hfun]
    simpa only [add_zero, multivarPartialDeriv_succ] using congrFun
      (iteratedDeriv_comp_const_add (q 0) (fun w ↦ multivarPartialDeriv (Fin.tail q)
        (fun y ↦ g (x.1, Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail x.2)) (x.2 0)) 0

/-- If `f` is analytic at `z`, then `multivarPartialDeriv q f` is analytic at `z`. -/
theorem analyticAt_multivarPartialDeriv {r : ℕ} (q : Fin r → ℕ) {f : (Fin r → ℂ) → ℂ}
    {z : Fin r → ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (multivarPartialDeriv q f) z :=
  (analyticAt_param_multivarPartialDeriv q (P := ℂ) (p₀ := (0 : ℂ))
    (hf.comp analyticAt_snd)).comp
    ((analyticAt_const : AnalyticAt ℂ (fun _ : Fin r → ℂ ↦ (0 : ℂ)) z).prod analyticAt_id)

/-- If `f` is analytic on `U`, then `multivarPartialDeriv q f` is analytic on `U`. -/
theorem analyticOnNhd_multivarPartialDeriv {r : ℕ} (q : Fin r → ℕ) {f : (Fin r → ℂ) → ℂ}
    {U : Set (Fin r → ℂ)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (multivarPartialDeriv q f) U :=
  fun z hz ↦ analyticAt_multivarPartialDeriv q (hf z hz)

private lemma deriv_param_iteratedDeriv {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (q₂ : ℕ) :
    deriv (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₁ =
      iteratedDeriv q₂ (fun w₂ ↦ deriv (fun w₁ ↦ β (w₁, w₂)) z₁) z₂ := by
  induction q₂ generalizing β with
  | zero => simp
  | succ q₂ ih =>
    let β' : ℂ × ℂ → ℂ := fun p ↦ deriv (fun u ↦ β (p.1, u)) p.2
    have hβ' : AnalyticAt ℂ β' (z₁, z₂) := by
      refine (analyticAt_iteratedDeriv_dir hβ (0, 1) 1).congr
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hfun : (fun t : ℂ ↦ β (p + t • ((0 : ℂ), (1 : ℂ)))) =
          fun t : ℂ ↦ β (p.1, p.2 + t) := by ext t; congr 1; ext <;> simp
      change iteratedDeriv 1 (fun t : ℂ ↦ β (p + t • ((0 : ℂ), (1 : ℂ)))) 0 = _
      rw [hfun, iteratedDeriv_one]
      simpa only [add_zero] using deriv_comp_const_add (fun u ↦ β (p.1, u)) p.2 (x := 0)
    have hstep : (fun w₁ ↦ iteratedDeriv (q₂ + 1) (fun w₂ ↦ β (w₁, w₂)) z₂) =
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β' (w₁, w₂)) z₂ := by ext w₁; rw [iteratedDeriv_succ']
    rw [hstep, ih hβ']
    have hev : (fun w₂ ↦ deriv (fun w₁ ↦ β' (w₁, w₂)) z₁) =ᶠ[𝓝 z₂]
        fun w₂ ↦ deriv (fun u ↦ deriv (fun w₁ ↦ β (w₁, u)) z₁) w₂ := by
      filter_upwards [((continuous_const : Continuous (fun _ : ℂ ↦ z₁)).prodMk
        continuous_id).continuousAt.eventually hβ.eventually_analyticAt] with w₂ hw₂
      have hc := bivarPartialDeriv_comm (q₁ := 1) (q₂ := 1) hw₂
      simpa only [bivarPartialDeriv_def, iteratedDeriv_one, id_eq] using hc
    rw [hev.iteratedDeriv_eq q₂]
    exact congrFun (iteratedDeriv_succ' (n := q₂)
      (f := fun w₂ ↦ deriv (fun w₁ ↦ β (w₁, w₂)) z₁)).symm z₂

private lemma deriv_param_multivarPartialDeriv {r : ℕ} (β : Fin r → ℕ) :
    ∀ {g : ℂ × (Fin r → ℂ) → ℂ} {w₀ : ℂ} {z₀ : Fin r → ℂ},
      AnalyticAt ℂ g (w₀, z₀) →
      deriv (fun w ↦ multivarPartialDeriv β (fun y ↦ g (w, y)) z₀) w₀ =
        multivarPartialDeriv β (fun y ↦ deriv (fun w ↦ g (w, y)) w₀) z₀ := by
  induction r with
  | zero => intro g w₀ z₀ _; rfl
  | succ n ih =>
    intro g w₀ z₀ hg
    let L : (ℂ × ℂ) × (Fin n → ℂ) →L[ℂ] ℂ × (Fin (n + 1) → ℂ) :=
      { toFun := fun x ↦ (x.1.1, Fin.cons (α := fun _ ↦ ℂ) x.1.2 x.2)
        map_add' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        map_smul' := fun _ _ ↦ Prod.ext rfl (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
        cont := (continuous_fst.comp continuous_fst).prodMk
          (continuous_fin_cons.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) }
    have hg_map : AnalyticAt ℂ (g ∘ L) ((w₀, z₀ 0), Fin.tail z₀) :=
      hg.comp_of_eq (L.analyticAt _) (Prod.ext rfl (Fin.cons_self_tail z₀))
    let H : ℂ × ℂ → ℂ := fun p ↦ multivarPartialDeriv (Fin.tail β)
      (fun y' ↦ g (p.1, Fin.cons (α := fun _ ↦ ℂ) p.2 y')) (Fin.tail z₀)
    have hH_param : AnalyticAt ℂ (fun x : (ℂ × ℂ) × (Fin n → ℂ) ↦
        multivarPartialDeriv (Fin.tail β) (fun y ↦ (g ∘ L) (x.1, y)) x.2)
        ((w₀, z₀ 0), Fin.tail z₀) :=
      analyticAt_param_multivarPartialDeriv (Fin.tail β) hg_map
    have hH : AnalyticAt ℂ H (w₀, z₀ 0) :=
      hH_param.comp_of_eq (analyticAt_id.prod
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × ℂ ↦ Fin.tail z₀) (w₀, z₀ 0))) rfl
    rw [multivarPartialDeriv_succ]
    change deriv (fun w ↦ iteratedDeriv (β 0) (fun u ↦ H (w, u)) (z₀ 0)) w₀ = _
    rw [deriv_param_iteratedDeriv hH (β 0)]
    have htend : ContinuousAt (fun u ↦ (w₀, Fin.cons (α := fun _ ↦ ℂ) u (Fin.tail z₀))) (z₀ 0) :=
      (continuous_const.prodMk (continuous_fin_cons.comp
        (continuous_id.prodMk continuous_const))).continuousAt
    have hev : (fun u ↦ deriv (fun w ↦ H (w, u)) w₀) =ᶠ[𝓝 (z₀ 0)]
        fun u ↦ multivarPartialDeriv (Fin.tail β)
          (fun y' ↦ deriv (fun w ↦ g (w, Fin.cons (α := fun _ ↦ ℂ) u y')) w₀) (Fin.tail z₀) := by
      filter_upwards [htend.eventually (by simpa [Fin.cons_self_tail] using
        hg.eventually_analyticAt)] with u hu
      have hg_u : AnalyticAt ℂ (fun q : ℂ × (Fin n → ℂ) ↦
          g (q.1, Fin.cons (α := fun _ ↦ ℂ) u q.2)) (w₀, Fin.tail z₀) := by
        have hcons : AnalyticAt ℂ (fun q : ℂ × (Fin n → ℂ) ↦
            Fin.cons (α := fun _ ↦ ℂ) u q.2) (w₀, Fin.tail z₀) :=
          ((finConsCLM n).analyticAt (u, Fin.tail z₀)).comp_of_eq
            ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ × (Fin n → ℂ) ↦ u)
              (w₀, Fin.tail z₀)).prod analyticAt_snd) rfl
        exact hu.comp_of_eq (analyticAt_fst.prod hcons) rfl
      exact ih (Fin.tail β) hg_u
    exact hev.iteratedDeriv_eq (β 0)

private lemma iteratedDeriv_param_multivarPartialDeriv {r : ℕ} (k : ℕ) (β : Fin r → ℕ)
    {g : ℂ × (Fin r → ℂ) → ℂ} {w₀ : ℂ} {z₀ : Fin r → ℂ}
    (hg : AnalyticAt ℂ g (w₀, z₀)) :
    iteratedDeriv k (fun w ↦ multivarPartialDeriv β (fun y ↦ g (w, y)) z₀) w₀ =
      multivarPartialDeriv β (fun y ↦ iteratedDeriv k (fun w ↦ g (w, y)) w₀) z₀ := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    let g₁ : ℂ × (Fin r → ℂ) → ℂ := fun p ↦ deriv (fun w ↦ g (w, p.2)) p.1
    have hg₁ : AnalyticAt ℂ g₁ (w₀, z₀) := by
      refine (analyticAt_iteratedDeriv_dir hg (1, 0) 1).congr
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hfun : (fun t : ℂ ↦ g (p + t • ((1 : ℂ), (0 : Fin r → ℂ)))) =
          fun t : ℂ ↦ g (p.1 + t, p.2) := by ext t; congr 1; ext <;> simp
      change iteratedDeriv 1 (fun t : ℂ ↦ g (p + t • ((1 : ℂ), (0 : Fin r → ℂ)))) 0 = _
      rw [hfun, iteratedDeriv_one]
      simpa only [add_zero] using deriv_comp_const_add (fun w ↦ g (w, p.2)) p.1 (x := 0)
    have hev : (fun w ↦ deriv (fun u ↦ multivarPartialDeriv β (fun y ↦ g (u, y)) z₀) w) =ᶠ[𝓝 w₀]
        fun w ↦ multivarPartialDeriv β (fun y ↦ g₁ (w, y)) z₀ := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        hg.eventually_analyticAt] with w hw
      exact deriv_param_multivarPartialDeriv β hw
    rw [hev.iteratedDeriv_eq k, ih hg₁]
    congr 1; ext y; rw [iteratedDeriv_succ']

/-- Composition of `multivarPartialDeriv` orders for an analytic function:
`multivarPartialDeriv (q + α) f z = multivarPartialDeriv α (multivarPartialDeriv q f) z`. -/
theorem multivarPartialDeriv_add_index {r : ℕ} (q α : Fin r → ℕ) {f : (Fin r → ℂ) → ℂ}
    {z : Fin r → ℂ} (hf : AnalyticAt ℂ f z) :
    multivarPartialDeriv (q + α) f z = multivarPartialDeriv α (multivarPartialDeriv q f) z := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [multivarPartialDeriv_succ, multivarPartialDeriv_succ, Pi.add_apply]
    have hadd : iteratedDeriv (q 0 + α 0)
        (fun w ↦ multivarPartialDeriv (Fin.tail (q + α))
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z)) (z 0) =
      iteratedDeriv (α 0) (iteratedDeriv (q 0)
        (fun w ↦ multivarPartialDeriv (Fin.tail (q + α))
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z))) (z 0) := by
      rw [add_comm, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        Function.iterate_add_apply]
    rw [hadd]
    have htail : Fin.tail (q + α) = Fin.tail q + Fin.tail α := rfl
    have htend : ContinuousAt (fun w ↦ Fin.cons (α := fun _ ↦ ℂ) w (Fin.tail z)) (z 0) :=
      (continuous_fin_cons.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hev1 : (fun w ↦ multivarPartialDeriv (Fin.tail (q + α))
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z)) =ᶠ[𝓝 (z 0)]
        fun w ↦ multivarPartialDeriv (Fin.tail α) (multivarPartialDeriv (Fin.tail q)
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y))) (Fin.tail z) := by
      filter_upwards [htend.eventually
        (by simpa [Fin.cons_self_tail] using hf.eventually_analyticAt)] with w hw
      have hfw : AnalyticAt ℂ (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z) :=
        hw.comp_of_eq ((finConsCLM n).analyticAt (w, Fin.tail z) |>.comp₂
          analyticAt_const analyticAt_id) rfl
      simpa only [htail] using ih (Fin.tail q) (Fin.tail α) hfw
    have hpar_an : AnalyticAt ℂ (fun p : ℂ × (Fin n → ℂ) ↦
        multivarPartialDeriv (Fin.tail q)
          (fun y' ↦ f (Fin.cons (α := fun _ ↦ ℂ) p.1 y')) p.2) (z 0, Fin.tail z) :=
      analyticAt_param_multivarPartialDeriv (Fin.tail q)
        (hf.comp_of_eq ((finConsCLM n).analyticAt (z 0, Fin.tail z)) (Fin.cons_self_tail z))
    have hev2 : iteratedDeriv (q 0) (fun w ↦ multivarPartialDeriv (Fin.tail (q + α))
          (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z)) =ᶠ[𝓝 (z 0)]
        fun w ↦ multivarPartialDeriv (Fin.tail α)
          (fun y ↦ multivarPartialDeriv q f (Fin.cons (α := fun _ ↦ ℂ) w y)) (Fin.tail z) := by
      filter_upwards [eventually_eventually_nhds.mpr hev1,
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          hpar_an.eventually_analyticAt] with w hw1 hw2
      have hw1' : (fun x ↦ multivarPartialDeriv (Fin.tail (q + α))
            (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) x y)) (Fin.tail z)) =ᶠ[𝓝 w]
          fun x ↦ multivarPartialDeriv (Fin.tail α) (multivarPartialDeriv (Fin.tail q)
            (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) x y))) (Fin.tail z) := hw1
      rw [hw1'.iteratedDeriv_eq (q 0)]
      exact iteratedDeriv_param_multivarPartialDeriv (q 0) (Fin.tail α) hw2
    exact hev2.iteratedDeriv_eq (α 0)

private lemma cauchyPowerCoeff_eq_multivarPartialDeriv {r : ℕ} :
    ∀ {f : (Fin r → ℂ) → ℂ} {U : Set (Fin r → ℂ)} {c : Fin r → ℂ} {R : Fin r → ℝ},
      IsOpen U → DifferentiableOn ℂ f U → (∀ l, 0 < R l) →
      (Set.univ.pi fun l ↦ Metric.closedBall (c l) (R l)) ⊆ U → ∀ q : Fin r → ℕ,
      Complex.cauchyPowerCoeff f c R q =
        multivarPartialDeriv q f c / ∏ l : Fin r, ((q l).factorial : ℂ) := by
  induction r with
  | zero => intro f U c R _ _ _ _ q; simp [Complex.cauchyPowerCoeff_def, torusIntegral_dim0]
  | succ n ih =>
    intro f U c R hU hf hR hsub q
    rw [Complex.cauchyPowerCoeff_def]
    have hcont : ContinuousOn f (Set.univ.pi fun l ↦ Metric.closedBall (c l) (R l)) :=
      hf.continuousOn.mono hsub
    have hne_c : ∀ θ : Fin (n + 1) → ℝ, ∀ l : Fin (n + 1), torusMap c R θ l - c l ≠ 0 :=
      fun θ l ↦ norm_ne_zero_iff.mp (by
        rw [TauCeti.norm_torusMap_apply_sub_center (c := c) (R := R) θ l (hR l).le]
        exact (hR l).ne')
    have hker_cont : Continuous (fun θ : Fin (n + 1) → ℝ ↦
        (∏ l : Fin (n + 1), (torusMap c R θ l - c l) ^ (q l + 1))⁻¹) := by
      refine Continuous.inv₀ (continuous_finsetProd _ fun l _ ↦
        (((continuous_apply l).comp (TauCeti.continuous_torusMap c R)).sub
          continuous_const).pow _) fun θ ↦ Finset.prod_ne_zero_iff.mpr fun l _ ↦
        pow_ne_zero _ (hne_c θ l)
    have hf_cont : Continuous (fun θ : Fin (n + 1) → ℝ ↦ f (torusMap c R θ)) :=
      hcont.comp_continuous (TauCeti.continuous_torusMap c R) fun θ l _ ↦
        Metric.sphere_subset_closedBall (TauCeti.torusMap_mem_pi_sphere (fun i ↦ (hR i).le)
          θ l trivial)
    have hint : TorusIntegrable (fun ζ ↦ (∏ l, (ζ l - c l) ^ (q l + 1))⁻¹ • f ζ) c R :=
      Continuous.integrableOn_Icc (hker_cont.smul hf_cont)
    rw [torusIntegral_succ hint]
    let h : ℂ → ℂ := fun ζ₀ ↦ multivarPartialDeriv (Fin.tail q)
      (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ y)) (Fin.tail c)
    have hcongr : Set.EqOn
        (fun ζ₀ ↦ ∯ ζ' in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ l : Fin (n + 1), (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ' l - c l) ^ (q l + 1))⁻¹ •
            f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ'))
        (fun ζ₀ ↦ ((2 * Real.pi * Complex.I : ℂ) ^ n /
          ∏ j : Fin n, (((Fin.tail q) j).factorial : ℂ)) •
          ((1 / (ζ₀ - c 0) ^ (q 0 + 1)) • h ζ₀))
        (Metric.sphere (c 0) (R 0)) := by
      intro ζ₀ hζ₀
      have hmem : ζ₀ ∈ Metric.closedBall (c 0) (R 0) := Metric.sphere_subset_closedBall hζ₀
      let U' : Set (Fin n → ℂ) := {y | Fin.cons (α := fun _ ↦ ℂ) ζ₀ y ∈ U}
      have hU' : IsOpen U' :=
        hU.preimage (continuous_fin_cons.comp (continuous_const.prodMk continuous_id))
      have hf' : DifferentiableOn ℂ (fun y ↦ f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ y)) U' :=
        hf.comp (differentiable_pi.2 fun i ↦ Fin.cases (differentiable_const ζ₀)
          (fun j ↦ differentiable_apply j) i).differentiableOn (fun _ hy ↦ hy)
      have hsub' : (Set.univ.pi fun j : Fin n ↦
          Metric.closedBall ((Fin.tail c) j) ((Fin.tail R) j)) ⊆ U' :=
        fun y hy ↦ hsub fun i _ ↦ Fin.cases hmem (fun j ↦ hy j trivial) i
      have h1 := ih hU' hf' (fun j ↦ hR j.succ) hsub' (Fin.tail q)
      rw [Complex.cauchyPowerCoeff_def, smul_eq_mul, inv_pow] at h1
      have htor : (∯ ζ' in T(c ∘ Fin.succ, R ∘ Fin.succ),
            (∏ l : Fin (n + 1), (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ' l - c l) ^ (q l + 1))⁻¹ •
              f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ')) =
          ((ζ₀ - c 0) ^ (q 0 + 1))⁻¹ •
            ∯ ζ' in T(c ∘ Fin.succ, R ∘ Fin.succ),
              (∏ j : Fin n, (ζ' j - c j.succ) ^ ((Fin.tail q) j + 1))⁻¹ •
                f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ') := by
        rw [← torusIntegral_smul]; congr 1; ext ζ'
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Fin.prod_univ_succ, mul_inv, mul_assoc]; rfl
      dsimp only
      rw [htor, smul_eq_mul]
      have hpow_ne : (2 * Real.pi * Complex.I : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_pi_I_ne_zero
      have hI : (∯ ζ' in T(c ∘ Fin.succ, R ∘ Fin.succ),
            (∏ j : Fin n, (ζ' j - c j.succ) ^ ((Fin.tail q) j + 1))⁻¹ •
              f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ')) =
          (2 * Real.pi * Complex.I : ℂ) ^ n *
            (h ζ₀ / ∏ j : Fin n, (((Fin.tail q) j).factorial : ℂ)) := by
        rw [← mul_inv_cancel_left₀ hpow_ne (∯ ζ' in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ j : Fin n, (ζ' j - c j.succ) ^ ((Fin.tail q) j + 1))⁻¹ •
            f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ'))]
        change (2 * Real.pi * Complex.I : ℂ) ^ n *
            (((2 * Real.pi * Complex.I : ℂ) ^ n)⁻¹ *
              ∯ ζ' in T(Fin.tail c, fun j ↦ R j.succ),
                (∏ j : Fin n, (ζ' j - (Fin.tail c) j) ^ ((Fin.tail q) j + 1))⁻¹ •
                  f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ ζ')) = _
        rw [h1]
      rw [hI, smul_eq_mul, smul_eq_mul, one_div]; ring
    have hdiff : DifferentiableOn ℂ h (Metric.closedBall (c 0) (R 0)) := by
      intro ζ₀ hζ₀
      have hpt : Fin.cons (α := fun _ ↦ ℂ) ζ₀ (Fin.tail c) ∈ U :=
        hsub fun i _ ↦ Fin.cases hζ₀ (fun j ↦ Metric.mem_closedBall_self (hR j.succ).le) i
      have han : AnalyticAt ℂ f (Fin.cons (α := fun _ ↦ ℂ) ζ₀ (Fin.tail c)) :=
        (hf.analyticOnNhd_of_finiteDimensional hU) _ hpt
      have hpar := analyticAt_param_multivarPartialDeriv (Fin.tail q)
        (han.comp_of_eq ((finConsCLM n).analyticAt (ζ₀, Fin.tail c)) rfl)
      have hcomp := hpar.comp_of_eq (analyticAt_id.prod
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ Fin.tail c) ζ₀)) rfl
      exact hcomp.differentiableAt.differentiableWithinAt
    rw [circleIntegral.integral_congr (hR 0).le hcongr, circleIntegral.integral_smul,
      hdiff.circleIntegral_one_div_sub_center_pow_smul (hR 0) (q 0)]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_pow, Fin.prod_univ_succ]
    change _ = (iteratedDeriv (q 0) h (c 0)) / _
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
    field_simp [hpi]
    simp only [Fin.tail, ← pow_succ']; ring

private lemma holomorphicTaylorCoeff_eq_multivarPartialDeriv {r : ℕ} {f : (Fin r → ℂ) → ℂ}
    {U : Set (Fin r → ℂ)} {c : Fin r → ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hc : c ∈ U) (q : Fin r → ℕ) :
    Complex.holomorphicTaylorCoeff f c q =
      multivarPartialDeriv q f c / ∏ l : Fin r, ((q l).factorial : ℂ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hc
  have hρ : ∀ l : Fin r, 0 < ε / 2 := fun _ ↦ half_pos hε
  have hsub : (Set.univ.pi fun l : Fin r ↦ Metric.closedBall (c l) (ε / 2)) ⊆ U := by
    intro z hz
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun l ↦ ?_))
    exact (Metric.mem_closedBall.mp (hz l trivial)).trans_lt (half_lt_self hε)
  rw [Complex.holomorphicTaylorCoeff_eq_cauchyPowerCoeff hU hf hρ hsub q,
    cauchyPowerCoeff_eq_multivarPartialDeriv hU hf hρ hsub q]

/-- Cauchy polydisc estimate for `bivarPartialDeriv`: if `β` is analytic on an open set `D`
containing `Metric.closedBall c₁ r₁ ×ˢ Metric.closedBall c₂ r₂` (`r₁, r₂ > 0`) and `‖β p‖ ≤ M`
on `D`, then `‖bivarPartialDeriv q₁ q₂ β c₁ c₂‖ ≤ q₁! * q₂! * (M * (r₁⁻¹ ^ q₁ * r₂⁻¹ ^ q₂))`. -/
theorem norm_bivarPartialDeriv_le {β : ℂ × ℂ → ℂ} {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    (hβ : AnalyticOnNhd ℂ β D) {c₁ c₂ : ℂ} {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsub : Metric.closedBall c₁ r₁ ×ˢ Metric.closedBall c₂ r₂ ⊆ D)
    (hbound : ∀ p ∈ D, ‖β p‖ ≤ M) (q₁ q₂ : ℕ) :
    ‖bivarPartialDeriv q₁ q₂ β c₁ c₂‖ ≤
      (q₁.factorial : ℝ) * (q₂.factorial : ℝ) * (M * (r₁⁻¹ ^ q₁ * r₂⁻¹ ^ q₂)) := by
  let f : (Fin 2 → ℂ) → ℂ := fun z ↦ β (z 0, z 1)
  let U : Set (Fin 2 → ℂ) := {z | (z 0, z 1) ∈ D}
  have hU : IsOpen U := hD.preimage ((continuous_apply 0).prodMk (continuous_apply 1))
  have hf : DifferentiableOn ℂ f U :=
    hβ.differentiableOn.comp
      ((differentiable_apply 0).prodMk (differentiable_apply 1)).differentiableOn (fun _ hz ↦ hz)
  have hR : ∀ j : Fin 2, 0 < ![r₁, r₂] j := Fin.forall_fin_two.mpr ⟨hr₁, hr₂⟩
  have hsub' : (Set.univ.pi fun j : Fin 2 ↦ Metric.closedBall (![c₁, c₂] j) (![r₁, r₂] j)) ⊆ U :=
    fun z hz ↦ hsub ⟨hz 0 trivial, hz 1 trivial⟩
  have hcEq := cauchyPowerCoeff_eq_multivarPartialDeriv hU hf hR hsub' ![q₁, q₂]
  rw [multivarPartialDeriv_two_eq_bivarPartialDeriv, Fin.prod_univ_two] at hcEq
  have hη : (fun p : ℂ × ℂ ↦ f ![p.1, p.2]) = β := by ext ⟨x, y⟩; rfl
  rw [hη] at hcEq
  have hnorm := Complex.norm_cauchyPowerCoeff_le (f := f) (c := ![c₁, c₂]) (R := ![r₁, r₂]) hR
    (fun ζ hζ ↦ hbound (ζ 0, ζ 1) (hsub ⟨Metric.sphere_subset_closedBall (hζ 0 trivial),
      Metric.sphere_subset_closedBall (hζ 1 trivial)⟩)) ![q₁, q₂]
  rw [hcEq, Fin.prod_univ_two, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast] at hnorm
  change ‖bivarPartialDeriv q₁ q₂ β c₁ c₂‖ / ((q₁.factorial : ℝ) * (q₂.factorial : ℝ)) ≤
    M * (r₁⁻¹ ^ q₁ * r₂⁻¹ ^ q₂) at hnorm
  have hfac_pos : 0 < (q₁.factorial : ℝ) * (q₂.factorial : ℝ) := by positivity
  exact ((div_le_iff₀ hfac_pos).mp hnorm).trans_eq (by ring)

/-- Unconditional Taylor series expansion of an analytic function `f` on an open polydisc around
`0` in terms of `multivarPartialDeriv`. -/
theorem hasSum_multivar_taylor {r : ℕ} {f : (Fin r → ℂ) → ℂ} {R : Fin r → ℝ}
    (hR : ∀ l, 0 < R l)
    (hf : AnalyticOnNhd ℂ f {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l})
    {z : Fin r → ℂ} (hz : ∀ l, ‖z l‖ < R l) :
    HasSum (fun α : Fin r → ℕ ↦ (∏ l, z l ^ α l) *
      (multivarPartialDeriv α f 0 / ∏ l, ((α l).factorial : ℂ))) (f z) := by
  let U : Set (Fin r → ℂ) := Set.univ.pi fun l ↦ Metric.ball (0 : ℂ) (R l)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hU_eq : U = {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l} := by
    ext x; simp [U, Metric.mem_ball, dist_zero_right]
  have hf_diff : DifferentiableOn ℂ f U := (hU_eq ▸ hf).differentiableOn
  let ρ : Fin r → ℝ := fun l ↦ (‖z l‖ + R l) / 2
  have hρ : ∀ l, 0 < ρ l := fun l ↦
    div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) (hR l)) two_pos
  have hsub : (Set.univ.pi fun l ↦ Metric.closedBall (0 : ℂ) (ρ l)) ⊆ U := fun w hw l _ ↦ by
    have hle : ‖w l‖ ≤ ρ l := by simpa [Metric.mem_closedBall, dist_zero_right] using hw l trivial
    exact Metric.mem_ball.mpr (by
      rw [dist_zero_right]; exact hle.trans_lt (by dsimp [ρ]; linarith [hz l]))
  have hz_ball : z ∈ Set.univ.pi fun l ↦ Metric.ball (0 : ℂ) (ρ l) := fun l _ ↦
    Metric.mem_ball.mpr (by rw [dist_zero_right]; dsimp [ρ]; linarith [hz l])
  have h0U : (0 : Fin r → ℂ) ∈ U := fun l _ ↦ Metric.mem_ball.mpr (by simp [hR l])
  have hs := Complex.hasSum_holomorphicTaylorCoeff hU hf_diff hρ hsub hz_ball
  simp only [sub_zero, smul_eq_mul] at hs
  refine hs.congr_fun fun α ↦ ?_
  change _ = (∏ l, z l ^ α l) * Complex.holomorphicTaylorCoeff f (0 : Fin r → ℂ) α
  rw [holomorphicTaylorCoeff_eq_multivarPartialDeriv hU hf_diff h0U α]

end MultivarPartialDeriv

/-! ### 2. Spectral Factors and Multivariable Spectral Mapping Theorem -/

section MultivarMatrixFun

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical spectral factor at eigenvalue `lam` and nilpotent order `q`: `spectralProj X lam`
when `q = 0`, and `(spectralNilp X lam) ^ q` when `q ≥ 1`. -/
noncomputable def spectralFactor (X : Matrix ι ι ℂ) (lam : ℂ) (q : ℕ) : Matrix ι ι ℂ :=
  if q = 0 then spectralProj X lam else (spectralNilp X lam) ^ q

/-- Definitional unfolding of `Papers.arxiv_2503_16239.spectralFactor`. -/
theorem spectralFactor_def (X : Matrix ι ι ℂ) (lam : ℂ) (q : ℕ) :
    spectralFactor X lam q =
      if q = 0 then spectralProj X lam else (spectralNilp X lam) ^ q := rfl

@[simp, grind =]
theorem spectralFactor_zero (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralFactor X lam 0 = spectralProj X lam := rfl

/-- For `q ≠ 0`, `spectralFactor X lam q = (spectralNilp X lam) ^ q`. -/
theorem spectralFactor_of_ne_zero (X : Matrix ι ι ℂ) (lam : ℂ) {q : ℕ} (hq : q ≠ 0) :
    spectralFactor X lam q = (spectralNilp X lam) ^ q := ite_eq_right hq

@[simp, grind =]
theorem spectralProj_mul_spectralNilp_pow_eq_spectralFactor (X : Matrix ι ι ℂ) (lam : ℂ) (q : ℕ) :
    spectralProj X lam * (spectralNilp X lam) ^ q = spectralFactor X lam q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [spectralFactor_of_ne_zero X lam hq, spectralProj_mul_spectralNilp_pow lam lam hq,
      ite_eq_left rfl]

/-- Product of two `spectralFactor` matrices of the same matrix `X`. -/
theorem spectralFactor_mul_spectralFactor (X : Matrix ι ι ℂ) (lam₁ lam₂ : ℂ) (q₁ q₂ : ℕ) :
    spectralFactor X lam₁ q₁ * spectralFactor X lam₂ q₂ =
      if lam₁ = lam₂ then spectralFactor X lam₁ (q₁ + q₂) else 0 := by
  rcases eq_or_ne lam₁ lam₂ with rfl | hne
  · rw [ite_eq_left rfl]
    rcases eq_or_ne q₁ 0 with rfl | hq₁ <;> rcases eq_or_ne q₂ 0 with rfl | hq₂
    · simp
    · rw [spectralFactor_zero, spectralFactor_of_ne_zero X lam₁ hq₂, zero_add,
        spectralFactor_of_ne_zero X lam₁ hq₂, spectralProj_mul_spectralNilp_pow lam₁ lam₁ hq₂,
        ite_eq_left rfl]
    · rw [spectralFactor_zero, spectralFactor_of_ne_zero X lam₁ hq₁, add_zero,
        spectralFactor_of_ne_zero X lam₁ hq₁, spectralNilp_pow_mul_spectralProj lam₁ lam₁ hq₁,
        ite_eq_left rfl]
    · rw [spectralFactor_of_ne_zero X lam₁ hq₁, spectralFactor_of_ne_zero X lam₁ hq₂,
        spectralFactor_of_ne_zero X lam₁ (by omega), pow_add]
  · rw [ite_eq_right hne]
    rcases eq_or_ne q₁ 0 with rfl | hq₁ <;> rcases eq_or_ne q₂ 0 with rfl | hq₂
    · simp [spectralProj_mul_of_ne hne]
    · rw [spectralFactor_zero, spectralFactor_of_ne_zero X lam₂ hq₂,
        spectralProj_mul_spectralNilp_pow lam₁ lam₂ hq₂, ite_eq_right hne]
    · rw [spectralFactor_zero, spectralFactor_of_ne_zero X lam₁ hq₁,
        spectralNilp_pow_mul_spectralProj lam₁ lam₂ hq₁, ite_eq_right hne]
    · rw [spectralFactor_of_ne_zero X lam₁ hq₁, spectralFactor_of_ne_zero X lam₂ hq₂,
        spectralNilp_pow_mul_spectralNilp_pow_of_ne hq₁ hq₂ hne]

/-- Multiplying `spectralProj X mu` on the left of `spectralFactor X lam q`. -/
theorem spectralProj_mul_spectralFactor (X : Matrix ι ι ℂ) (mu lam : ℂ) (q : ℕ) :
    spectralProj X mu * spectralFactor X lam q =
      if mu = lam then spectralFactor X lam q else 0 := by
  rcases eq_or_ne mu lam with rfl | hne
  · simpa using spectralFactor_mul_spectralFactor X mu mu 0 q
  · simpa [hne] using spectralFactor_mul_spectralFactor X mu lam 0 q

/-- Multiplying `spectralProj X mu` on the right of `spectralFactor X lam q`. -/
theorem spectralFactor_mul_spectralProj (X : Matrix ι ι ℂ) (lam mu : ℂ) (q : ℕ) :
    spectralFactor X lam q * spectralProj X mu =
      if lam = mu then spectralFactor X lam q else 0 := by
  simpa using spectralFactor_mul_spectralFactor X lam mu q 0

/-- `spectralFactor X lam q = 0` whenever `nilpotencyClass (spectralNilp X lam) ≤ q`. -/
theorem spectralFactor_eq_zero_of_nilpotencyClass_le (X : Matrix ι ι ℂ) (lam : ℂ) {q : ℕ}
    (hq : nilpotencyClass (spectralNilp X lam) ≤ q) : spectralFactor X lam q = 0 := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  · have hnon : Nonempty ι := not_isEmpty_iff.mp hι
    have hq0 : q ≠ 0 := Nat.ne_of_gt (Nat.le_trans (one_le_nilpotencyClass_spectralNilp X lam) hq)
    rw [spectralFactor_of_ne_zero X lam hq0, spectralNilp_pow_eq_zero_of_ge X lam hq]

/-- For `lam ∈ eigFinset X` and `q < nilpotencyClass (spectralNilp X lam)`,
`spectralFactor X lam q ≠ 0`. -/
theorem spectralFactor_ne_zero_of_lt_nilpotencyClass {X : Matrix ι ι ℂ} {lam : ℂ}
    (hlam : lam ∈ eigFinset X) {q : ℕ} (hq : q < nilpotencyClass (spectralNilp X lam)) :
    spectralFactor X lam q ≠ 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [spectralFactor_zero]; exact (spectralProj_ne_zero_iff X lam).mpr hlam
  · rw [spectralFactor_of_ne_zero X lam hq0]
    exact fun hpow ↦ hq.not_ge (Nat.sInf_le hpow)

/-- Ordered `r`-variable spectral mapping evaluation `f(X₀, ..., X_{r-1})`. -/
noncomputable def multivarMatrixFun {r : ℕ} (f : (Fin r → ℂ) → ℂ)
    (X : Fin r → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
    ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
      Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))),
      (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
        (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod

/-- Definitional unfolding of `Papers.arxiv_2503_16239.multivarMatrixFun`. -/
theorem multivarMatrixFun_def {r : ℕ} (f : (Fin r → ℂ) → ℂ) (X : Fin r → Matrix ι ι ℂ) :
    multivarMatrixFun f X =
      ∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
        ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
          Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))),
          (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
            (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod := rfl

/-- Splitting a `Fintype.piFinset` sum in dimension `n + 1` into head and tail sums. -/
theorem sum_piFinset_succ {n : ℕ} {α M : Type*} [AddCommMonoid M]
    (S : Fin (n + 1) → Finset α) (F : (Fin (n + 1) → α) → M) :
    (∑ f ∈ Fintype.piFinset S, F f) =
      ∑ a ∈ S 0, ∑ g ∈ Fintype.piFinset (fun j : Fin n ↦ S j.succ),
        F (Fin.cons (α := fun _ ↦ α) a g) := by
  rw [Finset.sum_sigma']
  refine (Finset.sum_bij' (fun p _ ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2)
    (fun f _ ↦ ⟨f 0, Fin.tail f⟩) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp; simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp ⊢
    exact Fin.cases hp.1 (fun j ↦ hp.2 j)
  · intro f hf; simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hf ⊢
    exact ⟨hf 0, fun j ↦ hf j.succ⟩
  · intro p _; rcases p with ⟨a, g⟩; rfl
  · intro f _; exact Fin.cons_self_tail f
  · intro _ _; rfl

/-- Expanding a `Fintype.piFinset` sum in dimension `2`. -/
theorem sum_piFinset_two {α M : Type*} [AddCommMonoid M]
    (S : Fin 2 → Finset α) (F : (Fin 2 → α) → M) :
    (∑ f ∈ Fintype.piFinset S, F f) = ∑ a ∈ S 0, ∑ b ∈ S 1, F ![a, b] := by
  rw [sum_piFinset_succ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_piFinset_succ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- Expanding a `Fintype.piFinset` sum in dimension `3`. -/
theorem sum_piFinset_three {α M : Type*} [AddCommMonoid M]
    (S : Fin 3 → Finset α) (F : (Fin 3 → α) → M) :
    (∑ f ∈ Fintype.piFinset S, F f) = ∑ a ∈ S 0, ∑ b ∈ S 1, ∑ c ∈ S 2, F ![a, b, c] := by
  rw [sum_piFinset_succ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_piFinset_two]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1

/-- Theorem 1 (`κ`-partition form): for `1 ≤ r`, `multivarMatrixFun f X` decomposes into the pure
projector sum (`κ = 0`), mixed projector-nilpotent sums (`1 ≤ κ ≤ r - 1`), and pure nilpotent sum
(`κ = r`). -/
theorem multivarMatrixFun_eq_kappa_split {r : ℕ} (hr : 1 ≤ r) (f : (Fin r → ℂ) → ℂ)
    (X : Fin r → Matrix ι ι ℂ) :
    multivarMatrixFun f X =
      (∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
        f lam • (List.ofFn fun l : Fin r ↦ spectralProj (X l) (lam l)).prod) +
      (∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
        ∑ κ ∈ Finset.Ico 1 r, ∑ S ∈ Finset.univ.powersetCard κ,
          ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
              if l ∈ S then Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l))) else {0}),
            (multivarPartialDeriv q f lam / ∏ l ∈ S, ((q l).factorial : ℂ)) •
              (List.ofFn fun l : Fin r ↦
                if l ∈ S then (spectralNilp (X l) (lam l)) ^ (q l)
                else spectralProj (X l) (lam l)).prod) +
      ∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
        ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
            Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l)))),
          (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
            (List.ofFn fun l : Fin r ↦ (spectralNilp (X l) (lam l)) ^ (q l)).prod := by
  classical
  by_cases hι : IsEmpty ι
  · have hemp : Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)) = ∅ :=
      Fintype.piFinset_eq_empty.mpr ⟨⟨0, hr⟩, eigFinset_eq_empty_of_isEmpty (X ⟨0, hr⟩)⟩
    simp [multivarMatrixFun_def, hemp]
  have hnon : Nonempty ι := not_isEmpty_iff.mp hι
  let supp : (Fin r → ℕ) → Finset (Fin r) := fun q ↦ Finset.univ.filter fun l ↦ q l ≠ 0
  let term (lam : Fin r → ℂ) (q : Fin r → ℕ) : Matrix ι ι ℂ :=
    (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
      (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod
  have hsplit_lam : ∀ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
      (∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
          Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))), term lam q) =
        f lam • (List.ofFn fun l : Fin r ↦ spectralProj (X l) (lam l)).prod +
        (∑ κ ∈ Finset.Ico 1 r, ∑ S ∈ Finset.univ.powersetCard κ,
          ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
              if l ∈ S then Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l))) else {0}),
            (multivarPartialDeriv q f lam / ∏ l ∈ S, ((q l).factorial : ℂ)) •
              (List.ofFn fun l : Fin r ↦
                 if l ∈ S then (spectralNilp (X l) (lam l)) ^ (q l)
                else spectralProj (X l) (lam l)).prod) +
        ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
            Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l)))),
          (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
            (List.ofFn fun l : Fin r ↦ (spectralNilp (X l) (lam l)) ^ (q l)).prod := by
    intro lam _
    let Q := Fintype.piFinset fun l : Fin r ↦
      Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))
    have hcard_mem : ∀ q ∈ Q, (supp q).card ∈ Finset.range (r + 1) := fun q _ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)))
    rw [← Finset.sum_fiberwise_of_maps_to hcard_mem]
    have hsplit_range : Finset.range (r + 1) = insert 0 (insert r (Finset.Ico 1 r)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit_range, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
      Finset.sum_insert (by simp)]
    have h0_eq : (∑ q ∈ Q with (supp q).card = 0, term lam q) =
        f lam • (List.ofFn fun l : Fin r ↦ spectralProj (X l) (lam l)).prod := by
      have hfil : Q.filter (fun q ↦ (supp q).card = 0) = {(0 : Fin r → ℕ)} := by
        ext q
        simp only [Q, supp, Finset.mem_filter, Fintype.mem_piFinset, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, not_not,
          Finset.mem_singleton]
        exact ⟨fun hq ↦ funext hq.2, by rintro rfl; exact ⟨fun l ↦
          Finset.mem_range.mpr (one_le_nilpotencyClass_spectralNilp (X l) (lam l)), fun _ ↦ rfl⟩⟩
      rw [hfil, Finset.sum_singleton]; simp [term]
    have hr_eq : (∑ q ∈ Q with (supp q).card = r, term lam q) =
        ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
            Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l)))),
          (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
            (List.ofFn fun l : Fin r ↦ (spectralNilp (X l) (lam l)) ^ (q l)).prod := by
      have hfil : Q.filter (fun q ↦ (supp q).card = r) =
          Fintype.piFinset (fun l : Fin r ↦
            Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l)))) := by
        ext q
        simp only [Q, supp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_Ico]
        refine ⟨fun ⟨hq, hc⟩ l ↦ ?_, fun hq ↦ ⟨fun l ↦ (hq l).2, ?_⟩⟩
        · have hsub := Finset.eq_univ_of_card _ (hc.trans (Fintype.card_fin r).symm)
          have hl : l ∈ Finset.univ.filter (fun l : Fin r ↦ q l ≠ 0) := by
            rw [hsub]; exact Finset.mem_univ l
          exact ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hl).2, hq l⟩
        · rw [Finset.filter_true_of_mem fun l _ ↦ Nat.ne_of_gt (hq l).1, Finset.card_univ,
            Fintype.card_fin]
      rw [hfil]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hpos : ∀ l, q l ≠ 0 := fun l ↦
        Nat.ne_of_gt (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq l)).1
      simp [term, spectralFactor_of_ne_zero _ _ (hpos _)]
    have hmid_eq : (∑ κ ∈ Finset.Ico 1 r, ∑ q ∈ Q with (supp q).card = κ, term lam q) =
        ∑ κ ∈ Finset.Ico 1 r, ∑ S ∈ Finset.univ.powersetCard κ,
          ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
              if l ∈ S then Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l))) else {0}),
            (multivarPartialDeriv q f lam / ∏ l ∈ S, ((q l).factorial : ℂ)) •
              (List.ofFn fun l : Fin r ↦
                if l ∈ S then (spectralNilp (X l) (lam l)) ^ (q l)
                else spectralProj (X l) (lam l)).prod := by
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := Finset.univ.powersetCard κ)
        (fun q hq ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp hq).2⟩)]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hfilS : (Q.filter (fun q ↦ (supp q).card = κ)).filter (fun q ↦ supp q = S) =
          Fintype.piFinset (fun l : Fin r ↦
            if l ∈ S then Finset.Ico 1 (nilpotencyClass (spectralNilp (X l) (lam l)))
            else {0}) := by
        ext q
        simp only [Q, supp, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨by rintro ⟨⟨hq, _⟩, rfl⟩ l; split_ifs with hl
                   · exact Finset.mem_Ico.mpr
                       ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hl).2, hq l⟩
                   · refine Finset.mem_singleton.mpr ?_
                     by_contra hne; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩),
                fun hq ↦ ?_⟩
        have hsupp : Finset.univ.filter (fun l : Fin r ↦ q l ≠ 0) = S := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hql := hq l
          split_ifs at hql with hl
          · exact iff_of_true (Nat.ne_of_gt (Finset.mem_Ico.mp hql).1) hl
          · exact iff_of_false (not_not.mpr (Finset.mem_singleton.mp hql)) hl
        refine ⟨⟨fun l ↦ ?_, by rw [hsupp]; exact (Finset.mem_powersetCard.mp hS).2⟩, hsupp⟩
        have hql := hq l; split_ifs at hql
        · exact (Finset.mem_Ico.mp hql).2
        · rw [Finset.mem_singleton.mp hql]
          exact one_le_nilpotencyClass_spectralNilp (X l) (lam l)
      rw [hfilS]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq' := Fintype.mem_piFinset.mp hq
      have hfac : (∏ l : Fin r, ((q l).factorial : ℂ)) = ∏ l ∈ S, ((q l).factorial : ℂ) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
        have h1 : (∏ l ∈ Finset.univ.filter (· ∉ S), ((q l).factorial : ℂ)) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by
            have hql := hq' l; rw [ite_eq_right (Finset.mem_filter.mp hl).2,
              Finset.mem_singleton] at hql; simp [hql]
        rw [h1, mul_one]; congr 1; ext l; simp
      have hlist : (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)) =
          List.ofFn fun l : Fin r ↦
            if l ∈ S then (spectralNilp (X l) (lam l)) ^ (q l) else spectralProj (X l) (lam l) := by
        congr 1; funext l; have hql := hq' l; split_ifs with hl
        · rw [ite_eq_left hl, Finset.mem_Ico] at hql
          exact spectralFactor_of_ne_zero _ _ (Nat.ne_of_gt hql.1)
        · rw [ite_eq_right hl, Finset.mem_singleton] at hql; rw [hql, spectralFactor_zero]
      dsimp only [term]; rw [hfac, hlist]
    rw [h0_eq, hr_eq, hmid_eq]; abel
  rw [multivarMatrixFun_def, Finset.sum_congr rfl hsplit_lam, Finset.sum_add_distrib,
    Finset.sum_add_distrib]

private lemma prod_list_ofFn_sum {r : ℕ} {α : Type*} (S : Fin r → Finset α)
    (F : (l : Fin r) → α → Matrix ι ι ℂ) :
    (List.ofFn fun l : Fin r ↦ ∑ x ∈ S l, F l x).prod =
      ∑ f ∈ Fintype.piFinset S, (List.ofFn fun l : Fin r ↦ F l (f l)).prod := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j ↦ S j.succ) (fun j ↦ F j.succ),
      Finset.sum_mul, sum_piFinset_succ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [List.ofFn_succ, List.prod_cons]; rfl

private lemma prod_list_ofFn_smul {r : ℕ} (c : Fin r → ℂ) (M : Fin r → Matrix ι ι ℂ) :
    (List.ofFn fun l : Fin r ↦ c l • M l).prod =
      (∏ l : Fin r, c l) • (List.ofFn M).prod := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    have htail : (List.ofFn fun i : Fin n ↦ c i.succ • M i.succ).prod =
        (∏ i : Fin n, c i.succ) • (List.ofFn fun i : Fin n ↦ M i.succ).prod :=
      ih (fun i ↦ c i.succ) (fun i ↦ M i.succ)
    rw [htail, smul_mul_assoc, mul_smul_comm, smul_smul, Fin.prod_univ_succ, List.ofFn_succ,
      List.prod_cons]

private lemma pow_eq_sum_spectral_factor (k : ℕ) (X : Matrix ι ι ℂ) :
    X ^ k = ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
      ((k.choose q : ℂ) * lam ^ (k - q)) • spectralFactor X lam q := by
  rw [← matrixFun_pow k X, matrixFun_def]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hdesc : (k.descFactorial q : ℂ) = (q.factorial : ℂ) * (k.choose q : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k q
  have hfq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [iteratedDeriv_pow k q, hdesc, spectralProj_mul_spectralNilp_pow_eq_spectralFactor]
  congr 1; field_simp

private lemma prod_pow_eq_sum_spectral {r : ℕ} (d : Fin r → ℕ) (X : Fin r → Matrix ι ι ℂ) :
    (List.ofFn fun l : Fin r ↦ (X l) ^ (d l)).prod =
      ∑ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
        ∑ q ∈ Fintype.piFinset (fun l : Fin r ↦
          Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))),
          (∏ l : Fin r, ((d l).choose (q l) : ℂ) * (lam l) ^ (d l - q l)) •
            (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod := by
  have heq : (fun l : Fin r ↦ (X l) ^ (d l)) = fun l ↦ ∑ lam_l ∈ eigFinset (X l),
      ∑ q_l ∈ Finset.range (nilpotencyClass (spectralNilp (X l) lam_l)),
        ((d l).choose q_l * lam_l ^ (d l - q_l)) • spectralFactor (X l) lam_l q_l :=
    funext fun l ↦ pow_eq_sum_spectral_factor (d l) (X l)
  rw [heq, prod_list_ofFn_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [prod_list_ofFn_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact prod_list_ofFn_smul (fun l ↦ ((d l).choose (q l) : ℂ) * (lam l) ^ (d l - q l))
    (fun l ↦ spectralFactor (X l) (lam l) (q l))

/-- Monomial evaluation identity for `multivarMatrixFun`:
`multivarMatrixFun (fun z ↦ ∏ l, z l ^ d l) X = (List.ofFn fun l ↦ (X l) ^ (d l)).prod`. -/
@[simp]
theorem multivarMatrixFun_monomial {r : ℕ} (d : Fin r → ℕ) (X : Fin r → Matrix ι ι ℂ) :
    multivarMatrixFun (fun z ↦ ∏ l, z l ^ d l) X =
      (List.ofFn fun l : Fin r ↦ (X l) ^ (d l)).prod := by
  rw [prod_pow_eq_sum_spectral, multivarMatrixFun_def]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [multivarPartialDeriv_of_pi q (fun l x ↦ x ^ d l) lam, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hdesc : ((d l).descFactorial (q l) : ℂ) =
      ((q l).factorial : ℂ) * ((d l).choose (q l) : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (d l) (q l)
  have hfq : ((q l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q l))
  rw [iteratedDeriv_pow, hdesc]; field_simp

/-- Ordered analytic functional calculus evaluation
`∑' d, (∂^d f(0) / ∏ l, d_l!) • ∏ l, X_l^{d_l}`. -/
noncomputable def orderedAnalyticEval {r : ℕ} (f : (Fin r → ℂ) → ℂ)
    (X : Fin r → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑' d : Fin r → ℕ,
    (multivarPartialDeriv d f 0 / ∏ l : Fin r, ((d l).factorial : ℂ)) •
      (List.ofFn fun l : Fin r ↦ (X l) ^ (d l)).prod

/-- Definitional unfolding of `Papers.arxiv_2503_16239.orderedAnalyticEval`. -/
theorem orderedAnalyticEval_def {r : ℕ} (f : (Fin r → ℂ) → ℂ) (X : Fin r → Matrix ι ι ℂ) :
    orderedAnalyticEval f X =
      ∑' d : Fin r → ℕ,
        (multivarPartialDeriv d f 0 / ∏ l : Fin r, ((d l).factorial : ℂ)) •
          (List.ofFn fun l : Fin r ↦ (X l) ^ (d l)).prod := rfl

private lemma hasSum_changeOrigin_multivar {r : ℕ} {f : (Fin r → ℂ) → ℂ} {R : Fin r → ℝ}
    (hR : ∀ l, 0 < R l)
    (hf : AnalyticOnNhd ℂ f {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l})
    {lam : Fin r → ℂ} (hlam : ∀ l, ‖lam l‖ < R l) (q : Fin r → ℕ) :
    HasSum (fun d : Fin r → ℕ ↦
      (multivarPartialDeriv d f 0 / ∏ l : Fin r, ((d l).factorial : ℂ)) *
        ∏ l : Fin r, ((d l).choose (q l) : ℂ) * (lam l) ^ (d l - q l))
      (multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) := by
  have hts := (hasSum_multivar_taylor hR (analyticOnNhd_multivarPartialDeriv q hf) hlam).div_const
    (∏ l : Fin r, ((q l).factorial : ℂ))
  have h0_mem : (0 : Fin r → ℂ) ∈ {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l} := fun l ↦ by simpa using hR l
  have hterm : ∀ α : Fin r → ℕ,
      (multivarPartialDeriv (q + α) f 0 / ∏ l : Fin r, (((q + α) l).factorial : ℂ)) *
        (∏ l : Fin r, (((q + α) l).choose (q l) : ℂ) * (lam l) ^ ((q + α) l - q l)) =
      (∏ l : Fin r, (lam l) ^ α l) *
        (multivarPartialDeriv α (multivarPartialDeriv q f) 0 /
          ∏ l : Fin r, ((α l).factorial : ℂ)) /
        (∏ l : Fin r, ((q l).factorial : ℂ)) := by
    intro α
    rw [← multivarPartialDeriv_add_index q α (hf 0 h0_mem)]
    have hfac : (∏ l : Fin r, ((α l).factorial : ℂ)) * (∏ l : Fin r, ((q l).factorial : ℂ)) *
        (∏ l : Fin r, (((q + α) l).choose (q l) : ℂ)) =
        ∏ l : Fin r, (((q + α) l).factorial : ℂ) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hdesc : (((q l + α l).choose (q l) : ℂ) * ((q l).factorial : ℂ) *
          ((α l).factorial : ℂ)) = ((q l + α l).factorial : ℂ) := by
        exact_mod_cast (by
          simpa only [Nat.add_sub_cancel_left] using
            Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (q l) (α l)))
      change ((α l).factorial : ℂ) * ((q l).factorial : ℂ) *
          (((q l + α l).choose (q l) : ℂ)) = ((q l + α l).factorial : ℂ)
      rw [← hdesc]; ring
    have hprod_split : (∏ l : Fin r, (((q + α) l).choose (q l) : ℂ) *
        (lam l) ^ ((q + α) l - q l)) =
        (∏ l : Fin r, (((q + α) l).choose (q l) : ℂ)) * (∏ l : Fin r, (lam l) ^ α l) := by
      rw [Finset.prod_mul_distrib]; congr 1; refine Finset.prod_congr rfl fun l _ ↦ by simp
    rw [hprod_split]
    have hne1 : (∏ l : Fin r, ((α l).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (∏ l : Fin r, ((q l).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (∏ l : Fin r, (((q + α) l).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2, hne3]; rw [← hfac]; ring
  have hinj : Function.Injective (fun α : Fin r → ℕ ↦ q + α) :=
    fun α₁ α₂ h ↦ funext fun l ↦ Nat.add_left_cancel (congrFun h l)
  refine (hinj.hasSum_iff ?_).mp (hts.congr_fun hterm)
  intro d hd
  have hlt : ∃ l, d l < q l := by
    by_contra! hle
    exact hd ⟨fun l ↦ d l - q l, funext fun l ↦ Nat.add_sub_of_le (hle l)⟩
  obtain ⟨l, hl⟩ := hlt
  have hzero : (∏ i : Fin r, ((d i).choose (q i) : ℂ) * (lam i) ^ (d i - q i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) (by simp [Nat.choose_eq_zero_of_lt hl])
  rw [hzero, mul_zero]

/-- Theorem 1 (convergent ordered power series): if `f` is analytic on the open polydisc
`{z | ∀ l, ‖z l‖ < R l}` and all eigenvalues of each `X l` satisfy `‖lam‖ < R l`, then the
ordered power series converges unconditionally to `multivarMatrixFun f X`. -/
theorem hasSum_multivarMatrixFun_tsum {r : ℕ} {f : (Fin r → ℂ) → ℂ} {R : Fin r → ℝ}
    (hR : ∀ l, 0 < R l)
    (hf : AnalyticOnNhd ℂ f {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l})
    (X : Fin r → Matrix ι ι ℂ)
    (hX : ∀ l, ∀ lam ∈ eigFinset (X l), ‖lam‖ < R l) :
    HasSum (fun d : Fin r → ℕ ↦
      (multivarPartialDeriv d f 0 / ∏ l : Fin r, ((d l).factorial : ℂ)) •
        (List.ofFn fun l : Fin r ↦ (X l) ^ (d l)).prod)
      (multivarMatrixFun f X) := by
  have hterm : ∀ lam ∈ Fintype.piFinset (fun l : Fin r ↦ eigFinset (X l)),
      ∀ q ∈ Fintype.piFinset (fun l : Fin r ↦
        Finset.range (nilpotencyClass (spectralNilp (X l) (lam l)))),
      HasSum (fun d : Fin r → ℕ ↦
        ((multivarPartialDeriv d f 0 / ∏ l : Fin r, ((d l).factorial : ℂ)) *
          ∏ l : Fin r, ((d l).choose (q l) : ℂ) * (lam l) ^ (d l - q l)) •
          (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod)
        ((multivarPartialDeriv q f lam / ∏ l : Fin r, ((q l).factorial : ℂ)) •
          (List.ofFn fun l : Fin r ↦ spectralFactor (X l) (lam l) (q l)).prod) :=
    fun lam hlam q _ ↦ (hasSum_changeOrigin_multivar hR hf
      (fun l ↦ hX l (lam l) (Fintype.mem_piFinset.mp hlam l)) q).smul_const _
  have hsum := hasSum_sum fun lam hlam ↦ hasSum_sum fun q hq ↦ hterm lam hlam q hq
  rw [← multivarMatrixFun_def] at hsum
  refine hsum.congr_fun fun d ↦ ?_
  rw [prod_pow_eq_sum_spectral d X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul]

/-- Under the polydisc analyticity hypothesis of Theorem 1, `multivarMatrixFun f X` equals
`orderedAnalyticEval f X`. -/
theorem multivarMatrixFun_eq_orderedAnalyticEval {r : ℕ} {f : (Fin r → ℂ) → ℂ} {R : Fin r → ℝ}
    (hR : ∀ l, 0 < R l)
    (hf : AnalyticOnNhd ℂ f {z : Fin r → ℂ | ∀ l, ‖z l‖ < R l})
    (X : Fin r → Matrix ι ι ℂ)
    (hX : ∀ l, ∀ lam ∈ eigFinset (X l), ‖lam‖ < R l) :
    multivarMatrixFun f X = orderedAnalyticEval f X :=
  (hasSum_multivarMatrixFun_tsum hR hf X hX).tsum_eq.symm

end MultivarMatrixFun

end Papers.arxiv_2503_16239
