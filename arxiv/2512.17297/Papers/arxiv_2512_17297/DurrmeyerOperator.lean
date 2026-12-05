module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "A representation for the integral kernel of the composition of
   multivariate Bernstein-Durrmeyer operators", arXiv:2512.17297v1,
   https://arxiv.org/abs/2512.17297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17297.SimplexBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.Analysis.Polynomial.Bernstein
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Simplex Inner Product, Dirichlet Integrals, and Multivariate Bernstein–Durrmeyer Operators

This module formalizes the $L^2(\mathbb{S}^d)$ pairing, exact Dirichlet/Bernstein simplex
integrals, and multivariate Bernstein–Durrmeyer operators $M_n$ on `TauCeti.fullSimplex d` from
Sections 2–3 of Abel, Acu, Heilmann, and Rașa (`arXiv:2512.17297`):

- **Simplex inner product and Dirichlet monomial integrals**: the pairing
  $\langle f, g \rangle = \int_{\mathbb{S}^d} f(x) g(x)\,\mathrm{d}x$, exact inductive evaluation
  $\int_{\mathbb{S}^d} \mathbf{x}^\alpha\,\mathrm{d}x = \frac{\alpha!}{(|\alpha| + d)!}$,
  $\langle \mathbf{1}, B_\alpha \rangle = \frac{|\alpha|!}{(|\alpha| + d)!}$, and the Gram matrix
  formula for $\langle B_\alpha, B_\beta \rangle$.
- **Multivariate Bernstein–Durrmeyer operators and kernels**: degree-$n$ operator $M_n$ and
  symmetric kernel $K_n(x, y)$, constant reproduction on $\mathbb{R}^d$, integral-kernel
  representation on $L^1(\mathbb{S}^d)$, and domain inclusions
  $L^p(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$ ($1 \le p \le \infty$) and
  $C(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$.

## Main declarations

- `Papers.«arxiv-2512.17297».simplexInner`,
  `Papers.«arxiv-2512.17297».simplexInner_def`,
  `Papers.«arxiv-2512.17297».simplexInner_comm`,
  `Papers.«arxiv-2512.17297».simplexInner_zero_left`,
  `Papers.«arxiv-2512.17297».simplexInner_zero_right`,
  `Papers.«arxiv-2512.17297».simplexInner_const_left`,
  `Papers.«arxiv-2512.17297».simplexInner_const_right`,
  `Papers.«arxiv-2512.17297».simplexInner_const_mul_left`,
  `Papers.«arxiv-2512.17297».simplexInner_const_mul_right`,
  `Papers.«arxiv-2512.17297».simplexInner_finsetSum_left`,
  `Papers.«arxiv-2512.17297».simplexInner_finsetSum_right`.
- `Papers.«arxiv-2512.17297».setIntegral_fullSimplex_prod_barycentricCoords_pow`,
  `Papers.«arxiv-2512.17297».setIntegral_fullSimplex_one`,
  `Papers.«arxiv-2512.17297».simplexInner_one_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».simplexInner_one_simplexBernsteinEval_pos`,
  `Papers.«arxiv-2512.17297».simplexInner_one_simplexBernsteinEval_ne_zero`,
  `Papers.«arxiv-2512.17297».simplexInner_simplexBernsteinEval`.
- `Papers.«arxiv-2512.17297».simplexDurrmeyerOp`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_def`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_eq_factorial`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_const_mul`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_add`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_finsetSum`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerKernel`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerKernel_def`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerKernel_comm`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerKernel_eq_factorial`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerKernel_nonneg`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerOp`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerKernel`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerKernel_left`,
  `Papers.«arxiv-2512.17297».continuous_simplexDurrmeyerKernel_right`,
  `Papers.«arxiv-2512.17297».integrableOn_simplexDurrmeyerOp`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_const`,
  `Papers.«arxiv-2512.17297».simplexDurrmeyerOp_eq_setIntegral`,
  `Papers.«arxiv-2512.17297».integrableOn_fullSimplex_of_memLp`,
  `Papers.«arxiv-2512.17297».integrableOn_fullSimplex_of_continuousOn`.

## Source correspondence

- `AAHR-Kernel-representations-multivariate-arXiv.tex`
  (`arXiv:2512.17297`):
  - Section 2 (`Notation`, lines 245–270): simplex inner product $\langle f, g \rangle$,
    multivariate Bernstein–Durrmeyer operator $M_n$ and degree-$n$ kernel $K_n$, and domain
    inclusions $L^p(\mathbb{S}^d), C(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$.
  - Section 3 (`The main result and its proof`, lines 308–316): Dirichlet/Bernstein simplex
    normalization $\langle \mathbf{1}, B_\alpha \rangle = |\alpha|! / (|\alpha| + d)!$ and basis
    inner-product identity $\int_{\mathbb{S}^d} B_\alpha(t) B_\beta(t)\,\mathrm{d}t$.
-/

@[expose] public section

namespace Papers.arxiv_2512_17297

open MeasureTheory Set WithLp
open scoped BigOperators ENNReal Polynomial

/-! ### Part 1: Simplex inner product and Dirichlet / Bernstein simplex integrals -/

/-- Unweighted $L^2(\mathbb{S}^d)$ inner-product pairing
$\langle f, g \rangle = \int_{\mathbb{S}^d} f(x) g(x)\,\mathrm{d}x$ on `TauCeti.fullSimplex d`. -/
noncomputable def simplexInner (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in TauCeti.fullSimplex d, f x * g x

/-- Definitional formula for `simplexInner`. -/
theorem simplexInner_def (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d f g = ∫ x in TauCeti.fullSimplex d, f x * g x := rfl

/-- Symmetry $\langle f, g \rangle = \langle g, f \rangle$ of `simplexInner`. -/
theorem simplexInner_comm (d : ℕ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d f g = simplexInner d g f := by
  simp_rw [simplexInner_def, mul_comm]

/-- Left zero law for `simplexInner`. -/
@[simp, grind =]
theorem simplexInner_zero_left (d : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d (fun _ ↦ 0) g = 0 := by
  simp [simplexInner_def]

/-- Right zero law for `simplexInner`. -/
@[simp, grind =]
theorem simplexInner_zero_right (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d f (fun _ ↦ 0) = 0 := by
  simp [simplexInner_def]

/-- Scalar-constant left rule $\langle c, g \rangle = c \langle \mathbf{1}, g \rangle$. -/
theorem simplexInner_const_left (d : ℕ) (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d (fun _ ↦ c) g = c * simplexInner d (fun _ ↦ 1) g := by
  simp_rw [simplexInner_def, one_mul]
  exact integral_const_mul c g

/-- Scalar-constant right rule $\langle f, c \rangle = c \langle f, \mathbf{1} \rangle$. -/
theorem simplexInner_const_right (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    simplexInner d f (fun _ ↦ c) = c * simplexInner d f (fun _ ↦ 1) := by
  rw [simplexInner_comm, simplexInner_const_left, simplexInner_comm]

/-- Left scalar homogeneity $\langle c f, g \rangle = c \langle f, g \rangle$. -/
theorem simplexInner_const_mul_left (d : ℕ) (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d (fun x ↦ c * f x) g = c * simplexInner d f g := by
  simp_rw [simplexInner_def, mul_assoc]
  exact integral_const_mul c _

/-- Right scalar homogeneity $\langle f, c g \rangle = c \langle f, g \rangle$. -/
theorem simplexInner_const_mul_right (d : ℕ) (c : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    simplexInner d f (fun x ↦ c * g x) = c * simplexInner d f g := by
  rw [simplexInner_comm, simplexInner_const_mul_left, simplexInner_comm]

/-- Finite-sum linearity in the left slot of `simplexInner`. -/
theorem simplexInner_finsetSum_left {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (fun x ↦ f i x * g x) (TauCeti.fullSimplex d) volume) :
    simplexInner d (fun x ↦ ∑ i ∈ s, f i x) g = ∑ i ∈ s, simplexInner d (f i) g := by
  simp_rw [simplexInner_def, Finset.sum_mul]
  exact integral_finsetSum s hf

/-- Finite-sum linearity in the right slot of `simplexInner`. -/
theorem simplexInner_finsetSum_right {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (g : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ∀ i ∈ s, IntegrableOn (fun x ↦ f x * g i x) (TauCeti.fullSimplex d) volume) :
    simplexInner d f (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, simplexInner d f (g i) := by
  simp_rw [simplexInner_def, Finset.mul_sum]
  exact integral_finsetSum s hg

private lemma setIntegral_Icc_sub_pow_mul_pow {s : ℝ} (hs : 0 ≤ s) (a b : ℕ) :
    ∫ t in Icc 0 s, (s - t) ^ a * t ^ b =
      ((a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ)) * s ^ (a + b + 1) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [Icc_self, pow_succ, mul_zero, mul_zero]
    exact setIntegral_measure_zero _ (measure_singleton (0 : ℝ))
  · have hch_ne : ((a + b).choose b : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left b a)).ne'
    have hs_pow_ne : s ^ (a + b) ≠ 0 := pow_ne_zero _ hs_pos.ne'
    have hrew : ∀ t : ℝ, (s - t) ^ a * t ^ b =
        (s ^ (a + b) / ((a + b).choose b : ℝ)) *
          Polynomial.intervalBernstein 0 s (a + b) b t := fun t ↦ by
      rw [Polynomial.intervalBernstein_apply hs_pos, sub_zero, sub_zero, add_tsub_cancel_right]
      field_simp [hch_ne, hs_pow_ne]
    simp_rw [hrew]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
      Polynomial.integral_intervalBernstein hs_pos (Nat.le_add_left b a), sub_zero]
    have hnat : (a + b + 1).factorial =
        (a + b).choose b * (a + b + 1) * a.factorial * b.factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
      rw [Nat.add_sub_cancel_right] at hch
      calc (a + b + 1).factorial
          = (a + b + 1) * (a + b).factorial := Nat.factorial_succ (a + b)
        _ = (a + b + 1) * ((a + b).choose b * b.factorial * a.factorial) := by rw [← hch]
        _ = (a + b).choose b * (a + b + 1) * a.factorial * b.factorial := by ring
    have hfac : ((a + b + 1).factorial : ℝ) =
        ((a + b).choose b : ℝ) * (((a + b : ℕ) : ℝ) + 1) *
          (a.factorial : ℝ) * (b.factorial : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hcast ⊢
      linarith
    have hfac1 : (((a + b : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have hfac_tot : ((a + b + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_succ]
    field_simp [hch_ne, hfac1, hfac_tot]
    rw [hfac]

private lemma prod_barycentricCoords_insertNth_zero {d : ℕ} (α : Fin (d + 2) → ℕ)
    (y : Fin d → ℝ) (t : ℝ) :
    (∏ i : Fin (d + 2),
        barycentricCoords (toLp 2 (Fin.insertNth (0 : Fin (d + 1)) t y)) i ^ α i) =
      (((1 - ∑ k : Fin d, y k) - t) ^ α 0 * t ^ α 1) *
        ∏ k : Fin d, y k ^ α k.succ.succ := by
  set x : EuclideanSpace ℝ (Fin (d + 1)) := toLp 2 (Fin.insertNth (0 : Fin (d + 1)) t y)
  have hx0 : x 0 = t := by simp [x]
  have hxs (k : Fin d) : x k.succ = y k := by simp [x]
  have hsum : ∑ m : Fin (d + 1), x m = t + ∑ k : Fin d, y k := by
    rw [Fin.sum_univ_succ, hx0]
    simp_rw [hxs]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, barycentricCoords_zero, hsum,
    show (1 : Fin (d + 2)) = (0 : Fin (d + 1)).succ from rfl,
    barycentricCoords_succ, hx0]
  have htail : (∏ k : Fin d, barycentricCoords x k.succ.succ ^ α k.succ.succ) =
      ∏ k : Fin d, y k ^ α k.succ.succ :=
    Finset.prod_congr rfl fun k _ ↦ by rw [barycentricCoords_succ, hxs]
  rw [htail, sub_add_eq_sub_sub, sub_right_comm, mul_assoc]

/-- Exact Dirichlet monomial integral on `TauCeti.fullSimplex d`:
$\int_{\mathbb{S}^d} \prod_{i=0}^d x_i^{\alpha_i}\,\mathrm{d}x =
\frac{\prod_{i=0}^d \alpha_i!}{(|\alpha| + d)!}$. -/
theorem setIntegral_fullSimplex_prod_barycentricCoords_pow (d : ℕ) (α : Fin (d + 1) → ℕ) :
    ∫ x in TauCeti.fullSimplex d, (∏ i, barycentricCoords x i ^ α i) =
      (∏ i, (α i).factorial : ℝ) / (((∑ i, α i) + d).factorial : ℝ) := by
  induction d with
  | zero =>
    have huniv : TauCeti.fullSimplex 0 = Set.univ := by
      ext x; simp [TauCeti.mem_fullSimplex_iff]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      have hpre := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin 0 → ℝ))).nullMeasurableSet
      rw [Set.preimage_univ] at hpre
      rw [hpre, volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
    have hprod : ∀ x : EuclideanSpace ℝ (Fin 0),
        (∏ i : Fin 1, barycentricCoords x i ^ α i) = 1 := fun x ↦ by
      rw [Fin.prod_univ_one, barycentricCoords_zero, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, one_pow]
    have hfac : (α 0).factorial ≠ 0 := Nat.factorial_ne_zero _
    simp_rw [huniv, hprod]
    rw [Fin.prod_univ_one, Fin.sum_univ_one, add_zero, setIntegral_const, Measure.real_def, hvol,
      ENNReal.toReal_one, one_smul, div_self (Nat.cast_ne_zero.mpr hfac)]
  | succ d ih =>
    set D : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ ∏ i, barycentricCoords x i ^ α i
    have hD_cont : Continuous D := continuous_finsetProd _ fun i _ ↦
      ((continuous_apply i).comp continuous_barycentricCoords).pow (α i)
    have hD_int : IntegrableOn D (TauCeti.fullSimplex (d + 1)) volume :=
      hD_cont.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex (d + 1))
    rw [TauCeti.setIntegral_fullSimplex_eq_iterated hD_int 0]
    let β : Fin (d + 1) → ℕ := Fin.cons (α 0 + α 1 + 1) fun k ↦ α k.succ.succ
    let c : ℝ := ((α 0).factorial * (α 1).factorial : ℝ) / ((α 0 + α 1 + 1).factorial : ℝ)
    have hslice (y : Fin d → ℝ) (hy : y ∈ TauCeti.coordinateSimplex (Fin d)) :
        (∫ t in Icc 0 (1 - ∑ k, y k), D (toLp 2 (Fin.insertNth 0 t y))) =
          c * ∏ j : Fin (d + 1), barycentricCoords (toLp 2 y) j ^ β j := by
      have hs : 0 ≤ 1 - ∑ k, y k :=
        sub_nonneg.mpr ((TauCeti.mem_coordinateSimplex _ _).mp hy).2
      simp only [D, prod_barycentricCoords_insertNth_zero, integral_mul_const,
        setIntegral_Icc_sub_pow_mul_pow hs]
      rw [Fin.prod_univ_succ]
      simp [c, β, mul_assoc]
    have hΔd : ofLp ⁻¹' TauCeti.coordinateSimplex (Fin d) = TauCeti.fullSimplex d := by
      ext z; simp
    rw [setIntegral_congr_fun (TauCeti.isClosed_coordinateSimplex _).measurableSet hslice,
      ← (PiLp.volume_preserving_ofLp (Fin d)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding,
      hΔd]
    change ∫ z in TauCeti.fullSimplex d, c * (∏ j, barycentricCoords z j ^ β j) = _
    rw [integral_const_mul, ih β]
    have h01 : (0 : Fin (d + 1)).succ = (1 : Fin (d + 2)) := rfl
    have hβ_prod : ∏ j : Fin (d + 1), (β j).factorial =
        (α 0 + α 1 + 1).factorial * ∏ k : Fin d, (α k.succ.succ).factorial := by
      rw [Fin.prod_univ_succ]; rfl
    have hα_prod : ∏ i : Fin (d + 2), (α i).factorial =
        (α 0).factorial * (α 1).factorial * ∏ k : Fin d, (α k.succ.succ).factorial := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, h01, mul_assoc]
    have hβ_sum : (∑ j : Fin (d + 1), β j) + d = (∑ i : Fin (d + 2), α i) + (d + 1) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := α), Fin.sum_univ_succ (f := fun k ↦ α k.succ),
        h01]
      simp only [β, Fin.cons_zero, Fin.cons_succ]
      omega
    have h12_ne : ((α 0 + α 1 + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← Nat.cast_prod, ← Nat.cast_prod, hβ_prod, hβ_sum, hα_prod]
    push_cast
    dsimp only [c]
    rw [div_mul_div_comm, mul_left_comm ((α 0).factorial * (α 1).factorial : ℝ),
      mul_div_mul_left _ _ h12_ne]

/-- Volume integral $\int_{\mathbb{S}^d} 1\,\mathrm{d}x = \frac{1}{d!}$ on `TauCeti.fullSimplex d`.
-/
theorem setIntegral_fullSimplex_one (d : ℕ) :
    ∫ _ in TauCeti.fullSimplex d, (1 : ℝ) = 1 / (d.factorial : ℝ) := by
  have h := setIntegral_fullSimplex_prod_barycentricCoords_pow d 0
  simpa using h

/-- Exact normalization $\langle \mathbf{1}, B_\alpha \rangle =
\frac{|\alpha|!}{(|\alpha| + d)!}$ of the $d$-variate Bernstein basis on `TauCeti.fullSimplex d`.
-/
theorem simplexInner_one_simplexBernsteinEval (d : ℕ) (α : Fin (d + 1) → ℕ) :
    simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) =
      ((∑ i, α i).factorial : ℝ) / (((∑ i, α i) + d).factorial : ℝ) := by
  rw [simplexInner_def]
  simp_rw [one_mul, simplexBernsteinEval_def]
  rw [integral_const_mul, setIntegral_fullSimplex_prod_barycentricCoords_pow, mul_div_assoc']
  congr 1
  have hspec := Nat.multinomial_spec Finset.univ α
  rw [mul_comm] at hspec
  exact_mod_cast hspec

/-- Strict positivity $\langle \mathbf{1}, B_\alpha \rangle > 0$ for every multi-index $\alpha$. -/
theorem simplexInner_one_simplexBernsteinEval_pos (d : ℕ) (α : Fin (d + 1) → ℕ) :
    0 < simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) := by
  rw [simplexInner_one_simplexBernsteinEval]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Nonvanishing $\langle \mathbf{1}, B_\alpha \rangle \ne 0$ for every multi-index $\alpha$. -/
theorem simplexInner_one_simplexBernsteinEval_ne_zero (d : ℕ) (α : Fin (d + 1) → ℕ) :
    simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) ≠ 0 :=
  (simplexInner_one_simplexBernsteinEval_pos d α).ne'

/-- Simplex inner product of two multivariate Bernstein basis polynomials:
$\langle B_\alpha, B_\beta \rangle = \frac{\binom{|\alpha|}{\alpha}\binom{|\beta|}{\beta}}
{\binom{|\alpha + \beta|}{\alpha + \beta}} \langle \mathbf{1}, B_{\alpha + \beta} \rangle$. -/
theorem simplexInner_simplexBernsteinEval (d : ℕ) (α β : Fin (d + 1) → ℕ) :
    simplexInner d (simplexBernsteinEval d α) (simplexBernsteinEval d β) =
      ((Nat.multinomial Finset.univ α * Nat.multinomial Finset.univ β : ℝ) /
        (Nat.multinomial Finset.univ (α + β) : ℝ)) *
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d (α + β)) := by
  rw [simplexInner_def, simplexInner_def]
  simp_rw [simplexBernsteinEval_mul, one_mul]
  exact integral_const_mul _ _

/-! ### Part 2: Multivariate Bernstein–Durrmeyer operator, degree-$n$ kernel, and domains -/

/-- The degree-$n$ multivariate Bernstein–Durrmeyer operator
$(M_n f)(x) = \sum_{|\alpha| = n} \frac{\langle f, B_\alpha \rangle}
{\langle \mathbf{1}, B_\alpha \rangle} B_\alpha(x)$ on $\mathbb{R}^d$. -/
noncomputable def simplexDurrmeyerOp (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ MvPolynomial.simplexIndex d n,
    (simplexInner d f (simplexBernsteinEval d α) /
      simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
      simplexBernsteinEval d α x

/-- Definitional formula for `simplexDurrmeyerOp`. -/
theorem simplexDurrmeyerOp_def (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n f x =
      ∑ α ∈ MvPolynomial.simplexIndex d n,
        (simplexInner d f (simplexBernsteinEval d α) /
          simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
          simplexBernsteinEval d α x := rfl

/-- Explicit factorial-normalized expansion
$(M_n f)(x) = \frac{(n + d)!}{n!} \sum_{|\alpha| = n} \langle f, B_\alpha \rangle B_\alpha(x)$. -/
theorem simplexDurrmeyerOp_eq_factorial (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n f x =
      (((n + d).factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ α ∈ MvPolynomial.simplexIndex d n,
          simplexInner d f (simplexBernsteinEval d α) * simplexBernsteinEval d α x := by
  rw [simplexDurrmeyerOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [simplexInner_one_simplexBernsteinEval, MvPolynomial.mem_simplexIndex_iff.mp hα,
    div_div_eq_mul_div]
  ring

/-- Scalar homogeneity $(M_n (c f))(x) = c (M_n f)(x)$. -/
theorem simplexDurrmeyerOp_const_mul (d n : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n (fun y ↦ c * f y) x = c * simplexDurrmeyerOp d n f x := by
  simp_rw [simplexDurrmeyerOp_def, simplexInner_const_mul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Additivity of `simplexDurrmeyerOp` on functions integrable on `TauCeti.fullSimplex d`. -/
theorem simplexDurrmeyerOp_add {d n : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (TauCeti.fullSimplex d) volume)
    (hg : IntegrableOn g (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n (fun y ↦ f y + g y) x =
      simplexDurrmeyerOp d n f x + simplexDurrmeyerOp d n g x := by
  simp_rw [simplexDurrmeyerOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hB : ContinuousOn (simplexBernsteinEval d α) (TauCeti.fullSimplex d) :=
    (continuous_simplexBernsteinEval d α).continuousOn
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  have hadd : simplexInner d (fun y ↦ f y + g y) (simplexBernsteinEval d α) =
      simplexInner d f (simplexBernsteinEval d α) +
        simplexInner d g (simplexBernsteinEval d α) := by
    simp_rw [simplexInner_def, add_mul]
    exact integral_add (hf.mul_continuousOn hB hK) (hg.mul_continuousOn hB hK)
  rw [hadd, add_div, add_mul]

/-- Finite-sum linearity of `simplexDurrmeyerOp` on functions integrable on
`TauCeti.fullSimplex d`. -/
theorem simplexDurrmeyerOp_finsetSum {ι : Type*} {d n : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, simplexDurrmeyerOp d n (f i) x := by
  simp_rw [simplexDurrmeyerOp_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hB : ContinuousOn (simplexBernsteinEval d α) (TauCeti.fullSimplex d) :=
    (continuous_simplexBernsteinEval d α).continuousOn
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  rw [simplexInner_finsetSum_left s f _ (fun i hi ↦ (hf i hi).mul_continuousOn hB hK),
    Finset.sum_div, Finset.sum_mul]

/-- The degree-$n$ multivariate Bernstein–Durrmeyer integral kernel
$K_n(x, y) = \sum_{|\alpha| = n} \frac{B_\alpha(x) B_\alpha(y)}
{\langle \mathbf{1}, B_\alpha \rangle}$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
noncomputable def simplexDurrmeyerKernel (d n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ MvPolynomial.simplexIndex d n,
    (simplexBernsteinEval d α x * simplexBernsteinEval d α y) /
      simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)

/-- Definitional formula for `simplexDurrmeyerKernel`. -/
theorem simplexDurrmeyerKernel_def (d n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerKernel d n x y =
      ∑ α ∈ MvPolynomial.simplexIndex d n,
        (simplexBernsteinEval d α x * simplexBernsteinEval d α y) /
          simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) := rfl

/-- Symmetry $K_n(x, y) = K_n(y, x)$ of `simplexDurrmeyerKernel`. -/
theorem simplexDurrmeyerKernel_comm (d n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerKernel d n x y = simplexDurrmeyerKernel d n y x := by
  simp_rw [simplexDurrmeyerKernel_def, mul_comm (simplexBernsteinEval d _ x)]

/-- Explicit factorial representation
$K_n(x, y) = \frac{(n + d)!}{n!} \sum_{|\alpha| = n} B_\alpha(x) B_\alpha(y)$. -/
theorem simplexDurrmeyerKernel_eq_factorial (d n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerKernel d n x y =
      (((n + d).factorial : ℝ) / (n.factorial : ℝ)) *
        ∑ α ∈ MvPolynomial.simplexIndex d n,
          simplexBernsteinEval d α x * simplexBernsteinEval d α y := by
  rw [simplexDurrmeyerKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [simplexInner_one_simplexBernsteinEval, MvPolynomial.mem_simplexIndex_iff.mp hα,
    div_div_eq_mul_div]
  ring

/-- Nonnegativity $K_n(x, y) \ge 0$ for $x, y \in \mathrm{fullSimplex}(d)$. -/
theorem simplexDurrmeyerKernel_nonneg {d n : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.fullSimplex d) (hy : y ∈ TauCeti.fullSimplex d) :
    0 ≤ simplexDurrmeyerKernel d n x y := by
  rw [simplexDurrmeyerKernel_def]
  exact Finset.sum_nonneg fun α _ ↦ div_nonneg
    (mul_nonneg (simplexBernsteinEval_nonneg α hx) (simplexBernsteinEval_nonneg α hy))
    (simplexInner_one_simplexBernsteinEval_pos d α).le

/-- Continuity of `simplexDurrmeyerOp d n f` on $\mathbb{R}^d$ for every function $f$. -/
@[fun_prop]
theorem continuous_simplexDurrmeyerOp (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (simplexDurrmeyerOp d n f) :=
  continuous_finsetSum _ fun α _ ↦
    continuous_const.mul (continuous_simplexBernsteinEval d α)

/-- Joint continuity of `simplexDurrmeyerKernel d n` on $\mathbb{R}^d \times \mathbb{R}^d$. -/
@[fun_prop]
theorem continuous_simplexDurrmeyerKernel (d n : ℕ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      simplexDurrmeyerKernel d n p.1 p.2 :=
  continuous_finsetSum _ fun α _ ↦
    (((continuous_simplexBernsteinEval d α).comp continuous_fst).mul
      ((continuous_simplexBernsteinEval d α).comp continuous_snd)).div_const _

/-- Continuity of `x ↦ simplexDurrmeyerKernel d n x y` in the first variable. -/
theorem continuous_simplexDurrmeyerKernel_left (d n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x ↦ simplexDurrmeyerKernel d n x y :=
  continuous_finsetSum _ fun α _ ↦
    ((continuous_simplexBernsteinEval d α).mul continuous_const).div_const _

/-- Continuity of `y ↦ simplexDurrmeyerKernel d n x y` in the second variable. -/
theorem continuous_simplexDurrmeyerKernel_right (d n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (simplexDurrmeyerKernel d n x) :=
  continuous_finsetSum _ fun α _ ↦
    (continuous_const.mul (continuous_simplexBernsteinEval d α)).div_const _

/-- Every image `simplexDurrmeyerOp d n f` is integrable on `TauCeti.fullSimplex d`. -/
theorem integrableOn_simplexDurrmeyerOp (d n : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IntegrableOn (simplexDurrmeyerOp d n f) (TauCeti.fullSimplex d) volume :=
  (continuous_simplexDurrmeyerOp d n f).continuousOn.integrableOn_compact
    (TauCeti.isCompact_fullSimplex d)

/-- Reproduction of constant functions: $(M_n c)(x) = c$ for all $x \in \mathbb{R}^d$. -/
@[simp]
theorem simplexDurrmeyerOp_const (d n : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n (fun _ ↦ c) x = c := by
  rw [simplexDurrmeyerOp_def]
  have hterm : ∀ α ∈ MvPolynomial.simplexIndex d n,
      (simplexInner d (fun _ ↦ c) (simplexBernsteinEval d α) /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
        simplexBernsteinEval d α x = c * simplexBernsteinEval d α x := fun α _ ↦ by
    rw [simplexInner_const_left,
      mul_div_cancel_right₀ c (simplexInner_one_simplexBernsteinEval_ne_zero d α)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_simplexBernsteinEval, mul_one]

/-- Integral-kernel representation $(M_n f)(x) = \int_{\mathbb{S}^d} f(y) K_n(x, y)\,\mathrm{d}y$
for $f \in L^1(\mathbb{S}^d)$ and all $x \in \mathbb{R}^d$. -/
theorem simplexDurrmeyerOp_eq_setIntegral {d n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (TauCeti.fullSimplex d) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplexDurrmeyerOp d n f x =
      ∫ y in TauCeti.fullSimplex d, f y * simplexDurrmeyerKernel d n x y := by
  have hK : IsCompact (TauCeti.fullSimplex d) := TauCeti.isCompact_fullSimplex d
  have hint : ∀ α ∈ MvPolynomial.simplexIndex d n,
      IntegrableOn (fun y ↦ f y * ((simplexBernsteinEval d α x * simplexBernsteinEval d α y) /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)))
        (TauCeti.fullSimplex d) volume := fun α _ ↦ by
    have hcont : Continuous fun y ↦ (simplexBernsteinEval d α x * simplexBernsteinEval d α y) /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α) :=
      (continuous_const.mul (continuous_simplexBernsteinEval d α)).div_const _
    exact hf.mul_continuousOn hcont.continuousOn hK
  simp_rw [simplexDurrmeyerKernel_def, Finset.mul_sum]
  rw [integral_finsetSum _ hint, simplexDurrmeyerOp_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hrew : ∀ y : EuclideanSpace ℝ (Fin d),
      f y * ((simplexBernsteinEval d α x * simplexBernsteinEval d α y) /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) =
      (simplexBernsteinEval d α x /
        simplexInner d (fun _ ↦ 1) (simplexBernsteinEval d α)) *
        (f y * simplexBernsteinEval d α y) := fun y ↦ by ring
  simp_rw [hrew]
  rw [integral_const_mul, ← simplexInner_def]
  ring

/-- Domain inclusion $L^p(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$ for $1 \le p \le \infty$ on
the finite-measure compact simplex `TauCeti.fullSimplex d`. -/
theorem integrableOn_fullSimplex_of_memLp {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f p (volume.restrict (TauCeti.fullSimplex d))) :
    IntegrableOn f (TauCeti.fullSimplex d) volume := by
  have : Fact (volume (TauCeti.fullSimplex d) < ⊤) :=
    ⟨(TauCeti.isCompact_fullSimplex d).measure_lt_top⟩
  exact memLp_one_iff_integrable.mp (hf.mono_exponent hp)

/-- Domain inclusion $C(\mathbb{S}^d) \subseteq L^1(\mathbb{S}^d)$ on the compact simplex
`TauCeti.fullSimplex d`. -/
theorem integrableOn_fullSimplex_of_continuousOn {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (TauCeti.fullSimplex d)) :
    IntegrableOn f (TauCeti.fullSimplex d) volume :=
  hf.integrableOn_compact (TauCeti.isCompact_fullSimplex d)

end Papers.arxiv_2512_17297
