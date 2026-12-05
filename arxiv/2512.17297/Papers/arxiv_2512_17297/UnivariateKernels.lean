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

public import PaperLib.Analysis.Approximation.Durrmeyer.Bernstein
public import Papers.arxiv_2512_17297.MainRepresentation

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Univariate Bernstein–Durrmeyer Composition Kernels ($r = 2$ and $r = 3$)

This module formalizes the univariate ($d = 1$) Bernstein–Durrmeyer composition kernel identities
quoted in Section 1 of Abel, Acu, Heilmann, and Rașa (`arXiv:2512.17297`, Theorems 1 and 2 of
Abel, Acu, Heilmann, and Rașa, *J. Math. Anal. Appl.* **555** (2026), Paper No. 130052) using
Mathlib's canonical `bernsteinPolynomial` and `PaperLib`'s `Polynomial.bernsteinDurrmeyerKernel`
and `Polynomial.bernsteinDurrmeyer`:

- **Bridge between univariate canonical carriers and $d = 1$ simplex definitions**: agreement of
  `(bernsteinPolynomial ℝ k l).eval x`, `Polynomial.bernsteinDurrmeyerKernel n x y`, and
  `Polynomial.bernsteinDurrmeyer n f x` with the $d = 1$ specializations of `simplexBernsteinEval`,
  `simplexDurrmeyerKernel`, and `simplexDurrmeyerOp`.
- **Two-operator composition kernel ($r = 2$)**: kernel $K_{m,n}(x, y)$ of $M_m \circ M_n$,
  $d = 1$ simplex identification, separate continuity, integral-operator action, Theorem 1
  $$K_{m,n}(x, y) = \frac{(m + 1)!(n + 1)!}{(m + n + 1)!}
    \sum_{k=0}^{\min(m, n)} \binom{m}{k}\binom{n}{k}
    \sum_{\ell=0}^k p_{k, \ell}(x) p_{k, \ell}(y),$$
  degree-index commutativity $K_{m,n} = K_{n,m}$, shifted-Legendre representation, and
  linear-combination decomposition of $M_m \circ M_n$ into $M_0, \dots, M_{\min(m, n)}$.
- **Three-operator composition kernel ($r = 3$)**: kernel $K_{n_3, n_2, n_1}(x, y)$ of
  $M_{n_3} \circ M_{n_2} \circ M_{n_1}$, integral-operator action, and Theorem 2
  $$K_{n_3, n_2, n_1}(x, y) =
    \frac{(n_3 + 1)!(n_2 + 1)!(n_1 + 1)!(n_3 + n_2 + n_1 + 1)!}
         {(n_3 + n_2 + 1)!(n_3 + n_1 + 1)!(n_2 + n_1 + 1)!}
    \sum_{k=0}^{\min(n_1, n_2, n_3)}
      \frac{\binom{n_3}{k}\binom{n_2}{k}\binom{n_1}{k}}{\binom{n_3 + n_2 + n_1 + 1}{k}}
      \sum_{\ell=0}^k p_{k, \ell}(x) p_{k, \ell}(y).$$

## Main declarations

- `Papers.«arxiv-2512.17297».eval_bernsteinPolynomial_eq_simplexBernsteinEval`,
  `Papers.«arxiv-2512.17297».sum_eval_bernsteinPolynomial_mul_eq_sum_simplexIndex`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_eq_simplexDurrmeyerOp`.
- `Papers.«arxiv-2512.17297».univariateCompKernel2`,
  `Papers.«arxiv-2512.17297».univariateCompKernel2_def`,
  `Papers.«arxiv-2512.17297».univariateCompKernel2_eq_simplexDurrmeyerCompKernel`,
  `Papers.«arxiv-2512.17297».continuous_univariateCompKernel2_left`,
  `Papers.«arxiv-2512.17297».continuous_univariateCompKernel2_right`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_comp_apply`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_comp_eq_intervalIntegral`,
  `Papers.«arxiv-2512.17297».univariateCompKernel2_eq_sum`,
  `Papers.«arxiv-2512.17297».univariateCompKernel2_comm`,
  `Papers.«arxiv-2512.17297».univariateCompKernel2_eq_sum_legendre`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_comp_eq_sum`.
- `Papers.«arxiv-2512.17297».univariateCompKernel3`,
  `Papers.«arxiv-2512.17297».univariateCompKernel3_def`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_comp3_apply`,
  `Papers.«arxiv-2512.17297».bernsteinDurrmeyer_comp3_eq_intervalIntegral`,
  `Papers.«arxiv-2512.17297».univariateCompKernel3_eq_sum`.

## Source correspondence

- `AAHR-Kernel-representations-multivariate-arXiv.tex`
  (`arXiv:2512.17297`), Section 1 (`Introduction`, lines 128–196):
  - Lines 132–139: univariate Bernstein–Durrmeyer operator $M_n$, kernel $K_n(x, y)$, and $d = 1$
    simplex bridge (`eval_bernsteinPolynomial_eq_simplexBernsteinEval`,
    `sum_eval_bernsteinPolynomial_mul_eq_sum_simplexIndex`,
    `bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel`,
    `bernsteinDurrmeyer_eq_simplexDurrmeyerOp`).
  - Theorem 1 (`\label{theorem-beautyful-representation-r=2}`, lines 142–155):
    `univariateCompKernel2`, `bernsteinDurrmeyer_comp_apply`,
    `bernsteinDurrmeyer_comp_eq_intervalIntegral`, and `univariateCompKernel2_eq_sum`.
  - Lines 157–176: shifted-Legendre representation (`univariateCompKernel2_eq_sum_legendre`),
    degree-index commutativity (`univariateCompKernel2_comm`), and linear-combination
    decomposition (`bernsteinDurrmeyer_comp_eq_sum`).
  - Theorem 2 (`\label{theorem-beautyful-representation-r=3}`, lines 178–195):
    `univariateCompKernel3`, `bernsteinDurrmeyer_comp3_apply`,
    `bernsteinDurrmeyer_comp3_eq_intervalIntegral`, and `univariateCompKernel3_eq_sum`.
-/

public section

namespace Papers.arxiv_2512_17297

open MeasureTheory Set WithLp
open scoped BigOperators

/-! ### Part 1: Bridge between univariate canonical carriers and $d = 1$ simplex definitions -/

private lemma multinomial_pair_eq_choose {k l : ℕ} (hlk : l ≤ k) :
    Nat.multinomial Finset.univ (![k - l, l] : Fin 2 → ℕ) = k.choose l := by
  have hsum : ∑ i : Fin 2, (![k - l, l] : Fin 2 → ℕ) i = k := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  have hprod : ∏ i : Fin 2, ((![k - l, l] : Fin 2 → ℕ) i).factorial =
      (k - l).factorial * l.factorial := by rw [Fin.prod_univ_two]; simp
  have hpos : 0 < (k - l).factorial * l.factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply (Nat.mul_right_inj hpos.ne').mp
  have hspec := Nat.multinomial_spec Finset.univ (![k - l, l] : Fin 2 → ℕ)
  rw [hprod, hsum] at hspec
  have hch := Nat.choose_mul_factorial_mul_factorial hlk
  calc ((k - l).factorial * l.factorial) *
        Nat.multinomial Finset.univ (![k - l, l] : Fin 2 → ℕ)
      = k.factorial := hspec
    _ = ((k - l).factorial * l.factorial) * k.choose l := by linarith

private noncomputable def euclideanSpaceFin1EquivReal :
    EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclideanSpaceFin1EquivReal :
    MeasurePreserving euclideanSpaceFin1EquivReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1))

private lemma preimage_euclideanSpaceFin1EquivReal_Icc :
    euclideanSpaceFin1EquivReal ⁻¹' Set.Icc (0 : ℝ) 1 = TauCeti.fullSimplex 1 := by
  ext z
  simp only [mem_preimage, euclideanSpaceFin1EquivReal, MeasurableEquiv.trans_apply,
    MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.funUnique_apply, mem_Icc,
    mem_fullSimplex_iff_bounds, Fin.forall_fin_one, Fin.sum_univ_one]
  tauto

private lemma integrableOn_fullSimplex_one_comp {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0))
      (TauCeti.fullSimplex 1) volume := by
  have h := (measurePreserving_euclideanSpaceFin1EquivReal.integrableOn_comp_preimage
    euclideanSpaceFin1EquivReal.measurableEmbedding).mpr hg
  rw [preimage_euclideanSpaceFin1EquivReal_Icc] at h
  exact h

private lemma setIntegral_fullSimplex_one_comp (g : ℝ → ℝ) :
    ∫ z in TauCeti.fullSimplex 1, g (z 0) = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
  have h := (measurePreserving_euclideanSpaceFin1EquivReal.setIntegral_preimage_emb
    euclideanSpaceFin1EquivReal.measurableEmbedding g (Set.Icc (0 : ℝ) 1)).symm
  rw [preimage_euclideanSpaceFin1EquivReal_Icc] at h
  exact h.symm

private lemma toLp_const_fin1_apply (z : EuclideanSpace ℝ (Fin 1)) :
    toLp 2 (fun _ : Fin 1 ↦ z 0) = z := by
  ext i; fin_cases i; rfl

/-- Identification of `(bernsteinPolynomial ℝ k l).eval x` with the $d = 1$ multivariate
Bernstein basis polynomial $B_{(k - \ell, \ell)}(x)$ for $\ell \le k$. -/
theorem eval_bernsteinPolynomial_eq_simplexBernsteinEval {k l : ℕ} (hlk : l ≤ k) (x : ℝ) :
    (bernsteinPolynomial ℝ k l).eval x =
      simplexBernsteinEval 1 ![k - l, l] (toLp 2 (fun _ : Fin 1 ↦ x)) := by
  simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [simplexBernsteinEval_def, multinomial_pair_eq_choose hlk, Fin.prod_univ_two]
  have hb0 : barycentricCoords (toLp 2 (fun _ : Fin 1 ↦ x)) 0 = 1 - x := by
    simp [barycentricCoords_zero]
  have hb1 : barycentricCoords (toLp 2 (fun _ : Fin 1 ↦ x)) 1 = x := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, barycentricCoords_succ]
  rw [hb0, hb1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Equality between the univariate sum $\sum_{\ell = 0}^k p_{k, \ell}(x) p_{k, \ell}(y)$ and the
$d = 1$ simplex multi-index sum $\sum_{|\alpha| = k} B_\alpha(x) B_\alpha(y)$. -/
theorem sum_eval_bernsteinPolynomial_mul_eq_sum_simplexIndex (k : ℕ) (x y : ℝ) :
    ∑ l ∈ Finset.range (k + 1),
        (bernsteinPolynomial ℝ k l).eval x * (bernsteinPolynomial ℝ k l).eval y =
      ∑ α ∈ MvPolynomial.simplexIndex 1 k,
        simplexBernsteinEval 1 α (toLp 2 (fun _ : Fin 1 ↦ x)) *
          simplexBernsteinEval 1 α (toLp 2 (fun _ : Fin 1 ↦ y)) := by
  refine Finset.sum_bij (fun l _ ↦ (![k - l, l] : Fin 2 → ℕ)) ?_ ?_ ?_ ?_
  · intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [MvPolynomial.mem_simplexIndex_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega
  · intro l₁ _ l₂ _ heq
    simpa using congrFun heq 1
  · intro α hα
    have hαsum : α 0 + α 1 = k := by
      simpa [Fin.sum_univ_two] using MvPolynomial.mem_simplexIndex_iff.mp hα
    refine ⟨α 1, Finset.mem_range.mpr (by omega), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega
    · simp
  · intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [eval_bernsteinPolynomial_eq_simplexBernsteinEval hlk x,
      eval_bernsteinPolynomial_eq_simplexBernsteinEval hlk y]

/-- Identification of `Polynomial.bernsteinDurrmeyerKernel n x y` with the $d = 1$ specialization
of `simplexDurrmeyerKernel`. -/
theorem bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel (n : ℕ) (x y : ℝ) :
    Polynomial.bernsteinDurrmeyerKernel n x y =
      simplexDurrmeyerKernel 1 n
        (toLp 2 (fun _ : Fin 1 ↦ x)) (toLp 2 (fun _ : Fin 1 ↦ y)) := by
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : (((n + 1).factorial : ℝ) / (n.factorial : ℝ)) = (n : ℝ) + 1 := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hn_ne]
  rw [Polynomial.bernsteinDurrmeyerKernel_apply, simplexDurrmeyerKernel_eq_factorial, hfac,
    sum_eval_bernsteinPolynomial_mul_eq_sum_simplexIndex]

/-- Identification of `Polynomial.bernsteinDurrmeyer n f x` with the $d = 1$ specialization of
`simplexDurrmeyerOp` for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_eq_simplexDurrmeyerOp {n : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer n f x =
      simplexDurrmeyerOp 1 n (fun z ↦ f (z 0)) (toLp 2 (fun _ : Fin 1 ↦ x)) := by
  rw [simplexDurrmeyerOp_eq_setIntegral (integrableOn_fullSimplex_one_comp hf)]
  have hker : ∀ z : EuclideanSpace ℝ (Fin 1),
      f (z 0) * simplexDurrmeyerKernel 1 n (toLp 2 (fun _ : Fin 1 ↦ x)) z =
        f (z 0) * Polynomial.bernsteinDurrmeyerKernel n x (z 0) := by
    intro z
    conv_lhs => rw [← toLp_const_fin1_apply z]
    rw [← bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel]
  simp_rw [hker]
  rw [setIntegral_fullSimplex_one_comp (fun y ↦ f y * Polynomial.bernsteinDurrmeyerKernel n x y),
    Polynomial.bernsteinDurrmeyer_apply]

/-! ### Part 2: Two-operator composition kernel ($r = 2$) and Section 1 consequences -/

/-- Integral kernel $K_{m,n}(x, y) = \int_0^1 K_m(x, t) K_n(t, y)\,\mathrm{d}t$ of the composition
$M_m \circ M_n$ of two univariate Bernstein–Durrmeyer operators. -/
noncomputable def univariateCompKernel2 (m n : ℕ) (x y : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    Polynomial.bernsteinDurrmeyerKernel m x t * Polynomial.bernsteinDurrmeyerKernel n t y

/-- Definitional formula for `univariateCompKernel2`. -/
theorem univariateCompKernel2_def (m n : ℕ) (x y : ℝ) :
    univariateCompKernel2 m n x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Polynomial.bernsteinDurrmeyerKernel m x t *
          Polynomial.bernsteinDurrmeyerKernel n t y := by rfl

/-- Identification of `univariateCompKernel2 m n x y` with the $d = 1$ specialization of
`simplexDurrmeyerCompKernel`. -/
theorem univariateCompKernel2_eq_simplexDurrmeyerCompKernel (m n : ℕ) (x y : ℝ) :
    univariateCompKernel2 m n x y =
      simplexDurrmeyerCompKernel 1 m n
        (toLp 2 (fun _ : Fin 1 ↦ x)) (toLp 2 (fun _ : Fin 1 ↦ y)) := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    simplexDurrmeyerKernel 1 m (toLp 2 (fun _ : Fin 1 ↦ x)) z *
      simplexDurrmeyerKernel 1 n z (toLp 2 (fun _ : Fin 1 ↦ y))
  have hg_int : IntegrableOn g (TauCeti.fullSimplex 1) volume :=
    ((continuous_simplexDurrmeyerKernel_right 1 m _).mul
      (continuous_simplexDurrmeyerKernel_left 1 n _)).continuousOn.integrableOn_compact
      (TauCeti.isCompact_fullSimplex 1)
  rw [simplexDurrmeyerCompKernel_eq_setIntegral]
  change univariateCompKernel2 m n x y = ∫ z in TauCeti.fullSimplex 1, g z
  rw [TauCeti.setIntegral_fullSimplex_eq_iterated hg_int 0]
  have huniv : TauCeti.coordinateSimplex (Fin 0) = Set.univ := by
    ext v; simp [TauCeti.mem_coordinateSimplex]
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  have hslice : ∀ v : Fin 0 → ℝ,
      (∫ t in Icc (0 : ℝ) (1 - ∑ k : Fin 0, v k), g (toLp 2 (Fin.insertNth 0 t v))) =
        univariateCompKernel2 m n x y := by
    intro v
    have hins : ∀ t : ℝ, (Fin.insertNth (0 : Fin 1) t v) = fun _ : Fin 1 ↦ t := by
      intro t; ext i; fin_cases i; simp
    simp_rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hins, g,
      ← bernsteinDurrmeyerKernel_eq_simplexDurrmeyerKernel, ← univariateCompKernel2_def]
  simp_rw [hslice, huniv]
  rw [Measure.restrict_univ, integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]

/-- Continuity of `x ↦ univariateCompKernel2 m n x y` in the first variable. -/
@[fun_prop]
theorem continuous_univariateCompKernel2_left (m n : ℕ) (y : ℝ) :
    Continuous fun x ↦ univariateCompKernel2 m n x y := by
  have heq : (fun x ↦ univariateCompKernel2 m n x y) =
      fun x ↦ simplexDurrmeyerCompKernel 1 m n
        (toLp 2 (fun _ : Fin 1 ↦ x)) (toLp 2 (fun _ : Fin 1 ↦ y)) :=
    funext fun x ↦ univariateCompKernel2_eq_simplexDurrmeyerCompKernel m n x y
  let e₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hlin : Continuous fun x : ℝ ↦ (toLp 2 (fun _ : Fin 1 ↦ x) : EuclideanSpace ℝ (Fin 1)) :=
    (continuous_id.smul (continuous_const (y := e₁))).congr fun x ↦ by ext i; simp [e₁]
  rw [heq]
  exact (continuous_simplexDurrmeyerCompKernel_left 1 m n _).comp hlin

/-- Continuity of `y ↦ univariateCompKernel2 m n x y` in the second variable. -/
@[fun_prop]
theorem continuous_univariateCompKernel2_right (m n : ℕ) (x : ℝ) :
    Continuous (univariateCompKernel2 m n x) := by
  have heq : univariateCompKernel2 m n x =
      fun y ↦ simplexDurrmeyerCompKernel 1 m n
        (toLp 2 (fun _ : Fin 1 ↦ x)) (toLp 2 (fun _ : Fin 1 ↦ y)) :=
    funext fun y ↦ univariateCompKernel2_eq_simplexDurrmeyerCompKernel m n x y
  let e₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hlin : Continuous fun y : ℝ ↦ (toLp 2 (fun _ : Fin 1 ↦ y) : EuclideanSpace ℝ (Fin 1)) :=
    (continuous_id.smul (continuous_const (y := e₁))).congr fun y ↦ by ext i; simp [e₁]
  rw [heq]
  exact (continuous_simplexDurrmeyerCompKernel_right 1 m n _).comp hlin

/-- Integral-kernel representation
$(M_m (M_n f))(x) = \int_{[0, 1]} f(y) K_{m, n}(x, y)\,\mathrm{d}y$ for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comp_apply (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer m (Polynomial.bernsteinDurrmeyer n f) x =
      ∫ y in Set.Icc (0 : ℝ) 1, f y * univariateCompKernel2 m n x y := by
  have hfn : IntegrableOn (Polynomial.bernsteinDurrmeyer n f) (Set.Icc (0 : ℝ) 1) volume :=
    Polynomial.integrableOn_bernsteinDurrmeyer n hf
  rw [bernsteinDurrmeyer_eq_simplexDurrmeyerOp hfn x]
  have hinner : (fun z : EuclideanSpace ℝ (Fin 1) ↦ Polynomial.bernsteinDurrmeyer n f (z 0)) =
      simplexDurrmeyerOp 1 n (fun w ↦ f (w 0)) := by
    ext z; rw [bernsteinDurrmeyer_eq_simplexDurrmeyerOp hf (z 0), toLp_const_fin1_apply]
  rw [hinner, simplexDurrmeyerOp_comp_apply (integrableOn_fullSimplex_one_comp hf)]
  have hker : ∀ z : EuclideanSpace ℝ (Fin 1),
      f (z 0) * simplexDurrmeyerCompKernel 1 m n (toLp 2 (fun _ : Fin 1 ↦ x)) z =
        f (z 0) * univariateCompKernel2 m n x (z 0) := by
    intro z
    conv_lhs => rw [← toLp_const_fin1_apply z]
    rw [← univariateCompKernel2_eq_simplexDurrmeyerCompKernel]
  simp_rw [hker]
  exact setIntegral_fullSimplex_one_comp (fun y ↦ f y * univariateCompKernel2 m n x y)

/-- Interval-integral representation
$(M_m (M_n f))(x) = \int_0^1 f(y) K_{m, n}(x, y)\,\mathrm{d}y$ for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comp_eq_intervalIntegral (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer m (Polynomial.bernsteinDurrmeyer n f) x =
      ∫ y in (0 : ℝ)..1, f y * univariateCompKernel2 m n x y := by
  rw [bernsteinDurrmeyer_comp_apply m n hf x, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- **Two-operator univariate composition kernel representation ($r = 2$).**
For all $m, n \in \mathbb{N}$ and all $x, y \in \mathbb{R}$,
$$K_{m,n}(x, y) = \frac{(m + 1)!(n + 1)!}{(m + n + 1)!}
  \sum_{k=0}^{\min(m, n)} \binom{m}{k}\binom{n}{k}
  \sum_{\ell=0}^k p_{k, \ell}(x) p_{k, \ell}(y).$$ -/
theorem univariateCompKernel2_eq_sum (m n : ℕ) (x y : ℝ) :
    univariateCompKernel2 m n x y =
      (((m + 1).factorial * (n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1), (m.choose k * n.choose k : ℝ) *
          ∑ l ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k l).eval x * (bernsteinPolynomial ℝ k l).eval y := by
  rw [univariateCompKernel2_eq_simplexDurrmeyerCompKernel, simplexDurrmeyerCompKernel_eq_sum]
  simp_rw [sum_eval_bernsteinPolynomial_mul_eq_sum_simplexIndex]

/-- Degree-index commutativity $K_{m, n}(x, y) = K_{n, m}(x, y)$ of the two-operator univariate
composition kernel. -/
theorem univariateCompKernel2_comm (m n : ℕ) (x y : ℝ) :
    univariateCompKernel2 m n x y = univariateCompKernel2 n m x y := by
  rw [univariateCompKernel2_eq_simplexDurrmeyerCompKernel,
    univariateCompKernel2_eq_simplexDurrmeyerCompKernel, simplexDurrmeyerCompKernel_comm]

/-- Shifted-Legendre representation of the two-operator univariate composition kernel
$K_{m, n}(x, y)$ in the Bernstein basis. -/
theorem univariateCompKernel2_eq_sum_legendre (m n : ℕ) (x y : ℝ) :
    univariateCompKernel2 m n x y =
      ∑ k ∈ Finset.range (min m n + 1),
        ((m.descFactorial k : ℝ) / ((m + k + 1).descFactorial k : ℝ)) *
          ((n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ)) *
          (2 * (k : ℝ) + 1) *
          (∑ i ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ i * (k.choose i : ℝ) * (bernsteinPolynomial ℝ k i).eval x) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * (k.choose j : ℝ) * (bernsteinPolynomial ℝ k j).eval y) := by
  let L := Polynomial.shiftedLegendreRodrigues
  let lam := Polynomial.bernsteinDurrmeyerEigenval
  have hint_inner (k : ℕ) : ∀ j ∈ Finset.range (n + 1),
      IntegrableOn (fun t : ℝ ↦ (lam m k * lam n j * (L k).eval x * (L j).eval y) *
        ((L k).eval t * (L j).eval t)) (Set.Icc (0 : ℝ) 1) volume := fun j _ ↦
    (continuous_const.mul ((L k).continuous.mul (L j).continuous)).integrableOn_Icc
  have hint_outer : ∀ k ∈ Finset.range (m + 1),
      IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        (lam m k * lam n j * (L k).eval x * (L j).eval y) *
          ((L k).eval t * (L j).eval t)) (Set.Icc (0 : ℝ) 1) volume := fun k _ ↦
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((L k).continuous.mul (L j).continuous)).integrableOn_Icc
  have hexp : ∀ t : ℝ,
      Polynomial.bernsteinDurrmeyerKernel m x t * Polynomial.bernsteinDurrmeyerKernel n t y =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          (lam m k * lam n j * (L k).eval x * (L j).eval y) *
            ((L k).eval t * (L j).eval t) := by
    intro t
    rw [Polynomial.bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues m x t,
      Polynomial.bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues n t y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [univariateCompKernel2_def]
  simp_rw [hexp]
  rw [integral_finsetSum _ hint_outer]
  have hsub :
      ∑ k ∈ Finset.range (min m n + 1),
          ∫ t in Set.Icc (0 : ℝ) 1, ∑ j ∈ Finset.range (n + 1),
            (lam m k * lam n j * (L k).eval x * (L j).eval y) *
              ((L k).eval t * (L j).eval t) =
        ∑ k ∈ Finset.range (m + 1),
          ∫ t in Set.Icc (0 : ℝ) 1, ∑ j ∈ Finset.range (n + 1),
            (lam m k * lam n j * (L k).eval x * (L j).eval y) *
              ((L k).eval t * (L j).eval t) := by
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n))) fun k hk hnot ↦ ?_
    rw [integral_finsetSum _ (hint_inner k)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hk hnot hj
    have hkj : k ≠ j := by omega
    rw [integral_const_mul, Polynomial.integral_eval_shiftedLegendreRodrigues_mul k j,
      ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, mul_zero]
  rw [← hsub]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ (hint_inner k)]
  have hkn : k ∈ Finset.range (n + 1) := by rw [Finset.mem_range] at hk ⊢; omega
  have hk_sum :
      (∑ j ∈ Finset.range (n + 1),
          ∫ t in Set.Icc (0 : ℝ) 1,
            (lam m k * lam n j * (L k).eval x * (L j).eval y) *
              ((L k).eval t * (L j).eval t)) =
        lam m k * lam n k * (L k).eval x * (L k).eval y := by
    refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_) (fun hnot ↦ (hnot hkn).elim)).trans ?_
    · rw [integral_const_mul, Polynomial.integral_eval_shiftedLegendreRodrigues_mul k j,
        ite_eq_right_iff.mpr fun h ↦ (hjk h.symm).elim, mul_zero]
    · rw [integral_const_mul, Polynomial.integral_eval_shiftedLegendreRodrigues_mul k k]
      simp
  rw [hk_sum]
  dsimp only [lam, L]
  rw [Polynomial.bernsteinDurrmeyerEigenval_apply m k,
    Polynomial.bernsteinDurrmeyerEigenval_apply n k,
    Polynomial.eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial k x,
    Polynomial.eval_shiftedLegendreRodrigues_eq_sum_bernsteinPolynomial k y]
  set sx := ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ i * (k.choose i : ℝ) * (bernsteinPolynomial ℝ k i).eval x
  set sy := ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (k.choose j : ℝ) * (bernsteinPolynomial ℝ k j).eval y
  calc _ = ((m.descFactorial k : ℝ) / ((m + k + 1).descFactorial k : ℝ)) *
        ((n.descFactorial k : ℝ) / ((n + k + 1).descFactorial k : ℝ)) *
        (Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) * sx * sy := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by positivity)]

/-- Linear-combination decomposition of the two-operator composition $M_m \circ M_n$ into
lower-degree Bernstein–Durrmeyer operators $M_0, \dots, M_{\min(m, n)}$ for $f \in L^1([0, 1])$.
-/
theorem bernsteinDurrmeyer_comp_eq_sum (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer m (Polynomial.bernsteinDurrmeyer n f) x =
      (((m + 1).factorial * (n + 1).factorial : ℝ) / ((m + n + 1).factorial : ℝ)) *
        ∑ k ∈ Finset.range (min m n + 1),
          ((m.choose k * n.choose k : ℝ) / ((k : ℝ) + 1)) *
            Polynomial.bernsteinDurrmeyer k f x := by
  have hfn : IntegrableOn (Polynomial.bernsteinDurrmeyer n f) (Set.Icc (0 : ℝ) 1) volume :=
    Polynomial.integrableOn_bernsteinDurrmeyer n hf
  rw [bernsteinDurrmeyer_eq_simplexDurrmeyerOp hfn x]
  have hinner : (fun z : EuclideanSpace ℝ (Fin 1) ↦ Polynomial.bernsteinDurrmeyer n f (z 0)) =
      simplexDurrmeyerOp 1 n (fun w ↦ f (w 0)) := by
    ext z; rw [bernsteinDurrmeyer_eq_simplexDurrmeyerOp hf (z 0), toLp_const_fin1_apply]
  rw [hinner, simplexDurrmeyerOp_comp_eq_sum (integrableOn_fullSimplex_one_comp hf)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac : ((k.factorial : ℝ) / ((k + 1).factorial : ℝ)) = 1 / ((k : ℝ) + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_mul_cancel_right₀ hk_ne, one_div]
  rw [hfac, ← bernsteinDurrmeyer_eq_simplexDurrmeyerOp hf x]
  ring

/-! ### Part 3: Three-operator composition kernel ($r = 3$) -/

/-- Integral kernel $K_{n_3, n_2, n_1}(x, y) = \int_0^1 K_{n_3, n_2}(x, t) K_{n_1}(t, y)\,
\mathrm{d}t$ of the composition $M_{n_3} \circ M_{n_2} \circ M_{n_1}$ of three univariate
Bernstein–Durrmeyer operators. -/
noncomputable def univariateCompKernel3 (n₃ n₂ n₁ : ℕ) (x y : ℝ) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1,
    univariateCompKernel2 n₃ n₂ x t * Polynomial.bernsteinDurrmeyerKernel n₁ t y

/-- Definitional formula for `univariateCompKernel3`. -/
theorem univariateCompKernel3_def (n₃ n₂ n₁ : ℕ) (x y : ℝ) :
    univariateCompKernel3 n₃ n₂ n₁ x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        univariateCompKernel2 n₃ n₂ x t *
          Polynomial.bernsteinDurrmeyerKernel n₁ t y := by rfl

/-- Integral-kernel representation
$(M_{n_3} (M_{n_2} (M_{n_1} f)))(x) =
\int_{[0, 1]} f(y) K_{n_3, n_2, n_1}(x, y)\,\mathrm{d}y$ for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comp3_apply (n₃ n₂ n₁ : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer n₃
        (Polynomial.bernsteinDurrmeyer n₂ (Polynomial.bernsteinDurrmeyer n₁ f)) x =
      ∫ y in Set.Icc (0 : ℝ) 1, f y * univariateCompKernel3 n₃ n₂ n₁ x y := by
  have hf₁ : IntegrableOn (Polynomial.bernsteinDurrmeyer n₁ f) (Set.Icc (0 : ℝ) 1) volume :=
    Polynomial.integrableOn_bernsteinDurrmeyer n₁ hf
  have hcontK : Continuous (univariateCompKernel2 n₃ n₂ x) :=
    continuous_univariateCompKernel2_right n₃ n₂ x
  let b (k : ℕ) (t : ℝ) : ℝ := (bernsteinPolynomial ℝ n₁ k).eval t
  let fy (k : ℕ) : ℝ := ∫ y in Set.Icc (0 : ℝ) 1, f y * b k y
  let kt (k : ℕ) : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, univariateCompKernel2 n₃ n₂ x t * b k t
  have hint_t : ∀ k ∈ Finset.range (n₁ + 1),
      IntegrableOn (fun t ↦ fy k * (b k t * univariateCompKernel2 n₃ n₂ x t))
        (Set.Icc (0 : ℝ) 1) volume := fun k _ ↦
    (continuous_const.mul ((bernsteinPolynomial ℝ n₁ k).continuous.mul hcontK)).integrableOn_Icc
  have hlhs :
      Polynomial.bernsteinDurrmeyer n₃
          (Polynomial.bernsteinDurrmeyer n₂ (Polynomial.bernsteinDurrmeyer n₁ f)) x =
        ((n₁ : ℝ) + 1) * ∑ k ∈ Finset.range (n₁ + 1), fy k * kt k := by
    rw [bernsteinDurrmeyer_comp_apply n₃ n₂ hf₁ x]
    simp_rw [show ∀ t : ℝ, Polynomial.bernsteinDurrmeyer n₁ f t * univariateCompKernel2 n₃ n₂ x t =
        ((n₁ : ℝ) + 1) * ∑ k ∈ Finset.range (n₁ + 1),
          fy k * (b k t * univariateCompKernel2 n₃ n₂ x t) from fun t ↦ by
      rw [← Polynomial.eval_bernsteinDurrmeyerPoly n₁ hf t, Polynomial.bernsteinDurrmeyerPoly_apply,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, mul_assoc,
        Finset.sum_mul]
      exact congrArg (((n₁ : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C]; ring)]
    rw [integral_const_mul, integral_finsetSum _ hint_t]
    refine congrArg (((n₁ : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _
  have hker3 : ∀ y : ℝ,
      univariateCompKernel3 n₃ n₂ n₁ x y =
        ((n₁ : ℝ) + 1) * ∑ k ∈ Finset.range (n₁ + 1), kt k * b k y := by
    intro y
    rw [univariateCompKernel3_def]
    have hint_k : ∀ k ∈ Finset.range (n₁ + 1),
        IntegrableOn (fun t ↦ (univariateCompKernel2 n₃ n₂ x t * b k t) * b k y)
          (Set.Icc (0 : ℝ) 1) volume := fun k _ ↦
      ((hcontK.mul (bernsteinPolynomial ℝ n₁ k).continuous).mul
        continuous_const).integrableOn_Icc
    simp_rw [show ∀ t : ℝ,
        univariateCompKernel2 n₃ n₂ x t * Polynomial.bernsteinDurrmeyerKernel n₁ t y =
          ((n₁ : ℝ) + 1) * ∑ k ∈ Finset.range (n₁ + 1),
            (univariateCompKernel2 n₃ n₂ x t * b k t) * b k y from fun t ↦ by
      rw [Polynomial.bernsteinDurrmeyerKernel_apply, mul_left_comm, Finset.mul_sum]
      exact congrArg (((n₁ : ℝ) + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)]
    rw [integral_const_mul, integral_finsetSum _ hint_k]
    exact congrArg (((n₁ : ℝ) + 1) * ·)
      (Finset.sum_congr rfl fun _ _ ↦ integral_mul_const _ _)
  have hint_y : ∀ k ∈ Finset.range (n₁ + 1),
      IntegrableOn (fun y ↦ kt k * (f y * b k y)) (Set.Icc (0 : ℝ) 1) volume := fun k _ ↦
    (hf.mul_continuousOn (bernsteinPolynomial ℝ n₁ k).continuous.continuousOn
      isCompact_Icc).const_mul _
  rw [hlhs]
  symm
  simp_rw [show ∀ y : ℝ, f y * univariateCompKernel3 n₃ n₂ n₁ x y =
      ((n₁ : ℝ) + 1) * ∑ k ∈ Finset.range (n₁ + 1), kt k * (f y * b k y) from fun y ↦ by
    rw [hker3 y, mul_left_comm, Finset.mul_sum]
    exact congrArg (((n₁ : ℝ) + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)]
  rw [integral_const_mul, integral_finsetSum _ hint_y]
  refine congrArg (((n₁ : ℝ) + 1) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [integral_const_mul, mul_comm]

/-- Interval-integral representation
$(M_{n_3} (M_{n_2} (M_{n_1} f)))(x) =
\int_0^1 f(y) K_{n_3, n_2, n_1}(x, y)\,\mathrm{d}y$ for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_comp3_eq_intervalIntegral (n₃ n₂ n₁ : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    Polynomial.bernsteinDurrmeyer n₃
        (Polynomial.bernsteinDurrmeyer n₂ (Polynomial.bernsteinDurrmeyer n₁ f)) x =
      ∫ y in (0 : ℝ)..1, f y * univariateCompKernel3 n₃ n₂ n₁ x y := by
  rw [bernsteinDurrmeyer_comp3_apply n₃ n₂ n₁ hf x, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma triple_kernel_term_nat {n₃ n₂ n₁ k j : ℕ} (hkj : k ≤ j) (hjn₃ : j ≤ n₃) :
    (n₃.choose j * (n₂.choose j * j.choose k) * j.factorial) * (n₃ + n₁ + 1).factorial =
      (n₃.factorial * n₂.choose k *
        ((n₂ - k).choose (j - k) * (n₃ + n₁ + 1).choose (n₃ - j))) *
        (j + n₁ + 1).factorial := by
  have h1 := Nat.choose_mul (n := n₂) hkj
  have h2 := Nat.choose_mul_factorial_mul_factorial hjn₃
  have h3 : (n₃ + n₁ + 1).choose (n₃ - j) * (n₃ - j).factorial * (j + n₁ + 1).factorial =
      (n₃ + n₁ + 1).factorial := by
    rw [← show (n₃ + n₁ + 1) - (n₃ - j) = j + n₁ + 1 by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  apply (Nat.mul_left_inj (Nat.factorial_pos (n₃ - j)).ne').mp
  calc ((n₃.choose j * (n₂.choose j * j.choose k) * j.factorial) *
          (n₃ + n₁ + 1).factorial) * (n₃ - j).factorial
      = (n₂.choose j * j.choose k) * (n₃.choose j * j.factorial * (n₃ - j).factorial) *
          (n₃ + n₁ + 1).factorial := by ring
    _ = (n₂.choose k * (n₂ - k).choose (j - k)) * n₃.factorial *
          ((n₃ + n₁ + 1).choose (n₃ - j) * (n₃ - j).factorial *
            (j + n₁ + 1).factorial) := by rw [h1, h2, h3]
    _ = ((n₃.factorial * n₂.choose k *
          ((n₂ - k).choose (j - k) * (n₃ + n₁ + 1).choose (n₃ - j))) *
          (j + n₁ + 1).factorial) * (n₃ - j).factorial := by ring

private lemma chu_vandermonde_triple_sum (n₃ n₂ n₁ k : ℕ) (hk : k ≤ min n₁ (min n₂ n₃)) :
    ∑ j ∈ Finset.Icc k (min n₂ n₃),
        ((n₃.choose j * n₂.choose j : ℝ) *
          ((j.factorial * (n₁ + 1).factorial : ℝ) / ((j + n₁ + 1).factorial : ℝ)) *
          (j.choose k * n₁.choose k : ℝ)) =
      (((n₁ + 1).factorial * (n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₁ + 1).factorial * (n₂ + n₁ + 1).factorial : ℝ))) *
        ((n₃.choose k * n₂.choose k * n₁.choose k : ℝ) /
          ((n₃ + n₂ + n₁ + 1).choose k : ℝ)) := by
  have hkn₂ : k ≤ n₂ := le_trans hk (le_trans (min_le_right _ _) (min_le_left _ _))
  have hkn₃ : k ≤ n₃ := le_trans hk (le_trans (min_le_right _ _) (min_le_right _ _))
  have h31_ne : ((n₃ + n₁ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h21_ne : ((n₂ + n₁ + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch_ne : ((n₃ + n₂ + n₁ + 1).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hterm : ∀ j ∈ Finset.Icc k (min n₂ n₃),
      ((n₃.choose j * n₂.choose j : ℝ) *
        ((j.factorial * (n₁ + 1).factorial : ℝ) / ((j + n₁ + 1).factorial : ℝ)) *
        (j.choose k * n₁.choose k : ℝ)) =
      (((n₁ + 1).factorial * n₃.factorial * n₂.choose k * n₁.choose k : ℝ) /
        ((n₃ + n₁ + 1).factorial : ℝ)) *
        (((n₂ - k).choose (j - k) * (n₃ + n₁ + 1).choose (n₃ - j) : ℕ) : ℝ) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hkj, hjmin⟩
    have hj1_ne : ((j + n₁ + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnat := congrArg (Nat.cast (R := ℝ))
      (triple_kernel_term_nat (n₂ := n₂) (n₁ := n₁) hkj (le_trans hjmin (min_le_right _ _)))
    push_cast at hnat ⊢
    field_simp [h31_ne, hj1_ne]
    linear_combination (n₁.choose k : ℝ) * hnat
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij :
      ∑ j ∈ Finset.Icc k (min n₂ n₃),
          ((n₂ - k).choose (j - k) * (n₃ + n₁ + 1).choose (n₃ - j)) =
        ∑ r ∈ Finset.range (min (n₂ - k) (n₃ - k) + 1),
          (n₂ - k).choose r * (n₃ + n₁ + 1).choose ((n₃ - k) - r) := by
    refine Finset.sum_bij (fun j _ ↦ j - k) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hkj, hjmin⟩
      have hjn₂ : j ≤ n₂ := le_trans hjmin (min_le_left _ _)
      have hjn₃ : j ≤ n₃ := le_trans hjmin (min_le_right _ _)
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_Icc.mp hj₁).1; have h2 := (Finset.mem_Icc.mp hj₂).1; omega
    · intro r hr
      rw [Finset.mem_range] at hr
      have hr1 : r ≤ n₂ - k := le_trans (Nat.lt_succ_iff.mp hr) (min_le_left _ _)
      have hr2 : r ≤ n₃ - k := le_trans (Nat.lt_succ_iff.mp hr) (min_le_right _ _)
      exact ⟨k + r, Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) (by omega)⟩, by omega⟩
    · intro j hj
      have hkj := (Finset.mem_Icc.mp hj).1
      rw [show n₃ - j = (n₃ - k) - (j - k) by omega]
  have hvand :
      ∑ r ∈ Finset.range (min (n₂ - k) (n₃ - k) + 1),
          (n₂ - k).choose r * (n₃ + n₁ + 1).choose ((n₃ - k) - r) =
        (n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right (n₂ - k) (n₃ - k))))
      fun r hr hnot ↦ ?_
    rw [Finset.mem_range] at hr hnot
    have hgt : n₂ - k < r := by rcases le_total (n₂ - k) (n₃ - k) with hle | hle <;> simp_all
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [show ∑ j ∈ Finset.Icc k (min n₂ n₃),
      (((n₂ - k).choose (j - k) * (n₃ + n₁ + 1).choose (n₃ - j) : ℕ) : ℝ) =
      (((n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k) : ℕ) : ℝ) from
    by exact_mod_cast hbij.trans hvand]
  have hcomb1 : (n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k) *
      (n₃ - k).factorial * (n₂ + n₁ + 1).factorial = (n₂ - k + (n₃ + n₁ + 1)).factorial := by
    rw [← show (n₂ - k + (n₃ + n₁ + 1)) - (n₃ - k) = n₂ + n₁ + 1 by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hcomb2 : (n₃ + n₂ + n₁ + 1).choose k * k.factorial *
      (n₂ - k + (n₃ + n₁ + 1)).factorial = (n₃ + n₂ + n₁ + 1).factorial := by
    rw [← show (n₃ + n₂ + n₁ + 1) - k = n₂ - k + (n₃ + n₁ + 1) by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hnat_final :
      (n₃.factorial * (n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k)) *
        ((n₂ + n₁ + 1).factorial * (n₃ + n₂ + n₁ + 1).choose k) =
      (n₃ + n₂ + n₁ + 1).factorial * n₃.choose k := by
    apply (Nat.mul_left_inj (mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n₃ - k))).ne').mp
    calc ((n₃.factorial * (n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k)) *
            ((n₂ + n₁ + 1).factorial * (n₃ + n₂ + n₁ + 1).choose k)) *
          (k.factorial * (n₃ - k).factorial)
        = n₃.factorial * ((n₃ + n₂ + n₁ + 1).choose k * k.factorial *
            ((n₂ - k + (n₃ + n₁ + 1)).choose (n₃ - k) *
              (n₃ - k).factorial * (n₂ + n₁ + 1).factorial)) := by ring
      _ = n₃.factorial * (n₃ + n₂ + n₁ + 1).factorial := by rw [hcomb1, hcomb2]
      _ = (n₃.choose k * k.factorial * (n₃ - k).factorial) *
            (n₃ + n₂ + n₁ + 1).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hkn₃]
      _ = ((n₃ + n₂ + n₁ + 1).factorial * n₃.choose k) *
            (k.factorial * (n₃ - k).factorial) := by ring
  have hreal_final := congrArg (Nat.cast (R := ℝ)) hnat_final
  push_cast at hreal_final
  field_simp [h31_ne, h21_ne, hch_ne]
  linear_combination (n₂.choose k : ℝ) * (n₁.choose k : ℝ) * hreal_final

/-- **Three-operator univariate composition kernel representation ($r = 3$).**
For all $n_1, n_2, n_3 \in \mathbb{N}$ and all $x, y \in \mathbb{R}$,
$$K_{n_3, n_2, n_1}(x, y) =
  \frac{(n_3 + 1)!(n_2 + 1)!(n_1 + 1)!(n_3 + n_2 + n_1 + 1)!}
       {(n_3 + n_2 + 1)!(n_3 + n_1 + 1)!(n_2 + n_1 + 1)!}
  \sum_{k=0}^{\min(n_1, n_2, n_3)}
    \frac{\binom{n_3}{k}\binom{n_2}{k}\binom{n_1}{k}}{\binom{n_3 + n_2 + n_1 + 1}{k}}
    \sum_{\ell=0}^k p_{k, \ell}(x) p_{k, \ell}(y).$$ -/
theorem univariateCompKernel3_eq_sum (n₃ n₂ n₁ : ℕ) (x y : ℝ) :
    univariateCompKernel3 n₃ n₂ n₁ x y =
      (((n₃ + 1).factorial * (n₂ + 1).factorial * (n₁ + 1).factorial *
          (n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial * (n₃ + n₁ + 1).factorial *
          (n₂ + n₁ + 1).factorial : ℝ))) *
        ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          ((n₃.choose k * n₂.choose k * n₁.choose k : ℝ) /
            ((n₃ + n₂ + n₁ + 1).choose k : ℝ)) *
          ∑ l ∈ Finset.range (k + 1),
            (bernsteinPolynomial ℝ k l).eval x * (bernsteinPolynomial ℝ k l).eval y := by
  let c₃₂ : ℝ := (((n₃ + 1).factorial * (n₂ + 1).factorial : ℝ) /
    ((n₃ + n₂ + 1).factorial : ℝ))
  let w (j : ℕ) : ℝ := c₃₂ * ((n₃.choose j * n₂.choose j : ℝ) * (1 / ((j : ℝ) + 1)))
  let B (k : ℕ) : ℝ := ∑ l ∈ Finset.range (k + 1),
    (bernsteinPolynomial ℝ k l).eval x * (bernsteinPolynomial ℝ k l).eval y
  let term (j k : ℕ) : ℝ :=
    (n₃.choose j * n₂.choose j : ℝ) *
      ((j.factorial * (n₁ + 1).factorial : ℝ) / ((j + n₁ + 1).factorial : ℝ)) *
      (j.choose k * n₁.choose k : ℝ)
  have hexp : ∀ t : ℝ,
      univariateCompKernel2 n₃ n₂ x t * Polynomial.bernsteinDurrmeyerKernel n₁ t y =
        ∑ j ∈ Finset.range (min n₂ n₃ + 1),
          w j * (Polynomial.bernsteinDurrmeyerKernel j x t *
            Polynomial.bernsteinDurrmeyerKernel n₁ t y) := by
    intro t
    rw [univariateCompKernel2_eq_sum, Nat.min_comm n₃ n₂, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Polynomial.bernsteinDurrmeyerKernel_apply j x t]
    dsimp only [w, c₃₂]
    field_simp [hj1_ne]
  have hint : ∀ j ∈ Finset.range (min n₂ n₃ + 1),
      IntegrableOn
        (fun t ↦ w j * (Polynomial.bernsteinDurrmeyerKernel j x t *
          Polynomial.bernsteinDurrmeyerKernel n₁ t y))
        (Set.Icc (0 : ℝ) 1) volume := fun j _ ↦
    (continuous_const.mul ((Polynomial.continuous_bernsteinDurrmeyerKernel_right j x).mul
      (Polynomial.continuous_bernsteinDurrmeyerKernel_left n₁ y))).integrableOn_Icc
  rw [univariateCompKernel3_def]
  simp_rw [hexp]
  rw [integral_finsetSum _ hint, show (∑ j ∈ Finset.range (min n₂ n₃ + 1),
      ∫ t in Set.Icc (0 : ℝ) 1, w j * (Polynomial.bernsteinDurrmeyerKernel j x t *
        Polynomial.bernsteinDurrmeyerKernel n₁ t y)) =
      ∑ j ∈ Finset.range (min n₂ n₃ + 1),
        ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
          if k ≤ j then (c₃₂ * term j k) * B k else 0 from
    Finset.sum_congr rfl fun j hj ↦ by
      have hjmin : j ≤ min n₂ n₃ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn₂ : j ≤ n₂ := le_trans hjmin (min_le_left _ _)
      have hjn₃ : j ≤ n₃ := le_trans hjmin (min_le_right _ _)
      rw [integral_const_mul, ← univariateCompKernel2_def, univariateCompKernel2_eq_sum]
      have hcoeff :
          w j * (((j + 1).factorial * (n₁ + 1).factorial : ℝ) / ((j + n₁ + 1).factorial : ℝ)) =
          c₃₂ * ((n₃.choose j * n₂.choose j : ℝ) *
            ((j.factorial * (n₁ + 1).factorial : ℝ) / ((j + n₁ + 1).factorial : ℝ))) := by
        have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
        dsimp only [w]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hj1_ne]
      rw [← mul_assoc, hcoeff, Finset.mul_sum]
      have hset : Finset.range (min j n₁ + 1) =
          (Finset.range (min n₁ (min n₂ n₃) + 1)).filter (fun k ↦ k ≤ j) := by
        ext k; simp only [Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff, le_min_iff]; omega
      rw [hset, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [term, B]; split_ifs <;> ring]
  rw [Finset.sum_comm, show (∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
      ∑ j ∈ Finset.range (min n₂ n₃ + 1), if k ≤ j then (c₃₂ * term j k) * B k else 0) =
      ∑ k ∈ Finset.range (min n₁ (min n₂ n₃) + 1),
        (c₃₂ * ∑ j ∈ Finset.Icc k (min n₂ n₃), term j k) * B k from
    Finset.sum_congr rfl fun k _ ↦ by
      have hfilter : (Finset.range (min n₂ n₃ + 1)).filter (fun j ↦ k ≤ j) =
          Finset.Icc k (min n₂ n₃) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        rcases le_total n₂ n₃ with h23 | h32 <;> simp_all <;> omega
      rw [← Finset.sum_filter, hfilter, mul_assoc c₃₂, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkmin : k ≤ min n₁ (min n₂ n₃) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [term, B]
  rw [chu_vandermonde_triple_sum n₃ n₂ n₁ k hkmin]
  dsimp only [c₃₂]
  ring

end Papers.arxiv_2512_17297
