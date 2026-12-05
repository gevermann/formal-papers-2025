module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Raşa, "Kernels for composition of positive linear operators",
   arXiv:2506.23579 (v1), https://arxiv.org/abs/2506.23579v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23579.BernsteinComposition
public import Papers.arxiv_2506_23579.EigenstructureIterates
public import Papers.arxiv_2506_23579.SzaszMirakjanComposition

/-!
# Cross-Section Coefficient Identities, General-$r$ Iterated Integrals, and Non-Vacuity
(`arXiv:2506.23579v1`)

Connects the explicit two- and three-operator Bernstein–Durrmeyer composition theorems of Section 2
(`BernsteinComposition`) with the general $r$-operator linear-system coefficients of Section 3
(`EigenstructureIterates`, Remark 6), establishes the repaired general-$r$ unscaled iterated
integral identity for the first display of Remark 2, and verifies joint hypothesis non-vacuity on
non-degenerate intended-domain objects across Sections 2–4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_23579.bernsteinUnscaledIterIntegral`,
  `Papers.arxiv_2506_23579.bernsteinCompKernelTuple_eq_prod_mul_unscaledIterIntegral`:
  general-$r$ (`r = d + 1`) repaired $(r - 1)$-fold iterated integral formula for Remark 2.
* `Papers.arxiv_2506_23579.eq_bernsteinCompCoeffsList_of_kernel_eq`,
  `Papers.arxiv_2506_23579.bernsteinCompCoeffsList_two`,
  `Papers.arxiv_2506_23579.bernsteinCompCoeffsList_three`:
  concise closed forms for the unique solution $c_k$ of Theorem 4 when $r = 2, 3$
  (Remark 6, lines 534–538).
* `Papers.arxiv_2506_23579.bernstein_three_comp_quad_nonvacuous`,
  `Papers.arxiv_2506_23579.szasz_comp_exp_nonvacuous`:
  intended-domain joint non-vacuity checks on non-constant functions and positive growth rates.

## Source correspondence

* `AAHR-Kernel-representations-arXiv.tex`:
  Remark 2 (lines 316–324), Section 3 opening & Remark 6 (lines 456–463, 534–538), and Section 4
  Theorem 9 (`\label{Thm8}`, lines 626–633).

## Formalization Notes

* First display of Remark 2 (lines 319–323 of `arXiv:2506.23579v1`): omits the normalizing factor
  $\prod_{i=1}^r (n_i + 1)$; repaired for all $r = d + 1 \ge 1$ in
  `bernsteinCompKernelTuple_eq_prod_mul_unscaledIterIntegral` (with $r = 2$ counterexample in
  `unscaled_iterated_integral_two_one_one_ne_bernsteinCompKernel`). See
  `README.md#formalization-notes`.
-/

public section
noncomputable section

open MeasureTheory Polynomial Set
open scoped Topology ENNReal

namespace Papers.arxiv_2506_23579

/-! ### 1. General-$r$ Repaired Iterated Integral for Remark 2 (Lines 319–323) -/

/-- Unscaled $d$-fold iterated integral over $[0, 1]^d$ of the Bernstein-basis product
$\prod_{i=1}^{d+1} \sum_{k_i=0}^{n_i} p_{n_i, k_i}(t_{i+1}) p_{n_i, k_i}(t_i)$ without the kernel
normalization factors $n_i + 1$. -/
def bernsteinUnscaledIterIntegral : ∀ d : ℕ, (Fin (d + 1) → ℕ) → ℝ → ℝ → ℝ
  | 0, ns, x, y =>
      ∑ k ∈ Finset.range (ns 0 + 1),
        (bernsteinPolynomial ℝ (ns 0) k).eval x * (bernsteinPolynomial ℝ (ns 0) k).eval y
  | d + 1, ns, x, y =>
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinUnscaledIterIntegral d (Fin.init ns) t y *
          ∑ k ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
            (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval x *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval t

@[simp, grind =]
theorem bernsteinUnscaledIterIntegral_zero (ns : Fin 1 → ℕ) (x y : ℝ) :
    bernsteinUnscaledIterIntegral 0 ns x y =
      ∑ k ∈ Finset.range (ns 0 + 1),
        (bernsteinPolynomial ℝ (ns 0) k).eval x *
          (bernsteinPolynomial ℝ (ns 0) k).eval y := by rfl

@[simp, grind =]
theorem bernsteinUnscaledIterIntegral_succ (d : ℕ) (ns : Fin (d + 2) → ℕ) (x y : ℝ) :
    bernsteinUnscaledIterIntegral (d + 1) ns x y =
      ∫ t in Set.Icc (0 : ℝ) 1,
        bernsteinUnscaledIterIntegral d (Fin.init ns) t y *
          ∑ k ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
            (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval x *
              (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval t := by rfl

/-- For every degree tuple `ns : Fin (d + 1) → ℕ` and all $x, y \in \mathbb{R}$, the composed
Bernstein–Durrmeyer kernel `bernsteinCompKernelTuple ns x y` equals the product
$\prod_{i=0}^d (n_i + 1)$ times `bernsteinUnscaledIterIntegral d ns x y`. -/
theorem bernsteinCompKernelTuple_eq_prod_mul_unscaledIterIntegral
    (d : ℕ) (ns : Fin (d + 1) → ℕ) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y =
      (∏ i : Fin (d + 1), ((ns i : ℝ) + 1)) *
        bernsteinUnscaledIterIntegral d ns x y := by
  induction d generalizing x y with
  | zero =>
    have hlist : bernsteinCompList ns = [ns 0] := by simp [bernsteinCompList_def]
    rw [bernsteinCompKernelTuple_apply, hlist, bernsteinCompKernel_singleton,
      bernsteinDurrmeyerKernel_apply, Fin.prod_univ_one, bernsteinUnscaledIterIntegral_zero]
  | succ d ih =>
    have hlist : bernsteinCompList ns =
        ns (Fin.last (d + 1)) :: bernsteinCompList (Fin.init ns) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      cases i with
      | zero =>
        simp only [bernsteinCompList_def, List.getElem_ofFn, List.getElem_cons_zero]
        exact congrArg ns (Fin.ext (by simp [Fin.rev]))
      | succ j =>
        simp only [bernsteinCompList_def, List.getElem_ofFn, List.getElem_cons_succ, Fin.init]
        exact congrArg ns (Fin.ext (by simp [Fin.rev]))
    rw [bernsteinCompKernelTuple_apply, hlist,
      bernsteinCompKernel_cons_of_ne_nil _ (bernsteinCompList_ne_nil (by omega) _),
      Fin.prod_univ_castSucc, bernsteinUnscaledIterIntegral_succ]
    have hfun :
        (fun t : ℝ ↦
            bernsteinCompKernel (bernsteinCompList (Fin.init ns)) t y *
              bernsteinDurrmeyerKernel (ns (Fin.last (d + 1))) x t) =
          fun t : ℝ ↦
            ((∏ i : Fin (d + 1), ((ns i.castSucc : ℝ) + 1)) *
              ((ns (Fin.last (d + 1)) : ℝ) + 1)) *
              (bernsteinUnscaledIterIntegral d (Fin.init ns) t y *
                ∑ k ∈ Finset.range (ns (Fin.last (d + 1)) + 1),
                  (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval x *
                    (bernsteinPolynomial ℝ (ns (Fin.last (d + 1))) k).eval t) := by
      ext t
      have hih := ih (Fin.init ns) t y
      rw [bernsteinCompKernelTuple_apply] at hih
      rw [hih, bernsteinDurrmeyerKernel_apply]
      have hcast :
          (∏ i : Fin (d + 1), ((Fin.init ns i : ℝ) + 1)) =
            ∏ i : Fin (d + 1), ((ns i.castSucc : ℝ) + 1) := rfl
      rw [hcast]
      ring
    rw [hfun, integral_const_mul]

/-! ### 2. Concise Closed Forms of Theorem 4's $c_k$ for $r = 2, 3$ (Remark 6, Lines 534–538) -/

/-- Kernel-uniqueness bridge: if a coefficient vector `c : Fin (n + 1) → ℝ` expands
`bernsteinCompKernel l x y` as $\sum_{k=0}^n c_k K_k(x, y)$ for all $x, y \in \mathbb{R}$
(`l ≠ []`), then `c = bernsteinCompCoeffsList l n`. -/
theorem eq_bernsteinCompCoeffsList_of_kernel_eq {l : List ℕ} (hl : l ≠ []) {n : ℕ}
    (c : Fin (n + 1) → ℝ)
    (hK : ∀ x y : ℝ, bernsteinCompKernel l x y =
      ∑ k : Fin (n + 1), c k * bernsteinDurrmeyerKernel (k : ℕ) x y) :
    c = bernsteinCompCoeffsList l n := by
  refine eq_bernsteinCompCoeffsList ?_
  rw [isCompCoeffSolutionList_iff]
  intro j
  have hex : ∃ x : ℝ, (shiftedLegendreRodrigues (j : ℕ)).eval x ≠ 0 := by
    by_contra! hall
    exact shiftedLegendreRodrigues_ne_zero (j : ℕ)
      (Polynomial.funext fun x ↦ by simp [hall x])
  obtain ⟨x, hx⟩ := hex
  have hQ_int : IntegrableOn (shiftedLegendreRodrigues (j : ℕ)).eval (Set.Icc (0 : ℝ) 1) volume :=
    (shiftedLegendreRodrigues (j : ℕ)).continuous.integrableOn_Icc
  have hlhs :
      ∀ (m_list : List ℕ) (z : ℝ),
        bernsteinCompOp m_list (shiftedLegendreRodrigues (j : ℕ)).eval z =
          (m_list.map fun m ↦ bernsteinDurrmeyerEigenval m (j : ℕ)).prod *
            (shiftedLegendreRodrigues (j : ℕ)).eval z := by
    intro m_list
    induction m_list with
    | nil => intro z; simp
    | cons m rest ih =>
      intro z
      rw [bernsteinCompOp_cons]
      have hfun : bernsteinCompOp rest (shiftedLegendreRodrigues (j : ℕ)).eval =
          (rest.map fun r ↦ bernsteinDurrmeyerEigenval r (j : ℕ)).prod •
            (shiftedLegendreRodrigues (j : ℕ)).eval := by
        ext t; exact ih t
      rw [hfun, bernsteinDurrmeyer_smul, bernsteinDurrmeyer_shiftedLegendreRodrigues]
      simp only [List.map_cons, List.prod_cons]
      ring
  have hrhs :
      bernsteinCompOp l (shiftedLegendreRodrigues (j : ℕ)).eval x =
        (∑ k : Fin (n + 1), bernsteinDurrmeyerEigenval (k : ℕ) (j : ℕ) * c k) *
          (shiftedLegendreRodrigues (j : ℕ)).eval x := by
    rw [bernsteinCompOp_eq_integral hl hQ_int x]
    have hfun :
        (fun y : ℝ ↦ (shiftedLegendreRodrigues (j : ℕ)).eval y * bernsteinCompKernel l x y) =
          fun y : ℝ ↦
            ∑ k : Fin (n + 1),
              c k * ((shiftedLegendreRodrigues (j : ℕ)).eval y *
                bernsteinDurrmeyerKernel (k : ℕ) x y) := by
      ext y
      rw [hK x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun, integral_finsetSum _ fun k _ ↦
      ((by fun_prop : Continuous fun y : ℝ ↦ _)).integrableOn_Icc]
    simp_rw [integral_const_mul, ← bernsteinDurrmeyer_apply,
      bernsteinDurrmeyer_shiftedLegendreRodrigues]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have heq := mul_right_cancel₀ hx (hrhs.symm.trans (hlhs l x))
  simpa only [bernsteinDurrmeyerEigenval_apply] using heq

/-- Explicit factorial-binomial closed form of the unique linear-system coefficient
`bernsteinCompCoeffsList [m, n] (min m n) k` for two composed Bernstein–Durrmeyer operators
$M_m \circ M_n$. -/
theorem bernsteinCompCoeffsList_two (m n : ℕ) (k : Fin (min m n + 1)) :
    bernsteinCompCoeffsList [m, n] (min m n) k =
      (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) /
          (((m + n + 1).factorial : ℝ) * (((k : ℕ) : ℝ) + 1))) *
        (m.choose (k : ℕ) : ℝ) * (n.choose (k : ℕ) : ℝ) := by
  let c : Fin (min m n + 1) → ℝ := fun i ↦
    (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) /
        (((m + n + 1).factorial : ℝ) * (((i : ℕ) : ℝ) + 1))) *
      (m.choose (i : ℕ) : ℝ) * (n.choose (i : ℕ) : ℝ)
  suffices hc : c = bernsteinCompCoeffsList [m, n] (min m n) by
    exact (congrFun hc k).symm
  refine eq_bernsteinCompCoeffsList_of_kernel_eq (by simp) c fun x y ↦ ?_
  rw [bernsteinCompKernel_two_eq m n x y, Fin.sum_univ_eq_sum_range
    (fun i ↦ (((m + 1).factorial : ℝ) * ((n + 1).factorial : ℝ) /
        (((m + n + 1).factorial : ℝ) * ((i : ℝ) + 1))) *
      (m.choose i : ℝ) * (n.choose i : ℝ) * bernsteinDurrmeyerKernel i x y) (min m n + 1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_pos : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [bernsteinDurrmeyerKernel_apply]
  field_simp [hi_pos]

/-- Explicit factorial-binomial closed form of the unique linear-system coefficient
`bernsteinCompCoeffsList [n₃, n₂, n₁] (min n₁ (min n₂ n₃)) k` for three composed
Bernstein–Durrmeyer operators $M_{n_3} \circ M_{n_2} \circ M_{n_1}$. -/
theorem bernsteinCompCoeffsList_three (n₃ n₂ n₁ : ℕ) (k : Fin (min n₁ (min n₂ n₃) + 1)) :
    bernsteinCompCoeffsList [n₃, n₂, n₁] (min n₁ (min n₂ n₃)) k =
      (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
        ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
        (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
          ((n₂ + n₁ + 1).factorial : ℝ) * (((k : ℕ) : ℝ) + 1))) *
        ((n₃.choose (k : ℕ) : ℝ) * (n₂.choose (k : ℕ) : ℝ) * (n₁.choose (k : ℕ) : ℝ) /
          ((n₃ + n₂ + n₁ + 1).choose (k : ℕ) : ℝ)) := by
  let c : Fin (min n₁ (min n₂ n₃) + 1) → ℝ := fun i ↦
    (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
      ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
      (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
        ((n₂ + n₁ + 1).factorial : ℝ) * (((i : ℕ) : ℝ) + 1))) *
      ((n₃.choose (i : ℕ) : ℝ) * (n₂.choose (i : ℕ) : ℝ) * (n₁.choose (i : ℕ) : ℝ) /
        ((n₃ + n₂ + n₁ + 1).choose (i : ℕ) : ℝ))
  suffices hc : c = bernsteinCompCoeffsList [n₃, n₂, n₁] (min n₁ (min n₂ n₃)) by
    exact (congrFun hc k).symm
  refine eq_bernsteinCompCoeffsList_of_kernel_eq (by simp) c fun x y ↦ ?_
  rw [bernsteinCompKernel_three_eq n₃ n₂ n₁ x y, Fin.sum_univ_eq_sum_range
    (fun i ↦ (((n₃ + 1).factorial : ℝ) * ((n₂ + 1).factorial : ℝ) * ((n₁ + 1).factorial : ℝ) *
      ((n₃ + n₂ + n₁ + 1).factorial : ℝ) /
      (((n₃ + n₂ + 1).factorial : ℝ) * ((n₃ + n₁ + 1).factorial : ℝ) *
        ((n₂ + n₁ + 1).factorial : ℝ) * ((i : ℝ) + 1))) *
      ((n₃.choose i : ℝ) * (n₂.choose i : ℝ) * (n₁.choose i : ℝ) /
        ((n₃ + n₂ + n₁ + 1).choose i : ℝ)) * bernsteinDurrmeyerKernel i x y)
    (min n₁ (min n₂ n₃) + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_pos : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [bernsteinDurrmeyerKernel_apply]
  field_simp [hi_pos]

/-! ### 3. Intended-Domain Joint Non-Vacuity Checks (Sections 2–4) -/

/-- Joint non-vacuity check on the non-constant function $f(y) = y^2 \in L^1([0, 1])$ and three
distinct positive degrees $(n_1, n_2, n_3) = (1, 2, 3)$, confirming simultaneously non-constant
action of $M_3 \circ M_2 \circ M_1$ and agreement between the integral-kernel and linear-system
representations. -/
theorem bernstein_three_comp_quad_nonvacuous :
    IntegrableOn (fun y : ℝ ↦ y ^ 2) (Set.Icc (0 : ℝ) 1) volume ∧
      bernsteinCompOp [3, 2, 1] (fun y : ℝ ↦ y ^ 2) 0 ≠
        bernsteinCompOp [3, 2, 1] (fun y : ℝ ↦ y ^ 2) 1 ∧
      ∀ x : ℝ,
        bernsteinCompOp [3, 2, 1] (fun y : ℝ ↦ y ^ 2) x =
          ∑ k : Fin 2, bernsteinCompCoeffsList [3, 2, 1] 1 k *
            bernsteinDurrmeyer (k : ℕ) (fun y : ℝ ↦ y ^ 2) x := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_pow 2).integrableOn_Icc
  refine ⟨hint, ?_, fun x ↦ ?_⟩
  · have hQ1_ne : (shiftedLegendreRodrigues 1).eval 0 ≠ (shiftedLegendreRodrigues 1).eval 1 := by
      rw [eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal,
        eval_shiftedLegendreRodrigues_eq_neg_one_pow_mul_shiftedLegendreOrthonormal,
        shiftedLegendreOrthonormal_eval_zero, shiftedLegendreOrthonormal_one]
      intro heq
      have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
      norm_num at heq
      linarith
    have hcoeff1 : ∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues 1).eval y * y ^ 2 ≠ 0 := by
      have hQ1 : ∀ y : ℝ, (shiftedLegendreRodrigues 1).eval y = Real.sqrt 3 * (1 - 2 * y) := by
        intro y
        rw [shiftedLegendreRodrigues_one]
        simp only [eval_mul, eval_C, eval_sub, eval_one, eval_ofNat, eval_X]
      have hcalc : ∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues 1).eval y * y ^ 2 =
          Real.sqrt 3 * ∫ y in (0 : ℝ)..1, (y ^ 2 - 2 * y ^ 3) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [hQ1 y]; ring
      rw [hcalc]
      have hpoly : ∫ y in (0 : ℝ)..1, (y ^ 2 - 2 * y ^ 3) = -1 / 6 := by
        rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1)
          (((continuous_pow 3).const_mul 2).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, integral_pow, integral_pow]
        norm_num
      rw [hpoly]
      have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
      intro h0
      nlinarith
    have hexp (x : ℝ) : bernsteinCompOp [3, 2, 1] (fun y : ℝ ↦ y ^ 2) x =
        (∫ y in Set.Icc (0 : ℝ) 1, y ^ 2) +
          (bernsteinDurrmeyerEigenval 3 1 * bernsteinDurrmeyerEigenval 2 1 *
            bernsteinDurrmeyerEigenval 1 1) *
            (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues 1).eval y * y ^ 2) *
            (shiftedLegendreRodrigues 1).eval x := by
      rw [bernsteinCompOp_eq_integral (by simp) hint x]
      have hmin : bernsteinMinDeg [3, 2, 1] = 1 := by simp
      have hK (y : ℝ) : bernsteinCompKernel [3, 2, 1] x y =
          1 + (bernsteinDurrmeyerEigenval 3 1 * bernsteinDurrmeyerEigenval 2 1 *
            bernsteinDurrmeyerEigenval 1 1) *
            (shiftedLegendreRodrigues 1).eval x * (shiftedLegendreRodrigues 1).eval y := by
        rw [bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues (by simp) x y, hmin,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          bernsteinDurrmeyerEigenval_zero_right, shiftedLegendreRodrigues_zero, eval_one]
        ring
      have hf : (fun y : ℝ ↦ y ^ 2 * bernsteinCompKernel [3, 2, 1] x y) =
          fun y : ℝ ↦ y ^ 2 + ((bernsteinDurrmeyerEigenval 3 1 * bernsteinDurrmeyerEigenval 2 1 *
            bernsteinDurrmeyerEigenval 1 1) * (shiftedLegendreRodrigues 1).eval x) *
            ((shiftedLegendreRodrigues 1).eval y * y ^ 2) := by
        ext y; rw [hK y]; ring
      rw [hf, integral_add hint ((by fun_prop : Continuous fun y : ℝ ↦ _).integrableOn_Icc),
        integral_const_mul]
      ring
    rw [hexp 0, hexp 1]
    have heig : 0 < bernsteinDurrmeyerEigenval 3 1 * bernsteinDurrmeyerEigenval 2 1 *
        bernsteinDurrmeyerEigenval 1 1 :=
      mul_pos (mul_pos (bernsteinDurrmeyerEigenval_pos_of_le (by omega))
        (bernsteinDurrmeyerEigenval_pos_of_le (by omega)))
        (bernsteinDurrmeyerEigenval_pos_of_le (by omega))
    intro heq
    have hmul : (bernsteinDurrmeyerEigenval 3 1 * bernsteinDurrmeyerEigenval 2 1 *
        bernsteinDurrmeyerEigenval 1 1) *
        (∫ y in Set.Icc (0 : ℝ) 1, (shiftedLegendreRodrigues 1).eval y * y ^ 2) *
        ((shiftedLegendreRodrigues 1).eval 0 - (shiftedLegendreRodrigues 1).eval 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact heig.ne' h1
      · exact hcoeff1 h2
    · exact hQ1_ne (sub_eq_zero.mp h3)
  · have hmin : bernsteinMinDeg [3, 2, 1] ≤ 1 := by simp
    exact bernsteinCompOp_eq_sum_bernsteinDurrmeyer (by simp) hmin
      (bernsteinCompCoeffsList_spec [3, 2, 1] 1) hint x

/-- Joint non-vacuity check on the strictly positive exponential growth rate $\alpha = 1$,
$f(y) = e^y \in W_1$, and $m = n = 4 > 0$ ($\alpha = 1 < \frac{4 \cdot 4}{4 + 4} = 2$), evaluating
$(S_4(S_4 f))(x) = (S_2 f)(x) = 2 e^{2 x}$ explicitly. -/
theorem szasz_comp_exp_nonvacuous :
    (fun y : ℝ ↦ Real.exp y) ∈ expGrowthSubmodule 1 ∧
      (1 : ℝ) < (4 : ℝ) * 4 / (4 + 4) ∧
      ∀ x : ℝ,
        szaszDurrmeyer 4 (szaszDurrmeyer 4 (fun y : ℝ ↦ Real.exp y)) x = 2 * Real.exp (2 * x) := by
  have hmem : (fun y : ℝ ↦ Real.exp y) ∈ expGrowthSubmodule 1 := by
    simpa only [one_mul] using exp_mem_expGrowthSubmodule (1 : ℝ)
  have hlt : (1 : ℝ) < (4 : ℝ) * 4 / (4 + 4) := by norm_num
  refine ⟨hmem, hlt, fun x ↦ ?_⟩
  rw [szaszDurrmeyer_comp_eq (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 4) hlt hmem x,
    show (4 : ℝ) * 4 / (4 + 4) = 2 by norm_num, szaszDurrmeyer_apply]
  have heq : (fun y : ℝ ↦ Real.exp y * szaszDurrmeyerKernel 2 x y) =
      fun y : ℝ ↦ Real.exp (1 * y) * szaszDurrmeyerKernel 2 x y := by
    ext y; simp
  rw [heq, integral_exp_mul_szaszDurrmeyerKernel (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) x]
  norm_num

end Papers.arxiv_2506_23579
