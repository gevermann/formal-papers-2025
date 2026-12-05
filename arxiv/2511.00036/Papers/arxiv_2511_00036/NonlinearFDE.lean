module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Bongiornoa, Alireza Khalili
   Golmankhanehb, "Exact Solutions for Classes of Nonlinear Differential Equations on Fractal
   Supports", arXiv:2511.00036 (v1), https://arxiv.org/abs/2511.00036. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00036.Calculus
public import Papers.arxiv_2511_00036.CantorSupport

/-!
# Nonlinear Fractal Differential Equations of the Form $D_F^\alpha y(t) = g(\phi(y, t))$

Formalization of Section 3 of `arXiv:2511.00036v1`, establishing change-of-variable
reductions for homogeneous ratio nonlinearities $\phi(y, t) = y(t) / S_F^\alpha(t)$ and affine
linear-combination nonlinearities $\phi(y, t) = a_0 S_F^\alpha(t) + b_0 y(t)$, together with the
exact logarithmic and tangent solutions in Examples 3.1 and 3.2 and their instantiations on the
ternary Cantor set $C \subset [0, 1]$ at $\alpha = \log 2 / \log 3$.

## Main declarations

- `Papers.arxiv_2511_00036.homog_ratio_reduction_of_subst`,
  `Papers.arxiv_2511_00036.homog_ratio_reduction_to_quotient`: Subsection 3.1 bidirectional
  reductions between $D_F^\alpha y(t) = g(y(t) / S_F^\alpha(t))$ and
  $S_F^\alpha(t) D_F^\alpha z(t) + \chi_F(t) z(t) = g(z(t))$ under $y(t) = S_F^\alpha(t) z(t)$.
- `Papers.arxiv_2511_00036.example3_1_sol`, `Papers.arxiv_2511_00036.example3_1_reduced_eq`,
  `Papers.arxiv_2511_00036.example3_1_sol_eq`, `Papers.arxiv_2511_00036.example3_1_cantorSet`:
  Example 3.1, verifying
  $y(t) = S_F^\alpha(t) \ln(c' S_F^\alpha(t))$ solves $D_F^\alpha y(t) = 1 + y(t) / S_F^\alpha(t)$
  and instantiating on `cantorSet`.
- `Papers.arxiv_2511_00036.linear_comb_reduction`: Subsection 3.2 reduction of
  $D_F^\alpha y(t) = g(a_0 S_F^\alpha(t) + b_0 y(t))$ via $z(t) = a_0 S_F^\alpha(t) + b_0 y(t)$ to
  $D_F^\alpha z(t) = a_0 \chi_F(t) + b_0 g(z(t))$.
- `Papers.arxiv_2511_00036.example3_2_sol`, `Papers.arxiv_2511_00036.example3_2_reduced_eq`,
  `Papers.arxiv_2511_00036.example3_2_sol_eq`, `Papers.arxiv_2511_00036.example3_2_cantorSet`:
  Example 3.2, verifying
  $y(t) = \tan(S_F^\alpha(t) + c) - S_F^\alpha(t)$ solves
  $D_F^\alpha y(t) = (S_F^\alpha(t) + y(t))^2$ and instantiating on `cantorSet`.

## Source correspondence

Corresponds to Section 3 of `arXiv:2511.00036v1`:
- Subsection 3.1: `homog_ratio_reduction_of_subst`,
  `homog_ratio_reduction_to_quotient`.
- Example 3.1: `example3_1_sol`,
  `example3_1_reduced_eq`, `example3_1_sol_eq`, `example3_1_cantorSet`.
- Subsection 3.2: `linear_comb_reduction`.
- Example 3.2: `example3_2_sol`,
  `example3_2_reduced_eq`, `example3_2_sol_eq`, `example3_2_cantorSet`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_00036

/-! ### Predicate-level differentiation and continuity helpers -/

/-- Predicate form of $D_F^\alpha S_F^\alpha(t) = \chi_F(t)$ at every point `t : ℝ`. -/
theorem hasFractalDerivAt_staircase (F : Set ℝ) (α p a b t : ℝ) :
    HasFractalDerivAt F α p a b (staircase F α p) t (charFun F a b t) := by
  by_cases ht : t ∈ F ∩ Icc a b
  · rw [charFun_of_mem ht]
    exact (hasFractalDerivAt_of_mem ht).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) t)
  · rw [charFun_of_notMem ht]
    exact (hasFractalDerivAt_of_notMem ht).mpr rfl

/-- Predicate-level chain rule for $g(k S_F^\alpha(t) + c)$. -/
theorem hasFractalDerivAt_comp_affine_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {g : ℝ → ℝ} {k c t dg : ℝ}
    (hg : HasDerivAt g dg (k * staircase F α p t + c)) :
    HasFractalDerivAt F α p a b (fun y ↦ g (k * staircase F α p y + c)) t
      (dg * k * charFun F a b t) := by
  have haff : HasDerivAt (fun x ↦ k * x + c) k (staircase F α p t) := by
    simpa using ((hasDerivAt_id (staircase F α p t)).const_mul k).add_const c
  exact hasFractalDerivAt_comp_staircase hF hp (hg.comp (staircase F α p t) haff)

/-- Composition of an $F$-continuous function at `t` with a classically continuous outer function
at `f t` is $F$-continuous at `t`. -/
theorem IsFContinuousAtOn.comp_continuousAt {F : Set ℝ} {a b : ℝ} {g f : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousAt g (f t)) (hf : IsFContinuousAtOn F a b f t) :
    IsFContinuousAtOn F a b (fun y ↦ g (f y)) t :=
  isFContinuousAtOn_iff_tendsto.mpr (hg.tendsto.comp (isFContinuousAtOn_iff_tendsto.mp hf))

/-! ### Subsection 3.1: Homogeneous ratio $\phi(y, t) = y(t) / S_F^\alpha(t)$ -/

/-- Subsection 3.1, forward substitution: under $y(t) = S_F^\alpha(t) z(t)$ with
$z$ $F^\alpha$-derivable on $[a, b]$, we have
$D_F^\alpha y(t) = z(t)\chi_F(t) + S_F^\alpha(t) D_F^\alpha z(t)$ for all $t \in [a, b]$, and on
$\{t \in F \cap [a, b] \mid S_F^\alpha(t) \neq 0\}$, $D_F^\alpha y(t) = g(y(t)/S_F^\alpha(t))$
holds if and only if $S_F^\alpha(t) D_F^\alpha z(t) + \chi_F(t) z(t) = g(z(t))$. -/
theorem homog_ratio_reduction_of_subst {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {y z g : ℝ → ℝ}
    (hy : y = fun t ↦ staircase F α p t * z t)
    (hz_deriv : IsFractalDerivableOn F α p a b z) :
    (∀ t ∈ Icc a b,
        fractalDeriv F α p a b y t =
          z t * charFun F a b t + staircase F α p t * fractalDeriv F α p a b z t) ∧
      (∀ t ∈ F ∩ Icc a b, staircase F α p t ≠ 0 →
        (fractalDeriv F α p a b y t = g (y t / staircase F α p t) ↔
          staircase F α p t * fractalDeriv F α p a b z t + charFun F a b t * z t = g (z t))) := by
  have hderiv : ∀ t ∈ Icc a b,
      fractalDeriv F α p a b y t =
        z t * charFun F a b t + staircase F α p t * fractalDeriv F α p a b z t := by
    intro t ht
    by_cases htF : t ∈ F ∩ Icc a b
    · obtain ⟨dz, hdz⟩ := (isFractalDerivableOn_def F α p a b z).mp hz_deriv t ht
      rw [hy, fractalDeriv_mul hF hp (hasFractalDerivAt_staircase F α p a b t) hdz,
        fractalDeriv_staircase_eq_charFun hF hp t, add_comm]
    · simp [hy, fractalDeriv_of_notMem _ htF, charFun_of_notMem htF]
  refine ⟨hderiv, fun t ht hS ↦ ?_⟩
  have hyt : y t / staircase F α p t = z t := by
    rw [hy]
    exact mul_div_cancel_left₀ (z t) hS
  rw [hderiv t ht.2, hyt]
  have hcomm :
      z t * charFun F a b t + staircase F α p t * fractalDeriv F α p a b z t =
        staircase F α p t * fractalDeriv F α p a b z t + charFun F a b t * z t := by
    ring
  rw [hcomm]

/-- Subsection 3.1, converse quotient reduction: if $y$ is $F^\alpha$-derivable on $[a, b]$ and
$z(t) = y(t) / S_F^\alpha(t)$, then at every $t \in F \cap [a, b]$ with $S_F^\alpha(t) \neq 0$,
$D_F^\alpha z(t)$ is given by the fractal quotient rule, $D_F^\alpha y(t) = g(y(t)/S_F^\alpha(t))$
holds if and only if $S_F^\alpha(t) D_F^\alpha z(t) + \chi_F(t) z(t) = g(z(t))$, and $z$ is
$F$-continuous at $t$. -/
theorem homog_ratio_reduction_to_quotient {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {y z g : ℝ → ℝ}
    (hz : z = fun t ↦ y t / staircase F α p t)
    (hy_deriv : IsFractalDerivableOn F α p a b y) :
    (∀ t ∈ F ∩ Icc a b, staircase F α p t ≠ 0 →
        fractalDeriv F α p a b z t =
          (staircase F α p t * fractalDeriv F α p a b y t - y t * charFun F a b t) /
            staircase F α p t ^ 2) ∧
      (∀ t ∈ F ∩ Icc a b, staircase F α p t ≠ 0 →
        (fractalDeriv F α p a b y t = g (y t / staircase F α p t) ↔
          staircase F α p t * fractalDeriv F α p a b z t + charFun F a b t * z t = g (z t))) ∧
      (∀ t ∈ F ∩ Icc a b, staircase F α p t ≠ 0 → IsFContinuousAtOn F a b z t) := by
  have hquot : ∀ t ∈ F ∩ Icc a b, staircase F α p t ≠ 0 →
      fractalDeriv F α p a b z t =
        (staircase F α p t * fractalDeriv F α p a b y t - y t * charFun F a b t) /
          staircase F α p t ^ 2 := by
    intro t ht hS
    obtain ⟨dy, hdy⟩ := (isFractalDerivableOn_def F α p a b y).mp hy_deriv t ht.2
    rw [hz, fractalDeriv_div hF hp hdy (hasFractalDerivAt_staircase F α p a b t) hS,
      fractalDeriv_staircase_eq_charFun hF hp t]
  refine ⟨hquot, fun t ht hS ↦ ?_, fun t ht hS ↦ ?_⟩
  · have hrel :
        staircase F α p t * fractalDeriv F α p a b z t + charFun F a b t * z t =
          fractalDeriv F α p a b y t := by
      rw [hquot t ht hS, charFun_of_mem ht, hz]
      field_simp [hS]
      ring
    have hzt : y t / staircase F α p t = z t := by
      rw [hz]
    rw [hrel, hzt]
  · rw [hz]
    exact (isFContinuousOnIcc_iff.mp (hy_deriv.isFContinuousOnIcc hF hp) t ht).div
      (isFContinuousAtOn_staircase hF hp ht) hS

/-! ### Example 3.1: $D_F^\alpha y(t) = 1 + y(t) / S_F^\alpha(t)$ -/

/-- Example 3.1: exact solution
$y(t) = S_F^\alpha(t) \ln(c' S_F^\alpha(t))$ to Eq. `\eqref{iu657}`. -/
noncomputable def example3_1_sol (F : Set ℝ) (α p c' t : ℝ) : ℝ :=
  staircase F α p t * Real.log (c' * staircase F α p t)

/-- Unfolding of `example3_1_sol` as a function. -/
theorem example3_1_sol_def (F : Set ℝ) (α p c' : ℝ) :
    example3_1_sol F α p c' = fun t ↦ staircase F α p t * Real.log (c' * staircase F α p t) := by
  rfl

/-- Pointwise evaluation of `example3_1_sol`. -/
@[simp]
theorem example3_1_sol_apply (F : Set ℝ) (α p c' t : ℝ) :
    example3_1_sol F α p c' t = staircase F α p t * Real.log (c' * staircase F α p t) := by
  rfl

private theorem hasFractalDerivAt_log_mul_staircase {F : Set ℝ} {α a b p c' t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hc' : 0 < c')
    (hS : 0 < staircase F α p t) :
    HasFractalDerivAt F α p a b (fun u ↦ Real.log (c' * staircase F α p u)) t
      ((c' * staircase F α p t)⁻¹ * c' * charFun F a b t) := by
  have hne : c' * staircase F α p t ≠ 0 := mul_ne_zero hc'.ne' hS.ne'
  have haff : HasDerivAt (fun x ↦ c' * x) c' (staircase F α p t) := by
    simpa using (hasDerivAt_id (staircase F α p t)).const_mul c'
  exact hasFractalDerivAt_comp_staircase hF hp ((Real.hasDerivAt_log hne).comp _ haff)

/-- Example 3.1: $z(t) = \ln(c' S_F^\alpha(t))$ solves the reduced separable
equation $S_F^\alpha(t) D_F^\alpha z(t) = \chi_F(t)$ at every $t \in F \cap [a, b]$ with
$S_F^\alpha(t) > 0$. -/
theorem example3_1_reduced_eq {F : Set ℝ} {α a b p c' t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hc' : 0 < c')
    (ht : t ∈ F ∩ Icc a b) (hS : 0 < staircase F α p t) :
    staircase F α p t *
        fractalDeriv F α p a b (fun u ↦ Real.log (c' * staircase F α p u)) t =
      charFun F a b t := by
  rw [(hasFractalDerivAt_log_mul_staircase hF hp hc' hS).fractalDeriv_eq hF hp,
    charFun_of_mem ht]
  field_simp [hc'.ne', hS.ne']

/-- Example 3.1: on any $\alpha$-perfect support $F \cap [a, b]$
with $p \in [a, b]$ and $c' > 0$, `example3_1_sol F α p c'` solves
$D_F^\alpha y(t) = 1 + y(t) / S_F^\alpha(t)$ at every $t \in F \cap [a, b]$ with
$S_F^\alpha(t) > 0$. -/
theorem example3_1_sol_eq {F : Set ℝ} {α a b p c' t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hc' : 0 < c')
    (ht : t ∈ F ∩ Icc a b) (hS : 0 < staircase F α p t) :
    fractalDeriv F α p a b (example3_1_sol F α p c') t =
      1 + example3_1_sol F α p c' t / staircase F α p t := by
  have hz_deriv := hasFractalDerivAt_log_mul_staircase hF hp hc' hS
  rw [example3_1_sol_def,
    fractalDeriv_mul hF hp (hasFractalDerivAt_staircase F α p a b t) hz_deriv,
    hz_deriv.fractalDeriv_eq hF hp, fractalDeriv_staircase_eq_charFun hF hp t,
    charFun_of_mem ht]
  dsimp only
  field_simp [hc'.ne', hS.ne']

/-- Example 3.1 instantiated on the ternary Cantor set $C \subset [0, 1]$ with
$\alpha = \log 2 / \log 3$, $p = 0$, and $c' > 0$ across all $t \in C \cap (0, 1]$. -/
theorem example3_1_cantorSet {c' t : ℝ} (hc' : 0 < c') (ht : t ∈ cantorSet ∩ Ioc 0 1) :
    fractalDeriv cantorSet cantorDim 0 0 1 (example3_1_sol cantorSet cantorDim 0 c') t =
      1 + example3_1_sol cantorSet cantorDim 0 c' t / staircase cantorSet cantorDim 0 t :=
  example3_1_sol_eq isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ hc'
    ⟨ht.1, ht.2.1.le, ht.2.2⟩ (staircase_cantorSet_pos_of_mem_Ioc ht)

/-! ### Subsection 3.2: Linear combination $\phi(y, t) = a_0 S_F^\alpha(t) + b_0 y(t)$ -/

/-- Subsection 3.2: reduction of $D_F^\alpha y(t) = g(a_0 S_F^\alpha(t) + b_0 y(t))$ with
$b_0 \neq 0$ via $z(t) = a_0 S_F^\alpha(t) + b_0 y(t)$. For any $F^\alpha$-derivable $y$ on
$[a, b]$, $D_F^\alpha z(t) = a_0 \chi_F(t) + b_0 D_F^\alpha y(t)$ on $[a, b]$, and at every
$t \in F \cap [a, b]$, $D_F^\alpha y(t) = g(a_0 S_F^\alpha(t) + b_0 y(t))$ holds if and only if
$D_F^\alpha z(t) = a_0 \chi_F(t) + b_0 g(z(t))$. -/
theorem linear_comb_reduction {F : Set ℝ} {α a b p a₀ b₀ : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hb₀ : b₀ ≠ 0) {y z g : ℝ → ℝ}
    (hz : z = fun t ↦ a₀ * staircase F α p t + b₀ * y t)
    (hy_deriv : IsFractalDerivableOn F α p a b y) :
    (∀ t ∈ Icc a b,
        fractalDeriv F α p a b z t =
          a₀ * charFun F a b t + b₀ * fractalDeriv F α p a b y t) ∧
      (∀ t ∈ F ∩ Icc a b,
        (fractalDeriv F α p a b y t = g (a₀ * staircase F α p t + b₀ * y t) ↔
          fractalDeriv F α p a b z t = a₀ * charFun F a b t + b₀ * g (z t))) := by
  have hderiv : ∀ t ∈ Icc a b,
      fractalDeriv F α p a b z t =
        a₀ * charFun F a b t + b₀ * fractalDeriv F α p a b y t := by
    intro t ht
    obtain ⟨dy, hdy⟩ := (isFractalDerivableOn_def F α p a b y).mp hy_deriv t ht
    have h1 := (hasFractalDerivAt_staircase F α p a b t).const_mul a₀
    have h2 := hdy.const_mul b₀
    rw [hz, (h1.add h2).fractalDeriv_eq hF hp, hdy.fractalDeriv_eq hF hp]
  refine ⟨hderiv, fun t ht ↦ ?_⟩
  have hzt : z t = a₀ * staircase F α p t + b₀ * y t := congrFun hz t
  rw [hderiv t ht.2, hzt, add_left_cancel_iff, mul_right_inj' hb₀]

/-! ### Example 3.2: $D_F^\alpha y(t) = (S_F^\alpha(t) + y(t))^2$ -/

/-- Example 3.2: exact solution
$y(t) = \tan(S_F^\alpha(t) + c) - S_F^\alpha(t)$ to Eq. `\eqref{9oo}`. -/
noncomputable def example3_2_sol (F : Set ℝ) (α p c t : ℝ) : ℝ :=
  Real.tan (staircase F α p t + c) - staircase F α p t

/-- Unfolding of `example3_2_sol` as a function. -/
theorem example3_2_sol_def (F : Set ℝ) (α p c : ℝ) :
    example3_2_sol F α p c = fun t ↦ Real.tan (staircase F α p t + c) - staircase F α p t := by
  rfl

/-- Pointwise evaluation of `example3_2_sol`. -/
@[simp]
theorem example3_2_sol_apply (F : Set ℝ) (α p c t : ℝ) :
    example3_2_sol F α p c t = Real.tan (staircase F α p t + c) - staircase F α p t := by
  rfl

private theorem hasFractalDerivAt_tan_staircase_add_const {F : Set ℝ} {α a b p c t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b)
    (hcos : Real.cos (staircase F α p t + c) ≠ 0) :
    HasFractalDerivAt F α p a b (fun u ↦ Real.tan (staircase F α p u + c)) t
      ((1 / Real.cos (staircase F α p t + c) ^ 2) * charFun F a b t) := by
  simpa using hasFractalDerivAt_comp_affine_staircase (k := 1) (c := c) hF hp
    (by simpa using Real.hasDerivAt_tan hcos)

/-- Example 3.2: $z(t) = \tan(S_F^\alpha(t) + c)$ solves the reduced separable
equation $D_F^\alpha z(t) = \chi_F(t) + z(t)^2$ at every $t \in F \cap [a, b]$ where
$\cos(S_F^\alpha(t) + c) \neq 0$. -/
theorem example3_2_reduced_eq {F : Set ℝ} {α a b p c t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b)
    (hcos : Real.cos (staircase F α p t + c) ≠ 0) :
    fractalDeriv F α p a b (fun u ↦ Real.tan (staircase F α p u + c)) t =
      charFun F a b t + Real.tan (staircase F α p t + c) ^ 2 := by
  rw [(hasFractalDerivAt_tan_staircase_add_const hF hp hcos).fractalDeriv_eq hF hp,
    charFun_of_mem ht, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  linear_combination -Real.sin_sq_add_cos_sq (staircase F α p t + c)

/-- Example 3.2: on any $\alpha$-perfect support $F \cap [a, b]$
with $p \in [a, b]$, `example3_2_sol F α p c` solves
$D_F^\alpha y(t) = (S_F^\alpha(t) + y(t))^2$ at every $t \in F \cap [a, b]$ where
$\cos(S_F^\alpha(t) + c) \neq 0$. -/
theorem example3_2_sol_eq {F : Set ℝ} {α a b p c t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b)
    (hcos : Real.cos (staircase F α p t + c) ≠ 0) :
    fractalDeriv F α p a b (example3_2_sol F α p c) t =
      (staircase F α p t + example3_2_sol F α p c t) ^ 2 := by
  have h1 := hasFractalDerivAt_tan_staircase_add_const hF hp hcos
  have h2 := hasFractalDerivAt_staircase F α p a b t
  rw [example3_2_sol_def, (h1.sub h2).fractalDeriv_eq hF hp, charFun_of_mem ht]
  dsimp only
  rw [add_sub_cancel, Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  linear_combination -Real.sin_sq_add_cos_sq (staircase F α p t + c)

/-- Example 3.2 instantiated on the ternary Cantor set $C \subset [0, 1]$ with
$\alpha = \log 2 / \log 3$ and $p = 0$. -/
theorem example3_2_cantorSet {c t : ℝ} (ht : t ∈ cantorSet ∩ Icc 0 1)
    (hcos : Real.cos (staircase cantorSet cantorDim 0 t + c) ≠ 0) :
    fractalDeriv cantorSet cantorDim 0 0 1 (example3_2_sol cantorSet cantorDim 0 c) t =
      (staircase cantorSet cantorDim 0 t + example3_2_sol cantorSet cantorDim 0 c t) ^ 2 :=
  example3_2_sol_eq isAlphaPerfectOn_cantorSet ⟨le_rfl, zero_le_one⟩ ht hcos

end Papers.arxiv_2511_00036
