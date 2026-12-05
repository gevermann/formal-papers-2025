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
# Solving Riccati-Type Fractal Differential Equations

Formalization of Section 4 of `arXiv:2511.00036v1`, establishing reduction and
exact-solution methods for Riccati-type fractal differential equations (RFDEs) under standard Lean
axioms:
$$D_F^\alpha y(t) = a_1(t) y(t) + b_1(t) y^2(t) + c_1(t), \qquad t \in F \cap [a, b].$$

## Main declarations

- `Papers.arxiv_2511_00036.IsRFDESolution`: solution predicate for the RFDE.
- `Papers.arxiv_2511_00036.rfde_add_particular_of_bernoulli`,
  `Papers.arxiv_2511_00036.rfde_sub_particular_is_bernoulli`: Proposition 4.1,
  equivalence between RFDE solutions $y = u + v$ around a particular solution $u$ and solutions $v$
  of the associated fractal Bernoulli equation.
- `Papers.arxiv_2511_00036.example4_1_particular`, `Papers.arxiv_2511_00036.example4_1_sol_at`,
  `Papers.arxiv_2511_00036.example4_1_sol`, `Papers.arxiv_2511_00036.example4_1_cantorSet`:
  Example 4.1.
- `Papers.arxiv_2511_00036.rfde_add_inv_particular_of_linear`,
  `Papers.arxiv_2511_00036.rfde_inv_sub_particular_is_linear`,
  `Papers.arxiv_2511_00036.remark4_1_linear_sol`: Proposition 4.2
  and Remark 4.1, reduction $y = u + 1/v$ to a linear fractal differential
  equation.
- `Papers.arxiv_2511_00036.example4_2_particular_at`, `Papers.arxiv_2511_00036.example4_2_v`,
  `Papers.arxiv_2511_00036.example4_2_v_sol_at`, `Papers.arxiv_2511_00036.example4_2_sol_at`,
  `Papers.arxiv_2511_00036.example4_2_cantorSet`,
  `example4_2_paper_formula_counterexample`: Example 4.2, exact repaired solution, and
  counterexample showing the missing
  factor of $2$ in the exponent of Eq. (653).
- `rfde_of_secondOrderLinear`: Proposition 4.3, Cole–Hopf-type transformation $y = -D_F^\alpha z
  / (b_1 z)$
  from a second-order linear fractal differential equation.
- `Papers.arxiv_2511_00036.example4_3_z`, `Papers.arxiv_2511_00036.example4_3_z_sol`,
  `Papers.arxiv_2511_00036.example4_3_sol_at`: Example 4.3 (`\label{e1}`–`\label{e8}`) on the
  ternary Cantor set.

## Source correspondence

Corresponds to Section 4 of `arXiv:2511.00036v1`.

## Formalization notes

See `Papers/arxiv_2511_00036/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_00036

/-! ### Definition of Riccati-Type Fractal Differential Equation -/

/-- Equation `\eqref{R333}`: $y$ is a solution of the Riccati-type fractal differential equation
(RFDE) $D_F^\alpha y(t) = a_1(t) y(t) + b_1(t) y^2(t) + c_1(t)$ on $F \cap [a, b]$ if $y$ is
$F^\alpha$-derivable on $[a, b]$ and satisfies the pointwise equation for all $t \in F \cap [a, b]$.
-/
def IsRFDESolution (F : Set ℝ) (α p a b : ℝ) (a₁ b₁ c₁ y : ℝ → ℝ) : Prop :=
  IsFractalDerivableOn F α p a b y ∧
    ∀ t ∈ F ∩ Icc a b, fractalDeriv F α p a b y t = a₁ t * y t + b₁ t * (y t) ^ 2 + c₁ t

/-- Unfolding lemma for `IsRFDESolution`. -/
theorem isRFDESolution_def (F : Set ℝ) (α p a b : ℝ) (a₁ b₁ c₁ y : ℝ → ℝ) :
    IsRFDESolution F α p a b a₁ b₁ c₁ y =
      (IsFractalDerivableOn F α p a b y ∧
        ∀ t ∈ F ∩ Icc a b, fractalDeriv F α p a b y t = a₁ t * y t + b₁ t * (y t) ^ 2 + c₁ t) := by
  rfl

/-! ### Private Helpers for Pointwise and Global Fractal Derivatives -/

private lemma IsFractalDerivableOn.hasFractalDerivAt {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ}
    (hf : IsFractalDerivableOn F α p a b f) {t : ℝ} (ht : t ∈ Icc a b) :
    HasFractalDerivAt F α p a b f t (fractalDeriv F α p a b f t) := by
  rw [isFractalDerivableOn_def] at hf
  obtain ⟨d, hd⟩ := hf t ht
  rwa [hd.fractalDeriv_eq hF hp]

private lemma isFractalDerivableOn_of_mem {F : Set ℝ} {α p a b : ℝ} {f df : ℝ → ℝ}
    (h : ∀ t ∈ F ∩ Icc a b, HasFractalDerivAt F α p a b f t (df t)) :
    IsFractalDerivableOn F α p a b f := by
  rw [isFractalDerivableOn_def]
  intro t _
  by_cases ht : t ∈ F ∩ Icc a b
  · exact ⟨df t, h t ht⟩
  · exact ⟨0, (hasFractalDerivAt_of_notMem ht).mpr rfl⟩

private lemma HasFractalDerivAt.congr_on_fractal {F : Set ℝ} {α p a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    {t d : ℝ} (hf : HasFractalDerivAt F α p a b f₁ t d)
    (heq : ∀ s ∈ F ∩ Icc a b, f₁ s = f₂ s) (ht : t ∈ F ∩ Icc a b) :
    HasFractalDerivAt F α p a b f₂ t d :=
  (hasFractalDerivAt_of_mem ht).mpr
    (((hasFractalDerivAt_of_mem ht).mp hf).congr heq (heq t ht))

private lemma hasFractalDerivAt_staircase_of_mem {F : Set ℝ} {α p a b t : ℝ}
    (ht : t ∈ F ∩ Icc a b) :
    HasFractalDerivAt F α p a b (staircase F α p) t 1 :=
  (hasFractalDerivAt_of_mem ht).mpr
    (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) t)

/-! ### Proposition 4.1 and Example 4.1 -/

/-- Proposition 4.1 (`\label{p1}`, forward direction): if $u$ is a particular solution of the RFDE
`\eqref{R333}` and $v$ is an $F^\alpha$-derivable solution of the fractal Bernoulli equation
`\eqref{B12}`, $D_F^\alpha v(t) = (a_1(t) + 2 b_1(t) u(t)) v(t) + b_1(t) v^2(t)$, then
$y(t) = u(t) + v(t)$ solves the RFDE `\eqref{R333}`. -/
theorem rfde_add_particular_of_bernoulli {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {a₁ b₁ c₁ u v : ℝ → ℝ}
    (hu : IsRFDESolution F α p a b a₁ b₁ c₁ u)
    (hv_deriv : IsFractalDerivableOn F α p a b v)
    (hv_eq : ∀ t ∈ F ∩ Icc a b,
      fractalDeriv F α p a b v t = (a₁ t + 2 * b₁ t * u t) * v t + b₁ t * (v t) ^ 2) :
    IsRFDESolution F α p a b a₁ b₁ c₁ (fun t ↦ u t + v t) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isFractalDerivableOn_def]
    intro t ht
    exact ⟨fractalDeriv F α p a b u t + fractalDeriv F α p a b v t,
      (hu.1.hasFractalDerivAt hF hp ht).add (hv_deriv.hasFractalDerivAt hF hp ht)⟩
  · have hdu := hu.1.hasFractalDerivAt hF hp ht.2
    have hdv := hv_deriv.hasFractalDerivAt hF hp ht.2
    rw [fractalDeriv_add hF hp hdu hdv, hu.2 t ht, hv_eq t ht]
    ring

/-- Proposition 4.1 (`\label{p1}`, converse direction): if $u$ and $y$ both solve the RFDE
`\eqref{R333}`, then $v(t) = y(t) - u(t)$ solves the fractal Bernoulli equation `\eqref{B12}` on
$F \cap [a, b]$. -/
theorem rfde_sub_particular_is_bernoulli {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {a₁ b₁ c₁ u y : ℝ → ℝ}
    (hu : IsRFDESolution F α p a b a₁ b₁ c₁ u)
    (hy : IsRFDESolution F α p a b a₁ b₁ c₁ y) :
    IsFractalDerivableOn F α p a b (fun t ↦ y t - u t) ∧
      ∀ t ∈ F ∩ Icc a b,
        fractalDeriv F α p a b (fun s ↦ y s - u s) t =
          (a₁ t + 2 * b₁ t * u t) * (y t - u t) + b₁ t * (y t - u t) ^ 2 := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isFractalDerivableOn_def]
    intro t ht
    exact ⟨fractalDeriv F α p a b y t - fractalDeriv F α p a b u t,
      (hy.1.hasFractalDerivAt hF hp ht).sub (hu.1.hasFractalDerivAt hF hp ht)⟩
  · have hdy := hy.1.hasFractalDerivAt hF hp ht.2
    have hdu := hu.1.hasFractalDerivAt hF hp ht.2
    rw [fractalDeriv_sub hF hp hdy hdu, hy.2 t ht, hu.2 t ht]
    ring

/-- Example 4.1 (`\label{999moz}`, particular solution): $u(t) = S_F^\alpha(t)$ is a particular
solution of Eq. `\eqref{r1}`,
$D_F^\alpha y(t) = -2 S_F^\alpha(t) y(t) + y^2(t) + \chi_F(t) + (S_F^\alpha(t))^2$, on
$F \cap [0, 1]$. -/
theorem example4_1_particular {F : Set ℝ} {α p : ℝ}
    (hF : IsAlphaPerfectOn F α 0 1) (hp : p ∈ Icc 0 1) :
    IsRFDESolution F α p 0 1 (fun t ↦ -2 * staircase F α p t) (fun _ ↦ 1)
      (fun t ↦ charFun F 0 1 t + (staircase F α p t) ^ 2) (staircase F α p) := by
  have hprim := isFractalPrimitive_staircase hF hp
  rw [isFractalPrimitive_def] at hprim
  refine ⟨hprim.1, fun t _ ↦ ?_⟩
  rw [fractalDeriv_staircase_eq_charFun hF hp t]
  ring

/-- Example 4.1: $v(t) = -(S_F^\alpha(t) + c)^{-1}$ solves the Bernoulli equation
$D_F^\alpha v(t) = v^2(t)$ at every $t \in F \cap [0, 1]$ where $S_F^\alpha(t) + c \neq 0$. -/
theorem example4_1_bernoulli_sol_at {F : Set ℝ} {α p c t : ℝ}
    (hF : IsAlphaPerfectOn F α 0 1) (hp : p ∈ Icc 0 1) (ht : t ∈ F ∩ Icc 0 1)
    (hne : staircase F α p t + c ≠ 0) :
    HasFractalDerivAt F α p 0 1 (fun s ↦ -(staircase F α p s + c)⁻¹) t
        ((-(staircase F α p t + c)⁻¹) ^ 2) ∧
      fractalDeriv F α p 0 1 (fun s ↦ -(staircase F α p s + c)⁻¹) t =
        (-(staircase F α p t + c)⁻¹) ^ 2 := by
  have hg : HasDerivAt (fun x ↦ -(x + c)⁻¹) (((staircase F α p t + c) ^ 2)⁻¹)
      (staircase F α p t) := by
    have hcomp : HasDerivAt (fun x ↦ -(x + c)⁻¹) (-(-((staircase F α p t + c) ^ 2)⁻¹ * 1))
        (staircase F α p t) :=
      ((hasDerivAt_inv hne).comp (staircase F α p t)
        ((hasDerivAt_id (staircase F α p t)).add_const c)).neg
    rwa [show -(-((staircase F α p t + c) ^ 2)⁻¹ * 1) = ((staircase F α p t + c) ^ 2)⁻¹ by ring]
      at hcomp
  have hfd := hasFractalDerivAt_comp_staircase hF hp hg
  rw [charFun_of_mem ht, mul_one] at hfd
  have hsq : ((staircase F α p t + c) ^ 2)⁻¹ = (-(staircase F α p t + c)⁻¹) ^ 2 := by
    field_simp [hne]
  rw [hsq] at hfd
  exact ⟨hfd, hfd.fractalDeriv_eq hF hp⟩

/-- Example 4.1 (`\label{r1}`, pointwise):
$y(t) = S_F^\alpha(t) - (S_F^\alpha(t) + c)^{-1}$ satisfies Eq. `\eqref{r1}` at every
$t \in F \cap [0, 1]$ where $S_F^\alpha(t) + c \neq 0$. -/
theorem example4_1_sol_at {F : Set ℝ} {α p c t : ℝ}
    (hF : IsAlphaPerfectOn F α 0 1) (hp : p ∈ Icc 0 1) (ht : t ∈ F ∩ Icc 0 1)
    (hne : staircase F α p t + c ≠ 0) :
    HasFractalDerivAt F α p 0 1 (fun s ↦ staircase F α p s - (staircase F α p s + c)⁻¹) t
        (charFun F 0 1 t + ((staircase F α p t + c) ^ 2)⁻¹) ∧
      fractalDeriv F α p 0 1 (fun s ↦ staircase F α p s - (staircase F α p s + c)⁻¹) t =
        (-2 * staircase F α p t) * (staircase F α p t - (staircase F α p t + c)⁻¹) +
          1 * (staircase F α p t - (staircase F α p t + c)⁻¹) ^ 2 +
          (charFun F 0 1 t + (staircase F α p t) ^ 2) := by
  have hu := hasFractalDerivAt_staircase_of_mem (α := α) (p := p) ht
  have hv := (example4_1_bernoulli_sol_at hF hp ht hne).1
  have hsum : HasFractalDerivAt F α p 0 1
      (fun s ↦ staircase F α p s + -(staircase F α p s + c)⁻¹) t
      (1 + (-(staircase F α p t + c)⁻¹) ^ 2) := hu.add hv
  have hval : 1 + (-(staircase F α p t + c)⁻¹) ^ 2 =
      charFun F 0 1 t + ((staircase F α p t + c) ^ 2)⁻¹ := by
    rw [charFun_of_mem ht]
    field_simp [hne]
  rw [hval] at hsum
  have hfun : (fun s ↦ staircase F α p s + -(staircase F α p s + c)⁻¹) =
      (fun s ↦ staircase F α p s - (staircase F α p s + c)⁻¹) := by
    ext s
    ring
  rw [hfun] at hsum
  refine ⟨hsum, ?_⟩
  rw [hsum.fractalDeriv_eq hF hp, charFun_of_mem ht]
  field_simp [hne]
  ring

/-- Example 4.1 (`\label{r1}`, global on $[0, 1]$): when
$S_F^\alpha(t) + c \neq 0$ for all $t \in F \cap [0, 1]$,
$y(t) = S_F^\alpha(t) - (S_F^\alpha(t) + c)^{-1}$ is an `IsRFDESolution` of Eq. `\eqref{r1}`. -/
theorem example4_1_sol {F : Set ℝ} {α p c : ℝ}
    (hF : IsAlphaPerfectOn F α 0 1) (hp : p ∈ Icc 0 1)
    (hne : ∀ t ∈ F ∩ Icc 0 1, staircase F α p t + c ≠ 0) :
    IsRFDESolution F α p 0 1 (fun t ↦ -2 * staircase F α p t) (fun _ ↦ 1)
      (fun t ↦ charFun F 0 1 t + (staircase F α p t) ^ 2)
      (fun t ↦ staircase F α p t - (staircase F α p t + c)⁻¹) := by
  have hv_deriv : IsFractalDerivableOn F α p 0 1 (fun s ↦ -(staircase F α p s + c)⁻¹) :=
    isFractalDerivableOn_of_mem (df := fun s ↦ (-(staircase F α p s + c)⁻¹) ^ 2)
      fun t ht ↦ (example4_1_bernoulli_sol_at hF hp ht (hne t ht)).1
  have hcomb := rfde_add_particular_of_bernoulli hF hp (example4_1_particular hF hp) hv_deriv
    (fun t ht ↦ by
      rw [(example4_1_bernoulli_sol_at hF hp ht (hne t ht)).2]
      ring)
  have hfun : (fun t ↦ staircase F α p t + -(staircase F α p t + c)⁻¹) =
      (fun t ↦ staircase F α p t - (staircase F α p t + c)⁻¹) := by
    ext t
    ring
  rwa [hfun] at hcomb

/-- Example 4.1 instantiated on the ternary Cantor set (`cantorSet`, $\alpha = \log 2 / \log 3$,
$p = 0$) for any positive constant $c > 0$. -/
theorem example4_1_cantorSet {c : ℝ} (hc : 0 < c) :
    IsRFDESolution cantorSet cantorDim 0 0 1 (fun t ↦ -2 * staircase cantorSet cantorDim 0 t)
      (fun _ ↦ 1) (fun t ↦ charFun cantorSet 0 1 t + (staircase cantorSet cantorDim 0 t) ^ 2)
      (fun t ↦ staircase cantorSet cantorDim 0 t - (staircase cantorSet cantorDim 0 t + c)⁻¹) := by
  have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine example4_1_sol isAlphaPerfectOn_cantorSet hp fun t ht ↦ ?_
  have hnonneg : 0 ≤ staircase cantorSet cantorDim 0 t := by
    have h0 := staircase_base cantorSet cantorDim_pos (0 : ℝ)
    linarith [monotoneOn_staircase isAlphaPerfectOn_cantorSet hp hp ht.2 ht.2.1]
  linarith

/-! ### Proposition 4.2 and Remark 4.1 -/

/-- Proposition 4.2 (`\label{p2}`, forward direction): if $u$ solves the RFDE `\eqref{R333}` and
$v$ is $F^\alpha$-derivable on $[a, b]$, nonvanishing on $F \cap [a, b]$, and satisfies the linear
fractal differential equation `\eqref{B14}`,
$D_F^\alpha v(t) = -(a_1(t) + 2 b_1(t) u(t)) v(t) - b_1(t)$, then $y(t) = u(t) + (v(t))^{-1}$
solves the RFDE `\eqref{R333}`. -/
theorem rfde_add_inv_particular_of_linear {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {a₁ b₁ c₁ u v : ℝ → ℝ}
    (hu : IsRFDESolution F α p a b a₁ b₁ c₁ u)
    (hv_deriv : IsFractalDerivableOn F α p a b v)
    (hv_ne : ∀ t ∈ F ∩ Icc a b, v t ≠ 0)
    (hv_eq : ∀ t ∈ F ∩ Icc a b,
      fractalDeriv F α p a b v t = -(a₁ t + 2 * b₁ t * u t) * v t - b₁ t) :
    IsRFDESolution F α p a b a₁ b₁ c₁ (fun t ↦ u t + (v t)⁻¹) := by
  have hinv_at : ∀ t ∈ F ∩ Icc a b,
      HasFractalDerivAt F α p a b (fun s ↦ (v s)⁻¹) t
        (-fractalDeriv F α p a b v t / (v t) ^ 2) := fun t ht ↦
    (hv_deriv.hasFractalDerivAt hF hp ht.2).inv hF hp (hv_ne t ht)
  refine ⟨isFractalDerivableOn_of_mem
      (df := fun t ↦ fractalDeriv F α p a b u t + (-fractalDeriv F α p a b v t / (v t) ^ 2))
      fun t ht ↦ (hu.1.hasFractalDerivAt hF hp ht.2).add (hinv_at t ht), fun t ht ↦ ?_⟩
  have hdu := hu.1.hasFractalDerivAt hF hp ht.2
  rw [fractalDeriv_add hF hp hdu (hinv_at t ht), (hinv_at t ht).fractalDeriv_eq hF hp,
    hu.2 t ht, hv_eq t ht]
  field_simp [hv_ne t ht]
  ring

/-- Proposition 4.2 (`\label{p2}`, converse direction): if $u$ and $y$ are solutions of the RFDE
`\eqref{R333}` with $y(t) \neq u(t)$ on $F \cap [a, b]$, then $v(t) = (y(t) - u(t))^{-1}$ is
$F^\alpha$-derivable on $[a, b]$ and satisfies the linear fractal differential equation
`\eqref{B14}` on $F \cap [a, b]$. -/
theorem rfde_inv_sub_particular_is_linear {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {a₁ b₁ c₁ u y : ℝ → ℝ}
    (hu : IsRFDESolution F α p a b a₁ b₁ c₁ u)
    (hy : IsRFDESolution F α p a b a₁ b₁ c₁ y)
    (hyu_ne : ∀ t ∈ F ∩ Icc a b, y t ≠ u t) :
    IsFractalDerivableOn F α p a b (fun t ↦ (y t - u t)⁻¹) ∧
      ∀ t ∈ F ∩ Icc a b,
        fractalDeriv F α p a b (fun s ↦ (y s - u s)⁻¹) t =
          -(a₁ t + 2 * b₁ t * u t) * (y t - u t)⁻¹ - b₁ t := by
  have hsub_at : ∀ t ∈ F ∩ Icc a b,
      HasFractalDerivAt F α p a b (fun s ↦ (y s - u s)⁻¹) t
        (-(fractalDeriv F α p a b y t - fractalDeriv F α p a b u t) / (y t - u t) ^ 2) := by
    intro t ht
    have hdiff := (hy.1.hasFractalDerivAt hF hp ht.2).sub (hu.1.hasFractalDerivAt hF hp ht.2)
    exact hdiff.inv hF hp (sub_ne_zero.mpr (hyu_ne t ht))
  refine ⟨isFractalDerivableOn_of_mem hsub_at, fun t ht ↦ ?_⟩
  rw [(hsub_at t ht).fractalDeriv_eq hF hp, hy.2 t ht, hu.2 t ht]
  field_simp [sub_ne_zero.mpr (hyu_ne t ht)]
  ring

/-- Remark 4.1: for Eq. `\eqref{r1}` with particular solution $u(t) = S_F^\alpha(t)$,
the associated linear equation is $D_F^\alpha v(t) = -1$, solved by $v(t) = c - S_F^\alpha(t)$, so
$y(t) = S_F^\alpha(t) + (c - S_F^\alpha(t))^{-1}$ solves Eq. `\eqref{r1}` whenever
$c - S_F^\alpha(t) \neq 0$ on $F \cap [0, 1]$. -/
theorem remark4_1_linear_sol {F : Set ℝ} {α p c : ℝ}
    (hF : IsAlphaPerfectOn F α 0 1) (hp : p ∈ Icc 0 1) :
    (∀ t ∈ F ∩ Icc 0 1, fractalDeriv F α p 0 1 (fun s ↦ c - staircase F α p s) t = -1) ∧
      ((∀ t ∈ F ∩ Icc 0 1, c - staircase F α p t ≠ 0) →
        IsRFDESolution F α p 0 1 (fun t ↦ -2 * staircase F α p t) (fun _ ↦ 1)
          (fun t ↦ charFun F 0 1 t + (staircase F α p t) ^ 2)
          (fun t ↦ staircase F α p t + (c - staircase F α p t)⁻¹)) := by
  have hv_at : ∀ t ∈ Icc 0 1,
      HasFractalDerivAt F α p 0 1 (fun s ↦ c - staircase F α p s) t (-charFun F 0 1 t) := by
    intro t ht
    have h1 := hasFractalDerivAt_const F α p 0 1 c t
    have hprim := isFractalPrimitive_staircase hF hp
    rw [isFractalPrimitive_def] at hprim
    have h2 : HasFractalDerivAt F α p 0 1 (staircase F α p) t (charFun F 0 1 t) := by
      rw [← fractalDeriv_staircase_eq_charFun hF hp t]
      exact hprim.1.hasFractalDerivAt hF hp ht
    simpa using h1.sub h2
  have hv_deriv : IsFractalDerivableOn F α p 0 1 (fun s ↦ c - staircase F α p s) := by
    rw [isFractalDerivableOn_def]
    exact fun t ht ↦ ⟨-charFun F 0 1 t, hv_at t ht⟩
  have hv_eq : ∀ t ∈ F ∩ Icc 0 1,
      fractalDeriv F α p 0 1 (fun s ↦ c - staircase F α p s) t = -1 := by
    intro t ht
    rw [(hv_at t ht.2).fractalDeriv_eq hF hp, charFun_of_mem ht]
  refine ⟨hv_eq, fun hne ↦ ?_⟩
  refine rfde_add_inv_particular_of_linear hF hp (example4_1_particular hF hp)
    hv_deriv hne fun t ht ↦ ?_
  rw [hv_eq t ht]
  ring

/-! ### Example 4.2 and Counterexample for Eq. (653) -/

/-- Example 4.2 (`\label{r10}`, particular solution): $u(t) = 2 S_F^\alpha(t)$ satisfies
$D_F^\alpha y(t) = (S_F^\alpha(t))^{-1} y(t) + y^2(t) - 4 (S_F^\alpha(t))^2$ at every
$t \in F \cap [a, b]$ where $S_F^\alpha(t) \neq 0$. -/
theorem example4_2_particular_at {F : Set ℝ} {α a b p t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b)
    (hSne : staircase F α p t ≠ 0) :
    fractalDeriv F α p a b (fun s ↦ 2 * staircase F α p s) t =
      (staircase F α p t)⁻¹ * (2 * staircase F α p t) +
        1 * (2 * staircase F α p t) ^ 2 + (-4 * (staircase F α p t) ^ 2) := by
  have hu : HasFractalDerivAt F α p a b (fun s ↦ 2 * staircase F α p s) t (2 * 1) :=
    (hasFractalDerivAt_staircase_of_mem ht).const_mul 2
  rw [hu.fractalDeriv_eq hF hp]
  field_simp [hSne]
  ring

/-- Repaired exact solution of the associated linear equation `\eqref{000}`,
$D_F^\alpha v(t) = -(4 S_F^\alpha(t) + (S_F^\alpha(t))^{-1}) v(t) - 1$:
$v(t) = -(4 S_F^\alpha(t))^{-1} + c \exp(-2 (S_F^\alpha(t))^2) / S_F^\alpha(t)$. -/
noncomputable def example4_2_v (F : Set ℝ) (α p c t : ℝ) : ℝ :=
  -(4 * staircase F α p t)⁻¹ + c * Real.exp (-2 * (staircase F α p t) ^ 2) / staircase F α p t

/-- Unfolding lemma for `example4_2_v`. -/
theorem example4_2_v_def (F : Set ℝ) (α p c t : ℝ) :
    example4_2_v F α p c t =
      -(4 * staircase F α p t)⁻¹ +
        c * Real.exp (-2 * (staircase F α p t) ^ 2) / staircase F α p t := by
  rfl

/-- Example 4.2: `example4_2_v F α p c` has $F^\alpha$-derivative and solves the
linear fractal differential equation
$D_F^\alpha v(t) = -(4 S_F^\alpha(t) + (S_F^\alpha(t))^{-1}) v(t) - 1$ at every
$t \in F \cap [a, b]$ where $S_F^\alpha(t) \neq 0$. -/
theorem example4_2_v_sol_at {F : Set ℝ} {α a b p c t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b)
    (hSne : staircase F α p t ≠ 0) :
    HasFractalDerivAt F α p a b (example4_2_v F α p c) t
        ((4 * (staircase F α p t) ^ 2)⁻¹ -
          c * (4 * staircase F α p t + (staircase F α p t)⁻¹) *
            Real.exp (-2 * (staircase F α p t) ^ 2) / staircase F α p t) ∧
      fractalDeriv F α p a b (example4_2_v F α p c) t =
        -(4 * staircase F α p t + (staircase F α p t)⁻¹) * example4_2_v F α p c t - 1 := by
  have hS_deriv : HasFractalDerivAt F α p a b (staircase F α p) t 1 :=
    hasFractalDerivAt_staircase_of_mem ht
  have h4S_ne : 4 * staircase F α p t ≠ 0 := mul_ne_zero (by norm_num) hSne
  have h1 : HasFractalDerivAt F α p a b (fun s ↦ -(4 * staircase F α p s)⁻¹) t
      ((4 * (staircase F α p t) ^ 2)⁻¹) := by
    have h4S : HasFractalDerivAt F α p a b (fun s ↦ 4 * staircase F α p s) t 4 := by
      simpa using hS_deriv.const_mul 4
    have hinv := (h4S.inv hF hp h4S_ne).neg
    convert hinv using 1
    field_simp [hSne]
  have h2 : HasFractalDerivAt F α p a b
      (fun s ↦ c * Real.exp (-2 * (staircase F α p s) ^ 2) / staircase F α p s) t
      (-c * (4 * staircase F α p t + (staircase F α p t)⁻¹) *
        Real.exp (-2 * (staircase F α p t) ^ 2) / staircase F α p t) := by
    have hsq : HasFractalDerivAt F α p a b (fun s ↦ -2 * (staircase F α p s) ^ 2) t
        (-4 * staircase F α p t) := by
      have hp2 := hS_deriv.pow hF hp 2
      convert hp2.const_mul (-2) using 1
      ring
    have hexp := hsq.exp hF hp
    have hnum := hexp.const_mul c
    have hdiv := hnum.div hF hp hS_deriv hSne
    convert hdiv using 1
    field_simp [hSne]
    ring
  have hsum := h1.add h2
  have hfun : (fun s ↦ -(4 * staircase F α p s)⁻¹ +
      c * Real.exp (-2 * (staircase F α p s) ^ 2) / staircase F α p s) = example4_2_v F α p c := rfl
  rw [hfun] at hsum
  have hsum' : HasFractalDerivAt F α p a b (example4_2_v F α p c) t
      ((4 * (staircase F α p t) ^ 2)⁻¹ -
        c * (4 * staircase F α p t + (staircase F α p t)⁻¹) *
          Real.exp (-2 * (staircase F α p t) ^ 2) / staircase F α p t) := by
    convert hsum using 1
    ring
  refine ⟨hsum', ?_⟩
  rw [hsum'.fractalDeriv_eq hF hp, example4_2_v_def]
  field_simp [hSne]
  ring

/-- Example 4.2 (`\label{r10}`, pointwise):
$y(t) = 2 S_F^\alpha(t) + (v(t))^{-1}$ with $v = \text{example4\_2\_v } F\ \alpha\ p\ c$ satisfies
Eq. `\eqref{r10}` at every $t \in F \cap [a, b]$ where $S_F^\alpha(t) \neq 0$ and
$v(t) \neq 0$. -/
theorem example4_2_sol_at {F : Set ℝ} {α a b p c t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b)
    (hSne : staircase F α p t ≠ 0) (hvne : example4_2_v F α p c t ≠ 0) :
    HasFractalDerivAt F α p a b (fun s ↦ 2 * staircase F α p s + (example4_2_v F α p c s)⁻¹) t
        (2 - fractalDeriv F α p a b (example4_2_v F α p c) t / (example4_2_v F α p c t) ^ 2) ∧
      fractalDeriv F α p a b (fun s ↦ 2 * staircase F α p s + (example4_2_v F α p c s)⁻¹) t =
        (staircase F α p t)⁻¹ * (2 * staircase F α p t + (example4_2_v F α p c t)⁻¹) +
          1 * (2 * staircase F α p t + (example4_2_v F α p c t)⁻¹) ^ 2 +
          (-4 * (staircase F α p t) ^ 2) := by
  have hu : HasFractalDerivAt F α p a b (fun s ↦ 2 * staircase F α p s) t 2 := by
    simpa using (hasFractalDerivAt_staircase_of_mem ht).const_mul 2
  have hv := (example4_2_v_sol_at (c := c) hF hp ht hSne).1
  have hinv := hv.inv hF hp hvne
  rw [← hv.fractalDeriv_eq hF hp] at hinv
  have hsum : HasFractalDerivAt F α p a b
      (fun s ↦ 2 * staircase F α p s + (example4_2_v F α p c s)⁻¹) t
      (2 - fractalDeriv F α p a b (example4_2_v F α p c) t / (example4_2_v F α p c t) ^ 2) := by
    convert hu.add hinv using 1
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum.fractalDeriv_eq hF hp, (example4_2_v_sol_at (c := c) hF hp ht hSne).2]
  field_simp [hSne, hvne]
  ring

/-- Example 4.2 instantiated on the ternary Cantor set (`cantorSet`, $\alpha = \log 2 / \log 3$,
$p = 0$) for any constant $c \le 0$ and all $t \in \text{cantorSet} \cap (0, 1]$. -/
theorem example4_2_cantorSet {c t : ℝ} (hc : c ≤ 0) (ht : t ∈ cantorSet ∩ Ioc 0 1) :
    fractalDeriv cantorSet cantorDim 0 0 1
        (fun s ↦ 2 * staircase cantorSet cantorDim 0 s +
          (example4_2_v cantorSet cantorDim 0 c s)⁻¹) t =
      (staircase cantorSet cantorDim 0 t)⁻¹ *
          (2 * staircase cantorSet cantorDim 0 t +
            (example4_2_v cantorSet cantorDim 0 c t)⁻¹) +
        1 * (2 * staircase cantorSet cantorDim 0 t +
          (example4_2_v cantorSet cantorDim 0 c t)⁻¹) ^ 2 +
        (-4 * (staircase cantorSet cantorDim 0 t) ^ 2) := by
  have ht_icc : t ∈ cantorSet ∩ Icc 0 1 := ⟨ht.1, Ioc_subset_Icc_self ht.2⟩
  have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hSpos : 0 < staircase cantorSet cantorDim 0 t := staircase_cantorSet_pos_of_mem_Ioc ht
  have hvneg : example4_2_v cantorSet cantorDim 0 c t < 0 := by
    rw [example4_2_v_def]
    have h1 : -(4 * staircase cantorSet cantorDim 0 t)⁻¹ < 0 :=
      neg_lt_zero.mpr (inv_pos.mpr (by positivity))
    have h2 : c * Real.exp (-2 * (staircase cantorSet cantorDim 0 t) ^ 2) /
        staircase cantorSet cantorDim 0 t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le)
        hSpos.le
    linarith
  exact (example4_2_sol_at isAlphaPerfectOn_cantorSet hp ht_icc hSpos.ne' hvneg.ne).2

/-- The unadjusted formula in Eq. (653) of `arXiv:2511.00036v1` on the ternary Cantor set,
which omits the factor of $2$ in the integrating-factor exponent $\exp(2 (S_C^\alpha(t))^2)$. -/
noncomputable def example4_2_v_paper (c t : ℝ) : ℝ :=
  Real.exp ((-staircase cantorSet cantorDim 0 t) ^ 2) / staircase cantorSet cantorDim 0 t *
    (-Real.exp ((staircase cantorSet cantorDim 0 t) ^ 2) / staircase cantorSet cantorDim 0 t + c)

/-- Unfolding lemma for `example4_2_v_paper`. -/
theorem example4_2_v_paper_def (c t : ℝ) :
    example4_2_v_paper c t =
      Real.exp ((-staircase cantorSet cantorDim 0 t) ^ 2) / staircase cantorSet cantorDim 0 t *
        (-Real.exp ((staircase cantorSet cantorDim 0 t) ^ 2) /
          staircase cantorSet cantorDim 0 t + c) := by
  rfl

private lemma one_mem_cantorSet_aux : (1 : ℝ) ∈ cantorSet := by
  rw [cantorSet, mem_iInter]
  intro n
  induction n with
  | zero => rw [preCantorSet_zero]; exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    rw [preCantorSet_succ]
    right
    refine ⟨1, ih, ?_⟩
    norm_num

private lemma one_third_mem_cantorSet_aux : (1 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet, mem_iInter]
  intro n
  cases n with
  | zero => rw [preCantorSet_zero]; constructor <;> norm_num
  | succ n =>
    rw [preCantorSet_succ]
    left
    refine ⟨1, mem_iInter.mp one_mem_cantorSet_aux n, ?_⟩
    norm_num

private lemma example4_2_v_paper_residual {c t : ℝ} (ht : t ∈ cantorSet ∩ Ioc 0 1) :
    fractalDeriv cantorSet cantorDim 0 0 1 (example4_2_v_paper c) t -
        (-(4 * staircase cantorSet cantorDim 0 t + (staircase cantorSet cantorDim 0 t)⁻¹) *
          example4_2_v_paper c t - 1) =
      (1 - 8 * (staircase cantorSet cantorDim 0 t) ^ 2) /
          (staircase cantorSet cantorDim 0 t) ^ 3 *
        Real.exp (2 * (staircase cantorSet cantorDim 0 t) ^ 2) +
        6 * c * Real.exp ((staircase cantorSet cantorDim 0 t) ^ 2) + 1 := by
  have ht_icc : t ∈ cantorSet ∩ Icc 0 1 := ⟨ht.1, Ioc_subset_Icc_self ht.2⟩
  have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hF := isAlphaPerfectOn_cantorSet
  have hSpos : 0 < staircase cantorSet cantorDim 0 t := staircase_cantorSet_pos_of_mem_Ioc ht
  have hSne : staircase cantorSet cantorDim 0 t ≠ 0 := hSpos.ne'
  have hS_deriv : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (staircase cantorSet cantorDim 0) t 1 := hasFractalDerivAt_staircase_of_mem ht_icc
  have hrewrite : example4_2_v_paper c =
      (fun s ↦ -(Real.exp (2 * (staircase cantorSet cantorDim 0 s) ^ 2) /
          (staircase cantorSet cantorDim 0 s) ^ 2) +
        c * (Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) /
          staircase cantorSet cantorDim 0 s)) := by
    ext s
    simp only [example4_2_v_paper, neg_sq]
    have hexp2 : Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) *
        Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) =
        Real.exp (2 * (staircase cantorSet cantorDim 0 s) ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) / staircase cantorSet cantorDim 0 s *
          (-Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) /
            staircase cantorSet cantorDim 0 s + c) =
        -(Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) *
            Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2)) /
          (staircase cantorSet cantorDim 0 s) ^ 2 +
          c * (Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) /
            staircase cantorSet cantorDim 0 s) := by ring
      _ = -(Real.exp (2 * (staircase cantorSet cantorDim 0 s) ^ 2) /
            (staircase cantorSet cantorDim 0 s) ^ 2) +
          c * (Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) /
            staircase cantorSet cantorDim 0 s) := by rw [hexp2]; ring
  have hd1 : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (fun s ↦ -(Real.exp (2 * (staircase cantorSet cantorDim 0 s) ^ 2) /
        (staircase cantorSet cantorDim 0 s) ^ 2)) t
      (-((4 * (staircase cantorSet cantorDim 0 t) ^ 2 - 2) *
        Real.exp (2 * (staircase cantorSet cantorDim 0 t) ^ 2) /
        (staircase cantorSet cantorDim 0 t) ^ 3)) := by
    have harg : HasFractalDerivAt cantorSet cantorDim 0 0 1
        (fun s ↦ 2 * (staircase cantorSet cantorDim 0 s) ^ 2) t
        (4 * staircase cantorSet cantorDim 0 t) := by
      convert (hS_deriv.pow hF hp 2).const_mul 2 using 1
      ring
    have hexp := harg.exp hF hp
    have hden := hS_deriv.pow hF hp 2
    have hdiv := (hexp.div hF hp hden (pow_ne_zero 2 hSne)).neg
    convert hdiv using 1
    field_simp [hSne]
    ring
  have hd2 : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (fun s ↦ c * (Real.exp ((staircase cantorSet cantorDim 0 s) ^ 2) /
        staircase cantorSet cantorDim 0 s)) t
      (c * ((2 * (staircase cantorSet cantorDim 0 t) ^ 2 - 1) *
        Real.exp ((staircase cantorSet cantorDim 0 t) ^ 2) /
        (staircase cantorSet cantorDim 0 t) ^ 2)) := by
    have harg : HasFractalDerivAt cantorSet cantorDim 0 0 1
        (fun s ↦ (staircase cantorSet cantorDim 0 s) ^ 2) t
        (2 * staircase cantorSet cantorDim 0 t) := by
      convert hS_deriv.pow hF hp 2 using 1
      ring
    have hexp := harg.exp hF hp
    have hdiv := (hexp.div hF hp hS_deriv hSne).const_mul c
    convert hdiv using 1
    field_simp [hSne]
  have htot := hd1.add hd2
  rw [← hrewrite] at htot
  rw [htot.fractalDeriv_eq hF hp, hrewrite]
  field_simp [hSne]
  ring

/-- Counterexample for all $c \in \mathbb{R}$: no constant $c$ makes the unadjusted formula in
Eq. (653) satisfy Eq. `\eqref{000}` across $C \cap (0, 1]$ (in particular, it cannot hold
simultaneously at $t = 1$ and $t = 1/3$). -/
theorem example4_2_paper_formula_counterexample :
    ∀ c : ℝ, ¬(∀ t ∈ cantorSet ∩ Ioc 0 1,
      fractalDeriv cantorSet cantorDim 0 0 1 (example4_2_v_paper c) t =
        -(4 * staircase cantorSet cantorDim 0 t + (staircase cantorSet cantorDim 0 t)⁻¹) *
          example4_2_v_paper c t - 1) := by
  intro c hall
  have ht1 : (1 : ℝ) ∈ cantorSet ∩ Ioc 0 1 := ⟨one_mem_cantorSet_aux, zero_lt_one, le_rfl⟩
  have ht2 : (1 / 3 : ℝ) ∈ cantorSet ∩ Ioc 0 1 :=
    ⟨one_third_mem_cantorSet_aux, by norm_num, by norm_num⟩
  have hres1 := example4_2_v_paper_residual (c := c) ht1
  have hres2 := example4_2_v_paper_residual (c := c) ht2
  rw [hall 1 ht1, sub_self] at hres1
  rw [hall (1 / 3) ht2, sub_self] at hres2
  set S₁ := staircase cantorSet cantorDim 0 1
  set S₂ := staircase cantorSet cantorDim 0 (1 / 3)
  have hS₁_pos : 0 < S₁ := staircase_cantorSet_pos_of_mem_Ioc ht1
  have hS₂_pos : 0 < S₂ := staircase_cantorSet_pos_of_mem_Ioc ht2
  have hS₂_lt_S₁ : S₂ < S₁ := by
    have hsub := staircase_sub_of_le isAlphaPerfectOn_cantorSet
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 3 : ℝ) ∈ Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by norm_num)
    have hnhd := hausdorffMeasure_cantorSet_nhd_pos 1 one_mem_cantorSet_aux (1 / 2) (by norm_num)
    have hsub_set : Ioo (1 - 1 / 2) (1 + 1 / 2) ∩ (cantorSet ∩ Icc 0 1) ⊆
        cantorSet ∩ Icc (1 / 3) 1 := by
      intro z ⟨hzIoo, hzC, hzIcc⟩
      exact ⟨hzC, by linarith [hzIoo.1], hzIcc.2⟩
    have hm_pos : 0 < μH[cantorDim] (cantorSet ∩ Icc (1 / 3) 1) :=
      lt_of_lt_of_le hnhd (measure_mono hsub_set)
    have hm_ne_top : μH[cantorDim] (cantorSet ∩ Icc (1 / 3) 1) ≠ ⊤ :=
      isAlphaPerfectOn_cantorSet.measure_inter_subset_ne_top
        (by intro z hz; exact ⟨by linarith [hz.1], hz.2⟩)
    have hdiff_pos : 0 < S₁ - S₂ := by
      rw [hsub]
      exact mul_pos isAlphaPerfectOn_cantorSet.gamma_pos (ENNReal.toReal_pos hm_pos.ne' hm_ne_top)
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2) + (1 - 8 * s ^ 2) / s ^ 3 * Real.exp (s ^ 2)
  have hg_eq : ∀ s > 0, (1 - 8 * s ^ 2) / s ^ 3 * Real.exp (2 * s ^ 2) +
      6 * c * Real.exp (s ^ 2) + 1 = 0 → g s = -6 * c := by
    intro s _ hzero
    have hmul := congrArg (fun x ↦ x * Real.exp (-s ^ 2)) hzero
    rw [zero_mul] at hmul
    have h1 : Real.exp (2 * s ^ 2) * Real.exp (-s ^ 2) = Real.exp (s ^ 2) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 : Real.exp (s ^ 2) * Real.exp (-s ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul' : (1 - 8 * s ^ 2) / s ^ 3 * Real.exp (s ^ 2) + 6 * c + Real.exp (-s ^ 2) = 0 := by
      calc
        (1 - 8 * s ^ 2) / s ^ 3 * Real.exp (s ^ 2) + 6 * c + Real.exp (-s ^ 2) =
            (1 - 8 * s ^ 2) / s ^ 3 * (Real.exp (2 * s ^ 2) * Real.exp (-s ^ 2)) +
              6 * c * (Real.exp (s ^ 2) * Real.exp (-s ^ 2)) + Real.exp (-s ^ 2) := by
          rw [h1, h2, mul_one]
        _ = ((1 - 8 * s ^ 2) / s ^ 3 * Real.exp (2 * s ^ 2) +
              6 * c * Real.exp (s ^ 2) + 1) * Real.exp (-s ^ 2) := by ring
        _ = 0 := hmul
    dsimp only [g]
    linarith
  have hg1 : g S₁ = -6 * c := hg_eq S₁ hS₁_pos hres1.symm
  have hg2 : g S₂ = -6 * c := hg_eq S₂ hS₂_pos hres2.symm
  have hg_anti : StrictAntiOn g (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun s hs ↦ ?_
    · intro s hs
      have hsne : s ≠ 0 := ne_of_gt hs
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun x ↦ Real.exp (-x ^ 2)) s :=
        Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 2).neg
      have h2 : ContinuousAt (fun x ↦ (1 - 8 * x ^ 2) / x ^ 3 * Real.exp (x ^ 2)) s :=
        ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).div
          (continuousAt_id.pow 3) (pow_ne_zero 3 hsne)).mul
          (Real.continuous_exp.continuousAt.comp (continuousAt_id.pow 2))
      exact h1.add h2
    · rw [interior_Ioi] at hs
      have hsne : s ≠ 0 := ne_of_gt hs
      have hd1 : HasDerivAt (fun x ↦ Real.exp (-x ^ 2)) (Real.exp (-s ^ 2) * (-2 * s)) s := by
        have h := (Real.hasDerivAt_exp (-s ^ 2)).comp s (hasDerivAt_pow 2 s).neg
        simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using h
      have hd2 : HasDerivAt (fun x ↦ (1 - 8 * x ^ 2) / x ^ 3 * Real.exp (x ^ 2))
          (((-16 * s * s ^ 3 - (1 - 8 * s ^ 2) * (3 * s ^ 2)) / (s ^ 3) ^ 2) * Real.exp (s ^ 2) +
            (1 - 8 * s ^ 2) / s ^ 3 * (Real.exp (s ^ 2) * (2 * s))) s := by
        have hnum : HasDerivAt (fun x ↦ 1 - 8 * x ^ 2) (-16 * s) s := by
          convert ((hasDerivAt_pow 2 s).const_mul 8).const_sub 1 using 1
          ring
        have hden : HasDerivAt (fun x ↦ x ^ 3) (3 * s ^ 2) s := by
          simpa using hasDerivAt_pow 3 s
        have hexp : HasDerivAt (fun x ↦ Real.exp (x ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s := by
          have h := (Real.hasDerivAt_exp (s ^ 2)).comp s (hasDerivAt_pow 2 s)
          simpa [Function.comp_def] using h
        exact (hnum.div hden (pow_ne_zero 3 hsne)).mul hexp
      have hg_deriv : HasDerivAt g
          (Real.exp (-s ^ 2) * (-2 * s) +
            (((-16 * s * s ^ 3 - (1 - 8 * s ^ 2) * (3 * s ^ 2)) / (s ^ 3) ^ 2) * Real.exp (s ^ 2) +
              (1 - 8 * s ^ 2) / s ^ 3 * (Real.exp (s ^ 2) * (2 * s)))) s :=
        hd1.add hd2
      rw [hg_deriv.deriv]
      have hsimp : Real.exp (-s ^ 2) * (-2 * s) +
          (((-16 * s * s ^ 3 - (1 - 8 * s ^ 2) * (3 * s ^ 2)) / (s ^ 3) ^ 2) * Real.exp (s ^ 2) +
            (1 - 8 * s ^ 2) / s ^ 3 * (Real.exp (s ^ 2) * (2 * s))) =
          -(2 * s * Real.exp (-s ^ 2) +
            (3 * (s⁻¹ ^ 2 - 5 / 3) ^ 2 + 23 / 3) * Real.exp (s ^ 2)) := by
        field_simp [hsne]
        ring
      rw [hsimp, neg_lt_zero]
      have hterm1 : 0 < 2 * s * Real.exp (-s ^ 2) :=
        mul_pos (mul_pos zero_lt_two hs) (Real.exp_pos _)
      have hterm2 : 0 < (3 * (s⁻¹ ^ 2 - 5 / 3) ^ 2 + 23 / 3) * Real.exp (s ^ 2) := by
        have hsq_nonneg : 0 ≤ 3 * (s⁻¹ ^ 2 - 5 / 3) ^ 2 := by positivity
        have hexp_pos : 0 < Real.exp (s ^ 2) := Real.exp_pos _
        nlinarith
      linarith
  have hlt := hg_anti hS₂_pos hS₁_pos hS₂_lt_S₁
  linarith

/-! ### Proposition 4.3 and Example 4.3 -/

/-- Proposition 4.3 (`\label{p3}`, pointwise at $t \in \mathbb{R}$):
if $b_1(t) \neq 0$, $z(t) \neq 0$, $b_1$, $z$, and $D_F^\alpha z$ are $F^\alpha$-derivable at $t$,
and $D_F^{2\alpha} z(t) = (D_F^\alpha b_1(t) / b_1(t) + a_1(t)) D_F^\alpha z(t) -
b_1(t) c_1(t) z(t)$, then $y(t) = -D_F^\alpha z(t) / (b_1(t) z(t))$ has $F^\alpha$-derivative at
$t$ satisfying the RFDE `\eqref{R333}` at $t$. -/
theorem rfde_at_of_secondOrderLinear {F : Set ℝ} {α a b p t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b)
    {a₁ b₁ c₁ z : ℝ → ℝ}
    (hb_ne : b₁ t ≠ 0) (hz_ne : z t ≠ 0)
    (hb_deriv : HasFractalDerivAt F α p a b b₁ t (fractalDeriv F α p a b b₁ t))
    (hz_deriv : HasFractalDerivAt F α p a b z t (fractalDeriv F α p a b z t))
    (hdz_deriv : HasFractalDerivAt F α p a b (fractalDeriv F α p a b z) t
      (fractalDeriv2 F α p a b z t))
    (hz_eq : fractalDeriv2 F α p a b z t =
      (fractalDeriv F α p a b b₁ t / b₁ t + a₁ t) * fractalDeriv F α p a b z t -
        b₁ t * c₁ t * z t) :
    HasFractalDerivAt F α p a b (fun s ↦ -(fractalDeriv F α p a b z s / (b₁ s * z s))) t
        (-((b₁ t * z t) * fractalDeriv2 F α p a b z t -
          fractalDeriv F α p a b z t *
            (b₁ t * fractalDeriv F α p a b z t + z t * fractalDeriv F α p a b b₁ t)) /
          (b₁ t * z t) ^ 2) ∧
      fractalDeriv F α p a b (fun s ↦ -(fractalDeriv F α p a b z s / (b₁ s * z s))) t =
        a₁ t * (-(fractalDeriv F α p a b z t / (b₁ t * z t))) +
          b₁ t * (-(fractalDeriv F α p a b z t / (b₁ t * z t))) ^ 2 + c₁ t := by
  have hbz_deriv := hb_deriv.mul hF hp hz_deriv
  have hbz_ne : b₁ t * z t ≠ 0 := mul_ne_zero hb_ne hz_ne
  have hy_deriv : HasFractalDerivAt F α p a b
      (fun s ↦ -(fractalDeriv F α p a b z s / (b₁ s * z s))) t
      (-((b₁ t * z t) * fractalDeriv2 F α p a b z t -
        fractalDeriv F α p a b z t *
          (b₁ t * fractalDeriv F α p a b z t + z t * fractalDeriv F α p a b b₁ t)) /
        (b₁ t * z t) ^ 2) := by
    convert (hdz_deriv.div hF hp hbz_deriv hbz_ne).neg using 1
    ring
  refine ⟨hy_deriv, ?_⟩
  rw [hy_deriv.fractalDeriv_eq hF hp, hz_eq]
  field_simp [hb_ne, hz_ne]
  ring

/-- Proposition 4.3: if $b_1(t) > 0$ on
$F \cap [a, b]$ with $b_1$ $F^\alpha$-derivable on $[a, b]$, and $z$ is a nonvanishing solution of
the second-order fractal differential equation `\eqref{eee2}` on $F \cap [a, b]$, then
$y(t) = -D_F^\alpha z(t) / (b_1(t) z(t))$ solves the RFDE `\eqref{R333}` on $F \cap [a, b]$. -/
theorem rfde_of_secondOrderLinear {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {a₁ b₁ c₁ z : ℝ → ℝ}
    (hb_pos : ∀ t ∈ F ∩ Icc a b, 0 < b₁ t)
    (hb_deriv : IsFractalDerivableOn F α p a b b₁)
    (hz_deriv : IsFractalDerivableOn F α p a b z)
    (hdz_deriv : IsFractalDerivableOn F α p a b (fractalDeriv F α p a b z))
    (hz_ne : ∀ t ∈ F ∩ Icc a b, z t ≠ 0)
    (hz_eq : ∀ t ∈ F ∩ Icc a b,
      fractalDeriv2 F α p a b z t =
        (fractalDeriv F α p a b b₁ t / b₁ t + a₁ t) * fractalDeriv F α p a b z t -
          b₁ t * c₁ t * z t) :
    IsRFDESolution F α p a b a₁ b₁ c₁
      (fun t ↦ -(fractalDeriv F α p a b z t / (b₁ t * z t))) := by
  have hpt : ∀ t ∈ F ∩ Icc a b,
      HasFractalDerivAt F α p a b (fun s ↦ -(fractalDeriv F α p a b z s / (b₁ s * z s))) t
          (-((b₁ t * z t) * fractalDeriv2 F α p a b z t -
            fractalDeriv F α p a b z t *
              (b₁ t * fractalDeriv F α p a b z t + z t * fractalDeriv F α p a b b₁ t)) /
            (b₁ t * z t) ^ 2) ∧
        fractalDeriv F α p a b (fun s ↦ -(fractalDeriv F α p a b z s / (b₁ s * z s))) t =
          a₁ t * (-(fractalDeriv F α p a b z t / (b₁ t * z t))) +
            b₁ t * (-(fractalDeriv F α p a b z t / (b₁ t * z t))) ^ 2 + c₁ t := by
    intro t ht
    have hdz_t : HasFractalDerivAt F α p a b (fractalDeriv F α p a b z) t
        (fractalDeriv2 F α p a b z t) := by
      rw [fractalDeriv2_def]
      exact hdz_deriv.hasFractalDerivAt hF hp ht.2
    exact rfde_at_of_secondOrderLinear hF hp (hb_pos t ht).ne' (hz_ne t ht)
      (hb_deriv.hasFractalDerivAt hF hp ht.2)
      (hz_deriv.hasFractalDerivAt hF hp ht.2)
      hdz_t (hz_eq t ht)
  exact ⟨isFractalDerivableOn_of_mem fun t ht ↦ (hpt t ht).1, fun t ht ↦ (hpt t ht).2⟩

/-! ### Example 4.3 on the Ternary Cantor Set -/

/-- Equation `\eqref{e6}`: general solution
$z(t) = c_1 \cos(S_C^\alpha(t)) + c_2 \sin(S_C^\alpha(t))$ of the second-order homogeneous
fractal differential equation $D_C^{2\alpha} z(t) + z(t) = 0$ on the ternary Cantor set $C$
($\alpha = \log 2 / \log 3$, $p = 0$). -/
noncomputable def example4_3_z (c₁ c₂ t : ℝ) : ℝ :=
  c₁ * Real.cos (staircase cantorSet cantorDim 0 t) +
    c₂ * Real.sin (staircase cantorSet cantorDim 0 t)

/-- Unfolding lemma for `example4_3_z`. -/
theorem example4_3_z_def (c₁ c₂ t : ℝ) :
    example4_3_z c₁ c₂ t =
      c₁ * Real.cos (staircase cantorSet cantorDim 0 t) +
        c₂ * Real.sin (staircase cantorSet cantorDim 0 t) := by
  rfl

/-- Example 4.3 (`\label{e5}`–`\label{e7}`): on the ternary Cantor set $C$, `example4_3_z c₁ c₂`
is $F^\alpha$-derivable on $[0, 1]$ and $F$-continuous on $C \cap [0, 1]$, its first
$F^\alpha$-derivative equals $-c_1 \sin(S_C^\alpha(t)) + c_2 \cos(S_C^\alpha(t))$ on
$C \cap [0, 1]$, and $D_C^{2\alpha} z(t) + z(t) = 0$ for all $t \in C \cap [0, 1]$. -/
theorem example4_3_z_sol (c₁ c₂ : ℝ) :
    IsFractalDerivableOn cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) ∧
      IsFContinuousOnIcc cantorSet 0 1 (example4_3_z c₁ c₂) ∧
      IsFractalDerivableOn cantorSet cantorDim 0 0 1
        (fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂)) ∧
      (∀ t ∈ cantorSet ∩ Icc 0 1,
        fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) t =
          -c₁ * Real.sin (staircase cantorSet cantorDim 0 t) +
            c₂ * Real.cos (staircase cantorSet cantorDim 0 t)) ∧
      (∀ t ∈ cantorSet ∩ Icc 0 1,
        fractalDeriv2 cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) t +
          example4_3_z c₁ c₂ t = 0) := by
  have hF := isAlphaPerfectOn_cantorSet
  have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let w : ℝ → ℝ := fun t ↦
    -c₁ * Real.sin (staircase cantorSet cantorDim 0 t) +
      c₂ * Real.cos (staircase cantorSet cantorDim 0 t)
  have hz_at : ∀ t ∈ Icc 0 1,
      HasFractalDerivAt cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) t
        (w t * charFun cantorSet 0 1 t) := by
    intro t _
    have hcos : HasDerivAt (fun x ↦ c₁ * Real.cos x)
        (c₁ * (-Real.sin (staircase cantorSet cantorDim 0 t)))
        (staircase cantorSet cantorDim 0 t) :=
      (Real.hasDerivAt_cos _).const_mul c₁
    have hsin : HasDerivAt (fun x ↦ c₂ * Real.sin x)
        (c₂ * Real.cos (staircase cantorSet cantorDim 0 t))
        (staircase cantorSet cantorDim 0 t) :=
      (Real.hasDerivAt_sin _).const_mul c₂
    have hfd := hasFractalDerivAt_comp_staircase hF hp (hcos.add hsin)
    convert hfd using 1
    · ext s
      rfl
    · dsimp only [w]
      ring
  have hz_deriv : IsFractalDerivableOn cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) := by
    rw [isFractalDerivableOn_def]
    exact fun t ht ↦ ⟨w t * charFun cantorSet 0 1 t, hz_at t ht⟩
  have hz_cont : IsFContinuousOnIcc cantorSet 0 1 (example4_3_z c₁ c₂) := by
    refine continuousOn_imp_isFContinuousOnIcc cantorSet ?_
    have hS := continuousOn_staircase hF hp
    exact (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hS)).add
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hS))
  have hdz_eq_w : ∀ t ∈ cantorSet ∩ Icc 0 1,
      fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂) t = w t := by
    intro t ht
    rw [(hz_at t ht.2).fractalDeriv_eq hF hp, charFun_of_mem ht, mul_one]
  have hw_at : ∀ t ∈ cantorSet ∩ Icc 0 1,
      HasFractalDerivAt cantorSet cantorDim 0 0 1 w t (-example4_3_z c₁ c₂ t) := by
    intro t ht
    have hsin : HasDerivAt (fun x ↦ -c₁ * Real.sin x)
        (-c₁ * Real.cos (staircase cantorSet cantorDim 0 t))
        (staircase cantorSet cantorDim 0 t) :=
      (Real.hasDerivAt_sin _).const_mul (-c₁)
    have hcos : HasDerivAt (fun x ↦ c₂ * Real.cos x)
        (c₂ * (-Real.sin (staircase cantorSet cantorDim 0 t)))
        (staircase cantorSet cantorDim 0 t) :=
      (Real.hasDerivAt_cos _).const_mul c₂
    have hfd := hasFractalDerivAt_comp_staircase hF hp (hsin.add hcos)
    rw [charFun_of_mem ht, mul_one] at hfd
    convert hfd using 1
    · ext s
      rfl
    · simp only [example4_3_z_def]
      ring
  have hdz_at : ∀ t ∈ cantorSet ∩ Icc 0 1,
      HasFractalDerivAt cantorSet cantorDim 0 0 1
        (fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂)) t
        (-example4_3_z c₁ c₂ t) :=
    fun t ht ↦ (hw_at t ht).congr_on_fractal (fun s hs ↦ (hdz_eq_w s hs).symm) ht
  have hdz_deriv : IsFractalDerivableOn cantorSet cantorDim 0 0 1
      (fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z c₁ c₂)) :=
    isFractalDerivableOn_of_mem hdz_at
  refine ⟨hz_deriv, hz_cont, hdz_deriv, hdz_eq_w, fun t ht ↦ ?_⟩
  rw [fractalDeriv2_def, (hdz_at t ht).fractalDeriv_eq hF hp]
  ring

/-- Example 4.3: on the ternary Cantor set $C$,
$$y(t) = \frac{\sin(S_C^\alpha(t)) - c \cos(S_C^\alpha(t))}
{(S_C^\alpha(t))^3 (\cos(S_C^\alpha(t)) + c \sin(S_C^\alpha(t)))}$$
solves the RFDE
$$D_C^\alpha y(t) = -\frac{3}{S_C^\alpha(t)} y(t) + (S_C^\alpha(t))^3 y^2(t) +
\frac{1}{(S_C^\alpha(t))^3}$$
at every $t \in C \cap (0, 1]$ where $\cos(S_C^\alpha(t)) + c \sin(S_C^\alpha(t)) \neq 0$. -/
theorem example4_3_sol_at {c t : ℝ} (ht : t ∈ cantorSet ∩ Ioc 0 1)
    (hden : Real.cos (staircase cantorSet cantorDim 0 t) +
      c * Real.sin (staircase cantorSet cantorDim 0 t) ≠ 0) :
    fractalDeriv cantorSet cantorDim 0 0 1
        (fun s ↦ (Real.sin (staircase cantorSet cantorDim 0 s) -
            c * Real.cos (staircase cantorSet cantorDim 0 s)) /
          ((staircase cantorSet cantorDim 0 s) ^ 3 *
            (Real.cos (staircase cantorSet cantorDim 0 s) +
              c * Real.sin (staircase cantorSet cantorDim 0 s)))) t =
      (-3 / staircase cantorSet cantorDim 0 t) *
          ((Real.sin (staircase cantorSet cantorDim 0 t) -
              c * Real.cos (staircase cantorSet cantorDim 0 t)) /
            ((staircase cantorSet cantorDim 0 t) ^ 3 *
              (Real.cos (staircase cantorSet cantorDim 0 t) +
                c * Real.sin (staircase cantorSet cantorDim 0 t)))) +
        (staircase cantorSet cantorDim 0 t) ^ 3 *
          ((Real.sin (staircase cantorSet cantorDim 0 t) -
              c * Real.cos (staircase cantorSet cantorDim 0 t)) /
            ((staircase cantorSet cantorDim 0 t) ^ 3 *
              (Real.cos (staircase cantorSet cantorDim 0 t) +
                c * Real.sin (staircase cantorSet cantorDim 0 t)))) ^ 2 +
        1 / (staircase cantorSet cantorDim 0 t) ^ 3 := by
  have hF := isAlphaPerfectOn_cantorSet
  have hp : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ht_icc : t ∈ cantorSet ∩ Icc 0 1 := ⟨ht.1, Ioc_subset_Icc_self ht.2⟩
  have hSpos : 0 < staircase cantorSet cantorDim 0 t := staircase_cantorSet_pos_of_mem_Ioc ht
  have hSne : staircase cantorSet cantorDim 0 t ≠ 0 := hSpos.ne'
  let b₁ : ℝ → ℝ := fun s ↦ (staircase cantorSet cantorDim 0 s) ^ 3
  have hb_at : HasFractalDerivAt cantorSet cantorDim 0 0 1 b₁ t
      (3 * (staircase cantorSet cantorDim 0 t) ^ 2) := by
    have hfd := (hasFractalDerivAt_staircase_of_mem (α := cantorDim) (p := 0) ht_icc).pow hF hp 3
    convert hfd using 1
    ring
  obtain ⟨hz_deriv, _, hdz_deriv, hdz_eq, hz_eq2⟩ := example4_3_z_sol 1 c
  have hz_ne : example4_3_z 1 c t ≠ 0 := by
    simp only [example4_3_z_def]
    simpa [one_mul] using hden
  have hdz_t : HasFractalDerivAt cantorSet cantorDim 0 0 1
      (fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z 1 c)) t
      (fractalDeriv2 cantorSet cantorDim 0 0 1 (example4_3_z 1 c) t) := by
    rw [fractalDeriv2_def]
    exact hdz_deriv.hasFractalDerivAt hF hp ht_icc.2
  have hz_ode : fractalDeriv2 cantorSet cantorDim 0 0 1 (example4_3_z 1 c) t =
      (fractalDeriv cantorSet cantorDim 0 0 1 b₁ t / b₁ t +
          (-3 / staircase cantorSet cantorDim 0 t)) *
        fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z 1 c) t -
        b₁ t * (1 / (staircase cantorSet cantorDim 0 t) ^ 3) * example4_3_z 1 c t := by
    have h2 := hz_eq2 t ht_icc
    have hb_eq : b₁ t = (staircase cantorSet cantorDim 0 t) ^ 3 := rfl
    rw [hb_at.fractalDeriv_eq hF hp, hb_eq]
    have hcoeff : 3 * (staircase cantorSet cantorDim 0 t) ^ 2 /
        (staircase cantorSet cantorDim 0 t) ^ 3 +
        -3 / staircase cantorSet cantorDim 0 t = 0 := by
      field_simp [hSne]
      ring
    have hprod : (staircase cantorSet cantorDim 0 t) ^ 3 *
        (1 / (staircase cantorSet cantorDim 0 t) ^ 3) *
        example4_3_z 1 c t = example4_3_z 1 c t := by
      field_simp [hSne]
    rw [hcoeff, zero_mul, zero_sub, hprod]
    linarith
  have hprop := rfde_at_of_secondOrderLinear
    (a₁ := fun s ↦ -3 / staircase cantorSet cantorDim 0 s)
    (b₁ := b₁)
    (c₁ := fun s ↦ 1 / (staircase cantorSet cantorDim 0 s) ^ 3)
    (z := example4_3_z 1 c)
    hF hp (pow_ne_zero 3 hSne) hz_ne
    (by rw [hb_at.fractalDeriv_eq hF hp]; exact hb_at)
    (hz_deriv.hasFractalDerivAt hF hp ht_icc.2)
    hdz_t hz_ode
  have hfun_eq : ∀ s ∈ cantorSet ∩ Icc 0 1,
      -(fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z 1 c) s /
        (b₁ s * example4_3_z 1 c s)) =
      (Real.sin (staircase cantorSet cantorDim 0 s) -
          c * Real.cos (staircase cantorSet cantorDim 0 s)) /
        ((staircase cantorSet cantorDim 0 s) ^ 3 *
          (Real.cos (staircase cantorSet cantorDim 0 s) +
            c * Real.sin (staircase cantorSet cantorDim 0 s))) := by
    intro s hs
    rw [hdz_eq s hs]
    simp only [b₁, example4_3_z_def]
    ring
  have hderiv_congr :
      fractalDeriv cantorSet cantorDim 0 0 1
          (fun s ↦ -(fractalDeriv cantorSet cantorDim 0 0 1 (example4_3_z 1 c) s /
            (b₁ s * example4_3_z 1 c s))) t =
        fractalDeriv cantorSet cantorDim 0 0 1
          (fun s ↦ (Real.sin (staircase cantorSet cantorDim 0 s) -
              c * Real.cos (staircase cantorSet cantorDim 0 s)) /
            ((staircase cantorSet cantorDim 0 s) ^ 3 *
              (Real.cos (staircase cantorSet cantorDim 0 s) +
                c * Real.sin (staircase cantorSet cantorDim 0 s)))) t :=
    (hprop.1.fractalDeriv_eq hF hp).trans
      ((hprop.1.congr_on_fractal hfun_eq ht_icc).fractalDeriv_eq hF hp).symm
  rw [← hderiv_congr, hprop.2, hfun_eq t ht_icc]

end Papers.arxiv_2511_00036
