module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Wei Chou, Ying-Chieh Lin, Naoki Tsuge,
   "Local Existence of a Classical Solution for Quasi-Linear Hyperbolic Systems",
   arXiv:2501.09346, https://arxiv.org/abs/2501.09346. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_09346/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Definitions, Domain of Determinacy, and Step 1 Majorant Setup (`arXiv:2501.09346`)

This module formalizes the geometric, algebraic, and analytical setup of
Shih-Wei Chou, Ying-Chieh Lin, and Naoki Tsuge, *"Local Existence of a Classical Solution for
Quasi-Linear Hyperbolic Systems"* (`arXiv:2501.09346`):

1. **Trapezoidal domain of determinacy** (`domainD`, Eq. (3) `\label{D}`) and horizontal time slices
   (`sliceX`), together with compactness, convexity, non-empty interior, `UniqueDiffOn`, and
   L-shaped horizontal/vertical segment invariance.
2. **Quasilinear hyperbolic system** (Eq. (1) `\label{quasilinear}`) with diagonal matrix
   `diagMatrix`, initial data (Eq. (2) `\label{ID}`), standing regularity hypothesis `AssumptionA`,
   classical solution predicate `IsClassicalSolutionOn`, and decoupled semilinear iteration problem
   `IsSemilinearIterateSolutionOn` (Eq. `(4)_\nu` `\label{def-u}`).
3. **Step 1 constants and Riccati majorant ODE** (`main.tex` lines 107–146): initial data bound
   `constC0` (Eq. (5) `\label{C0}`), explicit solution `majorantYBar` of the majorant ODE
   $Y' = C_2 (1 + n Y)^2$, $Y(0) = C_1$, and short-time horizon selection satisfying
   $\int_0^T n \bar{Y}(t) \, dt \le 1$ (Eq. (9) `\label{delta}`).
-/

public section

open Set Filter Topology MeasureTheory
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2501_09346

/-! ## 1. Trapezoidal Domain of Determinacy -/

/-- Horizontal spatial slice $[a + \Lambda t, b - \Lambda t]$ of the domain of determinacy at time
$t$. -/
def sliceX (a b Λ t : ℝ) : Set ℝ :=
  Icc (a + Λ * t) (b - Λ * t)

/-- Defining equality for `sliceX`. -/
theorem sliceX_def (a b Λ t : ℝ) :
    sliceX a b Λ t = Icc (a + Λ * t) (b - Λ * t) := by rfl

/-- Membership in `sliceX a b Λ t`. -/
@[simp, grind =]
theorem mem_sliceX_iff {a b Λ t x : ℝ} :
    x ∈ sliceX a b Λ t ↔ a + Λ * t ≤ x ∧ x ≤ b - Λ * t := by
  rfl

/-- At $t = 0$, the spatial slice is $[a, b]$. -/
@[simp, grind =]
theorem sliceX_zero (a b Λ : ℝ) :
    sliceX a b Λ 0 = Icc a b := by
  simp [sliceX_def]

/-- For $\Lambda \ge 0$, spatial slices shrink monotonically as time $t$ increases. -/
theorem sliceX_anti_time {a b Λ s t : ℝ} (hΛ : 0 ≤ Λ) (hst : s ≤ t) :
    sliceX a b Λ t ⊆ sliceX a b Λ s := by
  intro x hx
  rw [mem_sliceX_iff] at hx ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- Spatial slice is compact. -/
theorem isCompact_sliceX (a b Λ t : ℝ) : IsCompact (sliceX a b Λ t) := by
  rw [sliceX_def]
  exact isCompact_Icc

/-- Spatial slice is convex. -/
theorem convex_sliceX (a b Λ t : ℝ) : Convex ℝ (sliceX a b Λ t) := by
  rw [sliceX_def]
  exact convex_Icc _ _

/-- Spatial slice is nonempty whenever $a + \Lambda t \le b - \Lambda t$. -/
theorem nonempty_sliceX {a b Λ t : ℝ} (ht : a + Λ * t ≤ b - Λ * t) :
    (sliceX a b Λ t).Nonempty := by
  rw [sliceX_def]
  exact nonempty_Icc.mpr ht

/-- Trapezoidal domain of determinacy (`main.tex` Eq. (3) `\label{D}`):
$\mathcal{D}_{\Lambda, T} := \{(x, t) \in \mathbb{R} \times \mathbb{R} :
t \in [0, T],\; a + \Lambda t \le x \le b - \Lambda t\}$. -/
def domainD (a b Λ T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 ∈ sliceX a b Λ p.2}

/-- Defining equality for `domainD`. -/
theorem domainD_def (a b Λ T : ℝ) :
    domainD a b Λ T = {p : ℝ × ℝ | p.2 ∈ Icc 0 T ∧ p.1 ∈ sliceX a b Λ p.2} := by rfl

/-- Membership characterization for `domainD`. -/
@[simp, grind =]
theorem mem_domainD_iff {a b Λ T : ℝ} {p : ℝ × ℝ} :
    p ∈ domainD a b Λ T ↔
      (0 ≤ p.2 ∧ p.2 ≤ T) ∧ (a + Λ * p.2 ≤ p.1 ∧ p.1 ≤ b - Λ * p.2) := by
  rfl

/-- At $t = 0$, $(x, 0) \in \mathcal{D}_{\Lambda, T}$ iff $0 \le T$ and $x \in [a, b]$. -/
theorem mem_domainD_zero_iff {a b Λ T x : ℝ} (hT : 0 ≤ T) :
    (x, (0 : ℝ)) ∈ domainD a b Λ T ↔ x ∈ Icc a b := by
  simp [hT]

/-- For $\Lambda \ge 0$, any point $(x, t) \in \mathcal{D}_{\Lambda, T}$ projects vertically down to
$(x, s) \in \mathcal{D}_{\Lambda, T}$ for all $s \in [0, t]$. -/
theorem mem_domainD_of_time_le {a b Λ T x s t : ℝ} (hΛ : 0 ≤ Λ)
    (hp : (x, t) ∈ domainD a b Λ T) (hs : s ∈ Icc 0 t) :
    (x, s) ∈ domainD a b Λ T := by
  rw [mem_domainD_iff] at hp ⊢
  refine ⟨⟨hs.1, hs.2.trans hp.1.2⟩, ?_⟩
  exact sliceX_anti_time hΛ hs.2 hp.2

/-- Every point $(x, t) \in \mathcal{D}_{\Lambda, T}$ with $\Lambda \ge 0$ satisfies
$x \in [a, b]$. -/
theorem fst_mem_Icc_of_mem_domainD {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) {p : ℝ × ℝ}
    (hp : p ∈ domainD a b Λ T) : p.1 ∈ Icc a b := by
  have h0 := mem_domainD_of_time_le hΛ hp ⟨le_rfl, (mem_domainD_iff.mp hp).1.1⟩
  simpa using (mem_domainD_iff.mp h0).2

/-- For $t \in [0, T]$ and $2 \Lambda T \le b - a$ with $\Lambda \ge 0$, the spatial slice
`sliceX a b Λ t` is nonempty ($a + \Lambda t \le b - \Lambda t$). -/
theorem nonempty_sliceX_of_mem_Icc {a b Λ T t : ℝ} (hΛ : 0 ≤ Λ) (hΛT : 2 * Λ * T ≤ b - a)
    (ht : t ∈ Icc 0 T) : (sliceX a b Λ t).Nonempty :=
  nonempty_sliceX (by nlinarith [ht.1, ht.2])

/-- The trapezoidal domain $\mathcal{D}_{\Lambda, T}$ is closed in
$\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_domainD (a b Λ T : ℝ) : IsClosed (domainD a b Λ T) := by
  rw [domainD_def]
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ T} := isClosed_le continuous_snd continuous_const
  have h3 : IsClosed {p : ℝ × ℝ | a + Λ * p.2 ≤ p.1} :=
    isClosed_le (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst
  have h4 : IsClosed {p : ℝ × ℝ | p.1 ≤ b - Λ * p.2} :=
    isClosed_le continuous_fst (continuous_const.sub (continuous_const.mul continuous_snd))
  exact (h1.inter h2).inter (h3.inter h4)

/-- For $\Lambda \ge 0$, $\mathcal{D}_{\Lambda, T}$ is contained in the rectangle
$[a, b] \times [0, T]$. -/
theorem domainD_subset_box {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) :
    domainD a b Λ T ⊆ Icc a b ×ˢ Icc 0 T := by
  intro p hp
  exact ⟨fst_mem_Icc_of_mem_domainD hΛ hp, (mem_domainD_iff.mp hp).1⟩

/-- For $\Lambda \ge 0$, $\mathcal{D}_{\Lambda, T}$ is compact. -/
theorem isCompact_domainD {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) :
    IsCompact (domainD a b Λ T) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_domainD a b Λ T) (domainD_subset_box hΛ)

/-- The trapezoidal domain $\mathcal{D}_{\Lambda, T}$ is convex. -/
theorem convex_domainD (a b Λ T : ℝ) : Convex ℝ (domainD a b Λ T) := by
  intro p hp q hq u v hu hv huv
  rw [mem_domainD_iff] at hp hq ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨⟨by nlinarith, ?_⟩, ⟨?_, ?_⟩⟩
  · calc u * p.2 + v * q.2 ≤ u * T + v * T := by nlinarith
      _ = (u + v) * T := by ring
      _ = T := by rw [huv, one_mul]
  · calc a + Λ * (u * p.2 + v * q.2)
      _ = (u + v) * a + Λ * (u * p.2 + v * q.2) := by rw [huv, one_mul]
      _ = u * (a + Λ * p.2) + v * (a + Λ * q.2) := by ring
      _ ≤ u * p.1 + v * q.1 := by nlinarith
  · calc u * p.1 + v * q.1
      _ ≤ u * (b - Λ * p.2) + v * (b - Λ * q.2) := by nlinarith
      _ = (u + v) * b - Λ * (u * p.2 + v * q.2) := by ring
      _ = b - Λ * (u * p.2 + v * q.2) := by rw [huv, one_mul]

/-- The open trapezoid is contained in the interior of $\mathcal{D}_{\Lambda, T}$. -/
theorem openTrapezoid_subset_interior_domainD (a b Λ T : ℝ) :
    {p : ℝ × ℝ | (0 < p.2 ∧ p.2 < T) ∧ (a + Λ * p.2 < p.1 ∧ p.1 < b - Λ * p.2)} ⊆
      interior (domainD a b Λ T) := by
  refine interior_maximal (fun p hp ↦ ?_) ?_
  · rw [mem_domainD_iff]
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  · have h1 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have h2 : IsOpen {p : ℝ × ℝ | p.2 < T} := isOpen_lt continuous_snd continuous_const
    have h3 : IsOpen {p : ℝ × ℝ | a + Λ * p.2 < p.1} :=
      isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst
    have h4 : IsOpen {p : ℝ × ℝ | p.1 < b - Λ * p.2} :=
      isOpen_lt continuous_fst
        (continuous_const.sub (continuous_const.mul continuous_snd))
    exact (h1.inter h2).inter (h3.inter h4)

/-- When $0 < T$ and $2 \Lambda T < b - a$ with $\Lambda \ge 0$, the interior of
$\mathcal{D}_{\Lambda, T}$ is nonempty. -/
theorem interior_domainD_nonempty {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 < T)
    (hΛT : 2 * Λ * T < b - a) : (interior (domainD a b Λ T)).Nonempty := by
  refine ⟨((a + b) / 2, T / 2), openTrapezoid_subset_interior_domainD a b Λ T ?_⟩
  refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- When $0 < T$ and $2 \Lambda T < b - a$ with $\Lambda \ge 0$, $\mathcal{D}_{\Lambda, T}$ has
unique differentials (`UniqueDiffOn ℝ`). -/
theorem uniqueDiffOn_domainD {a b Λ T : ℝ} (hΛ : 0 ≤ Λ) (hT : 0 < T)
    (hΛT : 2 * Λ * T < b - a) : UniqueDiffOn ℝ (domainD a b Λ T) :=
  uniqueDiffOn_convex (convex_domainD a b Λ T) (interior_domainD_nonempty hΛ hT hΛT)

/-! ## 2. Vector Norm Helpers & Partial Derivatives -/

/-- The $\ell_1$ norm $\sum_{i=1}^n |v_i|$ of a vector $v : \mathrm{Fin}\, n \to \mathbb{R}$. -/
def vecL1Norm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, |v i|

/-- Defining equality for `vecL1Norm`. -/
theorem vecL1Norm_def {n : ℕ} (v : Fin n → ℝ) :
    vecL1Norm v = ∑ i : Fin n, |v i| := by rfl

/-- Nonnegativity of `vecL1Norm`. -/
theorem vecL1Norm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Each component of $v : \mathrm{Fin}\, n \to \mathbb{R}$ is bounded by the sup norm `‖v‖` and the
$\ell_1$ norm `vecL1Norm v`. -/
theorem abs_apply_le_norm_and_vecL1Norm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ ‖v‖ ∧ |v i| ≤ vecL1Norm v := by
  refine ⟨by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i, ?_⟩
  rw [vecL1Norm_def]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

/-- The $\ell_1$ norm is bounded by $n \cdot \|v\|$. -/
theorem vecL1Norm_le_nat_mul_norm {n : ℕ} (v : Fin n → ℝ) :
    vecL1Norm v ≤ (n : ℝ) * ‖v‖ := by
  calc vecL1Norm v = ∑ i : Fin n, |v i| := by rfl
    _ ≤ ∑ _ : Fin n, ‖v‖ := Finset.sum_le_sum fun i _ ↦ (abs_apply_le_norm_and_vecL1Norm v i).1
    _ = (n : ℝ) * ‖v‖ := by simp

/-- Standard dot product $\sum_{j=1}^n v_j w_j$ on $\mathrm{Fin}\, n \to \mathbb{R}$. -/
def dotVec {n : ℕ} (v w : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, v j * w j

/-- Defining equality for `dotVec`. -/
theorem dotVec_def {n : ℕ} (v w : Fin n → ℝ) :
    dotVec v w = ∑ j : Fin n, v j * w j := by rfl

/-- Cauchy–Schwarz / $\ell_\infty$-$\ell_1$ bound on `dotVec`:
$|v \cdot w| \le \|v\| \cdot (n \|w\|)$. -/
theorem abs_dotVec_le {n : ℕ} (v w : Fin n → ℝ) :
    |dotVec v w| ≤ ‖v‖ * ((n : ℝ) * ‖w‖) := by
  rw [dotVec_def]
  calc |∑ j : Fin n, v j * w j|
    _ ≤ ∑ j : Fin n, |v j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |v j| * |w j| := by simp only [abs_mul]
    _ ≤ ∑ _ : Fin n, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (abs_apply_le_norm_and_vecL1Norm v j).1
          (abs_apply_le_norm_and_vecL1Norm w j).1 (abs_nonneg _) (norm_nonneg _)
    _ = ‖v‖ * ((n : ℝ) * ‖w‖) := by simp [mul_left_comm]

/-- Bilinear difference decomposition for `dotVec`:
$v_1 \cdot w_1 - v_2 \cdot w_2 = (v_1 - v_2) \cdot w_1 + v_2 \cdot (w_1 - w_2)$. -/
theorem dotVec_sub_dotVec {n : ℕ} (v₁ v₂ w₁ w₂ : Fin n → ℝ) :
    dotVec v₁ w₁ - dotVec v₂ w₂ = dotVec (v₁ - v₂) w₁ + dotVec v₂ (w₁ - w₂) := by
  simp only [dotVec_def, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial derivative with respect to $x$ of $f : \mathbb{R} \to \mathbb{R} \to (\mathrm{Fin}\, n
\to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def partialX {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) : ℝ :=
  deriv (fun y ↦ f y t u) x

/-- Defining equality for `partialX`. -/
theorem partialX_def {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ) (u : Fin n → ℝ) :
    partialX f x t u = deriv (fun y ↦ f y t u) x := by rfl

/-- Partial derivative with respect to $t$ of $f : \mathbb{R} \to \mathbb{R} \to (\mathrm{Fin}\, n
\to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def partialT {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) : ℝ :=
  deriv (fun s ↦ f x s u) t

/-- Defining equality for `partialT`. -/
theorem partialT_def {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ) (u : Fin n → ℝ) :
    partialT f x t u = deriv (fun s ↦ f x s u) t := by rfl

/-- Gradient vector with respect to $u \in \mathbb{R}^n$ of $f : \mathbb{R} \to \mathbb{R} \to
(\mathrm{Fin}\, n \to \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def partialU {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ fderiv ℝ (fun w ↦ f x t w) u (Pi.single j 1)

/-- Defining equality for `partialU`. -/
theorem partialU_def {n : ℕ} (f : ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) (j : Fin n) :
    partialU f x t u j = fderiv ℝ (fun w ↦ f x t w) u (Pi.single j 1) := by rfl

/-! ## 3. Quasilinear Hyperbolic System & Assumption (A) -/

/-- Diagonal matrix $\mathrm{diag}(\lambda_1(x,t,u), \dots, \lambda_n(x,t,u))$ (`main.tex`
lines 75–86). -/
def diagMatrix {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ lam i x t u)

/-- Defining equality for `diagMatrix`. -/
theorem diagMatrix_def {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ) (x t : ℝ)
    (u : Fin n → ℝ) :
    diagMatrix lam x t u = Matrix.diagonal (fun i ↦ lam i x t u) := by rfl

/-- Matrix-vector product of `diagMatrix` with $v : \mathrm{Fin}\, n \to \mathbb{R}$ is
componentwise multiplication by $\lambda_i(x, t, u)$. -/
@[simp, grind =]
theorem diagMatrix_mulVec_apply {n : ℕ} (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (x t : ℝ) (u v : Fin n → ℝ) (i : Fin n) :
    (diagMatrix lam x t u).mulVec v i = lam i x t u * v i := by
  simp [diagMatrix_def, Matrix.mulVec_diagonal]

/-- Standing Assumption (A) (`main.tex` lines 72–86):
$n \ge 1$, $a < b$, $\bar{u}$ is $C^1$, and $A(x, t, u) = \mathrm{diag}(\lambda_1(x,t,u), \dots,
\lambda_n(x,t,u))$ has $n$ distinct real eigenvalues, with $A$ and $h$ continuously differentiable
with respect to all variables $(x, t, u)$ and having locally Lipschitz first derivatives. -/
def AssumptionA {n : ℕ} (a b : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) : Prop :=
  0 < n ∧ a < b ∧ ContDiff ℝ 1 uBar ∧
  ∃ lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ,
    (∀ x t u, A x t u = diagMatrix lam x t u) ∧
    (∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Function.Injective (fun i ↦ lam i x t u)) ∧
    (∀ i : Fin n, ContDiff ℝ 1 (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam i p.1 p.2.1 p.2.2)) ∧
    (∀ i : Fin n, ContDiff ℝ 1 (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ h p.1 p.2.1 p.2.2 i)) ∧
    (∀ i : Fin n, LocallyLipschitz
      (fderiv ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam i p.1 p.2.1 p.2.2))) ∧
    (∀ i : Fin n, LocallyLipschitz
      (fderiv ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ h p.1 p.2.1 p.2.2 i)))

/-- Defining equality for `AssumptionA`. -/
theorem assumptionA_def {n : ℕ} (a b : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ)) :
    AssumptionA a b A h uBar =
      (0 < n ∧ a < b ∧ ContDiff ℝ 1 uBar ∧
      ∃ lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ,
        (∀ x t u, A x t u = diagMatrix lam x t u) ∧
        (∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, Function.Injective (fun i ↦ lam i x t u)) ∧
        (∀ i : Fin n, ContDiff ℝ 1 (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam i p.1 p.2.1 p.2.2)) ∧
        (∀ i : Fin n, ContDiff ℝ 1 (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ h p.1 p.2.1 p.2.2 i)) ∧
        (∀ i : Fin n, LocallyLipschitz
          (fderiv ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ lam i p.1 p.2.1 p.2.2))) ∧
        (∀ i : Fin n, LocallyLipschitz
          (fderiv ℝ (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ h p.1 p.2.1 p.2.2 i)))) := by rfl

/-- Classical solution of the quasilinear hyperbolic Cauchy problem (1)–(2)
(`main.tex` Eqs. `\label{quasilinear}`) on $\mathcal{D}_{\Lambda, T}$:
$u$ is $C^1$ on $\mathcal{D}_{\Lambda, T}$, satisfies $u(x, 0) = \bar{u}(x)$ for all $x \in [a, b]$,
and has continuous partial derivatives $u_x, u_t$ on $\mathcal{D}_{\Lambda, T}$ satisfying
$u_t + A(x, t, u) u_x = h(x, t, u)$ at every $(x, t) \in \mathcal{D}_{\Lambda, T}$. -/
def IsClassicalSolutionOn {n : ℕ} (a b Λ T : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ))
    (u : ℝ × ℝ → (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ 1 u (domainD a b Λ T) ∧
  (∀ x ∈ Icc a b, u (x, 0) = uBar x) ∧
  ∃ ux ut : ℝ × ℝ → (Fin n → ℝ),
    ContinuousOn ux (domainD a b Λ T) ∧
    ContinuousOn ut (domainD a b Λ T) ∧
    (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
      HasDerivWithinAt (fun y ↦ u (y, p.2) i) (ux p i) (sliceX a b Λ p.2) p.1 ∧
      HasDerivWithinAt (fun s ↦ u (p.1, s) i) (ut p i) (Icc 0 p.2) p.2) ∧
    (∀ p ∈ domainD a b Λ T,
      ut p + (A p.1 p.2 (u p)).mulVec (ux p) = h p.1 p.2 (u p))

/-- Defining equality for `IsClassicalSolutionOn`. -/
theorem isClassicalSolutionOn_def {n : ℕ} (a b Λ T : ℝ)
    (A : ℝ → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ))
    (u : ℝ × ℝ → (Fin n → ℝ)) :
    IsClassicalSolutionOn a b Λ T A h uBar u =
      (ContDiffOn ℝ 1 u (domainD a b Λ T) ∧
      (∀ x ∈ Icc a b, u (x, 0) = uBar x) ∧
      ∃ ux ut : ℝ × ℝ → (Fin n → ℝ),
        ContinuousOn ux (domainD a b Λ T) ∧
        ContinuousOn ut (domainD a b Λ T) ∧
        (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
          HasDerivWithinAt (fun y ↦ u (y, p.2) i) (ux p i) (sliceX a b Λ p.2) p.1 ∧
          HasDerivWithinAt (fun s ↦ u (p.1, s) i) (ut p i) (Icc 0 p.2) p.2) ∧
        (∀ p ∈ domainD a b Λ T,
          ut p + (A p.1 p.2 (u p)).mulVec (ux p) = h p.1 p.2 (u p))) := by rfl

/-- Classical solution of the decoupled semilinear iteration problem `(4)_\nu`
(`main.tex` Eq. `\label{def-u}`):
$u^{(\nu)}_{i, t} + \lambda_i(x, t, u^{(\nu-1)}) u^{(\nu)}_{i, x} = h_i(x, t, u^{(\nu-1)})$
with initial data $u^{(\nu)}(x, 0) = \bar{u}(x)$ on $[a, b]$. -/
def IsSemilinearIterateSolutionOn {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ))
    (uPrev uCurr uxCurr utCurr : ℝ × ℝ → (Fin n → ℝ)) : Prop :=
  ContDiffOn ℝ 1 uCurr (domainD a b Λ T) ∧
  ContinuousOn uxCurr (domainD a b Λ T) ∧
  ContinuousOn utCurr (domainD a b Λ T) ∧
  (∀ x ∈ Icc a b, uCurr (x, 0) = uBar x) ∧
  (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
    HasDerivWithinAt (fun y ↦ uCurr (y, p.2) i) (uxCurr p i) (sliceX a b Λ p.2) p.1 ∧
    HasDerivWithinAt (fun s ↦ uCurr (p.1, s) i) (utCurr p i) (Icc 0 p.2) p.2) ∧
  (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
    utCurr p i + lam i p.1 p.2 (uPrev p) * uxCurr p i = h p.1 p.2 (uPrev p) i)

/-- Defining equality for `IsSemilinearIterateSolutionOn`. -/
theorem isSemilinearIterateSolutionOn_def {n : ℕ} (a b Λ T : ℝ)
    (lam : Fin n → ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (h : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (uBar : ℝ → (Fin n → ℝ))
    (uPrev uCurr uxCurr utCurr : ℝ × ℝ → (Fin n → ℝ)) :
    IsSemilinearIterateSolutionOn a b Λ T lam h uBar uPrev uCurr uxCurr utCurr =
      (ContDiffOn ℝ 1 uCurr (domainD a b Λ T) ∧
      ContinuousOn uxCurr (domainD a b Λ T) ∧
      ContinuousOn utCurr (domainD a b Λ T) ∧
      (∀ x ∈ Icc a b, uCurr (x, 0) = uBar x) ∧
      (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
        HasDerivWithinAt (fun y ↦ uCurr (y, p.2) i) (uxCurr p i) (sliceX a b Λ p.2) p.1 ∧
        HasDerivWithinAt (fun s ↦ uCurr (p.1, s) i) (utCurr p i) (Icc 0 p.2) p.2) ∧
      (∀ p ∈ domainD a b Λ T, ∀ i : Fin n,
        utCurr p i + lam i p.1 p.2 (uPrev p) * uxCurr p i = h p.1 p.2 (uPrev p) i)) := by rfl

/-! ## 4. Step 1 Constants and Majorant Riccati ODE
-/

/-- Compact state-time-space cylinder $[a, b] \times [0, 1] \times \overline{B}(0, C_0 + 1)$
used in Step 1 (`main.tex` lines 114, 132). -/
def compactBox {n : ℕ} (a b C₀ : ℝ) : Set (ℝ × ℝ × (Fin n → ℝ)) :=
  Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin n → ℝ) (C₀ + 1))

/-- Defining equality for `compactBox`. -/
theorem compactBox_def {n : ℕ} (a b C₀ : ℝ) :
    compactBox (n := n) a b C₀ =
      Icc a b ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin n → ℝ) (C₀ + 1)) := by rfl

/-- Membership in `compactBox`. -/
@[simp, grind =]
theorem mem_compactBox_iff {n : ℕ} {a b C₀ : ℝ} {p : ℝ × ℝ × (Fin n → ℝ)} :
    p ∈ compactBox a b C₀ ↔
      p.1 ∈ Icc a b ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2.2‖ ≤ C₀ + 1 := by
  simp [compactBox_def, Metric.mem_closedBall, dist_zero_right]

/-- The compact cylinder `compactBox a b C₀` is compact. -/
theorem isCompact_compactBox {n : ℕ} (a b C₀ : ℝ) :
    IsCompact (compactBox (n := n) a b C₀) := by
  rw [compactBox_def]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall 0 (C₀ + 1)))

/-- The compact cylinder `compactBox a b C₀` is convex. -/
theorem convex_compactBox {n : ℕ} (a b C₀ : ℝ) :
    Convex ℝ (compactBox (n := n) a b C₀) := by
  rw [compactBox_def]
  exact (convex_Icc a b).prod ((convex_Icc 0 1).prod (convex_closedBall 0 (C₀ + 1)))

/-- Initial data supremum $C_0 := \sup_{x \in [a, b]} \|\bar{u}(x)\|$ (`main.tex` Eq. (5)
`\label{C0}`). -/
noncomputable def constC0 {n : ℕ} (a b : ℝ) (uBar : ℝ → (Fin n → ℝ)) : ℝ :=
  sSup ((fun x ↦ ‖uBar x‖) '' Icc a b)

/-- Defining equality for `constC0`. -/
theorem constC0_def {n : ℕ} (a b : ℝ) (uBar : ℝ → (Fin n → ℝ)) :
    constC0 a b uBar = sSup ((fun x ↦ ‖uBar x‖) '' Icc a b) := by rfl

/-- For continuous $\bar{u}$ on $[a, b]$ with $a \le b$, $\|\bar{u}(x)\| \le C_0$ for all
$x \in [a, b]$, and $0 \le C_0$. -/
theorem norm_uBar_le_constC0 {n : ℕ} {a b : ℝ} (hab : a ≤ b) {uBar : ℝ → (Fin n → ℝ)}
    (hu : ContinuousOn uBar (Icc a b)) :
    0 ≤ constC0 a b uBar ∧ ∀ x ∈ Icc a b, ‖uBar x‖ ≤ constC0 a b uBar := by
  rw [constC0_def]
  have hbdd : BddAbove ((fun x ↦ ‖uBar x‖) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hu.norm).bddAbove
  have hbound : ∀ x ∈ Icc a b, ‖uBar x‖ ≤ sSup ((fun x ↦ ‖uBar x‖) '' Icc a b) := fun x hx ↦
    le_csSup hbdd ⟨x, hx, rfl⟩
  exact ⟨(norm_nonneg (uBar a)).trans (hbound a ⟨le_rfl, hab⟩), hbound⟩

/-- Blow-up time $T_{\max} = \frac{1}{n C_2 (1 + n C_1)}$ of the majorant Riccati ODE
(`main.tex` line 140). -/
noncomputable def majorantBlowUpTime (n : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  1 / ((n : ℝ) * C₂ * (1 + (n : ℝ) * C₁))

/-- Defining equality for `majorantBlowUpTime`. -/
theorem majorantBlowUpTime_def (n : ℕ) (C₁ C₂ : ℝ) :
    majorantBlowUpTime n C₁ C₂ = 1 / ((n : ℝ) * C₂ * (1 + (n : ℝ) * C₁)) := by rfl

/-- Positivity of `majorantBlowUpTime` when $n \ge 1$, $C_1 \ge 0$, and $C_2 > 0$. -/
theorem majorantBlowUpTime_pos {n : ℕ} (hn : 0 < n) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) :
    0 < majorantBlowUpTime n C₁ C₂ := by
  rw [majorantBlowUpTime_def]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- Explicit solution
$\bar{Y}(t) = \frac{1}{n}\left(\frac{1}{(1 + n C_1)^{-1} - n C_2 t} - 1\right)$
of the majorant Riccati ODE $Y' = C_2 (1 + n Y)^2$, $Y(0) = C_1$ (`main.tex` lines 134–141). -/
noncomputable def majorantYBar (n : ℕ) (C₁ C₂ t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * (1 / ((1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t) - 1)

/-- Defining equality for `majorantYBar`. -/
theorem majorantYBar_def (n : ℕ) (C₁ C₂ t : ℝ) :
    majorantYBar n C₁ C₂ t =
      (1 / (n : ℝ)) * (1 / ((1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t) - 1) := by rfl

/-- Denominator $(1 + n C_1)^{-1} - n C_2 t$ of `majorantYBar` is positive for
$t < \mathrm{majorantBlowUpTime}\; n\; C_1\; C_2$. -/
theorem majorantDenom_pos {n : ℕ} (hn : 0 < n) {C₁ C₂ t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (ht : t < majorantBlowUpTime n C₁ C₂) :
    0 < (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < 1 + (n : ℝ) * C₁ := by positivity
  have h2 : 0 < (n : ℝ) * C₂ := by positivity
  rw [majorantBlowUpTime_def] at ht
  have h3 : (n : ℝ) * C₂ * t < (1 + (n : ℝ) * C₁)⁻¹ := by
    have hmul : (n : ℝ) * C₂ * t < (n : ℝ) * C₂ * (1 / ((n : ℝ) * C₂ * (1 + (n : ℝ) * C₁))) :=
      mul_lt_mul_of_pos_left ht h2
    refine hmul.trans_eq ?_
    field_simp
  linarith

/-- Initial value $\bar{Y}(0) = C_1$ (`main.tex` line 136). -/
@[simp, grind =]
theorem majorantYBar_zero {n : ℕ} (hn : 0 < n) {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (C₂ : ℝ) :
    majorantYBar n C₁ C₂ 0 = C₁ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : 1 + (n : ℝ) * C₁ ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  rw [majorantYBar_def]
  field_simp
  ring

/-- Key algebraic identity $1 + n \bar{Y}(t) = \frac{1}{(1 + n C_1)^{-1} - n C_2 t}$. -/
theorem one_add_nat_mul_majorantYBar {n : ℕ} (hn : 0 < n) (C₁ C₂ t : ℝ) :
    1 + (n : ℝ) * majorantYBar n C₁ C₂ t =
      1 / ((1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [majorantYBar_def]
  field_simp
  ring

/-- For $t \in [0, T_{\max})$, $\bar{Y}(t) \ge C_1 \ge 0$. -/
theorem le_majorantYBar {n : ℕ} (hn : 0 < n) {C₁ C₂ t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (ht0 : 0 ≤ t) (ht : t < majorantBlowUpTime n C₁ C₂) :
    C₁ ≤ majorantYBar n C₁ C₂ t := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t :=
    majorantDenom_pos hn hC₁ hC₂ ht
  have hle : (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t ≤ (1 + (n : ℝ) * C₁)⁻¹ := by
    have : 0 ≤ (n : ℝ) * C₂ * t := by positivity
    linarith
  have hinv : 1 + (n : ℝ) * C₁ ≤ 1 / ((1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t) := by
    have h2 := one_div_le_one_div_of_le hden hle
    simpa only [one_div, inv_inv] using h2
  rw [← one_add_nat_mul_majorantYBar hn C₁ C₂ t] at hinv
  have hmul : (n : ℝ) * C₁ ≤ (n : ℝ) * majorantYBar n C₁ C₂ t := by linarith
  exact le_of_mul_le_mul_left hmul hn'

/-- Nonnegativity of `majorantYBar` on $[0, T_{\max})$. -/
theorem majorantYBar_nonneg {n : ℕ} (hn : 0 < n) {C₁ C₂ t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (ht0 : 0 ≤ t) (ht : t < majorantBlowUpTime n C₁ C₂) :
    0 ≤ majorantYBar n C₁ C₂ t :=
  hC₁.trans (le_majorantYBar hn hC₁ hC₂ ht0 ht)

/-- Monotonicity of `majorantYBar` on $[0, T_{\max})$. -/
theorem majorantYBar_mono {n : ℕ} (hn : 0 < n) {C₁ C₂ s t : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hst : s ≤ t) (ht : t < majorantBlowUpTime n C₁ C₂) :
    majorantYBar n C₁ C₂ s ≤ majorantYBar n C₁ C₂ t := by
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_t : 0 < (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t :=
    majorantDenom_pos hn hC₁ hC₂ ht
  have hmul_le : (n : ℝ) * C₂ * s ≤ (n : ℝ) * C₂ * t :=
    mul_le_mul_of_nonneg_left hst (by positivity)
  have hden_le : (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t ≤
      (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * s := by linarith
  have hdiv := one_div_le_one_div_of_le hden_t hden_le
  rw [majorantYBar_def, majorantYBar_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Derivative of `majorantYBar`: $\bar{Y}'(t) = C_2 (1 + n \bar{Y}(t))^2$ (`main.tex` line 136). -/
theorem hasDerivAt_majorantYBar {n : ℕ} (hn : 0 < n) {C₁ C₂ t : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (ht : t < majorantBlowUpTime n C₁ C₂) :
    HasDerivAt (majorantYBar n C₁ C₂) (C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ t) ^ 2) t := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t ≠ 0 :=
    (majorantDenom_pos hn hC₁ hC₂ ht).ne'
  have hd_lin : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * C₂ * s) ((n : ℝ) * C₂ * 1) t :=
    (hasDerivAt_id t).const_mul ((n : ℝ) * C₂)
  have hd_inner : HasDerivAt (fun s : ℝ ↦ (1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * s)
      (-((n : ℝ) * C₂ * 1)) t :=
    hd_lin.const_sub (1 + (n : ℝ) * C₁)⁻¹
  have hd_raw := ((hd_inner.inv hden).sub_const (1 : ℝ)).const_mul (1 / (n : ℝ))
  have hd : HasDerivAt (majorantYBar n C₁ C₂)
      ((1 / (n : ℝ)) *
        (-(-((n : ℝ) * C₂ * 1)) / ((1 + (n : ℝ) * C₁)⁻¹ - (n : ℝ) * C₂ * t) ^ 2)) t := by
    refine hd_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [majorantYBar_def, one_div]
  refine hd.congr_deriv ?_
  rw [one_add_nat_mul_majorantYBar hn C₁ C₂ t]
  field_simp

/-- Continuity of `majorantYBar` on $[0, T]$ for any $T < T_{\max}$. -/
theorem continuousOn_majorantYBar {n : ℕ} (hn : 0 < n) {C₁ C₂ T : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hT : T < majorantBlowUpTime n C₁ C₂) :
    ContinuousOn (majorantYBar n C₁ C₂) (Icc 0 T) := fun _ ht ↦
  (hasDerivAt_majorantYBar hn hC₁ hC₂ (lt_of_le_of_lt ht.2 hT)).continuousAt.continuousWithinAt

/-- Fundamental Theorem of Calculus for `majorantYBar`:
$\bar{Y}(t) = C_1 + \int_0^t C_2 (1 + n \bar{Y}(s))^2 \, ds$ for $t \in [0, T]$. -/
theorem majorantYBar_eq_add_integral {n : ℕ} (hn : 0 < n) {C₁ C₂ T t : ℝ} (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 < C₂) (hT : T < majorantBlowUpTime n C₁ C₂) (ht : t ∈ Icc 0 T) :
    majorantYBar n C₁ C₂ t =
      C₁ + ∫ s in (0 : ℝ)..t, C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ s) ^ 2 := by
  have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hcont_Y : ContinuousOn (majorantYBar n C₁ C₂) (uIcc 0 t) :=
    (continuousOn_majorantYBar hn hC₁ hC₂ hT).mono hsub
  have hcont_rhs : ContinuousOn
      (fun s ↦ C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ s) ^ 2) (uIcc 0 t) :=
    continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hcont_Y)).pow 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := majorantYBar n C₁ C₂)
    (f' := fun s ↦ C₂ * (1 + (n : ℝ) * majorantYBar n C₁ C₂ s) ^ 2)
    (fun s hs ↦ hasDerivAt_majorantYBar hn hC₁ hC₂ (lt_of_le_of_lt (hsub hs).2 hT))
    hcont_rhs.intervalIntegrable
  rw [majorantYBar_zero hn hC₁ C₂] at hftc
  linarith

/-- Short-time horizon selection (`main.tex` Eq. (9) `\label{delta}`):
for any $n \ge 1$, $a < b$, $\Lambda > 0$, $C_1 \ge 0$, $C_2 > 0$, there exists $T_0 > 0$ such that
$T_0 \le 1$, $T_0 < T_{\max}$, $2 \Lambda T_0 < b - a$, and for all $t \in [0, T_0]$,
$\int_0^t n \bar{Y}(s) \, ds \le 1$. -/
theorem exists_shortTime_horizon {n : ℕ} (hn : 0 < n) {a b Λ C₁ C₂ : ℝ} (hab : a < b)
    (hΛ : 0 < Λ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂) :
    ∃ T₀ > 0, T₀ ≤ 1 ∧ T₀ < majorantBlowUpTime n C₁ C₂ ∧ 2 * Λ * T₀ < b - a ∧
      ∀ t ∈ Icc 0 T₀, (∫ s in (0 : ℝ)..t, (n : ℝ) * majorantYBar n C₁ C₂ s) ≤ 1 := by
  have hTmax : 0 < majorantBlowUpTime n C₁ C₂ := majorantBlowUpTime_pos hn hC₁ hC₂
  let T₁ : ℝ := min 1 (min (majorantBlowUpTime n C₁ C₂ / 2) ((b - a) / (4 * Λ)))
  have hT₁_pos : 0 < T₁ := by
    refine lt_min zero_lt_one (lt_min (by linarith) ?_)
    have : 0 < b - a := sub_pos.mpr hab
    positivity
  have hT₁_lt : T₁ < majorantBlowUpTime n C₁ C₂ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  let M : ℝ := (n : ℝ) * majorantYBar n C₁ C₂ T₁ + 1
  have hM_pos : 0 < M := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hY := majorantYBar_nonneg hn hC₁ hC₂ hT₁_pos.le hT₁_lt
    positivity
  let T₀ : ℝ := min T₁ (1 / M)
  have hT₀_pos : 0 < T₀ := lt_min hT₁_pos (by positivity)
  have hT₀_le_T₁ : T₀ ≤ T₁ := min_le_left _ _
  refine ⟨T₀, hT₀_pos, hT₀_le_T₁.trans (min_le_left _ _),
    lt_of_le_of_lt hT₀_le_T₁ hT₁_lt, ?_, fun t ht ↦ ?_⟩
  · have h1 : T₀ ≤ (b - a) / (4 * Λ) :=
      hT₀_le_T₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 2 * Λ * T₀ ≤ (b - a) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Λ)
      refine hmul.trans_eq ?_
      field_simp
      ring
    linarith
  · have ht_lt : t < majorantBlowUpTime n C₁ C₂ :=
      lt_of_le_of_lt (ht.2.trans hT₀_le_T₁) hT₁_lt
    have hcont : ContinuousOn (fun s ↦ (n : ℝ) * majorantYBar n C₁ C₂ s) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact continuousOn_const.mul (continuousOn_majorantYBar hn hC₁ hC₂ ht_lt)
    have hbound : ∀ s ∈ Icc 0 t, (n : ℝ) * majorantYBar n C₁ C₂ s ≤ M := fun s hs ↦ by
      have hn' : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hmono := majorantYBar_mono hn hC₁ hC₂ (hs.2.trans (ht.2.trans hT₀_le_T₁)) hT₁_lt
      dsimp only [M]
      nlinarith
    have hint := intervalIntegral.integral_mono_on (μ := volume) ht.1 hcont.intervalIntegrable
      intervalIntegrable_const hbound
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    have htM : t * M ≤ 1 := by
      have ht_le : t ≤ 1 / M := ht.2.trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right ht_le hM_pos.le
      simpa only [one_div_mul_cancel hM_pos.ne'] using hmul
    exact hint.trans htM

end Papers.arxiv_2501_09346
