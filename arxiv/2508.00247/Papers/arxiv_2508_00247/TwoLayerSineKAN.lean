module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Gleyzer, Hanh Nguyen, Dinesh P.
   Ramakrishnan, Eric A. F. Reinhardt, "Sinusoidal Approximation Theorem for Kolmogorov-Arnold
   Networks", arXiv:2508.00247 (v1), https://arxiv.org/abs/2508.00247. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Superposition
public import Papers.arxiv_2508_00247.PolynomialSine
import Mathlib.Topology.Order.ProjIcc

/-!
# Two-Layer Sinusoidal Kolmogorov-Arnold Networks and Multivariable Approximation

This module formalizes the simultaneous 1D sinusoidal approximation theorem on arbitrary compact
intervals $[a, b] \subset \mathbb{R}$, the two-layer sinusoidal Kolmogorov-Arnold Network
(`twoLayerSineKAN`) and nested sinusoidal architecture (`nestedSineNetwork`) from Section 3 of
`arXiv:2508.00247v1`, the constructive reduction of Theorem 2 from
Kolmogorov-Arnold superposition representations (`ContinuousMap.kolmogorovEval`) via equations
`\eqref{eq:psi1}` and `\eqref{eq:psi2}`, the full multivariable Theorem 2 for arbitrary continuous
functions on $[0, 1]^n$ via `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube` under standard
Lean axioms, the disproof of the omission of continuity of $f$ in Theorem 2 for every $n \ge 1$,
and two-layer SineKAN approximation of the Section 4 two-dimensional Gaussian-like and
Rosenbrock benchmark surfaces together with a
three-dimensional non-separable exponential-product witness.

## Main declarations

* `Papers.arxiv_2508_00247.exists_shared_sinusoidal_approx_Icc`: simultaneous 1D sinusoidal
  approximation for any finite family of continuous functions on any compact interval $[a, b]$.
* `Papers.arxiv_2508_00247.nestedSineNetwork`,
  `Papers.arxiv_2508_00247.twoLayerSineKAN_eq_nestedSineNetwork`: two-layer nested sinusoidal
  network from equation `(10)` and its embedding of `twoLayerSineKAN`.
* `Papers.arxiv_2508_00247.twoLayerSineKAN`,
  `Papers.arxiv_2508_00247.twoLayerSineKAN_eq_kolmogorovEval`: two-layer sinusoidal
  Kolmogorov-Arnold network from Theorem 2 and its expression as
  `ContinuousMap.kolmogorovEval`.
* `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_of_kolmogorovEval`: constructive proof
  of Theorem 2 for any function
  admitting a continuous Kolmogorov-Arnold superposition (`ContinuousMap.kolmogorovEval`).
* `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_linearPhase`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_unitCube`,
  `Papers.arxiv_2508_00247.exists_nestedSineNetwork_approx`: full multivariable Sinusoidal
  Approximation Theorem for Two-Layer Neural Networks (Theorem 2, and equation
  `(10)`) for any continuous function on $I^n$ ($n \in \mathbb{N}$), proved under
  standard Lean axioms.
* `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_dim_one`: direct $n = 1$ specialization
  of Theorem 2 via `ContinuousMap.exists_kolmogorovSuperposition_one`.
* `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`,
  `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx`,
  `Papers.arxiv_2508_00247.not_forall_discontinuous_twoLayerSineKAN_approx_forall_eps`:
  counterexamples showing that continuity of $f$ cannot be omitted in Theorem 2
  for $n \ge 1$.
* `Papers.arxiv_2508_00247.benchmark2DGaussian`,
  `Papers.arxiv_2508_00247.benchmark2DRosenbrock`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_benchmark2DGaussian`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_benchmark2DGaussian_paper`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_benchmark2DRosenbrock`,
  `Papers.arxiv_2508_00247.exists_twoLayerSineKAN_approx_expMul3D`: concrete 2D benchmark
  surfaces from Section 4 and 3D non-separable witness.

## Source correspondence

* `\label{eq:kart}` (`sinusoidal_approximation.tex:90, 318`): `ContinuousMap.kolmogorovEval`,
  `ContinuousMap.exists_kolmogorovEval_eq_on_unitCube`
* `\label{eq:10}` (`sinusoidal_approximation.tex:293`): `nestedSineNetwork`,
  `twoLayerSineKAN_eq_nestedSineNetwork`, `exists_nestedSineNetwork_approx`
* `\label{thm:06}`, `\label{eq:psi2}` (`sinusoidal_approximation.tex:301–365`):
  `twoLayerSineKAN`, `twoLayerSineKAN_eq_kolmogorovEval`,
  `exists_twoLayerSineKAN_approx_of_kolmogorovEval`,
  `exists_twoLayerSineKAN_approx_linearPhase`, `exists_twoLayerSineKAN_approx`,
  `exists_twoLayerSineKAN_approx_unitCube`, `exists_twoLayerSineKAN_approx_dim_one`
* `\label{eq:2Dfunc1}`, `\label{eq:2Dfunc2}` (`sinusoidal_approximation.tex:436–445`):
  `benchmark2DGaussian`, `benchmark2DRosenbrock`,
  `exists_twoLayerSineKAN_approx_benchmark2DGaussian`,
  `exists_twoLayerSineKAN_approx_benchmark2DGaussian_paper`,
  `exists_twoLayerSineKAN_approx_benchmark2DRosenbrock`

## Formalization Notes

* In `\label{thm:06}` (`sinusoidal_approximation.tex:302`), the theorem statement writes
  "Let $f : I^n \to \mathbb{R}$ be a function", omitting the word "continuous", whereas the opening
  sentence of Section 3 (line 292) and the first line of the proof (line 316) explicitly assume
  $f$ is continuous on $I^n$. Because `twoLayerSineKAN` is continuous on $\mathbb{R}^n$, for every
  $n \ge 1$ a discontinuous function with jump $1$ on $I^n$ cannot be uniformly approximated within
  $\varepsilon = 1/3$ (`not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`).
-/

public section

namespace Papers.arxiv_2508_00247

open Filter Matrix Polynomial Set
open scoped Topology unitInterval

/-! ### Simultaneous 1D Sinusoidal Approximation on Arbitrary Compact Intervals -/

/-- Any finite family of continuous functions $\phi_q : \mathbb{R} \to \mathbb{R}$ ($q \in \iota$)
on a compact interval $[a, b]$ ($a \le b$) can be uniformly approximated within $\eta > 0$ on
$[a, b]$ by degree-$\le M$ polynomials $\sum_{l=0}^M b_{q, l} y^l$ for all sufficiently large
$M$. -/
theorem exists_poly_approx_family_Icc {ι : Type*} [Finite ι]
    {a b : ℝ} (hab : a ≤ b) (ϕ : ι → ℝ → ℝ)
    (hϕ : ∀ q : ι, ContinuousOn (ϕ q) (Icc a b)) {η : ℝ} (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ M > M₀, ∃ coeff : ι → ℕ → ℝ,
      ∀ q : ι, ∀ y ∈ Icc a b,
        |ϕ q y - ∑ l ∈ Finset.range (M + 1), coeff q l * y ^ l| < η := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ⟨0, fun M _ ↦ ⟨fun q l ↦ if l = 0 then ϕ q a else 0, ?_⟩⟩
    intro q y hy
    have hy_eq : y = a := le_antisymm hy.2 hy.1
    subst hy_eq
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ,
      ↓reduceIte, pow_zero, mul_one, sub_self, abs_zero, hη]
  · let g : ι → ℝ → ℝ := fun q u ↦ ϕ q (a + (b - a) * u)
    have hg : ∀ q : ι, ContinuousOn (g q) (Icc (0 : ℝ) 1) := by
      intro q
      have h_aff : Continuous (fun u : ℝ ↦ a + (b - a) * u) := by fun_prop
      refine (hϕ q).comp h_aff.continuousOn ?_
      rintro u ⟨hu0, hu1⟩
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      refine ⟨by linarith [mul_nonneg hba hu0], ?_⟩
      calc
        a + (b - a) * u ≤ a + (b - a) * 1 := by gcongr
        _ = b := by ring
    choose Nq hNq using fun q : ι ↦ exists_sSup_abs_sub_bernsteinPoly_lt (hg q) hη
    let M₀ : ℕ := Finset.univ.sup Nq
    refine ⟨M₀, fun M hM ↦ ?_⟩
    let L : ℝ[X] := C ((b - a)⁻¹) * X - C (a * (b - a)⁻¹)
    have hL_deg : L.natDegree ≤ 1 := by
      dsimp only [L]
      rw [sub_eq_add_neg]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · rw [natDegree_neg, natDegree_C]
        exact Nat.zero_le 1
    let P : ι → ℝ[X] := fun q ↦ (bernsteinRealPolynomial M (g q)).comp L
    have hP_deg : ∀ q : ι, (P q).natDegree ≤ M := by
      intro q
      refine natDegree_comp_le.trans ?_
      calc
        (bernsteinRealPolynomial M (g q)).natDegree * L.natDegree
          ≤ M * 1 := Nat.mul_le_mul (natDegree_bernsteinRealPolynomial_le M (g q)) hL_deg
        _ = M := Nat.mul_one M
    refine ⟨fun q l ↦ (P q).coeff l, fun q y hy ↦ ?_⟩
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
    let u : ℝ := (y - a) / (b - a)
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hba_pos), ?_⟩
      rw [div_le_one hba_pos]
      linarith [hy.2]
    have hL_eval : L.eval y = u := by
      simp only [L, eval_sub, eval_mul, eval_C, eval_X, u]
      ring
    have hP_eval :
        (∑ l ∈ Finset.range (M + 1), (P q).coeff l * y ^ l) = bernsteinPoly M (g q) u := by
      rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (hP_deg q))]
      simp only [P, eval_comp, hL_eval, eval_bernsteinRealPolynomial]
    have hg_eval : g q u = ϕ q y := by
      dsimp only [g, u]
      rw [mul_div_cancel₀ _ hba_ne, add_sub_cancel]
    rw [hP_eval, ← hg_eval]
    have hM_gt : M > Nq q := lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ q)) hM
    have h_sSup_lt := hNq q M hM_gt
    have h_bdd : BddAbove ((fun t ↦ |g q t - bernsteinPoly M (g q) t|) '' Icc (0 : ℝ) 1) := by
      have h_eq :
          (fun t ↦ |g q t - bernsteinPoly M (g q) t|) =
            fun t ↦ |g q t - (bernsteinRealPolynomial M (g q)).eval t| := by
        ext t
        rw [eval_bernsteinRealPolynomial]
      rw [h_eq]
      have h_cont :
          ContinuousOn (fun t ↦ |g q t - (bernsteinRealPolynomial M (g q)).eval t|)
            (Icc (0 : ℝ) 1) :=
        ContinuousOn.abs ((hg q).sub (bernsteinRealPolynomial M (g q)).continuous.continuousOn)
      exact (isCompact_Icc.image_of_continuousOn h_cont).bddAbove
    exact (le_csSup h_bdd ⟨u, hu_mem, rfl⟩).trans_lt h_sSup_lt

/-- Simultaneous 1D Sinusoidal Universal Approximation Theorem on any compact interval $[a, b]$:
for any finite family of continuous functions $\phi_q : \mathbb{R} \to \mathbb{R}$ ($q \in \iota$)
on $[a, b]$ ($a \le b$), any $0 < \alpha \le \pi/2$, and any $\epsilon > 0$, there exists
$M_0 \in \mathbb{N}$ such that for all $M > M_0$, there exist shared frequencies
$\omega_j \in [0, 2\pi]$ and amplitudes $B_{qj} \in \mathbb{R}$ ($0 \le j \le M$) satisfying
$$\left|\phi_q(y) - \sum_{j=0}^M B_{qj} \sin\left(\omega_j y + \frac{j\alpha}{M+1}\right)\right|
  < \epsilon$$
for all $q \in \iota$ and all $y \in [a, b]$. -/
theorem exists_shared_sinusoidal_approx_Icc {ι : Type*} [Finite ι]
    {a b : ℝ} (hab : a ≤ b) (ϕ : ι → ℝ → ℝ)
    (hϕ : ∀ q : ι, ContinuousOn (ϕ q) (Icc a b))
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M > M₀, ∃ (ω : ℕ → ℝ) (B : ι → ℕ → ℝ),
      (∀ j ≤ M, ω j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ q : ι, ∀ y ∈ Icc a b,
        |ϕ q y - ∑ j ∈ Finset.range (M + 1),
          B q j * Real.sin (ω j * y + (j : ℝ) * α / ((M + 1 : ℕ) : ℝ))| < ε := by
  obtain ⟨M₁, hM₁⟩ := exists_poly_approx_family_Icc hab ϕ hϕ (half_pos hε)
  refine ⟨max M₁ 1, fun M hM ↦ ?_⟩
  have hM_gt_M₁ : M > M₁ := lt_of_le_of_lt (le_max_left M₁ 1) hM
  have hM_ge_one : 1 ≤ M := le_of_lt (lt_of_le_of_lt (le_max_right M₁ 1) hM)
  obtain ⟨coeff, h_poly⟩ := hM₁ M hM_gt_M₁
  let phase : ℕ → ℝ := fun j ↦ (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)
  have hphase0 : phase 0 = 0 := by simp [phase]
  have hphase_Ioo : ∀ j, 1 ≤ j → j ≤ M → phase j ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    fun j hj1 hjM ↦ linearPhase_mem_Ioo hα hj1 hjM
  obtain ⟨t, ht, hdet⟩ :=
    exists_det_sineVandermondeMatrix_ne_zero_of_zero_first hM_ge_one phase hphase0 hphase_Ioo
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := le_max_of_le_left (abs_nonneg a)
  obtain ⟨ω, B, hω, _, h_sin_poly⟩ :=
    exists_shared_freq_sin_approx_poly_family M t phase coeff ht hdet hR (half_pos hε)
  refine ⟨ω, B, hω, fun q y hy ↦ ?_⟩
  have hy_abs : |y| ≤ R := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -|a| ≤ a := neg_abs_le a
      have : -R ≤ -|a| := neg_le_neg (le_max_left |a| |b|)
      linarith [hy.1]
    · have : b ≤ |b| := le_abs_self b
      have : |b| ≤ R := le_max_right |a| |b|
      linarith [hy.2]
  have h1 := h_poly q y hy
  have h2 := h_sin_poly q y hy_abs
  calc
    |ϕ q y - ∑ j ∈ Finset.range (M + 1), B q j * Real.sin (ω j * y + phase j)|
      ≤ |ϕ q y - ∑ l ∈ Finset.range (M + 1), coeff q l * y ^ l| +
          |(∑ l ∈ Finset.range (M + 1), coeff q l * y ^ l) -
            ∑ j ∈ Finset.range (M + 1), B q j * Real.sin (ω j * y + phase j)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Section 3: Two-Layer Sinusoidal Kolmogorov-Arnold Networks -/

/-- The general two-layer nested sinusoidal network
$$\sum_{j=0}^M B_j \sin\left(\nu_j \sum_{p=1}^n \sum_{k=0}^N A_{pk}^j
  \sin(\omega_k x_p + \varphi_k) + \gamma_j\right).$$ -/
noncomputable def nestedSineNetwork (n N M : ℕ)
    (A : ℕ → Fin n → ℕ → ℝ) (ω φ : ℕ → ℝ)
    (B ν γ : ℕ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (M + 1),
    B j * Real.sin (ν j *
      (∑ p : Fin n, ∑ k ∈ Finset.range (N + 1),
        A j p k * Real.sin (ω k * x p + φ k)) + γ j)

lemma nestedSineNetwork_def (n N M : ℕ)
    (A : ℕ → Fin n → ℕ → ℝ) (ω φ B ν γ : ℕ → ℝ) (x : Fin n → ℝ) :
    nestedSineNetwork n N M A ω φ B ν γ x =
      ∑ j ∈ Finset.range (M + 1),
        B j * Real.sin (ν j *
          (∑ p : Fin n, ∑ k ∈ Finset.range (N + 1),
            A j p k * Real.sin (ω k * x p + φ k)) + γ j) := by
  rfl

/-- The two-layer sinusoidal Kolmogorov-Arnold Network with outer width $2n + 1$:
$$\sum_{q=1}^{2n+1} \sum_{j=0}^M B_{qj} \sin\left(\omega_{2j} \sum_{p=1}^n \sum_{k=0}^N
  A_{pq, k} \sin(\omega_{1k} x_p + \varphi_{1k}) + \varphi_{2j}\right).$$ -/
noncomputable def twoLayerSineKAN (n N M : ℕ)
    (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
    (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ q : Fin (2 * n + 1),
    ∑ j ∈ Finset.range (M + 1),
      B q j * Real.sin (ω₂ j *
        (∑ p : Fin n, ∑ k ∈ Finset.range (N + 1),
          A p q k * Real.sin (ω₁ k * x p + φ₁ k)) + φ₂ j)

lemma twoLayerSineKAN_def (n N M : ℕ)
    (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
    (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ) (x : Fin n → ℝ) :
    twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x =
      ∑ q : Fin (2 * n + 1),
        ∑ j ∈ Finset.range (M + 1),
          B q j * Real.sin (ω₂ j *
            (∑ p : Fin n, ∑ k ∈ Finset.range (N + 1),
              A p q k * Real.sin (ω₁ k * x p + φ₁ k)) + φ₂ j) := by
  rfl

/-- Identification of `twoLayerSineKAN` as an instance of `ContinuousMap.kolmogorovEval` with
sinusoidal outer and inner univariate maps. -/
theorem twoLayerSineKAN_eq_kolmogorovEval (n N M : ℕ)
    (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
    (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ) (x : Fin n → ℝ) :
    twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x =
      ContinuousMap.kolmogorovEval
        (fun q y ↦ ∑ j ∈ Finset.range (M + 1), B q j * Real.sin (ω₂ j * y + φ₂ j))
        (fun q p t ↦ ∑ k ∈ Finset.range (N + 1), A p q k * Real.sin (ω₁ k * t + φ₁ k))
        x := by
  rw [twoLayerSineKAN_def, ContinuousMap.kolmogorovEval_apply]

/-- Every two-layer sinusoidal KAN is globally continuous on $\mathbb{R}^n$. -/
theorem continuous_twoLayerSineKAN (n N M : ℕ)
    (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
    (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ) :
    Continuous (twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂) := by
  unfold twoLayerSineKAN
  fun_prop

/-- Every nested sinusoidal network `nestedSineNetwork` is globally continuous on $\mathbb{R}^n$. -/
theorem continuous_nestedSineNetwork (n N M : ℕ)
    (A : ℕ → Fin n → ℕ → ℝ) (ω φ B ν γ : ℕ → ℝ) :
    Continuous (nestedSineNetwork n N M A ω φ B ν γ) := by
  unfold nestedSineNetwork
  fun_prop

/-- Every `twoLayerSineKAN` with outer width $2n + 1$ and outer degree $M$ can be written as a
`nestedSineNetwork` with flattened outer index bound $M' = (2n + 1)(M + 1) - 1$. -/
theorem twoLayerSineKAN_eq_nestedSineNetwork (n N M : ℕ)
    (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
    (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ) :
    ∃ (A' : ℕ → Fin n → ℕ → ℝ) (B' ν' γ' : ℕ → ℝ),
      ∀ x : Fin n → ℝ,
        twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x =
          nestedSineNetwork n N ((2 * n + 1) * (M + 1) - 1) A' ω₁ φ₁ B' ν' γ' x := by
  let qOf : ℕ → Fin (2 * n + 1) := fun r ↦
    if hr : r / (M + 1) < 2 * n + 1 then ⟨r / (M + 1), hr⟩ else 0
  let jOf : ℕ → ℕ := fun r ↦ r % (M + 1)
  refine ⟨fun r p k ↦ A p (qOf r) k, fun r ↦ B (qOf r) (jOf r),
    fun r ↦ ω₂ (jOf r), fun r ↦ φ₂ (jOf r), fun x ↦ ?_⟩
  unfold twoLayerSineKAN nestedSineNetwork
  have hpos : 1 ≤ (2 * n + 1) * (M + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Nat.sub_add_cancel hpos, ← Finset.sum_product']
  have hdiv_eq : ∀ (q : Fin (2 * n + 1)) {j : ℕ}, j < M + 1 →
      ((q : ℕ) * (M + 1) + j) / (M + 1) = (q : ℕ) := by
    intro q j hj
    rw [Nat.add_comm, Nat.add_mul_div_right j (q : ℕ) (Nat.succ_pos M),
      Nat.div_eq_of_lt hj, zero_add]
  have hmod_eq : ∀ (q : Fin (2 * n + 1)) {j : ℕ}, j < M + 1 →
      ((q : ℕ) * (M + 1) + j) % (M + 1) = j := by
    intro q j hj
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  refine Finset.sum_bij (fun (qj : Fin (2 * n + 1) × ℕ) _ ↦ (qj.1 : ℕ) * (M + 1) + qj.2)
    ?_ ?_ ?_ ?_
  · intro qj hqj
    have hj : qj.2 < M + 1 := Finset.mem_range.mp (Finset.mem_product.mp hqj).2
    have hq : (qj.1 : ℕ) + 1 ≤ 2 * n + 1 := qj.1.isLt
    rw [Finset.mem_range]
    calc
      (qj.1 : ℕ) * (M + 1) + qj.2 < (qj.1 : ℕ) * (M + 1) + (M + 1) := by omega
      _ = ((qj.1 : ℕ) + 1) * (M + 1) := by ring
      _ ≤ (2 * n + 1) * (M + 1) := Nat.mul_le_mul_right (M + 1) hq
  · intro qj₁ hqj₁ qj₂ hqj₂ h_eq
    have hj₁ : qj₁.2 < M + 1 := Finset.mem_range.mp (Finset.mem_product.mp hqj₁).2
    have hj₂ : qj₂.2 < M + 1 := Finset.mem_range.mp (Finset.mem_product.mp hqj₂).2
    have hq_eq : (qj₁.1 : ℕ) = (qj₂.1 : ℕ) := by
      have := congr_arg (· / (M + 1)) h_eq
      simpa [hdiv_eq qj₁.1 hj₁, hdiv_eq qj₂.1 hj₂] using this
    have hj_eq : qj₁.2 = qj₂.2 := by
      have := congr_arg (· % (M + 1)) h_eq
      simpa [hmod_eq qj₁.1 hj₁, hmod_eq qj₂.1 hj₂] using this
    exact Prod.ext (Fin.ext hq_eq) hj_eq
  · intro r hr
    rw [Finset.mem_range] at hr
    have hr_div : r / (M + 1) < 2 * n + 1 := by
      by_contra hge
      push Not at hge
      have hmul : (2 * n + 1) * (M + 1) ≤ (r / (M + 1)) * (M + 1) :=
        Nat.mul_le_mul_right (M + 1) hge
      have hle : (r / (M + 1)) * (M + 1) ≤ r := Nat.div_mul_le_self r (M + 1)
      omega
    have hr_mod : r % (M + 1) < M + 1 := Nat.mod_lt r (Nat.succ_pos M)
    refine ⟨(⟨r / (M + 1), hr_div⟩, r % (M + 1)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr_mod⟩, ?_⟩
    dsimp only
    have hdm := Nat.div_add_mod r (M + 1)
    nlinarith
  · intro qj hqj
    have hj : qj.2 < M + 1 := Finset.mem_range.mp (Finset.mem_product.mp hqj).2
    have hqOf : qOf ((qj.1 : ℕ) * (M + 1) + qj.2) = qj.1 := by
      have hlt : ((qj.1 : ℕ) * (M + 1) + qj.2) / (M + 1) < 2 * n + 1 := by
        rw [hdiv_eq qj.1 hj]
        exact qj.1.isLt
      simp only [qOf, hlt, ↓reduceDIte]
      exact Fin.ext (hdiv_eq qj.1 hj)
    have hjOf : jOf ((qj.1 : ℕ) * (M + 1) + qj.2) = qj.2 := hmod_eq qj.1 hj
    simp only [hqOf, hjOf]

/-- Constructive two-layer sinusoidal KAN approximation theorem:
for any function $f : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$ equal on $[0, 1]^n$ to
a continuous Kolmogorov-Arnold superposition `ContinuousMap.kolmogorovEval ϕ ψ`, any
$0 < \alpha \le \pi/2$, and any $\varepsilon > 0$, there exist $N, M \in \mathbb{N}$, amplitudes
$A_{pq, k} \in \mathbb{R}$, frequencies $\omega_{1k} \in [0, 2\pi]$, phases
$\varphi_{1k} = \frac{k\alpha}{N+1}$ ($0 \le k \le N$), amplitudes $B_{qj} \in \mathbb{R}$,
frequencies $\omega_{2j} \in [0, 2\pi]$, and phases $\varphi_{2j} = \frac{j\alpha}{M+1}$
($0 \le j \le M$) such that for all $x \in [0, 1]^n$,
$$\left|f(x) - \sum_{q=1}^{2n+1} \sum_{j=0}^M B_{qj} \sin\left(\omega_{2j}
  \sum_{p=1}^n \sum_{k=0}^N A_{pq, k} \sin(\omega_{1k} x_p + \varphi_{1k}) +
  \varphi_{2j}\right)\right| < \varepsilon.$$ -/
theorem exists_twoLayerSineKAN_approx_of_kolmogorovEval {n : ℕ}
    {f : (Fin n → ℝ) → ℝ}
    (ϕ : Fin (2 * n + 1) → ℝ → ℝ) (ψ : Fin (2 * n + 1) → Fin n → ℝ → ℝ)
    (hϕ : ∀ q, Continuous (ϕ q)) (hψ : ∀ q p, Continuous (ψ q p))
    (h_eq : ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
      f x = ContinuousMap.kolmogorovEval ϕ ψ x)
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ k ≤ N, φ₁ k = (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, φ₂ j = (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)) ∧
      ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  let cube : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1}
  have hcube_eq : cube = Set.univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [cube, Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hcube_compact : IsCompact cube :=
    hcube_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcube_nonempty : cube.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  let S : Fin (2 * n + 1) → (Fin n → ℝ) → ℝ := fun q x ↦ ∑ p : Fin n, ψ q p (x p)
  have hS_cont : ∀ q, Continuous (S q) := by
    intro q
    dsimp only [S]
    fun_prop
  have h_bdd_q : ∀ q : Fin (2 * n + 1), ∃ Rq : ℝ, 0 ≤ Rq ∧ ∀ x ∈ cube, |S q x| ≤ Rq := by
    intro q
    obtain ⟨M_q, hM_q⟩ :=
      (hcube_compact.image (continuous_abs.comp (hS_cont q))).bddAbove
    obtain ⟨x₀, hx₀⟩ := hcube_nonempty
    have hM_nonneg : 0 ≤ M_q := (abs_nonneg (S q x₀)).trans (hM_q ⟨x₀, hx₀, rfl⟩)
    exact ⟨M_q, hM_nonneg, fun x hx ↦ hM_q ⟨x, hx, rfl⟩⟩
  choose Rq hRq_nonneg hRq_bound using h_bdd_q
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty Rq
  have hR_nonneg : 0 ≤ R :=
    (hRq_nonneg 0).trans (Finset.le_sup' Rq (Finset.mem_univ 0))
  have hS_abs_le : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube, |S q x| ≤ R := by
    intro q x hx
    exact (hRq_bound q x hx).trans (Finset.le_sup' Rq (Finset.mem_univ q))
  let δ₂ : ℝ := ε / (4 * (n : ℝ) + 2)
  have h4n2_pos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have hδ₂_pos : 0 < δ₂ := div_pos hε h4n2_pos
  have h_uc : ∀ q : Fin (2 * n + 1),
      ∃ δq > 0, ∀ u ∈ Icc (-(R + 1)) (R + 1), ∀ v ∈ Icc (-(R + 1)) (R + 1),
        |u - v| < δq → |ϕ q u - ϕ q v| < δ₂ := by
    intro q
    have h_unif : UniformContinuousOn (ϕ q) (Icc (-(R + 1)) (R + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hϕ q).continuousOn
    rw [Metric.uniformContinuousOn_iff] at h_unif
    obtain ⟨δq, hδq_pos, hδq⟩ := h_unif δ₂ hδ₂_pos
    refine ⟨δq, hδq_pos, fun u hu v hv huv ↦ ?_⟩
    simpa [Real.dist_eq] using hδq u hu v hv huv
  choose δq hδq_pos hδq_uc using h_uc
  let δ₁ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δq)
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]
    intro q _
    exact hδq_pos q
  have hδ₁_le_one : δ₁ ≤ 1 := min_le_left _ _
  have hδ₁_le_δq : ∀ q : Fin (2 * n + 1), δ₁ ≤ δq q := fun q ↦
    (min_le_right _ _).trans (Finset.inf'_le δq (Finset.mem_univ q))
  let η₁ : ℝ := δ₁ / ((n : ℝ) + 1)
  have hη₁_pos : 0 < η₁ := div_pos hδ₁_pos (by positivity)
  obtain ⟨N₀, hN₀⟩ :=
    exists_shared_sinusoidal_approx_Icc (ι := Fin n × Fin (2 * n + 1)) zero_le_one
      (fun pq ↦ ψ pq.2 pq.1) (fun pq ↦ (hψ pq.2 pq.1).continuousOn) hα hη₁_pos
  let N : ℕ := N₀ + 1
  obtain ⟨ω₁, A_pair, hω₁, hA_approx⟩ := hN₀ N (Nat.lt_succ_self N₀)
  let A : Fin n → Fin (2 * n + 1) → ℕ → ℝ := fun p q k ↦ A_pair (p, q) k
  let φ₁ : ℕ → ℝ := fun k ↦ (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)
  let Y : Fin (2 * n + 1) → (Fin n → ℝ) → ℝ := fun q x ↦
    ∑ p : Fin n, ∑ k ∈ Finset.range (N + 1), A p q k * Real.sin (ω₁ k * x p + φ₁ k)
  have h_inner_diff : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube, |S q x - Y q x| < δ₁ := by
    intro q x hx
    dsimp only [S, Y]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ p : Fin n,
          (ψ q p (x p) - ∑ k ∈ Finset.range (N + 1), A p q k * Real.sin (ω₁ k * x p + φ₁ k))|
        ≤ ∑ p : Fin n,
            |ψ q p (x p) - ∑ k ∈ Finset.range (N + 1), A p q k * Real.sin (ω₁ k * x p + φ₁ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Fin n, η₁ := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact le_of_lt (hA_approx (p, q) (x p) (hx p))
      _ = (n : ℝ) * (δ₁ / ((n : ℝ) + 1)) := by
          simp [η₁]
      _ < ((n : ℝ) + 1) * (δ₁ / ((n : ℝ) + 1)) := by
          gcongr
          exact lt_add_one (n : ℝ)
      _ = δ₁ := mul_div_cancel₀ δ₁ (by positivity)
  have hS_mem : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube,
      S q x ∈ Icc (-(R + 1)) (R + 1) := by
    intro q x hx
    have h_abs := hS_abs_le q x hx
    rw [abs_le] at h_abs
    exact ⟨by linarith [h_abs.1], by linarith [h_abs.2]⟩
  have hY_mem : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube,
      Y q x ∈ Icc (-(R + 1)) (R + 1) := by
    intro q x hx
    have h_abs := hS_abs_le q x hx
    have h_diff := (h_inner_diff q x hx).le.trans hδ₁_le_one
    rw [abs_le] at h_abs h_diff
    exact ⟨by linarith [h_abs.1, h_diff.2], by linarith [h_abs.2, h_diff.1]⟩
  have h_psi1 : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube,
      |ϕ q (S q x) - ϕ q (Y q x)| < δ₂ := by
    intro q x hx
    exact hδq_uc q (S q x) (hS_mem q x hx) (Y q x) (hY_mem q x hx)
      ((h_inner_diff q x hx).trans_le (hδ₁_le_δq q))
  have h_interval_le : -(R + 1) ≤ R + 1 := by linarith [hR_nonneg]
  obtain ⟨M₀, hM₀⟩ :=
    exists_shared_sinusoidal_approx_Icc h_interval_le ϕ
      (fun q ↦ (hϕ q).continuousOn) hα hδ₂_pos
  let M : ℕ := M₀ + 1
  obtain ⟨ω₂, B, hω₂, hB_approx⟩ := hM₀ M (Nat.lt_succ_self M₀)
  let φ₂ : ℕ → ℝ := fun j ↦ (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)
  have h_psi2 : ∀ q : Fin (2 * n + 1), ∀ x ∈ cube,
      |ϕ q (Y q x) - ∑ j ∈ Finset.range (M + 1),
        B q j * Real.sin (ω₂ j * Y q x + φ₂ j)| < δ₂ := by
    intro q x hx
    exact hB_approx q (Y q x) (hY_mem q x hx)
  refine ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, fun _ _ ↦ rfl, hω₂, fun _ _ ↦ rfl, fun x hx ↦ ?_⟩
  rw [h_eq x hx, ContinuousMap.kolmogorovEval_apply, twoLayerSineKAN_def]
  change |(∑ q : Fin (2 * n + 1), ϕ q (S q x)) -
      ∑ q : Fin (2 * n + 1), ∑ j ∈ Finset.range (M + 1),
        B q j * Real.sin (ω₂ j * Y q x + φ₂ j)| < ε
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ q : Fin (2 * n + 1),
        (ϕ q (S q x) - ∑ j ∈ Finset.range (M + 1),
          B q j * Real.sin (ω₂ j * Y q x + φ₂ j))|
      ≤ ∑ q : Fin (2 * n + 1),
          |ϕ q (S q x) - ∑ j ∈ Finset.range (M + 1),
            B q j * Real.sin (ω₂ j * Y q x + φ₂ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _q : Fin (2 * n + 1), (δ₂ + δ₂) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ ?_
        calc
          |ϕ q (S q x) - ∑ j ∈ Finset.range (M + 1),
              B q j * Real.sin (ω₂ j * Y q x + φ₂ j)|
            ≤ |ϕ q (S q x) - ϕ q (Y q x)| +
                |ϕ q (Y q x) - ∑ j ∈ Finset.range (M + 1),
                  B q j * Real.sin (ω₂ j * Y q x + φ₂ j)| :=
              abs_sub_le _ _ _
          _ < δ₂ + δ₂ := add_lt_add (h_psi1 q x hx) (h_psi2 q x hx)
    _ = ((2 * n + 1 : ℕ) : ℝ) * (δ₂ + δ₂) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ε := by
        dsimp only [δ₂]
        push_cast
        have h_denom : (2 * (n : ℝ) + 1) * 2 = 4 * (n : ℝ) + 2 := by ring
        calc
          (2 * (n : ℝ) + 1) * (ε / (4 * (n : ℝ) + 2) + ε / (4 * (n : ℝ) + 2))
            = ((2 * (n : ℝ) + 1) * 2) * (ε / (4 * (n : ℝ) + 2)) := by ring
          _ = (4 * (n : ℝ) + 2) * (ε / (4 * (n : ℝ) + 2)) := by rw [h_denom]
          _ = ε := mul_div_cancel₀ ε (ne_of_gt h4n2_pos)

/-! ### Full Multivariable Theorem 2 and Specializations -/

/-- **Multivariable Sinusoidal Approximation Theorem with Linearly Spaced Phases**:
for every $n \in \mathbb{N}$, every function $f : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$
continuous on $I^n = [0, 1]^n$, every phase scale $0 < \alpha \le \pi/2$, and every
$\varepsilon > 0$, there exist $N, M \in \mathbb{N}$, amplitudes $A_{pq, k} \in \mathbb{R}$,
frequencies $\omega_{1k} \in [0, 2\pi]$, phases $\varphi_{1k} = \frac{k\alpha}{N+1}$
($0 \le k \le N$), amplitudes $B_{qj} \in \mathbb{R}$, frequencies $\omega_{2j} \in [0, 2\pi]$,
and phases $\varphi_{2j} = \frac{j\alpha}{M+1}$ ($0 \le j \le M$) such that
$|f(x) - \mathrm{twoLayerSineKAN}(x)| < \varepsilon$ for all $x \in I^n$. -/
theorem exists_twoLayerSineKAN_approx_linearPhase {n : ℕ}
    {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin n → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ k ≤ N, φ₁ k = (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, φ₂ j = (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)) ∧
      ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  obtain ⟨ϕ, ψ, hϕ, hψ, h_eq⟩ := ContinuousMap.exists_kolmogorovEval_eq_on_unitCube hf
  exact exists_twoLayerSineKAN_approx_of_kolmogorovEval ϕ ψ hϕ hψ h_eq hα hε

/-- **Multivariable Sinusoidal Approximation Theorem for Two-Layer Neural Networks**:
for every $n \in \mathbb{N}$, every function $f : (\mathrm{Fin}\ n \to \mathbb{R}) \to \mathbb{R}$
continuous on $I^n = [0, 1]^n$, and every $\varepsilon > 0$, there exist $N, M \in \mathbb{N}$ and
parameters $A_{pq, k}, \omega_{1k}, \varphi_{1k}$ ($0 \le k \le N$) and
$B_{qj}, \omega_{2j}, \varphi_{2j}$ ($0 \le j \le M$) with frequencies in $[0, 2\pi]$ such that
$$\left|f(x) - \sum_{q=1}^{2n+1} \sum_{j=0}^M B_{qj} \sin\left(\omega_{2j}
  \sum_{p=1}^n \sum_{k=0}^N A_{pq, k} \sin(\omega_{1k} x_p + \varphi_{1k}) +
  \varphi_{2j}\right)\right| < \varepsilon$$
for all $x \in I^n$. -/
theorem exists_twoLayerSineKAN_approx {n : ℕ}
    {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin n → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  have hα : Real.pi / 2 ∈ Ioc 0 (Real.pi / 2) := ⟨half_pos Real.pi_pos, le_rfl⟩
  obtain ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, _, hω₂, _, h_approx⟩ :=
    exists_twoLayerSineKAN_approx_linearPhase hf hα hε
  exact ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, hω₂, h_approx⟩

/-- Domain-restricted form of the multivariable sinusoidal KAN approximation theorem for
continuous functions $f : I^n \to \mathbb{R}$ defined directly on Mathlib's unit-cube carrier
`Fin n → I` (`I := unitInterval`). -/
theorem exists_twoLayerSineKAN_approx_unitCube {n : ℕ}
    (f : (Fin n → I) → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : Fin n → I,
        |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ (fun p ↦ (x p : ℝ))| < ε := by
  let proj : (Fin n → ℝ) → (Fin n → I) := fun x p ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (x p)
  have hproj_cont : Continuous proj :=
    continuous_pi fun p ↦ continuous_projIcc.comp (continuous_apply p)
  let g : (Fin n → ℝ) → ℝ := f ∘ proj
  have hg_cont : Continuous g := hf.comp hproj_cont
  obtain ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, hω₂, h_approx⟩ :=
    exists_twoLayerSineKAN_approx hg_cont.continuousOn hε
  refine ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, hω₂, fun x ↦ ?_⟩
  have hproj_eq : proj (fun p ↦ (x p : ℝ)) = x := by
    ext p
    simp [proj, Set.projIcc_val zero_le_one]
  have hgx : g (fun p ↦ (x p : ℝ)) = f x := congr_arg f hproj_eq
  rw [← hgx]
  exact h_approx (fun p ↦ (x p : ℝ)) (fun p ↦ (x p).2)

/-- Universal approximation on $I^n$ by the two-layer nested sinusoidal network architecture
`nestedSineNetwork`. -/
theorem exists_nestedSineNetwork_approx {n : ℕ}
    {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin n → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ) (A : ℕ → Fin n → ℕ → ℝ) (ω φ B ν γ : ℕ → ℝ),
      ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - nestedSineNetwork n N M A ω φ B ν γ x| < ε := by
  obtain ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, _, _, h_approx⟩ :=
    exists_twoLayerSineKAN_approx hf hε
  obtain ⟨A', B', ν', γ', h_eq⟩ :=
    twoLayerSineKAN_eq_nestedSineNetwork n N M A ω₁ φ₁ B ω₂ φ₂
  refine ⟨N, (2 * n + 1) * (M + 1) - 1, A', ω₁, φ₁, B', ν', γ', fun x hx ↦ ?_⟩
  rw [← h_eq x]
  exact h_approx x hx

/-- Direct one-dimensional specialization of two-layer sinusoidal KAN universal approximation via
`ContinuousMap.exists_kolmogorovSuperposition_one`. -/
theorem exists_twoLayerSineKAN_approx_dim_one {f : (Fin 1 → ℝ) → ℝ}
    (hf : ContinuousOn f {x : Fin 1 → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1})
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin 1 → Fin 3 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin 3 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ k ≤ N, φ₁ k = (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, φ₂ j = (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)) ∧
      ∀ x : Fin 1 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |f x - twoLayerSineKAN 1 N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  let incl : (Fin 1 → I) → (Fin 1 → ℝ) := fun y p ↦ (y p : ℝ)
  have hincl_cont : Continuous incl :=
    continuous_pi fun p ↦ continuous_subtype_val.comp (continuous_apply p)
  have hincl_mem : ∀ y : Fin 1 → I, incl y ∈ {x : Fin 1 → ℝ | ∀ p, x p ∈ Icc (0 : ℝ) 1} :=
    fun y p ↦ (y p).2
  let fI : C(Fin 1 → I, ℝ) := ⟨f ∘ incl, hf.comp_continuous hincl_cont hincl_mem⟩
  obtain ⟨Φ, φI, hfI⟩ := ContinuousMap.exists_kolmogorovSuperposition_one fI
  refine exists_twoLayerSineKAN_approx_of_kolmogorovEval (fun q ↦ ⇑(Φ q))
    (fun q p t ↦ φI q p (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    (fun q ↦ (Φ q).continuous)
    (fun q p ↦ (φI q p).continuous.comp continuous_projIcc)
    (fun x hx ↦ ?_) hα hε
  let y : Fin 1 → I := fun p ↦ ⟨x p, hx p⟩
  have hval : f x = ContinuousMap.kolmogorovSuperposition Φ φI y := by
    have h1 := congrArg (fun g : C(Fin 1 → I, ℝ) ↦ g y) hfI
    simpa [fI, incl, y] using h1
  rw [hval, ContinuousMap.kolmogorovSuperposition_eq_kolmogorovEval]

/-- Disproof of the omission of continuity in two-layer sinusoidal KAN universal approximation in
every positive dimension $n \ge 1$: there exists a function $f : (\mathrm{Fin}\ n \to \mathbb{R})
\to \mathbb{R}$ on $I^n$ that cannot be uniformly approximated within $\varepsilon = 1/3$ on $I^n$
by any two-layer sinusoidal KAN. -/
theorem not_forall_discontinuous_twoLayerSineKAN_approx_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ (f : (Fin n → ℝ) → ℝ),
        ∃ (N M : ℕ)
          (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
          (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
            |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x| < (1 : ℝ) / 3) := by
  classical
  intro h_all
  let p₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → ℝ) → ℝ := fun x ↦ if x p₀ ≤ 0 then 1 else 0
  obtain ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, h_approx⟩ := h_all f
  let g : ℝ → ℝ := fun t ↦ twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ (fun _ ↦ t)
  have hg_cont : Continuous g :=
    (continuous_twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂).comp
      (continuous_pi fun _ ↦ continuous_id)
  have h0_mem : ∀ _p : Fin n, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have h0_approx : |1 - g 0| < (1 : ℝ) / 3 := by
    simpa [f, g] using h_approx (fun _ ↦ 0) h0_mem
  have hg0_gt : (2 : ℝ) / 3 < g 0 := by
    rw [abs_lt] at h0_approx
    linarith
  have h_ev : ∀ᶠ t : ℝ in 𝓝 0, (1 : ℝ) / 2 < g t :=
    hg_cont.continuousAt.eventually (lt_mem_nhds (by linarith : (1 : ℝ) / 2 < g 0))
  rw [Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hgt_gt : (1 : ℝ) / 2 < g t := hδ ht_dist
  have ht_mem : ∀ _p : Fin n, t ∈ Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_of_lt ht_pos, ht_le_one⟩
  have ht_approx : |0 - g t| < (1 : ℝ) / 3 := by
    have h_not_le : ¬ (t ≤ 0) := not_le.mpr ht_pos
    simpa [f, g, h_not_le] using h_approx (fun _ ↦ t) ht_mem
  rw [abs_lt] at ht_approx
  linarith

/-- One-dimensional specialization of `not_forall_discontinuous_twoLayerSineKAN_approx_of_pos`. -/
theorem not_forall_discontinuous_twoLayerSineKAN_approx :
    ¬ (∀ (f : (Fin 1 → ℝ) → ℝ),
        ∃ (N M : ℕ)
          (A : Fin 1 → Fin 3 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
          (B : Fin 3 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
          ∀ x : Fin 1 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
            |f x - twoLayerSineKAN 1 N M A ω₁ φ₁ B ω₂ φ₂ x| < (1 : ℝ) / 3) :=
  not_forall_discontinuous_twoLayerSineKAN_approx_of_pos le_rfl

/-- Full $\varepsilon$-quantified disproof of omitting continuity of $f$ for every $n \ge 1$. -/
theorem not_forall_discontinuous_twoLayerSineKAN_approx_forall_eps {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ (f : (Fin n → ℝ) → ℝ) {ε : ℝ}, 0 < ε →
        ∃ (N M : ℕ)
          (A : Fin n → Fin (2 * n + 1) → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
          (B : Fin (2 * n + 1) → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
          ∀ x : Fin n → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
            |f x - twoLayerSineKAN n N M A ω₁ φ₁ B ω₂ φ₂ x| < ε) :=
  fun h ↦ not_forall_discontinuous_twoLayerSineKAN_approx_of_pos hn fun f ↦ h f (by norm_num)

/-! ### Section 4: Multidimensional Benchmark Surfaces and Intended-Domain Non-Vacuity -/

/-- The two-dimensional Gaussian-like benchmark function with positive width parameters $c, d > 0$,
$$f(x, y) = x^2 + y^2 - a e^{-\frac{(x - 1)^2 + y^2}{c}} - b e^{-\frac{(x + 1)^2 + y^2}{d}}.$$ -/
noncomputable def benchmark2DGaussian (a b : ℝ) (c d : {t : ℝ // 0 < t})
    (x : Fin 2 → ℝ) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 -
    a * Real.exp (-(((x 0 - 1) ^ 2 + (x 1) ^ 2) / c.1)) -
    b * Real.exp (-(((x 0 + 1) ^ 2 + (x 1) ^ 2) / d.1))

lemma benchmark2DGaussian_def (a b : ℝ) (c d : {t : ℝ // 0 < t}) (x : Fin 2 → ℝ) :
    benchmark2DGaussian a b c d x =
      (x 0) ^ 2 + (x 1) ^ 2 -
        a * Real.exp (-(((x 0 - 1) ^ 2 + (x 1) ^ 2) / c.1)) -
        b * Real.exp (-(((x 0 + 1) ^ 2 + (x 1) ^ 2) / d.1)) := by
  rfl

/-- The two-dimensional Rosenbrock benchmark function
$$f(x, y) = (a - x)^2 + b (y - x^2)^2.$$ -/
def benchmark2DRosenbrock (a b : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (a - x 0) ^ 2 + b * (x 1 - (x 0) ^ 2) ^ 2

lemma benchmark2DRosenbrock_def (a b : ℝ) (x : Fin 2 → ℝ) :
    benchmark2DRosenbrock a b x = (a - x 0) ^ 2 + b * (x 1 - (x 0) ^ 2) ^ 2 := by
  rfl

/-- Two-layer SineKAN universal approximation theorem for the 2D Gaussian-like benchmark surface
`benchmark2DGaussian` on $I^2$. -/
theorem exists_twoLayerSineKAN_approx_benchmark2DGaussian (a b : ℝ) (c d : {t : ℝ // 0 < t})
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin 2 → Fin 5 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin 5 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ k ≤ N, φ₁ k = (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, φ₂ j = (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)) ∧
      ∀ x : Fin 2 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |benchmark2DGaussian a b c d x - twoLayerSineKAN 2 N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  have hcont : Continuous (benchmark2DGaussian a b c d) := by
    unfold benchmark2DGaussian
    fun_prop
  exact exists_twoLayerSineKAN_approx_linearPhase hcont.continuousOn hα hε

/-- Concrete instantiation of `exists_twoLayerSineKAN_approx_benchmark2DGaussian` at the positive
scale parameters $a = 3/2$, $b = 1$, $c = 1/2$, $d = 1/2$. -/
theorem exists_twoLayerSineKAN_approx_benchmark2DGaussian_paper
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin 2 → Fin 5 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin 5 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : Fin 2 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |benchmark2DGaussian (3 / 2) 1 ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ x -
          twoLayerSineKAN 2 N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  have hα : Real.pi / 2 ∈ Ioc 0 (Real.pi / 2) := ⟨half_pos Real.pi_pos, le_rfl⟩
  obtain ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, _, hω₂, _, h_approx⟩ :=
    exists_twoLayerSineKAN_approx_benchmark2DGaussian (3 / 2) 1
      ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩ hα hε
  exact ⟨N, M, A, ω₁, φ₁, B, ω₂, φ₂, hω₁, hω₂, h_approx⟩

/-- Two-layer SineKAN universal approximation theorem for the 2D Rosenbrock benchmark surface
`benchmark2DRosenbrock` on $I^2$. -/
theorem exists_twoLayerSineKAN_approx_benchmark2DRosenbrock (a b : ℝ)
    {α : ℝ} (hα : α ∈ Ioc 0 (Real.pi / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin 2 → Fin 5 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin 5 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ k ≤ N, φ₁ k = (k : ℝ) * α / ((N + 1 : ℕ) : ℝ)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, φ₂ j = (j : ℝ) * α / ((M + 1 : ℕ) : ℝ)) ∧
      ∀ x : Fin 2 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |benchmark2DRosenbrock a b x - twoLayerSineKAN 2 N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  have hcont : Continuous (benchmark2DRosenbrock a b) := by
    unfold benchmark2DRosenbrock
    fun_prop
  exact exists_twoLayerSineKAN_approx_linearPhase hcont.continuousOn hα hε

/-- Three-dimensional non-separable witness for two-layer sinusoidal KAN universal approximation:
$f(x_0, x_1, x_2) = \exp(x_0 x_1 x_2)$ on $I^3$ is uniformly approximable within any
$\varepsilon > 0$ by a width-$7$ two-layer sinusoidal KAN. -/
theorem exists_twoLayerSineKAN_approx_expMul3D {ε : ℝ} (hε : 0 < ε) :
    ∃ (N M : ℕ)
      (A : Fin 3 → Fin 7 → ℕ → ℝ) (ω₁ φ₁ : ℕ → ℝ)
      (B : Fin 7 → ℕ → ℝ) (ω₂ φ₂ : ℕ → ℝ),
      (∀ k ≤ N, ω₁ k ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      (∀ j ≤ M, ω₂ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      ∀ x : Fin 3 → ℝ, (∀ p, x p ∈ Icc (0 : ℝ) 1) →
        |Real.exp (x 0 * x 1 * x 2) - twoLayerSineKAN 3 N M A ω₁ φ₁ B ω₂ φ₂ x| < ε := by
  have hcont : Continuous (fun x : Fin 3 → ℝ ↦ Real.exp (x 0 * x 1 * x 2)) := by fun_prop
  exact exists_twoLayerSineKAN_approx hcont.continuousOn hε

end Papers.arxiv_2508_00247
