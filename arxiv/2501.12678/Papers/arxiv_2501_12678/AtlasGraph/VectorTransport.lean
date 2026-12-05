module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12678.AtlasGraph.Retraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Identity Vector Transport, Parallel Transport Approximation Error, and Lemma B.1

This module formalizes §3.4.1 (`sec:vector_transport_def`) and Appendix B (`app:vec_trans`,
`eqn:component_of_par`, `lem:sig_tau_induction`) of Robinett, Orecchia, and Riesenfeld
(`arXiv:2501.12678v1`):

1. **Identity & Chart-Pushed Vector Transport** (§3.4.1):
   `identityVectorTransport`, `chartVectorTransport`, linear Christoffel operator
   `christoffelLinOp`, the parallel transport ODE `IsChartParallelTransport` (bundling path
   velocity $\dot{\vec{\xi}} = \vec{\tau}$ and differentiability of $\vec{\sigma}$ on $[0, 1]$),
   and flat-space rigidity `eq_initial_of_isChartParallelTransport_zero`.
2. **Integral Decomposition & Uniform Pullback-Metric Error Bounds** (App. B):
   Exact component integral `pushedParallelTransport_one_eq`, two-term error split
   `chartVectorTransport_sub_parallelTransport_decomp`, ODE-derived uniform deviation bound
   `parallelTransport_sub_initial_le`, uniform quadratic $O(\|\vec{\sigma}_0\|\|\vec{\tau}\|^2)$
   bounds when basepoint Christoffel symbols vanish and are locally Lipschitz
   (`abs_transportError_le_of_vanishing_basepoint`,
   `pullbackMetric_transportError_le_of_vanishing_basepoint`), non-vacuity on the curved 1D
   connection $\Gamma(\xi) = \xi$ (`transportError_second_order_of_vanishing_basepoint_1d`), and
   the 1D non-vanishing Christoffel counterexample `transportError_first_order_of_const_christoffel`
   showing $\Theta(|\sigma_0||\tau|)$ error at non-vanishing basepoint Christoffel symbols.
3. **Lemma B.1 (`\label{lem:sig_tau_induction}`)** (App. B):
   Exact bridge `iteratedDeriv_eq_sigmaTimeDerivAtZero` (and global variant
   `iteratedDeriv_eq_sigmaTimeDerivAtZero_of_global`) equating `iteratedDeriv m` at $t = 0$ of any
   smooth solution of the constant-Christoffel parallel transport ODE to `sigmaTimeDerivAtZero`;
   linearity in $\vec{\sigma}_0$ along arbitrary smooth curves and degree-$m$ homogeneity in
   $\vec{\tau}$ along quasi-Euclidean rays for arbitrary smoothly varying Christoffel symbols
   $\Gamma$ (`iteratedDeriv_parallelTransport_linear_comb`,
   `iteratedDeriv_parallelTransport_smul_tau`); degree-$m$ homogeneity in constant $\Gamma_0$
   (`iteratedDeriv_parallelTransport_smul_christoffel`); and the 1D varying-Christoffel
   counterexample `transportSecondDeriv_varying_christoffel` and
   `lemma_b1_nonconstant_christoffel_counterexample` showing $\ddot{\sigma}(0) \propto c^1$
   when $\partial \Gamma \neq 0$.

## Main declarations

* `Papers.«arxiv-2501.12678».identityVectorTransport`,
  `Papers.«arxiv-2501.12678».chartVectorTransport`,
  `Papers.«arxiv-2501.12678».christoffelLinOp`,
  `Papers.«arxiv-2501.12678».IsChartParallelTransport`,
  `Papers.«arxiv-2501.12678».eq_initial_of_isChartParallelTransport_zero`: Vector transport
  operators, parallel transport ODE (with path velocity and differentiability), and flat-space
  rigidity.
* `Papers.«arxiv-2501.12678».chartVectorTransport_sub_parallelTransport_decomp`: Exact
  basepoint-Christoffel and variation decomposition of vector transport error.
* `Papers.«arxiv-2501.12678».sigmaTimeDerivAtZero`,
  `Papers.«arxiv-2501.12678».iteratedDeriv_eq_sigmaTimeDerivAtZero`,
  `Papers.«arxiv-2501.12678».iteratedDeriv_parallelTransport_linear_comb`,
  `Papers.«arxiv-2501.12678».iteratedDeriv_parallelTransport_smul_tau`,
  `Papers.«arxiv-2501.12678».iteratedDeriv_parallelTransport_smul_christoffel`,
  `Papers.«arxiv-2501.12678».transportSecondDeriv_varying_christoffel`,
  `Papers.«arxiv-2501.12678».lemma_b1_nonconstant_christoffel_counterexample`: Lemma B.1, ODE
  time-derivative bridge, and spatially varying Christoffel counterexample.
* `Papers.«arxiv-2501.12678».parallelTransport_sub_initial_le`,
  `Papers.«arxiv-2501.12678».abs_transportError_le_of_vanishing_basepoint`,
  `Papers.«arxiv-2501.12678».pullbackMetric_transportError_le_of_vanishing_basepoint`,
  `Papers.«arxiv-2501.12678».transportError_second_order_of_vanishing_basepoint_1d`,
  `Papers.«arxiv-2501.12678».transportError_first_order_of_const_christoffel`: Uniform quadratic
  error bounds under vanishing basepoint Christoffel symbols, pullback-metric version, curved 1D
  witness, and non-vanishing counterexample.

## Source correspondence

* §3.4.1 (`sec:vector_transport_def`, `ex_article.tex` lines 276–287) and App. B (`app:vec_trans`,
  `eqn:component_of_par`, `lem:sig_tau_induction`, `ex_supplement.tex` lines 76–105).

## Formalization notes

* `ex_article.tex` line 284 and `ex_supplement.tex` line 91 (`app:vec_trans`, `arXiv:2501.12678v1`):
  The overall transport error
  $\mathcal{T}_{p\to q}\vec{w} - \mathcal{P}^{\mathbf{Ret}_p}_{p\to q}\vec{w}$
  is $O(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$
  when $\Gamma(\vec{\xi}(0)) = 0$ (as noted in `abs_transportError_le_of_vanishing_basepoint`),
  whereas the basepoint term $\tau^m \sigma_0^l \int_0^1 \Gamma^k_{ml}\,dt$ is generically
  $\Theta(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}})$
  (`transportError_first_order_of_const_christoffel`).
* `ex_supplement.tex` lines 99–104 (`lem:sig_tau_induction`, `arXiv:2501.12678v1`): Linearity in
  $\vec{\sigma}_0$ and degree-$m$ homogeneity in $\vec{\tau}$ hold for arbitrary smoothly varying
  Christoffel symbols (`iteratedDeriv_parallelTransport_linear_comb`,
  `iteratedDeriv_parallelTransport_smul_tau`). Degree-$m$ homogeneity of $\vec{\sigma}_0^{(m)}$ in
  the Christoffel symbols holds for constant Christoffel symbols
  (`sigmaTimeDerivAtZero_smul_christoffel`, `iteratedDeriv_parallelTransport_smul_christoffel`),
  but fails for $m \ge 2$ when $\partial \Gamma \neq 0$: for $\Gamma_c(\xi) = c\,\xi$ along
  $\xi(t) = t\tau_0$, the second derivative $\ddot{\sigma}_c(0) = -c\,\tau_0^2 s_0$ scales linearly
  in $c$ rather than as $c^2$ (`transportSecondDeriv_varying_christoffel`,
  `lemma_b1_nonconstant_christoffel_counterexample`).
-/

public section

namespace Papers.arxiv_2501_12678

open Set

/-! ### 1. Identity Transport, Christoffel Operator, and Parallel Transport ODE -/

section VectorTransport

/-- Identity vector transport
$\mathcal{T}_{\vec{\xi}\to\vec{\xi}+\vec{\tau}}(\vec{\sigma}) = \vec{\sigma}$
on representative tangent vectors in a compressed coordinate chart. -/
def identityVectorTransport {d : ℕ} (σ₀ : Fin d → ℝ) : Fin d → ℝ := σ₀

lemma identityVectorTransport_apply {d : ℕ} (σ₀ : Fin d → ℝ) :
    identityVectorTransport σ₀ = σ₀ := by rfl

/-- Chart-pushed vector transport
$\mathcal{T}_{p\to q}(\vec{w}) = [D\varphi^{-1}]_{\varphi(q)}(\vec{\sigma}_0)$ where
$\vec{\sigma}_0 = [D\varphi]_p(\vec{w})$. -/
def chartVectorTransport {d : ℕ} (Dφ_inv_q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (σ₀ : Fin d → ℝ) : Fin d → ℝ := Dφ_inv_q σ₀

lemma chartVectorTransport_apply {d : ℕ} (Dφ_inv_q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (σ₀ : Fin d → ℝ) : chartVectorTransport Dφ_inv_q σ₀ = Dφ_inv_q σ₀ := by rfl

/-- The linear Christoffel transport operator along direction $\vec{\tau}$:
$(A(\Gamma, \vec{\tau})\vec{\sigma})^k = \sum_{m, l} \tau^m \Gamma^k_{ml} \sigma^l$. -/
def christoffelLinOp {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ σ : Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ m : Fin d, ∑ l : Fin d, τ m * Γ_pt k m l * σ l

lemma christoffelLinOp_apply {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ σ : Fin d → ℝ) (k : Fin d) :
    christoffelLinOp Γ_pt τ σ k = ∑ m : Fin d, ∑ l : Fin d, τ m * Γ_pt k m l * σ l := by rfl

@[simp]
lemma christoffelLinOp_zero_right {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ : Fin d → ℝ) : christoffelLinOp Γ_pt τ 0 = 0 := by
  ext k; simp [christoffelLinOp]

lemma christoffelLinOp_add_right {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ σ₁ σ₂ : Fin d → ℝ) :
    christoffelLinOp Γ_pt τ (σ₁ + σ₂) =
      christoffelLinOp Γ_pt τ σ₁ + christoffelLinOp Γ_pt τ σ₂ := by
  ext k
  simp only [christoffelLinOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

lemma christoffelLinOp_smul_right {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ : Fin d → ℝ) (c : ℝ) (σ : Fin d → ℝ) :
    christoffelLinOp Γ_pt τ (c • σ) = c • christoffelLinOp Γ_pt τ σ := by
  ext k
  simp only [christoffelLinOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

lemma christoffelLinOp_neg_right {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (τ σ : Fin d → ℝ) :
    christoffelLinOp Γ_pt τ (-σ) = -christoffelLinOp Γ_pt τ σ := by
  simpa using christoffelLinOp_smul_right Γ_pt τ (-1 : ℝ) σ

lemma christoffelLinOp_smul_tau {d : ℕ} (Γ_pt : Fin d → Fin d → Fin d → ℝ)
    (c : ℝ) (τ σ : Fin d → ℝ) :
    christoffelLinOp Γ_pt (c • τ) σ = c • christoffelLinOp Γ_pt τ σ := by
  ext k
  simp only [christoffelLinOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

lemma christoffelLinOp_smul_christoffel {d : ℕ} (c : ℝ)
    (Γ_pt : Fin d → Fin d → Fin d → ℝ) (τ σ : Fin d → ℝ) :
    christoffelLinOp (c • Γ_pt) τ σ = c • christoffelLinOp Γ_pt τ σ := by
  ext k
  simp only [christoffelLinOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Parallel transport ODE for a representative tangent vector field $\vec{\sigma}(t)$ along a
path $\vec{\xi}(t)$ with velocity $\vec{\tau}$ on $[0, 1]$: $\vec{\xi}$ has coordinate
derivative $\vec{\tau}$ on $[0, 1]$, $\vec{\sigma}$ is coordinate-wise differentiable on $[0, 1]$,
and $\dot{\sigma}^k(t) + \sum_{m, l} \tau^m \Gamma^k_{ml}(\vec{\xi}(t)) \sigma^l(t) = 0$. -/
def IsChartParallelTransport {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ)) : Prop :=
  (∀ k : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s k) (τ k) t) ∧
  (∀ k : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ σ s k) t) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin d,
    curveVel σ t k + christoffelLinOp (Γ (ξ t)) τ (σ t) k = 0

lemma isChartParallelTransport_iff {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ)) :
    IsChartParallelTransport Γ ξ τ σ ↔
      (∀ k : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s k) (τ k) t) ∧
      (∀ k : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ σ s k) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin d,
        curveVel σ t k + christoffelLinOp (Γ (ξ t)) τ (σ t) k = 0 := Iff.rfl

lemma IsChartParallelTransport.hasDerivAt_path {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {ξ : ℝ → (Fin d → ℝ)} {τ : Fin d → ℝ} {σ : ℝ → (Fin d → ℝ)}
    (h : IsChartParallelTransport Γ ξ τ σ) (k : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ ξ s k) (τ k) t :=
  h.1 k t ht

lemma IsChartParallelTransport.differentiableAt {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {ξ : ℝ → (Fin d → ℝ)} {τ : Fin d → ℝ} {σ : ℝ → (Fin d → ℝ)}
    (h : IsChartParallelTransport Γ ξ τ σ) (k : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun s ↦ σ s k) t :=
  h.2.1 k t ht

lemma IsChartParallelTransport.hasDerivAt {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {ξ : ℝ → (Fin d → ℝ)} {τ : Fin d → ℝ} {σ : ℝ → (Fin d → ℝ)}
    (h : IsChartParallelTransport Γ ξ τ σ) (k : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ σ s k) (curveVel σ t k) t :=
  (h.differentiableAt k t ht).hasDerivAt

lemma IsChartParallelTransport.ode_eq {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {ξ : ℝ → (Fin d → ℝ)} {τ : Fin d → ℝ} {σ : ℝ → (Fin d → ℝ)}
    (h : IsChartParallelTransport Γ ξ τ σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin d) :
    curveVel σ t k + christoffelLinOp (Γ (ξ t)) τ (σ t) k = 0 :=
  h.2.2 t ht k

/-- Integrated form of the parallel transport equation in compressed chart coordinates:
$\sigma^k(1) = \sigma^k(0) -
\int_0^1 \sum_{m, l} \tau^m \Gamma^k_{ml}(\vec{\xi}(t)) \sigma^l(t)\,dt$. -/
theorem chartParallelTransport_one_eq {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hpar : IsChartParallelTransport Γ ξ τ σ) (k : Fin d)
    (hint : IntervalIntegrable
      (fun t ↦ christoffelLinOp (Γ (ξ t)) τ (σ t) k) MeasureTheory.volume 0 1) :
    σ 1 k = σ 0 k - ∫ t in (0 : ℝ)..1, christoffelLinOp (Γ (ξ t)) τ (σ t) k := by
  have hderiv' : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ σ s k) (-christoffelLinOp (Γ (ξ t)) τ (σ t) k) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hvel_eq : curveVel σ t k = -christoffelLinOp (Γ (ξ t)) τ (σ t) k := by
      linarith [hpar.ode_eq ht k]
    rw [← hvel_eq]; exact hpar.hasDerivAt k t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hint.neg
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Pushed-forward component formula for parallel transport along a quasi-Euclidean update
(`eqn:component_of_par`, `ex_supplement.tex` line 83):
$[\mathcal{P}^{\mathbf{Ret}_p}_{p\to q}\vec{w}]^j =
([D\varphi^{-1}]_{\varphi(q)}\vec{\sigma}_0)^j -
([D\varphi^{-1}]_{\varphi(q)}
\int_0^1 A(\Gamma(\vec{\xi}(t)), \vec{\tau})\vec{\sigma}(t)\,dt)^j$. -/
theorem pushedParallelTransport_one_eq {d : ℕ}
    (Dφ_inv_q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hpar : IsChartParallelTransport Γ ξ τ σ)
    (hint : ∀ k : Fin d, IntervalIntegrable
      (fun t ↦ christoffelLinOp (Γ (ξ t)) τ (σ t) k) MeasureTheory.volume 0 1)
    (j : Fin d) :
    Dφ_inv_q (σ 1) j =
      chartVectorTransport Dφ_inv_q (σ 0) j -
        Dφ_inv_q (fun k ↦ ∫ t in (0 : ℝ)..1, christoffelLinOp (Γ (ξ t)) τ (σ t) k) j := by
  have hσ1 : σ 1 = (σ 0) - fun k ↦ ∫ t in (0 : ℝ)..1, christoffelLinOp (Γ (ξ t)) τ (σ t) k := by
    ext k; exact chartParallelTransport_one_eq Γ ξ τ σ hpar k (hint k)
  rw [hσ1, map_sub, Pi.sub_apply, chartVectorTransport_apply]

/-- When $\Gamma = 0$, every `IsChartParallelTransport 0 ξ τ σ` satisfies $\sigma(t) = \sigma(0)$
for all $t \in [0, 1]$ (directly witnessing that nowhere-differentiable curves are excluded in flat
space). -/
lemma eq_initial_of_isChartParallelTransport_zero {d : ℕ}
    {ξ : ℝ → (Fin d → ℝ)} {τ : Fin d → ℝ} {σ : ℝ → (Fin d → ℝ)}
    (hpar : IsChartParallelTransport (0 : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) ξ τ σ) :
    ∀ t ∈ Icc (0 : ℝ) 1, σ t = σ 0 := by
  intro t ht
  ext k
  have hsub : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ σ r k) 0 s := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := hsub hs
    have hvel0 : curveVel σ s k = 0 := by
      simpa [christoffelLinOp_apply] using hpar.ode_eq hs1 k
    simpa [hvel0] using hpar.hasDerivAt k s hs1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

/-! ### 2. Error Decomposition, Lemma B.1, and O(||σ₀|| ||τ||²) Bounds -/

/-- First error term $\sum_{m, l} \tau^m \sigma_0^l \int_0^1 \Gamma^k_{ml}(\vec{\xi}(t))\,dt$ in
the vector transport error decomposition. -/
noncomputable def transportFirstErrorTerm {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ σ₀ : Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ m : Fin d, ∑ l : Fin d, τ m * σ₀ l * ∫ t in (0 : ℝ)..1, Γ (ξ t) k m l

lemma transportFirstErrorTerm_def {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ σ₀ : Fin d → ℝ) (k : Fin d) :
    transportFirstErrorTerm Γ ξ τ σ₀ k =
      ∑ m : Fin d, ∑ l : Fin d, τ m * σ₀ l * ∫ t in (0 : ℝ)..1, Γ (ξ t) k m l := by rfl

/-- Second error term
$\sum_{m, l} \tau^m \int_0^1 (\sigma^l(t) - \sigma_0^l) \Gamma^k_{ml}(\vec{\xi}(t))\,dt$ in the
vector transport error decomposition. -/
noncomputable def transportSecondErrorTerm {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ σ₀ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ)) (k : Fin d) : ℝ :=
  ∑ m : Fin d, ∑ l : Fin d, τ m * ∫ t in (0 : ℝ)..1, (σ t l - σ₀ l) * Γ (ξ t) k m l

lemma transportSecondErrorTerm_def {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ σ₀ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ)) (k : Fin d) :
    transportSecondErrorTerm Γ ξ τ σ₀ σ k =
      ∑ m : Fin d, ∑ l : Fin d, τ m * ∫ t in (0 : ℝ)..1, (σ t l - σ₀ l) * Γ (ξ t) k m l := by rfl

private lemma intervalIntegrable_sum_fin {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ i : Fin d, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin d, f i t) MeasureTheory.volume 0 1 :=
  (IntervalIntegrable.sum (Finset.univ : Finset (Fin d)) fun i _ ↦ hf i).congr fun _ _ ↦ by simp

/-- Exact decomposition of the representative vector transport difference
$\sigma_0^k - \sigma^k(1)$ into the basepoint-Christoffel integral term and the variation integral
term (`ex_supplement.tex` lines 87–90). -/
theorem chartVectorTransport_sub_parallelTransport_decomp {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hpar : IsChartParallelTransport Γ ξ τ σ) (k : Fin d)
    (hintΓ : ∀ m l : Fin d,
      IntervalIntegrable (fun t ↦ Γ (ξ t) k m l) MeasureTheory.volume 0 1)
    (hintΔ : ∀ m l : Fin d,
      IntervalIntegrable (fun t ↦ (σ t l - σ 0 l) * Γ (ξ t) k m l) MeasureTheory.volume 0 1) :
    identityVectorTransport (σ 0) k - σ 1 k =
      transportFirstErrorTerm Γ ξ τ (σ 0) k +
        transportSecondErrorTerm Γ ξ τ (σ 0) σ k := by
  have hint_term : ∀ m l : Fin d,
      IntervalIntegrable (fun t ↦ τ m * Γ (ξ t) k m l * σ t l) MeasureTheory.volume 0 1 :=
    fun m l ↦ (((hintΓ m l).const_mul (τ m * σ 0 l)).add ((hintΔ m l).const_mul (τ m))).congr
      fun _ _ ↦ by ring
  have hint_inner : ∀ m : Fin d,
      IntervalIntegrable (fun t ↦ ∑ l : Fin d, τ m * Γ (ξ t) k m l * σ t l)
        MeasureTheory.volume 0 1 :=
    fun m ↦ intervalIntegrable_sum_fin (fun l ↦ hint_term m l)
  have hint_sum : IntervalIntegrable
      (fun t ↦ christoffelLinOp (Γ (ξ t)) τ (σ t) k) MeasureTheory.volume 0 1 := by
    simp_rw [christoffelLinOp_apply]; exact intervalIntegrable_sum_fin hint_inner
  have h1 := chartParallelTransport_one_eq Γ ξ τ σ hpar k hint_sum
  have hdiff : identityVectorTransport (σ 0) k - σ 1 k =
      ∫ t in (0 : ℝ)..1, christoffelLinOp (Γ (ξ t)) τ (σ t) k := by
    rw [identityVectorTransport_apply]; linarith
  rw [hdiff]
  simp_rw [christoffelLinOp_apply]
  rw [intervalIntegral.integral_finsetSum (fun m _ ↦ hint_inner m)]
  have hinner : ∀ m : Fin d,
      (∫ t in (0 : ℝ)..1, ∑ l : Fin d, τ m * Γ (ξ t) k m l * σ t l) =
        (∑ l : Fin d, τ m * σ 0 l * ∫ t in (0 : ℝ)..1, Γ (ξ t) k m l) +
          (∑ l : Fin d, τ m * ∫ t in (0 : ℝ)..1, (σ t l - σ 0 l) * Γ (ξ t) k m l) := by
    intro m
    rw [intervalIntegral.integral_finsetSum (fun l _ ↦ hint_term m l), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsplit : (fun t ↦ τ m * Γ (ξ t) k m l * σ t l) =
        fun t ↦ (τ m * σ 0 l) * Γ (ξ t) k m l + τ m * ((σ t l - σ 0 l) * Γ (ξ t) k m l) := by
      ext t; ring
    rw [hsplit, intervalIntegral.integral_add ((hintΓ m l).const_mul _) ((hintΔ m l).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]; rfl

/-- Recursive definition of the $m$-th time derivative $\vec{\sigma}_0^{(m)}$ at $t = 0$ of a
vector field solving the constant-Christoffel parallel transport equation
$\dot{\vec{\sigma}} = -A(\Gamma_0, \vec{\tau})\vec{\sigma}$. -/
def sigmaTimeDerivAtZero {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ σ₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => σ₀
  | m + 1 => -christoffelLinOp Γ₀ τ (sigmaTimeDerivAtZero Γ₀ τ σ₀ m)

@[simp]
lemma sigmaTimeDerivAtZero_zero {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ σ₀ : Fin d → ℝ) : sigmaTimeDerivAtZero Γ₀ τ σ₀ 0 = σ₀ := by rfl

@[simp]
lemma sigmaTimeDerivAtZero_succ {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ σ₀ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero Γ₀ τ σ₀ (m + 1) =
      -christoffelLinOp Γ₀ τ (sigmaTimeDerivAtZero Γ₀ τ σ₀ m) := by rfl

/-- Additivity of $\vec{\sigma}_0^{(m)}$ in the initial representative tangent vector
$\vec{\sigma}_0$. -/
lemma sigmaTimeDerivAtZero_add {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ σ₁ σ₂ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero Γ₀ τ (σ₁ + σ₂) m =
      sigmaTimeDerivAtZero Γ₀ τ σ₁ m + sigmaTimeDerivAtZero Γ₀ τ σ₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sigmaTimeDerivAtZero_succ, ih, christoffelLinOp_add_right, neg_add_rev, add_comm]; rfl

/-- Scalar homogeneity of $\vec{\sigma}_0^{(m)}$ in the initial representative tangent vector
$\vec{\sigma}_0$. -/
lemma sigmaTimeDerivAtZero_smul {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ : Fin d → ℝ) (c : ℝ) (σ₀ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero Γ₀ τ (c • σ₀) m = c • sigmaTimeDerivAtZero Γ₀ τ σ₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sigmaTimeDerivAtZero_succ, ih, christoffelLinOp_smul_right, ← smul_neg]; rfl

/-- **Lemma B.1 (`\label{lem:sig_tau_induction}`, part 1)**:
Linearity of the $m$-th time derivative $\vec{\sigma}_0^{(m)}$ in the initial vector
$\vec{\sigma}_0$. -/
theorem sigmaTimeDerivAtZero_linear_comb {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (τ : Fin d → ℝ) (a b : ℝ) (σ₁ σ₂ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero Γ₀ τ (a • σ₁ + b • σ₂) m =
      a • sigmaTimeDerivAtZero Γ₀ τ σ₁ m + b • sigmaTimeDerivAtZero Γ₀ τ σ₂ m := by
  rw [sigmaTimeDerivAtZero_add, sigmaTimeDerivAtZero_smul, sigmaTimeDerivAtZero_smul]

/-- **Lemma B.1 (`\label{lem:sig_tau_induction}`, part 2)**:
Degree-$m$ homogeneity of $\vec{\sigma}_0^{(m)}$ in the step vector $\vec{\tau}$. -/
theorem sigmaTimeDerivAtZero_smul_tau {d : ℕ} (Γ₀ : Fin d → Fin d → Fin d → ℝ)
    (c : ℝ) (τ σ₀ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero Γ₀ (c • τ) σ₀ m =
      (c ^ m) • sigmaTimeDerivAtZero Γ₀ τ σ₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sigmaTimeDerivAtZero_succ, ih, christoffelLinOp_smul_tau, christoffelLinOp_smul_right,
      ← mul_smul, ← pow_succ', ← smul_neg]; rfl

/-- **Lemma B.1 (`\label{lem:sig_tau_induction}`, part 3, constant Christoffel symbols)**:
Degree-$m$ homogeneity of `sigmaTimeDerivAtZero` in constant Christoffel symbols $\Gamma_0$. -/
theorem sigmaTimeDerivAtZero_smul_christoffel {d : ℕ} (c : ℝ)
    (Γ₀ : Fin d → Fin d → Fin d → ℝ) (τ σ₀ : Fin d → ℝ) (m : ℕ) :
    sigmaTimeDerivAtZero (c • Γ₀) τ σ₀ m =
      (c ^ m) • sigmaTimeDerivAtZero Γ₀ τ σ₀ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sigmaTimeDerivAtZero_succ, ih, christoffelLinOp_smul_christoffel,
      christoffelLinOp_smul_right, ← mul_smul, ← pow_succ', ← smul_neg]; rfl

/-- **ODE derivative bridge for Lemma B.1 (`lem:sig_tau_induction`)**: for any $C^m$-smooth curve
$\vec{\sigma}$ solving the constant-Christoffel parallel transport ODE
$\dot{\vec{\sigma}}(t) + A(\Gamma_0, \vec{\tau})\vec{\sigma}(t) = \vec{0}$ on a neighborhood of
$t = 0$, the $m$-th coordinate time derivative `iteratedDeriv m (fun t ↦ σ t k) 0` equals
`sigmaTimeDerivAtZero Γ₀ τ (σ 0) m k`. -/
theorem iteratedDeriv_eq_sigmaTimeDerivAtZero {d : ℕ}
    (Γ₀ : Fin d → Fin d → Fin d → ℝ) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ)) (m : ℕ)
    (hode : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ t k + christoffelLinOp Γ₀ τ (σ t) k = 0)
    (hsmooth : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ t k) 0) (k : Fin d) :
    iteratedDeriv m (fun t ↦ σ t k) 0 = sigmaTimeDerivAtZero Γ₀ τ (σ 0) m k := by
  induction m generalizing k with
  | zero => simp [sigmaTimeDerivAtZero_zero]
  | succ m ih =>
    have hsmooth_m : ∀ q : Fin d, ContDiffAt ℝ m (fun t ↦ σ t q) 0 :=
      fun q ↦ (hsmooth q).of_le (by exact_mod_cast Nat.le_succ m)
    have hvel_eq : deriv (fun s ↦ σ s k) =ᶠ[nhds (0 : ℝ)]
        fun t ↦ -christoffelLinOp Γ₀ τ (σ t) k := by
      filter_upwards [hode] with t ht
      change curveVel σ t k = -christoffelLinOp Γ₀ τ (σ t) k
      linarith [ht k]
    rw [iteratedDeriv_succ', hvel_eq.iteratedDeriv_eq m]
    have hneg_fn : (fun t : ℝ ↦ -christoffelLinOp Γ₀ τ (σ t) k) =
        -(fun t : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, (τ p * Γ₀ k p q) * σ t q) := rfl
    rw [hneg_fn, iteratedDeriv_neg]
    have houter : ContDiffAt ℝ m (fun t : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d,
        (τ p * Γ₀ k p q) * σ t q) 0 := by
      refine ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ ?_
      exact contDiffAt_const.mul (hsmooth_m q)
    have hsum1 : iteratedDeriv m (fun t : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d,
        (τ p * Γ₀ k p q) * σ t q) 0 =
        ∑ p : Fin d, iteratedDeriv m (fun t : ℝ ↦ ∑ q : Fin d,
          (τ p * Γ₀ k p q) * σ t q) 0 :=
      iteratedDeriv_fun_sum (fun p _ ↦ ContDiffAt.sum fun q _ ↦ contDiffAt_const.mul (hsmooth_m q))
    rw [hsum1]
    have hsum2 : ∀ p : Fin d,
        iteratedDeriv m (fun t : ℝ ↦ ∑ q : Fin d, (τ p * Γ₀ k p q) * σ t q) 0 =
          ∑ q : Fin d, (τ p * Γ₀ k p q) * sigmaTimeDerivAtZero Γ₀ τ (σ 0) m q := by
      intro p
      rw [iteratedDeriv_fun_sum (fun q _ ↦ contDiffAt_const.mul (hsmooth_m q))]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [iteratedDeriv_const_mul_field (τ p * Γ₀ k p q), ih hsmooth_m q]
    simp_rw [hsum2]
    rfl

/-- Global-ODE corollary of `iteratedDeriv_eq_sigmaTimeDerivAtZero`: a smooth global solution of
the constant-Christoffel parallel transport equation satisfies `IsChartParallelTransport` along any
path `ξ` with velocity `τ` on `[0, 1]` and has `m`-th time derivative at `t = 0` equal to
`sigmaTimeDerivAtZero`. -/
theorem iteratedDeriv_eq_sigmaTimeDerivAtZero_of_global {d : ℕ}
    (Γ₀ : Fin d → Fin d → Fin d → ℝ) (ξ : ℝ → (Fin d → ℝ))
    (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hξ : ∀ k : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s k) (τ k) t)
    (hode : ∀ t : ℝ, ∀ k : Fin d, curveVel σ t k + christoffelLinOp Γ₀ τ (σ t) k = 0)
    (hsmooth : ∀ k : Fin d, ContDiff ℝ ⊤ (fun t ↦ σ t k)) :
    IsChartParallelTransport (fun _ ↦ Γ₀) ξ τ σ ∧
      ∀ (m : ℕ) (k : Fin d),
        iteratedDeriv m (fun t ↦ σ t k) 0 = sigmaTimeDerivAtZero Γ₀ τ (σ 0) m k :=
  ⟨⟨hξ, fun k t _ ↦ (hsmooth k).differentiable (by simp) t, fun t _ k ↦ hode t k⟩,
    fun m k ↦
      iteratedDeriv_eq_sigmaTimeDerivAtZero Γ₀ τ σ m (Filter.Eventually.of_forall hode)
        (fun q ↦ (hsmooth q).contDiffAt.of_le le_top) k⟩

private lemma iteratedDeriv_comp_const_mul_at {f : ℝ → ℝ} :
    ∀ (n : ℕ) {c x : ℝ}, ContDiffAt ℝ n f (c * x) →
      iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n * iteratedDeriv n f (c * x)
  | 0, _, _, _ => by simp
  | n + 1, c, x, hf => by
    have hcont : ContinuousAt (fun t : ℝ ↦ c * t) x :=
      (continuous_const.mul continuous_id).continuousAt
    have h_ev : ∀ᶠ t in nhds x, ContDiffAt ℝ (n + 1 : ℕ) f (c * t) :=
      hcont.eventually (hf.eventually (by simp))
    have hderiv_ev :
        deriv (fun s ↦ f (c * s)) =ᶠ[nhds x] fun t ↦ c * deriv f (c * t) := by
      filter_upwards [h_ev] with t ht
      have hdiff : DifferentiableAt ℝ f (c * t) := ht.differentiableAt (by simp)
      have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id' t).const_mul c
      have hcomp : HasDerivAt (fun s ↦ f (c * s)) (deriv f (c * t) * c) t :=
        hdiff.hasDerivAt.comp t hlin
      rw [hcomp.deriv, mul_comm]
    have ih := iteratedDeriv_comp_const_mul_at (f := deriv f) n (c := c) (x := x)
      (hf.derivWithin (m := n) (by norm_cast))
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field, ih,
      ← iteratedDeriv_succ', ← mul_assoc, ← pow_succ']

private lemma iteratedDeriv_succ_parallelTransport_eq {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ : ℝ → (Fin d → ℝ))
    (τ : Fin d → ℝ) (η : ℝ → (Fin d → ℝ)) (n : ℕ)
    (hΓ : ∀ k μ ν : Fin d, ContDiffAt ℝ n (fun t ↦ Γ (ξ t) k μ ν) 0)
    (hη : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ η t q) 0)
    (hode : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel η t k + christoffelLinOp (Γ (ξ t)) τ (η t) k = 0)
    (k : Fin d) :
    iteratedDeriv (n + 1) (fun t ↦ η t k) 0 =
      - ∑ p : Fin d, ∑ q : Fin d, τ p *
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j (fun t ↦ Γ (ξ t) k p q) 0 *
            iteratedDeriv (n - j) (fun t ↦ η t q) 0 := by
  have hvel_eq : deriv (fun s ↦ η s k) =ᶠ[nhds (0 : ℝ)]
      fun t ↦ -christoffelLinOp (Γ (ξ t)) τ (η t) k := by
    filter_upwards [hode] with t ht
    change curveVel η t k = -christoffelLinOp (Γ (ξ t)) τ (η t) k
    linarith [ht k]
  rw [iteratedDeriv_succ', hvel_eq.iteratedDeriv_eq n]
  have hneg_fn : (fun t : ℝ ↦ -christoffelLinOp (Γ (ξ t)) τ (η t) k) =
      -(fun t : ℝ ↦ ∑ p : Fin d, ∑ q : Fin d, τ p * (Γ (ξ t) k p q * η t q)) := by
    ext t
    simp [christoffelLinOp_apply, mul_assoc]
  rw [hneg_fn, iteratedDeriv_neg]
  congr 1
  have hterm_cd : ∀ p q : Fin d,
      ContDiffAt ℝ n (fun t ↦ τ p * (Γ (ξ t) k p q * η t q)) 0 :=
    fun p q ↦ contDiffAt_const.mul ((hΓ k p q).mul (hη q))
  rw [iteratedDeriv_fun_sum fun p _ ↦ ContDiffAt.sum fun q _ ↦ hterm_cd p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [iteratedDeriv_fun_sum fun q _ ↦ hterm_cd p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [iteratedDeriv_const_mul_field (τ p), iteratedDeriv_fun_mul (hΓ k p q) (hη q)]

/-- **Lemma B.1 (`lem:sig_tau_induction`, part 1 on actual ODE time derivatives)**: for smooth
solutions of the varying-Christoffel parallel transport ODE along any curve $\vec{\xi}$ satisfying
$\vec{\sigma}(0) = a\vec{\sigma}_1(0) + b\vec{\sigma}_2(0)$, the $m$-th time derivative at $t = 0$
is linear in the initial vector. -/
theorem iteratedDeriv_parallelTransport_linear_comb {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ : ℝ → (Fin d → ℝ))
    (τ : Fin d → ℝ) (a b : ℝ) (σ σ₁ σ₂ : ℝ → (Fin d → ℝ)) (m : ℕ)
    (hΓ : ∀ k μ ν : Fin d, ContDiffAt ℝ m (fun t ↦ Γ (ξ t) k μ ν) 0)
    (hode : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ t k + christoffelLinOp (Γ (ξ t)) τ (σ t) k = 0)
    (hode₁ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₁ t k + christoffelLinOp (Γ (ξ t)) τ (σ₁ t) k = 0)
    (hode₂ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₂ t k + christoffelLinOp (Γ (ξ t)) τ (σ₂ t) k = 0)
    (hs : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ t k) 0)
    (hs₁ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₁ t k) 0)
    (hs₂ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₂ t k) 0)
    (hinit : σ 0 = a • σ₁ 0 + b • σ₂ 0) (k : Fin d) :
    iteratedDeriv m (fun t ↦ σ t k) 0 =
      a * iteratedDeriv m (fun t ↦ σ₁ t k) 0 + b * iteratedDeriv m (fun t ↦ σ₂ t k) 0 := by
  have hmain : ∀ n : ℕ, n ≤ m → ∀ k : Fin d,
      iteratedDeriv n (fun t ↦ σ t k) 0 =
        a * iteratedDeriv n (fun t ↦ σ₁ t k) 0 + b * iteratedDeriv n (fun t ↦ σ₂ t k) 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        intro _ k
        simp [hinit, smul_eq_mul]
      | succ n =>
        intro hnm k
        have hn : n ≤ m := Nat.le_of_succ_le hnm
        have hΓn : ∀ k μ ν : Fin d, ContDiffAt ℝ n (fun t ↦ Γ (ξ t) k μ ν) 0 :=
          fun k μ ν ↦ (hΓ k μ ν).of_le (by exact_mod_cast hn)
        have hsn : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ σ t q) 0 :=
          fun q ↦ (hs q).of_le (by exact_mod_cast hn)
        have hs₁n : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ σ₁ t q) 0 :=
          fun q ↦ (hs₁ q).of_le (by exact_mod_cast hn)
        have hs₂n : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ σ₂ t q) 0 :=
          fun q ↦ (hs₂ q).of_le (by exact_mod_cast hn)
        rw [iteratedDeriv_succ_parallelTransport_eq Γ ξ τ σ n hΓn hsn hode k,
          iteratedDeriv_succ_parallelTransport_eq Γ ξ τ σ₁ n hΓn hs₁n hode₁ k,
          iteratedDeriv_succ_parallelTransport_eq Γ ξ τ σ₂ n hΓn hs₂n hode₂ k]
        have hinner : ∀ p q : Fin d,
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * iteratedDeriv j (fun t ↦ Γ (ξ t) k p q) 0 *
                iteratedDeriv (n - j) (fun t ↦ σ t q) 0) =
              a * (∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * iteratedDeriv j (fun t ↦ Γ (ξ t) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0) +
              b * (∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * iteratedDeriv j (fun t ↦ Γ (ξ t) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₂ t q) 0) := by
          intro p q
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hlt : n - j < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j)
          rw [ih (n - j) hlt ((Nat.sub_le n j).trans hn) q]
          ring
        simp_rw [hinner, mul_add, mul_left_comm _ a, mul_left_comm _ b,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
  exact hmain m le_rfl k

/-- **Lemma B.1 (`lem:sig_tau_induction`, part 2 on actual ODE time derivatives)**: rescaling
$\vec{\tau} \mapsto c\vec{\tau}$ along the quasi-Euclidean ray $t \mapsto \vec{\xi}_0 + t\vec{\tau}$
with smoothly varying Christoffel symbols $\Gamma$ scales the $m$-th time derivative at $t = 0$
by $c^m$. -/
theorem iteratedDeriv_parallelTransport_smul_tau {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ₀ : Fin d → ℝ)
    (c : ℝ) (τ : Fin d → ℝ) (σ₁ σ₂ : ℝ → (Fin d → ℝ)) (m : ℕ)
    (hΓ : ∀ k μ ν : Fin d, ContDiffAt ℝ m (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k μ ν) 0)
    (hode₁ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₁ t k + christoffelLinOp (Γ (ξ₀ + t • τ)) τ (σ₁ t) k = 0)
    (hode₂ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₂ t k + christoffelLinOp (Γ (ξ₀ + t • (c • τ))) (c • τ) (σ₂ t) k = 0)
    (hs₁ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₁ t k) 0)
    (hs₂ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₂ t k) 0)
    (hinit : σ₂ 0 = σ₁ 0) (k : Fin d) :
    iteratedDeriv m (fun t ↦ σ₂ t k) 0 = c ^ m * iteratedDeriv m (fun t ↦ σ₁ t k) 0 := by
  have hξ_eq : ∀ t : ℝ, ξ₀ + t • (c • τ) = ξ₀ + (c * t) • τ := fun t ↦ by
    rw [smul_smul, mul_comm]
  have hΓ₂ : ∀ k μ ν : Fin d, ContDiffAt ℝ m (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k μ ν) 0 := by
    intro k μ ν
    have hfn : (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k μ ν) =
        fun t : ℝ ↦ Γ (ξ₀ + (c * t) • τ) k μ ν := funext fun t ↦ by rw [hξ_eq t]
    rw [hfn]
    have hmul : ContDiffAt ℝ m (fun t : ℝ ↦ c * t) 0 :=
      (contDiffAt_const (c := c)).mul contDiffAt_id
    have hΓ₀ : ContDiffAt ℝ m (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k μ ν) (c * 0) := by
      simpa only [mul_zero] using hΓ k μ ν
    exact hΓ₀.comp 0 hmul
  have hmain : ∀ n : ℕ, n ≤ m → ∀ k : Fin d,
      iteratedDeriv n (fun t ↦ σ₂ t k) 0 = c ^ n * iteratedDeriv n (fun t ↦ σ₁ t k) 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero =>
        intro _ k
        simp [hinit]
      | succ n =>
        intro hnm k
        have hn : n ≤ m := Nat.le_of_succ_le hnm
        have hΓ₁n : ∀ k μ ν : Fin d, ContDiffAt ℝ n (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k μ ν) 0 :=
          fun k μ ν ↦ (hΓ k μ ν).of_le (by exact_mod_cast hn)
        have hΓ₂n : ∀ k μ ν : Fin d,
            ContDiffAt ℝ n (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k μ ν) 0 :=
          fun k μ ν ↦ (hΓ₂ k μ ν).of_le (by exact_mod_cast hn)
        have hs₁n : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ σ₁ t q) 0 :=
          fun q ↦ (hs₁ q).of_le (by exact_mod_cast hn)
        have hs₂n : ∀ q : Fin d, ContDiffAt ℝ n (fun t ↦ σ₂ t q) 0 :=
          fun q ↦ (hs₂ q).of_le (by exact_mod_cast hn)
        rw [iteratedDeriv_succ_parallelTransport_eq Γ (fun t : ℝ ↦ ξ₀ + t • (c • τ)) (c • τ)
            σ₂ n hΓ₂n hs₂n hode₂ k,
          iteratedDeriv_succ_parallelTransport_eq Γ (fun t : ℝ ↦ ξ₀ + t • τ) τ σ₁ n
            hΓ₁n hs₁n hode₁ k]
        have hΓ_deriv : ∀ j ≤ n, ∀ p q : Fin d,
            iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k p q) 0 =
              c ^ j * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 := by
          intro j hjn p q
          have hfn : (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k p q) =
              fun t : ℝ ↦ Γ (ξ₀ + (c * t) • τ) k p q := funext fun t ↦ by rw [hξ_eq t]
          rw [hfn]
          have hΓj : ContDiffAt ℝ j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) (c * 0) := by
            rw [mul_zero]
            exact (hΓ k p q).of_le (by exact_mod_cast hjn.trans hn)
          simpa [mul_zero] using iteratedDeriv_comp_const_mul_at j hΓj
        have hinner : ∀ p q : Fin d,
            (∑ j ∈ Finset.range (n + 1),
              (n.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • (c • τ)) k p q) 0 *
                iteratedDeriv (n - j) (fun t ↦ σ₂ t q) 0) =
              c ^ n * (∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0) := by
          intro p q
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hlt : n - j < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n j)
          rw [hΓ_deriv j hjn p q, ih (n - j) hlt ((Nat.sub_le n j).trans hn) q]
          have hpow : c ^ j * c ^ (n - j) = c ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hjn]
          calc (n.choose j : ℝ) *
                (c ^ j * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0) *
                (c ^ (n - j) * iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0)
            _ = (c ^ j * c ^ (n - j)) * ((n.choose j : ℝ) *
                  iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0) := by ring
            _ = c ^ n * ((n.choose j : ℝ) *
                  iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0) := by rw [hpow]
        simp_rw [hinner, Pi.smul_apply, smul_eq_mul]
        have hpull : ∀ p : Fin d,
            (∑ q : Fin d, c * τ p * (c ^ n *
              (∑ j ∈ Finset.range (n + 1),
                (n.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 *
                  iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0))) =
              c ^ (n + 1) * (∑ q : Fin d, τ p *
                (∑ j ∈ Finset.range (n + 1),
                  (n.choose j : ℝ) * iteratedDeriv j (fun t : ℝ ↦ Γ (ξ₀ + t • τ) k p q) 0 *
                    iteratedDeriv (n - j) (fun t ↦ σ₁ t q) 0)) := by
          intro p
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [pow_succ']
          ring
        simp_rw [hpull, ← Finset.mul_sum]
        ring
  exact hmain m le_rfl k

/-- **Lemma B.1 (`lem:sig_tau_induction`, part 3 on actual ODE time derivatives for constant
Christoffel symbols $\Gamma_0$)**: rescaling $\Gamma_0 \mapsto c\Gamma_0$ scales the $m$-th time
derivative at $t = 0$ by $c^m$. -/
theorem iteratedDeriv_parallelTransport_smul_christoffel {d : ℕ}
    (c : ℝ) (Γ₀ : Fin d → Fin d → Fin d → ℝ) (τ : Fin d → ℝ)
    (σ₁ σ₂ : ℝ → (Fin d → ℝ)) (m : ℕ)
    (hode₁ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₁ t k + christoffelLinOp Γ₀ τ (σ₁ t) k = 0)
    (hode₂ : ∀ᶠ t in nhds (0 : ℝ), ∀ k : Fin d,
      curveVel σ₂ t k + christoffelLinOp (c • Γ₀) τ (σ₂ t) k = 0)
    (hs₁ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₁ t k) 0)
    (hs₂ : ∀ k : Fin d, ContDiffAt ℝ m (fun t ↦ σ₂ t k) 0)
    (hinit : σ₂ 0 = σ₁ 0) (k : Fin d) :
    iteratedDeriv m (fun t ↦ σ₂ t k) 0 = c ^ m * iteratedDeriv m (fun t ↦ σ₁ t k) 0 := by
  rw [iteratedDeriv_eq_sigmaTimeDerivAtZero (c • Γ₀) τ σ₂ m hode₂ hs₂ k,
    iteratedDeriv_eq_sigmaTimeDerivAtZero Γ₀ τ σ₁ m hode₁ hs₁ k,
    hinit, sigmaTimeDerivAtZero_smul_christoffel]
  simp [smul_eq_mul]

/-- Uniform $O(\|\vec{\tau}\|\|\vec{\sigma}_0\|)$ deviation bound derived directly from the
parallel transport ODE `IsChartParallelTransport` on small steps `(d^2 * M) * ‖τ‖ ≤ 1 / 2`. -/
theorem parallelTransport_sub_initial_le {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hpar : IsChartParallelTransport Γ ξ τ σ)
    (hint : ∀ k m l : Fin d,
      IntervalIntegrable (fun t ↦ τ m * Γ (ξ t) k m l * σ t l) MeasureTheory.volume 0 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hΓ_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k m l : Fin d, |Γ (ξ t) k m l| ≤ M)
    (hτ_small : (d : ℝ) ^ 2 * M * ‖τ‖ ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : Fin d, |σ t l - σ 0 l| ≤ (2 * (d : ℝ) ^ 2 * M) * ‖τ‖ * ‖σ 0‖ := by
  have hσ_cont : ContinuousOn σ (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun k t ht ↦ (hpar.hasDerivAt k t ht).continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn (fun t : ℝ ↦ ‖σ t - σ 0‖) (Icc (0 : ℝ) 1) :=
    (hσ_cont.sub continuousOn_const).norm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hnorm_cont
  set S : ℝ := ‖σ t₀ - σ 0‖
  have hS_nn : 0 ≤ S := norm_nonneg _
  have hσ_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l : Fin d, |σ t l| ≤ ‖σ 0‖ + S := by
    intro t ht l
    have hdiff_l : |σ t l - σ 0 l| ≤ S := by
      have h1 : |σ t l - σ 0 l| ≤ ‖σ t - σ 0‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (σ t - σ 0) l
      exact h1.trans (ht₀_max ht)
    have h0_l : |σ 0 l| ≤ ‖σ 0‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (σ 0) l
    calc |σ t l| = |(σ t l - σ 0 l) + σ 0 l| := by ring_nf
      _ ≤ |σ t l - σ 0 l| + |σ 0 l| := abs_add_le _ _
      _ ≤ S + ‖σ 0‖ := add_le_add hdiff_l h0_l
      _ = ‖σ 0‖ + S := add_comm _ _
  have hS_bound : S ≤ (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S) := by
    rw [show S = ‖σ t₀ - σ 0‖ from rfl, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hsub_uIcc : uIcc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht₀_mem.1]
      exact fun t ht ↦ ⟨ht.1, ht.2.trans ht₀_mem.2⟩
    have hderiv_k : ∀ t ∈ uIcc (0 : ℝ) t₀,
        HasDerivAt (fun s ↦ σ s k) (-christoffelLinOp (Γ (ξ t)) τ (σ t) k) t := by
      intro t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := hsub_uIcc ht
      have hvel : curveVel σ t k = -christoffelLinOp (Γ (ξ t)) τ (σ t) k := by
        linarith [hpar.ode_eq ht1 k]
      rw [← hvel]
      exact hpar.hasDerivAt k t ht1
    have hint_k01 : IntervalIntegrable
        (fun t ↦ -christoffelLinOp (Γ (ξ t)) τ (σ t) k) MeasureTheory.volume 0 1 := by
      have h_eq : (fun t ↦ -christoffelLinOp (Γ (ξ t)) τ (σ t) k) =
          fun t ↦ ∑ m : Fin d, ∑ l : Fin d, -(τ m * Γ (ξ t) k m l * σ t l) := by
        ext t; simp [christoffelLinOp_apply, Finset.sum_neg_distrib]
      rw [h_eq]
      exact intervalIntegrable_sum_fin fun m ↦
        (intervalIntegrable_sum_fin fun l ↦ (hint k m l).neg)
    have hint_k : IntervalIntegrable
        (fun t ↦ -christoffelLinOp (Γ (ξ t)) τ (σ t) k) MeasureTheory.volume 0 t₀ :=
      hint_k01.mono_set (by rw [uIcc_of_le zero_le_one]; exact hsub_uIcc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_k hint_k
    have hconst : ∀ t ∈ uIoc (0 : ℝ) t₀,
        ‖-christoffelLinOp (Γ (ξ t)) τ (σ t) k‖ ≤ (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S) := by
      intro t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 :=
        hsub_uIcc (uIoc_subset_uIcc ht)
      rw [Real.norm_eq_abs, abs_neg, christoffelLinOp_apply]
      have hterm : ∀ m l : Fin d, |τ m * Γ (ξ t) k m l * σ t l| ≤ M * ‖τ‖ * (‖σ 0‖ + S) := by
        intro m l
        rw [abs_mul, abs_mul]
        have hτm : |τ m| ≤ ‖τ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ m
        have h12 : |τ m| * |Γ (ξ t) k m l| ≤ ‖τ‖ * M :=
          mul_le_mul hτm (hΓ_bdd t ht1 k m l) (abs_nonneg _) (norm_nonneg τ)
        have h123 : |τ m| * |Γ (ξ t) k m l| * |σ t l| ≤ (‖τ‖ * M) * (‖σ 0‖ + S) :=
          mul_le_mul h12 (hσ_le t ht1 l) (abs_nonneg _) (mul_nonneg (norm_nonneg τ) hM)
        linarith
      have hsum : |∑ m : Fin d, ∑ l : Fin d, τ m * Γ (ξ t) k m l * σ t l| ≤
          ∑ _m : Fin d, ∑ _l : Fin d, M * ‖τ‖ * (‖σ 0‖ + S) :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ hterm m l
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq,
        mul_assoc, mul_left_comm, mul_comm] using hsum
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    rw [hftc, Real.norm_eq_abs] at hint_le
    have ht₀_abs : |t₀ - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht₀_mem.1]
      exact ht₀_mem.2
    have hmul : (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S) * |t₀ - 0| ≤
        (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S) := by
      simpa using mul_le_mul_of_nonneg_left ht₀_abs (by positivity)
    exact (le_trans hint_le hmul : |σ t₀ k - σ 0 k| ≤ (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S))
  have hS_half : S ≤ (2 * (d : ℝ) ^ 2 * M) * ‖τ‖ * ‖σ 0‖ := by
    have h1 : (d : ℝ) ^ 2 * M * ‖τ‖ * S ≤ (1 / 2 : ℝ) * S :=
      mul_le_mul_of_nonneg_right hτ_small hS_nn
    linarith [show (d : ℝ) ^ 2 * M * ‖τ‖ * (‖σ 0‖ + S) =
      (d : ℝ) ^ 2 * M * ‖τ‖ * ‖σ 0‖ + (d : ℝ) ^ 2 * M * ‖τ‖ * S by ring]
  intro t ht l
  have htl : |σ t l - σ 0 l| ≤ ‖σ t - σ 0‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (σ t - σ 0) l
  exact htl.trans ((ht₀_max ht).trans hS_half)

/-- Quadratic $O(\|\vec{\sigma}_0\| \|\vec{\tau}\|^2)$ bound on `transportSecondErrorTerm` derived
directly from `IsChartParallelTransport` on small steps `(d^2 * M) * ‖τ‖ ≤ 1 / 2`. -/
theorem abs_transportSecondErrorTerm_le {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ : Fin d → ℝ) (σ : ℝ → (Fin d → ℝ))
    (hpar : IsChartParallelTransport Γ ξ τ σ) (k : Fin d)
    (hint : ∀ j m l : Fin d,
      IntervalIntegrable (fun t ↦ τ m * Γ (ξ t) j m l * σ t l) MeasureTheory.volume 0 1)
    {M : ℝ} (hM : 0 ≤ M)
    (hΓ_bdd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j m l : Fin d, |Γ (ξ t) j m l| ≤ M)
    (hτ_small : (d : ℝ) ^ 2 * M * ‖τ‖ ≤ 1 / 2) :
    |transportSecondErrorTerm Γ ξ τ (σ 0) σ k| ≤
      2 * (d : ℝ) ^ 4 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 := by
  have hσ := parallelTransport_sub_initial_le Γ ξ τ σ hpar hint hM hΓ_bdd hτ_small
  rw [transportSecondErrorTerm_def]
  have hterm : ∀ m l : Fin d,
      |τ m * ∫ t in (0 : ℝ)..1, (σ t l - σ 0 l) * Γ (ξ t) k m l| ≤
        2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 := by
    intro m l
    rw [abs_mul]
    have hτm : |τ m| ≤ ‖τ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ m
    have hint_le : |∫ t in (0 : ℝ)..1, (σ t l - σ 0 l) * Γ (ξ t) k m l| ≤
        2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ := by
      have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
          ‖(σ t l - σ 0 l) * Γ (ξ t) k m l‖ ≤ 2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ := by
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs, abs_mul]
        have hprod := mul_le_mul (hσ t ht' l) (hΓ_bdd t ht' k m l) (abs_nonneg _)
          (by positivity)
        linarith [show 2 * (d : ℝ) ^ 2 * M * ‖τ‖ * ‖σ 0‖ * M =
          2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ by ring]
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hmul := mul_le_mul hτm hint_le (abs_nonneg _) (norm_nonneg τ)
    linarith [show ‖τ‖ * (2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖) =
      2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 by ring]
  have hsum1 : |∑ m : Fin d, ∑ l : Fin d,
      τ m * ∫ t in (0 : ℝ)..1, (σ t l - σ 0 l) * Γ (ξ t) k m l| ≤
      ∑ m : Fin d, ∑ l : Fin d, 2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ hterm m l
  have hcard : (∑ _m : Fin d, ∑ _l : Fin d, 2 * (d : ℝ) ^ 2 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2) =
      2 * (d : ℝ) ^ 4 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hsum1.trans_eq hcard

/-- Quadratic $O(\|\vec{\sigma}_0\| \|\vec{\tau}\|^2)$ bound on `transportFirstErrorTerm` when
the Christoffel symbols vanish at the basepoint and satisfy
$|\Gamma^k_{ml}(\vec{\xi}(t))| \le L \|\vec{\tau}\|$. -/
theorem abs_transportFirstErrorTerm_le_of_vanishing_basepoint {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) (τ σ₀ : Fin d → ℝ) (k : Fin d) {L : ℝ}
    (hΓ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ m l : Fin d, |Γ (ξ t) k m l| ≤ L * ‖τ‖) :
    |transportFirstErrorTerm Γ ξ τ σ₀ k| ≤
      (d : ℝ) ^ 2 * L * ‖σ₀‖ * ‖τ‖ ^ 2 := by
  rw [transportFirstErrorTerm_def]
  have hterm : ∀ m l : Fin d,
      |τ m * σ₀ l * ∫ t in (0 : ℝ)..1, Γ (ξ t) k m l| ≤ L * ‖σ₀‖ * ‖τ‖ ^ 2 := by
    intro m l
    rw [abs_mul, abs_mul]
    have hτm : |τ m| ≤ ‖τ‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm τ m
    have hσl : |σ₀ l| ≤ ‖σ₀‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm σ₀ l
    have hint_le : |∫ t in (0 : ℝ)..1, Γ (ξ t) k m l| ≤ L * ‖τ‖ := by
      have hbound : ∀ t ∈ uIoc (0 : ℝ) 1, ‖Γ (ξ t) k m l‖ ≤ L * ‖τ‖ := by
        intro t ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := by
          rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc ht
        rw [Real.norm_eq_abs]; exact hΓ t ht' m l
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have h12 : |τ m| * |σ₀ l| ≤ ‖τ‖ * ‖σ₀‖ :=
      mul_le_mul hτm hσl (abs_nonneg _) (norm_nonneg τ)
    have h123 := mul_le_mul h12 hint_le (abs_nonneg _)
      (mul_nonneg (norm_nonneg τ) (norm_nonneg σ₀))
    linarith [show ‖τ‖ * ‖σ₀‖ * (L * ‖τ‖) = L * ‖σ₀‖ * ‖τ‖ ^ 2 by ring]
  have hsum1 : |∑ m : Fin d, ∑ l : Fin d,
      τ m * σ₀ l * ∫ t in (0 : ℝ)..1, Γ (ξ t) k m l| ≤
      ∑ m : Fin d, ∑ l : Fin d, L * ‖σ₀‖ * ‖τ‖ ^ 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦ hterm m l
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq,
    mul_assoc, mul_left_comm, mul_comm] using hsum1

/-- Full uniform $O(\|\vec{\sigma}_0\| \|\vec{\tau}\|^2)$ bound on the vector transport
approximation error $|\sigma_0^k - \sigma^k(1)|$ along quasi-Euclidean updates `t ↦ ξ₀ + t • τ`
when basepoint Christoffel symbols vanish ($\Gamma(\vec{\xi}_0) = 0$) and are locally Lipschitz and
continuous on `Metric.ball ξ₀ r₀`. Both `r > 0` and `K ≥ 0` depend only on `(d, Γ, ξ₀, r₀, L)`,
never on `τ` or `σ`. -/
theorem abs_transportError_le_of_vanishing_basepoint {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ₀ : Fin d → ℝ)
    {r₀ L : ℝ} (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hΓ₀ : ∀ k m l : Fin d, Γ ξ₀ k m l = 0)
    (hΓ_lip : ∀ x ∈ Metric.ball ξ₀ r₀, ∀ k m l : Fin d, |Γ x k m l - Γ ξ₀ k m l| ≤ L * ‖x - ξ₀‖)
    (hΓ_cont : ∀ k m l : Fin d, ContinuousOn (fun x ↦ Γ x k m l) (Metric.ball ξ₀ r₀)) :
    ∃ r > 0, ∃ K ≥ 0, ∀ τ ∈ Metric.ball (0 : Fin d → ℝ) r,
      ∀ σ : ℝ → (Fin d → ℝ),
        IsChartParallelTransport Γ (fun t ↦ ξ₀ + t • τ) τ σ →
        ∀ k : Fin d, |identityVectorTransport (σ 0) k - σ 1 k| ≤ K * ‖σ 0‖ * ‖τ‖ ^ 2 := by
  let M : ℝ := L * r₀
  have hM : 0 ≤ M := mul_nonneg hL hr₀.le
  let r : ℝ := min r₀ (1 / (2 * ((d : ℝ) ^ 2 * M + 1)))
  have hr_pos : 0 < r := lt_min hr₀ (by positivity)
  let K : ℝ := (d : ℝ) ^ 2 * L + 2 * (d : ℝ) ^ 4 * M ^ 2
  refine ⟨r, hr_pos, K, by positivity, fun τ hτ σ hpar k ↦ ?_⟩
  have hτ_lt : ‖τ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hτ
  have hτ_r₀ : ‖τ‖ < r₀ := lt_of_lt_of_le hτ_lt (min_le_left _ _)
  have hτ_small : (d : ℝ) ^ 2 * M * ‖τ‖ ≤ 1 / 2 := by
    have hle : ‖τ‖ ≤ 1 / (2 * ((d : ℝ) ^ 2 * M + 1)) :=
      (lt_of_lt_of_le hτ_lt (min_le_right _ _)).le
    have hden : 0 < (d : ℝ) ^ 2 * M + 1 := by positivity
    calc (d : ℝ) ^ 2 * M * ‖τ‖
      _ ≤ ((d : ℝ) ^ 2 * M + 1) * (1 / (2 * ((d : ℝ) ^ 2 * M + 1))) := by
          refine mul_le_mul (by linarith) hle (norm_nonneg _) hden.le
      _ = 1 / 2 := by field_simp
  have hpath_ball : ∀ t ∈ Icc (0 : ℝ) 1, ξ₀ + t • τ ∈ Metric.ball ξ₀ r₀ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg τ)
      _ = ‖τ‖ := one_mul _
      _ < r₀ := hτ_r₀
  have hΓ_lip_t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j m l : Fin d, |Γ (ξ₀ + t • τ) j m l| ≤ L * ‖τ‖ := by
    intro t ht j m l
    have hx := hΓ_lip (ξ₀ + t • τ) (hpath_ball t ht) j m l
    rw [hΓ₀ j m l, sub_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg τ) ht.2) hL)
  have hΓ_bdd_t : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j m l : Fin d, |Γ (ξ₀ + t • τ) j m l| ≤ M :=
    fun t ht j m l ↦ (hΓ_lip_t t ht j m l).trans (mul_le_mul_of_nonneg_left hτ_r₀.le hL)
  have hpath_cont : ContinuousOn (fun t : ℝ ↦ ξ₀ + t • τ) (Icc (0 : ℝ) 1) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  have hσ_cont : ∀ l : Fin d, ContinuousOn (fun t : ℝ ↦ σ t l) (Icc (0 : ℝ) 1) :=
    fun l t ht ↦ (hpar.hasDerivAt l t ht).continuousAt.continuousWithinAt
  have hΓ_cont_t : ∀ j m l : Fin d,
      ContinuousOn (fun t : ℝ ↦ Γ (ξ₀ + t • τ) j m l) (Icc (0 : ℝ) 1) :=
    fun j m l ↦ (hΓ_cont j m l).comp hpath_cont (fun t ht ↦ hpath_ball t ht)
  have hintΓ : ∀ m l : Fin d,
      IntervalIntegrable (fun t ↦ Γ (ξ₀ + t • τ) k m l) MeasureTheory.volume 0 1 :=
    fun m l ↦ (hΓ_cont_t k m l).intervalIntegrable_of_Icc zero_le_one
  have hintΔ : ∀ m l : Fin d,
      IntervalIntegrable (fun t ↦ (σ t l - σ 0 l) * Γ (ξ₀ + t • τ) k m l)
        MeasureTheory.volume 0 1 :=
    fun m l ↦ (((hσ_cont l).sub continuousOn_const).mul
      (hΓ_cont_t k m l)).intervalIntegrable_of_Icc zero_le_one
  have hint_full : ∀ j m l : Fin d,
      IntervalIntegrable (fun t ↦ τ m * Γ (ξ₀ + t • τ) j m l * σ t l)
        MeasureTheory.volume 0 1 :=
    fun j m l ↦ ((continuousOn_const.mul (hΓ_cont_t j m l)).mul
      (hσ_cont l)).intervalIntegrable_of_Icc zero_le_one
  rw [chartVectorTransport_sub_parallelTransport_decomp Γ (fun t ↦ ξ₀ + t • τ) τ σ hpar k
    hintΓ hintΔ]
  have h1 := abs_transportFirstErrorTerm_le_of_vanishing_basepoint
    Γ (fun t ↦ ξ₀ + t • τ) τ (σ 0) k (fun t ht m l ↦ hΓ_lip_t t ht k m l)
  have h2 := abs_transportSecondErrorTerm_le Γ (fun t ↦ ξ₀ + t • τ) τ σ hpar k
    hint_full hM hΓ_bdd_t hτ_small
  have htri := abs_add_le (transportFirstErrorTerm Γ (fun t ↦ ξ₀ + t • τ) τ (σ 0) k)
    (transportSecondErrorTerm Γ (fun t ↦ ξ₀ + t • τ) τ (σ 0) σ k)
  linarith [show K * ‖σ 0‖ * ‖τ‖ ^ 2 =
    (d : ℝ) ^ 2 * L * ‖σ 0‖ * ‖τ‖ ^ 2 + 2 * (d : ℝ) ^ 4 * M ^ 2 * ‖σ 0‖ * ‖τ‖ ^ 2 by
      dsimp [K]; ring]

/-- Pullback-Riemannian-metric version of the uniform
$O(\|\vec{\sigma}_0\|_{\overline{\mathfrak{g}}}\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$
transport error bound along quasi-Euclidean updates `t ↦ ξ₀ + t • τ` under vanishing basepoint
Christoffel symbols ($\Gamma(\vec{\xi}_0) = 0$) and local Lipschitz regularity on
`Metric.ball ξ₀ r₀`. Both `r > 0` and `K ≥ 0` sit outside `τ` and `σ`. -/
theorem pullbackMetric_transportError_le_of_vanishing_basepoint {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hpos : ∀ v ≠ 0, 0 < g_p v v)
    (hcont : Continuous (fun p : F × F ↦ g_p p.1 p.2))
    {Dφ_inv : (Fin d → ℝ) →ₗ[ℝ] F} (hinj : Function.Injective Dφ_inv)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ₀ : Fin d → ℝ)
    {r₀ L : ℝ} (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hΓ₀ : ∀ k m l : Fin d, Γ ξ₀ k m l = 0)
    (hΓ_lip : ∀ x ∈ Metric.ball ξ₀ r₀, ∀ k m l : Fin d, |Γ x k m l - Γ ξ₀ k m l| ≤ L * ‖x - ξ₀‖)
    (hΓ_cont : ∀ k m l : Fin d, ContinuousOn (fun x ↦ Γ x k m l) (Metric.ball ξ₀ r₀)) :
    ∃ r > 0, ∃ K ≥ 0, ∀ τ ∈ Metric.ball (0 : Fin d → ℝ) r,
      ∀ σ : ℝ → (Fin d → ℝ),
        IsChartParallelTransport Γ (fun t ↦ ξ₀ + t • τ) τ σ →
        pullbackMetric g_p Dφ_inv (identityVectorTransport (σ 0) - σ 1)
            (identityVectorTransport (σ 0) - σ 1) ≤
          K * (pullbackMetric g_p Dφ_inv (σ 0) (σ 0)) *
            (pullbackMetric g_p Dφ_inv τ τ) ^ 2 := by
  obtain ⟨c_g, C_g, hc_g, hc_le, hequiv⟩ :=
    pullbackMetric_equiv_norm_sq g_p hpos hcont hinj
  have hCg_nn : 0 ≤ C_g := (hc_g.trans_le hc_le).le
  obtain ⟨r, hr_pos, K_coord, hK_nn, hcoord⟩ :=
    abs_transportError_le_of_vanishing_basepoint Γ ξ₀ hr₀ hL hΓ₀ hΓ_lip hΓ_cont
  refine ⟨r, hr_pos, C_g * K_coord ^ 2 / c_g ^ 3, by positivity, fun τ hτ σ hpar ↦ ?_⟩
  let Δ := identityVectorTransport (σ 0) - σ 1
  have hcomp : ∀ k : Fin d, |Δ k| ≤ K_coord * ‖σ 0‖ * ‖τ‖ ^ 2 :=
    fun k ↦ hcoord τ hτ σ hpar k
  have hnorm_Δ : ‖Δ‖ ≤ K_coord * ‖σ 0‖ * ‖τ‖ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    simpa [Real.norm_eq_abs] using hcomp k
  have h1 : pullbackMetric g_p Dφ_inv Δ Δ ≤ C_g * ‖Δ‖ ^ 2 := (hequiv Δ).2
  have h2 : ‖Δ‖ ^ 2 ≤ K_coord ^ 2 * ‖σ 0‖ ^ 2 * (‖τ‖ ^ 2) ^ 2 := by
    calc ‖Δ‖ ^ 2
      _ ≤ (K_coord * ‖σ 0‖ * ‖τ‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_Δ 2
      _ = K_coord ^ 2 * ‖σ 0‖ ^ 2 * (‖τ‖ ^ 2) ^ 2 := by ring
  have hσ_g : ‖σ 0‖ ^ 2 ≤ pullbackMetric g_p Dφ_inv (σ 0) (σ 0) / c_g :=
    (le_div_iff₀ hc_g).2 (by rw [mul_comm]; exact (hequiv (σ 0)).1)
  have hτ_g : ‖τ‖ ^ 2 ≤ pullbackMetric g_p Dφ_inv τ τ / c_g :=
    (le_div_iff₀ hc_g).2 (by rw [mul_comm]; exact (hequiv τ).1)
  have hτ_g2 : (‖τ‖ ^ 2) ^ 2 ≤ (pullbackMetric g_p Dφ_inv τ τ / c_g) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hτ_g 2
  have hσ_nn : 0 ≤ pullbackMetric g_p Dφ_inv (σ 0) (σ 0) :=
    le_trans (by positivity) (hequiv (σ 0)).1
  have hprod : ‖σ 0‖ ^ 2 * (‖τ‖ ^ 2) ^ 2 ≤
      (pullbackMetric g_p Dφ_inv (σ 0) (σ 0) / c_g) *
        (pullbackMetric g_p Dφ_inv τ τ / c_g) ^ 2 :=
    mul_le_mul hσ_g hτ_g2 (sq_nonneg _) (div_nonneg hσ_nn hc_g.le)
  calc
    pullbackMetric g_p Dφ_inv Δ Δ
      ≤ C_g * ‖Δ‖ ^ 2 := h1
    _ ≤ C_g * (K_coord ^ 2 * ‖σ 0‖ ^ 2 * (‖τ‖ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left h2 hCg_nn
    _ = C_g * K_coord ^ 2 * (‖σ 0‖ ^ 2 * (‖τ‖ ^ 2) ^ 2) := by ring
    _ ≤ C_g * K_coord ^ 2 * ((pullbackMetric g_p Dφ_inv (σ 0) (σ 0) / c_g) *
          (pullbackMetric g_p Dφ_inv τ τ / c_g) ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (C_g * K_coord ^ 2 / c_g ^ 3) * pullbackMetric g_p Dφ_inv (σ 0) (σ 0) *
          (pullbackMetric g_p Dφ_inv τ τ) ^ 2 := by ring

/-- In 1D with non-vanishing constant Christoffel symbol $\Gamma = 1$, along the quasi-Euclidean
path $\xi(t) = t\tau_0$, the exact parallel transport solution $\sigma(t) = e^{-t\tau}\sigma_0$
satisfies the parallel transport ODE, has iterated derivative
`iteratedDeriv m (fun t ↦ σ t 0) 0 = (-τ₀) ^ m * s₀ = sigmaTimeDerivAtZero`, and has error
$\sigma_0 - \sigma(1) = (1 - e^{-\tau})\sigma_0$ with nonzero linear derivative $\sigma_0$ at
$\tau = 0$ (order $\Theta(|\sigma_0| |\tau|)$ rather than $O(|\sigma_0| |\tau|^2)$ when
$\Gamma(\vec{\xi}_0) \neq 0$). -/
theorem transportError_first_order_of_const_christoffel (τ₀ s₀ : ℝ) :
    let Γ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
    let ξ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t * τ₀
    let τ : Fin 1 → ℝ := fun _ ↦ τ₀
    let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(t * τ₀)) * s₀
    IsChartParallelTransport Γ ξ τ σ ∧
      (∀ m : ℕ, iteratedDeriv m (fun t ↦ σ t 0) 0 =
        sigmaTimeDerivAtZero (fun _ _ _ ↦ 1) τ (σ 0) m 0) ∧
      identityVectorTransport (σ 0) 0 - σ 1 0 = (1 - Real.exp (-τ₀)) * s₀ ∧
      HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-u)) * s₀) s₀ 0 := by
  dsimp only
  let ξ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t * τ₀
  let τ : Fin 1 → ℝ := fun _ ↦ τ₀
  let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(t * τ₀)) * s₀
  have hξ : ∀ k : Fin 1, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s k) (τ k) t :=
    fun _ t _ ↦ by simpa [ξ, τ] using (hasDerivAt_id' t).mul_const τ₀
  have hderiv : ∀ t : ℝ, ∀ k : Fin 1,
      HasDerivAt (fun s ↦ σ s k) (-τ₀ * Real.exp (-(t * τ₀)) * s₀) t := by
    intro t k
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s * τ₀)) (-(1 * τ₀)) t :=
      ((hasDerivAt_id' t).mul_const τ₀).neg
    convert h1.exp.mul_const s₀ using 1
    ring
  have hode : ∀ t : ℝ, ∀ k : Fin 1,
      curveVel σ t k + christoffelLinOp (fun _ _ _ ↦ 1) τ (σ t) k = 0 := by
    intro t k
    have hvel : curveVel σ t k = -τ₀ * Real.exp (-(t * τ₀)) * s₀ := (hderiv t k).deriv
    rw [hvel, christoffelLinOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp [τ, σ]
    ring
  have hsmooth : ∀ k : Fin 1, ContDiff ℝ ⊤ (fun t ↦ σ t k) := fun k ↦
    ((contDiff_id.mul contDiff_const).neg.exp).mul contDiff_const
  obtain ⟨hpar, hiter⟩ := iteratedDeriv_eq_sigmaTimeDerivAtZero_of_global
    (fun _ _ _ ↦ 1) ξ τ σ hξ hode hsmooth
  refine ⟨hpar, fun m ↦ hiter m 0, ?_, ?_⟩
  · simp only [identityVectorTransport_apply, zero_mul, neg_zero, Real.exp_zero, one_mul]
    ring
  · have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h3 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (-(Real.exp (-0) * (-1))) 0 :=
      h1.exp.const_sub 1
    simpa using h3.mul_const s₀

/-- In 1D with spatially varying Christoffel symbol $\Gamma_c(\xi) = c\,\xi$ along $\xi(t) =
t\tau_0$, the exact parallel transport solution $\sigma_c(t) = s_0 e^{-\frac{1}{2} c\tau_0^2 t^2}$
satisfies `IsChartParallelTransport`, $\dot{\sigma}_c(0) = 0$, and
$\ddot{\sigma}_c(0) = -c\,\tau_0^2 s_0$ (scaling linearly in $c$ when $\partial \Gamma \neq 0$),
and at $\xi_0 = 0$ genuinely realizes the hypotheses of
`abs_transportError_le_of_vanishing_basepoint` and
`pullbackMetric_transportError_le_of_vanishing_basepoint` on a non-flat connection. -/
theorem transportSecondDeriv_varying_christoffel (c τ₀ s₀ : ℝ) :
    let Γ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun x _ _ _ ↦ c * x 0
    let ξ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t * τ₀
    let τ : Fin 1 → ℝ := fun _ ↦ τ₀
    let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * c * τ₀ ^ 2 * t ^ 2) * s₀
    IsChartParallelTransport Γ ξ τ σ ∧
      curveVel σ 0 0 = 0 ∧
      curveAcc σ 0 0 = -(c * τ₀ ^ 2 * s₀) := by
  dsimp only
  let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * c * τ₀ ^ 2 * t ^ 2) * s₀
  have hvel : ∀ t : ℝ, ∀ k : Fin 1,
      HasDerivAt (fun s ↦ σ s k) (-(c * τ₀ ^ 2 * t) * σ t k) t := by
    intro t k
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * c * τ₀ ^ 2 * s ^ 2)
        (-(c * τ₀ ^ 2 * t)) t := by
      convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ) * c * τ₀ ^ 2) using 1
      ring
    convert h1.exp.mul_const s₀ using 1
    · dsimp [σ]; ring
  have hvel_eq : ∀ t : ℝ, ∀ k : Fin 1, curveVel σ t k = -(c * τ₀ ^ 2 * t) * σ t k :=
    fun t k ↦ (hvel t k).deriv
  have hvel_fn : (fun s : ℝ ↦ curveVel σ s 0) = fun s : ℝ ↦ -(c * τ₀ ^ 2 * s) * σ s 0 := by
    ext s; exact hvel_eq s 0
  have hacc0 : HasDerivAt (fun s : ℝ ↦ curveVel σ s 0) (-(c * τ₀ ^ 2 * s₀)) 0 := by
    rw [hvel_fn]
    have hl : HasDerivAt (fun s : ℝ ↦ -(c * τ₀ ^ 2 * s)) (-(c * τ₀ ^ 2)) 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_mul (c * τ₀ ^ 2)).neg using 1; simp
    have hr : HasDerivAt (fun s : ℝ ↦ σ s 0) (-(c * τ₀ ^ 2 * 0) * σ 0 0) 0 := hvel 0 0
    convert hl.mul hr using 1
    simp [σ]
  refine ⟨⟨fun _ t _ ↦ by simpa using (hasDerivAt_id' t).mul_const τ₀,
      fun k t _ ↦ (hvel t k).differentiableAt, ?_⟩, ?_, hacc0.deriv⟩
  · intro t _ k
    rw [hvel_eq t k, christoffelLinOp_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    ring
  · rw [hvel_eq 0 0]
    ring

/-- **Joint intended-domain non-vacuity for vanishing-basepoint
$O(\|\vec{\sigma}_0\|\|\vec{\tau}\|^2)$ bounds**: the non-flat connection $\Gamma(\xi) = \xi$ at
$\xi_0 = 0$ satisfies all hypotheses of `abs_transportError_le_of_vanishing_basepoint` and
`pullbackMetric_transportError_le_of_vanishing_basepoint`, and its exact parallel transport
curve $\sigma(t) = e^{-\frac{1}{2}\tau_0^2 t^2} s_0$ satisfies the uniform quadratic bound. -/
theorem transportError_second_order_of_vanishing_basepoint_1d :
    let Γ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun x _ _ _ ↦ x 0
    let ξ₀ : Fin 1 → ℝ := 0
    ∃ r > 0, ∃ K ≥ 0, ∀ τ ∈ Metric.ball (0 : Fin 1 → ℝ) r, ∀ s₀ : ℝ,
      let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * (τ 0) ^ 2 * t ^ 2) * s₀
      IsChartParallelTransport Γ (fun t ↦ ξ₀ + t • τ) τ σ ∧
        |identityVectorTransport (σ 0) 0 - σ 1 0| ≤ K * ‖σ 0‖ * ‖τ‖ ^ 2 := by
  dsimp only
  let Γ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun x _ _ _ ↦ x 0
  have hΓ₀ : ∀ k m l : Fin 1, Γ 0 k m l = 0 := fun _ _ _ ↦ rfl
  have hΓ_lip : ∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∀ k m l : Fin 1,
      |Γ x k m l - Γ 0 k m l| ≤ (1 : ℝ) * ‖x - 0‖ := fun x _ _ _ _ ↦ by
    simp only [Γ, sub_zero, one_mul]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
  have hΓ_cont : ∀ k m l : Fin 1,
      ContinuousOn (fun x : Fin 1 → ℝ ↦ Γ x k m l) (Metric.ball 0 1) :=
    fun _ _ _ ↦ (continuous_apply (0 : Fin 1)).continuousOn
  obtain ⟨r, hr, K, hK, hbound⟩ := abs_transportError_le_of_vanishing_basepoint
    Γ 0 zero_lt_one zero_le_one hΓ₀ hΓ_lip hΓ_cont
  refine ⟨r, hr, K, hK, fun τ hτ s₀ ↦ ?_⟩
  let σ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * (τ 0) ^ 2 * t ^ 2) * s₀
  have hpar_raw := (transportSecondDeriv_varying_christoffel 1 (τ 0) s₀).1
  have hξ : (fun t : ℝ ↦ (0 : Fin 1 → ℝ) + t • τ) = fun t (_ : Fin 1) ↦ t * τ 0 := by
    ext t i; fin_cases i; simp [smul_eq_mul]
  have hτ_eq : (fun (_ : Fin 1) ↦ τ 0) = τ := by
    ext i; fin_cases i; rfl
  have hpar : IsChartParallelTransport Γ (fun t ↦ 0 + t • τ) τ σ := by
    rw [hξ, ← hτ_eq]
    simpa [Γ, σ] using hpar_raw
  exact ⟨hpar, hbound τ hτ σ hpar 0⟩

/-- **Counterexample to non-constant-$\Gamma$ degree-$d$ homogeneity in Lemma B.1**
(`lem:sig_tau_induction`, `ex_supplement.tex` lines 99–104): for $\Gamma_0(\xi) = \xi$,
$\tau_0 = 1$, $s_0 = 1$, rescaling $\Gamma_0 \mapsto 2\Gamma_0$ multiplies $\ddot{\sigma}(0)$
by $2$ ($-2$) rather than $2^2$ ($-4$). -/
theorem lemma_b1_nonconstant_christoffel_counterexample :
    let Γ₀ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun x _ _ _ ↦ x 0
    let ξ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t * 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1
    let σ₁ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * 1 * 1 ^ 2 * t ^ 2) * 1
    let σ₂ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * 2 * 1 ^ 2 * t ^ 2) * 1
    IsChartParallelTransport ((1 : ℝ) • Γ₀) ξ τ σ₁ ∧
      IsChartParallelTransport ((2 : ℝ) • Γ₀) ξ τ σ₂ ∧
      curveAcc σ₂ 0 0 = -2 ∧
      (2 : ℝ) ^ 2 * curveAcc σ₁ 0 0 = -4 ∧
      curveAcc σ₂ 0 0 ≠ (2 : ℝ) ^ 2 * curveAcc σ₁ 0 0 := by
  dsimp only
  have h1 := transportSecondDeriv_varying_christoffel 1 1 1
  have h2 := transportSecondDeriv_varying_christoffel 2 1 1
  dsimp only at h1 h2
  have h1_ode : IsChartParallelTransport
      ((1 : ℝ) • (fun x (_ _ _ : Fin 1) ↦ x 0)) (fun t _ ↦ t * 1) (fun _ ↦ 1)
      (fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * 1 * 1 ^ 2 * t ^ 2) * 1) := by
    convert h1.1 using 1
  have h2_ode : IsChartParallelTransport
      ((2 : ℝ) • (fun x (_ _ _ : Fin 1) ↦ x 0)) (fun t _ ↦ t * 1) (fun _ ↦ 1)
      (fun t _ ↦ Real.exp (-(1 / 2 : ℝ) * 2 * 1 ^ 2 * t ^ 2) * 1) := by
    convert h2.1 using 1
  have hc1 : curveAcc (fun t (_ : Fin 1) ↦ Real.exp (-(1 / 2 : ℝ) * 1 * 1 ^ 2 * t ^ 2) * 1) 0 0 =
      -1 := by
    simpa using h1.2.2
  have hc2 : curveAcc (fun t (_ : Fin 1) ↦ Real.exp (-(1 / 2 : ℝ) * 2 * 1 ^ 2 * t ^ 2) * 1) 0 0 =
      -2 := by
    simpa using h2.2.2
  refine ⟨h1_ode, h2_ode, hc2, by rw [hc1]; norm_num, ?_⟩
  rw [hc1, hc2]; norm_num

end VectorTransport

end Papers.arxiv_2501_12678
