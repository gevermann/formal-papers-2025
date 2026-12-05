module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Lawrie, Oliver M. Brown, "A
   Flux-Tunable Discrete Angular Filter", arXiv:2510.06395 (v2),
   https://arxiv.org/abs/2510.06395, DOI: https://doi.org/10.12693/APhysPolA.148.S25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06395.QuantumGraph
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Vertex Scattering Matrix, Schur Complement Reduction, and Closed-Form Transmission

This module formalizes the scattering-matrix derivation of Section 2 of Lawrie and Brown
(`arXiv:2510.06395v2`, `apssamp.tex`):

1. **Vertex scattering coefficients**: $\tau(k;\lambda) = \frac{2ik}{4ik - \lambda}$ and
   $\rho(k;\lambda) = \tau(k;\lambda) - 1$ for a 4-valent $\delta$-type vertex, derived directly
   from `SatisfiesDeltaBC` on gauge-transformed plane waves (`delta_vertex_scattering_relation`)
   together with the Kirchhoff–Neumann ($\lambda = 0$) and Dirichlet ($\lambda \to \infty$) limits.
2. **Block vertex scattering and bond phase matrices**: $S_{\mathcal{LL}} = S_{\mathcal{BB}} =
   \tau \mathbb{E}_2 - \mathbb{I}_2$, $S_{\mathcal{LB}} = S_{\mathcal{BL}} = \tau \mathbb{E}_2$,
   and the non-reciprocal Aharonov–Bohm bond transfer matrix
   $P(k, \ell_\mu, \kappa_y, \mu, \ell, \Phi)$ mapping $\mathbf{a}_{\mathcal{B}}^{\mathrm{out}}$
   to $\mathbf{a}_{\mathcal{B}}^{\mathrm{in}}$.
3. **Schur complement lead scattering matrix $S_\mu$**: Explicit inversion of
   $I_2 - P S_{\mathcal{BB}}$ and proof that
   $S_\mu = S_{\mathcal{LL}} + S_{\mathcal{LB}} (I_2 - P S_{\mathcal{BB}})^{-1} P S_{\mathcal{BL}}$
   has the symmetric $2 \times 2$ form $\begin{pmatrix} r_\mu & t_\mu \\ t_\mu & r_\mu
   \end{pmatrix}$ with closed-form transmission coefficient
   (Eq. (`\ref{eq: Transmission Definition}`)):
   $$t_\mu = \frac{i \sin(k \ell_\mu)}{\cos(\kappa_y \mu \ell - \Phi) - \cos(k \ell_\mu) +
   i \sin(k \ell_\mu)\left(1 - \frac{\lambda}{2ik}\right)}, \quad r_\mu = t_\mu - 1,$$
   and proof of non-reciprocity of the bond transfer matrix $P \ne P^\top$ whenever
   $\sin(\kappa_y \mu \ell - \Phi) \ne 0$.

## Main declarations

- `vertexTau`, `vertexRho`, `four_I_mul_k_sub_ofReal_ne_zero`, `delta_vertex_scattering_relation`,
  `vertexTau_zero_lam`, `vertexTau_tendsto_dirichlet`
- `onesMat2`, `vertexDiagBlock`, `vertexCrossBlock`, `bondPhaseMat`,
  `bondPhaseMat_ne_transpose_of_sin_ne_zero`, `schurLeadScattering`
- `filterDenom`, `filterTrans`, `filterRefl`, `schurLeadScattering_eq_matrix`,
  `schur_reduction_solves_coupled_system`

## Source correspondence

- `apssamp.tex`:
  - Section 2, Eq. (`\ref{eq: Vertex Transmission and Reflection}`) and the unlabelled limit
    equation (lines 252–264): vertex coefficients $\tau(k;\lambda), \rho(k;\lambda)$ and
    Kirchhoff/Dirichlet limits.
  - Section 2, Eqs. (`\ref{eq: Scattering 1}`)–(`\ref{eq: Filter Scattering Matrix}`), lines
    275–302: block scattering equations and Schur complement $S_\mu$.
  - Section 2, Eqs. (`\ref{eq:transfer}`)–(`\ref{eq: Transmission Definition}`), lines 325–345:
    bond phase matrix $P$, $2\times 2$ filter scattering matrix $S_\mu$, closed-form $t_\mu$ and
    $r_\mu = t_\mu - 1$.
-/

public section

namespace Papers.arxiv_2510_06395

open Complex Matrix Topology

/-! ### 1. 4-Valent $\delta$-Vertex Scattering Coefficients -/

/-- Vertex transmission coefficient $\tau(k; \lambda) = \frac{2ik}{4ik - \lambda}$ for a $4$-valent
$\delta$-type junction (Eq. (`\ref{eq: Vertex Transmission and Reflection}`) with $v = 4$). -/
@[expose] noncomputable def vertexTau (k : ℝ) (lam : ℂ) : ℂ :=
  (2 * I * (k : ℂ)) / (4 * I * (k : ℂ) - lam)

lemma vertexTau_def (k : ℝ) (lam : ℂ) :
    vertexTau k lam = (2 * I * (k : ℂ)) / (4 * I * (k : ℂ) - lam) := rfl

/-- Vertex reflection coefficient $\rho(k; \lambda) = \tau(k; \lambda) - 1$ for a $4$-valent
$\delta$-type junction (Eq. (`\ref{eq: Vertex Transmission and Reflection}`)). -/
@[expose] noncomputable def vertexRho (k : ℝ) (lam : ℂ) : ℂ :=
  vertexTau k lam - 1

lemma vertexRho_def (k : ℝ) (lam : ℂ) : vertexRho k lam = vertexTau k lam - 1 := rfl

/-- Non-vanishing of the $4$-valent $\delta$-vertex denominator $4ik - \lambda$ when $k \ne 0$
and $\lambda \in \mathbb{R}$. -/
lemma four_I_mul_k_sub_ofReal_ne_zero {k : ℝ} (hk : k ≠ 0) (lam : ℝ) :
    4 * I * (k : ℂ) - (lam : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, add_zero,
    I_re, I_im, mul_one, sub_zero, zero_im] at him
  exact hk (by linarith)

/-- At $\lambda = 0$ (Kirchhoff–Neumann condition) and $k \ne 0$, $\tau(k; 0) = \frac{1}{2}$ and
$\rho(k; 0) = -\frac{1}{2}$ (Section 2, `apssamp.tex` lines 257–263). -/
theorem vertexTau_zero_lam {k : ℝ} (hk : k ≠ 0) :
    vertexTau k 0 = 1 / 2 ∧ vertexRho k 0 = -(1 / 2) := by
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have htau : vertexTau k 0 = 1 / 2 := by
    rw [vertexTau_def, sub_zero]
    field_simp [hkC, I_ne_zero]
    ring
  refine ⟨htau, ?_⟩
  rw [vertexRho_def, htau]
  norm_num

/-- In the Dirichlet limit $|\lambda| \to \infty$ (specifically along real $\lambda \to \pm \infty$
at fixed $k$), $\tau(k; \lambda) \to 0$ and $\rho(k; \lambda) \to -1$ (Section 2, `apssamp.tex`
lines 257–263). -/
theorem vertexTau_tendsto_dirichlet (k : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ vertexTau k (lam : ℂ)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun lam : ℝ ↦ vertexRho k (lam : ℂ)) Filter.atTop (𝓝 (-1)) := by
  have hden : Filter.Tendsto (fun lam : ℝ ↦ ‖4 * I * (k : ℂ) - (lam : ℂ)‖)
      Filter.atTop Filter.atTop := by
    have hnorm : ∀ lam : ℝ, (lam - 4 * |k|) ≤ ‖4 * I * (k : ℂ) - (lam : ℂ)‖ := fun lam ↦ by
      have hre : |((4 * I * (k : ℂ) - (lam : ℂ)).re)| ≤ ‖4 * I * (k : ℂ) - (lam : ℂ)‖ :=
        Complex.abs_re_le_norm _
      have hre_eq : (4 * I * (k : ℂ) - (lam : ℂ)).re = -lam := by
        simp [mul_assoc]
      rw [hre_eq, abs_neg] at hre
      have hle : lam - 4 * |k| ≤ |lam| := by
        linarith [le_abs_self lam, abs_nonneg k]
      exact hle.trans hre
    exact Filter.tendsto_atTop_mono hnorm
      (Filter.tendsto_id.atTop_add (tendsto_const_nhds))
  have hinv_norm : Filter.Tendsto (fun lam : ℝ ↦ ‖(4 * I * (k : ℂ) - (lam : ℂ))⁻¹‖)
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hden
  have hinv : Filter.Tendsto (fun lam : ℝ ↦ (4 * I * (k : ℂ) - (lam : ℂ))⁻¹)
      Filter.atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm
  have htau : Filter.Tendsto (fun lam : ℝ ↦ vertexTau k (lam : ℂ)) Filter.atTop (𝓝 0) := by
    have hmul := tendsto_const_nhds (x := 2 * I * (k : ℂ)) |>.mul hinv
    simpa [vertexTau_def, div_eq_mul_inv, mul_zero] using hmul
  refine ⟨htau, ?_⟩
  simpa [vertexRho_def, zero_sub] using htau.sub tendsto_const_nhds

/-- Derivation of Eq. (`\ref{eq: Vertex Transmission and Reflection}`): on gauge-transformed plane
waves $\phi_e(z) = e^{i \kappa_y m \ell}(a^{\mathrm{out}}_e e^{ikz} + a^{\mathrm{in}}_e e^{-ikz})$,
setting $a^{\mathrm{out}}_e = \tau(k;\lambda) \sum_{e'} a^{\mathrm{in}}_{e'} - a^{\mathrm{in}}_e$
satisfies the $\delta$-type boundary condition `SatisfiesDeltaBC lam 0 φ` at vertex $m$. -/
theorem delta_vertex_scattering_relation (k κ_y ℓ : ℝ) (lam : ℂ)
    (hden : 4 * I * (k : ℂ) - lam ≠ 0) (m : ℤ) (aIn : StarChannel → ℂ) :
    let s := ∑ e : StarChannel, aIn e
    let aOut : StarChannel → ℂ := fun e ↦ vertexTau k lam * s - aIn e
    let φ : StarChannel → ℝ → ℂ := fun e ↦ magPlaneWave k κ_y ℓ 0 m (aOut e) (aIn e)
    SatisfiesDeltaBC lam 0 φ := by
  intro s aOut φ
  have hcommon : ∀ e : StarChannel, aOut e + aIn e = vertexTau k lam * s := fun e ↦ by
    simp only [aOut]
    ring
  rw [satisfiesDeltaBC_iff]
  refine ⟨fun e e' ↦ ?_, ?_⟩
  · simp only [φ, magPlaneWave_zero, hcommon]
  · have hasDeriv_exp_c : ∀ (c : ℂ),
        HasDerivAt (fun z : ℝ ↦ exp (c * (z : ℂ))) (c * exp (c * (0 : ℂ))) 0 := fun c ↦ by
      have h0 : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) 1 0 :=
        (Complex.ofRealCLM.hasFDerivAt (x := 0)).hasDerivAt
      have h1 : HasDerivAt (fun z : ℝ ↦ c * (z : ℂ)) c 0 := by
        simpa using h0.const_mul c
      simpa [mul_comm] using h1.cexp
    have hderiv : ∀ e : StarChannel,
        deriv (φ e) 0 =
          I * (k : ℂ) * exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) * (aOut e - aIn e) := fun e ↦ by
      have hexp1 : HasDerivAt (fun z : ℝ ↦ exp (I * (k : ℂ) * (z : ℂ))) (I * (k : ℂ)) 0 := by
        simpa using hasDeriv_exp_c (I * (k : ℂ))
      have hexp2 : HasDerivAt (fun z : ℝ ↦ exp (-I * (k : ℂ) * (z : ℂ))) (-I * (k : ℂ)) 0 := by
        simpa using hasDeriv_exp_c (-I * (k : ℂ))
      have hsum : HasDerivAt
          (fun z : ℝ ↦ aOut e * exp (I * (k : ℂ) * (z : ℂ)) +
            aIn e * exp (-I * (k : ℂ) * (z : ℂ)))
          (aOut e * (I * (k : ℂ)) + aIn e * (-I * (k : ℂ))) 0 :=
        (hexp1.const_mul (aOut e)).add (hexp2.const_mul (aIn e))
      have hcomb := hsum.const_mul (exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)))
      have hfn : φ e = fun z : ℝ ↦ exp (I * ((κ_y * (m : ℝ) * ℓ : ℝ) : ℂ)) *
          (aOut e * exp (I * (k : ℂ) * (z : ℂ)) +
            aIn e * exp (-I * (k : ℂ) * (z : ℂ))) := by
        ext z
        simp only [φ, magPlaneWave_def, zero_mul, sub_zero, ofReal_mul]
        ring_nf
      rw [hfn, hcomb.deriv]
      ring
    simp only [Pi.zero_apply, ofReal_zero, mul_zero, zero_mul, sub_zero, hderiv]
    have hsum_diff : (∑ e : StarChannel, (aOut e - aIn e)) =
        (4 * vertexTau k lam - 2) * s := by
      simp only [aOut]
      calc
        ∑ e : StarChannel, (vertexTau k lam * s - aIn e - aIn e)
          = ∑ e : StarChannel, (vertexTau k lam * s - 2 * aIn e) := by
            refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = (∑ _e : StarChannel, vertexTau k lam * s) - ∑ e : StarChannel, (2 * aIn e) := by
            rw [Finset.sum_sub_distrib]
        _ = 4 * (vertexTau k lam * s) - 2 * s := by
            rw [Finset.sum_const, Finset.card_univ, card_starChannel, nsmul_eq_mul,
              ← Finset.mul_sum]
            norm_num [s]
        _ = (4 * vertexTau k lam - 2) * s := by ring
    have htau_id : 4 * vertexTau k lam - 2 = (2 * lam) / (4 * I * (k : ℂ) - lam) := by
      rw [vertexTau_def]
      field_simp [hden]
      ring
    calc
      ∑ e : StarChannel, I * ↑k * exp (I * ↑(κ_y * ↑m * ℓ)) * (aOut e - aIn e)
        = I * ↑k * exp (I * ↑(κ_y * ↑m * ℓ)) * ∑ e : StarChannel, (aOut e - aIn e) := by
          rw [← Finset.mul_sum]
      _ = I * ↑k * exp (I * ↑(κ_y * ↑m * ℓ)) * ((4 * vertexTau k lam - 2) * s) := by
          rw [hsum_diff]
      _ = I * ↑k * exp (I * ↑(κ_y * ↑m * ℓ)) * (((2 * lam) / (4 * I * ↑k - lam)) * s) := by
          rw [htau_id]
      _ = lam * (exp (I * ↑(κ_y * ↑m * ℓ)) * (vertexTau k lam * s)) := by
          rw [vertexTau_def]
          ring
      _ = lam * φ .l 0 := by
          rw [show φ .l 0 = exp (I * ↑(κ_y * ↑m * ℓ)) * (vertexTau k lam * s) by
            simp [φ, magPlaneWave_zero, hcommon]]

/-! ### 2. Block Scattering Matrices, Bond Phase Matrix, and Schur Complement -/

/-- The $2 \times 2$ all-ones matrix $\mathbb{E}_2$. -/
@[expose] def onesMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ 1

lemma onesMat2_apply (i j : Fin 2) : onesMat2 i j = 1 := rfl

/-- The diagonal $2 \times 2$ vertex scattering block
$S_{\mathcal{LL}} = S_{\mathcal{BB}} = \tau \mathbb{E}_2 - \mathbb{I}_2$ (Section 2,
`apssamp.tex` lines 284–286). -/
@[expose] noncomputable def vertexDiagBlock (tau : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tau • onesMat2 - 1

lemma vertexDiagBlock_def (tau : ℂ) :
    vertexDiagBlock tau = tau • onesMat2 - 1 := rfl

/-- The cross-channel $2 \times 2$ vertex scattering block
$S_{\mathcal{LB}} = S_{\mathcal{BL}} = \tau \mathbb{E}_2$ (Section 2, `apssamp.tex`
lines 288–290). -/
@[expose] noncomputable def vertexCrossBlock (tau : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tau • onesMat2

lemma vertexCrossBlock_def (tau : ℂ) :
    vertexCrossBlock tau = tau • onesMat2 := rfl

/-- The Aharonov–Bohm bond phase matrix $P$ mapping $\mathbf{a}_{\mathcal{B}}^{\mathrm{out}}$
to $\mathbf{a}_{\mathcal{B}}^{\mathrm{in}}$ (Eqs. (`\ref{eq: Phase Matrix}`) and
(`\ref{eq:transfer}`)):
$$P(k, \ell_\mu, \kappa_y, \mu, \ell, \Phi) = e^{ik\ell_\mu} \begin{pmatrix}
0 & e^{i(\Phi - \kappa_y \mu \ell)} \\
e^{-i(\Phi - \kappa_y \mu \ell)} & 0
\end{pmatrix}.$$ -/
@[expose] noncomputable def bondPhaseMat (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let θ_b := κ_y * (μ : ℝ) * ℓ - Φ
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => exp (I * ((k * ℓ_μ : ℝ) : ℂ)) * exp (-I * (θ_b : ℂ))
    | 1, 0 => exp (I * ((k * ℓ_μ : ℝ) : ℂ)) * exp (I * (θ_b : ℂ))
    | _, _ => 0

/-- Non-reciprocity of the bond phase matrix: $P \ne P^\top$ whenever
$\sin(\kappa_y \mu \ell - \Phi) \ne 0$, reflecting broken time-reversal symmetry due to the
magnetic flux $\Phi$ or oblique incidence $\kappa_y \ne 0$. -/
theorem bondPhaseMat_ne_transpose_of_sin_ne_zero {k ℓ_μ κ_y ℓ Φ : ℝ} {μ : ℕ}
    (hsin : Real.sin (κ_y * (μ : ℝ) * ℓ - Φ) ≠ 0) :
    bondPhaseMat k ℓ_μ κ_y ℓ Φ μ ≠ (bondPhaseMat k ℓ_μ κ_y ℓ Φ μ)ᵀ := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [bondPhaseMat, Matrix.transpose_apply, Matrix.of_apply] at h01
  have hne : exp (I * ((k * ℓ_μ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hcexp : exp (-I * (((κ_y * (μ : ℝ) * ℓ - Φ : ℝ) : ℂ))) =
      exp (I * (((κ_y * (μ : ℝ) * ℓ - Φ : ℝ) : ℂ))) := mul_left_cancel₀ hne h01
  have him := congrArg Complex.im hcexp
  set θ : ℝ := κ_y * (μ : ℝ) * ℓ - Φ
  have hLHS : (exp (-I * (θ : ℂ))).im = -Real.sin θ := by
    rw [show (-I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by simp [ofReal_neg]; ring]
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hRHS : (exp (I * (θ : ℂ))).im = Real.sin θ := by
    rw [show (I * (θ : ℂ)) = (θ : ℂ) * I by ring]
    rw [Complex.exp_ofReal_mul_I_im]
  rw [hLHS, hRHS] at him
  exact hsin (by linarith)

/-- The Schur complement lead scattering matrix (Eq. (`\ref{eq: Filter Scattering Matrix}`)):
$$S_\mu = S_{\mathcal{LL}} + S_{\mathcal{LB}} (I_2 - P S_{\mathcal{BB}})^{-1} P S_{\mathcal{BL}}.$$
-/
@[expose] noncomputable def schurLeadScattering (tau : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  vertexDiagBlock tau +
    vertexCrossBlock tau * (1 - P * vertexDiagBlock tau)⁻¹ * P * vertexCrossBlock tau

lemma schurLeadScattering_def (tau : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    schurLeadScattering tau P =
      vertexDiagBlock tau +
        vertexCrossBlock tau * (1 - P * vertexDiagBlock tau)⁻¹ * P * vertexCrossBlock tau := rfl

/-! ### 3. Closed-Form Transmission and Reflection Coefficients -/

/-- Exact denominator of Eq. (`\ref{eq: Transmission Definition}`):
$$D_\mu(k, \ell_\mu, \kappa_y, \mu, \ell, \Phi, \lambda) =
\cos(\kappa_y \mu \ell - \Phi) - \cos(k \ell_\mu) +
i \sin(k \ell_\mu)\left(1 - \frac{\lambda}{2ik}\right).$$ -/
@[expose] noncomputable def filterDenom (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) : ℂ :=
  ((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) : ℝ) : ℂ) +
    I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ) * (1 - lam / (2 * I * (k : ℂ)))

lemma filterDenom_def (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) :
    filterDenom k ℓ_μ κ_y ℓ Φ μ lam =
      ((Real.cos (κ_y * (μ : ℝ) * ℓ - Φ) - Real.cos (k * ℓ_μ) : ℝ) : ℂ) +
        I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ) * (1 - lam / (2 * I * (k : ℂ))) := rfl

/-- Closed-form lead transmission coefficient $t_\mu$ (Eq. (`\ref{eq: Transmission Definition}`)):
$$t_\mu = \frac{i \sin(k \ell_\mu)}{\cos(\kappa_y \mu \ell - \Phi) - \cos(k \ell_\mu) +
i \sin(k \ell_\mu)\left(1 - \frac{\lambda}{2ik}\right)}.$$ -/
@[expose] noncomputable def filterTrans (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) : ℂ :=
  (I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ)) / filterDenom k ℓ_μ κ_y ℓ Φ μ lam

lemma filterTrans_def (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) :
    filterTrans k ℓ_μ κ_y ℓ Φ μ lam =
      (I * ((Real.sin (k * ℓ_μ) : ℝ) : ℂ)) / filterDenom k ℓ_μ κ_y ℓ Φ μ lam := rfl

/-- Lead reflection coefficient $r_\mu = t_\mu - 1$. -/
@[expose] noncomputable def filterRefl (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) : ℂ :=
  filterTrans k ℓ_μ κ_y ℓ Φ μ lam - 1

lemma filterRefl_def (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (lam : ℂ) :
    filterRefl k ℓ_μ κ_y ℓ Φ μ lam = filterTrans k ℓ_μ κ_y ℓ Φ μ lam - 1 := rfl

private lemma cexp_I_mul_ofReal_eq (x : ℝ) :
    exp (I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [show I * (x : ℂ) = (x : ℂ) * I by ring, Complex.exp_ofReal_mul_I]

private lemma cexp_neg_I_mul_ofReal_eq (x : ℝ) :
    exp (-I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by simp [ofReal_neg]; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, ofReal_neg]
  ring

private lemma det_one_sub_bondPhase_mul_diag (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ) (tau : ℂ) :
    let P := bondPhaseMat k ℓ_μ κ_y ℓ Φ μ
    let z := exp (I * ((k * ℓ_μ : ℝ) : ℂ))
    let θ := κ_y * (μ : ℝ) * ℓ - Φ
    (1 - P * vertexDiagBlock tau).det =
      1 - 2 * tau * z * (Real.cos θ : ℂ) - (1 - 2 * tau) * z ^ 2 := by
  intro P z θ
  have hz_mul : exp (I * (θ : ℂ)) * exp (-I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hz_sum : exp (I * (θ : ℂ)) + exp (-I * (θ : ℂ)) = 2 * (Real.cos θ : ℂ) := by
    rw [cexp_I_mul_ofReal_eq, cexp_neg_I_mul_ofReal_eq]
    ring
  have hM : (1 - P * vertexDiagBlock tau) = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 - z * exp (-I * (θ : ℂ)) * tau
      | 0, 1 => -(z * exp (-I * (θ : ℂ)) * (tau - 1))
      | 1, 0 => -(z * exp (I * (θ : ℂ)) * (tau - 1))
      | 1, 1 => 1 - z * exp (I * (θ : ℂ)) * tau := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, z, θ, bondPhaseMat, vertexDiagBlock_def, onesMat2_apply,
        Matrix.mul_apply, Fin.sum_univ_two]
  rw [hM, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  calc
    (1 - z * exp (-I * ↑θ) * tau) * (1 - z * exp (I * ↑θ) * tau) -
        -(z * exp (-I * ↑θ) * (tau - 1)) * -(z * exp (I * ↑θ) * (tau - 1))
      = 1 - tau * z * (exp (I * ↑θ) + exp (-I * ↑θ)) +
          (2 * tau - 1) * z ^ 2 * (exp (I * ↑θ) * exp (-I * ↑θ)) := by ring
    _ = 1 - tau * z * (2 * ↑(Real.cos θ)) + (2 * tau - 1) * z ^ 2 * 1 := by
          rw [hz_sum, hz_mul]
    _ = 1 - 2 * tau * z * ↑(Real.cos θ) - (1 - 2 * tau) * z ^ 2 := by ring

private lemma det_one_sub_bondPhase_mul_diag_eq_denom (k ℓ_μ κ_y ℓ Φ : ℝ) (μ : ℕ)
    (lam : ℂ) (hk : (k : ℂ) ≠ 0) (h4k : 4 * I * (k : ℂ) - lam ≠ 0) :
    let P := bondPhaseMat k ℓ_μ κ_y ℓ Φ μ
    let tau := vertexTau k lam
    (1 - P * vertexDiagBlock tau).det =
      -((4 * I * (k : ℂ) * exp (I * ((k * ℓ_μ : ℝ) : ℂ))) / (4 * I * (k : ℂ) - lam)) *
        filterDenom k ℓ_μ κ_y ℓ Φ μ lam := by
  intro P tau
  rw [det_one_sub_bondPhase_mul_diag]
  set z := exp (I * ((k * ℓ_μ : ℝ) : ℂ))
  set θ := κ_y * (μ : ℝ) * ℓ - Φ
  have hz_eq : z = (Real.cos (k * ℓ_μ) : ℂ) + (Real.sin (k * ℓ_μ) : ℂ) * I :=
    cexp_I_mul_ofReal_eq (k * ℓ_μ)
  have hz_inv : z⁻¹ = (Real.cos (k * ℓ_μ) : ℂ) - (Real.sin (k * ℓ_μ) : ℂ) * I := by
    have h1 : z⁻¹ = exp (-I * ((k * ℓ_μ : ℝ) : ℂ)) := by
      rw [← Complex.exp_neg]
      congr 1; ring
    rw [h1, cexp_neg_I_mul_ofReal_eq]
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_sum_cos : z + z⁻¹ = 2 * (Real.cos (k * ℓ_μ) : ℂ) := by
    nth_rw 1 [hz_eq]
    rw [hz_inv]
    ring
  have hz_diff_sin : z - z⁻¹ = 2 * I * (Real.sin (k * ℓ_μ) : ℂ) := by
    nth_rw 1 [hz_eq]
    rw [hz_inv]
    ring
  simp only [tau, vertexTau_def, filterDenom_def]
  have h4k' : I * (k : ℂ) * 4 - lam ≠ 0 := by
    convert h4k using 1
    ring
  calc
    1 - 2 * ((2 * I * ↑k) / (4 * I * ↑k - lam)) * z * ↑(Real.cos θ) -
        (1 - 2 * ((2 * I * ↑k) / (4 * I * ↑k - lam))) * z ^ 2
      = -((4 * I * ↑k * z) / (4 * I * ↑k - lam)) *
          (↑(Real.cos θ) - (z + z⁻¹) / 2 + (z - z⁻¹) / 2 * (1 - lam / (2 * I * ↑k))) := by
          field_simp [hz_ne, hk, h4k, h4k', I_ne_zero]
          ring
    _ = -((4 * I * ↑k * z) / (4 * I * ↑k - lam)) *
          (↑(Real.cos θ - Real.cos (k * ℓ_μ)) +
            I * ↑(Real.sin (k * ℓ_μ)) * (1 - lam / (2 * I * ↑k))) := by
          rw [hz_sum_cos, hz_diff_sin]
          simp only [ofReal_sub]
          ring

/-- Main scattering theorem (Eqs. (`\ref{eq: Filter Scattering Matrix}`) and
(`\ref{eq: Transmission Definition}`)): whenever $k \ne 0$, $4ik - \lambda \ne 0$, and
$D_\mu = \cos(\kappa_y\mu\ell - \Phi) - \cos(k\ell_\mu) +
i\sin(k\ell_\mu)(1 - \frac{\lambda}{2ik}) \ne 0$,
the Schur complement
$S_\mu = S_{\mathcal{LL}} + S_{\mathcal{LB}}(I_2 - PS_{\mathcal{BB}})^{-1} P S_{\mathcal{BL}}$
equals $\begin{pmatrix} r_\mu & t_\mu \\ t_\mu & r_\mu \end{pmatrix}$ with $r_\mu = t_\mu - 1$. -/
theorem schurLeadScattering_eq_matrix {k ℓ_μ κ_y ℓ Φ : ℝ} {μ : ℕ} {lam : ℂ}
    (hk : k ≠ 0) (h4k : 4 * I * (k : ℂ) - lam ≠ 0)
    (hD : filterDenom k ℓ_μ κ_y ℓ Φ μ lam ≠ 0) :
    schurLeadScattering (vertexTau k lam) (bondPhaseMat k ℓ_μ κ_y ℓ Φ μ) =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then filterRefl k ℓ_μ κ_y ℓ Φ μ lam
        else filterTrans k ℓ_μ κ_y ℓ Φ μ lam := by
  set P := bondPhaseMat k ℓ_μ κ_y ℓ Φ μ
  set tau := vertexTau k lam
  set M := 1 - P * vertexDiagBlock tau
  have hkC : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk
  have hz_ne : exp (I * ((k * ℓ_μ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hdet_eq : M.det =
      -((4 * I * (k : ℂ) * exp (I * ((k * ℓ_μ : ℝ) : ℂ))) / (4 * I * (k : ℂ) - lam)) *
        filterDenom k ℓ_μ κ_y ℓ Φ μ lam :=
    det_one_sub_bondPhase_mul_diag_eq_denom k ℓ_μ κ_y ℓ Φ μ lam hkC h4k
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet_eq]
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ?_ h4k)) hD
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hkC) hz_ne
  have hinv_eq : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [schurLeadScattering_def, hinv_eq]
  set θ := κ_y * (μ : ℝ) * ℓ - Φ
  set z := exp (I * ((k * ℓ_μ : ℝ) : ℂ))
  have hz_mul : exp (I * (θ : ℂ)) * exp (-I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hz_sum : exp (I * (θ : ℂ)) + exp (-I * (θ : ℂ)) = 2 * (Real.cos θ : ℂ) := by
    rw [cexp_I_mul_ofReal_eq, cexp_neg_I_mul_ofReal_eq]
    ring
  have hZ_sin : z - z⁻¹ = 2 * I * (Real.sin (k * ℓ_μ) : ℂ) := by
    have h1 : z = (Real.cos (k * ℓ_μ) : ℂ) + (Real.sin (k * ℓ_μ) : ℂ) * I :=
      cexp_I_mul_ofReal_eq (k * ℓ_μ)
    have h2 : z⁻¹ = (Real.cos (k * ℓ_μ) : ℂ) - (Real.sin (k * ℓ_μ) : ℂ) * I := by
      have hn : z⁻¹ = exp (-I * ((k * ℓ_μ : ℝ) : ℂ)) := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hn, cexp_neg_I_mul_ofReal_eq]
    nth_rw 1 [h1]
    rw [h2]
    ring
  have hM00 : M 0 0 = 1 - z * exp (-I * (θ : ℂ)) * tau := by
    simp [M, P, z, θ, bondPhaseMat, vertexDiagBlock_def, onesMat2_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hM01 : M 0 1 = -(z * exp (-I * (θ : ℂ)) * (tau - 1)) := by
    simp [M, P, z, θ, bondPhaseMat, vertexDiagBlock_def, onesMat2_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hM10 : M 1 0 = -(z * exp (I * (θ : ℂ)) * (tau - 1)) := by
    simp [M, P, z, θ, bondPhaseMat, vertexDiagBlock_def, onesMat2_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hM11 : M 1 1 = 1 - z * exp (I * (θ : ℂ)) * tau := by
    simp [M, P, z, θ, bondPhaseMat, vertexDiagBlock_def, onesMat2_apply, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hP00 : P 0 0 = 0 := rfl
  have hP01 : P 0 1 = z * exp (-I * (θ : ℂ)) := rfl
  have hP10 : P 1 0 = z * exp (I * (θ : ℂ)) := rfl
  have hP11 : P 1 1 = 0 := rfl
  have hscalar :
      (M 1 1 * (P 0 0 + P 0 1) - M 0 1 * (P 1 0 + P 1 1) +
        (-M 1 0 * (P 0 0 + P 0 1) + M 0 0 * (P 1 0 + P 1 1))) =
        2 * z * (Real.cos θ : ℂ) - 2 * z ^ 2 := by
    rw [hM00, hM01, hM10, hM11, hP00, hP01, hP10, hP11]
    have hcalc :
        (1 - z * exp (I * ↑θ) * tau) * (0 + z * exp (-I * ↑θ)) -
            -(z * exp (-I * ↑θ) * (tau - 1)) * (z * exp (I * ↑θ) + 0) +
          (-( -(z * exp (I * ↑θ) * (tau - 1))) * (0 + z * exp (-I * ↑θ)) +
            (1 - z * exp (-I * ↑θ) * tau) * (z * exp (I * ↑θ) + 0)) =
          z * (exp (I * ↑θ) + exp (-I * ↑θ)) -
            2 * z ^ 2 * (exp (I * ↑θ) * exp (-I * ↑θ)) := by
      ring
    rw [hcalc, hz_sum, hz_mul]
    ring
  have htrans :
      tau + tau ^ 2 * M.det⁻¹ * (2 * z * (Real.cos θ : ℂ) - 2 * z ^ 2) =
        filterTrans k ℓ_μ κ_y ℓ Φ μ lam := by
    rw [hdet_eq, filterTrans_def]
    set fac : ℂ := -((4 * I * (k : ℂ) * z) / (4 * I * (k : ℂ) - lam))
    set D : ℂ := filterDenom k ℓ_μ κ_y ℓ Φ μ lam
    have hfac_ne : fac ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hkC) hz_ne) h4k)
    have hD_ne : D ≠ 0 := hD
    have hdet_mul_tau :
        tau * (fac * D) + tau ^ 2 * (2 * z * (Real.cos θ : ℂ) - 2 * z ^ 2) =
          tau * (1 - z ^ 2) := by
      have hdet_alt : fac * D = 1 - 2 * tau * z * (Real.cos θ : ℂ) - (1 - 2 * tau) * z ^ 2 := by
        rw [← hdet_eq]
        exact det_one_sub_bondPhase_mul_diag k ℓ_μ κ_y ℓ Φ μ tau
      rw [hdet_alt]
      ring
    have hnum_eq : tau * (1 - z ^ 2) = (I * (Real.sin (k * ℓ_μ) : ℂ)) * fac := by
      have hsin_eq : (Real.sin (k * ℓ_μ) : ℂ) = (z - z⁻¹) / (2 * I) := by
        rw [hZ_sin]
        field_simp [I_ne_zero]
      simp only [tau, vertexTau_def, fac]
      rw [hsin_eq]
      field_simp [hz_ne, hkC, h4k, I_ne_zero]
      ring
    calc
      tau + tau ^ 2 * (fac * D)⁻¹ * (2 * z * ↑(Real.cos θ) - 2 * z ^ 2)
        = (tau * (fac * D) + tau ^ 2 * (2 * z * ↑(Real.cos θ) - 2 * z ^ 2)) / (fac * D) := by
          rw [add_div, mul_div_cancel_right₀ _ (mul_ne_zero hfac_ne hD_ne), div_eq_mul_inv]
          ring
      _ = ((I * ↑(Real.sin (k * ℓ_μ))) * fac) / (fac * D) := by
          rw [hdet_mul_tau, hnum_eq]
      _ = (I * ↑(Real.sin (k * ℓ_μ))) / D := by
          field_simp [hfac_ne, hD_ne]
  have hAdj00 : M.adjugate 0 0 = M 1 1 := by simp [Matrix.adjugate_fin_two]
  have hAdj01 : M.adjugate 0 1 = -M 0 1 := by simp [Matrix.adjugate_fin_two]
  have hAdj10 : M.adjugate 1 0 = -M 1 0 := by simp [Matrix.adjugate_fin_two]
  have hAdj11 : M.adjugate 1 1 = M 0 0 := by simp [Matrix.adjugate_fin_two]
  have hquad : ∀ i j : Fin 2,
      (vertexCrossBlock tau * (M.det⁻¹ • M.adjugate) * P * vertexCrossBlock tau) i j =
        tau ^ 2 * M.det⁻¹ * (2 * z * (Real.cos θ : ℂ) - 2 * z ^ 2) := by
    intro i j
    have hsum :
        (vertexCrossBlock tau * (M.det⁻¹ • M.adjugate) * P * vertexCrossBlock tau) i j =
          tau ^ 2 * M.det⁻¹ *
            (M 1 1 * (P 0 0 + P 0 1) - M 0 1 * (P 1 0 + P 1 1) +
              (-M 1 0 * (P 0 0 + P 0 1) + M 0 0 * (P 1 0 + P 1 1))) := by
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vertexCrossBlock_def,
          onesMat2_apply, Fin.sum_univ_two, mul_one, hAdj00, hAdj01, hAdj10, hAdj11] <;> ring
    rw [hsum, hscalar]
  ext i j
  simp only [Matrix.add_apply, hquad i j, vertexDiagBlock_def, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, onesMat2_apply, mul_one, Matrix.one_apply, Matrix.of_apply]
  split_ifs with hij
  · rw [filterRefl_def, ← htrans]
    ring
  · rw [sub_zero, ← htrans]

/-- Elimination of bond amplitudes (Eqs. (`\ref{eq: Scattering 1}`)–(`\ref{eq: Filter Scattering
Matrix}`)):
if $a_{\mathcal{L}}^{\mathrm{out}} = S_{\mathcal{LL}} a_{\mathcal{L}}^{\mathrm{in}} +
S_{\mathcal{LB}} a_{\mathcal{B}}^{\mathrm{in}}$,
$a_{\mathcal{B}}^{\mathrm{out}} = S_{\mathcal{BL}} a_{\mathcal{L}}^{\mathrm{in}} +
S_{\mathcal{BB}} a_{\mathcal{B}}^{\mathrm{in}}$, and
$a_{\mathcal{B}}^{\mathrm{in}} = P a_{\mathcal{B}}^{\mathrm{out}}$ with $I_2 - P S_{\mathcal{BB}}$
invertible, then $a_{\mathcal{L}}^{\mathrm{out}} = S_\mu a_{\mathcal{L}}^{\mathrm{in}}$. -/
theorem schur_reduction_solves_coupled_system (tau : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : (1 - P * vertexDiagBlock tau).det ≠ 0)
    (aLIn aLOut aBIn aBOut : Fin 2 → ℂ)
    (h1 : aLOut = (vertexDiagBlock tau).mulVec aLIn + (vertexCrossBlock tau).mulVec aBIn)
    (h2 : aBOut = (vertexCrossBlock tau).mulVec aLIn + (vertexDiagBlock tau).mulVec aBIn)
    (h3 : aBIn = P.mulVec aBOut) :
    aLOut = (schurLeadScattering tau P).mulVec aLIn := by
  have hunit : IsUnit (1 - P * vertexDiagBlock tau).det := isUnit_iff_ne_zero.mpr hdet
  have hinv_mul : (1 - P * vertexDiagBlock tau)⁻¹ * (1 - P * vertexDiagBlock tau) = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hlin : (1 - P * vertexDiagBlock tau).mulVec aBIn =
      (P * vertexCrossBlock tau).mulVec aLIn := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    calc
      aBIn - P.mulVec ((vertexDiagBlock tau).mulVec aBIn)
        = P.mulVec aBOut - P.mulVec ((vertexDiagBlock tau).mulVec aBIn) := by rw [h3]
      _ = P.mulVec (aBOut - (vertexDiagBlock tau).mulVec aBIn) := by
          rw [← Matrix.mulVec_sub]
      _ = P.mulVec ((vertexCrossBlock tau).mulVec aLIn) := by
          rw [h2]; simp
      _ = (P * vertexCrossBlock tau).mulVec aLIn := by rw [Matrix.mulVec_mulVec]
  have haBIn : aBIn = ((1 - P * vertexDiagBlock tau)⁻¹ * P * vertexCrossBlock tau).mulVec aLIn := by
    calc
      aBIn = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec aBIn := (Matrix.one_mulVec aBIn).symm
      _ = ((1 - P * vertexDiagBlock tau)⁻¹ * (1 - P * vertexDiagBlock tau)).mulVec aBIn := by
          rw [hinv_mul]
      _ = (1 - P * vertexDiagBlock tau)⁻¹.mulVec ((1 - P * vertexDiagBlock tau).mulVec aBIn) := by
          rw [Matrix.mulVec_mulVec]
      _ = (1 - P * vertexDiagBlock tau)⁻¹.mulVec ((P * vertexCrossBlock tau).mulVec aLIn) := by
          rw [hlin]
      _ = ((1 - P * vertexDiagBlock tau)⁻¹ * (P * vertexCrossBlock tau)).mulVec aLIn := by
          rw [Matrix.mulVec_mulVec]
      _ = ((1 - P * vertexDiagBlock tau)⁻¹ * P * vertexCrossBlock tau).mulVec aLIn := by
          rw [Matrix.mul_assoc]
  rw [h1, haBIn, Matrix.mulVec_mulVec, schurLeadScattering_def, Matrix.add_mulVec]
  congr 1
  simp only [Matrix.mul_assoc]

end Papers.arxiv_2510_06395
