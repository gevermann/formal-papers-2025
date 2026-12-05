module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.CylinderAndSkinDepth
public import PaperLib.LinearAlgebra.QuantumInformation.PauliFloquet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Normed

/-!
# Effective Four-Layer Stacked Edge Theory, Spin-Parity Reduction, and Eq. (6) Sign Repair

This module formalizes the effective four-component stacked-QSH edge theory (Eqs. (4)–(7)), its
glide-exchange decomposition and unit determinant, the spin-parity block diagonalization at
$k_y = 0$, and the sharp $+i$ sign repair and compiling counterexample for the effective Floquet
Hamiltonian in Eq. (6) under standard Lean axioms.

## Source correspondence

* `arxiv_v3.tex`:
  * Main text Eqs. (4)–(7) (lines 227–261), `\label{eq:Hstackeff}` (line 251),
    `\label{eq:Ueff3}` (lines 255–261):
    `skinDepthParam`, `stackedEdgeHalfPeriod`, `stackedEdgePeriod`, `stackedEdgeUpperHam`,
    `stackedEdgeLowerHam`, `stackedEdgeProp`, `stackedEdgeMonodromy`, `stackedEdgeExchange`,
    `stackedEdgeMonodromy_eq_exchange_mul_exp_sq`, `stackedEdgeEffHam`,
    `exp_stackedEdgeEffHam`, `pow_stackedEdgeMonodromy_eq_timeEvolution`,
    `stackedEdgeMonodromy_eigenvector_of_effHam`, `stackedEdgeMonodromy_zero_ky_eq_parityBlock`,
    `trace_stackedEdgeMonodromy_zero_ky`, `charpoly_stackedEdgeMonodromy_zero_ky`.

## Formalization notes

* **Main text Eq. (6) (line 251 of `arXiv:2507.17295v3`)**: Eq. (6) writes $-i \log[U(T)] / T$,
  whereas under Eq. (7)'s $U(t) = e^{-i H t}$, reproducing $\exp(-i T H_{\mathrm{eff}}) = U(T)$
  requires $+i \log[U(T)] / T$ (`stackedEdgeEffHam`); $-i$ yields $U(T)^{-1} \ne U(T)$
  (`erratum_eq_6_minus_sign_inverts_monodromy`). See `Papers/arxiv_2507_17295/README.md`.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix Topology

/-! ### Section 1: Effective 4-Layer Stacked Edge Theory and Glide-Exchange Factorization -/

section EffectiveStackedEdgeModel

/-- Skin-depth exponent
$\kappa = -\log\sqrt{|(m + \cos k_y - \gamma)/(m + \cos k_y + \gamma)|}$ (line 247). -/
noncomputable def skinDepthParam (ky m γ : ℝ) : ℝ :=
  -Real.log (Real.sqrt (|(m + Real.cos ky - γ) / (m + Real.cos ky + γ)|))

/-- Definitional expansion of `skinDepthParam`. -/
theorem skinDepthParam_def (ky m γ : ℝ) :
    skinDepthParam ky m γ =
      -Real.log (Real.sqrt (|(m + Real.cos ky - γ) / (m + Real.cos ky + γ)|)) := by rfl

/-- Invariance of `skinDepthParam` under $(k_y, m, \gamma) \mapsto (k_y + \pi, -m, -\gamma)$. -/
theorem skinDepthParam_shift_pi (ky m γ : ℝ) :
    skinDepthParam (ky + Real.pi) (-m) (-γ) = skinDepthParam ky m γ := by
  simp only [skinDepthParam_def, Real.cos_add_pi]
  rw [show -m + -Real.cos ky - -γ = -(m + Real.cos ky - γ) by ring,
    show -m + -Real.cos ky + -γ = -(m + Real.cos ky + γ) by ring, neg_div_neg_eq]

/-- Relation $\exp(2\kappa) = \mathrm{skinDepthRatio}(k_y, m, \gamma)$ for
$|\gamma| < |m + \cos k_y|$, with full `log`/`sqrt`/`/ 0` guards. -/
theorem exp_two_mul_skinDepthParam {ky m γ : ℝ} (hγ : |γ| < |m + Real.cos ky|) :
    Real.exp (2 * skinDepthParam ky m γ) = skinDepthRatio ky m γ := by
  set M : ℝ := m + Real.cos ky
  have hdiff : 0 < M ^ 2 - γ ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hγ)
  have hfac : M ^ 2 - γ ^ 2 = (M - γ) * (M + γ) := by ring
  have hsub : M - γ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hfac; linarith
  have hadd : M + γ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hfac; linarith
  have hq : 0 < (M - γ) / (M + γ) := by
    rw [show (M - γ) / (M + γ) = (M - γ) ^ 2 / (M ^ 2 - γ ^ 2) by
      field_simp [hsub, hadd]; ring]
    exact div_pos (sq_pos_of_ne_zero hsub) hdiff
  set s : ℝ := Real.sqrt ((M - γ) / (M + γ))
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  rw [skinDepthParam_def, abs_of_pos hq]
  change Real.exp (2 * -Real.log s) = skinDepthRatio ky m γ
  rw [show 2 * -Real.log s = -Real.log s + -Real.log s by ring, Real.exp_add, Real.exp_neg,
    Real.exp_log hs, ← mul_inv, Real.mul_self_sqrt (le_of_lt hq), inv_div, skinDepthRatio_def]

/-- Nonvanishing skin-depth exponent $\kappa \ne 0$ when $\gamma \ne 0$ and
$|\gamma| < |m + \cos k_y|$. -/
theorem skinDepthParam_ne_zero_of_gamma_ne_zero {ky m γ : ℝ}
    (hγ : |γ| < |m + Real.cos ky|) (hγ0 : γ ≠ 0) :
    skinDepthParam ky m γ ≠ 0 := by
  intro h0
  have hexp := exp_two_mul_skinDepthParam hγ
  rw [h0, mul_zero, Real.exp_zero, skinDepthRatio_def] at hexp
  have hM2 : γ ^ 2 < (m + Real.cos ky) ^ 2 := sq_lt_sq.mpr hγ
  have hsub : m + Real.cos ky - γ ≠ 0 := fun h ↦ by
    have hfac : (m + Real.cos ky) ^ 2 - γ ^ 2 =
        (m + Real.cos ky - γ) * (m + Real.cos ky + γ) := by ring
    rw [h, zero_mul] at hfac; linarith
  exact hγ0 (by linarith [(div_eq_one_iff_eq hsub).mp hexp.symm])

/-- Effective half-period $T / 2 = (L_x + L_y) / v$ on the upper or lower boundary (line 227). -/
noncomputable def stackedEdgeHalfPeriod (Lx Ly v : ℝ) : ℝ := (Lx + Ly) / v

/-- Definitional expansion of `stackedEdgeHalfPeriod`. -/
theorem stackedEdgeHalfPeriod_def (Lx Ly v : ℝ) :
    stackedEdgeHalfPeriod Lx Ly v = (Lx + Ly) / v := by rfl

/-- Full effective circumnavigation period $T = 2(L_x + L_y) / v$ (Fig. 3 caption, line 269). -/
noncomputable def stackedEdgePeriod (Lx Ly v : ℝ) : ℝ := 2 * (Lx + Ly) / v

/-- Definitional expansion of `stackedEdgePeriod`. -/
theorem stackedEdgePeriod_def (Lx Ly v : ℝ) :
    stackedEdgePeriod Lx Ly v = 2 * (Lx + Ly) / v := by rfl

/-- Half of `stackedEdgePeriod` equals `stackedEdgeHalfPeriod`. -/
@[simp]
theorem stackedEdgePeriod_div_two (Lx Ly v : ℝ) :
    stackedEdgePeriod Lx Ly v / 2 = stackedEdgeHalfPeriod Lx Ly v := by
  rw [stackedEdgePeriod_def, stackedEdgeHalfPeriod_def]; ring

/-- Effective 4-component upper-edge Hamiltonian $H_{\mathrm{stacked-u}}$
(Eq. (4), lines 229–237). -/
noncomputable def stackedEdgeUpperHam (ky v κ μ' ν' : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![(ky * v : ℂ) - Complex.I * κ * v, μ', 0, ν'],
      ![μ', -(ky * v : ℂ) - Complex.I * κ * v, ν', 0],
      ![0, ν', (ky * v : ℂ) + Complex.I * κ * v, μ'],
      ![ν', 0, μ', Complex.I * κ * v - (ky * v : ℂ)]]

/-- Definitional expansion of `stackedEdgeUpperHam`. -/
theorem stackedEdgeUpperHam_def (ky v κ μ' ν' : ℝ) :
    stackedEdgeUpperHam ky v κ μ' ν' =
      Matrix.of
        ![![(ky * v : ℂ) - Complex.I * κ * v, μ', 0, ν'],
          ![μ', -(ky * v : ℂ) - Complex.I * κ * v, ν', 0],
          ![0, ν', (ky * v : ℂ) + Complex.I * κ * v, μ'],
          ![ν', 0, μ', Complex.I * κ * v - (ky * v : ℂ)]] := by rfl

/-- Entrywise evaluation of `stackedEdgeUpperHam`. -/
@[simp]
theorem stackedEdgeUpperHam_apply (ky v κ μ' ν' : ℝ) (i j : Fin 4) :
    stackedEdgeUpperHam ky v κ μ' ν' i j =
      ![![(ky * v : ℂ) - Complex.I * κ * v, μ', 0, ν'],
        ![μ', -(ky * v : ℂ) - Complex.I * κ * v, ν', 0],
        ![0, ν', (ky * v : ℂ) + Complex.I * κ * v, μ'],
        ![ν', 0, μ', Complex.I * κ * v - (ky * v : ℂ)]] i j := by rfl

/-- Effective 4-component lower-edge Hamiltonian $H_{\mathrm{stacked-l}}$
(Eq. (5), lines 238–246). -/
noncomputable def stackedEdgeLowerHam (ky v κ μ' ν' : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of
    ![![-(ky * v : ℂ) + Complex.I * κ * v, μ', 0, ν'],
      ![μ', (ky * v : ℂ) + Complex.I * κ * v, ν', 0],
      ![0, ν', -(ky * v : ℂ) - Complex.I * κ * v, μ'],
      ![ν', 0, μ', (ky * v : ℂ) - Complex.I * κ * v]]

/-- Definitional expansion of `stackedEdgeLowerHam`. -/
theorem stackedEdgeLowerHam_def (ky v κ μ' ν' : ℝ) :
    stackedEdgeLowerHam ky v κ μ' ν' =
      Matrix.of
        ![![-(ky * v : ℂ) + Complex.I * κ * v, μ', 0, ν'],
          ![μ', (ky * v : ℂ) + Complex.I * κ * v, ν', 0],
          ![0, ν', -(ky * v : ℂ) - Complex.I * κ * v, μ'],
          ![ν', 0, μ', (ky * v : ℂ) - Complex.I * κ * v]] := by rfl

/-- Entrywise evaluation of `stackedEdgeLowerHam`. -/
@[simp]
theorem stackedEdgeLowerHam_apply (ky v κ μ' ν' : ℝ) (i j : Fin 4) :
    stackedEdgeLowerHam ky v κ μ' ν' i j =
      ![![-(ky * v : ℂ) + Complex.I * κ * v, μ', 0, ν'],
        ![μ', (ky * v : ℂ) + Complex.I * κ * v, ν', 0],
        ![0, ν', -(ky * v : ℂ) - Complex.I * κ * v, μ'],
        ![ν', 0, μ', (ky * v : ℂ) - Complex.I * κ * v]] i j := by rfl

/-- Piecewise-constant two-step effective edge propagator $U_{\mathrm{stacked}}(t)$
(Eq. (7), lines 255–261). -/
noncomputable def stackedEdgeProp (ky v κ μ' ν' T t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.twoStepFloquetProp
    (stackedEdgeUpperHam ky v κ μ' ν') (stackedEdgeLowerHam ky v κ μ' ν') T t

/-- Definitional expansion of `stackedEdgeProp`. -/
theorem stackedEdgeProp_def (ky v κ μ' ν' T t : ℝ) :
    stackedEdgeProp ky v κ μ' ν' T t =
      Matrix.twoStepFloquetProp
        (stackedEdgeUpperHam ky v κ μ' ν') (stackedEdgeLowerHam ky v κ μ' ν') T t := by rfl

/-- First half-period formula $U_{\mathrm{stacked}}(t) = \exp(-i H_{\mathrm{stacked-u}} t)$. -/
theorem stackedEdgeProp_of_le (ky v κ μ' ν' : ℝ) {T t : ℝ} (ht : t ≤ T / 2) :
    stackedEdgeProp ky v κ μ' ν' T t =
      NormedSpace.exp ((-Complex.I * t) • stackedEdgeUpperHam ky v κ μ' ν') := by
  rw [stackedEdgeProp_def, Matrix.twoStepFloquetProp_of_le _ _ ht]

/-- Second half-period formula $U_{\mathrm{stacked}}(t) = \exp(-i H_{\mathrm{stacked-l}}(t - T/2))
\exp(-i H_{\mathrm{stacked-u}} T/2)$. -/
theorem stackedEdgeProp_of_gt (ky v κ μ' ν' : ℝ) {T t : ℝ} (ht : T / 2 < t) :
    stackedEdgeProp ky v κ μ' ν' T t =
      NormedSpace.exp ((-Complex.I * (t - T / 2)) • stackedEdgeLowerHam ky v κ μ' ν') *
        NormedSpace.exp ((-Complex.I * (T / 2)) • stackedEdgeUpperHam ky v κ μ' ν') := by
  rw [stackedEdgeProp_def, Matrix.twoStepFloquetProp_of_gt _ _ ht]

/-- Global continuity of $t \mapsto U_{\mathrm{stacked}}(t)$ across $t = T / 2$. -/
theorem continuous_stackedEdgeProp (ky v κ μ' ν' T : ℝ) :
    Continuous (stackedEdgeProp ky v κ μ' ν' T) := by
  have heq : stackedEdgeProp ky v κ μ' ν' T =
      Matrix.twoStepFloquetProp
        (stackedEdgeUpperHam ky v κ μ' ν') (stackedEdgeLowerHam ky v κ μ' ν') T :=
    funext fun t ↦ stackedEdgeProp_def ky v κ μ' ν' T t
  rw [heq]; exact Matrix.continuous_twoStepFloquetProp _ _ T

/-- One-period stacked edge Floquet monodromy matrix $U_{\mathrm{stacked}}(T)$. -/
noncomputable def stackedEdgeMonodromy (ky v κ μ' ν' T : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.twoStepFloquetMonodromy
    (stackedEdgeUpperHam ky v κ μ' ν') (stackedEdgeLowerHam ky v κ μ' ν') T

/-- Definitional expansion of `stackedEdgeMonodromy`. -/
theorem stackedEdgeMonodromy_def (ky v κ μ' ν' T : ℝ) :
    stackedEdgeMonodromy ky v κ μ' ν' T =
      Matrix.twoStepFloquetMonodromy
        (stackedEdgeUpperHam ky v κ μ' ν') (stackedEdgeLowerHam ky v κ μ' ν') T := by rfl

/-- Evaluation of `stackedEdgeProp` at $t = T$ ($0 \le T$) equals `stackedEdgeMonodromy`. -/
@[simp]
theorem stackedEdgeProp_self (ky v κ μ' ν' : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    stackedEdgeProp ky v κ μ' ν' T T = stackedEdgeMonodromy ky v κ μ' ν' T := by
  rw [stackedEdgeProp_def, stackedEdgeMonodromy_def, Matrix.twoStepFloquetProp_self _ _ hT]

/-- `stackedEdgeUpperHam` is traceless for all parameters. -/
@[simp]
theorem stackedEdgeUpperHam_trace (ky v κ μ' ν' : ℝ) :
    (stackedEdgeUpperHam ky v κ μ' ν').trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, stackedEdgeUpperHam_apply]; norm_num; ring

/-- `stackedEdgeLowerHam` is traceless for all parameters. -/
@[simp]
theorem stackedEdgeLowerHam_trace (ky v κ μ' ν' : ℝ) :
    (stackedEdgeLowerHam ky v κ μ' ν').trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, stackedEdgeLowerHam_apply]; norm_num; ring

/-- Unit determinant $\det U_{\mathrm{stacked}}(T) = 1$ for all parameters. -/
@[simp]
theorem det_stackedEdgeMonodromy (ky v κ μ' ν' T : ℝ) :
    (stackedEdgeMonodromy ky v κ μ' ν' T).det = 1 := by
  rw [stackedEdgeMonodromy_def]
  exact Matrix.det_twoStepFloquetMonodromy_eq_one (by simp) T

/-- Anti-diagonal $4 \times 4$ layer-reversal involution $\sigma_x \otimes \sigma_x$
($i \mapsto 3 - i$) exchanging upper and lower effective edge Hamiltonians. -/
def stackedEdgeExchange : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ if i.val + j.val = 3 then 1 else 0

/-- Definitional expansion of `stackedEdgeExchange`. -/
theorem stackedEdgeExchange_def :
    stackedEdgeExchange = Matrix.of fun i j ↦ if i.val + j.val = 3 then 1 else 0 := by rfl

/-- Entrywise evaluation of `stackedEdgeExchange`. -/
@[simp, grind =]
theorem stackedEdgeExchange_apply (i j : Fin 4) :
    stackedEdgeExchange i j = if i.val + j.val = 3 then 1 else 0 := by rfl

/-- `stackedEdgeExchange` is an involution: $P^2 = I_4$. -/
@[simp]
theorem stackedEdgeExchange_mul_self : stackedEdgeExchange * stackedEdgeExchange = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Conjugating `stackedEdgeUpperHam` by `stackedEdgeExchange` yields `stackedEdgeLowerHam`. -/
theorem stackedEdgeExchange_conj_upperHam (ky v κ μ' ν' : ℝ) :
    stackedEdgeExchange * stackedEdgeUpperHam ky v κ μ' ν' * stackedEdgeExchange =
      stackedEdgeLowerHam ky v κ μ' ν' := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, sub_eq_add_neg, add_comm]

private def exchangeConjAlgHom : Matrix (Fin 4) (Fin 4) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := stackedEdgeExchange * M * stackedEdgeExchange
  map_one' := by rw [Matrix.mul_one, stackedEdgeExchange_mul_self]
  map_mul' A B := by
    have h : (stackedEdgeExchange * A * stackedEdgeExchange) *
        (stackedEdgeExchange * B * stackedEdgeExchange) =
        stackedEdgeExchange * A * (stackedEdgeExchange * stackedEdgeExchange) *
          (B * stackedEdgeExchange) := by simp only [Matrix.mul_assoc]
    rw [h, stackedEdgeExchange_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc stackedEdgeExchange A B]
  map_zero' := by simp
  map_add' A B := by noncomm_ring
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      stackedEdgeExchange_mul_self]

/-- Half-period glide-exchange factorization:
$U_{\mathrm{stacked}}(T) = \bigl(P \exp(-i \frac{T}{2} H_{\mathrm{stacked-u}})\bigr)^2$. -/
theorem stackedEdgeMonodromy_eq_exchange_mul_exp_sq (ky v κ μ' ν' T : ℝ) :
    stackedEdgeMonodromy ky v κ μ' ν' T =
      (stackedEdgeExchange *
        NormedSpace.exp ((-Complex.I * (T / 2)) • stackedEdgeUpperHam ky v κ μ' ν')) ^ 2 := by
  open scoped Matrix.Norms.Operator in
  have hexp : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
      NormedSpace.exp (stackedEdgeExchange * M * stackedEdgeExchange) =
        stackedEdgeExchange * NormedSpace.exp M * stackedEdgeExchange := fun M ↦
    (NormedSpace.map_exp exchangeConjAlgHom
      ((continuous_const.mul continuous_id).mul continuous_const) M).symm
  rw [stackedEdgeMonodromy_def, Matrix.twoStepFloquetMonodromy_def,
    ← stackedEdgeExchange_conj_upperHam ky v κ μ' ν',
    show (-Complex.I * ((T : ℂ) / 2)) •
        (stackedEdgeExchange * stackedEdgeUpperHam ky v κ μ' ν' * stackedEdgeExchange) =
      stackedEdgeExchange * ((-Complex.I * ((T : ℂ) / 2)) • stackedEdgeUpperHam ky v κ μ' ν') *
        stackedEdgeExchange by rw [Matrix.mul_smul, Matrix.smul_mul],
    hexp, sq]
  simp only [Matrix.mul_assoc]

end EffectiveStackedEdgeModel

/-! ### Section 2: Spin-Parity Reduction, Floquet Sign Repair (Eq. (6)), and Counterexample -/

section FloquetHamiltonianAndParity

/-- Action of the matrix exponential on an eigenvector: if $A *ᵥ \psi = \mu \bullet \psi$, then
$\exp(A) *ᵥ \psi = e^\mu \bullet \psi$. -/
theorem exp_mulVec_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {ψ : ι → ℂ} {μ : ℂ} (hψ : A *ᵥ ψ = μ • ψ) :
    NormedSpace.exp A *ᵥ ψ = Complex.exp μ • ψ := by
  ext i
  have hsumA : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (A ^ k *ᵥ ψ) i)
      ((NormedSpace.exp A *ᵥ ψ) i) := by
    refine (hasSum_sum fun j _ ↦
      (Matrix.exp_series_hasSum_exp_apply A i j).mul_right (ψ j)).congr_fun fun k ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_mul_assoc]
  let N : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ μ
  have hN_pow : ∀ k : ℕ, (N ^ k) 0 0 = μ ^ k := fun k ↦ by
    induction k with
    | zero => simp [N]
    | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]; simp [N, pow_succ]
  have hN_tri : N.IsUpperTriangular := fun a b hab ↦ by fin_cases a; fin_cases b; omega
  have hN_exp : NormedSpace.exp N 0 0 = Complex.exp μ := by
    rw [hN_tri.exp_apply_diag 0, ← Complex.exp_eq_exp_ℂ]; rfl
  have hsumμ : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (μ ^ k * ψ i))
      (Complex.exp μ * ψ i) := by
    have h0 := (Matrix.exp_series_hasSum_exp_apply N 0 0).mul_right (ψ i)
    rw [hN_exp] at h0
    exact h0.congr_fun fun k ↦ by rw [hN_pow k, smul_mul_assoc]
  have hpow_eq : ∀ k : ℕ, (A ^ k *ᵥ ψ) i = μ ^ k * ψ i := fun k ↦ by
    rw [Matrix.mulVec_pow_of_mulVec_eq hψ k, Pi.smul_apply, smul_eq_mul]
  simp_rw [hpow_eq] at hsumA
  rw [Pi.smul_apply, smul_eq_mul]
  exact hsumA.unique hsumμ

private lemma exp_nsmul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℂ) (n : ℕ) :
    NormedSpace.exp ((n : ℂ) • L) = NormedSpace.exp L ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hadd : ((n + 1 : ℕ) : ℂ) • L = (n : ℂ) • L + L := by
      push_cast; rw [add_smul, one_smul]
    rw [hadd, Matrix.exp_add_of_commute _ _ (Commute.smul_left rfl (n : ℂ)), ih, pow_succ]

/-- Repaired effective Floquet Hamiltonian $H_{\mathrm{stacked-eff}} = +i L / T$ associated with
$\exp(L) = U_{\mathrm{stacked}}(T)$ under Eq. (7)'s forward evolution $\exp(-i H t)$. -/
noncomputable def stackedEdgeEffHam (T : ℝ) (L : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.I / T) • L

/-- Definitional expansion of `stackedEdgeEffHam`. -/
theorem stackedEdgeEffHam_def (T : ℝ) (L : Matrix (Fin 4) (Fin 4) ℂ) :
    stackedEdgeEffHam T L = (Complex.I / T) • L := by rfl

/-- Literal Eq. (6) formula $H_{\mathrm{eff}}^{-} = -i L / T$ (line 251 of `arXiv:2507.17295v3`). -/
noncomputable def stackedEdgeEffHamLiteralEq6 (T : ℝ) (L : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I / T) • L

/-- Definitional expansion of `stackedEdgeEffHamLiteralEq6`. -/
theorem stackedEdgeEffHamLiteralEq6_def (T : ℝ) (L : Matrix (Fin 4) (Fin 4) ℂ) :
    stackedEdgeEffHamLiteralEq6 T L = (-Complex.I / T) • L := by rfl

/-- **Sharp sign repair for Eq. (6)**: for $T \ne 0$ and $\exp(L) = U_{\mathrm{stacked}}(T)$,
$\exp(-i T H_{\mathrm{stacked-eff}}) = U_{\mathrm{stacked}}(T)$. -/
theorem exp_stackedEdgeEffHam {ky v κ μ' ν' T : ℝ} {L : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : T ≠ 0) (hL : NormedSpace.exp L = stackedEdgeMonodromy ky v κ μ' ν' T) :
    NormedSpace.exp ((-Complex.I * T) • stackedEdgeEffHam T L) =
      stackedEdgeMonodromy ky v κ μ' ν' T := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hs : (-Complex.I * (T : ℂ)) * (Complex.I / (T : ℂ)) = 1 := by
    rw [show (-Complex.I * (T : ℂ)) * (Complex.I / (T : ℂ)) =
      -(Complex.I * Complex.I) * ((T : ℂ) / (T : ℂ)) by ring, Complex.I_mul_I, div_self hTc]
    ring
  rw [stackedEdgeEffHam_def, smul_smul, hs, one_smul, hL]

/-- **Stroboscopic matching at all periods $n T$** (Fig. 3(b)). -/
theorem pow_stackedEdgeMonodromy_eq_timeEvolution {ky v κ μ' ν' T : ℝ}
    {L : Matrix (Fin 4) (Fin 4) ℂ} (hT : T ≠ 0)
    (hL : NormedSpace.exp L = stackedEdgeMonodromy ky v κ μ' ν' T) (n : ℕ) (φ : Fin 4 → ℂ) :
    (stackedEdgeMonodromy ky v κ μ' ν' T ^ n) *ᵥ φ =
      timeEvolution (stackedEdgeEffHam T L) (n * T) φ := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hs : (-Complex.I * (((n : ℝ) * T : ℝ) : ℂ)) * (Complex.I / (T : ℂ)) = (n : ℂ) := by
    push_cast
    rw [show (-Complex.I * ((n : ℂ) * (T : ℂ))) * (Complex.I / (T : ℂ)) =
      -(Complex.I * Complex.I) * (n : ℂ) * ((T : ℂ) / (T : ℂ)) by ring,
      Complex.I_mul_I, div_self hTc]
    ring
  rw [timeEvolution_def, stackedEdgeEffHam_def, smul_smul, hs, exp_nsmul_matrix, hL]

/-- **Floquet eigenvalue-growth correspondence (Fig. 3(a1, b), lines 262–272)**:
if $H_{\mathrm{stacked-eff}} \phi = E_{\mathrm{eff}} \phi$ ($T > 0$), then
$U_{\mathrm{stacked}}(T) \phi = e^{-i T E_{\mathrm{eff}}} \phi$ with
$\|e^{-i T E_{\mathrm{eff}}}\| = e^{T \cdot \mathrm{Im}(E_{\mathrm{eff}})}$. -/
theorem stackedEdgeMonodromy_eigenvector_of_effHam {ky v κ μ' ν' T : ℝ}
    {L : Matrix (Fin 4) (Fin 4) ℂ} {φ : Fin 4 → ℂ} {E_eff : ℂ}
    (hT : 0 < T) (hL : NormedSpace.exp L = stackedEdgeMonodromy ky v κ μ' ν' T)
    (heig : stackedEdgeEffHam T L *ᵥ φ = E_eff • φ) :
    stackedEdgeMonodromy ky v κ μ' ν' T *ᵥ φ = Complex.exp (-Complex.I * T * E_eff) • φ ∧
      ‖Complex.exp (-Complex.I * T * E_eff)‖ = Real.exp (T * E_eff.im) ∧
      (1 < ‖Complex.exp (-Complex.I * T * E_eff)‖ ↔ 0 < E_eff.im) := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  have hs : (-Complex.I * (T : ℂ)) * (Complex.I / (T : ℂ)) = 1 := by
    rw [show (-Complex.I * (T : ℂ)) * (Complex.I / (T : ℂ)) =
      -(Complex.I * Complex.I) * ((T : ℂ) / (T : ℂ)) by ring, Complex.I_mul_I, div_self hTc]
    ring
  have hLeig : L *ᵥ φ = (-Complex.I * T * E_eff) • φ := by
    have hL_eq : L = (-Complex.I * (T : ℂ)) • stackedEdgeEffHam T L := by
      rw [stackedEdgeEffHam_def, smul_smul, hs, one_smul]
    conv_lhs => rw [hL_eq]
    rw [Matrix.smul_mulVec, heig, smul_smul, mul_assoc]
  have hnorm : ‖Complex.exp (-Complex.I * T * E_eff)‖ = Real.exp (T * E_eff.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  exact ⟨by rw [← hL]; exact exp_mulVec_of_mulVec_eq hLeig, hnorm,
    by rw [hnorm, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left hT]⟩

/-- With Eq. (6)'s literal $-i / T$ prefactor, $\exp(-i T H_{\mathrm{eff}}^{-}) =
U_{\mathrm{stacked}}(T)^{-1}$. -/
theorem exp_stackedEdgeEffHamLiteralEq6_eq_inv {ky v κ μ' ν' T : ℝ}
    {L : Matrix (Fin 4) (Fin 4) ℂ} (hT : T ≠ 0)
    (hL : NormedSpace.exp L = stackedEdgeMonodromy ky v κ μ' ν' T) :
    NormedSpace.exp ((-Complex.I * T) • stackedEdgeEffHamLiteralEq6 T L) =
      (stackedEdgeMonodromy ky v κ μ' ν' T)⁻¹ := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hs : (-Complex.I * (T : ℂ)) * (-Complex.I / (T : ℂ)) = -1 := by
    rw [show (-Complex.I * (T : ℂ)) * (-Complex.I / (T : ℂ)) =
      (Complex.I * Complex.I) * ((T : ℂ) / (T : ℂ)) by ring, Complex.I_mul_I, div_self hTc]
    ring
  rw [stackedEdgeEffHamLiteralEq6_def, smul_smul, hs, neg_one_smul]
  symm; apply Matrix.inv_eq_right_inv; rw [← hL]; exact Matrix.exp_mul_exp_neg L

/-- Spin-parity change-of-basis matrix $P$ reducing `stackedEdgeUpperHam 0` and
`stackedEdgeLowerHam 0` at $k_y = 0$ into two $2 \times 2$ blocks. -/
def stackedEdgeParityBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1]]

/-- Definitional expansion of `stackedEdgeParityBasis`. -/
theorem stackedEdgeParityBasis_def :
    stackedEdgeParityBasis =
      Matrix.of ![![1, 0, 1, 0], ![1, 0, -1, 0], ![0, 1, 0, -1], ![0, 1, 0, 1]] := by rfl

/-- Inverse parity basis matrix $\frac{1}{2} P^{\mathsf{T}}$. -/
noncomputable def stackedEdgeParityBasisInv : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • stackedEdgeParityBasisᵀ

/-- Definitional expansion of `stackedEdgeParityBasisInv`. -/
theorem stackedEdgeParityBasisInv_def :
    stackedEdgeParityBasisInv = (1 / 2 : ℂ) • stackedEdgeParityBasisᵀ := by rfl

/-- Right inverse identity $P P^{-1} = I_4$. -/
@[simp]
theorem stackedEdgeParityBasis_mul_inv :
    stackedEdgeParityBasis * stackedEdgeParityBasisInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stackedEdgeParityBasis_def, stackedEdgeParityBasisInv_def,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Left inverse identity $P^{-1} P = I_4$. -/
@[simp]
theorem stackedEdgeParityBasisInv_mul :
    stackedEdgeParityBasisInv * stackedEdgeParityBasis = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stackedEdgeParityBasis_def, stackedEdgeParityBasisInv_def,
      Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- $2 \times 2$ block-diagonal embedding into $\mathrm{Mat}_{4 \times 4}(\mathbb{C})$. -/
def stackedEdgeBlockDiag (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2)

/-- Definitional expansion of `stackedEdgeBlockDiag`. -/
theorem stackedEdgeBlockDiag_def
    (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    stackedEdgeBlockDiag p =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 0 0 p.2) := by rfl

private def blockDiag4AlgHom :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun := stackedEdgeBlockDiag
  map_one' := by
    rw [stackedEdgeBlockDiag_def, Prod.fst_one, Prod.snd_one, Matrix.fromBlocks_one]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  map_mul' p q := by
    rw [stackedEdgeBlockDiag_def, stackedEdgeBlockDiag_def, stackedEdgeBlockDiag_def,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Prod.fst_mul, Prod.snd_mul]
    rw [show Matrix.fromBlocks (p.1 * q.1) 0 0 (p.2 * q.2) =
      Matrix.fromBlocks p.1 0 0 p.2 * Matrix.fromBlocks q.1 0 0 q.2 by
        simp [Matrix.fromBlocks_multiply]]
    exact (Matrix.submatrix_mul_equiv (Matrix.fromBlocks p.1 0 0 p.2)
      (Matrix.fromBlocks q.1 0 0 q.2) finSumFinEquiv.symm finSumFinEquiv.symm
      finSumFinEquiv.symm).symm
  map_zero' := by
    rw [stackedEdgeBlockDiag_def, Prod.fst_zero, Prod.snd_zero, Matrix.fromBlocks_zero]
    ext i j; simp [Matrix.reindex_apply]
  map_add' p q := by
    rw [stackedEdgeBlockDiag_def, stackedEdgeBlockDiag_def, stackedEdgeBlockDiag_def,
      Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Prod.fst_add, Prod.snd_add]
    rw [show Matrix.fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2) =
      Matrix.fromBlocks p.1 0 0 p.2 + Matrix.fromBlocks q.1 0 0 q.2 by
        simp [Matrix.fromBlocks_add]]
    rfl
  commutes' c := by
    ext i j
    rcases (finSumFinEquiv (m := 2) (n := 2)).surjective i with ⟨i' | i', rfl⟩ <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).surjective j with ⟨j' | j', rfl⟩ <;>
      simp [stackedEdgeBlockDiag_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

private noncomputable def parityConjAlgHom :
    Matrix (Fin 4) (Fin 4) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := stackedEdgeParityBasis * M * stackedEdgeParityBasisInv
  map_one' := by rw [Matrix.mul_one, stackedEdgeParityBasis_mul_inv]
  map_mul' A B := by
    have h : (stackedEdgeParityBasis * A * stackedEdgeParityBasisInv) *
        (stackedEdgeParityBasis * B * stackedEdgeParityBasisInv) =
        stackedEdgeParityBasis * A * (stackedEdgeParityBasisInv * stackedEdgeParityBasis) *
          (B * stackedEdgeParityBasisInv) := by simp only [Matrix.mul_assoc]
    rw [h, stackedEdgeParityBasisInv_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc stackedEdgeParityBasis A B]
  map_zero' := by simp
  map_add' A B := by noncomm_ring
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      stackedEdgeParityBasis_mul_inv]

private noncomputable def parityBlockAlgHom :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  parityConjAlgHom.comp blockDiag4AlgHom

private lemma exp_parityBlockAlgHom (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (parityBlockAlgHom p) =
      parityBlockAlgHom (NormedSpace.exp p.1, NormedSpace.exp p.2) := by
  open scoped Matrix.Norms.Operator in
  have hcont_diag : Continuous blockDiag4AlgHom := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    rcases (finSumFinEquiv (m := 2) (n := 2)).surjective i with ⟨i' | i', rfl⟩ <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).surjective j with ⟨j' | j', rfl⟩ <;>
      simp only [blockDiag4AlgHom, stackedEdgeBlockDiag_def, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact (continuous_apply j').comp
        ((continuous_apply (A := fun _ : Fin 2 ↦ Fin 2 → ℂ) i').comp continuous_fst)
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply j').comp
        ((continuous_apply (A := fun _ : Fin 2 ↦ Fin 2 → ℂ) i').comp continuous_snd)
  have hcont : Continuous parityBlockAlgHom :=
    ((continuous_const.mul continuous_id).mul continuous_const).comp hcont_diag
  have hexp_prod : NormedSpace.exp p = (NormedSpace.exp p.1, NormedSpace.exp p.2) :=
    Prod.ext (NormedSpace.map_exp (AlgHom.fst ℂ _ _) continuous_fst p)
      (NormedSpace.map_exp (AlgHom.snd ℂ _ _) continuous_snd p)
  rw [← hexp_prod]
  exact (NormedSpace.map_exp parityBlockAlgHom hcont p).symm

/-- Reduced $2 \times 2$ upper-edge Pauli generator $P(\nu', 0, -i\kappa v)$ at $k_y = 0$. -/
noncomputable def stackedEdgeReducedUpper (v κ ν' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (ν' : ℂ) 0 (-Complex.I * κ * v)

/-- Definitional expansion of `stackedEdgeReducedUpper`. -/
theorem stackedEdgeReducedUpper_def (v κ ν' : ℝ) :
    stackedEdgeReducedUpper v κ ν' =
      QuantumInformation.pauliVecMat (ν' : ℂ) 0 (-Complex.I * κ * v) := by rfl

/-- Reduced $2 \times 2$ lower-edge Pauli generator $P(\nu', 0, +i\kappa v)$ at $k_y = 0$. -/
noncomputable def stackedEdgeReducedLower (v κ ν' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat (ν' : ℂ) 0 (Complex.I * κ * v)

/-- Definitional expansion of `stackedEdgeReducedLower`. -/
theorem stackedEdgeReducedLower_def (v κ ν' : ℝ) :
    stackedEdgeReducedLower v κ ν' =
      QuantumInformation.pauliVecMat (ν' : ℂ) 0 (Complex.I * κ * v) := by rfl

/-- Reduced $2 \times 2$ one-period anti-parallel Floquet monodromy matrix at $k_y = 0$. -/
noncomputable def stackedEdgeReducedMonodromy (v κ ν' T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetMonodromy
    (stackedEdgeReducedUpper v κ ν') (stackedEdgeReducedLower v κ ν') T

/-- Definitional expansion of `stackedEdgeReducedMonodromy`. -/
theorem stackedEdgeReducedMonodromy_def (v κ ν' T : ℝ) :
    stackedEdgeReducedMonodromy v κ ν' T =
      Matrix.twoStepFloquetMonodromy
        (stackedEdgeReducedUpper v κ ν') (stackedEdgeReducedLower v κ ν') T := by rfl

/-- Unit determinant $\det U_{\mathrm{red}}(T) = 1$ of `stackedEdgeReducedMonodromy`. -/
@[simp]
theorem det_stackedEdgeReducedMonodromy (v κ ν' T : ℝ) :
    (stackedEdgeReducedMonodromy v κ ν' T).det = 1 := by
  rw [stackedEdgeReducedMonodromy_def, stackedEdgeReducedUpper_def, stackedEdgeReducedLower_def]
  exact QuantumInformation.det_twoStepFloquetMonodromy_pauliVecMat T _ _ _ _ _ _

/-- Spin-parity block-diagonalization of the $k_y = 0$ one-period stacked-edge monodromy matrix
`stackedEdgeMonodromy 0 v κ μ' ν' T` into phase-shifted copies of
`stackedEdgeReducedMonodromy v κ ν' T`. -/
theorem stackedEdgeMonodromy_zero_ky_eq_parityBlock (v κ μ' ν' T : ℝ) :
    stackedEdgeMonodromy 0 v κ μ' ν' T =
      stackedEdgeParityBasis *
        stackedEdgeBlockDiag
          (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T,
            Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T) *
        stackedEdgeParityBasisInv := by
  have hsymm : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 ∧
      (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := ⟨rfl, rfl, rfl, rfl⟩
  have hu_mul : stackedEdgeUpperHam 0 v κ μ' ν' * stackedEdgeParityBasis =
      stackedEdgeParityBasis * stackedEdgeBlockDiag
        ((μ' : ℂ) • 1 + stackedEdgeReducedUpper v κ ν',
          (-(μ' : ℂ)) • 1 + stackedEdgeReducedUpper v κ ν') := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [stackedEdgeParityBasis_def, stackedEdgeBlockDiag_def,
        stackedEdgeReducedUpper_def, Matrix.reindex_apply, hsymm] <;>
      ring
  have hl_mul : stackedEdgeLowerHam 0 v κ μ' ν' * stackedEdgeParityBasis =
      stackedEdgeParityBasis * stackedEdgeBlockDiag
        ((μ' : ℂ) • 1 + stackedEdgeReducedLower v κ ν',
          (-(μ' : ℂ)) • 1 + stackedEdgeReducedLower v κ ν') := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [stackedEdgeParityBasis_def, stackedEdgeBlockDiag_def,
        stackedEdgeReducedLower_def, Matrix.reindex_apply, hsymm] <;>
      ring
  have hu : stackedEdgeUpperHam 0 v κ μ' ν' =
      parityBlockAlgHom ((μ' : ℂ) • 1 + stackedEdgeReducedUpper v κ ν',
        (-(μ' : ℂ)) • 1 + stackedEdgeReducedUpper v κ ν') := by
    calc
      stackedEdgeUpperHam 0 v κ μ' ν'
          = stackedEdgeUpperHam 0 v κ μ' ν' *
              (stackedEdgeParityBasis * stackedEdgeParityBasisInv) := by
            rw [stackedEdgeParityBasis_mul_inv, Matrix.mul_one]
      _ = (stackedEdgeUpperHam 0 v κ μ' ν' * stackedEdgeParityBasis) *
            stackedEdgeParityBasisInv := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hu_mul]; rfl
  have hl : stackedEdgeLowerHam 0 v κ μ' ν' =
      parityBlockAlgHom ((μ' : ℂ) • 1 + stackedEdgeReducedLower v κ ν',
        (-(μ' : ℂ)) • 1 + stackedEdgeReducedLower v κ ν') := by
    calc
      stackedEdgeLowerHam 0 v κ μ' ν'
          = stackedEdgeLowerHam 0 v κ μ' ν' *
              (stackedEdgeParityBasis * stackedEdgeParityBasisInv) := by
            rw [stackedEdgeParityBasis_mul_inv, Matrix.mul_one]
      _ = (stackedEdgeLowerHam 0 v κ μ' ν' * stackedEdgeParityBasis) *
            stackedEdgeParityBasisInv := (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [hl_mul]; rfl
  change _ = parityBlockAlgHom
    (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T,
      Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T)
  rw [stackedEdgeMonodromy_def, Matrix.twoStepFloquetMonodromy_def, hu, hl, ← map_smul,
    ← map_smul, exp_parityBlockAlgHom, exp_parityBlockAlgHom, ← map_mul]
  congr 1
  have hsec : ∀ d : ℂ,
      NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) • (d • 1 + stackedEdgeReducedLower v κ ν')) *
        NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) •
          (d • 1 + stackedEdgeReducedUpper v κ ν')) =
      Complex.exp (-Complex.I * d * T) • stackedEdgeReducedMonodromy v κ ν' T := fun d ↦ by
    rw [Matrix.exp_neg_I_smul_add_scalar d (stackedEdgeReducedLower v κ ν') ((T : ℂ) / 2),
      Matrix.exp_neg_I_smul_add_scalar d (stackedEdgeReducedUpper v κ ν') ((T : ℂ) / 2),
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add,
      stackedEdgeReducedMonodromy_def, Matrix.twoStepFloquetMonodromy_def]
    congr 2; ring
  refine Prod.ext (hsec (μ' : ℂ)) ?_
  have hneg := hsec (-(μ' : ℂ))
  rw [show -Complex.I * (-(μ' : ℂ)) * (T : ℂ) = Complex.I * (μ' : ℂ) * (T : ℂ) by ring] at hneg
  exact hneg

/-- Closed-form trace factorization at $k_y = 0$:
$\mathrm{tr}\,U_{\mathrm{stacked}}(T) = 2 \cos(\mu' T)\,\mathrm{tr}\,U_{\mathrm{red}}(T)$. -/
theorem trace_stackedEdgeMonodromy_zero_ky (v κ μ' ν' T : ℝ) :
    (stackedEdgeMonodromy 0 v κ μ' ν' T).trace =
      2 * Real.cos (μ' * T) * (stackedEdgeReducedMonodromy v κ ν' T).trace := by
  rw [stackedEdgeMonodromy_zero_ky_eq_parityBlock]
  let A := Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
  let B := Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
  have htr_conj : (stackedEdgeParityBasis * stackedEdgeBlockDiag (A, B) *
      stackedEdgeParityBasisInv).trace = (stackedEdgeBlockDiag (A, B)).trace := by
    rw [Matrix.trace_mul_cycle, stackedEdgeParityBasisInv_mul, Matrix.one_mul]
  have htr_diag : (stackedEdgeBlockDiag (A, B)).trace = A.trace + B.trace := by
    change ∑ i : Fin 4, (Matrix.fromBlocks A 0 0 B) (finSumFinEquiv.symm i)
        (finSumFinEquiv.symm i) = A.trace + B.trace
    rw [Equiv.sum_comp (finSumFinEquiv (m := 2) (n := 2)).symm
      (fun x : Fin 2 ⊕ Fin 2 ↦ Matrix.fromBlocks A 0 0 B x x)]
    simp [Fintype.sum_sum_type, Matrix.trace]
  rw [htr_conj, htr_diag]
  dsimp [A, B]
  rw [Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← add_mul]
  have hcos : Complex.exp (-Complex.I * (μ' : ℂ) * T) + Complex.exp (Complex.I * (μ' : ℂ) * T) =
      2 * (Real.cos (μ' * T) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : -Complex.I * (μ' : ℂ) * T = -((μ' * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (μ' : ℂ) * T = ((μ' * T : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    ring
  rw [hcos]

/-- Characteristic polynomial factorization of `stackedEdgeMonodromy 0 v κ μ' ν' T`. -/
theorem charpoly_stackedEdgeMonodromy_zero_ky (v κ μ' ν' T : ℝ) :
    (stackedEdgeMonodromy 0 v κ μ' ν' T).charpoly =
      (Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T).charpoly *
        (Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T).charpoly := by
  rw [stackedEdgeMonodromy_zero_ky_eq_parityBlock]
  let A := Complex.exp (-Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
  let B := Complex.exp (Complex.I * μ' * T) • stackedEdgeReducedMonodromy v κ ν' T
  change (stackedEdgeParityBasis * stackedEdgeBlockDiag (A, B) *
      stackedEdgeParityBasisInv).charpoly = A.charpoly * B.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, stackedEdgeParityBasisInv_mul, Matrix.one_mul,
    Matrix.charpoly, Matrix.charpoly, Matrix.charpoly]
  have hcharm : Matrix.charmatrix (stackedEdgeBlockDiag (A, B)) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (Matrix.charmatrix A) 0 0 (Matrix.charmatrix B)) := by
    ext i j
    rcases (finSumFinEquiv (m := 2) (n := 2)).surjective i with ⟨i' | i', rfl⟩ <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).surjective j with ⟨j' | j', rfl⟩ <;>
      simp [Matrix.charmatrix, stackedEdgeBlockDiag_def, Matrix.diagonal_apply]
  rw [hcharm, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

/-- **Genuine-carrier counterexample to Eq. (6)'s minus sign (`arXiv:2507.17295v3`, line 251)**:
at $(k_y, v, \kappa, \mu', \nu', T) = (0, 1, 0, 1, 0, 1)$, there is an explicit matrix logarithm
$L \in \mathrm{Mat}_{4 \times 4}(\mathbb{C})$ with $\exp(L) = U_{\mathrm{stacked}}(1)$ for which
`stackedEdgeEffHam 1 L` ($+i L / T$) reproduces $U_{\mathrm{stacked}}(1)$, whereas Eq. (6)'s
literal `stackedEdgeEffHamLiteralEq6 1 L` ($-i L / T$) yields
$U_{\mathrm{stacked}}(1)^{-1} \ne U_{\mathrm{stacked}}(1)$; and at the non-Hermitian amplified
dome point $(0, 1, 5, 0, 3, 1)$, $U_{\mathrm{stacked}}(1)^{-1} \ne U_{\mathrm{stacked}}(1)$
likewise inverts amplified modes into decaying ones. -/
theorem erratum_eq_6_minus_sign_inverts_monodromy :
    (∃ L : Matrix (Fin 4) (Fin 4) ℂ,
      NormedSpace.exp L = stackedEdgeMonodromy 0 1 0 1 0 1 ∧
        NormedSpace.exp ((-Complex.I * (1 : ℝ)) • stackedEdgeEffHam 1 L) =
          stackedEdgeMonodromy 0 1 0 1 0 1 ∧
        NormedSpace.exp ((-Complex.I * (1 : ℝ)) • stackedEdgeEffHamLiteralEq6 1 L) =
          (stackedEdgeMonodromy 0 1 0 1 0 1)⁻¹ ∧
        NormedSpace.exp ((-Complex.I * (1 : ℝ)) • stackedEdgeEffHamLiteralEq6 1 L) ≠
          stackedEdgeMonodromy 0 1 0 1 0 1) ∧
    (stackedEdgeMonodromy 0 1 5 0 3 1)⁻¹ ≠ stackedEdgeMonodromy 0 1 5 0 3 1 := by
  constructor
  · let L : Matrix (Fin 4) (Fin 4) ℂ := (-Complex.I) • stackedEdgeUpperHam 0 1 0 1 0
    have hEqHam : stackedEdgeLowerHam 0 1 0 1 0 = stackedEdgeUpperHam 0 1 0 1 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hL : NormedSpace.exp L = stackedEdgeMonodromy 0 1 0 1 0 1 := by
      rw [stackedEdgeMonodromy_def, Matrix.twoStepFloquetMonodromy_def, hEqHam]
      have hcomm : Commute ((-Complex.I * (((1 : ℝ) : ℂ) / 2)) • stackedEdgeUpperHam 0 1 0 1 0)
          ((-Complex.I * (((1 : ℝ) : ℂ) / 2)) • stackedEdgeUpperHam 0 1 0 1 0) := rfl
      have hhalf : (-Complex.I * (((1 : ℝ) : ℂ) / 2)) • stackedEdgeUpperHam 0 1 0 1 0 +
          (-Complex.I * (((1 : ℝ) : ℂ) / 2)) • stackedEdgeUpperHam 0 1 0 1 0 = L := by
        rw [← add_smul]; dsimp [L]; congr 1; ring
      rw [← hhalf, Matrix.exp_add_of_commute _ _ hcomm]
    refine ⟨L, hL, exp_stackedEdgeEffHam one_ne_zero hL,
      exp_stackedEdgeEffHamLiteralEq6_eq_inv one_ne_zero hL, ?_⟩
    rw [exp_stackedEdgeEffHamLiteralEq6_eq_inv one_ne_zero hL]
    intro heq
    have hsq : stackedEdgeMonodromy 0 1 0 1 0 1 * stackedEdgeMonodromy 0 1 0 1 0 1 = 1 := by
      have hmul := Matrix.nonsing_inv_mul (stackedEdgeMonodromy 0 1 0 1 0 1)
        (by rw [det_stackedEdgeMonodromy]; exact isUnit_one)
      rwa [heq] at hmul
    have htr := congrArg Matrix.trace hsq
    have hred : ∀ T : ℝ, stackedEdgeReducedMonodromy 1 0 0 T = 1 := fun T ↦ by
      simp [stackedEdgeReducedMonodromy_def, stackedEdgeReducedUpper_def,
        stackedEdgeReducedLower_def, Matrix.twoStepFloquetMonodromy_def,
        QuantumInformation.pauliVecMat_zero]
    have hU2 : stackedEdgeMonodromy 0 1 0 1 0 1 * stackedEdgeMonodromy 0 1 0 1 0 1 =
        stackedEdgeMonodromy 0 1 0 1 0 2 := by
      rw [stackedEdgeMonodromy_zero_ky_eq_parityBlock 1 0 1 0 1,
        stackedEdgeMonodromy_zero_ky_eq_parityBlock 1 0 1 0 2]
      change parityBlockAlgHom _ * parityBlockAlgHom _ = parityBlockAlgHom _
      rw [← map_mul, hred 1, hred 2]
      congr 1
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [Prod.snd_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
          ← Complex.exp_add]
        congr 2; push_cast; ring
    rw [hU2, trace_stackedEdgeMonodromy_zero_ky, hred 2, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_one, Fintype.card_fin] at htr
    have hcos1 : Real.cos 2 = 1 := by
      have hreal : (2 * Real.cos (1 * 2) * 2 : ℝ) = 4 := by exact_mod_cast htr
      rw [one_mul] at hreal
      linarith
    linarith [Real.cos_two_neg]
  · intro heq
    have hsq : stackedEdgeMonodromy 0 1 5 0 3 1 * stackedEdgeMonodromy 0 1 5 0 3 1 = 1 := by
      have hmul := Matrix.nonsing_inv_mul (stackedEdgeMonodromy 0 1 5 0 3 1)
        (by rw [det_stackedEdgeMonodromy]; exact isUnit_one)
      rwa [heq] at hmul
    have hU2 : stackedEdgeMonodromy 0 1 5 0 3 1 =
        parityBlockAlgHom (stackedEdgeReducedMonodromy 1 5 3 1,
          stackedEdgeReducedMonodromy 1 5 3 1) := by
      have h := stackedEdgeMonodromy_zero_ky_eq_parityBlock 1 5 0 3 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul] at h
      exact h
    rw [hU2, ← map_mul] at hsq
    have hconj := congrArg (fun M ↦ stackedEdgeParityBasisInv * M * stackedEdgeParityBasis) hsq
    change stackedEdgeParityBasisInv *
        (stackedEdgeParityBasis * stackedEdgeBlockDiag _ * stackedEdgeParityBasisInv) *
        stackedEdgeParityBasis = _ at hconj
    have hlhs : ∀ Q, stackedEdgeParityBasisInv *
        (stackedEdgeParityBasis * Q * stackedEdgeParityBasisInv) * stackedEdgeParityBasis = Q :=
      fun Q ↦ by
        rw [show stackedEdgeParityBasisInv *
            (stackedEdgeParityBasis * Q * stackedEdgeParityBasisInv) * stackedEdgeParityBasis =
          (stackedEdgeParityBasisInv * stackedEdgeParityBasis) * Q *
            (stackedEdgeParityBasisInv * stackedEdgeParityBasis) by
            simp only [Matrix.mul_assoc],
          stackedEdgeParityBasisInv_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, Matrix.mul_one, stackedEdgeParityBasisInv_mul] at hconj
    have hred_sq : stackedEdgeReducedMonodromy 1 5 3 1 ^ 2 = 1 := by
      rw [sq]
      have hconj' := congrArg (Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm) hconj
      ext a b
      have hcell := congrFun (congrFun hconj' (Sum.inl a)) (Sum.inl b)
      simpa [stackedEdgeBlockDiag_def, Matrix.one_apply,
        finSumFinEquiv.injective.eq_iff] using hcell
    have hch := Matrix.aeval_self_charpoly (stackedEdgeReducedMonodromy 1 5 3 1)
    rw [Matrix.charpoly_fin_two, det_stackedEdgeReducedMonodromy] at hch
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, one_smul] at hch
    have htr_smul : (stackedEdgeReducedMonodromy 1 5 3 1).trace •
        stackedEdgeReducedMonodromy 1 5 3 1 = (2 : ℂ) • 1 := by
      have h0 : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (stackedEdgeReducedMonodromy 1 5 3 1).trace • stackedEdgeReducedMonodromy 1 5 3 1 =
          stackedEdgeReducedMonodromy 1 5 3 1 ^ 2 -
            ((stackedEdgeReducedMonodromy 1 5 3 1).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
              stackedEdgeReducedMonodromy 1 5 3 1 + 1 := by
        rw [hred_sq, Matrix.smul_mul, Matrix.one_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      exact (sub_eq_zero.mp (h0.trans hch)).symm
    have hdet_tr := congrArg Matrix.det htr_smul
    rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, det_stackedEdgeReducedMonodromy,
      Matrix.det_one, mul_one, mul_one] at hdet_tr
    have hω : (4 * Complex.I : ℂ) ^ 2 = (3 : ℂ) ^ 2 + 0 ^ 2 + (-Complex.I * 5 * 1) ^ 2 := by
      rw [show (4 * Complex.I : ℂ) ^ 2 = 16 * (Complex.I * Complex.I) by ring,
        show (-Complex.I * 5 * 1 : ℂ) ^ 2 = 25 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring
    have hω' : (4 * Complex.I : ℂ) ^ 2 = (3 : ℂ) ^ 2 + 0 ^ 2 + (Complex.I * 5 * 1) ^ 2 := by
      rw [show (4 * Complex.I : ℂ) ^ 2 = 16 * (Complex.I * Complex.I) by ring,
        show (Complex.I * 5 * 1 : ℂ) ^ 2 = 25 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      ring
    have htr_val : (stackedEdgeReducedMonodromy 1 5 3 1).trace =
        ((2 * (Real.cosh 2 ^ 2 - 34 * (Real.sinh 2 / 4) ^ 2) : ℝ) : ℂ) := by
      rw [stackedEdgeReducedMonodromy_def, stackedEdgeReducedUpper_def,
        stackedEdgeReducedLower_def]
      push_cast
      rw [QuantumInformation.trace_twoStepFloquetMonodromy_pauliVecMat 1 3 0 (-Complex.I * 5 * 1)
        3 0 (Complex.I * 5 * 1) (4 * Complex.I) (4 * Complex.I) hω hω',
        QuantumInformation.pauliCos_eq_cos,
        QuantumInformation.pauliSinc_of_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero),
        show (4 * Complex.I : ℂ) * (((1 : ℝ) : ℂ) / 2) = (2 : ℝ) * Complex.I by push_cast; ring,
        Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
        show (3 : ℂ) * 3 + 0 * 0 + (-Complex.I * 5 * 1) * (Complex.I * 5 * 1) =
          9 - 25 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
      push_cast; field_simp [Complex.I_ne_zero]; ring
    rw [htr_val] at hdet_tr
    have hreal_sq : (2 * (Real.cosh 2 ^ 2 - 34 * (Real.sinh 2 / 4) ^ 2)) ^ 2 = (4 : ℝ) := by
      exact_mod_cast hdet_tr
    have hcs_id : Real.cosh 2 ^ 2 - 16 * (Real.sinh 2 / 4) ^ 2 = 1 := by
      linear_combination Real.cosh_sq_sub_sinh_sq 2
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hem2 : Real.exp (-2) ≤ 1 / 4 := by
      have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (-2)]
    have hs_ge : (15 / 8 : ℝ) ≤ Real.sinh 2 := by rw [Real.sinh_eq]; linarith
    have hval_lt : 2 * (Real.cosh 2 ^ 2 - 34 * (Real.sinh 2 / 4) ^ 2) < -2 := by
      have hrew : Real.cosh 2 ^ 2 - 34 * (Real.sinh 2 / 4) ^ 2 =
          1 - 18 * (Real.sinh 2 / 4) ^ 2 := by linear_combination hcs_id
      rw [hrew]; nlinarith
    nlinarith

end FloquetHamiltonianAndParity

end Papers.arxiv_2507_17295
