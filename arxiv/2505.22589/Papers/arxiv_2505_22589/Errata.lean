module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.YangBaxter
public import Papers.arxiv_2505_22589.BowtieRootSystems
public import Papers.arxiv_2505_22589.DualS3Flow
public import Papers.arxiv_2505_22589.DualS5Flow
public import Papers.arxiv_2505_22589.DualSpheresDiagrams
public import Papers.arxiv_2505_22589.GeneralSpheresFlow
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE
public import Papers.arxiv_2505_22589.SausageModel
public import Papers.arxiv_2505_22589.SphereDeformation
public import Papers.arxiv_2505_22589.UVConformalPerturbation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2505_22589.O4DualElliptic

/-!
# Source Discrepancies, Counterexamples, and Repaired Theorems (`arXiv:2505.22589v2`)

This module records compiling counterexamples on genuine carriers and sharp repaired theorems for
items 1–7 of the mathematical discrepancies in Sec. 2.2–2.4 and Sec. 3.1–3.3 of Bychkov and
Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*
(`arXiv:2505.22589v2`), proved under standard Lean axioms (while `LaxAndDiagramErrata` covers the
Sec. 2.1 PCM (`eqs. (2.9)–(2.10)`), Sec. 2.2 YB-$G/H$ Lax (`eqs. (2.30)–(2.31)`), and
Sec. 3.1–3.2 left-arrow $(V, \omega)$ restriction discrepancies (`eqs. (3.25), (3.41)`)):

1. **Sec. 2.2, eqs. (2.23), (2.25)**: sign of the linear $R$-term in `mcYBE` and initial term in
   the non-split geometric series for $(1 - \eta R)^{-1}$.
2. **Sec. 2.3, eq. (2.43)**: sign of the imaginary Toda shift $\phi \mapsto \phi \pm
   \frac{i}{2}\log\sinh^2 y$.
3. **Sec. 2.4, eq. (2.54)**: extraneous $\kappa^2$ factor in the middle expression for
   $b_k(\boldsymbol{\theta})$.
4. **Sec. 2.4, eqs. (2.55)–(2.60)**: misindexed $V_{\mathbb{S}^{2N}}, V_{\mathbb{S}^{2N+1}}$ in
   eqs. (2.55)–(2.56) (failing for $N \ge 2$), overall $-i\kappa$ vs. $+i\kappa$ sign (and upper
   limit $n$ vs. $N$) in $\omega_{\mathbb{S}^{2N}}, \omega_{\mathbb{S}^{2N+1}}$ (eqs.
   (2.57)–(2.58)), and RG rate $2N - 1$ (even) / $2N$ (odd) vs. $N - 2$ (eq. (2.60)).
5. **Sec. 2.4, eqs. (2.63)–(2.64)**: $\mathrm{O}(2N)$ bowtie (`O(2N)-bantik`, eq. (2.63))
   right-leaf labels $\boldsymbol{\alpha}_{2N-1}, \boldsymbol{\alpha}_{2N}$ vs.
   $\boldsymbol{\alpha}_{2N+1}, \boldsymbol{\alpha}_{2N+2}$ (and lowercase $n$ in
   `O(2N+1)-bantik`, eq. (2.64)).
6. **Sec. 3.1, eq. (3.15)**: first-order $\mathrm{O}(4)$ dual UV dilaton slope
   $\rho = (0, 0, -\frac{i}{2})$ vs. $(0, 0, +\frac{i}{2})$.
7. **Sec. 3.1–3.3, eqs. (3.25), (3.41)–(3.44)**: prose/diagrams at (3.25), (3.41)–(3.42) claim
   $(V, \omega)$ on $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ restrict from odd
   $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$ rather than even $\mathrm{YB}\text{-}\mathbb{S}^{2N}$
   (`dualSpheres_V_omega_errata` addresses the right restriction arrows; left restriction arrows
   are in `LaxAndDiagramErrata`), and the explicit $V$ formula in eq. (3.43) inherits the
   misindexing of eq. (2.55) (while eq. (3.44) in `v2` fixes the RG rate to
   $\kappa(t) = -\tanh((2N - 2)t)$).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

private theorem christoffel_time_congr {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {G₁ G₂ : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {t₁ t₂ : ℝ} (hG : G₁ t₁ = G₂ t₂) :
    christoffel G₁ t₁ = christoffel G₂ t₂ := by
  ext x lam mu nu; simp only [christoffel_apply, hG]

private theorem ricciTensorCoord_time_congr {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {G₁ G₂ : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {t₁ t₂ : ℝ} (hG : G₁ t₁ = G₂ t₂) :
    ricciTensorCoord G₁ t₁ = ricciTensorCoord G₂ t₂ := by
  have hc := christoffel_time_congr hG
  ext x mu nu; simp only [ricciTensorCoord_apply, riemannTensor_apply, hc]

private theorem covDerivCovector_time_congr {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {G₁ G₂ : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {V₁ V₂ : ℝ → (Fin n → ℝ) → (Fin n → 𝕜)} {t₁ t₂ : ℝ} (hG : G₁ t₁ = G₂ t₂)
    (hV : V₁ t₁ = V₂ t₂) :
    covDerivCovector G₁ V₁ t₁ = covDerivCovector G₂ V₂ t₂ := by
  have hc := christoffel_time_congr hG
  ext x mu nu; simp only [covDerivCovector_apply, hc, hV]

private theorem hSquared_time_congr {n : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {G₁ G₂ B₁ B₂ : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) 𝕜}
    {t₁ t₂ : ℝ} (hG : G₁ t₁ = G₂ t₂) (hB : B₁ t₁ = B₂ t₂) :
    hSquared G₁ B₁ t₁ = hSquared G₂ B₂ t₂ := by
  ext x mu nu; simp only [hSquared_apply, hForm_apply, hG, hB]

/-! ### 1. Modified Classical Yang–Baxter Equation Sign and Resolvent Series (Eqs. (2.23), (2.25))
-/

/-- The paper's eq. (2.23) with `+ R([X, RY] + [RX, Y])` instead of
`- R([X, RY] + [RX, Y])`. -/
def paperMCYBE {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
    (cSq : 𝕜) (R : Module.End 𝕜 𝔤) : Prop :=
  ∀ x y : 𝔤, ⁅R x, R y⁆ + R (⁅x, R y⁆ + ⁅R x, y⁆) + cSq • ⁅x, y⁆ = 0

theorem paperMCYBE_def {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
    (cSq : 𝕜) (R : Module.End 𝕜 𝔤) :
    paperMCYBE cSq R =
      (∀ x y : 𝔤, ⁅R x, R y⁆ + R (⁅x, R y⁆ + ⁅R x, y⁆) + cSq • ⁅x, y⁆ = 0) := by rfl

@[simp] theorem paperMCYBE_iff {𝕜 𝔤 : Type*} [CommRing 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
    (cSq : 𝕜) (R : Module.End 𝕜 𝔤) :
    paperMCYBE cSq R ↔
      ∀ x y : 𝔤, ⁅R x, R y⁆ + R (⁅x, R y⁆ + ⁅R x, y⁆) + cSq • ⁅x, y⁆ = 0 := by rfl

/-- **Counterexample to eq. (2.23)**: on $\mathfrak{sl}_2(\mathbb{C})$, the Cartan-Weyl
Drinfeld-Jimbo operator `drinfeldJimboSl2 1` ($c = 1$, skew-adjoint wrt the trace form) fails
`paperMCYBE 1` on $(E_+, H)$, whereas it satisfies the repaired `LinearMap.IsMYBE` (`- R(...)`). -/
theorem drinfeldJimboSl2_fails_paperMCYBE :
    let EPlus := LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) (1 : ℂ)
    let H := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)
    let R := drinfeldJimboSl2 (1 : ℂ)
    ¬ paperMCYBE (1 ^ 2 : ℂ) R ∧
      ⁅R EPlus, R H⁆ + R (⁅EPlus, R H⁆ + ⁅R EPlus, H⁆) + (1 ^ 2 : ℂ) • ⁅EPlus, H⁆ =
        (-4 : ℂ) • EPlus ∧
      (-4 : ℂ) • EPlus ≠ 0 ∧
      LinearMap.IsMYBE (LieAlgebra.lieBracket ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
        (1 ^ 2) R := by
  intro EPlus H R
  have hcw := drinfeldJimboSl2_cartanWeyl_basis (𝕜 := ℂ) 1
  have hRE : R EPlus = (1 : ℂ) • EPlus := by simpa [EPlus, R] using hcw.1
  have hRH : R H = 0 := by simpa [H, R] using hcw.2.2
  have hEH : ⁅EPlus, H⁆ = (-2 : ℂ) • EPlus := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [EPlus, H, Ring.lie_def, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hval : ⁅R EPlus, R H⁆ + R (⁅EPlus, R H⁆ + ⁅R EPlus, H⁆) + (1 ^ 2 : ℂ) • ⁅EPlus, H⁆ =
      (-4 : ℂ) • EPlus := by
    rw [hRE, hRH, lie_zero, zero_add, one_smul, lie_zero, zero_add, one_pow, one_smul,
      hEH, map_smul, hRE]
    module
  have hne : (-4 : ℂ) • EPlus ≠ 0 := fun h ↦ by
    have h01 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ M.1 0 1) h
    simp [EPlus, LieAlgebra.SpecialLinear.val_single] at h01
  refine ⟨fun h ↦ hne (hval.symm.trans (h EPlus H)), hval, hne, drinfeldJimboSl2_isMYBE 1⟩

/-- **Counterexample to the intermediate series in eq. (2.25)**: at $k = 0$ the paper's series
$\sum_{k=0}^\infty \eta^{2k} R^2 + \sum_{k=0}^\infty (-1)^k \eta^{2k+1} R$ omits the identity
$1$, so on $\mathfrak{sl}_2(\mathbb{C})$ with the non-split Drinfeld-Jimbo operator
$R = \mathrm{drinfeldJimboSl2}(i)$ ($R^3 = -R$), the $\eta = 0$ value $R^2$ annihilates the Cartan
element $H \neq 0$, whereas `nonSplitResolvent 0 R = 1` and `mul_nonSplitResolvent` gives the
exact two-sided inverse of $1 - \eta R$ for all $1 + \eta^2 \neq 0$. -/
theorem nonSplitSeries_at_zero_vs_resolvent :
    let H := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ)
    let R := drinfeldJimboSl2 Complex.I
    (R ^ 2) H = 0 ∧ H ≠ 0 ∧ R ^ 3 = -R ∧
      (∀ η : ℂ, 1 + η ^ 2 ≠ 0 →
        (1 - η • R) * nonSplitResolvent η R = 1 ∧
        nonSplitResolvent η R * (1 - η • R) = 1) := by
  intro H R
  have hR2H : (R ^ 2) H = 0 := by
    rw [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply,
      (drinfeldJimboSl2_cartanWeyl_basis Complex.I).2.2, map_zero]
  have hHne : H ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ ↦ M.1 0 0) h
    simp [H, LieAlgebra.SpecialLinear.val_singleSubSingle] at h00
  have hR3 : R ^ 3 = -R := drinfeldJimboSl2_cube_of_sq_eq_neg_one Complex.I_sq
  exact ⟨hR2H, hHne, hR3, fun η hη ↦ mul_nonSplitResolvent hη hR3⟩

/-! ### 2. Sausage Model Toda Coordinate Shift Sign (Eq. (2.43)) -/

/-- **Counterexample to eq. (2.43)**: using the paper's shift $\phi \mapsto \phi + \frac{i}{2}
\log\sinh^2 y$ (Jacobian `Jplus`) at the UV fixed point $\kappa = 1$ on $X = (1, 0)$ gives a
nonzero off-diagonal metric entry `(Jplusᵀ * GT * Jplus) 0 1 = 2i \coth(1) \neq 0`, whereas the
repaired shift $\phi \mapsto \phi - \frac{i}{2}\log\sinh^2 y$ (`Jminus`) matches `sausageTodaMetric`
for all $\kappa \neq 0$ and $X_0 \neq 0$. -/
theorem sausageToda_paper_sign_vs_repaired :
    let X : Fin 2 → ℝ := ![1, 0]
    let cθ : ℂ := Complex.I / Real.sinh 1
    let sθ : ℂ := (Real.cosh 1 : ℂ) / (Real.sinh 1 : ℂ)
    let GT (κ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
      !![κ, Complex.I * κ * (sθ / cθ);
        Complex.I * κ * (sθ / cθ), (1 - κ ^ 2 * sθ ^ 2) / (κ * cθ ^ 2)]
    let Jplus : Matrix (Fin 2) (Fin 2) ℂ :=
      !![-1 / (cθ * (Real.sinh 1 : ℂ) ^ 2), 0; Complex.I * sθ, 1]
    let Jminus : Matrix (Fin 2) (Fin 2) ℂ :=
      !![-1 / (cθ * (Real.sinh 1 : ℂ) ^ 2), 0; -Complex.I * sθ, 1]
    (Jplusᵀ * GT 1 * Jplus) 0 1 ≠ sausageTodaMetric 1 X 0 1 ∧
      (∀ κ : ℂ, κ ≠ 0 → Jminusᵀ * GT κ * Jminus = sausageTodaMetric κ X) := by
  intro X cθ sθ GT Jplus Jminus
  have hX0 : X 0 = 1 := rfl
  have hXne : X 0 ≠ 0 := by rw [hX0]; exact one_ne_zero
  have hcθ : cθ ^ 2 = -1 / (Real.sinh (X 0) : ℂ) ^ 2 := by
    dsimp only [cθ]; rw [hX0, div_pow, Complex.I_sq]
  have hgood := fun κ (hκ : κ ≠ 0) ↦ sausageToda_pullback_eq hκ hXne hcθ
  refine ⟨?_, fun κ hκ ↦ ?_⟩
  · simpa [sθ, GT, Jplus, hX0] using (hgood 1 one_ne_zero).2.2 rfl
  · simpa [sθ, GT, Jminus, hX0] using (hgood κ hκ).2.1

/-! ### 3. Sphere $B$-Field Logarithmic Derivative Prefactor (Eq. (2.54)) -/

/-- **Counterexample to the middle expression in eq. (2.54)**: for $N = 2$, $\kappa = 1/2$,
$\theta = (\pi/4, \pi/4)$, $k = 0$, multiplying $\partial_{\theta_k}\log S_k$ by
$-i\kappa^2 / 2$ differs from $b_k(\boldsymbol{\theta})$ (`sphereB 2 (1/2) θ 0`), whereas the
repaired prefactor $-i / 2$ gives equality for all $N, \kappa \neq 0, \boldsymbol{\theta}$. -/
theorem sphereB_paper_logDeriv_fails :
    let θ : Fin 2 → ℝ := fun _ ↦ Real.pi / 4;
    let κ : ℝ := 1 / 2;
    -(Complex.I * (κ : ℂ) ^ 2 / 2) *
        Complex.ofReal (deriv (fun s : ℝ ↦ Real.log (sphereS 2 κ (Function.update θ 0 s) 0))
          (θ 0)) ≠
      sphereB 2 κ θ 0 ∧
      -(Complex.I / 2) *
          Complex.ofReal (deriv (fun s : ℝ ↦ Real.log (sphereS 2 κ (Function.update θ 0 s) 0))
            (θ 0)) =
        sphereB 2 κ θ 0 := by
  intro θ κ
  have hκ : κ ≠ 0 := by norm_num [κ]
  have hsin : ∀ j : Fin 2, j < 0 → Real.sin (θ j) ≠ 0 := fun j hj ↦
    False.elim (Nat.not_lt_zero j.1 hj)
  have hden : 1 - κ ^ 2 * sinProdSq 2 θ 0 ^ 2 * Real.sin (θ 0) ^ 2 ≠ 0 := by
    have hp := one_sub_sphereDenom_pos (N := 2) (by norm_num [κ] : |κ| < 1) θ 0
    exact hp.ne'
  have hrep := sphereB_eq_neg_half_I_mul_deriv_log_sphereS hκ hsin hden
  refine ⟨fun h ↦ ?_, hrep⟩
  set L : ℂ := Complex.ofReal
    (deriv (fun s : ℝ ↦ Real.log (sphereS 2 κ (Function.update θ 0 s) 0)) (θ 0))
  have hb_ne : sphereB 2 κ θ 0 ≠ 0 := by
    have hP0 : sinProdSq 2 θ 0 = 1 := by
      rw [sinProdSq_apply]
      have hem : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext j; fin_cases j <;> simp
      rw [hem, Finset.prod_empty]
    have hsin2 : Real.sin (2 * θ 0) = 1 := by
      have : 2 * θ 0 = Real.pi / 2 := by dsimp [θ]; ring
      rw [this, Real.sin_pi_div_two]
    rw [sphereB_apply, hP0, one_pow, one_mul, hsin2, one_mul, sphereF_apply]
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (by norm_num [κ] : (κ : ℂ) ≠ 0))) two_ne_zero)) ?_
    rw [Complex.ofReal_ne_zero]
    exact inv_ne_zero (by simpa [hP0] using hden)
  have hmul : (κ : ℂ) ^ 2 * sphereB 2 κ θ 0 = sphereB 2 κ θ 0 := by
    calc (κ : ℂ) ^ 2 * sphereB 2 κ θ 0
        = (κ : ℂ) ^ 2 * (-(Complex.I / 2) * L) := by rw [← hrep]
      _ = -(Complex.I * (κ : ℂ) ^ 2 / 2) * L := by ring
      _ = sphereB 2 κ θ 0 := h
  have h1 : (κ : ℂ) ^ 2 = 1 := by
    have hmul' : (κ : ℂ) ^ 2 * sphereB 2 κ θ 0 = 1 * sphereB 2 κ θ 0 := by simpa using hmul
    exact mul_right_cancel₀ hb_ne hmul'
  have h1' : κ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
  norm_num [κ] at h1'

/-! ### 4. Yang–Baxter Even and Odd Sphere $V, \omega$, Sign, and RG Rate (Eqs. (2.55)–(2.60)) -/

private theorem kappaRG_pos_lt_one_neg_one {C : ℝ} (hC : 0 < C) :
    0 < kappaRG C 1 (-1) ∧ kappaRG C 1 (-1) < 1 := by
  rw [kappaRG_apply, mul_one, mul_neg_one, Real.tanh_neg, neg_neg]
  refine ⟨?_, Real.tanh_lt_one C⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hC) (Real.cosh_pos C)

private theorem pi_div_four_trig :
    Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 ∧
      Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 ∧
      Real.cot (Real.pi / 4) = 1 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]; exact div_ne_zero hsq (by norm_num)
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]; exact div_ne_zero hsq (by norm_num)
  have hs2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (div_ne_zero hsq (by norm_num))
  exact ⟨hs, hc, hs2, hc2, hcot⟩

private theorem deriv_ofReal_kappa_cosSq_div_ne_zero {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    deriv (fun s : ℝ ↦
      ((κ * Real.cos s ^ 2 / (1 - κ ^ 2 * Real.sin s ^ 2) : ℝ) : ℂ)) (Real.pi / 4) ≠ 0 := by
  have hden : 1 - κ ^ 2 * Real.sin (Real.pi / 4) ^ 2 ≠ 0 := by
    have hκ2 : κ ^ 2 < 1 := by nlinarith
    nlinarith [Real.sin_sq_le_one (Real.pi / 4), sq_nonneg (Real.sin (Real.pi / 4))]
  have hs0 : HasDerivAt (fun s : ℝ ↦ κ * Real.cos s ^ 2)
      (-2 * κ * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) (Real.pi / 4) := by
    convert ((Real.hasDerivAt_cos (Real.pi / 4)).pow 2).const_mul κ using 1; ring
  have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - κ ^ 2 * Real.sin s ^ 2)
      (-(2 * κ ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4))) (Real.pi / 4) := by
    convert (((Real.hasDerivAt_sin (Real.pi / 4)).pow 2).const_mul (κ ^ 2)).const_sub 1 using 1
    ring
  have hq : HasDerivAt (fun s : ℝ ↦ κ * Real.cos s ^ 2 / (1 - κ ^ 2 * Real.sin s ^ 2))
      (-2 * κ * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) * (1 - κ ^ 2) /
        (1 - κ ^ 2 * Real.sin (Real.pi / 4) ^ 2) ^ 2) (Real.pi / 4) :=
    (hs0.fun_div hd0 hden).congr_deriv (by
      congr 1
      rw [show (-2 * κ * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) *
            (1 - κ ^ 2 * Real.sin (Real.pi / 4) ^ 2) -
          κ * Real.cos (Real.pi / 4) ^ 2 *
            (-(2 * κ ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)))) =
          -2 * κ * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) *
            (1 - κ ^ 2 * (Real.sin (Real.pi / 4) ^ 2 + Real.cos (Real.pi / 4) ^ 2)) by ring,
        Real.sin_sq_add_cos_sq, mul_one])
  rw [hq.ofReal_comp.deriv, Complex.ofReal_ne_zero]
  have htrig := pi_div_four_trig
  have h1k : 1 - κ ^ 2 ≠ 0 := by nlinarith
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0.ne')
    htrig.1) htrig.2.1) h1k) (pow_ne_zero 2 hden)

private theorem sphereF_two_one_lt_zero {κ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) :
    sphereF 2 κ (fun _ ↦ Real.pi / 4) 1 < sphereF 2 κ (fun _ ↦ Real.pi / 4) 0 := by
  have hsin2 := pi_div_four_trig.2.2.1
  have hP0 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 0 = 1 := by simp [sinProdSq_apply]
  have hP1 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 1 = 1 / 2 := by
    rw [sinProdSq_apply]
    have hs : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
      ext j; fin_cases j <;> simp
    rw [hs, Finset.prod_singleton]; exact hsin2
  rw [sphereF_apply, sphereF_apply, hP0, hP1, hsin2]
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos h0
  have hκ2_lt : κ ^ 2 < 1 := by nlinarith
  have hpos0 : 0 < 1 - κ ^ 2 * 1 ^ 2 * (1 / 2) := by nlinarith
  have hlt : 1 - κ ^ 2 * 1 ^ 2 * (1 / 2) < 1 - κ ^ 2 * (1 / 2) ^ 2 * (1 / 2) := by nlinarith
  exact inv_strictAnti₀ hpos0 hlt

private theorem ybEven_one_omega_coordDeriv_ne :
    let x : Fin 2 → ℝ := fun _ ↦ Real.pi / 4
    coordDeriv 0 (fun y ↦ ybEvenOmega 1 (-1) y 1) x ≠ 0 := by
  intro x
  set κ : ℝ := kappaRG 1 1 (-1)
  have hκ := kappaRG_pos_lt_one_neg_one one_pos
  have h1 : (1 : Fin 2).1 = 1 := rfl
  have hdiv0 : (1 : ℕ) / 2 = 0 := rfl
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  have h02 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have hκeq : kappaRG (2 - 1 : ℝ) 1 (-1) = κ := by
    dsimp only [κ]; rw [show (2 - 1 : ℝ) = 1 by norm_num]
  have hfun : (fun s : ℝ ↦ ybEvenOmega 1 (-1) (Function.update x 0 s) 1) =
      fun s : ℝ ↦ Complex.I * Complex.ofReal
        (κ * Real.cos s ^ 2 / (1 - κ ^ 2 * Real.sin s ^ 2)) := by
    ext s
    have hem : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by ext j; simp
    simp only [ybEvenOmega_apply, h1, Nat.one_mod, ↓reduceIte, hdiv0, h0, sphereS_apply,
      sphereF_apply, sinProdSq_apply, hem, Finset.prod_empty, Fin.val_zero, mul_zero, h02,
      Function.update_self, one_pow, mul_one, Nat.cast_one, Nat.cast_zero, sub_self, zero_add,
      div_eq_mul_inv, hκeq]
    congr 2; ring
  rw [coordDeriv_apply, hfun, deriv_const_mul_field Complex.I]
  exact mul_ne_zero Complex.I_ne_zero (deriv_ofReal_kappa_cosSq_div_ne_zero hκ.1 hκ.2)

private theorem ybOdd_one_omega_coordDeriv_ne :
    let x : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    coordDeriv 0 (fun y ↦ ybOddOmega 1 (-1) y 1) x ≠ 0 := by
  intro x
  set κ : ℝ := kappaRG 2 1 (-1)
  have hκ := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 2)
  have h1 : (1 : Fin 3).1 = 1 := rfl
  have hdiv0 : (1 : ℕ) / 2 = 0 := rfl
  have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
  have h03 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hκeq : kappaRG 2 1 (-1) = κ := rfl
  have hfun : (fun s : ℝ ↦ ybOddOmega 1 (-1) (Function.update x 0 s) 1) =
      fun s : ℝ ↦ (2 * Complex.I) * Complex.ofReal
        (κ * Real.cos s ^ 2 / (1 - κ ^ 2 * Real.sin s ^ 2)) := by
    ext s
    have hem : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by ext j; simp
    simp only [ybOddOmega_apply, h1, show (1 : ℕ) < 2 * 1 by decide, Nat.one_mod, and_self,
      ↓reduceDIte, hdiv0, h0, sphereS_apply, sphereF_apply, sinProdSq_apply, hem,
      Finset.prod_empty, Fin.val_zero, h03, Function.update_self, one_pow, mul_one,
      Nat.cast_one, Nat.cast_zero, sub_self, div_eq_mul_inv, hκeq]
    push_cast; ring
  rw [coordDeriv_apply, hfun, deriv_const_mul_field (2 * Complex.I)]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (deriv_ofReal_kappa_cosSq_div_ne_zero hκ.1 hκ.2)

/-- The paper's `v2` eq. (2.55) formula for $V_{\mathbb{S}^{2N}}$:
$-2 \sum_{k=1}^N \cot(\theta_{N-k+1})((k-1)F_1(\boldsymbol{\theta}) -
\sum_{j=2}^k F_j(\boldsymbol{\theta}))\,d\theta_k$. -/
def paperYBEvenV (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) : ℂ :=
  let κ := kappaRG (2 * N - 1) 1 t
  let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
  if i.1 % 2 = 0 then
    let k : ℕ := i.1 / 2
    ((-2 * Real.cot (θ ⟨N - 1 - k, by omega⟩) *
      ((k : ℝ) * sphereF N κ θ ⟨0, by have := i.isLt; omega⟩ -
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
          sphereF N κ θ j) : ℝ) : ℂ)
  else 0

theorem paperYBEvenV_def (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) : paperYBEvenV N t x = fun i ↦
    let κ := kappaRG (2 * N - 1) 1 t
    let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
    if i.1 % 2 = 0 then
      let k : ℕ := i.1 / 2
      ((-2 * Real.cot (θ ⟨N - 1 - k, by omega⟩) *
        ((k : ℝ) * sphereF N κ θ ⟨0, by have := i.isLt; omega⟩ -
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
            sphereF N κ θ j) : ℝ) : ℂ)
    else 0 := by rfl

@[simp] theorem paperYBEvenV_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N) → ℝ) (i : Fin (2 * N)) :
    paperYBEvenV N t x i =
      let κ := kappaRG (2 * N - 1) 1 t
      let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
      if i.1 % 2 = 0 then
        let k : ℕ := i.1 / 2
        ((-2 * Real.cot (θ ⟨N - 1 - k, by omega⟩) *
          ((k : ℝ) * sphereF N κ θ ⟨0, by have := i.isLt; omega⟩ -
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
              sphereF N κ θ j) : ℝ) : ℂ)
      else 0 := by rfl

/-- The paper's `v2` eq. (2.56) formula for $V_{\mathbb{S}^{2N+1}}$:
$-\sum_{k=1}^N \cot(\theta_{N-k+1})((2k-1)F_1(\boldsymbol{\theta}) -
2\sum_{j=2}^k F_j(\boldsymbol{\theta}) - 1)\,d\theta_k$. -/
def paperYBOddV (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) (i : Fin (2 * N + 1)) : ℂ :=
  let κ := kappaRG (2 * N) 1 t
  let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
  if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
    let k : ℕ := i.1 / 2
    ((-(Real.cot (θ ⟨N - 1 - k, by omega⟩) *
      ((2 * (k : ℝ) + 1) * sphereF N κ θ ⟨0, by omega⟩ -
        2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
          sphereF N κ θ j - 1)) : ℝ) : ℂ)
  else 0

theorem paperYBOddV_def (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ) : paperYBOddV N t x = fun i ↦
    let κ := kappaRG (2 * N) 1 t
    let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
    if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
      let k : ℕ := i.1 / 2
      ((-(Real.cot (θ ⟨N - 1 - k, by omega⟩) *
        ((2 * (k : ℝ) + 1) * sphereF N κ θ ⟨0, by omega⟩ -
          2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
            sphereF N κ θ j - 1)) : ℝ) : ℂ)
    else 0 := by rfl

@[simp] theorem paperYBOddV_apply (N : ℕ) (t : ℝ) (x : Fin (2 * N + 1) → ℝ)
    (i : Fin (2 * N + 1)) : paperYBOddV N t x i =
      let κ := kappaRG (2 * N) 1 t
      let θ : Fin N → ℝ := fun r ↦ x ⟨2 * r.1, by omega⟩
      if _ : i.1 < 2 * N ∧ i.1 % 2 = 0 then
        let k : ℕ := i.1 / 2
        ((-(Real.cot (θ ⟨N - 1 - k, by omega⟩) *
          ((2 * (k : ℝ) + 1) * sphereF N κ θ ⟨0, by omega⟩ -
            2 * ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 0 < j.1 ∧ j.1 ≤ k),
              sphereF N κ θ j - 1)) : ℝ) : ℂ)
      else 0 := by rfl

private theorem paperYBEvenV_two_erratum :
    let x4 : Fin 4 → ℝ := fun _ ↦ Real.pi / 4
    paperYBEvenV 2 (-1) x4 0 = 0 ∧ ybEvenV 2 (-1) x4 0 ≠ 0 ∧
      ¬ SolvesGeneralizedRicciFlowAt (ybEvenMetric 2) (ybEvenBField 2) (paperYBEvenV 2)
          (ybEvenOmega 2) (-1) x4 := by
  intro x4
  have htrig := pi_div_four_trig
  have hκ3_eq : kappaRG (2 * (2 : ℕ) - 1) 1 (-1) = kappaRG 3 1 (-1) := by congr 2; norm_num
  have hκ := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 3)
  have hp0 : paperYBEvenV 2 (-1) x4 0 = 0 := by
    have hem : Finset.univ.filter (fun j : Fin 2 ↦ 0 < j.1 ∧ j.1 ≤ 0) = ∅ := by
      ext j; fin_cases j <;> simp
    simp only [paperYBEvenV_apply, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div, hem,
      Finset.sum_empty, Nat.cast_zero, zero_mul, sub_self, mul_zero, Complex.ofReal_zero]
  have hFlt := sphereF_two_one_lt_zero hκ.1 hκ.2
  have h02 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have hv0_ne : ybEvenV 2 (-1) x4 0 ≠ 0 := by
    have hfilt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
      ext j; fin_cases j <;> simp
    dsimp only [x4]
    simp only [ybEvenV_apply, Fin.val_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div, h02, hfilt,
      Finset.sum_singleton, hκ3_eq, htrig.2.2.2.2]
    intro h
    have hdiff : ((2 * (sphereF 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 1 -
        sphereF 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 0) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h
    linarith [Complex.ofReal_eq_zero.mp hdiff, hFlt]
  refine ⟨hp0, hv0_ne, fun hbad ↦ ?_⟩
  have hx4 : x4 ∈ ybEvenRegularSet 2 := by
    rw [mem_ybEvenRegularSet_iff]; intro k; exact ⟨htrig.1, htrig.2.1⟩
  have hgood := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    (ybEven_solvesGeneralizedRicciFlowOn (N := 2) (by omega)) (-1) (by norm_num) x4 hx4
  have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood |>.1 1 1
  have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.1 1 1
  have hcov_eq : covDerivCovector (ybEvenMetric 2) (paperYBEvenV 2) (-1) x4 1 1 =
      covDerivCovector (ybEvenMetric 2) (ybEvenV 2) (-1) x4 1 1 := by
    have hsub : 2 * (covDerivCovector (ybEvenMetric 2) (paperYBEvenV 2) (-1) x4 1 1 -
        covDerivCovector (ybEvenMetric 2) (ybEvenV 2) (-1) x4 1 1) = 0 := by
      linear_combination hg - hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left two_ne_zero)
  let d4 : ℝ → (Fin 4 → ℝ) → Fin 4 → ℂ := fun t y i ↦
    let κ := kappaRG (2 * (2 : ℕ) - 1) 1 t
    let θ : Fin 2 → ℝ := fun r ↦ y ⟨2 * r.1, by omega⟩
    if i.1 % 2 = 0 then (sphereS 2 κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
    else ((sphereS 2 κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
  have hd_eq : ybEvenMetric 2 = fun t y ↦ Matrix.diagonal (d4 t y) := by
    ext t y i j; simp [ybEvenMetric_apply, d4, Matrix.diagonal_apply]
  have hd_ne : ∀ i : Fin 4, d4 (-1) x4 i ≠ 0 := fun i ↦ by
    have hκabs : |kappaRG 3 1 (-1)| < 1 := abs_lt.mpr ⟨by linarith [hκ.1], hκ.2⟩
    have hF0 : 0 < sphereF 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 0 := sphereF_pos hκabs _ 0
    have hF1 : 0 < sphereF 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 1 := sphereF_pos hκabs _ 1
    have hP0 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 0 = 1 := by simp [sinProdSq_apply]
    have hP1 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 1 = 1 / 2 := by
      rw [sinProdSq_apply]
      have hs : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext j; fin_cases j <;> simp
      rw [hs, Finset.prod_singleton]; exact htrig.2.2.1
    have hS0 : 0 < sphereS 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 0 := by
      rw [sphereS_apply, hP0, mul_one]; exact mul_pos hκ.1 hF0
    have hS1 : 0 < sphereS 2 (kappaRG 3 1 (-1)) (fun _ ↦ Real.pi / 4) 1 := by
      rw [sphereS_apply, hP1]; exact mul_pos (mul_pos hκ.1 (by norm_num)) hF1
    have hcos_ne : Real.cos (Real.pi / 4) ^ 2 ≠ 0 := by rw [htrig.2.2.2.1]; norm_num
    fin_cases i
    · dsimp only [d4]; rw [hκ3_eq]; simp only [Nat.zero_mod, ↓reduceIte,
        Nat.zero_div, Complex.ofReal_ne_zero]; exact hS0.ne'
    · dsimp only [d4]; rw [hκ3_eq]; simp only [Nat.one_mod, Nat.one_ne_zero,
        ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide, Complex.ofReal_ne_zero]
      exact mul_ne_zero hS0.ne' hcos_ne
    · dsimp only [d4]; rw [hκ3_eq]; simp only [Nat.mod_self, ↓reduceIte,
        show (2 : ℕ) / 2 = 1 by decide, Complex.ofReal_ne_zero]; exact hS1.ne'
    · dsimp only [d4]; rw [hκ3_eq]; simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte,
        show (3 : ℕ) / 2 = 1 by decide, Complex.ofReal_ne_zero]
      exact mul_ne_zero hS1.ne' hcos_ne
  have h04 : (⟨2 * 0, by omega⟩ : Fin 4) = 0 := rfl
  have hG211 : christoffel (fun t y ↦ Matrix.diagonal (d4 t y)) (-1) x4 2 1 1 = 0 := by
    rw [christoffel_diagonal_pair d4 hd_ne (by decide : (2 : Fin 4) ≠ 1)]
    have h0 : coordDeriv 2 (fun y ↦ d4 (-1) y 1) x4 = 0 :=
      coordDeriv_of_indep 2 _ x4 fun s ↦ by
        have hem : Finset.univ.filter (· < (⟨0, by omega⟩ : Fin 2)) = ∅ := by ext j; simp
        simp only [d4, Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte,
          show (1 : ℕ) / 2 = 0 by decide, sphereS_apply, sphereF_apply, sinProdSq_apply, hem,
          Finset.prod_empty, h04, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2)]
    rw [h0, neg_zero, zero_div]
  have hG011_ne : christoffel (fun t y ↦ Matrix.diagonal (d4 t y)) (-1) x4 0 1 1 ≠ 0 := by
    rw [christoffel_diagonal_pair d4 hd_ne (by decide : (0 : Fin 4) ≠ 1)]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero two_ne_zero (hd_ne 0))
    have hfun : (fun s : ℝ ↦ d4 (-1) (Function.update x4 0 s) 1) =
        fun s : ℝ ↦ ((kappaRG 3 1 (-1) * Real.cos s ^ 2 /
          (1 - kappaRG 3 1 (-1) ^ 2 * Real.sin s ^ 2) : ℝ) : ℂ) := by
      ext s
      have hem : Finset.univ.filter (· < (⟨0, by omega⟩ : Fin 2)) = ∅ := by ext j; simp
      simp only [d4, Fin.val_one, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte,
        show (1 : ℕ) / 2 = 0 by decide, sphereS_apply, sphereF_apply, sinProdSq_apply, hem,
        Finset.prod_empty, mul_one, one_pow, hκ3_eq, h04, Function.update_self, div_eq_mul_inv]
      congr 1; ring
    rw [coordDeriv_apply, hfun]
    exact deriv_ofReal_kappa_cosSq_div_ne_zero hκ.1 hκ.2
  rw [hd_eq, covDerivCovector_apply, covDerivCovector_apply, Fin.sum_univ_four,
    Fin.sum_univ_four] at hcov_eq
  have hdp1 : coordDeriv 1 (fun y ↦ paperYBEvenV 2 (-1) y 1) x4 = 0 :=
    coordDeriv_of_indep 1 _ x4 fun s ↦ by simp [paperYBEvenV_apply]
  have hdv1 : coordDeriv 1 (fun y ↦ ybEvenV 2 (-1) y 1) x4 = 0 :=
    coordDeriv_of_indep 1 _ x4 fun s ↦ by simp [ybEvenV_apply]
  have hp1 : paperYBEvenV 2 (-1) x4 1 = 0 := by simp [paperYBEvenV_apply]
  have hp3 : paperYBEvenV 2 (-1) x4 3 = 0 := by simp [paperYBEvenV_apply]
  have hv1 : ybEvenV 2 (-1) x4 1 = 0 := by simp [ybEvenV_apply]
  have hv3 : ybEvenV 2 (-1) x4 3 = 0 := by simp [ybEvenV_apply]
  rw [hdp1, hdv1, hp0, hp1, hp3, hv1, hv3, hG211] at hcov_eq
  simp only [mul_zero, zero_mul, add_zero, zero_sub, neg_zero] at hcov_eq
  exact hv0_ne ((mul_eq_zero.mp (neg_eq_zero.mp hcov_eq.symm)).resolve_left hG011_ne)

private theorem paperYBOddV_two_erratum :
    let x5 : Fin 5 → ℝ := fun _ ↦ Real.pi / 4
    paperYBOddV 2 (-1) x5 0 ≠ ybOddV 2 (-1) x5 0 ∧
      ¬ SolvesGeneralizedRicciFlowAt (ybOddMetric 2) (ybOddBField 2) (paperYBOddV 2)
          (ybOddOmega 2) (-1) x5 := by
  intro x5
  have htrig := pi_div_four_trig
  have hκ4_eq : kappaRG (2 * (2 : ℕ)) 1 (-1) = kappaRG 4 1 (-1) := by congr 2; norm_num
  have hκ := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 4)
  have hFlt := sphereF_two_one_lt_zero hκ.1 hκ.2
  have hθ5 : (fun r : Fin 2 ↦ x5 ⟨2 * r.1, by omega⟩) = fun _ ↦ Real.pi / 4 := rfl
  have h02 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have hne0 : paperYBOddV 2 (-1) x5 0 ≠ ybOddV 2 (-1) x5 0 := by
    have hem : Finset.univ.filter (fun j : Fin 2 ↦ 0 < j.1 ∧ j.1 ≤ 0) = ∅ := by
      ext j; fin_cases j <;> simp
    have hfilt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
      ext j; fin_cases j <;> simp
    dsimp only [x5]
    simp only [paperYBOddV_apply, ybOddV_apply, Fin.val_zero, Nat.zero_lt_succ, Nat.zero_mod,
      and_self, ↓reduceDIte, Nat.zero_div, h02, hem, hfilt, Finset.sum_empty,
      Finset.sum_singleton, hκ4_eq, htrig.2.2.2.2, Nat.cast_zero, mul_zero, zero_add, one_mul,
      sub_zero]
    intro h
    have hdiff : ((2 * (sphereF 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 1 -
        sphereF 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 0) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h.symm
    linarith [Complex.ofReal_eq_zero.mp hdiff, hFlt]
  refine ⟨hne0, fun hbad ↦ ?_⟩
  have hx5 : x5 ∈ ybOddRegularSet 2 := by
    rw [mem_ybOddRegularSet_iff]; intro k; exact ⟨htrig.1, htrig.2.1⟩
  have hgood := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    (ybOdd_solvesGeneralizedRicciFlowOn (N := 2) (by omega)) (-1) (by norm_num) x5 hx5
  have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood |>.1 1 1
  have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.1 1 1
  have hcov_eq : covDerivCovector (ybOddMetric 2) (paperYBOddV 2) (-1) x5 1 1 =
      covDerivCovector (ybOddMetric 2) (ybOddV 2) (-1) x5 1 1 := by
    have hsub : 2 * (covDerivCovector (ybOddMetric 2) (paperYBOddV 2) (-1) x5 1 1 -
        covDerivCovector (ybOddMetric 2) (ybOddV 2) (-1) x5 1 1) = 0 := by
      linear_combination hg - hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left two_ne_zero)
  let d5 : ℝ → (Fin 5 → ℝ) → Fin 5 → ℂ := fun t y i ↦
    let κ := kappaRG (2 * (2 : ℕ)) 1 t
    let θ : Fin 2 → ℝ := fun r ↦ y ⟨2 * r.1, by omega⟩
    if _ : i.1 < 4 then
      if i.1 % 2 = 0 then (sphereS 2 κ θ ⟨i.1 / 2, by omega⟩ : ℂ)
      else ((sphereS 2 κ θ ⟨i.1 / 2, by omega⟩ * Real.cos (θ ⟨i.1 / 2, by omega⟩) ^ 2 : ℝ) : ℂ)
    else (sphereS0 2 κ θ : ℂ)
  have hd_eq : ybOddMetric 2 = fun t y ↦ Matrix.diagonal (d5 t y) := by
    ext t y i j; simp [ybOddMetric_apply, d5, Matrix.diagonal_apply]
  have hd_ne : ∀ i : Fin 5, d5 (-1) x5 i ≠ 0 := fun i ↦ by
    have hκabs : |kappaRG 4 1 (-1)| < 1 := abs_lt.mpr ⟨by linarith [hκ.1], hκ.2⟩
    have hF0 : 0 < sphereF 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 0 := sphereF_pos hκabs _ 0
    have hF1 : 0 < sphereF 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 1 := sphereF_pos hκabs _ 1
    have hP0 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 0 = 1 := by simp [sinProdSq_apply]
    have hP1 : sinProdSq 2 (fun _ ↦ Real.pi / 4) 1 = 1 / 2 := by
      rw [sinProdSq_apply]
      have hs : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by ext j; fin_cases j <;> simp
      rw [hs, Finset.prod_singleton]; exact htrig.2.2.1
    have hS0 : 0 < sphereS 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 0 := by
      rw [sphereS_apply, hP0, mul_one]; exact mul_pos hκ.1 hF0
    have hS1 : 0 < sphereS 2 (kappaRG 4 1 (-1)) (fun _ ↦ Real.pi / 4) 1 := by
      rw [sphereS_apply, hP1]; exact mul_pos (mul_pos hκ.1 (by norm_num)) hF1
    have hcos_ne : Real.cos (Real.pi / 4) ^ 2 ≠ 0 := by rw [htrig.2.2.2.1]; norm_num
    fin_cases i
    · dsimp only [d5]; rw [hκ4_eq]; simp only [show (0 : ℕ) < 4 by decide,
        ↓reduceDIte, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Complex.ofReal_ne_zero]; exact hS0.ne'
    · dsimp only [d5]; rw [hκ4_eq]; simp only [show (1 : ℕ) < 4 by decide,
        ↓reduceDIte, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
        Complex.ofReal_ne_zero]
      exact mul_ne_zero hS0.ne' hcos_ne
    · dsimp only [d5]; rw [hκ4_eq]; simp only [show (2 : ℕ) < 4 by decide,
        ↓reduceDIte, Nat.mod_self, ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide,
        Complex.ofReal_ne_zero]; exact hS1.ne'
    · dsimp only [d5]; rw [hκ4_eq]; simp only [show (3 : ℕ) < 4 by decide, ↓reduceDIte,
        show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, show (3 : ℕ) / 2 = 1 by decide,
        Complex.ofReal_ne_zero]
      exact mul_ne_zero hS1.ne' hcos_ne
    · dsimp only [d5]; rw [hκ4_eq]; simp only [show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte,
        sphereS0_apply, Fin.prod_univ_two, Complex.ofReal_ne_zero]
      change kappaRG 4 1 (-1) * (Real.sin (Real.pi / 4) ^ 2 * Real.sin (Real.pi / 4) ^ 2) ≠ 0
      rw [htrig.2.2.1]; exact mul_ne_zero hκ.1.ne' (by norm_num)
  have h05 : (⟨2 * 0, by omega⟩ : Fin 5) = 0 := rfl
  have hG211 : christoffel (fun t y ↦ Matrix.diagonal (d5 t y)) (-1) x5 2 1 1 = 0 := by
    rw [christoffel_diagonal_pair d5 hd_ne (by decide : (2 : Fin 5) ≠ 1)]
    have h0 : coordDeriv 2 (fun y ↦ d5 (-1) y 1) x5 = 0 :=
      coordDeriv_of_indep 2 _ x5 fun s ↦ by
        have hem : Finset.univ.filter (· < (⟨0, by omega⟩ : Fin 2)) = ∅ := by ext j; simp
        simp only [d5, Fin.val_one, show (1 : ℕ) < 4 by decide, ↓reduceDIte, Nat.one_mod,
          Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide, sphereS_apply,
          sphereF_apply, sinProdSq_apply, hem, Finset.prod_empty, h05,
          Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2)]
    rw [h0, neg_zero, zero_div]
  have hG011_ne : christoffel (fun t y ↦ Matrix.diagonal (d5 t y)) (-1) x5 0 1 1 ≠ 0 := by
    rw [christoffel_diagonal_pair d5 hd_ne (by decide : (0 : Fin 5) ≠ 1)]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero two_ne_zero (hd_ne 0))
    have hfun : (fun s : ℝ ↦ d5 (-1) (Function.update x5 0 s) 1) =
        fun s : ℝ ↦ ((kappaRG 4 1 (-1) * Real.cos s ^ 2 /
          (1 - kappaRG 4 1 (-1) ^ 2 * Real.sin s ^ 2) : ℝ) : ℂ) := by
      ext s
      have hem : Finset.univ.filter (· < (⟨0, by omega⟩ : Fin 2)) = ∅ := by ext j; simp
      simp only [d5, Fin.val_one, show (1 : ℕ) < 4 by decide, ↓reduceDIte, Nat.one_mod,
        Nat.one_ne_zero, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide, sphereS_apply, sphereF_apply,
        sinProdSq_apply, hem, Finset.prod_empty, mul_one, one_pow, hκ4_eq, h05,
        Function.update_self, div_eq_mul_inv]
      congr 1; ring
    rw [coordDeriv_apply, hfun]
    exact deriv_ofReal_kappa_cosSq_div_ne_zero hκ.1 hκ.2
  rw [hd_eq, covDerivCovector_apply, covDerivCovector_apply, Fin.sum_univ_five,
    Fin.sum_univ_five] at hcov_eq
  have hdp1 : coordDeriv 1 (fun y ↦ paperYBOddV 2 (-1) y 1) x5 = 0 :=
    coordDeriv_of_indep 1 _ x5 fun s ↦ by simp [paperYBOddV_apply]
  have hdv1 : coordDeriv 1 (fun y ↦ ybOddV 2 (-1) y 1) x5 = 0 :=
    coordDeriv_of_indep 1 _ x5 fun s ↦ by simp [ybOddV_apply]
  have hp1 : paperYBOddV 2 (-1) x5 1 = 0 := by simp [paperYBOddV_apply]
  have hp3 : paperYBOddV 2 (-1) x5 3 = 0 := by simp [paperYBOddV_apply]
  have hp4 : paperYBOddV 2 (-1) x5 4 = 0 := by simp [paperYBOddV_apply]
  have hv1 : ybOddV 2 (-1) x5 1 = 0 := by simp [ybOddV_apply]
  have hv3 : ybOddV 2 (-1) x5 3 = 0 := by simp [ybOddV_apply]
  have hv4 : ybOddV 2 (-1) x5 4 = 0 := by simp [ybOddV_apply]
  rw [hdp1, hdv1, hp1, hp3, hp4, hv1, hv3, hv4, hG211] at hcov_eq
  have hmul : christoffel (fun t y ↦ Matrix.diagonal (d5 t y)) (-1) x5 0 1 1 *
      (paperYBOddV 2 (-1) x5 0 - ybOddV 2 (-1) x5 0) = 0 := by
    linear_combination -hcov_eq
  exact hne0 (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hG011_ne))

/-- **Counterexamples to `v2` eqs. (2.55)–(2.58)**:
In `arXiv:2505.22589v2`, eqs. (2.55)–(2.58) separated $V_{\mathbb{S}^{2N}}$ vs.
$V_{\mathbb{S}^{2N+1}}$ and $\omega_{\mathbb{S}^{2N}}$ vs. $\omega_{\mathbb{S}^{2N+1}}$ (fixing
the $N = 1$ discrepancy and the $(2N-2k+1)$ vs. $(2N-2k+2)$ coefficients in $\omega$), but:
1. For $N \ge 2$ (witnessed at $N = 2$), `paperYBEvenV` (eq. (2.55)) and `paperYBOddV` (eq. (2.56))
   are misindexed (putting $\cot\theta_{N-k+1}$ and $F_1$ on $d\theta_k$), disagree with the true
   `ybEvenV 2` / `ybOddV 2` at `i = 0`, and fail `SolvesGeneralizedRicciFlowAt`.
2. Negating `omega` (using $-i\kappa$ as written in eqs. (2.57)–(2.58), which also print upper
   summation limit $n$ instead of $N$, rather than $+i\kappa$) violates generalized Ricci flow on
   both $\mathbb{S}^2$ and $\mathbb{S}^3$. -/
theorem yb_even_odd_V_and_omega_errata :
    let x2 : Fin 2 → ℝ := fun _ ↦ Real.pi / 4
    let x3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    let x4 : Fin 4 → ℝ := fun _ ↦ Real.pi / 4
    let x5 : Fin 5 → ℝ := fun _ ↦ Real.pi / 4
    (paperYBEvenV 2 (-1) x4 0 = 0 ∧ ybEvenV 2 (-1) x4 0 ≠ 0 ∧
      ¬ SolvesGeneralizedRicciFlowAt (ybEvenMetric 2) (ybEvenBField 2) (paperYBEvenV 2)
          (ybEvenOmega 2) (-1) x4) ∧
    (paperYBOddV 2 (-1) x5 0 ≠ ybOddV 2 (-1) x5 0 ∧
      ¬ SolvesGeneralizedRicciFlowAt (ybOddMetric 2) (ybOddBField 2) (paperYBOddV 2)
          (ybOddOmega 2) (-1) x5) ∧
    ¬ SolvesGeneralizedRicciFlowAt (ybEvenMetric 1) (ybEvenBField 1) (ybEvenV 1)
        (-ybEvenOmega 1) (-1) x2 ∧
    ¬ SolvesGeneralizedRicciFlowAt (ybOddMetric 1) (ybOddBField 1) (ybOddV 1)
        (-ybOddOmega 1) (-1) x3 := by
  intro x2 x3 x4 x5
  have htrig := pi_div_four_trig
  have hx2 : x2 ∈ ybEvenRegularSet 1 := by
    rw [mem_ybEvenRegularSet_iff]; intro k; exact ⟨htrig.1, htrig.2.1⟩
  have hx3 : x3 ∈ ybOddRegularSet 1 := by
    rw [mem_ybOddRegularSet_iff]; intro k; exact ⟨htrig.1, htrig.2.1⟩
  have hgood2 := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    (ybEven_solvesGeneralizedRicciFlowOn (N := 1) le_rfl) (-1) (by norm_num) x2 hx2
  have hgood3 := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    (ybOdd_solvesGeneralizedRicciFlowOn (N := 1) le_rfl) (-1) (by norm_num) x3 hx3
  refine ⟨paperYBEvenV_two_erratum, paperYBOddV_two_erratum, fun hbad ↦ ?_, fun hbad ↦ ?_⟩
  · have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood2 |>.2 0 1
    have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.2 0 1
    have hsym : ∀ᶠ y in 𝓝 x2, (ybEvenMetric 1 (-1) y).IsSymm := Filter.Eventually.of_forall
      fun y ↦ by rw [ybEvenMetric_def]; exact Matrix.isSymm_diagonal _
    have hsub_pos := covDerivCovector_sub_symm (ybEvenOmega 1) hsym 0 1
    have hsub_neg := covDerivCovector_sub_symm (-ybEvenOmega 1) hsym 0 1
    have hω0 : coordDeriv 1 (fun y ↦ ybEvenOmega 1 (-1) y 0) x2 = 0 :=
      coordDeriv_of_indep 1 _ x2 fun s ↦ by simp [ybEvenOmega_apply]
    have hωneg0 : coordDeriv 1 (fun y ↦ (-ybEvenOmega 1) (-1) y 0) x2 = 0 :=
      coordDeriv_of_indep 1 _ x2 fun s ↦ by simp [ybEvenOmega_apply]
    have hωneg1 : coordDeriv 0 (fun y ↦ (-ybEvenOmega 1) (-1) y 1) x2 =
        -coordDeriv 0 (fun y ↦ ybEvenOmega 1 (-1) y 1) x2 := by
      simp only [Pi.neg_apply, coordDeriv_apply]
      change deriv (fun s ↦ -(ybEvenOmega 1 (-1) (Function.update x2 0 s) 1)) (x2 0) = _
      exact deriv.neg
    have hzero : 2 * coordDeriv 0 (fun y ↦ ybEvenOmega 1 (-1) y 1) x2 = 0 := by
      linear_combination hb - hg - hsub_pos + hsub_neg + hω0 - hωneg0 + hωneg1
    exact ybEven_one_omega_coordDeriv_ne ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)
  · have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood3 |>.2 0 1
    have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.2 0 1
    have hsym : ∀ᶠ y in 𝓝 x3, (ybOddMetric 1 (-1) y).IsSymm := Filter.Eventually.of_forall
      fun y ↦ by rw [ybOddMetric_def]; exact Matrix.isSymm_diagonal _
    have hsub_pos := covDerivCovector_sub_symm (ybOddOmega 1) hsym 0 1
    have hsub_neg := covDerivCovector_sub_symm (-ybOddOmega 1) hsym 0 1
    have hω0 : coordDeriv 1 (fun y ↦ ybOddOmega 1 (-1) y 0) x3 = 0 :=
      coordDeriv_of_indep 1 _ x3 fun s ↦ by simp [ybOddOmega_apply]
    have hωneg0 : coordDeriv 1 (fun y ↦ (-ybOddOmega 1) (-1) y 0) x3 = 0 :=
      coordDeriv_of_indep 1 _ x3 fun s ↦ by simp [ybOddOmega_apply]
    have hωneg1 : coordDeriv 0 (fun y ↦ (-ybOddOmega 1) (-1) y 1) x3 =
        -coordDeriv 0 (fun y ↦ ybOddOmega 1 (-1) y 1) x3 := by
      simp only [Pi.neg_apply, coordDeriv_apply]
      change deriv (fun s ↦ -(ybOddOmega 1 (-1) (Function.update x3 0 s) 1)) (x3 0) = _
      exact deriv.neg
    have hzero : 2 * coordDeriv 0 (fun y ↦ ybOddOmega 1 (-1) y 1) x3 = 0 := by
      linear_combination hb - hg - hsub_pos + hsub_neg + hω0 - hωneg0 + hωneg1
    exact ybOdd_one_omega_coordDeriv_ne ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)

private theorem deriv_kappaRG_metric00_ne_zero {C t : ℝ} (hC : C ≠ 0) (ht : t ≠ 0) :
    let κ : ℝ → ℝ := fun s ↦ kappaRG C 1 s
    let x := Real.pi / 4
    deriv (fun s ↦ (sphereS 1 (κ s) (fun _ ↦ x) 0 : ℂ)) t ≠ 0 := by
  intro κ x
  have hP : sinProdSq 1 (fun _ ↦ x) 0 = 1 := by simp [sinProdSq_apply]
  have hκ1 : |κ t| < 1 := (sqrt_one_sub_kappaRG_sq C 1 t).1
  have hκ_ne : κ t ≠ 0 := by
    dsimp only [κ]
    rw [kappaRG_apply, mul_one, neg_ne_zero, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr (mul_ne_zero hC ht)) (Real.cosh_pos _).ne'
  have h1s : ∀ s : ℝ, 1 - κ s ^ 2 * Real.sin x ^ 2 ≠ 0 := fun s ↦ by
    simpa [hP, κ] using
      (one_sub_sphereDenom_pos (N := 1) (sqrt_one_sub_kappaRG_sq C 1 s).1 (fun _ ↦ x) 0).ne'
  have hdκ : HasDerivAt κ (C * (κ t ^ 2 - 1)) t := by
    dsimp only [κ]
    have hd := hasDerivAt_kappaRG C 1 t
    rw [mul_one] at hd
    exact hd
  have hden_d : HasDerivAt (fun s : ℝ ↦ 1 - κ s ^ 2 * Real.sin x ^ 2)
      (-(2 * κ t * (C * (κ t ^ 2 - 1)) * Real.sin x ^ 2)) t := by
    convert ((hdκ.pow 2).mul_const (Real.sin x ^ 2)).const_sub 1 using 1; ring
  have hs_d := (hdκ.fun_div hden_d (h1s t)).congr_deriv (show
      (C * (κ t ^ 2 - 1) * (1 - κ t ^ 2 * Real.sin x ^ 2) -
        κ t * (-(2 * κ t * (C * (κ t ^ 2 - 1)) * Real.sin x ^ 2))) /
        (1 - κ t ^ 2 * Real.sin x ^ 2) ^ 2 =
      C * (κ t ^ 2 - 1) * (1 + κ t ^ 2 * Real.sin x ^ 2) /
        (1 - κ t ^ 2 * Real.sin x ^ 2) ^ 2 by ring)
  have hfun : (fun s : ℝ ↦ (sphereS 1 (κ s) (fun _ ↦ x) 0 : ℂ)) =
      fun s : ℝ ↦ ((κ s / (1 - κ s ^ 2 * Real.sin x ^ 2) : ℝ) : ℂ) := by
    ext s; simp only [sphereS_apply, sphereF_apply, hP, one_pow, mul_one, div_eq_mul_inv]
  rw [hfun, hs_d.ofReal_comp.deriv, Complex.ofReal_ne_zero]
  have hk2_lt : κ t ^ 2 < 1 := by
    have ha := abs_lt.mp hκ1
    nlinarith
  have h1k : κ t ^ 2 - 1 ≠ 0 := by linarith
  have hpos : 1 + κ t ^ 2 * Real.sin x ^ 2 ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hC h1k) hpos) (pow_ne_zero 2 (h1s t))

/-- **Counterexamples to the RG rate `v2` eq. (2.60) $\kappa(t) = -\tanh((N-2)t)$**:
1. For $N = 2$ ($\mathbb{S}^4$), $(N - 2) = 0$ yields $\kappa(t) = 0$ identically.
2. On $\mathbb{S}^2$, replacing the true rate $2N - 1 = 1$ by any rate $r \neq 1$ (exemplified by
   $r = 2$) fails `SolvesGeneralizedRicciFlowAt` at $t = -1/2$. -/
theorem ybEven_paper_rate_fails :
    let x2 : Fin 2 → ℝ := fun _ ↦ Real.pi / 4
    (∀ t : ℝ, kappaRG ((2 : ℝ) - 2) 1 t = 0) ∧
      ¬ SolvesGeneralizedRicciFlowAt
        (fun s y ↦ ybEvenMetric 1 (2 * s) y) (fun s y ↦ ybEvenBField 1 (2 * s) y)
        (fun s y ↦ ybEvenV 1 (2 * s) y) (fun s y ↦ ybEvenOmega 1 (2 * s) y) (-1 / 2) x2 ∧
      (∀ N : ℕ, 1 ≤ N → SolvesGeneralizedRicciFlowOn {t : ℝ | t < 0} (ybEvenRegularSet N)
        (ybEvenMetric N) (ybEvenBField N) (ybEvenV N) (ybEvenOmega N)) := by
  intro x2
  refine ⟨fun t ↦ by simp [kappaRG_apply], fun hbad ↦ ?_,
    fun N hN ↦ ybEven_solvesGeneralizedRicciFlowOn hN⟩
  have hx2 : x2 ∈ ybEvenRegularSet 1 := by
    rw [mem_ybEvenRegularSet_iff]; intro k; fin_cases k
    change Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact ⟨div_ne_zero hsq (by norm_num), div_ne_zero hsq (by norm_num)⟩
  have hgood := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    (ybEven_solvesGeneralizedRicciFlowOn (N := 1) le_rfl) (-1) (by norm_num) x2 hx2
  have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood |>.1 0 0
  have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.1 0 0
  have htime : 2 * (-1 / 2 : ℝ) = -1 := by ring
  have hG : (fun y ↦ ybEvenMetric 1 (2 * (-1 / 2 : ℝ)) y) = ybEvenMetric 1 (-1) := by rw [htime]
  have hB : (fun y ↦ ybEvenBField 1 (2 * (-1 / 2 : ℝ)) y) = ybEvenBField 1 (-1) := by rw [htime]
  have hV : (fun y ↦ ybEvenV 1 (2 * (-1 / 2 : ℝ)) y) = ybEvenV 1 (-1) := by rw [htime]
  rw [ricciTensorCoord_time_congr hG, hSquared_time_congr hG hB,
    covDerivCovector_time_congr hG hV] at hb
  have hd_eq : deriv (fun s ↦ ybEvenMetric 1 (2 * s) x2 0 0) (-1 / 2) =
      2 * deriv (fun s ↦ ybEvenMetric 1 s x2 0 0) (-1) := by
    have hfun : (fun s : ℝ ↦ ybEvenMetric 1 s x2 0 0) =
        fun s ↦ (sphereS 1 (kappaRG 1 1 s) (fun _ ↦ Real.pi / 4) 0 : ℂ) := by
      ext s; simp only [ybEvenMetric_apply, ↓reduceIte, Fin.val_zero, Nat.zero_mod, Nat.cast_one]
      congr 2; norm_num
    have hdiff : DifferentiableAt ℝ (fun s ↦ ybEvenMetric 1 s x2 0 0) (-1) := by
      rw [hfun]
      have hκ : DifferentiableAt ℝ (kappaRG 1 1) (-1) :=
        (hasDerivAt_kappaRG 1 1 (-1)).differentiableAt
      have h1s : 1 - kappaRG 1 1 (-1) ^ 2 * sinProdSq 1 (fun _ ↦ Real.pi / 4) 0 ^ 2 *
          Real.sin (Real.pi / 4) ^ 2 ≠ 0 :=
        (one_sub_sphereDenom_pos (N := 1) (sqrt_one_sub_kappaRG_sq 1 1 (-1)).1 _ 0).ne'
      have hs_eq : (fun s : ℝ ↦ (sphereS 1 (kappaRG 1 1 s) (fun _ ↦ Real.pi / 4) 0 : ℂ)) =
          fun s : ℝ ↦ ((kappaRG 1 1 s / (1 - kappaRG 1 1 s ^ 2 *
            Real.sin (Real.pi / 4) ^ 2) : ℝ) : ℂ) := by
        ext s; simp [sphereS_apply, sphereF_apply, sinProdSq_apply, div_eq_mul_inv]
      rw [hs_eq]
      exact Complex.ofRealCLM.differentiableAt.comp (-1) (hκ.div ((differentiableAt_const 1).sub
        ((hκ.pow 2).mul_const _)) (by simpa [sinProdSq_apply] using h1s))
    rw [← htime] at hdiff
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 (-1 / 2) := by
      simpa using (hasDerivAt_id (-1 / 2 : ℝ)).const_mul 2
    have hcomp := hdiff.hasDerivAt.scomp (-1 / 2 : ℝ) h2
    rw [htime, Complex.real_smul] at hcomp
    have hd := hcomp.deriv
    push_cast at hd ⊢
    exact hd
  have hd_zero : deriv (fun s ↦ ybEvenMetric 1 s x2 0 0) (-1) = 0 := by
    linear_combination hg - hb - hd_eq
  have hfun : (fun s : ℝ ↦ ybEvenMetric 1 s x2 0 0) =
      fun s ↦ (sphereS 1 (kappaRG 1 1 s) (fun _ ↦ Real.pi / 4) 0 : ℂ) := by
    ext s; simp only [ybEvenMetric_apply, ↓reduceIte, Fin.val_zero, Nat.zero_mod, Nat.cast_one]
    congr 2; norm_num
  rw [hfun] at hd_zero
  exact deriv_kappaRG_metric00_ne_zero one_ne_zero (by norm_num) hd_zero

/-! ### 5. Bowtie Node Count and Right-Leaf Indexing (Eqs. (2.63)–(2.64)) -/

/-- **Verification of `v2` eq. (2.63) node count** (and noting the
lowercase $n$ right-leaf labels in eq. (2.64)): for every $N \ge 3$,
the $\mathrm{O}(2N)$ bowtie diagram has $2 + (2N - 4) + 2 = 2N$ fermionic roots indexed by
`Fin (2 * N)`, with right leaves `(2N - 2, 2N - 1)` (1-based `2N - 1, 2N`, not
`2N + 1, 2N + 2`) joined to the spine endpoint `2N - 3` (pairing `-b^2`) and paired with each
other by `1 + 2b^2`. For $N = 3$ ($\mathrm{O}(6)$), the $6$ roots already reproduce
$\hat{D}_3^{(2)}$ and $\hat{D}_3^{(1)} = \hat{A}_3$. -/
theorem bowtieGramEven_node_count_and_o6_indexing {N : ℕ} (hN : 3 ≤ N) {bSq : ℂ} (hb : bSq ≠ 0) :
    2 + (2 * N - 4) + 2 = 2 * N ∧
      Fintype.card (Fin (2 * N)) = 2 * N ∧
      (2 * (N - 1) = 2 * N - 2 ∧ 2 * (N - 1) + 1 = 2 * N - 1) ∧
      bowtieGramEven N bSq ⟨2 * N - 3, by omega⟩ ⟨2 * N - 2, by omega⟩ = -bSq ∧
      bowtieGramEven N bSq ⟨2 * N - 3, by omega⟩ ⟨2 * N - 1, by omega⟩ = -bSq ∧
      bowtieGramEven N bSq ⟨2 * N - 2, by omega⟩ ⟨2 * N - 1, by omega⟩ = 1 + 2 * bSq ∧
      dressedCartanMatrix (bowtieGramEven 3 bSq).toBilin' (evenRegimeIExp 2 bSq) =
        (affineCartanDTwisted 2).map (Int.castRingHom ℂ) ∧
      (2 : ℂ) • normalizedDressedGram bSq (bowtieGramEvenDual 3 bSq).toBilin'
          (evenDualExp 3 (by omega) bSq) =
        (TauCeti.AffineDynkinType.A 3).cartanMatrix.map (Int.castRingHom ℂ) := by
  refine ⟨by omega, Fintype.card_fin _, ⟨by omega, by omega⟩, ?_, ?_, ?_,
    o6RegimeI_cartan_eq_affineCartanDTwisted2 hb, o6Dual_normalizedGram_eq_affineDynkinA3 hb⟩
  · have hne : (⟨2 * N - 3, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * N - 2, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [bowtieGramEven_apply]
    simp only [hne, ↓reduceIte,
      show min (2 * N - 3) (2 * N - 2) = 2 * N - 3 by omega,
      show max (2 * N - 3) (2 * N - 2) = 2 * N - 2 by omega, bowtieGramEvenEntry_def]
    split_ifs <;> first | rfl | omega
  · have hne : (⟨2 * N - 3, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * N - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [bowtieGramEven_apply]
    simp only [hne, ↓reduceIte,
      show min (2 * N - 3) (2 * N - 1) = 2 * N - 3 by omega,
      show max (2 * N - 3) (2 * N - 1) = 2 * N - 1 by omega, bowtieGramEvenEntry_def]
    split_ifs <;> first | rfl | omega
  · have hne : (⟨2 * N - 2, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * N - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [bowtieGramEven_apply]
    simp only [hne, ↓reduceIte,
      show min (2 * N - 2) (2 * N - 1) = 2 * N - 2 by omega,
      show max (2 * N - 2) (2 * N - 1) = 2 * N - 1 by omega, bowtieGramEvenEntry_def]
    split_ifs <;> first | rfl | omega

/-! ### 6. First-Order $\mathrm{O}(4)$ Dual UV Dilaton Sign (Eq. (3.15)) -/

/-- **Pointwise counterexample to eq. (3.15)**: for $\rho = (0, 0, +i/2)$, the $(0, 0)$ component
of the linearized UV Ricci-dilaton equation for `o4DualPerturbH` at $x = 0$ evaluates to $-4 \neq
+4 = -1 \cdot H_{00}(0)$, whereas `o4Dual_uv_solution_iff` holds uniquely at $\alpha = 1$,
$\rho = (0, 0, -i/2)$. -/
theorem o4Dual_uv_paper_sign_pointwise_and_repaired :
    linearizedUVRicciDilaton o4DualPerturbH ![0, 0, Complex.I / 2] 0 0 0 ≠
      -(1 : ℂ) * o4DualPerturbH 0 0 0 ∧
    ((α : ℂ) → (ρ : Fin 3 → ℂ) →
      (∀ x mu nu, linearizedUVRicciDilaton o4DualPerturbH ρ x mu nu = -α * o4DualPerturbH x mu nu) ↔
        α = 1 ∧ ρ = ![0, 0, -Complex.I / 2]) := by
  refine ⟨fun h ↦ ?_, o4Dual_uv_solution_iff⟩
  have h1 := linearizedUVRicciDilaton_sum_exp
    (![-1, -1, -1, -1] : Fin 4 → ℂ)
    ![![1, 1, 0], ![-1, 1, 0], ![1, -1, 0], ![-1, -1, 0]]
    ![![1, 0, Complex.I], ![1, 0, -Complex.I], ![1, 0, Complex.I], ![1, 0, -Complex.I]]
    (fun r ↦ by fin_cases r <;> simp [Fin.sum_univ_three])
    ![0, 0, Complex.I / 2] 0 0 0
  rw [← o4DualPerturbH_def] at h1
  rw [h1, o4DualPerturbH_apply, expGravitonPerturb_apply] at h
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Pi.zero_apply, mul_zero, add_zero,
    Real.exp_zero, Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.isValue,
    Complex.ofReal_neg, Complex.ofReal_zero] at h
  have h8 : (-8 : ℂ) = 0 := by linear_combination h - 4 * Complex.I_sq
  norm_num at h8

/-! ### 7. $\mathrm{dual}\text{-}\mathbb{S}^{2N-1}$ $(V, \omega)$ Origin and Formula
(Eqs. (3.25), (3.41)–(3.44)) -/

/-- Index injection for restricting the even sphere $\mathrm{YB}\text{-}\mathbb{S}^{2(m+1)}$
($(\theta_1, \phi_1, \theta_2, \phi_2, \dots, \theta_{m+1}, \phi_{m+1})$) to
$\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ by dropping $\phi_1$ (`1`). -/
def restrictYBEvenToDualIdx (m : ℕ) (i : Fin (2 * m + 1)) : Fin (2 * (m + 1)) :=
  if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩

theorem restrictYBEvenToDualIdx_def (m : ℕ) : restrictYBEvenToDualIdx m = fun i ↦
    if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩ := by rfl

@[simp] theorem restrictYBEvenToDualIdx_apply (m : ℕ) (i : Fin (2 * m + 1)) :
    restrictYBEvenToDualIdx m i = if i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩ := by rfl

/-- Coordinate embedding for $\mathrm{YB}\text{-}\mathbb{S}^{2(m+1)} \to
\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$ setting $\phi_1 = c_1$. -/
def restrictYBEvenToDualMap (m : ℕ) (c₁ : ℝ) (y : Fin (2 * m + 1) → ℝ) :
    Fin (2 * (m + 1)) → ℝ :=
  fun i ↦ if i.1 = 0 then y ⟨0, by omega⟩
    else if i.1 = 1 then c₁
    else y ⟨i.1 - 1, by omega⟩

theorem restrictYBEvenToDualMap_def (m : ℕ) (c₁ : ℝ) : restrictYBEvenToDualMap m c₁ = fun y i ↦
    if i.1 = 0 then y ⟨0, by omega⟩
    else if i.1 = 1 then c₁
    else y ⟨i.1 - 1, by omega⟩ := by rfl

@[simp] theorem restrictYBEvenToDualMap_apply (m : ℕ) (c₁ : ℝ) (y : Fin (2 * m + 1) → ℝ)
    (i : Fin (2 * (m + 1))) : restrictYBEvenToDualMap m c₁ y i =
      if i.1 = 0 then y ⟨0, by omega⟩
      else if i.1 = 1 then c₁
      else y ⟨i.1 - 1, by omega⟩ := by rfl

/-- **Repaired restriction diagram $\mathrm{YB}\text{-}\mathbb{S}^{2(m+1)} \to
\mathrm{dual}\text{-}\mathbb{S}^{2m+1}$**: dropping $\phi_1$ from the **even** sphere
`ybEvenMetric`, `ybEvenBField`, `ybEvenV`, `ybEvenOmega` (at equal coupling $\kappa$) recovers all
four fields `(dualOddMetric m, dualOddBField m, dualOddV m, dualOddOmega m)`. Note that in
`arXiv:2505.22589v2`, eq. (3.43) updated its LHS to $V_{\mathrm{YB}-\mathbb{S}^{2N}},
\omega_{\mathrm{YB}-\mathbb{S}^{2N}}$, whereas the prose at eqs. (3.25), (3.41), and (3.42) still
claims that $(V, \omega)$ restrict from odd $\mathrm{YB}\text{-}\mathbb{S}^{2N+1}$. -/
theorem ybEven_restrict_to_dualOdd (m : ℕ) (c₁ t : ℝ) (y : Fin (2 * m + 1) → ℝ) :
    let x := restrictYBEvenToDualMap m c₁ y
    let t'' : ℝ := (2 * (m : ℝ) / (2 * (m : ℝ) + 1)) * t
    (ybEvenMetric (m + 1) t'' x).submatrix
          (restrictYBEvenToDualIdx m) (restrictYBEvenToDualIdx m) = dualOddMetric m t y ∧
      (ybEvenBField (m + 1) t'' x).submatrix
          (restrictYBEvenToDualIdx m) (restrictYBEvenToDualIdx m) = dualOddBField m t y ∧
      (ybEvenV (m + 1) t'' x) ∘ (restrictYBEvenToDualIdx m) = dualOddV m t y ∧
      (ybEvenOmega (m + 1) t'' x) ∘ (restrictYBEvenToDualIdx m) = dualOddOmega m t y := by
  intro x t''
  have hκ : kappaRG (2 * (m + 1 : ℕ) - 1) 1 t'' = kappaRG (2 * m) 1 t := by
    simp only [kappaRG_apply, t'', Nat.cast_add, Nat.cast_one]
    have hden : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    congr 2; field_simp [hden]; ring
  have hθ : (fun k : Fin (m + 1) ↦ x ⟨2 * k.1, by omega⟩) = dualTheta y := by
    ext k; simp only [x, restrictYBEvenToDualMap_apply, dualTheta_apply]
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · simp [hk0, show 2 * k.1 ≠ 0 by omega, show 2 * k.1 ≠ 1 by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.submatrix_apply, ybEvenMetric_apply, dualOddMetric_apply, hκ, hθ]
    have hinj : restrictYBEvenToDualIdx m i = restrictYBEvenToDualIdx m j ↔ i = j := by
      constructor
      · intro h
        rw [restrictYBEvenToDualIdx_apply, restrictYBEvenToDualIdx_apply] at h
        ext; split_ifs at h with h1 h2 <;> simp only [Fin.ext_iff] at h <;> omega
      · rintro rfl; rfl
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, restrictYBEvenToDualIdx_apply]
      by_cases hi0 : i.1 = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        by_cases hi1 : i.1 % 2 = 1
        · have heven : (i.1 + 1) % 2 = 0 := by omega
          simp only [hi1, heven, ↓reduceIte]
        · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
          have hdivNat : (i.1 + 1) / 2 = i.1 / 2 := by omega
          simp only [hi1, hodd, ↓reduceIte, hdivNat]
          rw [show x ⟨2 * (i.1 / 2), by omega⟩ = dualTheta y ⟨i.1 / 2, by omega⟩ from
            congrFun hθ ⟨i.1 / 2, by omega⟩]
    · simp only [hij, ↓reduceIte, mt hinj.mp hij]
  · ext i j
    simp only [Matrix.submatrix_apply, restrictYBEvenToDualIdx_apply]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
      simp only [hi0, hj0, ↓reduceIte] <;>
      simp only [ybEvenBField_apply, dualOddBField_apply, hκ, hθ]
    · have hi0' : i = 0 := Fin.ext hi0
      simp [hi0']
    · have hi0' : i = 0 := Fin.ext hi0
      have hL : ¬((j.1 + 1) % 2 = 1 ∧ 0 = (j.1 + 1) / 2) := by omega
      simp [hi0', hL]
    · have hj0' : j = 0 := Fin.ext hj0
      have hi_div : (i.1 + 1) / 2 ≠ 0 := by omega
      simp [hj0', hi_div]
    · by_cases h1 : i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ (i.1 + 1) / 2 = j.1 / 2
      · have h1L : (i.1 + 1) % 2 = 0 ∧ (j.1 + 1) % 2 = 1 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2 := by
          omega
        have h1R : i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2 :=
          ⟨hi0, h1.1, h1.2.1, hj0, h1.2.2⟩
        simp only [eq_true h1L, eq_true h1R, ↓reduceIte]
      · have nh1L : ¬((i.1 + 1) % 2 = 0 ∧ (j.1 + 1) % 2 = 1 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2) := by
          omega
        have nh1R : ¬(i.1 ≠ 0 ∧ i.1 % 2 = 1 ∧ j.1 % 2 = 0 ∧ j.1 ≠ 0 ∧ (i.1 + 1) / 2 = j.1 / 2) :=
          fun h ↦ h1 ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
        simp only [eq_false nh1L, eq_false nh1R, ↓reduceIte]
        by_cases h2 : j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ (j.1 + 1) / 2 = i.1 / 2
        · have h2L : (i.1 + 1) % 2 = 1 ∧ (j.1 + 1) % 2 = 0 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2 := by
            omega
          have h2R : j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2 :=
            ⟨hj0, h2.1, h2.2.1, hi0, h2.2.2⟩
          simp only [eq_true h2L, eq_true h2R, ↓reduceIte]
          have hidx : (⟨(i.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨i.1 / 2, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx]
        · have nh2L : ¬((i.1 + 1) % 2 = 1 ∧ (j.1 + 1) % 2 = 0 ∧ (i.1 + 1) / 2 = (j.1 + 1) / 2) := by
            omega
          have nh2R : ¬(j.1 ≠ 0 ∧ j.1 % 2 = 1 ∧ i.1 % 2 = 0 ∧ i.1 ≠ 0 ∧ (j.1 + 1) / 2 = i.1 / 2) :=
            fun h ↦ h2 ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
          simp only [eq_false nh2L, eq_false nh2R, ↓reduceIte]
  · ext i
    simp only [Function.comp_apply, restrictYBEvenToDualIdx_apply]
    by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte] <;>
      simp only [ybEvenV_apply, dualOddV_apply, hκ, hθ]
    · have hi0' : i = 0 := Fin.ext hi0
      simp only [hi0', Fin.val_zero, Nat.zero_div, mul_zero, ↓reduceIte]
      rw [show x ⟨0, by omega⟩ = dualTheta y ⟨0, by omega⟩ from congrFun hθ ⟨0, by omega⟩]
    · by_cases hi1 : i.1 % 2 = 1
      · have heven : (i.1 + 1) % 2 = 0 := by omega
        have hdiv0 : (i.1 + 1) / 2 ≠ 0 := by omega
        have hx_eq : x ⟨2 * ((i.1 + 1) / 2), by omega⟩ =
            y ⟨2 * ((i.1 + 1) / 2) - 1, by omega⟩ := by
          simpa [dualTheta_apply, hdiv0] using congrFun hθ ⟨(i.1 + 1) / 2, by omega⟩
        have hdt : dualTheta y ⟨(i.1 + 1) / 2, by omega⟩ =
            y ⟨2 * ((i.1 + 1) / 2) - 1, by omega⟩ := by
          simp [dualTheta_apply, hdiv0]
        simp only [hi1, heven, hi0, ↓reduceIte, hx_eq, hdt]
      · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
        simp only [hi1, hodd, hi0, ↓reduceIte]
  · ext i
    simp only [Function.comp_apply, restrictYBEvenToDualIdx_apply]
    by_cases hi0 : i.1 = 0 <;> simp only [hi0, ↓reduceIte] <;>
      simp only [ybEvenOmega_apply, dualOddOmega_apply, hκ, hθ]
    · have hi0' : i = 0 := Fin.ext hi0
      simp [hi0']
    · by_cases hi1 : i.1 % 2 = 1
      · have heven : (i.1 + 1) % 2 ≠ 1 := by omega
        have hnot2 : ¬(i.1 % 2 = 0) := by omega
        simp only [heven, hnot2, and_false, ↓reduceIte]
      · have hi2 : i.1 % 2 = 0 := by omega
        have heven : (i.1 + 1) % 2 = 1 := by omega
        have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
        simp only [hi2, heven, hdiv, ne_eq, hi0, not_false_eq_true, and_true, ↓reduceIte]
        rw [show x ⟨2 * (i.1 / 2), by omega⟩ = dualTheta y ⟨i.1 / 2, by omega⟩ from
          congrFun hθ ⟨i.1 / 2, by omega⟩]
        push_cast; ring

/-- The paper's `v2` eq. (3.43) explicit formula for $V_{\mathrm{dual}\text{-}\mathbb{S}^{2m+1}}$
($N = m + 1$), copying the misindexed formula of `v2` eq. (2.55) with coupling
$\kappa(t) = -\tanh(2mt)$ from `v2` eq. (3.44). -/
def paperDualOddV (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) (i : Fin (2 * m + 1)) : ℂ :=
  let κ := kappaRG (2 * m) 1 t
  let θ := dualTheta x
  if i.1 = 0 ∨ i.1 % 2 = 1 then
    let k : ℕ := if i.1 = 0 then 0 else (i.1 + 1) / 2
    ((-2 * Real.cot (θ ⟨m - k, by omega⟩) *
      ((k : ℝ) * sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 0 < j.1 ∧ j.1 ≤ k),
          sphereF (m + 1) κ θ j) : ℝ) : ℂ)
  else 0

theorem paperDualOddV_def (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ) : paperDualOddV m t x =
    fun i ↦
      let κ := kappaRG (2 * m) 1 t
      let θ := dualTheta x
      if i.1 = 0 ∨ i.1 % 2 = 1 then
        let k : ℕ := if i.1 = 0 then 0 else (i.1 + 1) / 2
        ((-2 * Real.cot (θ ⟨m - k, by omega⟩) *
          ((k : ℝ) * sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 0 < j.1 ∧ j.1 ≤ k),
              sphereF (m + 1) κ θ j) : ℝ) : ℂ)
      else 0 := by rfl

@[simp] theorem paperDualOddV_apply (m : ℕ) (t : ℝ) (x : Fin (2 * m + 1) → ℝ)
    (i : Fin (2 * m + 1)) : paperDualOddV m t x i =
      let κ := kappaRG (2 * m) 1 t
      let θ := dualTheta x
      if i.1 = 0 ∨ i.1 % 2 = 1 then
        let k : ℕ := if i.1 = 0 then 0 else (i.1 + 1) / 2
        ((-2 * Real.cot (θ ⟨m - k, by omega⟩) *
          ((k : ℝ) * sphereF (m + 1) κ θ ⟨0, Nat.succ_pos m⟩ -
            ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 0 < j.1 ∧ j.1 ≤ k),
              sphereF (m + 1) κ θ j) : ℝ) : ℂ)
      else 0 := by rfl

/-- **Counterexamples to right restriction arrows in `v2` eqs. (3.25), (3.41)–(3.42)**:
Pulling back `(ybOddV 2, ybOddOmega 2)` from $\mathrm{YB}\text{-}\mathbb{S}^5$ and
`(ybOddV 3, ybOddOmega 3)` from $\mathrm{YB}\text{-}\mathbb{S}^7$ along the right restriction
arrows fails to match `(dualS3V, dualS3Omega)` and `(dualS5V, dualS5Omega)` (which restrict
instead from even spheres via `ybEven_restrict_to_dualOdd`; see `ybOdd_leftArrow_V_omega_errata`
in `LaxAndDiagramErrata.lean` for the left restriction arrows). Note that `v2` eq. (3.44) fixed
the RG rate to $\kappa_{\mathrm{dual}\text{-}\mathbb{S}^{2N-1}}(t) = -\tanh((2N - 2)t)$, matching
`dualOdd_solvesGeneralizedRicciFlowOn`. -/
theorem dualSpheres_V_omega_errata (c₁ c₂ : ℝ) :
    let y3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    let y5 : Fin 5 → ℝ := fun _ ↦ Real.pi / 4
    ybOddV 2 (-1 / 2) (restrictYBOddToDualMap 1 c₁ c₂ y3) (restrictYBOddToDualIdx 1 0) ≠
        dualS3V (kappaRG 2 1 (-1)) y3 0 ∧
      ybOddOmega 2 (-1 / 2) (restrictYBOddToDualMap 1 c₁ c₂ y3) (restrictYBOddToDualIdx 1 2) ≠
        dualS3Omega (kappaRG 2 1 (-1)) y3 2 ∧
      ybOddV 3 (-2 / 3) (restrictYBOddToDualMap 2 c₁ c₂ y5) (restrictYBOddToDualIdx 2 0) ≠
        dualS5V (kappaRG 4 1 (-1)) y5 0 ∧
      ybOddOmega 3 (-2 / 3) (restrictYBOddToDualMap 2 c₁ c₂ y5) (restrictYBOddToDualIdx 2 2) ≠
        dualS5Omega (kappaRG 4 1 (-1)) y5 3 := by
  intro y3 y5
  have htrig := pi_div_four_trig
  have hcot1 := htrig.2.2.2.2
  have hsin_sq := htrig.2.2.1
  have hcos_sq := htrig.2.2.2.1
  have hκ2_eq : kappaRG (2 * (2 : ℕ)) 1 (-1 / 2) = kappaRG 2 1 (-1) := by
    rw [kappaRG_apply, kappaRG_apply]; congr 2; norm_num
  have hκ3_eq : kappaRG (2 * (3 : ℕ)) 1 (-2 / 3) = kappaRG 4 1 (-1) := by
    rw [kappaRG_apply, kappaRG_apply]; congr 2; norm_num
  have hκ2 := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 2)
  have hκ4 := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 4)
  have hθ2 : (fun k : Fin 2 ↦ restrictYBOddToDualMap 1 c₁ c₂ y3 ⟨2 * k.1, by omega⟩) =
      ![Real.pi / 4, Real.pi / 4] := by
    ext k; fin_cases k <;> simp [restrictYBOddToDualMap_apply, y3]
  have hθ3 : (fun k : Fin 3 ↦ restrictYBOddToDualMap 2 c₁ c₂ y5 ⟨2 * k.1, by omega⟩) =
      ![Real.pi / 4, Real.pi / 4, Real.pi / 4] := by
    ext k; fin_cases k <;> simp [restrictYBOddToDualMap_apply, y5]
  have hF2_gt : 1 < sphereF 2 (kappaRG 2 1 (-1)) ![Real.pi / 4, Real.pi / 4] 0 := by
    rw [sphereF_apply,
      show sinProdSq 2 ![Real.pi / 4, Real.pi / 4] 0 = 1 by simp [sinProdSq_apply]]
    change 1 < (1 - kappaRG 2 1 (-1) ^ 2 * 1 ^ 2 * Real.sin (Real.pi / 4) ^ 2)⁻¹
    rw [hsin_sq, one_lt_inv₀ (by nlinarith [hκ2.1, hκ2.2])]
    nlinarith [sq_pos_of_pos hκ2.1]
  have hF3_gt :
      1 < sphereF 3 (kappaRG 4 1 (-1)) ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 0 := by
    rw [sphereF_apply,
      show sinProdSq 3 ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 0 = 1 by simp [sinProdSq_apply]]
    change 1 < (1 - kappaRG 4 1 (-1) ^ 2 * 1 ^ 2 * Real.sin (Real.pi / 4) ^ 2)⁻¹
    rw [hsin_sq, one_lt_inv₀ (by nlinarith [hκ4.1, hκ4.2])]
    nlinarith [sq_pos_of_pos hκ4.1]
  have hF21_pos : 0 < sphereF 2 (kappaRG 2 1 (-1)) ![Real.pi / 4, Real.pi / 4] 1 :=
    sphereF_pos (abs_lt.mpr ⟨by linarith [hκ2.1], hκ2.2⟩) _ 1
  have hF31_pos :
      0 < sphereF 3 (kappaRG 4 1 (-1)) ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 1 :=
    sphereF_pos (abs_lt.mpr ⟨by linarith [hκ4.1], hκ4.2⟩) _ 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfilt : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by
      ext j; fin_cases j <;> simp
    have hx0 : restrictYBOddToDualMap 1 c₁ c₂ y3 ⟨2 * (0 / 2), by omega⟩ = Real.pi / 4 := by
      simp [restrictYBOddToDualMap_apply, y3]
    simp only [restrictYBOddToDualIdx_apply, Fin.val_zero, ↓reduceIte, ybOddV_apply,
      Nat.zero_lt_succ, Nat.zero_mod, and_self, ↓reduceDIte, Nat.zero_div, hκ2_eq, hθ2,
      dualS3V_apply, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hfilt, Finset.sum_singleton,
      hx0, show y3 0 = Real.pi / 4 from rfl, hcot1]
    intro h
    dsimp only [y3] at h
    have h1 : ((1 - sphereF 2 (kappaRG 2 1 (-1))
        ![Real.pi / 4, Real.pi / 4] 0 : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h
    have h0 := Complex.ofReal_eq_zero.mp h1
    linarith [hF2_gt]
  · have hx2 : restrictYBOddToDualMap 1 c₁ c₂ y3 ⟨2 * (3 / 2), by omega⟩ = Real.pi / 4 := by
      simp [restrictYBOddToDualMap_apply, y3]
    simp only [restrictYBOddToDualIdx_apply, Fin.val_two, show (2 : ℕ) ≠ 0 by omega,
      ↓reduceIte, ybOddOmega_apply, show (2 + 1 : ℕ) = 3 by norm_num,
      show 3 < 2 * 2 ∧ 3 % 2 = 1 by omega, and_self, ↓reduceDIte, hκ2_eq, hθ2,
      dualS3Omega_apply, show (⟨3 / 2, by omega⟩ : Fin 2) = 1 from rfl, sphereS_apply, hx2,
      show y3 1 = Real.pi / 4 from rfl]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hP1 : sinProdSq 2 ![Real.pi / 4, Real.pi / 4] 1 = 1 / 2 := by
      rw [sinProdSq_apply]
      have hs : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by
        ext j; fin_cases j <;> simp
      rw [hs, Finset.prod_singleton]; exact hsin_sq
    have hpos : 0 < kappaRG 2 1 (-1) * sinProdSq 2 ![Real.pi / 4, Real.pi / 4] 1 *
        sphereF 2 (kappaRG 2 1 (-1)) ![Real.pi / 4, Real.pi / 4] 1 *
        Real.cos (Real.pi / 4) ^ 2 := by
      rw [hP1, hcos_sq]
      exact mul_pos (mul_pos (mul_pos hκ2.1 (by norm_num)) hF21_pos) (by norm_num)
    linarith [him, hpos]
  · have hfilt : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by
      ext j; fin_cases j <;> simp
    have hx0 : restrictYBOddToDualMap 2 c₁ c₂ y5 ⟨2 * (0 / 2), by omega⟩ = Real.pi / 4 := by
      simp [restrictYBOddToDualMap_apply, y5]
    simp only [restrictYBOddToDualIdx_apply, Fin.val_zero, ↓reduceIte, ybOddV_apply,
      Nat.zero_lt_succ, Nat.zero_mod, and_self, ↓reduceDIte, Nat.zero_div, hκ3_eq, hθ3,
      dualS5V_apply, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, hfilt,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hx0, show y5 0 = Real.pi / 4 from rfl,
      hcot1]
    intro h
    dsimp only [y5] at h
    have h1 : ((1 - sphereF 3 (kappaRG 4 1 (-1))
        ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 0 : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h
    have h0 := Complex.ofReal_eq_zero.mp h1
    linarith [hF3_gt]
  · have hx2 : restrictYBOddToDualMap 2 c₁ c₂ y5 ⟨2 * (3 / 2), by omega⟩ = Real.pi / 4 := by
      simp [restrictYBOddToDualMap_apply, y5]
    simp only [restrictYBOddToDualIdx_apply, Fin.val_two, show (2 : ℕ) ≠ 0 by omega,
      ↓reduceIte, ybOddOmega_apply, show (2 + 1 : ℕ) = 3 by norm_num,
      show 3 < 2 * 3 ∧ 3 % 2 = 1 by omega, and_self, ↓reduceDIte, hκ3_eq, hθ3,
      dualS5Omega_apply, ↓reduceIte, show (⟨3 / 2, by omega⟩ : Fin 3) = 1 from rfl,
      sphereS_apply, hx2, show y5 1 = Real.pi / 4 from rfl]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    have hP1 : sinProdSq 3 ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 1 = 1 / 2 := by
      rw [sinProdSq_apply]
      have hs : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by
        ext j; fin_cases j <;> simp
      rw [hs, Finset.prod_singleton]; exact hsin_sq
    have hpos : 0 < kappaRG 4 1 (-1) * sinProdSq 3 ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 1 *
        sphereF 3 (kappaRG 4 1 (-1)) ![Real.pi / 4, Real.pi / 4, Real.pi / 4] 1 *
        Real.cos (Real.pi / 4) ^ 2 := by
      rw [hP1, hcos_sq]
      exact mul_pos (mul_pos (mul_pos hκ4.1 (by norm_num)) hF31_pos) (by norm_num)
    linarith [him, hpos]

/-- **Counterexample to the explicit $V$ formula in `v2` eq. (3.43)**: at $N = 2$ ($m = 1$,
$\mathrm{dual}\text{-}\mathbb{S}^3$), `paperDualOddV 1 (-1) y3 0 = 0` vanishes while the true
`dualS3V (kappaRG 2 1 (-1)) y3 0 ≠ 0`, and substituting `paperDualOddV 1` violates
`SolvesGeneralizedRicciFlowAt` at `(t, y3) = (-1, (π/4, π/4, π/4))`. -/
theorem dualS3_paper_V_fails :
    let y3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    paperDualOddV 1 (-1) y3 0 = 0 ∧
      dualS3V (kappaRG 2 1 (-1)) y3 0 ≠ 0 ∧
      ¬ SolvesGeneralizedRicciFlowAt
          (fun s y ↦ dualS3Metric (kappaRG 2 1 s) y)
          (fun s y ↦ dualS3BField (kappaRG 2 1 s) y)
          (fun s y ↦ paperDualOddV 1 s y)
          (fun s y ↦ dualS3Omega (kappaRG 2 1 s) y) (-1) y3 := by
  intro y3
  have htrig := pi_div_four_trig
  have hκ := kappaRG_pos_lt_one_neg_one (by norm_num : (0 : ℝ) < 2)
  set κ : ℝ := kappaRG 2 1 (-1)
  have hκ_pos : 0 < κ := hκ.1
  have hκ_lt : κ < 1 := hκ.2
  have hp0 : paperDualOddV 1 (-1) y3 0 = 0 := by
    have hem : Finset.univ.filter (fun j : Fin 2 ↦ 0 < j.1 ∧ j.1 ≤ 0) = ∅ := by
      ext j; fin_cases j <;> simp
    simp only [paperDualOddV_apply, Fin.val_zero, true_or, ↓reduceIte, hem, Finset.sum_empty,
      Nat.cast_zero, zero_mul, sub_self, mul_zero, Complex.ofReal_zero]
  have hFlt := sphereF_two_one_lt_zero hκ_pos hκ_lt
  have hv0_ne : dualS3V κ y3 0 ≠ 0 := by
    dsimp only [y3]
    have hang : (![Real.pi / 4, Real.pi / 4] : Fin 2 → ℝ) = fun _ ↦ Real.pi / 4 := by
      ext k; fin_cases k <;> rfl
    simp only [dualS3V_apply, ↓reduceIte, hang, htrig.2.2.2.2]
    intro h
    have hdiff : ((2 * (sphereF 2 κ (fun _ ↦ Real.pi / 4) 1 -
        sphereF 2 κ (fun _ ↦ Real.pi / 4) 0) : ℝ) : ℂ) = 0 := by
      push_cast at h ⊢
      linear_combination h
    linarith [Complex.ofReal_eq_zero.mp hdiff, hFlt]
  refine ⟨hp0, hv0_ne, fun hbad ↦ ?_⟩
  have hy3_reg : y3 ∈ dualS3RegularSet := by
    rw [mem_dualS3RegularSet_iff]; exact ⟨htrig.1, htrig.2.1, htrig.1, htrig.2.1⟩
  have hgood := (solvesGeneralizedRicciFlowOn_iff _ _ _ _ _ _).mp
    dualS3_solvesGeneralizedRicciFlowOn (-1) (by norm_num) y3 hy3_reg
  have hg := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hgood |>.2 1 2
  have hb := (solvesGeneralizedRicciFlowAt_iff _ _ _ _ _ _).mp hbad |>.2 1 2
  have hsum_eq :
      (∑ lam, ∑ rho, (dualS3Metric κ y3)⁻¹ lam rho * paperDualOddV 1 (-1) y3 rho *
          hForm (fun s y ↦ dualS3BField (kappaRG 2 1 s) y) (-1) y3 lam 1 2) =
      (∑ lam, ∑ rho, (dualS3Metric κ y3)⁻¹ lam rho * dualS3V κ y3 rho *
          hForm (fun s y ↦ dualS3BField (kappaRG 2 1 s) y) (-1) y3 lam 1 2) := by
    linear_combination hg - hb
  have hden1 : 1 - κ ^ 2 * Real.sin (Real.pi / 4) ^ 2 ≠ 0 := by
    rw [htrig.2.2.1]; nlinarith [sq_nonneg κ]
  have hden2 : 1 - κ ^ 2 * (Real.sin (Real.pi / 4) ^ 2) ^ 2 * Real.sin (Real.pi / 4) ^ 2 ≠ 0 := by
    rw [htrig.2.2.1]; nlinarith [sq_nonneg κ]
  let d0 : ℂ := ((κ / (1 - κ ^ 2 * Real.sin (Real.pi / 4) ^ 2) : ℝ) : ℂ)
  let d1 : ℂ := ((κ * Real.sin (Real.pi / 4) ^ 2 /
    (1 - κ ^ 2 * (Real.sin (Real.pi / 4) ^ 2) ^ 2 * Real.sin (Real.pi / 4) ^ 2) : ℝ) : ℂ)
  let d2 : ℂ := ((κ * Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) ^ 2 /
    (1 - κ ^ 2 * (Real.sin (Real.pi / 4) ^ 2) ^ 2 * Real.sin (Real.pi / 4) ^ 2) : ℝ) : ℂ)
  have hd_eq : dualS3Metric κ y3 = Matrix.diagonal ![d0, d1, d2] := by
    ext i j
    rw [dualS3Metric_apply]
    dsimp only [d0, d1, d2]
    fin_cases i <;> fin_cases j <;> simp [y3]
  have hd_ne : ∀ i : Fin 3, (![d0, d1, d2] : Fin 3 → ℂ) i ≠ 0 := fun i ↦ by
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl
    · change d0 ≠ 0; dsimp only [d0]; rw [Complex.ofReal_ne_zero]
      exact div_ne_zero hκ_pos.ne' hden1
    · change d1 ≠ 0; dsimp only [d1]; rw [Complex.ofReal_ne_zero, htrig.2.2.1]
      exact div_ne_zero (mul_ne_zero hκ_pos.ne' (by norm_num))
        (by simpa only [htrig.2.2.1] using hden2)
    · change d2 ≠ 0; dsimp only [d2]; rw [Complex.ofReal_ne_zero, htrig.2.2.1, htrig.2.2.2.1]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hκ_pos.ne' (by norm_num)) (by norm_num))
        (by simpa only [htrig.2.2.1] using hden2)
  have hinv : (dualS3Metric κ y3)⁻¹ =
      Matrix.diagonal fun i ↦ ((![d0, d1, d2] : Fin 3 → ℂ) i)⁻¹ := by
    rw [hd_eq, inv_diagonal_of_ne_zero hd_ne]
  have hH1 : hForm (fun s y ↦ dualS3BField (kappaRG 2 1 s) y) (-1) y3 1 1 2 = 0 := by
    rw [hForm_apply]
    have h11 : coordDeriv 2 (fun y ↦ dualS3BField κ y 1 1) y3 = 0 := by
      simp [dualS3BField_apply]
    have h21 : coordDeriv 1 (fun y ↦ dualS3BField κ y 2 1) y3 =
        -coordDeriv 1 (fun y ↦ dualS3BField κ y 1 2) y3 := by
      simp only [coordDeriv_apply]
      have hneg : (fun s ↦ dualS3BField κ (Function.update y3 1 s) 2 1) =
          fun s ↦ -(dualS3BField κ (Function.update y3 1 s) 1 2) := by
        ext s; simp [dualS3BField_apply]
      rw [hneg]; exact deriv.neg
    change coordDeriv 1 (fun y ↦ dualS3BField κ y 1 2) y3 +
      coordDeriv 1 (fun y ↦ dualS3BField κ y 2 1) y3 +
      coordDeriv 2 (fun y ↦ dualS3BField κ y 1 1) y3 = 0
    rw [h11, h21]; ring
  have hH2 : hForm (fun s y ↦ dualS3BField (kappaRG 2 1 s) y) (-1) y3 2 1 2 = 0 := by
    rw [hForm_apply]
    have ha : coordDeriv 2 (fun y ↦ dualS3BField κ y 1 2) y3 = 0 :=
      coordDeriv_of_indep 2 _ y3 fun s ↦ by simp [dualS3BField_apply]
    have hb2 : coordDeriv 1 (fun y ↦ dualS3BField κ y 2 2) y3 = 0 := by
      simp [dualS3BField_apply]
    have hc : coordDeriv 2 (fun y ↦ dualS3BField κ y 2 1) y3 = 0 :=
      coordDeriv_of_indep 2 _ y3 fun s ↦ by simp [dualS3BField_apply]
    change coordDeriv 2 (fun y ↦ dualS3BField κ y 1 2) y3 +
      coordDeriv 1 (fun y ↦ dualS3BField κ y 2 2) y3 +
      coordDeriv 2 (fun y ↦ dualS3BField κ y 2 1) y3 = 0
    rw [ha, hb2, hc]; ring
  have hH0_ne : hForm (fun s y ↦ dualS3BField (kappaRG 2 1 s) y) (-1) y3 0 1 2 ≠ 0 := by
    rw [hForm_apply]
    have h20 : coordDeriv 1 (fun y ↦ dualS3BField κ y 2 0) y3 = 0 := by
      simp [dualS3BField_apply]
    have h01 : coordDeriv 2 (fun y ↦ dualS3BField κ y 0 1) y3 = 0 := by
      simp [dualS3BField_apply]
    change coordDeriv 0 (fun y ↦ dualS3BField κ y 1 2) y3 +
      coordDeriv 1 (fun y ↦ dualS3BField κ y 2 0) y3 +
      coordDeriv 2 (fun y ↦ dualS3BField κ y 0 1) y3 ≠ 0
    rw [h20, h01, add_zero, add_zero, coordDeriv_apply]
    have h12 : ∀ θ : Fin 3 → ℝ, dualS3BField κ θ 1 2 =
        -(Complex.I * (κ : ℂ) ^ 2 / 2) *
          (Real.sin (θ 0) ^ 4 * Real.sin (2 * θ 1) /
            (1 - κ ^ 2 * Real.sin (θ 0) ^ 4 * Real.sin (θ 1) ^ 2) : ℂ) := fun _ ↦ by
      rw [dualS3BField_apply]; rfl
    have hfun : (fun s : ℝ ↦ dualS3BField κ (Function.update y3 0 s) 1 2) =
        fun s : ℝ ↦ -(Complex.I * (κ : ℂ) ^ 2 / 2) *
          ((Real.sin s ^ 4 / (1 - (κ ^ 2 / 2) * Real.sin s ^ 4) : ℝ) : ℂ) := by
      ext s
      have hsin2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      rw [h12, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        show y3 1 = Real.pi / 4 from rfl, hsin2,
        show (Real.sin (Real.pi / 4) : ℂ) ^ 2 = (1 / 2 : ℂ) by
          rw [← Complex.ofReal_pow, htrig.2.2.1]; norm_num,
        Complex.ofReal_one, mul_one]
      congr 1
      push_cast
      ring
    rw [hfun, deriv_const_mul_field]
    refine mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Complex.I_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hκ_pos.ne'))) two_ne_zero)) ?_
    have hu : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 4)
        (4 * Real.sin (Real.pi / 4) ^ 3 * Real.cos (Real.pi / 4)) (Real.pi / 4) := by
      convert (Real.hasDerivAt_sin (Real.pi / 4)).pow 4 using 1
    have hden_s : 1 - (κ ^ 2 / 2) * Real.sin (Real.pi / 4) ^ 4 ≠ 0 := by
      have hs4 : Real.sin (Real.pi / 4) ^ 4 = 1 / 4 := by
        rw [show Real.sin (Real.pi / 4) ^ 4 = (Real.sin (Real.pi / 4) ^ 2) ^ 2 by ring,
          htrig.2.2.1]; norm_num
      rw [hs4]; nlinarith [sq_nonneg κ]
    have hq : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 4 / (1 - (κ ^ 2 / 2) * Real.sin s ^ 4))
        (4 * Real.sin (Real.pi / 4) ^ 3 * Real.cos (Real.pi / 4) /
          (1 - (κ ^ 2 / 2) * Real.sin (Real.pi / 4) ^ 4) ^ 2) (Real.pi / 4) :=
      (hu.fun_div ((hu.const_mul (κ ^ 2 / 2)).const_sub 1) hden_s).congr_deriv (by
        congr 1; ring)
    rw [show y3 0 = Real.pi / 4 from rfl, hq.ofReal_comp.deriv, Complex.ofReal_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 htrig.1)) htrig.2.1)
      (pow_ne_zero 2 hden_s)
  rw [hinv, Fin.sum_univ_three, Fin.sum_univ_three] at hsum_eq
  simp only [Fin.sum_univ_three, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, zero_mul, add_zero, hp0,
    mul_zero, hH1, hH2] at hsum_eq
  have hd0_inv_ne : d0⁻¹ ≠ 0 := inv_ne_zero (hd_ne 0)
  exact hv0_ne ((mul_eq_zero.mp ((mul_eq_zero.mp hsum_eq.symm).resolve_right hH0_ne)).resolve_left
    hd0_inv_ne)

end Papers.arxiv_2505_22589
